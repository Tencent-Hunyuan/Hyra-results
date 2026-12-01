"""Device-controlled, transactional force steps for the fixed-cell family engines."""
import torch
import triton
import triton.language as tl

from .conditional import CapturedChild, ConditionalLoop
from .verlet import MASS_VELOCITY_TO_EV, KB_EV_K, observables


@triton.jit
def _kick_drift(P,V,F,InvMass,Reference,Trial,Half,Coord,Need,Bad,
                N:tl.constexpr, HALF_KICK:tl.constexpr, DT:tl.constexpr, LIMIT2:tl.constexpr, B:tl.constexpr):
    block = tl.program_id(0)
    i = block*B + tl.arange(0,B)
    inv = tl.load(InvMass+i,i<N,0.)
    d2 = tl.full((B,),0.,tl.float32)
    failed = tl.full((B,),False,tl.int1)
    for axis in tl.static_range(3):
        k = i*3+axis
        h = tl.load(V+k,i<N,0.) + HALF_KICK * tl.load(F+k,i<N,0.).to(tl.float64)*inv
        p = tl.load(P+k,i<N,0.) + DT*h
        x = p.to(tl.float32)
        d = x-tl.load(Reference+k,i<N,0.)
        d2 += d*d
        failed |= (tl.abs(x) >= float("inf")) | (x != x)
        tl.store(Trial+k,p,i<N)
        tl.store(Half+k,h,i<N)
        tl.store(Coord+k,x,i<N)
    tl.store(Need+block,tl.max(((i<N) & (d2>=LIMIT2)).to(tl.int32),0))
    tl.store(Bad+block,tl.max(((i<N) & failed).to(tl.int32),0))


@triton.jit
def _pre_status(Need,Bad,NeighborStatus,Flags, NB:tl.constexpr, B:tl.constexpr):
    idx = tl.arange(0,B)
    rebuild = tl.max(tl.load(Need+idx,idx<NB,0),0)
    invalid = tl.max(tl.load(Bad+idx,idx<NB,0),0)
    tl.store(Flags,tl.where(rebuild!=0,1,2))
    tl.store(Flags+1,tl.where(invalid!=0,0,2))
    tl.store(Flags+2,2)
    tl.store(Flags+3,tl.where((rebuild!=0) | (tl.load(NeighborStatus)==0),2,0))
    tl.store(Flags+4,2)
    tl.store(Flags+5,2)


@triton.jit
def _final_kick(Half,Force,Mass,InvMass,Velocity,Kinetic,MaxForce,Bad,
                N:tl.constexpr, HALF_KICK:tl.constexpr, B:tl.constexpr):
    block = tl.program_id(0)
    i = block*B+tl.arange(0,B)
    inv = tl.load(InvMass+i,i<N,0.)
    mass = tl.load(Mass+i,i<N,0.)
    speed2 = tl.full((B,),0.,tl.float64)
    fmax = tl.full((B,),0.,tl.float32)
    failed = tl.full((B,),False,tl.int1)
    for axis in tl.static_range(3):
        k = i*3+axis
        f = tl.load(Force+k,i<N,0.)
        v = tl.load(Half+k,i<N,0.)+HALF_KICK*f.to(tl.float64)*inv
        speed2 += v*v
        fmax = tl.maximum(fmax,tl.abs(f))
        failed |= (v!=v) | (f!=f) | (tl.abs(v)>=float("inf")) | (tl.abs(f)>=float("inf"))
        tl.store(Velocity+k,v,i<N)
    tl.store(Kinetic+block,tl.sum(mass*speed2,0))
    tl.store(MaxForce+block,tl.max(fmax,0))
    tl.store(Bad+block,tl.max(((i<N) & failed).to(tl.int32),0))


@triton.jit
def _record(Energy,Kinetic,MaxForce,Bad,Status,Flags,Counter,History,
            EV:tl.constexpr, TEMP:tl.constexpr, NB:tl.constexpr, B:tl.constexpr):
    idx = tl.arange(0,B)
    kinetic = EV*tl.sum(tl.load(Kinetic+idx,idx<NB,0.),0)
    fmax = tl.max(tl.load(MaxForce+idx,idx<NB,0.),0)
    energy = tl.load(Energy).to(tl.float64)
    finite = (tl.abs(energy)<float("inf")) & (tl.abs(kinetic)<float("inf"))
    valid = finite & (tl.max(tl.load(Bad+idx,idx<NB,0),0)==0) & (tl.load(Status)==0)
    tl.store(Flags+4,tl.where(valid,2,0))
    if valid:
        step = tl.load(Counter)+1
        tl.store(Counter,step)
        tl.store(History+4*step,energy)
        tl.store(History+4*step+1,kinetic)
        tl.store(History+4*step+2,fmax.to(tl.float64))
        tl.store(History+4*step+3,TEMP*kinetic)


@triton.jit
def _commit(Trial,NewV,NewF,P,V,F,Flags,Counter,Frames, N:tl.constexpr, B:tl.constexpr,
            FRAME_EVERY:tl.constexpr, FRAME_CAPACITY:tl.constexpr):
    i = tl.program_id(0)*B+tl.arange(0,B)
    if tl.load(Flags+4)==2:
        active = i<3*N
        position = tl.load(Trial+i,active,0.)
        velocity = tl.load(NewV+i,active,0.)
        tl.store(P+i,position,active)
        tl.store(V+i,velocity,active)
        tl.store(F+i,tl.load(NewF+i,active,0.),active)
        if FRAME_EVERY:
            step = tl.load(Counter)
            if step % FRAME_EVERY == 0:
                slot = (step // FRAME_EVERY - 1) % FRAME_CAPACITY
                frame = Frames + slot * 6*N + i
                tl.store(frame, position, active)
                tl.store(frame + 3*N, velocity, active)


class VerletPhases:
    def __init__(self, engine, position, velocity, energy, force, mass, dt, steps, *, frame_every=0, chunk_size=512):
        self.engine = engine
        self.position, self.velocity = position, velocity
        self.force = force.detach().clone()
        self.mass, self.inverse_mass, self.dt = mass, mass.reciprocal(), dt
        self.trial_position, self.half_velocity = torch.empty_like(position), torch.empty_like(velocity)
        self.trial_velocity = torch.empty_like(velocity)
        self.coordinates = position.float().clone()
        self.n = len(position)
        self.blocks = triton.cdiv(self.n,128)
        self.needs = torch.empty(self.blocks,device=position.device,dtype=torch.int32)
        self.invalid = torch.empty_like(self.needs)
        self.kinetic = position.new_empty(self.blocks)
        self.fmax = self.coordinates.new_empty(self.blocks)
        self.flags = torch.full((6,), 2, dtype=torch.int32, device=position.device)
        self.ledger = torch.empty(16, dtype=torch.int32, device=position.device)
        self.history = position.new_empty(steps + 1, 4)
        self.history[0].copy_(observables(energy, force, velocity, mass))
        self.counter = torch.zeros(1, device=position.device, dtype=torch.int64)
        self.frame_every = frame_every
        self.frame_capacity = triton.cdiv(chunk_size, frame_every) if frame_every else 0
        self.frames = position.new_empty((self.frame_capacity, 2, self.n, 3))
        self.children = []
        self.loop = None

    @torch.no_grad()
    def _pre(self):
        nl = self.engine.neighbors
        _kick_drift[(self.blocks,)](self.position,self.velocity,self.force,self.inverse_mass,nl.reference,
            self.trial_position,self.half_velocity,self.coordinates,self.needs,self.invalid,
            self.n,.5*self.dt/MASS_VELOCITY_TO_EV,self.dt,(nl.skin*.5)**2,128,enable_fp_fusion=False)
        nl.select(self.coordinates)
        _pre_status[(1,)](self.needs,self.invalid,nl.status,self.flags,self.blocks,triton.next_power_of_2(self.blocks))

    @torch.no_grad()
    def _rebuild(self):
        neighbor = self.engine.neighbors
        neighbor.rebuild(self.coordinates)
        neighbor.select(self.coordinates)

    def _post(self):
        with torch.enable_grad():
            energy, force, _ = self.engine._evaluate(self.coordinates)
        with torch.no_grad():
            force = force.contiguous()
            _final_kick[(self.blocks,)](self.half_velocity,force,self.mass,self.inverse_mass,self.trial_velocity,
                self.kinetic,self.fmax,self.invalid,self.n,.5*self.dt/MASS_VELOCITY_TO_EV,128,enable_fp_fusion=False)
            _record[(1,)](energy,self.kinetic,self.fmax,self.invalid,self.engine.neighbors.status,self.flags,
                self.counter,self.history,.5*MASS_VELOCITY_TO_EV,2./(max(3,3*self.n-3)*KB_EV_K),self.blocks,
                triton.next_power_of_2(self.blocks),enable_fp_fusion=False)
            _commit[(triton.cdiv(3*self.n,256),)](self.trial_position,self.trial_velocity,force,
                self.position,self.velocity,self.force,self.flags,self.counter,
                self.frames if self.frame_every else self.position,self.n,256,self.frame_every,self.frame_capacity)

    def prepare(self):
        device = self.position.device
        p, v, f = self.position.clone(), self.velocity.clone(), self.force.clone()
        committed = self.counter.clone()
        def restore():
            self.position.copy_(p)
            self.velocity.copy_(v)
            self.force.copy_(f)
            self.counter.copy_(committed)
            self.coordinates.copy_(p)
            self._rebuild()
        stream = torch.cuda.Stream(device=device)
        stream.wait_stream(torch.cuda.current_stream(device))
        with torch.cuda.stream(stream):
            for _ in range(2):
                self._pre()
                self._rebuild()
                self._post()
                restore()
        torch.cuda.current_stream(device).wait_stream(stream)
        torch.cuda.synchronize(device)
        for method in (self._pre, self._rebuild, self._post):
            self.children.append(CapturedChild(method, stream))
            torch.cuda.synchronize(device)
        restore()
        self.engine.neighbors.check()
        pre, rebuild, post = self.children
        self.loop = ConditionalLoop(pre, post, self.flags, self.ledger, rebuild, self.engine.neighbors.status)

    def advance(self, count):
        self.loop.launch(count)
        return self.ledger.cpu().tolist()

    def close(self):
        if self.loop is not None:
            self.loop.close()
            self.loop = None
        for child in self.children:
            child.close()
        self.children.clear()
