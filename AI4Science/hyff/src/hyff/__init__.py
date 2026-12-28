"""HyFF v1.5: machine-learning force fields for molecules and materials.

    import hyff
    model = hyff.load("mat-pro")   # or "mat-flash", "mol-pro", "mol-flash", "presto".."largo"
    energy, forces = model.energy_forces(positions, numbers, cell=cell)
    energy, forces, stress = model.energy_forces_stress(positions, numbers, cell)

See README.md for fast engines, molecular dynamics, batched inference, stress/virials,
the ASE calculator (``hyff.HyFFCalculator``, needs ase), TorchSim integration
(``hyff.HyFFTorchSimModel``), LAMMPS bridge (``hyff.lammps``), and fine-tuning
(``hyff.finetune``).
"""

__version__ = '1.5.0'

__all__ = [
    'load', 'create_engine', 'Simulation', 'predict_batch', 'finetune', 'merge_lora',
    'Model', 'Engine', 'MODELS',
    'stress_to_virial', 'virial_to_stress', 'voigt_to_tensor', 'tensor_to_voigt',
]


def __getattr__(name):
    # Importing hyff stays free of torch and CUDA until an API object is used.
    if name in {'load', 'create_engine', 'Simulation', 'predict_batch', 'Model', 'Engine'}:
        from hyff import api
        value = getattr(api, name)
    elif name == 'finetune':
        from hyff.finetuning import finetune as value
    elif name == 'merge_lora':
        from hyff.lora import merge_lora as value
    elif name == 'HyFFCalculator':
        # Not in __all__: it needs the optional ase package.
        from hyff.calculator import HyFFCalculator as value
    elif name == 'HyFFTorchSimModel':
        # Optional TorchSim wrapper (torch-sim-atomistic).
        from hyff.torchsim import HyFFTorchSimModel as value
    elif name in {'stress_to_virial', 'virial_to_stress', 'voigt_to_tensor', 'tensor_to_voigt'}:
        from hyff import graph
        value = getattr(graph, name)
    elif name == 'MODELS':
        from hyff.registry import MODELS as value
    else:
        raise AttributeError(f'module {__name__!r} has no attribute {name!r}')
    globals()[name] = value
    return value


def __dir__():
    return sorted(set(globals()) | set(__all__) | {'HyFFCalculator', 'HyFFTorchSimModel'})
