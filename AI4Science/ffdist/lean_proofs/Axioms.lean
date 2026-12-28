import CDCertAll
open CDCert
-- Each top theorem proves the frozen statement verbatim (the type is the Stmt_* constant).
example : Stmt_nodeSound := stmt_nodeSound
example : Stmt_nodeSoundCl := stmt_nodeSoundCl
example : Stmt_orbitCover := stmt_orbitCover
example : Stmt_orbitCoverCl := stmt_orbitCoverCl
example : Stmt_symWitness := stmt_symWitness
example : Stmt_symWitnessCl := stmt_symWitnessCl
example : Stmt_transfer := stmt_transfer
example : Stmt_puncture := stmt_puncture
example : Stmt_chain := stmt_chain
example : Stmt_chainCl := stmt_chainCl
#print axioms stmt_nodeSound
#print axioms stmt_nodeSoundCl
#print axioms stmt_orbitCover
#print axioms stmt_orbitCoverCl
#print axioms stmt_symWitness
#print axioms stmt_symWitnessCl
#print axioms stmt_transfer
#print axioms stmt_puncture
#print axioms stmt_chain
#print axioms stmt_chainCl
#print axioms toy_bound
#print axioms CDCert.Cols.checkChunk_sound
#print axioms CDCert.chk_sound
#print axioms CDCert.checkAll_sound
#print axioms CDCert.checkAll_soundCl
#print axioms CDCert.transferOK_sound
#print axioms CDCert.fullCheck_sound
example : CDCert.Fast.Stmt_touch := CDCert.Fast.stmt_touch
example : CDCert.Fast.Stmt_restore := CDCert.Fast.stmt_restore
example : CDCert.Fast.Stmt_nodeSound := CDCert.Fast.stmt_nodeSound
example : CDCert.Fast.Stmt_chunkSound := CDCert.Fast.stmt_chunkSound
#print axioms CDCert.Fast.stmt_touch
#print axioms CDCert.Fast.stmt_restore
#print axioms CDCert.Fast.stmt_nodeSound
#print axioms CDCert.Fast.stmt_chunkSound
example : CDCert.Fast.Stmt_streamSound := CDCert.Fast.stmt_streamSound
example : CDCert.Fast.Stmt_streamSoundCl := CDCert.Fast.stmt_streamSoundCl
example : CDCert.Fast.Stmt_streamFullSound := CDCert.Fast.stmt_streamFullSound
#print axioms CDCert.Fast.stmt_streamSound
#print axioms CDCert.Fast.stmt_streamSoundCl
#print axioms CDCert.Fast.stmt_streamFullSound
example : CDCert.Stmt_punctSound := CDCert.stmt_punctSound
example : CDCert.Stmt_streamPunctSound := CDCert.stmt_streamPunctSound
#print axioms CDCert.stmt_punctSound
#print axioms CDCert.stmt_streamPunctSound
