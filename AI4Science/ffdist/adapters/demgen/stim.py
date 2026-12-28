"""Module substitution: the certificate adapters `import stim`; with this directory
first on sys.path they get demgen's reimplementation instead of Stim. This is NOT
Stim. stim.__version__ reads 'demgen-<sha prefix>' and is recorded by every
adapter result, so the backend that produced a result is visible in its JSON.
"""
from stim_compat import (Circuit, CircuitInstruction, DetectorErrorModel,  # noqa: F401
                         GateTarget, __version__, target_rec)
