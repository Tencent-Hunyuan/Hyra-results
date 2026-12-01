"""Shared equivariant flagship family for materials and molecules."""
from .model import FlagshipPotential, build_model

__all__ = ["FlagshipPotential", "build_model", "open_flagship_engine"]


def __getattr__(name):
    if name == "open_flagship_engine":
        from .engine import open_flagship_engine
        return open_flagship_engine
    raise AttributeError(name)
