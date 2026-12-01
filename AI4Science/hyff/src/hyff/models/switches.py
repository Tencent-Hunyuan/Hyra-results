"""Cutoff envelopes used by the SO(3) flagship equations."""

def quintic(distance, cutoff, width):
    """C^2 quintic switch: 1 below cutoff - width, 0 at and above cutoff."""
    x = ((cutoff - distance) / width).clamp(0.0, 1.0)
    return x.pow(3) * (10.0 - 15.0 * x + 6.0 * x.square())


def septic(distance, cutoff, width):
    """Exact C^3 septic switch: s(0)=s'(0)=s''(0)=s'''(0)=0, s(1)=1, s'(1)=s''(1)=s'''(1)=0."""
    x = ((cutoff - distance) / width).clamp(0.0, 1.0)
    return x.pow(4) * (35.0 - 84.0 * x + 70.0 * x.square() - 20.0 * x.pow(3))


def shell_switch(name):
    if name == 'c2':
        return quintic
    if name == 'c3':
        return septic
    raise ValueError(f"Unknown cutoff switch {name!r}")
