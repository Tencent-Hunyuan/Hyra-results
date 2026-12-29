"""Device capability helpers: distinguish NVIDIA CUDA from AMD ROCm (HIP)."""
from __future__ import annotations


def is_rocm() -> bool:
    """Return True when running on a PyTorch ROCm/HIP build (AMD GPU)."""
    import torch
    return bool(getattr(torch.version, 'hip', None))


def is_nvidia_cuda(device) -> bool:
    """Return True when ``device`` targets an NVIDIA CUDA GPU (not CPU and not AMD ROCm)."""
    if isinstance(device, str):
        if not device.lower().startswith('cuda'):
            return False
        import torch
        if torch.device(device).type != 'cuda':
            return False
        return not is_rocm()
    import torch
    dev = device if isinstance(device, torch.device) else torch.device(device)
    return dev.type == 'cuda' and not is_rocm()
