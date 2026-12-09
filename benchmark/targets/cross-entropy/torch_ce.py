"""The tensor library's own cross-entropy, with label smoothing `0.1` and class probabilities.

Nothing is vendored: the target is the library's function, at the version the capture group pins.
"""

import torch


def cross_entropy(logits: torch.Tensor, target: torch.Tensor) -> torch.Tensor:
    return torch.nn.functional.cross_entropy(logits, target, label_smoothing=0.1)
