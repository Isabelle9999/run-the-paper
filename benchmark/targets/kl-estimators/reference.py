"""The KL estimate of every token as a library would write it, at the spec's default reading.

The estimator `k3`, unclamped. Each clause's value is a node of the graph, so a separation
localizes at it: the log ratio, `k3` of it, which at the default reading is the estimate.
"""

import torch


def kl_estimate(logp: torch.Tensor, logpRef: torch.Tensor) -> torch.Tensor:
    d = logpRef - logp
    return (torch.exp(d) - 1) - d
