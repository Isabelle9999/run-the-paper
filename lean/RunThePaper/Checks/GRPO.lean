import RunThePaper.Spec.GRPO

/-!
# Checks of the GRPO spec

The records of `grpoObjective` are pinned: a change to a variant, a clause's evidence or a property
changes this output and fails the build.
-/

open RunThePaper.GRPO

/--
info: {"default":"true","id":"rtp:RunThePaper.GRPO.grpoObjective:v:lengthNorm","options":["false","true"],"reason":"implementation"}
{"default":"true","id":"rtp:RunThePaper.GRPO.grpoObjective:v:stdNorm","options":["false","true"],"reason":"implementation"}
{"default":"false","id":"rtp:RunThePaper.GRPO.grpoObjective:v:stdSample","options":["false","true"],"reason":"ambiguous"}
{"default":"1/5","id":"rtp:RunThePaper.GRPO.grpoObjective:v:clip","options":["1/5","none"],"reason":"ambiguous"}
{"default":"1/25","id":"rtp:RunThePaper.GRPO.grpoObjective:v:kl","options":["1/25","none"],"reason":"implementation"}
{"evidence":"paper_supported","id":"rtp:RunThePaper.GRPO.grpoObjective:c1","kind":"equation","lean":"RunThePaper.GRPO.groupMean","source":{"locator":"sec. 4.1.2","quoteHash":"0e9ef574d0864b1852f6429ad00dd1adf5be7df01b9f3980eaa553aa42e28662"},"text":"the group mean of the rewards","variants":[]}
{"evidence":"ambiguous","id":"rtp:RunThePaper.GRPO.grpoObjective:c2","kind":"equation","lean":"RunThePaper.GRPO.groupStd","source":{"locator":"sec. 4.1.2","quoteHash":"0e9ef574d0864b1852f6429ad00dd1adf5be7df01b9f3980eaa553aa42e28662"},"text":"the group standard deviation of the rewards","variants":["rtp:RunThePaper.GRPO.grpoObjective:v:stdSample"]}
{"evidence":"paper_supported","id":"rtp:RunThePaper.GRPO.grpoObjective:c3","kind":"equation","lean":"RunThePaper.GRPO.advantage","source":{"locator":"sec. 4.1.2","quoteHash":"5bad1590cfa90e2de6c082226b45e6f793353ae95dd8042252b1f3734f366e85"},"text":"the advantage of every token of an output is its normalized reward","variants":["rtp:RunThePaper.GRPO.grpoObjective:v:stdNorm"]}
{"evidence":"paper_supported","id":"rtp:RunThePaper.GRPO.grpoObjective:c4","kind":"equation","lean":"RunThePaper.GRPO.ratio","source":{"locator":"sec. 4.1.1, eq. 1","quoteHash":"f7e650d9a699ee4af1830f6a162447dc05a25ad4c4203e817ac3e4cfb2496978"},"text":"the importance ratio of the current and the old policy","variants":[]}
{"evidence":"paper_supported","id":"rtp:RunThePaper.GRPO.grpoObjective:c5","kind":"equation","lean":"RunThePaper.GRPO.surrogate","source":{"locator":"eq. 3","quoteHash":"f50e27d8589a1db0c79690feeec77d8afd1efc228e2b036a01fe18b93a48c22f"},"text":"the clipped surrogate","variants":["rtp:RunThePaper.GRPO.grpoObjective:v:clip"]}
{"evidence":"inferred","id":"rtp:RunThePaper.GRPO.grpoObjective:c6","kind":"hyperparameter","lean":null,"source":{"locator":"sec. 4.1.1","quoteHash":"c911516722092620e9bbfb34bc4d8c5c68a24df72de5dfa2dfd5e259015861ff"},"text":"the clipping epsilon","variants":["rtp:RunThePaper.GRPO.grpoObjective:v:clip"]}
{"evidence":"paper_supported","id":"rtp:RunThePaper.GRPO.grpoObjective:c7","kind":"equation","lean":"RunThePaper.GRPO.klEstimate","source":{"locator":"eq. 4","quoteHash":"f01426f9e431457e592b00a7a30a8c15f2fca28b884b964fdfdb82cfc48b3c65"},"text":"the KL estimator","variants":[]}
{"evidence":"paper_supported","id":"rtp:RunThePaper.GRPO.grpoObjective:c8","kind":"equation","lean":"RunThePaper.GRPO.tokenTerm","source":{"locator":"eq. 3","quoteHash":"8ca5829ef10ff130070aa9c0a950ee3df8d463fe94f024c6e9cc4c303567d4fd"},"text":"the KL term is subtracted from each token's surrogate","variants":["rtp:RunThePaper.GRPO.grpoObjective:v:kl"]}
{"evidence":"paper_supported","id":"rtp:RunThePaper.GRPO.grpoObjective:c9","kind":"hyperparameter","lean":null,"source":{"locator":"sec. 4.2","quoteHash":"9ede6e80e2b05ca68820b339b0dd13a3be934d246a22450d6e7a212f50f3af23"},"text":"the KL coefficient","variants":["rtp:RunThePaper.GRPO.grpoObjective:v:kl"]}
{"evidence":"paper_supported","id":"rtp:RunThePaper.GRPO.grpoObjective:c10","kind":"equation","lean":"RunThePaper.GRPO.grpoObjective","source":{"locator":"eq. 3","quoteHash":"9588746eab387f4395131f65c0e61fdca44c5a55ecfd2bdfe2a79385956b4460"},"text":"the mean over an output's tokens","variants":["rtp:RunThePaper.GRPO.grpoObjective:v:lengthNorm"]}
{"evidence":"paper_supported","id":"rtp:RunThePaper.GRPO.grpoObjective:c11","kind":"equation","lean":"RunThePaper.GRPO.grpoObjective","source":{"locator":"eq. 3","quoteHash":"9588746eab387f4395131f65c0e61fdca44c5a55ecfd2bdfe2a79385956b4460"},"text":"the mean over the group's outputs","variants":[]}
{"evidence":"inferred","id":"rtp:RunThePaper.GRPO.grpoObjective:c12","kind":"step","lean":"RunThePaper.GRPO.grpoObjective","source":{"locator":"eq. 3","quoteHash":"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"},"text":"a mask of ones and zeros marks each output's tokens, and its sum is the output's length","variants":["rtp:RunThePaper.GRPO.grpoObjective:v:lengthNorm"]}
{"evidence":"unresolved","id":"rtp:RunThePaper.GRPO.grpoObjective:c13","kind":"constraint","lean":null,"source":{"locator":"sec. 4.1.2","quoteHash":"0e9ef574d0864b1852f6429ad00dd1adf5be7df01b9f3980eaa553aa42e28662"},"text":"the advantage of a group whose rewards are all equal, which divides by a standard deviation of zero","variants":[]}
{"axioms":["Classical.choice","Quot.sound","propext"],"id":"rtp:RunThePaper.GRPO.grpoObjective:p1","lean":"RunThePaper.GRPO.paper_eq","statement":"∀ {α : Type} [inst : Context α] (ε : ℚ) {g t : ℕ} (logp logpOld logpRef : TorchLean.Tensor α [g, t]) (reward : TorchLean.Tensor α [g]) (mask : TorchLean.Tensor α [g, t]),\n  RunThePaper.GRPO.grpoObjective\n      (have __src := RunThePaper.GRPO.paper;\n      { lengthNorm := __src.lengthNorm, stdNorm := __src.stdNorm, stdSample := __src.stdSample, clip := Option.some ε, kl := __src.kl })\n      logp logpOld logpRef reward mask =\n    RunThePaper.GRPO.paperObjective ε logp logpOld logpRef reward mask","status":"proved"}
{"axioms":["Classical.choice","Quot.sound","propext"],"id":"rtp:RunThePaper.GRPO.grpoObjective:p2","lean":"RunThePaper.GRPO.drGrpo_eq","statement":"∀ {α : Type} [inst : Context α] {g t : ℕ} (stdSample : Bool) (clip : Option ℚ) (logp logpOld logpRef : TorchLean.Tensor α [g, t]) (reward : TorchLean.Tensor α [g]) (mask : TorchLean.Tensor α [g, t]), RunThePaper.GRPO.grpoObjective { lengthNorm := Bool.false, stdNorm := Bool.false, stdSample := stdSample, clip := clip, kl := Option.none } logp logpOld logpRef reward mask = RunThePaper.GRPO.drGrpoObjective clip logp logpOld reward mask","status":"proved"}
{"axioms":["Classical.choice","Quot.sound","propext"],"id":"rtp:RunThePaper.GRPO.grpoObjective:p3","lean":"RunThePaper.GRPO.clip_bounds","statement":"∀ (ε : ℚ), (0 : ℚ) ≤ ε → ∀ (r : ℝ), (1 : ℝ) - ↑ε ≤ RunThePaper.GRPO.clipRatio ε r ∧ RunThePaper.GRPO.clipRatio ε r ≤ (1 : ℝ) + ↑ε","status":"proved"}
{"axioms":["Classical.choice","Quot.sound","propext"],"id":"rtp:RunThePaper.GRPO.grpoObjective:p4","lean":"RunThePaper.GRPO.kl_nonneg","statement":"∀ (logp logpRef : ℝ), (0 : ℝ) ≤ RunThePaper.GRPO.klEstimate logp logpRef","status":"proved"}
-/
#guard_msgs in #rtp_entries grpoObjective
