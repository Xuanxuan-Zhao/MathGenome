import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.D02_02
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.D02_01
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.C03_03
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.BanachPresentation

namespace JointAnalysis.AN07.D02_02
open TopologicalSpace D02_01Spec

theorem countableLimit : Spec.CountableLimit := by
  intro 𝕜 _ I _ _ _ _ E _ _ _ _ _ h a hid hcomp
  have : ∀ i, IsTopologicalAddGroup (E i) := fun i => (h i).1.choose
  have : ∀ i, ContinuousSMul 𝕜 (E i) := fun i => (h i).1.choose_spec.1
  have : ∀ i, MetrizableSpace (E i) := fun i => (h i).1.choose_spec.2.1
  have : ∀ i, LocallyConvexSpace ℝ (E i) := fun i => (h i).2
  have : MetrizableSpace (∀ i, E i) :=
    (C03_03.productFrechet 𝕜 I E h).1.choose_spec.2.1
  obtain ⟨_, _, ⟨⟨ha, hs⟩, hl⟩, hc, _⟩ :=
    D02_01.projectiveLimit.{_, _, _, 0} 𝕜 I E a hid hcomp
  exact ⟨⟨ha, hs, MetrizableSpace.subtype (limit a : Set (∀ i, E i)),
    hc (fun i => (h i).1.choose_spec.2.2)⟩, hl⟩

theorem banachIsomorphism : Spec.BanachIsomorphism := by
  intro 𝕜 E _ _ _ _ _ _ h p hm hp
  obtain ⟨H, a, ha, hid, hcomp, f, hf, he, _, _, hs⟩ :=
    BanachPresentation.presentation h p hm hp
  refine ⟨H, a, ha, hid, hcomp, ?_⟩
  let e := LinearEquiv.ofBijective f.toLinearMap ⟨he.injective, hs⟩
  have hi : Continuous e.symm := by
    apply he.isInducing.continuous_iff.mpr
    change Continuous (⇑e ∘ ⇑e.symm)
    rw [show ⇑e ∘ ⇑e.symm = id from funext e.apply_symm_apply]
    exact continuous_id
  exact ⟨⟨e, f.continuous, hi⟩, hf⟩

end JointAnalysis.AN07.D02_02
