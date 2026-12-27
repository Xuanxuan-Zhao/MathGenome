import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.EquicontinuousTests
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.TensorTopology
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.C02_02

namespace JointAnalysis.AN07.EquicontinuousTests
open TensorTopologySpec TensorTopology D03_01Spec TensorEstimatesSpec

theorem diskCriterion : EquicontinuousTestsSpec.diskCriterion := by
  intro 𝕜 E _ _ _ _ h A
  let := h.1
  let := h.2
  let := IsTopologicalAddGroup.rightUniformSpace E
  have : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  let f : A → E →ₗ[𝕜] 𝕜 := fun φ => φ.val.toLinearMap
  have H := ((norm_withSeminorms 𝕜 𝕜).equicontinuous_TFAE f).out 2 4
  constructor
  · intro ha
    obtain ⟨p, hp, hb⟩ := H.mp ha ()
    exact ⟨p, hp, fun φ hφ x => hb ⟨φ, hφ⟩ x⟩
  · rintro ⟨p, hp, hb⟩
    exact H.mpr fun _ => ⟨p, hp, fun φ x => hb φ.property x⟩

theorem uniformConvergence : EquicontinuousTestsSpec.uniformConvergence := by
  intro 𝕜 E F I _ _ _ _ _ _ _ hE hF l v u
  rw [(withFamily false 𝕜 E F).tendsto_nhds v u]
  constructor
  · intro hv A B ha hb r hr
    obtain ⟨p, hp, hA⟩ := (diskCriterion hE A).mp ha
    obtain ⟨q, hq, hB⟩ := (diskCriterion hF B).mp hb
    filter_upwards [hv (⟨p,hp⟩,⟨q,hq⟩) r hr] with i hi φ hφ ψ hψ
    erw [← map_sub (D03_01.productEval φ ψ) (v i) u]
    rw [family_apply] at hi
    exact lt_of_le_of_lt (TensorEstimates.eval_le_injective p q
      (φ := φ) (ψ := ψ) (hA hφ) (hB hψ) (v i - u)) hi
  · intro hv a r hr
    let p := a.1.val
    let q := a.2.val
    have H := hv (dualDisk p) (dualDisk q)
      ((diskCriterion hE _).mpr ⟨p,a.1.property,Set.Subset.rfl⟩)
      ((diskCriterion hF _).mpr ⟨q,a.2.property,Set.Subset.rfl⟩)
      (r / 2) (half_pos hr)
    filter_upwards [H] with i hi
    rw [family_apply]
    refine lt_of_le_of_lt ?_ (half_lt_self hr)
    refine csSup_le (s := tests p q (v i - u))
      ⟨0, (TensorEstimates.testBounds p q _).1⟩ ?_
    rintro _ ⟨φ,hφ,ψ,hψ,rfl⟩
    erw [map_sub (D03_01.productEval φ ψ) (v i) u]
    exact (hi φ hφ ψ hψ).le

private theorem continuous_maximum {𝕜 E I : Type*} [RCLike 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [TopologicalSpace E] (s : Finset I) (f : I → Seminorm 𝕜 E)
    (hf : ∀ i, Continuous (f i)) : Continuous (s.sup f : Seminorm 𝕜 E) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty]
    exact continuous_const (y := (0 : ℝ))
  | @insert i s hi ih =>
    rw [Finset.sup_insert]
    exact (hf i).max ih

theorem singleBound : EquicontinuousTestsSpec.singleBound := by
  intro 𝕜 E F _ _ _ _ _ _ _ L
  obtain ⟨s,C,hC,hb⟩ := (C02_02.seminormCriterion (withFamily false 𝕜 E F)
    ((normSeminorm 𝕜 𝕜).comp L.toLinearMap)).mp (continuous_norm.comp L.continuous)
  let p := s.sup fun a => a.1.val
  let q := s.sup fun a => a.2.val
  have hp : Continuous p := continuous_maximum s _ fun a => a.1.property
  have hq : Continuous q := continuous_maximum s _ fun a => a.2.property
  let j : Pair 𝕜 E F := (⟨p,hp⟩,⟨q,hq⟩)
  have hle : s.sup (family false 𝕜 E F) ≤ family false 𝕜 E F j := by
    refine Finset.sup_le fun a ha u => ?_
    rw [family_apply, family_apply]
    exact TensorEstimates.injectiveMono _ _ p q
      (Finset.le_sup (f := fun i => i.1.val) ha)
      (Finset.le_sup (f := fun i => i.2.val) ha) u
  refine ⟨p,q,C,hp,hq,hC,fun u => (hb u).trans ?_⟩
  have hu := hle u
  rw [family_apply] at hu
  exact mul_le_mul_of_nonneg_left hu hC.le

end JointAnalysis.AN07.EquicontinuousTests
