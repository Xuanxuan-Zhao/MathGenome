import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.C01_03
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul

open Filter Set Topology

namespace FourVolumeAnalysis.AN02

variable {E F G ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem chain_rule [NormedAddCommGroup G] [NormedSpace ℝ G]
    {U : Set E} {V : Set F} {x : E} {f : E → F} {g : F → G}
    (hU : IsOpen U) (hx : x ∈ U) (hf : DifferentiableAt ℝ f x)
    (hv : f x ∈ interior V) (hg : DifferentiableAt ℝ g (f x)) :
    (∀ᶠ y in 𝓝 x, y ∈ U ∧ f y ∈ V) ∧
      HasFDerivAt (g ∘ f) ((fderiv ℝ g (f x)).comp (fderiv ℝ f x)) x := by
  exact ⟨(eventually_mem_set.mpr (hU.mem_nhds hx)).and
    (hf.continuousAt.preimage_mem_nhds (mem_interior_iff_mem_nhds.mp hv)),
    hg.hasFDerivAt.comp x hf.hasFDerivAt⟩

theorem finite_sum_rule {x : E} (s : Finset ι) (f : ι → E → F)
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    HasFDerivAt (∑ i ∈ s, f i) (∑ i ∈ s, fderiv ℝ (f i) x) x :=
  HasFDerivAt.sum fun i hi => (hf i hi).hasFDerivAt

theorem scalar_multiple_rule {x : E} {f : E → F} (c : ℝ) (hf : DifferentiableAt ℝ f x) :
    HasFDerivAt (fun y => c • f y) (c • fderiv ℝ f x) x :=
  hf.hasFDerivAt.const_smul c

theorem reciprocal_rule {U : Set E} {x : E} {q : E → ℝ}
    (hU : IsOpen U) (hx : x ∈ U) (hq : DifferentiableAt ℝ q x) (hne : q x ≠ 0) :
    HasFDerivAt (fun y => (q y)⁻¹) ((-(q x ^ 2)⁻¹) • fderiv ℝ q x) x ∧
    0 < |q x| / 2 ∧
    ∀ᶠ y in 𝓝 x, y ∈ U ∧ |q x| / 2 ≤ |q y| ∧
      (DifferentiableAt ℝ q y → DifferentiableAt ℝ (fun z => (q z)⁻¹) y) := by
  have hp := abs_pos.mpr hne
  refine ⟨(hasDerivAt_inv hne).comp_hasFDerivAt x hq.hasFDerivAt, half_pos hp, ?_⟩
  filter_upwards [hU.mem_nhds hx, hq.continuousAt.abs.eventually (lt_mem_nhds (half_lt_self hp))]
    with y hy h
  have ht : |q x| / 2 < |q y| := h
  exact ⟨hy, ht.le, fun hd =>
    ((hasDerivAt_inv (abs_pos.mp ((half_pos hp).trans ht))).comp_hasFDerivAt y
      hd.hasFDerivAt).differentiableAt⟩

theorem quotient_rule {x : E} {f : E → F} {q : E → ℝ}
    (hf : DifferentiableAt ℝ f x) (hq : DifferentiableAt ℝ q x) (hne : q x ≠ 0) :
    DifferentiableAt ℝ (fun y => (q y)⁻¹ • f y) x ∧
    ∀ h : E, fderiv ℝ (fun y => (q y)⁻¹ • f y) x h =
      (q x)⁻¹ • fderiv ℝ f x h - (fderiv ℝ q x h / q x ^ 2) • f x := by
  have hi := (reciprocal_rule isOpen_univ (mem_univ x) hq hne).1
  have hd := hi.smul hf.hasFDerivAt
  refine ⟨hd.differentiableAt, fun h => ?_⟩
  rw [show fderiv ℝ (fun y => (q y)⁻¹ • f y) x = _ from hd.fderiv]
  change (q x)⁻¹ • fderiv ℝ f x h + (-(q x ^ 2)⁻¹ * fderiv ℝ q x h) • f x = _
  rw [neg_mul, inv_mul_eq_div, neg_smul, sub_eq_add_neg]

end FourVolumeAnalysis.AN02
