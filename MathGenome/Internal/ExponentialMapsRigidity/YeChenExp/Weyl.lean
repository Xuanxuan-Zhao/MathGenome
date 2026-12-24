import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Weyl
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Mollify
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Tactic.LinearCombination

open Filter Set
open scoped ContDiff Topology

noncomputable section

namespace YeChenExp.Weyl

open Mollify

private theorem smallRadii_neBot : Filter.NeBot smallRadii := by
  apply (Filter.map_neBot_iff (Subtype.val : Radius → ℝ)).mp
  change NeBot (map ((↑) : Ioi (0 : ℝ) → ℝ)
    (comap ((↑) : Ioi (0 : ℝ) → ℝ) (𝓝 0)))
  rw [subtype_coe_map_comap]
  exact nhdsGT_neBot 0

theorem holomorphic_of_continuous : Specs.YeChenExp.Weyl.holomorphic_of_continuous_type := by
  intro U u hu hweak
  have hU := hweak.1
  let _ := smallRadii_neBot
  have hsmooth (r : Radius) : DifferentiableOn ℂ (localSmooth U r u) (innerDomain U r) := by
    intro z hz
    have hr : DifferentiableAt ℝ (localSmooth U r u) z :=
      DifferentiableWithinAt.differentiableAt
        ((smooth_locally_integrable hU hweak.2.1 r).differentiableOn (by simp) z hz)
        ((isOpen_innerDomain U r).mem_nhds hz)
    have hcr := commute_weak_dbar hweak r z hz
    have hzero : Specs.YeChenExp.Mollify.localSmooth U r (0 : ℂ → ℂ) z = 0 := by
      simp [Specs.YeChenExp.Mollify.localSmooth, Specs.YeChenExp.Mollify.smooth]
    rw [hzero, Specs.YeChenExp.WeakData.wirtingerBar] at hcr
    have hadd : fderiv ℝ (localSmooth U r u) z 1 +
        Complex.I * fderiv ℝ (localSmooth U r u) z Complex.I = 0 := by
      exact (div_eq_zero_iff.mp hcr).resolve_right (by norm_num)
    apply DifferentiableAt.differentiableWithinAt
    refine differentiableAt_complex_iff_differentiableAt_real.mpr ⟨hr, ?_⟩
    rw [smul_eq_mul]
    linear_combination (-Complex.I) * hadd +
      (fderiv ℝ (localSmooth U r u) z Complex.I) * Complex.I_sq
  refine ⟨hU, fun z hz => ?_⟩
  obtain ⟨K, ⟨hzK, hK⟩, hKU⟩ :=
    (compact_basis_nhds z).mem_iff.mp (hU.mem_nhds hz)
  have hconv := (tendsto_uniformly_on_compacts hU hu K hK hKU).tendstoLocallyUniformlyOn
  have hsub : interior K ⊆ K := interior_subset
  have hd := (hconv.mono hsub).differentiableOn
    ((eventually_subset_innerDomain hU hK hKU).mono fun r h => (hsmooth r).mono (hsub.trans h))
    isOpen_interior
  exact hd.differentiableAt (interior_mem_nhds.mpr hzK)

theorem sphere_vector_field_polynomial :
    Specs.YeChenExp.Weyl.sphere_vector_field_polynomial_type := by
  intro V hV
  have hf : Differentiable ℂ V.finite := fun z => (hV .finite).2 z (mem_univ z)
  have hW : ContinuousAt (vectorInChart .reciprocal V) 0 :=
    ((hV .reciprocal).2 0 (mem_univ 0)).continuousAt
  let d := dslope V.finite 0
  let g := dslope d 0
  have hd : Differentiable ℂ d :=
    differentiableOn_univ.mp
      ((Complex.differentiableOn_dslope univ_mem).mpr hf.differentiableOn)
  have hg : Differentiable ℂ g :=
    differentiableOn_univ.mp
      ((Complex.differentiableOn_dslope univ_mem).mpr hd.differentiableOn)
  have hpoly (z : ℂ) : V.finite z = V.finite 0 + d 0 * z + g z * z ^ 2 := by
    have h₁ : z * d z = V.finite z - V.finite 0 := by
      simpa [d, smul_eq_mul] using sub_smul_dslope V.finite 0 z
    have h₂ : z * g z = d z - d 0 := by
      simpa [g, smul_eq_mul] using sub_smul_dslope d 0 z
    linear_combination -h₁ - z * h₂
  have hinv : Tendsto (fun z : ℂ => z⁻¹) (Bornology.cobounded ℂ) (𝓝 0) :=
    tendsto_inv₀_cobounded
  have hrec := (hW.tendsto.comp hinv).neg
  have hlimit : Tendsto g (Bornology.cobounded ℂ) (𝓝 (-V.atInfinity)) := by
    have hdec := (hrec.sub (hinv.const_mul (d 0))).sub ((hinv.pow 2).const_mul (V.finite 0))
    have hfun : Tendsto
        (fun z : ℂ => -(vectorInChart .reciprocal V z⁻¹) - d 0 * z⁻¹ -
          V.finite 0 * (z⁻¹) ^ 2) (Bornology.cobounded ℂ) (𝓝 (-V.atInfinity)) := by
      simpa [Function.comp_def, vectorInChart, Specs.YeChenExp.WeakData.vectorInChart] using hdec
    refine hfun.congr' ?_
    filter_upwards [Bornology.eventually_ne_cobounded (0 : ℂ)] with z hz
    simp only [vectorInChart, Specs.YeChenExp.WeakData.vectorInChart, inv_eq_zero,
      ite_eq_right hz, inv_inv, neg_mul, neg_neg]
    rw [hpoly]
    field_simp
    ring
  refine ⟨d 0, fun z => ?_⟩
  have hconst := hg.apply_eq_of_tendsto_cocompact z
    (Metric.cobounded_eq_cocompact (α := ℂ) ▸ hlimit)
  rw [hpoly, hconst, neg_mul, ← sub_eq_add_neg]

theorem sphere_vector_field_eq_zero :
    Specs.YeChenExp.Weyl.sphere_vector_field_eq_zero_type := by
  intro V a ha hV h₀ hₐ hinfty
  obtain ⟨b, hb⟩ := sphere_vector_field_polynomial V hV
  simp only [h₀, hinfty, zero_add, zero_mul, sub_zero] at hb
  have hb₀ : b = 0 := (mul_eq_zero.mp ((hb a).symm.trans hₐ)).resolve_right ha
  cases V with
  | mk f c =>
    change c = 0 at hinfty
    subst c
    congr
    funext z
    simpa [hb₀] using hb z

theorem normalized_weak_vector_field_eq_zero :
    Specs.YeChenExp.Weyl.normalized_weak_vector_field_eq_zero_type := by
  intro V hcont hweak ⟨h₀, hₐ, hinfty⟩
  apply sphere_vector_field_eq_zero V normalizationMark ?_
    (fun c => holomorphic_of_continuous (hcont c).continuousOn (hweak c)) h₀ hₐ hinfty
  exact mul_ne_zero (by
    exact_mod_cast mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) Real.pi_ne_zero) Complex.I_ne_zero

end YeChenExp.Weyl
