import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MPeriodic
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MTorusSpace
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MTorusRademacher
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.FDeriv.Measurable

noncomputable section

open MeasureTheory
open scoped NNReal

namespace Geo05

/-- The quotient map does not increase the length of the displacement measured by
the chosen norm. Norm comparison then gives a global bound in the coordinate norm. -/
theorem flat_lift_lipschitz : MTorusRademacherSpec.LipschitzLift := by
  intro F L f hf
  obtain ⟨_, C, _, hC, hcomparison⟩ := planeNorm_comparison_max F
  refine ⟨L * ⟨C, hC.le⟩, LipschitzWith.of_dist_le_mul ?_⟩
  intro x y
  change dist (f (torusEquiv F (proj x))) (f (torusEquiv F (proj y))) ≤
    (L : ℝ) * C * dist x y
  rw [dist_eq_norm x y, mul_assoc]
  exact (hf _ _).trans <| mul_le_mul_of_nonneg_left
    ((flatDist_proj_le F x y).trans (hcomparison (x - y)).2) L.coe_nonneg

private theorem periodic_hasFDerivAt_of_proj_eq (φ : T → ℝ) {x y : E}
    {D : E →L[ℝ] ℝ} (hxy : proj y = proj x) (hx : HasFDerivAt (φ ∘ proj) D x) :
    HasFDerivAt (φ ∘ proj) D y := by
  obtain ⟨k, rfl⟩ := (proj_eq_iff y x).1 hxy
  let a : E := fun i => (k i : ℝ)
  have hperiod : (fun z : E => (φ ∘ proj) (z + a)) = φ ∘ proj := by
    funext z
    exact congrArg φ ((proj_eq_iff (z + a) z).2 ⟨k, rfl⟩)
  apply (hasFDerivAt_comp_add_right (f := φ ∘ proj) (x := x) (f' := D) a).1
  rwa [hperiod]

/-- Descend the coordinate derivatives through the fundamental cell. Translation
by a lattice vector preserves the entire derivative at a differentiability point. -/
theorem flat_differential_descent : MTorusRademacherSpec.DifferentialDescent := by
  intro F L f hf
  let φ : T → ℝ := f ∘ torusEquiv F
  obtain ⟨C, hLip⟩ : ∃ C : ℝ≥0, LipschitzWith C (φ ∘ proj) :=
    flat_lift_lipschitz F L f hf
  let g : T → EuclideanSpace ℝ (Fin 2) :=
    fun t => WithLp.toLp 2 (fun i => periodicPartial φ i t)
  have hrep : Measurable torusRepresentative :=
    measurable_subtype_coe.comp
      (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 2 => 0)).measurable
  have hg : Measurable g := by
    apply (WithLp.measurable_toLp 2 E).comp
    exact Measurable.of_eval fun i =>
      (measurable_fderiv_apply_const ℝ (φ ∘ proj) (Pi.single i 1)).comp hrep
  have hcoord (t : T) (i : Fin 2) : ‖WithLp.ofLp (g t) i‖ ≤ (C : ℝ) := by
    change ‖fderiv ℝ (φ ∘ proj) (torusRepresentative t) (Pi.single i 1)‖ ≤ (C : ℝ)
    calc
      _ ≤ ‖fderiv ℝ (φ ∘ proj) (torusRepresentative t)‖ * ‖(Pi.single i 1 : E)‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ _ := by
        rw [Pi.norm_single, norm_one, mul_one]
        exact norm_fderiv_le_of_lipschitz ℝ hLip
  have hb (t : T) : ‖g t‖ ≤ 2 * (C : ℝ) := by
    rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two, Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have h0 := pow_le_pow_left₀ (norm_nonneg _) (hcoord t 0) 2
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (hcoord t 1) 2
    change ‖WithLp.ofLp (g t) 0‖ ^ 2 + ‖WithLp.ofLp (g t) 1‖ ^ 2 ≤
      (2 * (C : ℝ)) ^ 2
    nlinarith [sq_nonneg (C : ℝ)]
  have hb_ae : ∀ᵐ t ∂haar, ‖g t‖ ≤ 2 * (C : ℝ) := Filter.Eventually.of_forall hb
  have hm : MemLp g 2 haar := MemLp.of_bound hg.aestronglyMeasurable _ hb_ae
  refine ⟨g, hg, fun _ _ => rfl, ⟨_, hb_ae⟩, hm.toLp g, hm.coeFn_toLp, ?_⟩
  have hdiff : ∀ᵐ x ∂(volume : Measure E), DifferentiableAt ℝ (φ ∘ proj) x :=
    hLip.ae_differentiableAt
  have hall : ∀ᵐ t ∂haar, ∀ x : E, proj x = t → DifferentiableAt ℝ (φ ∘ proj) x := by
    apply (ae_proj_iff _ 0).2
    filter_upwards [ae_mono Measure.restrict_le_self hdiff] with y hy x hx
    exact (periodic_hasFDerivAt_of_proj_eq φ hx hy.hasFDerivAt).differentiableAt
  filter_upwards [hm.coeFn_toLp, hall] with t ht hd x hx
  refine ⟨_, (hd x hx).hasFDerivAt, fun i => ?_⟩
  rw [ht]
  change fderiv ℝ (φ ∘ proj) x (Pi.single i 1) = periodicPartial φ i t
  rw [← hx, periodicPartial_proj]

end Geo05
