import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ReducedMassCancellation
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.GrowthContractions
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
open scoped Manifold ContDiff Topology
open MeasureTheory Filter Set
namespace IndexGeometry.GEO12.ReducedMassCancellation
open Geometry RicciFlow ReducedLimit
local instance (M : Manifold) : MeasurableSpace M := borel M

private theorem estimate (r p c R u z D : ℝ) (hp : p ≤ r*c) (hc : r*c ≤ r)
    (hR : |R| ≤ D) (hu : 0 ≤ u) :
    |-p*z + R*(p-r*c)*u + z*r| ≤ (|z| + D*u)*(r-p) := by
  rw [show -p*z + R*(p-r*c)*u + z*r = z*(r-p) + R*(p-r*c)*u by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hp.trans hc)), abs_mul, abs_mul,
    abs_of_nonpos (sub_nonpos.mpr hp), abs_of_nonneg hu, add_mul]
  apply add_le_add le_rfl
  rw [mul_right_comm D]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul hR (by linarith) (by linarith) ((abs_nonneg _).trans hR)) hu


private theorem spatial {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {v : X → ℝ} (hv : Integrable v μ)
    {ε : ℕ → ℝ} (he : Tendsto ε atTop (𝓝 0))
    {A : ℝ} {E : ℕ → ℝ}
    (h : ∀ k, ∃ F : X → ℝ, Integrable F μ ∧ E k = (∫ x, F x ∂μ) ∧
      ∀ x, ‖F x‖ ≤ A * v x ∧ ‖F x‖ ≤ A * (2 * ε k)) :
    (∀ k, ‖E k‖ ≤ A * ∫ x, v x ∂μ) ∧ Tendsto E atTop (𝓝 0) := by
  choose F hi hiE hb using h
  constructor
  · intro k
    rw [hiE, ← integral_const_mul]
    exact norm_integral_le_of_norm_le (hv.const_mul A)
      (Eventually.of_forall fun x => (hb k x).1)
  · rw [show E = fun k => ∫ x, F k x ∂μ from funext hiE]
    have ht : Tendsto (fun k => A * (2 * ε k)) atTop (𝓝 0) := by
      simpa using (he.const_mul 2).const_mul A
    have hlim := tendsto_integral_of_dominated_convergence (F := F)
      (f := fun _ => (0 : ℝ)) _ (fun k => (hi k).aestronglyMeasurable) (hv.const_mul A)
      (fun k => Eventually.of_forall fun x => (hb k x).1)
      (Eventually.of_forall fun x => squeeze_zero_norm (fun k => (hb k x).2) ht)
    simpa using hlim

theorem cancellation : Specs.IndexGeometry.GEO12.ReducedMassCancellation.cancellation := by
  intro M g V f m v hm a b C hab hb hC η hn hη hs ε he he0 P c hcont hz hp H hH hsum δ hδ
  let D : ℝ := M.dim * (M.dim * |C|)
  have hD : 0 ≤ D := by unfold D; positivity
  let A := fun t => |deriv η t| + D * η t
  let E := fun k t => H k t + deriv η t * m
  have hcompact : HasCompactSupport η :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hs
  have ider : Integrable (deriv η) :=
    (hη.continuous_deriv le_rfl).integrable_of_hasCompactSupport hcompact.deriv
  have iη : Integrable η := hη.continuous.integrable_of_hasCompactSupport hcompact
  have iA : Integrable A := ider.abs.add (iη.const_mul D)
  have iE (k) : IntegrableOn (E k) (Iio 0) :=
    (hH k).add (ider.mul_const m).integrableOn
  have hzero : (∫ t in Iio 0, deriv η t) = 0 := by
    rw [← integral_Iic_eq_integral_Iio, hcompact.integral_Iic_deriv_eq hη]
    exact image_eq_zero_of_notMem_tsupport fun h => hb.not_ge (hs h).2
  have aux : ∀ᵐ t ∂volume.restrict (Iio (0 : ℝ)),
      (∀ k, ‖E k t‖ ≤ A t * m) ∧ Tendsto (fun k => E k t) atTop (𝓝 0) := by
    filter_upwards [ae_restrict_mem measurableSet_Iio, ae_all_iff.mpr hsum] with t ht h
    obtain ⟨hv, iv, hmass⟩ := hm t ht
    have eqm : (∫ x, v t x ∂(V t).measure.μ) = m := hmass
    refine (spatial (E := fun k => E k t) iv he0 (A := A t) ?_).imp
      (fun h => by rw [eqm] at h; exact h) id
    intro k
    obtain ⟨S, ρ, _, total, hi, hEq⟩ := h k
    let F := fun (i : S) (x : M) =>
      let r := v t x;
      -P k r * deriv η t * ρ i x +
        scalar (g t) x * (P k r - r * c k r) * (η t * ρ i x) -
        c k r * (η t * d (ρ i) x (gradient (g t) (v t) x))
    have iF : ∀ i, Integrable (F i) (V t).measure.μ := hi
    have isum := integrable_finsetSum Finset.univ (fun i _ => iF i)
    refine ⟨fun x => (∑ i, F i x) + deriv η t * v t x,
      isum.add (iv.const_mul _), ?_, ?_⟩
    · rw [integral_add isum (iv.const_mul _), integral_finsetSum _ (fun i _ => iF i),
        integral_const_mul, eqm]
      exact congrArg (· + deriv η t * m) hEq
    intro x
    obtain ⟨h0, h1, h2, h3⟩ := hp k _ (hv x)
    have ha : 0 ≤ A t := add_nonneg (abs_nonneg _) (mul_nonneg hD (hn t))
    suffices hbound : ‖(∑ i, F i x) + deriv η t * v t x‖ ≤ A t * (v t x - P k (v t x)) from
      ⟨hbound.trans (mul_le_mul_of_nonneg_left (sub_le_self _ h0) ha),
        hbound.trans (mul_le_mul_of_nonneg_left h3 ha)⟩
    rw [Real.norm_eq_abs]
    by_cases ht' : t ∈ Icc a b
    · have hR : |scalar (g t) x| ≤ D := by
        refine (GrowthContractions.scalar_le (g t) x).trans ?_
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          ((hC t ht' x).trans (le_abs_self C)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
      have hcollect : (∑ i, F i x) =
          -P k (v t x) * deriv η t +
          scalar (g t) x * (P k (v t x) - v t x * c k (v t x)) * η t := by
        by_cases hlevel : ε k ≤ v t x
        · obtain ⟨hsumρ, hd⟩ := total x ht' hlevel
          simp only [F, Finset.sum_sub_distrib, Finset.sum_add_distrib,
            ← Finset.mul_sum, hsumρ, hd, mul_zero, mul_one, sub_zero]
        · obtain ⟨hP, hc⟩ := hz k _ ⟨hv x, le_of_not_ge hlevel⟩
          simp [F, hP, hc]
      rw [hcollect]
      exact estimate _ _ _ _ _ _ _ h1 h2 hR (hn t)
    · have hout : t ∉ tsupport η := fun h => ht' (hs h)
      simp [F, A, image_eq_zero_of_notMem_tsupport hout, deriv_of_notMem_tsupport hout]
  have lim := tendsto_integral_of_dominated_convergence (F := E) (f := fun _ => (0 : ℝ))
    (fun t => A t * m) (fun k => (iE k).aestronglyMeasurable)
    (iA.mul_const m).integrableOn (fun k => aux.mono fun _ h => h.1 k)
    (aux.mono fun _ h => h.2)
  simp only [integral_zero] at lim
  filter_upwards [lim.eventually (gt_mem_nhds hδ)] with k hk
  change (∫ t in Iio 0, H k t + deriv η t * m) < δ at hk
  rw [integral_add (hH k) (ider.mul_const m).integrableOn,
    integral_mul_const, hzero, zero_mul, add_zero] at hk
  exact hk.le

end IndexGeometry.GEO12.ReducedMassCancellation
