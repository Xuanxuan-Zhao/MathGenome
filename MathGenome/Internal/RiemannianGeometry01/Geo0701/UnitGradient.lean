import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.UnitGradient
import MathGenome.Internal.RiemannianGeometry01.Geo0701.CalibratingRay
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0109
import Mathlib.Analysis.Calculus.Deriv.Slope

set_option autoImplicit false

namespace Geo0701.UnitGradient

open SmoothManifolds.AtlasData SmoothManifolds.MapData SmoothManifolds.TangentData
open SmoothManifolds.MaximalFlowData
open P202.ConnectionData P202.MetricData P202.LeviCivitaData P202.GeodesicData
  P202.CompletenessData P202.ExponentialData P202.CompleteExponentialData
  P202.CutCriterionData P202.CurveConnectionData P202.ScalarData P202.Geometry
open Set Filter
open scoped Topology

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M}

private theorem hasDerivAt_pairing (g : RiemannianMetric S) (b : GlobalSmooth S)
    {c : ℝ → M} {t : ℝ} {v : TangentSpace S (c t)}
    (hv : HasVelocityWithinAt S c univ t v) :
    HasDerivAt (fun s => b.val (c s)) (pairing g (c t) ((gradient g b).val (c t)) v) t := by
  rw [C0109.scalar_calculus.1 g b (c t) v]
  have hs := (SmoothManifolds.mem_globalSmoothAlgebra_iff S b.val).mp b.property
  have hsm := (SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mp (hs (c t))
  exact (CurveCovariantDerivative.scalar_chain hv b.val hsm).hasDerivAt univ_mem

private theorem pairing_add_self (g : RiemannianMetric S) (x : M)
    (a v : TangentSpace S x) :
    pairing g x (a + v) (a + v) =
      tangentNorm g x a ^ 2 + 2 * pairing g x a v + tangentNorm g x v ^ 2 := by
  rw [SmoothMetrics.tangentNorm_sq, SmoothMetrics.tangentNorm_sq]
  simp only [LinearMap.BilinForm.add_left, LinearMap.BilinForm.add_right]
  rw [show pairing g x v a = pairing g x a v from g.symmetric x v a]
  ring

theorem unit_gradient : Specs.Geo0701.UnitGradient.unitGradientType.{u} := by
  intro n M _ _ S g C hC hc q hq hb
  let b : GlobalSmooth S := ⟨Specs.Geo0701.LineLimits.busemannValue g q true, hb⟩
  change (∀ x, tangentNorm g x ((gradient g b).val x) = 1) ∧
    (∀ t, (q t).2 = -(gradient g b).val (q t).1)
  obtain ⟨F, hF⟩ := ExponentialNormalCoordinates.family_exists S C
  have hcomplete := (C0301.hopfRinow S g C hC).1.mp hc
  have hfull (x : M) : FullExponentialAt F x :=
    HopfRinow.full_exponential_of_geodesicallyComplete C hcomplete F hF x
  have hrad (x : M) (v : TangentSpace S x) (t : ℝ) :
      fiberExponential F x (t • v) = (F.curve ⟨x, v⟩ t).1 :=
    (ExponentialNormalCoordinates.radial_identity_at C F hF x v t
      (by rw [hcomplete _ _ _ (hF ⟨x, v⟩)]; exact mem_univ _)).2
  have hderiv (x : M) (v : TangentSpace S x) :
      HasDerivAt (fun t : ℝ => b.val (fiberExponential F x (t • v)))
        (pairing g x ((gradient g b).val x) v) 0 := by
    simp_rw [hrad x v]
    have hd := hasDerivAt_pairing g b ((hF ⟨x, v⟩).2.2.1 0 (hF ⟨x, v⟩).1).1
    rwa [(hF ⟨x, v⟩).2.1] at hd
  have hzero (x : M) (v : TangentSpace S x) :
      fiberExponential F x ((0 : ℝ) • v) = x := by
    rw [zero_smul]
    exact (ExponentialNormalCoordinates.zero_section_at C F hF x).2
  have hnorm (x : M) : tangentNorm g x ((gradient g b).val x) = 1 := by
    let a := (gradient g b).val x
    -- The right slope in every radial direction is bounded by its speed.
    have hbound (v : TangentSpace S x) : pairing g x a v ≤ tangentNorm g x v := by
      apply le_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp (hderiv x v)).2
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : 0 < t := ht
      have hlip := LineLimits.busemann_lipschitz (hC := hC) g hq true (fiberExponential F x (t • v)) x
      have hdist := CompleteExponentialMinimizers.distance_exponential_le_norm g C hC F hF
        x (hfull x) (t • v)
      rw [CompleteExponentialMinimizers.lengthDistance_comm g x, SmoothMetrics.tangentNorm_smul, abs_of_pos ht'] at hdist
      rw [slope_def_field, sub_zero, hzero x v]
      apply (div_le_iff₀ ht').mpr
      exact (le_abs_self _).trans (hlip.trans (hdist.trans_eq (mul_comm _ _)))
    have huu := hbound a
    rw [← SmoothMetrics.tangentNorm_sq] at huu
    have ha : 0 ≤ tangentNorm g x a := SmoothMetrics.tangentNorm_nonneg g x a
    have hau : tangentNorm g x a ≤ 1 := by nlinarith
    -- On a calibrating ray the same right derivative is exactly -1.
    obtain ⟨v, hv⟩ := CalibratingRay.exists_calibrating_ray g C hC hc F hF q hq x
    have hvd : HasDerivWithinAt (fun t : ℝ => b.val (fiberExponential F x (t • v.val)))
        (-1) (Ici 0) 0 := by
      have hlinear : HasDerivAt (fun t : ℝ => b.val x - t) (-1) 0 := by
        exact (hasDerivAt_id' (0 : ℝ)).const_sub (b.val x)
      exact hlinear.hasDerivWithinAt.congr (fun t ht => hv t ht) (hv 0 le_rfl)
    have hp := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _
      (hderiv x v.val).hasDerivWithinAt hvd
    have hpos := SmoothMetrics.pairing_self_nonneg g x (a + v.val)
    rw [pairing_add_self, hp, v.property] at hpos
    change tangentNorm g x a = 1
    nlinarith
  refine ⟨hnorm, fun t => ?_⟩
  have hd := hasDerivAt_pairing g b (hq.1 t (mem_univ t)).1
  have heq : (fun s => b.val (q s).1) = fun s => -s :=
    funext fun s => (LineLimits.on_line (hC := hC) g hq s).1
  rw [heq] at hd
  have hp := hd.unique (hasDerivAt_id t).neg
  let x := (q t).1
  let a := (gradient g b).val x
  let v : TangentSpace S x := (q t).2
  have hs := pairing_add_self g x a v
  rw [hnorm x, hq.2.1 t, hp] at hs
  have hn := SmoothMetrics.tangentNorm_sq g x (a + v)
  rw [hs] at hn
  have hz : tangentNorm g x (a + v) = 0 := by nlinarith
  have hav := (SmoothMetrics.tangentNorm_eq_zero_iff g x (a + v)).mp hz
  change v = -a
  calc
    v = (a + v) - a := by abel
    _ = -a := by
      rw [hav]
      abel

end Geo0701.UnitGradient
