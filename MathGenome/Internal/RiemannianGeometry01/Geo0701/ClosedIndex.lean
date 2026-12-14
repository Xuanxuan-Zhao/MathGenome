import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.ClosedIndex
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0110
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0207
import MathGenome.Internal.RiemannianGeometry01.Geo0701.ClosedGeodesics
import MathGenome.Internal.RiemannianGeometry01.Geo0701.GeodesicSegments
import MathGenome.Internal.RiemannianGeometry01.Geo0701.LoopLength
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.MinimizingIndexForm

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Geo0701.ClosedIndex

open SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.ConnectionData P202.CurveConnectionData P202.CriticalityData P202.CurvatureData P202.CurveData
  P202.ExponentialData P202.FirstVariationData P202.GeodesicData P202.LeviCivitaData
  P202.MetricData P202.SecondVariationData
open P202.Geometry
open Geo0701.FreeLoops.Specs (Loop freelyHomotopic normalize)
open Set Filter unitInterval
open scoped Topology

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M}

/-- Restricting a smooth variation to a single time slice supplies a
piecewise C¹ curve with one piece. -/
private def variationSlice {H : ℝ × ℝ → M} {δ L s : ℝ}
    (hH : SmoothVariationOn S H δ 0 L) (hL : 0 < L) (hs : s ∈ Ioo (-δ) δ) :
    PiecewiseC1Curve S 0 L := by
  let node : Fin 2 → ℝ := fun i => if i = 0 then 0 else L
  refine
    { ordered := hL.le
      toFun := fun t => H (s,t)
      continuousOn := FirstVariation.variation_continuousOn_slice hH hs
      pieces := 1
      node := node
      monotone_node := ?_
      first_node := by simp [node]
      last_node := by simp [node]
      regular := ?_ }
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [node, hL.le]
  · intro i
    fin_cases i
    simpa [node] using FirstVariation.variation_coordinateC1On_slice hH hs

private theorem parameter_in_strip {δ s : ℝ} (hs : s ∈ Ioo (-δ) δ) (r : I) :
    s * (r : ℝ) ∈ Ioo (-δ) δ := by
  apply abs_lt.mp
  rw [abs_mul, abs_of_nonneg r.property.1]
  exact (mul_le_of_le_one_right (abs_nonneg s) r.property.2).trans_lt (abs_lt.mpr hs)

private theorem normalized_slice_homotopy {H : ℝ × ℝ → M} {δ L s : ℝ}
    (hH : SmoothVariationOn S H δ 0 L) (hL : 0 < L) (hs : s ∈ Ioo (-δ) δ)
    (hseam : ∀ r, H (r,L) = H (r,0))
    (α β : Loop M)
    (hα : ∀ t : I, α.2 t = H (0,L * (t : ℝ)))
    (hβ : ∀ t : I, β.2 t = H (s,L * (t : ℝ))) :
    freelyHomotopic α β := by
  let P : I × I → ℝ × ℝ := fun z => (s * (z.1 : ℝ), L * (z.2 : ℝ))
  have hp : Continuous P :=
    (continuous_const.mul (continuous_subtype_val.comp continuous_fst)).prodMk
      (continuous_const.mul (continuous_subtype_val.comp continuous_snd))
  have hmaps : MapsTo P univ (Ioo (-δ) δ ×ˢ Icc 0 L) := by
    intro z _
    exact ⟨parameter_in_strip hs z.1, mul_nonneg hL.le z.2.property.1,
      mul_le_of_le_one_right hL.le z.2.property.2⟩
  refine ⟨⟨H ∘ P, continuousOn_univ.mp
    (hH.1.comp hp.continuousOn hmaps)⟩, ?_, ?_, ?_⟩
  · intro t
    simpa [P] using (hα t).symm
  · intro t
    simpa [P] using (hβ t).symm
  · intro r
    simpa [P] using (hseam (s * (r : ℝ))).symm

private theorem variation_energy_minimum [PreconnectedSpace M]
    (g : RiemannianMetric S) {H : ℝ × ℝ → M} {δ L : ℝ}
    (hH : SmoothVariationOn S H δ 0 L) (hδ : 0 < δ) (hL : 0 < L)
    (hseam : ∀ r, H (r,L) = H (r,0))
    (α : Loop M) (hα : ∀ t : I, α.2 t = H (0,L * (t : ℝ)))
    (hmin : ∀ β : Loop M, freelyHomotopic α β →
      ENNReal.ofReal L ≤ Geo0701.FreeLoops.Specs.length g β)
    (hcenter : variedEnergy g H 0 L 0 = L / 2) :
    IsLocalMin (variedEnergy g H 0 L) 0 := by
  refine Filter.Eventually.mono (isOpen_Ioo.mem_nhds
    (show (0 : ℝ) ∈ Ioo (-δ) δ from ⟨neg_lt_zero.mpr hδ, hδ⟩)) ?_
  intro s hs
  let c := variationSlice hH hL hs
  let cr : C(Icc (0 : ℝ) L, M) := ⟨fun t => H (s,t),
    continuousOn_iff_continuous_domRestrict.mp c.continuousOn⟩
  have hcr : cr ⟨0, le_rfl, hL.le⟩ = cr ⟨L, hL.le, le_rfl⟩ := (hseam s).symm
  let β := normalize hL cr hcr
  have heval (t : I) : β.2 t = H (s,L * (t : ℝ)) := by
    change H (s, ((iccHomeoI 0 L hL).symm t : ℝ)) = _
    simp
  have hhom := normalized_slice_homotopy hH hL hs hseam α β hα heval
  have hnormalize : Geo0701.FreeLoops.Specs.length g β = LoopLength.arcLength g c (Icc 0 L) :=
    LoopLength.normalize_length g hL cr hcr c (fun _ => rfl)
  have hle := hmin β hhom
  rw [hnormalize] at hle
  have hle := hle.trans (LoopLength.piecewiseC1_bound g c)
  have hlength := (ENNReal.ofReal_le_ofReal_iff (LengthDistance.length_nonneg g c)).mp hle
  have hsq := pow_le_pow_left₀ hL.le hlength 2
  have hCS := C0110.first_variation.1.2.2.2.2.1 g c
  change P202.CurveData.length g c ^ 2 ≤ 2 * (L - 0) * variedEnergy g H 0 L s at hCS
  have hprod : 0 ≤ L * (2 * variedEnergy g H 0 L s - L) := by
    rw [sub_zero] at hCS
    nlinarith only [hCS, hsq]
  rw [hcenter]
  linarith [nonneg_of_mul_nonneg_right hprod hL]

private theorem periodic_acceleration_boundary
    (g : RiemannianMetric S) (C : Connection (tangentBundle S))
    {H : ℝ × ℝ → M} {L : ℝ}
    (hseam : ∀ r, H (r,L) = H (r,0))
    (hvelocity : HEq (segmentVelocity S H 0 L L) (segmentVelocity S H 0 L 0)) :
    accelerationBoundary g C H 0 L = 0 := by
  let B : (Σ c : ℝ → M, TangentSpace S (c 0)) → ℝ := fun w =>
    pairing g (w.1 0) (covariantDerivative C w.1 (fun s => velocity S w.1 s) 0) w.2
  have heq : (⟨fun s => H (s,L), segmentVelocity S H 0 L L⟩ :
      Σ c : ℝ → M, TangentSpace S (c 0)) = ⟨fun s => H (s,0), segmentVelocity S H 0 L 0⟩ :=
    Sigma.ext (funext hseam) hvelocity
  exact sub_eq_zero.mpr (congrArg B heq)

private theorem index_of_realized_field
    (g : RiemannianMetric S) (C : Connection (tangentBundle S)) (R : CurvatureTensor S)
    {H : ℝ × ℝ → M} {γ : ℝ → M} {L : ℝ}
    (hbase : (fun t => H (0,t)) = γ)
    (V : (t : ℝ) → TangentSpace S (γ t))
    (hV : ∀ t, HEq (variationField S H t) (V t)) :
    indexForm g C R (fun t => H (0,t)) 0 L (variationField S H) (variationField S H) =
      indexForm g C R γ 0 L V V := by
  subst γ
  have heq : variationField S H = V := funext fun t => eq_of_heq (hV t)
  rw [heq]

theorem index_nonneg : Specs.ClosedIndex.index_nonnegType.{u} := by
  intro n M _ _ S g C hC R hR L q hq α hα hmin V hV hper
  obtain ⟨⟨hL, hgeo, hqper, _⟩, hunit⟩ := hq
  let J : D13Unified.OpenTimeInterval := ⟨⟨univ, univ_nonempty, ordConnected_univ⟩, isOpen_univ⟩
  have hdom : Icc 0 L ⊆ J.carrier := subset_univ _
  have haff := CutCriterion.affine_segment_of_geodesic C J q hgeo hL hdom
  obtain ⟨F, hF⟩ := ExponentialNormalCoordinates.family_exists S C
  obtain ⟨δ, hδ, hδdom⟩ := GeodesicCriticalityCorners.uniform_exponential_domain C F hF
    (fun t => (q t).1) V 0 L (GeodesicCriticalityCorners.scaled_field_continuous hV)
  let H : ℝ × ℝ → M := fun z => fiberExponential F (q z.2).1 (z.1 • V z.2)
  have hH : SmoothVariationOn S H δ 0 L :=
    GeodesicCriticalityCorners.exponential_field_smooth C F hF hV
      (fun s hs t ht => hδdom s ⟨hs.1.le, hs.2.le⟩ t ht)
  have h0 (t : ℝ) : H (0,t) = (q t).1 := by
    simpa only [H, zero_smul] using (ExponentialNormalCoordinates.zero_section S C F hF (q t).1).2
  have hbase := funext h0
  have hseam (s : ℝ) : H (s,L) = H (s,0) := by
    have h : (⟨(q L).1, V L⟩ : Phase S) = ⟨(q 0).1, V 0⟩ := by
      have hp := hper 0
      rwa [zero_add] at hp
    exact congrArg (fun w : Phase S => fiberExponential F w.1 (s • w.2)) h
  have hphase (t : ℝ) (ht : t ∈ Icc 0 L) :
      (⟨H (0,t), segmentVelocity S H 0 L t⟩ : Phase S) = q t := by
    change (⟨(fun r => H (0,r)) t, segmentTangent S (fun r => H (0,r)) 0 L t⟩ :
      Phase S) = q t
    rw [hbase, IndexLemma.segmentTangent_eq_phase C J q hgeo hL hdom ht]
  have hvelocity : HEq (segmentVelocity S H 0 L L) (segmentVelocity S H 0 L 0) := by
    apply (Sigma.mk.inj_iff.mp ?_).2
    exact (hphase L ⟨hL.le, le_rfl⟩).trans
      ((by simpa only [zero_add] using hqper 0 : q L = q 0).trans
        (hphase 0 ⟨le_rfl, hL.le⟩).symm)
  have hboundary := periodic_acceleration_boundary g C hseam hvelocity
  have hcenter : variedEnergy g H 0 L 0 = L / 2 := by
    have hspeed (t : ℝ) : speed g (fun r => (q r).1) t = 1 := by
      have hv : HasVelocityAt S (fun r => (q r).1) t (q t).2 := by
        simpa [HasVelocityWithinAt, HasVelocityAt, continuousWithinAt_univ] using (hgeo t (mem_univ t)).1
      rw [speed, PiecewiseCurves.velocity_eq hv, hunit t]
    unfold variedEnergy
    rw [hbase]
    simp [hspeed, intervalIntegral.integral_const, div_eq_mul_inv, mul_comm]
  have hm := variation_energy_minimum g hH hδ hL hseam α
    (fun t => (hα t).trans (h0 _).symm) hmin hcenter
  have hsecond := C0207.smooth g C hC R hR H δ 0 L hδ hL.le hH (hbase.symm ▸ haff)
  rw [hboundary, add_zero, index_of_realized_field g C R hbase V
    (fun t => GeodesicCriticalityCorners.exponential_ray_velocity C F hF (q t).1 (V t))]
    at hsecond
  exact MinimizingIndexForm.second_derivative_nonneg hm
    (SecondVariation.variedEnergy_hasDerivAt_density g hH hL
      ⟨neg_lt_zero.mpr hδ, hδ⟩).continuousAt hsecond

end Geo0701.ClosedIndex
