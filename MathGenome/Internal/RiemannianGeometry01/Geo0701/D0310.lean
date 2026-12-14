import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.D0310
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.PeriodicNormal
import MathGenome.Internal.RiemannianGeometry01.Geo0701.D0314
import MathGenome.Internal.RiemannianGeometry01.Geo0701.ClosedIndex
import MathGenome.Internal.RiemannianGeometry01.Geo0701.LoopOrientation
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.IndexLemma

import MathGenome.Internal.RiemannianGeometry01.Geo0701.PeriodicNormal
set_option autoImplicit false

namespace Geo0701.D0310

open SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.ConnectionData P202.CriticalityData P202.CurvatureData P202.CurveConnectionData
  P202.GeodesicData P202.LeviCivitaData P202.MetricData P202.SecondVariationData
open P202.Geometry
open Geo0701.FreeLoops.Specs
open Geo0701.LoopOrientation.Specs (Reversing)
open Geo0701.PeriodicNormal.Specs (phaseLoop)
open Set unitInterval

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M}

private theorem curvatureForm_pos_of_unit_orthogonal
    (g : RiemannianMetric S) (R : CurvatureTensor S)
    (hK : ∀ (p : M) (X Y : TangentSpace S p) (hXY : LinearIndependent ℝ ![X, Y]),
      0 < sectionalCurvature g R p X Y hXY)
    (p : M) (X Y : TangentSpace S p)
    (hX : tangentNorm g p X = 1) (hY : tangentNorm g p Y = 1)
    (horth : pairing g p X Y = 0) :
    0 < curvatureForm g R p X Y Y X := by
  have hXX : pairing g p X X = 1 := by
    rw [← SmoothMetrics.tangentNorm_sq, hX, one_pow]
  have hYY : pairing g p Y Y = 1 := by
    rw [← SmoothMetrics.tangentNorm_sq, hY, one_pow]
  have hYX : pairing g p Y X = 0 := (g.symmetric p Y X).trans horth
  have hXY : LinearIndependent ℝ ![X, Y] := by
    apply Fintype.linearIndependent_iffₛ.mpr
    intro a b hab i
    fin_cases i
    · simpa [Fin.sum_univ_two, LinearMap.BilinForm.add_left, LinearMap.BilinForm.smul_left,
        hXX, hYX]
        using congrArg (fun w => pairing g p w X) hab
    · simpa [Fin.sum_univ_two, LinearMap.BilinForm.add_left, LinearMap.BilinForm.smul_left,
        horth, hYY]
        using congrArg (fun w => pairing g p w Y) hab
  simpa only [sectionalCurvature, hXX, hYY, horth, zero_pow (by decide : 2 ≠ 0),
    mul_one, sub_zero, div_one] using hK p X Y hXY

private theorem index_neg_of_parallel_normal
    (g : RiemannianMetric S) (C : Connection (tangentBundle S)) (R : CurvatureTensor S)
    (hK : ∀ (p : M) (X Y : TangentSpace S p) (hXY : LinearIndependent ℝ ![X, Y]),
      0 < sectionalCurvature g R p X Y hXY)
    {L : ℝ} {q : ℝ → Phase S}
    (hq : Geo0701.Specs.ClosedGeodesics.isUnitClosedGeodesic g C L q)
    (V : (t : ℝ) → TangentSpace S (q t).1)
    (hV : SmoothFieldAlongOn S (fun t => (q t).1) V (Icc 0 L))
    (hparallel : ∀ t : ℝ, HasCovariantDerivativeAt C (fun t => (q t).1) V t 0 ∧
      tangentNorm g (q t).1 (V t) = 1 ∧ pairing g (q t).1 (V t) (q t).2 = 0) :
    indexForm g C R (fun t => (q t).1) 0 L V V < 0 := by
  have hL := hq.1.1
  let J : D13Unified.OpenTimeInterval := ⟨⟨univ, univ_nonempty, ordConnected_univ⟩, isOpen_univ⟩
  have hdom : Icc 0 L ⊆ J.carrier := subset_univ _
  have hgeo : IsGeodesicOn S C J.carrier q := hq.1.2.1
  have hF := IndexLemma.geodesic_smoothVariation C J q hgeo hdom
  have hε : (0 : ℝ) < 1 := zero_lt_one
  have h0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by norm_num
  have hVc := GeodesicCriticalityCorners.smooth_field_c1 hV
  let f := indexIntegrand g C R (fun t => (q t).1) 0 L V V
  have hfc : ContinuousOn f (Icc 0 L) :=
    SecondVariation.indexIntegrand_continuousOn g C R hL
      (FirstVariation.variation_coordinateC1On_slice hF h0)
      (FirstVariation.variation_continuousOn_slice hF h0)
      (fun _ ht => FirstVariation.segmentVelocity_spec hF hε ht)
      (FirstVariation.segmentVelocity_c1 hF hε hL) hVc hVc
  have hf (t : ℝ) (ht : t ∈ Icc 0 L) : 0 < -f t := by
    have hD := ParallelTransport.covariantDerivative_mono (hparallel t).1
      (subset_univ (Icc 0 L))
    have hval := CurveCovariantDerivative.covariantDerivativeWithin_eq C ht
      (uniqueDiffOn_Icc hL t ht) hD
    have hT := IndexLemma.segmentTangent_eq_phase C J q hgeo hL hdom ht
    have hpos := curvatureForm_pos_of_unit_orthogonal g R hK (q t).1 (V t) (q t).2
      (hparallel t).2.1 (hq.2 t) (hparallel t).2.2
    simpa only [f, indexIntegrand, hval, hT, LinearMap.BilinForm.zero_left, zero_sub,
      neg_neg, curvatureForm] using hpos
  have hI : 0 < ∫ t in 0..L, -f t := intervalIntegral.integral_pos hL hfc.neg
    (fun t ht => (hf t ⟨ht.1.le, ht.2⟩).le)
    ⟨0, left_mem_Icc.mpr hL.le, hf 0 (left_mem_Icc.mpr hL.le)⟩
  rw [intervalIntegral.integral_neg] at hI
  exact neg_pos.mp hI

private theorem loop_eq_of_trace (α β : Loop M) (h : ∀ t : I, α.2 t = β.2 t) : α = β := by
  obtain ⟨x, p⟩ := α
  obtain ⟨y, q⟩ := β
  have hbase : x = y := by simpa only [Path.source] using h 0
  subst y
  exact Sigma.ext rfl (heq_of_eq (Path.ext (funext h)))

private theorem phaseLoop_eq_of_trace {C : Connection (tangentBundle S)}
    {L : ℝ} {q : ℝ → Phase S} (hq : Geo0701.Specs.ClosedGeodesics.isClosedGeodesic C L q)
    (β : Loop M) (hβ : ∀ t : I, β.2 t = (q (L * (t : ℝ))).1) :
    phaseLoop hq = β := by
  apply loop_eq_of_trace
  intro t
  rw [hβ t]
  change (q (((iccHomeoI 0 L hq.1).symm t : Icc 0 L) : ℝ)).1 = _
  simp

theorem synge_conditional :
    Geo0701.PeriodicNormal.Specs.existsPeriodicNormalType.{u} → Specs.syngeType.{u} := by
  intro hnormal n M _ _ _ S hn g hcurv
  obtain ⟨C₀, R, hC₀, hR, hK⟩ := hcurv
  have contradiction_of_loop (α : Loop M) (hα : nontrivial α)
      (hsign : Even n ∧ ¬ Reversing S α ∨ Odd n ∧ Reversing S α) : False := by
    obtain ⟨C, L, q, β, hC, hq, _, hβ, hαβ, _, _, hmin, _⟩ :=
      Geo0701.D0314.exists_minimizing_closed_geodesic hn g α hα
    have hCC : C₀ = C := LeviCivita.uniqueness g C₀ C hC₀ hC
    have hRC : RepresentsCurvature C R := hCC ▸ hR
    have hclass := LoopClassTransport.freelyHomotopicEquivalence (M := M)
    have hsign' : Even n ∧ ¬ Reversing S (phaseLoop hq.1) ∨
        Odd n ∧ Reversing S (phaseLoop hq.1) := by
      rw [phaseLoop_eq_of_trace hq.1 β hβ,
        ← LoopOrientation.reversing_iff_of_freelyHomotopic (S := S) hαβ]
      exact hsign
    obtain ⟨V, hV, hper, hparallel⟩ := hnormal g C hC.2 L q hq hsign'
    have hV' : SmoothFieldAlongOn S (fun t => (q t).1) V (Icc 0 L) := by
      refine ⟨hV.1.mono (subset_univ _), fun t _ => ?_⟩
      obtain ⟨e, he, hp, x, hx, hxt, hxe⟩ := hV.2 t (mem_univ t)
      exact ⟨e, he, hp, x, hx, hxt, hxe.filter_mono (nhdsWithin_mono _ (subset_univ _))⟩
    have hnonneg := ClosedIndex.index_nonneg g C hC R hRC L q hq β hβ
      (fun γ hβγ => hmin γ (hclass.trans hαβ hβγ)) V hV' hper
    exact (not_lt_of_ge hnonneg) (index_neg_of_parallel_normal g C R hK hq V hV' hparallel)
  constructor
  · intro heven horient
    by_contra hsc
    obtain ⟨α, hα⟩ := LoopClassTransport.exists_nontrivial_of_not_simplyConnected S hsc
    exact contradiction_of_loop α hα
      (Or.inl ⟨heven, LoopOrientation.not_reversing_of_orientable horient α⟩)
  · intro hodd
    by_contra horient
    obtain ⟨α, hα⟩ := LoopOrientation.exists_reversing_of_nonorientable horient
    exact contradiction_of_loop α (LoopOrientation.nontrivial_of_reversing hα)
      (Or.inr ⟨hodd, hα⟩)

end Geo0701.D0310

universe v8_closure_6e29abe6bd5b6ac9_u0
theorem _root_.«Geo0701».«D0310».«synge» : _root_.«Geo0701».«D0310».«Specs».«syngeType».{v8_closure_6e29abe6bd5b6ac9_u0} :=
  @_root_.«Geo0701».«D0310».«synge_conditional».{v8_closure_6e29abe6bd5b6ac9_u0} (@_root_.«Geo0701».«PeriodicNormal».«exists_periodic_normal».{v8_closure_6e29abe6bd5b6ac9_u0})
