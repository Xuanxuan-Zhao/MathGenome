import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.TimelikeOrbits
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.ConeAlgebra
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.GradientFlow
import MathGenome.Internal.RiemannianGeometry01.Geo0701.PseudoMetricData
import MathGenome.Internal.RiemannianGeometry01.Geo0701.PseudoScalarCalculus
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.CurveCovariantDerivative
import Mathlib.Analysis.Calculus.MeanValue

set_option autoImplicit false

namespace Geo0702.Causal

open SmoothManifolds.AtlasData SmoothManifolds.TangentData
open SmoothManifolds.VectorFieldData SmoothManifolds.IntegralCurveData
open SmoothManifolds.MaximalFlowData
open P202.MetricData
open Geo0701.PseudoMetricData.Specs
open Set Function
open scoped Topology

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}

/-- The pointwise normalized gradient, as a section of the intrinsic tangent fibers. -/
noncomputable abbrev normalizedGradient :=
  @Specs.Geo0702.Causal.GradientFlow.normalizedGradient

theorem normalized_gradient_field :
    Specs.Geo0702.Causal.GradientFlow.NormalizedGradientField.{u} := by
  intro n M _ S X T hT
  let g := X.metric.toPseudoMetric
  have hneg (p : M) : gradientSquare g T p < 0 := by
    let v := gradient g T p
    obtain ⟨e, hform, _, hpast, _, _⟩ :=
      ConeAlgebra.adaptedCoordinates X.timeOrientation p
    have hp : ‖(e v).2‖ < -(e v).1 := by
      have hv := (hpast v).mp (hT p)
      linarith
    have hsq := mul_lt_mul_of_pos_right hp
      (add_pos_of_pos_of_nonneg (lt_of_le_of_lt (norm_nonneg _) hp) (norm_nonneg (e v).2))
    change g.form p v v < 0
    rw [hform v v, real_inner_self_eq_norm_sq]
    nlinarith only [hsq]
  have hnz (p : M) : gradientSquare g T p ≠ 0 := (hneg p).ne
  have hs := Geo0701.PseudoScalarCalculus.gradientSquare_smooth g T
  let w : GlobalSmooth S := ⟨fun p => (gradientSquare g T p)⁻¹,
    (SmoothManifolds.mem_globalSmoothAlgebra_iff S _).mpr
      (SmoothManifolds.scalarContDiff_inv ((SmoothManifolds.mem_globalSmoothAlgebra_iff S _).mp hs) hnz)⟩
  let G : P202.ConnectionData.Field S :=
    ⟨gradient g T, Geo0701.PseudoScalarCalculus.gradient_smooth g T⟩
  let V := P202.ConnectionData.originalField S (P202.ConnectionData.mulSection w G)
  refine ⟨V, rfl, ?_, ?_⟩
  · intro p
    obtain ⟨e, _, hfuture, hpast, _, _⟩ :=
      ConeAlgebra.adaptedCoordinates X.timeOrientation p
    have hp := (hpast (gradient g T p)).mp (hT p)
    have hi : (gradientSquare g T p)⁻¹ < 0 := inv_lt_zero.mpr (hneg p)
    change (gradientSquare g T p)⁻¹ • gradient g T p ∈ X.timeOrientation.future p
    rw [hfuture, map_smul]
    change ‖(gradientSquare g T p)⁻¹ • (e (gradient g T p)).2‖ <
      (gradientSquare g T p)⁻¹ * (e (gradient g T p)).1
    rw [norm_smul, Real.norm_eq_abs, abs_of_neg hi]
    simpa only [neg_mul, mul_neg] using (mul_lt_mul_of_neg_left hp hi)
  · intro p
    change differential T p ((gradientSquare g T p)⁻¹ • gradient g T p) = 1
    rw [map_smul, ← Geo0701.PseudoMetricData.gradient_pairing]
    exact inv_mul_cancel₀ (hnz p)

private theorem time_on_integral_curve
    (T : GlobalSmooth S) (V : SmoothField (tangentStructure S))
    (hV : ∀ p, differential T p (V.val p) = 1)
    {p : M} {I : D13Unified.OpenTimeInterval} {c : ℝ → M}
    (hc : IsMaximalThrough V p I c) :
    ∀ s ∈ I.carrier, T.val (c s) = T.val p + s := by
  have hder (s : ℝ) (hs : s ∈ I.carrier) : HasDerivAt (T.val ∘ c) 1 s := by
    obtain ⟨e, he, hp⟩ := S.smoothStructure.property.1.1 (c s)
    have hv : P202.CurveConnectionData.HasVelocityWithinAt S c I.carrier s (V.val (c s)) :=
      ⟨hc.2.2.1.1 s hs, e, he, hp, (hc.2.2.1.2 s hs e he hp).2.hasDerivWithinAt⟩
    have hchain := P202.Geometry.CurveCovariantDerivative.scalar_chain hv T.val
      ((SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mp ((SmoothManifolds.mem_globalSmoothAlgebra_iff S _).mp T.property (c s)))
    change HasDerivWithinAt (T.val ∘ c) (differential T (c s) (V.val (c s))) I.carrier s at hchain
    rw [hV] at hchain
    exact hchain.hasDerivAt (I.isOpen.mem_nhds hs)
  have hline (s : ℝ) : HasDerivAt (fun t => T.val p + t) 1 s :=
    (hasDerivAt_id s).const_add (T.val p)
  have heq := I.isOpen.eqOn_of_deriv_eq I.ordConnected.isPreconnected
    (fun s hs => (hder s hs).differentiableAt.differentiableWithinAt)
    (fun s _ => (hline s).differentiableAt.differentiableWithinAt)
    (fun s hs => (hder s hs).deriv.trans (hline s).deriv.symm)
    hc.1 (by simp [hc.2.1])
  exact fun s hs => heq hs

theorem normalized_gradient_flow :
    Specs.Geo0702.Causal.GradientFlow.NormalizedGradientFlow.{u} := by
  intro n M _ S X hX T hT hRange
  obtain ⟨V, hval, hfuture, hdiff⟩ := normalized_gradient_field X T hT
  have hFlow := Geo0702.Flow.autonomous_flow.{u}
  obtain ⟨F, hF⟩ := hFlow.1 S (tangentStructure S) V
  have htime (p : M) := time_on_integral_curve T V hdiff (hF p)
  have hfull (p : M) : (F.interval p).carrier = univ := by
    have hc := timelike_orbits_inextendible X hX V hfuture F hF p
    have hr := hRange _ _ hc
    apply eq_univ_of_forall
    intro s
    have hs : T.val p + s ∈ (T.val ∘ F.curve p) '' (F.interval p).carrier :=
      hr.symm ▸ mem_univ _
    obtain ⟨t, ht, he⟩ := hs
    change T.val (F.curve p t) = T.val p + s at he
    rw [htime p t ht] at he
    exact add_left_cancel he ▸ ht
  have hall (p : M) (s : ℝ) : s ∈ (F.interval p).carrier := hfull p ▸ mem_univ s
  have hzero (p : M) : F.curve p 0 = p := (hF p).2.1
  have hadd (p : M) (s t : ℝ) : F.curve (F.curve p s) t = F.curve p (s + t) :=
    (hFlow.2.2.2.1 S (tangentStructure S) V F hF p s (hall p s)).2 t (hall p (s + t))
  refine ⟨V, F, hval, hF, hfull, ?_, hzero, hadd, ?_, fun p s => htime p s (hall p s)⟩
  · intro z
    exact (hFlow.2.2.1 S (tangentStructure S) V F hF).2 z (hall z.2 z.1)
  · intro p s
    rw [hadd, add_neg_cancel, hzero]

end Geo0702.Causal
