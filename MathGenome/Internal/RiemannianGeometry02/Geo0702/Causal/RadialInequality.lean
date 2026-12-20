import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.RadialInequality
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.PseudoGauss
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.AffineGeodesics
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.ConeAlgebra
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.LipschitzCalculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

set_option autoImplicit false

namespace Geo0702.Causal.RadialInequality

open SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.TangentData
  SmoothManifolds.MaximalFlowData
open P202.ConnectionData P202.CurveData P202.GeodesicData P202.MetricData
  P202.ExponentialData P202.ExponentialJacobiData
open Geo0701.PseudoMetricData.Specs (IsLeviCivita)
open Specs.Geo0702.Causal.Conventions Specs.Geo0702.Causal.NormalData
  Specs.Geo0702.Causal.RadialInequality
open Set Filter MeasureTheory
open scoped Topology

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
  {g : LorentzMetric S} {C : Connection (tangentBundle S)}
  {F : CurveFamily (Phase S)} {U : Set M}
  (N : ConvexNormalNeighborhood C F U) (o : TimeOrientation g) (p : U)

theorem open_region : OpenRegion N o p := by
  let L : M → Phase S := fun q => ⟨p.val, N.log p q⟩
  have hL : ContinuousOn L U := by
    intro q hq
    have h := (N.logSmooth (p.val, q) ⟨p.property, hq⟩).1
    exact (h.comp (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
  exact hL.isOpen_inter_preimage N.isOpen o.open_future

private theorem future_isTimelike {q : M} {v : TangentSpace S q}
    (h : v ∈ o.future q) : IsTimelike g.toPseudoMetric v := by
  obtain ⟨w, _, hw⟩ := o.component q
  rw [hw] at h
  exact @connectedComponentIn_subset _ (fiberTopology S q) _ w v h

private theorem future_mem_closed {q : M} {v : TangentSpace S q}
    (h : v ∈ o.future q) : v ∈ o.closedFuture q :=
  @subset_closure _ (fiberTopology S q) _ v h

private theorem cast_mem_closed {x y : M} (e : x = y) (v : TangentSpace S x)
    (h : v ∈ o.closedFuture x) : castTangent S e v ∈ o.closedFuture y := by
  subst y
  exact h

private theorem energy_neg {q : M} (hq : q ∈ futureLogRegion N o p) :
    N.logEnergy g.toPseudoMetric p q < 0 :=
  (future_isTimelike o hq.2).2

theorem radial_geometry : RadialGeometry N o p := by
  intro hC q hq
  have hneg := energy_neg N o p hq
  refine ⟨Real.sqrt_pos.2 (neg_pos.mpr hneg), ?_⟩
  let w : Phase S := ⟨p.val, N.log p q⟩
  have hzero := N.maximalFamily w
  have hinit : (F.curve w 0).2 ∈ o.futureCausal (F.curve w 0).1 := by
    rw [hzero.2.1]
    exact ⟨future_mem_closed o hq.2, (future_isTimelike o hq.2).1⟩
  have hcausal : IsCausal g.toPseudoMetric (F.curve w 0).2 := by
    rw [hzero.2.1]
    exact Or.inl (future_isTimelike o hq.2)
  have htime := N.timeOne p p.property q hq.1
  have hdir := AffineGeodesics.causal_direction o C hC (F.interval w) (F.curve w)
    hzero.2.2.1 0 hzero.1 hcausal 1 htime
  have hterminal := hdir.2.1.mpr hinit
  let e : (F.curve w 1).1 = q := (N.segment p p.property q hq.1).2.1
  have hP : N.radialVector p ⟨q, hq.1⟩ = castTangent S e (F.curve w 1).2 := by
    change castTangent S e (fiberDifferential S F p (N.log p q) (N.log p q)) = _
    rw [PseudoGauss.terminal_velocity C F N.maximalFamily p (N.log p q) htime]
  have hclosed : N.radialVector p ⟨q, hq.1⟩ ∈ o.closedFuture q := by
    rw [hP]
    exact cast_mem_closed o e _ hterminal.1
  have hsq := (PseudoGauss.energy g.toPseudoMetric hC N p ⟨q, hq.1⟩).1
  obtain ⟨E, hE, hfuture, _, hclosure, _⟩ := ConeAlgebra.adaptedCoordinates o q
  let P := N.radialVector p ⟨q, hq.1⟩
  apply (hfuture P).2
  have hle := (hclosure P).1 hclosed
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact hlt
  · have hbad : g.toPseudoMetric.form q P P < 0 := hsq.trans_lt hneg
    rw [hE, real_inner_self_eq_norm_sq, heq] at hbad
    nlinarith

private theorem radial_bound {q : M} (hq : q ∈ futureLogRegion N o p)
    (hC : IsLeviCivita g.toPseudoMetric C) (v : TangentSpace S q)
    (hv : v ∈ o.closedFuture q) :
    let P := N.radialVector p ⟨q, hq.1⟩
    let T := radialTimeFun N g p q
    let s := Real.sqrt (-g.toPseudoMetric.form q v v)
    let d := -g.toPseudoMetric.form q (T⁻¹ • P) v
    s ≤ d ∧ (d = s ↔ ∃ r : ℝ, 0 ≤ r ∧ v = r • P) := by
  dsimp only
  let P := N.radialVector p ⟨q, hq.1⟩
  let T := radialTimeFun N g p q
  let s := Real.sqrt (-g.toPseudoMetric.form q v v)
  let B := g.toPseudoMetric.form q
  change s ≤ -B (T⁻¹ • P) v ∧
    (-B (T⁻¹ • P) v = s ↔ ∃ r : ℝ, 0 ≤ r ∧ v = r • P)
  obtain ⟨hT, hP⟩ := radial_geometry N o p hC q hq
  have hsqrt : Real.sqrt (-B P P) = T := by
    change Real.sqrt (-g.toPseudoMetric.form q P P) = _
    rw [(PseudoGauss.energy g.toPseudoMetric hC N p ⟨q, hq.1⟩).1]
    rfl
  have hd : -B (T⁻¹ • P) v = -B P v / T := by
    simp [map_smul, LinearMap.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]
  have hbound := ConeAlgebra.reverseCauchySchwarz o q P v (future_mem_closed o hP) hv
  change Real.sqrt (-B P P) * s ≤ -B P v at hbound
  rw [hsqrt] at hbound
  change 0 < T at hT
  rw [hd]
  refine ⟨(le_div_iff₀ hT).2 ((mul_comm s T).le.trans hbound), ?_⟩
  by_cases hzero : v = 0
  · subst v
    exact ⟨fun _ => ⟨0, le_rfl, by simp⟩, fun _ => by simp [B, s]⟩
  have hneq := (future_isTimelike o hP).1
  have heq := ConeAlgebra.reverseCauchySchwarzEquality o q P v (future_mem_closed o hP) hv hneq hzero
  change (-B P v = Real.sqrt (-B P P) * s ↔ _) at heq
  rw [hsqrt] at heq
  rw [div_eq_iff hT.ne', mul_comm s T, heq]
  refine ⟨fun ⟨r, hr, h⟩ => ⟨r, hr.le, h⟩, ?_⟩
  rintro ⟨r, hr, h⟩
  refine ⟨r, lt_of_le_of_ne hr ?_, h⟩
  intro hz
  exact hzero (by simpa [← hz] using h)

theorem pointwise : Pointwise N o p := by
  intro hC c t ht hv hclosed
  let q : U := ⟨c t, ht.1⟩
  let P := N.radialVector p q
  let T := radialTimeFun N g p (c t)
  let B := g.toPseudoMetric.form (c t)
  let v := velocity S c t
  obtain ⟨e, he, hqe⟩ := S.smoothStructure.property.1.1 (c t)
  have hcoord := P202.Geometry.PiecewiseCurves.hasVelocityAt_coordinates hv e he hqe
  have henergy := (PseudoGauss.energy g.toPseudoMetric hC N p q).2 e he hqe
  have hchain := henergy.comp_hasDerivAt t hcoord
  have hrep : (fun x => N.logEnergy g.toPseudoMetric p
      (e.symm ⟨(e (c x)).val, mem_univ _⟩)) =ᶠ[𝓝 t]
      (fun x => N.logEnergy g.toPseudoMetric p (c x)) := by
    filter_upwards [hv.1.eventually_mem (e.open_source.mem_nhds hqe)] with x hx
    rw [show (⟨(e (c x)).val, mem_univ _⟩ : ModelSpace n .euclidean) = e (c x)
      from Subtype.ext rfl, e.left_inv hx]
  have hder : HasDerivAt (fun x => N.logEnergy g.toPseudoMetric p (c x)) (2 * B P v) t := by
    convert hchain.congr_of_eventuallyEq hrep.symm using 1
    simp [B, P, q, v]
  have hT := (radial_geometry N o p hC (c t) ht).1
  have hneg := energy_neg N o p ht
  have hs := hder.neg.sqrt (ne_of_gt (neg_pos.mpr hneg))
  refine ⟨?_, radial_bound N o p ht hC v hclosed⟩
  change HasDerivAt (radialTimeFun N g p ∘ c) (-B (T⁻¹ • P) v) t
  have hcoeff : -B (T⁻¹ • P) v = -(2 * B P v) / (2 * T) := by
    change 0 < T at hT
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    field_simp [hT.ne']
  rw [hcoeff]
  exact hs

theorem almost_everywhere : AlmostEverywhere N o p := by
  intro hC c a b hc hm
  filter_upwards [hc.2.2, ae_restrict_mem measurableSet_Ioo] with t hv ht
  exact ⟨hm (Ioo_subset_Icc_self ht), pointwise N o p hC c t
    (hm (Ioo_subset_Icc_self ht)) hv.1 hv.2⟩

private theorem radial_time_smooth {q : M} (hq : q ∈ futureLogRegion N o p) :
    SmoothManifolds.ScalarContDiffAt ⊤ S.smoothStructure.val (radialTimeFun N g p) q := by
  let K := selectedCoordinates S p
  let B := ((g.toPseudoMetric.form p).compl₁₂ K.symm.toLinearMap
    K.symm.toLinearMap).toContinuousBilinearMap
  have hchart (e : ModelChart n .euclidean M) (he : e ∈ S.smoothStructure.val)
      (hqe : q ∈ e.source) :
      ∃ W : Set (Euclidean n), IsOpen W ∧ (e q).val ∈ W ∧
        ∃ f : Euclidean n → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) f W ∧
          (fun z => f (e z).val) =ᶠ[𝓝 q] radialTimeFun N g p := by
    obtain ⟨V, hV, hqV, L, hL, hrep⟩ :=
      (N.fiberSmooth p p.property).2.2.1 e he q ⟨hq.1, hqe⟩
    let E := fun x => -B (L x) (L x)
    have hE : ContDiffOn ℝ (⊤ : ℕ∞) E V := (B.isBoundedBilinearMap.contDiff.comp_contDiffOn
      (hL.prodMk hL)).neg
    have hEq : (fun z => E (e z).val) =ᶠ[𝓝 q]
        (fun z => -N.logEnergy g.toPseudoMetric p z) := by
      filter_upwards [hrep] with z hz
      change -g.toPseudoMetric.form p (K.symm (L (e z).val)) (K.symm (L (e z).val)) = _
      rw [hz, LinearEquiv.symm_apply_apply]
      rfl
    have hpos : 0 < E (e q).val := by
      rw [hEq.eq_of_nhds]
      exact neg_pos.mpr (energy_neg N o p hq)
    let W := V ∩ E ⁻¹' Ioi 0
    have hW : IsOpen W := hE.continuousOn.isOpen_inter_preimage hV isOpen_Ioi
    exact ⟨W, hW, ⟨hqV, hpos⟩, fun x => Real.sqrt (E x),
      (hE.mono inter_subset_left).sqrt (fun x hx => ne_of_gt hx.2),
      hEq.mono (fun _ hz => congrArg Real.sqrt hz)⟩
  obtain ⟨e, he, hqe⟩ := S.smoothStructure.property.1.1 q
  obtain ⟨W, hW, hqW, f, hf, hrep⟩ := hchart e he hqe
  have hfAt : ContinuousAt f (e q).val := hf.continuousOn.continuousAt (hW.mem_nhds hqW)
  have hcoord : ContinuousAt (fun z => (e z).val) q :=
    continuous_subtype_val.continuousAt.comp (e.continuousAt hqe)
  have hcont : ContinuousAt (fun z => f (e z).val) q :=
    ContinuousAt.comp_of_eq hfAt hcoord rfl
  exact (SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mpr
    ⟨hcont.congr hrep, hchart⟩

theorem integrated : Integrated N o p := by
  intro hC c a b hc hm
  let f := radialTimeFun N g p ∘ c
  have hsmooth : ∀ t ∈ Icc a b,
      SmoothManifolds.ScalarContDiffAt ⊤ S.smoothStructure.val (radialTimeFun N g p) (c t) :=
    fun _ ht => radial_time_smooth N o p (hm ht)
  have hac : AbsolutelyContinuousOnInterval f a b :=
    (Geo0702.Causal.scalar_calculus hc.1 hc.2.1 (radialTimeFun N g p) hsmooth).1
  refine ⟨hac, hac.integral_deriv_eq_sub, ?_⟩
  have hspeed := (Geo0702.Causal.speeds_intervalIntegrable hc.1 hc.2.1).2 g
  have hle : lorentzianSpeed g.toPseudoMetric c ≤ᵐ[volume.restrict (Ioc a b)] deriv f := by
    rw [← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [almost_everywhere N o p hC c a b hc hm] with t ht
    obtain ⟨hregion, hder, hbound, _⟩ := ht
    exact hder.deriv.symm ▸ hbound
  rw [← hac.integral_deriv_eq_sub]
  simpa only [lorentzianLength, intervalIntegral.integral_of_le hc.1] using
    setIntegral_mono_ae_restrict hspeed.1 hac.intervalIntegrable_deriv.1 hle

end Geo0702.Causal.RadialInequality
