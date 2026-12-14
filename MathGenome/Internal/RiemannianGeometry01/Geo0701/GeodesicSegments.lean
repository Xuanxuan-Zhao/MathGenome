import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.GeodesicSegments
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0105
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.CutCriterion
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.IndexLemma

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Geo0701.GeodesicSegments

open Specs.Geo0701.GeodesicSegments
open SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.ConnectionData P202.CurveConnectionData P202.CurveData
  P202.FirstVariationData P202.GeodesicData P202.MetricData P202.SecondVariationData
open P202.Geometry
open P202.Geometry.GeodesicCriticalityCorners
open D13Unified (OpenTimeInterval)
open Set
open scoped Topology

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M}

private def PhaseEquations (C : Connection (tangentBundle S))
    (q : ℝ → Phase S) (J : Set ℝ) (t : ℝ) : Prop :=
  HasVelocityWithinAt S (fun r => (q r).1) J t (q t).2 ∧
    HasCovariantDerivativeWithinAt C (fun r => (q r).1) (fun r => (q r).2) J t 0

private theorem phaseEquations_congr (C : Connection (tangentBundle S))
    {q r : ℝ → Phase S} {J : Set ℝ} {t : ℝ} (ht : t ∈ J)
    (heq : EqOn q r J) (h : PhaseEquations C q J t) :
    PhaseEquations C r J t := by
  have hbase : EqOn (fun x => (q x).1) (fun x => (r x).1) J :=
    fun _ hx => congrArg Sigma.fst (heq hx)
  have hfield : ∀ x ∈ J, HEq (q x).2 (r x).2 :=
    fun _ hx => (Sigma.mk.inj_iff.mp (heq hx)).2
  refine ⟨?_, parallelWithinAt_congr_eqOn C ht hbase hfield h.2⟩
  have hv := hasVelocityWithinAt_congr_eqOn ht hbase h.1
  have hcast : cast (congrArg (TangentSpace S) (hbase ht)) (q t).2 = (r t).2 :=
    eq_of_heq ((cast_heq _ _).trans (hfield t ht))
  rwa [hcast] at hv

private theorem phaseEquations_restrict (C : Connection (tangentBundle S))
    {q : ℝ → Phase S} {J : Set ℝ} {t : ℝ} (h : PhaseEquations C q univ t) :
    PhaseEquations C q J t :=
  ⟨ParallelTransport.hasVelocityWithinAt_mono h.1 (subset_univ _),
    SecondVariation.hasCovariantDerivativeWithinAt_mono C h.2 (subset_univ _)⟩

/-- At a join, the common phase determines both one-sided derivatives in any
fixed base chart and tangent frame. -/
private theorem phaseEquations_union (C : Connection (tangentBundle S))
    {q : ℝ → Phase S} {J K : Set ℝ} {t : ℝ}
    (htJ : t ∈ J) (htK : t ∈ K)
    (huJ : UniqueDiffWithinAt ℝ J t) (huK : UniqueDiffWithinAt ℝ K t)
    (hJ : PhaseEquations C q J t) (hK : PhaseEquations C q K t) :
    PhaseEquations C q (J ∪ K) t := by
  let c := fun r => (q r).1
  let V := fun r => (q r).2
  obtain ⟨hc, e, he, hp, hx⟩ := hJ.1
  have hv : HasVelocityWithinAt S c (J ∪ K) t (V t) :=
    ⟨hc.union hK.1.1, e, he, hp, hx.union
      (CurveCovariantDerivative.velocity_coordinates hK.1 htK e he hp)⟩
  obtain ⟨_, _, U, hU, f, htU, w, hw, _⟩ := hJ.2
  obtain ⟨w', hw'⟩ := CurveCovariantDerivative.exists_coefficients_deriv C htK hK.2 f htU
  have hl := CurveCovariantDerivative.local_formula C htJ huJ hJ.2 f htU hJ.1 hw
  have hr := CurveCovariantDerivative.local_formula C htK huK hK.2 f htU hK.1 hw'
  have heq : w = w' := by
    have heq := ((f.basis ⟨c t, htU⟩).equivFun.symm.injective (hl.symm.trans hr))
    exact add_right_cancel heq
  exact ⟨hv, V t, hv, U, hU, f, htU, w, hw.union (heq ▸ hw'), hl⟩

private theorem phaseEquations_ordinary (C : Connection (tangentBundle S))
    {q : ℝ → Phase S} {J : Set ℝ} {t : ℝ} (hJ : J ∈ 𝓝 t)
    (h : PhaseEquations C q J t) : PhaseEquations C q univ t :=
  ⟨HasVelocityWithinAt.ordinary_of_mem_nhds h.1 hJ,
    HasCovariantDerivativeWithinAt.ordinary_of_mem_nhds C h.2 hJ⟩

private theorem geodesic_through_time (C : Connection (tangentBundle S))
    (t : ℝ) (w : Phase S) :
    ∃ (D : Set ℝ) (r : ℝ → Phase S), D ∈ 𝓝 t ∧ r t = w ∧ IsGeodesicOn S C D r := by
  obtain ⟨I, r, ht, hr, hgeo, _⟩ := C0105.maximal_exists S C w
  let D := affineDomain I.carrier 1 (-t)
  refine ⟨D, affineCurve S r 1 (-t), ?_, ?_, C0105.affine_geodesic S C I.carrier r 1 (-t) hgeo⟩
  · have hD : IsOpen D := I.isOpen.preimage (continuous_const.mul continuous_id |>.add continuous_const)
    exact hD.mem_nhds (by simpa [D, affineDomain] using ht)
  · simpa [affineCurve] using hr

theorem extend_closed : extend_closedType.{u} := by
  classical
  intro n M _ S C a b q hab hV hD
  obtain ⟨Da, qa, hDa, hqa, ha⟩ := geodesic_through_time C a (q a)
  obtain ⟨Db, qb, hDb, hqb, hb⟩ := geodesic_through_time C b (q b)
  obtain ⟨l', u', h₁, haD⟩ := mem_nhds_iff_exists_Ioo_subset.mp hDa
  obtain ⟨v', r', h₂, hbD⟩ := mem_nhds_iff_exists_Ioo_subset.mp hDb
  let l := (l' + a) / 2
  let r := (b + r') / 2
  have hl : l < a := by dsimp [l]; linarith [h₁.1]
  have hr : b < r := by dsimp [r]; linarith [h₂.2]
  have hla : Icc l a ⊆ Da := by
    intro t ht
    apply haD
    exact ⟨(show l' < l by dsimp [l]; linarith [h₁.1]).trans_le ht.1,
      ht.2.trans_lt h₁.2⟩
  have hbr : Icc b r ⊆ Db := by
    intro t ht
    apply hbD
    exact ⟨h₂.1.trans_le ht.1, ht.2.trans_lt (show r < r' by dsimp [r]; linarith [h₂.2])⟩
  let Q : ℝ → Phase S := fun t => if t < a then qa t else if b < t then qb t else q t
  have hleft : EqOn qa Q (Icc l a) := by
    intro t ht
    rcases ht.2.lt_or_eq with h | h
    · simp [Q, h]
    · subst t
      simpa [Q, hab.not_gt] using hqa
  have hmid : EqOn q Q (Icc a b) := by
    intro t ht
    simp [Q, ht.1.not_gt, ht.2.not_gt]
  have hright : EqOn qb Q (Icc b r) := by
    intro t ht
    rcases ht.1.lt_or_eq with h | h
    · simp [Q, h, (hab.trans h).not_gt]
    · subst t
      simpa [Q, hab.not_gt] using hqb
  have hL (t : ℝ) (ht : t ∈ Icc l a) : PhaseEquations C Q (Icc l a) t :=
    phaseEquations_congr C ht hleft (phaseEquations_restrict C (ha t (hla ht)))
  have hM (t : ℝ) (ht : t ∈ Icc a b) : PhaseEquations C Q (Icc a b) t :=
    phaseEquations_congr C ht hmid ⟨hV t ht, hD t ht⟩
  have hR (t : ℝ) (ht : t ∈ Icc b r) : PhaseEquations C Q (Icc b r) t :=
    phaseEquations_congr C ht hright (phaseEquations_restrict C (hb t (hbr ht)))
  have hGeo (x y : ℝ) (h : ∀ t ∈ Icc x y, PhaseEquations C Q (Icc x y) t) :
      IsGeodesicOn S C (Ioo x y) Q :=
    geodesicOn_of_closed_interval C (fun t ht => (h t ht).1) (fun t ht => (h t ht).2)
  let I : OpenTimeInterval :=
    ⟨⟨Ioo l r, ⟨a, hl, hab.trans hr⟩, ordConnected_Ioo⟩, isOpen_Ioo⟩
  refine ⟨I, Q, fun t ht => ⟨hl.trans_le ht.1, ht.2.trans_lt hr⟩, ?_, hmid.symm⟩
  intro t ht
  change t ∈ Ioo l r at ht
  rcases lt_trichotomy t a with h | heq | h
  · exact hGeo l a hL t ⟨ht.1, h⟩
  · subst t
    have htL : a ∈ Icc l a := ⟨hl.le, le_rfl⟩
    have htM : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
    have h := phaseEquations_union C htL htM (uniqueDiffOn_Icc hl _ htL)
      (uniqueDiffOn_Icc hab _ htM) (hL a htL) (hM a htM)
    rw [Icc_union_Icc_eq_Icc hl.le hab.le] at h
    exact phaseEquations_ordinary C (Icc_mem_nhds hl hab) h
  · rcases lt_trichotomy t b with h' | heq | h'
    · exact hGeo a b hM t ⟨h, h'⟩
    · subst t
      have htM : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
      have htR : b ∈ Icc b r := ⟨le_rfl, hr.le⟩
      have h := phaseEquations_union C htM htR (uniqueDiffOn_Icc hab _ htM)
        (uniqueDiffOn_Icc hr _ htR) (hM b htM) (hR b htR)
      rw [Icc_union_Icc_eq_Icc hab.le hr.le] at h
      exact phaseEquations_ordinary C (Icc_mem_nhds hab hr) h
    · exact hGeo b r hR t ⟨h', ht.2⟩

theorem overlap_unique : overlap_uniqueType.{u} := by
  intro n M _ S
  exact GeodesicIVP.overlap_unique S

theorem affine_iff_extension : affine_iff_extensionType.{u} := by
  intro n M _ S C a b γ hab
  let q₀ : ℝ → Phase S := fun t => ⟨γ t, segmentTangent S γ a b t⟩
  constructor
  · intro hγ
    exact extend_closed C q₀ hab
      (fun t ht => FirstVariation.segmentVelocity_spec hγ.1 zero_lt_one ht) hγ.2
  · rintro ⟨I, q, hsub, hq, heq⟩
    have hbase : EqOn (fun t => (q t).1) γ (Icc a b) :=
      fun _ ht => congrArg Sigma.fst (heq ht)
    have hfield : ∀ t ∈ Icc a b,
        HEq (segmentTangent S (fun r => (q r).1) a b t) (segmentTangent S γ a b t) := by
      intro t ht
      rw [IndexLemma.segmentTangent_eq_phase C I q hq hab hsub ht]
      exact (Sigma.mk.inj_iff.mp (heq ht)).2
    have haff := CutCriterion.affine_segment_of_geodesic C I q hq hab hsub
    refine ⟨smooth_curve_constant_variation (smoothCurveOn_congr
      (geodesic_position_smoothCurveOn C I q hq hsub) hbase.symm) Subset.rfl, ?_⟩
    intro t ht
    exact parallelWithinAt_congr_eqOn C ht hbase hfield (haff.2 t ht)

theorem piecewise_representative : piecewise_representativeType.{u} := by
  intro n M _ S C a b γ hab hγ
  let node : Fin 2 → ℝ := fun i => if i = 0 then a else b
  have hnode : Monotone node := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [node, hab.le]
  have hzero : (0 : ℝ) ∈ Ioo (-(1 : ℝ)) 1 := by norm_num
  refine ⟨{ ordered := hab.le
            toFun := γ
            continuousOn := FirstVariation.variation_continuousOn_slice hγ.1 hzero
            pieces := 1
            node := node
            monotone_node := hnode
            first_node := by simp [node]
            last_node := by simp [node]
            regular := ?_ }, rfl⟩
  intro i
  fin_cases i
  simpa [node] using FirstVariation.variation_coordinateC1On_slice hγ.1 hzero

theorem piecewise_length : piecewise_lengthType.{u} := by
  intro n M _ S g C hC a b γ hab hγ s hs
  obtain ⟨I, q, hsub, hq, heq⟩ := (affine_iff_extension C γ hab).mp hγ
  have hbase : EqOn γ (fun t => (q t).1) (Icc a b) :=
    fun _ ht => (congrArg Sigma.fst (heq ht)).symm
  have hnorm := tangentNorm_eq_of_heq g (hbase hs).symm (q s).2 (segmentTangent S γ a b s)
    (Sigma.mk.inj_iff.mp (heq hs)).2
  change (∫ t in a..b, speed g γ t) = _
  rw [geodesic_piece_length_of_eqOn g C hC I q hq hab hsub γ hbase,
    C0105.constant_speed S g C hC I q hq a (hsub ⟨le_rfl, hab.le⟩) s (hsub hs),
    hnorm, mul_comm]

end Geo0701.GeodesicSegments
