import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.AffineGeodesics
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.PairingAlongMaps
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.ConeTopology
import MathGenome.Internal.RiemannianGeometry01.Geo0701.GeodesicSegments

set_option autoImplicit false

namespace Geo0702.Causal.AffineGeodesics

open Specs.Geo0702.Causal.AffineGeodesics Specs.Geo0702.Causal.Conventions
open SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.ConnectionData P202.MetricData P202.GeodesicData P202.SecondVariationData
open P202.Geometry.GeodesicIVP (affineInterval affineCurve_comp)
open D13Unified (OpenTimeInterval)
open Set

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}

theorem maximal_flow : MaximalFlowType.{u} := by
  intro n M _ S C
  obtain ⟨F, hF⟩ := Geo0701.C0105.family_exists S C
  exact ⟨F, hF, Geo0701.C0105.domain_open_smooth S C F hF⟩

theorem maximal_unique : MaximalUniqueType.{u} := by
  intro n M _ S
  exact Geo0701.C0105.maximal_unique S

theorem maximal_affine : MaximalAffineType.{u} := by
  intro n M _ S
  exact Geo0701.C0105.maximal_affine S

theorem constant_affine : ConstantAffineType.{u} := by
  intro n M _ S C q b
  have h : affineCurve S q 0 b = constantCurve S (q b).1 := by
    funext t
    change (⟨(q (0 * t + b)).1, (0 : ℝ) • (q (0 * t + b)).2⟩ : Phase S) = ⟨(q b).1, 0⟩
    have ht : 0 * t + b = b := by simp
    rw [ht, zero_smul]
  rw [h]
  exact Geo0701.C0105.zero_maximal S C (q b).1

private theorem affineCurve_congrAt {q r : ℝ → Phase S} {a b t : ℝ}
    (h : q (a * t + b) = r (a * t + b)) :
    affineCurve S q a b t = affineCurve S r a b t :=
  congrArg (fun z : Phase S => (⟨z.1, a • z.2⟩ : Phase S)) h

theorem compact_segment : CompactSegmentType.{u} := by
  intro n M _ S C a b γ hab
  let r : ℝ → Phase S := fun t => ⟨γ t, segmentTangent S γ a b t⟩
  let d : ℝ := b - a
  have hd : 0 < d := sub_pos.mpr hab
  change IsAffineGeodesicSegment C γ a b ↔
    ∃ (I : OpenTimeInterval) (q : ℝ → Phase S),
      P202.GeodesicData.IsMaximalThrough S C (affineCurve S r d a 0) I q ∧
      Icc (0 : ℝ) 1 ⊆ I.carrier ∧ EqOn q (affineCurve S r d a) (Icc (0 : ℝ) 1)
  rw [Geo0701.GeodesicSegments.affine_iff_extension C γ hab]
  constructor
  · rintro ⟨J, q, hsub, hq, heq⟩
    let K := affineInterval J d a hd.ne'
    have htime : ∀ t ∈ Icc (0 : ℝ) 1, d * t + a ∈ Icc a b := by
      intro t ht
      refine ⟨le_add_of_nonneg_left (mul_nonneg hd.le ht.1), ?_⟩
      calc
        d * t + a ≤ d * 1 + a := add_le_add (mul_le_mul_of_nonneg_left ht.2 hd.le) le_rfl
        _ = b := by simp [d]
    have hunit : Icc (0 : ℝ) 1 ⊆ K.carrier := fun t ht => hsub (htime t ht)
    have hshift : EqOn (affineCurve S q d a) (affineCurve S r d a) (Icc 0 1) := by
      intro t ht
      exact affineCurve_congrAt (heq (htime t ht))
    obtain ⟨I, p, hp⟩ := Geo0701.C0105.maximal_exists S C (affineCurve S r d a 0)
    have hzero : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have hK := hp.2.2.2 K (affineCurve S q d a) (hunit hzero) (hshift hzero)
      (Geo0701.C0105.affine_geodesic S C J.carrier q d a hq)
    exact ⟨I, p, hp, hunit.trans hK.1,
      fun _ ht => (hK.2 (hunit ht)).trans (hshift ht)⟩
  · rintro ⟨I, q, hq, hsub, heq⟩
    let e : ℝ := d⁻¹
    let f : ℝ := -(e * a)
    let J := affineInterval I e f (inv_ne_zero hd.ne')
    have hunit : ∀ t ∈ Icc a b, e * t + f ∈ Icc (0 : ℝ) 1 := by
      intro t ht
      have h : e * t + f = (t - a) / d := by
        simp [e, f, div_eq_inv_mul, sub_eq_add_neg, mul_add]
      rw [h]
      exact ⟨div_nonneg (sub_nonneg.mpr ht.1) hd.le,
        (div_le_one hd).mpr (sub_le_sub_right ht.2 a)⟩
    refine ⟨J, affineCurve S q e f, fun t ht => hsub (hunit t ht),
      Geo0701.C0105.affine_geodesic S C I.carrier q e f hq.2.2.1, ?_⟩
    have hde : d * e = 1 := mul_inv_cancel₀ hd.ne'
    have hdf : d * f + a = 0 := by
      simp [f, ← mul_assoc, hde]
    have hinv : affineCurve S (affineCurve S r d a) e f = r := by
      rw [affineCurve_comp, hde, hdf]
      funext t
      simp [affineCurve]
    intro t ht
    have ht' := affineCurve_congrAt (a := e) (b := f) (t := t) (heq (hunit t ht))
    rwa [hinv] at ht'

theorem zero_velocity : ZeroVelocityType.{u} := by
  intro n M _ S C I q hq s hs hz
  let p := (q s).1
  have hconst := (Geo0701.C0105.zero_maximal S C p).2.2.1
  have heq : q s = constantCurve S p s := by
    change q s = ⟨(q s).1, 0⟩
    conv_rhs => rw [← hz]
  have h := Geo0701.GeodesicSegments.overlap_unique C I OpenTimeInterval.whole
    q (constantCurve S p) hq hconst s ⟨hs, mem_univ s⟩ heq
  exact fun t ht => h ⟨ht, mem_univ t⟩

private theorem causal_directions_disjoint {g : LorentzMetric S} (o : TimeOrientation g)
    (p : M) (v : TangentSpace S p)
    (h : g.toPseudoMetric.form p v v ≤ 0)
    (hf : v ∈ o.futureCausal p) :
    v ∉ @closure _ (fiberTopology S p) (o.past p) \ {0} := by
  obtain ⟨w, hw, he⟩ := o.component p
  have hwf : w ∈ o.future p := by
    rw [he]
    exact @mem_connectedComponentIn _ (fiberTopology S p) w _ hw
  have hsign := Geo0702.Causal.ConeAlgebra.timeDirectionSign o p w v hwf h
  exact fun hp => (not_lt_of_gt (hsign.2.2.1.mp hf)) (hsign.2.2.2.mp hp)

theorem causal_direction : CausalDirectionType.{u} := by
  intro n M _ S g o C hC I q hq s hs hcausal
  have hne : ∀ t ∈ I.carrier, (q t).2 ≠ 0 := by
    intro t ht hz
    have hconst := zero_velocity C I q hq t ht hz hs
    have hs0 : (q s).2 = 0 := by
      have h := congrArg (fun z : Phase S => z.2 = 0) hconst
      rw [h]
      rfl
    exact hcausal.elim (fun h => h.1 hs0) (fun h => h.1 hs0)
  have hnonpos : ∀ t ∈ I.carrier, g.toPseudoMetric.form (q t).1 (q t).2 (q t).2 ≤ 0 := by
    intro t ht
    rw [Geo0702.Causal.PairingAlongMaps.constant_pairing g.toPseudoMetric C hC I q hq t ht s hs]
    exact hcausal.elim (fun h => h.2.le) (fun h => h.2.le)
  have hall : ∀ t ∈ I.carrier, IsCausal g.toPseudoMetric (q t).2 := by
    intro t ht
    rcases lt_or_eq_of_le (hnonpos t ht) with h | h
    · exact Or.inl ⟨hne t ht, h⟩
    · exact Or.inr ⟨hne t ht, h⟩
  obtain ⟨G, _, hG⟩ := Geo0701.C0105.spray_exists S C
  have hcont := ((hG I q).mpr hq).1
  have hdir := Geo0702.Causal.ConeTopology.constantTimeDirection o I.carrier q
    I.ordConnected.isPreconnected hcont hall
  intro t ht
  refine ⟨hall t ht, ?_⟩
  rcases hdir with hf | hp
  · exact ⟨⟨fun _ => hf s hs, fun _ => hf t ht⟩,
      ⟨fun h => (causal_directions_disjoint o _ _ (hnonpos t ht) (hf t ht) h).elim,
       fun h => (causal_directions_disjoint o _ _ (hnonpos s hs) (hf s hs) h).elim⟩⟩
  · exact ⟨⟨fun h => (causal_directions_disjoint o _ _ (hnonpos t ht) h (hp t ht)).elim,
       fun h => (causal_directions_disjoint o _ _ (hnonpos s hs) h (hp s hs)).elim⟩,
      ⟨fun _ => hp s hs, fun _ => hp t ht⟩⟩

end Geo0702.Causal.AffineGeodesics
