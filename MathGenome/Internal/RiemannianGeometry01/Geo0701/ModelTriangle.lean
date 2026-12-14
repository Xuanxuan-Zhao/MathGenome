import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.ModelTriangle
import MathGenome.Internal.RiemannianGeometry01.Geo0701.ModelHinge
import MathGenome.Internal.RiemannianGeometry01.Geo0701.ModelRadius
import MathGenome.Internal.RiemannianGeometry01.Geo0701.ModelIdentities
import MathGenome.Internal.RiemannianGeometry01.Geo0701.ModelFunctions
import MathGenome.Internal.RiemannianGeometry01.Geo0701.TriangleData
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.HopfRinow
import Mathlib.Topology.Order.IntermediateValue

set_option autoImplicit false

noncomputable section

open scoped ENNReal
open Set
open SmoothManifolds.AtlasData SmoothManifolds.TangentData SmoothManifolds.MaximalFlowData
open P202.SpaceFormData P202.HyperboloidData P202.MetricData P202.ConnectionData
  P202.LeviCivitaData P202.GeodesicData P202.CompletenessData P202.HopfRinowData
  P202.CompleteExponentialData P202.CurvatureData P202.ModelPolarData
open P202.Geometry

namespace Geo0701.ModelTriangle

open Specs.Geo0701.ModelTriangle Specs.Geo0701.ModelHinge
open Specs.Geo0701.TriangleData
open Geo0701.ModelFunctions
open CompleteExponentialMinimizers (lengthDistance_nonneg lengthDistance_comm
  lengthDistance_self lengthDistance_triangle lengthDistance_eq_zero_iff)

private theorem radius_toReal {k : ℝ} (hk : 0 < k) :
    (Specs.Geo0701.ModelFunctions.bValue k).toReal = Real.pi / Real.sqrt k := by
  simp [Specs.Geo0701.ModelFunctions.bValue, P202.PolarIntegrationData.rho, hk, ENNReal.toReal_ofReal,
    (div_pos Real.pi_pos (Real.sqrt_pos.mpr hk)).le]

private theorem upper_le_sum (k a d : ℝ) : oppositeUpper k a d ≤ a + d := by
  unfold oppositeUpper
  split_ifs
  · exact min_le_left _ _
  · exact le_rfl

private def distanceRange (k a d : ℝ) :=
  Icc 0 (if 0 < k then Real.pi / Real.sqrt k else a + d)

private theorem end_lengths_mem {k a d : ℝ} (ha : a ∈ comparisonInterval k)
    (hd : d ∈ comparisonInterval k) :
    |a - d| ∈ distanceRange k a d ∧ oppositeUpper k a d ∈ distanceRange k a d := by
  have ha0 : 0 < a := ha.1
  have hd0 : 0 < d := hd.1
  by_cases hk : 0 < k
  · have haB := ha.2 hk
    have hdB := hd.2 hk
    rw [distanceRange, ite_eq_left hk, oppositeUpper, ite_eq_left hk, radius_toReal hk]
    refine ⟨⟨abs_nonneg _, abs_le.mpr ⟨by linarith, by linarith⟩⟩, ⟨?_, ?_⟩⟩
    · exact le_min (by linarith) (by linarith)
    · by_cases h : a + d ≤ Real.pi / Real.sqrt k
      · exact (min_le_left _ _).trans h
      · exact (min_le_right _ _).trans (by linarith)
  · rw [distanceRange, ite_eq_right hk, oppositeUpper, ite_eq_right hk]
    exact ⟨⟨abs_nonneg _, abs_le.mpr ⟨by linarith, by linarith⟩⟩, ⟨by linarith, le_rfl⟩⟩

/-- A strictly increasing continuous transform of the distance makes each
cosine law affine in the cosine of the angle. -/
private theorem scalar_law {k a d : ℝ} (ha : a ∈ comparisonInterval k)
    (hd : d ∈ comparisonInterval k) :
    ∃ (F : ℝ → ℝ) (A W : ℝ), Continuous F ∧ StrictMonoOn F (distanceRange k a d) ∧
      0 < W ∧ (∀ β e, CosineLaw k a d β e → F e = A - W * Real.cos β) ∧
      F |a - d| = A - W ∧ F (oppositeUpper k a d) = A + W := by
  have ha0 : 0 < a := ha.1
  have hd0 : 0 < d := hd.1
  by_cases hk0 : k = 0
  · subst k
    refine ⟨fun x => x ^ 2, a ^ 2 + d ^ 2, 2 * a * d, by fun_prop, ?_, by positivity,
      ?_, ?_, ?_⟩
    · intro x hx y _ hxy
      exact (sq_lt_sq₀ hx.1 (hx.1.trans hxy.le)).mpr hxy
    · intro β e he
      simpa [CosineLaw, mul_assoc] using he
    · dsimp only
      rw [sq_abs]
      ring
    · simp only [oppositeUpper, lt_irrefl, ite_false]
      ring
  have hc (t : ℝ) : deriv (Specs.Geo0701.ModelFunctions.sValue k) t = companion k t :=
    (ModelIdentities.hasDerivAt_s k t).deriv
  by_cases hk : 0 < k
  · let h := Real.sqrt k
    have hh : 0 < h := Real.sqrt_pos.mpr hk
    have hh2 : h ^ 2 = k := Real.sq_sqrt hk.le
    have hs (t : ℝ) : Specs.Geo0701.ModelFunctions.sValue k t = Real.sin (h * t) / h :=
      ite_eq_left hk
    have hc' (t : ℝ) : deriv (Specs.Geo0701.ModelFunctions.sValue k) t = Real.cos (h * t) := by
      rw [hc]
      exact ite_eq_left hk
    have hprod : k * Specs.Geo0701.ModelFunctions.sValue k a *
        Specs.Geo0701.ModelFunctions.sValue k d = Real.sin (h * a) * Real.sin (h * d) := by
      rw [hs, hs, ← hh2]
      field_simp
    have hweight : 0 < Real.sin (h * a) * Real.sin (h * d) := by
      rw [← hprod]
      exact mul_pos (mul_pos hk (ModelIdentities.s_pos ha)) (ModelIdentities.s_pos hd)
    refine ⟨fun x => -Real.cos (h * x), -(Real.cos (h * a) * Real.cos (h * d)),
      Real.sin (h * a) * Real.sin (h * d), by fun_prop, ?_, hweight, ?_, ?_, ?_⟩
    · intro x hx y hy hxy
      have hmem {x : ℝ} (hx : x ∈ distanceRange k a d) : h * x ∈ Icc 0 Real.pi := by
        rw [distanceRange, ite_eq_left hk] at hx
        exact ⟨mul_nonneg hh.le hx.1, by
          simpa only [mul_comm h x] using (le_div_iff₀ hh).mp hx.2⟩
      exact neg_lt_neg (Real.strictAntiOn_cos (hmem hx) (hmem hy) (mul_lt_mul_of_pos_left hxy hh))
    · intro β e he
      simp only [CosineLaw, ite_eq_right hk0, hc', hprod] at he
      dsimp only
      rw [he]
      ring
    · dsimp only
      have habs : h * |a - d| = |h * (a - d)| := by rw [abs_mul, abs_of_pos hh]
      rw [habs, Real.cos_abs, mul_sub, Real.cos_sub]
      ring
    · dsimp only
      rw [oppositeUpper, ite_eq_left hk, radius_toReal hk]
      have hsph : h * (2 * (Real.pi / h) - a - d) = 2 * Real.pi - (h * a + h * d) := by
        field_simp
        ring
      rw [show Real.sqrt k = h from rfl]
      rcases le_total (a + d) (2 * (Real.pi / h) - a - d) with hle | hle
      · rw [min_eq_left hle, mul_add, Real.cos_add]
        ring
      · rw [min_eq_right hle, hsph, Real.cos_two_pi_sub, Real.cos_add]
        ring
  · have hkn : k < 0 := lt_of_le_of_ne (le_of_not_gt hk) hk0
    let h := Real.sqrt (-k)
    have hh : 0 < h := Real.sqrt_pos.mpr (neg_pos.mpr hkn)
    have hh2 : h ^ 2 = -k := Real.sq_sqrt (neg_nonneg.mpr hkn.le)
    have hs (t : ℝ) : Specs.Geo0701.ModelFunctions.sValue k t = Real.sinh (h * t) / h := by
      simp [Specs.Geo0701.ModelFunctions.sValue, P202.ConstantCurvaturePolarData.s, hk, hk0, h]
    have hc' (t : ℝ) : deriv (Specs.Geo0701.ModelFunctions.sValue k) t = Real.cosh (h * t) := by
      rw [hc]
      change (if 0 < k then _ else if k = 0 then _ else _) = _
      rw [ite_eq_right hk, ite_eq_right hk0]
    have hprod : k * Specs.Geo0701.ModelFunctions.sValue k a *
        Specs.Geo0701.ModelFunctions.sValue k d = -(Real.sinh (h * a) * Real.sinh (h * d)) := by
      have hk' : k = -(h ^ 2) := by linarith
      rw [hs, hs, hk']
      field_simp
    have hweight : 0 < Real.sinh (h * a) * Real.sinh (h * d) :=
      mul_pos (Real.sinh_pos_iff.mpr (mul_pos hh ha0)) (Real.sinh_pos_iff.mpr (mul_pos hh hd0))
    refine ⟨fun x => Real.cosh (h * x), Real.cosh (h * a) * Real.cosh (h * d),
      Real.sinh (h * a) * Real.sinh (h * d), by fun_prop, ?_, hweight, ?_, ?_, ?_⟩
    · intro x hx y hy hxy
      rw [Real.cosh_lt_cosh, abs_of_nonneg (mul_nonneg hh.le hx.1),
        abs_of_nonneg (mul_nonneg hh.le hy.1)]
      exact mul_lt_mul_of_pos_left hxy hh
    · intro β e he
      simp only [CosineLaw, ite_eq_right hk0, hc', hprod] at he
      dsimp only
      rw [he]
      ring
    · dsimp only
      have habs : h * |a - d| = |h * (a - d)| := by rw [abs_mul, abs_of_pos hh]
      rw [habs, Real.cosh_abs, mul_sub, Real.cosh_sub]
    · dsimp only
      rw [oppositeUpper, ite_eq_right hk, mul_add, Real.cosh_add]


universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
  {S : SmoothManifold n .euclidean M} {g : RiemannianMetric S}
  {C : Connection (tangentBundle S)} {k : ℝ}

private theorem hinge_profile (hhinge : HingeGeometry k g C)
    (hdiam : 0 < k → ∀ x y, lengthDistance g x y ≤ Real.pi / Real.sqrt k)
    (p : M) {a d : ℝ} (ha : a ∈ comparisonInterval k) (hd : d ∈ comparisonInterval k) :
    ∃ f : ℝ → ℝ, ContinuousOn f (Icc 0 Real.pi) ∧ StrictMonoOn f (Icc 0 Real.pi) ∧
      f 0 = |a - d| ∧ f Real.pi = oppositeUpper k a d ∧
      ∀ (u v : TangentSpace S p) (q r : ℝ → Phase S),
        IsUnitRay g C p u q → IsUnitRay g C p v r →
        lengthDistance g (q a).1 (r d).1 = f (Real.arccos (pairing g p u v)) := by
  classical
  obtain ⟨hrays, hrad, hlaw⟩ := hhinge p
  obtain ⟨F, A, W, hFc, hFm, hW, hF, hleft, hright⟩ := scalar_law ha hd
  have hmem (u v : TangentSpace S p) (q r : ℝ → Phase S)
      (hq : IsUnitRay g C p u q) (hr : IsUnitRay g C p v r) :
      lengthDistance g (q a).1 (r d).1 ∈ distanceRange k a d := by
    refine ⟨lengthDistance_nonneg g _ _, ?_⟩
    change _ ≤ if 0 < k then Real.pi / Real.sqrt k else a + d
    split_ifs with hk
    · exact hdiam hk _ _
    · have ht := lengthDistance_triangle g (q a).1 p (r d).1
      rw [lengthDistance_comm g (q a).1 p] at ht
      exact ht.trans_eq (congrArg₂ (· + ·) (hrad u q hq a ha) (hrad v r hr d hd))
  have hex (β : ℝ) (hβ : β ∈ Icc 0 Real.pi) :
      ∃ e ∈ distanceRange k a d, F e = A - W * Real.cos β := by
    obtain ⟨u, v, q, r, hq, hr, hang⟩ := hrays β hβ
    refine ⟨_, hmem u v q r hq hr, hF β _ ?_⟩
    rw [← hang]
    exact hlaw u v q r hq hr a ha d hd
  let f (β : ℝ) := if hβ : β ∈ Icc 0 Real.pi then (hex β hβ).choose else 0
  have hf (β : ℝ) (hβ : β ∈ Icc 0 Real.pi) :
      f β ∈ distanceRange k a d ∧ F (f β) = A - W * Real.cos β := by
    simpa only [f, dite_eq_left hβ] using (hex β hβ).choose_spec
  let g' (β : Icc (0 : ℝ) Real.pi) : distanceRange k a d :=
    ⟨f β, (hf β β.property).1⟩
  have : CompactSpace (distanceRange k a d) :=
    isCompact_iff_compactSpace.mp (show IsCompact (distanceRange k a d) from isCompact_Icc)
  have hemb : Topology.IsEmbedding (fun x : distanceRange k a d => F x) :=
    (hFc.comp continuous_subtype_val).isClosedEmbedding
      (fun x y h => Subtype.ext (hFm.injOn x.property y.property h)) |>.isEmbedding
  have hcont : ContinuousOn f (Icc 0 Real.pi) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have hg' : Continuous g' := by
      apply hemb.continuous_iff.mpr
      change Continuous (fun β : Icc (0 : ℝ) Real.pi => F (f β))
      simp_rw [fun β : Icc (0 : ℝ) Real.pi => (hf β β.property).2]
      fun_prop
    exact continuous_subtype_val.comp hg'
  have h0 := hf 0 (left_mem_Icc.mpr Real.pi_pos.le)
  have hπ := hf Real.pi (right_mem_Icc.mpr Real.pi_pos.le)
  obtain ⟨hlo, hhi⟩ := end_lengths_mem ha hd
  refine ⟨f, hcont, ?_, hFm.injOn h0.1 hlo ?_, hFm.injOn hπ.1 hhi ?_, ?_⟩
  · intro x hx y hy hxy
    apply (hFm.lt_iff_lt (hf x hx).1 (hf y hy).1).mp
    rw [(hf x hx).2, (hf y hy).2]
    exact sub_lt_sub_left (mul_lt_mul_of_pos_left (Real.strictAntiOn_cos hx hy hxy) hW) _
  · rw [h0.2, hleft, Real.cos_zero, mul_one]
  · rw [hπ.2, hright, Real.cos_pi]
    ring
  · intro u v q r hq hr
    let β := Real.arccos (pairing g p u v)
    have hβ : β ∈ Icc 0 Real.pi := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
    exact hFm.injOn (hmem u v q r hq hr) (hf β hβ).1
      ((hF β _ (hlaw u v q r hq hr a ha d hd)).trans (hf β hβ).2.symm)

private theorem admissible_bounds {a d e : ℝ} (h : AdmissibleLengths k a d e) :
    ENNReal.ofReal a < b k ∧ ENNReal.ofReal d < b k ∧ ENNReal.ofReal e < b k ∧
      e ∈ Icc |a - d| (oppositeUpper k a d) := by
  obtain ⟨ha, hd, he, ha', hd', he', hper⟩ := h
  have hlo : |a - d| ≤ e := abs_le.mpr ⟨by linarith, by linarith⟩
  by_cases hk : 0 < k
  · have h := hper hk
    rw [radius_toReal hk] at h
    have hb : 0 < Real.pi / Real.sqrt k := div_pos Real.pi_pos (Real.sqrt_pos.mpr hk)
    simp only [b, P202.PolarIntegrationData.rho, ite_eq_left hk, ENNReal.ofReal_lt_ofReal_iff hb]
    rw [oppositeUpper, ite_eq_left hk, radius_toReal hk]
    exact ⟨by linarith, by linarith, by linarith, hlo, le_min he' (by linarith)⟩
  · simpa [b, P202.PolarIntegrationData.rho, hk, oppositeUpper] using
      (show e ∈ Icc |a - d| (a + d) from ⟨hlo, he'⟩)


omit [ConnectedSpace M] in
private theorem geodesic_on_whole (hcomplete : GeodesicallyComplete S C)
    {F : CurveFamily (Phase S)} (hF : IsMaximalFamily S C F) (w : Phase S) :
    IsGeodesicOn S C univ (F.curve w) := by
  have h := (hF w).2.2.1
  rwa [hcomplete _ _ _ (hF w)] at h

private def sideBetween (hC : IsLeviCivita g C) (hg : LengthMetricComplete g)
    (p q : M) : Side g C p q := by
  classical
  by_cases hpq : p = q
  · subst q
    exact ⟨hC, D13Unified.OpenTimeInterval.whole, constantCurve S p, subset_univ _,
      GeodesicIVP.constant_is_geodesic C p, rfl, rfl,
      fun h => False.elim ((lt_irrefl _) (by simpa only [lengthDistance_self] using h)),
      fun _ _ _ => rfl⟩
  · let L := lengthDistance g p q
    have hL : 0 < L := lt_of_le_of_ne (lengthDistance_nonneg g p q)
      (Ne.symm (mt (lengthDistance_eq_zero_iff g p q).mp hpq))
    have hcomplete := MetricGeodesicCompleteness.metric_complete_geodesically_complete S g C hC hg
    let F := (ExponentialNormalCoordinates.family_exists S C).choose
    have hF : IsMaximalFamily S C F := (ExponentialNormalCoordinates.family_exists S C).choose_spec
    have hmin := (HopfRinow.complete_conclusions g C hC hg F hF p).1 q
    let v := hmin.choose
    let γ := hmin.choose_spec.choose
    obtain ⟨_, _, hq, _, _, _, hlen, hdist, _⟩ := hmin.choose_spec.choose_spec
    change P202.CurveData.length g γ = tangentNorm g p v at hlen
    have hv : tangentNorm g p v = L := hlen.symm.trans hdist
    let w : Phase S := ⟨p, v⟩
    let Q := F.curve w
    have hinit : Q 0 = w := (hF w).2.1
    have hnorm (t : ℝ) : tangentNorm g (Q t).1 (Q t).2 = L := by
      rw [GeodesicIVP.speed_is_constant g C hC D13Unified.OpenTimeInterval.whole Q
        (geodesic_on_whole hcomplete hF w) (s := t) (t := 0) (by trivial) (by trivial), hinit]
      exact hv
    refine ⟨hC, D13Unified.OpenTimeInterval.whole, affineCurve S Q L⁻¹ 0,
      subset_univ _, ?_, ?_, ?_, ?_, fun hz => False.elim (hL.ne' hz)⟩
    · intro t _
      exact GeodesicIVP.geodesic_affine C L⁻¹ 0
        (geodesic_on_whole hcomplete hF w) t (by trivial)
    · simp only [affineCurve, mul_zero, add_zero, hinit, w]
    · change (Q (L⁻¹ * L + 0)).1 = q
      rw [add_zero, inv_mul_cancel₀ hL.ne']
      exact hq
    · intro _ t _
      change tangentNorm g (Q (L⁻¹ * t + 0)).1 (L⁻¹ • (Q (L⁻¹ * t + 0)).2) = 1
      rw [SmoothMetrics.tangentNorm_smul, hnorm, abs_of_pos (inv_pos.mpr hL),
        inv_mul_cancel₀ hL.ne']

omit [ConnectedSpace M] in
private theorem initialPhase_eq (w : Phase S) (p : M) (h : w.1 = p) :
    w = ⟨p, h ▸ w.2⟩ := by
  subst p
  rfl

private theorem ray_extends_side {p x : M} (s : Side g C p x) (hs : 0 < s.length)
    (hcomplete : GeodesicallyComplete S C) :
    ∃ q : ℝ → Phase S, IsUnitRay g C p s.initialVelocity q ∧ (q s.length).1 = x := by
  obtain ⟨F, hF⟩ := ExponentialNormalCoordinates.family_exists S C
  let w : Phase S := ⟨p, s.initialVelocity⟩
  let Q := F.curve w
  have hwhole := geodesic_on_whole hcomplete hF w
  have hstart : 0 ∈ s.domain.carrier := s.segment_subset ⟨le_rfl, hs.le⟩
  have hend : s.length ∈ s.domain.carrier := s.segment_subset ⟨hs.le, le_rfl⟩
  have heq := ((hF w).2.2.2 s.domain s.phase hstart
    (initialPhase_eq (s.phase 0) p s.start_eq) s.geodesic).2
  refine ⟨Q, ⟨(hF w).2.1, hwhole, ?_⟩, ?_⟩
  · intro t
    rw [GeodesicIVP.speed_is_constant g C s.leviCivita D13Unified.OpenTimeInterval.whole
      Q hwhole (s := t) (t := 0) (by trivial) (by trivial)]
    change tangentNorm g (F.curve w 0).1 (F.curve w 0).2 = 1
    rw [heq hstart]
    exact s.unit_speed hs 0 ⟨le_rfl, hs.le⟩
  · exact (congrArg Sigma.fst (heq hend)).trans s.end_eq

private theorem triangle_geometry (hC : IsLeviCivita g C) (hg : LengthMetricComplete g)
    (hhinge : HingeGeometry k g C)
    (hdiam : 0 < k → ∀ x y, lengthDistance g x y ≤ Real.pi / Real.sqrt k) :
    TriangleGeometry k g C := by
  have hprofile := hinge_profile hhinge hdiam
  refine ⟨?_, ?_, ?_⟩
  · intro p a d ha hd
    obtain ⟨f, hc, hm, h0, hπ, hr⟩ := hprofile p ha hd
    exact ⟨f, hc, hm, h0, hπ, (hhinge p).1, hr⟩
  · intro p a d e h
    obtain ⟨haB, hdB, heB, he⟩ := admissible_bounds h
    have ha (h : 0 < a) : a ∈ comparisonInterval k :=
      (mem_comparisonInterval k a).mpr ⟨h, haB⟩
    have hd (h : 0 < d) : d ∈ comparisonInterval k :=
      (mem_comparisonInterval k d).mpr ⟨h, hdB⟩
    obtain ⟨han, hdn, _, hineqA, hineqD, hineqE, _⟩ := h
    refine ⟨haB, hdB, heB, ?_⟩
    have hvertices : ∃ x y, lengthDistance g p x = a ∧ lengthDistance g p y = d ∧
        lengthDistance g x y = e := by
      rcases han.eq_or_lt with hza | hpa
      · rcases hdn.eq_or_lt with hzd | hpd
        · refine ⟨p, p, ?_, ?_, ?_⟩ <;> rw [lengthDistance_self] <;> linarith
        · obtain ⟨u, _, q, _, hq, _, _⟩ := (hhinge p).1 0 ⟨le_rfl, Real.pi_pos.le⟩
          have hqdist := (hhinge p).2.1 u q hq d (hd hpd)
          exact ⟨p, (q d).1, (lengthDistance_self g p).trans hza, hqdist,
            hqdist.trans (by linarith)⟩
      · rcases hdn.eq_or_lt with hzd | hpd
        · obtain ⟨u, _, q, _, hq, _, _⟩ := (hhinge p).1 0 ⟨le_rfl, Real.pi_pos.le⟩
          have hqdist := (hhinge p).2.1 u q hq a (ha hpa)
          exact ⟨(q a).1, p, hqdist, (lengthDistance_self g p).trans hzd,
            (lengthDistance_comm g _ _).trans (hqdist.trans (by linarith))⟩
        · obtain ⟨f, hfc, _, h0, hπ, hf⟩ := hprofile p (ha hpa) (hd hpd)
          have he' : e ∈ Icc (f 0) (f Real.pi) := by rwa [h0, hπ]
          obtain ⟨β, hβ, hfe⟩ := intermediate_value_Icc Real.pi_pos.le hfc he'
          obtain ⟨u, v, q, r, hq, hr, hangle⟩ := (hhinge p).1 β hβ
          refine ⟨(q a).1, (r d).1, (hhinge p).2.1 u q hq a (ha hpa),
            (hhinge p).2.1 v r hr d (hd hpd), ?_⟩
          exact (hf u v q r hq hr).trans ((congrArg f hangle).trans hfe)
    obtain ⟨x, y, hx, hy, hxy⟩ := hvertices
    let T : Triangle g C := ⟨![p, x, y], fun i => sideBetween hC hg _ _⟩
    exact ⟨T, rfl, hx, hxy, (lengthDistance_comm g y p).trans hy⟩
  · intro p x y s t hs ht hsB htB
    have hcomplete := MetricGeodesicCompleteness.metric_complete_geodesically_complete S g C hC hg
    obtain ⟨q, hq, hqx⟩ := ray_extends_side s hs hcomplete
    obtain ⟨r, hr, hry⟩ := ray_extends_side t ht hcomplete
    obtain ⟨f, _, hm, h0, hπ, hf⟩ := hprofile p
      ((mem_comparisonInterval k s.length).mpr ⟨hs, hsB⟩)
      ((mem_comparisonInterval k t.length).mpr ⟨ht, htB⟩)
    have hval : lengthDistance g x y = f (includedAngle s t hs ht) := by
      simpa only [hqx, hry, includedAngle] using hf _ _ q r hq hr
    have hangle : includedAngle s t hs ht ∈ Icc 0 Real.pi :=
      Geo0701.TriangleData.includedAngle_mem s t hs ht
    have hp := Real.pi_pos.le
    constructor
    · intro he
      exact hm.injOn hangle (left_mem_Icc.mpr hp) (hval.symm.trans (he.trans h0.symm))
    · intro he
      have hle := hm.monotoneOn hangle (right_mem_Icc.mpr hp) hangle.2
      apply hm.injOn hangle (right_mem_Icc.mpr hp)
      exact le_antisymm hle (by rw [hπ, ← hval, he]; exact upper_le_sum k s.length t.length)

theorem euclidean : Specs.Geo0701.ModelTriangle.euclideanType := by
  intro G hG
  let : ConnectedSpace (E 2) := hG.1
  exact triangle_geometry G.leviCivita hG.2.2.1
    (ModelHinge.euclidean 2 le_rfl G hG) (fun hk => (lt_irrefl _ hk).elim)

theorem spherical : Specs.Geo0701.ModelTriangle.sphericalType := by
  intro k hk A B hB
  let : ConnectedSpace (Sphere 2 (Real.sqrt k)⁻¹) := hB.1
  refine triangle_geometry B.leviCivita hB.2.2.1 (ModelHinge.spherical 2 le_rfl k hk A B hB) ?_
  intro _ x y
  have hR := inv_pos.mpr (Real.sqrt_pos.mpr hk)
  have hdist := (ModelRadius.spherical 2 le_rfl _ hR A B hB).2
  simpa only [div_eq_mul_inv] using ((hdist.2 x).1 y).2.1

theorem hyperbolic : Specs.Geo0701.ModelTriangle.hyperbolicType := by
  intro k hk R S g C hS hg hC hconnected hcomplete
  let : ConnectedSpace (Hyperboloid 2 R) := hconnected
  exact triangle_geometry hC hcomplete (ModelHinge.hyperbolic 2 le_rfl k hk S g C hS hg hC)
    (fun h => (lt_asymm h hk).elim)

theorem models : Specs.Geo0701.ModelTriangle.modelsType := by
  obtain ⟨⟨_, G, hG, _⟩, hpositive, hnegative⟩ := ModelRadius.models 2 le_rfl
  refine ⟨⟨G, hG, euclidean G hG⟩, ?_, ?_⟩
  · intro k hk
    obtain ⟨_, A, B, hB, _, _, R, hR, hK⟩ := hpositive k hk
    exact ⟨A, B, hB, spherical k hk A B hB, R, hR, hK⟩
  · intro k hk
    obtain ⟨_, S, g, C, hS, hg, hC, hc, hs, hm, _, _, _, R, hR, hK⟩ := hnegative k hk
    exact ⟨S, g, C, hS, hg, hC, hc, hs, hm, hyperbolic k hk S g C hS hg hC hc hm, R, hR, hK⟩

end Geo0701.ModelTriangle
