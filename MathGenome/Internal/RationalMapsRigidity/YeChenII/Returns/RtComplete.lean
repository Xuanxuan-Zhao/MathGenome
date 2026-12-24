import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtComplete
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Flow
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtFlat
import MathGenome.Internal.ODEDynamics.D13Unified.Ch06.CkDependence
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Geometry.Manifold.PartitionOfUnity

noncomputable section
open Set Metric Filter MeasureTheory D13Unified
open scoped ContDiff Topology ENNReal

namespace YeChenII

open RtCompleteSpec Specs.YeChenII.FlowExist
open Specs.D13Unified.Ch01.AutonomousParameters

private def planeField (U : Set ℂ) (hU : IsOpen U) (X : ℂ → ℂ)
    (hX : ContinuousOn X U) : Field where
  domain := U
  isOpen_domain := hU
  field z := X z
  continuous_field := continuousOn_iff_continuous_domRestrict.mp hX

private theorem planeField_velocity (U : Set ℂ) (hU : IsOpen U) (X : ℂ → ℂ)
    (hX : ContinuousOn X U) : EqOn (velocity (planeField U hU X hX)) X U := by
  intro z hz
  simp [planeField, autonomousEvalValue, hz]

private theorem completeJointSmooth (F : Field) (hd : F.domain = univ)
    (hs : ContDiff ℝ ∞ (velocity F)) (ht : ∀ x, (timeInterval F x).carrier = univ) :
    ContDiff ℝ ∞ (fun q : ℝ × ℂ => flow F q.1 q.2) := by
  have hdom : Specs.YeChenII.Flow.flowDomain F = univ := by
    ext q
    change (q.2 ∈ F.domain ∧ q.1 ∈ (timeInterval F q.2).carrier) ↔ q ∈ univ
    simp [hd, ht]
  rw [contDiff_infty]
  intro n
  have h := Ch06.CkDependence.autonomous_joint_ck (n + 1) (by omega) F
    (hs.of_le (by simp)).contDiffOn
  change ContDiffOn ℝ ((n + 1 : ℕ) : ℕ∞ω) _ (Specs.YeChenII.Flow.flowDomain F) at h
  rw [hdom, contDiffOn_univ] at h
  exact h.of_le (by exact_mod_cast Nat.le_succ n)

theorem cutoffFlow : cutoffFlow_type := by
  intro S U X hS hU hSU hX
  obtain ⟨R, hR⟩ := hS.isBounded.subset_ball (0 : ℂ)
  have hO : IsOpen (U ∩ ball 0 R) := hU.inter isOpen_ball
  obtain ⟨A, hA, hSA, hAU⟩ := hS.exists_isOpen_closure_subset
    (hO.mem_nhdsSet.mpr (subset_inter hSU hR))
  obtain ⟨W, hW, hSW, hWA⟩ := hS.exists_isOpen_closure_subset
    (hA.mem_nhdsSet.mpr hSA)
  obtain ⟨χ, hχ, _, hχsupport, hχone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) hA isClosed_closure hWA
  let Y : ℂ → ℂ := fun z => χ z • X z
  have hYU : ContDiffOn ℝ ∞ Y U :=
    hχ.contDiffOn.smul ((hX.contDiffOn hU).restrict_scalars ℝ)
  have hsupport : Function.support Y ⊆ A := by
    intro z hzY
    rw [← hχsupport]
    contrapose! hzY
    have hzχ : χ z = 0 := by simpa only [Function.notMem_support] using hzY
    simp [Y, hzχ]
  have hY : ContDiff ℝ ∞ Y := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ U
    · exact hYU.contDiffAt (hU.mem_nhds hz)
    · have hzA : z ∈ (closure A)ᶜ := fun h => hz (hAU h).1
      apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hzA] with y hy
      exact Function.notMem_support.mp (fun hb => hy (subset_closure (hsupport hb)))
  have hYc : HasCompactSupport Y :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R)
      (hsupport.trans (subset_closure.trans (hAU.trans (inter_subset_right.trans ball_subset_closedBall))))
  let F := planeField univ isOpen_univ Y hY.continuous.continuousOn
  have hv : velocity F = Y := funext fun z =>
    planeField_velocity univ isOpen_univ Y hY.continuous.continuousOn (mem_univ z)
  have hsF : ContDiff ℝ ∞ (velocity F) := hv ▸ hY
  have hcF : HasCompactSupport (velocity F) := hv ▸ hYc
  have ht := FlowExist.completeFlow F rfl hsF hcF
  refine ⟨F, rfl, hsF, hcF, ⟨W, hW, hSW, ?_⟩, ht, completeJointSmooth F rfl hsF ht⟩
  intro z hz
  rw [hv, show Y z = χ z • X z from rfl, (hχone z).mp (subset_closure hz), one_smul]

theorem poleCoordinate : poleCoordinate_type := by
  intro U form X p r hU hp hPole hXp hRec
  obtain ⟨hr, R₀, hR₀, h, hh, hLaurent⟩ := hPole
  obtain ⟨R₁, hR₁, hR₁U⟩ := Metric.isOpen_iff.mp hU p hp
  let R := min R₀ R₁
  have hR : 0 < R := lt_min hR₀ hR₁
  have hsub₀ : ball p R ⊆ ball p R₀ := ball_subset_ball (min_le_left ..)
  have hsubU : ball p R ⊆ U := (ball_subset_ball (min_le_right ..)).trans hR₁U
  obtain ⟨g, hg⟩ := (hh.mono hsub₀).isExactOn_ball
  let ζ : ℂ → ℂ := fun z => (z - p) * Complex.exp (g z / r)
  have hζ : ∀ z ∈ ball p R,
      HasDerivAt ζ (Complex.exp (g z / r) * (1 + (z - p) * h z / r)) z := by
    intro z hz
    have hd := ((hasDerivAt_id z).sub_const p).mul (((hg z hz).div_const r).cexp)
    simp only [id_eq] at hd
    convert hd using 1
    ring
  have hpB : p ∈ ball p R := mem_ball_self hR
  refine ⟨R, hR, hsubU, ζ, fun z hz => (hζ z hz).differentiableAt.differentiableWithinAt,
    by simp [ζ], ?_, ?_, ?_, ?_⟩
  · rw [(hζ p hpB).deriv]
    simp
  · intro z _ hzp
    exact mul_ne_zero (sub_ne_zero.mpr hzp) (Complex.exp_ne_zero _)
  · intro z hz
    by_cases hzp : z = p
    · subst z
      simp [hXp, ζ]
    have hRec' := hRec z (hsubU hz) hzp
    rw [hLaurent z (hsub₀ hz) hzp] at hRec'
    rw [(hζ z hz).deriv]
    have he : 1 + (z - p) * h z / r = ((z - p) / r) * (r / (z - p) + h z) := by
      field_simp [hr, sub_ne_zero.mpr hzp]
    rw [he, mul_assoc, mul_assoc, hRec', mul_one]
    dsimp [ζ]
    ring
  · intro z hz hzp
    have hh := hRec z (hsubU hz) hzp
    rw [hLaurent z (hsub₀ hz) hzp] at hh
    have hzn : ζ z ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hzp) (Complex.exp_ne_zero _)
    rw [eq_div_iff hzn, (hζ z hz).deriv, hLaurent z (hsub₀ hz) hzp]
    dsimp [ζ]
    field_simp [hr, sub_ne_zero.mpr hzp]


private theorem completeTrajectory (F : Field) (hd : F.domain = univ)
    (hs : ContDiff ℝ ∞ (velocity F)) (ht : ∀ x, (timeInterval F x).carrier = univ)
    (x : ℂ) :
    ContDiff ℝ 1 (fun t => flow F t x) ∧ flow F 0 x = x ∧
    ∀ t, HasDerivAt (fun s => flow F s x) (velocity F (flow F t x)) t := by
  have h := FlowExist.maximalTrajectory F (hs.of_le (by simp)).contDiffOn x
    (by simp [hd])
  simpa only [ht, contDiffOn_univ, mem_univ, true_and, forall_const] using
    And.intro h.1.1 (And.intro h.2.2.1 h.1.2.2)

private theorem poleAvoidance
    {p r : ℂ} {R q : ℝ} {ζ X : ℂ → ℂ}
    (hq : 0 < q) (hqR : q < R) (hr : 0 ≤ r.re)
    (hζ : DifferentiableOn ℂ ζ (ball p R)) (hζp : ζ p = 0)
    (hnz : ∀ z ∈ ball p R, z ≠ p → ζ z ≠ 0)
    (hlinear : ∀ z ∈ ball p R, deriv ζ z * X z = ζ z / r) :
    ∃ O : Set ℂ, IsOpen O ∧ p ∈ O ∧ O ⊆ ball p q ∧
      ∀ (c : ℝ → ℂ), Continuous c → c 0 ∉ ball p q →
        (∀ t, c t ∈ ball p R → HasDerivAt c (X (c t)) t) →
        ∀ T ≥ (0 : ℝ), c T ∉ O := by
  have hsmall : closedBall p q ⊆ ball p R := closedBall_subset_ball hqR
  have hSphere := (sphere_subset_closedBall.trans hsmall : sphere p q ⊆ ball p R)
  obtain ⟨z₀, hz₀, hzmin⟩ := (isCompact_sphere p q).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr hq.le) ((hζ.continuousOn.mono hSphere).norm)
  have hz₀p : z₀ ≠ p := by
    intro he
    have hz : 0 = q := by simpa [he] using hz₀
    exact hq.ne' hz.symm
  let d := ‖ζ z₀‖
  have hd : 0 < d := norm_pos_iff.mpr (hnz z₀ (hSphere hz₀) hz₀p)
  let O := ball p q ∩ ζ ⁻¹' ball 0 d
  have hOo : IsOpen O :=
    (hζ.continuousOn.mono (ball_subset_ball hqR.le)).isOpen_inter_preimage isOpen_ball isOpen_ball
  refine ⟨O, hOo, ⟨mem_ball_self hq, by simpa [O, hζp] using hd⟩,
    inter_subset_left, ?_⟩
  intro c hc hc₀ hc' T hT hcT
  let A := Icc 0 T ∩ c ⁻¹' (ball p q)ᶜ
  have hA : IsCompact A := isCompact_Icc.inter_right (isOpen_ball.isClosed_compl.preimage hc)
  obtain ⟨s, hs, hsmax⟩ := hA.exists_isMaxOn
    ⟨0, ⟨left_mem_Icc.mpr hT, hc₀⟩⟩ continuous_id.continuousOn
  have hsT : s < T := lt_of_le_of_ne hs.1.2 (fun h => hs.2 (h ▸ hcT.1))
  have hinner : MapsTo c (Ioc s T) (ball p q) := by
    intro t ht
    by_contra hout
    exact (not_le_of_gt ht.1) (hsmax (show t ∈ A from ⟨⟨hs.1.1.trans ht.1.le, ht.2⟩, hout⟩))
  have hclosed : MapsTo c (Icc s T) (closedBall p q) := by
    have h := (hinner.mono_right ball_subset_closedBall).closure_left hc isClosed_closedBall
    rwa [closure_Ioc hsT.ne] at h
  have hcs : c s ∈ sphere p q := by
    exact le_antisymm (hclosed (left_mem_Icc.mpr hsT.le)) (le_of_not_gt hs.2)
  have hderive : ∀ t ∈ Icc s T,
      HasDerivAt (fun t : ℝ => ζ (c t)) (ζ (c t) / r) t := by
    intro t ht
    have hct := hsmall (hclosed ht)
    have hz := (hζ.differentiableAt (isOpen_ball.mem_nhds hct)).hasDerivAt
    have hh := (hz.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t (hc' t hct)
    simpa [Function.comp_def, ← hlinear (c t) hct, mul_comm] using hh
  let f : ℝ → ℂ := fun t => Complex.exp (-(t : ℂ) / r) * ζ (c t)
  have hzero : ∀ t ∈ Icc s T, HasDerivAt f (0 : ℂ) t := by
    intro t ht
    have hcst : HasDerivAt (fun u : ℂ => Complex.exp (-u / r))
        (Complex.exp (-(t : ℂ) / r) * (-1 / r)) (t : ℂ) :=
      (((hasDerivAt_id (t : ℂ)).neg.div_const r).cexp)
    have hh := hcst.comp_ofReal.mul (hderive t ht)
    convert hh using 1
    ring
  have heq : f T = f s := by
    apply (convex_Icc s T).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
    · exact fun t ht => (hzero t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      exact ((hzero t ht).hasFDerivAt.hasFDerivWithinAt.fderivWithin
        ((uniqueDiffOn_Icc hsT) t ht)).trans (by simp)
    · exact right_mem_Icc.mpr hsT.le
    · exact left_mem_Icc.mpr hsT.le
  have hexp : ζ (c T) = Complex.exp (((T - s : ℝ) : ℂ) / r) * ζ (c s) := by
    change Complex.exp (-(T : ℂ) / r) * ζ (c T) =
      Complex.exp (-(s : ℂ) / r) * ζ (c s) at heq
    calc
      ζ (c T) = Complex.exp ((T : ℂ) / r) * (Complex.exp (-(T : ℂ) / r) * ζ (c T)) := by
        rw [← mul_assoc, ← Complex.exp_add, neg_div, add_neg_cancel, Complex.exp_zero, one_mul]
      _ = _ := by rw [heq, ← mul_assoc, ← Complex.exp_add, Complex.ofReal_sub]; congr 2; ring
  have hre : 0 ≤ ((((T - s : ℝ) : ℂ) / r).re) := by
    simp only [div_eq_mul_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.inv_re]
    exact mul_nonneg (sub_nonneg.mpr hsT.le) (div_nonneg hr (Complex.normSq_nonneg _))
  have hnorm : d ≤ ‖ζ (c T)‖ := by
    rw [hexp, norm_mul, Complex.norm_exp]
    exact (hzmin hcs).trans (le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp_iff.mpr hre))
  exact hnorm.not_gt (by simpa [mem_ball, dist_zero_right] using hcT.2)

private theorem stayInRegion {S : Set ℂ} (hS : IsClosed S) {c : ℝ → ℂ}
    (hc : Continuous c) (hstart : c 0 ∈ interior S) {T : ℝ} (hT : 0 ≤ T)
    (hcap : ∀ t ∈ Ico 0 T, c t ∉ frontier S) : MapsTo c (Icc 0 T) S := by
  rcases hT.eq_or_lt with he | hp
  · subst T
    simpa using interior_subset hstart
  have hins : c '' Ico 0 T ⊆ interior S ∪ Sᶜ := by
    rintro _ ⟨t, ht, rfl⟩
    have hh := hcap t ht
    rw [hS.frontier_eq] at hh
    by_cases hs : c t ∈ S
    · exact Or.inl (by by_contra hn; exact hh ⟨hs, hn⟩)
    · exact Or.inr hs
  have hconn := (convex_Ico (0 : ℝ) T).isPreconnected.image c hc.continuousOn
  have hm : MapsTo c (Ico 0 T) S :=
    mapsTo_iff_image_subset.mpr <|
    (hconn.subset_left_of_subset_union isOpen_interior hS.isOpen_compl
      (disjoint_compl_right.mono_left interior_subset) hins
      ⟨c 0, mem_image_of_mem _ ⟨le_rfl, hp⟩, hstart⟩).trans interior_subset
  have hcl := hm.closure_left hc hS
  rwa [closure_Ico hp.ne] at hcl

private theorem compactFormArea {K : Set ℂ} {form : ℂ → ℂ} (hK : IsCompact K)
    (hf : ContinuousOn form K) :
    (∫⁻ z in K, ENNReal.ofReal (‖form z‖ ^ 2) ∂volume) < ⊤ := by
  have hb := (hK.image_of_continuousOn (hf.norm.pow 2)).bddAbove
  obtain ⟨M, hM⟩ := hb
  calc
    _ ≤ ∫⁻ _ in K, ENNReal.ofReal M ∂volume :=
      setLIntegral_mono measurable_const fun z hz => ENNReal.ofReal_le_ofReal
        (hM (mem_image_of_mem _ hz))
    _ < ⊤ := by
      rw [setLIntegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top

theorem preCapCompact : preCapCompact_type := by
  intro S U poles B form X F hS hU hSU hPS hP hB hBS hform hRec hPole hF
  obtain ⟨hFd, hFs, _, ⟨W, hW, hSW, hEq⟩, hFt, _⟩ := hF
  have hOne : ∀ p : poles, ∃ O : Set ℂ, IsOpen O ∧ (p : ℂ) ∈ O ∧
      ∀ x ∈ B, ∀ T ≥ (0 : ℝ), flow F T x ∉ O := by
    intro p
    let U₀ := ((U ∩ W) \ B) \ (poles \ {(p : ℂ)})
    have hU₀ : IsOpen U₀ :=
      ((hU.inter hW).sdiff hB.isClosed).sdiff (hP.sdiff).isClosed
    have hp : (p : ℂ) ∈ U₀ := by
      refine ⟨⟨⟨hSU (hPS p.property), hSW (hPS p.property)⟩, ?_⟩, by simp⟩
      exact fun h => (hBS h).2 p.property
    obtain ⟨hXp, r, hr, hLaurent⟩ := hPole p p.property
    obtain ⟨R, hR, hRU, ζ, hζ, hζp, _, hnz, hlinear, _⟩ :=
      poleCoordinate U₀ form X p r hU₀ hp hLaurent hXp (by
        intro z hz hzp
        refine hRec z ⟨hz.1.1.1, ?_⟩
        exact fun h => hz.2 ⟨h, by simpa using hzp⟩)
    obtain ⟨O, hO, hpO, hOsub, hav⟩ :=
      poleAvoidance (q := R / 2) (half_pos hR) (half_lt_self hR) hr hζ hζp hnz hlinear
    refine ⟨O, hO, hpO, ?_⟩
    intro x hx T hT
    obtain ⟨hc, hcx, hcd⟩ := completeTrajectory F hFd hFs hFt x
    apply hav _ hc.continuous _ _ T hT
    · rw [hcx]
      exact fun h => (hRU (ball_subset_ball (half_le_self hR.le) h)).1.2 hx
    · intro t ht
      have he := hEq (hRU ht).1.1.2
      simpa only [he] using hcd t
  choose O hO hpO hAvoid using hOne
  let K := S \ ⋃ p, O p
  have hK : IsCompact K := hS.diff (isOpen_iUnion hO)
  have hKsub : K ⊆ S \ poles := by
    intro z hz
    exact ⟨hz.1, fun hp => hz.2 (mem_iUnion.mpr ⟨⟨z, hp⟩, hpO ⟨z, hp⟩⟩)⟩
  refine ⟨K, hK, hKsub, compactFormArea hK (hform.continuousOn.mono ?_), ?_⟩
  · intro z hz
    exact ⟨hSU (hKsub hz).1, (hKsub hz).2⟩
  · intro x hx T hT hcap t ht
    obtain ⟨hc, hcx, _⟩ := completeTrajectory F hFd hFs hFt x
    have hstart : flow F 0 x ∈ interior S := by rw [hcx]; exact (hBS hx).1
    refine ⟨stayInRegion hS.isClosed hc.continuous hstart hT hcap ht, ?_⟩
    intro h
    obtain ⟨p, hp⟩ := mem_iUnion.mp h
    exact hAvoid p x hx t ht.1 hp


open Specs.YeChenII.Flow

private theorem localTimeOfComplete
    {F G : Field} (hFd : F.domain = univ) (hFs : ContDiff ℝ ∞ (velocity F))
    (hFt : ∀ x, (timeInterval F x).carrier = univ) (hGc : C1 G)
    (hEq : EqOn (velocity F) (velocity G) G.domain)
    {x : ℂ} {T : ℝ} (hT : 0 ≤ T)
    (hmap : MapsTo (fun t => flow F t x) (Icc 0 T) G.domain) :
    Icc 0 T ⊆ (timeInterval G x).carrier := by
  obtain ⟨hc, hx, hder⟩ := completeTrajectory F hFd hFs hFt x
  let c := fun t => flow F t x
  have hO : IsOpen (c ⁻¹' G.domain) := G.isOpen_domain.preimage hc.continuous
  obtain ⟨a, a', ha, hIa⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (hO.mem_nhds (hmap (left_mem_Icc.mpr hT)))
  obtain ⟨b', b, hb, hIb⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (hO.mem_nhds (hmap (right_mem_Icc.mpr hT)))
  have hJ0 : 0 ∈ Ioo a b := ⟨ha.1, hT.trans_lt hb.2⟩
  let J : OpenTimeInterval := ⟨⟨Ioo a b, ⟨0, hJ0⟩, ordConnected_Ioo⟩, isOpen_Ioo⟩
  have hsub : MapsTo c J.carrier G.domain := by
    intro t ht
    change t ∈ Ioo a b at ht
    by_cases hneg : t < 0
    · exact hIa ⟨ht.1, hneg.trans ha.2⟩
    by_cases hlarge : T < t
    · exact hIb ⟨hb.1.trans hlarge, ht.2⟩
    exact hmap ⟨le_of_not_gt hneg, le_of_not_gt hlarge⟩
  have htraj : Trajectory G J c := by
    refine ⟨hc.contDiffOn, hsub, ?_⟩
    intro t ht
    change HasDerivAt c (velocity G (c t)) t
    rw [← hEq (hsub ht)]
    exact hder t
  have hxG : x ∈ G.domain := by rw [← hx]; exact hsub hJ0
  have hmax := (FlowExist.maximalTrajectory G hGc x hxG).2.2.2 J c htraj hJ0 hx
  exact fun t ht => hmax.1 ⟨ha.1.trans_le ht.1, ht.2.trans_lt hb.2⟩

private theorem localFlowEq
    {F G : Field} (hFd : F.domain = univ) (hFs : C1 F) (hGc : C1 G)
    (hEq : EqOn (velocity F) (velocity G) G.domain)
    {t : ℝ} {x : ℂ} (h : (t, x) ∈ flowDomain G) :
    flow F t x = flow G t x := by
  obtain ⟨hx, ht⟩ := h
  obtain ⟨htraj, h0, hinit, _⟩ := FlowExist.maximalTrajectory G hGc x hx
  have hg : Trajectory F (timeInterval G x) (fun t => flow G t x) := by
    refine ⟨htraj.1, (by simp [hFd]), ?_⟩
    intro r hr
    change HasDerivAt (fun t => flow G t x) (velocity F (flow G r x)) r
    rw [hEq (htraj.2.1 r hr)]
    exact htraj.2.2 r hr
  exact ((FlowExist.maximalTrajectory F hFs x (by simp [hFd])).2.2.2
    _ _ hg h0 hinit).2 ht

theorem rectangleTimeForm : rectangleTimeForm_type := by
  intro F U V form X a b T σ hFd hFs hFt hU hVU hX hEq hRec hT hσ hmap
  let G := planeField U hU X hX.continuousOn
  have hvel : EqOn (velocity G) X U := planeField_velocity U hU X hX.continuousOn
  have hGcplx : DifferentiableOn ℂ (velocity G) G.domain := hX.congr hvel
  have hGc : C1 G := (hGcplx.contDiffOn hU).restrict_scalars ℝ
  have hFc : C1 F := (hFs.of_le (by simp)).contDiffOn
  have heg : EqOn (velocity F) (velocity G) G.domain := hEq.trans hvel.symm
  let P : ℂ → ℂ := fun w => flow F w.re (σ w.im)
  let R : Set ℂ := {w | w.re ∈ Icc 0 T ∧ w.im ∈ Ioo a b}
  change ContinuousOn (fun w : ℂ => deriv (fun v => flow F w.re (σ v)) w.im) R ∧ _
  have hσU : MapsTo σ (Ioo a b) G.domain := by
    intro v hv
    obtain ⟨_, h0, _⟩ := completeTrajectory F hFd hFs hFt (σ v)
    rw [← h0]
    exact hVU (hmap v hv (left_mem_Icc.mpr hT))
  have hσG : ∀ v ∈ Ioo a b, HasDerivAt σ (Complex.I * velocity G (σ v)) v := by
    intro v hv
    rw [hvel (hσU hv)]
    exact hσ v hv
  obtain ⟨hbox, hder⟩ := Flow.timeCoordinate G hGcplx (Ioo a b) σ isOpen_Ioo hσU hσG
  have hmem : R ⊆ boxDomain G (Ioo a b) σ := by
    intro w hw
    exact ⟨hw.2, hσU hw.2,
      localTimeOfComplete hFd hFs hFt hGc heg hT ((hmap w.im hw.2).mono_right hVU) hw.1⟩
  have hP : EqOn P (flowBox G σ) (boxDomain G (Ioo a b) σ) :=
    fun w hw => localFlowEq hFd hFc hGc heg hw.2
  have hOn : ∀ w ∈ R, HasDerivAt (fun t => flow F t (σ w.im)) (X (P w)) w.re ∧
      HasDerivAt (fun v => flow F w.re (σ v)) (Complex.I * X (P w)) w.im ∧
      HasDerivAt P (X (P w)) w ∧
      ∀ h : ℂ, form (P w) * (fderiv ℝ P w) h = h := by
    intro w hw
    have hm := hmem hw
    have hV : P w ∈ V := hmap w.im hw.2 hw.1
    have hu : X (P w) = velocity G (flowBox G σ w) := by
      rw [← hP hm, hvel (hVU hV)]
    have hne : X (P w) ≠ 0 := by
      intro he
      simpa [he] using hRec _ hV
    obtain ⟨_, hv, hp, _, hpull⟩ := hder w hm
    have he : P =ᶠ[𝓝 w] flowBox G σ := mem_of_superset (hbox.mem_nhds hm) hP
    have hev : (fun v => flow F w.re (σ v)) =ᶠ[𝓝 w.im]
        (fun v => flow G w.re (σ v)) := by
      let e : ℝ → ℂ := fun v => (w.re : ℂ) + (v : ℂ) * Complex.I
      have hew : e w.im = w := by simpa [e, mul_comm] using Complex.re_add_im w
      have hce : ContinuousAt e w.im := (continuous_const.add
        (Complex.continuous_ofReal.mul continuous_const)).continuousAt
      have hce' : Tendsto e (𝓝 w.im) (𝓝 w) := by
        change Tendsto e (𝓝 w.im) (𝓝 (e w.im)) at hce
        rwa [hew] at hce
      have h := he.comp_tendsto hce'
      simpa [e, P, flowBox, Function.comp_def, Complex.mul_re, Complex.mul_im] using h
    have hfd := ((hp.congr_of_eventuallyEq he).hasFDerivAt.restrictScalars ℝ).fderiv
    refine ⟨?_, hu ▸ hv.congr_of_eventuallyEq hev, hu ▸ hp.congr_of_eventuallyEq he, ?_⟩
    · obtain ⟨_, _, htime⟩ := completeTrajectory F hFd hFs hFt (σ w.im)
      simpa only [P, hEq (hVU hV)] using htime w.re
    · intro h
      have hlinear := (div_eq_iff (hu ▸ hne)).mp (hpull (hu ▸ hne) h)
      have hsame : fderiv ℝ P w = fderiv ℝ (flowBox G σ) w := by
        rw [hfd, (hp.hasFDerivAt.restrictScalars ℝ).fderiv]
      rw [hsame, hlinear, ← hu]
      calc
        form (P w) * (h * X (P w)) = h * (form (P w) * X (P w)) := by ring
        _ = h := by rw [hRec _ hV, mul_one]
  refine ⟨?_, hOn⟩
  have hσc : ContinuousOn σ (Ioo a b) := fun v hv =>
    (hσ v hv).continuousAt.continuousWithinAt
  have hPc : ContinuousOn P R := (completeJointSmooth F hFd hFs hFt).continuous.comp_continuousOn
    (Complex.continuous_re.continuousOn.prodMk
      (hσc.comp Complex.continuous_im.continuousOn (fun _ hw => hw.2)))
  apply (continuous_const.continuousOn.mul
    (hX.continuousOn.comp hPc (fun w hw => hVU (hmap w.im hw.2 hw.1)))).congr
  exact fun w hw => ((hOn w hw).2.1).deriv


open RtFlowDataSpec RtEndChartSpec
open private periodic_int_translations from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtEndChart

private theorem cylinderFlowStrip (C : RtCylDataSpec.CylinderData)
    (hf : (FlowDomain.cylinder C).finiteEnds.Nonempty) :
    ∃ (upper : Bool) (a : ℝ) (b : Option ℝ),
      (FlowDomain.cylinder C).omegaLift = strip upper a b ∧
      (FlowDomain.cylinder C).exponentialFactor = scale upper := by
  by_cases hlo : C.heights.lower = ⊥
  · have hhi : C.heights.upper ≠ ⊤ := by
      intro hhi
      obtain ⟨s, y, hy⟩ := hf
      cases s with
      | lower => simp [RtCylDataSpec.CylinderInterval.endpoint, hlo] at hy
      | upper => simp [RtCylDataSpec.CylinderInterval.endpoint, hhi] at hy
    refine ⟨false, -C.capHeight .upper, none, ?_, ?_⟩
    · ext z
      simp [FlowDomain.omegaLift, RtCylDataSpec.CylinderInterval.strip,
        RtCylDataSpec.CylinderData.truncatedHeights, hlo, hhi, strip, height]
    · simp [FlowDomain.exponentialFactor, FlowDomain.coordinateSign, FlowDomain.endSign,
        hlo, scale, mul_assoc]
  · by_cases hhi : C.heights.upper = ⊤
    · refine ⟨true, C.capHeight .lower, none, ?_, ?_⟩
      · ext z
        simp [FlowDomain.omegaLift, RtCylDataSpec.CylinderInterval.strip,
          RtCylDataSpec.CylinderData.truncatedHeights, hlo, hhi, strip, height]
      · simp [FlowDomain.exponentialFactor, FlowDomain.coordinateSign, FlowDomain.endSign,
          hlo, scale]
    · refine ⟨true, C.capHeight .lower, some (C.capHeight .upper), ?_, ?_⟩
      · ext z
        simp [FlowDomain.omegaLift, RtCylDataSpec.CylinderInterval.strip,
          RtCylDataSpec.CylinderData.truncatedHeights, hlo, hhi, strip, height]
      · simp [FlowDomain.exponentialFactor, FlowDomain.coordinateSign, FlowDomain.endSign,
          hlo, scale]

theorem flowCoordinateArea : flowCoordinateArea_type := by
  intro D η E hE hdata
  cases D with
  | disk W Δ =>
    let f : ℂ → ℝ≥0∞ := fun z => ENNReal.ofReal (‖flowTimeForm η Δ z‖ ^ 2)
    change (Measure.map id ((volume.restrict DiskSpec.unitDisk).withDensity f)) E =
      ∫⁻ z in E ∩ id '' DiskSpec.unitDisk, f z ∂volume
    rw [Measure.map_id, image_id, withDensity_apply _ hE, Measure.restrict_restrict hE]
  | cylinder C =>
    let D := FlowDomain.cylinder C
    obtain ⟨hfinite, hperiod⟩ := hdata
    obtain ⟨upper, a, b, hstrip, hscale⟩ := cylinderFlowStrip C hfinite
    have hproj : D.project = chart upper := by
      funext z
      change Complex.exp (D.exponentialFactor * z) = _
      rw [hscale]
      rfl
    obtain ⟨hmap, hsurj, _, hder, hfiber⟩ := stripExponential upper a b
    have homega : D.omega = chartDomain a b := by
      change D.project '' D.omegaLift = _
      rw [hproj, hstrip]
      exact Subset.antisymm hmap.image_subset hsurj
    let f := flowTimeForm η D.Δ
    have hp : UnitPeriodicOn (strip upper a b) f := by
      intro z hz
      exact hperiod z (hstrip.symm ▸ hz)
    have hcoeff : ∀ z ∈ strip upper a b,
        flowCoordinateForm D η (chart upper z) * (chart upper z * scale upper) = f z := by
      intro z hz
      let u := chart upper z
      have hdenom := (hder z).2
      have hrep : chart upper (D.representative u) = chart upper z := by
        change Complex.exp (scale upper * (Complex.log u / D.exponentialFactor)) = u
        rw [hscale, mul_comm, div_mul_cancel₀ _ (right_ne_zero_of_mul hdenom)]
        exact Complex.exp_log (left_ne_zero_of_mul hdenom)
      obtain ⟨j, hj⟩ := (hfiber z (D.representative u)).mp hrep.symm
      change f (D.representative u) / (D.exponentialFactor * u) * (u * scale upper) = _
      rw [hscale, mul_comm (scale upper) u, div_mul_cancel₀ _ hdenom, hj]
      exact periodic_int_translations hp hz j
    have hDom : MeasurableSet (chartDomain a b) :=
      (measurableSet_lt measurable_const continuous_norm.measurable).inter
        (measurableSet_lt continuous_norm.measurable measurable_const)
    have hChart : Measurable (chart upper) :=
      (Complex.continuous_exp.comp (continuous_const.mul continuous_id)).measurable
    have hRep : D.flatRepresentatives = RtFlatSpec.fundamentalStrip ∩ strip upper a b := by
      change D.omegaLift ∩ {z | z.re ∈ Ico (0 : ℝ) 1} = _
      rw [hstrip, inter_comm]
      rfl
    let Q := E ∩ chartDomain a b
    have hQ : MeasurableSet Q := hE.inter hDom
    have heq : chart upper ⁻¹' E ∩ D.flatRepresentatives =
        RtFlatSpec.flatRepresentatives upper a b Q := by
      rw [hRep]
      ext z
      constructor
      · rintro ⟨he, hfund, hz⟩
        exact ⟨⟨hfund, hz⟩, he, hmap hz⟩
      · rintro ⟨⟨hfund, hz⟩, he, _⟩
        exact ⟨he, hfund, hz⟩
    change flowFormArea D η E = ∫⁻ z in E ∩ D.omega,
      ENNReal.ofReal (‖flowCoordinateForm D η z‖ ^ 2) ∂volume
    rw [flowFormArea, hproj, Measure.map_apply hChart hE, withDensity_apply _
      (hE.preimage hChart), Measure.restrict_restrict (hE.preimage hChart), heq, homega]
    exact flatFormArea upper a b Q f (flowCoordinateForm D η)
      hQ.nullMeasurableSet inter_subset_right hcoeff

end YeChenII
