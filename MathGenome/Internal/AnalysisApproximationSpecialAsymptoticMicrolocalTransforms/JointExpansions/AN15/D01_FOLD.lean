import Mathlib.Analysis.Calculus.Deriv.Prod
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.D01_FOLD
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.InitialFold
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.FoldIteration
import Mathlib.Analysis.Analytic.CPolynomial
open Filter Metric Set
open scoped Topology ComplexConjugate
noncomputable section
namespace JointExpansions.AN15
open Specs.JointExpansions.AN15 (foldReal foldOdd mixedFold realFoldValues)
local notation "P" => ℂ × ℂ
local notation "O" => ((0,0) : P)

private lemma afst {p : P} : AnalyticAt ℂ (fun p : P => p.1) p :=
  (ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _
private lemma asnd {p : P} : AnalyticAt ℂ (fun p : P => p.2) p :=
  (ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _

private lemma solveOp {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (D : E →L[ℂ] E) (f : ℂ → E) (hf : AnalyticAt ℂ f 0) :
    ∃ G : P → E, AnalyticAt ℂ G O ∧ ∀ᶠ p in 𝓝 O, G p - p.1^2 • D (G p) = f p.2 := by
  let B := fun p : P => p.1^2 • D
  have hb : AnalyticAt ℂ B O := (afst.pow 2).smul (analyticAt_const (v := D))
  have h0 : B O = 0 := by unfold B; rw [zero_pow (by decide : 2 ≠ 0),zero_smul]
  have hi : AnalyticAt ℂ (fun p => Ring.inverse (1 - B p)) O := by
    have H := analyticAt_inverse_one_sub ℂ (E →L[ℂ] E)
    rw [← h0] at H
    exact H.comp hb
  let G := fun p : P => (Ring.inverse (1 - B p)) (f p.2)
  have hf' : AnalyticAt ℂ (fun p : P => f p.2) O := hf.comp (f := fun p : P => p.2) asnd
  have hg := ((ContinuousLinearMap.id ℂ (E →L[ℂ] E)).analyticAt_bilinear _).comp (hi.prod hf')
  refine ⟨G,hg,?_⟩
  filter_upwards [hb.continuousAt.norm.eventually (gt_mem_nhds (show ‖B O‖ < 1 by rw [h0]; simp))] with p hp
  exact congrArg (fun T : E →L[ℂ] E => T (f p.2))
    (Ring.mul_inverse_cancel _ (isUnit_one_sub_of_norm_lt_one (show ‖B p‖ < 1 from hp)))

set_option maxHeartbeats 600000 in
private lemma evalAnalytic {r : ℝ} (hr : 0 < r) (f : ℂ → DiskAlg r)
    (hf : AnalyticAt ℂ f 0) :
    AnalyticAt ℂ (fun p : P => extendDisk (f p.2).val p.1) O := by
  obtain ⟨hc,L,hL,_⟩ := diskDivision hr
  let D : DiskAlg r →L[ℂ] DiskAlg r :=
    (ContinuousLinearMap.snd ℂ ℂ (DiskAlg r)).comp
      ((ContinuousLinearMap.snd ℂ ℂ (ℂ × DiskAlg r)).comp L.symm.toContinuousLinearMap)
  obtain ⟨G,hg,he⟩ := solveOp D f hf
  have ha := L.symm.toContinuousLinearMap.analyticAt (G O) |>.comp hg
  have H : AnalyticAt ℂ (fun p : P => (L.symm (G p)).1 - (L.symm (G p)).2.1 * p.1) O := by
    have h1 := (ContinuousLinearMap.fst ℂ ℂ (ℂ × DiskAlg r)).analyticAt _ |>.comp ha
    have h2 := (ContinuousLinearMap.snd ℂ ℂ (ℂ × DiskAlg r)).analyticAt _ |>.comp ha
    exact h1.sub (((ContinuousLinearMap.fst ℂ ℂ (DiskAlg r)).analyticAt _ |>.comp h2).mul
      afst)
  apply H.congr
  filter_upwards [he, (show ∀ᶠ x : ℂ in 𝓝 0, x ∈ ball 0 r from ball_mem_nhds _ hr).prod_inl_nhds (0 : ℂ)]
    with p e hz
  let z : Disk r := ⟨p.1, ball_subset_closedBall hz⟩
  have E := congrArg (fun g : DiskAlg r => g.val z) e
  change (G p).val z - p.1^2 * (L.symm (G p)).2.2.val z = (f p.2).val z at E
  have l := hL (L.symm (G p)).1 (L.symm (G p)).2.1 (L.symm (G p)).2.2 z
  simp only [Prod.mk.eta,L.apply_symm_apply] at l
  rw [extendDisk_eq _ z.property]
  rw [l] at E
  simp only [z,add_sub_cancel_right] at E
  exact E

private lemma box {Q : P → Prop} (h : ∀ᶠ p in 𝓝 O, Q p) :
    ∃ r : ℝ, 0 < r ∧ ∀ x s : ℂ, ‖x‖ ≤ r → ‖s‖ ≤ r → Q (x,s) := by
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨r/2,half_pos hr,fun x s hx hs => hb ?_⟩
  simp only [mem_ball,Prod.dist_eq,dist_zero_right,max_lt_iff]
  exact ⟨hx.trans_lt (half_lt_self hr),hs.trans_lt (half_lt_self hr)⟩

private lemma small {r : ℝ} (hr : 0 < r) : ∀ᶠ x : ℂ in 𝓝 0, ‖x‖ < r :=
  continuous_norm.continuousAt.eventually (gt_mem_nhds (by simpa))

private structure Germ (φ : P → ℂ) (c : ℂ) (A ζ : ℂ → ℂ) (t : P → ℂ) : Prop where
  a : AnalyticAt ℂ A 0
  q : AnalyticAt ℂ ζ 0
  coord : AnalyticAt ℂ t O
  a0 : A 0 = φ O
  q0 : ζ 0 = 0
  t0 : t O = 0
  dt : HasDerivAt (fun x => t (x,0)) c 0
  eq : ∀ᶠ p in 𝓝 O, φ p = A p.2 + cubicPhase (ζ p.2) (t p)
  real : foldReal φ c →
    (∀ᶠ s in 𝓝 0, conj s = s → conj (A s) = A s ∧ conj (ζ s) = ζ s) ∧
    ∀ᶠ p in 𝓝 O, conj p.1 = p.1 → conj p.2 = p.2 → conj (t p) = t p
  odd : foldOdd φ → (∀ᶠ s in 𝓝 0, A s = 0) ∧
    ∀ᶠ p in 𝓝 O, t (-p.1,p.2) = -t p

variable {φ : P → ℂ} {c : ℂ} {A ζ : ℂ → ℂ} {t X : P → ℂ}

private lemma alongZero {Q : P → Prop} (h : ∀ᶠ p in 𝓝 O, Q p) :
    ∀ᶠ x : ℂ in 𝓝 0, Q (x,0) :=
  (continuous_id.prodMk (continuous_const (y := (0 : ℂ)))).continuousAt.eventually h

private lemma alongParam {Q : P → Prop} (h : ∀ᶠ p in 𝓝 O, Q p) :
    ∀ᶠ s : ℂ in 𝓝 0, Q (0,s) :=
  ((continuous_const (y := (0 : ℂ))).prodMk continuous_id).continuousAt.eventually h

set_option maxHeartbeats 1200000 in
private lemma makeGerm (h : foldInput φ c) : ∃ A ζ t, Germ φ c A ζ t := by
  obtain ⟨z,Y,hz,hy,hd,az,ay,hl,hr,ho,R,hR,_,hi,_⟩ := initialFold φ c h
  let K := fun p : P => φ (Y p.1,p.2) - φ O - p.1^3/3
  have ak : AnalyticAt ℂ K O := by
    have a : AnalyticAt ℂ φ (Y 0,0) := by rw [hy]; exact h.1
    have b : AnalyticAt ℂ (fun p : P => Y p.1) O := ay.comp (f := fun p : P => p.1) afst
    exact ((a.comp₂ b asnd).sub analyticAt_const).sub ((afst.pow 3).div_const)
  have ty : Tendsto Y (𝓝 0) (𝓝 0) := by simpa only [hy] using ay.continuousAt.tendsto
  have tz : Tendsto z (𝓝 0) (𝓝 0) := by simpa only [hz] using az.continuousAt.tendsto
  have ok : ∀ᶠ p in 𝓝 O, foldOdd φ → K (-p.1,p.2) = -K p := by
    by_cases H : foldOdd φ
    · have zo := ho (alongZero H)
      have yo : ∀ᶠ u in 𝓝 (0 : ℂ), Y (-u) = -Y u := by
        filter_upwards [ty.eventually zo, ty.neg.eventually (by simpa using hl : ∀ᶠ x in 𝓝 (-0 : ℂ),
          Y (z x) = x ∧ φ (x,0) = φ O + z x ^ 3 / 3), small hR] with u e f hu
        have e' := (hi u (by simpa [mem_closedBall] using hu.le)).1
        rw [e,e'] at f
        exact f.1
      have e0 : φ O = 0 := by
        have e := (show ∀ᶠ p in 𝓝 O, φ (-p.1,p.2) = -φ p from H).self_of_nhds
        simp only [neg_zero] at e
        linear_combination e / 2
      have tp : Tendsto (fun p : P => (Y p.1,p.2)) (𝓝 O) (𝓝 O) :=
        (ty.comp (continuous_fst.tendsto O)).prodMk_nhds (continuous_snd.tendsto O)
      filter_upwards [yo.prod_inl_nhds (0 : ℂ), tp.eventually H] with p e f _
      unfold K
      rw [e,show φ (-Y p.1,p.2) = -φ (Y p.1,p.2) from f,e0]
      ring
    · exact Eventually.of_forall fun _ e => (H e).elim
  obtain ⟨r,hpos,hbox⟩ := box (ak.eventually_analyticAt.and (ok.and ((small hR).prod_inl_nhds (0 : ℂ))))
  have ha : ∀ u : Disk r, AnalyticAt ℂ K (u.val,0) := fun u =>
    (hbox _ _ (by simpa only [mem_closedBall,dist_zero_right] using u.property) (by simpa using hpos.le)).1
  have hk : ∀ u : Disk r, K (u.val,0) = 0 := by
    intro u
    have hu := (hbox u.val 0 (by simpa only [mem_closedBall,dist_zero_right] using u.property) (by simpa using hpos.le)).2.2
    unfold K
    rw [(hi u.val (by simpa [mem_closedBall] using hu.le)).2]
    ring
  obtain ⟨_,δ,_,_,hδ,F,hF,dF,_,hfe⟩ := foldIteration hpos K ha hk 1 one_pos
  have := (diskDivision hpos).1
  have aF := dF.analyticAt (ball_mem_nhds (0 : ℂ) hδ)
  let A := fun s => φ O + (F s).1
  let q := fun s => (F s).2.1
  let t := fun p : P => z p.1 + extendDisk (F p.2).2.2.val (z p.1)
  have a2 := ((ContinuousLinearMap.snd ℂ ℂ (ℂ × DiskAlg r)).analyticAt _).comp aF
  have aA : AnalyticAt ℂ A 0 := analyticAt_const.add
    (((ContinuousLinearMap.fst ℂ ℂ (ℂ × DiskAlg r)).analyticAt _).comp aF)
  have aq : AnalyticAt ℂ q 0 := ((ContinuousLinearMap.fst ℂ ℂ (DiskAlg r)).analyticAt _).comp a2
  have ah := evalAnalytic hpos (fun s => (F s).2.2)
    (((ContinuousLinearMap.snd ℂ ℂ (DiskAlg r)).analyticAt _).comp a2)
  have at' : AnalyticAt ℂ t O := by
    have b : AnalyticAt ℂ (fun p : P => z p.1) O := az.comp (f := fun p : P => p.1) afst
    have e : (z (0 : ℂ), (0 : ℂ)) = O := by rw [hz]
    rw [← e] at ah
    exact b.add (ah.comp₂ b asnd)
  have htz : (fun x => t (x,0)) = z := by
    funext x
    simp [t,hF,extendDisk]
  have hs : ∀ᶠ s : ℂ in 𝓝 0, s ∈ ball 0 δ := ball_mem_nhds _ hδ
  have hu : ∀ᶠ x : ℂ in 𝓝 0, z x ∈ closedBall 0 r :=
    tz.eventually (closedBall_mem_nhds _ hpos)
  refine ⟨A,q,t,aA,aq,at',by simp [A,hF],by simp [q,hF],(congrFun htz 0).trans hz,
    by rw [htz]; exact hd,?_,?_,?_⟩
  · filter_upwards [hl.prod_inl_nhds (0 : ℂ), hu.prod_inl_nhds (0 : ℂ),
      hs.prod_inr_nhds (0 : ℂ)] with p e u v
    have E := (hfe _ v).2.1 ⟨z p.1,u⟩
    dsimp only [K] at E
    rw [e.1] at E
    unfold A q t cubicPhase Specs.JointExpansions.AN15.cubicPhase
    rw [extendDisk_eq _ u]
    linear_combination -E
  · intro H
    have H0 := H.2.self_of_nhds (map_zero _) (map_zero _)
    have hyz := hr ⟨H.1, by
      filter_upwards [alongZero H.2] with x hx e
      exact hx e (map_zero _)⟩
    have hp : ∀ᶠ p in 𝓝 O, conj p.2 = p.2 → conj p.1 = p.1 →
        conj (φ (p.2,p.1)) = φ (p.2,p.1) := (continuous_swap.tendsto O).eventually H.2
    have er : ∀ᶠ s : ℂ in 𝓝 0, conj s = s →
        conj (F s).1 = (F s).1 ∧ conj (F s).2.1 = (F s).2.1 ∧
        ∀ u ∈ closedBall (0 : ℂ) r, conj u = u →
          conj (extendDisk (F s).2.2.val u) = extendDisk (F s).2.2.val u := by
      filter_upwards [hs, foldRealInput hpos K ha,hp.curry_nhds] with s v w l e
      have ht : Tendsto Complex.ofReal (𝓝 0) (𝓝 0) := by simpa using Complex.continuous_ofReal.tendsto 0
      have j : ∀ᶠ x : ℝ in 𝓝 0, conj (K (x,s)) = K (x,s) := by
        filter_upwards [ht.eventually hyz,ht.eventually (ty.eventually l)] with x a b
        have m : conj (φ (Y x,s)) = φ (Y x,s) := b (a (Complex.conj_ofReal x)).2 e
        simp [K,m,H0,show conj (3 : ℂ) = 3 by exact map_ofNat _ _]
      have E := (hfe s v).2.2.2.1 (w e j)
      rw [e] at E
      refine ⟨E.1.symm,E.2.1.symm,fun u u' eu => ?_⟩
      simpa only [eu] using (E.2.2 u u').symm
    constructor
    · filter_upwards [er] with s e g
      exact ⟨by simp [A,H0,(e g).1],(e g).2.1⟩
    · filter_upwards [er.prod_inr_nhds (0 : ℂ),hyz.prod_inl_nhds (0 : ℂ),
        hu.prod_inl_nhds (0 : ℂ)] with p e f u x s
      exact (map_add _ _ _).trans (congrArg₂ (· + ·) (f x).1 ((e s).2.2 _ u (f x).1))
  · intro H
    have e0 : φ O = 0 := by
      have e := (show ∀ᶠ p in 𝓝 O, φ (-p.1,p.2) = -φ p from H).self_of_nhds
      simp only [neg_zero] at e
      linear_combination e / 2
    have eo : ∀ᶠ s : ℂ in 𝓝 0, (F s).1 = 0 ∧ ∀ u ∈ closedBall (0 : ℂ) r,
        extendDisk (F s).2.2.val (-u) = -extendDisk (F s).2.2.val u := by
      filter_upwards [hs,small hpos] with s v w
      exact (hfe s v).2.2.2.2 fun u h' =>
        (hbox _ _ (by simpa only [mem_closedBall,dist_zero_right] using h') w.le).2.1 H
    constructor
    · filter_upwards [eo] with s e
      simp [A,e0,e.1]
    · filter_upwards [eo.prod_inr_nhds (0 : ℂ),(ho (alongZero H)).prod_inl_nhds (0 : ℂ),
        hu.prod_inl_nhds (0 : ℂ)] with p e f u
      simp only [t,f,e.2 _ u,neg_add]

private def dx (t : P → ℂ) (p : P) := fderiv ℂ t p (1,0)

private lemma dxAnalytic {p : P} (a : AnalyticAt ℂ t p) : AnalyticAt ℂ (dx t) p :=
  ((ContinuousLinearMap.apply ℂ ℂ ((1,0) : P)).analyticAt _).comp a.fderiv

private lemma dxDeriv {p : P} (a : AnalyticAt ℂ t p) :
    HasDerivAt (fun x => t (x,p.2)) (dx t p) p.1 :=
  a.differentiableAt.hasFDerivAt.comp_hasDerivAt (f := fun x => (x,p.2)) p.1
    ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _))

private lemma invert (g : Germ φ c A ζ t) (hc : c ≠ 0) :
    ∃ X : P → ℂ, AnalyticAt ℂ X O ∧ X O = 0 ∧
      (∀ᶠ p in 𝓝 O, X (t p,p.2) = p.1) ∧ ∀ᶠ p in 𝓝 O, t (X p,p.2) = p.1 := by
  let F := fun p : P => (t p,p.2)
  let L := (fderiv ℂ t O).prod (ContinuousLinearMap.snd ℂ ℂ ℂ)
  have hd : fderiv ℂ t O (1,0) = c := (dxDeriv g.coord).unique g.dt
  have inj : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).2
    rintro ⟨x,s⟩ h
    have e : s = 0 := congrArg Prod.snd h
    subst s
    have u : fderiv ℂ t O (x,0) = 0 := congrArg Prod.fst h
    have v : ((x,0) : P) = x • ((1,0) : P) := by simp
    rw [v,map_smul,hd,smul_eq_mul] at u
    simp [(mul_eq_zero.mp u).resolve_right hc]
  have sur : Function.Surjective L := LinearMap.surjective_of_injective (f := L.toLinearMap) inj
  let i := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr inj)
    (LinearMap.range_eq_top.mpr sur)
  have d : HasStrictFDerivAt F i.toContinuousLinearMap O :=
    g.coord.hasStrictFDerivAt.prodMk (ContinuousLinearMap.snd ℂ ℂ ℂ).hasStrictFDerivAt
  let R := d.toOpenPartialHomeomorph F
  have hm : O ∈ R.source := d.mem_toOpenPartialHomeomorph_source
  have a : AnalyticAt ℂ R O := g.coord.prod asnd
  have b : AnalyticAt ℂ R.symm O := by
    have e : R O = O := Prod.ext g.t0 rfl
    simpa only [e] using R.analyticAt_symm' (i := i) hm a d.hasFDerivAt.fderiv
  have l : ∀ᶠ p in 𝓝 O, R.symm (F p) = p := d.eventually_left_inverse
  have r : ∀ᶠ p in 𝓝 O, F (R.symm p) = p := by
    have e : F O = O := Prod.ext g.t0 rfl
    have hm2 : O ∈ R.target := by simpa only [show R O = O from e] using R.map_source hm
    filter_upwards [R.open_target.mem_nhds hm2] with y hy
    exact R.right_inv hy
  refine ⟨fun p => (R.symm p).1,afst.comp b,?_,?_,?_⟩
  · have e := l.self_of_nhds
    simp only [F,g.t0] at e
    exact congrArg Prod.fst e
  · filter_upwards [l] with p e
    exact congrArg Prod.fst e
  · filter_upwards [r] with p e
    have h := congrArg Prod.snd e
    change (R.symm p).2 = p.2 at h
    have k : t (R.symm p) = p.1 := congrArg Prod.fst e
    simpa only [h,Prod.mk.eta] using (show t ((R.symm p).1,(R.symm p).2) = p.1 from k)

private lemma chart (h : foldInput φ c) (g : Germ φ c A ζ t)
    (a : AnalyticAt ℂ X O) (x0 : X O = 0)
    (l : ∀ᶠ p in 𝓝 O, X (t p,p.2) = p.1) (r : ∀ᶠ p in 𝓝 O, t (X p,p.2) = p.1) :
    normalizedFoldChart φ c A ζ t X := by
  obtain ⟨b,hb,f⟩ := box (g.coord.eventually_analyticAt.and (g.eq.and l))
  have tx : Tendsto X (𝓝 O) (𝓝 0) := by simpa [x0] using a.continuousAt.tendsto
  obtain ⟨d,hd,k⟩ := box (a.eventually_analyticAt.and (r.and (tx.eventually (small hb))))
  obtain ⟨e,he,j⟩ := box ((g.a.eventually_analyticAt.and g.q.eventually_analyticAt).prod_inr_nhds (0 : ℂ))
  let δ := min b (min d e)
  have hδ : 0 < δ := lt_min hb (lt_min hd he)
  have v : ∀ s ∈ ball (0 : ℂ) δ, ‖s‖ ≤ b ∧ ‖s‖ ≤ d ∧ ‖s‖ ≤ e := by
    intro s hs
    simpa [mem_ball,δ] using (show dist s 0 ≤ δ from (mem_ball.mp hs).le)
  refine ⟨h,g.a0,g.q0,g.t0,g.dt,b,d,δ,hb,hd,hδ,?_,?_,?_,?_,?_⟩
  · exact fun s hs => (j 0 s (by simpa using he.le) (v s hs).2.2).1
  · exact fun s hs => (j 0 s (by simpa using he.le) (v s hs).2.2).2
  · exact fun p hp => (f _ _ (by simpa only [dist_zero_right] using (mem_ball.mp hp.1).le)
      (v _ hp.2).1).1
  · exact fun p hp => (k _ _ (by simpa only [dist_zero_right] using (mem_ball.mp hp.1).le)
      (v _ hp.2).2.1).1
  intro s hs
  have vs := v s (by simpa [mem_ball] using hs)
  refine ⟨fun x hx => (f x s hx.le vs.1).2.1,?_,fun u hu =>
    ⟨(k u s hu.le vs.2.1).2.2,(k u s hu.le vs.2.1).2.1⟩⟩
  intro x hx y hy e
  have ex := (f x s (by simpa only [dist_zero_right] using (mem_ball.mp hx).le) vs.1).2.2
  have ey := (f y s (by simpa only [dist_zero_right] using (mem_ball.mp hy).le) vs.1).2.2
  exact ex.symm.trans ((congrArg (fun u => X (u,s)) e).trans ey)

private lemma slice {Q : P → Prop} {p : P} (h : ∀ᶠ q in 𝓝 p, Q q) :
    ∀ᶠ x in 𝓝 p.1, Q (x,p.2) :=
  (continuous_id.prodMk (continuous_const (y := p.2))).continuousAt.eventually h

private lemma first (g : Germ φ c A ζ t) :
    ∀ᶠ p in 𝓝 O, deriv (fun x => φ (x,p.2)) p.1 = (t p ^ 2 - ζ p.2) * dx t p := by
  filter_upwards [g.coord.eventually_analyticAt,g.eq.eventually_nhds] with p a e
  have d := dxDeriv a
  have D := (((d.pow 3).div_const 3).sub (d.const_mul (ζ p.2))).const_add (A p.2)
  have E : (fun x => φ (x,p.2)) =ᶠ[𝓝 p.1]
      (fun x => A p.2 + (t (x,p.2)^3 / 3 - ζ p.2 * t (x,p.2))) := slice e
  refine E.deriv_eq.trans (D.deriv.trans ?_)
  norm_num
  ring

private lemma mixed (g : Germ φ c A ζ t) (hc : c ≠ 0) :
    HasDerivAt ζ (-mixedFold φ / c) 0 := by
  have d := (dxAnalytic g.coord).curry_right.differentiableAt.hasDerivAt
  have u := g.coord.curry_right.differentiableAt.hasDerivAt
  have v := g.q.differentiableAt.hasDerivAt
  have E : (fun s => deriv (fun x => φ (x,s)) 0) =ᶠ[𝓝 0]
      (fun s => (t (0,s)^2 - ζ s) * dx t (0,s)) := alongParam (first g)
  have m : mixedFold φ = -deriv ζ 0 * c := by
    unfold mixedFold
    refine E.deriv_eq.trans ((((u.pow 2).sub v).mul d).deriv.trans ?_)
    have e : dx t O = c := (dxDeriv g.coord).unique g.dt
    simp [g.t0,g.q0,e]
  rw [m,neg_mul,neg_neg,mul_div_cancel_right₀ _ hc]
  exact v

private lemma roots {Q : P → Prop} (g : Germ φ c A ζ t) (h : ∀ᶠ p in 𝓝 O, Q p) :
    ∀ᶠ s in 𝓝 (0 : ℂ), ∀ u : ℂ, u^2 = ζ s → Q (u,s) := by
  obtain ⟨r,hr,hb⟩ := box h
  have tq : Tendsto ζ (𝓝 0) (𝓝 0) := by simpa [g.q0] using g.q.continuousAt.tendsto
  filter_upwards [small hr,tq.eventually (small (pow_pos hr 2))] with s hs hq u e
  rw [← e,norm_pow] at hq
  exact hb u s (by nlinarith) hs.le

private lemma reflectCoord (g : Germ φ c A ζ t) (H : foldReal φ c) :
    ∀ᶠ p in 𝓝 O, conj p.2 = p.2 → t (conj p.1,p.2) = conj (t p) := by
  obtain ⟨r,hr,hb⟩ := box g.coord.eventually_analyticAt
  have ha : ∀ z : Disk r, AnalyticAt ℂ t (z.val,0) :=
    fun z => hb _ _ (by simpa only [mem_closedBall,dist_zero_right] using z.property) (by simpa using hr.le)
  have hp : ∀ᶠ p in 𝓝 O, conj p.2 = p.2 → conj p.1 = p.1 →
      conj (t (p.2,p.1)) = t (p.2,p.1) := (continuous_swap.tendsto O).eventually (g.real H).2
  filter_upwards [((foldRealInput hr t ha).and hp.curry_nhds).prod_inr_nhds (0 : ℂ),
    (small hr).prod_inl_nhds (0 : ℂ)] with p h u e
  have ht : Tendsto Complex.ofReal (𝓝 0) (𝓝 0) := by simpa using Complex.continuous_ofReal.tendsto 0
  have k := h.1 e (by
    filter_upwards [ht.eventually h.2] with x a
    exact a (Complex.conj_ofReal x) e) p.1 (by simpa [mem_closedBall] using u.le)
  rwa [e] at k

private lemma realDx (g : Germ φ c A ζ t) (H : foldReal φ c) :
    ∀ᶠ p in 𝓝 O, conj p.1 = p.1 → conj p.2 = p.2 → conj (dx t p) = dx t p := by
  filter_upwards [g.coord.eventually_analyticAt,(reflectCoord g H).eventually_nhds] with p a h x s
  have d := (dxDeriv a).conj_conj
  rw [x] at d
  apply (d.congr_of_eventuallyEq _).unique (dxDeriv a)
  filter_upwards [slice h] with y hy
  simp only [Function.comp_apply,hy s,starRingEnd_self_apply]

private lemma realX (g : Germ φ c A ζ t) (H : foldReal φ c)
    (tx : Tendsto (fun p : P => (X p,p.2)) (𝓝 O) (𝓝 O))
    (l : ∀ᶠ p in 𝓝 O, X (t p,p.2) = p.1) (r : ∀ᶠ p in 𝓝 O, t (X p,p.2) = p.1) :
    ∀ᶠ p in 𝓝 O, conj p.1 = p.1 → conj p.2 = p.2 → conj (X p) = X p := by
  have tc : Tendsto (fun p : P => (conj p.1,p.2)) (𝓝 O) (𝓝 O) := by
    simpa using ((Complex.continuous_conj.comp continuous_fst).prodMk continuous_snd).tendsto O
  filter_upwards [tx.eventually (tc.eventually l),tx.eventually (reflectCoord g H),r] with p a b e u s
  change X (t (conj (X p),p.2),p.2) = conj (X p) at a
  have d : t (conj (X p),p.2) = conj (t (X p,p.2)) := b s
  rw [d,e,u,Prod.mk.eta] at a
  exact a.symm

private lemma second (g : Germ φ c A ζ t) :
    ∀ᶠ p in 𝓝 O, t p ^ 2 = ζ p.2 →
      HasDerivAt (deriv (fun x => φ (x,p.2))) (2 * t p * dx t p ^ 2) p.1 := by
  filter_upwards [g.coord.eventually_analyticAt,(first g).eventually_nhds] with p a h e
  have d := (((dxDeriv a).pow 2).sub_const (ζ p.2)).mul (dxDeriv (dxAnalytic a))
  have eq : deriv (fun x => φ (x,p.2)) =ᶠ[𝓝 p.1]
      (fun x => (t (x,p.2)^2 - ζ p.2) * dx t (x,p.2)) := slice h
  apply HasDerivAt.congr_of_eventuallyEq _ eq
  convert d using 1
  norm_num [e]
  ring

private lemma realSecond {f : ℂ → ℂ} {x d : ℂ} (a : AnalyticAt ℂ f x)
    (hx : conj x = x) (hd : HasDerivAt (deriv f) d x) :
    iteratedDeriv 2 (fun y : ℝ => (f y).re) x.re = d.re := by
  have hx' := Complex.conj_eq_iff_re.mp hx
  have h : HasDerivAt (deriv f) d (x.re : ℂ) := by rwa [hx']
  have ht : Tendsto Complex.ofReal (𝓝 x.re) (𝓝 x) := by
    simpa only [hx'] using Complex.continuous_ofReal.tendsto x.re
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  apply HasDerivAt.deriv
  apply h.real_of_complex.congr_of_eventuallyEq
  filter_upwards [ht.eventually a.eventually_analyticAt] with y hy
  exact hy.differentiableAt.hasDerivAt.real_of_complex.deriv

private lemma dxNe (g : Germ φ c A ζ t) (hc : c ≠ 0) :
    ∀ᶠ p in 𝓝 O, dx t p ≠ 0 := by
  have e : dx t O = c := (dxDeriv g.coord).unique g.dt
  exact (dxAnalytic g.coord).continuousAt.eventually_ne (by rwa [e])

private lemma signs (h : foldInput φ c) (g : Germ φ c A ζ t) (hc : c ≠ 0)
    (H : foldReal φ c) (tx : Tendsto (fun p : P => (X p,p.2)) (𝓝 O) (𝓝 O))
    (r : ∀ᶠ p in 𝓝 O, t (X p,p.2) = p.1)
    (rx : ∀ᶠ p in 𝓝 O, conj p.1 = p.1 → conj p.2 = p.2 → conj (X p) = X p) :
    realFoldValues φ A ζ X := by
  have all := roots g (r.and (rx.and (tx.eventually (g.eq.and ((second g).and
    ((dxNe g hc).and ((realDx g H).and h.1.eventually_analyticAt)))))))
  filter_upwards [all,(g.real H).1] with s a b hs pos u hu
  have q : u ^ 2 = (ζ s).re := by
    rcases hu with e | e <;> simp [e,Real.sq_sqrt pos.le]
  have e : (u : ℂ)^2 = ζ s := by
    rw [← Complex.ofReal_pow,q,Complex.conj_eq_iff_re.mp (b hs).2]
  obtain ⟨et,ex,ep,ds,ne,dr,ap⟩ := a u e
  let x := X (u,s)
  have xr : conj x = x := ex (Complex.conj_ofReal u) hs
  have t' : t (x,s) = (u : ℂ) := et
  have p' : φ (x,s) = A s + cubicPhase (ζ s) (t (x,s)) := ep
  refine ⟨xr,?_,?_⟩
  · change φ (x,s) = _
    rw [p',t',← e]
    unfold cubicPhase Specs.JointExpansions.AN15.cubicPhase
    ring
  · let d := dx t (x,s)
    have de : (d.re : ℂ) = d := Complex.conj_eq_iff_re.mp (dr xr hs)
    have dn : d.re ≠ 0 := fun e => ne (show d = 0 by rw [← de,e,Complex.ofReal_zero])
    have D : HasDerivAt (deriv (fun y => φ (y,s))) (2 * t (x,s) * d ^ 2) x :=
      ds (by change t (x,s) ^ 2 = ζ s; rw [t',e])
    have aa : AnalyticAt ℂ (fun y => φ (y,s)) x := ap.curry_left
    rw [realSecond aa xr D,t',← de]
    have v : (2 * (u : ℂ) * (d.re : ℂ) ^ 2).re = 2 * u * d.re ^ 2 := by
      norm_cast
    rw [v,show u * (2*u*d.re^2) = 2 * u^2 * d.re^2 by ring,q]
    exact mul_pos (mul_pos (by norm_num) pos) (sq_pos_of_ne_zero dn)

/-- Analytic cubic reduction, with the same chart for all symmetry conclusions. -/
theorem analyticFold : Specs.JointExpansions.AN15.analyticFoldType := by
  intro φ c h
  have hc : c ≠ 0 := by
    have hn := div_ne_zero h.2.2.2.1 (by norm_num : (2 : ℂ) ≠ 0)
    rw [← h.2.2.2.2] at hn
    exact fun e => hn (by simp [e])
  obtain ⟨A,ζ,t,g⟩ := makeGerm h
  obtain ⟨X,a,x0,l,r⟩ := invert g hc
  have tx : Tendsto (fun p : P => (X p,p.2)) (𝓝 O) (𝓝 O) := by
    simpa only [x0] using a.continuousAt.tendsto.prodMk_nhds (continuous_snd.tendsto O)
  refine ⟨A,ζ,t,X,chart h g a x0 l r,mixed g hc,?_,?_,?_,?_,g.odd⟩
  · intro hn
    have d : deriv ζ 0 ≠ 0 := by rw [(mixed g hc).deriv]; exact div_ne_zero (neg_ne_zero.mpr hn) hc
    refine ⟨g.q.hasStrictDerivAt.localInverse _ _ _ d,?_,
      g.q.hasStrictDerivAt.eventually_left_inverse d,?_⟩
    · simpa only [g.q0] using g.q.analyticAt_localInverse d
    · simpa only [g.q0] using g.q.hasStrictDerivAt.eventually_right_inverse d
  · filter_upwards [first g,dxNe g hc] with p e n
    rw [e,mul_eq_zero,or_iff_left n,sub_eq_zero]
  · filter_upwards [roots g (r.and (tx.eventually (first g)))] with s k u e
    obtain ⟨et,ed⟩ := k u e
    refine ⟨et,?_⟩
    change deriv (fun x => φ (x,s)) (X (u,s)) =
      (t (X (u,s),s)^2 - ζ s) * dx t (X (u,s),s) at ed
    rw [ed,show t (X (u,s),s) = u from et,e,sub_self,zero_mul]
  · intro H
    have rx := realX g H tx l r
    refine ⟨(g.real H).1,?_,signs h g hc H tx r rx⟩
    filter_upwards [(g.real H).2,rx] with p e f u s
    exact ⟨e u s,f u s⟩

end JointExpansions.AN15
