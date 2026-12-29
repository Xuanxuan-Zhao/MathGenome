import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.BoundarySuffices
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.Collar
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C04_LEVI
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.PSHClosure
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Calculus.ContDiff.RCLike

noncomputable section
open Set Filter Topology Complex
open scoped Classical
namespace FourVolumes.AN05.Boundary
open Collar
open private Hess traceH leviTrace Q Qsmooth perturbedCriterion secondRay from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C04_LEVI
variable {n : ℕ} {D : Set (Cn n)} {N P : Cn n → Cn n} {δ : Cn n → ℝ} {r s : ℝ}

private lemma small (hs : s < r) : closure (Tube D s) ⊆ Tube D r := by
  intro x hx
  have h : ∀ᶠ y in 𝓝 x, dist (iso n x) (iso n y) < r - s :=
    (continuousAt_const.dist (iso n).continuousAt).eventually
      (gt_mem_nhds (by simpa using sub_pos.mpr hs))
  obtain ⟨y,hy,p,hp,hyp⟩ := mem_closure_iff_nhds.mp hx _ h
  refine ⟨p,hp,?_⟩
  rw [Collar.dist_eq] at hyp ⊢
  change dist (iso n x) (iso n y) < r - s at hy
  exact (dist_triangle _ (iso n y) _).trans_lt (by linarith)

private lemma atFront (hr : 0 < r) {p : Cn n} (hp : p ∈ frontier D) : p ∈ Tube D r :=
  ⟨p,hp,by simpa [Collar.dist_eq] using hr⟩

private lemma pi_le (v : Cn n) : ‖v‖ ≤ euclideanLength v := by
  rw [length_eq]
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => PiLp.norm_apply_le (iso n v) j

private lemma lenI (v : Cn n) : euclideanLength (I • v) = euclideanLength v := by
  simp [euclideanLength]

private def coef (u v : Cn n) := ∑ j, star (u j) * v j

private lemma asInner (u v : Cn n) : coef u v = inner ℂ (iso n u) (iso n v) := by
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro j _
  change _ = inner ℂ (u j) (v j)
  rw [mul_comm]; rfl

private lemma proj (u v : Cn n) (hu : euclideanLength u = 1) :
    let w := coef u v • u
    coef u (v - w) = 0 ∧ euclideanLength w = ‖coef u v‖ ∧
      euclideanLength (v - w) ≤ euclideanLength v := by
  have e : iso n (coef u v • u) = coef u v • iso n u := rfl
  rw [length_eq] at hu
  dsimp only
  have a : coef u (v - coef u v • u) = 0 := by
    rw [asInner, map_sub, e, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K,
      hu, RCLike.ofReal_one, one_pow, mul_one, asInner, sub_self]
  refine ⟨a,by rw [length_eq,e,norm_smul,hu,mul_one],?_⟩
  rw [length_eq,length_eq]
  rw [asInner] at a
  have o : inner ℂ (iso n (coef u v • u)) (iso n (v - coef u v • u)) = 0 := by
    rw [e,inner_smul_left,a,mul_zero]
  have l := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ o
  rw [← map_add,add_sub_cancel] at l
  nlinarith [norm_nonneg (iso n v),sq_nonneg ‖iso n (coef u v • u)‖]

private lemma gradient (h : NormalCoordinates D r N P δ) {x : Cn n} (hx : x ∈ Tube D r)
    (v : Cn n) : fderiv ℝ δ x v = (coef (N (P x)) v).re := by
  rw [(h.2.2 x hx).2.2.2.2.2.2.2.2, coef, re_sum]

private lemma dz_eq (h : NormalCoordinates D r N P δ) {x : Cn n} (hx : x ∈ Tube D r)
    (v : Cn n) : dz δ x v = coef (N (P x)) v / 2 := by
  have d := (h.2.2 x hx).2.1.differentiableAt (by decide)
  have dc := ofRealCLM.differentiableAt.comp x d
  unfold dz coef
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  change partialZ j (ofRealCLM ∘ δ) x * _ = _
  simp only [partialZ,partialX,partialY,dc.lineDeriv_eq_fderiv,
    fderiv_comp x ofRealCLM.differentiableAt d, ContinuousLinearMap.fderiv,
    ContinuousLinearMap.comp_apply, ofRealCLM_apply, gradient h hx, coef]
  simp [Pi.single_apply]
  apply Complex.ext <;> simp <;> ring

private lemma uniformH (hb : Bornology.IsBounded D) (h : NormalCoordinates D r N P δ)
    (hs : s < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ D ∩ Tube D s,
      ‖Hess δ x‖ ≤ C ∧ ‖Hess δ x - Hess δ (P x)‖ ≤ C * (-δ x) := by
  let K := closure D ∩ closure (Tube D s)
  have hc : IsCompact K := hb.isCompact_closure.inter_right isClosed_closure
  have hd (x) (hx : x ∈ K) : ContDiffAt ℝ 1 (Hess δ) x :=
    ((h.2.2 x (small hs hx.2)).2.1.fderiv_right (m := 2) (by norm_num)).fderiv_right (by norm_num)
  have hl : LocallyLipschitzOn K (Hess δ) := by
    intro x hx
    obtain ⟨k,U,hU,hk⟩ := (hd x hx).exists_lipschitzOnWith
    exact ⟨k,U,mem_nhdsWithin_of_mem_nhds hU,hk⟩
  obtain ⟨k,hk⟩ := hl.exists_lipschitzOnWith_of_compact hc
  obtain ⟨b,hb'⟩ := hc.exists_bound_of_continuousOn (f := Hess δ)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
  refine ⟨max b (k + 1 : ℝ), lt_max_of_lt_right (by positivity), fun x hx => ?_⟩
  have xK : x ∈ K := ⟨subset_closure hx.1,subset_closure hx.2⟩
  have H := h.2.2 x (small hs xK.2)
  have hp := H.2.2.1
  have neg := H.2.2.2.2.2.1.mp hx.1
  obtain ⟨q,hq,hqs⟩ := hx.2
  have sp : 0 < s := by rw [Collar.dist_eq] at hqs; exact lt_of_le_of_lt dist_nonneg hqs
  have pK : P x ∈ K := ⟨frontier_subset_closure hp,subset_closure (atFront sp hp)⟩
  refine ⟨(hb' x xK).trans (le_max_left ..),?_⟩
  have e := H.2.2.2.2.2.2.1
  rw [abs_of_neg neg] at e
  have hh := hk.dist_le_mul x xK (P x) pK
  simp only [dist_eq_norm] at hh
  apply hh.trans
  apply mul_le_mul _ _ (norm_nonneg _) (le_trans (by positivity) (le_max_right ..))
  · exact le_trans (by linarith) (le_max_right ..)
  · rw [← e]
    exact pi_le _

private lemma lower (B : Cn n →L[ℝ] Cn n →L[ℝ] ℝ) (u v : Cn n) {C : ℝ} (hc : ‖B‖ ≤ C) :
    -(C * euclideanLength u * euclideanLength v) ≤ B u v := by
  apply neg_le_of_abs_le
  rw [← Real.norm_eq_abs]
  apply ((B u).le_opNorm v).trans
  exact mul_le_mul ((B.le_opNorm u).trans
    (mul_le_mul hc (pi_le u) (norm_nonneg _) ((norm_nonneg B).trans hc)))
    (pi_le v) (norm_nonneg _) (by
      have hC := (norm_nonneg B).trans hc
      have := (norm_nonneg _).trans (pi_le u)
      positivity)

private lemma splitBound (B H : Cn n →L[ℝ] Cn n →L[ℝ] ℝ) (y w : Cn n) {C t : ℝ}
    (hb : ‖B‖ ≤ C) (hd : ‖B-H‖ ≤ C*t) :
    H y y - C * (t * euclideanLength y ^ 2 + 2 * euclideanLength y * euclideanLength w +
      euclideanLength w ^ 2) ≤ B (y+w) (y+w) := by
  have a := lower (B-H) y y hd
  simp only [sub_apply] at a
  simp only [map_add, add_apply]
  linarith only [a,lower B y w hb, lower B w y hb, lower B w w hb]

private lemma logH {x : Cn n} (hd : ContDiffAt ℝ 2 δ x) (hn : δ x ≠ 0) (v : Cn n) :
    Hess (fun z => -Real.log (-δ z)) x v v =
      Hess δ x v v / (-δ x) + (fderiv ℝ δ x v)^2 / (-δ x)^2 := by
  simp only [Real.log_neg_eq_log]
  rw [secondRay (hd.log hn).neg,secondRay hd]
  let f := fun t : ℝ => δ (x + t • v)
  have h0 : f 0 = δ x := by simp [f]
  have fn : f 0 ≠ 0 := h0 ▸ hn
  have hf : ContDiffAt ℝ 2 f 0 := by
    apply ContDiffAt.comp 0 (f := fun t : ℝ => x + t • v) (g := δ) _ (by fun_prop)
    simpa using hd
  have he : deriv (fun t => -Real.log (f t)) =ᶠ[𝓝 0] fun t => -(deriv f t / f t) := by
    filter_upwards [hf.eventually (by simp),hf.continuousAt.eventually_ne fn] with t ht ht'
    exact (((ht.differentiableAt (by decide)).hasDerivAt.log ht').neg).deriv
  have df : deriv f 0 = fderiv ℝ δ x v := by
    have hp : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
    have h : DifferentiableAt ℝ δ (x + (0:ℝ) • v) := by simpa using hd.differentiableAt (by decide)
    simpa [f,Function.comp_def] using (h.hasFDerivAt.comp_hasDerivAt 0 hp).deriv
  have d := (hf.derivWithin (m := 1) (by norm_num)).differentiableAt (by decide)
  change deriv (deriv (fun t => -Real.log (f t))) 0 = deriv (deriv f) 0 / _ + _
  rw [he.deriv_eq]
  change deriv (-(deriv f / f)) 0 = _
  rw [(d.hasDerivAt.div (hf.differentiableAt (by decide)).hasDerivAt fn).neg.deriv,
    df,h0]
  field_simp
  ring

private lemma trace_re {x : Cn n} (hd : ContDiffAt ℝ 2 δ x) (v : Cn n) :
    (leviForm δ x v).re = traceH δ x v / 4 := by
  rw [leviTrace hd]
  simp [div_eq_mul_inv]

private lemma traceLog (h : NormalCoordinates D r N P δ) {x : Cn n}
    (hx : x ∈ Tube D r) (hn : δ x ≠ 0) (v : Cn n) :
    traceH (fun z => -Real.log (-δ z)) x v =
    4 * (leviForm δ x v).re / (-δ x) + ‖coef (N (P x)) v‖ ^ 2 / (-δ x)^2 := by
  have hd := (h.2.2 x hx).2.1.of_le (m := 2) (by norm_num)
  have hi : coef (N (P x)) (I • v) = I * coef (N (P x)) v := by
    rw [asInner,asInner]
    exact inner_smul_right _ _ _
  rw [trace_re hd]
  unfold traceH
  rw [logH hd hn, logH hd hn,gradient h hx,gradient h hx,hi,I_mul_re,
    ← normSq_eq_norm_sq,normSq_apply]
  ring

private lemma absorb {C t Y W V L : ℝ} (hc : 0 < C) (ht : 0 < t)
    (hy : 0 ≤ Y) (hw : 0 ≤ W) (hyv : Y ≤ V) (hwv : W ≤ V)
    (hl : -C * (t * Y^2 + Y*W + W^2) ≤ L) :
    0 ≤ 4 * L / t + W^2 / t^2 - (-(C + 4*C^2)) * (4 * V^2) := by
  have h : -C * (t * V^2 + 2*V*W) ≤ L := by
    apply le_trans _ hl
    apply mul_le_mul_of_nonpos_left _ (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy hyv 2) ht.le]
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right h ht.le,sq_nonneg (W - 4*C*V*t)]

private lemma estimate {C : ℝ} (hc : 0 < C)
    (h : NormalCoordinates D r N P δ) (hr : 0 < r)
    (sign : ∀ p ∈ frontier D, ∀ v, dz δ p v = 0 → 0 ≤ (leviForm δ p v).re)
    {x : Cn n} (hx : x ∈ Tube D r) (hn : δ x < 0)
    (hb : ‖Hess δ x‖ ≤ C ∧ ‖Hess δ x - Hess δ (P x)‖ ≤ C * (-δ x)) (v : Cn n) :
    let w := coef (N (P x)) v • N (P x)
    let y := v - w
    dz δ (P x) y = 0 ∧ ‖dz δ x v‖ = euclideanLength w / 2 ∧
      -C * ((-δ x) * euclideanLength y ^ 2 + euclideanLength y * euclideanLength w +
        euclideanLength w ^ 2) ≤ (leviForm δ x v).re := by
  intro w y
  have hp := (h.2.2 x hx).2.2.1
  have hu := (h.2.1 _ hp).2.1
  have fix : P (P x) = P x := by
    simpa using ((h.2.1 _ hp).2.2 0 (by simpa)).2.1
  have pp := proj _ v hu
  have hy : dz δ (P x) y = 0 := by
    rw [dz_eq h (atFront hr hp),fix,pp.1,zero_div]
  refine ⟨hy,by rw [dz_eq h hx, norm_div, pp.2.1]; simp,?_⟩
  have a := splitBound _ _ y w hb.1 hb.2
  have b := splitBound _ _ (I • y) (I • w) hb.1 hb.2
  have e : y + w = v := sub_add_cancel ..
  rw [e] at a
  rw [← smul_add,e,lenI,lenI] at b
  have l := sign _ hp y hy
  rw [trace_re ((h.2.2 _ (atFront hr hp)).2.1.of_le (by norm_num))] at l
  rw [trace_re ((h.2.2 _ hx).2.1.of_le (by norm_num))]
  unfold traceH at *
  linarith only [l,a,b,mul_nonneg hc.le (sq_nonneg (euclideanLength w)),
    mul_nonneg (mul_nonneg hc.le (neg_nonneg.mpr hn.le)) (sq_nonneg (euclideanLength y))]

private lemma glue (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (h : NormalCoordinates D r N P δ) (hs : 0 < s) (hsr : s < r)
    {A : ℝ} (ha : 0 < A) :
    let G := D ∩ Tube D s
    let u := fun x => -Real.log (-δ x) + A * euclideanLength x ^ 2
    IsPlurisubharmonicOn G (fun x => (u x : EReal)) →
    ∃ b : ℝ, IsContinuousPSHExhaustion D (fun x => if x ∈ G then max b (u x) else b) := by
  intro G u hu
  have go : IsOpen G := hu.1
  have sub : closure G ⊆ Tube D r := (closure_mono inter_subset_right).trans (small hsr)
  have cu (x) (hx : x ∈ D) (hy : x ∈ closure G) : ContinuousAt u x := by
    have H := h.2.2 x (sub hy)
    exact (H.2.1.continuousAt.neg.log (neg_ne_zero.mpr (H.2.2.2.2.2.1.mp hx).ne)).neg.add
      (continuousAt_const.mul (Qsmooth.continuous.continuousAt))
  have ck : IsCompact ((closure D ∩ frontier G) ∩ (Tube D s)ᶜ) :=
    (hb.isCompact_closure.inter_right isClosed_frontier).inter_right (tube_open D s).isClosed_compl
  have inside {x : Cn n} (hx : x ∈ closure D) (hn : x ∉ Tube D s) : x ∈ D := by
    by_contra he
    exact hn (atFront hs ⟨hx,fun hi => he (interior_subset hi)⟩)
  obtain ⟨m,hm⟩ := ck.exists_bound_of_continuousOn (f := u)
    (fun x hx => (cu x (inside hx.1.1 hx.2) hx.1.2.1).continuousWithinAt)
  let b := m + 1
  have band (x) (hx : x ∈ D) (hy : x ∈ frontier G) : ∀ᶠ y in 𝓝 x, u y < b := by
    have nx : x ∉ Tube D s := fun ht => hy.2 (go.interior_eq.symm ▸ (show x ∈ G from ⟨hx,ht⟩))
    have lt : u x < b := lt_of_le_of_lt ((le_abs_self _).trans
      (hm x ⟨⟨subset_closure hx,hy⟩,nx⟩)) (lt_add_one _)
    exact (cu x hx hy.1).eventually (gt_mem_nhds lt)
  let w := fun x => if x ∈ G then max b (u x) else b
  refine ⟨b,?_,?_,?_⟩
  · intro x hx
    apply ContinuousAt.continuousWithinAt
    by_cases hG : x ∈ G
    · have cm : ContinuousAt (fun y => max b (u y)) x :=
        continuousAt_const.max (cu x hx (subset_closure hG))
      apply ContinuousAt.congr cm
      filter_upwards [go.mem_nhds hG] with y hy
      simp [hy]
    have e : ∀ᶠ y in 𝓝 x, y ∈ G → u y < b := by
      by_cases hy : x ∈ closure G
      · exact (band x hx ⟨hy,fun i => hG (interior_subset i)⟩).mono fun _ l _ => l
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hy] with y hn
      exact fun hg => (hn (subset_closure hg)).elim
    apply (continuousAt_const (y := b)).congr
    filter_upwards [e] with y hy
    by_cases yg : y ∈ G
    · simp [yg,max_eq_left (hy yg).le]
    · simp [yg]
  · have cb : IsPlurisubharmonicOn D (fun _ => (b : EReal)) := by
      apply (smoothLevi (u := fun _ => b) ho contDiffOn_const).2
      intro x _ v
      rw [leviTrace contDiffAt_const]
      simp [traceH,Hess]
    have e : (fun x => (w x : EReal)) =
        fun x => @ite EReal (x ∈ G) (Classical.propDecidable _) (max (b : EReal) (u x)) b := by
      funext x
      by_cases hx : x ∈ G
      · simp only [w,ite_eq_left hx]
        exact (show Monotone (fun a : ℝ => (a : EReal)) from
          fun _ _ hle => EReal.coe_le_coe hle).map_max
      simp [w,hx]
    rw [show (fun x => ((if x ∈ G then max b (u x) else b : ℝ) : EReal)) = _ from e]
    apply pshGlue cb hu inter_subset_left
    intro x hx
    apply limsup_le_of_le (by isBoundedDefault)
    filter_upwards [(band x hx.1 hx.2).filter_mono nhdsWithin_le_nhds] with y hy
    exact EReal.coe_le_coe hy.le
  · intro c
    let S := {x ∈ D | w x < c}
    refine ⟨closure S, hb.isCompact_closure.of_isClosed_subset isClosed_closure
      (closure_mono (show S ⊆ D from fun _ hx => hx.1)), ?_, subset_closure⟩
    intro p hp
    by_contra hn
    have pf : p ∈ frontier D := ⟨closure_mono (show S ⊆ D from fun _ hx => hx.1) hp,
      fun hi => hn (interior_subset hi)⟩
    have hr := hs.trans hsr
    have pe : δ p = 0 := by simpa using ((h.2.1 p pf).2.2 0 (by simpa)).2.2
    have lt : -δ p < Real.exp (-c) := by rw [pe,neg_zero]; exact Real.exp_pos _
    have ev := ((h.2.2 p (atFront hr pf)).2.1.continuousAt.neg).eventually (gt_mem_nhds lt)
    obtain ⟨x,⟨xt,xl⟩,xd,xc⟩ := mem_closure_iff_nhds.mp hp _
      (inter_mem ((tube_open D s).mem_nhds (atFront hs pf)) ev)
    have xg : x ∈ G := ⟨xd,xt⟩
    have neg := (h.2.2 x (sub (subset_closure xg))).2.2.2.2.2.1.mp xd
    have lg := Real.log_lt_log (neg_pos.mpr neg) (show -δ x < Real.exp (-c) from xl)
    rw [Real.log_exp] at lg
    simp only [w,ite_eq_left xg,max_lt_iff,u] at xc
    linarith [mul_nonneg ha.le (sq_nonneg (euclideanLength x))]

theorem sufficient : sufficiency := by
  intro n D ρ ho hb hd sign
  obtain ⟨r,N,P,δ,a,hr,h,ha,ht⟩ := exists_collar D ρ ho hb hd
  have sg (p) (hp : p ∈ frontier D) (v) (hv : dz δ p v = 0) :
      0 ≤ (leviForm δ p v).re := by
    have pos := (ha p (atFront hr hp)).2.1
    have l := sign p hp v ((ht p hp v).1.mpr hv)
    rw [(ht p hp v).2 hv,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero] at l
    exact nonneg_of_mul_nonneg_right l pos
  obtain ⟨s,hs,hsr⟩ := exists_between hr
  obtain ⟨C,hc,hbnd⟩ := uniformH hb h hsr
  let A := C + 4*C^2
  have hA : 0 < A := by unfold A; positivity
  let G := D ∩ Tube D s
  have go : IsOpen G := ho.1.inter (tube_open D s)
  have sub (x) (hx : x ∈ G) : x ∈ Tube D r := small hsr (subset_closure hx.2)
  have neg (x) (hx : x ∈ G) : δ x < 0 := (h.2.2 x (sub x hx)).2.2.2.2.2.1.mp hx.1
  have est (x) (hx : x ∈ G) := estimate hc h hr sg (sub x hx) (neg x hx) (hbnd x hx)
  let f := fun z => -Real.log (-δ z)
  have cf : ContDiffOn ℝ 2 f G := by
    intro x hx
    exact (((h.2.2 x (sub x hx)).2.1.neg.log (neg_ne_zero.mpr (neg x hx).ne)).neg.of_le
      (by norm_num)).contDiffWithinAt
  have ps : IsPlurisubharmonicOn G (fun x => ((f x + A * euclideanLength x ^ 2 : ℝ) : EReal)) := by
    have t := (perturbedCriterion go cf (-A)).2
    simp only [← EReal.coe_sub,neg_mul,sub_neg_eq_add] at t
    apply t
    intro x hx v _
    have H := h.2.2 x (sub x hx)
    have hu := (h.2.1 _ H.2.2.1).2.1
    have pp := proj _ v hu
    have hw : ‖coef (N (P x)) v‖ ≤ euclideanLength v := by
      rw [asInner,length_eq]
      rw [length_eq] at hu
      exact (norm_inner_le_norm ..).trans (by rw [hu,one_mul])
    have l := (est x hx v).2.2
    rw [pp.2.1] at l
    unfold f
    rw [traceLog h (sub x hx) (neg x hx).ne]
    simpa only [Q,A,neg_mul,sub_neg_eq_add] using
      absorb hc (neg_pos.mpr (neg x hx)) (Real.sqrt_nonneg _) (norm_nonneg _) pp.2.2 hw l
  obtain ⟨b,gl⟩ := glue ho.1 hb h hs hsr hA ps
  exact ⟨r,s,C,A,b,N,P,δ,hs,hsr,hc,hA,h,est,ps,gl⟩

end FourVolumes.AN05.Boundary
