import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.GaussianLocalTransfer
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.GaussianCrossing
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.GaussianMinimumChart
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

noncomputable section
open Set Metric MeasureTheory Real Topology Filter
open scoped ContDiff
namespace AN15.Gaussian
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {p : ℝ × E → ℝ} {m : E → ℝ} {K : Set E} (c : MinimumChart p m K)

private def dx (g : ℝ × E → ℝ) (z : ℝ × E) := deriv (fun t => g (t,z.2)) z.1

private lemma smoothDx {g : ℝ × E → ℝ} {z} (h : ContDiffAt ℝ ∞ g z) :
    ContDiffAt ℝ ∞ (dx g) z := by
  have H : ContDiffAt ℝ ∞ (Function.uncurry (fun (u : ℝ × E) (t : ℝ) => g (t,u.2)))
      (z,z.1) :=
    h.comp (f := fun u : (ℝ × E) × ℝ => (u.2,u.1.2)) _
      (contDiffAt_snd.prodMk (contDiffAt_snd.comp _ contDiffAt_fst))
  exact (H.fderiv (m := ∞) contDiffAt_fst (by simp)).clm_apply contDiffAt_const

private lemma slice {g : ℝ × E → ℝ} {z} (h : ContDiffAt ℝ ∞ g z) :
    ContDiffAt ℝ ∞ (fun t => g (t,z.2)) z.1 :=
  h.comp (f := fun t => (t,z.2)) _ (contDiffAt_id.prodMk contDiffAt_const)

private def term (g i : ℝ × E → ℝ) (a : E → ℝ → V) (s : E) (t : ℝ) :=
  g (t,s) • a s (i (t,s))

private lemma smoothTerm {g i : ℝ × E → ℝ} {a : E → ℝ → V} {z} {n : ℕ}
    (hg : ContDiffAt ℝ ∞ g z) (hi : ContDiffAt ℝ ∞ i z)
    (ha : ContDiffAt ℝ n (a z.2) (i z)) :
    ContDiffAt ℝ n (term g i a z.2) z.1 :=
  ((slice hg).of_le (by simp : (n : ℕ∞ω) ≤ ∞)).smul
    (ha.comp (f := fun t => i (t,z.2)) z.1 ((slice hi).of_le (by simp)))

private lemma termBound {D : Set (ℝ × E)} (hd : IsCompact D)
    {i : ℝ × E → ℝ} (hi : ∀ z ∈ D, ContDiffAt ℝ ∞ i z)
    (n : ℕ) (g : ℝ × E → ℝ) (hg : ∀ z ∈ D, ContDiffAt ℝ ∞ g z)
    (a : E → ℝ → V) (ha : ∀ z ∈ D, ContDiffAt ℝ n (a z.2) (i z))
    (B : ℝ) (hb : ∀ z ∈ D, ∀ k ≤ n, ‖iteratedDeriv k (a z.2) (i z)‖ ≤ B) :
    ∃ C : ℝ, ∀ z ∈ D, ‖iteratedDeriv n (term g i a z.2) z.1‖ ≤ C := by
  induction n generalizing g a with
  | zero =>
    obtain ⟨M,hM⟩ := hd.exists_bound_of_continuousOn
      (f := g) (fun z hz => (hg z hz).continuousAt.continuousWithinAt)
    refine ⟨M * B, fun z hz => ?_⟩
    simp only [iteratedDeriv_zero, term, Prod.mk.eta, norm_smul]
    exact mul_le_mul (hM z hz) (by simpa using hb z hz 0 le_rfl)
      (norm_nonneg _) ((norm_nonneg _).trans (hM z hz))
  | succ n ih =>
    let j := fun z => g z * dx i z
    have hj : ∀ z ∈ D, ContDiffAt ℝ ∞ j z :=
      fun z hz => (hg z hz).mul (smoothDx (hi z hz))
    have ha₀ : ∀ z ∈ D, ContDiffAt ℝ n (a z.2) (i z) :=
      fun z hz => (ha z hz).of_le (by exact_mod_cast Nat.le_succ n)
    have ha₁ : ∀ z ∈ D, ContDiffAt ℝ n (deriv (a z.2)) (i z) := by
      intro z hz
      exact ((ha z hz).fderiv_right (m := n) (by simp)).clm_apply contDiffAt_const
    obtain ⟨M,hM⟩ := ih (dx g) (fun z hz => smoothDx (hg z hz)) a ha₀
      (fun z hz k hk => hb z hz k (by omega))
    obtain ⟨P,hP⟩ := ih j hj (fun s => deriv (a s)) ha₁ (by
      intro z hz k hk
      rw [← iteratedDeriv_succ']
      exact hb z hz _ (by omega))
    refine ⟨M + P, fun z hz => ?_⟩
    have he : deriv (term g i a z.2) =ᶠ[𝓝 z.1]
        term (dx g) i a z.2 + term j i (fun s => deriv (a s)) z.2 := by
      have G := (slice (hg z hz)).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
      have I := (slice (hi z hz)).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
      have A := (ha z hz).of_le (by simp : (1 : ℕ∞ω) ≤ ↑(n+1 : ℕ))
      filter_upwards [G.eventually (by simp), I.eventually (by simp),
        I.continuousAt.eventually (A.eventually (by simp))] with t gt it at'
      have H := (gt.differentiableAt one_ne_zero).hasDerivAt.smul
        ((at'.differentiableAt one_ne_zero).hasDerivAt.scomp t
          (it.differentiableAt one_ne_zero).hasDerivAt)
      rw [Pi.add_apply, add_comm]
      simpa only [term, j, dx, Pi.add_apply, mul_smul, Function.comp_def] using! H.deriv
    rw [iteratedDeriv_succ', he.iteratedDeriv_eq, iteratedDeriv_add
      (smoothTerm (smoothDx (hg z hz)) (hi z hz) (ha₀ z hz))
      (smoothTerm (hj z hz) (hi z hz) (a := fun s => deriv (a s)) (ha₁ z hz))]
    exact (norm_add_le _ _).trans (add_le_add (hM z hz) (hP z hz))

private lemma openImage {s : E} (hs : s ∈ c.U) :
    IsOpen ((fun x => c.t (x,s)) '' ball (m s) c.r) := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro _ ⟨x,hx,rfl⟩
  have h := slice ((c.analytic_t s hs x hx).contDiffAt (n := ∞))
  have H := (h.hasStrictDerivAt (by simp)).map_nhds_eq (c.jac s hs x hx).ne'
  rw [← H]
  exact image_mem_map (isOpen_ball.mem_nhds hx)

private lemma localized_eq (w : ContDiffBump (0 : ℝ)) (hw : w.rOut < c.r)
    (a : E → ℝ → V) {s : E} (hs : s ∈ c.U) {b : ℝ} (hb : b ∈ ball (m s) c.r) (L : ℝ) :
    localized p m w a s L b = exp (-L * p (m s,s)) • tail L (c.t (b,s)) (inverseAmp c w a s) := by
  let T := fun x => c.t (x,s)
  let J := fun t => c.inv (t,s)
  let A := T '' ball (m s) c.r
  let D := Ioi (T b) ∩ A
  have hd : MeasurableSet D := measurableSet_Ioi.inter (openImage c hs).measurableSet
  have hsub : J '' D ⊆ Ioi b := by
    rintro _ ⟨t,⟨ht, x,hx,rfl⟩,rfl⟩
    change b < c.inv (c.t (x,s),s)
    rw [c.left s hs x hx]
    exact (c.increasing s hs).lt_iff_lt hb hx |>.mp ht
  have he : ∀ x ∈ Ioi b \ (J '' D),
      (exp (-L * p (x,s)) * localCut m w s x) • a s x = 0 := by
    intro x hx
    have hn : x ∉ ball (m s) c.r := fun h => hx.2
      ⟨T x, ⟨c.increasing s hs hb h hx.1, x,h,rfl⟩, c.left s hs x h⟩
    have hdist : w.rOut ≤ dist (x - m s) 0 := by
      rw [dist_zero_right, ← dist_eq_norm]
      exact hw.le.trans (not_lt.mp hn)
    simp [localCut, w.zero_of_le_dist hdist]
  have hi : LeftInvOn T J D := by
    rintro t ⟨_,x,hx,rfl⟩
    unfold T J
    rw [c.left s hs x hx]
  have hj : ∀ t ∈ D, HasDerivWithinAt J (deriv J t) D t := by
    rintro t ⟨_,x,hx,rfl⟩
    exact ((slice (c.analytic_inv s hs x hx).contDiffAt).differentiableAt
      (by simp)).hasDerivAt.hasDerivWithinAt
  have hz : ∀ t ∈ Ioi (T b) \ D, weight L t • inverseAmp c w a s t = 0 := by
    intro t ht
    have h : t ∉ A := fun h => ht.2 ⟨ht.1,h⟩
    rw [inverseAmp, indicator_of_notMem h, smul_zero]
  unfold localized tail
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hsub he,
    integral_image_eq_integral_abs_deriv_smul hd hj hi.injOn,
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi inter_subset_left hz,
    ← integral_smul]
  apply setIntegral_congr_fun hd
  rintro t ht
  dsimp only
  rw [inverseAmp, indicator_of_mem ht.2]
  obtain ⟨_, x,hx,rfl⟩ := ht
  have hpos : 0 < deriv J (T x) := c.inv_jac s hs x hx
  have hphase : exp (-L * p (x,s)) = exp (-L * p (m s,s)) * weight L (T x) := by
    rw [weight, ← exp_add]
    congr 1
    unfold T
    rw [c.coord, mul_pow, Real.sq_sqrt (c.positive s hs x hx).le]
    linear_combination -L * c.factor s hs x hx
  rw [abs_of_pos hpos]
  dsimp only [J,T]
  rw [c.left s hs x hx, hphase]
  simp only [smul_smul]
  congr 1
  ring

private lemma uniformJets (hK : IsCompact K) (hm : ∀ s ∈ K, AnalyticAt ℝ m s)
    (w : ContDiffBump (0 : ℝ)) (hw : w.rOut < c.r) (n : ℕ) (a : E → ℝ → V)
    (ha : ∀ s ∈ K, ∀ x ∈ ball (m s) c.r, ContDiffAt ℝ n (a s) x)
    (B : ℝ) (hb : ∀ s ∈ K, ∀ x ∈ ball (m s) c.r, ∀ k ≤ n, ‖iteratedDeriv k (a s) x‖ ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ K, ContDiff ℝ n (inverseAmp c w a s) ∧
      ∀ k ≤ n, ∀ t, ‖iteratedDeriv k (inverseAmp c w a s) t‖ ≤ C := by
  let S := closedBall (0 : ℝ) w.rOut ×ˢ K
  let X := fun z : ℝ × E => z.1 + m z.2
  let T := fun z : ℝ × E => (c.t (X z,z.2),z.2)
  let D := T '' S
  have hx : ∀ z ∈ S, X z ∈ ball (m z.2) c.r := by
    intro z hz
    simp only [X, mem_ball, dist_eq_norm, add_sub_cancel_right]
    exact lt_of_le_of_lt (by simpa using mem_closedBall.mp hz.1) hw
  have hd : IsCompact D := by
    apply ((isCompact_closedBall _ _).prod hK).image_of_continuousOn
    intro z hz
    have H : ContinuousAt X z :=
      continuousAt_fst.add ((hm z.2 hz.2).continuousAt.comp continuousAt_snd)
    exact (((c.analytic_t _ (c.covers hz.2) _ (hx z hz)).continuousAt.comp (f := fun u => (X u,u.2))
      (H.prodMk continuousAt_snd)).prodMk continuousAt_snd).continuousWithinAt
  have data : ∀ z ∈ D, z.2 ∈ K ∧ c.inv z ∈ ball (m z.2) c.r ∧
      ContDiffAt ℝ ∞ c.inv z ∧ z.1 ∈ (fun x => c.t (x,z.2)) '' ball (m z.2) c.r := by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨hz.2, by dsimp [T]; rw [c.left _ (c.covers hz.2) _ (hx z hz)]; exact hx z hz,
      (c.analytic_inv _ (c.covers hz.2) _ (hx z hz)).contDiffAt, X z,hx z hz,rfl⟩
  have hi := fun z hz => (data z hz).2.2.1
  let g := fun z : ℝ × E => w (c.inv z - m z.2) * dx c.inv z
  have hg : ∀ z ∈ D, ContDiffAt ℝ ∞ g z := by
    intro z hz
    exact (w.contDiffAt.comp _ ((hi z hz).sub
      ((hm _ (data z hz).1).contDiffAt.comp _ contDiffAt_snd))).mul (smoothDx (hi z hz))
  have aa : ∀ z ∈ D, ContDiffAt ℝ n (a z.2) (c.inv z) :=
    fun z hz => ha _ (data z hz).1 _ (data z hz).2.1
  have bd : ∀ k : ℕ, ∃ C : ℝ, k ≤ n → ∀ z ∈ D,
      ‖iteratedDeriv k (term g c.inv a z.2) z.1‖ ≤ C := by
    intro k
    by_cases h : k ≤ n
    · obtain ⟨C,hC⟩ := termBound hd hi k g hg a
        (fun z hz => (aa z hz).of_le (by exact_mod_cast h)) B
        (fun z hz l hl => hb _ (data z hz).1 _ (data z hz).2.1 l (hl.trans h))
      exact ⟨C, fun _ => hC⟩
    exact ⟨0, fun h' => (h h').elim⟩
  choose C hC using bd
  obtain ⟨M,hM⟩ := ((finite_Iic n).image C).bddAbove
  refine ⟨max M 0, le_max_right _ _, fun s hs => ?_⟩
  have localInfo : ∀ t, ContDiffAt ℝ n (inverseAmp c w a s) t ∧
      ∀ k ≤ n, ‖iteratedDeriv k (inverseAmp c w a s) t‖ ≤ max M 0 := by
    intro t
    by_cases ht : (t,s) ∈ D
    · have he : inverseAmp c w a s =ᶠ[𝓝 t] term g c.inv a s := by
        filter_upwards [(openImage c (c.covers hs)).mem_nhds (data _ ht).2.2.2] with u hu
        rw [inverseAmp, indicator_of_mem hu]
        rfl
      refine ⟨(smoothTerm (a := a) (hg _ ht) (hi _ ht) (aa _ ht)).congr_of_eventuallyEq he,
        fun k hk => ?_⟩
      rw [he.iteratedDeriv_eq]
      exact (hC k hk _ ht).trans ((hM (mem_image_of_mem C (show k ∈ Iic n from hk))).trans
        (le_max_left _ _))
    have he : inverseAmp c w a s =ᶠ[𝓝 t] 0 := by
      filter_upwards [(continuousAt_id.prodMk (continuousAt_const (y := s))).eventually
        (hd.isClosed.isOpen_compl.eventually_mem ht)] with u hu
      rw [inverseAmp]
      by_cases h : u ∈ (fun x => c.t (x,s)) '' ball (m s) c.r
      · rw [indicator_of_mem h]
        obtain ⟨x,hx',rfl⟩ := h
        have hdist : w.rOut ≤ dist (x - m s) 0 := by
          by_contra! hlt
          apply hu
          exact ⟨(x - m s,s), ⟨hlt.le,hs⟩, by simp [T,X]⟩
        simp [c.left s (c.covers hs) x hx', localCut, w.zero_of_le_dist hdist]
      rw [indicator_of_notMem h]
      rfl
    refine ⟨contDiffAt_const.congr_of_eventuallyEq he, fun k hk => ?_⟩
    rw [he.iteratedDeriv_eq, iteratedDeriv_const_zero, norm_zero]
    exact le_max_right _ _
  exact ⟨contDiff_iff_contDiffAt.mpr fun t => (localInfo t).1, fun k hk t => (localInfo t).2 k hk⟩

variable [CompleteSpace V]
private lemma finalBound {N : ℕ} {f : ℝ → V} {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ k ≤ 2*N, ∀ t, ‖iteratedDeriv k f t‖ ≤ C)
    (hr : ∀ j ≤ N, Regular (2*(N-j)) (amplitude f j)) :
    supNorm (amplitude f N) ≤ C := by
  have H : ∀ j ≤ N, ∀ k ≤ 2*(N-j), supNorm (iteratedDeriv k (amplitude f j)) ≤ C := by
    intro j hj
    induction j with
    | zero =>
      intro k hk
      exact ciSup_le (h k (by simpa using hk))
    | succ j ih =>
      intro k hk
      have prev := hr j (by omega)
      rw [show 2*(N-j) = 2*(N-(j+1))+2 by omega] at prev
      refine ((division _ _ prev).2.2.2.2 k hk).trans ?_
      exact (div_le_div_of_nonneg_right (ih (by omega) (k+2) (by omega))
        (by positivity : (0:ℝ) ≤ k+2)).trans (div_le_self hc (by linarith [Nat.cast_nonneg (α := ℝ) k]))
  simpa using H N le_rfl 0 (Nat.zero_le _)

theorem gaussianLocalTransfer : GaussianLocalTransfer := by
  intro F _ _ V _ _ _ p m K c hK hm R hr hR
  obtain ⟨ρ,hρ,hρ'⟩ := exists_between hR
  obtain ⟨r,hr',hr''⟩ := exists_between hρ'
  let w : ContDiffBump (0 : ℝ) := ⟨ρ,r,hr.trans_lt hρ,hr'⟩
  refine ⟨w,ρ,hρ,hρ',w.contDiff,fun x => ⟨w.nonneg,w.le_one⟩,
    fun x hx => w.one_of_mem_closedBall (ball_subset_closedBall hx), ?_, ?_⟩
  · rw [w.tsupport_eq]
    exact closedBall_subset_ball hr''
  intro N hN a ha hb
  obtain ⟨B,hB⟩ := hb
  obtain ⟨C,hC,hj⟩ := uniformJets c hK hm w hr'' (2*N) a ha B hB
  refine ⟨C,hC,fun s hs => ?_⟩
  let f := inverseAmp c w a s
  have reg : Regular (2*N) f := by
    refine ⟨(hj s hs).1, fun k hk => ⟨C, ?_⟩⟩
    rintro _ ⟨x,rfl⟩
    exact (hj s hs).2 k hk x
  refine ⟨reg,(hj s hs).2,?_⟩
  intro b hb L hL
  let β := c.t (b,s)
  have eq := localized_eq c w hr'' a (c.covers hs) (closedBall_subset_ball hR hb) L
  obtain ⟨regs,formula⟩ := expansion N hN f reg
  obtain ⟨_,ht,he⟩ := formula L β hL
  refine ⟨eq,L⁻¹^N • tail L β (amplitude f N),?_,?_⟩
  · have hl : 0 < L := by linarith
    have hm' : 0 ≤ mass L β := integral_nonneg (fun t => (exp_pos _).le)
    exact he.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (finalBound hC (hj s hs).2 regs) (by positivity)) hm')
  · exact eq.trans (congrArg (fun v : V => exp (-L * p (m s,s)) • v) ht)

end AN15.Gaussian
