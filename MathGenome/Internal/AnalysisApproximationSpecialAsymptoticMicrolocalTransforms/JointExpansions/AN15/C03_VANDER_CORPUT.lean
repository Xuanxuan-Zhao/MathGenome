import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.C03_VANDER_CORPUT
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.FirstDerivative
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.Sublevel

open Set intervalIntegral
namespace JointExpansions.AN15

private lemma partitionEstimate {A B α W M H : ℝ} {g : ℝ → ℝ} {f : ℝ → ℂ}
    (hg : ContinuousOn g (Icc A B)) (hf : ContinuousOn f (Icc A B))
    (hw : 0 ≤ W) (hm : 0 ≤ M) (hh : 0 ≤ H)
    (bound : ∀ x ∈ Icc A B, ‖f x‖ ≤ M)
    (high : ∀ u v, A ≤ u → u < v → v ≤ B →
      (MonotoneOn g (Icc u v) ∨ AntitoneOn g (Icc u v)) →
      (∀ x ∈ Icc u v, α ≤ |g x|) → ‖∫ x in u..v, f x‖ ≤ H)
    {n : ℕ} {a b : ℝ} (ha : A ≤ a) (hab : a ≤ b) (hb : b ≤ B)
    (p : SublevelPartition g α W n a b) :
    ‖∫ x in a..b, f x‖ ≤ n * (2*H + M*W) := by
  have split : ∀ u v w, A ≤ u → u ≤ v → v ≤ w → w ≤ B →
      ‖∫ x in u..w, f x‖ ≤ ‖∫ x in u..v, f x‖ + ‖∫ x in v..w, f x‖ := by
    intro u v w hu uv vw hw'
    rw [← integral_add_adjacent_intervals
      ((hf.mono (Icc_subset_Icc hu (vw.trans hw'))).intervalIntegrable_of_Icc uv)
      ((hf.mono (Icc_subset_Icc (hu.trans uv) hw')).intervalIntegrable_of_Icc vw)]
    exact norm_add_le _ _
  have block : ∀ u v, A ≤ u → u ≤ v → v ≤ B → SublevelBlock g α W u v →
      ‖∫ x in u..v, f x‖ ≤ 2*H + M*W := by
    intro u v hu uv hv t
    have tail : ∀ r s, u ≤ r → r ≤ s → s ≤ v →
        (∀ x ∈ Ioo r s, α ≤ |g x|) → ‖∫ x in r..s, f x‖ ≤ H := by
      intro r s ur rs sv h
      rcases rs.eq_or_lt with e | lt
      · subst s; simpa using hh
      have sub := Icc_subset_Icc ur sv
      apply high r s (hu.trans ur) lt (sv.trans hv)
        (t.1.imp (fun m => m.mono sub) (fun m => m.mono sub))
      intro x hx
      apply le_on_closure h continuousOn_const
      · rw [closure_Ioo lt.ne]
        exact hg.abs.mono (sub.trans (Icc_subset_Icc hu hv))
      · rwa [closure_Ioo lt.ne]
    let S := {x ∈ Icc u v | |g x| ≤ α}
    have hc : IsCompact S := isCompact_Icc.of_isClosed_subset
      (isClosed_Icc.isClosed_le (hg.abs.mono (Icc_subset_Icc hu hv)) continuousOn_const)
      (fun _ h => h.1)
    by_cases ne : S.Nonempty
    · obtain ⟨r,hr⟩ := hc.exists_isLeast ne
      obtain ⟨s,hs⟩ := hc.exists_isGreatest ne
      have ur := hr.1.1.1
      have sv := hs.1.1.2
      have rs := hr.2 hs.1
      have left := tail u r le_rfl ur hr.1.1.2 (fun x hx => le_of_not_gt fun e =>
        hx.2.not_ge (hr.2 ⟨⟨hx.1.le,hx.2.le.trans hr.1.1.2⟩,e.le⟩))
      have right := tail s v hs.1.1.1 sv le_rfl (fun x hx => le_of_not_gt fun e =>
        hx.1.not_ge (hs.2 ⟨⟨hs.1.1.1.trans hx.1.le,hx.2.le⟩,e.le⟩))
      have mid : ‖∫ x in r..s, f x‖ ≤ M*W := by
        refine (norm_integral_le_of_norm_le_const (C := M) ?_).trans ?_
        · rw [uIoc_of_le rs]
          exact fun x hx => bound x ⟨(hu.trans ur).trans hx.1.le,hx.2.trans (sv.trans hv)⟩
        rw [abs_of_nonneg (sub_nonneg.mpr rs)]
        exact mul_le_mul_of_nonneg_left (t.2.2.2.2 r hr.1.1 s hs.1.1 hr.1.2 hs.1.2) hm
      linarith only [split u r v hu ur hr.1.1.2 hv, split r s v (hu.trans ur) rs sv hv,
        left, mid, right]
    · have e := tail u v le_rfl uv le_rfl (fun x hx => le_of_not_gt fun h =>
        ne ⟨x,Ioo_subset_Icc_self hx,h.le⟩)
      linarith only [e,hh,mul_nonneg hm hw]
  induction n generalizing a with
  | zero => exact (show False from p).elim
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul]
    rw [SublevelPartition] at p
    rcases p with t | ⟨c,hc,t,q⟩
    · exact (block a b ha hab hb t).trans (le_add_of_nonneg_left (by positivity))
    linarith only [split a c b ha hc.1.le hc.2.le hb,
      block a c ha hc.1.le (hc.2.le.trans hb) t, ih (ha.trans hc.1.le) hc.2.le q]

private lemma tailEstimate {A B σ L : ℝ} {φ : ℝ → ℝ} {a : ℝ → ℂ}
    (hab : A < B) (hs : 0 < σ) (hl : 0 < L)
    (hp : ContDiffOn ℝ 2 φ (Icc A B)) (ha : ContDiffOn ℝ 1 a (Icc A B))
    (u v : ℝ) (hu : A ≤ u) (uv : u < v) (hv : v ≤ B)
    (mono : MonotoneOn (derivWithin φ (Icc A B)) (Icc u v) ∨
      AntitoneOn (derivWithin φ (Icc A B)) (Icc u v))
    (low : ∀ x ∈ Icc u v, σ ≤ |derivWithin φ (Icc A B) x|) :
    ‖∫ x in u..v, Complex.exp (Complex.I * L * φ x) * a x‖ ≤
      (4 * sSup ((fun x => ‖a x‖) '' Icc A B) +
       ∫ x in A..B, ‖derivWithin a (Icc A B) x‖) / (L * σ) := by
  have sub := Icc_subset_Icc hu hv
  have ep : EqOn (derivWithin φ (Icc u v)) (derivWithin φ (Icc A B)) (Icc u v) :=
    fun x hx => derivWithin_subset sub (uniqueDiffOn_Icc uv x hx)
      (hp.differentiableOn (by norm_num) x (sub hx))
  have est := firstDerivative uv.le hs hl (hp.mono sub) (ha.mono sub)
    (fun x hx => by rw [ep hx]; exact low x hx)
    (mono.imp (fun m => m.congr ep.symm) (fun m => m.congr ep.symm))
  refine est.trans (div_le_div_of_nonneg_right (add_le_add
    (mul_le_mul_of_nonneg_left ?_ (by norm_num)) ?_) (by positivity))
  · exact csSup_le ((nonempty_Icc.mpr uv.le).image _) fun _ hy =>
      le_csSup (isCompact_Icc.bddAbove_image ha.continuousOn.norm) (image_mono sub hy)
  · let d := fun x => ‖derivWithin a (Icc A B) x‖
    have eq : (∫ x in u..v, ‖derivWithin a (Icc u v) x‖) = ∫ x in u..v, d x := by
      apply integral_congr
      rw [uIcc_of_le uv.le]
      intro x hx
      exact congrArg norm (derivWithin_subset sub (uniqueDiffOn_Icc uv x hx)
        (ha.differentiableOn one_ne_zero x (sub hx)))
    rw [eq]
    exact integral_mono_interval hu uv.le hv (Filter.Eventually.of_forall fun x => norm_nonneg _)
      ((ha.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl).norm.intervalIntegrable_of_Icc hab.le)

theorem vanDerCorputOne : Specs.JointExpansions.AN15.vanDerCorputOne := by
  refine ⟨4,by norm_num,?_⟩
  intro A B σ L φ a hab hs hl hp ha low mono
  refine (firstDerivative hab hs hl hp ha low mono).trans ?_
  have h := integral_nonneg_of_forall (μ := MeasureTheory.volume) hab
    (fun x => norm_nonneg (derivWithin a (Icc A B) x))
  rw [div_eq_mul_inv, mul_right_comm 4 (L * σ)⁻¹]
  exact mul_le_mul_of_nonneg_right (by linarith only [h]) (by positivity)

private lemma combineEstimate {k d M D : ℝ} (hk : 0 ≤ k) (hd : 0 ≤ d)
    (hm : 0 ≤ M) (hD : 0 ≤ D) :
    k * (2 * ((4*M+D)*d) + M * (2*k*d)) ≤ k * (8+2*k) * d * (M+D) := by
  rw [mul_assoc k (8+2*k), mul_assoc k]
  apply mul_le_mul_of_nonneg_left _ hk
  linarith only [mul_nonneg hd hD, mul_nonneg hk (mul_nonneg hd hD)]

theorem vanDerCorput : Specs.JointExpansions.AN15.vanDerCorput := by
  intro m hm
  cases m with
  | zero => omega
  | succ k =>
    have hk : 0 < k := by omega
    have pk : 0 < (k : ℝ) := by exact_mod_cast hk
    refine ⟨k * (8 + 2*(k : ℝ)),by positivity,?_⟩
    intro A B σ L φ a hab hs hl hp ha top
    rcases hab.eq_or_lt with eq | lt
    · subst B
      simp
      positivity
    let d := (L*σ)^(-1 / ((k+1 : ℕ) : ℝ))
    have hd : 0 < d := by unfold d; positivity
    let α := σ * d^k
    have hα : 0 < α := by unfold α; positivity
    have scale : (L*α)⁻¹ = d := by
      have pn : 0 < ((k+1 : ℕ) : ℝ) := by positivity
      have e : d^(k+1) = (L*σ)⁻¹ := by
        unfold d
        rw [← Real.rpow_mul_natCast (by positivity), div_mul_cancel₀ _ pn.ne', Real.rpow_neg_one]
      apply inv_eq_of_mul_eq_one_right
      calc
        L * α * d = L * σ * d^(k+1) := by unfold α; rw [pow_succ]; ring
        _ = 1 := by rw [e,mul_inv_cancel₀ (by positivity)]
    have width : (α/σ)^(1/(k : ℝ)) = d := by
      unfold α
      rw [mul_div_cancel_left₀ _ hs.ne', ← Real.rpow_natCast_mul hd.le,
        mul_one_div_cancel pk.ne',Real.rpow_one]
    let g := derivWithin φ (Icc A B)
    have hg : ContDiffOn ℝ k g (Icc A B) :=
      hp.derivWithin (uniqueDiffOn_Icc lt) (by simp)
    have hp' : ContDiffOn ℝ 2 φ (Icc A B) := hp.of_le (by exact_mod_cast hm)
    rw [iteratedDerivWithin_succ'] at top
    have part := sublevel g A B σ α k hk hs hα hg top
    rw [width] at part
    let f := fun x => Complex.exp (Complex.I * L * φ x) * a x
    have hf : ContinuousOn f (Icc A B) :=
      (Complex.continuous_ofReal.comp_continuousOn hp.continuousOn
        |>.const_mul (Complex.I * L) |>.cexp).mul ha.continuousOn
    let M := sSup ((fun x => ‖a x‖) '' Icc A B)
    let D := ∫ x in A..B, ‖derivWithin a (Icc A B) x‖
    have bound : ∀ x ∈ Icc A B, ‖f x‖ ≤ M := by
      intro x hx
      have e : ‖f x‖ = ‖a x‖ := by simp [f, norm_mul, Complex.norm_exp]
      rw [e]
      exact le_csSup (isCompact_Icc.bddAbove_image ha.continuousOn.norm) (mem_image_of_mem _ hx)
    have hM := (norm_nonneg _).trans (bound A ⟨le_rfl,lt.le⟩)
    have hD : 0 ≤ D := integral_nonneg_of_forall lt.le (fun x => norm_nonneg _)
    have hH : 0 ≤ (4*M+D)/(L*α) := by positivity
    have est := partitionEstimate hg.continuousOn hf (by positivity) hM hH bound
      (tailEstimate lt hα hl hp' ha) le_rfl lt.le le_rfl part
    rw [div_eq_mul_inv,scale] at est
    exact est.trans (combineEstimate pk.le hd.le hM hD)

end JointExpansions.AN15
