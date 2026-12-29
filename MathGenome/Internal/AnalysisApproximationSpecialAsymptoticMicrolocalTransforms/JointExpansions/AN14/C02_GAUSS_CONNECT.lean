import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.C02_GAUSS_CONNECT
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.GaussNonresonant
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.C01_EULER_PRODUCT
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.GaussSeries
import Mathlib.Analysis.Complex.LocallyUniformLimit

noncomputable section
open Complex Filter Topology Metric Set
namespace JointExpansions.AN14
namespace Balanced

variable {a b w : ℂ}

lemma nearAllowed {f : ℂ → ℂ} (hf : ContinuousAt f 0) (h : allowed (f 0)) :
    ∀ᶠ d in 𝓝 0, allowed (f d) := by
  have c := differentiable_one_div_Gamma.continuous.continuousAt.comp hf
  filter_upwards [c.eventually_ne (inv_ne_zero (Gamma_ne_zero h))] with d hd
  intro n e
  simp [e,Gamma_neg_nat_eq_zero] at hd

lemma shift {x : ℂ} (h : allowed x) (n : ℕ) : allowed (x+n) := by
  intro m e
  exact h (m+n) (by push_cast; linear_combination e)

lemma oneOK : allowed 1 := by
  intro n e
  have := congrArg Complex.re e
  simp at this
  linarith [Nat.cast_nonneg (α := ℝ) n]

lemma rn {x : ℂ} (h : allowed x) (n : ℕ) : rising x n ≠ 0 := by
  rw [rising_gamma x h]
  exact div_ne_zero (Gamma_ne_zero (shift h n)) (Gamma_ne_zero h)

lemma rd {f : ℂ → ℂ} {x : ℂ} (hf : DifferentiableAt ℂ f x) (n : ℕ) :
    DifferentiableAt ℂ (fun d => rising (f d) n) x := by
  simp only [rising_eq_prod]
  fun_prop

def term (g u v t : ℂ → ℂ) (w : ℂ) (n : ℕ) (d : ℂ) :=
  g d * (gaussCoeff (u d) (v d) (t d) n * w^n)

lemma normal {g u v t : ℂ → ℂ} (hw : ‖w‖ < 1)
    (hu : Differentiable ℂ u) (hv : Differentiable ℂ v) (ht : Differentiable ℂ t)
    (h : allowed (t 0)) (hg : ∀ᶠ d in 𝓝 0, DifferentiableAt ℂ g d) :
    HasSum (fun n => deriv (term g u v t w n) 0)
      (deriv (fun d => g d * gaussF (u d) (v d) (t d) w) 0) := by
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp (hg.and (nearAllowed ht.continuous.continuousAt h))
  let p : ℂ → GaussPoint := fun d => (u d,v d,t d,w)
  have cp : Continuous p := hu.continuous.prodMk (hv.continuous.prodMk (ht.continuous.prodMk continuous_const))
  let K := closedBall (0:ℂ) (r/2)
  have hk : IsCompact K := isCompact_closedBall _ _
  have hh : ∀ d ∈ K, DifferentiableAt ℂ g d ∧ allowed (t d) :=
    fun d hd => sub (closedBall_subset_ball (by linarith : r/2 < r) hd)
  obtain ⟨M,hM⟩ := hk.exists_bound_of_continuousOn (f := g)
    (fun d hd => (hh d hd).1.continuousAt.continuousWithinAt)
  obtain ⟨s,hs,hsb⟩ := gauss_normal _ (hk.image cp) (by
    rintro _ ⟨d,hd,rfl⟩
    exact ⟨(hh d hd).2, hw⟩)
  have hz : (0:ℂ) ∈ ball (0:ℂ) (r/2) := mem_ball_self (by positivity)
  have eq : (fun d => g d * gaussF (u d) (v d) (t d) w) =ᶠ[𝓝 0]
      (fun d => ∑' n, term g u v t w n d) := by
    filter_upwards [isOpen_ball.mem_nhds hz] with d hd
    exact ((gaussF_disk _ _ _ w (hh d (ball_subset_closedBall hd)).2 hw).mul_left (g d)).tsum_eq.symm
  rw [eq.deriv_eq]
  refine Complex.hasSum_deriv_of_summable_norm (hs.mul_left M) ?_ isOpen_ball ?_ hz
  · intro n d hd
    obtain ⟨dg,ok⟩ := hh d (ball_subset_closedBall hd)
    exact (dg.mul ((((rd (hu d) n).mul (rd (hv d) n)).div
      ((rd (ht d) n).mul_const _) (mul_ne_zero (rn ok n)
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)))).mul_const _)).differentiableWithinAt
  · intro n d hd
    rw [term,norm_mul]
    exact mul_le_mul (hM d (ball_subset_closedBall hd))
      (hsb n (p d) ⟨d,ball_subset_closedBall hd,rfl⟩) (norm_nonneg _)
      ((norm_nonneg _).trans (hM d (ball_subset_closedBall hd)))

def L (f : ℂ → ℂ) (s : ℂ) := HasDerivAt f (f 0 * s) 0

variable {f g : ℂ → ℂ} {s t : ℂ}

lemma L.mul (hf : L f s) (hg : L g t) : L (fun d => f d * g d) (s+t) := by
  unfold L at *
  convert hf.mul hg using 1
  ring

lemma L.div (hf : L f s) (hg : L g t) (h : g 0 ≠ 0) :
    L (fun d => f d / g d) (s-t) := by
  unfold L at *
  convert hf.div hg h using 1
  field_simp

lemma lc (x : ℂ) : L (fun _ => x) 0 := by
  simpa [L] using hasDerivAt_const (0:ℂ) x

lemma lg (hf : HasDerivAt f s 0) (h : allowed (f 0)) :
    L (fun d => Gamma (f d)) (digamma (f 0) * s) := by
  have H := (differentiableAt_Gamma _ h).hasDerivAt.comp 0 hf
  unfold L
  convert! H using 1
  try rfl
  rw [digamma_def,logDeriv_apply]
  have := Gamma_ne_zero h
  field_simp

lemma lr (hf : HasDerivAt f s 0) (h : allowed (f 0)) (n : ℕ) :
    L (fun d => rising (f d) n) (digamma (f 0 + n) * s - digamma (f 0) * s) := by
  have H := (lg (hf.add_const (n:ℂ)) (shift h n)).div (lg hf h) (Gamma_ne_zero h)
  unfold L at *
  have eq : (fun d => rising (f d) n) =ᶠ[𝓝 0] (fun d => Gamma (f d+n) / Gamma (f d)) := by
    filter_upwards [nearAllowed hf.continuousAt h] with d hd using rising_gamma _ hd n
  dsimp only
  rw [show rising (f 0) n = _ from rising_gamma _ h n]
  exact H.congr_of_eventuallyEq eq

def A (a b d : ℂ) := Gamma (1+d) / (Gamma (a+d) * Gamma (b+d))
def B (a b w d : ℂ) := Gamma (1-d) * principalPower w d / (Gamma a * Gamma b)
def X (a b w d : ℂ) := A a b d * gaussF a b (1-d) w
def Y (a b w d : ℂ) := B a b w d * gaussF (a+d) (b+d) (1+d) w
def U (a b w : ℂ) := term (A a b) (fun _ => a) (fun _ => b) (fun d => 1-d) w
def V (a b w : ℂ) := term (B a b w) (fun d => a+d) (fun d => b+d) (fun d => 1+d) w

lemma plus (x : ℂ) : HasDerivAt (fun d => x+d) 1 0 :=
  (hasDerivAt_id' (0:ℂ)).const_add x
lemma minus : HasDerivAt (fun d : ℂ => 1-d) (-1) 0 :=
  (hasDerivAt_id' (0:ℂ)).const_sub 1

lemma power (w : ℂ) : L (principalPower w) (log w) := by
  simpa [L,principalPower] using! ((hasDerivAt_id' (0:ℂ)).const_mul (log w)).cexp

lemma LA (ha : allowed a) (hb : allowed b) :
    L (A a b) (digamma 1 - (digamma a + digamma b)) := by
  simpa [A] using! (lg (plus 1) (by simpa using! oneOK)).div
    ((lg (plus a) (by simpa using! ha)).mul (lg (plus b) (by simpa using! hb)))
    (by simpa using! mul_ne_zero (Gamma_ne_zero ha) (Gamma_ne_zero hb))

lemma LB (ha : allowed a) (hb : allowed b) (w : ℂ) :
    L (B a b w) (-digamma 1 + log w) := by
  simpa [B] using! ((lg minus (by simpa using! oneOK)).mul (power w)).div
    (lc (Gamma a * Gamma b)) (mul_ne_zero (Gamma_ne_zero ha) (Gamma_ne_zero hb))

lemma LU (ha : allowed a) (hb : allowed b) (w : ℂ) (n : ℕ) :
    L (U a b w n) (digamma 1 - (digamma a + digamma b) -
      (-digamma (1+n) + digamma 1)) := by
  have h := (LA ha hb).mul (((lc (rising a n * rising b n)).div
    ((lr minus (by simpa using! oneOK) n).mul (lc (n.factorial:ℂ)))
    (by simp [rn oneOK n,Nat.factorial_ne_zero])).mul (lc (w^n)))
  simpa [sub_eq_add_neg] using! h

lemma LV (ha : allowed a) (hb : allowed b) (w : ℂ) (n : ℕ) :
    L (V a b w n) (-digamma 1 + log w +
      (digamma (a+n) - digamma a + (digamma (b+n) - digamma b) -
        (digamma (1+n) - digamma 1))) := by
  have h := (LB ha hb w).mul ((((lr (plus a) (by simpa using! ha) n).mul
    (lr (plus b) (by simpa using! hb) n)).div
    ((lr (plus 1) (by simpa using! oneOK) n).mul (lc (n.factorial:ℂ)))
    (by simp [rn oneOK n,Nat.factorial_ne_zero])).mul (lc (w^n)))
  simpa using! h

lemma cancellation (hc : allowed (a+b)) (hw : ‖w‖ < 1) (hs : w ∈ slitPlane) :
    (fun d => X a b w d - Y a b w d) =ᶠ[𝓝 0]
      (fun d => d * (gaussF a b (a+b+d) (1-w) / Gamma (a+b+d))) := by
  filter_upwards [nearAllowed (plus (a+b)).continuousAt (by simpa using hc),
    ball_mem_nhds (0:ℂ) zero_lt_one] with d hd hm
  by_cases e : d = 0
  · simp [X,Y,A,B,e,principalPower]
  have nr : ∀ n : ℤ, d ≠ n := by
    rintro n rfl
    rw [mem_ball, dist_zero_right, Complex.norm_intCast] at hm
    have : n ≠ 0 := by exact_mod_cast e
    have h : (1:ℤ) ≤ |n| := by have := abs_pos.mpr this; omega
    exact hm.not_ge (by exact_mod_cast h)
  have ed : a+b+d-a-b = d := by ring
  rw [gaussConnection _ _ _ hd (by rw [ed]; exact nr) w hw hs]
  have ok := (Connection.shifts nr).2
  have swap : gaussF (b+d) (a+d) (1+d) w = gaussF (a+d) (b+d) (1+d) w := by
    apply (gaussF_disk _ _ _ _ ok hw).unique
    simpa [gaussCoeff,mul_comm] using gaussF_disk (a+d) (b+d) _ _ ok hw
  dsimp only [gaussConnectionSum]
  rw [ed,show a+b+d-a = b+d by ring,show a+b+d-b = a+d by ring,swap]
  unfold X Y A B
  rw [show 1-d = -d+1 by ring,add_comm 1 d,Gamma_add_one d e,Gamma_add_one (-d) (neg_ne_zero.mpr e)]
  have hn := Gamma_ne_zero hd
  simp only [div_eq_mul_inv,mul_inv_rev]
  field_simp
  <;> ring

lemma dA (ha : allowed a) (hb : allowed b) :
    ∀ᶠ d in 𝓝 0, DifferentiableAt ℂ (A a b) d := by
  filter_upwards [nearAllowed (plus a).continuousAt (by simpa using ha),
    nearAllowed (plus b).continuousAt (by simpa using hb),
    nearAllowed (plus 1).continuousAt (by simpa using oneOK)] with d h k m
  exact ((differentiableAt_Gamma _ m).comp d (show DifferentiableAt ℂ (fun x => 1+x) d by fun_prop)).div
    (((differentiableAt_Gamma _ h).comp d (show DifferentiableAt ℂ (fun x => a+x) d by fun_prop)).mul
    ((differentiableAt_Gamma _ k).comp d (show DifferentiableAt ℂ (fun x => b+x) d by fun_prop)))
    (mul_ne_zero (Gamma_ne_zero h) (Gamma_ne_zero k))

lemma dB (a b w : ℂ) : ∀ᶠ d in 𝓝 0, DifferentiableAt ℂ (B a b w) d := by
  filter_upwards [nearAllowed minus.continuousAt (by simpa using oneOK)] with d h
  exact (((differentiableAt_Gamma _ h).comp d
    (show DifferentiableAt ℂ (fun x => 1-x) d by fun_prop)).mul
    (show DifferentiableAt ℂ (principalPower w) d by unfold principalPower; fun_prop)).div_const _

lemma value (ha : allowed a) (hb : allowed b) (hc : allowed (a+b))
    (hw : ‖w‖ < 1) (hs : w ∈ slitPlane) :
    deriv (X a b w) 0 - deriv (Y a b w) 0 = gaussF a b (a+b) (1-w) / Gamma (a+b) := by
  have m : w ∈ gaussDomain := Or.inl (by
    rw [sub_re,one_re]
    linarith [re_le_norm w])
  have dx : DifferentiableAt ℂ (X a b w) 0 :=
    (dA ha hb).self_of_nhds.mul (Connection.diffF (u := fun _ => a) (v := fun _ => b)
      (t := fun d => 1-d) (by fun_prop) (by fun_prop) (by fun_prop) (by simpa using oneOK) m)
  have dy : DifferentiableAt ℂ (Y a b w) 0 :=
    (dB a b w).self_of_nhds.mul (Connection.diffF (u := fun d => a+d) (v := fun d => b+d)
      (t := fun d => 1+d) (by fun_prop) (by fun_prop) (by fun_prop) (by simpa using oneOK) m)
  have h0 : allowed (a+b+(0:ℂ)) := by simpa using hc
  have df := Connection.diffF (u := fun _ => a) (v := fun _ => b) (t := fun d => a+b+d)
    (d := 0) (by fun_prop) (by fun_prop) (by fun_prop) h0
    (show 1-w ∈ gaussDomain by simpa [gaussDomain] using hs)
  have dg : DifferentiableAt ℂ (fun d => Gamma (a+b+d)) 0 :=
    (differentiableAt_Gamma _ h0).comp 0 (plus (a+b)).differentiableAt
  have du := (hasDerivAt_id' (0:ℂ)).mul (df.div dg (Gamma_ne_zero h0)).hasDerivAt
  have eq := (dx.hasDerivAt.sub dy.hasDerivAt).unique
    (du.congr_of_eventuallyEq (cancellation hc hw hs))
  simpa using eq

lemma coeff (ha : allowed a) (hb : allowed b) (w : ℂ) (n : ℕ) :
    Gamma (a+b) * (deriv (U a b w n) 0 - deriv (V a b w n) 0) =
    Gamma (a+b) / (Gamma a * Gamma b) *
          (rising a n * rising b n / (n.factorial : ℂ)^2 * w^n) *
          (2 * digamma (n+1) - digamma (a+n) - digamma (b+n) - log w) := by
  have u := LU ha hb w n
  have v := LV ha hb w n
  unfold L at u v
  have r : rising 1 n = n.factorial := by
    rw [rising_gamma _ oneOK, add_comm, Gamma_nat_eq_factorial, Gamma_one,div_one]
  rw [u.deriv,v.deriv]
  simp only [U,V,term,A,B,gaussCoeff,principalPower,add_zero,sub_zero,mul_zero,exp_zero,
    Gamma_one,r,add_comm (1:ℂ) (n:ℂ),div_eq_mul_inv,mul_inv_rev,inv_pow]
  ring

end Balanced
open Balanced

theorem gaussConnectAtOne : Specs.gaussConnectAtOne := by
  refine ⟨gaussConnection,gaussConnection_removable,?_⟩
  intro a b ha hb hc w hw hs
  have x : HasSum (fun n => deriv (U a b w n) 0) (deriv (X a b w) 0) :=
    normal (u := fun _ => a) (v := fun _ => b) (t := fun d => 1-d) hw
      (by fun_prop) (by fun_prop) (by fun_prop) (by simpa using oneOK) (dA ha hb)
  have y : HasSum (fun n => deriv (V a b w n) 0) (deriv (Y a b w) 0) :=
    normal (u := fun d => a+d) (v := fun d => b+d) (t := fun d => 1+d) hw
      (by fun_prop) (by fun_prop) (by fun_prop) (by simpa using oneOK) (dB a b w)
  have h := (x.sub y).mul_left (Gamma (a+b))
  rw [value ha hb hc hw hs,mul_div_cancel₀ _ (Gamma_ne_zero hc)] at h
  simpa only [coeff ha hb] using h

end JointExpansions.AN14
