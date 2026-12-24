import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CEdgeExample
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CFibonacci
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CSeams

noncomputable section

open Filter Function Set
open scoped Topology

namespace YeChenExp

open private golden golden_bounds odd_fib_identities quadratic tau modelChart
  chart_iterate chart_overlap_iff from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CFibonacci
open private rotation from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CFibonacci
open private height_cells_finite baseHeight_strictMono from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CSeams
open private annulusBaseHeight_full from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CSlices

private noncomputable abbrev goldenRotation : ℂ → ℂ :=
  (show ℝ → ℂ → ℂ from rotation) golden

private lemma edge_step {k : ℕ} (hk : Odd k) {p q : ℕ}
    (hp : p = Nat.fib k) (hq : q = Nat.fib (k+1)) (hP : 0 < p) (hQ : 0 < q) (j : ℤ) :
    ∃ m : ℤ, ((annulusTime p q (j+1) : ℝ) - annulusTime p q j) * golden =
      golden^k * annulusSliceHeight p q 1 golden j + m := by
  have ht : annulusTime p q (j+1) = if annulusTime p q j < q then
      annulusTime p q j + p else annulusTime p q j - q := annulusTime_succ hP hQ j
  have hi := odd_fib_identities hk
  unfold annulusSliceHeight Specs.YeChenExp.CAnnulusDef.annulusSliceHeight
  by_cases hj : annulusTime p q j < q
  · rw [ite_eq_left hj] at ht ⊢
    rw [ht, Nat.cast_add, add_sub_cancel_left, mul_one, hp]
    refine ⟨(Nat.fib (k-1) : ℤ), ?_⟩
    push_cast
    linarith [hi.1]
  · rw [ite_eq_right hj] at ht ⊢
    rw [ht, Nat.cast_sub (le_of_not_gt hj), sub_sub_cancel_left, hq]
    refine ⟨-(Nat.fib k : ℤ), ?_⟩
    push_cast
    rw [neg_mul, ← pow_succ]
    linarith [hi.2.1]

private lemma edge_phase {k p q : ℕ} (hk : Odd k) (hp : p = Nat.fib k)
    (hq : q = Nat.fib (k+1)) (hP : 0 < p) (hQ : 0 < q) (j : ℕ) :
    ∃ m : ℤ, (annulusTime p q j : ℝ) * golden =
      golden^k * annulusBaseHeight p q 1 golden j + m := by
  induction j with
  | zero =>
    refine ⟨0, ?_⟩
    simp [annulusTime, Specs.YeChenExp.CAnnulusDef.annulusTime, annulusBaseHeight_zero]
  | succ j ih =>
    obtain ⟨m, hm⟩ := ih
    obtain ⟨v, hv⟩ := edge_step hk hp hq hP hQ j
    refine ⟨m + v, ?_⟩
    rw [Int.cast_add, Nat.cast_succ]
    linear_combination hm + hv + golden^k * (annulusBaseHeight_succ p q 1 golden j).symm

private lemma edge_interp (e x h t : ℝ) (D : ℂ)
    (hD : quadratic e ((x : ℂ) + D) = quadratic e x + (h : ℂ) * Complex.I) :
    quadratic e ((x : ℂ) + (t : ℂ) * D) =
      quadratic e x + (t : ℂ) * (h : ℂ) * Complex.I -
        ((e * t * (1-t) : ℝ) : ℂ) * D^2 := by
  unfold quadratic at *
  push_cast
  linear_combination (t : ℂ) * hD

private lemma edge_end {r e x h : ℝ} {D : ℂ}
    {u v : ℕ} {m : ℤ}
    (hr : 0 < r) (hr' : r < 1) (he : 0 < e) (he' : e < 1/16)
    (hx : x ∈ Icc (0 : ℝ) 1) (hh : 0 < h) (hh' : h ≤ 1)
    (hD : ‖D - (h : ℂ) * Complex.I‖ < 1/4)
    (ht : ((v : ℝ) - u) * golden = r * h + m)
    (hEq : (goldenRotation)^[u] (modelChart r e ((x : ℂ) + D)) =
      (goldenRotation)^[v] (modelChart r e x)) :
    quadratic e ((x : ℂ) + D) = quadratic e x + (h : ℂ) * Complex.I := by
  obtain ⟨a, ha⟩ := (chart_overlap_iff golden r e u v _ _).mp hEq
  have hre := congrArg Complex.re ha
  have him := congrArg Complex.im ha
  simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im,
    Complex.intCast_re, Complex.intCast_im, Complex.I_re, Complex.I_im,
    zero_mul, mul_zero, sub_zero, mul_one, add_zero] at hre him
  have hx0 : (quadratic e (x : ℂ)).im = 0 := by simp [quadratic, pow_two, Complex.mul_im]
  rw [hx0, sub_zero] at him
  have hRe : |D.re| < 1/4 := by
    have h := (Complex.abs_re_le_norm (D - (h : ℂ) * Complex.I)).trans_lt hD
    simpa [Complex.mul_re] using h
  have hIm : |D.im - h| < 1/4 := by
    have h := (Complex.abs_im_le_norm (D - (h : ℂ) * Complex.I)).trans_lt hD
    simpa [Complex.mul_im] using h
  have hIm' : |D.im| < 5/4 := by
    rw [abs_lt] at hIm ⊢
    constructor <;> linarith [hIm.1, hIm.2]
  have hX : |x+D.re| ≤ 5/4 := by
    rw [abs_le]
    rw [abs_lt] at hRe
    constructor <;> linarith [hx.1, hx.2, hRe.1, hRe.2]
  let Y := (quadratic e ((x : ℂ) + D)).im
  have hY : Y - h = D.im - h + 2 * e * ((x+D.re) * D.im) := by
    dsimp [Y, quadratic]
    simp [pow_two, Complex.mul_im, Complex.add_im, Complex.add_re]
    ring
  have hb : |Y-h| < 1 := by
    rw [hY]
    refine (abs_add_le ..).trans_lt ?_
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos he, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    have hh := mul_le_mul hX hIm'.le (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 5/4)
    nlinarith [mul_le_mul_of_nonneg_left hh (show 0 ≤ 2*e by positivity)]
  have hz : |((m-a : ℤ) : ℝ)| < 1 := by
    have heq : ((m-a : ℤ) : ℝ) = r * (Y-h) := by
      push_cast
      dsimp [Y]
      linarith
    rw [heq, abs_mul, abs_of_pos hr]
    exact (mul_lt_mul_of_pos_left hb hr).trans_le (by simpa using hr'.le)
  have hz' : m - a = 0 := by
    rw [abs_lt] at hz
    have h1 : (-1 : ℤ) < m-a := by exact_mod_cast hz.1
    have h2 : m-a < (1 : ℤ) := by exact_mod_cast hz.2
    omega
  have hma : m = a := sub_eq_zero.mp hz'
  apply Complex.ext
  · simpa [Complex.mul_re] using sub_eq_zero.mp ((mul_eq_zero.mp hre).resolve_left hr.ne')
  · simp [Complex.mul_im, hx0]
    rw [ht, hma, add_sub_cancel_right] at him
    exact mul_left_cancel₀ hr.ne' him

private lemma edge_im_formula {e x h : ℝ} {D : ℂ}
    (hD : quadratic e ((x : ℂ) + D) = quadratic e x + (h : ℂ) * Complex.I) (t : ℝ) :
    (quadratic e ((x : ℂ) + (t : ℂ) * D)).im =
      t*h - e*t*(1-t)*(D^2).im := by
  rw [edge_interp e x h t D hD]
  simp [quadratic, pow_two, Complex.mul_im, Complex.mul_re]

private lemma edge_strict {e x h : ℝ} {D : ℂ}
    (he : 0 < e) (heh : e < h) (_hh : 0 < h) (hh' : h ≤ 1)
    (hD : ‖D - (h : ℂ) * Complex.I‖ < 1/4)
    (hend : quadratic e ((x : ℂ) + D) = quadratic e x + (h : ℂ) * Complex.I) :
    StrictMonoOn (fun t : ℝ => (quadratic e ((x : ℂ) + (t : ℂ) * D)).im) (Icc 0 1) := by
  have hRe : |D.re| < 1/4 := by
    simpa [Complex.mul_re] using (Complex.abs_re_le_norm _).trans_lt hD
  have hIm : |D.im - h| < 1/4 := by
    simpa [Complex.mul_im] using (Complex.abs_im_le_norm _).trans_lt hD
  have hb : |D.im| ≤ 5/4 := by
    rw [abs_lt] at hIm
    exact abs_le.mpr ⟨by linarith [hIm.1], by linarith [hIm.2]⟩
  have hd : |(D^2).im| ≤ 1 := by
    rw [show (D^2).im = 2*D.re*D.im by simp [pow_two, Complex.mul_im]; ring]
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    have hm := mul_le_mul hRe.le hb (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1/4)
    linarith
  intro t ht u hu htu
  dsimp
  rw [edge_im_formula hend, edge_im_formula hend]
  have hab : |1-(t+u)| ≤ 1 := abs_le.mpr ⟨by linarith [ht.2, hu.2], by linarith [ht.1, hu.1]⟩
  have hm : (1-(t+u))*(D^2).im ≤ 1 := by
    calc
      _ ≤ |(1-(t+u))*(D^2).im| := le_abs_self _
      _ ≤ 1 := by rw [abs_mul]; simpa using mul_le_mul hab hd (abs_nonneg _) zero_le_one
  have hpos := mul_pos (sub_pos.mpr htu) (show 0 < h-e*((1-(t+u))*(D^2).im) by
    linarith [mul_le_mul_of_nonneg_left hm he.le])
  linarith only [hpos, show
      (u-t)*(h-e*((1-(t+u))*(D^2).im)) =
        (u*h-e*u*(1-u)*(D^2).im) - (t*h-e*t*(1-t)*(D^2).im) by ring]

set_option maxHeartbeats 500000 in
private lemma edge_overshoot {e d : ℝ} {D : ℂ}
    (hd : 0 < d) (hdθ : 2*d ≤ golden) (hdθ' : 2*d ≤ 1-golden)
    (he : 0 < e) (he' : e < 1/16) (hed : e < d^2/16)
    (hD : ‖D - Complex.I‖ < 1/4)
    (hend : quadratic e (((1-e^2 : ℝ) : ℂ) + D) =
      quadratic e (↑(1-e^2 : ℝ)) + Complex.I) :
    ∃ t ∈ Ioo (0 : ℝ) 1, |t-golden| ≤ 16*e^2 ∧
      (quadratic e (((1-e^2 : ℝ) : ℂ) + (t : ℂ)*D)).im = golden ∧
      (quadratic e 1).re < (quadratic e (((1-e^2 : ℝ) : ℂ) + (t : ℂ)*D)).re := by
  let x := 1-e^2
  let G := fun t : ℝ => (quadratic e ((x : ℂ) + (t : ℂ)*D)).im
  have hx : 0 ≤ x ∧ x ≤ 1 := by dsimp [x]; constructor <;> nlinarith
  have hF : Continuous G := by unfold G quadratic; fun_prop
  have h0 : G 0 = 0 := by simp [G, quadratic, pow_two, Complex.mul_im]
  have h1 : G 1 = 1 := by
    simpa [G, x, quadratic, pow_two, Complex.mul_im] using congrArg Complex.im hend
  obtain ⟨t, ht, htg⟩ := intermediate_value_Icc zero_le_one hF.continuousOn
    (show golden ∈ Icc (G 0) (G 1) by rw [h0, h1]; exact ⟨golden_bounds.1.le, golden_bounds.2.le⟩)
  have hti : t ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩
    · intro h; rw [← h, h0] at htg; exact golden_bounds.1.ne' htg.symm
    · intro h; rw [h, h1] at htg; exact golden_bounds.2.ne htg.symm
  have hDR : |D.re| < 1/4 := by
    simpa using (Complex.abs_re_le_norm (D - Complex.I)).trans_lt hD
  have hDI : |D.im - 1| < 1/4 := by
    simpa using (Complex.abs_im_le_norm (D - Complex.I)).trans_lt hD
  have hDR' := abs_lt.mp hDR
  have hDI' := abs_lt.mp hDI
  have hR : (D^2).re = D.re^2-D.im^2 := by simp [pow_two, Complex.mul_re]
  have hI : (D^2).im = 2*D.re*D.im := by simp [pow_two, Complex.mul_im]; ring
  have himB : |D.im| ≤ 5/4 := abs_le.mpr ⟨by linarith [hDI'.1], by linarith [hDI'.2]⟩
  have hRneg : (D^2).re < -1/2 := by
    rw [hR]
    nlinarith [mul_pos (sub_pos.mpr hDR'.2) (show 0 < 1/4 + D.re by linarith [hDR'.1]),
      mul_pos (show 0 < D.im-3/4 by linarith [hDI'.1])
        (show 0 < D.im+3/4 by linarith [hDI'.1])]
  have hRbound : |(D^2).re| ≤ 4 := by
    rw [abs_of_neg (hRneg.trans (by norm_num)), hR]
    nlinarith [mul_nonneg (show 0 ≤ 5/4-D.im by linarith [hDI'.2])
      (show 0 ≤ 5/4+D.im by linarith [hDI'.1]), sq_nonneg D.re]
  have hre : (1 + 2*e*x)*D.re = -e*(D^2).re := by
    have h := congrArg Complex.re hend
    simp [quadratic, pow_two, Complex.mul_re] at h
    rw [hR]
    dsimp [x]
    linear_combination h
  have hsmall : |D.re| ≤ 4*e := by
    have hcoeff : 1 ≤ 1+2*e*x := le_add_of_nonneg_right (mul_nonneg (by positivity) hx.1)
    calc
      |D.re| ≤ (1+2*e*x)*|D.re| := le_mul_of_one_le_left (abs_nonneg _) hcoeff
      _ = e*|(D^2).re| := by simpa [abs_mul, abs_of_pos he, abs_of_pos (zero_lt_one.trans_le hcoeff)] using congrArg abs hre
      _ ≤ 4*e := by linarith [mul_le_mul_of_nonneg_left hRbound he.le]
  have hsmall' : |(D^2).im| ≤ 10*e := by
    rw [hI, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    nlinarith [mul_le_mul hsmall himB (abs_nonneg _) (show 0 ≤ 4*e by positivity)]
  have ht' : |t-golden| ≤ 16*e^2 := by
    have hf := edge_im_formula (h := 1) (e := e) (x := x) (D := D)
      (by simpa only [Complex.ofReal_one, one_mul] using hend) t
    change G t = _ at hf
    rw [htg, mul_one] at hf
    have heq : t-golden = (e*t*(1-t))*(D^2).im := by linarith
    have htprod : 0 ≤ t*(1-t) ∧ t*(1-t) ≤ 1 :=
      ⟨mul_nonneg ht.1 (by linarith [ht.2]), by nlinarith [sq_nonneg t, ht.2]⟩
    rw [heq, abs_mul, abs_of_nonneg (mul_nonneg (mul_nonneg he.le ht.1) (sub_nonneg.mpr ht.2))]
    have heprod : e*t*(1-t) ≤ e := by
      nlinarith [mul_le_mul_of_nonneg_left htprod.2 he.le]
    nlinarith [mul_le_mul heprod hsmall' (abs_nonneg _) he.le]
  refine ⟨t, hti, ht', htg, ?_⟩
  have hd1 : d ≤ 1 := by linarith [golden_bounds.2]
  have hd2 : d^2 ≤ d := by nlinarith
  have hte : 16*e^2 < d := by
    have h := mul_lt_mul_of_pos_left he' he
    linarith
  have htL : d ≤ t := by linarith [(abs_le.mp ht').1]
  have htR : d ≤ 1-t := by linarith [(abs_le.mp ht').2]
  have hb : d^2 ≤ t*(1-t) := by nlinarith [mul_le_mul htL htR hd.le ht.1]
  have hreal : (quadratic e ((x : ℂ) + (t : ℂ)*D)).re =
      x+e*x^2 - (e*t*(1-t))*(D^2).re := by
    rw [edge_interp e x 1 t D (by simpa only [Complex.ofReal_one, one_mul] using hend)]
    simp [quadratic, pow_two, Complex.mul_re]
  have hbulge : e*d^2/2 < -(e*t*(1-t))*(D^2).re := by
    have AA := mul_le_mul_of_nonneg_left hb he.le
    have BB := mul_lt_mul_of_pos_left hRneg (mul_pos (mul_pos he hti.1) (sub_pos.mpr hti.2))
    nlinarith
  have hgap : 1+e-(x+e*x^2) ≤ 2*e^2 := by
    have hfac : 1+e-(x+e*x^2) = e^2*(1+e*(1+x)) := by dsimp [x]; ring
    rw [hfac]
    rw [mul_comm (2 : ℝ)]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg e)
    nlinarith [mul_le_mul_of_nonneg_left hx.2 he.le]
  change (quadratic e 1).re < (quadratic e ((x : ℂ) + (t : ℂ)*D)).re
  rw [hreal]
  simp [quadratic]
  nlinarith [mul_lt_mul_of_pos_left hed he]

private lemma edge_exp_lift {r e : ℝ} {u : ℕ} {B : ℝ} {m : ℤ}
    (ht : (u : ℝ) * golden = r * B + m) (z : ℂ) :
    (goldenRotation)^[u] (modelChart r e z) =
      Complex.exp (((2 * Real.pi * r * (quadratic e z).re : ℝ) : ℂ) +
        ((2 * Real.pi * r * (B+(quadratic e z).im) : ℝ) : ℂ) * Complex.I) := by
  rw [chart_iterate, Complex.exp_eq_exp_iff_exists_int]
  refine ⟨m, ?_⟩
  have htc := congrArg (fun x : ℝ => (x : ℂ)) ht
  push_cast at htc
  rw [mul_assoc (u : ℂ), ← mul_assoc (u : ℂ), htc]
  conv_lhs => rw [← Complex.re_add_im (quadratic e z)]
  unfold tau
  push_cast
  ring

private lemma edge_period {k : ℕ} (hk : Odd k) :
    returnGCD (Nat.fib k) (Nat.fib (k+1)) = 1 ∧
    golden^k * returnHeight (Nat.fib k) (Nat.fib (k+1)) 1 golden = 1 := by
  have hg : returnGCD (Nat.fib k) (Nat.fib (k+1)) = 1 := by
    change (Nat.fib k).gcd (Nat.fib k + Nat.fib (k+1)) = 1
    rw [add_comm, Nat.gcd_add_self_right]
    exact Nat.fib_coprime_fib_succ k
  refine ⟨hg, ?_⟩
  change golden^k * (((Nat.fib (k+1) : ℝ)*1 + (Nat.fib k : ℝ)*golden) /
    (returnGCD (Nat.fib k) (Nat.fib (k+1)) : ℝ)) = 1
  rw [hg, Nat.cast_one, div_one, mul_one]
  obtain ⟨hp, hq, hd⟩ := odd_fib_identities hk
  have hd' : (Nat.fib k : ℝ)^2 - (Nat.fib (k+1) : ℝ) * Nat.fib (k-1) = 1 := by
    exact_mod_cast hd
  rw [pow_succ] at hq
  linear_combination hd' - (Nat.fib (k+1) : ℝ)*hp + (Nat.fib k : ℝ)*hq

private lemma edge_positive_phase {a b H R : ℝ} (hH : 0 < H) (hperiod : a*H = 2*Real.pi)
    (ha : 0 < a) (hb : 0 ≤ b) (hb' : b < H) (hR : 0 < R) {A : ℝ}
    (hEq : Complex.exp ((A : ℂ) + ((a*b : ℝ) : ℂ)*Complex.I) = (R : ℂ)) :
    b = 0 := by
  have h := (Complex.ofReal_exp (Real.log R)).symm.trans (congrArg Complex.ofReal (Real.exp_log hR))
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp (hEq.trans h.symm)
  have hi := congrArg Complex.im hm
  simp [Complex.mul_im, Complex.mul_re] at hi
  have heq : b = (m : ℝ)*H := by
    apply mul_left_cancel₀ ha.ne'
    rw [mul_left_comm, hperiod]
    linarith
  have hm0 : 0 ≤ (m : ℝ) := nonneg_of_mul_nonneg_left (heq ▸ hb) hH
  have hm1 : (m : ℝ) < 1 := (mul_lt_mul_iff_of_pos_right hH).mp (by simpa [← heq] using hb')
  have h0 : (0 : ℤ) ≤ m := by exact_mod_cast hm0
  have h1 : m < (1 : ℤ) := by exact_mod_cast hm1
  have hzero : m = 0 := by omega
  simp [heq, hzero]

private lemma edge_angle_eq {s H a b R S : ℝ} (hs : 0 < s) (hH : 0 < H)
    (hperiod : s*H = 2*Real.pi) (ha : a ∈ Ico 0 H) (hb : b ∈ Ico 0 H)
    (heq : Complex.exp ((R : ℂ) + ((s*a : ℝ) : ℂ)*Complex.I) =
      Complex.exp ((S : ℂ) + ((s*b : ℝ) : ℂ)*Complex.I)) : a = b := by
  obtain ⟨m,hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp heq
  have h := congrArg Complex.im hm
  simp [Complex.mul_im, Complex.mul_re] at h
  have ht : a-b = (m : ℝ)*H := by
    apply mul_left_cancel₀ hs.ne'
    rw [mul_left_comm s, hperiod, mul_sub]
    linarith
  have hm0 : (-1 : ℝ) < m := (mul_lt_mul_iff_of_pos_right hH).mp (by
    rw [← ht, neg_one_mul]
    linarith [ha.1, hb.2])
  have hm1 : (m : ℝ) < 1 := (mul_lt_mul_iff_of_pos_right hH).mp (by
    rw [← ht, one_mul]
    linarith [ha.2, hb.1])
  have hm0' : (-1 : ℤ) < m := by exact_mod_cast hm0
  have hm1' : m < (1 : ℤ) := by exact_mod_cast hm1
  have : m = 0 := by omega
  simpa [this, sub_eq_zero] using ht

private lemma edge_slice_inj {Z : ℝ → ℝ → ℂ} {h : ℝ}
    (hz : ∀ x ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc 0 h,
      ‖deriv (fun w : ℝ => Z w v) x - 1‖ < 1/4 ∧
      ‖deriv (Z x) v - Complex.I‖ < 1/4) :
    InjOn (fun z : ℂ => Z z.re z.im) (returnRectangle 0 1 0 h) := by
  let G := fun (x v : ℝ) => Z x v - ((x : ℂ) + (v : ℂ)*Complex.I)
  have hX (v : ℝ) (hv : v ∈ Icc 0 h) (x : ℝ) (hx : x ∈ Icc 0 1) :
      HasDerivAt (fun w => G w v) (deriv (fun w : ℝ => Z w v) x - 1) x := by
    have h := (hz x hx v hv).1
    have hd : deriv (fun w : ℝ => Z w v) x ≠ 0 := by
      intro heq
      norm_num [heq] at h
    convert (differentiableAt_of_deriv_ne_zero hd).hasDerivAt.sub
      ((Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((v : ℂ)*Complex.I)) using 1 <;> rfl
  have hV (x : ℝ) (hx : x ∈ Icc 0 1) (v : ℝ) (hv : v ∈ Icc 0 h) :
      HasDerivAt (G x) (deriv (Z x) v - Complex.I) v := by
    have h := (hz x hx v hv).2
    have hd : deriv (Z x) v ≠ 0 := by
      intro heq
      norm_num [heq] at h
    convert (differentiableAt_of_deriv_ne_zero hd).hasDerivAt.sub
      ((Complex.ofRealCLM.hasDerivAt (x := v)).mul_const Complex.I |>.const_add (x : ℂ)) using 1
    · rfl
    · simp
  intro z hz₀ w hw heq
  change Z z.re z.im = Z w.re w.im at heq
  have h₁ : ‖G z.re z.im - G w.re z.im‖ ≤ (1/4 : ℝ)*‖z.re-w.re‖ :=
    (convex_Icc 0 1).norm_image_sub_le_of_norm_deriv_le
      (fun a ha => (hX _ hz₀.2 a ha).differentiableAt)
      (fun a ha => ((hX _ hz₀.2 a ha).deriv.symm ▸ (hz a ha _ hz₀.2).1).le) hw.1 hz₀.1
  have h₂ : ‖G w.re z.im - G w.re w.im‖ ≤ (1/4 : ℝ)*‖z.im-w.im‖ :=
    (convex_Icc 0 h).norm_image_sub_le_of_norm_deriv_le
      (fun a ha => (hV _ hw.1 a ha).differentiableAt)
      (fun a ha => ((hV _ hw.1 a ha).deriv.symm ▸ (hz _ hw.1 a ha).2).le) hw.2 hz₀.2
  have hA : G z.re z.im - G w.re w.im = -(z-w) := by
    dsimp [G]
    rw [Complex.re_add_im, Complex.re_add_im, heq]
    ring
  have hB := norm_sub_le (G z.re z.im - G w.re z.im) (G w.re w.im - G w.re z.im)
  rw [sub_sub_sub_cancel_right, hA, norm_neg, norm_sub_rev (G w.re w.im)] at hB
  have hR : ‖z.re-w.re‖ ≤ ‖z-w‖ := Complex.abs_re_le_norm (z-w)
  have hI : ‖z.im-w.im‖ ≤ ‖z-w‖ := Complex.abs_im_le_norm (z-w)
  exact sub_eq_zero.mp (norm_eq_zero.mp (show ‖z-w‖ = 0 by linarith [norm_nonneg (z-w)]))

set_option maxHeartbeats 1800000 in
theorem fibonacci_edgeExample : Specs.YeChenExp.CEdgeExample.fibonacci_edgeExample_type := by
  intro U k e hkTop hkOdd hePos heZero
  let r : ℕ → ℝ := fun n => golden^k n
  let p : ℕ → ℕ := fun n => Nat.fib (k n)
  let q : ℕ → ℕ := fun n => Nat.fib (k n+1)
  have hData' := fibonacci_returnData U k e hkTop hkOdd hePos heZero
  change ReturnData U.1
    (fun z => Complex.exp ((2*Real.pi*golden : ℝ)*Complex.I)*z) univ
    (fun n z => Complex.exp ((2*Real.pi*r n : ℝ)*quadratic (e n) z))
    p q 1 golden at hData'
  have hrot : goldenRotation =
      (fun z => Complex.exp ((2*Real.pi*golden : ℝ)*Complex.I)*z) := by
    funext z
    change Complex.exp (tau * (golden : ℂ) * Complex.I) * z = _
    simp only [tau, Complex.ofReal_mul]
  have hchart : (fun n => modelChart (r n) (e n)) =
      (fun n z => Complex.exp ((2*Real.pi*r n : ℝ)*quadratic (e n) z)) := by
    funext n z
    simp only [modelChart, tau, Complex.ofReal_mul, mul_assoc]
  rw [← hrot, ← hchart] at hData'
  obtain ⟨A, B, hNear, hGlue⟩ := annulusSlices hData'
    (show IsAnnulusInterval univ 0 1 from ⟨zero_le_one, subset_univ _⟩)
  let d := min golden (1-golden)/2
  have hd : 0 < d := half_pos (lt_min golden_bounds.1 (sub_pos.mpr golden_bounds.2))
  have hdθ : 2*d ≤ golden := by dsimp [d]; linarith [min_le_left golden (1-golden)]
  have hdθ' : 2*d ≤ 1-golden := by dsimp [d]; linarith [min_le_right golden (1-golden)]
  have hsmall := heZero.eventually_lt_const (lt_min (by norm_num : (0:ℝ) < 1/16)
    (lt_min golden_bounds.1 (div_pos (sq_pos_of_pos hd) (by norm_num : (0:ℝ) < 16))))
  have hChartInj := hData'.2.2.2.2.2.2.2.2.1 (-1) 2 (-1) 2 (fun _ _ => mem_univ _)
  refine ⟨A,B, ?_⟩
  filter_upwards [hkOdd, hePos, hsmall, hNear (1/4) (by norm_num), hGlue,
    hData'.2.2.2.2.2.2.2.1, hChartInj] with n hOdd he hsmall hNear hGlue hPos hChartInj
  change Specs.YeChenExp.CEdgeExample.EdgeExampleAt golden (2*Real.pi*r n) (e n)
    (fun z => Complex.exp ((2*Real.pi*golden : ℝ)*Complex.I)*z)
    (fun z => Complex.exp ((2*Real.pi*r n : ℝ)*quadratic (e n) z)) (p n) (q n) (A n) (B n)
  rw [← hrot, ← congrFun hchart n]
  let H := returnHeight (p n) (q n) 1 golden
  let Φ := annulusPhi (goldenRotation) (modelChart (r n) (e n)) (A n) (B n) (p n) (q n) 1 golden
  let Z := annulusSliceCoordinate (goldenRotation) (modelChart (r n) (e n)) (A n) (B n)
    (p n) (q n) 1 golden
  let C := annulusTransition (goldenRotation) (modelChart (r n) (e n)) (A n) (B n) (p n) (q n)
  let E := annulusSliceHeight (p n) (q n) 1 golden
  let F := annulusBaseHeight (p n) (q n) 1 golden
  let P := quadratic (e n)
  let s := 2*Real.pi*r n
  let x := 1-e n^2
  have he' := (lt_min_iff.mp hsmall).1
  have heθ := (lt_min_iff.mp (lt_min_iff.mp hsmall).2).1
  have hed := (lt_min_iff.mp (lt_min_iff.mp hsmall).2).2
  obtain ⟨hg, hperiod⟩ := edge_period hOdd
  have hp : 0 < p n := hPos.1
  have hq : 0 < q n := hPos.2
  have hr : 0 < r n := pow_pos golden_bounds.1 _
  have hr' : r n < 1 := pow_lt_one₀ golden_bounds.1.le golden_bounds.2 (by obtain ⟨j,hj⟩ := hOdd; omega)
  have hs : 0 < s := by dsimp [s]; positivity
  have hSH : s*H = 2*Real.pi := by
    dsimp [s,H,r,p,q]
    rw [mul_assoc, hperiod, mul_one]
  have hx : x ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨?_, ?_⟩ <;> dsimp [x]
    · nlinarith [mul_pos he (show 0 < 1-e n by linarith)]
    · linarith [sq_pos_of_pos he]
  have hE (j : ℤ) : golden ≤ E j ∧ E j ≤ 1 := by
    dsimp [E, annulusSliceHeight, Specs.YeChenExp.CAnnulusDef.annulusSliceHeight]
    split
    · exact ⟨golden_bounds.2.le, le_rfl⟩
    · exact ⟨le_rfl, golden_bounds.2.le⟩
  have hEpos (j : ℤ) : 0 < E j := golden_bounds.1.trans_le (hE j).1
  have hF0 : F 0 = 0 := annulusBaseHeight_zero ..
  have ht0 : annulusTime (p n) (q n) 0 = 0 := by
    simp [annulusTime, Specs.YeChenExp.CAnnulusDef.annulusTime]
  have hE0 : E 0 = 1 := by simp [E, annulusSliceHeight, Specs.YeChenExp.CAnnulusDef.annulusSliceHeight, ht0, hq]
  have hZ (j : ℤ) (X v : ℝ) :
      Z j X v = (X : ℂ) + ((v/E j : ℝ) : ℂ)*(C j X - (X : ℂ)) := rfl
  have hz0 (j : ℤ) (X : ℝ) : Z j X 0 = (X : ℂ) := by simp [hZ]
  have hz1 (j : ℤ) (X : ℝ) : Z j X (E j) = C j X := by
    rw [hZ, div_self (hEpos j).ne', Complex.ofReal_one, one_mul, add_sub_cancel]
  have hΦ (j : ℤ) (X : ℝ) (hX : X ∈ Icc 0 1) (v : ℝ) (hv : v ∈ Icc 0 (E j)) :
      Φ X (↑(F j+v)) =
        (goldenRotation)^[(annulusTime (p n) (q n) j)] (modelChart (r n) (e n) (Z j X v)) :=
    (hGlue.2 j X hX).1 v hv
  have hstep (j : ℤ) : F (j+1) = F j+E j := by
    linarith [annulusBaseHeight_succ (p n) (q n) 1 golden j]
  have hD (j : ℤ) (X : ℝ) (hX : X ∈ Icc 0 1) :
      ‖C j X - (X : ℂ) - (E j : ℂ)*Complex.I‖ < 1/4 := by
    have h := (hNear j X hX (E j) ⟨(hEpos j).le, le_rfl⟩).1
    change ‖Z j X (E j) - _‖ < _ at h
    rw [hz1] at h
    convert h using 2; ring
  have hend (j : ℤ) (X : ℝ) (hX : X ∈ Icc 0 1) :
      P ((X : ℂ)+(C j X - (X : ℂ))) = P X + (E j : ℂ)*Complex.I := by
    obtain ⟨m,hm⟩ := edge_step hOdd rfl rfl hp hq j
    have hl := hΦ j X hX (E j) ⟨(hEpos j).le, le_rfl⟩
    have hu := hΦ (j+1) X hX 0 ⟨le_rfl, (hEpos _).le⟩
    rw [hz1] at hl
    rw [hz0, add_zero, hstep] at hu
    apply edge_end hr hr' he he' hX (hEpos j) (hE j).2 (hD j X hX) hm
    simpa using hl.symm.trans hu
  let ang := fun (j : ℤ) (X v : ℝ) => s*(F j+(P (Z j X v)).im)
  have hang (j : ℕ) (X : ℝ) (hX : X ∈ Icc 0 1) :
      StrictMonoOn (ang j X) (Icc 0 (E j)) ∧
      ang j X 0 = s*F j ∧ ang j X (E j) = s*F ((j : ℤ)+1) ∧
      ∀ v ∈ Icc 0 (E j), Φ X (↑(F j+v)) =
        Complex.exp (((s*(P (Z j X v)).re : ℝ) : ℂ) + (ang j X v : ℂ)*Complex.I) := by
    have hmono := edge_strict he (heθ.trans_le (hE j).1) (hEpos j) (hE j).2
      (hD j X hX) (hend j X hX)
    have hmem (v : ℝ) (hv : v ∈ Icc 0 (E j)) : v/E j ∈ Icc (0:ℝ) 1 :=
      ⟨div_nonneg hv.1 (hEpos j).le, (div_le_one (hEpos j)).mpr hv.2⟩
    have hpi : (P (X : ℂ)).im = 0 := by simp [P, quadratic, pow_two, Complex.mul_im]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro u hu v hv huv
      dsimp [ang]
      rw [hZ, hZ]
      exact mul_lt_mul_of_pos_left (add_lt_add_right
        (hmono (hmem u hu) (hmem v hv) ((div_lt_div_iff_of_pos_right (hEpos j)).mpr huv)) _) hs
    · simp [ang, hz0, hpi]
    · rw [hstep]
      have h := congrArg Complex.im (hend j X hX)
      simp [Complex.add_im, Complex.mul_im, hpi] at h
      simp [ang, hz1, h]
    · intro v hv
      rw [hΦ j X hX v hv]
      obtain ⟨m,hm⟩ := edge_phase hOdd rfl rfl hp hq j
      exact edge_exp_lift hm _
  obtain ⟨hH, hCells⟩ := height_cells_finite hp hq zero_lt_one golden_bounds.1
  have hFmono : StrictMono F := baseHeight_strictMono zero_lt_one golden_bounds.1
  have hL : F (returnSliceCount (p n) (q n) : ℕ) = H :=
    annulusBaseHeight_full hp hq 1 golden
  have hEmb : Topology.IsEmbedding (annulusCylinderMap Φ 0 1) := by
    let _ : Fact (0 < H) := ⟨hH⟩
    let _ : CompactSpace (Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
    apply (Continuous.isClosedEmbedding hGlue.1 ?_).isEmbedding
    intro a b heq
    obtain ⟨j,v,hj,hv,hay⟩ := hCells a.2
    obtain ⟨l,w,hl,hw,hby⟩ := hCells b.2
    change Φ a.1.val a.2 = Φ b.1.val b.2 at heq
    rw [← hay, ← hby] at heq
    have hv' := Ico_subset_Icc_self hv
    have hw' := Ico_subset_Icc_self hw
    have hAngBounds (j : ℕ) (X : ℝ) (hX : X ∈ Icc 0 1) (v : ℝ) (hv : v ∈ Ico 0 (E j)) :
        ang j X v ∈ Ico (s*F j) (s*F ((j : ℤ)+1)) := by
      obtain ⟨hm,h0,h1,_⟩ := hang j X hX
      rw [← h0, ← h1]
      exact ⟨hm.monotoneOn ⟨le_rfl,(hEpos j).le⟩ (Ico_subset_Icc_self hv) hv.1,
        hm (Ico_subset_Icc_self hv) ⟨(hEpos j).le,le_rfl⟩ hv.2⟩
    have hBounds (j : ℕ) (hj : j < returnSliceCount (p n) (q n))
        (X : ℝ) (hX : X ∈ Icc 0 1) (v : ℝ) (hv : v ∈ Ico 0 (E j)) :
        F j+(P (Z j X v)).im ∈ Ico 0 H := by
      have hh := hAngBounds j X hX v hv
      have hlower : 0 ≤ F j := hF0 ▸ hFmono.monotone (Int.natCast_nonneg j)
      have hupper : F ((j : ℤ)+1) ≤ H := by
        rw [← hL]
        apply hFmono.monotone
        exact_mod_cast (Nat.succ_le_of_lt hj)
      exact ⟨hlower.trans ((mul_le_mul_iff_of_pos_left hs).mp hh.1),
        ((mul_lt_mul_iff_of_pos_left hs).mp hh.2).trans_le hupper⟩
    have harg : ang j a.1.val v = ang l b.1.val w := by
      apply congrArg (s * ·)
      rw [(hang j _ a.1.2).2.2.2 v hv', (hang l _ b.1.2).2.2.2 w hw'] at heq
      exact edge_angle_eq hs hH hSH (hBounds j hj _ a.1.2 v hv) (hBounds l hl _ b.1.2 w hw) heq
    have hSame : j = l := by
      have h₁ := hAngBounds j _ a.1.2 v hv
      have h₂ := hAngBounds l _ b.1.2 w hw
      rcases lt_trichotomy j l with hh | hh | hh
      · have hle : F ((j : ℤ)+1) ≤ F l := hFmono.monotone (by exact_mod_cast (Nat.succ_le_of_lt hh))
        exact ((h₁.2.trans_le (mul_le_mul_of_nonneg_left hle hs.le)).trans_le h₂.1).ne harg |>.elim
      · exact hh
      · have hle : F ((l : ℤ)+1) ≤ F j := hFmono.monotone (by exact_mod_cast (Nat.succ_le_of_lt hh))
        exact ((h₂.2.trans_le (mul_le_mul_of_nonneg_left hle hs.le)).trans_le h₁.1).ne harg.symm |>.elim
    subst l
    let az : ℂ := ⟨a.1.val,v⟩
    let bz : ℂ := ⟨b.1.val,w⟩
    have hjInj := edge_slice_inj (Z := Z j) (h := E j)
      (fun X hX v hv => ⟨(hNear j X hX v hv).2.1,(hNear j X hX v hv).2.2.1⟩)
    have hrotInj : Injective goldenRotation := by
      rw [hrot]
      intro z w he
      exact mul_left_cancel₀ (Complex.exp_ne_zero _) he
    rw [hΦ j _ a.1.2 v hv', hΦ j _ b.1.2 w hw'] at heq
    have hm (X : ℝ) (hx : X ∈ Icc 0 1) (v : ℝ) (hv : v ∈ Icc 0 (E j)) :
        Z j X v ∈ returnRectangle (-1) 2 (-1) 2 := by
      have h := (hNear j X hx v hv).1
      have hr := abs_lt.mp ((Complex.abs_re_le_norm _).trans_lt h)
      have hi := abs_lt.mp ((Complex.abs_im_le_norm _).trans_lt h)
      simp [Complex.mul_re, Complex.mul_im] at hr hi
      exact ⟨⟨by linarith [hr.1,hx.1],by linarith [hr.2,hx.2]⟩,
        ⟨by linarith [hi.1,hv.1],by linarith [hi.2,hv.2,(hE j).2]⟩⟩
    obtain ⟨N, hN, hUniv⟩ := hChartInj
    have hcoords : az = bz := hjInj (show az ∈ returnRectangle 0 1 0 (E j) from ⟨a.1.2,hv'⟩)
      (show bz ∈ returnRectangle 0 1 0 (E j) from ⟨b.1.2,hw'⟩)
      (hUniv.2 (hN (hm _ a.1.2 v hv')) (hN (hm _ b.1.2 w hw'))
        ((hrotInj.iterate _) heq))
    exact Prod.ext (Subtype.ext (congrArg Complex.re hcoords))
      (hay.symm.trans ((congrArg (fun z : ℂ => (↑(F j+z.im) : AddCircle H)) hcoords).trans hby))
  have hSeam (X : ℝ) (hX : X ∈ Icc 0 1) : Φ X 0 = modelChart (r n) (e n) X := by
    simpa [hF0, ht0, hz0] using hΦ 0 X hX 0 ⟨le_rfl, (hEpos 0).le⟩
  have hSeamReal (X : ℝ) (hX : X ∈ Icc 0 1) :
      Φ X 0 = (Real.exp (s*(X+e n*X^2)) : ℂ) := by
    rw [hSeam X hX, Complex.ofReal_exp]
    unfold modelChart tau quadratic s
    push_cast
    congr 1
    ring
  have hRay (X : ℝ) (hX : X ∈ Icc 0 1) (y : AddCircle H) :
      (∃ R : ℝ, 0 < R ∧ Φ X y = (R : ℂ)) ↔ y = 0 := by
    constructor
    · rintro ⟨R,hR,heq⟩
      obtain ⟨j,v,hj,hv,rfl⟩ := hCells y
      obtain ⟨hm,h0,h1,hformula⟩ := hang j X hX
      have hv' : v ∈ Icc 0 (E j) := ⟨hv.1, hv.2.le⟩
      have h0v := hm.monotoneOn ⟨le_rfl, (hEpos j).le⟩ hv' hv.1
      have hv1 := hm hv' ⟨(hEpos j).le,le_rfl⟩ hv.2
      rw [h0] at h0v
      rw [h1] at hv1
      have hFnon : 0 ≤ F j := hF0 ▸ hFmono.monotone (Int.natCast_nonneg j)
      have hFle : F ((j : ℤ)+1) ≤ H := by
        rw [← hL]
        apply hFmono.monotone
        exact_mod_cast (Nat.succ_le_of_lt hj)
      have hlo : 0 ≤ F j+(P (Z j X v)).im := by
        apply nonneg_of_mul_nonneg_right _ hs
        exact (mul_nonneg hs.le hFnon).trans h0v
      have hhi : F j+(P (Z j X v)).im < H :=
        (mul_lt_mul_iff_of_pos_left hs).mp (hv1.trans_le (mul_le_mul_of_nonneg_left hFle hs.le))
      rw [hformula v hv'] at heq
      have hzero := edge_positive_phase hH hSH hs hlo hhi hR heq
      have hA : ang j X v = 0 := by simp [ang,hzero]
      have hj0 : j = 0 := by
        by_contra! h
        have hf := hFmono (show (0:ℤ) < j by omega)
        rw [hF0] at hf
        exact (mul_pos hs hf).not_ge (hA ▸ h0v)
      have hv0 : v = 0 := by
        by_contra! hn
        have hh := hm ⟨le_rfl,(hEpos j).le⟩ hv' (lt_of_le_of_ne hv.1 (Ne.symm hn))
        rw [h0, hA, hj0, Nat.cast_zero, hF0, mul_zero] at hh
        exact (lt_irrefl _ hh)
      simp [hj0,hv0]
    · rintro rfl
      exact ⟨_, Real.exp_pos _, hSeamReal X hX⟩
  refine ⟨hg,hx,hSH,hEmb,fun j _ X hX => hang j X hX,hRay,?_⟩
  have hd0 := hD 0 x (Ioo_subset_Icc_self hx)
  have hen0 := hend 0 x (Ioo_subset_Icc_self hx)
  rw [hE0, Complex.ofReal_one, one_mul] at hd0 hen0
  obtain ⟨t,ht,htθ,htIm,htRe⟩ := edge_overshoot hd hdθ hdθ' he he' hed hd0 hen0
  have hzt : Z 0 x t = (x : ℂ) + (t : ℂ)*(C 0 x - (x : ℂ)) := by simp [hZ,hE0]
  rw [← hzt] at htIm htRe
  refine ⟨t,ht,htθ,htIm,htRe,Real.exp (s*(P (Z 0 x t)).re),Real.exp_lt_exp.mpr
    (mul_lt_mul_of_pos_left htRe hs), ?_, ?_⟩
  · have h := hΦ 0 x (Ioo_subset_Icc_self hx) t (by rw [hE0]; exact Ioo_subset_Icc_self ht)
    simp only [hF0,zero_add,ht0,iterate_zero,id_eq] at h
    change goldenRotation^[q n] (Φ x (↑t : AddCircle H)) = _
    rw [h]
    refine (edge_exp_lift (B := -golden) (m := (p n : ℤ)) ?_ _).trans ?_
    · push_cast
      have hqf := (odd_fib_identities hOdd).2.1
      rw [pow_succ] at hqf
      change (q n : ℝ)*golden = r n * -golden + p n
      dsimp [p,q,r]
      linarith
    · rw [htIm,neg_add_cancel,mul_zero,Complex.ofReal_zero,zero_mul,add_zero,Complex.ofReal_exp]
  · rintro ⟨⟨X,y⟩, hy⟩
    change Φ X.val y = _ at hy
    have hY := (hRay X.val X.property y).mp ⟨_,Real.exp_pos _,hy⟩
    rw [hY,hSeamReal _ X.property] at hy
    have hEq := congrArg Complex.re hy
    simp only [Complex.ofReal_re] at hEq
    have hX := X.property
    have hXX : X.val + e n*X.val^2 ≤ 1+e n := by
      have hf := mul_nonneg (show 0 ≤ 1-X.val by linarith [hX.2])
        (show 0 ≤ 1+X.val by linarith [hX.1])
      nlinarith [mul_nonneg (show 0 ≤ 1-X.val^2 by nlinarith) he.le, hX.2]
    have htBad : X.val + e n*X.val^2 < (P (Z 0 x t)).re := by
      apply hXX.trans_lt
      simpa [P,quadratic,Complex.mul_re] using htRe
    exact (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left htBad hs)).ne hEq

end YeChenExp
