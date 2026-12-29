import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.D01_Q_GAMMA
import Mathlib.Analysis.SpecialFunctions.Log.Summable

open Filter Set Topology Real
namespace JointExpansions.AN14
noncomputable section

def qBracket := Specs.qBracket
def qGamma := Specs.qGamma

namespace QGamma
variable {q x : ℝ}

private def P (q x : ℝ) := ∏' j : ℕ, (1 - q ^ x * q ^ j)
private def L (q x : ℝ) (j : ℕ) := log (1 - q ^ x * q ^ j)

private lemma factor (hq : 0 < q) (h : q < 1) (hx : 0 < x) (j : ℕ) :
    0 < 1 - q ^ x * q ^ j := by
  rw [← Real.rpow_natCast, ← rpow_add hq]
  exact sub_pos.mpr (rpow_lt_one hq.le h (by positivity))

private lemma summ (hq : 0 < q) (h : q < 1) (x : ℝ) : Summable (L q x) := by
  unfold L
  simpa only [L, sub_eq_add_neg] using summable_log_one_add_of_summable
    (((summable_geometric_of_lt_one hq.le h).mul_left (q ^ x)).neg)

private lemma prod_eq (hq : 0 < q) (h : q < 1) (hx : 0 < x) :
    P q x = exp (∑' j, L q x j) :=
  (rexp_tsum_eq_tprod (factor hq h hx) (summ hq h x)).symm

private lemma pp (hq : 0 < q) (h : q < 1) (hx : 0 < x) : 0 < P q x :=
  (prod_eq hq h hx).symm ▸ exp_pos _

private lemma form (q x : ℝ) :
    qGamma q x = (1-q) ^ (1-x) * P q 1 / P q x := by
  simp only [qGamma, Specs.qGamma, P, rpow_one]

lemma pos (hq : 0 < q) (h : q < 1) (hx : 0 < x) : 0 < qGamma q x := by
  rw [form]
  exact div_pos (mul_pos (rpow_pos_of_pos (sub_pos.mpr h) _) (pp hq h one_pos)) (pp hq h hx)

lemma one (hq : 0 < q) (h : q < 1) : qGamma q 1 = 1 := by
  rw [form, sub_self, rpow_zero, one_mul, div_self (pp hq h one_pos).ne']

lemma step (hq : 0 < q) (h : q < 1) (hx : 0 < x) :
    qGamma q (x+1) = qBracket q x * qGamma q x := by
  have ht : (fun j : ℕ => 1 - q ^ x * q ^ (j+1)) =
      (fun j : ℕ => 1 - q ^ (x+1) * q ^ j) := by
    funext j
    rw [rpow_add hq, rpow_one, pow_succ', mul_assoc]
  have he : P q x = (1 - q ^ x) * P q (x+1) := by
    unfold P
    rw [tprod_eq_zero_mul' (f := fun j : ℕ => 1 - q ^ x * q ^ j)]
    · rw [pow_zero, mul_one, ht]
    · rw [ht]
      exact multipliable_of_summable_log (factor hq h (by positivity : 0 < x+1)) (summ hq h _)
  rw [form, form, he, show 1-(x+1) = (1-x)-1 by ring, rpow_sub (sub_pos.mpr h), rpow_one]
  unfold qBracket Specs.qBracket
  have ha := sub_pos.mpr (rpow_lt_one hq.le h hx)
  have hb := sub_pos.mpr h
  have hc := pp hq h (by positivity : 0 < x+1)
  field_simp

private lemma logform (hq : 0 < q) (h : q < 1) (hx : 0 < x) :
    log (qGamma q x) = (1-x) * log (1-q) + log (P q 1) - ∑' j, L q x j := by
  rw [form, log_div (mul_pos (rpow_pos_of_pos (sub_pos.mpr h) _) (pp hq h one_pos)).ne'
    (pp hq h hx).ne', log_mul (rpow_pos_of_pos (sub_pos.mpr h) _).ne' (pp hq h one_pos).ne',
    log_rpow (sub_pos.mpr h), prod_eq hq h hx, log_exp]

lemma convex (hq : 0 < q) (h : q < 1) : ConvexOn ℝ (Ioi 0) (log ∘ qGamma q) := by
  refine ⟨convex_Ioi _, ?_⟩
  intro x hx y hy a b ha hb hab
  have hz := (convex_Ioi (0 : ℝ) : Convex ℝ _ ) hx hy ha hb hab
  simp only [mem_Ioi, smul_eq_mul, Function.comp_apply] at hx hy hz ⊢
  rw [logform hq h hz, logform hq h hx, logform hq h hy]
  have hs : a * (∑' j, L q x j) + b * (∑' j, L q y j) ≤ ∑' j, L q (a*x+b*y) j := by
    have sx := summ hq h x
    have sy := summ hq h y
    rw [← sx.tsum_mul_left, ← sy.tsum_mul_left, ← (sx.mul_left a).tsum_add (sy.mul_left b)]
    refine ((sx.mul_left a).add (sy.mul_left b)).tsum_le_tsum ?_ (summ hq h _)
    intro j
    have hc := strictConcaveOn_log_Ioi.concaveOn.2 (factor hq h hx j) (factor hq h hy j) ha hb hab
    simp only [smul_eq_mul] at hc
    refine hc.trans (log_le_log ?_ ?_)
    · rcases ha.eq_or_lt with e|e
      · subst a
        simp only [zero_add] at hab
        subst b
        simpa using factor hq h hy j
      · exact add_pos_of_pos_of_nonneg (mul_pos e (factor hq h hx j))
          (mul_nonneg hb (factor hq h hy j).le)
    · have he := convexOn_exp.2 (mem_univ (log q*x)) (mem_univ (log q*y)) ha hb hab
      simp only [smul_eq_mul] at he
      simp only [rpow_def_of_pos hq]
      rw [show log q * (a*x+b*y) = a*(log q*x)+b*(log q*y) by ring]
      linarith [mul_le_mul_of_nonneg_right he (pow_nonneg hq.le j)]
  linarith [congrArg (fun t => t * (log (1-q) + log (P q 1))) hab]

private lemma bracket_lim (x : ℝ) : Tendsto (fun q => qBracket q x) (𝓝[<] 1) (𝓝 x) := by
  have hd := hasDerivAt_iff_tendsto_slope_left_right.mp
    (hasDerivAt_rpow_const (x := (1 : ℝ)) (p := x) (Or.inl one_ne_zero))
  simp only [one_rpow, mul_one] at hd
  apply hd.1.congr'
  filter_upwards with q
  rw [slope_def_field]
  simp only [one_rpow, qBracket, Specs.qBracket]
  rw [← neg_div_neg_eq, neg_sub, neg_sub]

private lemma near : ∀ᶠ q : ℝ in 𝓝[<] 1, 0 < q ∧ q < 1 :=
  (eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds one_pos)).and self_mem_nhdsWithin

private def F (q x : ℝ) := log (qGamma q x)
private def B (q x : ℝ) := log (qBracket q x)

private lemma recF (hq : 0 < q) (h : q < 1) (hx : 0 < x) :
    F q (x+1) = B q x + F q x := by
  have hp : 0 < qBracket q x :=
    div_pos (sub_pos.mpr (rpow_lt_one hq.le h hx)) (sub_pos.mpr h)
  unfold F B
  rw [step hq h hx, log_mul hp.ne' (pos hq h hx).ne']

private lemma limB (hx : 0 < x) : Tendsto (fun q => B q x) (𝓝[<] 1) (𝓝 (log x)) :=
  (bracket_lim x).log hx.ne'

private lemma limNat (n : ℕ) :
    Tendsto (fun q => F q (↑n+1)) (𝓝[<] 1) (𝓝 (log n.factorial)) := by
  induction n with
  | zero =>
    apply tendsto_const_nhds.congr'
    filter_upwards [near] with q h
    simp [F, one h.1 h.2]
  | succ n ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, log_mul (by positivity) (by positivity), Nat.cast_succ]
    refine ((limB (by positivity : 0 < (n : ℝ)+1)).add ih).congr' ?_
    filter_upwards [near] with q h
    simp only [recF h.1 h.2 (by positivity : 0 < (n : ℝ)+1)]

private lemma limShift (hx : 0 < x) (n : ℕ) :
    Tendsto (fun q => F q (x+n) - F q x) (𝓝[<] 1)
      (𝓝 (∑ j ∈ Finset.range n, log (x+j))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    refine (ih.add (limB (by positivity : 0 < x+(n : ℝ)))).congr' ?_
    filter_upwards [near] with q h
    rw [Nat.cast_succ, ← add_assoc, recF h.1 h.2 (by positivity : 0 < x+(n : ℝ))]
    ring

open Real.BohrMollerup

private def bound (x : ℝ) (n : ℕ) (u q : ℝ) :=
  x * B q u + F q (↑n+1) - (F q (x+↑(n+1 : ℕ)) - F q x)

private lemma limBound (hx : 0 < x) (n : ℕ) {u : ℝ} (hu : 0 < u) :
    Tendsto (bound x n u) (𝓝[<] 1)
      (𝓝 (x * log u + log n.factorial - ∑ j ∈ Finset.range (n+1), log (x+j))) :=
  (((limB hu).const_mul x).add (limNat n)).sub (limShift hx (n+1))

private lemma squeeze (hx : 0 < x) (hx' : x ≤ 1) (n : ℕ) (hn : 0 < (n : ℝ)) :
    ∀ᶠ q in 𝓝[<] 1, bound x n n q ≤ F q x ∧ F q x ≤ bound x n (↑n+1) q := by
  filter_upwards [near] with q hq
  have hc : ConvexOn ℝ (Ioi 0) (F q) := convex hq.1 hq.2
  have hn' : 0 < (n : ℝ)+1 := by positivity
  have hl := (convexOn_iff_slope_mono_adjacent.mp hc).2 hn
    (by positivity : 0 < x + ((n : ℝ)+1)) (by linarith : (n : ℝ) < n+1) (by linarith)
  rw [add_sub_cancel_right, add_sub_cancel_left, div_one, le_div_iff₀ hx] at hl
  have hu := hc.2 hn' (by positivity : 0 < (n : ℝ)+1+1) (sub_nonneg.mpr hx') hx.le
    (by ring : 1-x+x = 1)
  simp only [smul_eq_mul] at hu
  rw [show (1-x)*((n : ℝ)+1)+x*(n+1+1) = x+(n+1) by ring,
    recF hq.1 hq.2 hn'] at hu
  unfold bound
  rw [Nat.cast_succ]
  constructor
  · rw [recF hq.1 hq.2 hn] at hl ⊢
    linarith
  · linarith

private lemma limSmall (hx : 0 < x) (hx' : x ≤ 1) :
    Tendsto (fun q => qGamma q x) (𝓝[<] 1) (𝓝 (Gamma x)) := by
  suffices hl : Tendsto (fun q => F q x) (𝓝[<] 1) (𝓝 (log (Gamma x))) by
    have he := (Real.continuous_exp.tendsto _).comp hl
    rw [exp_log (Gamma_pos_of_pos hx)] at he
    refine he.congr' ?_
    filter_upwards [near] with q h
    exact exp_log (pos h.1 h.2 hx)
  have he := tendsto_log_gamma hx
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro a ha
    obtain ⟨n, han, hn⟩ := ((he.eventually (lt_mem_nhds ha)).and (eventually_gt_atTop 0)).exists
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    filter_upwards [(limBound hx n hn').eventually (lt_mem_nhds han),
      squeeze hx hx' n hn'] with q h hs
    exact lt_of_lt_of_le h hs.1
  · intro a ha
    have ht := he.add (tendsto_log_nat_add_one_sub_log.const_mul x)
    rw [mul_zero, add_zero] at ht
    obtain ⟨n, han, hn⟩ := ((ht.eventually (gt_mem_nhds ha)).and (eventually_gt_atTop 0)).exists
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have hu : x * log (↑n+1) + log n.factorial - (∑ j ∈ Finset.range (n+1), log (x+j)) < a := by
      change logGammaSeq x n + x * (log (↑n+1) - log ↑n) < a at han
      unfold logGammaSeq at han
      linarith
    filter_upwards [(limBound hx n (by positivity : 0 < (n : ℝ)+1)).eventually (gt_mem_nhds hu),
      squeeze hx hx' n hn'] with q h hs
    exact lt_of_le_of_lt hs.2 h

lemma limit (hx : 0 < x) : Tendsto (fun q => qGamma q x) (𝓝[<] 1) (𝓝 (Gamma x)) := by
  obtain ⟨n, hn⟩ := exists_nat_gt x
  induction n generalizing x with
  | zero => simp at hn; linarith
  | succ n ih =>
    by_cases h : x ≤ 1
    · exact limSmall hx h
    have hy : 0 < x-1 := by linarith
    rw [Nat.cast_succ] at hn
    have ht := (bracket_lim (x-1)).mul (ih hy (by linarith))
    rw [← Gamma_add_one hy.ne', sub_add_cancel] at ht
    refine ht.congr' ?_
    filter_upwards [near] with q hq
    simpa only [sub_add_cancel] using (step hq.1 hq.2 hy).symm

end QGamma

theorem positiveQGamma : Specs.positiveQGamma := by
  refine ⟨fun q hq h => ⟨fun _ hx => QGamma.pos hq h hx, QGamma.convex hq h,
    QGamma.one hq h, fun _ hx => QGamma.step hq h hx⟩, fun _ hx => QGamma.limit hx⟩

end
end JointExpansions.AN14
