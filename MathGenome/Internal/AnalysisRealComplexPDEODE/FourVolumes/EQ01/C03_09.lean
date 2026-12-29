import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.C03_09
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.GaussianUniqueness
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.FlatData
import Mathlib.Analysis.Calculus.SmoothSeries
import Batteries.Tactic.OpenPrivate

noncomputable section
open scoped ContDiff Topology
open Filter
namespace FourVolumes.EQ01.Tychonoff
open Spatial.Spec

private def B (C R : ℝ) (l p k : ℕ) :=
  C^(k+l) * ((k+l).factorial : ℝ)^(3/2 : ℝ) *
    (R^(2*k-p) / ((2*k-p).factorial : ℝ))

private lemma step (C R a b : ℝ) (_hc : 0 < C) (_hr : 1 ≤ R) (ha : 0 < a)
    (hab : a ≤ b+1) (h : (2*C*R^2)^2 ≤ a) :
    C * a^(3/2 : ℝ) * R^2 ≤ (1/2)*((b+2)*(b+1)) := by
  have hs : (a^(3/2 : ℝ))^2 = a^3 := by
    rw [← Real.rpow_mul_natCast ha.le]
    norm_num
  have hb : 0 < b+1 := ha.trans_le hab
  calc
    _ ≤ (1/2)*(a*a) := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow, mul_pow, hs]
      nlinarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ a^3 by positivity)]
    _ ≤ _ := by gcongr <;> linarith

private lemma sumB (C R : ℝ) (hc : 0 < C) (hr : 1 ≤ R) (l p : ℕ) :
    Summable (B C R l p) := by
  apply summable_of_ratio_norm_eventually_le (r := 1/2) (by norm_num)
  filter_upwards [eventually_ge_atTop (p+l), tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop ((2*C*R^2)^2))] with k hk hk'
  have hR : 0 < R := by linarith
  unfold B
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    show k+1+l = k+l+1 by omega, show 2*(k+1)-p = 2*k-p+1+1 by omega,
    Nat.factorial_succ (k+l), Nat.factorial_succ (2*k-p+1), Nat.factorial_succ (2*k-p)]
  push_cast
  rw [Real.mul_rpow (by positivity) (by positivity), pow_succ, pow_succ R, pow_succ R]
  have h := step C R (↑k+↑l+1) (↑(2*k-p : ℕ)) hc hr (by positivity)
    (by exact_mod_cast (show k+l+1 ≤ 2*k-p+1 by omega)) (by linarith)
  have h' := mul_le_mul_of_nonneg_right h (show 0 ≤ B C R l p k /
    ((↑(2*k-p : ℕ)+2)*(↑(2*k-p : ℕ)+1)) by unfold B; positivity)
  unfold B at h'
  convert h' using 1 <;> field_simp
  ring

theorem major (l p : ℕ) (R : ℝ) (hr : 1 ≤ R) :
    ∃ b : ℕ → ℝ, Summable b ∧ ∀ k (z : ℝ × ℝ), |z.2| ≤ R → |term l p k z| ≤ b k := by
  obtain ⟨C,hc,h⟩ := flatData_gevrey
  refine ⟨_, sumB C R hc hr l p, ?_⟩
  intro k z hz
  have hR : 0 < R := by linarith
  unfold term B
  split
  · rw [abs_mul, abs_div, abs_pow, abs_of_nonneg (show 0 ≤ ((2*k-p).factorial : ℝ) by positivity)]
    gcongr
    exact h _ _
  · rw [abs_zero]
    positivity

private def mon (p k : ℕ) (x : ℝ) :=
  if p ≤ 2*k then x^(2*k-p) / ((2*k-p).factorial : ℝ) else 0

private lemma monD (p k : ℕ) (x : ℝ) : HasDerivAt (mon p k) (mon (p+1) k x) x := by
  rw [show mon p k = fun y => mon p k y from rfl]
  by_cases h : p+1 ≤ 2*k
  · let m := 2*k-(p+1)
    have e : 2*k-p = m+1 := by unfold m; omega
    have d := (hasDerivAt_pow (m+1) x).div_const ((m+1).factorial : ℝ)
    simp only [mon, ite_eq_left h, ite_eq_left (show p ≤ 2*k by omega), e]
    convert d using 1
    change x^m / (m.factorial : ℝ) = _
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
    field_simp
  · by_cases h' : p ≤ 2*k
    · simpa [mon, h, h', show 2*k-p = 0 by omega] using hasDerivAt_const x (1 : ℝ)
    · simpa [mon, h, h'] using hasDerivAt_const x (0 : ℝ)

private abbrev A := ContinuousLinearMap.fst ℝ ℝ ℝ
private abbrev X := ContinuousLinearMap.snd ℝ ℝ ℝ

private lemma termD (l p k : ℕ) (z : ℝ × ℝ) :
    HasFDerivAt (term l p k) (term l (p+1) k z • X + term (l+1) p k z • A) z := by
  have eq (a b : ℕ) : term a b k =
      fun y => iteratedDeriv (k+a) flatData y.1 * mon b k y.2 := by
    ext y
    simp [term, mon, mul_ite]
  have d := ((flatData_smooth.differentiable_iteratedDeriv (k+l) (by exact_mod_cast (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top (k+l))))) z.1).hasDerivAt
  rw [← iteratedDeriv_succ] at d
  rw [eq, eq, eq, ← Nat.add_assoc]
  dsimp only
  rw [mul_comm (iteratedDeriv (k+l+1) _ _), mul_smul, mul_smul]
  exact (d.comp_hasFDerivAt z A.hasFDerivAt).mul ((monD p k z.2).comp_hasFDerivAt z X.hasFDerivAt)

private lemma sums (l p : ℕ) (z : ℝ × ℝ) : Summable fun k => term l p k z := by
  obtain ⟨b,hb,h⟩ := major l p (max 1 |z.2|) (le_max_left _ _)
  exact hb.of_norm_bounded (fun k => by rw [Real.norm_eq_abs]; exact h k z (le_max_right _ _))

lemma UD (l p : ℕ) (z : ℝ × ℝ) :
    HasFDerivAt (U l p) (U l (p+1) z • X + U (l+1) p z • A) z := by
  let R := ‖z‖+1
  have hr : 1 ≤ R := le_add_of_nonneg_left (norm_nonneg _)
  have hz : z ∈ Metric.ball (0 : ℝ × ℝ) R := by simp [Metric.mem_ball,R]
  obtain ⟨b,hb,h⟩ := major l (p+1) R hr
  obtain ⟨c,hc,g⟩ := major (l+1) p R hr
  have hd := hasFDerivAt_tsum_of_isPreconnected (hb.add hc) Metric.isOpen_ball
    (convex_ball (0 : ℝ × ℝ) R).isPreconnected (fun k y _ => termD l p k y)
    (by
      intro k y hy
      have hy' : |y.2| ≤ R := by
        rw [← Real.norm_eq_abs]
        exact (norm_snd_le y).trans (by simpa [Metric.mem_ball] using
          (Metric.mem_ball.mp hy).le)
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_of_le_one_right (abs_nonneg _) (ContinuousLinearMap.norm_snd_le ..)).trans (h k y hy')
      · rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_of_le_one_right (abs_nonneg _) (ContinuousLinearMap.norm_fst_le ..)).trans (g k y hy'))
    hz (sums l p z) hz
  rw [Summable.tsum_add ((sums l (p+1) z).smul_const X) ((sums (l+1) p z).smul_const A),
    (sums l (p+1) z).tsum_smul_const, (sums (l+1) p z).tsum_smul_const] at hd
  exact hd

lemma smooth (l p : ℕ) : ContDiff ℝ ∞ (U l p) := by
  have diff (a b : ℕ) : Differentiable ℝ (U a b) := fun z => (UD a b z).differentiableAt
  apply contDiff_infty.mpr
  intro n
  induction n generalizing l p with
  | zero => simpa using (diff l p).continuous
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨diff l p, by simp, ?_⟩
    rw [show fderiv ℝ (U l p) = fun z => U l (p+1) z • X + U (l+1) p z • A from
      funext fun z => (UD l p z).fderiv]
    exact ((ih l (p+1)).smul contDiff_const).add ((ih (l+1) p).smul contDiff_const)

lemma heat (z : ℝ × ℝ) : U 0 2 z = U 1 0 z := by
  unfold U
  rw [(sums 0 2 z).tsum_eq_zero_add, show term 0 2 0 z = 0 by simp [term], zero_add]
  apply tsum_congr
  intro k
  simp [term, show 2*(k+1)-2 = 2*k by omega, show 2 ≤ 2*(k+1) by omega]

variable {n : ℕ}

private def slice (i : Fin n) (t : ℝ) (p : ℕ) (x : Space n) := U 0 p (t, x i)

private lemma spaceD (i : Fin n) (t : ℝ) (p : ℕ) (x : Space n) :
    HasFDerivAt (slice i t p) (slice i t (p+1) x • EuclideanSpace.proj (𝕜 := ℝ) i) x := by
  have h := (UD 0 p (t,x i)).comp x
    ((hasFDerivAt_const (𝕜 := ℝ) t x).prodMk (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt)
  convert h using 1 <;> try rfl
  ext y
  simp [A,X,slice]

open private lap D e from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.GaussianUniqueness
open GaussianUniqueness

private lemma spaceLap (i : Fin n) (t : ℝ) (x : Space n) :
    laplacian (slice i t 0) x = U 1 0 (t,x i) := by
  have h (j : Fin n) (p : ℕ) : D j (slice i t p) =
      if i = j then slice i t (p+1) else 0 := by
    funext y
    unfold D
    rw [(spaceD i t p y).fderiv]
    by_cases hij : i = j <;> simp [e, EuclideanSpace.basisFun_apply, hij]
  rw [lap, Finset.sum_eq_single i]
  · rw [h, ite_eq_left rfl, h, ite_eq_left rfl]
    exact heat _
  · intro j _ hj
    rw [h, ite_eq_right (Ne.symm hj)]
    simp [D]
  · simp

theorem exampleAndUniqueness : result := by
  refine ⟨GaussianUniqueness.uniqueness, major, ?_⟩
  intro n hn
  let i : Fin n := ⟨0,hn⟩
  refine ⟨fun t => slice i t 0, fun _ _ => rfl, ?_, ?_, ?_, ?_⟩
  · exact (smooth 0 0).comp (contDiff_fst.prodMk
      ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd))
  · intro t x
    rw [spaceLap]
    have h := (UD 0 0 (t,x i)).comp_hasDerivAt t
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t (x i)))
    convert h using 1 <;> try rfl
    simp [A,X]
  · intro x
    simp [slice, U, term, flatData_flat _ 0 le_rfl]
  · intro t ht
    change 0 < U 0 0 (t,0)
    unfold U
    rw [(sums 0 0 (t,0)).tsum_eq_zero_add]
    simp [term, flatData, ht, Real.exp_pos]

end FourVolumes.EQ01.Tychonoff
