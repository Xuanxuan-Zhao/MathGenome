import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.C02_CHEBYSHEV
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal

noncomputable section
namespace JointExpansions.AN13
open Polynomial Polynomial.Chebyshev
variable {K : Type*} [RCLike K] {m : ℕ}

private lemma evalRealT (x : ℝ) :
    (T K m).eval (x : K) = RCLike.ofReal ((T ℝ m).eval x) := by
  rw [← map_T (algebraMap ℝ K)]
  exact eval_map_apply (algebraMap ℝ K) x

private lemma rigid (p : K[X]) (hd : p.natDegree = m)
    (hc : p.leadingCoeff = 2^(m-1))
    (hb : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ‖p.eval (x : K)‖ ≤ 1) :
    p = T K m := by
  let q := ∑ i ∈ Finset.range (m+1), C (RCLike.re (p.coeff i)) * X^i
  have dq : q.degree ≤ m := by
    apply (degree_le_iff_coeff_zero _ _).2
    intro i hi
    have hi' : m < i := by exact_mod_cast hi
    simp [q, finsetSum_coeff, Nat.not_lt.mpr hi']
  have eq : ∀ x : ℝ, q.eval x = RCLike.re (p.eval (x : K)) := by
    intro x
    rw [eval_eq_sum_range (p := p), hd, map_sum]
    simp only [q, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, ← RCLike.ofReal_pow, RCLike.re_mul_ofReal]
  have et : q = T ℝ m := by
    apply (coeff_eq_iff_of_forall_abs_le_one dq (fun x hx => by
      rw [eq]; exact (RCLike.abs_re_le_norm _).trans (hb x hx))).mp
    have e : p.coeff m = (((2:ℝ)^(m-1)) : K) := by
      simpa [leadingCoeff, hd, RCLike.ofReal_ofNat] using hc
    simp [q, finsetSum_coeff, e]
  let v := fun i => (node m i : K)
  have card : ((Finset.range (m+1)).image v).card = m+1 := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    exact fun i hi j hj h => (strictAntiOn_node m).injOn hi hj (RCLike.ofReal_injective h)
  apply eq_of_degrees_lt_of_eval_finset_eq ((Finset.range (m+1)).image v)
  · rw [card]
    exact (degree_le_of_natDegree_le hd.le).trans_lt (by norm_cast; omega)
  · rw [card, degree_T, Int.natAbs_natCast]; norm_cast; omega
  intro z hz
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
  change p.eval (node m i : K) = _
  unfold v
  rw [evalRealT, ← et, eq]
  let w := p.eval (node m i : K)
  have re : RCLike.re w = (-1)^i := by
    rw [← eq, et, eval_T_real_node (Finset.mem_Iic.mpr (Finset.mem_range_succ_iff.mp hi))]
  have sq : RCLike.re w ^ 2 = 1 := by rw [re, ← pow_mul, mul_comm i, pow_mul]; simp
  have nw : ‖w‖ ≤ 1 := hb _ node_mem_Icc
  have im : RCLike.im w = 0 := by
    nlinarith [RCLike.norm_sq_eq_def (z := w), norm_nonneg w]
  simpa [im] using (RCLike.re_add_im w).symm

private lemma affineInfo (p : K[X]) (d u v : K) (hd : d ≠ 0) (hu : u ≠ 0) :
    let q := C d * p.comp (C u * X + C v)
    q.natDegree = p.natDegree ∧ q.leadingCoeff = d * (p.leadingCoeff * u^p.natDegree) := by
  dsimp only
  rw [natDegree_C_mul hd, natDegree_comp, natDegree_linear hu, mul_one,
    leadingCoeff_mul, leadingCoeff_C, leadingCoeff_comp (by rw [natDegree_linear hu]; decide),
    leadingCoeff_linear hu]
  exact ⟨rfl,rfl⟩

private lemma extremalOfRigid {a b r : ℝ} (p : K[X]) (hp : p.Monic) (hd : p.natDegree = m)
    (he : ‖intervalRestrict K a b p‖ = r)
    (uniq : ∀ q : K[X], q.Monic → q.natDegree = m → ‖intervalRestrict K a b q‖ ≤ r → q = p) :
    IsExtremalMonic a b m p r := by
  refine ⟨hp, hd, he, fun q hq dq => ⟨?_, fun h => uniq q hq dq h.le⟩⟩
  by_contra! h
  rw [uniq q hq dq h.le, he] at h
  exact lt_irrefl _ h

private lemma transfer (a b c h : ℝ) (hh : 0 < h) (ha : a = c - h) (hb : b = c + h)
    (m : ℕ) :
    let r := ((2 : ℝ) ^ (m - 1))⁻¹
    let p := C (r : K) * T K m
    IsExtremalMonic a b m
      (C ((h : K)^m) * p.comp (C ((h : K)⁻¹) * X + C (-(c : K) / (h : K)))) (h^m * r) := by
  intro r p
  let P := C ((h : K)^m) * p.comp (C ((h : K)⁻¹) * X + C (-(c : K) / (h : K)))
  have hn : (h : K) ≠ 0 := RCLike.ofReal_ne_zero.mpr hh.ne'
  have hr : 0 < r := by unfold r; positivity
  have rn : (r : K) ≠ 0 := RCLike.ofReal_ne_zero.mpr hr.ne'
  have dp : p.natDegree = m := by unfold p; rw [natDegree_C_mul rn, natDegree_T]; simp
  have lp : p.leadingCoeff = 1 := by
    unfold p
    rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_T]
    simp [r, RCLike.ofReal_ofNat]
  have ev (x : K) : P.eval ((h : K)*x + (c : K)) = (h : K)^m * ((r : K) * (T K m).eval x) := by
    simp only [P, p, eval_mul, eval_C, eval_comp, eval_add, eval_X]
    rw [show (h : K)⁻¹ * ((h : K)*x + (c : K)) + -(c : K) / (h : K) = x by field_simp; ring]
  have nv (x : ℝ) : ‖P.eval ((h*x+c : ℝ) : K)‖ = h^m * (r * |(T ℝ m).eval x|) := by
    rw [RCLike.ofReal_add, RCLike.ofReal_mul, ev, evalRealT, norm_mul, norm_pow,
      norm_mul, RCLike.norm_ofReal, RCLike.norm_ofReal, RCLike.norm_ofReal,
      abs_of_pos hh, abs_of_pos hr]
  obtain ⟨dP,lP⟩ := affineInfo p ((h : K)^m) _ (-(c : K) / (h : K))
    (pow_ne_zero _ hn) (inv_ne_zero hn)
  apply extremalOfRigid P _ (dP.trans dp)
  · apply le_antisymm
    · apply (ContinuousMap.norm_le _ (by positivity)).2
      intro y
      change ‖P.eval (y.val : K)‖ ≤ _
      let x := (y.val - c)/h
      have hx : x ∈ Set.Icc (-1 : ℝ) 1 := by
        constructor
        · apply (le_div_iff₀ hh).2; linarith [y.property.1]
        · apply (div_le_iff₀ hh).2; linarith [y.property.2]
      rw [show y.val = h*x+c by unfold x; field_simp; ring, nv]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hr.le
        (abs_eval_T_real_le_one _ (abs_le.mpr hx))) (by positivity)
    · let y : Set.Icc a b := ⟨h*1+c, by constructor <;> linarith⟩
      apply le_trans _ ((intervalRestrict K a b P).norm_coe_le_norm y)
      change _ ≤ ‖P.eval ((h*1+c : ℝ) : K)‖
      rw [nv]
      simp
  · intro q hq dq bq
    let s := h^m*r
    have hs : 0 < s := by unfold s; positivity
    have sn : (s : K) ≠ 0 := RCLike.ofReal_ne_zero.mpr hs.ne'
    let Q := C ((s : K)⁻¹) * q.comp (C (h : K) * X + C (c : K))
    obtain ⟨dQ,lQ⟩ := affineInfo q _ _ (c : K) (inv_ne_zero sn) hn
    have eQ (x : K) : Q.eval x = (s : K)⁻¹ * q.eval ((h : K)*x+(c : K)) := by
      simp [Q, eval_comp]
    have eq : Q = T K m := by
      apply rigid Q (dQ.trans dq)
      · rw [lQ, dq, hq.leadingCoeff]
        simp [s, r, RCLike.ofReal_ofNat, hn, mul_comm]
      intro x hx
      let y : Set.Icc a b := ⟨h*x+c, by
        constructor <;> nlinarith [hx.1,hx.2]⟩
      have bound := ((intervalRestrict K a b q).norm_coe_le_norm y).trans bq
      change ‖q.eval ((h*x+c : ℝ) : K)‖ ≤ s at bound
      rw [eQ, ← RCLike.ofReal_mul, ← RCLike.ofReal_add, norm_mul, norm_inv,
        RCLike.norm_ofReal, abs_of_pos hs, inv_mul_le_iff₀ hs, mul_one]
      exact bound
    apply Polynomial.funext
    intro z
    obtain ⟨x, rfl⟩ : ∃ x : K, z = (h : K)*x+(c : K) :=
      ⟨(z-c)/h, by field_simp; ring⟩
    rw [ev, ← eq, eQ, ← mul_assoc, ← RCLike.ofReal_pow, ← RCLike.ofReal_mul]
    change _ = (s : K) * ((s : K)⁻¹ * _)
    rw [mul_inv_cancel_left₀ sn]
  · change P.leadingCoeff = 1
    rw [lP, dp, lp, one_mul, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hn)]

private lemma rootsOver (m : ℕ) (z : K) :
    (T K m).IsRoot z ↔ ∃ j : ℕ, j < m ∧
    z = (Real.cos (((j : ℝ) + 1/2) * Real.pi / m) : K) := by
  have hc : (T ℝ m).roots.card = (T ℝ m).natDegree := by
    rw [roots_T_real, Finset.card_val, Finset.card_image_of_injOn,
      Finset.card_range, natDegree_T, Int.natAbs_natCast]
    exact (Finset.range m).nodup_map_iff_injOn.mp (roots_T_real_nodup m)
  have hm := roots_map_of_injective_of_card_eq_natDegree (f := algebraMap ℝ K)
    (algebraMap ℝ K).injective hc
  rw [map_T, roots_T_real] at hm
  rw [← mem_roots (T_ne_zero K m), ← hm, Multiset.mem_map]
  simp only [Finset.mem_val, Finset.mem_image, Finset.mem_range]
  have angle (i : ℕ) : (2 * (i : ℝ) + 1) * Real.pi / (2 * m) =
      ((i : ℝ) + 1/2) * Real.pi / m := by rw [div_mul_eq_div_div]; ring
  constructor
  · rintro ⟨x, ⟨i, hi, rfl⟩, rfl⟩
    exact ⟨i,hi,by rw [angle]⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨_, ⟨i, hi, rfl⟩, by rw [angle]⟩

theorem chebyshevMinimax : Expected.chebyshevMinimax := by
  intro K _ m _ r p
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro θ
    rw [evalRealT, T_real_cos, Int.cast_natCast]
  · simpa [p, r] using transfer (K := K) (-1) 1 0 1 one_pos (by norm_num) (by norm_num) m
  · intro z
    have hr : 0 < r := by unfold r; positivity
    have hn : (r : K) ≠ 0 := RCLike.ofReal_ne_zero.mpr hr.ne'
    rw [← rootsOver]
    simp [p, IsRoot, hn]
  · intro a b hab h c
    exact transfer a b c h (by unfold h; linarith) (by unfold c h; ring)
      (by unfold c h; ring) m

end JointExpansions.AN13
