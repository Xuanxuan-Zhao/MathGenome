import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.C05_TWO_LAYERS
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.C05_COMPARISON
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Batteries.Tactic.OpenPrivate

namespace JointExpansions.AN15
open Set Real
local notation "J" => Icc (0 : ℝ) 1
open private op_linear from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.C05_COMPARISON

private lemma op_add_layers (ε : ℝ) (q : ℝ → ℝ) {u v : ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u J) (hv : ContDiffOn ℝ 2 v J) (x) (hx : x ∈ J) :
    let L := scalarOp (ε^2) (fun _ => 0) (fun t => -q t)
    L (fun t => u t + v t) x = L u x + L v x := by
  simpa only [neg_one_mul, sub_neg_eq_add] using
    op_linear (ε^2) (fun _ => 0) (fun t => -q t) hu hv (-1) x hx

private lemma layer_calc (q d : ℝ → ℝ) (s g A ε : ℝ) (he : 0 < ε)
    (hs : s^2 = 1) (hd : ContDiffOn ℝ 2 d J)
    (dd : ∀ t ∈ J, HasDerivWithinAt d s J t) :
    let u := fun t => A * exp (-g * d t / ε)
    ContDiffOn ℝ 2 u J ∧ ∀ x ∈ J,
      scalarOp (ε^2) (fun _ => 0) (fun t => -q t) u x = (g^2 - q x) * u x := by
  intro u
  refine ⟨contDiffOn_const.mul (((contDiffOn_const.mul hd).div_const ε).exp), ?_⟩
  intro x hx
  let k := -g * s / ε
  have du (t) (ht : t ∈ J) : HasDerivWithinAt u (k * u t) J t := by
    convert ((((dd t ht).const_mul (-g)).div_const ε).exp.const_mul A) using 1
    unfold u k
    ring
  have ud := uniqueDiffOn_Icc (show (0 : ℝ) < 1 from zero_lt_one)
  have D (t) (ht : t ∈ J) := (du t ht).derivWithin (ud t ht)
  have DD := (((du x hx).const_mul k).congr_of_mem D hx).derivWithin (ud x hx)
  unfold scalarOp
  rw [DD, zero_mul, add_zero]
  have hk : ε^2 * k^2 = g^2 := by
    unfold k
    rw [div_pow, mul_pow, hs, neg_sq]
    field_simp
  linear_combination u x * hk

private lemma layer_decay {g ε : ℝ} (hg : 0 < g) (he : 0 < ε) (d : ℝ) :
    d * exp (-g * d / ε) ≤ (1/g) * ε := by
  rw [neg_mul, neg_div, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
  have h : g * d / ε ≤ exp (g * d / ε) := by linarith [add_one_le_exp (g*d/ε)]
  calc
    d = 1/g * ε * (g*d/ε) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

private lemma layer_bound {g ε K a d : ℝ} (hg : 0 < g) (he : 0 < ε)
    (hk : 0 ≤ K) (ha : |a| ≤ K * d) (A : ℝ) :
    |a * (A * exp (-g * d / ε))| ≤ (K * |A| * (1/g)) * ε := by
  rw [abs_mul, abs_mul, abs_of_pos (exp_pos _)]
  calc
    _ ≤ K * d * (|A| * exp (-g*d/ε)) := mul_le_mul_of_nonneg_right ha (by positivity)
    _ = K * |A| * (d * exp (-g*d/ε)) := by ring
    _ ≤ K * |A| * (1/g * ε) := mul_le_mul_of_nonneg_left (layer_decay hg he d) (by positivity)
    _ = _ := by ring

private lemma layer_tail {g ε : ℝ} (hg : 0 < g) (he : 0 < ε) (A : ℝ) :
    |A * exp (-g / ε)| ≤ |A| * (1/g) * ε := by
  simpa using layer_bound (a := 1) (K := 1) (d := 1) hg he zero_le_one (by simp) A

theorem twoLayers : TwoLayersSpec := by
  intro q f m α β hq hf hm hmin v
  have hp (x) (hx : x ∈ J) := hm.trans_le (hmin x hx)
  have hv : ContDiffOn ℝ 2 v J := hf.div hq (fun x hx => (hp x hx).ne')
  have red (x) (hx : x ∈ J) : q x * v x = f x :=
    mul_div_cancel₀ _ (hp x hx).ne'
  have cmp (ε : ℝ) (he : 0 < ε) := scalarComparison.2 (ε^2) (fun _ => 0)
    (fun x => -q x) (fun _ => 1) (by positivity) continuousOn_const hq.continuousOn.neg
    (fun x hx => neg_nonpos.mpr (hp x hx).le) contDiffOn_const (fun _ _ => zero_lt_one)
    (by intro x hx; simpa [scalarOp] using hp x hx)
  refine ⟨?_, ?_, ?_⟩
  · intro u
    exact ⟨fun h x hx => mul_left_cancel₀ (hp x hx).ne' ((h x hx).trans (red x hx).symm),
      fun h x hx => by rw [h hx, red x hx]⟩
  · intro ε he
    obtain ⟨y, hy, ey, h0, h1, _⟩ := (cmp ε he).1 _ hf.continuousOn.neg α β
    exact ⟨y, hy, ey, h0, h1⟩
  have h0 : (0 : ℝ) ∈ J := left_mem_Icc.mpr zero_le_one
  have h1 : (1 : ℝ) ∈ J := right_mem_Icc.mpr zero_le_one
  let g := √(q 0)
  let r := √(q 1)
  have hg : 0 < g := sqrt_pos.2 (hp 0 h0)
  have hr : 0 < r := sqrt_pos.2 (hp 1 h1)
  let A := α - v 0
  let B := β - v 1
  obtain ⟨K, hK⟩ := hq.exists_lipschitzOnWith (by norm_num) (convex_Icc _ _) isCompact_Icc
  have ud := uniqueDiffOn_Icc (show (0 : ℝ) < 1 from zero_lt_one)
  have dv : ContDiffOn ℝ 1 (derivWithin v J) J := hv.derivWithin ud (by norm_num)
  have ddv : ContDiffOn ℝ 0 (derivWithin (derivWithin v J) J) J :=
    dv.derivWithin ud (by norm_num)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn ddv.continuousOn
  let R := M + (K : ℝ) * |A| * (1/g) + (K : ℝ) * |B| * (1/r)
  let C := max (max 1 (R/m)) (max (|A| * (1/g)) (|B| * (1/r)))
  have cpos : 0 < C := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨C, cpos, ?_⟩
  intro ε he he1 y hy ey y0 y1 x hx
  let U := fun t => A * exp (-g * t / ε)
  let V := fun t => B * exp (-r * (1-t) / ε)
  obtain ⟨hu, eu⟩ := layer_calc q (fun t => t) 1 g A ε he (by norm_num)
    contDiffOn_id (fun t _ => hasDerivWithinAt_id t J)
  obtain ⟨hw, ew⟩ := layer_calc q (fun t => 1-t) (-1) r B ε he (by norm_num)
    (contDiffOn_const.sub contDiffOn_id)
    (fun t _ => (hasDerivWithinAt_id t J).const_sub 1)
  rw [abs_sub_comm]
  apply (cmp ε he).2 (fun t => -f t) y (fun t => v t + U t + V t) (fun _ => C*ε)
    hy ey ((hv.add hu).add hw) contDiffOn_const (fun _ _ => by positivity) _ _ _ x hx
  · intro t ht
    have l : |g^2 - q t| ≤ (K : ℝ) * t := by
      simpa [g, sq_sqrt (hp 0 h0).le, Real.dist_eq, abs_of_nonneg ht.1] using
        hK.dist_le_mul 0 h0 t ht
    have p : |r^2 - q t| ≤ (K : ℝ) * (1-t) := by
      simpa [r, sq_sqrt (hp 1 h1).le, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.2)] using
        hK.dist_le_mul 1 h1 t ht
    have b0 := layer_bound hg he K.coe_nonneg l A
    have b1 := layer_bound hr he K.coe_nonneg p B
    let z := ε^2 * derivWithin (derivWithin v J) J t
    have bz : |z| ≤ M*ε := by
      unfold z
      rw [abs_mul, abs_of_nonneg (sq_nonneg _), mul_comm M]
      exact mul_le_mul (pow_two ε ▸ (show ε * ε ≤ ε from mul_le_of_le_one_right he.le he1))
        (by simpa only [Real.norm_eq_abs] using hM t ht) (abs_nonneg _) he.le
    have rc : R ≤ C * m := (div_le_iff₀ hm).mp
      ((le_max_right _ _).trans (le_max_left _ _))
    have rc' := mul_le_mul_of_nonneg_right
      (rc.trans (mul_le_mul_of_nonneg_left (hmin t ht) cpos.le)) he.le
    rw [op_add_layers ε q (hv.add hu) hw t ht, op_add_layers ε q hv hu t ht, eu t ht, ew t ht]
    have constOp : -scalarOp (ε^2) (fun _ => 0) (fun t => -q t) (fun _ => C*ε) t = C*q t*ε := by
      simp [scalarOp]
      <;> ring
    rw [constOp]
    unfold scalarOp
    rw [zero_mul, add_zero, neg_mul (q t), red t ht]
    have tri := (abs_add_le (z + (g^2-q t)*U t) ((r^2-q t)*V t)).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add bz b0)) b1)
    unfold R at rc'
    unfold z U V at tri
    refine le_trans ?_ rc'
    rw [add_mul, add_mul]
    convert tri using 2
    congr 1
    ring
  · have tail := (layer_tail hr he B).trans (mul_le_mul_of_nonneg_right
      (show |B| * (1/r) ≤ C from (le_max_right _ _).trans (le_max_right _ _)) he.le)
    simp only [U, V, y0, A, mul_zero, zero_div, exp_zero, mul_one, sub_zero]
    convert tail using 2 <;> ring
  · have tail := (layer_tail hg he A).trans (mul_le_mul_of_nonneg_right
      (show |A| * (1/g) ≤ C from (le_max_left _ _).trans (le_max_right _ _)) he.le)
    simp only [U, V, y1, B, sub_self, mul_zero, zero_div, exp_zero, mul_one]
    convert tail using 2 <;> ring

end JointExpansions.AN15
