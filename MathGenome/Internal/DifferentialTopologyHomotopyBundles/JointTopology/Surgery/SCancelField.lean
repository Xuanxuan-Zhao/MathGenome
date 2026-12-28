import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SCancelField
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SCancelModel
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
namespace JointTopology.SCancelField
open CancelData Filter Topology
open scoped ContDiff

private theorem max_neg (r : DRound.Rounding) (e : Width)
    {f g : ℝ → ℝ} {a b : ℝ} (hf : HasDerivAt f a 0) (hg : HasDerivAt g b 0)
    (ha : a < 0) (hb : b < 0) :
    ∃ c : ℝ, HasDerivAt (fun t => M r e (f t) (g t)) c 0 ∧ c < 0 := by
  let φ := (r e.val e.property).choose
  have hs := (r e.val e.property).choose_spec
  have hφ : HasDerivAt φ (deriv φ (f 0 - g 0)) (f 0 - g 0) :=
    (hs.1.differentiable (by simp) _).hasDerivAt
  refine ⟨_, ((hf.add hg).add (hφ.comp 0 (hf.sub hg))).div_const 2, ?_⟩
  let d := deriv φ (f 0 - g 0)
  have hd : |d| ≤ 1 := (hs.2.2.1 _).2.2.1
  change (a + b + d * (a - b)) / 2 < 0
  obtain ⟨hl, hu⟩ := abs_le.mp hd
  rcases le_total a b with h | h
  · nlinarith [mul_nonneg (show 0 ≤ d + 1 by linarith) (sub_nonneg.mpr h)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr h)]

variable {k q : ℕ} [NeZero k] [NeZero q]
variable (r : DRound.Rounding) (e e' : Width) (δ : Radius)

private theorem smoothY : ContDiff ℝ ∞ (Y (k := k) (q := q)) :=
  (contDiff_fst.norm_sq ℝ).add contDiff_snd.fst

private theorem smoothH : ContDiff ℝ ∞ (H (k := k) (q := q) r e) := by
  have hp : ContDiff ℝ ∞ (P (k := k) (q := q)) :=
    (contDiff_const.sub ((smoothY.sub contDiff_const).pow 2)).sub (contDiff_snd.snd.norm_sq ℝ)
  exact (r e.val e.property).choose_spec.2.2.2.1.comp (contDiff_snd.fst.neg.prodMk hp)

private theorem smoothInner :
    ContDiff ℝ ∞ (fun p : Point k q => M r e' (H r e p) (Q δ p)) := by
  have hq : ContDiff ℝ ∞ (Q (k := k) (q := q) δ) :=
    contDiff_const.sub (contDiff_snd.snd.norm_sq ℝ)
  exact (r e'.val e'.property).choose_spec.2.2.2.1.comp ((smoothH r e).prodMk hq)

private theorem lowerP (p : Point k q) : P p ≤ H r e p :=
  (le_max_right _ _).trans ((r e.val e.property).choose_spec.2.2.2.2 _ _).1

private theorem localInner (p : Point k q) (hy : Y p < 3) :
    level r e e' δ =ᶠ[𝓝 p] fun x => M r e' (H r e x) (Q δ x) := by
  filter_upwards [smoothY.continuous.continuousAt.eventually (gt_mem_nhds hy)] with x hx
  exact ite_eq_left (le_of_lt hx)

private theorem localOuter (he : e'.val < δ.val ^ 2) (p : Point k q) (hy : 3 ≤ Y p) :
    level r e e' δ =ᶠ[𝓝 p] H r e := by
  have ht : (5:ℝ)/2 < Y p := by linarith
  filter_upwards [smoothY.continuous.continuousAt.eventually (lt_mem_nhds ht)] with x hx
  change (5:ℝ)/2 < Y x at hx
  unfold level
  split
  · rename_i h
    have hgap : e'.val ≤ H r e x - Q δ x := by
      have hp := lowerP r e x
      unfold P at hp
      unfold Q
      nlinarith [δ.property.1, δ.property.2, mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hx.le)]
    exact (((r e'.val e'.property).choose_spec.2.2.2.2 _ _).2.2.1
      (hgap.trans (le_abs_self _))).trans (max_eq_left (by linarith [e'.property]))
  · rfl

private theorem radialSq {n : ℕ} (x : HandleData.V n) (a : ℝ) :
    HasDerivAt (fun t : ℝ => ‖x + t • a • x‖ ^ 2) (2 * a * ‖x‖ ^ 2) 0 := by
  have h := ((hasDerivAt_const (0 : ℝ) x).add
    ((hasDerivAt_id' (0 : ℝ)).smul_const (a • x))).norm_sq
  simpa only [Pi.add_apply, one_smul, zero_smul, zero_add, add_zero, real_inner_smul_right,
    real_inner_self_eq_norm_sq, mul_assoc] using h

variable (lam : ℝ) (p : Point k q)

private theorem heightD :
    HasDerivAt (fun t : ℝ => (p + t • V lam p).2.1) (p.2.1 + 1) 0 := by
  change HasDerivAt (fun t : ℝ => p.2.1 + t • (p.2.1 + 1)) _ _
  have h :=
    (hasDerivAt_const (0 : ℝ) p.2.1).add ((hasDerivAt_id' (0 : ℝ)).smul_const (p.2.1 + 1))
  rw [one_smul, zero_add] at h
  exact h

private theorem derivP :
    HasDerivAt (fun t : ℝ => P (p + t • V lam p))
      (-2 * (Y p - 3) * (Y p + 1) - 2 * lam * ‖p.2.2‖ ^ 2) 0 := by
  have hy : HasDerivAt (fun t : ℝ => Y (p + t • V lam p)) (Y p + 1) 0 := by
    have h := (radialSq p.1 (1/2)).add (heightD lam p)
    rw [show 2 * (1/2 : ℝ) * ‖p.1‖ ^ 2 + (p.2.1 + 1) = Y p + 1 by unfold Y; ring] at h
    exact h
  have h := (((hy.sub_const 3).pow 2).const_sub 1).sub (radialSq p.2.2 lam)
  convert h using 1
  · rfl
  · simp

private theorem derivQ :
    HasDerivAt (fun t : ℝ => Q δ (p + t • V lam p)) (-(2 * lam * ‖p.2.2‖ ^ 2)) 0 :=
  (radialSq p.2.2 lam).const_sub _

private theorem smoothLevel (he : e'.val < δ.val ^ 2) :
    ContDiff ℝ ∞ (level (k := k) (q := q) r e e' δ) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  rcases lt_or_ge (Y x) 3 with h | h
  · exact (smoothInner r e e' δ).contDiffAt.congr_of_eventuallyEq (localInner r e e' δ x h)
  · exact (smoothH r e).contDiffAt.congr_of_eventuallyEq (localOuter r e e' δ he x h)

private theorem onLevel (he : e'.val < δ.val ^ 2) (hl : 20 / δ.val ^ 2 ≤ lam)
    (hz : level r e e' δ p = 0) :
    (Y p ≤ 3 → δ.val ≤ ‖p.2.2‖) ∧
    fderiv ℝ (level r e e' δ) p (V lam p) < 0 := by
  have hl0 : 0 < lam := lt_of_lt_of_le (by have := δ.property.1; positivity) hl
  have hH : H r e p ≤ 0 := by
    rw [← hz]
    unfold level
    split
    · exact (le_max_left _ _).trans ((r e'.val e'.property).choose_spec.2.2.2.2 _ _).1
    · exact le_rfl
  have hh : -p.2.1 ≤ 0 :=
    ((le_max_left _ _).trans ((r e.val e.property).choose_spec.2.2.2.2 _ _).1).trans hH
  have hlabel (hy : Y p ≤ 3) : δ.val ^ 2 ≤ ‖p.2.2‖ ^ 2 := by
    have hQ : Q δ p ≤ 0 := by
      rw [← hz, level, ite_eq_left hy]
      exact (le_max_right _ _).trans ((r e'.val e'.property).choose_spec.2.2.2.2 _ _).1
    exact sub_nonpos.mp hQ
  refine ⟨fun hy => ?_, ?_⟩
  · nlinarith [hlabel hy, norm_nonneg p.2.2, δ.property.1]
  have hlarge (hy : Y p ≤ 3) : 20 ≤ lam * ‖p.2.2‖ ^ 2 :=
    ((div_le_iff₀ (pow_pos δ.property.1 2)).mp hl).trans
      (mul_le_mul_of_nonneg_left (hlabel hy) hl0.le)
  have hp : -2 * (Y p - 3) * (Y p + 1) - 2 * lam * ‖p.2.2‖ ^ 2 < 0 := by
    rcases le_or_gt (Y p) 3 with hy | hy
    · nlinarith [hlarge hy, sq_nonneg (Y p - 1)]
    · nlinarith [mul_nonneg hl0.le (sq_nonneg ‖p.2.2‖), sq_nonneg (Y p - 3)]
  obtain ⟨a, ha, han⟩ := max_neg r e (heightD lam p).neg (derivP lam p) (by linarith) hp
  have hd : HasDerivAt (fun t : ℝ => H r e (p + t • V lam p)) a 0 := ha
  rcases lt_or_ge (Y p) 3 with hy | hy
  · obtain ⟨b, hb, hbn⟩ := max_neg r e' hd (derivQ δ lam p) han (by linarith [hlarge hy.le])
    rw [(localInner r e e' δ p hy).fderiv_eq]
    have h := ((smoothInner (k := k) (q := q) r e e' δ).differentiable
      (by simp) p).hasFDerivAt.hasLineDerivAt (V lam p)
    unfold HasLineDerivAt at h
    exact (h.unique hb).trans_lt hbn
  · rw [(localOuter r e e' δ he p hy).fderiv_eq]
    have h := ((smoothH (k := k) (q := q) r e).differentiable
      (by simp) p).hasFDerivAt.hasLineDerivAt (V lam p)
    unfold HasLineDerivAt at h
    exact (h.unique hd).trans_lt han

/-- Outward transversality on the final boundary, including both seams
of the cancellation model (paper.tex 5032–5054). -/
theorem outward : FieldStatement := by
  intro k q _ _ r e e' δ he lam hl
  have hs := smoothLevel (k := k) (q := q) r e e' δ he
  have region : secondRegion (k := k) (q := q) r e e' δ =
      {x | 0 ≤ level r e e' δ x} := by
    ext x
    simp only [secondRegion, firstRegion, Set.mem_ofPred_eq, level]
    split <;> rfl
  refine ⟨?_, hs, fun x => ⟨?_, ?_, ?_, onLevel r e e' δ lam x he hl⟩⟩
  · unfold V
    fun_prop
  · rw [region]; rfl
  · change 0 ≤ x.2.1 → 1 ≤ x.2.1 + 1
    intro hx; linarith
  · rw [region]
    intro hx
    exact Eq.symm (frontier_le_subset_eq continuous_const hs.continuous hx)

end JointTopology.SCancelField
