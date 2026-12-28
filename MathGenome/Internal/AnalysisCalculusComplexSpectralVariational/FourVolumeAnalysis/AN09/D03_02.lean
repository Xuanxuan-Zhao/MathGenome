import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.ResolventRange
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.D03_02

noncomputable section
namespace FourVolumeAnalysis.AN09
universe u

abbrev yosida := @Specs.FourVolumeAnalysis.AN09.yosida

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {B : Set (X × X)}

theorem yosida_shift (hb : MAccretive B) {h : ℝ} (hh : 0 < h)
    {x a : X} (ha : (x,a) ∈ B) : yosida B h (x + h • a) = a := by
  change h⁻¹ • (x + h • a - resolvent B h (x + h • a)) = a
  rw [resolvent_shift hb hh ha, add_sub_cancel_left, inv_smul_smul₀ hh.ne']

theorem yosida_mem (hb : MAccretive B) {h : ℝ} (hh : 0 < h) (x : X) :
    (resolvent B h x, yosida B h x) ∈ B := by
  obtain ⟨a,ha,e⟩ := (resolvent_iff hb hh x _).mp rfl
  have eq : yosida B h x = a := by
    exact (congrArg (yosida B h) e).trans (yosida_shift hb hh ha)
  rwa [eq]

theorem norm_yosida_le (hb : MAccretive B) {h : ℝ} (hh : 0 < h)
    {x a : X} (ha : (x,a) ∈ B) : ‖yosida B h x‖ ≤ ‖a‖ := by
  unfold yosida Specs.FourVolumeAnalysis.AN09.yosida
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hh), norm_sub_rev,
    inv_mul_le_iff₀ hh]
  exact norm_resolvent_sub_le hb hh ha

private theorem resolvent_norm (hb : MAccretive B) {h : ℝ} (hh : 0 < h) (x y : X) :
    ‖resolvent B h x - resolvent B h y‖ ≤ ‖x-y‖ := by
  have hc : LipschitzWith 1 (resolvent B h) := resolvent_contraction hb hh
  simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using hc.dist_le_mul x y

theorem yosida_lipschitz (hb : MAccretive B) {h : ℝ} (hh : 0 < h) (x y : X) :
    ‖yosida B h x - yosida B h y‖ ≤ (2 / h) * ‖x - y‖ := by
  unfold yosida Specs.FourVolumeAnalysis.AN09.yosida
  rw [← smul_sub, sub_sub_sub_comm, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hh), div_eq_inv_mul, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr hh).le
  exact (norm_sub_le _ _).trans (by rw [two_mul]; exact add_le_add le_rfl (resolvent_norm hb hh x y))

private theorem weighted_shift (hb : MAccretive B) {h t : ℝ} (hh : 0 < h) (ht : 0 < t)
    {y a : X} (ha : (y,a) ∈ B) :
    y + h • a = (h+t)⁻¹ • (h • (y + (h+t) • a) +
      t • resolvent B (h+t) (y + (h+t) • a)) := by
  rw [resolvent_shift hb (add_pos hh ht) ha]
  apply smul_right_injective X (add_pos hh ht).ne'
  dsimp only
  rw [smul_inv_smul₀ (add_pos hh ht).ne']
  module

theorem yosida_inverse_iff (hb : MAccretive B) {h t : ℝ} (hh : 0 < h) (ht : 0 < t)
    (z x : X) : z = x + t • yosida B h x ↔
      x = (h+t)⁻¹ • (h • z + t • resolvent B (h+t) z) := by
  constructor
  · intro e
    subst z
    obtain ⟨a,ha,ex⟩ := (resolvent_iff hb hh x _).mp rfl
    generalize hy : resolvent B h x = y at ha ex
    subst x
    rw [yosida_shift hb hh ha, add_assoc, ← add_smul]
    exact weighted_shift hb hh ht ha
  · intro e
    subst x
    obtain ⟨a,ha,ez⟩ := (resolvent_iff hb (add_pos hh ht) z _).mp rfl
    generalize hy : resolvent B (h+t) z = y at ha ez
    subst z
    have hw := weighted_shift hb hh ht ha
    rw [hy] at hw
    rw [← hw, yosida_shift hb hh ha, add_assoc, add_smul]

private theorem inverse_norm (hb : MAccretive B) {h t : ℝ} (hh : 0 < h) (ht : 0 < t)
    (z w : X) :
    ‖(h+t)⁻¹ • (h • z + t • resolvent B (h+t) z) -
      (h+t)⁻¹ • (h • w + t • resolvent B (h+t) w)‖ ≤ ‖z-w‖ := by
  have hp := add_pos hh ht
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp),
    inv_mul_le_iff₀ hp, add_sub_add_comm, ← smul_sub, ← smul_sub, add_mul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hh, abs_of_pos ht]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (resolvent_norm hb hp z w) ht.le)

theorem yosida_mAccretive (hb : MAccretive B) {h : ℝ} (hh : 0 < h) :
    MAccretive {p : X × X | p.2 = yosida B h p.1} := by
  constructor
  · intro x a y b ha hc t ht
    change a = yosida B h x at ha
    change b = yosida B h y at hc
    subst a b
    have hd := inverse_norm hb hh ht (x + t • yosida B h x) (y + t • yosida B h y)
    rw [← (yosida_inverse_iff hb hh ht _ x).mp rfl,
      ← (yosida_inverse_iff hb hh ht _ y).mp rfl, add_sub_add_comm, ← smul_sub] at hd
    exact hd
  · intro t ht
    apply Set.eq_univ_of_forall
    intro z
    let x := (h+t)⁻¹ • (h • z + t • resolvent B (h+t) z)
    exact ⟨x, yosida B h x, rfl, (yosida_inverse_iff hb hh ht z x).mpr rfl⟩

end FourVolumeAnalysis.AN09
