import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.D03_10
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.D03_06
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.D03_09
import Batteries.Tactic.OpenPrivate
open Filter Topology Set
open VariationalNotes.ConvexAnalysis.Specs
open Specs.FourVolumeAnalysis.AN09 (StrongSolution)
namespace FourVolumeAnalysis.AN09
noncomputable section
namespace AbsFlow
private def φ (x : ℝ) : WithTop ℝ := ↑|x|
private def B := hilbertSubdifferential φ
private def u (x t : ℝ) := Real.sign x * max (|x| - t) 0

private theorem proper : Proper φ := ⟨0, WithTop.coe_lt_top _⟩

private theorem convex : IsConvex φ := by
  intro p hp q hq a b ha hb _
  change (↑|p.1| : WithTop ℝ) ≤ ↑p.2 at hp
  change (↑|q.1| : WithTop ℝ) ≤ ↑q.2 at hq
  change (↑|a * p.1 + b * q.1| : WithTop ℝ) ≤ ↑(a * p.2 + b * q.2)
  simp only [WithTop.coe_le_coe] at hp hq ⊢
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  exact add_le_add (mul_le_mul_of_nonneg_left hp ha) (mul_le_mul_of_nonneg_left hq hb)

private theorem lsc : IsLowerSemicontinuous φ := by
  intro a
  simp only [φ, WithTop.coe_lt_coe]
  exact isOpen_lt continuous_const continuous_id.abs

private theorem maximal : MaximalMonotone B ∧ MAccretive B :=
  hilbertSubdifferential_maximal φ proper convex lsc

private theorem support (x a : ℝ) :
    a ∈ graphValue B x ↔ ∀ y : ℝ, |x| + a*(y-x) ≤ |y| := by
  rw [B, hilbertSubdifferential_value φ x (WithTop.coe_lt_top _)]
  simp only [mem_ofPred_eq, φ, Real.inner_apply, ← WithTop.coe_add, WithTop.coe_le_coe]

private theorem pos (x : ℝ) (hx : 0 < x) : graphValue B x = {1} := by
  ext a
  rw [support, mem_singleton_iff, abs_of_pos hx]
  constructor
  · intro h
    have h₀ := h 0
    have h₂ := h (x+x)
    rw [abs_zero] at h₀
    rw [abs_of_pos (add_pos hx hx)] at h₂
    apply mul_left_cancel₀ hx.ne'
    linarith
  · rintro rfl y
    linarith [le_abs_self y]

private theorem neg (x : ℝ) (hx : x < 0) : graphValue B x = {-1} := by
  ext a
  rw [support, mem_singleton_iff, abs_of_neg hx]
  constructor
  · intro h
    have h₀ := h 0
    have h₂ := h (x+x)
    rw [abs_zero] at h₀
    rw [abs_of_neg (add_neg hx hx)] at h₂
    apply mul_left_cancel₀ hx.ne
    linarith
  · rintro rfl y
    linarith [neg_le_abs y]

private theorem zero : graphValue B 0 = Icc (-1) 1 := by
  ext a
  rw [support, mem_Icc]
  simp only [abs_zero, sub_zero, zero_add]
  constructor
  · intro h
    have h₁ := h 1
    have h₂ := h (-1)
    norm_num at h₁ h₂
    constructor <;> linarith
  · rintro ⟨hl,hr⟩ y
    rcases le_total 0 y with h|h
    · simpa [abs_of_nonneg h] using mul_le_mul_of_nonneg_right hr h
    · rw [abs_of_nonpos h]
      nlinarith

private theorem domain (x : ℝ) : x ∈ graphDomain B := by
  change (graphValue B x).Nonempty
  rcases lt_trichotomy x 0 with h|h|h
  · rw [neg x h]
    exact singleton_nonempty _
  · rw [h, zero]
    exact ⟨0, by norm_num⟩
  · rw [pos x h]
    exact singleton_nonempty _

private theorem stopped (x t : ℝ) (ht : |x| ≤ t) : u x t = 0 := by
  simp [u, max_eq_right (sub_nonpos.mpr ht)]

private theorem resolve (h : ℝ) (hh : 0 < h) (z : ℝ) : resolvent B h z = u z h := by
  apply (resolvent_iff maximal.2 hh _ _).mpr
  rcases le_or_gt |z| h with hz|hz
  · rw [stopped z h hz]
    refine ⟨z/h, ?_, by rw [smul_eq_mul, zero_add, mul_div_cancel₀ _ hh.ne']⟩
    change z/h ∈ graphValue B 0
    rw [zero, mem_Icc, le_div_iff₀ hh, div_le_iff₀ hh]
    obtain ⟨hl,hr⟩ := abs_le.mp hz
    constructor <;> linarith
  · unfold u
    rw [max_eq_left (sub_nonneg.mpr hz.le)]
    rcases lt_or_ge z 0 with e|e
    · rw [Real.sign_of_neg e, abs_of_neg e, neg_one_mul]
      rw [abs_of_neg e] at hz
      refine ⟨-1, ?_, by rw [smul_eq_mul]; ring⟩
      change (-1:ℝ) ∈ graphValue B _
      rw [neg _ (by linarith)]
      exact rfl
    · rw [abs_of_nonneg e] at hz
      rw [Real.sign_of_pos (hh.trans hz), abs_of_nonneg e, one_mul]
      refine ⟨1, ?_, by rw [smul_eq_mul]; ring⟩
      change (1:ℝ) ∈ graphValue B _
      rw [pos _ (by linarith)]
      exact rfl

private theorem positiveSide {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    u x t = max (x-t) 0 := by
  rcases hx.eq_or_lt with e|e
  · subst x
    simp [u, ht]
  · simp [u, Real.sign_of_pos e, abs_of_pos e]

private theorem odd (x t : ℝ) : u (-x) t = -u x t := by
  simp [u, Real.sign_neg]

private theorem initial (x : ℝ) : u x 0 = x := by
  rcases le_total 0 x with hx|hx
  · simp [positiveSide hx le_rfl, max_eq_left hx]
  · have e := positiveSide (neg_nonneg.mpr hx) (le_refl (0:ℝ))
    simpa [odd, max_eq_left (neg_nonneg.mpr hx)] using e

private theorem composePos (x s t : ℝ) (hx : 0 ≤ x) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    u (u x s) t = u x (s+t) := by
  rw [positiveSide hx hs, positiveSide (le_max_right _ _) ht,
    positiveSide hx (add_nonneg hs ht)]
  rcases le_total 0 (x-s) with h|h
  · rw [max_eq_left h, sub_add_eq_sub_sub]
  · rw [max_eq_right h, max_eq_right (by linarith : 0-t ≤ 0),
      max_eq_right (by linarith : x-(s+t) ≤ 0)]

private theorem steps (x t : ℝ) (ht : 0 < t) (n : ℕ) (hn : 0 < n) :
    (resolvent B (t/n))^[n] x = u x t := by
  have iter (h : ℝ) (hh : 0 < h) (k : ℕ) :
      (resolvent B h)^[k] x = u x (k*h) := by
    induction k with
    | zero => simp [initial]
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, resolve h hh, Nat.cast_succ, add_mul, one_mul]
      have hk : 0 ≤ (k:ℝ)*h := by positivity
      rcases le_total 0 x with hx|hx
      · exact composePos x _ h hx hk hh.le
      · simpa only [odd, neg_inj] using composePos (-x) _ h (neg_nonneg.mpr hx) hk hh.le
  rw [iter _ (by positivity), mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]

private theorem limit (x t : ℝ) (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ => (resolvent B (t/n))^[n] x) atTop (𝓝 (u x t)) := by
  rcases ht.eq_or_lt with e|e
  · subst t
    obtain ⟨S,h₀,_,_,_,_,_,_,_,hl,_⟩ := crandall_liggett maximal.2
    have hx := subset_closure (domain x)
    rw [initial]
    simpa only [h₀ x hx] using hl x hx 0 le_rfl
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact (steps x t e n hn).symm

private theorem mild (x b : ℝ) (hb : 0 ≤ b) (ε : ℝ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p n, EulerPartition p n b → eulerMesh p n < δ →
      ∀ t ∈ Icc (0:ℝ) b, ‖eulerStep B x p n t - u x t‖ < ε ∧
        ‖eulerLinear B x p n t - u x t‖ < ε := by
  obtain ⟨S,_,_,_,_,_,_,paths,_,hl,_⟩ := crandall_liggett maximal.2
  have hx := subset_closure (domain x)
  obtain ⟨δ,hd,H⟩ := paths x hx b hb ε he
  refine ⟨δ,hd,?_⟩
  intro p n hp hn t ht
  rw [tendsto_nhds_unique (limit x t ht.1) (hl x hx t ht.1)]
  exact H p n hp hn t ht

open private orbit_strong from MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.D03_09

private theorem strong (x b : ℝ) (hb : 0 ≤ b) : StrongSolution B x b (u x) := by
  rcases hb.eq_or_lt with e|e
  · subst b
    refine ⟨initial x,.rfl,fun _ => 0,MeasureTheory.integrableOn_zero,?_,?_⟩
    · simp [initial]
    · simp
  apply orbit_strong maximal.1 (domain x) e
  intro ε he
  obtain ⟨δ,hd,H⟩ := mild x b e.le ε he
  exact ⟨δ,hd,fun p n hp hn t ht => (H p n hp hn t ht).1⟩

private theorem moving (x t : ℝ) (ht : t ≤ |x|) :
    u x t = Real.sign x * (|x| - t) := by
  rw [u, max_eq_left (sub_nonneg.mpr ht)]

private theorem slope (x t : ℝ) :
    HasDerivAt (fun s => Real.sign x * (|x| - s)) (-Real.sign x) t := by
  simpa using ((hasDerivAt_id' t).const_sub |x|).const_mul (Real.sign x)

private theorem beforeStop (x t : ℝ) (ht : t < |x|) :
    HasDerivAt (u x) (-Real.sign x) t := by
  apply (slope x t).congr_of_eventuallyEq
  filter_upwards [gt_mem_nhds ht] with s hs
  exact moving x s (le_of_lt hs)

private theorem afterStop (x t : ℝ) (ht : |x| < t) : HasDerivAt (u x) 0 t := by
  apply (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds ht] with s hs
  exact stopped x s (le_of_lt hs)

private theorem corner (x : ℝ) (hx : x ≠ 0) : ¬ DifferentiableAt ℝ (u x) |x| := by
  intro hd
  have hl : HasDerivWithinAt (u x) (-Real.sign x) (Iic |x|) |x| :=
    (slope x |x|).hasDerivWithinAt.congr (fun s hs => moving x s hs) (moving x _ le_rfl)
  have hr : HasDerivWithinAt (u x) 0 (Ici |x|) |x| :=
    (hasDerivAt_const |x| (0:ℝ)).hasDerivWithinAt.congr
      (fun s hs => stopped x s hs) (stopped x _ le_rfl)
  have l := uniqueDiffWithinAt_Iic |x|
  have r := uniqueDiffWithinAt_Ici |x|
  have h : -Real.sign x = 0 :=
    (hl.derivWithin l).symm.trans ((hd.hasDerivAt.hasDerivWithinAt.derivWithin l).trans
      ((hd.hasDerivAt.hasDerivWithinAt.derivWithin r).symm.trans (hr.derivWithin r)))
  exact hx (Real.sign_eq_zero_iff.mp (neg_eq_zero.mp h))

end AbsFlow
open AbsFlow

theorem absoluteValueFlow : Specs.FourVolumeAnalysis.AN09.absoluteValueFlowType :=
  ⟨proper, convex, lsc, pos, zero, neg, resolve, steps, limit, mild, strong,
    fun t => by simp, stopped, beforeStop, afterStop, corner⟩

end
end FourVolumeAnalysis.AN09
