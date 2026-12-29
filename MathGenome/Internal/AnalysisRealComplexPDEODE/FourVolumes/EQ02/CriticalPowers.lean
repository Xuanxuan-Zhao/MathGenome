import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.CriticalPowers
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.D01_01
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.MeanInequalitiesPow

open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace FourVolumes.EQ02.CriticalPowers

private lemma clip (x y b : ℝ) (hb : 0 ≤ b) :
    |min (max x 0) b - min (max y 0) b| ≤ min |x-y| b := by
  rw [abs_le]
  constructor <;> grind [abs_le, le_abs_self, neg_le_abs]

private lemma diff {q t : ℝ} (hq : 0 ≤ q) (ht : 0 < t) (x y : ℝ) :
    |field q t x - field q t y| ≤ q / t * min |x-y| (t ^ q) := by
  unfold field
  rw [← mul_sub, abs_mul, abs_of_nonneg (div_nonneg hq ht.le)]
  exact mul_le_mul_of_nonneg_left (clip x y _ (Real.rpow_nonneg ht.le q)) (by positivity)

private lemma cont {q : ℝ} (hq : 1 < q) :
    ContinuousOn (Function.uncurry (field q)) (Ici 0 ×ˢ univ) := by
  have h : 0 < q := by linarith
  rintro ⟨t,x⟩ ht
  by_cases z : t = 0
  · subst t
    have H : Continuous (fun p : ℝ × ℝ => q * p.1 ^ (q-1)) :=
      continuous_const.mul (continuous_fst.rpow_const fun _ => .inr (by linarith))
    have L := H.continuousWithinAt (s := Ici 0 ×ˢ (univ : Set ℝ)) (x := (0,x))
    unfold ContinuousWithinAt at L ⊢
    rw [show Function.uncurry (field q) (0,x) = 0 by simp [Function.uncurry, field]]
    simp only [Real.zero_rpow (sub_pos.mpr hq).ne', mul_zero] at L
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds L ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with p hp
      have hp' : 0 ≤ p.1 := hp.1
      exact mul_nonneg (div_nonneg h.le hp')
        (le_min (le_max_right _ _) (Real.rpow_nonneg hp' _))
    · filter_upwards [self_mem_nhdsWithin] with p hp
      rcases (show 0 ≤ p.1 from hp.1).eq_or_lt with he | he
      · simp [Function.uncurry, field, ← he, Real.zero_rpow (sub_pos.mpr hq).ne']
      · unfold Function.uncurry field
        rw [Real.rpow_sub_one he.ne', ← mul_div_assoc, ← div_mul_eq_mul_div]
        exact mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
  · exact ((continuousAt_const.div continuousAt_fst z).mul
      ((continuous_snd.max continuous_const).min
        (continuous_fst.rpow_const fun _ => .inr h.le)).continuousAt).continuousWithinAt

theorem powers : Types.powers := by
  intro q hq
  have h : 0 < q := by linarith
  have hc := cont hq
  have sol : ∀ c ∈ Icc (0 : ℝ) 1, ClassicalIVP (Ici 0 ×ˢ univ) (field q) (Ici 0)
      (fun t => c * t ^ q) 0 0 := by
    intro c hcl
    have cy : Continuous (fun t : ℝ => c * t ^ q) :=
      continuous_const.mul (continuous_id.rpow_const fun _ => .inr h.le)
    refine ⟨⟨⟨ordConnected_Ici, 0, mem_Ici.mpr le_rfl, 1, mem_Ici.mpr zero_le_one, zero_ne_one⟩,
      fun t ht => ⟨ht, trivial⟩, cy.continuousOn,
      hc.comp (continuous_id.prodMk cy).continuousOn (fun t ht => ⟨ht,trivial⟩), ?_⟩,
      mem_Ici.mpr le_rfl, by simp [Real.zero_rpow h.ne']⟩
    intro t ht
    have ht' : 0 ≤ t := ht
    have H := (Real.hasDerivAt_rpow_const (x := t) (Or.inr hq.le)).const_mul c
    suffices field q t (c * t ^ q) = c * (q * t ^ (q-1)) by
      rw [this]
      exact H.hasDerivWithinAt
    rcases ht'.eq_or_lt with he | he
    · subst t
      simp [field, Real.zero_rpow (sub_pos.mpr hq).ne']
    have hn := Real.rpow_nonneg ht' q
    rw [field, max_eq_left (mul_nonneg hcl.1 hn),
      min_eq_left (mul_le_of_le_one_left hn hcl.2), Real.rpow_sub_one he.ne']
    ring
  refine ⟨by simp [field], hc, ?_, sol, _, _, sol 0 ⟨le_rfl,zero_le_one⟩,
    sol 1 ⟨zero_le_one,le_rfl⟩, ?_⟩
  · intro t ht x y
    rw [← div_mul_eq_mul_div]
    exact (diff h.le ht x y).trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity))
  · intro t ht
    simpa using (Real.rpow_pos_of_pos ht q).ne

theorem critical : Types.critical := by
  intro a ha ha'
  let p := 1 / (1-a)
  have hb := sub_pos.mpr ha'
  have hp : 1 < p := (lt_div_iff₀ hb).mpr (by linarith)
  refine ⟨hp, ?_⟩
  intro t ht x y
  have hp0 : 0 < p := by linarith
  let m := min |x-y| (t ^ p)
  have hm : 0 ≤ m := le_min (abs_nonneg _) (Real.rpow_nonneg ht.le _)
  have h1 : m ^ a ≤ |x-y| ^ a := Real.rpow_le_rpow hm (min_le_left _ _) ha.le
  have h2 : m ^ (1-a) ≤ t := by
    have H := Real.rpow_le_rpow hm (min_le_right |x-y| (t ^ p)) hb.le
    rwa [← Real.rpow_mul ht.le, show p * (1-a) = 1 from div_mul_cancel₀ _ hb.ne',
      Real.rpow_one] at H
  have hm' : m ≤ |x-y| ^ a * t := by
    have H := mul_le_mul h1 h2 (Real.rpow_nonneg hm _) (by positivity)
    rwa [← Real.rpow_add' hm (by linarith : a + (1-a) ≠ 0),
      show a + (1-a) = 1 by ring, Real.rpow_one] at H
  calc
    _ ≤ p / t * m := diff hp0.le ht x y
    _ ≤ p / t * (|x-y| ^ a * t) := mul_le_mul_of_nonneg_left hm' (by positivity)
    _ = p * |x-y| ^ a := by field_simp

private lemma oneSide {a : ℝ} (ha : 0 < a) (ha' : a < 1) (x y : ℝ) :
    (max x 0) ^ a - (max y 0) ^ a ≤ |x-y| ^ a := by
  have H : max x 0 ≤ |x-y| + max y 0 := by
    have := le_abs_self (x-y)
    grind [abs_nonneg]
  rw [sub_le_iff_le_add]
  exact (Real.rpow_le_rpow (le_max_right _ _) H ha.le).trans
    (Real.rpow_add_le_add_rpow (abs_nonneg _) (le_max_right _ _) ha.le ha'.le)

theorem waiting : Types.waiting := by
  intro a C ha ha' hC
  have contQ : Continuous (fun x : ℝ => C * (max x 0) ^ a) :=
    continuous_const.mul ((continuous_id.max continuous_const).rpow_const fun _ => .inr ha.le)
  refine ⟨contQ.comp continuous_snd, ?_, ?_⟩
  · intro t x y
    unfold autonomous
    rw [← mul_sub, abs_mul, abs_of_pos hC]
    apply mul_le_mul_of_nonneg_left _ hC.le
    rw [abs_le, neg_le_iff_add_nonneg]
    have H := oneSide ha ha' y x
    rw [abs_sub_comm y x] at H
    exact ⟨by linarith, oneSide ha ha' x y⟩
  intro T hT
  let Q := fun x : ℝ => C * (max x 0) ^ a
  have hz : Q 0 = 0 := by simp [Q, Real.zero_rpow ha.ne']
  have hp : ∀ u ∈ Ioc (0 : ℝ) 1, 0 < Q u := by
    intro u hu
    exact mul_pos hC (Real.rpow_pos_of_pos (lt_max_of_lt_left hu.1) _)
  have hi : IntegrableOn (fun u => (Q u)⁻¹) (Ioc 0 1) := by
    have H : IntervalIntegrable (fun u : ℝ => u ^ (-a)) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    refine ((H.smul C⁻¹).1).congr_fun ?_ measurableSet_Ioc
    intro u hu
    simp [Q, max_eq_left hu.1.le, Real.rpow_neg hu.1.le, mul_comm]
  obtain ⟨he,y,hy,hw,hy',_⟩ :=
    (Clock.clock zero_lt_one contQ.continuousOn hz hp 0).2 hi T hT
  refine ⟨_, he, ?_, y, ?_, hw, hy'⟩
  · have he' := hT.trans_lt he
    refine ⟨⟨⟨ordConnected_Iic, 0, mem_Iic.mpr he'.le, _, mem_Iic.mpr le_rfl, he'.ne⟩,
      fun _ _ => trivial, continuousOn_const, continuousOn_const, ?_⟩,
      mem_Iic.mpr he'.le, rfl⟩
    intro t _
    change HasDerivWithinAt _ (Q 0) _ _
    rw [hz]
    exact (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt
  · exact ⟨⟨hy.1.1, fun _ _ => trivial, hy.1.2.2⟩, hy.2⟩

end FourVolumes.EQ02.CriticalPowers
