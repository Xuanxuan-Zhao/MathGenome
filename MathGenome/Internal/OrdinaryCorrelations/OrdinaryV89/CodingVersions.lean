import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingVersions
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingRisk
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingDraws
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingInvariant
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Logic.Equiv.List
import Mathlib.Logic.Equiv.Option

open Filter MeasureTheory
open scoped BigOperators ENNReal

namespace OrdinaryV89.CodingVersions

open CodingModelSpec CodingObservableSpec CodingDrawsSpec CodingRiskSpec CodingVersionsSpec

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : PrefixModel Ω}

private theorem referenceProbability (P : PrefixModel Ω) :
    IsProbabilityMeasure (reference P) :=
  ⟨(CodingModel.reference_probability P.toPrefixData).measure_univ⟩

private theorem letter_memLp (O : Observable P) (j : ℤ) :
    MemLp (letter O j) 2 (reference P) := by
  letI : IsFiniteMeasure (reference P) := ⟨by
    rw [(referenceProbability P).measure_univ]
    exact ENNReal.one_lt_top⟩
  have hj := CodingObservable.letter_properties O j
  exact MemLp.of_bound hj.1.measurable'.aestronglyMeasurable 1
    (Eventually.of_forall fun y => by simpa only [Real.norm_eq_abs] using hj.2.2 y)

private theorem initial_le_finite (O : Observable P) (H : ℕ) (A : Finset ℤ) :
    initial P H ≤ finiteInformation O H A := le_sup_left

private theorem finiteInformation_mono (O : Observable P) (H : ℕ) {A B : Finset ℤ}
    (h : A ⊆ B) : finiteInformation O H A ≤ finiteInformation O H B := by
  apply sup_le_sup le_rfl
  apply iSup_le
  intro i
  exact le_iSup (fun k : B => MeasurableSpace.comap (letter O k.val) inferInstance)
    ⟨i.val, h i.property⟩

private theorem measurable_letter_finite (O : Observable P) (H : ℕ) {A : Finset ℤ}
    {j : ℤ} (hj : j ∈ A) : Measurable[finiteInformation O H A] (letter O j) := by
  apply Measurable.of_comap_le
  exact (le_iSup (fun k : A => MeasurableSpace.comap (letter O k.val) inferInstance)
    ⟨j, hj⟩).trans le_sup_right

private theorem integrable_square {m : MeasurableSpace Ω} {μ : @Measure Ω m} {f : Ω → ℝ}
    (hf : MemLp f 2 μ) : Integrable (fun x => f x ^ 2) μ := by
  simpa only [pow_two, Pi.mul_def] using hf.integrable_mul hf

/-- The conditional form of Pythagoras, allowing a second, coarser conditioning field. -/
private theorem conditional_pythagoras {m₀ m₁ m₂ : MeasurableSpace Ω}
    {μ : @Measure Ω m₀} [IsFiniteMeasure μ] (h₁₂ : m₁ ≤ m₂) (h₂ : m₂ ≤ m₀)
    {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hgm : StronglyMeasurable[m₂] g) (hgf : μ[f | m₂] =ᵐ[μ] g) :
    μ[(fun x => (f x - g x)^2) | m₁] =ᵐ[μ]
      μ[(fun x => f x ^ 2) | m₁] - μ[(fun x => g x ^ 2) | m₁] := by
  have hf₁ := hf.integrable (by norm_num)
  have hg₁ := hg.integrable (by norm_num)
  have hfg := hf.integrable_mul hg
  have hgg := hg.integrable_mul hg
  have hcross₂ : μ[f * g | m₂] =ᵐ[μ] g * g :=
    (condExp_mul_of_stronglyMeasurable_right hgm hfg hf₁).trans
      (hgf.mul EventuallyEq.rfl)
  have hcross₁ : μ[f * g | m₁] =ᵐ[μ] μ[g * g | m₁] :=
    (condExp_condExp_of_le h₁₂ h₂).symm.trans (condExp_congr_ae hcross₂)
  have heq : (fun x => (f x - g x)^2) =
      (fun x => f x ^ 2) - (2 : ℝ) • (f * g) + (g * g) := by
    ext x
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
    ring
  rw [heq]
  have ha := condExp_add ((integrable_square hf).sub (hfg.smul (2 : ℝ))) hgg m₁
  have hb := condExp_sub (integrable_square hf) (hfg.smul (2 : ℝ)) m₁
  have hc := condExp_smul (μ := μ) (2 : ℝ) (f * g) m₁
  filter_upwards [ha, hb, hc, hcross₁] with x ha hb hc hd
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at *
  rw [ha, hb, hc, hd]
  simp only [pow_two, ← Pi.mul_apply]
  ring

private theorem finiteRisk_formula (O : Observable P) (H : ℕ) (j : ℤ) (A : Finset ℤ) :
    finiteRisk O H j A =ᵐ[reference P]
      (reference P)[(fun x => letter O j x ^ 2) | initial P H] -
        (reference P)[(fun x => finitePrediction O H j A x ^ 2) | initial P H] := by
  letI : IsFiniteMeasure (reference P) := ⟨by
    rw [(referenceProbability P).measure_univ]
    exact ENNReal.one_lt_top⟩
  have hf := letter_memLp O j
  exact conditional_pythagoras (initial_le_finite O H A)
    (CodingRisk.finiteInformation_le_completed O H A) hf (hf.condExp (by norm_num))
    stronglyMeasurable_condExp EventuallyEq.rfl

private theorem condExp_square_le_one {m₀ m : MeasurableSpace Ω} {μ : @Measure Ω m₀}
    [IsFiniteMeasure μ] (hm : m ≤ m₀) {f : Ω → ℝ} (hf : MemLp f 2 μ)
    (hb : ∀ x, |f x| ≤ 1) : ∀ᵐ x ∂μ, μ[(fun y => f y ^ 2) | m] x ≤ 1 := by
  have hc : μ[(fun y => f y ^ 2) | m] ≤ᵐ[μ] μ[(fun _ => (1 : ℝ)) | m] :=
    condExp_mono (integrable_square hf) (integrable_const _) <|
      Eventually.of_forall fun x => by
        have hx := abs_le.mp (hb x)
        nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (by linarith : 0 ≤ 1 + f x)]
  rwa [condExp_const hm] at hc

private theorem finiteRisk_bounds (O : Observable P) (H : ℕ) (j : ℤ) (A : Finset ℤ) :
    ∀ᵐ y ∂reference P, finiteRisk O H j A y ∈ Set.Icc (0 : ℝ) 1 := by
  letI : IsFiniteMeasure (reference P) := ⟨by
    rw [(referenceProbability P).measure_univ]
    exact ENNReal.one_lt_top⟩
  have hnonneg (f : Ω → ℝ) : ∀ᵐ x ∂reference P,
      0 ≤ (reference P)[(fun y => f y ^ 2) | initial P H] x :=
    condExp_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
  have hle := condExp_square_le_one (CodingModel.information_le_completed P.toPrefixData H)
    (letter_memLp O j) (CodingObservable.letter_properties O j).2.2
  filter_upwards [hnonneg (fun x => letter O j x - finitePrediction O H j A x),
    hnonneg (finitePrediction O H j A), finiteRisk_formula O H j A, hle] with y h0 hp hr h1
  have hr' := Set.mem_setOf_eq.mp hr
  rw [Pi.sub_apply] at hr'
  exact ⟨h0, by linarith⟩

private theorem finiteRisk_zero (O : Observable P) (H : ℕ) (j : ℤ) (A : Finset ℤ)
    (hj : j ∈ A) : finiteRisk O H j A = 0 := by
  letI : IsFiniteMeasure (reference P) := ⟨by
    rw [(referenceProbability P).measure_univ]
    exact ENNReal.one_lt_top⟩
  have hp : finitePrediction O H j A = letter O j :=
    @condExp_of_stronglyMeasurable Ω ℝ (finiteInformation O H A)
      P.toPrefixData.completedSpace (reference P) _ _ (CodingRisk.finiteInformation_le_completed O H A) _ _
      (measurable_letter_finite O H hj).stronglyMeasurable
      ((letter_memLp O j).integrable (by norm_num))
  unfold finiteRisk
  rw [hp]
  simp only [sub_self, zero_pow (by decide : 2 ≠ 0)]
  exact condExp_zero

private theorem finiteRisk_drop (O : Observable P) (H : ℕ) (j : ℤ) {A B : Finset ℤ}
    (hAB : A ⊆ B) : ∀ᵐ y ∂reference P,
      finiteRisk O H j B y ≤ finiteRisk O H j A y ∧
      finiteRisk O H j A y - finiteRisk O H j B y = incrementEnergy O H j A B y := by
  letI : IsFiniteMeasure (reference P) := ⟨by
    rw [(referenceProbability P).measure_univ]
    exact ENNReal.one_lt_top⟩
  have hpA : MemLp (finitePrediction O H j A) 2 (reference P) :=
    (letter_memLp O j).condExp (by norm_num)
  have hpB : MemLp (finitePrediction O H j B) 2 (reference P) :=
    (letter_memLp O j).condExp (by norm_num)
  have he : incrementEnergy O H j A B =ᵐ[reference P]
      (reference P)[(fun x => finitePrediction O H j B x ^ 2) | initial P H] -
        (reference P)[(fun x => finitePrediction O H j A x ^ 2) | initial P H] :=
    conditional_pythagoras (initial_le_finite O H A)
      (CodingRisk.finiteInformation_le_completed O H A) hpB hpA stronglyMeasurable_condExp
      (condExp_condExp_of_le (finiteInformation_mono O H hAB)
        (CodingRisk.finiteInformation_le_completed O H B))
  have hn : 0 ≤ᵐ[reference P] incrementEnergy O H j A B :=
    condExp_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
  filter_upwards [finiteRisk_formula O H j A, finiteRisk_formula O H j B, he, hn]
    with y ha hb he hn
  have ha' := Set.mem_setOf_eq.mp ha
  have hb' := Set.mem_setOf_eq.mp hb
  have he' := Set.mem_setOf_eq.mp he
  rw [Pi.sub_apply] at ha' hb' he'
  constructor <;> linarith [show 0 ≤ incrementEnergy O H j A B y from hn]

private theorem revealed_antitone (P : PrefixModel Ω) (H : ℕ) (C₀ : ℝ)
    (w : Marks H C₀) (y : Ω) (ξ : ℝ) :
    Antitone (revealedIndices P H C₀ w y ξ) := by
  intro s t hst i hi
  simp only [revealedIndices, Finset.mem_filter] at hi ⊢
  exact ⟨hi.1, hst.trans hi.2⟩

private theorem score_mono_marks (P : PrefixModel Ω) (H : ℕ) (C₀ : ℝ)
    (y : Ω) (i : ℤ) : Monotone (fun w => positionScore P H C₀ w y i) := by
  classical
  intro w w' h
  unfold positionScore score
  apply Finset.sum_le_sum
  intro p hp
  split <;> simp_all only [add_le_add_iff_right, le_refl]
  exact h p

private theorem score_nonneg (P : PrefixModel Ω) (H : ℕ) (C₀ : ℝ)
    (w : Marks H C₀) (hw : ∀ p, 0 ≤ w p) (y : Ω) (i : ℤ) :
    0 ≤ positionScore P H C₀ w y i := by
  classical
  unfold positionScore score
  exact Finset.sum_nonneg fun p _ =>
    add_nonneg (by split <;> simp [hw]) (Nat.cast_nonneg _)

theorem riskComparisons : RiskComparisons := by
  intro Ω mΩ P O H
  have hb : ∀ᵐ y ∂reference P, ∀ j A, finiteRisk O H j A y ∈ Set.Icc (0 : ℝ) 1 := by
    exact ae_all_iff.mpr fun j => ae_all_iff.mpr fun A => finiteRisk_bounds O H j A
  have hd : ∀ᵐ y ∂reference P, ∀ j A B, A ⊆ B →
      finiteRisk O H j B y ≤ finiteRisk O H j A y ∧
      finiteRisk O H j A y - finiteRisk O H j B y = incrementEnergy O H j A B y := by
    refine ae_all_iff.mpr fun j => ae_all_iff.mpr fun A => ae_all_iff.mpr fun B => ?_
    by_cases h : A ⊆ B
    · simpa only [h, true_implies] using finiteRisk_drop O H j h
    · simp [h]
  change ∀ᵐ y ∂reference P, _
  filter_upwards [hb, hd] with y hb hd j
  refine ⟨hb j, fun A h => congrFun (finiteRisk_zero O H j A h) y, hd j, ?_, ?_⟩
  · intro n A hA
    have he : ∀ l, incrementEnergy O H j (A l) (A (l + 1)) y =
        finiteRisk O H j (A l) y - finiteRisk O H j (A (l + 1)) y :=
      fun l => (hd j _ _ (hA (Nat.le_succ l))).2.symm
    simp_rw [he]
    have hsum : ∑ l ∈ Finset.range n,
        (finiteRisk O H j (A l) y - finiteRisk O H j (A (l + 1)) y) =
        finiteRisk O H j (A 0) y - finiteRisk O H j (A n) y := by
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih]; ring
    rw [hsum]
    linarith [(hb j (A 0)).2, (hb j (A n)).1]
  · intro C₀ w w' ξ
    refine ⟨fun s t h => (hd j _ _ (revealed_antitone P H C₀ w y ξ h)).1, ?_, ?_⟩
    · intro h s
      apply (hd j _ _ ?_).1
      intro i hi
      simp only [revealedIndices, Finset.mem_filter] at hi ⊢
      exact ⟨hi.1, hi.2.trans (score_mono_marks P H C₀ y i h)⟩
    · rintro rfl hH hu hξ hw s hs
      apply congrFun (finiteRisk_zero O H 0 _ ?_) y
      exact Finset.mem_filter.mpr ⟨CodingRisk.zero_mem_window P H y ξ hH hu hξ,
        hs.trans (score_nonneg P H C₀ w hw y 0)⟩


private theorem sum_level_drops {α : Type*} [LinearOrder α] (S : Finset α)
    (F : Finset α → ℝ) :
    (∑ s ∈ S, (F (S.filter (s < ·)) - F (S.filter (s ≤ ·)))) = F ∅ - F S := by
  classical
  induction S using Finset.induction_on_max generalizing F with
  | empty => simp
  | insert a S h ih =>
    have ha : a ∉ S := fun hm => (lt_irrefl a) (h a hm)
    rw [Finset.sum_insert ha]
    have hgt : (insert a S).filter (a < ·) = ∅ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.notMem_empty, iff_false]
      rintro ⟨rfl | hx, hh⟩
      · exact lt_irrefl _ hh
      · exact (h x hx).not_gt hh
    have hge : (insert a S).filter (a ≤ ·) = {a} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨hx, hh⟩ => hx.resolve_right (fun hm => (h x hm).not_ge hh),
        fun hx => ⟨Or.inl hx, hx ▸ le_rfl⟩⟩
    rw [hgt, hge]
    have he : (∑ s ∈ S, (F ((insert a S).filter (s < ·)) -
        F ((insert a S).filter (s ≤ ·)))) =
        F {a} - F (insert a S) := by
      have hih := ih (fun U => F (insert a U))
      change _ = F {a} - F (insert a S) at hih
      rw [← hih]
      apply Finset.sum_congr rfl
      intro s hs
      simp [Finset.filter_insert, h s hs, (h s hs).le]
    rw [he]
    ring

private theorem sum_below_drops {α : Type*} [LinearOrder α] (S : Finset α)
    (F : Finset α → ℝ) (t : α) :
    (∑ s ∈ S.filter (· < t), (F (S.filter (s < ·)) - F (S.filter (s ≤ ·)))) =
      F (S.filter (t ≤ ·)) - F S := by
  classical
  let L := S.filter (· < t)
  let U := S.filter (t ≤ ·)
  have hLU : U ∪ L = S := by
    ext x
    by_cases hx : t ≤ x
    · simp [L, U, hx]
    · simp [L, U, hx, lt_of_not_ge hx]
  have h := sum_level_drops L (fun A => F (U ∪ A))
  simp only [Finset.union_empty, hLU] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro s hs
  have hst : s < t := (Finset.mem_filter.mp hs).2
  have haux (r : α → Prop) [DecidablePred r] (hr : ∀ x, t ≤ x → r x) :
      S.filter r = U ∪ L.filter r := by
    ext x
    by_cases hx : t ≤ x
    · simp [U, L, hx, hr x hx, not_lt_of_ge hx]
    · simp [U, L, hx, lt_of_not_ge hx, and_assoc]
  rw [haux _ (fun _ hx => hst.trans_le hx), haux _ (fun _ hx => hst.le.trans hx)]

private theorem integral_step (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (∫ x in (0 : ℝ)..b, if a < x then c else 0) = c * max (b - a) 0 := by
  classical
  rw [intervalIntegral.integral_of_le hb]
  change (∫ x in Set.Ioc (0 : ℝ) b, (Set.Ioi a).indicator (fun _ : ℝ => c) x) = _
  rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi]
  have he : Set.Ioi a ∩ Set.Ioc 0 b = Set.Ioc a b := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioc]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, ha.trans_lt h.1, h.2⟩⟩
  rw [he]
  simp [integral_const, Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal',
    smul_eq_mul, mul_comm]

theorem groupDrops : GroupDrops := by
  intro Ω mΩ P O H
  classical
  filter_upwards [riskComparisons O H] with y hy C₀ w ξ
  let W := window P H y ξ
  let f := positionScore P H C₀ w y
  let S := scoreLevels P H C₀ w y ξ
  let F (j : ℤ) (L : Finset ℝ) := finiteRisk O H j (W.filter fun i => f i ∈ L) y
  have hS : S = W.image f := rfl
  have hfilter (R : ℝ → Prop) [DecidablePred R] :
      W.filter (fun i => f i ∈ S.filter R) = W.filter (fun i => R (f i)) := by
    ext i
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h =>
      ⟨h.1, hS ▸ Finset.mem_image_of_mem f h.1, h.2⟩⟩
  have hF (j : ℤ) : F j S = finiteRisk O H j W y := by
    unfold F
    congr 1
    ext i
    exact ⟨fun h => (Finset.mem_filter.mp h).1,
      fun h => Finset.mem_filter.mpr ⟨h, hS ▸ Finset.mem_image_of_mem f h⟩⟩
  have hdrop (j : ℤ) (s : ℝ) : riskDrop O H C₀ w j y ξ s =
      F j (S.filter (s < ·)) - F j (S.filter (s ≤ ·)) := by
    simp only [F, hfilter]
    rfl
  have hnested (s : ℝ) :
      (W.filter fun i => s < f i) ⊆ revealedIndices P H C₀ w y ξ s := by
    intro i hi
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1,
      (Finset.mem_filter.mp hi).2.le⟩
  refine ⟨fun j s => sub_nonneg.mpr ((hy j).2.2.1 _ _ (hnested s)).1,
    ?_, fun j s => ((hy j).2.2.1 _ _ (hnested s)).2, ?_, ?_⟩
  · intro j
    change (∑ s ∈ S, riskDrop O H C₀ w j y ξ s) ≤ 1
    simp_rw [hdrop, sum_level_drops, hF]
    change finiteRisk O H j (W.filter fun i => f i ∈ (∅ : Finset ℝ)) y -
      finiteRisk O H j W y ≤ 1
    linarith [((hy j).1 (W.filter fun i => f i ∈ (∅ : Finset ℝ))).2, ((hy j).1 W).1]
  · intro hH hu hξ hw
    have hz : finiteRisk O H 0 W y = 0 :=
      (hy 0).2.1 _ (CodingRisk.zero_mem_window P H y ξ hH hu hξ)
    refine ⟨hz, fun t => ?_⟩
    have hpoint (x : ℝ) :
        risk O H C₀ w y ξ x = ∑ s ∈ S, if s < x then riskDrop O H C₀ w 0 y ξ s else 0 := by
      rw [← Finset.sum_filter]
      simp_rw [hdrop]
      rw [sum_below_drops, hF, hz, sub_zero]
      unfold F
      rw [hfilter]
      rfl
    have hn s (hs : s ∈ S) : 0 ≤ s := by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hS ▸ hs)
      exact score_nonneg P H C₀ w hw y i
    unfold integratedRisk
    simp_rw [hpoint]
    rw [intervalIntegral.integral_finsetSum]
    · change (∑ s ∈ S, _) = ∑ s ∈ S, _
      apply Finset.sum_congr rfl
      intro s hs
      rw [integral_step s (max t 0) _ (hn s hs) (le_max_right _ _)]
      have hsn := hn s hs
      rcases le_total t 0 with ht | ht
      · rw [max_eq_right ht, max_eq_right (by linarith : 0 - s ≤ 0),
          max_eq_right (by linarith : t - s ≤ 0)]
      · rw [max_eq_left ht]
    · intro s hs
      apply Monotone.intervalIntegrable
      intro a b hab
      have hd : 0 ≤ riskDrop O H C₀ w 0 y ξ s :=
        sub_nonneg.mpr ((hy 0).2.2.1 _ _ (hnested s)).1
      by_cases ha : s < a
      · simp [ha, ha.trans_le hab]
      · by_cases hb : s < b <;> simp [ha, hb, hd]
  · intro w' hww' t
    have hmono (w : Marks H C₀) : Monotone (risk O H C₀ w y ξ) :=
      ((hy 0).2.2.2.2 C₀ w w ξ).1
    have hInt (v : Marks H C₀) : IntervalIntegrable (risk O H C₀ v y ξ) volume 0 (max t 0) :=
      (hmono v).intervalIntegrable
    apply intervalIntegral.integral_mono_on (le_max_right _ _) (hInt w') (hInt w)
    intro s _
    exact ((hy 0).2.2.2.2 C₀ w w' ξ).2.1 hww' s

private theorem singleMark_ae (H : ℕ) (D₀ : ℝ) {Q : ℝ → Prop}
    (hzero : Q 0) (hcontinuous : ∀ᵐ x ∂volume, Q x) :
    ∀ᵐ x ∂singleMarkLaw H D₀, Q x := by
  unfold singleMarkLaw uniformUnit
  exact ae_add_measure_iff.mpr
    ⟨Measure.ae_smul_measure (by simpa only [ae_dirac_eq, eventually_pure] using hzero) _,
      Measure.ae_smul_measure (ae_restrict_of_ae hcontinuous) _⟩

private theorem singleMark_nonneg (H : ℕ) (D₀ : ℝ) :
    ∀ᵐ x ∂singleMarkLaw H D₀, 0 ≤ x := by
  unfold singleMarkLaw uniformUnit
  exact ae_add_measure_iff.mpr
    ⟨Measure.ae_smul_measure (by simp [ae_dirac_eq]) _,
      Measure.ae_smul_measure ((ae_restrict_mem measurableSet_Ioo).mono fun _ h => h.1.le) _⟩

/-- A nonzero mark cannot equal a measurable function of the other coordinates, almost surely. -/
private theorem mark_avoids {ι : Type*} [Fintype ι] (H : ℕ) (D₀ : ℝ)
    (p : ι) (f : ({i : ι // i ≠ p} → ℝ) → ℝ) (hf : Measurable f)
    (hθ : markProbability H D₀ ∈ Set.Icc 0 1) :
    ∀ᵐ w ∂(Measure.pi fun _ : ι => singleMarkLaw H D₀), 0 < w p →
      w p ≠ f (fun i => w i.val) := by
  classical
  let μ := singleMarkLaw H D₀
  letI : IsProbabilityMeasure μ := CodingDraws.singleMarkLawProbability H D₀ hθ
  let e := Equiv.optionSubtypeNe p
  let E := (MeasurableEquiv.piOptionEquivProd (fun _ : Option {i : ι // i ≠ p} => ℝ)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) e)
  let ν := (Measure.pi fun _ : {i : ι // i ≠ p} => μ).prod μ
  have hE : MeasurePreserving E ν (Measure.pi fun _ : ι => μ) := by
    have h₁ : MeasurePreserving
        ((MeasurableEquiv.piOptionEquivProd (fun _ : Option {i : ι // i ≠ p} => ℝ)).symm)
        ν (Measure.pi fun _ : Option {i : ι // i ≠ p} => μ) :=
      ⟨(MeasurableEquiv.piOptionEquivProd _).symm.measurable,
        Measure.pi_map_piOptionEquivProd (fun _ => μ)⟩
    exact (measurePreserving_piCongrLeft (fun _ : ι => μ) e).comp h₁
  let Q (w : ι → ℝ) : Prop := 0 < w p → w p ≠ f (fun i => w i.val)
  have hQ : MeasurableSet {w | Q w} := by
    have hp : Measurable (fun w : ι → ℝ => w p) := measurable_pi_apply p
    have hf' : Measurable (fun w : ι → ℝ => f (fun i => w i.val)) :=
      hf.comp (measurable_pi_iff.mpr fun i => measurable_pi_apply i.val)
    exact measurableSet_setOfPred.mpr ((measurable_const.lt hp).imp ((hp.eq hf').not))
  have he (z : ({i : ι // i ≠ p} → ℝ) × ℝ) : Q (E z) ↔ (0 < z.2 → z.2 ≠ f z.1) := by
    have hE' (i : Option {i : ι // i ≠ p}) :
        E z (e i) = (MeasurableEquiv.piOptionEquivProd (fun _ : Option {i : ι // i ≠ p} => ℝ)).symm z i :=
      @MeasurableEquiv.piCongrLeft_apply_apply _ _ e (fun _ : ι => ℝ) _ _ i
    have hp : E z p = z.2 := hE' none
    have hi : (fun i : {i : ι // i ≠ p} => E z i.val) = z.1 := by
      funext i
      exact hE' (some i)
    exact by simp [Q, hp, hi]
  change ∀ᵐ w ∂(Measure.pi fun _ : ι => μ), Q w
  rw [← hE.map_eq, ae_map_iff hE.measurable.aemeasurable hQ]
  have hprod : ∀ᵐ z ∂ν, 0 < z.2 → z.2 ≠ f z.1 := by
    have hm : MeasurableSet {z : ({i : ι // i ≠ p} → ℝ) × ℝ | 0 < z.2 → z.2 ≠ f z.1} :=
      measurableSet_setOfPred.mpr
        ((measurable_const.lt measurable_snd).imp ((measurable_snd.eq (hf.comp measurable_fst)).not))
    apply (Measure.ae_prod_iff_ae_ae hm).mpr
    exact Eventually.of_forall fun u => singleMark_ae H D₀ (by simp)
      ((show ∀ᵐ x ∂volume, x ≠ f u from by rw [ae_iff]; simp).mono fun _ h _ => h)
  exact hprod.mono fun z hz => (he z).mpr hz

private theorem subsetSums_distinct {ι : Type*} [Fintype ι] (H : ℕ) (D₀ : ℝ)
    (hθ : markProbability H D₀ ∈ Set.Icc 0 1) :
    ∀ᵐ w ∂(Measure.pi fun _ : ι => singleMarkLaw H D₀), ∀ (A B : Finset ι) (k : ℤ),
      (∀ p ∈ A, 0 < w p) → (∀ p ∈ B, 0 < w p) →
      (∑ p ∈ A, w p) = (∑ p ∈ B, w p) + (k : ℝ) → A = B := by
  classical
  have havoid : ∀ᵐ w ∂(Measure.pi fun _ : ι => singleMarkLaw H D₀),
      ∀ (A B : Finset ι) (k : ℤ) (p : ι), p ∈ A → p ∉ B → 0 < w p →
        (∑ i ∈ A, w i) ≠ (∑ i ∈ B, w i) + (k : ℝ) := by
    refine ae_all_iff.mpr fun A => ae_all_iff.mpr fun B => ae_all_iff.mpr fun k =>
      ae_all_iff.mpr fun p => ?_
    by_cases hA : p ∈ A
    · by_cases hB : p ∈ B
      · simp [hB]
      · let A' : Finset {i : ι // i ≠ p} := (A.erase p).subtype (· ≠ p)
        let B' : Finset {i : ι // i ≠ p} := B.subtype (· ≠ p)
        let f (v : {i : ι // i ≠ p} → ℝ) : ℝ :=
          (∑ i ∈ B', v i) + (k : ℝ) - ∑ i ∈ A', v i
        have hf : Measurable f := by
          exact ((Finset.measurable_sum B' fun i _ => measurable_pi_apply i).add
            measurable_const).sub (Finset.measurable_sum A' fun i _ => measurable_pi_apply i)
        filter_upwards [mark_avoids H D₀ p f hf hθ] with w hw _ _ hwpos heq
        apply hw hwpos
        have hA' : (∑ i ∈ A', w i.val) = ∑ i ∈ A.erase p, w i := by
          rw [Finset.sum_subtype_eq_sum_filter, Finset.filter_true_of_mem]
          exact fun i hi => (Finset.mem_erase.mp hi).1
        have hB' : (∑ i ∈ B', w i.val) = ∑ i ∈ B, w i := by
          rw [Finset.sum_subtype_eq_sum_filter, Finset.filter_true_of_mem]
          exact fun i hi h => hB (h ▸ hi)
        dsimp [f]
        rw [hA', hB']
        rw [← Finset.sum_erase_add A w hA] at heq
        linarith
    · simp [hA]
  filter_upwards [havoid] with w hw A B k ha hb heq
  apply Finset.Subset.antisymm
  · intro p hp
    by_contra h
    exact hw A B k p hp h (ha p hp) heq
  · intro p hp
    by_contra h
    apply hw B A (-k) p hp h (hb p hp)
    push_cast
    linarith

private theorem score_eq_positivePrimes (P : PrefixModel Ω) (H : ℕ) (C₀ : ℝ)
    (w : Marks H C₀) (y : Ω) (i : ℤ) (hw : ∀ p, 0 ≤ w p) :
    positionScore P H C₀ w y i =
      (∑ p ∈ positivePrimes P H C₀ w y i, w p) +
      ((∑ p : pool H C₀, (valuationNat p.val (P.z y + (i : ProfiniteInt)) - 1 : ℕ)) : ℝ) := by
  classical
  unfold positionScore score positivePrimes
  rw [Finset.sum_add_distrib, Finset.sum_filter]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  by_cases hd : ProfiniteInt.Divides p.val.val (P.z y + (i : ProfiniteInt))
  · rcases (hw p).eq_or_lt with hz | hp
    · simp [hd, ← hz]
    · simp [hd, hp]
  · simp [hd]

theorem tiedGroups : TiedGroups := by
  intro Ω mΩ P H C₀ D₀ hθ
  classical
  letI : IsProbabilityMeasure (singleMarkLaw H D₀) := CodingDraws.singleMarkLawProbability H D₀ hθ
  have hn : ∀ᵐ w ∂marksLaw H C₀ D₀, ∀ p, 0 ≤ w p :=
    ae_all_iff.mpr fun _ => Measure.tendsto_eval_ae_ae.eventually (singleMark_nonneg H D₀)
  filter_upwards [hn, subsetSums_distinct (ι := ↥(pool H C₀)) H D₀ hθ] with w hn hsum y ξ s i hi
  have hne : (scoreGroup P H C₀ w y ξ s).Nonempty := ⟨i, hi⟩
  let j := (scoreGroup P H C₀ w y ξ s).min' hne
  have hj := Finset.min'_mem _ hne
  have heq : positionScore P H C₀ w y i = positionScore P H C₀ w y j :=
    ((Finset.mem_filter.mp hi).2).trans ((Finset.mem_filter.mp hj).2).symm
  rw [score_eq_positivePrimes P H C₀ w y i hn, score_eq_positivePrimes P H C₀ w y j hn] at heq
  unfold groupPrimes
  rw [dif_pos hne]
  change positivePrimes P H C₀ w y j = positivePrimes P H C₀ w y i
  apply hsum _ _
    ((∑ p : pool H C₀, (valuationNat p.val (P.z y + (i : ProfiniteInt)) - 1 : ℕ) : ℕ) -
      (∑ p : pool H C₀, (valuationNat p.val (P.z y + (j : ProfiniteInt)) - 1 : ℕ) : ℕ) : ℤ)
  · intro p hp
    exact (Finset.mem_filter.mp hp).2.1
  · intro p hp
    exact (Finset.mem_filter.mp hp).2.1
  · push_cast
    linarith

private theorem measurable_from_pieces {X Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [Countable ι] (F : X → Y) (f : ι → X → Y) (E : ι → Set X)
    (hf : ∀ i, Measurable (f i)) (hE : ∀ i, MeasurableSet (E i))
    (hcover : ∀ x, ∃ i, x ∈ E i) (heq : ∀ i x, x ∈ E i → F x = f i x) :
    Measurable F := by
  intro S hS
  have he : F ⁻¹' S = ⋃ i, E i ∩ f i ⁻¹' S := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := hcover x
      exact ⟨i, hi, heq i x hi ▸ hx⟩
    · rintro ⟨i, hi, hx⟩
      exact heq i x hi ▸ hx
  rw [he]
  exact MeasurableSet.iUnion fun i => (hE i).inter (hf i hS)

private theorem measurable_from_finset {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (A : X → Finset ℤ) (hA : Measurable A) (f : Finset ℤ → X → Y)
    (hf : ∀ B, Measurable (f B)) : Measurable (fun x => f (A x) x) :=
  measurable_from_pieces _ f (fun B => A ⁻¹' {B}) hf
    (fun _ => hA (measurableSet_singleton _)) (fun x => ⟨A x, rfl⟩)
    (fun B x hx => by rw [show A x = B from hx])

private theorem measurable_pattern (O : Observable P) (H : ℕ) (A : Finset ℤ) :
    Measurable[finiteInformation O H A] (pattern O A) := by
  apply (@measurable_pi_iff Ω A (fun _ => ↥(alphabet O)) (finiteInformation O H A) _ _).mpr
  intro i
  exact Measurable.subtype_mk (measurable_letter_finite O H i.property)

private theorem measurable_jointMass (O : Observable P) (H : ℕ) (j : ℤ) (A : Finset ℤ)
    (b : Pattern O A) (a : ↥(alphabet O)) : Measurable[initial P H] (jointMass O H j A b a) :=
  (@stronglyMeasurable_condExp Ω ℝ (initial P H) P.toPrefixData.completedSpace
    (reference P) (atom O j A b a) _ _).measurable

private theorem measurable_tableMean (O : Observable P) (H : ℕ) (j : ℤ) (A : Finset ℤ)
    (b : Pattern O A) : Measurable[initial P H] (tableMean O H j A b) := by
  unfold tableMean
  exact (Finset.measurable_sum _ fun a _ =>
    (measurable_jointMass O H j A b a).const_mul a.val).div
    (Finset.measurable_sum _ fun a _ => measurable_jointMass O H j A b a)

private theorem measurable_tablePrediction (O : Observable P) (H : ℕ) (j : ℤ) (A : Finset ℤ) :
    Measurable[finiteInformation O H A] (tablePrediction O H j A) := by
  exact @measurable_from_pieces Ω ℝ (Pattern O A) (finiteInformation O H A) _ _ _ (tableMean O H j A) (fun b => pattern O A ⁻¹' {b})
    (fun b => (measurable_tableMean O H j A b).mono
      (initial_le_finite O H A) le_rfl)
    (fun b => measurable_pattern O H A (measurableSet_singleton b))
    (fun y => ⟨pattern O A y, rfl⟩) (fun b y hy => by
      unfold tablePrediction
      rw [show pattern O A y = b from hy])

private theorem measurable_local_coordinate (P : PrefixModel Ω) (H : ℕ) (p : Nat.Primes)
    (hp : (p.val : ℝ) ≤ H) (i : ℤ) :
    Measurable[initial P H] (fun y => (P.z y + (i : ProfiniteInt)) p) := by
  have hz : Measurable[initial P H] (fun y => P.z y p) :=
    Measurable.of_comap_le <|
      (le_iSup (fun q : {q : Nat.Primes // (q.val : ℝ) ≤ H} =>
        MeasurableSpace.comap (fun y => P.z y q.val) inferInstance) ⟨p, hp⟩).trans le_sup_right
  exact hz.add measurable_const

private theorem measurable_local_insert (p : Nat.Primes) :
    Measurable (Function.update (0 : ProfiniteInt) p : PrimeIntegers p → ProfiniteInt) := by
  classical
  apply measurable_pi_iff.mpr
  intro q
  by_cases h : q = p
  · subst q
    simp only [Function.update_self]
    exact measurable_id
  · simp only [Function.update_of_ne h]
    exact measurable_const

private theorem measurable_positionScore (P : PrefixModel Ω) (H : ℕ) (C₀ : ℝ)
    (hpool : PoolReadable H C₀) (i : ℤ) :
    Measurable[(initial P H).prod inferInstance]
      (fun x : Ω × Marks H C₀ => positionScore P H C₀ x.2 x.1 i) := by
  classical
  let X := Ω × Marks H C₀
  let m : MeasurableSpace X := (initial P H).prod inferInstance
  unfold positionScore score
  apply Finset.measurable_sum
  intro p _
  let q : Nat.Primes := p.val
  have hq : Measurable[m] (fun x : Ω × Marks H C₀ => (P.z x.1 + (i : ProfiniteInt)) q) :=
    (measurable_local_coordinate P H q (hpool q p.property) i).comp measurable_fst
  have hv : Measurable[m] (fun x : Ω × Marks H C₀ =>
      ((valuationNat q (P.z x.1 + (i : ProfiniteInt)) - 1 : ℕ) : ℝ)) := by
    have h := (CodingDraws.measurable_valuationNat q).comp
      ((measurable_local_insert q).comp hq)
    exact (measurable_of_countable (fun n : ℕ => ((n - 1 : ℕ) : ℝ))).comp
      (by simpa only [Function.comp_def, valuationNat, Function.update_self] using h)
  have hd (x : Ω × Marks H C₀) :
      ProfiniteInt.Divides q.val (P.z x.1 + (i : ProfiniteInt)) ↔
        LocalUniformity.Compatible.residue q.val 1 ((P.z x.1 + (i : ProfiniteInt)) q) = 0 := by
    let z := P.z x.1 + (i : ProfiniteInt)
    have hpow : (⟨q.val ^ 1, pow_pos q.property.pos _⟩ : ℕ+) =
        ⟨q.val, q.property.pos⟩ := Subtype.ext (pow_one _)
    have he := congrArg (fun n : ℕ+ =>
      @ProfiniteInt.Divides n.val ⟨n.property.ne'⟩ z) hpow
    exact he.symm.to_iff.trans ((congrArg (fun a : ZMod (q.val ^ 1) => a = 0)
      (ProfiniteInt.residue_at_prime_power q 1 z)).to_iff)
  have hm : MeasurableSet[m] {x : Ω × Marks H C₀ |
      ProfiniteInt.Divides q.val (P.z x.1 + (i : ProfiniteInt))} := by
    simp_rw [hd]
    exact ((LocalUniformity.Compatible.Results.residue_continuous q.val 1).measurable.comp hq)
      (measurableSet_singleton 0)
  exact (Measurable.ite hm ((measurable_pi_apply p).comp measurable_snd) measurable_const).add hv

private theorem measurable_window_mem (P : PrefixModel Ω) (H : ℕ) (C₀ : ℝ) (i : ℤ) :
    Measurable[(initial P H).prod inferInstance]
      (fun x : Ω × Marks H C₀ × ℝ × ℝ => i ∈ window P H x.1 x.2.2.1) := by
  let X := Ω × Marks H C₀ × ℝ × ℝ
  let m : MeasurableSpace X := (initial P H).prod inferInstance
  have hu : Measurable[m] (fun x : X => P.u x.1) :=
    ((CodingInvariant.invariantTime P.toPrefixData).mono
      (show P.toPrefixData.invariant ≤ initial P H from le_sup_left) le_rfl).comp measurable_fst
  have hξ : Measurable[m] (fun x : X => x.2.2.1) :=
    (measurable_fst.comp measurable_snd).comp measurable_snd
  have hlen := hu.const_mul (H : ℝ)
  have he : (fun x : X => i ∈ window P H x.1 x.2.2.1) =
      (fun x : X => -((H : ℝ) * P.u x.1) * x.2.2.1 ≤ (i : ℝ) ∧
        (i : ℝ) < (H : ℝ) * P.u x.1 * (1 - x.2.2.1)) := by
    funext x
    exact propext (CodingRisk.mem_window P H x.1 x.2.2.1 i)
  rw [he]
  exact ((hlen.neg.mul hξ).le' measurable_const).and
    (measurable_const.lt (hlen.mul (measurable_const.sub hξ)))

set_option maxHeartbeats 500000 in
private theorem measurable_threshold (P : PrefixModel Ω) (H : ℕ) (C₀ : ℝ)
    (hpool : PoolReadable H C₀) (i : ℤ) :
    Measurable[(initial P H).prod inferInstance]
      (fun x : Ω × Marks H C₀ × ℝ × ℝ => positionScore P H C₀ x.2.1 x.1 i) := by
  let X := Ω × Marks H C₀ × ℝ × ℝ
  let m : MeasurableSpace X := (initial P H).prod inferInstance
  have hf : Measurable[m, initial P H] (fun x : X => x.1) := measurable_fst
  have hs : Measurable[m] (fun x : X => x.2.1) := measurable_fst.comp measurable_snd
  exact @Measurable.comp X (Ω × Marks H C₀) ℝ m ((initial P H).prod inferInstance) _
    (fun x => positionScore P H C₀ x.2 x.1 i) (fun x => (x.1, x.2.1))
    (measurable_positionScore P H C₀ hpool i) (hf.prodMk hs)

private theorem measurable_revealed (P : PrefixModel Ω) (H : ℕ) (C₀ : ℝ)
    (hpool : PoolReadable H C₀) :
    Measurable[(initial P H).prod inferInstance]
      (fun x : Ω × Marks H C₀ × ℝ × ℝ => revealedIndices P H C₀ x.2.1 x.1 x.2.2.1 x.2.2.2) := by
  let X := Ω × Marks H C₀ × ℝ × ℝ
  let m : MeasurableSpace X := (initial P H).prod inferInstance
  have hs : Measurable[m] (fun x : X => x.2.2.2) :=
    measurable_snd.comp (measurable_snd.comp measurable_snd)
  refine (@measurable_finset_iff ℤ X m _).mpr fun i => ?_
  simp only [revealedIndices, Finset.mem_filter]
  exact (measurable_window_mem P H C₀ i).and (hs.le' (measurable_threshold P H C₀ hpool i))

private theorem measurable_ordered {X : Type*} [MeasurableSpace X]
    (W : X → Finset ℤ) (f : ℤ → X → ℝ)
    (hW : Measurable W) (hf : ∀ i, Measurable (f i)) :
    let ordered (x : X) := ((W x).image (fun i => f i x)).sort (· ≥ ·)
    Measurable (fun x => (ordered x).length) ∧
      ∀ n : ℕ, Measurable (fun x => (ordered x)[n]?.getD 0) := by
  classical
  dsimp only
  let S (x : X) := ((W x).image (fun i => f i x)).sort (· ≥ ·)
  let E (L : List ℤ) := {x : X |
    L.Pairwise (fun i j => f j x < f i x) ∧
    (∀ i ∈ L, i ∈ W x) ∧
    ∀ i ∈ W x, ∃ j ∈ L, f i x = f j x}
  have hp (L : List ℤ) : MeasurableSet {x : X | L.Pairwise (fun i j => f j x < f i x)} := by
    induction L with
    | nil => simp
    | cons i L ih =>
      simp only [List.pairwise_cons]
      exact (measurableSet_setOfPred.mpr (Measurable.forall fun j => measurable_const.imp
        ((hf j).lt (hf i)))).inter ih
  have hE (L : List ℤ) : MeasurableSet (E L) := by
    apply measurableSet_setOfPred.mpr
    exact (measurableSet_setOfPred.mp (hp L)).and
      ((Measurable.forall fun i => measurable_const.imp ((measurable_finset_iff.mp hW) i)).and
        (Measurable.forall fun i => ((measurable_finset_iff.mp hW) i).imp
          (Measurable.exists fun j => measurable_const.and ((hf i).eq (hf j)))))
  have heq (L : List ℤ) (x : X) (hx : x ∈ E L) : S x = L.map (fun i => f i x) := by
    obtain ⟨hs, hin, hout⟩ := hx
    have hs' : (L.map (fun i => f i x)).SortedGT := by
      exact List.sortedGT_iff_pairwise.mpr ((List.pairwise_map (R := fun a b : ℝ => b < a)).mpr hs)
    refine List.Perm.eq_of_sortedGE (Finset.pairwise_sort _ _).sortedGE hs'.sortedGE ?_
    apply (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) hs'.nodup).mpr
    intro s
    simp only [S, Finset.mem_sort, Finset.mem_image, List.mem_map]
    constructor
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨j, hj, he⟩ := hout i hi
      exact ⟨j, hj, he.symm⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, hin i hi, rfl⟩
  have hcover (x : X) : ∃ L, x ∈ E L := by
    have hx (s : ℝ) (hs : s ∈ S x) : ∃ i ∈ W x, f i x = s :=
      Finset.mem_image.mp ((Finset.mem_sort _).mp hs)
    let L := (S x).pmap (fun s hs => (hx s hs).choose) (fun _ h => h)
    have hl : L.map (fun i => f i x) = S x := by
      simp only [L, List.map_pmap]
      calc
        _ = (S x).pmap (fun s _ => s) (fun _ h => h) :=
          List.pmap_congr_left _ fun s hs _ _ => (hx s hs).choose_spec.2
        _ = S x := by rw [List.pmap_eq_map]; exact List.map_id _
    refine ⟨L, ?_, ?_, ?_⟩
    · apply (List.pairwise_map (l := L) (f := fun i => f i x) (R := fun a b : ℝ => b < a)).mp
      rw [hl]
      exact List.sortedGT_iff_pairwise.mp (Finset.sortedGT_sort _)
    · intro i hi
      obtain ⟨s, hs, rfl⟩ := List.mem_pmap.mp hi
      exact (hx s hs).choose_spec.1
    · intro i hi
      have hm : f i x ∈ L.map (fun j => f j x) := by
        rw [hl, Finset.mem_sort]
        exact Finset.mem_image_of_mem _ hi
      obtain ⟨j, hj, he⟩ := List.mem_map.mp hm
      exact ⟨j, hj, he.symm⟩
  refine ⟨measurable_from_pieces _ (fun L _ => L.length) E
    (fun _ => measurable_const) hE hcover (fun L x hx => by change (S x).length = _; rw [heq L x hx, List.length_map]), ?_⟩
  intro n
  refine measurable_from_pieces _ (fun L x => (L.map fun i => f i x)[n]?.getD 0) E
    (fun L => ?_) hE hcover (fun L x hx => by change (S x)[n]?.getD 0 = _; rw [heq L x hx])
  rw [show (fun x => (L.map fun i => f i x)[n]?.getD 0) =
      (fun x => (L[n]?.map fun i => f i x).getD 0) by simp]
  cases hn : L[n]? with
  | none => exact measurable_const
  | some i => exact hf i

theorem jointMeasurability : JointMeasurability := by
  intro Ω mΩ P O H C₀ hpool
  classical
  let X := Ω × Marks H C₀ × ℝ × ℝ
  let m : MeasurableSpace X := (initial P H).prod inferInstance
  let A (x : X) := revealedIndices P H C₀ x.2.1 x.1 x.2.2.1 x.2.2.2
  let B (x : X) := (window P H x.1 x.2.2.1).filter
    fun i => x.2.2.2 < positionScore P H C₀ x.2.1 x.1 i
  have hA : Measurable[m] A := measurable_revealed P H C₀ hpool
  have hs : Measurable[m] (fun x : X => x.2.2.2) :=
    measurable_snd.comp (measurable_snd.comp measurable_snd)
  have hB : Measurable[m] B := by
    refine (@measurable_finset_iff ℤ X m _).mpr fun i => ?_
    simp only [B, Finset.mem_filter]
    exact (measurable_window_mem P H C₀ i).and
      (hs.lt (measurable_threshold P H C₀ hpool i))
  have hR (j : ℤ) (C : X → Finset ℤ) (hC : Measurable[m] C) :
      Measurable[m] (fun x => finiteRisk O H j (C x) x.1) :=
    @measurable_from_finset X ℝ m _ C hC (fun S x => finiteRisk O H j S x.1)
      (fun _ => stronglyMeasurable_condExp.measurable.comp measurable_fst)
  refine ⟨measurable_finset_iff.mp hA, ?_, ?_, fun j => hR j A hA,
    fun j => (hR j B hB).sub (hR j A hA), ?_⟩
  · intro i
    simp only [scoreGroup, Finset.mem_filter]
    exact (measurable_window_mem P H C₀ i).and
      ((measurable_threshold P H C₀ hpool i).eq hs)
  · intro j
    let m' : MeasurableSpace X := P.toPrefixData.completedSpace.prod inferInstance
    have hle : m ≤ m' :=
      sup_le_sup (MeasurableSpace.comap_mono (CodingModel.information_le_completed P.toPrefixData H)) le_rfl
    exact @measurable_from_finset X ℝ m' _ A (hA.mono hle le_rfl)
      (fun S x => tablePrediction O H j S x.1) (fun S =>
        ((measurable_tablePrediction O H j S).mono
          (CodingRisk.finiteInformation_le_completed O H S) le_rfl).comp measurable_fst)
  · exact @measurable_ordered X m (fun x => window P H x.1 x.2.2.1)
      (fun i x => positionScore P H C₀ x.2.1 x.1 i)
      (measurable_finset_iff.mpr (measurable_window_mem P H C₀))
      (measurable_threshold P H C₀ hpool)

open CodingInvariantSpec

private abbrev prefixCompletion (P : PrefixModel Ω) (k : Cutoff) :=
  completedPrefix P.toPrefixData k (CodingModel.prefix_absolutelyContinuous P.toPrefixData k)

private theorem prefixCompletion_probability (P : PrefixModel Ω) (k : Cutoff) :
    IsProbabilityMeasure (prefixCompletion P k) :=
  ⟨(trim_measurableSet_eq _ MeasurableSet.univ).trans (P.probability k).measure_univ⟩

private theorem prefixCompletion_ae_iff (P : PrefixModel Ω) (k : Cutoff)
    {p : Ω → Prop} (hp : MeasurableSet[P.toPrefixData.completedSpace] {x | p x}) :
    (∀ᵐ x ∂prefixCompletion P k, p x) ↔ ∀ᵐ x ∂P.M k, p x := by
  rw [ae_iff, ae_iff]
  exact (congrArg (· = 0) (trim_measurableSet_eq _ hp.compl)).to_iff

private theorem prefixCompletion_apply (P : PrefixModel Ω) (k : Cutoff) (S : Set Ω)
    (hS : MeasurableSet[P.toPrefixData.completedSpace] S) :
    prefixCompletion P k S = P.M k S := trim_measurableSet_eq _ hS

private theorem prefix_eq_on_ae (P : PrefixModel Ω) (k : Cutoff) {E : Set Ω}
    (hE : MeasurableSet[P.toPrefixData.completedSpace] E) {f g : Ω → ℝ}
    (hf : Measurable[P.toPrefixData.completedSpace] f)
    (hg : Measurable[P.toPrefixData.completedSpace] g) :
    (∀ᵐ x ∂prefixCompletion P k, x ∈ E → f x = g x) ↔
      ∀ᵐ x ∂P.M k, x ∈ E → f x = g x := by
  apply prefixCompletion_ae_iff P k
  have he : {x | x ∈ E → f x = g x} = Eᶜ ∪ {x | f x = g x} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_compl_iff]
    by_cases hx : x ∈ E <;> simp [hx]
  rw [he]
  exact hE.compl.union (measurableSet_eq_fun hf hg)

private theorem reference_as_sum (P : PrefixModel Ω) :
    reference P = Measure.sum fun n : ℕ => ((2 : ℝ≥0∞)⁻¹) ^ (n + 1) •
      prefixCompletion P (CodingRawSpec.integerCutoff n) := by
  refine @Measure.ext Ω P.toPrefixData.completedSpace _ _ fun S hS => ?_
  rw [Measure.sum_apply _ hS]
  change P.toPrefixData.reference S = _
  unfold PrefixData.reference
  rw [Measure.sum_apply_of_countable]
  congr 1
  funext n
  let c : ℝ≥0∞ := 2⁻¹ ^ (n + 1)
  change (c • P.M (CodingRawSpec.integerCutoff n)) S =
    (c • prefixCompletion P (CodingRawSpec.integerCutoff n)) S
  exact congrArg (c • ·) (prefixCompletion_apply P _ S hS).symm

private theorem condExp_abs_bound {m₀ m : MeasurableSpace Ω} {μ : @Measure Ω m₀}
    {f : Ω → ℝ} {C : ℝ} (hC : 0 ≤ C) (hb : ∀ᵐ x ∂μ, |f x| ≤ C) :
    ∀ᵐ x ∂μ, |μ[f | m] x| ≤ C := by
  have hu : ∀ᵐ x ∂μ, μ[f | m] x ≤ C :=
    condExp_le_nonneg_const hC (hb.mono fun _ hx => (abs_le.mp hx).2)
  have hl : ∀ᵐ x ∂μ, μ[-f | m] x ≤ C :=
    condExp_le_nonneg_const hC (hb.mono fun _ hx => neg_le.mpr (abs_le.mp hx).1)
  filter_upwards [hu, hl, condExp_neg (μ := μ) f m] with x hu hl he
  rw [he, Pi.neg_apply] at hl
  exact abs_le.mpr ⟨neg_le.mp hl, hu⟩

/-- Initial information contains the cutoff variable. A bounded reference
conditional expectation therefore serves at each prefix as well. -/
private theorem reference_condExp_prefix (P : PrefixModel Ω) (m : MeasurableSpace Ω)
    (hi : @PrefixData.invariant Ω mΩ (@PrefixModel.toPrefixData Ω mΩ P) ≤ m)
    (hm : m ≤ @PrefixData.completedSpace Ω mΩ (@PrefixModel.toPrefixData Ω mΩ P))
    {f : Ω → ℝ} (hf : Measurable[@PrefixData.completedSpace Ω mΩ (@PrefixModel.toPrefixData Ω mΩ P)] f)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ x, |f x| ≤ C) (k : Cutoff) :
    (@reference Ω mΩ P)[f | m] =ᵐ[@PrefixData.M Ω mΩ (@PrefixModel.toPrefixData Ω mΩ P) k]
      (@prefixCompletion Ω mΩ P k)[f | m] := by
  letI : MeasurableSpace Ω := mΩ
  obtain ⟨h, g, hg, hge⟩ := @CodingInvariant.commonVersions Ω mΩ P.toPrefixData m hi hm Unit _
    (fun _ : Unit => f) (fun _ => hf) (fun _ => ⟨C, fun x => Real.norm_eq_abs _ ▸ hb x⟩)
  let G := g ()
  have hG : Measurable[m] G := hg ()
  have hCE (t : Cutoff) : Measurable[P.toPrefixData.completedSpace]
      ((prefixCompletion P t)[f | m]) :=
    stronglyMeasurable_condExp.measurable.mono hm le_rfl
  have hGe (t : Cutoff) :
      (G =ᵐ[prefixCompletion P t] (prefixCompletion P t)[f | m]) ↔
        (G =ᵐ[P.M t] (prefixCompletion P t)[f | m]) := by
    change (∀ᵐ x ∂prefixCompletion P t, G x = (prefixCompletion P t)[f | m] x) ↔
      (∀ᵐ x ∂P.M t, G x = (prefixCompletion P t)[f | m] x)
    simpa only [Set.mem_univ, true_implies] using
      prefix_eq_on_ae P t (E := Set.univ) MeasurableSet.univ (hG.mono hm le_rfl) (hCE t)
  have hGk (t : Cutoff) : G =ᵐ[prefixCompletion P t] (prefixCompletion P t)[f | m] :=
    (hGe t).mpr ((hge t).mono fun x hx => hx ())
  have hGb (t : Cutoff) : ∀ᵐ x ∂prefixCompletion P t, |G x| ≤ C := by
    filter_upwards [hGk t, condExp_abs_bound (m := m) (μ := prefixCompletion P t)
      hC (Eventually.of_forall hb)] with x he hc
    exact he.symm ▸ hc
  have hGbref : ∀ᵐ x ∂reference P, |G x| ≤ C := by
    rw [reference_as_sum, Measure.ae_sum_iff]
    intro n
    exact Measure.ae_smul_measure (hGb _) _
  letI : IsProbabilityMeasure (reference P) := referenceProbability P
  have hfi : Integrable f (reference P) := Integrable.of_bound hf.aestronglyMeasurable C
    ((Eventually.of_forall hb).mono fun _ hx => Real.norm_eq_abs _ ▸ hx)
  have hGi : Integrable G (reference P) :=
    Integrable.of_bound (hG.mono hm le_rfl).aestronglyMeasurable C
      (hGbref.mono fun _ hx => Real.norm_eq_abs _ ▸ hx)
  have hRef : G =ᵐ[reference P] (reference P)[f | m] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hm hfi
      (fun _ _ _ => hGi.integrableOn) (fun S hS _ => ?_) hG.stronglyMeasurable.aestronglyMeasurable
    have hSm := hm S hS
    have hGiS : Integrable G ((reference P).restrict S) := hGi.integrableOn
    have hfiS : Integrable f ((reference P).restrict S) := hfi.integrableOn
    rw [reference_as_sum, Measure.restrict_sum _ hSm] at hGiS hfiS ⊢
    rw [integral_sum_measure hGiS, integral_sum_measure hfiS]
    congr 1
    funext n
    let t := CodingRawSpec.integerCutoff n
    letI : IsProbabilityMeasure (prefixCompletion P t) := prefixCompletion_probability P t
    have hft : Integrable f (prefixCompletion P t) :=
      Integrable.of_bound hf.aestronglyMeasurable C
        ((Eventually.of_forall hb).mono fun _ hx => Real.norm_eq_abs _ ▸ hx)
    simp only [Measure.restrict_smul, integral_smul_measure]
    congr 1
    exact (setIntegral_congr_ae hSm ((hGk t).mono fun _ he _ => he)).trans
      (setIntegral_condExp hm hft hS)
  have ht : G =ᵐ[P.M k] (reference P)[f | m] :=
    (CodingModel.prefix_absolutelyContinuous P.toPrefixData k).ae_le hRef
  exact EventuallyEq.trans ht.symm ((hGe k).mp (hGk k))


section FiniteTable

variable {X K : Type*} [MeasurableSpace K] [MeasurableSingletonClass K] [Fintype K]

private def fiber (B : X → K) (k : K) : Set X := B ⁻¹' {k}

private def fiberOne (B : X → K) (k : K) : X → ℝ := (fiber B k).indicator 1

private theorem fiberOne_nonnegative (B : X → K) (k : K) (x : X) :
    0 ≤ fiberOne B k x := by
  classical
  unfold fiberOne
  by_cases hx : x ∈ fiber B k <;> simp [hx]

private theorem fiberOne_bound (B : X → K) (k : K) (x : X) :
    |fiberOne B k x| ≤ 1 := by
  classical
  unfold fiberOne
  by_cases hx : x ∈ fiber B k <;> simp [hx]

private theorem sum_fiberOne_mul (B : X → K) (c : K → X → ℝ) :
    (∑ k, fiberOne B k * c k) = (fun x => c (B x) x) := by
  classical
  funext x
  simp only [Finset.sum_apply, Pi.mul_apply]
  rw [Finset.sum_eq_single (B x)]
  · simp [fiberOne, fiber]
  · intro k _ hk
    simp [fiberOne, fiber, Ne.symm hk]
  · simp

private theorem integrable_fiberOne_mul {m₀ : MeasurableSpace X} {μ : @Measure X m₀}
    {B : X → K} (hB : Measurable[m₀] B) (c : K → X → ℝ) (hc : ∀ k, Integrable (c k) μ)
    (k : K) : Integrable (fiberOne B k * c k) μ := by
  have he : fiberOne B k * c k = (fiber B k).indicator (c k) := by
    classical
    ext x
    by_cases hx : x ∈ fiber B k <;> simp [fiberOne, hx]
  rw [he]
  exact (hc k).indicator (hB (measurableSet_singleton k))

/-- Conditional integration of a table with entries measurable in the conditioning information. -/
private theorem condExp_finite_choice {m₀ m : MeasurableSpace X} {μ : @Measure X m₀}
    [IsFiniteMeasure μ] {B : X → K} (hB : Measurable[m₀] B)
    (c : K → X → ℝ) (hc : ∀ k, Integrable (c k) μ) (hcm : ∀ k, Measurable[m] (c k)) :
    μ[(fun x => c (B x) x) | m] =ᵐ[μ] fun x =>
      ∑ k, μ[fiberOne B k | m] x * c k x := by
  classical
  have he (k : K) : μ[fiberOne B k * c k | m] =ᵐ[μ] μ[fiberOne B k | m] * c k :=
    condExp_mul_of_stronglyMeasurable_right (hcm k).stronglyMeasurable
      (integrable_fiberOne_mul hB c hc k) ((integrable_const _).indicator
        (hB (measurableSet_singleton k)))
  have h := condExp_finsetSum (fun k (_ : k ∈ Finset.univ) =>
    integrable_fiberOne_mul hB c hc k) m
  rw [sum_fiberOne_mul B c] at h
  filter_upwards [h, ae_all_iff.mpr he] with x hx he
  have hx' := Set.mem_setOf_eq.mp hx
  rw [hx', Finset.sum_apply]
  exact Finset.sum_congr rfl fun k _ => he k

end FiniteTable

private def targetLabel (O : Observable P) (j : ℤ) (x : Ω) : ↥(alphabet O) :=
  ⟨letter O j x, (Set.Finite.mem_toFinset O.finite_range).mpr ⟨shift P j x, rfl⟩⟩

private theorem measurable_label (O : Observable P) (j : ℤ) :
    Measurable[P.toPrefixData.completedSpace] (targetLabel O j) :=
  Measurable.subtype_mk (CodingObservable.letter_properties O j).1.measurable'

private theorem measurable_pattern_completed (O : Observable P) (H : ℕ) (A : Finset ℤ) :
    Measurable[P.toPrefixData.completedSpace] (pattern O A) :=
  (measurable_pattern O H A).mono (CodingRisk.finiteInformation_le_completed O H A) le_rfl

private theorem atom_eq_fiberOne (O : Observable P) (j : ℤ) (A : Finset ℤ)
    (b : Pattern O A) (a : ↥(alphabet O)) :
    atom O j A b a = fiberOne (fun x => (pattern O A x, targetLabel O j x)) (b, a) := by
  unfold atom fiberOne
  congr 1
  ext x
  change (_ ∧ _) ↔ (pattern O A x, targetLabel O j x) = (b, a)
  rw [Prod.mk.injEq]
  exact and_congr_right fun _ => (Subtype.ext_iff (a1 := targetLabel O j x) (a2 := a)).symm

private theorem measurable_atom (O : Observable P) (H : ℕ) (j : ℤ) (A : Finset ℤ)
    (b : Pattern O A) (a : ↥(alphabet O)) :
    Measurable[P.toPrefixData.completedSpace] (atom O j A b a) := by
  rw [atom_eq_fiberOne]
  exact measurable_const.indicator
    (((measurable_pattern_completed O H A).prodMk (measurable_label O j))
      (measurableSet_singleton _))

private theorem atom_bound (O : Observable P) (j : ℤ) (A : Finset ℤ)
    (b : Pattern O A) (a : ↥(alphabet O)) (x : Ω) : |atom O j A b a x| ≤ 1 := by
  rw [atom_eq_fiberOne]
  exact fiberOne_bound _ _ _

private theorem jointMass_probability (O : Observable P) (H : ℕ) (j : ℤ) (A : Finset ℤ) :
    ∀ᵐ x ∂reference P,
      (∀ b a, 0 ≤ jointMass O H j A b a x) ∧
        (∑ b : Pattern O A, ∑ a : ↥(alphabet O), jointMass O H j A b a x) = 1 := by
  letI : IsProbabilityMeasure (reference P) := referenceProbability P
  have hn : ∀ᵐ x ∂reference P, ∀ b a, 0 ≤ jointMass O H j A b a x := by
    refine ae_all_iff.mpr fun b => ae_all_iff.mpr fun a => ?_
    exact condExp_nonneg (Eventually.of_forall fun _ => by
      rw [atom_eq_fiberOne]
      exact fiberOne_nonnegative _ _ _)
  let B (x : Ω) := (pattern O A x, targetLabel O j x)
  have h := condExp_finite_choice (m := initial P H) (μ := reference P)
    ((measurable_pattern_completed O H A).prodMk (measurable_label O j))
    (fun _ : Pattern O A × ↥(alphabet O) => fun _ : Ω => (1 : ℝ))
    (fun _ => integrable_const _) (fun _ => measurable_const)
  rw [condExp_const (CodingModel.information_le_completed P.toPrefixData H)] at h
  filter_upwards [hn, h] with x hn hx
  refine ⟨hn, ?_⟩
  rw [Fintype.sum_prod_type] at hx
  simpa only [mul_one, jointMass, atom_eq_fiberOne] using hx.symm

private theorem alphabet_bound (O : Observable P) (a : ↥(alphabet O)) : |a.val| ≤ 1 := by
  obtain ⟨x, hx⟩ := (Set.Finite.mem_toFinset O.finite_range).mp a.property
  exact hx ▸ O.abs_le_one x

private theorem tableMean_bound (O : Observable P) (H : ℕ) (j : ℤ) (A : Finset ℤ) :
    ∀ᵐ y ∂reference P, ∀ b, |tableMean O H j A b y| ≤ 1 := by
  filter_upwards [jointMass_probability O H j A] with y hy b
  unfold tableMean
  let d := ∑ a : ↥(alphabet O), jointMass O H j A b a y
  have hd : 0 ≤ d := Finset.sum_nonneg fun a _ => hy.1 b a
  have hs : |∑ a : ↥(alphabet O), a.val * jointMass O H j A b a y| ≤ d := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    exact Finset.sum_le_sum fun a _ => by
      rw [abs_mul, abs_of_nonneg (hy.1 b a)]
      exact mul_le_of_le_one_left (hy.1 b a) (alphabet_bound O a)
  rw [abs_div, abs_of_nonneg hd]
  rcases hd.eq_or_lt with hd | hd
  · simp [← hd]
  · exact (div_le_iff₀ hd).mpr (by simpa only [one_mul] using hs)

private theorem table_test (O : Observable P) (H : ℕ) (j : ℤ) (A : Finset ℤ)
    (c : Pattern O A → ↥(alphabet O) → Ω → ℝ)
    (hc : ∀ b a, Integrable (c b a) (reference P))
    (hm : ∀ b a, Measurable[initial P H] (c b a)) :
    (reference P)[(fun x => c (pattern O A x) (targetLabel O j x) x) | initial P H] =ᵐ[reference P]
      fun x => ∑ b : Pattern O A, ∑ a : ↥(alphabet O),
        jointMass O H j A b a x * c b a x := by
  letI : IsProbabilityMeasure (reference P) := referenceProbability P
  have h := condExp_finite_choice (m := initial P H) (μ := reference P)
    ((measurable_pattern_completed O H A).prodMk (measurable_label O j))
    (fun k : Pattern O A × ↥(alphabet O) => c k.1 k.2)
    (fun k => hc k.1 k.2) (fun k => hm k.1 k.2)
  simp_rw [Fintype.sum_prod_type] at h
  simpa only [jointMass, atom_eq_fiberOne] using h

private theorem integrable_square_table_error (O : Observable P) (H : ℕ) (j : ℤ) (A : Finset ℤ)
    (b : Pattern O A) (a : ↥(alphabet O)) :
    Integrable (fun x => (a.val - tableMean O H j A b x) ^ 2) (reference P) := by
  letI : IsProbabilityMeasure (reference P) := referenceProbability P
  have hm := (measurable_tableMean O H j A b).mono
    (CodingModel.information_le_completed P.toPrefixData H) le_rfl
  refine Integrable.of_bound ((measurable_const.sub hm).pow_const _).aestronglyMeasurable 4 ?_
  filter_upwards [tableMean_bound O H j A] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have h₁ := abs_le.mp (alphabet_bound O a)
  have h₂ := abs_le.mp (hx b)
  nlinarith [mul_nonneg (show 0 ≤ 2 - (a.val - tableMean O H j A b x) by linarith)
    (show 0 ≤ 2 + (a.val - tableMean O H j A b x) by linarith)]

set_option maxHeartbeats 800000 in
private theorem tableRisk_identity (O : Observable P) (H : ℕ) (j : ℤ) (A : Finset ℤ) :
    (reference P)[(fun x => (@letter Ω mΩ P O j x - @tablePrediction Ω mΩ P O H j A x) ^ 2) | @initial Ω mΩ P H]
      =ᵐ[reference P] tableRisk O H j A :=
  table_test O H j A (fun b a x => (a.val - tableMean O H j A b x) ^ 2)
    (integrable_square_table_error O H j A)
    (fun b _ => (measurable_const.sub (measurable_tableMean O H j A b)).pow_const _)

private theorem finiteInformation_eq_comap (O : Observable P) (H : ℕ) (A : Finset ℤ) :
    finiteInformation O H A =
      ((initial P H).prod (inferInstance : MeasurableSpace (Pattern O A))).comap
        (fun x => (x, pattern O A x)) := by
  simp only [MeasurableSpace.prod, MeasurableSpace.comap_sup, MeasurableSpace.comap_comp,
    Function.comp_def]
  change finiteInformation O H A = (initial P H).comap id ⊔ _
  rw [MeasurableSpace.comap_id]
  apply le_antisymm
  · refine sup_le_sup le_rfl (iSup_le fun i => ?_)
    have hp : Measurable (fun (b : Pattern O A) => (b i).val) :=
      measurable_subtype_coe.comp (measurable_pi_apply i)
    have h : Measurable[(inferInstance : MeasurableSpace (Pattern O A)).comap (pattern O A)]
        (letter O i.val) := hp.comp (comap_measurable (pattern O A))
    exact h.comap_le
  · exact sup_le (initial_le_finite O H A) (measurable_pattern O H A).comap_le

private theorem finite_choice_unique {X K : Type*} [mK : MeasurableSpace K]
    [MeasurableSingletonClass K] [Fintype K] {m₀ m m₂ : MeasurableSpace X}
    {μ : @Measure X m₀} [IsFiniteMeasure μ]
    {B : X → K} (hB : Measurable[m₀] B) (hm : m ≤ m₀) (hm₂ : m₂ ≤ m₀)
    (hmjoin : m₂ = (m.prod mK).comap (fun x => (x, B x)))
    {f g : X → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hgm : Measurable[m₂] g)
    (hcell : ∀ b, μ[(fiber B b).indicator (f - g) | m] =ᵐ[μ] 0) :
    g =ᵐ[μ] μ[f | m₂] := by
  classical
  refine ae_eq_condExp_of_forall_setIntegral_eq hm₂ hf (fun _ _ _ => hg.integrableOn)
    (fun T hT _ => ?_) hgm.stronglyMeasurable.aestronglyMeasurable
  have hT₀ := hm₂ _ hT
  rw [hmjoin] at hT
  obtain ⟨S, hS, hTS⟩ := hT
  let V (b : K) : Set X := (fun x => (x, b)) ⁻¹' S
  have hV (b : K) : MeasurableSet[m] (V b) :=
    (measurable_id.prodMk measurable_const) hS
  let r := f - g
  have hr : Integrable r μ := hf.sub hg
  have hb (b : K) : MeasurableSet[m₀] (fiber B b) := hB (measurableSet_singleton b)
  have hint (b : K) :
      Integrable ((V b).indicator ((fiber B b).indicator r)) μ :=
    (hr.indicator (hb b)).indicator (hm _ (hV b))
  have he (b : K) : ∫ x, (V b).indicator ((fiber B b).indicator r) x ∂μ = 0 := by
    rw [integral_indicator (hm _ (hV b)), ← setIntegral_condExp hm (hr.indicator (hb b)) (hV b)]
    exact integral_eq_zero_of_ae (ae_restrict_of_ae (hcell b))
  have hdecomp : T.indicator r = ∑ b, (V b).indicator ((fiber B b).indicator r) := by
    ext x
    simp only [Finset.sum_apply]
    rw [Finset.sum_eq_single (B x)]
    · rw [← hTS]
      by_cases hx : (x, B x) ∈ S <;> simp [fiber, V, hx]
    · intro b _ hb'
      simp [fiber, Ne.symm hb']
    · simp
  have hzero : ∫ x in T, r x ∂μ = 0 := by
    rw [← integral_indicator hT₀, hdecomp]
    simp_rw [Finset.sum_apply]
    rw [integral_finsetSum _ (fun b _ => hint b)]
    simp [he]
  have hsub : ∫ x in T, r x ∂μ =
      (∫ x in T, f x ∂μ) - (∫ x in T, g x ∂μ) :=
    integral_sub hf.restrict hg.restrict
  linarith

private theorem tablePrediction_identity (O : Observable P) (H : ℕ) (j : ℤ) (A : Finset ℤ) :
    @tablePrediction Ω mΩ P O H j A =ᵐ[reference P] @finitePrediction Ω mΩ P O H j A := by
  letI : IsProbabilityMeasure (reference P) := referenceProbability P
  classical
  have hm := CodingModel.information_le_completed P.toPrefixData H
  have hm₂ := CodingRisk.finiteInformation_le_completed O H A
  have hpred := measurable_tablePrediction O H j A
  have hpred_int : Integrable (tablePrediction O H j A) (reference P) :=
    Integrable.of_bound (hpred.mono hm₂ le_rfl).aestronglyMeasurable 1
      ((tableMean_bound O H j A).mono fun x hx => by
        rw [Real.norm_eq_abs]; exact hx (pattern O A x))
  refine finite_choice_unique (m₂ := finiteInformation O H A) (measurable_pattern_completed O H A) hm hm₂
    (finiteInformation_eq_comap O H A) ((letter_memLp O j).integrable (by norm_num))
    hpred_int hpred (fun b => ?_)
  let c (b' : Pattern O A) (a : ↥(alphabet O)) (x : Ω) :=
    if b' = b then a.val - tableMean O H j A b x else 0
  have hcm (b' : Pattern O A) (a : ↥(alphabet O)) : Measurable[initial P H] (c b' a) := by
    by_cases h : b' = b
    · simp only [c, h, if_true]
      exact measurable_const.sub (measurable_tableMean O H j A b)
    · simp [c, h]
  have hci (b' : Pattern O A) (a : ↥(alphabet O)) : Integrable (c b' a) (reference P) := by
    refine Integrable.of_bound ((hcm b' a).mono hm le_rfl).aestronglyMeasurable 2 ?_
    filter_upwards [tableMean_bound O H j A] with x hx
    by_cases h : b' = b
    · have ht : |a.val - tableMean O H j A b x| ≤
          |a.val| + |tableMean O H j A b x| := by
        simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le a.val 0 (tableMean O H j A b x)
      simpa only [c, h, ite_true, Real.norm_eq_abs, one_add_one_eq_two] using
        ht.trans (add_le_add (alphabet_bound O a) (hx b))
    · simp [c, h]
  have he : (fiber (pattern O A) b).indicator (letter O j - tablePrediction O H j A) =
      fun x => c (pattern O A x) (targetLabel O j x) x := by
    funext x
    by_cases h : pattern O A x = b <;> simp [c, fiber, h, targetLabel, tablePrediction]
  rw [he]
  filter_upwards [table_test O H j A c hci hcm, jointMass_probability O H j A] with x hx hpx
  have hx' := Set.mem_setOf_eq.mp hx
  rw [hx']
  change (∑ b' : Pattern O A, ∑ a : ↥(alphabet O),
    jointMass O H j A b' a x * c b' a x) = 0
  rw [Finset.sum_eq_single b]
  · simp only [c, if_pos rfl, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    let d := ∑ a : ↥(alphabet O), jointMass O H j A b a x
    let n := ∑ a : ↥(alphabet O), a.val * jointMass O H j A b a x
    have hn : (∑ a : ↥(alphabet O), jointMass O H j A b a x * a.val) = n := by
      simp [n, mul_comm]
    rw [hn]
    change n - d * (n / d) = 0
    by_cases hd : d = 0
    · have hz (a : ↥(alphabet O)) : jointMass O H j A b a x = 0 := by
        have hh : jointMass O H j A b a x ≤ d :=
          Finset.single_le_sum (fun k _ => hpx.1 b k) (Finset.mem_univ a)
        linarith [hpx.1 b a]
      simp [n, hz]
    · field_simp
      ring
  · intro b' _ hb'
    simp [c, hb']
  · simp

set_option maxHeartbeats 800000 in
private theorem tableRisk_ae (O : Observable P) (H : ℕ) (j : ℤ) (A : Finset ℤ) :
    @tableRisk Ω mΩ P O H j A =ᵐ[reference P] @finiteRisk Ω mΩ P O H j A :=
  (tableRisk_identity O H j A).symm.trans
    (condExp_congr_ae ((tablePrediction_identity O H j A).mono fun x hx => by dsimp only; rw [hx]))

private theorem abs_le_measurableSet {X : Type*} {m : MeasurableSpace X}
    {f : X → ℝ} (hf : Measurable[m] f) (C : ℝ) :
    MeasurableSet[m] {x | |f x| ≤ C} := by
  simp only [← Real.norm_eq_abs]
  exact hf.norm (measurableSet_Iic (a := C))

set_option maxHeartbeats 650000 in
theorem tableVersions : TableVersions := by
  intro Ω mΩ P O H
  refine ⟨fun j A b a => measurable_jointMass O H j A b a, ?_, ?_⟩
  · change ∀ᵐ y ∂reference P, _
    refine ae_all_iff.mpr fun j => ae_all_iff.mpr fun A => ?_
    filter_upwards [jointMass_probability O H j A, tablePrediction_identity O H j A,
      tableRisk_ae O H j A] with y hprob hpred hr
    exact ⟨hprob.1, hprob.2, hpred, hr⟩
  · intro k h
    refine ae_all_iff.mpr fun j => ae_all_iff.mpr fun A => ?_
    have hm := CodingModel.information_le_completed P.toPrefixData H
    have hi : P.toPrefixData.invariant ≤ initial P H := le_sup_left
    have hmass : ∀ᵐ y ∂P.M k, ∀ b a, jointMass O H j A b a y =
        (prefixCompletion P k)[atom O j A b a | initial P H] y := by
      refine ae_all_iff.mpr fun b => ae_all_iff.mpr fun a => ?_
      exact reference_condExp_prefix P _ hi hm (measurable_atom O H j A b a)
        zero_le_one (atom_bound O j A b a) k
    have hpred := reference_condExp_prefix P (finiteInformation O H A)
      (hi.trans (initial_le_finite O H A))
      (CodingRisk.finiteInformation_le_completed O H A)
      (CodingObservable.letter_properties O j).1.measurable'
      zero_le_one (CodingObservable.letter_properties O j).2.2 k
    have hpred_ref := h.ae_le (tablePrediction_identity O H j A)
    letI : IsProbabilityMeasure (prefixCompletion P k) := prefixCompletion_probability P k
    have hmul (c : Pattern O A → ↥(alphabet O) → Ω → ℝ)
        (hc : ∀ b a, Integrable (c b a) (prefixCompletion P k))
        (hcm : ∀ b a, Measurable[initial P H] (c b a)) :
        (prefixCompletion P k)[(fun x => c (pattern O A x) (targetLabel O j x) x) | initial P H]
          =ᵐ[prefixCompletion P k] fun x => ∑ b : Pattern O A, ∑ a : ↥(alphabet O),
            (prefixCompletion P k)[atom O j A b a | initial P H] x * c b a x := by
      have h := condExp_finite_choice (m := initial P H) (μ := prefixCompletion P k)
        ((measurable_pattern_completed O H A).prodMk (measurable_label O j))
        (fun z : Pattern O A × ↥(alphabet O) => c z.1 z.2)
        (fun z => hc z.1 z.2) (fun z => hcm z.1 z.2)
      simp_rw [Fintype.sum_prod_type] at h
      simpa only [atom_eq_fiberOne] using h
    have hcm (b : Pattern O A) (a : ↥(alphabet O)) :
        Measurable[initial P H] (fun x => (a.val - tableMean O H j A b x) ^ 2) :=
      (measurable_const.sub (measurable_tableMean O H j A b)).pow_const _
    have hci (b : Pattern O A) (a : ↥(alphabet O)) :
        Integrable (fun x => (a.val - tableMean O H j A b x) ^ 2) (prefixCompletion P k) := by
      have hb_ref : ∀ᵐ x ∂P.M k, ∀ b, |tableMean O H j A b x| ≤ 1 :=
        h.ae_le (tableMean_bound O H j A)
      have hset := abs_le_measurableSet
        ((measurable_tableMean O H j A b).mono hm le_rfl) 1
      have hbound : ∀ᵐ x ∂prefixCompletion P k, |tableMean O H j A b x| ≤ 1 :=
        (prefixCompletion_ae_iff P k hset).mpr (hb_ref.mono fun _ hx => hx b)
      refine Integrable.of_bound ((hcm b a).mono hm le_rfl).aestronglyMeasurable 4 ?_
      filter_upwards [hbound] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have ha := abs_le.mp (alphabet_bound O a)
      have hb := abs_le.mp hx
      nlinarith [mul_nonneg (show 0 ≤ 2 - (a.val - tableMean O H j A b x) by linarith)
        (show 0 ≤ 2 + (a.val - tableMean O H j A b x) by linarith)]
    have herr := ae_of_ae_trim _ (hmul _ hci hcm)
    filter_upwards [hmass, hpred, hpred_ref, herr] with x hm' hp hpr he
    refine ⟨hm', hpr.trans hp, ?_⟩
    change tableRisk O H j A x =
      (prefixCompletion P k)[(fun y => (letter O j y - tablePrediction O H j A y) ^ 2) |
        initial P H] x
    have he' : _ = _ := Set.mem_setOf_eq.mp he
    exact (he'.trans (by simp only [tableRisk, hm'])).symm

set_option maxHeartbeats 500000 in
private theorem measurable_fixed_revealed (P : PrefixModel Ω) (H : ℕ) (C₀ : ℝ)
    (hpool : PoolReadable H C₀) (w : Marks H C₀) (ξ s : ℝ) :
    Measurable[initial P H] (fun x => revealedIndices P H C₀ w x ξ s) := by
  have h : Measurable[initial P H, (initial P H).prod
      (inferInstance : MeasurableSpace (Marks H C₀ × ℝ × ℝ))]
      (fun x : Ω => (x, w, ξ, s)) := measurable_id.prodMk measurable_const
  exact @Measurable.comp Ω (Ω × Marks H C₀ × ℝ × ℝ) (Finset ℤ)
    (initial P H) ((initial P H).prod inferInstance) _
    (fun x => revealedIndices P H C₀ x.2.1 x.1 x.2.2.1 x.2.2.2)
    (fun x => (x, w, ξ, s)) (measurable_revealed P H C₀ hpool) h

private theorem same_trace {X : Type*} {m n : MeasurableSpace X} {E : Set X}
    (hm : MeasurableSet[m] E) (hn : MeasurableSet[n] E)
    (he : m.comap (Subtype.val : E → X) = n.comap (Subtype.val : E → X)) (T : Set X) :
    MeasurableSet[m] (E ∩ T) ↔ MeasurableSet[n] (E ∩ T) := by
  have lift (a : MeasurableSpace X) (ha : MeasurableSet[a] E) :
      MeasurableSet[a] (E ∩ T) ↔ MeasurableSet[a.comap (Subtype.val : E → X)] (Subtype.val ⁻¹' T) := by
    constructor
    · intro h
      exact ⟨E ∩ T, h, by ext x; simp [x.property]⟩
    · rintro ⟨U, hU, heq⟩
      have hb : E ∩ T = E ∩ U := by
        ext x
        by_cases hx : x ∈ E
        · have h := Set.ext_iff.mp heq (⟨x, hx⟩ : E)
          simpa [hx] using h.symm
        · simp [hx]
      exact hb ▸ ha.inter hU
  rw [lift m hm, lift n hn, he]

private theorem finite_revelation_trace (O : Observable P) (H : ℕ) (C₀ : ℝ)
    (hpool : PoolReadable H C₀) (w : Marks H C₀) (ξ s : ℝ) (A : Finset ℤ) :
    let E := {x | revealedIndices P H C₀ w x ξ s = A}
    ∀ T : Set Ω, MeasurableSet[finiteInformation O H A] (E ∩ T) ↔
      MeasurableSet[revelationInformation O H C₀ w ξ s] (E ∩ T) := by
  classical
  dsimp only
  let E := {x | revealedIndices P H C₀ w x ξ s = A}
  let f (i : ℤ) (x : Ω) : Unit ⊕ ℝ :=
    if i ∈ revealedIndices P H C₀ w x ξ s then Sum.inr (letter O i x) else Sum.inl ()
  have hE : MeasurableSet[initial P H] E :=
    measurable_fixed_revealed P H C₀ hpool w ξ s (measurableSet_singleton A)
  have hre : revelationInformation O H C₀ w ξ s =
      initial P H ⊔ ⨆ i : ℤ, MeasurableSpace.comap (f i) inferInstance := rfl
  apply same_trace ((initial_le_finite O H A) E hE)
    (by rw [hre]; exact (show initial P H ≤ initial P H ⊔ _ from le_sup_left) E hE)
  rw [hre]
  unfold finiteInformation
  simp only [MeasurableSpace.comap_sup, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  have hlocal (i : ℤ) (x : E) :
      f i x.val = if i ∈ A then Sum.inr (letter O i x.val) else Sum.inl () := by
    have hx : revealedIndices P H C₀ w x.val ξ s = A := x.property
    simp only [f, hx]
  refine le_antisymm (sup_le_sup le_rfl (iSup_le fun i => ?_))
    (sup_le_sup le_rfl (iSup_le fun i => ?_))
  · have hmeas :
        Measurable[(inferInstance : MeasurableSpace (Unit ⊕ ℝ)).comap (f i.val ∘ Subtype.val)]
          (letter O i.val ∘ (Subtype.val : E → Ω)) := by
      have heq : letter O i.val ∘ (Subtype.val : E → Ω) =
          (Sum.elim (fun _ : Unit => (0 : ℝ)) id) ∘ (f i.val ∘ Subtype.val) := by
        funext x
        simp [Function.comp_def, hlocal, i.property]
      rw [heq]
      exact (measurable_const.sumElim measurable_id).comp (comap_measurable _)
    exact hmeas.comap_le.trans (le_iSup (fun i : ℤ => MeasurableSpace.comap (f i ∘ (Subtype.val : E → Ω)) inferInstance) i.val)
  · by_cases hi : i ∈ A
    · let j : A := ⟨i, hi⟩
      have heq : f i ∘ (Subtype.val : E → Ω) =
          Sum.inr ∘ (letter O j.val ∘ Subtype.val) := by
        funext x
        simp [Function.comp_def, hlocal, hi, j]
      rw [heq]
      exact (measurable_inr.comp (comap_measurable _)).comap_le.trans (le_iSup (fun j : A => MeasurableSpace.comap (letter O j.val ∘ (Subtype.val : E → Ω)) inferInstance) j)
    · have heq : f i ∘ (Subtype.val : E → Ω) = fun _ => Sum.inl () := by
        funext x
        simp [Function.comp_def, hlocal, hi]
      rw [heq]
      exact measurable_const.comap_le

private theorem revelation_le_completed (O : Observable P) (H : ℕ) (C₀ : ℝ)
    (hpool : PoolReadable H C₀) (w : Marks H C₀) (ξ s : ℝ) :
    revelationInformation O H C₀ w ξ s ≤ P.toPrefixData.completedSpace := by
  classical
  have hm := CodingModel.information_le_completed P.toPrefixData H
  refine sup_le hm (iSup_le fun i => Measurable.comap_le ?_)
  have he : MeasurableSet[P.toPrefixData.completedSpace]
      {x | i ∈ revealedIndices P H C₀ w x ξ s} :=
    hm _ (measurable_fixed_revealed P H C₀ hpool w ξ s (measurableSet_mem_finset i))
  exact Measurable.ite he
    (measurable_inr.comp ((CodingObservable.letter_properties O i).1.measurable'))
    measurable_const

private theorem condExp_eq_on {X : Type*} {m₀ m : MeasurableSpace X}
    {μ : @Measure X m₀} {f g : X → ℝ} {E : Set X} (hm : m ≤ m₀)
    (hE : MeasurableSet[m] E) (hf : Integrable f μ) (hg : Integrable g μ)
    (he : ∀ x ∈ E, f x = g x) :
    ∀ᵐ x ∂μ, x ∈ E → μ[f | m] x = μ[g | m] x := by
  have h : E.indicator f = E.indicator g := Set.indicator_congr (fun x h => he x h)
  have h' := (condExp_indicator hf hE).symm.trans
    ((condExp_congr_ae (μ := μ) (m := m) (Eventually.of_forall (congrFun h))).trans
      (condExp_indicator hg hE))
  exact h'.mono fun x hx hxE => by simpa only [Set.indicator_of_mem hxE] using hx

private theorem integrable_bounded_error {X : Type*} {m : MeasurableSpace X}
    {μ : @Measure X m} [IsFiniteMeasure μ] {f g : X → ℝ}
    (hf : Measurable[m] f) (hg : Measurable[m] g)
    (hfb : ∀ x, |f x| ≤ 1) (hgb : ∀ᵐ x ∂μ, |g x| ≤ 1) :
    Integrable (fun x => (f x - g x) ^ 2) μ := by
  refine Integrable.of_bound ((hf.sub hg).pow_const 2).aestronglyMeasurable 4 ?_
  filter_upwards [hgb] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have h₁ := abs_le.mp (hfb x)
  have h₂ := abs_le.mp hx
  nlinarith [mul_nonneg (show 0 ≤ 2 - (f x - g x) by linarith)
    (show 0 ≤ 2 + (f x - g x) by linarith)]

private theorem measurable_completed_condExp {m : MeasurableSpace Ω}
    {μ : @Measure Ω (@PrefixData.completedSpace Ω mΩ (@PrefixModel.toPrefixData Ω mΩ P))}
    (h : m ≤ @PrefixData.completedSpace Ω mΩ (@PrefixModel.toPrefixData Ω mΩ P))
    (f : Ω → ℝ) :
    Measurable[@PrefixData.completedSpace Ω mΩ (@PrefixModel.toPrefixData Ω mΩ P)] (μ[f | m]) :=
  stronglyMeasurable_condExp.measurable.mono h le_rfl

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 650000 in
private theorem selectedVersions_on (O : Observable P) (H : ℕ) (C₀ : ℝ)
    (hpool : PoolReadable H C₀) (w : Marks H C₀) (ξ s : ℝ) (k : Cutoff)
    (j : ℤ) (B : Finset ℤ) (pred : Ω → ℝ)
    (hpred : Measurable[P.toPrefixData.completedSpace] pred)
    (hpred_bound : ∀ᵐ x ∂prefixCompletion P k, |pred x| ≤ 1)
    (hpred_eq : ∀ x, pred x = tablePrediction O H j (revealedIndices P H C₀ w x ξ s) x) :
    ∀ᵐ x ∂P.M k, revealedIndices P H C₀ w x ξ s = B →
      tablePrediction O H j B x =
        (prefixCompletion P k)[letter O j | revelationInformation O H C₀ w ξ s] x ∧
      finiteRisk O H j B x =
        (prefixCompletion P k)[(fun x => (letter O j x - pred x) ^ 2) | initial P H] x := by
  classical
  let μ := prefixCompletion P k
  let I := initial P H
  let A (x : Ω) := @revealedIndices Ω mΩ P H C₀ w x ξ s
  let F := @revelationInformation Ω mΩ P O H C₀ w ξ s
  letI : MeasurableSpace Ω := mΩ
  letI : IsProbabilityMeasure μ := prefixCompletion_probability P k
  have hA : Measurable[I] A := measurable_fixed_revealed P H C₀ hpool w ξ s
  have hI := CodingModel.information_le_completed P.toPrefixData H
  have hF := revelation_le_completed O H C₀ hpool w ξ s
  have h := CodingModel.prefix_absolutelyContinuous P.toPrefixData k
  have htest : ∀ᵐ x ∂P.M k,
      tablePrediction O H j B x = μ[letter O j | finiteInformation O H B] x ∧
      tableRisk O H j B x =
        μ[(fun y => (letter O j y - tablePrediction O H j B y)^2) | I] x :=
    ((tableVersions O H).2.2 k h).mono fun x hx => (hx j B).2
  have htable : tableRisk O H j B =ᵐ[P.M k] finiteRisk O H j B :=
    h.ae_le (tableRisk_ae O H j B)
  have hbound_ref : ∀ᵐ x ∂P.M k, ∀ b, |tableMean O H j B b x| ≤ 1 :=
    h.ae_le (tableMean_bound O H j B)
  let E := A ⁻¹' {B}
  have hE : MeasurableSet[I] E := hA (measurableSet_singleton B)
  have hB := CodingRisk.finiteInformation_le_completed O H B
  have hEB : MeasurableSet[finiteInformation O H B] E := (initial_le_finite O H B) E hE
  have htrace := finite_revelation_trace O H C₀ hpool w ξ s B
  have hp₀ : μ[letter O j | finiteInformation O H B] =ᵐ[μ.restrict E] μ[letter O j | F] :=
    condExp_ae_eq_restrict_of_measurableSpace_eq_on (μ := μ) hB hF hEB htrace
  have hp₂ : ∀ᵐ x ∂P.M k, x ∈ E →
      μ[letter O j | finiteInformation O H B] x = μ[letter O j | F] x :=
    (prefix_eq_on_ae P k (hI E hE) (measurable_completed_condExp hB (letter O j))
      (measurable_completed_condExp hF (letter O j))).mp (ae_imp_of_ae_restrict hp₀)
  have hBm : Measurable[P.toPrefixData.completedSpace] (tablePrediction O H j B) :=
    (measurable_tablePrediction O H j B).mono hB le_rfl
  have hBb : ∀ᵐ x ∂μ, |tablePrediction O H j B x| ≤ 1 :=
    (prefixCompletion_ae_iff P k (abs_le_measurableSet hBm 1)).mpr
      (hbound_ref.mono fun x hx => hx (pattern O B x))
  have hletter := (CodingObservable.letter_properties O j)
  have hμf : IsFiniteMeasure μ := ⟨by
    rw [(prefixCompletion_probability P k).measure_univ]
    exact ENNReal.one_lt_top⟩
  have hf := @integrable_bounded_error Ω P.toPrefixData.completedSpace μ hμf _ _
    hletter.1.measurable' hBm hletter.2.2 hBb
  have hg := @integrable_bounded_error Ω P.toPrefixData.completedSpace μ hμf _ _
    hletter.1.measurable' hpred hletter.2.2 hpred_bound
  let f (x : Ω) := (letter O j x - tablePrediction O H j B x) ^ 2
  let g (x : Ω) := (letter O j x - pred x) ^ 2
  have hfg (x : Ω) (hx : x ∈ E) : f x = g x := by
    unfold f g
    rw [hpred_eq x, show revealedIndices P H C₀ w x ξ s = B from hx]
  have herr' : ∀ᵐ x ∂P.M k, x ∈ E → μ[f | I] x = μ[g | I] x :=
    (prefix_eq_on_ae P k (hI E hE) (measurable_completed_condExp hI f)
      (measurable_completed_condExp hI g)).mp (condExp_eq_on hI hE hf hg hfg)
  filter_upwards [htest, htable, hp₂, herr'] with x ht hr hp he hx
  exact ⟨ht.1.trans (hp hx), hr.symm.trans (ht.2.trans (he hx))⟩

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 650000 in
theorem selectedVersions : SelectedVersions := by
  intro Ω mΩ P O H C₀ hpool w ξ s k h
  classical
  let μ := prefixCompletion P k
  let I := initial P H
  let A (x : Ω) := @revealedIndices Ω mΩ P H C₀ w x ξ s
  let F := @revelationInformation Ω mΩ P O H C₀ w ξ s
  letI : MeasurableSpace Ω := mΩ
  let pred (j : ℤ) (x : Ω) := tablePrediction O H j (A x) x
  have hA : Measurable[I] A := measurable_fixed_revealed P H C₀ hpool w ξ s
  have hI := CodingModel.information_le_completed P.toPrefixData H
  letI : IsProbabilityMeasure μ := prefixCompletion_probability P k
  change ∀ᵐ x ∂P.M k, ∀ j : ℤ,
    pred j x = μ[letter O j | F] x ∧
      finiteRisk O H j (A x) x = μ[(fun y => (letter O j y - pred j y) ^ 2) | I] x
  refine ae_all_iff.mpr fun j => ?_
  have hpred : Measurable[P.toPrefixData.completedSpace] (pred j) :=
    @measurable_from_finset Ω ℝ P.toPrefixData.completedSpace _ A (hA.mono hI le_rfl)
      (fun B => tablePrediction O H j B)
      (fun B => (measurable_tablePrediction O H j B).mono
        (CodingRisk.finiteInformation_le_completed O H B) le_rfl)
  have hbound_ref : ∀ᵐ x ∂P.M k, ∀ B, ∀ b, |tableMean O H j B b x| ≤ 1 := by
    apply ae_all_iff.mpr
    intro B
    exact h.ae_le (tableMean_bound O H j B)
  have hpred_bound : ∀ᵐ x ∂μ, |pred j x| ≤ 1 := by
    apply (prefixCompletion_ae_iff P k (abs_le_measurableSet hpred 1)).mpr
    exact hbound_ref.mono fun x hx => hx (A x) (pattern O (A x) x)
  have hselect : ∀ᵐ x ∂P.M k, ∀ B : Finset ℤ, A x = B →
      tablePrediction O H j B x = μ[letter O j | F] x ∧
      finiteRisk O H j B x = μ[(fun y => (letter O j y - pred j y) ^ 2) | I] x :=
    ae_all_iff.mpr fun B => selectedVersions_on O H C₀ hpool w ξ s k j B
      (pred j) hpred hpred_bound (fun _ => rfl)
  filter_upwards [hselect] with x hx
  exact hx (A x) rfl

end
end OrdinaryV89.CodingVersions
