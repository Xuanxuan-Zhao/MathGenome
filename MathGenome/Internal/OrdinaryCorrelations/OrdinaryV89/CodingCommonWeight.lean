import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingCommonWeight
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingLastWeight

import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingIndividual
open Filter MeasureTheory
open scoped Topology BigOperators

namespace OrdinaryV89.CodingCommonWeight

open CodingModelSpec CodingCodeSpec CodingObservableSpec CodingTableSpec CodingTestsSpec
open CodingRowsSpec CodingPhaseSpec CodingIndividualSpec CodingCommonWeightSpec
open CodingPropagationSpec
open CodingBackgroundSpec (longCutoff information)

open private avg avg_congr avg_mono avg_const avg_add avg_sub avg_mul avg_comm
  integral_avg integrable_avg measurable_avg aemeasurable_avg avg_abs
  integrable_bounded row_eq_avg interval_eq_avg weight_eq_avg
  Ud Ud_shift hit Ud_pos Ud_le Ud_mul measurable_Ud aemeasurable_information
  large_coprime disjoint_coprime hit_one from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingPhase
open private weight_readable weight_of_nonempty from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingLastWeight

noncomputable section
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false

universe u

private theorem avg_nonneg {ι : Type*} [Fintype ι] (f : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i) : 0 ≤ avg f := by
  unfold avg
  exact div_nonneg (Finset.sum_nonneg fun i _ => hf i) (Nat.cast_nonneg _)

private theorem abs_sub_mean {ι : Type*} [Fintype ι] [Nonempty ι] (x : ℝ) (f : ι → ℝ) :
    |x - avg f| ≤ avg (fun i => |x - f i|) := by
  rw [← avg_const (ι := ι) x, ← avg_sub]
  convert avg_abs (fun i => x - f i) using 1; rw [avg_const]

/-- The two terms in the triangle inequality on the intersection rows can
be averaged in their respective orders. -/
private theorem intersection_bound
    {I F G : Type*} [Fintype I] [Fintype F] [Fintype G]
    (a : I → ℝ) (b : F → I → ℝ) (c : G → I → ℝ)
    (U V : I → ℝ) (f : F → I → ℝ) (h : G → I → ℝ) (d : ℝ)
    (ha : ∀ i, 0 ≤ a i) (ha' : ∀ i, a i ≤ d) (hb : ∀ v i, 0 ≤ b v i)
    (hc : ∀ t i, 0 ≤ c t i) (hU : ∀ i, 0 ≤ U i) :
    avg (fun v => avg fun t => avg fun i => (a i * b v i * c t i) *
        (U i * |f v i - h t i|)) ≤
      avg (fun v => avg fun i => (a i * b v i) *
        (U i * (1 + avg (fun t => c t i)) * |V i - f v i|)) +
      d * avg (fun t => avg fun i => c t i *
        (U i * (1 + avg (fun v => b v i)) * |V i - h t i|)) := by
  -- Split before changing the order of summation for the two terms.
  let X (v : F) (t : G) (i : I) :=
    (a i * b v i * c t i) * (U i * |V i - f v i|)
  let Y (t : G) (v : F) (i : I) :=
    d * (b v i * c t i) * (U i * |V i - h t i|)
  have hs : avg (fun v => avg fun t => avg fun i =>
        (a i * b v i * c t i) * (U i * |f v i - h t i|)) ≤
      avg (fun v => avg fun t => avg fun i => X v t i) +
      avg (fun t => avg fun v => avg fun i => Y t v i) := by
    rw [avg_comm (fun t v => avg (Y t v)), ← avg_add]
    apply avg_mono
    intro v
    rw [← avg_add]
    apply avg_mono
    intro t
    rw [← avg_add]
    apply avg_mono
    intro i
    have ht := abs_sub_le (f v i) (V i) (h t i)
    rw [abs_sub_comm (f v i) (V i)] at ht
    have hh := mul_le_mul_of_nonneg_left ht
      (show 0 ≤ (a i * b v i * c t i) * U i from
        mul_nonneg (mul_nonneg (mul_nonneg (ha i) (hb v i)) (hc t i)) (hU i))
    have hj := mul_le_mul_of_nonneg_right (ha' i)
      (show 0 ≤ b v i * c t i * (U i * |V i - h t i|) from
        mul_nonneg (mul_nonneg (hb v i) (hc t i)) (mul_nonneg (hU i) (abs_nonneg _)))
    dsimp [X, Y]
    calc
      _ ≤ (a i * b v i * c t i) * (U i * |V i - f v i|) +
          (a i * b v i * c t i) * (U i * |V i - h t i|) := by
        linear_combination hh
      _ ≤ _ := by linear_combination hj
  refine hs.trans (add_le_add ?_ ?_)
  · apply avg_mono
    intro v
    rw [avg_comm]
    apply avg_mono
    intro i
    have he : avg (fun t => X v t i) =
        ((a i * b v i) * (U i * |V i - f v i|)) * avg (fun t => c t i) := by
      rw [← avg_mul]
      exact avg_congr fun t => by dsimp [X]; ring
    rw [he]
    have hh := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (show 0 ≤ (1 : ℝ) by norm_num) :
      avg (fun t => c t i) ≤ 1 + avg (fun t => c t i))
      (show 0 ≤ (a i * b v i) * (U i * |V i - f v i|) from
        mul_nonneg (mul_nonneg (ha i) (hb v i)) (mul_nonneg (hU i) (abs_nonneg _)))
    linear_combination hh
  · rw [← avg_mul d]
    apply avg_mono
    intro t
    rw [avg_comm, ← avg_mul d]
    apply avg_mono
    intro i
    have he : avg (fun v => Y t v i) =
        (d * c t i * (U i * |V i - h t i|)) * avg (fun v => b v i) := by
      rw [← avg_mul]
      exact avg_congr fun v => by dsimp [Y]; ring
    rw [he]
    have hh := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (show 0 ≤ (1 : ℝ) by norm_num) :
      avg (fun v => b v i) ≤ 1 + avg (fun v => b v i))
      (show 0 ≤ d * c t i * (U i * |V i - h t i|) from
        mul_nonneg (mul_nonneg ((ha i).trans (ha' i)) (hc t i))
          (mul_nonneg (hU i) (abs_nonneg _)))
    linear_combination hh


private def primeHit (p : Nat.Primes) (z : ProfiniteInt) : ℝ :=
  haveI : NeZero p.val := ⟨p.property.ne_zero⟩
  Ud p.val z

private def rowMean (F : Finset Nat.Primes) (m d : ℕ) [NeZero m] [NeZero d]
    (z : ProfiniteInt) (f : F → Fin m → ℝ) : ℝ :=
  avg fun v : F =>
    haveI : NeZero (d * v.val.val) := ⟨Nat.mul_ne_zero (NeZero.ne d) v.val.property.ne_zero⟩
    rowAverage ℝ m (d * v.val.val) z (f v)

private def intersections (F G : Finset Nat.Primes) (m d : ℕ) [NeZero m] [NeZero d]
    (z : ProfiniteInt) (f : F → G → Fin m → ℝ) : ℝ :=
  avg fun v : F => avg fun t : G =>
    haveI : NeZero (d * v.val.val * t.val.val) :=
      ⟨Nat.mul_ne_zero (Nat.mul_ne_zero (NeZero.ne d) v.val.property.ne_zero)
        t.val.property.ne_zero⟩
    rowAverage ℝ m (d * v.val.val * t.val.val) z (f v t)

private def intervalMean {m d : ℕ} [NeZero d] (z : ProfiniteInt) (f : Fin m → ℝ) : ℝ :=
  avg fun i => Ud d (z + (i.val : ProfiniteInt)) * f i

private theorem rowMean_eq {F : Finset Nat.Primes} {m d : ℕ} [NeZero m] [NeZero d]
    (z : ProfiniteInt) (hd : ∀ v : F, d.Coprime v.val.val) (f : F → Fin m → ℝ) :
    rowMean F m d z f =
      avg (fun v : F => avg fun i => (Ud d (z + (i.val : ProfiniteInt)) *
        primeHit v.val (z + (i.val : ProfiniteInt))) * f v i) := by
  unfold rowMean
  apply avg_congr
  intro v
  rw [row_eq_avg]
  exact avg_congr fun i => by rw [Ud_mul (hd v)]; rfl

private theorem intersections_eq {F G : Finset Nat.Primes} {m d : ℕ} [NeZero m] [NeZero d]
    (z : ProfiniteInt) (hd : ∀ v : F, d.Coprime v.val.val)
    (ht : ∀ (v : F) (t : G), (d * v.val.val).Coprime t.val.val)
    (f : F → G → Fin m → ℝ) :
    intersections F G m d z f =
      avg (fun v : F => avg fun t : G => avg fun i =>
        (Ud d (z + (i.val : ProfiniteInt)) * primeHit v.val (z + (i.val : ProfiniteInt)) *
          primeHit t.val (z + (i.val : ProfiniteInt))) * f v t i) := by
  unfold intersections
  apply avg_congr
  intro v
  apply avg_congr
  intro t
  rw [row_eq_avg]
  exact avg_congr fun i => by rw [Ud_mul (ht v t), Ud_mul (hd v)]; rfl

private theorem single_diff {Ω : Type u} [MeasurableSpace Ω] (P : PrefixData Ω)
    (F : Finset Nat.Primes) (m d : ℕ) [NeZero m] [NeZero d]
    (f : F → Ω → Fin m → ℝ) (y : Ω) :
    CodingPhaseSingleSpec.discrepancy P F m d f y =
      rowMean F m d (P.z y) (fun v => f v y) -
        avg (fun v => intervalMean (d := d) (P.z y) (f v y)) := by
  unfold rowMean
  rw [← avg_sub]
  unfold CodingPhaseSingleSpec.discrepancy
  rw [← Fintype.card_coe, ← avg]
  exact avg_congr fun v => by simp only [intervalMean, interval_eq_avg, Ud_shift]

private theorem pair_diff {Ω : Type u} [MeasurableSpace Ω] (P : PrefixData Ω)
    (F G : Finset Nat.Primes) (m d : ℕ) [NeZero m] [NeZero d]
    (f : F → G → Ω → Fin m → ℝ) (y : Ω) :
    pairDiscrepancy P F G m d f y =
      intersections F G m d (P.z y) (fun v t => f v t y) -
        avg (fun v => avg fun t => intervalMean (d := d) (P.z y) (f v t y)) := by
  unfold intersections
  rw [← avg_sub]
  have hm (v : F) :
      ((∑ t : G,
        haveI : NeZero (d * v.val.val * t.val.val) :=
          ⟨Nat.mul_ne_zero (Nat.mul_ne_zero (NeZero.ne d) v.val.property.ne_zero)
            t.val.property.ne_zero⟩
        rowAverage ℝ m (d * v.val.val * t.val.val) (P.z y) (f v t y) -
          intervalAverage ℝ m (fun i => divisibilityWeight ℝ d (P.z y) i.val * f v t y i)) /
        (G.card : ℝ)) =
      avg (fun t : G =>
        haveI : NeZero (d * v.val.val * t.val.val) :=
          ⟨Nat.mul_ne_zero (Nat.mul_ne_zero (NeZero.ne d) v.val.property.ne_zero)
            t.val.property.ne_zero⟩
        rowAverage ℝ m (d * v.val.val * t.val.val) (P.z y) (f v t y)) -
      avg (fun t : G => intervalMean (d := d) (P.z y) (f v t y)) := by
    rw [← avg_sub]
    simp only [intervalMean, interval_eq_avg, Ud_shift, avg, Fintype.card_coe]
  simp only [pairDiscrepancy, hm, avg, Fintype.card_coe]

private theorem common_pointwise {Ω : Type u} [MeasurableSpace Ω] (P : PrefixData Ω)
    {F G : Finset Nat.Primes} (hF : F.Nonempty) (hG : G.Nonempty) (m d : ℕ)
    [NeZero m] [NeZero d] (hd : ∀ v : F, d.Coprime v.val.val)
    (ht : ∀ (v : F) (t : G), (d * v.val.val).Coprime t.val.val)
    (U V : Ω → Fin m → ℝ) (f : F → Ω → Fin m → ℝ) (h : G → Ω → Fin m → ℝ)
    (hn : ∀ y i, 0 ≤ U y i) (y : Ω) :
    let g := fun y i => avg (fun t => h t y i)
    let e := fun v y i => U y i * |f v y i - g y i|
    let k := fun v t y i => U y i * |f v y i - h t y i|
    let e₁ := rowMean F m d (P.z y) (fun v i => U y i *
      (1 + CodingAveragedWeightsSpec.weight G (P.z y + (i.val : ProfiniteInt))) *
      |V y i - f v y i|)
    let e₂ := rowMean G m 1 (P.z y) (fun t i => U y i *
      (1 + CodingAveragedWeightsSpec.weight F (P.z y + (i.val : ProfiniteInt))) *
      |V y i - h t y i|)
    rowMean F m d (P.z y) (fun _ i => U y i * |V y i - g y i|) ≤
      e₁ + (d * e₂ + e₁) + |CodingPhaseSingleSpec.discrepancy P F m d e y| +
        |pairDiscrepancy P F G m d k y| := by
  classical
  letI : Nonempty G := hG.to_subtype
  dsimp only
  let z := P.z y
  let g (y : Ω) (i : Fin m) := avg (fun t => h t y i)
  let e (v : F) (y : Ω) (i : Fin m) := U y i * |f v y i - g y i|
  let k (v : F) (t : G) (y : Ω) (i : Fin m) := U y i * |f v y i - h t y i|
  let e₁ (v : F) (i : Fin m) := U y i *
    (1 + CodingAveragedWeightsSpec.weight G (z + (i.val : ProfiniteInt))) * |V y i - f v y i|
  let e₂ (t : G) (i : Fin m) := U y i *
    (1 + CodingAveragedWeightsSpec.weight F (z + (i.val : ProfiniteInt))) * |V y i - h t y i|
  have hrow : rowMean F m d z (fun _ i => U y i * |V y i - g y i|) ≤
      rowMean F m d z e₁ + rowMean F m d z (fun v => e v y) := by
    simp only [rowMean_eq z hd, ← avg_add]
    apply avg_mono
    intro v
    apply avg_mono
    intro i
    have hw : 0 ≤ CodingAveragedWeightsSpec.weight G (z + (i.val : ProfiniteInt)) := by
      rw [weight_of_nonempty hG, weight_eq_avg]
      exact avg_nonneg _ (fun _ => Ud_pos _ _)
    have htri := abs_sub_le (V y i) (f v y i) (g y i)
    have hh := mul_le_mul_of_nonneg_left htri
      (show 0 ≤ (Ud d (z + (i.val : ProfiniteInt)) *
        primeHit v.val (z + (i.val : ProfiniteInt))) * U y i by
        exact mul_nonneg (mul_nonneg (Ud_pos _ _) (Ud_pos _ _)) (hn y i))
    have hj := mul_nonneg hw (show 0 ≤ (Ud d (z + (i.val : ProfiniteInt)) *
        primeHit v.val (z + (i.val : ProfiniteInt))) * U y i * |V y i - f v y i| by
        exact mul_nonneg (mul_nonneg (mul_nonneg (Ud_pos _ _) (Ud_pos _ _)) (hn y i))
          (abs_nonneg _))
    dsimp [e₁, e]
    linear_combination hh + hj
  have hjensen : avg (fun v => intervalMean (d := d) z (e v y)) ≤
      avg (fun v => avg fun t => intervalMean (d := d) z (k v t y)) := by
    apply avg_mono
    intro v
    unfold intervalMean
    rw [avg_comm]
    apply avg_mono
    intro i
    simp only [e, k, g, ← mul_assoc]
    rw [avg_mul]
    exact mul_le_mul_of_nonneg_left (abs_sub_mean _ _)
      (mul_nonneg (Ud_pos _ _) (hn y i))
  have hi : intersections F G m d z (fun v t => k v t y) ≤
      rowMean F m d z e₁ + d * rowMean G m 1 z e₂ := by
    rw [intersections_eq z hd ht, rowMean_eq z hd,
      rowMean_eq z (fun _ : G => Nat.coprime_one_left _)]
    simp only [e₁, e₂, k, weight_of_nonempty hF, weight_of_nonempty hG, weight_eq_avg]
    have hu (i : Fin m) : Ud 1 (z + (i.val : ProfiniteInt)) = 1 :=
      hit_one P y i.val
    simp only [hu, one_mul, primeHit]
    convert intersection_bound (fun i : Fin m => Ud d (z + (i.val : ProfiniteInt)))
      (fun (v : F) (i : Fin m) => primeHit v.val (z + (i.val : ProfiniteInt)))
      (fun (t : G) (i : Fin m) => primeHit t.val (z + (i.val : ProfiniteInt)))
      (U y) (V y) (fun v => f v y) (fun t => h t y) d
      (fun _ => Ud_pos _ _) (fun _ => Ud_le _ _) (fun _ _ => Ud_pos _ _)
      (fun _ _ => Ud_pos _ _) (hn y) using 1 <;> rfl
  have hs := le_abs_self (CodingPhaseSingleSpec.discrepancy P F m d e y)
  have hp := neg_abs_le (pairDiscrepancy P F G m d k y)
  rw [single_diff, ← show z = P.z y from rfl] at hs
  rw [pair_diff, ← show z = P.z y from rfl] at hp
  change rowMean F m d z (fun _ i => U y i * |V y i - g y i|) ≤ _
  change _ ≤ rowMean F m d z e₁ + (d * rowMean G m 1 z e₂ + rowMean F m d z e₁) +
    |CodingPhaseSingleSpec.discrepancy P F m d e y| + |pairDiscrepancy P F G m d k y|
  rw [single_diff, pair_diff]
  linarith only [hrow, hjensen, hi, hs, hp]


section Integration

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}

private def BoundedAE (μ : Measure Ω) (f : Ω → ℝ) : Prop :=
  AEMeasurable f μ ∧ ∃ C : ℝ, ∀ y, |f y| ≤ C

private theorem BoundedAE.integrable [IsFiniteMeasure μ] {f : Ω → ℝ}
    (h : BoundedAE μ f) : Integrable f μ :=
  let ⟨_C, hC⟩ := h.2
  integrable_bounded h.1 hC

private theorem BoundedAE.const (c : ℝ) : BoundedAE μ (fun _ => c) :=
  ⟨aemeasurable_const, |c|, fun _ => le_rfl⟩

private theorem BoundedAE.mul {f g : Ω → ℝ} (hf : BoundedAE μ f) (hg : BoundedAE μ g) :
    BoundedAE μ (fun y => f y * g y) := by
  obtain ⟨F, hF⟩ := hf.2
  obtain ⟨G, hG⟩ := hg.2
  exact ⟨hf.1.mul hg.1, F * G, fun y => by
    rw [abs_mul]
    exact mul_le_mul (hF y) (hG y) (abs_nonneg _) ((abs_nonneg _).trans (hF y))⟩

private theorem BoundedAE.add {f g : Ω → ℝ} (hf : BoundedAE μ f) (hg : BoundedAE μ g) :
    BoundedAE μ (fun y => f y + g y) := by
  obtain ⟨F, hF⟩ := hf.2
  obtain ⟨G, hG⟩ := hg.2
  exact ⟨hf.1.add hg.1, F + G, fun y => (abs_add_le _ _).trans (add_le_add (hF y) (hG y))⟩

private theorem BoundedAE.sub {f g : Ω → ℝ} (hf : BoundedAE μ f) (hg : BoundedAE μ g) :
    BoundedAE μ (fun y => f y - g y) := by
  obtain ⟨F, hF⟩ := hf.2
  obtain ⟨G, hG⟩ := hg.2
  refine ⟨hf.1.sub hg.1, F + G, fun y => ?_⟩
  simpa only [sub_eq_add_neg, abs_neg] using
    (abs_add_le (f y) (-g y)).trans (add_le_add (hF y) (by simpa only [abs_neg] using hG y))

private theorem BoundedAE.abs {f : Ω → ℝ} (hf : BoundedAE μ f) :
    BoundedAE μ (fun y => |f y|) := by
  obtain ⟨C, hC⟩ := hf.2
  exact ⟨continuous_abs.measurable.comp_aemeasurable hf.1, C, fun y => by simpa only [abs_abs] using hC y⟩

private theorem BoundedAE.mean {ι : Type*} [Fintype ι] (f : ι → Ω → ℝ)
    (hf : ∀ i, BoundedAE μ (f i)) : BoundedAE μ (fun y => avg fun i => f i y) := by
  choose C hC using fun i => (hf i).2
  exact ⟨aemeasurable_avg f (fun i => (hf i).1), avg C,
    fun y => (avg_abs _).trans (avg_mono fun i => hC i y)⟩

private theorem boundedHit (P : PrefixData Ω) (T : Cutoff) (d i : ℕ) [NeZero d] :
    BoundedAE (P.M T) (fun y => Ud d (P.z y + (i : ProfiniteInt))) :=
  ⟨((measurable_Ud d).comp (P.measurable_z.add measurable_const)).aemeasurable, d,
    fun _y => (abs_of_nonneg (Ud_pos d _)).symm ▸ Ud_le d _⟩

private theorem boundedRow (P : PrefixData Ω) (T : Cutoff) (m d : ℕ) [NeZero m] [NeZero d]
    (f : Ω → Fin m → ℝ) (hf : ∀ i, BoundedAE (P.M T) (fun y => f y i)) :
    BoundedAE (P.M T) (fun y => rowAverage ℝ m d (P.z y) (f y)) := by
  simp_rw [row_eq_avg]
  exact BoundedAE.mean _ fun i => (boundedHit P T d i.val).mul (hf i)

private theorem boundedRowMean (P : PrefixData Ω) (T : Cutoff) (F : Finset Nat.Primes)
    (m d : ℕ) [NeZero m] [NeZero d] (f : F → Ω → Fin m → ℝ)
    (hf : ∀ v i, BoundedAE (P.M T) (fun y => f v y i)) :
    BoundedAE (P.M T) (fun y => rowMean F m d (P.z y) (fun v => f v y)) := by
  apply BoundedAE.mean
  intro v
  letI : NeZero (d * v.val.val) := ⟨Nat.mul_ne_zero (NeZero.ne d) v.val.property.ne_zero⟩
  exact boundedRow P T m (d * v.val.val) (f v) (hf v)

private theorem integral_rowMean (P : PrefixData Ω) (T : Cutoff) (F : Finset Nat.Primes)
    (m d : ℕ) [NeZero m] [NeZero d] (f : F → Ω → Fin m → ℝ)
    (hf : ∀ v i, BoundedAE (P.M T) (fun y => f v y i)) :
    (∫ y, rowMean F m d (P.z y) (fun v => f v y) ∂P.M T) =
      ∑ v : F, (F.card : ℝ)⁻¹ *
        (∫ y, (haveI : NeZero (d * v.val.val) :=
          ⟨Nat.mul_ne_zero (NeZero.ne d) v.val.property.ne_zero⟩
          rowAverage ℝ m (d * v.val.val) (P.z y) (f v y)) ∂P.M T) := by
  letI := P.probability T
  unfold rowMean
  rw [integral_avg]
  · simp only [avg, Fintype.card_coe, div_eq_inv_mul, Finset.mul_sum]
  · intro v
    letI : NeZero (d * v.val.val) := ⟨Nat.mul_ne_zero (NeZero.ne d) v.val.property.ne_zero⟩
    exact (boundedRow P T m (d * v.val.val) (f v) (hf v)).integrable

end Integration

private abbrev tstRow (E : Finset ℕ) : TestRow E :=
  ⟨.tst, ⟨1, by simp [testDilates]⟩⟩

private def commonWord {Ω : Type u} {κ : ℝ} {N B : ℕ} {a : Table κ N} {E : Finset ℕ}
    (f : Predictions a B E Ω) : Word a Ω :=
  fun y i => avg fun t => f (tstRow E) t y i

private theorem commonWord_admissible {Ω : Type u} [MeasurableSpace Ω] {P : PrefixModel Ω}
    {κ : ℝ} {N B : ℕ} {a : Table κ N} {E : Finset ℕ} (O : Observable P)
    (hk : 0 < κ) (f : Predictions a B E Ω) (hf : Admissible O hk f) :
    ReadableWord O a hk (commonWord f) ∧ ∀ y i, |commonWord f y i| ≤ 1 := by
  refine ⟨fun i => by
    exact @measurable_avg Ω ↥(testPrimes B (scale a) .tst) (information O a hk) _
      (fun t y => f (tstRow E) t y i) (fun t => (hf (tstRow E) t).1 i), fun y i => ?_⟩
  classical
  by_cases h : Nonempty ↥(testPrimes B (scale a) .tst)
  · letI := h
    exact (avg_abs _).trans ((avg_mono fun t => (hf (tstRow E) t).2 y i).trans_eq
      (avg_const (ι := ↥(testPrimes B (scale a) .tst)) 1))
  · letI := not_nonempty_iff.mp h
    simp [commonWord, avg]

private theorem dilate_mem {E : Finset ℕ} {A : TestFamily} {d : ℕ}
    (h : d ∈ testDilates E A) : d ∈ insert 1 E := by
  cases A <;> simp_all [testDilates]

private theorem gap_upper (x y : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |x-y| ≤ 2 := by
  have := abs_add_le x (-y)
  rw [abs_neg, ← sub_eq_add_neg] at this
  linarith

private theorem fixed_table {Ω : Type u} [MeasurableSpace Ω] {P : PrefixModel Ω}
    {κ : ℝ} {N : ℕ+} {B : ℕ} {E : Finset ℕ}
    (L : Block P N) (O : Observable P) (hk : 0 < κ) (a : Table κ N.val)
    (f : Predictions a B E Ω) (hf : Admissible O hk f)
    (A : TestFamily) (d : ℕ+) (hd : d.val ∈ testDilates E A) {δ : ℝ}
    (hs : ∀ (hd' : 0 < d.val), letI : NeZero (N.val * scale a) :=
          ⟨Nat.mul_ne_zero N.property.ne' (by unfold scale; positivity)⟩
        letI : NeZero d.val := ⟨hd'.ne'⟩
        ∀ e : testPrimes B (scale a) A → Word a Ω,
          (∀ v, ReadableWord O a hk (e v)) →
          (∀ v y i, |e v y i| ≤ 2 * (N.val : ℝ) ^ (1 / 8 : ℝ)) →
          (∫ y, |CodingPhaseSingleSpec.discrepancy P.toPrefixData
            (testPrimes B (scale a) A) _ d.val e y| ∂longMeasure (P := P) a L.T) ≤ δ)
    (hp : ∀ (hd' : 0 < d.val), letI : NeZero (N.val * scale a) :=
          ⟨Nat.mul_ne_zero N.property.ne' (by unfold scale; positivity)⟩
        letI : NeZero d.val := ⟨hd'.ne'⟩
        ∀ k : testPrimes B (scale a) A → testPrimes B (scale a) .tst → Word a Ω,
          (∀ v t, ReadableWord O a hk (k v t)) →
          (∀ v t y i, |k v t y i| ≤ 2 * (N.val : ℝ) ^ (1 / 8 : ℝ)) →
          (∫ y, |pairDiscrepancy P.toPrefixData (testPrimes B (scale a) A)
            (testPrimes B (scale a) .tst) _ d.val k y| ∂longMeasure (P := P) a L.T) ≤ δ)
    (hF : (testPrimes B (scale a) A).Nonempty)
    (hG : (testPrimes B (scale a) .tst).Nonempty)
    (hAv : ∀ v : testPrimes B (scale a) A, d.val.Coprime v.val.val)
    (hAt : ∀ (v : testPrimes B (scale a) A) (t : testPrimes B (scale a) .tst),
      (d.val * v.val.val).Coprime t.val.val) :
    let r : TestRow E := ⟨A, ⟨d.val, hd⟩⟩
    0 ≤ commonError L O a B A d (commonWord f) ∧
    commonError L O a B A d (commonWord f) ≤
      predictionError L O a B r d.property .tst f +
      (d.val * predictionError L O a B (tstRow E) (by change 0 < (1 : ℕ); decide) A f +
        predictionError L O a B r d.property .tst f) + δ + δ := by
  classical
  let F := testPrimes B (scale a) A
  let G := testPrimes B (scale a) .tst
  let m := N.val * scale a
  letI : NeZero m := ⟨Nat.mul_ne_zero N.property.ne' (by unfold scale; positivity)⟩
  letI : NeZero d.val := ⟨d.property.ne'⟩
  let r : TestRow E := ⟨A, ⟨d.val, hd⟩⟩
  let T := longCutoff a L.T
  let μ := P.M T
  letI : IsProbabilityMeasure μ := P.probability T
  let z (y : Ω) (i : Fin m) := P.z y + (i.val : ProfiniteInt)
  let U (y : Ω) (i : Fin m) := blockWeight L (z y i)
  let V (y : Ω) (i : Fin m) := word O m y i
  let g := commonWord f
  let e (v : F) y i := U y i * |f r v y i - g y i|
  let k (v : F) (t : G) y i := U y i * |f r v y i - f (tstRow E) t y i|
  have hU y i : 0 ≤ U y i := CodingCode.weight_nonneg L _
  have hUr i : Measurable[CodingBackgroundSpec.information O a hk] (fun y => U y i) :=
    weight_readable L O hk a i
  have hUb i : BoundedAE μ (fun y => U y i) :=
    ⟨aemeasurable_information O a hk T (hUr i), L.M,
      fun y => (abs_of_nonneg (hU y i)).symm ▸ L.weight_le (z y i)⟩
  have hV i : BoundedAE μ (fun y => V y i) := by
    obtain ⟨hm, _, hb⟩ := CodingObservable.letter_properties O ((i.val : ℕ) : ℤ)
    exact ⟨hm.aemeasurable.mono_ac (CodingModel.prefix_absolutelyContinuous P.toPrefixData T),
      1, fun y => hb y⟩
  have hfb (s : TestRow E) v i : BoundedAE μ (fun y => f s v y i) :=
    ⟨aemeasurable_information O a hk T ((hf s v).1 i), 1, fun y => (hf s v).2 y i⟩
  obtain ⟨hgr, hgb⟩ := commonWord_admissible O hk f hf
  have hg i : BoundedAE μ (fun y => g y i) :=
    ⟨aemeasurable_information O a hk T (hgr i), 1, fun y => hgb y i⟩
  have hW (J : Finset Nat.Primes) (hJ : J.Nonempty) i :
      BoundedAE μ (fun y => 1 + CodingAveragedWeightsSpec.weight J (z y i)) := by
    simp_rw [weight_of_nonempty hJ, weight_eq_avg]
    exact (BoundedAE.const 1).add (BoundedAE.mean _ fun p => boundedHit P.toPrefixData T p.val.val i.val)
  have heb v i : BoundedAE μ (fun y => e v y i) :=
    (hUb i).mul (((hfb r v i).sub (hg i)).abs)
  have hkb v t i : BoundedAE μ (fun y => k v t y i) :=
    (hUb i).mul (((hfb r v i).sub (hfb (tstRow E) t i)).abs)
  have hes : (∫ y, |CodingPhaseSingleSpec.discrepancy P.toPrefixData F m d.val e y| ∂μ) ≤ δ :=
    hs d.property e (fun v i => (hUr i).mul (continuous_abs.measurable.comp (((hf r v).1 i).sub (hgr i))))
      (fun v y i => by
        dsimp [e]
        rw [abs_mul, abs_of_nonneg (hU y i), abs_abs]
        calc
          _ ≤ L.M * 2 := mul_le_mul (L.weight_le (z y i))
            (gap_upper _ _ ((hf r v).2 y i) (hgb y i)) (abs_nonneg _)
            (le_trans zero_le_one L.M_ge_one)
          _ ≤ _ := by linarith [L.M_le])
  have hps : (∫ y, |pairDiscrepancy P.toPrefixData F G m d.val k y| ∂μ) ≤ δ :=
    hp d.property k (fun v t i => (hUr i).mul (continuous_abs.measurable.comp (((hf r v).1 i).sub ((hf (tstRow E) t).1 i))))
      (fun v t y i => by
        dsimp [k]
        rw [abs_mul, abs_of_nonneg (hU y i), abs_abs]
        calc
          _ ≤ L.M * 2 := mul_le_mul (L.weight_le (z y i))
            (gap_upper _ _ ((hf r v).2 y i) ((hf (tstRow E) t).2 y i)) (abs_nonneg _)
            (le_trans zero_le_one L.M_ge_one)
          _ ≤ _ := by linarith [L.M_le])
  let J (y : Ω) := rowMean F m d.val (P.z y) (fun _ i => U y i * |V y i - g y i|)
  let X (y : Ω) := rowMean F m d.val (P.z y) (fun v i => U y i *
    (1 + CodingAveragedWeightsSpec.weight G (z y i)) * |V y i - f r v y i|)
  let Y (y : Ω) := rowMean G m 1 (P.z y) (fun t i => U y i *
    (1 + CodingAveragedWeightsSpec.weight F (z y i)) * |V y i - f (tstRow E) t y i|)
  have hJc (v : F) i : BoundedAE μ (fun y => U y i * |V y i - g y i|) :=
    (hUb i).mul (((hV i).sub (hg i)).abs)
  have hXc (v : F) i : BoundedAE μ (fun y => U y i *
      (1 + CodingAveragedWeightsSpec.weight G (z y i)) * |V y i - f r v y i|) :=
    ((hUb i).mul (hW G hG i)).mul (((hV i).sub (hfb r v i)).abs)
  have hYc (t : G) i : BoundedAE μ (fun y => U y i *
      (1 + CodingAveragedWeightsSpec.weight F (z y i)) * |V y i - f (tstRow E) t y i|) :=
    ((hUb i).mul (hW F hF i)).mul (((hV i).sub (hfb (tstRow E) t i)).abs)
  have hJ : Integrable J μ := (boundedRowMean P.toPrefixData T F m d.val _ hJc).integrable
  have hX : Integrable X μ := (boundedRowMean P.toPrefixData T F m d.val _ hXc).integrable
  have hY : Integrable Y μ := (boundedRowMean P.toPrefixData T G m 1 _ hYc).integrable
  have hdi : Integrable (fun y => |CodingPhaseSingleSpec.discrepancy P.toPrefixData
      F m d.val e y|) μ := by
    simp_rw [single_diff]
    apply BoundedAE.integrable
    apply BoundedAE.abs
    exact (boundedRowMean P.toPrefixData T F m d.val e heb).sub
      (BoundedAE.mean _ fun v => BoundedAE.mean _ fun i =>
        (boundedHit P.toPrefixData T d.val i.val).mul (heb v i))
  have hpi : Integrable (fun y => |pairDiscrepancy P.toPrefixData F G m d.val k y|) μ := by
    simp_rw [pair_diff]
    apply BoundedAE.integrable
    apply BoundedAE.abs
    refine BoundedAE.sub ?_ (BoundedAE.mean _ fun v => BoundedAE.mean _ fun t =>
      BoundedAE.mean _ fun i => (boundedHit P.toPrefixData T d.val i.val).mul (hkb v t i))
    apply BoundedAE.mean
    intro v
    apply BoundedAE.mean
    intro t
    letI : NeZero (d.val * v.val.val * t.val.val) :=
      ⟨Nat.mul_ne_zero (Nat.mul_ne_zero d.property.ne' v.val.property.ne_zero)
        t.val.property.ne_zero⟩
    exact boundedRow P.toPrefixData T m _ (k v t) (hkb v t)
  have hY' := hY.const_mul (d.val : ℝ)
  have hcmp := integral_mono hJ (((hX.add (hY'.add hX)).add hdi).add hpi)
    (common_pointwise P.toPrefixData hF hG m d.val hAv hAt U V (f r) (f (tstRow E)) hU)
  rw [integral_add' ((hX.add (hY'.add hX)).add hdi) hpi,
    integral_add' (hX.add (hY'.add hX)) hdi, integral_add' hX (hY'.add hX),
    integral_add' hY' hX, integral_const_mul] at hcmp
  have hJ_eq : (∫ y, J y ∂μ) = commonError L O a B A d g :=
    integral_rowMean P.toPrefixData T F m d.val _ hJc
  have hX_eq : (∫ y, X y ∂μ) = predictionError L O a B r d.property .tst f :=
    integral_rowMean P.toPrefixData T F m d.val _ hXc
  have hY_eq : (∫ y, Y y ∂μ) = predictionError L O a B (tstRow E) (by change 0 < (1 : ℕ); decide) A f :=
    integral_rowMean P.toPrefixData T G m 1 _ hYc
  rw [hJ_eq, hX_eq, hY_eq] at hcmp
  refine ⟨?_, hcmp.trans (add_le_add (add_le_add le_rfl hes) hps)⟩
  rw [← hJ_eq]
  apply integral_nonneg
  intro y
  unfold J rowMean
  apply avg_nonneg
  intro v
  rw [row_eq_avg]
  exact avg_nonneg _ (fun i => mul_nonneg (Ud_pos _ _) (mul_nonneg (hU y i) (abs_nonneg _)))

theorem common_conditional
    (selected : CodingIndividualSpec.selectedStatement.{u}) : commonStatement.{u} := by
  classical
  intro κ hk hk' B hB E hE Ω mΩ P length O L code
  obtain ⟨n₀, a, f, hf, hlim⟩ := selected κ hk hk' B hB E hE O L code
  refine ⟨n₀, a, fun n hn => commonWord (f n hn),
    fun n hn => commonWord_admissible O hk _ (hf n hn), ?_⟩
  intro A hA d hd
  let r : TestRow E := ⟨A, ⟨d.val, hd⟩⟩
  let X (n : ℕ) := if hn : n₀ ≤ n then
    predictionError (L n) O (a n hn) B r d.property .tst (f n hn) else 0
  let Y (n : ℕ) := if hn : n₀ ≤ n then
    predictionError (L n) O (a n hn) B (tstRow E) (by change 0 < (1 : ℕ); decide) A (f n hn) else 0
  have hX : Tendsto X atTop (𝓝 0) := hlim r d.property .tst hA
  have hY : Tendsto Y atTop (𝓝 0) := hlim (tstRow E) (by change 0 < (1 : ℕ); decide) A hA.symm
  have hb : Tendsto (fun n => X n + (d.val * Y n + X n)) atTop (𝓝 0) := by
    simpa using hX.add ((tendsto_const_nhds.mul hY : Tendsto
      (fun n => (d.val : ℝ) * Y n) atTop (𝓝 ((d.val : ℝ) * 0))).add hX)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε / 4
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hlen := code.2.2.1.1
  have hsingle := hlen.eventually (CodingPhase.first O κ hk hk' B hB E hE δ hδ)
  have hpair := hlen.eventually (CodingPhase.pair O κ hk hk' B hB E hE δ hδ)
  have hsep := hlen.eventually (CodingFamilies.separation κ hk hk' B hB)
  have hne := hlen.eventually (CodingFamilies.nonempty κ hk hk' B hB)
  have hdN := hlen.eventually (eventually_ge_atTop d.val)
  filter_upwards [hsingle, hpair, hsep, hne, hdN, eventually_ge_atTop n₀,
      (Metric.tendsto_nhds.mp hb) (ε / 2) (by positivity)] with n hs hp hsep hne hdN hn hb'
  let aa := a n hn
  let FA := CodingFamiliesSpec.Family κ
  have large (A' : TestFamily) (v : testPrimes B (scale aa) A') : d.val < v.val.val := by
    have hh := (hsep aa).2 (Sum.inr (Sum.inr A') : FA) v.val v.property
    exact hdN.trans_lt ((show (length n).val ≤ (2 * (length n).val)^3 by
      calc
        (length n).val ≤ 2 * (length n).val := by omega
        _ ≤ _ := Nat.le_self_pow (by decide) _).trans_lt hh)
  have hdis : Disjoint (testPrimes B (scale aa) A) (testPrimes B (scale aa) .tst) :=
    (hsep aa).1 (.inr (.inr A)) (.inr (.inr .tst)) (by simpa using hA)
  have hcomp := fixed_table (L n) O hk aa (f n hn) (hf n hn) A d hd
    (fun h => hs (length n).property aa (L n).T A d.val h (dilate_mem hd))
    (fun h => hp (length n).property aa (L n).T A .tst hA d.val h (dilate_mem hd))
    (hne.2 aa (.inr (.inr A))) (hne.2 aa (.inr (.inr .tst)))
    (fun v => (large_coprime d.property (large A v)).symm)
    (fun v t => ((large_coprime d.property (large .tst t)).symm).mul_left
      (disjoint_coprime hdis v t))
  simp only [Real.dist_eq, sub_zero, dite_eq_left hn]
  rw [abs_of_nonneg hcomp.1]
  simp only [Real.dist_eq, sub_zero, X, Y, dite_eq_left hn] at hb'
  have hh := (le_abs_self _).trans_lt hb'
  exact hcomp.2.trans_lt
    ((add_lt_add_left (add_lt_add_left hh δ) δ).trans_eq (by unfold δ; ring))

end
end OrdinaryV89.CodingCommonWeight

universe v8_closure_ef9569249cb7c4b1_u0
theorem _root_.«OrdinaryV89».«CodingCommonWeight».«common» : _root_.«OrdinaryV89».«CodingCommonWeightSpec».«commonStatement».{v8_closure_ef9569249cb7c4b1_u0} :=
  @_root_.«OrdinaryV89».«CodingCommonWeight».«common_conditional».{v8_closure_ef9569249cb7c4b1_u0} (@_root_.«OrdinaryV89».«CodingIndividual».«selected».{v8_closure_ef9569249cb7c4b1_u0})
