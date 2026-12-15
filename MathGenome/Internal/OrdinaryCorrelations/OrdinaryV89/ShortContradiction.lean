import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ShortContradiction
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ShortInverse
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.DyadicWindows
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.FiniteInverse
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.DistanceHeights
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Model
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Sel

import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ShortInverse
open Filter MeasureTheory Set
open LocalUniformity (ModelCharacter ShortInterval)
open LocalUniformity.AtomSpec (localCorrelation localUniformity nilsequence)
open scoped BigOperators

namespace OrdinaryV89.ShortContradiction

open private A_le_one from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.DyadicWindows
open private mem_block from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.FiniteInverse
open private finite_characters from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Model

/-- Strong aperiodicity excludes all bounded-conductor witnesses uniformly. -/
private theorem fixedTest_small
    (inverse : ShortInverseSpec.shortInverseStatement.{0, 0})
    {b : ArithmeticSequence} (hb : OneBounded b) (hmul : Multiplicative b) (hD : D b)
    {k : ℕ} (t : FiniteInverse.FixedTest k) {η : ℝ} (hη : 0 < η) :
    ∃ m₀ : ℕ, ∀ᶠ X : ℝ in atTop, ∀ m : ℕ, m₀ ≤ m → (m : ℝ) ≤ Real.log X →
      localUniformity t.observable b X m < η * X * (m : ℝ) := by
  obtain ⟨a, C, X₀, m₀, ha, hC, hinv⟩ := inverse t.basis t.observable t.fixed η hη
  have hheight := (DistanceHeights.heightInvariant b hb a ha).mp hD
  have hunif := (dAtHeight_iff_uniform a b).mp hheight
  let S := {ξ : ModelCharacter | (ξ.character.conductor : ℝ) ≤ C}
  have hS : S.Finite := finite_characters C (by linarith)
  let : Finite S := hS.to_subtype
  have he : ∀ᶠ X : ℝ in atTop, ∀ ξ : S, ∀ τ : ℝ, |τ| ≤ X ^ a →
      C + 1 ≤ pretentiousDistanceSq b (characterTwist ξ.val.character τ) X :=
    eventually_all.mpr fun ξ => hunif ξ.val.level ξ.val.character (C + 1)
  refine ⟨m₀, ?_⟩
  filter_upwards [eventually_ge_atTop X₀, he] with X hX hlarge
  intro m hm hmX
  by_contra! h
  obtain ⟨ξ, τ, hξ, hτ, hdist⟩ := hinv X m b hX hm hmX hb hmul h
  have := hlarge ⟨ξ, hξ⟩ τ hτ
  linarith

private def cell (n : ℕ) : Set ℝ := Ico ((n : ℝ) - 1) n

private theorem floor_of_mem_cell {n : ℕ} {x : ℝ} (hx : x ∈ cell n) :
    ⌊x⌋ = (n : ℤ) - 1 := by
  apply Int.floor_eq_iff.mpr
  push_cast
  exact ⟨hx.1, by linarith [hx.2]⟩

private theorem localCorrelation_of_detection
    {b : ArithmeticSequence} (hb : OneBounded b) {k : ℕ} (t : FiniteInverse.FixedTest k)
    {m n : ℕ} {x c : ℝ} (hx : x ∈ cell n)
    (p : t.space.AdaptedPolynomial)
    (hp : c * (m : ℝ) ≤
      ‖∑ j ∈ (blockInterval m).integers, zeroExtend b ((n : ℤ) + j) *
        nilsequence t.observable p (j + (n : ℤ))‖) :
    c * (m : ℝ) ≤ localCorrelation t.observable b x m := by
  classical
  have hwindow (j : ℤ) : j ∈ (blockInterval m).integers ↔
      (n : ℤ) + j ∈ (ShortInterval.mk x m).integers := by
    rw [mem_block]
    simp only [ShortInterval.integers, Finset.mem_Ioc, Int.floor_add_natCast, floor_of_mem_cell hx]
    omega
  have hs :
      (∑ j ∈ (blockInterval m).integers, zeroExtend b ((n : ℤ) + j) *
        nilsequence t.observable p (j + (n : ℤ))) =
      ∑ j ∈ (ShortInterval.mk x m).integers, zeroExtend b j *
        nilsequence t.observable p j := by
    refine Finset.sum_bij (fun j _ => (n : ℤ) + j) (fun j hj => (hwindow j).mp hj)
      (fun i _ j _ h => add_left_cancel h) ?_ ?_
    · intro j hj
      refine ⟨j - (n : ℤ), (hwindow _).mpr ?_, by omega⟩
      rwa [show (n : ℤ) + (j - (n : ℤ)) = j by omega]
    · intro j _
      rw [add_comm j]
  rw [hs] at hp
  apply hp.trans
  unfold localCorrelation
  refine le_ciSup (f := fun q : t.space.AdaptedPolynomial =>
    ‖∑ j ∈ (ShortInterval.mk x m).integers, zeroExtend b j *
      nilsequence t.observable q j‖) ⟨((ShortInterval.mk x m).integers.card : ℝ), ?_⟩ p
  rintro _ ⟨q, rfl⟩
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ (ShortInterval.mk x m).integers, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (zeroExtend_mem_K b hb j)).trans
        (t.fixed.2.2 _)
    _ = _ := by simp

/-- Remove the first possible start so that every remaining cell lies in the integration range. -/
private theorem many_full_cells
    {b : ArithmeticSequence} (hb : OneBounded b) {s m : ℕ} (hs : 2 ≤ s)
    {ε δ X : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hδε : δ ≤ ε / 8)
    (hX : 1 ≤ X) (hXε : 4 / ε ≤ X) (havg : ε < dyadicCubeAverage s m b X) :
    let good := (Finset.Ioc (⌊X⌋₊ + 1) ⌊2 * X⌋₊).filter (fun n => δ ≤ A s m b n)
    ε / 2 * X ≤ (good.card : ℝ) := by
  classical
  dsimp only
  let starts := Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊
  let full := Finset.Ioc (⌊X⌋₊ + 1) ⌊2 * X⌋₊
  let good := full.filter (fun n => δ ≤ A s m b n)
  change ε / 2 * X ≤ (good.card : ℝ)
  have hsum : ε * X < ∑ n ∈ starts, A s m b n :=
    (lt_div_iff₀ (by linarith : 0 < X)).mp havg
  have hsplit : insert (⌊X⌋₊ + 1) full = starts := by
    apply Finset.insert_Ioc_add_one_left_eq_Ioc
    apply Nat.lt_of_succ_le
    apply Nat.le_floor
    push_cast
    linarith [Nat.floor_le (by linarith : 0 ≤ X)]
  have hnot : ⌊X⌋₊ + 1 ∉ full := by simp [full]
  have hsum' : ε * X < 1 + ∑ n ∈ full, A s m b n := by
    rw [← hsplit, Finset.sum_insert hnot] at hsum
    exact hsum.trans_le (add_le_add (A_le_one hs hb _) le_rfl)
  have hcard : (full.card : ℝ) ≤ 2 * X :=
    (show (full.card : ℝ) ≤ (⌊2 * X⌋₊ : ℝ) from by simp [full, Nat.card_Ioc]).trans
      (Nat.floor_le (by linarith))
  have hbound : (∑ n ∈ full, A s m b n) ≤ (good.card : ℝ) + 2 * X * δ := by
    calc
      _ ≤ ∑ n ∈ full, ((if δ ≤ A s m b n then 1 else 0) + δ) := by
        apply Finset.sum_le_sum
        intro n _
        split_ifs with hn
        · linarith [A_le_one (m := m) hs hb n]
        · linarith [lt_of_not_ge hn]
      _ = (good.card : ℝ) + (full.card : ℝ) * δ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter]
        simp [good]
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right hcard hδ.le)
  have hsmall : 2 * X * δ ≤ ε * X / 4 := by
    nlinarith [mul_le_mul_of_nonneg_left hδε (show 0 ≤ X by linarith)]
  have hlarge : 4 ≤ X * ε := (div_le_iff₀ hε).mp hXε
  linarith

private theorem sum_cell_lower_bound
    (good : Finset ℕ) {r X : ℝ} {g : ℝ → ℝ}
    (hi : IntegrableOn g (Icc X (2 * X))) (hnonneg : ∀ x, 0 ≤ g x)
    (hsub : ∀ n ∈ good, cell n ⊆ Icc X (2 * X))
    (hlower : ∀ n ∈ good, ∀ x ∈ cell n, r ≤ g x) :
    (good.card : ℝ) * r ≤ ∫ x in Icc X (2 * X), g x := by
  have hd : Set.Pairwise (↑good) (fun i j => Disjoint (cell i) (cell j)) := by
    intro i _ j _ hne
    rw [Set.disjoint_left]
    intro x hxi hxj
    exact hne (by have h := (floor_of_mem_cell hxi).symm.trans (floor_of_mem_cell hxj); omega)
  have hu : (⋃ n ∈ good, cell n) ⊆ Icc X (2 * X) :=
    iUnion₂_subset fun n hn => hsub n hn
  calc
    (good.card : ℝ) * r = ∑ _n ∈ good, r := by simp
    _ ≤ ∑ n ∈ good, ∫ x in cell n, g x := by
      apply Finset.sum_le_sum
      intro n hn
      have hconst : IntegrableOn (fun _ : ℝ => r) (cell n) :=
        integrableOn_const (by simp [cell, Real.volume_Ico])
      have h := setIntegral_mono_on hconst (hi.mono_set (hsub n hn))
        (measurableSet_Ico : MeasurableSet (cell n)) (hlower n hn)
      simpa [setIntegral_const, cell, measureReal_def, Real.volume_Ico] using h
    _ = ∫ x in ⋃ n ∈ good, cell n, g x := by
      symm
      exact integral_biUnion_finset good (fun _ _ => measurableSet_Ico) hd
        (fun n hn => hi.mono_set (hsub n hn))
    _ ≤ _ := setIntegral_mono_set hi (ae_of_all _ hnonneg) (ae_of_all _ hu)

/-- The very short interval deduction from Proposition 30.1. -/
theorem primeImpliesLogarithmic_conditional
    (inverse : ShortInverseSpec.shortInverseStatement.{0, 0}) :
    ShortContradictionSpec.primeImpliesLogarithmicStatement := by
  classical
  intro b hb hmul hD s hs
  by_contra hC
  obtain ⟨ε, hε, hdev⟩ := DyadicWindows.dyadicDeviationsOfNotC b hb s hs hC
  let δ := min (ε / 8) (1 / 4)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  obtain ⟨c, m₀, hc, hm₀, L, tests, hdetect⟩ :=
    FiniteInverse.detect s hs δ hδ ((min_le_right _ _).trans_lt (by norm_num))
  let η := ε * c / (4 * ((L : ℝ) + 1))
  have hη : 0 < η := by dsimp [η]; positivity
  choose cutoff hsmall using fun i : Fin L => fixedTest_small inverse hb hmul hD (tests i) hη
  have hsmall' := eventually_all.mpr hsmall
  obtain ⟨Y, hY⟩ := eventually_atTop.mp hsmall'
  obtain ⟨M, hM⟩ := eventually_atTop.mp hdev
  let m := max M (max m₀ (Finset.univ.sup cutoff))
  have hm₀' : m₀ ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
  obtain ⟨X, hX, hexp, havg⟩ :=
    hM m (le_max_left _ _) (max Y (max 1 (4 / ε)))
  have hXY : Y ≤ X := (le_max_left _ _).trans hX
  have hX1 : 1 ≤ X := (le_max_left _ _).trans ((le_max_right _ _).trans hX)
  have hXε : 4 / ε ≤ X := (le_max_right _ _).trans ((le_max_right _ _).trans hX)
  have hmLog : (m : ℝ) ≤ Real.log X :=
    (Real.le_log_iff_exp_le (by linarith)).mpr hexp
  have hmX : (m : ℝ) ≤ X :=
    hmLog.trans ((Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith))
  have hmPos : 0 < (m : ℝ) := Nat.cast_pos.mpr (hm₀.trans_le hm₀')
  let good := (Finset.Ioc (⌊X⌋₊ + 1) ⌊2 * X⌋₊).filter (fun n => δ ≤ A s m b n)
  have hgood : ε / 2 * X ≤ (good.card : ℝ) :=
    many_full_cells hb hs hε hδ (min_le_left _ _) hX1 hXε havg
  let g (x : ℝ) := ∑ i : Fin L, localCorrelation (tests i).observable b x m
  have hi : ∀ i : Fin L, IntegrableOn
      (fun x => localCorrelation (tests i).observable b x m) (Icc X (2 * X)) :=
    fun i => (LocalUniformity.Sel.localCorrelation (tests i).basis (tests i).observable
      (tests i).fixed b hb).2 X m hmPos hmX
  have hig : IntegrableOn g (Icc X (2 * X)) :=
    integrable_finsetSum _ (fun i _ => hi i)
  have hnonneg (i : Fin L) (x : ℝ) : 0 ≤ localCorrelation (tests i).observable b x m :=
    Real.iSup_nonneg (fun _ => norm_nonneg _)
  have hlower : (good.card : ℝ) * (c * (m : ℝ)) ≤
      ∫ x in Icc X (2 * X), g x := by
    apply sum_cell_lower_bound good hig (fun x => Finset.sum_nonneg (fun i _ => hnonneg i x))
    · intro n hn x hx
      have hn' := Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1
      have hstart : X < (⌊X⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one X
      have hnleft : (⌊X⌋₊ : ℝ) + 1 + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hn'.1
      have hnright : (n : ℝ) ≤ 2 * X :=
        (Nat.cast_le.mpr hn'.2).trans (Nat.floor_le (by linarith))
      exact ⟨by linarith [hx.1], hx.2.le.trans hnright⟩
    · intro n hn x hx
      obtain ⟨i, p, hp⟩ := hdetect m hm₀' (fun j => zeroExtend b ((n : ℤ) + j))
        (fun j _ => zeroExtend_mem_K b hb _) (Finset.mem_filter.mp hn).2 (n : ℤ)
      exact (localCorrelation_of_detection hb (tests i) hx p hp).trans
        (Finset.single_le_sum (fun j _ => hnonneg j x) (Finset.mem_univ i))
  have hupper : (∫ x in Icc X (2 * X), g x) ≤ (L : ℝ) * (η * X * (m : ℝ)) := by
    change (∫ x in Icc X (2 * X), ∑ i : Fin L, localCorrelation (tests i).observable b x m) ≤ _
    rw [integral_finsetSum _ (fun i _ => hi i)]
    calc
      _ ≤ ∑ _i : Fin L, η * X * (m : ℝ) := by
        apply Finset.sum_le_sum
        intro i hi'
        exact (hY X hXY i m ((Finset.le_sup (f := cutoff) hi').trans
          ((le_max_right _ _).trans (le_max_right _ _))) hmLog).le
      _ = _ := by simp
  have hfinal := ((mul_le_mul_of_nonneg_right hgood (by positivity : 0 ≤ c * (m : ℝ))).trans
    hlower).trans hupper
  have hden : 0 < (4 * ((L : ℝ) + 1)) := by positivity
  have hηcalc : η * (4 * ((L : ℝ) + 1)) = ε * c := div_mul_cancel₀ _ hden.ne'
  have hfactor : (L : ℝ) * η < ε * c / 2 := by nlinarith
  have hstrict := mul_lt_mul_of_pos_right hfactor (show 0 < X * (m : ℝ) by positivity)
  exact (not_lt_of_ge hfinal) (by convert hstrict using 1 <;> ring)

end OrdinaryV89.ShortContradiction

theorem _root_.«OrdinaryV89».«ShortContradiction».«primeImpliesLogarithmic» : _root_.«OrdinaryV89».«ShortContradictionSpec».«primeImpliesLogarithmicStatement» :=
  @_root_.«OrdinaryV89».«ShortContradiction».«primeImpliesLogarithmic_conditional» (@_root_.«OrdinaryV89».«ShortInverse».«shortInverse».{0, 0})
