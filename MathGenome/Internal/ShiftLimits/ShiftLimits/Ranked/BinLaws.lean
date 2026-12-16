import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Ranked.BinLaws
import MathGenome.Internal.ShiftLimits.ShiftLimits.Ranked.BinIntensity
import MathGenome.Internal.ShiftLimits.ShiftLimits.Ranked.StickIntensity
import Mathlib.Data.Fintype.CardEmbedding
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology
open ShiftLimits.BinLawsSpec

namespace ShiftLimits.BinLaws

noncomputable section

abbrev primeBinCounts := @BinLawsSpec.primeBinCounts
abbrev stickBinCounts := @BinLawsSpec.stickBinCounts

private theorem binMeasurable {r : ℕ} {δ : ℝ} {B : Fin r → Set ℝ}
    (hB : IsBinning δ B) (j : Fin r) : MeasurableSet (B j) := by
  have hp (a b : ℝ) : BinIntensitySpec.pieceDensity δ {a, b} = 0 :=
    measure_union_null (measure_singleton a) (measure_singleton b)
  obtain ⟨a, b, h | h | h | h⟩ := hB.2.2 j
  all_goals rw [h]; first | exact measurableSet_Icc | exact measurableSet_Ico |
    exact measurableSet_Ioc | exact measurableSet_Ioo

private theorem rectangleMeasurable {r : ℕ} {δ : ℝ} {B : Fin r → Set ℝ}
    (hB : IsBinning δ B) (k : Fin r → ℕ) : MeasurableSet (binRectangle B k) := by
  rw [show binRectangle B k = Set.univ.pi (fun i => B (((Fintype.equivFin (Slots k)).symm i).1)) by
    ext x; simp [binRectangle]]
  exact MeasurableSet.univ_pi fun i => binMeasurable hB _

private theorem measurable_stickBinCounts {r : ℕ} {δ : ℝ} {B : Fin r → Set ℝ}
    (hB : IsBinning δ B) : Measurable (stickBinCounts B) := by
  apply Measurable.of_eval
  intro j
  apply measurable_ncard.comp
  refine measurable_pi_iff.mpr fun i => ?_
  apply measurableSet_setOfPred.mp
  exact (binMeasurable hB j).preimage (lp.lipschitzWith_one_eval 1 i).continuous.measurable

private theorem finite_stickBin {r : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {B : Fin r → Set ℝ} (hB : IsBinning δ B) (a : ListsSpec.LengthSequence) (j : Fin r) :
    {i | a i ∈ B j}.Finite := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((tendsto_order.mp (lp.memℓp a).summable_of_one.tendsto_atTop_zero).2 δ hδ)
  apply (finite_lt_nat N).subset
  intro i hi
  exact lt_of_not_ge fun h => (not_lt_of_ge (hN i h).le) (hB.1 j hi).1

/-- Distinct tuples of pieces assigned to specified bins are independent
choices of injections in each bin. -/
private def binEmbeddingsEquiv {r : ℕ} {α : Type*} (k : Fin r → ℕ)
    (S : Fin r → Set α) (hS : Pairwise (fun i j => Disjoint (S i) (S j))) :
    (∀ j, Fin (k j) ↪ S j) ≃
      {e : Fin (Fintype.card (Slots k)) ↪ α //
        ∀ i, e i ∈ S (((Fintype.equivFin (Slots k)).symm i).1)} := by
  let c := Fintype.equivFin (Slots k)
  let f (g : ∀ j, Fin (k j) ↪ S j) (t : Slots k) : α := g t.1 t.2
  have hf (g) : Function.Injective (f g) := by
    rintro ⟨i, u⟩ ⟨j, v⟩ h
    have hij : i = j := by
      by_contra hn
      change (g i u : α) = (g j v : α) at h
      exact Set.disjoint_left.mp (hS hn) (g i u).property (h ▸ (g j v).property)
    subst j
    exact congrArg (Sigma.mk i) ((g i).injective (Subtype.ext h))
  refine
    { toFun := fun g => ⟨⟨f g ∘ c.symm, (hf g).comp c.symm.injective⟩,
        fun i => (g (c.symm i).1 (c.symm i).2).property⟩
      invFun := fun e j =>
        ⟨fun t => ⟨e.1 (c ⟨j, t⟩), by simpa [c] using e.2 (c ⟨j, t⟩)⟩,
          fun u v huv => by
            have he := c.injective (e.1.injective (congrArg Subtype.val huv))
            exact eq_of_heq (Sigma.mk.inj_iff.mp he).2⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro g
    funext j
    ext t
    change f g (c.symm (c ⟨j, t⟩)) = _
    rw [c.symm_apply_apply]
  · intro e
    apply Subtype.ext
    ext i
    change e.1 (c ⟨(c.symm i).1, (c.symm i).2⟩) = e.1 i
    rw [show (⟨(c.symm i).1, (c.symm i).2⟩ : Slots k) = c.symm i by rfl, c.apply_symm_apply]

private theorem card_binEmbeddings {r : ℕ} {α : Type*} (k : Fin r → ℕ)
    (S : Fin r → Set α) (hS : Pairwise (fun i j => Disjoint (S i) (S j)))
    (hfin : ∀ j, (S j).Finite) :
    Nat.card {e : Fin (Fintype.card (Slots k)) ↪ α //
        ∀ i, e i ∈ S (((Fintype.equivFin (Slots k)).symm i).1)} =
      mixedFactorial k (fun j => (S j).ncard) := by
  classical
  let (j : Fin r) : Fintype (S j) := (hfin j).fintype
  rw [← Nat.card_congr (binEmbeddingsEquiv k S hS), Nat.card_eq_fintype_card,
    Fintype.card_pi]
  unfold mixedFactorial
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Fintype.card_embedding_eq, Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

private theorem tsum_one_binEmbeddings {r : ℕ} {α : Type*} (k : Fin r → ℕ)
    (S : Fin r → Set α) (hS : Pairwise (fun i j => Disjoint (S i) (S j)))
    (hfin : ∀ j, (S j).Finite) :
    (∑' e : Fin (Fintype.card (Slots k)) ↪ α,
      @ite ℝ≥0∞ (∀ i, e i ∈ S (((Fintype.equivFin (Slots k)).symm i).1)) (Classical.propDecidable _) 1 0)
      = (mixedFactorial k (fun j => (S j).ncard) : ℝ≥0∞) := by
  classical
  let T := {e : Fin (Fintype.card (Slots k)) ↪ α |
    ∀ i, e i ∈ S (((Fintype.equivFin (Slots k)).symm i).1)}
  let (j : Fin r) : Fintype (S j) := (hfin j).fintype
  let : Finite T := Finite.of_equiv _ (binEmbeddingsEquiv k S hS)
  have hT : T.Finite := Set.toFinite T
  calc
    _ = ∑' e : T, (1 : ℝ≥0∞) := by
      exact (tsum_subtype T (fun _ => (1 : ℝ≥0∞))).symm
    _ = (T.ncard : ℝ≥0∞) := by
      let : Fintype T := hT.fintype
      rw [tsum_fintype]
      simp [← Nat.card_eq_fintype_card]
    _ = _ := by
      exact congrArg (fun n : ℕ => (n : ℝ≥0∞)) (card_binEmbeddings k S hS hfin)

private theorem stick_tuple_eq {r : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {B : Fin r → Set ℝ} (hB : IsBinning δ B) (k : Fin r → ℕ)
    (a : ListsSpec.LengthSequence) :
    ListsSpec.lengthTupleMeasure δ _ a (binRectangle B k) =
      (mixedFactorial k (stickBinCounts B a) : ℝ≥0∞) := by
  classical
  let S (j : Fin r) := {i | a i ∈ B j}
  have hS : Pairwise (fun i j => Disjoint (S i) (S j)) := by
    intro i j hij
    exact (hB.2.1 hij).preimage a
  change _ = (mixedFactorial k (fun j => (S j).ncard) : ℝ≥0∞)
  rw [← tsum_one_binEmbeddings k S hS (finite_stickBin hδ hB a)]
  rw [ListsSpec.lengthTupleMeasure, Measure.sum_apply _ (rectangleMeasurable hB k)]
  apply tsum_congr
  intro e
  by_cases he : ∀ i, e i ∈ S (((Fintype.equivFin (Slots k)).symm i).1)
  · have hcut : ∀ i, δ < a (e i) := fun i => (hB.1 _ (he i)).1
    simp [hcut, he, Measure.dirac_apply' _ (rectangleMeasurable hB k),
      show (fun i => a (e i)) ∈ binRectangle B k from he]
  · have hrect : (fun i => a (e i)) ∉ binRectangle B k := he
    by_cases hcut : ∀ i, δ < a (e i) <;>
      simp [hcut, he, Measure.dirac_apply' _ (rectangleMeasurable hB k),
        hrect]

open private mem_largePrimes from MathGenome.Internal.ShiftLimits.ShiftLimits.Ranked.BinIntensity

private theorem prime_tuple_eq {r : ℕ} {δ : ℝ} {B : Fin r → Set ℝ} (hB : IsBinning δ B)
    (k : Fin r → ℕ) {N n : ℕ} (hn : 0 < n) (hnN : n ≤ N) :
    BinIntensitySpec.distinctTupleCount δ N _ n (binRectangle B k) =
      (mixedFactorial k (primeBinCounts B N n) : ℝ≥0∞) := by
  classical
  let α := ↥(BinIntensitySpec.largePrimes δ N)
  let s := Fintype.card (Slots k)
  let j (i : Fin s) := ((Fintype.equivFin (Slots k)).symm i).1
  let S (t : Fin r) : Set α := {p | (p : ℕ) ∣ n ∧ BinIntensitySpec.piece N p ∈ B t}
  have hS : Pairwise (fun i j => Disjoint (S i) (S j)) :=
    fun _ _ hij => Set.disjoint_left.mpr fun _ hp hq =>
      Set.disjoint_left.mp (hB.2.1 hij) hp.2 hq.2
  have hcard (t : Fin r) : (S t).ncard = primeBinCounts B N n t := by
    let T : Finset ℕ := n.primeFactors.filter (fun p => BinIntensitySpec.piece N p ∈ B t)
    change (S t).ncard = T.card
    have hmem (p : ℕ) : p ∈ T ↔ p.Prime ∧ p ∣ n ∧ BinIntensitySpec.piece N p ∈ B t := by
      simp [T, Nat.mem_primeFactors, hn.ne', and_assoc]
    let e : S t ≃ (T : Set ℕ) :=
      { toFun := fun p => ⟨p.1.1, (hmem _).mpr
          ⟨(mem_largePrimes.mp p.1.property).2.1, p.2.1, p.2.2⟩⟩
        invFun := fun p => by
          obtain ⟨hp, hd, hb⟩ := (hmem p).mp p.property
          exact ⟨⟨p, mem_largePrimes.mpr
            ⟨(Nat.le_of_dvd hn hd).trans hnN, hp, (hB.1 _ hb).1⟩⟩, hd, hb⟩
        left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
        right_inv := fun _ => Subtype.ext rfl }
    rw [← Nat.card_coe_set_eq, Nat.card_congr e, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  rw [← show (fun t => (S t).ncard) = primeBinCounts B N n from funext hcard,
    ← tsum_one_binEmbeddings k S hS (fun _ => Set.toFinite _)]
  rw [BinIntensitySpec.distinctTupleCount, Measure.finsetSum_apply,
    tsum_fintype]
  let T : Finset (Fin s → α) := Finset.univ.filter
    (fun q => Function.Injective q ∧ ∀ i, q i ∈ S (j i))
  let E : Finset (Fin s ↪ α) := Finset.univ.filter (fun q => ∀ i, q i ∈ S (j i))
  calc
    _ = (T.card : ℝ≥0∞) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro q _
      by_cases hq : Function.Injective q ∧ ∀ i, (q i : ℕ) ∣ n
      · have he : (∀ i, q i ∈ S (j i)) ↔ (fun i => BinIntensitySpec.piece N (q i)) ∈
            binRectangle B k := by
          exact ⟨fun h i => (h i).2, fun h i => ⟨hq.2 i, h i⟩⟩
        simp [hq, he, Measure.dirac_apply' _ (rectangleMeasurable hB k), Set.indicator_apply]
      · have he : ¬ (Function.Injective q ∧ ∀ i, q i ∈ S (j i)) :=
          fun h => hq ⟨h.1, fun i => (h.2 i).1⟩
        simp [hq, he]
    _ = (E.card : ℝ≥0∞) := by
      congr 1
      symm
      refine Finset.card_bij (s := E) (t := T) (fun q _ => (q : Fin s → α)) ?_ ?_ ?_
      · intro q hq
        simpa [T, q.injective, E] using hq
      · intro q _ p _ h
        exact DFunLike.coe_injective h
      · intro q hq
        have h : Function.Injective q ∧ ∀ i, q i ∈ S (j i) := by simpa [T] using hq
        exact ⟨⟨q, h.1⟩, by simpa [E] using h.2, rfl⟩
    _ = _ := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
      push_cast
      apply Finset.sum_congr rfl
      intro q _
      change (if ∀ i, q i ∈ S (j i) then (1 : ℝ≥0∞) else 0) =
        @ite ℝ≥0∞ (∀ i, q i ∈ S (j i)) (Classical.propDecidable _) 1 0
      by_cases h : ∀ i, q i ∈ S (j i)
      · rw [ite_eq_left h, ite_eq_left h]
      · rw [ite_eq_right h, ite_eq_right h]

private theorem primeMoment_eq {r : ℕ} {δ : ℝ} {B : Fin r → Set ℝ} (hB : IsBinning δ B)
    (k : Fin r → ℕ) (N : ℕ) :
    primeMoment B k N = BinIntensitySpec.distinctTupleMean δ N _ (binRectangle B k) := by
  rw [primeMoment, BinIntensitySpec.distinctTupleMean, Measure.smul_apply, smul_eq_mul,
    Measure.finsetSum_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro n hn
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hn
  exact (prime_tuple_eq hB k h1 h2).symm

open private piece_le_of_le density_finite density_nullSingleton distinctCount_finite
  from MathGenome.Internal.ShiftLimits.ShiftLimits.Ranked.BinIntensity

private theorem primeBins_bound {r : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {B : Fin r → Set ℝ} (hB : IsBinning δ B) {N n : ℕ}
    (hN : 1 < N) (hn : 0 < n) (hnN : n ≤ N) (j : Fin r) :
    primeBinCounts B N n j ≤ ⌊δ⁻¹⌋₊ := by
  classical
  let T := n.primeFactors.filter (fun p => BinIntensitySpec.piece N p ∈ B j)
  let P := ∏ p ∈ T, p
  have hd : P ∣ n :=
    (Finset.prod_dvd_prod_of_subset T n.primeFactors id (Finset.filter_subset _ _)).trans
      (Nat.prod_primeFactors_dvd n)
  have hP : 0 < P := Nat.pos_of_dvd_of_pos hd hn
  have hpiece : ∑ p ∈ T, BinIntensitySpec.piece N p = BinIntensitySpec.piece N P := by
    unfold BinIntensitySpec.piece
    rw [← Finset.sum_div, ← Real.log_prod, Nat.cast_prod]
    intro p hp
    exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).ne_zero
  have hmul : (T.card : ℝ) * δ ≤ 1 := calc
    _ = ∑ _ ∈ T, δ := by simp
    _ ≤ ∑ p ∈ T, BinIntensitySpec.piece N p :=
      Finset.sum_le_sum fun p hp => (hB.1 j (Finset.mem_filter.mp hp).2).1.le
    _ = _ := hpiece
    _ ≤ 1 := piece_le_of_le hN hP ((Nat.le_of_dvd hn hd).trans hnN)
  exact Nat.le_floor (by rw [inv_eq_one_div]; exact (le_div_iff₀ hδ).2 hmul)

private theorem stickBins_bound {r : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {B : Fin r → Set ℝ} (hB : IsBinning δ B) :
    ∀ᵐ a ∂(ListsSpec.poissonDirichletOne : Measure ListsSpec.LengthSequence),
      ∀ j, stickBinCounts B a j ≤ ⌊δ⁻¹⌋₊ := by
  classical
  have hm (i : ℕ) : Measurable (fun a : ListsSpec.LengthSequence => a i) :=
    (lp.lipschitzWith_one_eval 1 i).continuous.measurable
  have hsum : ∀ᵐ a ∂(ListsSpec.poissonDirichletOne : Measure ListsSpec.LengthSequence),
      (∑' i, a i) = 1 :=
    (mem_ae_iff_prob_eq_one (measurableSet_eq_fun (Measurable.tsum hm) measurable_const)).2
      ShiftLimits.poissonDirichletOne_mass_one
  have hnonnegSet : MeasurableSet {a : ListsSpec.LengthSequence | ∀ i, 0 ≤ a i} := by
    rw [show {a : ListsSpec.LengthSequence | ∀ i, 0 ≤ a i} =
      ⋂ i, {a : ListsSpec.LengthSequence | 0 ≤ a i} by ext a; simp]
    exact MeasurableSet.iInter fun i => measurableSet_le measurable_const (hm i)
  have hnn : ∀ᵐ a ∂(ListsSpec.poissonDirichletOne : Measure ListsSpec.LengthSequence),
      ∀ i, 0 ≤ a i := by
    apply (mem_ae_iff_prob_eq_one hnonnegSet).2
    rw [ShiftLimits.poissonDirichletOne_apply hnonnegSet]
    apply (mem_ae_iff_prob_eq_one
      (hnonnegSet.preimage (ShiftLimits.measurable_rankedLengths.comp
        ShiftLimits.measurable_stickLengths))).1
    filter_upwards [ShiftLimits.ae_stickInputs_mem_openUnitInterval] with v hv
    have hc (i : ℕ) : v i ∈ Icc (0 : ℝ) 1 := ⟨(hv i).1.le, (hv i).2.le⟩
    exact ShiftLimits.rankedLengths_nonneg (ShiftLimits.stickLengths_memℓp hc)
      (ShiftLimits.stickLengths_nonneg hc)
  filter_upwards [hsum, hnn] with a ha hn j
  let T := (finite_stickBin hδ hB a j).toFinset
  have hmul : (T.card : ℝ) * δ ≤ 1 := calc
    _ = ∑ _ ∈ T, δ := by simp
    _ ≤ ∑ i ∈ T, a i := Finset.sum_le_sum fun i hi =>
      (hB.1 j ((Set.Finite.mem_toFinset (finite_stickBin hδ hB a j)).mp hi)).1.le
    _ ≤ ∑' i, a i :=
      (lp.memℓp a).summable_of_one.sum_le_tsum _ (fun i _ => hn i)
    _ = _ := ha
  change {i | a i ∈ B j}.ncard ≤ ⌊δ⁻¹⌋₊
  rw [Set.ncard_eq_toFinset_card _ (finite_stickBin hδ hB a j)]
  exact Nat.le_floor (by rw [inv_eq_one_div]; exact (le_div_iff₀ hδ).2 hmul)

private theorem lintegral_pi_prod (s : ℕ) (μ : Fin s → Measure ℝ)
    [∀ i, SigmaFinite (μ i)] (f : Fin s → ℝ → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    (∫⁻ x, ∏ i, f i (x i) ∂Measure.pi μ) =
      ∏ i, ∫⁻ t, f i t ∂μ i := by
  induction s with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty, lintegral_const, one_mul]
    rw [Measure.pi_univ]
    simp
  | succ s ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (s + 1) => ℝ) 0
    have hp := measurePreserving_piFinSuccAbove μ (0 : Fin (s + 1))
    let g (z : ℝ × (Fin s → ℝ)) :=
      f 0 z.1 * ∏ i : Fin s, f ((0 : Fin (s + 1)).succAbove i) (z.2 i)
    have heq (x : Fin (s + 1) → ℝ) : (∏ i, f i (x i)) = g (e x) := by
      rw [Fin.prod_univ_succAbove _ (0 : Fin (s + 1))]
      rfl
    simp_rw [heq]
    rw [← hp.lintegral_map_equiv g e]
    unfold g
    have hm : Measurable fun x : Fin s → ℝ =>
        ∏ i : Fin s, f ((0 : Fin (s + 1)).succAbove i) (x i) :=
      Finset.measurable_prod _ fun i _ => (hf _).comp (measurable_pi_apply i)
    rw [lintegral_prod_mul (hf 0).aemeasurable hm.aemeasurable,
      ih (fun i => μ ((0 : Fin (s + 1)).succAbove i))
        (fun i => f ((0 : Fin (s + 1)).succAbove i)) (fun i => hf _),
      Fin.prod_univ_succAbove _ (0 : Fin (s + 1))]

private theorem simplexIntensity_eq (δ : ℝ) (s : ℕ) [Fact (0 < δ)] [Fact (δ < 1)] :
    BinIntensitySpec.simplexIntensity δ s = StickIntensitySpec.simplexIntensity δ s := by
  classical
  let C := Ioc δ (1 : ℝ)
  let f (t : ℝ) : ℝ≥0∞ := ENNReal.ofReal t⁻¹
  have hf : Measurable f := (ENNReal.measurable_ofReal.comp measurable_inv)
  let ρ : Measure (Fin s → ℝ) := Measure.pi (fun _ => (volume : Measure ℝ).restrict C)
  have hd : Measure.pi (fun _ : Fin s => BinIntensitySpec.pieceDensity δ) =
      ρ.withDensity (fun x => ∏ i, f (x i)) := by
    let : IsFiniteMeasure (BinIntensitySpec.pieceDensity δ) := density_finite δ
    apply Measure.pi_eq
    intro E hE
    rw [withDensity_apply _ (MeasurableSet.univ_pi hE)]
    change (∫⁻ x, ∏ i, f (x i) ∂ρ.restrict (Set.univ.pi E)) = _
    rw [show ρ.restrict (Set.univ.pi E) =
        Measure.pi (fun i => ((volume : Measure ℝ).restrict C).restrict (E i)) from
          Measure.restrict_pi_pi _ _, lintegral_pi_prod s _ _ (fun _ => hf)]
    apply Finset.prod_congr rfl
    intro i _
    exact (withDensity_apply f (hE i)).symm
  have hρ : ρ = (volume : Measure (Fin s → ℝ)).restrict (Set.univ.pi fun _ => C) := by
    rw [volume_pi, Measure.restrict_pi_pi]
  let D : Set (Fin s → ℝ) := {x | ∑ i, x i < 1}
  have hD : MeasurableSet D := measurableSet_lt (by fun_prop) measurable_const
  change (Measure.pi (fun _ : Fin s => BinIntensitySpec.pieceDensity δ)).restrict D = _
  rw [hd, hρ, restrict_withDensity hD, Measure.restrict_restrict hD,
    ← withDensity_indicator (hD.inter (MeasurableSet.univ_pi fun _ => measurableSet_Ioc))]
  unfold StickIntensitySpec.simplexIntensity
  congr 1
  funext x
  have hmem : x ∈ D ∩ Set.univ.pi (fun _ => C) ↔ (∀ i, δ < x i) ∧ ∑ i, x i < 1 := by
    constructor
    · intro h
      exact ⟨fun i => (h.2 i (Set.mem_univ i)).1, h.1⟩
    · intro h
      refine ⟨h.2, fun i _ => ⟨h.1 i, ?_⟩⟩
      have hnonneg (j : Fin s) : 0 ≤ x j := (Fact.out : 0 < δ).le.trans (h.1 j).le
      exact (Finset.single_le_sum (fun j _ => hnonneg j) (Finset.mem_univ i)).trans h.2.le
  by_cases h : (∀ i, δ < x i) ∧ ∑ i, x i < 1
  · rw [Set.indicator_of_mem (hmem.mpr h), ite_eq_left h]
    apply Finset.prod_congr rfl
    intro i _
    exact ENNReal.ofReal_inv_of_pos ((Fact.out : 0 < δ).trans (h.1 i))
  · rw [Set.indicator_of_notMem (fun hm => h (hmem.mp hm)), ite_eq_right h]

private theorem bin_frontier_null {r : ℕ} {δ : ℝ} {B : Fin r → Set ℝ}
    (hB : IsBinning δ B) (j : Fin r) :
    BinIntensitySpec.pieceDensity δ (frontier (B j)) = 0 := by
  let : NullSingletonClass (BinIntensitySpec.pieceDensity δ) := density_nullSingleton δ
  have hp (a b : ℝ) : BinIntensitySpec.pieceDensity δ {a, b} = 0 :=
    measure_union_null (measure_singleton a) (measure_singleton b)
  obtain ⟨a, b, h | h | h | h⟩ := hB.2.2 j
  all_goals rw [h]
  · by_cases hab : a ≤ b
    · rw [frontier_Icc hab]; exact hp a b
    · simp [Icc_eq_empty_of_lt (lt_of_not_ge hab)]
  · by_cases hab : a < b
    · rw [frontier_Ico hab]; exact hp a b
    · simp [Ico_eq_empty hab]
  · by_cases hab : a < b
    · rw [frontier_Ioc hab]; exact hp a b
    · simp [Ioc_eq_empty hab]
  · by_cases hab : a < b
    · rw [frontier_Ioo hab]; exact hp a b
    · simp [Ioo_eq_empty hab]

private theorem rectangle_frontier_null {r : ℕ} {δ : ℝ} {B : Fin r → Set ℝ}
    [Fact (0 < δ)] [Fact (δ < 1)] (hB : IsBinning δ B) (k : Fin r → ℕ) :
    BinIntensitySpec.simplexIntensity δ _ (frontier (binRectangle B k)) = 0 := by
  let s := Fintype.card (Slots k)
  let E (i : Fin s) := B (((Fintype.equivFin (Slots k)).symm i).1)
  let A (i : Fin s) : Set (Fin s → ℝ) := (fun x => x i) ⁻¹' E i
  let U := ⋃ i, (fun x : Fin s → ℝ => x i) ⁻¹' frontier (E i)
  have hR : binRectangle B k = ⋂ i, A i := by ext x; simp [binRectangle, A, E, s]
  have hsub : frontier (binRectangle B k) ⊆ U := by
    intro x hx
    by_contra hxU
    refine hx.2 ?_
    rw [hR, interior_iInter_of_finite]
    refine Set.mem_iInter.mpr fun i => ?_
    have hc : x ∈ closure (A i) := closure_mono (hR ▸ Set.iInter_subset A i) hx.1
    by_contra hi
    have hcont : Continuous (fun y : Fin s → ℝ => y i) := continuous_apply i
    have hf := hcont.frontier_preimage_subset (E i)
    have hh := hf (show x ∈ frontier (A i) from ⟨hc, hi⟩)
    exact hxU (Set.mem_iUnion.mpr ⟨i, hh⟩)
  let : IsFiniteMeasure (BinIntensitySpec.pieceDensity δ) := density_finite δ
  have hU : (Measure.pi (fun _ : Fin s => BinIntensitySpec.pieceDensity δ)) U = 0 :=
    measure_iUnion_null fun i => Measure.pi_eval_preimage_null _ (bin_frontier_null hB _)
  apply measure_mono_null hsub
  exact le_antisymm ((Measure.restrict_apply_le _ _).trans_eq hU) zero_le

open private finite_self_eq_normalized from MathGenome.Internal.ShiftLimits.ShiftLimits.Ranked.BinIntensity

private theorem finiteMeasure_apply_tendsto {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [Nonempty X] [HasOuterApproxClosed X] {μ : ℕ → FiniteMeasure X} {ν : FiniteMeasure X}
    (h : Tendsto μ atTop (𝓝 ν)) {A : Set X} (hA : (ν : Measure X) (frontier A) = 0) :
    Tendsto (fun N => (μ N : Measure X) A) atTop (𝓝 ((ν : Measure X) A)) := by
  have hm := ENNReal.tendsto_coe.mpr h.mass
  by_cases hν : ν = 0
  · have ht : Tendsto (fun N => ((μ N).mass : ℝ≥0∞)) atTop (𝓝 0) := by simpa [hν] using hm
    rw [hν, FiniteMeasure.toMeasure_zero]
    change Tendsto _ _ (𝓝 0)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => zero_le)
      (fun N => by
        rw [FiniteMeasure.ennreal_mass]
        exact measure_mono (Set.subset_univ _))
  · have hnull : (ν.normalize : Measure X) (frontier A) = 0 := by
      rw [finite_self_eq_normalized, mul_eq_zero] at hA
      exact hA.resolve_left (ENNReal.coe_ne_zero.mpr ((FiniteMeasure.mass_nonzero_iff ν).mpr hν))
    have hnorm := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
      (FiniteMeasure.tendsto_normalize_of_tendsto h hν) hnull
    simpa only [← finite_self_eq_normalized] using ENNReal.Tendsto.mul hm (Or.inr (measure_ne_top _ _)) hnorm
      (Or.inr ENNReal.coe_ne_top)

private theorem stickIntensity_zero_order (δ : ℝ) {s : ℕ} (hs : s = 0)
    (A : Set (Fin s → ℝ)) (hA : A = Set.univ) :
    (∫⁻ a, ListsSpec.lengthTupleMeasure δ s a A
      ∂(ListsSpec.poissonDirichletOne : Measure ListsSpec.LengthSequence)) =
      BinIntensitySpec.simplexIntensity δ s A := by
  subst s
  subst A
  have hzero (a : ListsSpec.LengthSequence) :
      ListsSpec.lengthTupleMeasure δ 0 a = Measure.dirac (fun i => Fin.elim0 i) :=
    ShiftLimits.lengthTupleMeasure_zero δ a
  simp [hzero, BinIntensitySpec.simplexIntensity]

private theorem stickMoment_eq {r : ℕ} {δ : ℝ} [Fact (0 < δ)] [Fact (δ < 1)]
    {B : Fin r → Set ℝ} (hB : IsBinning δ B) (k : Fin r → ℕ) :
    stickMoment B k = BinIntensitySpec.simplexIntensity δ _ (binRectangle B k) := by
  rw [stickMoment]
  simp_rw [← stick_tuple_eq (Fact.out : 0 < δ) hB k]
  by_cases hs : Fintype.card (Slots k) = 0
  · apply stickIntensity_zero_order δ hs
    ext x
    have hi : IsEmpty (Fin (Fintype.card (Slots k))) := by rw [hs]; infer_instance
    simp [binRectangle]
  · rw [simplexIntensity_eq]
    exact ShiftLimits.poissonDirichletOne_factorialIntensity δ _ Fact.out Fact.out
      (Nat.pos_of_ne_zero hs) _ (rectangleMeasurable hB k)

theorem factorialMoments : BinLawsSpec.factorialMomentsStatement := by
  intro δ r B hδ hδ₁ hB k
  let : Fact (0 < δ) := ⟨hδ⟩
  let : Fact (δ < 1) := ⟨hδ₁⟩
  refine ⟨fun N _ => primeMoment_eq hB k N, stickMoment_eq hB k, ?_⟩
  change Tendsto (fun N => primeMoment B k N) atTop (𝓝 (stickMoment B k))
  simp_rw [primeMoment_eq hB k, stickMoment_eq hB k]
  let s := Fintype.card (Slots k)
  let (N n : ℕ) : IsFiniteMeasure (BinIntensitySpec.distinctTupleCount δ N s n) :=
    distinctCount_finite δ N s n
  let (N : ℕ) : IsFiniteMeasure (BinIntensitySpec.distinctTupleMean δ N s) := by
    unfold BinIntensitySpec.distinctTupleMean
    by_cases hN : N = 0
    · rw [hN]
      simpa using (inferInstance : IsFiniteMeasure (0 : Measure (Fin s → ℝ)))
    · apply Measure.smul_finite
      exact ENNReal.inv_ne_top.mpr (by exact_mod_cast hN)
  let : IsFiniteMeasure (BinIntensitySpec.pieceDensity δ) := density_finite δ
  let ν : FiniteMeasure (Fin s → ℝ) :=
    ⟨BinIntensitySpec.simplexIntensity δ s, by
      unfold BinIntensitySpec.simplexIntensity
      infer_instance⟩
  let μ (N : ℕ) : FiniteMeasure (Fin s → ℝ) := ⟨BinIntensitySpec.distinctTupleMean δ N s, inferInstance⟩
  have ht : Tendsto μ atTop (𝓝 ν) := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr
    (BinIntensity.distinctTupleMeanLimit δ hδ hδ₁ s)
  exact finiteMeasure_apply_tendsto ht (rectangle_frontier_null hB k)

private abbrev Box (r M : ℕ) := Fin r → Fin (M + 1)

private def coordinates {r M : ℕ} (x : Box r M) : Fin r → ℕ :=
  fun i => x i

private theorem coordinates_injective {r M : ℕ} :
    Function.Injective (coordinates (r := r) (M := M)) := by
  intro x y h
  exact funext fun i => Fin.ext (congrFun h i)

private theorem in_box {r M : ℕ} {x : Fin r → ℕ} (hx : ∀ i, x i ≤ M) :
    ∃ y : Box r M, coordinates y = x :=
  ⟨fun i => ⟨x i, Nat.lt_succ_of_le (hx i)⟩, rfl⟩

private theorem sum_box_fiber {R : Type*} [AddCommMonoid R] {r M : ℕ}
    (c : (Fin r → ℕ) → R) {x : Fin r → ℕ} (hx : ∀ i, x i ≤ M) :
    (∑ y : Box r M, if x = coordinates y then c (coordinates y) else 0) = c x := by
  classical
  obtain ⟨y, hy⟩ := in_box hx
  subst x
  rw [Finset.sum_eq_single y]
  · simp
  · intro z _ hz
    exact ite_eq_right (fun h => hz (coordinates_injective h.symm))
  · simp

private theorem primeMoment_box {r M : ℕ} (B : Fin r → Set ℝ) (k : Fin r → ℕ) (N : ℕ)
    (h : ∀ n ∈ Finset.Icc 1 N, ∀ i, primeBinCounts B N n i ≤ M) :
    (primeMoment B k N).toReal =
      ∑ y : Box r M, (mixedFactorial k (coordinates y) : ℝ) *
        primePointMass B (coordinates y) N := by
  classical
  rw [primeMoment, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_sum (fun _ _ => ENNReal.natCast_ne_top _)]
  simp only [ENNReal.toReal_natCast]
  trans (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ∑ y : Box r M,
      if primeBinCounts B N n = coordinates y then (mixedFactorial k (coordinates y) : ℝ) else 0
  · congr 1
    exact Finset.sum_congr rfl fun n hn =>
      (sum_box_fiber (fun x => (mixedFactorial k x : ℝ)) (h n hn)).symm
  · rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    rw [← Finset.sum_filter, Finset.sum_const]
    simp [primePointMass, div_eq_mul_inv]
    ring

private theorem stickMoment_box {r M : ℕ} {δ : ℝ} {B : Fin r → Set ℝ} (hB : IsBinning δ B)
    (k : Fin r → ℕ) (h : ∀ᵐ a ∂(ListsSpec.poissonDirichletOne : Measure ListsSpec.LengthSequence),
      ∀ i, stickBinCounts B a i ≤ M) :
    stickMoment B k = ∑ y : Box r M, (mixedFactorial k (coordinates y) : ℝ≥0∞) *
      (ListsSpec.poissonDirichletOne : Measure ListsSpec.LengthSequence)
        {a | stickBinCounts B a = coordinates y} := by
  classical
  let E (y : Box r M) : Set ListsSpec.LengthSequence := {a | stickBinCounts B a = coordinates y}
  have hE (y : Box r M) : MeasurableSet (E y) :=
    measurableSet_eq_fun (measurable_stickBinCounts hB) measurable_const
  let g (y : Box r M) : ListsSpec.LengthSequence → ℝ≥0∞ :=
    (E y).indicator (fun _ => (mixedFactorial k (coordinates y) : ℝ≥0∞))
  have hg (y : Box r M) : Measurable (g y) := measurable_const.indicator (hE y)
  unfold stickMoment
  calc
    _ = ∫⁻ a, ∑ y : Box r M, g y a
        ∂(ListsSpec.poissonDirichletOne : Measure ListsSpec.LengthSequence) := by
      apply lintegral_congr_ae
      filter_upwards [h] with a ha
      simpa only [g, Set.indicator_apply, E, Set.mem_ofPred_eq] using
        (sum_box_fiber (fun x => (mixedFactorial k x : ℝ≥0∞)) ha).symm
    _ = _ := by
      rw [lintegral_finsetSum _ (fun y _ => hg y)]
      exact Finset.sum_congr rfl fun y _ => lintegral_indicator_const (hE y) _

private theorem stickMoment_box_real {r M : ℕ} {δ : ℝ} {B : Fin r → Set ℝ} (hB : IsBinning δ B)
    (k : Fin r → ℕ) (h : ∀ᵐ a ∂(ListsSpec.poissonDirichletOne : Measure ListsSpec.LengthSequence),
      ∀ i, stickBinCounts B a i ≤ M) :
    (stickMoment B k).toReal =
      ∑ y : Box r M, (mixedFactorial k (coordinates y) : ℝ) *
        stickPointMass B (coordinates y) := by
  rw [stickMoment_box hB k h, ENNReal.toReal_sum]
  · simp [stickPointMass, measureReal_def, ENNReal.toReal_mul]
  · exact fun y _ => ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (measure_ne_top _ _)

private theorem mixedFactorial_ne_zero {r : ℕ} {x y : Fin r → ℕ}
    (h : mixedFactorial x y ≠ 0) (i : Fin r) : x i ≤ y i := by
  by_contra! hlt
  exact h (Finset.prod_eq_zero (Finset.mem_univ i) (Nat.descFactorial_eq_zero_iff_lt.mpr hlt))

/-- The factorial-moment matrix on the finite box is triangular with a
strictly positive diagonal. Back substitution works for a converging family
of moment vectors and, by the constant case, gives uniqueness. -/
private theorem tendsto_of_factorialMoments {r M : ℕ} {p : ℕ → Box r M → ℝ} {q : Box r M → ℝ}
    (h : ∀ k : Box r M, Tendsto
      (fun N => ∑ y : Box r M, (mixedFactorial (coordinates k) (coordinates y) : ℝ) * p N y)
      atTop (𝓝 (∑ y : Box r M, (mixedFactorial (coordinates k) (coordinates y) : ℝ) * q y))) :
    ∀ x, Tendsto (fun N => p N x) atTop (𝓝 (q x)) := by
  classical
  let rank (x : Box r M) := ∑ i : Fin r, (M - (x i : ℕ))
  intro x
  induction x using (measure rank).wf.induction with
  | h x ih =>
    let c (y : Box r M) : ℝ := mixedFactorial (coordinates x) (coordinates y)
    have hc : c x ≠ 0 := by
      have hh : 0 < mixedFactorial (coordinates x) (coordinates x) :=
        Finset.prod_pos fun _ _ => Nat.descFactorial_pos.mpr le_rfl
      dsimp [c]
      exact_mod_cast hh.ne'
    have hrest : Tendsto (fun N => ∑ y ∈ Finset.univ.erase x, c y * p N y)
        atTop (𝓝 (∑ y ∈ Finset.univ.erase x, c y * q y)) := by
      apply tendsto_finsetSum
      intro y hy
      by_cases hcy : c y = 0
      · simp [hcy]
      · have hle (i : Fin r) : (x i : ℕ) ≤ y i :=
          mixedFactorial_ne_zero (x := coordinates x) (y := coordinates y) (by
            dsimp [c] at hcy
            exact_mod_cast hcy) i
        have hxy : y ≠ x := Finset.ne_of_mem_erase hy
        obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
          by_contra! hn
          exact hxy ((funext hn).symm)
        have hlt : (x i : ℕ) < y i := lt_of_le_of_ne (hle i) (fun he => hi (Fin.ext he))
        have hr : rank y < rank x := by
          apply Finset.sum_lt_sum
          · intro j _
            exact Nat.sub_le_sub_left (hle j) M
          · refine ⟨i, Finset.mem_univ _, ?_⟩
            have hiy : (y i : ℕ) ≤ M := Nat.le_of_lt_succ (y i).isLt
            omega
        exact tendsto_const_nhds.mul (ih y hr)
    have ht := (h x).sub hrest
    have he (f : Box r M → ℝ) :
        (∑ y : Box r M, c y * f y) - (∑ y ∈ Finset.univ.erase x, c y * f y)
          = c x * f x := by
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ x)]
      ring
    change Tendsto (fun N =>
      (∑ y : Box r M, c y * p N y) - (∑ y ∈ Finset.univ.erase x, c y * p N y)) _
        (𝓝 ((∑ y : Box r M, c y * q y) - (∑ y ∈ Finset.univ.erase x, c y * q y))) at ht
    simp_rw [he] at ht
    simpa [hc, ← mul_assoc] using (tendsto_const_nhds (x := (c x)⁻¹)).mul ht

theorem factorialMomentsDetermine : BinLawsSpec.factorialMomentsDetermineStatement := by
  intro r M p q h
  have ht (k : Box r M) : Tendsto
      (fun _ : ℕ => ∑ y : Box r M, (mixedFactorial (coordinates k) (coordinates y) : ℝ) * p y)
      atTop (𝓝 (∑ y : Box r M, (mixedFactorial (coordinates k) (coordinates y) : ℝ) * q y)) := by
    exact (h k) ▸ tendsto_const_nhds
  funext x
  exact tendsto_nhds_unique tendsto_const_nhds (tendsto_of_factorialMoments ht x)

theorem binLaws : BinLawsSpec.binLawsStatement := by
  intro δ r B hδ hδ₁ hB
  let M := ⌊δ⁻¹⌋₊
  have hp {N n : ℕ} (hN : 1 < N) (hn : 1 ≤ n) (hnN : n ≤ N) (j : Fin r) :
      primeBinCounts B N n j ≤ M := primeBins_bound hδ hB hN hn hnN j
  have hq := stickBins_bound hδ hB
  refine ⟨fun _ _ => hp, hq, ?_⟩
  have hlim (k : Box r M) :
      Tendsto (fun N => ∑ y : Box r M, (mixedFactorial (coordinates k) (coordinates y) : ℝ) *
        primePointMass B (coordinates y) N) atTop
        (𝓝 (∑ y : Box r M, (mixedFactorial (coordinates k) (coordinates y) : ℝ) *
          stickPointMass B (coordinates y))) := by
    have hmt : stickMoment B (coordinates k) ≠ ∞ := by
      rw [stickMoment_box hB _ hq]
      exact ENNReal.sum_ne_top.mpr fun _ _ =>
        ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (measure_ne_top _ _)
    have ht := (ENNReal.continuousAt_toReal hmt).tendsto.comp
      (factorialMoments δ r B hδ hδ₁ hB (coordinates k)).2.2
    change Tendsto (fun N => (primeMoment B (coordinates k) N).toReal) _
      (𝓝 (stickMoment B (coordinates k)).toReal) at ht
    rw [stickMoment_box_real hB _ hq] at ht
    apply ht.congr'
    filter_upwards [eventually_gt_atTop (1 : ℕ)] with N hN
    exact primeMoment_box B _ N fun n hn => hp hN (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hn).2
  intro x
  by_cases hx : ∀ i, x i ≤ M
  · obtain ⟨y, rfl⟩ := in_box hx
    exact tendsto_of_factorialMoments hlim y
  · have hz : stickPointMass B x = 0 := by
      unfold stickPointMass
      rw [measureReal_def]
      have hz : (ListsSpec.poissonDirichletOne : Measure ListsSpec.LengthSequence)
          {a | stickBinCounts B a = x} = 0 := by
        apply measure_eq_zero_iff_ae_notMem.mpr
        filter_upwards [hq] with a ha
        exact fun he => hx (he ▸ ha)
      rw [hz, ENNReal.toReal_zero]
    rw [hz]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (1 : ℕ)] with N hN
    classical
    have hz : (Finset.Icc 1 N).filter (fun n => primeBinCounts B N n = x) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro n hn
      obtain ⟨hn, he⟩ := Finset.mem_filter.mp hn
      exact hx (he ▸ hp hN (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hn).2)
    simp [primePointMass, hz]

end

end ShiftLimits.BinLaws
