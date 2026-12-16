import MathGenome.Internal.ShiftLimits.ShiftLimits.Ranked.Lists
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Ranked.RankMeasurable

open Filter
open scoped BigOperators ENNReal Topology

namespace ShiftLimits

noncomputable section

theorem rankedLengths_nonneg {a : ℕ → ℝ} (ha : Memℓp a 1)
    (hn : ∀ i, 0 ≤ a i) (i : ℕ) : 0 ≤ rankedLengths a i := by
  rw [rankedLengths_apply ha hn]
  exact ENNReal.toReal_nonneg

private theorem lt_rankedLengths_iff {a : ℕ → ℝ} (ha : Memℓp a 1)
    (hn : ∀ i, 0 ≤ a i) {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    t < rankedLengths a k ↔ ∃ e : Fin (k + 1) ↪ ℕ, ∀ j, t < a (e j) := by
  rw [rankedLengths_apply ha hn, lt_rankedLength_iff ha ht]

theorem rankedLengths_antitone {a : ℕ → ℝ} (ha : Memℓp a 1)
    (hn : ∀ i, 0 ≤ a i) : Antitone (fun i => rankedLengths a i) := by
  intro j k hjk
  by_contra! h
  obtain ⟨e, he⟩ := (lt_rankedLengths_iff ha hn (rankedLengths_nonneg ha hn j) k).mp h
  have hcast : j + 1 ≤ k + 1 := Nat.succ_le_succ hjk
  exact (lt_irrefl _) ((lt_rankedLengths_iff ha hn (rankedLengths_nonneg ha hn j) j).mpr
    ⟨(Fin.castLEEmb hcast).trans e, fun i => he (Fin.castLEEmb hcast i)⟩)

theorem finite_lengthIndices_above {a : ℕ → ℝ} (ha : Memℓp a 1)
    {t : ℝ} (ht : 0 < t) : Set.Finite {i | t < a i} := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((tendsto_order.mp ha.summable_of_one.tendsto_atTop_zero).2 t ht)
  exact (Finset.range N).finite_toSet.subset fun i hi =>
    Finset.mem_range.mpr (lt_of_not_ge fun h => (hN i h).not_gt hi)

private theorem lt_rankedLengths_iff_card {a : ℕ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (ha : Memℓp a 1) (hn : ∀ i, 0 ≤ a i) [Finite {i : ℕ // t < a i}] (k : ℕ) :
    t < rankedLengths a k ↔ k < Nat.card {i : ℕ // t < a i} := by
  rw [lt_rankedLengths_iff ha hn ht]
  let E := Finite.equivFin (α := {i : ℕ // t < a i})
  constructor
  · rintro ⟨e, he⟩
    have hc := Nat.card_le_card_of_injective
      (fun i => (⟨e i, he i⟩ : {i : ℕ // t < a i}))
      (fun i j h => e.injective (congrArg Subtype.val h))
    simpa only [Nat.card_fin, Nat.succ_le_iff] using hc
  · intro h
    let e := (Fin.castLEEmb (Nat.succ_le_of_lt h)).trans E.symm.toEmbedding
    exact ⟨e.trans (Function.Embedding.subtype _), fun j => (e j).property⟩

/-- At a positive threshold the ranks above it form exactly the corresponding prefix. -/
theorem rankedLengths_above_iff {a : ℕ → ℝ} (ha : Memℓp a 1) (hn : ∀ i, 0 ≤ a i)
    {t : ℝ} (ht : 0 < t) (k : ℕ) :
    t < rankedLengths a k ↔ k < Nat.card {i : ℕ // t < a i} := by
  let : Finite {i : ℕ // t < a i} := (finite_lengthIndices_above ha ht).to_subtype
  exact lt_rankedLengths_iff_card ht.le ha hn k

private theorem card_rankedLengths_above {a : ℕ → ℝ} (ha : Memℓp a 1)
    (hn : ∀ i, 0 ≤ a i) {t : ℝ} (ht : 0 < t) :
    Nat.card {i : ℕ // t < rankedLengths a i} = Nat.card {i : ℕ // t < a i} := by
  let n := Nat.card {i : ℕ // t < a i}
  let e : {i : ℕ // i < n} ≃ Fin n :=
    ⟨fun i => ⟨i.val, i.property⟩, fun i => ⟨i.val, i.isLt⟩, fun _ => rfl, fun _ => rfl⟩
  exact Nat.card_eq_of_equiv_fin
    ((Equiv.subtypeEquivRight (rankedLengths_above_iff ha hn ht)).trans e)

/-- Below any positive level there is an interval containing no values of a
summable sequence, with the upper endpoint excluded. -/
private theorem exists_gap_below {a : ℕ → ℝ} (ha : Memℓp a 1) {x : ℝ} (hx : 0 < x) :
    ∃ t, 0 < t ∧ t < x ∧ ∀ i, a i < x → a i ≤ t := by
  classical
  let F := (finite_lengthIndices_above ha (half_pos hx)).toFinset
  have aux (s : Finset ℕ) : ∃ t, x / 2 ≤ t ∧ t < x ∧ ∀ i ∈ s, a i < x → a i ≤ t := by
    induction s using Finset.induction_on with
    | empty => exact ⟨x / 2, le_rfl, by linarith, by simp⟩
    | insert j s _ ih =>
      obtain ⟨t, hhalf, ht, hs⟩ := ih
      by_cases hj : a j < x
      · refine ⟨max t (a j), hhalf.trans (le_max_left ..), max_lt ht hj, ?_⟩
        intro i hi hi'
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact le_max_right ..
        · exact (hs i hi hi').trans (le_max_left ..)
      · exact ⟨t, hhalf, ht, fun i hi hi' =>
          (Finset.mem_insert.mp hi).elim (fun e => False.elim (hj (e ▸ hi'))) (fun h => hs i h hi')⟩
  obtain ⟨t, hhalf, ht, hF⟩ := aux F
  refine ⟨t, (half_pos hx).trans_le hhalf, ht, fun i hi => ?_⟩
  by_cases h : x / 2 < a i
  · exact hF i (by simpa [F] using h) hi
  · exact (le_of_not_gt h).trans hhalf

private theorem card_lengthIndices_eq {a : ℕ → ℝ} (ha : Memℓp a 1)
    {t x : ℝ} (ht : 0 < t) (htx : t < x) (hg : ∀ i, a i < x → a i ≤ t) :
    Nat.card {i : ℕ // a i = x} = Nat.card {i : ℕ // t < a i} -
      Nat.card {i : ℕ // x < a i} := by
  classical
  let L := (finite_lengthIndices_above ha ht).toFinset
  let H := (finite_lengthIndices_above ha (ht.trans htx)).toFinset
  have hL (i : ℕ) : i ∈ L ↔ t < a i := by simp [L]
  have hH (i : ℕ) : i ∈ H ↔ x < a i := by simp [H]
  rw [Nat.subtype_card L hL, Nat.subtype_card H hH, ← Finset.card_sdiff_of_subset
    (show H ⊆ L from fun i hi => (hL i).mpr (htx.trans ((hH i).mp hi)))]
  apply Nat.subtype_card
  intro i
  rw [Finset.mem_sdiff, hL, hH]
  exact ⟨fun ⟨hl, hh⟩ => (le_of_not_gt hh).antisymm (le_of_not_gt fun h => hl.not_ge (hg i h)),
    fun h => by rw [h]; exact ⟨htx, lt_irrefl x⟩⟩

private theorem card_rankedLengths_eq {a : ℕ → ℝ} (ha : Memℓp a 1)
    (hn : ∀ i, 0 ≤ a i) {x : ℝ} (hx : 0 < x) :
    Nat.card {i : ℕ // rankedLengths a i = x} = Nat.card {i : ℕ // a i = x} := by
  obtain ⟨t, ht, htx, gap⟩ := exists_gap_below ha hx
  obtain ⟨u, hu, hux, gap'⟩ := exists_gap_below (lp.memℓp (rankedLengths a)) hx
  have hv : 0 < max t u := ht.trans_le (le_max_left ..)
  have hvx : max t u < x := max_lt htx hux
  rw [card_lengthIndices_eq (lp.memℓp (rankedLengths a)) hv hvx
      (fun i hi => (gap' i hi).trans (le_max_right ..)),
    card_lengthIndices_eq ha hv hvx (fun i hi => (gap i hi).trans (le_max_left ..)),
    card_rankedLengths_above ha hn hv, card_rankedLengths_above ha hn hx]

private def positiveFiberEquiv (a : ℕ → ℝ) (x : {x : ℝ // 0 < x}) :
    {j : {i : ℕ // 0 < a i} // (⟨a j, j.property⟩ : {x : ℝ // 0 < x}) = x} ≃
      {i : ℕ // a i = x.val} where
  toFun j := ⟨j.val.val, congrArg Subtype.val j.property⟩
  invFun i := ⟨⟨i.val, by rw [i.property]; exact x.property⟩, Subtype.ext i.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem finite_lengthIndices_eq {a : ℕ → ℝ} (ha : Memℓp a 1)
    {x : ℝ} (hx : 0 < x) : Finite {i : ℕ // a i = x} :=
  ((finite_lengthIndices_above ha (half_pos hx)).subset (fun i hi => by
    change a i = x at hi
    change x / 2 < a i
    rw [hi]
    linarith)).to_subtype

/-- Sorting preserves the positive entries, matched bijectively by index. -/
theorem rankedLengths_positive_equiv {a : ℕ → ℝ} (ha : Memℓp a 1)
    (hn : ∀ i, 0 ≤ a i) :
    ∃ e : {i : ℕ // 0 < rankedLengths a i} ≃ {i : ℕ // 0 < a i},
      ∀ i : {i : ℕ // 0 < rankedLengths a i}, rankedLengths a i = a (e i) := by
  let r : ℕ → ℝ := fun i => rankedLengths a i
  let f (i : {i : ℕ // 0 < r i}) : {x : ℝ // 0 < x} := ⟨r i, i.property⟩
  let g (i : {i : ℕ // 0 < a i}) : {x : ℝ // 0 < x} := ⟨a i, i.property⟩
  let e (x : {x : ℝ // 0 < x}) : {i // f i = x} ≃ {i // g i = x} := by
    let A := {i : ℕ // r i = x.val}
    let B := {i : ℕ // a i = x.val}
    let : Finite A := finite_lengthIndices_eq (lp.memℓp (rankedLengths a)) x.property
    let : Finite B := finite_lengthIndices_eq ha x.property
    let middle : A ≃ B := (Finite.equivFin (α := A)).trans
      ((finCongr (card_rankedLengths_eq ha hn x.property)).trans (Finite.equivFin (α := B)).symm)
    exact (positiveFiberEquiv r x).trans (middle.trans (positiveFiberEquiv a x).symm)
  exact ⟨Equiv.ofFiberEquiv e, fun i =>
    (congrArg Subtype.val (Equiv.ofFiberEquiv_map e i)).symm⟩

/-- Summing a function of the entries is invariant under rearrangement when
zero padding contributes zero. -/
theorem tsum_comp_rankedLengths {a : ℕ → ℝ} (ha : Memℓp a 1) (hn : ∀ i, 0 ≤ a i)
    (f : ℝ → ℝ) (hf : f 0 = 0) :
    (∑' i, f (rankedLengths a i)) = ∑' i, f (a i) := by
  obtain ⟨e, he⟩ := rankedLengths_positive_equiv ha hn
  have sub (u : ℕ → ℝ) (hu : ∀ i, 0 ≤ u i) :
      (∑' j : {i : ℕ // 0 < u i}, f (u j)) = ∑' i, f (u i) := by
    apply tsum_subtype_eq_of_support_subset (s := {i | 0 < u i}) (f := fun i => f (u i))
    intro i hi
    change 0 < u i
    by_contra! h
    exact hi ((congrArg f (h.antisymm (hu i))).trans hf)
  rw [← sub a hn, ← sub (fun i => rankedLengths a i) (rankedLengths_nonneg ha hn)]
  exact (tsum_congr fun i => congrArg f (he i)).trans (e.tsum_eq (fun j : {i : ℕ // 0 < a i} => f (a j)))

theorem tsum_rankedLengths {a : ℕ → ℝ} (ha : Memℓp a 1) (hn : ∀ i, 0 ≤ a i) :
    (∑' i, rankedLengths a i) = ∑' i, a i :=
  tsum_comp_rankedLengths ha hn id rfl

theorem rankedLengths_rearrangement : RankMeasurableSpec.rankedLengthsStatement :=
  ⟨measurable_rankedLengths, fun _ ha hn =>
    ⟨rankedLengths_nonneg ha hn, rankedLengths_antitone ha hn,
      tsum_rankedLengths ha hn, rankedLengths_positive_equiv ha hn⟩⟩

private theorem eq_of_nonneg_lt_iff {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : ∀ t, 0 ≤ t → (t < u ↔ t < v)) : u = v :=
  le_antisymm (le_of_not_gt fun hlt => (lt_irrefl v) ((h v hv).mp hlt))
    (le_of_not_gt fun hlt => (lt_irrefl u) ((h u hu).mpr hlt))

private theorem memℓp_truncated {a : ℕ → ℝ} (ha : Memℓp a 1) (δ : ℝ) :
    Memℓp (fun i => if δ < a i then a i else 0) 1 :=
  ha.mono' fun i => by split <;> simp

private theorem lt_retain_iff {u δ t : ℝ} (ht : 0 ≤ t) :
    t < (if δ < u then u else 0) ↔ max δ t < u := by
  by_cases h : δ < u
  · simp [h, max_lt_iff]
  · simp [h, ht.not_gt, max_lt_iff]

private theorem truncate_rankedLengths_eq {a : ℕ → ℝ} (ha : Memℓp a 1) (hn : ∀ i, 0 ≤ a i)
    (δ : ℝ) :
    truncateLengths δ (rankedLengths a) =
      rankedLengths (fun i => if δ < a i then a i else 0) := by
  let b : ℕ → ℝ := fun i => if δ < a i then a i else 0
  have hb := memℓp_truncated ha δ
  have hbn (i : ℕ) : 0 ≤ b i := by
    dsimp [b]
    split
    · exact hn i
    · rfl
  apply Subtype.ext
  funext i
  change truncateLengths δ (rankedLengths a) i = rankedLengths b i
  rw [truncateLengths_apply]
  have hrn := rankedLengths_nonneg ha hn i
  apply eq_of_nonneg_lt_iff (by split <;> positivity) (rankedLengths_nonneg hb hbn i)
  intro t ht
  rw [lt_retain_iff ht, lt_rankedLengths_iff ha hn (ht.trans (le_max_right ..)),
    lt_rankedLengths_iff hb hbn ht]
  apply exists_congr
  intro e
  exact forall_congr' fun j => (lt_retain_iff ht (u := a (e j)) (δ := δ)).symm

private theorem lengthSequence_norm_eq_tsum_abs (a : LengthSequence) :
    ‖a‖ = ∑' i, |a i| := by
  simpa only [ENNReal.toReal_one, Real.rpow_one, one_div, inv_one, Real.norm_eq_abs]
    using lp.norm_eq_tsum_rpow (p := 1) (by simp) a

theorem truncate_rankedLengths : RankMeasurableSpec.truncateRankedLengthsStatement := by
  intro a δ ha hn hδ
  refine ⟨truncate_rankedLengths_eq ha hn δ, ?_⟩
  rw [lengthSequence_norm_eq_tsum_abs]
  refine (tsum_congr fun i => ?_).trans
    (tsum_comp_rankedLengths ha hn (fun x => if δ < x then 0 else x) (by simp))
  rw [lp.coeFn_sub, Pi.sub_apply, truncateLengths_apply]
  split
  · simp
  · simp [abs_of_nonneg (rankedLengths_nonneg ha hn i)]

theorem retainedLengths_card_le : RankMeasurableSpec.retainedLengthCountStatement := by
  classical
  intro a δ ha hn hm hδ
  let hF := finite_lengthIndices_above ha hδ
  let F := hF.toFinset
  refine ⟨hF.to_subtype, (le_div_iff₀ hδ).mpr ?_⟩
  rw [Nat.subtype_card F (fun i => by simp [F])]
  calc
    (F.card : ℝ) * δ = ∑ _i ∈ F, δ := by simp
    _ ≤ ∑ i ∈ F, a i := Finset.sum_le_sum fun i hi => le_of_lt (by simpa [F] using hi)
    _ ≤ ∑' i, a i := ha.summable_of_one.sum_le_tsum F fun i _ => hn i
    _ ≤ 1 := hm

private theorem rankedLengths_le_add {a b : ℕ → ℝ} (ha : Memℓp a 1) (hb : Memℓp b 1)
    (han : ∀ i, 0 ≤ a i) (hbn : ∀ i, 0 ≤ b i) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ i, a i ≤ b i + ε) (k : ℕ) : rankedLengths a k ≤ rankedLengths b k + ε := by
  by_contra! hlt
  obtain ⟨e, he⟩ := (lt_rankedLengths_iff ha han
    (add_nonneg (rankedLengths_nonneg hb hbn k) hε) k).mp hlt
  apply (lt_irrefl (rankedLengths b k))
  refine (lt_rankedLengths_iff hb hbn (rankedLengths_nonneg hb hbn k) k).mpr ⟨e, fun j => ?_⟩
  exact lt_of_add_lt_add_right ((he j).trans_le (h (e j)))

private theorem rankedLengths_zero_of_support {f : ℕ → ℝ} {S : Set ℕ} [Finite S]
    (hf : Memℓp f 1) (hn : ∀ i, 0 ≤ f i) (hs : ∀ i ∉ S, f i = 0)
    {k : ℕ} (hk : Nat.card S ≤ k) : rankedLengths f k = 0 := by
  apply le_antisymm ?_ (rankedLengths_nonneg hf hn k)
  by_contra! hp
  obtain ⟨e, he⟩ := (lt_rankedLengths_iff hf hn le_rfl k).mp hp
  have hmem (j : Fin (k + 1)) : e j ∈ S := by
    by_contra h
    exact (he j).ne' (hs (e j) h)
  have hcard := Nat.card_le_card_of_injective (fun j => (⟨e j, hmem j⟩ : S))
    (fun i j h => e.injective (congrArg Subtype.val h))
  rw [Nat.card_fin] at hcard
  change k + 1 ≤ Nat.card S at hcard
  exact (Nat.not_succ_le_self k) (hcard.trans hk)

theorem rounded_rankedLengths_norm_le : RankMeasurableSpec.roundedRankedLengthsStatement := by
  classical
  intro a b δ ε ha han hm hδ hε hbn hbzero herr
  let S : Set ℕ := {i | δ < a i}
  have hS : S.Finite := finite_lengthIndices_above ha hδ
  let : Finite S := hS.to_subtype
  let n := Nat.card S
  let c : ℕ → ℝ := fun i => if δ < a i then a i else 0
  have hc := memℓp_truncated ha δ
  have hcn (i : ℕ) : 0 ≤ c i := by
    dsimp [c]
    split
    · exact han i
    · rfl
  have hczero (i : ℕ) (hi : i ∉ S) : c i = 0 := ite_eq_right hi
  have hbzero' (i : ℕ) (hi : i ∉ S) : b i = 0 := hbzero i (le_of_not_gt hi)
  have hb : Memℓp b 1 := by
    apply memℓp_gen
    simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs, abs_of_nonneg (hbn _)]
    exact summable_of_ne_finset_zero (s := hS.toFinset)
      (fun i hi => hbzero' i (by simpa using hi))
  have herr' (i : ℕ) : |c i - b i| ≤ ε := by
    by_cases hi : i ∈ S
    · rw [show c i = a i from ite_eq_left hi]
      exact herr i hi
    · simpa [hczero i hi, hbzero' i hi] using hε
  have hrank (i : ℕ) : |rankedLengths c i - rankedLengths b i| ≤ ε := by
    apply abs_le.mpr
    constructor
    · have h := rankedLengths_le_add hb hc hbn hcn hε (fun j => by
        have hh := (abs_le.mp (herr' j)).1
        linarith) i
      linarith
    · have h := rankedLengths_le_add hc hb hcn hbn hε (fun j => by
        have hh := (abs_le.mp (herr' j)).2
        linarith) i
      linarith
  change ‖rankedLengths c - rankedLengths b‖ ≤ ε / δ
  rw [lengthSequence_norm_eq_tsum_abs]
  simp only [lp.coeFn_sub, Pi.sub_apply]
  rw [tsum_eq_sum (s := Finset.range n) (by
    intro i hi
    have hin : n ≤ i := Nat.le_of_not_gt (fun h => hi (Finset.mem_range.mpr h))
    rw [rankedLengths_zero_of_support hc hcn hczero hin,
      rankedLengths_zero_of_support hb hbn hbzero' hin]
    simp)]
  calc
    (∑ i ∈ Finset.range n, |rankedLengths c i - rankedLengths b i|) ≤
        ∑ _i ∈ Finset.range n, ε := Finset.sum_le_sum fun i _ => hrank i
    _ = (n : ℝ) * ε := by simp
    _ ≤ ε / δ := by
      have hcount : (n : ℝ) ≤ 1 / δ := (retainedLengths_card_le a δ ha han hm hδ).2
      calc
        (n : ℝ) * ε ≤ (1 / δ) * ε := mul_le_mul_of_nonneg_right hcount hε
        _ = ε / δ := by ring

end

end ShiftLimits
