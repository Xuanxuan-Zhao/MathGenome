import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.SeparatePartitions
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.PartitionPacking
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped BigOperators

namespace ArithmeticShiftLaws.SeparatePartitions

open PartitionPacking (Point OtherPoints booleanSection disagreement polynomialPacking)

private theorem disagreement_triangle {Y : Type} [Fintype Y] (w : Y → ℝ)
    (hw : ∀ y, 0 ≤ w y) (f g h : Y → Bool) :
    disagreement w f h ≤ disagreement w f g + disagreement w g h := by
  unfold disagreement
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro y _
  have hn := hw y
  by_cases hfg : f y = g y
  · simp [hfg]
  by_cases hgh : g y = h y
  · simp [← hgh]
  simp only [ite_eq_left hfg, ite_eq_left hgh]
  split_ifs <;> linarith

private theorem finiteCover {X Y : Type} [Fintype X] [Fintype Y]
    {a B : ℕ} {ε : ℝ} (hε : 0 < ε) (w : Y → ℝ)
    (point : X → Point a) (sectionAt : Point a → Y → Bool)
    (bound : ∀ s : Finset X, (∀ x ∈ s, ∀ z ∈ s, x ≠ z →
      ε ≤ disagreement w (sectionAt (point x)) (sectionAt (point z))) → s.card ≤ B) :
    ∃ (cell : X → Fin (B + 1)) (rep : Fin (B + 1) → Point a), ∀ x,
      disagreement w (sectionAt (point x)) (sectionAt (rep (cell x))) < ε := by
  classical
  let dist (x z : X) := disagreement w (sectionAt (point x)) (sectionAt (point z))
  have hsym (x z) : dist x z = dist z x := by
    unfold dist disagreement
    exact Finset.sum_congr rfl fun y _ => if_congr ne_comm rfl rfl
  let sep (s : Finset X) := ∀ x ∈ s, ∀ z ∈ s, x ≠ z → ε ≤ dist x z
  let family := (Finset.univ : Finset X).powerset.filter sep
  have hmem (s : Finset X) : s ∈ family ↔ sep s := by simp [family]
  have hne : family.Nonempty := ⟨∅, (hmem ∅).2 (by simp [sep])⟩
  obtain ⟨s, hs, hmax⟩ := Finset.exists_max_image family Finset.card hne
  have hsep := (hmem s).1 hs
  have hcover (x : X) : ∃ z : s, dist x z < ε := by
    by_contra! hc
    have hx : x ∉ s := by
      intro hx
      have h := hc ⟨x, hx⟩
      have : dist x x = 0 := by simp [dist, disagreement]
      exact hε.not_ge (this ▸ h)
    have hins : sep (insert x s) := by
      intro u hu v hv huv
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · rcases Finset.mem_insert.mp hv with rfl | hv'
        · exact (huv rfl).elim
        · exact hc ⟨v, hv'⟩
      · rcases Finset.mem_insert.mp hv with rfl | hv'
        · rw [hsym]
          exact hc ⟨u, hu'⟩
        · exact hsep u hu' v hv' huv
    have h := hmax (insert x s) ((hmem _).2 hins)
    rw [Finset.card_insert_of_notMem hx] at h
    omega
  have hcard : Fintype.card s ≤ B + 1 := by
    rw [Fintype.card_coe]
    exact (bound s hsep).trans (Nat.le_succ B)
  let e := Fintype.equivFin s
  let cell (x : X) := Fin.castLE hcard (e (hcover x).choose)
  let rep (i : Fin (B + 1)) : Point a :=
    if h : i.val < Fintype.card s then point (e.symm ⟨i.val, h⟩) else 0
  have hrep (z : s) : rep (Fin.castLE hcard (e z)) = point z := by
    unfold rep
    simp only [Fin.val_castLE, dite_eq_left (e z).isLt]
    exact congrArg (fun u : s => point u) (e.symm_apply_apply z)
  refine ⟨cell, rep, fun x => ?_⟩
  rw [show rep (cell x) = point (hcover x).choose from hrep _]
  exact (hcover x).choose_spec

private theorem disagreement_split {n : ℕ} {X : Fin n → Type} [∀ j, Fintype (X j)]
    (j : Fin n) (w : ∀ i, X i → ℝ)
    (f g : X j → (∀ i : {i : Fin n // i ≠ j}, X i) → Bool) :
    disagreement (productWeight w)
      (fun x => f (x j) (fun i => x i)) (fun x => g (x j) (fun i => x i)) =
    ∑ z : X j, w j z *
      disagreement (fun y => ∏ i : {i : Fin n // i ≠ j}, w i (y i)) (f z) (g z) := by
  classical
  unfold disagreement
  calc
    _ = ∑ t : X j × (∀ i : {i : Fin n // i ≠ j}, X i),
          if f t.1 t.2 ≠ g t.1 t.2 then w j t.1 * (∏ i : {i : Fin n // i ≠ j}, w i (t.2 i)) else 0 := by
      apply Fintype.sum_equiv (Equiv.piSplitAt j X)
      intro x
      simp only [Equiv.piSplitAt_apply, productWeight]
      rw [Fintype.prod_eq_mul_prod_subtype_ne _ j]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [Finset.mul_sum, mul_ite, mul_zero]

private theorem test_as_section {n a r : ℕ} (j : Fin n)
    (p : Fin r → MvPolynomial (Fin n × Fin a) ℝ)
    (rule : (Fin r → Bool × Bool) → Bool) (x : Fin n → Point a) :
    polynomialTest p rule x = booleanSection j p rule (x j) (fun i => x i) := by
  unfold polynomialTest booleanSection
  congr 1
  funext k
  congr 2
  congr 1
  funext i
  split
  · next h => rw [h]
  · rfl

private theorem partition_coordinate {n a r B : ℕ} {X : Fin n → Type}
    [∀ j, Fintype (X j)] (j : Fin n) {ε : ℝ} (hε : 0 < ε)
    (mark : ∀ i, X i → Point a) (w : ∀ i, X i → ℝ)
    (hw : ∀ i x, 0 ≤ w i x) (hw₁ : ∀ i, ∑ x, w i x = 1)
    (p : Fin r → MvPolynomial (Fin n × Fin a) ℝ)
    (rule : (Fin r → Bool × Bool) → Bool)
    (bound : ∀ s : Finset (X j), (∀ u ∈ s, ∀ v ∈ s, u ≠ v →
      ε ≤ disagreement (fun y : ∀ i : {i : Fin n // i ≠ j}, X i => ∏ i : {i : Fin n // i ≠ j}, w i (y i))
        (fun y => booleanSection j p rule (mark j u) (fun i => mark i (y i)))
        (fun y => booleanSection j p rule (mark j v) (fun i => mark i (y i)))) → s.card ≤ B) :
    ∃ (cell : X j → Fin (B + 1)) (rep : Fin (B + 1) → Point a),
      disagreement (productWeight w)
        (fun x => polynomialTest p rule (fun i => mark i (x i)))
        (fun x => polynomialTest p rule (fun i => Function.update mark j (rep ∘ cell) i (x i))) ≤ ε := by
  classical
  let W (y : ∀ i : {i : Fin n // i ≠ j}, X i) := ∏ i : {i : Fin n // i ≠ j}, w i (y i)
  let ymark (y : ∀ i : {i : Fin n // i ≠ j}, X i) : OtherPoints n a j :=
    fun i => mark i (y i)
  obtain ⟨cell, rep, hcover⟩ :=
    finiteCover hε W (mark j) (fun v y => booleanSection j p rule v (ymark y)) bound
  refine ⟨cell, rep, ?_⟩
  simp_rw [test_as_section j p rule]
  simp only [Function.update_self, Function.comp_apply]
  have hother (x : ∀ i, X i) (i : {i : Fin n // i ≠ j}) :
      Function.update mark j (rep ∘ cell) i (x i) = mark i (x i) := by
    rw [Function.update_of_ne i.property]
  simp_rw [hother]
  rw [disagreement_split j w
    (fun z y => booleanSection j p rule (mark j z) (ymark y))
    (fun z y => booleanSection j p rule (rep (cell z)) (ymark y))]
  calc
    _ ≤ ∑ z : X j, w j z * ε :=
      Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hcover z).le (hw j z)
    _ = ε := by rw [← Finset.sum_mul, hw₁ j, one_mul]

theorem separatePartitions : Specs.SingleTest := by
  classical
  intro n a r D δ hδ
  let ε := δ / ((n : ℝ) + 1)
  have hε : 0 < ε := div_pos hδ (by positivity)
  obtain ⟨B, hB⟩ := polynomialPacking n a r D ε hε
  refine ⟨B + 1, ?_⟩
  intro X _ mark w hw hw₁ p hp rule
  let test (m : ∀ i, X i → Point a) (x : ∀ i, X i) :=
    polynomialTest p rule (fun i => m i (x i))
  have hweight (x : ∀ i, X i) : 0 ≤ productWeight w x :=
    Finset.prod_nonneg fun i _ => hw i (x i)
  have step (S : Finset (Fin n)) :
      ∃ (m : ∀ i, X i → Point a) (cell : ∀ i, X i → Fin (B + 1))
        (rep : Fin n → Fin (B + 1) → Point a),
        (∀ j ∈ S, m j = rep j ∘ cell j) ∧
        disagreement (productWeight w) (test mark) (test m) ≤ (S.card : ℝ) * ε := by
    induction S using Finset.induction_on with
    | empty =>
      exact ⟨mark, fun _ _ => ⟨0, by omega⟩, fun _ _ => 0, by simp,
        by simp [disagreement]⟩
    | @insert j S hj ih =>
      obtain ⟨m, cell, rep, hm, herr⟩ := ih
      let W (y : ∀ i : {i : Fin n // i ≠ j}, X i) := ∏ i : {i : Fin n // i ≠ j}, w i (y i)
      have hW (y) : 0 ≤ W y := Finset.prod_nonneg fun i _ => hw i (y i)
      have hW₁ : ∑ y, W y = 1 := by simp [W, ← Fintype.prod_sum, hw₁]
      have bound (s : Finset (X j)) (hsep : ∀ u ∈ s, ∀ v ∈ s, u ≠ v →
          ε ≤ disagreement W
            (fun y => booleanSection j p rule (m j u) (fun i => m i (y i)))
            (fun y => booleanSection j p rule (m j v) (fun i => m i (y i)))) :
          s.card ≤ B := by
        rw [← Fintype.card_coe]
        apply hB j p hp rule W hW hW₁ (fun y i => m i (y i)) (fun u : s => m j u)
        exact fun u v huv => hsep u u.property v v.property (fun h => huv (Subtype.ext h))
      obtain ⟨c, R, hstep⟩ := partition_coordinate j hε m w hw hw₁ p rule bound
      let m' := Function.update m j (R ∘ c)
      refine ⟨m', Function.update cell j c, Function.update rep j R, ?_, ?_⟩
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi
        · simp [m']
        · have hij : i ≠ j := fun h => hj (h ▸ hi)
          simpa [m', Function.update_of_ne hij] using hm i hi
      · calc
          _ ≤ disagreement (productWeight w) (test mark) (test m) +
              disagreement (productWeight w) (test m) (test m') :=
            disagreement_triangle _ hweight _ _ _
          _ ≤ (S.card : ℝ) * ε + ε := add_le_add herr hstep
          _ = _ := by rw [Finset.card_insert_of_notMem hj, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  obtain ⟨m, cell, rep, hm, herr⟩ := step Finset.univ
  refine ⟨cell, fun z => polynomialTest p rule (fun i => rep i (z i)), ?_⟩
  have htable (x : ∀ j, X j) :
      (fun i => rep i (cell i (x i))) = fun i => m i (x i) := by
    funext i
    rw [hm i (Finset.mem_univ i)]
    rfl
  simp_rw [htable]
  refine herr.trans_lt ?_
  simp only [Finset.card_univ, Fintype.card_fin]
  calc
    (n : ℝ) * ε < ((n : ℝ) + 1) * ε :=
      mul_lt_mul_of_pos_right (lt_add_of_pos_right _ zero_lt_one) hε
    _ = δ := by
      dsimp [ε]
      exact mul_div_cancel₀ _ (by positivity)

theorem simultaneousPartitions : Specs.SimultaneousPartitions := by
  classical
  intro n a r D L δ hδ
  let ε := δ / ((L : ℝ) + 1)
  have hε : 0 < ε := div_pos hδ (by positivity)
  obtain ⟨K, hK⟩ := separatePartitions n a r D ε hε
  let e : (Fin L → Fin K) ≃ Fin (K ^ L) :=
    (Fintype.equivFin _).trans (finCongr (by simp))
  refine ⟨K ^ L, ?_⟩
  intro X _ mark w hw hw₁ p hp rule
  choose cell table htable using fun l : Fin L => hK X mark w hw hw₁ (p l) (hp l) (rule l)
  refine ⟨fun j x => e (fun l => cell l j x), fun z l => table l (fun j => e.symm (z j) l), ?_⟩
  simp only [Equiv.symm_apply_apply]
  let wrong (x : ∀ j, X j) (l : Fin L) :=
    polynomialTest (p l) (rule l) (fun j => mark j (x j)) ≠ table l (fun j => cell l j (x j))
  have hn (x : ∀ j, X j) : 0 ≤ productWeight w x :=
    Finset.prod_nonneg fun j _ => hw j (x j)
  change (∑ x : (∀ j, X j), if ∃ l, wrong x l then productWeight w x else 0) < δ
  calc
    _ ≤ ∑ x : (∀ j, X j), ∑ l : Fin L, if wrong x l then productWeight w x else 0 := by
      apply Finset.sum_le_sum
      intro x _
      split_ifs with h
      · obtain ⟨l, hl⟩ := h
        have hle := Finset.single_le_sum (f := fun l : Fin L =>
          if wrong x l then productWeight w x else 0)
          (fun b _ => by split_ifs <;> first | exact hn x | exact le_rfl) (Finset.mem_univ l)
        simpa [hl] using hle
      · exact Finset.sum_nonneg fun l _ => by split_ifs <;> first | exact hn x | exact le_rfl
    _ = ∑ l : Fin L, disagreement (productWeight w)
          (fun x => polynomialTest (p l) (rule l) (fun j => mark j (x j)))
          (fun x => table l (fun j => cell l j (x j))) := by
      rw [Finset.sum_comm]
      rfl
    _ ≤ ∑ _ : Fin L, ε := Finset.sum_le_sum fun l _ => (htable l).le
    _ = (L : ℝ) * ε := by simp
    _ < δ := by
      calc
        _ < ((L : ℝ) + 1) * ε :=
          mul_lt_mul_of_pos_right (lt_add_of_pos_right _ zero_lt_one) hε
        _ = δ := by
          dsimp [ε]
          exact mul_div_cancel₀ _ (by positivity)

end ArithmeticShiftLaws.SeparatePartitions
