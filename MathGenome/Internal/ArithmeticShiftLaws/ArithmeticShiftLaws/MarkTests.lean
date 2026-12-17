import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.MarkTests
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.MarkTables
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

open Finset Filter AddChar
open scoped BigOperators

namespace ArithmeticShiftLaws.MarkTests

open MarkTables MarkTestsSpec
noncomputable section

private def coefficient {G : Type} [AddCommGroup G] [Fintype G]
    (f : G → ℂ) (χ : AddChar G ℂ) : ℂ :=
  (∑ x, f x * χ (-x)) / (Fintype.card G : ℂ)

private theorem norm_coefficient {G : Type} [AddCommGroup G] [Fintype G]
    (f : G → ℂ) (χ : AddChar G ℂ) {B : ℝ} (hf : ∀ x, ‖f x‖ ≤ B) :
    ‖coefficient f χ‖ ≤ B := by
  have hc : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos (α := G)
  rw [coefficient, norm_div, Complex.norm_natCast, div_le_iff₀ hc]
  calc
    _ ≤ ∑ x, ‖f x * χ (-x)‖ := norm_sum_le _ _
    _ ≤ ∑ _ : G, B := sum_le_sum fun x _ => by simpa [norm_mul, χ.norm_apply] using hf x
    _ = _ := by simp [nsmul_eq_mul, mul_comm]

private theorem character_expansion {G : Type} [AddCommGroup G] [Fintype G]
    (f : G → ℂ) (y : G) : (∑ χ : AddChar G ℂ, coefficient f χ * χ y) = f y := by
  classical
  have hc : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  calc
    _ = (∑ χ : AddChar G ℂ, ∑ x, f x * χ (y - x)) / (Fintype.card G : ℂ) := by
      simp only [coefficient, div_mul_eq_mul_div, ← sum_div, sum_mul, sub_eq_add_neg,
        map_add_eq_mul]
      congr 1
      exact sum_congr rfl fun χ _ => sum_congr rfl fun x _ => by ring
    _ = f y := by
      rw [sum_comm]
      simp only [← mul_sum, AddChar.sum_apply_eq_ite, sub_eq_zero, mul_ite, mul_zero]
      rw [sum_ite_eq, ite_eq_left (mem_univ y), mul_div_cancel_right₀ _ hc]

private theorem active_avoids {N : ℕ} {Q : Finset ℕ} (hQ : IsPrimeSet Q)
    {n : ℕ} (hn : Avoids n Q) : active N Q n = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro b hb
  obtain ⟨hp, hk, _⟩ := (mem_labels_iff hQ).mp b.property
  have he := mem_active_iff.mp hb
  change n.factorization b.val.1 = b.val.2 at he
  exact hk.ne' (he.symm.trans (Nat.factorization_eq_zero_of_not_dvd (hn _ hp)))

private theorem active_mul {N : ℕ} {Q : Finset ℕ} (hQ : IsPrimeSet Q)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hcop : m.Coprime n) :
    Disjoint (active N Q m) (active N Q n) ∧
      active N Q (m * n) = active N Q m ∪ active N Q n := by
  have hz (b : Label N Q) : m.factorization b.val.1 = 0 ∨ n.factorization b.val.1 = 0 := by
    obtain ⟨hp, _, _⟩ := (mem_labels_iff hQ).mp b.property
    by_cases hd : b.val.1 ∣ m
    · right
      exact Nat.factorization_eq_zero_of_not_dvd fun hn' =>
        (hQ _ hp).not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hd hn')
    · exact Or.inl (Nat.factorization_eq_zero_of_not_dvd hd)
  constructor
  · apply disjoint_left.mpr
    intro b hb hc
    have hk := ((mem_labels_iff hQ).mp b.property).2.1
    have hb' := mem_active_iff.mp hb
    have hc' := mem_active_iff.mp hc
    change m.factorization b.val.1 = b.val.2 at hb'
    change n.factorization b.val.1 = b.val.2 at hc'
    rcases hz b with h | h
    · exact hk.ne' (hb'.symm.trans h)
    · exact hk.ne' (hc'.symm.trans h)
  · ext b
    have hk := ((mem_labels_iff hQ).mp b.property).2.1
    simp only [mem_union, mem_active_iff, CoreSpec.primeExponent,
      Nat.factorization_mul hm.ne' hn.ne', Finsupp.add_apply]
    rcases hz b with h | h <;> simp [h, Ne.symm hk.ne']

private abbrev Pattern (J K : ℕ) := Fin K → ZMod (J + 1)

private def activePattern {N K : ℕ} {Q : Finset ℕ} (J : ℕ) (cell : Label N Q → Fin K)
    (n : ℕ) : Pattern J K :=
  fun i => ((active N Q n).filter (fun b => cell b = i)).card

private def tupleCount {j K : ℕ} (x : Fin j → Fin K) (i : Fin K) : ℕ :=
  (univ.filter (fun b => x b = i)).card

private def tuplePattern {J K : ℕ} (j : Fin (J + 1)) (x : Fin j.val → Fin K) : Pattern J K :=
  fun i => tupleCount x i

private theorem activePattern_ordered {N J K : ℕ} {Q : Finset ℕ} (cell : Label N Q → Fin K)
    (n : ℕ) (j : Fin (J + 1)) (h : (active N Q n).card = j.val) :
    activePattern J cell n = tuplePattern j (cell ∘ ordered h) := by
  funext i
  apply congrArg (fun k : ℕ => (k : ZMod (J + 1)))
  symm
  apply card_bij (fun b _ => ordered h b)
  · intro b hb
    exact mem_filter.mpr ⟨ordered_mem h b, (mem_filter.mp hb).2⟩
  · intro b _ c _ he
    exact ordered_prime_injective h (congrArg (fun z : Label N Q => z.val.1) he)
  · intro b hb
    obtain ⟨c, rfl⟩ := exists_ordered_eq h (mem_filter.mp hb).1
    exact ⟨c, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hb).2⟩, rfl⟩

private theorem tupleCount_le {j K : ℕ} (x : Fin j → Fin K) (i : Fin K) :
    tupleCount x i ≤ j := by
  simpa [tupleCount] using card_filter_le (s := (univ : Finset (Fin j))) (fun b => x b = i)

private theorem tupleCount_sum {j K : ℕ} (x : Fin j → Fin K) :
    ∑ i, tupleCount x i = j := by
  simpa [tupleCount] using sum_card_fiberwise_eq_card_filter univ univ x

private theorem table_eq_of_pattern {J K L : ℕ}
    (table : (j : Fin (J + 1)) → (Fin j.val → Fin K) → Fin L → ℂ)
    (hs : ∀ j x l (σ : Equiv.Perm (Fin j.val)), table j (x ∘ σ) l = table j x l)
    {j k : Fin (J + 1)} {x : Fin j.val → Fin K} {y : Fin k.val → Fin K}
    (h : tuplePattern j x = tuplePattern k y) (l : Fin L) : table j x l = table k y l := by
  have hc (i : Fin K) : tupleCount x i = tupleCount y i := by
    have he := congrArg (fun z : Pattern J K => (z i).val) h
    simpa only [tuplePattern,
      ZMod.val_natCast_of_lt ((tupleCount_le x i).trans_lt j.isLt),
      ZMod.val_natCast_of_lt ((tupleCount_le y i).trans_lt k.isLt)] using he
  have hjk : j = k := Fin.ext ((tupleCount_sum x).symm.trans
    ((sum_congr rfl fun i _ => hc i).trans (tupleCount_sum y)))
  subst k
  let fiber (i : Fin K) : {b // y b = i} ≃ {b // x b = i} :=
    Fintype.equivOfCardEq (by
      simpa only [Fintype.card_subtype, tupleCount] using (hc i).symm)
  have hy : x ∘ Equiv.ofFiberEquiv fiber = y :=
    funext (Equiv.ofFiberEquiv_map fiber)
  rw [← hy]
  exact (hs j x l _).symm

private def patternTable {J K L : ℕ}
    (table : (j : Fin (J + 1)) → (Fin j.val → Fin K) → Fin L → ℂ)
    (z : Pattern J K) (l : Fin L) : ℂ :=
  if h : ∃ (j : Fin (J + 1)) (x : Fin j.val → Fin K), tuplePattern j x = z then
    table h.choose h.choose_spec.choose l
  else 0

private theorem patternTable_bound {J K L : ℕ}
    {table : (j : Fin (J + 1)) → (Fin j.val → Fin K) → Fin L → ℂ}
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ j x l, ‖table j x l‖ ≤ B)
    (z : Pattern J K) (l : Fin L) : ‖patternTable table z l‖ ≤ B := by
  unfold patternTable
  split
  · exact hb _ _ _
  · simpa using hB

private theorem patternTable_read {J K L : ℕ}
    {table : (j : Fin (J + 1)) → (Fin j.val → Fin K) → Fin L → ℂ}
    (hs : ∀ j x l (σ : Equiv.Perm (Fin j.val)), table j (x ∘ σ) l = table j x l)
    (j : Fin (J + 1)) (x : Fin j.val → Fin K) (l : Fin L) :
    patternTable table (tuplePattern j x) l = table j x l := by
  have h : ∃ (k : Fin (J + 1)) (y : Fin k.val → Fin K), tuplePattern k y = tuplePattern j x :=
    ⟨j, x, rfl⟩
  rw [patternTable, dite_eq_left h]
  exact table_eq_of_pattern table hs h.choose_spec.choose_spec l

private def characterPhase {N J K : ℕ} {Q : Finset ℕ}
    (cell : Label N Q → Fin K) (χ : AddChar (Pattern J K) ℂ) : Phase :=
  fun n => ⟨χ (activePattern J cell n), mem_sphere_zero_iff_norm.mpr (χ.norm_apply _)⟩

private theorem activePattern_zero {N J K : ℕ} {Q : Finset ℕ}
    (cell : Label N Q → Fin K) (hQ : IsPrimeSet Q) {n : ℕ} (hn : Avoids n Q) :
    activePattern J cell n = 0 := by
  funext i
  simp [activePattern, active_avoids hQ hn]

private theorem characterPhase_avoids {N J K : ℕ} {Q : Finset ℕ}
    (cell : Label N Q → Fin K) (χ : AddChar (Pattern J K) ℂ) (hQ : IsPrimeSet Q)
    (n : ℕ) (hn : Avoids n Q) : characterPhase cell χ n = 1 := by
  apply Subtype.ext
  change χ (activePattern J cell n) = 1
  rw [activePattern_zero cell hQ hn, map_zero_eq_one]

private theorem characterPhase_multiplicative {N J K : ℕ} {Q : Finset ℕ}
    (cell : Label N Q → Fin K) (χ : AddChar (Pattern J K) ℂ) (hQ : IsPrimeSet Q) :
    IsMultiplicative (characterPhase cell χ) := by
  refine ⟨characterPhase_avoids cell χ hQ 1 (fun p hp => (hQ p hp).not_dvd_one), ?_⟩
  intro m n hm hn hc
  obtain ⟨hd, he⟩ := active_mul (N := N) hQ hm hn hc
  have ha : activePattern J cell (m * n) = activePattern J cell m + activePattern J cell n := by
    funext i
    simp only [activePattern, Pi.add_apply, he, filter_union,
      card_union_of_disjoint (hd.mono (filter_subset _ _) (filter_subset _ _)), Nat.cast_add]
  apply Subtype.ext
  change χ (activePattern J cell (m * n)) = χ (activePattern J cell m) * χ (activePattern J cell n)
  rw [ha, map_add_eq_mul]

private theorem average_mono {N : ℕ} {f g : ℕ → ℝ}
    (h : ∀ n ∈ Icc 1 N, f n ≤ g n) : prefixAverage N f ≤ prefixAverage N g :=
  div_le_div_of_nonneg_right (sum_le_sum h) (Nat.cast_nonneg _)

private theorem average_add_sum {ι : Type} [Fintype ι] (N : ℕ) (f : ℕ → ℝ)
    (g : ι → ℕ → ℝ) :
    prefixAverage N (fun n => f n + ∑ i, g i n) =
      prefixAverage N f + ∑ i, prefixAverage N (g i) := by
  simp only [prefixAverage, CoreSpec.prefixAverage, sum_add_distrib]
  rw [add_div, sum_comm (s := Icc 1 N)]
  simp only [sum_div]

private theorem tail_mean_le {N J : ℕ} {Q : Finset ℕ} (hN : 0 < N) (hQ : IsPrimeSet Q)
    {R B : ℝ} (hR : (∑ p ∈ Q, (p : ℝ)⁻¹) ≤ R) (hB : 0 ≤ B) :
    prefixAverage N (fun n => if J < (active N Q n).card then 2 * B else 0) ≤
      (2 * B / (J + 1)) * R := by
  have hd : (0 : ℝ) < (J : ℝ) + 1 := by positivity
  calc
    _ ≤ prefixAverage N (fun n => (2 * B / (J + 1)) * ((active N Q n).card : ℝ)) := by
      apply average_mono
      intro n _
      split
      · rename_i hn
        have hj : (J : ℝ) + 1 ≤ ((active N Q n).card : ℝ) := by
          exact_mod_cast (show J + 1 ≤ (active N Q n).card from hn)
        calc
          2 * B = (2 * B / ((J : ℝ) + 1)) * ((J : ℝ) + 1) :=
            (div_mul_cancel₀ _ hd.ne').symm
          _ ≤ _ := mul_le_mul_of_nonneg_left hj (by positivity)
      · positivity
    _ = (2 * B / (J + 1)) * prefixAverage N (fun n => ((active N Q n).card : ℝ)) := by
      simp only [prefixAverage, CoreSpec.prefixAverage, ← mul_sum, mul_div_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (expectedCount N Q hQ hN R hR) (by positivity)

private def clip (B : ℝ) (z : ℂ) : ℂ := if ‖z‖ ≤ B then z else 0

private theorem norm_clip_le {B : ℝ} (hB : 0 ≤ B) (z : ℂ) : ‖clip B z‖ ≤ B := by
  unfold clip
  split <;> simp_all

/-- Pad the list of comparisons up to a common size before using the table theorem.
Clipping the decoder keeps the original answers on the sampled prefix. -/
private theorem tables_for_family (J a L : ℕ) (r D : ℕ → ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ K : ℕ, ∀ {N : ℕ} {Q : Finset ℕ}, 0 < N → IsPrimeSet Q →
    ∀ {R B : ℝ}, (∑ p ∈ Q, (p : ℝ)⁻¹) ≤ R → 0 ≤ B →
    ∀ {T : Fin L → ℕ → ℂ}, TestFamily N Q a L r D T →
    (∀ l n, n ∈ Icc 1 N → ‖T l n‖ ≤ B) →
    ∃ (cell : Label N Q → Fin K)
      (table : (j : Fin (J + 1)) → (Fin j.val → Fin K) → Fin L → ℂ),
      (∀ j x l, ‖table j x l‖ ≤ B) ∧
      (∀ j x l (σ : Equiv.Perm (Fin j.val)), table j (x ∘ σ) l = table j x l) ∧
      ∀ j l, prefixAverage N (fun n =>
        if h : (active N Q n).card = j.val then ‖T l n - table j (cell ∘ ordered h) l‖
        else 0) ≤ 2 * B * (2 * R) ^ j.val * δ := by
  let r' := ∑ j : Fin (J + 1), r j.val
  let D' := ∑ j : Fin (J + 1), D j.val
  have hr (j : Fin (J + 1)) : r j.val ≤ r' :=
    single_le_sum (f := fun j : Fin (J + 1) => r j.val) (fun _ _ => Nat.zero_le _) (mem_univ j)
  have hD (j : Fin (J + 1)) : D j.val ≤ D' :=
    single_le_sum (f := fun j : Fin (J + 1) => D j.val) (fun _ _ => Nat.zero_le _) (mem_univ j)
  obtain ⟨K, hK⟩ := commonTables J a r' D' L δ hδ
  refine ⟨K, ?_⟩
  intro N Q hN hQ R B hR hB T F hT
  let p (j : Fin (J + 1)) (l : Fin L) (i : Fin r') :
      MvPolynomial (Fin j.val × Fin a) ℝ :=
    if hi : i.val < r j.val then F.polynomial j.val l ⟨i.val, hi⟩ else 0
  let decode (j : Fin (J + 1)) (l : Fin L) (s : Fin r' → Bool × Bool) :=
    clip B (F.decode j.val l (fun i => s (Fin.castLE (hr j) i)))
  have heval (j : Fin (J + 1)) (l : Fin L) (x : Fin j.val → PartitionPacking.Point a) :
      evaluate (p j l) (decode j l) x =
        clip B (evaluate (F.polynomial j.val l) (F.decode j.val l) x) := by
    simp [evaluate, decode, p]
  have hdeg (j : Fin (J + 1)) (l : Fin L) (i : Fin r') : (p j l i).totalDegree ≤ D' := by
    unfold p
    split
    · exact (F.degree_le ..).trans (hD j)
    · simp
  obtain ⟨cell, table, hb, hs, herr⟩ := hK N Q hQ hN R B hR hB F.mark p hdeg decode
    (fun j l x _ => by rw [heval]; exact norm_clip_le hB _)
    (fun j l x hx σ => by rw [heval, heval, F.symmetric j.val l x hx σ])
  refine ⟨cell, table, hb, hs, fun j l => (average_mono ?_).trans (herr j l)⟩
  intro n hn
  by_cases h : (active N Q n).card = j.val
  · simp only [dite_eq_left h, heval]
    have hread : T l n =
      evaluate (F.polynomial j.val l) (F.decode j.val l) (F.mark ∘ ordered h) := by
      generalize j.val = k at h ⊢
      subst k
      exact F.reads l n hn
    rw [← hread, clip, ite_eq_left (hT l n hn)]
  · simp [h]


theorem finiteApproximation : finiteApproximationStatement := by
  classical
  intro a L r D R B ε hR hB hε
  have hhalf : 0 < ε / 2 := by positivity
  obtain ⟨J, hJ⟩ := exists_nat_gt (2 * B * R / (ε / 2))
  have hj : (0 : ℝ) < (J : ℝ) + 1 := by positivity
  have htail : (2 * B / ((J : ℝ) + 1)) * R ≤ ε / 2 := by
    have h := (div_lt_iff₀ hhalf).mp hJ
    rw [div_mul_eq_mul_div, div_le_iff₀ hj]
    nlinarith
  let A := ∑ j : Fin (J + 1), 2 * B * (2 * R) ^ j.val
  have hA : 0 ≤ A := sum_nonneg fun j _ => by positivity
  let δ := (ε / 2) / (A + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hsmall : A * δ ≤ ε / 2 := by
    dsimp only [δ]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < A + 1)]
    nlinarith
  obtain ⟨K, hK⟩ := tables_for_family J a L r D δ hδ
  let _ : NeZero (J + 1) := ⟨Nat.succ_ne_zero J⟩
  let G := Pattern J K
  let s := Fintype.card (AddChar G ℂ)
  let e : AddChar G ℂ ≃ Fin s := Fintype.equivFin _
  obtain ⟨U, hU⟩ := exists_nat_gt B
  refine ⟨s + U, ?_⟩
  intro N Q hN hQ hmass T F hT
  obtain ⟨cell, table, hb, hs, herr⟩ := hK hN hQ hmass hB F hT
  let f (l : Fin L) (z : G) := patternTable table z l
  have hf (l : Fin L) (z : G) : ‖f l z‖ ≤ B := patternTable_bound hB hb z l
  let c (l : Fin L) : Fin (s + U) → ℂ :=
    Fin.addCases (fun i => coefficient (f l) (e.symm i)) (fun _ => 0)
  let v : Fin (s + U) → Phase :=
    Fin.addCases (fun i => characterPhase cell (e.symm i)) (fun _ _ => 1)
  have hsum (l : Fin L) (n : ℕ) :
      (∑ i, c l i * (v i n : ℂ)) = f l (activePattern J cell n) := by
    simp only [c, v, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right, zero_mul,
      sum_const_zero, add_zero, characterPhase]
    exact (e.symm.sum_comp (fun χ => coefficient (f l) χ * χ (activePattern J cell n))).trans
      (character_expansion (f l) (activePattern J cell n))
  refine ⟨c, v, ?_, ?_, ?_, fun l n => by rw [hsum]; exact hf l _, ?_⟩
  · intro l i
    refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · have hU' : (U : ℝ) ≤ ((s + U : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left U s
      simpa only [c, Fin.addCases_left] using
        (norm_coefficient (f l) (e.symm k) (hf l)).trans (hU.le.trans hU')
    · simpa only [c, Fin.addCases_right, norm_zero] using
        (Nat.cast_nonneg (s + U) : (0 : ℝ) ≤ ((s + U : ℕ) : ℝ))
  · intro i
    refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · simpa only [v, Fin.addCases_left] using characterPhase_multiplicative cell (e.symm k) hQ
    · simp [v, CoreSpec.IsMultiplicative]
  · intro i
    refine Fin.addCases (fun k n hn => ?_) (fun k n hn => ?_) i
    · simpa only [v, Fin.addCases_left] using characterPhase_avoids cell (e.symm k) hQ n hn
    · simp [v]
  · intro l
    let tail (n : ℕ) : ℝ := if J < (active N Q n).card then 2 * B else 0
    let err (j : Fin (J + 1)) (n : ℕ) : ℝ :=
      if h : (active N Q n).card = j.val then ‖T l n - table j (cell ∘ ordered h) l‖ else 0
    have hpoint (n : ℕ) (hn : n ∈ Icc 1 N) :
        ‖T l n - ∑ i, c l i * (v i n : ℂ)‖ ≤ tail n + ∑ j, err j n := by
      rw [hsum]
      have hnonneg (j : Fin (J + 1)) : 0 ≤ err j n := by
        unfold err
        split <;> positivity
      by_cases h : J < (active N Q n).card
      · have hnorm := (norm_sub_le (T l n) (f l (activePattern J cell n))).trans
          (add_le_add (hT l n hn) (hf l (activePattern J cell n)))
        simpa only [tail, ite_eq_left h, two_mul] using hnorm.trans
          (le_add_of_nonneg_right (sum_nonneg fun j _ => hnonneg j))
      · let j : Fin (J + 1) := ⟨(active N Q n).card, by omega⟩
        have hj' : (active N Q n).card = j.val := rfl
        have hread : f l (activePattern J cell n) = table j (cell ∘ ordered hj') l := by
          rw [activePattern_ordered cell n j hj']
          exact patternTable_read hs j _ l
        simp only [tail, ite_eq_right h, zero_add, hread]
        have he : err j n = ‖T l n - table j (cell ∘ ordered hj') l‖ := by
          simp only [err, dite_eq_left hj']
        rw [← he]
        exact single_le_sum (fun j _ => hnonneg j) (mem_univ j)
    calc
      _ ≤ prefixAverage N (fun n => tail n + ∑ j, err j n) := average_mono hpoint
      _ = prefixAverage N tail + ∑ j, prefixAverage N (err j) := average_add_sum N tail err
      _ ≤ ε / 2 + ∑ j : Fin (J + 1), 2 * B * (2 * R) ^ j.val * δ :=
        add_le_add ((tail_mean_le hN hQ hmass hB).trans htail)
          (sum_le_sum fun j _ => herr j l)
      _ = ε / 2 + A * δ := by rw [sum_mul]
      _ ≤ ε := by linarith

theorem phaseApproximation : phaseApproximationStatement := by
  classical
  intro N hN a L r D R B hR hB Q hQ hmass T hT hb l
  refine ⟨⟨B, hb l⟩, ?_⟩
  intro ε hε
  obtain ⟨M, hM⟩ := finiteApproximation a L r D R B (ε / 2) hR hB (by positivity)
  choose c v hc hv havoid hbound herr using fun j =>
    hM (N j) (Q j) (hN.1 j) (hQ j) (hmass j) (fun l => T l j) (hT j)
      (fun l n hn => hb l j n (mem_Icc.mp hn).1)
  refine ⟨M, fun j => c j l, v, fun j => hc j l, hv, ?_⟩
  let loss (j : ℕ) := prefixAverage (N j) (fun n => ‖T l j n - ∑ i, c j l i * (v j i n : ℂ)‖)
  have hn (j : ℕ) : 0 ≤ loss j :=
    div_nonneg (sum_nonneg fun _ _ => norm_nonneg _) (Nat.cast_nonneg _)
  exact (limsup_le_of_le (isCoboundedUnder_le_of_le atTop hn)
    (Eventually.of_forall (fun j => herr j l))).trans_lt (by linarith)


end
end ArithmeticShiftLaws.MarkTests
