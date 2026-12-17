import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.MarkTables
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.SeparatePartitions
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ValuationLaw

open MeasureTheory Finset
open scoped BigOperators

namespace ArithmeticShiftLaws.MarkTables

namespace Implementation

abbrev labels := MarkTables.labels
noncomputable abbrev weight := @MarkTables.weight
abbrev active := MarkTables.active
noncomputable abbrev ordered := @MarkTables.ordered
noncomputable abbrev evaluate := @MarkTables.evaluate

end Implementation

theorem mem_labels_iff {N p k : ℕ} {Q : Finset ℕ} (hQ : IsPrimeSet Q) :
    (p, k) ∈ labels N Q ↔ p ∈ Q ∧ 0 < k ∧ p ^ k ≤ N := by
  simp only [labels, mem_filter, mem_product, mem_Icc]
  constructor
  · rintro ⟨⟨hp, hk, _⟩, hpow⟩
    exact ⟨hp, hk, hpow⟩
  · rintro ⟨hp, hk, hpow⟩
    exact ⟨⟨hp, hk, (Nat.lt_pow_self (hQ p hp).one_lt).le.trans hpow⟩, hpow⟩

private theorem label_properties {N : ℕ} {Q : Finset ℕ} (b : Label N Q) :
    b.val.1 ∈ Q ∧ 0 < b.val.2 ∧ b.val.1 ^ b.val.2 ≤ N := by
  have h := mem_filter.mp b.property
  have h' := mem_product.mp h.1
  exact ⟨h'.1, (mem_Icc.mp h'.2).1, h.2⟩

theorem mem_active_iff {N n : ℕ} {Q : Finset ℕ} {b : Label N Q} :
    b ∈ active N Q n ↔ primeExponent b.val.1 n = b.val.2 := by
  simp [active]

private theorem prime_injective_on_active {N n : ℕ} {Q : Finset ℕ} :
    Set.InjOn (fun b : Label N Q => b.val.1) (active N Q n : Set (Label N Q)) := by
  intro b hb c hc heq
  apply Subtype.ext
  apply Prod.ext heq
  change b.val.1 = c.val.1 at heq
  rw [← mem_active_iff.mp hb, ← mem_active_iff.mp hc, heq]

theorem ordered_mem {N n j : ℕ} {Q : Finset ℕ} (h : (active N Q n).card = j)
    (i : Fin j) : ordered h i ∈ active N Q n :=
  ((Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans h)).symm i).property

theorem exists_ordered_eq {N n j : ℕ} {Q : Finset ℕ} (h : (active N Q n).card = j)
    {b : Label N Q} (hb : b ∈ active N Q n) : ∃ i, ordered h i = b := by
  let e := Fintype.equivFinOfCardEq ((Fintype.card_coe (active N Q n)).trans h)
  exact ⟨e ⟨b, hb⟩, congrArg Subtype.val (e.symm_apply_apply ⟨b, hb⟩)⟩

theorem ordered_prime_injective {N n j : ℕ} {Q : Finset ℕ} (h : (active N Q n).card = j) :
    Function.Injective (fun i => (ordered h i).val.1) := by
  intro i k heq
  apply (Fintype.equivFinOfCardEq ((Fintype.card_coe (active N Q n)).trans h)).symm.injective
  apply Subtype.ext
  exact prime_injective_on_active (ordered_mem h i) (ordered_mem h k) heq

private theorem average_mono {N : ℕ} {f g : ℕ → ℝ}
    (h : ∀ n ∈ Icc 1 N, f n ≤ g n) : prefixAverage N f ≤ prefixAverage N g :=
  div_le_div_of_nonneg_right (sum_le_sum h) (by positivity)

private theorem average_sum {I : Type*} (N : ℕ) (s : Finset I) (f : I → ℕ → ℝ) :
    prefixAverage N (fun n => ∑ i ∈ s, f i n) = ∑ i ∈ s, prefixAverage N (f i) := by
  simp only [CoreSpec.prefixAverage]
  rw [sum_comm, sum_div]

private theorem average_indicator (N : ℕ) (hN : 0 < N) (A : Set ℕ)
    [DecidablePred (· ∈ A)] (c : ℝ) :
    prefixAverage N (fun n => if n ∈ A then c else 0) =
      c * (uniformPrefix N hN : Measure ℕ).real A := by
  rw [prefixAverage_eq_integral]
  rw [show (fun n => if n ∈ A then c else 0) = A.indicator (fun _ => c) by
    ext n; by_cases hn : n ∈ A <;> simp [Set.indicator, hn],
    integral_indicator_const c MeasurableSet.of_discrete, smul_eq_mul, mul_comm]

theorem active_card_eq {N n : ℕ} {Q : Finset ℕ} (hQ : IsPrimeSet Q)
    (hn : n ∈ Icc 1 N) : (active N Q n).card = (Q.filter fun p => p ∣ n).card := by
  have hn0 : n ≠ 0 := by have := (mem_Icc.mp hn).1; omega
  have hin (p : ℕ) (hp : p ∈ Q.filter fun p => p ∣ n) :
      (p, primeExponent p n) ∈ labels N Q := by
    obtain ⟨hpQ, hpd⟩ := mem_filter.mp hp
    have hp' := hQ p hpQ
    have hk : 0 < primeExponent p n := by
      change 1 ≤ n.factorization p
      simpa using (hp'.pow_dvd_iff_le_factorization (k := 1) hn0).mp (by simpa using hpd)
    have hd := (hp'.pow_dvd_iff_le_factorization hn0).mpr
      (le_rfl : primeExponent p n ≤ n.factorization p)
    exact (mem_labels_iff hQ).mpr
      ⟨hpQ, hk, (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hd).trans (mem_Icc.mp hn).2⟩
  refine Finset.card_bij (fun b _ => b.val.1) (fun b hb => ?_)
    (fun _ hb _ hc he => prime_injective_on_active hb hc he) ?_
  · refine mem_filter.mpr ⟨(label_properties b).1, ?_⟩
    have hb' : 1 ≤ n.factorization b.val.1 :=
      (label_properties b).2.1.trans_eq (mem_active_iff.mp hb).symm
    simpa using (hQ _ (label_properties b).1).pow_dvd_iff_le_factorization
      (k := 1) hn0 |>.mpr hb'
  · intro p hp
    exact ⟨⟨(p, primeExponent p n), hin p hp⟩, mem_active_iff.mpr rfl, rfl⟩

theorem expectedCount : Specs.expectedCount := by
  classical
  intro N Q hQ hN R hR
  refine le_trans (average_mono (g := fun n => ∑ p ∈ Q, if p ∣ n then (1 : ℝ) else 0) ?_) ?_
  · intro n hn
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, active_card_eq hQ hn]
  · rw [average_sum]
    refine (sum_le_sum fun p hp => ?_).trans hR
    rw [show (fun n : ℕ => if p ∣ n then (1 : ℝ) else 0) =
      (fun n : ℕ => if n ∈ {n | p ∣ n} then (1 : ℝ) else 0) from rfl,
      average_indicator, one_mul]
    simpa using prime_pow_dvd_probability_le N hN p 1 (hQ p hp)

private theorem exponentWeights_le (N p : ℕ) (hp : p.Prime) :
    (∑ k ∈ Icc 1 N, ((p : ℝ) ^ k)⁻¹) ≤ 2 * (p : ℝ)⁻¹ := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  calc
    _ = ∑ k ∈ range N, ((p : ℝ) ^ (k + 1))⁻¹ := by
      apply sum_bij (fun k _ => k - 1)
      · intro k hk
        have := mem_Icc.mp hk
        exact mem_range.mpr (by omega)
      · intro i hi k hk eq
        have := (mem_Icc.mp hi).1
        have := (mem_Icc.mp hk).1
        omega
      · intro k hk
        have := mem_range.mp hk
        exact ⟨k + 1, mem_Icc.mpr (by omega), by omega⟩
      · intro k hk
        have := (mem_Icc.mp hk).1
        rw [show k - 1 + 1 = k by omega]
    _ ≤ ∑ k ∈ range N, (p : ℝ)⁻¹ * ((2 : ℝ)⁻¹) ^ k := by
      apply sum_le_sum
      intro k _
      rw [← inv_pow, pow_succ']
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (inv_anti₀ (by norm_num) hp2) k) (by positivity)
    _ ≤ _ := by
      rw [← mul_sum, mul_comm 2]
      exact mul_le_mul_of_nonneg_left (by simpa only [one_div] using sum_geometric_two_le N) (by positivity)

theorem totalWeight : Specs.totalWeight := by
  classical
  intro N Q hQ R hR
  calc
    _ = ∑ b ∈ labels N Q, ((b.1 : ℝ) ^ b.2)⁻¹ := by
      exact sum_attach (labels N Q) (fun b : ℕ × ℕ => ((b.1 : ℝ) ^ b.2)⁻¹)
    _ ≤ ∑ b ∈ Q ×ˢ Icc 1 N, ((b.1 : ℝ) ^ b.2)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)
    _ ≤ 2 * R := by
      rw [sum_product]
      refine (sum_le_sum fun p hp => exponentWeights_le N p (hQ p hp)).trans ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hR (by norm_num)

theorem tupleBound : Specs.tupleBound := by
  classical
  intro N hN Q hQ j x hx
  let emb : Fin j ↪ ℕ := ⟨fun i => (x i).val.1, hx⟩
  let S := univ.map emb
  let k (p : ℕ) : ℕ := if h : ∃ i, emb i = p then (x h.choose).val.2 else 0
  have hk (i : Fin j) : k (emb i) = (x i).val.2 := by
    unfold k
    split
    · rename_i h
      rw [emb.injective h.choose_spec]
    · rename_i h
      exact (h ⟨i, rfl⟩).elim
  have hS : IsPrimeSet S := by
    intro p hp
    obtain ⟨i, _, rfl⟩ := mem_map.mp hp
    exact hQ _ (label_properties (x i)).1
  have he : {n | ∀ i, x i ∈ active N Q n} = {n | ∀ p ∈ S, primeExponent p n = k p} := by
    ext n
    simp only [Set.mem_ofPred_eq, mem_active_iff]
    constructor
    · intro h p hp
      obtain ⟨i, _, rfl⟩ := mem_map.mp hp
      rw [hk]
      exact h i
    · intro h i
      change primeExponent (emb i) n = _
      simpa only [hk] using h (emb i) (mem_map.mpr ⟨i, mem_univ _, rfl⟩)
  rw [he]
  refine (prime_exponents_probability_le N hN S hS k).trans_eq ?_
  simp only [S, prod_map, hk]
  rfl


private theorem readMean_le {N j : ℕ} {Q : Finset ℕ} (hN : 0 < N) (hQ : IsPrimeSet Q)
    (σ : Equiv.Perm (Fin j)) (bad : (Fin j → Label N Q) → Prop) [DecidablePred bad]
    (loss : (Fin j → Label N Q) → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hloss : ∀ x, Function.Injective (fun i => (x i).val.1) →
      loss x ≤ if bad x then B else 0) :
    prefixAverage N (fun n => if h : (active N Q n).card = j then
      loss (ordered h ∘ σ) else 0) ≤
        B * (∑ x : Fin j → Label N Q, if bad x then ∏ i, weight (x i) else 0) := by
  classical
  let A (x : Fin j → Label N Q) : Set ℕ := {n | ∀ i, x i ∈ active N Q n}
  let F (x : Fin j → Label N Q) (n : ℕ) : ℝ :=
    if bad x ∧ Function.Injective (fun i => (x i).val.1) then
      if n ∈ A x then B else 0 else 0
  have hF (x n) : 0 ≤ F x n := by dsimp [F]; split_ifs <;> positivity
  calc
    _ ≤ prefixAverage N (fun n => ∑ x, F x n) := by
      apply average_mono
      intro n _
      split
      · rename_i hn
        let x := ordered hn ∘ σ
        have hinj : Function.Injective (fun i => (x i).val.1) :=
          (ordered_prime_injective hn).comp σ.injective
        have hmem : n ∈ A x := fun i => ordered_mem hn (σ i)
        have hpoint : loss x ≤ F x n := by
          simpa [F, hinj, hmem] using hloss x hinj
        exact hpoint.trans (single_le_sum (fun y _ => hF y n) (mem_univ x))
      · exact sum_nonneg fun x _ => hF x n
    _ = ∑ x, prefixAverage N (F x) := average_sum N _ F
    _ ≤ _ := by
      rw [mul_sum]
      apply sum_le_sum
      intro x _
      by_cases hb : bad x
      · by_cases hx : Function.Injective (fun i => (x i).val.1)
        · simp only [F, hb, hx, and_self, ite_true]
          rw [average_indicator N hN (A x)]
          exact mul_le_mul_of_nonneg_left (tupleBound N hN Q hQ j x hx) hB
        · simpa [F, hb, hx, CoreSpec.prefixAverage] using
            (show 0 ≤ B * ∏ i, weight (x i) from
              mul_nonneg hB (prod_nonneg fun i _ => by unfold weight; positivity))
      · simp [F, hb, CoreSpec.prefixAverage]

private theorem weight_pos {N : ℕ} {Q : Finset ℕ} (hQ : IsPrimeSet Q) (x : Label N Q) :
    0 < weight x := by
  have hp : (0 : ℝ) < x.val.1 := by exact_mod_cast (hQ _ (label_properties x).1).pos
  unfold weight
  positivity

private theorem raw_disagreement {N j : ℕ} {Q : Finset ℕ} (hQ : IsPrimeSet Q)
    (R : ℝ) (hR : (∑ p ∈ Q, (p : ℝ)⁻¹) ≤ R) (δ : ℝ) (hδ : 0 < δ)
    (bad : (Fin j → Label N Q) → Prop) [DecidablePred bad]
    (h : (∑ x : Fin j → Label N Q, if bad x then
      ∏ i, weight (x i) / (∑ b : Label N Q, weight b) else 0) ≤ δ) :
    (∑ x : Fin j → Label N Q, if bad x then ∏ i, weight (x i) else 0) ≤
      (2 * R) ^ j * δ := by
  classical
  let S : ℝ := ∑ b : Label N Q, weight b
  have hS : 0 ≤ S := sum_nonneg fun b _ => (weight_pos hQ b).le
  have hw (b : Label N Q) : S * (weight b / S) = weight b :=
    mul_div_cancel₀ _ ((single_le_sum
      (fun y _ => (weight_pos hQ y).le) (mem_univ b) : weight b ≤ S).trans_lt'
        (weight_pos hQ b)).ne'
  calc
    _ = S ^ j * ∑ x : Fin j → Label N Q, if bad x then
          ∏ i, weight (x i) / S else 0 := by
      rw [mul_sum]
      apply sum_congr rfl
      intro x _
      split_ifs with hx
      · rw [← show (∏ _ : Fin j, S) = S ^ j by simp, ← prod_mul_distrib]
        exact prod_congr rfl fun i _ => (hw (x i)).symm
      · rw [mul_zero]
    _ ≤ (2 * R) ^ j * δ :=
      (mul_le_mul_of_nonneg_left h (pow_nonneg hS _)).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hS (totalWeight N Q hQ R hR) _) hδ.le)


private noncomputable def signs {j a r : ℕ}
    (p : Fin r → MvPolynomial (Fin j × Fin a) ℝ)
    (x : Fin j → PartitionPacking.Point a) : Fin r → Bool × Bool :=
  fun k => AffineSignCount.threeWaySign (MvPolynomial.eval (fun i => x i.1 i.2) (p k))

private theorem finiteSigns (j a r D L : ℕ) (δ : ℝ) (hδ : 0 < δ) : ∃ K : ℕ,
    ∀ (N : ℕ) (Q : Finset ℕ), IsPrimeSet Q →
      ∀ (mark : Label N Q → PartitionPacking.Point a)
        (p : Fin L → Fin r → MvPolynomial (Fin j × Fin a) ℝ),
      (∀ l k, (p l k).totalDegree ≤ D) →
      ∃ (cell : Fin j → Label N Q → Option (Fin K))
        (tab : (Fin j → Option (Fin K)) → Fin L → Fin r → Bool × Bool),
        (∑ x : Fin j → Label N Q,
          if ∃ l, signs (p l) (mark ∘ x) ≠ tab (fun i => cell i (x i)) l then
            ∏ i, weight (x i) / (∑ b : Label N Q, weight b) else 0) ≤ δ := by
  classical
  let I := Fin L × Fin r × Bool
  let e := Fintype.equivFin I
  obtain ⟨K, hK⟩ := SeparatePartitions.simultaneousPartitions
    j a r D (Fintype.card I) δ hδ
  refine ⟨K, ?_⟩
  intro N Q hQ mark p hp
  let S := ∑ b : Label N Q, weight b
  let w : Fin j → Label N Q → ℝ := fun _ b => weight b / S
  by_cases h : Nonempty (Label N Q) ∨ j = 0
  · have hsum : ∀ i, ∑ b, w i b = 1 := by
      intro i
      have hS : 0 < S := by
        rcases h with hb | hz
        · obtain ⟨b⟩ := hb
          exact (weight_pos hQ b).trans_le
            (single_le_sum (fun y _ => (weight_pos hQ y).le) (mem_univ b))
        · exact (Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt) hz).elim
      exact (sum_div _ _ _).symm.trans (div_self hS.ne')
    let polys (t : Fin (Fintype.card I)) := p (e.symm t).1
    let rule (t : Fin (Fintype.card I)) (v : Fin r → Bool × Bool) :=
      if (e.symm t).2.2 then (v (e.symm t).2.1).2 else (v (e.symm t).2.1).1
    obtain ⟨cell, T, hT⟩ := hK (fun _ => Label N Q) (fun _ => mark) w
      (fun _ b => div_nonneg (weight_pos hQ b).le
        (sum_nonneg fun y _ => (weight_pos hQ y).le)) hsum polys
      (fun t k => hp (e.symm t).1 k) rule
    let readBit (y : Fin j → Option (Fin K)) (t : I) : Bool :=
      if hy : ∀ i, (y i).isSome then T (fun i => (y i).get (hy i)) (e t) else false
    refine ⟨fun i b => some (cell i b),
      fun y l k => (readBit y (l, k, false), readBit y (l, k, true)), ?_⟩
    refine le_trans (sum_le_sum fun x _ => ?_) hT.le
    split_ifs with hbad hbit hbit
    · rfl
    · exfalso
      obtain ⟨l, hl⟩ := hbad
      apply hl
      have hb t : SeparatePartitions.polynomialTest (polys t) (rule t) (fun i => mark (x i)) =
          T (fun i => cell i (x i)) t := not_ne_iff.mp fun hn => hbit ⟨t, hn⟩
      funext k
      apply Prod.ext
      · simpa [SeparatePartitions.polynomialTest, polys, rule, readBit, signs]
          using hb (e (l, k, false))
      · simpa [SeparatePartitions.polynomialTest, polys, rule, readBit, signs]
          using hb (e (l, k, true))
    · exact prod_nonneg fun i _ => div_nonneg (weight_pos hQ (x i)).le
        (sum_nonneg fun y _ => (weight_pos hQ y).le)
    · rfl
  · let i : Fin j := ⟨0, Nat.pos_of_ne_zero (fun hz => h (Or.inr hz))⟩
    refine ⟨fun _ _ => none, fun _ _ _ => (false, false), ?_⟩
    rw [sum_eq_zero (fun x _ => (h (Or.inl ⟨x i⟩)).elim)]
    exact hδ.le

private noncomputable def permMean {j : ℕ} (f : Equiv.Perm (Fin j) → ℂ) : ℂ :=
  (∑ σ, f σ) / (Fintype.card (Equiv.Perm (Fin j)) : ℂ)

private theorem scaled_norm_permMean {j : ℕ} (f : Equiv.Perm (Fin j) → ℂ) :
    (Fintype.card (Equiv.Perm (Fin j)) : ℝ) * ‖permMean f‖ ≤ ∑ σ, ‖f σ‖ := by
  have h : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin j)) := by
    exact_mod_cast Fintype.card_pos (α := Equiv.Perm (Fin j))
  rw [permMean, norm_div, Complex.norm_natCast, mul_div_cancel₀ _ h.ne']
  exact norm_sum_le _ _

private theorem sub_permMean {j : ℕ} (z : ℂ) (f : Equiv.Perm (Fin j) → ℂ) :
    z - permMean f = permMean (fun σ => z - f σ) := by
  have h : (Fintype.card (Equiv.Perm (Fin j)) : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := Equiv.Perm (Fin j))).ne'
  unfold permMean
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, Finset.card_univ, sub_div,
    mul_div_cancel_left₀ z h]


private theorem average_mul {N : ℕ} (d : ℝ) (f : ℕ → ℝ) :
    prefixAverage N (fun n => d * f n) = d * prefixAverage N f := by
  simp only [CoreSpec.prefixAverage, ← mul_sum, mul_div_assoc]

private noncomputable def clip (M : ℝ) (z : ℂ) : ℂ :=
  if ‖z‖ ≤ M then z else 0

private theorem norm_clip_le {M : ℝ} (hM : 0 ≤ M) (z : ℂ) : ‖clip M z‖ ≤ M := by
  unfold clip
  split <;> simp_all

theorem commonTables : Specs.commonTables := by
  classical
  intro J a r D L δ hδ
  choose K hK using fun j : Fin (J + 1) => finiteSigns j.val a r D L δ hδ
  let C := (j : Fin (J + 1)) → Fin j.val → Option (Fin (K j))
  let e := Fintype.equivFin C
  refine ⟨Fintype.card C, ?_⟩
  intro N Q hQ hN R M hR hM mark p hp decode hbound hsymm
  choose part T hT using fun j => hK j N Q hQ mark (p j) (hp j)
  let cell (b : Label N Q) := e (fun j i => part j i b)
  let f j (x : Fin j.val → Label N Q) (l : Fin L) :=
    evaluate (p j l) (decode j l) (mark ∘ x)
  let raw j (x : Fin j.val → Fin (Fintype.card C)) l :=
    clip M (decode j l (T j (fun i => e.symm (x i) j i) l))
  let table j (x : Fin j.val → Fin (Fintype.card C)) l :=
    permMean fun σ => raw j (x ∘ σ) l
  refine ⟨cell, table, ?_, ?_, ?_⟩
  · intro j x l
    let d := Fintype.card (Equiv.Perm (Fin j.val))
    have hd : (0 : ℝ) < d := by exact_mod_cast Fintype.card_pos (α := Equiv.Perm (Fin j.val))
    apply le_of_mul_le_mul_left _ hd
    calc
      _ ≤ ∑ σ : Equiv.Perm (Fin j.val), ‖raw j (x ∘ σ) l‖ := scaled_norm_permMean _
      _ ≤ ∑ _ : Equiv.Perm (Fin j.val), M := sum_le_sum fun σ _ => norm_clip_le hM _
      _ = (d : ℝ) * M := by simp [d, nsmul_eq_mul]
  · intro j x l τ
    unfold table permMean
    congr 1
    exact Equiv.sum_comp (Equiv.mulLeft τ) (fun σ => raw j (x ∘ σ) l)
  · intro j l
    let B := 2 * M * (2 * R) ^ j.val * δ
    let d := Fintype.card (Equiv.Perm (Fin j.val))
    have hd : (0 : ℝ) < d := by exact_mod_cast Fintype.card_pos (α := Equiv.Perm (Fin j.val))
    let bad (x : Fin j.val → Label N Q) :=
      ∃ l, signs (p j l) (mark ∘ x) ≠ T j (fun i => part j i (x i)) l
    let loss (x : Fin j.val → Label N Q) := ‖f j x l - raw j (cell ∘ x) l‖
    have hloss (x : Fin j.val → Label N Q) (hx : Function.Injective (fun i => (x i).val.1)) :
        loss x ≤ if bad x then 2 * M else 0 := by
      by_cases hb : bad x
      · rw [ite_eq_left hb]
        calc
          _ ≤ ‖f j x l‖ + ‖raw j (cell ∘ x) l‖ := norm_sub_le _ _
          _ ≤ 2 * M := by
            have hf := hbound j l x hx
            have hr := norm_clip_le hM (decode j l (T j (fun i => e.symm (cell (x i)) j i) l))
            change ‖f j x l‖ ≤ M at hf
            change ‖raw j (cell ∘ x) l‖ ≤ M at hr
            linarith
      · rw [ite_eq_right hb]
        have hs : signs (p j l) (mark ∘ x) = T j (fun i => part j i (x i)) l :=
          not_ne_iff.mp fun hn => hb ⟨l, hn⟩
        have hr : raw j (cell ∘ x) l = f j x l := by
          change clip M (decode j l (T j (fun i => e.symm (e (fun j i' => part j i' (x i))) j i) l)) = _
          simp only [Equiv.symm_apply_apply, ← hs]
          change clip M (f j x l) = f j x l
          exact ite_eq_left (hbound j l x hx)
        simp [loss, hr]
    have hraw (σ : Equiv.Perm (Fin j.val)) :
        prefixAverage N (fun n => if h : (active N Q n).card = j.val then
          loss (ordered h ∘ σ) else 0) ≤ B := by
      refine (readMean_le hN hQ σ bad loss (2 * M) (by positivity) hloss).trans ?_
      have h := raw_disagreement hQ R hR δ hδ bad (hT j)
      calc
        _ ≤ (2 * M) * ((2 * R) ^ j.val * δ) :=
          mul_le_mul_of_nonneg_left h (by positivity)
        _ = B := by simp [B, mul_assoc]
    apply le_of_mul_le_mul_left _ hd
    rw [← average_mul]
    let F (σ : Equiv.Perm (Fin j.val)) (n : ℕ) :=
      if h : (active N Q n).card = j.val then loss (ordered h ∘ σ) else 0
    calc
      _ ≤ prefixAverage N (fun n => ∑ σ, F σ n) := by
        apply average_mono
        intro n _
        by_cases hn : (active N Q n).card = j.val
        · simp only [F, dite_eq_left hn]
          change (d : ℝ) * ‖f j (ordered hn) l - permMean
            (fun σ => raw j ((cell ∘ ordered hn) ∘ σ) l)‖ ≤ _
          rw [sub_permMean]
          refine (scaled_norm_permMean _).trans_eq ?_
          apply sum_congr rfl
          intro σ _
          have hs := hsymm j l (ordered hn) (ordered_prime_injective hn) σ
          change f j (ordered hn ∘ σ) l = f j (ordered hn) l at hs
          exact congrArg (fun z : ℂ => ‖z - raw j ((cell ∘ ordered hn) ∘ σ) l‖) hs.symm
        · simp [F, hn]
      _ = ∑ σ, prefixAverage N (F σ) := average_sum N _ F
      _ ≤ ∑ _ : Equiv.Perm (Fin j.val), B := sum_le_sum fun σ _ => hraw σ
      _ = (d : ℝ) * B := by simp [d, nsmul_eq_mul]

end ArithmeticShiftLaws.MarkTables
