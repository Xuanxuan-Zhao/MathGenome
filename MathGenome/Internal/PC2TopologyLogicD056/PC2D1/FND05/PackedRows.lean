import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.PackedRows

namespace PC2D1.FND05.Rows
open Finset
variable {B b n : ℕ}

theorem units_eq (B n : ℕ) (h : 1 < B) : units B n = (B ^ n - 1) / (B - 1) := by
  have he : units B n * (B - 1) + 1 = B ^ n := by
    induction n with
    | zero => simp [units]
    | succ n ih =>
      rw [show units B (n+1) = units B n + B^n from sum_range_succ _ _, add_mul,
        Nat.mul_sub (B^n), mul_one, pow_succ]
      have := Nat.mul_le_mul_left (B^n) h.le
      omega
  rw [← he, Nat.add_sub_cancel, Nat.mul_div_cancel _ (by omega : 0 < B - 1)]

@[simp] theorem pack_zero (B : ℕ) (f : ℕ → ℕ) : pack B 0 f = 0 := by simp [pack]

theorem splitPack (B n : ℕ) (f : ℕ → ℕ) :
    pack B (n+1) f = f 0 + B * pack B n (fun i => f (i+1)) := by
  unfold pack
  rw [sum_range_succ', mul_sum, add_comm]
  simp only [pow_zero, mul_one, pow_succ, mul_assoc, mul_comm]

theorem pack_lt (_h : 1 < B) (f : ℕ → ℕ) (hf : ∀ i < n, f i < B) :
    pack B n f < B ^ n := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [splitPack, pow_succ']
    have := Nat.mul_le_mul_left B (Nat.succ_le_of_lt
      (ih (fun i => f (i+1)) (fun i hi => hf _ (by omega))))
    rw [Nat.mul_succ] at this
    have := hf 0 (by omega)
    omega

theorem align (B t : ℕ) (f : ℕ → ℕ) (h : 1 < B) (hf : ∀ i ≤ t, f i < B) :
    let X := pack B (t+1) f
    X % B = f 0 ∧ X / B ^ t = f t ∧ X % B ^ t = pack B t f ∧
    X / B = pack B t (fun i => f (i+1)) := by
  have lo := hf 0 (Nat.zero_le _)
  have hi := pack_lt (n := t) h f (fun i hi => hf i hi.le)
  have last : pack B (t+1) f = pack B t f + B ^ t * f t := by
    unfold pack
    rw [sum_range_succ, mul_comm (f t)]
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [splitPack, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt lo]
  · rw [last, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hi, zero_add]
  · rw [last, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
  · rw [splitPack, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt lo, zero_add]

theorem readDigit (B n : ℕ) (f : ℕ → ℕ) (h : 1 < B) (hf : ∀ i < n, f i < B)
    (i : ℕ) (hi : i < n) : digit B (pack B n f) i = f i := by
  induction i generalizing f n with
  | zero =>
    cases n with
    | zero => omega
    | succ n => simpa [digit] using (align B n f h (fun i hi => hf i (by omega))).1
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [digit, pow_succ', ← Nat.div_div_eq_div_mul,
        (align B n f h (fun i hi => hf i (by omega))).2.2.2]
      exact ih n (fun j => f (j+1)) (fun j hj => hf _ (by omega)) (by omega)

theorem pack_mul (B n k : ℕ) (f : ℕ → ℕ) :
    k * pack B n f = pack B n (fun i => k * f i) := by
  simp [pack, mul_sum, mul_assoc]

theorem pack_const (B n k : ℕ) : k * units B n = pack B n (fun _ => k) := by
  simp [pack, units, mul_sum]

private theorem base_ge (hb : 2 ≤ b) : 4 ≤ 2 ^ b :=
  Nat.pow_le_pow_right (by decide : 0 < 2) hb

theorem and_pack (b n X : ℕ) (f : ℕ → ℕ) (h : 1 < 2 ^ b)
    (hf : ∀ i < n, f i < 2 ^ b) :
    X &&& pack (2^b) n f = pack (2^b) n (fun i => digit (2^b) X i &&& f i) := by
  induction n generalizing X f with
  | zero => simp
  | succ n ih =>
    have ha := align (2^b) n f h (fun i hi => hf i (by omega))
    rw [← Nat.mod_add_div (X &&& _) (2^b), Nat.and_mod_two_pow, Nat.and_div_two_pow,
      ha.1, ha.2.2.2, ih _ _ (fun i hi => hf (i+1) (by omega)), splitPack _ n (fun i => digit _ X i &&& f i)]
    simp [digit, pow_succ', Nat.div_div_eq_div_mul]

private theorem inc_iff (x y : ℕ) : BitIncluded x y ↔ x &&& y = x := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Bool.eq_iff_iff, Bool.and_eq_true]
    exact ⟨And.left, fun hi => ⟨hi, h i hi⟩⟩
  · intro h i hi
    have he := congrArg (fun a : ℕ => a.testBit i) h
    simpa [Nat.testBit_and, hi] using he

private theorem mask (b n X k : ℕ) (h : 1 < 2 ^ b) (hk : 2 ^ k ≤ 2 ^ b) :
    BitIncluded X ((2^k - 1) * units (2^b) n) ↔
      ∃ f, X = pack (2^b) n f ∧ ∀ i < n, f i < 2^k := by
  rw [inc_iff, pack_const, and_pack _ _ _ _ h (fun i hi => by omega)]
  simp only [Nat.and_two_pow_sub_one_eq_mod]
  constructor
  · intro he
    exact ⟨_, he.symm, fun i _ => Nat.mod_lt _ (by positivity)⟩
  · rintro ⟨f, rfl, hf⟩
    apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    dsimp only
    rw [readDigit _ _ f h (fun j hj => (hf j hj).trans_le hk) i hi',
      Nat.mod_eq_of_lt (hf i hi')]

theorem columnMask (b n X : ℕ) (hb : 2 ≤ b) :
    let B := 2 ^ b
    BitIncluded X ((B / 2 - 1) * units B n) ↔
      ∃ f, X = pack B n f ∧ ∀ i < n, f i < B / 2 := by
  have hh : 2^b / 2 = 2^(b-1) := by
    have he : 2^b = 2^(b-1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    rw [he, Nat.mul_div_cancel _ (by decide)]
  have := base_ge hb
  dsimp only
  rw [hh]
  exact mask b n X _ (by omega) (by omega)

theorem selectorMask (b n S : ℕ) (hb : 2 ≤ b) :
    let B := 2 ^ b
    BitIncluded S (units B n) ↔ ∃ s, S = pack B n s ∧ ∀ i < n, s i ≤ 1 := by
  have := base_ge hb
  simpa [Nat.lt_succ_iff] using mask b n S 1 (by omega) (by simp; omega)

theorem selectRows (b n : ℕ) (f s : ℕ → ℕ) (hb : 2 ≤ b) :
    let B := 2 ^ b
    (∀ i < n, f i < B) → (∀ i < n, s i ≤ 1) →
    pack B n f &&& ((B - 1) * pack B n s) = pack B n (fun i => f i * s i) := by
  have := base_ge hb
  intro B hf hs
  unfold B at *
  rw [pack_mul, and_pack _ _ _ _ (by omega) (by
    intro i hi
    rcases Nat.eq_zero_or_pos (s i) with h|h
    · simp [h]
    · rw [show s i = 1 by have := hs i hi; omega, mul_one]; omega)]
  apply sum_congr rfl
  intro i hi
  dsimp only
  have hi' := mem_range.mp hi
  rw [readDigit _ _ _ (by omega) hf _ hi']
  have := hs i hi'
  rcases show s i = 0 ∨ s i = 1 by omega with h|h
  · simp [h]
  · simp [h, Nat.mod_eq_of_lt (hf i hi')]

theorem increment (B n : ℕ) (f s : ℕ → ℕ) (h : 4 ≤ B)
    (hf : ∀ i < n, f i < B / 2) (hs : ∀ i < n, s i ≤ 1) :
    let X := pack B n (fun i => f i * s i) + pack B n s
    X = pack B n (fun i => (f i + 1) * s i) ∧
      ∀ i < n, (f i + 1) * s i < B ∧ digit B X i = (f i + 1) * s i := by
  intro X
  have he : X = pack B n (fun i => (f i + 1) * s i) := by
    simp [X, pack, add_mul, sum_add_distrib]
  have hl : ∀ i < n, (f i + 1) * s i < B := by
    intro i hi
    have := Nat.mul_le_mul_left (f i + 1) (hs i hi)
    have := hf i hi
    omega
  rw [he]
  exact ⟨rfl, fun i hi => ⟨hl i hi, readDigit B n _ (by omega) hl i hi⟩⟩

theorem partition {E : Type} [Fintype E] (b n : ℕ) (s : E → ℕ → ℕ) (hb : 2 ≤ b)
    (hs : ∀ e i, i < n → s e i ≤ 1) :
    let B := 2 ^ b
    let S := fun e => pack B n (s e)
    (Pairwise (fun e d => S e &&& S d = 0) ∧ ∑ e, S e = units B n) ↔
      ∀ i < n, ∃! e, s e i = 1 := by
  classical
  intro B S
  have hB : 4 ≤ B := base_ge hb
  have h : 1 < B := by omega
  have lt (e : E) (i : ℕ) (hi : i < n) : s e i < B := (hs e i hi).trans_lt h
  have total : ∑ e, S e = pack B n (fun i => ∑ e, s e i) := by
    simp only [S, pack, sum_mul]
    rw [sum_comm]
  have hu : units B n = pack B n (fun _ => 1) := by simp [units, pack]
  have single (i : ℕ) (hi : i < n) (e : E)
      (uniq : ∀ d, s d i = 1 → d = e) : ∑ d, s d i = s e i := by
    apply sum_eq_single e
    · intro d _ hd
      have hn : s d i ≠ 1 := fun he => hd (uniq d he)
      have := hs d i hi
      omega
    · simp
  constructor
  · rintro ⟨dis, eq⟩
    have uniq (i : ℕ) (hi : i < n) (e : E) (he : s e i = 1) (d : E)
        (hd : s d i = 1) : d = e := by
      by_contra hne
      have hz := congrArg (fun x => digit B x i) (dis hne)
      change digit B (S d &&& S e) i = digit B 0 i at hz
      have da : digit B (S d &&& S e) i = digit B (S d) i &&& digit B (S e) i := by
        unfold digit B
        rw [← pow_mul, Nat.and_div_two_pow, Nat.and_mod_two_pow]
      rw [da, readDigit B n (s d) h (lt d) i hi, readDigit B n (s e) h (lt e) i hi,
        hd, he, Nat.and_self] at hz
      simp [digit] at hz
    have bound (i : ℕ) (hi : i < n) : ∑ e, s e i < B := by
      by_cases hex : ∃ e, s e i = 1
      · obtain ⟨e, he⟩ := hex
        rw [single i hi e (uniq i hi e he)]
        exact lt e i hi
      · rw [sum_eq_zero (fun e _ => show s e i = 0 by
          have hn : s e i ≠ 1 := fun he => hex ⟨e, he⟩
          have := hs e i hi
          omega)]
        omega
    rw [total, hu] at eq
    intro i hi
    have one := readDigit B n _ h bound i hi
    rw [eq, readDigit B n _ h (fun _ _ => h) i hi] at one
    obtain ⟨e, he⟩ : ∃ e, s e i = 1 := by
      by_contra hn
      rw [sum_eq_zero (fun e _ => show s e i = 0 by
        have ne : s e i ≠ 1 := fun he => hn ⟨e, he⟩
        have := hs e i hi
        omega)] at one
      contradiction
    exact ⟨e, he, uniq i hi e he⟩
  · intro unique
    constructor
    · intro e d hne
      unfold S B
      rw [and_pack _ _ _ _ h (lt d)]
      apply sum_eq_zero
      intro i hi
      dsimp only
      have hi' := mem_range.mp hi
      rw [readDigit _ _ _ h (lt e) i hi']
      obtain ⟨a, _, ha⟩ := unique i hi'
      have ne : ¬ (s e i = 1 ∧ s d i = 1) :=
        fun he => hne ((ha e he.1).trans (ha d he.2).symm)
      have := hs e i hi'
      have := hs d i hi'
      rcases show s e i = 0 ∨ s d i = 0 by omega with he|he <;> simp [he]
    · rw [total, hu]
      apply sum_congr rfl
      intro i hi
      dsimp only
      obtain ⟨e, he, ha⟩ := unique i (mem_range.mp hi)
      rw [single i (mem_range.mp hi) e ha, he]

end PC2D1.FND05.Rows
