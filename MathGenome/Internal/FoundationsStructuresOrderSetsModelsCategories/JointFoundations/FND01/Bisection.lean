import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND01.Bisection
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Order.Monotone.Basic

namespace JointFoundations.FND01.Bisection

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

private theorem widths_vanish (arch : NaturalsUnbounded F) (d : F) (hd : 0 < d) :
    FieldConverges (fun n : ℕ => d / 2 ^ n) 0 := by
  intro ε hε
  obtain ⟨N, hN⟩ := arch (d / ε)
  refine ⟨N, fun n hn => ?_⟩
  have hp : (n : F) < (2 : F) ^ n := by exact_mod_cast Nat.lt_two_pow_self
  have h := (div_lt_iff₀ hε).mp (hN.trans_le (Nat.cast_le.mpr hn) |>.trans hp)
  have ht : (0 : F) < 2 ^ n := pow_pos zero_lt_two _
  rw [sub_zero, abs_of_pos (div_pos hd ht), div_lt_iff₀ ht, mul_comm]
  exact h

private theorem trapped_cauchy (a b y : ℕ → F)
    (hw : FieldConverges (fun n => b n - a n) 0)
    (hy : ∀ N n, N ≤ n → a N ≤ y n ∧ y n ≤ b N) : FieldCauchy y := by
  intro ε hε
  obtain ⟨N, hN⟩ := hw ε hε
  refine ⟨N, fun n m hn hm => abs_lt.mpr ?_⟩
  have h := (abs_lt.mp (hN N le_rfl)).2
  obtain ⟨hn₁, hn₂⟩ := hy N n hn
  obtain ⟨hm₁, hm₂⟩ := hy N m hm
  constructor <;> linarith

private theorem common_limit {S : Set F} {a b : ℕ → F}
    (ha : ∀ n, ∃ s ∈ S, a n < s) (hb : ∀ n, b n ∈ upperBounds S)
    (hw : FieldConverges (fun n => b n - a n) 0)
    (x : F) (hx : FieldConverges a x) : FieldConverges b x ∧ IsLUB S x := by
  have hbx : FieldConverges b x := by
    intro ε hε
    obtain ⟨N, hN⟩ := hx (ε / 2) (half_pos hε)
    obtain ⟨M, hM⟩ := hw (ε / 2) (half_pos hε)
    refine ⟨max N M, fun n hn => abs_lt.mpr ?_⟩
    obtain ⟨hl, hu⟩ := abs_lt.mp (hN n (le_max_left _ _ |>.trans hn))
    obtain ⟨hl', hu'⟩ := abs_lt.mp (hM n (le_max_right _ _ |>.trans hn))
    constructor <;> linarith
  refine ⟨hbx, ?_, ?_⟩
  · intro s hs
    by_contra! h
    obtain ⟨N, hN⟩ := hbx (s - x) (sub_pos.mpr h)
    linarith [(abs_lt.mp (hN N le_rfl)).2, hb N hs]
  · intro u hu
    by_contra! h
    obtain ⟨N, hN⟩ := hx (x - u) (sub_pos.mpr h)
    obtain ⟨s, hs, hlt⟩ := ha N
    linarith [(abs_lt.mp (hN N le_rfl)).1, hu hs]

theorem exists_intervals :
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F],
    NaturalsUnbounded F → ∀ S : Set F, S.Nonempty → BddAbove S →
    ∃ a b : ℕ → F,
      (∀ n, ∃ s ∈ S, a n < s) ∧
      (∀ n, b n ∈ upperBounds S) ∧
      Monotone a ∧ Antitone b ∧
      (∀ n, let c := (a n + b n) / 2
            (c ∈ upperBounds S → a (n+1) = a n ∧ b (n+1) = c) ∧
            (c ∉ upperBounds S → a (n+1) = c ∧ b (n+1) = b n)) ∧
      (∀ n, b n - a n = (b 0 - a 0) / 2 ^ n) ∧
      FieldConverges (fun n => b n - a n) 0 ∧
      FieldCauchy a ∧ FieldCauchy b ∧
      ∀ x, FieldConverges a x → FieldConverges b x ∧ IsLUB S x := by
  classical
  intro F _ _ _ arch S hS hB
  obtain ⟨s, hs⟩ := hS
  obtain ⟨u, hu⟩ := hB
  let step := fun p : F × F =>
    let c := (p.1 + p.2) / 2
    if c ∈ upperBounds S then (p.1, c) else (c, p.2)
  let p : ℕ → F × F := Nat.rec (motive := fun _ => F × F) (s - 1, u) (fun _ => step)
  let a := fun n => (p n).1
  let b := fun n => (p n).2
  let c := fun n => (a n + b n) / 2
  have rule (n : ℕ) :
      (c n ∈ upperBounds S → a (n+1) = a n ∧ b (n+1) = c n) ∧
      (c n ∉ upperBounds S → a (n+1) = c n ∧ b (n+1) = b n) := by
    have he : p (n+1) = if c n ∈ upperBounds S then (a n, c n) else (c n, b n) := rfl
    constructor
    · intro h
      rw [ite_eq_left h] at he
      have hl := congrArg Prod.fst he
      have hr := congrArg Prod.snd he
      exact ⟨hl, hr⟩
    · intro h
      rw [ite_eq_right h] at he
      have hl := congrArg Prod.fst he
      have hr := congrArg Prod.snd he
      exact ⟨hl, hr⟩
  have inv (n : ℕ) : (∃ t ∈ S, a n < t) ∧ b n ∈ upperBounds S := by
    induction n with
    | zero => exact ⟨⟨s, hs, sub_lt_self s zero_lt_one⟩, hu⟩
    | succ n ih =>
      by_cases h : c n ∈ upperBounds S
      · obtain ⟨hl, hr⟩ := (rule n).1 h
        rw [hl, hr]
        exact ⟨ih.1, h⟩
      · obtain ⟨hl, hr⟩ := (rule n).2 h
        rw [hl, hr]
        refine ⟨?_, ih.2⟩
        by_contra! h'
        exact h (fun _ ht => h' _ ht)
  have ab (n : ℕ) : a n < b n := by
    obtain ⟨t, ht, hlt⟩ := (inv n).1
    exact hlt.trans_le ((inv n).2 ht)
  have nextPair (n : ℕ) : a n ≤ a (n+1) ∧ b (n+1) ≤ b n ∧
      b (n+1) - a (n+1) = (b n - a n) / 2 := by
    by_cases h : c n ∈ upperBounds S
    · obtain ⟨hl, hr⟩ := (rule n).1 h
      rw [hl, hr]
      dsimp [c]
      constructor <;> [exact le_rfl; constructor <;> linarith [ab n]]
    · obtain ⟨hl, hr⟩ := (rule n).2 h
      rw [hl, hr]
      dsimp [c]
      refine ⟨?_, le_rfl, ?_⟩ <;> linarith [ab n]
  have ma : Monotone a := monotone_nat_of_le_succ fun n => (nextPair n).1
  have mb : Antitone b := antitone_nat_of_succ_le fun n => (nextPair n).2.1
  have width (n : ℕ) : b n - a n = (b 0 - a 0) / 2 ^ n := by
    induction n with
    | zero => rw [pow_zero, div_one]
    | succ n ih => rw [(nextPair n).2.2, ih, div_div, pow_succ]
  have hw : FieldConverges (fun n => b n - a n) 0 := by
    rw [show (fun n => b n - a n) = (fun n => (b 0 - a 0) / 2 ^ n) from funext width]
    exact widths_vanish arch _ (sub_pos.mpr (ab 0))
  have ha := fun n => (inv n).1
  have hb := fun n => (inv n).2
  exact ⟨a, b, ha, hb, ma, mb, rule, width, hw,
    trapped_cauchy a b a hw (fun _ n h => ⟨ma h, (ab n).le.trans (mb h)⟩),
    trapped_cauchy a b b hw (fun _ n h => ⟨(ma h).trans (ab n).le, mb h⟩),
    common_limit ha hb hw⟩

end JointFoundations.FND01.Bisection
