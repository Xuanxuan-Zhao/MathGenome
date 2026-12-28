import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND01.TailBounds
import Mathlib.Tactic.Linarith

namespace JointFoundations.FND01.TailBounds

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

private def tail (x : ℕ → F) (n : ℕ) : Set F :=
  {y | ∃ k, n ≤ k ∧ x k = y}

private theorem bounded (x : ℕ → F) (hx : FieldCauchy x) :
    ∃ a b : F, ∀ k, a ≤ x k ∧ x k ≤ b := by
  obtain ⟨N, hN⟩ := hx 1 zero_lt_one
  have extend : ∀ n : ℕ, (∃ a b : F, ∀ k ≥ n, a ≤ x k ∧ x k ≤ b) →
      ∃ a b : F, ∀ k, a ≤ x k ∧ x k ≤ b := by
    intro n
    induction n with
    | zero =>
      rintro ⟨a,b,h⟩
      exact ⟨a,b,fun k => h k (Nat.zero_le k)⟩
    | succ n ih =>
      rintro ⟨a,b,h⟩
      apply ih
      refine ⟨min a (x n), max b (x n), ?_⟩
      intro k hk
      rcases hk.eq_or_lt with rfl | hlt
      · exact ⟨min_le_right _ _, le_max_right _ _⟩
      · exact ⟨(min_le_left _ _).trans (h k hlt).1, (h k hlt).2.trans (le_max_left _ _)⟩
  apply extend N
  refine ⟨x N - 1, x N + 1, ?_⟩
  intro k hk
  obtain ⟨hl,hu⟩ := abs_lt.mp (hN k N hk le_rfl)
  constructor <;> linarith

private theorem glbOfNegatives (hs : HasSuprema F) (S : Set F)
    (hne : S.Nonempty) (hb : BddBelow S) : ∃ a, IsGLB S a := by
  obtain ⟨x,hx⟩ := hne
  obtain ⟨b,hb⟩ := hb
  have hupper : BddAbove ((fun y : F => -y) '' S) := by
    refine ⟨-b, ?_⟩
    rintro _ ⟨y,hy,rfl⟩
    exact neg_le_neg (hb hy)
  obtain ⟨u,hu⟩ := hs ((fun y : F => -y) '' S) ⟨-x,x,hx,rfl⟩ hupper
  refine ⟨-u, ?_, ?_⟩
  · intro y hy
    exact neg_le.mp (hu.1 (show -y ∈ (fun z : F => -z) '' S from ⟨y,hy,rfl⟩))
  · intro y hy
    apply le_neg.mp
    apply hu.2
    rintro _ ⟨z,hz,rfl⟩
    exact neg_le_neg (hy hz)

theorem cauchyConvergenceOfSuprema (_harch : NaturalsUnbounded F) (hs : HasSuprema F)
    (x : ℕ → F) (hx : FieldCauchy x) : ∃ a : F, FieldConverges x a := by
  obtain ⟨b,c,hbc⟩ := bounded x hx
  have bounds (n : ℕ) : ∃ l u, IsGLB (tail x n) l ∧ IsLUB (tail x n) u := by
    have hne : (tail x n).Nonempty := ⟨x n,n,le_rfl,rfl⟩
    have hb : BddBelow (tail x n) := by
      refine ⟨b, ?_⟩
      rintro _ ⟨k,_,rfl⟩
      exact (hbc k).1
    have hc : BddAbove (tail x n) := by
      refine ⟨c, ?_⟩
      rintro _ ⟨k,_,rfl⟩
      exact (hbc k).2
    obtain ⟨l,hl⟩ := glbOfNegatives hs _ hne hb
    obtain ⟨u,hu⟩ := hs _ hne hc
    exact ⟨l,u,hl,hu⟩
  choose l u h using bounds
  have upper (n : ℕ) : u n ∈ upperBounds (Set.range l) := by
    rintro _ ⟨m,rfl⟩
    exact le_trans ((h m).1.1 (show x (max m n) ∈ tail x m from
      ⟨_,le_max_left m n,rfl⟩)) ((h n).2.1 ⟨_,le_max_right m n,rfl⟩)
  obtain ⟨a,ha⟩ := hs (Set.range l) ⟨l 0,0,rfl⟩ ⟨u 0,upper 0⟩
  refine ⟨a, ?_⟩
  intro ε hε
  obtain ⟨N,hN⟩ := hx (ε / 2) (half_pos hε)
  refine ⟨N, ?_⟩
  intro n hn
  -- Both endpoints enclosing a are within half the tolerance of x n.
  have hl : x n - ε / 2 ≤ l n := by
    apply (h n).1.2
    rintro _ ⟨k,hk,rfl⟩
    have := (abs_lt.mp (hN n k hn (hn.trans hk))).2
    linarith
  have hu : u n ≤ x n + ε / 2 := by
    apply (h n).2.2
    rintro _ ⟨k,hk,rfl⟩
    have := (abs_lt.mp (hN k n (hn.trans hk) hn)).2
    linarith
  have hlo : l n ≤ a := ha.1 ⟨n,rfl⟩
  have hhi : a ≤ u n := ha.2 (upper n)
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

end JointFoundations.FND01.TailBounds
