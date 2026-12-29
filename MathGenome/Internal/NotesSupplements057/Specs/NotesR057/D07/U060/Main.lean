import MathGenome.Internal.D07.Ch04.DirectProducts
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Group.PUnit
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Ring.Parity

/-! R057-D07-060, supplement to K07.04.direct_products. -/
namespace Specs.NotesR057.D07.U060

open _root_.D07.Ch04.DirectProducts
universe u v

def InfiniteSupport : Prop :=
  ∀ (I : Type u) (G : I → Type v) [∀ i, Group (G i)],
    Set.Infinite {i | Nontrivial (G i)} →
    ∃ x : ∀ i, G i, {i | x i ≠ 1} = {i | Nontrivial (G i)} ∧
      Set.Infinite {i | x i ≠ 1}

def Restriction : Prop :=
  ∀ (I : Type u) (G : I → Type v) [∀ i, Group (G i)] (S : Set I) (x : ∀ i, G i),
    Set.Finite {i | x i ≠ 1} → Set.Finite {i : S | x i.val ≠ 1}

def AdditiveProper : Prop :=
  ∀ (I : Type u) (A : I → Type v) [∀ i, AddCommGroup (A i)],
    Set.Infinite {i | Nontrivial (A i)} →
    (∃ x : ∀ i, A i, {i | x i ≠ 0} = {i | Nontrivial (A i)} ∧
      Set.Infinite {i | x i ≠ 0}) ∧
    ¬ Function.Surjective (directSumInclusion I A)

def evenFactor (n : ℕ) : Type := if Even n then ℤ else PUnit

instance evenFactorGroup (n : ℕ) : AddCommGroup (evenFactor n) := by
  unfold evenFactor
  split <;> infer_instance

def EvenExample : Prop :=
  {n | Nontrivial (evenFactor n)} = {n : ℕ | Even n} ∧
  Set.Infinite {n : ℕ | Even n} ∧
  (¬ ∀ n, Nontrivial (evenFactor n)) ∧
  (∃ x : ∀ n, evenFactor n, {n | x n ≠ 0} = {n : ℕ | Even n} ∧
    Set.Infinite {n | x n ≠ 0}) ∧
  ¬ Function.Surjective (directSumInclusion ℕ evenFactor)

end Specs.NotesR057.D07.U060
