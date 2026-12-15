import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingModel
import Mathlib.Algebra.Group.End
import Mathlib.Dynamics.Ergodic.MeasurePreserving

open MeasureTheory

namespace OrdinaryV89.CodingObservableSpec

open CodingModelSpec

noncomputable section

universe u v w

variable {Ω : Type u} [mΩ : MeasurableSpace Ω]

/-- The finite-valued real observable and its prescribed dilation signs. -/
structure Observable (P : PrefixModel Ω) where
  V : Ω → ℝ
  measurable_V : NullMeasurable V P.toPrefixData.reference
  finite_range : (Set.range V).Finite
  abs_le_one : ∀ x, |V x| ≤ 1
  χ : ℕ+ → ℝ
  sign : ∀ a, χ a = -1 ∨ χ a = 1
  dilate : ∀ a, ∀ᵐ x ∂P.toPrefixData.reference, V (P.D a x) = χ a * V x

/-- The signed iterate of the shift, using its inverse at negative indices. -/
def shift (P : PrefixModel Ω) (i : ℤ) : Ω → Ω :=
  (P.S.toEquiv ^ i : Equiv.Perm Ω)

/-- The letter at a signed index. -/
def letter {P : PrefixModel Ω} (O : Observable P) (i : ℤ) : Ω → ℝ :=
  O.V ∘ shift P i

/-- The word on `[n] = {0, …, n-1}`, including the empty word. -/
def word {P : PrefixModel Ω} (O : Observable P) (n : ℕ) (x : Ω) : Fin n → ℝ :=
  fun i => letter O (i.val : ℤ) x

def observableType := ∀ {Ω : Type u} [MeasurableSpace Ω], PrefixModel Ω → Type u
def observableValue : observableType := @Observable
def shiftType := ∀ {Ω : Type u} [MeasurableSpace Ω], PrefixModel Ω → ℤ → Ω → Ω
def letterType :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {P : PrefixModel Ω}, Observable P → ℤ → Ω → ℝ
def wordType :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {P : PrefixModel Ω}, Observable P → (n : ℕ) → Ω → Fin n → ℝ

def shiftPreservesStatement : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] (P : PrefixModel Ω) (i : ℤ),
    (∀ t, MeasurePreserving (shift P i) (P.M t) (P.M t)) ∧
    MeasurePreserving (shift P i) P.toPrefixData.reference P.toPrefixData.reference

def letterPropertiesStatement : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {P : PrefixModel Ω} (O : Observable P) (i : ℤ),
    NullMeasurable (letter O i) P.toPrefixData.reference ∧
    (Set.range (letter O i)).Finite ∧
    ∀ x, |letter O i x| ≤ 1

def wordPropertiesStatement : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {P : PrefixModel Ω} (O : Observable P) (n : ℕ),
    NullMeasurable (word O n) P.toPrefixData.reference ∧
    (Set.range (word O n)).Finite ∧
    ∀ x i, |word O n x i| ≤ 1

/-- A dilation pulls back reference-null sets to reference-null sets. -/
def dilationNonsingularStatement : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] (P : PrefixModel Ω) (a : ℕ+),
    QuasiMeasurePreserving (P.D a) P.toPrefixData.reference P.toPrefixData.reference

/-- All signed dilation identities hold simultaneously under the reference law
and under every prefix law. -/
def dilationIdentitiesStatement : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {P : PrefixModel Ω} (O : Observable P),
    (∀ᵐ x ∂P.toPrefixData.reference, ∀ a, O.V (P.D a x) = O.χ a * O.V x) ∧
    (∀ t, ∀ᵐ x ∂P.M t, ∀ a, O.V (P.D a x) = O.χ a * O.V x)

/-- A Borel representative has the same prescribed signs and agrees simultaneously
at the original coordinate, every signed shift and every finite word. -/
def borelObservableVersionStatement : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {P : PrefixModel Ω} (O : Observable P),
    ∃ B : Observable P, Measurable B.V ∧ B.χ = O.χ ∧
      (∀ᵐ x ∂P.toPrefixData.reference,
        O.V x = B.V x ∧ (∀ i, letter O i x = letter B i x) ∧
          (∀ n, word O n x = word B n x)) ∧
      (∀ t, ∀ᵐ x ∂P.M t,
        O.V x = B.V x ∧ (∀ i, letter O i x = letter B i x) ∧
          (∀ n, word O n x = word B n x))

/-- Readable arrays admit Borel versions that agree on one common conull set. -/
def simultaneousVersionsStatement : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] (P : PrefixData Ω)
    {ι : Type v} [Countable ι] {β : ι → Type w}
    [∀ j, MeasurableSpace (β j)] [∀ j, StandardBorelSpace (β j)]
    (m : ι → MeasurableSpace Ω) (f : ∀ j, Ω → β j),
    (∀ j, m j ≤ P.completedSpace) → (∀ j, P.Readable (m j) (f j)) →
    ∃ g : ∀ j, Ω → β j, (∀ j, Measurable (g j)) ∧
      (∀ᵐ x ∂P.reference, ∀ j, f j x = g j x) ∧
      (∀ t, ∀ᵐ x ∂P.M t, ∀ j, f j x = g j x)

end
end OrdinaryV89.CodingObservableSpec
