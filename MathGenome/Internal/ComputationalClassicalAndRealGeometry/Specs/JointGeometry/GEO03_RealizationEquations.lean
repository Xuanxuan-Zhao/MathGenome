import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_Realization
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Data.List.OfFn

/-! Finite polynomial translation of the unoriented constraints in GEO03-D03-03. -/

namespace JointGeometry.RealizationEquationsSpec

open RealizationSpec
open MvPolynomial
open scoped BigOperators

/-- Equations together with clauses that require at least one polynomial to be nonzero. -/
structure Constraints (I A : Type*) [CommSemiring A] where
  equations : List (MvPolynomial I A)
  nonzero : List (List (MvPolynomial I A))

def Satisfies {I A F : Type*} [CommSemiring A] [Field F]
    (b : A →+* F) (x : I → F) (T : Constraints I A) : Prop :=
  (∀ p ∈ T.equations, p.eval₂ b x = 0) ∧
  (∀ ps ∈ T.nonzero, ∃ p ∈ ps, p.eval₂ b x ≠ 0)

/-- One new scalar for each polynomial occurrence in each nonzero clause. -/
abbrev Aux {I A : Type*} [CommSemiring A] (T : Constraints I A) :=
  Σ i : Fin T.nonzero.length, Fin (T.nonzero.get i).length

/-- Keep the original equations and replace each nonzero clause by a sum equal to one. -/
noncomputable def conjunctive {I A : Type*} [CommRing A] (T : Constraints I A) :
    List (MvPolynomial (I ⊕ Aux T) A) :=
  T.equations.map (rename Sum.inl) ++ List.ofFn fun i : Fin T.nonzero.length =>
    (∑ j : Fin (T.nonzero.get i).length,
      X (Sum.inr ⟨i, j⟩) * rename Sum.inl ((T.nonzero.get i).get j)) - 1

abbrev Variables (P L : Type*) := (P ⊕ L) × Fin 3

/-- Read geometric points and lines from their nonzero representatives. -/
noncomputable def assignmentOfCoordinates {F P L : Type*} [Field F]
    (p : P → NonzeroCoordinates F) (l : L → NonzeroCoordinates F) : Assignment F P L :=
  ⟨fun i => pointOfCoordinates (p i), fun j => lineOfCoordinates (l j)⟩

/-- Assign the homogeneous coordinates to the polynomial variables. -/
def valuation {F P L : Type*} (p : P → Coordinates F) (l : L → Coordinates F) :
    Variables P L → F :=
  fun z => Sum.elim p l z.1 z.2

private noncomputable def coordinate {A P L : Type*} [CommSemiring A] (a : P ⊕ L) :
    Fin 3 → MvPolynomial (Variables P L) A :=
  fun k => X (a, k)

private noncomputable def pairing {A P L : Type*} [CommSemiring A] (q : P × L) :
    MvPolynomial (Variables P L) A :=
  ∑ k, coordinate (Sum.inr q.2) k * coordinate (Sum.inl q.1) k

/-- All two-column minors of two rows. -/
noncomputable def minors {I A : Type*} [CommRing A] (u v : Fin 3 → MvPolynomial I A) :
    List (MvPolynomial I A) :=
  (List.finRange 3).flatMap fun i =>
    (List.finRange 3).map fun j => u i * v j - u j * v i

private noncomputable def fixedMinors {F P L : Type*} [Field F] {S : Subfield F}
    (a : P ⊕ L) (v : NonzeroCoordinates S) : List (MvPolynomial (Variables P L) S) :=
  minors (coordinate a) fun i => C (v.val i)

/-- Use precisely the listed incidence, distinctness, and fixed-class requirements,
in addition to the nonzero conditions for each representative. -/
noncomputable def constraints {F P L : Type*} [Field F] {S : Subfield F}
    [Finite P] [Finite L] (G : Configuration S P L) :
    Constraints (Variables P L) S := by
  classical
  letI := Fintype.ofFinite P
  letI := Fintype.ofFinite L
  exact ⟨G.incidences.map pairing ++
      G.fixedPoints.flatMap (fun q => fixedMinors (Sum.inl q.1) q.2) ++
      G.fixedLines.flatMap (fun q => fixedMinors (Sum.inr q.1) q.2),
    (Finset.univ.toList.map (fun a : P ⊕ L => List.ofFn (coordinate a))) ++
      G.nonincidences.map (fun q => [pairing q]) ++
      G.distinctPoints.map (fun q => minors (coordinate (Sum.inl q.1)) (coordinate (Sum.inl q.2))) ++
      G.distinctLines.map (fun q => minors (coordinate (Sum.inr q.1)) (coordinate (Sum.inr q.2)))⟩

def constraintsType := ∀ {F P L : Type*} [Field F] {S : Subfield F}
    [Finite P] [Finite L], Configuration S P L → Constraints (Variables P L) S

def conjunctiveType := ∀ {I A : Type*} [CommRing A] (T : Constraints I A),
    List (MvPolynomial (I ⊕ Aux T) A)

def assignmentOfCoordinatesType := ∀ {F P L : Type*} [Field F],
    (P → NonzeroCoordinates F) → (L → NonzeroCoordinates F) → Assignment F P L

/-- The conjunctive encoding works for every base valuation, including empty clauses. -/
def conjunctiveCorrect := ∀ {I A F : Type*} [CommRing A] [Field F]
    (b : A →+* F) (x : I → F) (T : Constraints I A),
    Satisfies b x T ↔ ∃ z : Aux T → F,
      ∀ p ∈ conjunctive T, p.eval₂ b (Sum.elim x z) = 0

/-- The coordinate lists solve the constraints exactly when they give a realization. -/
def constraintsCorrect := ∀ {F P L : Type*} [Field F] {S : Subfield F}
    [Finite P] [Finite L] (G : Configuration S P L)
    (p : P → Coordinates F) (l : L → Coordinates F),
    Satisfies S.subtype (valuation p l) (constraints G) ↔
      ∃ (hp : ∀ i, p i ≠ 0) (hl : ∀ j, l j ≠ 0),
        IsRealization G (assignmentOfCoordinates (fun i => ⟨p i, hp i⟩) (fun j => ⟨l j, hl j⟩))

/-- Every geometric assignment has homogeneous representatives. -/
def assignmentRepresentable := ∀ {F P L : Type*} [Field F] (a : Assignment F P L),
    ∃ (p : P → NonzeroCoordinates F) (l : L → NonzeroCoordinates F),
      assignmentOfCoordinates p l = a

end JointGeometry.RealizationEquationsSpec
