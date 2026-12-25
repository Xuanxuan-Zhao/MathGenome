import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Cones

namespace Specs.JointGeometry.GEO13

open scoped BigOperators

def generatedPreordering_isLeast : Prop :=
  ∀ {A : Type*} [CommRing A] {k : ℕ} (g : Fin k → A),
    IsLeast {P : Set A | IsPreordering P ∧ Set.range g ⊆ P} (generatedPreordering g)

def generatedQuadraticModule_isLeast : Prop :=
  ∀ {A : Type*} [CommRing A] {k : ℕ} (g : Fin k → A),
    IsLeast {M : Set A | IsQuadraticModule M ∧ Set.range g ⊆ M} (generatedQuadraticModule g)

def generatedPreordering_empty : Prop :=
  ∀ {A : Type*} [CommRing A] (g : Fin 0 → A),
    generatedPreordering g = sumOfSquares A

def generatedPreordering_eq_quadraticModule_products : Prop :=
  ∀ {A : Type*} [CommRing A] {k m : ℕ} (g : Fin k → A)
    (e : Fin m ≃ {s : Finset (Fin k) // s.Nonempty}),
    generatedPreordering g = generatedQuadraticModule (fun j => ∏ i ∈ (e j).val, g i)

def basicClosedSet_products : Prop :=
  ∀ {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] {n k m : ℕ}
    (g : Fin k → MvPolynomial (Fin n) R) (e : Fin m ≃ {s : Finset (Fin k) // s.Nonempty}),
    basicClosedSet (fun j => ∏ i ∈ (e j).val, g i) = basicClosedSet g

def eval_nonneg_of_mem_generatedPreordering : Prop :=
  ∀ {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] {n k : ℕ}
    (g : Fin k → MvPolynomial (Fin n) R) {x : Fin n → R} {f : MvPolynomial (Fin n) R},
    x ∈ basicClosedSet g → f ∈ generatedPreordering g → 0 ≤ MvPolynomial.eval x f

def eval_nonneg_of_mem_generatedQuadraticModule : Prop :=
  ∀ {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] {n k : ℕ}
    (g : Fin k → MvPolynomial (Fin n) R) {x : Fin n → R} {f : MvPolynomial (Fin n) R},
    x ∈ basicClosedSet g → f ∈ generatedQuadraticModule g → 0 ≤ MvPolynomial.eval x f

def adjoin_preordering_isLeast : Prop :=
  ∀ {A : Type*} [CommRing A] {P : Set A}, IsPreordering P → ∀ a : A,
    IsLeast {Q : Set A | IsPreordering Q ∧ insert a P ⊆ Q}
      {x : A | ∃ p ∈ P, ∃ q ∈ P, x = p + a * q}

end Specs.JointGeometry.GEO13
