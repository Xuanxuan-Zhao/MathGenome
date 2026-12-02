import Mathlib.Data.Fintype.EquivFin
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Absorption
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.OperationIdentities
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Tame.LocalPolynomials

/-! Independent specifications for DB03. -/

namespace TopicsUA.CSP.CentersSpec

open UniversalAlgebra

universe s u v

variable {S : Signature.{s}} {A : Type u} {B : Type v} {n : Nat}

set_option linter.checkUnivs false in
def algebraPredicateType :=
  ∀ {S : Signature.{s}} {A : Type u}, Algebra S A → Prop

def polynomiallyComplete (M : Algebra S A) : Prop :=
  ∀ (k : Nat), 0 < k → ∀ f : (Fin k → A) → A,
    Tame.LocalPolynomialsSpec.isPolynomialValue M f

set_option linter.checkUnivs false in
def subsetPredicateType :=
  ∀ {S : Signature.{s}} {A : Type u}, Algebra S A → Set A → Prop

def binaryAbsorber (M : Algebra S A) (U : Set A) : Prop :=
  IsSubuniverse M U ∧ U.Nonempty ∧
    ∃ t : Term S (Fin 2), AbsorptionSpec.absorbsWith M U t

def binaryAbsorberIff : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} (M : Algebra S A) (U : Set A),
    binaryAbsorber M U ↔ IsSubuniverse M U ∧ U.Nonempty ∧
      ∃ t : Term S (Fin 2), ∀ a ∈ U, ∀ b : A,
        t.eval M ![a, b] ∈ U ∧ t.eval M ![b, a] ∈ U

def noProperBinaryAbsorber (M : Algebra S A) : Prop :=
  ∀ U : Set A, binaryAbsorber M U → U = Set.univ

set_option linter.checkUnivs false in
def fullRowsType := ∀ {A : Type u} {B : Type v}, Set (A × B) → Set A

def fullRows (R : Set (A × B)) : Set A :=
  {a | ∀ b : B, (a, b) ∈ R}

def fullRowsClosed : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {B : Type v} {M : Algebra S A}
    {N : Algebra S B} {R : Set (A × B)}, AbsorptionSpec.idempotentAlgebra N →
      AbsorptionSpec.compatible M N R → IsSubuniverse M (fullRows R)

set_option linter.checkUnivs false in
def centerType :=
  ∀ {S : Signature.{s}} {A : Type u} [Finite A], Algebra S A → S.Symbol → Set A → Prop

def center [Finite A] (M : Algebra S A) (w : S.Symbol) (C : Set A) : Prop :=
  (∀ (σ : S.Symbol) (a : A), M.op σ (fun _ => a) = a) ∧
    OperationIdentitiesSpec.specialWNU (M.op w) ∧
    ∃ B : Type u, Finite B ∧ Nonempty B ∧
      ∃ (N : Algebra S B) (R : Set (A × B)),
        OperationIdentitiesSpec.specialWNU (N.op w) ∧ noProperBinaryAbsorber N ∧
          AbsorptionSpec.compatible M N R ∧ AbsorptionSpec.subdirect R ∧ C = fullRows R

def centerOfWitness : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {B : Type v} [Finite A] [Finite B] [Nonempty B]
      {M : Algebra S A} {N : Algebra S B} {w : S.Symbol} {R : Set (A × B)},
    (∀ (σ : S.Symbol) (a : A), M.op σ (fun _ => a) = a) →
      OperationIdentitiesSpec.specialWNU (M.op w) →
      OperationIdentitiesSpec.specialWNU (N.op w) → noProperBinaryAbsorber N →
      AbsorptionSpec.compatible M N R → AbsorptionSpec.subdirect R → center M w (fullRows R)

set_option linter.checkUnivs false in
def oneOperationCenterType :=
  ∀ {A : Type u} {n : Nat} [Finite A], ((Fin n → A) → A) → Set A → Prop

def oneOperationCenter [Finite A] (w : (Fin n → A) → A) (C : Set A) : Prop :=
  center (OperationIdentitiesSpec.algebra w) () C

def oneOperationCenterIff : Prop :=
  ∀ {A : Type u} {n : Nat} [Finite A] (w : (Fin n → A) → A) (C : Set A),
    oneOperationCenter w C ↔ OperationIdentitiesSpec.specialWNU w ∧
      ∃ B : Type u, Finite B ∧ Nonempty B ∧
        ∃ (v : (Fin n → B) → B) (R : Set (A × B)),
          OperationIdentitiesSpec.specialWNU v ∧
            noProperBinaryAbsorber (OperationIdentitiesSpec.algebra v) ∧
            AbsorptionSpec.compatible (OperationIdentitiesSpec.algebra w)
              (OperationIdentitiesSpec.algebra v) R ∧
            AbsorptionSpec.subdirect R ∧ C = fullRows R

def oneOperationCenterClosed : Prop :=
  ∀ {A : Type u} {n : Nat} [Finite A] {w : (Fin n → A) → A} {C : Set A},
    oneOperationCenter w C → IsSubuniverse (OperationIdentitiesSpec.algebra w) C

set_option linter.checkUnivs false in
def noProperCenterType :=
  ∀ {S : Signature.{s}} {A : Type u} [Finite A], Algebra S A → S.Symbol → Prop

def noProperCenter [Finite A] (M : Algebra S A) (w : S.Symbol) : Prop :=
  ∀ C : Set A, center M w C → C.Nonempty → C = Set.univ

set_option linter.checkUnivs false in
def pcQuotientType :=
  ∀ {S : Signature.{s}} {A : Type u} [Finite A] {M : Algebra S A},
    S.Symbol → Congruence M → Prop

def pcQuotient [Finite A] {M : Algebra S A} (w : S.Symbol) (θ : Congruence M) : Prop :=
  let Q := θ.quotientAlgebra
  Nontrivial (Quotient θ.toSetoid) ∧ polynomiallyComplete Q ∧
    noProperBinaryAbsorber Q ∧ noProperCenter Q w

end TopicsUA.CSP.CentersSpec
