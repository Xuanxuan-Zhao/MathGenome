import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.HomomorphismImages
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Restrictions.Projections
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Restrictions.CenterIntersection

/-! Independent specifications for SA02. -/

namespace TopicsUA.CSP.Restrictions.ChangeOfDomainSpec

open UniversalAlgebra

universe s u v

abbrev binaryPreimage : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {B : Type v}
    {M : Algebra S A} {N : Algebra S B} (f : Hom M N)
    {U : Set B} {t : Term S (Fin 2)},
      IsSubuniverse N U → AbsorptionSpec.absorbsWith N U t →
      (f ⁻¹' U).Nonempty →
      IsSubuniverse M (f ⁻¹' U) ∧ (f ⁻¹' U).Nonempty ∧
        AbsorptionSpec.absorbsWith M (f ⁻¹' U) t

abbrev binarySurjectivePreimage : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {B : Type v}
    {M : Algebra S A} {N : Algebra S B} (f : Hom M N)
    {U : Set B} {t : Term S (Fin 2)},
      Function.Surjective f → IsSubuniverse N U → U.Nonempty →
      AbsorptionSpec.absorbsWith N U t →
      IsSubuniverse M (f ⁻¹' U) ∧ (f ⁻¹' U).Nonempty ∧
        AbsorptionSpec.absorbsWith M (f ⁻¹' U) t

abbrev binaryRestriction : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A} {D U : Set A}
    (hD : IsSubuniverse M D) {t : Term S (Fin 2)},
      IsSubuniverse M U → AbsorptionSpec.absorbsWith M U t →
      (D ∩ U).Nonempty →
      IsSubuniverse hD.algebra (Subtype.val ⁻¹' U) ∧
        (Subtype.val ⁻¹' U : Set D).Nonempty ∧
        AbsorptionSpec.absorbsWith hD.algebra (Subtype.val ⁻¹' U) t

abbrev centerUniv : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} [Finite A] [Nonempty A]
    {M : Algebra S A} {w : S.Symbol},
      (∀ σ a, M.op σ (fun _ => a) = a) →
      OperationIdentitiesSpec.specialWNU (M.op w) →
      CentersSpec.center M w Set.univ

abbrev centerPreimage : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {B : Type v} [Finite A] [Finite B]
    {M : Algebra S A} {N : Algebra S B} {w : S.Symbol}
    (f : Hom M N) {C : Set B},
      (∀ σ a, M.op σ (fun _ => a) = a) →
      OperationIdentitiesSpec.specialWNU (M.op w) →
      CentersSpec.center N w C →
      ((f ⁻¹' C).Nonempty ∨ Function.Surjective f) →
      CentersSpec.center M w (f ⁻¹' C)

abbrev centerRestriction : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} [Finite A] {M : Algebra S A}
    {w : S.Symbol} {D C : Set A} (hD : IsSubuniverse M D),
      CentersSpec.center M w C → (D ∩ C).Nonempty →
      CentersSpec.center hD.algebra w (Subtype.val ⁻¹' C)

abbrev binaryImage : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {B : Type v}
    {M : Algebra S A} {N : Algebra S B} (f : Hom M N)
    {U : Set A} {t : Term S (Fin 2)},
      Function.Surjective f → IsSubuniverse M U → U.Nonempty →
      AbsorptionSpec.absorbsWith M U t →
      IsSubuniverse N (f '' U) ∧ (f '' U).Nonempty ∧
        AbsorptionSpec.absorbsWith N (f '' U) t

abbrev centerImage : Prop :=
  ∀ {A : Type u} {B : Type v} [Finite A] [Finite B] {n : Nat}
    {w : (Fin n → A) → A} {v : (Fin n → B) → B}
    (f : Hom (OperationIdentitiesSpec.algebra w) (OperationIdentitiesSpec.algebra v))
    {C : Set A},
      Function.Surjective f → OperationIdentitiesSpec.specialWNU v →
      CentersSpec.oneOperationCenter w C → C.Nonempty →
      CentersSpec.oneOperationCenter v (f '' C)

/-- Solutions of a finite conjunction of atoms, with the variables outside the
output scope existentially quantified. Repeated indices in the scope of an
atom identify its arguments. Equality atoms can use the diagonal table. -/
def ppSolutions {V J F : Type u} {A : V → Type u} {arity : J → Nat}
    (scope : ∀ j, Fin (arity j) → V) (output : F → V)
    (tables : ∀ j, Set (∀ k, A (scope j k))) : Set (∀ i, A (output i)) :=
  {y | ∃ x : ∀ i, A i, (∀ j, (fun k => x (scope j k)) ∈ tables j) ∧
    (fun i => x (output i)) = y}

/-- Replace the selected tables by subsets of their original relation algebras. -/
def restrictedTables {V J : Type u} {A : V → Type u} {arity : J → Nat}
    {scope : ∀ j, Fin (arity j) → V}
    (tables : ∀ j, Set (∀ k, A (scope j k))) (K : Set J)
    (U : ∀ j, Set (tables j)) (j : J) : Set (∀ k, A (scope j k)) :=
  {r | ∃ hr : r ∈ tables j, j ∈ K → (⟨r, hr⟩ : tables j) ∈ U j}

/-- The new solutions are tuples in the original solution relation. -/
abbrev ppRestrictedSolutionsSubset : Prop :=
  ∀ {V J F : Type u} {A : V → Type u} {arity : J → Nat}
    (scope : ∀ j, Fin (arity j) → V) (output : F → V)
    (tables : ∀ j, Set (∀ k, A (scope j k))) (K : Set J) (U : ∀ j, Set (tables j)),
      ppSolutions scope output (restrictedTables tables K U) ⊆ ppSolutions scope output tables

/-- The original solution set is closed under coordinatewise operations. -/
abbrev ppSolutionsClosed : Prop :=
  ∀ {S : Signature.{s}} {V J F : Type u} {A : V → Type u} {arity : J → Nat}
    (M : ∀ i, Algebra S (A i)) (scope : ∀ j, Fin (arity j) → V) (output : F → V)
    (tables : ∀ j, Set (∀ k, A (scope j k))),
      (∀ j, IsSubuniverse (Algebra.pi fun k => M (scope j k)) (tables j)) →
      IsSubuniverse (Algebra.pi fun i => M (output i)) (ppSolutions scope output tables)

abbrev ppBinaryReplacement : Prop :=
  ∀ {V J F : Type u} [Finite V] [Finite J] [Finite F]
    {A : V → Type u} [∀ i, Finite (A i)] {n : Nat} {arity : J → Nat}
    (w : ∀ i, (Fin n → A i) → A i) (scope : ∀ j, Fin (arity j) → V) (output : F → V)
    (tables : ∀ j, Set (∀ k, A (scope j k))) (K : Set J) (U : ∀ j, Set (tables j))
    (t : Term (OperationIdentitiesSpec.signature n) (Fin 2))
    (hR : ∀ j, IsSubuniverse
      (Algebra.pi fun k => OperationIdentitiesSpec.algebra (w (scope j k))) (tables j))
    (hP : IsSubuniverse (Algebra.pi fun i => OperationIdentitiesSpec.algebra (w (output i)))
      (ppSolutions scope output tables)),
      2 ≤ n → (∀ i, OperationIdentitiesSpec.specialWNU (w i)) →
      (∀ j ∈ K, IsSubuniverse (hR j).algebra (U j)) →
      (∀ j ∈ K, AbsorptionSpec.absorbsWith (hR j).algebra (U j) t) →
      let P := ppSolutions scope output tables
      let Q : Set P := Subtype.val ⁻¹' ppSolutions scope output (restrictedTables tables K U)
      Q.Nonempty → IsSubuniverse hP.algebra Q ∧ Q.Nonempty ∧ AbsorptionSpec.absorbsWith hP.algebra Q t

abbrev ppCenterReplacement : Prop :=
  ∀ {V J F : Type u} [Finite V] [Finite J] [Finite F]
    {A : V → Type u} [∀ i, Finite (A i)] {n : Nat} {arity : J → Nat}
    (w : ∀ i, (Fin n → A i) → A i) (scope : ∀ j, Fin (arity j) → V) (output : F → V)
    (tables : ∀ j, Set (∀ k, A (scope j k))) (K : Set J) (U : ∀ j, Set (tables j))
    (hR : ∀ j, IsSubuniverse
      (Algebra.pi fun k => OperationIdentitiesSpec.algebra (w (scope j k))) (tables j))
    (hP : IsSubuniverse (Algebra.pi fun i => OperationIdentitiesSpec.algebra (w (output i)))
      (ppSolutions scope output tables)),
      2 ≤ n → (∀ i, OperationIdentitiesSpec.specialWNU (w i)) →
      (∀ j ∈ K, CentersSpec.center (hR j).algebra () (U j)) →
      let P := ppSolutions scope output tables
      let Q : Set P := Subtype.val ⁻¹' ppSolutions scope output (restrictedTables tables K U)
      Q.Nonempty → CentersSpec.center hP.algebra () Q

abbrev productFree : Prop :=
  ∀ {S : Signature.{s}} {I : Type v} [Finite I] {A : I → Type u}
    [∀ i, Finite (A i)] [∀ i, Nonempty (A i)] (M : ∀ i, Algebra S (A i))
    (w : S.Symbol),
      (∀ i σ a, (M i).op σ (fun _ => a) = a) →
      (∀ i, OperationIdentitiesSpec.specialWNU ((M i).op w)) →
      (∀ i, CentersSpec.noProperBinaryAbsorber (M i) ∧ CentersSpec.noProperCenter (M i) w) →
      CentersSpec.noProperBinaryAbsorber (Algebra.pi M) ∧
        CentersSpec.noProperCenter (Algebra.pi M) w

abbrev centerMeetsBinaryAbsorber : Prop :=
  CenterIntersectionSpec.binaryAbsorberInterNonemptyOfIsCenter.{s, u}

end TopicsUA.CSP.Restrictions.ChangeOfDomainSpec
