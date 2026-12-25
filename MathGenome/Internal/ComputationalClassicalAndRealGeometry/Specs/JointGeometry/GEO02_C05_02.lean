import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C05_02_Split
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C05_01

namespace JointGeometry.Berlekamp

open Specs.GEO02.UnitDivision Specs.GEO02.Xgcd

universe u
variable {K : Type u} [Field K] [Fintype K]

/-- Run Berlekamp splitting, allowing at most the given number of calls on each branch. -/
def factorFuel (E : EffectiveField K) (o : StorageOrder 1)
    (S : ScalarEnumeration E.toScalarCoding) :
    ℕ → CodedPolynomial E → Option (List (CodedPolynomial E))
  | 0, _ => none
  | fuel + 1, f =>
    if Specs.GEO02.Arithmetic.natDegree (storage f) = 0 then some []
    else
      match splitStep E o S f with
      | none => some [f]
      | some (_, pieces) => (pieces.mapM (factorFuel E o S fuel)).map List.flatten

def factorSquarefree (E : EffectiveField K) (o : StorageOrder 1)
    (S : ScalarEnumeration E.toScalarCoding) (f : CodedPolynomial E) :
    Option (List (CodedPolynomial E)) :=
  factorFuel E o S (Specs.GEO02.Arithmetic.natDegree (storage f) + 1) f

/-- Factor every square-free part and attach its multiplicity to each returned factor. -/
def factorWithMultiplicity (E : EffectiveField K) (o : StorageOrder 1)
    (S : ScalarEnumeration E.toScalarCoding) (p : ℕ) (f : CodedPolynomial E) :
    Option (List (CodedPolynomial E × ℕ)) := do
  let parts := Specs.GEO02.SquareFree.decompose E o S p f
  let lists ← (List.range parts.bound).mapM fun j => do
    let factors ← factorSquarefree E o S (parts.factor j)
    pure (factors.map fun g => (g, j + 1))
  pure lists.flatten

end JointGeometry.Berlekamp

namespace Specs.JointGeometry.Berlekamp.Factorization

open Polynomial _root_.JointGeometry _root_.JointGeometry.Berlekamp
open Specs.GEO02.UnitDivision Specs.GEO02.Xgcd

universe u

def factorSquarefreeType :=
  ∀ {K : Type u} [Field K] [Fintype K] (E : EffectiveField K), StorageOrder 1 →
    ScalarEnumeration E.toScalarCoding → CodedPolynomial E →
    Option (List (CodedPolynomial E))

def factorWithMultiplicityType :=
  ∀ {K : Type u} [Field K] [Fintype K] (E : EffectiveField K), StorageOrder 1 →
    ScalarEnumeration E.toScalarCoding → ℕ → CodedPolynomial E →
    Option (List (CodedPolynomial E × ℕ))

def squarefreeExact : Prop :=
  ∀ {K : Type u} [Field K] [Fintype K] (E : EffectiveField K) (o : StorageOrder 1)
    (S : ScalarEnumeration E.toScalarCoding) (f : CodedPolynomial E),
    Valid (F := E) o f → (denote (F := E) f).Monic → Squarefree (denote (F := E) f) →
    ∃ out, factorSquarefree E o S f = some out ∧
      (∀ g ∈ out, Valid (F := E) o g ∧ (denote (F := E) g).Monic ∧
        Irreducible (denote (F := E) g) ∧ Module.finrank K (fixedSpace (denote (F := E) g)) = 1) ∧
      let ps := out.map (denote (F := E))
      ps.prod = denote (F := E) f ∧ ps.Nodup ∧
        ∀ g : K[X], g ∈ ps ↔ g ∈ factors (denote (F := E) f)

def multiplicityExact : Prop :=
  ∀ {K : Type u} [Field K] [Fintype K] (E : EffectiveField K) (o : StorageOrder 1)
    (S : ScalarEnumeration E.toScalarCoding) (p : ℕ) [CharP K p] (f : CodedPolynomial E),
    Valid (F := E) o f → (denote (F := E) f).Monic →
    ∃ out, factorWithMultiplicity E o S p f = some out ∧
      (∀ x ∈ out, Valid (F := E) o x.1 ∧ (denote (F := E) x.1).Monic ∧
        Irreducible (denote (F := E) x.1) ∧ 0 < x.2) ∧
      let ps := out.map (fun (g, m) => (denote (F := E) g, m))
      (ps.map (fun (g, m) => g ^ m)).prod = denote (F := E) f ∧
        (ps.map Prod.fst).Nodup ∧
        ∀ (g : K[X]) (m : ℕ), (g, m) ∈ ps ↔
          g ∈ factors (denote (F := E) f) ∧ m = multiplicity g (denote (F := E) f)

def unitExact : Prop :=
  ∀ {K : Type u} [Field K] [Fintype K] (E : EffectiveField K) (o : StorageOrder 1)
    (S : ScalarEnumeration E.toScalarCoding) (f : CodedPolynomial E),
    Valid (F := E) o f → denote (F := E) f = 1 → factorSquarefree E o S f = some []

end Specs.JointGeometry.Berlekamp.Factorization
