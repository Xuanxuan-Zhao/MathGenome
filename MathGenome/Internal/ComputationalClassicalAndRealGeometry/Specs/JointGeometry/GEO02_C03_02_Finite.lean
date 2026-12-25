import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_VariableBlocks
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Finiteness.Defs

namespace JointGeometry.Specs.ProjectedFinite

open VariableBlocks

noncomputable section

universe u
variable {K : Type u} [Field K] {n : ℕ}

abbrev Base (I : Ideal (MvPolynomial (Fin (n + 1)) K)) :=
  MvPolynomial (Fin n) K ⧸ contractionValue I

abbrev Joint (I : Ideal (MvPolynomial (Fin (n + 1)) K)) :=
  MvPolynomial (Fin (n + 1)) K ⧸ I

/-- The map on coordinate rings induced by including the retained variables. -/
def quotientInclusion (I : Ideal (MvPolynomial (Fin (n + 1)) K)) :
    Base I →+* Joint I :=
  Ideal.quotientMap I (inclusionValue K n 1).toRingHom le_rfl

abbrev baseClass (I : Ideal (MvPolynomial (Fin (n + 1)) K))
    (c : MvPolynomial (Fin n) K) : Base I :=
  Ideal.Quotient.mk (contractionValue I) c

/-- The contraction quotient with the class of c inverted. -/
abbrev LocalBase (I : Ideal (MvPolynomial (Fin (n + 1)) K))
    (c : MvPolynomial (Fin n) K) :=
  Localization.Away (baseClass I c)

/-- The joint quotient with the image of c inverted. -/
abbrev LocalJoint (I : Ideal (MvPolynomial (Fin (n + 1)) K))
    (c : MvPolynomial (Fin n) K) :=
  Localization.Away (quotientInclusion I (baseClass I c))

def localizedInclusion (I : Ideal (MvPolynomial (Fin (n + 1)) K))
    (c : MvPolynomial (Fin n) K) : LocalBase I c →+* LocalJoint I c :=
  Localization.awayMap (quotientInclusion I) (baseClass I c)

def localizedVariable (I : Ideal (MvPolynomial (Fin (n + 1)) K))
    (c : MvPolynomial (Fin n) K) : LocalJoint I c :=
  algebraMap (Joint I) (LocalJoint I c) (Ideal.Quotient.mk I (MvPolynomial.X (Fin.last n)))

def leadingCoefficient (f : MvPolynomial (Fin (n + 1)) K) : MvPolynomial (Fin n) K :=
  (lastVariableValue K n f).leadingCoeff

/-- The last-variable polynomial with coefficients in the localized contraction quotient,
divided by the image of its original leading coefficient. -/
def scaledRelation (I : Ideal (MvPolynomial (Fin (n + 1)) K))
    (f : MvPolynomial (Fin (n + 1)) K) : Polynomial (LocalBase I (leadingCoefficient f)) :=
  let c := leadingCoefficient f
  let j := (algebraMap (Base I) (LocalBase I c)).comp (Ideal.Quotient.mk (contractionValue I))
  Polynomial.C (IsLocalization.Away.invSelf (S := LocalBase I c) (baseClass I c)) *
    (lastVariableValue K n f).map j

def localizedInclusionInjectiveType : Prop :=
  ∀ {K : Type u} [Field K] {n : ℕ} (I : Ideal (MvPolynomial (Fin (n + 1)) K))
    (c : MvPolynomial (Fin n) K), Function.Injective (localizedInclusion I c)

def scaledRelationType : Prop :=
  ∀ {K : Type u} [Field K] {n : ℕ} (I : Ideal (MvPolynomial (Fin (n + 1)) K))
    (f : MvPolynomial (Fin (n + 1)) K), f ∈ I →
    0 < (lastVariableValue K n f).natDegree →
    let c := leadingCoefficient f
    letI := (localizedInclusion I c).toAlgebra
    (scaledRelation I f).Monic ∧
      (Nontrivial (LocalBase I c) →
        (scaledRelation I f).natDegree = (lastVariableValue K n f).natDegree) ∧
      Polynomial.aeval (localizedVariable I c) (scaledRelation I f) = 0

def powersSpanType : Prop :=
  ∀ {K : Type u} [Field K] {n : ℕ} (I : Ideal (MvPolynomial (Fin (n + 1)) K))
    (f : MvPolynomial (Fin (n + 1)) K), f ∈ I →
    0 < (lastVariableValue K n f).natDegree →
    let c := leadingCoefficient f
    letI := (localizedInclusion I c).toAlgebra
    Submodule.span (LocalBase I c)
      (Set.range fun k : Fin (lastVariableValue K n f).natDegree =>
        localizedVariable I c ^ (k : ℕ)) = ⊤

def localizedInclusionFiniteType : Prop :=
  ∀ {K : Type u} [Field K] {n : ℕ} (I : Ideal (MvPolynomial (Fin (n + 1)) K))
    (f : MvPolynomial (Fin (n + 1)) K), f ∈ I →
    0 < (lastVariableValue K n f).natDegree →
    (localizedInclusion I (leadingCoefficient f)).Finite

end

end JointGeometry.Specs.ProjectedFinite
