import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.IntegralCurves
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.CartierWeilComparison
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ProperCohomologyFiniteness

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open SchemeFoundations.Specs.IntegralCurves
open SchemeFoundations.DivisorSpecs SchemeFoundations.LineBundleSpecs

universe u

namespace Specs.SchemeFoundations.CurveDivisorDegree

noncomputable section

variable {k : Type u} [Field k]

instance (X : NormalProperCurve k) : CompactSpace X.scheme :=
  QuasiCompact.compactSpace_of_compactSpace X.structureMap

instance (X : NormalProperCurve k) : IsLocallyNoetherian X.scheme := by
  let : LocallyOfFiniteType X.structureMap := X.isCurve.2.1
  exact LocallyOfFiniteType.isLocallyNoetherian X.structureMap

def degreeType :=
  ∀ {k : Type u} [Field k] (X : NormalProperCurve k), WeilDiv X.scheme →+ ℤ

/-- The degree is the zero-cycle degree after forgetting the codimension condition. -/
def degreeValue (X : NormalProperCurve k) : WeilDiv X.scheme →+ ℤ :=
  (AlgebraicCycle.degree X.structureMap).comp (AlgebraicCycle.weilDivisors X.scheme ℤ).subtype

abbrev H (X : NormalProperCurve k) (M : X.scheme.Modules) (q : ℕ) : ModuleCat.{u} k :=
  (DerivedSchemeSections.baseCohomologyValue X.structureMap ⊤ q).obj M

def eulerCharacteristicType :=
  ∀ {k : Type u} [Field k] (X : NormalProperCurve k), X.scheme.Modules → ℤ

/-- On coherent modules the support of the alternating sum is finite. -/
def eulerCharacteristicValue (X : NormalProperCurve k) (M : X.scheme.Modules) : ℤ :=
  ∑ᶠ q : ℕ, (-1 : ℤ) ^ q * (Module.finrank k (H X M q) : ℤ)

abbrev residueAlgebra (X : NormalProperCurve k) (x : X.scheme) :
    Algebra k (X.scheme.residueField x) :=
  Algebra.compHom _
    ((X.scheme.Γevaluation x).hom.comp
      ((Scheme.ΓSpecIso (.of k)).inv ≫ X.structureMap.appTop).hom)

def residueFieldFiniteType : Prop :=
  ∀ {k : Type u} [Field k] (X : NormalProperCurve k) (x : X.scheme),
    IsClosed ({x} : Set X.scheme) →
    letI := residueAlgebra X x
    Module.Finite k (X.scheme.residueField x)

def weightedSumType : Prop :=
  ∀ {k : Type u} [Field k] (X : NormalProperCurve k) (D : WeilDiv X.scheme),
    Function.HasFiniteSupport (weilCoefficient D) ∧
    degreeValue X D = ∑ᶠ x : X.scheme,
      letI := residueAlgebra X x
      weilCoefficient D x * (Module.finrank k (X.scheme.residueField x) : ℤ)

def finiteCohomologyType : Prop :=
  ∀ {k : Type u} [Field k] (X : NormalProperCurve k) (M : X.scheme.Modules),
    CoherentModules.IsCoherent M →
    (∀ q, Module.Finite k (H X M q)) ∧ ∃ n : ℕ, ∀ q ≥ n, IsZero (H X M q)

/-- Read the coefficients of a Cartier divisor by taking the orders of its local equations. -/
def IsWeilImage (X : NormalProperCurve k) (C : CartierDiv X.scheme) (D : WeilDiv X.scheme) : Prop :=
  ∀ (U : X.scheme.Opens) (f : X.scheme.functionFieldˣ), HasEquation C U f →
    ∀ x : U, weilCoefficient D x.1 = Scheme.ord f.val x.1

def eulerFormulaType : Prop :=
  ∀ {k : Type u} [Field k] (X : NormalProperCurve k),
    (∀ D : WeilDiv X.scheme, ∃ C : CartierDiv X.scheme, IsWeilImage X C D) ∧
    ∀ (C : CartierDiv X.scheme) (D : WeilDiv X.scheme), IsWeilImage X C D →
      degreeValue X D =
        eulerCharacteristicValue X (associatedModule C) - eulerCharacteristicValue X (unit X.scheme)

def principalDegreeZeroType : Prop :=
  ∀ {k : Type u} [Field k] (X : NormalProperCurve k) (D : WeilDiv X.scheme),
    D ∈ PrincipalWeil X.scheme → degreeValue X D = 0

def picardDegreeType : Prop :=
  ∀ {k : Type u} [Field k] (X : NormalProperCurve k),
    ∃ G : CommGroup (Pic X.scheme),
      letI : CommGroup (Pic X.scheme) := G
      (∀ (h : IsLineBundle (unit X.scheme)), (1 : Pic X.scheme) = picClass ⟨unit X.scheme, h⟩) ∧
      (∀ (L M : LineBundle X.scheme) (h : IsLineBundle (tensor L.val M.val)),
        picClass L * picClass M = picClass ⟨tensor L.val M.val, h⟩) ∧
      ∃ d : Additive (Pic X.scheme) →+ ℤ,
        (∀ L : LineBundle X.scheme, d (Additive.ofMul (picClass L)) =
          eulerCharacteristicValue X L.val - eulerCharacteristicValue X (unit X.scheme)) ∧
        ∀ (C : CartierDiv X.scheme) (D : WeilDiv X.scheme) (h : IsLineBundle (associatedModule C)),
          IsWeilImage X C D → d (Additive.ofMul (picClass ⟨associatedModule C, h⟩)) = degreeValue X D

end

end Specs.SchemeFoundations.CurveDivisorDegree
