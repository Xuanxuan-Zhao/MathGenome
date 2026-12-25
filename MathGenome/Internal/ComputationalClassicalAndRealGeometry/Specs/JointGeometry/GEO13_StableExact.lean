import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_StableExcision
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_StableWedges
import Mathlib.CategoryTheory.Preadditive.Basic

noncomputable section

open CategoryTheory CategoryTheory.Limits
open JointGeometry.Spectra.Specs JointGeometry.CWReplacement.Specs
open JointGeometry.StableWedges.Specs JointGeometry.StableExcision.Specs
open JointGeometry.StableModels.Specs (suspendedSpectrum)

universe u

namespace JointGeometry.StableExact.Specs

/-- The point-set suspension retains the suspension coordinate in its structure maps. -/
def convenientSuspension (E : ConvenientSpectrum.{u}) : ConvenientSpectrum.{u} :=
  ⟨suspendedSpectrum E.obj, fun n => suspension_isCGWH _ (E.property n)⟩

def convenientSuspendedMap {E F : ConvenientSpectrum.{u}} (f : E ⟶ F) :
    convenientSuspension E ⟶ convenientSuspension F :=
  ⟨suspendedMap f.hom⟩

open private mappingCone_isCG from MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra

/-- The reflected cone boundary is induced by collapsing the entire target to the
basepoint and keeping the cone coordinate. -/
def convenientBoundary {E F : ConvenientSpectrum.{u}} (f : E ⟶ F) :
    convenientMappingCofiber f ⟶ convenientSuspension E :=
  spectrumReflectionDesc
    (fun n => mappingCone_isCG (f.hom.level n) (E.property n).1 (F.property n).1)
    (cofiberBoundary f.hom)

abbrev Cohomology (E H : ConvenientSpectrum.{u}) (q : ℤ) :=
  stableLocalization.obj E ⟶ stableLocalization.obj (convenientShift q H)

def restriction {E F : ConvenientSpectrum.{u}} (f : E ⟶ F) (H : ConvenientSpectrum.{u}) (q : ℤ) :
    Cohomology F H q → Cohomology E H q :=
  fun a => stableLocalization.map f ≫ a

/-- The sequential sphere spectrum with its two-point zeroth space. -/
def sphereSpectrum : Spectrum.{u} :=
  suspensionSpectrum (based (ULift.{u} Bool) (ULift.up false))

/-- The positively oriented identity representative, in the cubical convention
of the stabilization maps. -/
def sphereIdentityLoop : (n : ℕ) → CubicalLoop n (sphereSpectrum.{u}.stage n)
  | 0 => ⟨ContinuousMap.const _ (ULift.up true), by
      rintro x ⟨i, _⟩
      exact Fin.elim0 i⟩
  | n + 1 => suspendLoop (sphereIdentityLoop n)

def sphereUnit : stablePi sphereSpectrum.{u} 0 :=
  colimit.ι (stablePiDiagram sphereSpectrum.{u} 0) 0 (Quotient.mk' (sphereIdentityLoop 2))

/-- The comparison sends each summand to its own coordinate and to zero in the other
coordinates. Its formulation uses only canonical strict projections and inclusions. -/
def wedgeToProduct {J : Type u} (E : J → ConvenientSpectrum.{u})
    (h : convenientWedge E ⟶ productSpectrum E) : Prop := by
  classical
  exact ∀ i k, ∀ n x, (productProjection E k).hom.level n
    (h.hom.level n ((convenientWedgeSummand E i).hom.level n x)) =
      if e : i = k then e ▸ x else ((E k).obj.stage n).point

namespace Expected

def wedgePi : Prop := StableWedges.Specs.Expected.wedgePi.{u}
def wedgeCoproduct : Prop := StableWedges.Specs.Expected.wedgeCoproduct.{u}
def wedgeCohomology : Prop := StableWedges.Specs.Expected.wedgeCohomology.{u}
def productIsOmega : Prop := StableWedges.Specs.Expected.productIsOmega.{u}
def omegaProduct : Prop := StableWedges.Specs.Expected.omegaProduct.{u}
def omegaProductPi : Prop := StableWedges.Specs.Expected.omegaProductPi.{u}

/-- The actual comparison of a wedge of CW Ω models with their product is a
stable equivalence if only finitely many summands have nonzero homotopy in
each degree. The construction and homotopy conclusion include empty families. -/
def finiteSupportComparison : Prop :=
  ∀ {J : Type u} (E : J → ConvenientSpectrum.{u}),
    (∀ i, HasCWStructure (E i).obj) → (∀ i, IsOmegaSpectrum (E i).obj) →
    (∀ j : ℤ, {i | ¬ Subsingleton (stablePi (E i).obj j)}.Finite) →
    ∃ h : convenientWedge E ⟶ productSpectrum E,
      wedgeToProduct E h ∧ convenientStableEquivalence h

def sphereNegative : Prop :=
  ∀ j : ℤ, j < 0 → Subsingleton (stablePi sphereSpectrum.{u} j)

def sphereDegreeZero : Prop :=
  ∃ degree : stablePi sphereSpectrum.{u} 0 ≃+ ℤ, degree sphereUnit = 1

/-- Stable homotopy of the reflected cone, with the connecting map landing in
the preceding degree by the representative-level suspension comparison. -/
def homotopyCofiberExact : Prop :=
  ∃ comparison : StableExcision.Specs.Expected.stableSuspensionComparison.{u},
    let s := Classical.choose comparison
    ∀ {E F : ConvenientSpectrum.{u}} (f : E ⟶ F),
      HasCWStructure E.obj → HasCWStructure F.obj →
      BoundedBelow E.obj → BoundedBelow F.obj → ∀ j : ℤ,
        let δ := stablePiMap (convenientBoundary f).hom (j + 1) ≫ (s E.obj j).inv
        Function.Exact (stablePiMap f.hom (j + 1))
          (stablePiMap (convenientCofiberInclusion f).hom (j + 1)) ∧
        Function.Exact (stablePiMap (convenientCofiberInclusion f).hom (j + 1)) δ ∧
        Function.Exact δ (stablePiMap f.hom j)

/-- The three adjacent pairs in every degree of the contravariant cone sequence.
The connecting homomorphism is restriction along the actual cone boundary after
the natural suspension identification. -/
def representedCofiberExact : Prop :=
  ∃ p : Preadditive (stableCategory.{u}), letI := p
    ∃ s : ∀ (E H : ConvenientSpectrum.{u}) (q : ℤ),
        Cohomology E H q ≃+ Cohomology (convenientSuspension E) H (q + 1),
      (∀ {E F : ConvenientSpectrum.{u}} (f : E ⟶ F) H q a,
        s E H q (restriction f H q a) =
          restriction (convenientSuspendedMap f) H (q + 1) (s F H q a)) ∧
      ∀ {E F : ConvenientSpectrum.{u}} (f : E ⟶ F),
        HasCWStructure E.obj → HasCWStructure F.obj →
        BoundedBelow E.obj → BoundedBelow F.obj → ∀ H q,
          let δ := fun a => restriction (convenientBoundary f) H (q + 1) (s E H q a)
          Function.Exact (restriction (convenientCofiberInclusion f) H q) (restriction f H q) ∧
          Function.Exact (restriction f H q) δ ∧
          Function.Exact δ (restriction (convenientCofiberInclusion f) H (q + 1))

end Expected
end JointGeometry.StableExact.Specs
