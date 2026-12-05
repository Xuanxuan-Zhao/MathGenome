import MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.DeRham.FormsAtInfinity
import MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.DeRham.ConeKernel
import Mathlib.Algebra.Homology.HomologicalComplexLimits

/-! The colimit of the compact-complement relative cones and its compact-form map. -/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace

universe u

namespace Specs.Top03.DeRham

open _root_.Top03.DeRham
open _root_.Top03.DeRham.ExactComparisonSpec (relativeCone relativeConeMap)

variable {n : ℕ} {M : Type u} [TopologicalSpace M]

abbrev restrictToCompactComplement (S : Manifold n M) (K : Compacts M) :=
  restrictFormsValue S (compactComplementValue S K)

abbrev relativeFormsConeStage (S : Manifold n M) (K : Compacts M) :=
  relativeCone (restrictToCompactComplement S K)

def relativeFormsConeLimitValue : FormsType.{u} :=
  fun S => relativeCone (restrictAtInfinityValue S)

/-- The commutative squares used by the compact-complement cone diagram. -/
structure RelativeFormsConeLaws (S : Manifold n M) : Prop where
  restrict_comp (K L : Compacts M) (h : K ≤ L) :
    restrictToCompactComplement S K ≫ formsOutsideCompactMapValue S K L h =
      restrictToCompactComplement S L
  transition_id (K : Compacts M) :
    formsOutsideCompactMapValue S K K le_rfl = 𝟙 (formsOutsideCompactValue S K)
  transition_comp (K L H : Compacts M) (h : K ≤ L) (k : L ≤ H) :
    formsOutsideCompactMapValue S K L h ≫ formsOutsideCompactMapValue S L H k =
      formsOutsideCompactMapValue S K H (h.trans k)
  restrict_germ (K : Compacts M) :
    restrictToCompactComplement S K ≫ formsAtInfinityOfValue S K = restrictAtInfinityValue S
  transition_germ (K L : Compacts M) (h : K ≤ L) :
    formsOutsideCompactMapValue S K L h ≫ formsAtInfinityOfValue S L =
      formsAtInfinityOfValue S K

abbrev relativeFormsConeTransition (S : Manifold n M) (laws : RelativeFormsConeLaws S)
    (K L : Compacts M) (h : K ≤ L) :=
  relativeConeMap (restrictToCompactComplement S K) (restrictToCompactComplement S L)
    (𝟙 (formsValue S)) (formsOutsideCompactMapValue S K L h)
    (by rw [Category.id_comp]; exact laws.restrict_comp K L h)

abbrev relativeFormsConeStageMap (S : Manifold n M) (laws : RelativeFormsConeLaws S)
    (K : Compacts M) :=
  relativeConeMap (restrictToCompactComplement S K) (restrictAtInfinityValue S)
    (𝟙 (formsValue S)) (formsAtInfinityOfValue S K)
    (by simpa only [Category.id_comp] using laws.restrict_germ K)

def relativeFormsConeDiagram (S : Manifold n M) (laws : RelativeFormsConeLaws S) :
    Compacts M ⥤ RealCochain.{u} where
  obj K := relativeFormsConeStage S K
  map {K L} f := relativeFormsConeTransition S laws K L (leOfHom f)
  map_id K := by
    ext q x
    change (x.1, (formsOutsideCompactMapValue S K K le_rfl).f (q + (-1)) x.2) = x
    rw [laws.transition_id]
    rfl
  map_comp {K L H} f g := by
    ext q x
    change (x.1, (formsOutsideCompactMapValue S K H ((leOfHom f).trans (leOfHom g))).f
      (q + (-1)) x.2) = (x.1, (formsOutsideCompactMapValue S L H (leOfHom g)).f
        (q + (-1)) ((formsOutsideCompactMapValue S K L (leOfHom f)).f (q + (-1)) x.2))
    rw [← laws.transition_comp]
    rfl

def relativeFormsConeCocone (S : Manifold n M) (laws : RelativeFormsConeLaws S) :
    Cocone (relativeFormsConeDiagram S laws) where
  pt := relativeFormsConeLimitValue S
  ι :=
    { app := relativeFormsConeStageMap S laws
      naturality := by
        intro K L f
        ext q x
        change (x.1, ((formsOutsideCompactMapValue S K L (leOfHom f) ≫
          formsAtInfinityOfValue S L).f (q + (-1))) x.2) =
          (x.1, (formsAtInfinityOfValue S K).f (q + (-1)) x.2)
        rw [laws.transition_germ] }

def RelativeFormsConeColimit : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] (S : Manifold n M),
    ∃ laws : RelativeFormsConeLaws S, Nonempty (IsColimit (relativeFormsConeCocone S laws))

abbrev CompactFormsToConeType :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] (S : Manifold n M),
    compactFormsInclusionValue S ≫ restrictAtInfinityValue S = 0 →
      (compactFormsValue S ⟶ relativeFormsConeLimitValue S)

/-- The compact-form map obtained from the universal morphism into the kernel. -/
def compactFormsToConeValue : CompactFormsToConeType.{u} :=
  fun S h => kernel.lift _ (compactFormsInclusionValue S) h ≫
    ConeKernelSpec.kernelToRelativeCone (restrictAtInfinityValue S)

def CompactFormsToConeQuasiIso : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] (S : Manifold n M),
    ∃ h : compactFormsInclusionValue S ≫ restrictAtInfinityValue S = 0,
      QuasiIso (compactFormsToConeValue S h)

def CompactFormsToConeApply : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] (S : Manifold n M)
    (h : compactFormsInclusionValue S ≫ restrictAtInfinityValue S = 0)
    (q : ℤ) (x : (compactFormsValue S).X q),
      (compactFormsToConeValue S h).f q x = ((compactFormsInclusionValue S).f q x, 0)

def CompactFormsToConeRepresentative : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] (S : Manifold n M)
    (laws : RelativeFormsConeLaws S)
    (h : compactFormsInclusionValue S ≫ restrictAtInfinityValue S = 0)
    (K : Compacts M) (q : ℕ) (x : (compactFormsValue S).X (q : ℤ)),
    let a := (compactFormsInclusionValue S).f (q : ℤ) x
    SmoothManifolds.ModelData.sectionSupport ((formsDegree S q).hom a).val ⊆ (K : Set M) →
      (restrictToCompactComplement S K).f (q : ℤ) a = 0 ∧
        (relativeFormsConeStageMap S laws K).f (q : ℤ) (a, 0) =
          (compactFormsToConeValue S h).f (q : ℤ) x

end Specs.Top03.DeRham
