import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.FlatHigherImageBaseChange
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ProperPerfectCohomologyModel
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.PerfectComplexFiberDimensions

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Specs.SchemeFoundations.DerivedSchemeSections (baseCohomologyValue)
open Specs.SchemeFoundations.HigherImageBaseChangeMap (comparisonValueOnSquare)
open Specs.SchemeFoundations.ProperPerfectCohomologyModel
open _root_.SchemeFoundations.PerfectComplex (BoundedFiniteProjective baseChange fiberDimension)

universe u

namespace Specs.SchemeFoundations.CoherentBaseChange

/-- The flat comparison for all quasi-compact, quasi-separated morphisms. -/
abbrev flatBaseChangeType := FlatHigherImageBaseChange.flatBaseChangeType.{u}

/-- The ideal residue field and the scheme residue field are canonically
identified. The actual scheme fibre, viewed over the former, is the base
extension along the residue algebra map. -/
def residueExtension {A : CommRingCat.{u}} {X : Scheme.{u}} (p : X ⟶ Spec A)
    (s : PrimeSpectrum A) :
    BaseExtension p (CommRingCat.ofHom (algebraMap A s.asIdeal.ResidueField)) where
  scheme := p.fiber s
  projection := p.fiberι s
  structureMap := p.fiberToSpecResidueField s ≫ Spec.map (Scheme.Spec.residueFieldIso A s).inv
  cartesian := by
    let e := Spec.map (Scheme.Spec.residueFieldIso A s).inv
    let r := Spec.map (CommRingCat.ofHom (algebraMap A s.asIdeal.ResidueField))
    have he : e ≫ r = (Spec A).fromSpecResidueField s :=
      Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField A s
    have h : IsPullback ((Spec A).fromSpecResidueField s) e (𝟙 (Spec A)) r :=
      IsPullback.of_vert_isIso ⟨by rw [Category.comp_id, he]⟩
    simpa only [Category.comp_id, Scheme.Hom.fiber, Scheme.Hom.fiberι,
      Scheme.Hom.fiberToSpecResidueField, e, r] using
      (IsPullback.of_hasPullback p ((Spec A).fromSpecResidueField s)).paste_vert h

/-- Cohomology of the scheme-theoretic fibre with its pulled-back coefficient. -/
abbrev fiberCohomology {A : CommRingCat.{u}} {X : Scheme.{u}} (p : X ⟶ Spec A)
    (F : X.Modules) (q : ℕ) (s : PrimeSpectrum A) :
    ModuleCat.{u} s.asIdeal.ResidueField :=
  (baseCohomologyValue (residueExtension p s).structureMap ⊤ q).obj
    ((residueExtension p s).coefficient F)

/-- One model works in all degrees and after every extension, with the
same geometric comparison on further affine base extensions. -/
def HasPerfectModel {A : CommRingCat.{u}} {X : Scheme.{u}} (p : X ⟶ Spec A)
    (F : X.Modules) (K : CochainComplex (ModuleCat.{u} A) ℤ) : Prop :=
  ∃ (k : ℕ) (U : ULift.{u} (Fin k) → X.Opens),
    (⨆ j, U j) = ⊤ ∧ (∀ j, IsAffineOpen (U j)) ∧
    ∃ f : K ⟶ (groundCech p U F).obj,
      QuasiIso f ∧
      (∀ {B : CommRingCat.{u}} (φ : A ⟶ B), QuasiIso ((extendComplex φ).map f)) ∧
      ∃ (r : CechModelIso p U F)
        (s : ∀ {B : CommRingCat.{u}} {φ : A ⟶ B} (T : BaseExtension p φ),
          CechModelIso T.structureMap (T.cover U) (T.coefficient F))
        (c : TensorComparisons p F U),
        (∀ {B : CommRingCat.{u}} {φ : A ⟶ B} (T : BaseExtension p φ),
          HasBaseComparison p F U φ T r (s T) (c T)) ∧
        TensorComparisonsNatural p F U c

/-- Arbitrary scheme base change with image in an open on which all the
ordinary cohomology modules of the model are locally free. -/
def BaseChangeOnFreeOpen {A : CommRingCat.{u}} {X : Scheme.{u}} (p : X ⟶ Spec A)
    (F : X.Modules) (K : CochainComplex (ModuleCat.{u} A) ℤ) : Prop :=
  ∀ (U : (Spec A).Opens),
    (∀ i : ℤ, (U : Set (Spec A)) ⊆ Module.freeLocus A (K.homology i)) →
    ∀ {Y T : Scheme.{u}} {a : Y ⟶ X} {b : Y ⟶ T} {g : T ⟶ Spec A},
      (h : IsPullback a b p g) → Set.range g ⊆ (U : Set (Spec A)) →
      ∀ q : ℕ, IsIso (comparisonValueOnSquare h q F)

/-- The proper, relatively flat case of coherent base change. -/
def properBaseChangeType : Prop :=
  ∀ {A : CommRingCat.{u}} [IsNoetherianRing A] {X : Scheme.{u}}
    (p : X ⟶ Spec A) [IsProper p] (F : X.Modules),
    CoherentModules.IsCoherent F → RelativelyFlat p F →
    ∃ K : CochainComplex (ModuleCat.{u} A) ℤ,
      BoundedFiniteProjective K ∧ HasPerfectModel p F K ∧
      (∀ {B : CommRingCat.{u}} {φ : A ⟶ B} (T : BaseExtension p φ) (q : ℕ),
        Nonempty ((baseChange φ.hom K).homology (q : ℤ) ≅
          (baseCohomologyValue T.structureMap ⊤ q).obj (T.coefficient F))) ∧
      (∀ q : ℕ, UpperSemicontinuous
        (fun s : PrimeSpectrum A => Module.finrank s.asIdeal.ResidueField (fiberCohomology p F q s))) ∧
      BaseChangeOnFreeOpen p F K

end Specs.SchemeFoundations.CoherentBaseChange
