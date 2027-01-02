import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.CollapseOrientation

noncomputable section
open JointGeometry.Spectra.Specs
namespace IndexGeometry.TOP08.CollapseLabelledDegreeSpec
open ThomFamily FibreEvaluationSpec SectionModel CollapseDualitySpec FibreStableCone
universe u

abbrev labelled (Z : TopCat.{u}) (S : Sectioned pt.{u}) :=
  atPt (parameterSmash (TOP05.Spaces.plus Z) (pointed S))

def formulas (Z : TopCat.{u}) (S : Sectioned pt.{u})
    (j : Z → Maps S (labelled Z S)) (π : Maps (labelled Z S) S) : Prop :=
  (∀ z x, (j z).map x = smashPair (TOP05.Spaces.plus Z) (pointed S) (.inl z) x) ∧
  ∀ z x, π.map ((j z).map x) = x

def quotientMaps : Prop :=
  ∀ (Z : TopCat.{u}) (S : Sectioned pt.{u}), ∃ j π, formulas Z S j π

def evaluation : Prop :=
  ∀ (O : Operations.{u}) (_ : Cancellation O) (B : Sectioned pt.{u})
    (N m : ℕ), 2 ≤ N + m →
    ∀ (Z : TopCat.{u}) [CompactSpace Z] [T2Space Z],
    let S := stage (sphere.{u} N) m
    ∀ j π, formulas Z S j π →
    ∀ (F : Maps S (labelled Z S)) (V : Maps (labelled Z S) (stage B m))
      (A : Type u) [AddCommGroup A] (ρ : SectionDegree.ab O (sphere N) B →+ A)
      (y : A) (d : ℤ),
    (∀ z, ρ (cls (D := sphere N) (E := B) m (comp V (j z))) = y) →
    ∀ x : R (pointed S) ((N : ℤ)+m), Function.Surjective (fun a : ℤ => a • x) →
      (push (underlying (comp π F)) ((N : ℤ)+m)).hom x = d • x →
      ρ (cls (D := sphere N) (E := B) m (comp V F)) = d • y

end IndexGeometry.TOP08.CollapseLabelledDegreeSpec
