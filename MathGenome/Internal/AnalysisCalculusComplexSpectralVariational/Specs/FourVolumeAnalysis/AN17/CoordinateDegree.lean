import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.C04_03

noncomputable section
namespace Specs.FourVolumeAnalysis.AN17.Brouwer
open _root_.D04
universe u

def admissible_coordinates : Prop :=
  ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {n : ℕ} (S : X ≃L[ℝ] E n) {F : X → X} {U : Set X} {y : X},
    IsOpen U → Bornology.IsBounded U → ContinuousOn F (closure U) → y ∉ F '' frontier U →
    admissibleValue (S ∘ F ∘ S.symm) (S '' U) (S y)

def degree_conjugate : Prop :=
  ∀ {n : ℕ} (S : E n ≃L[ℝ] E n) {F : E n → E n} {U : Set (E n)} {y : E n},
    admissibleValue F U y → degreeValue (S ∘ F ∘ S.symm) (S '' U) (S y) = degreeValue F U y

def finiteDegreeType :=
  {X : Type u} → [NormedAddCommGroup X] → [NormedSpace ℝ X] → [FiniteDimensional ℝ X] →
    (X → X) → Set X → X → ℤ

def finiteDegreeValue : finiteDegreeType.{u} := fun {X} _ _ _ F U y =>
  let S : X ≃L[ℝ] E (Module.finrank ℝ X) :=
    ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
  degreeValue (S ∘ F ∘ S.symm) (S '' U) (S y)

def finiteDegree_eq : Prop :=
  ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {n : ℕ} (S : X ≃L[ℝ] E n) {F : X → X} {U : Set X} {y : X},
    IsOpen U → Bornology.IsBounded U → ContinuousOn F (closure U) → y ∉ F '' frontier U →
    finiteDegreeValue F U y = degreeValue (S ∘ F ∘ S.symm) (S '' U) (S y)

end Specs.FourVolumeAnalysis.AN17.Brouwer
