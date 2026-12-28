import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.DegreeUnique
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.DegreeProduct

noncomputable section
namespace Specs.FourVolumeAnalysis.AN17.Brouwer
open _root_.D04 Set
universe u v

def finiteAdmissible {X : Type u} [NormedAddCommGroup X]
    (F : X → X) (U : Set X) (y : X) : Prop :=
  IsOpen U ∧ Bornology.IsBounded U ∧ ContinuousOn F (closure U) ∧ y ∉ F '' frontier U

def finiteRules {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] (D : (X → X) → Set X → X → ℤ) : Prop :=
  (∀ U y, IsOpen U → Bornology.IsBounded U → y ∈ U → D id U y = 1) ∧
  (∀ (U : Set X), IsOpen U → Bornology.IsBounded U →
    ∀ (H : unitInterval → X → X) (y : unitInterval → X),
    ContinuousOn (Function.uncurry H) (univ ×ˢ closure U) → Continuous y →
    (∀ t x, x ∈ frontier U → H t x ≠ y t) → D (H 0) U (y 0) = D (H 1) U (y 1)) ∧
  (∀ F U y, finiteAdmissible F U y → ∀ (k : ℕ) (V : Fin k → Set X),
    (∀ i, IsOpen (V i)) → (∀ i, V i ⊆ U) → Pairwise (fun i j => Disjoint (V i) (V j)) →
    (∀ x ∈ closure U, F x = y → ∃ i, x ∈ V i) → D F U y = ∑ i, D F (V i) y) ∧
  (∀ F y, D F ∅ y = 0)

def finiteDegree_id : Prop :=
  ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {U : Set X} {y : X}, IsOpen U → Bornology.IsBounded U →
    y ∈ U → finiteDegreeValue id U y = 1

def finiteDegree_exists : Prop :=
  ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {F : X → X} {U : Set X} {y : X},
    finiteAdmissible F U y → finiteDegreeValue F U y ≠ 0 → ∃ x ∈ U, F x = y

def finiteDegree_homotopy : Prop :=
  ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {U : Set X} (H : ℝ × X → X) (y : ℝ → X),
    IsOpen U → Bornology.IsBounded U →
    ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ closure U) → ContinuousOn y (Icc 0 1) →
    (∀ t ∈ Icc (0 : ℝ) 1, y t ∉ (fun x => H (t,x)) '' frontier U) →
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      finiteDegreeValue (fun x => H (s,x)) U (y s) = finiteDegreeValue (fun x => H (t,x)) U (y t)

def finiteDegree_additive : Prop :=
  ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {F : X → X} {U : Set X} {y : X},
    finiteAdmissible F U y → ∀ {ι : Type} [Fintype ι] (V : ι → Set X),
    (∀ i, IsOpen (V i)) → (∀ i, V i ⊆ U) → Pairwise (fun i j => Disjoint (V i) (V j)) →
    (∀ x ∈ closure U, F x = y → x ∈ ⋃ i, V i) →
    (∀ i, finiteAdmissible F (V i) y) ∧ finiteDegreeValue F U y = ∑ i, finiteDegreeValue F (V i) y

def finiteDegree_excision : Prop :=
  ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {F : X → X} {U : Set X} {y : X},
    finiteAdmissible F U y → ∀ {V}, IsOpen V → V ⊆ U →
    (∀ x ∈ closure U, F x = y → x ∈ V) →
    finiteAdmissible F V y ∧ finiteDegreeValue F U y = finiteDegreeValue F V y

def finiteDegree_empty : Prop :=
  ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] (F : X → X) (y : X), finiteDegreeValue F ∅ y = 0

def finiteDegree_product : Prop :=
  ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {Y : Type v} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {F : X → X} {G : Y → Y} {U : Set X} {V : Set Y} {y : X} {z : Y},
    finiteAdmissible F U y → finiteAdmissible G V z →
    finiteAdmissible (Prod.map F G) (U ×ˢ V) (y,z) ∧
      finiteDegreeValue (Prod.map F G) (U ×ˢ V) (y,z) =
        finiteDegreeValue F U y * finiteDegreeValue G V z

def finiteDegree_unique : Prop :=
  ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (D : (X → X) → Set X → X → ℤ), finiteRules D →
    ∀ {F : X → X} {U : Set X} {y : X},
      finiteAdmissible F U y → D F U y = finiteDegreeValue F U y

def finiteDegree_coordinates : Prop :=
  ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {n : ℕ} (S : X ≃L[ℝ] E n) {F : X → X} {U : Set X} {y : X},
    finiteAdmissible F U y → finiteDegreeValue F U y =
      degreeValue (S ∘ F ∘ S.symm) (S '' U) (S y)

end Specs.FourVolumeAnalysis.AN17.Brouwer
