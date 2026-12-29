import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.FiltrationData

noncomputable section
open CategoryTheory TopologicalSpace FourVolumes.AN05
universe u
namespace JointExpansions.AN19.StrictSpec
open OperatorSpec FiltrationSpec

variable {X : TopCat.{u}} {A : ComplexAtlas X} (O : HolomorphicRingSheaf A)
variable (M : Modules (operatorSheaf O)) {U : Opens X} {r : ℕ}

/-- Equality with the sheaf image in every degree, including on all subopens. -/
def strict (F : Pieces O M) (d : Fin r → ℤ) (s : Fin r → Sections M U) : Prop :=
  generates M s ∧ ∀ V : Opens X, V ≤ U → ∀ k, F V k = generatedPieces O d s V k

/-- The kernel filtration is the intersection with shifted order.
The first clause detects zero classes under inclusion. The second identifies
the kernel in each degree with the local image of the relation classes.
Surjectivity in each degree follows directly from the strict image formula. -/
def gradedKernel (F : Pieces O M) (d : Fin r → ℤ) (s : Fin r → Sections M U) : Prop :=
  ∀ (V : Opens X) (h : V ≤ U) (k : ℤ) (a : Fin r → Scalars (operatorSheaf O) V),
    a ∈ shiftedOrder O d V k →
    (a ∈ relations M s h → (a ∈ shiftedOrder O d V (k-1) ↔
      a ∈ relations M s h ∧ a ∈ shiftedOrder O d V (k-1))) ∧
    (familyMap M s h a ∈ F V (k-1) ↔
      ∀ x : V, ∃ (W : Opens X) (i : W ≤ V), x.val ∈ W ∧
        ∃ b ∈ relations M s (i.trans h), b ∈ shiftedOrder O d W k ∧
          restrictTuple (operatorSheaf O) i a - b ∈ shiftedOrder O d W (k-1))

def generatedGoodType : Prop :=
  ∀ {X : TopCat.{u}} {A : ComplexAtlas X} (O : HolomorphicRingSheaf A)
    (M : Modules (operatorSheaf O)) {U : Opens X} {r : ℕ}
    (d : Fin r → ℤ) (s : Fin r → Sections M U), generates M s →
    goodOn O (generatedPieces O d s) U ∧ generatesGraded O (generatedPieces O d s) d s

def strictLiftsType : Prop :=
  ∀ {X : TopCat.{u}} {A : ComplexAtlas X} (O : HolomorphicRingSheaf A)
    (M : Modules (operatorSheaf O)) (F : Pieces O M) (B : Opens X), goodOn O F B →
    ∀ x : B, ∃ U : Opens X, x.val ∈ U ∧ U ≤ B ∧
      ∃ (r : ℕ) (d : Fin r → ℤ) (s : Fin r → Sections M U),
        generatesGraded O F d s ∧ strict O M F d s ∧ gradedKernel O M F d s

end JointExpansions.AN19.StrictSpec
