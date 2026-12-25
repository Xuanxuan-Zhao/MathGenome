import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_ElementaryExpansion
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Triangulation
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Choice
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Definability

namespace Specs.JointGeometry.GEO13_FiniteModels

open FirstOrder Set GEO13_OMin GEO13_Complexes
open GEO13_Definability (fiber graph)

universe u v w

variable {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]

/-- One fixed rational model and one graph formula for a family of marked fibers. -/
structure ModelTemplate (E : Expansion.{u,v,w} F) (m n k : ℕ) where
  complex : FiniteSimplicialComplex F n
  rational : complex.HasRationalVertices
  faces : Fin k → Set (Finset (Fin n → F))
  faces_subset : ∀ i, faces i ⊆ complex.faces
  parameters : ℕ
  formula : E.language.Formula ((Fin m ⊕ Fin parameters) ⊕ (Fin n ⊕ Fin n))

variable {E : Expansion.{u,v,w} F} {m n k : ℕ}

/-- The graph formula at the given base point and auxiliary parameters gives a
homeomorphism with the prescribed images of the marked open face unions. -/
def ModelTemplate.Witness (T : ModelTemplate E m n k)
    (X : Set ((Fin m ⊕ Fin n) → F)) (Y : Fin k → Set ((Fin m ⊕ Fin n) → F))
    (b : Fin m → F) (p : Fin T.parameters → F) : Prop :=
  letI := E.interpretation
  ∃ h : CoordinateHomeomorph T.complex.realization (fiber X b),
    {z | T.formula.Realize (Sum.elim (Sum.elim b p) z)} =
      graph (fun x : T.complex.realization => (h x).val) ∧
    ∀ i, (fun x : T.complex.realization => (h x).val) ''
      (Subtype.val ⁻¹' openFaceUnion (T.faces i)) = fiber (Y i) b

/-- A finite ordered list of templates covers the base. On the first applicable
locus of each template there is a definable choice of its graph parameters. -/
def finiteModelsStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
    (E : Expansion.{u,v,w} F), IsOMinimal E →
    ∀ {m n k : ℕ} (X : Set ((Fin m ⊕ Fin n) → F))
      (Y : Fin k → Set ((Fin m ⊕ Fin n) → F)),
      Definable E X →
      (∀ i, Definable E (Y i) ∧ Y i ⊆ X) →
      (letI := GEO13_RCF.coordinateTopology F n
       ∀ b, IsClosed (fiber X b) ∧ ∀ x ∈ fiber X b, ∀ j, -(1 : F) ≤ x j ∧ x j ≤ 1) →
      ∃ L : List (ModelTemplate E m n k),
        let applicable := fun i : Fin L.length => {b | ∃ p, (L.get i).Witness X Y b p}
        (∀ b, ∃ i, b ∈ applicable i) ∧
        ∀ i : Fin L.length,
          let B := {b | b ∈ applicable i ∧ ∀ j : Fin L.length, j < i → b ∉ applicable j}
          Definable E B ∧
          ∃ select : B → Fin (L.get i).parameters → F,
            DefinableMap E select ∧ ∀ b, (L.get i).Witness X Y b.val (select b)

end Specs.JointGeometry.GEO13_FiniteModels
