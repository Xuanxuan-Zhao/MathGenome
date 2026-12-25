import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_C03_05

namespace JointGeometry.ConicProjectionSpec

open QuadricsSpec ProjectiveSpec
open scoped LinearAlgebra.Projectivization

variable {K ι : Type*} [Field K]

/-- The projective lines incident with the base point, represented by vector subspaces. -/
abbrev Pencil (P : Projectivization K (ι → K)) :=
  {L : Submodule K (ι → K) // IsLine L ∧ P ∈ pointSet L}

/-- Projection along the pencil, including its formula in every complementary chart. -/
def projection : Prop :=
  ∀ {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι],
    (2 : K) ≠ 0 → Fintype.card ι = 3 →
    ∀ (H : HomogeneousQuadric K ι), IsNonsingular H →
      ∀ (p : ι → K) (hp : p ≠ 0), homogeneousEval H p = 0 →
        let P := Projectivization.mk K p hp
        ∃ R : Pencil P ≃ ↥(zeroLocus H),
          (∀ L : Pencil P,
            pointSet L.val ∩ zeroLocus H = {P, (R L).val} ∧
              ((R L).val = P ↔ L.val = tangentSpace H p)) ∧
          ∀ W : Submodule K (ι → K), IsCompl P.submodule W →
            Module.finrank K W = 2 ∧
            ∃ J : Projectivization K W ≃ Pencil P,
              ∀ (w : W) (hw : w ≠ 0),
                (J (Projectivization.mk K w hw)).val =
                  P.submodule ⊔ Submodule.span K {(w : ι → K)} ∧
                let r := (2 * pairing H p w) • (w : ι → K) - homogeneousEval H w • p
                ∃ hr : r ≠ 0,
                  (R (J (Projectivization.mk K w hw))).val = Projectivization.mk K r hr

end JointGeometry.ConicProjectionSpec
