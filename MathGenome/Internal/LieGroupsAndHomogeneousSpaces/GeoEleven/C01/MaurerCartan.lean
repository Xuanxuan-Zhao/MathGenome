import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.MaurerForm
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.ExteriorCalculus
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.MaurerCartan

open Set
open scoped ContDiff Manifold

namespace GeoEleven

open Specs.GeoEleven.MaurerCartan
open Specs.GeoEleven.ExteriorCalculus (invariantEvaluation bracketTerms)

section

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
  [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]

local notation "𝓘E" => 𝓘(ℝ, E)
local notation "θG" => maurerForm (E := E) (G := G)
local notation "extend" => mulInvariantVectorField (I := 𝓘E) (G := G)

private theorem maurerForm_eval_invariant (g : G) (z : GroupLieAlgebra 𝓘E G) :
    θG g (fun _ => extend z g) = (show E from z) :=
  (@maurerForm_leftFrame E G _ _ _ _ _ _ _ _ inferInstance _ g).1 z

private theorem exteriorDerivative_maurerForm_invariant
    (g : G) (z : Fin 2 → GroupLieAlgebra 𝓘E G) :
    Specs.GeoEleven.Forms.exteriorDerivativeValue 𝓘E θG g (fun i => extend (z i) g) =
      -(show E from (⁅z 0, z 1⁆ : GroupLieAlgebra 𝓘E G)) := by
  let X (i : Fin 2) := extend (z i)
  have hX (i : Fin 2) : Specs.GeoEleven.Fields.SmoothFieldOnValue 𝓘E (X i) univ :=
    (@leftInvariantExtension E G _ _ _ _ _ _ _ _ inferInstance _ (z i)).1.contMDiffOn
  have hθ : Specs.GeoEleven.Forms.IsSmoothValue 𝓘E θG := maurerForm_smooth
  have h := Forms.exteriorDerivative_apply_fields
    (I := 𝓘E) (q := 1) (s := univ) (η := θG) (X := X) isOpen_univ hθ hX g (mem_univ g)
  change Specs.GeoEleven.Forms.exteriorDerivativeValue 𝓘E θG g (fun i => X i g) = _
  rw [h]
  unfold invariantEvaluation
  -- Evaluation of the Maurer–Cartan form on each invariant field is constant.
  have hconst (i : Fin 2) :
      (fun y => θG y (i.removeNth (fun j => X j y))) =
        (fun _ : G => (show E from z (i.succAbove 0))) := by
    funext y
    have ht : i.removeNth (fun j => X j y) = fun _ => X (i.succAbove 0) y := by
      funext k
      rw [Subsingleton.elim k 0]
      rfl
    rw [ht]
    exact maurerForm_eval_invariant y _
  have haction (i : Fin 2) :
      mvfderiv 𝓘E (fun y => θG y (i.removeNth (fun j => X j y))) g (X i g) = 0 := by
    rw [hconst i, mvfderiv_const, zero_apply]
  simp only [haction, smul_zero, Finset.sum_const_zero, zero_add]
  have hbracket :
      VectorField.mlieBracket 𝓘E (X 0) (X 1) g = extend ⁅z 0, z 1⁆ g :=
    (congrFun (@leftInvariantExtension_bracket E G _ _ _ _ _ _ _ _ _ _ (z 0) (z 1)) g).symm
  simp [bracketTerms, Specs.GeoEleven.Fields.fieldBracketWithinValue]
  change -((1 : ℤ) • θG g (fun _ => VectorField.mlieBracket 𝓘E (X 0) (X 1) g)) = _
  rw [one_smul, hbracket, maurerForm_eval_invariant]

end

/-- The left Maurer–Cartan structure equation at every point and tangent pair. -/
theorem maurerCartan : maurerCartanType := by
  intro E G _ _ _ _ _ _ _ _ _ _ I g v θ u w b
  let z (i : Fin 2) : GroupLieAlgebra I G := θ g (fun _ => v i)
  have hframe (i : Fin 2) : mulInvariantVectorField (I := I) (z i) g = v i :=
    (@maurerForm_leftFrame E G _ _ _ _ _ _ _ _ _ _ g).2 (v i)
  have h := exteriorDerivative_maurerForm_invariant g z
  rw [show (fun i => mulInvariantVectorField (I := I) (z i) g) = v from funext hframe] at h
  change Specs.GeoEleven.Forms.exteriorDerivativeValue I (maurerForm (E := E)) g v +
    (1 / 2 : ℝ) • ((2 : ℝ) • b) = 0
  rw [h, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]
  exact neg_add_cancel b

theorem maurerCartanFormProperties : maurerCartanFormPropertiesType :=
  ⟨maurerForm_smooth, maurerForm_leftFrame, maurerForm_leftInvariant,
    maurerForm_rightEquivariant, maurerCartan⟩

end GeoEleven
