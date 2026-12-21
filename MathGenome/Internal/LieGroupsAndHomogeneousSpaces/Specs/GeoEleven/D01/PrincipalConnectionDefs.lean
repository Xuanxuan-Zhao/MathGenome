import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.Forms
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.Adjoint
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C04.BundleCharts
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

open MulOpposite
open scoped ContDiff Manifold

noncomputable section

namespace Specs.GeoEleven.PrincipalConnectionDefs

set_option linter.checkUnivs false

variable {EP EH : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  [NormedAddCommGroup EH] [NormedSpace ℝ EH]
  {P H : Type*} [TopologicalSpace P] [ChartedSpace EP P]
  [Group H] [TopologicalSpace H] [ChartedSpace EH H]

section Connection

variable [MulAction Hᵐᵒᵖ P]

/-- Connection forms reproduce the right fundamental vectors and are equivariant for the
inverse adjoint action. The value space represents the tangent space at the group identity. -/
structure IsPrincipalConnection (eta : Forms.FormValue (M := P) 𝓘(ℝ, EP) 1 EH) : Prop where
  smooth : Forms.IsSmoothValue 𝓘(ℝ, EP) eta
  reproduces : ∀ (p : P) (A : GroupLieAlgebra 𝓘(ℝ, EH) H),
    eta p (fun _ => SmoothActions.rightFundamentalFieldValue 𝓘(ℝ, EP) A p) = (show EH from A)
  equivariant : ∀ (h : H) (p : P) (v : TangentSpace 𝓘(ℝ, EP) p),
    Forms.pullbackValue 𝓘(ℝ, EP) 𝓘(ℝ, EP) (fun q : P => op h • q) eta p (fun _ => v) =
      Adjoint.adjointLinearValue (E := EH) h⁻¹ (eta p (fun _ => v))

def IsPrincipalConnectionType := type_of% @IsPrincipalConnection

abbrev IsPrincipalConnectionValue : IsPrincipalConnectionType := @IsPrincipalConnection

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {B : Type*} [TopologicalSpace B] [ChartedSpace EB B]

/-- The type of principal connections on the given smooth right principal bundle. -/
abbrev PrincipalConnectionValue (π : P → B)
    (_bundle : BundleCharts.SmoothPrincipalBundleValue (EB := EB) (EP := EP) (EH := EH) H π) :=
  {eta : Forms.FormValue (M := P) 𝓘(ℝ, EP) 1 EH // IsPrincipalConnection (H := H) eta}

def PrincipalConnectionType := type_of% @PrincipalConnectionValue

end Connection

/-- The horizontal subspace is the kernel of the one-form at the point. -/
def horizontalSpaceValue (eta : Forms.FormValue (M := P) 𝓘(ℝ, EP) 1 EH) (p : P) :
    Submodule ℝ (TangentSpace 𝓘(ℝ, EP) p) :=
  ((ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace 𝓘(ℝ, EP) p) EH (0 : Fin 1)).symm
    (eta p)).ker

def horizontalSpaceType := type_of% @horizontalSpaceValue

section Curvature

variable [FiniteDimensional ℝ EH] [LieGroup 𝓘(ℝ, EH) ∞ H]

local instance : LieRing (GroupLieAlgebra 𝓘(ℝ, EH) H) :=
  TangentLie.tangentLieRingValue (E := EH) (G := H)

local instance : LieAlgebra ℝ (GroupLieAlgebra 𝓘(ℝ, EH) H) :=
  TangentLie.tangentLieAlgebraValue (E := EH) (G := H)

private def bracket (X Y : EH) : EH :=
  show EH from (⁅(show GroupLieAlgebra 𝓘(ℝ, EH) H from X), (show GroupLieAlgebra 𝓘(ℝ, EH) H from Y)⁆ : GroupLieAlgebra 𝓘(ℝ, EH) H)

private theorem lieBracket_bilinear {L : Type*} [LieRing L] [LieAlgebra ℝ L] :
    IsBilinearMap ℝ (fun x y : L => ⁅x, y⁆) :=
  ⟨add_lie, smul_lie, lie_add, lie_smul⟩

private theorem bracket_bilinear : IsBilinearMap ℝ (bracket (EH := EH) (H := H)) :=
  lieBracket_bilinear (L := GroupLieAlgebra 𝓘(ℝ, EH) H)

private theorem continuous_bracket :
    Continuous (fun xy : EH × EH => bracket (H := H) xy.1 xy.2) := by
  let h := bracket_bilinear (EH := EH) (H := H)
  simpa only [Function.comp_apply, IsBilinearMap.toContinuousBilinearMap_apply] using
    (h.toContinuousBilinearMap.continuous.comp continuous_fst).clm_apply continuous_snd

/-- The bracket term has value [eta(u), eta(v)], corresponding to one half of [eta ∧ eta]. -/
private def bracketForm (eta : Forms.FormValue (M := P) 𝓘(ℝ, EP) 1 EH) (p : P) :
    Forms.FiberValue 𝓘(ℝ, EP) p 2 EH := by
  let f := (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace 𝓘(ℝ, EP) p) EH (0 : Fin 1)).symm
    (eta p)
  have h := bracket_bilinear (EH := EH) (H := H)
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  refine
    { toFun := fun v => bracket (H := H) (f (v 0)) (f (v 1))
      map_update_add' := ?_
      map_update_smul' := ?_
      map_eq_zero_of_eq' := ?_
      cont := (continuous_bracket (H := H)).comp
        ((f.continuous.comp (continuous_apply 0)).prodMk
          (f.continuous.comp (continuous_apply 1))) }
  · intro _ v i x y
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl
    · simp only [Function.update_self, Function.update_of_ne h10, map_add, h.add_left]
    · simp only [Function.update_self, Function.update_of_ne h01, map_add, h.add_right]
  · intro _ v i c x
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl
    · simp only [Function.update_self, Function.update_of_ne h10, map_smul, h.smul_left]
    · simp only [Function.update_self, Function.update_of_ne h01, map_smul, h.smul_right]
  · intro v i j hv hij
    have heq : v 0 = v 1 := by
      fin_cases i <;> fin_cases j <;> first | contradiction | exact hv | exact hv.symm
    rw [heq]
    exact lie_self (L := GroupLieAlgebra 𝓘(ℝ, EH) H) (f (v 1))

/-- The curvature two-form dω + ½[eta ∧ eta] in the tangent Lie algebra of H. -/
def curvatureFormValue (eta : Forms.FormValue (M := P) 𝓘(ℝ, EP) 1 EH) :
    Forms.FormValue (M := P) 𝓘(ℝ, EP) 2 EH :=
  fun p => Forms.exteriorDerivativeValue 𝓘(ℝ, EP) eta p + bracketForm (H := H) eta p

def curvatureFormType := type_of% @curvatureFormValue

end Curvature

/-- Evaluation of the curvature on two tangent vectors in the stated normalization. -/
def curvatureForm_applyType : Prop :=
  ∀ {EP EH : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
    [NormedAddCommGroup EH] [NormedSpace ℝ EH] [FiniteDimensional ℝ EH]
    {P H : Type*} [TopologicalSpace P] [ChartedSpace EP P]
    [Group H] [TopologicalSpace H] [ChartedSpace EH H] [LieGroup 𝓘(ℝ, EH) ∞ H],
    letI := TangentLie.tangentLieRingValue (E := EH) (G := H)
    ∀ (eta : Forms.FormValue (M := P) 𝓘(ℝ, EP) 1 EH) (p : P) (v : Fin 2 → TangentSpace 𝓘(ℝ, EP) p),
    curvatureFormValue (H := H) eta p v =
      Forms.exteriorDerivativeValue 𝓘(ℝ, EP) eta p v +
        (show EH from
          (⁅(show GroupLieAlgebra 𝓘(ℝ, EH) H from eta p (fun _ => v 0)), (show GroupLieAlgebra 𝓘(ℝ, EH) H from eta p (fun _ => v 1))⁆ : GroupLieAlgebra 𝓘(ℝ, EH) H))

end Specs.GeoEleven.PrincipalConnectionDefs
