import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.FundamentalFields
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.FlowBracket
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.OrbitVelocities
import Batteries.Tactic.OpenPrivate

open scoped ContDiff Manifold
open MulOpposite VectorField

set_option linter.overlappingInstances false
set_option linter.style.haveILetI false

namespace GeoEleven

open Specs.GeoEleven.FundamentalFields Specs.GeoEleven.SmoothActions

open private rightOrbit_tangentMap from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C03.OrbitVelocities

section

variable {E F G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [Group G] [TopologicalSpace G] [T2Space G]
  [SecondCountableTopology G] [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G]
  [LieGroup 𝓘(ℝ, E) ∞ G] [TopologicalSpace M] [T2Space M]
  [SecondCountableTopology M] [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M]

local notation "GI" => 𝓘(ℝ, E)
local notation "MI" => 𝓘(ℝ, F)
local notation "𝔤" => GroupLieAlgebra GI G

/-- The left-invariant extension of a generator is related to its fundamental
field by every right orbit map. -/
private theorem rightOrbit_related [MulAction Gᵐᵒᵖ M]
    (h : SmoothRightActionValue (E := E) (G := G) (M := M) MI) (X : 𝔤) (x : M) :
    FieldsRelated GI MI (rightOrbitMapValue x)
      (mulInvariantVectorField (I := GI) X) (rightFundamentalFieldValue MI X) := by
  intro g
  let f : G → M := rightOrbitMapValue x
  let L : G → G := fun a => g * a
  have hf : ContMDiff GI MI ∞ f := rightOrbitMap_contMDiff (E := E) MI h x
  have hL : ContMDiff GI GI ∞ L := contMDiff_mul_left
  have hcomp : f ∘ L = rightOrbitMapValue (f g) := by
    funext a
    change op (g * a) • x = op a • (op g • x)
    rw [op_mul, mul_smul]
  have hb : tangentMap GI MI f ⟨g, mulInvariantVectorField (I := GI) X g⟩ =
      (⟨f g, rightFundamentalFieldValue MI X (f g)⟩ : TangentBundle MI M) := calc
    _ = tangentMap GI MI f (tangentMap GI GI L ⟨1, X⟩) := by
      congr 1
      change (⟨g, mfderiv GI GI L 1 X⟩ : TangentBundle GI G) = ⟨L 1, mfderiv GI GI L 1 X⟩
      exact congrArg (fun a : G => (⟨a, (mfderiv GI GI L 1 X : E)⟩ : TangentBundle GI G))
        (mul_one g).symm
    _ = tangentMap GI MI (f ∘ L) ⟨1, X⟩ :=
      (tangentMap_comp_at ⟨1, X⟩ (hf.mdifferentiableAt (by simp))
        (hL.mdifferentiableAt (by simp))).symm
    _ = _ := by
      rw [hcomp]
      exact rightOrbit_tangentMap MI X (f g)
  exact congrArg (fun p : TangentBundle MI M => (p.2 : F)) hb

/-- Right orbit maps take brackets of left-invariant fields to brackets of
fundamental fields. Evaluation at the identity gives the positive sign. -/
theorem rightFundamentalField_bracket : rightFundamentalField_bracketType := by
  intro E F G M _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h X Y
  funext x
  let f : G → M := rightOrbitMapValue x
  let U : (y : M) → TangentSpace 𝓘(ℝ, F) y :=
    rightFundamentalFieldValue 𝓘(ℝ, F) X
  let V : (y : M) → TangentSpace 𝓘(ℝ, F) y :=
    rightFundamentalFieldValue 𝓘(ℝ, F) Y
  have hinvariant (Z : GroupLieAlgebra 𝓘(ℝ, E) G) :
      SmoothField 𝓘(ℝ, E) (mulInvariantVectorField (I := 𝓘(ℝ, E)) Z) :=
    (contMDiff_leftInvariantExtension (E := E) (G := G)).comp
      (contMDiff_const.prodMk contMDiff_id)
  have hsmooth (Z : GroupLieAlgebra 𝓘(ℝ, E) G) :
      SmoothField 𝓘(ℝ, F) (rightFundamentalFieldValue (M := M) 𝓘(ℝ, F) Z) :=
    (rightFundamentalField_contMDiff (E := E) 𝓘(ℝ, F) h).comp
      (contMDiff_const.prodMk contMDiff_id)
  have hr := fieldsRelated_bracket (f := f)
    (rightOrbitMap_contMDiff (E := E) 𝓘(ℝ, F) h x)
    (hinvariant X) (hinvariant Y) (hsmooth X) (hsmooth Y)
    (rightOrbit_related h X x) (rightOrbit_related h Y x) (1 : G)
  change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f 1 ⁅X, Y⁆ =
    fieldBracket 𝓘(ℝ, F) U V (f 1) at hr
  have hb := rightOrbit_tangentMap 𝓘(ℝ, F) ⁅X, Y⁆ x
  have hbase : f 1 = x := one_smul Gᵐᵒᵖ x
  have hvel := congrArg (fun p : TangentBundle 𝓘(ℝ, F) M => (p.2 : F)) hb
  change (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f 1 ⁅X, Y⁆ : F) =
    rightFundamentalFieldValue 𝓘(ℝ, F) ⁅X, Y⁆ x at hvel
  have hbracket := congrArg (fun y : M => (fieldBracket 𝓘(ℝ, F) U V y : F)) hbase
  exact hbracket.symm.trans (hr.symm.trans hvel)

/-- The right action obtained from a left action by inversion. -/
@[instance_reducible]
private def inverseRightAction [MulAction G M] : MulAction Gᵐᵒᵖ M where
  smul g x := (unop g)⁻¹ • x
  one_smul x := by
    change (unop (1 : Gᵐᵒᵖ))⁻¹ • x = x
    simp
  mul_smul g k x := by
    change (unop (g * k))⁻¹ • x = (unop g)⁻¹ • ((unop k)⁻¹ • x)
    rw [unop_mul, mul_inv_rev, mul_smul]

private theorem inverseRightAction_smooth [MulAction G M]
    (h : SmoothLeftActionValue (E := E) (G := G) (M := M) MI) :
    letI := inverseRightAction (G := G) (M := M)
    SmoothRightActionValue (E := E) (G := G) (M := M) MI := by
  change ContMDiff ((MI).prod GI) MI ∞ (fun p : M × G => p.2⁻¹ • p.1)
  exact h.contMDiff_smul.comp
    (((contMDiff_inv GI ∞).comp contMDiff_snd).prodMk contMDiff_fst)

private theorem inverseRightAction_field [MulAction G M]
    (h : SmoothLeftActionValue (E := E) (G := G) (M := M) MI) (X : 𝔤) :
    letI := inverseRightAction (G := G) (M := M)
    rightFundamentalFieldValue (M := M) MI X = -leftFundamentalFieldValue (M := M) MI X := by
  letI := inverseRightAction (G := G) (M := M)
  funext x
  have hr := rightOrbitCurve_velocity_zero (E := E) MI (inverseRightAction_smooth h) X x
  have hl := leftOrbitCurve_velocity_zero (E := E) MI h (-X) x
  dsimp only at hr hl
  have hcurve : (fun t : ℝ => op (Specs.GeoEleven.Exponential.expValue (t • X)) • x) =
      (fun t : ℝ => Specs.GeoEleven.Exponential.expValue (t • (-X)) • x) := by
    funext t
    change (Specs.GeoEleven.Exponential.expValue (t • X))⁻¹ • x = _
    rw [smul_neg]
    exact congrArg (fun g : G => g • x) (Exponential.exp_neg (t • X)).symm
  rw [hcurve, hl] at hr
  have hv := congrArg (fun p : TangentBundle MI M => (p.2 : F)) hr.symm
  change rightFundamentalFieldValue MI X x = leftFundamentalFieldValue MI (-X) x at hv
  exact hv.trans ((leftOrbitDifferentialValue MI x).map_neg X)

theorem negLeftFundamentalField_hom : negLeftFundamentalField_homType := by
  intro E F G M _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h
  letI := inverseRightAction (G := G) (M := M)
  have hs := inverseRightAction_smooth h
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X
    rw [← inverseRightAction_field h X]
    exact (rightFundamentalField_contMDiff (E := E) 𝓘(ℝ, F) hs).comp
      (contMDiff_const.prodMk contMDiff_id)
  · intro X Y
    funext x
    change -(leftOrbitDifferentialValue 𝓘(ℝ, F) x (X + Y)) =
      -(leftOrbitDifferentialValue 𝓘(ℝ, F) x X) + -(leftOrbitDifferentialValue 𝓘(ℝ, F) x Y)
    rw [map_add, neg_add]
  · intro r X
    funext x
    change -(leftOrbitDifferentialValue 𝓘(ℝ, F) x (r • X)) =
      r • -(leftOrbitDifferentialValue 𝓘(ℝ, F) x X)
    rw [map_smul, smul_neg]
  · intro X Y
    rw [← inverseRightAction_field h X, ← inverseRightAction_field h Y,
      ← inverseRightAction_field h ⁅X, Y⁆]
    exact (rightFundamentalField_bracket (E := E) hs X Y).symm

theorem leftFundamentalField_bracket : leftFundamentalField_bracketType := by
  intro E F G M _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h X Y
  let U := leftFundamentalFieldValue (M := M) 𝓘(ℝ, F) X
  let V := leftFundamentalFieldValue (M := M) 𝓘(ℝ, F) Y
  have hsmooth (Z : GroupLieAlgebra 𝓘(ℝ, E) G) :
      SmoothField 𝓘(ℝ, F) (leftFundamentalFieldValue (M := M) 𝓘(ℝ, F) Z) :=
    (leftFundamentalField_contMDiff (E := E) 𝓘(ℝ, F) h).comp
      (contMDiff_const.prodMk contMDiff_id)
  funext x
  have hbr := congrFun ((negLeftFundamentalField_hom (E := E) h).2.2.2 X Y) x
  change (-leftFundamentalFieldValue (M := M) 𝓘(ℝ, F) ⁅X, Y⁆) x =
    mlieBracket 𝓘(ℝ, F) (-U) (-V) x at hbr
  rw [← neg_one_smul ℝ U, ← neg_one_smul ℝ V,
    mlieBracket_const_smul_left ((hsmooth X).mdifferentiableAt (by simp)),
    mlieBracket_const_smul_right ((hsmooth Y).mdifferentiableAt (by simp))] at hbr
  change mlieBracket 𝓘(ℝ, F) U V x = _
  simpa only [neg_one_smul, neg_neg] using hbr.symm

end

end GeoEleven
