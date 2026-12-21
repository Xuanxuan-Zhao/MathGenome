import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.MatrixGL
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.ComplexLieBaseChange
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.RepresentationDifferential

open scoped ContDiff Manifold TensorProduct Specs.GeoEleven.MatrixGL

set_option linter.overlappingInstances false

noncomputable section

namespace GeoEleven.D03.RepresentationDifferential

open Specs.GeoEleven.D03.RepresentationDifferential
attribute [local instance] LieRing.ofAssociativeRing

def toGL : toGLType := @Specs.GeoEleven.D03.RepresentationDifferential.toGL
def IsSmooth : IsSmoothType := @Specs.GeoEleven.D03.RepresentationDifferential.IsSmooth
def realDifferential : realDifferentialType :=
  @Specs.GeoEleven.D03.RepresentationDifferential.realDifferential
def complexDifferential : complexDifferentialType :=
  @Specs.GeoEleven.D03.RepresentationDifferential.complexDifferential

theorem complexDifferential_tmul : complexDifferential_tmulType := by
  intro E G V _ _ _ _ _ _ _ _ ρ z x
  rfl

theorem realDifferential_map_lie : realDifferential_map_lieType := by
  intro E G V _ _ _ _ _ _ _ _ _ _ _ _ _ ρ hρ x y
  let R := V →L[ℂ] V
  let I := 𝓘(ℝ, E)
  let J := 𝓘(ℝ, R)
  let f : G →* Rˣ := toGL ρ
  have hf : ContMDiff I J ∞ f := hρ
  obtain ⟨geometry, _, finite, t2, secondCountable⟩ := MatrixGL.endGLGeometry ℂ V
  let : FiniteDimensional ℝ R := finite
  let : T2Space Rˣ := t2
  let : SecondCountableTopology Rˣ := secondCountable
  obtain ⟨D, hD⟩ := exists_lieHomDifferential f hf
  obtain ⟨e, he⟩ := geometry.2.2.2.2
  let unbundle : R ≃ₐ[ℂ] Module.End ℂ V := MatrixGL.endToContinuous.symm
  have derivative (w : GroupLieAlgebra I G) :
      realDifferential ρ w = unbundle (e (D w)) := by
    change unbundle (mfderiv I J (Units.val ∘ f) (1 : G) w) = _
    congr 1
    rw [he, hD]
    change _ = mfderiv J J (Units.val : Rˣ → R) 1 (groupHomDifferential f w)
    rw [groupHomDifferential_apply]
    exact mfderiv_comp_apply_of_eq 1
      (geometry.2.1.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp)) f.map_one w
  change realDifferential ρ ⁅x, y⁆ = ⁅realDifferential ρ x, realDifferential ρ y⁆
  rw [derivative, D.map_lie, e.map_lie, derivative, derivative]
  change unbundle (e (D x) * e (D y) - e (D y) * e (D x)) =
    unbundle (e (D x)) * unbundle (e (D y)) - unbundle (e (D y)) * unbundle (e (D x))
  rw [map_sub, map_mul, map_mul]

section LieHomomorphisms

variable {E G V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
  [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

omit [FiniteDimensional ℝ E] [T2Space G] [SecondCountableTopology G]
  [IsManifold 𝓘(ℝ, E) ∞ G] in
@[local instance]
private theorem lieGroup_minSmoothness :
    LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by simp)

local notation "𝔤" => GroupLieAlgebra 𝓘(ℝ, E) G
local notation "𝔤ℂ" => Complexification 𝔤

/-- The derivative at the identity of a smooth representation, as a real Lie homomorphism. -/
def realDifferentialLieHom (ρ : Representation ℂ G V) (hρ : IsSmooth (E := E) ρ) :
    𝔤 →ₗ⁅ℝ⁆ Module.End ℂ V :=
  { realDifferential ρ with map_lie' := fun {x y} => realDifferential_map_lie ρ hρ x y }

/-- The extension of the real differential to the complexified Lie algebra. -/
def complexDifferentialLieHom (ρ : Representation ℂ G V) (hρ : IsSmooth (E := E) ρ) :
    𝔤ℂ →ₗ⁅ℂ⁆ Module.End ℂ V :=
  Complexification.lift (realDifferentialLieHom ρ hρ)

theorem complexDifferential_map_lie : complexDifferential_map_lieType := by
  intro E G V _ _ _ _ _ _ _ _ _ _ _ _ _ ρ hρ x y
  exact (complexDifferentialLieHom ρ hρ).map_lie x y

/-- The Lie bracket action of the complexified Lie algebra on the representation space. -/
@[instance_reducible]
def differentialLieRingModule (ρ : Representation ℂ G V) (hρ : IsSmooth (E := E) ρ) :
    LieRingModule 𝔤ℂ V :=
  LieRingModule.compLieHom V (complexDifferentialLieHom ρ hρ)

/-- The induced action is complex-linear in both arguments. -/
theorem differentialLieModule (ρ : Representation ℂ G V) (hρ : IsSmooth (E := E) ρ) :
    @LieModule ℂ 𝔤ℂ V _ _ _ _ _ (differentialLieRingModule ρ hρ) :=
  LieModule.compLieHom V (complexDifferentialLieHom ρ hρ)

theorem exists_differentialLieModule : exists_differentialLieModuleType := by
  intro E G V _ _ _ _ _ _ _ _ _ _ _ _ _ ρ hρ
  exact ⟨differentialLieRingModule ρ hρ, differentialLieModule ρ hρ, fun _ _ => rfl⟩

end LieHomomorphisms
end GeoEleven.D03.RepresentationDifferential
