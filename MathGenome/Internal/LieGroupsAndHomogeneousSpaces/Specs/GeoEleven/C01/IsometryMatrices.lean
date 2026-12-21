import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.MatrixGL
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.RegularFiber
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.EmbeddedLie

open scoped ContDiff Manifold Matrix.Norms.Operator Specs.GeoEleven.MatrixGL

namespace Specs.GeoEleven.IsometryMatrices

open _root_.GeoEleven
open MatrixModels MatrixGL

noncomputable section

/-- Restriction of an RCLike-linear star module to real scalars. -/
@[instance_reducible] def realStarModule (𝕜 X : Type*) [RCLike 𝕜] [AddCommGroup X] [Star X]
    [Module 𝕜 X] [Module ℝ X] [IsScalarTower ℝ 𝕜 X] [StarModule 𝕜 X] :
    StarModule ℝ X where
  star_smul r x := by
    rw [show star r = r from rfl, RCLike.real_smul_eq_coe_smul (K := 𝕜) r x,
      star_smul, RCLike.star_def, RCLike.conj_ofReal, ← RCLike.real_smul_eq_coe_smul]

section Algebra

variable (R : Type*) [NormedRing R] [NormedAlgebra ℝ R] [StarRing R] [StarModule ℝ R]

abbrev SelfAdjointSpace := selfAdjoint.submodule ℝ R

/-- The Gram map with its real self-adjoint codomain. -/
def gram (a : R) : SelfAdjointSpace R :=
  ⟨star a * a, by change star (star a * a) = star a * a; simp⟩

def GramCalculus : Prop :=
  ContDiff ℝ ∞ (gram R) ∧
  (∀ a u : R, (fderiv ℝ (gram R) a u : R) = star u * a + star a * u) ∧
  ∀ a : R, star a * a = 1 → Function.Surjective (fderiv ℝ (gram R) a)

/-- Models for the regular fiber and its transverse directions. -/
abbrev IsometryModel :=
  EuclideanSpace ℝ (Fin (Module.finrank ℝ R - Module.finrank ℝ (SelfAdjointSpace R)))

abbrev IsometryNormalModel :=
  EuclideanSpace ℝ (Fin (Module.finrank ℝ (SelfAdjointSpace R)))

variable [CompleteSpace R]

attribute [local instance] LieRing.ofAssociativeRing

@[local instance]
private theorem lieGroupMinSmoothness
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G] :
    LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by simp)

/-- The unitary subgroup is embedded and the identity differential identifies
its tangent bracket with the commutator of skew-adjoint elements. -/
def UnitaryGeometry : Prop :=
  let H := unitarySubgroup Rˣ
  let A := IsometryModel R
  let i : H → R := fun h => ((h : Rˣ) : R)
  ∃ c : ChartedSpace A H,
    IsSliceAtlas (E := R) (IsometryNormalModel R) (H : Set Rˣ) c ∧
    (letI := c
     IsManifold 𝓘(ℝ, A) ∞ H ∧
     SmoothEmbedding 𝓘(ℝ, A) 𝓘(ℝ, R) i ∧
     ∃ h : LieGroup 𝓘(ℝ, A) ∞ H,
       letI := h
       Set.range (mfderiv 𝓘(ℝ, A) 𝓘(ℝ, R) i 1) = {x : R | star x = -x} ∧
       ∃ D : GroupLieAlgebra 𝓘(ℝ, A) H →ₗ⁅ℝ⁆ R,
         ∀ v, D v = mfderiv 𝓘(ℝ, A) 𝓘(ℝ, R) i 1 v)

end Algebra

def matrixGramCalculusType : Prop :=
  ∀ (n : ℕ) (𝕜 : Type*) [RCLike 𝕜],
    let R := Matrix (Fin n) (Fin n) 𝕜
    letI : StarModule ℝ R := realStarModule 𝕜 R
    GramCalculus R

def isometryMatricesGeometryType : Prop :=
  ∀ (n : ℕ) (𝕜 : Type*) [RCLike 𝕜],
    let R := Matrix (Fin n) (Fin n) 𝕜
    letI : StarModule ℝ R := realStarModule 𝕜 R
    UnitaryGeometry R

set_option backward.isDefEq.respectTransparency false in
/-- Orthonormal coordinates give a smooth group isomorphism to the group of
linear isometries, presented as the isometric units of continuous endomorphisms. -/
def orthonormalIsometryTransportType : Prop :=
  ∀ {n : ℕ} {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    [FiniteDimensional 𝕜 V] (b : OrthonormalBasis (Fin n) 𝕜 V),
    let R := Matrix (Fin n) (Fin n) 𝕜
    let T := V →L[𝕜] V
    letI : NormedAlgebra ℝ T := endRealAlgebra 𝕜 V
    letI : CompleteSpace V := FiniteDimensional.complete 𝕜 V
    letI : IsScalarTower ℝ 𝕜 T := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    letI : StarModule ℝ R := realStarModule 𝕜 R
    letI : StarModule ℝ T := realStarModule 𝕜 T
    let H := isometrySubgroupValue n 𝕜
    let K := unitarySubgroup Tˣ
    (∀ u : Tˣ, u ∈ K ↔ Isometry (u : T)) ∧
    ∃ c : ChartedSpace (IsometryModel R) H, ∃ d : ChartedSpace (IsometryModel T) K,
      IsSliceAtlas (E := R) (IsometryNormalModel R) (H : Set Rˣ) c ∧
      IsSliceAtlas (E := T) (IsometryNormalModel T) (K : Set Tˣ) d ∧
      (letI := c
       letI := d
       IsManifold 𝓘(ℝ, IsometryModel R) ∞ H ∧ IsManifold 𝓘(ℝ, IsometryModel T) ∞ K ∧
       LieGroup 𝓘(ℝ, IsometryModel R) ∞ H ∧ LieGroup 𝓘(ℝ, IsometryModel T) ∞ K ∧
       ∃ e : H ≃* K,
         (∀ a, (e a : Tˣ) = matrixGLToEndValue b.toBasis (a : Rˣ)) ∧
         ContMDiff 𝓘(ℝ, IsometryModel R) 𝓘(ℝ, IsometryModel T) ∞ e ∧
         ContMDiff 𝓘(ℝ, IsometryModel T) 𝓘(ℝ, IsometryModel R) ∞ e.symm)

def isometryMatricesZeroType : Prop :=
  ∀ (𝕜 : Type*) [RCLike 𝕜], Subsingleton (isometrySubgroupValue 0 𝕜)

end

end Specs.GeoEleven.IsometryMatrices
