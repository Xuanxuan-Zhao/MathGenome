import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.BiInvariantMetric
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.LeviCivitaBasic

open scoped ContDiff Manifold

namespace Specs.GeoEleven.C06.BiInvariantConnection

open _root_.GeoEleven (RiemannianMetricData)
open AffineDefs BiInvariantMetric LeviCivitaBasic

noncomputable section

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]

local notation "I" => 𝓘(ℝ, E)

set_option backward.isDefEq.respectTransparency false in
/-- The smooth vector field obtained by left translating a vector at the identity. -/
def leftInvariantField (X : GroupLieAlgebra I G) : SmoothVectorFieldValue (M := G) I := by
  refine ⟨mulInvariantVectorField X, ?_⟩
  let lift : G → TangentBundle ((I).prod I) (G × G) :=
    fun g => (equivTangentBundleProd I G I G).symm
      (⟨g, 0⟩, ⟨1, X⟩)
  have hlift : ContMDiff I ((I).prod I).tangent ∞ lift :=
    contMDiff_equivTangentBundleProd_symm.comp
      ((Bundle.contMDiff_zeroSection _ _).prodMk contMDiff_const)
  let mulMap : G × G → G := fun p => p.1 * p.2
  have hmul : ContMDiff ((I).prod I) I ∞ mulMap := contMDiff_mul I ∞
  refine ((hmul.contMDiff_tangentMap (m := ∞) (by simp)).comp hlift).congr ?_
  intro g
  refine Bundle.TotalSpace.ext (mul_one g).symm (heq_of_eq ?_)
  symm
  change mfderiv ((I).prod I) I mulMap (g, 1) (0, X) = mfderiv I I (g * ·) 1 X
  rw [mfderiv_prod_eq_add_apply (hmul.mdifferentiableAt (x := (g, 1)) (by simp))]
  simp [mulMap]


/-- The Levi-Civita derivative of left-invariant fields is half their bracket. -/
def cov_leftInvariantType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [FiniteDimensional ℝ E] [T2Space G] [SecondCountableTopology G],
    ∀ (g : RiemannianMetricData (M := G) 𝓘(ℝ, E)), LeftInvariant g → RightInvariant g →
      ∀ (C : AffineConnectionValue (M := G) 𝓘(ℝ, E)), IsLeviCivitaValue g C →
        ∀ X Y : GroupLieAlgebra 𝓘(ℝ, E) G,
          C.cov (leftInvariantField X) (leftInvariantField Y) =
            (1 / 2 : ℝ) • leftInvariantField ⁅X, Y⁆

/-- The curvature of the Levi-Civita connection on left-invariant fields,
using the commutator sign convention. -/
def curvature_leftInvariantType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [FiniteDimensional ℝ E] [T2Space G] [SecondCountableTopology G],
    ∀ (g : RiemannianMetricData (M := G) 𝓘(ℝ, E)), LeftInvariant g → RightInvariant g →
      ∀ (C : AffineConnectionValue (M := G) 𝓘(ℝ, E)), IsLeviCivitaValue g C →
        ∀ X Y Z : GroupLieAlgebra 𝓘(ℝ, E) G,
          affineCurvatureValue C (leftInvariantField X) (leftInvariantField Y) (leftInvariantField Z) =
            (-1 / 4 : ℝ) • leftInvariantField ⁅⁅X, Y⁆, Z⁆

end

end Specs.GeoEleven.C06.BiInvariantConnection
