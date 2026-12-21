import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.GenomeMetrics
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.GenomeAffine
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Geodesics

open scoped ContDiff Manifold
open SmoothManifolds.ModelData SmoothManifolds.AtlasData
open _root_.GeoEleven _root_.GeoEleven.GenomeAtlas _root_.GeoEleven.GenomeTangent
open Specs.GeoEleven.AffineDefs Specs.GeoEleven.GenomeMetrics
open P202.ConnectionData P202.TorsionMetricData

namespace Specs.GeoEleven.LeviCivitaBasic

section
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [FiniteDimensional ℝ E]

local notation "I" => 𝓘(ℝ, E)
local notation "V" => SmoothVectorFieldValue (M := M) I
local notation "Conn" => AffineConnectionValue (M := M) I
local notation "Metric" => RiemannianMetricData (M := M) I

/-- Vanishing torsion and the metric product rule on all smooth fields. -/
def IsLeviCivitaValue (g : Metric) (C : Conn) : Prop :=
  (∀ X Y : V, affineTorsionValue C X Y = 0) ∧
  ∀ (X Y Z : V) (p : M),
    (show ℝ from mfderiv I 𝓘(ℝ) (fun q => g.inner q (Y q) (Z q)) p (X p)) =
      g.inner p (C.cov X Y p) (Z p) + g.inner p (Y p) (C.cov X Z p)

set_option linter.checkUnivs false in
def IsLeviCivitaType := type_of% @IsLeviCivitaValue

end

def existsUniqueType : Prop :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [FiniteDimensional ℝ E],
    ∀ (g : RiemannianMetricData (M := M) 𝓘(ℝ, E)), ∃! C : AffineConnectionValue (M := M) 𝓘(ℝ, E), IsLeviCivitaValue g C

/-- The Koszul formula for the metric, the intrinsic field bracket and manifold derivative. -/
def koszulFormulaType : Prop :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [FiniteDimensional ℝ E],
    ∀ (g : RiemannianMetricData (M := M) 𝓘(ℝ, E)) (C : AffineConnectionValue (M := M) 𝓘(ℝ, E)), IsLeviCivitaValue g C →
      ∀ (X Y Z : SmoothVectorFieldValue (M := M) 𝓘(ℝ, E)) (p : M),
        2 * g.inner p (C.cov X Y p) (Z p) =
          (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ) (fun q => g.inner q (Y q) (Z q)) p (X p)) +
          (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ) (fun q => g.inner q (Z q) (X q)) p (Y p)) -
          (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ) (fun q => g.inner q (X q) (Y q)) p (Z p)) -
          g.inner p (X p) (smoothFieldBracketValue Y Z p) +
          g.inner p (Y p) (smoothFieldBracketValue Z X p) +
          g.inner p (Z p) (smoothFieldBracketValue X Y p)

/-- The correspondence induces the canonical Geo0702 choice on every matching atlas. -/
def canonicalComparisonType : Prop :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [FiniteDimensional ℝ E],
    ∀ {n : ℕ} (a : E ≃L[ℝ] Euclidean n) (S : SmoothManifold n .euclidean M),
      Matches a S →
      ∃ (L : FiberComparison E S) (F : SmoothVectorFieldValue (M := M) 𝓘(ℝ, E) ≃ₗ[ℝ] Field S)
        (D : AffineConnectionValue (M := M) 𝓘(ℝ, E) ≃ Connection (tangentBundle S))
        (e : RiemannianMetricData (M := M) 𝓘(ℝ, E) ≃ P202.MetricData.RiemannianMetric S),
        (∀ p, Evaluates p (L p)) ∧
        (∀ X p, (F X).val p = L p (X p)) ∧
        (∀ C X Y, F (C.cov X Y) = (D C).cov (F X) (F Y)) ∧
        (∀ g, PairingsAgree L g (e g)) ∧
        ∀ g C, IsLeviCivitaValue g C ↔
          D C = Specs.Geo0702.Core.Geodesics.leviCivitaConnectionValue (e g)

end Specs.GeoEleven.LeviCivitaBasic
