import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.DensityPullback
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Integration.DensityIntegral

/-! The unsigned integral in GEO-06 D03.02. All densities are sections of the
shared absolute dual of the top exterior power of the germ tangent space. -/
namespace Specs.Geo06.DensityIntegration

open _root_.SmoothManifolds (ModelKind SmoothManifold)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.MapData
  _root_.SmoothManifolds.TangentBundleData _root_.SmoothManifolds.DensityIntegrationData
open MeasureTheory Set
open scoped Classical BigOperators

universe u v
set_option autoImplicit false
noncomputable section

/-- A real-linear integral, normalized by the unsigned coordinate integral
on every compactly supported section localized in a single chart. -/
def integral_exists_uniqueType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M), ∃! I : CompactDensity S → ℝ, IsDensityIntegral I

/-- Nonnegativity means pointwise nonnegativity on every determinant vector. -/
def integral_nonnegType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M) (I : CompactDensity S → ℝ), IsDensityIntegral I →
    ∀ ρ : CompactDensity S, (∀ p v, 0 ≤ (ρ.field p).val v) → 0 ≤ I ρ

abbrev compact_closureType :=
  _root_.Specs.SmoothManifolds.Integration.DensityIntegral.compact_closureType.{u}

/-- The localized, zero-extended unsigned coefficient is Lebesgue integrable. -/
abbrev coordinate_integrableType :=
  _root_.Specs.SmoothManifolds.Integration.DensityCharts.integrableType.{u}

/-- Both chart evaluations give the same integral on an overlap. -/
abbrev chart_independenceType :=
  _root_.Specs.SmoothManifolds.Integration.DensityCharts.chart_independenceType.{u}

/-- Every finite chart decomposition computes the integral. -/
abbrev finite_localizationType :=
  _root_.Specs.SmoothManifolds.Integration.DensityIntegral.finite_localizationType.{u}

/-- Subordinate partitions can be reduced to a finite sum on the support.
Continuous weights summing to one near that support suffice. -/
abbrev locally_finite_localizationType :=
  _root_.Specs.SmoothManifolds.Integration.DensityIntegral.locally_finite_localizationType.{u,v}

/-- Diffeomorphic pullback is the already defined pullback on density fields.
It belongs to the compactly supported domain and preserves the integral. -/
def diffeomorphismType : Prop :=
  ∀ {n : ℕ} {a b : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    (S : SmoothManifold n a M) (T : SmoothManifold n b N)
    (F : Diffeomorph S.smoothStructure.val T.smoothStructure.val)
    (I : CompactDensity S → ℝ) (J : CompactDensity T → ℝ),
    IsDensityIntegral I → IsDensityIntegral J → ∀ ρ : CompactDensity T,
    ∃ σ : CompactDensity S,
      σ.field = DensityPullback.pullbackValue S T F.toEquiv F.contDiff_toFun ρ.field ∧
        I σ = J ρ

/-- In a positive-dimensional half-space chart, the full coordinate integral
equals the integral over the strict half-space, since the model face is null. -/
def boundary_nullType : Prop :=
  ∀ (n : ℕ), volume (halfSpaceFace (n + 1)) = 0 ∧
    ∀ {M : Type u} [TopologicalSpace M] (S : SmoothManifold (n + 1) .halfSpace M)
      (K : FiberCoordinates S) (c : ModelChart (n + 1) .halfSpace M)
      (hc : c ∈ S.smoothStructure.val) (ρ : CompactDensity S),
      coordinateIntegral K c hc ρ.field =
        ∫ x in {x : Euclidean (n + 1) | 0 < x (Fin.last n)}, coordinateDensity K c hc ρ.field x

/-- In dimension zero compact support is finite, and the integral sums the
density evaluated at the unit of the zeroth exterior power. -/
abbrev zero_finite_sumType :=
  _root_.Specs.SmoothManifolds.Integration.DensityIntegral.zero_finite_sumType.{u}

end

end Specs.Geo06.DensityIntegration
