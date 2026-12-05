import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.CornerStokes
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.DeRhamComplex
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.SmoothSingularChains
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Comparison.IntegrationCochain

/-! C05.08, integration on ordered smooth singular simplices. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

namespace Specs.Geo06.IntegrationCochainMap

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.MapData
  _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.BundleOperationsData
  _root_.SmoothManifolds.ExteriorData _root_.SmoothManifolds.DeRhamData
  _root_.SmoothManifolds.CornerData _root_.SmoothManifolds.CornerOrientationData
  _root_.SmoothManifolds.CornerStokesData _root_.SmoothManifolds.AmbientSimplexData
  _root_.SmoothManifolds.OrientationData _root_.SmoothManifolds.IntegrationCochainData
  _root_.SmoothManifolds.SimplexPullbackIntegral
open _root_.SmoothManifolds.SmoothSingularData hiding Simplex
open Set MeasureTheory
open Specs.Geo06.DeRhamComplex (CanonicalCalculus Pullback)

universe u

/-- The union of proper faces is null in the ambient affine coordinates. -/
def simplex_boundary_nullType : Prop :=
  ∀ q : ℕ, volume (simplexSet q \ interior (simplexSet q)) = 0

/-- In every generating simplex chart the form is the actual alternating
pullback, transported by the derivative of the inverse affine chart.
Its corner integral is the affine coefficient integral, also over the interior. -/
def simplex_integral_agreementType : Prop :=
  ∀ {n q : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {C : CotangentBundle S}
    (B : FormBundle C q) (ω : Field S q), IsForm B ω →
    ∀ (σ : SingularSimplex S q) (R : CornerManifold q (Simplex q))
      (c : Fin (q+1) → CornerChart q (Simplex q)) (h : IsSimplexChartFamily R c)
      (o : CornerOrientation R),
      (∀ j (p : (c j).2.source), signValue (o.sign (c j) (h.mem_atlas j) p) = (-1 : ℝ)^j.val) →
      ∃ η : CompactTopForm R,
        (∀ j (p : (c j).2.source), η.form.field (c j) (h.mem_atlas j) p =
          (coordinatePullback (C := C) ω σ p.val.val).compContinuousLinearMap
            (fderiv ℝ (simplexRestoreBarycentric j) ((c j).2 p.val).val)) ∧
        CornerIntegration.integralValue o η = simplexIntegral S C ω σ ∧
        simplexIntegral S C ω σ =
          ∫ x in interior (simplexSet q), ambientPullbackCoefficient S C ω σ x

abbrev zero_normalizationType :=
  _root_.Specs.SmoothManifolds.Comparison.IntegrationCochain.zero_normalizationType.{u}

abbrev simplex_stokesType :=
  _root_.Specs.SmoothManifolds.Comparison.IntegrationCochain.simplex_stokesType.{u}

/-- The map on the full canonical de Rham complex and its induced maps on
the original quotients, including the quotient in degree zero. -/
def integration_cohomology_existsType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {C : CotangentBundle S} {B : ∀ k, FormBundle C k}
    (K : CanonicalCalculus C B), ∃ I : IntegrationMap S K.val,
      ∃! F : ∀ q, K.val.Cohomology q →ₗ[ℝ] _root_.SmoothManifolds.SmoothSingularData.Cohomology S q,
        IsInduced S I F

/-- Pullback of forms and pullback by postcomposition of chains give the
same cochain, for every smooth map and in every degree. -/
def cochain_naturalityType : Prop :=
  ∀ {n m : ℕ} {a b : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n a M} {T : SmoothManifold m b N}
    {C : CotangentBundle S} {A : CotangentBundle T}
    {B : ∀ k, FormBundle C k} {E : ∀ k, FormBundle A k}
    {K : CanonicalCalculus C B} {J : CanonicalCalculus A E}
    (I : IntegrationMap S K.val) (H : IntegrationMap T J.val)
    {f : M → N} {hf : IsSmoothMap S T f} (P : Pullback K.val J.val f hf)
    (q : ℕ) (ω : J.val.forms q),
    I.map q (P.forms q ω) = cochainMap S T f q (H.map q ω)

abbrev singular_pullback_existsType :=
  _root_.Specs.SmoothManifolds.Comparison.IntegrationCochain.singular_pullback_existsType.{u}

/-- The square commutes for the maps induced on the two original quotients. -/
def cohomology_naturalityType : Prop :=
  ∀ {n m : ℕ} {a b : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n a M} {T : SmoothManifold m b N}
    {C : CotangentBundle S} {A : CotangentBundle T}
    {B : ∀ k, FormBundle C k} {E : ∀ k, FormBundle A k}
    {K : CanonicalCalculus C B} {J : CanonicalCalculus A E}
    (I : IntegrationMap S K.val) (H : IntegrationMap T J.val)
    (F : ∀ q, K.val.Cohomology q →ₗ[ℝ] _root_.SmoothManifolds.SmoothSingularData.Cohomology S q)
    (G : ∀ q, J.val.Cohomology q →ₗ[ℝ] _root_.SmoothManifolds.SmoothSingularData.Cohomology T q),
    IsInduced S I F → IsInduced T H G →
    ∀ {f : M → N} {hf : IsSmoothMap S T f} (P : Pullback K.val J.val f hf)
      (Q : ∀ q, _root_.SmoothManifolds.SmoothSingularData.Cohomology T q →ₗ[ℝ] _root_.SmoothManifolds.SmoothSingularData.Cohomology S q),
      IsSingularCohomologyPullback S T f Q →
      ∀ q (x : J.val.Cohomology q), F q (Pullback.cohomologyValue P q x) = Q q (G q x)

/-- Every smooth map has the two genuine pullbacks, with both naturality
identities for the integration maps and their induced maps. -/
def natural_pullbacksType : Prop :=
  ∀ {n m : ℕ} {a b : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n a M} {T : SmoothManifold m b N}
    {C : CotangentBundle S} {A : CotangentBundle T}
    {B : ∀ k, FormBundle C k} {E : ∀ k, FormBundle A k}
    {K : CanonicalCalculus C B} {J : CanonicalCalculus A E}
    (I : IntegrationMap S K.val) (H : IntegrationMap T J.val)
    (F : ∀ q, K.val.Cohomology q →ₗ[ℝ] _root_.SmoothManifolds.SmoothSingularData.Cohomology S q)
    (G : ∀ q, J.val.Cohomology q →ₗ[ℝ] _root_.SmoothManifolds.SmoothSingularData.Cohomology T q),
    IsInduced S I F → IsInduced T H G →
    ∀ (f : M → N) (hf : IsSmoothMap S T f),
      ∃ (P : Pullback K.val J.val f hf)
        (Q : ∀ q, _root_.SmoothManifolds.SmoothSingularData.Cohomology T q →ₗ[ℝ]
          _root_.SmoothManifolds.SmoothSingularData.Cohomology S q),
        IsSingularCohomologyPullback S T f Q ∧
        (∀ q (ω : J.val.forms q), I.map q (P.forms q ω) = cochainMap S T f q (H.map q ω)) ∧
        ∀ q (x : J.val.Cohomology q), F q (Pullback.cohomologyValue P q x) = Q q (G q x)

end Specs.Geo06.IntegrationCochainMap
