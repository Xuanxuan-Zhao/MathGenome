import MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.DeRham.ExactComparison
import MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.DeRham.OrdinaryIntegration
import MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.DeRham.RelativeCochains

/-! The two cochain comparisons at a compact set in Proposition 3.5. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory HomologicalComplex TopologicalSpace
open SmoothManifolds P202.DeRhamComparison
open P202Specs.DeRhamComparison P202Specs.SmoothSingularComparison

universe u

namespace Specs.Top03.DeRham

open _root_.Top03.DeRham
open ExactComparisonSpec Top03Specs.DeRham.RelativeCochains

variable {n m : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]

/-- The integration square for restriction to an open submanifold. -/
def IntegrationSquare (S : Manifold n M) (U : Opens M) : Prop :=
  restrictFormsValue S U ≫ ordinaryIntegrationValue (openManifold S U) =
    ordinaryIntegrationValue S ≫ smoothOpenRestriction S U

/-- Apply ordinary integration in each of the two cone coordinates. -/
def coneIntegration (S : Manifold n M) (U : Opens M) (h : IntegrationSquare S U) :
    relativeCone (restrictFormsValue S U) ⟶ relativeCone (smoothOpenRestriction S U) :=
  relativeConeMap _ _ (ordinaryIntegrationValue S)
    (ordinaryIntegrationValue (openManifold S U)) h

def RelativeIntegrationSquare : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] (S : Manifold n M) (U : Opens M),
    IntegrationSquare S U

def RelativeIntegrationQuasiIso : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] (S : Manifold n M) (K : Compacts M)
    (h : IntegrationSquare S (compactComplementValue S K)),
    QuasiIso (coneIntegration S (compactComplementValue S K) h)

def RelativeComparisonQuasiIso : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] (S : Manifold n M) (K : Compacts M),
    QuasiIso (relativeComparison S (compactComplementValue S K))

section PairMaps

variable (S : Manifold n M) (T : Manifold m N) (U : Opens M) (V : Opens N)
  (f : M → N) (hf : MapData.IsSmoothMap S T f) (hUV : Set.MapsTo f U V)

/-- The restriction square on forms for a smooth map of open pairs. -/
def FormsPairSquare : Prop :=
  restrictFormsValue T V ≫ pullbackFormsValue (openManifold S U) (openManifold T V)
      (mapOnOpen U V f hUV) (mapOnOpen_smooth S T U V f hf hUV) =
    pullbackFormsValue S T f hf ≫ restrictFormsValue S U

def formsConePullback (h : FormsPairSquare S T U V f hf hUV) :
    relativeCone (restrictFormsValue T V) ⟶ relativeCone (restrictFormsValue S U) :=
  relativeConeMap _ _ (pullbackFormsValue S T f hf)
    (pullbackFormsValue (openManifold S U) (openManifold T V)
      (mapOnOpen U V f hUV) (mapOnOpen_smooth S T U V f hf hUV)) h

def smoothConePullback :
    relativeCone (smoothOpenRestriction T V) ⟶ relativeCone (smoothOpenRestriction S U) :=
  relativeConeMap _ _ (smoothCochainMap S T f hf) (smoothPullbackOnOpen S T U V f hf hUV)
    (smoothOpenRestriction_natural S T U V f hf hUV)

end PairMaps

def RelativeConePullbackSquare : Prop :=
  ∀ {n m : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    (S : Manifold n M) (T : Manifold m N) (U : Opens M) (V : Opens N)
    (f : M → N) (hf : MapData.IsSmoothMap S T f) (hUV : Set.MapsTo f U V),
    FormsPairSquare S T U V f hf hUV

/-- Both comparisons commute with the contravariant cochain maps of a smooth map of pairs. -/
def RelativeComparisonsNaturality : Prop :=
  ∀ {n m : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    (S : Manifold n M) (T : Manifold m N) (K : Compacts M) (L : Compacts N)
    (f : M → N) (hf : MapData.IsSmoothMap S T f),
    let U := compactComplementValue S K
    let V := compactComplementValue T L
    ∀ (hUV : Set.MapsTo f U V) (hS : IntegrationSquare S U) (hT : IntegrationSquare T V)
      (h : FormsPairSquare S T U V f hf hUV),
      (formsConePullback S T U V f hf hUV h ≫ coneIntegration S U hS =
        coneIntegration T V hT ≫ smoothConePullback S T U V f hf hUV) ∧
      ((ordinaryPullback S T U V f hf hUV).τ₁ ≫ relativeComparison S U =
        relativeComparison T V ≫ smoothRelativePullback S T U V f hf hUV)

/-- For increasing compacts, the cone transitions fix the absolute complexes and
restrict on the open complements. -/
def RelativeComparisonsNested : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] (S : Manifold n M)
    (K L : Compacts M) (hle : K ≤ L),
    let U := compactComplementValue S K
    let V := compactComplementValue S L
    let hVU : V ≤ U := Set.compl_subset_compl.mpr hle
    let rs := smoothCochainMap (openManifold S V) (openManifold S U)
      (openInclusionMap U V hVU) (openInclusionMap_smooth S U V hVU)
    ∃ (hf : restrictFormsValue S U ≫ restrictBetweenValue S U V hVU =
        𝟙 (formsValue S) ≫ restrictFormsValue S V)
      (hs : smoothOpenRestriction S U ≫ rs =
        𝟙 (smoothCochains S) ≫ smoothOpenRestriction S V),
      (∀ (hU : IntegrationSquare S U) (hV : IntegrationSquare S V),
        relativeConeMap _ _ (𝟙 (formsValue S)) (restrictBetweenValue S U V hVU) hf ≫
          coneIntegration S V hV =
        coneIntegration S U hU ≫ relativeConeMap _ _ (𝟙 (smoothCochains S)) rs hs) ∧
      ((ordinaryPullback S S V U id (_root_.Top03.DeRham.smoothId S) (fun _ hx => hVU hx)).τ₁ ≫
          relativeComparison S V =
        relativeComparison S U ≫
          smoothRelativePullback S S V U id (_root_.Top03.DeRham.smoothId S) (fun _ hx => hVU hx))

end Specs.Top03.DeRham
