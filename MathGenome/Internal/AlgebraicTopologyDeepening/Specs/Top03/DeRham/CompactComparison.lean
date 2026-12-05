import MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.DeRham.CompactCochains
import MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.DeRham.OrdinaryIntegration
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.CompactSupportDualityMap

/-! Integration and restriction on compactly supported cochains, and the induced
comparison with the direct limit of relative cohomology. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace
open P202Specs.DeRhamComparison P202.DeRhamComparison
open P202Specs.SmoothSingularComparison
open Top03Specs.DeRham.CompactCochains
open Top03Specs.DeRham.RelativeCochains (RealCochainComplex)

universe u

namespace Specs.Top03.DeRham

open _root_.Top03.DeRham

variable {n : ℕ} {M : Type u} [TopologicalSpace M]

/-- Use the Hausdorff structure supplied by the manifold itself. -/
abbrev smoothCompactUnion (S : Manifold n M) :=
  letI := S.topologicalManifold.hausdorff
  smoothUnion S

abbrev smoothCompactSubmodule (S : Manifold n M) (q : ℤ) :=
  letI := S.topologicalManifold.hausdorff
  smoothUnionModule S q

def SmoothUnionLift {C : RealCochainComplex.{u}} (S : Manifold n M)
    (f : C ⟶ smoothCochains S) : Prop :=
  ∀ q (x : C.X q), f.f q x ∈ smoothCompactSubmodule S q

/-- Restrict the range of an absolute cochain map to the compact support union. -/
def liftToSmoothCompactUnion {C : RealCochainComplex.{u}} (S : Manifold n M)
    (f : C ⟶ smoothCochains S) (h : SmoothUnionLift S f) :
    C ⟶ smoothCompactUnion S where
  f q := ModuleCat.ofHom ((f.f q).hom.codRestrict _ (h q))
  comm' p q _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact congrArg (fun g => g x) (f.comm p q)

abbrev IntegrationHasCompactSupport (S : Manifold n M) :=
  SmoothUnionLift S (compactFormsInclusionValue S ≫ ordinaryIntegrationValue S)

/-- The restriction of ordinary cochains in the compact-support union. -/
def restrictionFromOrdinaryUnion (S : Manifold n M) : ordinaryUnion M ⟶ smoothCochains S where
  f q := ModuleCat.ofHom (((restriction S).f q).hom.comp (ordinaryUnionModule M q).subtype)
  comm' p q _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact congrArg (fun g => g x.val) ((restriction S).comm p q)

abbrev RestrictionPreservesCompactSupport (S : Manifold n M) :=
  SmoothUnionLift S (restrictionFromOrdinaryUnion S)

/-- A compact containing the support of the form is an admissible relative stage
for its integrated cochain. -/
def CompactIntegrationAtSupport : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] (S : Manifold n M)
    (K : Compacts M) (q : ℕ) (x : (compactFormsValue S).X (q : ℤ)),
    let a := (compactFormsInclusionValue S).f (q : ℤ) x
    SmoothManifolds.ModelData.sectionSupport ((formsDegree S q).hom a).val ⊆ (K : Set M) →
      (Top03Specs.DeRham.RelativeCochains.smoothOpenRestriction S (compactComplementValue S K)).f
        (q : ℤ) ((ordinaryIntegrationValue S).f (q : ℤ) a) = 0

def CompactIntegrationSupport : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] (S : Manifold n M),
    IntegrationHasCompactSupport S

def CompactRestrictionSupport : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] (S : Manifold n M),
    RestrictionPreservesCompactSupport S

abbrev CompactIntegrationType :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] (S : Manifold n M),
    IntegrationHasCompactSupport S → (compactFormsValue S ⟶ smoothCompactUnion S)

abbrev CompactRestrictionType :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] (S : Manifold n M),
    RestrictionPreservesCompactSupport S → (ordinaryUnion M ⟶ smoothCompactUnion S)

def compactIntegrationValue : CompactIntegrationType.{u} :=
  fun S h => liftToSmoothCompactUnion S (compactFormsInclusionValue S ≫ ordinaryIntegrationValue S) h

def compactRestrictionValue : CompactRestrictionType.{u} :=
  fun S h => liftToSmoothCompactUnion S (restrictionFromOrdinaryUnion S) h

def CompactIntegrationQuasiIso : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] (S : Manifold n M),
    ∃ h : IntegrationHasCompactSupport S, QuasiIso (compactIntegrationValue S h)

def CompactRestrictionQuasiIso : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] (S : Manifold n M),
    ∃ h : RestrictionPreservesCompactSupport S, QuasiIso (compactRestrictionValue S h)

/-- In each nonnegative degree the cochain is the oriented simplex integral. -/
def CompactIntegrationEvaluation : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] (S : Manifold n M)
    (h : IntegrationHasCompactSupport S) (q : ℕ) (x : (compactFormsValue S).X (q : ℤ))
    (σ : SmoothSimplex S q),
    evaluateSmoothCochain S (((compactIntegrationValue S h).f (q : ℤ)) x).val σ =
      SmoothManifolds.IntegrationCochainData.simplexIntegral S (cotangent S)
        ((formsDegree S q).hom ((compactFormsInclusionValue S).f (q : ℤ) x)).val
        (p104Simplex S σ)

/-- Restriction on the union evaluates the same ordinary cochain on a smooth simplex. -/
def CompactRestrictionEvaluation : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] (S : Manifold n M)
    (h : RestrictionPreservesCompactSupport S) (q : ℕ) (x : (ordinaryUnion M).X (q : ℤ))
    (σ : SmoothSimplex S q),
    evaluateSmoothCochain S (((compactRestrictionValue S h).f (q : ℤ)) x).val σ =
      Top03Specs.DeRham.RelativeCochains.evaluateOrdinary (TopCat.of M) x.val σ.val

/-- Under the canonical union identification, compact restriction on every stage
is the relative restriction to smooth simplices. -/
def CompactRestrictionOnStage : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] (S : Manifold n M)
    (h : RestrictionPreservesCompactSupport S) (K : Compacts M),
    letI := S.topologicalManifold.hausdorff
    P202Specs.CompactSupport.intoUnion ℝ M K ≫ compactRestrictionValue S h =
      Top03Specs.DeRham.RelativeCochains.relativeComparison S (compactComplementValue S K) ≫
        smoothIntoUnion S K

abbrev CompactDeRhamEquivType :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] (S : Manifold n M)
    (hI : IntegrationHasCompactSupport S) (hρ : RestrictionPreservesCompactSupport S)
    (q : ℤ), QuasiIso (compactIntegrationValue S hI) → QuasiIso (compactRestrictionValue S hρ) →
    ((compactFormsValue S).homology q ≃ₗ[ℝ]
      P202Specs.CompactSupport.CompactCohomology ℝ M q)

/-- Invert smooth restriction on cohomology, then invert the canonical comparison
from the direct limit of ordinary relative cohomology to the cohomology of the union. -/
def compactDeRhamEquivValue : CompactDeRhamEquivType.{u} :=
  fun S hI hρ q hIq hρq =>
    letI := hIq
    letI := hρq
    (asIso (homologyMap (compactIntegrationValue S hI) q)).toLinearEquiv.trans
      ((asIso (homologyMap (compactRestrictionValue S hρ) q)).toLinearEquiv.symm.trans
        (P202.CompactSupport.unionEquiv ℝ _ q).symm)

/-- The comparison exists in every integer degree under the manifold hypotheses. -/
def CompactDeRhamComparison : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] (S : Manifold n M),
    ∃ hI : IntegrationHasCompactSupport S, ∃ hρ : RestrictionPreservesCompactSupport S,
      ∃ (hIq : QuasiIso (compactIntegrationValue S hI))
        (hρq : QuasiIso (compactRestrictionValue S hρ)),
        ∀ q, Nonempty { e : (compactFormsValue S).homology q ≃ₗ[ℝ]
            P202Specs.CompactSupport.CompactCohomology ℝ M q //
          e = compactDeRhamEquivValue S hI hρ q hIq hρq }

end Specs.Top03.DeRham
