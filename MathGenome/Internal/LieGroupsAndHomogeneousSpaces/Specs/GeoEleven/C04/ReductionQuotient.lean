import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C04.AssociatedBundle
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C04.CosetPrincipal

open Set Topology TopologicalSpace MulOpposite
open scoped ContDiff Manifold

namespace Specs.GeoEleven.ReductionQuotient

open Specs.GeoEleven.BundleCharts

section Orbit

variable {G P : Type*} [Group G] [MulAction Gᵐᵒᵖ P]

/-- The restriction of the given right action to the subgroup. -/
abbrev restrictedAction (H : Subgroup G) : MulAction Hᵐᵒᵖ P :=
  MulAction.compHom P (MonoidHom.op H.subtype)

/-- The orbit quotient for the restricted right action, with the quotient topology. -/
abbrev OrbitQuotient (P : Type*) [MulAction Gᵐᵒᵖ P] (H : Subgroup G) :=
  @MulAction.orbitRel.Quotient Hᵐᵒᵖ P _ (restrictedAction H)

/-- The class of a point of the principal bundle. -/
def orbitMk (H : Subgroup G) (p : P) : OrbitQuotient P H := Quotient.mk _ p

/-- The projection to the base of the principal bundle, descended to the orbit quotient. -/
def orbitBase {B : Type*} (H : Subgroup G) (π : P → B) (over : RightActionOverValue G π) :
    OrbitQuotient P H → B :=
  Quotient.lift π (by
    rintro x y ⟨h, rfl⟩
    exact over y (unop (MonoidHom.op H.subtype h)))

end Orbit

/-- The subgroup orbit quotient and the associated bundle have their quotient
topologies. In the principal trivializations the quotient projection acts
by the left-coset projection on the group coordinate. -/
def reductionQuotientType.{uι} : Prop :=
  ∀ {EB EP EG B P G : Type*}
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
    [NormedAddCommGroup EP] [NormedSpace ℝ EP] [FiniteDimensional ℝ EP]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
    [TopologicalSpace B] [T2Space B] [SecondCountableTopology B] [ChartedSpace EB B]
    [TopologicalSpace P] [T2Space P] [SecondCountableTopology P] [ChartedSpace EP P]
    [TopologicalSpace G] [T2Space G] [SecondCountableTopology G] [ChartedSpace EG G]
    [IsManifold 𝓘(ℝ, EB) ∞ B] [IsManifold 𝓘(ℝ, EP) ∞ P] [IsManifold 𝓘(ℝ, EG) ∞ G]
    [Group G] [LieGroup 𝓘(ℝ, EG) ∞ G] [MulAction Gᵐᵒᵖ P]
    (H : Subgroup G), IsClosed (H : Set G) →
    ∀ (π : P → B) (hp : SmoothPrincipalBundleValue (EB := EB) (EP := EP) (EH := EG) G π)
    {ι : Type uι} (c : ι → PrincipalBundleChart (EB := EB) (EP := EP) (EH := EG) G π),
    (∀ b : B, ∃ i, b ∈ (c i).baseSet) →
    let F := G ⧸ H
    let R := OrbitQuotient P H
    let Q := AssociatedBundle.Total G P F
    let β := orbitBase H π hp.2.2.2.1
    let α : Q → B := AssociatedBundle.base π hp.2.2.2.1
    T2Space R ∧ SecondCountableTopology R ∧ T2Space F ∧ SecondCountableTopology F ∧
    ∃ (A D : Submodule ℝ EG) (cH : ChartedSpace A H) (cF : ChartedSpace D F),
      letI := cH
      letI := cF
      letI := CosetPrincipal.rightMulAction H
      IsManifold 𝓘(ℝ, A) ∞ H ∧ LieGroup 𝓘(ℝ, A) ∞ H ∧
      _root_.GeoEleven.SmoothEmbedding 𝓘(ℝ, A) 𝓘(ℝ, EG) (H.subtype : H → G) ∧
      IsManifold 𝓘(ℝ, D) ∞ F ∧
      SmoothPrincipalBundleValue (EB := D) (EP := EG) (EH := A) H (QuotientGroup.mk : G → F) ∧
      ContMDiffSMul 𝓘(ℝ, EG) 𝓘(ℝ, D) ∞ G F ∧
      ∃ (cQ : ChartedSpace (EB × D) Q) (cR : ChartedSpace (EB × D) R),
        letI := cQ
        letI := cR
        IsManifold 𝓘(ℝ, EB × D) ∞ Q ∧ IsManifold 𝓘(ℝ, EB × D) ∞ R ∧
        ContMDiff 𝓘(ℝ, EB × D) 𝓘(ℝ, EB) ∞ β ∧ Function.Surjective β ∧
        ContMDiff 𝓘(ℝ, EP) 𝓘(ℝ, EB × D) ∞ (orbitMk H : P → R) ∧
        ∃ e : Q ≃ₘ⟮𝓘(ℝ, EB × D), 𝓘(ℝ, EB × D)⟯ R,
          (∀ (p : P) (g : G), e (AssociatedBundle.mk (H := G) p (QuotientGroup.mk g : F)) =
            orbitMk H (op g • p)) ∧
          (∀ p : P, e.symm (orbitMk H p) =
            AssociatedBundle.mk (H := G) p (QuotientGroup.mk (1 : G) : F)) ∧
          (∀ q : Q, β (e q) = α q) ∧
          ∃ d : ι → BundleChart (EB := EB) (EP := EB × D) (EF := D) β F,
            (∀ i, (d i).baseSet = (c i).baseSet) ∧
            ∀ i (p : P), π p ∈ (c i).baseSet →
              (d i).chart (orbitMk H p) =
                (π p, QuotientGroup.mk ((c i).chart p).2)

end Specs.GeoEleven.ReductionQuotient
