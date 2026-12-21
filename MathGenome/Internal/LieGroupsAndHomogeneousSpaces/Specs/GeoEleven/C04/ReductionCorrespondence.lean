import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C04.LiftReduction

open Function Set MulOpposite TopologicalSpace
open scoped ContDiff Manifold

namespace Specs.GeoEleven.ReductionCorrespondence

open BundleCharts ReductionQuotient LiftReduction

section Subbundle

variable {G P : Type*} [Group G] [MulAction Gᵐᵒᵖ P]

/-- Closure under the ambient right action of the subgroup. -/
def Invariant (H : Subgroup G) (S : Set P) : Prop :=
  ∀ (p : S) (h : H), op (h : G) • p.val ∈ S

/-- The restriction of the original action to an invariant subset. -/
abbrev subbundleAction {H : Subgroup G} {S : Set P} (hS : Invariant H S) :
    MulAction Hᵐᵒᵖ S where
  smul h p := ⟨op ((unop h : H) : G) • p.val, hS p (unop h)⟩
  one_smul p := Subtype.ext (one_smul Gᵐᵒᵖ p.val)
  mul_smul h k p := Subtype.ext (mul_smul (MonoidHom.op H.subtype h)
    (MonoidHom.op H.subtype k) p.val)

end Subbundle

/-- An embedded principal subbundle with the inherited topology and action whose
extension of structure group is identified with the original bundle by multiplication. -/
def IsReduction {EB EP EG EH B P G : Type*}
    [NormedAddCommGroup EB] [NormedSpace ℝ EB]
    [NormedAddCommGroup EP] [NormedSpace ℝ EP]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG]
    [NormedAddCommGroup EH] [NormedSpace ℝ EH]
    [TopologicalSpace B] [ChartedSpace EB B]
    [TopologicalSpace P] [ChartedSpace EP P]
    [TopologicalSpace G] [ChartedSpace EG G]
    [Group G] [MulAction Gᵐᵒᵖ P]
    (H : Subgroup G) [ChartedSpace EH H] (π : P → B)
    (over : RightActionOverValue G π) (S : Set P) : Prop :=
  ∃ hS : Invariant H S,
    letI := subbundleAction hS
    letI := extensionFiberAction H
    let T := AssociatedBundle.Total H S G
    let ρ : S → B := π ∘ Subtype.val
    let hρ : RightActionOverValue H ρ := fun q h => over q.val h.val
    ∃ cS : ChartedSpace (EB × EH) S,
      letI := cS
      IsManifold 𝓘(ℝ, EB × EH) ∞ S ∧
      _root_.GeoEleven.SmoothEmbedding 𝓘(ℝ, EB × EH) 𝓘(ℝ, EP) (Subtype.val : S → P) ∧
      SmoothPrincipalBundleValue (EB := EB) (EP := EB × EH) (EH := EH) H ρ ∧
      ∃ cT : ChartedSpace (EB × EG) T,
        letI := cT
        IsManifold 𝓘(ℝ, EB × EG) ∞ T ∧
        ContMDiff (𝓘(ℝ, EB × EH).prod 𝓘(ℝ, EG)) 𝓘(ℝ, EB × EG) ∞
          (fun x : S × G => AssociatedBundle.mk (H := H) x.1 x.2) ∧
        (∀ x : T, ∃ W : Opens T, x ∈ W ∧ ∃ l : W → S × G,
          ContMDiff 𝓘(ℝ, EB × EG) (𝓘(ℝ, EB × EH).prod 𝓘(ℝ, EG)) ∞ l ∧
          ∀ y : W, AssociatedBundle.mk (H := H) (l y).1 (l y).2 = y.val) ∧
        ∃ e : T ≃ₘ⟮𝓘(ℝ, EB × EG), 𝓘(ℝ, EP)⟯ P,
          (∀ (q : S) (g : G), e (AssociatedBundle.mk (H := H) q g) = op g • q.val) ∧
          (∀ x : T, π (e x) = AssociatedBundle.base ρ hρ x) ∧
          ∀ (q : S) (g k : G),
            e (AssociatedBundle.mk (H := H) q (g * k)) =
              op k • e (AssociatedBundle.mk (H := H) q g)

/-- For every closed subgroup, quotient sections and embedded reductions correspond
via inverse image in the original total space and taking subgroup orbit classes. -/
def reductionCorrespondenceType : Prop :=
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
    ∀ (π : P → B) (hp : SmoothPrincipalBundleValue (EB := EB) (EP := EP) (EH := EG) G π),
    let F := G ⧸ H
    let Q := AssociatedBundle.Total G P F
    let R := OrbitQuotient P H
    let β := orbitBase H π hp.2.2.2.1
    T2Space R ∧ SecondCountableTopology R ∧
    ∃ (A D : Submodule ℝ EG) (cH : ChartedSpace A H) (cF : ChartedSpace D F)
      (cQ : ChartedSpace (EB × D) Q) (cR : ChartedSpace (EB × D) R),
      letI := cH
      letI := cF
      letI := cQ
      letI := cR
      IsManifold 𝓘(ℝ, A) ∞ H ∧ LieGroup 𝓘(ℝ, A) ∞ H ∧
      _root_.GeoEleven.SmoothEmbedding 𝓘(ℝ, A) 𝓘(ℝ, EG) (H.subtype : H → G) ∧
      IsManifold 𝓘(ℝ, D) ∞ F ∧ IsManifold 𝓘(ℝ, EB × D) ∞ Q ∧
      IsManifold 𝓘(ℝ, EB × D) ∞ R ∧
      ContMDiff 𝓘(ℝ, EB × D) 𝓘(ℝ, EB) ∞ β ∧ Surjective β ∧
      ContMDiff 𝓘(ℝ, EP) 𝓘(ℝ, EB × D) ∞ (orbitMk H : P → R) ∧
      ∃ iso : Q ≃ₘ⟮𝓘(ℝ, EB × D), 𝓘(ℝ, EB × D)⟯ R,
        (∀ (p : P) (g : G),
          iso (AssociatedBundle.mk (H := G) p (QuotientGroup.mk g : F)) =
            orbitMk H (op g • p)) ∧
        (∀ p : P, iso.symm (orbitMk H p) =
          AssociatedBundle.mk (H := G) p (QuotientGroup.mk (1 : G) : F)) ∧
        (∀ x : Q, β (iso x) = AssociatedBundle.base π hp.2.2.2.1 x) ∧
        ∃ e : {s : B → R // SmoothBundleSectionValue (EB := EB) (EP := EB × D) β s} ≃
            {S : Set P // IsReduction (EB := EB) (EP := EP) (EG := EG) (EH := A) H π
              hp.2.2.2.1 S},
          (∀ s, (e s).val = reductionSet H π s.val) ∧
          ∀ S (p : S.val), (e.symm S).val (π p.val) = orbitMk H p.val

end Specs.GeoEleven.ReductionCorrespondence
