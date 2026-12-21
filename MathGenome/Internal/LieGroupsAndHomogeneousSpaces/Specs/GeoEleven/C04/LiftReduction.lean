import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C04.ReductionQuotient

open Function Set MulOpposite
open scoped ContDiff Manifold

namespace Specs.GeoEleven.LiftReduction

open BundleCharts ReductionQuotient

/-- The full inverse image in the original total space, with its subspace topology. -/
def reductionSet {G P B : Type*} [Group G] [MulAction Gᵐᵒᵖ P]
    (H : Subgroup G) (π : P → B) (s : B → OrbitQuotient P H) : Set P :=
  {p | orbitMk H p = s (π p)}

theorem orbitMk_smul {G P : Type*} [Group G] [MulAction Gᵐᵒᵖ P]
    {H : Subgroup G} (h : H) (p : P) :
    orbitMk H (op (h : G) • p) = orbitMk H p :=
  Quotient.sound ⟨op h, rfl⟩

/-- Restriction of the ambient right action to the inverse image. -/
abbrev reductionAction {G P B : Type*} [Group G] [MulAction Gᵐᵒᵖ P]
    {H : Subgroup G} {π : P → B} (hover : RightActionOverValue G π)
    (s : B → OrbitQuotient P H) : MulAction Hᵐᵒᵖ (reductionSet H π s) where
  smul h p := ⟨op ((unop h : H) : G) • p, by
    change orbitMk H (op ((unop h : H) : G) • p.val) = s (π (op ((unop h : H) : G) • p.val))
    rw [orbitMk_smul, hover]
    exact p.property⟩
  one_smul p := Subtype.ext (one_smul Gᵐᵒᵖ p.val)
  mul_smul h k p := Subtype.ext (mul_smul (MonoidHom.op H.subtype h)
    (MonoidHom.op H.subtype k) p.val)

/-- The subgroup acts on the left of G by multiplication for extension of structure group. -/
abbrev extensionFiberAction {G : Type*} [Group G] (H : Subgroup G) : MulAction H G where
  smul h g := (h : G) * g
  one_smul g := one_mul g
  mul_smul h k g := mul_assoc (h : G) (k : G) g

/-- The embedded reduction and its canonical smooth extension by multiplication. -/
def ReductionConclusion {EB EP EG EH B P G : Type*}
    [NormedAddCommGroup EB] [NormedSpace ℝ EB]
    [NormedAddCommGroup EP] [NormedSpace ℝ EP]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG]
    [NormedAddCommGroup EH] [NormedSpace ℝ EH]
    [TopologicalSpace B] [ChartedSpace EB B]
    [TopologicalSpace P] [ChartedSpace EP P]
    [TopologicalSpace G] [ChartedSpace EG G]
    [Group G] [MulAction Gᵐᵒᵖ P]
    (H : Subgroup G) [ChartedSpace EH H] (π : P → B)
    (hp : SmoothPrincipalBundleValue (EB := EB) (EP := EP) (EH := EG) G π)
    (s : B → OrbitQuotient P H) : Prop :=
  let Q := reductionSet H π s
  letI := reductionAction hp.2.2.2.1 s
  letI := extensionFiberAction H
  let T := AssociatedBundle.Total H Q G
  let ρ : Q → B := π ∘ Subtype.val
  let hover : RightActionOverValue H ρ := fun q h => hp.2.2.2.1 q.val h.val
  ∃ (cQ : ChartedSpace (EB × EH) Q),
    letI := cQ
    IsManifold 𝓘(ℝ, EB × EH) ∞ Q ∧
    _root_.GeoEleven.SmoothEmbedding 𝓘(ℝ, EB × EH) 𝓘(ℝ, EP) (Subtype.val : Q → P) ∧
    SmoothPrincipalBundleValue (EB := EB) (EP := EB × EH) (EH := EH) H ρ ∧
    ∃ (cT : ChartedSpace (EB × EG) T),
      letI := cT
      IsManifold 𝓘(ℝ, EB × EG) ∞ T ∧
      ContMDiff (𝓘(ℝ, EB × EH).prod 𝓘(ℝ, EG)) 𝓘(ℝ, EB × EG) ∞
        (fun x : Q × G => AssociatedBundle.mk (H := H) x.1 x.2) ∧
      (∀ x : T, ∃ W : TopologicalSpace.Opens T, x ∈ W ∧ ∃ l : W → Q × G,
        ContMDiff 𝓘(ℝ, EB × EG) (𝓘(ℝ, EB × EH).prod 𝓘(ℝ, EG)) ∞ l ∧
        ∀ y : W, AssociatedBundle.mk (H := H) (l y).1 (l y).2 = y.val) ∧
      ∃ e : T ≃ₘ⟮𝓘(ℝ, EB × EG), 𝓘(ℝ, EP)⟯ P,
        (∀ (q : Q) (g : G), e (AssociatedBundle.mk (H := H) q g) = op g • q.val) ∧
        (∀ x : T, π (e x) = AssociatedBundle.base ρ hover x) ∧
        ∀ (q : Q) (g k : G),
          e (AssociatedBundle.mk (H := H) q (g * k)) =
            op k • e (AssociatedBundle.mk (H := H) q g)

/-- Lift every smooth quotient section in the compatible quotient structures supplied by
the reduction quotient theorem. The resulting manifold has the subtype topology, and the
extension uses the quotient topology on the associated bundle. -/
def liftReductionType.{uι} : Prop :=
  ∀ {EB EP EG B P G : Type*}
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
    [NormedAddCommGroup EP] [NormedSpace ℝ EP] [FiniteDimensional ℝ EP]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
    [TopologicalSpace B] [T2Space B] [SecondCountableTopology B] [ChartedSpace EB B]
    [TopologicalSpace P] [T2Space P] [SecondCountableTopology P] [ChartedSpace EP P]
    [TopologicalSpace G] [T2Space G] [SecondCountableTopology G] [ChartedSpace EG G]
    [IsManifold 𝓘(ℝ, EB) ∞ B] [IsManifold 𝓘(ℝ, EP) ∞ P] [IsManifold 𝓘(ℝ, EG) ∞ G]
    [Group G] [LieGroup 𝓘(ℝ, EG) ∞ G] [MulAction Gᵐᵒᵖ P]
    (H : Subgroup G) (π : P → B)
    (hp : SmoothPrincipalBundleValue (EB := EB) (EP := EP) (EH := EG) G π),
    let F := G ⧸ H
    let R := OrbitQuotient P H
    let β := orbitBase H π hp.2.2.2.1
    ∀ (A D : Submodule ℝ EG) [ChartedSpace A H] [ChartedSpace D F]
      [ChartedSpace (EB × D) R] [IsManifold 𝓘(ℝ, A) ∞ H] [LieGroup 𝓘(ℝ, A) ∞ H],
    letI := CosetPrincipal.rightMulAction H
    _root_.GeoEleven.SmoothEmbedding 𝓘(ℝ, A) 𝓘(ℝ, EG) (H.subtype : H → G) →
    SmoothPrincipalBundleValue (EB := D) (EP := EG) (EH := A) H (QuotientGroup.mk : G → F) →
    ∀ {ι : Type uι} (c : ι → PrincipalBundleChart (EB := EB) (EP := EP) (EH := EG) G π),
      (∀ b : B, ∃ i, b ∈ (c i).baseSet) →
    ∀ (d : ι → BundleChart (EB := EB) (EP := EB × D) (EF := D) β F),
      (∀ i, (d i).baseSet = (c i).baseSet) →
      (∀ i (p : P), π p ∈ (c i).baseSet →
        (d i).chart (orbitMk H p) = (π p, QuotientGroup.mk ((c i).chart p).2)) →
    ∀ (s : B → R), SmoothBundleSectionValue (EB := EB) (EP := EB × D) β s →
    ReductionConclusion (EH := A) H π hp s

/-- The lifting statement for every closed subgroup, using the smooth quotient
realization and its compatible local coordinates. -/
def closedSubgroupReductionType.{uι} : Prop :=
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
    let β := orbitBase H π hp.2.2.2.1
    T2Space R ∧ SecondCountableTopology R ∧
    ∃ (A D : Submodule ℝ EG) (cH : ChartedSpace A H) (cF : ChartedSpace D F)
      (cR : ChartedSpace (EB × D) R),
      letI := cH
      letI := cF
      letI := cR
      IsManifold 𝓘(ℝ, A) ∞ H ∧ LieGroup 𝓘(ℝ, A) ∞ H ∧
      _root_.GeoEleven.SmoothEmbedding 𝓘(ℝ, A) 𝓘(ℝ, EG) (H.subtype : H → G) ∧
      IsManifold 𝓘(ℝ, D) ∞ F ∧ IsManifold 𝓘(ℝ, EB × D) ∞ R ∧
      ContMDiff 𝓘(ℝ, EB × D) 𝓘(ℝ, EB) ∞ β ∧ Function.Surjective β ∧
      ContMDiff 𝓘(ℝ, EP) 𝓘(ℝ, EB × D) ∞ (orbitMk H : P → R) ∧
      ∃ d : ι → BundleChart (EB := EB) (EP := EB × D) (EF := D) β F,
        (∀ i, (d i).baseSet = (c i).baseSet) ∧
        (∀ i (p : P), π p ∈ (c i).baseSet →
          (d i).chart (orbitMk H p) = (π p, QuotientGroup.mk ((c i).chart p).2)) ∧
        ∀ s : B → R, SmoothBundleSectionValue (EB := EB) (EP := EB × D) β s →
          ReductionConclusion (EH := A) H π hp s

end Specs.GeoEleven.LiftReduction
