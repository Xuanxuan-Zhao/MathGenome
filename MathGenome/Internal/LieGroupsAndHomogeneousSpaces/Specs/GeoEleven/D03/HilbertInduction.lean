import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.SectionCompletion
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.InductionAverage
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.InductionFunctor

open Set MeasureTheory Topology Function
open scoped Manifold ContDiff

namespace Specs.GeoEleven.D03.HilbertInduction

open _root_.AN06.Groups _root_.AN06.Groups.Haar
open AssociatedBundle EquivariantBundles HomogeneousHermitian
open BundleSectionSpace SectionCompletion InducedModel BochnerTranslations

noncomputable section

/-- The continuous section and continuous covariant function describe the same vector
in each associated fiber. This formulation uses the actual quotient. -/
def Matches {G W : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] {H : Subgroup G}
    (σ : UnitaryRepresentation H W) :
    letI := CosetPrincipal.rightMulAction H
    letI := unitaryAction σ
    ∀ (β : Total H G W → G ⧸ H), (∀ b, Fiber β b) → (G → W) → Prop :=
  letI := CosetPrincipal.rightMulAction H
  letI := unitaryAction σ
  fun _ s f => ∀ g, (s (proj H g)).val = mk (H := H) g (f g)

local instance (priority := 10000) {X : Type*} [TopologicalSpace X] : MeasurableSpace X :=
  borel X
local instance (priority := 10000) {X : Type*} [TopologicalSpace X] : BorelSpace X := ⟨rfl⟩

section Models

variable {G W : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [SecondCountableTopology G] [CompactSpace G]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] {H : Subgroup G}
  (σ : UnitaryRepresentation H W)

variable {β : @Total H G W inferInstance (CosetPrincipal.rightMulAction H)
    (unitaryAction σ) → G ⧸ H}
  [∀ b, AddCommGroup (Fiber β b)] [∀ b, Module ℂ (Fiber β b)]
  {m : ∀ b, Fiber β b → Fiber β b → ℂ} {I ι : Type*} [Fintype ι]
  {C : Atlas W m I} (P : Partition C ι)

/-- An identification together with its geometric normalization on the dense
subspace, for any chosen chart realization of the section space. -/
structure SectionModel where
  embed : continuousSections C →ₗ[ℂ] L2 C ((compactHaar G).map (proj H)) P
  toInduced : L2 C ((compactHaar G).map (proj H)) P ≃ₗᵢ[ℂ] inducedSubspace H σ
  continuousEquiv : continuousInducedSubspace H σ ≃ₗ[ℂ] continuousSections C
  dense : DenseRange embed
  represents : ∀ s, Represents (embed s) s.val
  matches_function : ∀ f, Matches σ β (continuousEquiv f).val f.val
  class_eq : ∀ f, (toInduced (embed (continuousEquiv f))).val = continuousToL2 G W f.val

open ComplexActions in
/-- Coefficient morphisms act by the usual bounded maps on the two completions.
On continuous sections the map is the bundle map [g,w] ↦ [g,b w]. -/
def naturalityStatement
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ W]
    (τ : UnitaryRepresentation H V)
    {β' : @Total H G V inferInstance (CosetPrincipal.rightMulAction H) (unitaryAction τ) → G ⧸ H}
    [∀ b, AddCommGroup (Fiber β' b)] [∀ b, Module ℂ (Fiber β' b)]
    {m' : ∀ b, Fiber β' b → Fiber β' b → ℂ} {I' ι' : Type*} [Fintype ι']
    {C' : Atlas V m' I'} (P' : Partition C' ι') : Prop :=
  ∀ (S : SectionModel σ P) (S' : SectionModel τ P')
    (b : Hom (unitaryToRepresentation σ) (unitaryToRepresentation τ)),
    ∃ B : L2 C ((compactHaar G).map (proj H)) P →L[ℂ]
        L2 C' ((compactHaar G).map (proj H)) P',
      (∀ x, S'.toInduced (B x) = InductionFunctor.inductionMap b (S.toInduced x)) ∧
      ∀ f, ∃ t : continuousSections C', B (S.embed (S.continuousEquiv f)) = S'.embed t ∧
        Matches τ β' t.val (fun g => b (f.val g))

/-- Left translation acts geometrically on the continuous sections and
extends to a strongly continuous unitary action on the measurable model. -/
def translationStatement : Prop :=
  ∀ [CompleteSpace W] (S : SectionModel σ P),
    ∃ (ρ : UnitaryRepresentation G (inducedSubspace H σ))
      (ρS : UnitaryRepresentation G (L2 C ((compactHaar G).map (proj H)) P)),
      (∀ a x, ((ρ a x).val : G → W) =ᵐ[compactHaar G] fun g => x.val (a⁻¹ * g)) ∧
      (∀ a x, S.toInduced (ρS a x) = ρ a (S.toInduced x)) ∧
      ∀ a f, ∃ t : continuousSections C,
        ρS a (S.embed (S.continuousEquiv f)) = S.embed t ∧
        Matches σ β t.val (fun g => f.val (a⁻¹ * g))

end Models

/-- Naturality under a bounded map induced by an intertwiner of coefficient spaces. -/
def naturalityType : Prop :=
  ∀ {G W V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [SecondCountableTopology G] [CompactSpace G]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] {H : Subgroup G}
    (σ : UnitaryRepresentation H W) (τ : UnitaryRepresentation H V)
    {β : @Total H G W inferInstance (CosetPrincipal.rightMulAction H) (unitaryAction σ) → G ⧸ H}
    {β' : @Total H G V inferInstance (CosetPrincipal.rightMulAction H) (unitaryAction τ) → G ⧸ H}
    [∀ b, AddCommGroup (Fiber β b)] [∀ b, Module ℂ (Fiber β b)]
    [∀ b, AddCommGroup (Fiber β' b)] [∀ b, Module ℂ (Fiber β' b)]
    {m : ∀ b, Fiber β b → Fiber β b → ℂ} {m' : ∀ b, Fiber β' b → Fiber β' b → ℂ}
    {I ι I' ι' : Type*} [Fintype ι] [Fintype ι']
    {C : Atlas W m I} {C' : Atlas V m' I'} (P : Partition C ι) (P' : Partition C' ι'),
      naturalityStatement σ P τ P'

/-- Equivariance for the strongly continuous left actions. -/
def translationType : Prop :=
  ∀ {G W : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [SecondCountableTopology G] [CompactSpace G]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] {H : Subgroup G}
    (σ : UnitaryRepresentation H W)
    {β : @Total H G W inferInstance (CosetPrincipal.rightMulAction H) (unitaryAction σ) → G ⧸ H}
    [∀ b, AddCommGroup (Fiber β b)] [∀ b, Module ℂ (Fiber β b)]
    {m : ∀ b, Fiber β b → Fiber β b → ℂ} {I ι : Type*} [Fintype ι]
    {C : Atlas W m I} (P : Partition C ι), translationStatement σ P

/-- The canonical identification of the measurable section model with normalized
Hilbert induction, characterized on the dense space of continuous sections. -/
def hilbertInductionType : Prop :=
  ∀ {D G W : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G] [CompactSpace G]
    [ChartedSpace D G] [IsManifold 𝓘(ℝ, D) ∞ G] [LieGroup 𝓘(ℝ, D) ∞ G]
    (H : Subgroup G), IsClosed (H : Set G) →
    ∀ [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
      (σ : UnitaryRepresentation H W),
    letI := topologicalGroup_of_lieGroup (G := G) 𝓘(ℝ, D) ∞
    letI := CosetPrincipal.rightMulAction H
    letI := unitaryAction σ
    let ν := (compactHaar G).map (proj H)
    letI : SecondCountableTopology W :=
      (stdOrthonormalBasis ℂ W).repr.toHomeomorph.secondCountableTopology
    letI : CompleteSpace W := FiniteDimensional.complete ℂ W
    ∃ (hover : BundleCharts.RightActionOverValue H (proj H)),
      let β : Total H G W → G ⧸ H := base (proj H) hover
      ∃ A : ∀ b, AddCommGroup (Fiber β b),
      letI := A
      ∃ M : ∀ b, Module ℂ (Fiber β b),
      letI := M
      ∃ (m : ∀ b, Fiber β b → Fiber β b → ℂ) (C : Atlas W m (LocalLift H)),
        (∀ i, ∃ h : (C.chart i).domain = i.domain,
          ∀ (b : (C.chart i).domain) (w : W),
            (((C.chart i).coord b).symm w).val =
              mk (H := H) (i.lift ⟨b, h ▸ b.property⟩) w) ∧
        IsProbabilityMeasure ν ∧
        ∃ (n : ℕ) (P : Partition C (Fin n)),
          chartTestType C ν P ∧ sectionSpaceType C ν P ∧
          ∃ S : SectionModel σ P,
            ∀ e' : L2 C ν P ≃ₗᵢ[ℂ] inducedSubspace H σ,
              (∀ f, (e' (S.embed (S.continuousEquiv f))).val = continuousToL2 G W f.val) →
                e' = S.toInduced

/-- The analytic model also applies to infinite-dimensional Hilbert coefficients. -/
def analyticModelType : Prop :=
  ∀ {G W : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [SecondCountableTopology G] [CompactSpace G]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    (H : Subgroup G) (σ : UnitaryRepresentation H W) (hH : IsClosed (H : Set G)),
    letI : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
    ∃ (U : UnitaryRepresentation H (HaarL2 G W))
      (ρ : UnitaryRepresentation G (inducedSubspace H σ)),
      (∀ h (x : HaarL2 G W), (U h x : G → W) =ᵐ[compactHaar G]
        fun g => σ h (x (g * (h : G)))) ∧
      (∀ x : HaarL2 G W, x ∈ inducedSubspace H σ ↔ ∀ h, U h x = x) ∧
      (∀ a (x : inducedSubspace H σ), ((ρ a x).val : G → W) =ᵐ[compactHaar G]
        fun g => x.val (a⁻¹ * g)) ∧
      CompleteSpace (inducedSubspace H σ) ∧
      (∀ f : C(G, W), InductionAverage.continuousToL2_mem_inducedSubspace σ f) ∧
      (∀ f : C(G, W), InductionAverage.inducedProjection_continuousToL2 σ hH f) ∧
      InductionAverage.continuousInducedToL2_properties σ hH


/-- The unitary trivial action on the one-dimensional coefficient space. -/
def trivial {H : Type*} [Group H] [TopologicalSpace H] : UnitaryRepresentation H ℂ :=
  ⟨1, fun _ => continuous_const⟩

/-- Pullback by the coset projection identifies scalar quotient L² with the
trivial-coefficient induced space and intertwines the quotient action. -/
def trivialInductionType : Prop :=
  ∀ {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [SecondCountableTopology G] [CompactSpace G]
    (H : Subgroup G), IsClosed (H : Set G) →
    let ν := (compactHaar G).map (proj H)
    ∃ (e : Lp ℂ 2 ν ≃ₗᵢ[ℂ] inducedSubspace H trivial)
      (ρ : UnitaryRepresentation G (inducedSubspace H trivial))
      (quotientAction : UnitaryRepresentation G (Lp ℂ 2 ν)),
      (∀ x, ((e x).val : G → ℂ) =ᵐ[compactHaar G] x ∘ proj H) ∧
      (∀ a x, ((ρ a x).val : G → ℂ) =ᵐ[compactHaar G] fun g => x.val (a⁻¹ * g)) ∧
      (∀ a x, (quotientAction a x : G ⧸ H → ℂ) =ᵐ[ν] fun b => x (a⁻¹ • b)) ∧
      ∀ a x, e (quotientAction a x) = ρ a (e x)

end

end Specs.GeoEleven.D03.HilbertInduction
