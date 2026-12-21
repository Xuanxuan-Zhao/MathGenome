import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.TwistedRightAction
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict

namespace Specs.GeoEleven.D03.InductionFunctor

open _root_.AN06.Groups _root_.AN06.Groups.Haar MeasureTheory
open InducedModel BochnerTranslations ComplexActions

noncomputable section

section

variable {G E F : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [FiniteDimensional ℂ E]
  {H : Subgroup G} {σ : UnitaryRepresentation H E} {τ : UnitaryRepresentation H F}

local notation "μ" => compactHaar G

/-- Induction on morphisms is bounded postcomposition, restricted to the covariant classes. -/
def inductionMap (b : Hom (unitaryToRepresentation σ) (unitaryToRepresentation τ)) :
    inducedSubspace H σ →L[ℂ] inducedSubspace H τ :=
  (b.toLinearMap.toContinuousLinearMap.compLpL 2 μ).restrict (by
    intro a ha j
    let B := b.toLinearMap.toContinuousLinearMap
    have h := B.coeFn_compLpL a
    have hj := (compactHaar_measurePreserving_mul_right G (j : G)).quasiMeasurePreserving
    filter_upwards [ha j, h, hj.ae_eq_comp h] with x hx h₁ h₂
    change (B.compLpL 2 μ a) (x * (j : G)) = b (a (x * (j : G))) at h₂
    change τ j ((B.compLpL 2 μ a) (x * (j : G))) = (B.compLpL 2 μ a) x
    rw [h₂, h₁]
    exact (Representation.IntertwiningMap.isIntertwining _ _ b j _).symm.trans
      (congrArg b hx))

set_option linter.checkUnivs false in
def inductionMapType := type_of% (@inductionMap)

end

/-- The formula holds for any representative of the input class. -/
def inductionMap_ae : Prop :=
  ∀ {G E F : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ E]
    {H : Subgroup G} {σ : UnitaryRepresentation H E} {τ : UnitaryRepresentation H F}
    (b : Hom (unitaryToRepresentation σ) (unitaryToRepresentation τ)) (a : inducedSubspace H σ) {f : G → E},
      (a.val : G → E) =ᵐ[compactHaar G] f →
        ((inductionMap b a).val : G → F) =ᵐ[compactHaar G] fun x => b (f x)

/-- The representative obtained by ordinary continuous postcomposition. -/
def inductionMap_continuous : Prop :=
  ∀ {G E F : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ E]
    {H : Subgroup G} {σ : UnitaryRepresentation H E} {τ : UnitaryRepresentation H F}
    (b : Hom (unitaryToRepresentation σ) (unitaryToRepresentation τ)) (a : inducedSubspace H σ) (f : C(G, E)),
      continuousToL2 G E f = a.val →
        continuousToL2 G F
          ((⟨b, b.toLinearMap.toContinuousLinearMap.continuous⟩ : C(E, F)).comp f) =
            (inductionMap b a).val

/-- Continuous pointwise covariance is also preserved under postcomposition. -/
def inductionMap_continuous_covariance : Prop :=
  ∀ {G E F : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ E]
    {H : Subgroup G} {σ : UnitaryRepresentation H E} {τ : UnitaryRepresentation H F}
    (b : Hom (unitaryToRepresentation σ) (unitaryToRepresentation τ)) (f : continuousInducedSubspace H σ),
      (⟨b, b.toLinearMap.toContinuousLinearMap.continuous⟩ : C(E, F)).comp f.val ∈
        continuousInducedSubspace H τ

/-- Intertwining for the induced left actions, characterized by their a.e. formula. -/
def inductionMap_intertwines : Prop :=
  ∀ {G E F : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ E]
    {H : Subgroup G} {σ : UnitaryRepresentation H E} {τ : UnitaryRepresentation H F}
    (ρ : UnitaryRepresentation G (inducedSubspace H σ))
      (ρ' : UnitaryRepresentation G (inducedSubspace H τ)),
      (∀ g a, ((ρ g a).val : G → E) =ᵐ[compactHaar G] fun x => a.val (g⁻¹ * x)) →
      (∀ g a, ((ρ' g a).val : G → F) =ᵐ[compactHaar G] fun x => a.val (g⁻¹ * x)) →
      ∀ (b : Hom (unitaryToRepresentation σ) (unitaryToRepresentation τ)) g a, inductionMap b (ρ g a) = ρ' g (inductionMap b a)

def inductionMap_id : Prop :=
  ∀ {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {H : Subgroup G} {σ : UnitaryRepresentation H E},
    inductionMap (σ := σ) (τ := σ) (Representation.IntertwiningMap.id _) =
      ContinuousLinearMap.id ℂ (inducedSubspace H σ)

def inductionMap_comp : Prop :=
  ∀ {G E F D : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ E]
    [NormedAddCommGroup D] [InnerProductSpace ℂ D] [FiniteDimensional ℂ F]
    {H : Subgroup G} {σ : UnitaryRepresentation H E} {τ : UnitaryRepresentation H F}
    {υ : UnitaryRepresentation H D}
    (b : Hom (unitaryToRepresentation σ) (unitaryToRepresentation τ))
    (c : Hom (unitaryToRepresentation τ) (unitaryToRepresentation υ)),
      inductionMap (c.comp b) = (inductionMap c).comp (inductionMap b)

end

end Specs.GeoEleven.D03.InductionFunctor
