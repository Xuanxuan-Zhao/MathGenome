import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.ContinuousFiniteTypes
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.InductionFunctor

namespace Specs.GeoEleven.D03.FrobeniusHom

open _root_.AN06.Groups _root_.AN06.Groups.Haar MeasureTheory
open ComplexActions InducedModel BochnerTranslations

noncomputable section

variable {G V U W Z : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [T2Space G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup U] [InnerProductSpace ℂ U]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [NormedAddCommGroup Z] [InnerProductSpace ℂ Z]
  {H : Subgroup G} {σ : UnitaryRepresentation H W} {τ : UnitaryRepresentation H Z}

/-- The a.e. left-translation law characterizes the action on Hilbert induction. -/
def IsInducedLeft (ρ : UnitaryRepresentation G (inducedSubspace H σ)) : Prop :=
  ∀ g (a : inducedSubspace H σ),
    ((ρ g a).val : G → W) =ᵐ[compactHaar G] fun x => a.val (g⁻¹ * x)

abbrev IndHom (π : UnitaryRepresentation G V)
    (ρ : UnitaryRepresentation G (inducedSubspace H σ)) :=
  Hom (unitaryToRepresentation π) (unitaryToRepresentation ρ)

abbrev ResHom (π : UnitaryRepresentation G V) (σ : UnitaryRepresentation H W) :=
  Hom (restrict (unitaryToRepresentation π) H.subtype) (unitaryToRepresentation σ)

abbrev ReciprocityEquiv (π : UnitaryRepresentation G V)
    (ρ : UnitaryRepresentation G (inducedSubspace H σ)) :=
  IndHom π ρ ≃ₗ[ℂ] ResHom π σ

/-- The orbit coefficient defining the continuous representative of the inverse. -/
def orbitCoefficient (π : UnitaryRepresentation G V) (A : ResHom π σ) (v : V) : C(G, W) :=
  ⟨fun g => A (π g⁻¹ v),
    A.toLinearMap.toContinuousLinearMap.continuous.comp
      ((π.continuous_orbit v).comp continuous_inv)⟩

/-- The forward map evaluates the continuous lift at the identity. The inverse
has the orbit-coefficient representative and is a bounded intertwiner. -/
def IsReciprocity [SecondCountableTopology G] {π : UnitaryRepresentation G V}
    {ρ : UnitaryRepresentation G (inducedSubspace H σ)}
    (e : ReciprocityEquiv π ρ) : Prop :=
  (∀ (T : IndHom π ρ) v (f : C(G, W)),
    continuousToL2 G W f = (T v).val → e T v = f 1) ∧
  (∀ (A : ResHom π σ) v,
    ((e.symm A) v).val = continuousToL2 G W (orbitCoefficient π A v)) ∧
  (∀ A, ∃ T : BoundedIntertwiner (unitaryToRepresentation π) (unitaryToRepresentation ρ),
    ∀ v, T.val v = e.symm A v)

/-- Compact Frobenius reciprocity in the normalized Bochner L² model. -/
def frobeniusReciprocityProp : Prop :=
  ∀ {G V W : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    {H : Subgroup G} (π : UnitaryRepresentation G V) (σ : UnitaryRepresentation H W),
  IsClosed (H : Set G) → ∀ ρ : UnitaryRepresentation G (inducedSubspace H σ),
    IsInducedLeft ρ → ∃ e : ReciprocityEquiv π ρ, IsReciprocity e

/-- Restriction of a morphism on the source is the same linear map. -/
def restrictHom {π₀ : UnitaryRepresentation G U} {π : UnitaryRepresentation G V}
    (d : Hom (unitaryToRepresentation π₀) (unitaryToRepresentation π)) :
    Hom (restrict (unitaryToRepresentation π₀) H.subtype)
      (restrict (unitaryToRepresentation π) H.subtype) :=
  d.toLinearMap.intertwiningMap_of_isIntertwiningMap _ _
    (fun h u => Representation.IntertwiningMap.isIntertwining _ _ d (h : G) u)

/-- Naturality in the source representation. -/
def precompositionProp : Prop :=
  ∀ {G V U W : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [FiniteDimensional ℂ U]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    {H : Subgroup G} {σ : UnitaryRepresentation H W}
    {π₀ : UnitaryRepresentation G U} {π : UnitaryRepresentation G V}
    {ρ : UnitaryRepresentation G (inducedSubspace H σ)}
    (e₀ : ReciprocityEquiv π₀ ρ) (e : ReciprocityEquiv π ρ),
  IsReciprocity e₀ → IsReciprocity e →
    ∀ (d : Hom (unitaryToRepresentation π₀) (unitaryToRepresentation π)) (T : IndHom π ρ),
      e₀ (T.comp d) = (e T).comp (restrictHom d)

/-- Naturality in the inducing representation. The postcomposition on the
left is the bounded induction map on Haar L² classes. -/
def postcompositionProp : Prop :=
  ∀ {G V W Z : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [FiniteDimensional ℂ Z]
    {H : Subgroup G} {σ : UnitaryRepresentation H W} {τ : UnitaryRepresentation H Z}
    {π : UnitaryRepresentation G V}
    {ρ : UnitaryRepresentation G (inducedSubspace H σ)}
    {ρ' : UnitaryRepresentation G (inducedSubspace H τ)}
    (e : ReciprocityEquiv π ρ) (e' : ReciprocityEquiv π ρ'),
  IsInducedLeft ρ → IsInducedLeft ρ' → IsReciprocity e → IsReciprocity e' →
    ∀ (b : Hom (unitaryToRepresentation σ) (unitaryToRepresentation τ)) (T : IndHom π ρ),
      ∃ T' : IndHom π ρ',
        (∀ v, T' v = InductionFunctor.inductionMap b (T v)) ∧
        e' T' = b.comp (e T)

end
end Specs.GeoEleven.D03.FrobeniusHom
