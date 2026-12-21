import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.MarkedQuotients
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.VectorGroup
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.CirclePeriod
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.NilpotentBCH

open scoped ContDiff Manifold

namespace Specs.GeoEleven.IntegrationExamples

open MarkedIntegration MarkedQuotients
open Module


/-- The simply connected model is uniquely isomorphic to every simply connected
integration with the same marking algebra. -/
def IsSimplyConnectedIntegration.{e, g, a, f, h} {E : Type e} {G : Type g} {A : Type a}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [LieRing A] [LieAlgebra ℝ A] [FiniteDimensional ℝ A]
    (m : LieGroupMarkingValue E G A) : Prop :=
  SimplyConnectedSpace G ∧
  ∀ {F : Type f} {H : Type h} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [Group H] [TopologicalSpace H] [T2Space H] [SecondCountableTopology H]
    [ChartedSpace F H] [IsManifold 𝓘(ℝ, F) ∞ H] [LieGroup 𝓘(ℝ, F) ∞ H]
    [SimplyConnectedSpace H] (mH : LieGroupMarkingValue F H A),
    ∃! _ : MarkedGroupIsoValue m mH, True

/-- The subgroup is the integral span of a real basis of its real span. -/
def LatticeInSpan {A : Type*} [AddCommGroup A] [Module ℝ A]
    (Γ : Subgroup (Multiplicative A)) : Prop :=
  let Λ := Γ.toAddSubgroup'
  let W := Submodule.span ℝ (Λ : Set A)
  finrank ℤ Λ.toIntSubmodule = finrank ℝ W ∧
    ∃ b : Basis (Fin (finrank ℝ W)) ℝ W,
      Submodule.span ℤ (Set.range fun i => (b i : A)) = Λ.toIntSubmodule

/-- The original additive real vector space, equipped with a coordinate norm. -/
def VectorModel (A : Type*) := A

section VectorModel

variable {A : Type*} [LieRing A] [LieAlgebra ℝ A] [FiniteDimensional ℝ A]

noncomputable instance : NormedAddCommGroup (VectorModel A) := VectorGroup.basisNormValue A
noncomputable instance : NormedSpace ℝ (VectorModel A) := VectorGroup.basisNormedSpaceValue A
instance : FiniteDimensional ℝ (VectorModel A) := by
  change FiniteDimensional ℝ A
  infer_instance

end VectorModel

/-- The smooth quotient has the projected marking and is a connected Lie group. -/
def VectorQuotient {A : Type*} [LieRing A] [LieAlgebra ℝ A] [FiniteDimensional ℝ A]
    [ChartedSpace (VectorModel A) (Multiplicative (VectorModel A))]
    [LieGroup 𝓘(ℝ, VectorModel A) ∞ (Multiplicative (VectorModel A))]
    (m : LieGroupMarkingValue (VectorModel A) (Multiplicative (VectorModel A)) A)
    (Γ : Subgroup (Multiplicative (VectorModel A)))
    (P : ∀ (B : Submodule ℝ (VectorModel A)) [ChartedSpace B (Multiplicative (VectorModel A) ⧸ Γ)]
      [LieGroup 𝓘(ℝ, B) ∞ (Multiplicative (VectorModel A) ⧸ Γ)],
      LieGroupMarkingValue B (Multiplicative (VectorModel A) ⧸ Γ) A → Prop) : Prop :=
  T2Space (Multiplicative (VectorModel A) ⧸ Γ) ∧ SecondCountableTopology (Multiplicative (VectorModel A) ⧸ Γ) ∧
  ConnectedSpace (Multiplicative (VectorModel A) ⧸ Γ) ∧
  ∃ (B : Submodule ℝ (VectorModel A)) (charts : ChartedSpace B (Multiplicative (VectorModel A) ⧸ Γ)),
    letI := charts
    IsManifold 𝓘(ℝ, B) ∞ (Multiplicative (VectorModel A) ⧸ Γ) ∧
    ∃ law : LieGroup 𝓘(ℝ, B) ∞ (Multiplicative (VectorModel A) ⧸ Γ),
      letI := law
      ∃ mQ : LieGroupMarkingValue B (Multiplicative (VectorModel A) ⧸ Γ) A,
        IsMarkedQuotientValue m Γ mQ ∧ P B mQ

/-- The product uses period-one circles with their smooth quotient structure. -/
def HasProductForm {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Group G] [TopologicalSpace G]
    [ChartedSpace E G] (n r : ℕ) : Prop :=
  r ≤ n ∧ (CompactSpace G → r = n) ∧
  ∃ charts : ChartedSpace (EuclideanSpace ℝ (Fin 1)) UnitAddCircle,
    letI := charts
    LieAddGroup (𝓡 1) ∞ UnitAddCircle ∧
    IsLocalDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ∞ (fun x : ℝ => (x : UnitAddCircle)) ∧
    ∃ d : Diffeomorph 𝓘(ℝ, E)
        (𝓘(ℝ, Fin (n - r) → ℝ).prod (ModelWithCorners.pi (fun _ : Fin r => 𝓡 1)))
        G ((Fin (n - r) → ℝ) × (Fin r → UnitAddCircle)) ∞,
      ∀ x y, d (x * y) = d x + d y

attribute [local instance] VectorGroup.chartedSpaceValue

/-- A finite-dimensional abelian algebra integrates to its vector group.
Its other connected marked integrations are smooth quotients by discrete lattices. -/
def abelianIntegrationType.{a, f, h} : Prop :=
  ∀ (A : Type a) [LieRing A] [LieAlgebra ℝ A] [FiniteDimensional ℝ A],
    (∀ x y : A, ⁅x, y⁆ = 0) →
    ∃ law : LieGroup 𝓘(ℝ, VectorModel A) ∞ (Multiplicative (VectorModel A)),
      letI := law
      ∃ m : LieGroupMarkingValue (VectorModel A) (Multiplicative (VectorModel A)) A,
        (∀ v, m v = (show A from v)) ∧ IsSimplyConnectedIntegration.{a, a, a, f, h} m ∧
        (∀ Γ : Subgroup (Multiplicative (VectorModel A)), IsDiscrete (Γ : Set (Multiplicative (VectorModel A))) →
          LatticeInSpan Γ ∧ VectorQuotient m Γ (fun _ _ _ _ => True)) ∧
        ∀ {F : Type f} {G : Type h} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
          [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
          [ChartedSpace F G] [IsManifold 𝓘(ℝ, F) ∞ G] [LieGroup 𝓘(ℝ, F) ∞ G]
          [ConnectedSpace G] (mG : LieGroupMarkingValue F G A),
          ∃ Γ : Subgroup (Multiplicative (VectorModel A)), IsDiscrete (Γ : Set (Multiplicative (VectorModel A))) ∧
            LatticeInSpan Γ ∧
            VectorQuotient m Γ (fun _ _ _ mQ => Nonempty (MarkedGroupIsoValue mQ mG)) ∧
            HasProductForm (E := F) (G := G) (finrank ℝ A)
              (finrank ℤ Γ.toAddSubgroup'.toIntSubmodule)

open C02.NilpotentBCH in
/-- The finite BCH law on the original vector space is the simply connected
integration, with the identity as its marking in vector-space coordinates. -/
def nilpotentIntegrationType.{a, f, h} : Prop :=
  ∀ (A : Type a) [LieRing A] [LieAlgebra ℝ A] [FiniteDimensional ℝ A]
    [LieRing.IsNilpotent A],
    ∃ c : ℕ, LieModule.lowerCentralSeries ℝ A A c = ⊥ ∧
    ∃ g : Group (Carrier A c),
      letI := g
      (∀ n > c, ∀ X Y : A, C02.BCHPolynomials.B n X Y = 0) ∧
      (∀ X Y : Carrier A c, X * Y = C02.NilpotentProduct.product c (L := A) X Y) ∧
      ((1 : Carrier A c) = 0) ∧ (∀ X : Carrier A c, X⁻¹ = -X) ∧
      ∃ law : LieGroup 𝓘(ℝ, Carrier A c) ∞ (Carrier A c),
        letI := law
        ∃ m : LieGroupMarkingValue (Carrier A c) (Carrier A c) A,
          (∀ v, m v = (show A from v)) ∧ IsSimplyConnectedIntegration.{a, a, a, f, h} m

end Specs.GeoEleven.IntegrationExamples
