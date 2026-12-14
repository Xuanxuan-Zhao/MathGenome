import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SpRoots
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Budget

open Filter
open scoped Classical BigOperators

namespace LocalUniformity.LiftSpec

open SpRecordsSpec SpRelationSpec SpExpandSpec SpReachSpec SpRootsSpec SpScaleSpec
open FilteredNilmanifold (dilate)

universe i u v w z

noncomputable section

variable {N : NilpotentLieGroup.{u,v}} {k d : ℕ} {X : FilteredNilmanifold N k}
  {V : Type w} {E : Type z} [Fintype V] [Fintype E] {C : PositionBounds}
  (G : ComparisonGraph X d V E C)

/-- A symmetric subgraph indexed by the original records, with their original
multiplicity and orientation. -/
def SymmetricRecords (A : Finset V) (R : Finset E) : Prop :=
  R ⊆ recordsBetween G.incidence A A ∧ ∀ e ∈ R, G.incidence.reverse e ∈ R

/-- The composite lift, the intersection before pruning, and the final
minimum-degree graph. All comparisons use the prescribed errors. -/
def Composite (U : Finset V) (Ch η : ℝ) : Prop :=
  let s := S G.Y G.windows.length
  let h := G.windows.length
  let m : ℝ := primeCount G.T
  let n : ℝ := U.card
  let dU := density G U
  let δ := dU / 8
  ∃ (labels : Finset ℕ) (PiLift : ℕ) (A B : Finset V) (R Q : Finset E)
    (Δ g : V → ℝ → N.G) (ρ : E → ℝ → N.G),
    labels.Nonempty ∧ labels ⊆ bandPrimes G.T ∧ PiLift = ∏ ell ∈ labels, ell ∧ 0 < PiLift ∧
    (labels.card : ℝ) ≤ 1 + Ch * s / Real.log G.T ∧
    graphScale G ^ Ch ≤ (PiLift : ℝ) * h ∧ (PiLift : ℝ) * h ≤ 2 * G.T * graphScale G ^ Ch ∧
    A ⊆ U ∧ SymmetricRecords G A R ∧
    ((U \ A).card : ℝ) ≤ η * dU * n ∧
    ((recordsBetween G.incidence U U).card : ℝ) - R.card ≤ η * dU * n * m ^ 2 ∧
    dU * n * m ^ 2 / 2 ≤ (R.card : ℝ) ∧
    B.Nonempty ∧ B ⊆ A ∧ Q ⊆ R ∧ SymmetricRecords G B Q ∧
    (∀ a ∈ B, δ * m ^ 2 ≤ volume G.incidence Q {a}) ∧
    (∀ a ∈ A, X.OnGrid 1 G.lattice (Δ a) ∧ X.IsAdapted (g a) ∧
      g a = dilate ((PiLift : ℝ)⁻¹) (G.windows.trajectory a * Δ a) ∧
      ∀ t, dilate (PiLift : ℝ) (g a) t = G.windows.trajectory a t * Δ a t) ∧
    ∀ e ∈ R, X.OnGrid 1 G.lattice (ρ e) ∧
      (∀ t, dilate (G.incidence.q e : ℝ) (g (G.incidence.src e)) t =
        G.error e (t / (PiLift : ℝ)) * dilate (G.incidence.p e : ℝ) (g (G.incidence.dst e)) t * ρ e t) ∧
      HasDiameter X.toFilteredLieGroup G.basis
        ((⟨(PiLift : ℝ) * G.windows.left (G.incidence.src e), (PiLift : ℝ) * h⟩ : ShortInterval).divide
          (G.incidence.q e : ℝ)) G.diameter (fun t => G.error e (t / (PiLift : ℝ))) ∧
      HasDiameter X.toFilteredLieGroup G.basis
        ((⟨(PiLift : ℝ) * G.windows.left (G.incidence.dst e), (PiLift : ℝ) * h⟩ : ShortInterval).divide
          (G.incidence.p e : ℝ)) G.diameter (fun t => (G.error e (t / (PiLift : ℝ)))⁻¹)

/-- Finite assembly. The hypotheses on the label supply and losses are
explicit inequalities so no asymptotic threshold is needed at this stage. -/
def assembleStatement.{a,b,c,e} : Prop :=
  ∀ {N : NilpotentLieGroup.{a,b}} {k d : ℕ} {X : FilteredNilmanifold N k}
    {V : Type c} {E : Type e} [Fintype V] [Fintype E] {C : PositionBounds}
    (G : ComparisonGraph X d V E C) (U : Finset V) (labels : Finset ℕ)
    (P B Ch η : ℝ),
    let s := S G.Y G.windows.length
    let m : ℝ := primeCount G.T
    1 < G.T → 1 ≤ G.windows.length → 0 < Ch → 0 < P → 0 ≤ B →
    0 < density G U → U.Nonempty → 0 < m → 0 ≤ η → η ≤ 1 / 2 →
    G.windows.length < graphScale G ^ Ch →
    graphScale G ^ Ch ≤ G.windows.length * G.T ^ (m / P) →
    (1 + Ch * s / Real.log G.T) * B * s ^ (-(10 : ℝ)) ≤ η * density G U →
    IndividualRoots G U labels P B → Composite G U Ch η

/-- The spectral estimates and the lift for the family of original graphs. -/
def IndexedLift.{f,a,b,c,e} {ι : Type f} (l : Filter ι) (x : ι → ℝ) (D : ℕ) (Δ : ℝ)
    {N : ι → NilpotentLieGroup.{a,b}} {k d : ι → ℕ}
    {X : ∀ j, FilteredNilmanifold (N j) (k j)} {V : ι → Type c} {E : ι → Type e}
    [∀ j, Fintype (V j)] [∀ j, Fintype (E j)] {C : PositionBounds}
    (G : ∀ j, ComparisonGraph (X j) (d j) (V j) (E j) C) : Prop :=
  ∃ Cmix cStar dStar : ι → ℝ,
    IsSpectralBound l x Cmix ∧ IsSpectralBound l x (fun j => (cStar j)⁻¹) ∧
    IsSpectralBound l x (fun j => (dStar j)⁻¹) ∧
    (∀ᶠ j in l, 0 < Cmix j ∧ mixingEstimate (G j) (Cmix j)) ∧
    ∃ (c₁ : ι → ℝ) (Q : ℝ), IsSpectralBound l x (fun j => (c₁ j)⁻¹) ∧
      0 < Q ∧
      GramRequirement l D Δ (fun j => S (G j).Y (G j).windows.length) (fun j => (G j).T) ∧
      (∀ᶠ j in l, 0 < c₁ j ∧ ∃ U : Finset (V j), expandingSet (G j) (c₁ j) (cStar j) (dStar j) U) ∧
      ∀ Ch : ℝ, 0 < Ch → ∀ᶠ j in l,
        (∀ a, ¬ GridDSpec.UnitGridObstruction (X j) (G j).basis
          ((G j).windows.trajectory a) (window (G j).windows a) (spectralEnvelope Q (x j))) →
        ∃ U : Finset (V j), expandingSet (G j) (c₁ j) (cStar j) (dStar j) U ∧
          (spectralEnvelope Q (x j))⁻¹ ≤ density (G j) U / 8 ∧
          Composite (G j) U Ch (S (G j).Y (G j).windows.length)⁻¹

/-- Indexed lifting in the §8 regime. The rational model, lattice, factors
and records may all vary with the scale. The obstruction budget is chosen
before the fixed lift exponent and before the graph is pruned. -/
def liftingStatement.{f,a,b,c,e} : Prop :=
  ∀ (D k d : ℕ) (Δ : ℝ), StructuralParametersAdmissible D k Δ →
    d ≤ D → Δ ≤ WidthSpec.delta →
    ∃ bg : ℝ, IsGraphExponent D Δ bg ∧
    ∀ {ι : Type f} (l : Filter ι) (x : ι → ℝ) (bStar B : ℝ),
      Tendsto x l atTop → bg + 2 ≤ bStar → bStar < B →
    ∀ {N : ι → NilpotentLieGroup.{a,b}} {X : ∀ j, FilteredNilmanifold (N j) k}
      {V : ι → Type c} {E : ι → Type e} [∀ j, Fintype (V j)] [∀ j, Fintype (E j)]
      {C : PositionBounds} (G : ∀ j, ComparisonGraph (X j) d (V j) (E j) C)
      (H : ι → ℝ),
      IsLogarithmicScale l x (fun j => (G j).Y) →
      HasFixedLogPowerSize l x (fun j => (G j).windows.length) →
      (∃ cₕ : ℝ, 0 < cₕ ∧ ∀ᶠ j in l, L (x j) ^ bStar / 2 ≤ (G j).T ∧
        (G j).T ≤ L (x j) ^ B ∧ cₕ * L (x j) ^ (10 * B + 2) ≤ (G j).windows.length) →
    ∀ (Q₀ K : ℝ) (d₀ : ι → ℝ), 0 < Q₀ →
      (∀ᶠ j in l,
        let R := spectralEnvelope Q₀ (x j)
        GridDSpec.ControlledModel (X j) (G j).lattice (G j).basis (H j) ∧
        H j ≤ R ∧ (G j).diameter ≤ R ∧ ((G j).J₀ : ℝ) ≤ R ∧
        graphScale (G j) / R ≤ (Fintype.card (V j) : ℝ) ∧
        (Fintype.card (V j) : ℝ) ≤ K * graphScale (G j) ∧
        R⁻¹ ≤ d₀ j ∧ d₀ j ≤ density (G j) Finset.univ) →
      IndexedLift l x D Δ G

/-- The filtration degree and the dimension can vary within their structural
bounds, with a single obstruction budget for the family. -/
def liftingUniformStatement.{f,a,b,c,e} : Prop :=
  ∀ (D kMax : ℕ) (Δ : ℝ), StructuralParametersAdmissible D kMax Δ → Δ ≤ WidthSpec.delta →
    ∃ bg : ℝ, IsGraphExponent D Δ bg ∧
    ∀ {ι : Type f} (l : Filter ι) (x : ι → ℝ) (bStar B : ℝ),
      Tendsto x l atTop → bg + 2 ≤ bStar → bStar < B →
    ∀ (shape : ι → Fin kMax × Fin (D + 1))
      {N : ι → NilpotentLieGroup.{a,b}}
      {X : ∀ j, FilteredNilmanifold (N j) ((shape j).1.val + 1)}
      {V : ι → Type c} {E : ι → Type e} [∀ j, Fintype (V j)] [∀ j, Fintype (E j)]
      {C : PositionBounds} (G : ∀ j, ComparisonGraph (X j) (shape j).2.val (V j) (E j) C)
      (H : ι → ℝ),
      IsLogarithmicScale l x (fun j => (G j).Y) →
      HasFixedLogPowerSize l x (fun j => (G j).windows.length) →
      (∃ cₕ : ℝ, 0 < cₕ ∧ ∀ᶠ j in l, L (x j) ^ bStar / 2 ≤ (G j).T ∧
        (G j).T ≤ L (x j) ^ B ∧ cₕ * L (x j) ^ (10 * B + 2) ≤ (G j).windows.length) →
    ∀ (Q₀ K : ℝ) (d₀ : ι → ℝ), 0 < Q₀ →
      (∀ᶠ j in l,
        let R := spectralEnvelope Q₀ (x j)
        GridDSpec.ControlledModel (X j) (G j).lattice (G j).basis (H j) ∧
        H j ≤ R ∧ (G j).diameter ≤ R ∧ ((G j).J₀ : ℝ) ≤ R ∧
        graphScale (G j) / R ≤ (Fintype.card (V j) : ℝ) ∧
        (Fintype.card (V j) : ℝ) ≤ K * graphScale (G j) ∧
        R⁻¹ ≤ d₀ j ∧ d₀ j ≤ density (G j) Finset.univ) →
      IndexedLift l x D Δ G


end

end LocalUniformity.LiftSpec
