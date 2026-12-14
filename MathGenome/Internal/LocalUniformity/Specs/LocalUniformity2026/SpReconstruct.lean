import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SpRecords
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Specdef
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.NormalSublattice

namespace LocalUniformity.SpReconstructSpec

open SpRecordsSpec
open scoped BigOperators

universe u v w z

noncomputable section

/-- Return to the original windows with the exact decoration and the original
common sampling integer. -/
def returnToWindowsStatement : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {k d : ℕ} {X : FilteredNilmanifold N k}
    {V : Type w} {E : Type z} [Fintype V] [Fintype E] {C : PositionBounds}
    (G : ComparisonGraph X d V E C),
  ∀ (A : Lift G) (labels : Finset ℕ) (Δ : V → ℝ → N.G),
    IsCompositeLift A labels Δ →
    ∀ (a : V) (q : ℕ) (W : N.Algebra) (c H : ℝ) (L ρ : ℝ → N.G),
      0 < c → HasControlledLeftFactor G.basis (liftWindow A a) H L →
      X.OnGrid (q : ℝ) G.lattice ρ →
      (∀ t ∈ (liftWindow A a).points,
        A.trajectory a t = L t * N.exp (Real.log (c * t) • W) * ρ t) →
      let I := SpRelationSpec.window G.windows a
      let σ := fun t => ρ ((A.factor : ℝ) * t) * (Δ a t)⁻¹
      0 < (A.factor : ℝ) * c ∧
      HasControlledLeftFactor G.basis I H (fun t => L ((A.factor : ℝ) * t)) ∧
      X.OnGrid (q : ℝ) G.lattice σ ∧
      ∀ t ∈ I.points,
        G.windows.trajectory a t =
          L ((A.factor : ℝ) * t) * N.exp (Real.log (((A.factor : ℝ) * c) * t) • W) * σ t

/-- A common denominator from the sampled log grid. -/
def decorationDenominatorStatement : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {k d : ℕ} {X : FilteredNilmanifold N k}
    {V : Type w} {E : Type z} [Fintype V] [Fintype E] {C : PositionBounds}
    (G : ComparisonGraph X d V E C),
  ∀ (q b : ℕ), 0 < q → 0 < b →
    (∀ x ∈ G.lattice, ChartSpec.logCoords G.basis x ∈ GridsSpec.DenominatorGrid d b) →
    ∀ σ : ℝ → N.G, X.OnGrid (q : ℝ) G.lattice σ →
      ∃ p : X.toFilteredLieGroup.AdaptedPolynomial, p.eval = σ ∧
        NormalSublatticeSpec.CoefficientGrid G.basis (b * q ^ k * k.factorial) p

/-- One normal quotient and period work for every adapted decoration with
the common logarithmic denominator. -/
def decorationPeriodStatement : Prop :=
  ∀ s k : ℕ, ∃ C : ℕ,
    ∀ (N : NilpotentLieGroup.{u,v}) (d M : ℕ) (X : FilteredNilmanifold N k)
      (B : AdaptedIntegralBasis X d) (b : Module.Basis (Fin d) ℝ N.Algebra),
      N.lowerCentral (s + 1) = ⊥ → 1 ≤ M → ChartSpec.RationalBasis B.basis M →
      (∀ i j, RationalEntryHeightAtMost (B.basis.repr (b i) j) M) →
      ∀ q : ℕ, 0 < q →
      ∃ (Xstar Xplus : FilteredNilmanifold N k)
        (Bstar : AdaptedIntegralBasis Xstar d) (P : ℕ),
        Xstar.toFilteredLieGroup = X.toFilteredLieGroup ∧
        Xstar.lattice ≤ X.lattice ∧ X.lattice ≤ Xplus.lattice ∧
        (Xstar.lattice.subgroupOf Xplus.lattice).Normal ∧
        Finite (Xplus.lattice ⧸ Xstar.lattice.subgroupOf Xplus.lattice) ∧
        ChartSpec.RationalBasis Bstar.basis (GridsSpec.budget d (M * q) C) ∧
        GridsSpec.BoundedChange b Bstar.basis (GridsSpec.budget d (M * q) C) ∧
        0 < P ∧ P ≤ GridsSpec.budget d (M * q) C ∧
        ∀ p : X.toFilteredLieGroup.AdaptedPolynomial, NormalSublatticeSpec.CoefficientGrid b q p →
          X.OnGrid 1 Xplus.lattice p.eval ∧
          NormalSublatticeSpec.HasPeriod Xstar.lattice P (fun n : ℤ => p.eval n)

/-- The j-th half-open piece of the equal partition of the original window. -/
def piece (I : ShortInterval) (M : ℕ) (j : Fin M) : ShortInterval :=
  ⟨I.v + (j : ℝ) * (I.length / M), I.length / M⟩

def realTwist (τ t : ℝ) : ℂ :=
  Complex.exp ((τ : ℂ) * Complex.I * (Real.log t : ℂ))

def spectralValue {Q : ℕ} (Ω : Finset ℝ) (c : ZMod Q → ℝ → ℂ) (a : ZMod Q) (t : ℝ) : ℂ :=
  ∑ τ ∈ Ω, c a τ * realTwist τ t

/-- Reconstruction on the terminal list in the eventual numerical regime of §8.
The fixed input exponents are parameters of the structural output bounds. -/
def spectralReconstructionStatement : Prop :=
  ∀ (s k d Hmodel Hgroup Hgrid Hvector Hleft : ℕ),
    ∃ C₀ C₁ : ℕ, 2 ≤ C₀ ∧ 2 ≤ C₁ ∧
    ∀ (N : NilpotentLieGroup.{u,v}) (X : FilteredNilmanifold N k)
      (V : Type w) (E : Type z) [Fintype V] [Fintype E] (C : PositionBounds)
      (G : ComparisonGraph X d V E C) (A : Lift G)
      (labels : Finset ℕ) (Δ : V → ℝ → N.G) (U : Finset V)
      (x : ℝ) (B : AdaptedIntegralBasis X d) (H : ℝ)
      (b : V → ℝ → ℂ) (v₀ : V → IntegerSequence) (f : V → X.Quotient → ℂ)
      (test : V → IntegerSequence) (qmask : ℕ) (weight : ℕ → ℝ) (r : ArithmeticSequence),
      let L := SpScaleSpec.L x
      let h := G.windows.length
      let n₀ := SpScaleSpec.N G.Y h
      let S := SpScaleSpec.S G.Y h
      N.lowerCentral (s + 1) = ⊥ → 1 ≤ h → 2 ≤ L → 2 ≤ S → L / 2 ≤ S → S ≤ 2 * L →
      2 ≤ H → H ≤ S ^ Hmodel →
      GridDSpec.ControlledModel X G.lattice G.basis H →
      (∀ i j, RationalEntryHeightAtMost (B.basis.repr (G.basis i) j) H ∧
        RationalEntryHeightAtMost (G.basis.repr (B.basis i) j) H) →
      B.structureConstantsHeightAtMost H →
      IsCompositeLift A labels Δ → HasCommonFlow A U Hgroup Hgrid Hvector Hleft →
      n₀ / H ≤ (U.card : ℝ) → 0 < qmask → (qmask : ℝ) ≤ H →
      (∀ a ∈ U,
        let I := SpRelationSpec.window G.windows a
        SpecdefSpec.HasTerminalBias H I weight r (test a) ∧
        SpecdefSpec.IsSmoothMask H (b a) ∧
        OneBoundedOnIntegers (v₀ a) ∧ Function.Periodic (v₀ a) (qmask : ℤ) ∧
        B.LipschitzObservable (f a) ∧ B.lipschitzNorm (f a) ≤ H ∧
        (∀ z, ‖f a z‖ ≤ 1) ∧
        ∀ n ∈ I.integers, test a n = SpecdefSpec.terminalAtomValue I (b a) (v₀ a)
          (fun n => f a (QuotientGroup.mk (G.windows.trajectory a (n : ℝ)))) n) →
      ∀ Cpieces : ℕ, C₀ ≤ Cpieces →
      let M := Nat.ceil (L ^ Cpieces)
      ∃ (Q : ℕ) (Ω : Finset ℝ) (coeff : V → Fin M → ZMod Q → ℝ → ℂ),
        0 < Q ∧ qmask ∣ Q ∧ (Q : ℝ) ≤ L ^ Cpieces ∧
        (Ω.card : ℝ) ≤ L ^ Cpieces ∧ (∀ τ ∈ Ω, |τ| ≤ G.Y ^ C₁) ∧
        ∀ a ∈ U, ∀ j : Fin M,
          (∀ e : ZMod Q, ∀ t : ℝ, 0 < t → ‖spectralValue Ω (coeff a j) e t‖ ≤ 1) ∧
          (∀ e : ZMod Q, ∀ τ ∈ Ω, ‖coeff a j e τ‖ ≤ 1) ∧
          ∀ n ∈ (piece (SpRelationSpec.window G.windows a) M j).integers,
            ‖spectralValue Ω (coeff a j) (n : ZMod Q) (n : ℝ) -
              conjugate (test a n)‖ ≤ (L ^ (2 : ℕ))⁻¹

/-- A coefficient bound for a finite sum with distinct real frequencies. -/
def groupedCoefficientStatement : Prop :=
  ∀ (Ω : Finset ℝ) (c : ℝ → ℂ),
    (∀ t : ℝ, 0 < t → ‖∑ τ ∈ Ω, c τ * realTwist τ t‖ ≤ 1) →
    ∀ τ ∈ Ω, ‖c τ‖ ≤ 1

end

end LocalUniformity.SpReconstructSpec
