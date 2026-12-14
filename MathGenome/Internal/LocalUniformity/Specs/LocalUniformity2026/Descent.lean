import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Lift

open Filter

namespace LocalUniformity.DescentSpec

open SpRecordsSpec SpScaleSpec
open FilteredNilmanifold (dilate)
open scoped BigOperators

noncomputable section

universe u v w z

/-- The retained vertices are indices of the original list. In particular,
every original test and its bias can be restricted to this very same set. -/
def RetainedFlow {L : NilpotentLieGroup.{u,v}} {k d : ℕ} {X : FilteredNilmanifold L k}
    {V : Type w} {E : Type z} [Fintype V] [Fintype E] {C : PositionBounds}
    (G : ComparisonGraph X d V E C) (Ch Cgroup Cgrid Cvector Cleft : ℕ) (b : ℝ) : Prop :=
  let n := SpExpandSpec.graphScale G
  let s := Real.log n
  let h := G.windows.length
  ∃ (B : Finset V) (labels : Finset ℕ) (PiLift : ℕ)
    (Δ g : V → ℝ → L.G) (K : Subgroup L.G) (Vstar : L.Algebra) (q : ℕ),
    n / b ≤ (B.card : ℝ) ∧
    labels ⊆ bandPrimes G.T ∧ PiLift = ∏ p ∈ labels, p ∧ 0 < PiLift ∧
    n ^ Ch ≤ (PiLift : ℝ) * h ∧ (PiLift : ℝ) * h ≤ 2 * G.T * n ^ Ch ∧
    IsRationalAbelianAtHeight X.lattice K G.basis (s ^ Cgroup) ∧
    (∀ a : ℝ, L.exp (a • Vstar) ∈ K) ∧
    (∀ j, |G.basis.repr Vstar j| ≤ n ^ Cvector) ∧ 0 < q ∧ (q : ℝ) ≤ s ^ Cgrid ∧
    ∀ a ∈ B,
      X.OnGrid 1 G.lattice (Δ a) ∧ X.IsAdapted (g a) ∧
      (∀ t, dilate (PiLift : ℝ) (g a) t = G.windows.trajectory a t * Δ a t) ∧
      ∃ (c : ℝ) (Lstar ρstar : ℝ → L.G),
        let I : ShortInterval := ⟨(PiLift : ℝ) * G.windows.left a, (PiLift : ℝ) * h⟩
        0 < c ∧ HasControlledLeftFactor G.basis I (s ^ Cleft) Lstar ∧
        X.OnGrid (q : ℝ) G.lattice ρstar ∧
        ∀ t ∈ I.points, g a t = Lstar t * L.exp (Real.log (c * t) • Vstar) * ρstar t

/-- Section 8. The lift and flow exponents are structural. The two spectral
envelopes control the obstruction test and the retained list size. -/
def descentStatement.{i,a,b,c,e} : Prop :=
  ∀ (D kMax : ℕ) (Δ : ℝ), StructuralParametersAdmissible D kMax Δ →
    Δ ≤ WidthSpec.delta →
    ∃ (bg : ℝ) (Ch Cgroup Cgrid Cvector Cleft : ℕ),
      IsGraphExponent D Δ bg ∧ 0 < Ch ∧
      ∀ {ι : Type i} (l : Filter ι) (x : ι → ℝ) (bStar B : ℝ),
        Tendsto x l atTop → bg + 2 ≤ bStar → bStar < B →
      ∀ (shape : ι → Fin kMax × Fin (D + 1))
        {M : ι → NilpotentLieGroup.{a,b}}
        {X : ∀ j, FilteredNilmanifold (M j) ((shape j).1.val + 1)}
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
          SpExpandSpec.graphScale (G j) / R ≤ (Fintype.card (V j) : ℝ) ∧
          (Fintype.card (V j) : ℝ) ≤ K * SpExpandSpec.graphScale (G j) ∧
          R⁻¹ ≤ d₀ j ∧ d₀ j ≤ density (G j) Finset.univ) →
        ∃ Q Qsize : ℝ, 0 < Q ∧ 0 < Qsize ∧
          ((∀ᶠ j in l, ∀ a, ¬ GridDSpec.UnitGridObstruction (X j) (G j).basis
            ((G j).windows.trajectory a) (SpRelationSpec.window (G j).windows a)
            (spectralEnvelope Q (x j))) →
          ∀ᶠ j in l, RetainedFlow (G j) Ch Cgroup Cgrid Cvector Cleft
            (spectralEnvelope Qsize (x j)))

end

end LocalUniformity.DescentSpec
