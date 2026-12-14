import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SpExpand

open Filter
open scoped Classical

namespace LocalUniformity.SpReachSpec

open SpRecordsSpec SpExpandSpec SpScaleSpec

noncomputable section

def cutConstant : ℝ := (1 - (2 : ℝ) ^ (-(1 / 3 : ℝ))) / 2

variable {V E : Type*} [Fintype E]

/-- The retained indices carry the original endpoints, labels and multiplicities. -/
def retainedBetween (I : Incidence V E) (R : Finset E) (A B : Finset V) : Finset E :=
  R ∩ recordsBetween I A B

def volume (I : Incidence V E) (R : Finset E) (A : Finset V) : ℝ :=
  ((R.filter (fun e => I.src e ∈ A)).card : ℝ)

/-- Vertices reached in at most the given number of layers on the retained graph. -/
def reached (I : Incidence V E) (U : Finset V) (R : Finset E)
    (seeds : Finset V) : ℕ → Finset V
  | 0 => seeds
  | j + 1 =>
    let A := reached I U R seeds j
    A ∪ U.filter (fun v => ∃ e ∈ R, I.src e ∈ A ∧ I.dst e = v)

variable {H : NilpotentLieGroup} {k d : ℕ} {M : FilteredNilmanifold H k}
  [Fintype V] {C : PositionBounds}

/-- The cut and reachability bounds hold uniformly over the allowed symmetric
deletions and all allowed seeds. The layer budget is chosen before either. -/
def layerBounds (G : ComparisonGraph M d V E C) (U : Finset V)
    (c₀ t₀ c₁ : ℝ) (L₀ : ℕ) : Prop :=
  ∀ R : Finset E, R ⊆ recordsBetween G.incidence U U →
    (∀ e ∈ R, G.incidence.reverse e ∈ R) →
    ((recordsBetween G.incidence U U).card : ℝ) - R.card ≤
      cutConstant * density G U * c₁ * graphScale G * (primeCount G.T : ℝ) ^ 2 / 4 →
    (∀ A B : Finset V, Disjoint A B → A ∪ B = U →
      c₁ * graphScale G ≤ (A.card : ℝ) → c₁ * graphScale G ≤ (B.card : ℝ) →
      let cut : ℝ := ((retainedBetween G.incidence R A B).card : ℝ)
      cutConstant / 2 * density G U * min (A.card : ℝ) (B.card : ℝ) *
        (primeCount G.T : ℝ) ^ 2 ≤ cut ∧
      cutConstant / 4 *
        min (volume G.incidence R A) (volume G.incidence R B) ≤ cut) ∧
    ∀ seeds ⊆ U, c₀ * (U.card : ℝ) ≤ (seeds.card : ℝ) →
      ((U \ reached G.incidence U R seeds L₀).card : ℝ) ≤ t₀ * (U.card : ℝ)

/-- The cutoff and target unreached proportion are chosen using bounds uniform
over the maximizing sets, as in the breadth-first search paragraph of §8.
The filtered nilmanifold may depend on the graph index. -/
def reachStatement.{a,u,v,w,z} : Prop :=
  ∃ Cabs : ℝ, 0 < Cabs ∧
  ∀ (D k : ℕ) (Δ : ℝ), StructuralParametersAdmissible D k Δ →
    Δ ≤ WidthSpec.delta →
    ∃ bg : ℝ, IsGraphExponent D Δ bg ∧
    ∀ {ι : Type a} (l : Filter ι) (X : ι → ℝ) (bStar B : ℝ),
      Tendsto X l atTop → bg + 2 ≤ bStar → bStar < B →
    ∀ {H : ι → NilpotentLieGroup.{u,v}} {k' d : ι → ℕ}
      {M : ∀ i, FilteredNilmanifold (H i) (k' i)}, (∀ i, d i ≤ D) →
    ∀ (C : PositionBounds) {V : ι → Type w} {E : ι → Type z}
      [∀ i, Fintype (V i)] [∀ i, Fintype (E i)]
      (G : ∀ i, ComparisonGraph (M i) (d i) (V i) (E i) C),
      IsLogarithmicScale l X (fun i => (G i).Y) →
      HasFixedLogPowerSize l X (fun i => (G i).windows.length) →
      (∃ cₕ : ℝ, 0 < cₕ ∧ ∀ᶠ i in l,
        L (X i) ^ bStar / 2 ≤ (G i).T ∧ (G i).T ≤ L (X i) ^ B ∧
        cₕ * L (X i) ^ (10 * B + 2) ≤ (G i).windows.length) →
    ∀ Q : ℝ, 0 < Q →
      (∀ᶠ i in l, ((G i).J₀ : ℝ) ≤ spectralEnvelope Q (X i)) →
      ∃ Cmix : ι → ℝ, IsSpectralBound l X Cmix ∧
        (∀ᶠ i in l, 0 < Cmix i ∧ mixingEstimate (G i) (Cmix i)) ∧
      ∀ (K : ℝ) (d₀ : ι → ℝ),
        (∀ᶠ i in l,
          graphScale (G i) / spectralEnvelope Q (X i) ≤ (Fintype.card (V i) : ℝ) ∧
          (Fintype.card (V i) : ℝ) ≤ K * graphScale (G i) ∧
          (spectralEnvelope Q (X i))⁻¹ ≤ d₀ i ∧ d₀ i ≤ density (G i) Finset.univ) →
      ∃ cStar dStar : ι → ℝ,
        IsSpectralBound l X (fun i => (cStar i)⁻¹) ∧
        IsSpectralBound l X (fun i => (dStar i)⁻¹) ∧
      ∀ (c₀ : ι → ℝ) (Q₀ : ℝ), 0 < Q₀ →
        (∀ᶠ i in l, (spectralEnvelope Q₀ (X i))⁻¹ ≤ c₀ i) →
        ∃ (t₀ c₁ : ι → ℝ) (Qt Q₁ P : ℝ), 0 < Qt ∧ 0 < Q₁ ∧ 0 < P ∧
        ∀ᶠ i in l,
          0 < cStar i ∧ 0 < dStar i ∧
          (spectralEnvelope Qt (X i))⁻¹ ≤ t₀ i ∧
          (spectralEnvelope Q₁ (X i))⁻¹ ≤ c₁ i ∧
          2 * Cmix i * t₀ i * K ≤ dStar i / 4 ∧
          c₁ i < min (cStar i * min (c₀ i) (t₀ i) / 2)
            ((Fintype.card (V i) : ℝ) / graphScale (G i)) ∧
          (∃ U : Finset (V i), expandingSet (G i) (c₁ i) (cStar i) (dStar i) U) ∧
          ∀ U : Finset (V i), expandingSet (G i) (c₁ i) (cStar i) (dStar i) U →
            2 * Cmix i * t₀ i * (U.card : ℝ) / graphScale (G i) ≤ density (G i) U / 4 ∧
            ∃ L₀ : ℕ,
              (L₀ : ℝ) ≤ Cabs * (1 + Real.log
                (2 * max 1 ((U.card : ℝ) / graphScale (G i)) / c₁ i)) ∧
              (L₀ : ℝ) ≤ tStar (X i) ^ P ∧
              layerBounds (G i) U (c₀ i) (t₀ i) (c₁ i) L₀

end

end LocalUniformity.SpReachSpec
