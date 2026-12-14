import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SpRecords

namespace LocalUniformity.SpBallSpec

open SpRecordsSpec

universe u v w z

noncomputable section

variable {V : Type w} {E : Type z}

/-- Vertices reachable from the root using at most the given number of retained
directed records. In a symmetric component this is the usual graph ball. -/
def ball (I : Incidence V E) (retained : Finset E) (root : V) : ℕ → Finset V
  | 0 => {root}
  | r + 1 => by
    classical
    exact ball I retained root r ∪
      (retained.filter (fun e => I.src e ∈ ball I retained root r)).image I.dst

/-- The full directed record tuple is the key used to remove copies. -/
def recordKey (I : Incidence V E) (e : E) : V × V × ℕ × ℕ :=
  (I.src e, I.dst e, I.p e, I.q e)

variable [Fintype E]

/-- The retained directed records internal to the indicated vertex set. -/
def internalRecords (I : Incidence V E) (retained : Finset E) (B : Finset V) : Finset E :=
  by
    classical
    exact retained ∩ recordsBetween I B B

def distinctInternalCount (I : Incidence V E) (retained : Finset E) (B : Finset V) : ℕ :=
  by
    classical
    exact ((internalRecords I retained B).image (recordKey I)).card

/-- The ball assertion in Appendix F.1. The finite large-scale conditions
`2 ≤ S` and `4 b² ≤ S` hold eventually for the source's `b = S^{o(1)}`.
The size bound uses the explicit enlarged envelope `8 b²`, allowed by
the convention in Section 8.1. -/
def ballStatement.{a,b,c,e} : Prop := by
  classical
  exact ∀ {V : Type c} {E : Type e} [Fintype V] [Fintype E]
    {L : NilpotentLieGroup.{a,b}} {k d : ℕ} {X : FilteredNilmanifold L k}
    {P : PositionBounds} (G : ComparisonGraph X d V E P)
    (retained : Finset E) (component : Finset V) (root : V)
    (C_V C_mix δ b : ℝ),
    let N := SpScaleSpec.N G.Y G.windows.length
    let S := SpScaleSpec.S G.Y G.windows.length
    let ϖ : ℝ := primeCount G.T
    0 < ϖ →
    2 ≤ S →
    4 * b ^ 2 ≤ S →
    0 < C_V →
    0 < C_mix →
    0 < δ →
    (component.card : ℝ) ≤ C_V * N →
    (G.J₀ : ℝ) ≤ b →
    δ⁻¹ ≤ b →
    C_mix ≤ b →
    root ∈ component →
    (∀ e ∈ retained, G.incidence.reverse e ∈ retained) →
    (∀ e ∈ retained, G.incidence.src e ∈ component → G.incidence.dst e ∈ component) →
    (∀ a ∈ component,
      (((retained.filter (fun e => G.incidence.src e = a)).card : ℕ) : ℝ) ≥ δ * ϖ ^ 2 / 2) →
    (∀ A B : Finset V, (edgeCount G.incidence A B : ℝ) ≤ C_mix * ϖ ^ 2 *
      ((A.card : ℝ) * B.card / N + S ^ (-40 : ℤ) * Real.sqrt ((A.card : ℝ) * B.card))) →
    ∃ r : ℕ, 1 ≤ r ∧ (r : ℝ) ≤ 1 + Real.log (C_V * N) / Real.log 2 ∧
      let B := ball G.incidence retained root r
      B ⊆ component ∧
      B.card ≤ 2 * (ball G.incidence retained root (r - 1)).card ∧
      δ / 4 ≤ (internalRecords G.incidence retained B).card / ((B.card : ℝ) * ϖ ^ 2) ∧
      N / (8 * b ^ 2) ≤ B.card ∧
      S⁻¹ * (B.card : ℝ) * ϖ ^ 2 ≤ distinctInternalCount G.incidence retained B

end

end LocalUniformity.SpBallSpec
