import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.SemiLocality

noncomputable section
open Filter Topology
namespace JointExpansions.AN19.SemiInverse
open WeylOscillation SemiLocality
variable {d : ℕ}

/-- Only finite values are required of the elliptic family, even at a boundary point. -/
def EllipticOn (a : Family d) (U : Set (CompactPhase d)) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ h in semiZero, ∀ z : Phase d,
    (z.1, finiteFiber z.2) ∈ U → δ ≤ ‖a h z‖

def Supported (c : CompactPhase d → ℂ) (b : Family d) : Prop :=
  ∀ h (z : Phase d), (z.1, finiteFiber z.2) ∉ tsupport c → b h z = 0

/-- Alternating signs are absorbed into the powers so that each correction
solves for the preceding error with positive divisor a. -/
def series (J : ℕ) (b : ℕ → Family d) : Family d := fun h z =>
  ∑ j ∈ Finset.range J, (-(h.val : ℂ)) ^ j * b j h z

def Expected.inverse : Prop :=
  ∀ {d : ℕ} (a : Family d) (U : Set (CompactPhase d)) (c : CompactPhase d → ℂ),
    IsSemiSymbol a → EllipticOn a U → IsSemiTest c → tsupport c ⊆ U →
    ∀ J : ℕ, 1 ≤ J → ∃ (b : ℕ → Family d) (r : Family d) (C : ℝ),
      (∀ j < J, IsSemiSymbol (b j) ∧ Supported c (b j)) ∧
      IsSemiSymbol (series J b) ∧ Supported c (series J b) ∧
      IsSemiSymbol r ∧ 0 ≤ C ∧ ∀ᶠ h in semiZero,
        (∀ z, product (series J b) a h z = finiteSymbol c z + (h.val : ℂ)^J * r h z) ∧
        ‖(boundedWeyl h (series J b h)).comp (boundedWeyl h (a h)) - testOp c h‖ ≤ C * h.val^J

end JointExpansions.AN19.SemiInverse
