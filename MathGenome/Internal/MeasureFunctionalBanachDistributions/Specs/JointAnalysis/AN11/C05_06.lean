import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.JetBound

noncomputable section
open P102.U4 P102.Trace Specs.AN06.Fourier Specs.FourierAN06.Scales
open scoped ENNReal
namespace JointAnalysis.AN11.Expected

variable {n m : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Ambient linear coordinates for the two alternatives in jetFactorValue.
Exactly one slot is used, with the other fixed to zero. -/
abbrev JetSlot (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :=
  Tempered.Distribution n × BoundaryLp n ℂ p

def jetSlotSet (r : InhomogeneousResolution n) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (j : Fin m) : Set (JetSlot n p) :=
  if jetSmoothnessValue p j = 0 then {g | g.1 = 0}
  else {g | g.1 ∈ InhomogeneousBesov r (jetSmoothnessValue p j) p p ∧ g.2 = 0}

def jetSlotNorm (r : InhomogeneousResolution n) (j : Fin m) (g : JetSlot n p) : ℝ :=
  if jetSmoothnessValue p j = 0 then ‖g.2‖
  else (inhomogeneousBesovNorm r (jetSmoothnessValue p j) p p g.1).toReal

def jetSlotTrace (hp : p ≠ ∞) (T : HalfSobolev n ℂ p →L[ℂ] BoundaryLp n ℂ p)
    (hT : IsFlatTrace T) (j : Fin m) (u : Sobolev ℂ (halfSpace n) m p) : JetSlot n p :=
  let f := flatJetValue hp T hT j u
  if jetSmoothnessValue p j = 0 then (0, f)
  else (Tempered.regularLp (jetBoundBoundaryLp f), 0)

/-- AN11-C05-06. The sum norm on the exact product controls a section,
which can be chosen linear away from the endpoint. -/
def simultaneousJets : Prop :=
  ∀ {n m : ℕ}, 1 ≤ n → 1 ≤ m → ∀ (r : InhomogeneousResolution n)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (T : HalfSobolev n ℂ p →L[ℂ] BoundaryLp n ℂ p) (hT : IsFlatTrace T),
    ∃ B : Submodule ℂ (Fin m → JetSlot n p),
      (∀ g, g ∈ B ↔ ∀ j, g j ∈ jetSlotSet r p j) ∧
    ∃ J : Sobolev ℂ (halfSpace n) m p →ₗ[ℂ] B,
      (∀ u j, (J u).val j = jetSlotTrace hp T hT j u) ∧
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ u, (∑ j, jetSlotNorm r j ((J u).val j)) ≤ C * ‖u‖) ∧
    ∃ L : B → Sobolev ℂ (halfSpace n) m p,
      (∀ g, J (L g) = g ∧ ‖L g‖ ≤ C * ∑ j, jetSlotNorm r j (g.val j)) ∧
      (1 < p → IsLinearMap ℂ L)

end JointAnalysis.AN11.Expected
