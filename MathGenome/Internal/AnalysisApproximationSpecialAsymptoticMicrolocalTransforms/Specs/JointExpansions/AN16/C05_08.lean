import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.ProjectionSmooth

noncomputable section
open MeasureTheory JointExpansions.AN19
open JointAnalysis.AN11 (compactExtension)
open JointExpansions.AN16.ProjectionFamily
namespace JointExpansions.AN16.C05_08

/-- Integrate the bilinear distribution pairing over both orientations.
The transpose theorem supplies integrability for smooth test families. -/
def familyPairing {n : ℕ} (D : Direction n → Dist 1)
    (k : ∀ v, IsCompact (relativeSupport (D v))) (φ : Direction n → Smooth 1) : ℂ :=
  ∫ v, compactExtension (D v) (k v) (φ v) ∂surfaceMeasure n

namespace Expected

def pairingType := {n : ℕ} → (D : Direction n → Dist 1) →
  (∀ v, IsCompact (relativeSupport (D v))) → (Direction n → Smooth 1) → ℂ

def distribution : Prop :=
  ∀ {n : ℕ}, 2 ≤ n → ∀ (T : Dist n) (h : IsCompact (relativeSupport T)),
    ∃ D : Direction n → Dist 1, Data T h D ∧
      (∃ B : ℝ, 0 ≤ B ∧ ∀ ω, relativeSupport (D ω) ⊆ line '' Set.Icc (-B) B) ∧
      ∀ c, ProjectionSmooth.StrongChart D c

def transpose : Prop :=
  ∀ {n : ℕ}, 2 ≤ n → ∀ (T : Dist n) (h : IsCompact (relativeSupport T))
    (D : Direction n → Dist 1), Data T h D →
    ∀ (g : Direction n → ℝ → ℂ), smoothHyperplaneData g →
    ∃ (φ : Direction n → Smooth 1) (ψ : Smooth n)
      (k : ∀ v, IsCompact (relativeSupport (D v))),
      (∀ v s, (φ v).val (line s) = g v s) ∧ ψ.val = backprojection g ∧
      Integrable (fun v => compactExtension (D v) (k v) (φ v)) (surfaceMeasure n) ∧
      familyPairing D k φ = compactExtension T h ψ

def injectivity : Prop :=
  ∀ {n : ℕ}, 2 ≤ n → ∀ (T U : Dist n)
    (h : IsCompact (relativeSupport T)) (k : IsCompact (relativeSupport U))
    (D : Direction n → Dist 1), Data T h D → Data U k D → T = U

end Expected
end JointExpansions.AN16.C05_08
