import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.BolkerShellLimit

noncomputable section
open scoped ContDiff
open Module Topology Filter MeasureTheory
namespace JointExpansions.AN19.Bolker.DiagonalPsi
open Mixed
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

def frequencyBand (n : ℕ) : Set (E n) := {η | 1/2 ≤ ‖η‖ ∧ ‖η‖ ≤ 2}

/-- All depths of Matching.Jet, expressed with the independent partials API. -/
def shellBounds {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (K : Set P) (s : ℝ) (F : ℝ → P → ℂ) : Prop :=
  ∀ ds : List P,
    (∀ R : ℝ, 1 ≤ R → ∀ p ∈ K, ContDiffAt ℝ ∞ (partials ds (F R)) p) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ p ∈ K, ‖partials ds (F R) p‖ ≤ C * R ^ s

def shellExpansion {n : ℕ} (s : ℝ) (F : ℝ → Sym n) : Prop :=
  ∃ c : ℕ → Sym n,
    (∀ j, ∀ᶠ p in 𝓝ˢ (Set.univ ×ˢ frequencyBand n), ContDiffAt ℝ ∞ (c j) p) ∧
    ∀ (L : ℕ) (X : Set (E n)), IsCompact X →
      shellBounds (X ×ˢ frequencyBand n) (s - L)
        (fun R p => F R p - ∑ j ∈ Finset.range L, (R ^ (s - j) : ℝ) • c j p)

def Expected.comparable_expansion : Prop :=
  ∀ {n N l : ℕ} {m : ℝ} {S : Set ((E n × E n) × E N)}
    {φ : (E n × E n) × E N → ℝ} {a : (E n × E n) × E N → ℂ}
    {Γ : Set (Cot (E (n+n)))} {D : E (n+n) ≃L[ℝ] (E n × E n)},
    n ≤ l → MeasurePreserving D → Γ ⊆ diagonal D →
    Composition.NormalForm (liftBase D ⁻¹' S) (φ ∘ liftBase D) Γ (l-n)
      (a ∘ liftBase D) (m+m) →
    (∀ᶠ t in 𝓝 (0 : E N), ∀ z, a (z,t) = 0) →
    ∀ ψ : E N → ℂ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → 0 ∉ tsupport ψ →
      shellExpansion (2*m + ((l : ℝ)-n)/2)
        (comparableIntegral D (φ ∘ liftBase D) (a ∘ liftBase D) ψ)

end JointExpansions.AN19.Bolker.DiagonalPsi
