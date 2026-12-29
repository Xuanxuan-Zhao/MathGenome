import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.RecursiveProduct

open TopologicalSpace Filter
open scoped Topology
namespace FourVolumes.AN05

/-- A sequence and its limit. Real representatives suffice because each
term lies above the finite limit on the domain. -/
abbrev PotentialSequence (n : ℕ) := (ℕ → Cn n → ℝ) × (Cn n → ℝ)

def DecreasingPSH {n : ℕ} (Ω : Opens (Cn n)) (a : PotentialSequence n) : Prop :=
  (∀ k, IsPlurisubharmonicOn Ω (fun z => ↑(a.1 k z))) ∧ BoundedPSH Ω a.2 ∧
  ∀ z ∈ Ω, Antitone (fun k => a.1 k z) ∧ Tendsto (fun k => a.1 k z) atTop (𝓝 (a.2 z))

/-- The list has length q and p is the bidegree, so r = n - p.
The extra weight is separate even when the list is empty. -/
def Expected.weightedConvergence : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ {Ω : Opens (Cn n)} {p : ℕ} {T : Current Ω},
    PositiveCurrent p T → ClosedCurrent T →
    ∀ (a : PotentialSequence n) (us : List (PotentialSequence n)),
    p + us.length ≤ n → DecreasingPSH Ω a → (∀ b ∈ us, DecreasingPSH Ω b) →
    ∃ (S W : ℕ → Current Ω) (R M : Current Ω),
      (∀ k, RecursiveProduct T (us.map (fun b => b.1 k)) (S k)) ∧
      RecursiveProduct T (us.map Prod.snd) R ∧
      (∀ k, PotentialProduct (a.1 k) (S k) (W k)) ∧ PotentialProduct a.2 R M ∧
      weakCurrentLimit S atTop R ∧ weakCurrentLimit W atTop M

end FourVolumes.AN05
