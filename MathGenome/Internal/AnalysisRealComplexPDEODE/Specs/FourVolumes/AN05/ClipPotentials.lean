import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.PSH
import Mathlib.Topology.Order.Basic

open Filter Set
open scoped ContDiff Topology
namespace FourVolumes.AN05.Specs

/-- Real representatives suffice since each term lies above a locally bounded
limit and psh functions exclude positive infinity. Local bounds on the limits
are expressed on compact subsets of the open domain. -/
def clipPotentials : Prop :=
  ∀ {n m : ℕ} {D : Set (Cn n)} (a : Cn n) (r R : ℝ),
    IsOpen D → 0 < r → r < R → euclideanClosedBall a R ⊆ D →
    ∀ (u : Fin m → ℕ → Cn n → ℝ) (v : Fin m → Cn n → ℝ),
    (∀ i k, IsPlurisubharmonicOn D (fun z => ↑(u i k z))) →
    (∀ i, IsPlurisubharmonicOn D (fun z => ↑(v i z))) →
    (∀ i K, IsCompact K → K ⊆ D → ∃ L : ℝ, ∀ z ∈ K, |v i z| ≤ L) →
    (∀ i z, z ∈ D → Antitone (fun k => u i k z) ∧
      Tendsto (fun k => u i k z) atTop (𝓝 (v i z))) →
    ∃ (C M A s t : ℝ) (U : Set (Cn n)),
      0 < M ∧ 0 < A ∧ r < s ∧ s < t ∧ t < R ∧
      IsOpen U ∧ euclideanClosedBall a R ⊆ U ∧ U ⊆ D ∧
      let h := fun z => A * (euclideanDist z a ^ 2 - R ^ 2)
      let clip := fun (b : Cn n → ℝ) z => max (b z - C) (h z)
      ContDiff ℝ ∞ h ∧ IsPlurisubharmonicOn U (fun z => ↑(h z)) ∧
      (∀ i z, z ∈ U → Antitone (fun k => clip (u i k) z) ∧
        Tendsto (fun k => clip (u i k) z) atTop (𝓝 (clip (v i) z))) ∧
      ∀ i b, (b = v i ∨ ∃ k, b = u i k) →
        (∀ z ∈ U, -M ≤ b z - C ∧ b z - C ≤ -1) ∧
        IsPlurisubharmonicOn U (fun z => ↑(clip b z)) ∧
        (∀ z ∈ euclideanBall a s, clip b z = b z - C) ∧
        (∀ z ∈ U, t < euclideanDist z a → clip b z = h z) ∧
        ∃ f : ℕ → Cn n → ℝ,
          (∀ j, ContDiffOn ℝ ∞ (f j) U ∧ IsPlurisubharmonicOn U (fun z => ↑(f j z))) ∧
          ∀ z ∈ U, Antitone (fun j => f j z) ∧ Tendsto (fun j => f j z) atTop (𝓝 (clip b z)) ∧
            ∀ j, clip b z ≤ f j z ∧ (t < euclideanDist z a → f j z = h z)
end FourVolumes.AN05.Specs
