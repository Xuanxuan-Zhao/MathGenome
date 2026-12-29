import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.SobolevData

/-! AN19-C04-01. Coordinates are ambient pairs, with the punctured
cotangent domain imposed in both wavefront sets. -/
noncomputable section
open TopologicalSpace MeasureTheory
open scoped Topology
namespace JointExpansions.AN19

def rapidOn : {n : ℕ} → (E n → ℂ) → Set (E n) → Prop :=
  fun F Γ => ∀ N : ℕ, ∃ C : ℝ, ∀ ξ ∈ Γ, ‖F ξ‖ * rho ξ ^ N ≤ C

def Expected.rapidOnType := {n : ℕ} → (E n → ℂ) → Set (E n) → Prop

def weightedSquareFiniteOn : {n : ℕ} → ℝ → (E n → ℂ) → Set (E n) → Prop :=
  fun {n} s F Γ =>
    IntegrableOn (fun ξ => rho ξ ^ (2 * s) * ‖F ξ‖ ^ 2) Γ (euclideanVolume n)

def Expected.weightedSquareFiniteOnType := {n : ℕ} → ℝ → (E n → ℂ) → Set (E n) → Prop

def smoothRegularAt : {n : ℕ} → {Ω : Opens (E n)} → DistributionSpace Ω → E n × E n → Prop :=
  fun {n} {Ω} u q =>
    ∃ χ : TestSpace Ω, (∀ᶠ x in 𝓝 q.1, χ x = 1) ∧
      ∃ Γ : Set (E n), JointAnalysis.AN11.IsOpenCone Γ ∧ q.2 ∈ Γ ∧
        rapidOn (localizedFourier u χ) Γ

def Expected.smoothRegularAtType := {n : ℕ} → {Ω : Opens (E n)} → DistributionSpace Ω → E n × E n → Prop

def sobolevRegularAt : {n : ℕ} → {Ω : Opens (E n)} → ℝ → DistributionSpace Ω → E n × E n → Prop :=
  fun {n} {Ω} s u q =>
    ∃ χ : TestSpace Ω, (∀ᶠ x in 𝓝 q.1, χ x = 1) ∧
      ∃ Γ : Set (E n), JointAnalysis.AN11.IsOpenCone Γ ∧ q.2 ∈ Γ ∧
        weightedSquareFiniteOn s (localizedFourier u χ) Γ

def Expected.sobolevRegularAtType := {n : ℕ} → {Ω : Opens (E n)} → ℝ → DistributionSpace Ω → E n × E n → Prop

def smoothWavefrontSet : {n : ℕ} → {Ω : Opens (E n)} → DistributionSpace Ω → Set (E n × E n) :=
  fun u => JointAnalysis.AN11.wavefrontSet u

def Expected.smoothWavefrontSetType := {n : ℕ} → {Ω : Opens (E n)} → DistributionSpace Ω → Set (E n × E n)

def sobolevWavefrontSet : {n : ℕ} → {Ω : Opens (E n)} → ℝ → DistributionSpace Ω → Set (E n × E n) :=
  fun {_} {Ω} s u => {q | q.1 ∈ Ω ∧ q.2 ≠ 0 ∧ ¬ sobolevRegularAt s u q}

def Expected.sobolevWavefrontSetType := {n : ℕ} → {Ω : Opens (E n)} → ℝ → DistributionSpace Ω → Set (E n × E n)

def microlocallySmoothOn : {n : ℕ} → {Ω : Opens (E n)} → DistributionSpace Ω → Set (E n × E n) → Prop :=
  fun u A => ∀ q ∈ A, smoothRegularAt u q

def Expected.microlocallySmoothOnType := {n : ℕ} → {Ω : Opens (E n)} → DistributionSpace Ω → Set (E n × E n) → Prop

def microlocallySobolevOn : {n : ℕ} → {Ω : Opens (E n)} → ℝ → DistributionSpace Ω → Set (E n × E n) → Prop :=
  fun s u A => ∀ q ∈ A, sobolevRegularAt s u q

def Expected.microlocallySobolevOnType := {n : ℕ} → {Ω : Opens (E n)} → ℝ → DistributionSpace Ω → Set (E n × E n) → Prop

def symbolConditionAtInfinity : {n : ℕ} → Set (E n × E n) → (E n → E n → Prop) → Prop :=
  fun A P => ∃ R : ℝ, 0 < R ∧ ∀ q ∈ A, R ≤ ‖q.2‖ → P q.1 q.2

def Expected.symbolConditionAtInfinityType := {n : ℕ} → Set (E n × E n) → (E n → E n → Prop) → Prop

def Expected.rapidOn_iff_an11 : Prop :=
  ∀ {n : ℕ} {Ω : Opens (E n)} (u : DistributionSpace Ω) (χ : TestSpace Ω)
    (Γ : Set (E n)), JointAnalysis.AN11.IsOpenCone Γ →
      (rapidOn (localizedFourier u χ) Γ ↔
        JointAnalysis.AN11.RapidDecayOn (JointAnalysis.AN11.localizedFourier u χ) Γ)

def Expected.notMem_smoothWavefrontSet_iff : Prop :=
  ∀ {n : ℕ} {Ω : Opens (E n)} (u : DistributionSpace Ω)
    (q : E n × E n), q.1 ∈ Ω → q.2 ≠ 0 →
      (q ∉ smoothWavefrontSet u ↔ smoothRegularAt u q)

def Expected.notMem_sobolevWavefrontSet_iff : Prop :=
  ∀ {n : ℕ} {Ω : Opens (E n)} (s : ℝ) (u : DistributionSpace Ω)
    (q : E n × E n), q.1 ∈ Ω → q.2 ≠ 0 →
      (q ∉ sobolevWavefrontSet s u ↔ sobolevRegularAt s u q)

end JointExpansions.AN19
