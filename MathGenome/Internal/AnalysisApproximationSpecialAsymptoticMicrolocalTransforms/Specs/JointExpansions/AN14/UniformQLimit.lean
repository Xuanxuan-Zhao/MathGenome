import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.D01_BASIC
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.C02_GAUSS

noncomputable section
open Filter Topology
namespace JointExpansions.AN14.Specs

def qExponent (q : ℝ) (a : ℂ) := Complex.exp (a * Real.log q)

def qPair (q : ℝ) (p : GaussParam) : Fin 2 → ℂ :=
  ![qExponent q p.1, qExponent q p.2.1]

def qLower (q : ℝ) (p : GaussParam) : Fin 1 → ℂ := ![qExponent q p.2.2]

def qRatioBound : Prop :=
  ∀ R d : ℝ, 0 < d → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (h : ℝ), 0 < h → h ≤ 1 → ∀ (u v : ℂ), ‖u‖ ≤ R → ‖v‖ ≤ R → d ≤ v.re →
    ∀ k : ℕ, ‖(1 - Complex.exp (-(h : ℂ) * (u + k))) /
      (1 - Complex.exp (-(h : ℂ) * (v + k)))‖ ≤ 1 + C / (k + d)

def qCoeffGrowth : Prop :=
  ∀ K : Set GaussParam, IsCompact K → (∀ p ∈ K, 0 < p.2.2.re) →
    ∃ N : ℕ, ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ p ∈ K, ∀ n : ℕ,
      let q := Real.exp (-h)
      ‖basicTerm (qPair q p) (qLower q p) q 1 n‖ ≤ (n + 1 : ℝ)^N

def qCoeffLimit : Prop :=
  ∀ K : Set GaussParam, IsCompact K → (∀ p ∈ K, 0 < p.2.2.re) → ∀ n : ℕ,
    TendstoUniformlyOn (fun (q : ℝ) p => basicTerm (qPair q p) (qLower q p) q 1 n)
      (fun p => gaussCoeff p.1 p.2.1 p.2.2 n) (𝓝[<] 1) K

def uniformQLimit : Prop :=
  ∀ K : Set GaussParam, IsCompact K → (∀ p ∈ K, 0 < p.2.2.re) →
    ∀ r : ℝ, 0 ≤ r → r < 1 →
    TendstoUniformlyOn (fun (q : ℝ) (x : GaussParam × ℂ) =>
      basicPhi (qPair q x.1) (qLower q x.1) q x.2)
      (fun x => gaussF x.1.1 x.1.2.1 x.1.2.2 x.2) (𝓝[<] 1)
      (K ×ˢ Metric.closedBall 0 r)
end JointExpansions.AN14.Specs
