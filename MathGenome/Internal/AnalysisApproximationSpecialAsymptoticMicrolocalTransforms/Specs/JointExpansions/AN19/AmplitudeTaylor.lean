import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.C01_04

noncomputable section
namespace JointExpansions.AN19.AmplitudeTaylor
open AmplitudeReduction Bookkeeping CompactSymbolTransform
variable {n : ℕ}

def xidir (α : MI n) : List (E n × E n) := (coords α).map (fun v => (0,v))

def taylorTerm (p : Amplitude n) (ds : List (E n × E n)) (w : E n × E n)
    (α : MI n) (η : E n) :=
  (∏ i, (Nat.factorial (α i) : ℂ))⁻¹ *
    ((∏ i, (η i : ℂ) ^ α i) * partials (xidir α ++ ds) (transform p η) w)

def directions (μ ν : MI n) : List (E n × E n) :=
  (coords μ).map (fun v => (v,0)) ++ xidir ν

def errorIntegrand (p : Amplitude n) (N : ℕ) (μ ν : MI n) (x ξ η : E n) : ℂ :=
  mixed μ ν (transform p η) (x,ξ + η) -
    ∑ α ∈ indices n N, taylorTerm p (directions μ ν) (x,ξ) α η

def TaylorBound : Prop :=
  ∀ {n : ℕ} {X Y : Set (E n)} {m : ℝ}, IsCompact X → IsCompact Y →
    ∀ N : ℕ, 0 < N → ∀ μ ν : MI n, ∀ L : ℕ, ∃ (d : ℕ) (C : ℝ), 0 ≤ C ∧
    ∀ {p : Amplitude n} {M : ℝ}, Supported X Y m p → 0 ≤ M → Controlled d M m p →
    ∀ x ξ η, ‖errorIntegrand p N μ ν x ξ η‖ ≤
      C * M * rho ξ ^ (m - N - degree ν) * rho η ^ ((N : ℝ) + |m - N - degree ν| - L)

end JointExpansions.AN19.AmplitudeTaylor
