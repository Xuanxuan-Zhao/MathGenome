import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.QuantizationData
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.C01_02

noncomputable section
open MeasureTheory TopologicalSpace
open scoped ContDiff
namespace JointExpansions.AN19.CompactComposition
open Bookkeeping
variable {n : ℕ}

def Base (K : Set (E n)) (a : Sym n) : Prop :=
  ∀ x ∉ K, ∀ ξ, a (x,ξ) = 0

def baseTransform (b : Sym n) (ξ : E n) :=
  fourier (fun y => b (y,ξ))

def composeSymbol (a b : Sym n) : Sym n := fun z =>
  inverseFourier (fun η => a (z.1,z.2 + η) * baseTransform b z.2 η) z.1

def indices (n N : ℕ) : Finset (MI n) :=
  (Fintype.piFinset fun _ : Fin n => Finset.range N).filter fun α => degree α < N

def expansion (a b : Sym n) (N : ℕ) : Sym n := fun z =>
  ∑ α ∈ indices n N, mixed 0 α a z * ((-Complex.I) ^ degree α * mixed α 0 b z) /
    (∏ i, (Nat.factorial (α i) : ℂ))

def Family (K : Set (E n)) (m : ℝ) (A : Set (Sym n)) : Prop :=
  IsCompact K ∧ (∀ a ∈ A, ContDiff ℝ ∞ a ∧ Base K a) ∧
  ∀ α β, ∃ C : ℝ, 0 ≤ C ∧ ∀ a ∈ A, ∀ x ξ,
    ‖mixed α β a (x,ξ)‖ ≤ C * rho ξ ^ (m - degree β)

def Expected.exactComposition : Prop :=
  ∀ {n : ℕ} {K L : Set (E n)} {m l : ℝ} {a b : Sym n},
    IsCompact K → IsCompact L → Base K a → Base L b →
    IsSymbol Set.univ m a → IsSymbol Set.univ l b →
    (∀ x ξ, Integrable (fun η => a (x,ξ + η) * baseTransform b ξ η)) ∧
    Base K (composeSymbol a b) ∧
    ∀ {U : Opens (E n)} (u : TestSpace U) (x : E n),
      inverseFourier (fun ζ => a (x,ζ) * fourier (Op b u) ζ) x =
        Op (composeSymbol a b) u x

def Expected.uniformExpansion : Prop :=
  ∀ {n : ℕ} {K L : Set (E n)} {m l : ℝ} {A B : Set (Sym n)},
    Family K m A → Family L l B → ∀ N : ℕ,
    Family K (m + l - N)
      {r | ∃ a ∈ A, ∃ b ∈ B, r = composeSymbol a b - expansion a b N}

def Expected.symbolExpansion : Prop :=
  ∀ {n : ℕ} {K L : Set (E n)} {m l : ℝ} {a b : Sym n},
    IsCompact K → IsCompact L → Base K a → Base L b →
    IsSymbol Set.univ m a → IsSymbol Set.univ l b →
    IsSymbol Set.univ (m+l) (composeSymbol a b) ∧
    ∀ N : ℕ, IsSymbol Set.univ (m+l-N) (composeSymbol a b - expansion a b N)

end JointExpansions.AN19.CompactComposition
