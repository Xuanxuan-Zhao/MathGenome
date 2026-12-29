import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.C01_04

noncomputable section
open TopologicalSpace
namespace JointExpansions.AN19.Weyl
open Bookkeeping CompactSymbolTransform AmplitudeReduction
variable {n : ℕ}

def amplitude (a : Sym n) : Amplitude n :=
  fun w => a ((2:ℝ)⁻¹ • (w.1 + w.2.1), w.2.2)

def correction (a : Sym n) (α : MI n) : Sym n := fun z =>
  ((2:ℂ)⁻¹ ^ degree α * ((-Complex.I) ^ degree α /
    ∏ i, (Nat.factorial (α i) : ℂ))) *
    partials ((coords α).map (fun v => ((0 : E n),v)) ++
      (coords α).map (fun v => (v,(0 : E n)))) a z

def differential (α : MI n) (u : E n → ℂ) : E n → ℂ :=
  (List.finRange n |>.flatMap fun i => List.replicate (α i) i).foldr D u

def polynomial (M : ℕ) (c : MI n → E n → ℂ) : Sym n :=
  fun z => ∑ α ∈ indices n (M+1), c α z.1 * ∏ j, (z.2 j : ℂ) ^ α j

def position (u : E 1 → ℂ) (x : E 1) := (x 0 : ℂ) * u x

def xXi : Sym 1 := fun z => (z.1 0 : ℂ) * (z.2 0 : ℂ)

namespace Expected

def localExpansion : Prop :=
  ∀ {n : ℕ} {U : Opens (E n)} {m : ℝ} {a : Sym n},
  Convex ℝ (U : Set (E n)) → IsSymbol U m a →
  IsAmplitude U m (amplitude a) ∧ ∃ K : Kernel U, IsAmplitudeKernel (amplitude a) K ∧
  ∀ V : Set (E n), IsOpen V → IsCompact (closure V) → closure V ⊆ U →
    ∃ b : Sym n, IsSymbol V m b ∧
      (∀ u v : TestSpace U, tsupport u ⊆ V → tsupport v ⊆ V →
        kernelAction K u v = testPairing (Op b u) v) ∧
      (∀ N : ℕ, 0 < N → IsSymbol V (m - N)
        (b - ∑ α ∈ indices n N, correction a α)) ∧
      IsSymbol V (m - 1) (b - a)

def differentialAction : Prop :=
  ∀ {n : ℕ} {U : Opens (E n)} (M : ℕ) (c : MI n → E n → ℂ)
    (u : TestSpace U) (x : E n), Op (polynomial M c) u x =
      ∑ α ∈ indices n (M+1), c α x * differential α u x

def symmetricAction : Prop :=
  ∀ U : Opens (E 1), ∃ K : Kernel U, IsAmplitudeKernel (amplitude xXi) K ∧
    ∀ u v : TestSpace U,
      kernelAction K u v = testPairing (fun x => (position (D 0 u) x +
        D 0 (position u) x) / 2) v ∧
      kernelAction K u v = testPairing (fun x => position (D 0 u) x +
        (2 * Complex.I)⁻¹ * u x) v

end Expected
end JointExpansions.AN19.Weyl
