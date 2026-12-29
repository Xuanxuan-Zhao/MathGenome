import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.CompactSymbolTransform

noncomputable section
open MeasureTheory TopologicalSpace Filter Topology
open scoped ContDiff
namespace JointExpansions.AN19.AmplitudeReduction
open Bookkeeping CompactSymbolTransform
variable {n : ℕ}

def indices (n N : ℕ) : Finset (MI n) :=
  (Fintype.piFinset (fun _ : Fin n => Finset.range N)).filter (fun α => degree α < N)

def term (α : MI n) (p : Amplitude n) : Sym n := fun z =>
  ((-Complex.I) ^ degree α / ∏ i, (Nat.factorial (α i) : ℂ)) *
    partials ((coords α).map (fun v => ((0 : E n),0,v)) ++
      (coords α).map (fun v => ((0 : E n),v,(0 : E n)))) p (z.1,z.1,z.2)

def remainder (p : Amplitude n) (N : ℕ) : Sym n :=
  symbol p - ∑ α ∈ indices n N, term α p

def ClassicalAmplitude (U : Set (E n)) (m : ℝ) (p : Amplitude n) : Prop :=
  IsAmplitude U m p ∧ ∃ (χ : E n → ℂ) (b : ℕ → Amplitude n), SymbolCutoff χ ∧
    (∀ j, ContDiffOn ℝ ∞ (b j) (U ×ˢ U ×ˢ {ξ | ξ ≠ 0}) ∧
      ∀ x ∈ U, ∀ y ∈ U, ∀ ξ : E n, ξ ≠ 0 → ∀ r : ℝ, 0 < r →
      b j (x,y,r • ξ) = (r ^ (m - j) : ℝ) • b j (x,y,ξ)) ∧
    ∀ N : ℕ, 0 < N → IsAmplitude U (m - N)
      (fun w => p w - ∑ j ∈ Finset.range N, χ w.2.2 * b j w)

def extend (U : Set (E n)) (p : Amplitude n) : Amplitude n :=
  (U ×ˢ U ×ˢ Set.univ).indicator p

def baseSupport (p : Amplitude n) : Set (E n × E n) :=
  closure {z | ∃ ξ, p (z.1,z.2,ξ) ≠ 0}

namespace Expected

def estimates : Prop :=
  ∀ {n : ℕ} {X Y : Set (E n)} {m : ℝ}, IsCompact X → IsCompact Y →
    ∀ N : ℕ, 0 < N → ∀ μ ν : MI n, ∃ (d : ℕ) (C : ℝ), 0 ≤ C ∧
    ∀ {p : Amplitude n} {M : ℝ}, Supported X Y m p → 0 ≤ M → Controlled d M m p →
    ∀ x ξ, ‖mixed μ ν (remainder p N) (x,ξ)‖ ≤ C * M * rho ξ ^ (m - N - degree ν)

def expansion : Prop :=
  ∀ {n : ℕ} {X Y : Set (E n)} {m : ℝ} {p : Amplitude n},
    IsCompact X → IsCompact Y → Supported X Y m p →
    ∀ N : ℕ, 0 < N → IsSymbol Set.univ (m - N) (remainder p N)

def classical : Prop :=
  ∀ {n : ℕ} {X Y : Set (E n)} {m : ℝ} {p : Amplitude n},
    IsCompact X → IsCompact Y → Supported X Y m p →
    ClassicalAmplitude Set.univ m p → ClassicalSymbol Set.univ m (symbol p)

def extension : Prop :=
  ∀ {n : ℕ} {U X Y : Set (E n)} {m : ℝ} {p : Amplitude n},
    IsAmplitude U m p → IsCompact X → X ⊆ U → IsCompact Y → Y ⊆ U →
    (∀ x ∈ U, ∀ y ∈ U, ∀ ξ, p (x,y,ξ) ≠ 0 → x ∈ X ∧ y ∈ Y) →
    Supported X Y m (extend U p) ∧
    (ClassicalAmplitude U m p → ClassicalAmplitude Set.univ m (extend U p))

def localization : Prop :=
  ∀ {n : ℕ} {U : Set (E n)} {m : ℝ} {p : Amplitude n}, IsAmplitude U m p →
    ∀ S ⊆ U, IsCompact S → ∃ (X : Set (E n)) (q : Amplitude n),
      IsCompact X ∧ X ⊆ U ∧ Supported X X m q ∧
      (∀ᶠ z in 𝓝ˢ (S ×ˢ S), ∀ ξ, q (z.1,z.2,ξ) = p (z.1,z.2,ξ)) ∧
      (ClassicalAmplitude U m p → ClassicalAmplitude Set.univ m q)

def away : Prop :=
  ∀ {n : ℕ} {U : Opens (E n)} {m : ℝ} {p : Amplitude n} {K : Kernel U},
    IsAmplitude U m p → IsAmplitudeKernel p K →
    (∀ x ∈ U, (x,x) ∉ baseSupport p) → IsSmoothingKernel K

end Expected
end JointExpansions.AN19.AmplitudeReduction
