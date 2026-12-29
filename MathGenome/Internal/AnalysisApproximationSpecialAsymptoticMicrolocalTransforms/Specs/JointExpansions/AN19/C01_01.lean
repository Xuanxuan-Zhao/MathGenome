import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.FourierData
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Pow.Real

noncomputable section
open Filter Topology
open scoped ContDiff
namespace JointExpansions.AN19

abbrev Sym (n : ℕ) := E n × E n → ℂ
abbrev MI (n : ℕ) := Fin n → ℕ

variable {n : ℕ}

/-- Ordered coordinate word for a multi-index. -/
def coords (α : MI n) := (List.finRange n).flatMap fun i => List.replicate (α i)
  (EuclideanSpace.single i (1 : ℝ))

def partials {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (ds : List V) (a : V → ℂ) : V → ℂ :=
  ds.foldr (fun v f z => fderiv ℝ f z v) a

def mixed : MI n → MI n → Sym n → Sym n :=
  fun α β => partials ((coords α).map (fun v => (v, 0)) ++ (coords β).map (fun v => (0, v)))

def symbolBounds : Set (E n) → ℝ → Sym n → Prop :=
  fun K m a => ∀ α β, ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ∀ ξ,
    ‖mixed α β a (x, ξ)‖ ≤ C * rho ξ ^ (m - (∑ i, β i : ℕ))

def symbolSeminorm : Set (E n) → ℝ → MI n → MI n → Sym n → ℝ :=
  fun K m α β a => ⨆ x : K, ⨆ ξ : E n,
    ‖mixed α β a (x.val, ξ)‖ / rho ξ ^ (m - (∑ i, β i : ℕ))

def IsSymbol : Set (E n) → ℝ → Sym n → Prop :=
  fun U m a => IsOpen U ∧ ContDiffOn ℝ ∞ a (U ×ˢ Set.univ) ∧
    ∀ K ⊆ U, IsCompact K → symbolBounds K m a

def UniformSymbol : Set (E n) → ℝ → Sym n → Prop :=
  fun U m a => IsOpen U ∧ ContDiffOn ℝ ∞ a (U ×ˢ Set.univ) ∧ symbolBounds U m a

def Smoothing : Set (E n) → Sym n → Prop :=
  fun U a => ∀ m, IsSymbol U m a

def IsAmplitude : Set (E n) → ℝ → (E n × E n × E n → ℂ) → Prop :=
  fun U m p => IsOpen U ∧ ContDiffOn ℝ ∞ p (U ×ˢ U ×ˢ Set.univ) ∧
    ∀ K ⊆ U, IsCompact K → ∀ L ⊆ U, IsCompact L → ∀ α γ β : MI n,
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ∀ y ∈ L, ∀ ξ,
      ‖partials ((coords α).map (fun v => (v, 0, 0)) ++
        (coords γ).map (fun v => (0, v, 0)) ++ (coords β).map (fun v => (0, 0, v)))
        p (x, y, ξ)‖ ≤ C * rho ξ ^ (m - (∑ i, β i : ℕ))

def LeadingSymbol : Set (E n) → ℝ → Sym n → Set (Sym n) :=
  fun U m a => {b | IsSymbol U m b ∧ IsSymbol U (m - 1) (a - b)}

def HomogeneousOn : Set (E n) → ℝ → Sym n → Prop :=
  fun U m a => ∀ x ∈ U, ∀ ξ : E n, ξ ≠ 0 → ∀ r : ℝ, 0 < r →
    a (x, r • ξ) = (r ^ m : ℝ) • a (x, ξ)

def SymbolCutoff : (E n → ℂ) → Prop :=
  fun χ => ContDiff ℝ ∞ χ ∧ (∀ᶠ ξ in 𝓝 0, χ ξ = 0) ∧
    ∃ R : ℝ, ∀ ξ, R < ‖ξ‖ → χ ξ = 1

def remainderSym : Sym n → (E n → ℂ) → (ℕ → Sym n) → ℕ → Sym n :=
  fun a χ b N z => a z - ∑ j ∈ Finset.range N, χ z.2 * b j z

def ClassicalExpansion : Set (E n) → ℝ → Sym n → (E n → ℂ) → (ℕ → Sym n) → Prop :=
  fun U m a χ b => IsSymbol U m a ∧ SymbolCutoff χ ∧
    (∀ j : ℕ, HomogeneousOn U (m - j) (b j) ∧
      ContDiffOn ℝ ∞ (b j) (U ×ˢ {ξ | ξ ≠ 0})) ∧
    ∀ N : ℕ, 0 < N → IsSymbol U (m - N) (remainderSym a χ b N)

def ClassicalSymbol : Set (E n) → ℝ → Sym n → Prop :=
  fun U m a => ∃ χ b, ClassicalExpansion U m a χ b

def PrincipalHomogeneous : Set (E n) → ℝ → Sym n → Sym n → Prop :=
  fun U m a p => ∃ χ b, ClassicalExpansion U m a χ b ∧
    ∀ x ∈ U, ∀ ξ, ξ ≠ 0 → p (x, ξ) = b 0 (x, ξ)

def EntrywiseSym : {p q : ℕ} → (Sym n → Prop) → (E n × E n → Matrix (Fin p) (Fin q) ℂ) → Prop :=
  fun P a => ∀ i j, P (fun z => a z i j)

namespace Expected

def mixedType := {n : ℕ} → MI n → MI n → Sym n → Sym n
def symbolBoundsType := {n : ℕ} → Set (E n) → ℝ → Sym n → Prop
def symbolSeminormType := {n : ℕ} → Set (E n) → ℝ → MI n → MI n → Sym n → ℝ
def IsSymbolType := {n : ℕ} → Set (E n) → ℝ → Sym n → Prop
def UniformSymbolType := {n : ℕ} → Set (E n) → ℝ → Sym n → Prop
def SmoothingType := {n : ℕ} → Set (E n) → Sym n → Prop
def IsAmplitudeType := {n : ℕ} → Set (E n) → ℝ → (E n × E n × E n → ℂ) → Prop
def LeadingSymbolType := {n : ℕ} → Set (E n) → ℝ → Sym n → Set (Sym n)
def HomogeneousOnType := {n : ℕ} → Set (E n) → ℝ → Sym n → Prop
def SymbolCutoffType := {n : ℕ} → (E n → ℂ) → Prop
def remainderSymType := {n : ℕ} → Sym n → (E n → ℂ) → (ℕ → Sym n) → ℕ → Sym n
def ClassicalExpansionType := {n : ℕ} → Set (E n) → ℝ → Sym n → (E n → ℂ) → (ℕ → Sym n) → Prop
def ClassicalSymbolType := {n : ℕ} → Set (E n) → ℝ → Sym n → Prop
def PrincipalHomogeneousType := {n : ℕ} → Set (E n) → ℝ → Sym n → Sym n → Prop
def EntrywiseSymType := {n : ℕ} → {p q : ℕ} → (Sym n → Prop) → (E n × E n → Matrix (Fin p) (Fin q) ℂ) → Prop

def homogeneous_vanishes : Prop :=
  ∀ {n : ℕ} {U : Set (E n)} {m : ℝ} {a : Sym n},
    HomogeneousOn U m a →
    (∀ x ∈ U, ∃ C R : ℝ, ∀ ξ, R < ‖ξ‖ → ‖a (x, ξ)‖ ≤ C * rho ξ ^ (m - 1)) →
    ∀ x ∈ U, ∀ ξ, ξ ≠ 0 → a (x, ξ) = 0

def cutoff_smoothing : Prop :=
  ∀ {n : ℕ} {U : Set (E n)} {a : Sym n} {χ ψ : E n → ℂ},
    IsOpen U → ContDiffOn ℝ ∞ a (U ×ˢ {ξ | ξ ≠ 0}) →
    SymbolCutoff χ → SymbolCutoff ψ →
    Smoothing U (fun z => χ z.2 * a z - ψ z.2 * a z)

def change_cutoff : Prop :=
  ∀ {n : ℕ} {U : Set (E n)} {m : ℝ} {a : Sym n} {χ ψ : E n → ℂ} {b : ℕ → Sym n},
    ClassicalExpansion U m a χ b → SymbolCutoff ψ → ClassicalExpansion U m a ψ b

def unique_coefficients : Prop :=
  ∀ {n : ℕ} {U : Set (E n)} {m : ℝ} {a : Sym n} {χ ψ : E n → ℂ} {b c : ℕ → Sym n},
    ClassicalExpansion U m a χ b → ClassicalExpansion U m a ψ c →
    ∀ j, ∀ x ∈ U, ∀ ξ, ξ ≠ 0 → b j (x, ξ) = c j (x, ξ)

end Expected
end JointExpansions.AN19
