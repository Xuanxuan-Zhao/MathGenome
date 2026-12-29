import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.HalfSpace
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.QuantizationData

/-! AN19 D01-01. The ambient dimension is n + 1, with n possibly zero.
All base derivatives use the closed side, independently of any values at t < 0. -/
noncomputable section
open Filter Topology MeasureTheory
open scoped ContDiff
namespace JointExpansions.AN19.Transmission

open Flat

def closedPartials : {n : ℕ} → List (E (n + 1) × E (n + 1)) → Sym (n + 1) → Sym (n + 1) :=
  fun {n} ds p => ds.foldr (fun v f z =>
    fderivWithin ℝ f (Xclosed n ×ˢ Set.univ) z v) p

def Expected.closedPartialsType := {n : ℕ} → List (E (n + 1) × E (n + 1)) → Sym (n + 1) → Sym (n + 1)

def closedMixed : {n : ℕ} → MI (n + 1) → MI (n + 1) → Sym (n + 1) → Sym (n + 1) :=
  fun α β => closedPartials
    ((coords α).map (fun v => (v, 0)) ++ (coords β).map (fun v => (0, v)))

def Expected.closedMixedType := {n : ℕ} → MI (n + 1) → MI (n + 1) → Sym (n + 1) → Sym (n + 1)

def IsClosedSymbol : {n : ℕ} → ℤ → Sym (n + 1) → Prop :=
  fun {n} m p => ContDiffOn ℝ ∞ p (Xclosed n ×ˢ Set.univ) ∧
    ∀ K ⊆ Xclosed n, IsCompact K → ∀ α β : MI (n + 1),
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ∀ ξ,
        ‖closedMixed α β p (x, ξ)‖ ≤ C * rho ξ ^ ((m : ℝ) - (∑ i, β i : ℕ))

def Expected.IsClosedSymbolType := {n : ℕ} → ℤ → Sym (n + 1) → Prop

/-- The same closed-side estimates apply to every full remainder. -/
def ClosedExpansion : {n : ℕ} → ℤ → Sym (n + 1) → (E (n + 1) → ℂ) → (ℕ → Sym (n + 1)) → Prop :=
  fun {n} m p χ b => IsClosedSymbol m p ∧ SymbolCutoff χ ∧
    (∀ j : ℕ, HomogeneousOn (Xclosed n) ((m : ℝ) - j) (b j) ∧
      ContDiffOn ℝ ∞ (b j) (Xclosed n ×ˢ {ξ | ξ ≠ 0})) ∧
    ∀ N : ℕ, 0 < N → IsClosedSymbol (m - N) (remainderSym p χ b N)

def Expected.ClosedExpansionType := {n : ℕ} → ℤ → Sym (n + 1) → (E (n + 1) → ℂ) → (ℕ → Sym (n + 1)) → Prop

def ClosedClassical : {n : ℕ} → ℤ → Sym (n + 1) → Prop :=
  fun m p => ∃ χ b, ClosedExpansion m p χ b

def Expected.ClosedClassicalType := {n : ℕ} → ℤ → Sym (n + 1) → Prop

/-- Apply the tangential frequency derivatives first, then the inward t derivatives. -/
def normalJet : {n : ℕ} → ℕ → MI n → Sym (n + 1) → E n → ℝ → ℂ :=
  fun {n} k α b y τ =>
    closedPartials (List.replicate k (point (0 : E n) 1, 0) ++
      (coords α).map (fun v => (0, point v 0))) b (point y 0, point (0 : E n) τ)

def Expected.normalJetType := {n : ℕ} → ℕ → MI n → Sym (n + 1) → E n → ℝ → ℂ

def Parity : {n : ℕ} → ℤ → (ℕ → Sym (n + 1)) → Prop :=
  fun {n} m b => ∀ (y : E n) (α : MI n) (k j : ℕ),
    normalJet k α (b j) y (-1) =
      (-1 : ℂ) ^ (m - (j : ℤ) - ((∑ i, α i : ℕ) : ℤ)) * normalJet k α (b j) y 1

def Expected.ParityType := {n : ℕ} → ℤ → (ℕ → Sym (n + 1)) → Prop

def Transmitting : {n : ℕ} → ℤ → Sym (n + 1) → Prop :=
  fun m p => ∃ χ b, ClosedExpansion m p χ b ∧ Parity m b

def Expected.TransmittingType := {n : ℕ} → ℤ → Sym (n + 1) → Prop

def cutoffTruncation : {n : ℕ} → Sym (n + 1) → (E (n + 1) → ℂ) → ℝ → (E (n + 1) → ℂ) → ↥(X n) → ℂ :=
  fun {n} p χ ε u => rPlus (fun x =>
    ∫ z, cutoffKernel (fun w => p (w.1, w.2.2)) χ ε (x, z) *
      ePlus (rPlus u) z ∂euclideanVolume (n + 1))

def Expected.cutoffTruncationType := {n : ℕ} → Sym (n + 1) → (E (n + 1) → ℂ) → ℝ → (E (n + 1) → ℂ) → ↥(X n) → ℂ

/-- Graph of the interior action on closed-side inputs. Existence of the limit and
smooth extendibility of the output are separate conclusions. -/
def TruncatedAction : {n : ℕ} → Sym (n + 1) → (E (n + 1) → ℂ) → (↥(X n) → ℂ) → Prop :=
  fun p u v => ∀ χ, FrequencyCutoff χ → ∀ x,
    Tendsto (fun ε => cutoffTruncation p χ ε u x) (𝓝[>] 0) (𝓝 (v x))

def Expected.TruncatedActionType := {n : ℕ} → Sym (n + 1) → (E (n + 1) → ℂ) → (↥(X n) → ℂ) → Prop

end JointExpansions.AN19.Transmission
