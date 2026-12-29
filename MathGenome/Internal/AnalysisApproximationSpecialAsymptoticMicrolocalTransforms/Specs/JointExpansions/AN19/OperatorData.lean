import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.QuantizationData

noncomputable section
open TopologicalSpace
open scoped ContDiff
namespace JointExpansions.AN19

/-- Distribution support relative to U × U. -/
def kernelSupport : {n : ℕ} → {U : Opens (E n)} → Kernel U → Set (E n × E n) :=
  fun {n} {U} K =>
    (kernelDomain U : Set _) \ ⋃₀ {W : Set (E n × E n) | IsOpen W ∧
      W ⊆ kernelDomain U ∧ ∀ φ : KernelTest U, tsupport φ ⊆ W → K φ = 0}

def Expected.kernelSupportType := {n : ℕ} → {U : Opens (E n)} → Kernel U → Set (E n × E n)

/-- Compact inverse images for each of the two restricted projections. -/
def ProperlySupported : {n : ℕ} → {U : Opens (E n)} → Kernel U → Prop :=
  fun {n} {U} K => ∀ C : Set (E n), C ⊆ U → IsCompact C →
    IsCompact (kernelSupport K ∩ Prod.fst ⁻¹' C) ∧
    IsCompact (kernelSupport K ∩ Prod.snd ⁻¹' C)

def Expected.ProperlySupportedType := {n : ℕ} → {U : Opens (E n)} → Kernel U → Prop

def SmoothOffDiagonal : {n : ℕ} → {U : Opens (E n)} → Kernel U → Prop :=
  fun {n} {U} K =>
    let W := {z : E n × E n | z ∈ kernelDomain U ∧ z.1 ≠ z.2}
    ∃ k, ContDiffOn ℝ ∞ k W ∧
      ∀ φ : KernelTest U, tsupport φ ⊆ W → K φ = kernelPairing k φ

def Expected.SmoothOffDiagonalType := {n : ℕ} → {U : Opens (E n)} → Kernel U → Prop

/-- The ambient test already vanishes outside the smaller product open. -/
def extendKernelTest : {n : ℕ} → {U : Opens (E n)} → {V : Opens (E n)} → V ≤ U → KernelTest V → KernelTest U :=
  fun h φ => ⟨φ, φ.contDiff, φ.hasCompactSupport,
    φ.tsupport_subset.trans (Set.prod_mono h h)⟩

def Expected.extendKernelTestType := {n : ℕ} → {U : Opens (E n)} → {V : Opens (E n)} → V ≤ U → KernelTest V → KernelTest U

def KernelRestriction : {n : ℕ} → {U : Opens (E n)} → {V : Opens (E n)} → Kernel U → Kernel V → Prop :=
  fun {_} {U} {V} K L => ∃ h : V ≤ U, ∀ φ : KernelTest V,
    K (extendKernelTest h φ) = L φ

def Expected.KernelRestrictionType := {n : ℕ} → {U : Opens (E n)} → {V : Opens (E n)} → Kernel U → Kernel V → Prop

/-- Exact local amplitude representation on squares around diagonal points. -/
def IsPsi : {n : ℕ} → {U : Opens (E n)} → ℝ → Kernel U → Prop :=
  fun {n} {U} m K => SmoothOffDiagonal K ∧
    ∀ x ∈ U, ∃ (V : Opens (E n)), x ∈ V ∧ ∃ (L : Kernel V),
      KernelRestriction K L ∧ ∃ p, IsAmplitude V m p ∧ IsAmplitudeKernel p L

def Expected.IsPsiType := {n : ℕ} → {U : Opens (E n)} → ℝ → Kernel U → Prop

def IsProperPsi : {n : ℕ} → {U : Opens (E n)} → ℝ → Kernel U → Prop :=
  fun m K => IsPsi m K ∧ ProperlySupported K

def Expected.IsProperPsiType := {n : ℕ} → {U : Opens (E n)} → ℝ → Kernel U → Prop

def IsPsiMinusInfinity : {n : ℕ} → {U : Opens (E n)} → Kernel U → Prop :=
  fun K => ∀ m : ℝ, IsPsi m K

def Expected.IsPsiMinusInfinityType := {n : ℕ} → {U : Opens (E n)} → Kernel U → Prop

/-- Left quantization on this open, up to a smooth kernel. -/
def HasLeftSymbol : {n : ℕ} → {U : Opens (E n)} → ℝ → Kernel U → Sym n → Prop :=
  fun {_} {U} m K a => IsSymbol U m a ∧ ∃ A : Kernel U,
    IsAmplitudeKernel (fun z => a (z.1, z.2.2)) A ∧ IsSmoothingKernel (K - A)

def Expected.HasLeftSymbolType := {n : ℕ} → {U : Opens (E n)} → ℝ → Kernel U → Sym n → Prop

def HasLocalLeftSymbol : {n : ℕ} → {U : Opens (E n)} → Opens (E n) → ℝ → Kernel U → Sym n → Prop :=
  fun V m K a => ∃ L : Kernel V, KernelRestriction K L ∧ HasLeftSymbol m L a

def Expected.HasLocalLeftSymbolType := {n : ℕ} → {U : Opens (E n)} → Opens (E n) → ℝ → Kernel U → Sym n → Prop

def IsClassicalPsi : {n : ℕ} → {U : Opens (E n)} → ℝ → Kernel U → Prop :=
  fun {n} {U} m K => IsPsi m K ∧ ∀ x ∈ U,
    ∃ (V : Opens (E n)), x ∈ V ∧ ∃ a, HasLocalLeftSymbol V m K a ∧ ClassicalSymbol V m a

def Expected.IsClassicalPsiType := {n : ℕ} → {U : Opens (E n)} → ℝ → Kernel U → Prop

abbrev MatrixKernel : {n : ℕ} → Opens (E n) → ℕ → ℕ → Type :=
  fun U p q => Matrix (Fin p) (Fin q) (Kernel U)

def Expected.MatrixKernelType := {n : ℕ} → Opens (E n) → ℕ → ℕ → Type

/-- Complex bilinear pairing with vector input and output tests. -/
def matrixKernelAction : {n : ℕ} → {U : Opens (E n)} → {p q : ℕ} → MatrixKernel U p q → (Fin q → TestSpace U) → (Fin p → TestSpace U) → ℂ :=
  fun K u v => ∑ i, ∑ j, kernelAction (K i j) (u j) (v i)

def Expected.matrixKernelActionType := {n : ℕ} → {U : Opens (E n)} → {p q : ℕ} → MatrixKernel U p q → (Fin q → TestSpace U) → (Fin p → TestSpace U) → ℂ

/-- Apply order, properness, smoothing or classicality componentwise. -/
def EntrywiseKernel : {n : ℕ} → {U : Opens (E n)} → {p q : ℕ} → (Kernel U → Prop) → MatrixKernel U p q → Prop :=
  fun P K => ∀ i j, P (K i j)

def Expected.EntrywiseKernelType := {n : ℕ} → {U : Opens (E n)} → {p q : ℕ} → (Kernel U → Prop) → MatrixKernel U p q → Prop

def HasMatrixLeftSymbol : {n : ℕ} → {U : Opens (E n)} → {p q : ℕ} → ℝ → MatrixKernel U p q → (E n × E n → Matrix (Fin p) (Fin q) ℂ) → Prop :=
  fun m K a => ∀ i j, HasLeftSymbol m (K i j) (fun z => a z i j)

def Expected.HasMatrixLeftSymbolType := {n : ℕ} → {U : Opens (E n)} → {p q : ℕ} → ℝ → MatrixKernel U p q → (E n × E n → Matrix (Fin p) (Fin q) ℂ) → Prop

end JointExpansions.AN19
