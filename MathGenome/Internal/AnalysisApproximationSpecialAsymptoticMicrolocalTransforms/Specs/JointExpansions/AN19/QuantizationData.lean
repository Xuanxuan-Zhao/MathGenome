import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.DistributionData
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.C01_01

noncomputable section
open Filter Topology TopologicalSpace MeasureTheory
open scoped ContDiff
namespace JointExpansions.AN19

/-- Evaluate on U. The ambient function of u is its zero extension. -/
def Op : {n : ℕ} → {U : Opens (E n)} → Sym n → TestSpace U → E n → ℂ :=
  fun a u x => inverseFourier (fun ξ => a (x, ξ) * fourier u ξ) x

def Expected.OpType := {n : ℕ} → {U : Opens (E n)} → Sym n → TestSpace U → E n → ℂ

def kernelDomain : {n : ℕ} → Opens (E n) → Opens (E n × E n) :=
  fun U => ⟨(U : Set _) ×ˢ (U : Set _), U.isOpen.prod U.isOpen⟩

def Expected.kernelDomainType := {n : ℕ} → Opens (E n) → Opens (E n × E n)

abbrev KernelTest : {n : ℕ} → Opens (E n) → Type :=
  fun U => TestFunction (kernelDomain U) ℂ ⊤

def Expected.KernelTestType := {n : ℕ} → Opens (E n) → Type

abbrev Kernel : {n : ℕ} → Opens (E n) → Type :=
  fun U => KernelTest U →L[ℂ] ℂ

def Expected.KernelType := {n : ℕ} → Opens (E n) → Type

/-- Output test v times input u, with bilinear distribution duality. -/
def kernelTensor : {n : ℕ} → {U : Opens (E n)} → TestSpace U → TestSpace U → KernelTest U :=
  fun {n} {U} v u => by
    let f := fun z : E n × E n => v z.1 * u z.2
    have hs : tsupport f ⊆ tsupport v ×ˢ tsupport u := by
      apply closure_minimal _ ((isClosed_tsupport _).prod (isClosed_tsupport _))
      intro z hz
      change v z.1 * u z.2 ≠ 0 at hz
      exact ⟨subset_tsupport v (left_ne_zero_of_mul hz),
        subset_tsupport u (right_ne_zero_of_mul hz)⟩
    exact ⟨f, (v.contDiff.comp contDiff_fst).mul (u.contDiff.comp contDiff_snd),
      (IsCompact.prod v.hasCompactSupport u.hasCompactSupport).of_isClosed_subset
        (isClosed_tsupport f) hs,
      hs.trans (Set.prod_mono v.tsupport_subset u.tsupport_subset)⟩

def Expected.kernelTensorType := {n : ℕ} → {U : Opens (E n)} → TestSpace U → TestSpace U → KernelTest U

def kernelAction : {n : ℕ} → {U : Opens (E n)} → Kernel U → TestSpace U → TestSpace U → ℂ :=
  fun K u v => K (kernelTensor v u)

def Expected.kernelActionType := {n : ℕ} → {U : Opens (E n)} → Kernel U → TestSpace U → TestSpace U → ℂ

def kernelPairing : {n : ℕ} → {U : Opens (E n)} → (E n × E n → ℂ) → KernelTest U → ℂ :=
  fun {n} {_} k φ =>
    ∫ z, k z * φ z ∂(euclideanVolume n).prod (euclideanVolume n)

def Expected.kernelPairingType := {n : ℕ} → {U : Opens (E n)} → (E n × E n → ℂ) → KernelTest U → ℂ

def IsSmoothingKernel : {n : ℕ} → {U : Opens (E n)} → Kernel U → Prop :=
  fun {_} {U} K => ∃ k, ContDiffOn ℝ ∞ k (kernelDomain U : Set _) ∧
    ∀ φ : KernelTest U, K φ = kernelPairing k φ

def Expected.IsSmoothingKernelType := {n : ℕ} → {U : Opens (E n)} → Kernel U → Prop

def FrequencyCutoff : {n : ℕ} → (E n → ℂ) → Prop :=
  fun χ => ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ ∀ᶠ ξ in 𝓝 0, χ ξ = 1

def Expected.FrequencyCutoffType := {n : ℕ} → (E n → ℂ) → Prop

def cutoffKernel : {n : ℕ} → (E n × E n × E n → ℂ) → (E n → ℂ) → ℝ → E n × E n → ℂ :=
  fun p χ ε z =>
    inverseFourier (fun ξ => p (z.1, z.2, ξ) * χ (ε • ξ)) (z.1 - z.2)

def Expected.cutoffKernelType := {n : ℕ} → (E n × E n × E n → ℂ) → (E n → ℂ) → ℝ → E n × E n → ℂ

def CutoffConverges : {n : ℕ} → {U : Opens (E n)} → (E n × E n × E n → ℂ) → (E n → ℂ) → Kernel U → Prop :=
  fun {_} {U} p χ K => ∀ φ : KernelTest U,
    Tendsto (fun ε => kernelPairing (cutoffKernel p χ ε) φ) (𝓝[>] 0) (𝓝 (K φ))

def Expected.CutoffConvergesType := {n : ℕ} → {U : Opens (E n)} → (E n × E n × E n → ℂ) → (E n → ℂ) → Kernel U → Prop

def IsAmplitudeKernel : {n : ℕ} → {U : Opens (E n)} → (E n × E n × E n → ℂ) → Kernel U → Prop :=
  fun p K => ∀ χ, FrequencyCutoff χ → CutoffConverges p χ K

def Expected.IsAmplitudeKernelType := {n : ℕ} → {U : Opens (E n)} → (E n × E n × E n → ℂ) → Kernel U → Prop

end JointExpansions.AN19
