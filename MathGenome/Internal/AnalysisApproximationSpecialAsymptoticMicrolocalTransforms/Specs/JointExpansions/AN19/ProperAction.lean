import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.OperatorData
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.KernelLimit

noncomputable section
open TopologicalSpace Filter Topology
open scoped ContDiff
open P102.U4 (SmoothFunctions testToSmooth smoothCutoffProduct)
namespace JointExpansions.AN19.ProperAction

variable {n : ℕ} {U : Opens (E n)}

def DiagonalCutoff (U : Opens (E n)) (b : E n × E n → ℂ) : Prop :=
  ContDiffOn ℝ ∞ b (kernelDomain U : Set _) ∧
  (∀ x ∈ U, ∀ᶠ z in 𝓝 (x,x), b z = 1) ∧
  ∀ C : Set (E n), C ⊆ U → IsCompact C →
    ∃ D : Set (E n), D ⊆ U ∧ IsCompact D ∧
      ∀ z ∈ kernelDomain U, b z ≠ 0 →
        (z.1 ∈ C → z.2 ∈ D) ∧ (z.2 ∈ C → z.1 ∈ D)

def cut (b : E n × E n → ℂ) (a : Sym n) (w : E n × E n × E n) :=
  b (w.1,w.2.1) * a (w.1,w.2.2)

def Localizes (m : ℝ) (R : Set (E n × E n)) (B : TestSpace U → TestSpace U → ℂ) : Prop :=
  ∀ χ : TestSpace U, ∃ ψ : TestSpace U,
    (∀ z ∈ R, z.1 ∈ tsupport χ → ∀ᶠ y in 𝓝 z.2, ψ y = 1) ∧
    (∀ u v : TestSpace U,
      B u (smoothCutoffProduct χ (testToSmooth ℂ v)) =
      B (smoothCutoffProduct ψ (testToSmooth ℂ u)) (smoothCutoffProduct χ (testToSmooth ℂ v))) ∧
    ∃ a : Sym n, IsSymbol Set.univ m a ∧
      (∀ x ∉ tsupport χ, ∀ ξ, a (x,ξ) = 0) ∧
      ∀ (u v : TestSpace (n := n) ⊤),
        B (P102.U4.coefficientTestProduct ⟨u,u.contDiff.contDiffOn⟩ ψ)
          (P102.U4.coefficientTestProduct ⟨v,v.contDiff.contDiffOn⟩ χ) = testPairing (Op a u) v

def Acts (B : TestSpace U → TestSpace U → ℂ)
    (P : SmoothFunctions ℂ U →L[ℂ] SmoothFunctions ℂ U)
    (T : TestSpace U →L[ℂ] TestSpace U) : Prop :=
  (∀ u v, B u v = testPairing (T u) v) ∧
  (∀ u, P (testToSmooth ℂ u) = testToSmooth ℂ (T u)) ∧
  ∀ C : Set (E n), C ⊆ U → IsCompact C →
    ∃ D : Set (E n), D ⊆ U ∧ IsCompact D ∧
      ∀ u : TestSpace U, tsupport u ⊆ C → tsupport (T u) ⊆ D

namespace Expected

def cutoff : Prop :=
  ∀ {n : ℕ} (U : Opens (E n)), ∃ b, DiagonalCutoff U b

def quantize : Prop :=
  ∀ {n : ℕ} {U : Opens (E n)} {m : ℝ} {a : Sym n}, IsSymbol U m a →
    ∀ b, DiagonalCutoff U b → ∃ K : Kernel U, IsAmplitudeKernel (cut b a) K ∧
      IsProperPsi m K ∧ HasLeftSymbol m K a

def unique : Prop :=
  ∀ {n : ℕ} {U : Opens (E n)} {m : ℝ} {a : Sym n} {K L : Kernel U},
    HasLeftSymbol m K a → HasLeftSymbol m L a → IsSmoothingKernel (K - L)

def localization : Prop :=
  ∀ {n : ℕ} {U : Opens (E n)} {m : ℝ} {K : Kernel U},
    IsProperPsi m K → Localizes m (kernelSupport K) (kernelAction K) ∧
      Localizes m (Prod.swap ⁻¹' kernelSupport K) (flip (kernelAction K))

def actions : Prop :=
  ∀ {n : ℕ} {U : Opens (E n)} {m : ℝ} {K : Kernel U}, IsProperPsi m K →
    ∃ P Q T S, Acts (kernelAction K) P T ∧ Acts (flip (kernelAction K)) Q S ∧
      (∀ f (v : TestSpace U), testPairing (P f).val v = testPairing f.val (S v)) ∧
      (∀ f (v : TestSpace U), testPairing (Q f).val v = testPairing f.val (T v)) ∧
      ∃ A B : DistributionSpace U →L[ℂ] DistributionSpace U,
        (∀ u v, A u v = u (S v)) ∧ (∀ u v, B u v = u (T v))

end Expected
end JointExpansions.AN19.ProperAction
