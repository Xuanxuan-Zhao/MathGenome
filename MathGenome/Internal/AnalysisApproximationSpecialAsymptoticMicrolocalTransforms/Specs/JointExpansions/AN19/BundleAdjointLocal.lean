import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.BundleCalculus

noncomputable section
open TopologicalSpace
open scoped ComplexConjugate
namespace JointExpansions.AN19.BundleAdjointLocal.Expected
open JointExpansions.AN19.Composition

def scalarPsi : Prop :=
  ∀ {n : ℕ} {U : Opens (E n)} {m : ℝ} {K : Kernel U}, IsPsi m K →
    ∃ D, Adjoint.StarKernel (fun _ => 1) K D ∧ IsPsi m D

def scalarClassical : Prop :=
  ∀ {n : ℕ} {U : Opens (E n)} {m : ℝ} {K : Kernel U}, IsClassicalPsi m K →
    ∃ D, Adjoint.StarKernel (fun _ => 1) K D ∧ IsClassicalPsi m D ∧
      ∀ x ∈ U, ∀ ξ, ξ ≠ 0 → ∀ c, Change.PrincipalAt K m x ξ c →
        Change.PrincipalAt D m x ξ (conj c)

def weightedLeading : Prop :=
  ∀ {n p q : ℕ} {A : SmoothAtlas n} {B : FrameBundle A q} {R : FrameBundle A p}
    (G : HermitianMetric B) (H : HermitianMetric R) (μ : PositiveDensity A)
    (i : A.Index) {K : MatrixKernel (patch A i) p q} {L : MatrixKernel (patch A i) q p},
    let W := fun x => (μ.weight i x : ℂ) • G.gram i x
    let T := fun x => (μ.weight i x : ℂ) • H.gram i x
    (∀ u v (φ : KernelTest (patch A i)), ∃ ψ : Fin p → Fin q → KernelTest (patch A i),
      (∀ c d z, ψ c d z = conj ((W z.2)⁻¹ u d * T z.1 c v * φ z.swap)) ∧
      L u v φ = ∑ c, ∑ d, conj (K c d (ψ c d))) →
    ∀ {m : ℝ} (V : Opens (E n)) (a : MatrixSym n p q), V ≤ patch A i →
      LocalMatrixSymbol V m K a →
      BundleCalculus.Leading V m L (BundleCalculus.star G H i a)

end JointExpansions.AN19.BundleAdjointLocal.Expected
