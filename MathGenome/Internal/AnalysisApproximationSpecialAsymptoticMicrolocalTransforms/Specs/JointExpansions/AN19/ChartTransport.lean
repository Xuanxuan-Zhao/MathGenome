import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.ManifoldData

noncomputable section
open scoped ContDiff
namespace JointExpansions.AN19.ChartTransport

def Weights {n : ℕ} (A : SmoothAtlas n) (i : A.Index) (f g : A.Base → ℂ) : Prop :=
  HasCompactSupport f ∧ tsupport f ⊆ (A.chart i).source ∧
  HasCompactSupport g ∧ tsupport g ⊆ (A.chart i).source ∧
  (∀ j, ContDiffOn ℝ ∞ (f ∘ (A.chart j).symm) (patch A j : Set _)) ∧
  (∀ j, ContDiffOn ℝ ∞ (g ∘ (A.chart j).symm) (patch A j : Set _))

def Lifted {n q : ℕ} {A : SmoothAtlas n} (D : FrameBundle A q) (i : A.Index)
    (f g : A.Base → ℂ) (K : Kernel (patch A i)) (T : BundleKernel D D) : Prop :=
  ∀ j l a b (φ : RectangleTest (patch A j) (patch A l)),
    ∃ ψ : Fin q → Fin q → KernelTest (patch A i),
      (∀ c d, ⇑(ψ c d) = (overlap A j i ×ˢ overlap A l i).indicator (fun z =>
        D.S j i z.1 a c * D.S i l (transition A l i z.2) d b *
        (φ (transition A j i z.1, transition A l i z.2) *
          f ((A.chart j).symm (transition A j i z.1)) *
          g ((A.chart l).symm (transition A l i z.2))) *
        (absJacobian (transition A j i) z.1 : ℂ))) ∧
      T.val j l a b φ = ∑ c, K (ψ c c)

def Expected.exists_lift : Prop :=
  ∀ {n q : ℕ} {A : SmoothAtlas n} (D : FrameBundle A q) (i : A.Index)
    (f g : A.Base → ℂ), Weights A i f g → BundleKernel D D →
    ∀ K : Kernel (patch A i), ∃ T : BundleKernel D D, Lifted D i f g K T

end JointExpansions.AN19.ChartTransport
