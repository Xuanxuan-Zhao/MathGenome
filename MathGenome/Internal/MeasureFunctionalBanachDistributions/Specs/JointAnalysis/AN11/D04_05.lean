import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.SectionGlue
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.OpenVectorKernel

namespace JointAnalysis.AN11.ManifoldKernelSpec
open ManifoldTestsSpec
universe u

def Elementary {A D : Atlas} {R S : Type} [Fintype R] [Fintype S]
    {B : Transitions A R} {C : Transitions D S}
    (f : tests B) (g : tests C) (h : tests (external B C)) : Prop :=
  ∀ i j x y r s, h.val (i,j) (x,y) (r,s) = f.val i x r * g.val j y s

def Kernel : Prop :=
  ∀ {A D : Atlas} {R S : Type} [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]
    (B : Transitions A R) (C : Transitions D S), IsBundle B → IsBundle C →
    ∀ {E : Type u} [AddCommGroup E] [Module ℂ E] [UniformSpace E]
      [IsUniformAddGroup E] [PolynormableSpace ℂ E] [T2Space E] [CompleteSpace E]
      (F : tests B →ₗ[ℂ] tests C →ₗ[ℂ] E),
    (∀ g, Continuous fun f => F f g) → (∀ f, Continuous (F f)) →
    (∀ f : tests B, ∀ g : tests C, ∃ h, Elementary f g h) ∧
    ∃! T : tests (external B C) →L[ℂ] E,
      ∀ f g h, Elementary f g h → T h = F f g

end JointAnalysis.AN11.ManifoldKernelSpec
