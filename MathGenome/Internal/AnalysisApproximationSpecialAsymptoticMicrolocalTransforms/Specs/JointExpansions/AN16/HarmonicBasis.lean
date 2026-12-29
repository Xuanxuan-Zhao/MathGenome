import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.SphereCalculus
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.HarmonicAlgebra
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.l2Space

noncomputable section
open MeasureTheory
namespace JointExpansions.AN16

abbrev SphereL2 := Lp ℂ 2 sphereAreaProb

def harmonicL2 (l : ℕ) : Submodule ℂ SphereL2 where
  carrier := {u | ∃ f ∈ sphericalHarmonics l, ⇑u =ᵐ[sphereAreaProb] f}
  zero_mem' := ⟨0, Submodule.zero_mem _, Lp.coeFn_zero ..⟩
  add_mem' := by
    rintro u v ⟨f,hf,hu⟩ ⟨g,hg,hv⟩
    exact ⟨f+g, Submodule.add_mem _ hf hg, (Lp.coeFn_add u v).trans (hu.add hv)⟩
  smul_mem' := by
    rintro c u ⟨f,hf,hu⟩
    exact ⟨c • f, Submodule.smul_mem _ c hf, (Lp.coeFn_smul c u).trans
      (hu.mono fun x hx => congrArg (c • ·) hx)⟩

namespace Expected.HarmonicBasis

def total : Prop :=
  IsHilbertSum ℂ (fun l => harmonicL2 l) (fun l => (harmonicL2 l).subtypeₗᵢ)

def dimension : Prop := ∀ l, Module.finrank ℂ (harmonicL2 l) = 2*l+1

def uniform : Prop := ∀ f : C(Direction 3, ℂ), ∀ ε : ℝ, 0 < ε →
  ∃ p : Poly3, ∀ x, ‖f x - sphereRestriction p x‖ < ε

def estimate : Prop := ∀ l, ∀ f ∈ sphericalHarmonics l,
  ∀ u : SphereL2, ⇑u =ᵐ[sphereAreaProb] f →
  ∀ (js : List (Fin 3)) (x : Direction 3),
  ‖js.foldr rotationDeriv f x‖ ≤ Real.sqrt (2*l+1) *
    Real.sqrt ((l : ℝ)*(l+1)) ^ js.length * ‖u‖

end Expected.HarmonicBasis
end JointExpansions.AN16
