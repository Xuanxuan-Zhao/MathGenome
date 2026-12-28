import MathGenome.Internal.VariationalMethods.Specs.VariationalNotes.Sobolev.Spaces

/-! AN-17, fixed trace. The underlying spaces allow arbitrary opens.
Dimension and boundedness restrictions enter the subsequent estimates. -/
noncomputable section
open TopologicalSpace VariationalNotes.Sobolev
namespace FourVolumeAnalysis.AN17.Sobolev.Spec

def SpaceType := Expected.SpaceType
def SpaceValue : SpaceType := @VariationalNotes.Sobolev.W1p

def ZeroSpaceType := Expected.ZeroSpaceType
def ZeroSpaceValue : ZeroSpaceType := @VariationalNotes.Sobolev.W1pZero

def H1SpaceType := Expected.H1SpaceType
def H1SpaceValue : H1SpaceType := @VariationalNotes.Sobolev.H1

def H1ZeroSpaceType := Expected.H1ZeroSpaceType
def H1ZeroSpaceValue : H1ZeroSpaceType := @VariationalNotes.Sobolev.H1Zero

def ValueMapType := Expected.ValueMapType
def ValueMapValue : ValueMapType := @VariationalNotes.Sobolev.value

def GradientMapType := Expected.GradientMapType
def GradientMapValue : GradientMapType := @VariationalNotes.Sobolev.gradient

def ZeroBoundarySubmoduleType := Expected.ZeroBoundarySubmoduleType
def ZeroBoundarySubmoduleValue : ZeroBoundarySubmoduleType := @VariationalNotes.Sobolev.zeroSubmodule

def AffineClassType := Expected.AffineClassType
def AffineClassValue : AffineClassType := @VariationalNotes.Sobolev.affineClass

def NormFormula : Prop := Expected.NormFormula
def ZeroClosure : Prop := Expected.ZeroClosure
def SmoothInclusion : Prop := Expected.SmoothInclusion
def ValueInjective : Prop := Expected.ValueInjective
def ValueRange : Prop := Expected.ValueRange

def GraphClosed : Prop :=
  ∀ {d m : ℕ} (Ω : Opens (Domain d)) (p : Exponent),
    IsClosed (weakDerivativeGraph Ω m p : Set (GraphAmbient Ω m p))

/-- The scalar tuple model carries an equivalent topology. The norm on
the graph itself is specified separately by NormFormula. -/
def ScalarIdentification : Prop :=
  ∀ {d : ℕ} (Ω : Opens (Domain d)) (p : Exponent),
    ∃ e : W1p Ω 1 p ≃L[ℝ] P102.U4.Sobolev ℝ Ω 1 p.ennreal,
      (∀ u, P102.U4.sobolevUnderlying (e u) = coordinateLp Ω p 0 (value Ω 1 p u)) ∧
      (∀ u j, P102.U4.sobolevDerivative (e u) ⟨{j}, by simp⟩ =
        coordinateLp Ω p (0,j) (gradient Ω 1 p u)) ∧
      (∀ u, u ∈ zeroSubmodule Ω 1 p ↔
        e u ∈ P102.U4.sobolevZeroSubmodule ℝ Ω 1 p.ennreal)

end FourVolumeAnalysis.AN17.Sobolev.Spec
