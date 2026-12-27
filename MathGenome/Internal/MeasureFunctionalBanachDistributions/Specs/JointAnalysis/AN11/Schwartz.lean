import MathGenome.Internal.FourierSobolev.Specs.P102.U3.SchwartzFourier
import Mathlib.Analysis.Distribution.TemperedDistribution

/-! AN11-C03-01. Both duals act complex-linearly on the same Schwartz tests.
The indices of p are in manuscript order (derivative bound, weight exponent). -/
noncomputable section
open MeasureTheory FourierTransform
open P102.Specs.U3 (Euclidean Test Tempered WeakTempered)
namespace Specs.JointAnalysis.AN11.Schwartz

abbrev SpaceType : Type 1 := ℕ → Type
abbrev SpaceValue : SpaceType :=
  fun d => SchwartzMap (Euclidean d) ℂ

abbrev WeakDualType : Type 1 := ℕ → Type
abbrev WeakDualValue : WeakDualType :=
  fun d => TemperedDistribution (Euclidean d) ℂ

abbrev StrongDualType : Type 1 := ℕ → Type
abbrev StrongDualValue : StrongDualType :=
  fun d => Test d →L[ℂ] ℂ

abbrev pType : Type := {d : ℕ} → ℕ → ℕ → Seminorm ℂ (Test d)
abbrev pValue : pType :=
  fun {_} m N => P102.U3.manuscriptSeminorm N m

abbrev toWeakType : Type := {d : ℕ} → Tempered d → WeakTempered d
abbrev toWeakValue : toWeakType :=
  fun {_} u => u

abbrev toStrongType : Type := {d : ℕ} → WeakTempered d → Tempered d
abbrev toStrongValue : toStrongType :=
  fun {_} u => u

abbrev regularPairingType : Type := {d : ℕ} → (Euclidean d → ℂ) → Test d → ℂ
abbrev regularPairingValue : regularPairingType :=
  fun {_} f φ => ∫ x, f x * φ x

abbrev fourierType : Type := (d : ℕ) → Test d →L[ℂ] Test d
abbrev fourierValue : fourierType :=
  fun d => fourierCLM ℂ (Test d)

abbrev weakFourierType : Type := (d : ℕ) → WeakTempered d →L[ℂ] WeakTempered d
abbrev weakFourierValue : weakFourierType :=
  fun d => PointwiseConvergenceCLM.precomp ℂ (fourierCLM ℂ (Test d))

abbrev strongFourierType : Type := (d : ℕ) → Tempered d →L[ℂ] Tempered d
abbrev strongFourierValue : strongFourierType :=
  fun d => ContinuousLinearMap.precomp ℂ (fourierCLM ℂ (Test d))

abbrev fourierInvType : Type := (d : ℕ) → Test d →L[ℂ] Test d
abbrev fourierInvValue : fourierInvType :=
  fun d => fourierInvCLM ℂ (Test d)

abbrev weakFourierInvType : Type := (d : ℕ) → WeakTempered d →L[ℂ] WeakTempered d
abbrev weakFourierInvValue : weakFourierInvType :=
  fun d => PointwiseConvergenceCLM.precomp ℂ (fourierInvCLM ℂ (Test d))

abbrev strongFourierInvType : Type := (d : ℕ) → Tempered d →L[ℂ] Tempered d
abbrev strongFourierInvValue : strongFourierInvType :=
  fun d => ContinuousLinearMap.precomp ℂ (fourierInvCLM ℂ (Test d))

end Specs.JointAnalysis.AN11.Schwartz
