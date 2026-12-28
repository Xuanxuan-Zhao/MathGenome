import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.Forms
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Bochner.Set

noncomputable section
namespace Specs.FourVolumeAnalysis.AN17.Forms
open _root_.D04 MeasureTheory
open Specs.FourVolumeAnalysis.AN02.Forms (Alt coefficientValue pullValue)
open scoped ContDiff

abbrev fieldType := ℕ → ℕ → Type
abbrev fieldValue : fieldType := fun n k => E n → Alt n k

def smoothType := {n k : ℕ} → fieldValue n k → Prop
def smoothValue : smoothType := fun form => ContDiff ℝ ∞ form

def exteriorType := {n k : ℕ} → fieldValue n k → fieldValue n (k + 1)
def exteriorValue : exteriorType := fun form => extDeriv form

def pullbackType := {m n k : ℕ} → (E m → E n) → fieldValue n k → fieldValue m k
def pullbackValue : pullbackType := fun f form => pullValue f form

def topType := {n : ℕ} → fieldValue n n → E n → ℝ
def topValue : topType := fun form x => coefficientValue (form x)

def integralType := {n : ℕ} → Set (E n) → fieldValue n n → ℝ
def integralValue : integralType := fun U form => ∫ x in U, topValue form x ∂volume

def signedCoeffType :=
  {k : ℕ} → fieldValue (k + 1) k → Fin (k + 1) → E (k + 1) → ℝ
def signedCoeffValue : signedCoeffType := fun {k} α j x =>
  (-1 : ℝ) ^ j.val * α x (fun i => standardBasis (k + 1) (j.succAbove i))

end Specs.FourVolumeAnalysis.AN17.Forms
