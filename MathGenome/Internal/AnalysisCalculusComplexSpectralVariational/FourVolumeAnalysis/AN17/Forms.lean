import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN02.Forms
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.Forms

noncomputable section
namespace FourVolumeAnalysis.AN17.Forms
open _root_.D04 MeasureTheory
open Specs.FourVolumeAnalysis.AN02.Forms (Alt)
open scoped ContDiff

/-- Ambient fields allow local regularity hypotheses on any open domain. -/
abbrev field (n k : ℕ) := E n → Alt n k

variable {m n k : ℕ}

def smooth (form : field n k) : Prop := ContDiff ℝ ∞ form

def exterior (form : field n k) : field n (k + 1) := extDeriv form

def pullback (f : E m → E n) (form : field n k) : field m k :=
  AN02.Forms.pull f form

def top (form : field n n) (x : E n) : ℝ := AN02.Forms.coefficient (form x)

def integral (U : Set (E n)) (form : field n n) : ℝ :=
  ∫ x in U, top form x ∂volume

/-- The zero-based index is the number of basis vectors preceding the omitted one. -/
def signedCoeff (α : field (k + 1) k) (j : Fin (k + 1)) (x : E (k + 1)) : ℝ :=
  (-1 : ℝ) ^ j.val * α x (fun i => standardBasis (k + 1) (j.succAbove i))

end FourVolumeAnalysis.AN17.Forms
