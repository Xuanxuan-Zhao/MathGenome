import MathGenome.Internal.HarmonicAnalysis01.AN06.Fourier.Euclidean
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Multipliers.MihlinData
import MathGenome.Internal.FourierSobolev.Specs.P102.U3.Mihlin

/-! The symbol and dyadic kernel data shared by the Mihlin results. -/

namespace AN06.Multipliers.Mihlin

open AN06.Fourier (Euclidean L2)

noncomputable section

abbrev order (d : ℕ) : ℕ := P102.U3.Mihlin.order d

abbrev scale (j : ℤ) : ℝ := P102.U3.Mihlin.scale j

/-- The coordinate derivative bounds up to the Mihlin order, off the origin. -/
abbrev SymbolBound {d : ℕ} (m : Euclidean d → ℂ) (A : ℝ) : Prop :=
  P102.U3.Mihlin.SymbolBound m A

/-- The canonical Plancherel identity on all of L². -/
abbrev HasL2Symbol {d : ℕ} (T : L2 d →L[ℂ] L2 d) (m : Euclidean d → ℂ) : Prop :=
  P102.U3.Mihlin.HasL2Symbol T m

/-- Admissible cutoff for the dyadic kernel lemma. -/
abbrev IsCutoff {d : ℕ} (χ : Euclidean d → ℝ) : Prop :=
  Specs.AN06.Multipliers.Mihlin.IsCutoff χ

abbrev annulus {d : ℕ} (χ : Euclidean d → ℝ) (ξ : Euclidean d) : ℝ :=
  P102.U3.Mihlin.annulus χ ξ

abbrev annularSymbol {d : ℕ} (χ : Euclidean d → ℝ) (m : Euclidean d → ℂ)
    (j : ℤ) : Euclidean d → ℂ :=
  P102.U3.Mihlin.annularSymbol χ m j

abbrev inverseKernel {d : ℕ} (χ : Euclidean d → ℝ) (m : Euclidean d → ℂ)
    (j : ℤ) : Euclidean d → ℂ :=
  P102.U3.Mihlin.inverseKernel χ m j

abbrev gradient {d : ℕ} (f : Euclidean d → ℂ) (x : Euclidean d) :
    EuclideanSpace ℂ (Fin d) :=
  P102.U3.Mihlin.gradient f x

abbrev dilatedKernel {d : ℕ} (χ : Euclidean d → ℝ) (m : Euclidean d → ℂ)
    (j : ℤ) : Euclidean d → ℂ :=
  P102.U3.Mihlin.dilatedKernel χ m j

abbrev finiteKernel {d : ℕ} (χ : Euclidean d → ℝ) (m : Euclidean d → ℂ)
    (J : Finset ℤ) : Euclidean d → ℂ :=
  P102.U3.Mihlin.finiteKernel χ m J

end

end AN06.Multipliers.Mihlin
