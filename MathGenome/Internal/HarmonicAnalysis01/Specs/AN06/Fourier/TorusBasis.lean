import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Fourier.Torus

/-! The product Fourier basis with normalized Haar measure for any positive common period. -/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace AN06.Fourier.TorusBasisSpec

open TorusSpec

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

def ModeL2Type :=
  ∀ (T : ℝ) (d : ℕ) [Fact (0 < T)], Frequency d → Lp ℂ 2 (haar T d)

/-- The positive-phase continuous mode as a class in (L^2). -/
def modeL2 (T : ℝ) (d : ℕ) [Fact (0 < T)] (k : Frequency d) :
    Lp ℂ 2 (haar T d) :=
  ContinuousMap.toLp 2 (haar T d) ℂ (mode T d k)

def ModesOrthonormal : Prop :=
  ∀ (T : ℝ) (d : ℕ) [Fact (0 < T)], Orthonormal ℂ (modeL2 T d)

def FourierBasis : Prop :=
  ∀ (T : ℝ) (d : ℕ) [Fact (0 < T)],
    ∃ b : HilbertBasis (Frequency d) ℂ (Lp ℂ 2 (haar T d)),
      (∀ k, b k = modeL2 T d k) ∧
      ∀ (f : Lp ℂ 2 (haar T d)) (k : Frequency d), b.repr f k = coefficient T d f k

def FourierExpansion : Prop :=
  ∀ (T : ℝ) (d : ℕ) [Fact (0 < T)] (f : Lp ℂ 2 (haar T d)),
    HasSum (fun k : Frequency d => coefficient T d f k • modeL2 T d k) f

def Parseval : Prop :=
  ∀ (T : ℝ) (d : ℕ) [Fact (0 < T)] (f : Lp ℂ 2 (haar T d)),
    HasSum (fun k : Frequency d => ‖coefficient T d f k‖ ^ 2) (‖f‖ ^ 2)

def ContinuousUnique : Prop :=
  ∀ (T : ℝ) (d : ℕ) [Fact (0 < T)] (f g : C(Torus T d, ℂ)),
    (∀ k : Frequency d, coefficient T d f k = coefficient T d g k) → f = g

end AN06.Fourier.TorusBasisSpec
