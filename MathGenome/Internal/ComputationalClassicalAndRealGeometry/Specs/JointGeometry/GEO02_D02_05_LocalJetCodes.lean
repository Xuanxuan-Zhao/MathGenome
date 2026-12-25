import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D02_05

open AlgebraicGeometry
open scoped AlgebraicGeometry

namespace Specs.JointGeometry.GEO02_D02_05_LocalJetCodes

open PlaneCurve PlaneCurveRiemannRoch PlaneCurveCharts PlaneCurveJets PlaneCurveLines
attribute [local instance] MvPolynomial.gradedAlgebra

/-- Finite data presenting a normalized point in an affine chart. -/
structure Presentation where
  chart : Fin 3
  modulus : Polynomial ℚ
  coordinates : Fin 3 → Polynomial ℚ

noncomputable def Presentation.point (p : Presentation) : Fin 3 → AdjoinRoot p.modulus :=
  AdjoinRoot.mk p.modulus ∘ p.coordinates

noncomputable def Presentation.affinePoint (p : Presentation) : Indices p.chart → AdjoinRoot p.modulus :=
  fun j => p.point j.val

/-- Each row is indexed by a parameter degree and a residue power. -/
structure Block (p : Presentation) (N : ℕ) where
  direction : Indices p.chart
  rows : FormCode → (Fin N × Fin p.modulus.natDegree → ℚ)

structure Algorithm where
  presentation : SupportCode → Presentation
  block : InputCode → (a : SupportCode) → (N : ℕ) → Option (Block (presentation a) N)

def PresentsSupport (p : Presentation) (C : Data ℚ) (P : ClosedPoint C) : Prop :=
  p.modulus.Monic ∧ Irreducible p.modulus ∧
  p.point p.chart = 1 ∧
  ∀ d (f : MvPolynomial (Fin 3) ℚ), f.IsHomogeneous d →
    (f ∈ (inclusion C P.val).asHomogeneousIdeal ↔ MvPolynomial.aeval p.point f = 0)

def NonzeroPartial (C : Data ℚ) (p : Presentation) (v : Indices p.chart) : Prop :=
  MvPolynomial.aeval p.affinePoint (MvPolynomial.pderiv v (equation C p.chart)) ≠ 0

/-- The returned rationals are the coefficients of the actual substitution, in
the indicated power basis. In particular the rows descend to a linear map
on the denoted form and test precisely for a zero jet. -/
def CorrectBlock (C : Data ℚ) (p : Presentation) [Fact (Irreducible p.modulus)]
    (hm : p.modulus.Monic) (N : ℕ) (b : Block p N) : Prop :=
  NonzeroPartial C p b.direction ∧
  ∀ f : FormCode,
    let J := formEvaluation C p.chart p.affinePoint b.direction N
    let L := (flattenJet (AdjoinRoot.powerBasisAux' hm) N).comp J
    b.rows f = L f.value ∧ (b.rows f = 0 ↔ J f.value = 0)

def CorrectAlgorithm (run : Algorithm) : Prop :=
  (∀ (C : Data ℚ) (a : SupportCode) (P : ClosedPoint C), representsSupport C a P →
    PresentsSupport (run.presentation a) C P) ∧
  ∀ (input : InputCode) (C : Data ℚ) (D : RationalDivisorInput C),
    RepresentsInput input C D →
    ∀ (a : SupportCode) (P : ClosedPoint C), representsSupport C a P →
      ∀ [Fact (Irreducible (run.presentation a).modulus)]
        (hm : (run.presentation a).modulus.Monic) (N : ℕ),
      ((∃ v, NonzeroPartial C (run.presentation a) v) → (run.block input a N).isSome) ∧
      ∀ b, run.block input a N = some b → CorrectBlock C (run.presentation a) hm N b

def ComputesLocalJetBlocks : Prop :=
  ∃ run : Algorithm, CorrectAlgorithm run

end Specs.JointGeometry.GEO02_D02_05_LocalJetCodes
