import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_05_Test
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_D03_02_Existence

namespace Specs.JointGeometry.GEO02_D03_05

open _root_.JointGeometry (Exponent)
open _root_.JointGeometry.BoundedCertificate (InputDegreeLE InputIndex)
open _root_.JointGeometry.BoundedCertificateSearch.Specs
open _root_.JointGeometry.Specs (RealAlgebraic)
open _root_.Specs.JointGeometry.GEO02 _root_.Specs.JointGeometry.GEO02_C06_10

/-- A bound indexed by variable count, the four list sizes, and input degree. -/
abbrev UniformBound := (n ng nh nu nf d : ℕ) → ℕ

def UniformBoundCorrect (bound : UniformBound) : Prop :=
  ∀ {n ng nh nu nf : ℕ} (S : SignSystem ℚ n ng nh nu nf) (d : ℕ),
    InputDegreeLE S d → ¬ S.Feasible (Rat.castHom ℝ) →
    ∃ c : SignCertificateData RealAlgebraic n ng nh nu nf,
      c.IsCertificate S (Rat.castHom RealAlgebraic) ∧
      c.TermDegreesLE S (Rat.castHom RealAlgebraic) (bound n ng nh nu nf d)

/-- The largest degree of a monomial listed in the input code.
Repeated exponents, zero coefficients, and cancellations may overestimate the degree. -/
def inputDegreeBound {n ng nh nu nf : ℕ} (s : SystemCode n ng nh nu nf) : ℕ :=
  let polys : InputIndex ng nh nu nf → PolynomialCode ℚ n :=
    Sum.elim s.weak (Sum.elim s.strict (Sum.elim s.nonzero s.equalities))
  Finset.univ.sup fun i =>
    ((polys i).map fun (e, _) => ∑ j : Fin n, e j).foldr max 0

def InputDegreeBoundCorrect : Prop :=
  ∀ {n ng nh nu nf : ℕ} (s : SystemCode n ng nh nu nf),
    InputDegreeLE s.denote (inputDegreeBound s)

def UniformSearchType :=
  UniformBound → Search →
    ∀ {n ng nh nu nf : ℕ}, SystemCode n ng nh nu nf →
      Option (CertificateCode AlgebraicCoefficientCode n ng nh nu nf)

/-- Use the fixed-bound certificate search at a bound computed from the input. -/
def uniformSearch : UniformSearchType :=
  fun bound search {n ng nh nu nf} s => search s (bound n ng nh nu nf (inputDegreeBound s))

def UniformSearchCorrect (bound : UniformBound) (search : Search) : Prop :=
  ∀ {n ng nh nu nf : ℕ} (s : SystemCode n ng nh nu nf),
    let B := bound n ng nh nu nf (inputDegreeBound s)
    let result := uniformSearch bound search s
    (result.isSome = true ↔ ¬ s.denote.Feasible (Rat.castHom ℝ)) ∧
    (∀ c, result = some c →
      c.Correct algebraicDecode (Rat.castHom RealAlgebraic) s ∧
      (c.denote algebraicDecode).TermDegreesLE s.denote (Rat.castHom RealAlgebraic) B)

def UniformSearchComposition : Prop :=
  ∀ (bound : UniformBound) (search : Search),
    UniformBoundCorrect bound → SearchExact search → UniformSearchCorrect bound search

/-- One degree bound, independent of the choice of rational solver.
The same specified search handles both the fixed and the computed degree. -/
def EffectiveCertificateSearch : Prop :=
  ∃ bound : UniformBound, UniformBoundCorrect bound ∧
    (∃ solver : _root_.JointGeometry.Specs.CertificateSamples.Solver, solver.Exact) ∧
    ∀ solver : _root_.JointGeometry.Specs.CertificateSamples.Solver, solver.Exact →
      let search : Search := _root_.JointGeometry.BoundedCertificateSearch.searchUsing solver
      SearchExact search ∧ UniformSearchCorrect bound search

end Specs.JointGeometry.GEO02_D03_05
