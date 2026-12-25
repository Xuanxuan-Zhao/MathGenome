import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_AlgebraicDefs
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_D03_02_Existence

namespace Specs.JointGeometry.GEO02

open _root_.JointGeometry.Specs (RealAlgebraic)
open _root_.JointGeometry.BoundedCertificate (InputDegreeLE)

/-- Feasibility with real algebraic coefficients is the same in the real
algebraic field and in the reals. -/
def RealAlgebraicFeasibilityTransfer : Prop :=
  ∀ {n ng nh nu nf : ℕ} (S : SignSystem RealAlgebraic n ng nh nu nf),
    S.Feasible (RingHom.id RealAlgebraic) ↔ S.Feasible (algebraMap RealAlgebraic ℝ)

/-- GEO02-D03-A01. The uniform bound applies to the initial monoid square,
every individual square times its generator product, and every equality
summand of (6.3). -/
def UniformRealAlgebraicCertificateDegree : Prop :=
  ∀ (n ng nh nu nf d : ℕ), ∃ B : ℕ,
    ∀ (S : SignSystem RealAlgebraic n ng nh nu nf),
      InputDegreeLE S d → ¬ S.Feasible (RingHom.id RealAlgebraic) →
        ∃ c : SignCertificateData RealAlgebraic n ng nh nu nf,
          c.IsCertificate S (RingHom.id RealAlgebraic) ∧
          c.TermDegreesLE S (RingHom.id RealAlgebraic) B

end Specs.JointGeometry.GEO02
