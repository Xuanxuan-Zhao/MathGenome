import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BChernLine
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BChernPoly

noncomputable section
namespace JointTopology.Bundles.ChernForm
open SmoothManifolds.TangentData Frames FrameEquivalence SmoothFrames InvariantData
open Specs.Geo0702.Core.Principal Specs.Geo0702.Euler.ExteriorCalculus
open Specs.Geo0702.Euler.DeRhamBridge (comparisonValue)
open P202Specs.CupProduct P202Specs.CohomologyPairs
open Geo0702.Cohomology.Spec
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000

abbrev U (r : ℕ) := isometryGroup ℂ r
abbrev Model (r : ℕ) := MatrixModel (U r).subtype

variable {r : ℕ}

def entry (i j : Fin r) (g : U r) : ℂ := g.val (Pi.single j 1) i

/-- Differential at the identity of the defining representation, in columns. -/
def Standard (C : Model r) (ρ : PrincipalLieAlgebra C.L →ₗ[ℝ] Chern.Mat r) : Prop :=
  ∀ i j : Fin r, ∃ a b : SmoothGerm C.L 1,
    a.val = Filter.Germ.ofFun (fun g => (entry i j g).re) ∧
    b.val = Filter.Germ.ofFun (fun g => (entry i j g).im) ∧
    ∀ v, ρ v i j = (v.val a : ℂ) + Complex.I * (v.val b : ℂ)

/-- The homogeneous invariant whose polarization is applied to curvature. -/
def Normalized (C : Model r) (k : ℕ) (Q : homogeneous C.H k) : Prop :=
  ∃ ρ, Standard C ρ ∧ ∀ v, (Q.val v : ℂ) = (Chern.total (ρ v)).coeff k

def resultType : Prop :=
  ∀ (r : ℕ) (C : Model r) (k : ℕ), (∃ Q, Normalized C k Q) ∧
  ∀ (Q : homogeneous C.H k), Normalized C k Q →
  ∀ {n : ℕ} {X P : Type} [TopologicalSpace X] [TopologicalSpace P]
    {S : Manifold n .euclidean X} {V : VBundle ℂ X}
    (A : Lift S V) (m : V.Metric) (B : Principal C S P)
    (J : Link (U r).subtype B.toPrincipalBundle V (some m)), Evaluates (B := B) A J →
  ∀ (ω : PrincipalConnection B) (D : ChernWeil.Assignment B)
    (μ : NaturalCohomologyRing.{0,0} ℤ)
    (F : CoefficientMaps.{0,0} (Int.castRingHom ℝ).toAddMonoidHom),
    comparisonValue S (2*k) (deRhamClassValue S (2*k) (D.form k Q ω)) =
      absoluteCoefficientMap (Int.castRingHom ℝ).toAddMonoidHom F (TopCat.of X) ((2*k : ℕ) : ℤ)
        (Characteristic.chern μ V k)

end JointTopology.Bundles.ChernForm
