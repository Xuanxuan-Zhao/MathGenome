import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.EMRepresent

open JointGeometry.Spectra.Specs
namespace IndexGeometry.TOP05.EMExternalSpec
open OrthogonalSpec ProductSpec SmashSpec EMRepresentSpec SpaceBridge
universe u

def universal : Prop :=
  ∀ (ι : Family.{u}), Normalized ι → Represents ι → Coefficients ι → SuspensionLaw ι →
  ∀ (A B C : Type u) [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (m : A →ₗ[ℤ] B →ₗ[ℤ] C) (p q : ℕ),
    ∀ F : BasedMap (smash (K A p) (K B q)) (K C (p+q)),
      (∀ (x : LinearizeSpec.SumAt A (LinearizeSpec.S p).point)
         (y : LinearizeSpec.SumAt B (LinearizeSpec.S q).point),
        F (smashPoint _ _ x y) = x.sum fun i a => y.sum fun j b =>
          symb C (p+q) (ULift.up (directSum i.val.down j.val.down)) (m a b)) →
      let X := K A p
      let Y := K B q
      ∃ (w : Chains.relativeCohomology (fat X Y) C (p+q : ℕ))
        (μ : CrossOp (thick X) (thick Y) A B C p q),
        RepresentsCross _ _ m p q μ ∧
        hPull (downProd X Y) C (p+q) w =
          μ (hPull (down X) A p (ι A p)) (hPull (down Y) B q (ι B q)) ∧
        hPull (forgetK X Y) C (p+q) w = hPull (collapse X Y) C (p+q) (ev ι F)
end IndexGeometry.TOP05.EMExternalSpec
