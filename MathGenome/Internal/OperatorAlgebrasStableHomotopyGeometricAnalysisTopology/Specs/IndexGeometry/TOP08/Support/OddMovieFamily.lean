import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.OddCoreUniqueness

import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.MultiJet

noncomputable section
namespace IndexGeometry.TOP08.OddMovieFamilySpec
open IntersectionSpec Geometry Quadratic FramedSumSpec P202Specs.Topology
open JointTopology.Homotopy.HCover.Spec OddCoreUniquenessSpec

def statement : Prop :=
  ∀ (k : ℕ), 3 ≤ k → Odd k →
    ∀ {X : TopCat.{0}} [ConnectedSpace X] {A : NormalSpec.Oriented X}
      (R : NormalMapSpec.Representative (2*k) A) [ConnectedSpace R.M] (b : R.M)
      {P P' : Space}, P.dim = k → P'.dim = k →
    ∀ {S : Sphere P} {S' : Sphere P'}
      {h : P.dim + P.dim = R.M.dim} {h' : P'.dim + P'.dim = R.M.dim}
      (a : Sheet S R b h) (a' : Sheet S' R b h'), SameCore a a' →
    ∃ (e : P.dim = P'.dim) (j : P ≃ₜ P'),
      (∀ x, S'.radial (j x) = radialTransport e (S.radial x)) ∧
      GEO12.Smooth P P' j ∧ GEO12.Smooth P' P j.symm ∧
      ∃ H : a.lift.Homotopy (a'.lift.comp ⟨j,j.continuous⟩),
      ∃ K : a.fill.Homotopy (a'.fill.comp (diskTransport e)),
      ∃ f : JetSpec.MapsAt (fun _ : Fin 1 => P) R.M true,
        (∀ t x, K (t,S.rim x) = R.f (down (H (t,x)))) ∧
        JetSpec.Admissible f ∧
        JetSpec.General (fun _ => frontier (JetSpec.cube true) ×ˢ Set.univ) 2 f ∧
        ∀ (t : unitInterval) (x : P), f 0 (fun _ => t.val, x) = down (H (t,x))

end IndexGeometry.TOP08.OddMovieFamilySpec
