import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.OddCoreUniqueness

noncomputable section
namespace IndexGeometry.TOP08.OddMovieExtensionSpec
open Geometry Quadratic FramedSumSpec P202Specs.Topology
open JointTopology.Homotopy.HCover.Spec OddCoreUniquenessSpec

open GEO12 IntersectionSpec
open scoped Manifold ContDiff
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

def Spatial {P M : Space} (u : unitInterval × P → M) : Prop :=
  ∃ L : ∀ t x, Tangent P x →L[ℝ] Tangent M (u (t,x)),
    (∀ t x, Function.Injective (L t x)) ∧
    Continuous (fun p : unitInterval × TangentBundle P.model P =>
      (⟨u (p.1,p.2.1), L p.1 p.2.1 p.2.2⟩ : TangentBundle M.model M)) ∧
    ∀ t, t = 0 ∨ t = 1 → ∀ x,
      L t x = mfderiv P.model M.model (fun y => u (t,y)) x

def statement : Prop :=
  ∀ (k : ℕ), 3 ≤ k → Odd k →
    ∀ {X : TopCat.{0}} [ConnectedSpace X] {A : NormalSpec.Oriented X}
      (R : NormalMapSpec.Representative (2*k) A) [ConnectedSpace R.M] (b : R.M)
      {P P' : Space}, P.dim = k → P'.dim = k →
    ∀ {S : Sphere P} {S' : Sphere P'}
      {h : P.dim + P.dim = R.M.dim} {h' : P'.dim + P'.dim = R.M.dim}
      (a : Sheet S R b h) (a' : Sheet S' R b h'),
    ∀ (e : P.dim = P'.dim) (j : P ≃ₜ P'),
      (∀ x, S'.radial (j x) = radialTransport e (S.radial x)) →
      ContMDiff P.model P'.model ∞ j → ContMDiff P'.model P.model ∞ j.symm →
    ∀ (H : a.lift.Homotopy (a'.lift.comp ⟨j,j.continuous⟩))
      (K : a.fill.Homotopy (a'.fill.comp (diskTransport e))),
      (∀ t x, K (t,S.rim x) = R.f (down (H (t,x)))) →
      Spatial (M := R.M) (P := P) (fun p => down (H p))

end IndexGeometry.TOP08.OddMovieExtensionSpec
