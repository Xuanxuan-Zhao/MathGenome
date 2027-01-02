import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.LiftBundleGeometry

open Set JointExpansions.AN19
open scoped Manifold ContDiff
namespace IndexGeometry.GEO12.LiftMeanOrbit
open Psi LiftBundleGeometry

def Spec.orbitRegularity : Prop :=
  ∀ {K : CompactGroup} {M : Manifold} (_ : Closed M) {z : BaseAction K M}
    {D T : SmoothBundle M ℂ} (U : LinearAction z D) (V : LinearAction z T)
    (S : K.G → Action D D) (Y : K.G → Action T T),
    (∀ g s, Translates U g s (S g s)) →
    (∀ g t, Translates V g t (Y g t)) →
    ∀ (Q : Action D T) (a : Symbol D T), PrincipalSymbol 1 Q a →
    ∀ (f : D.sections) (b : M) (i : Fin T.rank) (W : Set (E M.dim)), IsOpen W →
    ∀ e : E M.dim → M, ContMDiffOn 𝓘(ℝ, E M.dim) M.model ∞ e W →
    MapsTo e W (T.patch b) →
    let u := fun (g : K.G) (t : E M.dim) =>
      T.coord b (e t) ((Y g (Q (S g⁻¹ f))).val (e t)) i
    (∀ g, ContDiffOn ℝ ∞ (u g) W) ∧
      ∀ l, ContinuousOn (fun p : K.G × E M.dim => partials l (u p.1) p.2) (univ ×ˢ W)

end IndexGeometry.GEO12.LiftMeanOrbit
