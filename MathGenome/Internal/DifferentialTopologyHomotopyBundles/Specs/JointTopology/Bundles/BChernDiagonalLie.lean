import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BChernForm
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BConnectionCharts

noncomputable section
namespace JointTopology.Bundles.ChernDiagonalLie
open SmoothManifolds SmoothManifolds.ModelData Specs.Geo0702.Core.Principal
open Frames ChernForm InvariantData
open ConnectionCharts (theta)
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 300000
variable {r : ℕ}

def Acts (g : U r) (u : Fin r → U 1) : Prop :=
  ∀ w a, g.val w a = (u a).val (fun _ => w a) 0

structure Laws (C : Model r) (M : Model 1)
    (ρ : PrincipalLieAlgebra C.L →ₗ[ℝ] Chern.Mat r) (Q : homogeneous M.H 1)
    (v : Fin r → PrincipalLieAlgebra C.L) (l : PrincipalLieAlgebra M.L →ₗ[ℝ] ℝ) : Prop where
  diagonal : ∀ a, Chern.factor • ρ (v a) = Matrix.diagonal (Pi.single a 1)
  commute : ∀ a b, principalLieBracket C.H (v a) (v b) = 0
  kills : ∀ x y, Q.val (principalLieBracket M.H x y) = 0
  value : ∀ w, l w = Q.val w
  fixed : ∀ g u, Acts (r := r) g u → ∀ a, principalAdjoint C.H g⁻¹ (v a) = v a
  invariant : ∀ g u, Acts (r := r) g u → ∀ a w, l (principalAdjoint M.H (u a)⁻¹ w) = l w
  maurer : ∀ {n : ℕ} {X : Type} [TopologicalSpace X] (R : Manifold n .euclidean X)
    (g : X → U r) (u : Fin r → X → U 1)
    (hg : IsSmooth R C.L g) (hu : ∀ a, IsSmooth R M.L (u a)),
    (∀ x, Acts (g x) (fun a => u a x)) → ∀ x ξ,
    theta C.H (g x) (differential R C.L g hg x ξ) =
      ∑ a, l (theta M.H (u a x) (differential R M.L (u a) (hu a) x ξ)) • v a

def resultType : Prop :=
  ∀ {r : ℕ}, 2 ≤ r → ∀ (C : Model r) (M : Model 1)
    (ρ : PrincipalLieAlgebra C.L →ₗ[ℝ] Chern.Mat r), Standard C ρ →
    ∀ Q, ChernLine.Normalized M Q → ∃ v l, Laws C M ρ Q v l

end JointTopology.Bundles.ChernDiagonalLie
