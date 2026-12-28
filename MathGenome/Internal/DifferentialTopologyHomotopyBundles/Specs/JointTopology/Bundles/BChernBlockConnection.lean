import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BChernForm
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BConnectionCharts
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BFormRules

noncomputable section
namespace JointTopology.Bundles.ChernBlockConnection
open SmoothManifolds.ModelData Frames SmoothFrames Specs.Geo0702.Core.Principal
open ChernForm ConnectionCharts InvariantData FormData

/-- Common open cover, with a reduction of the transition functions
along every smooth test. No choice of a global splitting is required. -/
def resultType : Prop :=
  ∀ {r : ℕ}, 2 ≤ r → ∀ (C : Model r) (M : Model 1)
    (ρ : PrincipalLieAlgebra C.L →ₗ[ℝ] Chern.Mat r), Standard C ρ →
    ∀ Q, ChernLine.Normalized M Q →
    ∀ {n : ℕ} {Y P : Type} [TopologicalSpace Y] [TopologicalSpace P]
      {T : Manifold n .euclidean Y} {Z : Fin r → Type} [∀ a, TopologicalSpace (Z a)]
      (B : Principal C T P) (E : ∀ a, Principal M T (Z a))
      (ω : ∀ a, PrincipalConnection (E a))
      (D : Y → Set Y) (ho : ∀ i, IsOpen (D i)) (_ : ∀ y, ∃ i, y ∈ D i)
      (s : ∀ i, LocalSection B (D i) (ho i))
      (t : ∀ a i, LocalSection (E a) (D i) (ho i)),
    (∀ (i j : Y) {k : ℕ} {X : Type} [TopologicalSpace X] (R : Manifold k .euclidean X)
      (x : X → D i) (y : X → D j) (g : X → U r),
      IsSmooth R (openManifold T _ (ho i)) x →
      IsSmooth R (openManifold T _ (ho j)) y → IsSmooth R C.L g →
      (∀ z, (s j).toFun (y z) = B.action.act ((s i).toFun (x z)) (g z)) →
      ∀ a : Fin r, ∃ u : X → U 1, IsSmooth R M.L u ∧
        (∀ z, (t a j).toFun (y z) = (E a).action.act ((t a i).toFun (x z)) (u z)) ∧
        ∀ z w, (g z).val w a = (u z).val (fun _ => w a) 0) →
    ∃ (η : PrincipalConnection B) (v : Fin r → PrincipalLieAlgebra C.L),
      (∀ a, Chern.factor • ρ (v a) = Matrix.diagonal (Pi.single a 1)) ∧
      ∀ i, localCurvature C.H (localForm B η (s i)) =
        FormRules.expand C.L v (fun a =>
          characteristicForm Q (localForm (E a) (ω a) (t a i)))
end JointTopology.Bundles.ChernBlockConnection
