import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.D0110Exterior
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.SupertraceDensity

noncomputable section
namespace Specs.IndexGeometry.GEO12.D0110ExteriorDerivative
open _root_.IndexGeometry.GEO12
open Geometry Forms Spin Kahler C0504.Direct.Local D01_10 SupertraceDensity Getzler
open scoped _root_.Manifold ContDiff Kronecker

def exteriorDerivative : Prop :=
  ∀ {M : Manifold}, Closed M → ∀ (A : ComplexAtlas M) (g : RiemannianMetric M),
    IsKahler A g → ∀ {W : SmoothBundle M ℂ} (H : HolomorphicBundle A W)
    (h : W.Metric) (D : W.Connection), Integration.Compatible D h →
    Represents H D (fun a => form A (gramH H h a)) →
    ∀ (T : CanonicalExterior A g h D) (E : Adapted A g), 0 < A.n → 0 < W.rank →
    ∀ (B : ∀ y, W.fiber y ≃ₗ[ℂ] (Fin W.rank → ℂ))
      (F : ∀ y, T.E.fiber y ≃ₗ[ℂ] SupertraceDensity.Fiber (2*A.n) W.rank)
      (O : Set M), IsOpen O → O ⊆ E.U →
    (∀ y ∈ O, ∀ u k, F y u (∅,k) = B y (D01_10.Total.component 0 y (T.identify y u) 0) k) →
    (∀ y ∈ O, ∀ a u, F y (T.K.c y (E.b y ((finCongr A.dimension).symm a)) u) =
       (generator (2*A.n) a ⊗ₖ (1 : Coef W.rank)).mulVec (F y u)) →
    ∀ (p : X (2*A.n) → M) (V : Set (X (2*A.n))), IsOpen V → 0 ∈ V →
    ContMDiffOn 𝓘(ℝ,X (2*A.n)) M.model ∞ p V → Set.MapsTo p V O →
    ∀ C : Fin (2*A.n) → X (2*A.n) → Coef W.rank,
    let v : Fin (2*A.n) → ∀ z, Tangent M (p z) := fun i z => mfderiv 𝓘(ℝ,X (2*A.n)) M.model p z (Pi.single i 1)
    (∀ U, IsOpen U → U ⊆ O → ∀ t, W.SectionOn U t → ∀ z ∈ V, p z ∈ U →
      let w := fun x => B (p x) (t (p x))
      ContDiffAt ℝ ∞ w z ∧ ∀ i, B (p z) (covD D t (p z) (v i z)) =
        pd i w z + (C i z).mulVec (w z)) →
    ∀ U, IsOpen U → U ⊆ O → ∀ s, T.E.SectionOn U s → ∀ z ∈ V, p z ∈ U →
      let u := fun x => F (p x) (s (p x))
      ContDiffAt ℝ ∞ u z ∧ ∀ i,
      F (p z) (covD T.K.D s (p z) (v i z)) = pd i u z +
        ((1 : Spin.Mat (2*A.n)) ⊗ₖ C i z +
          KahlerLift.liftedForm (even_two_mul A.n)
            (cast (congrArg KahlerLift.CM A.dimension) (conn E (p z) (v i z))) ⊗ₖ
              (1 : Coef W.rank)).mulVec (u z)

end Specs.IndexGeometry.GEO12.D0110ExteriorDerivative
