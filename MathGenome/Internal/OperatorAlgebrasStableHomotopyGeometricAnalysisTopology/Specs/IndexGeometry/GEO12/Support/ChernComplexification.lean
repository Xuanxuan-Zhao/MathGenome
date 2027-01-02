import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ChernForms

noncomputable section
namespace IndexGeometry.GEO12.ChernComplexification
open Geometry TOP05 ChernForms
set_option maxHeartbeats 1200000
variable {M : Manifold}

structure Parts (E : SmoothBundle M ℝ) (W : SmoothBundle M ℂ) where
  split : ∀ x, W.fiber x ≃+ E.fiber x × E.fiber x
  patch : ∀ a, W.patch a = E.patch a
  index : Fin W.rank ≃ Fin E.rank
  coord : ∀ a x v i, W.coord a x v i =
    (E.coord a x (split x v).1 (index i) : ℂ) +
      Complex.I * (E.coord a x (split x v).2 (index i) : ℂ)

def extensionType : Prop :=
  ∀ (M : Manifold) (E : SmoothBundle M ℝ),
  ∃ (W : SmoothBundle M ℂ) (p : Parts E W),
    (∀ (D : E.Connection) (h : E.Metric), Integration.Compatible D h →
      ∃ (C : W.Connection) (g : W.Metric), Integration.Compatible C g ∧
        (∀ s x v, p.split x (covD C s x v) =
          (covD D (fun y => (p.split y (s y)).1) x v,
           covD D (fun y => (p.split y (s y)).2) x v)) ∧
        (∀ x u v, let a := p.split x u
                  let b := p.split x v
                  g.h x u v = ((h.h x a.1 b.1 + h.h x a.2 b.2 : ℝ) : ℂ) +
                    Complex.I * ((h.h x a.2 b.1 - h.h x a.1 b.2 : ℝ) : ℂ)) ∧
        ∀ k, Characteristic.chern C k =
          Characteristic.evaluate (Characteristic.bundleMatrix D) k (fun _ => Characteristic.chernPoly k)) ∧
    (∀ (V : PlaneBundle ℝ M) (u : Forget.Underlying E V)
      (T : JointTopology.Characteristic.Complexification (fixed u)),
      ∃ (V' : PlaneBundle ℂ M) (u' : Forget.Underlying W V'),
        Nonempty ((fixed u').Iso T.W) ∧
        ∀ (μ : ChernSpec.ZRing) k, JointTopology.Characteristic.chern μ (fixed u') k =
          JointTopology.Characteristic.chern μ T.W k)
end IndexGeometry.GEO12.ChernComplexification
