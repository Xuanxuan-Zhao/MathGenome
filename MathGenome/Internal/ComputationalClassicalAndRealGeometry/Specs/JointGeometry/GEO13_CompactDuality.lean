import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Fundamental
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Duality.PoincareDuality

noncomputable section

open CategoryTheory HomologicalComplex
open scoped TensorProduct

namespace JointGeometry.CompactDuality.Specs

open JointGeometry.Smooth (Manifold IsClosedManifold)
open JointGeometry.Homology.Specs (chains cochains H HC homologyCross cohomologyCross kronecker)
open _root_.Specs.JointGeometry.GEO13_Fundamental (F₂ closedClassValue)
open P202Specs.AlexanderWhitney (productSpace)
open P202Specs.CapProducts (cap)
open P202Specs.CupProduct (cocycleValue)

universe u

/-- Cap with the specified homology class, characterized on every cocycle and
every cycle representing that class. The degrees of the equivalences are integers. -/
def RepresentsCap (X : TopCat.{u}) (n : ℕ) (μ : H F₂ X (n : ℤ))
    (e : ∀ p : ℤ, HC F₂ X p ≃ₗ[F₂] H F₂ X ((n : ℤ) - p)) : Prop :=
  ∀ (p : ℕ) (a : ((cochains F₂).obj (Opposite.op X)).cycles (p : ℤ))
    (z : ((chains F₂).obj X).cycles (n : ℤ)),
    ((chains F₂).obj X).homologyπ (n : ℤ) z = μ →
    ∃ w : ((chains F₂).obj X).cycles ((n : ℤ) - p),
      ((chains F₂).obj X).iCycles ((n : ℤ) - p) w =
        cap F₂ X p (n : ℤ) (cocycleValue F₂ X p a)
          (((chains F₂).obj X).iCycles (n : ℤ) z) ∧
      e (p : ℤ) (((cochains F₂).obj (Opposite.op X)).homologyπ (p : ℤ) a) =
        ((chains F₂).obj X).homologyπ ((n : ℤ) - p) w

def capDuality_type : Prop :=
  ∀ {n : ℕ} {a : SmoothManifolds.ModelKind} {M : Type u} [TopologicalSpace M]
    (S : Manifold n a M) (hS : IsClosedManifold S),
    ∃ e : ∀ p : ℤ, HC F₂ (TopCat.of M) p ≃ₗ[F₂] H F₂ (TopCat.of M) ((n : ℤ) - p),
      RepresentsCap (TopCat.of M) n (closedClassValue S hS) e

/-- The equality is intrinsic to the product topology. It applies to the
ordinary smooth product atlas, as well as to any closed atlas of that dimension. -/
def fundamentalClassProduct_type : Prop :=
  ∀ {n m : ℕ} {a b c : SmoothManifolds.ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    (S : Manifold n a M) (T : Manifold m b N) (P : Manifold (n + m) c (M × N))
    (hS : IsClosedManifold S) (hT : IsClosedManifold T) (hP : IsClosedManifold P),
    homologyCross F₂ (TopCat.of M) (TopCat.of N) n m
      (closedClassValue S hS ⊗ₜ[F₂] closedClassValue T hT) = closedClassValue P hP

def exteriorEvaluation_type : Prop :=
  ∀ (X Y : TopCat.{u}) (p q : ℕ)
    (a : HC F₂ X p) (b : HC F₂ Y q) (z : H F₂ X p) (t : H F₂ Y q),
    kronecker F₂ (productSpace X Y) ((p + q : ℕ) : ℤ)
      (cohomologyCross F₂ X Y p q a b) (homologyCross F₂ X Y p q (z ⊗ₜ[F₂] t)) =
    kronecker F₂ X p a z * kronecker F₂ Y q b t

end JointGeometry.CompactDuality.Specs
