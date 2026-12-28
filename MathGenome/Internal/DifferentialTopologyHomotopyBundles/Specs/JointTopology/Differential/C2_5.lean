import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.Transverse
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.DetOrientation
import Mathlib.Data.ZMod.Basic

noncomputable section
namespace JointTopology.PullbackOrientation
open SmoothManifolds ModelData TangentData DifferentialData OrientationData
  BoundaryOrientationData DetData
universe u
open scoped SmoothManifolds.BoundaryConeData

/-- The sign is read both in degree zero on the inverse image and by
transporting any positive source generator through the normal derivative. -/
def PointSign {m r d : ℕ} {X Q Z : Type u}
    [AddCommGroup X] [Module ℝ X] [AddCommGroup Q] [Module ℝ Q]
    [AddCommGroup Z] [Module ℝ Z]
    (q : X →ₗ[ℝ] Q) (source : Module.Ray ℝ (⋀[ℝ]^m X))
    (normal : Module.Ray ℝ (⋀[ℝ]^r Q)) (point : Module.Ray ℝ (⋀[ℝ]^d Z))
    (h : m = r) (hd : d = 0) : Prop :=
  Function.Bijective q ∧ ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
    IsPositive point (castExterior hd.symm ((exteriorPower.zeroEquiv ℝ Z).symm (ε : ℝ))) ∧
    (∀ v, IsPositive source v →
      IsPositive normal ((ε : ℝ) • castExterior h (exteriorPower.map m q v))) ∧
    (ε : ZMod 2) = 1

set_option maxHeartbeats 250000
def pullbackType : Prop :=
  ∀ {m n k : ℕ} {a b c : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    (A : Manifold m a M) (T : Manifold n b N) {s : Set N}
    (R : Manifold k c s) (f : M → N),
    IsBoundaryless T → IsBoundaryless R → IsSmooth A T f →
    IsTransverse A T R f → IsBoundaryTransverse A T R f →
    ∀ (o : SmoothOrientation A)
      (D : ∀ y : s, TangentSpace R y →ₗ[ℝ] TangentSpace T y.val)
      (co : Coorientation R T Subtype.val D),
    ∃ P : Manifold (m - (n - k)) a (f ⁻¹' s),
      IsSmoothEmbedding P A Subtype.val ∧
      boundary P = Subtype.val ⁻¹' boundary A ∧
      ∃ z : SmoothOrientation P, ∀ p : f ⁻¹' s,
      ∃ (L : TangentSpace A p.val →ₗ[ℝ] TangentSpace T (f p.val))
        (K : TangentSpace P p →ₗ[ℝ] TangentSpace A p.val),
        IsDifferential A T f p.val L ∧ IsDifferential P A Subtype.val p K ∧
        let y : s := ⟨f p.val, p.property⟩
        let q := (LinearMap.range (D y)).mkQ.comp L
        NormalFirst K q (co.val y) (z.val p) (o.val p.val) ∧
        ∀ h : m = n - k, p.val ∉ boundary A ∧
          PointSign q (o.val p.val) (co.val y) (z.val p) h (by omega)

end JointTopology.PullbackOrientation
