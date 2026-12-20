import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.Spinors

set_option autoImplicit false
noncomputable section

namespace Geo0702.Spin.CliffordDescentSpec

open Bundle
open SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.BundleData
  SmoothManifolds.TangentData
open P202.MetricData
open Geo0702.CliffordSpec Geo0702.SpinStructureData Geo0702.BundleData Geo0702.FrameData
open SpinorBundleSpec UnitaryActionSpec SpinCoverSpec
open Specs.Geo0702.Core.AssociatedBundle
open scoped ContDiff

universe u

/-- Descent for a given spin lift, with the prescribed Clifford representation.
The smooth local formula is on decomposable tensors in the common tangent and
spinor charts. Together with linearity it describes the tensor bundle map. -/
def Descent {n m : ℕ} (algebraRep : Cl n →ₐ[ℝ] SpinModuleSpec.End m) : Prop :=
  ∀ {M Q : Type u} [TopologicalSpace M] [TopologicalSpace Q]
    {S : SmoothManifold n .euclidean M} {C : SpinCover n} {D : SmoothSpinCover.{u} C}
    {g : RiemannianMetric S} {o : BundleOrientation (tangentRealization S).space.bundle}
    (F : OrientedFrames D g o) (P : SpinStructure F Q),
    letI := F.frames.topology
    let B := P.val.bundle.toPrincipalBundle
    ∃ (R : Representation ℂ (ULift.{u} (SpinGroup n)) (SpinFiberModel.{u} m)),
      (∀ s ψ, (R.linear s ψ).down = algebraRep (spinVal s.down) ψ.down) ∧
    ∃ (e : SpinFiberModel.{u} m ≃L[ℝ] Euclidean (2 ^ m + 2 ^ m)),
    ∃ A : SmoothRealization B R S e,
    letI := A.addCommGroup
    letI := A.module
    letI := A.topology
    ∃ (J : ComplexStructure A.bundle) (H : HermitianMetric J)
      (rep : ∀ (x : M) (p : Q), B.proj p = x → SpinFiberModel.{u} m ≃ₗ[ℝ] A.Fiber x)
      (tensor : ∀ x, TensorProduct ℝ (TangentSpace S x) (A.Fiber x) →ₗ[ℝ] A.Fiber x),
      (∀ p s ψ, mk B R (B.action.act p s) ψ = mk B R p (R.linear s ψ)) ∧
      (∀ x p hp ψ, A.toQuotient ⟨x, rep x p hp ψ⟩ = mk B R p ψ) ∧
      (∀ x p hp ψ φ, H.form x (rep x p hp ψ) (rep x p hp φ) =
        hermitianPairing ψ.down φ.down) ∧
      (∀ x p hp ψ, J.mulI x (rep x p hp ψ) = rep x p hp (Complex.I • ψ)) ∧
      (∀ x p hp v ψ, tensor x (TensorProduct.tmul ℝ v (rep x p hp ψ)) =
        rep x p hp ⟨SpinModuleSpec.action n m ((markedFrame F P p hp).symm v) ψ.down⟩) ∧
      (∀ x v ψ, tensor x (TensorProduct.tmul ℝ v (J.mulI x ψ)) =
        J.mulI x (tensor x (TensorProduct.tmul ℝ v ψ))) ∧
      ∃ f : Euclidean n →ₗ[ℝ] Euclidean (2 ^ m + 2 ^ m) →ₗ[ℝ] Euclidean (2 ^ m + 2 ^ m),
        ContDiff ℝ ∞ (fun z : Euclidean n × Euclidean (2 ^ m + 2 ^ m) => f z.1 z.2) ∧
        ∀ i : ChartIndex B,
          ∃ b : LocalFrame (tangentRealization S).space.bundle i.val.baseSet i.val.isOpen_baseSet,
            ∀ (x : i.val.baseSet) v ψ,
              tensor x.val (TensorProduct.tmul ℝ ((b.basis x).equivFun.symm v)
                ((A.bundle.trivialization i).symm x.val ψ)) =
                (A.bundle.trivialization i).symm x.val (f v ψ)

/-- The Clifford-model smooth double cover and unitary representation are
unconditional. Only the associated-bundle construction takes a spin lift. -/
def Conclusion : Prop :=
  SpinActionSpec.MemSpinIffEvenWord ∧ SpinActionSpec.QConjugation ∧
  SpinActionSpec.QSurjective ∧ SpinActionSpec.QKernel ∧ CircleDoubleCover ∧
  ∀ (n : ℕ) (hn : 2 ≤ n),
    ∃ e : SpinActionSpec.SO n ≃* MatrixGroup.SO n, IsFrameEquiv e ∧
    ∃ A : MatrixGroup.CayleyGroupAtlas n (Matrix.specialOrthogonalGroup (Fin n) ℝ),
    ∃ B : SpinGroupAtlas n (frameCover hn e) A,
      (∀ g, IsEvenlyCovered (frameCover hn e) g (Fin 2)) ∧
      PathConnectedSpace (SpinGroup n) ∧
      ∀ m : ℕ, (n = 2 * m ∨ n = 2 * m + 1) →
        ∃ algebraRep : Cl n →ₐ[ℝ] SpinModuleSpec.End m,
          (∀ v, algebraRep (ι n v) = SpinModuleSpec.action n m v) ∧
        ∃ ρ : SpinGroup n →* unitary (Operator m),
          (∀ s, ((ρ s : Operator m) : SpinModuleSpec.End m) = algebraRep (spinVal s)) ∧
          SmoothInCoverCharts B ρ ∧
          (∀ s v, ((ρ s : Operator m) : SpinModuleSpec.End m) * SpinModuleSpec.action n m v *
            (((ρ s)⁻¹ : unitary (Operator m)) : Operator m).toLinearMap =
              SpinModuleSpec.action n m ((SpinActionSpec.q n hn s).val v)) ∧
          Descent.{u} algebraRep

end Geo0702.Spin.CliffordDescentSpec
