import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.OrthogonalGroup
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.SpinAction
import Mathlib.Topology.Covering.Basic
import Mathlib.Analysis.Complex.Circle

noncomputable section

namespace Geo0702.SpinCoverSpec

open CliffordSpec
open SmoothManifolds.ModelData SmoothManifolds.AtlasData Set
open scoped ContDiff InnerProductSpace

namespace MatrixGroup
export Specs.Geo0702.Core.OrthogonalGroup
  (Mat SO Plane dim rotate CayleyGroupAtlas)
end MatrixGroup

/-- The ordered standard orthonormal frame of the Euclidean model. -/
def axis (n : ℕ) (i : Fin n) : V n := EuclideanSpace.single i 1

/-- Matrix entries in that frame, with the image of the j-th axis in column j. -/
def frameMatrix {n : ℕ} (g : SpinActionSpec.SO n) : MatrixGroup.Mat n :=
  fun i j => ⟪axis n i, g.val (axis n j)⟫_ℝ

def IsFrameEquiv {n : ℕ} (e : SpinActionSpec.SO n ≃* MatrixGroup.SO n) : Prop :=
  ∀ g, (e g).val = frameMatrix g

def FrameIdentification : Prop :=
  ∀ n : ℕ, ∃ e : SpinActionSpec.SO n ≃* MatrixGroup.SO n, IsFrameEquiv e

/-- The conjugation map written in the ordered standard frame. -/
def frameCover {n : ℕ} (hn : 2 ≤ n) (e : SpinActionSpec.SO n ≃* MatrixGroup.SO n) :
    SpinGroup n →* MatrixGroup.SO n := e.toMonoidHom.comp (SpinActionSpec.q n hn)

/-- The plane rotation and its lift use the same oriented pair of axes. -/
def PlaneLifts : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n) (p : MatrixGroup.Plane n),
    ∃ lift : ℝ → SpinGroup n, Continuous lift ∧ lift 0 = 1 ∧
      (∀ t, spinVal (lift t) =
        Real.cos (t / 2) • (1 : Cl n) +
          Real.sin (t / 2) • (ι n (axis n p.val.1) * ι n (axis n p.val.2))) ∧
      ∀ t, frameMatrix (SpinActionSpec.q n hn (lift t)) = MatrixGroup.rotate p t

/-- A smooth group atlas for the given subspace topology. The cover is a local
diffeomorphism, expressed by agreement of its coordinates with the matrix
group coordinates on each source. Smoothness into the finite dimensional
Clifford algebra is expressed in all real linear coordinates. -/
structure SpinGroupAtlas (n : ℕ) (f : SpinGroup n →* MatrixGroup.SO n)
    (A : MatrixGroup.CayleyGroupAtlas n (Matrix.specialOrthogonalGroup (Fin n) ℝ)) where
  manifold : SmoothManifold (MatrixGroup.dim n) .euclidean (SpinGroup n)
  chart : SpinGroup n → ModelChart (MatrixGroup.dim n) .euclidean (SpinGroup n)
  atlas_eq : manifold.topologicalManifold.atlas = range chart
  maximal_eq : manifold.smoothStructure.val = maximalExtension ⊤ (range chart)
  center : ∀ s, s ∈ (chart s).source
  cover_source : ∀ s u, u ∈ (chart s).source → f u ∈ (A.chart (f s)).source
  cover_coord : ∀ s u, u ∈ (chart s).source → chart s u = A.chart (f s) (f u)
  inclusion_smooth : ∀ s x, x ∈ (chart s).target → ∀ l : Cl n →ₗ[ℝ] ℝ,
    ContDiffAt ℝ ∞ (fun z : Euclidean (MatrixGroup.dim n) =>
      l (spinVal ((chart s).symm ⟨z, mem_univ z⟩))) x.val
  mul_continuous : Continuous (fun xy : SpinGroup n × SpinGroup n => xy.1 * xy.2)
  inv_continuous : Continuous (fun s : SpinGroup n => s⁻¹)
  mul_smooth : ∀ p q s x y, x ∈ (chart p).target → y ∈ (chart q).target →
    (chart p).symm x * (chart q).symm y ∈ (chart s).source →
    ContDiffAt ℝ ∞ (fun z : Euclidean (MatrixGroup.dim n) × Euclidean (MatrixGroup.dim n) =>
      (chart s ((chart p).symm ⟨z.1, mem_univ z.1⟩ *
        (chart q).symm ⟨z.2, mem_univ z.2⟩)).val) (x.val, y.val)
  inv_smooth : ∀ p q x, x ∈ (chart p).target → ((chart p).symm x)⁻¹ ∈ (chart q).source →
    ContDiffAt ℝ ∞ (fun z : Euclidean (MatrixGroup.dim n) =>
      (chart q (((chart p).symm ⟨z, mem_univ z⟩)⁻¹)).val) x.val

def SmoothDoubleCover : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n) (e : SpinActionSpec.SO n ≃* MatrixGroup.SO n),
    IsFrameEquiv e →
    ∃ A : MatrixGroup.CayleyGroupAtlas n (Matrix.specialOrthogonalGroup (Fin n) ℝ),
      Nonempty (SpinGroupAtlas n (frameCover hn e) A) ∧
      (∀ g, IsEvenlyCovered (frameCover hn e) g (Fin 2)) ∧
      PathConnectedSpace (SpinGroup n)

/-- The two standard circle identifications make the rank-two cover the
squaring homomorphism of the unit complex circle. -/
def CircleDoubleCover : Prop :=
  ∀ e : SpinActionSpec.SO 2 ≃* MatrixGroup.SO 2, IsFrameEquiv e →
    ∃ (a : Circle ≃* SpinGroup 2) (b : Circle ≃* MatrixGroup.SO 2),
      Continuous a ∧ Continuous a.symm ∧ Continuous b ∧ Continuous b.symm ∧
      (∀ z, spinVal (a z) = (z : ℂ).re • (1 : Cl 2) +
        (z : ℂ).im • (ι 2 (axis 2 0) * ι 2 (axis 2 1))) ∧
      (∀ (z : Circle), (b z).val =
        !![(z : ℂ).re, -(z : ℂ).im; (z : ℂ).im, (z : ℂ).re]) ∧
      ∀ z, frameCover (by decide) e (a z) = b (z ^ 2)

end Geo0702.SpinCoverSpec
