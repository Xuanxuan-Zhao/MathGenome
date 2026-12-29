import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.ClosedDuality
import Mathlib.Analysis.Normed.Operator.Compact.Basic

noncomputable section
open TopologicalSpace
open scoped ContDiff
namespace JointExpansions.AN19.SmoothingCompact
open ClosedDuality
variable {n p q : ℕ} {A : SmoothAtlas n} {D : FrameBundle A q} {R : FrameBundle A p}

/-- Smooth kernel coefficients with the input density included. Only the
output change of frame is needed, since the input partition is fixed. -/
structure KernelData (D : FrameBundle A q) (R : FrameBundle A p) where
  val : A.Index → A.Index → Fin p → Fin q → E n × E n → ℂ
  smooth : ∀ i j a b, ContDiffOn ℝ ∞ (val i j a b)
    (rectangle (patch A i) (patch A j) : Set _)
  glue : ∀ i k j (t : ↥(patch A k)) (x : ↥(patch A i)),
    (A.chart i).symm x = (A.chart k).symm t →
    ∀ a b y, y ∈ patch A j →
      val i j a b (x,y) = ∑ c, R.S i k t a c * val k j c b (t,y)

def slice (K : KernelData D R) (i j : A.Index) (a : Fin p) (b : Fin q)
    (x : ↥(patch A i)) (χ : TestSpace (patch A j)) : TestSpace (patch A j) :=
  P102.U4.coefficientTestProduct ⟨fun y => K.val i j a b (x,y),
    (K.smooth i j a b).comp (contDiffOn_const.prodMk contDiffOn_id)
      (fun _ hy => ⟨x.property,hy⟩)⟩ χ

def Expected.compact : Prop :=
  ∀ {n p q : ℕ} {A : SmoothAtlas n} [CompactSpace A.Base]
    {D : FrameBundle A q} {R : FrameBundle A p}
    (K : KernelData D R) (L : FiniteLocalization A) (s t : ℝ),
    ∃ T : Ambient L q →L[ℂ] Ambient L p, IsCompactOperator T ∧
      ∀ u : ClosedSobolev D s, ∃ (v : ClosedSobolev R t) (f : BundleSection R),
        SmoothSection f ∧ RepresentsSection f v.val ∧ T (ClosedDuality.coords L u) = ClosedDuality.coords L v ∧
        ∀ i (x : ↥(patch A i)) a, f.val i x a =
          ∑ k, ∑ b, u.val.val (L.idx k) b (slice K i (L.idx k) a b x (L.cut k))
end JointExpansions.AN19.SmoothingCompact
