import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_AlgebraicBranch
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_SeparatingHeight

namespace Specs.JointGeometry.TransverseSlice

open Set MvPolynomial
open scoped ContDiff Topology
open RealAffine AlgebraicBranch NormalData
open GEO13_Tube (UniformTube)
open _root_.JointGeometry.Smooth (Manifold IsSmoothEmbedding)
open _root_.SmoothManifolds.EmbeddedData (euclideanChart)
open _root_.SmoothManifolds.EuclideanTubularData (normalFiber)

noncomputable section

def height {n : ℕ} : Point (n + 1) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (Fin.last n)

def boundaryBase {n : ℕ} (S : Set (Point (n + 1))) : Set (Point n) :=
  (fun b => Fin.snoc b 0) ⁻¹' S

def collarBlock {n : ℕ} (S : Set (Point (n + 1))) (a : ℝ) :
    Set (Point (n + 1)) :=
  {x | Fin.init x ∈ boundaryBase S ∧ x (Fin.last n) ∈ Icc (-a) a}

def PullbackClose {n : ℕ} (S : Set (Point (n + 1))) (ε : ℝ)
    (f : Point (n + 1) → ℝ) : Prop :=
  ∀ x ∈ S, |f x - height x| < ε ∧ ‖fderiv ℝ f x - height‖ < ε

def SliceGeometry {n m : ℕ} (S : Set (Point (n + 1))) (L : Set (Point n))
    (a : ℝ) (g : Point (n + 1) → Point m) (u : Point m → ℝ)
    (Y P' : Set (Point m)) : Prop :=
  ∃ ρ : boundaryBase S → ℝ,
    (∀ b, ρ b ∈ Ioo (-a) a) ∧
    (∀ b (t : ℝ), t ∈ Icc (-a) a →
      (u (g (Fin.snoc b.val t)) = 0 ↔ t = ρ b)) ∧
    (∀ b, 0 < deriv (fun t => u (g (Fin.snoc b.val t))) (ρ b)) ∧
    (∀ b, b.val ∈ L → ρ b = 0) ∧
    (∀ x ∈ S, u (g x) = 0 → x ∈ collarBlock S a) ∧
    ∃ e : boundaryBase S ≃ₜ Y,
      (∀ b, (e b).val = g (Fin.snoc b.val (ρ b))) ∧
      (∀ b, (e b).val ∈ P' ↔ b.val ∈ L) ∧
      (∀ b, ∃ r : Point n → ℝ, ContDiffAt ℝ ∞ r b.val ∧
        ∀ᶠ b' in 𝓝 b, r b'.val = ρ b') ∧
      (∀ b, ∃ f : Point n → Point m, ContDiffAt ℝ ∞ f b.val ∧
        ∀ᶠ b' in 𝓝 b, f b'.val = (e b').val) ∧
      (∀ y, ∃ f : Point m → Point n, ContDiffAt ℝ ∞ f y.val ∧
        ∀ᶠ y' in 𝓝 y, f y'.val = (e.symm y').val)

/-- An embedded bordism double is supplied in its ambient form. Its signed product
collar contains a common closed interval around the seam. The seam is indexed by
its horizontal coordinates, and the prescribed algebraic boundary piece is L. -/
def Construction : Prop :=
  ∀ {d n m : ℕ} {S : Set (Point (n + 1))}
    (M : Manifold (d + 1) .euclidean S)
    (T : Manifold (n + 1) .euclidean (Point (n + 1)))
    (U : UniformTube M T) (L : Set (Point n)) (p : Fin m → Poly n),
    IsCompact S → euclideanChart (n + 1) ∈ T.smoothStructure.val →
    IsSmoothEmbedding M T Subtype.val → d < n →
    IsCompact L → isAlgebraic L → isNonsingular L →
    Ideal.span (range p) = vanishingIdeal L →
    heightSlice L ⊆ S → IsProductAlong S L →
    ∀ a > (0 : ℝ), collarBlock S a ⊆ S →
    IsOpen {x : S | Fin.init x.val ∈ boundaryBase S ∧ |height x.val| < a} →
    ∀ r, 0 < r → r < U.radius → ∀ ε > (0 : ℝ),
    ∃ (η δ : ℝ) (F : NormalQuotients (n + 1)),
      0 < η ∧ 0 < δ ∧ F.Valid ∧
      ∃ (w : Point (n + 1) → Point (n + 1)) (A : Point (n + 1) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ),
        let Z := locus (n + 1 - (d + 1)) F
        let g := fun x => pairPoint (x + w x) (A (x + w x))
        let S' := g '' S
        let P' := (fun x => pairPoint x (F.Q x)) '' heightSlice L
        (∀ x ∈ S, ‖w x‖ < η ∧ ‖fderiv ℝ w x‖ < η) ∧
        (∀ x : S, w x.val ∈ normalFiber M Subtype.val x ∧
          dotProduct (w x.val) (w x.val) < r ^ 2) ∧
        (∀ x ∈ S, ContDiffAt ℝ ∞ g x) ∧
        S' = {y ∈ Z | basePoint y ∈ openTube U r ∧ matrixPoint y = A (basePoint y)} ∧
        IsCompact S' ∧ S' ⊆ Z ∧ IsClopen (Subtype.val ⁻¹' S' : Set Z) ∧
        (∀ x ∈ heightSlice L, w x = 0 ∧ A x = F.Q x) ∧
        P' ⊆ S' ∧ IsCompact P' ∧ isAlgebraic P' ∧ isNonsingular P' ∧
        ∃ (q b : Poly _) (Y : Set (Ambient (n + 1))),
          let u := fun y => eval y q / eval y b
          q ∈ vanishingIdeal P' ∧ (∀ y, 0 < eval y b) ∧
          (∀ y ∈ Z \ S', 0 < u y) ∧
          RelativeApprox.C1Close S' δ u (height.comp
            (ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Fin.castAdd _ i))) ∧
          PullbackClose S ε (u ∘ g) ∧
          Y = Z ∩ zeroLocus {q} ∧ P' ⊆ Y ∧ IsClopen (Subtype.val ⁻¹' P' : Set Y) ∧
          IsCompact Y ∧ isAlgebraic Y ∧ isNonsingular Y ∧
          (∀ y : Y, localDimension (evalPoint y) = (d : WithBot ℕ∞)) ∧
          SliceGeometry S L a g u Y P'

end
end Specs.JointGeometry.TransverseSlice
