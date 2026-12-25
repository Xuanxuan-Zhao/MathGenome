import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Tube
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_RelativeApprox
import Mathlib.LinearAlgebra.Matrix.Adjugate

namespace Specs.JointGeometry.NormalData

open Set Matrix MvPolynomial
open RealAffine RelativeApprox GEO13_Tube
open _root_.JointGeometry.Smooth (Manifold IsSmoothEmbedding)
open _root_.SmoothManifolds.EmbeddedData (euclideanChart)
open _root_.SmoothManifolds.EuclideanTubularData (normalFiber)
open scoped ContDiff Matrix

noncomputable section

def gram {R : Type*} [CommRing R] {k n : ℕ} (G : Matrix (Fin k) (Fin n) R) :=
  G * Gᵀ

def gramNumerator {R : Type*} [CommRing R] {k n : ℕ} (G : Matrix (Fin k) (Fin n) R) :=
  Gᵀ * (gram G).adjugate * G

/-- Full-rank and deficient-rank forms of the Gram-adjugate identity. -/
def GramIdentity : Prop :=
  ∀ {k n : ℕ} (G : Matrix (Fin k) (Fin n) ℝ),
    0 ≤ (gram G).det ∧
    ((gram G).det = 0 → gramNumerator G = 0) ∧
    ∀ B : Matrix (Fin n) (Fin n) ℝ,
      B.IsSymm → B * B = B → LinearMap.range B.toLin' = LinearMap.range Gᵀ.toLin' →
      (gram G).det ≠ 0 → gramNumerator G = (gram G).det • B

/-- A real polynomial quotient with a denominator positive on the whole ambient space. -/
def PositiveQuotient {n : ℕ} (f : Point n → ℝ) : Prop :=
  ∃ p q : Poly n, (∀ x, 0 < eval x q) ∧ ∀ x, f x = eval x p / eval x q

/-- The polynomial matrices already include the zero columns for height. -/
def GramExtension : Prop :=
  ∀ {n k l : ℕ} {ι : Type} [Fintype ι] (P : Set (Point n)) (e : Fin l → Poly n)
    (G : ι → Matrix (Fin k) (Fin n) (Poly n))
    (B : Point n → Matrix (Fin n) (Fin n) ℝ),
    P = zeroLocus (range e) →
    (∀ x ∈ P, (B x).IsSymm ∧ (B x) * (B x) = B x ∧
      (∀ j, LinearMap.range (((G j).map (eval x))ᵀ).toLin' ≤
        LinearMap.range (B x).toLin') ∧
      Module.finrank ℝ (LinearMap.range (B x).toLin') = k ∧
      ∃ j, (gram ((G j).map (eval x))).det ≠ 0) →
    ∃ N : Matrix (Fin n) (Fin n) (Poly n), ∃ D : Poly n,
      N.IsSymm ∧ (∀ x, 0 < eval x D) ∧
      (∀ x ∈ P, ((eval x).mapMatrix N) = eval x D • B x) ∧
      (P = ∅ → N = 0 ∧ D = 1) ∧
      (P.Nonempty →
        N = ∑ j, gramNumerator (G j) ∧
        D = (∑ j, (gram (G j)).det) + ∑ i, e i ^ 2)

/-- Relative approximation of the smooth matrix and displacement on a compact
subset of their common open domain. The matrix interpolant supplies the values
on the entire preserved algebraic set. -/
def RelativeNormalApproximation : Prop :=
  ∀ {n m : ℕ} (P : Set (Point n)) (p : Fin m → Poly n)
    (K O : Set (Point n))
    (B : Point n → Matrix (Fin n) (Fin n) ℝ) (w : Point n → Point n)
    (N : Matrix (Fin n) (Fin n) (Poly n)) (D : Poly n),
    IsCompact P → isAlgebraic P → isNonsingular P →
    Ideal.span (range p) = vanishingIdeal P →
    IsCompact K → IsOpen O → P ⊆ O → K ⊆ O →
    (∀ i j, ContDiffOn ℝ ∞ (fun x => B x i j) O) →
    (∀ i, ContDiffOn ℝ ∞ (fun x => w x i) O) →
    (∀ x ∈ O, (B x).IsSymm) →
    N.IsSymm → (∀ x, 0 < eval x D) →
    (∀ x ∈ P, ((eval x).mapMatrix N) = eval x D • B x ∧ w x = 0) →
    ∀ ε > (0 : ℝ),
    ∃ (Q : Point n → Matrix (Fin n) (Fin n) ℝ) (v : Point n → Point n),
      (∀ x, (Q x).IsSymm) ∧
      (∀ i j, PositiveQuotient (fun x => Q x i j)) ∧
      (∀ i, PositiveQuotient (fun x => v x i)) ∧
      (∀ x ∈ P, Q x = B x ∧ v x = 0) ∧
      (∀ i j, C1Close K ε (fun x => Q x i j) (fun x => B x i j)) ∧
      (∀ i, C1Close K ε (fun x => v x i) (fun x => w x i))

/-- The smaller closed normal disk, mapped into ambient space by normal addition. -/
def closedTube {d n : ℕ} {S : Set (Point n)} {M : Manifold d .euclidean S}
    {T : Manifold n .euclidean (Point n)} (U : UniformTube M T) (r : ℝ) :
    Set (Point n) :=
  (fun z : normalDisk M U.radius => (U.addition z).val) ''
    {z | dotProduct z.val.val.2 z.val.val.2 ≤ r ^ 2}

/-- Horizontal gradients of the generators of the preserved locus in the
horizontal hyperplane. The full ambient equations also include height. -/
def horizontalGradients {n k m : ℕ} (p : Fin m → Poly n)
    (J : Fin k ↪ Fin m) : Matrix (Fin k) (Fin (n + 1)) (Poly (n + 1)) :=
  fun a => Fin.snoc
    (fun i => rename Fin.castSucc (pderiv i (p (J a)))) 0

def NormalApproximationOn {d n : ℕ} {S : Set (Point n)} 
    {M : Manifold d .euclidean S} {T : Manifold n .euclidean (Point n)}
    (U : UniformTube M T) (P : Set (Point n)) (r ε : ℝ) : Prop :=
    ∃ (b : Point n → Matrix (Fin n) (Fin n) ℝ)
      (w : Point n → Point n)
      (Q : Point n → Matrix (Fin n) (Fin n) ℝ)
      (v : Point n → Point n),
      (∀ x : U.neighborhood, ∀ i j,
        b x.val i j = U.projector (U.base x) (Pi.single j 1) i) ∧
      (∀ x : U.neighborhood, w x.val = x.val - (U.base x).val) ∧
      (∀ x, (Q x).IsSymm) ∧
      (∀ i j, PositiveQuotient (fun x => Q x i j)) ∧
      (∀ i, PositiveQuotient (fun x => v x i)) ∧
      (∀ x ∈ P, Q x = b x ∧ v x = 0) ∧
      (∀ i j, C1Close (closedTube U r) ε (fun x => Q x i j) (fun x => b x i j)) ∧
      (∀ i, C1Close (closedTube U r) ε (fun x => v x i) (fun x => w x i))

/-- Approximation on the actual normal tube, with the matrix determined by
the tube's orthogonal normal projection and displacement by its nearest base.
The compatibility hypotheses express the gradient description of the
horizontal normal along the preserved slice. -/
def TubeNormalApproximation : Prop :=
  ∀ {d n m l : ℕ} {S : Set (Point (n + 1))} (M : Manifold d .euclidean S)
    (T : Manifold (n + 1) .euclidean (Point (n + 1)))
    (U : UniformTube M T) (P : Set (Point (n + 1)))
    (p : Fin m → Poly n) (e : Fin l → Poly (n + 1)),
    IsCompact S → euclideanChart (n + 1) ∈ T.smoothStructure.val →
    IsSmoothEmbedding M T Subtype.val → d < n + 1 →
    IsCompact P → isAlgebraic P → isNonsingular P → P ⊆ S →
    Ideal.span (range e) = vanishingIdeal P → P = zeroLocus (range e) →
    (∀ (x : S), x.val ∈ P →
      (∀ J : Fin (n + 1 - d) ↪ Fin m,
        LinearMap.range
          (((horizontalGradients p J).map (eval x.val))ᵀ).toLin' ≤
            normalFiber M Subtype.val x) ∧
      (∃ J : Fin (n + 1 - d) ↪ Fin m,
        (gram ((horizontalGradients p J).map (eval x.val))).det ≠ 0)) →
    ∀ r, 0 < r → r < U.radius → ∀ ε > (0 : ℝ),
    NormalApproximationOn U P r ε

/-- The preserved horizontal algebraic locus, embedded at height zero. -/
def heightSlice {n : ℕ} (L : Set (Point n)) : Set (Point (n + 1)) :=
  {x | x ∘ Fin.castSucc ∈ L ∧ x (Fin.last n) = 0}

/-- The product collar gives local horizontal projection into the preserved
locus along the double. The dimension parameter counts the horizontal slice
before introducing the collar coordinate. -/
def CollaredNormalApproximation : Prop :=
  ∀ {d n m : ℕ} {S : Set (Point (n + 1))}
    (M : Manifold (d + 1) .euclidean S)
    (T : Manifold (n + 1) .euclidean (Point (n + 1)))
    (U : UniformTube M T) (L : Set (Point n)) (p : Fin m → Poly n),
    IsCompact S → euclideanChart (n + 1) ∈ T.smoothStructure.val →
    IsSmoothEmbedding M T Subtype.val → d < n →
    IsCompact L → isAlgebraic L → isNonsingular L →
    (∀ x : L, localDimension (evalPoint x) = (d : WithBot ℕ∞)) →
    Ideal.span (range p) = vanishingIdeal L →
    heightSlice L ⊆ S →
    (∀ x : S, x.val ∈ heightSlice L →
      ∀ᶠ y : S in nhds x, y.val ∘ Fin.castSucc ∈ L) →
    ∀ r, 0 < r → r < U.radius → ∀ ε > (0 : ℝ),
    NormalApproximationOn U (heightSlice L) r ε

/-- Local equality with the cylinder over the horizontal algebraic locus,
as supplied by the product collar. -/
def IsProductAlong {n : ℕ} (S : Set (Point (n + 1))) (L : Set (Point n)) : Prop :=
  ∀ x : L, ∀ᶠ z : Point (n + 1) in nhds (Fin.snoc x.val 0),
    (z ∈ S ↔ z ∘ Fin.castSucc ∈ L)

/-- On a product collar the horizontal Jacobian has precisely the normal
rank of the double. No separate algebraic dimension or rank is required. -/
def ProductCollarNormalApproximation : Prop :=
  ∀ {d n m : ℕ} {S : Set (Point (n + 1))}
    (M : Manifold (d + 1) .euclidean S)
    (T : Manifold (n + 1) .euclidean (Point (n + 1)))
    (U : UniformTube M T) (L : Set (Point n)) (p : Fin m → Poly n),
    IsCompact S → euclideanChart (n + 1) ∈ T.smoothStructure.val →
    IsSmoothEmbedding M T Subtype.val → d < n →
    IsCompact L → isAlgebraic L → isNonsingular L →
    Ideal.span (range p) = vanishingIdeal L →
    IsProductAlong S L →
    ∀ r, 0 < r → r < U.radius → ∀ ε > (0 : ℝ),
    NormalApproximationOn U (heightSlice L) r ε

end
end Specs.JointGeometry.NormalData
