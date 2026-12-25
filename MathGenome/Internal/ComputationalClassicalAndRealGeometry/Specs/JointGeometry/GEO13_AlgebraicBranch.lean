import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_NormalData
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_NormalGraph
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_SpectralProjector
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_LabeledUnion

namespace Specs.JointGeometry.AlgebraicBranch

open RealAffine SpectralProjector NormalData
open _root_.JointGeometry.Smooth (Manifold IsSmoothEmbedding)
open _root_.SmoothManifolds.EmbeddedData (euclideanChart)
open _root_.SmoothManifolds.EuclideanTubularData (normalFiber)
open GEO13_Tube (UniformTube)
open Set Matrix MvPolynomial Filter Topology
open scoped ContDiff Matrix.Norms.Elementwise
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

noncomputable section

abbrev Ambient (n : ℕ) := Point (n + n * n)

def basePoint {n : ℕ} (y : Ambient n) : Point n :=
  fun i => y (Fin.castAdd (n * n) i)

def matrixPoint {n : ℕ} (y : Ambient n) : Mat n :=
  fun i j => y (Fin.natAdd n (finProdFinEquiv (i, j)))

def pairPoint {n : ℕ} (x : Point n) (A : Mat n) : Ambient n :=
  Fin.append x (fun i => A (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)

structure NormalQuotients (n : ℕ) where
  matrixNumerator : Matrix (Fin n) (Fin n) (Poly n)
  matrixDenominator : Poly n
  vectorNumerator : Fin n → Poly n
  vectorDenominator : Poly n

def NormalQuotients.Valid {n : ℕ} (F : NormalQuotients n) : Prop :=
  F.matrixNumeratorᵀ = F.matrixNumerator ∧
    (∀ x, 0 < eval x F.matrixDenominator) ∧
    (∀ x, 0 < eval x F.vectorDenominator)

def NormalQuotients.Q {n : ℕ} (F : NormalQuotients n) (x : Point n) : Mat n :=
  fun i j => eval x (F.matrixNumerator i j) / eval x F.matrixDenominator

def NormalQuotients.v {n : ℕ} (F : NormalQuotients n) (x : Point n) : Point n :=
  fun i => eval x (F.vectorNumerator i) / eval x F.vectorDenominator

/-- Polynomial equations with the denominators removed. -/
def equations {n : ℕ} (k : ℕ) (F : NormalQuotients n) : Set (Poly (n + n * n)) :=
  let A : Matrix (Fin n) (Fin n) (Poly (n + n*n)) :=
    fun i j => X (Fin.natAdd n (finProdFinEquiv (i,j)))
  let N := F.matrixNumerator.map (rename (Fin.castAdd (n*n)))
  let v := fun i => rename (Fin.castAdd (n*n)) (F.vectorNumerator i)
  (range (fun ij : Fin n × Fin n => (Aᵀ - A) ij.1 ij.2) ∪
   range (fun ij : Fin n × Fin n => (A * A - A) ij.1 ij.2) ∪
   range (fun ij : Fin n × Fin n => (A * N - N * A) ij.1 ij.2) ∪
   {A.trace - C (k : ℝ)}) ∪ range (A *ᵥ v)

def locus {n : ℕ} (k : ℕ) (F : NormalQuotients n) : Set (Ambient n) :=
  zeroLocus (equations k F)

def ClearedEquations : Prop :=
  ∀ {n k : ℕ} (F : NormalQuotients n), F.Valid → ∀ y : Ambient n,
    y ∈ locus k F ↔
      IsProjector k (matrixPoint y) ∧
      Commute (F.Q (basePoint y)) (matrixPoint y) ∧
      matrixPoint y *ᵥ F.v (basePoint y) = 0

def projectorMatrix {n : ℕ} (B : Point n →L[ℝ] Point n) : Mat n :=
  fun i j => B (Pi.single j 1) i

/-- The selected columns of the projector. -/
def columnFrame {n k : ℕ} (J : Fin k ↪ Fin n) (A : Mat n) :
    Matrix (Fin n) (Fin k) ℝ := fun i j => A i (J j)

/-- Left inverse of the column frame on its image. The formula is rational
where the Gram determinant is nonzero. -/
def frameCoordinates {n k : ℕ} (J : Fin k ↪ Fin n) (A : Mat n) (v : Point n) : Point k :=
  let E := columnFrame J A
  ((Eᵀ * E)⁻¹ * Eᵀ) *ᵥ (A *ᵥ v)

/-- The projected equation in independent-column coordinates has full rank
when the derivative of its ambient realization has image equal to the fiber. -/
def FrameRank : Prop :=
  ∀ {n k : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E → Mat n) (v : E → Point n) (z : E),
    ContinuousAt A z → IsProjector k (A z) →
    (∀ᶠ x in nhds z, IsProjector k (A x)) →
    A z *ᵥ v z = 0 →
    DifferentiableAt ℝ (fun x => A x *ᵥ v x) z →
    LinearMap.range (fderiv ℝ (fun x => A x *ᵥ v x) z).toLinearMap =
      LinearMap.range (A z).toLin' →
    ∃ J : Fin k ↪ Fin n,
      IsUnit ((columnFrame J (A z))ᵀ * columnFrame J (A z)) ∧
      (∀ᶠ x in nhds z, frameCoordinates J (A x) (v x) = 0 ↔ A x *ᵥ v x = 0) ∧
      Function.Surjective (fderiv ℝ (fun x => frameCoordinates J (A x) (v x)) z)

def openTube {d n : ℕ} {S : Set (Point n)} {M : Manifold d .euclidean S}
    {T : Manifold n .euclidean (Point n)} (U : UniformTube M T) (r : ℝ) :
    Set (Point n) :=
  {x ∈ U.neighborhood | dotProduct (GEO13_NormalGraph.displacement U x)
    (GEO13_NormalGraph.displacement U x) < r ^ 2}

/-- The normal graph over the given double. Both directions have smooth
ambient extensions, with the inverse induced by the tube base map. -/
def BranchConclusion {d n : ℕ} {S : Set (Point n)} {M : Manifold d .euclidean S}
    {T : Manifold n .euclidean (Point n)} (U : UniformTube M T)
    (P : Set (Point n)) (r ε : ℝ) (F : NormalQuotients n) : Prop :=
  let k := n - d
  let Z := locus k F
  let B : S → Mat n := fun p => projectorMatrix (U.projector p)
  ∃ (Ω : Set (Point n)) (A : Point n → Mat n) (w : Point n → Point n),
    IsOpen Ω ∧ GEO13_NormalGraph.closedTube U r ⊆ Ω ∧
    ContDiffOn ℝ ∞ A Ω ∧ ContDiffOn ℝ ∞ w U.neighborhood ∧
    (∀ x ∈ Ω, IsProjector k (A x) ∧ Commute (F.Q x) (A x) ∧
      (1 / 2 : ℝ) ∉ spectrum ℝ (F.Q x) ∧ IsUpperProjector (F.Q x) (A x)) ∧
    (∀ p : S, w p.val ∈ normalFiber M Subtype.val p ∧
      dotProduct (w p.val) (w p.val) < r ^ 2 ∧
      ‖w p.val‖ < ε ∧ ‖fderiv ℝ w p.val‖ < ε) ∧
    (∀ p : S, p.val ∈ P → w p.val = 0 ∧ A p.val = B p ∧
      F.Q p.val = B p ∧ F.v p.val = 0) ∧
    let g : Point n → Ambient n := fun x => pairPoint (x + w x) (A (x + w x))
    let S' := g '' S
    let P' := (fun x => pairPoint x (F.Q x)) '' P
    S' = {y ∈ Z | basePoint y ∈ openTube U r ∧ matrixPoint y = A (basePoint y)} ∧
    IsCompact S' ∧ S' ⊆ Z ∧ IsClopen (Subtype.val ⁻¹' S' : Set Z) ∧
    (∀ y : Z, y.val ∈ S' →
      isNonsingularAt y ∧ localDimension (evalPoint y) = (d : WithBot ℕ∞)) ∧
    (∃ e : S ≃ₜ S', (∀ p, (e p).val = g p.val) ∧
      (∀ y, ∃ hy : basePoint y.val ∈ U.neighborhood,
        e.symm y = U.base ⟨basePoint y.val, hy⟩) ∧
      (∀ p : S, ContDiffAt ℝ ∞ g p.val) ∧
      (∀ y : S', ContDiffAt ℝ ∞ (GEO13_NormalGraph.base U ∘ basePoint) y.val)) ∧
    P' = (fun p : {p : S // p.val ∈ P} => pairPoint p.val.val (B p.val)) '' univ ∧
    P' ⊆ S' ∧ IsCompact P' ∧ isAlgebraic P' ∧ isNonsingular P'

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
    ∀ r, 0 < r → r < U.radius → ∀ ε > (0 : ℝ),
    ∃ F : NormalQuotients (n + 1), F.Valid ∧ BranchConclusion U (heightSlice L) r ε F

end
end Specs.JointGeometry.AlgebraicBranch
