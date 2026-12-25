import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_ChartSmooth
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_LabeledUnion
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Examples.RealProjectiveSpace
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace

namespace Specs.JointGeometry.ProjectorModels

open RealAffine MvPolynomial Set
open _root_.SmoothManifolds.ProjectiveData
open _root_.SmoothManifolds.SphereTorusData (Sphere)
open _root_.SmoothManifolds.AtlasData (maximalExtension)
open _root_.SmoothManifolds.ProductData (ProductCoordinates productAtlas)
open _root_.JointGeometry.Smooth (Manifold Diffeomorph IsSmoothEmbedding)
open scoped BigOperators ContDiff

noncomputable section

abbrev Ix (d : ℕ) := Fin (d + 1)
abbrev size (d : ℕ) := (d + 1) * (d + 1)
abbrev Vec (d : ℕ) := Ix d → ℝ
abbrev Mat (d : ℕ) := Matrix (Ix d) (Ix d) ℝ

def matrixOf {d : ℕ} (x : Point (size d)) : Mat d :=
  fun i j => x (finProdFinEquiv (i, j))

def coordinatesOf {d : ℕ} (A : Mat d) : Point (size d) :=
  fun k => A (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

def projectorSet (d : ℕ) : Set (Point (size d)) :=
  {x | (matrixOf x).transpose = matrixOf x ∧
    matrixOf x * matrixOf x = matrixOf x ∧ (matrixOf x).trace = 1}

def lineProjector {d : ℕ} (v : Vec d) : Mat d :=
  fun i j => v i * v j / (∑ k, v k ^ 2)

def normalizedColumn {d : ℕ} (A : Mat d) (i : Ix d) : Vec d :=
  fun j => A j i / A i i

def padIndex {a b : ℕ} (h : a ≤ b) : Ix a ↪ Ix b :=
  Fin.castLEEmb (Nat.succ_le_succ h)

def padMatrix {a b : ℕ} (h : a ≤ b) (A : Mat a) : Mat b :=
  fun i j => if hi : ∃ k, padIndex h k = i then
    if hj : ∃ k, padIndex h k = j then A (Classical.choose hi) (Classical.choose hj)
    else 0 else 0

def scalar {a b : ℕ} (h : a ≤ b) (v : Vec a) (w : Vec b) : ℝ :=
  ∑ k, v k * w (padIndex h k)

def incidenceSet {a b : ℕ} (h : a ≤ b) : Set (Point (size a + size b)) :=
  {z | LabeledUnion.left z ∈ projectorSet a ∧ LabeledUnion.right z ∈ projectorSet b ∧
    padMatrix h (matrixOf (LabeledUnion.left z)) * matrixOf (LabeledUnion.right z) = 0}

def orthogonalLines {a b : ℕ} (h : a ≤ b) :
    Set (RealProjectiveSpace a × RealProjectiveSpace b) :=
  {p | ∃ (v : Sphere a) (w : Sphere b), projectiveProjection v = p.1 ∧
    projectiveProjection w = p.2 ∧ scalar h v.val w.val = 0}

abbrev projectorSetType := (d : ℕ) → Set (Point (size d))
abbrev lineProjectorType := ∀ {d : ℕ}, Vec d → Mat d
abbrev normalizedColumnType := ∀ {d : ℕ}, Mat d → Ix d → Vec d
abbrev padMatrixType := ∀ {a b : ℕ}, a ≤ b → Mat a → Mat b
abbrev incidenceSetType := ∀ {a b : ℕ}, a ≤ b → Set (Point (size a + size b))
abbrev orthogonalLinesType := ∀ {a b : ℕ}, a ≤ b → Set (RealProjectiveSpace a × RealProjectiveSpace b)

def ChartFormulas : Prop :=
  (∀ (d : ℕ) (x : projectorSet d),
    (matrixOf x.val).rank = 1 ∧ (∃ i, matrixOf x.val i i ≠ 0) ∧
      ∀ i, matrixOf x.val i i ≠ 0 →
        normalizedColumn (matrixOf x.val) i i = 1 ∧
        lineProjector (normalizedColumn (matrixOf x.val) i) = matrixOf x.val) ∧
  (∀ (d : ℕ) (v : Vec d), v ≠ 0 → coordinatesOf (lineProjector v) ∈ projectorSet d) ∧
  (∀ (d : ℕ) (i : Ix d) (v : Vec d), v i = 1 →
    lineProjector v i i ≠ 0 ∧ normalizedColumn (lineProjector v) i = v)

def normalizedPolys {a b : ℕ} (i : Ix a) (j : Ix b) :
    (Ix a → Poly (a + b)) × (Ix b → Poly (a + b)) :=
  (i.insertNth 1 (fun k => X (Fin.castAdd b k)),
   j.insertNth 1 (fun k => X (Fin.natAdd a k)))

/-- After substitution of the two normalized chart vectors, these are the
numerators of the entries of the padded matrix product, with a common denominator. -/
def incidencePolys {a b : ℕ} (h : a ≤ b) (i : Ix a) (j : Ix b) :
    Poly (a + b) × (Ix b → Ix b → Poly (a + b)) :=
  let (v, w) := normalizedPolys i j
  let f := ∑ k, v k * w (padIndex h k)
  (f, fun r s =>
    (if hr : ∃ k, padIndex h k = r then v (Classical.choose hr) else 0) * w s * f)

def IncidenceIdeal : Prop :=
  ∀ (a b : ℕ) (h : a ≤ b) (i : Ix a) (j : Ix b),
    let (f, entries) := incidencePolys h i j
    Ideal.span (Set.range fun rs : Ix b × Ix b => entries rs.1 rs.2) =
      Ideal.span ({f} : Set (Poly (a + b))) ∧
    ∀ (u : Point (a + b)),
      let v := i.insertNth 1 (LabeledUnion.left u)
      let w := j.insertNth 1 (LabeledUnion.right u)
      let D := (∑ k, v k ^ 2) * (∑ k, w k ^ 2)
      eval u f = scalar h v w ∧ D ≠ 0 ∧
      ∀ r s, (padMatrix h (lineProjector v) * lineProjector w) r s = eval u (entries r s) / D

/-- The differential in the second normalized line chart is nonzero.
The direction has zero pivot coordinate, so the path stays in the chart. -/
def IncidenceTransverse : Prop :=
  ∀ (a b : ℕ) (h : a ≤ b) (i : Ix a) (j : Ix b)
    (v : Vec a) (w : Vec b), v i = 1 → w j = 1 → scalar h v w = 0 →
    ∃ u : Vec b, u j = 0 ∧
      HasDerivAt (fun t : ℝ => scalar h v (w + t • u)) 1 0

def AlgebraicModels : Prop :=
  (∀ d, IsCompact (projectorSet d) ∧ isAlgebraic (projectorSet d) ∧
    isNonsingular (projectorSet d) ∧
    ∀ x : projectorSet d, localDimension (evalPoint x) = (d : WithBot ℕ∞)) ∧
  (∀ (a b : ℕ) (_ : 2 ≤ a) (h : a ≤ b),
    IsCompact (incidenceSet h) ∧ isAlgebraic (incidenceSet h) ∧
    isNonsingular (incidenceSet h) ∧
    ∀ x : incidenceSet h, localDimension (evalPoint x) = ((a + b - 1 : ℕ) : WithBot ℕ∞))

/-- Diffeomorphisms to the embedded graph smooth structures, with the specified
projector formula. The incidence manifold has the structure induced by its
smooth embedding in the product of the standard projective manifolds. -/
def SmoothModels : Prop :=
  (∀ d,
    ∃ (P : Manifold d .euclidean (RealProjectiveSpace d))
      (S : Manifold d .euclidean (LabeledUnion.euclidean (projectorSet d))),
      P.smoothStructure.val = maximalExtension ⊤ (projectiveAtlas d) ∧
      ChartSmooth.IsGraphSmooth S ∧
      ∃ e : Diffeomorph P S, ∀ v : Sphere d,
        _root_.JointGeometry.Nash.coordinates _ (e.toEquiv (projectiveProjection v)).val =
          coordinatesOf (lineProjector v.val)) ∧
  (∀ (a b : ℕ) (_ : 2 ≤ a) (h : a ≤ b),
    ∃ (P : Manifold a .euclidean (RealProjectiveSpace a))
      (Q : Manifold b .euclidean (RealProjectiveSpace b))
      (C : ProductCoordinates a .euclidean b .euclidean .euclidean)
      (T : Manifold (a + b) .euclidean (RealProjectiveSpace a × RealProjectiveSpace b))
      (H : Manifold (a + b - 1) .euclidean (orthogonalLines h))
      (S : Manifold (a + b - 1) .euclidean (LabeledUnion.euclidean (incidenceSet h))),
      P.smoothStructure.val = maximalExtension ⊤ (projectiveAtlas a) ∧
      Q.smoothStructure.val = maximalExtension ⊤ (projectiveAtlas b) ∧
      T.smoothStructure.val = maximalExtension ⊤
        (productAtlas C P.smoothStructure.val Q.smoothStructure.val) ∧
      IsSmoothEmbedding H T Subtype.val ∧ ChartSmooth.IsGraphSmooth S ∧
      ∃ e : Diffeomorph H S, ∀ p : orthogonalLines h, ∀ (v : Sphere a) (w : Sphere b),
        projectiveProjection v = p.val.1 → projectiveProjection w = p.val.2 →
        _root_.JointGeometry.Nash.coordinates _ (e.toEquiv p).val =
          Fin.append (coordinatesOf (lineProjector v.val)) (coordinatesOf (lineProjector w.val)))

end

end Specs.JointGeometry.ProjectorModels
