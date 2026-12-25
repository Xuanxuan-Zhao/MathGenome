import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_AffineCharts

namespace Specs.JointGeometry.LabeledUnion

open RealAffine JointGeometry.Nash Set MvPolynomial

noncomputable section

abbrev left {n m : ℕ} (z : Point (n + m)) : Point n := z ∘ Fin.castAdd m
abbrev right {n m : ℕ} (z : Point (n + m)) : Point m := z ∘ Fin.natAdd n

def euclidean {n : ℕ} (X : Set (Point n)) : Set (Euclidean n) :=
  coordinates n ⁻¹' X

def product {n m : ℕ} (X : Set (Point n)) (Y : Set (Point m)) : Set (Point (n + m)) :=
  {z | left (m := m) z ∈ X ∧ right (n := n) z ∈ Y}

def graph {n m : ℕ} (X : Set (Point n)) (p q : Fin m → Poly n) : Set (Point (n + m)) :=
  {z | left (m := m) z ∈ X ∧
    ∀ i, right (n := n) z i = eval (left (m := m) z) (p i) / eval (left (m := m) z) (q i)}

def graphEquiv {n m : ℕ} (X : Set (Point n)) (p q : Fin m → Poly n) :
    euclidean X ≃ euclidean (graph X p q) where
  toFun x := ⟨(coordinates (n + m)).symm (Fin.append (coordinates n x.val)
    (fun i => eval (coordinates n x.val) (p i) / eval (coordinates n x.val) (q i))), by
      simpa [euclidean, graph, left, right, Function.comp_def] using x.property⟩
  invFun z := ⟨(coordinates n).symm (left (m := m) (coordinates (n + m) z.val)), by
    rw [euclidean, mem_preimage, ContinuousLinearEquiv.apply_symm_apply]
    exact z.property.1⟩
  left_inv x := by
    apply Subtype.ext
    apply (coordinates n).injective
    simp [left, Function.comp_def]
  right_inv z := by
    have hz := z.property.2
    apply Subtype.ext
    apply (coordinates (n + m)).injective
    simp only [ContinuousLinearEquiv.apply_symm_apply]
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp [left, Function.comp_def]
    · rw [Fin.append_right]
      exact (hz i).symm

def padding {n : ℕ} (X : Set (Point n)) (k : ℕ) : Set (Point (n + k)) :=
  graph X (fun _ => 0) (fun _ => 1)

def slice {n : ℕ} (X : Set (Point n)) (a : ℝ) : Set (Point (n + 1)) :=
  graph X (fun _ => C a) (fun _ => 1)

def labeledUnion {n : ℕ} {ι : Type} (X : ι → Set (Point n)) (a : ι → ℝ) :
    Set (Point (n + 1)) := ⋃ i, slice (X i) (a i)

def QuotientGraph : Prop :=
  ∀ {n m : ℕ} (X : Set (Point n)) (p q : Fin m → Poly n),
    isAlgebraic X → isNonsingular X → (∀ x ∈ X, ∀ i, eval x (q i) ≠ 0) →
      isAlgebraic (graph X p q) ∧ isNonsingular (graph X p q) ∧
        IsNashDiffeomorphism (graphEquiv X p q)

def ZeroPadding : Prop :=
  ∀ {n : ℕ} (X : Set (Point n)) (k : ℕ), isAlgebraic X → isNonsingular X →
    isAlgebraic (padding X k) ∧ isNonsingular (padding X k) ∧
      IsNashDiffeomorphism (graphEquiv X (fun _ : Fin k => 0) (fun _ => 1))

def CartesianProduct : Prop :=
  ∀ {n m : ℕ} (X : Set (Point n)) (Y : Set (Point m)),
    isAlgebraic X → isAlgebraic Y → isNonsingular X → isNonsingular Y →
      isAlgebraic (product X Y) ∧ isNonsingular (product X Y) ∧
        euclidean (product X Y) = cartesian (euclidean X) (euclidean Y) ∧
        IsAffineNashManifold (euclidean (product X Y))

def LabeledSlices : Prop :=
  ∀ {n : ℕ} {ι : Type} [Fintype ι] (X : ι → Set (Point n)) (a : ι → ℝ),
    Function.Injective a → (∀ i, isAlgebraic (X i)) → (∀ i, isNonsingular (X i)) →
    isAlgebraic (labeledUnion X a) ∧ isNonsingular (labeledUnion X a) ∧
    ∀ i, IsNashDiffeomorphism (graphEquiv (X i) (fun _ : Fin 1 => C (a i)) (fun _ => 1)) ∧
      IsClopen (Subtype.val ⁻¹' euclidean (slice (X i) (a i)) :
        Set (euclidean (labeledUnion X a)))

/-- The empty product is a point. Further factors occupy successive blocks. -/
def productDimension : List (Σ n : ℕ, Set (Point n)) → ℕ
  | [] => 0
  | X :: xs => X.1 + productDimension xs

def finiteProduct (xs : List (Σ n : ℕ, Set (Point n))) : Set (Point (productDimension xs)) :=
  match xs with
  | [] => univ
  | X :: ys => product X.2 (finiteProduct ys)

def FiniteProduct : Prop :=
  ∀ xs : List (Σ n : ℕ, Set (Point n)),
    (∀ X ∈ xs, isAlgebraic X.2 ∧ isNonsingular X.2) →
    isAlgebraic (finiteProduct xs) ∧ isNonsingular (finiteProduct xs) ∧
      IsAffineNashManifold (euclidean (finiteProduct xs))

/-- Regard a zero-padded piece as living in the chosen common ambient dimension. -/
def paddedPiece {n N k : ℕ} (X : Set (Point n)) (h : n + k = N) : Set (Point N) :=
  h ▸ padding X k

def PaddedLabeledSlices : Prop :=
  ∀ {N : ℕ} {ι : Type} [Fintype ι] (n k : ι → ℕ)
    (h : ∀ i, n i + k i = N) (X : ∀ i, Set (Point (n i))) (a : ι → ℝ),
    Function.Injective a → (∀ i, isAlgebraic (X i)) → (∀ i, isNonsingular (X i)) →
    let P := fun i => paddedPiece (X i) (h i)
    let Y := labeledUnion P a
    isAlgebraic Y ∧ isNonsingular Y ∧ IsAffineNashManifold (euclidean Y) ∧
      ∀ i, (∃ e : euclidean (X i) ≃ euclidean (slice (P i) (a i)), IsNashDiffeomorphism e) ∧
        IsClopen (Subtype.val ⁻¹' euclidean (slice (P i) (a i)) : Set (euclidean Y))

end

end Specs.JointGeometry.LabeledUnion
