import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.ProductMetric

namespace Geo05.ProductMetric

universe u v w

variable {ι : Type u} {X : ι → Type v} {A : Type v} {B : Type w}

/-- The dependent square-sum product. With a finite index type it has the `ℓ²` metric. -/
abbrev FiniteProduct (X : ι → Type v) := PiLp 2 X

/-- The square-sum product of two spaces. -/
abbrev BinaryProduct (A : Type v) (B : Type w) := WithLp 2 (A × B)

/-- Assemble the factor points, in particular the chosen basepoints. -/
def finitePoint (x : (i : ι) → X i) : FiniteProduct X :=
  WithLp.toLp 2 x

/-- Read a factor of a point of the dependent product. -/
def coordinate (p : FiniteProduct X) (i : ι) : X i :=
  p i

/-- Assemble a point, in particular a basepoint, of the binary product. -/
def binaryPoint (a : A) (b : B) : BinaryProduct A B :=
  WithLp.toLp 2 (a, b)

/-- The first coordinate of a binary product point. -/
def first (p : BinaryProduct A B) : A :=
  (WithLp.ofLp p).1

/-- The second coordinate of a binary product point. -/
def second (p : BinaryProduct A B) : B :=
  (WithLp.ofLp p).2

@[simp] theorem coordinate_finitePoint (x : (i : ι) → X i) (i : ι) :
    coordinate (finitePoint x) i = x i := rfl

@[simp] theorem first_binaryPoint (a : A) (b : B) :
    first (binaryPoint a b) = a := rfl

@[simp] theorem second_binaryPoint (a : A) (b : B) :
    second (binaryPoint a b) = b := rfl

theorem finiteDist [Fintype ι] [∀ i, MetricSpace (X i)] (p q : FiniteProduct X) :
    dist p q = Real.sqrt (∑ i, dist (p i) (q i) ^ (2 : ℕ)) := by
  rw [PiLp.dist_eq_sum (by simp : 0 < (2 : ENNReal).toReal), Real.sqrt_eq_rpow]
  simp only [ENNReal.toReal_ofNat, ← Real.rpow_natCast, Nat.cast_ofNat]

theorem binaryDist [MetricSpace A] [MetricSpace B] (p q : BinaryProduct A B) :
    dist p q = Real.sqrt (dist (first p) (first q) ^ (2 : ℕ) +
      dist (second p) (second q) ^ (2 : ℕ)) := by
  rw [WithLp.prod_dist_eq_add (by simp : 0 < (2 : ENNReal).toReal), Real.sqrt_eq_rpow]
  simp only [ENNReal.toReal_ofNat, ← Real.rpow_natCast, Nat.cast_ofNat, first, second]
  rfl

theorem emptyProduct [IsEmpty ι] :
    ∃ o : FiniteProduct X, ∀ p : FiniteProduct X, p = o :=
  ⟨finitePoint (fun i => isEmptyElim i), fun _ => PiLp.ext fun i => isEmptyElim i⟩

variable {Y : Fin 2 → Type v}

/-- The equivalence given by taking the two coordinates in order. -/
def twoFactorsEquiv : FiniteProduct Y ≃ BinaryProduct (Y 0) (Y 1) :=
  ((WithLp.equiv 2 ((i : Fin 2) → Y i)).trans (piFinTwoEquiv Y)).trans
    (WithLp.equiv 2 (Y 0 × Y 1)).symm

@[simp] theorem twoFactorsEquiv_apply (p : FiniteProduct Y) :
    twoFactorsEquiv p = binaryPoint (p 0) (p 1) := rfl

theorem twoFactorsIsometry [∀ i, MetricSpace (Y i)] :
    Isometry (twoFactorsEquiv (Y := Y)) := by
  refine Isometry.of_dist_eq fun p q => ?_
  rw [binaryDist, finiteDist, Fin.sum_univ_two]
  rfl

/-- The coordinate equivalence as an isometric equivalence. -/
def twoFactorsIsometryEquiv [∀ i, MetricSpace (Y i)] :
    FiniteProduct Y ≃ᵢ BinaryProduct (Y 0) (Y 1) where
  toEquiv := twoFactorsEquiv
  isometry_toFun := twoFactorsIsometry

/-- Lift each factor into a common universe so that the family can be indexed by `Fin 2`. -/
abbrev LiftedFactors (A : Type v) (B : Type w) : Fin 2 → Type (max v w) :=
  Specs.Geo05.ProductMetric.liftedFactorsValue A B

/-- Read the two coordinates and drop their universe lifts. -/
def liftedFactorsEquiv : FiniteProduct (LiftedFactors A B) ≃ BinaryProduct A B :=
  Specs.Geo05.ProductMetric.liftedFactorsEquivValue

@[simp] theorem liftedFactorsEquiv_apply (p : FiniteProduct (LiftedFactors A B)) :
    liftedFactorsEquiv p = binaryPoint (p 0).down (p 1).down := rfl

theorem liftedFactorsIsometry [MetricSpace A] [MetricSpace B] :
    Isometry (liftedFactorsEquiv (A := A) (B := B)) := by
  refine Isometry.of_dist_eq fun p q => ?_
  rw [binaryDist, finiteDist, Fin.sum_univ_two]
  rfl

/-- The binary product is isometric to the finite product of its lifted factors. -/
def liftedFactorsIsometryEquiv [MetricSpace A] [MetricSpace B] :
    FiniteProduct (LiftedFactors A B) ≃ᵢ BinaryProduct A B where
  toEquiv := liftedFactorsEquiv
  isometry_toFun := liftedFactorsIsometry

end Geo05.ProductMetric
