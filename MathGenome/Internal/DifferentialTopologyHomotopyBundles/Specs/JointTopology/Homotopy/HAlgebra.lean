import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.LinearAlgebra.TensorAlgebra.Basic
import Mathlib.Algebra.RingQuot
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Algebra.Algebra.Rat

noncomputable section
open scoped TensorProduct DirectSum
namespace JointTopology.Homotopy

universe u v

/-- The parity operator on the internal direct sum. -/
def parity {R : Type u} [Ring R] [Algebra ℚ R]
    (G : ℕ → Submodule ℚ R) [GradedAlgebra G] : R →ₗ[ℚ] R :=
  (DirectSum.toModule ℚ ℕ R (fun i => ((-1 : ℚ)^i) • (G i).subtype)).comp
    (DirectSum.decomposeAlgEquiv G).toLinearMap

/-- An internal grading on the total unital rational algebra. -/
structure CDGA where
  Carrier : Type u
  [ring : Ring Carrier]
  [alg : Algebra ℚ Carrier]
  grade : ℕ → Submodule ℚ Carrier
  [grading : GradedAlgebra grade]
  comm : ∀ {i j : ℕ} {a b : Carrier}, a ∈ grade i → b ∈ grade j →
    a * b = ((-1 : ℚ)^(i*j)) • (b * a)
  d : Carrier →ₗ[ℚ] Carrier
  degree : ∀ {i : ℕ} {a : Carrier}, a ∈ grade i → d a ∈ grade (i+1)
  square : ∀ a, d (d a) = 0
  leibniz : ∀ a b, d (a*b) = d a * b + parity grade a * d b

attribute [instance] CDGA.ring CDGA.alg CDGA.grading
instance : CoeSort CDGA.{u} (Type u) := ⟨CDGA.Carrier⟩

namespace CDGA
variable (A : CDGA.{u}) (B : CDGA.{v})

structure Hom extends A →ₐ[ℚ] B where
  graded : ∀ {i : ℕ} {a : A}, a ∈ A.grade i → toAlgHom a ∈ B.grade i
  chain : ∀ a, toAlgHom (A.d a) = B.d (toAlgHom a)

theorem parity_mem {i : ℕ} {x : A} (hx : x ∈ A.grade i) :
    parity A.grade x = ((-1 : ℚ)^i) • x := by
  simp [parity, DirectSum.decompose_of_mem _ hx]
  exact DirectSum.toModule_lof ℚ (φ := fun j => ((-1 : ℚ)^j) • (A.grade j).subtype)
    i ⟨x,hx⟩

theorem d_one : A.d 1 = 0 := by
  have h := A.leibniz 1 1
  rw [A.parity_mem (SetLike.one_mem_graded A.grade), pow_zero, one_smul,
    one_mul, mul_one, one_mul] at h
  exact (add_left_cancel (show A.d 1 + A.d 1 = A.d 1 + 0 by rw [add_zero]; exact h.symm))

theorem d_parity (a : A) : A.d (parity A.grade a) = -parity A.grade (A.d a) := by
  induction a using DirectSum.Decomposition.inductionOn A.grade with
  | zero => simp
  | add x y hx hy => simp [hx, hy, add_comm]
  | @homogeneous i x =>
    rw [A.parity_mem x.property, map_smul, A.parity_mem (A.degree x.property), pow_succ]
    simp

def cycles : Subalgebra ℚ A where
  carrier := {a | A.d a = 0}
  zero_mem' := map_zero _
  one_mem' := A.d_one
  add_mem' := by
    intro x y hx hy
    change A.d (x+y) = 0
    rw [map_add, show A.d x = 0 from hx, show A.d y = 0 from hy, zero_add]
  mul_mem' := by
    intro x y hx hy
    change A.d (x*y) = 0
    rw [A.leibniz, show A.d x = 0 from hx, show A.d y = 0 from hy, zero_mul, mul_zero, zero_add]
  algebraMap_mem' := by
    intro r
    change A.d (algebraMap ℚ A r) = 0
    rw [Algebra.algebraMap_eq_smul_one, map_smul, A.d_one, smul_zero]

theorem parity_sq (a : A) : parity A.grade (parity A.grade a) = a := by
  induction a using DirectSum.Decomposition.inductionOn A.grade with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | @homogeneous i x =>
    have h := A.parity_mem x.property
    rw [h, map_smul, h, smul_smul, ← mul_pow]
    simp

def boundaries : Ideal A.cycles where
  carrier := {a | ∃ x : A, A.d x = a.val}
  zero_mem' := ⟨0, map_zero _⟩
  add_mem' := by
    rintro a b ⟨x,hx⟩ ⟨y,hy⟩
    exact ⟨x+y, by rw [map_add,hx,hy]; rfl⟩
  smul_mem' := by
    rintro a b ⟨x,hx⟩
    refine ⟨parity A.grade a.val * x, ?_⟩
    rw [A.leibniz, A.d_parity, show A.d a.val = 0 from a.property,
      map_zero, neg_zero, zero_mul, zero_add, A.parity_sq, hx]
    rfl

instance : A.boundaries.IsTwoSided where
  mul_mem_of_left := by
    rintro a b ⟨x,hx⟩
    refine ⟨x * b.val, ?_⟩
    rw [A.leibniz, hx, show A.d b.val = 0 from b.property, mul_zero, add_zero]
    rfl

abbrev Cohomology := A.cycles ⧸ A.boundaries

def cohomologyGrade (n : ℕ) : Submodule ℚ A.Cohomology :=
  ((A.grade n).comap A.cycles.val.toLinearMap).map
    (Ideal.Quotient.mkₐ ℚ A.boundaries).toLinearMap

variable {A B}

def Hom.onCycles (f : Hom A B) : A.cycles →ₐ[ℚ] B.cycles :=
  (f.toAlgHom.comp A.cycles.val).codRestrict B.cycles (by
    intro a
    change B.d (f.toAlgHom a.val) = 0
    rw [← f.chain, show A.d a.val = 0 from a.property, map_zero])

def Hom.onCohomology (f : Hom A B) : A.Cohomology →ₐ[ℚ] B.Cohomology :=
  Ideal.Quotient.liftₐ A.boundaries ((Ideal.Quotient.mkₐ ℚ B.boundaries).comp f.onCycles)
    (by
      rintro a ⟨x,hx⟩
      apply (Ideal.Quotient.eq_zero_iff_mem).mpr
      exact ⟨f.toAlgHom x, by rw [← f.chain,hx]; rfl⟩)

def Hom.IsQuasiIso (f : Hom A B) : Prop := Function.Bijective f.onCohomology

variable (A B)

abbrev Tensor := A ⊗[ℚ] B

def tensorGrade (n : ℕ) : Submodule ℚ (A.Tensor B) :=
  Submodule.span ℚ {z | ∃ i j : ℕ, i+j = n ∧
    ∃ a ∈ A.grade i, ∃ b ∈ B.grade j, z = a ⊗ₜ[ℚ] b}

def tensorD : A.Tensor B →ₗ[ℚ] A.Tensor B :=
  TensorProduct.map A.d LinearMap.id + TensorProduct.map (parity A.grade) B.d

/-- The ordinary tensor algebra multiplication is used only inside this formula.
The correction switches the sign precisely when the middle factors are odd. -/
def tensorMul (x y : A.Tensor B) : A.Tensor B :=
  x * y - (1/2 : ℚ) • ((x - TensorProduct.map LinearMap.id (parity B.grade) x) *
    (y - TensorProduct.map (parity A.grade) LinearMap.id y))

def tensorOne : A.Tensor B := (1 : A) ⊗ₜ[ℚ] (1 : B)

/-- Identification of a bundled CDGA with the signed tensor product. -/
structure TensorPresentation (T : CDGA) where
  equiv : A.Tensor B ≃ₗ[ℚ] T
  grades : ∀ n, (A.tensorGrade B n).map equiv.toLinearMap = T.grade n
  one : equiv (A.tensorOne B) = 1
  mul : ∀ x y, equiv (A.tensorMul B x y) = equiv x * equiv y
  chain : ∀ x, equiv (A.tensorD B x) = T.d (equiv x)

end CDGA

section Free
variable (V : ℕ → Type u) [∀ i, AddCommGroup (V i)] [∀ i, Module ℚ (V i)]

abbrev Words := TensorAlgebra ℚ (⨁ i, V i)

def letter (i : ℕ) : V i →ₗ[ℚ] Words V :=
  (TensorAlgebra.ι ℚ).comp (DirectSum.lof ℚ ℕ V i)

inductive GradedRelation : Words V → Words V → Prop where
  | swap (i j : ℕ) (a : V i) (b : V j) :
    GradedRelation (letter V i a * letter V j b)
      (((-1 : ℚ)^(i*j)) • (letter V j b * letter V i a))

abbrev Lambda := RingQuot (GradedRelation V)

def generator (i : ℕ) : V i →ₗ[ℚ] Lambda V :=
  (RingQuot.mkAlgHom ℚ (GradedRelation V)).toLinearMap.comp (letter V i)

inductive Monomial : ℕ → Lambda V → Prop where
  | unit : Monomial 0 1
  | cons {n : ℕ} {w : Lambda V} (i : ℕ) (x : V i) :
    Monomial n w → Monomial (i+n) (generator V i x * w)

def lambdaGrade (n : ℕ) : Submodule ℚ (Lambda V) :=
  Submodule.span ℚ {x | Monomial V n x}

end Free

section Augmented
variable {R : Type u} [Ring R] [Algebra ℚ R] (ε : R →ₐ[ℚ] ℚ)

def augmentationIdeal : Submodule ℚ R := LinearMap.ker ε.toLinearMap

def decomposables : Submodule ℚ (augmentationIdeal ε) :=
  Submodule.span ℚ {z | ∃ x y : augmentationIdeal ε, z.val = x.val * y.val}

abbrev Indecomposables := (augmentationIdeal ε) ⧸ (decomposables ε)

def toIndecomposables : augmentationIdeal ε →ₗ[ℚ] Indecomposables ε :=
  (decomposables ε).mkQ

end Augmented

/-- Augmentation to the rational CDGA concentrated in degree zero. -/
structure Augmentation (A : CDGA) extends A →ₐ[ℚ] ℚ where
  positive : ∀ {n : ℕ} {a : A}, a ∈ A.grade (n+1) → toAlgHom a = 0
  chain : ∀ a, toAlgHom (A.d a) = 0

end JointTopology.Homotopy

noncomputable section
namespace JointTopology.Homotopy.Overview
universe u v w

def RationalCDGAType := Type (u+1)
def RationalCDGAValue : RationalCDGAType := CDGA.{u}

def MorphismType := CDGA.{u} → CDGA.{v} → Type (max u v)
def MorphismValue : MorphismType := CDGA.Hom.{u,v}

def CohomologyRingType := CDGA.{u} → Type u
def CohomologyRingValue : CohomologyRingType := CDGA.Cohomology.{u}

def CohomologyPieceType := (A : CDGA.{u}) → ℕ → Submodule ℚ A.Cohomology
def CohomologyPieceValue : CohomologyPieceType := CDGA.cohomologyGrade.{u}

def InducedMapType := {A : CDGA.{u}} → {B : CDGA.{v}} → CDGA.Hom A B → (A.Cohomology →ₐ[ℚ] B.Cohomology)
def InducedMapValue : InducedMapType := @CDGA.Hom.onCohomology.{u,v}

def QuasiIsomorphismType := {A : CDGA.{u}} → {B : CDGA.{v}} → CDGA.Hom A B → Prop
def QuasiIsomorphismValue : QuasiIsomorphismType := @CDGA.Hom.IsQuasiIso.{u,v}

def TensorPieceType := (A : CDGA.{u}) → (B : CDGA.{v}) → ℕ → Submodule ℚ (A.Tensor B)
def TensorPieceValue : TensorPieceType := CDGA.tensorGrade.{u,v}

def TensorDifferentialType := (A : CDGA.{u}) → (B : CDGA.{v}) → A.Tensor B →ₗ[ℚ] A.Tensor B
def TensorDifferentialValue : TensorDifferentialType := CDGA.tensorD.{u,v}

def TensorMultiplicationType := (A : CDGA.{u}) → (B : CDGA.{v}) → A.Tensor B → A.Tensor B → A.Tensor B
def TensorMultiplicationValue : TensorMultiplicationType := CDGA.tensorMul.{u,v}

def TensorUnitType := (A : CDGA.{u}) → (B : CDGA.{v}) → A.Tensor B
def TensorUnitValue : TensorUnitType := CDGA.tensorOne.{u,v}

def SignedTensorType := CDGA.{u} → CDGA.{v} → CDGA.{w} → Type (max u v w)
def SignedTensorValue : SignedTensorType := CDGA.TensorPresentation.{u,v,w}

def FreeAlgebraType := (V : ℕ → Type u) → [∀ i, AddCommGroup (V i)] → [∀ i, Module ℚ (V i)] → Type u
def FreeAlgebraValue : FreeAlgebraType := @Lambda.{u}

def FreeGeneratorType := (V : ℕ → Type u) → [∀ i, AddCommGroup (V i)] → [∀ i, Module ℚ (V i)] → (i : ℕ) → V i →ₗ[ℚ] Lambda V
def FreeGeneratorValue : FreeGeneratorType := @generator.{u}

def FreePieceType := (V : ℕ → Type u) → [∀ i, AddCommGroup (V i)] → [∀ i, Module ℚ (V i)] → ℕ → Submodule ℚ (Lambda V)
def FreePieceValue : FreePieceType := @lambdaGrade.{u}

def AugmentType := CDGA.{u} → Type u
def AugmentValue : AugmentType := Augmentation.{u}

def IndecomposableSpaceType := {R : Type u} → [Ring R] → [Algebra ℚ R] → (ε : R →ₐ[ℚ] ℚ) → Type u
def IndecomposableSpaceValue : IndecomposableSpaceType := @Indecomposables.{u}

def IndecomposableProjectionType := {R : Type u} → [Ring R] → [Algebra ℚ R] → (ε : R →ₐ[ℚ] ℚ) → augmentationIdeal ε →ₗ[ℚ] Indecomposables ε
def IndecomposableProjectionValue : IndecomposableProjectionType := @toIndecomposables.{u}

end JointTopology.Homotopy.Overview
