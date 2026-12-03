import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Milnor.DiagonalExtension
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Milnor.CliffordPermutationCover
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.StableGeneralLinear
import Mathlib.GroupTheory.GroupExtension.Defs
import Mathlib.LinearAlgebra.Matrix.Permutation

/-! The monomial extension and its maps over finite matrix groups. -/

namespace Specs.KTheoryFoundations.Milnor.Monomial

open scoped Matrix
open _root_.KTheoryFoundations.Milnor
open KTheoryFoundations.Specs.StableLinear (FiniteGL blockGL)

noncomputable section

universe u

variable {F : Type u} [Field F] {n m : ℕ}

abbrev Coeff (F : Type u) [Field F] := Multiplicative (Diagonal.Center F)
abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)

/-- Row weights are indexed by the output coordinate. -/
def matrix (d : Diagonal.Tuple F n) (π : Perm n) : Matrix (Fin n) (Fin n) F :=
  Matrix.diagonal (fun i => (d i : F)) * Matrix.permMatrixHom π

theorem matrix_apply (d : Diagonal.Tuple F n) (π : Perm n) (i j : Fin n) :
    matrix d π i j = if i = π j then (d i : F) else 0 := by
  rw [matrix, Matrix.diagonal_mul]
  change (d i : F) * ((π⁻¹).toPEquiv.toMatrix i j) = _
  rw [PEquiv.toMatrix_apply]
  by_cases h : i = π j
  · have hs : π.symm i = j := (π.symm_apply_eq).2 h
    simp [h]
  · have hs : π.symm i ≠ j := fun he => h ((π.symm_apply_eq).1 he)
    simp [hs, h]

theorem matrix_mul (d e : Diagonal.Tuple F n) (π ρ : Perm n) :
    matrix d π * matrix e ρ = matrix (d * (e ∘ π.symm)) (π * ρ) := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (ρ j)]
  · simp only [matrix_apply, Equiv.Perm.mul_apply, Pi.mul_apply, Function.comp_apply,
      Units.val_mul]
    by_cases h : i = π (ρ j)
    · simp [h]
    · simp [h]
  · intro b _ hb
    rw [matrix_apply e, ite_eq_right hb, mul_zero]
  · simp

theorem matrix_one : matrix (1 : Diagonal.Tuple F n) 1 = 1 := by
  ext i j
  rw [matrix_apply, Matrix.one_apply]
  by_cases h : i = j <;> simp [h]

theorem matrix_injective {d e : Diagonal.Tuple F n} {π ρ : Perm n}
    (h : matrix d π = matrix e ρ) : d = e ∧ π = ρ := by
  have hp (j : Fin n) : π j = ρ j := by
    have hh := congrArg (fun M : Matrix (Fin n) (Fin n) F => M (π j) j) h
    rw [matrix_apply, ite_eq_left rfl, matrix_apply] at hh
    split_ifs at hh with hj
    · exact hj
    · exact False.elim (Units.ne_zero _ hh)
  have he : π = ρ := Equiv.ext hp
  subst ρ
  refine ⟨funext fun i => Units.ext ?_, rfl⟩
  have hh := congrArg (fun M : Matrix (Fin n) (Fin n) F => M i (π.symm i)) h
  simpa [matrix_apply] using hh

/-- The actual monomial subgroup inside the finite general linear group. -/
def monomialGroup (F : Type u) [Field F] (n : ℕ) : Subgroup (FiniteGL F n) where
  carrier := {g | ∃ d π, g.val = matrix d π}
  one_mem' := ⟨1, 1, matrix_one.symm⟩
  mul_mem' := by
    rintro x y ⟨d, π, hx⟩ ⟨e, ρ, hy⟩
    exact ⟨_, _, by change x.val * y.val = _; rw [hx, hy, matrix_mul]⟩
  inv_mem' := by
    rintro x ⟨d, π, hx⟩
    refine ⟨d⁻¹ ∘ π, π⁻¹, ?_⟩
    have h : matrix (d⁻¹ ∘ π) π⁻¹ * x.val = 1 := by
      rw [hx, matrix_mul, inv_mul_cancel, ← matrix_one (F := F) (n := n)]
      congr 1
      funext i
      change (d (π i))⁻¹ * d (π i) = 1
      exact inv_mul_cancel _
    calc
      (x⁻¹).val = (matrix (d⁻¹ ∘ π) π⁻¹ * x.val) * (x⁻¹).val := by rw [h, one_mul]
      _ = matrix (d⁻¹ ∘ π) π⁻¹ := by
        rw [mul_assoc, ← Units.val_mul, mul_inv_cancel]
        exact mul_one _

abbrev Base (F : Type u) [Field F] (n : ℕ) := monomialGroup F n

def determinant : Base F n →* Fˣ :=
  (Units.map Matrix.detMonoidHom).comp (monomialGroup F n).subtype

abbrev Special (F : Type u) [Field F] (n : ℕ) := (determinant (F := F) (n := n)).ker

def rootWeights (i j : Fin n) (a : Fˣ) : Diagonal.Tuple F n :=
  Diagonal.coordinateTuple i a * Diagonal.coordinateTuple j (-a⁻¹)

def diagonalWeights (i j : Fin n) (a : Fˣ) : Diagonal.Tuple F n :=
  Diagonal.coordinateTuple i a * Diagonal.coordinateTuple j a⁻¹

def rootMatrix (i j : Fin n) (a : Fˣ) : Matrix (Fin n) (Fin n) F :=
  matrix (rootWeights i j a) (Equiv.swap i j)

def diagonalMatrix (i j : Fin n) (a : Fˣ) : Matrix (Fin n) (Fin n) F :=
  matrix (diagonalWeights i j a) 1

/-- The projection and quotient map of the all-monomial group, along with its chosen lifts. -/
structure Model (F : Type u) [Field F] (n : ℕ) where
  ambient : Type u
  group : Group ambient
  extension : @GroupExtension (Coeff F) ambient (Base F n) _ group _
  quotientMap : Diagonal.Extension F n → CliffordPermutationCover.cover n → ambient
  W : ∀ (i j : Fin n), i ≠ j → Fˣ → ambient

attribute [instance] Model.group

namespace Model

variable (M : Model F n)

abbrev E := M.ambient
abbrev Z (z : Diagonal.Center F) : M.E := M.extension.inl (Multiplicative.ofAdd z)
abbrev D (i : Fin n) (a : Fˣ) : M.E := M.quotientMap (Diagonal.coordinate i a) 1
abbrev p := M.extension.rightHom
abbrev H (i j : Fin n) (h : i ≠ j) (a : Fˣ) : M.E := M.W i j h a * M.W i j h (-1)
abbrev specialSubgroup : Subgroup M.E := (determinant.comp M.p).ker

def matrixOf (x : M.E) : Matrix (Fin n) (Fin n) F := (M.p x).1.val

/-- The kernel of the indicated semidirect product quotient has exactly the prescribed two
elements. The quotient lies over the projection of the diagonal and Clifford factors. -/
def QuotientLaws (p : CliffordPermutationCover.cover n →* Perm n)
    (ε : CliffordPermutationCover.cover n) : Prop :=
  ((ε.1 : CliffordPermutationCover.Algebra n) = -1) ∧
  ε ≠ 1 ∧
  Function.Surjective (fun dq : Diagonal.Extension F n × CliffordPermutationCover.cover n =>
    M.quotientMap dq.1 dq.2) ∧
  M.quotientMap 1 1 = 1 ∧
  (∀ x y s t, M.quotientMap (x * Diagonal.act (p s) y) (s * t) =
    M.quotientMap x s * M.quotientMap y t) ∧
  (∀ x s, M.quotientMap x s = 1 ↔
    (x = 1 ∧ s = 1) ∨ (x = Diagonal.center (Diagonal.pair F (-1) (-1)) ∧ s = ε)) ∧
  (∀ z, M.quotientMap (Diagonal.center z) 1 = M.Z z) ∧
  ∀ x s, M.matrixOf (M.quotientMap x s) = matrix x.diagonal (p s)

def RootLaws : Prop :=
  (∀ i j h a, M.matrixOf (M.W i j h a) = rootMatrix i j a) ∧
  (∀ i j h a, M.matrixOf (M.H i j h a) = diagonalMatrix i j a) ∧
  (∀ i j h a, M.W i j h a ∈ M.specialSubgroup) ∧
  (∀ i j h a, M.H i j h a ∈ M.specialSubgroup) ∧
  (∀ i j h a, M.W j i h.symm a = M.W i j h (-a⁻¹)) ∧
  (∀ i j h a, M.W i j h (-a) = (M.W i j h a)⁻¹) ∧
  (∀ i j h a, M.H i j h a = M.Z (Diagonal.pair F a (-1)) * M.D i a * M.D j a⁻¹) ∧
  (∀ i j h a b, M.H i j h a * M.H i j h b =
    M.Z (Diagonal.pair F a b) * M.H i j h (a * b)) ∧
  (∀ i j k (hij : i ≠ j) (hik : i ≠ k), j ≠ k → ∀ a b,
    M.H i j hij a * M.H i k hik b * (M.H i j hij a)⁻¹ * (M.H i k hik b)⁻¹ =
      M.Z (Diagonal.pair F a b)) ∧
  (∀ i j h t, M.W i j h 1 * M.W i j h t = (M.H i j h (-t))⁻¹) ∧
  (∀ i j h a, M.H i j h (-a⁻¹) * (M.H i j h (-1))⁻¹ = (M.H i j h a)⁻¹) ∧
  ∀ x d π, M.matrixOf x = matrix d π → ∀ i j (h : i ≠ j) a,
    x * M.W i j h a * x⁻¹ =
      M.W (π i) (π j) (π.injective.ne h) ((d (π i) / d (π j)) * a)

def RootFormula : Prop :=
  ∀ i j h a, ∃ s : CliffordPermutationCover.cover n,
    (s.1 : CliffordPermutationCover.Algebra n) = CliffordPermutationCover.root n i j ∧
    M.W i j h a = M.Z (Diagonal.pair F a (-1)) * M.D i a * M.D j (-a⁻¹) *
      M.quotientMap 1 s

def Restriction (S : GroupExtension (Coeff F) M.specialSubgroup (Special F n)) : Prop :=
  (∀ z, (S.inl z).1 = M.extension.inl z) ∧
  (∀ x, (S.rightHom x).1 = M.p x.1) ∧
  S.inl.range ≤ Subgroup.center M.specialSubgroup

end Model

abbrev Stage := {n : ℕ // 3 ≤ n}

def Compatible (M : ∀ n : Stage, Model F n)
    (b : ∀ (n m : Stage), n.val ≤ m.val → (M n).E →* (M m).E) : Prop :=
  (∀ n x, b n n le_rfl x = x) ∧
  (∀ n m k (hnm : n.val ≤ m.val) (hmk : m.val ≤ k.val) x,
    b m k hmk (b n m hnm x) = b n k (hnm.trans hmk) x) ∧
  (∀ n m h, Function.Injective (b n m h)) ∧
  (∀ n m h z, b n m h ((M n).Z z) = (M m).Z z) ∧
  (∀ n m h i j hij a, b n m h ((M n).W i j hij a) =
    (M m).W (i.castLE h) (j.castLE h) ((Fin.castLEEmb h).injective.ne hij) a) ∧
  (∀ n m h x, x ∈ (M n).specialSubgroup → b n m h x ∈ (M m).specialSubgroup) ∧
  ∀ n m h x, ((M m).p (b n m h x)).1 = blockGL h ((M n).p x).1

def Construction : Prop :=
  ∀ (F : Type u) [Field F],
    ∃ (M : ∀ n : Stage, Model F n)
      (p : ∀ n : Stage, CliffordPermutationCover.cover n →* Perm n)
      (b : ∀ (n m : Stage), n.val ≤ m.val → (M n).E →* (M m).E),
      Compatible M b ∧
      ∀ n : Stage, CliffordPermutationCover.ActsOnCoordinates n (p n) ∧
        (∃ ε, (M n).QuotientLaws (p n) ε) ∧
        (M n).extension.inl.range ≤ Subgroup.center (M n).E ∧
        (M n).RootFormula ∧ (M n).RootLaws ∧
        ∃ S : GroupExtension (Coeff F) (M n).specialSubgroup (Special F n), (M n).Restriction S

end
end Specs.KTheoryFoundations.Milnor.Monomial
