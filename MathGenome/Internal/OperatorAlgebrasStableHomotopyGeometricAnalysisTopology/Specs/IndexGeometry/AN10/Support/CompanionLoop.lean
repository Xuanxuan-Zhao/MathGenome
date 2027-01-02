import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.BasedLoop
import Mathlib.Data.Matrix.Composition
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Analysis.Normed.Ring.Units

noncomputable section
namespace Specs.IndexGeometry.AN10.CompanionLoop
open BasedLoop Matrix
universe u

def splitIndex (d n : ℕ) : Fin (d+1) × Fin n ≃ Fin n ⊕ Fin (d*n) where
  toFun p := Fin.cases (Sum.inl p.2) (fun i => Sum.inr (finProdFinEquiv (i,p.2))) p.1
  invFun := Sum.elim (fun j => (0,j)) (fun j =>
    ((finProdFinEquiv.symm j).1.succ, (finProdFinEquiv.symm j).2))
  left_inv := by
    rintro ⟨i,j⟩
    cases i using Fin.cases <;> simp only [Fin.cases_zero, Fin.cases_succ, Sum.elim_inl, Sum.elim_inr, Equiv.symm_apply_apply, Prod.mk.eta, Equiv.apply_symm_apply]
  right_inv := by
    rintro (j|j) <;> simp only [Fin.cases_zero, Fin.cases_succ, Sum.elim_inl, Sum.elim_inr, Equiv.symm_apply_apply, Prod.mk.eta, Equiv.apply_symm_apply]

variable {A : Type u} [NormedRing A] [NormedAlgebra ℂ A] {n d : ℕ}
abbrev Blocks (A : Type u) (n d : ℕ) := Mat (Mat A n) (d+1)

def flatten (A : Type u) [NormedRing A] [NormedAlgebra ℂ A] (n d : ℕ) :
    Blocks A n d ≃ₐ[ℂ] Mat A (n+d*n) :=
  (compAlgEquiv _ _ _ _).trans
    (reindexAlgEquiv _ _ ((splitIndex d n).trans finSumFinEquiv))

def blocks (d : ℕ) (a : ℕ → Mat A n) (z : ℂ) : Blocks A n d :=
  Matrix.of fun i j => Fin.cases (a j.val)
    (fun k => (1 : Blocks A n d) k.succ j - z • (1 : Blocks A n d) k.castSucc j) i

def companion (d : ℕ) (a : ℕ → Mat A n) (z : ℂ) :=
  flatten A n d (blocks d a z)

def linearLoop (d : ℕ) (a : ℕ → Mat A n) (z : Circle) :=
  companion d a z * Ring.inverse (companion d a 1)

abbrev Good (A : Type u) [NormedRing A] [NormedAlgebra ℂ A] (n d : ℕ) :=
  {a : ℕ → Mat A n // IsLoop A n (polynomialValue A n d a)}

def linearization : Prop :=
  ∀ (A : Type u) [NormedRing A] [NormedAlgebra ℂ A], Banach.IsUnitalBanach A →
  ∀ n d : ℕ, ∃ (b : Good A n d → Mat A (n+d*n))
    (H : Good A n d → unitInterval → Circle → Mat A (n+d*n)),
    Continuous b ∧ Continuous (fun p : Good A n d × unitInterval × Circle =>
      H p.1 p.2.1 p.2.2) ∧
    ∀ a : Good A n d,
      (∀ z : Circle, IsUnit (companion d a.val z) ∧
        linearLoop d a.val z = 1 + ((z : ℂ) - 1) • b a) ∧
      IsHomotopy A (n+d*n) (stabilize A n (d*n) (polynomialValue A n d a.val))
        (linearLoop d a.val) (H a) ∧
      StablyHomotopic A n (n+d*n) (polynomialValue A n d a.val) (linearLoop d a.val)
end Specs.IndexGeometry.AN10.CompanionLoop
