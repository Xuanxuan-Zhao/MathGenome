import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_Homogenize

namespace JointGeometry.Specs.HomogeneousIdentities

open MvPolynomial
open Homogenize (homogenizeToValue dehomogenizeValue)
open VariableBlocks (appendExponentValue)

noncomputable section

variable {k : Type*} [CommSemiring k] {n : ℕ}

def homogenizeLinearEquivType :=
  ∀ {k : Type*} [CommSemiring k] {n : ℕ} (D : ℕ),
    ∃ e : restrictTotalDegree (Fin n) k D ≃ₗ[k] homogeneousSubmodule (Fin (n + 1)) k D,
      (∀ f, (e f).val = homogenizeToValue D f.val
        ((mem_restrictTotalDegree _ _ _).mp f.property)) ∧
      (∀ p, (e.symm p).val = dehomogenizeValue p.val)

def homogenizeToMulType :=
  ∀ {k : Type*} [CommSemiring k] {n : ℕ} {D E : ℕ}
    (f g : MvPolynomial (Fin n) k) (hf : f.totalDegree ≤ D) (hg : g.totalDegree ≤ E),
    homogenizeToValue (D + E) (f * g) ((totalDegree_mul f g).trans (Nat.add_le_add hf hg)) =
      homogenizeToValue D f hf * homogenizeToValue E g hg

def homogenizeToPadType :=
  ∀ {k : Type*} [CommSemiring k] {n : ℕ} {D E : ℕ}
    (f : MvPolynomial (Fin n) k) (hf : f.totalDegree ≤ D) (hDE : D ≤ E),
    homogenizeToValue E f (hf.trans hDE) =
      X (Fin.last n) ^ (E - D) * homogenizeToValue D f hf

def coeffDehomogenizeType :=
  ∀ {k : Type*} [CommSemiring k] {n D : ℕ}
    {p : MvPolynomial (Fin (n + 1)) k} (_ : p.IsHomogeneous D) (a : Fin n →₀ ℕ),
    (dehomogenizeValue p).coeff a = p.coeff (appendExponentValue a (D - a.degree))

def supportDehomogenizeType :=
  ∀ {k : Type*} [CommSemiring k] {n D : ℕ}
    {p : MvPolynomial (Fin (n + 1)) k} (_ : p.IsHomogeneous D),
    let project : (Fin (n + 1) →₀ ℕ) → (Fin n →₀ ℕ) :=
      fun b => Finsupp.comapDomain Fin.castSucc b (Fin.castSucc_injective _).injOn
    Set.InjOn project (↑p.support : Set _) ∧
      (dehomogenizeValue p).support = p.support.image project

def totalDegreeDehomogenizeType :=
  ∀ {k : Type*} [CommSemiring k] {n : ℕ} (p : MvPolynomial (Fin (n + 1)) k),
    (dehomogenizeValue p).totalDegree ≤ p.totalDegree

def existsHomogeneousMultipliersType :=
  ∀ {k : Type*} [CommSemiring k] {σ ι : Type*} [Fintype ι]
    (F : ι → MvPolynomial σ k) (d : ι → ℕ) (D : ℕ) (p : MvPolynomial σ k),
    (∀ i, (F i).IsHomogeneous (d i)) → p.IsHomogeneous D →
    p ∈ Ideal.span (Set.range F) →
    ∃ W : ι → MvPolynomial σ k, (∑ i, W i * F i) = p ∧
      (∀ i, (W i).IsHomogeneous (D - d i)) ∧ (∀ i, D < d i → W i = 0)

end

end JointGeometry.Specs.HomogeneousIdentities
