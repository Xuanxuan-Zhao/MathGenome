import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

noncomputable section
namespace JointAnalysis.AN08.BM
universe u v w

/-- All norms on the standard coordinate module, keeping its linear operations fixed. -/
structure CoordinateNorm (K : Type u) [RCLike K] (n : ℕ) where
  val : Norm (Fin n → K)
  core : letI := val; NormedSpace.Core K (Fin n → K)

variable {K : Type u} [RCLike K] {n : ℕ}

namespace CoordinateNorm
variable (p : CoordinateNorm K n)

/-- A type copy prevents the Pi sup norm from being selected. -/
def Space (_p : CoordinateNorm K n) := Fin n → K

instance : NormedAddCommGroup p.Space :=
  letI := p.val
  NormedAddCommGroup.ofCore (E := Fin n → K) p.core

instance : NormedSpace K p.Space := by
  letI := p.val
  exact @NormedSpace.ofCore K (Fin n → K) _ (NormedAddCommGroup.ofCore p.core).toSeminormedAddCommGroup
    (inferInstanceAs (Module K (Fin n → K))) p.core

instance : FiniteDimensional K p.Space :=
  inferInstanceAs (FiniteDimensional K (Fin n → K))

instance [NeZero n] : Nontrivial p.Space :=
  inferInstanceAs (Nontrivial (Fin n → K))

theorem finrank_space : Module.finrank K p.Space = n :=
  Module.finrank_fin_fun (R := K) (n := n)

def isometrySetoid (K : Type u) [RCLike K] (n : ℕ) : Setoid (CoordinateNorm K n) where
  r p q := Nonempty (p.Space ≃ₗᵢ[K] q.Space)
  iseqv := ⟨fun _ => ⟨LinearIsometryEquiv.refl K _⟩,
    fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩
end CoordinateNorm

namespace Spec

def classesType := ∀ (K : Type u) [RCLike K] (n : ℕ) [NeZero n], Type u

def classesValue (K : Type u) [RCLike K] (n : ℕ) [NeZero n] :=
  Quotient (CoordinateNorm.isometrySetoid K n)

def distanceType := ∀ (K : Type u) [RCLike K]
  (E : Type v) [NormedAddCommGroup E] [NormedSpace K E]
  (F : Type w) [NormedAddCommGroup F] [NormedSpace K F], ℝ

/-- The formula is total. Its intended distance domain consists of nonzero
finite-dimensional spaces of equal dimension. -/
def distanceValue (K : Type u) [RCLike K]
    (E : Type v) [NormedAddCommGroup E] [NormedSpace K E]
    (F : Type w) [NormedAddCommGroup F] [NormedSpace K F] : ℝ :=
  sInf (Set.range fun T : E ≃L[K] F => ‖T.toContinuousLinearMap‖ * ‖T.symm.toContinuousLinearMap‖)

def boundsType : Prop := ∀ {K : Type u} [RCLike K]
    {E : Type v} [NormedAddCommGroup E] [NormedSpace K E]
    {F : Type w} [NormedAddCommGroup F] [NormedSpace K F]
    (T : E ≃L[K] F) {D : ℝ}, ‖T.toContinuousLinearMap‖ ≤ 1 →
    ‖T.symm.toContinuousLinearMap‖ ≤ D → ∀ x : E, ‖T x‖ ≤ ‖x‖ ∧ ‖x‖ ≤ D * ‖T x‖

def rescaleType : Prop := ∀ {K : Type u} [RCLike K]
    {E : Type v} [NormedAddCommGroup E] [NormedSpace K E]
    {F : Type w} [NormedAddCommGroup F] [NormedSpace K F]
    (T : E ≃L[K] F) (a : Kˣ),
    ‖(a • T).toContinuousLinearMap‖ = ‖(a : K)‖ * ‖T.toContinuousLinearMap‖ ∧
    ‖(a • T).symm.toContinuousLinearMap‖ = ‖(a : K)‖⁻¹ * ‖T.symm.toContinuousLinearMap‖ ∧
    ‖(a • T).toContinuousLinearMap‖ * ‖(a • T).symm.toContinuousLinearMap‖ =
      ‖T.toContinuousLinearMap‖ * ‖T.symm.toContinuousLinearMap‖

def coordinatesType : Prop := ∀ (K : Type u) [RCLike K]
    (E : Type v) [NormedAddCommGroup E] [NormedSpace K E] [FiniteDimensional K E]
    {n : ℕ} [NeZero n], Module.finrank K E = n →
    ∃ p : CoordinateNorm K n, Nonempty (p.Space ≃ₗᵢ[K] E)

end Spec
end JointAnalysis.AN08.BM
