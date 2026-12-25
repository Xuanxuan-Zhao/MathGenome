import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D02_02
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D02_02_LocalTrace
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_FieldLinear
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.RingTheory.TensorProduct.Free
import Batteries.Tactic.OpenPrivate

open scoped TensorProduct BigOperators

namespace JointGeometry.GEO02.TraceNilradical

open Module Algebra.TensorProduct
open IncrementalLinear FieldLinear
open JointGeometry.Specs.TraceNilradical (Table sumCodes pairingMatrix)

universe u v

section ScalarExtension

variable {k : Type u} {L : Type*} {T : Type v}
  [Field k] [Field L] [CommRing T] [Algebra k T] [Algebra k L]

private theorem trace_includeRight {n : ℕ} (b : Basis (Fin n) k T) (x : T) :
    Algebra.trace L (L ⊗[k] T) (1 ⊗ₜ x) =
      algebraMap k L (Algebra.trace k T x) := by
  rw [Algebra.trace_eq_matrix_trace (basis L b), Algebra.trace_eq_matrix_trace b]
  simp only [Matrix.trace, Matrix.diag, map_sum, Algebra.leftMulMatrix_eq_repr_mul,
    basis_apply, tmul_mul_tmul, one_mul, basis_repr_tmul,
    one_smul, Finsupp.mapRange_apply]

theorem traceFormKernel : Specs.TraceNilradical.traceKernel.{u, v} := by
  classical
  intro k T _ _ _ _ _
  let L := AlgebraicClosure k
  let b := Module.finBasis k T
  let f : T →ₐ[k] L ⊗[k] T := includeRight
  have hf : Function.Injective f := by
    intro x y h
    apply b.repr.injective
    ext i
    have hi := congrArg (fun z => (basis L b).repr z i) h
    exact (algebraMap k L).injective (by
      simpa [f, includeRight_apply, basis_repr_tmul] using hi)
  ext x
  change Algebra.traceForm k T x = 0 ↔ IsNilpotent x
  constructor
  · intro hx
    have hpair : Algebra.traceForm L (L ⊗[k] T) (f x) = 0 := by
      apply (basis L b).ext
      intro i
      have hi : Algebra.trace k T (x * b i) = 0 := DFunLike.congr_fun hx (b i)
      rw [LinearMap.zero_apply, Algebra.traceForm_apply, basis_apply]
      change Algebra.trace L (L ⊗[k] T) ((1 ⊗ₜ x) * (1 ⊗ₜ b i)) = 0
      rw [tmul_mul_tmul, one_mul, trace_includeRight b, hi, map_zero]
    have hnil : f x ∈ nilradical (L ⊗[k] T) := by
      change f x ∈ (nilradical (L ⊗[k] T)).restrictScalars L
      rw [← LocalTrace.traceFormKernel L (L ⊗[k] T)]
      exact hpair
    obtain ⟨m, hm⟩ : IsNilpotent (f x) := hnil
    exact ⟨m, hf (by simpa only [map_pow, map_zero] using hm)⟩
  · intro hx
    ext y
    exact (Algebra.isNilpotent_trace_of_isNilpotent (R := k)
      ((Commute.all x y).isNilpotent_mul_right hx)).eq_zero

end ScalarExtension

open private value_zero value_add value_mul from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_IncrementalLinear in
private theorem value_sumCodes {k : Type u} [Field k] (E : EffectiveField k) :
    ∀ {n : ℕ} (f : Fin n → Code E), value (sumCodes E f) = ∑ i, value (f i)
  | 0, _ => by simp [sumCodes, value_zero]
  | n + 1, f => by
    rw [sumCodes, value_add, value_sumCodes E, Fin.sum_univ_succ]
    rfl

def nilradicalBasis : Specs.TraceNilradical.basisProgramType.{u} :=
  Specs.TraceNilradical.basisProgram

section Table

variable {k : Type u} {T : Type v} [Field k] [CommRing T] [Algebra k T]
  {E : EffectiveField k} {n : ℕ}

open private value_mul from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_IncrementalLinear in
private theorem pairingMatrix_apply (b : Basis (Fin n) k T) (c : Table E n)
    (hc : ∀ i j l, value (c i j l) = b.repr (b i * b j) l) (i j : Fin n) :
    matrix (pairingMatrix c) i j = Algebra.traceForm k T (b j) (b i) := by
  have htrace (l : Fin n) : ∑ r, value (c l r r) = Algebra.trace k T (b l) := by
    rw [Algebra.trace_eq_matrix_trace b]
    simp [Matrix.trace, Matrix.diag, Algebra.leftMulMatrix_eq_repr_mul, hc]
  simp only [matrix, vectorValue, pairingMatrix, Fin.getElem_fin, Vector.getElem_ofFn]
  simp only [value_sumCodes, value_mul, htrace]
  simp only [hc]
  rw [Algebra.traceForm_apply]
  conv_rhs => rw [← b.sum_repr (b j * b i), map_sum]
  simp only [map_smul, smul_eq_mul]

private theorem mem_pairingMatrix_kernel (b : Basis (Fin n) k T) (c : Table E n)
    (hc : ∀ i j l, value (c i j l) = b.repr (b i * b j) l) (x : Fin n → k) :
    x ∈ LinearMap.ker (matrix (pairingMatrix c)).mulVecLin ↔
      b.equivFun.symm x ∈ LinearMap.ker (Algebra.traceForm k T) := by
  have happ (i : Fin n) :
      ((matrix (pairingMatrix c)).mulVecLin x) i =
        Algebra.traceForm k T (b.equivFun.symm x) (b i) := by
    rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
    simp only [pairingMatrix_apply b c hc]
    rw [b.equivFun_symm_apply]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    simp only [mul_comm]
  simp only [LinearMap.mem_ker]
  constructor
  · intro hx
    apply b.ext
    intro i
    rw [← happ, hx]
    rfl
  · intro hx
    funext i
    rw [happ, hx]
    rfl

theorem nilradicalBasis_correct : Specs.TraceNilradical.basisCorrect.{u, v} := by
  intro k T _ _ _ _ E n b c hc
  let : Module.Finite k T := Module.Finite.of_basis b
  let a := analyze (pairingMatrix c)
  have h := analyze_correct (pairingMatrix c)
  let vec := vectorValue ∘ a.relations
  change LinearIndependent k (b.equivFun.symm ∘ vec) ∧
    Submodule.span k (Set.range (b.equivFun.symm ∘ vec)) = (nilradical T).restrictScalars k
  refine ⟨h.2.2.2.1.map' b.equivFun.symm.toLinearMap
    (LinearMap.ker_eq_bot.mpr b.equivFun.symm.injective), ?_⟩
  rw [Set.range_comp]
  change Submodule.span k (b.equivFun.symm.toLinearMap '' Set.range vec) = _
  rw [← Submodule.map_span]
  rw [show Submodule.span k (Set.range vec) = LinearMap.ker (matrix (pairingMatrix c)).mulVecLin
    from h.2.2.2.2.1, ← traceFormKernel k T]
  ext y
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (mem_pairingMatrix_kernel b c hc x).mp hx
  · intro hy
    refine ⟨b.equivFun y, (mem_pairingMatrix_kernel b c hc _).mpr ?_, by simp⟩
    simpa using hy

end Table

end JointGeometry.GEO02.TraceNilradical
