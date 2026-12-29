import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.RealSquareLog
import MathGenome.Internal.ODEDynamics.D13Unified.Ch08.MatrixLogarithm

open scoped Matrix.Norms.Operator ComplexConjugate
open NormedSpace D13Unified.Ch08
namespace FourVolumes.EQ02

set_option backward.isDefEq.respectTransparency false

private theorem conj_mem_generated {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : (conj : ℂ →+* ℂ).mapMatrix A = A)
    {X : Matrix (Fin n) (Fin n) ℂ} (hX : X ∈ Algebra.adjoin ℂ {A}) :
    (conj : ℂ →+* ℂ).mapMatrix X ∈ Algebra.adjoin ℂ {A} := by
  induction hX using Algebra.adjoin_induction with
  | mem x hx =>
    obtain rfl := Set.mem_singleton_iff.mp hx
    rw [hA]
    exact Algebra.subset_adjoin hx
  | algebraMap z =>
    have e : (conj : ℂ →+* ℂ).mapMatrix
        (algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) z) =
        algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) (conj z) := by
      ext i j
      by_cases h : i = j <;> simp [Matrix.algebraMap_matrix_apply, h]
    rw [e]
    exact Subalgebra.algebraMap_mem _ _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

theorem exists_real_log_sq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : IsUnit M) :
    ∃ L : Matrix (Fin n) (Fin n) ℝ, exp L = M ^ 2 := by
  let inc : Matrix (Fin n) (Fin n) ℝ →+* Matrix (Fin n) (Fin n) ℂ :=
    Complex.ofRealHom.mapMatrix
  let c : Matrix (Fin n) (Fin n) ℂ →+* Matrix (Fin n) (Fin n) ℂ :=
    (conj : ℂ →+* ℂ).mapMatrix
  have hi : Continuous inc := continuous_id.matrix_map Complex.continuous_ofReal
  have hc : Continuous c := continuous_id.matrix_map Complex.continuous_conj
  have fixM : c (inc M) = inc M := by
    ext i j
    simp [c, inc]
  let S := Algebra.adjoin ℂ ({inc M} : Set (Matrix (Fin n) (Fin n) ℂ))
  let : NormedCommRing S :=
    { (inferInstance : NormedRing S), (inferInstance : CommRing S) with }
  let : CompleteSpace S := FiniteDimensional.complete ℂ S
  let a : S := ⟨inc M, Algebra.subset_adjoin (Set.mem_singleton _)⟩
  obtain ⟨H, hH⟩ := exists_exp_of_isUnit a (isUnit_subalgebra_of_isUnit S a (hM.map inc))
  let : NormedAlgebra ℚ S := .restrictScalars ℚ ℂ S
  have he : exp (S.val H) = inc M :=
    (map_exp S.val continuous_subtype_val H).symm.trans (congrArg S.val hH)
  let K : S := ⟨c (S.val H), conj_mem_generated (inc M) fixM H.property⟩
  have hcomm : Commute (S.val H) (c (S.val H)) :=
    (show Commute H K from mul_comm H K).map S.val
  let L := (S.val H).map (fun z => z.re + z.re)
  have hL : inc L = S.val H + c (S.val H) := by
    ext i j
    apply Complex.ext <;> simp [L, inc, c]
  refine ⟨L, ?_⟩
  have hinj : Function.Injective inc := by
    intro X Y h
    ext i j
    exact Complex.ofReal_injective (congrArg (fun Z => Z i j) h)
  apply hinj
  rw [map_exp inc hi, hL, exp_add_of_commute hcomm, ← map_exp c hc, he, fixM, map_pow, sq]

end FourVolumes.EQ02
