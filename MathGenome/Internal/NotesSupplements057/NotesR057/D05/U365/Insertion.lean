import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D05.U365.Insertion

/-! R057-D05-365. Contraction evaluates by expanding the column of the inserted vector. -/
namespace NotesR057.D05.U365

open D05.M15.ExteriorPairing.AlternatingForms (contraction contraction_elementary elementary)
open Specs.D05.M15.ExteriorPairing.AlternatingForms (toForm)

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- R057-D05-365 on a wedge of linear functionals. -/
private theorem insertion_wedge (p : ℕ) (v : V) (f : Fin (p+1) → Module.Dual K V)
    (x : Fin p → V) :
    toForm p (contraction p v (exteriorPower.ιMulti K (p+1) f)) x =
      (toForm (p+1) (exteriorPower.ιMulti K (p+1) f)).curryLeft v x := by
  have evalDet (n : ℕ) (g : Fin n → Module.Dual K V) (y : Fin n → V) :
      toForm n (exteriorPower.ιMulti K n g) y =
        Matrix.det (Matrix.of fun i j => g i (y j)) := elementary n g y
  rw [contraction_elementary, AlternatingMap.curryLeft_apply_apply]
  simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul, evalDet]
  rw [Matrix.det_succ_column_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Matrix.submatrix, Matrix.vecCons]

theorem insertion : Specs.NotesR057.D05.U365.insertion := by
  intro K V _ _ _ p v a
  refine ⟨rfl, ?_⟩
  have commute : (toForm (K := K) (V := V) p).comp (contraction p v) =
      (AlternatingMap.curryLeftLinearMap.flip v).comp (toForm (p+1)) := by
    apply exteriorPower.linearMap_ext
    exact AlternatingMap.ext fun f => AlternatingMap.ext (insertion_wedge p v f)
  exact LinearMap.congr_fun commute a

theorem insertion_degree_zero : Specs.NotesR057.D05.U365.insertion_degree_zero :=
  D05.M15.ExteriorPairing.AlternatingForms.insertion_degree_zero

end NotesR057.D05.U365
