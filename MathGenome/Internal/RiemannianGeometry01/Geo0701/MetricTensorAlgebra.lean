import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.MetricTensorAlgebra
import Mathlib.Tactic.FinCases

/-! The common pointwise metric tensor interface for C02.13. -/

namespace Geo0701.MetricTensorAlgebra

open LinearMap (BilinForm)

abbrev CovariantFour := Specs.CovariantFour
abbrev IsAlgebraicCurvature := @Specs.IsAlgebraicCurvature
abbrev toBilin := @Specs.toBilin
abbrev SlotPlacement := Specs.SlotPlacement
abbrev contractionSlices := @Specs.contractionSlices
abbrev kulkarniNomizu := @Specs.kulkarniNomizu
noncomputable abbrev gaussianCurvature := @Specs.gaussianCurvature
noncomputable abbrev sharp := @Specs.sharp
noncomputable abbrev metricTrace := @Specs.metricTrace
noncomputable abbrev contract := @Specs.contract
abbrev ricciSlots := Specs.ricciSlots
noncomputable abbrev ricci := @Specs.ricci
noncomputable abbrev scalarCurvature := @Specs.scalarCurvature
abbrev IsTotallyTraceFree := @Specs.IsTotallyTraceFree
noncomputable abbrev schouten := @Specs.schouten
noncomputable abbrev weyl := @Specs.weyl

universe u

variable {V : Type u} [AddCommGroup V] [Module ℝ V]

@[simp] theorem kulkarniNomizu_apply (S T : BilinForm ℝ V) (x y z t : V) :
    kulkarniNomizu S T ![x, y, z, t] =
      S x z * T y t + T x z * S y t - S x t * T y z - T x t * S y z :=
  rfl

theorem contractionSlices_apply (p : SlotPlacement) (L : CovariantFour V)
    (u v : Fin 2 → V) :
    contractionSlices p L u (v 0) (v 1) = L ((Sum.elim u v) ∘ p.symm) := by
  have hv : Fin.cons (v 0) (Fin.cons (v 1) Fin.elim0) = v := by
    funext j
    fin_cases j <;> rfl
  change L ((Sum.elim u (Fin.cons (v 0) (Fin.cons (v 1) Fin.elim0))) ∘ p.symm) = _
  rw [hv]

theorem contract_apply [FiniteDimensional ℝ V] (g : BilinForm ℝ V)
    (hg : g.Nondegenerate) (p : SlotPlacement) (L : CovariantFour V) (y t : V) :
    contract g hg p L y t = metricTrace g hg (contractionSlices p L ![y, t]) := by
  have ht : Fin.cons y (Fin.cons t Fin.elim0) = (![y, t] : Fin 2 → V) := by
    funext j
    fin_cases j <;> rfl
  change metricTrace g hg (contractionSlices p L (Fin.cons y (Fin.cons t Fin.elim0))) = _
  rw [ht]

@[simp] theorem ricciSlice_apply (L : CovariantFour V) (x y z t : V) :
    contractionSlices ricciSlots L ![y, t] x z = L ![x, y, z, t] := by
  change contractionSlices ricciSlots L ![y, t] ((![x, z] : Fin 2 → V) 0)
    ((![x, z] : Fin 2 → V) 1) = _
  rw [contractionSlices_apply]
  congr 1
  funext j
  fin_cases j <;> rfl

end Geo0701.MetricTensorAlgebra
