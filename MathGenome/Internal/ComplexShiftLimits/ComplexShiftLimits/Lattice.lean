import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Noise
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Lattice

open MeasureTheory

namespace ComplexShiftLimits

noncomputable section

abbrev ExponentVector := LatticeSpec.ExponentVector
abbrev mixedTorusMoment := @LatticeSpec.mixedTorusMoment
abbrev survivingExponents := @LatticeSpec.survivingExponents
abbrev characterLattice := @LatticeSpec.characterLattice
abbrev latticeRowMap := @LatticeSpec.latticeRowMap
abbrev torusProjection := @LatticeSpec.torusProjection
abbrev torusKernel := @LatticeSpec.torusKernel
abbrev IsPureIn := @LatticeSpec.IsPureIn

theorem mem_characterLattice_of_mixedTorusMoment_ne_zero {s : ℕ}
    {μ : ShiftSpec.ProcessLaw (Torus s)}
    {F : Finset ℤ} {v : ℤ → ExponentVector s} {j : ℤ} (hj : j ∈ F)
    (h : mixedTorusMoment μ F v ≠ 0) : v j ∈ characterLattice μ :=
  Submodule.subset_span ⟨F, v, j, hj, h, rfl⟩

theorem latticeRowMap_apply {s m : ℕ} {Λ : Submodule ℤ (ExponentVector s)}
    (b : Module.Basis (Fin m) ℤ Λ) (u : ExponentVector m) :
    latticeRowMap b u = ∑ i, u i • (b i : ExponentVector s) := by
  simp [LatticeSpec.latticeRowMap]

theorem latticeRowMap_eq_subtype_comp {s m : ℕ} {Λ : Submodule ℤ (ExponentVector s)}
    (b : Module.Basis (Fin m) ℤ Λ) :
    latticeRowMap b = Λ.subtype.comp b.equivFun.symm.toLinearMap := by
  apply LinearMap.ext
  intro u
  rw [latticeRowMap_apply]
  change _ = Λ.subtype (b.equivFun.symm u)
  rw [b.equivFun_symm_apply, map_sum]
  simp

theorem latticeRowMap_injective {s m : ℕ} {Λ : Submodule ℤ (ExponentVector s)}
    (b : Module.Basis (Fin m) ℤ Λ) : Function.Injective (latticeRowMap b) := by
  rw [latticeRowMap_eq_subtype_comp]
  exact Subtype.val_injective.comp b.equivFun.symm.injective

theorem latticeRowMap_range {s m : ℕ} {Λ : Submodule ℤ (ExponentVector s)}
    (b : Module.Basis (Fin m) ℤ Λ) : LinearMap.range (latticeRowMap b) = Λ := by
  rw [latticeRowMap_eq_subtype_comp]
  ext v
  constructor
  · rintro ⟨u, rfl⟩
    exact (b.equivFun.symm u).property
  · intro hv
    exact ⟨b.equivFun ⟨v, hv⟩, by simp⟩

@[simp]
theorem torusProjection_apply {s m : ℕ} {Λ : Submodule ℤ (ExponentVector s)}
    (b : Module.Basis (Fin m) ℤ Λ) (z : Torus s) (i : Fin m) :
    torusProjection b z i = torusCharacter (b i : ExponentVector s) z :=
  rfl

theorem continuous_torusProjection {s m : ℕ} {Λ : Submodule ℤ (ExponentVector s)}
    (b : Module.Basis (Fin m) ℤ Λ) : Continuous (torusProjection b) := by
  apply continuous_pi
  intro i
  simp only [torusProjection_apply, torusCharacter, NoiseSpec.torusCharacter]
  exact continuous_finsetProd _ fun j _ => (continuous_apply j).zpow _

theorem isClosed_torusKernel {s m : ℕ} {Λ : Submodule ℤ (ExponentVector s)}
    (b : Module.Basis (Fin m) ℤ Λ) : IsClosed (torusKernel b : Set (Torus s)) :=
  isClosed_singleton.preimage (continuous_torusProjection b)

theorem torusKernel_rank_zero {s : ℕ} {Λ : Submodule ℤ (ExponentVector s)}
    (b : Module.Basis (Fin 0) ℤ Λ) : torusKernel b = ⊤ := by
  apply top_unique
  intro z _
  change torusProjection b z = 1
  exact Subsingleton.elim _ _

theorem torusCharacter_latticeRowMap {s m : ℕ} {Λ : Submodule ℤ (ExponentVector s)}
    (b : Module.Basis (Fin m) ℤ Λ) (u : ExponentVector m) (z : Torus s) :
    torusCharacter (latticeRowMap b u) z = torusCharacter u (torusProjection b z) := by
  classical
  have hsum (w : Fin m → ℤ) (a : Circle) (F : Finset (Fin m)) :
      a ^ (∑ i ∈ F, w i) = ∏ i ∈ F, a ^ w i := by
    induction F using Finset.induction_on with
    | empty => simp
    | insert i F hi ih => simp [hi, zpow_add, ih]
  simp only [torusProjection_apply, latticeRowMap_apply, torusCharacter,
    NoiseSpec.torusCharacter, Finset.sum_apply, zsmul_eq_mul, Pi.mul_apply]
  simp_rw [hsum, zpow_mul', ← Finset.prod_zpow]
  exact Finset.prod_comm

end

end ComplexShiftLimits
