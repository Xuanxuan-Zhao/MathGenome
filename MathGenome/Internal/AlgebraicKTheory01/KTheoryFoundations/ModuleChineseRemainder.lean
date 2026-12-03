import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.ModuleChineseRemainder
import Mathlib.RingTheory.Ideal.Quotient.Operations

open scoped Pointwise

namespace KTheoryFoundations

/-- SA03: simultaneous reduction modulo pairwise comaximal ideals is surjective
for an arbitrary module over a commutative ring. -/
theorem moduleChineseRemainder
    {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Finite ι]
    (I : ι → Ideal R) (hI : Pairwise (fun i j => IsCoprime (I i) (I j))) :
    Function.Surjective (LinearMap.pi fun i => (I i • (⊤ : Submodule R M)).mkQ) := by
  classical
  let _ := Fintype.ofFinite ι
  intro residues
  choose m hm using fun i => (I i • (⊤ : Submodule R M)).mkQ_surjective (residues i)
  -- The scalar coefficient for index i is 1 modulo I i and 0 at the other indices.
  choose e he using fun i : ι =>
    Ideal.exists_forall_sub_mem_ideal hI (fun j => if j = i then (1 : R) else 0)
  have reduce (i j : ι) :
      (I j • (⊤ : Submodule R M)).mkQ (e i • m i) =
        (I j • (⊤ : Submodule R M)).mkQ ((if j = i then (1 : R) else 0) • m i) := by
    apply (Submodule.Quotient.eq _).2
    rw [← sub_smul]
    exact Submodule.smul_mem_smul (he i j) Submodule.mem_top
  refine ⟨∑ i, e i • m i, funext fun j => ?_⟩
  rw [LinearMap.pi_apply, map_sum, Fintype.sum_eq_single j]
  · rw [reduce, ite_eq_left rfl, one_smul, hm]
  · intro i hi
    rw [reduce, ite_eq_right hi.symm, zero_smul, map_zero]

end KTheoryFoundations
