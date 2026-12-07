import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Spectrum.Prime.Module

open scoped TensorProduct

namespace SchemeFoundations.FiniteModuleFiberVanishing

variable {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M] [Module.Finite A M]

private theorem subsingleton_fiber_iff_notMem_support (p : PrimeSpectrum A) :
    Subsingleton (M ⊗[A] p.asIdeal.ResidueField) ↔ p ∉ Module.support A M := by
  rw [Module.mem_support_iff_nontrivial_residueField_tensorProduct,
    not_nontrivial_iff_subsingleton]
  exact (TensorProduct.comm A M p.asIdeal.ResidueField).toEquiv.subsingleton_congr

/-- For a finite module, the locus of zero residue-field fibers is open. -/
theorem isOpen_zeroFiber :
    IsOpen {p : PrimeSpectrum A | Subsingleton (M ⊗[A] p.asIdeal.ResidueField)} := by
  have h : {p : PrimeSpectrum A | Subsingleton (M ⊗[A] p.asIdeal.ResidueField)} =
      (Module.support A M)ᶜ :=
    Set.ext subsingleton_fiber_iff_notMem_support
  rw [h]
  exact (Module.isClosed_support (R := A) (M := M)).isOpen_compl

/-- At each zero residue-field fiber, the module vanishes after inverting one element
outside the prime. -/
theorem exists_subsingleton_away (p : PrimeSpectrum A)
    (hp : Subsingleton (M ⊗[A] p.asIdeal.ResidueField)) :
    ∃ s : A, s ∉ p.asIdeal ∧ Subsingleton (LocalizedModule.Away s M) := by
  let : Subsingleton (LocalizedModule p.asIdeal.primeCompl M) :=
    Module.notMem_support_iff.mp ((subsingleton_fiber_iff_notMem_support p).mp hp)
  exact LocalizedModule.exists_subsingleton_away p.asIdeal

end SchemeFoundations.FiniteModuleFiberVanishing
