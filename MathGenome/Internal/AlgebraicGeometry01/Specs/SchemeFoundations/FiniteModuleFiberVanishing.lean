import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Spectrum.Prime.Topology

open scoped TensorProduct

namespace Specs.SchemeFoundations.FiniteModuleFiberVanishing

/-- For a finite module, the locus of zero residue-field fibers is open. -/
def isOpen_zeroFiber : Prop :=
  ∀ {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M] [Module.Finite A M],
    IsOpen {p : PrimeSpectrum A | Subsingleton (M ⊗[A] p.asIdeal.ResidueField)}

/-- At each zero residue-field fiber, the module vanishes after inverting one element
outside the prime. -/
def exists_subsingleton_away : Prop :=
  ∀ {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M] [Module.Finite A M]
    (p : PrimeSpectrum A),
    Subsingleton (M ⊗[A] p.asIdeal.ResidueField) →
      ∃ s : A, s ∉ p.asIdeal ∧ Subsingleton (LocalizedModule.Away s M)

end Specs.SchemeFoundations.FiniteModuleFiberVanishing
