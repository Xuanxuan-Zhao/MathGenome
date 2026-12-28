import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.SplitExact
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.AbelianTest

open CategoryTheory CategoryTheory.Limits

namespace JointFoundations.FND08
universe v u
attribute [local instance] Abelian.hasFiniteBiproducts

variable {C : Type u} [Category.{v} C] [Abelian C] {X Y Z : C}

theorem firstShortExactIffMono (i : X ⟶ Y) :
    FirstMap (C := C) (fun ⦃_ _ _⦄ j q => ShortExactPair j q) i ↔ Mono i := by
  constructor
  · rintro ⟨Z, p, h, ⟨k⟩, _⟩
    exact Fork.IsLimit.mono k
  · intro hi
    exact ⟨cokernel i, cokernel.π i, cokernel.condition i,
      ⟨Abelian.monoIsKernelOfCokernel _ (colimit.isColimit (parallelPair i 0))⟩, ⟨cokernelIsCokernel i⟩⟩

theorem secondShortExactIffEpi (p : Y ⟶ Z) :
    SecondMap (C := C) (fun ⦃_ _ _⦄ j q => ShortExactPair j q) p ↔ Epi p := by
  constructor
  · rintro ⟨X, i, h, _, ⟨k⟩⟩
    exact Cofork.IsColimit.epi k
  · intro hp
    exact ⟨kernel p, kernel.ι p, kernel.condition p, ⟨kernelIsKernel p⟩,
      ⟨Abelian.epiIsCokernelOfKernel _ (limit.isLimit (parallelPair p 0))⟩⟩

/-- All kernel–cokernel pairs form a Quillen exact structure in an abelian category. -/
theorem abelianExactStructure (D : Type u) [Category.{v} D] [Abelian D] :
    IsExactStructure (C := D) (fun ⦃_ _ _⦄ i p => ShortExactPair i p) where
  shortExact := fun h => h
  iso := by
    rintro X Y Z X' Y' Z' i p j q ⟨w, ⟨k⟩, ⟨l⟩⟩ ⟨a,b,c,u,v⟩
    have t : j ≫ q = 0 := by
      apply (cancel_epi a.hom).mp
      rw [← Category.assoc, ← u, Category.assoc, ← v, ← Category.assoc, w, zero_comp, comp_zero]
    exact ⟨t, ⟨IsKernel.ofIso (f := p) k (KernelFork.ofι j t) b c a v.symm u.symm⟩,
      ⟨IsCokernel.ofIso (f := i) l (CokernelCofork.ofπ q t) a b c u.symm v.symm⟩⟩
  split := (splitExact D).shortExact
  first_comp := by
    intro X Y Z i j hi hj
    have := (firstShortExactIffMono i).mp hi
    have := (firstShortExactIffMono j).mp hj
    exact (firstShortExactIffMono _).mpr inferInstance
  second_comp := by
    intro X Y Z p q hp hq
    have := (secondShortExactIffEpi p).mp hp
    have := (secondShortExactIffEpi q).mp hq
    exact (secondShortExactIffEpi _).mpr inferInstance
  pushout := by
    intro X Y B i hi f
    have := (firstShortExactIffMono i).mp hi
    refine ⟨inferInstance, ?_⟩
    intro W g j s
    exact (firstShortExactIffMono j).mpr (Abelian.mono_inr_of_isColimit i f s.isColimit)
  pullback := by
    intro Y Z B p hp f
    have := (secondShortExactIffEpi p).mp hp
    refine ⟨inferInstance, ?_⟩
    intro W g q s
    exact (secondShortExactIffEpi q).mpr (Abelian.epi_snd_of_isLimit p f s.isLimit)

end JointFoundations.FND08
