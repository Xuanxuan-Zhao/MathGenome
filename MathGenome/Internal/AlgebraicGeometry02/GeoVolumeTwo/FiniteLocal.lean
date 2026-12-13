import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.FiniteLocal
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.FiniteComplete
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.Regrings
import Mathlib.RingTheory.Smooth.IntegralClosure
import Mathlib.RingTheory.LocalProperties.Semilocal
import Mathlib.RingTheory.Finiteness.Descent
import Mathlib.RingTheory.RingHom.Finite
import Mathlib.RingTheory.QuasiFinite.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.AdicCompletion.LocalRing

open IsLocalRing CommutativeAlgebraNotes.Excellence
open scoped nonZeroDivisors TensorProduct
namespace GeoVolumeTwo.FiniteLocal
universe u v w x

theorem finiteFrob (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]
    [Algebra.EssFiniteType R A] (p : ℕ) [Fact p.Prime] [CharP R p] [CharP A p]
    (h : (frobenius R p).Finite) : (frobenius A p).Finite := by
  let B := Algebra.EssFiniteType.subalgebra R A
  let M := Algebra.EssFiniteType.submonoid R A
  have : CharP B p := (algebraMap B A).charP Subtype.val_injective p
  let f := frobenius B p
  have hf : f.Finite := by
    apply RingHom.IsIntegral.to_finite
    · intro b
      let : Algebra B B := f.toAlgebra
      exact IsIntegral.of_pow (Fact.out : p.Prime).pos
        (show IsIntegral B (algebraMap B B b) from isIntegral_algebraMap)
    · apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap R B)
      have he : f.comp (algebraMap R B) = (algebraMap R B).comp (frobenius R p) :=
        RingHom.ext fun a => (map_pow _ a p).symm
      rw [he]
      exact (RingHom.finiteType_algebraMap.mpr inferInstance).comp h.to_finiteType
  have : IsLocalization (M.map f) A := by
    refine (isLocalization_iff _ _).mpr ⟨?_, ?_, ?_⟩
    · rintro ⟨_, b, hb, rfl⟩
      exact IsLocalization.map_units A (⟨b^p, M.pow_mem hb p⟩ : M)
    · intro a
      obtain ⟨⟨b, s⟩, hs⟩ := IsLocalization.surj M a
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fact.out : p.Prime).ne_zero
      refine ⟨⟨b * s.val ^ n, ⟨f s, s, s.property, rfl⟩⟩, ?_⟩
      change a * algebraMap B A (s.val ^ p) = algebraMap B A (b * s.val ^ n)
      rw [hn, pow_succ', map_mul, ← mul_assoc, hs, map_mul]
    · intro a b hab
      exact ⟨1, by rw [Subtype.val_injective (show a.val = b.val from hab)]⟩
  have he : frobenius A p =
      (IsLocalization.map A f (Submonoid.le_comap_map M) : A →+* A) := by
    apply IsLocalization.ringHom_ext M
    rw [IsLocalization.map_comp]
    exact RingHom.ext fun b => (map_pow _ b p).symm
  rw [he]
  exact RingHom.finite_localizationPreserves f M A A hf

theorem finiteTensor (A B K : Type*) [CommRing A] [CommRing B] [CommRing K]
    [Algebra A B] [IsNoetherianRing B] [Module.Flat A B] [Algebra A K] [IsFractionRing A K]
    [Module.Finite B (integralClosure B (FractionRing B))] :
    Module.Finite B (B ⊗[A] integralClosure A K) := by
  let M := Algebra.algebraMapSubmonoid B A⁰
  have hm : M ≤ B⁰ := by
    rintro _ ⟨a, ha, rfl⟩
    apply mem_nonZeroDivisors_iff_right.mpr
    intro b hb
    apply Module.Flat.isSMulRegular_of_nonZeroDivisors (M := B) ha
    change a • b = a • (0 : B)
    rwa [Algebra.smul_def, mul_comm, smul_zero]
  have hu (s : M) : IsUnit (algebraMap B (FractionRing B) s) :=
    IsLocalization.map_units _ (⟨_, hm s.property⟩ : B⁰)
  let g : B ⊗[A] K →ₐ[B] FractionRing B :=
    { IsLocalization.lift hu with commutes' := IsLocalization.lift_eq hu }
  have hi : Function.Injective g := by
    apply (IsLocalization.lift_injective_iff hu).mpr
    intro a b
    rw [(IsLocalization.injective (B ⊗[A] K) hm).eq_iff,
      (IsFractionRing.injective B (FractionRing B)).eq_iff]
  let j : integralClosure B (B ⊗[A] K) →ₐ[B] integralClosure B (FractionRing B) :=
    (g.comp (integralClosure B _).val).codRestrict _ fun z => z.property.map g
  apply Module.Finite.of_injective (j.comp (TensorProduct.toIntegralClosure A B K)).toLinearMap
  have hj : Function.Injective j := fun _ _ e => Subtype.ext (hi (congrArg Subtype.val e))
  exact hj.comp TensorProduct.toIntegralClosure_injective_of_flat

section
variable {k R : Type u} [Field k] [CommRing R] (i : k →+* R)
  (hf : ∀ (p : ℕ) [Fact p.Prime] [CharP R p], (frobenius R p).Finite)
include i hf

theorem residueBound : Specs.GeoVolumeTwo.FiniteLocal.residueBound.{u,v} R := by
  intro A _ _ _ _ _ p hp _
  let g := (algebraMap R A).comp i
  have : Nontrivial R := (algebraMap R A).domain_nontrivial
  let j := (residue A).comp g
  have : CharP k p := j.charP j.injective p
  have : CharP R p := charP_of_injective_ringHom i.injective p
  have : CharP A p := charP_of_injective_ringHom g.injective p
  exact FiniteComplete.finite_frobenius_surjective (residue A) residue_surjective p
    (finiteFrob R A p (hf p))

variable [IsLocalRing R] [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R]

theorem localNormalization (A : Type*) [CommRing A] [IsLocalRing A] [IsDomain A]
    [Algebra R A] [Algebra.EssFiniteType R A] :
    Module.Finite A (integralClosure A (FractionRing A)) := by
  have : IsNoetherianRing A := Algebra.EssFiniteType.isNoetherianRing R A
  let B := AdicCompletion (maximalIdeal A) A
  have : IsNoetherianRing B := P103.Ch07.CompletedNoetherian.completed_noetherian A (maximalIdeal A)
  have : IsReduced B := Regrings.reducedCompletion A
    (Regrings.excellentConsequences A (Regrings.excellentCompleteAlgebra R A)).2.2 inferInstance
  let j := (algebraMap A B).comp ((algebraMap R A).comp i)
  have hc : ringChar (ResidueField B) = ringChar B := by
    have := charP_of_injective_ringHom j.injective (ringChar k)
    have := charP_of_injective_ringHom ((residue B).comp j).injective (ringChar k)
    exact (ringChar.eq _ (ringChar k)).trans (ringChar.eq B (ringChar k)).symm
  have hb : Module.Finite B (integralClosure B (FractionRing B)) := by
    refine (FiniteComplete.reduced B hc ?_).1
    intro p hp _
    let f := ResidueField.map (algebraMap A B)
    have : CharP (ResidueField A) p := f.charP f.injective p
    exact FiniteComplete.finite_frobenius_surjective f
      (AdicCompletion.residueField_map_bijective A).2 p (residueBound i hf A p)
  have := Regrings.localFaithfullyFlat A B
  have := finiteTensor A B (FractionRing A)
  exact Module.Finite.of_finite_tensorProduct_of_faithfullyFlat B

theorem semilocalNormalization (C : Type*) [CommRing C] [IsDomain C]
    [Algebra R C] [Algebra.EssFiniteType R C] [Finite (MaximalSpectrum C)]
    (L : Type*) [Field L] [Algebra C L] [IsFractionRing C L] :
    Module.Finite C (integralClosure C L) := by
  let M := integralClosure C L
  apply Module.Finite.of_isLocalized_maximal M
    (fun P _ => Localization.AtPrime P)
    (fun P _ => Localization.AtPrime P ⊗[C] M)
    (fun P _ => TensorProduct.mk C (Localization.AtPrime P) M 1)
  intro P hP
  let B := Localization.AtPrime P
  have : IsNoetherianRing B := Algebra.EssFiniteType.isNoetherianRing R B
  have := localNormalization i hf B
  exact finiteTensor C B L

end

theorem semilocal (A C : Type*) [CommRing A] [IsLocalRing A] [CommRing C]
    [Algebra A C] [Module.Finite A C] : Finite (MaximalSpectrum C) := by
  have := (Algebra.QuasiFinite.finite_primesOver (S := C) (maximalIdeal A)).to_subtype
  have h (P : MaximalSpectrum C) : P.asIdeal ∈ (maximalIdeal A).primesOver C := by
    refine ⟨inferInstance, ⟨(eq_maximalIdeal ?_).symm⟩⟩
    exact Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (algebraMap A C)
      (RingHom.finite_algebraMap.mpr inferInstance).to_isIntegral _
  exact Finite.of_injective (fun P => (⟨P.asIdeal, h P⟩ : (maximalIdeal A).primesOver C))
    fun _ _ e => MaximalSpectrum.ext (congrArg Subtype.val e)

theorem finiteModel (A K L : Type*) [CommRing A] [IsDomain A] [Field K] [Field L]
    [Algebra A K] [IsFractionRing A K] [Algebra A L] [Algebra K L]
    [IsScalarTower A K L] [Module.Finite K L] :
    ∃ C : Subalgebra A L, Module.Finite A C ∧ IsFractionRing C L := by
  obtain ⟨s, b, hb⟩ := FiniteDimensional.exists_is_basis_integral A K L
  let C := Algebra.adjoin A (Set.range b)
  refine ⟨C, Algebra.finite_adjoin_of_finite_of_isIntegral (Set.finite_range b) ?_, ?_⟩
  · rintro _ ⟨j, rfl⟩
    exact hb j
  have hi : Function.Injective (algebraMap C L) := Subtype.val_injective
  let g : FractionRing C →ₐ[C] L :=
    { IsFractionRing.lift hi with commutes' := IsFractionRing.lift_algebraMap hi }
  apply IsFractionRing.of_algEquiv (AlgEquiv.ofBijective g ⟨g.injective, ?_⟩)
  intro z
  let D := g.toRingHom.fieldRange
  have hD (x : C) : algebraMap C L x ∈ D := ⟨_, g.commutes x⟩
  have hA (x : A) : algebraMap A L x ∈ D := hD (algebraMap A C x)
  have hK (x : K) : algebraMap K L x ∈ D := by
    obtain ⟨a, d, _, rfl⟩ := IsFractionRing.div_surjective A x
    rw [map_div₀, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
    exact D.div_mem (hA _) (hA _)
  change z ∈ D
  rw [← b.sum_repr z]
  apply D.sum_mem
  intro j _
  rw [Algebra.smul_def]
  exact D.mul_mem (hK _) (hD ⟨b j, Algebra.subset_adjoin (Set.mem_range_self j)⟩)

theorem normalization {k R : Type u} [Field k] [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R] (i : k →+* R)
    (hf : ∀ (p : ℕ) [Fact p.Prime] [CharP R p], (frobenius R p).Finite) :
    Specs.GeoVolumeTwo.FiniteLocal.normalization.{u,v,w,x} R := by
  intro A _ _ _ _ _ K _ _ _ L _ _ _ _ _
  have : IsNoetherianRing A := Algebra.EssFiniteType.isNoetherianRing R A
  obtain ⟨C, hc, hL⟩ := finiteModel A K L
  have := semilocal A C
  let : Algebra R C := ((algebraMap A C).comp (algebraMap R A)).toAlgebra
  have : IsScalarTower R A C := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.EssFiniteType R C := Algebra.EssFiniteType.comp R A C
  have := semilocalNormalization i hf C L
  have : Module.Finite A (integralClosure C L) := Module.Finite.trans C _
  let f : integralClosure A L →ₗ[A] integralClosure C L :=
    (integralClosure A L).val.toLinearMap.codRestrict
      ((integralClosure C L).toSubmodule.restrictScalars A) fun z => z.property.tower_top
  exact Module.Finite.of_injective f (fun _ _ e => Subtype.ext (congrArg (fun y : integralClosure C L => y.val) e))

theorem fieldFrob (k : Type*) [Field k] [IsAlgClosed k] (p : ℕ) [Fact p.Prime]
    [CharP k p] : (frobenius k p).Finite :=
  RingHom.Finite.of_surjective _ fun a =>
    IsAlgClosed.exists_pow_nat_eq a (Fact.out : p.Prime).pos

theorem fieldBase : Specs.GeoVolumeTwo.FiniteLocal.fieldBase.{u,v,w,x} := by
  intro k _ _
  exact ⟨residueBound (RingHom.id k) (fieldFrob k), normalization (RingHom.id k) (fieldFrob k)⟩

theorem seriesBase : Specs.GeoVolumeTwo.FiniteLocal.seriesBase.{u,v,w,x} := by
  intro k _ _
  let R := MvPowerSeries (Fin 2) k
  let i : k →+* R := MvPowerSeries.C
  obtain ⟨_, hr, ht, _, _, _, _, e, _⟩ :=
    CommutativeAlgebraNotes.CompleteRegularPowerSeries.overField k 2
  have : IsRegularLocalRing R := hr
  have : IsAdicComplete (maximalIdeal R) R := ht
  have hf (p : ℕ) [Fact p.Prime] [CharP R p] : (frobenius R p).Finite := by
    have : CharP k p := i.charP i.injective p
    have : CharP (ResidueField R) p := charP_of_injective_ringHom e.symm.toRingHom.injective p
    exact FiniteComplete.finite_frobenius R p (FiniteComplete.finite_frobenius_surjective
      e.symm.toRingHom e.symm.surjective p (fieldFrob k p))
  exact ⟨residueBound i hf, normalization i hf⟩

end GeoVolumeTwo.FiniteLocal
