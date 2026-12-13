import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.SURA05
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.FiniteLocal
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.NormalOpen
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.Normalization
import Mathlib.RingTheory.Localization.AsSubring
import Mathlib.RingTheory.Localization.Finiteness
import Mathlib.RingTheory.Ideal.Colon

open scoped nonZeroDivisors TensorProduct
open PrimeSpectrum
namespace GeoVolumeTwo.SURA05
universe u v w x

theorem dim_le (A B : Type*) [CommRing A] [CommRing B] [Algebra A B]
    [Algebra.IsIntegral A B] : ringKrullDim B ≤ ringKrullDim A :=
  Order.krullDim_le_of_strictMono (comap (algebraMap A B)) fun {p q} h =>
    Ideal.IsIntegral.under_lt_under (R := A) (show p.asIdeal < q.asIdeal from h)

section
variable {A : Type*} {L : Type*} [CommRing A] [IsDomain A] [Field L] [Algebra A L] [hL : IsFractionRing A L]

include hL in
/-- A denominator criterion for normality in the chosen fraction field. -/
theorem normal_iff (p : PrimeSpectrum A) :
    IsIntegrallyClosed (Localization.AtPrime p.asIdeal) ↔
    ∀ z : L, IsIntegral A z → ∃ s : p.asIdeal.primeCompl,
      ∃ a : A, algebraMap A L a = s.val • z := by
  let S := p.asIdeal.primeCompl
  let B := Localization.AtPrime p.asIdeal
  let f := Localization.mapToFractionRing L S B p.asIdeal.primeCompl_le_nonZeroDivisors
  let : Algebra B L := f.toAlgebra
  have : IsScalarTower A B L := IsScalarTower.of_algebraMap_eq fun a => (f.commutes a).symm
  have : IsFractionRing B L :=
    IsFractionRing.isFractionRing_of_isLocalization S _ _ p.asIdeal.primeCompl_le_nonZeroDivisors
  rw [isIntegrallyClosed_iff L]
  constructor
  · intro h z hz
    obtain ⟨b, rfl⟩ := h hz.tower_top
    obtain ⟨⟨a,s⟩, e⟩ := IsLocalization.surj S b
    refine ⟨s, a, ?_⟩
    rw [Algebra.smul_def, IsScalarTower.algebraMap_apply A B L,
      IsScalarTower.algebraMap_apply A B L, ← map_mul, mul_comm, e]
  · intro h z hz
    obtain ⟨s, hs⟩ := IsIntegral.exists_multiple_integral_of_isLocalization S z hz
    obtain ⟨t,a,ha⟩ := h _ hs
    obtain ⟨b,hb⟩ := (IsLocalization.map_units B (t*s : S)).exists_right_inv
    rw [Submonoid.coe_mul] at hb
    refine ⟨b * algebraMap A B a, ?_⟩
    rw [map_mul, ← IsScalarTower.algebraMap_apply, ha, Submonoid.smul_def, smul_smul,
      Algebra.smul_def, IsScalarTower.algebraMap_apply A B L, ← mul_assoc, ← map_mul,
      mul_comm b, hb, map_one, one_mul]

omit [IsDomain A] hL in
/-- Clear the denominators of a finite generating set in the localized module. -/
theorem localList (p : PrimeSpectrum A)
    (hf : Module.Finite (Localization.AtPrime p.asIdeal)
      (Localization.AtPrime p.asIdeal ⊗[A] integralClosure A L)) :
    ∃ C : Subalgebra A L, Module.Finite A C ∧
      ∀ z : L, IsIntegral A z → ∃ s : p.asIdeal.primeCompl, s.val • z ∈ C := by
  classical
  let B := Localization.AtPrime p.asIdeal
  let S := p.asIdeal.primeCompl
  let M := integralClosure A L
  let f : M →ₗ[A] B ⊗[A] M := TensorProduct.mk A B M 1
  obtain ⟨t,ht⟩ := hf.1
  let u := IsLocalizedModule.finsetIntegerMultiple S f t
  let C := Algebra.adjoin A (Subtype.val '' (u : Set M))
  refine ⟨C, Algebra.finite_adjoin_of_finite_of_isIntegral
    (u.finite_toSet.image _) ?_, ?_⟩
  · rintro _ ⟨m,_,rfl⟩
    exact m.property
  intro z hz
  let m : M := ⟨z,hz⟩
  obtain ⟨s,hs⟩ := multiple_mem_span_of_mem_localization_span S B _ (f m)
    (by rw [ht]; trivial)
  rw [Submonoid.smul_def, ← map_smul] at hs
  obtain ⟨r,hr⟩ := IsLocalizedModule.smul_mem_finsetIntegerMultiple_span S f _ t hs
  have hle : Submodule.span A (u : Set M) ≤ C.toSubmodule.comap M.val.toLinearMap :=
    Submodule.span_le.mpr fun x hx => Algebra.subset_adjoin ⟨x,hx,rfl⟩
  refine ⟨r*s, ?_⟩
  rw [Submonoid.coe_mul, mul_smul]
  exact hle hr

omit [IsDomain A] in
/-- The complement is the finite image of the nonnormal locus of C.
For each integral element, contract its ideal of denominators to the base. -/
theorem open_capture (C : Subalgebra A L) [Module.Finite A C]
    (ho : IsOpen {q : PrimeSpectrum C | IsIntegrallyClosed (Localization.AtPrime q.asIdeal)}) :
    IsOpen {p : PrimeSpectrum A | ∀ z : L, IsIntegral A z →
      ∃ s : p.asIdeal.primeCompl, s.val • z ∈ C} := by
  let f := algebraMap A C
  have hc := isClosedMap_comap_of_isIntegral f
    (RingHom.finite_algebraMap.mpr inferInstance).to_isIntegral
  convert (hc _ ho.isClosed_compl).isOpen_compl using 1
  ext p
  constructor
  · intro hp
    rintro ⟨q,hq,rfl⟩
    apply hq
    apply (normal_iff (L := L) q).mpr
    intro z hz
    obtain ⟨s,hs⟩ := hp z (isIntegral_trans z hz)
    exact ⟨⟨f s.val,s.property⟩, ⟨_,hs⟩, (algebraMap_smul C s.val z).symm⟩
  · intro hp z hz
    let J : Ideal C := (LinearMap.range (Algebra.linearMap C L)).colon {z}
    have hnot : ¬ J.comap f ≤ p.asIdeal := by
      intro h
      have hm : p ∈ zeroLocus (J.comap f : Set A) := h
      rw [← closure_image_comap_zeroLocus, (hc _ (isClosed_zeroLocus _)).closure_eq] at hm
      obtain ⟨q,hq,e⟩ := hm
      apply hp
      refine ⟨q, ?_, e⟩
      intro hn
      obtain ⟨s,a,ha⟩ := (normal_iff (L := L) q).mp hn z hz.tower_top
      exact s.property (hq (Submodule.mem_colon_singleton.mpr ⟨a,ha⟩))
    obtain ⟨s,hs,hs'⟩ := Set.not_subset.mp (show ¬ (J.comap f : Set A) ⊆ p.asIdeal from hnot)
    obtain ⟨a,ha⟩ := Submodule.mem_colon_singleton.mp (show f s ∈ J from hs)
    exact ⟨⟨s,hs'⟩, (show a.val = s • z from ha.trans (algebraMap_smul C s z)) ▸ a.property⟩

omit [IsDomain A] in
/-- Sum the finite modules on a finite subcover and test equality at maximal ideals. -/
theorem patch (H : ∀ p : PrimeSpectrum A, ∃ C : Subalgebra A L, Module.Finite A C ∧
      (∀ z : L, IsIntegral A z → ∃ s : p.asIdeal.primeCompl, s.val • z ∈ C) ∧
      IsOpen {q : PrimeSpectrum C | IsIntegrallyClosed (Localization.AtPrime q.asIdeal)}) :
    Module.Finite A (integralClosure A L) := by
  choose C hC hgen ho using H
  let U := fun i => {p : PrimeSpectrum A | ∀ z : L, IsIntegral A z →
      ∃ s : p.asIdeal.primeCompl, s.val • z ∈ C i}
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover U
    (fun i => open_capture (C i) (ho i)) (fun p _ => Set.mem_iUnion.mpr ⟨p,hgen p⟩)
  let N := fun i : t => (C i.val).toSubmodule
  have hfg : (iSup N).FG := Submodule.fg_iSup N fun i =>
    (Submodule.fg_top _).mp (hC i.val).1
  have he : (integralClosure A L).toSubmodule = iSup N := by
    apply le_antisymm
    · intro z hz
      suffices (iSup N).colon {z} = ⊤ by
        simpa using (Submodule.mem_colon_singleton.mp
          (show (1 : A) ∈ (iSup N).colon {z} by rw [this]; trivial))
      by_contra h
      obtain ⟨P,hP,hle⟩ := Ideal.exists_le_maximal _ h
      let p : PrimeSpectrum A := ⟨P,hP.isPrime⟩
      obtain ⟨i,hi,hpi⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ p))
      obtain ⟨s,hs⟩ := hpi z hz
      exact s.property (hle (Submodule.mem_colon_singleton.mpr
        ((le_iSup N (⟨i,hi⟩ : t)) hs)))
    · refine iSup_le fun i z hz => ?_
      exact (Algebra.IsIntegral.isIntegral (R := A)
        (⟨z,hz⟩ : C i.val)).map (C i.val).val
  rw [← he] at hfg
  exact Module.Finite.of_fg hfg

end

open Specs.GeoVolumeTwo.SURA05

/-- Pass to a finite model of the extension before patching in its own fraction field. -/
theorem chartFiniteness (R : Type u) [CommRing R] [IsNoetherianRing R]
    (hl : Specs.GeoVolumeTwo.FiniteLocal.normalization.{u,x,x,x} R)
    (ho : ∀ (D : Type x) [CommRing D] [IsDomain D] [Algebra R D]
      [Algebra.EssFiniteType R D], ringKrullDim D ≤ 2 →
      IsOpen {q : PrimeSpectrum D | IsIntegrallyClosed (Localization.AtPrime q.asIdeal)}) :
    charts.{u,v,w,x} R := by
  intro A _ _ _ _ hd K _ _ _ L _ _ _ _ _
  have : IsNoetherianRing A := Algebra.EssFiniteType.isNoetherianRing R A
  obtain ⟨B,hB,hL⟩ := FiniteLocal.finiteModel A K L
  let : Algebra R B := ((algebraMap A B).comp (algebraMap R A)).toAlgebra
  have : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq' rfl
  have : Algebra.EssFiniteType R B := Algebra.EssFiniteType.comp R A B
  have hn : Module.Finite B (integralClosure B L) := by
    apply patch
    intro p
    let T := Localization.AtPrime p.asIdeal
    have : IsNoetherianRing T := Algebra.EssFiniteType.isNoetherianRing R T
    have := hl T (FractionRing T) (FractionRing T)
    obtain ⟨D,hD,hgen⟩ := localList p (FiniteLocal.finiteTensor B T L)
    let : Algebra R D := ((algebraMap B D).comp (algebraMap R B)).toAlgebra
    have : IsScalarTower R B D := IsScalarTower.of_algebraMap_eq' rfl
    have : Algebra.EssFiniteType R D := Algebra.EssFiniteType.comp R B D
    exact ⟨D,hD,hgen,ho D ((dim_le B D).trans ((dim_le A B).trans hd))⟩
  have : Module.Finite A (integralClosure B L) := Module.Finite.trans B _
  have he : integralClosure A L = (integralClosure B L).restrictScalars A := by
    ext z
    exact ⟨fun (hz : IsIntegral A z) => hz.tower_top (A := B),
      fun (hz : IsIntegral B z) => isIntegral_trans z hz⟩
  rw [he]
  exact ‹Module.Finite A (integralClosure B L)›

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

private theorem finite_of_iso {A B C : CommRingCat.{u}} (f : A ⟶ B) (e : B ≅ C)
    (h : (f ≫ e.hom).hom.Finite) : f.hom.Finite := by
  have hh : ((f ≫ e.hom) ≫ e.inv).hom.Finite :=
    e.symm.commRingCatIsoToRingEquiv.finite.comp h
  simpa using hh

set_option backward.isDefEq.respectTransparency false in
theorem schemeFiniteness (R : Type u) [CommRing R] (hc : charts.{u,u,u,u} R) :
    schemes R := by
  intro X _ s _ _ hd L _ _ _
  let ν := (extensionPoint X L).fromNormalization
  refine { toIsAffineHom := inferInstance, finite_app := fun U hU => ?_ }
  by_cases hu : Nonempty U
  · have d : ringKrullDim Γ(X,U) ≤ 2 := by
      rw [← topologicalKrullDim_eq_ringKrullDim]
      change topologicalKrullDim (Spec Γ(X,U)) ≤ 2
      exact hU.fromSpec.isOpenEmbedding.isInducing.topologicalKrullDim_le.trans hd
    let r : CommRingCat.of R ⟶ Γ(X,U) := (Scheme.ΓSpecIso (.of R)).inv ≫ s.appLE ⊤ U le_top
    let := r.hom.toAlgebra
    have : Algebra.FiniteType R Γ(X,U) := show r.hom.FiniteType from
      (s.finiteType_appLE (isAffineOpen_top _) hU le_top).comp
        (Scheme.ΓSpecIso (.of R)).symm.commRingCatIsoToRingEquiv.finite.finiteType
    let := functionField_isFractionRing_of_isAffineOpen X U hU
    let := ((algebraMap X.functionField L).comp (X.germToFunctionField U).hom).toAlgebra
    have : IsScalarTower Γ(X,U) X.functionField L := IsScalarTower.of_algebraMap_eq' rfl
    obtain ⟨e,he⟩ := Normalization.sections X L U hU
    apply finite_of_iso (ν.app U) e
    change ((extensionPoint X L).fromNormalization.app U ≫ e.hom).hom.Finite
    rw [he]
    exact RingHom.finite_algebraMap.mpr (hc Γ(X,U) d X.functionField L)
  · have hbot : U = ⊥ := eq_bot_iff.mpr fun x hx => (hu ⟨⟨x,hx⟩⟩).elim
    subst U
    have : Subsingleton Γ((extensionPoint X L).normalization, ν ⁻¹ᵁ ⊥) := by
      rw [Scheme.Hom.preimage_bot]
      infer_instance
    exact RingHom.Finite.of_surjective (ν.app ⊥).hom fun y => ⟨0, Subsingleton.elim _ _⟩

theorem fieldBase : Specs.GeoVolumeTwo.SURA05.fieldBase.{u,v,w,x} := by
  intro k _ _
  exact ⟨(FiniteLocal.fieldBase k).2,
    chartFiniteness k (FiniteLocal.fieldBase k).2 (fun D _ _ _ _ hd => NormalOpen.fieldBase k D hd),
    schemeFiniteness k (chartFiniteness k (FiniteLocal.fieldBase k).2 (fun D _ _ _ _ hd => NormalOpen.fieldBase k D hd))⟩

theorem seriesBase : Specs.GeoVolumeTwo.SURA05.seriesBase.{u,v,w,x} := by
  intro k _ _ R
  exact ⟨(FiniteLocal.seriesBase k).2,
    chartFiniteness R (FiniteLocal.seriesBase k).2 (fun D _ _ _ _ hd => NormalOpen.seriesBase k D hd),
    schemeFiniteness R (chartFiniteness R (FiniteLocal.seriesBase k).2 (fun D _ _ _ _ hd => NormalOpen.seriesBase k D hd))⟩

end GeoVolumeTwo.SURA05
