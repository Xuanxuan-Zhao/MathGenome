import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.GenericFibreDimensionBound
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ModelDimension
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Regular
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.Algebraic.Integral

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped nonZeroDivisors
universe u v
namespace GeoVolumeTwo.ModelDimension

private theorem seriesDim (R : Type u) [CommRing R] [NoZeroDivisors R]
    [IsNoetherianRing R] [IsLocalRing R] :
    ringKrullDim (PowerSeries R) = ringKrullDim R + 1 := by
  have hx : (PowerSeries.X : PowerSeries R) ∈ IsLocalRing.maximalIdeal _ := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, PowerSeries.isUnit_iff_constantCoeff]
    simp
  have hk : Ideal.span {(PowerSeries.X : PowerSeries R)} =
      RingHom.ker PowerSeries.constantCoeff := by
    ext
    rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, RingHom.mem_ker]
  rw [← ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero PowerSeries.X_ne_zero) hx, hk,
    ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective
      (PowerSeries.constantCoeff_surj (R := R)))]

theorem powerSeries : Specs.GeoVolumeTwo.ModelDimension.powerSeries.{u} := by
  intro k _
  rw [ringKrullDim_eq_of_ringEquiv (MvPowerSeries.finSuccEquiv k 1).toRingEquiv,
    seriesDim, ringKrullDim_eq_of_ringEquiv (MvPowerSeries.finSuccEquiv k 0).toRingEquiv,
    seriesDim, ringKrullDim_eq_of_ringEquiv (MvPowerSeries.isEmptyEquiv (Fin 0) k).toRingEquiv,
    ringKrullDim_eq_zero_of_field]
  norm_num

theorem localization : Specs.GeoVolumeTwo.ModelDimension.localization.{u,v} := by
  intro A _ M B _ _ _
  apply (ringKrullDim_le_iff_height_le _).mpr
  intro p hp
  rw [← IsLocalization.height_under M p]
  exact Ideal.height_le_ringKrullDim_of_ne_top Ideal.IsPrime.ne_top'

private theorem adjoinDim {A : Type u} [CommRing A] [IsDomain A] [IsNoetherianRing A]
    {B : Type v} [CommRing B] [IsDomain B] [Algebra A B]
    [FaithfulSMul A B] [Algebra.IsAlgebraic A B] (s : Finset B) :
    ringKrullDim (Algebra.adjoin A (s : Set B)) ≤ ringKrullDim A := by
  classical
  have inj := FaithfulSMul.algebraMap_injective A B
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.coe_empty, Algebra.adjoin_empty,
      ringKrullDim_eq_of_ringEquiv (Algebra.botEquivOfInjective inj).toRingEquiv]
  | @insert x s _ ih =>
    let C := Algebra.adjoin A (s : Set B)
    have ft : Algebra.FiniteType A C := Algebra.FiniteType.adjoin_of_finite s.finite_toSet
    have : IsNoetherianRing C := Algebra.FiniteType.isNoetherianRing A C
    have ic : Function.Injective (algebraMap A C) :=
      fun a b e => inj (congrArg Subtype.val e)
    obtain ⟨p, hp, he⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := A) x).extendScalars ic
    let f : Polynomial C →ₐ[C] B := Polynomial.aeval x
    rw [Finset.coe_insert, Set.insert_eq, Set.union_comm, Algebra.adjoin_union_eq_adjoin_adjoin,
      Algebra.adjoin_singleton_eq_range_aeval]
    change ringKrullDim f.range ≤ ringKrullDim A
    refine le_trans ?_ ih
    change ringKrullDim f.range ≤ ringKrullDim C
    apply ENat.WithBot.add_le_add_one_right_iff.mp
    rw [← Polynomial.ringKrullDim_of_isNoetherianRing (R := C)]
    exact ringKrullDim_succ_le_of_surjective f.rangeRestrict.toRingHom
      f.rangeRestrict_surjective (mem_nonZeroDivisors_of_ne_zero hp) (Subtype.ext he)

theorem chart : Specs.GeoVolumeTwo.ModelDimension.chart.{u,v} := by
  intro A _ _ _ B _ _ _ _ ft _ h
  obtain ⟨s, hs⟩ := ft.out
  have d := adjoinDim (A := A) s
  rw [hs, ringKrullDim_eq_of_ringEquiv (Subalgebra.topEquiv (R := A) (A := B)).toRingEquiv] at d
  exact d.trans h

private theorem affineDim {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U) :
    topologicalKrullDim U = ringKrullDim Γ(X, U) := by
  rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  exact IsHomeomorph.topologicalKrullDim_eq _ hU.isoSpec.hom.homeomorph.isHomeomorph

private theorem chartBound {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    [IsLocallyNoetherian Y] (f : X ⟶ Y) [LocallyOfFiniteType f]
    (hd : topologicalKrullDim Y ≤ 2) (hg : f (genericPoint X) = genericPoint Y)
    {V : Y.Opens} (hV : IsAffineOpen V) {U : X.Opens} (hU : IsAffineOpen U)
    [Nonempty U] (i : U ≤ f ⁻¹ᵁ V) :
    letI := (f.stalkMap (genericPoint X)).hom.toAlgebra
    Algebra.IsAlgebraic (Y.presheaf.stalk (f (genericPoint X))) X.functionField →
    topologicalKrullDim U ≤ 2 := by
  let η := genericPoint X
  have hu : η ∈ U := ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr
    (by simpa using (inferInstance : Nonempty U))
  have hv : f η ∈ V := i hu
  have : Nonempty V := ⟨⟨f η, hv⟩⟩
  let S := Y.presheaf.stalk (f η)
  let := (f.stalkMap η).hom.toAlgebra
  intro ha
  let := Y.presheaf.algebra_section_stalk (U := V) ⟨f η, hv⟩
  let := (f.appLE V U i).hom.toAlgebra
  let : Algebra Γ(Y, V) X.functionField :=
    (Y.presheaf.germ V (f η) hv ≫ f.stalkMap η).hom.toAlgebra
  have : IsScalarTower Γ(Y, V) S X.functionField :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower Γ(Y, V) Γ(X, U) X.functionField := by
    apply IsScalarTower.of_algebraMap_eq'
    apply congrArg CommRingCat.Hom.hom
    change Y.presheaf.germ V (f η) hv ≫ f.stalkMap η =
      f.appLE V U i ≫ X.presheaf.germ U η hu
    simp only [Scheme.Hom.germ_stalkMap, Scheme.Hom.appLE, Category.assoc,
      TopCat.Presheaf.germ_res']
  have loc := hV.isLocalization_stalk ⟨f η, hv⟩
  have : Algebra.IsAlgebraic Γ(Y, V) S :=
    IsLocalization.isAlgebraic S (hV.primeIdealOf ⟨f η, hv⟩).asIdeal.primeCompl
  have : Algebra.IsAlgebraic Γ(Y, V) X.functionField :=
    Algebra.IsAlgebraic.trans Γ(Y, V) S X.functionField
  have : Algebra.IsAlgebraic Γ(Y, V) Γ(X, U) :=
    Algebra.IsAlgebraic.tower_bot_of_injective (A := X.functionField)
      (X.germToFunctionField_injective U)
  have hs : IsSimpleRing S := by
    change IsSimpleRing (Y.presheaf.stalk (f (genericPoint X)))
    rw [hg]
    exact inferInstanceAs (IsSimpleRing Y.functionField)
  have inj : Function.Injective (algebraMap Γ(Y, V) X.functionField) :=
    (algebraMap S X.functionField).injective.comp (germ_injective_of_isIntegral Y _ hv)
  have : FaithfulSMul Γ(Y, V) Γ(X, U) := by
    apply (faithfulSMul_iff_algebraMap_injective _ _).mpr
    rw [IsScalarTower.algebraMap_eq Γ(Y, V) Γ(X, U) X.functionField] at inj
    exact Function.Injective.of_comp inj
  have : IsNoetherianRing Γ(Y, V) := IsLocallyNoetherian.component_noetherian ⟨V,hV⟩
  have : Algebra.FiniteType Γ(Y, V) Γ(X, U) := f.finiteType_appLE hV hU i
  rw [affineDim hU]
  apply chart Γ(Y, V) Γ(X, U)
  rw [← affineDim hV]
  exact (topologicalKrullDim_subspace_le Y V).trans hd

open private dimension_le_of_open_cover from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.GenericFibreDimensionBound

theorem model : Specs.GeoVolumeTwo.ModelDimension.model.{u} := by
  intro X Y _ _ _ f _ hd hg
  let := (f.stalkMap (genericPoint X)).hom.toAlgebra
  intro ha
  have cover (x : X) : ∃ U : X.Opens, x ∈ U ∧ topologicalKrullDim U ≤ 2 := by
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, _⟩ :=
      Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f x)) isOpen_univ
    obtain ⟨_, ⟨U, hU, rfl⟩, hxU, i⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (a := x) hxV (f ⁻¹ᵁ V).isOpen
    have : Nonempty U := ⟨⟨x, hxU⟩⟩
    exact ⟨U, hxU, chartBound f hd hg hV hU i ha⟩
  choose U hx hdim using cover
  exact dimension_le_of_open_cover (V := fun x => ↥(U x))
    (fun _ => Subtype.val) (fun x => (U x).isOpenEmbedding')
    (fun x => ⟨x, ⟨x, hx x⟩, rfl⟩) hdim

theorem birational : Specs.GeoVolumeTwo.ModelDimension.birational.{u} := by
  intro X Y _ _ _ f _ hd hg hb
  let := (f.stalkMap (genericPoint X)).hom.toAlgebra
  apply model f hd hg
  constructor
  intro x
  obtain ⟨y, rfl⟩ := hb.surjective x
  exact isAlgebraic_algebraMap (A := X.functionField) y

end GeoVolumeTwo.ModelDimension

open GeoVolumeTwo.ModelDimension
/-- Specialization to the power series surface with finite generic extension. -/
private theorem GeoVolumeTwo.ModelDimension.finiteGenericPowerSeries (k : Type u) [Field k] (X : Scheme.{u}) [IsIntegral X]
    (f : X ⟶ Spec (.of (MvPowerSeries (Fin 2) k))) [LocallyOfFiniteType f] :
    let Y := Spec (.of (MvPowerSeries (Fin 2) k))
    letI : IsDomain (MvPowerSeries (Fin 2) k) := NoZeroDivisors.to_isDomain _
    f (genericPoint X) = genericPoint Y →
    letI := (f.stalkMap (genericPoint X)).hom.toAlgebra
    Module.Finite (Y.presheaf.stalk (f (genericPoint X))) X.functionField →
    topologicalKrullDim X ≤ 2 := by
  let : IsDomain (MvPowerSeries (Fin 2) k) := NoZeroDivisors.to_isDomain _
  intro Y hg
  let := (f.stalkMap (genericPoint X)).hom.toAlgebra
  intro hfin
  refine model f ?_ hg ?_
  · exact (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _).le.trans (powerSeries k)
  · exact Algebra.IsIntegral.isAlgebraic
