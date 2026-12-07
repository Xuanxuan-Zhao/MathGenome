import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.GenericFreenessStratification
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.AffineRelativeFlatLocus
import MathGenome.Internal.AlgebraCore.P103.Ch12.LocalFlatnessCriterion
import Mathlib.RingTheory.Flat.Tensor
import Mathlib.RingTheory.Localization.Algebra
import Mathlib.RingTheory.Localization.Finiteness
import Mathlib.RingTheory.Spectrum.Prime.ConstructibleSet
import Mathlib.RingTheory.Spectrum.Prime.Noetherian
import Mathlib.RingTheory.Support
import Mathlib.RingTheory.TensorProduct.Finite

namespace SchemeFoundations

open PrimeSpectrum SchemeFoundations.Specs TensorProduct Topology
open scoped TensorProduct

set_option linter.style.haveILetI false

noncomputable section

variable {A B M : Type*} [CommRing A] [CommRing B] [Algebra A B]
  [AddCommGroup M] [Module B M]

section LocalCriterion

open P103.BalancedTensor P103.Specs.Ch10.Comparison P103.Specs.Ch11.ExtTorDefinitions
open P103.Specs.Ch11.TorBalance P103.Specs.Ch02.FlatnessTests

/-- The residue-field criterion written in terms of the ideal multiplication map. -/
private theorem flat_of_residue_tensor_injective
    (R S N : Type*) [CommRing R] [CommRing S] [IsNoetherianRing R] [IsNoetherianRing S]
    [IsLocalRing R] [IsLocalRing S] [Algebra R S] [IsLocalHom (algebraMap R S)]
    [AddCommGroup N] [Module R N] [Module S N] [IsScalarTower R S N] [Module.Finite S N]
    (hm : Function.Injective ((IsLocalRing.maximalIdeal R).subtype.lTensor N)) :
    Module.Flat R N := by
  let m := IsLocalRing.maximalIdeal R
  letI := commRightModule R (R ⧸ m)
  letI := commRightModule R R
  letI := commRightModule R m
  letI : IsCentralScalar R R := ⟨fun _ _ => rfl⟩
  letI : IsCentralScalar R m := ⟨fun _ _ => rfl⟩
  let i := commRightLinear (K := R) m.subtype
  let p := commRightLinear (K := R) m.mkQ
  have hi : Function.Injective i := m.injective_subtype
  have he : Function.Exact i p := LinearMap.exact_subtype_mkQ m
  have hp : Function.Surjective p := m.mkQ_surjective
  let L := P103.Ch11.ExtTorDefinitions.resolutionFamily Rᵐᵒᵖ (ModuleCat.of Rᵐᵒᵖ m)
  let P := P103.Ch11.ExtTorDefinitions.resolutionFamily Rᵐᵒᵖ (ModuleCat.of Rᵐᵒᵖ (R ⧸ m))
  obtain ⟨⟨H⟩, _⟩ := P103.Ch11.TorExactSequences.first_sequence R m R (R ⧸ m)
    i p hi he hp L.val P.val L.property P.property N
  obtain ⟨δ, hδ, hδ', _⟩ := P103.Ch11.TorExactSequences.first_tensor_splice R m R (R ⧸ m)
    i p hi he hp L.val P.val L.property P.property N H
  have hinj : Function.Injective (tensorMap i (LinearMap.id : N →ₗ[R] N)) := by
    let e := TensorProduct.comm R m N
    let e' := TensorProduct.comm R R N
    have hc (z : Tensor R m N) :
        e' (commAddEquiv (tensorMap i LinearMap.id z)) =
          m.subtype.lTensor N (e (commAddEquiv z)) := by
      induction z using P103.BalancedTensor.induction_on with
      | h0 => simp
      | ht => rfl
      | ha _ _ hx hy => simp only [map_add, hx, hy]
    intro x y h
    apply commAddEquiv.injective
    apply e.injective
    apply hm
    rw [← hc, ← hc, h]
  have hR : RightFlat R R := by
    intro X Y _ _ _ _ f hf F hF
    let eX := (commAddEquiv (K := R) (A := R) (B := X)).trans (TensorProduct.lid R X).toAddEquiv
    let eY := (commAddEquiv (K := R) (A := R) (B := Y)).trans (TensorProduct.lid R Y).toAddEquiv
    have hF' : eY.toAddMonoidHom.comp F = f.toAddMonoidHom.comp eX.toAddMonoidHom := by
      apply P103.BalancedTensor.hom_ext
      intro r x
      change eY (F (tmul R r x)) = f (eX (tmul R r x))
      rw [hF]
      exact (f.map_smul r x).symm
    intro x y h
    apply eX.injective
    apply hf
    calc
      f (eX x) = eY (F x) := (DFunLike.congr_fun hF' x).symm
      _ = eY (F y) := congrArg eY h
      _ = f (eX y) := DFunLike.congr_fun hF' y
  letI : Subsingleton (TorWith H.middle N 1) :=
    P103.Ch11.VanishingAndFlatness.tor_right_flat R R N hR H.middle H.projective 0
  apply (P103.Ch12.LocalFlatnessCriterion.local_flatness_criterion R S N P.val P.property).mpr
  have hz (z : TorWith P.val N 1) : z = 0 := by
    have hd : δ z = 0 :=
      hinj (by rw [map_zero]; exact hδ'.apply_apply_eq_zero z)
    obtain ⟨x, hx⟩ := (hδ z).mp hd
    rw [← hx, Subsingleton.elim x 0, map_zero]
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

/-- The ideal tensor test lifts from one ideal to a larger one when the reduced
module is flat over the quotient. -/
private theorem ideal_tensor_injective_of_quotient_flat
    (R N : Type*) [CommRing R] [AddCommGroup N] [Module R N]
    (I J : Ideal R) (hIJ : I ≤ J)
    (hf : Module.Flat (R ⧸ I) ((R ⧸ I) ⊗[R] N))
    (hi : Function.Injective (I.subtype.lTensor N)) :
    Function.Injective (J.subtype.lTensor N) := by
  let C := R ⧸ I
  let K := J.map (Ideal.Quotient.mk I)
  let g : J →ₗ[R] K := Algebra.idealMap C J
  have hg : Function.Surjective g := by
    intro x
    obtain ⟨y, hy, hyx⟩ := (Ideal.mem_map_iff_of_surjective
      (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective).mp x.property
    exact ⟨⟨y, hy⟩, Subtype.ext hyx⟩
  have he : Function.Exact (Submodule.inclusion hIJ) g := by
    intro x
    change g x = 0 ↔ ∃ y : I, Submodule.inclusion hIJ y = x
    constructor
    · intro hx
      have hx' : Ideal.Quotient.mk I x.val = 0 := congrArg Subtype.val hx
      exact ⟨⟨x, Ideal.Quotient.eq_zero_iff_mem.mp hx'⟩, rfl⟩
    · rintro ⟨y, rfl⟩
      exact Subtype.ext (Ideal.Quotient.eq_zero_iff_mem.mpr y.property)
  let e := AlgebraTensorModule.cancelBaseChange R C C K N
  let e' := AlgebraTensorModule.cancelBaseChange R C C C N
  letI := hf
  have hk := Module.Flat.rTensor_preserves_injective_linearMap (M := (C ⊗[R] N))
    K.subtype K.injective_subtype
  have hc : e'.toLinearMap.restrictScalars R ∘ₗ
      (K.subtype.rTensor (C ⊗[R] N)).restrictScalars R ∘ₗ e.symm.toLinearMap.restrictScalars R =
      (K.subtype.restrictScalars R).rTensor N := by
    apply TensorProduct.ext'
    intro x y
    change e' ((K.subtype.rTensor (C ⊗[R] N)) (e.symm (x ⊗ₜ[R] y))) =
      (K.subtype x) ⊗ₜ[R] y
    rw [AlgebraTensorModule.cancelBaseChange_symm_tmul]
    change e' ((K.subtype x) ⊗ₜ[C] ((1 : C) ⊗ₜ[R] y)) = (K.subtype x) ⊗ₜ[R] y
    rw [AlgebraTensorModule.cancelBaseChange_tmul, one_smul]
  have hkinj : Function.Injective ((K.subtype.restrictScalars R).rTensor N) := by
    rw [← hc]
    exact e'.injective.comp (hk.comp e.symm.injective)
  have hcomp : (K.subtype.restrictScalars R).rTensor N ∘ₗ g.rTensor N =
      (I.mkQ.rTensor N).comp (J.subtype.rTensor N) := by
    apply TensorProduct.ext'
    intro x y
    rfl
  have hinj := (I.subtype.lTensor_inj_iff_rTensor_inj N).mp hi
  have hJ : Function.Injective (J.subtype.rTensor N) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    have hz' : g.rTensor N z = 0 := hkinj (by
      change ((K.subtype.restrictScalars R).rTensor N ∘ₗ g.rTensor N) z = _
      rw [hcomp, LinearMap.comp_apply, hz, map_zero, map_zero])
    obtain ⟨y, rfl⟩ := (rTensor_exact N he hg z).mp hz'
    have hy : I.subtype.rTensor N y = 0 := by
      have hh : J.subtype ∘ₗ Submodule.inclusion hIJ = I.subtype := rfl
      simpa only [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, hh] using hz
    rw [(injective_iff_map_eq_zero _).mp hinj _ hy, map_zero]
  exact (J.subtype.lTensor_inj_iff_rTensor_inj N).mpr hJ

end LocalCriterion

/-- Reindexing the denominators along an algebra map gives the same module
localization when the map and modules already carry the larger scalars. -/
private theorem isLocalizedModule_map_iff
    {R C X Y : Type*} [CommRing R] [CommRing C] [Algebra R C]
    [AddCommGroup X] [AddCommGroup Y] [Module R X] [Module C X]
    [Module R Y] [Module C Y] [IsScalarTower R C X] [IsScalarTower R C Y]
    (T : Submonoid R) (f : X →ₗ[C] Y) :
    IsLocalizedModule (T.map (algebraMap R C)) f ↔ IsLocalizedModule T (f.restrictScalars R) := by
  constructor
  · intro h
    constructor
    · intro t
      rw [Module.End.isUnit_iff]
      have hh := (Module.End.isUnit_iff _).mp
        (h.map_units ⟨algebraMap R C t, ⟨t, t.property, rfl⟩⟩)
      change Function.Bijective (fun y : Y => algebraMap R C (t : R) • y) at hh
      change Function.Bijective (fun y : Y => (t : R) • y)
      simpa only [IsScalarTower.algebraMap_smul] using hh
    · intro y
      obtain ⟨⟨x, t⟩, hx⟩ := h.surj y
      obtain ⟨r, hr, hrt⟩ := t.property
      refine ⟨⟨x, ⟨r, hr⟩⟩, ?_⟩
      simpa only [Submonoid.smul_def, LinearMap.restrictScalars_apply, ← hrt,
        IsScalarTower.algebraMap_smul] using hx
    · intro x y he
      obtain ⟨t, ht⟩ := h.exists_of_eq he
      obtain ⟨r, hr, hrt⟩ := t.property
      exact ⟨⟨r, hr⟩, by simpa only [Submonoid.smul_def, ← hrt,
        IsScalarTower.algebraMap_smul] using ht⟩
  · intro h
    constructor
    · rintro ⟨t, r, hr, rfl⟩
      rw [Module.End.isUnit_iff]
      have hh := (Module.End.isUnit_iff _).mp (h.map_units ⟨r, hr⟩)
      change Function.Bijective (fun y : Y => r • y) at hh
      change Function.Bijective (fun y : Y => algebraMap R C r • y)
      simpa only [IsScalarTower.algebraMap_smul] using hh
    · intro y
      obtain ⟨⟨x, t⟩, hx⟩ := h.surj y
      refine ⟨⟨x, ⟨algebraMap R C t, ⟨t, t.property, rfl⟩⟩⟩, ?_⟩
      simpa only [Submonoid.smul_def, IsScalarTower.algebraMap_smul,
        LinearMap.restrictScalars_apply] using hx
    · intro x y he
      obtain ⟨t, ht⟩ := h.exists_of_eq he
      exact ⟨⟨algebraMap R C t, ⟨t, t.property, rfl⟩⟩,
        by simpa only [Submonoid.smul_def, IsScalarTower.algebraMap_smul] using ht⟩

/-- Localization at a submonoid of the source ring preserves flatness over
the base even when the submonoid does not come from the base. -/
private theorem flat_of_isLocalizedModule_source
    {R C X Y : Type*} [CommRing R] [CommRing C] [Algebra R C]
    [AddCommGroup X] [AddCommGroup Y] [Module R X] [Module C X]
    [Module R Y] [Module C Y] [IsScalarTower R C X] [IsScalarTower R C Y]
    (T : Submonoid C) (f : X →ₗ[C] Y) [IsLocalizedModule T f] [Module.Flat R X] :
    Module.Flat R Y := by
  apply Module.Flat.iff_lTensor_injective'.mpr
  intro I
  have h := Module.Flat.lTensor_preserves_injective_linearMap (M := X) I.subtype I.injective_subtype
  have h' := IsLocalizedModule.map_injective T (AlgebraTensorModule.rTensor R (I : Type _) f)
    (AlgebraTensorModule.rTensor R R f) (AlgebraTensorModule.lTensor C X I.subtype) h
  rw [IsLocalizedModule.map_lTensor] at h'
  exact h'

/-- Base localization does not change an ideal tensor test on a module that
already carries the localized scalars. -/
private theorem localized_ideal_tensor_injective
    {R C N : Type*} [CommRing R] [CommRing C] [Algebra R C]
    [AddCommGroup N] [Module R N] [Module C N] [IsScalarTower R C N]
    (T : Submonoid R) [IsLocalization T C] (I : Ideal R)
    (h : Function.Injective (I.subtype.lTensor N)) :
    Function.Injective ((I.map (algebraMap R C)).subtype.lTensor N) := by
  let J := I.map (algebraMap R C)
  let f : I →ₗ[R] J := Algebra.idealMap C I
  have hb : IsBaseChange C f := IsLocalizedModule.isBaseChange T C f
  let e : N ⊗[C] J ≃ₗ[C] N ⊗[R] I :=
    (AlgebraTensorModule.congr (LinearEquiv.refl C N) hb.equiv.symm) ≪≫ₗ
      AlgebraTensorModule.cancelBaseChange R C C N I
  have he (x : N) (y : I) : e.symm (x ⊗ₜ[R] y) = x ⊗ₜ[C] f y := by
    simp [e]
  let mu := (TensorProduct.rid C N).toLinearMap.comp (J.subtype.lTensor N)
  let nu := (TensorProduct.rid R N).toLinearMap.comp (I.subtype.lTensor N)
  have hc : mu.restrictScalars R ∘ₗ e.symm.toLinearMap.restrictScalars R = nu := by
    apply TensorProduct.ext'
    intro x y
    change mu (e.symm (x ⊗ₜ[R] y)) = nu (x ⊗ₜ[R] y)
    rw [he]
    change algebraMap R C (y : R) • x = (y : R) • x
    exact IsScalarTower.algebraMap_smul C _ _
  have hnu : Function.Injective nu := (TensorProduct.rid R N).injective.comp h
  have hmu : Function.Injective mu := by
    intro x y hxy
    apply e.injective
    apply hnu
    rw [← hc]
    change mu (e.symm (e x)) = mu (e.symm (e y))
    simpa using hxy
  intro x y hxy
  exact hmu (congrArg (TensorProduct.rid C N) hxy)


section Restriction

variable {N : Type*} [AddCommGroup N] [Module A N] [Module B N] [IsScalarTower A B N]

/-- Multiplication by a base ideal, with the tensor product viewed as a source module. -/
private def idealAction (I : Ideal A) : N ⊗[A] I →ₗ[B] N :=
  (AlgebraTensorModule.rid A B N).toLinearMap.comp (AlgebraTensorModule.lTensor B N I.subtype)

private theorem idealAction_injective_iff (I : Ideal A) :
    Function.Injective (idealAction (B := B) (N := N) I) ↔ Function.Injective (I.subtype.lTensor N) := by
  change Function.Injective ((AlgebraTensorModule.rid A B N) ∘
    (AlgebraTensorModule.lTensor B N I.subtype)) ↔ _
  rw [(AlgebraTensorModule.rid A B N).injective.of_comp_iff]
  rfl

end Restriction

section

variable [Module A M] [IsScalarTower A B M]

private theorem relativeFlatAt_iff_base (q : PrimeSpectrum B) :
    relativeFlatAt (A := A) M q ↔ Module.Flat A (LocalizedModule q.asIdeal.primeCompl M) := by
  let p := q.asIdeal.under A
  let N := LocalizedModule q.asIdeal.primeCompl M
  letI := Localization.AtPrime.algebraOfLiesOver p q.asIdeal
  letI := Module.restrictScalars (Localization.AtPrime p) (Localization.AtPrime q.asIdeal) N
  letI := IsScalarTower.restrictScalars (Localization.AtPrime p) (Localization.AtPrime q.asIdeal) N
  letI : IsScalarTower A (Localization.AtPrime p) N :=
    IsScalarTower.of_algebraMap_smul fun r n => by
      change algebraMap (Localization.AtPrime p) (Localization.AtPrime q.asIdeal)
        (algebraMap A (Localization.AtPrime p) r) • n = r • n
      rw [← IsScalarTower.algebraMap_apply]
      exact IsScalarTower.algebraMap_smul (Localization.AtPrime q.asIdeal) r n
  exact Module.flat_iff_of_isLocalization (Localization.AtPrime p) p.primeCompl N

private theorem notMem_support_ker_iff (q : PrimeSpectrum B) (I : Ideal A) :
    q ∉ Module.support B (LinearMap.ker (idealAction (B := B) (N := M) I)) ↔
      Function.Injective (I.subtype.lTensor (LocalizedModule q.asIdeal.primeCompl M)) := by
  let S := q.asIdeal.primeCompl
  let N := LocalizedModule S M
  let g := LocalizedModule.mkLinearMap S M
  let t := AlgebraTensorModule.rTensor A I g
  have hm : IsLocalizedModule.map S t g (idealAction (B := B) (N := M) I) =
      idealAction (B := B) (N := N) I := by
    apply IsLocalizedModule.linearMap_ext S t g
    rw [IsLocalizedModule.map_comp]
    ext m i
    simp [t, idealAction, AlgebraTensorModule.rid_tmul, ← LinearMap.map_smul_of_tower]
  rw [Module.notMem_support_iff, ← idealAction_injective_iff (B := B), ← hm]
  let k := LinearMap.toKerIsLocalized S t g (idealAction (B := B) (N := M) I)
  letI : IsLocalizedModule S k := LinearMap.toKerLocalized_isLocalizedModule (Localization S) _ _ _ _
  let e := IsLocalizedModule.iso S k
  rw [← LinearMap.ker_eq_bot, ← Submodule.subsingleton_iff_eq_bot]
  exact ⟨fun _ => e.symm.injective.subsingleton, fun _ => e.injective.subsingleton⟩

private theorem relativeFlatAt_iff_support (q : PrimeSpectrum B) :
    relativeFlatAt (A := A) M q ↔
      ∀ I : Ideal A, q ∉ Module.support B (LinearMap.ker (idealAction (B := B) (N := M) I)) := by
  rw [relativeFlatAt_iff_base, Module.Flat.iff_lTensor_injective']
  exact forall_congr' (fun I => (notMem_support_ker_iff q I).symm)

private theorem stableUnderGeneralization_relativeFlatAt :
    StableUnderGeneralization {q : PrimeSpectrum B | relativeFlatAt (A := A) M q} := by
  intro p q hpq hq
  rw [← le_iff_specializes] at hpq
  exact (relativeFlatAt_iff_support q).mpr fun I hq' =>
    (relativeFlatAt_iff_support p).mp hq I (Module.mem_support_mono hpq hq')

variable [IsNoetherianRing A] [Algebra.FiniteType A B] [Module.Finite B M]

private theorem isClosed_idealAction_support (I : Ideal A) :
    IsClosed (Module.support B (LinearMap.ker (idealAction (B := B) (N := M) I))) := by
  letI : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing A B
  letI := P103.Ch12.LocalFlatnessCriterion.tensor_finite A B M I
  rw [Module.support_eq_zeroLocus]
  exact isClosed_zeroLocus _

omit [IsNoetherianRing A] [Algebra.FiniteType A B] [Module.Finite B M] in
/-- The stratum module localized at a point over the principal open is flat
over the quotient base. The displayed tensor represents reduction modulo the
base ideal after source localization. -/
private theorem quotient_flatAt_of_freeOnStratum (I : Ideal A) (a : A)
    (hfree : freeOnPrincipalStratum B M I a) (q : PrimeSpectrum B)
    (ha : algebraMap A B a ∉ q.asIdeal) :
    Module.Flat (A ⧸ I) ((A ⧸ I) ⊗[A] LocalizedModule q.asIdeal.primeCompl M) := by
  let R := A ⧸ I
  let J := I.map (algebraMap A B)
  let C := B ⧸ J
  let Q := stratumModule B M I
  letI : Algebra R C := Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map
  letI : IsScalarTower A R C := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower B C Q := (Module.isTorsionBySet_quotient_ideal_smul M J).isScalarTower
  letI : Module R Q := Module.restrictScalars R C Q
  letI : IsScalarTower R C Q := IsScalarTower.restrictScalars R C Q
  let T := q.asIdeal.primeCompl
  let U := T.map (algebraMap B C)
  let V := (Submonoid.powers (Ideal.Quotient.mk I a)).map (algebraMap R C)
  let P := LocalizedModule U Q
  let D := LocalizedModule V Q
  let fa := LocalizedModule.mkLinearMap V Q
  let fq := LocalizedModule.mkLinearMap U Q
  have hVU : V ≤ U := by
    dsimp only [V, U]
    rw [Submonoid.map_powers, Submonoid.powers_le]
    exact ⟨algebraMap A B a, ha, rfl⟩
  letI : IsLocalizedModule (Submonoid.powers (Ideal.Quotient.mk I a)) (fa.restrictScalars R) :=
    (isLocalizedModule_map_iff _ fa).mp (inferInstanceAs (IsLocalizedModule V fa))
  let ea := IsLocalizedModule.iso (Submonoid.powers (Ideal.Quotient.mk I a)) (fa.restrictScalars R)
  have hfree' : Module.Free (Localization.Away (Ideal.Quotient.mk I a))
      (LocalizedModule (Submonoid.powers (Ideal.Quotient.mk I a)) Q) := hfree
  letI := hfree'
  letI : Module.Flat R (LocalizedModule (Submonoid.powers (Ideal.Quotient.mk I a)) Q) :=
    Module.Flat.trans R (Localization.Away (Ideal.Quotient.mk I a)) _
  letI : Module.Flat R D := Module.Flat.of_linearEquiv ea.symm
  let l : D →ₗ[C] P := LocalizedModule.liftOfLE V U hVU
  letI : IsLocalizedModule U l := inferInstanceAs (IsLocalizedModule U
    (IsLocalizedModule.liftOfLE V U hVU (LocalizedModule.mkLinearMap V Q)
      (LocalizedModule.mkLinearMap U Q)))
  letI : Module.Flat R P := flat_of_isLocalizedModule_source (R := R) U l
  let N := LocalizedModule T M
  let g := LocalizedModule.mkLinearMap T M
  let e₀ : Q ≃ₗ[A] M ⊗[A] R :=
    (Submodule.Quotient.restrictScalarsEquiv A (J • (⊤ : Submodule B M))).symm ≪≫ₗ
      Submodule.quotEquivOfEq _ _ (by
        rw [Submodule.restrictScalars_map_smul_eq, Submodule.restrictScalars_top]) ≪≫ₗ
      (TensorProduct.tensorQuotEquivQuotSMul M I).symm
  let e₁ : Q ≃ₗ[B] M ⊗[A] R :=
    { e₀.toAddEquiv with
      map_smul' := by
        intro b x
        obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        change (b • m) ⊗ₜ[A] (1 : R) = b • (m ⊗ₜ[A] (1 : R))
        rw [TensorProduct.smul_tmul'] }
  let h := (AlgebraTensorModule.rTensor A R g).comp e₁.toLinearMap
  letI : IsLocalizedModule T h := by
    exact IsLocalizedModule.of_linearEquiv_right T (AlgebraTensorModule.rTensor A R g) e₁
  letI : IsLocalizedModule T (fq.restrictScalars B) :=
    (isLocalizedModule_map_iff _ fq).mp (inferInstanceAs (IsLocalizedModule U fq))
  let e := (IsLocalizedModule.iso T h).symm ≪≫ₗ IsLocalizedModule.iso T (fq.restrictScalars B)
  let eR : (R ⊗[A] N) ≃ₗ[R] P :=
    (TensorProduct.comm A R N ≪≫ₗ e.restrictScalars A).extendScalarsOfSurjective
      (R := A) (S := R) Ideal.Quotient.mk_surjective
  exact Module.Flat.of_linearEquiv eR

private theorem flatAt_of_freeOnStratum (I : Ideal A) (a : A)
    (hfree : freeOnPrincipalStratum B M I a) (q : PrimeSpectrum B)
    (hq : comap (algebraMap A B) q ∈ principalStratum I a)
    (hinj : Function.Injective (I.subtype.lTensor (LocalizedModule q.asIdeal.primeCompl M))) :
    relativeFlatAt (A := A) M q := by
  have hpI : I ≤ q.asIdeal.under A := (mem_zeroLocus _ _).mp hq.1
  have ha : algebraMap A B a ∉ q.asIdeal := hq.2
  let p := q.asIdeal.under A
  let R := Localization.AtPrime p
  let S := Localization.AtPrime q.asIdeal
  let N := LocalizedModule q.asIdeal.primeCompl M
  letI := Localization.AtPrime.algebraOfLiesOver p q.asIdeal
  letI := Module.restrictScalars R S N
  letI := IsScalarTower.restrictScalars R S N
  letI : IsScalarTower A R N :=
    IsScalarTower.of_algebraMap_smul fun r n => by
      change algebraMap R S (algebraMap A R r) • n = r • n
      rw [← IsScalarTower.algebraMap_apply]
      exact IsScalarTower.algebraMap_smul S r n
  letI : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing A B
  letI : IsNoetherianRing R := IsLocalization.isNoetherianRing p.primeCompl R inferInstance
  letI : IsNoetherianRing S := IsLocalization.isNoetherianRing q.asIdeal.primeCompl S inferInstance
  letI : IsLocalHom (algebraMap R S) := Localization.isLocalHom_localRingHom p q.asIdeal
    (algebraMap A B) rfl
  have hf := quotient_flatAt_of_freeOnStratum I a hfree q ha
  have hp := ideal_tensor_injective_of_quotient_flat A N I p hpI hf hinj
  have hm := localized_ideal_tensor_injective (C := R) p.primeCompl p hp
  rw [Localization.AtPrime.map_eq_maximalIdeal] at hm
  exact flat_of_residue_tensor_injective R S N hm

/-- The affine relative flat locus of a finite module is open. -/
theorem localFlatLocusAffine : Specs.localFlatLocusAffine := by
  intro A B M _ _ _ _ _ _ _ _
  letI : Module A M := Module.restrictScalars A B M
  letI : IsScalarTower A B M := IsScalarTower.restrictScalars A B M
  apply isOpen_of_stableUnderGeneralization_of_isConstructible stableUnderGeneralization_relativeFlatAt
  letI : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing A B
  obtain ⟨n, I, a, hfree, _, hcover⟩ := localFlatStratification A B M
  let piece (i : Fin n) :=
    comap (algebraMap A B) ⁻¹' principalStratum (I i) (a i) \
      Module.support B (LinearMap.ker (idealAction (B := B) (N := M) (I i)))
  have heq : {q : PrimeSpectrum B | relativeFlatAt (A := A) M q} = ⋃ i, piece i := by
    ext q
    rw [Set.mem_iUnion]
    constructor
    · intro hq
      have : comap (algebraMap A B) q ∈ ⋃ i, principalStratum (I i) (a i) :=
        hcover ▸ Set.mem_univ _
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp this
      exact ⟨i, hi, (relativeFlatAt_iff_support q).mp hq (I i)⟩
    · rintro ⟨i, hi, hs⟩
      exact flatAt_of_freeOnStratum _ _ (hfree i).2.2 _ hi
        ((notMem_support_ker_iff _ _).mp hs)
  rw [heq]
  rw [← Set.biUnion_univ]
  refine IsConstructible.biUnion Set.finite_univ fun i _ => ?_
  have openConstructible {U : Set (PrimeSpectrum B)} (h : IsOpen U) : IsConstructible U :=
    (TopologicalSpace.NoetherianSpace.isCompact U).isConstructible h
  apply IsConstructible.sdiff _ (IsConstructible.of_compl (openConstructible
    (isClosed_idealAction_support (B := B) (M := M) (I i)).isOpen_compl))
  simp only [principalStratum, Set.preimage_inter]
  exact (IsConstructible.of_compl
    (openConstructible ((isClosed_zeroLocus _).preimage (continuous_comap _)).isOpen_compl)).inter
    (openConstructible ((basicOpen _).isOpen.preimage (continuous_comap _)))

end

end

end SchemeFoundations
