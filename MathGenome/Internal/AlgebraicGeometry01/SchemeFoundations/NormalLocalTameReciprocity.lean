import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.NormalLocalTameReciprocity
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.PeriodicLengthEuler
import Batteries.Tactic.OpenPrivate
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.LinearAlgebra.Quotient.Pi
import Mathlib.Data.ENat.BigOperators

namespace SchemeFoundations.NormalLocalTameReciprocity

open scoped nonZeroDivisors Pointwise
open WithZero
open Specs.SchemeFoundations.CartierRestrictionOfCycles (intLength mulMap MulCoker mulEuler)
open SchemeFoundations.PeriodicLengthEuler (Differentials)
open private finiteLength_of_support_subset_closedPoint localizedLength
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierRestrictionOfCycles

universe u v

private theorem fractionOrder_eq_iff {A : Type u} [CommRing A] [IsDomain A]
    [IsNoetherianRing A] [Ring.KrullDimLE 1 A] {L : Type v} [Field L] [Algebra A L]
    [IsFractionRing A L] (a : Lˣ) (n : ℤ) :
    fractionOrder A a = n ↔ Ring.ordFrac A (a : L) = Multiplicative.ofAdd n := by
  rw [fractionOrder, unzeroD_eq_unzero (map_ne_zero _ |>.mpr a.ne_zero)]
  exact WithZero.toAdd_unzero_eq_iff _ _

/-- The length-defined order is additive on products of nonzero fractions. -/
noncomputable def fractionOrderHom (A : Type u) [CommRing A] [IsDomain A]
    [IsNoetherianRing A] [Ring.KrullDimLE 1 A] {L : Type v} [Field L] [Algebra A L]
    [IsFractionRing A L] : Lˣ →* Multiplicative ℤ where
  toFun a := Multiplicative.ofAdd (fractionOrder A a)
  map_one' := (fractionOrder_eq_iff (A := A) 1 0).mpr (map_one _)
  map_mul' a b := by
    change fractionOrder A (a * b) = fractionOrder A a + fractionOrder A b
    rw [fractionOrder_eq_iff, Units.val_mul, map_mul,
      (fractionOrder_eq_iff a _).mp rfl, (fractionOrder_eq_iff b _).mp rfl]
    rfl

private theorem fractionOrder_algebraMap {A : Type u} [CommRing A] [IsDomain A]
    [IsNoetherianRing A] [Ring.KrullDimLE 1 A] {L : Type v} [Field L] [Algebra A L]
    [IsFractionRing A L] (x : A) (hx : x ≠ 0) (w : Lˣ) (hw : (w : L) = algebraMap A L x) :
    fractionOrder A w = (Ring.ord A x).toNat := by
  have hn := mem_nonZeroDivisors_iff_ne_zero.mpr hx
  rw [fractionOrder_eq_iff, hw, Ring.ordFrac_eq_ord _ hx]
  exact Ring.ordMonoidWithZeroHom_eq_coe A hn (ENat.natCast_toNat (Ring.ord_ne_top hn)).symm

variable {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R]
variable {K : Type v} [Field K] [Algebra R K] [IsFractionRing R K]

attribute [local instance] localAlgebra localFractionRing localDimLE

private theorem localDVR [IsIntegrallyClosed R] (p : HeightOnePrime R) :
    IsDiscreteValuationRing (Localization.AtPrime p.ideal) := by
  let A := Localization.AtPrime p.ideal
  have hd : ringKrullDim A = 1 := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height p.ideal, p.2]
    rfl
  let : IsIntegrallyClosed A := isIntegrallyClosed_of_isLocalization A p.ideal.primeCompl p.ideal.primeCompl_le_nonZeroDivisors
  let : Ring.DimensionLEOne A :=
    ⟨fun hP hP' ↦ Ring.krullDimLE_one_iff_of_noZeroDivisors.mp inferInstance _ hP hP'⟩
  let : IsDedekindRing A := ⟨⟩
  have hfield : ¬ IsField A := fun h ↦ zero_ne_one ((ringKrullDim_eq_zero_of_isField h).symm.trans hd)
  exact ((IsDiscreteValuationRing.TFAE A hfield).out 3 1).mp (inferInstance : IsDedekindDomain A)

omit [IsNoetherianRing R] in
private theorem localMap_injective (p : HeightOnePrime R) :
    Function.Injective (localMap (K := K) p) :=
  IsFractionRing.injective (Localization.AtPrime p.ideal) K

omit [IsNoetherianRing R] in
private theorem localUnits_injective (p : HeightOnePrime R) :
    Function.Injective (Units.map (localMap (K := K) p).toMonoidHom) :=
  Units.map_injective (localMap_injective p)

private noncomputable abbrev valuationHom (p : HeightOnePrime R) : Kˣ →* Multiplicative ℤ :=
  fractionOrderHom (Localization.AtPrime p.ideal)

private noncomputable abbrev residueHom (p : HeightOnePrime R) (hR : ringKrullDim R = 2) :
    p.ideal.ResidueFieldˣ →* Multiplicative ℤ :=
  letI := quotientDimLE p hR
  fractionOrderHom (R ⧸ p.ideal)

theorem liftExists : liftExistsType.{u,v} := by
  intro R _ _ _ _ _ _ K _ _ _ a b p
  have : IsDiscreteValuationRing (Localization.AtPrime p.ideal) := localDVR p
  have hzero : valuationOrder p (tameRatio p a b) = 0 := by
    have h := (valuationHom p).map_mul (a ^ valuationOrder p b) (b ^ (-valuationOrder p a))
    rw [map_zpow, map_zpow] at h
    change valuationOrder p (tameRatio p a b) =
      valuationOrder p b * valuationOrder p a + -valuationOrder p a * valuationOrder p b at h
    rw [h]
    ring
  have hmem : (tameRatio p a b : K) ∈ MonoidHom.mker
      (Ring.ordFrac (Localization.AtPrime p.ideal)) := by
    exact (fractionOrder_eq_iff (tameRatio p a b) 0).mp hzero
  rw [Ring.mker_ordFrac_eq_isUnitSubmonoid] at hmem
  obtain ⟨x, hx, he⟩ := hmem
  change IsUnit x at hx
  have he' : Units.map (localMap (K := K) p) hx.unit = tameRatio p a b := by
    apply Units.ext
    change localMap p (↑hx.unit) = _
    rwa [hx.unit_spec]
  exact ⟨hx.unit, he', fun y hy ↦ localUnits_injective p (hy.trans he'.symm)⟩

private noncomputable def tameUnit [IsLocalRing R] [IsIntegrallyClosed R]
    (hR : ringKrullDim R = 2) (p : HeightOnePrime R) (a b : Kˣ) :
    (Localization.AtPrime p.ideal)ˣ :=
  Classical.choose (liftExists hR a b p).exists

private theorem tameUnit_spec [IsLocalRing R] [IsIntegrallyClosed R]
    (hR : ringKrullDim R = 2) (p : HeightOnePrime R) (a b : Kˣ) :
    Units.map (localMap (K := K) p) (tameUnit hR p a b) = tameRatio p a b :=
  Classical.choose_spec (liftExists hR a b p).exists

private theorem tameRatio_mul_left (p : HeightOnePrime R) (a a' b : Kˣ) :
    tameRatio p (a * a') b = tameRatio p a b * tameRatio p a' b := by
  have h : valuationOrder p (a * a') = valuationOrder p a + valuationOrder p a' :=
    (valuationHom p).map_mul a a'
  simp only [tameRatio, h, neg_add, mul_zpow, zpow_add]
  ac_rfl

private theorem tameRatio_mul_right (p : HeightOnePrime R) (a b b' : Kˣ) :
    tameRatio p a (b * b') = tameRatio p a b * tameRatio p a b' := by
  have h : valuationOrder p (b * b') = valuationOrder p b + valuationOrder p b' :=
    (valuationHom p).map_mul b b'
  simp only [tameRatio, h, mul_zpow, zpow_add]
  exact mul_mul_mul_comm _ _ _ _


section PrincipalQuotient

variable {M : Type u} [AddCommGroup M] [Module R M]

private def scalarComplex (a b : R) (h : ∀ m : M, (a * b) • m = 0) :
    Differentials R M M where
  f := mulMap M a
  g := mulMap M b
  fg := LinearMap.ext fun m ↦ by
    change a • b • m = 0
    rw [← mul_smul, h]
  gf := LinearMap.ext fun m ↦ by
    change b • a • m = 0
    rw [← mul_smul, mul_comm, h]

private theorem scalarComplex_commutes {N : Type u} [AddCommGroup N] [Module R N]
    (a b : R) (hM : ∀ m : M, (a * b) • m = 0) (hN : ∀ n : N, (a * b) • n = 0)
    (i : M →ₗ[R] N) : (scalarComplex a b hM).Commutes (scalarComplex a b hN) i i :=
  ⟨LinearMap.ext (i.map_smul a), LinearMap.ext (i.map_smul b)⟩

private abbrev principalQuotient (c : R) := R ⧸ Ideal.span ({c} : Set R)

private theorem principalQuotient_annihilated (c : R) (x : principalQuotient c) :
    c • x = 0 := by
  change Ideal.Quotient.mk _ c * x = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self c), zero_mul]

private theorem principalQuotient_exact (a b : R) (ha : a ≠ 0) :
    Function.Exact (mulMap (principalQuotient (a * b)) b)
      (mulMap (principalQuotient (a * b)) a) := by
  intro x
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  constructor
  · intro hx
    change a • Ideal.Quotient.mk (Ideal.span {a * b}) x = 0 at hx
    rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq] at hx
    have hm : a * x ∈ Ideal.span ({a * b} : Set R) :=
      Ideal.Quotient.eq_zero_iff_mem.mp (by simpa only [map_mul] using hx)
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hm
    have h : x = b * c := mul_left_cancel₀ ha (by simpa [mul_assoc] using hc)
    refine ⟨Ideal.Quotient.mk _ c, ?_⟩
    change b • Ideal.Quotient.mk (Ideal.span {a * b}) c = _
    rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul, ← h]
  · rintro ⟨y, hy⟩
    rw [← hy]
    change a • b • y = 0
    rw [← mul_smul, principalQuotient_annihilated]

private theorem principalComplex_euler (a b : R) (ha : a ≠ 0) (hb : b ≠ 0) :
    let D := scalarComplex a b (principalQuotient_annihilated (a * b))
    D.FiniteHomology ∧ D.euler = 0 := by
  intro D
  apply PeriodicLengthEuler.ofExact D (principalQuotient_exact a b ha)
  change Function.Exact (mulMap (principalQuotient (a * b)) a)
    (mulMap (principalQuotient (a * b)) b)
  rw [mul_comm a b]
  exact principalQuotient_exact b a hb

end PrincipalQuotient

section LocalizedQuotient

private abbrev branchAmbient (c : R) (p : HeightOnePrime R) :=
  Localization.AtPrime p.ideal ⧸
    (Ideal.span ({c} : Set R)).localized' (Localization.AtPrime p.ideal) p.ideal.primeCompl
      (Algebra.linearMap R (Localization.AtPrime p.ideal))

private noncomputable abbrev toBranch (c : R) (p : HeightOnePrime R) :
    principalQuotient c →ₗ[R] branchAmbient c p :=
  (Ideal.span ({c} : Set R)).toLocalizedQuotient' (Localization.AtPrime p.ideal)
    p.ideal.primeCompl (Algebra.linearMap R (Localization.AtPrime p.ideal))

private noncomputable abbrev branch (c : R) (p : HeightOnePrime R) : Type u :=
  (toBranch c p).range

private theorem branch_annihilated (c : R) (p : HeightOnePrime R) (x : branch c p) :
    c • x = 0 := by
  obtain ⟨y, hy⟩ := x.property
  apply Subtype.ext
  change c • x.val = 0
  rw [← hy, ← map_smul, principalQuotient_annihilated, map_zero]

private theorem branch_localization (c : R) (p : HeightOnePrime R) :
    IsLocalizedModule p.ideal.primeCompl ((toBranch c p).range.subtype) := by
  let f := toBranch c p
  constructor
  · exact IsLocalizedModule.map_units f
  · intro x
    obtain ⟨⟨y, s⟩, hy⟩ := IsLocalizedModule.surj p.ideal.primeCompl f x
    exact ⟨⟨⟨f y, ⟨y, rfl⟩⟩, s⟩, hy⟩
  · intro x y h
    exact ⟨1, by simpa using Subtype.ext h⟩

private theorem branch_scalar_injective (c : R) (p : HeightOnePrime R)
    (t : R) (ht : t ∉ p.ideal) : Function.Injective (mulMap (branch c p) t) := by
  have h := branch_localization c p
  apply Function.Injective.of_comp (f := (toBranch c p).range.subtype)
  change Function.Injective (fun x : branch c p ↦ t • x.val)
  exact ((Module.End.isUnit_iff _).mp
    (IsLocalizedModule.map_units ((toBranch c p).range.subtype) (⟨t, ht⟩ : p.ideal.primeCompl))).injective.comp Subtype.val_injective


private theorem branch_ideal_eq (c : R) (p : HeightOnePrime R) :
    (Ideal.span ({c} : Set R)).localized' (Localization.AtPrime p.ideal) p.ideal.primeCompl
        (Algebra.linearMap R (Localization.AtPrime p.ideal)) =
      Ideal.span {algebraMap R (Localization.AtPrime p.ideal) c} := by
  rw [Ideal.localized'_eq_map, Ideal.map_span, Set.image_singleton]

private theorem branch_pow_annihilates [IsIntegrallyClosed R] (c : R) (hc : c ≠ 0)
    (p : HeightOnePrime R) (t : R) (ht : t ∈ p.ideal) :
    ∃ n : ℕ, ∀ x : branch c p, t ^ n • x = 0 := by
  let A := Localization.AtPrime p.ideal
  have : IsDiscreteValuationRing A := localDVR p
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible A
  have hc' : algebraMap R A c ≠ 0 := by
    simpa using (IsLocalization.injective A p.ideal.primeCompl_le_nonZeroDivisors).ne hc
  obtain ⟨n, e, he⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hc' hπ
  refine ⟨n, fun x ↦ Subtype.ext ?_⟩
  have ht' : algebraMap R A t ∈ IsLocalRing.maximalIdeal A :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff A p.ideal t).mpr ht
  rw [hπ.maximalIdeal_eq, Ideal.mem_span_singleton] at ht'
  have hd : algebraMap R A c ∣ (algebraMap R A t) ^ n := by
    rw [he]
    exact (e.isUnit.mul_left_dvd).mpr (pow_dvd_pow_of_dvd ht' n)
  have hz : Submodule.Quotient.mk (p := (Ideal.span ({c} : Set R)).localized'
      A p.ideal.primeCompl (Algebra.linearMap R A)) (algebraMap R A (t ^ n)) = 0 := by
    rw [Submodule.Quotient.mk_eq_zero]
    rw [branch_ideal_eq, map_pow, Ideal.mem_span_singleton]
    exact hd
  change t ^ n • x.val = 0
  rw [← algebraMap_smul A]
  change Submodule.Quotient.mk (algebraMap R A (t ^ n)) * x.val = 0
  rw [hz, zero_mul]

private theorem height_one_incomparable (p q : HeightOnePrime R) (h : p.ideal ≤ q.ideal) : p = q := by
  apply Subtype.ext
  apply PrimeSpectrum.ext
  exact Ideal.eq_of_le_of_height_le p.ideal h (by exact q.2.le.trans p.2.ge)

private theorem height_one_of_nonclosed [IsLocalRing R] (hR : ringKrullDim R = 2)
    (q : PrimeSpectrum R) (h₀ : q.asIdeal ≠ ⊥) (h₁ : q ≠ IsLocalRing.closedPoint R) :
    q.asIdeal.height = 1 := by
  have hmax : q.asIdeal < IsLocalRing.maximalIdeal R :=
    lt_of_le_of_ne (IsLocalRing.le_maximalIdeal Ideal.IsPrime.ne_top')
      (fun e ↦ h₁ (PrimeSpectrum.ext e))
  have hlt := Ideal.height_strict_mono_of_isPrime hmax
  rw [← WithBot.coe_lt_coe, IsLocalRing.maximalIdeal_height_eq_ringKrullDim, hR] at hlt
  have hlt' : q.asIdeal.height < (2 : ℕ∞) := WithBot.coe_lt_coe.mp hlt
  have hne : q.asIdeal.height ≠ 0 := fun h ↦ h₀ (Ideal.height_eq_zero_iff_eq_bot.mp h)
  exact le_antisymm (by simpa using hlt') (Order.one_le_iff_ne_zero.mpr hne)

private theorem height_one_ne_closed [IsLocalRing R] (hR : ringKrullDim R = 2)
    (p : HeightOnePrime R) : p.1 ≠ IsLocalRing.closedPoint R := by
  intro h
  have hp : (p.ideal.height : WithBot ℕ∞) = 1 := by rw [p.2]; rfl
  change ((p.1.asIdeal.height : ℕ∞) : WithBot ℕ∞) = _ at hp
  rw [h] at hp
  exact (by decide : (2 : WithBot ℕ∞) ≠ 1)
    (hR.symm.trans (IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := R)).symm |>.trans hp)

private theorem branch_support [IsLocalRing R] [IsIntegrallyClosed R]
    (hR : ringKrullDim R = 2) (c : R) (hc : c ≠ 0) (p : HeightOnePrime R) :
    Module.support R (branch c p) ⊆ {IsLocalRing.closedPoint R, p.1} := by
  intro q hq
  by_contra hn
  have hle : ¬ p.ideal ≤ q.asIdeal := by
    intro h
    have hb : q.asIdeal ≠ ⊥ := by
      intro h'
      exact Ideal.ne_bot_of_height_eq_one p.2 (le_bot_iff.mp (h' ▸ h))
    let q' : HeightOnePrime R := ⟨q, height_one_of_nonclosed hR q hb
      (fun h' ↦ hn (Or.inl h'))⟩
    exact hn (Or.inr (congrArg Subtype.val (height_one_incomparable p q' h)).symm)
  obtain ⟨t, ht, hq'⟩ := IsConcreteLE.not_le_iff_exists.mp hle
  obtain ⟨n, hn'⟩ := branch_pow_annihilates c hc p t ht
  exact (Module.notMem_support_iff'.mpr fun x ↦
    ⟨t ^ n, fun h ↦ hq' (q.isPrime.mem_of_pow_mem _ h), hn' x⟩) hq

end LocalizedQuotient





section BranchLengths

variable [IsLocalRing R] [IsIntegrallyClosed R]

private theorem principal_range_length {A : Type u} [CommRing A] [IsDomain A]
    (x y : A) (hx : x ≠ 0) :
    Module.length A (mulMap (principalQuotient (x * y)) x).range = Ring.ord A y := by
  let I : Ideal A := Ideal.span {y}
  have he : (x • (I : Submodule A A)) = (Ideal.span ({x * y} : Set A) : Submodule A A) := by
    rw [← Submodule.ideal_span_singleton_smul, ← Ideal.span_singleton_mul_span_singleton]
    rfl
  let f := (Submodule.quotEquivOfEq _ _ he).toLinearMap.comp (Ideal.mulQuot x I)
  have hf : Function.Injective f :=
    (Submodule.quotEquivOfEq _ _ he).injective.comp
      (Ideal.mulQuot_injective I (mem_nonZeroDivisors_iff_ne_zero.mpr hx))
  have hr : f.range = (mulMap (principalQuotient (x * y)) x).range := by
    ext z
    constructor
    · rintro ⟨w, rfl⟩
      obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective w
      exact ⟨Ideal.Quotient.mk _ w, by
        change x • Ideal.Quotient.mk (Ideal.span {x * y}) w = _
        rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul]
        rfl⟩
    · rintro ⟨w, rfl⟩
      obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective w
      refine ⟨Ideal.Quotient.mk _ w, ?_⟩
      symm
      change x • Ideal.Quotient.mk (Ideal.span {x * y}) w = _
      rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul]
      rfl
  rw [← hr]
  exact (LinearEquiv.ofInjective f hf).symm.length_eq

set_option backward.isDefEq.respectTransparency false in
private theorem branch_range_length (c : R) (p : HeightOnePrime R) (t : R)
    (x y : Localization.AtPrime p.ideal) (hx : x ≠ 0)
    (ht : Associated (algebraMap R (Localization.AtPrime p.ideal) t) x)
    (hc : Associated (algebraMap R (Localization.AtPrime p.ideal) c) (x * y)) :
    localizedLength p.1 (mulMap (branch c p) t).range =
      Ring.ord (Localization.AtPrime p.ideal) y := by
  let A := Localization.AtPrime p.ideal
  let S := p.ideal.primeCompl
  let g : branch c p →ₗ[R] branchAmbient c p := (toBranch c p).range.subtype
  have hg : IsLocalizedModule S g := branch_localization c p
  let f := mulMap (branch c p) t
  have he : ((IsLocalizedModule.map S g g f).extendScalarsOfIsLocalization S A) =
      mulMap (branchAmbient c p) (algebraMap R A t) := by
    apply LinearMap.ext
    intro z
    change IsLocalizedModule.map S g g f z = _
    have he' : IsLocalizedModule.map S g g f =
        (mulMap (branchAmbient c p) (algebraMap R A t)).restrictScalars R := by
      apply IsLocalizedModule.linearMap_ext S g g
      ext w
      rw [LinearMap.comp_apply, IsLocalizedModule.map_apply, LinearMap.comp_apply]
      exact (g.map_smul t w).trans (algebraMap_smul A t (g w)).symm
    exact LinearMap.congr_fun he' z
  let l := f.range.toLocalized' A S g
  let e := IsLocalizedModule.linearEquiv S (LocalizedModule.mkLinearMap S f.range) l
  let e' := LinearEquiv.ofBijective (e.toLinearMap.extendScalarsOfIsLocalization S A) e.bijective
  have hlen : localizedLength p.1 (mulMap (branch c p) t).range =
      Module.length A (f.range.localized' A S g) := e'.length_eq
  rw [hlen, LinearMap.localized'_range_eq_range_localizedMap A S g g f, he]
  have hI : (Ideal.span ({c} : Set R)).localized' A S (Algebra.linearMap R A) =
      Ideal.span {x * y} := (branch_ideal_eq c p).trans
    (Ideal.span_singleton_eq_span_singleton.mpr hc)
  let iso : branchAmbient c p ≃ₐ[A] principalQuotient (x * y) :=
    Ideal.quotientEquivAlgOfEq A hI
  have hr : (mulMap (branchAmbient c p) (algebraMap R A t)).range.map iso.toLinearEquiv.toLinearMap =
      (mulMap (principalQuotient (x * y)) x).range := by
    obtain ⟨u, hu⟩ := ht
    ext z
    constructor
    · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
      refine ⟨(↑u⁻¹ : A) • iso w, ?_⟩
      change x • ((↑u⁻¹ : A) • iso w) = iso (algebraMap R A t • w)
      rw [map_smul, ← mul_smul]
      have hscalar : x * (↑u⁻¹ : A) = algebraMap R A t :=
        (congrArg (fun a : A ↦ a * (↑u⁻¹ : A)) hu.symm).trans
          (Units.mul_inv_cancel_right _ _)
      exact congrArg (fun a : A ↦ a • iso w) hscalar
    · rintro ⟨z, rfl⟩
      refine ⟨_, ⟨(u : A) • iso.symm z, rfl⟩, ?_⟩
      change iso (algebraMap R A t • ((u : A) • iso.symm z)) = x • z
      rw [map_smul, map_smul, iso.apply_symm_apply, ← mul_smul]
      exact congrArg (fun a : A ↦ a • z) hu
  exact ((iso.toLinearEquiv.ofSubmodules _ _ hr).length_eq).trans (principal_range_length x y hx)

private theorem residueOrder_integral (hR : ringKrullDim R = 2) (p : HeightOnePrime R)
    (t : R) (ht : t ∉ p.ideal) (w : p.ideal.ResidueFieldˣ)
    (hw : (w : p.ideal.ResidueField) = algebraMap R p.ideal.ResidueField t) :
    residueOrder p hR w = intLength R (MulCoker (R ⧸ p.ideal) t) := by
  let A := R ⧸ p.ideal
  let a := Ideal.Quotient.mk p.ideal t
  letI := quotientDimLE p hR
  have ha : a ≠ 0 := fun h ↦ ht (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have he := fractionOrder_algebraMap a ha w (hw.trans (p.ideal.algebraMap_quotient_residueField_mk t).symm)
  change fractionOrder A w = _
  rw [he]
  have hspan : (mulMap (R ⧸ p.ideal) t).range =
      (Ideal.span ({a} : Set A)).restrictScalars R := by
    ext q
    change (∃ z : A, t • z = q) ↔ q ∈ Ideal.span {a}
    rw [Ideal.mem_span_singleton]
    refine exists_congr fun z ↦ ?_
    rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq]
    exact eq_comm
  let e := (Submodule.quotEquivOfEq _ _ hspan).trans
    (Submodule.Quotient.restrictScalarsEquiv R (Ideal.span {a}))
  unfold intLength Ring.ord
  rw [e.length_eq, Module.length_eq_of_surjective (Ideal.Quotient.mk_surjective (I := p.ideal))]

private theorem branch_range_cut (hR : ringKrullDim R = 2) (c : R) (hc : c ≠ 0)
    (p : HeightOnePrime R) (r t : R) (ht : t ∉ p.ideal) :
    IsFiniteLength R (MulCoker (mulMap (branch c p) r).range t) ∧
      intLength R (MulCoker (mulMap (branch c p) r).range t) =
        ((localizedLength p.1 (mulMap (branch c p) r).range).toNat : ℤ) *
          intLength R (MulCoker (R ⧸ p.ideal) t) := by
  classical
  let M := (mulMap (branch c p) r).range
  have hs : Module.support R M ⊆ insert (IsLocalRing.closedPoint R) (↑({p.1} : Finset _) :
      Set (PrimeSpectrum R)) := by
    simpa using (Module.support_subset_of_injective M.subtype (Submodule.subtype_injective M)).trans
      (branch_support hR c hc p)
  have ha (q : PrimeSpectrum R) (hq : q ∈ ({p.1} : Finset _)) : t ∉ q.asIdeal := by
    simpa using Finset.mem_singleton.mp hq ▸ ht
  have hf := SchemeFoundations.CartierRestrictionOfCycles.mulFiniteLength_of_support (M := M) t (by
    intro q hq
    rcases hs hq.1 with h | h
    · exact h
    · exact False.elim (ha q (by simpa using h)
        ((PrimeSpectrum.mem_zeroLocus _ _).mp hq.2 (Ideal.mem_span_singleton_self t))))
  have hk : Subsingleton (mulMap M t).ker := by
    apply Submodule.subsingleton_iff_eq_bot.mpr
    refine (LinearMap.ker_eq_bot (f := mulMap M t)).mpr ?_
    intro z w h
    apply Subtype.ext
    exact branch_scalar_injective c p t ht (congrArg Subtype.val h)
  let := hk
  refine ⟨hf.2, ?_⟩
  have he := (SchemeFoundations.CartierRestrictionOfCycles.mulEuler_primeFiltration t
    {p.1} (by simpa using height_one_ne_closed hR p)
    (by simp) ha M hs).2
  simpa [mulEuler, intLength, Module.length_eq_zero] using he


omit [IsDomain R] [IsNoetherianRing R] [IsLocalRing R] [IsIntegrallyClosed R] in
private theorem scalar_homology_torsion_at_localization
    {M T : Type u} [AddCommGroup M] [Module R M] [AddCommGroup T] [Module R T]
    (S : Submonoid R) (f : M →ₗ[R] T) [IsLocalizedModule S f] (hf : Function.Injective f)
    (a b : R) (h : Function.Exact (mulMap T b) (mulMap T a))
    (z : Differentials.cyclesQuotient (mulMap M a) (mulMap M b)) :
    ∃ t : S, (t : R) • z = 0 := by
  let P := (mulMap M a).ker
  let Q := (mulMap M b).range.comap P.subtype
  obtain ⟨z, rfl⟩ := Q.mkQ_surjective z
  have hz : a • z.val = 0 := LinearMap.mem_ker.mp z.property
  have hzero : mulMap T a (f z.val) = 0 := by
    change a • f z.val = 0
    rw [← map_smul, hz, map_zero]
  obtain ⟨w, hw⟩ := (h (f z.val)).mp hzero
  obtain ⟨⟨y, t⟩, hy⟩ := IsLocalizedModule.surj S f w
  refine ⟨t, ?_⟩
  rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  refine ⟨y, hf ?_⟩
  change f (b • y) = f ((t : R) • z.val)
  rw [map_smul, map_smul]
  change (t : R) • w = f y at hy
  change b • w = f z.val at hw
  rw [← hy, smul_comm b (t : R), hw]

omit [IsDomain R] [IsNoetherianRing R] [IsLocalRing R] [IsIntegrallyClosed R] in
private theorem cyclesQuotient_support_subset {M : Type u} [AddCommGroup M] [Module R M]
    (f g : M →ₗ[R] M) :
    Module.support R (Differentials.cyclesQuotient f g) ⊆ Module.support R M :=
  (Module.support_subset_of_surjective _ (g.range.comap f.ker.subtype).mkQ_surjective).trans
    (Module.support_subset_of_injective f.ker.subtype (Submodule.subtype_injective f.ker))

set_option maxHeartbeats 500000 in
private theorem branch_homology_finite (hR : ringKrullDim R = 2) (c : R) (hc : c ≠ 0)
    (p : HeightOnePrime R) (a b : R)
    (h : Function.Exact (mulMap (branchAmbient c p) (algebraMap R (Localization.AtPrime p.ideal) b))
      (mulMap (branchAmbient c p) (algebraMap R (Localization.AtPrime p.ideal) a))) :
    IsFiniteLength R (Differentials.cyclesQuotient
      (mulMap (branch c p) a) (mulMap (branch c p) b)) := by
  let A := Localization.AtPrime p.ideal
  let S := p.ideal.primeCompl
  let M := branch c p
  let T := branchAmbient c p
  let f : M →ₗ[R] T := (toBranch c p).range.subtype
  let hf : IsLocalizedModule S f := branch_localization c p
  let H := Differentials.cyclesQuotient (mulMap M a) (mulMap M b)
  have he : Function.Exact (mulMap T b) (mulMap T a) := by
    intro x
    change a • x = 0 ↔ ∃ y : T, b • y = x
    have hx := h x
    change algebraMap R A a • x = 0 ↔ ∃ y : T, algebraMap R A b • y = x at hx
    simpa only [algebraMap_smul A] using hx
  have hinj : Function.Injective f := Submodule.subtype_injective (toBranch c p).range
  refine finiteLength_of_support_subset_closedPoint (M := H) ?_
  intro q hq
  have hqM : q ∈ Module.support R M :=
    cyclesQuotient_support_subset (mulMap M a) (mulMap M b) hq
  rcases branch_support hR c hc p hqM with hq' | hq'
  · exact hq'
  · exfalso
    have hp : q = p.1 := Set.mem_singleton_iff.mp hq'
    subst q
    apply (Module.notMem_support_iff' (M := H)).mpr ?_ hq
    intro z
    obtain ⟨t, ht⟩ := scalar_homology_torsion_at_localization S f hinj a b he z
    exact ⟨t, t.property, ht⟩


private theorem branch_exact_of_mul_associated (c : R) (p : HeightOnePrime R) (a b : R)
    (ha : algebraMap R (Localization.AtPrime p.ideal) a ≠ 0)
    (h : Associated (algebraMap R (Localization.AtPrime p.ideal) c)
      (algebraMap R (Localization.AtPrime p.ideal) a *
        algebraMap R (Localization.AtPrime p.ideal) b)) :
    Function.Exact (mulMap (branchAmbient c p) (algebraMap R (Localization.AtPrime p.ideal) b))
      (mulMap (branchAmbient c p) (algebraMap R (Localization.AtPrime p.ideal) a)) := by
  let A := Localization.AtPrime p.ideal
  let S := p.ideal.primeCompl
  let x := algebraMap R A a
  let y := algebraMap R A b
  have hI : (Ideal.span ({c} : Set R)).localized' A S (Algebra.linearMap R A) =
      Ideal.span {x * y} := (branch_ideal_eq c p).trans
    (Ideal.span_singleton_eq_span_singleton.mpr h)
  let e : branchAmbient c p ≃ₗ[A] principalQuotient (x * y) :=
    Submodule.quotEquivOfEq _ _ hI
  have hm (t : A) : (mulMap (principalQuotient (x * y)) t).comp e.toLinearMap =
      e.toLinearMap.comp (mulMap (branchAmbient c p) t) :=
    LinearMap.ext fun z ↦ (e.map_smul t z).symm
  exact (Function.Exact.iff_of_ladder_linearEquiv (hm y) (hm x)).mp
    (principalQuotient_exact x y ha)

private theorem branch_scale_euler (hR : ringKrullDim R = 2)
    (c : R) (hc : c ≠ 0) (p : HeightOnePrime R) (a b d e : R)
    (hd : d ∉ p.ideal) (he : e ∉ p.ideal) (h : ∀ m : branch c p, (a * b) • m = 0)
    (hfin : (scalarComplex (M := branch c p) a b h).FiniteHomology) :
    let h' : ∀ m : branch c p, ((d * a) * (e * b)) • m = 0 := fun m ↦ by
      rw [show (d * a) * (e * b) = (d * e) * (a * b) by ring, mul_smul, h, smul_zero]
    (scalarComplex (M := branch c p) (d * a) (e * b) h').euler =
      (scalarComplex (M := branch c p) a b h).euler -
        ((localizedLength p.1 (mulMap (branch c p) a).range).toNat : ℤ) *
          intLength R (MulCoker (R ⧸ p.ideal) d) +
        ((localizedLength p.1 (mulMap (branch c p) b).range).toNat : ℤ) *
          intLength R (MulCoker (R ⧸ p.ideal) e) := by
  intro h'
  let D := scalarComplex (M := branch c p) a b h
  have hcut₁ := branch_range_cut hR c hc p a d hd
  have hcut₂ := branch_range_cut hR c hc p b e he
  have first := PeriodicLengthEuler.scaleFirst D d (branch_scalar_injective c p d hd) hcut₁.1 hfin
  have second := PeriodicLengthEuler.scaleSecond (D.scaleFirst d) e
    (branch_scalar_injective c p e he) hcut₂.1 first.1
  have hD : (D.scaleFirst d).scaleSecond e = scalarComplex (M := branch c p) (d * a) (e * b) h' := by
    change Differentials.mk _ _ _ _ = Differentials.mk _ _ _ _
    congr
    · exact LinearMap.ext fun m ↦ (mul_smul d a m).symm
    · exact LinearMap.ext fun m ↦ (mul_smul e b m).symm
  rw [← hD, second.2, first.2]
  change D.euler - intLength R (MulCoker (mulMap (branch c p) a).range d) +
    intLength R (MulCoker (mulMap (branch c p) b).range e) = _
  rw [hcut₁.2, hcut₂.2]


end BranchLengths


section Product

variable {ι : Type u} [Fintype ι] {M : ι → Type u} [∀ i, AddCommGroup (M i)]
variable [∀ i, Module R (M i)]

private noncomputable def cyclesQuotientPi
    (f g : ∀ i, M i →ₗ[R] M i) :
    Differentials.cyclesQuotient (LinearMap.piMap f) (LinearMap.piMap g) ≃ₗ[R]
      (∀ i, Differentials.cyclesQuotient (f i) (g i)) := by
  classical
  let P := (LinearMap.piMap f).ker
  let Q := (LinearMap.piMap g).range.comap P.subtype
  let U := fun i ↦ (g i).range.comap (f i).ker.subtype
  let ev : P ≃ₗ[R] (∀ i, (f i).ker) :=
    { toFun := fun x i ↦ ⟨x.val i, congrFun (LinearMap.mem_ker.mp x.property) i⟩
      invFun := fun x ↦ ⟨fun i ↦ (x i).val, funext fun i ↦ LinearMap.mem_ker.mp (x i).property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have he : Q.map ev.toLinearMap = Submodule.pi Set.univ U := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨z, hz⟩ := hy
      intro i _
      exact ⟨z i, congrFun hz i⟩
    · intro h
      have hs (i : ι) : ∃ z : M i, g i z = (x i).val := h i (Set.mem_univ i)
      choose z hz using hs
      exact ⟨ev.symm x, ⟨z, funext hz⟩, ev.apply_symm_apply x⟩
  exact (Submodule.Quotient.equiv Q _ ev he).trans (Submodule.quotientPi U)

private theorem intLength_pi (U : ι → Type u) [∀ i, AddCommGroup (U i)]
    [∀ i, Module R (U i)] (h : Module.length R (∀ i, U i) ≠ ⊤) :
    intLength R (∀ i, U i) = ∑ i, intLength R (U i) := by
  rw [Module.length_pi_of_fintype] at h
  simp only [intLength, Module.length_pi_of_fintype, ENat.toNat_sum (ENat.sum_ne_top.mp h),
    Nat.cast_sum]

private theorem scalarComplex_pi_euler (a b : R)
    (h : ∀ i (x : M i), (a * b) • x = 0)
    (hfin : (scalarComplex a b (fun x : ∀ i, M i ↦ funext fun i ↦ h i (x i))).FiniteHomology) :
    (scalarComplex a b (fun x : ∀ i, M i ↦ funext fun i ↦ h i (x i))).euler =
      ∑ i, (scalarComplex a b (h i)).euler := by
  let D := scalarComplex a b (fun x : ∀ i, M i ↦ funext fun i ↦ h i (x i))
  let A (i : ι) := scalarComplex a b (h i)
  let e₁ : D.firstHomology ≃ₗ[R] (∀ i, (A i).firstHomology) :=
    cyclesQuotientPi (fun i ↦ (A i).f) (fun i ↦ (A i).g)
  let e₂ : D.secondHomology ≃ₗ[R] (∀ i, (A i).secondHomology) :=
    cyclesQuotientPi (fun i ↦ (A i).g) (fun i ↦ (A i).f)
  have h₁ : Module.length R (∀ i, (A i).firstHomology) ≠ ⊤ :=
    e₁.length_eq ▸ Module.length_ne_top_iff.mpr hfin.1
  have h₂ : Module.length R (∀ i, (A i).secondHomology) ≠ ⊤ :=
    e₂.length_eq ▸ Module.length_ne_top_iff.mpr hfin.2
  change D.euler = ∑ i, (A i).euler
  simp only [Differentials.euler, Finset.sum_sub_distrib]
  congr 1
  · exact (congrArg (fun n : ℕ∞ ↦ (n.toNat : ℤ)) e₁.length_eq).trans (intLength_pi _ h₁)
  · exact (congrArg (fun n : ℕ∞ ↦ (n.toNat : ℤ)) e₂.length_eq).trans (intLength_pi _ h₂)

end Product


section BranchComparison

variable [IsLocalRing R] [IsIntegrallyClosed R]

private abbrev DividingPrimes (c : R) := {p : HeightOnePrime R // c ∈ p.ideal}

private abbrev BranchProduct (c : R) := ∀ p : DividingPrimes c, branch c p.1

private noncomputable def branchMap (c : R) :
    principalQuotient c →ₗ[R] BranchProduct c :=
  LinearMap.pi fun p ↦ (toBranch c p.1).rangeRestrict

private abbrev mapCokernel {M N : Type u} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) := N ⧸ f.range

omit [IsDomain R] [IsIntegrallyClosed R] in
private theorem finiteLength_cokernel_of_local_surjectivity
    {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [Module.Finite R N] (f : M →ₗ[R] N)
    (h : ∀ q : PrimeSpectrum R, q ≠ IsLocalRing.closedPoint R →
      ∀ x : N, ∃ t ∉ q.asIdeal, t • x ∈ f.range) :
    IsFiniteLength R (mapCokernel f) := by
  apply finiteLength_of_support_subset_closedPoint
  intro q hq
  by_contra hclosed
  apply (Module.notMem_support_iff' (M := mapCokernel f)).mpr ?_ hq
  intro x
  obtain ⟨x, rfl⟩ := f.range.mkQ_surjective x
  obtain ⟨t, ht, htx⟩ := h q hclosed x
  exact ⟨t, ht, by
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact htx⟩

omit [IsIntegrallyClosed R] in
private theorem exists_dividingPrime (hR : ringKrullDim R = 2) (c : R) (hc : c ≠ 0)
    (q : PrimeSpectrum R) (hq : q ≠ IsLocalRing.closedPoint R)
    (hcq : c ∈ q.asIdeal) : ∃ j : DividingPrimes c, j.1.1 = q := by
  have h₀ : q.asIdeal ≠ ⊥ := by
    intro he
    exact hc (by simpa [he] using hcq)
  exact ⟨⟨⟨q, height_one_of_nonclosed hR q h₀ hq⟩, hcq⟩, rfl⟩

private theorem branchMap_kernel_finite (hR : ringKrullDim R = 2) (c : R) (hc : c ≠ 0) :
    IsFiniteLength R (branchMap c).ker := by
  let f := branchMap c
  apply finiteLength_of_support_subset_closedPoint
  intro q hq
  by_contra hclosed
  have hn : q ≠ IsLocalRing.closedPoint R := hclosed
  apply (Module.notMem_support_iff'.mpr ?_) hq
  intro x
  by_cases hmem : c ∈ q.asIdeal
  · obtain ⟨j, hj⟩ := exists_dividingPrime hR c hc q hn hmem
    subst q
    have he : toBranch c j.1 x.val = toBranch c j.1 0 := by
      have hx : f x.val = 0 := LinearMap.mem_ker.mp x.property
      have hx' := congrFun hx j
      simpa [f, branchMap] using congrArg Subtype.val hx'
    obtain ⟨t, ht⟩ := (IsLocalizedModule.eq_iff_exists j.1.ideal.primeCompl (toBranch c j.1)).mp he
    exact ⟨t, t.property, Subtype.ext (by simpa [Submonoid.smul_def] using ht)⟩
  · exact ⟨c, hmem, Subtype.ext (principalQuotient_annihilated c x.val)⟩

set_option backward.isDefEq.respectTransparency false in
private theorem branchMap_local_surjective (hR : ringKrullDim R = 2) (c : R) (hc : c ≠ 0)
    [Fintype (DividingPrimes c)] (q : PrimeSpectrum R) (hn : q ≠ IsLocalRing.closedPoint R)
    (x : BranchProduct c) : ∃ t ∉ q.asIdeal, t • x ∈ (branchMap c).range := by
  classical
  let f := branchMap c
  by_cases hmem : c ∈ q.asIdeal
  · obtain ⟨j, hj⟩ := exists_dividingPrime hR c hc q hn hmem
    obtain ⟨y, hy⟩ := (LinearMap.surjective_rangeRestrict (toBranch c j.1)) (x j)
    let z := x - f y
    have hzj : z j = 0 := sub_eq_zero.mpr hy.symm
    have hkill (i : DividingPrimes c) : ∃ t ∉ q.asIdeal, t • z i = 0 := by
      by_cases hi : i = j
      · subst i
        exact ⟨1, q.isPrime.one_notMem, by rw [one_smul, hzj]⟩
      · have hnot : q ∉ Module.support R (branch c i.1) := by
          intro hqi
          rcases branch_support hR c hc i.1 hqi with h' | h'
          · exact hn h'
          · apply hi
            apply Subtype.ext
            apply Subtype.ext
            exact (show q = i.1.1 from h').symm.trans hj.symm
        exact Module.notMem_support_iff'.mp hnot (z i)
    choose t ht ht' using hkill
    let d := ∏ i, t i
    have hd : d ∉ q.asIdeal := by
      intro h
      obtain ⟨i, _, hi⟩ := (Ideal.IsPrime.prod_mem_iff.mp h)
      exact ht i hi
    have hz : d • z = 0 := by
      funext i
      have hprod : t i * (∏ k ∈ Finset.univ.erase i, t k) = d :=
        Finset.mul_prod_erase Finset.univ t (Finset.mem_univ i)
      change d • z i = 0
      rw [← hprod, mul_comm, mul_smul, ht' i, smul_zero]
    refine ⟨d, hd, ?_⟩
    have h' : d • x = d • f y := by
      change d • (x - f y) = 0 at hz
      exact sub_eq_zero.mp ((smul_sub d x (f y)).symm.trans hz)
    rw [h', ← map_smul]
    exact LinearMap.mem_range_self f (d • y)
  · refine ⟨c, hmem, ?_⟩
    have he : c • x = 0 := funext fun p ↦ branch_annihilated c p.1 (x p)
    rw [he]
    exact f.range.zero_mem

set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency false in
private theorem branchMap_cokernel_finite (hR : ringKrullDim R = 2) (c : R) (hc : c ≠ 0)
    [Fintype (DividingPrimes c)] :
    IsFiniteLength R
      (mapCokernel (R := R) (M := principalQuotient c) (N := BranchProduct c) (branchMap c)) := by
  have hfinRange (p : DividingPrimes c) : Module.Finite R (branch c p.1) :=
    Module.Finite.range (toBranch c p.1)
  have hfinN : Module.Finite R (BranchProduct c) :=
    @Module.Finite.pi R _ (DividingPrimes c) (fun p ↦ branch c p.1) _ _ _ hfinRange
  let e := @finiteLength_cokernel_of_local_surjectivity R
    ‹CommRing R› ‹IsNoetherianRing R› ‹IsLocalRing R› (principalQuotient c) (BranchProduct c)
    (Submodule.Quotient.addCommGroup (Ideal.span {c}))
    (Submodule.Quotient.module (Ideal.span {c}))
    Pi.addCommGroup (Pi.module (DividingPrimes c) (fun p ↦ branch c p.1) R) hfinN
  have h : ∀ q : PrimeSpectrum R, q ≠ IsLocalRing.closedPoint R → ∀ x : BranchProduct c,
      ∃ t ∉ q.asIdeal, t • x ∈ (branchMap c).range :=
    branchMap_local_surjective hR c hc
  exact e (branchMap c) h


end BranchComparison


section Local

variable [IsLocalRing R] [IsIntegrallyClosed R] (hR : ringKrullDim R = 2)

private noncomputable def coefficient (a b : Kˣ) (p : HeightOnePrime R) : ℤ :=
  residueOrder p hR (reduceUnit p (tameUnit hR p a b))

private theorem coefficient_mul_left (p : HeightOnePrime R) (a a' b : Kˣ) :
    coefficient hR (a * a') b p = coefficient hR a b p + coefficient hR a' b p := by
  have h : tameUnit hR p (a * a') b = tameUnit hR p a b * tameUnit hR p a' b := by
    apply localUnits_injective (K := K) p
    rw [map_mul]
    exact (tameUnit_spec hR p (a * a') b).trans ((tameRatio_mul_left p a a' b).trans
      (congrArg₂ (· * ·) (tameUnit_spec hR p a b).symm (tameUnit_spec hR p a' b).symm))
  unfold coefficient
  rw [h, map_mul]
  exact (residueHom p hR).map_mul _ _

private theorem coefficient_mul_right (p : HeightOnePrime R) (a b b' : Kˣ) :
    coefficient hR a (b * b') p = coefficient hR a b p + coefficient hR a b' p := by
  have h : tameUnit hR p a (b * b') = tameUnit hR p a b * tameUnit hR p a b' := by
    apply localUnits_injective (K := K) p
    rw [map_mul]
    exact (tameUnit_spec hR p a (b * b')).trans ((tameRatio_mul_right p a b b').trans
      (congrArg₂ (· * ·) (tameUnit_spec hR p a b).symm (tameUnit_spec hR p a b').symm))
  unfold coefficient
  rw [h, map_mul]
  exact (residueHom p hR).map_mul _ _

private theorem coefficient_zero_of_orders_zero (p : HeightOnePrime R) (a b : Kˣ)
    (ha : valuationOrder p a = 0) (hb : valuationOrder p b = 0) :
    coefficient hR a b p = 0 := by
  have h : tameUnit hR p a b = 1 := by
    apply localUnits_injective (K := K) p
    rw [map_one]
    exact (tameUnit_spec hR p a b).trans (by simp [tameRatio, ha, hb])
  unfold coefficient
  rw [h, map_one]
  exact (residueHom p hR).map_one

private noncomputable def fractionUnit (x : R) (hx : x ≠ 0) : Kˣ :=
  Units.mk0 (algebraMap R K x) (by simpa using (IsFractionRing.injective R K).ne hx)

omit [IsNoetherianRing R] [IsLocalRing R] [IsIntegrallyClosed R] in
private theorem localMap_algebraMap (p : HeightOnePrime R) (x : R) :
    localMap (K := K) p (algebraMap R (Localization.AtPrime p.ideal) x) = algebraMap R K x :=
  IsLocalization.lift_eq _ x

private theorem valuationOrder_of_not_mem (p : HeightOnePrime R) (x : R) (hx : x ≠ 0)
    (hp : x ∉ p.ideal) : valuationOrder p (fractionUnit (K := K) x hx) = 0 := by
  apply (fractionOrder_eq_iff (A := Localization.AtPrime p.ideal) _ _).mpr
  change Ring.ordFrac (Localization.AtPrime p.ideal) (algebraMap R K x) = _
  rw [show ((Multiplicative.ofAdd (0 : ℤ) : Multiplicative ℤ) : ℤᵐ⁰) = 1 from rfl]
  rw [← localMap_algebraMap p x]
  exact Ring.ordFrac_of_isUnit (IsLocalization.map_units (Localization.AtPrime p.ideal)
    (⟨x, hp⟩ : p.ideal.primeCompl))

private theorem height_one_containing_finite (x : R) (hx : x ≠ 0) :
    Set.Finite {p : HeightOnePrime R | x ∈ p.ideal} := by
  refine (((Ideal.finite_minimalPrimes_of_isNoetherianRing R (Ideal.span {x})).preimage
    (f := fun p : HeightOnePrime R ↦ p.ideal) ?_)).subset ?_
  · intro p _ q _ hpq
    exact Subtype.ext (PrimeSpectrum.ext hpq)
  · intro p hp
    change p.ideal ∈ (Ideal.span {x}).minimalPrimes
    refine Ideal.mem_minimalPrimes_of_height_le ((Ideal.span_singleton_le_iff_mem _).mpr hp) ?_
    have hne : (Ideal.span {x} : Ideal R) ≠ ⊥ := by simp [hx]
    have hn : (Ideal.span {x} : Ideal R).height ≠ 0 :=
      fun h ↦ hne (Ideal.height_eq_zero_iff_eq_bot.mp h)
    exact p.2.le.trans (Order.one_le_iff_ne_zero.mpr hn)

private theorem integral_coefficient_support (x y : R) (hx : x ≠ 0) (hy : y ≠ 0) :
    Function.support (coefficient hR (fractionUnit (K := K) x hx) (fractionUnit y hy)) ⊆
      {p | x * y ∈ p.ideal} := by
  intro p hp
  by_contra hxy
  have hpx : x ∉ p.ideal := fun h ↦ hxy (Ideal.mul_mem_right _ _ h)
  have hpy : y ∉ p.ideal := fun h ↦ hxy (Ideal.mul_mem_left _ _ h)
  exact hp (coefficient_zero_of_orders_zero hR p _ _
    (valuationOrder_of_not_mem p x hx hpx) (valuationOrder_of_not_mem p y hy hpy))

private theorem exists_fractionUnits (a : Kˣ) :
    ∃ (x y : R) (hx : x ≠ 0) (hy : y ≠ 0),
      a * fractionUnit y hy = fractionUnit x hx := by
  obtain ⟨x, y, hy, h⟩ := IsFractionRing.div_surjective R (a : K)
  have hmap : algebraMap R K y ≠ 0 := by
    simpa using (IsFractionRing.injective R K).ne (mem_nonZeroDivisors_iff_ne_zero.mp hy)
  have he : (a : K) * algebraMap R K y = algebraMap R K x := ((div_eq_iff hmap).mp h).symm
  have hx : x ≠ 0 := by
    intro h₀
    rw [h₀, map_zero] at he
    exact (mul_ne_zero a.ne_zero hmap) he
  exact ⟨x, y, hx, mem_nonZeroDivisors_iff_ne_zero.mp hy, Units.ext he⟩

private theorem coefficient_support (a b : Kˣ) : (Function.support (coefficient hR a b)).Finite := by
  obtain ⟨x, y, hx, hy, ha⟩ := exists_fractionUnits (R := R) a
  obtain ⟨z, w, hz, hw, hb⟩ := exists_fractionUnits (R := R) b
  let ax : Kˣ := fractionUnit x hx
  let ay : Kˣ := fractionUnit y hy
  let bz : Kˣ := fractionUnit z hz
  let bw : Kˣ := fractionUnit w hw
  have hfinite (i j : R) (hi : i ≠ 0) (hj : j ≠ 0) :
      (Function.support (coefficient hR (fractionUnit (K := K) i hi) (fractionUnit j hj))).Finite :=
    (height_one_containing_finite (i * j) (mul_ne_zero hi hj)).subset
      (integral_coefficient_support hR i j hi hj)
  refine (((hfinite x z hx hz).union (hfinite x w hx hw)).union
    ((hfinite y z hy hz).union (hfinite y w hy hw))).subset ?_
  intro p hp
  by_contra hn
  simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hn
  obtain ⟨⟨hxz, hxw⟩, ⟨hyz, hyw⟩⟩ := hn
  have e₁ := coefficient_mul_right hR p ax b bw
  have e₂ := coefficient_mul_right hR p ay b bw
  have e₃ := coefficient_mul_left hR p a ay b
  change a * ay = ax at ha
  change b * bw = bz at hb
  rw [hb, hxz, hxw] at e₁
  rw [hb, hyz, hyw] at e₂
  rw [ha] at e₃
  exact hp (by omega)

private theorem all_coefficients_of_integral
    (h : ∀ (x y : R) (hx : x ≠ 0) (hy : y ≠ 0),
      ∑ᶠ p, coefficient hR (fractionUnit (K := K) x hx) (fractionUnit y hy) p = 0)
    (a b : Kˣ) : ∑ᶠ p, coefficient hR a b p = 0 := by
  let e (x y : Kˣ) := ∑ᶠ p, coefficient hR x y p
  have hl (x y z : Kˣ) : e (x * y) z = e x z + e y z := by
    simp only [e, coefficient_mul_left, finsum_add_distrib (coefficient_support hR x z)
      (coefficient_support hR y z)]
  have hr (x y z : Kˣ) : e x (y * z) = e x y + e x z := by
    simp only [e, coefficient_mul_right, finsum_add_distrib (coefficient_support hR x y)
      (coefficient_support hR x z)]
  obtain ⟨x, y, hx, hy, ha⟩ := exists_fractionUnits (R := R) a
  obtain ⟨z, w, hz, hw, hb⟩ := exists_fractionUnits (R := R) b
  let ax : Kˣ := fractionUnit x hx
  let ay : Kˣ := fractionUnit y hy
  let bz : Kˣ := fractionUnit z hz
  let bw : Kˣ := fractionUnit w hw
  change a * ay = ax at ha
  change b * bw = bz at hb
  have e₁ := hr ax b bw
  have e₂ := hr ay b bw
  have e₃ := hl a ay b
  have hxz : e ax bz = 0 := h x z hx hz
  have hxw : e ax bw = 0 := h x w hx hw
  have hyz : e ay bz = 0 := h y z hy hz
  have hyw : e ay bw = 0 := h y w hy hw
  rw [hb, hxz, hxw] at e₁
  rw [hb, hyz, hyw] at e₂
  rw [ha] at e₃
  change e a b = 0
  omega


private theorem exists_integral_uniformizer (p : HeightOnePrime R) :
    ∃ t : R, Irreducible (algebraMap R (Localization.AtPrime p.ideal) t) := by
  let A := Localization.AtPrime p.ideal
  have : IsDiscreteValuationRing A := localDVR p
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible A
  obtain ⟨t, d, hd⟩ := IsLocalization.exists_mk'_eq p.ideal.primeCompl π
  have hu := IsLocalization.map_units A d
  have h := IsLocalization.mk'_spec A t d
  rw [hd] at h
  exact ⟨t, h ▸ (associated_mul_unit_left π _ hu).symm.irreducible hπ⟩

private theorem local_factor_order (p : HeightOnePrime R) (x : R) (hx : x ≠ 0)
    (π : Localization.AtPrime p.ideal) (hπ : Irreducible π) (i : ℕ)
    (u : (Localization.AtPrime p.ideal)ˣ)
    (h : algebraMap R (Localization.AtPrime p.ideal) x = u * π ^ i) :
    valuationOrder p (fractionUnit (K := K) x hx) = i := by
  have := localDVR p
  have hpow : Ring.ord (Localization.AtPrime p.ideal) (π ^ i) = i := by
    rw [Ring.ord_pow (mem_nonZeroDivisors_iff_ne_zero.mpr hπ.ne_zero), Ring.ord_of_irreducible hπ]
    simp
  have he := fractionOrder_algebraMap _ (show algebraMap R (Localization.AtPrime p.ideal) x ≠ 0 by
    rw [h]; exact mul_ne_zero u.ne_zero (pow_ne_zero _ hπ.ne_zero))
    (fractionUnit (K := K) x hx) (localMap_algebraMap p x).symm
  change fractionOrder (Localization.AtPrime p.ideal) (fractionUnit (K := K) x hx) = _
  rw [he, h, Ring.ord_mul_of_isUnit_left u.isUnit, hpow]
  simp

private theorem coefficient_of_factors (p : HeightOnePrime R) (a b : R) (ha : a ≠ 0) (hb : b ≠ 0)
    (π : Localization.AtPrime p.ideal) (hπ : Irreducible π) (i j : ℕ)
    (u v : (Localization.AtPrime p.ideal)ˣ)
    (hu : algebraMap R (Localization.AtPrime p.ideal) a = u * π ^ i)
    (hv : algebraMap R (Localization.AtPrime p.ideal) b = v * π ^ j) :
    coefficient hR (fractionUnit (K := K) a ha) (fractionUnit b hb) p =
      (j : ℤ) * residueOrder p hR (reduceUnit p u) -
        (i : ℤ) * residueOrder p hR (reduceUnit p v) := by
  let πu : Kˣ := Units.mk0 (localMap (K := K) p π)
    (by simpa using (localMap_injective (K := K) p).ne hπ.ne_zero)
  have hfac (x : R) (hx : x ≠ 0) (n : ℕ) (w : (Localization.AtPrime p.ideal)ˣ)
      (hw : algebraMap R (Localization.AtPrime p.ideal) x = w * π ^ n) :
      fractionUnit (K := K) x hx = Units.map (localMap (K := K) p) w * πu ^ (n : ℤ) := by
    apply Units.ext
    rw [zpow_natCast, Units.val_mul, Units.val_pow_eq_pow_val]
    change algebraMap R K x = localMap p (w : Localization.AtPrime p.ideal) * localMap p π ^ n
    rw [← map_pow, ← map_mul, ← hw, localMap_algebraMap]
  have he : tameUnit hR p (fractionUnit (K := K) a ha) (fractionUnit b hb) =
      u ^ (j : ℤ) * v ^ (-(i : ℤ)) := by
    apply localUnits_injective (K := K) p
    refine (tameUnit_spec hR p _ _).trans ?_
    unfold tameRatio
    rw [local_factor_order p a ha π hπ i u hu, local_factor_order p b hb π hπ j v hv,
      hfac a ha i u hu, hfac b hb j v hv]
    simp only [map_mul, map_zpow, mul_zpow, ← zpow_mul]
    rw [mul_mul_mul_comm, ← zpow_add, show (i : ℤ) * j + (j : ℤ) * (-i) = 0 by ring,
      zpow_zero, mul_one]
    rfl
  unfold coefficient
  rw [he]
  rw [map_mul, map_zpow, map_zpow]
  have hh := (residueHom p hR).map_mul
    ((reduceUnit p u) ^ (j : ℤ)) ((reduceUnit p v) ^ (-(i : ℤ)))
  have hj := (residueHom p hR).map_zpow (reduceUnit p u) (j : ℤ)
  have hi := (residueHom p hR).map_zpow (reduceUnit p v) (-(i : ℤ))
  have hz : residueOrder p hR ((reduceUnit p u) ^ (j : ℤ) *
      (reduceUnit p v) ^ (-(i : ℤ))) =
      residueOrder p hR ((reduceUnit p u) ^ (j : ℤ)) +
        residueOrder p hR ((reduceUnit p v) ^ (-(i : ℤ))) := hh
  change residueOrder p hR ((reduceUnit p u) ^ (j : ℤ)) =
    (j : ℤ) * residueOrder p hR (reduceUnit p u) at hj
  change residueOrder p hR ((reduceUnit p v) ^ (-(i : ℤ))) =
    (-(i : ℤ)) * residueOrder p hR (reduceUnit p v) at hi
  rw [hz, hj, hi]
  ring


private theorem denominator_of_localUnit (p : HeightOnePrime R)
    (u : (Localization.AtPrime p.ideal)ˣ) :
    ∃ d U : R, d ∉ p.ideal ∧ U ∉ p.ideal ∧
      algebraMap R (Localization.AtPrime p.ideal) U =
        algebraMap R (Localization.AtPrime p.ideal) d * u := by
  let A := Localization.AtPrime p.ideal
  obtain ⟨U, d, hd⟩ := IsLocalization.exists_mk'_eq p.ideal.primeCompl (u : A)
  have h := (IsLocalization.mk'_spec' A U d).symm
  rw [hd] at h
  refine ⟨d, U, d.2, ?_, h⟩
  have hu : IsUnit (algebraMap R A U) := by
    rw [h]
    exact (IsLocalization.map_units A d).mul u.isUnit
  exact fun hn ↦ (IsLocalRing.mem_maximalIdeal (algebraMap R A U)).mp
    ((IsLocalization.AtPrime.to_map_mem_maximal_iff A p.ideal U).mpr hn) hu

private theorem residueOrder_cleared_denominator (p : HeightOnePrime R)
    (u : (Localization.AtPrime p.ideal)ˣ) (d U : R) (hd : d ∉ p.ideal) (hU : U ∉ p.ideal)
    (h : algebraMap R (Localization.AtPrime p.ideal) U =
      algebraMap R (Localization.AtPrime p.ideal) d * u) :
    intLength R (MulCoker (R ⧸ p.ideal) U) -
      intLength R (MulCoker (R ⧸ p.ideal) d) = residueOrder p hR (reduceUnit p u) := by
  let A := Localization.AtPrime p.ideal
  let d' : Aˣ := (IsLocalization.map_units A (⟨d, hd⟩ : p.ideal.primeCompl)).unit
  have hdu : ↑d' = algebraMap R A d := IsUnit.unit_spec _
  have hdu' : ↑(reduceUnit p d') = algebraMap R p.ideal.ResidueField d := by
    change IsLocalRing.residue A (d' : A) = _
    rw [hdu, IsScalarTower.algebraMap_apply R A p.ideal.ResidueField]
    rfl
  have hU' : ↑(reduceUnit p (d' * u)) = algebraMap R p.ideal.ResidueField U := by
    change IsLocalRing.residue A ((d' : A) * u) = _
    rw [hdu, ← h, IsScalarTower.algebraMap_apply R A p.ideal.ResidueField]
    rfl
  rw [← residueOrder_integral hR p d hd _ hdu', ← residueOrder_integral hR p U hU _ hU', map_mul]
  have hmul : residueOrder p hR (reduceUnit p d' * reduceUnit p u) =
      residueOrder p hR (reduceUnit p d') + residueOrder p hR (reduceUnit p u) :=
    (residueHom p hR).map_mul _ _
  rw [hmul]
  ring



private theorem branch_euler (p : HeightOnePrime R) (a b : R) (ha : a ≠ 0) (hb : b ≠ 0) :
    (scalarComplex (M := branch (a * b) p) a b (branch_annihilated (a * b) p)).euler =
      -coefficient hR (fractionUnit (K := K) a ha) (fractionUnit b hb) p := by
  let c := a * b
  have hc : c ≠ 0 := mul_ne_zero ha hb
  let A := Localization.AtPrime p.ideal
  let M := branch c p
  let l : R →+* A := algebraMap R A
  have : IsDiscreteValuationRing A := localDVR p
  obtain ⟨t, ht⟩ := exists_integral_uniformizer p
  let π := l t
  have hπ : Irreducible π := ht
  have hinj := IsLocalization.injective A p.ideal.primeCompl_le_nonZeroDivisors
  have ha' : l a ≠ 0 := fun h ↦ ha (hinj (h.trans l.map_zero.symm))
  have hb' : l b ≠ 0 := fun h ↦ hb (hinj (h.trans l.map_zero.symm))
  obtain ⟨i, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha' hπ
  obtain ⟨j, v, hv⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb' hπ
  obtain ⟨d, U, hd, hU, hdu⟩ := denominator_of_localUnit p u
  obtain ⟨e, V, he, hV, hev⟩ := denominator_of_localUnit p v
  have hau : Associated (l a) (π ^ i) := by
    rw [hu]
    exact associated_unit_mul_left _ _ u.isUnit
  have hbv : Associated (l b) (π ^ j) := by
    rw [hv]
    exact associated_unit_mul_left _ _ v.isUnit
  have hc' : Associated (l c) (l a * l b) := by
    change Associated (l (a * b)) _
    rw [map_mul]
  have hassoc : Associated (l c) (l (t ^ i) * l (t ^ j)) := by
    simp only [map_pow]
    exact hc'.trans ((hau.mul_right _).trans (hbv.mul_left _))
  have hI : (Ideal.span ({c} : Set R)).localized' A p.ideal.primeCompl (Algebra.linearMap R A) =
      Ideal.span {l (t ^ (i + j))} := by
    apply (branch_ideal_eq c p).trans
    apply Ideal.span_singleton_eq_span_singleton.mpr
    simpa only [← map_mul, ← pow_add] using hassoc
  have htm (n : ℕ) : (mulMap M t : Module.End R M) ^ n = mulMap M (t ^ n) :=
    (map_pow (algebraMap R (Module.End R M)) t n).symm
  have hnil : (mulMap M t : Module.End R M) ^ (i + j) = 0 := by
    rw [htm]
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change t ^ (i + j) • x.val = 0
    rw [← algebraMap_smul A]
    change Submodule.Quotient.mk (l (t ^ (i + j))) * x.val = 0
    have hz : Submodule.Quotient.mk (p := (Ideal.span ({c} : Set R)).localized'
        A p.ideal.primeCompl (Algebra.linearMap R A)) (l (t ^ (i + j))) = 0 := by
      rw [Submodule.Quotient.mk_eq_zero, hI]
      exact Ideal.mem_span_singleton_self _
    rw [hz, zero_mul]
  have hbase : ∀ m : M, (t ^ i * t ^ j) • m = 0 := fun m ↦ by
    rw [← pow_add]
    have hp := LinearMap.congr_fun hnil m
    rw [htm] at hp
    exact hp
  let D := scalarComplex (M := M) a b (branch_annihilated c p)
  let B := scalarComplex (M := M) (t ^ i) (t ^ j) hbase
  have hD : D.FiniteHomology := ⟨branch_homology_finite hR c hc p a b
      (branch_exact_of_mul_associated c p a b ha' hc'),
    branch_homology_finite hR c hc p b a
      (branch_exact_of_mul_associated c p b a hb' (by rw [mul_comm]; exact hc'))⟩
  have hi : l (t ^ i) ≠ 0 := by rw [map_pow]; exact pow_ne_zero _ hπ.ne_zero
  have hj : l (t ^ j) ≠ 0 := by rw [map_pow]; exact pow_ne_zero _ hπ.ne_zero
  have hB : B.FiniteHomology := ⟨branch_homology_finite hR c hc p (t ^ i) (t ^ j)
      (branch_exact_of_mul_associated c p _ _ hi hassoc),
    branch_homology_finite hR c hc p (t ^ j) (t ^ i)
      (branch_exact_of_mul_associated c p _ _ hj (by rw [mul_comm]; exact hassoc))⟩
  have hpow : Differentials.powers (mulMap M t) (i + j) i hnil (by omega) = B := by
    unfold B Differentials.powers scalarComplex
    congr
    · exact htm i
    · rw [Nat.add_sub_cancel_left]
      exact htm j
  have hB₀ : B.euler = 0 := by
    rw [← hpow]
    exact PeriodicLengthEuler.ofNilpotentPowers _ _ _ _ _ (hpow.symm ▸ hB)
  have ordPow (n : ℕ) : Ring.ord A (π ^ n) = n := by
    rw [Ring.ord_pow (mem_nonZeroDivisors_iff_ne_zero.mpr hπ.ne_zero), Ring.ord_of_irreducible hπ]
    simp
  have hlen₁ : localizedLength p.1 (mulMap M a).range = j := by
    rw [branch_range_length c p a (l a) (l b) ha' (Associated.refl _) hc', hv,
      Ring.ord_mul_of_isUnit_left v.isUnit, ordPow]
  have hlen₂ : localizedLength p.1 (mulMap M b).range = i := by
    rw [branch_range_length c p b (l b) (l a) hb' (Associated.refl _)
      (by rw [mul_comm]; exact hc'), hu, Ring.ord_mul_of_isUnit_left u.isUnit, ordPow]
  have hlen₃ : localizedLength p.1 (mulMap M (t ^ i)).range = j := by
    rw [branch_range_length c p (t ^ i) (l (t ^ i)) (l (t ^ j)) hi (Associated.refl _) hassoc]
    rw [map_pow, ordPow]
  have hlen₄ : localizedLength p.1 (mulMap M (t ^ j)).range = i := by
    rw [branch_range_length c p (t ^ j) (l (t ^ j)) (l (t ^ i)) hj (Associated.refl _)
      (by rw [mul_comm]; exact hassoc)]
    rw [map_pow, ordPow]
  have h₁ := branch_scale_euler hR c hc p a b d e hd he (branch_annihilated c p) hD
  have h₂ := branch_scale_euler hR c hc p (t ^ i) (t ^ j) U V hU hV hbase hB
  dsimp only at h₁ h₂
  rw [hlen₁, hlen₂, ENat.toNat_natCast, ENat.toNat_natCast] at h₁
  rw [hlen₃, hlen₄, ENat.toNat_natCast, ENat.toNat_natCast] at h₂
  have had : d * a = U * t ^ i := by
    apply hinj
    change l (d * a) = l (U * t ^ i)
    have hdu' : l U = l d * (u : A) := hdu
    rw [map_mul, map_mul, map_pow, hdu', hu, mul_assoc]
  have hbe : e * b = V * t ^ j := by
    apply hinj
    change l (e * b) = l (V * t ^ j)
    have hev' : l V = l e * (v : A) := hev
    rw [map_mul, map_mul, map_pow, hev', hv, mul_assoc]
  have hfirst (m : M) : (d * a * (e * b)) • m = 0 := by
    rw [show d * a * (e * b) = (d * e) * (a * b) by ring, mul_smul,
      branch_annihilated, smul_zero]
  have hsecond (m : M) : (U * t ^ i * (V * t ^ j)) • m = 0 := by
    rw [show U * t ^ i * (V * t ^ j) = (U * V) * (t ^ i * t ^ j) by ring, mul_smul,
      hbase, smul_zero]
  have heq : (scalarComplex (M := M) (d * a) (e * b) hfirst).euler =
      (scalarComplex (M := M) (U * t ^ i) (V * t ^ j) hsecond).euler := by
    have h₁' : (scalarComplex (M := M) (d * a) (e * b) hfirst).f =
        (scalarComplex (M := M) (U * t ^ i) (V * t ^ j) hsecond).f :=
      congrArg (mulMap M) had
    have h₂' : (scalarComplex (M := M) (d * a) (e * b) hfirst).g =
        (scalarComplex (M := M) (U * t ^ i) (V * t ^ j) hsecond).g :=
      congrArg (mulMap M) hbe
    unfold scalarComplex at h₁' h₂' ⊢
    congr
  change _ = D.euler - _ + _ at h₁
  change _ = B.euler - _ + _ at h₂
  rw [hB₀] at h₂
  have hdiff₁ := residueOrder_cleared_denominator hR p u d U hd hU hdu
  have hdiff₂ := residueOrder_cleared_denominator hR p v e V he hV hev
  rw [coefficient_of_factors hR p a b ha hb π hπ i j u v hu hv]
  change D.euler = _
  linear_combination -h₁ + h₂ + heq - (j : ℤ) * hdiff₁ + (i : ℤ) * hdiff₂

private theorem integral_reciprocity (a b : R) (ha : a ≠ 0) (hb : b ≠ 0) :
    ∑ᶠ p, coefficient hR (fractionUnit (K := K) a ha) (fractionUnit b hb) p = 0 := by
  classical
  let c := a * b
  letI : Fintype (DividingPrimes c) := (height_one_containing_finite c (mul_ne_zero ha hb)).fintype
  let f := branchMap c
  let D := scalarComplex a b (principalQuotient_annihilated c)
  let B := scalarComplex a b (fun x : ∀ p : DividingPrimes c, branch c p.1 ↦
    funext fun p ↦ branch_annihilated c p.1 (x p))
  have hD : D.FiniteHomology ∧ D.euler = 0 := principalComplex_euler a b ha hb
  have hker := branchMap_kernel_finite hR c (mul_ne_zero ha hb)
  have hcoker := branchMap_cokernel_finite hR c (mul_ne_zero ha hb)
  have hcomm : D.Commutes B f f :=
    scalarComplex_commutes a b (principalQuotient_annihilated c)
      (fun (x : BranchProduct c) ↦ funext fun p ↦ branch_annihilated c p.1 (x p)) f
  have hB := PeriodicLengthEuler.compare D B f hcomm hker hcoker (Or.inl hD.1)
  have hsum := scalarComplex_pi_euler a b (fun p : DividingPrimes c ↦
    branch_annihilated c p.1) hB.2.1
  change B.euler = _ at hsum
  rw [← hB.2.2, hD.2] at hsum
  have hs (p : HeightOnePrime R) (hp : p ∉ {q : HeightOnePrime R | c ∈ q.ideal}) :
      coefficient hR (fractionUnit (K := K) a ha) (fractionUnit b hb) p = 0 := by
    by_contra hn
    exact hp (integral_coefficient_support hR a b ha hb hn)
  have hrestrict :
      ∑ᶠ p, coefficient hR (fractionUnit (K := K) a ha) (fractionUnit b hb) p =
        ∑ j : DividingPrimes c, coefficient hR (fractionUnit (K := K) a ha) (fractionUnit b hb) j.1 := by
    rw [← finsum_eq_sum_of_fintype, finsum_subtype_eq_finsum_cond]
    exact finsum_congr fun p ↦ by
      by_cases hp : c ∈ p.ideal
      · simp [hp]
      · simp [hp, hs p hp]
  rw [hrestrict, ← neg_eq_zero, ← Finset.sum_neg_distrib]
  refine Eq.trans (Finset.sum_congr rfl fun p _ ↦ ?_) hsum.symm
  exact (branch_euler (K := K) hR p.1 a b ha hb).symm

end Local

/-- The sign in the usual tame symbol has zero length order in the quotient. -/
theorem residueOrder_sign (p : HeightOnePrime R) (hR : ringKrullDim R = 2) (n : ℤ) :
    residueOrder p hR ((Units.mk0 (-1 : p.ideal.ResidueField) (by simp)) ^ n) = 0 := by
  let s := Units.mk0 (-1 : p.ideal.ResidueField) (by simp)
  have hs : s ^ 2 = 1 := by
    apply Units.ext
    change (-1 : p.ideal.ResidueField) ^ 2 = 1
    simp
  have hs' : residueOrder p hR s = 0 := by
    have e := congrArg (residueHom p hR) hs
    rw [map_pow, map_one] at e
    have ee : (2 : ℕ) • residueOrder p hR s = 0 := congrArg Multiplicative.toAdd e
    rw [two_nsmul] at ee
    omega
  have e := (residueHom p hR).map_zpow s n
  change residueOrder p hR (s ^ n) = n * residueOrder p hR s at e
  rw [hs', mul_zero] at e
  exact e


theorem reciprocity : reciprocityType.{u,v} := by
  intro R _ _ _ _ _ hR K _ _ _ a b w hw
  have h : ∀ p, w p = tameUnit hR p a b := fun p ↦
    localUnits_injective (K := K) p ((hw p).trans (tameUnit_spec hR p a b).symm)
  simp only [h]
  exact ⟨coefficient_support hR a b, all_coefficients_of_integral hR (integral_reciprocity hR) a b⟩

end SchemeFoundations.NormalLocalTameReciprocity
