import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.DivisorOrdersAndNorms
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowCycleGroups
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FiniteNormalizationTheorem
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FiniteIntegralClosureOfAffineDomain
import Mathlib.RingTheory.Localization.Finiteness
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.NormTrace
import Mathlib.RingTheory.DedekindDomain.PID
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.Data.ENat.BigOperators
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.LinearAlgebra.FreeModule.Norm

open AlgebraicGeometry CategoryTheory IsLocalRing

namespace SchemeFoundations.DivisorOrdersAndNorms

open DivisorOrderSpecs

universe u v

noncomputable section

set_option linter.style.haveILetI false

attribute [local instance] specializationOrder

private def integralClosureMap (A R L : Type*) [CommRing A] [CommRing R] [CommRing L]
    [Algebra A R] [Algebra A L] [Algebra R L] [IsScalarTower A R L] :
    integralClosure A L →+* integralClosure R L where
  toFun c := ⟨c.1, c.2.tower_top (A := R)⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private theorem integralClosureMap_tower (A R L : Type*) [CommRing A] [CommRing R] [CommRing L]
    [Algebra A R] [Algebra A L] [Algebra R L] [IsScalarTower A R L] :
    letI : Algebra (integralClosure A L) (integralClosure R L) :=
      (integralClosureMap A R L).toAlgebra
    IsScalarTower A (integralClosure A L) (integralClosure R L) := by
  letI : Algebra (integralClosure A L) (integralClosure R L) :=
    (integralClosureMap A R L).toAlgebra
  exact IsScalarTower.of_algebraMap_eq fun _ ↦ Subtype.ext rfl

private theorem integralClosureMap_isLocalization {A R : Type*} (L : Type*)
    [CommRing A] [CommRing R] [CommRing L] [Algebra A R] [Algebra A L] [Algebra R L]
    [IsScalarTower A R L] (M : Submonoid A) [IsLocalization M R] :
    letI : Algebra (integralClosure A L) (integralClosure R L) :=
      (integralClosureMap A R L).toAlgebra
    IsLocalization (Algebra.algebraMapSubmonoid (integralClosure A L) M)
      (integralClosure R L) := by
  letI : Algebra (integralClosure A L) (integralClosure R L) :=
    (integralClosureMap A R L).toAlgebra
  letI : IsScalarTower (integralClosure A L) (integralClosure R L) L :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  letI : IsScalarTower A (integralClosure A L) (integralClosure R L) :=
    integralClosureMap_tower A R L
  haveI : IsLocalization (Algebra.algebraMapSubmonoid L M) L := by
    apply IsLocalization.of_le_isUnit
    rintro _ ⟨c, hc, rfl⟩
    rw [IsScalarTower.algebraMap_apply A R L]
    exact (IsLocalization.map_units R (⟨c, hc⟩ : M)).map (algebraMap R L)
  exact IsLocalization.integralClosure (S := L) (Rf := R) (Sf := L) M

set_option backward.isDefEq.respectTransparency false in
private theorem finiteStalkIntegralClosure {k : Type u} [Field k] {X : Scheme.{u}}
    [IsIntegral X] (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] (x : X)
    (L : Type v) [Field L] [Algebra X.functionField L] [Module.Finite X.functionField L] :
    let R := X.presheaf.stalk x
    letI : Algebra R L := Algebra.compHom L (algebraMap R X.functionField)
    Module.Finite R (integralClosure R L) := by
  dsimp only
  let R := X.presheaf.stalk x
  let K := X.functionField
  letI : Algebra R L := Algebra.compHom L (algebraMap R K)
  letI : IsScalarTower R K L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨_, ⟨U : X.Opens, hU, rfl⟩, hx, _⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  let y : U := ⟨x, hx⟩
  letI : Nonempty U := ⟨y⟩
  let A := Γ(X, U)
  letI : Algebra A R := TopCat.Presheaf.algebra_section_stalk X.presheaf y
  let M := (hU.primeIdealOf y).asIdeal.primeCompl
  letI : IsLocalization M R := hU.isLocalization_stalk y
  letI : IsFractionRing A K := functionField_isFractionRing_of_isAffineOpen X U hU
  letI : IsScalarTower A R K := functionField_isScalarTower X U y
  let a : CommRingCat.of k ⟶ A := (Scheme.ΓSpecIso (.of k)).inv ≫ p.appLE ⊤ U le_top
  letI : Algebra k A := a.hom.toAlgebra
  letI : Algebra.FiniteType k A :=
    (p.finiteType_appLE (isAffineOpen_top _) hU le_top).comp
      (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv.finite.finiteType
  letI : Algebra A L := Algebra.compHom L (algebraMap A K)
  letI : IsScalarTower A K L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  letI : IsScalarTower A R L := IsScalarTower.of_algebraMap_eq fun c ↦ by
    change algebraMap K L (algebraMap A K c) =
      algebraMap K L (algebraMap R K (algebraMap A R c))
    rw [IsScalarTower.algebraMap_apply A R K]
  letI : Algebra k L := Algebra.compHom L (algebraMap k A)
  letI : IsScalarTower k A L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let B := integralClosure A L
  let S := integralClosure R L
  letI : Module.Finite A B := (finiteIntegralClosureOfAffineDomain k A K L).1
  letI : Algebra B S := (integralClosureMap A R L).toAlgebra
  letI : IsScalarTower A B S := integralClosureMap_tower A R L
  letI : IsLocalization (Algebra.algebraMapSubmonoid B M) S :=
    integralClosureMap_isLocalization L M
  exact Module.Finite.of_isLocalization A B M

set_option backward.isDefEq.respectTransparency false in
theorem normalizationStalkModel : normalizationStalkModelType.{u} := by
  intro k _ X _ p _ _ x
  dsimp only
  let ν := Specs.SchemeFoundations.IntegralSchemeNormalization.fromNormalization X
  let R := X.presheaf.stalk x
  let K := X.functionField
  obtain ⟨_, ⟨U : X.Opens, hU, rfl⟩, hx, _⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  let y : U := ⟨x, hx⟩
  letI : Nonempty U := ⟨y⟩
  let A := Γ(X, U)
  let W := ν ⁻¹ᵁ U
  let B := CommRingCat.of (integralClosure A K)
  let S := CommRingCat.of (integralClosure R K)
  letI : Algebra A R := TopCat.Presheaf.algebra_section_stalk X.presheaf y
  letI : IsScalarTower A R K := functionField_isScalarTower X U y
  let M := (hU.primeIdealOf y).asIdeal.primeCompl
  letI : IsLocalization M R := hU.isLocalization_stalk y
  letI : Algebra B S := (integralClosureMap A R K).toAlgebra
  letI : IsScalarTower A B S := integralClosureMap_tower A R K
  letI : IsLocalization (Algebra.algebraMapSubmonoid B M) S :=
    integralClosureMap_isLocalization K M
  letI : Algebra.IsPushout A B R S := Algebra.isPushout_of_isLocalization M R B S
  obtain ⟨e, he⟩ := (FiniteNormalizationTheorem.finiteNormalization k X p).2.2.2.2.2.1 U hU
  let i : Spec B ⟶ Spec A := Spec.map (CommRingCat.ofHom (algebraMap A B))
  let j : Spec R ⟶ Spec A := Spec.map (CommRingCat.ofHom (algebraMap A R))
  let β : Spec S ⟶ Spec B := Spec.map (CommRingCat.ofHom (algebraMap B S))
  let γ : Spec S ⟶ Spec R := Spec.map (CommRingCat.ofHom (algebraMap R S))
  have h₁ : IsPullback β γ i j :=
    isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_of_isPushout A B R S)
  have h₂ : IsPullback (e.inv ≫ W.ι) i ν hU.fromSpec := by
    apply (isPullback_morphismRestrict ν U).flip.of_iso e (Iso.refl _) hU.isoSpec (Iso.refl _)
    · simp [W]
    · exact he.symm
    · simp
    · exact hU.isoSpec_hom_fromSpec.symm
  have hj : j ≫ hU.fromSpec = X.fromSpecStalk x :=
    hU.fromSpecStalk_eq_fromSpecStalk hx
  exact ⟨β ≫ e.inv ≫ W.ι, hj ▸ h₁.paste_horiz h₂⟩

private theorem dimensionLEOne {R : Type*} [CommRing R] [IsDomain R]
    (h : ringKrullDim R = 1) : Ring.DimensionLEOne R := by
  letI : FiniteRingKrullDim R := finiteRingKrullDim_iff_ne_bot_and_top.mpr (by
    rw [h]
    exact ⟨WithBot.coe_ne_bot, fun e ↦ ENat.one_ne_top (WithBot.coe_injective e)⟩)
  refine ⟨fun {q} hq hp ↦ ?_⟩
  haveI := hp
  apply Ideal.isMaximal_of_height_eq_ringKrullDim
  have hle := q.height_le_ringKrullDim_of_ne_top hp.ne_top
  rw [h] at hle ⊢
  have hpos : 1 ≤ q.height := Order.one_le_iff_ne_zero.mpr
    (Ideal.height_eq_zero_iff_eq_bot.not.mpr hq)
  exact_mod_cast le_antisymm (show q.height ≤ 1 by exact_mod_cast hle) hpos

private theorem finiteBranches {R S : Type*} [CommRing R] [IsLocalRing R] [CommRing S]
    [Algebra R S] [Module.Finite R S] : Finite (Branches R S) :=
  (Algebra.QuasiFinite.finite_primesOver (S := S) (maximalIdeal R)).to_subtype

private theorem closureDedekind {R K L : Type*} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [Ring.DimensionLEOne R] [Field K] [Algebra R K] [IsFractionRing R K]
    [Field L] [Algebra K L] [Algebra R L] [IsScalarTower R K L] [Module.Finite K L]
    [Module.Finite R (integralClosure R L)] : IsDedekindDomain (integralClosure R L) := by
  let S := integralClosure R L
  letI : IsNoetherianRing S := IsNoetherianRing.of_finite R S
  letI : IsIntegrallyClosed S := integralClosure.isIntegrallyClosedOfFiniteExtension K
  exact (isDedekindDomain_iff S (FractionRing S)).mpr
    ⟨inferInstance, inferInstance, inferInstance,
      fun {_} ↦ (isIntegrallyClosed_iff (FractionRing S)).mp inferInstance⟩

theorem localIntegralClosure : localIntegralClosureType.{u, v} := by
  intro k _ X _ p _ _ x hx L _ _ _
  dsimp only
  let R := X.presheaf.stalk x
  let K := X.functionField
  letI : Algebra R L := Algebra.compHom L (algebraMap R K)
  letI : IsScalarTower R K L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let S := integralClosure R L
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  letI : Module.Finite R S := finiteStalkIntegralClosure p x L
  have hd : ringKrullDim R = 1 := by
    rw [ringKrullDim_stalk_eq_coheight, hx]
    rfl
  letI : Ring.DimensionLEOne R := dimensionLEOne hd
  letI : IsDedekindDomain S := closureDedekind (K := K)
  have hm : (maximalIdeal R) ≠ ⊥ := Ideal.ne_bot_of_height_eq_one (by
    have h := maximalIdeal_height_eq_ringKrullDim (R := R)
    rw [hd] at h
    exact_mod_cast h)
  haveI : Module.IsTorsionFree R S :=
    (Module.isTorsionFree_iff_algebraMap_injective).mpr (by
      intro a b hab
      apply IsFractionRing.injective R K
      apply (algebraMap K L).injective
      exact congrArg (algebraMap S L) hab)
  exact ⟨inferInstance, finiteBranches, fun q ↦
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain S
      (Ideal.ne_bot_of_mem_primesOver hm q.2) _⟩


private theorem length_quotient_of_range {R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : N →ₗ[R] M) (P : Submodule R M) (hP : P ≤ LinearMap.range f) :
    Module.length R (M ⧸ P) =
      Module.length R (N ⧸ P.comap f) + Module.length R (M ⧸ LinearMap.range f) := by
  let f' := (P.comap f).mapQ P f le_rfl
  let g := Submodule.factor hP
  refine Module.length_eq_add_of_exact f' g ?_ (Submodule.factor_surjective hP) ?_
  · rw [← LinearMap.ker_eq_bot]
    dsimp only [f']
    rw [Submodule.ker_mapQ, Submodule.mkQ_map_self]
  · rw [LinearMap.exact_iff]
    dsimp only [f', g]
    rw [Submodule.range_mapQ, Submodule.ker_mapQ, Submodule.comap_id]

private theorem finiteLength_of_finite_torsion {R M : Type*} [CommRing R] [IsNoetherianRing R]
    [Ring.KrullDimLE 1 R] [AddCommGroup M] [Module R M] [Module.Finite R M]
    (hM : Module.IsTorsion R M) : IsFiniteLength R M := by
  obtain ⟨d, hd, hd'⟩ := Submodule.annihilator_top_inter_nonZeroDivisors hM
  let I : Ideal R := Ideal.span {d}
  have hI : I ≤ (⊤ : Submodule R M).annihilator := Ideal.span_le.mpr <| by simpa using hd
  have h : Module.IsTorsionBySet R M I := fun m c ↦
    Submodule.mem_annihilator.mp (hI c.2) m Submodule.mem_top
  letI := h.module
  haveI : RingHomSurjective (Ideal.Quotient.mk I) := ⟨Ideal.Quotient.mk_surjective⟩
  letI : Module.Finite (R ⧸ I) M := Module.Finite.of_surjective h.semilinearMap Function.surjective_id
  haveI : IsArtinian R (R ⧸ I) :=
    (isFiniteLength_iff_isNoetherian_isArtinian.mp (isFiniteLength_quotient_span_singleton R hd')).2
  haveI : IsArtinianRing (R ⧸ I) := isArtinian_of_tower R (show IsArtinian R (R ⧸ I) from inferInstance)
  have hArt : IsArtinian (R ⧸ I) M := inferInstance
  exact isFiniteLength_iff_isNoetherian_isArtinian.mpr
    ⟨inferInstance, (h.semilinearMap.isArtinian_iff_of_bijective Function.bijective_id).mpr hArt⟩

private theorem length_span_map_eq_ord {R K : Type*} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [Ring.KrullDimLE 1 R] [Field K] [Algebra R K] [IsFractionRing R K]
    [Module.Finite R (integralClosure R K)] (a : R) (ha : a ≠ 0) :
    Module.length R (integralClosure R K ⧸ Ideal.span {algebraMap R (integralClosure R K) a}) =
      Ring.ord R a := by
  let S := integralClosure R K
  let i : R →ₗ[R] S := Algebra.linearMap R S
  let t : S →ₗ[R] S := a • LinearMap.id
  let A : Ideal R := Ideal.span {a}
  let P := Submodule.map i A
  let U := LinearMap.range i
  let V : Ideal S := Ideal.span {algebraMap R S a}
  have hi : Function.Injective i := FaithfulSMul.algebraMap_injective R S
  have hia : algebraMap R S a ≠ 0 := (map_ne_zero_iff _ hi).mpr ha
  have ht : Function.Injective t := by
    change Function.Injective (fun x : S ↦ a • x)
    simp only [Algebra.smul_def]
    exact mul_right_injective₀ hia
  have hP : P ≤ U := LinearMap.map_le_range
  have hmap : P = U.map t := by
    ext z
    constructor
    · rintro ⟨r, hr, rfl⟩
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hr
      exact ⟨i c, ⟨c, rfl⟩, by simp [i, t, Algebra.smul_def]⟩
    · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
      exact ⟨a * c, Ideal.mem_span_singleton.mpr (dvd_mul_right _ _),
        by simp [i, t, Algebra.smul_def]⟩
  have hV : LinearMap.range t = V.restrictScalars R := by
    ext z
    change (∃ c : S, a • c = z) ↔ z ∈ V
    simp only [Algebra.smul_def, V, Ideal.mem_span_singleton, Dvd.dvd, eq_comm]
  have hC : Module.length R (S ⧸ U) ≠ ⊤ := by
    apply Module.length_ne_top_iff.mpr
    apply finiteLength_of_finite_torsion
    intro c
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective U c
    obtain ⟨⟨n, d⟩, h⟩ := IsLocalization.surj (nonZeroDivisors R) (algebraMap S K z)
    refine ⟨d, ?_⟩
    change Submodule.Quotient.mk ((d : R) • z) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    refine ⟨n, ?_⟩
    apply FaithfulSMul.algebraMap_injective S K
    simpa [i, Algebra.smul_def, ← IsScalarTower.algebraMap_apply, mul_comm] using h.symm
  have h₁ := length_quotient_of_range i P hP
  rw [show P.comap i = A from Submodule.comap_map_eq_of_injective hi A] at h₁
  have h₂ := length_quotient_of_range t P (hmap.le.trans LinearMap.map_le_range)
  rw [show P.comap t = U by rw [hmap, Submodule.comap_map_eq_of_injective ht], hV] at h₂
  apply ENat.add_left_injective_of_ne_top hC
  change Module.length R (S ⧸ V.restrictScalars R) + Module.length R (S ⧸ U) =
    Module.length R (R ⧸ A) + Module.length R (S ⧸ U)
  rw [add_comm _ (Module.length R (S ⧸ U)), ← h₂, h₁]

private theorem ord_norm_eq_quotientLength {R S : Type*} [CommRing R] [IsDomain R]
    [Ring.KrullDimLE 1 R] [IsPrincipalIdealRing R] [CommRing S] [IsDomain S]
    [Algebra R S] [Module.Free R S] [Module.Finite R S] {a : S} (ha : a ≠ 0) :
    Ring.ord R (Algebra.norm R a) = Module.length R (S ⧸ Ideal.span {a}) := by
  classical
  let b := Module.Free.chooseBasis R S
  let I : Ideal S := Ideal.span {a}
  have hI : I ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr ha
  rw [Ring.ord_eq_of_associated (associated_norm_prod_smith b ha),
    (I.quotientEquivPiSpan b hI).length_eq, Module.length_pi_of_fintype]
  change Ring.ord R (∏ i, I.smithCoeffs b hI i) =
    ∑ i, Ring.ord R (I.smithCoeffs b hI i)
  have hn (i : Module.Free.ChooseBasisIndex R S) :
      I.smithCoeffs b hI i ∈ nonZeroDivisors R :=
    mem_nonZeroDivisors_of_ne_zero (I.smithCoeffs_ne_zero b hI i)
  have h (s : Finset (Module.Free.ChooseBasisIndex R S)) :
      Ring.ord R (∏ i ∈ s, I.smithCoeffs b hI i) =
        ∑ i ∈ s, Ring.ord R (I.smithCoeffs b hI i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, Ring.ord_mul' _ (hn i), ih]
  exact h Finset.univ

private theorem branchMaximal {R S : Type*} [CommRing R] [IsLocalRing R] [CommRing S]
    [Algebra R S] [Algebra.IsIntegral R S] (q : Branches R S) : q.1.IsMaximal := by
  apply Ideal.IsIntegral.isMaximal_of_isMaximal_under (R := R)
  rw [← Ideal.over_def q.1 (maximalIdeal R)]
  infer_instance

private def branchOfMaximal {R S : Type*} [CommRing R] [IsLocalRing R] [CommRing S]
    [Algebra R S] [Algebra.IsIntegral R S] (q : Ideal S) [q.IsMaximal] : Branches R S :=
  ⟨q, inferInstance, ⟨(eq_maximalIdeal (Ideal.isMaximal_under_of_isIntegral_of_isMaximal q)).symm⟩⟩

private theorem semilocalPID {R S : Type*} [CommRing R] [IsLocalRing R] [CommRing S]
    [IsDedekindDomain S] [Algebra R S] [Algebra.IsIntegral R S] [Finite (Branches R S)] :
    IsPrincipalIdealRing S := by
  let f : {I : Ideal S // I.IsMaximal} → Branches R S := fun q ↦
    letI : q.1.IsMaximal := q.2
    branchOfMaximal q.1
  letI : Finite ↑({I : Ideal S | I.IsMaximal} : Set (Ideal S)) :=
    Finite.of_injective f fun _ _ h ↦ Subtype.ext (congrArg (fun q : Branches R S ↦ q.1) h)
  exact IsPrincipalIdealRing.of_finite_maximals (Set.toFinite _)

private theorem quotientLength_mul {R S : Type*} [CommRing R] [CommRing S] [IsDomain S]
    [Algebra R S] (i a : S) (hi : i ≠ 0) :
    Module.length R (S ⧸ Ideal.span {i * a}) =
      Module.length R (S ⧸ Ideal.span {i}) + Module.length R (S ⧸ Ideal.span {a}) := by
  let f := (LinearMap.mul S S i).restrictScalars R
  let P := (Ideal.span {i * a}).restrictScalars R
  have hr : LinearMap.range f = (Ideal.span {i}).restrictScalars R := by
    ext x
    change (∃ y : S, i * y = x) ↔ x ∈ Ideal.span {i}
    rw [Ideal.mem_span_singleton, Dvd.dvd]
    exact exists_congr fun _ ↦ eq_comm
  have hp : P ≤ LinearMap.range f := by
    rw [hr]
    exact Ideal.span_singleton_le_span_singleton.mpr (dvd_mul_right i a)
  have hc : P.comap f = (Ideal.span {a}).restrictScalars R := by
    ext x
    change i * x ∈ Ideal.span {i * a} ↔ x ∈ Ideal.span {a}
    simp only [Ideal.mem_span_singleton, Dvd.dvd, mul_assoc]
    exact exists_congr fun _ ↦ ⟨mul_left_cancel₀ hi, congrArg (i * ·)⟩
  have h := length_quotient_of_range f P hp
  rw [hc, hr] at h
  exact h.trans (add_comm ..)

private noncomputable def branchLength {R S : Type*} [CommRing R] [IsLocalRing R] [CommRing S]
    [Algebra R S] (q : Branches R S) (a : S) : ℕ∞ :=
  Ring.ord (Localization.AtPrime q.1) (algebraMap S (Localization.AtPrime q.1) a)

private theorem branchLength_ne_top {R S : Type*} [CommRing R] [IsLocalRing R] [CommRing S]
    [Algebra R S] [IsDedekindDomain S] (q : Branches R S) {a : S} (ha : a ≠ 0) :
    branchLength q a ≠ ⊤ := by
  let T := Localization.AtPrime q.1
  exact Ring.ord_ne_top (mem_nonZeroDivisors_of_ne_zero
    (map_ne_zero_iff _ (IsLocalization.injective T q.1.primeCompl_le_nonZeroDivisors) |>.mpr ha))

private theorem quotientLength_eq_sum {R S : Type*} [CommRing R] [IsLocalRing R] [CommRing S]
    [IsDedekindDomain S] [Algebra R S] [Algebra.IsIntegral R S] [Module.Finite R S] [Fintype (Branches R S)]
    [IsPrincipalIdealRing S] (a : S) (ha : a ≠ 0) :
    Module.length R (S ⧸ Ideal.span {a}) =
      ∑ q : Branches R S, (q.1.inertiaDeg R : ℕ∞) * branchLength q a := by
  classical
  have hprime (i : S) (hi : Irreducible i) :
      Module.length R (S ⧸ Ideal.span {i}) =
        ∑ q : Branches R S, (q.1.inertiaDeg R : ℕ∞) * branchLength q i := by
    let I : Ideal S := Ideal.span {i}
    letI : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hi
    let q₀ : Branches R S := branchOfMaximal I
    have hq₀ : branchLength q₀ i = 1 := by
      let T := Localization.AtPrime q₀.1
      change Ring.ord T (algebraMap S T i) = 1
      have hmap : Ideal.span {algebraMap S T i} = maximalIdeal T :=
        by
          have hmap := IsLocalization.AtPrime.map_eq_maximalIdeal q₀.1 T
          change Ideal.map (algebraMap S T) (Ideal.span {i}) = maximalIdeal T at hmap
          simpa only [Ideal.map_span, Set.image_singleton] using hmap
      rw [Ring.ord, hmap]
      letI : Field (T ⧸ maximalIdeal T) := Ideal.Quotient.field _
      rw [Module.length_eq_of_surjective (R := T ⧸ maximalIdeal T) Ideal.Quotient.mk_surjective,
        Module.length_eq_finrank, Module.finrank_self, Nat.cast_one]
    rw [Finset.sum_eq_single q₀, hq₀, mul_one]
    · letI : Field (R ⧸ maximalIdeal R) := Ideal.Quotient.field _
      letI : Field (S ⧸ I) := Ideal.Quotient.field _
      change Module.length R (S ⧸ I) = (I.inertiaDeg R : ℕ∞)
      haveI : I.LiesOver (maximalIdeal R) := q₀.2.2
      rw [Ideal.inertiaDeg_eq_of_isMaximal (maximalIdeal R) I,
        Module.length_eq_of_surjective (R := R ⧸ maximalIdeal R) Ideal.Quotient.mk_surjective,
        Module.length_eq_finrank]
    · intro q _ hne
      letI : q.1.IsMaximal := branchMaximal q
      have hnot : i ∉ q.1 := fun h ↦ hne (Subtype.ext
        ((‹I.IsMaximal›.eq_of_le (Ideal.IsPrime.ne_top') ((q.1.span_singleton_le_iff_mem).mpr h)).symm))
      have hu : IsUnit (algebraMap S (Localization.AtPrime q.1) i) :=
        (IsLocalization.AtPrime.isUnit_to_map_iff _ q.1 i).mpr hnot
      simp [branchLength, Ring.ord_of_isUnit hu]
    · exact fun h ↦ (h (Finset.mem_univ _)).elim
  revert ha
  induction a using WfDvdMonoid.induction_on_irreducible with
  | zero => exact fun h ↦ (h rfl).elim
  | unit a h =>
    intro _
    rw [Ideal.span_singleton_eq_top.mpr h]
    simp [Module.length_eq_zero, branchLength, Ring.ord_of_isUnit (h.map _)]
  | mul a i ha hi ih =>
    intro _
    rw [quotientLength_mul i a hi.ne_zero, hprime i hi, ih ha, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro q _
    simp only [branchLength, map_mul]
    rw [ Ring.ord_mul' _ (mem_nonZeroDivisors_of_ne_zero
      (map_ne_zero_iff _ (IsLocalization.injective (Localization.AtPrime q.1)
        q.1.primeCompl_le_nonZeroDivisors) |>.mpr hi.ne_zero)), mul_add]

private theorem weightedOrder_eq_length_sub {R S : Type*} [CommRing R] [IsLocalRing R] [CommRing S]
    [IsDedekindDomain S] [Algebra R S] [Algebra.IsIntegral R S] [Module.Finite R S] [Fintype (Branches R S)]
    [IsPrincipalIdealRing S] {a b : S} (ha : a ≠ 0) (hb : b ≠ 0) :
    weightedOrder (R := R) a b =
      ((Module.length R (S ⧸ Ideal.span {a})).toNat : ℤ) -
      ((Module.length R (S ⧸ Ideal.span {b})).toNat : ℤ) := by
  rw [weightedOrder, finsum_eq_sum_of_fintype, quotientLength_eq_sum a ha,
    quotientLength_eq_sum b hb, ENat.toNat_sum, ENat.toNat_sum]
  · simp only [ENat.toNat_mul, ENat.toNat_natCast, Nat.cast_sum, Nat.cast_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro q _
    rw [mul_sub]
    rfl
  · intro q _
    lift branchLength q b to ℕ using branchLength_ne_top q hb with n
    rw [← ENat.natCast_mul]
    exact ENat.natCast_ne_top _
  · intro q _
    lift branchLength q a to ℕ using branchLength_ne_top q ha with n
    rw [← ENat.natCast_mul]
    exact ENat.natCast_ne_top _

theorem normalizationOrder : normalizationOrderType.{u} := by
  intro k _ X _ p _ _ x hx
  dsimp only
  let R := X.presheaf.stalk x
  let K := X.functionField
  let S := integralClosure R K
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  letI : Module.Finite R S := finiteStalkIntegralClosure p x K
  have hd : ringKrullDim R = 1 := by
    rw [ringKrullDim_stalk_eq_coheight, hx]
    rfl
  letI : Ring.DimensionLEOne R := dimensionLEOne hd
  letI : IsDedekindDomain S := closureDedekind (K := K)
  letI : Finite (Branches R S) := finiteBranches
  letI : Fintype (Branches R S) := Fintype.ofFinite _
  letI : IsPrincipalIdealRing S := semilocalPID (R := R)
  intro a b
  have h := ChowCycleGroups.principalOrderLength (X := X) x hx a b
  refine ⟨h, ?_⟩
  rw [weightedOrder_eq_length_sub
      (R := R) (a := algebraMap R S a.1) (b := algebraMap R S b.1)
      (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective R S) |>.mpr
        (mem_nonZeroDivisors_iff_ne_zero.mp a.2))
      (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective R S) |>.mpr
        (mem_nonZeroDivisors_iff_ne_zero.mp b.2)),
    length_span_map_eq_ord _ (mem_nonZeroDivisors_iff_ne_zero.mp a.2),
    length_span_map_eq_ord _ (mem_nonZeroDivisors_iff_ne_zero.mp b.2)]
  exact h

theorem normOrder : normOrderType.{u, v} := by
  intro k _ X _ p _ _ x hx _ L _ _ _
  dsimp only
  let R := X.presheaf.stalk x
  let K := X.functionField
  letI : Algebra R L := Algebra.compHom L (algebraMap R K)
  letI : IsScalarTower R K L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let S := integralClosure R L
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  letI : Module.Finite R S := finiteStalkIntegralClosure p x L
  have hd : ringKrullDim R = 1 := by
    rw [ringKrullDim_stalk_eq_coheight, hx]
    rfl
  letI : Ring.DimensionLEOne R := dimensionLEOne hd
  letI : IsDedekindDomain S := closureDedekind (K := K)
  letI : Finite (Branches R S) := finiteBranches
  letI : Fintype (Branches R S) := Fintype.ofFinite _
  letI : IsPrincipalIdealRing S := semilocalPID (R := R)
  have hm : (maximalIdeal R) ≠ ⊥ := Ideal.ne_bot_of_height_eq_one (by
    have h := maximalIdeal_height_eq_ringKrullDim (R := R)
    rw [hd] at h
    exact_mod_cast h)
  haveI : IsDedekindDomain R := (isDedekindDomain_iff R K).mpr
    ⟨inferInstance, inferInstance, inferInstance, fun {_} ↦ (isIntegrallyClosed_iff K).mp inferInstance⟩
  haveI : IsDiscreteValuationRing R :=
    ((IsDiscreteValuationRing.TFAE R (isField_iff_maximalIdeal_eq.not.mpr hm)).out 1 3).mpr (show IsDedekindDomain R from inferInstance)
  haveI : Module.IsTorsionFree R L := .trans_faithfulSMul R K L
  haveI : Module.IsTorsionFree R S := IsIntegralClosure.isTorsionFree R L
  haveI : Module.Free R S := Module.free_iff_isTorsionFree.mpr inferInstance
  haveI : IsLocalization (Algebra.algebraMapSubmonoid S (nonZeroDivisors R)) L :=
    IsIntegralClosure.isLocalization R K L S
  intro a b ha hb
  let aa : nonZeroDivisors R :=
    ⟨Algebra.norm R a, mem_nonZeroDivisors_of_ne_zero (Algebra.norm_ne_zero_iff.mpr ha)⟩
  let bb : nonZeroDivisors R :=
    ⟨Algebra.norm R b, mem_nonZeroDivisors_of_ne_zero (Algebra.norm_ne_zero_iff.mpr hb)⟩
  have hn :
      Algebra.norm K (algebraMap S L a / algebraMap S L b) =
        IsLocalization.mk' K aa.1 bb := by
    rw [IsFractionRing.mk'_eq_div]
    simp only [aa, bb, div_eq_mul_inv, map_mul, Algebra.norm_inv,
      Algebra.norm_localization R (nonZeroDivisors R)]
  rw [hn, ChowCycleGroups.principalOrderLength (X := X) x hx aa bb,
    weightedOrder_eq_length_sub (R := R) ha hb]
  change ((Ring.ord R (Algebra.norm R a)).toNat : ℤ) -
      ((Ring.ord R (Algebra.norm R b)).toNat : ℤ) = _
  rw [ord_norm_eq_quotientLength ha, ord_norm_eq_quotientLength hb]

end
end SchemeFoundations.DivisorOrdersAndNorms
