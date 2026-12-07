import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.DegreeOfCurvePullback
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CurveDivisorDegree
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FiniteMapsOfNormalCurves
import Mathlib.Algebra.Group.Int.TypeTags
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.RingTheory.RamificationInertia.Basic
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Order
open SchemeFoundations.Specs.IntegralCurves (NormalProperCurve genericStalkMap map_genericPoint)
open SchemeFoundations.DivisorSpecs
open Specs.SchemeFoundations.CurveDivisorDegree (IsWeilImage degreeValue)
open Specs.SchemeFoundations.DegreeOfCurvePullback
open scoped AlgebraicGeometry

universe u

namespace SchemeFoundations.DegreeOfCurvePullback

noncomputable section

set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false

def ramificationIndex : ramificationIndexType.{u} := ramificationIndexValue

theorem weightedSum : weightedSumType.{u} := CurveDivisorDegree.weightedSum

theorem eulerFormula : eulerFormulaType.{u} := CurveDivisorDegree.eulerFormula

theorem principalDegreeZero : principalDegreeZeroType.{u} := CurveDivisorDegree.principalDegreeZero

theorem finiteLocallyFreeDegree : finiteLocallyFreeDegreeType.{u} :=
  FiniteMapsOfNormalCurves.finiteLocallyFree_degree

open private coheight_genericPoint coheight_eq_one_of_ne_generic closed_of_coheight_one
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CurveDivisorDegree
open private functionFieldPullback_stalk from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierAndWeilDivisors

local instance (X : Scheme.{u}) : PartialOrder X := specializationOrder X

variable {k : Type u} [Field k] {X Y : NormalProperCurve k}

private lemma closed_ne_generic (X : NormalProperCurve k) {x : X.scheme}
    (hx : IsClosed ({x} : Set X.scheme)) : x ≠ genericPoint X.scheme := by
  rintro rfl
  have hall (z : X.scheme) : z = genericPoint X.scheme := by
    have h : z ∈ closure ({genericPoint X.scheme} : Set X.scheme) :=
      (genericPoint_spec X.scheme).def.symm ▸ Set.mem_univ z
    rwa [hx.closure_eq, Set.mem_singleton_iff] at h
  letI : Subsingleton X.scheme := ⟨fun x y ↦ (hall x).trans (hall y).symm⟩
  have h := (krullDim_nonpos_of_subsingleton (α := X.scheme))
  rw [← krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X.scheme)),
    ← topologicalKrullDim, X.isCurve.2.2.2] at h
  exact (not_le_of_gt (show (0 : WithBot ℕ∞) < 1 by decide)) h

private lemma ord_algebraMap_eq_length {S : Scheme.{u}} [IsIntegral S] [IsLocallyNoetherian S]
    {x : S} (hx : coheight x = 1) (a : S.presheaf.stalk x) (ha : a ≠ 0) :
    Scheme.ord (algebraMap (S.presheaf.stalk x) S.functionField a) x =
      ((Ring.ord (S.presheaf.stalk x) a).toNat : ℤ) := by
  letI := krullDimLE_of_coheight_le hx.le
  have haq := (mem_nonZeroDivisors_iff_ne_zero.mpr ha)
  rw [Scheme.ord_eq_iff hx ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 ha)]
  rw [Scheme.ordHom, Ring.ordFrac_eq_ord _ ha]
  exact Ring.ordMonoidWithZeroHom_eq_coe _ haq (ENat.natCast_toNat (Ring.ord_ne_top haq)).symm

private lemma uniformizer_order (f : X.scheme ⟶ Y.scheme) [IsDominant f]
    (x : X.scheme) (hy : coheight (f x) = 1)
    (t : Y.scheme.presheaf.stalk (f x))
    (ht : Ideal.span {t} = IsLocalRing.maximalIdeal (Y.scheme.presheaf.stalk (f x))) :
    Scheme.ord (algebraMap (X.scheme.presheaf.stalk x) X.scheme.functionField
      (f.stalkMap x t)) x = (ramificationIndexValue f x : ℤ) := by
  have hy' := closed_of_coheight_one Y hy
  have hx : coheight x = 1 := coheight_eq_one_of_ne_generic X (fun h ↦
    closed_ne_generic Y hy' (h ▸ map_genericPoint f))
  letI := CartierWeilComparison.stalk_isDVR Y.normal hy
  have htirr := (IsDiscreteValuationRing.irreducible_iff_uniformizer t).2 ht.symm
  have ht' : f.stalkMap x t ≠ 0 := by
    intro he
    have he' := functionFieldPullback_stalk f x t
    rw [he, map_zero, map_eq_zero_iff _ (RingHom.injective _),
      map_eq_zero_iff _ (IsFractionRing.injective _ _)] at he'
    exact htirr.ne_zero he'
  rw [ord_algebraMap_eq_length hx _ ht']
  unfold ramificationIndexValue Ring.ord
  rw [← ht, Ideal.map_span, Set.image_singleton]

theorem uniformizerOrder : uniformizerOrderType.{u} := by
  intro k _ X Y f hf hnc x hx t ht
  obtain ⟨h, _⟩ := finiteLocallyFreeDegree X Y f hf hnc
  letI := h
  exact uniformizer_order f x (coheight_eq_one_of_ne_generic Y (closed_ne_generic Y hx)) t ht

private lemma ord_unit_mul_zpow {S : Scheme.{u}} [IsIntegral S] [IsLocallyNoetherian S]
    {x : S} (hx : coheight x = 1) (u : (S.presheaf.stalk x)ˣ)
    (a : S.functionField) (ha : a ≠ 0) (n : ℤ) :
    Scheme.ord (algebraMap (S.presheaf.stalk x) S.functionField u.val * a ^ n) x =
      Scheme.ord a x * n := by
  let R := S.presheaf.stalk x
  letI := krullDimLE_of_coheight_le hx.le
  have hu : S.ordHom x hx (algebraMap R S.functionField u.val) = 1 :=
    Ring.ordFrac_of_isUnit u.isUnit
  have hnonzero : algebraMap R S.functionField u.val * a ^ n ≠ 0 :=
    mul_ne_zero (u.isUnit.map (algebraMap R S.functionField)).ne_zero (zpow_ne_zero _ ha)
  rw [Scheme.ord_eq_iff hx hnonzero, map_mul, hu, one_mul, map_zpow₀,
    Int.ofAdd_mul, WithZero.coe_zpow, (Scheme.ord_eq_iff hx ha).mp rfl]

private lemma order_pullback (f : X.scheme ⟶ Y.scheme) [IsDominant f] [IsFinite f]
    (x : X.scheme) (a : Y.scheme.functionFieldˣ) :
    Scheme.ord (functionFieldPullback f a.val) x =
      (ramificationIndexValue f x : ℤ) * Scheme.ord a.val (f x) := by
  by_cases hxg : x = genericPoint X.scheme
  · simp [hxg, map_genericPoint f, coheight_genericPoint]
  have hx := coheight_eq_one_of_ne_generic X hxg
  have hclosed : IsClosed ({f x} : Set Y.scheme) := by
    simpa only [Set.image_singleton] using
      f.isClosedMap _ (closed_of_coheight_one X hx)
  have hy := coheight_eq_one_of_ne_generic Y (closed_ne_generic Y hclosed)
  letI := CartierWeilComparison.stalk_isDVR Y.normal hy
  letI := krullDimLE_of_coheight_le hy.le
  let R := Y.scheme.presheaf.stalk (f x)
  let S := X.scheme.presheaf.stalk x
  let F := Y.scheme.functionField
  let K := X.scheme.functionField
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible R
  have htne : algebraMap R F t ≠ 0 := fun h ↦
    ht.ne_zero (IsFractionRing.injective R F (h.trans (map_zero _).symm))
  have htne' : algebraMap S K (f.stalkMap x t) ≠ 0 := by
    rw [← functionFieldPullback_stalk]
    exact (map_ne_zero_iff _ (functionFieldPullback f).injective).2 htne
  have htord : Scheme.ord (algebraMap R F t) (f x) = 1 :=
    (Scheme.ord_eq_iff hy htne).2 (Ring.ordFrac_irreducible ht)
  obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible
    ht a.ne_zero
  change a.val = algebraMap R F u.val * (algebraMap R F t) ^ n at hu
  rw [hu, map_mul, map_zpow₀, functionFieldPullback_stalk, functionFieldPullback_stalk]
  let v : Sˣ := Units.map (f.stalkMap x).hom.toMonoidHom u
  change Scheme.ord (algebraMap S K v.val * (algebraMap S K (f.stalkMap x t)) ^ n) x =
    (ramificationIndexValue f x : ℤ) *
      Scheme.ord (algebraMap R F u.val * (algebraMap R F t) ^ n) (f x)
  rw [ord_unit_mul_zpow hx v _ htne', ord_unit_mul_zpow hy u _ htne, htord, one_mul]
  rw [uniformizer_order f x hy t ((IsDiscreteValuationRing.irreducible_iff_uniformizer t).1 ht).symm]

/-- Identify the affine algebra invariants using the isomorphism of stalk maps. -/
private lemma ramification_and_inertia_affine (f : X.scheme ⟶ Y.scheme)
    {U : Y.scheme.Opens} (hU : IsAffineOpen U) (x : X.scheme) (hx : f x ∈ U) :
    let V := f ⁻¹ᵁ U
    letI := (f.app U).hom.toAlgebra
    ∀ (hV : IsAffineOpen V),
      let q := (hV.primeIdealOf ⟨x, hx⟩).asIdeal
      q.ramificationIdx Γ(Y.scheme, U) = ramificationIndexValue f x ∧
      q.inertiaDeg Γ(Y.scheme, U) = f.residueDegree x := by
  dsimp only
  intro hV
  let V := f ⁻¹ᵁ U
  let R := Γ(Y.scheme, U)
  let S := Γ(X.scheme, V)
  let φ := f.app U
  letI : Algebra R S := φ.hom.toAlgebra
  let P := hU.primeIdealOf ⟨f x, hx⟩
  let Q := hV.primeIdealOf ⟨x, hx⟩
  let p := P.asIdeal
  let q := Q.asIdeal
  letI : p.IsPrime := P.isPrime
  letI : q.IsPrime := Q.isPrime
  have hpq : p = q.comap φ.hom := by
    rw [show φ = f.appLE U V le_rfl from f.app_eq_appLE]
    exact congrArg PrimeSpectrum.asIdeal
      (IsAffineOpen.comap_primeIdealOf_appLE U hU V hV le_rfl hx).symm
  letI : q.LiesOver p := ⟨hpq⟩
  letI := Localization.AtPrime.algebraOfLiesOver p q
  let g := Localization.localRingHom p q φ.hom hpq
  let E := IsAffineOpen.arrowStalkMapIso f U hU V hV le_rfl hx
  let i : Y.scheme.presheaf.stalk (f x) ≃+* Localization.AtPrime p :=
    (asIso E.hom.left).commRingCatIsoToRingEquiv
  let j : X.scheme.presheaf.stalk x ≃+* Localization.AtPrime q :=
    (asIso E.hom.right).commRingCatIsoToRingEquiv
  have hcomm : g.comp i.toRingHom = j.toRingHom.comp (f.stalkMap x).hom := by
    have h := congrArg CommRingCat.Hom.hom E.hom.w
    have h' : p = q.comap (f.appLE U V le_rfl).hom :=
      congrArg PrimeSpectrum.asIdeal
        (IsAffineOpen.comap_primeIdealOf_appLE U hU V hV le_rfl hx).symm
    change (Localization.localRingHom p q (f.appLE U V le_rfl).hom h').comp i.toRingHom =
      j.toRingHom.comp (f.stalkMap x).hom at h
    have hg : Localization.localRingHom p q (f.appLE U V le_rfl).hom h' = g := by
      apply IsLocalization.ringHom_ext p.primeCompl
      ext a
      simp only [RingHom.comp_apply, g, Localization.localRingHom_to_map,
        show f.appLE U V le_rfl = φ from f.appLE_eq_app]
    exact hg ▸ h
  have hm : (IsLocalRing.maximalIdeal (Y.scheme.presheaf.stalk (f x))).map
      i.toRingHom = p.map (algebraMap R (Localization.AtPrime p)) :=
    (IsLocalRing.map_maximalIdeal_of_surjective i.toRingHom i.surjective).trans
      (Localization.AtPrime.map_eq_maximalIdeal (I := p)).symm
  refine ⟨?_, ?_⟩
  · rw [Ideal.ramificationIdx_eq p q, ramificationIndexValue,
      Module.length_quotient, Module.length_quotient]
    congr 1
    rw [← Order.coheight_orderIso j.idealComapOrderIso.symm]
    congr 1
    rw [RingEquiv.idealComapOrderIso_symm_apply]
    change p.map (algebraMap R (Localization.AtPrime q)) =
      ((IsLocalRing.maximalIdeal (Y.scheme.presheaf.stalk (f x))).map
        (f.stalkMap x).hom).map j.toRingHom
    rw [Ideal.map_map, ← hcomm, ← Ideal.map_map, hm, Ideal.map_map]
    congr 1
    exact IsScalarTower.algebraMap_eq R (Localization.AtPrime p) (Localization.AtPrime q)
  · rw [Ideal.inertiaDeg_eq p q]
    symm
    letI : Algebra (IsLocalRing.ResidueField (Y.scheme.presheaf.stalk (f x)))
        (IsLocalRing.ResidueField (X.scheme.presheaf.stalk x)) := (f.residueFieldMap x).hom.toAlgebra
    change Module.finrank (IsLocalRing.ResidueField (Y.scheme.presheaf.stalk (f x)))
      (IsLocalRing.ResidueField (X.scheme.presheaf.stalk x)) = _
    apply Algebra.finrank_eq_of_equiv_equiv
      (IsLocalRing.ResidueField.mapEquiv i) (IsLocalRing.ResidueField.mapEquiv j)
    letI : IsLocalHom i.toRingHom := IsLocalHom.of_surjective _ i.surjective
    letI : IsLocalHom j.toRingHom := IsLocalHom.of_surjective _ j.surjective
    change (IsLocalRing.ResidueField.map g).comp (IsLocalRing.ResidueField.map i.toRingHom) =
      (IsLocalRing.ResidueField.map j.toRingHom).comp
        (IsLocalRing.ResidueField.map (f.stalkMap x).hom)
    rw [← IsLocalRing.ResidueField.map_comp, ← IsLocalRing.ResidueField.map_comp]
    congr 1

/-- Compute the fibre rank by summing the dimensions of its Artinian local factors. -/
private lemma fibre_sum_eq_rank (f : X.scheme ⟶ Y.scheme) [IsFinite f] [Flat f]
    (y : Y.scheme) :
    (∑ᶠ x : {x : X.scheme // f x = y}, ramificationIndexValue f x.val * f.residueDegree x.val) =
      f.finrank y := by
  classical
  obtain ⟨U, hU, hy, _⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := y) trivial
  let V := f ⁻¹ᵁ U
  have hV : IsAffineOpen V := hU.preimage f
  let R := Γ(Y.scheme, U)
  let S := Γ(X.scheme, V)
  let φ : R ⟶ S := f.app U
  letI : Algebra R S := φ.hom.toAlgebra
  let P := hU.primeIdealOf ⟨y, hy⟩
  let p := P.asIdeal
  letI : p.IsPrime := P.isPrime
  have hfinite : φ.hom.Finite := f.finite_app U hU
  have hflat : φ.hom.Flat := by
    simpa only [φ, Scheme.Hom.app_eq_appLE] using f.flat_appLE hU hV (le_rfl : V ≤ f ⁻¹ᵁ U)
  have H : IsPullback hV.fromSpec (Spec.map φ) f hU.fromSpec := by
    apply IsPullback.flip
    refine IsOpenImmersion.isPullback _ _ _ _ ?_ ?_
    · simpa only [φ, Scheme.Hom.app_eq_appLE] using
        (hU.SpecMap_appLE_fromSpec f hV (le_rfl : V ≤ f ⁻¹ᵁ U)).symm
    · rw [hU.opensRange_fromSpec, hV.opensRange_fromSpec]
  haveI : Module.Finite R S := hfinite
  haveI : Module.Flat R S := hflat
  haveI : Nonempty U := ⟨⟨y, hy⟩⟩
  have hRank : f.finrank y = Module.finrank R S := by
    calc
      f.finrank y = (Spec.map φ).finrank P := by
        rw [Scheme.Hom.finrank_of_isPullback _ _ _ _ H, hU.fromSpec_primeIdealOf]
      _ = Module.finrank R S := by
        rw [Scheme.Hom.finrank_SpecMap_eq_finrank hfinite hflat]
        change Module.rankAtStalk S P = Module.finrank R S
        exact (Module.rankAtStalk_eq P).trans p.finrank_fiber_eq_finrank
  let toPrimes (x : {x : X.scheme // f x = y}) : p.primesOver S :=
    let hx : f x.val ∈ U := x.property.symm ▸ hy
    let q := hV.primeIdealOf ⟨x.val, hx⟩
    ⟨q.asIdeal, q.isPrime, ⟨by
      have h := IsAffineOpen.comap_primeIdealOf_appLE U hU V hV le_rfl hx
      have h' : hU.primeIdealOf ⟨f x.val, hx⟩ = P := by
        exact congrArg hU.primeIdealOf (Subtype.ext x.property)
      rw [h'] at h
      change p = q.comap φ.hom
      rw [show φ = f.appLE U V le_rfl from f.app_eq_appLE]
      exact (congrArg PrimeSpectrum.asIdeal h).symm⟩⟩
  have htoPrimes (x : {x : X.scheme // f x = y}) :
      hV.fromSpec ⟨(toPrimes x).val, (toPrimes x).property.1⟩ = x.val :=
    hV.fromSpec_primeIdealOf _
  have hBij : Function.Bijective toPrimes := by
    constructor
    · intro x z h
      apply Subtype.ext
      rw [← htoPrimes x, ← htoPrimes z, h]
    · intro q
      let Q : PrimeSpectrum S := ⟨q.val, q.property.1⟩
      have hQ : Spec.map φ Q = P := PrimeSpectrum.ext q.property.2.over.symm
      have hQ' : f (hV.fromSpec Q) = y := by
        change (hV.fromSpec ≫ f) Q = y
        rw [H.w, Scheme.Hom.comp_apply, hQ, hU.fromSpec_primeIdealOf]
      let x : {x : X.scheme // f x = y} := ⟨hV.fromSpec Q, hQ'⟩
      refine ⟨x, Subtype.ext ?_⟩
      change (⟨(toPrimes x).val, (toPrimes x).property.1⟩ : PrimeSpectrum S).asIdeal = Q.asIdeal
      apply congrArg PrimeSpectrum.asIdeal
      apply hV.fromSpec.isOpenEmbedding.injective
      exact htoPrimes x
  let e := Equiv.ofBijective toPrimes hBij
  letI : Fintype (p.primesOver S) := (Algebra.QuasiFinite.finite_primesOver (S := S) p).fintype
  letI : Finite {x : X.scheme // f x = y} := Finite.of_equiv _ e.symm
  rw [hRank, ← Ideal.sum_ramification_inertia_eq_finrank p S, ← finsum_eq_sum_of_fintype,
    ← finsum_comp_equiv e]
  apply finsum_congr
  intro x
  have hx : f x.val ∈ U := x.property.symm ▸ hy
  obtain ⟨he, hd⟩ := ramification_and_inertia_affine f hU x.val hx hV
  change ramificationIndexValue f x.val * f.residueDegree x.val =
    (toPrimes x).val.ramificationIdx R * (toPrimes x).val.inertiaDeg R
  rw [← he, ← hd]

theorem fibreDegree : fibreDegreeType.{u} := by
  intro k _ X Y f hf hnc
  obtain ⟨h, hfin, hflat, _, _, hrank⟩ := finiteLocallyFreeDegree X Y f hf hnc
  letI := h
  letI := hfin
  letI := hflat
  refine ⟨h, fun y _ ↦ ⟨?_, (fibre_sum_eq_rank f y).trans (hrank y)⟩⟩
  simpa only [Set.preimage, Set.mem_singleton_iff] using f.finite_preimage_singleton y

private lemma residueDegree_comp {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) (x : A) :
    (f ≫ g).residueDegree x = g.residueDegree (f x) * f.residueDegree x := by
  letI := (g.residueFieldMap (f x)).hom.toAlgebra
  letI := (f.residueFieldMap x).hom.toAlgebra
  letI : Algebra (C.residueField (g (f x))) (A.residueField x) :=
    ((f ≫ g).residueFieldMap x).hom.toAlgebra
  letI : IsScalarTower (C.residueField (g (f x))) (B.residueField (f x)) (A.residueField x) :=
    IsScalarTower.of_algebraMap_eq' (congrArg CommRingCat.Hom.hom (Scheme.residueFieldMap_comp f g x))
  exact (Module.finrank_mul_finrank (C.residueField (g (f x)))
    (B.residueField (f x)) (A.residueField x)).symm

private lemma finsum_by_fibre {A B : Type*} (f : A → B) (d : B → ℤ) (w : A → ℤ)
    (hd : Function.HasFiniteSupport d) (hf : ∀ y, ({x | f x = y} : Set A).Finite) :
    (∑ᶠ x, w x * d (f x)) =
      ∑ᶠ y, (∑ᶠ x : {x // f x = y}, w x.val) * d y := by
  classical
  let T := hd.toFinset
  have hS : (f ⁻¹' Function.support d).Finite :=
    hd.preimage' fun y _ ↦ by simpa only [Set.preimage, Set.mem_singleton_iff] using hf y
  let S := hS.toFinset
  have hs : Function.support (fun x ↦ w x * d (f x)) ⊆ S := by
    intro x hx
    exact hS.mem_toFinset.mpr (fun hz ↦ hx (mul_eq_zero_of_right _ hz))
  have ht : Function.support (fun y ↦ (∑ᶠ x : {x // f x = y}, w x.val) * d y) ⊆ T := by
    intro y hy
    exact hd.mem_toFinset.mpr (fun hz ↦ hy (mul_eq_zero_of_right _ hz))
  rw [finsum_eq_finsetSum_of_support_subset _ hs, finsum_eq_finsetSum_of_support_subset _ ht]
  rw [← Finset.sum_fiberwise_of_maps_to
    (fun x hx ↦ hd.mem_toFinset.mpr (hS.mem_toFinset.mp hx))
    (fun x ↦ w x * d (f x))]
  apply Finset.sum_congr rfl
  intro y hy
  letI : Fintype {x // f x = y} := (hf y).fintype
  rw [finsum_eq_sum_of_fintype, Finset.sum_mul]
  have hm (x : A) : x ∈ S.filter (fun x ↦ f x = y) ↔ f x = y := by
    simp only [Finset.mem_filter, S, Set.Finite.mem_toFinset, Set.mem_preimage]
    exact ⟨And.right, fun h ↦ ⟨h.symm ▸ hd.mem_toFinset.mp hy, h⟩⟩
  rw [Finset.sum_subtype _ hm]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [x.property]

private lemma degree_from_coefficients (f : X.scheme ⟶ Y.scheme)
    (hf : f ≫ Y.structureMap = X.structureMap) [IsFinite f]
    (n : ℕ) (hdegree : ∀ y : Y.scheme, IsClosed ({y} : Set Y.scheme) →
      (∑ᶠ x : {x : X.scheme // f x = y}, ramificationIndexValue f x.val * f.residueDegree x.val) = n)
    (D : WeilDiv Y.scheme) (E : WeilDiv X.scheme)
    (hcoeff : ∀ x, weilCoefficient E x =
      (ramificationIndexValue f x : ℤ) * weilCoefficient D (f x)) :
    degreeValue X E = (n : ℤ) * degreeValue Y D := by
  let w (x : X.scheme) : ℤ := (ramificationIndexValue f x : ℤ) * f.residueDegree x
  change (∑ᶠ x, (X.structureMap.residueDegree x : ℤ) * weilCoefficient E x) =
    (n : ℤ) * ∑ᶠ y, (Y.structureMap.residueDegree y : ℤ) * weilCoefficient D y
  have heq (x : X.scheme) : (X.structureMap.residueDegree x : ℤ) * weilCoefficient E x =
      w x * ((Y.structureMap.residueDegree (f x) : ℤ) * weilCoefficient D (f x)) := by
    rw [← hf, residueDegree_comp, hcoeff, Nat.cast_mul]
    dsimp [w]
    ring
  simp_rw [heq]
  rw [finsum_by_fibre f (fun y ↦ (Y.structureMap.residueDegree y : ℤ) * weilCoefficient D y) w
    (D.val.finite_support.subset fun y hy hd ↦ hy (mul_eq_zero_of_right _ hd))
    (fun y ↦ by simpa only [Set.preimage, Set.mem_singleton_iff] using f.finite_preimage_singleton y)]
  rw [mul_finsum (fun y ↦ (Y.structureMap.residueDegree y : ℤ) * weilCoefficient D y) (n : ℤ)]
  apply finsum_congr
  intro y
  by_cases hD : weilCoefficient D y = 0
  · simp [hD]
  have hy := closed_of_coheight_one Y (D.property hD)
  have hfy : ({x : X.scheme | f x = y} : Set X.scheme).Finite := by
    simpa only [Set.preimage, Set.mem_singleton_iff] using f.finite_preimage_singleton y
  letI : Fintype {x : X.scheme // f x = y} := hfy.fintype
  have hh : (∑ᶠ x : {x : X.scheme // f x = y}, w x.val) = (n : ℤ) := by
    simp only [← Nat.cast_mul, w, ← Nat.cast_finsum, hdegree y hy]
  rw [hh]

theorem divisorPullback : divisorPullbackType.{u} := by
  intro k _ X Y f hf hnc
  obtain ⟨h, hfin, hflat, _, _, hrank⟩ := finiteLocallyFreeDegree X Y f hf hnc
  letI := h
  letI := hfin
  letI := hflat
  letI := (genericStalkMap f).hom.toAlgebra
  let p := CartierAndWeilDivisors.pullbackCartier f
  refine ⟨h, p, CartierAndWeilDivisors.pullbackCartier_equation f, ?_⟩
  intro C D hD
  refine ⟨⟨CartierWeilComparison.toWeil X.scheme (p C),
    fun _ _ h ↦ CartierWeilComparison.toWeil_equation h⟩, ?_⟩
  intro E hE
  have hcoeff (x : X.scheme) : weilCoefficient E x =
      (ramificationIndexValue f x : ℤ) * weilCoefficient D (f x) := by
    obtain ⟨U, hx, a, ha⟩ := CartierAndWeilDivisors.exists_equation C (f x)
    rw [hD U a ha ⟨f x, hx⟩, hE _ _
      (CartierAndWeilDivisors.pullbackCartier_equation f C U a ha) ⟨x, hx⟩]
    exact order_pullback f x a
  refine ⟨hcoeff, degree_from_coefficients f hf _ (fun y _ ↦ ?_) D E hcoeff⟩
  exact (fibre_sum_eq_rank f y).trans (hrank y)

end

end SchemeFoundations.DegreeOfCurvePullback
