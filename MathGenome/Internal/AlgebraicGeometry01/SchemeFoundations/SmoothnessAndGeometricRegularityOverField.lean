import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.SmoothnessAndGeometricRegularityOverField
import MathGenome.Internal.AdvancedCommutativeAlgebra.AdvCommAlg.Smooth.GeometricClosedPointRegularity
import MathGenome.Internal.AdvancedCommutativeAlgebra.AdvCommAlg.CohenMacaulay.RegularLocalLocalization
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.WeakNullstellensatz
import Mathlib.RingTheory.Etale.Descent
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Algebraic
import MathGenome.Internal.AdvancedCommutativeAlgebra.AdvCommAlg.Smooth.FlatBaseChangeLocus
import Mathlib.RingTheory.Smooth.Local
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import MathGenome.Internal.AdvancedCommutativeAlgebra.AdvCommAlg.Normality.RegularLocalLowDimension

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe u

namespace SchemeFoundations

noncomputable section

set_option linter.style.haveILetI false

abbrev GeometricallyRegularOverField :
    Specs.SchemeFoundations.geometricallyRegularOverFieldType.{u} :=
  Specs.SchemeFoundations.geometricallyRegularOverFieldValue

private abbrev specAlgebraMap (k A : Type u) [CommRing k] [CommRing A] [Algebra k A] :
    Spec (.of A) ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k A))

private abbrev RegularStalks (X : Scheme.{u}) : Prop :=
  ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)

private lemma regularStalks_of_openImmersion {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsOpenImmersion f] (h : RegularStalks Y) : RegularStalks X := by
  intro x
  letI := h (f x)
  exact IsRegularLocalRing.of_ringEquiv (asIso (f.stalkMap x)).commRingCatIsoToRingEquiv

private lemma regularStalks_iff_of_iso {X Y : Scheme.{u}} (e : X ≅ Y) :
    RegularStalks X ↔ RegularStalks Y :=
  ⟨regularStalks_of_openImmersion e.inv, regularStalks_of_openImmersion e.hom⟩

private lemma regularStalks_iff_spec (A : Type u) [CommRing A] :
    RegularStalks (Spec (.of A)) ↔
      CommutativeAlgebraNotes.Excellence.Specs.RegularRingValue A := by
  constructor
  · intro h p hp
    letI := h ⟨p, hp⟩
    exact IsRegularLocalRing.of_ringEquiv
      (Spec.stalkIso (.of A) ⟨p, hp⟩).commRingCatIsoToRingEquiv
  · intro h p
    letI := @h p.asIdeal p.isPrime
    exact IsRegularLocalRing.of_ringEquiv
      (Spec.stalkIso (.of A) p).commRingCatIsoToRingEquiv.symm

private lemma regularStalks_iff_tensor (k A L : Type u) [Field k] [CommRing A] [Field L]
    [Algebra k A] [Algebra k L] :
    RegularStalks (pullback (specAlgebraMap k A) (specAlgebraMap k L)) ↔
      CommutativeAlgebraNotes.Excellence.Specs.RegularRingValue (L ⊗[k] A) := by
  let e := pullbackSymmetry (specAlgebraMap k A) (specAlgebraMap k L) ≪≫ pullbackSpecIso k L A
  exact (regularStalks_iff_of_iso e).trans (regularStalks_iff_spec _)

theorem geometricallyRegularOverField_specMap_iff :
    Specs.SchemeFoundations.geometricallyRegularOverFieldSpecMapIff.{u} := by
  intro k A _ _ _ _
  constructor
  · intro h L _ _ _
    letI : Algebra.FiniteType L (L ⊗[k] A) := inferInstance
    exact ⟨Algebra.FiniteType.isNoetherianRing L _, (regularStalks_iff_tensor k A L).mp (h L)⟩
  · intro h L _ _ _
    exact (regularStalks_iff_tensor k A L).mpr (h L).2

private lemma regularLocalRing_of_localization {A B : Type u} [CommRing A] [CommRing B]
    [Algebra A B] (M : Submonoid A) [IsLocalization M B] (q : Ideal B) [q.IsPrime] :
    IsRegularLocalRing (Localization.AtPrime q) ↔
      IsRegularLocalRing (Localization.AtPrime (q.comap (algebraMap A B))) := by
  letI := IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
    M (Localization.AtPrime q) q
  let e := (IsLocalization.algEquiv (q.comap (algebraMap A B)).primeCompl
    (Localization.AtPrime q) (Localization.AtPrime (q.comap (algebraMap A B)))).toRingEquiv
  exact ⟨fun h => IsRegularLocalRing.of_ringEquiv e,
    fun h => IsRegularLocalRing.of_ringEquiv e.symm⟩

private lemma regularRingValue_of_maximal (A : Type u) [CommRing A]
    (h : ∀ (m : Ideal A) [m.IsMaximal], IsRegularLocalRing (Localization.AtPrime m)) :
    CommutativeAlgebraNotes.Excellence.Specs.RegularRingValue A := by
  intro p hp
  obtain ⟨m, hm, hpm⟩ := Ideal.exists_le_maximal p hp.ne_top
  let M := m.primeCompl
  let B := Localization.AtPrime m
  let q := p.map (algebraMap A B)
  have hd : Disjoint (M : Set A) (p : Set A) := Set.disjoint_left.mpr fun _ hn hp' =>
    hn (hpm hp')
  letI : q.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint M B p hp hd
  have hq : q.comap (algebraMap A B) = p :=
    IsLocalization.under_map_of_isPrime_disjoint M B hp hd
  letI : IsRegularLocalRing B := h m
  have hreg := (regularLocalRing_of_localization M q).mp
    (AdvCommAlg.CohenMacaulay.regularLocal_localization_atPrime B q)
  exact (congrArg (fun t : PrimeSpectrum A => IsRegularLocalRing (Localization.AtPrime t.asIdeal))
    (PrimeSpectrum.ext (x := ⟨_, Ideal.IsPrime.under A q⟩) (y := ⟨p, hp⟩) hq)).mp hreg

private lemma regularRingValue_of_standardSmooth (k A : Type u) [Field k] [CommRing A]
    [Algebra k A] [Algebra.IsStandardSmooth k A] :
    CommutativeAlgebraNotes.Excellence.Specs.RegularRingValue A := by
  obtain ⟨n, r, P, hP⟩ := (AdvCommAlg.Smooth.standard_smooth_iff k A).mp (inferInstance : Algebra.IsStandardSmooth k A)
  exact regularRingValue_of_maximal A fun m hm =>
    (AdvCommAlg.Smooth.standard_smooth_closed_point_regularity P hP m hm).1

private lemma regularRingValue_of_smooth (k A : Type u) [Field k] [CommRing A]
    [Algebra k A] [Algebra.Smooth k A] :
    CommutativeAlgebraNotes.Excellence.Specs.RegularRingValue A := by
  intro p hp
  obtain ⟨g, hg, hstd⟩ := Algebra.IsSmoothAt.exists_notMem_isStandardSmooth k p
  let B := Localization.Away g
  let q := p.map (algebraMap A B)
  have hd : Disjoint (Submonoid.powers g : Set A) (p : Set A) :=
    (Ideal.disjoint_powers_iff_notMem_of_isPrime g).mpr hg
  letI : q.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint (.powers g) B p hp hd
  have hq : q.comap (algebraMap A B) = p :=
    IsLocalization.under_map_of_isPrime_disjoint (.powers g) B hp hd
  have hreg := (regularLocalRing_of_localization (.powers g) q).mp
    (regularRingValue_of_standardSmooth k B q)
  exact (congrArg (fun t : PrimeSpectrum A => IsRegularLocalRing (Localization.AtPrime t.asIdeal))
    (PrimeSpectrum.ext (x := ⟨_, Ideal.IsPrime.under A q⟩) (y := ⟨p, hp⟩) hq)).mp hreg

private lemma regularStalks_of_smooth_spec {k : Type u} [Field k] {A : CommRingCat.{u}}
    (φ : CommRingCat.of k ⟶ A) (h : Smooth (Spec.map φ)) : RegularStalks (Spec A) := by
  letI := φ.hom.toAlgebra
  letI : Algebra.Smooth k A := RingHom.smooth_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @Smooth)).mp h)
  exact (regularStalks_iff_spec A).mpr (regularRingValue_of_smooth k A)

private lemma regularStalks_of_smooth {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [Smooth f] : RegularStalks X := by
  intro x
  obtain ⟨i, y, rfl⟩ := X.affineCover.exists_eq x
  let j := X.affineCover.f i
  let e := (X.affineCover.X i).isoSpec
  let φ := (Scheme.Spec.preimage (e.inv ≫ j ≫ f)).unop
  have he : Spec.map φ = e.inv ≫ j ≫ f := Scheme.Spec.map_preimage _
  have hg : Smooth (Spec.map φ) := by rw [he]; infer_instance
  have hr := (regularStalks_iff_of_iso e).mpr (regularStalks_of_smooth_spec φ hg)
  letI := hr y
  exact IsRegularLocalRing.of_ringEquiv (asIso (j.stalkMap y)).commRingCatIsoToRingEquiv.symm

theorem regularStalks_afterFieldExtension_of_smooth :
    Specs.SchemeFoundations.regularStalksAfterFieldExtensionOfSmooth.{u} := by
  intro k _ X f _ L _ _
  exact regularStalks_of_smooth (pullback.snd f (specAlgebraMap k L))

private lemma geometricallyRegularOverField_of_openImmersion
    {k : Type u} [Field k] {X Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j]
    (f : X ⟶ Spec (.of k)) (h : GeometricallyRegularOverField f) :
    GeometricallyRegularOverField (j ≫ f) := by
  intro L _ _ _
  let g := specAlgebraMap k L
  let p := pullback.fst f g
  let e := pullbackRightPullbackFstIso f g j
  exact (regularStalks_iff_of_iso e).mp
    (regularStalks_of_openImmersion (pullback.snd j p) (h L))

private lemma smooth_of_affine_geometric_regular_comparison
    (ringComparison : ∀ (k A : Type u) [Field k] [CommRing A] [Algebra k A]
      [Algebra.FiniteType k A], CommutativeAlgebraNotes.Excellence.Specs.GeometricallyRegularValue k A →
        Algebra.Smooth k A)
    {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    [LocallyOfFiniteType f] (h : GeometricallyRegularOverField f) : Smooth f := by
  apply (HasRingHomProperty.iff_of_source_openCover (P := @Smooth) (f := f) X.affineCover).mpr
  intro i
  let j := X.affineCover.f i
  let e := (X.affineCover.X i).isoSpec
  let A : CommRingCat.{u} := Scheme.Γ.obj (Opposite.op (X.affineCover.X i))
  let φ : CommRingCat.of k ⟶ A := (Scheme.Spec.preimage (e.inv ≫ j ≫ f)).unop
  have he : Spec.map φ = e.inv ≫ j ≫ f := Scheme.Spec.map_preimage _
  letI : Algebra k A := φ.hom.toAlgebra
  letI : IsOpenImmersion j := X.affineCover.map_prop i
  have hft : LocallyOfFiniteType (Spec.map φ) := by
    rw [he]
    exact HasRingHomProperty.comp_of_isOpenImmersion @LocallyOfFiniteType e.inv (j ≫ f)
      (HasRingHomProperty.comp_of_isOpenImmersion @LocallyOfFiniteType j f inferInstance)
  letI : Algebra.FiniteType k A := RingHom.finiteType_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp hft)
  have hspec : GeometricallyRegularOverField (specAlgebraMap k A) := by
    change GeometricallyRegularOverField (Spec.map φ)
    rw [he, ← Category.assoc]
    exact geometricallyRegularOverField_of_openImmersion (e.inv ≫ j) f h
  letI : Algebra.Smooth k A := ringComparison k A
    (geometricallyRegularOverField_specMap_iff k A |>.mp hspec)
  have hs : Smooth (Spec.map φ) := (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
    (RingHom.smooth_algebraMap.mpr ‹Algebra.Smooth k A›)
  rw [he] at hs
  letI : Smooth (e.inv ≫ j ≫ f) := hs
  have hs' : Smooth (e.hom ≫ e.inv ≫ j ≫ f) := inferInstance
  exact (HasRingHomProperty.iff_of_isAffine (P := @Smooth)).mp (by simpa using hs')

open IsLocalRing in
private lemma independent_generators_of_regular_local_surjection
    (P S : Type u) [CommRing P] [CommRing S] [Algebra P S]
    [IsRegularLocalRing P] [IsRegularLocalRing S]
    (hf : Function.Surjective (algebraMap P S)) :
    ∃ (c : ℕ) (f : Fin c → RingHom.ker (algebraMap P S)),
      Ideal.span (Set.range (fun i => (f i : P))) = RingHom.ker (algebraMap P S) ∧
        ∃ (hm : RingHom.ker (algebraMap P S) ≤ maximalIdeal P),
          LinearIndependent (ResidueField P)
            (fun i => (maximalIdeal P).toCotangent ⟨f i, hm (f i).2⟩) := by
  classical
  let J := RingHom.ker (algebraMap P S)
  let m := maximalIdeal P
  let K := ResidueField P
  letI := IsLocalHom.of_surjective (algebraMap P S) hf
  have hm : J ≤ m := le_maximalIdeal (RingHom.ker_ne_top _)
  let V := (Submodule.comap m.subtype J).map (toCotangentSpace P)
  let c := Module.finrank K V
  let b := Module.finBasis K V
  have hdim := spanFinrank_maximalIdeal_add_finrank_eq_of_surjective hf
  change (maximalIdeal S).spanFinrank + c = m.spanFinrank at hdim
  have hn : ringKrullDim P = (m.spanFinrank : WithBot ℕ∞) :=
    (IsRegularLocalRing.spanFinrank_maximalIdeal (R := P)).symm
  have hs : ringKrullDim S = ((maximalIdeal S).spanFinrank : WithBot ℕ∞) :=
    (IsRegularLocalRing.spanFinrank_maximalIdeal (R := S)).symm
  have hpre (i : Fin c) : ∃ (x : J),
      m.toCotangent ⟨x, hm x.2⟩ = (b i : CotangentSpace P) := by
    obtain ⟨x, hx, heq⟩ := (b i).2
    exact ⟨⟨x, hx⟩, heq⟩
  choose f he using hpre
  have hind : LinearIndependent K (fun i => m.toCotangent ⟨f i, hm (f i).2⟩) := by
    rw [show (fun i => m.toCotangent ⟨f i, hm (f i).2⟩) =
      fun i => V.subtype (b i) from funext he]
    exact b.linearIndependent.map' V.subtype V.ker_subtype
  let I := Ideal.span (Set.range (fun i => (f i : P)))
  have hIJ : I ≤ J := Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact (f i).2)
  obtain ⟨hreg, hdq⟩ := AdvCommAlg.Smooth.regular_quotient_of_cotangent_independent hn
    (fun i => (⟨f i, hm (f i).2⟩ : m)) hind
  change IsRegularLocalRing (P ⧸ I) at hreg
  change ringKrullDim (P ⧸ I) = ((m.spanFinrank - c : ℕ) : WithBot ℕ∞) at hdq
  have hsame : ringKrullDim (P ⧸ I) = ringKrullDim S := by
    rw [hdq, hs]
    congr 1
    omega
  let g : P ⧸ I →+* S := Ideal.Quotient.lift I (algebraMap P S) fun _ hx => hIJ hx
  have hgs : Function.Surjective g := Ideal.Quotient.lift_surjective_of_surjective I _ hf
  have hJI : J ≤ I := by
    intro x hx
    by_contra hnI
    letI := hreg
    letI : IsDomain (P ⧸ I) := AdvCommAlg.Normality.regularLocal_isDomain _
    have hne : Ideal.Quotient.mk I x ≠ 0 := (Ideal.Quotient.eq_zero_iff_mem.not).mpr hnI
    have hle := ringKrullDim_succ_le_of_surjective g hgs
      (mem_nonZeroDivisors_iff_ne_zero.mpr hne) (show g (Ideal.Quotient.mk I x) = 0 from hx)
    rw [hsame, hs, ← Nat.cast_one (R := WithBot ℕ∞), ← Nat.cast_add] at hle
    exact (Nat.not_succ_le_self _ (by exact_mod_cast hle))
  exact ⟨c, f, le_antisymm hIJ hJI, hm, hind⟩

open IsLocalRing KaehlerDifferential in
private lemma formallySmooth_of_regular_rational_quotient
    (k P S : Type u) [Field k] [CommRing P] [CommRing S] [Algebra k P] [Algebra k S]
    [Algebra P S] [IsScalarTower k P S] [IsRegularLocalRing P] [IsRegularLocalRing S]
    [Algebra.FormallySmooth k P] [Module.Free P Ω[P⁄k]] [Module.Finite P Ω[P⁄k]]
    (hf : Function.Surjective (algebraMap P S))
    (hr : Function.Surjective (algebraMap k (ResidueField P))) :
    Algebra.FormallySmooth k S := by
  classical
  let K := ResidueField P
  let J := RingHom.ker (algebraMap P S)
  let m := maximalIdeal P
  obtain ⟨c, f, hfspan, hm, hind⟩ := independent_generators_of_regular_local_surjection P S hf
  let g : {g : P →+* K // J ≤ RingHom.ker g} :=
    ⟨residue P, (ker_residue (R := P)).symm ▸ hm⟩
  let π := (algebraMap P S).liftOfSurjective hf g
  letI : Algebra S K := π.toAlgebra
  have hπ : π.comp (algebraMap P S) = residue P := RingHom.liftOfSurjective_comp _ hf g
  letI : IsScalarTower P S K := IsScalarTower.of_algebraMap_eq' hπ.symm
  have hπs : Function.Surjective π := fun y => by
    obtain ⟨x, hx⟩ := residue_surjective (R := P) y
    exact ⟨algebraMap P S x, (RingHom.congr_fun hπ x).trans hx⟩
  have hmS : maximalIdeal S ≤ RingHom.ker (algebraMap S K) :=
    (ker_eq_maximalIdeal π hπs).ge
  apply (Algebra.FormallySmooth.iff_injective_cotangentComplexBaseChange P K hf
    (J.fg_of_isNoetherianRing) hmS).mpr
  let e : k ≃ₐ[k] K :=
    AlgEquiv.ofBijective (Algebra.ofId k K) ⟨(algebraMap k K).injective, hr⟩
  letI : Algebra.FormallySmooth k K := Algebra.FormallySmooth.of_equiv e
  let d := kerCotangentToTensor k P K
  have hd : Function.Injective d :=
    (Algebra.FormallySmooth.kerCotangentToTensor_injective_iff
      (R := k) (P := P) (A := K) residue_surjective).mpr inferInstance
  have hk : m = RingHom.ker (algebraMap P K) := (ker_residue (R := P)).symm
  let v : m.Cotangent ≃ₗ[P] (RingHom.ker (algebraMap P K)).Cotangent :=
    Ideal.Cotangent.equivOfEq _ _ hk
  let l := LinearMap.extendScalarsOfSurjective (R := P) (S := K)
    residue_surjective (d.comp v.toLinearMap)
  have hl : Function.Injective l := hd.comp v.injective
  let w : Fin c → K ⊗[P] J := fun i => 1 ⊗ₜ[P] f i
  have hspan : Submodule.span P (Set.range f) = ⊤ := by
    apply (Submodule.map_injective_of_injective (Submodule.injective_subtype J))
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp]
    exact hfspan
  have hw : Submodule.span K (Set.range w) = ⊤ := by
    have h := congrArg (Submodule.baseChange K) hspan
    rw [Submodule.baseChange_span, Submodule.baseChange_top, ← Set.range_comp] at h
    exact h
  refine LinearMap.injective_of_linearIndependent hw ?_
  have heq (i : Fin c) : cotangentComplexBaseChange k S P K (w i) =
      l (m.toCotangent ⟨f i, hm (f i).2⟩) := by
    change (1 : K) • ((1 : K) ⊗ₜ[P] D k P (f i : P)) = _
    rw [one_smul]
    -- The extension of scalars leaves the underlying function unchanged.
    change _ = d (v (m.toCotangent ⟨f i, hm (f i).2⟩))
    unfold v d
    rw [Ideal.Cotangent.equivOfEq_toCotangent, kerCotangentToTensor_toCotangent]
    rfl
  simpa only [Function.comp_def, heq] using hind.map' l (LinearMap.ker_eq_bot.mpr hl)

open IsLocalRing KaehlerDifferential in
private lemma isSmoothAt_of_regular_rational_point
    (k B : Type u) [Field k] [CommRing B] [Algebra k B] [Algebra.FiniteType k B]
    (q : Ideal B) [q.IsPrime] (χ : B →ₐ[k] k) (hχ : RingHom.ker χ.toRingHom = q)
    [IsRegularLocalRing (Localization.AtPrime q)] : Algebra.IsSmoothAt k q := by
  obtain ⟨n, f, hf⟩ := (Algebra.FiniteType.iff_quotient_mvPolynomial'' (R := k) (S := B)).mp inferInstance
  let A := MvPolynomial (Fin n) k
  let p := q.comap f.toRingHom
  let P := Localization.AtPrime p
  let S := Localization.AtPrime q
  have hχs : Function.Surjective χ := fun x => ⟨algebraMap k B x, χ.commutes x⟩
  letI : q.IsMaximal := hχ ▸ RingHom.ker_isMaximal_of_surjective χ.toRingHom hχs
  letI : p.IsMaximal := Ideal.comap_isMaximal_of_surjective _ hf
  letI : IsRegularLocalRing P :=
    (AdvCommAlg.Smooth.polynomial_closed_point_regular k n p inferInstance).1
  let g := Localization.localRingHom p q f.toRingHom rfl
  letI : Algebra P S := g.toAlgebra
  letI : IsScalarTower k P S := IsScalarTower.of_algebraMap_eq fun x => by
    change algebraMap k S x = g (algebraMap k P x)
    rw [IsScalarTower.algebraMap_apply k A P,
      IsScalarTower.algebraMap_apply k B S, Localization.localRingHom_to_map]
    exact congrArg (algebraMap B S) (f.commutes x).symm
  have hgs : Function.Surjective g := (AdvCommAlg.Smooth.localRingHom_surjective_ker
    f.toRingHom hf q).1
  let χP : P →ₐ[k] k := IsLocalization.liftAlgHom (M := p.primeCompl) (f := χ.comp f) <| by
    intro x
    apply isUnit_iff_ne_zero.mpr
    intro hx
    apply x.2
    change f x ∈ q
    exact hχ ▸ (show f x ∈ RingHom.ker χ.toRingHom from hx)
  have hker : RingHom.ker χP.toRingHom = maximalIdeal P :=
    ker_eq_maximalIdeal χP.toRingHom (fun x => ⟨algebraMap k P x, χP.commutes x⟩)
  have hr : Function.Surjective (algebraMap k (ResidueField P)) := by
    intro x
    obtain ⟨y, rfl⟩ := residue_surjective (R := P) x
    refine ⟨χP y, ?_⟩
    rw [IsScalarTower.algebraMap_apply k P (ResidueField P), ResidueField.algebraMap_eq,
      ← sub_eq_zero, ← map_sub, residue_eq_zero_iff, ← hker]
    change χP (algebraMap k P (χP y) - y) = 0
    simp
  letI : Algebra.FormallyEtale A P := Algebra.FormallyEtale.of_isLocalization p.primeCompl
  letI : Algebra.FormallySmooth k P :=
    Algebra.FormallySmooth.comp k A P
  let l := tensorKaehlerEquivOfFormallyEtale k A P
  letI : Module.Free P Ω[P⁄k] := Module.Free.of_equiv l
  letI : Module.Finite P Ω[P⁄k] := Module.Finite.of_surjective l.toLinearMap l.surjective
  exact formallySmooth_of_regular_rational_quotient k P S hgs hr

private lemma isSmoothAt_of_algEquiv {k A B : Type u} [Field k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] (e : A ≃ₐ[k] B) (p : PrimeSpectrum B)
    (h : Algebra.IsSmoothAt k (p.comap e.toRingHom).asIdeal) :
    Algebra.IsSmoothAt k p.asIdeal := by
  let q : Ideal A := p.asIdeal.comap e.toRingHom
  letI : q.IsPrime := (p.comap e.toRingHom).isPrime
  let e' := IsLocalization.algEquivOfAlgEquiv
    (M := q.primeCompl) (T := p.asIdeal.primeCompl)
    (Localization.AtPrime q) (Localization.AtPrime p.asIdeal) e
      (e.toRingEquiv.map_primeCompl_comap_eq p.asIdeal)
  exact (Algebra.FormallySmooth.iff_of_equiv e').mp h

private lemma exists_finite_field_factor
    {k A K : Type u} [Field k] [CommRing A] [Field K] [Algebra k A] [Algebra k K]
    [Algebra.FiniteType k A] [Algebra.IsAlgebraic k K] (τ : A →ₐ[k] K) :
    ∃ (L : IntermediateField k K) (_ : Module.Finite k L) (τ₀ : A →ₐ[k] L),
      ∀ x, algebraMap L K (τ₀ x) = τ x := by
  letI : Algebra.IsAlgebraic k τ.range :=
    Algebra.IsAlgebraic.of_injective τ.range.val Subtype.val_injective
  let L := Algebra.IsAlgebraic.toIntermediateField τ.range
  let τ₀ : A →ₐ[k] L := τ.rangeRestrict
  letI : Algebra.FiniteType k L := Algebra.FiniteType.of_surjective τ₀ τ.rangeRestrict_surjective
  exact ⟨L, Algebra.IsIntegral.finite, τ₀, fun _ => rfl⟩

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
private lemma isSmoothAt_of_finite_field_factor
    (k A K L : Type u) [Field k] [CommRing A] [Field K] [Field L]
    [Algebra k A] [Algebra k K] [Algebra k L] [Algebra L K] [IsScalarTower k L K]
    [Algebra.FiniteType k A] [Module.Finite k L]
    (h : CommutativeAlgebraNotes.Excellence.Specs.GeometricallyRegularValue k A)
    (p : PrimeSpectrum (K ⊗[k] A)) (χ : K ⊗[k] A →ₐ[K] K)
    (hχ : RingHom.ker χ.toRingHom = p.asIdeal)
    (τ₀ : A →ₐ[k] L) (hτ : ∀ a, algebraMap L K (τ₀ a) = χ (1 ⊗ₜ[k] a)) :
    Algebra.IsSmoothAt K p.asIdeal := by
  let B := L ⊗[k] A
  letI : Algebra.FiniteType L B := inferInstanceAs (Algebra.FiniteType L (L ⊗[k] A))
  letI : Algebra.FinitePresentation L B := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  let χ₀ : B →ₐ[L] L := AlgHom.liftEquiv k L A L τ₀
  let q := RingHom.ker χ₀.toRingHom
  letI : q.IsPrime := RingHom.ker_isPrime χ₀.toRingHom
  letI : IsRegularLocalRing (Localization.AtPrime q) := (h L).2 q
  have hqSmooth : Algebra.IsSmoothAt L q := isSmoothAt_of_regular_rational_point L B q χ₀ rfl
  let e : K ⊗[L] B ≃ₐ[K] K ⊗[k] A := Algebra.TensorProduct.cancelBaseChange k L K K A
  let p' := PrimeSpectrum.comap e.toRingHom p
  have heval (x : B) : χ (e (1 ⊗ₜ[L] x)) = algebraMap L K (χ₀ x) := by
    induction x using TensorProduct.inductionOn with
    | tmul l a =>
      simp only [e, B, Algebra.TensorProduct.cancelBaseChange_tmul, χ₀,
        AlgHom.liftEquiv_tmul, Algebra.smul_def, map_mul, mul_one]
      rw [hτ a]
      change χ ((algebraMap L K l) ⊗ₜ[k] a) = (algebraMap L K l) * χ (1 ⊗ₜ[k] a)
      have hmul : (algebraMap L K l) ⊗ₜ[k] a =
          algebraMap K (K ⊗[k] A) (algebraMap L K l) * ((1 : K) ⊗ₜ[k] a) := by
        simp [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul]
      rw [hmul, map_mul, χ.commutes]
      rfl
    | add x y hx hy => simp [TensorProduct.tmul_add, hx, hy]
  have hp' : (p'.comap (algebraMap B (K ⊗[L] B))).asIdeal = q := by
    ext x
    change e (1 ⊗ₜ[L] x) ∈ p.asIdeal ↔ x ∈ RingHom.ker χ₀.toRingHom
    rw [← hχ, RingHom.mem_ker, RingHom.mem_ker]
    change χ (e (1 ⊗ₜ[L] x)) = 0 ↔ χ₀ x = 0
    rw [heval, map_eq_zero_iff _ (algebraMap L K).injective]
  let q₀ : PrimeSpectrum B := ⟨q, inferInstance⟩
  have hq' : Algebra.IsSmoothAt L (p'.comap (algebraMap B (K ⊗[L] B))).asIdeal :=
    (congrArg (fun t : PrimeSpectrum B => Algebra.IsSmoothAt L t.asIdeal)
      (PrimeSpectrum.ext (y := q₀) hp')).mpr hqSmooth
  have hoff := (AdvCommAlg.Smooth.neighborhood_iff_formal L B
    (p'.comap (algebraMap B (K ⊗[L] B)))).mpr
      ((AdvCommAlg.FormalLifting.formallySmooth_iff L _).mpr hq')
  have hon := (AdvCommAlg.Smooth.isSmoothAt_flat_base_change L B K p').mpr hoff
  have hs := (AdvCommAlg.FormalLifting.formallySmooth_iff K _).mp
    ((AdvCommAlg.Smooth.neighborhood_iff_formal K (K ⊗[L] B) p').mp hon)
  exact isSmoothAt_of_algEquiv e p hs

private lemma isSmoothAt_of_geometricallyRegular_at_rational_point
    (k A K : Type u) [Field k] [CommRing A] [Field K] [Algebra k A] [Algebra k K]
    [Algebra.FiniteType k A] [Algebra.IsAlgebraic k K]
    (h : CommutativeAlgebraNotes.Excellence.Specs.GeometricallyRegularValue k A)
    (p : PrimeSpectrum (K ⊗[k] A)) (χ : K ⊗[k] A →ₐ[K] K)
    (hχ : RingHom.ker χ.toRingHom = p.asIdeal) : Algebra.IsSmoothAt K p.asIdeal := by
  let τ := (AlgHom.liftEquiv k K A K).symm χ
  obtain ⟨L, hL, τ₀, hτ₀⟩ := exists_finite_field_factor τ
  letI := hL
  exact isSmoothAt_of_finite_field_factor k A K L h p χ hχ τ₀ hτ₀

private lemma smooth_of_geometricallyRegular (k A : Type u) [Field k] [CommRing A]
    [Algebra k A] [Algebra.FiniteType k A]
    (h : CommutativeAlgebraNotes.Excellence.Specs.GeometricallyRegularValue k A) :
    Algebra.Smooth k A := by
  let K := AlgebraicClosure k
  let B := K ⊗[k] A
  letI : Algebra.FiniteType K B := inferInstanceAs (Algebra.FiniteType K (K ⊗[k] A))
  letI : Algebra.FinitePresentation K B := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  letI : IsJacobsonRing B := isJacobsonRing_of_finiteType (A := K)
  haveI : JacobsonSpace (PrimeSpectrum B) :=
    PrimeSpectrum.isJacobsonRing_iff_jacobsonSpace.mp inferInstance
  have hall : Algebra.smoothLocus K B = Set.univ := by
    by_contra hne
    have hnonempty : (Algebra.smoothLocus K B)ᶜ.Nonempty := by
      rwa [Set.nonempty_compl]
    have hclosed : IsClosed (Algebra.smoothLocus K B)ᶜ :=
      (Algebra.isOpen_smoothLocus (R := K) (A := B)).isClosed_compl
    obtain ⟨p, hp, hclosedp⟩ := nonempty_inter_closedPoints hnonempty hclosed.isLocallyClosed
    letI : p.asIdeal.IsMaximal := p.isClosed_singleton_iff_isMaximal.mp hclosedp
    obtain ⟨e, he, _⟩ := WeakNullstellensatz.algHom_maximalSpectrum K B
    let m : MaximalSpectrum B := ⟨p.asIdeal, inferInstance⟩
    let χ := e.symm m
    have hχ : RingHom.ker χ.toRingHom = p.asIdeal := by
      simpa only [χ, Equiv.apply_symm_apply, m] using (he χ).symm
    exact hp (isSmoothAt_of_geometricallyRegular_at_rational_point k A K h p χ hχ)
  letI : Algebra.FormallySmooth K B := Algebra.smoothLocus_eq_univ_iff.mp hall
  letI : Algebra.Smooth K B := ⟨inferInstance, inferInstance⟩
  exact Algebra.Smooth.of_smooth_tensorProduct_of_faithfullyFlat K

theorem smooth_iff_geometricallyRegularOverField :
    Specs.SchemeFoundations.smoothIffGeometricallyRegularOverField.{u} := by
  intro k _ X f _
  constructor
  · intro hs L _ _ _
    exact regularStalks_afterFieldExtension_of_smooth f L
  · exact smooth_of_affine_geometric_regular_comparison smooth_of_geometricallyRegular f

end

end SchemeFoundations
