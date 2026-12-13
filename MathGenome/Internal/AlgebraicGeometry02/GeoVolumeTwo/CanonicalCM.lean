import MathGenome.Internal.AdvancedCommutativeAlgebra.AdvCommAlg.CohenMacaulay.PerfectModuleCriterion
import MathGenome.Internal.AdvancedCommutativeAlgebra.AdvCommAlg.CohenMacaulay.RegularLocalLocalization
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.CanonicalCM
import MathGenome.Internal.CommutativeAlgebraDeepening.CommutativeAlgebraNotes.DualizingComplexHomothety
import MathGenome.Internal.AdvancedCommutativeAlgebra.AdvCommAlg.Gorenstein.CanonicalUniqueness
import MathGenome.Internal.AdvancedCommutativeAlgebra.AdvCommAlg.Gorenstein.ExtLocalization

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open CochainComplex HomComplex HomologicalComplex
open ModuleCat (restrictScalars)
open Specs.CommutativeAlgebraNotes.RegularCoverDualizingModel
open Specs.CommutativeAlgebraNotes.DualizingComplexHomothety
open CommutativeAlgebraNotes.RegularCoverDualizingModel
  (homPrecomposition regularHomComplexIso shiftedHomEquiv shiftedRingResolution_exists
    coinduced_bounded_injective)
open AdvCommAlg.Gorenstein AdvCommAlg.Gorenstein.CanonicalQuotient
open private bounded_isKInjective restrictStalkIso shiftedStalkHomEquivExt
  shiftedStalkHom_subsingleton residueRestrictionEquiv upgradeRestriction
  from MathGenome.Internal.CommutativeAlgebraDeepening.CommutativeAlgebraNotes.RegularCoverDualizingModel
open private restrictedRegular homAdjunctionIso coinducedAsHom homPrecomposition_quasiIso
  restricted_homothety_eq_biduality biduality_stalk_quasiIso
  from MathGenome.Internal.CommutativeAlgebraDeepening.CommutativeAlgebraNotes.DualizingComplexHomothety

namespace GeoVolumeTwo.CanonicalCM
universe u

theorem properties : Specs.GeoVolumeTwo.CanonicalCM.properties.{u} := by
  intro S R _ _ _ _ _ _ hf hcm n d hn hd
  have hg := regularLocal_gorenstein S
  obtain ⟨hfin, hc, hi, _⟩ := canonicalQuotient_properties S R hf hg hcm n d hn hd
  let := hfin
  refine ⟨canonicalQuotient_dimension_le S R hf hg hcm n d hn hd,
    concentration hf hg hcm n d hn hd, ⟨hfin, hc, hi⟩,
    canonical_scalar_isomorphism R _ hc, canonical_gorenstein_iff R _ hc, ?_⟩
  intro T _ _ _ ht t hdim
  exact canonical_presentation_independent S T R hf ht hg (regularLocal_gorenstein T)
    hcm n t d hn hdim hd

variable {S R : Type u} [CommRing S] [CommRing R]

private theorem scalarQuasiIso [IsRegularLocalRing S] (f : S →+* R)
    (hf : Function.Surjective f) {n : ℕ} (hn : ringKrullDim S = (n : WithBot ℕ∞))
    (J : ShiftedRingResolution S n) : QuasiIso (homothety f J.complex) := by
  let k : S →ₗ[S] restrictedRegular f :=
    { toFun := f, map_add' := f.map_add, map_smul' := f.map_mul }
  have : Module.Finite S (restrictedRegular f) := Module.Finite.of_surjective k hf
  let g := homothety f J.complex
  rw [← quasiIso_map_iff_of_preservesHomology g (restrictScalars f)]
  let e := homAdjunctionIso f (dualizingComplex f J.complex) J.complex
  let a := homPrecomposition (coinducedAsHom f J.complex).inv J.complex
  have hJ := bounded_isKInjective J
  have ha : QuasiIso a := homPrecomposition_quasiIso _
  apply (quasiIso_iff_comp_right _ (e.hom ≫ a)).mp
  apply (quasiIso_iff_comp_left (restrictStalkIso f (ModuleCat.of R R)).inv _).mp
  rw [restricted_homothety_eq_biduality]
  exact biduality_stalk_quasiIso _ hn J

private theorem vanish (f : S →+* R) (M : ModuleCat.{u} R) {X : ModuleCat.{u} S}
    (e : (restrictScalars f).obj M ≅ X) {n : ℕ} (J : ShiftedRingResolution S n)
    (q : ℤ) (h : ∀ j : ℕ, (n : ℤ) + q = j → Subsingleton (Ext X (ModuleCat.of S S) j)) :
    IsZero ((linearHomComplex R (stalk R 0 M) (dualizingComplex f J.complex)).homology q) := by
  let := HasDerivedCategory.standard (ModuleCat.{u} S)
  apply ModuleCat.isZero_iff_subsingleton.mpr
  by_cases hn : 0 ≤ (n : ℤ) + q
  · let j := ((n : ℤ) + q).toNat
    have hj : (n : ℤ) + q = j := (Int.toNat_of_nonneg hn).symm
    have := h j hj
    exact ((shiftedHomEquiv f M e J q j hj).trans
      (shiftedStalkHomEquivExt X (ModuleCat.of S S) j)).injective.subsingleton
  · have := shiftedStalkHom_subsingleton X (ModuleCat.of S S) ((n : ℤ) + q) (by omega)
    exact (shiftedHomEquiv f M e J q ((n : ℤ) + q) rfl).injective.subsingleton

private def extBase [Algebra S R] (n d : ℕ) :
    (restrictScalars (algebraMap S R)).obj (omega S R n d) ≃ₗ[S]
      Ext ((restrictScalars (algebraMap S R)).obj (ModuleCat.of R R)) (ModuleCat.of S S) (n-d) :=
  baseEquiv (ModuleCat.of R R) (n-d)

open IsLocalRing (ResidueField)

theorem dualizing : Specs.GeoVolumeTwo.CanonicalCM.dualizing.{u} := by
  intro S R _ _ _ _ _ _ hf hcm n d hn hd
  refine ⟨shiftedRingResolution_exists S n hn, ?_⟩
  intro J
  let f := algebraMap S R
  have : IsLocalHom f := IsLocalHom.of_surjective f hf
  let := HasDerivedCategory.standard (ModuleCat.{u} S)
  let D := dualizingComplex f J.complex
  let M := ModuleCat.of R R
  let X := (restrictScalars f).obj M
  let Y := ModuleCat.of S S
  obtain ⟨hi, hl, hu, hk⟩ := coinduced_bounded_injective f J
  obtain ⟨hle, hc, ⟨hfin, _⟩, _⟩ := properties S R hf hcm n d hn hd
  have hz (i : ℤ) (hne : i ≠ -(d : ℤ)) : IsZero (D.homology i) := by
    let e := (homologyFunctor (ModuleCat R) (.up ℤ) i).mapIso (regularHomComplexIso D)
    exact (vanish f M (Iso.refl X) J i (fun j hj => hc j (by omega))).of_iso e
  let H := homologyFunctor (ModuleCat R) (.up ℤ) (-(d : ℤ))
  let a := (restrictScalars f).mapIso (H.mapIso (regularHomComplexIso D))
  let b := shiftedHomEquiv f M (Iso.refl X) J (-(d : ℤ)) ((n-d : ℕ) : ℤ) (by omega)
  let c : D.homology (-(d : ℤ)) ≃ₗ[R] omega S R n d :=
    upgradeRestriction f hf (a.toLinearEquiv.trans (b.trans
      ((shiftedStalkHomEquivExt X Y (n-d)).trans (extBase (S := S) (R := R) n d).symm)))
  refine ⟨hi, hl, hu, hk, scalarQuasiIso f hf hn J, hz, ⟨c.toModuleIso⟩, ?_, ?_⟩
  · intro i
    by_cases h : i = -(d : ℤ)
    · subst i
      exact Module.Finite.equiv c.symm
    · have := ModuleCat.isZero_iff_subsingleton.mp (hz i h)
      exact Module.Finite.of_surjective (0 : R →ₗ[R] D.homology i)
        (fun x => ⟨0, Subsingleton.elim _ _⟩)
  · let L := ModuleCat.of R (ResidueField R)
    let K := ModuleCat.of S (ResidueField S)
    let e := residueRestrictionEquiv f hf
    have hg := regularLocal_gorenstein S
    refine ⟨fun i h => vanish f L e.symm.toModuleIso J i fun j hj =>
      localGorenstein_ext_vanishing S hg n hn j (by omega), ?_⟩
    obtain ⟨u⟩ := localGorenstein_ext_equiv S hg n hn
    let v := shiftedHomEquiv f L e.symm.toModuleIso J 0 n (add_zero _)
    exact ⟨(upgradeRestriction f hf (v.trans ((shiftedStalkHomEquivExt K Y n).trans
      ((u.restrictScalars S).trans e)))).toModuleIso⟩

open AdvCommAlg.CohenMacaulay
open Localization (AtPrime localRingHom)

private lemma localizedSurj (f : S →+* R) (hf : Function.Surjective f) (p : Ideal R)
    [p.IsPrime] : Function.Surjective (localRingHom (p.comap f) p f rfl) := by
  intro z
  obtain ⟨⟨r,t⟩, hz⟩ := IsLocalization.surj p.primeCompl z
  obtain ⟨s, rfl⟩ := hf r
  obtain ⟨u, hu⟩ := hf t
  let v : (p.comap f).primeCompl := ⟨u, show f u ∉ p by rw [hu]; exact t.property⟩
  refine ⟨IsLocalization.mk' _ s v, ?_⟩
  rw [Localization.localRingHom_mk']
  exact (IsLocalization.mk'_eq_iff_eq_mul).mpr (by
    change algebraMap _ _ (f s) = z * algebraMap _ _ (f u)
    rw [hu]; exact hz.symm)

set_option backward.isDefEq.respectTransparency false in
private def localizedRestrict [Algebra S R] (hf : Function.Surjective (algebraMap S R))
    (p : Ideal R) [p.IsPrime] (M : ModuleCat.{u} R) (N : Type u) [AddCommGroup N] [Module (AtPrime p) N]
    [Module R N] [IsScalarTower R (AtPrime p) N]
    (l : M →ₗ[R] N) [IsLocalizedModule p.primeCompl l] :
    let f := algebraMap S R
    let q := p.comap f
    ((restrictScalars f).obj M).localizedModule q.primeCompl ≃ₗ[AtPrime q]
      (restrictScalars (localRingHom q p f rfl)).obj (ModuleCat.of _ N) := by
  let f := algebraMap S R
  let q := p.comap f
  let g := localRingHom q p f rfl
  let X := (restrictScalars f).obj M
  letI : Module (AtPrime q) N := Module.compHom N g
  letI : Module S N := Module.compHom N f
  have : IsScalarTower S (AtPrime q) N := IsScalarTower.of_algebraMap_smul fun s x => by
    change g (algebraMap S (AtPrime q) s) • (x : N) = f s • (x : N)
    rw [Localization.localRingHom_to_map, IsScalarTower.algebraMap_smul]
  let L : X →ₗ[S] N :=
    { toFun := l, map_add' := l.map_add, map_smul' := fun s x => l.map_smul (f s) x }
  have h : IsLocalizedModule q.primeCompl L := by
    constructor
    · intro s
      rw [Module.End.isUnit_iff]
      have hunit := IsLocalizedModule.map_units l (⟨f s, s.property⟩ : p.primeCompl)
      rw [Module.End.isUnit_iff] at hunit
      exact hunit
    · intro y
      obtain ⟨⟨x,t⟩, ht⟩ := IsLocalizedModule.surj p.primeCompl l (y : N)
      obtain ⟨s, hs⟩ := hf t
      refine ⟨⟨x, ⟨s, show f s ∉ p by rw [show f s = t from hs]; exact t.property⟩⟩, ?_⟩
      change f s • (y : N) = l x
      rw [show f s = t from hs]
      exact ht
    · intro x y he
      obtain ⟨t, ht⟩ := IsLocalizedModule.exists_of_eq (S := p.primeCompl) (f := l)
        (show l x = l y from he)
      obtain ⟨s, hs⟩ := hf t
      refine ⟨⟨s, show f s ∉ p by rw [show f s = t from hs]; exact t.property⟩, ?_⟩
      change f s • (x : M) = f s • (y : M)
      rw [show f s = t from hs]
      exact ht
  exact IsLocalizedModule.mapEquiv q.primeCompl (X.localizedModuleMkLinearMap q.primeCompl)
    L (AtPrime q) (LinearEquiv.refl S X)


private lemma dimNat (A : Type u) [CommRing A] [IsNoetherianRing A] [IsLocalRing A] :
    ∃ d : ℕ, ringKrullDim A = (d : WithBot ℕ∞) := by
  obtain ⟨d, hd⟩ := exists_nat_dimension (R := A) A
  exact ⟨d, (Module.supportDim_self_eq_ringKrullDim A).symm.trans hd⟩

private lemma dimAdd [IsNoetherianRing R] [IsLocalRing R] (h : LocalCohenMacaulay R R)
    (p : Ideal R) [p.IsPrime] {d a e : ℕ} (hd : ringKrullDim R = (d : WithBot ℕ∞))
    (ha : ringKrullDim (AtPrime p) = (a : WithBot ℕ∞))
    (he : ringKrullDim (R ⧸ p) = (e : WithBot ℕ∞)) : d = a + e := by
  have h' : (p.height : WithBot ℕ∞) + ringKrullDim (R ⧸ p) = ringKrullDim R :=
    prime_height_add_quotient_dimension (cohenMacaulayRing_of_localCohenMacaulay_self h)
      ⟨p, inferInstance⟩
  rw [← IsLocalization.AtPrime.ringKrullDim_eq_height p (AtPrime p), ha, he, hd] at h'
  exact_mod_cast h'.symm

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
private theorem omegaLocal [Algebra S R] [IsNoetherianRing S] [IsNoetherianRing R]
    [IsLocalRing S] [IsLocalRing R] (hf : Function.Surjective (algebraMap S R))
    (p : Ideal R) [p.IsPrime] (n d a b : ℕ) (hc : n-d = a-b) :
    let q := p.comap (algebraMap S R)
    letI := (localRingHom q p (algebraMap S R) rfl).toAlgebra
    Nonempty (LocalizedModule p.primeCompl (omega S R n d) ≃ₗ[AtPrime p]
      omega (AtPrime q) (AtPrime p) a b) := by
  let f := algebraMap S R
  let q := p.comap f
  let g := localRingHom q p f rfl
  let := g.toAlgebra
  let W := omega S R n d
  let X := (restrictScalars f).obj (ModuleCat.of R R)
  let Y := ModuleCat.of S S
  have : Module.Finite S X := source_finite hf
  let i := localizedRestrict hf p (ModuleCat.of R R) (AtPrime p) (Algebra.linearMap R (AtPrime p))
  let u := localizedRestrict hf p W (LocalizedModule p.primeCompl W)
    (LocalizedModule.mkLinearMap p.primeCompl W)
  let v := IsLocalizedModule.mapEquiv q.primeCompl
    (((restrictScalars f).obj W).localizedModuleMkLinearMap q.primeCompl)
    (LocalizedModule.mkLinearMap q.primeCompl (Ext X Y (n-d))) (AtPrime q)
    (extBase (S := S) (R := R) n d)
  let w := ExtLocalization.primeComparisonEquiv S q X (n-d)
  let z := ExtLocalization.extEquivOfIso
    (show X.localizedModule q.primeCompl ≅ (restrictScalars g).obj (ModuleCat.of (AtPrime p) (AtPrime p))
      from i.toModuleIso)
    (Iso.refl (ModuleCat.of (AtPrime q) (AtPrime q))) (n-d)
  refine ⟨upgradeRestriction g (localizedSurj f hf p)
    (A := ModuleCat.of (AtPrime p) (LocalizedModule p.primeCompl W))
    (B := omega (AtPrime q) (AtPrime p) a b) ?_⟩
  have k := u.symm.trans (v.trans (w.trans z))
  rw [hc] at k
  exact k.trans (extBase (S := AtPrime q) (R := AtPrime p) a b).symm

theorem localization : Specs.GeoVolumeTwo.CanonicalCM.localization.{u} := by
  intro S R _ _ _ _ _ _ hf hcm n d hn hd p _
  let q := p.comap (algebraMap S R)
  obtain ⟨a, ha⟩ := dimNat (AtPrime q)
  obtain ⟨b, hb⟩ := dimNat (AtPrime p)
  have := IsLocalRing.of_surjective' (Ideal.Quotient.mk p) Ideal.Quotient.mk_surjective
  obtain ⟨e, he⟩ := dimNat (R ⧸ p)
  let j : (S ⧸ q) ≃+* (R ⧸ p) := RingEquiv.ofBijective
    (Ideal.quotientMap p (algebraMap S R) le_rfl)
    ⟨Ideal.quotientMap_injective, Ideal.quotientMap_surjective hf⟩
  have h1 := dimAdd (regularLocal_cohenMacaulay S) q hn ha
    ((ringKrullDim_eq_of_ringEquiv j).trans he)
  have h2 := dimAdd hcm p hd hb he
  exact ⟨a, b, e, ha, hb, he, h1, h2, omegaLocal hf p n d a b (by omega)⟩

private lemma genericGorenstein [IsDomain R] [IsNoetherianRing R] :
    LocalGorenstein (AtPrime (⊥ : Ideal R)) := by
  have : IsFractionRing R (AtPrime (⊥ : Ideal R)) := by
    change IsLocalization (nonZeroDivisors R) _
    rw [← Ideal.primeCompl_bot]
    infer_instance
  let e := IsLocalization.algEquiv (nonZeroDivisors R) (AtPrime (⊥ : Ideal R)) (FractionRing R)
  exact (localGorenstein_ringEquiv e.toRingEquiv).mpr (field_gorenstein _)

theorem domain : Specs.GeoVolumeTwo.CanonicalCM.domain.{u} := by
  intro S R _ _ _ _ _ _ _ hf hcm n d hn hd
  let f := algebraMap S R
  constructor
  · intro r hr x hx
    obtain ⟨s, rfl⟩ := hf r
    by_cases hs : IsUnit s
    · exact (hs.map f).smul_eq_zero.mp hx
    let X := (restrictScalars f).obj (ModuleCat.of R R)
    have : Module.Finite S X := source_finite hf
    have hreg : IsSMulRegular X s := by
      intro a b h
      let a' : R := a
      let b' : R := b
      change a' = b'
      exact mul_left_cancel₀ hr (show f s * a' = f s * b' from h)
    have hdual := (cohenMacaulay_ext_reduction S (regularLocal_gorenstein S) X
      (source_cm hf hcm) n d hn ((source_dimension hf).trans hd) s
      (show s ∈ IsLocalRing.maximalIdeal S from hs) hreg).1
    let e := extBase (S := S) (R := R) n d
    let y : (restrictScalars f).obj (omega S R n d) := x
    have h : s • y = 0 := hx
    change y = 0
    apply e.injective
    apply hdual
    change s • e y = s • e 0
    rw [← e.map_smul, h, map_zero, smul_zero]
  · let p : Ideal R := ⊥
    let q := p.comap f
    let g := localRingHom q p f rfl
    let := g.toAlgebra
    have : IsRegularLocalRing (AtPrime q) := regularLocal_localization_atPrime S q
    obtain ⟨a, b, _, ha, hb, _, _, _, ⟨i⟩⟩ := localization S R hf hcm n d hn hd p
    have hg : LocalGorenstein (AtPrime p) := genericGorenstein
    have h := properties (AtPrime q) (AtPrime p) (localizedSurj f hf p)
      (localGorenstein_cohenMacaulay _ hg) a b ha hb
    obtain ⟨j⟩ := h.2.2.2.2.1.mp hg
    exact ⟨i.trans j⟩

universe w

private theorem singleOfConcentrated [HasDerivedCategory.{w} (ModuleCat.{u} R)]
    (D : CochainComplex (ModuleCat.{u} R) ℤ) (i : ℤ) (M : ModuleCat.{u} R)
    (hz : ∀ j, j ≠ i → IsZero (D.homology j)) (b : D.homology i ≅ M) :
    Nonempty (DerivedCategory.Q.obj D ≅ (DerivedCategory.singleFunctor (ModuleCat R) i).obj M) := by
  let X := DerivedCategory.Q.obj D
  let H (j : ℤ) := DerivedCategory.homologyFunctor (ModuleCat.{u} R) j
  let e (j : ℤ) : (H j).obj X ≅ D.homology j :=
    (DerivedCategory.homologyFunctorFactors _ j).app D
  have : X.IsGE i := (DerivedCategory.isGE_iff X i).mpr fun j hj =>
    (hz j hj.ne).of_iso (e j)
  have : X.IsLE i := (DerivedCategory.isLE_iff X i).mpr fun j hj =>
    (hz j hj.ne').of_iso (e j)
  obtain ⟨N, ⟨a⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE X i
  let t : N ≅ M :=
    ((DerivedCategory.singleFunctorCompHomologyFunctorIso (ModuleCat R) i).app N).symm ≪≫
      (H i).mapIso a.symm ≪≫ e i ≪≫ b
  exact ⟨a ≪≫ (DerivedCategory.singleFunctor (ModuleCat R) i).mapIso t⟩

theorem derived : Specs.GeoVolumeTwo.CanonicalCM.derived.{u,w} := by
  intro S R _ _ _ _ _ _ hf hcm n d hn hd _ J
  obtain ⟨_, _, _, _, hq, hz, ⟨b⟩, _, hk, ⟨c⟩⟩ :=
    (dualizing S R hf hcm n d hn hd).2 J
  obtain ⟨a⟩ := singleOfConcentrated _ _ _ hz b
  let t := ((DerivedCategory.singleFunctors (ModuleCat.{u} R)).shiftIso (d : ℤ) (-(d : ℤ)) 0
    (add_neg_cancel (d : ℤ))).app (omega S R n d)
  exact ⟨(DerivedCategory.isIso_Q_map_iff_quasiIso (ModuleCat R)
    (homothety (algebraMap S R) J.complex)).mpr hq, ⟨a ≪≫ t.symm⟩,
    singleOfConcentrated _ _ _ hk c⟩

end GeoVolumeTwo.CanonicalCM
