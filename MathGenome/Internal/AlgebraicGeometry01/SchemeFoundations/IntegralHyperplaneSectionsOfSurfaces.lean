import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.IntegralHyperplaneSectionsOfSurfaces
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.TraceDualityForLineBundles
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothHyperplaneSectionsOfSurfaces
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperGlobalFunctions
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SerreVanishingFiniteness
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothEmbeddingAdjunction
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import Mathlib.Topology.Connected.Clopen
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.TraceDualityForLineBundles
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped AlgebraicGeometry

universe u

namespace SchemeFoundations.IntegralHyperplaneSectionsOfSurfaces

open Specs.SchemeFoundations.IntegralHyperplaneSectionsOfSurfaces
open Specs.SchemeFoundations.TraceDualityForLineBundles (TraceDualityStatement H cohomologyNatIso)
open Specs.SchemeFoundations.SmoothProjectiveDuality (HSheaf dualCoefficients)
open Specs.SchemeFoundations.RelativeDifferentialSheaf (relativeDifferentialForms)
open LineBundleSpecs (IsLineBundle unit tensor dual tensorPower)
open DivisorSpecs
open private regularStalks_of_smooth from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothnessAndGeometricRegularityOverField
open private EmbeddedConclusion transport_embedded
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SerreVanishingFiniteness
open private isIso_sectionMap_iff from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
open private polynomialGenerated from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjectiveTwistSheaves
open private coherent_of_locally_coherent coherent_of_iso from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CoherentModules
open private section_of_local_fields fieldValue_injective fieldValue_res
  fractional_stalk_of_representative toAssociatedModule_isIso
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierAndWeilDivisors

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

/-- A scheme with a domain of global sections has connected underlying space if nonempty. -/
private theorem connected_of_global_domain (Z : Scheme.{u}) [Nonempty Z]
    [IsDomain Γ(Z, ⊤)] : ConnectedSpace Z := by
  refine connectedSpace_iff_clopen.mpr ⟨inferInstance, fun S hS => ?_⟩
  by_contra! h
  let U : Z.Opens := ⟨S, hS.2⟩
  let V : Z.Opens := ⟨Sᶜ, hS.1.isOpen_compl⟩
  have hd : U ⊓ V = ⊥ := by
    ext x
    change (x ∈ S ∧ x ∉ S) ↔ x ∈ (∅ : Set Z)
    simp
  have ht : U ⊔ V = ⊤ := by
    ext x
    change (x ∈ S ∨ x ∉ S) ↔ x ∈ (Set.univ : Set Z)
    exact iff_of_true (Classical.em _) trivial
  haveI : Nonempty U := h.1.to_subtype
  haveI : Nonempty V := (Set.nonempty_compl.mpr h.2).to_subtype
  let e : Γ(Z, U ⊔ V) ≅ CommRingCat.of (Γ(Z, U) × Γ(Z, V)) :=
    (Z.sheaf.isProductOfDisjoint U V hd).conePointUniqueUpToIso (CommRingCat.prodFanIsLimit _ _)
  haveI : IsDomain Γ(Z, U ⊔ V) := ht.symm ▸ (inferInstance : IsDomain Γ(Z, ⊤))
  haveI : IsDomain (Γ(Z, U) × Γ(Z, V)) :=
    e.symm.commRingCatIsoToRingEquiv.toMulEquiv.isDomain _
  exact false_of_nontrivial_of_product_domain Γ(Z, U) Γ(Z, V)

/-- The connectedness implication applies to a possibly nonreduced thickening. -/
private theorem connected_of_thickening_global_surjective
    {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [IsIntegral X]
    (p : X ⟶ Spec (CommRingCat.of k)) [IsProper p] (I : X.IdealSheafData)
    [Nonempty I.subscheme] {m : ℕ} (hm : m ≠ 0)
    (hs : Function.Surjective ((I ^ m).subschemeι.appTop).hom) :
    ConnectedSpace I.subscheme := by
  have heq := I.support_pow m hm
  let e : (I ^ m).subscheme ≃ₜ I.subscheme :=
    Homeomorph.setCongr (congrArg (fun A : Closeds X => (A : Set X)) heq)
  letI : Nonempty (I ^ m).subscheme := ⟨e.symm (Classical.choice (inferInstance : Nonempty I.subscheme))⟩
  let r := ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ p.appTop ≫
    (I ^ m).subschemeι.appTop).hom
  have hsurj : Function.Surjective r :=
    hs.comp (ProperGlobalFunctions.schemeConstants k X p).surjective
  letI : Nonempty (⊤ : (I ^ m).subscheme.Opens) := by
    obtain ⟨x⟩ := (inferInstance : Nonempty (I ^ m).subscheme)
    exact ⟨⟨x, trivial⟩⟩
  letI : IsDomain Γ((I ^ m).subscheme, ⊤) :=
    (RingEquiv.ofBijective r ⟨r.injective, hsurj⟩).symm.toMulEquiv.isDomain _
  letI := connected_of_global_domain (I ^ m).subscheme
  exact e.surjective.connectedSpace e.continuous

/-- The perfect degree-one pairing in dimension two transfers vanishing. -/
private theorem vanishing_of_dual_vanishing {k : Type u} [Field k] {X : Scheme.{u}}
    [IsIntegral X] (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p]
    (trace : TraceDualityStatement.{u})
    (hp : Specs.SchemeFoundations.TraceDualityForLineBundles.IsProjectiveOver p)
    (hd : topologicalKrullDim X = (2 : WithBot ℕ∞))
    (L : X.Modules) (hL : IsLineBundle L)
    (h : IsZero (HSheaf p (dualCoefficients (relativeDifferentialForms p 2) L) 1)) :
    IsZero (HSheaf p L 1) := by
  obtain ⟨n, M, i, _, hi, B, Q, τ, hPair⟩ := trace k X p 2 hp hd
  obtain ⟨_, pair, perfect, _, _⟩ := hPair.2.2 L hL
  let q := i ≫ Specs.SchemeFoundations.AmbientProjectiveTraceDuality.structuralMap M
  have hq : q = p := hi
  have h' : IsZero (HSheaf q (dualCoefficients (relativeDifferentialForms q 2) L) 1) := hq ▸ h
  let e := cohomologyNatIso q (dualCoefficients (relativeDifferentialForms q 2) L) 1
  have hz : IsZero (H q (dualCoefficients (relativeDifferentialForms q 2) L) (2 - 1)) :=
    h'.of_iso e
  have hsub : Subsingleton (H q (dualCoefficients (relativeDifferentialForms q 2) L) (2 - 1)) :=
    ModuleCat.isZero_iff_subsingleton.mp hz
  have hsrc : IsZero (H q L 1) := ModuleCat.isZero_iff_subsingleton.mpr ⟨fun x y => by
    apply (perfect 1).bijective_left.injective
    ext z
    have hz0 := @Subsingleton.elim _ hsub z 0
    rw [hz0, map_zero, map_zero]⟩
  have hfinal : IsZero (HSheaf q L 1) := hsrc.of_iso (cohomologyNatIso q L 1).symm
  exact hq ▸ hfinal

private theorem minimalPrime_unique_below {R S : Type u} [CommRing R] [CommRing S]
    [Algebra R S] [IsDomain S] (p : Ideal R) [p.IsPrime]
    [IsLocalization.AtPrime S p] {a b : Ideal R} (ha : a ∈ minimalPrimes R)
    (hb : b ∈ minimalPrimes R) (hap : a ≤ p) (hbp : b ≤ p) : a = b := by
  have mapped (j : Ideal R) (hj : j ∈ minimalPrimes R) (hjp : j ≤ p) :
      j = Ideal.under R (⊥ : Ideal S) := by
    have hd : Disjoint (p.primeCompl : Set R) j :=
      Set.disjoint_left.mpr fun _ hx h => hx (hjp h)
    have he := IsLocalization.under_map_of_isPrime_disjoint p.primeCompl S hj.isPrime hd
    have hm : j.map (algebraMap R S) ∈ minimalPrimes S := by
      change _ ∈ (⊥ : Ideal S).minimalPrimes
      rw [← Ideal.map_bot (f := algebraMap R S), IsLocalization.minimalPrimes_map p.primeCompl,
        Set.mem_preimage, he]
      exact hj
    rw [IsDomain.minimalPrimes_eq_singleton_bot, Set.mem_singleton_iff] at hm
    rw [← he, hm]
  exact (mapped a ha hap).trans (mapped b hb hbp).symm

private theorem components_unique_at_of_stalk_domains (Z : Scheme.{u})
    [∀ z : Z, IsDomain (Z.presheaf.stalk z)] (x : Z)
    {A B : Set Z} (hA : A ∈ irreducibleComponents Z) (hB : B ∈ irreducibleComponents Z)
    (hxA : x ∈ A) (hxB : x ∈ B) : A = B := by
  obtain ⟨V, hV, hxU, _⟩ := Opens.isBasis_iff_nbhd.mp Z.isBasis_affineOpens
    (show x ∈ (⊤ : Z.Opens) from trivial)
  let U : Z.affineOpens := ⟨V, hV⟩
  let j := U.2.fromSpec
  let y := U.2.primeIdealOf ⟨x, hxU⟩
  have hy : j y = x := U.2.fromSpec_primeIdealOf ⟨x, hxU⟩
  have ho : IsOpenMap j := j.isOpenEmbedding.isOpenMap
  have hA' : j ⁻¹' A ∈ irreducibleComponents (PrimeSpectrum Γ(Z, U.1)) :=
    preimage_mem_irreducibleComponents hA j.isOpenEmbedding
      ⟨x, hxA, y, hy⟩
  have hB' : j ⁻¹' B ∈ irreducibleComponents (PrimeSpectrum Γ(Z, U.1)) :=
    preimage_mem_irreducibleComponents hB j.isOpenEmbedding
      ⟨x, hxB, y, hy⟩
  rw [← PrimeSpectrum.zeroLocus_minimalPrimes] at hA' hB'
  obtain ⟨a, ha, ea⟩ := hA'
  obtain ⟨b, hb, eb⟩ := hB'
  let yU : U.1 := ⟨x, hxU⟩
  letI := TopCat.Presheaf.algebra_section_stalk Z.presheaf yU
  letI := U.2.isLocalization_stalk yU
  have hyA : j y ∈ A := hy.symm ▸ hxA
  have hyB : j y ∈ B := hy.symm ▸ hxB
  have ha' : a ≤ y.asIdeal := by
    change y ∈ PrimeSpectrum.zeroLocus (a : Set Γ(Z, U.1))
    rw [show PrimeSpectrum.zeroLocus (a : Set Γ(Z, U.1)) = j ⁻¹' A from ea]
    exact hyA
  have hb' : b ≤ y.asIdeal := by
    change y ∈ PrimeSpectrum.zeroLocus (b : Set Γ(Z, U.1))
    rw [show PrimeSpectrum.zeroLocus (b : Set Γ(Z, U.1)) = j ⁻¹' B from eb]
    exact hyB
  have he := minimalPrime_unique_below (S := Z.presheaf.stalk x) y.asIdeal ha hb ha' hb'
  have eq : j ⁻¹' A = j ⁻¹' B := ea.symm.trans (he ▸ eb)
  rw [← closure_image_preimage_of_isPreirreducible j ho A ⟨y, hyA⟩ hA.1.2
      (isClosed_of_mem_irreducibleComponents A hA),
    ← closure_image_preimage_of_isPreirreducible j ho B ⟨y, hyB⟩ hB.1.2
      (isClosed_of_mem_irreducibleComponents B hB), eq]

private theorem integral_of_smooth_connected {k : Type u} [Field k] {Z : Scheme.{u}}
    (q : Z ⟶ Spec (CommRingCat.of k)) [Smooth q] [ConnectedSpace Z] [CompactSpace Z] :
    IsIntegral Z := by
  letI : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian q
  letI (x : Z) : IsDomain (Z.presheaf.stalk x) := by
    haveI := regularStalks_of_smooth q x
    exact AdvCommAlg.Normality.regularLocal_isDomain _
  letI : IsNoetherian Z := ⟨⟩
  haveI : AlgebraicGeometry.IsReduced Z := isReduced_of_isReduced_stalk Z
  refine (isIntegral_iff_irreducibleSpace_and_isReduced Z).mpr ⟨?_, inferInstance⟩
  let x := Classical.choice (inferInstance : Nonempty Z)
  let A := irreducibleComponent x
  have hA : A ∈ irreducibleComponents Z := irreducibleComponent_mem_irreducibleComponents x
  have hAc : IsClosed A := isClosed_of_mem_irreducibleComponents A hA
  have hcompl : Aᶜ = ⋃₀ (irreducibleComponents Z \ {A}) := by
    ext y
    refine ⟨fun hy => ?_, fun hy hyA => ?_⟩
    · refine Set.mem_sUnion.mpr ⟨irreducibleComponent y,
        ⟨irreducibleComponent_mem_irreducibleComponents y, ?_⟩, mem_irreducibleComponent⟩
      exact fun e => hy ((Set.mem_singleton_iff.mp e) ▸ mem_irreducibleComponent)
    · obtain ⟨B, ⟨hB, hne⟩, hyB⟩ := Set.mem_sUnion.mp hy
      exact hne (Set.mem_singleton_iff.mpr (components_unique_at_of_stalk_domains Z y hB hA hyB hyA))
  have hAo : IsOpen A := by
    apply isClosed_compl_iff.mp
    rw [hcompl]
    apply Set.Finite.isClosed_sUnion
      (NoetherianSpace.finite_irreducibleComponents.subset Set.sdiff_subset)
    exact fun B hB => isClosed_of_mem_irreducibleComponents B hB.1
  have eq := (isClopen_iff.mp ⟨hAc, hAo⟩ : A = ∅ ∨ A = Set.univ).resolve_left hA.1.1.ne_empty
  exact { isPreirreducible_univ := eq ▸ hA.1.2
          toNonempty := inferInstance }

private def restrictionToClosed {X Z : Scheme.{u}} (j : Z ⟶ X) :
    unit X ⟶ (Scheme.Modules.pushforward j).obj (unit Z) :=
  SheafOfModules.unitToPushforwardObjUnit j.toRingCatSheafHom

private theorem restrictionToClosed_epi {X Z : Scheme.{u}} (j : Z ⟶ X)
    [IsClosedImmersion j] : Epi (restrictionToClosed j) := by
  let F : X.Modules ⥤ TopCat.Sheaf Ab X := SheafOfModules.toSheaf _
  let f := restrictionToClosed j
  have he : Epi (F.map f) := by
    apply (TopCat.Sheaf.isLocallySurjective_iff_epi _).mp
    rw [TopCat.Presheaf.isLocallySurjective_iff]
    intro U s x hx
    obtain ⟨V, hV, hxV, hVU⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens hx
    obtain ⟨r, hr⟩ := j.app_surjective V hV
      (((F.obj ((Scheme.Modules.pushforward j).obj (unit Z))).obj.map (homOfLE hVU).op) s)
    exact ⟨V, hVU, ⟨r, hr⟩, hxV⟩
  constructor
  intro T l r hlr
  have : F.Faithful :=
    inferInstanceAs (SheafOfModules.toSheaf.{u} X.ringCatSheaf).Faithful
  apply F.map_injective
  apply (cancel_epi (F.map f)).mp
  simpa only [← Functor.map_comp] using F.congr_map hlr

private theorem surjective_restriction_of_kernel_vanishing
    {k : Type u} [Field k] {X Z : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    (j : Z ⟶ X) [IsClosedImmersion j]
    (hz : IsZero (HSheaf p (kernel (restrictionToClosed j)) 1)) :
    Function.Surjective j.appTop.hom := by
  let g := restrictionToClosed j
  letI : Epi g := restrictionToClosed_epi j
  let S := ShortComplex.mk (kernel.ι g) g (kernel.condition g)
  have hS : S.ShortExact := { exact := S.exact_of_f_is_kernel (kernelIsKernel g) }
  obtain ⟨_, hT⟩ := SchemeFoundations.DerivedSchemeSections.cohomologyLongExact.2.2 p ⊤
  have he := hT.exact₃ hS 0
  have hg : Epi ((Specs.SchemeFoundations.DerivedSchemeSections.baseCohomologyValue p ⊤ 0).map g) :=
    he.exact.epi_f (hz.eq_of_tgt _ _)
  let R := SchemeFoundations.DerivedSchemeSections.sections (⊤ : X.Opens)
  let C := SchemeFoundations.DerivedSchemeSections.baseScalars p ⊤
  let e := Functor.isoWhiskerRight R.rightDerivedZeroIsoSelf C
  letI : Epi ((R.rightDerived 0 ⋙ C).map g) := hg
  have hm : Epi ((R ⋙ C).map g) := epi_of_epi_fac (e.hom.naturality g).symm
  exact (ModuleCat.epi_iff_surjective _).mp hm

/-- Local equations identifying a fractional ideal with the kernel ideal of a closed immersion. -/
private def KernelEquations {X : Scheme.{u}} [IsIntegral X] (I : X.IdealSheafData)
    (E : CartierDiv X) : Prop :=
  ∀ (U : X.Opens) (x : X), x ∈ U →
    ∃ (V : X.affineOpens) (_ : x ∈ V.1) (_ : V.1 ≤ U)
      (r : Γ(X, V.1)) (hr : ∀ y : V.1, sectionInField y r ≠ 0),
      I.ideal V = Ideal.span {r} ∧
      ∀ y : V.1, equationClass y.1 (Units.mk0 (sectionInField y r) (hr y))⁻¹ =
        E.toMul.val ⟨y.1, trivial⟩

private theorem field_ext {X : Scheme.{u}} [IsIntegral X] {U : X.Opens}
    {s t : Γ(X, U)} (h : ∀ x : U, sectionInField x s = sectionInField x t) : s = t := by
  apply TopCat.Presheaf.section_ext X.sheaf U
  intro x hx
  exact congrArg (X.presheaf.germ U x hx) (fieldValue_injective ⟨x, hx⟩ (h ⟨x, hx⟩))

private theorem regular_value_exists {X : Scheme.{u}} [IsIntegral X]
    {I : X.IdealSheafData} {E : CartierDiv X} (hE : KernelEquations I E)
    {U : X.Opens} (s : FractionalSection E U) :
    ∃ r : Γ(X, U), ∀ x : U, sectionInField x r = fractionalValue s x := by
  apply section_of_local_fields _ s.val.property
  intro x
  obtain ⟨V, hx, _, r, hr, _, he⟩ := hE U x.1 x.2
  let y : V.1 := ⟨x, hx⟩
  obtain ⟨a, ha⟩ := s.property x (Units.mk0 (sectionInField y r) (hr y))⁻¹ (he y)
  refine ⟨X.presheaf.germ V.1 x hx r * a, ?_⟩
  rw [map_mul]
  exact ha.symm

private def regularValue {X : Scheme.{u}} [IsIntegral X]
    {I : X.IdealSheafData} {E : CartierDiv X} (hE : KernelEquations I E)
    {U : X.Opens} (s : FractionalSection E U) : Γ(X, U) :=
  Classical.choose (regular_value_exists hE s)

private theorem regularValue_spec {X : Scheme.{u}} [IsIntegral X]
    {I : X.IdealSheafData} {E : CartierDiv X} (hE : KernelEquations I E)
    {U : X.Opens} (s : FractionalSection E U) (x : U) :
    sectionInField x (regularValue hE s) = fractionalValue s x :=
  Classical.choose_spec (regular_value_exists hE s) x

private def fractionalAsModule {X : Scheme.{u}} [IsIntegral X] (E : CartierDiv X) : X.Modules :=
  ⟨fractionalPresheaf E, CartierAndWeilDivisors.fractionalSheaf X E⟩

private def fractionalRegularInclusion {X : Scheme.{u}} [IsIntegral X]
    {I : X.IdealSheafData} {E : CartierDiv X} (hE : KernelEquations I E) :
    fractionalAsModule E ⟶ unit X where
  val.app U := by
    let R := X.ringCatSheaf.obj.obj U
    change (fractionalPresheaf E).obj U ⟶ ModuleCat.of R R
    exact ModuleCat.ofHom (R := R)
      { toFun := regularValue hE
        map_add' := fun s t => field_ext fun x => by
          simp only [map_add, regularValue_spec]
          rfl
        map_smul' := fun r s => field_ext fun x => by
          change sectionInField x (regularValue hE (r • s)) =
            sectionInField x ((show Γ(X, U.unop) from r) * regularValue hE s)
          rw [regularValue_spec, map_mul, regularValue_spec]
          rfl }
  val.naturality i := by
    ext s
    apply field_ext
    intro x
    change sectionInField x (regularValue hE ((fractionalPresheaf E).map i s)) =
      sectionInField x (X.presheaf.map i (regularValue hE s))
    exact (regularValue_spec hE _ x).trans
      ((regularValue_spec hE s (i.unop x)).symm.trans (fieldValue_res i.unop x _).symm)

private theorem fractionalRegularInclusion_zero {X : Scheme.{u}} [IsIntegral X]
    {I : X.IdealSheafData} {E : CartierDiv X} (hE : KernelEquations I E) :
    fractionalRegularInclusion hE ≫ restrictionToClosed I.subschemeι = 0 := by
  apply Scheme.Modules.hom_ext
  intro U
  ext s
  change I.subschemeι.app U (regularValue hE s) = 0
  apply TopCat.Presheaf.section_ext I.subscheme.sheaf
  intro z hz
  obtain ⟨V, hx, hVU, r, hr, hi, he⟩ := hE U (I.subschemeι z) hz
  let v : V.1 ⟶ U := homOfLE hVU
  let t : FractionalSection E V.1 := (fractionalPresheaf E).map v.op s
  let y : V.1 := ⟨I.subschemeι z, hx⟩
  let c := sectionInField y r
  obtain ⟨a, ha⟩ := section_of_local_fields (fun x => fractionalValue t x / c)
    (t.val.property.comp (· / c)) (fun x => by
      obtain ⟨w, hw⟩ := t.property x _ (he x)
      refine ⟨w, ?_⟩
      rw [show fractionalValue t x = _ from hw]
      change _ = ((Units.mk0 (sectionInField x r) (hr x) : X.functionField) * _) / c
      rw [show (Units.mk0 (sectionInField x r) (hr x) : X.functionField) = c from
        sectionInField_eq x y r]
      field_simp [show c ≠ 0 from hr y])
  have hres : X.presheaf.map v.op (regularValue hE s) = r * a := by
    apply field_ext
    intro x
    rw [fieldValue_res, regularValue_spec, map_mul, ha, sectionInField_eq x y r]
    change fractionalValue t x = c * (fractionalValue t x / c)
    field_simp [show c ≠ 0 from hr y]
  have hker : I.subschemeι.app V.1 (X.presheaf.map v.op (regularValue hE s)) = 0 := by
    change _ ∈ RingHom.ker (I.subschemeι.app V.1).hom
    rw [I.ker_subschemeι_app V, hi, hres, Ideal.mem_span_singleton]
    exact ⟨a, rfl⟩
  let v' := ((Opens.map I.subschemeι.base).map v)
  have hnat := congrArg (fun g => g (regularValue hE s)) (I.subschemeι.naturality v.op)
  change I.subschemeι.app V.1 (X.presheaf.map v.op (regularValue hE s)) =
    I.subscheme.presheaf.map v'.op (I.subschemeι.app U (regularValue hE s)) at hnat
  rw [hker] at hnat
  exact (I.subscheme.presheaf.germ_res_apply v' z hx _).symm.trans
    ((congrArg (I.subscheme.presheaf.germ (I.subschemeι ⁻¹ᵁ V.1) z hx) hnat.symm).trans
      ((map_zero _).trans (map_zero _).symm))

private theorem principal_ideal_kernel_iso {X : Scheme.{u}} [IsIntegral X]
    {I : X.IdealSheafData} {E : CartierDiv X} (hE : KernelEquations I E) :
    Nonempty (associatedModule E ≅ kernel (restrictionToClosed I.subschemeι)) := by
  let g := restrictionToClosed I.subschemeι
  let a := fractionalRegularInclusion hE
  let f : fractionalAsModule E ⟶ kernel g := kernel.lift g a (fractionalRegularInclusion_zero hE)
  have hf : IsIso f := by
    rw [Scheme.Modules.Hom.isIso_iff_isIso_app]
    intro U
    let R := SchemeFoundations.DerivedSchemeSections.sections U
    let b := PreservesKernel.iso R g ≪≫ ModuleCat.kernelIsoKer (R.map g)
    have hb : b.hom ≫ ModuleCat.ofHom (R.map g).hom.ker.subtype = (kernel.ι g).val.app (op U) := by
      change _ = R.map (kernel.ι g)
      simp [b, ModuleCat.kernelIsoKer_hom_ker_subtype, kernelComparison_comp_ι]
    have hfb (s : FractionalSection E U) :
        ((b.hom (f.val.app (op U) s)).val : Γ(X, U)) = regularValue hE s := by
      change (b.hom ≫ ModuleCat.ofHom (R.map g).hom.ker.subtype) (f.val.app (op U) s) = _
      rw [hb]
      exact congr($(kernel.lift_ι g a (fractionalRegularInclusion_zero hE)).app U s)
    have hbij : Function.Bijective (f.val.app (op U) ≫ b.hom) := by
      constructor
      · intro s t h
        change b.hom (f.val.app (op U) s) = b.hom (f.val.app (op U) t) at h
        apply Subtype.ext
        apply Subtype.ext
        funext x
        change fractionalValue s x = fractionalValue t x
        rw [← regularValue_spec hE s x, ← regularValue_spec hE t x]
        exact congrArg (sectionInField x) ((hfb s).symm.trans (congrArg Subtype.val h |>.trans (hfb t)))
      · intro r
        let t : Γ(X, U) := r.val
        have hz : I.subschemeι.app U t = 0 := r.property
        let s : FractionalSection E U :=
          ⟨⟨(fun y => sectionInField y t), IsLocallyConstant.of_constant _ (fun x y => sectionInField_eq x y t)⟩,
            fun x => by
              obtain ⟨V, hx, hVU, c, hc, hi, he⟩ := hE U x.1 x.2
              let y : V.1 := ⟨x, hx⟩
              let v : V.1 ⟶ U := homOfLE hVU
              have hm : X.presheaf.map v.op t ∈ I.ideal V := by
                rw [← I.ker_subschemeι_app V]
                change I.subschemeι.app V.1 (X.presheaf.map v.op t) = 0
                have hn := congrArg (fun g => g t) (I.subschemeι.naturality v.op)
                simpa only [CommRingCat.comp_apply, hz, map_zero] using hn
              rw [hi, Ideal.mem_span_singleton] at hm
              obtain ⟨d, hd⟩ := hm
              have hfield : sectionInField x t =
                  sectionInField y c * sectionInField y d := by
                exact (fieldValue_res v y t).symm.trans
                  ((congrArg (sectionInField y) hd).trans (map_mul (sectionInField y) c d))
              change InFractionalStalk E x.1 (sectionInField x t)
              rw [hfield]
              exact fractional_stalk_of_representative E x.1 _ (he y)
                (X.presheaf.germ V.1 x.1 hx d)⟩
        refine ⟨s, Subtype.ext ?_⟩
        change (b.hom (f.val.app (op U) s)).val = t
        rw [hfb]
        exact field_ext fun x => regularValue_spec hE s x
    let fi := f.val.app (op U)
    have hfi : IsIso fi := (ConcreteCategory.isIso_iff_bijective fi).mpr
      (((ConcreteCategory.bijective_of_isIso b.hom).of_comp_iff' fi).mp hbij)
    change IsIso ((forget₂ _ Ab).map fi)
    infer_instance
  let t : fractionalAsModule E ⟶ associatedModule E := ⟨toAssociatedModule E⟩
  letI : IsIso ((Scheme.Modules.toPresheaf X).map t) := by
    letI := toAssociatedModule_isIso E
    exact Functor.map_isIso (PresheafOfModules.toPresheaf X.ringCatSheaf.obj) (toAssociatedModule E)
  have ht : IsIso t := isIso_of_reflects_iso t (Scheme.Modules.toPresheaf X)
  exact ⟨(@asIso _ _ _ _ t ht).symm ≪≫ @asIso _ _ _ _ f hf⟩

private theorem trivial_kernel_equations (X : Scheme.{u}) [IsIntegral X] :
    KernelEquations (⊤ : X.IdealSheafData) (0 : CartierDiv X) := by
  intro U x hx
  obtain ⟨V, hV, hxV, hVU⟩ := exists_isAffineOpen_mem_and_subset hx
  refine ⟨⟨V, hV⟩, hxV, hVU, 1, fun y => by simp, ?_, fun y => ?_⟩
  · simp [Ideal.span_singleton_one]
  · have h : Units.mk0 (sectionInField y 1) (by simp) = 1 := Units.ext (map_one _)
    rw [h, inv_one, map_one]
    rfl

private theorem associated_zero_iso (X : Scheme.{u}) [IsIntegral X] :
    Nonempty (associatedModule (0 : CartierDiv X) ≅ unit X) := by
  let f := fractionalRegularInclusion (trivial_kernel_equations X)
  have hf : IsIso f := by
    rw [Scheme.Modules.Hom.isIso_iff_isIso_app]
    intro U
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    constructor
    · intro s t h
      change regularValue (trivial_kernel_equations X) s = regularValue (trivial_kernel_equations X) t at h
      apply Subtype.ext
      apply Subtype.ext
      funext x
      change fractionalValue s x = fractionalValue t x
      rw [← regularValue_spec (trivial_kernel_equations X) s x,
        ← regularValue_spec (trivial_kernel_equations X) t x, h]
    · intro r
      let s : FractionalSection (0 : CartierDiv X) U :=
        ⟨⟨(fun y => sectionInField y r), IsLocallyConstant.of_constant _ (fun x y => sectionInField_eq x y r)⟩,
          fun x => by
            exact fractional_stalk_of_representative (0 : CartierDiv X) x.1 1 (map_one (equationClass x.1))
              (X.presheaf.germ U x.1 x.2 r) |> fun h => by simpa [sectionInField] using h⟩
      refine ⟨s, field_ext fun x => ?_⟩
      exact regularValue_spec (trivial_kernel_equations X) s x
  let t : fractionalAsModule (0 : CartierDiv X) ⟶ associatedModule 0 :=
    ⟨toAssociatedModule 0⟩
  letI : IsIso ((Scheme.Modules.toPresheaf X).map t) := by
    letI := toAssociatedModule_isIso (0 : CartierDiv X)
    exact Functor.map_isIso (PresheafOfModules.toPresheaf X.ringCatSheaf.obj) (toAssociatedModule 0)
  have ht : IsIso t := isIso_of_reflects_iso t (Scheme.Modules.toPresheaf X)
  exact ⟨(@asIso _ _ _ _ t ht).symm ≪≫ @asIso _ _ _ _ f hf⟩

private theorem associated_nsmul_iso {X : Scheme.{u}} [IsIntegral X] (D : CartierDiv X)
    (m : ℕ) : Nonempty (tensorPower (associatedModule D) m ≅ associatedModule (m • D)) := by
  induction m with
  | zero =>
    simpa only [tensorPower, zero_nsmul] using
      (associated_zero_iso X).map Iso.symm
  | succ m ih =>
    obtain ⟨e⟩ := ih
    obtain ⟨q, _⟩ := CartierAndWeilDivisors.associatedTensor X (m • D) D
    rw [succ_nsmul]
    exact ⟨LineBundles.tensorIso e (Iso.refl _) ≪≫ q⟩

private theorem dual_associated_neg_iso {X : Scheme.{u}} [IsIntegral X] (D : CartierDiv X) :
    Nonempty (dual (associatedModule (-D)) ≅ associatedModule D) := by
  let A := associatedModule (-D)
  let B := associatedModule D
  obtain ⟨q, _⟩ := CartierAndWeilDivisors.associatedTensor X (-D) D
  obtain ⟨q0⟩ := associated_zero_iso X
  let v : tensor A B ≅ unit X :=
    q ≪≫ eqToIso (congrArg associatedModule (neg_add_cancel D)) ≪≫ q0
  obtain ⟨ev, _, hEv⟩ := LineBundles.dualEvaluation X A
    (CartierAndWeilDivisors.associatedLine X (-D))
  letI := hEv
  exact ⟨(LineBundles.tensorUnitRight _).symm ≪≫
    LineBundles.tensorIso (Iso.refl _) v.symm ≪≫ (LineBundles.tensorAssociator _ _ _).symm ≪≫
    LineBundles.tensorIso (asIso ev) (Iso.refl _) ≪≫ LineBundles.tensorUnitLeft _⟩

open Specs.SchemeFoundations.SmoothHyperplaneSectionsOfSurfaces
open Specs.SchemeFoundations.RelativeProjectiveSpace (PolynomialPieces)
open Specs.SchemeFoundations.ProjTwistingLine (twisting)
open Specs.SchemeFoundations.ProjectiveTwistSheaves (model_eq modelTwist twist)
open Specs.SchemeFoundations.RelativeDifferentialSheaf
  (LocalFrame IsLocallyFreeOfRank relativeDifferentials)
open Specs.SchemeFoundations.CoherentModules (IsCoherent)

private theorem hyperplane_power_equations {k : Type u} [Field k] {n : ℕ}
    {P : PolynomialPieces (Base k) n}
    {G : Specs.SchemeFoundations.RelativeProj.Gluing P.algebra (projectiveOver P)}
    (hcover : (⨆ j, ambientChart G j) = ⊤)
    {X : Scheme.{u}} [IsIntegral X] {i : X ⟶ (projectiveOver P).left}
    {a : Fin (n + 1) → k} {I : X.IdealSheafData} {D : CartierDiv X}
    (h : IsHyperplaneSection G i a I D) (m : ℕ) :
    KernelEquations (I ^ m) (-(m • D)) := by
  intro U x hx
  obtain ⟨j, hj⟩ := Opens.mem_iSup.mp (hcover.symm ▸
    (show i x ∈ (⊤ : (projectiveOver P).left.Opens) from trivial))
  obtain ⟨V, hV, hxV, hv⟩ := exists_isAffineOpen_mem_and_subset
    (show x ∈ U ⊓ i ⁻¹ᵁ ambientChart G j from ⟨hx, hj⟩)
  let V' : X.affineOpens := ⟨V, hV⟩
  letI : Nonempty V := ⟨⟨x, hxV⟩⟩
  have hv' : V ≤ i ⁻¹ᵁ ambientChart G j := le_trans hv inf_le_right
  let s := hyperplaneEquation G i a j V' hv'
  obtain ⟨hi, hs, hD⟩ := h j V' hv'
  have hh (y : V) : sectionInField y s ≠ 0 :=
    (X.algebraMap_germ_eq_germToFunctionField y.2 s).symm ▸ hs
  refine ⟨V', hxV, le_trans hv inf_le_left, s ^ m, fun y => by
    rw [map_pow]; exact pow_ne_zero m (hh y), ?_, ?_⟩
  · change I.ideal V' ^ m = Ideal.span {s ^ m}
    rw [hi, Ideal.span_singleton_pow]
  · intro y
    have he : (Units.mk0 (sectionInField y (s ^ m)) (by rw [map_pow]; exact pow_ne_zero m (hh y))) =
        Units.mk0 (X.germToFunctionField V s) hs ^ m :=
      Units.ext (by
        change sectionInField y (s ^ m) = (X.germToFunctionField V s) ^ m
        rw [map_pow]
        exact congrArg (· ^ m) (X.algebraMap_germ_eq_germToFunctionField y.2 s))
    rw [he, map_inv, map_pow, toMul_neg, toMul_nsmul]
    simp only [Subgroup.coe_inv, Subgroup.coe_pow, Pi.inv_apply, Pi.pow_apply]
    change (equationClass y.1 (Units.mk0 (X.germToFunctionField V s) hs) ^ m)⁻¹ =
      (D.toMul.val ⟨y.1, trivial⟩ ^ m)⁻¹
    rw [hD y]

private theorem pullback_tensor_power_iso {X Y : Scheme.{u}} (i : X ⟶ Y)
    (L : Y.Modules) (hL : IsLineBundle L) (m : ℕ) :
    Nonempty ((Scheme.Modules.pullback i).obj (tensorPower L m) ≅
      tensorPower ((Scheme.Modules.pullback i).obj L) m) := by
  induction m with
  | zero => exact LineBundles.pullbackUnit i
  | succ m ih =>
    obtain ⟨e⟩ := ih
    obtain ⟨q⟩ := LineBundles.linePullbackTensor i (tensorPower L m) L
      (LineBundles.powerIsLineBundle Y L hL (m : ℤ)) hL
    exact ⟨q ≪≫ LineBundles.tensorIso e (Iso.refl _)⟩

private theorem isLineBundle_of_rank_one {X : Scheme.{u}} (L : X.Modules)
    (h : IsLocallyFreeOfRank L 1) : IsLineBundle L := by
  intro x
  obtain ⟨U, hx, ⟨b⟩⟩ := h x
  let s := b.basis (Over.mk (𝟙 U)) 0
  have hs : IsIso (LineBundleSpecs.sectionMap s) := (isIso_sectionMap_iff _).mpr (by
    intro V hV
    let l : V ⟶ U := homOfLE hV
    let q : Over.mk l ⟶ Over.mk (𝟙 U) := Over.homMk l
    let B : Module.Basis (Fin 1) Γ(X, V) Γ(L, V) := b.basis (Over.mk l)
    have hres : LineBundleSpecs.restrictSection l s = B 0 := b.map_basis q 0
    change Function.Bijective (fun r : Γ(X, V) => r • LineBundleSpecs.restrictSection l s)
    rw [hres]
    constructor
    · intro a a' he
      simpa using congrArg (fun w => B.repr w 0) he
    · intro w
      exact ⟨B.repr w 0, by simpa only [Fin.sum_univ_one] using B.sum_repr w⟩)
  letI := hs
  exact ⟨U, hx, ⟨(asIso (LineBundleSpecs.sectionMap s)).symm⟩⟩

private theorem canonical_coherent {k : Type u} [Field k] {n : ℕ}
    {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
    (i : X ⟶ (Specs.SchemeFoundations.SmoothEmbeddingAdjunction.projective k n).left)
    [IsClosedImmersion i] [Smooth (i ≫ (Specs.SchemeFoundations.SmoothEmbeddingAdjunction.projective k n).hom)]
    (hd : topologicalKrullDim X = (2 : WithBot ℕ∞)) :
    IsCoherent (relativeDifferentialForms
      (i ≫ (Specs.SchemeFoundations.SmoothEmbeddingAdjunction.projective k n).hom) 2) := by
  let p := (Specs.SchemeFoundations.SmoothEmbeddingAdjunction.projective k n).hom
  let W := relativeDifferentialForms (i ≫ p) 2
  have hdim : Specs.SchemeFoundations.SmoothEmbeddingAdjunction.PureDimension X 2 := by
    intro S hS
    rw [irreducibleComponents_eq_singleton, Set.mem_singleton_iff] at hS
    subst S
    exact ((Homeomorph.Set.univ X).isHomeomorph.topologicalKrullDim_eq _).trans hd
  obtain ⟨q⟩ := SmoothEmbeddingAdjunction.shortExactConormalSequence k n i
  let S := ShortComplex.mk q.inclusion q.projection q.zero
  have h₁ := SmoothEmbeddingAdjunction.conormalRank k n 2 i hdim
  have hn := (SmoothEmbeddingAdjunction.regularEmbedding k n 2 i hdim).1
  have h₂ : IsLocallyFreeOfRank S.X₂ ((n - 2) + 2) := by
    rw [Nat.sub_add_cancel hn]
    intro x
    obtain ⟨U, hx, ⟨b⟩⟩ := TopExteriorPullback.projectiveDifferentialsRank k n (i x)
    obtain ⟨b', _⟩ := TopExteriorPullback.pullbackLocalFrame i b
    exact ⟨i ⁻¹ᵁ U, hx, ⟨b'⟩⟩
  have h₃ := DeterminantExactSequence.quotientRank S q.exact (n - 2) 2 h₁ h₂
    (SmoothEmbeddingAdjunction.smooth_differentials_finite_locally_free (i ≫ p))
  have hW : IsLineBundle W := isLineBundle_of_rank_one _
    (SchemeFoundations.exteriorPower_isLocallyFreeOfRank_one h₃)
  apply coherent_of_locally_coherent
  intro x
  obtain ⟨U, hx, ⟨e⟩⟩ := hW x
  letI : IsLocallyNoetherian U.toScheme := isLocallyNoetherian_of_isOpenImmersion U.ι
  exact ⟨U, hx, coherent_of_iso e.symm (CoherentModules.coherent_structure_sheaf _)⟩

private theorem model_serre_vanishing {k : Type u} [Field k] {n : ℕ}
    (pieces : Nonempty (PolynomialPieces (Base k) n)) :
    EmbeddedConclusion (CommRingCat.of k) (projectiveOver (Classical.choice pieces))
      (modelTwist pieces) := by
  apply transport_embedded (model_eq (CommRingCat.of k) n pieces)
    (twist (CommRingCat.of k) n) (modelTwist pieces)
  · intro d
    unfold twist
    rw [dite_eq_left pieces, cast_cast]
    rfl
  · exact SerreVanishingFiniteness.eventuallyGeneratedAndAcyclic (CommRingCat.of k) n

private theorem projective_and_coherent_on_model {k : Type u} [Field k] {n : ℕ}
    (pieces : Nonempty (PolynomialPieces (Base k) n))
    {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
    (i : X ⟶ (projectiveOver (Classical.choice pieces)).left)
    [IsClosedImmersion i] [Smooth (i ≫ (projectiveOver (Classical.choice pieces)).hom)]
    (hd : topologicalKrullDim X = (2 : WithBot ℕ∞)) :
    let p := i ≫ (projectiveOver (Classical.choice pieces)).hom
    Specs.SchemeFoundations.TraceDualityForLineBundles.IsProjectiveOver p ∧
      IsCoherent (relativeDifferentialForms p 2) := by
  let T := Specs.SchemeFoundations.SmoothEmbeddingAdjunction.projective k n
  have eq : T = projectiveOver (Classical.choice pieces) := model_eq _ _ pieces
  have h (S : Over (Base k)) (e : T = S) (j : X ⟶ S.left) [IsClosedImmersion j]
      [Smooth (j ≫ S.hom)] :
      Specs.SchemeFoundations.TraceDualityForLineBundles.IsProjectiveOver (j ≫ S.hom) ∧
        IsCoherent (relativeDifferentialForms (j ≫ S.hom) 2) := by
    subst S
    exact ⟨⟨n, j, inferInstance, rfl⟩, canonical_coherent j hd⟩
  exact h _ eq i

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The smooth hyperplane open gives integral curves, conditional on trace duality. -/
theorem integralHyperplaneSections_conditional (trace : TraceDualityStatement.{u}) :
    IntegralHyperplaneSections.{u} := by
  classical
  intro k _ _ n
  obtain ⟨pieces, G, hG, ht, hcover, H⟩ :=
    SmoothHyperplaneSectionsOfSurfaces.smoothHyperplaneSections k n
  refine ⟨pieces, G, hG, ht, hcover, ?_⟩
  intro X _ i _ _ hd
  let P := Classical.choice pieces
  let p := i ≫ (projectiveOver P).hom
  haveI : IsProper (projectiveOver P).hom := SurfaceHyperplaneAvoidance.projectiveOver_isProper G
  letI : IsProper p := inferInstance
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  obtain ⟨hp, hW⟩ := projective_and_coherent_on_model pieces i hd
  let W := relativeDifferentialForms p 2
  obtain ⟨bound, hbound⟩ := model_serre_vanishing pieces i W hW
  let m := bound.toNat + 1
  have hm : bound ≤ (m : ℤ) := by
    dsimp [m]
    omega
  have hmp : m ≠ 0 := Nat.succ_ne_zero _
  have hvan := (hbound m hm).2 1 Nat.one_pos
  obtain ⟨O, hO, hsec⟩ := H X i hd
  refine ⟨O, hO, fun a ha hmem => ?_⟩
  obtain ⟨I, D, hD, heff, hne, hs, hdim, ⟨eline⟩⟩ := hsec a ha hmem
  letI : Nonempty I.subscheme := hne
  let L := associatedModule (-(m • D))
  have hL := CartierAndWeilDivisors.associatedLine X (-(m • D))
  obtain ⟨e₁⟩ := dual_associated_neg_iso (m • D)
  obtain ⟨e₂⟩ := associated_nsmul_iso D m
  have htw : IsLineBundle (twisting (Base k) P.algebra) :=
    (ProjTwistingLine.construction _ _ (polynomialGenerated (A := CommRingCat.of k) pieces)).1
  obtain ⟨e₃⟩ := pullback_tensor_power_iso i _ htw m
  have powerIso {A B : X.Modules} (e : A ≅ B) (j : ℕ) :
      Nonempty (tensorPower A j ≅ tensorPower B j) := by
    induction j with
    | zero => exact ⟨Iso.refl _⟩
    | succ j ih =>
      obtain ⟨q⟩ := ih
      exact ⟨LineBundles.tensorIso q e⟩
  obtain ⟨e₄⟩ := powerIso eline m
  let e := e₁ ≪≫ e₂.symm ≪≫ e₄ ≪≫ e₃.symm
  let eW := LineBundles.tensorIso (Iso.refl W) e.symm ≪≫ LineBundles.tensorSymmetry W (dual L)
  have hdual : IsZero (HSheaf p (dualCoefficients W L) 1) :=
    hvan.of_iso ((Specs.SchemeFoundations.DerivedSchemeSections.baseCohomologyValue p ⊤ 1).mapIso eW.symm)
  have hz := vanishing_of_dual_vanishing p trace hp hd L hL hdual
  obtain ⟨ek⟩ := principal_ideal_kernel_iso (hyperplane_power_equations hcover hD m)
  have hker : IsZero (HSheaf p (kernel (restrictionToClosed (I ^ m).subschemeι)) 1) :=
    hz.of_iso ((Specs.SchemeFoundations.DerivedSchemeSections.baseCohomologyValue p ⊤ 1).mapIso ek.symm)
  have hsurj := surjective_restriction_of_kernel_vanishing p (I ^ m).subschemeι hker
  letI := connected_of_thickening_global_surjective p I hmp hsurj
  letI : Smooth (I.subschemeι ≫ p) := hs
  letI : IsProper (I.subschemeι ≫ p) := inferInstance
  letI : CompactSpace I.subscheme := QuasiCompact.compactSpace_of_compactSpace (I.subschemeι ≫ p)
  exact ⟨I, D, hD, heff, integral_of_smooth_connected (I.subschemeι ≫ p), hs, hdim, ⟨eline⟩⟩

end

end SchemeFoundations.IntegralHyperplaneSectionsOfSurfaces

universe v8_closure_a3f78c041b16db78_u0
theorem _root_.«SchemeFoundations».«IntegralHyperplaneSectionsOfSurfaces».«integralHyperplaneSections» : _root_.«Specs».«SchemeFoundations».«IntegralHyperplaneSectionsOfSurfaces».«IntegralHyperplaneSections».{v8_closure_a3f78c041b16db78_u0} :=
  @_root_.«SchemeFoundations».«IntegralHyperplaneSectionsOfSurfaces».«integralHyperplaneSections_conditional».{v8_closure_a3f78c041b16db78_u0} (@_root_.«SchemeFoundations».«TraceDualityForLineBundles».«traceDuality».{v8_closure_a3f78c041b16db78_u0})
