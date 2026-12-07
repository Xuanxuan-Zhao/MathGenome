import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.PrincipalizingRegularSurfaceIdeals
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CoherentModules
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.PointBlowupColengthDescent
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RegularSurfaceLocalFactoriality
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.ENat.BigOperators
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open IsLocalRing
open scoped AlgebraicGeometry

universe u

namespace SchemeFoundations.PrincipalizingRegularSurfaceIdeals

open Specs.SchemeFoundations.PrincipalizingRegularSurfaceIdeals
open Specs.SchemeFoundations.ClosedSubschemes (idealSections idealStalk affineIdeal)
open Specs.SchemeFoundations.ExceptionalPointConormal (idealModule idealPresheaf IdealSheafCondition)
open Specs.SchemeFoundations.BlowingUpRegularSurfacePoints (IsRegularScheme pointIdeal)
open Specs.SchemeFoundations.BlowupOfIdeal (blowup imageIdeal)
open SchemeFoundations.DivisorSpecs (IsEffectiveCartier)
open private structureMap_kernel from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ClosedSubschemes
open private coherent_of_iso from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CoherentModules
open private map_colon_of_fg affineIdeal_support from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.BlowingUpRegularSurfacePoints
open private regular_restriction from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ExceptionalPointConormal
open private topologicalKrullDim_eq_iSup_stalk pointIdeal_support
  fromSpecStalk_flat pointIdeal_fromSpecStalk isIso_stalkMap_of_flat_preimmersion
  isIso_stalkMap_of_restrict from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RegularSurfacePointBlowupGlobalization

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private abbrev structureModule (X : Scheme.{u}) : X.Modules :=
  SheafOfModules.unit X.ringCatSheaf

private def quotientModuleMap {X : Scheme.{u}} (I : X.IdealSheafData) :
    structureModule X ⟶ (Scheme.Modules.pushforward I.subschemeι).obj
      (structureModule I.subscheme) :=
  ⟨{
    app U := by
      let src := (structureModule X).val.obj U
      let dst := ((Scheme.Modules.pushforward I.subschemeι).obj
        (structureModule I.subscheme)).val.obj U
      exact ModuleCat.ofHom (X := src) (Y := dst)
        { toFun := I.subschemeι.app U.unop
          map_add' := map_add _
          map_smul' := fun a b => map_mul (I.subschemeι.app U.unop).hom a b }
    naturality f := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro a
      exact I.subschemeι.c.naturality_apply f a
  }⟩

private theorem mem_idealSections_iff {X : Scheme.{u}} (I : X.IdealSheafData)
    (U : X.Opens) (a : Γ(X, U)) :
    a ∈ idealSections I U ↔ I.subschemeι.app U a = 0 := by
  have h := (structureMap_kernel I.subschemeι U).trans <|
    congrArg (idealSections · U) I.ker_subschemeι
  exact ⟨fun ha => h.ge ha, fun ha => h.le ha⟩

private def idealModuleKernel {X : Scheme.{u}} (I : X.IdealSheafData) (h : IdealSheafCondition I) :
    idealModule I h ≅ kernel (quotientModuleMap I) := by
  let ι : idealModule I h ⟶ structureModule X := ⟨(idealPresheaf I).ι⟩
  have hι : ι ≫ quotientModuleMap I = 0 := by
    ext U s
    exact (mem_idealSections_iff I U s.val).mp s.property
  let K := KernelFork.ofι ι hι
  have hk : IsLimit K := by
    refine CategoryTheory.Limits.isLimitAux K (fun s => ?_) (fun s => ?_)
      (fun s g hg => ?_)
    ·
      let g : s.pt ⟶ structureModule X := s.ι
      refine ⟨{
        app U := ModuleCat.ofHom
          { toFun := fun a => ⟨g.val.app U a, ?_⟩
            map_add' := fun a b => Subtype.ext (map_add (g.val.app U).hom a b)
            map_smul' := fun a b => Subtype.ext (map_smul (g.val.app U).hom a b) }
        naturality f := by
          apply ModuleCat.hom_ext
          apply LinearMap.ext
          intro a
          apply Subtype.ext
          exact PresheafOfModules.naturality_apply g.val f a
      }⟩
      apply (mem_idealSections_iff I U.unop _).mpr
      exact congrArg (fun k : s.pt ⟶ _ => k.val.app U a) s.condition
    · ext U a
      rfl
    · ext U a
      apply Subtype.ext
      exact congrArg (fun k : s.pt ⟶ structureModule X => k.app U a) hg
  exact hk.conePointUniqueUpToIso (limit.isLimit (parallelPair (quotientModuleMap I) 0))

theorem coherentIdeal_iff_finite_affine_generators : CoherentIdealStatement.{u} := by
  intro X _ I
  constructor
  · rintro ⟨h, hcoh⟩ U
    have hsections := (SchemeFoundations.CoherentModules.coherent_iff_finite_affine_sections
      X (idealModule I h)).mp hcoh U.1 U.2
    have hfinite := hsections.2
    change Module.Finite Γ(X, U.1) (idealSections I U.1) at hfinite
    rw [SchemeFoundations.ClosedSubschemes.ideal_sections_on_affine I U] at hfinite
    obtain ⟨s, hs⟩ := Module.Finite.iff_fg.mp hfinite
    exact ⟨s, hs.symm⟩
  · intro _
    let h := SchemeFoundations.ExceptionalPointConormal.idealPresheaf_isSheaf I
    let : IsLocallyNoetherian I.subscheme := LocallyOfFiniteType.isLocallyNoetherian I.subschemeι
    have hX := SchemeFoundations.CoherentModules.coherent_structure_sheaf X
    have hQ := SchemeFoundations.CoherentModules.closed_pushforward_coherent I.subschemeι
      (structureModule I.subscheme)
      (SchemeFoundations.CoherentModules.coherent_structure_sheaf I.subscheme)
    have hK := (SchemeFoundations.CoherentModules.coherent_kernel_cokernel
      (quotientModuleMap I) hX hQ).1
    exact ⟨h, coherent_of_iso (idealModuleKernel I h).symm hK⟩

theorem idealStalk_eq_map {X : Scheme.{u}} (I : X.IdealSheafData)
    (U : X.affineOpens) {x : X} (hx : x ∈ U.1) :
    idealStalk I x = (I.ideal U).map (X.presheaf.germ U.1 x hx).hom := by
  refine le_antisymm (iSup_le fun V => ?_) (le_iSup (fun V : {V : X.affineOpens // x ∈ V.1} =>
    (I.ideal V.1).map (X.presheaf.germ V.1.1 x V.2).hom) ⟨U, hx⟩)
  have hmem : x ∈ U.1 ⊓ V.1.1 := ⟨hx, V.2⟩
  obtain ⟨W, hW, hxW, hWV⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens hmem
  let W' : X.affineOpens := ⟨W, hW⟩
  have hWVU : W' ≤ U := hWV.trans inf_le_left
  have hWVV : W' ≤ V.1 := hWV.trans inf_le_right
  have heq (T : X.affineOpens) (hxT : x ∈ T.1) (hWT : W' ≤ T) :
      (I.ideal T).map (X.presheaf.germ T.1 x hxT).hom =
        (I.ideal W').map (X.presheaf.germ W x hxW).hom := by
    rw [← I.map_ideal hWT, Ideal.map_map]
    congr 1
    exact congrArg CommRingCat.Hom.hom (X.presheaf.germ_res (homOfLE hWT) x hxW).symm
  rw [heq V.1 V.2 hWVV, heq U hx hWVU]

section DivisorialFactor

variable {R : Type u} [CommRing R]

private def doubleColon (I : Ideal R) (a : R) : Ideal R :=
  (Ideal.span {a}).colon ((Ideal.span {a}).colon (I : Set R) : Set R)

private theorem le_doubleColon (I : Ideal R) (a : R) : I ≤ doubleColon I a := by
  intro x hx
  exact Submodule.mem_colon.mpr fun y hy => by
    rw [smul_eq_mul, mul_comm]
    exact Submodule.mem_colon.mp hy x hx

private theorem doubleColon_eq_of_regular {I : Ideal R} {a b : R}
    (ha : a ∈ I) (hb : b ∈ I)
    (hregA : a ∈ nonZeroDivisors R) (hregB : b ∈ nonZeroDivisors R) :
    doubleColon I a = doubleColon I b := by
  suffices step : ∀ {a b : R}, a ∈ I → a ∈ nonZeroDivisors R →
      b ∈ nonZeroDivisors R → doubleColon I a ≤ doubleColon I b by
    exact le_antisymm (step ha hregA hregB) (step hb hregB hregA)
  intro a b ha ha' hb' r hr
  apply Submodule.mem_colon.mpr
  intro x hx
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp (Submodule.mem_colon.mp hx a ha)
  have hy' : y ∈ (Ideal.span {a}).colon (I : Set R) := by
    apply Submodule.mem_colon.mpr
    intro t ht
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp (Submodule.mem_colon.mp hx t ht)
    apply Ideal.mem_span_singleton.mpr
    refine ⟨z, (mul_cancel_left_mem_nonZeroDivisors hb').mp ?_⟩
    change b * (y * t) = b * (a * z)
    change x * a = b * y at hy
    change x * t = b * z at hz
    calc
      b * (y * t) = (b * y) * t := by ring
      _ = (x * a) * t := by rw [hy]
      _ = a * (x * t) := by ring
      _ = b * (a * z) := by rw [hz]; ring
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp (Submodule.mem_colon.mp hr y hy')
  apply Ideal.mem_span_singleton.mpr
  refine ⟨w, (mul_cancel_left_mem_nonZeroDivisors ha').mp ?_⟩
  change r * y = a * w at hw
  change x * a = b * y at hy
  change a * (r * x) = a * (b * w)
  calc
    a * (r * x) = r * (x * a) := by ring
    _ = r * (b * y) := by rw [hy]
    _ = b * (r * y) := by ring
    _ = a * (b * w) := by rw [hw]; ring

private theorem doubleColon_eq_span_gcd [IsDomain R] [NormalizedGCDMonoid R]
    (s : Finset R) {a : R} (ha : a ∈ Ideal.span (s : Set R)) (ha0 : a ≠ 0) :
    doubleColon (Ideal.span (s : Set R)) a = Ideal.span {s.gcd id} := by
  classical
  let g := s.gcd id
  have hI : Ideal.span (s : Set R) ≤ Ideal.span {g} :=
    Ideal.span_le.mpr fun t ht => Ideal.mem_span_singleton.mpr (s.gcd_dvd ht)
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (hI ha)
  have hg0 : g ≠ 0 := fun h => ha0 (by simp [hc, h])
  have hc0 : c ≠ 0 := fun h => ha0 (by simp [hc, h])
  have hinner : (Ideal.span {a}).colon (Ideal.span (s : Set R) : Set R) =
      Ideal.span {c} := by
    rw [Ideal.colon_span]
    ext x
    rw [Submodule.mem_colon, Ideal.mem_span_singleton]
    simp only [Finset.mem_coe, smul_eq_mul, Ideal.mem_span_singleton]
    have hxg : (∀ t ∈ s, a ∣ x * t) ↔ a ∣ x * g := by
      simpa only [id] using (Finset.dvd_gcd_iff (s := s) (f := fun t => x * t)).symm.trans
        ((s.gcd_mul_left' (f := id) x).dvd_iff_dvd_right)
    rw [hxg, hc, mul_comm x g, mul_dvd_mul_iff_left hg0]
  unfold doubleColon
  rw [hinner]
  ext x
  rw [Ideal.mem_colon_span_singleton, Ideal.mem_span_singleton, Ideal.mem_span_singleton,
    hc, mul_dvd_mul_iff_right hc0]

end DivisorialFactor

private theorem ideal_has_regular_section {X : Scheme.{u}} [IsIntegral X]
    (I : X.IdealSheafData) (hI : I ≠ ⊥) (U : X.affineOpens) :
    ∃ a : Γ(X, U), a ∈ I.ideal U ∧ a ∈ nonZeroDivisors Γ(X, U) := by
  classical
  by_cases hU : (U.1 : Set X).Nonempty
  · have : Nonempty U.1 := hU.to_subtype
    have hne : I.ideal U ≠ ⊥ := by
      intro h
      have hsub : (U.1 : Set X) ⊆ I.support := by
        intro x hx
        change x ∈ I.support
        rw [I.mem_support_iff_of_mem hx, h]
        simp [Scheme.mem_zeroLocus_iff]
      have hdense := U.1.isOpen.dense hU
      have htop : (I.support : Set X) = Set.univ :=
        Set.eq_univ_of_univ_subset (hdense.closure_eq ▸ closure_minimal hsub I.support.isClosed)
      exact hI (Scheme.IdealSheafData.support_eq_top_iff.mp (SetLike.ext' htop))
    obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    exact ⟨a, ha, mem_nonZeroDivisors_iff_ne_zero.mpr ha0⟩
  · have he : U.1 = ⊥ := SetLike.ext' (Set.not_nonempty_iff_eq_empty.mp hU)
    have : Subsingleton Γ(X, U.1) := by rw [he]; infer_instance
    exact ⟨1, (Subsingleton.elim 0 1 : (0 : Γ(X, U.1)) = 1) ▸ (I.ideal U).zero_mem, one_mem _⟩

private theorem map_doubleColon_of_noetherian {R S : Type u} [CommRing R] [CommRing S]
    [Algebra R S] (M : Submonoid R) [IsLocalization M S] [IsNoetherianRing R]
    (I : Ideal R) (a : R) :
    (doubleColon I a).map (algebraMap R S) =
      doubleColon (I.map (algebraMap R S)) (algebraMap R S a) := by
  unfold doubleColon
  rw [map_colon_of_fg M _ _ (IsNoetherian.noetherian _),
    map_colon_of_fg M _ _ (IsNoetherian.noetherian _), Ideal.map_span, Set.image_singleton]

/-- The divisorial hull is the double ideal quotient with respect to a regular
section of the ideal. Changing that section leaves the double quotient unchanged. -/
private def divisorialHull {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
    (I : X.IdealSheafData) (hI : I ≠ ⊥) : X.IdealSheafData where
  ideal U := doubleColon (I.ideal U) (Classical.choose (ideal_has_regular_section I hI U))
  map_ideal_basicOpen U f := by
    let V := X.affineBasicOpen f
    let a := Classical.choose (ideal_has_regular_section I hI U)
    let b := Classical.choose (ideal_has_regular_section I hI V)
    have ha := Classical.choose_spec (ideal_has_regular_section I hI U)
    have hb := Classical.choose_spec (ideal_has_regular_section I hI V)
    let ψ := (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom
    let : Algebra Γ(X, U) Γ(X, V) := ψ.toAlgebra
    let : IsLocalization.Away f Γ(X, V) := U.2.isLocalization_basicOpen f
    let : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian U
    change (doubleColon (I.ideal U) a).map (algebraMap Γ(X, U) Γ(X, V)) =
      doubleColon (I.ideal V) b
    rw [map_doubleColon_of_noetherian (Submonoid.powers f)]
    change doubleColon ((I.ideal U).map ψ) (ψ a) = _
    rw [I.map_ideal_basicOpen]
    apply doubleColon_eq_of_regular _ hb.1 _ hb.2
    · rw [← I.map_ideal_basicOpen]
      exact Ideal.mem_map_of_mem ψ ha.1
    · exact regular_restriction (X.basicOpen_le f) ha.2

private theorem divisorialHull_stalk {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
    (I : X.IdealSheafData) (hI : I ≠ ⊥) (U : X.affineOpens) {x : X} (hx : x ∈ U.1) :
    ∃ a ∈ idealStalk I x, a ≠ 0 ∧
      idealStalk (divisorialHull I hI) x = doubleColon (idealStalk I x) a := by
  let a := Classical.choose (ideal_has_regular_section I hI U)
  have ha := Classical.choose_spec (ideal_has_regular_section I hI U)
  let ψ := (X.presheaf.germ U.1 x hx).hom
  let : Algebra Γ(X, U) (X.presheaf.stalk x) := ψ.toAlgebra
  let P := (U.2.primeIdealOf ⟨x, hx⟩).asIdeal
  let : IsLocalization.AtPrime (X.presheaf.stalk x) P := U.2.isLocalization_stalk ⟨x, hx⟩
  let : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian U
  let : Nonempty U.1 := ⟨⟨x, hx⟩⟩
  refine ⟨ψ a, ?_, ?_, ?_⟩
  · rw [idealStalk_eq_map I U hx]
    exact Ideal.mem_map_of_mem ψ ha.1
  · exact fun h => (mem_nonZeroDivisors_iff_ne_zero.mp ha.2)
      ((germ_injective_of_isIntegral X x hx) (h.trans (map_zero ψ).symm))
  · rw [idealStalk_eq_map I U hx, idealStalk_eq_map (divisorialHull I hI) U hx]
    exact map_doubleColon_of_noetherian P.primeCompl (I.ideal U) a

private theorem divisorialHull_stalk_principal {X : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] (I : X.IdealSheafData) (hI : I ≠ ⊥)
    (reg : IsRegularScheme X) (dim : topologicalKrullDim X = 2) (x : X) :
    ∃ a : X.presheaf.stalk x, a ≠ 0 ∧
      idealStalk (divisorialHull I hI) x = Ideal.span {a} := by
  classical
  let R := X.presheaf.stalk x
  let : IsRegularLocalRing R := reg x
  have hd : ringKrullDim R ≤ 2 := by
    rw [← dim, topologicalKrullDim_eq_iSup_stalk]
    exact le_iSup (fun y : X => ringKrullDim (X.presheaf.stalk y)) x
  obtain ⟨_, hUFD⟩ := SchemeFoundations.regularLocal_factorial_of_dim_le_two R hd
  let : UniqueFactorizationMonoid R := hUFD
  let : StrongNormalizationMonoid R := UniqueFactorizationMonoid.strongNormalizationMonoid
  let : NormalizedGCDMonoid R := UniqueFactorizationMonoid.toNormalizedGCDMonoid R
  obtain ⟨U, hU, hx, _⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
    (show x ∈ (⊤ : X.Opens) from trivial)
  obtain ⟨a, ha, ha0, h⟩ := divisorialHull_stalk I hI ⟨U, hU⟩ hx
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian (idealStalk I x)
  change Ideal.span (s : Set R) = idealStalk I x at hs
  refine ⟨s.gcd id, ?_, ?_⟩
  · intro hz
    apply ha0
    apply (show a ∈ (⊥ : Ideal R) → a = 0 from id)
    rw [← hs] at ha
    exact (Ideal.span_le.mpr fun b hb => Finset.gcd_eq_zero_iff.mp hz b hb) ha
  · rw [h, ← hs]
    exact doubleColon_eq_span_gcd s (hs.symm ▸ ha) ha0


private theorem isEffectiveCartier_of_stalks {X : Scheme.{u}}
    [IsIntegral X] [IsLocallyNoetherian X] (I : X.IdealSheafData)
    (h : ∀ x : X, ∃ a : X.presheaf.stalk x, a ≠ 0 ∧ idealStalk I x = Ideal.span {a}) :
    IsEffectiveCartier I := by
  classical
  intro x
  obtain ⟨a, ha0, ha⟩ := h x
  obtain ⟨U, hU, hx, _⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
    (show x ∈ (⊤ : X.Opens) from trivial)
  let V : X.affineOpens := ⟨U, hU⟩
  let R := Γ(X, V)
  let S := X.presheaf.stalk x
  let P := (V.2.primeIdealOf ⟨x, hx⟩).asIdeal
  let ψ := (X.presheaf.germ U x hx).hom
  let : Algebra R S := ψ.toAlgebra
  let : IsLocalization.AtPrime S P := V.2.isLocalization_stalk ⟨x, hx⟩
  let : IsNoetherianRing R := IsLocallyNoetherian.component_noetherian V
  have hmap : (I.ideal V).map (algebraMap R S) = Ideal.span {a} :=
    (idealStalk_eq_map I V hx).symm.trans ha
  have ha' : a ∈ (I.ideal V).map (algebraMap R S) := hmap.symm ▸ Ideal.mem_span_singleton_self a
  obtain ⟨⟨⟨b, hb⟩, t⟩, hbt⟩ :=
    (IsLocalization.mem_map_algebraMap_iff P.primeCompl S).mp ha'
  change a * algebraMap R S t = algebraMap R S b at hbt
  have hb0 : b ≠ 0 := by
    intro hz
    rw [hz, map_zero] at hbt
    exact ha0 ((IsLocalization.map_units S t).mul_right_cancel (hbt.trans (zero_mul _).symm))
  have hbspan : (Ideal.span {b}).map (algebraMap R S) = Ideal.span {a} := by
    rw [Ideal.map_span, Set.image_singleton, ← hbt, mul_comm a]
    exact Ideal.span_singleton_mul_left_unit (IsLocalization.map_units S t) a
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian (I.ideal V)
  change Ideal.span (s : Set R) = I.ideal V at hs
  have hh (z : s) : ∃ c : P.primeCompl, (c : R) * z.val ∈ Ideal.span {b} := by
    have hz : z.val ∈ I.ideal V := hs ▸ Ideal.subset_span z.property
    have hm : algebraMap R S z.val ∈ (Ideal.span {b}).map (algebraMap R S) := by
      rw [hbspan, ← hmap]
      exact Ideal.mem_map_of_mem _ hz
    obtain ⟨c, hc, hm⟩ :=
      (IsLocalization.algebraMap_mem_map_algebraMap_iff P.primeCompl S _ _).mp hm
    exact ⟨⟨c, hc⟩, hm⟩
  choose c hc using hh
  let f : R := ((∏ z : s, c z) : P.primeCompl).val
  have hf : f ∉ P := (∏ z : s, c z : P.primeCompl).property
  let W := X.affineBasicOpen f
  let η := (X.presheaf.map (homOfLE (X.affineBasicOpen_le f)).op).hom
  let : Algebra R Γ(X, W) := η.toAlgebra
  let : IsLocalization.Away f Γ(X, W) := V.2.isLocalization_basicOpen f
  have hxW : x ∈ W.1 := by
    have hm : V.2.primeIdealOf ⟨x, hx⟩ ∈ V.2.fromSpec ⁻¹ᵁ X.basicOpen f := by
      rw [V.2.fromSpec_preimage_basicOpen f]
      exact hf
    change V.2.fromSpec (V.2.primeIdealOf ⟨x, hx⟩) ∈ X.basicOpen f at hm
    rwa [V.2.fromSpec_primeIdealOf] at hm
  have hgen : I.ideal W = Ideal.span {η b} := by
    rw [← I.map_ideal_basicOpen, ← hs, Ideal.map_span]
    apply le_antisymm
    · apply Ideal.span_le.mpr
      rintro _ ⟨z, hz, rfl⟩
      let zz : s := ⟨z, hz⟩
      have hdvd : (c zz : R) ∣ f := map_dvd (Submonoid.subtype P.primeCompl)
        (Finset.dvd_prod_of_mem c (Finset.mem_univ zz))
      have hu : IsUnit (η (c zz)) := IsLocalization.Away.isUnit_of_dvd (S := Γ(X, W)) f hdvd
      change η z ∈ Ideal.span {η b}
      apply (Ideal.unit_mul_mem_iff_mem _ hu).mp
      rw [← map_mul, ← Set.image_singleton, ← Ideal.map_span]
      exact Ideal.mem_map_of_mem η (hc zz)
    · apply (Ideal.span_singleton_le_iff_mem _).mpr
      rw [← Ideal.map_span]
      exact Ideal.mem_map_of_mem η (hs.symm ▸ hb)
  let : Nonempty W.1 := ⟨⟨x, hxW⟩⟩
  have hinj : Function.Injective η :=
    map_injective_of_isIntegral X (homOfLE (X.affineBasicOpen_le f))
  exact ⟨W, hxW, η b, mem_nonZeroDivisors_iff_ne_zero.mpr
    (fun hz => hb0 (hinj (hz.trans (map_zero η).symm))), hgen⟩

private theorem idealStalk_quotient {X : Scheme.{u}} [IsLocallyNoetherian X]
    (I D : X.IdealSheafData) (x : X) :
    idealStalk (SchemeFoundations.BlowingUpRegularSurfacePoints.idealQuotient I D) x =
      (idealStalk I x).colon (idealStalk D x : Set (X.presheaf.stalk x)) := by
  obtain ⟨U, hU, hx, _⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
    (show x ∈ (⊤ : X.Opens) from trivial)
  let V : X.affineOpens := ⟨U, hU⟩
  let : Algebra Γ(X, V) (X.presheaf.stalk x) := (X.presheaf.germ U x hx).hom.toAlgebra
  let P := (V.2.primeIdealOf ⟨x, hx⟩).asIdeal
  let : IsLocalization.AtPrime (X.presheaf.stalk x) P := V.2.isLocalization_stalk ⟨x, hx⟩
  let : IsNoetherianRing Γ(X, V) := IsLocallyNoetherian.component_noetherian V
  rw [idealStalk_eq_map _ V hx, idealStalk_eq_map I V hx, idealStalk_eq_map D V hx]
  exact map_colon_of_fg P.primeCompl _ _ (IsNoetherian.noetherian _)

private theorem mem_support_iff_stalk {X : Scheme.{u}} (I : X.IdealSheafData) (x : X) :
    x ∈ I.support ↔ idealStalk I x ≠ ⊤ := by
  obtain ⟨U, hU, hx, _⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
    (show x ∈ (⊤ : X.Opens) from trivial)
  let V : X.affineOpens := ⟨U, hU⟩
  let : Algebra Γ(X, V) (X.presheaf.stalk x) := (X.presheaf.germ U x hx).hom.toAlgebra
  let P := (V.2.primeIdealOf ⟨x, hx⟩).asIdeal
  let : IsLocalization.AtPrime (X.presheaf.stalk x) P := V.2.isLocalization_stalk ⟨x, hx⟩
  rw [I.mem_support_iff_of_mem (U := V) hx, idealStalk_eq_map I V hx]
  have he : x ∈ X.zeroLocus (I.ideal V : Set Γ(X, V)) ↔ I.ideal V ≤ P := by
    have heq := Set.ext_iff.mp (V.2.fromSpec_preimage_zeroLocus (I.ideal V : Set Γ(X, V)))
      (V.2.primeIdealOf ⟨x, hx⟩)
    change V.2.fromSpec (V.2.primeIdealOf ⟨x, hx⟩) ∈ X.zeroLocus _ ↔ _ at heq
    rw [V.2.fromSpec_primeIdealOf] at heq
    exact heq
  rw [he]
  constructor
  · intro hle
    exact ne_top_of_le_ne_top (maximalIdeal.isMaximal _).ne_top <|
      (Ideal.map_mono hle).trans_eq (IsLocalization.AtPrime.map_eq_maximalIdeal P _)
  · intro hm
    by_contra hn
    exact hm (IsLocalization.AtPrime.map_eq_top_of_not_le _ hn)

private theorem doubleColon_principal {R : Type u} [CommRing R] {a : R} :
    doubleColon (Ideal.span {a}) a = Ideal.span {a} := by
  refine le_antisymm ?_ (le_doubleColon _ _)
  unfold doubleColon
  have h : (Ideal.span {a} : Ideal R).colon (Ideal.span {a} : Ideal R) = ⊤ :=
    (Submodule.colon_eq_top_iff_subset _).mpr (fun _ ha => ha)
  rw [h]
  intro b hb
  have he := Submodule.mem_colon.mp hb (1 : R) (show (1 : R) ∈ (⊤ : Ideal R) by trivial)
  simpa using he

private theorem isClosed_of_stalk_dimension_two {X : Scheme.{u}}
    (dim : topologicalKrullDim X = 2) {x : X}
    (hx : ringKrullDim (X.presheaf.stalk x) = 2) :
    IsClosed ({x} : Set X) := by
  let := specializationOrder X
  have hbound (y : X) : ringKrullDim (X.presheaf.stalk y) ≤ 2 := by
    rw [← dim, topologicalKrullDim_eq_iSup_stalk]
    exact le_iSup (fun z : X => ringKrullDim (X.presheaf.stalk z)) y
  apply closure_subset_iff_isClosed.mp
  intro y hy
  have hxy' := specializes_iff_mem_closure.mpr hy
  by_contra hn
  have hxy : y < x := lt_of_le_of_ne hxy' (fun h => hn (Set.mem_singleton_iff.mpr h))
  have hgt := Order.coheight_add_one_le hxy
  have hc : Order.coheight x = 2 := by
    rw [ringKrullDim_stalk_eq_coheight] at hx
    exact WithBot.coe_eq_coe.mp hx
  have hle : Order.coheight y ≤ 2 := by
    have h := hbound y
    rw [ringKrullDim_stalk_eq_coheight] at h
    exact WithBot.coe_le_coe.mp h
  rw [hc] at hgt
  exact (by norm_num : ¬ (2 + 1 : ℕ∞) ≤ 2) (hgt.trans hle)

private def HasPointSupport {X : Scheme.{u}} (J : X.IdealSheafData) : Prop :=
  ∀ x ∈ J.support, IsClosed ({x} : Set X) ∧ ringKrullDim (X.presheaf.stalk x) = 2

/-- The divisorial hull is Cartier and leaves a residual ideal supported
exactly at the points where the original ideal fails to be invertible. -/
private theorem divisorialFactor {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X]
    (reg : IsRegularScheme X) (dim : topologicalKrullDim X = 2)
    (I : X.IdealSheafData) (hI : I ≠ ⊥) :
    ∃ D J : X.IdealSheafData, IsEffectiveCartier D ∧ D * J = I ∧
      (J.support : Set X) = noninvertibilityLocus I ∧ HasPointSupport J := by
  classical
  let D := divisorialHull I hI
  let J := SchemeFoundations.BlowingUpRegularSurfacePoints.idealQuotient I D
  have hDₓ (x : X) : ∃ a : X.presheaf.stalk x, a ≠ 0 ∧ idealStalk D x = Ideal.span {a} :=
    divisorialHull_stalk_principal I hI reg dim x
  have hD := isEffectiveCartier_of_stalks D hDₓ
  have hle : I ≤ D := fun U => le_doubleColon (I.ideal U) _
  have hmul : D * J = I :=
    SchemeFoundations.BlowingUpRegularSurfacePoints.idealQuotient_mul_eq hle hD
  have heq (x : X) :
      idealStalk J x = ⊤ ↔
        ∃ a : X.presheaf.stalk x, a ∈ nonZeroDivisors (X.presheaf.stalk x) ∧
          idealStalk I x = Ideal.span {a} := by
    let R := X.presheaf.stalk x
    let : IsRegularLocalRing R := reg x
    have hle' : idealStalk I x ≤ idealStalk D x :=
      iSup_mono fun U => Ideal.map_mono (hle U.1)
    rw [idealStalk_quotient I D x, Submodule.colon_eq_top_iff_subset]
    constructor
    · intro h
      obtain ⟨a, ha0, ha⟩ := hDₓ x
      exact ⟨a, mem_nonZeroDivisors_iff_ne_zero.mpr ha0, (hle'.antisymm h).trans ha⟩
    · rintro ⟨b, hb0, hb⟩
      obtain ⟨U, hU, hx, _⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
        (show x ∈ (⊤ : X.Opens) from trivial)
      obtain ⟨a, ha, ha0, h⟩ := divisorialHull_stalk I hI ⟨U, hU⟩ hx
      have hb' : b ∈ idealStalk I x := hb.symm ▸ Ideal.mem_span_singleton_self b
      change idealStalk D x ≤ idealStalk I x
      rw [h, doubleColon_eq_of_regular ha hb' (mem_nonZeroDivisors_iff_ne_zero.mpr ha0) hb0,
        hb, doubleColon_principal]
  refine ⟨D, J, hD, hmul, ?_, ?_⟩
  · ext x
    change x ∈ J.support ↔ ¬ _
    rw [mem_support_iff_stalk J x]
    exact not_congr (heq x)
  · intro x hx
    have hnon := (mem_support_iff_stalk J x).mp hx
    let R := X.presheaf.stalk x
    let : IsRegularLocalRing R := reg x
    have hDdim : ringKrullDim R ≤ 2 := by
      rw [← dim, topologicalKrullDim_eq_iSup_stalk]
      exact le_iSup (fun z : X => ringKrullDim (X.presheaf.stalk z)) x
    have hnot (hprincipal : (idealStalk I x).IsPrincipal) : False := by
      let : (idealStalk I x).IsPrincipal := hprincipal
      obtain ⟨b, hb⟩ := Submodule.IsPrincipal.principal (idealStalk I x)
      obtain ⟨U, hU, hxU, _⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
        (show x ∈ (⊤ : X.Opens) from trivial)
      obtain ⟨a, ha, ha0, _⟩ := divisorialHull_stalk I hI ⟨U, hU⟩ hxU
      change idealStalk I x = Ideal.span {b} at hb
      have hb0 : b ≠ 0 := by
        intro he
        rw [hb, he, Ideal.span_singleton_zero] at ha
        exact ha0 ha
      exact hnon ((heq x).mpr ⟨b, mem_nonZeroDivisors_iff_ne_zero.mpr hb0, hb⟩)
    have hd : ringKrullDim R = 2 := by
      rcases eq_or_lt_of_le hDdim with he | hl
      · exact he
      · obtain he | he : ringKrullDim R = 0 ∨ ringKrullDim R = 1 := by
          have hn := ringKrullDim_nonneg_of_nontrivial (R := R)
          cases hh : ringKrullDim R with
          | bot => rw [hh] at hn; simp at hn
          | coe v =>
            cases v with
            | top => rw [hh] at hl; simp at hl
            | coe n =>
              rw [hh] at hl
              have hlt : n < 2 := ENat.natCast_lt_natCast.mp (WithBot.coe_lt_coe.mp hl)
              interval_cases n <;> simp
        · let : Field R := (AdvCommAlg.Normality.regularLocal_dimension_zero_isField R he).toField
          exact (hnot inferInstance).elim
        · obtain ⟨_, h⟩ := AdvCommAlg.Normality.regularLocal_dimension_one_isDVR R he
          let : IsDiscreteValuationRing R := h
          exact (hnot inferInstance).elim
    exact ⟨isClosed_of_stalk_dimension_two dim hd, hd⟩

theorem idealStalk_image {X Y : Scheme.{u}} (I : X.IdealSheafData) (f : Y ⟶ X) (y : Y) :
    idealStalk (imageIdeal I f) y = (idealStalk I (f y)).map (f.stalkMap y).hom := by
  obtain ⟨U, hU, hyU, _⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
    (show f y ∈ (⊤ : X.Opens) from trivial)
  obtain ⟨V, hV, hyV, hVU⟩ := Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens
    (show y ∈ f ⁻¹ᵁ U from hyU)
  rw [idealStalk_eq_map _ ⟨U, hU⟩ hyU, idealStalk_eq_map _ ⟨V, hV⟩ hyV,
    SchemeFoundations.BlowupOfIdeal.imageIdealSections I f ⟨U, hU⟩ ⟨V, hV⟩ hVU,
    Ideal.map_map, Ideal.map_map]
  congr 1
  rw [← CommRingCat.hom_comp, ← CommRingCat.hom_comp,
    f.germ_stalkMap U y hyU, Scheme.Hom.appLE, Category.assoc,
    Y.presheaf.germ_res (homOfLE hVU) y hyV]

theorem imageIdeal_mul {X Y : Scheme.{u}} (I J : X.IdealSheafData) (f : Y ⟶ X) :
    imageIdeal (I * J) f = imageIdeal I f * imageIdeal J f := by
  classical
  have hchart (y : Y) : ∃ V : Y.affineOpens, y ∈ V.1 ∧
      ∃ U : X.affineOpens, V.1 ≤ f ⁻¹ᵁ U.1 := by
    obtain ⟨U, hU, hy, _⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
      (show f y ∈ (⊤ : X.Opens) from trivial)
    obtain ⟨V, hV, hyV, hVU⟩ := Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens
      (show y ∈ f ⁻¹ᵁ U from hy)
    exact ⟨⟨V, hV⟩, hyV, ⟨U, hU⟩, hVU⟩
  choose V hyV U hVU using hchart
  apply Scheme.IdealSheafData.ext_of_iSup_eq_top V
  · exact eq_top_iff.mpr fun y _ => Opens.mem_iSup.mpr ⟨y, hyV y⟩
  · intro y
    change (imageIdeal (I * J) f).ideal (V y) =
      (imageIdeal I f).ideal (V y) * (imageIdeal J f).ideal (V y)
    rw [SchemeFoundations.BlowupOfIdeal.imageIdealSections (I * J) f _ _ (hVU y),
      SchemeFoundations.BlowupOfIdeal.imageIdealSections I f _ _ (hVU y),
      SchemeFoundations.BlowupOfIdeal.imageIdealSections J f _ _ (hVU y)]
    exact Ideal.map_mul _ _ _

private theorem isEffectiveCartier_mul {X : Scheme.{u}}
    {I J : X.IdealSheafData} (hI : IsEffectiveCartier I) (hJ : IsEffectiveCartier J) :
    IsEffectiveCartier (I * J) := by
  intro x
  obtain ⟨U, hxU, a, ha, hU⟩ := hI x
  obtain ⟨V, hxV, b, hb, hV⟩ := hJ x
  obtain ⟨W, hW, hxW, h⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
    (show x ∈ U.1 ⊓ V.1 from ⟨hxU, hxV⟩)
  let hWU : (⟨W, hW⟩ : X.affineOpens) ≤ U := h.trans inf_le_left
  let hWV : (⟨W, hW⟩ : X.affineOpens) ≤ V := h.trans inf_le_right
  let a' := X.presheaf.map (homOfLE hWU).op a
  let b' := X.presheaf.map (homOfLE hWV).op b
  refine ⟨⟨W, hW⟩, hxW, a' * b',
    mul_mem (regular_restriction hWU ha) (regular_restriction hWV hb), ?_⟩
  change I.ideal ⟨W, hW⟩ * J.ideal ⟨W, hW⟩ = _
  rw [← I.map_ideal hWU, ← J.map_ideal hWV, hU, hV,
    Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton,
    Ideal.span_singleton_mul_span_singleton]

private theorem isEffectiveCartier_image {X Y : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] [IsNoetherian Y]
    (f : Y ⟶ X) [IsDominant f] (I : X.IdealSheafData)
    (hI : IsEffectiveCartier I) : IsEffectiveCartier (imageIdeal I f) := by
  have : IsSchemeTheoreticallyDominant f := IsSchemeTheoreticallyDominant.of_isDominant f
  intro y
  obtain ⟨U, hyU, a, ha, hU⟩ := hI (f y)
  obtain ⟨V, hV, hyV, hVU⟩ := Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens
    (show y ∈ f ⁻¹ᵁ U.1 from hyU)
  let ψ := (f.appLE U.1 V hVU).hom
  let : Nonempty U.1 := ⟨⟨f y, hyU⟩⟩
  let : Nonempty V := ⟨⟨y, hyV⟩⟩
  have hψ : Function.Injective ψ :=
    (map_injective_of_isIntegral Y (homOfLE hVU)).comp (f.app_injective U.1)
  refine ⟨⟨V, hV⟩, hyV, ψ a, mem_nonZeroDivisors_iff_ne_zero.mpr ?_, ?_⟩
  · exact fun he => (mem_nonZeroDivisors_iff_ne_zero.mp ha) (hψ (he.trans (map_zero ψ).symm))
  · rw [SchemeFoundations.BlowupOfIdeal.imageIdealSections I f U ⟨V, hV⟩ hVU, hU,
      Ideal.map_span, Set.image_singleton]

private theorem pointBlowup_dominant {X : Scheme.{u}} [IsIntegral X]
    {p : X} (hp : IsClosed ({p} : Set X)) (hd : ringKrullDim (X.presheaf.stalk p) = 2) :
    IsDominant (blowup X (pointIdeal X p)).hom := by
  let P := pointIdeal X p
  let π := (blowup X P).hom
  let U := P.support.compl
  have hη : genericPoint X ∈ U := by
    change genericPoint X ∉ (P.support : Set X)
    rw [pointIdeal_support hp]
    intro h
    have hc : Order.coheight p = 0 := by
      rw [show p = (⊤ : X) from (Set.mem_singleton_iff.mp h).symm, Order.coheight_top]
    have hd' := ringKrullDim_stalk_eq_coheight p
    rw [hd, hc] at hd'
    norm_num at hd'
  have : IsIso (π ∣_ U) := SchemeFoundations.BlowupUniversalProperty.offCenter X P
  let y : U := ⟨genericPoint X, hη⟩
  let z : π ⁻¹ᵁ U := inv (π ∣_ U) y
  have hz : π z.val = genericPoint X := by
    have hy : (π ∣_ U) z = y := by
      change ((inv (π ∣_ U)) ≫ (π ∣_ U)) y = _
      simp
    change ((π ⁻¹ᵁ U).ι ≫ π) z = _
    rw [← morphismRestrict_ι, Scheme.Hom.comp_apply, hy]
    rfl
  refine ⟨?_⟩
  rw [DenseRange, dense_iff_closure_eq]
  apply Set.eq_univ_of_univ_subset
  rw [← (genericPoint_spec X).def]
  exact closure_mono (Set.singleton_subset_iff.mpr ⟨z.val, hz⟩)

private theorem finite_of_hasPointSupport {X : Scheme.{u}} [IsNoetherian X]
    (J : X.IdealSheafData) (hJ : HasPointSupport J) : Finite J.subscheme := by
  have hfin : (J.support : Set X).Finite := by
    obtain ⟨S, hS, hc, hi, heq⟩ :=
      NoetherianSpace.exists_finite_set_isClosed_irreducible J.support.isClosed
    rw [heq]
    apply hS.sUnion
    intro T hT
    let p := (hi T hT).genericPoint
    have hp : IsGenericPoint p T := (hi T hT).isGenericPoint_genericPoint (hc T hT)
    have hpS : p ∈ J.support := by
      change p ∈ (J.support : Set X)
      rw [heq]
      exact ⟨T, hT, hp.mem⟩
    rw [← hp.def, (hJ p hpS).1.closure_eq]
    exact Set.finite_singleton _
  exact hfin

private theorem imageIdeal_fromSpecStalk {X : Scheme.{u}} (I : X.IdealSheafData) (p : X) :
    imageIdeal I (X.fromSpecStalk p) =
      affineIdeal (X.presheaf.stalk p) (idealStalk I p) := by
  obtain ⟨U, hU, hp, _⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
    (show p ∈ (⊤ : X.Opens) from trivial)
  let V : X.affineOpens := ⟨U, hU⟩
  let R := X.presheaf.stalk p
  let Y := Spec R
  let W : Y.affineOpens := ⟨⊤, isAffineOpen_top _⟩
  have hpre : (X.fromSpecStalk p) ⁻¹ᵁ U = ⊤ := by
    rw [← hU.fromSpecStalk_eq_fromSpecStalk hp, IsAffineOpen.fromSpecStalk,
      Scheme.Hom.comp_preimage]
    have h : hU.fromSpec ⁻¹ᵁ U = ⊤ := by
      simpa only [hU.opensRange_fromSpec] using hU.fromSpec.preimage_opensRange
    rw [h, Scheme.Hom.preimage_top]
  have hWV : W.1 ≤ (X.fromSpecStalk p) ⁻¹ᵁ V.1 := by rw [hpre]
  apply Scheme.IdealSheafData.ext_of_isAffine
  change (imageIdeal I (X.fromSpecStalk p)).ideal W = _
  rw [SchemeFoundations.BlowupOfIdeal.imageIdealSections _ _ V W hWV, idealStalk_eq_map I V hp]
  have happ : (X.fromSpecStalk p).appLE U W.1 hWV =
      X.presheaf.germ U p hp ≫ (Scheme.ΓSpecIso R).inv := by
    have e : homOfLE hWV ≫ homOfLE le_top = 𝟙 (⊤ : Y.Opens) := Subsingleton.elim _ _
    rw [Scheme.Hom.appLE, Scheme.fromSpecStalk_app hp, Category.assoc, Category.assoc,
      ← Y.presheaf.map_comp, ← op_comp, e, op_id, CategoryTheory.Functor.map_id, Category.comp_id]
  rw [happ, CommRingCat.hom_comp, ← Ideal.map_map]
  simp only [affineIdeal, Scheme.IdealSheafData.ofIdealTop_ideal]
  rw [show homOfLE (le_top (a := (⊤ : Y.Opens))) = 𝟙 _ from rfl, op_id,
    CategoryTheory.Functor.map_id, CommRingCat.hom_id, Ideal.map_id]

private theorem radical_stalk_eq_maximalIdeal {X : Scheme.{u}} (J : X.IdealSheafData)
    (hc : ∀ x ∈ J.support, IsClosed ({x} : Set X)) {p : X} (hp : p ∈ J.support) :
    (idealStalk J p).radical = maximalIdeal (X.presheaf.stalk p) := by
  let R := X.presheaf.stalk p
  let f := X.fromSpecStalk p
  have hclosedp : f (closedPoint R) = p := Scheme.fromSpecStalk_closedPoint
  have hZ : PrimeSpectrum.zeroLocus (idealStalk J p : Set R) = {closedPoint R} := by
    rw [← affineIdeal_support]
    change ((affineIdeal R (idealStalk J p)).support : Set (Spec R)) = _
    rw [← imageIdeal_fromSpecStalk J p]
    change (((J.comap f).support : Set (Spec R))) = _
    rw [Scheme.IdealSheafData.support_comap, Closeds.coe_preimage]
    ext z
    constructor
    · intro hz
      have hx : f z ∈ J.support := hz
      have hspec : f z ⤳ p :=
        ((specializes_closedPoint z).map f.continuous).trans (specializes_of_eq hclosedp)
      have he : f z = p := Set.mem_singleton_iff.mp
        (show p ∈ ({f z} : Set X) from hspec.mem_closed (hc (f z) hx) (by simp)) |>.symm
      have hinj := f.isEmbedding.injective
      exact Set.mem_singleton_iff.mpr (hinj (he.trans hclosedp.symm))
    · rintro hz
      obtain rfl := Set.mem_singleton_iff.mp hz
      change f (closedPoint R) ∈ J.support
      rwa [hclosedp]
  have h := congrArg PrimeSpectrum.vanishingIdeal hZ
  rwa [PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical, PrimeSpectrum.vanishingIdeal_singleton] at h

private theorem idealStalk_le_iff {X : Scheme.{u}} (I J : X.IdealSheafData) :
    I ≤ J ↔ ∀ x : X, idealStalk I x ≤ idealStalk J x := by
  constructor
  · exact fun h x => iSup_mono fun U => Ideal.map_mono (h U.1)
  · intro h U a ha
    apply U.2.mem_ideal_iff.mpr
    intro x hx
    rw [← idealStalk_eq_map J U hx]
    apply h x
    rw [idealStalk_eq_map I U hx]
    exact Ideal.mem_map_of_mem _ ha

private theorem idealStalk_pow {X : Scheme.{u}} (I : X.IdealSheafData) (x : X) (d : ℕ) :
    idealStalk (I ^ d) x = idealStalk I x ^ d := by
  obtain ⟨U, hU, hx, _⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
    (show x ∈ (⊤ : X.Opens) from trivial)
  rw [idealStalk_eq_map _ ⟨U, hU⟩ hx, idealStalk_eq_map I ⟨U, hU⟩ hx]
  exact Ideal.map_pow _ _ _

private theorem map_colon_of_ringEquiv {R S : Type u} [CommRing R] [CommRing S]
    (e : R ≃+* S) (I J : Ideal R) :
    (I.colon (J : Set R)).map e.toRingHom =
      (I.map e.toRingHom).colon (J.map e.toRingHom : Set S) := by
  ext z
  obtain ⟨z, rfl⟩ := e.surjective z
  rw [Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective]
  constructor
  · rintro ⟨a, ha, hza⟩
    have haz : a = z := e.injective hza
    subst a
    apply Submodule.mem_colon.mpr
    intro b hb
    change b ∈ J.map e.toRingHom at hb
    obtain ⟨b', hb', rfl⟩ := (Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective).mp hb
    change e z * e b' ∈ I.map e.toRingHom
    rw [← map_mul]
    exact Ideal.mem_map_of_mem e.toRingHom (Submodule.mem_colon.mp ha b' hb')
  · intro h
    refine ⟨z, Submodule.mem_colon.mpr ?_, rfl⟩
    intro b hb
    have hh := Submodule.mem_colon.mp h (e b) (Ideal.mem_map_of_mem e.toRingHom hb)
    change e z * e b ∈ I.map e.toRingHom at hh
    rw [← map_mul] at hh
    obtain ⟨w, hw, he⟩ := (Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective).mp hh
    change z * b ∈ I
    exact e.injective he ▸ hw

open Specs.SchemeFoundations.BlowingUpRegularSurfacePoints
  (Z π center exceptionalIdeal extendedIdeal weakTransform HasOrder)
open SchemeFoundations.BlowingUpRegularSurfacePoints (weakTransform_eq_idealQuotient idealQuotient)
open SchemeFoundations.BlowupUniversalProperty (offCenter flatBaseChange exceptionalCartier)
open private effectiveCartier_pow from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.BlowingUpRegularSurfacePoints
open private exception_maps_to_closed from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.PointBlowupColengthDescent

private theorem pointBlowup_localization {X : Scheme.{u}} {p : X}
    (hp : IsClosed ({p} : Set X)) :
    ∃ g : Z (X.presheaf.stalk p) ⟶ (blowup X (pointIdeal X p)).left,
      IsPullback g (π (X.presheaf.stalk p)) (blowup X (pointIdeal X p)).hom
        (X.fromSpecStalk p) := by
  have : Flat (X.fromSpecStalk p) := fromSpecStalk_flat X p
  have h : ∃ g : (blowup (Spec (X.presheaf.stalk p))
        (imageIdeal (pointIdeal X p) (X.fromSpecStalk p))).left ⟶ (blowup X (pointIdeal X p)).left,
      IsPullback g (blowup (Spec (X.presheaf.stalk p))
        (imageIdeal (pointIdeal X p) (X.fromSpecStalk p))).hom
        (blowup X (pointIdeal X p)).hom (X.fromSpecStalk p) := by
    obtain ⟨_, _, _, _, _, _, _, g, hg, _⟩ := flatBaseChange (pointIdeal X p) (X.fromSpecStalk p)
    exact ⟨g, hg.2⟩
  have e : imageIdeal (pointIdeal X p) (X.fromSpecStalk p) = center (X.presheaf.stalk p) :=
    pointIdeal_fromSpecStalk hp
  rwa [e] at h

private theorem imageIdeal_eq_of_pullback {W X Y T : Scheme.{u}} {g : W ⟶ X} {ρ : W ⟶ T}
    {π' : X ⟶ Y} {f : T ⟶ Y} (h : IsPullback g ρ π' f) (J : Y.IdealSheafData) :
    imageIdeal (imageIdeal J π') g = imageIdeal (imageIdeal J f) ρ := by
  change (J.comap π').comap g = (J.comap f).comap ρ
  rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, h.w]

private theorem isIso_stalkMap_localBlowup {X : Scheme.{u}} {p : X}
    {g : Z (X.presheaf.stalk p) ⟶ (blowup X (pointIdeal X p)).left}
    (h : IsPullback g (π (X.presheaf.stalk p)) (blowup X (pointIdeal X p)).hom
      (X.fromSpecStalk p)) :
    IsPreimmersion g ∧ ∀ z, IsIso (g.stalkMap z) := by
  have : Flat (X.fromSpecStalk p) := fromSpecStalk_flat X p
  have : Flat g := MorphismProperty.of_isPullback h.flip inferInstance
  have hpre : IsPreimmersion g := MorphismProperty.of_isPullback h.flip
    (show IsPreimmersion (X.fromSpecStalk p) from inferInstance)
  exact ⟨hpre, isIso_stalkMap_of_flat_preimmersion g⟩

private theorem pointBlowup_lift_over_center {X : Scheme.{u}} {p : X}
    {g : Z (X.presheaf.stalk p) ⟶ (blowup X (pointIdeal X p)).left}
    (h : IsPullback g (π (X.presheaf.stalk p)) (blowup X (pointIdeal X p)).hom
      (X.fromSpecStalk p)) (z : (blowup X (pointIdeal X p)).left)
    (hz : (blowup X (pointIdeal X p)).hom z = p) : ∃ w, g w = z := by
  obtain ⟨w, hw, _⟩ := Scheme.exists_preimage_of_isPullback h z
    (closedPoint (X.presheaf.stalk p)) (hz.trans Scheme.fromSpecStalk_closedPoint.symm)
  exact ⟨w, hw⟩

private abbrev quotientStalkLength {X : Scheme.{u}} (J : X.IdealSheafData)
    (z : J.subscheme) : ℕ∞ :=
  let := (J.subschemeι.stalkMap z).hom.toAlgebra
  Module.length (X.presheaf.stalk (J.subschemeι z)) (J.subscheme.presheaf.stalk z)

private theorem quotientStalkLength_eq_quotient {X : Scheme.{u}} (J : X.IdealSheafData)
    (z : J.subscheme) :
    quotientStalkLength J z =
      Module.length (X.presheaf.stalk (J.subschemeι z))
        ((X.presheaf.stalk (J.subschemeι z)) ⧸ idealStalk J (J.subschemeι z)) := by
  let j := J.subschemeι
  let R := X.presheaf.stalk (j z)
  let A := R ⧸ idealStalk J (j z)
  let B := J.subscheme.presheaf.stalk z
  let : Algebra R B := (j.stalkMap z).hom.toAlgebra
  have hquot (I : X.IdealSheafData) (hI : I = j.ker) :
      ∃ e : CommRingCat.of (R ⧸ idealStalk I (j z)) ≅
          TopCat.Presheaf.stalk (Specs.SchemeFoundations.ClosedSubschemes.pushedStructure j).obj (j z),
        CommRingCat.ofHom (Ideal.Quotient.mk (idealStalk I (j z))) ≫ e.hom =
          (TopCat.Presheaf.stalkFunctor CommRingCat (j z)).map j.c := by
    subst I
    exact SchemeFoundations.ClosedSubschemes.structure_stalk_quotient_conditional j (j z)
  obtain ⟨e, he⟩ := hquot J J.ker_subschemeι.symm
  let b := J.subscheme.presheaf.stalkPushforward CommRingCat j.base z
  have : IsIso b := TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing
    CommRingCat j.isEmbedding.isInducing J.subscheme.presheaf z
  let E : A ≃+* B := (e ≪≫ asIso b).commRingCatIsoToRingEquiv
  have hE (a : R) : E (Ideal.Quotient.mk (idealStalk J (j z)) a) = j.stalkMap z a := by
    change ((CommRingCat.ofHom (Ideal.Quotient.mk (idealStalk J (j z))) ≫ e.hom) ≫ b) a = _
    rw [he]
    rfl
  let eLinear : A ≃ₗ[R] B :=
    { E.toAddEquiv with
      map_smul' := fun r a => by
        change E ((Ideal.Quotient.mk (idealStalk J (j z)) r) * a) =
          j.stalkMap z r * E a
        rw [map_mul, hE] }
  exact eLinear.length_eq.symm

private theorem colength_eq_of_stalkIso {X Y : Scheme.{u}} (I : X.IdealSheafData)
    (J : Y.IdealSheafData) (f : Y ⟶ X) (z : J.subscheme) (w : I.subscheme)
    (h : f (J.subschemeι z) = I.subschemeι w)
    [IsIso (f.stalkMap (J.subschemeι z))]
    (hI : (idealStalk I (f (J.subschemeι z))).map (f.stalkMap (J.subschemeι z)).hom =
      idealStalk J (J.subschemeι z)) :
    quotientStalkLength J z = quotientStalkLength I w := by
  rw [quotientStalkLength_eq_quotient, quotientStalkLength_eq_quotient]
  let y := J.subschemeι z
  suffices he : Module.length (Y.presheaf.stalk y)
      ((Y.presheaf.stalk y) ⧸ idealStalk J y) =
      Module.length (X.presheaf.stalk (f y))
        ((X.presheaf.stalk (f y)) ⧸ idealStalk I (f y)) by
    rwa [h] at he
  let R := X.presheaf.stalk (f y)
  let S := Y.presheaf.stalk y
  let e : R ≃+* S := (asIso (f.stalkMap y)).commRingCatIsoToRingEquiv
  let E := Ideal.quotientEquiv (idealStalk I (f y)) (idealStalk J y) e hI.symm
  let : RingHomSurjective e.toRingHom := ⟨e.surjective⟩
  let L : (R ⧸ idealStalk I (f y)) →ₛₗ[e.toRingHom] (S ⧸ idealStalk J y) :=
    { E.toAddEquiv.toAddHom with
      map_smul' := fun r a => by
        change E ((Ideal.Quotient.mk (idealStalk I (f y)) r) * a) =
          (Ideal.Quotient.mk (idealStalk J y) (e r)) * E a
        rw [map_mul, Ideal.quotientEquiv_mk] }
  apply WithBot.coe_injective
  rw [Module.coe_length, Module.coe_length]
  exact (Order.krullDim_eq_of_orderIso (Submodule.orderIsoMapComapOfBijective L E.bijective)).symm

open Specs.SchemeFoundations.BlowingUpRegularSurfacePoints (B k equation)
open SchemeFoundations.BlowingUpRegularSurfacePoints
  (exceptional_chart_prime chartReduction actualPointCharts)
open private parameters_exist spec_chart_stalk from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.BlowingUpRegularSurfacePoints

private theorem local_closed_exceptional_height {A : Type u} [CommRing A] [IsRegularLocalRing A]
    (hd : ringKrullDim A = 2) (z : Z A) (hz : z ∈ (exceptionalIdeal A).support)
    (hc : IsClosed ({z} : Set (Z A))) : ringKrullDim ((Z A).presheaf.stalk z) = 2 := by
  classical
  obtain ⟨a, ha⟩ := parameters_exist hd
  obtain ⟨C⟩ := actualPointCharts ha
  obtain ⟨b, w, rfl⟩ := C.cover z
  have hx := (SchemeFoundations.BlowingUpRegularSurfacePoints.mem_exceptional_chart_iff C b w).mp hz
  have hclosed : IsClosed ({w} : Set (PrimeSpectrum (B A a b))) := by
    have heq : (C.immersion b) ⁻¹' ({C.immersion b w} : Set (Z A)) = {w} := by
      ext v
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      exact (C.immersion b).isOpenEmbedding.injective.eq_iff
    exact heq ▸ hc.preimage (C.immersion b).continuous
  have hmax := (PrimeSpectrum.isClosed_singleton_iff_isMaximal w).mp hclosed
  have hne : w.asIdeal ≠ Ideal.span {equation A a b} := by
    intro he
    obtain ⟨e, _, _⟩ := chartReduction hd ha b
    have hf := (Ideal.Quotient.maximal_ideal_iff_isField_quotient
      (Ideal.span {equation A a b})).mp (he ▸ hmax)
    exact Polynomial.not_isField (k A) (e.symm.isField hf)
  have hheight := (exceptional_chart_prime hd ha b w.asIdeal hx).2
  rw [ite_eq_right hne] at hheight
  rw [← ringKrullDim_eq_of_ringEquiv (spec_chart_stalk (C.immersion b) w),
    IsLocalization.AtPrime.ringKrullDim_eq_height w.asIdeal (Localization.AtPrime w.asIdeal), hheight]
  norm_num

private theorem map_ideal_le_map_ideal_iff {R S : Type u} [CommRing R] [CommRing S]
    (e : R ≃+* S) {I J : Ideal R} :
    I.map e.toRingHom ≤ J.map e.toRingHom ↔ I ≤ J := by
  refine ⟨fun h => ?_, Ideal.map_mono⟩
  intro x hx
  obtain ⟨y, hy, he⟩ := (Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective).mp
    (h (Ideal.mem_map_of_mem _ hx))
  exact e.injective he ▸ hy

private theorem map_ideal_ne_top_iff {R S : Type u} [CommRing R] [CommRing S]
    (e : R ≃+* S) {I : Ideal R} :
    I.map e.toRingHom ≠ ⊤ ↔ I ≠ ⊤ := by
  apply not_congr
  rw [← top_le_iff]
  simpa only [Ideal.map_top] using
    (map_ideal_le_map_ideal_iff e (I := ⊤) (J := I)).trans top_le_iff

private def residualColength {X : Scheme.{u}} (J : X.IdealSheafData) : ℕ :=
  ∑ᶠ z : J.subscheme, (quotientStalkLength J z).toNat

/-- The geometric step that supplies the residual ideal and the decrease used
in the induction. -/
private def ResidualDescent : Prop :=
  ∀ (X : Scheme.{u}) [IsIntegral X] [IsNoetherian X], IsRegularScheme X →
    topologicalKrullDim X = 2 → ∀ (J : X.IdealSheafData), HasPointSupport J →
    ∀ p ∈ J.support,
      let b := blowup X (pointIdeal X p)
      ∃ (D K : b.left.IdealSheafData), IsEffectiveCartier D ∧
        D * K = imageIdeal J b.hom ∧ HasPointSupport K ∧
        (K.support : Set b.left) ⊆ b.hom ⁻¹' (J.support : Set X) ∧
        residualColength K < residualColength J

private theorem residualDescent : ResidualDescent.{u} := by
  intro X _ _ reg dim J hJ p hp
  classical
  let P := pointIdeal X p
  let Y := (blowup X P).left
  let β := (blowup X P).hom
  let R := X.presheaf.stalk p
  let I := idealStalk J p
  let : IsRegularLocalRing R := reg p
  have hd := (hJ p hp).2
  have hc := (hJ p hp).1
  have hrad : I.radical = maximalIdeal R :=
    radical_stalk_eq_maximalIdeal J (fun x hx => (hJ x hx).1) hp
  have hprim : I.IsPrimary := Ideal.isPrimary_of_isMaximal_radical
    (hrad.symm ▸ maximalIdeal.isMaximal R)
  obtain ⟨hY, hN, _, hYdim⟩ :=
    (SchemeFoundations.BlowingUpRegularSurfacePoints.globalSurface X reg dim p hc).1 hd
  let : IsIntegral Y := hY
  let : IsNoetherian Y := hN
  obtain ⟨_, hZN, _, _⟩ := SchemeFoundations.BlowingUpRegularSurfacePoints.localSurface R hd
  let : IsNoetherian (Z R) := hZN
  obtain ⟨⟨d, hdpos, ho⟩, hw⟩ :=
    SchemeFoundations.BlowingUpRegularSurfacePoints.weakTransform R hd I hprim hrad
  obtain ⟨hmulLocal, _, _⟩ := hw d hdpos ho
  let W := weakTransform R I d
  let H := exceptionalIdeal R ^ d
  let F := extendedIdeal R I
  have hFH : F ≤ H := by
    change H * W = F at hmulLocal
    rw [← hmulLocal]
    exact fun _ => Ideal.mul_le_left
  let L := imageIdeal J β
  let E := imageIdeal P β
  let D := E ^ d
  let K := idealQuotient L D
  have hD : IsEffectiveCartier D := effectiveCartier_pow (exceptionalCartier X P) d
  obtain ⟨g, hg⟩ := pointBlowup_localization hc
  obtain ⟨hgpre, hgis⟩ := isIso_stalkMap_localBlowup hg
  have hLf : imageIdeal L g = F :=
    (imageIdeal_eq_of_pullback hg J).trans
      (congrArg (fun A => imageIdeal A (π R)) (imageIdeal_fromSpecStalk J p))
  have hEf : imageIdeal E g = exceptionalIdeal R :=
    (imageIdeal_eq_of_pullback hg P).trans
      (congrArg (fun A => imageIdeal A (π R)) (pointIdeal_fromSpecStalk hc))
  let U := P.support.compl
  have hU (x : X) : x ∈ U ↔ x ≠ p := by
    change x ∉ (P.support : Set X) ↔ x ≠ p
    rw [pointIdeal_support hc]
    exact not_congr Set.mem_singleton_iff
  have : IsIso (β ∣_ U) := offCenter X P
  have hβis (y : Y) (hy : β y ≠ p) : IsIso (β.stalkMap y) :=
    isIso_stalkMap_of_restrict β U y ((hU _).mpr hy)
  have hDstalk (y : Y) (hy : β y ≠ p) : idealStalk D y = ⊤ := by
    by_contra hh
    have hm := (mem_support_iff_stalk D y).mpr hh
    change y ∈ (E ^ d).support at hm
    rw [Scheme.IdealSheafData.support_pow E d hdpos.ne', show E = P.comap β from rfl,
      Scheme.IdealSheafData.support_comap] at hm
    exact ((hU _).mpr hy) hm
  have hLmap (w : Z R) :
      (idealStalk L (g w)).map (g.stalkMap w).hom = idealStalk F w := by
    rw [← idealStalk_image L g w, hLf]
  have hDmap (w : Z R) :
      (idealStalk D (g w)).map (g.stalkMap w).hom = idealStalk H w := by
    change (idealStalk (E ^ d) (g w)).map (g.stalkMap w).hom =
      idealStalk (exceptionalIdeal R ^ d) w
    rw [idealStalk_pow, Ideal.map_pow, idealStalk_pow, ← idealStalk_image E g w, hEf]
  -- Over the center, containment can be checked after localizing the base.
  -- Off the center, the exceptional ideal is the unit ideal.
  have hLD : L ≤ D := (idealStalk_le_iff L D).mpr fun y => by
    by_cases hy : β y = p
    · obtain ⟨w, rfl⟩ := pointBlowup_lift_over_center hg y hy
      let : IsIso (g.stalkMap w) := hgis w
      let e := (asIso (g.stalkMap w)).commRingCatIsoToRingEquiv
      apply (map_ideal_le_map_ideal_iff e).mp
      change (idealStalk L (g w)).map (g.stalkMap w).hom ≤
        (idealStalk D (g w)).map (g.stalkMap w).hom
      rw [hLmap, hDmap]
      exact (idealStalk_le_iff F H).mp hFH w
    · rw [hDstalk y hy]
      exact le_top
  have hKmap (w : Z R) :
      (idealStalk K (g w)).map (g.stalkMap w).hom = idealStalk W w := by
    let : IsIso (g.stalkMap w) := hgis w
    let e := (asIso (g.stalkMap w)).commRingCatIsoToRingEquiv
    change (idealStalk (idealQuotient L D) (g w)).map e.toRingHom = _
    rw [idealStalk_quotient L D, map_colon_of_ringEquiv]
    change ((idealStalk L (g w)).map (g.stalkMap w).hom).colon
      ((idealStalk D (g w)).map (g.stalkMap w).hom : Set _) = _
    rw [hLmap, hDmap]
    rw [show W = idealQuotient F H from weakTransform_eq_idealQuotient I d,
      idealStalk_quotient]
  have hKoff (y : Y) (hy : β y ≠ p) :
      idealStalk K y = (idealStalk J (β y)).map (β.stalkMap y).hom := by
    change idealStalk (idealQuotient L D) y = _
    rw [idealStalk_quotient L D, hDstalk y hy, ← idealStalk_image J β y]
    ext a
    refine ⟨fun h => ?_, fun h => Submodule.mem_colon.mpr fun b _ => ?_⟩
    · simpa using Submodule.mem_colon.mp h (1 : Y.presheaf.stalk y) (by simp)
    · simpa [mul_comm] using (idealStalk L y).mul_mem_left b h
  have hon (w : Z R) : g w ∈ K.support ↔ w ∈ W.support := by
    let : IsIso (g.stalkMap w) := hgis w
    let e := (asIso (g.stalkMap w)).commRingCatIsoToRingEquiv
    rw [mem_support_iff_stalk K (g w), mem_support_iff_stalk W w, ← hKmap]
    exact (map_ideal_ne_top_iff e).symm
  have hoff (y : Y) (hy : β y ≠ p) : y ∈ K.support ↔ β y ∈ J.support := by
    let : IsIso (β.stalkMap y) := hβis y hy
    let e := (asIso (β.stalkMap y)).commRingCatIsoToRingEquiv
    rw [mem_support_iff_stalk K y, mem_support_iff_stalk J (β y), hKoff y hy]
    exact map_ideal_ne_top_iff e
  obtain ⟨hFintype, _, hlocal, _, _, hstrict, hfinite⟩ :=
    SchemeFoundations.PointBlowupColengthDescent.colength R hd I hprim hrad d hdpos ho
  let : Fintype W.subscheme := hFintype
  have hwCenter (w : W.subscheme) : β (g (W.subschemeι w)) = p := by
    have he := (hlocal w).2.2.1
    have hmap := exception_maps_to_closed (W.subschemeι w) he
    change (g ≫ β) (W.subschemeι w) = p
    rw [hg.w, Scheme.Hom.comp_apply, hmap]
    exact Scheme.fromSpecStalk_closedPoint (X := X) (x := p)
  have hKS : HasPointSupport K := by
    intro y hy
    have hdim : ringKrullDim (Y.presheaf.stalk y) = 2 := by
      by_cases h : β y = p
      · obtain ⟨w, rfl⟩ := pointBlowup_lift_over_center hg y h
        let : IsIso (g.stalkMap w) := hgis w
        let w' : W.subscheme := ⟨w, (hon w).mp hy⟩
        have hw := (hlocal w').2.2
        exact (ringKrullDim_eq_of_ringEquiv (asIso (g.stalkMap w)).commRingCatIsoToRingEquiv).trans
          (local_closed_exceptional_height hd w hw.1 hw.2)
      · let : IsIso (β.stalkMap y) := hβis y h
        exact (ringKrullDim_eq_of_ringEquiv (asIso (β.stalkMap y)).commRingCatIsoToRingEquiv).symm.trans
          (hJ _ ((hoff y h).mp hy)).2
    exact ⟨isClosed_of_stalk_dimension_two hYdim hdim, hdim⟩
  refine ⟨D, K, hD, SchemeFoundations.BlowingUpRegularSurfacePoints.idealQuotient_mul_eq hLD hD,
    hKS, ?_, ?_⟩
  · intro y hy
    change y ∈ K.support at hy
    change β y ∈ J.support
    by_cases he : β y = p
    · rwa [he]
    · exact (hoff y he).mp hy
  let : Finite J.subscheme := finite_of_hasPointSupport J hJ
  let : Finite K.subscheme := finite_of_hasPointSupport K hKS
  let : Fintype J.subscheme := Fintype.ofFinite _
  let : Fintype K.subscheme := Fintype.ofFinite _
  let centerJ (w : J.subscheme) := J.subschemeι w = p
  let centerK (w : K.subscheme) := β (K.subschemeι w) = p
  let pJ : J.subscheme := ⟨p, hp⟩
  let toCenter (w : W.subscheme) : {z : K.subscheme // centerK z} :=
    ⟨⟨g (W.subschemeι w), (hon _).mpr w.property⟩, hwCenter w⟩
  have hbijCenter : Function.Bijective toCenter := by
    constructor
    · intro w₁ w₂ h
      exact Subtype.ext (g.isEmbedding.injective (congrArg (fun z => z.val.val) h))
    · rintro ⟨⟨y, hy⟩, hyp⟩
      obtain ⟨w, rfl⟩ := pointBlowup_lift_over_center hg y hyp
      exact ⟨⟨w, (hon w).mp hy⟩, rfl⟩
  let toOff (z : {z : K.subscheme // ¬ centerK z}) : {w : J.subscheme // ¬ centerJ w} :=
    ⟨⟨β z.val.val, (hoff _ z.property).mp z.val.property⟩, z.property⟩
  let r := (β ∣_ U).homeomorph
  have hbijOff : Function.Bijective toOff := by
    constructor
    · intro z₁ z₂ h
      apply Subtype.ext
      apply Subtype.ext
      let y₁ : β ⁻¹ᵁ U := ⟨z₁.val.val, (hU _).mpr z₁.property⟩
      let y₂ : β ⁻¹ᵁ U := ⟨z₂.val.val, (hU _).mpr z₂.property⟩
      have he : r y₁ = r y₂ := by
        apply Subtype.ext
        change ((β ∣_ U) y₁).val = ((β ∣_ U) y₂).val
        simpa only [morphismRestrict_base_coe] using congrArg (fun z => z.val.val) h
      exact congrArg (fun y : β ⁻¹ᵁ U => y.val) (r.injective he)
    · rintro ⟨⟨x, hx⟩, hxp⟩
      let y := r.symm ⟨x, (hU _).mpr hxp⟩
      have hy : β y.val = x := by
        rw [← morphismRestrict_base_coe β U y]
        exact congrArg Subtype.val (r.apply_symm_apply ⟨x, (hU _).mpr hxp⟩)
      have hyp : β y.val ≠ p := hy.symm ▸ hxp
      exact ⟨⟨⟨y.val, (hoff _ hyp).mpr (hy.symm ▸ hx)⟩, hyp⟩, Subtype.ext (Subtype.ext hy)⟩
  -- The old colength away from the center is unchanged. Over the center
  -- the corresponding terms are those of the local weak transform.
  have hOffSum :
      (∑ z : {z : K.subscheme // ¬ centerK z}, (quotientStalkLength K z.val).toNat) =
      ∑ w : {w : J.subscheme // ¬ centerJ w}, (quotientStalkLength J w.val).toNat := by
    apply Fintype.sum_equiv (Equiv.ofBijective toOff hbijOff)
    intro z
    let : IsIso (β.stalkMap (K.subschemeι z.val)) := hβis _ z.property
    exact congrArg ENat.toNat
      (colength_eq_of_stalkIso J K β z.val (toOff z).val rfl (hKoff _ z.property).symm)
  have hCenterSum :
      (∑ w : W.subscheme, (quotientStalkLength W w).toNat) =
      ∑ z : {z : K.subscheme // centerK z}, (quotientStalkLength K z.val).toNat := by
    apply Fintype.sum_equiv (Equiv.ofBijective toCenter hbijCenter)
    intro w
    let : IsIso (g.stalkMap (W.subschemeι w)) := hgis _
    exact congrArg ENat.toNat (colength_eq_of_stalkIso K W g w (toCenter w).val rfl (hKmap _))
  have hPsum :
      (∑ w : {w : J.subscheme // centerJ w}, (quotientStalkLength J w.val).toNat) =
        (Module.length R (R ⧸ I)).toNat := by
    let : Unique {w : J.subscheme // centerJ w} :=
      ⟨⟨⟨pJ, rfl⟩⟩, fun w => Subtype.ext (Subtype.ext w.property)⟩
    rw [Fintype.sum_unique]
    exact congrArg ENat.toNat (quotientStalkLength_eq_quotient J pJ)
  have hn :
      (∑ w : W.subscheme, (quotientStalkLength W w).toNat) <
        (Module.length R (R ⧸ I)).toNat := by
    rw [← ENat.toNat_sum (fun w _ => (hlocal w).1.ne)]
    have hsumFin := hstrict.trans hfinite
    have hc := hstrict
    rw [← ENat.natCast_toNat hsumFin.ne, ← ENat.natCast_toNat hfinite.ne] at hc
    exact ENat.natCast_lt_natCast.mp hc
  rw [residualColength, residualColength, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    ← Fintype.sum_subtype_add_sum_subtype centerK, ← Fintype.sum_subtype_add_sum_subtype centerJ,
    ← hCenterSum, hPsum, hOffSum]
  exact Nat.add_lt_add_right hn _

private theorem principalize_of_residualDescent (step : ResidualDescent.{u}) :
    PrincipalizationStatement.{u} := by
  intro X _ _ reg dim I hI _
  classical
  let S := noninvertibilityLocus I
  obtain ⟨D, J, hD, hDJ, hs, hJ⟩ := divisorialFactor reg dim I hI
  have aux (m : ℕ) :
      ∀ (Y : Scheme.{u}) [IsIntegral Y] [IsNoetherian Y] (f : Y ⟶ X) (n : ℕ),
        PointBlowupSequence X S Y f n → IsRegularScheme Y → topologicalKrullDim Y = 2 →
        ∀ (D J : Y.IdealSheafData), IsEffectiveCartier D → D * J = imageIdeal I f →
          HasPointSupport J → (J.support : Set Y) ⊆ f ⁻¹' S → residualColength J = m →
          ∃ (Z : Scheme.{u}) (g : Z ⟶ X) (k : ℕ),
            PointBlowupSequence X S Z g k ∧ IsEffectiveCartier (imageIdeal I g) := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro Y hY hN f n seq regY dimY D J hD hDJ hJ hsub hm
      by_cases htop : J = ⊤
      · refine ⟨Y, f, n, seq, ?_⟩
        rw [htop, Scheme.IdealSheafData.mul_top] at hDJ
        exact hDJ ▸ hD
      have hn : (J.support : Set Y).Nonempty := by
        rw [Set.nonempty_iff_ne_empty]
        intro he
        exact htop (J.support_eq_bot_iff.mp (SetLike.ext' he))
      obtain ⟨p, hp⟩ := hn
      have hc := hJ p hp
      let b := blowup Y (pointIdeal Y p)
      obtain ⟨hB, hN', hreg', hdim'⟩ :=
        (SchemeFoundations.BlowingUpRegularSurfacePoints.globalSurface Y regY dimY p hc.1).1 hc.2
      let : IsIntegral b.left := hB
      let : IsNoetherian b.left := hN'
      let : IsDominant b.hom := pointBlowup_dominant hc.1 hc.2
      obtain ⟨E, K, hE, hEK, hK, hKsub, hlt⟩ := step Y regY dimY J hJ p hp
      have hfactor : (imageIdeal D b.hom * E) * K = imageIdeal I (b.hom ≫ f) := by
        rw [mul_assoc, hEK, ← imageIdeal_mul, hDJ]
        exact (Scheme.IdealSheafData.comap_comp I b.hom f).symm
      exact ih (residualColength K) (hm ▸ hlt) b.left (b.hom ≫ f) (n + 1)
        (seq.snoc p hc.1 (hsub hp) hB hN' hreg' hdim') hreg' hdim'
        (imageIdeal D b.hom * E) K
        (isEffectiveCartier_mul (isEffectiveCartier_image b.hom D hD) hE)
        hfactor hK (fun z hz => hsub (hKsub hz)) rfl
  apply aux (residualColength J) X (𝟙 X) 0 (.nil) reg dim D J hD
  · change D * J = I.comap (𝟙 X)
    rwa [Scheme.IdealSheafData.comap_id]
  · exact hJ
  · intro x hx
    change x ∈ noninvertibilityLocus I
    rwa [← hs]
  · rfl

theorem principalize : PrincipalizationStatement.{u} :=
  principalize_of_residualDescent residualDescent

end

end SchemeFoundations.PrincipalizingRegularSurfaceIdeals
