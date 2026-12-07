import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.CartierRestrictionCoefficients
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierRestrictionStalks
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierCycleLocality
import Mathlib.RingTheory.KrullDimension.Module
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.LocalizationLocalization

open AlgebraicGeometry CategoryTheory TopologicalSpace Topology
open scoped AlgebraicGeometry BigOperators

universe u

namespace SchemeFoundations.CartierRestrictionCoefficients

open ChowCycleSpecs
open CartierCycleLocalitySpecs (ambientCut)
open CartierRestrictionCoefficientSpecs
open CartierRestrictionStalkSpecs (affineStalkGerm chartIdealStalk)
open Specs.SchemeFoundations.AffineModuleOperations (sectionsOn)

open private SchemeFoundations.CoherentModules.coherent_isQuasicoherent
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CoherentModules
open private SchemeFoundations.CartierCycleLocality.genericPointsIn_iff
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierCycleLocality

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false

variable {X : Scheme.{u}}

private theorem fromSpecStalk_chart_prime (U : X.affineOpens) (x : U.1)
    (q : PrimeSpectrum (X.presheaf.stalk x.1)) :
    let y := X.fromSpecStalk x.1 q
    ∃ hy : y ∈ U.1,
      U.2.primeIdealOf ⟨y, hy⟩ =
        PrimeSpectrum.comap (X.presheaf.germ U.1 x.1 x.2).hom q := by
  have h : X.fromSpecStalk x.1 q =
      U.2.fromSpec (PrimeSpectrum.comap (X.presheaf.germ U.1 x.1 x.2).hom q) := by
    rw [← U.2.fromSpecStalk_eq_fromSpecStalk x.2]
    unfold IsAffineOpen.fromSpecStalk
    rw [Scheme.Hom.comp_apply]
    rfl
  have hy : X.fromSpecStalk x.1 q ∈ U.1 := by
    exact (Set.ext_iff.mp U.2.range_fromSpec _).mp ⟨_, h.symm⟩
  exact ⟨hy, U.2.fromSpec.isOpenEmbedding.injective
    ((U.2.fromSpec_primeIdealOf ⟨_, hy⟩).trans h)⟩

/-- Localizing the stalk at the prime indexed by a generalization gives the length
of the sheaf stalk at that very generalization. -/
private theorem localizedLength_stalk (F : X.Modules) [F.IsQuasicoherent]
    (U : X.affineOpens) (x : U.1) (q : PrimeSpectrum (X.presheaf.stalk x.1)) :
    let y := X.fromSpecStalk x.1 q
    localizedLength q (ModuleStalk F x.1) =
      Module.length (X.presheaf.stalk y) (ModuleStalk F y) := by
  dsimp only
  let y := X.fromSpecStalk x.1 q
  obtain ⟨hy, hq⟩ := fromSpecStalk_chart_prime U x q
  let yU : U.1 := ⟨y, hy⟩
  let A := Γ(X, U.1)
  let N := (sectionsOn X U.1).obj F
  let R := X.presheaf.stalk x.1
  let B := X.presheaf.stalk y
  let M := ModuleStalk F x.1
  let P := ModuleStalk F y
  let T := Localization.AtPrime q.asIdeal
  let L := LocalizedModule q.asIdeal.primeCompl M
  letI : Algebra A R := X.presheaf.algebra_section_stalk x
  letI : Algebra A B := X.presheaf.algebra_section_stalk yU
  letI : Module A M := Module.compHom M (algebraMap A R)
  letI : Module A P := Module.compHom P (algebraMap A B)
  letI : IsScalarTower A R M := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  letI : IsScalarTower A B P := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  letI algebraRT : Algebra R T := inferInstance
  letI algebraAT : Algebra A T := ((algebraMap R T).comp (algebraMap A R)).toAlgebra
  letI : SMul R T := algebraRT.toSMul
  letI : SMul A T := algebraAT.toSMul
  letI : IsScalarTower A R T := IsScalarTower.of_algebraMap_eq' (R := A) (S := R) (A := T) rfl
  letI moduleAL : Module A L := Module.compHom L (algebraMap A R)
  letI : SMul A L := moduleAL.toSMul
  letI : IsScalarTower A R L := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  letI : IsScalarTower A T L := IsScalarTower.of_algebraMap_smul fun a z ↦
    IsScalarTower.algebraMap_smul T (algebraMap A R a) z
  let Sx := (U.2.primeIdealOf x).asIdeal.primeCompl
  let Sy := (U.2.primeIdealOf yU).asIdeal.primeCompl
  haveI : IsLocalization Sx R := U.2.isLocalization_stalk x
  haveI : IsLocalization Sy B := U.2.isLocalization_stalk yU
  haveI : IsLocalization Sy T := by
    have he : Sy = (q.asIdeal.comap (algebraMap A R)).primeCompl :=
      congrArg (fun p : PrimeSpectrum A ↦ p.asIdeal.primeCompl) hq
    rw [he]
    exact IsLocalization.isLocalization_isLocalization_atPrime_isLocalization Sx T q.asIdeal
  let gx : N →ₗ[A] M := affineStalkGerm F U.1 x
  let gy : N →ₗ[A] P := affineStalkGerm F U.1 yU
  let g : M →ₗ[R] L := LocalizedModule.mkLinearMap q.asIdeal.primeCompl M
  haveI : IsLocalizedModule Sx gx :=
    SchemeFoundations.CartierRestrictionStalks.affineStalkModule F U x
  haveI : IsLocalizedModule Sy gy :=
    SchemeFoundations.CartierRestrictionStalks.affineStalkModule F U yU
  haveI : IsLocalizedModule Sy ((g.restrictScalars A).comp gx) :=
    (isLocalizedModule_iff_isBaseChange Sy T _).mpr
      ((IsLocalizedModule.isBaseChange Sx R gx).comp
        (IsLocalizedModule.isBaseChange q.asIdeal.primeCompl T g))
  let e := IsLocalization.algEquiv Sy T B
  letI : Module T P := Module.compHom P e.toRingHom
  letI : IsScalarTower A T P := IsScalarTower.of_algebraMap_smul fun a z ↦ by
    change e (algebraMap A T a) • z = algebraMap A B a • z
    rw [e.commutes]
  let E := (IsLocalizedModule.linearEquiv Sy ((g.restrictScalars A).comp gx) gy)
    |>.extendScalarsOfIsLocalization Sy T
  have hlen : Module.length T P = Module.length B P := by
    letI : Algebra T B := e.toRingHom.toAlgebra
    haveI : IsScalarTower T B P := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
    exact Module.length_eq_of_surjective e.surjective
  exact E.length_eq.trans hlen

private theorem mem_idealSupport_fromSpecStalk_iff (J : X.IdealSheafData)
    (U : X.affineOpens) (x : U.1) (q : PrimeSpectrum (X.presheaf.stalk x.1)) :
    X.fromSpecStalk x.1 q ∈ J.support ↔ chartIdealStalk J U x ≤ q.asIdeal := by
  obtain ⟨hy, hq⟩ := fromSpecStalk_chart_prime U x q
  let y := X.fromSpecStalk x.1 q
  have hpre : U.2.primeIdealOf ⟨y, hy⟩ ∈
      U.2.fromSpec ⁻¹' X.zeroLocus (U := U.1) (J.ideal U) ↔
      y ∈ X.zeroLocus (U := U.1) (J.ideal U) := by
    change U.2.fromSpec (U.2.primeIdealOf ⟨y, hy⟩) ∈
      X.zeroLocus (U := U.1) (J.ideal U) ↔ y ∈ X.zeroLocus (U := U.1) (J.ideal U)
    rw [U.2.fromSpec_primeIdealOf]
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem hy, ← hpre,
    U.2.fromSpec_preimage_zeroLocus, PrimeSpectrum.mem_zeroLocus, hq, Ideal.map_le_iff_le_comap]
  rfl


private theorem chartIdealStalk_cut (I : X.IdealSheafData) (U : X.affineOpens)
    (x : U.1) (t : Γ(X, U.1)) (ht : I.ideal U = Ideal.span {t})
    (q : PrimeSpectrum (X.presheaf.stalk x.1)) :
    chartIdealStalk (I ⊔ reducedClosureIdeal (X.fromSpecStalk x.1 q)) U x =
      Ideal.span {X.presheaf.germ U.1 x.1 x.2 t} ⊔ q.asIdeal := by
  obtain ⟨hy, hq⟩ := fromSpecStalk_chart_prime U x q
  rw [chartIdealStalk, Scheme.IdealSheafData.ideal_sup, Pi.sup_apply, Ideal.map_sup, ht,
    Ideal.map_span, Set.image_singleton,
    SchemeFoundations.CartierRestrictionStalks.reducedClosureIdealOnChart U ⟨_, hy⟩, hq]
  letI := X.presheaf.algebra_section_stalk x
  let S := (U.2.primeIdealOf x).asIdeal.primeCompl
  haveI : IsLocalization S (X.presheaf.stalk x.1) := U.2.isLocalization_stalk x
  rw [show (PrimeSpectrum.comap (X.presheaf.germ U.1 x.1 x.2).hom q).asIdeal.map
      (X.presheaf.germ U.1 x.1 x.2).hom = q.asIdeal from
        IsLocalization.map_under S (X.presheaf.stalk x.1) q.asIdeal]

private def componentQuotientEquiv {R : Type u} [CommRing R] (q : PrimeSpectrum R) (a : R) :
    ComponentQuotient q a ≃ₗ[R] R ⧸ (Ideal.span {a} ⊔ q.asIdeal) := by
  let I := q.asIdeal
  let J : Ideal R := Ideal.span {a}
  have h : (LinearMap.lsmul R (R ⧸ I) a).range = Submodule.map I.mkQ (J : Submodule R R) := by
    ext z
    constructor
    · rintro ⟨w, rfl⟩
      obtain ⟨b, rfl⟩ := I.mkQ_surjective w
      exact ⟨b * a, Ideal.mem_span_singleton.mpr ⟨b, mul_comm _ _⟩,
        by rw [mul_comm]; exact I.mkQ.map_smul a b⟩
    · rintro ⟨b, hb, rfl⟩
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hb
      exact ⟨I.mkQ c, (I.mkQ.map_smul a c).symm⟩
  exact (Submodule.quotEquivOfEq _ _ h).trans
    ((Submodule.quotientQuotientEquivQuotientSup I J).trans
      (Submodule.quotEquivOfEq _ _ (sup_comm I J)))

private theorem finiteLength_quotient_of_support {R : Type u} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] (J : Ideal R)
    (h : ∀ q : PrimeSpectrum R, J ≤ q.asIdeal → q = IsLocalRing.closedPoint R) :
    IsFiniteLength R (R ⧸ J) := by
  have hdim : ringKrullDim (R ⧸ J) ≤ 0 := by
    rw [← Module.supportDim_quotient_eq_ringKrullDim J]
    letI : Subsingleton (Module.support R (R ⧸ J)) := by
      apply Set.Subsingleton.coe_sort
      apply Set.subsingleton_singleton.anti
      intro q hq
      rw [Module.mem_support_iff_of_finite, Ideal.annihilator_quotient] at hq
      exact h q hq
    exact Order.krullDim_nonpos_of_subsingleton
  haveI : Ring.KrullDimLE 0 (R ⧸ J) := Ring.krullDimLE_iff.mpr (by simpa using hdim)
  haveI : IsArtinianRing (R ⧸ J) := isArtinianRing_iff_krullDimLE_zero.mpr inferInstance
  rw [← Module.length_ne_top_iff,
    Module.length_eq_of_surjective (Ideal.Quotient.mk_surjective (I := J))]
  exact Module.length_ne_top

private theorem closedCycle_coefficient_of_local_support [IsNoetherian X]
    (J : X.IdealSheafData) (U : X.affineOpens) {r : ℤ} (x : CyclePoint X r) (hx : x.1 ∈ U.1)
    (h : ∀ q : PrimeSpectrum (X.presheaf.stalk x.1),
      chartIdealStalk J U ⟨x.1, hx⟩ ≤ q.asIdeal → q = IsLocalRing.closedPoint _) :
    closedCycle r J.subschemeι x =
      ((Module.length (X.presheaf.stalk x.1)
        ((X.presheaf.stalk x.1) ⧸ chartIdealStalk J U ⟨x.1, hx⟩)).toNat : ℤ) := by
  classical
  let G := closedModule J.subschemeι
  have hs : moduleSupport G = (J.support : Set X) :=
    (SchemeFoundations.ChowCycleGroups.closedModuleSupport J.subschemeι).trans J.range_subschemeι
  have eqLen := SchemeFoundations.CartierRestrictionStalks.closedSubschemeStalkLength J U ⟨x.1, hx⟩
  change (if x.1 ∈ genericPointsIn (closure (moduleSupport G)) then
      ((Module.length (X.presheaf.stalk x.1) (ModuleStalk G x.1)).toNat : ℤ) else 0) = _
  rw [hs, J.support.isClosed.closure_eq]
  by_cases hxJ : x.1 ∈ J.support
  · have hg : x.1 ∈ genericPointsIn (J.support : Set X) := by
      apply (SchemeFoundations.CartierCycleLocality.genericPointsIn_iff J.support.isClosed x.1).mpr
      refine ⟨hxJ, fun y hy hsp ↦ ?_⟩
      obtain ⟨q, rfl⟩ : y ∈ Set.range (X.fromSpecStalk x.1) :=
        (Set.ext_iff.mp (Scheme.range_fromSpecStalk (x := x.1)) _).mpr hsp
      have hq := h q ((mem_idealSupport_fromSpecStalk_iff J U ⟨x.1, hx⟩ q).mp hy)
      rw [hq, Scheme.fromSpecStalk_closedPoint]
    rw [ite_eq_left hg, eqLen.1]
  · have hzero := eqLen.2 (fun hmem ↦ hxJ ((Set.ext_iff.mp J.range_subschemeι _).mp hmem))
    rw [ite_eq_right (fun hg ↦ hxJ ((SchemeFoundations.CartierCycleLocality.genericPointsIn_iff J.support.isClosed x.1).mp hg).1),
      ← eqLen.1, Module.length_eq_zero_iff.mpr hzero]
    rfl

private theorem closedCycle_cut_zero_of_not_specializes [IsNoetherian X]
    (I : X.IdealSheafData) {r : ℤ} (x : CyclePoint X r) (y : X) (h : ¬ y ⤳ x.1) :
    closedCycle r (I ⊔ reducedClosureIdeal y).subschemeι x = 0 := by
  classical
  let J := I ⊔ reducedClosureIdeal y
  let G := closedModule J.subschemeι
  have hs : moduleSupport G = (J.support : Set X) :=
    (SchemeFoundations.ChowCycleGroups.closedModuleSupport J.subschemeι).trans J.range_subschemeι
  change (if x.1 ∈ genericPointsIn (closure (moduleSupport G)) then _ else 0) = _
  rw [hs, J.support.isClosed.closure_eq]
  refine ite_eq_right fun hg ↦ h ?_
  have hm := ((SchemeFoundations.CartierCycleLocality.genericPointsIn_iff J.support.isClosed x.1).mp hg).1
  change x.1 ∈ (I ⊔ reducedClosureIdeal y).support at hm
  rw [Scheme.IdealSheafData.support_sup] at hm
  apply specializes_iff_mem_closure.mpr
  have hs' : ((reducedClosureIdeal y).support : Set X) = closure ({y} : Set X) :=
    Scheme.IdealSheafData.coe_support_vanishingIdeal _
  exact hs' ▸ hm.2

theorem restrictionCoefficientSum : RestrictionCoefficientSum.{u} := by
  classical
  intro k _ X p _ _ I F r hF hd havoid U x hx t ht
  letI := CartierRestrictionCoefficientSpecs.noetherianSource p
  haveI := SchemeFoundations.CoherentModules.coherent_isQuasicoherent hF
  let R := X.presheaf.stalk x.1
  let M := ModuleStalk F x.1
  let a := X.presheaf.germ U.1 x.1 hx t
  let xU : U.1 := ⟨x.1, hx⟩
  let f : PrimeSpectrum R → X := fun q ↦ X.fromSpecStalk x.1 q
  let m := IsLocalRing.closedPoint R
  let J (y : X) := I.val ⊔ reducedClosureIdeal y
  let v := {y ∈ moduleSupport F | y ⤳ x.1 ∧ y ≠ x.1}
  have hsupp := SchemeFoundations.ChowCycleGroups.moduleSupportClosed F hF
  obtain ⟨hfin, hgen, hanti⟩ :=
    SchemeFoundations.CartierCycleLocality.topSupportGeneralizations hsupp hd x.2
  have hf : Function.Injective f := (X.fromSpecStalk x.1).isEmbedding.injective
  have hfcont : Continuous f := (X.fromSpecStalk x.1).continuous
  have hrange : Set.range f = {y | y ⤳ x.1} := Scheme.range_fromSpecStalk
  have hfm : f m = x.1 := Scheme.fromSpecStalk_closedPoint
  have hfmem (q : PrimeSpectrum R) : f q ∈ v ↔ q ∈ Module.support R M ∧ q ≠ m := by
    have hsp : f q ⤳ x.1 :=
      (Set.ext_iff.mp hrange _).mp ⟨q, rfl⟩
    have hlen : localizedLength q M =
        Module.length (X.presheaf.stalk (f q)) (ModuleStalk F (f q)) :=
      localizedLength_stalk F U xU q
    have hsup : f q ∈ moduleSupport F ↔ q ∈ Module.support R M := by
      change Nontrivial (ModuleStalk F (f q)) ↔ _
      rw [Module.mem_support_iff, ← (Module.length_pos_iff (R := X.presheaf.stalk (f q))),
        ← (Module.length_pos_iff (R := Localization.AtPrime q.asIdeal))]
      exact congrArg (fun l : ℕ∞ ↦ 0 < l) hlen |>.symm.to_iff
    change (_ ∧ _ ∧ _) ↔ _
    rw [hsup, and_iff_right hsp]
    exact and_congr_right fun _ ↦ (show f q ≠ x.1 ↔ q ≠ m by
      rw [← hfm]; exact hf.ne_iff)
  let s := (hfin.preimage hf.injOn).toFinset
  have hmem (q : PrimeSpectrum R) : q ∈ s ↔ q ∈ Module.support R M ∧ q ≠ m :=
    (Set.Finite.mem_toFinset _).trans (hfmem q)
  have hgeom (q : PrimeSpectrum R) (hq : q ∈ s) := hgen (f q)
    ((hfmem q).mpr ((hmem q).mp hq))
  have havoid' (q : PrimeSpectrum R) (hq : q ∈ s) : a ∉ q.asIdeal := by
    intro ha
    apply havoid (f q) (hgeom q hq).1
    apply (mem_idealSupport_fromSpecStalk_iff I.val U xU q).mpr
    rw [chartIdealStalk, ht, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_iff_mem]
    exact ha
  have hanti' (q : PrimeSpectrum R) (hq : q ∈ s) (q' : PrimeSpectrum R) (hq' : q' ∈ s)
      (hle : q ≤ q') : q = q' := by
    by_contra hne
    have hsp := ((PrimeSpectrum.le_iff_specializes q q').mp hle).map hfcont
    exact hanti ((hfmem q).mpr ((hmem q).mp hq)) ((hfmem q').mpr ((hmem q').mp hq'))
      (hf.ne hne) hsp
  have hbound : Module.support R M ⊆ insert m (↑s : Set _) := by
    intro q hq
    by_cases he : q = m
    · exact Or.inl he
    · exact Or.inr ((hmem q).mpr ⟨hq, he⟩)
  have hcutLocal (q : PrimeSpectrum R) (hq : q ∈ s) (q' : PrimeSpectrum R)
      (hle : Ideal.span {a} ⊔ q.asIdeal ≤ q'.asIdeal) : q' = m := by
    by_contra hne
    have hle' : q ≤ q' := le_sup_right.trans hle
    have hq' := (hmem q').mpr ⟨Module.mem_support_mono hle' ((hmem q).mp hq).1, hne⟩
    exact havoid' q' hq' ((le_sup_left.trans hle : Ideal.span {a} ≤ q'.asIdeal)
      (Ideal.mem_span_singleton_self a))
  have hcutIdeal (q : PrimeSpectrum R) :
      chartIdealStalk (J (f q)) U xU = Ideal.span {a} ⊔ q.asIdeal :=
    chartIdealStalk_cut I.val U xU t ht q
  have hcut (q : PrimeSpectrum R) (hq : q ∈ s) :
      closedCycle (r - 1) (J (f q)).subschemeι x =
        ((Module.length R (ComponentQuotient q a)).toNat : ℤ) := by
    rw [closedCycle_coefficient_of_local_support (J (f q)) U x hx, hcutIdeal q,
      (componentQuotientEquiv q a).length_eq]
    intro q' hq'
    exact hcutLocal q hq q' (hcutIdeal q ▸ hq')
  refine ⟨s, hmem, fun q hq ↦ ((hmem q).mp hq).2, hanti', havoid', hbound, ?_, ?_⟩
  · intro q hq
    have hlen := localizedLength_stalk F U xU q
    refine ⟨(hgeom q hq).1, (hgeom q hq).2, hlen, ?_, ?_⟩
    · apply Module.length_ne_top_iff.mp
      change localizedLength q M ≠ ⊤
      rw [hlen]
      exact Module.length_ne_top_iff.mpr
        (SchemeFoundations.ChowCycleGroups.genericStalkLength F (f q) hF (hgeom q hq).1)
    · apply Module.length_ne_top_iff.mp
      rw [(componentQuotientEquiv q a).length_eq]
      exact Module.length_ne_top_iff.mpr (finiteLength_quotient_of_support _ (hcutLocal q hq))
  · let c := moduleCycle r F
    let e : {q // q ∈ s} ↪ CyclePoint X r :=
      ⟨fun q ↦ ⟨f q.1, (hgeom q.1 q.2).2⟩, fun q q' he ↦
        Subtype.ext (hf (congrArg (fun y : CyclePoint X r ↦ y.1) he))⟩
    let w (y : CyclePoint X r) := c y * closedCycle (r - 1) (J y.1).subschemeι x
    have hzero (y : CyclePoint X r) (hy : y ∉ s.attach.map e) : w y = 0 := by
      by_cases hc : c y = 0
      · simp [w, hc]
      by_cases hsp : y.1 ⤳ x.1
      · have hg : y.1 ∈ genericPointsIn (moduleSupport F) := by
          by_contra hng
          exact hc ((SchemeFoundations.ChowCycleGroups.moduleCycleCoefficient r F y hF hd).trans
            (ite_eq_right hng))
        have hne : y.1 ≠ x.1 := by
          intro he
          have h := y.2.2
          rw [he, x.2.2, Nat.cast_inj] at h
          have := x.2.1
          omega
        obtain ⟨q, hq⟩ : y.1 ∈ Set.range f := (Set.ext_iff.mp hrange _).mpr hsp
        have hv : y.1 ∈ v := ⟨((SchemeFoundations.CartierCycleLocality.genericPointsIn_iff hsupp y.1).mp hg).1, hsp, hne⟩
        have hqs : q ∈ s := (hmem q).mpr ((hfmem q).mp (hq ▸ hv))
        exact False.elim (hy (Finset.mem_map.mpr
          ⟨⟨q, hqs⟩, Finset.mem_attach _ _, Subtype.ext hq⟩))
      · exact mul_eq_zero_of_right _ (closedCycle_cut_zero_of_not_specializes I.val x y.1 hsp)
    let b (y : CyclePoint X r) := closedCycle (r - 1) (J y.1).subschemeι
    change Finsupp.liftAddHom (fun y ↦ zmultiplesHom _ (b y)) c x = _
    rw [Finsupp.liftAddHom_apply]
    change ((∑ y ∈ c.support, zmultiplesHom _ (b y) (c y)) : Cycles X (r - 1)) x = _
    rw [Finsupp.finsetSum_apply]
    simp only [zmultiplesHom_apply, Finsupp.smul_apply, Int.zsmul_eq_mul]
    change ∑ y ∈ c.support, w y = _
    calc
      ∑ y ∈ c.support, w y = ∑ y ∈ c.support ∪ s.attach.map e, w y := by
        apply Finset.sum_subset Finset.subset_union_left
        intro y hy hnot
        simp [w, Finsupp.notMem_support_iff.mp hnot]
      _ = ∑ y ∈ s.attach.map e, w y := by
        symm
        apply Finset.sum_subset Finset.subset_union_right
        intro y hy hnot
        exact hzero y hnot
      _ = ∑ q ∈ s, ((localizedLength q M).toNat : ℤ) *
              ((Module.length R (ComponentQuotient q a)).toNat : ℤ) := by
        rw [Finset.sum_map, ← Finset.sum_attach s]
        apply Finset.sum_congr rfl
        intro q _
        have he := SchemeFoundations.ChowCycleGroups.moduleCycleCoefficient r F (e q) hF hd
        change c (e q) * closedCycle (r - 1) (J (f q.1)).subschemeι x = _
        have hg : (e q).1 ∈ genericPointsIn (moduleSupport F) := (hgeom q.1 q.2).1
        have hlen : localizedLength q.1 M =
            Module.length (X.presheaf.stalk (e q).1) (ModuleStalk F (e q).1) :=
          localizedLength_stalk F U xU q.1
        rw [hcut q.1 q.2, he, ite_eq_left hg, hlen]

end

end SchemeFoundations.CartierRestrictionCoefficients
