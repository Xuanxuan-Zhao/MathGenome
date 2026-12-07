import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.RelativeDifferentialRamification
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.IntegralSchemeDimension
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothnessAndGeometricRegularityOverField
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DifferentialTransitivity
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.QuasiCoherentDifferentials
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierWeilComparison
import Mathlib.Algebra.Field.Equiv
import MathGenome.Internal.AdvancedCommutativeAlgebra.AdvCommAlg.Normality.DimensionOneDVR
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Batteries.Tactic.OpenPrivate

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Order
open SchemeFoundations.DivisorSpecs
open SchemeFoundations.LineBundleSpecs (ModuleStalk StalkRing)
open Specs.SchemeFoundations.RelativeDifferentialRamification
open scoped TensorProduct
open private isIso_sectionMap_iff frameStalkEquiv from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
open private FrameAt FrameAt.generator FrameAt.isFrame FrameAt.mem_open GenericCoordinates frameExists divisorFromFrames genericFractionalHom
  genericFractionalHom_isIso fractionalModelIso frame_equations_agree frameValueUnit
  genericValue genericValue_smul generic_mem from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierPicard
open private pullAssociatedHom_isIso fractional_stalk_of_representative pullback_frame from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierAndWeilDivisors
open private differentialStalkComparison differentialStalkComparison_d common_germs
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.QuasiCoherentDifferentials
open private affineSectionEquiv affineSectionEquiv_apply affineChart_image_top
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.QuasiCoherentAffineTest
open private pullbackOnTop pullbackOnTop_comp pullbackOnTop_congr pullbackSection_res
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierAndWeilDivisors
open private restrictPullbackSection_hom pullbackSection_map pullbackSection_comp_hom
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
open private regularStalks_of_smooth from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothnessAndGeometricRegularityOverField

namespace SchemeFoundations.RelativeDifferentialRamification

universe u

set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

private theorem irreducibleClosed_subsingleton_of_dimension_one {T : Type*}
    [TopologicalSpace T] [T0Space T] [IrreducibleSpace T]
    (hdim : topologicalKrullDim T = 1) (Z : Set T) (hZ : IsClosed Z)
    (hi : IsIrreducible Z) (hproper : Z ≠ Set.univ) : Z.Subsingleton := by
  let A : IrreducibleCloseds T := ⟨Z, hi, hZ⟩
  let B : IrreducibleCloseds T := ⟨Set.univ, IrreducibleSpace.isIrreducible_univ T, isClosed_univ⟩
  have hAB : A < B := lt_of_le_of_ne (Set.subset_univ _) (fun h ↦ hproper (congrArg (fun P : IrreducibleCloseds T ↦ (P : Set T)) h))
  have hclosure (x : T) (hx : x ∈ Z) : closure {x} = Z := by
    let C : IrreducibleCloseds T := ⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩
    have hCA : C ≤ A := closure_minimal (Set.singleton_subset_iff.mpr hx) hZ
    by_contra h
    have hlt : C < A := lt_of_le_of_ne hCA (fun e ↦ h (congrArg (fun P : IrreducibleCloseds T ↦ (P : Set T)) e))
    let l : LTSeries (IrreducibleCloseds T) :=
      ((RelSeries.singleton _ C).snoc A hlt).snoc B (by simpa using hAB)
    have bad : (2 : WithBot ℕ∞) ≤ topologicalKrullDim T := l.length_le_krullDim
    rw [hdim] at bad
    norm_num at bad
  intro x hx y hy
  exact (inseparable_iff_closure_eq.mpr ((hclosure x hx).trans (hclosure y hy).symm)).eq

theorem dominant : Specs.SchemeFoundations.RelativeDifferentialRamification.dominant.{u} := by
  intro X Y _ _ f _ hdim hnc
  constructor
  have hcl : IsClosed (Set.range f) := f.isClosedMap.isClosed_range
  change Dense (Set.range f)
  rw [dense_iff_closure_eq, hcl.closure_eq]
  by_contra hproper
  have hsub := irreducibleClosed_subsingleton_of_dimension_one hdim _ hcl
    (by simpa only [Set.image_univ] using
      (IrreducibleSpace.isIrreducible_univ X).image f f.continuous.continuousOn)
    hproper
  obtain ⟨x, y, hxy⟩ := hnc
  exact hxy (hsub (Set.mem_range_self x) (Set.mem_range_self y))

theorem localOrder : Specs.SchemeFoundations.RelativeDifferentialRamification.localOrder.{u} := by
  intro X _ M N df x _ s t hinj a
  let R := StalkRing x
  let ψ : ModuleStalk M x →ₗ[R] ModuleStalk N x := stalkLinear df x
  have hmul (r : R) : t.symm (ψ (s r)) = r * a := by
    have h : r • (1 : R) = r := by simp
    calc
      _ = t.symm (ψ (s (r • (1 : R)))) := congrArg (fun q : R ↦ t.symm (ψ (s q))) h.symm
      _ = r • t.symm (ψ (s 1)) := by rw [s.map_smul, ψ.map_smul, t.symm.map_smul]
      _ = _ := rfl
  have ha : a ≠ 0 := by
    intro h
    have h' : ψ (s 1) = 0 := t.symm.injective (h.trans (map_zero t.symm).symm)
    exact one_ne_zero (s.injective (hinj (h'.trans (map_zero ψ).symm) |>.trans (map_zero s).symm))
  have hrange : (LinearMap.range ψ).map t.symm.toLinearMap = (Ideal.span {a} : Ideal R) := by
    ext b
    change (∃ m ∈ LinearMap.range ψ, t.symm m = b) ↔ b ∈ Ideal.span {a}
    rw [Ideal.mem_span_singleton]
    constructor
    · rintro ⟨_, ⟨m, rfl⟩, rfl⟩
      refine ⟨s.symm m, ?_⟩
      rw [mul_comm, ← hmul, s.apply_symm_apply]
    · rintro ⟨r, rfl⟩
      exact ⟨_, ⟨s r, rfl⟩, (hmul r).trans (mul_comm r a)⟩
  have hlen : coefficient df x = Ring.ord R a :=
    (Submodule.Quotient.equiv _ _ t.symm hrange).length_eq
  exact ⟨ha, hlen, hlen.trans_ne (Ring.ord_ne_top (mem_nonZeroDivisors_iff_ne_zero.mpr ha))⟩


private theorem residue_trdeg_eq_zero {k : Type u} [Field k] [IsAlgClosed k]
    {X : Scheme.{u}} (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] (x : X)
    (hx : IsClosed {x}) :
    letI := Specs.IntegralSchemeDimension.residueFieldAlgebra p x
    Algebra.trdeg k (X.residueField x) = 0 := by
  letI := Specs.IntegralSchemeDimension.residueFieldAlgebra p x
  let e := residueFieldIsoBase p x hx
  have he : e.inv = (Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop ≫ X.Γevaluation x := by
    rw [← p.residueFieldIsoOfField_inv_residueFieldMap]
    apply Spec.map_injective
    rw [SpecMap_residueFieldIsoBase_inv, Spec.map_comp,
      Scheme.Spec.residueFieldIsoOfField_inv,
      ← p.SpecMap_residueFieldMap_fromSpecResidueField x]
    congr 1
    rw [← Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField]
    rw [← Spec.map_comp]
    congr 1
    apply (cancel_mono (Scheme.Spec.residueFieldIso _ _).hom).mp
    simp only [Scheme.Spec.Γevaluation_eq_of_field, Category.assoc,
      Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]
    ext a
    exact (Ideal.algEquivResidueFieldOfField_apply _ a).symm
  have hsurj : Function.Surjective (algebraMap k (X.residueField x)) := by
    change Function.Surjective (((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop ≫ X.Γevaluation x))
    rw [← he]
    exact e.commRingCatIsoToRingEquiv.symm.surjective
  letI : Module.Finite k (X.residueField x) :=
    Module.Finite.of_surjective (Algebra.linearMap k (X.residueField x)) hsurj
  exact trdeg_eq_zero

theorem curveStalks : Specs.SchemeFoundations.RelativeDifferentialRamification.curveStalks.{u} := by
  intro k _ _ X _ p _ hc
  letI := hc.quasiCompact
  have hreg : ∀ x : X, IsRegularLocalRing (StalkRing x) := regularStalks_of_smooth p
  refine ⟨hreg, fun x hx ↦ ?_⟩
  letI := Specs.IntegralSchemeDimension.residueFieldAlgebra p x
  obtain ⟨d, h, r, hd, hh, hr, hsum⟩ := IntegralSchemeDimension.stalk_dimension k X p x
  have hd' : d = 1 := by exact_mod_cast hd.symm.trans hc.dimension
  have hr' : r = 0 := by exact_mod_cast hr.symm.trans (residue_trdeg_eq_zero p x hx)
  have hh' : ringKrullDim (StalkRing x) = 1 := by
    simpa [show h = 1 by omega] using hh
  letI := hreg x
  exact ⟨hh', (AdvCommAlg.Normality.dimension_one_dvr_equivalences (StalkRing x) hh').2.mp inferInstance⟩


theorem differentialLine :
    Specs.SchemeFoundations.RelativeDifferentialRamification.differentialLine.{u} := by
  classical
  intro k _ _ X _ p _ hc x
  obtain ⟨V, hV, U, hU, hx, hle, hsmooth⟩ := Smooth.exists_isStandardSmooth p x
  have hVtop : V = ⊤ := by
    have hxV : p x ∈ V := hle hx
    ext z
    change z ∈ V ↔ True
    rw [Subsingleton.elim z (p x)]
    simp [hxV]
  subst V
  let A := Γ(Spec (CommRingCat.of k), ⊤)
  let B := Γ(X, U)
  let φ : A ⟶ B := p.appLE ⊤ U hle
  letI : Field A := ((Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv.toMulEquiv.isField
    (Field.toIsField k)).toField
  letI : Algebra A B := φ.hom.toAlgebra
  letI : Algebra.IsStandardSmooth A B := hsmooth
  obtain ⟨ι, σ, _, _, ⟨P⟩⟩ := (inferInstance : Algebra.IsStandardSmooth A B).out
  letI := Fintype.ofFinite ι
  letI := Fintype.ofFinite σ
  let Q := P.reindex (Fintype.equivFin ι).symm (Fintype.equivFin σ).symm
  letI : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace p
  obtain ⟨y, hy, hyc⟩ := nonempty_inter_closedPoints (show (U : Set X).Nonempty from ⟨x, hx⟩)
    U.isOpen.isLocallyClosed
  let q := (hU.primeIdealOf ⟨y, hy⟩).asIdeal
  have hq : q.IsMaximal := hU.primeIdealOf_isMaximal_of_isClosed ⟨y, hy⟩ hyc
  letI : q.IsPrime := hq.isPrime
  have hpresent := (AdvCommAlg.Smooth.presentation_standard_smooth_iff_submersive
    Q.toPresentation).mpr ⟨Q, rfl⟩
  have hsm12 := (AdvCommAlg.Smooth.standard_smooth_closed_point_regularity
    Q.toPresentation hpresent q hq).2
  letI := TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨y, hy⟩ : U)
  letI : IsLocalization.AtPrime (StalkRing y) q := hU.isLocalization_stalk ⟨y, hy⟩
  let eloc := IsLocalization.algEquiv q.primeCompl (Localization.AtPrime q) (StalkRing y)
  have hdim := ((curveStalks p hc).2 y hyc).1
  rw [← ringKrullDim_eq_of_ringEquiv eloc.toRingEquiv, hsm12] at hdim
  have hrel : Q.dimension = 1 := by
    simp only [Algebra.Presentation.dimension, Nat.card_fin]
    exact_mod_cast hdim
  letI : Nonempty U := ⟨⟨x, hx⟩⟩
  letI : Nontrivial B := inferInstanceAs (Nontrivial Γ(X, U))
  letI : Module.Free B Ω[B⁄A] := Module.Free.of_basis Q.basisKaehler
  have hrank : Module.rank B Ω[B⁄A] = 1 := by simpa only [hrel, Nat.cast_one] using Q.rank_kaehlerDifferential
  obtain ⟨e⟩ : Nonempty (B ≃ₗ[B] Ω[B⁄A]) :=
    Module.nonempty_linearEquiv_iff_rank_eq_one.mpr hrank
  obtain ⟨ec, _⟩ := QuasiCoherentDifferentials.affine_restriction p U ⊤ hU hV hle
  let et := ec.symm ≪≫ (tilde.functor B).mapIso e.symm.toModuleIso ≪≫ tildeSelf
  let eo := (Scheme.Modules.restrictFunctor hU.isoSpec.hom).mapIso et
  refine ⟨U, hx, ⟨?_⟩⟩
  exact ((Scheme.Modules.restrictFunctorCongr hU.isoSpec_hom_fromSpec).symm.app _ ≪≫
    (Scheme.Modules.restrictFunctorComp hU.isoSpec.hom hU.fromSpec).app _) ≪≫ eo ≪≫
      Scheme.Modules.restrictUnitIso hU.isoSpec.hom


section Generic

open Specs.SchemeFoundations.RelativeDifferentialSheaf

variable {k : Type u} [Field k] {X Y : Scheme.{u}}
variable (f : X ⟶ Y) (p : Y ⟶ Spec (.of k))

private theorem stalk_bijective_of_formallyEtale
    (df : (Scheme.Modules.pullback f).obj (relativeDifferentials p) ⟶
      relativeDifferentials (f ≫ p)) (x : X) (hc : StalkComparison f p df x)
    (he : letI := (f.stalkMap x).hom.toAlgebra
      Algebra.FormallyEtale (StalkRing (f x)) (StalkRing x)) :
    Function.Bijective (stalkLinear df x) := by
  letI := pointAlgebra p (f x)
  letI := pointAlgebra (f ≫ p) x
  letI := (f.stalkMap x).hom.toAlgebra
  letI := he
  obtain ⟨tower, e, e', _, _, h⟩ := hc
  letI := tower
  let g := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k
    (StalkRing (f x)) (StalkRing x)
  have hmap : (stalkLinear df x : ModuleStalk _ x → ModuleStalk _ x) = e' ∘ g ∘ e.symm := by
    funext z
    have hz := h (e.symm z)
    rw [e.apply_symm_apply] at hz
    exact hz
  rw [hmap]
  exact e'.bijective.comp (g.bijective.comp e.symm.bijective)

private theorem stalk_formallyEtale_at_generic [IsIntegral X] [IsIntegral Y]
    (hsep : Separable f) :
    letI := (f.stalkMap (genericPoint X)).hom.toAlgebra
    Algebra.FormallyEtale (StalkRing (f (genericPoint X))) (StalkRing (genericPoint X)) := by
  obtain ⟨hdom, hsep⟩ := hsep
  letI := hdom
  let c := Y.presheaf.stalkCongr (Inseparable.of_eq (generic_image f).symm)
  have hpull : (functionFieldPullback f).FormallyEtale := by
    letI := (functionFieldPullback f).toAlgebra
    letI : Algebra.IsSeparable Y.functionField X.functionField := hsep
    exact Algebra.FormallyEtale.of_isSeparable Y.functionField X.functionField
  have hc : c.inv.hom.FormallyEtale := by
    letI := c.inv.hom.toAlgebra
    let e : StalkRing (f (genericPoint X)) ≃ₐ[StalkRing (f (genericPoint X))] Y.functionField :=
      AlgEquiv.ofRingEquiv (f := c.symm.commRingCatIsoToRingEquiv) (fun _ ↦ rfl)
    exact Algebra.FormallyEtale.of_equiv e
  have hcomp : (functionFieldPullback f).comp c.inv.hom =
      (f.stalkMap (genericPoint X)).hom := by
    change (c.inv ≫ c.hom ≫ f.stalkMap (genericPoint X)).hom = _
    rw [c.inv_hom_id_assoc]
  change (f.stalkMap (genericPoint X)).hom.FormallyEtale
  rw [← hcomp]
  exact hc.comp hpull

end Generic


section LineMaps

open LineBundleSpecs

variable {X : Scheme.{u}} [IsIntegral X] {M N : X.Modules} (φ : M ⟶ N)

omit [IsIntegral X] in
private theorem stalkLinear_germ {U : X.Opens} (x : X) (hx : x ∈ U) (s : Γ(M, U)) :
    stalkLinear φ x (M.presheaf.germ U x hx s) = N.presheaf.germ U x hx (φ.app U s) :=
  TopCat.Presheaf.stalkFunctor_map_germ_apply U x hx φ.mapPresheaf s

omit [IsIntegral X] in
private lemma sectionFrame_bijective {U : X.Opens} {L : X.Modules}
    (s : Γ(L, U)) (hs : IsIso (sectionMap s)) :
    Function.Bijective (fun r : Γ(X, U) ↦ r • s) := by
  have h := (isIso_sectionMap_iff s).mp hs U le_rfl
  have hi : (homOfLE (le_rfl : U ≤ U)) = 𝟙 U := Subsingleton.elim _ _
  have hs' : LineBundles.restrictSection (homOfLE (le_rfl : U ≤ U)) s = s := by
    change L.presheaf.map (homOfLE (le_rfl : U ≤ U)).op s = s
    rw [hi, op_id]
    exact congrArg (fun a : Γ(L, U) ⟶ Γ(L, U) ↦ a s) (L.presheaf.map_id (op U))
  rwa [hs'] at h

omit [IsIntegral X] in
private lemma exists_section_frames (hM : IsLineBundle M) (hN : IsLineBundle N) (x : X) :
    ∃ (U : X.affineOpens) (_ : x ∈ U.1) (s : Γ(M, U.1)) (t : Γ(N, U.1)),
      IsIso (sectionMap s) ∧ IsIso (sectionMap t) := by
  obtain ⟨V, hxV, ⟨eM⟩, ⟨eN⟩⟩ := LineBundles.commonFrame hM hN x
  obtain ⟨_, ⟨U, hU, rfl⟩, hx, hUV⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open hxV V.isOpen
  let dM := LineBundles.restrictFrame hUV eM
  let dN := LineBundles.restrictFrame hUV eN
  obtain ⟨s, hs⟩ := (LineBundles.sectionsAsMaps X M U).surjective dM.inv
  obtain ⟨t, ht⟩ := (LineBundles.sectionsAsMaps X N U).surjective dN.inv
  exact ⟨⟨U, hU⟩, hx, s, t, hs.symm ▸ dM.isIso_inv, ht.symm ▸ dN.isIso_inv⟩

omit [IsIntegral X] in
private lemma stalkLinear_multiplier {U : X.Opens} {s : Γ(M, U)} {t : Γ(N, U)}
    (hs : IsIso (sectionMap s)) (ht : IsIso (sectionMap t))
    (a : Γ(X, U)) (ha : φ.app U s = a • t) (x : X) (hx : x ∈ U) (r : StalkRing x) :
    stalkLinear φ x (frameStalkEquiv s hs x hx r) =
      frameStalkEquiv t ht x hx (r * X.presheaf.germ U x hx a) := by
  change stalkLinear φ x (r • germ x hx s) = (r * X.presheaf.germ U x hx a) • germ x hx t
  rw [map_smul]
  change r • stalkLinear φ x (M.presheaf.germ U x hx s) = _
  rw [stalkLinear_germ, ha]
  exact (congrArg (r • ·) (PresheafOfModules.germ_smul (R := X.presheaf) N.val x U hx a t)).trans
    (mul_smul r (X.presheaf.germ U x hx a : StalkRing x) (germ x hx t)).symm

private lemma section_multiplier_ne_zero {U : X.Opens} [Nonempty U]
    {s : Γ(M, U)} {t : Γ(N, U)} (hs : IsIso (sectionMap s)) (ht : IsIso (sectionMap t))
    (a : Γ(X, U)) (ha : φ.app U s = a • t)
    (hgen : Function.Injective (stalkLinear φ (genericPoint X))) : a ≠ 0 := by
  have hη : genericPoint X ∈ U := (genericPoint_spec X).mem_open_set_iff U.isOpen |>.mpr
    (by simpa using (inferInstance : Nonempty U))
  intro h
  have eq := stalkLinear_multiplier φ hs ht a ha (genericPoint X) hη 1
  have eq0 := stalkLinear_multiplier φ hs ht a ha (genericPoint X) hη 0
  rw [h, map_zero, mul_zero] at eq
  rw [zero_mul] at eq0
  exact one_ne_zero ((frameStalkEquiv s hs (genericPoint X) hη).injective (hgen (eq.trans eq0.symm)))

private lemma line_map_stalk_injective (hM : IsLineBundle M) (hN : IsLineBundle N)
    (hgen : Function.Injective (stalkLinear φ (genericPoint X))) (x : X) :
    Function.Injective (stalkLinear φ x) := by
  obtain ⟨U, hx, s, t, hs, ht⟩ := exists_section_frames hM hN x
  letI : Nonempty U.1 := ⟨⟨x, hx⟩⟩
  obtain ⟨a, ha⟩ := (sectionFrame_bijective t ht).surjective (φ.app U.1 s)
  have ha0 := section_multiplier_ne_zero φ hs ht a ha.symm hgen
  have hg : X.presheaf.germ U.1 x hx a ≠ 0 := fun h ↦ ha0
    (germ_injective_of_isIntegral X x hx (h.trans (map_zero _).symm))
  let es := frameStalkEquiv s hs x hx
  let et := frameStalkEquiv t ht x hx
  intro m₁ m₂ h
  apply es.symm.injective
  apply mul_right_cancel₀ hg
  apply et.injective
  rw [← stalkLinear_multiplier φ hs ht a ha.symm, ← stalkLinear_multiplier φ hs ht a ha.symm]
  simpa only [es, LinearEquiv.apply_symm_apply] using h


omit [IsIntegral X] in
private lemma line_map_mono (hinj : ∀ x : X, Function.Injective (stalkLinear φ x)) : Mono φ := by
  constructor
  intro L g h he
  apply Scheme.Modules.hom_ext
  intro U
  ext s
  apply TopCat.Presheaf.app_injective_of_stalkFunctor_map_injective
    (F := (SheafOfModules.toSheaf X.ringCatSheaf).obj M) φ.mapPresheaf U (fun x _ ↦ hinj x)
  exact congrArg (fun ψ : L ⟶ N ↦ ψ.app U s) he

private lemma line_map_cokernel_torsion (hM : IsLineBundle M) (hN : IsLineBundle N)
    (hgen : Function.Injective (stalkLinear φ (genericPoint X))) (x : X)
    (v : ModuleStalk N x ⧸ LinearMap.range (stalkLinear φ x)) :
    ∃ a : StalkRing x, a ≠ 0 ∧ a • v = 0 := by
  obtain ⟨U, hx, s, t, hs, ht⟩ := exists_section_frames hM hN x
  letI : Nonempty U.1 := ⟨⟨x, hx⟩⟩
  obtain ⟨a, ha⟩ := (sectionFrame_bijective t ht).surjective (φ.app U.1 s)
  have ha0 := section_multiplier_ne_zero φ hs ht a ha.symm hgen
  let b : StalkRing x := X.presheaf.germ U.1 x hx a
  have hb : b ≠ 0 := fun h ↦ ha0
    (germ_injective_of_isIntegral X x hx (h.trans (map_zero _).symm))
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  obtain ⟨r, rfl⟩ := (frameStalkEquiv t ht x hx).surjective m
  refine ⟨b, hb, ?_⟩
  rw [← Submodule.Quotient.mk_smul, ← map_smul]
  change Submodule.Quotient.mk (frameStalkEquiv t ht x hx (b * r)) = 0
  rw [mul_comm b r, ← stalkLinear_multiplier φ hs ht a ha.symm x hx r]
  exact Submodule.Quotient.mk_eq_zero _ |>.mpr ⟨_, rfl⟩

omit [IsIntegral X] in
private lemma stalk_surjective_iff_isUnit {U : X.Opens} {s : Γ(M, U)} {t : Γ(N, U)}
    (hs : IsIso (sectionMap s)) (ht : IsIso (sectionMap t))
    (a : Γ(X, U)) (ha : φ.app U s = a • t) (x : X) (hx : x ∈ U) :
    Function.Surjective (stalkLinear φ x) ↔ IsUnit (X.presheaf.germ U x hx a) := by
  let es := frameStalkEquiv s hs x hx
  let et := frameStalkEquiv t ht x hx
  let b : StalkRing x := X.presheaf.germ U x hx a
  constructor
  · intro h
    obtain ⟨m, hm⟩ := h (et 1)
    have hh := stalkLinear_multiplier φ hs ht a ha x hx (es.symm m)
    change stalkLinear φ x (es (es.symm m)) = et (es.symm m * b) at hh
    rw [es.apply_symm_apply, hm] at hh
    exact isUnit_iff_exists_inv'.mpr ⟨es.symm m, et.injective hh.symm⟩
  · intro h n
    rcases h with ⟨b', hb'⟩
    refine ⟨es (et.symm n * ↑b'⁻¹), ?_⟩
    rw [stalkLinear_multiplier φ hs ht a ha]
    change et (et.symm n * ↑b'⁻¹ * b) = n
    change (↑b' : StalkRing x) = b at hb'
    rw [← hb', mul_assoc, Units.inv_mul, mul_one, et.apply_symm_apply]

private lemma line_map_finite_support [NoetherianSpace X] (hdim : topologicalKrullDim X = 1)
    (hM : IsLineBundle M) (hN : IsLineBundle N)
    (hgen : Function.Surjective (stalkLinear φ (genericPoint X))) :
    ∃ Z : Set X, Z.Finite ∧ IsClosed Z ∧ (∀ x ∈ Z, IsClosed {x}) ∧
      ∀ x : X, x ∈ Z ↔ Nontrivial (ModuleStalk N x ⧸ LinearMap.range (stalkLinear φ x)) := by
  let Z := {x : X | ¬Function.Surjective (stalkLinear φ x)}
  have hη : genericPoint X ∉ Z := fun h ↦ h hgen
  have hZ : IsClosed Z := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro x hx
    have hsur : Function.Surjective (stalkLinear φ x) := not_not.mp hx
    obtain ⟨U, hxU, s, t, hs, ht⟩ := exists_section_frames hM hN x
    obtain ⟨a, ha⟩ := (sectionFrame_bijective t ht).surjective (φ.app U.1 s)
    have hxD := (X.mem_basicOpen a x hxU).mpr
      ((stalk_surjective_iff_isUnit φ hs ht a ha.symm x hxU).mp hsur)
    refine Filter.mem_of_superset ((X.basicOpen a).isOpen.mem_nhds hxD) ?_
    intro y hy
    have hyU := X.basicOpen_le a hy
    exact fun hyZ ↦ hyZ ((stalk_surjective_iff_isUnit φ hs ht a ha.symm y hyU).mpr
      ((X.mem_basicOpen a y hyU).mp hy))
  obtain ⟨S, hS, hc, hi, hZeq⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hZ
  have hsub (T : Set X) (hT : T ∈ S) : T.Subsingleton := by
    apply irreducibleClosed_subsingleton_of_dimension_one hdim T (hc T hT) (hi T hT)
    intro e
    exact hη (hZeq.symm ▸ Set.mem_sUnion_of_mem (e ▸ Set.mem_univ _) hT)
  refine ⟨Z, ?_, hZ, ?_, ?_⟩
  · rw [hZeq]
    exact hS.sUnion (fun T hT ↦ (hsub T hT).finite)
  · intro x hx
    obtain ⟨T, hT, hxT⟩ := Set.mem_sUnion.mp (hZeq ▸ hx)
    have eq : T = {x} := Set.Subset.antisymm (fun y hy ↦ hsub T hT hy hxT)
      (Set.singleton_subset_iff.mpr hxT)
    exact eq ▸ hc T hT
  · intro x
    change ¬Function.Surjective (stalkLinear φ x) ↔ _
    exact Submodule.Quotient.nontrivial_iff.trans (not_congr LinearMap.range_eq_top) |>.symm

end LineMaps

section LocalEquations

open LineBundleSpecs

variable {X : Scheme.{u}} [IsIntegral X] {M N : X.Modules} (φ : M ⟶ N)

private lemma neg_hasEquation {R : CartierDiv X} {U : X.Opens} {a : X.functionFieldˣ}
    (h : HasEquation R U a) : HasEquation (-R) U a⁻¹ := by
  intro x
  change (R.toMul.val ⟨x.1, trivial⟩)⁻¹ = equationClass x.1 a⁻¹
  rw [h x, map_inv]

private lemma add_hasEquation {D E : CartierDiv X} {U : X.Opens} {a b : X.functionFieldˣ}
    (hD : HasEquation D U a) (hE : HasEquation E U b) : HasEquation (D + E) U (a * b) := by
  intro x
  change D.toMul.val ⟨x.1, trivial⟩ * E.toMul.val ⟨x.1, trivial⟩ = equationClass x.1 (a * b)
  rw [hD x, hE x, map_mul]

private lemma inFractionalStalk_neg_iff {R : CartierDiv X} {U : X.Opens} {a : Γ(X, U)}
    [Nonempty U] (ha : a ≠ 0)
    (hR : HasEquation R U (Units.mk0 (X.germToFunctionField U a)
      (fun h ↦ ha (X.germToFunctionField_injective U (h.trans (map_zero _).symm)))))
    (x : X) (hx : x ∈ U) (b : StalkRing x) :
    InFractionalStalk (-R) x (algebraMap (StalkRing x) X.functionField b) ↔
      (X.presheaf.germ U x hx a : StalkRing x) ∣ b := by
  let u := Units.mk0 (X.germToFunctionField U a)
    (fun h ↦ ha (X.germToFunctionField_injective U (h.trans (map_zero _).symm)))
  have hu := (neg_hasEquation hR) ⟨x, hx⟩
  have he : (↑(u⁻¹)⁻¹ : X.functionField) =
      algebraMap (StalkRing x) X.functionField (X.presheaf.germ U x hx a) := by
    rw [inv_inv, Scheme.algebraMap_germ_eq_germToFunctionField]
    rfl
  constructor
  · intro h
    obtain ⟨r, hr⟩ := h (u⁻¹) hu.symm
    rw [he, ← map_mul] at hr
    exact ⟨r, IsFractionRing.injective (StalkRing x) X.functionField hr⟩
  · rintro ⟨r, rfl⟩
    rw [map_mul, ← he]
    exact fractional_stalk_of_representative (-R) x u⁻¹ hu.symm r

omit [IsIntegral X] in
/-- The coordinate ideal of the range is independent of the chosen target frame. -/
private lemma frame_range_iff {U : X.Opens} {s : Γ(M, U)} {t : Γ(N, U)}
    (hs : IsIso (sectionMap s)) (ht : IsIso (sectionMap t))
    (a : Γ(X, U)) (ha : φ.app U s = a • t) (x : X) (hx : x ∈ U)
    (e : StalkRing x ≃ₗ[StalkRing x] ModuleStalk N x) (b : StalkRing x) :
    e b ∈ LinearMap.range (stalkLinear φ x) ↔
      (X.presheaf.germ U x hx a : StalkRing x) ∣ b := by
  let es := frameStalkEquiv s hs x hx
  let et := frameStalkEquiv t ht x hx
  let i := e.trans et.symm
  have hc (r : StalkRing x) : i r = r * i 1 := by
    conv_lhs => rw [← mul_one r]
    change i (r • (1 : StalkRing x)) = r • i 1
    exact i.map_smul r 1
  have hu : IsUnit (i 1) := by
    obtain ⟨v, hv⟩ := i.surjective 1
    rw [hc] at hv
    exact isUnit_iff_exists_inv'.mpr ⟨v, hv⟩
  have hmem : e b ∈ LinearMap.range (stalkLinear φ x) ↔
      (X.presheaf.germ U x hx a : StalkRing x) ∣ i b := by
    constructor
    · rintro ⟨m, hm⟩
      obtain ⟨r, rfl⟩ := es.surjective m
      have h := stalkLinear_multiplier φ hs ht a ha x hx r
      rw [hm] at h
      exact ⟨r, (et.symm.congr_arg h).trans (by rw [et.symm_apply_apply, mul_comm])⟩
    · rintro ⟨r, hr⟩
      refine ⟨es r, et.symm.injective ?_⟩
      rw [stalkLinear_multiplier φ hs ht a ha x hx r, et.symm_apply_apply]
      exact (mul_comm _ _).trans hr.symm
  rw [hmem, hc, hu.dvd_mul_right]


private lemma hasEquation_of_frame {L : X.Modules} (e : GenericCoordinates L)
    (F : ∀ x : X, FrameAt L x) {U : X.Opens} (z : U) (s : Γ(L, U))
    (hs : IsIso (sectionMap s)) :
    HasEquation (divisorFromFrames e F) U (frameValueUnit e s hs z)⁻¹ := fun y ↦
  frame_equations_agree e (FrameAt.generator (F y.1)) s (FrameAt.isFrame (F y.1)) hs
    ⟨y.1, (FrameAt.mem_open (F y.1))⟩ z ⟨y.1, ⟨(FrameAt.mem_open (F y.1)), y.2⟩⟩

private theorem line_map_divisor [Mono φ] (hM : IsLineBundle M) (hN : IsLineBundle N)
    (hgen : Function.Bijective (stalkLinear φ (genericPoint X))) :
    ∃ R : CartierDiv X, ImageIsTwist φ R ∧
      ∀ (U : X.Opens) [Nonempty U] (s : Γ(M, U)) (t : Γ(N, U)),
        IsIso (sectionMap s) → IsIso (sectionMap t) →
        ∀ (a : Γ(X, U)) (ha : a ≠ 0), φ.app U s = a • t →
          HasEquation R U (Units.mk0 (X.germToFunctionField U a)
            (fun h ↦ ha (X.germToFunctionField_injective U (h.trans (map_zero _).symm)))) := by
  let FM : ∀ x : X, FrameAt M x := fun x ↦ Classical.choice (frameExists hM x)
  let FN : ∀ x : X, FrameAt N x := fun x ↦ Classical.choice (frameExists hN x)
  let Fη := FN (genericPoint X)
  let eN : GenericCoordinates N :=
    (frameStalkEquiv (FrameAt.generator Fη) (FrameAt.isFrame Fη) (genericPoint X) (FrameAt.mem_open Fη)).symm
  let eM : GenericCoordinates M :=
    (LinearEquiv.ofBijective (stalkLinear φ (genericPoint X)) hgen).trans eN
  let DM := divisorFromFrames eM FM
  let DN := divisorFromFrames eN FN
  let R := DN - DM
  have eqn (U : X.Opens) [Nonempty U] (s : Γ(M, U)) (t : Γ(N, U))
      (hs : IsIso (sectionMap s)) (ht : IsIso (sectionMap t))
      (a : Γ(X, U)) (ha : a ≠ 0) (h : φ.app U s = a • t) :
      HasEquation R U (Units.mk0 (X.germToFunctionField U a)
        (fun z ↦ ha (X.germToFunctionField_injective U (z.trans (map_zero _).symm)))) := by
    let z := Classical.choice (inferInstance : Nonempty U)
    let u := frameValueUnit eM s hs z
    let v := frameValueUnit eN t ht z
    have huv : (u : X.functionField) = X.germToFunctionField U a * v := by
      change genericValue eM s z = X.germToFunctionField U a * genericValue eN t z
      have hh : genericValue eM s z = genericValue eN (φ.app U s) z := by
        exact congrArg eN (stalkLinear_germ φ (genericPoint X) (generic_mem z) s)
      rw [hh, h, genericValue_smul]
      exact congrArg (fun c : X.functionField ↦ c * genericValue eN t z)
        (X.algebraMap_germ_eq_germToFunctionField z.2 a)
    have hu : v⁻¹ * u = Units.mk0 (X.germToFunctionField U a)
        (fun z ↦ ha (X.germToFunctionField_injective U (z.trans (map_zero _).symm))) := by
      apply Units.ext
      change (↑v⁻¹ : X.functionField) * ↑u = _
      rw [huv, ← mul_assoc, mul_comm (↑v⁻¹ : X.functionField), mul_assoc, Units.inv_mul, mul_one]
      rfl
    rw [← hu, show R = DN + -DM from sub_eq_add_neg _ _]
    simpa only [inv_inv] using add_hasEquation (hasEquation_of_frame eN FN z t ht)
      (neg_hasEquation (hasEquation_of_frame eM FM z s hs))
  refine ⟨R, ⟨?_, ?_⟩, eqn⟩
  · let aM := genericFractionalHom eM FM
    let aN := genericFractionalHom eN FN
    letI := genericFractionalHom_isIso eM FM
    letI := genericFractionalHom_isIso eN FN
    let m : M ≅ associatedModule DM := asIso aM ≪≫ fractionalModelIso DM
    let n : N ≅ associatedModule DN := asIso aN ≪≫ fractionalModelIso DN
    obtain ⟨tensorIso, _⟩ := CartierAndWeilDivisors.associatedTensor X DN (-R)
    have ee : DN + -R = DM := by dsimp only [R]; abel
    exact ⟨imageMonoIsoSource φ ≪≫ m ≪≫ eqToIso (congrArg associatedModule ee.symm) ≪≫
      tensorIso.symm ≪≫ LineBundles.tensorIso n.symm (Iso.refl _)⟩
  · intro x e b
    obtain ⟨U, hx, s, t, hs, ht⟩ := exists_section_frames hM hN x
    letI : Nonempty U.1 := ⟨⟨x, hx⟩⟩
    obtain ⟨a, ha⟩ := (sectionFrame_bijective t ht).surjective (φ.app U.1 s)
    have ha0 := section_multiplier_ne_zero φ hs ht a ha.symm hgen.1
    exact (frame_range_iff φ hs ht a ha.symm x hx e b).trans
      (inFractionalStalk_neg_iff ha0 (eqn U.1 s t hs ht a ha0 ha.symm) x hx b).symm

end LocalEquations

section CanonicalClass

open LineBundleSpecs

private theorem canonical_class_of_image {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (f : X ⟶ Y) [IsDominant f] {M : Y.Modules} {N : X.Modules}
    (φ : (Scheme.Modules.pullback f).obj M ⟶ N) [Mono φ] {R KX : CartierDiv X}
    {KY : CartierDiv Y} (hR : ImageIsTwist φ R)
    (eX : associatedModule KX ≅ N) (eY : associatedModule KY ≅ M) :
    KX - (CartierAndWeilDivisors.pullbackCartier f KY + R) ∈ (principalCartierHom X).range := by
  let K := CartierAndWeilDivisors.pullbackCartier f KY
  let L := (Scheme.Modules.pullback f).obj M
  letI := pullAssociatedHom_isIso f KY
  let pullIso : associatedModule K ≅ L :=
    (asIso (CartierAndWeilDivisors.pullAssociatedHom f KY)).symm ≪≫
      (Scheme.Modules.pullback f).mapIso eY
  obtain ⟨e, _⟩ := CartierAndWeilDivisors.associatedTensor X KX (-R)
  let t : associatedModule (KX + -R) ≅ associatedModule K :=
    e.symm ≪≫ LineBundles.tensorIso eX (Iso.refl _) ≪≫
      hR.1.some.symm ≪≫ imageMonoIsoSource φ ≪≫ pullIso.symm
  let c := CartierPicard.toPic X
  have eq : c (KX + -R) = c K := by
    rw [CartierPicard.toPic_apply (KX + -R) (CartierAndWeilDivisors.associatedLine X _),
      CartierPicard.toPic_apply K (CartierAndWeilDivisors.associatedLine X _)]
    exact congrArg Additive.ofMul (Quotient.sound (s := lineBundleIso X) ⟨t⟩)
  rw [← CartierPicard.toPic_ker, AddMonoidHom.mem_ker]
  change c (KX - (K + R)) = 0
  rw [show KX - (K + R) = (KX + -R) - K by abel, map_sub, eq, sub_self]

end CanonicalClass

section WeilCoefficients

open LineBundleSpecs

variable {X : Scheme.{u}} [IsIntegral X] {M N : X.Modules} (φ : M ⟶ N)

private lemma eq_generic_or_closed (hdim : topologicalKrullDim X = 1) (x : X) :
    x = genericPoint X ∨ IsClosed {x} := by
  by_cases h : closure {x} = Set.univ
  · exact Or.inl ((genericPoint_spec X).eq h).symm
  · right
    have hs := irreducibleClosed_subsingleton_of_dimension_one hdim _ isClosed_closure
      isIrreducible_singleton.closure h
    have hx : x ∈ closure ({x} : Set X) := subset_closure (Set.mem_singleton x)
    have he : closure ({x} : Set X) = {x} :=
      Set.Subset.antisymm (fun y hy ↦ hs hy hx) subset_closure
    exact he ▸ isClosed_closure

private lemma ord_germToFunctionField [IsLocallyNoetherian X] (x : X) (hx : coheight x = 1)
    {U : X.Opens} [Nonempty U] (hxU : x ∈ U) (a : Γ(X, U)) (h : a ≠ 0) :
    Scheme.ord (X.germToFunctionField U a) x =
      ((Ring.ord (StalkRing x) (X.presheaf.germ U x hxU a)).toNat : ℤ) := by
  haveI : Ring.KrullDimLE 1 (StalkRing x) := krullDimLE_of_coheight_le hx.le
  have ha : X.presheaf.germ U x hxU a ≠ 0 :=
    fun hz ↦ h (germ_injective_of_isIntegral X x hxU (hz.trans (map_zero _).symm))
  have ha' : X.germToFunctionField U a ≠ 0 :=
    fun hz ↦ h (X.germToFunctionField_injective U (hz.trans (map_zero _).symm))
  rw [Scheme.ord_eq_iff hx ha']
  unfold Scheme.ordHom
  rw [← Scheme.algebraMap_germ_eq_germToFunctionField X hxU, Ring.ordFrac_eq_ord _ ha]
  exact Ring.ordMonoidWithZeroHom_eq_coe _
    (mem_nonZeroDivisors_iff_ne_zero.mpr ha)
    (ENat.natCast_toNat (Ring.ord_ne_top (mem_nonZeroDivisors_iff_ne_zero.mpr ha))).symm

private theorem line_map_weil_coefficients [IsLocallyNoetherian X]
    (hM : IsLineBundle M) (hN : IsLineBundle N)
    (hdim : topologicalKrullDim X = 1)
    (hdvr : ∀ x : X, IsClosed {x} → ringKrullDim (StalkRing x) = 1 ∧
      IsDiscreteValuationRing (StalkRing x))
    (hgen : Function.Bijective (stalkLinear φ (genericPoint X))) (R : CartierDiv X)
    (eqn : ∀ (U : X.Opens) [Nonempty U] (s : Γ(M, U)) (t : Γ(N, U)),
        IsIso (sectionMap s) → IsIso (sectionMap t) →
        ∀ (a : Γ(X, U)) (ha : a ≠ 0), φ.app U s = a • t →
          HasEquation R U (Units.mk0 (X.germToFunctionField U a)
            (fun h ↦ ha (X.germToFunctionField_injective U (h.trans (map_zero _).symm))))) :
    ∀ x : X, coefficient φ x ≠ ⊤ ∧
      weilCoefficient (CartierWeilComparison.toWeil X R) x = ((coefficient φ x).toNat : ℤ) := by
  intro x
  obtain rfl | hclosed := eq_generic_or_closed hdim x
  · let x := genericPoint X
    have hzero : coefficient φ x = 0 := by
      unfold coefficient
      rw [LinearMap.range_eq_top.mpr hgen.surjective]
      exact Module.length_eq_zero_iff.mpr inferInstance
    obtain ⟨U, hx, a, ha⟩ := CartierAndWeilDivisors.exists_equation R x
    have hc : coheight x ≠ 1 := by
      intro h
      have hh := ringKrullDim_stalk_eq_coheight x
      rw [h] at hh
      change ringKrullDim X.functionField = 1 at hh
      simp at hh
    rw [hzero, CartierWeilComparison.toWeil_equation ha ⟨x, hx⟩, Scheme.ord_eq_zero_of_coheight_neq_one hc]
    simp
  · obtain ⟨h1, hDVR⟩ := hdvr x hclosed
    letI := hDVR
    have hc : coheight x = 1 := by exact_mod_cast (ringKrullDim_stalk_eq_coheight x).symm.trans h1
    obtain ⟨U, hx, s, t, hs, ht⟩ := exists_section_frames hM hN x
    letI : Nonempty U.1 := ⟨⟨x, hx⟩⟩
    obtain ⟨a, ha⟩ := (sectionFrame_bijective t ht).surjective (φ.app U.1 s)
    have ha0 := section_multiplier_ne_zero φ hs ht a ha.symm hgen.1
    have hgerm := stalkLinear_multiplier φ hs ht a ha.symm x hx 1
    rw [one_mul] at hgerm
    have hcoeff := (localOrder φ x (frameStalkEquiv s hs x hx) (frameStalkEquiv t ht x hx)
      (line_map_stalk_injective φ hM hN hgen.1 x))
    simp only [hgerm, LinearEquiv.symm_apply_apply] at hcoeff
    refine ⟨hcoeff.2.2, ?_⟩
    rw [CartierWeilComparison.toWeil_equation (eqn U.1 s t hs ht a ha0 ha.symm) ⟨x, hx⟩,
      hcoeff.2.1]
    exact ord_germToFunctionField x hc hx a ha0

end WeilCoefficients

section Effective

open LineBundleSpecs

private lemma map_closedPointIdeal {X : Scheme.{u}} (U : X.affineOpens) (x y : X)
    (hx : x ∈ U.1) (hy : IsClosed {y}) :
    letI := Classical.decEq X
    ((Scheme.IdealSheafData.vanishingIdeal (⟨{y}, hy⟩ : Closeds X)).ideal U).map
        (X.presheaf.germ U.1 x hx).hom =
      if x = y then IsLocalRing.maximalIdeal (StalkRing x) else ⊤ := by
  classical
  let p := (U.2.primeIdealOf ⟨x, hx⟩).asIdeal
  letI : Algebra Γ(X, U.1) (StalkRing x) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨x, hx⟩ : U.1)
  letI : IsLocalization.AtPrime (StalkRing x) p := U.2.isLocalization_stalk ⟨x, hx⟩
  simp only [Scheme.IdealSheafData.vanishingIdeal_ideal]
  by_cases hyU : y ∈ U.1
  · let q := U.2.primeIdealOf ⟨y, hyU⟩
    have hpull : U.2.fromSpec ⁻¹' ({y} : Set X) = {q} := by
      have eq : U.2.fromSpec q = y := U.2.fromSpec_primeIdealOf ⟨y, hyU⟩
      ext z
      exact ⟨fun hz ↦ U.2.fromSpec.isOpenEmbedding.injective (hz.trans eq.symm),
        fun hz ↦ (congrArg U.2.fromSpec hz).trans eq⟩
    change (PrimeSpectrum.vanishingIdeal (U.2.fromSpec ⁻¹' ({y} : Set X))).map _ = _
    rw [hpull, PrimeSpectrum.vanishingIdeal_singleton]
    split_ifs with hxy
    · subst y
      exact IsLocalization.AtPrime.map_eq_maximalIdeal p (StalkRing x)
    · apply IsLocalization.AtPrime.map_eq_top_of_not_le (StalkRing x) (p := p)
      intro h
      have hq : q.asIdeal.IsMaximal := U.2.primeIdealOf_isMaximal_of_isClosed ⟨y, hyU⟩ hy
      have heq : q.asIdeal = p := hq.eq_of_le (U.2.primeIdealOf ⟨x, hx⟩).isPrime.ne_top h
      have heq' : q = U.2.primeIdealOf ⟨x, hx⟩ := PrimeSpectrum.ext heq
      apply hxy
      have h := congrArg U.2.fromSpec heq'
      rwa [U.2.fromSpec_primeIdealOf, U.2.fromSpec_primeIdealOf, eq_comm] at h
  · have hpull : U.2.fromSpec ⁻¹' ({y} : Set X) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro z hz
      have hzy : U.2.fromSpec z = y := hz
      apply hyU
      have hzU : U.2.fromSpec z ∈ (U.1 : Set X) := U.2.range_fromSpec ▸ Set.mem_range_self z
      exact hzy ▸ hzU
    have hxy : x ≠ y := fun h ↦ hyU (h ▸ hx)
    change (PrimeSpectrum.vanishingIdeal (U.2.fromSpec ⁻¹' ({y} : Set X))).map _ = _
    rw [hpull, PrimeSpectrum.vanishingIdeal_empty, Ideal.map_top, ite_eq_right hxy]

private lemma span_eq_maximalIdeal_pow_ord {A : Type*} [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] (a : A) (ha : a ≠ 0) :
    Ideal.span {a} = IsLocalRing.maximalIdeal A ^ (Ring.ord A a).toNat := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible A
  obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hπ
  rw [Ideal.span_singleton_mul_left_unit u.isUnit, Ring.ord_mul_of_isUnit_left u.isUnit,
    Ring.ord_pow (mem_nonZeroDivisors_iff_ne_zero.mpr hπ.ne_zero) n, Ring.ord_of_irreducible hπ]
  simp [hπ.maximalIdeal_eq, Ideal.span_singleton_pow]

private def idealAtAffineStalk {X : Scheme.{u}} (U : X.affineOpens) (x : X) (hx : x ∈ U.1) :
    X.IdealSheafData →* Ideal (StalkRing x) where
  toFun I := (I.ideal U).map (X.presheaf.germ U.1 x hx).hom
  map_one' := by
    rw [Ideal.one_eq_top]
    change Ideal.map (X.presheaf.germ U.1 x hx).hom
      ((⊤ : X.IdealSheafData).ideal U) = ⊤
    exact Ideal.map_top (X.presheaf.germ U.1 x hx).hom
  map_mul' I J := Ideal.map_mul _ _ _

private theorem line_map_effective {X : Scheme.{u}} [IsIntegral X] {M N : X.Modules}
    (φ : M ⟶ N) (hM : IsLineBundle M) (hN : IsLineBundle N)
    (hdvr : ∀ x : X, IsClosed {x} → IsDiscreteValuationRing (StalkRing x))
    (hgen : Function.Injective (stalkLinear φ (genericPoint X)))
    (Z : Set X) (hfin : Z.Finite) (hclosed : ∀ x ∈ Z, IsClosed {x})
    (hsupp : ∀ x : X, x ∈ Z ↔ Nontrivial (ModuleStalk N x ⧸ LinearMap.range (stalkLinear φ x))) :
    ∃ E : EffectiveCartier X,
      ∀ (U : X.affineOpens) (s : Γ(M, U.1)) (t : Γ(N, U.1)),
        IsIso (sectionMap s) → IsIso (sectionMap t) →
        ∀ (a : Γ(X, U.1)), φ.app U.1 s = a • t → E.val.ideal U = Ideal.span {a} := by
  classical
  letI := hfin.fintype
  let J (z : Z) := Scheme.IdealSheafData.vanishingIdeal (⟨{z.1}, hclosed z.1 z.2⟩ : Closeds X)
  let I : X.IdealSheafData := ∏ z : Z, J z ^ (coefficient φ z.1).toNat
  have hprod (U : X.affineOpens) (x : X) (hx : x ∈ U.1) :
      idealAtAffineStalk U x hx I =
        if x ∈ Z then IsLocalRing.maximalIdeal (StalkRing x) ^ (coefficient φ x).toNat else ⊤ := by
    dsimp only [I]
    rw [map_prod]
    simp only [map_pow]
    have hmap (z : Z) : idealAtAffineStalk U x hx (J z) =
        if x = z.1 then IsLocalRing.maximalIdeal (StalkRing x) else ⊤ :=
      map_closedPointIdeal U x z.1 hx (hclosed z.1 z.2)
    simp only [hmap]
    split_ifs with h
    · let z : Z := ⟨x, h⟩
      have hz : z ∈ (Finset.univ : Finset Z) := Finset.mem_univ _
      rw [Finset.prod_eq_single_of_mem z hz]
      · simp [z]
      · intro y _ hy
        have hxy : x ≠ y.1 := fun e ↦ hy (Subtype.ext e.symm)
        simp [hxy]
    · have hn (z : Z) : x ≠ z.1 := fun e ↦ h (e ▸ z.2)
      simp [hn, ← Ideal.one_eq_top]
  have hspan (U : X.affineOpens) (s : Γ(M, U.1)) (t : Γ(N, U.1))
      (hs : IsIso (sectionMap s)) (ht : IsIso (sectionMap t))
      (a : Γ(X, U.1)) (ha : φ.app U.1 s = a • t) : I.ideal U = Ideal.span {a} := by
    apply U.2.ideal_ext_iff.mpr
    intro x hx
    letI : Nonempty U.1 := ⟨⟨x, hx⟩⟩
    let b : StalkRing x := X.presheaf.germ U.1 x hx a
    change idealAtAffineStalk U x hx I = (Ideal.span {a}).map (X.presheaf.germ U.1 x hx).hom
    rw [hprod, Ideal.map_span, Set.image_singleton]
    change _ = Ideal.span {b}
    by_cases hxZ : x ∈ Z
    · letI := hdvr x (hclosed x hxZ)
      have hgerm := stalkLinear_multiplier φ hs ht a ha x hx 1
      rw [one_mul] at hgerm
      have hh := localOrder φ x (frameStalkEquiv s hs x hx) (frameStalkEquiv t ht x hx)
        (line_map_stalk_injective φ hM hN hgen x)
      simp only [hgerm, LinearEquiv.symm_apply_apply] at hh
      rw [ite_eq_left hxZ, hh.2.1]
      exact (span_eq_maximalIdeal_pow_ord b hh.1).symm
    · rw [ite_eq_right hxZ, eq_comm, Ideal.span_singleton_eq_top]
      apply (stalk_surjective_iff_isUnit φ hs ht a ha x hx).mp
      by_contra hn
      exact hxZ ((hsupp x).mpr (Submodule.Quotient.nontrivial_iff.mpr
        (fun h ↦ hn (LinearMap.range_eq_top.mp h))))
  refine ⟨⟨I, ?_⟩, hspan⟩
  intro x
  obtain ⟨U, hx, s, t, hs, ht⟩ := exists_section_frames hM hN x
  letI : Nonempty U.1 := ⟨⟨x, hx⟩⟩
  obtain ⟨a, ha⟩ := (sectionFrame_bijective t ht).surjective (φ.app U.1 s)
  exact ⟨U, hx, a, mem_nonZeroDivisors_iff_ne_zero.mpr
    (section_multiplier_ne_zero φ hs ht a ha.symm hgen), hspan U s t hs ht a ha.symm⟩

end Effective

section Comparisons

open Specs.SchemeFoundations.RelativeDifferentialSheaf
open LineBundleSpecs (IsLineBundle sectionMap)
open CommRingCat.KaehlerDifferential (d)
open scoped TensorProduct

/-- Changing the base by an isomorphism preserves the normalized universal differential. -/
private theorem kaehler_base_iso {A A' B : CommRingCat.{u}} (e : A ≅ A') (f : A' ⟶ B) :
    ∃ j : CommRingCat.KaehlerDifferential (e.hom ≫ f) ≅ CommRingCat.KaehlerDifferential f,
      ∀ b : B, j.hom (d (f := e.hom ≫ f) b) = d (f := f) b := by
  let C := CommRingCat.KaehlerDifferential (e.hom ≫ f)
  let C' := CommRingCat.KaehlerDifferential f
  let δ : C'.Derivation (e.hom ≫ f) :=
    ModuleCat.Derivation.mk (d (f := f))
      (CommRingCat.KaehlerDifferential.D f).d_add
      (CommRingCat.KaehlerDifferential.D f).d_mul
      (fun a ↦ (CommRingCat.KaehlerDifferential.D f).d_map (e.hom a))
  let δ' : C.Derivation f :=
    ModuleCat.Derivation.mk (d (f := e.hom ≫ f))
      (CommRingCat.KaehlerDifferential.D (e.hom ≫ f)).d_add
      (CommRingCat.KaehlerDifferential.D (e.hom ≫ f)).d_mul
      (fun a ↦ by
        obtain ⟨a, rfl⟩ := (ConcreteCategory.bijective_of_isIso e.hom).surjective a
        exact (CommRingCat.KaehlerDifferential.D (e.hom ≫ f)).d_map a)
  have hd (b : B) : δ.desc (d (f := e.hom ≫ f) b) = d (f := f) b := δ.desc_d b
  have hd' (b : B) : δ'.desc (d (f := f) b) = d (f := e.hom ≫ f) b := δ'.desc_d b
  refine ⟨⟨δ.desc, δ'.desc, ?_, ?_⟩, hd⟩
  · apply CommRingCat.KaehlerDifferential.ext
    intro b
    change δ'.desc (δ.desc (d (f := e.hom ≫ f) b)) = _
    exact (congrArg δ'.desc (hd b)).trans (hd' b)
  · apply CommRingCat.KaehlerDifferential.ext
    intro b
    change δ.desc (δ'.desc (d (f := f) b)) = _
    exact (congrArg δ.desc (hd' b)).trans (hd b)

private theorem affine_differentials_over_field {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) (U : X.Opens) (hU : IsAffineOpen U) :
    letI := chartAlgebra p U
    ∃ e : Ω[Γ(X, U)⁄k] ≃ₗ[Γ(X, U)]
        PresheafOfModulesOfCommRing.obj (R := X.presheaf) (relativeDifferentials p).val (op U),
      ∀ b : Γ(X, U), e (KaehlerDifferential.D k Γ(X, U) b) = (relativeDifferential p).d b := by
  letI := chartAlgebra p U
  let φ := p.appLE ⊤ U (by simp)
  obtain ⟨i, hi⟩ := kaehler_base_iso (Scheme.ΓSpecIso (.of k)).symm φ
  obtain ⟨j, hj⟩ := QuasiCoherentDifferentials.affine_sections p U ⊤ hU
    (isAffineOpen_top _) (by simp)
  refine ⟨(i ≪≫ j).toLinearEquiv, fun b ↦ ?_⟩
  change j.hom (i.hom (KaehlerDifferential.D k Γ(X, U) b)) = _
  exact (congrArg j.hom (hi b)).trans (hj b)

private theorem chart_scalarTower {k : Type u} [Field k] {X Y : Scheme.{u}} (f : X ⟶ Y)
    (p : Y ⟶ Spec (.of k)) (U : X.Opens) (V : Y.Opens) (h : U ≤ f ⁻¹ᵁ V) :
    letI := chartAlgebra p V
    letI := chartAlgebra (f ≫ p) U
    letI := (f.appLE V U h).hom.toAlgebra
    IsScalarTower k Γ(Y, V) Γ(X, U) := by
  letI := chartAlgebra p V
  letI := chartAlgebra (f ≫ p) U
  letI := (f.appLE V U h).hom.toAlgebra
  apply IsScalarTower.of_algebraMap_eq'
  change ((Scheme.ΓSpecIso (.of k)).inv ≫ (f ≫ p).appLE ⊤ U (by simp)).hom =
    (((Scheme.ΓSpecIso (.of k)).inv ≫ p.appLE ⊤ V (by simp)) ≫ f.appLE V U h).hom
  exact congrArg CommRingCat.Hom.hom (by rw [Category.assoc,
    Scheme.Hom.appLE_comp_appLE f p ⊤ V U (by simp) h])

private theorem pullbackOnTop_fromSpec {X : Scheme.{u}} {M : X.Modules}
    {U : X.Opens} (hU : IsAffineOpen U) (s : Γ(M, U)) :
    ((Scheme.Modules.restrictFunctorIsoPullback hU.fromSpec).hom.app M).app ⊤
      ((affineSectionEquiv M hU).symm s) =
      pullbackOnTop hU.fromSpec s (fun x _ ↦ (show hU.fromSpec x ∈ (U : Set X) from hU.range_fromSpec ▸ Set.mem_range_self x)) := by
  let i := hU.fromSpec
  have hi : (⊤ : (Spec Γ(X, U)).Opens) ≤ i ⁻¹ᵁ U := by
    intro x _
    exact (show i x ∈ (U : Set X) from hU.range_fromSpec ▸ Set.mem_range_self x)
  let j : (⊤ : (Spec Γ(X, U)).Opens) ⟶ i ⁻¹ᵁ U := homOfLE hi
  let b := (Scheme.Modules.restrictFunctorIsoPullback i).hom.app M
  let t := LineBundleSpecs.restrictSection (M := M) (homOfLE (i.image_preimage_le U)) s
  have h := restrictPullbackSection_hom i M U s
  have hn := PresheafOfModules.naturality_apply b.val j.op t
  have hsec : (affineSectionEquiv M hU).symm s = (M.restrict i).presheaf.map j.op t := by
    apply (affineSectionEquiv M hU).injective
    rw [LinearEquiv.apply_symm_apply, affineSectionEquiv_apply]
    change s = M.presheaf.map _ (M.presheaf.map _ (M.presheaf.map _ s))
    simp only [← M.presheaf.map_comp_apply]
    have hEq (z : U ⟶ U) : M.presheaf.map z.op s = s := by
      rw [Subsingleton.elim z (𝟙 U), op_id]
      exact congrArg (fun v : Γ(M, U) ⟶ Γ(M, U) ↦ v s) (M.presheaf.map_id (op U))
    exact (hEq _).symm
  exact (congrArg (b.app ⊤) hsec).trans
    (hn.trans (congrArg (LineBundleSpecs.restrictSection j) h))

private theorem affine_pullback_pullbackSection {X Y : Scheme.{u}} (f : X ⟶ Y)
    (M : Y.Modules) {U : X.Opens} {V : Y.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (h : U ≤ f ⁻¹ᵁ V) :
    let g := Spec.map (f.appLE V U h)
    ∃ b : ((Scheme.Modules.pullback f).obj M).restrict hU.fromSpec ≅
      (Scheme.Modules.pullback g).obj (M.restrict hV.fromSpec),
      ∀ s : Γ(M, V),
        b.hom.app ⊤
          ((affineSectionEquiv ((Scheme.Modules.pullback f).obj M) hU).symm
            (LineBundleSpecs.restrictSection (homOfLE h) (LineBundles.pullbackSection f s))) =
          LineBundles.pullbackSection g ((affineSectionEquiv M hV).symm s) := by
  let i := hU.fromSpec
  let j := hV.fromSpec
  let g := Spec.map (f.appLE V U h)
  have hi (x : Spec Γ(X, U)) : i x ∈ (U : Set X) := hU.range_fromSpec ▸ Set.mem_range_self x
  have hj (y : Spec Γ(Y, V)) : j y ∈ (V : Set Y) := hV.range_fromSpec ▸ Set.mem_range_self y
  let e := IsAffineOpen.SpecMap_appLE_fromSpec f hV hU h
  let R := Scheme.Modules.restrictFunctorIsoPullback i
  let T := Scheme.Modules.restrictFunctorIsoPullback j
  let E := (Scheme.Modules.pullbackComp i f).app M
  let F := (Scheme.Modules.pullbackCongr e.symm).app M
  let G := (Scheme.Modules.pullbackComp g j).symm.app M
  refine ⟨R.app _ ≪≫ E ≪≫ F ≪≫ G ≪≫ (Scheme.Modules.pullback g).mapIso (T.symm.app M),
    fun s ↦ ?_⟩
  let a := pullbackOnTop (i ≫ f) s (fun x _ ↦ h (hi x))
  let b := pullbackOnTop (g ≫ j) s (fun x _ ↦ hj (g x))
  let c := LineBundles.pullbackSection g (pullbackOnTop j s (fun y _ ↦ hj y))
  let s' : Γ((Scheme.Modules.pullback f).obj M, U) :=
    LineBundleSpecs.restrictSection (homOfLE h) (LineBundles.pullbackSection f s)
  have h₁ : E.hom.app ⊤ ((R.hom.app _).app ⊤
      ((affineSectionEquiv ((Scheme.Modules.pullback f).obj M) hU).symm s')) = a := by
    rw [pullbackOnTop_fromSpec hU]
    dsimp only [pullbackOnTop, s']
    rw [pullbackSection_res]
    let q : (⊤ : (Spec Γ(X, U)).Opens) ⟶ (i ≫ f) ⁻¹ᵁ V :=
      homOfLE (fun x _ ↦ h (hi x))
    let j' : (⊤ : (Spec Γ(X, U)).Opens) ⟶ i ⁻¹ᵁ U := homOfLE (fun x _ ↦ hi x)
    have hq : j' ≫ (Opens.map i.base).map (homOfLE h) = q := Subsingleton.elim _ _
    change E.hom.app ⊤ (LineBundles.restrictSection j'
      (LineBundles.restrictSection ((Opens.map i.base).map (homOfLE h))
        (LineBundles.pullbackSection i (LineBundles.pullbackSection f s)))) = _
    rw [LineBundles.restrictSection_comp, hq]
    exact (PresheafOfModules.naturality_apply E.hom.val q.op _).trans
      (congrArg (LineBundleSpecs.restrictSection q) (pullbackSection_comp_hom i f V s))
  have h₂ : F.hom.app ⊤ a = b := pullbackOnTop_congr e.symm s _ _
  have h₃ : G.hom.app ⊤ b = c := by
    have hc := pullbackOnTop_comp g j s (fun y _ ↦ hj y)
    exact (congrArg (G.hom.app ⊤) hc.symm).trans (congr($(G.inv_hom_id).app ⊤ c))
  have h₄ : ((Scheme.Modules.pullback g).map (T.inv.app M)).app ⊤ c =
      LineBundles.pullbackSection g ((affineSectionEquiv M hV).symm s) := by
    have ht := pullbackOnTop_fromSpec hV s
    have hi' : (T.inv.app M).app ⊤ (pullbackOnTop j s (fun y _ ↦ hj y)) =
        (affineSectionEquiv M hV).symm s :=
      (congrArg ((T.inv.app M).app ⊤) ht.symm).trans
        (congr($(T.hom_inv_id_app M).app ⊤ ((affineSectionEquiv M hV).symm s)))
    exact (pullbackSection_map g (T.inv.app M) ⊤ _).trans
      (congrArg (LineBundles.pullbackSection g) hi')
  exact (congrArg _ ((congrArg (G.hom.app ⊤)
    ((congrArg (F.hom.app ⊤) h₁).trans h₂)).trans h₃)).trans h₄

private theorem spec_pullback_top {A B : CommRingCat.{u}} (φ : A ⟶ B)
    (M : (Spec A).Modules) (hM : M.IsQuasicoherent) :
    letI := φ.hom.toAlgebra
    let g := Spec.map φ
    ∃ e : B ⊗[A] moduleSpecΓFunctor.obj M ≃ₗ[B]
        moduleSpecΓFunctor.obj ((Scheme.Modules.pullback g).obj M),
      ∀ m : moduleSpecΓFunctor.obj M, e (1 ⊗ₜ m) = LineBundles.pullbackSection g (U := ⊤) m := by
  letI := φ.hom.toAlgebra
  let g := Spec.map φ
  let G := moduleSpecΓFunctor (R := B)
  let H := Scheme.Modules.pullback g
  let P := moduleSpecΓFunctor.obj M
  let N := (ModuleCat.extendScalars φ.hom).obj P
  let c := M.fromTildeΓ
  letI : IsIso c := (isQuasicoherent_iff_isIso_fromTildeΓ M).mp hM
  obtain ⟨bc, hbc⟩ := AssociatedAffineSheaves.module_pullback.{u}
  let a := Scheme.Modules.pullbackPushforwardAdjunction g
  let j := (bc A B φ).app P
  let b := H.mapIso (asIso c).symm ≪≫ j
  let e := tilde.isoTop N ≪≫ G.mapIso b.symm
  refine ⟨e.toLinearEquiv, fun m ↦ ?_⟩
  have hb : a.homEquiv _ _ b.hom = (asIso c).inv ≫ a.homEquiv _ _ j.hom := by
    change a.homEquiv _ _ (H.map (asIso c).inv ≫ j.hom) = _
    exact a.homEquiv_naturality_left _ _
  have hunit : c ≫ a.unit.app M ≫ (Scheme.Modules.pushforward g).map b.hom =
      a.homEquiv _ _ j.hom := by
    rw [← a.homEquiv_unit, hb, ← Category.assoc]
    change ((asIso c).hom ≫ (asIso c).inv) ≫ _ = _
    rw [Iso.hom_inv_id, Category.id_comp]
    rfl
  have hglobal : c.app ⊤ (tilde.toOpen P ⊤ m) = m := by
    have h := congrArg (fun z ↦ z m) (Scheme.Modules.toOpen_fromTildeΓ_app M ⊤)
    change c.app ⊤ (tilde.toOpen P ⊤ m) = (modulesSpecToSheaf.obj M).obj.map (𝟙 (op ⊤)) m at h
    exact h.trans (congrArg (fun z : P ⟶ P ↦ z m) ((modulesSpecToSheaf.obj M).obj.map_id (op ⊤)))
  have happ : b.hom.app ⊤ (LineBundles.pullbackSection g (U := ⊤) m) =
      tilde.toOpen N ⊤ ((1 : B) ⊗ₜ[A] m) := by
    have eq := (congrArg (fun z ↦ z.app ⊤ (tilde.toOpen P ⊤ m)) hunit).trans (hbc A B φ P m)
    change b.hom.app ⊤ (LineBundles.pullbackSection g (c.app ⊤ (tilde.toOpen P ⊤ m))) = _ at eq
    rwa [hglobal] at eq
  apply (ConcreteCategory.bijective_of_isIso (G.map b.hom)).injective
  change (G.map b.hom) ((G.map b.inv) (tilde.toOpen N ⊤ ((1 : B) ⊗ₜ[A] m))) = _
  rw [← ConcreteCategory.comp_apply, ← G.map_comp, b.inv_hom_id, G.map_id]
  exact happ.symm

private theorem affine_pullback_sections {X Y : Scheme.{u}} (f : X ⟶ Y)
    (M : Y.Modules) (hM : M.IsQuasicoherent) {U : X.Opens} {V : Y.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (h : U ≤ f ⁻¹ᵁ V) :
    letI := (f.appLE V U h).hom.toAlgebra
    ∃ e : Γ(X, U) ⊗[Γ(Y, V)] Γ(M, V) ≃ₗ[Γ(X, U)] Γ((Scheme.Modules.pullback f).obj M, U),
      ∀ s : Γ(M, V), e (1 ⊗ₜ s) =
        LineBundleSpecs.restrictSection (homOfLE h) (LineBundles.pullbackSection f s) := by
  let φ := f.appLE V U h
  letI := φ.hom.toAlgebra
  let g := Spec.map φ
  let F := M.restrict hV.fromSpec
  let P := (Scheme.Modules.pullback f).obj M
  letI := hM
  obtain ⟨e, he⟩ := spec_pullback_top φ F inferInstance
  obtain ⟨b, hb⟩ := affine_pullback_pullbackSection f M hU hV h
  let α := affineSectionEquiv M hV
  let β := affineSectionEquiv P hU
  let d := ((moduleSpecΓFunctor (R := Γ(X, U))).mapIso b).toLinearEquiv
  refine ⟨(α.symm.baseChange Γ(Y, V) Γ(X, U)).trans (e.trans (d.symm.trans β)), fun s ↦ ?_⟩
  simp only [LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul]
  apply β.symm.injective
  rw [β.symm_apply_apply]
  apply d.injective
  rw [LinearEquiv.apply_symm_apply]
  exact (he (α.symm s)).trans (hb s).symm

private theorem differential_tensor_ext {k A B P : Type*}
    [CommRing k] [CommRing A] [CommRing B] [Algebra k A] [Algebra A B]
    [AddCommGroup P] [Module B P]
    {g h : B ⊗[A] Ω[A⁄k] →ₗ[B] P}
    (H : ∀ a : A, g (1 ⊗ₜ KaehlerDifferential.D k A a) =
      h (1 ⊗ₜ KaehlerDifferential.D k A a)) : g = h := by
  letI : Module A P := Module.compHom P (algebraMap A B)
  letI : IsScalarTower A B P := IsScalarTower.of_algebraMap_smul (fun _ _ ↦ rfl)
  apply TensorProduct.AlgebraTensorModule.ext
  intro b m
  have hm : m ∈ Submodule.span A (Set.range (KaehlerDifferential.D k A)) := by
    rw [KaehlerDifferential.span_range_derivation]
    trivial
  have hmul : (b ⊗ₜ[A] m) = b • ((1 : B) ⊗ₜ[A] m) := by
    rw [TensorProduct.smul_tmul']
    simp
  rw [hmul, g.map_smul, h.map_smul]
  apply congrArg (b • ·)
  clear hmul
  induction hm using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨a, rfl⟩ := ha
    exact H a
  | zero => simp
  | add m₁ m₂ _ _ h₁ h₂ => rw [TensorProduct.tmul_add, map_add, map_add, h₁, h₂]
  | smul r m _ ih =>
    have eq : (1 : B) ⊗ₜ[A] (r • m) =
        algebraMap A B r • ((1 : B) ⊗ₜ[A] m : B ⊗[A] Ω[A⁄k]) := by
      rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul']
      exact congrArg (fun z : B ↦ z ⊗ₜ[A] m) (Algebra.smul_def r (1 : B))
    rw [eq, map_smul, map_smul, ih]

private theorem differential_affine_comparison {k : Type u} [Field k] {X Y : Scheme.{u}}
    (f : X ⟶ Y) (p : Y ⟶ Spec (.of k))
    (df : (Scheme.Modules.pullback f).obj (relativeDifferentials p) ⟶
      relativeDifferentials (f ≫ p)) (hdf : IsDifferential f p df)
    (U : X.Opens) (V : Y.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (h : U ≤ f ⁻¹ᵁ V) : AffineComparison f p df U V h := by
  let A := Γ(Y, V)
  let B := Γ(X, U)
  letI := chartAlgebra p V
  letI := chartAlgebra (f ≫ p) U
  letI := (f.appLE V U h).hom.toAlgebra
  let tower := chart_scalarTower f p U V h
  letI := tower
  let M := relativeDifferentials p
  let N := relativeDifferentials (f ≫ p)
  let P := (Scheme.Modules.pullback f).obj M
  let adj := Scheme.Modules.pullbackPushforwardAdjunction f
  obtain ⟨c, hc⟩ := affine_differentials_over_field p V hV
  obtain ⟨c', hc'⟩ := affine_differentials_over_field (f ≫ p) U hU
  obtain ⟨b, hb⟩ := affine_pullback_sections f M (QuasiCoherentDifferentials.quasicoherent p) hU hV h
  let e := (c.baseChange A B).trans b
  have he (a : A) : e (1 ⊗ₜ KaehlerDifferential.D k A a) =
      LineBundleSpecs.restrictSection (homOfLE h) (LineBundles.pullbackSection (M := M) f ((relativeDifferential p).d a)) := by
    change b ((c.baseChange A B) (1 ⊗ₜ KaehlerDifferential.D k A a)) = _
    rw [LinearEquiv.baseChange_tmul, hc]
    exact hb _
  refine ⟨tower, e, c', he, hc', ?_⟩
  let F : B ⊗[A] Ω[A⁄k] →ₗ[B] Γ(N, U) := (df.val.app (op U)).hom.comp e.toLinearMap
  let G : B ⊗[A] Ω[A⁄k] →ₗ[B] Γ(N, U) := c'.toLinearMap.comp (KaehlerDifferential.mapBaseChange k A B)
  have hFG : F = G := by
    apply differential_tensor_ext
    intro a
    let m : Γ(M, V) := (relativeDifferential p).d a
    have hu := hdf V a
    rw [adj.homEquiv_unit] at hu
    change df.app (f ⁻¹ᵁ V) (LineBundles.pullbackSection f m) =
      (relativeDifferential (f ≫ p)).d (f.app V a) at hu
    change df.val.app (op U) (e (1 ⊗ₜ KaehlerDifferential.D k A a)) =
      c' (KaehlerDifferential.mapBaseChange k A B (1 ⊗ₜ KaehlerDifferential.D k A a))
    rw [he, KaehlerDifferential.mapBaseChange_tmul, one_smul, KaehlerDifferential.map_D, hc']
    have hn := PresheafOfModules.naturality_apply df.val (homOfLE h).op
      (LineBundles.pullbackSection f m)
    change df.val.app (op U) (LineBundleSpecs.restrictSection (homOfLE h)
       (LineBundles.pullbackSection f m)) =
      N.val.map (homOfLE h).op (df.app (f ⁻¹ᵁ V) (LineBundles.pullbackSection f m)) at hn
    exact hn.trans ((congrArg (fun z : Γ(N, f ⁻¹ᵁ V) ↦ N.val.map (homOfLE h).op z) hu).trans
      ((relativeDifferential (f ≫ p)).d_map (homOfLE h).op (f.app V a)).symm)
  exact fun m ↦ congrArg (fun v : B ⊗[A] Ω[A⁄k] →ₗ[B] Γ(N, U) ↦ v m) hFG

private theorem isIso_field_to_stalk {k : Type u} [Field k] (y : Spec (.of k)) :
    IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫
      (Spec (.of k)).presheaf.germ ⊤ y trivial) := by
  have eq : y = IsLocalRing.closedPoint (CommRingCat.of k) := Subsingleton.elim _ _
  subst y
  rw [← ΓSpecIso_hom_stalkClosedPointIso_inv, Iso.inv_hom_id_assoc]
  infer_instance

private theorem stalk_differentials_over_field {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) (x : X) :
    letI := pointAlgebra p x
    ∃ e : Ω[StalkRing x⁄k] ≃ₗ[StalkRing x] ModuleStalk (relativeDifferentials p) x,
      ∀ (U : X.Opens) (hx : x ∈ U) (b : Γ(X, U)),
        e (KaehlerDifferential.D k (StalkRing x) (X.presheaf.germ U x hx b)) =
          (relativeDifferentials p).presheaf.germ U x hx ((relativeDifferential p).d b) := by
  letI := pointAlgebra p x
  letI := isIso_field_to_stalk (p x)
  let i := asIso ((Scheme.ΓSpecIso (.of k)).inv ≫
    (Spec (.of k)).presheaf.germ ⊤ (p x) trivial)
  let r : CommRingCat.of k ⟶ StalkRing x :=
    (Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop ≫ X.presheaf.germ ⊤ x trivial
  have hi : i.hom ≫ p.stalkMap x = r := by
    change ((Scheme.ΓSpecIso (.of k)).inv ≫
      (Spec (.of k)).presheaf.germ ⊤ (p x) trivial) ≫ p.stalkMap x = _
    rw [Category.assoc, p.germ_stalkMap]
    rfl
  have hc : ∃ j : CommRingCat.KaehlerDifferential r ≅ CommRingCat.KaehlerDifferential (p.stalkMap x),
      ∀ b, j.hom (d (f := r) b) = d (f := p.stalkMap x) b := by
    rw [← hi]
    exact kaehler_base_iso i (p.stalkMap x)
  obtain ⟨j, hj⟩ := hc
  let a := differentialStalkComparison p x
  refine ⟨(j ≪≫ a.symm).toLinearEquiv, fun U hx b ↦ ?_⟩
  apply a.toLinearEquiv.injective
  change a.hom (a.inv (j.hom (d (f := r) (X.presheaf.germ U x hx b)))) = _
  rw [a.inv_hom_id_apply, hj]
  exact (differentialStalkComparison_d p x U hx b).symm

private theorem point_scalarTower {k : Type u} [Field k] {X Y : Scheme.{u}} (f : X ⟶ Y)
    (p : Y ⟶ Spec (.of k)) (x : X) :
    letI := pointAlgebra p (f x)
    letI := pointAlgebra (f ≫ p) x
    letI := (f.stalkMap x).hom.toAlgebra
    IsScalarTower k (StalkRing (f x)) (StalkRing x) := by
  letI := pointAlgebra p (f x)
  letI := pointAlgebra (f ≫ p) x
  letI := (f.stalkMap x).hom.toAlgebra
  apply IsScalarTower.of_algebraMap_eq'
  change ((Scheme.ΓSpecIso (.of k)).inv ≫ (f ≫ p).appTop ≫ X.presheaf.germ ⊤ x trivial).hom =
    (((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop ≫ Y.presheaf.germ ⊤ (f x) trivial) ≫
      f.stalkMap x).hom
  apply congrArg CommRingCat.Hom.hom
  simp only [Category.assoc, Scheme.Hom.comp_appTop, f.germ_stalkMap]
  rfl

private def pullbackSectionStalkAddHom {X Y : Scheme.{u}} (f : X ⟶ Y)
    (M : Y.Modules) (x : X) :
    ModuleStalk M (f x) →+ ModuleStalk ((Scheme.Modules.pullback f).obj M) x :=
  let a := Scheme.Modules.pullbackPushforwardAdjunction f
  let P := (Scheme.Modules.pullback f).obj M
  (((TopCat.Presheaf.stalkFunctor Ab (f x)).map (a.unit.app M).mapPresheaf) ≫
    TopCat.Presheaf.stalkPushforward Ab f.base P.presheaf x).hom

private lemma pullbackSectionStalk_germ {X Y : Scheme.{u}} (f : X ⟶ Y)
    {M : Y.Modules} (x : X) {V : Y.Opens} (hv : f x ∈ V) (m : Γ(M, V)) :
    pullbackSectionStalkAddHom f M x (M.presheaf.germ V (f x) hv m) =
      ((Scheme.Modules.pullback f).obj M).presheaf.germ (f ⁻¹ᵁ V) x hv
        (LineBundles.pullbackSection f m) := by
  let N := (Scheme.Modules.pullback f).obj M
  let a : M ⟶ (Scheme.Modules.pushforward f).obj N :=
    (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M
  let a' : M.presheaf ⟶ (TopCat.Presheaf.pushforward Ab f.base).obj N.presheaf := a.mapPresheaf
  let j := TopCat.Presheaf.stalkPushforward Ab f.base N.presheaf x
  change j ((TopCat.Presheaf.stalkFunctor Ab (f x)).map a'
    (M.presheaf.germ V (f x) hv m)) = _
  calc
    _ = j (((TopCat.Presheaf.pushforward Ab f.base).obj N.presheaf).germ V (f x) hv
        (a'.app (op V) m)) :=
      congrArg j (TopCat.Presheaf.stalkFunctor_map_germ_apply V (f x) hv a' m)
    _ = _ := congrArg (fun g ↦ g (a.app V m))
      (TopCat.Presheaf.stalkPushforward_germ Ab f.base N.presheaf V x hv)

private def pullbackSectionStalk {X Y : Scheme.{u}} (f : X ⟶ Y) (M : Y.Modules) (x : X) :
    ModuleStalk M (f x) →ₛₗ[(f.stalkMap x).hom] ModuleStalk ((Scheme.Modules.pullback f).obj M) x where
  __ := pullbackSectionStalkAddHom f M x
  map_smul' r m := by
    obtain ⟨V, hv, r, m, rfl, rfl⟩ := common_germs (f x) M.presheaf r m
    let N := (Scheme.Modules.pullback f).obj M
    let b := pullbackSectionStalkAddHom f M x
    let z : StalkRing x := f.stalkMap x (Y.presheaf.germ V (f x) hv r)
    change b (Y.presheaf.germ V (f x) hv r • M.presheaf.germ V (f x) hv m) =
      z • b (M.presheaf.germ V (f x) hv m)
    have h : LineBundles.pullbackSection f (r • m) =
        (f.app V r) • LineBundles.pullbackSection f m :=
      ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).val.app (op V) |>.hom.map_smul r m
    calc
      _ = b (M.presheaf.germ V (f x) hv (r • m)) := congrArg b
        (PresheafOfModules.germ_smul (R := Y.presheaf) M.val (f x) V hv r m).symm
      _ = N.presheaf.germ (f ⁻¹ᵁ V) x hv (LineBundles.pullbackSection f (r • m)) :=
        pullbackSectionStalk_germ f x hv _
      _ = N.presheaf.germ (f ⁻¹ᵁ V) x hv ((f.app V r) • LineBundles.pullbackSection f m) :=
        congrArg (fun v : Γ(N, f ⁻¹ᵁ V) ↦ N.presheaf.germ (f ⁻¹ᵁ V) x hv v) h
      _ = (X.presheaf.germ (f ⁻¹ᵁ V) x hv (f.app V r) : StalkRing x) •
          (show ModuleStalk N x from N.presheaf.germ (f ⁻¹ᵁ V) x hv (LineBundles.pullbackSection f m)) :=
        PresheafOfModules.germ_smul (R := X.presheaf) N.val x (f ⁻¹ᵁ V) hv _ _
      _ = _ := congrArg₂ (fun (q : StalkRing x) (v : ModuleStalk N x) ↦ q • v)
        (f.germ_stalkMap_apply V x hv r).symm (pullbackSectionStalk_germ f x hv m).symm

private lemma pullbackSectionStalk_on_frame {X Y : Scheme.{u}} (f : X ⟶ Y)
    {M : Y.Modules} (x : X) {V : Y.Opens} (hv : f x ∈ V)
    (m : Γ(M, V)) (hm : IsIso (LineBundleSpecs.sectionMap m)) :
    let r := frameStalkEquiv m hm (f x) hv
    let s := frameStalkEquiv (LineBundles.pullbackSection f m) (pullback_frame f m hm) x hv
    ∀ a : StalkRing (f x), pullbackSectionStalk f M x (r a) = s (f.stalkMap x a) := by
  intro r s a
  let N := (Scheme.Modules.pullback f).obj M
  change pullbackSectionStalk f M x (a • LineBundleSpecs.germ (f x) hv m) =
    (f.stalkMap x a : StalkRing x) • LineBundleSpecs.germ x hv (LineBundles.pullbackSection f m)
  rw [map_smulₛₗ]
  exact congrArg (fun z : ModuleStalk N x ↦ (f.stalkMap x a : StalkRing x) • z)
    (pullbackSectionStalk_germ f x hv m)

private theorem differential_stalk_comparison {k : Type u} [Field k] {X Y : Scheme.{u}}
    (f : X ⟶ Y) (p : Y ⟶ Spec (.of k))
    (df : (Scheme.Modules.pullback f).obj (relativeDifferentials p) ⟶
      relativeDifferentials (f ≫ p)) (hdf : IsDifferential f p df)
    (hM : IsLineBundle (relativeDifferentials p)) (x : X) : StalkComparison f p df x := by
  let A := StalkRing (f x)
  let B := StalkRing x
  letI := pointAlgebra p (f x)
  letI := pointAlgebra (f ≫ p) x
  letI := (f.stalkMap x).hom.toAlgebra
  let tower := point_scalarTower f p x
  letI := tower
  let M := relativeDifferentials p
  let N := relativeDifferentials (f ≫ p)
  let P := (Scheme.Modules.pullback f).obj M
  let adj := Scheme.Modules.pullbackPushforwardAdjunction f
  obtain ⟨c, hc⟩ := stalk_differentials_over_field p (f x)
  obtain ⟨c', hc'⟩ := stalk_differentials_over_field (f ≫ p) x
  obtain ⟨V, hv, ⟨j⟩⟩ := hM (f x)
  obtain ⟨s, hs⟩ := (LineBundles.sectionsAsMaps Y M V).surjective j.inv
  let hframe : IsIso (LineBundleSpecs.sectionMap s) := hs.symm ▸ j.isIso_inv
  let r := frameStalkEquiv s hframe (f x) hv
  let t := frameStalkEquiv (LineBundles.pullbackSection f s) (pullback_frame f s hframe) x hv
  let e : B ⊗[A] Ω[A⁄k] ≃ₗ[B] ModuleStalk P x :=
    ((c.trans r.symm).baseChange A B).trans ((TensorProduct.AlgebraTensorModule.rid A B B).trans t)
  have he (m : Ω[A⁄k]) : e (1 ⊗ₜ m) = pullbackSectionStalk f M x (c m) := by
    change t ((TensorProduct.AlgebraTensorModule.rid A B B)
      (((c.trans r.symm).baseChange A B) (1 ⊗ₜ m))) = _
    rw [LinearEquiv.baseChange_tmul, TensorProduct.AlgebraTensorModule.rid_tmul, Algebra.smul_def, mul_one]
    have h := pullbackSectionStalk_on_frame f x hv s hframe (r.symm (c m))
    change pullbackSectionStalk f M x (r (r.symm (c m))) =
      t (algebraMap A B (r.symm (c m))) at h
    rw [LinearEquiv.apply_symm_apply] at h
    exact h.symm
  refine ⟨tower, e, c', ?_, hc', ?_⟩
  · intro W hw a
    let m : Γ(M, W) := (relativeDifferential p).d a
    change e (1 ⊗ₜ[A] KaehlerDifferential.D k A (Y.presheaf.germ W (f x) hw a)) =
      P.presheaf.germ (f ⁻¹ᵁ W) x hw (LineBundles.pullbackSection f m)
    exact (he _).trans ((congrArg (pullbackSectionStalk f M x) (hc W hw a)).trans
      (pullbackSectionStalk_germ f x hw m))
  · let F := (stalkLinear df x).comp e.toLinearMap
    let G := c'.toLinearMap.comp (KaehlerDifferential.mapBaseChange k A B)
    have hFG : F = G := by
      apply differential_tensor_ext
      intro a
      obtain ⟨W, hw, b, rfl⟩ := Y.presheaf.exists_germ_eq a
      let m : Γ(M, W) := (relativeDifferential p).d b
      have hu := hdf W b
      rw [adj.homEquiv_unit] at hu
      change df.app (f ⁻¹ᵁ W) (LineBundles.pullbackSection f m) =
        (relativeDifferential (f ≫ p)).d (f.app W b) at hu
      change stalkLinear df x (e (1 ⊗ₜ KaehlerDifferential.D k A
        (Y.presheaf.germ W (f x) hw b))) =
        c' (KaehlerDifferential.mapBaseChange k A B
          (1 ⊗ₜ KaehlerDifferential.D k A (Y.presheaf.germ W (f x) hw b)))
      have hleft := (he (KaehlerDifferential.D k A (Y.presheaf.germ W (f x) hw b))).trans
        ((congrArg (pullbackSectionStalk f M x) (hc W hw b)).trans (pullbackSectionStalk_germ f x hw m))
      rw [hleft, stalkLinear_germ, hu, KaehlerDifferential.mapBaseChange_tmul, one_smul,
        KaehlerDifferential.map_D]
      change _ = c' (KaehlerDifferential.D k B (f.stalkMap x (Y.presheaf.germ W (f x) hw b)))
      rw [Scheme.Hom.germ_stalkMap_apply, hc']
    exact fun m ↦ congrArg (fun v : B ⊗[A] Ω[A⁄k] →ₗ[B] ModuleStalk N x ↦ v m) hFG

theorem compareDifferential :
    Specs.SchemeFoundations.RelativeDifferentialRamification.compareDifferential.{u} := by
  intro k _ X Y f p df hdf hM
  exact ⟨fun U V hU hV h ↦ differential_affine_comparison f p df hdf U V hU hV h,
    differential_stalk_comparison f p df hdf hM⟩

end Comparisons

open Specs.SchemeFoundations.RelativeDifferentialSheaf
open LineBundleSpecs (IsLineBundle sectionMap)

theorem ramification : Specs.SchemeFoundations.RelativeDifferentialRamification.ramification.{u} := by
  classical
  intro k _ _ X Y _ _ f p _ _ _ hX hY hnonconstant hsep
  letI : IsDominant f := dominant f hY.dimension hnonconstant
  letI : QuasiCompact (f ≫ p) := hX.quasiCompact
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (f ≫ p)
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (f ≫ p)
  letI : IsNoetherian X := (isNoetherian_iff X).mpr ⟨inferInstance, inferInstance⟩
  obtain ⟨df, _, _, hdf, _⟩ := DifferentialTransitivity.right_exact f p
  have hlY := differentialLine p hY
  have hlX := differentialLine (f ≫ p) hX
  have hlM := LineBundles.pullbackIsLineBundle f (relativeDifferentials p) hlY
  have hdvr := (curveStalks (f ≫ p) hX).2
  have hcomp := (compareDifferential f p df hdf hlY).2 (genericPoint X)
  have hgen := stalk_bijective_of_formallyEtale f p df (genericPoint X) hcomp
    (stalk_formallyEtale_at_generic f hsep)
  have hinj := line_map_stalk_injective df hlM hlX hgen.1
  letI : Mono df := line_map_mono df hinj
  obtain ⟨Z, hfin, hZ, hclosed, hsupp⟩ :=
    line_map_finite_support df hX.dimension hlM hlX hgen.2
  obtain ⟨R, himage, heqn⟩ := line_map_divisor df hlM hlX hgen
  obtain ⟨E, hE⟩ := line_map_effective df hlM hlX (fun x hx ↦ (hdvr x hx).2)
    hgen.1 Z hfin hclosed hsupp
  obtain ⟨toCartier, heff⟩ := CartierAndWeilDivisors.effectiveToCartier X
  let R' := toCartier E
  have hR : R' = R := by
    apply Additive.toMul.injective
    apply Subtype.ext
    funext x
    obtain ⟨U, hx, s, t, hs, ht⟩ := exists_section_frames hlM hlX x.1
    letI : Nonempty U.1 := ⟨⟨x.1, hx⟩⟩
    obtain ⟨a, ha⟩ := (sectionFrame_bijective t ht).surjective (df.app U.1 s)
    have ha0 := section_multiplier_ne_zero df hs ht a ha.symm hgen.1
    have ha' := mem_nonZeroDivisors_iff_ne_zero.mpr ha0
    have eh := heqn U.1 s t hs ht a ha0 ha.symm ⟨x.1, hx⟩
    have hR' := heff E U a ha' (hE U s t hs ht a ha.symm) ⟨x.1, hx⟩
    exact hR'.trans eh.symm
  refine ⟨df, inferInstance, hdf, hgen, inferInstance, hinj,
    line_map_cokernel_torsion df hlM hlX hgen.1, ⟨Z, hfin, hZ, hclosed, hsupp⟩,
    inferInstance, R, E, CartierWeilComparison.toWeil X R, ?_, ?_, ?_, himage, ?_⟩
  · rw [← hR]
    exact heff E
  · intro U a h x
    exact CartierWeilComparison.toWeil_equation h x
  · exact line_map_weil_coefficients df hlM hlX hX.dimension hdvr hgen R heqn
  · exact ⟨CartierAndWeilDivisors.pullbackCartier f,
      fun D V a h ↦ CartierAndWeilDivisors.pullbackCartier_equation f D V a h,
      fun _ _ eX eY ↦ canonical_class_of_image f df himage eX.some eY.some⟩

end SchemeFoundations.RelativeDifferentialRamification
