import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperPushforwardOnChow
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.CurveModel
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.Normalization
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ZMT
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.NormalCurveFieldEquivalence
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierWeilComparison
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothSurfaceComponents
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open SchemeFoundations.Specs.IntegralCurves
open Specs.SchemeFoundations.IntegralSchemeNormalization
open Specs.SchemeFoundations.NormalSchemes
open Specs.SchemeFoundations.RelativeProjectiveSpace (projectiveSpace)
open SchemeFoundations.Specs.IntegralSchemeDimension (functionFieldAlgebra)
open private genericRestriction genericRestriction_hom fromSpecFunctionField_dominant
  genericToStalk genericToStalk_fromSpecStalk genericToStalk_fromSpecStalkOfMem
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.NormalCurveExtension
open private isOpen_component from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothSurfaceComponents
open private regularStalks_of_smooth from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothnessAndGeometricRegularityOverField
universe u
namespace GeoVolumeTwo.CurveModel
open SchemeFoundations
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

theorem equivalence : _root_.Specs.GeoVolumeTwo.CurveModel.equivalence.{u} :=
  NormalCurveFieldEquivalence.antiEquivalence
theorem nonconstantIff : _root_.Specs.GeoVolumeTwo.CurveModel.nonconstantIff.{u} :=
  IntegralCurves.dominant_iff_nonconstant
theorem uniqueHom : _root_.Specs.GeoVolumeTwo.CurveModel.uniqueHom.{u} :=
  NormalCurveExtension.existsUniqueCurveHom
theorem projective : _root_.Specs.GeoVolumeTwo.CurveModel.projective.{u} :=
  NormalCurveFieldEquivalence.projective
theorem finiteModel : _root_.Specs.GeoVolumeTwo.CurveModel.finiteModel.{u} :=
  FiniteProjectiveLineModel.finiteModel
theorem smooth : _root_.Specs.GeoVolumeTwo.CurveModel.smooth.{u} :=
  NormalCurvesOverPerfectFields.smooth
theorem orders : _root_.Specs.GeoVolumeTwo.CurveModel.orders.{u} :=
  CartierAndWeilDivisors.normalizedOrder

variable {k : Type u} [Field k] {X Y : Scheme.{u}}

lemma generic_not_closed [IsIntegral X] (hd : topologicalKrullDim X = 1) :
    ¬ IsClosed ({genericPoint X} : Set X) := by
  intro h
  have e := h.closure_eq.symm.trans (genericPoint_spec X).def
  have he (x : X) : x = genericPoint X := Set.mem_singleton_iff.mp (e.symm ▸ Set.mem_univ x)
  have : Subsingleton X := ⟨fun x y => (he x).trans (he y).symm⟩
  have : Subsingleton (IrreducibleCloseds X) :=
    (irreducibleSetEquivPoints (α := X)).injective.subsingleton
  have : Nonempty (IrreducibleCloseds X) :=
    ⟨(irreducibleSetEquivPoints (α := X)).symm (genericPoint X)⟩
  exact one_ne_zero (hd.symm.trans Order.krullDim_eq_zero)

local instance (Z : Scheme.{u}) : PartialOrder Z := specializationOrder Z

theorem closedDVR : _root_.Specs.GeoVolumeTwo.CurveModel.closedDVR.{u} := by
  intro k _ X p h hn
  let := h.1
  let := h.2.1
  let := LocallyOfFiniteType.isLocallyNoetherian p
  intro x hx
  have hne : x ≠ genericPoint X := fun e => generic_not_closed h.2.2.2 (e ▸ hx)
  have hd := Order.coheight_le_krullDim x
  rw [← Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X))] at hd
  have hp : 0 < Order.coheight x := Order.coheight_pos.mpr fun hm =>
    hne (le_antisymm (genericPoint_specializes x) (hm (genericPoint_specializes x)))
  have he : Order.coheight x = 1 := le_antisymm
    (WithBot.coe_le_coe.mp (hd.trans_eq h.2.2.2)) (Order.one_le_iff_pos.mpr hp)
  exact ⟨he, CartierWeilComparison.stalk_isDVR hn he⟩

lemma finite_closed [IsIntegral X] [NoetherianSpace X] (hd : topologicalKrullDim X = 1)
    {S : Set X} (hs : IsClosed S) (hg : genericPoint X ∉ S) : S.Finite := by
  obtain ⟨T, ht, hc, hi, rfl⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hs
  refine ht.sUnion fun Z hz => ?_
  have he := (hi Z hz).isGenericPoint_genericPoint (hc Z hz)
  have hn : (hi Z hz).genericPoint ≠ genericPoint X :=
    fun e => hg (Set.mem_sUnion_of_mem (e ▸ he.mem) hz)
  rw [← he.def, (IntegralCurves.isClosed_singleton_of_ne_genericPoint hd hn).closure_eq]
  exact Set.finite_singleton _

lemma quasiFinite (p : X ⟶ Spec (.of k)) (q : Y ⟶ Spec (.of k))
    (hx : isCurve p) (hy : isCurve q) (f : X ⟶ Y) [IsDominant f] (hf : f ≫ q = p) :
    LocallyQuasiFinite f := by
  obtain ⟨ix, lx, cx, dx⟩ := hx
  obtain ⟨iy, ly, _, dy⟩ := hy
  have := LocallyOfFiniteType.jacobsonSpace q
  have := LocallyOfFiniteType.isLocallyNoetherian p
  have := QuasiCompact.compactSpace_of_compactSpace p
  have : IsNoetherian X := ⟨⟩
  have : LocallyOfFiniteType (f ≫ q) := hf.symm ▸ lx
  have := locallyOfFiniteType_of_comp f q
  apply LocallyQuasiFinite.of_finite_preimage_singleton
  intro y
  by_cases e : y = genericPoint Y
  · subst y
    apply (Set.finite_singleton (genericPoint X)).subset
    intro x hx
    by_contra hn
    have hc : IsClosed ({f x} : Set Y) := f.closedPoints_subset_preimage_closedPoints
      (IntegralCurves.isClosed_singleton_of_ne_genericPoint dx (y := x) hn)
    rw [show f x = genericPoint Y from hx] at hc
    exact generic_not_closed dy hc
  · exact finite_closed dx ((IntegralCurves.isClosed_singleton_of_ne_genericPoint dy e).preimage
      f.continuous) fun h => e ((Set.mem_singleton_iff.mp h).symm.trans (map_genericPoint f))

theorem finiteDominant : _root_.Specs.GeoVolumeTwo.CurveModel.finiteDominant.{u} := by
  intro k _ X Y p q hp _ hx hy f hf hd
  have : IsProper (f ≫ q) := hf.symm ▸ hp
  have := IsProper.of_comp f q
  have := quasiFinite p q hx hy f hf
  exact ZMT.properQuasiFiniteIsFinite f

lemma separated (q : Y ⟶ Spec (.of k)) [IsSeparated q] : Y.IsSeparated := by
  rw [Scheme.isSeparated_iff, ← Limits.terminal.comp_from q]
  infer_instance

theorem extend : _root_.Specs.GeoVolumeTwo.CurveModel.extend.{u} := by
  intro k _ X Y p q _ h hn
  let := h.1
  let := separated q
  intro g hg
  let r := Scheme.RationalMap.ofFunctionField p q g hg
  have hr : r.fromFunctionField = g := Scheme.RationalMap.fromFunctionField_ofFunctionField _ _ _ _
  have ht : r.domain = ⊤ := by
    apply top_unique
    intro x _
    have : ValuationRing (X.presheaf.stalk x) := by
      rcases NormalCurvesOverPerfectFields.stalkIsFieldOrDVR p h hn x with hf | hd
      · let := hf.toField
        infer_instance
      · infer_instance
    let sq : ValuativeCommSq q :=
      { R := X.presheaf.stalk x
        K := X.functionField
        i₁ := g
        i₂ := X.fromSpecStalk x ≫ p
        commSq := ⟨by
          change g ≫ q = genericToStalk X x ≫ _
          rw [← Category.assoc, genericToStalk_fromSpecStalk]
          exact hg⟩ }
    have : sq.commSq.HasLift :=
      (universallyClosed_iff_valuativeExistence q).mp (inferInstance : UniversallyClosed q) sq
    let a := Scheme.PartialMap.ofFromSpecStalk p q sq.commSq.lift sq.commSq.fac_right
    have hx : x ∈ a.domain := Scheme.PartialMap.mem_domain_ofFromSpecStalk _ _ _ _
    have he : genericPoint X ∈ a.domain :=
      (genericPoint_specializes x).mem_open a.domain.2 hx
    have ha : genericToStalk X x ≫ a.fromSpecStalkOfMem hx = g := by
      rw [show a.fromSpecStalkOfMem hx = sq.commSq.lift from
        Scheme.PartialMap.fromSpecStalkOfMem_ofFromSpecStalk _ _ _ _]
      exact sq.commSq.fac_left
    refine Scheme.RationalMap.mem_domain.mpr ⟨a, hx, ?_⟩
    apply Scheme.RationalMap.eq_of_fromFunctionField_eq
    rw [hr, Scheme.RationalMap.fromFunctionField_toRationalMap, ← ha]
    change a.domain.fromSpecStalkOfMem (genericPoint X) he ≫ a.hom =
      genericToStalk X x ≫ a.domain.fromSpecStalkOfMem x hx ≫ a.hom
    rw [← Category.assoc, genericToStalk_fromSpecStalkOfMem hx he]
  let a := r.toPartialMap
  have : IsIso a.domain.ι := isIso_of_isOpenImmersion_of_opensRange_eq_top _
    (by rw [Scheme.Opens.opensRange_ι]; exact ht)
  let f := inv a.domain.ι ≫ a.hom
  have he : genericPoint X ∈ a.domain := by change _ ∈ r.domain; rw [ht]; trivial
  have hf : genericPointMorphism X ≫ f = g := by
    rw [← r.toRationalMap_toPartialMap, Scheme.RationalMap.fromFunctionField_toRationalMap] at hr
    rw [← hr]
    change _ = a.domain.fromSpecStalkOfMem (genericPoint X) he ≫ a.hom
    unfold genericPointMorphism
    rw [← Scheme.Opens.fromSpecStalkOfMem_ι (U := a.domain) (x := genericPoint X) he]
    simp only [f, Category.assoc, IsIso.hom_inv_id_assoc]
  have := fromSpecFunctionField_dominant X
  refine ⟨f, ⟨?_, hf⟩, fun b hb => ?_⟩
  · apply ext_of_isDominant (genericPointMorphism X)
    rw [← Category.assoc, hf, hg]
  · exact ext_of_isDominant (genericPointMorphism X) (hb.2.trans hf.symm)

open private genericStalkMap_normalization_isIso genericStalkAlgEquiv dimension_normalization
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperPushforwardOnChow

lemma modelFor (p : X ⟶ Spec (.of k)) (h : isCurve p) :
    letI := h.1
    letI := functionFieldAlgebra p
    ∃ C : NormalProperCurve k, letI := functionFieldAlgebra C.structureMap
                              Nonempty (C.scheme.functionField ≃ₐ[k] X.functionField) := by
  let := h.1
  let := h.2.1
  let := h.2.2.1
  let := functionFieldAlgebra p
  let F : FieldExtension k :=
    ⟨X.functionField, IntegralCurves.functionField_fg p,
      (IntegralCurves.functionField_trdeg_iff p).mp h.2.2.2⟩
  obtain ⟨_, _, _, C, _, _, _, _, e, _⟩ := finiteModel k F
  exact ⟨C, e⟩

lemma openIntoModel (p : X ⟶ Spec (.of k)) [IsSeparated p]
    (h : isCurve p) (hn : isNormal X) (C : NormalProperCurve k) :
    letI := h.1
    letI := functionFieldAlgebra p
    letI := functionFieldAlgebra C.structureMap
    (C.scheme.functionField ≃ₐ[k] X.functionField) →
    ∃ j : X ⟶ C.scheme, j ≫ C.structureMap = p ∧ IsOpenImmersion j ∧
      Set.Finite (Set.range j)ᶜ := by
  let := h.1
  let := h.2.1
  let := h.2.2.1
  let := functionFieldAlgebra p
  let := functionFieldAlgebra C.structureMap
  intro e
  let q := C.structureMap
  let a : Spec X.functionField ≅ Spec C.scheme.functionField :=
    { hom := Spec.map (CommRingCat.ofHom e.toRingEquiv.toRingHom)
      inv := Spec.map (CommRingCat.ofHom e.symm.toRingEquiv.toRingHom)
      hom_inv_id := by
        rw [← Spec.map_comp, ← Spec.map_id]
        exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext e.apply_symm_apply))
      inv_hom_id := by
        rw [← Spec.map_comp, ← Spec.map_id]
        exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext e.symm_apply_apply)) }
  have ha : (a.hom ≫ genericPointMorphism C.scheme) ≫ q = genericPointMorphism X ≫ p := by
    unfold genericPointMorphism
    rw [Category.assoc, genericRestriction, genericRestriction]
    dsimp only [a]
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext e.commutes))
  obtain ⟨f, ⟨hf, he⟩, _⟩ := extend p q h hn _ ha
  have := fromSpecFunctionField_dominant X
  have : IsDominant (genericPointMorphism C.scheme) := fromSpecFunctionField_dominant C.scheme
  have : IsDominant (genericPointMorphism X ≫ f) := by
    rw [he]
    exact ⟨(genericPointMorphism C.scheme).denseRange.comp (Scheme.homeoOfIso a).surjective.denseRange (genericPointMorphism C.scheme).continuous⟩
  have := IsDominant.of_comp (genericPointMorphism X) f
  have := LocallyOfFiniteType.isLocallyNoetherian q
  have := QuasiCompact.compactSpace_of_compactSpace q
  have : IsNoetherian C.scheme := ⟨⟩
  have : IsSeparated (f ≫ q) := by rw [hf]; infer_instance
  have := IsSeparated.of_comp f q
  have : LocallyOfFiniteType (f ≫ q) := by rw [hf]; infer_instance
  have := locallyOfFiniteType_of_comp f q
  have : QuasiCompact (f ≫ q) := by rw [hf]; infer_instance
  have := QuasiCompact.of_comp f q
  have := quasiFinite p q h C.isCurve f hf
  obtain ⟨T, j, b, hj, ij, _, ib⟩ := ZMT.finiteFactorization f
  have := FiniteProper.isProper_of_isFinite b ib
  have : IsProper (b ≫ q) := by infer_instance
  have hb : (a.inv ≫ genericPointMorphism X ≫ j) ≫ (b ≫ q) =
      genericPointMorphism C.scheme ≫ q := by
    rw [Category.assoc, Category.assoc, ← Category.assoc j, hj,
      ← Category.assoc (genericPointMorphism X), he, Category.assoc, Iso.inv_hom_id_assoc]
  obtain ⟨s, ⟨_, hs⟩, _⟩ := extend q (b ≫ q) C.isCurve C.normal _ hb
  have := separated q
  have := separated (b ≫ q)
  have hsb : s ≫ b = 𝟙 C.scheme := by
    apply ext_of_isDominant (genericPointMorphism C.scheme)
    rw [← Category.assoc, hs, Category.assoc, Category.assoc, hj,
      he, Iso.inv_hom_id_assoc, Category.comp_id]
  have hm : Mono s := ⟨fun u v huv => by
    simpa only [Category.assoc, hsb, Category.comp_id] using congrArg (· ≫ b) huv⟩
  have hfs : f ≫ s = j := by
    apply ext_of_isDominant (genericPointMorphism X)
    rw [← Category.assoc, he, Category.assoc, hs, Iso.hom_inv_id_assoc]
  have sq : IsPullback (𝟙 X) f j s := .of_horiz_isIso_mono ⟨by rw [Category.id_comp, hfs]⟩
  have io : IsOpenImmersion f := MorphismProperty.of_isPullback sq ij
  refine ⟨f, hf, io, finite_closed C.isCurve.2.2.2 f.isOpenEmbedding.isOpen_range.isClosed_compl ?_⟩
  exact fun hn => hn ⟨genericPoint X, map_genericPoint f⟩

theorem normalOpen : _root_.Specs.GeoVolumeTwo.CurveModel.normalOpen.{u} := by
  intro k _ X p _ h hn
  obtain ⟨C, ⟨e⟩⟩ := modelFor p h
  exact ⟨C, openIntoModel p h hn C e⟩

theorem completion : _root_.Specs.GeoVolumeTwo.CurveModel.completion.{u} := by
  intro k _ X p h
  let := h.1
  let := h.2.1
  let := h.2.2.1
  obtain ⟨C, ⟨e⟩⟩ := modelFor p h
  refine ⟨C, ⟨e⟩, fun hs => ?_⟩
  obtain ⟨hn, hi, hf, hu, _⟩ := GeoVolumeTwo.Normalization.ordinary k X p
  let ν := fromNormalization X
  have : IsDominant ν := ⟨hu.denseRange⟩
  have : IsIso (genericStalkMap ν) := genericStalkMap_normalization_isIso X
  have hc : isCurve (ν ≫ p) := ⟨hi, inferInstance, inferInstance,
    (dimension_normalization X p).trans h.2.2.2⟩
  let := functionFieldAlgebra p
  let := functionFieldAlgebra C.structureMap
  let := functionFieldAlgebra (ν ≫ p)
  exact openIntoModel (ν ≫ p) hc hn C (e.trans (genericStalkAlgEquiv p ν))

lemma smoothIntegral (p : X ⟶ Spec (.of k)) [Smooth p] [ConnectedSpace X]
    (hd : topologicalKrullDim X = 1) : IsIntegral X ∧ isNormal X := by
  have := LocallyOfFiniteType.isLocallyNoetherian p
  have hn : isNormal X := by
    intro x
    have := regularStalks_of_smooth p x
    apply AdvCommAlg.Normality.regularLocal_low_dimension_integrallyClosed
    rw [ringKrullDim_stalk_eq_coheight,
      ← Order.coheight_orderIso (irreducibleSetEquivPoints (α := X)).symm]
    exact (Order.coheight_le_krullDim _).trans_eq hd
  have (x : X) : IsDomain (X.presheaf.stalk x) := (hn x).1
  have := isReduced_of_isReduced_stalk X
  let x : X := Classical.arbitrary _
  have hc := irreducibleComponent_mem_irreducibleComponents x
  have ho : IsClopen (irreducibleComponent x) :=
    ⟨isClosed_of_mem_irreducibleComponents _ hc, isOpen_component hc⟩
  have hr : IsIrreducible (irreducibleComponent x) := hc.1
  rw [ho.eq_univ hr.nonempty] at hr
  have : IrreducibleSpace X := (irreducibleSpace_def X).mpr hr
  exact ⟨isIntegral_of_irreducibleSpace_of_isReduced _, hn⟩

open _root_.Specs.SchemeFoundations.FiniteProjectiveLineModel
open _root_.Specs.SchemeFoundations.RelativeProjectiveSpace (lineIndex)
open private parameter_transcendental from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FiniteProjectiveLineModel

lemma chartSurjective {K : Type u} [Field K] [Algebra k K] {t : K}
    (ht : Transcendental k t) (b : Bool) : Function.Surjective (chartProjection k t b) := by
  let := chartAlgebra k t b
  have hinj : Function.Injective (algebraMap (Polynomial k) (chartRing k t b)) := by
    intro x y h
    apply transcendental_iff_injective.mp (parameter_transcendental ht b)
    exact congrArg (fun z : chartRing k t b => (z : K)) h
  intro P
  change PrimeSpectrum (Polynomial k) at P
  obtain ⟨Q, hQ, he⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain
    (S := chartRing k t b) P.asIdeal (by rw [(RingHom.injective_iff_ker_eq_bot _).mp hinj]; exact bot_le)
  exact ⟨⟨Q, hQ⟩, PrimeSpectrum.ext he⟩

lemma finiteLine (p : X ⟶ Spec (.of k)) [IsProper p] (h : isCurve p) (hn : isNormal X) :
    ∃ f : X ⟶ (projectiveSpace (Spec (.of k)) 1).left,
      f ≫ (projectiveSpace (Spec (.of k)) 1).hom = p ∧ IsFinite f ∧ IsDominant f := by
  let := h.1
  let := functionFieldAlgebra p
  let F : FieldExtension k :=
    ⟨X.functionField, IntegralCurves.functionField_fg p,
      (IntegralCurves.functionField_trdeg_iff p).mp h.2.2.2⟩
  obtain ⟨t, ht, _, C, f, A, hf, hq, ⟨e⟩, _, a, j, _, hp, _⟩ := finiteModel k F
  have hsur : Function.Surjective f := by
    intro y
    have hy : y ∈ iSup A.opens := by rw [A.cover]; trivial
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hy
    have : ∃ b, lineIndex b = i := by
      fin_cases i
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩
    obtain ⟨b, rfl⟩ := this
    obtain ⟨z, hz⟩ := (a b).hom.surjective ⟨y, hi⟩
    obtain ⟨w, hw⟩ := chartSurjective ht b z
    refine ⟨j b w, ?_⟩
    change (j b ≫ f) w = y
    rw [← (hp b).w, Scheme.Hom.comp_apply, hw, Scheme.Hom.comp_apply, hz]
    rfl
  obtain ⟨g, hg, ig, _⟩ := openIntoModel p h hn C e
  have : IsProper (g ≫ C.structureMap) := by rw [hg]; infer_instance
  have := IsProper.of_comp g C.structureMap
  have : IsDominant g := ⟨(g.isOpenEmbedding.isOpen_range.dense
    (Set.range_nonempty _))⟩
  have := finiteDominant p C.structureMap h C.isCurve g hg ‹IsDominant g›
  have : IsDominant f := ⟨hsur.denseRange⟩
  exact ⟨g ≫ f, by rw [Category.assoc, hq, hg], inferInstance, inferInstance⟩

theorem smoothConnected : _root_.Specs.GeoVolumeTwo.CurveModel.smoothConnected.{u} := by
  intro k _ _ X p _ _ _ hd
  obtain ⟨hi, hn⟩ := smoothIntegral p hd
  obtain ⟨f, hf, hfin, hdom⟩ := finiteLine p ⟨hi, inferInstance, inferInstance, hd⟩ hn
  obtain ⟨_, _, _, _, _, _, _, he⟩ := FinitePullbackAmple.projectiveSpaceModel k 1 X f
  rw [hf] at he
  exact ⟨hi, hn, ⟨f, hf, hfin, hdom⟩, he⟩

end GeoVolumeTwo.CurveModel
