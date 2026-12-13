import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ContractedInjection
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.PointSteps
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ExceptionalSet
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.NormalizationOnNormalLocus
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped AlgebraicGeometry
open Specs.SchemeFoundations.IntegralSchemeNormalization
open Specs.SchemeFoundations.NormalSchemes (isNormal)
open Specs.SchemeFoundations.RegularSurfaceBirationalIsomorphismLocus (isomorphismLocusValue)
open Specs.SchemeFoundations.BlowingUpRegularSurfacePoints (pointIdeal)
open SchemeFoundations.NormalizationAffineComparison
open private exists_basicOpen_isIso from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.NormalizationOnNormalLocus
open private blowup_isProper toImage_schemeTheoreticallyDominant from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FactoringThroughTargetPointBlowup
open private complement_ker_eq_bot from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.BlowupUniversalProperty
open private genericIso curveHeight genericMem from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ExceptionalSet
open private map_genericPoint from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RegularSurfaceBirationalIsomorphismLocus
open private lt_of_specializes_ne from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FactorizationOfProperBirationalSurfaceMaps

universe u
noncomputable section
namespace GeoVolumeTwo.ContractedInjection
set_option backward.isDefEq.respectTransparency false
variable {X Y Z T : Scheme.{u}}

lemma comp {f : Y ⟶ X} {g : Z ⟶ Y} (hg : IsModification g) (hf : IsModification f) :
    IsModification (g ≫ f) := by
  obtain ⟨_, _, _, e, he⟩ := hg
  obtain ⟨_, _, _, h⟩ := hf
  refine ⟨inferInstance, inferInstance, inferInstance, Scheme.BirationalOver.trans
    (sY := f) ⟨e, ?_⟩ h⟩
  unfold Scheme.PartialIso.IsOver at *
  rw [Category.comp_id] at he
  rw [← Category.assoc, he, Category.assoc]

lemma norm (X : Scheme.{u}) [IsIntegral X] [IsFinite (fromNormalization X)] :
    IsNormalModification (fromNormalization X) := by
  have := integral_normalization X
  let x := genericPoint X
  obtain ⟨_, ⟨U : X.Opens, hU, rfl⟩, hxU, _⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  obtain ⟨s, hx, hs⟩ := exists_basicOpen_isIso hU hxU
    (SchemeFoundations.NormalizationOnNormalLocus.genericPoint_mem_normalLocus X)
  let V := X.basicOpen s
  let a := fromNormalization X
  obtain ⟨y, hy⟩ := surjective_fromNormalization X x
  have hyV : y ∈ a ⁻¹ᵁ V := show a y ∈ V by rwa [show a y = x from hy]
  refine ⟨⟨inferInstance, inferInstance, inferInstance,
    ⟨⟨_, (a ⁻¹ᵁ V).2.dense ⟨_,hyV⟩, V, V.2.dense ⟨_,hx⟩, asIso (a ∣_ V)⟩, ?_⟩⟩,
    normal_normalization X⟩
  change (a ∣_ V) ≫ V.ι ≫ 𝟙 X = _
  rw [Category.comp_id, morphismRestrict_ι]

lemma noeth [IsNoetherian X] (f : Y ⟶ X) [IsProper f] : IsNoetherian Y :=
  by
    have := LocallyOfFiniteType.isLocallyNoetherian f
    have := QuasiCompact.compactSpace_of_compactSpace f
    exact ⟨⟩

lemma integral [IsIntegral Y] (f : Y ⟶ X) [QuasiCompact f]
    [IsSchemeTheoreticallyDominant f] : IsIntegral X := by
  have := IsSchemeTheoreticallyDominant.isReduced f
  refine (isIntegral_iff_irreducibleSpace_and_isReduced X).mpr ⟨?_, inferInstance⟩
  rw [irreducibleSpace_def]
  have h := (IrreducibleSpace.isIrreducible_univ Y).image f f.continuous.continuousOn
  rw [Set.image_univ] at h
  change IsIrreducible (Set.univ : Set X)
  simpa only [f.denseRange.closure_eq] using h.closure

lemma blow [IsIntegral X] [IsNoetherian X] (x : X) (hc : IsClosed ({x} : Set X))
    (hne : genericPoint X ≠ x) : IsModification (pointBlowup X x).hom := by
  let I := pointIdeal X x
  let b := (pointBlowup X x).hom
  let U : X.Opens := I.support.compl
  let V := b ⁻¹ᵁ U
  have : IsProper b := blowup_isProper X I
  have := noeth b
  have hx : genericPoint X ∈ U := by
    change genericPoint X ∉ (I.support : Set X)
    rw [show I = pointIdeal X x from rfl, pointIdeal, Scheme.Hom.support_ker,
      Scheme.range_fromSpecResidueField, hc.closure_eq]
    exact hne
  have : IsIso (b ∣_ U) := SchemeFoundations.BlowupUniversalProperty.offCenter X I
  have : Nonempty V := ⟨inv (b ∣_ U) ⟨_,hx⟩⟩
  have : IsIntegral V := isIntegral_of_isOpenImmersion ((b ∣_ U) ≫ U.ι)
  have : IsSchemeTheoreticallyDominant V.ι := by
    constructor
    have eq : ((I.comap b).support.compl : (pointBlowup X x).left.Opens) = V := by
      rw [Scheme.IdealSheafData.support_comap]
      rfl
    rw [← eq]
    exact complement_ker_eq_bot _ (SchemeFoundations.BlowupUniversalProperty.exceptionalCartier X I)
  have := integral V.ι
  refine ⟨inferInstance, inferInstance, ‹IsProper b›,
    ⟨⟨V, V.2.dense (Set.nonempty_coe_sort.mp ‹Nonempty V›), U, U.2.dense ⟨_,hx⟩,
      asIso (b ∣_ U)⟩, ?_⟩⟩
  change (b ∣_ U) ≫ U.ι ≫ 𝟙 X = _
  rw [Category.comp_id, morphismRestrict_ι]

lemma viaOpen [IsIntegral Y] [IsIntegral X] (g : Y ⟶ X) [IsProper g]
    (a : T ⟶ Y) [IsOpenImmersion a] [IsDominant a]
    [IsOpenImmersion (a ≫ g)] [IsDominant (a ≫ g)] : IsModification g :=
  ⟨inferInstance, inferInstance, inferInstance,
    (a.birationalOver g _ rfl).symm.trans ((a ≫ g).birationalOver (𝟙 X) _ (Category.comp_id _))⟩

set_option maxHeartbeats 800000 in
lemma graph [IsNoetherian X] (f : Y ⟶ X) (b : Z ⟶ X)
    (hf : IsModification f) (hb : IsModification b) :
    ∃ (G : Scheme.{u}) (_ : IsIntegral G) (i : G ⟶ pullback f b),
      IsClosedImmersion i ∧ IsModification (i ≫ pullback.fst f b) ∧
        IsModification (i ≫ pullback.snd f b) := by
  obtain ⟨_, _, _, h⟩ := hf
  obtain ⟨_, _, _, k⟩ := hb
  have := noeth f
  have := noeth b
  obtain ⟨e, he⟩ := h.trans k.symm
  let a := e.source.ι
  let c := e.iso.hom ≫ e.target.ι
  have := Opens.isDominant_ι e.dense_source
  have := Opens.isDominant_ι e.dense_target
  have : Nonempty e.source := Set.nonempty_coe_sort.mpr e.dense_source.nonempty
  have := isIntegral_of_isOpenImmersion a
  have : NoetherianSpace e.source.toScheme := a.isOpenEmbedding.isEmbedding.isInducing.noetherianSpace
  let j := pullback.lift a c (by simpa [a,c,Scheme.PartialIso.IsOver] using Eq.symm he : a ≫ f = c ≫ b)
  have ja : j ≫ pullback.fst f b = a := pullback.lift_fst ..
  have jc : j ≫ pullback.snd f b = c := pullback.lift_snd ..
  have : IsImmersion (j ≫ pullback.fst f b) := by rw [ja]; infer_instance
  have := IsImmersion.of_comp j (pullback.fst f b)
  have := toImage_schemeTheoreticallyDominant j
  have := integral j.toImage
  refine ⟨_, inferInstanceAs (IsIntegral j.image), j.imageι, inferInstance, ?_, ?_⟩
  · have eq : j.toImage ≫ j.imageι ≫ pullback.fst f b = a := by
      rw [← Category.assoc, Scheme.Hom.toImage_imageι, ja]
    have : IsOpenImmersion (j.toImage ≫ j.imageι ≫ pullback.fst f b) := by rw [eq]; infer_instance
    have : IsDominant (j.toImage ≫ j.imageι ≫ pullback.fst f b) := by rw [eq]; infer_instance
    exact viaOpen _ j.toImage
  · have eq : j.toImage ≫ j.imageι ≫ pullback.snd f b = c := by
      rw [← Category.assoc, Scheme.Hom.toImage_imageι, jc]
    have : IsOpenImmersion (j.toImage ≫ j.imageι ≫ pullback.snd f b) := by rw [eq]; infer_instance
    have : IsDominant (j.toImage ≫ j.imageι ≫ pullback.snd f b) := by rw [eq]; infer_instance
    exact viaOpen _ j.toImage

lemma closedLift (g : T ⟶ Y) [IsFinite g] (t : T)
    (h : IsClosed ({g t} : Set Y)) : IsClosed ({t} : Set T) := by
  have := isDiscrete_iff_discreteTopology.mp (g.isDiscrete_preimage_singleton (g t))
  let z : g ⁻¹' {g t} := ⟨t,rfl⟩
  simpa only [Set.image_singleton] using
    (h.preimage g.continuous).isClosedMap_subtype_val _ (isClosed_discrete {z})

lemma jointClosed (f : Y ⟶ X) (b : Z ⟶ X) [IsProper b]
    (r : T ⟶ pullback f b) [IsFinite r] (t : T)
    (hp : IsClosed ({(r ≫ pullback.fst f b) t} : Set Y))
    (hq : IsClosed ({(r ≫ pullback.snd f b) t} : Set Z)) :
    IsClosed ({t} : Set T) := by
  let a := pullback.snd f b
  let c := pullback.fst f b
  let z := a (r t)
  let v := Z.fromSpecResidueField z
  have : IsClosedImmersion v := isClosed_singleton_iff_isClosedImmersion.mp hq
  have : LocallyQuasiFinite (v ≫ b) := LocallyQuasiFinite.of_finite_preimage_singleton _
    fun _ => Set.Subsingleton.finite Set.subsingleton_of_subsingleton
  have : IsFinite (v ≫ b) := IsFinite.of_isProper_of_locallyQuasiFinite _
  have hPB : IsPullback (a.fiberι z ≫ c) (a.fiberToSpecResidueField z) f (v ≫ b) :=
    (IsPullback.of_hasPullback a v).paste_horiz (IsPullback.of_hasPullback f b)
  have : IsFinite (a.fiberι z ≫ c) := MorphismProperty.of_isPullback hPB.flip inferInstance
  have : IsClosedImmersion (a.fiberι z) :=
    inferInstanceAs (IsClosedImmersion (pullback.fst a v))
  apply closedLift r
  let w := a.asFiber (r t)
  have hw : a.fiberι z w = r t := a.fiberι_asFiber _
  have hc : IsClosed ({w} : Set (a.fiber z)) := by
    apply closedLift (a.fiberι z ≫ c)
    rw [Scheme.Hom.comp_apply, hw]
    exact hp
  simpa only [Set.image_singleton, hw] using (a.fiberι z).isClosedMap _ hc

lemma dimension [IsIntegral Y] (hd : schemeDimension Y ≤ 2) (y : Y)
    (hne : y ≠ genericPoint Y) (hc : ¬ IsClosed ({y} : Set Y)) : schemeDimension Y = 2 := by
  have lt : y < genericPoint Y := lt_of_specializes_ne (genericPoint_specializes y) hne
  have h1 : 1 ≤ Order.coheight y := le_trans (by simp) (Order.coheight_add_one_le lt)
  rw [← closure_subset_iff_isClosed] at hc
  obtain ⟨z, hz, hne⟩ := Set.not_subset.mp hc
  have lt' : z < y := lt_of_specializes_ne (specializes_iff_mem_closure.mpr hz) hne
  have h2 : 1 ≤ Order.height y := le_trans (by simp) (Order.height_add_one_le lt')
  apply le_antisymm hd
  change 2 ≤ Order.krullDim (IrreducibleCloseds Y)
  rw [Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := Y)),
    Order.krullDim_eq_iSup_height_add_coheight_of_nonempty]
  apply WithBot.coe_le_coe.mpr
  exact le_trans (show (2 : ℕ∞) ≤ Order.height y + Order.coheight y from
    by simpa only [one_add_one_eq_two] using add_le_add h2 h1) (le_iSup (fun u : Y => Order.height u + Order.coheight u) y)

lemma inject [IsIntegral Y] [IsNoetherian X] (f : Y ⟶ X) (b : Z ⟶ X) (r : T ⟶ pullback f b)
    [IsFinite r] (hf : IsNormalModification f) (hb : IsModification b)
    (hp : IsModification (r ≫ pullback.fst f b))
    (hd : schemeDimension Y ≤ 2) (hg : ¬ IsClosed ({f (genericPoint Y)} : Set X)) :
    let p := r ≫ pullback.fst f b
    let q := r ≫ pullback.snd f b
    let C := {t : T | Order.height t = 1 ∧ IsClosed ({q t} : Set Z)}
    Set.MapsTo p C {y : Y | Order.height y = 1 ∧ IsClosed ({f y} : Set X)} ∧
      Set.InjOn p C := by
  intro p q C
  obtain ⟨⟨_, _, _, _⟩, hn⟩ := hf
  have : IsProper b := hb.2.2.1
  have := noeth f
  have aux (t : T) (ht : t ∈ C) :
      (Order.height (p t) = 1 ∧ IsClosed ({f (p t)} : Set X)) ∧
        p t ∈ isomorphismLocusValue p := by
    have eq : p ≫ f = q ≫ b := by simp only [p,q,Category.assoc,pullback.condition]
    have hc : IsClosed ({f (p t)} : Set X) := by
      rw [← Scheme.Hom.comp_apply, eq]
      simpa only [Set.image_singleton, Scheme.Hom.comp_apply] using b.isClosedMap _ ht.2
    have hne : p t ≠ genericPoint Y := fun e => hg (e ▸ hc)
    have hncl : ¬ IsClosed ({p t} : Set Y) := fun h =>
      one_ne_zero (ht.1.symm.trans (Scheme.height_of_isClosed (jointClosed f b r t h ht.2)))
    have d := dimension hd _ hne hncl
    exact ⟨⟨curveHeight d _ hne hncl, hc⟩, by
      by_contra h
      exact hncl (((ExceptionalSet.exceptional p hp hn d).2.1 _ h).1)⟩
  refine ⟨fun t ht => (aux t ht).1, ?_⟩
  intro t ht s _ e
  obtain ⟨U, hu, hi⟩ := (aux t ht).2
  let t' : p ⁻¹ᵁ U := ⟨t,hu⟩
  let s' : p ⁻¹ᵁ U := ⟨s,show p s ∈ U by rwa [← e]⟩
  have he : (p ∣_ U) t' = (p ∣_ U) s' :=
    Subtype.ext ((morphismRestrict_base_coe p U t').trans
      (e.trans (morphismRestrict_base_coe p U s').symm))
  exact congrArg Subtype.val ((p ∣_ U).injective he)

lemma closureRange [IsIntegral T] (i : T ⟶ X) [IsClosedImmersion i] :
    Set.range i = closure {i (genericPoint T)} := by
  rw [← Set.image_singleton, i.isClosedMap.closure_image_eq_of_continuous i.continuous,
    (genericPoint_spec T).def, Set.image_univ]

set_option maxHeartbeats 800000 in
theorem step : Specs.GeoVolumeTwo.ContractedInjection.step.{u} := by
  intro X Y _ f hf hn hd models x hx B
  have : IsIntegral X := hf.1.1
  have : IsIntegral Y := hf.1.2.1
  have : IsProper f := hf.1.2.2.1
  obtain ⟨_, _⟩ := genericIso f hf.1.2.2.2
  have hc := ((ExceptionalSet.exceptional f hf.1 hn hd).2.1 x hx).1
  have ne : genericPoint X ≠ x := fun e => hx (e ▸ genericMem f hn)
  have hg : ¬ IsClosed ({f (genericPoint Y)} : Set X) := by
    rw [map_genericPoint f]
    intro h
    exact ne ((genericPoint_specializes x).mem_closed h (Set.mem_singleton _)
      : x = genericPoint X).symm
  have hB : IsModification B.hom := blow x hc ne
  have hI : IsIntegral B.left := hB.2.1
  have hN := (models _ B.hom hB).2
  refine ⟨hI, ?_⟩
  intro b
  have hb : IsNormalModification b :=
    ⟨comp (norm B.left).1 hB, (norm B.left).2⟩
  obtain ⟨G, hG, i, hi, hp, hq⟩ := graph f b hf.1 hb.1
  have hNG := (models _ _ (comp hp hf.1)).2
  have hν := norm G
  refine ⟨hN, hb, G, hG, i, hi, closureRange i, hp, hq, hNG, ?_⟩
  intro p q C
  refine ⟨⟨comp hν.1 hp, hν.2⟩, ⟨comp hν.1 hq, hν.2⟩, ?_⟩
  have hpr : IsModification ((fromNormalization G ≫ i) ≫ pullback.fst f b) := by
    rw [Category.assoc]
    exact comp hν.1 hp
  simpa only [Category.assoc, p, q, C] using
    inject f b (fromNormalization G ≫ i) hf hb.1 hpr (models _ _ hf.1).1 hg

end GeoVolumeTwo.ContractedInjection
