import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.SmoothSurfaceComponents
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothnessAndGeometricRegularityOverField
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.BlowupUniversalProperty
import MathGenome.Internal.AdvancedCommutativeAlgebra.AdvCommAlg.Normality.RegularLocalLowDimension
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Topology
open Specs.SchemeFoundations.SmoothSurfaceComponents
open Specs.SchemeFoundations.BlowupOfIdeal (blowup imageIdeal chartAlgebra)
open SchemeFoundations.BlowupUniversalProperty (flatBaseChange offCenter boundaryCases exceptionalCartier)

universe u

namespace SchemeFoundations.SmoothSurfaceComponents

noncomputable section

open private regularStalks_of_smooth from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothnessAndGeometricRegularityOverField

private theorem component_eq_of_mem {X : Scheme.{u}} {x : X}
    [IsDomain (X.presheaf.stalk x)] {C D : Set X}
    (hC : C ∈ irreducibleComponents X) (hD : D ∈ irreducibleComponents X)
    (hxC : x ∈ C) (hxD : x ∈ D) : C = D := by
  let g := X.fromSpecStalk x
  let y := g (genericPoint (Spec (X.presheaf.stalk x)))
  have le_closure (E : Set X) (hE : E ∈ irreducibleComponents X) (hxE : x ∈ E) :
      E ⊆ closure ({y} : Set X) := by
    let z := (show IsIrreducible E from hE.1).genericPoint
    have hz : IsGenericPoint z E := IsIrreducible.isGenericPoint_genericPoint
      (show IsIrreducible E from hE.1) (isClosed_of_mem_irreducibleComponents E hE)
    have hzg : z ∈ Set.range g := by
      rw [show Set.range g = {v | v ⤳ x} from X.range_fromSpecStalk]
      exact hz.specializes hxE
    obtain ⟨w, hw⟩ := hzg
    have h : y ⤳ z := hw ▸ (genericPoint_specializes w).map g.continuous
    rw [← hz.def]
    exact closure_minimal (Set.singleton_subset_iff.mpr (specializes_iff_mem_closure.mp h))
      isClosed_closure
  have eq_closure (E : Set X) (hE : E ∈ irreducibleComponents X) (hxE : x ∈ E) :
      E = closure ({y} : Set X) :=
    (le_closure E hE hxE).antisymm
      (hE.2 isIrreducible_singleton.closure (le_closure E hE hxE))
  exact (eq_closure C hC hxC).trans (eq_closure D hD hxD).symm

private theorem isOpen_component_of_noetherianSpace {X : Scheme.{u}} [NoetherianSpace X]
    [∀ x : X, IsDomain (X.presheaf.stalk x)] {C : Set X}
    (hC : C ∈ irreducibleComponents X) : IsOpen C := by
  have hcomp : Cᶜ = ⋃₀ (irreducibleComponents X \ {C}) := by
    ext x
    constructor
    · intro hx
      exact Set.mem_sUnion_of_mem mem_irreducibleComponent
        ⟨irreducibleComponent_mem_irreducibleComponents x, fun he =>
          hx ((Set.mem_singleton_iff.mp he) ▸ mem_irreducibleComponent)⟩
    · rintro ⟨D, ⟨hD, hne⟩, hxD⟩ hxC
      exact hne (Set.mem_singleton_iff.mpr (component_eq_of_mem hD hC hxD hxC))
  rw [← isClosed_compl_iff, hcomp]
  exact ((NoetherianSpace.finite_irreducibleComponents (α := X)).sdiff).isClosed_sUnion
    (fun D hD => isClosed_of_mem_irreducibleComponents D hD.1)

private theorem isOpen_component {X : Scheme.{u}} [IsLocallyNoetherian X]
    [∀ x : X, IsDomain (X.presheaf.stalk x)] {C : Set X}
    (hC : C ∈ irreducibleComponents X) : IsOpen C := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨i, y, rfl⟩ := X.affineCover.exists_eq x
  let Y := X.affineCover.X i
  let j := X.affineCover.f i
  have : IsLocallyNoetherian Y := isLocallyNoetherian_of_isOpenImmersion j
  have : CompactSpace Y := Scheme.compactSpace_of_isAffine (X := X.affineCover.X i)
  have : IsNoetherian Y := ⟨⟩
  have (z : Y) : IsDomain (Y.presheaf.stalk z) :=
    (asIso (j.stalkMap z)).commRingCatIsoToRingEquiv.symm.toMulEquiv.isDomain _
  have hpre' : (C ∩ Set.range j).Nonempty := ⟨j y, hx, y, rfl⟩
  have hc : j ⁻¹' C ∈ irreducibleComponents Y :=
    preimage_mem_irreducibleComponents hC j.isOpenEmbedding hpre'
  refine mem_nhds_iff.mpr ⟨j '' (j ⁻¹' C), Set.image_preimage_subset _ _, ?_, y, hx, rfl⟩
  exact j.isOpenEmbedding.isOpenMap _ (isOpen_component_of_noetherianSpace hc)

private theorem openCoproduct {ι : Type u} {X S : Scheme.{u}} (U : ι → X.Opens)
    (f : X ⟶ S) (hc : (⨆ i, U i) = ⊤) (hd : Pairwise fun i j => Disjoint (U i) (U j)) :
    OpenCoproduct U f := by
  obtain ⟨h⟩ := AlgebraicGeometry.nonempty_isColimit_cofanMk_of (fun i => (U i).ι)
    (by simpa only [Scheme.Opens.opensRange_ι]) (fun i j hij => by
      simpa only [Function.onFun_apply, Scheme.Opens.opensRange_ι] using hd hij)
  exact ⟨Over.isColimitLiftCocone _ _ h⟩

theorem smoothComponents : SmoothComponentsStatement.{u} := by
  intro k _ _ X f _ hdim
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  have (x : X) : IsDomain (X.presheaf.stalk x) := by
    have := regularStalks_of_smooth f x
    exact AdvCommAlg.Normality.regularLocal_isDomain _
  have : IsReduced X := isReduced_of_isReduced_stalk X
  let U : irreducibleComponents X → X.Opens := fun C => ⟨C.1, isOpen_component C.2⟩
  have hc : (⨆ C, U C) = ⊤ := by
    apply le_antisymm le_top
    intro x _
    apply Opens.mem_iSup.mpr
    exact ⟨⟨_, irreducibleComponent_mem_irreducibleComponents x⟩, mem_irreducibleComponent⟩
  have hd : Pairwise fun i j => Disjoint (U i) (U j) := by
    intro i j hij
    rw [disjoint_iff_inf_le]
    intro x hx
    exact (hij (Subtype.ext (component_eq_of_mem i.2 j.2 hx.1 hx.2))).elim
  refine ⟨U, fun _ => rfl, ⟨hc, hd, ?_, ?_, ?_⟩, fun _ => inferInstance,
    openCoproduct U f hc hd⟩
  · exact fun C => isClosed_of_mem_irreducibleComponents C.1 C.2
  · intro C
    have : IrreducibleSpace (U C).toScheme := Subtype.irreducibleSpace (show IsIrreducible C.1 from C.2.1)
    exact isIntegral_of_irreducibleSpace_of_isReduced _
  · intro C
    have : JacobsonSpace (U C).toScheme := .of_isOpenEmbedding (U C).ι.isOpenEmbedding
    by_contra h
    have : Finite (U C).toScheme := not_infinite_iff_finite.mp h
    have hle := topologicalKrullDim_zero_of_discreteTopology (U C).toScheme
    change topologicalKrullDim ↥C.1 ≤ 0 at hle
    rw [hdim C] at hle
    exact (by decide : ¬ (2 : WithBot ℕ∞) ≤ 0) hle

theorem finiteComponents : FiniteComponentsStatement.{u} := by
  intro X _
  exact finite_irreducibleComponents_of_isNoetherian (X := X)

theorem finiteTypeComponents : FiniteTypeComponentsStatement.{u} := by
  intro k _ X f _ _
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian X := ⟨⟩
  exact finiteComponents X

/-- A point of a Rees chart forces the denominator to be nonzero. -/
private theorem chart_denominator_ne_zero {A : Type u} [CommRing A] (J : Ideal A)
    (a : A) (x : PrimeSpectrum (chartAlgebra J a)) : a ≠ 0 := by
  intro ha
  have hz : (0 : A) ∈ Submonoid.powers a := ha ▸ Submonoid.mem_powers a
  let : Unique (Localization.Away a) := IsLocalization.uniqueOfZeroMem hz
  have : Subsingleton (chartAlgebra J a) := inferInstanceAs
    (Subsingleton {x : Localization.Away a // x ∈ chartAlgebra J a})
  exact isEmptyElim x

theorem integralBlowup : IntegralBlowupStatement.{u} := by
  intro X _ I hI
  let π := (blowup X I).hom
  let V : X.Opens := I.support.compl
  have : IsIso (π ∣_ V) := offCenter X I
  have hV : (V : Set X).Nonempty := by
    change ((I.support : Set X)ᶜ).Nonempty
    rw [Set.nonempty_compl, ← Closeds.coe_top, SetLike.coe_ne_coe]
    exact hI
  obtain ⟨x, hx⟩ := hV
  let η := genericPoint X
  have hη : η ∈ V := (genericPoint_specializes x).mem_open V.isOpen hx
  let r : (π ⁻¹ᵁ V).toScheme := (π ∣_ V).homeomorph.symm ⟨η, hη⟩
  let q : (blowup X I).left := r.1
  have hr : (π ∣_ V) r = ⟨η, hη⟩ := (π ∣_ V).homeomorph.apply_symm_apply _
  have hq : π q = η := by
    rw [← morphismRestrict_base_coe π V r]
    exact congrArg Subtype.val hr
  have unique_q (z : (blowup X I).left) (hz : π z = η) : z = q := by
    let z' : (π ⁻¹ᵁ V).toScheme := ⟨z, show π z ∈ V from hz.symm ▸ hη⟩
    have hz' : (π ∣_ V) z' = ⟨η, hη⟩ := by
      apply Subtype.ext
      rw [morphismRestrict_base_coe]
      exact hz
    exact congrArg Subtype.val ((π ∣_ V).homeomorph.injective (hz'.trans hr.symm))
  have hdom : IsDominant π := by
    have hmem : η ∈ Set.range π := ⟨q, hq⟩
    refine ⟨fun y => closure_mono (Set.singleton_subset_iff.mpr hmem) ?_⟩
    exact (genericPoint_specializes y).mem_closure
  obtain ⟨M, G, e, _, hj, hcover⟩ := SchemeFoundations.BlowupOfIdeal.charts X I
  let j := fun (U : X.affineOpens) (a : I.ideal U) =>
    Specs.SchemeFoundations.BlowupOfIdeal.chartImmersion M U a (e U a) ≫ G.ι.app U
  have hpoints (z : (blowup X I).left) :
      _root_.IsReduced ((blowup X I).left.presheaf.stalk z) ∧ q ⤳ z := by
    obtain ⟨U, a, w, hw⟩ := hcover z
    change j U a w = z at hw
    subst z
    let A := Γ(X, U.1)
    let R := CommRingCat.of (chartAlgebra (I.ideal U) a.val)
    let ν : CommRingCat.of A ⟶ R := CommRingCat.ofHom (algebraMap A R)
    have hproj : j U a ≫ π = Spec.map ν ≫ U.2.isoSpec.inv ≫ U.1.ι := (hj U a).2
    have : IsOpenImmersion (j U a) := (hj U a).1
    have : Nonempty U.1 := ⟨U.2.isoSpec.inv (Spec.map ν w)⟩
    have : IsDomain A := IsIntegral.component_integral U.1
    have ha : a.val ≠ 0 := chart_denominator_ne_zero (I.ideal U) a.val w
    have : IsDomain (Localization.Away a.val) := Localization.Away.isDomain ha
    have : IsDomain R := inferInstanceAs (IsDomain (chartAlgebra (I.ideal U) a.val))
    have hν : Function.Injective ν.hom := by
      intro b c hbc
      apply IsLocalization.injective (Localization.Away a.val)
        (powers_le_nonZeroDivisors_of_noZeroDivisors ha)
      exact congrArg Subtype.val hbc
    have hgeneric : Spec.map ν (genericPoint (Spec R)) = genericPoint (Spec A) := by
      rw [genericPoint_eq_bot_of_affine, genericPoint_eq_bot_of_affine]
      apply PrimeSpectrum.ext
      change Ideal.comap ν.hom ⊥ = ⊥
      exact (RingHom.injective_iff_ker_eq_bot ν.hom).mp hν
    have hηj : π (j U a (genericPoint (Spec R))) = η := by
      rw [← Scheme.Hom.comp_apply, hproj]
      simp only [Scheme.Hom.comp_apply, hgeneric]
      exact (genericPoint_eq_of_isOpenImmersion (U.2.isoSpec.inv ≫ U.1.ι))
    refine ⟨isReduced_of_injective _ (asIso ((j U a).stalkMap w)).commRingCatIsoToRingEquiv.injective,
      ?_⟩
    rw [← unique_q _ hηj]
    exact (genericPoint_specializes w).map (j U a).continuous
  have (z : (blowup X I).left) := (hpoints z).1
  have : IsReduced (blowup X I).left := isReduced_of_isReduced_stalk _
  have hgen : IsGenericPoint q Set.univ := isGenericPoint_iff_specializes.mpr
    fun z => iff_true_intro (hpoints z).2
  have : IrreducibleSpace (blowup X I).left := {
    isPreirreducible_univ := hgen.isIrreducible.isPreirreducible
    toNonempty := ⟨q⟩ }
  exact ⟨isIntegral_of_irreducibleSpace_of_isReduced _, hdom⟩

theorem openBlowupComparison : OpenBlowupComparisonStatement.{u} := by
  intro X I U
  let π := (blowup X I).hom
  let J := imageIdeal I U.ι
  let β := (blowup U.toScheme J).hom
  obtain ⟨_, _, _, _, _, _, _, g, hg, _⟩ := flatBaseChange I U.ι
  have hpb : IsPullback g β π U.ι := hg.2
  let h := (isPullback_morphismRestrict π U).flip
  let e := hpb.isoIsPullback _ _ h
  have he : e.hom ≫ π ∣_ U = β := hpb.isoIsPullback_hom_snd _ _ h
  refine ⟨e, he, ?_⟩
  change (I.comap π).comap (e.hom ≫ (π ⁻¹ᵁ U).ι) = (I.comap U.ι).comap β
  rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
    Category.assoc, ← morphismRestrict_ι, ← Category.assoc, he]

private theorem pointIdeal_support {X : Scheme.{u}} (p : X) (hp : IsClosed ({p} : Set X)) :
    ((pointIdeal p).support : Set X) = {p} := by
  rw [pointIdeal, Scheme.Hom.support_ker, Scheme.range_fromSpecResidueField, hp.closure_eq]

private theorem pointIdeal_restrict {X : Scheme.{u}} (U : X.Opens) (q : U.toScheme)
    (hp : IsClosed ({q.1} : Set X)) : (pointIdeal q.1).comap U.ι = pointIdeal q := by
  let f := X.fromSpecResidueField q.1
  let g := U.toScheme.fromSpecResidueField q
  let h := Spec.map (U.ι.residueFieldMap q)
  have : IsClosedImmersion f := isClosed_singleton_iff_isClosedImmersion.mp hp
  have : IsIso h := inferInstanceAs (IsIso (Spec.map (U.ι.residueFieldMap q)))
  have hpb : IsPullback h g f U.ι := IsPullback.of_horiz_isIso_mono
    ⟨U.ι.SpecMap_residueFieldMap_fromSpecResidueField q⟩
  let e := hpb.flip.isoPullback
  change f.ker.comap U.ι = g.ker
  calc
    f.ker.comap U.ι = (pullback.fst U.ι f).ker :=
      (Scheme.IdealSheafData.ker_fst_of_isClosedImmersion f U.ι).symm
    _ = (e.hom ≫ pullback.fst U.ι f).ker :=
      (Scheme.Hom.ker_comp_of_isIso e.hom (pullback.fst U.ι f)).symm
    _ = g.ker := congrArg Scheme.Hom.ker hpb.flip.isoPullback_hom_fst

private theorem pointIdeal_restrict_support {X : Scheme.{u}} (p : X)
    (hp : IsClosed ({p} : Set X)) (U : X.Opens) :
    (((pointIdeal p).comap U.ι).support : Set U.toScheme) = U.ι ⁻¹' {p} := by
  rw [Scheme.IdealSheafData.support_comap, Closeds.coe_preimage, pointIdeal_support p hp]

private theorem infinite_blowup_of_finite_support {X : Scheme.{u}} [Infinite X]
    (I : X.IdealSheafData) (hI : (I.support : Set X).Finite) :
    Infinite (blowup X I).left := by
  let V : X.Opens := I.support.compl
  let π := (blowup X I).hom
  have : IsIso (π ∣_ V) := offCenter X I
  have : Infinite V.toScheme := Set.infinite_coe_iff.mpr hI.infinite_compl
  exact Infinite.of_injective
    (fun x : V.toScheme => ((π ∣_ V).homeomorph.symm x).1)
    (Subtype.val_injective.comp (π ∣_ V).homeomorph.symm.injective)

theorem pointBlowupComponents : PointBlowupComponentsStatement.{u} := by
  intro ι X U hU p hp
  let I := pointIdeal p
  let π := (pointBlowup p).hom
  let J (i : ι) := I.comap (U i).ι
  let V (i : ι) := π ⁻¹ᵁ U i
  let β (i : ι) := (blowup (U i).toScheme (J i)).hom
  have hcompare (i : ι) : ∃ e : (blowup (U i).toScheme (J i)).left ≅ (V i).toScheme,
      e.hom ≫ (π ∣_ U i) = β i ∧
      (exceptional p).comap (e.hom ≫ (V i).ι) = (J i).comap (β i) :=
    openBlowupComparison I (U i)
  choose e he hE using fun i => hcompare i
  have hf (i : ι) : ((J i).support : Set (U i).toScheme).Finite := by
    rw [pointIdeal_restrict_support p hp]
    exact (Set.finite_singleton p).preimage (U i).ι.isOpenEmbedding.injective.injOn
  have hBl (i : ι) : IsIntegral (blowup (U i).toScheme (J i)).left ∧ IsDominant (β i) := by
    have := hU.integral i
    have := hU.infinite i
    apply integralBlowup (J i)
    intro hh
    exact Set.infinite_univ (by simpa [hh] using hf i)
  have hc : (⨆ i, V i) = ⊤ := π.iSup_preimage_eq_top hU.cover
  have hd : Pairwise fun i j => Disjoint (V i) (V j) := by
    intro i j hij
    change Disjoint (π ⁻¹ᵁ U i) (π ⁻¹ᵁ U j)
    rw [disjoint_iff, ← π.preimage_inf, disjoint_iff.mp (hU.disjoint hij)]
    rfl
  refine ⟨⟨hc, hd, fun i => (hU.closed i).preimage π.continuous, ?_, ?_⟩,
    openCoproduct V π hc hd, ?_, exceptionalCartier X I, ?_, ?_, ?_⟩
  · intro i
    have := (hBl i).1
    exact IsIntegral.of_isIso (e i).hom
  · intro i
    have := hU.infinite i
    have := infinite_blowup_of_finite_support (J i) (hf i)
    exact Infinite.of_injective (e i).schemeIsoToHomeo (e i).schemeIsoToHomeo.injective
  · have hmem : p ∈ ⨆ i, U i := hU.cover ▸ Opens.mem_top p
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hmem
    refine ⟨i, hi, fun j hj => ?_⟩
    by_contra hji
    have : p ∈ (⊥ : X.Opens) := disjoint_iff.mp (hU.disjoint hji) ▸ ⟨hj, hi⟩
    exact this
  · intro i h
    let q : (U i).toScheme := ⟨p, h⟩
    have hj : J i = pointIdeal q := pointIdeal_restrict (U i) q hp
    have H := hcompare i
    dsimp only [β] at H
    rw [hj] at H
    exact H
  · intro i h
    have hj : J i = ⊤ := by
      apply (Scheme.IdealSheafData.support_eq_bot_iff (J i)).mp
      apply SetLike.coe_injective
      rw [pointIdeal_restrict_support p hp, Closeds.coe_bot]
      refine Set.eq_empty_iff_forall_notMem.mpr fun q hq => h ?_
      have hpq : q.1 = p := Set.mem_singleton_iff.mp hq
      exact hpq ▸ q.2
    have : IsIso (β i) := by
      change IsIso (blowup (U i).toScheme (J i)).hom
      rw [hj]
      exact boundaryCases.2.1 (U i).toScheme
    have : IsIso ((e i).hom ≫ (π ∣_ U i)) := he i ▸ inferInstance
    have hrest : (exceptional p).comap (V i).ι = (J i).comap (π ∣_ U i) := by
      change (I.comap π).comap (V i).ι = (I.comap (U i).ι).comap (π ∣_ U i)
      rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
        morphismRestrict_ι]
    exact ⟨hj, IsIso.of_isIso_comp_left (e i).hom _, by
      rw [hrest, hj, Scheme.IdealSheafData.comap_top]⟩
  · intro i
    have : IsDominant ((e i).hom ≫ (π ∣_ U i)) := he i ▸ (hBl i).2
    exact IsDominant.of_comp (e i).hom (π ∣_ U i)

theorem pointBlowupSequence : PointBlowupSequenceStatement.{u} := by
  intro ι X Z S s
  induction s generalizing S with
  | nil X =>
    intro U f hU
    refine ⟨hU, hU, ?_, ?_⟩
    · change OpenCoproduct U (𝟙 X ≫ f)
      rw [Category.id_comp]
      exact openCoproduct U f hU.cover hU.disjoint
    · intro i
      change IsDominant (𝟙 X ∣_ U i)
      rw [morphismRestrict_id]
      exact (inferInstance : IsDominant (𝟙 (U i).toScheme))
  | @cons X Z p hp tail ih =>
    intro U f hU
    let π := (pointBlowup p).hom
    let V (i : ι) := π ⁻¹ᵁ U i
    have h := pointBlowupComponents U hU p hp
    obtain ⟨ht, hpart, hco, hdom⟩ := ih V (π ≫ f) h.partition
    refine ⟨⟨h, ht⟩, hpart, ?_, ?_⟩
    · change OpenCoproduct (fun i => tail.map ⁻¹ᵁ V i) ((tail.map ≫ π) ≫ f)
      rw [Category.assoc]
      exact hco
    · intro i
      change IsDominant ((tail.map ≫ π) ∣_ U i)
      rw [morphismRestrict_comp]
      change IsDominant ((tail.map ∣_ V i) ≫ (π ∣_ U i))
      have : IsDominant (tail.map ∣_ V i) := hdom i
      have : IsDominant (π ∣_ U i) := h.dominant i
      infer_instance

end

end SchemeFoundations.SmoothSurfaceComponents
