import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ChowCycleGroups
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CoherentModules
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierAndWeilDivisors
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.IntegralSchemeDimension
import Batteries.Tactic.OpenPrivate
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.KrullDimension.Module
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

open Opposite AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Topology
open scoped AlgebraicGeometry

universe u

namespace SchemeFoundations.ChowCycleGroups

open ChowCycleSpecs

open private StructureSheaf.stalkIsoₗ StructureSheaf.modulePresheafStalkIso
  from Mathlib.AlgebraicGeometry.StructureSheaf

noncomputable section

set_option linter.style.haveILetI false

abbrev pointDim := @ChowCycleSpecs.pointDim
abbrev Cycles := ChowCycleSpecs.Cycles
abbrev CyclePoint := ChowCycleSpecs.CyclePoint
abbrev reducedClosureIdeal := @ChowCycleSpecs.reducedClosureIdeal
abbrev reducedClosure := @ChowCycleSpecs.reducedClosure
abbrev reducedClosureι := @ChowCycleSpecs.reducedClosureι
abbrev toCycle := @ChowCycleSpecs.toCycle
abbrev cutCycle := @ChowCycleSpecs.cutCycle
abbrev moduleSupport := @ChowCycleSpecs.moduleSupport
abbrev moduleCycle := @ChowCycleSpecs.moduleCycle
abbrev closedCycle := @ChowCycleSpecs.closedCycle
abbrev closedModule := @ChowCycleSpecs.closedModule
abbrev pushGenerator := @ChowCycleSpecs.pushGenerator
abbrev properPush := @ChowCycleSpecs.properPush
abbrev PureRelativeDimension := @ChowCycleSpecs.PureRelativeDimension
abbrev PureDimensional := ChowCycleSpecs.PureDimensional
abbrev flatPull := @ChowCycleSpecs.flatPull
abbrev principalImage := @ChowCycleSpecs.principalImage
abbrev RationalEquivalence := @ChowCycleSpecs.RationalEquivalence
abbrev Chow := @ChowCycleSpecs.Chow
abbrev ChowCodim := @ChowCycleSpecs.ChowCodim
abbrev degree := @ChowCycleSpecs.degree

theorem finiteTypeNoetherian : finiteTypeNoetherianType.{u} := by
  intro k _ X p _ _
  have h₁ := LocallyOfFiniteType.isLocallyNoetherian p
  have h₂ := QuasiCompact.compactSpace_of_compactSpace p
  constructor

variable {X Y Z : Scheme.{u}}

abbrev cycleCoordinates : cycleCoordinatesType.{u} := ChowCycleSpecs.cycleCoordinates

def reducedClosureHomeo (x : X) : reducedClosure x ≃ₜ closure ({x} : Set X) :=
  Homeomorph.setCongr (Scheme.IdealSheafData.coe_support_vanishingIdeal _)

theorem reducedClosureDimension : reducedClosureDimensionType.{u} := by
  intro X x
  exact (reducedClosureHomeo x).isHomeomorph.topologicalKrullDim_eq _

theorem reducedClosureIntegral : reducedClosureIntegralType.{u} := by
  intro X x
  rw [isIntegral_iff_irreducibleSpace_and_isReduced]
  constructor
  · exact (reducedClosureHomeo x).irreducibleSpace_iff.mpr
      (isIrreducible_iff_irreducibleSpace.mp isIrreducible_singleton.closure)
  · let I := reducedClosureIdeal x
    change IsReduced I.subscheme
    have hcharts (U : X.affineOpens) : AlgebraicGeometry.IsReduced (I.subschemeCover.openCover.X U) := by
      have h : (I.ideal U).IsRadical := by
        change ((Scheme.IdealSheafData.vanishingIdeal (.closure {x})).ideal U).IsRadical
        rw [Scheme.IdealSheafData.vanishingIdeal_ideal]
        exact PrimeSpectrum.isRadical_vanishingIdeal _
      haveI : _root_.IsReduced (Γ(X, U) ⧸ I.ideal U) :=
        (Ideal.isRadical_iff_quotient_reduced _).mp h
      change IsReduced (Spec (CommRingCat.of (Γ(X, U) ⧸ I.ideal U)))
      infer_instance
    exact @IsReduced.of_openCover _ I.subschemeCover.openCover hcharts

theorem negativeCycles : negativeCyclesType.{u} := by
  intro X r h
  exact ⟨fun c d ↦ Finsupp.ext fun x ↦ (not_le_of_gt h x.property.1).elim⟩

theorem negativeChow : negativeChowType.{u} := by
  intro X _ r h
  letI := negativeCycles X r h
  exact (Quotient.mk_surjective : Function.Surjective (Quotient.mk _)).subsingleton

theorem closedModuleCoherent : closedModuleCoherentType.{u} := by
  intro Z X _ i _
  haveI : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian i
  exact SchemeFoundations.CoherentModules.closed_pushforward_coherent i _
    (SchemeFoundations.CoherentModules.coherent_structure_sheaf Z)

theorem flatPullSingle : flatPullSingleType.{u} := by
  intro X Y _ f _ r e h y
  simp [ChowCycleSpecs.flatPull, Finsupp.liftAddHom_apply]

theorem degreeFormula : degreeFormulaType.{u} := by
  intro k _ X p x
  simp only [ChowCycleSpecs.degree, Finsupp.liftAddHom_apply_single, zmultiplesHom_apply, one_smul]
  rw [Scheme.Hom.residueDegree_eq_finrank]

attribute [local instance] specializationOrder in
theorem principalOrderLength : principalOrderLengthType.{u} := by
  intro X _ _ x hx a b
  letI := krullDimLE_of_coheight_le (X := X) hx.le
  have ha := Ring.ord_ne_top a.property
  have hb := Ring.ord_ne_top b.property
  rw [Scheme.ord_eq_ordHom_of_coheight_eq_one hx]
  change Multiplicative.toAdd
    ((Ring.ordFrac (X.presheaf.stalk x) (IsLocalization.mk' X.functionField a.1 b)).unzeroD 1) = _
  rw [Ring.ordFrac_eq_div]
  rw [Ring.ordMonoidWithZeroHom_eq_coe _ a.property (ENat.natCast_toNat ha).symm,
    Ring.ordMonoidWithZeroHom_eq_coe _ b.property (ENat.natCast_toNat hb).symm]
  rw [← WithZero.coe_div]
  rfl

private lemma affine_support_preimage (F : X.Modules) {U : X.Opens} (hU : IsAffineOpen U)
    (N : ModuleCat.{u} Γ(X, U)) (e : tilde N ≅ F.restrict hU.fromSpec) :
    hU.fromSpec ⁻¹' moduleSupport F = Module.support Γ(X, U) N := by
  ext x
  let e₁ := (Scheme.Modules.toPresheaf _ ⋙ TopCat.Presheaf.stalkFunctor _ x).mapIso e
  let e₂ := (Scheme.Modules.restrictStalkNatIso hU.fromSpec x).app F
  have hp := x.isPrime
  let e₀ := ((StructureSheaf.stalkIsoₗ Γ(X, U) N x).toLinearEquiv.symm.trans
    (StructureSheaf.modulePresheafStalkIso Γ(X, U) N x).symm).toEquiv
  let eqv : LocalizedModule x.asIdeal.primeCompl N ≃ ModuleStalk F (hU.fromSpec x) :=
    e₀.trans (((forget Ab).mapIso (e₁ ≪≫ e₂)).toEquiv)
  exact ⟨fun h ↦ @Equiv.nontrivial _ _ eqv h, fun h ↦ @Equiv.nontrivial _ _ eqv.symm h⟩

theorem moduleSupportClosed : moduleSupportClosedType.{u} := by
  intro X _ F hF
  obtain ⟨ι, U, hcover, hU, hmodels⟩ :=
    (SchemeFoundations.CoherentModules.coherent_iff_finite_affine_cover X F).mp hF
  rw [← isOpen_compl_iff]
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨i, hxi⟩ := hcover.exists_mem x
  obtain ⟨N, hN, ⟨e⟩⟩ := hmodels i
  have hp := affine_support_preimage F (hU i) N e
  have hr : Set.range (hU i).fromSpec = U i := (hU i).range_fromSpec
  have ho : IsOpen ((hU i).fromSpec ⁻¹' (moduleSupport F)ᶜ) := by
    rw [Set.preimage_compl, hp, Module.support_eq_zeroLocus]
    exact (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl
  have hO := (hU i).fromSpec.isOpenEmbedding.isOpenMap _ ho
  apply Filter.mem_of_superset (hO.mem_nhds ?_) (Set.image_preimage_subset _ _)
  obtain ⟨z, rfl⟩ : x ∈ Set.range (hU i).fromSpec := hr.symm ▸ hxi
  exact ⟨z, hx, rfl⟩

theorem moduleCycleCoefficient : moduleCycleCoefficientType.{u} := by
  classical
  intro X _ r F x hF _
  change (if x.1 ∈ genericPointsIn (closure (moduleSupport F)) then _ else _) = _
  rw [(moduleSupportClosed F hF).closure_eq]

theorem moduleCycleZero : moduleCycleZeroType.{u} := by
  classical
  intro X _ r F hF h
  apply Finsupp.ext
  intro x
  change (if x.1 ∈ genericPointsIn (closure (moduleSupport F)) then _ else _) = 0
  rw [(moduleSupportClosed F hF).closure_eq, ite_eq_right (h x)]

theorem closedModuleSupport : closedModuleSupportType.{u} := by
  intro Z X _ i _
  ext x
  constructor
  · intro hx
    by_contra h
    let U : X.Opens := ⟨(Set.range i)ᶜ, i.isClosedEmbedding.isClosed_range.isOpen_compl⟩
    have hxU : x ∈ U := h
    have hU : i ⁻¹ᵁ U = ⊥ := by ext y; simp [U]
    haveI hzero : Subsingleton Γ(Z, i ⁻¹ᵁ U) :=
      CommRingCat.subsingleton_of_isTerminal (Z.sheaf.isTerminalOfEqEmpty hU)
    have : Subsingleton (ModuleStalk (closedModule i) x) := by
      refine ⟨fun a b ↦ ?_⟩
      obtain ⟨V, hVU, hxV, a₀, ha⟩ := (closedModule i).presheaf.exists_le_germ_eq a hxU
      obtain ⟨W, hWU, hxW, b₀, hb⟩ := (closedModule i).presheaf.exists_le_germ_eq b hxU
      have zero (T : X.Opens) (hTU : T ≤ U) (hxT : x ∈ T)
          (t : Γ((closedModule i), T)) :
          (closedModule i).presheaf.germ T x hxT t = 0 := by
        have hT : i ⁻¹ᵁ T = ⊥ := bot_unique <| (Opens.map i.base).monotone hTU |>.trans hU.le
        haveI : Subsingleton Γ(Z, i ⁻¹ᵁ T) :=
          CommRingCat.subsingleton_of_isTerminal (Z.sheaf.isTerminalOfEqEmpty hT)
        have ht : t = 0 := Subsingleton.elim (α := Γ(Z, i ⁻¹ᵁ T)) t 0
        rw [ht]
        exact map_zero (ConcreteCategory.hom ((closedModule i).presheaf.germ T x hxT))
      rw [← ha, ← hb, zero V hVU hxV a₀, zero W hWU hxW b₀]
    exact (not_nontrivial_iff_subsingleton.mpr this) hx
  · rintro ⟨z, rfl⟩
    let F : Z.Modules := SheafOfModules.unit Z.ringCatSheaf
    let g := TopCat.Presheaf.stalkPushforward Ab.{u} i.base F.presheaf z
    haveI : IsIso g :=
      TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing _
        i.isClosedEmbedding.isInducing F.presheaf z
    have h : Function.Surjective g := (ConcreteCategory.bijective_of_isIso g).surjective
    -- The unit presheaf is the additive presheaf underlying the structure sheaf.
    haveI : Nontrivial (ModuleStalk F z) := by
      let e := preservesColimitIso (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat Ab)
        ((OpenNhds.inclusion z).op ⋙ Z.presheaf)
      let e' : ModuleStalk F z ≃ (Z.presheaf.stalk z : Type u) :=
        ((forget Ab).mapIso e).toEquiv.symm
      exact e'.nontrivial
    exact h.nontrivial

open Classical in
private lemma pushGenerator_apply (f : X ⟶ Y) {r : ℤ} (x : CyclePoint X r)
    (y : CyclePoint Y r) :
    pushGenerator f x y = if f x.1 = y.1 then (f.residueDegree x.1 : ℤ) else 0 := by
  classical
  change ChowCycleSpecs.pushGenerator f x y = _
  by_cases hxy : f x.1 = y.1
  · have h : HasDimension (pointDim (f x.1)) r := hxy ▸ y.property
    have e : (⟨f x.1, h⟩ : CyclePoint Y r) = y := Subtype.ext hxy
    rw [ChowCycleSpecs.pushGenerator, dite_eq_left h, e, ite_eq_left hxy, Finsupp.single_eq_same]
  · unfold ChowCycleSpecs.pushGenerator
    split
    · rename_i h
      have h' : (⟨f x.1, h⟩ : CyclePoint Y r) ≠ y := fun eq ↦ hxy (congrArg Subtype.val eq)
      simp [h']
    · simp

theorem properPushMap : properPushMapType.{u} := by
  classical
  intro X Y _ _ f _ r c
  let emb : CyclePoint X r ↪ X := ⟨Subtype.val, Subtype.val_injective⟩
  let D := AlgebraicCycle.map f pointDim pointDim (toCycle c)
  have hD : D.support ⊆ {y : Y | HasDimension (pointDim y) r} := by
    apply Function.locallyFinsupp.support_map_subset_of_forall_mem
      _ _ _ {x : X | HasDimension (pointDim x) r}
    · intro x hx
      by_contra h
      exact hx (toCycle_apply_of_not_dim c x h)
    · intro x hx h
      by_cases he : pointDim x = pointDim (f x)
      · exact ⟨hx.1, he.symm.trans hx.2⟩
      · exact (h (by simp [AlgebraicCycle.mapCoeff, he])).elim
  ext y
  by_cases hy : HasDimension (pointDim y) r
  · let y' : CyclePoint Y r := ⟨y, hy⟩
    rw [show toCycle (properPush f r c) y = properPush f r c y' from
      toCycle_apply_of_dim _ y']
    change _ = D y
    unfold D AlgebraicCycle.map
    rw [Function.locallyFinsupp.map_apply, finsum_mem_def]
    rw [finsum_eq_finsetSum_of_support_subset (s := c.support.map emb)]
    · rw [Finset.sum_map]
      simp only [ChowCycleSpecs.properPush, Finsupp.liftAddHom_apply,
        zmultiplesHom_apply, Finsupp.sum, Finsupp.finsetSum_apply]
      apply Finset.sum_congr rfl
      intro x _
      change _ = (f ⁻¹' {y}).indicator _ x.1
      dsimp only [y']
      by_cases he : f x.1 = y
      · have hh : pointDim x.1 = pointDim (f x.1) :=
          x.property.2.trans ((congrArg pointDim he).trans hy.2).symm
        simp [pushGenerator_apply, he, AlgebraicCycle.mapCoeff, hh]
      · simp [pushGenerator_apply, he]
    · intro x hx
      by_contra h
      have hc : toCycle c x = 0 := by
        change (c.embDomain emb) x = 0
        exact Finsupp.notMem_support_iff.mp (by rwa [Finsupp.support_embDomain])
      apply hx
      simp [hc]
  · rw [toCycle_apply_of_not_dim _ _ hy]
    exact (not_not.mp (fun hn ↦ hy (hD hn))).symm

private lemma pointDim_closedImmersion (i : Z ⟶ X) [IsClosedImmersion i] (x : Z) :
    pointDim (i x) = pointDim x := by
  change topologicalKrullDim (closure ({i x} : Set X)) =
    topologicalKrullDim (closure ({x} : Set Z))
  rw [← Set.image_singleton, i.isClosedEmbedding.closure_image_eq]
  exact ((i.isClosedEmbedding.isEmbedding.homeomorphImage _).isHomeomorph.topologicalKrullDim_eq _).symm

private theorem residueFieldMap_bijective (i : Z ⟶ X) [IsPreimmersion i] (x : Z) :
    Function.Bijective (i.residueFieldMap x) := by
  refine ⟨(i.residueFieldMap x).hom.injective, fun a ↦ ?_⟩
  obtain ⟨b, rfl⟩ := Z.residue_surjective x a
  obtain ⟨c, rfl⟩ := i.stalkMap_surjective x b
  refine ⟨X.residue (i x) c, ?_⟩
  exact congrArg (fun g : X.presheaf.stalk (i x) ⟶ Z.residueField x ↦ g c)
    (Scheme.residue_residueFieldMap i x)

open SchemeFoundations.Specs.IntegralSchemeDimension (residueFieldAlgebra) in
private def residueFieldAlgebraIso {k : Type u} [Field k]
    (p : X ⟶ Spec (.of k)) (i : Z ⟶ X) [IsPreimmersion i] (x : Z) :
    letI := residueFieldAlgebra p (i x)
    letI := residueFieldAlgebra (i ≫ p) x
    X.residueField (i x) ≃ₐ[k] Z.residueField x := by
  letI := residueFieldAlgebra p (i x)
  letI := residueFieldAlgebra (i ≫ p) x
  refine AlgEquiv.ofRingEquiv (f := RingEquiv.ofBijective (i.residueFieldMap x).hom
    (residueFieldMap_bijective i x)) ?_
  intro a
  change ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop ≫ X.Γevaluation (i x) ≫
    i.residueFieldMap x) a = ((Scheme.ΓSpecIso (.of k)).inv ≫
      (i ≫ p).appTop ≫ Z.Γevaluation x) a
  rw [Scheme.Γevaluation_naturality i x, Scheme.Hom.comp_appTop, Category.assoc]

attribute [local instance] specializationOrder in
private lemma pointDim_residue_trdeg {k : Type u} [Field k]
    (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p] (x : X) :
    letI := SchemeFoundations.Specs.IntegralSchemeDimension.residueFieldAlgebra p x
    ∃ d : ℕ, pointDim x = (d : WithBot ℕ∞) ∧ Algebra.trdeg k (X.residueField x) = (d : Cardinal) := by
  let W := reducedClosure x
  let i : W ⟶ X := reducedClosureι x
  have hi : Set.range i = closure ({x} : Set X) := by
    rw [Scheme.IdealSheafData.range_subschemeι, ChowCycleSpecs.reducedClosureIdeal,
      Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  obtain ⟨z, hz⟩ := hi.symm ▸ (subset_closure (Set.mem_singleton x) : x ∈ closure ({x} : Set X))
  letI : IsIntegral W := reducedClosureIntegral x
  have hgen : IsGenericPoint z (Set.univ : Set W) := by
    change closure ({z} : Set W) = Set.univ
    apply i.isClosedEmbedding.injective.image_injective
    rw [← i.isClosedEmbedding.closure_image_eq, Set.image_singleton, hz, Set.image_univ, hi]
  have h₀ : Order.coheight z = 0 := Order.coheight_eq_zero.mpr fun w _ ↦ hgen.specializes trivial
  have hdim : ringKrullDim (W.presheaf.stalk z) = 0 := by
    rw [ringKrullDim_stalk_eq_coheight, h₀]
    rfl
  haveI : QuasiCompact (i ≫ p) := inferInstance
  obtain ⟨d, h, t, hd, hh, ht, hs⟩ :=
    SchemeFoundations.IntegralSchemeDimension.stalk_dimension k W (i ≫ p) z
  have hh₀ : h = 0 := by rw [hdim] at hh; exact_mod_cast hh.symm
  have htd : t = d := by omega
  subst t
  refine ⟨d, (reducedClosureDimension _).symm.trans hd, ?_⟩
  letI := SchemeFoundations.Specs.IntegralSchemeDimension.residueFieldAlgebra p (i z)
  letI := SchemeFoundations.Specs.IntegralSchemeDimension.residueFieldAlgebra (i ≫ p) z
  have hh := (residueFieldAlgebraIso p i z).trdeg_eq.trans ht
  convert hh using 1
  exact congrArg (fun w : X ↦ letI :=
    SchemeFoundations.Specs.IntegralSchemeDimension.residueFieldAlgebra p w
    Algebra.trdeg k (X.residueField w)) hz.symm

attribute [local instance] specializationOrder in
theorem principalImageFull : principalImageFullType.{u} := by
  classical
  intro k _ Z X _ _ p _ i _ r hdim D
  haveI : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace i
  haveI : QuasiCompact p := quasiCompact_of_compactSpace p
  apply toCycle_cutCycle
  apply Function.locallyFinsupp.support_map_subset_of_forall_mem
    _ _ _ {x : Z | Order.coheight x = 1} _ D.property
  intro x hx _
  have hclose := pointDim_closedImmersion i x
  change HasDimension (pointDim (i x)) r
  rw [hclose]
  obtain ⟨d, h, t, hd, hh, ht, hs⟩ :=
    SchemeFoundations.IntegralSchemeDimension.stalk_dimension k Z (i ≫ p) x
  obtain ⟨n, hn, hn'⟩ := pointDim_residue_trdeg (i ≫ p) x
  have hd' : (d : WithBot ℕ∞) = ((r + 1).toNat : WithBot ℕ∞) := hd.symm.trans hdim.2
  have hh' : h = 1 := by
    rw [ringKrullDim_stalk_eq_coheight, show Order.coheight x = 1 from hx] at hh
    exact_mod_cast hh.symm
  have hn'' : n = t := by exact_mod_cast hn'.symm.trans ht
  have hdn : d = (r + 1).toNat := by exact_mod_cast hd'
  have hr : 0 ≤ r := by omega
  exact ⟨hr, hn.trans (by congr 1; omega)⟩

set_option backward.isDefEq.respectTransparency false in
private def restrictStalkLinearMap (f : Z ⟶ X) [IsOpenImmersion f] (F : X.Modules) (z : Z) :
    ModuleStalk F (f z) →ₛₗ[(f.stalkMap z).hom] ModuleStalk (F.restrict f) z where
  toFun := (Scheme.Modules.restrictStalkNatIso f z).inv.app F
  map_add' := map_add (ConcreteCategory.hom ((Scheme.Modules.restrictStalkNatIso f z).inv.app F))
  map_smul' a m := by
    let e : (F.restrict f).presheaf.stalk z ≅ F.presheaf.stalk (f z) :=
      (Scheme.Modules.restrictStalkNatIso f z).app F
    obtain ⟨U, hzU, b, hb⟩ := Z.presheaf.exists_germ_eq ((f.stalkMap z) a)
    obtain ⟨V, hVU, hzV, s, hs⟩ := (F.restrict f).presheaf.exists_le_germ_eq (e.inv m) hzU
    let c := Z.presheaf.map (homOfLE hVU).op b
    have hc : Z.presheaf.germ V z hzV c = (f.stalkMap z) a :=
      (Z.presheaf.germ_res_apply _ _ _ _).trans hb
    let a₀ := (f.appIso V).inv c
    have ha₀ : X.presheaf.germ (f ''ᵁ V) (f z) (by simpa) a₀ = a := by
      apply (ConcreteCategory.bijective_of_isIso (f.stalkMap z)).injective
      rw [f.germ_stalkMap_apply]
      change (Z.presheaf.germ (f ⁻¹ᵁ (f ''ᵁ V)) z _)
        (f.app (f ''ᵁ V) a₀) = f.stalkMap z a
      rw [← Z.presheaf.germ_res_apply (homOfLE (f.preimage_image_eq V).ge) z hzV]
      change Z.presheaf.germ V z hzV ((f.appLE (f ''ᵁ V) V _) a₀) = _
      rw [← f.appIso_hom', show (f.appIso V).hom a₀ = c from
        ConcreteCategory.congr_hom (Iso.inv_hom_id (f.appIso V)) c]
      exact hc
    have he (t : Γ(F.restrict f, V)) :
        e.hom ((F.restrict f).presheaf.germ V z hzV t) =
        F.presheaf.germ (f ''ᵁ V) (f z) (by simpa) ((F.restrictAppIso f V).hom t) :=
      ConcreteCategory.congr_hom (Scheme.Modules.germ_restrictStalkNatIso_hom_app f z F hzV) t
    let m₀ := (F.restrictAppIso f V).hom s
    have hm : F.presheaf.germ (f ''ᵁ V) (f z) (by simpa) m₀ = m := by
      rw [← he, hs]
      exact ConcreteCategory.congr_hom e.inv_hom_id m
    change e.inv (a • m) = (f.stalkMap z).hom a • (e.inv m : ModuleStalk (F.restrict f) z)
    have hg : (F.restrict f).presheaf.germ V z hzV (c • s) =
        (Z.presheaf.germ V z hzV c : Z.presheaf.stalk z) •
          ((F.restrict f).presheaf.germ V z hzV s : ModuleStalk (F.restrict f) z) :=
      PresheafOfModules.germ_smul (R := Z.presheaf) (F.restrict f).val z V hzV c s
    rw [← hc, ← hs, ← hg]
    apply (ConcreteCategory.bijective_of_isIso e.hom).injective
    rw [show e.hom (e.inv _) = _ from ConcreteCategory.congr_hom e.inv_hom_id _, he]
    have hg' : F.presheaf.germ (f ''ᵁ V) (f z) (by simpa) (a₀ • m₀) =
        (X.presheaf.germ (f ''ᵁ V) (f z) (by simpa) a₀ : X.presheaf.stalk (f z)) •
          (F.presheaf.germ (f ''ᵁ V) (f z) (by simpa) m₀ : ModuleStalk F (f z)) :=
      PresheafOfModules.germ_smul (R := X.presheaf) F.val (f z) (f ''ᵁ V) (by simpa) a₀ m₀
    rw [← ha₀, ← hm, ← hg']
    exact congrArg (fun t : Γ(F, f ''ᵁ V) ↦ F.presheaf.germ (f ''ᵁ V) (f z) (by simpa) t)
      (Scheme.Modules.smul_restrictAppIso_hom_apply f F V c s).symm

private lemma eq_of_generic_specializes {T : Type*} [TopologicalSpace T] [T0Space T]
    {x y : T} (hx : x ∈ genericPoints T) (h : y ⤳ x) : y = x := by
  have hs : closure ({x} : Set T) ⊆ closure ({y} : Set T) :=
    specializes_iff_closure_subset.mp h
  exact (show IsGenericPoint y (closure ({y} : Set T)) from rfl).eq
    (show IsGenericPoint x (closure ({y} : Set T)) from
      Set.Subset.antisymm hs (hx.2 isIrreducible_singleton.closure hs))

private lemma localized_support_subset_closedPoint {R S M N : Type u}
    [CommRing R] [CommRing S] [IsLocalRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [Module.Finite R M]
    [AddCommGroup N] [Module R N] [Module S N] [IsScalarTower R S N]
    (p : PrimeSpectrum R) [IsLocalization.AtPrime S p.asIdeal]
    (l : M →ₗ[R] N) [IsLocalizedModule p.asIdeal.primeCompl l]
    (hmin : ∀ q ∈ Module.support R M, q ≤ p → q = p) :
    Module.support S N ⊆ {IsLocalRing.closedPoint S} := by
  have hfp := p.isPrime
  have hf : Module.Finite S N := Module.Finite.of_isLocalizedModule p.asIdeal.primeCompl l
  have hann : Module.annihilator R M ≤ (Module.annihilator S N).comap (algebraMap R S) := by
    intro a ha
    rw [Ideal.mem_comap, Module.mem_annihilator]
    intro n
    obtain ⟨⟨m, s⟩, hs⟩ := IsLocalizedModule.surj p.asIdeal.primeCompl l n
    change (s : R) • n = l m at hs
    apply IsLocalizedModule.smul_injective l s
    change (s : R) • (algebraMap R S a • n) = (s : R) • (0 : N)
    rw [IsScalarTower.algebraMap_smul, smul_comm (s : R) a, hs, ← map_smul,
      Module.mem_annihilator.mp ha m, map_zero, smul_zero]
  intro q hq
  have hqR : PrimeSpectrum.comap (algebraMap R S) q ∈ Module.support R M :=
    Module.mem_support_iff_of_finite.mpr
      (hann.trans (Ideal.comap_mono (Module.mem_support_iff_of_finite.mp hq)))
  have hpq := hmin (PrimeSpectrum.comap (algebraMap R S) q) hqR
    ((IsLocalization.AtPrime.primeSpectrumOrderIso S p.asIdeal q).property)
  apply Set.mem_singleton_iff.mpr
  apply PrimeSpectrum.localization_comap_injective S p.asIdeal.primeCompl
  rw [hpq]
  exact PrimeSpectrum.ext (IsLocalization.AtPrime.under_maximalIdeal S p.asIdeal).symm

private lemma support_comap_of_semilinearEquiv {R S M N : Type u}
    [CommRing R] [CommRing S] [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module S N] [Module.Finite R M] [Module.Finite S N]
    (e : R ≃+* S) [RingHomInvPair e.toRingHom e.symm.toRingHom]
    [RingHomInvPair e.symm.toRingHom e.toRingHom]
    (E : M ≃ₛₗ[e.toRingHom] N) (q : PrimeSpectrum S) :
    PrimeSpectrum.comap e.toRingHom q ∈ Module.support R M ↔ q ∈ Module.support S N := by
  have ha : Module.annihilator R M = (Module.annihilator S N).comap e.toRingHom := by
    ext a
    simp only [Ideal.mem_comap, Module.mem_annihilator]
    refine ⟨fun h n ↦ ?_, fun h m ↦ ?_⟩
    · obtain ⟨m, rfl⟩ := E.surjective n
      rw [← E.map_smulₛₗ, h, map_zero]
    · apply E.injective
      rw [E.map_smulₛₗ, h, map_zero]
  rw [Module.mem_support_iff_of_finite, Module.mem_support_iff_of_finite, ha]
  exact ⟨fun h ↦ by
    intro a ha
    obtain ⟨b, rfl⟩ := e.surjective a
    exact h ha, Ideal.comap_mono⟩

private lemma finiteLength_of_support_closedPoint {R M : Type u}
    [CommRing R] [IsNoetherianRing R] [AddCommGroup M] [Module R M] [Module.Finite R M]
    [IsLocalRing R] (hs : Module.support R M = {IsLocalRing.closedPoint R}) :
    IsFiniteLength R M := by
  let I := Module.annihilator R M
  have hdim : ringKrullDim (R ⧸ I) ≤ 0 := by
    rw [← Module.supportDim_eq_ringKrullDim_quotient_annihilator]
    have : Subsingleton (Module.support R M) := by rw [hs]; infer_instance
    exact Order.krullDim_nonpos_of_subsingleton
  have hd : Ring.KrullDimLE 0 (R ⧸ I) := by
    rwa [Ring.krullDimLE_iff, Nat.cast_zero]
  have hA : IsArtinianRing (R ⧸ I) := isArtinianRing_iff_krullDimLE_zero.mpr hd
  letI := (Module.isTorsionBySet_annihilator R M).module
  have ht : IsScalarTower R (R ⧸ I) M := (Module.isTorsionBySet_annihilator R M).isScalarTower
  have hfin : Module.Finite (R ⧸ I) M := Module.Finite.of_restrictScalars_finite R _ _
  rw [isFiniteLength_iff_isNoetherian_isArtinian]
  exact ⟨inferInstance, isArtinian_of_surjective_algebraMap (M := M) (S := R) (R := R ⧸ I) (Ideal.Quotient.mk_surjective (I := I))⟩

open private SchemeFoundations.LineBundles.stalkMap from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles

set_option backward.isDefEq.respectTransparency false in
private lemma coherent_generic_stalk {X : Scheme.{u}} [IsLocallyNoetherian X]
    (F : X.Modules) (η : X) (hF : IsCoherent F) (hη : η ∈ genericPointsIn (moduleSupport F)) :
    Module.Finite (X.presheaf.stalk η) (ModuleStalk F η) ∧
      Module.support (X.presheaf.stalk η) (ModuleStalk F η) =
        {IsLocalRing.closedPoint (X.presheaf.stalk η)} := by
  obtain ⟨ι, U, hcover, hU, hmodels⟩ :=
    (SchemeFoundations.CoherentModules.coherent_iff_finite_affine_cover X F).mp hF
  obtain ⟨i, hi⟩ := hcover.exists_mem η
  obtain ⟨N, hN, ⟨e⟩⟩ := hmodels i
  let f := (hU i).fromSpec
  obtain ⟨p, rfl⟩ : η ∈ Set.range f := (hU i).range_fromSpec.symm ▸ hi
  let R := Γ(X, U i)
  let S := (Spec R).presheaf.stalk p
  let L := ModuleStalk (tilde N) p
  let B := X.presheaf.stalk (f p)
  let M := ModuleStalk F (f p)
  have hp := p.isPrime
  letI : Algebra R S := (StructureSheaf.toStalk R p).hom.toAlgebra
  letI : Module R L := Module.compHom L (algebraMap R S)
  haveI : IsScalarTower R S L := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  haveI : IsLocalization.AtPrime S p.asIdeal := StructureSheaf.IsLocalization.to_stalk R p
  let l : (N : Type u) →ₗ[R] L := StructureSheaf.toStalkₗ R (N : Type u) p
  haveI : IsLocalizedModule p.asIdeal.primeCompl l := by
    change IsLocalizedModule p.asIdeal.primeCompl (tilde.toStalk N p).hom
    infer_instance
  have hfinL : Module.Finite S L := Module.Finite.of_isLocalizedModule p.asIdeal.primeCompl l
  obtain ⟨η', hη', heq⟩ := hη
  have hmin (q : PrimeSpectrum R) (hq : q ∈ Module.support R N) (hqp : q ≤ p) : q = p := by
    have hqF : f q ∈ moduleSupport F := by
      change q ∈ f ⁻¹' moduleSupport F
      rwa [affine_support_preimage F (hU i) N e]
    let q' : moduleSupport F := ⟨f q, hqF⟩
    have hsp : q' ⤳ η' := by
      apply IsInducing.subtypeVal.specializes_iff.mp
      change f q ⤳ η'.1
      rw [heq]
      exact ((PrimeSpectrum.le_iff_specializes _ _).mp hqp).map f.continuous
    exact f.isOpenEmbedding.injective ((congrArg Subtype.val
      (eq_of_generic_specializes hη' hsp)).trans heq)
  have hloc := localized_support_subset_closedPoint (S := (S : Type u))
    (N := (L : Type u)) p l hmin
  let σ : B ≃+* S := (asIso (f.stalkMap p)).commRingCatIsoToRingEquiv
  haveI : RingHomInvPair σ.toRingHom σ.symm.toRingHom := RingHomInvPair.of_ringEquiv σ
  haveI : RingHomInvPair σ.symm.toRingHom σ.toRingHom := RingHomInvPair.of_ringEquiv σ.symm
  let l₁ : M →ₛₗ[σ.toRingHom] ModuleStalk (F.restrict f) p := restrictStalkLinearMap f F p
  let l₂ := SchemeFoundations.LineBundles.stalkMap e.inv p
  let m : M →ₛₗ[σ.toRingHom] L := {
    toFun := fun a ↦ l₂ (l₁ a)
    map_add' := fun a b ↦ by rw [map_add, map_add]
    map_smul' := fun a b ↦ by rw [l₁.map_smulₛₗ, l₂.map_smul] }
  have hl₁ : Function.Bijective l₁ := ConcreteCategory.bijective_of_isIso
    ((Scheme.Modules.restrictStalkNatIso f p).inv.app F)
  have hl₂ : Function.Bijective l₂ := ConcreteCategory.bijective_of_isIso
    ((Scheme.Modules.toPresheaf _ ⋙ TopCat.Presheaf.stalkFunctor Ab.{u} p).map e.inv)
  let E : M ≃ₛₗ[σ.toRingHom] L := LinearEquiv.ofBijective m (hl₂.comp hl₁)
  have hfinM : Module.Finite B M := Module.Finite.of_surjective E.symm.toLinearMap E.symm.surjective
  refine ⟨hfinM, ?_⟩
  have hsub : Module.support B M ⊆ {IsLocalRing.closedPoint B} := by
    intro Q hQ
    let q := PrimeSpectrum.comap σ.symm.toRingHom Q
    have hcom : PrimeSpectrum.comap σ.toRingHom q = Q := by
      apply PrimeSpectrum.ext
      change (Q.asIdeal.comap σ.symm.toRingHom).comap σ.toRingHom = Q.asIdeal
      rw [Ideal.comap_comap]
      simp
    have hq : q ∈ Module.support S L := (support_comap_of_semilinearEquiv σ E q).mp (hcom.symm ▸ hQ)
    have hqeq : q = IsLocalRing.closedPoint S := hloc hq
    rw [← hcom, hqeq]
    apply Set.mem_singleton_iff.mpr
    change PrimeSpectrum.comap (f.stalkMap p).hom (IsLocalRing.closedPoint S) =
      IsLocalRing.closedPoint B
    exact IsLocalRing.comap_closedPoint (f.stalkMap p).hom
  have hnt : Nontrivial M := by
    change f p ∈ moduleSupport F
    rw [← heq]
    exact η'.property
  obtain ⟨q, hq⟩ := Module.nonempty_support_of_nontrivial (R := B) (M := M)
  have heq' : q = IsLocalRing.closedPoint B := hsub hq
  exact hsub.antisymm (Set.singleton_subset_iff.mpr (heq' ▸ hq))

theorem genericStalkSupport : genericStalkSupportType.{u} := by
  intro X _ F η hF hη
  exact (coherent_generic_stalk F η hF hη).2

theorem genericStalkLength : genericStalkLengthType.{u} := by
  intro X _ F η hF hη
  obtain ⟨hfin, hs⟩ := coherent_generic_stalk F η hF hη
  exact finiteLength_of_support_closedPoint hs

private lemma flat_generalizing (f : X ⟶ Y) [Flat f] : GeneralizingMap f := by
  intro x y h
  obtain ⟨v, hv⟩ : y ∈ Set.range (Y.fromSpecStalk (f x)) := by
    rw [Scheme.range_fromSpecStalk]
    exact h
  have hsp : v ⤳ (Spec.map (f.stalkMap x)) (IsLocalRing.closedPoint (X.presheaf.stalk x)) :=
    IsLocalRing.specializes_closedPoint v |>.trans
      (specializes_of_eq (IsLocalRing.comap_closedPoint (f.stalkMap x).hom).symm)
  obtain ⟨w, hw, hwv⟩ := (Flat.stalkMap f x).generalizingMap_comap hsp
  refine ⟨X.fromSpecStalk x w, ?_, ?_⟩
  · exact (hw.map (X.fromSpecStalk x).continuous).trans
      (specializes_of_eq Scheme.fromSpecStalk_closedPoint)
  · change (X.fromSpecStalk x ≫ f) w = y
    rw [← Scheme.SpecMap_stalkMap_fromSpecStalk]
    exact (congrArg (Y.fromSpecStalk (f x)) hwv).trans hv

private lemma mem_genericPoints_of_specializes {T : Type*} [TopologicalSpace T] [QuasiSober T]
    {x : T} (hx : ∀ y, y ⤳ x → y = x) : x ∈ genericPoints T := by
  obtain ⟨C, hC, hsub⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible _
    (isIrreducible_singleton (x := x)).closure
  let y := hC.1.genericPoint
  have hy : IsGenericPoint y C := hC.1.isGenericPoint_genericPoint
    (isClosed_of_mem_irreducibleComponents _ hC)
  have he : y = x := hx y (hy.specializes (hsub (subset_closure rfl)))
  rw [he] at hy
  change closure {x} ∈ irreducibleComponents T
  rwa [hy]

private lemma flat_inverseImage_generic {X Y : Scheme.{u}} (f : X ⟶ Y) [Flat f] (y : Y)
    (z : (inverseImageClosure f y).subscheme)
    (hz : z ∈ genericPoints (inverseImageClosure f y).subscheme) :
    f ((inverseImageClosure f y).subschemeι z) = y := by
  let I := reducedClosureIdeal y
  let V := I.subscheme
  let g : (I.comap f).subscheme ⟶ V := (I.comapIso f).hom ≫ pullback.snd f I.subschemeι
  letI : IsIntegral V := reducedClosureIntegral y
  have hg : g ≫ I.subschemeι = (I.comap f).subschemeι ≫ f := by
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, I.comapIso_hom_fst]
  have H : g z = genericPoint V := by
    obtain ⟨w, hw, hgw⟩ := flat_generalizing g (genericPoint_specializes (g z))
    simpa only [eq_of_generic_specializes hz hw] using hgw
  have hv : I.subschemeι (genericPoint V) = y := by
    have h₁ : IsGenericPoint (I.subschemeι (genericPoint V)) (closure ({y} : Set Y)) := by
      change closure ({I.subschemeι (genericPoint V)} : Set Y) = closure {y}
      rw [← Set.image_singleton, I.subschemeι.isClosedEmbedding.closure_image_eq,
        genericPoint_closure, Set.image_univ, I.range_subschemeι]
      exact Scheme.IdealSheafData.coe_support_vanishingIdeal _
    exact h₁.eq rfl
  exact (congrArg (fun a : (I.comap f).subscheme ⟶ Y ↦ a z) hg).symm.trans
    (congrArg I.subschemeι H |>.trans hv)

private lemma flat_inverseImage_asFiber_generic {X Y : Scheme.{u}} (f : X ⟶ Y) [Flat f] (y : Y)
    (z : (inverseImageClosure f y).subscheme)
    (hz : z ∈ genericPoints (inverseImageClosure f y).subscheme) :
    f.asFiber ((inverseImageClosure f y).subschemeι z) ∈
      genericPoints (f.fiber (f ((inverseImageClosure f y).subschemeι z))) := by
  let I := inverseImageClosure f y
  let x := I.subschemeι z
  have hx : f x = y := flat_inverseImage_generic f y z hz
  apply mem_genericPoints_of_specializes
  intro w hw
  have hp : f (f.fiberι (f x) w) = y := by
    have hh : f.fiberι (f x) w ∈ Set.range (f.fiberι (f x)) := ⟨w, rfl⟩
    rw [f.range_fiberι] at hh
    exact (show f (f.fiberι (f x) w) = f x from hh).trans hx
  have hr : f.fiberι (f x) w ∈ Set.range I.subschemeι := by
    rw [I.range_subschemeι]
    change f.fiberι (f x) w ∈ ((reducedClosureIdeal y).comap f).support
    rw [Scheme.IdealSheafData.support_comap]
    change f (f.fiberι (f x) w) ∈ (reducedClosureIdeal y).support
    rw [hp]
    exact subset_closure rfl
  obtain ⟨z', hz'⟩ := hr
  have hs : z' ⤳ z := by
    apply I.subschemeι.isClosedEmbedding.isInducing.specializes_iff.mp
    rw [hz']
    change _ ⤳ x
    have h := hw.map (f.fiberι (f x)).continuous
    change (f.fiberι (f x)) w ⤳ (f.fiberι (f x)) (f.asFiber x) at h
    rwa [f.fiberι_asFiber] at h
  apply (f.fiberι (f x)).isEmbedding.injective
  rw [f.fiberι_asFiber, ← hz', eq_of_generic_specializes hz hs]

open SchemeFoundations.Specs.IntegralSchemeDimension (residueFieldAlgebra) in
private lemma residueFieldAlgebra_tower {k : Type u} [Field k]
    (p : Y ⟶ Spec (.of k)) (f : X ⟶ Y) (x : X) :
    letI := residueFieldAlgebra p (f x)
    letI := (f.residueFieldMap x).hom.toAlgebra
    letI := residueFieldAlgebra (f ≫ p) x
    IsScalarTower k (Y.residueField (f x)) (X.residueField x) := by
  letI : Algebra k (Y.residueField (f x)) := residueFieldAlgebra p (f x)
  letI : Algebra (Y.residueField (f x)) (X.residueField x) := (f.residueFieldMap x).hom.toAlgebra
  letI : Algebra k (X.residueField x) := residueFieldAlgebra (f ≫ p) x
  exact IsScalarTower.of_algebraMap_eq' (by
    change ((Scheme.ΓSpecIso (.of k)).inv ≫ (f ≫ p).appTop ≫ X.Γevaluation x).hom =
      ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop ≫ Y.Γevaluation (f x) ≫ f.residueFieldMap x).hom
    rw [Scheme.Γevaluation_naturality, Scheme.Hom.comp_appTop, Category.assoc])

open SchemeFoundations.Specs.IntegralSchemeDimension (residueFieldAlgebra) in
private lemma trdeg_asFiber (f : X ⟶ Y) (x : X) :
    let K := Y.residueField (f x)
    let L := X.residueField x
    letI : Algebra K L := (f.residueFieldMap x).hom.toAlgebra
    letI : Algebra K ((f.fiber (f x)).residueField (f.asFiber x)) :=
      @residueFieldAlgebra (K : Type u) _ _ (f.fiberToSpecResidueField (f x)) (f.asFiber x)
    Algebra.trdeg K ((f.fiber (f x)).residueField (f.asFiber x)) = Algebra.trdeg K L := by
  let K := Y.residueField (f x)
  let L := X.residueField x
  let q := f.fiberToSpecResidueField (f x)
  let g := f.asFiberHom x
  let w : Spec L := IsLocalRing.closedPoint L
  letI : Algebra K L := (f.residueFieldMap x).hom.toAlgebra
  letI : Algebra K ((f.fiber (f x)).residueField (g w)) :=
    @residueFieldAlgebra (K : Type u) _ _ q (g w)
  letI : Algebra K ((Spec L).residueField w) := @residueFieldAlgebra (K : Type u) _ _ (g ≫ q) w
  let b := (Scheme.Spec.residueFieldIsoOfField (k := L) w).commRingCatIsoToRingEquiv
  let e : (Spec L).residueField w ≃ₐ[K] L :=
    AlgEquiv.ofRingEquiv (f := b) (fun a ↦ by
      apply b.symm.injective
      rw [b.symm_apply_apply]
      -- The structure map is Spec of the residue-field homomorphism.
      change ((Scheme.ΓSpecIso K).inv ≫ (g ≫ q).appTop ≫ (Spec L).Γevaluation w) a =
        ((Scheme.Spec.residueFieldIsoOfField (k := L) w).inv) (f.residueFieldMap x a)
      rw [Scheme.Hom.asFiberHom_fiberToSpecResidueField, Scheme.Spec.residueFieldIsoOfField_inv]
      rw [← Scheme.ΓSpecIso_inv_naturality_assoc]
      rfl)
  have ht := (residueFieldAlgebraIso (k := (K : Type u)) q g w).trdeg_eq.trans e.trdeg_eq
  exact (congrArg (fun j : f.fiber (f x) ↦
    letI : Algebra K ((f.fiber (f x)).residueField j) := @residueFieldAlgebra (K : Type u) _ _ q j
    Algebra.trdeg K ((f.fiber (f x)).residueField j)) (f.asFiberHom_apply x w)).symm.trans ht

open SchemeFoundations.Specs.IntegralSchemeDimension (residueFieldAlgebra) in
private lemma pointDim_add_fiber {k : Type u} [Field k] (p : Y ⟶ Spec (.of k))
    [LocallyOfFiniteType p] [QuasiCompact p] (f : X ⟶ Y)
    [LocallyOfFiniteType f] [QuasiCompact f] (x : X) {n e : ℕ}
    (hn : pointDim (f x) = (n : WithBot ℕ∞))
    (he : pointDim (X := f.fiber (f x)) (f.asFiber x) = (e : WithBot ℕ∞)) :
    pointDim x = (↑(n + e) : WithBot ℕ∞) := by
  let K := Y.residueField (f x)
  let L := X.residueField x
  letI : Algebra k K := residueFieldAlgebra p (f x)
  letI : Algebra K L := (f.residueFieldMap x).hom.toAlgebra
  letI : Algebra k L := residueFieldAlgebra (f ≫ p) x
  have ht : IsScalarTower k K L := residueFieldAlgebra_tower p f x
  let q := f.fiberToSpecResidueField (f x)
  let w := f.asFiber x
  letI : Algebra K ((f.fiber (f x)).residueField w) := @residueFieldAlgebra (K : Type u) _ _ q w
  haveI : LocallyOfFiniteType q := by
    change LocallyOfFiniteType (pullback.snd f (Y.fromSpecResidueField (f x)))
    infer_instance
  haveI : QuasiCompact q := by
    change QuasiCompact (pullback.snd f (Y.fromSpecResidueField (f x)))
    infer_instance
  obtain ⟨n', hn', hnt⟩ := pointDim_residue_trdeg p (f x)
  obtain ⟨e', he', het⟩ := pointDim_residue_trdeg (k := (K : Type u)) q w
  obtain ⟨d, hd, hdt⟩ := pointDim_residue_trdeg (f ≫ p) x
  have eqn : n' = n := by exact_mod_cast hn'.symm.trans hn
  have eqe : e' = e := by exact_mod_cast he'.symm.trans he
  subst n'
  subst e'
  have H := trdeg_add_eq k (K : Type u) (A := (L : Type u))
  rw [hnt, ← trdeg_asFiber f x, het, hdt, ← Nat.cast_add] at H
  exact hd.trans (congrArg (fun a : ℕ ↦ (a : WithBot ℕ∞)) (Nat.cast_injective H).symm)

theorem flatInverseImagePure : flatInverseImagePureType.{u} := by
  intro k _ X Y p _ _ f _ _ _ e he r y z hz
  let i := (inverseImageClosure f y.1).subschemeι
  have hy := flat_inverseImage_generic f y.1 z hz
  have hx := flat_inverseImage_asFiber_generic f y.1 z hz
  have hp := he (f (i z)) (f.asFiber (i z)) hx
  have hd : pointDim (f (i z)) = (r.toNat : WithBot ℕ∞) :=
    (congrArg (pointDim (X := Y)) hy).trans y.property.2
  change HasDimension (pointDim z) (r + ↑e)
  rw [← pointDim_closedImmersion i z]
  have h := pointDim_add_fiber p f (i z) hd hp
  refine ⟨by have := y.property.1; omega, h.trans ?_⟩
  congr 1
  have := y.property.1
  omega


/-- Each nonzero rational function on an integral closed subscheme gives a relation. -/
theorem principalWeil_mem_rationalEquivalence [IsNoetherian X] [IsIntegral Z]
    (i : Z ⟶ X) [IsClosedImmersion i] (r : ℤ)
    (h : HasDimension (topologicalKrullDim Z) (r + 1)) (a : Z.functionFieldˣ) :
    letI := LocallyOfFiniteType.isLocallyNoetherian i
    principalImage r i (SchemeFoundations.CartierAndWeilDivisors.principalWeil Z (Additive.ofMul a))
      ∈ RationalEquivalence X r := by
  letI := LocallyOfFiniteType.isLocallyNoetherian i
  let D := SchemeFoundations.CartierAndWeilDivisors.principalWeil Z (Additive.ofMul a)
  change principalImage r i D ∈ AddSubgroup.closure _
  exact AddSubgroup.subset_closure ⟨Z, i, inferInstance, inferInstance, h,
    D, ⟨a, fun _ ↦ rfl⟩, rfl⟩

/-- An integral closed subscheme is the reduced closure of its generic point in the ambient scheme. -/
theorem closedIntegralKernel (i : Z ⟶ X) [IsClosedImmersion i] [IsIntegral Z] :
    i.ker = reducedClosureIdeal (i (genericPoint Z)) := by
  have h := Scheme.IdealSheafData.map_vanishingIdeal i (⊤ : Closeds Z)
  rw [Scheme.IdealSheafData.vanishingIdeal_top, Scheme.nilradical_eq_bot,
    Scheme.IdealSheafData.map_bot] at h
  rw [h]
  change Scheme.IdealSheafData.vanishingIdeal (.closure (i '' (⊤ : Closeds Z))) =
    Scheme.IdealSheafData.vanishingIdeal (.closure {i (genericPoint Z)})
  congr 1
  ext x
  change x ∈ closure (i '' (Set.univ : Set Z)) ↔ x ∈ closure ({i (genericPoint Z)} : Set X)
  rw [← Set.image_singleton, i.isClosedEmbedding.closure_image_eq ({genericPoint Z} : Set Z),
    genericPoint_closure]
  rw [Set.image_univ, i.isClosedEmbedding.isClosed_range.closure_eq]

end
end SchemeFoundations.ChowCycleGroups
