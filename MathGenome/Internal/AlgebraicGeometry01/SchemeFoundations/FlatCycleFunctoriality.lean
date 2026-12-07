import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.FlatCycleFunctoriality
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierRestrictionOfCycles
import Batteries.Tactic.OpenPrivate
import Mathlib.RingTheory.TensorProduct.Quotient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Topology
open scoped AlgebraicGeometry TensorProduct

set_option linter.style.haveILetI false

universe u

namespace SchemeFoundations.FlatCycleFunctoriality

open ChowCycleSpecs Specs.SchemeFoundations.FlatCycleFunctoriality
open Specs.SchemeFoundations.CartierRestrictionOfCycles (noetherianSource)
open CartierRestrictionStalkSpecs (chartIdealStalk)
open CartierRestrictionStalks (closedSubschemeStalkEquiv closedSubschemeStalkLength
  pullbackStalkTensor)

noncomputable section

open private flat_inverseImage_generic pointDim_closedImmersion eq_of_generic_specializes
  mem_genericPoints_of_specializes flat_generalizing pointDim_add_fiber residueFieldMap_bijective
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowCycleGroups
open private genericPointsIn_range chartIdeal_comap exists_generic_specializes
  dim_le_of_closureDim_le from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierFlatModuleCycles
open private quotientStalkAlgEquiv from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierRestrictionStalks
open private coherent_isQuasicoherent from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CoherentModules

theorem inverseImageDominates : inverseImageDominatesType.{u} := by
  intro X Y f _ y z hz
  exact flat_inverseImage_generic f y z hz

private lemma genericRingFiniteLength {W : Scheme.{u}} [IsLocallyNoetherian W]
    (w : W) (hw : w ∈ genericPoints W) :
    IsFiniteLength (W.presheaf.stalk w) (W.presheaf.stalk w) := by
  have hspec : Subsingleton (PrimeSpectrum (W.presheaf.stalk w)) := by
    refine ⟨fun a b ↦ (W.fromSpecStalk w).isEmbedding.injective ?_⟩
    have generalizes (p : Spec (W.presheaf.stalk w)) : W.fromSpecStalk w p ⤳ w := by
      have hp : W.fromSpecStalk w p ∈ Set.range (W.fromSpecStalk w) := ⟨p, rfl⟩
      rwa [W.range_fromSpecStalk] at hp
    exact (eq_of_generic_specializes hw (generalizes a)).trans
      (eq_of_generic_specializes hw (generalizes b)).symm
  have ha : IsArtinianRing (W.presheaf.stalk w) := by
    apply isArtinianRing_iff_krullDimLE_zero.mpr
    rw [Ring.krullDimLE_iff, Nat.cast_zero, ringKrullDim]
    exact Order.krullDim_nonpos_of_subsingleton
  exact isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, ha⟩

theorem inverseImageMultiplicity : inverseImageMultiplicityType.{u} := by
  classical
  intro k _ X Y p _ _ f _ _ _ e he r y z hz
  letI := noetherianSource p
  letI := noetherianSource f
  let I := inverseImageClosure f y.1
  let i := I.subschemeι
  letI : IsLocallyNoetherian I.subscheme := LocallyOfFiniteType.isLocallyNoetherian i
  have hdim : pointDim (i z) = pointDim z := pointDim_closedImmersion i z
  have hd : HasDimension (pointDim (i z)) (r + (e : ℤ)) := by
    rw [hdim]
    exact ChowCycleGroups.flatInverseImagePure p f e he r y z hz
  refine ⟨genericRingFiniteLength z hz, hd, ?_⟩
  rw [ChowCycleGroups.flatPullSingle]
  change (if i z ∈ genericPointsIn (closure (moduleSupport (closedModule i))) then
    ((Module.length _ (ModuleStalk (closedModule i) (i z))).toNat : ℤ) else 0) = _
  rw [ChowCycleGroups.closedModuleSupport, i.isClosedEmbedding.isClosed_range.closure_eq,
    genericPointsIn_range, ite_eq_left (Set.mem_image_of_mem i hz)]
  obtain ⟨U, hU, hzU, _⟩ := exists_isAffineOpen_mem_and_subset
    (TopologicalSpace.Opens.mem_top (i z))
  let V : X.affineOpens := ⟨U, hU⟩
  letI := (i.stalkMap z).hom.toAlgebra
  rw [(closedSubschemeStalkLength I V ⟨i z, hzU⟩).1,
    (quotientStalkAlgEquiv I z V hzU).toLinearEquiv.length_eq,
    Module.length_eq_of_surjective (i.stalkMap_surjective z)]

private theorem moduleCycle_eq_of_stalkLength {W : Scheme.{u}} [IsNoetherian W]
    (M N : W.Modules) (r : ℤ)
    (h : ∀ x, Module.length (W.presheaf.stalk x) (ModuleStalk M x) =
      Module.length (W.presheaf.stalk x) (ModuleStalk N x)) :
    moduleCycle r M = moduleCycle r N := by
  classical
  have hs : moduleSupport M = moduleSupport N := by
    ext x
    change Nontrivial (ModuleStalk M x) ↔ Nontrivial (ModuleStalk N x)
    rw [← Module.length_pos_iff (R := W.presheaf.stalk x), h x, Module.length_pos_iff]
  ext x
  change (if x.1 ∈ genericPointsIn (closure (moduleSupport M)) then
      ((Module.length _ (ModuleStalk M x.1)).toNat : ℤ) else 0) =
    (if x.1 ∈ genericPointsIn (closure (moduleSupport N)) then
      ((Module.length _ (ModuleStalk N x.1)).toNat : ℤ) else 0)
  rw [hs, h x.1]

set_option backward.isDefEq.respectTransparency false in
private theorem chartIdealStalk_comap {X Y : Scheme.{u}} (I : Y.IdealSheafData)
    (f : X ⟶ Y) (U : Y.affineOpens) (V : X.affineOpens)
    (hVU : V.1 ≤ f ⁻¹ᵁ U.1) (x : V.1) :
    chartIdealStalk (I.comap f) V x =
      (chartIdealStalk I U ⟨f x.1, hVU x.2⟩).map (f.stalkMap x.1).hom := by
  change ((I.comap f).ideal V).map _ = ((I.ideal U).map _).map _
  rw [chartIdeal_comap _ f U V hVU, Ideal.map_map, Ideal.map_map,
    ← CommRingCat.hom_comp, ← CommRingCat.hom_comp, f.germ_stalkMap]
  congr 2
  unfold Scheme.Hom.appLE
  rw [Category.assoc, X.presheaf.germ_res]

set_option backward.isDefEq.respectTransparency false in
private theorem closedModulePullbackStalkLength {X Y : Scheme.{u}} [IsLocallyNoetherian Y]
    (f : X ⟶ Y) (I : Y.IdealSheafData) (x : X) :
    Module.length (X.presheaf.stalk x)
        (ModuleStalk ((Scheme.Modules.pullback f).obj (closedModule I.subschemeι)) x) =
      Module.length (X.presheaf.stalk x) (ModuleStalk (closedModule (I.comap f).subschemeι) x) := by
  obtain ⟨U, hU, hy, _⟩ := exists_isAffineOpen_mem_and_subset
    (TopologicalSpace.Opens.mem_top (f x))
  obtain ⟨V, hV, hx, hVU⟩ := exists_isAffineOpen_mem_and_subset
    (show x ∈ f ⁻¹ᵁ U from hy)
  let Ua : Y.affineOpens := ⟨U, hU⟩
  let Va : X.affineOpens := ⟨V, hV⟩
  let y : Ua.1 := ⟨f x, hy⟩
  let x' : Va.1 := ⟨x, hx⟩
  let A := Y.presheaf.stalk (f x)
  let B := X.presheaf.stalk x
  letI : Algebra A B := (f.stalkMap x).hom.toAlgebra
  haveI := coherent_isQuasicoherent (ChowCycleGroups.closedModuleCoherent I.subschemeι)
  obtain ⟨e⟩ := pullbackStalkTensor f (closedModule I.subschemeι) x
  let q := closedSubschemeStalkEquiv I Ua y
  let t := TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl B B) q
  let c := Algebra.TensorProduct.quotIdealMapEquivTensorQuot B (chartIdealStalk I Ua y)
  calc
    _ = Module.length B (B ⧸ (chartIdealStalk I Ua y).map (algebraMap A B)) :=
      (e.trans (t.trans c.toLinearEquiv.symm)).length_eq
    _ = Module.length B (B ⧸ chartIdealStalk (I.comap f) Va x') := by
      rw [chartIdealStalk_comap I f Ua Va hVU x']
      rfl
    _ = _ := (closedSubschemeStalkLength (I.comap f) Va x').1.symm

theorem fundamentalCyclePullback : fundamentalCyclePullbackType.{u} := by
  intro k _ X Y p _ _ f _ _ _ e he I r hdim
  letI := noetherianSource p
  letI := noetherianSource f
  let i := I.subschemeι
  have hs : topologicalKrullDim (moduleSupport (closedModule i)) ≤ dimBound r := by
    rw [ChowCycleGroups.closedModuleSupport]
    exact (i.isEmbedding.toHomeomorph.isHomeomorph.topologicalKrullDim_eq _).symm.le.trans hdim
  rw [closedCycle, ← CartierRestrictionOfCycles.flatModuleCycle p f e he _ r
    (ChowCycleGroups.closedModuleCoherent i) hs]
  exact moduleCycle_eq_of_stalkLength _ _ _ (closedModulePullbackStalkLength f I)

theorem dimension_le_of_generic {W : Scheme.{u}} (n : WithBot ℕ∞)
    (h : ∀ x ∈ genericPoints W, pointDim x ≤ n) :
    topologicalKrullDim W ≤ n := by
  apply dim_le_of_closureDim_le
  intro x
  obtain ⟨y, hy, hyx⟩ := exists_generic_specializes x
  have hinclusion := (IsEmbedding.inclusion hyx.closure_subset).isInducing
  exact hinclusion.topologicalKrullDim_le.trans (h y hy)

private theorem cycleCast_zero {X : Scheme.{u}} {a b : ℤ} (h : a = b) :
    cast (congrArg (Cycles X) h) (0 : Cycles X a) = 0 := by
  subst b
  rfl

private theorem cycleCast_add {X : Scheme.{u}} {a b : ℤ} (h : a = b)
    (c d : Cycles X a) :
    cast (congrArg (Cycles X) h) (c + d) =
      cast (congrArg (Cycles X) h) c + cast (congrArg (Cycles X) h) d := by
  subst b
  rfl

private theorem cycleCast_zsmul {X : Scheme.{u}} {a b : ℤ} (h : a = b)
    (m : ℤ) (c : Cycles X a) :
    cast (congrArg (Cycles X) h) (m • c) = m • cast (congrArg (Cycles X) h) c := by
  subst b
  rfl

private theorem closedCycle_cast {X W : Scheme.{u}} [IsNoetherian X] {a b : ℤ}
    (h : a = b) (i : W ⟶ X) [IsClosedImmersion i] :
    cast (congrArg (Cycles X) h) (closedCycle a i) = closedCycle b i := by
  subst b
  rfl

theorem cyclePullbackComp : cyclePullbackCompType.{u} := by
  intro k _ X Y Z p _ _ f _ _ _ g _ _ _ e d he hd hcomp r c
  letI := noetherianSource p
  letI := noetherianSource g
  letI := noetherianSource f
  let h : r + (↑(d + e) : ℤ) = (r + (d : ℤ)) + (e : ℤ) := by omega
  change cast (congrArg (Cycles X) h) (flatPull (f ≫ g) r (d + e) hcomp c) =
    flatPull f (r + (d : ℤ)) e he (flatPull g r d hd c)
  have hsingle (y : CyclePoint Z r) :
      cast (congrArg (Cycles X) h) (flatPull (f ≫ g) r (d + e) hcomp (Finsupp.single y 1)) =
        flatPull f (r + (d : ℤ)) e he (flatPull g r d hd (Finsupp.single y 1)) := by
    rw [SchemeFoundations.ChowCycleGroups.flatPullSingle,
      SchemeFoundations.ChowCycleGroups.flatPullSingle, closedCycle_cast h]
    let I := reducedClosureIdeal y.1
    have hdim : topologicalKrullDim (I.comap g).subscheme ≤ dimBound (r + (d : ℤ)) := by
      apply dimension_le_of_generic
      intro x hx
      obtain ⟨hn, hdim⟩ := SchemeFoundations.ChowCycleGroups.flatInverseImagePure p g d hd r y x hx
      simp only [dimBound, ite_eq_left hn, ← hdim]
      exact le_rfl
    have h' := fundamentalCyclePullback (g ≫ p) f e he (I.comap g) (r + (d : ℤ)) hdim
    rw [h']
    change closedCycle _ (I.comap (f ≫ g)).subschemeι = closedCycle _ ((I.comap g).comap f).subschemeι
    rw [Scheme.IdealSheafData.comap_comp]
  induction c using Finsupp.induction_linear with
  | zero => simp only [map_zero, cycleCast_zero h]
  | add a b ha hb => simp only [map_add, cycleCast_add h, ha, hb]
  | single y m =>
    rw [← Finsupp.smul_single_one y m, map_zsmul, cycleCast_zsmul h, hsingle, map_zsmul, map_zsmul]

theorem genericMapsToGeneric {W V : Scheme.{u}} (p : W ⟶ V)
    (hp : GeneralizingMap p) (x : W) (hx : x ∈ genericPoints W) :
    p x ∈ genericPoints V := by
  apply mem_genericPoints_of_specializes
  intro y hy
  obtain ⟨w, hw, hwp⟩ := hp hy
  simpa only [eq_of_generic_specializes hx hw] using hwp.symm

theorem asFiber_generic {W V : Scheme.{u}} (p : W ⟶ V)
    (x : W) (hx : x ∈ genericPoints W) :
    p.asFiber x ∈ genericPoints (p.fiber (p x)) := by
  apply mem_genericPoints_of_specializes
  intro y hy
  let j := p.fiberι (p x)
  apply j.isEmbedding.injective
  rw [p.fiberι_asFiber]
  exact eq_of_generic_specializes hx ((hy.map j.continuous).trans
    (specializes_of_eq (p.fiberι_asFiber x)))

theorem pureRelativeDimension_of_preimmersion_baseChange
    {W X Y Z : Scheme.{u}} {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {i : Y ⟶ Z}
    [IsPreimmersion i] (sq : IsPullback a b f i) (e : ℕ) (he : PureRelativeDimension f e) :
    PureRelativeDimension b e := by
  intro y x hx
  haveI : IsIso (i.residueFieldMap y) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (residueFieldMap_bijective i y)
  let p := pullback.map b (Y.fromSpecResidueField y) f (Z.fromSpecResidueField (i y))
    a (Spec.map (i.residueFieldMap y)) i sq.w.symm (by simp)
  have hp := isPullback_fiberToSpecResidueField_of_isPullback sq y
  haveI : IsIso p := hp.isIso_fst_of_isIso
  have hx' := genericMapsToGeneric p (flat_generalizing p) x hx
  exact (pointDim_closedImmersion p x).symm.trans (he (i y) (p x) hx')

theorem pureRelativeDimensionComp : pureRelativeDimensionCompType.{u} := by
  intro X Y Z f _ _ _ g _ _ _ e d he hd z x hx
  let W := Limits.pullback f (g.fiberι z)
  let h := pullback.snd f (g.fiberι z)
  let eW : W ≅ (f ≫ g).fiber z :=
    pullbackRightPullbackFstIso g (Z.fromSpecResidueField z) f
  let x' := eW.inv x
  have hx' := genericMapsToGeneric eW.inv (flat_generalizing eW.inv) x hx
  let p := g.fiberToSpecResidueField z
  haveI : LocallyOfFiniteType p := by
    change LocallyOfFiniteType (pullback.snd g (Z.fromSpecResidueField z)); infer_instance
  haveI : QuasiCompact p := by
    change QuasiCompact (pullback.snd g (Z.fromSpecResidueField z)); infer_instance
  have hh := pureRelativeDimension_of_preimmersion_baseChange
    (IsPullback.of_hasPullback f (g.fiberι z)) e he
  have hy := genericMapsToGeneric h (flat_generalizing h) x' hx'
  have hd' := hd z (h x') hy
  have he' := hh (h x') (h.asFiber x') (asFiber_generic h x' hx')
  exact (pointDim_closedImmersion eW.inv x).symm.trans (pointDim_add_fiber (k := (Z.residueField z : Type u))
    p (pullback.snd f (g.fiberι z)) x' hd' he')

end
end SchemeFoundations.FlatCycleFunctoriality
