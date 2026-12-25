import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_MOClasses_ThomStabilization_ConePrism
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_SpaceCofibers_Foundations
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_SpaceCofibers_ConeGeometry
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_MOClasses_EulerCoordinates
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.RelativeFundamentalClass
import Batteries.Tactic.OpenPrivate

noncomputable section

namespace JointGeometry.MOClasses.ThomStabilization.ConePrism

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex
open JointGeometry.CohomologyRing.Specs (F₂)
open JointGeometry.Homology.Specs (reducedHC reducedHCR reducedCohomologyFunctor
  reducedRelativeCohomologyFunctor HR HCR relativeKronecker)
open JointGeometry.MOClasses.Specs (pointPair pointPairToReduced)
open JointGeometry.Spectra.Specs
open JointGeometry.SpaceCofibers.Specs
open JointGeometry.SpaceCofibers.Specs.ConeGeometry
open P202Specs.SingularChains (Chains ordinaryFunctor reducedFunctor)
open P202Specs.RelativeSingularChains
open P202Specs.RelativeFundamentalClass
open P202Specs.RelativeFundamentalClass.CollarLocalization
open P202Specs.RelativeFundamentalClass.PrismLift
open P202Specs.ChainLES (connecting cycleClass DegreewiseShortExact)
open scoped unitInterval

open JointGeometry.SpaceCofibers.Specs.Foundations
open private reducedPairProjection_natural from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_SpaceCofibers_Foundations

private def basedPairMap {A B : BasedSpace.{0}} (g : BasedMap A B) :
    pointPair A ⟶ pointPair B :=
  ⟨TopCat.ofHom g.hom, fun x hx => by
    have h : x = A.point := Set.mem_singleton_iff.mp hx
    exact Set.mem_singleton_iff.mpr ((congrArg g h).trans g.point_eq)⟩

private def coneToSuspensionPair (A : BasedSpace.{0}) :
    ConeGeometry.conePair A ⟶ pointPair (suspension A) :=
  ⟨TopCat.ofHom (ConeGeometry.toSuspension A).hom, by
    rintro _ ⟨x, rfl⟩
    change suspMk A 1 x = (suspension A).point
    exact suspMk_eq_point (Or.inr (Or.inl rfl))⟩

private theorem conePairExact (A : BasedSpace.{0}) :
    DegreewiseShortExact (reducedPairSequence F₂ (ConeGeometry.conePair A)) :=
  (HomologicalComplex.shortExact_iff_degreewise_shortExact _).mp
    (JointGeometry.SpaceCofibers.reducedCochainSequence_shortExact F₂ _)

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- The criterion for a reduced pullback to be the normalized suspension,
expressed in relative cohomology of its cone. -/
private theorem pullback_eq_suspension_iff
    (D : JointGeometry.EM.Specs.Family.{0}) (X : BasedCW.{0})
    {Y : BasedSpace.{0}} (g : BasedMap (suspension X.toBasedSpace) Y) (k : ℤ)
    (u : reducedHCR F₂ (pointPair Y) (k+1))
    (a : reducedHC F₂ (ConeGeometry.conePair X.toBasedSpace).sub k) :
    let A := X.toBasedSpace
    let P := ConeGeometry.conePair A
    letI : T2Space A := X.hausdorff
    let eb : A.space ≅ P.sub :=
      TopCat.isoOfHomeo (JointGeometry.SpaceCofibers.ConeGeometry.coneBaseHomeomorph A)
    pullback F₂ (k+1) g (reducedPairProjection F₂ (pointPair Y) (k+1) u) =
      (D.suspensionIso X k).hom ((reducedCohomologyFunctor F₂ k).map eb.hom.op a) ↔
    reducedPairCohomologyMap F₂ (coneToSuspensionPair A ≫ basedPairMap g) (k+1) u =
      connecting (conePairExact A) k (k+1) (by simp) a := by
  let A := X.toBasedSpace
  let P := ConeGeometry.conePair A
  let S := suspension A
  let Q := pointPair S
  have : T2Space A := X.hausdorff
  have : ContractibleSpace P.space := JointGeometry.SpaceCofibers.ConeGeometry.coneContractible A
  let eb : A.space ≅ P.sub :=
    TopCat.isoOfHomeo (JointGeometry.SpaceCofibers.ConeGeometry.coneBaseHomeomorph A)
  let e := D.suspensionIso X k
  obtain ⟨f, b, hf, hb, hh⟩ := D.normalized X k
  obtain ⟨q, hq, hcomp⟩ := hh (conePairExact A)
  have hff : f = coneToSuspensionPair A := by
    apply P202Specs.RelativeSingularChains.PairMap.ext
    exact TopCat.ext hf
  have hbb : b = eb.hom := TopCat.ext fun x => Subtype.ext
    ((hb x).trans (JointGeometry.SpaceCofibers.ConeGeometry.coneBaseHomeomorph_apply A x).symm)
  let F₀ := reducedCohomologyFunctor F₂ k
  let L : reducedHC F₂ P.sub k ⟶ reducedHC F₂ X.space k := F₀.map b.op
  let R := q.hom ≫ reducedPairCohomologyMap F₂ f (k + 1)
  have hL : L = F₀.map eb.hom.op := by
    change F₀.map b.op = _
    rw [hbb]
  have : IsIso L := by rw [hL]; infer_instance
  have hδ : L ≫ e.hom ≫ R = connecting (conePairExact A) k (k+1) (by simp) := hcomp
  have : IsIso (L ≫ e.hom ≫ R) := by
    rw [hδ]
    exact JointGeometry.SpaceCofibers.contractiblePairConnecting F₂ P _ k
  have : IsIso ((L ≫ e.hom) ≫ R) := by
    rw [Category.assoc]
    infer_instance
  have : IsIso R := IsIso.of_isIso_comp_left (L ≫ e.hom) R
  have h₁ : R (e.hom (F₀.map eb.hom.op a)) =
      connecting (conePairExact A) k (k+1) (by simp) a := by
    have h := congrArg (fun j => j a) hδ
    change R (e.hom (L a)) = _ at h
    rw [hL] at h
    exact h
  have h₂ : R (pullback F₂ (k+1) g (reducedPairProjection F₂ (pointPair Y) (k+1) u)) =
      reducedPairCohomologyMap F₂ (coneToSuspensionPair A ≫ basedPairMap g) (k+1) u := by
    let F := reducedRelativeCohomologyFunctor F₂ (k+1)
    have hn := congrArg (fun j => j u)
      (reducedPairProjection_natural F₂ (basedPairMap g) (k+1))
    change pullback F₂ (k+1) g (reducedPairProjection F₂ (pointPair Y) (k+1) u) =
      reducedPairProjection F₂ Q (k+1) (F.map (basedPairMap g).op u) at hn
    have hq' : reducedPairProjection F₂ Q (k+1) = q.inv := hq
    rw [hn, hq']
    change F.map f.op (q.hom (q.inv (F.map (basedPairMap g).op u))) =
      F.map (coneToSuspensionPair A ≫ basedPairMap g).op u
    rw [ModuleCat.hom_inv_apply, hff, op_comp, F.map_comp]
    rfl
  change pullback F₂ (k+1) g _ = e.hom (F₀.map eb.hom.op a) ↔
    reducedPairCohomologyMap F₂ _ _ u = connecting (conePairExact A) k (k+1) _ a
  constructor
  · intro h
    exact h₂.symm.trans ((congrArg (fun z => R z) h).trans h₁)
  · intro h
    exact (ConcreteCategory.bijective_of_isIso R).injective (h₂.trans (h.trans h₁.symm))

private def reflectedConePrism {A : BasedSpace.{0}} {P : Pair.{0}} (f : P ⟶ pointPair A) :
    C(I × P.space, reducedCone A) :=
  (coneMk A).comp
    (((⟨unitInterval.symm, unitInterval.symmHomeomorph.continuous⟩ : C(I, I)).comp ContinuousMap.fst).prodMk
      (f.map.hom.comp ContinuousMap.snd))

private theorem reflectedConePrism_upper {A : BasedSpace.{0}} {P : Pair.{0}}
    (f : P ⟶ pointPair A) :
    Set.MapsTo (reflectedConePrism f) (Box.upperLateral P.subspace)
      ({(reducedCone A).point} : Set (reducedCone A)) := by
  intro z hz
  apply Set.mem_singleton_iff.mpr
  change coneMk A (unitInterval.symm z.1, f.map z.2) = (reducedCone A).point
  rcases hz with ht | hx
  · exact coneMk_eq_point (Or.inl (ht ▸ unitInterval.symm_one))
  · exact coneMk_eq_point (Or.inr (f.mapsTo hx))

private theorem reflectedConePrism_full {A : BasedSpace.{0}} {P : Pair.{0}}
    (f : P ⟶ pointPair A) :
    Set.MapsTo (reflectedConePrism f) (Box.fullBoundary P.subspace) (conePair A).subspace := by
  intro z hz
  rcases hz with h | h
  · refine ⟨f.map z.2, ?_⟩
    change coneMk A (1, f.map z.2) = coneMk A (unitInterval.symm z.1, f.map z.2)
    rw [h, unitInterval.symm_zero]
  · refine ⟨A.point, ?_⟩
    exact (coneBase A).point_eq.trans (Set.mem_singleton_iff.mp
      ((reflectedConePrism_upper f) h)).symm

private theorem conePoint_subset_base (A : BasedSpace.{0}) :
    ({(reducedCone A).point} : Set (reducedCone A)) ⊆ (conePair A).subspace := by
  intro x hx
  exact ⟨A.point, (coneBase A).point_eq.trans (Set.mem_singleton_iff.mp hx).symm⟩

private def reflectedConePrismBase {A : BasedSpace.{0}} {P : Pair.{0}} (f : P ⟶ pointPair A) :
    P ⟶ Triple.subspacePair ({(reducedCone A).point} : Set (reducedCone A))
      (conePair A).subspace :=
  BoxBottom.bottomInclusion P.subspace ≫
    subspacePairMap (reflectedConePrism f) (reflectedConePrism_upper f) (reflectedConePrism_full f)

set_option maxHeartbeats 700000 in
set_option backward.isDefEq.respectTransparency false in
/-- The prism of a relative cycle maps to the actual cone triple with
boundary the image of the original cycle in the base relative to the point. -/
private theorem reflectedConePrism_connecting {A : BasedSpace.{0}} {P : Pair.{0}}
    (f : P ⟶ pointPair A) (k : ℕ) (c : Chains F₂ P.space k)
    (hc : (ordinary F₂ F₂ P).d (k : ℤ) ((ComplexShape.down ℤ).next (k : ℤ))
      (quotientChain F₂ P k c) = 0) :
    let K := ordinaryFunctor F₂ F₂
    let T := boundaryPair (I × P.space) (Box.fullBoundary P.subspace)
    let j := ambientPairMap (reflectedConePrism f) (reflectedConePrism_full f)
    let w := quotientChain F₂ T (k+1)
        (PrismLiftGeneric.prismChain F₂ k c)
    ∃ (hw : (ordinary F₂ F₂ T).d ((k+1 : ℕ) : ℤ) (k : ℤ) w = 0),
      connecting (P202.RelativeFundamentalClass.Triple.ordinary_triple_degreewiseShortExact F₂
        (conePoint_subset_base A)) ((k+1 : ℕ) : ℤ) (k : ℤ) (by simp)
        (homologyMap (relativeMap K j) ((k+1 : ℕ) : ℤ)
          (cycleClass (ordinary F₂ F₂ T) (k : ℤ)
            (by simp) w hw)) =
      homologyMap (relativeMap K (reflectedConePrismBase f)) (k : ℤ)
        (cycleClass (ordinary F₂ F₂ P)
          ((ComplexShape.down ℤ).next (k : ℤ)) rfl
          (quotientChain F₂ P k c) hc) := by
  obtain ⟨hp, hδ⟩ :=
    P202.RelativeFundamentalClass.PrismLiftGeneric.prismChain_connecting P.subspace k c hc
  refine ⟨hp, ?_⟩
  let K := ordinaryFunctor F₂ F₂
  let h := Box.upperLateral_subset_fullBoundary P.subspace
  let g := subspacePairMap (reflectedConePrism f) (reflectedConePrism_upper f) (reflectedConePrism_full f)
  have hn := P202.RelativeFundamentalClass.CollarLocalization.tripleSequenceMap_connecting
    K (reflectedConePrism f) h (conePoint_subset_base A)
    (reflectedConePrism_upper f) (reflectedConePrism_full f) ((k+1 : ℕ) : ℤ) (k : ℤ) (by simp)
  let T := boundaryPair (I × P.space) (Box.fullBoundary P.subspace)
  let z := cycleClass (ordinary F₂ F₂ T) (k : ℤ) (by simp)
    (quotientChain F₂ T (k+1) (PrismLiftGeneric.prismChain F₂ k c)) hp
  let y := cycleClass (ordinary F₂ F₂ P) ((ComplexShape.down ℤ).next (k : ℤ)) rfl
    (quotientChain F₂ P k c) hc
  have hnz := congrArg (fun j => j z) hn
  change _ = _ at hnz
  refine hnz.symm.trans ?_
  let δ := connecting (P202.RelativeFundamentalClass.Triple.ordinary_triple_degreewiseShortExact F₂ h)
    ((k+1 : ℕ) : ℤ) (k : ℤ) (by simp)
  change homologyMap (relativeMap K g) (k : ℤ) (δ z) =
      homologyMap (relativeMap K (reflectedConePrismBase f)) (k : ℤ) y
  change δ z = -(homologyMap
    (relativeMap K (BoxBottom.bottomInclusion P.subspace)) (k : ℤ) y) at hδ
  rw [hδ, map_neg, ← neg_one_smul F₂, show (-1 : F₂) = 1 by decide, one_smul]
  let J := P202Specs.RelativeSingularChains.relativeFunctor K
  have hmap := J.map_comp (BoxBottom.bottomInclusion P.subspace) g
  change homologyMap (J.map g) (k : ℤ)
      (homologyMap (J.map (BoxBottom.bottomInclusion P.subspace)) (k : ℤ) y) =
    homologyMap (J.map (BoxBottom.bottomInclusion P.subspace ≫ g)) (k : ℤ) y
  rw [hmap, homologyMap_comp, ModuleCat.comp_apply]
  rfl

section Evaluation

open P202Specs.UniversalCoefficientsCohomology (dualChain evaluation)
open P202.UniversalCoefficientsCohomology (evaluation_formula cycleClass_eq
  cycleClass_surjective evaluation_natural dualMap_id)
open P202Specs.CohomologyPairs (dualComplexFunctor)

private abbrev dual : (ChainComplex (ModuleCat F₂) ℤ)ᵒᵖ ⥤
    CochainComplex (ModuleCat F₂) ℤ := dualComplexFunctor F₂ F₂ (ComplexShape.down ℤ)

private theorem cycleClass_eq_quotient {s : ComplexShape ℤ}
    (C : HomologicalComplex (ModuleCat F₂) s) (i : ℤ)
    (z : P202Specs.UniversalCoefficientsCohomology.Algebraic.cycles C i) :
    cycleClass C (s.next i) rfl z.val z.property =
      P202Specs.UniversalCoefficientsCohomology.cycleClass F₂ C i z := by
  rw [cycleClass_eq]
  apply congrArg (fun c => C.homologyπ i c)
  apply (ModuleCat.mono_iff_injective (C.iCycles i)).mp inferInstance
  exact (C.i_cyclesMk _ _ _ _).trans
    (congrArg (fun f => f z) (C.sc i).moduleCatCyclesIso_inv_iCycles).symm

private theorem cycleClass_eq_quotient' {s : ComplexShape ℤ}
    (C : HomologicalComplex (ModuleCat F₂) s) (i j : ℤ) (hj : s.next i = j)
    (z : C.X i) (hz : C.d i j z = 0) (w : P202Specs.UniversalCoefficientsCohomology.Algebraic.cycles C i)
    (hw : w.val = z) :
    cycleClass C j hj z hz = P202Specs.UniversalCoefficientsCohomology.cycleClass F₂ C i w := by
  subst j
  subst z
  exact cycleClass_eq_quotient C i w

private theorem evaluation_cycleClass (C : ChainComplex (ModuleCat F₂) ℤ) (i : ℤ)
    (j l : ℤ) (hj : (ComplexShape.up ℤ).next i = j) (hl : (ComplexShape.down ℤ).next i = l)
    (a : (dualChain F₂ F₂ C).X i) (ha : (dualChain F₂ F₂ C).d i j a = 0)
    (z : C.X i) (hz : C.d i l z = 0) :
    evaluation F₂ F₂ C i (cycleClass (dualChain F₂ F₂ C) j hj a ha)
      (cycleClass C l hl z hz) = (show C.X i →ₗ[F₂] F₂ from a) z := by
  subst j
  subst l
  exact (congrArg₂ (fun a z => evaluation F₂ F₂ C i a z)
    (cycleClass_eq_quotient (dualChain F₂ F₂ C) i ⟨a, ha⟩)
    (cycleClass_eq_quotient C i ⟨z, hz⟩)).trans
      (evaluation_formula F₂ F₂ C i ⟨a, ha⟩ ⟨z, hz⟩)

private theorem evaluation_dualMap {C D : ChainComplex (ModuleCat F₂) ℤ}
    (f : C ⟶ D) (k : ℤ) (a : (dualChain F₂ F₂ D).homology k) (z : C.homology k) :
    evaluation F₂ F₂ C k (homologyMap (dual.map f.op) k a) z =
      evaluation F₂ F₂ D k a (homologyMap f k z) := by
  have h := evaluation_natural F₂ F₂ F₂ f (LinearMap.id : F₂ →ₗ[F₂] F₂) k a z
  rw [dualMap_id] at h
  exact h

private def dualSequence (S : ShortComplex (ChainComplex (ModuleCat F₂) ℤ)) :
    ShortComplex (CochainComplex (ModuleCat F₂) ℤ) :=
  have : dual.PreservesZeroMorphisms :=
    inferInstanceAs ((dualComplexFunctor F₂ F₂ (ComplexShape.down ℤ)).PreservesZeroMorphisms)
  ShortComplex.mk (dual.map S.g.op) (dual.map S.f.op) (by
    rw [← dual.map_comp, ← op_comp, S.zero, op_zero, dual.map_zero])

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- The two positive connecting maps are adjoint under evaluation. -/
private theorem evaluation_connecting
    (S : ShortComplex (ChainComplex (ModuleCat F₂) ℤ))
    (hs : DegreewiseShortExact S) (ht : DegreewiseShortExact (dualSequence S))
    (k : ℤ) (a : (dualChain F₂ F₂ S.X₁).homology k) (z : S.X₃.homology (k+1)) :
    evaluation F₂ F₂ S.X₃ (k+1) (connecting ht k (k+1) (by simp) a) z =
      evaluation F₂ F₂ S.X₁ k a (connecting hs (k+1) k (by simp) z) := by
  obtain ⟨a₀, rfl⟩ := cycleClass_surjective F₂ (dualChain F₂ F₂ S.X₁) k a
  obtain ⟨z₀, rfl⟩ := cycleClass_surjective F₂ S.X₃ (k+1) z
  let up := ComplexShape.up ℤ
  let down := ComplexShape.down ℤ
  have hUp : up.Rel k (k+1) := by simp [up]
  have hDown : down.Rel (k+1) k := by simp [down]
  have ha : (dualChain F₂ F₂ S.X₁).d k (k+1) a₀.val = 0 := by
    have h : (dualChain F₂ F₂ S.X₁).d k (up.next k) a₀.val = 0 := a₀.property
    rwa [up.next_eq' hUp] at h
  have hz : S.X₃.d (k+1) k z₀.val = 0 := by
    have h : S.X₃.d (k+1) (down.next (k+1)) z₀.val = 0 := z₀.property
    rwa [down.next_eq' hDown] at h
  obtain ⟨c, hc, x, ⟨hx, hxc⟩, _⟩ :=
    P202.ChainLES.lifts_exist S hs (k+1) k hDown z₀.val hz
  obtain ⟨b, hb, y, ⟨hy, hyc⟩, _⟩ :=
    P202.ChainLES.lifts_exist (dualSequence S) ht k (k+1) hUp a₀.val ha
  have h₁ := P202.ChainLES.lift_formula S hs (k+1) k hDown z₀.val hz c hc x hx
    (hxc (down.next k))
  have h₂ := P202.ChainLES.lift_formula (dualSequence S) ht k (k+1) hUp a₀.val ha
    b hb y hy (hyc (up.next (k+1)))
  rw [← cycleClass_eq_quotient' _ k (k+1) (up.next_eq' hUp) _ ha a₀ rfl,
      ← cycleClass_eq_quotient' _ (k+1) k (down.next_eq' hDown) _ hz z₀ rfl]
  have ha' : connecting ht k (k+1) hUp
      (cycleClass (dualChain F₂ F₂ S.X₁) (k+1) (up.next_eq' hUp) a₀.val ha) =
        cycleClass (dualChain F₂ F₂ S.X₃) (up.next (k+1)) rfl y (hyc _) := h₂
  have hz' : connecting hs (k+1) k hDown (cycleClass S.X₃ k (down.next_eq' hDown) z₀.val hz) =
      cycleClass S.X₁ (down.next k) rfl x (hxc _) := h₁
  rw [ha', hz', evaluation_cycleClass, evaluation_cycleClass]
  change S.g.f (k+1) c = z₀.val at hc
  change S.f.f k x = S.X₂.d (k+1) k c at hx
  change (show S.X₂.X k →ₗ[F₂] F₂ from b).comp (S.f.f k).hom = a₀.val at hb
  change (show S.X₃.X (k+1) →ₗ[F₂] F₂ from y).comp (S.g.f (k+1)).hom =
    (show S.X₂.X k →ₗ[F₂] F₂ from b).comp (S.X₂.d (k+1) k).hom at hy
  rw [← hc]
  have hy' := congrArg (fun (l : S.X₂.X (k+1) →ₗ[F₂] F₂) => l c) hy
  have hb' := congrArg (fun (l : S.X₁.X k →ₗ[F₂] F₂) => l x) hb
  change (show S.X₃.X (k+1) →ₗ[F₂] F₂ from y) (S.g.f (k+1) c) =
    (show S.X₂.X k →ₗ[F₂] F₂ from b) (S.X₂.d (k+1) k c) at hy'
  change (show S.X₂.X k →ₗ[F₂] F₂ from b) (S.f.f k x) =
    (show S.X₁.X k →ₗ[F₂] F₂ from a₀.val) x at hb'
  exact hy'.trans ((congrArg (show S.X₂.X k →ₗ[F₂] F₂ from b) hx.symm).trans hb')

end Evaluation

section ConeComparison

open P202.GoodPairQuotient (relativeComparison reduced_projection_isIso)
open private ordinaryRelativeComparison_natural
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_MOClasses_EulerCoordinates

private abbrev coneBasePointPair (A : BasedSpace.{0}) : Pair.{0} :=
  Triple.subspacePair ({(reducedCone A).point} : Set (reducedCone A)) (conePair A).subspace

private abbrev coneBaseIso (A : BasedSpace.{0}) [T1Space A] :
    A.space ≅ (conePair A).sub :=
  TopCat.isoOfHomeo (JointGeometry.SpaceCofibers.ConeGeometry.coneBaseHomeomorph A)

private def coneBasePointIso (A : BasedSpace.{0}) [T1Space A] :
    pointPair A ≅ coneBasePointPair A where
  hom := ⟨(coneBaseIso A).hom, fun x hx => by
    have hx' : x = A.point := Set.mem_singleton_iff.mp hx
    change ((coneBaseIso A).hom x).val = (reducedCone A).point
    rw [hx']
    exact (JointGeometry.SpaceCofibers.ConeGeometry.coneBaseHomeomorph_apply A A.point).trans
      (coneBase A).point_eq⟩
  inv := ⟨(coneBaseIso A).inv, fun x hx => by
    apply Set.mem_singleton_iff.mpr
    apply (ConcreteCategory.bijective_of_isIso (coneBaseIso A).hom).injective
    have h : (coneBaseIso A).hom ((coneBaseIso A).inv x) = x :=
      congrArg (fun f : (conePair A).sub ⟶ (conePair A).sub => f x)
        (coneBaseIso A).inv_hom_id
    refine h.trans (Subtype.ext ?_)
    exact (Set.mem_singleton_iff.mp hx).trans
      ((JointGeometry.SpaceCofibers.ConeGeometry.coneBaseHomeomorph_apply A A.point).trans
        (coneBase A).point_eq).symm⟩
  hom_inv_id := by
    apply PairMap.ext
    exact (coneBaseIso A).hom_inv_id
  inv_hom_id := by
    apply PairMap.ext
    exact (coneBaseIso A).inv_hom_id

private theorem reflectedConePrismBase_eq {A : BasedSpace.{0}} [T1Space A]
    {P : Pair.{0}} (f : P ⟶ pointPair A) :
    reflectedConePrismBase f = f ≫ (coneBasePointIso A).hom := by
  apply PairMap.ext
  apply TopCat.ext
  intro x
  apply Subtype.ext
  change coneMk A (unitInterval.symm 0, f.map x) = ((coneBaseIso A).hom (f.map x)).val
  rw [unitInterval.symm_zero]
  exact (JointGeometry.SpaceCofibers.ConeGeometry.coneBaseHomeomorph_apply A (f.map x)).symm

private abbrev RK := reducedFunctor F₂ F₂
private abbrev OK := ordinaryFunctor F₂ F₂

private abbrev coneChainSequence (A : BasedSpace.{0}) := sequence RK (conePair A)

private abbrev coneChainExact (A : BasedSpace.{0}) :
    DegreewiseShortExact (coneChainSequence A) :=
  P202.RelativeSingularChains.reduced_short_exact F₂ F₂ (conePair A)

private abbrev coneTripleExact (A : BasedSpace.{0}) :=
  P202.RelativeFundamentalClass.Triple.ordinary_triple_degreewiseShortExact F₂
    (conePoint_subset_base A)

private def coneBaseComparison (A : BasedSpace.{0}) :
    RK.obj (conePair A).sub ⟶ ordinary F₂ F₂ (coneBasePointPair A) :=
  projection RK (coneBasePointPair A) ≫ (relativeComparison F₂ (coneBasePointPair A)).hom

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
private def compareTriple (A : BasedSpace.{0}) :
    Triple.tripleSequence RK (conePoint_subset_base A) ⟶
      Triple.tripleSequence OK (conePoint_subset_base A) :=
  ShortComplex.Hom.mk (relativeComparison F₂ _).hom
    (relativeComparison F₂ _).hom (relativeComparison F₂ _).hom
    (ordinaryRelativeComparison_natural (Triple.tripleInclusion
      ({(reducedCone A).point} : Set (reducedCone A)) (conePair A).subspace)).symm
    (ordinaryRelativeComparison_natural (Triple.tripleProjection (conePoint_subset_base A))).symm

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
private theorem coneConnecting_comparison (A : BasedSpace.{0}) (k : ℤ) :
    connecting (coneChainExact A) (k+1) k (by simp) ≫ homologyMap (coneBaseComparison A) k =
    homologyMap (relativeComparison F₂ (conePair A)).hom (k+1) ≫
      connecting (coneTripleExact A) (k+1) k (by simp) := by
  let h := conePoint_subset_base A
  let φ := Triple.pairToTripleMap RK h (Set.Subset.rfl (s := (conePair A).subspace)) ≫
    compareTriple A
  have h₁ : φ.τ₁ = coneBaseComparison A := by
    change (RK.map (Triple.subspaceInclusion (Set.Subset.rfl (s := (conePair A).subspace))) ≫
      projection RK (coneBasePointPair A)) ≫ (relativeComparison F₂ _).hom = _
    rw [show Triple.subspaceInclusion (Set.Subset.rfl (s := (conePair A).subspace)) =
        𝟙 (conePair A).sub from TopCat.ext fun _ => rfl, RK.map_id, Category.id_comp]
    rfl
  have h₃ : φ.τ₃ = (relativeComparison F₂ (conePair A)).hom := by
    let J := relativeFunctor RK
    let Q := conePair A
    let p : Q ⟶ Q := Triple.tripleProjection (Set.Subset.rfl (s := Q.subspace))
    let cmp := (relativeComparison F₂ Q).hom
    have hp : p = 𝟙 Q := by apply PairMap.ext; rfl
    have hid : J.map p = 𝟙 (J.obj Q) := (J.congr_map hp).trans (J.map_id Q)
    change J.map p ≫ cmp = cmp
    exact (congrArg (fun l => l ≫ cmp) hid).trans (Category.id_comp cmp)
  exact (congrArg₂ (fun l r => connecting (coneChainExact A) (k+1) k (by simp) ≫
    homologyMap l k = homologyMap r (k+1) ≫
      connecting (coneTripleExact A) (k+1) k (by simp)) h₁ h₃).mp
    ((P202.ChainLES.naturality φ (coneChainExact A) (coneTripleExact A)).2.2
      (k+1) k (by simp))

set_option backward.isDefEq.respectTransparency false in
private theorem coneBaseComparison_isIso (A : BasedSpace.{0}) (k : ℤ) :
    IsIso (homologyMap (coneBaseComparison A) k) := by
  let Q := coneBasePointPair A
  have : Nonempty Q.sub := ⟨⟨⟨(reducedCone A).point,
    conePoint_subset_base A (Set.mem_singleton _)⟩, Set.mem_singleton _⟩⟩
  have : Subsingleton Q.sub := ⟨fun x y => Subtype.ext (Subtype.ext
    ((Set.mem_singleton_iff.mp x.property).trans (Set.mem_singleton_iff.mp y.property).symm))⟩
  have := reduced_projection_isIso F₂ Q
    (P202.PrismHomotopy.contractible F₂ F₂ Q.sub) k
  change IsIso (homologyMap (projection RK Q ≫ (relativeComparison F₂ Q).hom) k)
  rw [homologyMap_comp]
  infer_instance

private theorem coneConnecting_isIso (X : BasedCW.{0}) (k : ℤ) :
    IsIso (connecting (coneChainExact X.toBasedSpace) (k+1) k (by simp)) := by
  let A := X.toBasedSpace
  have : T2Space A := X.hausdorff
  have : ContractibleSpace (conePair A).space :=
    JointGeometry.SpaceCofibers.ConeGeometry.coneContractible A
  have : Nonempty (conePair A).space := ⟨(reducedCone A).point⟩
  exact (shortExact_of_degreewise_shortExact _ (coneChainExact A)).isIso_δ (k+1) k (by simp)
    (P202.PrismHomotopy.contractible F₂ F₂ (conePair A).space (k+1))
    (P202.PrismHomotopy.contractible F₂ F₂ (conePair A).space k)

end ConeComparison

open P202.GoodPairQuotient (relativeComparison)
open P202Specs.UniversalCoefficientsCohomology (dualChain evaluation)
open P202.UniversalCoefficientsCohomology (cycleClass_surjective)
open private ordinaryRelativeComparison_natural relativeToReducedChain relativeToReducedChain_natural
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_MOClasses_EulerCoordinates

private abbrev evalPullback {C D : ChainComplex (ModuleCat F₂) ℤ}
    (f : C ⟶ D) (k : ℤ) := homologyMap (dual.map f.op) k

private theorem evalPullback_comp {C D E : ChainComplex (ModuleCat F₂) ℤ}
    (f : C ⟶ D) (g : D ⟶ E) (k : ℤ) :
    evalPullback (f ≫ g) k = evalPullback g k ≫ evalPullback f k := by
  dsimp only [evalPullback]
  rw [op_comp, dual.map_comp, homologyMap_comp]

private theorem prismPairMap_eq {A Y : BasedSpace.{0}} {P : Pair.{0}}
    (f : P ⟶ pointPair A) (g : BasedMap (suspension A) Y) :
    Specs.prismPairMap f g =
      ambientPairMap (reflectedConePrism f) (reflectedConePrism_full f) ≫
        (coneToSuspensionPair A ≫ basedPairMap g) := by
  apply PairMap.ext
  rfl

private theorem ordinaryCycles_represent (P : Pair.{0}) (k : ℕ)
    (z : HR F₂ P k) :
    ∃ (c : Chains F₂ P.space k)
      (hc : (ordinary F₂ F₂ P).d (k : ℤ) ((ComplexShape.down ℤ).next (k : ℤ))
        (quotientChain F₂ P k c) = 0),
      cycleClass (ordinary F₂ F₂ P) ((ComplexShape.down ℤ).next (k : ℤ)) rfl
        (quotientChain F₂ P k c) hc = z := by
  obtain ⟨w, hw⟩ := cycleClass_surjective F₂ (ordinary F₂ F₂ P) k z
  let e := ordinaryDegreeIso F₂ F₂ P k
  obtain ⟨c, hc⟩ := (ModuleCat.epi_iff_surjective
    ((projection (P202Specs.SingularChains.chainFunctor F₂ F₂) P).f k)).mp
      inferInstance (e.hom w.val)
  have hq : quotientChain F₂ P k c = w.val := by
    change e.inv (((projection (P202Specs.SingularChains.chainFunctor F₂ F₂) P).f k) c) = _
    rw [hc, ModuleCat.inv_hom_apply]
  have hz : (ordinary F₂ F₂ P).d (k : ℤ) ((ComplexShape.down ℤ).next (k : ℤ))
      (quotientChain F₂ P k c) = 0 := by rw [hq]; exact w.property
  refine ⟨c, hz, ?_⟩
  exact (cycleClass_eq_quotient _ _ ⟨_, hz⟩).trans
    ((congrArg (P202Specs.UniversalCoefficientsCohomology.cycleClass F₂ (ordinary F₂ F₂ P) k)
      (Subtype.ext hq)).trans hw)

set_option maxHeartbeats 950000 in
set_option backward.isDefEq.respectTransparency false in
private theorem prismTests_on_cone (X : BasedCW.{0}) {Y : BasedSpace.{0}}
    (g : BasedMap (suspension X.toBasedSpace) Y) (k : ℕ) {P : Pair.{0}}
    (f : P ⟶ pointPair X.toBasedSpace) (hf : IsIso ((JointGeometry.Homology.Specs.relativeHomologyFunctor F₂ k).map f))
    (a : HCR F₂ (pointPair X.toBasedSpace) k) (b : HCR F₂ (pointPair Y) (k+1 : ℤ))
    (ht : Specs.PrismTests f g k a b) :
    let A := X.toBasedSpace
    letI : T2Space A := X.hausdorff
    let m := coneToSuspensionPair A ≫ basedPairMap g
    let q := coneBaseComparison A ≫ relativeMap OK (coneBasePointIso A).inv
    evalPullback ((relativeComparison F₂ (conePair A)).hom ≫ relativeMap OK m) (k+1 : ℤ) b =
      connecting (conePairExact A) (k : ℤ) (k+1 : ℤ) (by simp) (evalPullback q k a) := by
  let A := X.toBasedSpace
  have : T2Space A := X.hausdorff
  let m := coneToSuspensionPair A ≫ basedPairMap g
  let e := coneBasePointIso A
  let q := coneBaseComparison A ≫ relativeMap OK e.inv
  let J := JointGeometry.Homology.Specs.relativeHomologyFunctor F₂ (k : ℤ)
  let C := reduced F₂ F₂ (conePair A)
  let cmp := (relativeComparison F₂ (conePair A)).hom
  let δ := connecting (coneChainExact A) (k+1 : ℤ) k (by simp)
  let tripleBoundary := connecting (coneTripleExact A) (k+1 : ℤ) k (by simp)
  let Hcmp := homologyMap cmp (k+1 : ℤ)
  let L := homologyMap (coneBaseComparison A) k
  have : IsIso L := coneBaseComparison_isIso A k
  have : IsIso δ := coneConnecting_isIso X k
  have hδ : δ ≫ L = Hcmp ≫ tripleBoundary := coneConnecting_comparison A k
  have : IsIso (Hcmp ≫ tripleBoundary) := by rw [← hδ]; infer_instance
  have : IsIso tripleBoundary := IsIso.of_isIso_comp_left Hcmp tripleBoundary
  change evalPullback (cmp ≫ relativeMap OK m) (k+1 : ℤ) b =
    connecting (conePairExact A) _ _ _ (evalPullback q k a)
  apply (P202.UniversalCoefficients.evaluation_bijective F₂ C (k+1 : ℤ)).injective
  apply LinearMap.ext
  intro z
  change evaluation F₂ F₂ C (k+1 : ℤ)
      (evalPullback (cmp ≫ relativeMap OK m) (k+1 : ℤ) b) z =
    evaluation F₂ F₂ C (k+1 : ℤ)
      (connecting (conePairExact A) _ _ _ (evalPullback q k a)) z
  rw [evaluation_dualMap]
  have hpair := evaluation_connecting (coneChainSequence A) (coneChainExact A)
    (show DegreewiseShortExact (dualSequence (coneChainSequence A)) from conePairExact A)
    k (evalPullback q k a) z
  refine Eq.trans ?_ hpair.symm
  refine Eq.trans ?_ (evaluation_dualMap q k a (δ z)).symm
  have : IsIso (J.map f) := hf
  have : IsIso (J.map (f ≫ e.hom)) := by
    rw [J.map_comp]
    infer_instance
  obtain ⟨v, hv⟩ := (ConcreteCategory.bijective_of_isIso (J.map (f ≫ e.hom))).surjective
    (L (δ z))
  obtain ⟨c, hc, hcv⟩ := ordinaryCycles_represent P k v
  obtain ⟨hw, htest⟩ := ht c hc
  obtain ⟨hw', hpr⟩ := reflectedConePrism_connecting f k c hc
  let T := Specs.prismPair P
  let w := cycleClass (ordinary F₂ F₂ T) (k : ℤ) (by simp)
    (quotientChain F₂ T (k+1) (P202Specs.RelativeFundamentalClass.PrismLiftGeneric.prismChain F₂ k c)) hw
  let j := ambientPairMap (reflectedConePrism f) (reflectedConePrism_full f)
  have hpr' : tripleBoundary (homologyMap (relativeMap OK j) (k+1 : ℤ) w) = L (δ z) := by
    change tripleBoundary (homologyMap (relativeMap OK j) (k+1 : ℤ) w) =
      homologyMap (relativeMap OK (reflectedConePrismBase f)) k
        (cycleClass (ordinary F₂ F₂ P) ((ComplexShape.down ℤ).next (k : ℤ)) rfl
          (quotientChain F₂ P k c) hc) at hpr
    have hbase : homologyMap (relativeMap OK (reflectedConePrismBase f)) k = J.map (f ≫ e.hom) :=
      J.congr_map (reflectedConePrismBase_eq f)
    exact hpr.trans ((congrArg₂ (fun l x => l x) hbase hcv).trans hv)
  have hz : Hcmp z = homologyMap (relativeMap OK j) (k+1 : ℤ) w :=
    (ConcreteCategory.bijective_of_isIso tripleBoundary).injective
      ((congrArg (fun l => l z) hδ).symm.trans hpr'.symm)
  have hm : homologyMap (cmp ≫ relativeMap OK m) (k+1 : ℤ) z =
      (JointGeometry.Homology.Specs.relativeHomologyFunctor F₂ (k+1 : ℤ)).map (Specs.prismPairMap f g) w := by
    rw [homologyMap_comp, ModuleCat.comp_apply]
    change homologyMap (relativeMap OK m) (k+1 : ℤ) (Hcmp z) = _
    rw [hz, prismPairMap_eq]
    change _ = homologyMap ((relativeFunctor OK).map (j ≫ m)) (k+1 : ℤ) w
    rw [CategoryTheory.Functor.map_comp, homologyMap_comp]
    rfl
  have hq : homologyMap q k (δ z) = J.map f v := by
    unfold q
    rw [homologyMap_comp, ModuleCat.comp_apply]
    change J.map e.inv (L (δ z)) = J.map f v
    rw [← hv]
    have h := congrArg (fun t => J.map t v) (show (f ≫ e.hom) ≫ e.inv = f by simp)
    rw [CategoryTheory.Functor.map_comp, ModuleCat.comp_apply] at h
    exact h
  rw [hm, hq]
  change relativeKronecker F₂ (pointPair Y) (k+1 : ℤ) b
      ((JointGeometry.Homology.Specs.relativeHomologyFunctor F₂ (k+1 : ℤ)).map (Specs.prismPairMap f g) w) =
    relativeKronecker F₂ (pointPair A) k a (J.map f v)
  rw [← hcv]
  exact htest

set_option maxHeartbeats 950000 in
set_option backward.isDefEq.respectTransparency false in
/-- Ordinary relative evaluation on reflected prisms detects the suspension
comparison normalized by the reduced cone sequence. -/
theorem pullback_eq_suspension_of_prisms : Specs.pullback_eq_suspension_of_prisms := by
  intro D X Y g k P f hf a b ht
  let A := X.toBasedSpace
  have : T2Space A := X.hausdorff
  let m := coneToSuspensionPair A ≫ basedPairMap g
  let e := coneBasePointIso A
  let q := coneBaseComparison A ≫ relativeMap OK e.inv
  let u := evalPullback (relativeComparison F₂ (pointPair Y)).hom (k+1 : ℤ) b
  let aBase := evalPullback q k a
  have hb : reducedPairProjection F₂ (pointPair Y) (k+1 : ℤ) u =
      pointPairToReduced Y (k+1 : ℤ) b :=
    (congrArg (fun f => f b)
      (evalPullback_comp (projection RK (pointPair Y)) (relativeComparison F₂ (pointPair Y)).hom
        (k+1 : ℤ))).symm
  have ha : (reducedCohomologyFunctor F₂ k).map (coneBaseIso A).hom.op aBase =
      pointPairToReduced A k a := by
    have hq : RK.map (coneBaseIso A).hom ≫ q = relativeToReducedChain (pointPair A) := by
      unfold q
      rw [← Category.assoc]
      change (RK.map (coneBaseIso A).hom ≫ relativeToReducedChain (coneBasePointPair A)) ≫ _ = _
      rw [← show e.hom.map = (coneBaseIso A).hom from rfl, relativeToReducedChain_natural,
        Category.assoc]
      change _ ≫ (relativeFunctor OK).map e.hom ≫ (relativeFunctor OK).map e.inv = _
      rw [← CategoryTheory.Functor.map_comp, e.hom_inv_id, CategoryTheory.Functor.map_id, Category.comp_id]
    have h := evalPullback_comp (RK.map (coneBaseIso A).hom) q k
    rw [hq] at h
    exact (congrArg (fun f => f a) h).symm
  rw [← hb, ← ha]
  apply (pullback_eq_suspension_iff D X g k u aBase).mpr
  have hn := ordinaryRelativeComparison_natural m
  have h := evalPullback_comp (relativeMap RK m) (relativeComparison F₂ (pointPair Y)).hom
    (k+1 : ℤ)
  rw [hn] at h
  change evalPullback (relativeMap RK m) (k+1 : ℤ) u =
    connecting (conePairExact A) _ _ _ aBase
  exact (congrArg (fun f => f b) h).symm.trans (prismTests_on_cone X g k f hf a b ht)

end JointGeometry.MOClasses.ThomStabilization.ConePrism
