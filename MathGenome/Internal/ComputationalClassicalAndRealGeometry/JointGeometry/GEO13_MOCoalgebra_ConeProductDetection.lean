import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_MOCoalgebra_ConeProductDetection
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_MOCoalgebra_FiniteComparison
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.AlexanderDuality

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex Set Topology
open scoped DirectSum TensorProduct unitInterval

namespace JointGeometry.MOCoalgebra

open JointGeometry.MOCoalgebra.Specs JointGeometry.MOCoalgebra.Specs.ConeProduct Spectra.Specs
open EMSpaces.Specs (F₂)
open Homology.Specs (Pair HC HCR reducedHC reducedHCR cohomologyFunctor relativeCohomologyFunctor
  reducedCohomologyFunctor)
open MOClasses.Specs (pointPair pointPairToReduced)
open SpaceCofibers.Specs (reducedPairSequence)
open SpaceCofibers.Specs.Foundations (reducedPairProjection reducedPairCohomologyMap)
open SpaceCofibers.Specs.ConeGeometry
open SpaceCofibers.ConeGeometry (coneBaseHomeomorph)
open P202Specs.RelativeSingularChains (projection projection_map relativeMap inclusion)
open P202Specs.SingularChains (ordinaryFunctor reducedFunctor)
open P202Specs.CohomologyPairs (dualComplexFunctor cochainSequence cochainSequenceMap relativeToAbsolute)
open P202Specs.GoodPairQuotient (quotientPair quotientPairMap quotientProjection)
open P202Specs.ChainLES (connecting DegreewiseShortExact)
open P202.AlexanderDuality (forgetAugmentation forgetAugmentation_naturality)
open P202Specs.AlexanderWhitney (Diagonal productSpace)
open FieldProducts.Specs (forget)

attribute [local instance] finiteCompact finiteHausdorff smashHausdorff

theorem coneTimesToSmash_apply : Specs.ConeProduct.Expected.coneTimesToSmash_apply :=
  fun _ _ _ _ _ _ _ => rfl

theorem pairTimesBase_apply : Specs.ConeProduct.Expected.pairTimesBase_apply :=
  fun _ _ _ _ => rfl

theorem coneTimesToSmash_base : Specs.ConeProduct.Expected.coneTimesToSmash_base := by
  intro n m N L
  exact TopCat.hom_ext (ContinuousMap.ext (fun _ => Subtype.ext rfl))

private abbrev ordinaryChain := ordinaryFunctor F₂ F₂
private abbrev reducedChain := reducedFunctor F₂ F₂
private abbrev dualChain := dualComplexFunctor F₂ F₂ (.down ℤ)
private abbrev dualHom (k : ℤ) := dualChain ⋙ homologyFunctor _ _ k

private theorem relativeProjection_forget (P : Pair.{0}) :
    projection (reducedFunctor F₂ F₂) P ≫ (P202.GoodPairQuotient.relativeComparison F₂ P).hom =
      forgetAugmentation F₂ P.space ≫ projection (ordinaryFunctor F₂ F₂) P := by
  rw [← P202.AlexanderDuality.forgetAugmentation_projection]
  congr 1
  apply HomologicalComplex.Hom.ext
  funext i
  cases i with
  | negSucc n =>
    exact (P202.RelativeSingularChains.ordinary_negative F₂ F₂ P (Int.negSucc n) (by omega)).1.eq_of_tgt _ _
  | ofNat n =>
    have h := P202.GoodPairQuotient.relativeComparison_coordinates F₂ P n
    change _ ≫ (P202Specs.RelativeSingularChains.ordinaryDegreeIso F₂ F₂ P n).hom = _ at h
    apply (cancel_mono (P202Specs.RelativeSingularChains.ordinaryDegreeIso F₂ F₂ P n).hom).mp
    change _ = (_ ≫ (P202Specs.RelativeSingularChains.ordinaryDegreeIso F₂ F₂ P n).inv) ≫ _
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact h

private abbrev reduceRelative (P : Pair.{0}) (k : ℤ) : HCR F₂ P k ⟶ reducedHC F₂ P.space k :=
  homologyMap ((dualComplexFunctor F₂ F₂ (.down ℤ)).map
    (projection (reducedFunctor F₂ F₂) P ≫ (P202.GoodPairQuotient.relativeComparison F₂ P).hom).op) k

private theorem relativeProjection_natural {P Q : Pair.{0}} (f : P ⟶ Q) :
      (reducedFunctor F₂ F₂).map f.map ≫
        (projection (reducedFunctor F₂ F₂) Q ≫ (P202.GoodPairQuotient.relativeComparison F₂ Q).hom) =
      (projection (reducedFunctor F₂ F₂) P ≫ (P202.GoodPairQuotient.relativeComparison F₂ P).hom) ≫
        P202Specs.RelativeSingularChains.relativeMap (ordinaryFunctor F₂ F₂) f := by
  let F := reducedFunctor F₂ F₂
  let G := ordinaryFunctor F₂ F₂
  let iP : F.obj P.space ⟶ G.obj P.space := forgetAugmentation F₂ P.space
  let iQ : F.obj Q.space ⟶ G.obj Q.space := forgetAugmentation F₂ Q.space
  have h₁ : F.map f.map ≫ iQ = iP ≫ G.map f.map := forgetAugmentation_naturality F₂ f.map
  have h₂ := projection_map G f
  rw [relativeProjection_forget, relativeProjection_forget]
  change F.map f.map ≫ iQ ≫ projection G Q =
    (iP ≫ projection G P) ≫ P202Specs.RelativeSingularChains.relativeMap G f
  rw [← Category.assoc, h₁, Category.assoc, ← h₂, ← Category.assoc]

set_option maxHeartbeats 400000 in
private theorem reduction_natural {P Q : Pair.{0}} (f : P ⟶ Q) (k : ℤ) (x : HCR F₂ Q k) :
    (reducedCohomologyFunctor F₂ k).map f.map.op (reduceRelative Q k x) =
      reduceRelative P k ((relativeCohomologyFunctor F₂ k).map f.op x) := by
  let F := dualComplexFunctor F₂ F₂ (.down ℤ) ⋙ homologyFunctor _ _ (k : ℤ)
  let gP := projection (reducedFunctor F₂ F₂) P ≫ (P202.GoodPairQuotient.relativeComparison F₂ P).hom
  let gQ := projection (reducedFunctor F₂ F₂) Q ≫ (P202.GoodPairQuotient.relativeComparison F₂ Q).hom
  let fr := (reducedFunctor F₂ F₂).map f.map
  let fo := P202Specs.RelativeSingularChains.relativeMap (ordinaryFunctor F₂ F₂) f
  have he : fr ≫ gQ = gP ≫ fo := relativeProjection_natural f
  have h₁ : F.map (fr ≫ gQ).op = F.map gQ.op ≫ F.map fr.op := F.map_comp gQ.op fr.op
  have h₂ : F.map (gP ≫ fo).op = F.map fo.op ≫ F.map gP.op := F.map_comp fo.op gP.op
  have h₃ : F.map (fr ≫ gQ).op = F.map (gP ≫ fo).op :=
    congrArg (fun (g : (reducedFunctor F₂ F₂).obj P.space ⟶
      P202Specs.RelativeSingularChains.ordinary F₂ F₂ Q) => F.map g.op) he
  exact congrArg (fun (g : HCR F₂ Q k ⟶ reducedHC F₂ P.space k) => g x) (h₁.symm.trans (h₃.trans h₂))

open private pointReduction finiteSmashKunneth quotientSmash
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_MOCoalgebra_FiniteComparison

theorem pointReduction_bijective : Specs.ConeProduct.Expected.pointReduction_bijective :=
  fun X k => (pointReduction X k).bijective

theorem pointReduction_natural : Specs.ConeProduct.Expected.pointReduction_natural :=
  fun f k x => reduction_natural f k x

private abbrev relativeChange (P : Pair.{0}) := (P202.GoodPairQuotient.relativeComparison F₂ P).hom

private theorem relativeChange_natural {P Q : Pair.{0}} (f : P ⟶ Q) :
    relativeMap reducedChain f ≫ relativeChange Q =
      relativeChange P ≫ relativeMap ordinaryChain f := by
  apply (cancel_epi (projection reducedChain P)).mp
  calc
    projection reducedChain P ≫ (relativeMap reducedChain f ≫ relativeChange Q) =
        reducedChain.map f.map ≫ (projection reducedChain Q ≫ relativeChange Q) := by
      simp only [← Category.assoc, projection_map]
    _ = forgetAugmentation F₂ P.space ≫ (ordinaryChain.map f.map ≫ projection ordinaryChain Q) := by
      rw [relativeProjection_forget, ← Category.assoc, forgetAugmentation_naturality, Category.assoc]
    _ = projection reducedChain P ≫ (relativeChange P ≫ relativeMap ordinaryChain f) := by
      rw [← projection_map, ← Category.assoc, ← relativeProjection_forget, Category.assoc]

/-- The cochain comparison obtained by dualizing the chain maps that forget augmentation. -/
private def augmentedComparison (P : Pair.{0}) :
    cochainSequence F₂ F₂ P ⟶ reducedPairSequence F₂ P :=
  ShortComplex.Hom.mk (dualChain.map (relativeChange P).op)
    (dualChain.map (forgetAugmentation F₂ P.space).op)
    (dualChain.map (forgetAugmentation F₂ P.sub).op)
    (by
      have h := congrArg (fun g => dualChain.map g.op) (relativeProjection_forget P)
      exact ((dualChain.map_comp (relativeChange P).op (projection reducedChain P).op).symm.trans h).trans
        (dualChain.map_comp (projection ordinaryChain P).op (forgetAugmentation F₂ P.space).op))
    (by
      have h := congrArg (fun g => dualChain.map g.op)
        (forgetAugmentation_naturality F₂ P.inclusion)
      exact ((dualChain.map_comp (forgetAugmentation F₂ P.space).op (inclusion reducedChain P).op).symm.trans h).trans
        (dualChain.map_comp (inclusion ordinaryChain P).op (forgetAugmentation F₂ P.sub).op))

private abbrev relativeChangeAt (P : Pair.{0}) (k : ℤ) :
    HCR F₂ P k ⟶ reducedHCR F₂ P k :=
  homologyMap ((augmentedComparison P).τ₁) k

private theorem relativeChangeAt_natural {P Q : Pair.{0}} (f : P ⟶ Q) (k : ℤ) :
    (relativeCohomologyFunctor F₂ k).map f.op ≫ relativeChangeAt P k =
      relativeChangeAt Q k ≫ reducedPairCohomologyMap F₂ f k := by
  change (dualHom k).map (relativeMap ordinaryChain f).op ≫
      (dualHom k).map (relativeChange P).op =
    (dualHom k).map (relativeChange Q).op ≫ (dualHom k).map (relativeMap reducedChain f).op
  rw [← (dualHom k).map_comp, ← (dualHom k).map_comp, ← op_comp, ← op_comp,
    relativeChange_natural]

private theorem pointReduction_factors (X : BasedSpace.{0}) (k : ℤ) :
    relativeChangeAt (pointPair X) k ≫ reducedPairProjection F₂ (pointPair X) k =
      pointPairToReduced X k := by
  exact ((dualHom k).map_comp (relativeChange (pointPair X)).op
    (projection reducedChain (pointPair X)).op).symm

private theorem pointReduction_forget (X : BasedSpace.{0}) (k : ℤ) :
    pointPairToReduced X k =
      pairForget (pointPair X) k ≫ (dualHom k).map (forgetAugmentation F₂ X.space).op := by
  change (dualHom k).map (projection reducedChain (pointPair X) ≫ relativeChange (pointPair X)).op =
    (dualHom k).map (projection ordinaryChain (pointPair X)).op ≫
      (dualHom k).map (forgetAugmentation F₂ X.space).op
  have h := congrArg (fun (g : reducedChain.obj X.space ⟶
    P202Specs.RelativeSingularChains.ordinary F₂ F₂ (pointPair X)) => (dualHom k).map g.op)
    (relativeProjection_forget (pointPair X))
  exact h.trans
    ((dualHom k).map_comp (projection ordinaryChain (pointPair X)).op (forgetAugmentation F₂ X.space).op)

private theorem hom_apply_eq {U V : ModuleCat F₂} {f g : U ⟶ V} (h : f = g) (x : U) :
    f x = g x := congrArg (fun m : U ⟶ V => m x) h

private theorem baseHomeomorph_comp_inverse (X : BasedSpace.{0}) [T1Space X] :
    coneBaseTop X ≫ homeomorphHom (coneBaseHomeomorph X).symm = 𝟙 _ := by
  exact TopCat.hom_ext (ContinuousMap.ext (coneBaseHomeomorph X).symm_apply_apply)

private abbrev cohom (k : ℤ) := cohomologyFunctor F₂ k
private abbrev relCohom (k : ℤ) := relativeCohomologyFunctor F₂ k

private theorem map_comp_apply {C : Type*} [Category C] (F : C ⥤ ModuleCat F₂)
    {A B D : C} (f : A ⟶ B) (g : B ⟶ D) (x : F.obj A) :
    F.map (f ≫ g) x = F.map g (F.map f x) :=
  hom_apply_eq (F.map_comp f g) x

private theorem cohom_retract {C : Type*} [Category C] (F : Cᵒᵖ ⥤ ModuleCat F₂)
    {A B : C} (f : A ⟶ B) (r : B ⟶ A) (hr : f ≫ r = 𝟙 A) (u : F.obj (op A)) :
    F.map f.op (F.map r.op u) = u := by
  rw [← map_comp_apply, ← op_comp, hr, op_id]
  exact hom_apply_eq (F.map_id _) u

private theorem augment_natural {A B : TopCat.{0}} (g : A ⟶ B) (k : ℤ) :
    (cohom k).map g.op ≫ (dualHom k).map (forgetAugmentation F₂ A).op =
        (dualHom k).map (forgetAugmentation F₂ B).op ≫ (reducedCohomologyFunctor F₂ k).map g.op := by
  let F := dualHom k
  have h := congrArg (fun (f : reducedChain.obj A ⟶ ordinaryChain.obj B) => F.map f.op)
    (forgetAugmentation_naturality F₂ g).symm
  exact ((F.map_comp (ordinaryChain.map g).op (forgetAugmentation F₂ A).op).symm.trans h).trans
    (F.map_comp (forgetAugmentation F₂ B).op (reducedChain.map g).op)

set_option maxHeartbeats 1200000 in
theorem normalizedConeBoundary : Specs.ConeProduct.Expected.normalizedConeBoundary := by
  intro W X _ k s hs a b hab
  obtain ⟨C, hC, hs⟩ := hs
  subst X
  let X := C.toBasedSpace
  let P := conePair X
  let S := suspension X
  let Q := pointPair S
  let hR : DegreewiseShortExact (reducedPairSequence F₂ P) := (shortExact_iff_degreewise_shortExact _).mp
    (SpaceCofibers.reducedCochainSequence_shortExact F₂ P)
  obtain ⟨f, j, hf, hj, h⟩ := W.D.normalized C k
  have hf' : f = coneCollapsePair X :=
    P202Specs.RelativeSingularChains.PairMap.ext _ _ (TopCat.hom_ext (ContinuousMap.ext hf))
  have hj' : j = coneBaseTop X :=
    TopCat.hom_ext (ContinuousMap.ext fun x => Subtype.ext (hj x))
  subst f
  subst j
  obtain ⟨q, hq, hconn⟩ := h hR
  let c := relativeChangeAt Q (k + 1)
  let g : P.sub ⟶ X.space := homeomorphHom (coneBaseHomeomorph X).symm
  let u := (cohomologyFunctor F₂ k).map g.op
    (pairForget (pointPair X) k a)
  have hu : (dualHom k).map (forgetAugmentation F₂ P.sub).op u =
      (reducedCohomologyFunctor F₂ k).map g.op
        (pointPairToReduced X k a) := by
    exact (hom_apply_eq (augment_natural g k) _).trans
      (congrArg (fun x : Reduced X k => (reducedCohomologyFunctor F₂ k).map g.op x)
        (hom_apply_eq (pointReduction_forget X k) a).symm)
  have hbase : (reducedCohomologyFunctor F₂ k).map (coneBaseTop X).op
      ((dualHom k).map (forgetAugmentation F₂ P.sub).op u) = pointPairToReduced X k a := by
    rw [hu]
    exact cohom_retract (reducedCohomologyFunctor F₂ k) (coneBaseTop X) g
      (baseHomeomorph_comp_inverse X) _
  have hb : q.hom (s (pointPairToReduced X k a)) = c b := by
    rw [← hab]
    have hb' := hom_apply_eq (pointReduction_factors S (k + 1)) b
    change reducedPairProjection F₂ Q (k + 1) (c b) = _ at hb'
    have hb'' := (hom_apply_eq hq (c b)).symm.trans hb'
    exact (congrArg (fun x : Reduced S (k + 1) => q.hom x) hb''.symm).trans
      (q.toLinearEquiv.apply_symm_apply (c b))
  have hnormal := hom_apply_eq hconn ((dualHom k).map (forgetAugmentation F₂ P.sub).op u)
  change reducedPairCohomologyMap F₂ (coneCollapsePair X) (k + 1)
    (q.hom ((W.D.suspensionIso C k).hom
      ((reducedCohomologyFunctor F₂ k).map (coneBaseTop X).op
        ((dualHom k).map (forgetAugmentation F₂ P.sub).op u)))) =
    connecting hR k (k + 1) (by simp) ((dualHom k).map (forgetAugmentation F₂ P.sub).op u) at hnormal
  have hs' (x : Reduced X k) : s x = (W.D.suspensionIso C k).hom x := hs x
  rw [hbase, ← hs', hb] at hnormal
  let d := relativeChangeAt P (k + 1)
  have : IsIso d := by
    change IsIso ((dualHom (k + 1)).map (relativeChange P).op)
    infer_instance
  have hd : Function.Injective d := (asIso d).toLinearEquiv.injective
  apply hd
  exact (hom_apply_eq (relativeChangeAt_natural (coneCollapsePair X) (k + 1)) b).trans
    (hnormal.trans (hom_apply_eq
      ((P202.ChainLES.naturality (augmentedComparison P)
        (P202.CohomologyPairs.short_exact F₂ F₂ P) hR).2.2 k (k + 1) (by simp)) u).symm)

private theorem pairBoundary_natural {P Q : Pair.{0}} (f : P ⟶ Q) (k : ℤ)
    (a : HC F₂ Q.sub k) :
    (relCohom (k + 1)).map f.op (pairBoundary Q k a) =
      pairBoundary P k ((cohom k).map f.restrict.op a) :=
  hom_apply_eq ((P202.ChainLES.naturality (cochainSequenceMap F₂ F₂ f)
    (P202.CohomologyPairs.short_exact F₂ F₂ Q)
    (P202.CohomologyPairs.short_exact F₂ F₂ P)).2.2 k (k + 1) (by simp)) a

private theorem pairForget_natural {P Q : Pair.{0}} (f : P ⟶ Q) (k : ℤ)
    (a : HCR F₂ Q k) :
    pairForget P k ((relCohom k).map f.op a) =
      (cohom k).map f.map.op (pairForget Q k a) :=
  hom_apply_eq ((P202.ChainLES.naturality (cochainSequenceMap F₂ F₂ f)
    (P202.CohomologyPairs.short_exact F₂ F₂ Q)
    (P202.CohomologyPairs.short_exact F₂ F₂ P)).1 k).symm a

set_option maxHeartbeats 900000 in
theorem coneTimesBoundary : Specs.ConeProduct.Expected.coneTimesBoundary := by
  intro n m N L W k s hs a b hab
  let X := T n N
  let Y := T m L
  let Z := StagePair n m N L
  let f := coneTimesToSmash X Y
  let g := coneCollapsePair Z
  let e := pairTimesBaseTop X Y.space
  let ei : (pairTimes (conePair X) Y.space).sub ⟶ productSpace X.space Y.space :=
    homeomorphHom (pairTimesBase X Y.space).symm
  let z : (conePair Z).sub ⟶ Z.space := homeomorphHom (coneBaseHomeomorph Z).symm
  let t := (smashQuotientPair X Y).map
  have he : ei ≫ e = 𝟙 _ :=
    TopCat.hom_ext (ContinuousMap.ext (pairTimesBase X Y.space).apply_symm_apply)
  have hbase : e ≫ f.restrict = t ≫ coneBaseTop Z := coneTimesToSmash_base n m N L
  have hz : coneBaseTop Z ≫ z = 𝟙 Z.space := baseHomeomorph_comp_inverse Z
  have hf : f.restrict ≫ z = ei ≫ t := calc
    f.restrict ≫ z = (ei ≫ e) ≫ (f.restrict ≫ z) :=
      (congrArg (· ≫ (f.restrict ≫ z)) he).trans (Category.id_comp _ ) |>.symm
    _ = ei ≫ ((e ≫ f.restrict) ≫ z) := by simp only [Category.assoc]
    _ = ei ≫ ((t ≫ coneBaseTop Z) ≫ z) := congrArg (fun m => ei ≫ (m ≫ z)) hbase
    _ = ei ≫ t := by
      exact congrArg (ei ≫ ·) ((Category.assoc t (coneBaseTop Z) z).trans
        ((congrArg (t ≫ ·) hz).trans (Category.comp_id t)))
  change (relCohom (k + 1)).map (f ≫ g).op b =
    pairBoundary _ k ((cohom k).map (ei ≫ t).op (pairForget _ k a))
  rw [op_comp, map_comp_apply, normalizedConeBoundary W Z k s hs a b hab, pairBoundary_natural,
    ← map_comp_apply, ← op_comp, hf]
  rfl

private theorem boundary_exact {P : Pair.{0}} (k : ℤ) (x : HC F₂ P.sub k)
    (hx : pairBoundary P k x = 0) :
    ∃ y : HC F₂ P.space k, (cohom k).map P.inclusion.op y = x := by
  let S := cochainSequence F₂ F₂ P
  let hS := shortExact_of_degreewise_shortExact S (P202.CohomologyPairs.short_exact F₂ F₂ P)
  exact (ShortComplex.moduleCat_exact_iff _).mp (hS.homology_exact₃ k (k+1) (by simp)) x hx

private theorem forget_injective_of_retract (P : Pair.{0}) (r : P.space ⟶ P.sub)
    (hr : P.inclusion ≫ r = 𝟙 _) (k : ℤ) :
    Function.Injective (pairForget P k) := by
  let S := cochainSequence F₂ F₂ P
  let hS := shortExact_of_degreewise_shortExact S (P202.CohomologyPairs.short_exact F₂ F₂ P)
  have hi : Function.Surjective (homologyMap S.g (k-1)) := fun x =>
    ⟨(cohom (k-1)).map r.op x, cohom_retract (cohom (k-1)) P.inclusion r hr x⟩
  let d := hS.δ (k-1) k (by simp)
  have hd (x : HC F₂ P.sub (k-1)) : d x = 0 := by
    obtain ⟨y, rfl⟩ := hi x
    exact hom_apply_eq (hS.comp_δ (k-1) k (by simp)) y
  apply (injective_iff_map_eq_zero (pairForget P k).hom).mpr
  intro a ha
  obtain ⟨x, hx⟩ := (ShortComplex.moduleCat_exact_iff _).mp
    (hS.homology_exact₁ (k-1) k (by simp)) a ha
  exact hx.symm.trans (hd x)

private theorem pointForget_injective (X : BasedSpace.{0}) (k : ℕ) :
    Function.Injective (forget F₂ (pointPair X) k) := by
  let P := pointPair X
  let r : P.space ⟶ P.sub := TopCat.ofHom ⟨fun _ => ⟨X.point, rfl⟩, continuous_const⟩
  exact forget_injective_of_retract P r
    (TopCat.hom_ext (ContinuousMap.ext fun x => Subtype.ext x.property.symm)) k

theorem suspensionTimes_forget_injective : Specs.ConeProduct.Expected.suspensionTimes_forget_injective := by
  intro X Y k
  let P := pairTimes (pointPair (suspension X)) Y.space
  let r : P.space ⟶ P.sub := TopCat.ofHom
    ⟨fun p => ⟨((suspension X).point, p.2), rfl⟩,
      (continuous_const.prodMk continuous_snd).subtype_mk _⟩
  exact forget_injective_of_retract P r
    (TopCat.hom_ext (ContinuousMap.ext fun x => Subtype.ext (Prod.ext x.property.symm rfl))) k
private theorem tensorForget_injective {A B C D : Type} [AddCommGroup A] [Module F₂ A]
    [AddCommGroup B] [Module F₂ B] [AddCommGroup C] [Module F₂ C] [AddCommGroup D] [Module F₂ D]
    (f : A →ₗ[F₂] B) (hf : Function.Injective f) (g : C →ₗ[F₂] D) (hg : Function.Injective g) :
    Function.Injective (TensorProduct.map f g) := by
  obtain ⟨f', hf'⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  obtain ⟨g', hg'⟩ := g.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hg)
  apply Function.LeftInverse.injective (g := TensorProduct.map f' g')
  intro z
  have h : (TensorProduct.map f' g').comp (TensorProduct.map f g) = LinearMap.id := by
    rw [← TensorProduct.map_comp, hf', hg', TensorProduct.map_id]
  exact LinearMap.congr_fun h z

private abbrev quotientForget (X Y : BasedSpace.{0}) (k : ℕ) :
    HCR F₂ (quotientPair (wedgePair X Y)) k →ₗ[F₂] HC F₂ (wedgePair X Y).space k :=
  (forget F₂ (wedgePair X Y) k).comp
    ((relativeCohomologyFunctor F₂ k).map (quotientPairMap (wedgePair X Y)).op).hom

private theorem quotientForget_injective (n m N L k : ℕ) :
    Function.Injective (quotientForget (T n N) (T m L) k) := by
  let X := T n N
  let Y := T m L
  obtain ⟨e, he⟩ := finiteSmashKunneth n m N L k
  have hfinXY : FieldProducts.Specs.FiniteFactor F₂ X.space Y.space := Or.inl (by
    obtain ⟨C, hC, hfin⟩ := finiteBasedCW n N
    change ∀ i : ℕ, FiniteDimensional F₂ (Homology.Specs.H F₂ (T n N).space i)
    rw [← hC]
    intro i
    let := SpaceCofibers.cwStructure C
    let : Finite (P202.Cellular.Cell C.toBasedSpace i) := hfin i
    exact P202.Homology.EulerPoincare.singularFinite C.toBasedSpace F₂)
  obtain ⟨eA, heA⟩ := FieldProducts.productKunneth F₂ X.space Y.space hfinXY k
  let j : FieldProducts.Specs.BasedCohomologySum F₂ (p202Space X) (p202Space Y) k →ₗ[F₂]
      FieldProducts.Specs.CohomologySum F₂ X.space Y.space k :=
    DirectSum.lmap (fun i : Diagonal k => TensorProduct.map
      (forget F₂ (MOClasses.Specs.pointPair X) i.val.1) (forget F₂ (MOClasses.Specs.pointPair Y) i.val.2))
  have hj : Function.Injective j := (DirectSum.lmap_injective _).2 fun i =>
    tensorForget_injective _ (pointForget_injective X i.val.1) _ (pointForget_injective Y i.val.2)
  have h : (quotientForget X Y k).comp e.toLinearMap = eA.toLinearMap.comp j := by
    apply DirectSum.linearMap_ext
    intro i
    apply TensorProduct.ext'
    intro a b
    change HCR F₂ (MOClasses.Specs.pointPair X) i.val.1 at a
    change HCR F₂ (MOClasses.Specs.pointPair Y) i.val.2 at b
    change quotientForget X Y k (e (DirectSum.lof F₂ _ _ i (a ⊗ₜ[F₂] b))) =
      eA (j (DirectSum.lof F₂ _ _ i (a ⊗ₜ[F₂] b)))
    have hj' : j (DirectSum.lof F₂ _ _ i (a ⊗ₜ[F₂] b)) =
        DirectSum.lof F₂ _ _ i ((forget F₂ (MOClasses.Specs.pointPair X) i.val.1 a) ⊗ₜ[F₂]
          (forget F₂ (MOClasses.Specs.pointPair Y) i.val.2 b)) := by
      dsimp only [j]
      rw [DirectSum.lmap_lof]
      exact congrArg (DirectSum.lof F₂ _ _ i) (TensorProduct.map_tmul _ _ a b)
    exact (he i a b).trans ((congrArg eA hj').trans (heA i _ _)).symm
  intro a b hab
  apply e.symm.injective
  apply hj
  apply eA.injective
  have ha := LinearMap.congr_fun h (e.symm a)
  have hb := LinearMap.congr_fun h (e.symm b)
  change quotientForget X Y k (e (e.symm a)) = _ at ha
  change quotientForget X Y k (e (e.symm b)) = _ at hb
  rw [e.apply_symm_apply] at ha hb
  exact ha.symm.trans (hab.trans hb)


set_option maxHeartbeats 850000 in
theorem smashPoint_detects : Specs.ConeProduct.Expected.smashPoint_detects := by
  intro n m N L k
  let X := T n N
  let Y := T m L
  let P := wedgePair X Y
  let Q := pointPair (smash X Y)
  obtain ⟨e, he⟩ := quotientSmash n m N L
  have hpoint : e (quotientProjection P (X.point,Y.point)) = (smash X Y).point :=
    he (X.point,Y.point)
  let f : quotientPair P ⟶ Q := ⟨homeomorphHom e, by
    rintro _ ⟨p,hp,rfl⟩
    exact (he p).trans (smash_eq_point_of_axis hp)⟩
  let g : Q ⟶ quotientPair P := ⟨homeomorphHom e.symm, by
    intro x hx
    change x = (smash X Y).point at hx
    refine ⟨(X.point,Y.point), Or.inl rfl, ?_⟩
    change quotientProjection P (X.point,Y.point) = e.symm x
    exact e.injective (hpoint.trans ((e.apply_symm_apply x).trans hx).symm)⟩
  have hfg : g ≫ f = 𝟙 _ := P202Specs.RelativeSingularChains.PairMap.ext _ _
    (TopCat.hom_ext (ContinuousMap.ext e.apply_symm_apply))
  have hq : quotientPairMap P ≫ f = smashQuotientPair X Y :=
    P202Specs.RelativeSingularChains.PairMap.ext _ _ (TopCat.hom_ext (ContinuousMap.ext he))
  intro a b hab
  have h := quotientForget_injective n m N L k
  have hab' : (relCohom k).map f.op a = (relCohom k).map f.op b := h (by
    change pairForget P k ((relCohom k).map (quotientPairMap P).op ((relCohom k).map f.op a)) =
      pairForget P k ((relCohom k).map (quotientPairMap P).op ((relCohom k).map f.op b))
    simp only [← map_comp_apply, ← op_comp, hq]
    exact hab)
  have hinv (x : HCR F₂ Q k) : (relCohom k).map g.op ((relCohom k).map f.op x) = x :=
    cohom_retract (relCohom k) g f hfg x
  exact (hinv a).symm.trans ((congrArg ((relCohom k).map g.op) hab').trans (hinv b))

private theorem restrict_forget_zero (P : Pair.{0}) (k : ℤ) (a : HCR F₂ P k) :
    (cohom k).map P.inclusion.op (pairForget P k a) = 0 := by
  let S := cochainSequence F₂ F₂ P
  have h : homologyMap S.f k ≫ homologyMap S.g k = 0 := by
    rw [← homologyMap_comp, S.zero, homologyMap_zero]
  exact hom_apply_eq h a

private theorem coneProduct_projection_surjective (X Y : BasedSpace.{0}) (k : ℤ) :
    Function.Surjective
      ((cohom k).map (P202Specs.AlexanderWhitney.secondProjection (reducedCone X).space Y.space).op) := by
  let : ContractibleSpace (reducedCone X) := SpaceCofibers.ConeGeometry.coneContractible X
  obtain ⟨c, ⟨h⟩⟩ := (contractible_iff_id_nullhomotopic (reducedCone X)).mp inferInstance
  let A := productSpace (reducedCone X).space Y.space
  let p : A ⟶ Y.space := P202Specs.AlexanderWhitney.secondProjection _ _
  let i : Y.space ⟶ A := TopCat.ofHom ⟨fun y => (c,y), continuous_const.prodMk continuous_id⟩
  have H : TopCat.Homotopy (𝟙 A) (p ≫ i) := by
    let H' := h.prodMap (ContinuousMap.Homotopy.refl (ContinuousMap.id Y))
    exact ⟨H'.toContinuousMap, fun x => Prod.ext (h.apply_zero x.1) rfl,
      fun x => Prod.ext (h.apply_one x.1) rfl⟩
  have he := (P202.CohomologyPairs.homotopy_invariant F₂ F₂).1 H k
  intro v
  refine ⟨(cohom k).map i.op v, ?_⟩
  rw [← map_comp_apply, ← op_comp, ← he, op_id]
  exact hom_apply_eq ((cohom k).map_id _) v

set_option maxHeartbeats 1000000 in
/-- A zero pullback gives a desuspended class whose Cartesian image extends over
the cone product. The extension comes from the second factor and vanishes there
because the relative class pulls back to zero on the basepoint axis. -/
theorem coneTimes_detects : Specs.ConeProduct.Expected.coneTimes_detects := by
  intro n m N L W k s hs
  let X := T n N
  let Y := T m L
  let Z := StagePair n m N L
  let P := pairTimes (conePair X) Y.space
  let Q := pointPair Z
  let q := (smashQuotientPair X Y).map
  let e := pairTimesBaseTop X Y.space
  let ei : (pairTimes (conePair X) Y.space).sub ⟶ productSpace X.space Y.space :=
    homeomorphHom (pairTimesBase X Y.space).symm
  let p := P202Specs.AlexanderWhitney.secondProjection (reducedCone X).space Y.space
  let p₀ := P202Specs.AlexanderWhitney.secondProjection X.space Y.space
  change Function.Injective ((relCohom ((k : ℤ) + 1)).map (coneTimesCollapse X Y).op)
  apply (injective_iff_map_eq_zero ((relCohom ((k : ℤ) + 1)).map (coneTimesCollapse X Y).op).hom).mpr
  intro b hb
  obtain ⟨a, ha⟩ := (pointReduction_bijective Z k).surjective
    (s.symm (pointPairToReduced (suspension Z) ((k : ℤ) + 1) b))
  have hab : pointPairToReduced (suspension Z) ((k : ℤ) + 1) b =
      s (pointPairToReduced Z k a) := by rw [ha, s.apply_symm_apply]
  let x := (cohom k).map (ei ≫ q).op (pairForget Q k a)
  have hx : pairBoundary P k x = 0 :=
    (coneTimesBoundary n m N L W k s hs a b hab).symm.trans hb
  obtain ⟨v, hv⟩ := boundary_exact k x hx
  obtain ⟨u, hu⟩ := coneProduct_projection_surjective X Y k v
  have hq : (cohom k).map q.op (pairForget Q k a) = (cohom k).map p₀.op u := by
    have he : e ≫ ei = 𝟙 _ := TopCat.hom_ext
      (ContinuousMap.ext (pairTimesBase X Y.space).symm_apply_apply)
    have hp : e ≫ P.inclusion ≫ p = p₀ :=
      TopCat.hom_ext (ContinuousMap.ext fun _ => rfl)
    have hq' : e ≫ (ei ≫ q) = q :=
      (Category.assoc e ei q).symm.trans ((congrArg (· ≫ q) he).trans (Category.id_comp q))
    have hv' : (cohom k).map P.inclusion.op ((cohom k).map p.op u) =
        (cohom k).map (ei ≫ q).op (pairForget Q k a) :=
      (congrArg (fun z : HC F₂ P.space k => (cohom k).map P.inclusion.op z) hu).trans hv
    calc
      (cohom k).map q.op (pairForget Q k a) =
          (cohom k).map (e ≫ (ei ≫ q)).op (pairForget Q k a) :=
        congrArg (fun (f : productSpace X.space Y.space ⟶ Q.space) =>
          (cohom k).map f.op (pairForget Q k a)) hq'.symm
      _ = (cohom k).map e.op ((cohom k).map (ei ≫ q).op (pairForget Q k a)) :=
        map_comp_apply (cohom k) (ei ≫ q).op e.op _
      _ = (cohom k).map e.op ((cohom k).map P.inclusion.op ((cohom k).map p.op u)) :=
        congrArg (fun z : HC F₂ P.sub k => (cohom k).map e.op z) hv'.symm
      _ = (cohom k).map (e ≫ (P.inclusion ≫ p)).op u := by
        exact (congrArg (fun z : HC F₂ P.sub k => (cohom k).map e.op z)
          (map_comp_apply (cohom k) p.op P.inclusion.op u).symm).trans
          (map_comp_apply (cohom k) (P.inclusion ≫ p).op e.op u).symm
      _ = (cohom k).map p₀.op u :=
        congrArg (fun (f : productSpace X.space Y.space ⟶ Y.space) => (cohom k).map f.op u) hp
  let j : Y.space ⟶ productSpace X.space Y.space :=
    TopCat.ofHom ⟨fun y => (X.point,y), continuous_const.prodMk continuous_id⟩
  let l : Y.space ⟶ Q.sub := TopCat.ofHom ⟨fun _ => ⟨Z.point, rfl⟩, continuous_const⟩
  have hj : j ≫ q = l ≫ Q.inclusion := TopCat.hom_ext
    (ContinuousMap.ext fun _ => smash_eq_point_of_axis (Or.inl rfl))
  have hpj : j ≫ p₀ = 𝟙 Y.space := TopCat.hom_ext (ContinuousMap.ext fun _ => rfl)
  have hz : u = 0 := calc
    u = (cohom k).map j.op ((cohom k).map p₀.op u) := (cohom_retract (cohom k) j p₀ hpj u).symm
    _ = (cohom k).map j.op ((cohom k).map q.op (pairForget Q k a)) :=
      congrArg (fun z : HC F₂ (productSpace X.space Y.space) k => (cohom k).map j.op z) hq.symm
    _ = (cohom k).map (j ≫ q).op (pairForget Q k a) :=
      (map_comp_apply (cohom k) q.op j.op _).symm
    _ = (cohom k).map (l ≫ Q.inclusion).op (pairForget Q k a) :=
      congrArg (fun (f : Y.space ⟶ Q.space) => (cohom k).map f.op (pairForget Q k a)) hj
    _ = 0 := (map_comp_apply (cohom k) Q.inclusion.op l.op _).trans
      ((congrArg (fun z : HC F₂ Q.sub k => (cohom k).map l.op z)
        (restrict_forget_zero Q k a)).trans (map_zero _))
  have ha0 : a = 0 := (smashPoint_detects n m N L k) (by
    rw [map_zero]
    exact (pairForget_natural (smashQuotientPair X Y) k a).trans
      (hq.trans ((congrArg (fun z : HC F₂ Y.space k => (cohom k).map p₀.op z) hz).trans (map_zero _))))
  exact (pointReduction_bijective (suspension Z) ((k : ℤ) + 1)).injective
    (by rw [hab, ha0, map_zero, map_zero, map_zero])

end JointGeometry.MOCoalgebra
