import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_MOCoalgebra_FiniteCrossSuspension
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_MOCoalgebra_MixedCupConnection
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_MOCoalgebra_ConeProductDetection

import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_MOCoalgebra_ConeProductDetection
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_MOCoalgebra_MixedCupConnection
noncomputable section

open CategoryTheory Opposite HomologicalComplex Set Topology
open scoped unitInterval

namespace JointGeometry.MOCoalgebra

open JointGeometry.MOCoalgebra.Specs Spectra.Specs
open Specs.ConeProduct
open EMSpaces.Specs (F₂)
open SpaceCofibers.Specs (pullback)
open SpaceCofibers.Specs.ConeGeometry
open SpaceCofibers.ConeGeometry (coneBaseHomeomorph)
open MOClasses.Specs (pointPair pointPairToReduced)
open Homology.Specs (Pair HC HCR reducedHC relativeCohomologyFunctor reducedCohomologyFunctor
  cohomologyFunctor cohomologyCross cup)
open P202Specs.AlexanderWhitney (productSpace firstProjection secondProjection)
open P202Specs.CupProduct (hPullback)
open P202.CupProduct (hCup)
open P202Specs.RelativeSingularChains (projection projection_map)
open P202Specs.SingularChains (ordinaryFunctor reducedFunctor)
open P202Specs.CohomologyPairs (dualComplexFunctor ordinaryCochains ordinaryCochainFunctor)
open P202Specs.GoodPairQuotient (quotientPair quotientPairMap quotientProjection)
open P202.AlexanderDuality (forgetAugmentation forgetAugmentation_naturality)
open FieldProducts.Specs (forget)

attribute [local instance] finiteCompact finiteHausdorff smashHausdorff

local notation "CH" k => cohomologyFunctor F₂ k
local notation "RH" k => relativeCohomologyFunctor F₂ k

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
private theorem reduction_natural {P Q : Pair.{0}} (f : P ⟶ Q) (k : ℕ) (x : HCR F₂ Q k) :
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
private def basedTopMap {X Y : BasedSpace.{0}} (f : BasedMap X Y) : X.space ⟶ Y.space :=
  TopCat.ofHom f.hom

private def productTopMap {X Y X' Y' : TopCat.{0}} (f : X ⟶ X') (g : Y ⟶ Y') :
    productSpace X Y ⟶ productSpace X' Y' :=
  TopCat.ofHom ⟨fun p => (f p.1, g p.2),
    (f.hom.continuous.comp continuous_fst).prodMk (g.hom.continuous.comp continuous_snd)⟩

private theorem absoluteCross_natural {X Y X' Y' : TopCat.{0}}
    (f : X ⟶ X') (g : Y ⟶ Y') (p q : ℕ) (a : HC F₂ X' p) (b : HC F₂ Y' q) :
    (cohomologyFunctor F₂ (↑(p + q) : ℤ)).map (productTopMap f g).op
      (cohomologyCross F₂ X' Y' p q a b) =
    cohomologyCross F₂ X Y p q ((cohomologyFunctor F₂ p).map f.op a)
      ((cohomologyFunctor F₂ q).map g.op b) := by
  let F := cohomologyFunctor F₂ (p : ℤ)
  let G := cohomologyFunctor F₂ (q : ℤ)
  have hp : (productTopMap f g) ≫ firstProjection X' Y' = firstProjection X Y ≫ f := rfl
  have hq : (productTopMap f g) ≫ secondProjection X' Y' = secondProjection X Y ≫ g := rfl
  have hm₁ : F.map (firstProjection X' Y').op ≫ F.map (productTopMap f g).op =
      F.map f.op ≫ F.map (firstProjection X Y).op := by
    rw [← F.map_comp, ← F.map_comp, ← op_comp, ← op_comp, hp]
  have hm₂ : G.map (secondProjection X' Y').op ≫ G.map (productTopMap f g).op =
      G.map g.op ≫ G.map (secondProjection X Y).op := by
    rw [← G.map_comp, ← G.map_comp, ← op_comp, ← op_comp, hq]
  have h₁ := congrArg (fun (u : HC F₂ X' p ⟶ HC F₂ (productSpace X Y) p) => u a) hm₁
  have h₂ := congrArg (fun (u : HC F₂ Y' q ⟶ HC F₂ (productSpace X Y) q) => u b) hm₂
  exact (P202.CupProduct.represented_product_natural F₂ (hCup F₂)
    (P202.CupProduct.hCup_represents F₂) (productTopMap f g) p q _ _).trans
    (congrArg₂ (fun x y => hCup F₂ (productSpace X Y) p q x y) h₁ h₂)

private theorem forget_natural {P Q : Pair.{0}} (f : P ⟶ Q) (k : ℕ) (a : HCR F₂ Q k) :
    forget F₂ P k ((relativeCohomologyFunctor F₂ k).map f.op a) =
      (cohomologyFunctor F₂ k).map f.map.op (forget F₂ Q k a) := by
  let H := dualComplexFunctor F₂ F₂ (.down ℤ) ⋙ homologyFunctor _ _ (k : ℤ)
  let G := ordinaryFunctor F₂ F₂
  let r := P202Specs.RelativeSingularChains.relativeMap G f
  let m := G.map f.map
  have h : H.map r.op ≫ H.map (projection G P).op =
      H.map (projection G Q).op ≫ H.map m.op := by
    rw [← H.map_comp, ← H.map_comp, ← op_comp, ← op_comp]
    exact congrArg (fun (u : G.obj P.space ⟶ P202Specs.RelativeSingularChains.ordinary F₂ F₂ Q)
      => H.map u.op) (projection_map G f)
  exact congrArg (fun (u : HCR F₂ Q k ⟶ HC F₂ P.space k) => u a) h

private def pointPairMap {X Y : BasedSpace.{0}} (f : BasedMap X Y) :
    MOClasses.Specs.pointPair X ⟶ MOClasses.Specs.pointPair Y :=
  ⟨basedTopMap f, fun _ hp => (congrArg f hp).trans f.point_eq⟩

private theorem quotientPairPoint {X Y : BasedSpace.{0}} (z : (quotientPair (wedgePair X Y)).sub) :
    z.val = quotientProjection (wedgePair X Y) (X.point, Y.point) := by
  have h := P202.GoodPairQuotient.quotient_subspace_singleton (wedgePair X Y)
    ⟨(X.point, Y.point), Or.inl rfl⟩
  exact (Set.ext_iff.mp h _).mp z.property


private theorem rel_comp {P Q S : Pair.{0}} (f : P ⟶ Q) (g : Q ⟶ S)
    (k : ℤ) (z : HCR F₂ S k) :
    (RH k).map (f ≫ g).op z = (RH k).map f.op ((RH k).map g.op z) := by
  rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply]

private theorem abs_comp {X Y Z : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (k : ℤ) (z : HC F₂ Z k) :
    (CH k).map (f ≫ g).op z = (CH k).map f.op ((CH k).map g.op z) := by
  rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply]

private theorem abs_id (X : TopCat.{0}) (k : ℤ) (x : HC F₂ X k) :
    (CH k).map (𝟙 X).op x = x := by
  exact congrArg (fun (g : HC F₂ X k ⟶ HC F₂ X k) => g x) ((CH k).map_id (op X))

private abbrev cartesianClass (n m N L : ℕ) (k : ℕ)
    (z : HCR F₂ (pointPair (StagePair n m N L)) k) :=
  pairForget (wedgePair (T n N) (T m L)) k
    ((RH k).map (smashQuotientPair (T n N) (T m L)).op z)

set_option maxHeartbeats 1600000 in
private theorem cross_of_pointPair (hbij : ConeProduct.Expected.pointReduction_bijective)
    (e : ExteriorProducts) (n m N L p q : ℕ)
    (a : HCR F₂ (pointPair (T n N)) p) (b : HCR F₂ (pointPair (T m L)) q)
    (z : HCR F₂ (pointPair (StagePair n m N L)) (p + q : ℕ))
    (hz : pointPairToReduced (StagePair n m N L) (↑(p+q) : ℤ) z =
      e.cross n m N L p q (pointPairToReduced (T n N) p a) (pointPairToReduced (T m L) q b)) :
    cartesianClass n m N L (p + q) z =
      cohomologyCross F₂ (T n N).space (T m L).space p q
        (pairForget (pointPair (T n N)) p a) (pairForget (pointPair (T m L)) q b) := by
  let X := T n N
  let Y := T m L
  let Z := StagePair n m N L
  let P := wedgePair X Y
  let Q := quotientPair P
  let u := @TopCat.isoOfHomeo Q.space Z.space (e.smashComparison n m N L)
  let j : Q ⟶ pointPair Z := ⟨u.hom, by
    intro x hx
    have h := quotientPairPoint (X := X) (Y := Y) ⟨x, hx⟩
    change x = _ at h
    change u.hom x = Z.point
    rw [h]
    exact e.onPairs n m N L (X.point,Y.point)⟩
  have hj : quotientPairMap P ≫ j = smashQuotientPair X Y := by
    apply P202Specs.RelativeSingularChains.PairMap.ext
    apply TopCat.hom_ext
    exact ContinuousMap.ext (e.onPairs n m N L)
  obtain ⟨y, hy, hf⟩ := e.normalized n m N L p q a b
  have he : (RH ((p+q : ℕ) : ℤ)).map j.op z = y := by
    -- Reduction on the quotient is injective since its distinguished subspace is a point.
    let v : pointPair Z ⟶ Q := ⟨u.inv, by
      intro x hx
      change x = Z.point at hx
      subst x
      refine ⟨(X.point,Y.point), Or.inl rfl, ?_⟩
      change _ = u.inv Z.point
      rw [← show u.hom (quotientProjection P (X.point,Y.point)) = Z.point from
        e.onPairs n m N L (X.point,Y.point)]
      exact ((e.smashComparison n m N L).symm_apply_apply _).symm⟩
    have hvj : v ≫ j = 𝟙 _ := by
      apply P202Specs.RelativeSingularChains.PairMap.ext
      exact u.inv_hom_id
    have hjv : j ≫ v = 𝟙 _ := by
      apply P202Specs.RelativeSingularChains.PairMap.ext
      exact u.hom_inv_id
    have hinj : Function.Injective ((RH ((p+q : ℕ) : ℤ)).map v.op) := by
      intro x y h
      have eq := congrArg ((RH ((p+q : ℕ) : ℤ)).map j.op) h
      rw [← rel_comp, ← rel_comp, hjv] at eq
      have hid := (RH (↑(p+q) : ℤ)).map_id (op Q)
      change (RH (↑(p+q) : ℤ)).map (𝟙 (op Q)) x =
        (RH (↑(p+q) : ℤ)).map (𝟙 (op Q)) y at eq
      rw [hid] at eq
      exact eq
    apply hinj
    apply (hbij Z (↑(p+q) : ℤ)).injective
    change reduceRelative _ _ ((RH ((p+q : ℕ) : ℤ)).map v.op _) = _
    let k : ℤ := ↑(p+q : ℕ)
    let G := reducedCohomologyFunctor F₂ k
    have hL : (RH k).map v.op ((RH k).map j.op z) = z := by
      rw [← rel_comp, hvj]
      exact congrArg (fun (g : HCR F₂ (pointPair Z) k ⟶ HCR F₂ (pointPair Z) k) => g z)
        ((RH k).map_id (op (pointPair Z)))
    have hR := (reduction_natural v (p+q) y).symm
    change reduceRelative (pointPair Z) k ((RH k).map v.op y) =
      G.map u.inv.op (reduceRelative Q k y) at hR
    change G.map u.hom.op _ = reduceRelative Q k y at hy
    have hG : G.map u.hom.op ≫ G.map u.inv.op = 𝟙 _ := by
      rw [← G.map_comp, ← op_comp, u.inv_hom_id, op_id, G.map_id]
    change reduceRelative (pointPair Z) k ((RH k).map v.op ((RH k).map j.op z)) =
      reduceRelative (pointPair Z) k ((RH k).map v.op y)
    rw [hL, hR, ← hy, ← hz]
    exact (congrArg (fun (g : Reduced Z k ⟶ Reduced Z k) =>
      g (pointPairToReduced Z k z)) hG).symm
  change pairForget P _ ((RH ((p+q : ℕ) : ℤ)).map (smashQuotientPair X Y).op z) = _
  rw [← hj, rel_comp, he]
  exact hf


private theorem degreeCast_pullback {X Y : BasedSpace.{0}} (f : BasedMap X Y)
    {i j : ℤ} (h : i = j) (x : Reduced Y i) :
    degreeCast X h (pullback F₂ i f x) = pullback F₂ j f (degreeCast Y h x) := by
  cases h
  rfl

private def relDegree (P : Pair.{0}) {i j : ℤ} (h : i = j) (x : HCR F₂ P i) :
    HCR F₂ P j := cast (congrArg (fun k => (HCR F₂ P k : Type)) h) x

private theorem relDegree_map {P Q : Pair.{0}} (f : P ⟶ Q) {i j : ℤ} (h : i = j)
    (x : HCR F₂ Q i) :
    relDegree P h ((RH i).map f.op x) = (RH j).map f.op (relDegree Q h x) := by
  cases h
  rfl

private theorem relDegree_reduce (X : BasedSpace.{0}) {i j : ℤ} (h : i = j)
    (x : HCR F₂ (pointPair X) i) :
    pointPairToReduced X j (relDegree (pointPair X) h x) =
      degreeCast X h (pointPairToReduced X i x) := by
  cases h
  rfl

private theorem relDegree_cancel (P : Pair.{0}) {i j : ℤ} (h : i = j)
    (x : HCR F₂ P i) : relDegree P h.symm (relDegree P h x) = x := by
  cases h
  rfl

private abbrev C := ordinaryCochains F₂ F₂
private abbrev CF := ordinaryCochainFunctor F₂ F₂

private abbrev pullCycle {X Y : TopCat.{0}} (f : X ⟶ Y) (q : ℕ)
    (b : (C Y).cycles (q : ℤ)) := cyclesMap (CF.map f.op) (q : ℤ) b

private theorem pullCycle_comp {X Y Z : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (q : ℕ) (b : (C Z).cycles (q : ℤ)) :
    pullCycle (f ≫ g) q b = pullCycle f q (pullCycle g q b) := by
  unfold pullCycle
  rw [op_comp, Functor.map_comp, cyclesMap_comp, ConcreteCategory.comp_apply]

private theorem pullCycle_class {X Y : TopCat.{0}} (f : X ⟶ Y) (q : ℕ)
    (b : (C Y).cycles (q : ℤ)) :
    (C X).homologyπ (q : ℤ) (pullCycle f q b) =
      (CH q).map f.op ((C Y).homologyπ (q : ℤ) b) :=
  congrArg (fun g => g b) (homologyπ_naturality (CF.map f.op) (q : ℤ)).symm

private theorem boundary_natural {P Q : Pair.{0}} (f : P ⟶ Q) (k : ℤ)
    (a : HC F₂ Q.sub k) :
    (RH (k+1)).map f.op (pairBoundary Q k a) =
      pairBoundary P k ((CH k).map f.restrict.op a) := by
  have h := (P202.ChainLES.naturality
    (P202Specs.CohomologyPairs.cochainSequenceMap F₂ F₂ f)
    (P202.CohomologyPairs.short_exact F₂ F₂ Q)
    (P202.CohomologyPairs.short_exact F₂ F₂ P)).2.2 k (k+1) (by simp)
  exact congrArg (fun g : HC F₂ Q.sub k ⟶ HCR F₂ P (k+1) => g a) h

private theorem mixed_boundary (M : MixedCupProduct.{0}) (P : Pair.{0}) (p q : ℕ)
    (a : HC F₂ P.sub p) (b : (C P.space).cycles (q : ℤ)) :
    relDegree P (show ((p+1+q : ℕ) : ℤ) = ((p+q : ℕ) : ℤ) + 1 by omega)
      (M.product P (p+1) q b (relDegree P (Nat.cast_add p 1).symm
        (pairBoundary P p a))) =
    pairBoundary P (↑(p+q) : ℤ)
      (cup F₂ P.sub p q a ((CH q).map P.inclusion.op ((C P.space).homologyπ (q : ℤ) b))) := by
  have general (i j k l : ℤ) (hi : i = j + 1) (hk : k = l + 1)
      (a : HC F₂ P.sub j) (c : HC F₂ P.sub l)
      (F : HCR F₂ P i → HCR F₂ P k)
      (h : P202Specs.ChainLES.connecting (P202.CohomologyPairs.short_exact F₂ F₂ P)
        l k (by simp [hk]) c =
        F (P202Specs.ChainLES.connecting (P202.CohomologyPairs.short_exact F₂ F₂ P)
          j i (by simp [hi]) a)) :
      relDegree P hk (F (relDegree P hi.symm (pairBoundary P j a))) =
        pairBoundary P l c := by
    subst i
    subst k
    exact h.symm
  exact general _ _ _ _ (Nat.cast_add p 1) (by omega) _ _ _
    (M.connecting_product P p q a b)

private def baseProduct (X : BasedSpace.{0}) [T1Space X] (Y : TopCat.{0}) :
    productSpace X.space Y ≅ (pairTimes (conePair X) Y).sub :=
  TopCat.isoOfHomeo (pairTimesBase X Y)

private theorem product_base_pull (hbase : ConeProduct.Expected.pairTimesBase_apply)
    (X : BasedSpace.{0}) [T1Space X] (Y : TopCat.{0}) (p q : ℕ)
    (a : HC F₂ X.space p) (b : HC F₂ Y q) :
    let P := pairTimes (conePair X) Y
    let π := pairTimesProjection (conePair X) Y
    let B := baseProduct X Y
    let j : (conePair X).sub ⟶ X.space := homeomorphHom (coneBaseHomeomorph X).symm
    let v := P.inclusion ≫ secondProjection (reducedCone X).space Y
    (CH (↑(p+q) : ℤ)).map B.inv.op (cohomologyCross F₂ X.space Y p q a b) =
      cup F₂ P.sub p q ((CH p).map (π.restrict ≫ j).op a) ((CH q).map v.op b) := by
  dsimp only
  let P := pairTimes (conePair X) Y
  let π := pairTimesProjection (conePair X) Y
  let B := baseProduct X Y
  let j : (conePair X).sub ⟶ X.space := homeomorphHom (coneBaseHomeomorph X).symm
  let v := P.inclusion ≫ secondProjection (reducedCone X).space Y
  change (CH (↑(p+q) : ℤ)).map B.inv.op _ = cup F₂ P.sub p q _ _
  have h₁ : B.hom ≫ π.restrict ≫ j = firstProjection X.space Y := by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro x
    change (coneBaseHomeomorph X).symm (π.restrict (pairTimesBase X Y x)) = x.1
    apply (coneBaseHomeomorph X).injective
    rw [Homeomorph.apply_symm_apply]
    apply Subtype.ext
    exact congrArg Prod.fst (hbase X Y x)
  have h₂ : B.hom ≫ v = secondProjection X.space Y := by
    apply TopCat.hom_ext
    exact ContinuousMap.ext (fun x => congrArg Prod.snd (hbase X Y x))
  apply ((CH (↑(p+q) : ℤ)).mapIso B.op).toLinearEquiv.injective
  change (CH (↑(p+q) : ℤ)).map B.hom.op ((CH (↑(p+q) : ℤ)).map B.inv.op _) = _
  rw [← abs_comp, B.hom_inv_id, abs_id]
  symm
  have hn := P202.CupProduct.represented_product_natural F₂ (hCup F₂)
    (P202.CupProduct.hCup_represents F₂) B.hom p q
      ((CH p).map (π.restrict ≫ j).op a) ((CH q).map v.op b)
  refine hn.trans ?_
  change cup F₂ (productSpace X.space Y) p q
    ((CH p).map B.hom.op ((CH p).map (π.restrict ≫ j).op a))
    ((CH q).map B.hom.op ((CH q).map v.op b)) = _
  rw [← abs_comp, ← abs_comp, h₁, h₂]
  rfl


private theorem mixed_on_product_cone (M : MixedCupProduct.{0})
    (hbase : ConeProduct.Expected.pairTimesBase_apply)
    (X Y : BasedSpace.{0}) [T1Space X] (p q : ℕ)
    (a : HCR F₂ (pointPair X) p)
    (sa : HCR F₂ (pointPair (suspension X)) ((p+1 : ℕ) : ℤ))
    (b : (C Y.space).cycles (q : ℤ))
    (hsa : (RH ((p : ℤ)+1)).map (coneCollapsePair X).op
          (relDegree _ (Nat.cast_add p 1) sa) =
        pairBoundary (conePair X) p
          ((CH p).map (homeomorphHom (A := (conePair X).sub) (B := X.space) (coneBaseHomeomorph X).symm).op (pairForget (pointPair X) p a))) :
    let P := pairTimes (conePair X) Y.space
    let Q := pairTimes (pointPair (suspension X)) Y.space
    let κ : P ⟶ Q := pairTimesMap (coneCollapsePair X) (𝟙 Y.space)
    let π := pairTimesProjection (pointPair (suspension X)) Y.space
    let bQ := pullCycle (secondProjection (suspension X).space Y.space) q b
    relDegree P (show ((p+1+q : ℕ) : ℤ) = ((p+q : ℕ) : ℤ) + 1 by omega)
      ((RH (↑(p+1+q : ℕ) : ℤ)).map κ.op
        (M.product Q (p+1) q bQ ((RH (↑(p+1 : ℕ) : ℤ)).map π.op sa))) =
    pairBoundary P (↑(p+q) : ℤ)
      ((CH (↑(p+q) : ℤ)).map (baseProduct X Y.space).inv.op
        (cohomologyCross F₂ X.space Y.space p q (pairForget (pointPair X) p a)
          ((C Y.space).homologyπ (q : ℤ) b))) := by
  dsimp only
  let P := pairTimes (conePair X) Y.space
  let Q := pairTimes (pointPair (suspension X)) Y.space
  let κ : P ⟶ Q := pairTimesMap (coneCollapsePair X) (𝟙 Y.space)
  let π := pairTimesProjection (pointPair (suspension X)) Y.space
  let πC := pairTimesProjection (conePair X) Y.space
  let v := secondProjection (suspension X).space Y.space
  let w := secondProjection (reducedCone X).space Y.space
  let j : (conePair X).sub ⟶ X.space := homeomorphHom (coneBaseHomeomorph X).symm
  let aC := (CH p).map (πC.restrict ≫ j).op (pairForget (pointPair X) p a)
  let h : ((p+1 : ℕ) : ℤ) = (p : ℤ) + 1 := Nat.cast_add p 1
  have hπ : κ ≫ π = πC ≫ coneCollapsePair X := by
    apply P202Specs.RelativeSingularChains.PairMap.ext
    rfl
  have hs : (RH (↑(p+1 : ℕ) : ℤ)).map κ.op ((RH (↑(p+1 : ℕ) : ℤ)).map π.op sa) =
      relDegree P h.symm (pairBoundary P p aC) := by
    rw [← rel_comp, hπ, rel_comp]
    apply_fun relDegree P h using (Function.LeftInverse.injective (relDegree_cancel P h))
    rw [relDegree_cancel, relDegree_map, relDegree_map, hsa, boundary_natural]
    exact congrArg (pairBoundary P p) (abs_comp πC.restrict j p (pairForget (pointPair X) p a)).symm
  have hb : pullCycle κ.map q (pullCycle v q b) = pullCycle w q b := by
    exact (pullCycle_comp κ.map v q b).symm
  change relDegree P _ ((RH (↑(p+1+q : ℕ) : ℤ)).map κ.op
    (M.product Q (p+1) q (pullCycle v q b) ((RH (↑(p+1 : ℕ) : ℤ)).map π.op sa))) = _
  rw [show (RH (↑(p+1+q : ℕ) : ℤ)).map κ.op
      (M.product Q (p+1) q (pullCycle v q b) ((RH (↑(p+1 : ℕ) : ℤ)).map π.op sa)) =
      M.product P (p+1) q (pullCycle κ.map q (pullCycle v q b))
        ((RH (↑(p+1 : ℕ) : ℤ)).map κ.op ((RH (↑(p+1 : ℕ) : ℤ)).map π.op sa)) from
      M.natural κ (p+1) q _ _]
  rw [hb, hs]
  refine (mixed_boundary M P p q aC (pullCycle w q b)).trans ?_
  apply congrArg (pairBoundary P (↑(p+q) : ℤ))
  have hb' := pullCycle_class w q b
  erw [hb', ← abs_comp]
  exact (product_base_pull hbase X Y.space p q (pairForget (pointPair X) p a)
    ((C Y.space).homologyπ (q : ℤ) b)).symm

private def stabilizedProductPair (n m N L : ℕ) (strMap : BasedMap (suspension (T n N))
    (T (n+1) (1+N))) :
    pairTimes (pointPair (suspension (T n N))) (T m L).space ⟶
      pointPair (StagePair (n+1) m (1+N) L) :=
  let g := productTopMap (basedTopMap strMap) (𝟙 (T m L).space)
  ⟨g ≫ (smashQuotientPair (T (n+1) (1+N)) (T m L)).map, fun _ hx =>
    smash_eq_point_of_axis (Or.inl ((congrArg strMap hx).trans strMap.point_eq))⟩

private theorem cone_stabilized_square {W : StableModel} (r : Restrictions W)
    (hcone : ConeProduct.Expected.coneTimesToSmash_apply) (n m N L : ℕ)
    (f : BasedMap (suspension (StagePair n m N L)) (StagePair (n+1) m (1+N) L))
    (hf : ∀ t x y, f (suspMk _ t (smashClass x y)) =
      smashClass (r.structureMap n N (suspMk _ t x)) y) :
    coneTimesCollapse (T n N) (T m L) ≫ pointPairMap f =
      pairTimesMap (coneCollapsePair (T n N)) (𝟙 (T m L).space) ≫
        stabilizedProductPair n m N L (r.structureMap n N) := by
  apply P202Specs.RelativeSingularChains.PairMap.ext
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  rintro ⟨c,y⟩
  refine Quotient.inductionOn c ?_
  rintro ⟨t,x⟩
  change f (toSuspension _ ((coneTimesToSmash (T n N) (T m L)).map
      (coneMk (T n N) (t,x),y))) = _
  rw [hcone]
  exact hf t x y

set_option maxHeartbeats 1800000 in
private theorem mixed_of_stabilized_pullback (M : MixedCupProduct.{0})
    (hforget : ConeProduct.Expected.suspensionTimes_forget_injective)
    (n m N L p q : ℕ) (strMap : BasedMap (suspension (T n N)) (T (n+1) (1+N)))
    (a' : HCR F₂ (pointPair (T (n+1) (1+N))) (↑(p+1 : ℕ) : ℤ))
    (b : HCR F₂ (pointPair (T m L)) q)
    (bC : (C (T m L).space).cycles (q : ℤ))
    (hbC : (C (T m L).space).homologyπ (q : ℤ) bC = pairForget (pointPair (T m L)) q b)
    (z' : HCR F₂ (pointPair (StagePair (n+1) m (1+N) L)) (↑(p+1+q : ℕ) : ℤ))
    (hz' : cartesianClass (n+1) m (1+N) L (p+1+q) z' =
      cohomologyCross F₂ (T (n+1) (1+N)).space (T m L).space (p+1) q
        (pairForget (pointPair (T (n+1) (1+N))) (↑(p+1 : ℕ) : ℤ) a')
        (pairForget (pointPair (T m L)) q b)) :
    let U := pointPair (suspension (T n N))
    let Q := pairTimes U (T m L).space
    let π := pairTimesProjection U (T m L).space
    let v := secondProjection U.space (T m L).space
    (RH (↑(p+1+q : ℕ) : ℤ)).map (stabilizedProductPair n m N L strMap).op z' =
      M.product Q (p+1) q (pullCycle v q bC)
        ((RH (↑(p+1 : ℕ) : ℤ)).map (π ≫ pointPairMap strMap).op a') := by
  dsimp only
  let X := T n N
  let Y := T m L
  let X' := T (n+1) (1+N)
  let Z' := StagePair (n+1) m (1+N) L
  let U := pointPair (suspension X)
  let Q := pairTimes U Y.space
  let π := pairTimesProjection U Y.space
  let v : Q.space ⟶ Y.space := secondProjection U.space Y.space
  let w := productTopMap (basedTopMap strMap) (𝟙 Y.space)
  let j := smashQuotientPair X' Y
  let g := stabilizedProductPair n m N L strMap
  let k : ℤ := ↑(p+1+q : ℕ)
  let l : ℤ := ↑(p+1 : ℕ)
  let A' := pairForget (pointPair X') l a'
  let B := pairForget (pointPair Y) q b
  let h := (RH l).map (π ≫ pointPairMap strMap).op a'
  apply hforget X Y k
  change pairForget Q k ((RH k).map g.op z') =
    pairForget Q k (M.product Q (p+1) q (pullCycle v q bC) h)
  have hn := forget_natural g (p+1+q) z'
  change pairForget Q k ((RH k).map g.op z') =
    (CH k).map (w ≫ j.map).op (pairForget (pointPair Z') k z') at hn
  have hC : (CH k).map j.map.op (pairForget (pointPair Z') k z') =
      cohomologyCross F₂ X'.space Y.space (p+1) q A' B :=
    (forget_natural j (p+1+q) z').symm.trans hz'
  have hL := hn.trans (abs_comp w j.map k (pairForget (pointPair Z') k z'))
  have hpull := absoluteCross_natural (basedTopMap strMap) (𝟙 Y.space) (p+1) q A' B
  change (CH k).map w.op (cohomologyCross F₂ X'.space Y.space (p+1) q A' B) =
    cohomologyCross F₂ U.space Y.space (p+1) q ((CH l).map (basedTopMap strMap).op A')
      ((CH q).map (𝟙 Y.space).op B) at hpull
  have hL' := hL.trans ((congrArg ((CH k).map w.op) hC).trans
    (hpull.trans (congrArg (cohomologyCross F₂ U.space Y.space (p+1) q
      ((CH l).map (basedTopMap strMap).op A')) (abs_id Y.space q B))))
  have hR := M.forget_product Q (p+1) q h (pullCycle v q bC)
  have hα := forget_natural (π ≫ pointPairMap strMap) (p+1) a'
  change pairForget Q l h = (CH l).map (firstProjection U.space Y.space ≫ basedTopMap strMap).op A' at hα
  have hβ := (pullCycle_class v q bC).trans (congrArg ((CH q).map v.op) hbC)
  change pairForget Q k (M.product Q (p+1) q (pullCycle v q bC) h) =
    cup F₂ Q.space (p+1) q (pairForget Q l h) ((C Q.space).homologyπ (q : ℤ) (pullCycle v q bC)) at hR
  have hα' := hα.trans (abs_comp (firstProjection U.space Y.space) (basedTopMap strMap) l A')
  have hprod := congrArg₂ (fun a b => cup F₂ Q.space (p+1) q a b) hα' hβ
  exact hL'.trans (hR.trans hprod).symm

set_option maxHeartbeats 1800000 in
theorem finiteCrossSuspensionLeft_conditional
    (hcone : ConeProduct.Expected.coneTimesToSmash_apply)
    (htimes : ConeProduct.Expected.coneTimesBoundary)
    (hnormal : ConeProduct.Expected.normalizedConeBoundary)
    (hbase : ConeProduct.Expected.pairTimesBase_apply)
    (hdetect : ConeProduct.Expected.coneTimes_detects)
    (hbij : ConeProduct.Expected.pointReduction_bijective)
    (hnat : ConeProduct.Expected.pointReduction_natural)
    (hforget : ConeProduct.Expected.suspensionTimes_forget_injective)
    (hmixed : mixedCupProduct_exists_type.{0}) : FiniteCrossSuspension.finiteCrossSuspensionLeft := by
  intro W r e n m N L f hf p q s t hs ht a b a' hsa
  let X := T n N
  let Y := T m L
  let X' := T (n+1) (1+N)
  let Z := StagePair n m N L
  let Z' := StagePair (n+1) m (1+N) L
  let strMap := r.structureMap n N
  let P := pairTimes (conePair X) Y.space
  let Q := pairTimes (pointPair (suspension X)) Y.space
  let π := pairTimesProjection (pointPair (suspension X)) Y.space
  let κ : P ⟶ Q := pairTimesMap (coneCollapsePair X) (𝟙 _)
  let g := stabilizedProductPair n m N L strMap
  let d := coneTimesCollapse X Y
  let i : ℤ := (↑(p+q) : ℤ) + 1
  let J : ℤ := ↑(p+1+q : ℕ)
  let h : J = i := by dsimp [J,i]; omega
  let h₁ : ((p+1 : ℕ) : ℤ) = (p : ℤ)+1 := Nat.cast_add p 1
  obtain ⟨M⟩ := hmixed
  obtain ⟨A₀, hA₀⟩ := (hbij X p).surjective a
  obtain ⟨B, hB⟩ := (hbij Y q).surjective b
  obtain ⟨A', hA'⟩ := (hbij X' (↑(p+1 : ℕ) : ℤ)).surjective a'
  obtain ⟨z, hz⟩ := (hbij Z (↑(p+q) : ℤ)).surjective (e.cross n m N L p q a b)
  obtain ⟨sz, hsz⟩ := (hbij (suspension Z) i).surjective (t (e.cross n m N L p q a b))
  obtain ⟨z', hz'⟩ := (hbij Z' J).surjective (e.cross (n+1) m (1+N) L (p+1) q a' b)
  have hepi : Function.Surjective ((C Y.space).homologyπ (q : ℤ)) :=
    (ModuleCat.epi_iff_surjective _).mp inferInstance
  obtain ⟨bC, hbC⟩ := hepi (pairForget (pointPair Y) q B)
  let sa := (RH (↑(p+1 : ℕ) : ℤ)).map (pointPairMap strMap).op A'
  have hsa₀ : pointPairToReduced (suspension X) ((p : ℤ)+1)
      (relDegree _ h₁ sa) = s (pointPairToReduced X p A₀) := by
    rw [relDegree_reduce, hA₀, hsa]
    have hs' := hnat (pointPairMap strMap) (↑(p+1 : ℕ) : ℤ) A'
    change pullback F₂ _ strMap (pointPairToReduced X' (↑(p+1 : ℕ) : ℤ) A') =
      pointPairToReduced (suspension X) (↑(p+1 : ℕ) : ℤ) sa at hs'
    rw [← hs', hA', degreeCast_pullback]
    rfl
  have hfirst := hnormal W X p s hs A₀ (relDegree _ h₁ sa) hsa₀
  have hzcart := cross_of_pointPair hbij e n m N L p q A₀ B z (by
    rw [hA₀, hB]; exact hz)
  have hz'cart := cross_of_pointPair hbij e (n+1) m (1+N) L (p+1) q A' B z' (by
    rw [hA', hB]; exact hz')
  have hmix := mixed_of_stabilized_pullback M hforget n m N L p q strMap A' B bC hbC z' hz'cart
  change (RH J).map g.op z' = M.product Q (p+1) q _
    ((RH (↑(p+1 : ℕ) : ℤ)).map (π ≫ pointPairMap strMap).op A') at hmix
  erw [rel_comp π (pointPairMap strMap) (↑(p+1 : ℕ) : ℤ) A'] at hmix
  have hleft := htimes n m N L W (↑(p+q) : ℤ) t ht z sz (by
    change pointPairToReduced (suspension Z) i sz = t (pointPairToReduced Z (↑(p+q) : ℤ) z)
    rw [hz, hsz])
  have hright := mixed_on_product_cone M hbase X Y p q A₀ sa bC hfirst
  have hrel : sz = (RH i).map (pointPairMap f).op (relDegree _ h z') := by
    apply hdetect n m N L W (p+q) t ht
    change (RH i).map d.op sz = (RH i).map d.op ((RH i).map (pointPairMap f).op (relDegree _ h z'))
    have hcom := rel_comp d (pointPairMap f) i (relDegree (pointPair Z') h z')
    have hsq := cone_stabilized_square r hcone n m N L f hf
    have hcomp' := (congrArg (fun (u : P ⟶ pointPair Z') =>
      (RH i).map u.op (relDegree (pointPair Z') h z')) hsq)
    have hpull := (hcom.symm.trans hcomp').trans (relDegree_map (κ ≫ g) h z').symm
    have hmul := (rel_comp κ g J z').trans (congrArg ((RH J).map κ.op) hmix)
    have hright' := hpull.trans ((congrArg (relDegree P h) hmul).trans hright)
    have hzc : (CH (↑(p+q) : ℤ)).map (smashQuotientPair X Y).map.op
        (pairForget (pointPair Z) (↑(p+q) : ℤ) z) = cartesianClass n m N L (p+q) z :=
      (forget_natural (smashQuotientPair X Y) (p+q) z).symm
    let k : ℤ := ↑(p+q : ℕ)
    let inv := (baseProduct X Y.space).inv
    let pr := (smashQuotientPair X Y).map
    have hb : (CH k).map (inv ≫ pr).op (pairForget (pointPair Z) k z) =
        (CH k).map inv.op (cohomologyCross F₂ X.space Y.space p q
          (pairForget (pointPair X) p A₀) ((C Y.space).homologyπ (q : ℤ) bC)) := by
      refine (abs_comp inv pr k _).trans (congrArg ((CH k).map inv.op) (hzc.trans ?_))
      exact hzcart.trans (congrArg (cohomologyCross F₂ X.space Y.space p q
        (pairForget (pointPair X) p A₀)) hbC.symm)
    exact hleft.trans ((congrArg (pairBoundary P k) hb).trans hright'.symm)
  change t (e.cross n m N L p q a b) =
    pullback F₂ i f (degreeCast Z' h (e.cross (n+1) m (1+N) L (p+1) q a' b))
  rw [← hsz, hrel]
  exact (hnat (pointPairMap f) i (relDegree (pointPair Z') h z')).symm.trans
    (congrArg (pullback F₂ i f) ((relDegree_reduce Z' h z').trans (congrArg (degreeCast Z' h) hz')))

private def swapSmash (X Y : BasedSpace.{0}) [CompactSpace X] [CompactSpace Y]
    [T2Space X] [T2Space Y] : BasedMap (smash X Y) (smash Y X) := by
  let f (p : X × Y) : smash Y X := smashClass p.2 p.1
  refine ⟨⟨Quot.lift f (fun a b h =>
    (smash_eq_point_of_axis h.1.symm).trans (smash_eq_point_of_axis h.2.symm).symm), ?_⟩, rfl⟩
  apply (smashProjection_quotient X Y).continuous_iff.2
  exact (smashProjection_quotient Y X).continuous.comp continuous_swap

private theorem koszulSign_modTwo {V : Type} [AddCommGroup V] [Module F₂ V] (d : ℕ) (v : V) :
    (-1 : ℤ)^d • v = v := by
  have h : (-1 : F₂) = 1 := by decide
  rw [← Int.cast_smul_eq_zsmul F₂, Int.cast_pow, Int.cast_neg, Int.cast_one, h, one_pow, one_smul]

private def flipProduct (X Y : TopCat.{0}) : productSpace X Y ⟶ productSpace Y X :=
  TopCat.ofHom ⟨Prod.swap, continuous_swap⟩

/-- The coordinate transposition on ordinary cross products with the Koszul
sign evaluated in the specified coefficient field. -/
private theorem absoluteCross_flip (X Y : TopCat.{0}) (p q : ℕ)
    (a : HC F₂ X p) (b : HC F₂ Y q) :
    GradedMonoid.mk (A := fun k : ℕ => HC F₂ (productSpace X Y) k) (q + p) ((cohomologyFunctor F₂ (↑(q + p) : ℤ)).map (flipProduct X Y).op
      (cohomologyCross F₂ Y X q p b a)) =
      GradedMonoid.mk (A := fun k : ℕ => HC F₂ (productSpace X Y) k) (p + q) (cohomologyCross F₂ X Y p q a b) := by
  let F := cohomologyFunctor F₂ (p : ℤ)
  let G := cohomologyFunctor F₂ (q : ℤ)
  have hq : (flipProduct X Y) ≫ firstProjection Y X = secondProjection X Y := rfl
  have hp : (flipProduct X Y) ≫ secondProjection Y X = firstProjection X Y := rfl
  have hm₁ : G.map (firstProjection Y X).op ≫ G.map (flipProduct X Y).op =
      G.map (secondProjection X Y).op := by rw [← G.map_comp, ← op_comp, hq]
  have hm₂ : F.map (secondProjection Y X).op ≫ F.map (flipProduct X Y).op =
      F.map (firstProjection X Y).op := by rw [← F.map_comp, ← op_comp, hp]
  have h₁ := congrArg (fun (u : HC F₂ Y q ⟶ HC F₂ (productSpace X Y) q) => u b) hm₁
  have h₂ := congrArg (fun (u : HC F₂ X p ⟶ HC F₂ (productSpace X Y) p) => u a) hm₂
  have h := (P202.CupProduct.represented_product_natural F₂ (hCup F₂)
    (P202.CupProduct.hCup_represents F₂) (flipProduct X Y) q p _ _).trans
      (congrArg₂ (fun x y => hCup F₂ (productSpace X Y) q p x y) h₁ h₂)
  rw [show (cohomologyFunctor F₂ (↑(q + p) : ℤ)).map (flipProduct X Y).op
      (cohomologyCross F₂ Y X q p b a) =
    hCup F₂ (productSpace X Y) q p (hPullback F₂ (secondProjection X Y) q b)
      (hPullback F₂ (firstProjection X Y) p a) from h]
  have hc := ((P202.CupProduct.naturalCupRing F₂ P202.EilenbergZilber.equivalence).ring
    (productSpace X Y)).graded_commutative q p
      (hPullback F₂ (secondProjection X Y) q b) (hPullback F₂ (firstProjection X Y) p a)
  rw [koszulSign_modTwo] at hc
  exact hc

private theorem normalizedSuspension_natural (W : StableModel) {X Y : BasedSpace.{0}} (k : ℤ)
    (f : BasedMap X Y)
    {a : Reduced X k ≃ₗ[F₂] Reduced (suspension X) (k + 1)}
    {b : Reduced Y k ≃ₗ[F₂] Reduced (suspension Y) (k + 1)}
    (ha : IsSuspension W X k a) (hb : IsSuspension W Y k b) (x : Reduced Y k) :
    a (pullback F₂ k f x) = pullback F₂ (k + 1) (suspMap f) (b x) := by
  obtain ⟨C, hC, hA⟩ := ha
  obtain ⟨D, hD, hB⟩ := hb
  subst X
  subst Y
  have h₁ (y : Reduced C.toBasedSpace k) := hA y
  have h₂ := hB x
  change a (pullback F₂ k f x) = _
  rw [show a (pullback F₂ k f x) = (W.D.suspensionIso C k).hom (pullback F₂ k f x) from h₁ _]
  rw [show b x = (W.D.suspensionIso D k).hom x from h₂]
  exact congrArg (fun g => g x) (W.D.natural (X := C) (Y := D) f k)


private theorem suspMap_comp {X Y Z : BasedSpace.{0}} (g : BasedMap Y Z) (f : BasedMap X Y) :
    suspMap (g.comp f) = (suspMap g).comp (suspMap f) :=
  BasedMap.ext fun x => Quot.inductionOn x fun _ => rfl

private theorem pullback_comp_apply {X Y Z : BasedSpace.{0}} (f : BasedMap X Y) (g : BasedMap Y Z)
    (k : ℤ) (u : Reduced Z k) :
    pullback F₂ k (g.comp f) u = pullback F₂ k f (pullback F₂ k g u) :=
  by
    let F := reducedCohomologyFunctor F₂ k
    exact congrArg (fun (v : Reduced Z k ⟶ Reduced X k) => v u)
      (F.map_comp (basedTopMap g).op (basedTopMap f).op)


private def degreeCastEquiv (X : BasedSpace.{0}) {a b : ℤ} (h : a = b) :
    Reduced X a ≃ₗ[F₂] Reduced X b :=
  (eqToIso (congrArg (Reduced X) h)).toLinearEquiv

private theorem suspensionTransport {W : StableModel} {X : BasedSpace.{0}} {a b : ℤ}
    (h : a = b) (s : Reduced X a ≃ₗ[F₂] Reduced (suspension X) (a + 1))
    (hs : IsSuspension W X a s) :
    IsSuspension W X b
      (((degreeCastEquiv X h.symm).trans s).trans
        (degreeCastEquiv (suspension X) (congrArg (· + 1) h))) := by
  cases h
  exact hs

private theorem swapSmash_involutive (X Y : BasedSpace.{0})
    [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y] :
    (swapSmash Y X).comp (swapSmash X Y) = BasedMap.id (smash X Y) :=
  BasedMap.ext fun z => Quot.inductionOn z (fun _ => rfl)

private def swapSmashHomeomorph (X Y : BasedSpace.{0})
    [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y] :
    smash X Y ≃ₜ smash Y X where
  toFun := swapSmash X Y
  invFun := swapSmash Y X
  left_inv z := Quot.inductionOn z (fun _ => rfl)
  right_inv z := Quot.inductionOn z (fun _ => rfl)
  continuous_toFun := (swapSmash X Y).hom.continuous
  continuous_invFun := (swapSmash Y X).hom.continuous

private def transportBasedCW (D : BasedCW.{0}) (Y : BasedSpace.{0})
    (e : D.toBasedSpace ≃ₜ Y) (he : e D.point = Y.point) : BasedCW.{0} := by
  let X := D.toBasedSpace
  letI := D.cells
  letI := D.hausdorff
  let K := (univ : Set X)
  let φ (n : ℕ) (i : Topology.CWComplex.cell K n) := Topology.CWComplex.map n i
  let J : Topology.CWComplex (univ : Set Y) :=
    { cell := Topology.CWComplex.cell K
      map := fun n i => (φ n i).transEquiv e.toEquiv
      source_eq := Topology.CWComplex.source_eq
      continuousOn := fun n i => e.continuous.comp_continuousOn (Topology.CWComplex.continuousOn n i)
      continuousOn_symm := fun n i => (Topology.CWComplex.continuousOn_symm n i).comp
        e.symm.continuous.continuousOn (fun _ hy => hy)
      pairwiseDisjoint' := by
        intro a ha b hb hab
        change Disjoint ((e ∘ φ a.1 a.2) '' Metric.ball 0 1)
          ((e ∘ φ b.1 b.2) '' Metric.ball 0 1)
        have hd := (Topology.CWComplex.pairwiseDisjoint' (C := K) ha hb hab).image
          (u := univ) e.injective.injOn (subset_univ _) (subset_univ _)
        simpa only [Set.image_image, Function.comp_def] using hd
      mapsTo' := by
        intro n i
        obtain ⟨cells, hI⟩ := Topology.CWComplex.mapsTo' (C := K) n i
        refine ⟨cells, fun x hx => ?_⟩
        have h := hI hx
        simp only [mem_iUnion] at h ⊢
        obtain ⟨m, hm, j, hj, z, hz, hzx⟩ := h
        exact ⟨m, hm, j, hj, z, hz, congrArg e hzx⟩
      closed' := by
        intro S _ hS
        apply e.isClosed_preimage.mp
        apply Topology.CWComplex.closed' (C := K) (e ⁻¹' S) (subset_univ _)
        intro n i
        have hc := (hS n i).preimage e.continuous
        convert hc using 1
        rw [preimage_inter]
        congr 1
        change _ = e ⁻¹' ((e ∘ φ n i) '' Metric.closedBall 0 1)
        have him := Set.image_image (f := ⇑(φ n i)) (g := ⇑e)
          (s := Metric.closedBall 0 1)
        exact (e.injective.preimage_image _).symm.trans
          (congrArg (fun S : Set Y => e ⁻¹' S) him)
      union' := by
        apply Set.eq_univ_of_forall
        intro y
        have h : e.symm y ∈ ⋃ (n : ℕ) (i : Topology.CWComplex.cell K n),
            φ n i '' Metric.closedBall 0 1 := by
          rw [Topology.CWComplex.union']; trivial
        simp only [mem_iUnion, mem_image] at h ⊢
        obtain ⟨n, i, x, hx, heq⟩ := h
        exact ⟨n, i, x, hx, (congrArg e heq).trans (e.apply_symm_apply y)⟩ }
  refine ⟨Y, e.symm.isEmbedding.t2Space, J, ?_⟩
  obtain ⟨i, x, hx, hxp⟩ := D.pointCell
  exact ⟨i, x, hx, (congrArg e hxp).trans he⟩

private theorem pullback_id_apply (X : BasedSpace.{0}) (q : ℤ) (x : Reduced X q) :
    pullback F₂ q (BasedMap.id X) x = x := by
  let F := reducedCohomologyFunctor F₂ q
  exact congrArg (fun (f : Reduced X q ⟶ Reduced X q) => f x) (F.map_id (op X.space))

private theorem pullback_swap_injective (X Y : BasedSpace.{0})
    [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y] (k : ℤ) :
    Function.Injective (pullback F₂ k (suspMap (swapSmash X Y))) := by
  apply Function.LeftInverse.injective (g := pullback F₂ k (suspMap (swapSmash Y X)))
  intro z
  rw [← pullback_comp_apply, ← suspMap_comp, swapSmash_involutive]
  have he : suspMap (BasedMap.id (smash Y X)) = BasedMap.id (suspension (smash Y X)) :=
    BasedMap.ext fun a => Quot.inductionOn a (fun _ => rfl)
  rw [he, pullback_id_apply]

private def flipWedge (X Y : BasedSpace.{0}) : wedgePair X Y ⟶ wedgePair Y X :=
  ⟨flipProduct X.space Y.space, fun _ hp => hp.symm⟩

private theorem absGraded_cast (X : TopCat.{0}) {k l : ℕ}
    {a : HC F₂ X k} {b : HC F₂ X l}
    (h : GradedMonoid.mk (A := fun i : ℕ => HC F₂ X i) k a = GradedMonoid.mk l b)
    (hl : k = l) :
    cast (congrArg (fun i : ℤ => (HC F₂ X i : Type)) (congrArg Nat.cast hl)) a = b := by
  subst l
  exact eq_of_heq (Sigma.mk.inj_iff.mp h).2

private theorem forget_relDegree (P : Pair.{0}) {i j : ℤ} (h : i = j) (x : HCR F₂ P i) :
    pairForget P j (relDegree P h x) =
      cast (congrArg (fun k => (HC F₂ P.space k : Type)) h) (pairForget P i x) := by
  cases h
  rfl

set_option maxHeartbeats 1800000 in
private theorem cross_swap (hbij : ConeProduct.Expected.pointReduction_bijective)
    (hnat : ConeProduct.Expected.pointReduction_natural)
    (hsmd : ConeProduct.Expected.smashPoint_detects)
    (e : ExteriorProducts) (n m N L p q : ℕ) (a : Reduced (T n N) p) (b : Reduced (T m L) q) :
    degreeCast (StagePair n m N L) (congrArg Nat.cast (Nat.add_comm q p))
      (pullback F₂ (↑(q+p) : ℤ) (swapSmash (T n N) (T m L)) (e.cross m n L N q p b a)) =
      e.cross n m N L p q a b := by
  let X := T n N
  let Y := T m L
  let Z := StagePair n m N L
  let Zt := StagePair m n L N
  let h : (↑(q+p) : ℤ) = (↑(p+q) : ℤ) := congrArg Nat.cast (Nat.add_comm q p)
  let u := pointPairMap (swapSmash X Y)
  let v := flipWedge X Y
  let π := smashQuotientPair X Y
  let πt := smashQuotientPair Y X
  obtain ⟨a₀, ha⟩ := (hbij X p).surjective a
  obtain ⟨b₀, hb⟩ := (hbij Y q).surjective b
  obtain ⟨z, hz⟩ := (hbij Z (↑(p+q) : ℤ)).surjective (e.cross n m N L p q a b)
  obtain ⟨zt, hzt⟩ := (hbij Zt (↑(q+p) : ℤ)).surjective (e.cross m n L N q p b a)
  have hzcart := cross_of_pointPair hbij e n m N L p q a₀ b₀ z (by rw [ha, hb]; exact hz)
  have hztcart := cross_of_pointPair hbij e m n L N q p b₀ a₀ zt (by rw [ha, hb]; exact hzt)
  have hv : π ≫ u = v ≫ πt := by
    apply P202Specs.RelativeSingularChains.PairMap.ext
    rfl
  have heq : relDegree (pointPair Z) h ((RH (↑(q+p) : ℤ)).map u.op zt) = z := by
    apply hsmd n m N L (p+q)
    change cartesianClass n m N L (p+q) _ = cartesianClass n m N L (p+q) z
    change pairForget (wedgePair X Y) (↑(p+q) : ℤ)
      ((RH (↑(p+q) : ℤ)).map π.op
        (relDegree (pointPair Z) h ((RH (↑(q+p) : ℤ)).map u.op zt))) = _
    let k : ℤ := ↑(q+p : ℕ)
    let castHC (z : HC F₂ (wedgePair X Y).space k) :
        HC F₂ (wedgePair X Y).space (↑(p+q) : ℤ) :=
      cast (congrArg (fun j => (HC F₂ (wedgePair X Y).space j : Type)) h) z
    let onXY := (RH k).map π.op ((RH k).map u.op zt)
    have hcomp : onXY = (RH k).map v.op ((RH k).map πt.op zt) :=
      (rel_comp π u k zt).symm.trans
        ((congrArg (fun (f : wedgePair X Y ⟶ pointPair Zt) => (RH k).map f.op zt) hv).trans
          (rel_comp v πt k zt))
    have hcart : pairForget (wedgePair X Y) k onXY =
        (CH k).map v.map.op (cartesianClass m n L N (q+p) zt) :=
      (congrArg (pairForget (wedgePair X Y) k) hcomp).trans
        (forget_natural v (q+p) ((RH k).map πt.op zt))
    refine (congrArg (pairForget (wedgePair X Y) (↑(p+q) : ℤ))
      (relDegree_map π h ((RH k).map u.op zt)).symm).trans ?_
    refine (forget_relDegree (wedgePair X Y) h onXY).trans
      ((congrArg castHC hcart).trans ?_)
    change castHC ((CH k).map (flipProduct X.space Y.space).op
      (cartesianClass m n L N (q+p) zt)) = cartesianClass n m N L (p+q) z
    rw [hzcart, hztcart]
    exact absGraded_cast _ (absoluteCross_flip X.space Y.space p q
      (pairForget (pointPair X) p a₀) (pairForget (pointPair Y) q b₀)) (Nat.add_comm q p)
  rw [← hz, ← heq, relDegree_reduce]
  have hn := hnat u (↑(q+p) : ℤ) zt
  change pullback F₂ _ (swapSmash X Y) (pointPairToReduced Zt (↑(q+p) : ℤ) zt) =
    pointPairToReduced Z (↑(q+p) : ℤ) ((RH (↑(q+p) : ℤ)).map u.op zt) at hn
  rw [← hn, hzt]

private def swapSuspensionLeft (n m N L : ℕ)
    (f : BasedMap (suspension (StagePair n m N L)) (StagePair n (m+1) N (1+L))) :
    BasedMap (suspension (StagePair m n L N)) (StagePair (m+1) n (1+L) N) :=
  (swapSmash (T n N) (T (m+1) (1+L))).comp (f.comp (suspMap (swapSmash (T m L) (T n N))))

private theorem swapSuspensionLeft_apply {W : StableModel} (r : Restrictions W) (n m N L : ℕ)
    (f : BasedMap (suspension (StagePair n m N L)) (StagePair n (m+1) N (1+L)))
    (hf : ∀ t x y, f (suspMk _ t (smashClass x y)) = smashClass x (r.structureMap m L (suspMk _ t y))) :
    ∀ t y x, swapSuspensionLeft n m N L f (suspMk _ t (smashClass y x)) =
      smashClass (r.structureMap m L (suspMk _ t y)) x := by
  intro t y x
  change swapSmash (T n N) (T (m+1) (1+L)) (f (suspMk _ t (smashClass x y))) = _
  rw [hf]
  rfl

private theorem swapSuspensionLeft_comp (n m N L : ℕ)
    (f : BasedMap (suspension (StagePair n m N L)) (StagePair n (m+1) N (1+L))) :
    (swapSmash (T (m+1) (1+L)) (T n N)).comp (swapSuspensionLeft n m N L f) =
      f.comp (suspMap (swapSmash (T m L) (T n N))) := by
  apply BasedMap.ext
  intro z
  exact congrArg (fun (g : BasedMap _ _) => g (f (suspMap (swapSmash (T m L) (T n N)) z)))
    (swapSmash_involutive (T n N) (T (m+1) (1+L)))

private theorem normalizedSuspension_exist {W : StableModel} {X Y : BasedSpace.{0}}
    (k l : ℤ) (e : X ≃ₜ Y) (he : e X.point = Y.point)
    {s : Reduced X k ≃ₗ[F₂] Reduced (suspension X) (k+1)}
    (hs : IsSuspension W X k s) :
    ∃ t, IsSuspension W Y l t := by
  obtain ⟨D, hD, _⟩ := hs
  subst X
  let E := transportBasedCW D Y e he
  have hE : E.toBasedSpace = Y := rfl
  exact ⟨(W.D.suspensionIso E l).toLinearEquiv, E, hE, fun _ => rfl⟩


private theorem degreeCast_trans_apply (X : BasedSpace.{0}) {i j k : ℤ}
    (h : i = j) (h' : j = k) (x : Reduced X i) :
    degreeCast X h' (degreeCast X h x) = degreeCast X (h.trans h') x := by
  cases h
  cases h'
  rfl

private theorem suspension_cast_apply {X : BasedSpace.{0}} {i j : ℤ} (h : i = j)
    (s : Reduced X i ≃ₗ[F₂] Reduced (suspension X) (i+1)) (x : Reduced X i) :
    (degreeCastEquiv X h.symm |>.trans s |>.trans
      (degreeCastEquiv (suspension X) (congrArg (·+1) h))) (degreeCast X h x) =
    degreeCast (suspension X) (congrArg (·+1) h) (s x) := by
  cases h
  rfl

set_option maxHeartbeats 1300000 in
theorem finiteCrossSuspensionRight_conditional
    (hcone : ConeProduct.Expected.coneTimesToSmash_apply)
    (htimes : ConeProduct.Expected.coneTimesBoundary)
    (hnormal : ConeProduct.Expected.normalizedConeBoundary)
    (hbase : ConeProduct.Expected.pairTimesBase_apply)
    (hdetect : ConeProduct.Expected.coneTimes_detects)
    (hbij : ConeProduct.Expected.pointReduction_bijective)
    (hnat : ConeProduct.Expected.pointReduction_natural)
    (hsmd : ConeProduct.Expected.smashPoint_detects)
    (hforget : ConeProduct.Expected.suspensionTimes_forget_injective)
    (hmixed : mixedCupProduct_exists_type.{0}) : FiniteCrossSuspension.finiteCrossSuspensionRight := by
  intro W r e n m N L f hf p q s t hs ht a b b' hsb
  let X := T n N
  let Y := T m L
  let Y' := T (m+1) (1+L)
  let Z := StagePair n m N L
  let Zt := StagePair m n L N
  let Z' := StagePair n (m+1) N (1+L)
  let Zt' := StagePair (m+1) n (1+L) N
  let v := swapSmash Y X
  let v' := swapSmash Y' X
  let f' := swapSuspensionLeft n m N L f
  let k : ℤ := ↑(p+q : ℕ)
  let l : ℤ := ↑(q+p : ℕ)
  let h : k = l := congrArg Nat.cast (Nat.add_comm p q)
  let hi : k+1 = l+1 := congrArg (· + 1) h
  let j : ℤ := ↑(p+(q+1) : ℕ)
  let j' : ℤ := ↑(q+1+p : ℕ)
  let hj : j = j' := congrArg Nat.cast (Nat.add_comm p (q+1))
  let hf' : j' = l+1 := by dsimp [j',l]; omega
  let hf₀ : j = k+1 := by dsimp [j,k]; omega
  let tt := degreeCastEquiv Z h.symm |>.trans t |>.trans (degreeCastEquiv (suspension Z) hi)
  have htt : IsSuspension W Z l tt := suspensionTransport h t ht
  obtain ⟨u, hu⟩ := normalizedSuspension_exist k l (swapSmashHomeomorph X Y)
    (swapSmash X Y).point_eq ht
  let z := e.cross n m N L p q a b
  let z' := e.cross n (m+1) N (1+L) p (q+1) a b'
  have hnat' := normalizedSuspension_natural W l v hu htt (degreeCast Z h z)
  rw [← degreeCast_pullback, cross_swap hbij hnat hsmd e m n L N q p b a,
    suspension_cast_apply, ← degreeCast_pullback] at hnat'
  have hleft := finiteCrossSuspensionLeft_conditional hcone htimes hnormal hbase hdetect hbij
    hnat hforget hmixed r e m n L N f' (swapSuspensionLeft_apply r n m N L f hf)
      q p s u hs hu b a b' hsb
  have hafter : pullback F₂ (l+1) f'
      (degreeCast Zt' hf' (e.cross (m+1) n (1+L) N (q+1) p b' a)) =
      degreeCast (suspension Zt) hi
        (pullback F₂ (k+1) (suspMap v) (pullback F₂ (k+1) f (degreeCast Z' hf₀ z'))) := by
    have hswap : degreeCast Zt' hj (pullback F₂ j v' z') =
        e.cross (m+1) n (1+L) N (q+1) p b' a :=
      cross_swap hbij hnat hsmd e (m+1) n (1+L) N (q+1) p b' a
    rw [← hswap, degreeCast_trans_apply, degreeCast_pullback, ← pullback_comp_apply,
      swapSuspensionLeft_comp, pullback_comp_apply, degreeCast_pullback, degreeCast_pullback,
      degreeCast_trans_apply]
  have hh : degreeCast (suspension Zt) hi (pullback F₂ (k+1) (suspMap v) (t z)) =
      degreeCast (suspension Zt) hi
        (pullback F₂ (k+1) (suspMap v) (pullback F₂ (k+1) f (degreeCast Z' hf₀ z'))) :=
    hnat'.symm.trans (hleft.trans hafter)
  apply pullback_swap_injective Y X (k+1)
  exact (degreeCastEquiv (suspension Zt) hi).injective hh

end JointGeometry.MOCoalgebra

theorem _root_.«JointGeometry».«MOCoalgebra».«finiteCrossSuspensionLeft» : _root_.«JointGeometry».«MOCoalgebra».«Specs».«FiniteCrossSuspension».«finiteCrossSuspensionLeft» :=
  @_root_.«JointGeometry».«MOCoalgebra».«finiteCrossSuspensionLeft_conditional» (@_root_.«JointGeometry».«MOCoalgebra».«coneTimesToSmash_apply») (@_root_.«JointGeometry».«MOCoalgebra».«coneTimesBoundary») (@_root_.«JointGeometry».«MOCoalgebra».«normalizedConeBoundary») (@_root_.«JointGeometry».«MOCoalgebra».«pairTimesBase_apply») (@_root_.«JointGeometry».«MOCoalgebra».«coneTimes_detects») (@_root_.«JointGeometry».«MOCoalgebra».«pointReduction_bijective») (@_root_.«JointGeometry».«MOCoalgebra».«pointReduction_natural») (@_root_.«JointGeometry».«MOCoalgebra».«suspensionTimes_forget_injective») (@_root_.«JointGeometry».«MOCoalgebra».«mixedCupProduct_exists».{0})
theorem _root_.«JointGeometry».«MOCoalgebra».«finiteCrossSuspensionRight» : _root_.«JointGeometry».«MOCoalgebra».«Specs».«FiniteCrossSuspension».«finiteCrossSuspensionRight» :=
  @_root_.«JointGeometry».«MOCoalgebra».«finiteCrossSuspensionRight_conditional» (@_root_.«JointGeometry».«MOCoalgebra».«coneTimesToSmash_apply») (@_root_.«JointGeometry».«MOCoalgebra».«coneTimesBoundary») (@_root_.«JointGeometry».«MOCoalgebra».«normalizedConeBoundary») (@_root_.«JointGeometry».«MOCoalgebra».«pairTimesBase_apply») (@_root_.«JointGeometry».«MOCoalgebra».«coneTimes_detects») (@_root_.«JointGeometry».«MOCoalgebra».«pointReduction_bijective») (@_root_.«JointGeometry».«MOCoalgebra».«pointReduction_natural») (@_root_.«JointGeometry».«MOCoalgebra».«smashPoint_detects») (@_root_.«JointGeometry».«MOCoalgebra».«suspensionTimes_forget_injective») (@_root_.«JointGeometry».«MOCoalgebra».«mixedCupProduct_exists».{0})
