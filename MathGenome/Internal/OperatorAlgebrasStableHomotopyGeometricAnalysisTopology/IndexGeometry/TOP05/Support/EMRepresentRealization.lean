import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Linearize
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SpaceBridge
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Ordinary
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.EMRepresentRealization
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_EMSpaces_Representability
import Batteries.Tactic.OpenPrivate

noncomputable section
open CategoryTheory Opposite JointGeometry.Spectra.Specs
open MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial unitInterval
namespace IndexGeometry.TOP05.EMRealization
open EMRepresentSpec LinearizeSpec
open JointGeometry.EMSpaces (basedRealization)
open private realizationAt realizeBasedMap vertexTrack realizeBasedHomotopy
  singularCounitBasedInverse singularCounitMap singularVertex singularCounit_natural
  basedRealizedUnit unit_counit_homotopic precomposeBased postcomposeBased
  IsBasedHomotopic realizeAfterSingular from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_EMSpaces_Representability
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
variable {V : SingularMoore.SM.{u}} {T U : SSet.{u}} {X Y : BasedSpace.{u}}

private theorem pre {f g : T ⟶ U} (h : SSet.Homotopy f g) {Z : SSet.{u}} (a : Z ⟶ T) :
    Nonempty (SSet.Homotopy (a ≫ f) (a ≫ g)) := by
  refine ⟨{ h := a ▷ _ ≫ h.h
            h₀ := ?_
            h₁ := ?_
            rel := ?_ }⟩
  · exact (SSet.ι₀_comp_assoc a h.h).trans (by rw [h.h₀]; rfl)
  · exact (SSet.ι₁_comp_assoc a h.h).trans (by rw [h.h₁]; rfl)
  · apply NatTrans.ext
    funext i
    apply ConcreteCategory.hom_ext
    rintro ⟨x,_⟩
    exact False.elim x.property

private def diff (f g : T ⟶ W V) : T ⟶ W V where
  app i := ↾fun x => (show V.obj i from f.app i x) - (show V.obj i from g.app i x)
  naturality i j a := by
    ext x
    exact (congrArg₂ (fun p q : V.obj j => p - q)
      (ConcreteCategory.congr_hom (f.naturality a) x)
      (ConcreteCategory.congr_hom (g.naturality a) x)).trans
      (map_sub (V.map a).hom _ _).symm

private abbrev zeroV (V : SingularMoore.SM.{u}) : (W V) _⦋0⦌ := (0 : V.obj (op ⦋0⦌))

private lemma dEnd (a : T _⦋0⦌) (f : T ⟶ W V) (hf : f.app _ a = zeroV V) :
    diff f (SSet.const a ≫ f) = f := by
  rw [SSet.const_comp,hf]
  ext i x
  change (show V.obj i from f.app i x) - V.map (i.unop.const _ 0).op 0 = _
  rw [map_zero, sub_zero]
  rfl

private def Rm [Subsingleton (V.obj (op ⦋0⦌))] (a : T _⦋0⦌) (f : T ⟶ W V) :
    BasedMap (realizationAt a) (realizationAt (zeroV V)) :=
  realizeBasedMap f (Subsingleton.elim (α := V.obj (op ⦋0⦌)) _ _)

private lemma rel [Subsingleton (V.obj (op ⦋0⦌))] (a : T _⦋0⦌)
    {f g : T ⟶ W V} (h : SSet.Homotopy f g) :
    IsBasedHomotopic (Rm a f) (Rm a g) := by
  have hf : f.app _ a = zeroV V := Subsingleton.elim (α := V.obj (op ⦋0⦌)) _ _
  have hg : g.app _ a = zeroV V := Subsingleton.elim (α := V.obj (op ⦋0⦌)) _ _
  let c : T ⟶ T := SSet.const a
  let H : SSet.Homotopy f g :=
    { h := diff h.h (c ▷ _ ≫ h.h)
      h₀ := by
        change diff (SSet.ι₀ ≫ h.h) (SSet.ι₀ ≫ c ▷ _ ≫ h.h) = f
        rw [SSet.ι₀_comp_assoc,h.h₀]
        exact dEnd a f hf
      h₁ := by
        change diff (SSet.ι₁ ≫ h.h) (SSet.ι₁ ≫ c ▷ _ ≫ h.h) = g
        rw [SSet.ι₁_comp_assoc,h.h₁]
        exact dEnd a g hg
      rel := by
        apply NatTrans.ext
        funext i
        apply ConcreteCategory.hom_ext
        rintro ⟨x,_⟩
        exact False.elim x.property }
  apply realizeBasedHomotopy hf hg H
  ext i x
  change (show V.obj i from h.h.app i ((vertexTrack a).app i x)) -
    (show V.obj i from h.h.app i ((vertexTrack a).app i x)) = V.map (i.unop.const _ 0).op 0
  rw [sub_self,map_zero]

private def plus (f g : T ⟶ W V) : T ⟶ W V where
  app i := ↾fun x => (show V.obj i from f.app i x) + (show V.obj i from g.app i x)
  naturality i j a := by
    ext x
    exact (congrArg₂ (fun p q : V.obj j => p + q)
      (ConcreteCategory.congr_hom (f.naturality a) x)
      (ConcreteCategory.congr_hom (g.naturality a) x)).trans
      (map_add (V.map a).hom _ _).symm

private abbrev R (V : SingularMoore.SM.{u}) := realizationAt (zeroV V)
private abbrev SX (X : BasedSpace.{u}) := realizationAt (singularVertex X)
private abbrev eps (X : BasedSpace.{u}) : BasedMap (SX X) X := singularCounitMap X

private lemma sm_comp (f : BasedMap X Y) {Z : BasedSpace.{u}} (g : BasedMap Y Z) :
    singMap (g.comp f) = singMap f ≫ singMap g :=
  TopCat.toSSet.map_comp (TopCat.ofHom f.hom) (TopCat.ofHom g.hom)

variable [Subsingleton (V.obj (op ⦋0⦌))]
private abbrev liftMap (a : Sing X ⟶ W V) := Rm (singularVertex X) a

private theorem round (d : Sing (R V) ⟶ W V)
    (h : SSet.Homotopy (sSetTopAdj.unit.app (W V) ≫ d) (𝟙 (W V))) :
    IsBasedHomotopic (liftMap (X := R V) d) (eps (R V)) := by
  let z := zeroV V
  let j := basedRealizedUnit z
  let r := liftMap (X := R V) d
  have h₀ := rel z h
  have e₁ : Rm z (sSetTopAdj.unit.app (W V) ≫ d) = r.comp j := by
    apply BasedMap.ext
    intro x
    exact ConcreteCategory.congr_hom (SSet.toTop.map_comp (sSetTopAdj.unit.app (W V)) d) x
  have e₂ : Rm z (𝟙 (W V)) = BasedMap.id (R V) := by
    apply BasedMap.ext
    intro x
    exact ConcreteCategory.congr_hom (SSet.toTop.map_id (W V)) x
  rw [e₁,e₂] at h₀
  have hη := unit_counit_homotopic (basedRealization z) z rfl
  exact (postcomposeBased hη r).symm.trans (precomposeBased h₀ (eps (R V)))

private theorem recover (e : BasedMap (R V) Y) (l : BasedMap Y (R V))
    (hl : ∀ x, e (l x) = x) (b : Sing Y ⟶ W V)
    (h : SSet.Homotopy (sSetTopAdj.unit.app (W V) ≫ singMap e ≫ b) (𝟙 (W V)))
    (f : BasedMap X Y) :
    IsBasedHomotopic (e.comp (liftMap (X := X) (singMap f ≫ b))) (f.comp (eps X)) := by
  let g := l.comp f
  have eg : e.comp g = f := BasedMap.ext fun x => hl (f x)
  have hd := precomposeBased (round (singMap e ≫ b) h) (realizeAfterSingular g)
  have eq : (liftMap (X := R V) (singMap e ≫ b)).comp (realizeAfterSingular g) =
      liftMap (X := X) (singMap f ≫ b) := by
    apply BasedMap.ext
    intro x
    change SSet.toTop.map (singMap e ≫ b) (SSet.toTop.map (singMap g) x) =
      SSet.toTop.map (singMap f ≫ b) x
    rw [← TopCat.comp_app,← Functor.map_comp,← Category.assoc,← sm_comp,eg]
  rw [eq,singularCounit_natural] at hd
  have he := postcomposeBased hd e
  change IsBasedHomotopic _ ((e.comp g).comp (eps X)) at he
  rw [eg] at he
  exact he

variable {A : Type u} [AddCommGroup A] {n : ℕ}

private lemma invariant {f g : BasedMap X Y} (h : IsBasedHomotopic f g) (y : H Y A n) :
    pullH f A n y = pullH g A n y := by
  obtain ⟨L⟩ := h
  have hh : P202Specs.PrismHomotopy.PairHomotopy (SmashSpec.pointed f) (SmashSpec.pointed g) :=
    ⟨L.toHomotopy, by
      rintro t ⟨a,ha⟩
      exact (L.eq_fst t ha).trans ((congrArg f ha).trans f.point_eq)⟩
  exact congrArg (fun k => k y) ((Ordinary.homotopy A).2 hh (n : ℤ)).2

section
variable (D : ∀ X : BasedSpace.{u}, (Sing X ⟶ W V) → H X A n)
  (nat : ∀ {X Y} (f : BasedMap X Y) a, D X (singMap f ≫ a) = pullH f A n (D Y a))
  (eq : ∀ X a b, D X a = D X b ↔ Nonempty (SSet.Homotopy a b))
include nat eq

omit [Subsingleton (V.obj (op ⦋0⦌))] in
private lemma unitD (s : BasedMap X (SX X))
    (hs : IsBasedHomotopic (s.comp (eps X)) (BasedMap.id _)) (a : Sing (SX X) ⟶ W V) :
    D X (singMap s ≫ a) = D X (sSetTopAdj.unit.app (Sing X) ≫ a) := by
  have he : D (SX X) (singMap (s.comp (eps X)) ≫ a) =
      D (SX X) (singMap (BasedMap.id _) ≫ a) := by
    rw [nat,nat]
    exact invariant hs _
  rw [sm_comp,Category.assoc,show singMap (BasedMap.id (SX X)) = 𝟙 _ from
    TopCat.toSSet.map_id (SX X).space,Category.id_comp] at he
  obtain ⟨h⟩ := (eq _ _ _).mp he
  have h' := pre h (sSetTopAdj.unit.app (Sing X))
  have ht : sSetTopAdj.unit.app (Sing X) ≫ singMap (eps X) = 𝟙 _ :=
    sSetTopAdj.right_triangle_components X.space
  rw [← Category.assoc,ht,Category.id_comp] at h'
  exact (eq _ _ _).mpr h'

private lemma realizeD (s : BasedMap X (SX X))
    (hs : IsBasedHomotopic (s.comp (eps X)) (BasedMap.id _))
    (e : BasedMap (R V) Y) (b : Sing Y ⟶ W V)
    (h : SSet.Homotopy (sSetTopAdj.unit.app (W V) ≫ singMap e ≫ b) (𝟙 (W V)))
    (a : Sing X ⟶ W V) :
    pullH ((e.comp (liftMap (X := X) a)).comp s) A n (D Y b) = D X a := by
  rw [← nat,sm_comp,Category.assoc,unitD D nat eq s hs,sm_comp,Category.assoc]
  have ht : sSetTopAdj.unit.app (Sing X) ≫ singMap (liftMap (X := X) a) =
      a ≫ sSetTopAdj.unit.app (W V) := (sSetTopAdj.unit.naturality a).symm
  rw [← Category.assoc,ht,Category.assoc]
  exact ((eq _ _ _).mpr (pre h a)).trans (congrArg (D X) (Category.comp_id a))
end

private lemma cw (h : Nonempty (Spaces.basedCells X)) :
    ∃ C : BasedCW.{u}, C.toBasedSpace = X := by
  obtain ⟨c⟩ := h
  obtain ⟨D,⟨p,hp⟩,_⟩ := cwComparison X c
  exact ⟨BasedCW.mk X c.val.hausdorff D p,hp⟩

open Linearize.Real (chart_map chart_surj pair pairIso pair_chart)
open KTheoryFoundations.TopologyModelSpec (compactlyGeneratedProduct)
open private compactlyGenerated_interval_prod continuous_to_kification from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra

private lemma vertex_eq (V : SingularMoore.SM.{u}) :
    (R V).point = atSimplex (W V) (op ⦋0⦌) (zeroV V) Classical.ofNonempty := by
  rw [Linearize.Real.chart_eq]
  change SSet.toTop.map (SSet.yonedaEquiv.symm (zeroV V)) default =
    SSet.toTop.map (SSet.yonedaEquiv.symm (zeroV V)) (SSet.toTopSimplex.inv.app _ _)
  congr 1
  apply (TopCat.homeoOfIso (SSet.toTopSimplex.{u}.app ⦋0⦌)).injective
  exact Subsingleton.elim _ _

private def addK (x y : K A n) : K A n :=
  (show Sum A n from x) + (show Sum A n from y)

private def charts (e : SSet.toTop.obj (W V) ≃ₜ K A n) : Prop :=
  ∀ i (x y : V.obj i) t, e (atSimplex (W V) i (x+y) t) =
    addK (A := A) (n := n) (e (atSimplex (W V) i x t)) (e (atSimplex (W V) i y t))

open Topology
omit [Subsingleton (V.obj (op ⦋0⦌))] in
private lemma addContinuous (e : SSet.toTop.obj (W V) ≃ₜ K A n) (ha : charts e)
    {Z : Type u} [TopologicalSpace Z] [UCompactlyGeneratedSpace.{u} Z]
    {f g : Z → K A n} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun z => addK (A := A) (n := n) (f z) (g z)) := by
  let B := SSet.toTop.obj (W V)
  let p : Z → compactlyGeneratedProduct B B := fun z => (e.symm (f z),e.symm (g z))
  have hp : Continuous p := by
    apply continuous_from_uCompactlyGeneratedSpace
    intro D w
    exact @continuous_to_kification (B × B) _ D
      ⟨fun z => (e.symm (f (w z)),e.symm (g (w z))),
        ((e.symm.continuous.comp hf).prodMk (e.symm.continuous.comp hg)).comp w.continuous⟩
  let m : W V ⊗ W V ⟶ W V := plus (fst _ _) (snd _ _)
  have hc := e.continuous.comp ((SSet.toTop.map m).hom.continuous.comp
    ((pairIso (W V) (W V)).inv.hom.continuous.comp hp))
  apply hc.congr
  intro z
  change e (SSet.toTop.map m (pair (e.symm (f z)) (e.symm (g z)))) = _
  obtain ⟨i,x,y,t,hx,hy⟩ := Linearize.Real.simultaneous (e.symm (f z)) (e.symm (g z))
  rw [← hx,← hy,pair_chart,chart_map]
  exact (ha i x y t).trans (congrArg₂ (addK (A := A) (n := n))
    ((congrArg e hx).trans (e.apply_symm_apply _)) ((congrArg e hy).trans (e.apply_symm_apply _)))

omit [Subsingleton (V.obj (op ⦋0⦌))] in
private lemma addRel (e : SSet.toTop.obj (W V) ≃ₜ K A n) (ha : charts e)
    {f g j f' g' j' : BasedMap (SX X) (K A n)}
    (hf : IsBasedHomotopic f f') (hg : IsBasedHomotopic g g')
    (hj : ∀ x, j x = addK (f x) (g x))
    (hj' : ∀ x, j' x = addK (f' x) (g' x)) :
    IsBasedHomotopic j j' := by
  obtain ⟨F⟩ := hf
  obtain ⟨G⟩ := hg
  let : UCompactlyGeneratedSpace.{u} (SX X) := KTheoryFoundations.Topology.compactlyGeneratedRealization (Sing X)
  let : UCompactlyGeneratedSpace.{u} (I × SX X) := compactlyGenerated_interval_prod
  let L : C(I × SX X, K A n) := ⟨fun p => addK (F p) (G p),
    addContinuous e ha F.continuous G.continuous⟩
  refine ⟨⟨⟨L, ?_, ?_⟩, ?_⟩⟩
  · intro x
    exact (congrArg₂ (addK (A := A) (n := n)) (F.apply_zero x) (G.apply_zero x)).trans (hj x).symm
  · intro x
    exact (congrArg₂ (addK (A := A) (n := n)) (F.apply_one x) (G.apply_one x)).trans (hj' x).symm
  · intro t x hx
    exact (congrArg₂ (addK (A := A) (n := n)) (F.eq_fst t hx) (G.eq_fst t hx)).trans (hj x).symm

private lemma addLift (e : SSet.toTop.obj (W V) ≃ₜ K A n) (ha : charts e)
    (a b : Sing X ⟶ W V) (x : SX X) :
    e (liftMap (X := X) (plus a b) x) =
      addK (e (liftMap (X := X) a x)) (e (liftMap (X := X) b x)) := by
  change e (SSet.toTop.map (plus a b) x) =
    addK (e (SSet.toTop.map a x)) (e (SSet.toTop.map b x))
  obtain ⟨i,w,t,rfl⟩ := chart_surj (Sing X) x
  rw [chart_map,chart_map,chart_map]
  exact ha i (a.app i w) (b.app i w) t

private def evaluate (y : H Y A n) : Spaces.Classes X Y → H X A n :=
  Quotient.lift (fun f => pullH f A n y) (fun _ _ h => invariant h y)

/-- Transfer simplicial classification to the specified additive level by realization. -/
theorem transfer : transferType.{u} := by
  intro A inst k V hv e he ha D sur nat add eq b hb X hX
  obtain ⟨C,rfl⟩ := cw hX
  let X := C.toBasedSpace
  let Y := K A (k+1)
  let p : BasedMap (R V) Y :=
    ⟨⟨e,e.continuous⟩,(congrArg e (vertex_eq V)).trans he⟩
  let q : BasedMap Y (R V) :=
    ⟨⟨e.symm,e.symm.continuous⟩, e.symm_apply_eq.mpr p.point_eq.symm⟩
  have pq : ∀ x, p (q x) = x := e.apply_symm_apply
  obtain ⟨h⟩ := hb
  obtain ⟨s,hs,ht⟩ := singularCounitBasedInverse C
  let d := D Y b
  let E : Spaces.Classes X Y → H X A (k+1) := evaluate d
  let a := fun f : BasedMap X Y => singMap f ≫ b
  have recov (f : BasedMap X Y) :
      IsBasedHomotopic (p.comp (liftMap (X := X) (a f))) (f.comp (eps X)) :=
    recover p q pq b h f
  have evalD (f : BasedMap X Y) : pullH f A (k+1) d = D X (a f) := (nat f b).symm
  have realD (c : Sing X ⟶ W V) :
      pullH ((p.comp (liftMap (X := X) c)).comp s) A (k+1) d = D X c :=
    realizeD D nat eq s hs p b h c
  have inj : Function.Injective E := by
    intro u v
    refine Quotient.inductionOn₂ u v (fun f g hfg => ?_)
    change pullH f A (k+1) d = pullH g A (k+1) d at hfg
    rw [evalD,evalD] at hfg
    obtain ⟨L⟩ := (eq _ _ _).mp hfg
    have Hfg := (recov f).symm.trans
      ((postcomposeBased (rel (singularVertex X) L) p).trans (recov g))
    apply Quotient.sound
    exact (postcomposeBased ht f).symm.trans
      ((precomposeBased Hfg s).trans (postcomposeBased ht g))
  have onto : Function.Surjective E := by
    intro y
    obtain ⟨c,rfl⟩ := sur X y
    exact ⟨CofiberSpec.cls ((p.comp (liftMap (X := X) c)).comp s),realD c⟩
  refine ⟨Equiv.ofBijective E ⟨inj,onto⟩,fun _ => rfl,?_,?_⟩
  · intro f g j hj
    let c := plus (a f) (a g)
    have hsum : IsBasedHomotopic (p.comp (liftMap (X := X) c)) (j.comp (eps X)) :=
      addRel (X := X) e ha (recov f) (recov g)
        (addLift (X := X) e ha (a f) (a g)) (fun x => hj (eps X x))
    have hj' : IsBasedHomotopic ((p.comp (liftMap (X := X) c)).comp s) j :=
      (precomposeBased hsum s).trans (postcomposeBased ht j)
    exact (invariant hj' d).symm.trans ((realD c).trans
      ((add X (a f) (a g) c (fun _ _ => rfl)).trans
        (congrArg₂ (· + ·) (evalD f).symm (evalD g).symm)))
  · intro Z g f
    change pullH (f.comp g) A (k+1) d = pullH g A (k+1) (pullH f A (k+1) d)
    unfold d
    rw [← nat,← nat,← nat,sm_comp,Category.assoc]

end IndexGeometry.TOP05.EMRealization
