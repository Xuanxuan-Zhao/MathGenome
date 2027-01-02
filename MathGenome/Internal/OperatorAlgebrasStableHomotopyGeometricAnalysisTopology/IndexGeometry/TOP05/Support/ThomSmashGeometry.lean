import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomExteriorStages
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomOrderedMotion
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomGrassSquares
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomNestedCharts
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result2_1
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result1_8
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomSmashGeometry

noncomputable section
open CategoryTheory MonoidalCategory HomotopicalAlgebra JointGeometry.Spectra.Specs
open scoped OnePoint
namespace IndexGeometry.TOP05.ThomFunctor.Exterior
open BottSpaceSpec ThomFunctorSpec OrthogonalComparison OrthogonalSpec ConvolutionSpec
open Block ThomLevels
open JointTopology.Homotopy
variable {B : BU} (F : BottSystem B) (M : Realization B)
open EnrichedSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {P Q : Base B}
open Filtration Filtration.Reedy
namespace OrderedSmash
open _root_.IndexGeometry.TOP05.Convolution
variable {S T U V : Base B} {r : ℕ} {X Y Z : Seq.{0}}

open private smashQ smashBase from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SpaceBridge

def send (u : Over P S) (v : Over Q T) (r : ℕ) :
    BasedMap (Block.source P Q M.A r r) (Block.source S T M.A r r) :=
  smashDesc (fun x y => pair M S T r (evenMap M u r x) (evenMap M v r y))
    ((smashQ _ _).continuous.comp (kpMap (evenMap M u r) (evenMap M v r)))
    (fun _ => smashBase (.inl (evenMap M u r).point_eq))
    (fun _ => smashBase (.inr (evenMap M v r).point_eq))

variable {M}
theorem free_ext (a : FreePair M P Q r X) {f g : X ⟶ Y}
    (h : ∀ x y, f.hom.level _ (a.gen (pair M P Q r x y)) =
      g.hom.level _ (a.gen (pair M P Q r x y))) : f = g := by
  apply (a.free Y).injective
  apply BasedMap.ext
  rintro ⟨x,y⟩
  exact h x y

variable (a : FreePair M P Q r X) (b : FreePair M S T r Y) (c : FreePair M U V r Z)
def move (u : Over P S) (v : Over Q T) : X ⟶ Y :=
  ((a.free Y).surjective (b.gen.comp (send M u v r))).choose

theorem move_pair (u : Over P S) (v : Over Q T) (x y) :
    (move a b u v).hom.level _ (a.gen (pair M P Q r x y)) =
      b.gen (pair M S T r (evenMap M u r x) (evenMap M v r y)) :=
  congrArg (fun m : BasedMap (Block.source P Q M.A r r) (Y.obj.stage (2*(r+r))) =>
    m (pair M P Q r x y)) ((a.free Y).surjective (b.gen.comp (send M u v r))).choose_spec

theorem move_id : move a a (Over.id P) (Over.id Q) = 𝟙 X := by
  have e (P : Base B) : evenMap M (Over.id P) r = BasedMap.id _ :=
    acts_unique (componentActs M (Over.id P) r) (fun _ _ h => ⟨h,rfl⟩)
  apply free_ext a
  intro x y
  rw [move_pair,e,e]
  rfl

theorem move_comp (u : Over P S) (v : Over Q T) (w : Over S U) (l : Over T V) :
    move a b u v ≫ move b c w l = move a c (u.thenMap w) (v.thenMap l) := by
  have e {P S U : Base B} (u : Over P S) (w : Over S U) :
      evenMap M (u.thenMap w) r = (evenMap M w r).comp (evenMap M u r) := by
    apply acts_unique (componentActs M _ _)
    intro x y h
    obtain ⟨h',k⟩ := componentActs M u r x y h
    obtain ⟨h'',j⟩ := componentActs M w r _ _ h'
    exact ⟨h'',(congrArg (component M w r) k).trans j⟩
  apply free_ext a
  intro x y
  change (move b c w l).hom.level _ ((move a b u v).hom.level _
    (a.gen (pair M P Q r x y))) = _
  rw [move_pair,move_pair,move_pair,e,e]
  rfl

theorem map_cast (f : X ⟶ Y) {m n : ℕ} (h : m = n) (x : X.obj.stage m) :
    f.hom.level n (castSpace (congrArg X.obj.stage h) x) =
      castSpace (congrArg Y.obj.stage h) (f.hom.level m x) := by subst n; rfl

theorem map_up (f : X ⟶ Y) (r : ℕ) (t : Times) (x : X.obj.stage (2*r)) (k : ℕ) :
    f.hom.level _ (up X r t x k) = up Y r t (f.hom.level _ x) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [up,up,map_cast]
    congr 1
    let m := 2*(r+k)
    change f.hom.level (m+1+1) (X.obj.structureMap (m+1)
      (suspMk _ (t k).1 (X.obj.structureMap m (suspMk _ (t k).2 (up X r t x k))))) = _
    rw [f.hom.commute,f.hom.commute,ih]
    rfl
    all_goals omega

theorem back_square {s : ℕ} (a' : FreePair M P Q s Z) {D : Seq.{0}}
    (b' : FreePair M S T s D) (u : Over P S) (v : Over Q T)
    (hp : Presented P r) (hq : Presented Q r) (hrs : r ≤ s)
    {f : Z ⟶ X} {g : D ⟶ Y} (hf : Back M a a' f) (hg : Back M b b' g) :
    f ≫ move a b u v = move a' b' u v ≫ g := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hrs
  apply free_ext a'
  intro x y
  obtain ⟨t,x,rfl⟩ := raiseOnto (M.obj P) hp k x
  obtain ⟨l,y,rfl⟩ := raiseOnto (M.obj Q) hq k y
  change (move a b u v).hom.level _ (f.hom.level _ (a'.gen (pair M P Q (r+k)
    (raiseBy (M.obj P) r t x k) (raiseBy (M.obj Q) r l y k)))) =
    g.hom.level _ ((move a' b' u v).hom.level _ (a'.gen (pair M P Q (r+k)
    (raiseBy (M.obj P) r t x k) (raiseBy (M.obj Q) r l y k))))
  have e := hf k rfl t l x y
  have d := hg k rfl t l (evenMap M u r x) (evenMap M v r y)
  have cs {A : BasedSpace.{0}} (x : A) : castSpace (X := A) rfl x = x := rfl
  simp only [cs] at e d
  rw [e,move_pair,map_cast,map_up,map_up,move_pair]
  unfold evenMap
  change _ = g.hom.level _ (b'.gen (pair M S T (r+k)
    (component M u (r+k) _) (component M v (r+k) _)))
  rw [componentRaise,componentRaise]
  exact d.symm
  all_goals omega

variable (M)
structure SpanData (P Q : Base B) (r s : ℕ) where
  low : Seq.{0}
  high : Seq.{0}
  i : FreePair M P Q r low
  j : FreePair M P Q s high
  f : high ⟶ low
  formula : Back M i j f
  weak : OrderedSmash.W f

variable (E : Exhaustion B) (ranks : Index → ℕ)
variable (D : ∀ (P Q : Base B) (n : ℕ),
  SpanData M (part E P ⟨n⟩) (part E Q ⟨n⟩) (ranks ⟨n⟩) (ranks ⟨n+1⟩))

def spans (P Q : Base B) : OrderedSmash.Chain where
  node n := (D P Q n).low
  edge n := (D P Q n).high
  back n := (D P Q n).f
  forth n := move (D P Q n).j (D P Q (n+1)).i (grow E P (leNext n)) (grow E Q (leNext n))
  weak n := (D P Q n).weak

def assemble (inc : StrictMono ranks) (pr : ∀ i, Presented (compactBase E i) (ranks i)) :
    OrderedSmash M E ranks where
  increasing := inc
  pres := pr
  chain := spans M E ranks D
  node P Q n := (D P Q n).i
  edge P Q n := (D P Q n).j
  forth P Q n := move_pair _ _ _ _
  back P Q n := (D P Q n).formula
  map {P Q S T} u v := {
    node := fun n => move (D P Q n).i (D S T n).i (Filtration.push E u ⟨n⟩) (Filtration.push E v ⟨n⟩)
    edge := fun n => move (D P Q n).j (D S T n).j (Filtration.push E u ⟨n⟩) (Filtration.push E v ⟨n⟩)
    back := fun n => back_square _ _ _ _ _ _
      ((pr _).pull (classify E P ⟨n⟩)) ((pr _).pull (classify E Q ⟨n⟩))
      (inc.monotone (leNext n)) (D P Q n).formula (D S T n).formula
    forth := fun n => by
      simp only [spans,move_comp]
      rfl }
  onNode _ _ n := move_pair _ _ _ _
  onEdge _ _ n := move_pair _ _ _ _
  identity P Q := by
    apply Spans.Hom.ext
    · funext n; exact move_id (D P Q n).i
    · funext n; exact move_id (D P Q n).j
  comp {P Q S T U V} u v w l := by
    apply Spans.Hom.ext
    · funext n
      exact (move_comp (D P Q n).i (D S T n).i (D U V n).i
        (Filtration.push E u _) (Filtration.push E v _) (Filtration.push E w _) (Filtration.push E l _)).symm
    · funext n
      exact (move_comp (D P Q n).j (D S T n).j (D U V n).j
        (Filtration.push E u _) (Filtration.push E v _) (Filtration.push E w _) (Filtration.push E l _)).symm

open JointGeometry.StableModels JointGeometry.StableModels.Specs
open JointGeometry.StableModels.SuspensionGeometry.Specs JointGeometry.StableExact.Specs
open private backwardForwardMap from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableModels

/-- Shift the representing object by inserting an initial one-point space. -/
theorem shiftFree {n : ℕ} {K : Spaces.Objects.{0}} {i : BasedMap K.val (X.obj.stage n)}
    (hi : SeqFree X n K i) : SeqFree (backwardShiftFunctor.obj X) (n+1) K i := by
  intro Y
  refine (hi (forwardShiftFunctor.obj Y)).comp (f := fun f : backwardShiftFunctor.obj X ⟶ Y =>
    forwardShiftFunctor.map f) ⟨?_,?_⟩
  · intro f g h
    apply ObjectProperty.hom_ext _
    apply SpectrumMap.ext
    rintro (_|m) x
    · rw [show x = ((backwardShiftFunctor.obj X).obj.stage 0).point from
        Subsingleton.elim (α := PUnit) _ _, BasedMap.point_eq, BasedMap.point_eq]
    · exact congrArg (fun a : X ⟶ forwardShiftFunctor.obj Y => a.hom.level m x) h
  · exact fun f => ⟨backwardShiftFunctor.map f ≫ backwardForwardMap Y,
      ObjectProperty.hom_ext _ (SpectrumMap.ext fun _ _ => rfl)⟩

/-- Truncating below a homeomorphic tail represents evaluation. The comparison
is still a homeomorphism in *every* retained degree. -/
theorem cut (n : ℕ) (Y : Seq.{0}) (K : Spaces.Objects.{0})
    (a : BasedMap K.val (Y.obj.stage n)) (ha : Triangles.invertible a)
    (hs : ∀ m, n ≤ m → Triangles.invertible (Y.obj.structureMap m)) :
    ∃ (X : Seq.{0}) (i : BasedMap K.val (X.obj.stage n)) (p : X ⟶ Y),
      SeqFree X n K i ∧ OrderedSmash.W p ∧ (p.hom.level n).comp i = a ∧
      ∀ m, n ≤ m → Triangles.invertible (p.hom.level m) := by
  induction n generalizing Y with
  | zero =>
    let e := Triangles.liftIso (A := Enriched.S K) (B := Y) (suspensionSpectrumExtension a)
      (Triangles.free_iso a ha (fun m => hs m (Nat.zero_le m)))
    refine ⟨Y,a,𝟙 _,?_,stableId _,rfl,fun m _ => ⟨BasedMap.id _,fun _ => rfl,fun _ => rfl⟩⟩
    intro Z
    let l : (Y ⟶ Z) ≃ (Enriched.S K ⟶ Z) := ⟨fun f => e.hom ≫ f,fun f => e.inv ≫ f,
      by intro f; simp, by intro f; simp⟩
    exact (Enriched.seqZero K Z).comp l.bijective
  | succ n ih =>
    obtain ⟨X,i,p,h,w,eq,levels⟩ := ih (forwardShiftFunctor.obj Y) a ha
      (fun m hm => hs (m+1) (Nat.succ_le_succ hm))
    refine ⟨_,_,backwardShiftFunctor.map p ≫ backwardForwardMap Y,shiftFree h,?_,eq,?_⟩
    · apply (forwardShift_stableEquivalence_iff _).mp
      rw [show forwardShiftFunctor.map (backwardShiftFunctor.map p ≫ backwardForwardMap Y) =
        p from ObjectProperty.hom_ext _ (SpectrumMap.ext fun _ _ => rfl)]
      exact w
    · rintro (_|m) hm
      · omega
      exact levels m (Nat.le_of_succ_le_succ hm)

variable {M}

private theorem moveAlong {A B C D : BasedSpace.{0}} (h : A = C) (k : B = D)
    {f : BasedMap A B} {g : BasedMap C D} (e : HEq f g) (x : C) :
    f (castSpace h.symm x) = castSpace k.symm (g x) := by
  subst C D
  cases e
  rfl

private theorem castSusp {A B : BasedSpace.{0}} (h : A = B) (x : A) (t : unitInterval) :
    suspMk B t (castSpace h x) = castSpace (congrArg suspension h) (suspMk A t x) := by
  subst B
  rfl

private theorem casts {A B C : BasedSpace.{0}} (h : A = B) (k : B = C) (x : A) :
    castSpace k (castSpace h x) = castSpace (h.trans k) x := by subst B C; rfl

theorem up_stage {A : Utower} (D : RankModel P A) (r : ℕ) (t : Times)
    (x : level P A r) (k : ℕ) :
    up D.E r t (castSpace (D.stages r).1.symm x) k =
      castSpace (D.stages (r+k)).1.symm (raiseBy D r t x k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [up,ih,raiseBy]
    let m := r+k
    have w : 2*m+1+1 = 2*(r+(k+1)) := by unfold m; omega
    have a := D.stages m
    have b := moveAlong (congrArg suspension a.1) a.2.1 a.2.2.1
      (suspMk _ (t k).2 (raiseBy D r t x k))
    have c := moveAlong (congrArg suspension a.2.1)
      ((congrArg D.E.obj.stage w).trans (D.stages _).1) a.2.2.2
      (Block.insert _ (t k).1 (t k).2 (raiseBy D r t x k))
    change castSpace (congrArg D.E.obj.stage w) (D.E.obj.structureMap (2*m+1)
      (suspMk _ (t k).1 (D.E.obj.structureMap (2*m)
        (suspMk _ (t k).2 (castSpace a.1.symm (raiseBy D r t x k)))))) = _
    rw [castSusp,b,castSusp]
    exact (congrArg (castSpace (congrArg D.E.obj.stage w)) c).trans (casts _ _ _)

theorem tailAt (M : Realization B) (h : Presented P r) (n : ℕ) (hn : 2*r ≤ n) :
    Triangles.invertible ((M.obj P).E.obj.structureMap n) := by
  let D := M.obj P
  apply invertibleOfHomeo
  obtain ⟨m,hm⟩ : ∃ m, n = 2*m ∨ n = 2*m+1 := ⟨n/2,by omega⟩
  rcases hm with rfl|rfl
  · exact homeoCongr (congrArg suspension (D.stages m).1) (D.stages m).2.1
      (D.stages m).2.2.1 ⟨Homeomorph.refl _,fun _ => rfl⟩
  · have e : 2*m+1+1 = 2*(m+1) := by omega
    exact homeoCongr (congrArg suspension (D.stages m).2.1)
      ((congrArg D.E.obj.stage e).trans (D.stages _).1)
      (D.stages m).2.2.2 (stepHomeo D (h.later (by omega)))

theorem cast_inv {A B C : BasedSpace.{0}} (e : B = C) {f : BasedMap A B}
    (h : Triangles.invertible f) : Triangles.invertible ((castSpace e).comp f) := by
  subst C
  exact h

theorem cutPair {U : Base B} {d : ℕ} (D : RankModel U M.A)
    (m : BasedMap (Block.source P Q M.A r r) (level U M.A d))
    (hm : ThomRealizationSpec.viaHomeo m) (h : 2*d = 2*(r+r))
    (hs : ∀ n, 2*(r+r) ≤ n → Triangles.invertible (D.E.obj.structureMap n)) :
    ∃ (X : Seq.{0}) (i : FreePair M P Q r X) (p : X ⟶ D.E),
      OrderedSmash.W p ∧ (∀ n, 2*(r+r) ≤ n → Triangles.invertible (p.hom.level n)) ∧
      ∀ x, p.hom.level _ (i.gen x) = castSpace (congrArg D.E.obj.stage h)
        (castSpace (D.stages d).1.symm (m x)) := by
  let K := spaceSmash (⟨_,levelCG P M.A r⟩ : Spaces.Objects.{0})
    (⟨_,levelCG Q M.A r⟩ : Spaces.Objects.{0})
  obtain ⟨X,i,p,hi,w,e,l⟩ := cut _ _ K _ (cast_inv (congrArg D.E.obj.stage h)
    (cast_inv (D.stages d).1.symm (invertibleOfHomeo hm))) hs
  exact ⟨X,⟨K.property,i,hi⟩,p,w,l,fun x =>
    congrArg (fun a : BasedMap K.val (D.E.obj.stage (2*(r+r))) => a x) e⟩

theorem factorThrough {s : ℕ} (i : FreePair M P Q s Y)
    (p : X ⟶ Z) (q : Y ⟶ Z) (hp : OrderedSmash.W p) (hq : OrderedSmash.W q)
    (hl : Triangles.invertible (p.hom.level (2*(s+s)))) :
    ∃ f : Y ⟶ X, OrderedSmash.W f ∧ f ≫ p = q := by
  obtain ⟨g,_,hg⟩ := hl
  obtain ⟨f,hf⟩ := (i.free X).surjective (g.comp ((q.hom.level _).comp i.gen))
  have e : f ≫ p = q := by
    apply (i.free Z).injective
    exact (congrArg (p.hom.level (2*(s+s))).comp hf).trans (BasedMap.ext fun _ => hg _)
  refine ⟨f,stableOfIso f ?_,e⟩
  have : IsIso (L.map p) := OrderedSmash.W.Q_inverts _ hp
  have : IsIso (L.map f ≫ L.map p) := by
    rw [← CategoryTheory.Functor.map_comp,e]
    exact OrderedSmash.W.Q_inverts _ hq
  exact IsIso.of_isIso_comp_right (L.map f) (L.map p)

/-- Retain both legs over the *same* placement, with the order on the
larger smash forced by the two tail structure maps. -/
theorem spanAt {R : ThomRingSpec.Ring M.A} {z : C(P.X × Q.X,B.Space)}
    (hp : Presented P r) (hq : Presented Q r) (hz : Presented (target P Q z) (r+r))
    (pl : Placed R P Q r r z) (s : ℕ) (hrs : r ≤ s) :
    ∃ (D : SpanData M P Q r s) (p : D.low ⟶ (M.obj (target P Q z)).E),
      OrderedSmash.W p ∧ (p.hom.level _).comp D.i.gen =
        (castSpace ((M.obj (target P Q z)).stages (r+r)).1.symm).comp
          (smashPair pl.compatible) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hrs
  let A := M.obj (target P Q z)
  obtain ⟨m,ord,e⟩ := familyOfPlacement M hp hq hz pl
  have he : 2*(r+r+k+k) = 2*(r+k+(r+k)) := by omega
  obtain ⟨X,i,p,wp,lp,ep⟩ := cutPair (M := M) (r := r) (d := r+r) A (m 0 0) (ord.1 0 0)
    rfl (tailAt M hz)
  obtain ⟨Y,j,q,wq,_,eq⟩ := cutPair (M := M) A (m k k) (ord.1 k k)
    he (fun n hn => tailAt M hz n (by omega))
  obtain ⟨f,wf,ef⟩ := factorThrough j p q wp wq (lp _ (by omega))
  have hf : Back M i j f := by
    intro l h t u x y
    have hl : l = k := Nat.add_left_cancel h
    subst l
    obtain ⟨g,hg,_⟩ := lp (2*(r+k+(r+k))) (by omega)
    apply hg.injective
    have ef' (v : Block.source P Q M.A (r+k) (r+k)) :
        p.hom.level _ (f.hom.level _ (j.gen v)) = q.hom.level _ (j.gen v) :=
      congrArg (fun a : Y ⟶ A.E => a.hom.level _ (j.gen v)) ef
    change p.hom.level _ (f.hom.level _ (j.gen
      (pair M P Q (r+k) (raiseBy (M.obj P) r t x k) (raiseBy (M.obj Q) r u y k)))) =
      p.hom.level _ (castSpace (congrArg X.obj.stage he)
        (up X (r+r+k) t (up X (r+r) u (i.gen (pair M P Q r x y)) k) k))
    rw [ef',eq,map_cast p he,map_up,map_up,ep]
    change _ = castSpace (congrArg A.E.obj.stage he)
      (up A.E (r+r+k) t (up A.E (r+r) u (castSpace (A.stages (r+r)).1.symm
        (m 0 0 (pair M P Q r x y))) k) k)
    rw [up_stage A (r+r) u,up_stage A (r+r+k) t]
    exact congrArg (fun v => castSpace (congrArg A.E.obj.stage he)
      (castSpace (A.stages (r+r+k+k)).1.symm v)) (ord.2.2 k k t u x y)
  refine ⟨⟨X,Y,i,j,f,hf,wf⟩,p,wp,?_⟩
  rw [← e]
  exact BasedMap.ext ep

variable {F : BottSystem B} {E : Exhaustion B} {R : ThomRingSpec.Ring M.A}

theorem nodeComparison (w : M.Invariance) (c : ChartsAt F M E R) (P Q : Base B) (n : ℕ) :
    ∃ D : SpanData M (part E P ⟨n⟩) (part E Q ⟨n⟩) (c.rank ⟨n⟩) (c.rank ⟨n+1⟩),
    ∃ e : L.obj D.low ≅ M.T (box F (part E P ⟨n⟩) (part E Q ⟨n⟩)),
      Formula F M D.i R
        (restrictSum (c.path ⟨n⟩) (classify E P ⟨n⟩) (classify E Q ⟨n⟩)) e.hom := by
  let u := classify E P ⟨n⟩
  let v := classify E Q ⟨n⟩
  have pl := Placed.pull u v (c.placed ⟨n⟩)
  obtain ⟨D,p,hp,gen⟩ := spanAt ((c.pres _).pull u) ((c.pres _).pull v)
    ((c.sum _).pull (mapTarget u v _)) pl (c.rank ⟨n+1⟩) (c.increasing.monotone (leNext n))
  have : IsIso (L.map p) := OrderedSmash.W.Q_inverts _ hp
  let d := restrictSum (c.path ⟨n⟩) u v
  refine ⟨D,asIso (L.map p) ≪≫ sumIso M w d,smashPair pl.compatible,p,?_,gen,?_⟩
  · exact fun x y a b ha hb => ⟨pl.compatible x y a b ha hb,rfl⟩
  · rw [Iso.trans_hom,Category.assoc,sumIso_face]
    rfl

theorem withNodes (w : M.Invariance) (c : ChartsAt F M E R) :
    ∃ X : OrderedSmash M E c.rank, ∀ P Q n,
    ∃ e : L.obj ((X.chain P Q).node n) ≅ M.T (box F (part E P ⟨n⟩) (part E Q ⟨n⟩)),
      Formula F M (X.node P Q n) R
        (restrictSum (c.path ⟨n⟩) (classify E P ⟨n⟩) (classify E Q ⟨n⟩)) e.hom := by
  choose D e h using nodeComparison w c
  exact ⟨assemble M E c.rank D c.increasing c.pres,fun P Q n => ⟨e P Q n,h P Q n⟩⟩

variable (F M E)
theorem individualCharts (R : ThomRingSpec.Ring M.A) : Nonempty (ChartsAt F M E R) := by
  have inst (i : Index) : CompactSpace (compactBase E i).X :=
    isCompact_iff_compactSpace.mp (E.compact i)
  choose a b h using fun i => compactCofinal F R (compactBase E i) (compactBase E i)
  let r : ℕ → ℕ := Nat.rec (max (a ⟨0⟩) (b ⟨0⟩))
    (fun n v => max (v+1) (max (a ⟨n+1⟩) (b ⟨n+1⟩)))
  have hr : StrictMono r := strictMono_nat_of_lt_succ fun n =>
    lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have bound (i : Index) : max (a i) (b i) ≤ r i.down := by
    rcases i with ⟨_|n⟩
    · exact le_rfl
    · exact le_max_right _ _
  choose z k p q s _ d using fun i => h i (r i.down) (r i.down)
    ((le_max_left _ _).trans (bound i)) ((le_max_right _ _).trans (bound i))
  exact ⟨⟨fun i => r i.down,fun _ _ l => hr l,p,z,k,s,fun i => (d i).some⟩⟩

theorem stages (w : M.Invariance) :
    ∃ (R : ThomRingSpec.Ring M.A) (c : ChartsAt F M E R)
      (X : OrderedSmash M E c.rank), ThomRingSpec.comparison R ∧
      ThomRingSpec.swapHomotopy R ∧ ∀ P Q n,
      ∃ e : L.obj ((X.chain P Q).node n) ≅ M.T (box F (part E P ⟨n⟩) (part E Q ⟨n⟩)),
        Formula F M (X.node P Q n) R
          (restrictSum (c.path ⟨n⟩) (classify E P ⟨n⟩) (classify E Q ⟨n⟩)) e.hom := by
  obtain ⟨R,_,_,_,_,co,sw,_⟩ := Block.stabilized F M w
  obtain ⟨c⟩ := individualCharts (F := F) (M := M) (E := E) R
  obtain ⟨X,h⟩ := withNodes w c
  exact ⟨R,c,X,co,sw,h⟩

end OrderedSmash
end IndexGeometry.TOP05.ThomFunctor.Exterior

noncomputable section
open CategoryTheory JointGeometry.Spectra.Specs JointTopology.Homotopy
open scoped unitInterval
namespace IndexGeometry.TOP05.ThomFunctor.Exterior.OrderedSmash
open BottSpaceSpec ThomFunctorSpec OrthogonalSpec Block Filtration Filtration.Reedy
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

namespace SeqPaths
open LevelModel
variable {X Y Z : Seq.{0}}
abbrev paths (X : Seq.{0}) := seqPower X I
abbrev atT (X : Seq.{0}) (t : I) : paths X ⟶ X := (seqPowers X I).ev t

def const (X : Seq.{0}) : X ⟶ paths X :=
  ObjectProperty.homMk {
    level := fun n => liftBased (X.property n) (fun _ : I => BasedMap.id (X.obj.stage n))
      continuous_fst
    commute := fun _ _ _ => ContinuousMap.ext fun _ => rfl }

theorem const_at (X : Seq.{0}) (t : I) : const X ≫ atT X t = 𝟙 X :=
  ObjectProperty.hom_ext _ (SpectrumMap.ext fun _ _ => rfl)

theorem constWeak (X : Seq.{0}) : W (const X) := by
  apply JointGeometry.CWReplacement.Cellular.stableEquivalence_of_level_weakEquivalence
  intro n
  apply HWeakLaws.ofHomotopyInverse
  let A := X.obj.stage n
  let _ := (powerCG (K := I) (X.property n)).1
  let _ := compactLeft I (powerSpace I A)
  let H : C(I × powerSpace I A,powerSpace I A) :=
    curryK (fun z t => value z.2 (z.1*t))
      ((valueContinuous.comp continuous_fst.snd).eval (continuous_fst.fst.mul continuous_snd))
  refine ⟨(evalBased (A := A) (0 : I)).hom,ContinuousMap.Homotopic.refl _,⟨H,?_,?_⟩⟩
  · intro x
    exact ContinuousMap.ext fun t => congrArg (value x) (zero_mul t)
  · intro x
    exact ContinuousMap.ext fun t => congrArg (value x) (one_mul t)

theorem evalWeak (X : Seq.{0}) (t : I) : W (atT X t) := by
  apply stableOfIso
  have : IsIso (L.map (const X)) := W.Q_inverts _ (constWeak X)
  have : IsIso (L.map (const X) ≫ L.map (atT X t)) := by
    rw [← L.map_comp,const_at,L.map_id]
    infer_instance
  exact IsIso.of_isIso_comp_left (L.map (const X)) (L.map (atT X t))

theorem evalEq (X : Seq.{0}) : L.map (atT X 0) = L.map (atT X 1) := by
  have : IsIso (L.map (const X)) := W.Q_inverts _ (constWeak X)
  apply (cancel_epi (L.map (const X))).mp
  rw [← L.map_comp,← L.map_comp,const_at,const_at]

def post (f : X ⟶ Y) : paths X ⟶ paths Y :=
  (powerTransition seqConcrete (seqPowers X I) (seqPowers Y I) f (.id I)).choose

theorem post_at (f : X ⟶ Y) (t : I) : post f ≫ atT Y t = atT X t ≫ f :=
  (powerTransition seqConcrete (seqPowers X I) (seqPowers Y I) f (.id I)).choose_spec t

theorem ext {f g : X ⟶ paths Y} (h : ∀ t, f ≫ atT Y t = g ≫ atT Y t) : f = g :=
  powerUnique seqConcrete (seqPowers Y I) h

theorem const_post (f : X ⟶ Y) : const X ≫ post f = f ≫ const Y := by
  apply ext
  intro t
  rw [Category.assoc,post_at,← Category.assoc,const_at,Category.id_comp,
    Category.assoc,const_at,Category.comp_id]
end SeqPaths

theorem stableComp {X Y Z : Seq.{0}} {f : X ⟶ Y} {g : Y ⟶ Z} (a : W f) (b : W g) :
    W (f ≫ g) := by
  apply stableOfIso
  have : IsIso (L.map f) := W.Q_inverts _ a
  have : IsIso (L.map g) := W.Q_inverts _ b
  rw [L.map_comp]
  infer_instance

/-- The backward square is strict. The forward square comes with a specified
homotopy, recorded before passing to any localization. -/
structure Comparison (X Y : OrderedSmash.Chain) where
  a : ∀ n, X.node n ⟶ Y.node n
  weak : ∀ n, W (a n)
  b : ∀ n, X.edge n ⟶ Y.edge n
  edgeWeak : ∀ n, W (b n)
  back : ∀ n, X.back n ≫ a n = b n ≫ Y.back n
  homotopy : ∀ n, X.edge n ⟶ SeqPaths.paths (Y.node (n+1))
  start : ∀ n, homotopy n ≫ SeqPaths.atT _ 0 = X.forth n ≫ a (n+1)
  finish : ∀ n, homotopy n ≫ SeqPaths.atT _ 1 = b n ≫ Y.forth n

namespace Comparison
open SeqPaths
variable {X Y X' Y' : OrderedSmash.Chain} (C : Comparison X Y)

def startChain : OrderedSmash.Chain where
  node := Y.node
  edge := X.edge
  back n := X.back n ≫ C.a n
  forth n := X.forth n ≫ C.a (n+1)
  weak n := stableComp (X.weak n) (C.weak n)

def pathChain : OrderedSmash.Chain where
  node n := paths (Y.node n)
  edge := X.edge
  back n := (X.back n ≫ C.a n) ≫ SeqPaths.const _
  forth := C.homotopy
  weak n := stableComp (stableComp (X.weak n) (C.weak n)) (constWeak _)

def enter : X ⟶ C.startChain where
  node := C.a
  edge _ := 𝟙 _
  back _ := (Category.id_comp _).symm
  forth _ := (Category.id_comp _).symm

def zero : C.pathChain ⟶ C.startChain where
  node n := atT (Y.node n) 0
  edge _ := 𝟙 _
  back n := by simp only [pathChain,startChain,Category.assoc,const_at,Category.comp_id,Category.id_comp]
  forth n := (C.start n).trans (Category.id_comp _).symm

def one : C.pathChain ⟶ Y where
  node n := atT (Y.node n) 1
  edge := C.b
  back n := by simp only [pathChain,Category.assoc,const_at,Category.comp_id,C.back]
  forth := C.finish

def invert {A B : OrderedSmash.Chain} (f : A ⟶ B) (h : Spans.pointwise W f) :
    loc.obj A ≅ loc.obj B :=
  have : IsIso (loc.map f) := (Spans.pointwise W).Q_inverts f h
  asIso (loc.map f)

def iso : loc.obj X ≅ loc.obj Y :=
  invert C.enter ⟨C.weak,fun _ => stableId _⟩ ≪≫
    (invert C.zero ⟨fun _ => evalWeak _ _,fun _ => stableId _⟩).symm ≪≫
    invert C.one ⟨fun _ => evalWeak _ _,C.edgeWeak⟩

theorem ev_map {A B : OrderedSmash.Chain} (f : A ⟶ B) (n : ℕ) :
    (Spans.ev W n).map (loc.map f) = L.map (f.node n) := by
  unfold Spans.ev loc
  rw [Spans.lift_map]
  rfl

theorem evaluates (n : ℕ) : (Spans.ev W n).map C.iso.hom = L.map (C.a n) := by
  let j := invert C.zero ⟨fun _ => evalWeak _ _,fun _ => stableId _⟩
  have e : (Spans.ev W n).map (loc.map C.one) = (Spans.ev W n).map j.hom := by
    change _ = (Spans.ev W n).map (loc.map C.zero)
    rw [ev_map,ev_map]
    exact (evalEq _).symm
  change (Spans.ev W n).map (loc.map C.enter ≫ j.inv ≫ loc.map C.one) = _
  rw [CategoryTheory.Functor.map_comp,CategoryTheory.Functor.map_comp,e,
    ← CategoryTheory.Functor.map_comp,j.inv_hom_id,CategoryTheory.Functor.map_id,
    Category.comp_id,ev_map]
  rfl

variable (D : Comparison X' Y') (f : X ⟶ X') (g : Y ⟶ Y')
  (ha : ∀ n, f.node n ≫ D.a n = C.a n ≫ g.node n)
  (hb : ∀ n, f.edge n ≫ D.b n = C.b n ≫ g.edge n)
  (hh : ∀ n, f.edge n ≫ D.homotopy n = C.homotopy n ≫ post (g.node (n+1)))

include ha hb hh in
theorem natural : loc.map f ≫ D.iso.hom = C.iso.hom ≫ loc.map g := by
  let m : C.startChain ⟶ D.startChain := {
    node := g.node
    edge := f.edge
    back := fun n => by
      simp only [startChain,Category.assoc,← ha]
      rw [← Category.assoc,f.back,Category.assoc]
    forth := fun n => by
      simp only [startChain,Category.assoc,← ha]
      rw [← Category.assoc,f.forth,Category.assoc] }
  let l : C.pathChain ⟶ D.pathChain := {
    node := fun n => post (g.node n)
    edge := f.edge
    back := fun n => by
      simp only [pathChain,Category.assoc,const_post]
      rw [← Category.assoc (C.a n),← ha,← Category.assoc,← Category.assoc,f.back]
      simp only [Category.assoc]
    forth := fun n => (hh n).symm }
  have r : f ≫ D.enter = C.enter ≫ m := by
    apply Spans.Hom.ext
    · exact funext ha
    · funext n
      exact (Category.comp_id _).trans (Category.id_comp _).symm
  have s : l ≫ D.zero = C.zero ≫ m := by
    apply Spans.Hom.ext
    · exact funext fun n => post_at (g.node n) 0
    · funext n
      exact (Category.comp_id _).trans (Category.id_comp _).symm
  have t : l ≫ D.one = C.one ≫ g := by
    apply Spans.Hom.ext
    · exact funext fun n => post_at (g.node n) 1
    · exact funext hb
  let j := invert C.zero ⟨fun _ => evalWeak _ _,fun _ => stableId _⟩
  let k := invert D.zero ⟨fun _ => evalWeak _ _,fun _ => stableId _⟩
  have u : loc.map m ≫ k.inv = j.inv ≫ loc.map l := by
    apply (cancel_mono k.hom).mp
    rw [Category.assoc,k.inv_hom_id,Category.comp_id,Category.assoc]
    change loc.map m = j.inv ≫ loc.map l ≫ loc.map D.zero
    rw [← loc.map_comp,s,loc.map_comp]
    exact (j.inv_hom_id_assoc _).symm
  change loc.map f ≫ loc.map D.enter ≫ k.inv ≫ loc.map D.one =
    (loc.map C.enter ≫ j.inv ≫ loc.map C.one) ≫ loc.map g
  rw [← Category.assoc,← loc.map_comp,r,loc.map_comp,Category.assoc,
    ← Category.assoc (loc.map m),u,Category.assoc,← loc.map_comp,t,loc.map_comp]
  simp only [Category.assoc]

end Comparison

namespace Replacement
open P202.Topology
variable {B : BU} {P Q S T : Base B}

/-- A point together with a path ending at its given class. We classify
the pair by the other endpoint, allowing the placement to move. -/
abbrev Space (P : Base B) := {x : P.X × C(I,B.Space) // x.2 1 = P.f x.1}

def obj (P : Base B) : Base B := by
  letI : T2Space B.Space := B.tower.cw.hausdorff
  exact ⟨Space P,⟨fun x => x.val.2 0,(continuous_snd.comp continuous_subtype_val).eval_const 0⟩⟩

def lift (u : Over P Q) : Over (obj P) (obj Q) where
  g := ⟨fun x => ⟨(u.g x.val.1,x.val.2),x.property.trans (u.over _).symm⟩,
    ((u.g.continuous.comp continuous_subtype_val.fst).prodMk continuous_subtype_val.snd).subtype_mk _⟩
  «over» _ := rfl

def includeBase (P : Base B) : Over P (obj P) where
  g := ⟨fun x => ⟨(x,.const I (P.f x)),rfl⟩,
    (continuous_id.prodMk (ContinuousMap.continuous_const'.comp P.f.continuous)).subtype_mk _⟩
  «over» _ := rfl

def forgetBase (P : Base B) : C((obj P).X,P.X) :=
  ⟨fun x => x.val.1,continuous_subtype_val.fst⟩

theorem weak (P : Base B) : HPi.Spec.weakEquivalence (includeBase P).g := by
  let h : C((I × Space P) × I,B.Space) :=
    ⟨fun z => z.1.2.val.2 (max z.1.1 z.2),
      (continuous_subtype_val.snd.comp continuous_fst.snd).eval
        (continuous_fst.fst.max continuous_snd)⟩
  have e (x : I × Space P) : h.curry x 1 = P.f x.2.val.1 := by
    change x.2.val.2 (max x.1 1) = _
    rw [max_eq_right unitInterval.le_one']
    exact x.2.property
  have a : P202Specs.Topology.IsWeakHomotopyEquivalence (forgetBase P) := by
    apply weakHomotopyEquivalence_of_deformation _ (includeBase P).g (fun _ => rfl)
    refine ⟨⟨fun x => ⟨(x.2.val.1,h.curry x),e x⟩,
      ((continuous_subtype_val.fst.comp continuous_snd).prodMk h.curry.continuous).subtype_mk _⟩,?_,?_⟩
    · intro x
      exact Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun t =>
        congrArg x.val.2 (max_eq_right unitInterval.nonneg')))
    · intro x
      exact Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun t =>
        (congrArg x.val.2 (max_eq_left unitInterval.le_one')).trans x.property))
  exact weakHomotopyEquivalence_of_comp _ _ a
    (homeomorph_weakHomotopyEquivalence (Homeomorph.refl P.X))

variable {F : BottSystem B} {z : C(P.X × Q.X,B.Space)}
    (d : ContinuousMap.Homotopy z (box F P Q).f)

def track : Over (pathBase d.toContinuousMap) (obj (box F P Q)) := by
  let h : C((I × P.X × Q.X) × I,B.Space) :=
    ⟨fun x => d (max x.1.1 x.2,x.1.2),d.continuous.comp
      ((continuous_fst.fst.max continuous_snd).prodMk continuous_fst.snd)⟩
  have e (x : I × P.X × Q.X) : h.curry x 1 = (box F P Q).f x.2 := by
    change d (max x.1 1,x.2) = _
    rw [max_eq_right unitInterval.le_one']
    exact d.map_one_left _
  refine ⟨⟨fun x => ⟨(x.2,h.curry x),e x⟩,
    (continuous_snd.prodMk h.curry.continuous).subtype_mk _⟩,?_⟩
  intro x
  change d (max x.1 0,x.2) = d (x.1,x.2)
  rw [max_eq_left unitInterval.nonneg']

def placed : Over (target P Q z) (obj (box F P Q)) := (firstFace d).thenMap (track d)

theorem ends : (lastFace d).thenMap (track d) = includeBase (box F P Q) := by
  apply overExt
  intro x
  refine Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun t => ?_))
  change d (max 1 t,x) = (box F P Q).f x
  rw [max_eq_left unitInterval.le_one']
  exact d.map_one_left _

variable (M : Realization B)
theorem includeWeak (w : M.Invariance) (P : Base B) :
    W (M.map (includeBase P)) := stableOfIso _ (w _ (weak P))

theorem trackWeak (w : M.Invariance) : IsIso (M.arrow (track d)) := by
  have : IsIso (M.arrow (lastFace d)) := w _ (sectionWeak _ 1)
  have : IsIso (M.arrow (lastFace d) ≫ M.arrow (track d)) := by
    unfold Realization.arrow
    rw [← L.map_comp,← M.compose,ends]
    exact w _ (weak _)
  exact IsIso.of_isIso_comp_left (M.arrow (lastFace d)) _

theorem placedWeak (w : M.Invariance) : W (M.map (placed d)) := by
  apply stableOfIso
  rw [placed,M.compose,L.map_comp]
  have : IsIso (L.map (M.map (firstFace d))) := w _ (sectionWeak _ 0)
  have : IsIso (L.map (M.map (track d))) := trackWeak d M w
  infer_instance

theorem faces (w : M.Invariance) {X : Seq.{0}}
    (p : X ⟶ (M.obj (target P Q z)).E) (e : L.obj X ⟶ M.T (box F P Q))
    (h : e ≫ M.arrow (includeBase _) = L.map (p ≫ M.map (placed d))) :
    e ≫ M.arrow (lastFace d) = L.map p ≫ M.arrow (firstFace d) := by
  have := trackWeak d M w
  apply (cancel_mono (M.arrow (track d))).mp
  unfold Realization.arrow at *
  rw [Category.assoc,Category.assoc,← L.map_comp,← L.map_comp,
    ← M.compose,← M.compose,ends,h,L.map_comp]
  rfl

variable (F) (E : Exhaustion B)
abbrev stage (P Q : Base B) (n : ℕ) := box F (part E P ⟨n⟩) (part E Q ⟨n⟩)
def model (P Q : Base B) : OrderedSmash.Chain where
  node n := (M.obj (obj (stage F E P Q n))).E
  edge n := (M.obj (obj (stage F E P Q n))).E
  back _ := 𝟙 _
  forth n := M.map (lift (boxMap F (grow E P (leNext n)) (grow E Q (leNext n))))
  weak _ := stableId _

def along (u : Over P S) (v : Over Q T) :
    model F M E P Q ⟶ model F M E S T where
  node n := M.map (lift (boxMap F (Filtration.push E u ⟨n⟩) (Filtration.push E v ⟨n⟩)))
  edge n := M.map (lift (boxMap F (Filtration.push E u ⟨n⟩) (Filtration.push E v ⟨n⟩)))
  back _ := by simp [model]
  forth _ := by
    simp only [model,← M.compose]
    rfl

def inclusion (P Q : Base B) : boxes F M E P Q ⟶ model F M E P Q where
  node n := M.map (includeBase (stage F E P Q n))
  edge n := M.map (includeBase (stage F E P Q n))
  back _ := by simp [model,boxes]
  forth _ := by
    simp only [model,boxes,← M.compose]
    apply congrArg M.map
    exact overExt fun x => Subtype.ext (Prod.ext rfl
      (ContinuousMap.ext fun _ => (boxMap F _ _).over x))

theorem inclusion_natural (u : Over P S) (v : Over Q T) :
    boxesMap F M E u v ≫ inclusion F M E S T =
      inclusion F M E P Q ≫ along F M E u v := by
  have h {P Q : Base B} (f : Over P Q) :
      M.map f ≫ M.map (includeBase Q) = M.map (includeBase P) ≫ M.map (lift f) := by
    rw [← M.compose,← M.compose]
    exact congrArg M.map (overExt fun x => Subtype.ext
      (Prod.ext rfl (ContinuousMap.ext fun _ => f.over x)))
  apply Spans.Hom.ext <;> exact funext fun n => h (boxMap F
    (Filtration.push E u ⟨n⟩) (Filtration.push E v ⟨n⟩))

def iso (w : M.Invariance) (P Q : Base B) :
    loc.obj (boxes F M E P Q) ≅ loc.obj (model F M E P Q) :=
  Comparison.invert (inclusion F M E P Q)
    ⟨fun _ => includeWeak M w _,fun _ => includeWeak M w _⟩

theorem iso_natural (w : M.Invariance) (u : Over P S) (v : Over Q T) :
    loc.map (along F M E u v) ≫ (iso F M E w S T).inv =
      (iso F M E w P Q).inv ≫ loc.map (boxesMap F M E u v) := by
  apply (cancel_mono (iso F M E w S T).hom).mp
  rw [Category.assoc,Iso.inv_hom_id,Category.comp_id,Category.assoc]
  change _ = _ ≫ loc.map _ ≫ loc.map (inclusion F M E S T)
  rw [← loc.map_comp,inclusion_natural,loc.map_comp]
  exact ((iso F M E w P Q).inv_hom_id_assoc _).symm

end Replacement

namespace Transition
open Replacement
variable {B : BU} {F : BottSystem B} {M : Realization B} {E : Exhaustion B}
  {R : ThomRingSpec.Ring M.A} {P Q S T : Base B} {r : ℕ}
  {X Y : Seq.{0}}

def atRank (M : Realization B) (P : Base B) (r : ℕ) :=
  castSpace ((M.obj P).stages r).1.symm

theorem atRank_map (M : Realization B) (u : Over P Q) (r : ℕ) (x : level P M.A r) :
    (M.map u).hom.level (2*r) (atRank M P r x) =
      atRank M Q r (component M u r x) :=
  moveAlong ((M.obj P).stages r).1 ((M.obj Q).stages r).1 (M.formula u r).choose_spec.1 x

variable (c : ChartsAt F M E R)
abbrev portion (E : Exhaustion B) (P : Base B) (n : ℕ) := part E P ⟨n⟩
abbrev degree (n : ℕ) := c.rank ⟨n⟩
abbrev place (P Q : Base B) (n : ℕ) :=
  (c.z ⟨n⟩).comp (onPair (classify E P ⟨n⟩) (classify E Q ⟨n⟩))
abbrev placedBase (P Q : Base B) (n : ℕ) :=
  target (portion E P n) (portion E Q n) (place c P Q n)
abbrev route (P Q : Base B) (n : ℕ) :=
  restrictSum (c.path ⟨n⟩) (classify E P ⟨n⟩) (classify E Q ⟨n⟩)
abbrev dest (F : BottSystem B) (E : Exhaustion B) (P Q : Base B) (n : ℕ) :=
  Replacement.obj (stage F E P Q n)
abbrev onBase (F : BottSystem B) (E : Exhaustion B)
    (u : Over P S) (v : Over Q T) (n : ℕ) :=
  Replacement.lift (boxMap F (Filtration.push E u ⟨n⟩) (Filtration.push E v ⟨n⟩))
abbrev advance (F : BottSystem B) (E : Exhaustion B) (P Q : Base B) (n : ℕ) :=
  Replacement.lift (boxMap F (grow E P (leNext n)) (grow E Q (leNext n)))

theorem placement (P Q : Base B) (n : ℕ) :
    Placed R (portion E P n) (portion E Q n) (degree c n) (degree c n) (place c P Q n) :=
  Placed.pull _ _ (c.placed ⟨n⟩)

abbrev input (M : Realization B) (E : Exhaustion B) (P Q : Base B) (n r : ℕ) :=
  Block.source (portion E P n) (portion E Q n) M.A r r

def product (P Q : Base B) (n : ℕ) :
    BasedMap (input M E P Q n (degree c n))
      (level (dest F E P Q n) M.A (degree c n + degree c n)) :=
  (component M (placed (route c P Q n)) _).comp (smashPair (placement c P Q n).compatible)

theorem classify_push (E : Exhaustion B) (u : Over P S) (n : ℕ) :
    (Filtration.push E u ⟨n⟩).thenMap (classify E S ⟨n⟩) = classify E P ⟨n⟩ :=
  overExt fun x => Subtype.ext (u.over x.val)

theorem product_natural (u : Over P S) (v : Over Q T) (n : ℕ)
    (x : level (portion E P n) M.A (degree c n))
    (y : level (portion E Q n) M.A (degree c n)) :
    component M (onBase F E u v n) _
      (product c P Q n (pair M _ _ _ x y)) =
    product c S T n (pair M _ _ _ (evenMap M (Filtration.push E u ⟨n⟩) _ x)
      (evenMap M (Filtration.push E v ⟨n⟩) _ y)) := by
  let a := Filtration.push E u ⟨n⟩
  let b := Filtration.push E v ⟨n⟩
  have hz : (place c S T n).comp (onPair a b) = place c P Q n := by
    change (c.z ⟨n⟩).comp (onPair (a.thenMap (classify E S ⟨n⟩))
      (b.thenMap (classify E T ⟨n⟩))) = _
    unfold a b
    rw [classify_push,classify_push]
  let l : Over (placedBase c P Q n) (placedBase c S T n) :=
    ⟨onPair a b,DFunLike.congr_fun hz⟩
  have sq : (placed (route c P Q n)).thenMap (onBase F E u v n) =
      l.thenMap (placed (route c S T n)) := by
    apply overExt
    intro z
    refine Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun t => ?_))
    exact congrArg (fun q => c.path ⟨n⟩ (max 0 t,q)) (Prod.ext
      (Subtype.ext (u.over z.1.val).symm) (Subtype.ext (v.over z.2.val).symm))
  have comp {P Q S : Base B} (a : Over P Q) (b : Over Q S) (r : ℕ) :
      (component M b r).comp (component M a r) = component M (a.thenMap b) r := by
    refine acts_unique ?_ (componentActs M _ _)
    intro x y h
    obtain ⟨h',e⟩ := componentActs M a r x y h
    obtain ⟨h'',e'⟩ := componentActs M b r _ _ h'
    exact ⟨h'',(congrArg (component M b r) e).trans e'⟩
  let r := degree c n
  change ((component M (onBase F E u v n) (r+r)).comp
    (component M (placed (route c P Q n)) (r+r))) (Block.pair (placement c P Q n).compatible x y) = _
  rw [comp,sq,← comp]
  exact congrArg (component M (placed (route c S T n)) (r+r))
    (Block.natural (placement c P Q n).compatible (placement c S T n).compatible
      a b l (fun _ _ => rfl) (componentActs M a r) (componentActs M b r)
        (componentActs M l _) x y)

structure Nodes (X : OrderedSmash M E c.rank) where
  p : ∀ P Q n, (X.chain P Q).node n ⟶ (M.obj (placedBase c P Q n)).E
  weak : ∀ P Q n, W (p P Q n)
  gen : ∀ P Q n, ((p P Q n).hom.level _).comp (X.node P Q n).gen =
    (atRank M (placedBase c P Q n) _).comp (smashPair (placement c P Q n).compatible)

theorem nodesExist : ∃ X : OrderedSmash M E c.rank, Nonempty (Nodes c X) := by
  choose D p h e using fun (P Q : Base B) (n : ℕ) =>
    spanAt ((c.pres _).pull (classify E P ⟨n⟩)) ((c.pres _).pull (classify E Q ⟨n⟩))
      ((c.sum _).pull (mapTarget (classify E P ⟨n⟩) (classify E Q ⟨n⟩) _))
      (placement c P Q n) (degree c (n+1)) (c.increasing.monotone (leNext n))
  exact ⟨assemble M E c.rank D c.increasing c.pres,⟨⟨p,h,e⟩⟩⟩

variable {c} {X : OrderedSmash M E c.rank} (N : Nodes c X)
def Nodes.node (P Q : Base B) (n : ℕ) :
    (X.chain P Q).node n ⟶ (M.obj (dest F E P Q n)).E :=
  N.p P Q n ≫ M.map (placed (route c P Q n))

theorem Nodes.value (P Q : Base B) (n : ℕ) (x : input M E P Q n (degree c n)) :
    (N.node P Q n).hom.level _ ((X.node P Q n).gen x) =
      atRank M _ _ (product c P Q n x) := by
  let m := 2*(degree c n + degree c n)
  have h := congrArg (fun a : BasedMap (input M E P Q n (degree c n))
    ((M.obj (placedBase c P Q n)).E.obj.stage m) => a x) (N.gen P Q n)
  exact (congrArg ((M.map (placed (route c P Q n))).hom.level m) h).trans
    (atRank_map M _ _ _)

theorem Nodes.natural (u : Over P S) (v : Over Q T) (n : ℕ) :
    (X.map u v).node n ≫ N.node S T n =
      N.node P Q n ≫ M.map (onBase F E u v n) := by
  apply free_ext (X.node P Q n)
  intro x y
  let z := pair M (portion E P n) (portion E Q n) (degree c n) x y
  change (N.node S T n).hom.level _ ((X.map u v).node n |>.hom.level _
    ((X.node P Q n).gen z)) =
    (M.map (onBase F E u v n)).hom.level _ ((N.node P Q n).hom.level _ ((X.node P Q n).gen z))
  unfold z
  rw [X.onNode u v n x y,N.value,N.value,atRank_map,product_natural]

/-- At the new rank the old product has the added right lines inside
the added left lines. The dimension alignment is explicit. -/
def raised {U : Base B} (M : Realization B) (a b k : ℕ) (h : a+k = b)
    (t u : Times) (x : level U M.A (a+a)) : level U M.A (b+b) :=
  castSpace (congrArg (level U M.A) (show a+a+k+k = b+b by omega))
    (raiseBy (M.obj U) (a+a+k) t (raiseBy (M.obj U) (a+a) u x k) k)

theorem align {U : Base B} (M : Realization B) {a b : ℕ} (e : a = b)
    (x : level U M.A a) :
    castSpace (congrArg (M.obj U).E.obj.stage (congrArg (2*·) e)) (atRank M U a x) =
      atRank M U b (castSpace (congrArg (level U M.A) e) x) := by
  subst b
  rfl

theorem raised_stage {U : Base B} (M : Realization B) (a b k : ℕ) (h : a+k = b)
    (t u : Times) (x : level U M.A (a+a)) :
    let Y := (M.obj U).E
    castSpace (congrArg Y.obj.stage (show 2*(a+a+k+k) = 2*(b+b) by omega))
      (up Y (a+a+k) t (up Y (a+a) u (atRank M U (a+a) x) k) k) =
    atRank M U _ (raised M a b k h t u x) := by
  dsimp only [atRank]
  rw [up_stage (M.obj U),up_stage (M.obj U)]
  exact align M (U := U) (show a+a+k+k = b+b by omega) _

abbrev double (c : ChartsAt F M E R) (n : ℕ) := degree c n + degree c n
abbrev upper (c : ChartsAt F M E R) (P Q : Base B) (n : ℕ) :=
  input M E P Q n (degree c (n+1))
abbrev out (c : ChartsAt F M E R) (P Q : Base B) (n : ℕ) :=
  level (dest F E P Q n) M.A (double c n)

structure Rotation (c : ChartsAt F M E R) where
  m : ∀ P Q n, I → BasedMap (upper c P Q n) (out c P Q (n+1))
  cont : ∀ P Q n, Continuous (fun z : upper c P Q n × I => m P Q n z.2 z.1)
  start : ∀ P Q n x, m P Q n 0 x = product c P Q (n+1)
    (send M (grow E P (leNext n)) (grow E Q (leNext n)) (degree c (n+1)) x)
  finish : ∀ P Q n k (h : degree c n + k = degree c (n+1)) t u x y,
    m P Q n 1 (castSpace (congrArg (input M E P Q n) h)
      (pair M (portion E P n) (portion E Q n) (degree c n+k)
        (raiseBy (M.obj (portion E P n)) (degree c n) t x k)
        (raiseBy (M.obj (portion E Q n)) (degree c n) u y k))) =
    component M (advance F E P Q n) _ (raised M (degree c n) _ k h t u
      (product c P Q n (pair M (portion E P n) (portion E Q n) (degree c n) x y)))
  natural : ∀ {P Q S T} (u : Over P S) (v : Over Q T) n t x,
    m S T n t (send M (Filtration.push E u ⟨n⟩) (Filtration.push E v ⟨n⟩)
      (degree c (n+1)) x) =
      component M (onBase F E u v (n+1)) _ (m P Q n t x)

theorem pair_surj {r s : ℕ} (M : Realization B)
    (hp : Presented P r) (hq : Presented Q r) (h : r ≤ s)
    (v : Block.source P Q M.A s s) :
    ∃ (k : ℕ) (e : r+k = s) (t u : Times), ∃ x y,
      v = castSpace (congrArg (fun l => Block.source P Q M.A l l) e)
        (pair M P Q (r+k) (raiseBy (M.obj P) r t x k) (raiseBy (M.obj Q) r u y k)) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rcases v with ⟨a,b⟩
  obtain ⟨t,x,rfl⟩ := raiseOnto (M.obj P) hp k a
  obtain ⟨u,y,rfl⟩ := raiseOnto (M.obj Q) hq k b
  exact ⟨k,rfl,t,u,x,y,rfl⟩

namespace Rotation
open SeqPaths
variable (H : Rotation c) (X : OrderedSmash M E c.rank)

def lift (P Q : Base B) (n : ℕ) :
    BasedMap (upper c P Q n)
      ((paths (M.obj (dest F E P Q (n+1))).E).obj.stage (2*double c (n+1))) :=
  LevelModel.liftBased (X.edge P Q n).cg
    (fun t => (atRank M (dest F E P Q (n+1)) _).comp (H.m P Q n t))
    ((atRank M (dest F E P Q (n+1)) _).hom.continuous.comp (H.cont P Q n))

def extend (P Q : Base B) (n : ℕ) :
    (X.chain P Q).edge n ⟶ paths (M.obj (dest F E P Q (n+1))).E :=
  (((X.edge P Q n).free (paths (M.obj (dest F E P Q (n+1))).E)).surjective
    (H.lift X P Q n)).choose

theorem eval (P Q : Base B) (n : ℕ) (t : I) (x : upper c P Q n) :
    (H.extend X P Q n ≫ atT _ t).hom.level _ ((X.edge P Q n).gen x) =
    atRank M _ _ (H.m P Q n t x) := by
  let Y := (M.obj (dest F E P Q (n+1))).E
  let m := 2*double c (n+1)
  exact congrArg (fun f : BasedMap (upper c P Q n) ((paths Y).obj.stage m) =>
    (atT Y t).hom.level m (f x))
    (((X.edge P Q n).free (paths Y)).surjective (H.lift X P Q n)).choose_spec

theorem extend_natural (u : Over P S) (v : Over Q T) (n : ℕ) :
    (X.map u v).edge n ≫ H.extend X S T n =
      H.extend X P Q n ≫ post (M.map (onBase F E u v (n+1))) := by
  apply SeqPaths.ext
  intro t
  rw [Category.assoc,Category.assoc,post_at,← Category.assoc (H.extend X P Q n)]
  apply free_ext (X.edge P Q n)
  intro x y
  let z := pair M (portion E P n) (portion E Q n) (degree c (n+1)) x y
  change (H.extend X S T n ≫ atT _ t).hom.level _
      (((X.map u v).edge n).hom.level _ ((X.edge P Q n).gen z)) =
    (M.map (onBase F E u v (n+1))).hom.level _
      ((H.extend X P Q n ≫ atT _ t).hom.level _ ((X.edge P Q n).gen z))
  unfold z
  rw [X.onEdge u v n x y,H.eval,H.eval,atRank_map]
  exact congrArg (atRank M _ _) (H.natural u v n t z)
end Rotation

namespace Nodes
open SeqPaths
variable (H : Rotation c)

theorem start (P Q : Base B) (n : ℕ) :
    H.extend X P Q n ≫ atT _ 0 = (X.chain P Q).forth n ≫ N.node P Q (n+1) := by
  apply free_ext (X.edge P Q n)
  intro x y
  change _ = (N.node P Q (n+1)).hom.level _ ((X.chain P Q).forth n |>.hom.level _
    ((X.edge P Q n).gen (pair M _ _ _ x y)))
  rw [H.eval,H.start,X.forth P Q n x y,N.value]
  rfl

theorem finish (P Q : Base B) (n : ℕ) :
    H.extend X P Q n ≫ atT _ 1 =
      ((X.chain P Q).back n ≫ N.node P Q n) ≫ M.map (advance F E P Q n) := by
  apply (X.edge P Q n).free _ |>.injective
  apply BasedMap.ext
  intro z
  obtain ⟨k,h,t,u,x,y,rfl⟩ := pair_surj M ((c.pres _).pull (classify E P ⟨n⟩))
    ((c.pres _).pull (classify E Q ⟨n⟩)) (c.increasing.monotone (leNext n)) z
  let a := degree c n
  let b := degree c (n+1)
  let d := castSpace (congrArg (input M E P Q n) h)
    (pair M (portion E P n) (portion E Q n) (a+k)
      (raiseBy (M.obj (portion E P n)) a t x k) (raiseBy (M.obj (portion E Q n)) a u y k))
  change (H.extend X P Q n ≫ atT _ 1).hom.level _ ((X.edge P Q n).gen d) =
    (M.map (advance F E P Q n)).hom.level _ ((N.node P Q n).hom.level _
      (((X.chain P Q).back n).hom.level _ ((X.edge P Q n).gen d)))
  have e : 2*(a+a+k+k) = 2*(b+b) := by unfold a b degree; omega
  have he := X.back P Q n k h t u x y
  rw [H.eval]
  have j := H.finish P Q n k h t u x y
  unfold d a
  erw [j,he,map_cast (N.node P Q n) e,map_up,map_up,N.value]
  erw [raised_stage M (U := dest F E P Q n) a b k h t u,atRank_map]

theorem nodeWeak (w : M.Invariance) (P Q : Base B) (n : ℕ) : W (N.node P Q n) :=
  stableComp (N.weak P Q n) (placedWeak _ M w)

def compare (w : M.Invariance) (P Q : Base B) :
    OrderedSmash.Comparison (X.chain P Q) (model F M E P Q) where
  a := N.node P Q
  weak := N.nodeWeak w P Q
  b n := (X.chain P Q).back n ≫ N.node P Q n
  edgeWeak n := stableComp ((X.chain P Q).weak n) (N.nodeWeak w P Q n)
  back _ := (Category.comp_id _).symm
  homotopy := H.extend X P Q
  start := N.start H P Q
  finish := N.finish H P Q

theorem compare_natural (w : M.Invariance) (u : Over P S) (v : Over Q T) :
    loc.map (X.map u v) ≫ (N.compare H w S T).iso.hom =
      (N.compare H w P Q).iso.hom ≫ loc.map (along F M E u v) := by
  refine Comparison.natural _ _ _ _ (N.natural u v) ?_ (H.extend_natural X u v)
  intro n
  change (X.map u v).edge n ≫ (X.chain S T).back n ≫ N.node S T n =
    ((X.chain P Q).back n ≫ N.node P Q n) ≫ M.map (onBase F E u v n)
  rw [← Category.assoc,← (X.map u v).back,Category.assoc,N.natural,Category.assoc]

def geometry (w : M.Invariance) : Geometry F M E c X where
  iso P Q := (N.compare H w P Q).iso ≪≫ (Replacement.iso F M E w P Q).symm
  natural u v := by
    dsimp only [Iso.trans_hom,Iso.symm_hom]
    rw [← Category.assoc,N.compare_natural,Category.assoc,Replacement.iso_natural,
      Category.assoc]
  formula P Q n := by
    refine ⟨smashPair (placement c P Q n).compatible,N.p P Q n,?_,N.gen P Q n,?_⟩
    · exact fun x y a b ha hb => ⟨(placement c P Q n).compatible x y a b ha hb,rfl⟩
    apply faces _ M w
    let j := Replacement.iso F M E w P Q
    have q : (Spans.ev W n).map j.hom = M.arrow (includeBase (stage F E P Q n)) :=
      Comparison.ev_map (inclusion F M E P Q) n
    change (Spans.ev W n).map ((N.compare H w P Q).iso.hom ≫ j.inv) ≫
      M.arrow (includeBase (stage F E P Q n)) = _
    rw [← q,← CategoryTheory.Functor.map_comp,Category.assoc,j.inv_hom_id,
      Category.comp_id,Comparison.evaluates]
    rfl
end Nodes

theorem geometryOfRotation (w : M.Invariance) (H : Rotation c) :
    ∃ X : OrderedSmash M E c.rank, Nonempty (Geometry F M E c X) := by
  obtain ⟨X,⟨N⟩⟩ := nodesExist c
  exact ⟨X,⟨N.geometry H w⟩⟩

end Transition

theorem ofRotations
    (h : ∀ {B : BU} (F : BottSystem B) (M : Realization B), M.Invariance →
      ∀ (E : Exhaustion B) (R : ThomRingSpec.Ring M.A),
      ThomRingSpec.comparison R → ThomRingSpec.swapHomotopy R →
      ∃ c : ChartsAt F M E R, Nonempty (Transition.Rotation c)) : smashGeometrySpec := by
  intro B F M w E
  obtain ⟨R,_,_,_,_,co,sw,_⟩ := Block.stabilized F M w
  obtain ⟨c,⟨H⟩⟩ := h F M w E R co sw
  obtain ⟨X,k⟩ := Transition.geometryOfRotation w H
  exact ⟨R,c,X,co,sw,k⟩
end IndexGeometry.TOP05.ThomFunctor.Exterior.OrderedSmash

namespace IndexGeometry.TOP05.ThomFunctor.Exterior.OrderedSmash.Transition
open BottSpaceSpec ThomFunctorSpec OrthogonalSpec Block Filtration Filtration.Reedy Replacement
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {B : BU} {F : BottSystem B} {M : Realization B} {E : Exhaustion B}
  {R : ThomRingSpec.Ring M.A} {P Q S T : Base B} {r : ℕ}

theorem raise_mk (M : Realization B) (r : ℕ) (t : Times) (p : P.X) (a : M.A.level r)
    (h : Supports P M.A r p a) (k : ℕ) :
    ∃ h', raiseBy (M.obj P) r t (ThomFunctorSpec.mk P M.A r p a h) k =
      ThomFunctorSpec.mk P M.A _ p (addLines M r t a k) h' := by
  let U : Base B := ⟨Unit,.const _ (P.f p)⟩
  let l : Over U P := ⟨.const _ p,fun _ => rfl⟩
  let x := ThomFunctorSpec.mk U M.A r () a h
  obtain ⟨_,e⟩ := componentActs M l r () a h
  have q : component M l r x = ThomFunctorSpec.mk P M.A r p a h := e
  rw [← q,← componentRaise]
  have v : vector U _ _ (raiseBy (M.obj U) r t x k) = addLines M r t a k :=
    raiseProjection M r t x k
  rcases levelCases (raiseBy (M.obj U) r t x k) with h0|⟨b,y,hy,h1⟩
  · rw [h0,BasedMap.point_eq] at v
    rw [h0,BasedMap.point_eq]
    have hv : addLines M r t a k = M.A.pt _ := v.symm
    exact ⟨.inl hv,(q_pt (z := .inl ⟨(p,addLines M r t a k),.inl hv⟩) hv).symm⟩
  · rw [h1] at v ⊢
    change y = _ at v
    subst y
    exact componentActs M l _ b _ hy

theorem cast_mk {A : ThomLevels.Utower} {r s : ℕ} (e : r = s)
    (p : P.X) (a : A.level r) (h : Supports P A r p a) :
    ∃ h', castSpace (congrArg (level P A) e) (ThomFunctorSpec.mk P A r p a h) =
      ThomFunctorSpec.mk P A s p (castSpace (congrArg A.level e) a) h' := by
  subst s
  exact ⟨h,rfl⟩

theorem raised_mk (M : Realization B) (a b k : ℕ) (h : a+k = b)
    (t u : Times) (p : P.X) (v : M.A.level (a+a)) (hv : Supports P M.A (a+a) p v) :
    ∃ h', raised M a b k h t u (ThomFunctorSpec.mk P M.A _ p v hv) =
      ThomFunctorSpec.mk P M.A _ p (added M a b k h t u v) h' := by
  obtain ⟨l,e⟩ := raise_mk M _ u p v hv k
  obtain ⟨j,d⟩ := raise_mk M _ t p _ l k
  unfold raised
  rw [e,d]
  exact cast_mk (by omega) p _ j

abbrev old (E : Exhaustion B) (n : ℕ) := compactBase E ⟨n⟩
abbrev highZ (c : ChartsAt F M E R) (n : ℕ) :=
  (c.z ⟨n+1⟩).comp (onPair (nextCompact E n) (nextCompact E n))

structure Motion (c : ChartsAt F M E R) (n : ℕ) where
  square : C(I × (old E n).X × (old E n).X,C(I,B.Space))
  top : ∀ p, square p 1 = (box F (old E n) (old E n)).f p.2
  left : ∀ p t, square (0,p) t =
    c.path ⟨n+1⟩ (t,onPair (nextCompact E n) (nextCompact E n) p)
  right : ∀ p t, square (1,p) t = c.path ⟨n⟩ (t,p)
  act : C(I × M.A.level (double c (n+1)),M.A.level (double c (n+1)))
  fixed : ∀ t, act (t,M.A.pt _) = M.A.pt _
  initial : ∀ x, act (0,x) = x
  support : ∀ t p v, Supports (target (old E n) (old E n) (highZ c n))
      M.A (double c (n+1)) p v →
    Supports (target (old E n) (old E n)
      ⟨fun q => square (t,q) 0,(square.continuous.comp
        (continuous_const.prodMk continuous_id)).eval_const 0⟩)
      M.A (double c (n+1)) p (act (t,v))
  ordered : let a := degree c n
            let b := degree c (n+1)
            ∀ k (h : a+k = b) t u p q x y,
              Supports (old E n) M.A a p x → Supports (old E n) M.A a q y →
              act (1,R.mul b b (castSpace (congrArg M.A.level h) (addLines M a t x k))
                (castSpace (congrArg M.A.level h) (addLines M a u y k))) =
              added M a b k h t u (R.mul a a x y)

theorem pair_cases {P Q : Base B} (M : Realization B) (r : ℕ)
    (x : Block.source P Q M.A r r) :
    x = (Block.source P Q M.A r r).point ∨
    ∃ p q a b ha hb, x = pair M P Q r (ThomFunctorSpec.mk P M.A r p a ha)
      (ThomFunctorSpec.mk Q M.A r q b hb) := by
  rcases x with ⟨x,y⟩
  rcases levelCases x with rfl|⟨p,a,ha,rfl⟩
  · exact .inl (Quot.sound ⟨.inl rfl,.inl rfl⟩)
  rcases levelCases y with rfl|⟨q,b,hb,rfl⟩
  · exact .inl (Quot.sound ⟨.inr rfl,.inl rfl⟩)
  exact .inr ⟨p,q,a,b,ha,hb,rfl⟩

theorem mk_eq {A : ThomLevels.Utower} {x y : P.X} {a b : A.level r}
    {h : Supports P A r x a} {k : Supports P A r y b} (e : x = y) (f : a = b) :
    ThomFunctorSpec.mk P A r x a h = ThomFunctorSpec.mk P A r y b k := by
  subst y b
  rfl

theorem send_mk (M : Realization B) (u : Over P S) (v : Over Q T) (r : ℕ)
    (p : P.X) (q : Q.X) (a b) (ha : Supports P M.A r p a) (hb : Supports Q M.A r q b) :
    ∃ h k, send M u v r (pair M P Q r (ThomFunctorSpec.mk P M.A r p a ha)
      (ThomFunctorSpec.mk Q M.A r q b hb)) =
      pair M S T r (ThomFunctorSpec.mk S M.A r (u.g p) a h)
        (ThomFunctorSpec.mk T M.A r (v.g q) b k) := by
  obtain ⟨h,e⟩ := componentActs M u r p a ha
  obtain ⟨k,f⟩ := componentActs M v r q b hb
  exact ⟨h,k,congrArg₂ (pair M S T r) e f⟩

variable {c : ChartsAt F M E R} {n : ℕ}
abbrev coordsAt (E : Exhaustion B) (P Q : Base B) (n : ℕ) :=
  onPair (classify E P ⟨n⟩) (classify E Q ⟨n⟩)
abbrev highBase (c : ChartsAt F M E R) (P Q : Base B) (n : ℕ) :=
  target (portion E P n) (portion E Q n) ((highZ c n).comp (coordsAt E P Q n))

theorem highPlaced (c : ChartsAt F M E R) (P Q : Base B) (n : ℕ) :
    Placed R (portion E P n) (portion E Q n) (degree c (n+1)) (degree c (n+1))
      ((highZ c n).comp (coordsAt E P Q n)) :=
  Placed.pull (classify E P ⟨n⟩) (classify E Q ⟨n⟩)
    (Placed.pull (nextCompact E n) (nextCompact E n) (c.placed ⟨n+1⟩))

theorem product_mk (c : ChartsAt F M E R) (P Q : Base B) (n : ℕ)
    (p : (portion E P n).X) (q : (portion E Q n).X) (a b)
    (ha : Supports (portion E P n) M.A (degree c n) p a)
    (hb : Supports (portion E Q n) M.A (degree c n) q b) :
    ∃ h, product c P Q n (pair M _ _ _ (ThomFunctorSpec.mk _ _ _ p a ha)
      (ThomFunctorSpec.mk _ _ _ q b hb)) =
    ThomFunctorSpec.mk (dest F E P Q n) M.A (double c n)
      ((placed (route c P Q n)).g (p,q)) (R.mul _ _ a b) h :=
  componentActs M (placed (route c P Q n)) _ (p,q) _
    ((placement c P Q n).compatible p q a b ha hb)

namespace Motion
variable (H : Motion c n)
def base (P Q : Base B) :
    C(I × (highBase c P Q n).X,(dest F E P Q (n+1)).X) := by
  let j := boxMap F (grow E P (leNext n)) (grow E Q (leNext n))
  let k := coordsAt E P Q n
  have endPt (x : I × (highBase c P Q n).X) : H.square (x.1,k x.2) 1 =
      (stage F E P Q (n+1)).f (j.g x.2) := (H.top _).trans (j.over _).symm
  refine ⟨fun x => ⟨(j.g x.2,H.square (x.1,k x.2)),endPt x⟩,
    ((j.g.continuous.comp continuous_snd).prodMk
      (H.square.continuous.comp (continuous_fst.prodMk (k.continuous.comp continuous_snd)))).subtype_mk endPt⟩

theorem base_start (P Q : Base B) (x : (highBase c P Q n).X) :
    H.base P Q (0,x) = (placed (route c P Q (n+1))).g
      ((grow E P (leNext n)).g x.1,(grow E Q (leNext n)).g x.2) := by
  refine Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun t => ?_))
  exact (H.left (coordsAt E P Q n x) t).trans
    (congrArg (fun s => c.path ⟨n+1⟩ (s,onPair (nextCompact E n) (nextCompact E n) (coordsAt E P Q n x))) (max_eq_right (unitInterval.nonneg' (t := t))).symm)

theorem base_finish (P Q : Base B) (x : (highBase c P Q n).X) :
    H.base P Q (1,x) = (advance F E P Q n).g ((placed (route c P Q n)).g x) := by
  refine Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun t => ?_))
  exact (H.right (coordsAt E P Q n x) t).trans
    (congrArg (fun s => c.path ⟨n⟩ (s,coordsAt E P Q n x)) (max_eq_right (unitInterval.nonneg' (t := t))).symm)

theorem base_natural (u : Over P S) (v : Over Q T) (t : I) (x : (highBase c P Q n).X) :
    H.base S T (t,((Filtration.push E u ⟨n⟩).g x.1,(Filtration.push E v ⟨n⟩).g x.2)) =
      (onBase F E u v (n+1)).g (H.base P Q (t,x)) := by
  refine Subtype.ext (Prod.ext rfl ?_)
  exact congrArg (fun y => H.square (t,y)) (Prod.ext
    (Subtype.ext (u.over x.1.val)) (Subtype.ext (v.over x.2.val)))

theorem supports (P Q : Base B) (t : I) (x : (highBase c P Q n).X) (v)
    (h : Supports (highBase c P Q n) M.A (double c (n+1)) x v) :
    Supports (dest F E P Q (n+1)) M.A (double c (n+1)) (H.base P Q (t,x)) (H.act (t,v)) :=
  H.support t (coordsAt E P Q n x) v h

theorem levelMap (P Q : Base B) :
    ∃ m : I → BasedMap (level (highBase c P Q n) M.A (double c (n+1))) (out c P Q (n+1)),
      Continuous (fun z : level (highBase c P Q n) M.A (double c (n+1)) × I => m z.2 z.1) ∧
      ∀ t x a h, m t (ThomFunctorSpec.mk _ _ _ x a h) =
        ThomFunctorSpec.mk _ _ _ (H.base P Q (t,x)) (H.act (t,a)) (H.supports P Q t x a h) := by
  obtain ⟨m,b,e⟩ := liftLevel (H.base P Q) H.act H.fixed (H.supports P Q)
  exact ⟨fun t => ⟨⟨fun x => m (t,x),m.continuous.comp
    (continuous_const.prodMk continuous_id)⟩,b t⟩,m.continuous.comp continuous_swap,e⟩

def applyPair (P Q : Base B) (t : I) : BasedMap (upper c P Q n) (out c P Q (n+1)) :=
  ((H.levelMap P Q).choose t).comp (smashPair (highPlaced c P Q n).compatible)

theorem apply_mk (P Q : Base B) (t : I) (p : (portion E P n).X) (q : (portion E Q n).X)
    (a b) (ha : Supports (portion E P n) M.A (degree c (n+1)) p a)
    (hb : Supports (portion E Q n) M.A (degree c (n+1)) q b) :
    ∃ h, H.applyPair P Q t (pair M _ _ _ (ThomFunctorSpec.mk _ _ _ p a ha)
      (ThomFunctorSpec.mk _ _ _ q b hb)) =
    ThomFunctorSpec.mk (dest F E P Q (n+1)) M.A (double c (n+1))
      (H.base P Q (t,p,q)) (H.act (t,R.mul _ _ a b)) h :=
  ⟨_,(H.levelMap P Q).choose_spec.2 t (p,q) _
    ((highPlaced c P Q n).compatible p q a b ha hb)⟩

theorem start (P Q : Base B) (x : upper c P Q n) :
    H.applyPair P Q 0 x = product c P Q (n+1)
      (send M (grow E P (leNext n)) (grow E Q (leNext n)) (degree c (n+1)) x) := by
  rcases pair_cases M _ x with rfl|⟨p,q,a,b,ha,hb,rfl⟩
  · rw [BasedMap.point_eq,BasedMap.point_eq,BasedMap.point_eq]
  obtain ⟨h,e⟩ := H.apply_mk P Q 0 p q a b ha hb
  obtain ⟨l,j,d⟩ := send_mk M (grow E P (leNext n)) (grow E Q (leNext n)) _ p q a b ha hb
  obtain ⟨_,f⟩ := product_mk c P Q (n+1) _ _ _ _ l j
  rw [e,d,f]
  exact mk_eq (H.base_start P Q (p,q)) (H.initial _)

theorem natural (u : Over P S) (v : Over Q T) (t : I) (x : upper c P Q n) :
    H.applyPair S T t (send M (Filtration.push E u ⟨n⟩) (Filtration.push E v ⟨n⟩)
      (degree c (n+1)) x) =
      component M (onBase F E u v (n+1)) _ (H.applyPair P Q t x) := by
  rcases pair_cases M _ x with rfl|⟨p,q,a,b,ha,hb,rfl⟩
  · simp only [BasedMap.point_eq]
  obtain ⟨h,e⟩ := H.apply_mk P Q t p q a b ha hb
  obtain ⟨l,j,d⟩ := send_mk M (Filtration.push E u ⟨n⟩) (Filtration.push E v ⟨n⟩) _ p q a b ha hb
  obtain ⟨_,f⟩ := H.apply_mk S T t _ _ _ _ l j
  obtain ⟨_,g⟩ := componentActs M (onBase F E u v (n+1)) _ _ _ h
  rw [e,d,f,g]
  exact mk_eq (H.base_natural u v t (p,q)) rfl

theorem cast_pair (M : Realization B) {a b : ℕ} (e : a = b)
    (x : level P M.A a) (y : level Q M.A a) :
    castSpace (congrArg (fun r => Block.source P Q M.A r r) e) (pair M P Q a x y) =
      pair M P Q b (castSpace (congrArg (level P M.A) e) x)
        (castSpace (congrArg (level Q M.A) e) y) := by
  subst b
  rfl

theorem pair_point (M : Realization B) (x : level P M.A r) (y : level Q M.A r)
    (h : x = (level P M.A r).point ∨ y = (level Q M.A r).point) :
    pair M P Q r x y = (Block.source P Q M.A r r).point := Quot.sound ⟨h,.inl rfl⟩

theorem finish (P Q : Base B) (k : ℕ) (h : degree c n + k = degree c (n+1)) (t u : Times)
    (x : level (portion E P n) M.A (degree c n)) (y : level (portion E Q n) M.A (degree c n)) :
    H.applyPair P Q 1 (castSpace (congrArg (input M E P Q n) h)
      (pair M (portion E P n) (portion E Q n) (degree c n+k)
        (raiseBy (M.obj (portion E P n)) (degree c n) t x k)
        (raiseBy (M.obj (portion E Q n)) (degree c n) u y k))) =
    component M (advance F E P Q n) _ (raised M (degree c n) _ k h t u
      (product c P Q n (pair M (portion E P n) (portion E Q n) (degree c n) x y))) := by
  by_cases pt : x = (level _ _ _).point ∨ y = (level _ _ _).point
  · have pt' : raiseBy (M.obj (portion E P n)) (degree c n) t x k = (level _ _ _).point ∨
        raiseBy (M.obj (portion E Q n)) (degree c n) u y k = (level _ _ _).point := by
      rcases pt with rfl|rfl
      · exact .inl (raise_point ..)
      · exact .inr (raise_point ..)
    rw [pair_point M _ _ pt',pair_point M _ _ pt]
    simp only [raised,BasedMap.point_eq,raise_point]
  obtain ⟨p,a,ha,rfl⟩ := (levelCases x).resolve_left (fun e => pt (.inl e))
  obtain ⟨q,b,hb,rfl⟩ := (levelCases y).resolve_left (fun e => pt (.inr e))
  obtain ⟨l,i⟩ := raise_mk M _ t p _ ha k
  obtain ⟨j,g⟩ := raise_mk M _ u q _ hb k
  obtain ⟨l',i'⟩ := cast_mk h p _ l
  obtain ⟨j',g'⟩ := cast_mk h q _ j
  obtain ⟨_,v⟩ := H.apply_mk P Q 1 p q _ _ l' j'
  obtain ⟨z,e⟩ := product_mk c P Q n p q a b ha hb
  obtain ⟨z',e'⟩ := raised_mk M _ _ k h t u _ _ z
  obtain ⟨_,s⟩ := componentActs M (advance F E P Q n) _ _ _ z'
  unfold input
  rw [i,g,cast_pair M h,i',g',v,e,e',s]
  exact mk_eq (H.base_finish P Q (p,q)) (H.ordered k h t u
    ((classify E P ⟨n⟩).g p) ((classify E Q ⟨n⟩).g q) a b ha hb)

def rotation (c : ChartsAt F M E R) (G : ∀ n, Motion c n) : Rotation c where
  m P Q n := (G n).applyPair P Q
  cont P Q n := ((G n).levelMap P Q).choose_spec.1.comp
    (((smashPair (highPlaced c P Q n).compatible).hom.continuous.comp
      continuous_fst).prodMk continuous_snd)
  start P Q n := (G n).start P Q
  finish P Q n := (G n).finish P Q
  natural u v n := (G n).natural u v

end Motion

theorem ofMotions
    (h : ∀ {B : BU} (F : BottSystem B) (M : Realization B), M.Invariance →
      ∀ (E : Exhaustion B) (R : ThomRingSpec.Ring M.A),
      ThomRingSpec.comparison R → ThomRingSpec.swapHomotopy R →
      ∃ c : ChartsAt F M E R, ∀ n, Nonempty (Motion c n)) : smashGeometrySpec := by
  apply ofRotations
  intro B F M w E R co sw
  obtain ⟨c,k⟩ := h F M w E R co sw
  exact ⟨c,⟨Motion.rotation c (fun n => Classical.choice (k n))⟩⟩

/-- Fill the square on the finite Grassmannian pair, then restrict to the
compact parameter set. The bottom side moves the supporting plane of the
ordered product. The other three sides prescribe the two classifying paths
and their common terminal value. -/
theorem motionOfChart (c : ChartsAt F M E R) (n : ℕ) (D : FiniteChartBase B)
    (l : Over (old E n) D.base) {z₀ z₁ : C(D.base.X × D.base.X,B.Space)}
    (d₀ : ContinuousMap.Homotopy z₀ (box F D.base D.base).f)
    (d₁ : ContinuousMap.Homotopy z₁ (box F D.base D.base).f)
    (hp : Presented D.base (degree c n))
    (p₀ : Placed R D.base D.base (degree c n) (degree c n) z₀)
    (p₁ : Placed R D.base D.base (degree c (n+1)) (degree c (n+1)) z₁)
    (hs : Presented (target D.base D.base z₁) (double c (n+1)))
    (e₀ : ∀ t p, c.path ⟨n⟩ (t,p) = d₀ (t,onPair l l p))
    (e₁ : ∀ t p, c.path ⟨n+1⟩ (t,onPair (nextCompact E n) (nextCompact E n) p) =
      d₁ (t,onPair l l p)) : Nonempty (Motion c n) := by
  have lt : degree c n < degree c (n+1) := c.increasing (Nat.lt_succ_self n)
  obtain ⟨d,act,fixed,initial,support,ordered⟩ :=
    orderedMotion M R D.base _ _ lt z₀ z₁ hp p₀ p₁ hs
  obtain ⟨q,bottom,top,left,right⟩ :=
    grassSquares B F D.m D.N z₁ z₀ (box F D.base D.base).f d d₁ d₀
  let j := onPair l l
  let square : C(I × (old E n).X × (old E n).X,C(I,B.Space)) :=
    ⟨fun p => q (p.1,j p.2),q.continuous.comp
      (continuous_fst.prodMk (j.continuous.comp continuous_snd))⟩
  let start : Over (target (old E n) (old E n) (highZ c n)) (target D.base D.base z₁) :=
    ⟨j,fun p => (d₁.apply_zero (j p)).symm.trans
      ((e₁ 0 p).symm.trans ((c.path ⟨n+1⟩).apply_zero _))⟩
  refine ⟨⟨square,fun p => (top p.1 (j p.2)).trans ((boxMap F l l).over p.2),
    fun p t => (left t (j p)).trans (e₁ t p).symm,
    fun p t => (right t (j p)).trans (e₀ t p).symm,
    act,fixed,initial,?_,?_⟩⟩
  · intro t p v hv
    let moved : Over (target (old E n) (old E n)
        ⟨fun x => square (t,x) 0,(square.continuous.comp
          (continuous_const.prodMk continuous_id)).eval_const 0⟩)
        (target D.base D.base (d.toContinuousMap.comp (sliceAt _ t))) :=
      ⟨j,fun x => (bottom t (j x)).symm⟩
    exact (supports_iff moved p _).mp (support t (j p) v ((supports_iff start p v).mpr hv))
  · intro a b k h t u p q x y hx hy
    exact ordered k h t u (l.g p) (l.g q) x y
      ((supports_iff l p x).mpr hx) ((supports_iff l q y).mpr hy)

/-- At each step restrict the next placement to the whole previous finite
stage. Commutativity of the chart inclusions identifies its path on the
compact set with the one used at the next node. -/
theorem compatibleCharts (F : BottSystem B) (M : Realization B) (E : Exhaustion B)
    (R : ThomRingSpec.Ring M.A) :
    ∃ c : ChartsAt F M E R, ∀ n, Nonempty (Motion c n) := by
  obtain ⟨D,l,u,a,z,d,c,_,eq,h⟩ := nestedCharts F M E R
  subst a
  refine ⟨c,fun n => ?_⟩
  obtain ⟨comm,hp,p₀,_,_,e₀⟩ := h n
  obtain ⟨_,_,p₁,hs,_,e₁⟩ := h (n+1)
  refine motionOfChart c n (D n) (l n) (d n) (restrictSum (d (n+1)) (u n) (u n))
    hp p₀ (Placed.pull (u n) (u n) p₁) (hs.pull (mapTarget (u n) (u n) _)) e₀ ?_
  intro t p
  refine (e₁ t _).trans ?_
  change d (n+1) (t,onPair ((nextCompact E n).thenMap (l (n+1)))
    ((nextCompact E n).thenMap (l (n+1))) p) =
    d (n+1) (t,onPair ((l n).thenMap (u n)) ((l n).thenMap (u n)) p)
  rw [comm]

end IndexGeometry.TOP05.ThomFunctor.Exterior.OrderedSmash.Transition

namespace IndexGeometry.TOP05.ThomFunctor.Exterior

/-- The ordered smash diagram compares naturally with the diagram of Thom
spectra of the external sums in the localization of sequential span chains. -/
theorem smashGeometry : smashGeometrySpec := by
  apply OrderedSmash.Transition.ofMotions
  intro B F M _ E R _ _
  exact OrderedSmash.Transition.compatibleCharts F M E R

end IndexGeometry.TOP05.ThomFunctor.Exterior
