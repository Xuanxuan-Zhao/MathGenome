import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.PushoutProduct
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Convolution
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.StableModel

noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty
open JointGeometry.Spectra.Specs JointGeometry.CWReplacement.Specs
open scoped OnePoint unitInterval
namespace IndexGeometry.TOP05.PushoutProduct
open LevelSpec OrthogonalSpec ConvolutionSpec IndexGeometry.TOP05.Convolution LevelModel StableModelSpec StableModel
open IndexGeometry.TOP05.Sequential
universe u
variable {A B C D X Y Z : Sp.{u}}

theorem sphereCofibrant : PushoutProductSpec.sphereCofibrant.{u} := by
  intro S s base act O hO f X Y p hp
  refine ⟨fun {a b} sq => ?_⟩
  let t := s 0 ⟨unit 0⟩
  let y := orth.map b 0 t
  obtain ⟨q,_,eq⟩ := diskTest orthConcrete hp 0 0
    (ContinuousMap.const _ (X.val.level 0).point)
    (ContinuousMap.const _ y) (by
      apply ContinuousMap.ext
      intro z
      obtain ⟨i,_⟩ := z.property
      exact Fin.elim0 i)
  let x := q (fun _ => 0)
  have hx : orth.map p 0 x = y := DFunLike.congr_fun eq (fun _ => 0)
  let L : Map S X := {
    level n := ⟨⟨fun z => X.val.act ((s n).symm z).down x,
      (X.property.continuous 0 n).comp
        ((Homeomorph.ulift.continuous.comp (s n).symm.continuous).prodMk continuous_const)⟩, by
          change X.val.act ((s n).symm (S.val.level n).point).down x = _
          erw [← base n,Homeomorph.symm_apply_apply]
          exact X.property.infinity _ _ _⟩
    natural := by
      intro m n j z
      obtain ⟨⟨k⟩,rfl⟩ := (s m).surjective z
      change X.val.act ((s n).symm _).down x = X.val.act j (X.val.act ((s m).symm _).down x)
      erw [act,Homeomorph.symm_apply_apply,Homeomorph.symm_apply_apply]
      exact X.property.composition _ _ _ }
  refine ⟨⟨L,hO.hom_ext _ _,?_⟩⟩
  apply orthConcrete.ext
  intro n z
  obtain ⟨⟨k⟩,rfl⟩ := (s n).surjective z
  change (show Map X Y from p).level n (X.val.act ((s n).symm _).down x) =
    (show Map S Y from b).level n (s n ⟨k⟩)
  erw [Homeomorph.symm_apply_apply,Map.natural]
  change Y.val.act k (orth.map p 0 x) = _
  rw [hx]
  exact ((show Map S Y from b).natural k t).symm.trans (by
    unfold t
    rw [act,compose_unit])

def offset (v : ℕ) (X : Sp.{u}) : Sp.{u} :=
  ⟨{ level n := X.val.level (v+n)
     act j := X.val.act (directSum (unit v) j) }, {
    convenient n := X.property.convenient _
    continuous m n := (X.property.continuous _ _).comp
      ((Enriched.dsC.comp (continuous_const.prodMk continuous_fst)).prodMk continuous_snd)
    infinity m n x := by
      change X.val.act (directSum (unit v) (∞ : J m n)) x = _
      rw [dsInfR]; exact X.property.infinity _ _ _
    based j := X.property.based _
    identity n x := by
      change X.val.act (directSum (unit v) (unit n)) x = _
      rw [dsUnit]; exact X.property.identity _ _
    composition j i x := by
      change X.val.act (directSum (unit v) (compose j i)) x =
        X.val.act (directSum (unit v) j) (X.val.act (directSum (unit v) i) x)
      rw [← X.property.composition,interchange,compose_unit] }⟩

def offMap (v : ℕ) (p : X ⟶ Y) : offset v X ⟶ offset v Y :=
  show Map _ _ from ⟨fun n => orth.map p (v+n),fun j x =>
    (show Map X Y from p).natural (directSum (unit v) j) x⟩

def sectionEquiv (v : ℕ) (A X : Sp.{u}) : SectionMap v A X ≃ (A ⟶ offset v X) where
  toFun s := show Map _ _ from ⟨s.app,s.comm⟩
  invFun f := ⟨(show Map _ _ from f).level,(show Map _ _ from f).natural⟩
  left_inv _ := rfl
  right_inv _ := rfl

open private intoK from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SpaceBridge
open private continuous_from_kification_id from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra

open Topology TopologicalSpace
theorem compactK {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K] {Y : Type u} [t : TopologicalSpace Y] {f : K → Y} (h : Continuous f) : Continuous[inferInstance,TopologicalSpace.compactlyGenerated.{u} Y] f := by
  exact @Continuous.comp K (ULift.{u} K) Y _ _ (compactlyGenerated.{u} Y) ULift.up (fun z => f z.down) (@intoK.{u} (ULift.{u} K) Y _ t _ _ (h.comp continuous_uliftDown)) continuous_uliftUp

theorem sections {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    {v : ℕ} (f : K → SectionMap v A X) :
    Continuous (Y := endLevel A X v) f ↔ family orth (fun z => sectionEquiv v A X (f z)) := by
  rw [← familyContinuous (mapping orthConcrete)]
  let t := TopologicalSpace.induced (components A X v) inferInstance
  let s := endTop orth A (offset v X)
  constructor
  · intro h
    apply @compactK.{u} K _ _ _ _ s _ _
    apply continuous_induced_rng.mpr
    have H := (@Continuous.comp K _ _ _ (@compactlyGenerated.{u} _ t) t f id (@continuous_from_kification_id.{u} _ t) h)
    unfold t at H
    rw [continuous_induced_rng] at H
    exact H
  · intro h
    apply @compactK.{u} K _ _ _ _ t _ _
    apply continuous_induced_rng.mpr
    have H := (@Continuous.comp K _ _ _ (@compactlyGenerated.{u} _ s) s _ id (@continuous_from_kification_id.{u} _ s) h)
    unfold s endTop at H
    rw [continuous_induced_rng] at H
    exact H

open scoped RealInnerProductSpace
open JointGeometry.CWReplacement P202.Topology

def consV {n} (r : ℝ) (x : V n) : V (n+1) :=
  WithLp.toLp 2 (Fin.cons r x.ofLp)

theorem consDecomp {n} (x : V (n+1)) :
    ∃ (r : ℝ) (y : V n), x = consV r y := by
  refine ⟨x 0, WithLp.toLp 2 (fun i => x i.succ),?_⟩
  ext i
  cases i using Fin.cases <;> simp [consV]

theorem consStd {n} (r : ℝ) (x : V n) :
    sends (OnePoint.some (standard n r)) x (consV r x) := by
  refine ⟨_,rfl,?_⟩
  ext i
  cases i using Fin.cases <;>
    simp [standard,OrthogonalSpec.inclusion,LinearMap.isometryOfInner,EuclideanSpace.single,consV]

theorem consInner {n} (r s : ℝ) (x y : V n) :
    ⟪consV r x,consV s y⟫ = ⟪r,s⟫ + ⟪x,y⟫ := by
  simp [PiLp.inner_apply,Fin.sum_univ_succ,consV]

def tailV {n} (x : V (n+1)) : V n := WithLp.toLp 2 fun i => x i.succ
@[simp] theorem tailCons {n} (r : ℝ) (x : V n) : tailV (consV r x) = x := by
  ext i; simp [tailV,consV]
@[simp] theorem headCons {n} (r : ℝ) (x : V n) : consV r x 0 = r := by simp [consV]

def rotate (v n : ℕ) : J (v+n+1) (v+(n+1)) :=
  perm (fun z => joinV (fstV v n (tailV z)) (consV (z 0) (sndV v n (tailV z)))) (by
    intro a b
    obtain ⟨r,x,rfl⟩ := consDecomp a
    obtain ⟨s,y,rfl⟩ := consDecomp b
    obtain ⟨_,_,rfl⟩ := decomp x
    obtain ⟨_,_,rfl⟩ := decomp y
    simp only [tailCons,headCons,innerJoin,consInner]
    simp; ring)

def unrotate (v n : ℕ) : J (v+(n+1)) (v+n+1) :=
  perm (fun z => consV (sndV v (n+1) z 0) (joinV (fstV v (n+1) z) (tailV (sndV v (n+1) z)))) (by
    intro a b
    obtain ⟨_,x,rfl⟩ := decomp a
    obtain ⟨_,y,rfl⟩ := decomp b
    obtain ⟨_,_,rfl⟩ := consDecomp x
    obtain ⟨_,_,rfl⟩ := consDecomp y
    simp [innerJoin,consInner]; ring)

theorem rotS {v n} (r : ℝ) (x : V v) (y : V n) :
    sends (rotate v n) (consV r (joinV x y)) (joinV x (consV r y)) := by
  unfold rotate
  convert ofReal (permReal _ _ (consV r (joinV x y))) using 1
  simp

theorem unrotS {v n} (r : ℝ) (x : V v) (y : V n) :
    sends (unrotate v n) (joinV x (consV r y)) (consV r (joinV x y)) := by
  unfold unrotate
  convert ofReal (permReal _ _ (joinV x (consV r y))) using 1
  simp

theorem rotateCircle (v n : ℕ) (t : I) :
    compose (rotate v n) (circle (v+n) t) = directSum (unit v) (circle n t) := by
  unfold circle
  split
  · apply jext; intro z
    obtain ⟨x,y,rfl⟩ := decomp z
    exact ⟨_,(consStd _ _).comp (rotS _ _ _),(sUnit x).ds (consStd _ y)⟩
  · simp


def actMap (X : Sp.{u}) {a b} (j : J a b) : BasedMap (X.val.level a) (X.val.level b) :=
  ⟨⟨X.val.act j,(X.property.continuous a b).comp (continuous_const.prodMk continuous_id)⟩,
    X.property.based j⟩

theorem loopInverse (X : Sp.{u}) {a b} (i : J a b) (j : J b a)
    (e : compose j i = unit a) :
    Function.LeftInverse (loopMap (actMap X j)) (loopMap (actMap X i)) := by
  intro x
  apply loop_ext
  intro t
  change X.val.act j (X.val.act i (asPath x t)) = _
  rw [← X.property.composition,e,X.property.identity]

theorem omegaOffset (v : ℕ) (h : isOmegaSpectrum (restriction.obj X)) :
    isOmegaSpectrum (restriction.obj (offset v X)) := by
  intro n
  let e : loops (X.val.level (v+n+1)) ≃ₜ loops (X.val.level (v+(n+1))) := {
    toFun := loopMap (actMap X (rotate v n))
    invFun := loopMap (actMap X (unrotate v n))
    left_inv := loopInverse X _ _ (by
      apply jext; intro z
      obtain ⟨r,w,rfl⟩ := consDecomp z
      obtain ⟨x,y,rfl⟩ := decomp w
      exact ⟨_,(rotS r x y).comp (unrotS r x y),sUnit _⟩)
    right_inv := loopInverse X _ _ (by
      apply jext; intro z
      obtain ⟨x,w,rfl⟩ := decomp z
      obtain ⟨r,y,rfl⟩ := consDecomp w
      exact ⟨_,(unrotS r x y).comp (rotS r x y),sUnit _⟩)
    continuous_toFun := (loopMap (actMap X (rotate v n))).hom.continuous
    continuous_invFun := (loopMap (actMap X (unrotate v n))).hom.continuous }
  let f := (adjoint ((restrict X).obj.structureMap (v+n))).hom
  have he : (adjoint ((restrict (offset v X)).obj.structureMap n)).hom =
      (⟨e,e.continuous⟩ : C(loops (X.val.level (v+n+1)),loops (X.val.level (v+(n+1))))).comp f := by
    apply ContinuousMap.ext
    intro x
    apply loop_ext
    intro t
    change X.val.act (directSum (unit v) (circle n t)) x =
      X.val.act (rotate v n) (X.val.act (circle (v+n) t) x)
    erw [← X.property.composition,rotateCircle]
  erw [he]
  exact weakHomotopyEquivalence_comp _ _ (h (v+n)) (homeomorph_weakHomotopyEquivalence e)

abbrev Omega (X : Sp.{u}) := isOmegaSpectrum (restriction.obj X)

theorem stableParam {i : A ⟶ B} {p : X ⟶ Y} (hi : cof orth i) (wi : stable restriction i)
    (hp : fib orth p) (hx : Omega X) (hy : Omega Y) (n : ℕ) : paramLift orth i p (bd n) := by
  have := orthLimits.{u}
  obtain ⟨G,_,cell,fac,eq,_,om,_⟩ := StableModel.both.{u}.2
  let F := fac.nonempty_functorialFactorizationData.some.factorizationData p
  have hf := (om _ terminalIsTerminal Y (terminal.from Y)).mpr hy
  have hz := (om _ terminalIsTerminal _ _).mp
    ((arrows G).rlp.comp_mem F.p (terminal.from Y) F.hp hf)
  have hw : weak orth F.i :=
    (omegaStableEquivalence_iff_levelWeakEquivalence (restriction.map F.i) hx hz).mp
      (cell _ F.hi).2
  obtain ⟨_,J,_,gj,cj⟩ := LevelModel.both.{u}.2.2.2.2.1
  have ll : (fib orth).llp F.i := by
    rw [← trivialCofEq J gj cj]
    exact ⟨(cell _ F.hi).1,hw⟩
  have : HasLiftingProperty F.i p := ll _ hp
  have hpr : (arrows G).rlp p := of_retract (RetractArrow.ofRightLiftingProperty F.fac) F.hp
  exact rightParam orthConcrete orthPowers G (mapping orthConcrete)
    (by rw [eq]; exact ⟨hi,wi⟩) hpr n

theorem stableOfLift {k : A ⟶ B}
    (h : ∀ {X Y : Sp.{u}} (p : X ⟶ Y), fib orth p → Omega X → Omega Y →
      HasLiftingProperty k p) : stable restriction k := by
  have := orthLimits.{u}
  have := stableTwo restriction.{u}
  have := stableRetracts restriction.{u}
  obtain ⟨G,_,cell,fac,_,pr,om,_⟩ := StableModel.both.{u}.2
  obtain ⟨Q,η,r⟩ := StableTests.replacement.{u}
  let F := fac.nonempty_functorialFactorizationData.some.factorizationData (k ≫ η.app B)
  have hf := (om _ terminalIsTerminal _ (terminal.from (Q.obj B))).mpr (r B).1
  have hz := (om _ terminalIsTerminal _ _).mp
    ((arrows G).rlp.comp_mem F.p _ F.hp hf)
  have := h F.p (levelFib G _ F.hp) hz (r B).1
  let l := pullback.lift F.i k F.fac
  have w := pr.2 (IsPullback.of_hasPullback F.p (η.app B)) F.hp (r B).2
  have wl : stable restriction l := (stable restriction).of_postcomp l _ w
    (by unfold l; rw [pullback.lift_fst]; exact (cell _ F.hi).2)
  have : HasLiftingProperty k (pullback.snd F.p (η.app B)) := by infer_instance
  exact of_retract (RetractArrow.ofLeftLiftingProperty
    (show l ≫ pullback.snd F.p (η.app B) = k from pullback.lift_snd _ _ _)) wl

abbrev Fn (A X : Sp.{u}) := obj (internal A X)

def changeFn (i : A ⟶ B) (p : X ⟶ Y) : Fn B X ⟶ Fn A Y :=
  curry (internal A Y) (postPair (Convolution.pre
    (uncurry (internal B X) (one (Fn B X))) (one _) i) p)

theorem fnExt {f g : C ⟶ Fn A X} (h : ∀ v n x y,
    (show SectionMap v A X from orth.map f v x).app n y =
    (show SectionMap v A X from orth.map g v x).app n y) : f = g :=
  orthConcrete.ext fun v x => sectionExt fun n y => h v n x y

abbrev preFn (i : A ⟶ B) (X : Sp.{u}) := changeFn i (𝟙 X)
abbrev postFn (B : Sp.{u}) (p : X ⟶ Y) := changeFn (𝟙 B) p

theorem fnComm (i : A ⟶ B) (p : X ⟶ Y) :
    preFn i X ≫ postFn A p = postFn B p ≫ preFn i Y :=
  fnExt fun _ _ _ _ => rfl

def allLifts (i : A ⟶ B) (p : X ⟶ Y) : Prop :=
  ∀ v n, paramLift orth i (offMap v p) (bd n)

theorem fnDisk {i : A ⟶ B} {p : X ⟶ Y} (h : allLifts i p)
    {P : Sp.{u}} {l : P ⟶ Fn A X} {r : P ⟶ Fn B Y}
    (sq : IsPullback l r (postFn A p) (preFn i Y)) (k : Fn B X ⟶ P)
    (kl : k ≫ l = preFn i X) (kr : k ≫ r = postFn B p) (v n : ℕ) :
    lifts (bd n) (orth.map k v).hom := by
  let : CompactSpace (bd n).src := isCompact_iff_compactSpace.mp (closedBoundary n).isCompact
  let : T2Space (bd n).src := inferInstanceAs (T2Space (Cube.boundary (Fin n)))
  let : CompactSpace (bd n).tgt := inferInstanceAs (CompactSpace (Disk n))
  let : T2Space (bd n).tgt := inferInstanceAs (T2Space (Disk n))
  intro a b e
  let c := Cubes.cart (U := restriction) orthConcrete orthPowers LevelModel.both.2
    (Classical.choice orthGenerators) sq v
  have fac (z) : orth.map k v (a z) = b ((bd n).inc z) := DFunLike.congr_fun e z
  have le (x) : orth.map l v (orth.map k v x) = orth.map (preFn i X) v x :=
    congrArg (fun f => orth.map f v x) kl
  have re (x) : orth.map r v (orth.map k v x) = orth.map (postFn B p) v x :=
    congrArg (fun f => orth.map f v x) kr
  let u : (bd n).src → SectionMap v B X := a
  let w : (bd n).tgt → SectionMap v A X := fun z => orth.map l v (b z)
  let t : (bd n).tgt → SectionMap v B Y := fun z => orth.map r v (b z)
  obtain ⟨d,hd,da,dl,dr⟩ := h v n _ _ _
    ((sections u).mp a.continuous)
    ((sections w).mp ((orth.map l v).hom.continuous.comp b.continuous))
    ((sections t).mp ((orth.map r v).hom.continuous.comp b.continuous))
    (fun z => congrArg (sectionEquiv v A Y) (c.comm (b z)))
    (fun z => congrArg (sectionEquiv v A X) ((le (a z)).symm.trans
      (congrArg (orth.map l v) (fac z))))
    (fun z => congrArg (sectionEquiv v B Y) ((re (a z)).symm.trans
      (congrArg (orth.map r v) (fac z))))
  let D' := fun z => (sectionEquiv v B X).symm (d z)
  refine ⟨⟨D',(sections D').mpr hd⟩,ContinuousMap.ext fun z =>
    congrArg (sectionEquiv v B X).symm (da z),ContinuousMap.ext fun z => ?_⟩
  apply c.uniq
  · exact (le (D' z)).trans (congrArg (sectionEquiv v A X).symm (dl z))
  · exact (re (D' z)).trans (congrArg (sectionEquiv v B Y).symm (dr z))

def pairLift (i : A ⟶ B) (j : C ⟶ D) (p : X ⟶ Y) : Prop :=
  ∀ (f : Pairing B C X) (g : Pairing A D X) (d : Pairing B D Y),
    (∀ a b x y, f.pair a b (orth.map i a x) y = g.pair a b x (orth.map j b y)) →
    (∀ a b x y, orth.map p _ (f.pair a b x y) = d.pair a b x (orth.map j b y)) →
    (∀ a b x y, orth.map p _ (g.pair a b x y) = d.pair a b (orth.map i a x) y) →
    ∃ q : Pairing B D X,
      (∀ a b x y, q.pair a b x (orth.map j b y) = f.pair a b x y) ∧
      (∀ a b x y, q.pair a b (orth.map i a x) y = g.pair a b x y) ∧
      ∀ a b x y, orth.map p _ (q.pair a b x y) = d.pair a b x y

theorem pairLiftOfParam {i : A ⟶ B} {j : C ⟶ D} {p : X ⟶ Y}
    (hi : cof orth i) (h : allLifts j p) : pairLift i j p := by
  have := orthLimits.{u}
  intro f g d e ef eg
  let u := postFn C p
  let v := preFn j Y
  let k := pullback.lift (preFn j X) (postFn D p) (fnComm j p)
  have hk := fnDisk h (IsPullback.of_hasPullback u v) k
    (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
  have : HasLiftingProperty i k :=
    hi k ⟨fun a => serreOfBoundary (hk a),fun a => weakOfBoundary (hk a)⟩
  let F : B ⟶ Fn C X := curry (internal C X) f
  let G : A ⟶ Fn D X := curry (internal D X) g
  let H : B ⟶ Fn D Y := curry (internal D Y) d
  have w : F ≫ u = H ≫ v := fnExt ef
  let L := pullback.lift F H w
  have sq : CommSq G i k L := by
    constructor
    apply pullback.hom_ext
    · simp only [k,L,u,v,Category.assoc,pullback.lift_fst]
      exact fnExt fun a b x y => (e a b x y).symm
    · simp only [k,L,u,v,Category.assoc,pullback.lift_snd]
      exact fnExt eg
  have l : sq.lift ≫ preFn j X = F := by
    have z := congrArg (fun m => m ≫ pullback.fst u v) sq.fac_right
    simpa only [k,L,u,v,Category.assoc,pullback.lift_fst] using z
  have r : sq.lift ≫ postFn D p = H := by
    have z := congrArg (fun m => m ≫ pullback.snd u v) sq.fac_right
    simpa only [k,L,u,v,Category.assoc,pullback.lift_snd] using z
  refine ⟨uncurry (internal D X) sq.lift,?_,?_,?_⟩
  · exact fun a b x y => congrArg (fun m : B ⟶ Fn C X =>
      (show SectionMap a C X from orth.map m a x).app b y) l
  · exact fun a b x y => congrArg (fun m : A ⟶ Fn D X =>
      (show SectionMap a D X from orth.map m a x).app b y) sq.fac_left
  · exact fun a b x y => congrArg (fun m : B ⟶ Fn D Y =>
      (show SectionMap a D Y from orth.map m a x).app b y) r

theorem pairLiftSwap {i : A ⟶ B} {j : C ⟶ D} {p : X ⟶ Y}
    (h : pairLift j i p) : pairLift i j p := by
  intro f g d e ef eg
  obtain ⟨q,qg,qf,qd⟩ := h (flipPair g) (flipPair f) (flipPair d)
    (fun a b x y => congrArg (X.val.act (sw b a)) (e b a y x).symm)
    (fun a b x y => ((show Map X Y from p).natural _ _).trans
      (congrArg (Y.val.act (sw b a)) (eg b a y x)))
    (fun a b x y => ((show Map X Y from p).natural _ _).trans
      (congrArg (Y.val.act (sw b a)) (ef b a y x)))
  refine ⟨flipPair q,?_,?_,?_⟩
  · intro a b x y
    change X.val.act (sw b a) (q.pair _ _ _ _) = _
    rw [qf]
    exact (X.property.composition _ _ _).symm.trans (by rw [swSw,X.property.identity])
  · intro a b x y
    change X.val.act (sw b a) (q.pair _ _ _ _) = _
    rw [qg]
    exact (X.property.composition _ _ _).symm.trans (by rw [swSw,X.property.identity])
  · intro a b x y
    refine ((show Map X Y from p).natural (sw b a) (q.pair b a y x)).trans ?_
    change Y.val.act _ (orth.map p _ _) = _
    rw [qd]
    exact (Y.property.composition _ _ _).symm.trans (by rw [swSw,Y.property.identity])

open PushoutProductSpec

theorem pushoutProduct : axiomType.{u} := by
  intro A B C D i j hi hj W X Y Z P w x y z f g l r k hf hg po hl hr
  have transfer {M N : Sp.{u}} {p : M ⟶ N} (h : pairLift i j p) :
      HasLiftingProperty k p := by
    refine ⟨fun {a b} sq => ?_⟩
    let F := postPair (pairing x) (show Map X M from l ≫ a)
    let G := postPair (pairing y) (show Map Y M from r ≫ a)
    let H := postPair (pairing z) (show Map Z N from b)
    have e (m n) (s : A.val.level m) (t : C.val.level n) :
        F.pair m n (orth.map i m s) t = G.pair m n s (orth.map j n t) := by
      exact (congrArg (orth.map (l ≫ a) _) (hf m n s t)).symm.trans
        ((congrArg (fun u : W ⟶ P => orth.map (u ≫ a) _ (w.p m n s t)) po.w).trans
        (congrArg (orth.map (r ≫ a) _) (hg m n s t)))
    have ef (m n) (s : B.val.level m) (t : C.val.level n) :
        orth.map p _ (F.pair m n s t) = H.pair m n s (orth.map j n t) :=
      (congrArg (fun u : P ⟶ N => orth.map (l ≫ u) _ (x.p m n s t)) sq.w).trans
        (congrArg (orth.map b _) (hl m n s t))
    have eg (m n) (s : A.val.level m) (t : D.val.level n) :
        orth.map p _ (G.pair m n s t) = H.pair m n (orth.map i m s) t :=
      (congrArg (fun u : P ⟶ N => orth.map (r ≫ u) _ (y.p m n s t)) sq.w).trans
        (congrArg (orth.map b _) (hr m n s t))
    obtain ⟨q,qf,qg,qd⟩ := h F G H e ef eg
    refine ⟨⟨liftPair z q,po.hom_ext ?_ ?_,?_⟩⟩
    · exact extP x fun m n s t => (congrArg ((liftPair z q).level _) (hl m n s t)).trans
        ((liftP z q m n s (orth.map j n t)).trans (qf m n s t))
    · exact extP y fun m n s t => (congrArg ((liftPair z q).level _) (hr m n s t)).trans
        ((liftP z q m n (orth.map i m s) t).trans (qg m n s t))
    · exact extP z fun m n s t => (congrArg (orth.map p _) (liftP z q m n s t)).trans
        (qd m n s t)
  constructor
  · intro M N p hp
    have := orthLimits.{u}
    apply transfer
    apply pairLiftOfParam hi
    intro v n
    exact liftParam orthConcrete orthPowers orthFree hj
      ⟨fun m => hp.1 (v+m),fun m => hp.2 (v+m)⟩ n
  · intro hw
    apply stableOfLift
    intro M N p hp hm hn
    apply transfer
    rcases hw with wi|wj
    · apply pairLiftSwap
      exact pairLiftOfParam hj fun v n =>
        stableParam hi wi (fun m => hp (v+m)) (omegaOffset v hm) (omegaOffset v hn) n
    · exact pairLiftOfParam hi fun v n =>
        stableParam hj wj (fun m => hp (v+m)) (omegaOffset v hm) (omegaOffset v hn) n

end IndexGeometry.TOP05.PushoutProduct
