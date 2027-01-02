import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.CollapseRectangleMaps
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.CollapseRectangleTransport
noncomputable section
namespace IndexGeometry.TOP08.CollapseCap
open TOP05.Couples P202.Cellular ThomFamily FibreEvaluationSpec SectionModel
open CollapseDualitySpec CollapseOrientationSpec CollapseComparison
open CategoryTheory CellPages.SectionIncidence
universe u
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {X U V : TopCat.{u}} {p : C(U,X)} {q : C(V,X)} {k l n : ℕ}
open CellPages JointTopology.CellComparison KTheoryFoundations.EquivariantPrismChainsSpec
open scoped Classical TensorProduct
namespace Coefficient
open RectangleSpec FibreStableCone JointGeometry.Spectra.Specs FibreFrame
open FibreSectionModel.Layer (upTrack pre_track)
open SectionDegree
namespace TravelPoint
open FibreEvaluation DiskCoordinates
open scoped unitInterval
variable {Y : TopCat.{u}} {f g : C(Y,X)} {K : f.Homotopy g} {D : Sectioned X}
section

def sample (v : Maps (rebase f D) (rebase g D)) (y : Y) :
    Maps (site D (f y)) (site D (g y)) where
  map := ⟨fun z =>
    let w : (rebase f D).total := ⟨(y,z.val.2),z.property⟩
    ⟨(.unit,(v.map w).val.2),(congrArg g (v.over w).symm).trans (v.map w).property⟩,
    (continuous_const.prodMk (v.map.continuous.comp
      ((continuous_const.prodMk continuous_subtype_val.snd).subtype_mk _)).subtype_val.snd).subtype_mk _⟩
  «over» _ := rfl
  based _ := Subtype.ext (Prod.ext rfl (congrArg (fun z => z.val.2) (v.based y)))
  vanishes _ h := h.elim

lemma sampleTrack {v w : Maps (rebase f D) (rebase g D)} (h : Track v w) (y : Y) :
    Track (sample v y) (sample w y) := by
  obtain ⟨a,h₀,h₁,ha⟩ := Pinch.asFamily h
  subst v w
  apply Pinch.familyTrack (fun t => sample (a t) y)
  exact (continuous_const.prodMk (ha.comp (continuous_fst.prodMk
    ((continuous_const.prodMk continuous_snd.subtype_val.snd).subtype_mk _))).subtype_val.snd).subtype_mk _

def walk (a : Motion (outward K) D) : Leg D K where
  run := ⟨fun z => a.move ⟨((z.1,z.2.val.1),z.2.val.2),z.2.property⟩,
    a.move.continuous.comp (((continuous_fst.prodMk continuous_snd.subtype_val.fst).prodMk
      continuous_snd.subtype_val.snd).subtype_mk _)⟩
  along t z := a.proj ⟨((t,z.val.1),z.val.2),z.property⟩
  start z := a.fixed ⟨((0,z.val.1),z.val.2),z.property⟩ rfl
  axis t y := a.sec (t,y)

variable [T2Space X] [LocallyCompactSpace Y]

def raised (a : Motion (outward K) D) : ∀ n, Motion (outward K) (stage D n)
  | 0 => a
  | n+1 =>
    letI : LocallyCompactSpace (CollapseComparison.cylinder Y) :=
      inferInstanceAs (LocallyCompactSpace (I × Y))
    (Shape.susp (stage D n)).motion (raised a n)

lemma raisedWord (a : Motion (outward K) D) (y : Y) (n : ℕ) (w : Word n)
    (z : D.total) (h : f y = D.proj z) :
    (raised a n).move ⟨((1,y),atWord D n w z),by
      change f y = _; rw [Column.projWord,h]⟩ =
      atWord D n w (a.move ⟨((1,y),z),h⟩) := by
  let : LocallyCompactSpace (CollapseComparison.cylinder Y) :=
    inferInstanceAs (LocallyCompactSpace (I × Y))
  induction n with
  | zero => rfl
  | succ n ih =>
    refine Eq.trans ((Shape.susp (stage D n)).motionMap_mk (raised a n) (1,y)
      (.inr (w.1,atWord D n w.2 z)) (by change f y = (stage D n).proj (atWord _ n _ _); rw [Column.projWord,h])) ?_
    · exact congrArg (fun v => (stage D n).latitude (w.1,v)) (ih w.2)

def constantCone (p : C(U,X)) (x : X) (i : ℕ) :=
  ((coneChange p (show C(disk.{u} 0,X) from .const _ x)).iterate i)

def core (p : C(U,X)) (x : X) (i : ℕ) :
    Maps (stage (F p x) i) (site (stage (fibreCone p) i) x) :=
  writeSite (constantCone p x i) ((coneTriv p x 0).iterate i)

lemma coreWord [CWStructure X] (p : C(U,X)) (x : X) (i : ℕ) (w : Word i) (z : (F p x).total) :
    ((core p x i).map (atWord _ i w z)).val.2 =
      atWord (fibreCone p) i w (((core p x 0).map z).val.2) := by
  change (constantCone p x i).down (((coneTriv p x 0).iterate i).write (origin,_)) = _
  unfold constantCone
  rw [Column.writeWord,Column.downWord]
  rfl

lemma guide (hp : Fibration p) (K : f.Homotopy g) (y : Y) :
    ∃ (a : Motion (outward K) (fibreCone p))
      (v : Square (atPoint p (f y)) (atPoint p (g y))),
      Along p (Interval.tracePath K y) v ∧
      ∀ z, a.move ⟨((1,y),((core p (f y) 0).map z).val.2),((core p (f y) 0).map z).property⟩ =
        ((core p (g y) 0).map ((ptMap v.map).map z)).val.2 := by
  let : LocallyCompactSpace (CollapseComparison.cylinder Y) :=
    inferInstanceAs (LocallyCompactSpace (I × Y))
  let H : C(I × pullTotal p f,X) := ⟨fun z => K (z.1,z.2.val.1),
    K.continuous.comp (continuous_fst.prodMk continuous_snd.subtype_val.fst)⟩
  obtain ⟨L,h₀,hL⟩ := hp (pullTotal p f) H ⟨fun z => z.val.2,continuous_subtype_val.snd⟩
    fun z => z.property.symm.trans (K.apply_zero z.val.1).symm
  let R : C(pullTotal p (start f),pullTotal p f) :=
    ⟨fun z => ⟨(z.val.1.2,z.val.2),z.property⟩,
      (continuous_subtype_val.fst.snd.prodMk continuous_subtype_val.snd).subtype_mk _⟩
  let b : C(pullTotal p (start f),pullTotal p (follow K)) :=
    ⟨fun z => ⟨(z.val.1,L (z.val.1.1,R z)),(hL _ (R z)).symm⟩,
      (continuous_subtype_val.fst.prodMk (L.continuous.comp
        (continuous_subtype_val.fst.fst.prodMk R.continuous))).subtype_mk _⟩
  let m := coneMap (p := cp p (start f)) (q := cp p (follow K)) b (fun _ => rfl)
  let E := coneChange p (start f)
  let B := coneChange p (follow K)
  have fix (z : (fibreCone (cp p (start f))).total)
      (hz : (outward K).d ((fibreCone (cp p (start f))).proj z) = 0) :
      B.down (m.map z) = E.down z := by
    induction z using Quot.ind with
    | _ z =>
      rcases z with (u|u)|⟨t,u⟩
      · exact congrArg (centre p) ((outward K).fixed (y := u) hz)
      · exact congrArg (fibreCone p).sec ((outward K).fixed (y := u) hz)
      · change radius p (t,L (u.val.1.1,R u)) = radius p (t,u.val.2)
        rw [show u.val.1.1 = 0 from hz,h₀]
        rfl
  let a : Motion (outward K) (fibreCone p) :=
    ⟨B.down.comp (m.map.comp E.up),
      fun z => (B.proj _).trans (congrArg (follow K) ((m.over _).trans (E.up_proj z))),
      fun u => (congrArg (fun z => B.down (m.map z)) (E.up_sec u)).trans
        ((congrArg B.down (m.based _)).trans (B.sec _)),
      fun z hz => (fix _ (by rw [E.up_proj]; exact hz)).trans (E.down_up z)⟩
  let i := Interval.putFibre p f y
  let v : Square (atPoint p (f y)) (atPoint p (g y)) :=
    ⟨⟨fun z => ⟨L (1,i z),(hL _ _).trans (K.apply_one y)⟩,
      (L.continuous.comp (continuous_const.prodMk i.continuous)).subtype_mk _⟩,
      .id _,fun _ => rfl⟩
  refine ⟨a,v,⟨⟨fun z => L (z.1,i z.2),L.continuous.comp (continuous_fst.prodMk
    (i.continuous.comp continuous_snd))⟩,fun z => h₀ _,fun t z => hL _ _,fun _ => rfl⟩,?_⟩
  refine DiskModel.gen (atPoint p (f y)) ?_ ?_ ?_
  · exact (a.sec (1,y)).trans (congrArg (fibreCone p).sec (K.apply_one y))
  · intro x
    refine (congrArg (fun z => B.down (m.map z)) (coneUp_mk p (start f) (1,y)
      (.inl (.inl (f y))) rfl)).trans ?_
    exact congrArg (centre p) (K.apply_one y)
  · intro t u
    exact congrArg (fun z => B.down (m.map z)) (coneUp_mk p (start f) (1,y)
      (.inr (t,u.val)) u.property.symm)
end
open TransportSpec
open FibreSectionModel.Layer (trComp trJoin)
variable [CWStructure X]

def plain (p : C(U,X)) (a c : ℕ) : Writes p (fibreCone p) a c :=
  fun x => writeSite ((constantCone p x a).iterate c) (((coneTriv p x 0).iterate a).iterate c)

def marked (p : C(U,X)) (a c : ℕ) : Writes p (tensor (fibreCone p) unitParam) a c :=
  fun x => writeSite ((sourceChange p (.const (disk.{u} 0) x) a unitParam).iterate c)
    (((withUnit (coneTriv p x 0)).iterate a).iterate c)

lemma plainWord (p : C(U,X)) (x : X) {a c : ℕ} (w : Word c) (v : Word a) (z : (F p x).total) :
    ((plain p a c x).map (words _ w v z)).val.2 =
      words (fibreCone p) w v (((core p x 0).map z).val.2) := by
  change ((constantCone p x a).iterate c).down
    ((((coneTriv p x 0).iterate a).iterate c).write (origin,_)) = _
  unfold constantCone words
  erw [Column.writeWord,Column.writeWord,Column.downWord,Column.downWord]
  rfl

lemma markedWord (p : C(U,X)) (x : X) {a c : ℕ} (w : Word c) (v : Word a) (z : (F p x).total) :
    ((marked p a c x).map (words _ w v z)).val.2 =
      words (tensor (fibreCone p) unitParam) w v
        (pair _ unitParam (.inl .unit,((core p x 0).map z).val.2)) := by
  change ((sourceChange p (.const (disk.{u} 0) x) a unitParam).iterate c).down
    ((((withUnit (coneTriv p x 0)).iterate a).iterate c).write (origin,_)) = _
  unfold sourceChange words
  erw [Column.writeWord,Column.writeWord,Column.downWord,Column.downWord]
  rfl

def plainRead (p : C(U,X)) (a c : ℕ) (x : X) :
    Maps (site (Twice (fibreCone p) a c) x) (Twice (F p x) a c) :=
  let e := (constantCone p x a).iterate c
  let T := ((coneTriv p x 0).iterate a).iterate c
  readSite e T

lemma plainInverse (p : C(U,X)) (a c : ℕ) (x : X) :
    comp (plainRead p a c x) (plain p a c x) = ident _ ∧
    comp (plain p a c x) (plainRead p a c x) = ident _ := by
  let e := (constantCone p x a).iterate c
  let T := ((coneTriv p x 0).iterate a).iterate c
  exact ⟨extMap (siteRight e T),extMap (siteLeft e T)⟩

lemma plainCorrect (p : C(U,X)) (a c : ℕ) : Correct id (plain p a c) := by
  intro x
  exact ⟨⟨plainRead p a c x,(plainInverse p a c x).1,(plainInverse p a c x).2⟩,
    fun w v => ⟨plainWord p x w v _,plainWord p x w v _,fun t z => plainWord p x w v _⟩⟩

def markedRead (p : C(U,X)) (a c : ℕ) (x : X) :
    Maps (site (Twice (tensor (fibreCone p) unitParam) a c) x) (Twice (F p x) a c) :=
  let e := (sourceChange p (.const (disk.{u} 0) x) a unitParam).iterate c
  let T := ((withUnit (coneTriv p x 0)).iterate a).iterate c
  readSite e T

lemma markedInverse (p : C(U,X)) (a c : ℕ) (x : X) :
    comp (markedRead p a c x) (marked p a c x) = ident _ ∧
    comp (marked p a c x) (markedRead p a c x) = ident _ := by
  let e := (sourceChange p (.const (disk.{u} 0) x) a unitParam).iterate c
  let T := ((withUnit (coneTriv p x 0)).iterate a).iterate c
  exact ⟨extMap (siteRight e T),extMap (siteLeft e T)⟩

lemma markedCorrect (p : C(U,X)) (a c : ℕ) :
    Correct (fun z => pair _ unitParam (.inl .unit,z)) (marked p a c) := by
  intro x
  exact ⟨⟨markedRead p a c x,(markedInverse p a c x).1,(markedInverse p a c x).2⟩,
    fun w v => ⟨markedWord p x w v _,markedWord p x w v _,fun t z => markedWord p x w v _⟩⟩

variable {a c : ℕ} {e : Writes p D a c} {O : Operations.{u}} {o : Orientation p k}
  {x y z : X}

def Oriented (e : Writes p D a c) (O : Operations.{u}) (o : Orientation p k)
    (M : Maps (site (Twice D a c) x) (site (Twice D a c) y)) : Prop :=
  ∃ v : Square (atPoint p x) (atPoint p y), Positive o v ∧
    Track (comp M (e x)) (comp (e y) (O.liftMap (O.liftMap (ptMap v.map) a) c))

omit [CWStructure X] in
lemma Oriented.agrees (hp : Spherical p k)
    {M : Maps (site (Twice D a c) x) (site (Twice D a c) y)}
    (h : Oriented e O o M) : Agrees e O M := by
  obtain ⟨v,hv,ht⟩ := h
  intro γ w hw
  have hd : ∀ j, degreeInjective.{u} j
    | 0 => degreeZero
    | j+1 => Degree.degree j
  have r := rigidityOfDegree hp o (hd k) v w hv (positiveAlong o hw)
  exact trJoin ht (trComp (upTrack O (upTrack O r a) c) (e y) (ident _))

omit [CWStructure X] in
lemma Oriented.compMap {M : Maps (site (Twice D a c) x) (site (Twice D a c) y)}
    {N : Maps (site (Twice D a c) y) (site (Twice D a c) z)}
    (hn : Oriented e O o N) (hm : Oriented e O o M) : Oriented e O o (comp N M) := by
  obtain ⟨v,hv,ht⟩ := hm
  obtain ⟨w,hw,hs⟩ := hn
  refine ⟨w.comp v,Positive.comp hw hv,?_⟩
  rw [ThomFamilies.functorial.2]
  change Track _ (comp (e z) (O.liftMap (O.liftMap (comp (ptMap w.map) (ptMap v.map)) a) c))
  rw [FibreThomTower.lift_comp,FibreThomTower.lift_comp]
  exact trJoin (trComp ht N (ident _)) (trComp hs (ident _) (O.liftMap (O.liftMap (ptMap v.map) a) c))

variable [LocallyCompactSpace Y]

omit [CWStructure X] in
lemma siteExt {A : Sectioned pt.{u}} {M N : Maps A (site D x)}
    (h : ∀ z, (M.map z).val.2 = (N.map z).val.2) : M = N :=
  extMap fun z => Subtype.ext (Prod.ext (Subsingleton.elim _ _) (h z))

lemma guidedWord (B : ∀ x, Maps (F p x) (site D x))
    (he : ∀ x (w : Word c) (v : Word a) z,
      ((e x).map (words _ w v z)).val.2 = words D w v (((B x).map z).val.2))
    (A : Motion (outward K) D) (y : Y)
    (v : Square (atPoint p (f y)) (atPoint p (g y)))
    (h : ∀ z, A.move ⟨((1,y),((B (f y)).map z).val.2),((B (f y)).map z).property⟩ =
        ((B (g y)).map ((ptMap v.map).map z)).val.2) (O : Operations.{u}) :
    comp (sample (walk (raised (raised A a) c)).finish y) (e (f y)) =
      comp (e (g y)) (O.liftMap (O.liftMap (ptMap v.map) a) c) := by
  apply siteExt
  intro z
  obtain ⟨w,z,rfl⟩ := BareFace.word_cases _ c z
  obtain ⟨u,z,rfl⟩ := BareFace.word_cases _ a z
  let b := (B (f y)).map z
  have hb : f y = D.proj b.val.2 := b.property
  have hu : f y = (stage D a).proj (atWord D a u b.val.2) := by rw [Column.projWord,← hb]
  refine Eq.trans ?_ ((raisedWord (raised A a) y c w _ hu).trans ?_)
  · exact congrArg (raised (raised A a) c).move (Subtype.ext (Prod.ext rfl (he (f y) w u z)))
  rw [raisedWord A y a u _ hb]
  refine Eq.trans (congrArg (fun b => words D w u b) (h z)) ?_
  change _ = ((e (g y)).map ((O.liftMap (O.liftMap (ptMap v.map) a) c).map _)).val.2
  rw [liftWord,liftWord]
  exact (he (g y) w u _).symm

def Guided (e : Writes p D a c) (o : Orientation p k) :=
  ∀ {Y : TopCat.{u}} [LocallyCompactSpace Y] {f g : C(Y,X)} (K : f.Homotopy g) (y : Y)
    (O : Operations.{u}), ∃ L : Leg (Twice D a c) K, Oriented e O o (sample L.finish y)

lemma plainGuided (hp : Spherical p k) (o : Orientation p k) (a c : ℕ) :
    Guided (plain p a c) o := by
  intro Y _ f g K y O
  obtain ⟨A,v,hv,h⟩ := guide hp.1 K y
  refine ⟨walk (raised (raised A a) c),v,positiveAlong o hv,?_⟩
  rw [guidedWord (e := plain p a c) (fun x => core p x 0) (fun x w v => plainWord p x w v) A y v h O]
  exact track_iff.mpr (.refl _ ⟨fun z => MapRel.over _ z,fun z => MapRel.based _ z,fun _ h => h.elim⟩)

lemma markedGuided (hp : Spherical p k) (o : Orientation p k) (a c : ℕ) :
    Guided (marked p a c) o := by
  intro Y _ f g K y O
  let : LocallyCompactSpace (CollapseComparison.cylinder Y) :=
    inferInstanceAs (LocallyCompactSpace (I × Y))
  obtain ⟨A,v,hv,h⟩ := guide hp.1 K y
  let R := Shape.paramShape (fibreCone p) unitParam
  let B := fun x => marked p 0 0 x
  have aux (z) : (R.motion A).move
      ⟨((1,y),((B (f y)).map z).val.2),((B (f y)).map z).property⟩ =
        ((B (g y)).map ((ptMap v.map).map z)).val.2 := by
    refine (R.motionMap_mk A (1,y) (.inr (.inl .unit,((core p (f y) 0).map z).val.2))
      ((core p (f y) 0).map z).property).trans ?_
    exact congrArg (fun b => pair (fibreCone p) unitParam (.inl .unit,b)) (h z)
  refine ⟨walk (raised (raised (R.motion A) a) c),v,positiveAlong o hv,?_⟩
  rw [guidedWord (e := marked p a c) B (fun x w v => markedWord p x w v) (R.motion A) y v aux O]
  exact track_iff.mpr (.refl _ ⟨fun z => MapRel.over _ z,fun z => MapRel.based _ z,fun _ h => h.elim⟩)

omit [CWStructure X] in
lemma Oriented.replace {M N : Maps (site (Twice D a c) x) (site (Twice D a c) y)}
    (h : Oriented e O o N) (t : Track M N) : Oriented e O o M := by
  obtain ⟨v,hv,ht⟩ := h
  exact ⟨v,hv,trJoin (trComp t (ident _) (e x)) ht⟩

lemma Guided.leg (h : Guided e o) (mob : Mobile (Twice D a c))
    (O : Operations.{u}) (K : f.Homotopy g) (y : Y) (L : Leg (Twice D a c) K) :
    Oriented e O o (sample L.finish y) := by
  obtain ⟨A,hA⟩ := h K y O
  exact hA.replace (sampleTrack (uniqueLeg mob L A) y)

lemma Guided.back (h : Guided e o) (O : Operations.{u}) (K : f.Homotopy g) (y : Y)
    {g' : C(Y,X)} {H : f.Homotopy g'} {B : Sectioned X} (T : Travel H K B (Twice D a c)) :
    Oriented e O o (sample (backAt (backMotion T)) y) := by
  obtain ⟨A,hA⟩ := h K.symm y O
  exact hA.replace (sampleTrack (compareBack T A) y)

lemma Guided.compatible (h : Guided e o) (hp : Spherical p k) (mob : Mobile (Twice D a c)) :
    Compatible e := by
  intro O Y _ f g K y E
  constructor
  · intro L M hM
    have eq : M = sample L.finish y := siteExt hM
    rw [eq]
    exact (h.leg mob O K y L).agrees hp
  · intro g' H B T M hM
    have eq : M = sample (backAt (backMotion T)) y := siteExt hM
    rw [eq]
    exact (h.back O K y T).agrees hp

theorem transport : TransportSpec.transport.{u} := by
  intro X U _ p k hp o a c
  exact ⟨⟨plain p a c,plainCorrect p a c,Guided.compatible (plainGuided hp o a c) hp
    (Mobile.stage (Mobile.stage (coneMobile p hp.1) a) c)⟩,
    ⟨marked p a c,markedCorrect p a c,Guided.compatible (markedGuided hp o a c) hp
      (Mobile.stage (sourceMobile hp.1 a) c)⟩⟩

omit [CWStructure X] in
lemma Oriented.retarget {M : Maps (site (Twice D a c) x) (site (Twice D a c) y)}
    (h : Oriented e O o M) (hy : y = z) :
    ∃ N : Maps (site (Twice D a c) x) (site (Twice D a c) z),
      Oriented e O o N ∧ ∀ u, (N.map u).val.2 = (M.map u).val.2 := by
  subst z
  exact ⟨M,h,fun _ => rfl⟩

theorem middlePlain :
  ∀ {X U V : TopCat.{u}} [CWStructure X] [ConnectedSpace X] [Finite (Σ j, Cell X j)]
    {p : C(U,X)} {q : C(V,X)} {k l n : ℕ}
    {a : classes (bare p l) (n+k+l)} (G : Geometric p q k l n a)
    (r i : ℤ), Spherical p k → Spherical q l → Orientation p k → Orientation q l →
    0 ≤ r → r ≤ n → ∀ (R : RectangleModel G r i) (m : ℕ),
    ∀ (u : CellAt X r.toNat) (t : CellAt X ((n:ℤ)-r).toNat) (Z : Label G u t),
      let E := codomain q k (i.toNat+m)
      let T := G.model.transport.run ((-i).toNat+m) (i.toNat+m)
      ∀ M : Maps (site E (point _ u)) (site E (point _ t)),
      (∀ z, ∃ (w : Graph (Y := TopCat.of (I × sk X n)) G.model.K.toContinuousMap E.proj)
          (b : (rebase (CollapseComparison.inclusion X n) E).total)
          (h : chart _ t Z.val.2.2 = E.proj (T.out (1,b))),
        w.val = ((1,Z.val.1),(R.front m u).put Z.val.2.1 z) ∧
        b.val = (Z.val.1,T.back w) ∧
        M.map z = (R.rear m t).get Z.val.2.2 (T.out (1,b)) h) → Agrees (plain q k (i.toNat+m)) G.O M := by
  intro X U V _ _ _ p q k l n a G r i hp hq op oq hr hs R m u t Z E T M hM
  let : CompactSpace (sk X n) := Encoding.compactSkeleton X n
  let : LocallyCompactSpace (disk.{u} r.toNat) :=
    inferInstanceAs (LocallyCompactSpace (ULift.{u} (Disk r.toNat)))
  let : LocallyCompactSpace (disk.{u} ((n:ℤ)-r).toNat) :=
    inferInstanceAs (LocallyCompactSpace (ULift.{u} (Disk ((n:ℤ)-r).toNat)))
  have h : Guided (plain q k (i.toNat+m)) oq := plainGuided hq oq k _
  have mob : Mobile E := Mobile.stage (Mobile.stage (coneMobile q hq.1) k) _
  have front := Guided.leg h mob G.O _ Z.val.2.1 (R.front m u).write
  have back := Guided.back h G.O G.model.K Z.val.1 T
  let L : Leg E G.model.H := ⟨T.out,T.startOut,T.overOut,T.axisOut⟩
  have out := Guided.leg h mob G.O G.model.H Z.val.1 L
  have rear := Guided.leg h mob G.O _ Z.val.2.2 (R.rear m t).read
  obtain ⟨A,hA,eA⟩ := front.retarget Z.property.1.symm
  obtain ⟨C,hC,eC⟩ := out.retarget Z.property.2
  let B := sample (backAt (backMotion T)) Z.val.1
  let J := sample (R.rear m t).read.finish Z.val.2.2
  have eq : M = comp J (comp C (comp B A)) := by
    apply siteExt
    intro z
    obtain ⟨w,b,hb,hw,eb,em⟩ := hM z
    let w' : Graph (Y := TopCat.of (I × sk X n)) G.model.K.toContinuousMap E.proj :=
      ⟨((1,Z.val.1),(A.map z).val.2),(G.model.K.apply_one _).trans (A.map z).property⟩
    have ew : w = w' := Subtype.ext (hw.trans (Prod.ext rfl (eA z).symm))
    have eb' : b = ⟨(Z.val.1,(B.map (A.map z)).val.2),(B.map (A.map z)).property⟩ := by
      apply Subtype.ext
      rw [eb,ew]
      rfl
    rw [em]
    apply congrArg (fun v => ((R.rear m t).read.finish.map v).val.2)
    apply Subtype.ext
    refine Prod.ext rfl ?_
    exact (congrArg (fun v => T.out (1,v)) eb').trans (eC (B.map (A.map z))).symm
  rw [eq]
  exact (rear.compMap (hC.compMap (back.compMap hA))).agrees hq

theorem middle : TransportSpec.middle.{u} := by
  intro X U V _ _ _ p q k l n a G r i hp hq op oq hr hs R m
  exact ⟨plain q k (i.toNat+m),plainCorrect q k _,middlePlain G r i hp hq op oq hr hs R m⟩

end TravelPoint
end Coefficient
end IndexGeometry.TOP08.CollapseCap
