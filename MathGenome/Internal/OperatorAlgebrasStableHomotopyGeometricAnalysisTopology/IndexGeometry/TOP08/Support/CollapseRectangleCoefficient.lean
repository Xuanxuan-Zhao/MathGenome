import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.CollapseRectangleMaps
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.CollapseRectangleRank
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.CollapseRectangleTransport
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.CollapseRectangleCoefficient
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

section
variable [CWStructure X] {a : classes (bare p l) (n+k+l)}
  {G : Geometric p q k l n a} {hp : Spherical p k} {hq : Spherical q l}
  {op : Orientation p k} {b : ℤ} (H : Rows G hp hq op b)

/-- The input identification can be made along any path from the reference point.
The output path may be chosen independently. -/
lemma transported {x y : X} {δ : Path H.C.base x} {γ : Path x y}
    {v : Square (atPoint p H.C.base) (atPoint p x)}
    {w : Square (atPoint q x) (atPoint q y)}
    (hv : Along p δ v) (hw : Along q γ w) (z : mapsAt G.O p q k l b x) :
    H.M.frame y (H.sites y (H.rank (F q y)
      (post G.O _ (G.O.liftMap (ptMap w.map) (k+(-b).toNat))
        (G.P.pre _ (G.O.liftMap (ptMap v.map) (l+b.toNat)) z)))) =
      H.M.frame x (H.M.atSite x z) := by
  have hd : ∀ j, degreeInjective.{u} j
    | 0 => degreeZero
    | j+1 => Degree.degree j
  have rig : Rigidity op := rigidityOfDegree hp op (hd k)
  have e := upTrack G.O (rig v (H.C.generator x) (positiveAlong op hv) (H.C.positive x))
    (l+b.toNat)
  have ep : G.P.pre _ (G.O.liftMap (ptMap v.map) (l+b.toNat)) z =
      G.P.pre _ (G.O.liftMap (ptMap (H.C.generator x).map) (l+b.toNat)) z :=
    pre_track G.O G.P _ e z
  rw [ep,H.natural,H.evaluate]
  exact (congrArg (H.M.frame y) (H.along γ w hw _).symm).trans (H.M.parallel γ _)

variable {r i : ℤ} (J : Rows G hp hq op (r-i))

lemma singleInput (hr : 0 ≤ r) (u : CellAt X r.toNat)
    (v : diskCo G.O p q k l (r-i) r.toNat u) :
    let x := (Entries.column G r i hr).symm (Pi.single u v)
    diskInputValue J _ (inputIndex (G := G) r i hr x) u =
      J.M.frame (point _ u) (J.M.atSite (point _ u)
        (((sectionDisks G (r-i) J.M hp.1 hq.1).diskAction _ u).shift v)) := by
  intro x
  have h : Entries.column G r i hr x u = v := by
    unfold x
    rw [AddEquiv.apply_symm_apply,Pi.single_eq_same]
  unfold diskInputValue
  exact congrArg (fun y => J.M.frame (point _ u) (J.M.atSite (point _ u)
    (((sectionDisks G (r-i) J.M hp.1 hq.1).diskAction _ u).shift y))) h

def law (R : RectangleModel G r i) (hr : 0 ≤ r) (hs : r ≤ n) (m : ℕ) (β : ℤˣ) : Prop :=
  ∀ (u : CellAt X r.toNat) (v : diskCo G.O p q k l (r-i) r.toNat u),
    let x := (Entries.column G r i hr).symm (Pi.single u v)
    ∀ s : strict p q k l r i m, concentrated u s →
    Encodes p q k l G.O r i m s ((G.model.localIso r i).iso.symm (G.model.sec.e r i x)) →
    ∀ (t : CellAt X ((n:ℤ)-r).toNat) (g : Maps (M G i m u t)
      (stage (projectedTarget q k n r i) m)), outgoing R u t s g →
    ∀ Z : Label G u t, Cut.readCell J hs t
      (cls (D := sphere (n+k+l+(-i).toNat)) (E := projectedTarget q k n r i) m
        (FibreStableCone.comp g (inclusionAt (r := r) i m Z))) =
      (β : ℤ) • diskInputValue J _ (inputIndex (G := G) r i hr x) u
end

def strong : Prop :=
    ∀ {X U V : TopCat.{u}} [CWStructure X] [ConnectedSpace X]
      (n : ℕ) (z : PDSpec.Absolute X n) (h : PDSpec.finiteComplex.{u,u} X n z)
      (p : C(U,X)) (q : C(V,X)) (k l : ℕ) (hp : Spherical p k) (hq : Spherical q l)
      (op : Orientation p k) (_ : Orientation q l),
      let D := bundle n z h p k hp op
      ∀ (C : Data D n), compatible C →
      ∀ (a : Collapse D n l) (w : PDSpec.cycles (X := X) ∅ n),
      (PDSpec.cls w = z ∨ PDSpec.cls w = -z) →
      PDSpec.orientedSpace.{u,u} X n (PDSpec.cls w) → Normalized C l a (PDSpec.cls w) →
      ∀ (G : Geometric p q k l n a) (r i : ℤ) (hr : 0 ≤ r) (hs : r ≤ n),
      let : Finite (Σ j, Cell X j) := h.1
      ∃ (H : Rows G hp hq op (r-i)) (R : RectangleModel G r i),
        R.base = H.C.base ∧ Factors R ∧
        ∃ N : ℕ, ∀ m : ℕ, N ≤ m → ∃ β : ℤˣ, law H R hr hs m β

theorem toSpec (hstrong : strong.{u}) : CoefficientSpec.calculation.{u} := by
  intro X U V cw conn n z h p q k l hp hq op oq D C hc a w hw pd ha G r i hr hs
  let : Finite (Σ j, Cell X j) := h.1
  obtain ⟨H,R,hbase,hf,N,hn⟩ := hstrong n z h p q k l hp hq op oq C hc a w hw pd ha G r i hr hs
  let A := sectionDisks G (r-i) H.M hp.1 hq.1
  refine ⟨H.M,H.C,H.sites,H.ω,H.co,H.ch,A.charts,A.diskAction,H.σ,R,
    H.input,H.transport,H.along,fun j => congrFun H.coProduct j,?_,H.start,
    H.sectionValue,hbase,hf,N,?_⟩
  · intro j c y
    rw [H.chShift]
    exact H.thomValue j c y
  intro m hm
  obtain ⟨β,hβ⟩ := hn m hm
  refine ⟨β,?_⟩
  intro u v x s hu he t g hg Z y y'
  rw [H.chShift]
  exact (hβ u v s hu he t g hg Z).trans
    (congrArg (fun a => (β : ℤ) • a) (singleInput H hr u v))

section
variable {D E : Sectioned pt.{u}} {j : ℕ}
lemma descendDisk (f : C(disk.{u} j × D.total,E.total))
    (hl : ∀ a, a ∈ rim j → ∀ y, f (a,y) = E.sec .unit)
    (hr : ∀ a, f (a,D.sec .unit) = E.sec .unit) :
    ∃ g : Maps (stage D j) E, ∀ a y, g.map ((DiskModel.sphere D j).pair (a,y)) = f (a,y) := by
  obtain ⟨g,hg,e⟩ := (DiskModel.sphere D j).extend (E.sec .unit) f hl hr
  exact ⟨⟨g,fun _ => rfl,fun _ => hg,fun _ h => h.elim⟩,e⟩

lemma liftPair (O : Operations.{u}) (f : Maps D E) (a : disk j) (z : D.total) :
    (O.liftMap f j).map ((DiskModel.sphere D j).pair (a,z)) =
      (DiskModel.sphere E j).pair (a,f.map z) := by
  rw [DiskCoordinates.sphereWord,DiskCoordinates.sphereWord,liftWord]
end

section
variable [CWStructure X] {D : Sectioned X} {j : ℕ} {u : CellAt X j} {x : X}
    {K : (chart j u).Homotopy (.const _ x)} (F : Frame D u x K)

def readAt {A : disk j} (z : Slot D u A) := F.get A z.val z.property
def writeAt (A : disk j) (z : (site D x).total) : Slot D u A :=
  ⟨F.put A z,(putProj F _ _).symm⟩
lemma readAxis (A : disk j) : readAt F (axis D u A) = (site D x).sec .unit :=
  getAxis _ _ _ _ rfl
lemma writeAxis (A : disk j) : writeAt F A ((site D x).sec .unit) = axis D u A :=
  Subtype.ext (putAxis F A)
lemma readContinuous {Y : Type u} [TopologicalSpace Y] {A : Y → disk j}
    {z : ∀ w, Slot D u (A w)} (ha : Continuous A) (hz : Continuous fun w => (z w).val) :
    Continuous fun w => readAt F (z w) := getCont F ha hz _
end

section
variable [CWStructure X] [Finite (Σ j, Cell X j)] {a : classes (bare p l) (n+k+l)}
  {G : Geometric p q k l n a} {r i : ℤ} {m : ℕ} (R : RectangleModel G r i)
  (u : CellAt X r.toNat) (t : CellAt X ((n:ℤ)-r).toNat)

abbrev localTarget (q : C(V,X)) (k : ℕ) (i : ℤ) (m : ℕ) {j : ℕ} (c : CellAt X j) :=
  site (codomain q k (i.toNat+m)) (point j c)

def evaluateAt (hr : 0 ≤ r) (s : strict p q k l r i m) (A : disk r.toNat)
    (z : (normal k l ((-i).toNat+m)).total) :=
  readAt (R.front m u) (applySlot (by omega) s (enter R u A z))

lemma evaluatedDisk (hr : 0 ≤ r) (s : strict p q k l r i m) :
    ∃ f : Maps (stage (normal k l ((-i).toNat+m)) r.toNat) (localTarget q k i m u),
      ∀ A z, f.map ((DiskModel.sphere _ r.toNat).pair (A,z)) = evaluateAt R u hr s A z := by
  refine descendDisk ⟨fun z => evaluateAt R u hr s z.1 z.2,?_⟩ ?_ ?_
  · unfold evaluateAt
    apply readContinuous _ continuous_fst
    apply applyCont
    exact putCont (R.input m u) continuous_fst ((R.ref m).write.map.continuous.comp continuous_snd)
  · intro A h z
    change evaluateAt R u hr s A _ = _
    rw [evaluateAt,applyRim _ _ _ h,readAxis]
  · intro A
    have h : enter (m := m) R u A ((normal k l ((-i).toNat+m)).sec .unit) =
        axis (domain p l ((-i).toNat+m)) u A :=
      Subtype.ext ((congrArg ((R.input m u).put A) ((R.ref m).write.based .unit)).trans (putAxis _ _))
    change evaluateAt R u hr s A _ = _
    rw [evaluateAt,h,applyAxis,readAxis]

def between (m : ℕ) (Z : Label G u t) :
    Maps (localTarget q k i m u) (localTarget q k i m t) where
  map := ⟨fun z => readAt (R.rear m t) (relay i m Z (writeAt (R.front m u) Z.val.2.1 z)),by
    apply readContinuous _ continuous_const
    apply relayCont continuous_const
    exact putCont _ continuous_const continuous_id⟩
  «over» _ := rfl
  based _ := by
    change readAt _ (relay _ _ _ (writeAt _ _ _)) = _
    rw [writeAxis,relayAxis,readAxis]
  vanishes _ h := h.elim

def insertAt (hs : r ≤ n) (m : ℕ) (B : disk ((n:ℤ)-r).toNat)
    (z : (localTarget q k i m t).total) :=
  emit G r i m (by omega) (writeAt (R.rear m t) B z)

lemma insertedDisk (hs : r ≤ n) (m : ℕ) :
    ∃ f : Maps (stage (localTarget q k i m t) ((n:ℤ)-r).toNat)
      (stage (projectedTarget q k n r i) m),
      ∀ B z, f.map ((DiskModel.sphere _ _).pair (B,z)) = insertAt R t hs m B z := by
  refine descendDisk ⟨fun z => insertAt R t hs m z.1 z.2,?_⟩ ?_ ?_
  · unfold insertAt
    apply emitCont
    exact putCont _ continuous_fst continuous_snd
  · intro B h z
    exact emitZero (by omega) _ (.inr h)
  · intro B
    exact emitZero (by omega) _ (.inl (writeAxis _ _))
end
section
variable {D E T : Sectioned pt.{u}}
lemma renameInput (h : D = E) (f : Maps D T) (z : D.total) :
    (renameMap h rfl f).map (changePoint h z) = f.map z := by subst E; rfl

lemma diskExt {j : ℕ} {f g : Maps (stage D j) T}
    (h : ∀ A z, f.map ((DiskModel.sphere D j).pair (A,z)) =
      g.map ((DiskModel.sphere D j).pair (A,z))) : f = g := by
  apply extMap
  intro z
  rcases (DiskModel.sphere D j).cover z with rfl|⟨A,y,rfl⟩
  · exact (f.based .unit).trans (g.based .unit).symm
  exact h A y
end

section
variable [CWStructure X] [Finite (Σ j, Cell X j)] {a : classes (bare p l) (n+k+l)}
  {G : Geometric p q k l n a} {r i : ℤ} {m : ℕ} (R : RectangleModel G r i)
  (u : CellAt X r.toNat) (t : CellAt X ((n:ℤ)-r).toNat)
  (hr : 0 ≤ r) (hs : r ≤ n) (s : strict p q k l r i m)
  {g g' : Maps (M G i m u t) (stage (projectedTarget q k n r i) m)}

omit [Finite (Σ j, Cell X j)] in
lemma uniquePacked (hg : outgoing R u t s g) (hg' : outgoing R u t s g')
    (Z : Label G u t) (A B z) :
    g.map (tag u t Z (R.pack m A B z)) = g'.map (tag u t Z (R.pack m A B z)) := by
  obtain ⟨v,e,w,b,h,o,hv,hw,hb,ho,eq⟩ := hg Z A B z
  obtain ⟨v',e',w',b',h',o',hv',hw',hb',ho',eq'⟩ := hg' Z A B z
  have ev : v = v' := Subtype.ext (hv.trans hv'.symm)
  subst v'
  have ew : w = w' := Subtype.ext (hw.trans hw'.symm)
  subst w'
  have eb : b = b' := Subtype.ext (hb.trans hb'.symm)
  subst b'
  have eo : o = o' := Subtype.ext (ho.trans ho'.symm)
  subst o'
  exact eq.trans eq'.symm

lemma canonical (hc : R.charts = DiskCoordinates.standard) (hg : outgoing R u t s g) :
    Sends R u t hr hs s g := by
  obtain ⟨g',hg'⟩ := outgoingExists R u t hr hs s hc
  intro Z A B z
  exact (uniquePacked R u t s hg (outgoingOfSends R u t hr hs s hg') Z A B z).trans
    (hg' Z A B z)

lemma packedExt {T : Sectioned pt.{u}} {f g : Maps (S n k l i m) T}
    (hc : R.charts = DiskCoordinates.standard)
    (h : ∀ A B z, f.map (R.pack m A B z) = g.map (R.pack m A B z))
    (hr : 0 ≤ r) (hs : r ≤ n) : f = g := by
  apply extMap
  intro y
  let e := orderEq (k := k) (l := l) (n := n) r i m (by omega)
  have ey : changePoint e (changePoint e.symm y) = y := undoPoint e.symm _
  rw [← ey]
  rcases (DiskModel.sphere _ ((n:ℤ)-r).toNat).cover (changePoint e.symm y) with h₀|⟨B,v,h₀⟩
  · rw [h₀,DiskModel.base,changeAxis,f.based,g.based]
  rw [h₀]
  rcases (DiskModel.sphere _ r.toNat).cover v with rfl|⟨A,z,rfl⟩
  · rw [DiskModel.Smash.right,DiskModel.base,changeAxis,f.based,g.based]
  have eq := h A B z
  rw [packEq R hc hr hs] at eq
  exact eq

/-- Only the middle map depends on the label, even on chart boundaries. -/
lemma fixedFactor (hc : R.charts = DiskCoordinates.standard) (hg : outgoing R u t s g)
    (Z : Label G u t)
    (f : Maps (stage (normal k l ((-i).toNat+m)) r.toNat) (localTarget q k i m u))
    (hf : ∀ A z, f.map ((DiskModel.sphere _ r.toNat).pair (A,z)) = evaluateAt R u hr s A z)
    (o : Maps (stage (localTarget q k i m t) ((n:ℤ)-r).toNat)
      (stage (projectedTarget q k n r i) m))
    (ho : ∀ B z, o.map ((DiskModel.sphere _ _).pair (B,z)) = insertAt R t hs m B z) :
    comp g (inclusionAt (r := r) i m Z) =
      renameMap (orderEq (k := k) (l := l) (n := n) r i m (by omega)) rfl
        (comp o (G.O.liftMap (comp (between R u t m Z) f) ((n:ℤ)-r).toNat)) := by
  refine packedExt R hc ?_ hr hs
  intro A B z
  refine (canonical R u t hr hs s hc hg Z A B z).trans ?_
  rw [packEq R hc hr hs,renameInput]
  change _ = o.map ((G.O.liftMap _ _).map _)
  rw [liftPair,ho]
  change _ = insertAt R t hs m B ((between R u t m Z).map (f.map _))
  rw [hf]
  rfl
end

section
open FibreCone FilteredPairing.Transport FibreThomTower
variable (O : Operations.{u}) (L : Cancellation O) (a : ℕ) (D : Sectioned pt.{u})

def raiseSource : ∀ t, ab O (src a) D ≃+ ab O (src (a+t)) (stage D t)
  | 0 => AddEquiv.refl _
  | t+1 => (raiseSource t).trans (suspendClass O L (src (a+t)) (stage D t))


def extra (b : ℕ) : ∀ t, Word t → (stage D b).total → (stage D (b+t)).total
  | 0, _, z => z
  | t+1, w, z => (stage D (b+t)).latitude (w.1,extra b t w.2 z)

variable {O L a} {v : Arrow.{u}} {b c d : ℕ}

lemma routeStep (B : Sectioned pt.{u}) (f : Maps B (cone (O.liftMap v.v b)))
    (s : One O L v a b) (x : ab O (src a) B) :
    s.change.middle (post O (src a) f x) =
      post O (src (a+1)) (comp s.coneMap (up f)) (suspendClass O L (src a) B x) := by
  rw [s.middle,← post_comp]
  apply congrArg (post O _ s.coneMap)
  apply (suspendClass O L (src a) _).symm.injective
  rw [AddEquiv.symm_apply_apply]
  exact ((natural O L (src a) f _).trans
    (congrArg (post O (src a) f) ((suspendClass O L (src a) B).symm_apply_apply x))).symm

/-- Follow every step of the middle vertex. The additional coordinates stay
outside the inclusion and pass inside the cylinder without reversing its time. -/
lemma routeMap {P : Change O v a b c d} (h : Route O L v a b P) :
    ∃ t : ℕ, c = a+t ∧ d = b+t ∧
      ∃ f : Maps (stage (cone (O.liftMap v.v b)) t) (cone (O.liftMap v.v (b+t))),
        (∀ w y, f.map (atWord _ t w ((incl (O.liftMap v.v b)).map y)) =
          (incl _).map (extra v.V b t w y)) ∧
        (∀ w s z, f.map (atWord _ t w (cyl (O.liftMap v.v b) (s,z))) =
          cyl _ (s,extra v.U b t w z)) ∧
        ∀ x, HEq (P.middle x)
          (post O (src (a+t)) f (raiseSource O L a _ t x)) := by
  induction h with
  | start =>
    refine ⟨0,rfl,rfl,ident _,fun _ _ => rfl,fun _ _ _ => rfl,?_⟩
    intro x
    exact heq_of_eq (post_ident O _ x).symm
  | @next c d P h s ih =>
    obtain ⟨t,rfl,rfl,f,hf,hg,he⟩ := ih
    refine ⟨t+1,rfl,rfl,comp s.coneMap (up f),?_,?_,?_⟩
    · rintro ⟨u,w⟩ y
      change s.coneMap.map ((up f).map ((stage _ t).latitude (u,atWord _ t w _))) = _
      rw [up_lat,hf,s.base]
      rfl
    · rintro ⟨u,w⟩ j z
      change s.coneMap.map ((up f).map ((stage _ t).latitude (u,atWord _ t w _))) = _
      rw [up_lat,hg,s.side]
      rfl
    · intro x
      apply heq_of_eq
      change s.change.middle (P.middle x) = _
      rw [eq_of_heq (he x)]
      exact routeStep _ _ s _
end
section
open CellPages.ThomIncidence.Degree
variable (O : Operations.{u}) (L : Cancellation O) (l : ℕ) (b : ℤ)

def readingSign (ε : ℕ → Bool) : ℕ → ℤˣ
  | 0 => 1
  | j+1 => (if ε j then -1 else 1) * readingSign ε j

/-- The incidence corrections in the geometric shifts contribute one unit
for the entire dimension, independent of even the choice of target space. -/
lemma reading_eq (ε : ℕ → Bool) (j : ℕ) (D : Sectioned pt.{u})
    (x : CellPages.ThomIncidence.Degree.G O l b j D) :
    (readings O L l b ε j).iso D x = (readingSign ε j : ℤ) •
      (readings O L l b (fun _ => false) j).iso D x := by
  induction j with
  | zero => simp [readingSign,readings]
  | succ j ih =>
    simp only [readings,nextReading,AddEquiv.trans_apply,readingSign,Units.val_mul,mul_smul]
    cases ε j <;> simp [twist,ih]

variable [CWStructure X] [Finite (Σ j, Cell X j)] {a : classes (bare p l) (n+k+l)}
    {G : Geometric p q k l n a} {hp : Spherical p k} {hq : Spherical q l}
    {op : Orientation p k} {b : ℤ} (H : Rows G hp hq op b)
omit [Finite (Σ j, Cell X j)] in
lemma unsignedShift (d : ℕ) :
    ∃ σ : ℤˣ, ∀ t z, H.shifts d t z =
      (σ : ℤ) • geometricShift G b hq (fun _ => false) d t z := by
  obtain ⟨ε,h⟩ := H.controlled
  refine ⟨readingSign ε d,?_⟩
  intro t z
  rw [h]
  exact reading_eq G.O G.L l b ε d (F q (point d t)) _
end

namespace Representative
open FibreThomTower CellPages.ThomIncidence.Degree
variable {O : Operations.{u}} (L : Cancellation O)
    {A B D E S T : Sectioned pt.{u}}

variable {f : Maps A B} {w : ℕ}
lemma recast {x : ab O D E} (h : presents O f w x) (a : D = S) (b : E = T) :
    presents O f w (DiskCoordinates.reindex O a b x) := by subst S T; exact h

lemma composeRename (a : A = D) (b : B = E) (c : D = S) (d : E = T) :
    renameMap c d (renameMap a b f) = renameMap (a.trans c) (b.trans d) f := by
  subst D E S T; rfl

lemma drop {x : ab O D.suspend E.suspend} (h : presents O f w x) :
    presents O f (w+1) (L.drop D E ∅ x) := by
  obtain ⟨a,b,rfl⟩ := h
  refine ⟨a.trans (tail_eq D w),b.trans (tail_eq E w),?_⟩
  rw [L.formula,composeRename]

lemma cancel (m : ℕ) {x : ab O (stage D m) (stage E m)} (h : presents O f w x) :
    presents O f (w+m) (DiskCoordinates.cancel O L D E m x) := by
  induction m generalizing w with
  | zero => exact h
  | succ m ih =>
    rw [show w+(m+1) = w+1+m by omega]
    exact ih (drop L h)

lemma cancelRank (d e m : ℕ) {x : grp O (d+m) (e+m) D} (h : presents O f w x) :
    presents O f (w+m) (cancelBoth O L d e D m x) := by
  induction m generalizing w with
  | zero => exact h
  | succ m ih =>
    rw [show w+(m+1) = w+1+m by omega]
    exact ih (drop L h)

lemma lowerOne (a' b' a b : ℕ) (s : Step a' b' a b)
    {x : grp O a' b' D.suspend} (h : presents O f w x) :
    presents O f (w+(a'-a)) (ThomIncidence.Degree.lower O L a' b' a b s D x) := by
  have e : presents O f w (recode O a' (tail_eq D b') x) :=
    recast h rfl (tail_eq D b')
  unfold ThomIncidence.Degree.lower
  rw [AddEquiv.trans_apply]
  rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [show a+1-a = 1 by omega]
    unfold FibreThomTower.align
    rw [dite_eq_left rfl]
    exact drop L e
  · rw [Nat.sub_self]
    unfold FibreThomTower.align
    rw [dite_eq_right (Nat.ne_of_lt (Nat.lt_succ_self _))]
    exact e

lemma initialMap (a' b' a b : ℕ) (ea : a' = a) (eb : b' = b)
    {x : grp O a' b' D} (h : presents O f w x) :
    presents O f w (initial O a' b' a b ea eb D x) := by subst a b; exact h

lemma unsigned (l : ℕ) (b : ℤ) (j : ℕ)
    {x : CellPages.ThomIncidence.Degree.G O l b j D} (h : presents O f w x) :
    presents O f (w+(ThomIncidence.NormalDisk.a l b j - (b+l).toNat)) ((readings O L l b (fun _ => false) j).iso D x) := by
  induction j generalizing w with
  | zero =>
    rw [show ThomIncidence.NormalDisk.a l b 0 - (b+l).toNat = 0 by
      unfold ThomIncidence.NormalDisk.a FibreThomTower.pos; omega, Nat.add_zero]
    unfold readings ThomIncidence.Degree.start
    exact initialMap _ _ _ _ _ _ h
  | succ j ih =>
    simp only [readings,nextReading,AddEquiv.trans_apply,twist,Bool.false_eq_true,
      ite_false,AddEquiv.refl_apply]
    have hi := ih (lowerOne L _ _ _ _ (ThomIncidence.NormalDisk.step l b j) h)
    convert hi using 1 <;> try rfl
    unfold ThomIncidence.NormalDisk.a FibreThomTower.pos
    omega

lemma unique {x y : ab O D E} (hx : presents O f w x) (hy : presents O f w y) :
    x = y := by
  obtain ⟨a,b,rfl⟩ := hx
  obtain ⟨c,d,rfl⟩ := hy
  rfl
lemma raise (d m : ℕ) {x : ab O (src d) D} (h : presents O f (w+m) x) :
    presents O f w (raiseSource O L d D m x) := by
  induction m generalizing w with
  | zero => exact h
  | succ m ih =>
    rw [show w+(m+1) = w+1+m by omega] at h
    have e := ih h
    obtain ⟨a,b,e⟩ := e
    let U := src.{u} (d+m)
    let V := stage D m
    let a' : A = stage U.suspend w := a.trans (tail_eq U w).symm
    let b' : B = stage V.suspend w := b.trans (tail_eq V w).symm
    refine ⟨a',b',?_⟩
    let := O.group U V ∅
    let := O.group U.suspend V.suspend ∅
    change (L.drop U V ∅).symm (raiseSource O L d D m x) = _
    apply (L.drop U V ∅).injective
    rw [AddEquiv.apply_symm_apply,L.formula,composeRename]
    exact e
end Representative
section
open FibreThomTower Representative
variable (O : Operations.{u}) (P : Precomposition O) (L : Cancellation O)

include L
/-- The comparison is chosen with a specified suspended source and preserves
the exact finite representative, increasing its height by the cancelled rank. -/
lemma adjust (A : Sectioned pt.{u}) (c d e t : ℕ) (ha : A = src (d+t)) (hc : c = e+t) :
    ∃ f : ∀ D : Sectioned pt.{u}, ab O A (stage D c) ≃+ grp O d e D,
      (∀ {D E} (v : Maps D E) x, f E (post O A (O.liftMap v c) x) =
        induced O v d e (f D x)) ∧
      ∀ {B C D : Sectioned pt.{u}} {g : Maps B C} {m x}, presents O g m x →
        presents O g (m+t) (f D x) := by
  subst A c
  exact ⟨fun D => cancelBoth O L d e D t,fun v x => cancelBoth_natural O L d e v t x,
    fun h => cancelRank L d e t h⟩

lemma specifiedRank {x : X} (v : Maps (sphere k) (F p x)) (w : Maps (F p x) (sphere k))
    (hv : Track (comp v w) (ident _)) (hw : Track (comp w v) (ident _)) (l : ℕ) (b : ℤ) :
    ∃ f : ∀ D : Sectioned pt.{u},
      ab O (stage (F p x) (l+b.toNat)) (stage D (k+(-b).toNat)) ≃+
        grp O (b+l).toNat (-(b+l)).toNat D,
      (∀ {D E} (u : Maps D E) z,
        f E (post O _ (O.liftMap u (k+(-b).toNat)) z) =
          induced O u (b+l).toNat (-(b+l)).toNat (f D z)) ∧
      ∀ {B C D : Sectioned pt.{u}} {g : Maps B C} {m z},
        presents O g m (P.pre (stage D (k+(-b).toNat)) (O.liftMap v (l+b.toNat)) z) →
        presents O g (m+(k+(-b).toNat-(-(b+l)).toNat)) (f D z) := by
  let t := k+(-b).toNat-(-(b+l)).toNat
  have ha : stage (sphere.{u} k) (l+b.toNat) = src ((b+l).toNat+t) := by
    unfold sphere
    rw [DiskModel.stages,show k+(l+b.toNat) = (b+l).toNat+t by unfold t; omega]
  obtain ⟨f,hf,hr⟩ := adjust O L _ (k+(-b).toNat) (b+l).toNat (-(b+l)).toNat t ha
    (by unfold t; omega)
  let a := fun T => CellPages.SectionIncidence.preEquiv O P T _ _ (liftInverse O v w hw (l+b.toNat)) (liftInverse O w v hv (l+b.toNat))
  refine ⟨fun D => (a _).trans (f D),?_,?_⟩
  · intro D E u z
    exact (congrArg (f E) (pull_post O P (O.liftMap v (l+b.toNat))
      (O.liftMap u (k+(-b).toNat)) z)).trans (hf u _)
  · intro B C D g m z h
    exact hr h
end
section
open FibreThomTower Representative
variable [CWStructure X] [ConnectedSpace X] [Finite (Σ j, Cell X j)]
  {a : classes (bare p l) (n+k+l)} (G : Geometric p q k l n a)
  (hp : Spherical p k) (hq : Spherical q l) (op : Orientation p k)
  (oq : Orientation q l) (r i : ℤ)

def matched {hp : Spherical p k} {hq : Spherical q l} {op : Orientation p k}
    {G : Geometric p q k l n a} {r i : ℤ} (H : Rows G hp hq op (r-i))
    (R : RectangleModel G r i) : Prop :=
  let b := r-i
  R.base = H.C.base ∧ R.charts = DiskCoordinates.standard ∧
  ∃ v : Maps (sphere k) (F p H.C.base), HEq (R.ref 0).fromSphere v ∧
    ∀ {B C D : Sectioned pt.{u}} {g : Maps B C} {m z},
      presents G.O g m (G.P.pre (stage D (k+(-b).toNat)) (G.O.liftMap v (l+b.toNat)) z) →
      presents G.O g (m+(k+(-b).toNat-(-(b+l)).toNat)) (H.rank D z)

include oq in
lemma chooseMatched (hr : 0 ≤ r) (hs : r ≤ n) :
    ∃ (H : Rows G hp hq op (r-i)) (R : RectangleModel G r i), matched H R ∧ Factors R := by
  let b := r-i
  obtain ⟨J⟩ := rows G hp hq op b oq
  obtain ⟨s,es⟩ := modelHomeo.{u} k
  have h : ConeEquiv (atPt (Degree.model.{u} k)) (sphere k) := homeoEquiv s es
  obtain ⟨w,v,hv,hw⟩ := DiskModel.chain (fibreModel p k hp J.C.base) h
  obtain ⟨R,hR,ev,hc⟩ := modelWith G r i hr hs hp hq J.C.base v w hv hw
  obtain ⟨f,hf,hrep⟩ := specifiedRank G.O G.P G.L v w hv hw l b
  let e := fun x => (f (F q x)).symm.trans (J.C.ch x)
  have eapply (x) z : e x (f (F q x) z) = J.C.ch x z :=
    congrArg (J.C.ch x) ((f (F q x)).symm_apply_apply z)
  have along : thomTransport G.O q l b (withThomSites G.O J.M e) := by
    intro x y γ u hu z
    obtain ⟨z,rfl⟩ := (f (F q x)).surjective z
    change J.M.sys.transport _ (e x (f (F q x) z)) =
      e y (induced G.O (ptMap u.map) _ _ (f (F q x) z))
    rw [eapply,← hf,eapply]
    exact J.C.output γ u hu z
  obtain ⟨t,ch,ht,hshift,hch⟩ :=
    thomLayers G hp hq op oq b (withThomSites G.O J.M e) along J.ω
  let H : Rows G hp hq op b :=
    { J with sites := e, along := along, rank := f, natural := hf,
             evaluate := fun x z => by rw [eapply,← J.C.eval,J.input],
             shifts := t, controlled := ht, ch := ch, chShift := hshift, thomValue := hch }
  exact ⟨H,R,⟨hR,hc,v,ev,hrep⟩,factors R hc hr hs⟩
end
section
open CollapseOrientation SphereAction
lemma cyclicIso {G H : ModuleCat.{u} ℤ} (f : G ≅ H) {x : G}
    (hx : Function.Bijective (fun a : ℤ => a • x)) :
    Function.Bijective (fun a : ℤ => a • f.hom.hom x) := by
  rw [show (fun a : ℤ => a • f.hom.hom x) = f.toLinearEquiv ∘ (fun a : ℤ => a • x) from
    funext fun a => (map_zsmul f.hom.hom a x).symm]
  exact f.toLinearEquiv.bijective.comp hx

lemma cyclicSource (s : Source.{u}) (d m : ℕ) :
    Function.Bijective (fun a : ℤ => a • s.generator d m) := by
  have := (frameIso ((s.stable d).frame m) ((d:ℤ)+m)).1
  exact cyclicIso (asIso (push ((s.stable d).frame m).map ((d:ℤ)+m)))
    (cyclicIso (shift (s.stable d).step d m).symm
      (cyclicIso (eqToIso (congrArg (R (iter zeroSphere d)) (zero_add (d:ℤ))))
        (cyclicIso (shift s.tower.step 0 d).symm s.generates)))

lemma imageGenerator {D T : Sectioned pt.{u}} (i : ℤ)
    (g : Maps D T) (e : Maps T D)
    (he : Track (comp e g) (ident _)) (hg : Track (comp g e) (ident _))
    {z : R (pointed D) i} (hz : Function.Bijective (fun a : ℤ => a • z)) :
    Function.Bijective (fun a : ℤ => a • (push (underlying g) i).hom z) := by
  let f : R (pointed D) i ≅ R (pointed T) i :=
    ⟨push (underlying g) i,push (underlying e) i,
      (compPush (underlying e) (underlying g) i).symm.trans ((trackPush he i).trans (idPush _ i)),
      (compPush (underlying g) (underlying e) i).symm.trans ((trackPush hg i).trans (idPush _ i))⟩
  exact cyclicIso f hz

/-- One unit works for all postcompositions of two parameter orderings.
In particular, no orientation of the varying target is needed for this step. -/
lemma orderSign (O : Operations.{u}) (L : Cancellation O) (s : Source.{u})
    {m : ℕ} {T : Sectioned pt.{u}} (hn : 2 ≤ n+m)
    (f g : Maps (stage (sphere n) m) T) (a b : Maps T (stage (sphere n) m))
    (ha : Track (comp a f) (ident _)) (hf : Track (comp f a) (ident _))
    (hb : Track (comp b g) (ident _)) (hg : Track (comp g b) (ident _)) :
    ∃ ε : ℤˣ, ∀ {B : Sectioned pt.{u}} (v : Maps T (stage B m)),
      (show ab O (sphere n) B from cls (D := sphere n) (E := B) m (comp v f)) =
      (ε : ℤ) • (show ab O (sphere n) B from cls (D := sphere n) (E := B) m (comp v g)) := by
  have hz := cyclicSource s n m
  have x := imageGenerator ((n:ℤ)+m) f a ha hf hz
  have y := imageGenerator ((n:ℤ)+m) g b hb hg hz
  obtain ⟨ε,hε⟩ : ∃ ε : ℤˣ,
      (push (underlying f) ((n:ℤ)+m)).hom (s.generator n m) =
        (ε : ℤ) • (push (underlying g) ((n:ℤ)+m)).hom (s.generator n m) := by
    rcases signed _ _ y x.2 with e|e
    · exact ⟨1,by simpa using e⟩
    · exact ⟨-1,by simpa using e⟩
  exact ⟨ε,fun v => evaluateDegree O L hn f g v _ _ hz.2 hε b hb hg⟩
end
namespace Blocks
open CellPages.SectionIncidence.Interval.Latitude
variable {D E F : Sectioned pt.{u}} (O : Operations.{u}) (P : Precomposition O) (L : Cancellation O)

/-- Move the inner block of j coordinates past all d outer coordinates. -/
def flip (D : Sectioned pt.{u}) (d : ℕ) :
    ∀ j, Maps (stage (stage D j) d) (stage (stage D d) j)
  | 0 => ident _
  | j+1 => comp (up (flip D d j)) (exchange (stage D j) d)

lemma flipWord (d j : ℕ) (w : Word d) (v : Word j) (x : D.total) :
    (flip D d j).map (atWord (stage D j) d w (atWord D j v x)) =
      atWord (stage D d) j v (atWord D d w x) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change (up (flip D d j)).map ((exchange (stage D j) d).map
      (atWord _ d w ((stage D j).latitude (v.1,atWord D j v.2 x)))) = _
    rw [exchange_word,up_lat,ih]
    rfl

lemma castComp (h : D = E) (e : E = F) : comp (recast e) (recast h) = recast (h.trans e) := by
  subst E F; rfl

lemma flipEq (D : Sectioned pt.{u}) (d j : ℕ) : stage (stage D j) d = stage (stage D d) j := by
  rw [DiskModel.stages,DiskModel.stages,Nat.add_comm j d]

include P L in
lemma flipSign (D : Sectioned pt.{u}) (d j : ℕ) :
    Scales O (flip D d j) (recast (flipEq D d j)) ((-1)^(j*d)) := by
  induction j with
  | zero =>
    rw [Nat.zero_mul,pow_zero]
    unfold Scales
    rw [one_zsmul]
    rfl
  | succ j ih =>
    have h := ih.raise L
    rw [up_recast] at h
    have e := (exchange_sign O P L (stage D j) d).postcomp (up (flip D d j))
    have a := h.precomp P (recast (tail_eq (stage D j) d))
    rw [castComp] at a
    unfold Scales at *
    rw [Nat.succ_mul,add_comm (j*d) d,pow_add,mul_smul]
    exact e.trans (congrArg (((-1:ℤ)^d) • ·) a)

include P L in
lemma flipAcross (d j : ℕ) (f : Maps E (stage (stage D j) d))
    (g : Maps (stage (stage D d) j) F) :
    Scales O (comp g (comp (flip D d j) f))
      (comp g (comp (recast (flipEq D d j)) f)) ((-1)^(j*d)) :=
  ((flipSign O P L D d j).precomp P f).postcomp g
end Blocks
section
open FibreThomTower
variable [CWStructure X] {a : classes (bare p l) (n+k+l)}
  {G : Geometric p q k l n a} {hp : Spherical p k} {hq : Spherical q l}
  {op : Orientation p k} {r i : ℤ} (H : Rows G hp hq op (r-i))

abbrev cellClass (hs : r ≤ n) (t : CellAt X ((n:ℤ)-r).toNat)
    (z : diskCh G.O q l (r-i) _ t) :=
  projectOutput G r i ((Entries.outputCells G r i hs).symm (Pi.single t z))

lemma readSingle (hs : r ≤ n) (t : CellAt X ((n:ℤ)-r).toNat)
    (z : diskCh G.O q l (r-i) _ t) :
    Cut.readCell H hs t (cellClass (G := G) (i := i) hs t z) =
      H.M.frame (point _ t) (H.sites _ (H.shifts _ t z)) := by
  let y := (Entries.outputCells G r i hs).symm (Pi.single t z)
  change Entries.component r i H hs t ((projectOutput G r i).symm (projectOutput G r i y)) = _
  rw [AddEquiv.symm_apply_apply]
  change H.M.frame _ (H.sites _ (H.shifts _ t (Entries.outputCells G r i hs y t))) = _
  unfold y
  rw [AddEquiv.apply_symm_apply,Pi.single_eq_same]

def localValue (u : CellAt X r.toNat) (v : diskCo G.O p q k l (r-i) r.toNat u) :=
  ((sectionDisks G (r-i) H.M hp.1 hq.1).diskAction _ u).shift v

/-- Compare before applying the coefficient frame. Neither the chosen lifts
nor the underlying paths have to be constant as the label varies. -/
def fibreEntry (u : CellAt X r.toNat) (v : diskCo G.O p q k l (r-i) r.toNat u)
    (t : CellAt X ((n:ℤ)-r).toNat) (z : diskCh G.O q l (r-i) _ t) : Prop :=
  let b := r-i
  ∃ (δ : Path H.C.base (point _ u)) (γ : Path (point _ u) (point _ t))
    (a : Square (atPoint p H.C.base) (atPoint p (point _ u)))
    (c : Square (atPoint q (point _ u)) (atPoint q (point _ t))),
    Along p δ a ∧ Along q γ c ∧
    geometricShift G b hq (fun _ => false) _ t z =
      H.rank (F q (point _ t))
        (post G.O _ (G.O.liftMap (ptMap c.map) (k+(-b).toNat))
          (G.P.pre _ (G.O.liftMap (ptMap a.map) (l+b.toNat)) (localValue H u v)))

variable [Finite (Σ j, Cell X j)] (R : RectangleModel G r i)
  (hr : 0 ≤ r) (hs : r ≤ n)

def comparison (m : ℕ) (ε : ℤˣ) : Prop :=
  ∀ (u : CellAt X r.toNat) (v : diskCo G.O p q k l (r-i) r.toNat u),
    let x := (Entries.column G r i hr).symm (Pi.single u v)
    ∀ s : strict p q k l r i m, concentrated u s →
    Encodes p q k l G.O r i m s ((G.model.localIso r i).iso.symm (G.model.sec.e r i x)) →
    ∀ (t : CellAt X ((n:ℤ)-r).toNat) (Z : Label G u t)
      (f : Maps (stage (normal k l ((-i).toNat+m)) r.toNat) (localTarget q k i m u)),
      (∀ A z, f.map ((DiskModel.sphere _ r.toNat).pair (A,z)) = evaluateAt R u hr s A z) →
    ∀ o : Maps (stage (localTarget q k i m t) ((n:ℤ)-r).toNat)
      (stage (projectedTarget q k n r i) m),
      (∀ B z, o.map ((DiskModel.sphere _ _).pair (B,z)) = insertAt R t hs m B z) →
    ∃ z, fibreEntry H u v t z ∧
      (show ab G.O (sphere (n+k+l+(-i).toNat)) (projectedTarget q k n r i) from
        cls (D := sphere (n+k+l+(-i).toNat)) (E := projectedTarget q k n r i) m
          (renameMap (orderEq (k := k) (l := l) (n := n) r i m (by omega)) rfl
            (comp o (G.O.liftMap (comp (between R u t m Z) f) ((n:ℤ)-r).toNat)))) =
      (ε : ℤ) • cellClass (G := G) (i := i) hs t z

lemma lawOfComparison (hc : R.charts = DiskCoordinates.standard)
    {m : ℕ} {ε : ℤˣ} (he : comparison H R hr hs m ε) :
    ∃ β : ℤˣ, law H R hr hs m β := by
  obtain ⟨σ,hσ⟩ := unsignedShift l H ((n:ℤ)-r).toNat
  refine ⟨ε*σ,?_⟩
  intro u v x s hu henc t g hg Z
  obtain ⟨f,hf⟩ := evaluatedDisk R u hr s
  obtain ⟨o,ho⟩ := insertedDisk R t hs m
  obtain ⟨z,⟨δ,γ,a,c,ha,hc',eq⟩,e⟩ := he u v s hu henc t Z f hf o ho
  rw [fixedFactor R u t hr hs s hc hg Z f hf o ho]
  refine (congrArg (Cut.readCell H hs t) e).trans ?_
  rw [map_zsmul,readSingle,
    hσ,eq,map_zsmul,map_zsmul,Units.val_mul,mul_smul]
  exact congrArg (fun y => (ε:ℤ) • (σ:ℤ) • y)
    ((transported H ha hc' (localValue H u v)).trans (singleInput H hr u v).symm)
end

section
variable [CWStructure X] [Finite (Σ j, Cell X j)] {a : classes (bare p l) (n+k+l)}
  {G : Geometric p q k l n a} {hp : Spherical p k} {hq : Spherical q l}
  {op : Orientation p k} {r i : ℤ} (H : Rows G hp hq op (r-i))
  (R : RectangleModel G r i) (hr : 0 ≤ r) (hs : r ≤ n)

lemma noLabels (h : ∀ (u : CellAt X r.toNat) (t : CellAt X ((n:ℤ)-r).toNat),
    IsEmpty (Label G u t)) (m : ℕ) : comparison H R hr hs m 1 := by
  intro u v x s hu he t Z
  exact (h u t).false Z |>.elim

omit [Finite (Σ j, Cell X j)] in
lemma noCoefficients (h : Subsingleton H.M.constant) (m : ℕ) : law H R hr hs m 1 := by
  intro u v x s hu he t g hg Z
  exact h.elim _ _
end

def diskComparison : Prop :=
  ∀ {X U V : TopCat.{u}} [CWStructure X] [ConnectedSpace X] [Finite (Σ j, Cell X j)]
    {p : C(U,X)} {q : C(V,X)} {k l n : ℕ} {a : classes (bare p l) (n+k+l)}
    (_src : Source.{u}) (hp : Spherical p k) (hq : Spherical q l)
    (op : Orientation p k) (_oq : Orientation q l)
    (G : Geometric p q k l n a) (r i : ℤ) (hr : 0 ≤ r) (hs : r ≤ n)
    (H : Rows G hp hq op (r-i)) (R : RectangleModel G r i), matched H R →
      ∃ N : ℕ, ∀ m : ℕ, N ≤ m → ∃ ε : ℤˣ, comparison H R hr hs m ε

theorem strongOfDisks (hd : diskComparison.{u}) : strong.{u} := by
  intro X U V cw conn n z h p q k l hp hq op oq D C hc a w hw pd ha G r i hr hs
  let : Finite (Σ j, Cell X j) := h.1
  obtain ⟨H,R,hm,hf⟩ := chooseMatched G hp hq op oq r i hr hs
  obtain ⟨N,hN⟩ := hd C.src hp hq op oq G r i hr hs H R hm
  refine ⟨H,R,hm.1,hf,N,?_⟩
  intro m em
  obtain ⟨ε,hε⟩ := hN m em
  exact lawOfComparison H R hr hs hm.2.1 hε

namespace Front
open DiskCoordinates Relative FaceModel DiskModel
open scoped unitInterval
variable [CWStructure X] {O : Operations.{u}} {P : Precomposition O}
  {L : Cancellation O} {b : ℤ} {T : SectionTower O P L p q k l unitParam}
  {M : CellPages.Coordinates (mapsAt O p q k l b)}
  (J : GeometricCoordinates T M) (j : ℕ) (u : CellAt X j) (m : ℕ)

abbrev flatTriv (p : C(U,X)) (x : X) (j l : ℕ) :=
  (withUnit (coneTriv p x j)).iterate l

def feed (p : C(U,X)) (x : X) (j l c m : ℕ) :=
  O.liftMap (O.liftMap (includeBase (DiskCoordinates.flat p x j l) (rim j)) c) m

def readMap (g : Maps (stage (stage (DiskCoordinates.domain p (point j u) j l) (neg j b)) m)
    (stage (stage (rangeObj q (point j u) j k) (pos j b)) m)) :
    C(disk.{u} j × (stage (stage (stage (F p (point j u)) l) (neg j b)) m).total,
      (stage (dst q k b j u) m).total) :=
  (Column.readOut J j u m).comp (g.map.comp
    ((feed (O := O) p (point j u) j l (neg j b) m).map.comp
      (((flatTriv p (point j u) j l).iterate (neg j b)).iterate m).write))

variable (g : Maps (stage (stage (DiskCoordinates.domain p (point j u) j l) (neg j b)) m)
    (stage (stage (rangeObj q (point j u) j k) (pos j b)) m))

lemma onWords (A : disk j) (w : Word m) (v : Word (neg j b))
    (z : (stage (F p (point j u)) l).total) :
    readMap J j u m g (A,atWord _ m w (atWord _ (neg j b) v z)) =
      Column.readOut J j u m (g.map (atWord _ m w (atWord _ (neg j b) v
        ((includeBase (DiskCoordinates.flat p (point j u) j l) (rim j)).map
          ((flatTriv p (point j u) j l).write (A,z)))))) := by
  unfold readMap feed
  simp only [ContinuousMap.comp_apply]
  rw [Column.writeWord,Column.writeWord,liftWord,liftWord]

def edgeZero : Prop :=
  ∀ w v t y, Column.readOut J j u m (g.map (atWord _ m w (atWord _ (neg j b) v
    (cylinder (DiskCoordinates.flat p (point j u) j l) (rim j) (t,y))))) =
      base (stage (dst q k b j u) m)

lemma frontMap (he : edgeZero J j u m g) :
    ∃ f : Maps (stage (stage (stage (stage (F p (point j u)) l) (neg j b)) m) j)
        (stage (dst q k b j u) m),
      ∀ A z, f.map ((DiskModel.sphere _ j).pair (A,z)) = readMap J j u m g (A,z) := by
  refine descendDisk (readMap J j u m g) ?_ ?_
  · intro A ha z
    obtain ⟨w,z,rfl⟩ := BareFace.word_cases _ m z
    obtain ⟨v,z,rfl⟩ := BareFace.word_cases _ (neg j b) z
    rw [onWords]
    let W := flatTriv p (point j u) j l
    let y : part (DiskCoordinates.flat p (point j u) j l) (rim j) :=
      ⟨W.write (A,z),by rw [W.proj]; exact ha⟩
    have eq : cylinder _ (rim j) (0,y) = (includeBase _ (rim j)).map (W.write (A,z)) :=
      Quot.sound (.bottom y)
    rw [← eq]
    exact he w v 0 y
  · intro A
    unfold readMap
    simp only [ContinuousMap.comp_apply]
    erw [Triv.axis,MapRel.based,MapRel.based]
    exact Triv.sec _ _

def reorder (O : Operations.{u}) (D : Sectioned pt.{u}) (j c m : ℕ) :
    Maps (stage (stage (stage D j) c) m) (stage (stage (stage D c) m) j) :=
  comp (Blocks.flip (stage D c) m j) (O.liftMap (Blocks.flip D c j) m)

lemma reorderWord (O : Operations.{u}) (D : Sectioned pt.{u}) (j c m : ℕ)
    (w : Word m) (v : Word c) (a : Word j) (z : D.total) :
    (reorder O D j c m).map (atWord _ m w (atWord _ c v (atWord _ j a z))) =
      atWord _ j a (atWord _ m w (atWord _ c v z)) := by
  change (Blocks.flip _ _ _).map ((O.liftMap (Blocks.flip D c j) m).map _) = _
  rw [liftWord,Blocks.flipWord,Blocks.flipWord]

lemma identityTrack {Y : TopCat.{u}} (D : Sectioned Y) : Track (ident D) (ident D) :=
  ⟨⟨Prod.snd,continuous_snd⟩,fun _ => rfl,fun _ => rfl,fun _ _ => rfl,
    fun _ _ => rfl,fun _ _ h => h.elim⟩

lemma lower (hc : J.charts = standard) (he : edgeZero J j u m g)
    (f : Maps (stage (stage (stage (stage (F p (point j u)) l) (neg j b)) m) j)
        (stage (dst q k b j u) m))
    (hf : ∀ A z, f.map ((DiskModel.sphere _ j).pair (A,z)) = readMap J j u m g (A,z)) :
    (J.diskAction j u).reduction.adj
      (cls (D := src p l b j u) (E := dst q k b j u) m
        (comp f (reorder O (stage (F p (point j u)) l) j (neg j b) m))) =
      cls (D := stage (DiskCoordinates.domain p (point j u) j l) (neg j b))
        (E := stage (rangeObj q (point j u) j k) (pos j b)) m g := by
  let W := flatTriv p (point j u) j l
  let U := DiskCoordinates.domain p (point j u) j l
  let S := DiskCoordinates.flat p (point j u) j l
  let V := FixedReading.full (J.diskAction j u).reduction.right k (pos j b) m
  refine Column.lowerClass J j u (W.read.comp ContinuousMap.snd)
    (fun _ => W.sec) (fun y => (Interval.Points.src_read (J.diskAction j u) y).symm)
    m _ (ident _) (identityTrack _) g ?_ he
  intro w v y
  let z := atWord (stage U (neg j b)) m w
    (atWord U (neg j b) v ((includeBase S (rim j)).map y))
  change g.map z = V.write (S.proj y,f.map ((reorder O _ _ _ _).map
    (atWord _ m w (atWord _ (neg j b) v (atWord _ j (J.charts.word _ _) (W.read y))))))
  rw [reorderWord,hc,← sphereWord,hf,onWords]
  change g.map z = V.write (S.proj y,V.read (g.map (atWord _ m w
    (atWord _ (neg j b) v ((includeBase S (rim j)).map (W.write (S.proj y,W.read y)))))))
  rw [W.wr]
  have hz := V.wr (g.map z)
  unfold z at hz
  erw [g.over,Column.projWord,Column.projWord] at hz
  exact hz.symm

open Column.Tail FilteredPairing.Transport BareFace
def join (c : ℕ) (v : Word c) : ∀ m, Word m → Word (c+m)
  | 0, _ => v
  | m+1, w => (w.1,join c v m w.2)

omit [CWStructure X] in
lemma flattenWord (D : Sectioned X) (c m : ℕ) (v : Word c) (w : Word m) (z : D.total) :
    castTotal (flatten D c m) (atWord (stage D c) m w (atWord D c v z)) =
      atWord D (c+m) (join c v m w) z := by
  induction m with
  | zero => rfl
  | succ m ih =>
    exact (lat (flatten D c m) w.1 _).trans
      (congrArg (fun y => (stage D (c+m)).latitude (w.1,y)) (ih w.2))

omit [CWStructure X] in
lemma renameBack {A B D E : Sectioned X} (a : A = B) (e : D = E) (f : Maps B D)
    (z : A.total) : (renameMap a.symm e f).map z = castTotal e (f.map (castTotal a z)) := by
  subst B E; rfl

lemma fromEdges (f : Maps (stage (Column.layerSource p l j) (neg j b + m))
    (codomain q k (pos j b + m)))
    (he : ∀ w t z, f.map (atWord _ _ w (edge (source p l unitParam) (stepIncl j) (t,z))) =
      (codomain q k (pos j b + m)).sec ((source p l unitParam).proj z.val)) :
    edgeZero J j u m (Column.diskRepresentative J j u m
      (renameMap (flatten _ (neg j b) m).symm (flatten (bare q k) (pos j b) m).symm f)) := by
  intro w v t y
  apply Column.diskZero J j u m _ w v _ ((source p l unitParam).proj (Column.boundaryPoint J j u y).val)
  rw [Column.boundaryEdge,renameBack,flattenWord,he,Column.Tail.sec]
  exact flatten _ _ _

variable {a : classes (bare p l) (n+k+l)}
    (G : Geometric p q k l n a) (hp : Spherical p k) (hq : Spherical q l)
    (M : CellPages.Coordinates (mapsAt G.O p q k l b))

/-- At every encoding height the disk action is represented by the actual
strict evaluation, with the chart block moved through both suspension blocks. -/
lemma encoded {x : coIndex G.S.C b j} {s : strict p q k l j (j-b) m}
    (hs : Encodes p q k l G.O j (j-b) m s
      ((G.model.localIso j (j-b)).iso.symm (G.model.sec.e j (j-b) x))) :
    let S := sectionDisks G b M hp.1 hq.1
    let A := S.diskAction j u
    let D := stage (F p (point j u)) l
    let B := localObj (source p l unitParam) (stepIncl j)
    ∃ g : Maps (stage B (neg j b + m)) (codomain q k (pos j b + m)),
      Encoding.Realizes _ (Encoding.toFlat j s) g ∧
      ∃ f : Maps (stage (stage (stage D (neg j b)) m) j) (stage (dst q k b j u) m),
        (∀ a z, f.map ((DiskModel.sphere _ j).pair (a,z)) =
          readMap S j u m (Column.diskRepresentative S j u m
            (renameMap (flatten B _ m).symm (flatten (bare q k) _ m).symm g)) (a,z)) ∧
        Representative.presents G.O (comp f (reorder G.O D j (neg j b) m))
          (m+(pos j b - (-b).toNat)) (A.shift ((G.model.disks b).product j x u)) := by
  intro S A D B
  obtain ⟨g,hg,eq⟩ := Input.rawInput (G := G) (x := x) hs
  let y := renameMap (flatten B (neg j b) m).symm (flatten (bare q k) (pos j b) m).symm g
  let d := Column.diskRepresentative S j u m y
  have e : edgeZero S j u m d := fromEdges S j u m g hg.2
  obtain ⟨f,hf⟩ := frontMap S j u m d e
  refine ⟨g,hg,f,hf,?_⟩
  have h := reading_cls S j u m y
  change rawEquiv S.data j x = cls (D := rowSource p l b j)
    (E := stage (bare q k) (pos j b)) m y at eq
  rw [← eq] at h
  unfold reading at h
  rw [rawEquiv_apply] at h
  have t : A.trivialize ((G.model.disks b).product j x u) =
      A.reduction.adj (cls (D := src p l b j u) (E := dst q k b j u) m
        (comp f (reorder G.O D j (neg j b) m))) :=
    h.trans (lower S j u m d rfl e f hf).symm
  unfold DiskAction.shift
  rw [AddEquiv.trans_apply,t,AddEquiv.trans_apply,AddEquiv.symm_apply_apply]
  apply Representative.cancel
  apply Representative.recast
  exact ⟨rfl,rfl,rfl⟩
end Front

namespace Blocks
open CellPages.SectionIncidence.Interval.Latitude
variable {O : Operations.{u}} (P : Precomposition O) (L : Cancellation O)
  {A B C D E : Sectioned pt.{u}} {x y : ℤ}

include P in
lemma scaleComp {a b : Maps A B} {c d : Maps B C} (h : Scales O a b x)
    (k : Scales O c d y) : Scales O (comp c a) (comp d b) (x*y) := by
  unfold Scales
  rw [mul_smul]
  exact (h.postcomp c).trans (congrArg (x • ·) (k.precomp P b))

include L in
lemma scaleLift {a b : Maps A B} (h : Scales O a b x) (m : ℕ) :
    Scales O (O.liftMap a m) (O.liftMap b m) x := by
  induction m with
  | zero => rw [O.start,O.start]; exact h
  | succ m ih =>
    rw [step_eq,step_eq]
    exact ih.raise L

lemma liftCast (O : Operations.{u}) (h : A = B) (m : ℕ) :
    O.liftMap (recast h) m = recast (congrArg (fun D => stage D m) h) := by
  induction m with
  | zero => rw [O.start]
  | succ m ih => rw [step_eq,ih,up_recast]

lemma orderEq (D : Sectioned pt.{u}) (j c m : ℕ) :
    stage (stage (stage D j) c) m = stage (stage (stage D c) m) j :=
  (congrArg (fun A => stage A m) (flipEq D c j)).trans (flipEq (stage D c) m j)

include P L in
lemma reorderSign (D : Sectioned pt.{u}) (j c m : ℕ) :
    Scales O (Front.reorder O D j c m) (recast (orderEq D j c m)) ((-1)^(j*(c+m))) := by
  have h := scaleLift L (flipSign O P L D c j) m
  rw [liftCast] at h
  have e := scaleComp P h (flipSign O P L (stage D c) m j)
  rw [castComp,← pow_add,← Nat.mul_add] at e
  exact e

lemma renameScales {f g : Maps A B} (h : Scales O f g x) (a : A = D) (b : B = E) :
    Scales O (renameMap a b f) (renameMap a b g) x := by subst D E; exact h

include L in
lemma signedRep {f g : Maps A B} {m : ℕ} {z : ab O D E}
    (h : Scales O f g x) (he : x*x = 1) (hz : Representative.presents O f m z) :
    Representative.presents O g m (x • z) := by
  obtain ⟨a,b,rfl⟩ := hz
  refine ⟨a,b,?_⟩
  let e := SphereAction.cancelStage O L D E m
  have eq := congrArg e (renameScales h a b)
  rw [map_zsmul] at eq
  have hv : ∀ v : Maps (stage D m) (stage E m),
      e (baseVal O v) = cls (D := D) (E := E) m v :=
    SphereAction.cancelStage_zero O L m
  change e (baseVal O _) = x • e (baseVal O _) at eq
  rw [hv,hv] at eq
  exact (congrArg (x • ·) eq).trans (by rw [← mul_smul,he,one_smul])
end Blocks
namespace Front
open DiskCoordinates Relative FaceModel DiskModel FilteredPairing.Transport Column.Tail
open CellPages.SectionIncidence.Interval.Latitude
variable [CWStructure X] {O : Operations.{u}} {P : Precomposition O}
  {L : Cancellation O} {b : ℤ} {T : SectionTower O P L p q k l unitParam}
  {M : CellPages.Coordinates (mapsAt O p q k l b)}
  (J : GeometricCoordinates T M) (j : ℕ) (u : CellAt X j) (m : ℕ)

/-- Read the strict map at a point of the entire characteristic disk.
The witness is in the pulled-back output before moving to the centre. -/
lemma strictValue {s : strict p q k l j (j-b) m}
    {g : Maps (stage (Column.layerSource p l j) (neg j b + m))
      (codomain q k (pos j b + m))}
    (hg : Encoding.Realizes _ (Encoding.toFlat j s) g)
    (A : disk j) (w : Word m) (v : Word (neg j b)) (z : (stage (F p (point j u)) l).total) :
    let y := (flatTriv p (point j u) j l).write (A,z)
    let a := Column.onGraph j u (Column.inserted J j u y)
    let d := Encoding.partWord (source p l unitParam) _ (join _ v _ w) a
    let f := renameMap (flatten (Column.layerSource p l j) _ m).symm
      (flatten (bare q k) _ m).symm g
    ∃ e : (stage (stage (bare (cp q (chart j u)) k) (pos j b)) m).total,
      (stage (stage (bare (cp q (chart j u)) k) (pos j b)) m).proj e = A ∧
      (Column.outChart q k b j u m).down e =
        castTotal (flatten (bare q k) (pos j b) m).symm ((Encoding.toFlat j s).f d) ∧
      readMap J j u m (Column.diskRepresentative J j u m f)
        (A,atWord _ m w (atWord _ (neg j b) v z)) =
          Column.readOut J j u m ((Column.toFixed J j u m).map e) := by
  intro y a d f
  let h := (includeBase (DiskCoordinates.flat p (point j u) j l) (rim j)).map y
  have eh : Column.inLayer J j u h = piece (source p l unitParam) (stepIncl j) a := by
    unfold h Column.inLayer Column.inGraph
    simp only [comp,ContinuousMap.comp_apply]
    erw [(J.diskAction j u).rel_base,J.data.on_base]
    rfl
  obtain ⟨eq,ea⟩ := Column.diskValue J j u m f w v h
  let c := ((localChart j (source p l unitParam) u).iterate (neg j b)).iterate m
  let W := obj (graphDom p l j u) (rim j)
  let i := atWord (stage W (neg j b)) m w
    (atWord W (neg j b) v ((Column.inGraph J j u).map h))
  let r := c.read (Column.outChart q k b j u m) f
  refine ⟨r.map i,?_,?_,?_⟩
  · rw [r.over]
    unfold i
    erw [Column.projWord,Column.projWord,MapRel.over]
    exact (flatTriv p (point j u) j l).proj A z
  · refine (c.read_down _ f i).trans ?_
    unfold i f
    rw [ea,eh,renameBack (flatten _ _ _),flattenWord,hg.1]
  · rw [onWords]
    exact congrArg (Column.readOut J j u m) eq

omit [CWStructure X] in
lemma dropCast {A B C D E : Sectioned pt.{u}} {m : ℕ} {f : Maps B C} {z : ab O D E}
    (h : A = B) (e : Representative.presents O (comp f (recast h)) m z) :
    Representative.presents O f m z := by subst B; exact e

omit [CWStructure X] in
lemma reordered (P : Precomposition O) (L : Cancellation O) {D E A B : Sectioned pt.{u}}
    {j c m r : ℕ} {f : Maps (stage (stage (stage D c) m) j) E} {z : ab O A B}
    (h : Representative.presents O (comp f (reorder O D j c m)) r z) :
    Representative.presents O f r (((-1:ℤ)^(j*(c+m))) • z) := by
  apply dropCast (Blocks.orderEq D j c m)
  exact Blocks.signedRep L ((Blocks.reorderSign P L D j c m).postcomp f)
    (by rw [← mul_pow]; simp) h
end Front
namespace Rear
open FibreThomTower FibreCone FilteredPairing.Transport
open FibreSectionModel.Layer (cone_ind word_axis)
variable {O : Operations.{u}} {L : Cancellation O} {v : Arrow.{u}} {a b c d : ℕ}
    {A B D E T : Sectioned pt.{u}}

lemma raisePost (O : Operations.{u}) (L : Cancellation O) (a m : ℕ) (f : Maps D E)
    (x : ab O (src a) D) :
    raiseSource O L a E m (post O (src a) f x) =
      post O (src (a+m)) (O.liftMap f m) (raiseSource O L a D m x) := by
  induction m with
  | zero => rw [O.start]; rfl
  | succ m ih =>
    rw [raiseSource,raiseSource,AddEquiv.trans_apply,AddEquiv.trans_apply,ih,step_eq]
    apply (suspendClass O L (src (a+m)) _).symm.injective
    erw [AddEquiv.symm_apply_apply]
    exact ((natural O L (src (a+m)) (O.liftMap f m) _).trans
      (congrArg (post O _ _) ((suspendClass O L (src (a+m)) (stage D m)).symm_apply_apply _))).symm

lemma extraWord (D : Sectioned pt.{u}) (b m : ℕ) (w : Word m) (u : Word b) (z : D.total) :
    extra D b m w (atWord D b u z) = atWord D (b+m) (Front.join b u m w) z := by
  induction m with
  | zero => rfl
  | succ m ih =>
    exact congrArg (fun y => (stage D (b+m)).latitude (w.1,y)) (ih w.2)

/-- The projection through a Route can be tested before cancelling the common
suspension. It suffices to test the inclusion of each point of the disk model.
Both cylinder contributions vanish in the quotient. -/
lemma projectRoute {P : Change O v a b c d} (h : Route O L v a b P)
    (q : Maps (cone (O.liftMap v.v d)) T)
    (hq : ∀ t z, q.map (cyl _ (t,z)) = T.sec .unit)
    {e : Maps A B}
    (f : Maps (cone e) (cone (O.liftMap v.v b)))
    (hf : ∀ t z, ∃ y, f.map (cyl _ (t,z)) = cyl _ (t,y))
    (g : Maps (cone e) D) (hg : ∀ t z, g.map (cyl _ (t,z)) = D.sec .unit) :
    ∃ m : ℕ, c = a+m ∧ d = b+m ∧
    ∀ J : Maps (stage D m) T,
      (∀ (w : Word m) (z : B.total),
        ∃ y : (stage v.V b).total, f.map ((incl e).map z) = (incl _).map y ∧
        ∀ y' : (stage v.V d).total, HEq y' (extra v.V b m w y) →
          q.map ((incl _).map y') = J.map (atWord D m w (g.map ((incl e).map z)))) →
    ∀ x, HEq (post O (src c) q (P.middle (post O (src a) f x)))
      (post O (src (a+m)) J (raiseSource O L a D m (post O (src a) g x))) := by
  obtain ⟨m,rfl,rfl,u,hu,hc,hm⟩ := routeMap h
  refine ⟨m,rfl,rfl,?_⟩
  intro J test x
  have eq : comp q (comp u (O.liftMap f m)) = comp J (O.liftMap g m) := by
    apply extMap
    intro y
    obtain ⟨w,y,rfl⟩ := BareFace.word_cases _ m y
    change q.map (u.map ((O.liftMap f m).map _)) = J.map ((O.liftMap g m).map _)
    rw [liftWord,liftWord]
    induction y using cone_ind e with
    | a z =>
      obtain ⟨y,hy,ht⟩ := test w z
      rw [hy,hu]
      exact ht _ HEq.rfl
    | b t z =>
      obtain ⟨y,hy⟩ := hf t z
      rw [hy,hc,hq,hg,word_axis,J.based]
  apply heq_of_eq
  rw [eq_of_heq (hm _),raisePost,raisePost,post_comp O _ u,post_comp,post_comp,eq]
open ThomIncidence ThomIncidence.Skeleton ThomIncidence.DiskCollar
variable [CWStructure X] {j : ℕ} {t : CellAt X j} {b : ℤ}
    (K : ChartModel q t) (I : DiskInsertion q l O b j t)

abbrev native (q : C(V,X)) (j : ℕ) := Cut.arrowAt q (-↑j)

def placed (A : disk j) (z : (F q (point j t)).total) :=
  (ptMap I.cell.map).map ((K.front (whole j)).map ((fullProduct q t).pair (A,z)))

lemma diskRoute {P : Change O (native q j) (NormalDisk.a l b j) (NormalDisk.t l b j) c d}
    (h : Route O L (native q j) (NormalDisk.a l b j) (NormalDisk.t l b j) P)
    (Q : Maps (cone (O.liftMap (advance q (-↑j)) d)) T)
    (hQ : ∀ t z, Q.map (cyl _ (t,z)) = T.sec .unit) :
    let u := NormalDisk.t l b j
    ∃ m : ℕ, c = NormalDisk.a l b j + m ∧ d = u+m ∧
    ∀ J : Maps (stage (stage (diskSphere q t) u) m) T,
      (∀ (w : Word m) (v : Word u) (A : disk j) (z : (F q (point j t)).total)
        (y : (stage (native q j).V d).total),
        HEq y (atWord _ (u+m) (Front.join _ v m w) (placed K I A z)) →
        Q.map ((incl _).map y) =
          J.map (atWord _ m w (atWord _ u v ((DiskModel.sphere _ j).pair (A,z))))) →
    ∀ x : NormalDisk.K q O l b j (point j t),
      HEq (post O (src c) Q (P.middle (post O _ I.send
        (K.changeDisk O (NormalDisk.a l b j) u x))))
        (post O (src (NormalDisk.a l b j+m)) J
          (raiseSource O L (NormalDisk.a l b j) _ m (ThomIncidence.Degree.readDisk O l b K x))) := by
  intro u
  let r := (K.radialStages O u).choose
  have hr := (K.radialStages O u).choose_spec.1
  let f := comp I.send r.toMap
  have hf : ∀ s z, ∃ y, f.map (cyl _ (s,z)) = cyl _ (s,y) := by
    intro s z
    change ∃ y, I.send.map (r.toMap.map (cyl _ (s,z))) = _
    erw [hr.line,I.side]
    exact ⟨_,rfl⟩
  let g := K.strict O u
  obtain ⟨m,ha,hb,he⟩ := projectRoute h Q hQ f hf g.toMap g.onCyl
  refine ⟨m,ha,hb,?_⟩
  intro J test x
  have eq : post O _ I.send (K.changeDisk O (NormalDisk.a l b j) u x) =
      post O _ f x := post_comp O _ _ _ _
  rw [eq]
  refine he J ?_ x
  intro w z
  obtain ⟨v,z,rfl⟩ := BareFace.word_cases _ u z
  refine ⟨atWord (native q j).V u v ((ptMap I.cell.map).map ((K.front (whole j)).map z)),?_,?_⟩
  · change I.send.map (r.toMap.map ((incl _).map _)) = _
    erw [hr.inc,I.base,liftWord,liftWord]
    rfl
  intro y hy
  rw [extraWord] at hy
  erw [g.onIncl,liftWord]
  obtain ⟨A,z,rfl⟩ : ∃ A y, z = (fullProduct q t).pair (A,y) := by
    rcases (fullProduct q t).cover z with rfl|h
    · exact ⟨ULift.up (LocalSpec.centre j),_,(fullProduct q t).right _ |>.symm⟩
    exact h
  rw [K.value]
  exact test w v A z y hy
def unsign (K : ChartModel q t) (O : Operations.{u}) (l : ℕ) (b : ℤ) :=
  (K.changeDisk O (NormalDisk.a l b j) (NormalDisk.t l b j)).symm.trans
    (ThomIncidence.Degree.readDisk O l b K)

variable {a₀ : classes (bare p l) (n+k+l)} (G : Geometric p q k l n a₀)
lemma geometric (hq : Spherical q l) (z : diskCh G.O q l b j t) :
    let K := (chartModel q t hq.1).some
    geometricShift G b hq (fun _ => false) j t z =
      (ThomIncidence.Degree.readings G.O G.L l b (fun _ => false) j).iso _
        (unsign K G.O l b z) := rfl

lemma throughSingle {s i : ℤ} (hs : s = -↑j) (hi : i = -↑j-b)
    {P : Change G.O (Cut.arrowAt q s) (pos l i) (neg l i) c d}
    (h : Route G.O G.L (Cut.arrowAt q s) (pos l i) (neg l i) P)
    (Q : Maps (cone (G.O.liftMap (advance q s) d)) T)
    (hQ : ∀ t z, Q.map (cyl _ (t,z)) = T.sec .unit) :
    let u := NormalDisk.t l b j
    ∃ m : ℕ, c = NormalDisk.a l b j + m ∧ d = u+m ∧
    ∀ J : Maps (stage (stage (diskSphere q t) u) m) T,
      (∀ (w : Word m) (v : Word u) (A : disk j) (z : (F q (point j t)).total)
        (y : (stage (Cut.arrowAt q s).V d).total),
        HEq y (atWord (native q j).V (u+m) (Front.join _ v m w)
          (placed K (G.model.insert b j t) A z)) →
        Q.map ((incl _).map y) =
          J.map (atWord _ m w (atWord _ u v ((DiskModel.sphere _ j).pair (A,z))))) →
    ∀ z : diskCh G.O q l b j t,
      HEq (post G.O (src c) Q (P.middle (G.model.th.e s i
        ((reindexE G.T.couple hs hi).symm ((G.model.split b j).symm (Pi.single t z))))))
        (post G.O (src (NormalDisk.a l b j+m)) J
          (raiseSource G.O G.L (NormalDisk.a l b j) _ m (unsign K G.O l b z))) := by
  subst s i
  obtain ⟨m,ha,hb,he⟩ := diskRoute K (G.model.insert b j t) h Q hQ
  refine ⟨m,ha,hb,?_⟩
  intro J hj z
  change HEq (post G.O _ Q (P.middle (G.model.th.e _ _
    ((G.model.split b j).symm (Pi.single t z))))) _
  rw [G.model.single]
  have hh := he J hj ((K.changeDisk G.O (NormalDisk.a l b j) (NormalDisk.t l b j)).symm z)
  rw [AddEquiv.apply_symm_apply] at hh
  exact hh

section
open Representative
variable {G} {r i : ℤ} (hs : r ≤ n) (hq : Spherical q l)
  (t : CellAt X ((n:ℤ)-r).toNat)

def checks (G : Geometric p q k l n a₀) (r i : ℤ) (hq : Spherical q l)
    (t : CellAt X ((n:ℤ)-r).toNat) (e : ℕ)
    (J : Maps (stage (stage (diskSphere q t)
      (NormalDisk.t l (r-i) ((n:ℤ)-r).toNat)) e) (projectedTarget q k n r i)) : Prop :=
  let d := ((n:ℤ)-r).toNat
  let u := NormalDisk.t l (r-i) d
  let K := (chartModel q t hq.1).some
  ∀ (w : Word e) (v : Word u) (A : disk d) (z : (F q (point d t)).total)
    (y : (stage (Cut.arrowAt q (r-n)).V (k+i.toNat)).total),
    HEq y (atWord (native q d).V (u+e) (Front.join _ v e w)
      (placed K (G.model.insert (r-i) d t) A z)) →
    (G.model.out r i).project.map ((incl _).map y) =
      J.map (atWord _ e w (atWord _ u v ((DiskModel.sphere _ d).pair (A,z))))

lemma actualRoute (G : Geometric p q k l n a₀) (r i : ℤ) (hs : r ≤ n)
    (hq : Spherical q l) (t : CellAt X ((n:ℤ)-r).toNat) :
    let d := ((n:ℤ)-r).toNat
    let b := r-i
    let K := (chartModel q t hq.1).some
    ∃ e : ℕ, n+k+l+(-i).toNat = NormalDisk.a l b d + e ∧ k+i.toNat = NormalDisk.t l b d + e ∧
      ∀ J, checks G r i hq t e J →
      ∀ z : diskCh G.O q l b d t, HEq (cellClass (G := G) (i := i) hs t z)
        (post G.O (src (NormalDisk.a l b d+e)) J
          (raiseSource G.O G.L (NormalDisk.a l b d) _ e (unsign K G.O l b z))) := by
  intro d b K
  exact throughSingle K G (s := r-n) (i := i-n) (b := b)
    (by omega) (by omega) (G.model.out r i).route
    (G.model.out r i).project (G.model.out r i).side

omit [CWStructure X] in
lemma finitePost {d a e m : ℕ} {B C D E : Sectioned pt.{u}}
    {f : Maps B C} {x : ab O (src a) D} (h : presents O f (m+e) x)
    (J : Maps (stage D e) E) (ha : d = a+e) {z : ab O (src d) E}
    (hz : HEq z (post O (src (a+e)) J (raiseSource O L a D e x))) :
    ∃ (hB : B = stage (src d) m) (hC : C = stage (stage D e) m),
      z = cls (D := src d) (E := E) m (comp (O.liftMap J m) (renameMap hB hC f)) := by
  subst d
  obtain ⟨hB,hC,eq⟩ := Representative.raise L a e h
  refine ⟨hB,hC,?_⟩
  rw [eq_of_heq hz,eq,post_cls]

/-- Represent an entry on the unsigned row using the same map that is fed
to the suspended chart insertion. The height difference is exactly the
number of additional source suspensions in the Route. -/
lemma cellOfMap (G : Geometric p q k l n a₀) (r i : ℤ) (hs : r ≤ n)
    (hq : Spherical q l) (t : CellAt X ((n:ℤ)-r).toNat) :
    let d := ((n:ℤ)-r).toNat
    let b := r-i
    let a := NormalDisk.a l b d
    let u := NormalDisk.t l b d
    ∃ e : ℕ, n+k+l+(-i).toNat = a + e ∧ k+i.toNat = u + e ∧
      ∀ J, checks G r i hq t e J →
      ∀ (m : ℕ) (f : Maps (S n k l i m) (stage (stage (stage (diskSphere q t) u) e) m)),
      ∃ z : diskCh G.O q l b d t,
        presents G.O f (m+e+(a-(b+l).toNat)) (geometricShift G b hq (fun _ => false) d t z) ∧
        cellClass (G := G) (i := i) hs t z =
          cls (D := sphere (n+k+l+(-i).toNat)) (E := projectedTarget q k n r i) m
            (comp (G.O.liftMap J m) f) := by
  intro d b a u
  obtain ⟨e,ha,hu,H⟩ := actualRoute G r i hs hq t
  refine ⟨e,ha,hu,?_⟩
  intro J hJ m f
  let D := stage (diskSphere q t) u
  let K := (chartModel q t hq.1).some
  have e₁ : S.{u} n k l i m = stage (src a) (m+e) := by
    change stage (src (n+k+l+(-i).toNat)) m = _
    unfold src
    rw [DiskModel.stages,DiskModel.stages]
    exact congrArg _ (by unfold a b d; omega)
  have e₂ : stage (stage D e) m = stage D (m+e) :=
    (DiskModel.stages _ _ _).trans (congrArg (stage D) (Nat.add_comm _ _))
  let x : ab G.O (src a) D := cls (D := src a) (E := D) (m+e) (renameMap e₁ e₂ f)
  let z := (unsign K G.O l b).symm x
  have hx : presents G.O f (m+e) (unsign K G.O l b z) :=
    ⟨e₁,e₂,(unsign K G.O l b).apply_symm_apply x⟩
  refine ⟨z,Representative.unsigned G.L l b d hx,?_⟩
  obtain ⟨hB,hC,eq⟩ := finitePost (O := G.O) (L := G.L) (a := a) (e := e) (m := m)
    (d := n+k+l+(-i).toNat) hx J ha (H J hJ z)
  exact eq
end

/-- The same outgoing radial lift as in the inverse of the geometric shift. -/
def radialCone : Maps (fibreCone (DiskCoordinates.fixed q (point j t) j))
    (fibreCone (cp q (chart j t))) :=
  coneMap K.out.total K.forward

def writeCone (A : disk j) (z : (F q (point j t)).total) :=
  (coneChange q (chart j t)).down
    ((radialCone K).map ((DiskCoordinates.coneTriv q (point j t) j).write (A,z)))

lemma casesPlaced {s : ℤ} (hs : s = -↑j) (A : disk j) (z : (F q (point j t)).total)
    (y : (Cut.arrowAt q s).V.total) (hy : HEq y (placed K I A z)) :
    (y = (Cut.arrowAt q s).V.sec .unit ∧ writeCone K A z = (fibreCone q).sec (chart j t A)) ∨
    (∃ x : skeleton X (-s),
      y = coneInclusion (plusMap (ThomFamily.pull q (inclusionInt X (-s)))) (.inl x) ∧
      writeCone K A z = centre q x.val) ∨
    ∃ (u : unitInterval) (v : pullTotal q (inclusionInt X (-s))),
      y = coneCylinder (plusMap (ThomFamily.pull q (inclusionInt X (-s)))) (u,.inl v) ∧
      writeCone K A z = radius q (u,v.val.2) := by
  subst s
  obtain rfl := eq_of_heq hy
  let a : whole.{u} j := ⟨A,trivial⟩
  have eq (z : (F q (point j t)).total) : placed K I A z =
      (ptMap I.cell.map).map ((K.front (whole j)).map ((NormalDisk.pair q (point _ t) a).map z)) := by
    let : CompactSpace ↥(whole.{u} j) := isCompact_iff_compactSpace.mp isCompact_univ
    exact congrArg (fun w => (ptMap I.cell.map).map ((K.front (whole j)).map w))
      (ThomIncidence.Degree.pair_eq q (point _ t) a z)
  rw [eq]
  clear hy
  revert z
  refine DiskModel.gen (atPoint q (point j t)) ?_ ?_ ?_
  · exact .inl ⟨rfl,rfl⟩
  · intro x
    refine .inr (.inl ⟨I.cell.base a,rfl,?_⟩)
    exact congrArg (centre q) (I.cellBase a).symm
  · intro u v
    let w := DiskModel.restrictMap K.out.total K.forward (whole j)
      (⟨(a,⟨(A,v.val),v.property.symm⟩),rfl⟩)
    refine .inr (.inr ⟨u,I.cell.total w,rfl,?_⟩)
    exact congrArg (fun b => radius q (u,b)) (I.cellTotal w).symm

omit [CWStructure X] in
lemma heqSec {D E : Sectioned X} (h : D = E) (x : X) : HEq (D.sec x) (E.sec x) := by subst E; rfl

variable [Finite (Σ j, Cell X j)]
lemma projectPoint {r i : ℤ} (hs : r-n = -↑j)
    (A : disk j) (z : (F q (point j t)).total)
    (y : (Cut.arrowAt q (r-n)).V.total) (hy : HEq y (placed K I A z))
    (w : Word (k+i.toNat)) :
    ∃ o : upper (codomain q k i.toNat) n r,
      HEq o.val (atWord (fibreCone q) (k+i.toNat) w (writeCone K A z)) ∧
      (G.model.out r i).project.map ((incl _).map (atWord _ _ w y)) =
        insertLayer _ n r o := by
  rcases casesPlaced K I hs A z y hy with ⟨rfl,ez⟩|⟨x,rfl,ez⟩|⟨u,v,rfl,ez⟩
  · rw [ez,word_axis,word_axis]
    let E := codomain q k i.toNat
    refine ⟨⟨E.sec (chart j t A),by
      change E.proj (E.sec _) ∈ _
      rw [E.law,show (n:ℤ)-r = j by omega]
      exact RectangleSpec.lands t A⟩,?_,?_⟩
    · exact (heqSec (flatten (fibreCone q) k i.toNat) _)
    · erw [MapRel.based]
      exact (Quot.sound (LayerRel.zero _ (.inr ⟨_,rfl⟩))).symm
  · rw [ez]
    exact (G.model.out r i).centre_eq w x
  · rw [ez]
    exact (G.model.out r i).radius_eq w u v
open Column.Tail
variable (O : Operations.{u})
def writeStage (d : ℕ) (A : disk j) (z : (stage (F q (point j t)) d).total) :=
  ((coneChange q (chart j t)).iterate d).down
    ((O.liftMap (radialCone K) d).map
      (((DiskCoordinates.coneTriv q (point j t) j).iterate d).write (A,z)))

omit [Finite (Σ j, Cell X j)] in
lemma writeStageWord (d : ℕ) (A : disk j) (w : Word d) (z : (F q (point j t)).total) :
    writeStage K O d A (atWord _ d w z) = atWord _ d w (writeCone K A z) := by
  unfold writeStage
  rw [Column.writeWord,liftWord,Column.downWord]
  rfl

omit [Finite (Σ j, Cell X j)] in
lemma writeStageProj (d : ℕ) (A : disk j) (z : (stage (F q (point j t)) d).total) :
    (stage (fibreCone q) d).proj (writeStage K O d A z) = chart j t A := by
  unfold writeStage
  rw [CellPages.SectionIncidence.Change.proj,MapRel.over,DiskModel.Triv.proj]

omit [Finite (Σ j, Cell X j)] in
lemma writeStageAxis (d : ℕ) (A : disk j) :
    writeStage K O d A ((stage (F q (point j t)) d).sec .unit) =
      (stage (fibreCone q) d).sec (chart _ t A) := by
  unfold writeStage
  erw [DiskModel.Triv.axis,MapRel.based,CellPages.SectionIncidence.Change.sec]

omit [CWStructure X] in
lemma castProj {D E : Sectioned X} (h : D = E) (z : D.total) :
    E.proj (castTotal h z) = D.proj z := by subst E; rfl
omit [CWStructure X] in
lemma castHEq {D E : Sectioned X} (h : D = E) (z : D.total) :
    HEq (castTotal h z) z := by subst E; rfl
omit [CWStructure X] in
lemma castContinuous {D E : Sectioned X} (h : D = E) : Continuous (castTotal h) := by
  subst E; exact continuous_id

def radialSlot (k i : ℕ) (A : disk j) (z : (stage (F q (point j t)) (k+i)).total) :
    Slot (codomain q k i) t A :=
  ⟨castTotal (flatten (fibreCone q) k i).symm (writeStage K O (k+i) A z),
    by rw [castProj,writeStageProj]⟩

lemma radialDisk (r i : ℤ) (h : (n:ℤ)-r = ↑j) :
    ∃ o : Maps (stage (stage (F q (point j t)) (k+i.toNat)) j)
        (projectedTarget q k n r i),
      ∀ A z, o.map ((DiskModel.sphere _ _).pair (A,z)) =
        emit G r i 0 h (radialSlot K G.O k i.toNat A z) := by
  refine descendDisk ⟨fun z => emit G r i 0 h (radialSlot K G.O k i.toNat z.1 z.2),?_⟩ ?_ ?_
  · apply emitCont
    exact (castContinuous _).comp (((coneChange q _).iterate _).down.continuous.comp
      ((G.O.liftMap (radialCone K) _).map.continuous.comp
        (((DiskCoordinates.coneTriv q (point j t) j).iterate _).write.continuous)))
  · intro A ha z
    exact emitZero h _ (.inr ha)
  · intro A
    refine emitZero h _ ?_
    left
    apply Subtype.ext
    change castTotal _ (writeStage _ _ _ _ _) = _
    rw [writeStageAxis,Column.Tail.sec]
    rfl

omit [CWStructure X] in
lemma wordHEq {D E : Sectioned pt.{u}} (h : D = E) {z : D.total} {y : E.total}
    (hy : HEq z y) (d : ℕ) (w : Word d) :
    HEq (atWord _ d w z) (atWord _ d w y) := by
  subst E
  rw [eq_of_heq hy]

lemma radialValue (r i : ℤ) (h : (n:ℤ)-r = ↑j) (A : disk j) (z : (F q (point j t)).total)
    (w : Word (k+i.toNat)) (y : (stage (Cut.arrowAt q (r-n)).V (k+i.toNat)).total)
    (hy : HEq y (atWord (native q j).V (k+i.toNat) w (placed K I A z))) :
    (G.model.out r i).project.map ((incl _).map y) =
      emit G r i 0 h (radialSlot K G.O k i.toNat A (atWord _ _ w z)) := by
  have hs : r-n = -↑j := by omega
  have he : (native q j).V = (Cut.arrowAt q (r-n)).V :=
    congrArg (fun s => (Cut.arrowAt q s).V) hs.symm
  let y' := castTotal he (placed K I A z)
  have ey : HEq y' (placed K I A z) := castHEq he _
  have eq := eq_of_heq (hy.trans (wordHEq he.symm ey _ w).symm)
  obtain ⟨o,ho,eo⟩ := projectPoint K I G (i := i) hs A z y' ey w
  rw [eq,eo,emit,(G.model.out r i).zero]
  apply congrArg (insertLayer _ _ _)
  apply Subtype.ext
  change o.val = castTotal _ (writeStage _ _ _ _ _)
  rw [writeStageWord]
  exact eq_of_heq (ho.trans (castHEq _ _).symm)

omit [CWStructure X] in
lemma castPair {D E : Sectioned pt.{u}} (h : D = E) (A : disk j) (z : D.total) :
    (Interval.Latitude.recast (congrArg (fun T => stage T j) h)).map
      ((DiskModel.sphere D j).pair (A,z)) =
        (DiskModel.sphere E j).pair (A,castTotal h z) := by subst E; rfl

def orderDisk (D : Sectioned pt.{u}) (j c e d : ℕ) (h : d = c+e) :=
  comp (Interval.Latitude.recast (congrArg (fun T => stage T j)
    ((flatten D c e).trans (congrArg (stage D) h.symm))))
    (Front.reorder O D j c e)

omit [CWStructure X] in
lemma orderPair (D : Sectioned pt.{u}) (j c e d : ℕ) (h : d = c+e)
    (w : Word e) (v : Word c) (A : disk j) (z : D.total) :
    (orderDisk O D j c e d h).map
        (atWord _ e w (atWord _ c v ((DiskModel.sphere D j).pair (A,z)))) =
      (DiskModel.sphere _ j).pair (A,atWord D d (h.symm ▸ Front.join c v e w) z) := by
  subst d
  change (Interval.Latitude.recast _).map ((Front.reorder _ _ _ _ _).map _) = _
  rw [DiskCoordinates.sphereWord,Front.reorderWord,← DiskCoordinates.sphereWord,castPair]
  exact congrArg (fun z => (DiskModel.sphere _ j).pair (A,z)) (Front.flattenWord D c e v w z)
  exact flatten D c e

omit [CWStructure X] in
lemma wordCast (D : Sectioned pt.{u}) (c d : ℕ) (h : d = c)
    (w : Word c) (z : D.total) :
    HEq (atWord D d (h.symm ▸ w) z) (atWord D c w z) := by subst d; rfl

lemma checkedDisk (r i : ℤ) (hs : r ≤ n) (hq : Spherical q l)
    (t : CellAt X ((n:ℤ)-r).toNat) (e : ℕ)
    (he : k+i.toNat = NormalDisk.t l (r-i) ((n:ℤ)-r).toNat + e)
    (o : Maps (stage (stage (F q (point _ t)) (k+i.toNat)) ((n:ℤ)-r).toNat)
        (projectedTarget q k n r i))
    (ho : ∀ A z, o.map ((DiskModel.sphere _ _).pair (A,z)) =
        emit G r i 0 (by omega) (radialSlot (chartModel q t hq.1).some G.O k i.toNat A z)) :
    checks G r i hq t e
      (comp o (orderDisk G.O (F q (point _ t)) _ _ e _ he)) := by
  unfold checks
  intro d u K w v A z y hy
  change _ = o.map ((orderDisk _ _ _ _ _ _ _).map _)
  rw [orderPair,ho]
  exact radialValue K (G.model.insert (r-i) d t) G r i (by omega) A z _ y
    (hy.trans (wordCast _ _ _ he _ _).symm)

open CellPages.SectionIncidence.Interval.Latitude
omit [CWStructure X] in
lemma fullOrderSign (P : Precomposition O) (L : Cancellation O)
    (D : Sectioned pt.{u}) (j c e d m : ℕ) (h : d = c+e)
    (a : stage (stage (stage (stage D j) c) e) m = stage (stage (stage D d) m) j) :
    Scales O (comp (Blocks.flip (stage D d) m j)
      (O.liftMap (orderDisk O D j c e d h) m)) (recast a) ((-1)^(j*(d+m))) := by
  subst d
  have t := (Blocks.reorderSign P L D j c e).postcomp
    (recast (congrArg (fun T => stage T j) (flatten D c e)))
  rw [Blocks.castComp] at t
  have b := Blocks.scaleLift L t m
  rw [Blocks.liftCast] at b
  have p := Blocks.scaleComp P b (Blocks.flipSign O P L (stage D (c+e)) m j)
  rw [Blocks.castComp,← pow_add,← Nat.mul_add] at p
  exact p

end Rear

namespace Representative
open CellPages.SectionIncidence.Interval.Latitude
variable {O : Operations.{u}} {A B D E : Sectioned pt.{u}}
  {f : Maps A B} {w : ℕ} {x : ab O D E}

lemma suspendOnce (h : presents O f w x) :
    presents O (up f) (w+1) x := by
  obtain ⟨a,b,rfl⟩ := h
  subst A B
  exact ⟨rfl,rfl,raises_value (D := D) (E := E) O w f⟩

lemma suspendMany (h : presents O f w x) (m : ℕ) :
    presents O (O.liftMap f m) (w+m) x := by
  induction m with
  | zero => rw [O.start]; exact h
  | succ m ih => rw [step_eq]; exact suspendOnce ih

lemma rename (h : presents O f w x) {U V : Sectioned pt.{u}} (a : A = U) (b : B = V) :
    presents O (renameMap a b f) w x := by subst U V; exact h

lemma fromScale (L : Cancellation O) {g : Maps A B} {s : ℤ}
    (h : presents O f w x) (a : Scales O g f s) : presents O g w (s • x) := by
  obtain ⟨u,v,rfl⟩ := h
  subst A B
  refine ⟨rfl,rfl,?_⟩
  have e := congrArg (SphereAction.cancelStage O L D E w) a
  change SphereAction.cancelStage O L D E w (baseVal O g) =
    SphereAction.cancelStage O L D E w (s • baseVal O f) at e
  have hv : ∀ v : Maps (stage D w) (stage E w),
      SphereAction.cancelStage O L D E w (baseVal O v) = cls (D := D) (E := E) w v :=
    SphereAction.cancelStage_zero O L w
  rw [map_zsmul,hv,hv] at e
  exact e.symm
end Representative

namespace Rear
open ThomIncidence Representative
def rankHeight (k l m : ℕ) (r i : ℤ) :=
  m + (i.toNat - (-(r-i)).toNat) + (k+(-(r-i)).toNat - (-(r-i+l)).toNat)

lemma height (k l n m : ℕ) (r i : ℤ) (hr : 0 ≤ r) (hs : r ≤ n) (e : ℕ)
    (h : n+k+l+(-i).toNat = NormalDisk.a l (r-i) ((n:ℤ)-r).toNat + e) :
    m+e+(NormalDisk.a l (r-i) ((n:ℤ)-r).toNat - (r-i+l).toNat) =
    rankHeight k l m r i + ((n:ℤ)-r).toNat := by
  unfold rankHeight NormalDisk.a FibreThomTower.pos at *
  omega

open CellPages.SectionIncidence.Interval.Latitude
lemma align {O : Operations.{u}} (P : Precomposition O) (L : Cancellation O)
    {D A B C : Sectioned pt.{u}} {j c e d m w : ℕ} (h : d = c+e)
    (a : stage (stage (stage (stage D j) c) e) m = stage (stage (stage D d) m) j)
    (f : Maps A (stage (stage (stage D d) m) j)) {x : ab O B C}
    (hf : presents O f w x) :
    ∃ g : Maps A (stage (stage (stage (stage D j) c) e) m),
      presents O g w x ∧ Scales O
        (comp (Blocks.flip (stage D d) m j)
          (comp (O.liftMap (orderDisk O D j c e d h) m) g))
        f ((-1)^(j*(d+m))) := by
  let g := renameMap rfl a.symm f
  refine ⟨g,Representative.rename hf rfl a.symm,?_⟩
  have eq : comp (recast a) g = f := by
    suffices ∀ {U V : Sectioned pt.{u}} (b : U = V) (v : Maps A V),
        comp (recast b) (renameMap rfl b.symm v) = v from this a f
    intro U V b v
    subst V
    rfl
  have t := (fullOrderSign O P L D j c e d m h a).precomp P g
  rw [eq] at t
  exact t

open ThomIncidence.Skeleton ThomIncidence.DiskCollar
variable [CWStructure X] [Finite (Σ j, Cell X j)]
  {a₀ : classes (bare p l) (n+k+l)} (G : Geometric p q k l n a₀)

lemma realize (r i : ℤ) (hr : 0 ≤ r) (hs : r ≤ n) (hq : Spherical q l)
    (t : CellAt X ((n:ℤ)-r).toNat) (m : ℕ) :
    let j := ((n:ℤ)-r).toNat
    let D := stage (F q (point j t)) (k+i.toNat)
    let K := (chartModel q t hq.1).some
    ∀ (f : Maps (stage (normal k l ((-i).toNat+m)) r.toNat) (stage D m))
      (x : thomAt G.O q l (r-i) (point j t)), presents G.O f (rankHeight k l m r i) x →
    ∃ (z : diskCh G.O q l (r-i) j t) (o : Maps (stage D j) (projectedTarget q k n r i))
      (y : Maps (S n k l i m) (stage (stage D j) m)),
      geometricShift G (r-i) hq (fun _ => false) j t z = x ∧
      (∀ A v, o.map ((DiskModel.sphere D j).pair (A,v)) =
        emit G r i 0 (by omega) (radialSlot K G.O k i.toNat A v)) ∧
      cellClass (G := G) (i := i) hs t z =
        cls (D := sphere (n+k+l+(-i).toNat)) (E := projectedTarget q k n r i) m
          (comp (G.O.liftMap o m) y) ∧
      Scales G.O (comp (Blocks.flip D m j) y)
        (renameMap (orderEq (k := k) (l := l) (n := n) r i m (by omega)) rfl
          (G.O.liftMap f j)) ((-1)^(j*(k+i.toNat+m))) := by
  intro j D K f x hf
  obtain ⟨e,ha,hu,H⟩ := cellOfMap G r i hs hq t
  obtain ⟨o,ho⟩ := radialDisk K G r i (by omega)
  let T := F q (point j t)
  let c := NormalDisk.t l (r-i) j
  have a : stage (stage (stage (stage T j) c) e) m = stage (stage D m) j := by
    unfold D T
    simp only [DiskModel.stages]
    congr 1
    change k+i.toNat = c+e at hu
    omega
  have hv := Representative.rename (suspendMany hf j)
    (orderEq (k := k) (l := l) (n := n) r i m (by omega)) rfl
  obtain ⟨g,hg,s⟩ := align G.P G.L hu a _ hv
  obtain ⟨z,hz,eq⟩ := H _ (checkedDisk G r i hs hq t e hu o ho) m g
  rw [height k l n m r i hr hs e ha] at hz
  refine ⟨z,o,comp (G.O.liftMap (orderDisk G.O T j c e _ hu) m) g,
    Representative.unique hz hg,ho,?_,s⟩
  rw [eq,FibreThomTower.lift_comp]
  rfl

end Rear

namespace Chart
open FibreEvaluation
open scoped unitInterval
variable {D E : Sectioned pt.{u}} {j : ℕ}

lemma diskTrack {f g : Maps (stage D j) E}
    (H : C(I × disk.{u} j × D.total,E.total))
    (hl : ∀ s A, A ∈ rim j → ∀ z, H (s,A,z) = E.sec .unit)
    (hr : ∀ s A, H (s,A,D.sec .unit) = E.sec .unit)
    (h0 : ∀ A z, H (0,A,z) = f.map ((DiskModel.sphere D j).pair (A,z)))
    (h1 : ∀ A z, H (1,A,z) = g.map ((DiskModel.sphere D j).pair (A,z))) :
    Track f g := by
  let a := (H.comp (⟨Prod.swap,continuous_swap⟩ :
    C((disk.{u} j × D.total) × I,I × disk.{u} j × D.total))).curry
  obtain ⟨v,hv,e⟩ := (DiskModel.sphere D j).extend (ContinuousMap.const I (E.sec .unit)) a
    (fun x h y => ContinuousMap.ext fun s => hl s x h y)
    (fun x => ContinuousMap.ext fun s => hr s x)
  have ends (s : I) (b : Maps (stage D j) E)
      (hb : ∀ A z, H (s,A,z) = b.map ((DiskModel.sphere D j).pair (A,z))) :
      ∀ z, v z s = b.map z := by
    intro z
    rcases (DiskModel.sphere D j).cover z with rfl|⟨A,z,rfl⟩
    · exact (DFunLike.congr_fun hv s).trans (b.based .unit).symm
    exact (DFunLike.congr_fun (e A z) s).trans (hb A z)
  exact ⟨v.uncurry.comp ⟨Prod.swap,continuous_swap⟩,ends 0 _ h0,ends 1 _ h1,
    fun _ _ => rfl,fun s _ => DFunLike.congr_fun hv s,fun _ _ h => h.elim⟩

variable [CWStructure X] {B : Sectioned X} {t : CellAt X j} {x : X}
    {K : (chart j t).Homotopy (.const _ x)}

structure Write (D : Sectioned pt.{u}) (B : Sectioned X) (t : CellAt X j) where
  put : ∀ A : disk j, D.total → Slot B t A
  cont : Continuous fun z : disk j × D.total => (put z.1 z.2).val
  based : ∀ A, put A (D.sec .unit) = axis B t A

def transition (F : Frame B t x K) (W : Write D B t) (A : disk j) :
    Maps D (site B x) where
  map := ⟨fun z => readAt F (W.put A z),
    readContinuous F continuous_const (W.cont.comp (continuous_const.prodMk continuous_id))⟩
  «over» _ := rfl
  based _ := by change readAt _ _ = _; rw [W.based,readAxis]
  vanishes _ h := h.elim

def mid (j : ℕ) : disk.{u} j := ULift.up (LocalSpec.centre j)

lemma changeFrame (O : Operations.{u}) (F : Frame B t x K) (W : Write D B t)
    (out : ∀ A : disk j, Slot B t A → E.total)
    (hc : ∀ {Y : Type u} [TopologicalSpace Y] {A : Y → disk j}
      {v : ∀ y, Slot B t (A y)}, Continuous A → (Continuous fun y => (v y).val) →
        Continuous fun y => out (A y) (v y))
    (hz : ∀ A z, z = axis B t A ∨ A ∈ rim j → out A z = E.sec .unit)
    (f : Maps (stage D j) E) (hf : ∀ A z, f.map ((DiskModel.sphere D j).pair (A,z)) =
      out A (W.put A z))
    (g : Maps (stage (site B x) j) E) (hg : ∀ A z,
      g.map ((DiskModel.sphere _ j).pair (A,z)) = out A (writeAt F A z)) :
    Track f (comp g (O.liftMap (transition F W (mid j)) j)) := by
  obtain ⟨b,h0,h1,hb⟩ := Pinch.asFamily F.undo
  obtain ⟨v,hv⟩ := descendDisk (D := D) (E := E) (j := j)
    ⟨fun z => out z.1 (move F z.1 (W.put z.1 z.2)),hc continuous_fst (moveCont F continuous_fst
      continuous_fst W.cont)⟩
    (fun A h z => hz A _ (.inr h))
    (fun A => hz A _ (.inl (by rw [W.based,moveAxis]))) 
  have h : Track v f := by
    refine diskTrack ⟨fun z => out z.2.1 (act (b z.1) (W.put z.2.1 z.2.2)),
      hc continuous_snd.fst (actCont hb continuous_fst continuous_snd.fst (W.cont.comp continuous_snd))⟩
      (fun s A h z => hz A _ (.inr h)) (fun s A => hz A _ (.inl ?_)) ?_ ?_
    · rw [W.based,actAxis]
    · intro A z
      rw [hv]
      change out A (act (b 0) _) = _
      rw [h0]
      rfl
    · intro A z
      rw [hf]
      change out A (act (b 1) _) = _
      rw [h1]
      rfl
  apply track_iff.mpr
  apply (track_iff.mp h).symm.trans
  apply track_iff.mp
  let c := DiskCoordinates.standard.contraction j
  have c' := c.continuous.comp (continuous_fst.prodMk
    (continuous_snd.fst : Continuous fun z : I × disk j × D.total => z.2.1))
  refine diskTrack ⟨fun z => out z.2.1 (move F z.2.1 (W.put (c (z.1,z.2.1)) z.2.2)),
    hc continuous_snd.fst (moveCont F c' continuous_snd.fst (W.cont.comp (c'.prodMk continuous_snd.snd)))⟩
    (fun s A h z => hz A _ (.inr h)) (fun s A => hz A _ (.inl ?_)) ?_ ?_
  · rw [W.based,moveAxis]
  · intro A z
    rw [hv]
    change out A (move F A (W.put (c (0,A)) z)) = _
    rw [c.apply_zero]; rfl
  · intro A z
    change out A (move F A (W.put (c (1,A)) z)) = g.map ((O.liftMap _ _).map _)
    rw [liftPair,hg,c.apply_one]; rfl
end Chart

namespace Rear
open Column.Tail FilteredPairing.Transport ThomIncidence.Skeleton ThomIncidence.DiskCollar
open scoped unitInterval
variable [CWStructure X] {j : ℕ} {t : CellAt X j} (K : ChartModel q t)
  (O : Operations.{u})

lemma writeLat (d : ℕ) (A : disk j) (s : I) (z : (stage (F q (point j t)) d).total) :
    writeStage K O (d+1) A ((stage _ d).latitude (s,z)) =
      (stage (fibreCone q) d).latitude (s,writeStage K O d A z) := by
  obtain ⟨w,z,rfl⟩ := BareFace.word_cases _ d z
  exact (writeStageWord K O (d+1) A (s,w) z).trans
    (congrArg (fun v => (stage (fibreCone q) d).latitude (s,v))
      (writeStageWord K O d A w z).symm)

omit [CWStructure X] in
lemma castAxis {D E : Sectioned X} (h : D = E) (x : X) :
    castTotal h (D.sec x) = E.sec x := by subst E; rfl

lemma extendEq (D : Sectioned pt.{u}) (k i m : ℕ) :
    stage (stage D (k+i)) m = stage D (k+(i+m)) :=
  (flatten D (k+i) m).trans (congrArg (stage D) (Nat.add_assoc k i m))

def writer (k i m : ℕ) :
    Chart.Write (stage (stage (F q (point j t)) (k+i)) m) (codomain q k (i+m)) t where
  put A z := radialSlot K O k (i+m) A (castTotal (extendEq _ k i m) z)
  cont := (castContinuous _).comp (((coneChange q _).iterate _).down.continuous.comp
      ((O.liftMap (radialCone K) _).map.continuous.comp
        (((DiskCoordinates.coneTriv q (point j t) j).iterate _).write.continuous.comp
          (continuous_fst.prodMk ((castContinuous _).comp continuous_snd)))))
  based A := by
    apply Subtype.ext
    simp only [radialSlot]
    erw [castAxis (extendEq _ k i m),writeStageAxis,castAxis]
    rfl

lemma writerLat (k i m : ℕ) (A : disk j) (s : I)
    (z : (stage (stage (F q (point j t)) (k+i)) m).total) :
    ((writer K O k i (m+1)).put A ((stage _ m).latitude (s,z))).val =
      (codomain q k (i+m)).latitude (s,((writer K O k i m).put A z).val) := by
  let a := extendEq (F q (point j t)) k i m
  let b := (flatten (fibreCone q) k (i+m)).symm
  change castTotal (congrArg Sectioned.suspend b) (writeStage K O (k+(i+m)+1) A
    (castTotal (congrArg Sectioned.suspend a) (_))) = _
  rw [lat,writeLat,lat]
  rfl

variable [Finite (Σ j, Cell X j)] {a₀ : classes (bare p l) (n+k+l)}
    (G : Geometric p q k l n a₀)

lemma writerEmit (r i : ℤ) (h : (n:ℤ)-r = ↑j)
    (A : disk j) (m : ℕ) (w : Word m) (z : (stage (F q (point j t)) (k+i.toNat)).total) :
    emit G r i m h ((writer K G.O k i.toNat m).put A (atWord _ m w z)) =
      atWord (projectedTarget q k n r i) m w
        (emit G r i 0 h (radialSlot K G.O k i.toNat A z)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change _ = (stage _ m).latitude (w.1,atWord _ m w.2 _)
    rw [← ih]
    let v := (writer K G.O k i.toNat m).put A (atWord _ m w.2 z)
    let y : CollapseComparison.upper (codomain q k (i.toNat+m)) n r :=
      ⟨v.val,by rw [← v.property,h]; exact lands t A⟩
    refine Eq.trans ?_ ((G.model.out r i).lat m w.1 y)
    apply congrArg ((G.model.out r i).reduction (m+1))
    apply congrArg (insertLayer _ _ _)
    exact Subtype.ext (writerLat K G.O k i.toNat m A w.1 (atWord _ m w.2 z))

omit [CWStructure X] [Finite (Σ j, Cell X j)] in
lemma flipPair (D : Sectioned pt.{u}) (j m : ℕ) (w : Word m) (A : disk j) (z : D.total) :
    (Blocks.flip D m j).map (atWord _ m w ((DiskModel.sphere D j).pair (A,z))) =
      (DiskModel.sphere _ j).pair (A,atWord D m w z) := by
  rw [DiskCoordinates.sphereWord,DiskCoordinates.sphereWord,Blocks.flipWord]

lemma switched (r i : ℤ) (h : (n:ℤ)-r = ↑j) (m : ℕ)
    (o : Maps (stage (stage (F q (point j t)) (k+i.toNat)) j) (projectedTarget q k n r i))
    (ho : ∀ A z, o.map ((DiskModel.sphere _ j).pair (A,z)) =
      emit G r i 0 h (radialSlot K G.O k i.toNat A z))
    {x : X} {H : (chart j t).Homotopy (.const _ x)}
    (R : Frame (codomain q k (i.toNat+m)) t x H)
    (g : Maps (stage (site (codomain q k (i.toNat+m)) x) j)
      (stage (projectedTarget q k n r i) m))
    (hg : ∀ A z, g.map ((DiskModel.sphere _ j).pair (A,z)) =
      emit G r i m h (writeAt R A z)) :
    Track (G.O.liftMap o m)
      (comp (comp g (G.O.liftMap (Chart.transition R (writer K G.O k i.toNat m)
        (Chart.mid j)) j)) (Blocks.flip (stage (F q (point j t)) (k+i.toNat)) m j)) := by
  let W := writer K G.O k i.toNat m
  let D := stage (F q (point j t)) (k+i.toNat)
  obtain ⟨v,hv⟩ := descendDisk (j := j) (D := stage D m) (E := stage (projectedTarget q k n r i) m)
    ⟨fun z => emit G r i m h (W.put z.1 z.2),emitCont h W.cont⟩
    (fun A ha z => emitZero h _ (.inr ha)) (fun A => emitZero h _ (.inl (W.based A)))
  have e : G.O.liftMap o m = comp v (Blocks.flip D m j) := by
    apply extMap
    intro z
    obtain ⟨w,z,rfl⟩ := BareFace.word_cases _ m z
    rcases (DiskModel.sphere D j).cover z with rfl|⟨A,y,rfl⟩
    · rw [FibreSectionModel.Layer.word_axis,MapRel.based,MapRel.based]
    change _ = v.map ((Blocks.flip D m j).map _)
    rw [liftWord,ho,flipPair,hv]
    exact (writerEmit K G r i h A m w y).symm
  rw [e]
  have tr := Chart.changeFrame G.O R W (fun _ z => emit G r i m h z)
    (fun _ hc => emitCont h hc) (fun _ _ => emitZero h _) v hv g hg
  exact FibreSectionModel.Layer.trComp tr (ident _) (Blocks.flip D m j)

open CellPages.SectionIncidence.Interval.Latitude Representative

omit [CWStructure X] [Finite (Σ j, Cell X j)] in
lemma finishScale {O : Operations.{u}} (L : Cancellation O) {D E : Sectioned pt.{u}}
    {m : ℕ} {f g h : Maps (stage D m) (stage E m)} {s : ℤ}
    (tr : Track f g) (e : Scales O g h s) :
    cls (D := D) (E := E) m f = s • (show ab O D E from cls (D := D) (E := E) m h) := by
  have a : presents O h m (cls (D := D) (E := E) m h) := ⟨rfl,rfl,rfl⟩
  have b : presents O g m (cls (D := D) (E := E) m f) := ⟨rfl,rfl,Quot.sound (Move.track tr)⟩
  exact Representative.unique b (fromScale L a e)

omit [CWStructure X] [Finite (Σ j, Cell X j)] in
lemma reassociate {A B C D : Sectioned pt.{u}} (h : A = B) (v : Maps C D) (f : Maps A C) :
    comp v (renameMap h rfl f) = renameMap h rfl (comp v f) := by subst B; rfl

variable {G} {r i : ℤ} (R : RectangleModel G r i) (hq : Spherical q l)
  (t : CellAt X ((n:ℤ)-r).toNat) (m : ℕ)

def atCentre :
    Maps (stage (stage (F q (point _ t)) (k+i.toNat)) m) (localTarget q k i m t) :=
  Chart.transition (R.rear m t)
    (writer (chartModel q t hq.1).some G.O k i.toNat m) (Chart.mid _)

lemma realizeFrame (hr : 0 ≤ r) (hs : r ≤ n)
    (f : Maps (stage (normal k l ((-i).toNat+m)) r.toNat)
      (stage (stage (F q (point _ t)) (k+i.toNat)) m))
    (x : thomAt G.O q l (r-i) (point _ t)) (hf : presents G.O f (rankHeight k l m r i) x)
    (g : Maps (stage (localTarget q k i m t) ((n:ℤ)-r).toNat)
      (stage (projectedTarget q k n r i) m))
    (hg : ∀ B z, g.map ((DiskModel.sphere _ _).pair (B,z)) = insertAt R t hs m B z) :
    ∃ z : diskCh G.O q l (r-i) _ t,
      geometricShift G (r-i) hq (fun _ => false) _ t z = x ∧
      cellClass (G := G) (i := i) hs t z =
        ((-1:ℤ)^(((n:ℤ)-r).toNat*(k+i.toNat+m))) •
          (show ab G.O (sphere (n+k+l+(-i).toNat)) (projectedTarget q k n r i) from
            cls (D := sphere (n+k+l+(-i).toNat)) (E := projectedTarget q k n r i) m
              (renameMap (orderEq (k := k) (l := l) (n := n) r i m (by omega)) rfl
                (comp g (G.O.liftMap (comp (atCentre R hq t m) f) ((n:ℤ)-r).toNat)))) := by
  obtain ⟨z,o,y,hz,ho,ey,s⟩ := realize G r i hr hs hq t m f x hf
  have tr := switched (chartModel q t hq.1).some G r i (by omega) m o ho (R.rear m t) g hg
  have h := FibreSectionModel.Layer.trComp tr (ident _) y
  have a := s.postcomp (comp g (G.O.liftMap (atCentre R hq t m) ((n:ℤ)-r).toNat))
  rw [reassociate] at a
  refine ⟨z,hz,ey.trans ?_⟩
  rw [FibreThomTower.lift_comp]
  exact finishScale G.L h a
end Rear

namespace Chart
open FibreEvaluation
open scoped unitInterval
variable {D E : Sectioned pt.{u}} {j : ℕ}
    [CWStructure X] {B : Sectioned X} {t : CellAt X j} {x : X}
    {K : (chart j t).Homotopy (.const _ x)}

structure Read (B : Sectioned X) (t : CellAt X j) (E : Sectioned pt.{u}) where
  get : ∀ A : disk j, Slot B t A → E.total
  cont : ∀ {Y : Type u} [TopologicalSpace Y] {A : Y → disk j}
    {v : ∀ y, Slot B t (A y)}, Continuous A → (Continuous fun y => (v y).val) →
        Continuous fun y => get (A y) (v y)
  based : ∀ A, get A (axis B t A) = E.sec .unit

def back (F : Frame B t x K) (V : Read B t E) (A : disk j) :
    Maps (site B x) E where
  map := ⟨fun z => V.get A (writeAt F A z),
    V.cont continuous_const (putCont F continuous_const continuous_id)⟩
  «over» _ := rfl
  based _ := by change V.get _ _ = _; rw [writeAxis,V.based]
  vanishes _ h := h.elim

lemma changeRead (F : Frame B t x K) (V : Read B t E)
    (W : Write D B t) (hr : ∀ A, A ∈ rim j → ∀ z, W.put A z = axis B t A)
    (f : Maps (stage D j) E) (hf : ∀ A z, f.map ((DiskModel.sphere D j).pair (A,z)) =
      V.get A (W.put A z))
    (g : Maps (stage D j) (site B x)) (hg : ∀ A z,
      g.map ((DiskModel.sphere _ j).pair (A,z)) = readAt F (W.put A z)) :
    Track f (comp (back F V (mid j)) g) := by
  obtain ⟨b,h0,h1,hb⟩ := Pinch.asFamily F.undo
  obtain ⟨v,hv⟩ := descendDisk (D := D) (E := E) (j := j)
    ⟨fun z => V.get z.1 (move F z.1 (W.put z.1 z.2)),V.cont continuous_fst
      (moveCont F continuous_fst continuous_fst W.cont)⟩
    (fun A h z => by simp only [ContinuousMap.coe_mk,hr A h,moveAxis,V.based])
    (fun A => by simp only [ContinuousMap.coe_mk,W.based,moveAxis,V.based])
  have h : Track v f := by
    refine diskTrack ⟨fun z => V.get z.2.1 (act (b z.1) (W.put z.2.1 z.2.2)),
      V.cont continuous_snd.fst (actCont hb continuous_fst continuous_snd.fst
        (W.cont.comp continuous_snd))⟩ ?_ ?_ ?_ ?_
    · intro s A ha z
      simp only [ContinuousMap.coe_mk,hr A ha,actAxis,V.based]
    · intro s A
      simp only [ContinuousMap.coe_mk,W.based,actAxis,V.based]
    · intro A z
      rw [hv]
      change V.get A (act (b 0) _) = _
      rw [h0]; rfl
    · intro A z
      rw [hf]
      change V.get A (act (b 1) _) = _
      rw [h1]; rfl
  apply track_iff.mpr
  apply (track_iff.mp h).symm.trans
  apply track_iff.mp
  let c := DiskCoordinates.standard.contraction j
  have c' := c.continuous.comp (continuous_fst.prodMk
    (continuous_snd.fst : Continuous fun z : I × disk j × D.total => z.2.1))
  refine diskTrack ⟨fun z => V.get (c (z.1,z.2.1))
    (move F (c (z.1,z.2.1)) (W.put z.2.1 z.2.2)),
    V.cont c' (moveCont F continuous_snd.fst c' (W.cont.comp continuous_snd))⟩ ?_ ?_ ?_ ?_
  · intro s A ha z
    simp only [ContinuousMap.coe_mk,hr A ha,moveAxis,V.based]
  · intro s A
    simp only [ContinuousMap.coe_mk,W.based,moveAxis,V.based]
  · intro A z
    rw [hv]
    simp only [ContinuousMap.coe_mk]
    rw [c.apply_zero]
    rfl
  · intro A z
    change V.get (c (1,A)) (move F _ _) = (back _ _ _).map (g.map _)
    rw [hg,c.apply_one]; rfl

variable [Finite (Σ j, Cell X j)] {r : ℤ} {A : Sectioned X} {y : X}
  {H : (chart j t).Homotopy (.const _ y)}
  (e : r = ↑j) (s : PartialMap A B r)

def applyWrite (W : Write D A t) : Write D B t where
  put _ z := applySlot e s (W.put _ z)
  cont := applyCont e s W.cont
  based a := by rw [W.based,applyAxis]

lemma compare (O : Operations.{u}) (J : Frame A t y H) (F : Frame B t x K)
    (W : Write D A t) (V : Read B t E)
    (f : Maps (stage D j) E)
    (hf : ∀ a z, f.map ((DiskModel.sphere D j).pair (a,z)) =
      V.get a (applySlot e s (W.put a z)))
    (g : Maps (stage (site A y) j) (site B x))
    (hg : ∀ a z, g.map ((DiskModel.sphere _ j).pair (a,z)) =
      readAt F (applySlot e s (writeAt J a z))) :
    Track f (comp (back F V (mid j)) (comp g (O.liftMap (transition J W (mid j)) j))) := by
  let U := applyWrite e s W
  have hr (a) (ha : a ∈ rim j) (z) : U.put a z = axis B t a := applyRim e s _ ha
  obtain ⟨v,hv⟩ := descendDisk (D := D) (E := site B x) (j := j)
    ⟨fun z => readAt F (U.put z.1 z.2),readContinuous F continuous_fst U.cont⟩
    (fun a h z => by simp only [ContinuousMap.coe_mk,hr a h,readAxis])
    (fun a => by simp only [ContinuousMap.coe_mk,U.based,readAxis])
  have tr := changeFrame O J W (E := site B x) (fun _ z => readAt F (applySlot e s z))
    (by
      intro Y _ a z ha h
      exact readContinuous F ha (applyCont e s h))
    (by
      rintro a z (rfl|h)
      · rw [applyAxis,readAxis]
      rw [applyRim e s z h,readAxis]) v hv g hg
  exact track_iff.mpr ((track_iff.mp (changeRead F V U hr f hf v hv)).trans
    (track_iff.mp (FibreSectionModel.Layer.trComp tr (back F V (mid j)) (ident _))))
end Chart

namespace Front
open DiskCoordinates Relative FaceModel DiskModel FilteredPairing.Transport Column.Tail
variable [CWStructure X] {O : Operations.{u}} {P : Precomposition O}
  {L : Cancellation O} {b : ℤ} {T : SectionTower O P L p q k l unitParam}
  {M : CellPages.Coordinates (mapsAt O p q k l b)}
  (J : GeometricCoordinates T M) (j : ℕ) (u : CellAt X j) (m : ℕ)

def graphWrite :=
  O.liftMap (O.liftMap (comp (toGraph p l j u) (J.diskAction j u).insert) (neg j b)) m

def downInput (p : C(U,X)) (l : ℕ) (b : ℤ) (j : ℕ) (u : CellAt X j) (m : ℕ) :=
  ((rebaseChange (chart j u) (source p l unitParam)).iterate (neg j b)).iterate m

def inputSlot (A : disk j) (z : (stage (stage (stage (F p (point j u)) l) (neg j b)) m).total) :
    Slot (CollapseComparison.domain p l (neg j b+m)) u A :=
  let W := ((flatTriv p (point j u) j l).iterate (neg j b)).iterate m
  ⟨castTotal (flatten (source p l unitParam) (neg j b) m)
    ((downInput p l b j u m).down ((graphWrite J j u m).map (W.write (A,z)))),by
    rw [Rear.castProj,Change.proj,MapRel.over,Triv.proj]⟩

def sourceWrite :
    Chart.Write (stage (stage (stage (F p (point j u)) l) (neg j b)) m)
      (CollapseComparison.domain p l (neg j b+m)) u where
  put := inputSlot J j u m
  cont := (Rear.castContinuous _).comp ((downInput p l b j u m).down.continuous.comp
    ((graphWrite J j u m).map.continuous.comp (ContinuousMap.continuous _)))
  based A := by
    apply Subtype.ext
    simp only [inputSlot]
    erw [Triv.axis,MapRel.based,Change.sec,Rear.castAxis]
    rfl

lemma inputWord (A : disk j) (w : Word m) (v : Word (neg j b))
    (z : (stage (F p (point j u)) l).total) :
    ((sourceWrite J j u m).put A (atWord _ m w (atWord _ (neg j b) v z))).val =
      (Encoding.partWord (source p l unitParam) _ (join _ v _ w)
        (Column.onGraph j u (Column.inserted J j u
          ((flatTriv p (point j u) j l).write (A,z))))).val := by
  simp only [sourceWrite,inputSlot,graphWrite,downInput]
  rw [Column.writeWord,Column.writeWord,liftWord,liftWord,Column.downWord,Column.downWord,
    flattenWord]
  rfl

def slotUp (q : C(V,X)) (k : ℕ) (b : ℤ) (j : ℕ) (u : CellAt X j) (m : ℕ)
    (A : disk j) (z : Slot (codomain q k (pos j b+m)) u A) :=
  (Column.outChart q k b j u m).up
    ⟨(A,castTotal (flatten (bare q k) (pos j b) m).symm z.val),
      by rw [Rear.castProj]; exact z.property⟩

def targetRead : Chart.Read (codomain q k (pos j b+m)) u (stage (dst q k b j u) m) where
  get A z := Column.readOut J j u m ((Column.toFixed J j u m).map (slotUp q k b j u m A z))
  cont := by
    intro Y _ a z ha hz
    exact (Column.readOut J j u m).continuous.comp ((Column.toFixed J j u m).map.continuous.comp
      ((Column.outChart q k b j u m).up.continuous.comp
        ((ha.prodMk ((Rear.castContinuous _).comp hz)).subtype_mk _)))
  based A := by
    have h : slotUp q k b j u m A (RectangleSpec.axis _ _ _) =
        (stage (stage (bare (cp q (chart j u)) k) (pos j b)) m).sec A := by
      refine Eq.trans ?_ ((Column.outChart q k b j u m).up_sec A)
      apply congrArg (Column.outChart q k b j u m).up
      exact Subtype.ext (Prod.ext rfl (Rear.castAxis _ _))
    rw [h,MapRel.based]
    exact Triv.sec _ _

lemma readValue (A : disk j) (z : Slot (codomain q k (pos j b+m)) u A)
    (y : (stage (stage (bare (cp q (chart j u)) k) (pos j b)) m).total)
    (ha : (stage (stage (bare (cp q (chart j u)) k) (pos j b)) m).proj y = A)
    (hy : (Column.outChart q k b j u m).down y =
      castTotal (flatten (bare q k) (pos j b) m).symm z.val) :
    (targetRead J j u m).get A z =
      Column.readOut J j u m ((Column.toFixed J j u m).map y) := by
  have h : slotUp q k b j u m A z = y := by
    refine Eq.trans ?_ ((Column.outChart q k b j u m).up_down y)
    apply congrArg (Column.outChart q k b j u m).up
    exact Subtype.ext (Prod.ext ha.symm hy.symm)
  change Column.readOut _ _ _ _ ((Column.toFixed _ _ _ _).map _) = _
  rw [h]
variable [Finite (Σ j, Cell X j)]
lemma strictPair {s : strict p q k l j (j-b) m}
    {g : Maps (stage (Column.layerSource p l j) (neg j b + m))
      (codomain q k (pos j b + m))}
    (hg : Encoding.Realizes _ (Encoding.toFlat j s) g)
    (A : disk j) (z : (stage (stage (stage (F p (point j u)) l) (neg j b)) m).total) :
    let f := renameMap (flatten (Column.layerSource p l j) _ m).symm
      (flatten (bare q k) _ m).symm g
    readMap J j u m (Column.diskRepresentative J j u m f) (A,z) =
      (targetRead J j u m).get A (applySlot rfl s ((sourceWrite J j u m).put A z)) := by
  intro f
  obtain ⟨w,z,rfl⟩ := BareFace.word_cases _ m z
  obtain ⟨v,z,rfl⟩ := BareFace.word_cases _ (neg j b) z
  obtain ⟨e,ha,he,eq⟩ := strictValue J j u m hg A w v z
  refine eq.trans (readValue J j u m A _ e ha ?_).symm
  refine he.trans (congrArg (castTotal _) ?_)
  apply congrArg (fun x => (s.map x).val)
  exact Subtype.ext (inputWord J j u m A w v z).symm
end Front

namespace Chart
open FibreEvaluation
open FibreSectionModel.Layer (trComp)
variable [CWStructure X] [Finite (Σ j, Cell X j)] {r : ℤ} {j : ℕ} {t : CellAt X j}
  {D E Z : Sectioned pt.{u}} {A B : Sectioned X} {x y : X}
  {H : (chart j t).Homotopy (.const _ y)} {K : (chart j t).Homotopy (.const _ x)}
  (e : r = ↑j) (s : PartialMap A B r)

lemma compareWith (O : Operations.{u}) (J : Frame A t y H) (F : Frame B t x K)
    (W : Write D A t) (V : Read B t E)
    (f : Maps (stage D j) E)
    (hf : ∀ a z, f.map ((DiskModel.sphere D j).pair (a,z)) =
      V.get a (applySlot e s (W.put a z)))
    (g : Maps (stage Z j) (site B x)) (v : Maps Z (site A y))
    (hg : ∀ a z, g.map ((DiskModel.sphere _ j).pair (a,z)) =
      readAt F (applySlot e s (writeAt J a (v.map z))))
    (w : Maps Z D) (hw : Track (comp (transition J W (mid j)) w) v) :
    Track (comp f (O.liftMap w j)) (comp (back F V (mid j)) g) := by
  obtain ⟨a,ha⟩ := descendDisk (D := site A y) (E := site B x) (j := j)
    ⟨fun z => readAt F (applySlot e s (writeAt J z.1 z.2)),by
      apply readContinuous F continuous_fst
      apply applyCont
      exact putCont J continuous_fst continuous_snd⟩
    (fun a h z => by
      change readAt _ _ = _
      rw [applyRim e s _ h,readAxis])
    (fun a => by
      change readAt _ _ = _
      rw [writeAxis,applyAxis,readAxis])
  have eq : g = comp a (O.liftMap v j) := by
    apply diskExt
    intro u z
    change _ = a.map ((O.liftMap _ _).map _)
    rw [liftPair,ha,hg]
    rfl
  have h := trComp (compare e s O J F W V f hf a ha) (ident _) (O.liftMap w j)
  have l := upTrack O hw j
  rw [FibreThomTower.lift_comp] at l
  rw [eq]
  exact track_iff.mpr ((track_iff.mp h).trans
    (track_iff.mp (trComp l (comp (back F V (mid j)) a) (ident _))))
end Chart

namespace Centre
open TravelPoint TransportSpec FilteredPairing.Transport Column.Tail
open CellPages.SectionIncidence.Interval.Latitude (recast)
open FibreSectionModel.Layer (trComp trJoin)
open scoped unitInterval
variable {O : Operations.{u}} {A B D E : Sectioned pt.{u}} {x y : X}

lemma liftIdent (O : Operations.{u}) (A : Sectioned pt.{u}) (m : ℕ) :
    O.liftMap (ident A) m = ident _ := by
  apply extMap
  intro z
  obtain ⟨w,z,rfl⟩ := BareFace.word_cases _ m z
  rw [liftWord]; rfl

lemma doubleFixed (O : Operations.{u}) (k c : ℕ) {v : Maps A A}
    (h : Track v (ident _)) :
    Track (O.liftMap (O.liftMap v k) c) (ident _) := by
  have e := upTrack O (upTrack O h k) c
  rw [liftIdent,liftIdent] at e
  exact e

lemma fixedPath (hp : Spherical p k) (o : Orientation p k)
    {v : Square (atPoint p x) (atPoint p x)} {γ : Path x x}
    (h : Along p γ v) : Track (ptMap v.map) (ident _) := by
  have hd : ∀ j, degreeInjective.{u} j
    | 0 => degreeZero
    | j+1 => Degree.degree j
  exact FibreFrame.fixed (rigidityOfDegree hp o (hd k)) v (positiveAlong o h)

lemma moveLoop {S : Sectioned X} {a c : ℕ} {e : Writes p S a c}
    {M : Maps (site (Twice S a c) x) (site (Twice S a c) x)}
    (hp : Spherical p k) (op : Orientation p k) (h : Oriented e O op M) :
    Track (comp M (e x)) (e x) := by
  obtain ⟨v,hv,ht⟩ := h
  have hd : ∀ j, degreeInjective.{u} j
    | 0 => degreeZero
    | j+1 => Degree.degree j
  exact trJoin ht (trComp (doubleFixed O a c
    (FibreFrame.fixed (rigidityOfDegree hp op (hd k)) v hv)) (e x) (ident _))

lemma castMap (h : A = B) (z : A.total) : (recast h).map z = castTotal h z := by subst B; rfl
lemma castBack (h : A = B) : comp (recast h) (recast h.symm) = ident _ := by subst B; rfl
lemma changeOut (h : B = D) (f : Maps A B) : renameMap rfl h f = comp (recast h) f := by
  subst D; rfl

abbrev three (D : Sectioned pt.{u}) (k i m : ℕ) := stage (stage (stage D k) i) m

def regroup (D : Sectioned pt.{u}) (k i m : ℕ) :
    Maps (three D k i m) (Twice D k (i+m)) := recast (flatten (stage D k) i m)

def regroupLeft (D : Sectioned pt.{u}) (k i m : ℕ) :
    Maps (three D k i m) (Twice D (k+i) m) :=
  recast (congrArg (fun T => stage T m) (flatten D k i))

lemma regroupWord (D : Sectioned pt.{u}) (k i m : ℕ) (w : Word m) (v : Word i)
    (z : (stage D k).total) :
    (regroup D k i m).map (atWord _ m w (atWord _ i v z)) =
      atWord _ (i+m) (Front.join i v m w) z := by
  rw [regroup,castMap,Front.flattenWord]

lemma regroupLeftWord (O : Operations.{u}) (D : Sectioned pt.{u}) (k i m : ℕ) (w : Word m) (v : Word i)
    (d : Word k) (z : D.total) :
    (regroupLeft D k i m).map (atWord _ m w (words D v d z)) =
      atWord _ m w (atWord D (k+i) (Front.join k d i v) z) := by
  have h := liftWord O (recast (flatten D k i)) m w (words D v d z)
  rw [Blocks.liftCast,castMap (flatten D k i),words,Front.flattenWord] at h
  exact h

def triple (O : Operations.{u}) (k i m : ℕ) (v : Maps A B) :=
  O.liftMap (O.liftMap (O.liftMap v k) i) m

lemma flattenComp (O : Operations.{u}) (k i m : ℕ) (v : Maps A B) :
    comp (regroup B k i m) (triple O k i m v) =
      comp (O.liftMap (O.liftMap v k) (i+m)) (regroup A k i m) := by
  apply extMap
  intro z
  obtain ⟨a,z,rfl⟩ := BareFace.word_cases _ m z
  obtain ⟨b,z,rfl⟩ := BareFace.word_cases _ i z
  change (regroup _ _ _ _).map ((O.liftMap (O.liftMap _ _) _).map _) =
    (O.liftMap _ _).map ((regroup _ _ _ _).map _)
  rw [liftWord,liftWord,regroupWord,regroupWord,liftWord]

lemma tripleFixed (O : Operations.{u}) (k c m : ℕ) {v : Maps A A}
    (h : Track v (ident _)) : Track (triple O k c m v) (ident _) := by
  have e := upTrack O (doubleFixed O k c h) m
  rw [liftIdent] at e
  exact e

lemma trackRight {v w : Maps A B} (h : Track v w) (f : Maps D A) :
    Track (comp v f) (comp w f) := trComp h (ident _) f
lemma trackLeft {v w : Maps A B} (h : Track v w) (f : Maps B D) :
    Track (comp f v) (comp f w) := trComp h f (ident _)
lemma trackRev {v w : Maps A B} (h : Track v w) : Track w v :=
  FibreEvaluation.track_iff.mpr (FibreEvaluation.track_iff.mp h).symm

lemma trackCancel {v w : Maps A B} (f : Maps D A) (g : Maps A D)
    (h : comp f g = ident _) (e : Track (comp v f) (comp w f)) : Track v w := by
  have l : Track (comp v (comp f g)) (comp w (comp f g)) := trackRight e g
  rw [h] at l
  exact l

lemma idOfComposite (v : Maps A B) (w : Maps B A) (f : Maps A B)
    (h : Track (comp w v) (ident _)) (e : Track (comp f w) (ident _)) : Track v f :=
  trJoin (trackRev (trackRight e v)) (trackLeft h f)

open Interval.Points
variable [CWStructure X]

lemma referenceWrite (O : Operations.{u}) {c : ℕ} (r : Reference p k l c x) :
    r.write = comp (marked p l c x) (O.liftMap (O.liftMap r.fromSphere l) c) := by
  apply siteExt
  intro z
  obtain ⟨w,z,rfl⟩ := BareFace.word_cases _ c z
  obtain ⟨d,z,rfl⟩ := BareFace.word_cases _ l z
  obtain ⟨y,e,_,h₁,h₂,h₃⟩ := r.unit w d z
  refine e.trans ?_
  change _ = ((marked p l c x).map ((O.liftMap _ _).map _)).val.2
  rw [liftWord,liftWord]
  refine Eq.trans ?_ (markedWord p x w d (r.fromSphere.map z)).symm
  have a : y = ((core p x 0).map (r.fromSphere.map z)).val.2 := by
    generalize r.fromSphere.map z = u at *
    revert u
    refine DiskModel.gen (atPoint p x) ?_ ?_ ?_
    · intro _ _ h
      exact h rfl
    · intro a _ h _
      exact h rfl
    · intro t a h _ _
      exact h t a rfl
  rw [a]; rfl

lemma markedValue (p : C(U,X)) (x : X) (l c : ℕ)
    (w : Word c) (z : (stage (F p x) l).total) :
    ((marked p l c x).map (atWord _ c w z)).val.2 =
    atWord (source p l unitParam) c w ((sourceAt p x l).val z) := by
  obtain ⟨d,z,rfl⟩ := BareFace.word_cases _ l z
  refine (markedWord p x w d z).trans ?_
  unfold sourceAt
  rw [over_word]
  rfl

abbrev plainThree (q : C(V,X)) (k c m : ℕ) (x : X) :=
  comp (plain q k (c+m) x) (regroup (F q x) k c m)

lemma plainValue (q : C(V,X)) (x : X) (k c m : ℕ)
    (z : (three (F q x) k c m).total) :
    ((plainThree q k c m x).map z).val.2 =
      castTotal (flatten (bare q k) c m) ((trg q x k c m).down z) := by
  obtain ⟨w,z,rfl⟩ := BareFace.word_cases _ m z
  obtain ⟨v,z,rfl⟩ := BareFace.word_cases _ c z
  obtain ⟨d,z,rfl⟩ := BareFace.word_cases _ k z
  change ((plain _ _ _ _).map ((regroup _ _ _ _).map _)).val.2 = _
  rw [regroupWord]
  refine (plainWord q x _ d z).trans ?_
  unfold trg
  rw [point_word,point_word,point_word,Front.flattenWord]
  rfl

variable {S : Sectioned X} {j : ℕ} {u : CellAt X j}

def push (W : Chart.Write A S u) : Maps A (site S (point j u)) where
  map := ⟨fun z => ⟨(.unit,(W.put (Chart.mid j) z).val),(W.put _ z).property⟩,
    (continuous_const.prodMk (W.cont.comp (continuous_const.prodMk continuous_id))).subtype_mk _⟩
  «over» _ := rfl
  based _ := Subtype.ext (Prod.ext rfl (congrArg Subtype.val (W.based _)))
  vanishes _ h := h.elim

def extract (V : Chart.Read S u A) : Maps (site S (point j u)) A where
  map := ⟨fun z => V.get (Chart.mid j) ⟨z.val.2,z.property⟩,V.cont continuous_const continuous_subtype_val.snd⟩
  «over» _ := rfl
  based _ := V.based _
  vanishes _ h := h.elim

section
open DiskCoordinates Relative FaceModel
variable {P : Precomposition O} {L : Cancellation O} {b : ℤ}
    {T : SectionTower O P L p q k l unitParam}
    {M : CellPages.Coordinates (mapsAt O p q k l b)}
    (J : GeometricCoordinates T M) (j : ℕ) (u : CellAt X j) (m : ℕ)

lemma sourceMap :
    let r := route (J.diskAction j u) (Chart.mid j)
    let c := neg j b
    let x := point j u
    push (Front.sourceWrite J j u m) =
      comp (comp (marked p l (c+m) x) (regroup (F p x) l c m))
        (triple O l c m (ptMap r.v.map)) := by
  intro r c x
  let a := J.diskAction j u
  let d := Chart.mid j
  let W := Front.flatTriv p x j l
  apply siteExt
  intro z
  obtain ⟨w,z,rfl⟩ := BareFace.word_cases _ m z
  obtain ⟨v,z,rfl⟩ := BareFace.word_cases _ c z
  have e := source_eq a d r (W.write (d,z)) (W.proj d z)
  rw [src_read] at e
  change _ = (sourceAt p x l).val ((O.liftMap _ _).map (W.read (W.write (d,z)))) at e
  rw [W.rw'] at e
  refine (Front.inputWord J j u m d w v z).trans ?_
  change atWord (source p l unitParam) (c+m) _ ((chartSource j u p l).down
    (a.insert.map (W.write (d,z)))) = ((marked p l (c+m) x).map
      ((regroup _ _ _ _).map ((O.liftMap (O.liftMap _ _) _).map _))).val.2
  rw [liftWord,liftWord,regroupWord,markedValue,e]

lemma sourceTrack (hp : Spherical p k) (op : Orientation p k) :
    Track (push (Front.sourceWrite J j u m))
      (comp (marked p l (neg j b+m) (point j u)) (regroup (F p (point j u)) l (neg j b) m)) := by
  rw [sourceMap]
  let r := route (J.diskAction j u) (Chart.mid j)
  exact trackLeft (tripleFixed O l (neg j b) m (fixedPath hp op r.hv)) _

lemma readOut_eq (z : (stage (stage (rangeObj q (point j u) j k) (pos j b)) m).total) :
    Column.readOut J j u m z = (Interval.outputTriv q (point j u) j k (pos j b) m).read z := by
  obtain ⟨w,z,rfl⟩ := BareFace.word_cases _ m z
  obtain ⟨v,z,rfl⟩ := BareFace.word_cases _ (pos j b) z
  obtain ⟨d,z,rfl⟩ := BareFace.word_cases _ k z
  unfold Column.readOut FixedReading.full Interval.outputTriv
  erw [FixedReading.readWord,FixedReading.readWord,FixedReading.readWord,
    FixedReading.readWord,FixedReading.readWord,FixedReading.readWord]
  exact congrArg (fun z => atWord _ m w (atWord _ (pos j b) v (atWord _ k d z)))
    (Interval.reader_unique (J.diskAction j u).reduction.right z)

lemma targetMap :
    let r := route (J.diskAction j u) (Chart.mid j)
    let c := pos j b
    let x := point j u
    comp (extract (Front.targetRead J j u m)) (plainThree q k c m x) =
      triple O k c m (ptMap r.w.map) := by
  intro r c x
  let a := J.diskAction j u
  let d := Chart.mid j
  apply extMap
  intro z
  let y := (plainThree q k c m x).map z
  let t : Slot (codomain q k (c+m)) u d := ⟨y.val.2,y.property⟩
  let e := Column.outChart q k b j u m
  let s := Front.slotUp q k b j u m d t
  have hs : (stage (stage (bare (cp q (chart j u)) k) c) m).proj s = d := e.up_proj _
  have he : e.down s = (trg q x k c m).down z := by
    refine Eq.trans (e.down_up _) ?_
    change castTotal (flatten (bare q k) c m).symm ((plainThree _ _ _ _ _).map z).val.2 = _
    rw [plainValue]
    exact eq_of_heq ((Rear.castHEq _ _).trans (Rear.castHEq _ _))
  change Column.readOut J j u m ((Column.toFixed J j u m).map s) = _
  rw [readOut_eq]
  exact target_eq a d r c m s hs z he

lemma targetTrack (hq : Spherical q l) (oq : Orientation q l) :
    Track (comp (extract (Front.targetRead J j u m)) (plainThree q k (pos j b) m (point j u)))
      (ident _) := by
  rw [targetMap]
  let r := route (J.diskAction j u) (Chart.mid j)
  exact tripleFixed O k (pos j b) m (fixedPath hq oq r.hw)
end

omit [CWStructure X] in
lemma alongRound {S : Sectioned X} {a c : ℕ} {e : Writes p S a c}
    {M : Maps (site (Twice S a c) x) (site (Twice S a c) y)}
    (hp : Spherical p k) (op : Orientation p k) (h : Oriented e O op M)
    {γ : Path y x} {v : Square (atPoint p y) (atPoint p x)} (hv : Along p γ v) :
    Track (comp M (comp (e x) (O.liftMap (O.liftMap (ptMap v.map) a) c))) (e y) := by
  obtain ⟨w,hw,ht⟩ := h
  have hd : ∀ j, degreeInjective.{u} j
    | 0 => degreeZero
    | j+1 => Degree.degree j
  have r := FibreFrame.fixed (rigidityOfDegree hp op (hd k)) (w.comp v)
    (Positive.comp hw (positiveAlong op hv))
  have l := doubleFixed O a c r
  rw [ThomFamilies.functorial.2] at l
  change Track (O.liftMap (O.liftMap (comp (ptMap w.map) (ptMap v.map)) a) c) _ at l
  rw [FibreThomTower.lift_comp,FibreThomTower.lift_comp] at l
  exact trJoin (trackRight ht _) (trackLeft l (e y))

section
open DiskCoordinates Relative FaceModel
variable {P : Precomposition O} {L : Cancellation O} {b : ℤ}
    {T : SectionTower O P L p q k l unitParam}
    {M : CellPages.Coordinates (mapsAt O p q k l b)}
    (J : GeometricCoordinates T M) (j : ℕ) (u : CellAt X j) (m : ℕ)

lemma inputCentre (hp : Spherical p k) (op : Orientation p k)
    {H : (chart j u).Homotopy (.const _ x)}
    (J₀ : Frame (CollapseComparison.domain p l (neg j b+m)) u x H)
    (r : Reference p k l (neg j b+m) x)
    {δ : Path x (point j u)} {a : Square (atPoint p x) (atPoint p (point j u))}
    (ha : Along p δ a) :
    Track (comp (Chart.transition J₀ (Front.sourceWrite J j u m) (Chart.mid j))
      (RectangleRank.input O l (j-b) m (comp (ptMap a.map) r.fromSphere))) r.write := by
  let : LocallyCompactSpace (disk.{u} j) :=
    inferInstanceAs (LocallyCompactSpace (ULift.{u} (Disk j)))
  let c := neg j b
  let F₀ := F p (point j u)
  let W := Front.sourceWrite J j u m
  let L := sample J₀.read.finish (Chart.mid j)
  let E := marked p l (c+m)
  have hL := Guided.leg (markedGuided hp op l (c+m)) (Mobile.stage (sourceMobile hp.1 l) _)
    O H (Chart.mid j) J₀.read
  have h : Track (comp L (comp (E (point j u))
      (O.liftMap (O.liftMap (ptMap a.map) l) (c+m)))) (E x) :=
    alongRound hp op hL ha
  let v := O.liftMap (O.liftMap r.fromSphere l) (c+m)
  let w := RectangleRank.input O l (j-b) m (comp (ptMap a.map) r.fromSphere)
  have hw : comp (regroup F₀ l c m) w =
      comp (O.liftMap (O.liftMap (ptMap a.map) l) (c+m)) v := by
    unfold w RectangleRank.input regroup
    rw [changeOut,FibreThomTower.lift_comp,FibreThomTower.lift_comp]
    change comp (comp (recast (flatten (stage F₀ l) c m)) (recast (flatten _ c m).symm)) _ = _
    rw [castBack]; rfl
  rw [referenceWrite O r]
  refine trJoin (trComp (sourceTrack J j u m hp op) L w) ?_
  change Track (comp L (comp (E (point j u)) (comp (regroup F₀ l c m) w))) _
  rw [hw]
  exact trackRight h v

lemma frontCentre (hq : Spherical q l) (oq : Orientation q l)
    {H : (chart j u).Homotopy (.const _ (point j u))}
    (J₀ : Frame (codomain q k (pos j b+m)) u (point j u) H) :
    Track (comp (plainThree q k (pos j b) m (point j u))
      (Chart.back J₀ (Front.targetRead J j u m) (Chart.mid j))) (ident _) := by
  let : LocallyCompactSpace (disk.{u} j) :=
    inferInstanceAs (LocallyCompactSpace (ULift.{u} (Disk j)))
  let c := pos j b
  let x := point j u
  let B := Chart.back J₀ (Front.targetRead J j u m) (Chart.mid j)
  let V := extract (Front.targetRead J j u m)
  let A := plainThree q k c m x
  let E := plain q k (c+m) x
  let L := sample J₀.write.finish (Chart.mid j)
  have hL := Guided.leg (plainGuided hq oq k (c+m)) (Mobile.stage (Mobile.stage
    (coneMobile q hq.1) k) _) O H.symm (Chart.mid j) J₀.write
  have h : Track (comp L E) E := moveLoop hq oq hL
  have hB : Track (comp B A) (ident _) :=
    trJoin (trComp h V (regroup (F q x) k c m)) (targetTrack J j u m hq oq)
  let v := comp (recast (flatten (stage (F q x) k) c m).symm) (plainRead q k (c+m) x)
  have e : comp A v = ident _ := by
    change comp E (comp (comp (recast (flatten (stage (F q x) k) c m))
      (recast (flatten _ c m).symm)) (plainRead q k (c+m) x)) = _
    rw [castBack]
    exact (plainInverse q k (c+m) x).2
  apply trackCancel A v e
  exact trackLeft hB A
end

section
open ThomIncidence.Skeleton ThomIncidence.DiskCollar
variable {t : CellAt X j} (K : ChartModel q t)

lemma radialCore (hq : Spherical q l) (oq : Orientation q l) :
    ∃ v : Maps (F q (point j t)) (F q (point j t)), Track v (ident _) ∧
      ∀ z, Rear.writeCone K (Chart.mid j) z =
        (fibreChange q (point j t)).down (v.map z) := by
  obtain ⟨v,hv,e⟩ := K.radial (Chart.mid j)
  refine ⟨ptMap v.map,fixedPath hq oq hv,?_⟩
  refine DiskModel.gen (atPoint q (point j t)) ?_ ?_ ?_
  · rfl
  · intro x; rfl
  · intro d y
    exact congrArg (fun z => radius q (d,z)) (e y).symm

lemma radialPair (O : Operations.{u}) (k c : ℕ) (v : Word c) (d : Word k)
    (z : (F q (point j t)).total) :
    (Rear.radialSlot K O k c (Chart.mid j)
      (atWord _ (k+c) (Front.join k d c v) z)).val =
      words (fibreCone q) v d (Rear.writeCone K (Chart.mid j) z) := by
  let e := flatten (fibreCone q) k c
  change castTotal e.symm (Rear.writeStage K O _ _ _) = _
  rw [Rear.writeStageWord,← Front.flattenWord]
  exact eq_of_heq ((Rear.castHEq _ _).trans (Rear.castHEq _ _))

lemma writerWord (O : Operations.{u}) (k c m : ℕ) (w : Word m)
    (z : (stage (F q (point j t)) (k+c)).total) :
    ((Rear.writer K O k c m).put (Chart.mid j) (atWord _ m w z)).val =
      castTotal (flatten (bare q k) c m) (atWord (codomain q k c) m w
        (Rear.radialSlot K O k c (Chart.mid j) z).val) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    refine (Rear.writerLat K O k c m _ w.1 _).trans ?_
    exact (congrArg (fun y => (codomain q k (c+m)).latitude (w.1,y)) (ih w.2)).trans
      (lat (flatten (bare q k) c m) w.1 _).symm

lemma rearMap (O : Operations.{u}) (k c m : ℕ)
    (f : Maps (F q (point j t)) (F q (point j t)))
    (he : ∀ z, Rear.writeCone K (Chart.mid j) z =
        (fibreChange q (point j t)).down (f.map z)) :
    comp (push (Rear.writer K O k c m)) (regroupLeft (F q (point j t)) k c m) =
      comp (plainThree q k c m (point j t)) (triple O k c m f) := by
  apply siteExt
  intro z
  obtain ⟨w,z,rfl⟩ := BareFace.word_cases _ m z
  obtain ⟨v,z,rfl⟩ := BareFace.word_cases _ c z
  obtain ⟨d,z,rfl⟩ := BareFace.word_cases _ k z
  change ((Rear.writer K O k c m).put (Chart.mid j)
    ((regroupLeft _ k c m).map (atWord _ m w (words _ v d z)))).val =
      ((plainThree _ _ _ _ _).map ((O.liftMap (O.liftMap (O.liftMap f k) c) m).map _)).val.2
  rw [regroupLeftWord O,writerWord,radialPair,he,plainValue,liftWord,liftWord,liftWord]
  unfold trg
  rw [point_word,point_word,point_word]; rfl

lemma rearCentre (O : Operations.{u}) (k c m : ℕ) (hq : Spherical q l) (oq : Orientation q l)
    {H : (chart j t).Homotopy (.const _ (point j t))}
    (J : Frame (codomain q k (c+m)) t (point j t) H) :
    Track (comp (Chart.transition J (Rear.writer K O k c m) (Chart.mid j))
      (regroupLeft (F q (point j t)) k c m))
      (plainThree q k c m (point j t)) := by
  let : LocallyCompactSpace (disk.{u} j) :=
    inferInstanceAs (LocallyCompactSpace (ULift.{u} (Disk j)))
  let L := sample J.read.finish (Chart.mid j)
  have hL := Guided.leg (plainGuided hq oq k (c+m)) (Mobile.stage (Mobile.stage
    (coneMobile q hq.1) k) _) O H (Chart.mid j) J.read
  have h := moveLoop hq oq hL
  obtain ⟨f,hf,ef⟩ := radialCore K hq oq
  change Track (comp L (comp (push (Rear.writer K O k c m))
    (regroupLeft (F q (point j t)) k c m))) _
  rw [rearMap K O k c m f ef]
  exact trJoin (trackLeft (tripleFixed O k c m hf)
    (comp L (plainThree q k c m (point j t)))) (trackRight h (regroup _ k c m))
end

section
variable [ConnectedSpace X] [Finite (Σ j, Cell X j)]
  {a : classes (bare p l) (n+k+l)} {G : Geometric p q k l n a}
  (hp : Spherical p k) (hq : Spherical q l) (op : Orientation p k) (oq : Orientation q l)
  {r i : ℤ} (R : RectangleModel G r i)
  (hr : 0 ≤ r) (hs : r ≤ n) (m : ℕ)
  {u : CellAt X r.toNat} {t : CellAt X ((n:ℤ)-r).toNat}

include hp hq op oq hr hs in
lemma middle (Z : Label G u t) :
    Agrees (plain q k (i.toNat+m)) G.O (between R u t m Z) := by
  apply middlePlain G r i hp hq op oq hr hs R m u t Z
  intro z
  let T := G.model.transport.run ((-i).toNat+m) (i.toNat+m)
  let y := writeAt (R.front m u) Z.val.2.1 z
  let w : Rectangle.Input G.model.d₂ (codomain q k (i.toNat+m)) :=
    ⟨(Z.val.1,y.val),y.property.symm.trans Z.property.1.symm⟩
  exact ⟨Rectangle.graphOne (K := G.model.K) w,Rectangle.returnMap T w,
    (relay i m Z y).property,rfl,rfl,rfl⟩

include hp hq op oq hr hs in
lemma relayTrack (Z : Label G u t)
    {γ : Path (point _ u) (point _ t)}
    {c : Square (atPoint q (point _ u)) (atPoint q (point _ t))}
    (hc : Along q γ c) :
    Track (comp (between R u t m Z) (plainThree q k i.toNat m (point _ u)))
      (comp (Rear.atCentre R hq t m) (RectangleRank.output G.O k i m (ptMap c.map))) := by
  have h := middle hp hq op oq R hr hs m Z γ c hc
  have e := trackRight h (regroup (F q (point _ u)) k i.toNat m)
  let v := ptMap c.map
  let B := plain q k (i.toNat+m) (point _ t)
  have q₁ : Track (comp (between R u t m Z) (plainThree q k i.toNat m (point _ u)))
      (comp B (comp (G.O.liftMap (G.O.liftMap v k) (i.toNat+m))
        (regroup (F q (point _ u)) k i.toNat m))) := e
  rw [← flattenComp] at q₁
  unfold RectangleRank.output
  rw [changeOut]
  exact trJoin q₁ (trackRev (trackRight
    (rearCentre (ThomIncidence.Skeleton.chartModel q t hq.1).some G.O k i.toNat m
      hq oq (R.rear m t)) (triple G.O k i.toNat m v)))
end

section
open Representative
variable [Finite (Σ j, Cell X j)] {a₀ : classes (bare p l) (n+k+l)}
  (G : Geometric p q k l n a₀)
  (hp : Spherical p k) (hq : Spherical q l) (op : Orientation p k) (oq : Orientation q l)

include op oq in
/-- The strict disk representative with its parameter block brought to the outside.
The chart corrections at its ends are absorbed by transport at the centre. -/
lemma getFront {r i b : ℤ} {j : ℕ} (er : r = ↑j) (ei : i = ↑j-b) (u : CellAt X j)
    (M : CellPages.Coordinates (mapsAt G.O p q k l b)) (m : ℕ)
    (z : diskCo G.O p q k l b j u)
    {s : strict p q k l r i m}
    (he : Encodes p q k l G.O r i m s
      ((G.model.localIso r i).iso.symm (G.model.sec.e r i
        ((reindexE G.S.C er ei).symm (((G.model.disks b).product j).symm (Pi.single u z))))))
    {x y : X} (hxy : y = x) {δ : Path x (point j u)}
    {a : Square (atPoint p x) (atPoint p (point j u))} (ha : Along p δ a)
    (v : Maps (sphere k) (F p x))
    (ref : Reference p k l ((-i).toNat+m) y) (hv : HEq ref.fromSphere v)
    {H : (chart j u).Homotopy (.const _ y)}
    {K : (chart j u).Homotopy (.const _ (point j u))}
    (J₁ : Frame (domain p l ((-i).toNat+m)) u y H)
    (J₂ : Frame (codomain q k (i.toNat+m)) u (point j u) K)
    (f : Maps (stage (normal k l ((-i).toNat+m)) j) (localTarget q k i m u))
    (hf : ∀ A d, f.map ((DiskModel.sphere _ j).pair (A,d)) =
      readAt J₂ (applySlot er s (writeAt J₁ A (ref.write.map d)))) :
    ∃ g : Maps (stage (three (F p (point j u)) l (-i).toNat m) j)
        (three (F q (point j u)) k i.toNat m),
      presents G.O g (m+(i.toNat-(-b).toNat))
        (((-1:ℤ)^(j*((-i).toNat+m))) • ((sectionDisks G b M hp.1 hq.1).diskAction j u).shift z) ∧
      Track f (comp (plainThree q k i.toNat m (point j u))
        (comp g (G.O.liftMap (RectangleRank.input G.O l i m (comp (ptMap a.map) v)) j))) := by
  subst r i y
  obtain rfl := eq_of_heq hv
  let J := sectionDisks G b M hp.1 hq.1
  let w := ((G.model.disks b).product j).symm (Pi.single u z)
  obtain ⟨g,hg,f₀,h₀,hrep⟩ := Front.encoded j u m G hp hq M (x := w) (s := s) he
  have hw : (G.model.disks b).product j w u = z := by
    unfold w
    rw [AddEquiv.apply_symm_apply,Pi.single_eq_same]
  rw [hw] at hrep
  refine ⟨f₀,Front.reordered G.P G.L hrep,?_⟩
  have hu := inputCentre J j u m hp op J₁ ref ha
  have h := Chart.compareWith rfl s G.O J₁ J₂ (Front.sourceWrite J j u m)
    (Front.targetRead J j u m) f₀
    (fun A d => (h₀ A d).trans (Front.strictPair J j u m (s := s) hg A d))
    f ref.write hf _ hu
  have hc := frontCentre J j u m hq oq J₂
  exact trJoin (trackRev (trackRight hc f)) (trackRev (trackLeft h _))
end

section
open Representative
variable [ConnectedSpace X] [Finite (Σ j, Cell X j)] {a₀ : classes (bare p l) (n+k+l)}
  {G : Geometric p q k l n a₀} {r i : ℤ}
  {hp : Spherical p k} {hq : Spherical q l} {op : Orientation p k}
  (oq : Orientation q l) (H : Rows G hp hq op (r-i)) (R : RectangleModel G r i)
  (hr : 0 ≤ r) (hs : r ≤ n) (hm : matched H R) (m : ℕ)
  (u : CellAt X r.toNat) (z : diskCo G.O p q k l (r-i) r.toNat u)
  (t : CellAt X ((n:ℤ)-r).toNat)

def rankValue
    (a : Square (atPoint p H.C.base) (atPoint p (point _ u)))
    (c : Square (atPoint q (point _ u)) (atPoint q (point _ t)))
    (w : mapsAt G.O p q k l (r-i) (point _ u)) : thomAt G.O q l (r-i) (point _ t) :=
  let b := r-i
  H.rank (F q (point _ t))
    (post G.O _ (G.O.liftMap (ptMap c.map) (k+(-b).toNat))
      (G.P.pre _ (G.O.liftMap (ptMap a.map) (l+b.toNat)) w))

omit [ConnectedSpace X] [Finite (Σ j, Cell X j)] in
lemma rankScalar
    (a : Square (atPoint p H.C.base) (atPoint p (point _ u)))
    (c : Square (atPoint q (point _ u)) (atPoint q (point _ t)))
    (w : mapsAt G.O p q k l (r-i) (point _ u)) (s : ℤ) :
    rankValue H u t a c (s • w) = s • rankValue H u t a c w := by
  let b := r-i
  let D := stage (F p H.C.base) (l+b.toNat)
  let E := stage (F q (point _ u)) (k+(-b).toNat)
  let f : mapsAt G.O p q k l b (point _ u) →+ ab G.O D E :=
    G.P.pre E (G.O.liftMap (ptMap a.map) (l+b.toNat))
  let g : ab G.O D E →+ ab G.O D (stage (F q (point _ t)) (k+(-b).toNat)) :=
    post G.O D (G.O.liftMap (ptMap c.map) (k+(-b).toNat))
  change H.rank _ (g (f (s • w))) = s • H.rank _ (g (f w))
  rw [map_zsmul,map_zsmul,map_zsmul]

include hm oq hr hs in
lemma getEntry (s : strict p q k l r i m)
    (he : Encodes p q k l G.O r i m s
      ((G.model.localIso r i).iso.symm (G.model.sec.e r i
        ((Entries.column G r i hr).symm (Pi.single u z)))))
    (Z : Label G u t)
    (f : Maps (stage (normal k l ((-i).toNat+m)) r.toNat) (localTarget q k i m u))
    (hf : ∀ A d, f.map ((DiskModel.sphere _ r.toNat).pair (A,d)) =
      evaluateAt R u hr s A d)
    {δ : Path H.C.base (point _ u)} {γ : Path (point _ u) (point _ t)}
    {a : Square (atPoint p H.C.base) (atPoint p (point _ u))}
    {c : Square (atPoint q (point _ u)) (atPoint q (point _ t))}
    (ha : Along p δ a) (hc : Along q γ c) :
    ∃ g : Maps (stage (normal k l ((-i).toNat+m)) r.toNat)
        (stage (stage (F q (point _ t)) (k+i.toNat)) m),
      presents G.O g (Rear.rankHeight k l m r i)
        (((-1:ℤ)^(r.toNat*((-i).toNat+m))) • rankValue H u t a c (localValue H u z)) ∧
      Track (comp (between R u t m Z) f) (comp (Rear.atCentre R hq t m) g) := by
  obtain ⟨eb,_,v,hv,rank⟩ := hm
  have h₀ : HEq (R.ref m).fromSphere v := by rw [R.same]; exact hv
  have er : r = ↑r.toNat := by omega
  have ei : i = ↑r.toNat-(r-i) := by omega
  obtain ⟨f₀,hf₀,tr⟩ := getFront G hp hq op oq er ei u H.M m z (s := s) he eb ha v
    (R.ref m) h₀ (R.input m u) (R.front m u) f hf
  let b := r-i
  let sgn := (-1:ℤ)^(r.toNat*((-i).toNat+m))
  let g := RectangleRank.entry G.O k l r.toNat m i (comp (ptMap a.map) v) (ptMap c.map) f₀
  refine ⟨g,?_,?_⟩
  · rw [← rankScalar]
    have e := RectangleRank.reference G.O G.P k l r.toNat m b i ei v
      (ptMap a.map) (ptMap c.map) f₀ (sgn • localValue H u z) hf₀
    exact rank (D := F q (point _ t)) e
  · have ht := relayTrack hp hq op oq R hr hs m Z hc
    exact trJoin (trackLeft tr (between R u t m Z)) (trackRight ht
      (comp f₀ (G.O.liftMap (RectangleRank.input G.O l i m (comp (ptMap a.map) v)) r.toNat)))
end

lemma renamedTrack {f g : Maps A B} (h : Track f g) (a : A = D) (b : B = E) :
    Track (renameMap a b f) (renameMap a b g) := by
  subst D E
  exact h

lemma postSuspended {C : Sectioned pt.{u}} {d m : ℕ} {f g : Maps A B}
    (o : Maps (stage B d) (stage D m)) (h : stage A d = stage C m) (tr : Track f g) :
    (show ab O C D from cls (D := C) (E := D) m
      (renameMap h rfl (comp o (O.liftMap f d)))) =
    cls (D := C) (E := D) m (renameMap h rfl (comp o (O.liftMap g d))) :=
  Quot.sound (Move.track (renamedTrack (trackLeft (upTrack O tr d) o) h rfl))

lemma cellScalar {a : classes (bare p l) (n+k+l)}
    {G : Geometric p q k l n a} {r i : ℤ} (hs : r ≤ n)
    (t : CellAt X ((n:ℤ)-r).toNat) (z : diskCh G.O q l (r-i) _ t) (s : ℤ) :
    cellClass (G := G) (i := i) hs t (s • z) = s • cellClass (G := G) (i := i) hs t z := by
  unfold cellClass
  rw [Pi.single_zsmul,map_zsmul,map_zsmul]

lemma cancelSign {Y : Type u} [AddCommGroup Y] (e : ℕ) (z : Y) :
    ((-1:ℤ)^e) • ((-1:ℤ)^e) • z = z := by
  rw [← mul_smul,← mul_pow]
  simp

/-- Both coordinate permutations have signs determined by the dimensions and
suspension height alone. The chosen path lifts may depend on the cells. -/
theorem comparedDisks : diskComparison.{u} := by
  intro X U V cw conn fin p q k l n a₀ src hp hq op oq G r i hr hs H R hm
  refine ⟨0,?_⟩
  intro m _
  let e₁ := r.toNat*((-i).toNat+m)
  let e₂ := ((n:ℤ)-r).toNat*(k+i.toNat+m)
  let α : ℤˣ := (-1)^e₁
  let β : ℤˣ := (-1)^e₂
  have ha₁ : (α:ℤ) = (-1)^e₁ := by simp [α]
  have hb₁ : (β:ℤ) = (-1)^e₂ := by simp [β]
  refine ⟨β*α,?_⟩
  intro u v x s hu he t Z f hf o ho
  let δ := (paths H.C.base (point _ u)).somePath
  let γ := (paths (point _ u) (point _ t)).somePath
  obtain ⟨a,ha⟩ := alongExists p hp.1 δ
  obtain ⟨c,hc⟩ := alongExists q hq.1 γ
  obtain ⟨g,hg,tr⟩ := getEntry oq H R hr hs hm m u v t s he Z f hf ha hc
  obtain ⟨z,hz,ez⟩ := Rear.realizeFrame R hq t m hr hs g _ hg o ho
  refine ⟨((-1:ℤ)^e₁) • z,⟨δ,γ,a,c,ha,hc,?_⟩,?_⟩
  · rw [map_zsmul,hz,cancelSign]
    rfl
  · rw [cellScalar,ez,Units.val_mul,ha₁,hb₁,mul_smul,cancelSign,cancelSign]
    exact postSuspended o _ tr

end Centre

theorem rectangleRows : strong.{u} := strongOfDisks Centre.comparedDisks

end Coefficient

theorem rectangleCoefficient : CoefficientSpec.calculation.{u} :=
  Coefficient.toSpec Coefficient.rectangleRows

end IndexGeometry.TOP08.CollapseCap
