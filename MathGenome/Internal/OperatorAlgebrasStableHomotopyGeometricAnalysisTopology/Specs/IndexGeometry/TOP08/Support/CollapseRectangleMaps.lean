import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.CollapseCapEvaluation
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.FibreSectionCoordinates
noncomputable section
namespace IndexGeometry.TOP08.CollapseCap
open TOP05.Couples P202.Cellular ThomFamily FibreEvaluationSpec SectionModel
open CollapseDualitySpec CollapseOrientationSpec CollapseComparison
open CategoryTheory CellPages.SectionIncidence
universe u
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {X U V : TopCat.{u}} {p : C(U,X)} {q : C(V,X)} {k l n : ℕ}

namespace RectangleSpec
open CellPages FibreStableCone JointGeometry.Spectra.Specs JointTopology.CellComparison
open scoped Classical unitInterval
variable [CWStructure X] {a : classes (bare p l) (n+k+l)}
  (G : Geometric p q k l n a) (r i : ℤ)
abbrev projectedTarget (q : C(V,X)) (k n : ℕ) (r i : ℤ) :=
  atPt (layerSpace (codomain q k i.toNat) n r)

def projectOutput :
    (translate G.T.couple n).E r i ≃+
      SectionDegree.ab G.O (sphere (n+k+l+(-i).toNat)) (projectedTarget q k n r i) :=
  (G.model.th.e (r-n) (i-n)).trans ((G.model.out r i).shift.middle.trans
    (AddEquiv.ofBijective (post G.O (sphere (n+k+l+(-i).toNat)) (G.model.out r i).project)
      (G.model.out r i).detects))

/-- Finite data for a section layer and the lifted collapse at the
same suspension height. The output is computed by the transport formula
on the product rectangle before projection to the stable group. -/
structure Evaluation (x : G.S.C.E r i) where
  m : ℕ
  sectionMap : strict p q k l r i m
  represents : Encodes p q k l G.O r i m sectionMap
    ((G.model.localIso r i).iso.symm (G.model.sec.e r i x))
  collapseMap : Maps (stage (sphere (n+k+l)) ((-i).toNat+m))
    (reducedStage (liftSource p l n) ((-i).toNat+m))
  supported : G.model.lift.b = cls (D := sphere (n+k+l))
    (E := FilteredPairing.R (liftSource p l n)) ((-i).toNat+m) collapseMap
  layerMap : BasedMap
    (rebase (CollapseComparison.inclusion X n) (domain p l ((-i).toNat+m))).reduced
    (layerSpace (codomain q k (i.toNat+m)) n r)
  rectangle : (G.model.transport.run ((-i).toNat+m) (i.toNat+m)).formula n r sectionMap layerMap
  output : Maps (reducedStage (liftSource p l n) ((-i).toNat+m))
    (stage (projectedTarget q k n r i) m)
  value : ∀ z, output.map (G.model.lift.reduction.e ((-i).toNat+m)
      ((stage (liftSource p l n) ((-i).toNat+m)).collapse z)) =
    (G.model.out r i).reduction m
      (layerMap ((rebase (CollapseComparison.inclusion X n)
        (domain p l ((-i).toNat+m))).collapse (changedInput (CollapseComparison.inclusion X n)
          (source p l unitParam) ((-i).toNat+m) z)))

def Evaluation.result {G : Geometric p q k l n a} {r i : ℤ} {x : G.S.C.E r i}
    (E : Evaluation G r i x) :
    SectionDegree.ab G.O (sphere (n+k+l+(-i).toNat)) (projectedTarget q k n r i) :=
  cls (D := sphere (n+k+l+(-i).toNat)) (E := projectedTarget q k n r i) E.m
    (renameMap (liftSphere (n+k+l) (-i).toNat E.m) rfl (comp E.output E.collapseMap))

def column (hr : 0 ≤ r) :=
  (reindexE G.S.C (show r = ↑r.toNat by omega) (show i = ↑r.toNat-(r-i) by omega)).trans
    ((G.model.disks (r-i)).product r.toNat)


variable {j d : ℕ}
def concentrated {r : ℤ} (u : CellAt X j) {D E : Sectioned X} (s : PartialMap D E r) :=
  ∀ z, D.proj z.val ∉ openCell X j u.val →
    (s.map z).val = E.sec (D.proj z.val)


def late : Prop :=
  ∀ {X U V : TopCat.{u}} [CWStructure X] [Finite (Σ j, Cell X j)]
    {p : C(U,X)} {q : C(V,X)} {k l n : ℕ}
    {a : classes (bare p l) (n+k+l)} (G : Geometric p q k l n a)
    (r i : ℤ) (hr : 0 ≤ r)
    (u : CellAt X r.toNat) (v : diskCo G.O p q k l (r-i) r.toNat u),
    let x := (column G r i hr).symm (Pi.single u v)
    ∃ N, ∀ m : ℕ, N ≤ m → ∃ E : Evaluation G r i x, E.m = m ∧ concentrated u E.sectionMap ∧
      G.M.g r i x = G.model.sign r i • (projectOutput G r i).symm E.result

abbrev Label (u : CellAt X j) (t : CellAt X d) :=
  TopCat.of {z : sk X n × disk j × disk d //
    G.model.d₂ z.1 = chart j u z.2.1 ∧ G.model.d₁ z.1 = chart d t z.2.2}

abbrev S (n k l : ℕ) (i : ℤ) (m : ℕ) :=
  stage (sphere.{u} (n+k+l+(-i).toNat)) m
abbrev M (m : ℕ) (u : CellAt X j) (t : CellAt X d) :=
  atPt (parameterSmash (TOP05.Spaces.plus (Label G u t)) (pointed (S n k l i m)))

/-- A lift of a specified homotopy on a sectioned space, starting at identity. -/
structure Leg {Y : TopCat.{u}} (D : Sectioned X) {f g : C(Y,X)} (K : f.Homotopy g) where
  run : C(I × (rebase f D).total,D.total)
  start : ∀ z, run (0,z) = z.val.2
  along : ∀ t z, D.proj (run (t,z)) = K (t,z.val.1)
  axis : ∀ t y, run (t,(rebase f D).sec y) = D.sec (K (t,y))

def Leg.finish {Y : TopCat.{u}} {D : Sectioned X} {f g : C(Y,X)} {K : f.Homotopy g}
    (A : Leg D K) : Maps (rebase f D) (rebase g D) where
  map := ⟨fun z => ⟨(z.val.1,A.run (1,z)),(K.apply_one _).symm.trans (A.along 1 z).symm⟩,
    (continuous_subtype_val.fst.prodMk (A.run.continuous.comp
      (continuous_const.prodMk continuous_id))).subtype_mk _⟩
  «over» _ := rfl
  based x := Subtype.ext (Prod.ext rfl ((A.axis 1 x).trans (congrArg D.sec (K.apply_one x))))
  vanishes _ h := h.elim

structure Frame (D : Sectioned X) (u : CellAt X j) (x : X)
    (K : (chart j u).Homotopy (.const _ x)) where
  read : Leg D K
  write : Leg D K.symm
  undo : Track (comp write.finish read.finish) (ident _)
  redo : Track (comp read.finish write.finish) (ident _)

abbrev site (D : Sectioned X) (x : X) := rebase (show C(pt.{u},X) from .const _ x) D
abbrev normal (k l c : ℕ) := stage (stage (sphere.{u} k) l) c

/-- The fixed identification is suspended using the actual unit inclusion. -/
structure Reference (p : C(U,X)) (k l c : ℕ) (x : X) where
  toSphere : Maps (F p x) (sphere k)
  fromSphere : Maps (sphere k) (F p x)
  left : Track (comp fromSphere toSphere) (ident _)
  right : Track (comp toSphere fromSphere) (ident _)
  read : Maps (site (domain p l c) x) (normal k l c)
  write : Maps (normal k l c) (site (domain p l c) x)
  undo : Track (comp write read) (ident _)
  redo : Track (comp read write) (ident _)
  unit : ∀ (w : Word c) (v : Word l) (z : (sphere k).total),
    ∃ y : (fibreCone p).total,
      (write.map (atWord (stage (sphere k) l) c w (atWord (sphere k) l v z))).val.2 =
        atWord (source p l unitParam) c w (atWord (tensor (fibreCone p) unitParam) l v
          (pair _ unitParam (.inl .unit,y))) ∧
      (fibreCone p).proj y = x ∧
      (∀ t a, fromSphere.map z = coneCylinder (plusMap (atPoint p x)) (t,.inl a) →
        y = radius p (t,a.val)) ∧
      (fromSphere.map z = coneInclusion (plusMap (atPoint p x)) (.inl .unit) →
        y = centre p x) ∧
      (fromSphere.map z = (F p x).sec .unit → y = (fibreCone p).sec x)

open DiskCoordinates (Charts)
def radial (C : Charts.{u}) (u : CellAt X j) :
    (chart j u).Homotopy (.const _ (point j u)) where
  toFun z := chart j u (C.contraction j z)
  continuous_toFun := (chart j u).continuous.comp (C.contraction j).continuous
  map_zero_left y := by rw [(C.contraction j).apply_zero]; rfl
  map_one_left y := by rw [(C.contraction j).apply_one]; rfl

def constantPath {x y : X} (γ : Path x y) (j : ℕ) :
    (ContinuousMap.const (disk.{u} j) x).Homotopy (.const _ y) where
  toFun z := γ z.1
  continuous_toFun := γ.continuous.comp continuous_fst
  map_zero_left _ := γ.source
  map_one_left _ := γ.target

structure RectangleModel (G : Geometric p q k l n a) (r i : ℤ) where
  base : X
  charts : Charts.{u}
  path : ∀ u : CellAt X r.toNat, Path (point r.toNat u) base
  ref : ∀ m, Reference p k l ((-i).toNat+m) base
  same : ∀ m, (ref m).fromSphere = (ref 0).fromSphere
  input : ∀ m u, Frame (domain p l ((-i).toNat+m)) u base
    ((radial charts u).trans (constantPath (path u) _))
  front : ∀ m (u : CellAt X r.toNat), Frame (codomain q k (i.toNat+m)) u
    (point _ u) (radial charts u)
  rear : ∀ m (t : CellAt X ((n:ℤ)-r).toNat), Frame (codomain q k (i.toNat+m)) t
    (point _ t) (radial charts t)
  pack : ∀ m, disk r.toNat → disk ((n:ℤ)-r).toNat →
    (normal k l ((-i).toNat+m)).total → (S n k l i m).total
  order : ∀ m A B z, HEq (pack m A B z)
    (atWord (stage (normal k l ((-i).toNat+m)) r.toNat) _ (charts.word _ B)
      (atWord (normal k l ((-i).toNat+m)) _ (charts.word _ A) z))

variable {G r i} {m : ℕ} {D : Sectioned X} {x : X}
  {u : CellAt X j} {K : (chart j u).Homotopy (.const _ x)}
def Frame.get (F : Frame D u x K) (A : disk j) (z : D.total)
    (h : chart j u A = D.proj z) : (site D x).total :=
  let v := F.read.finish.map ⟨(A,z),h⟩
  ⟨(.unit,v.val.2),v.property⟩

def Frame.put (F : Frame D u x K) (A : disk j) (z : (site D x).total) : D.total :=
  (F.write.finish.map ⟨(A,z.val.2),z.property⟩).val.2

variable (R : RectangleModel G r i) (u : CellAt X r.toNat) (t : CellAt X ((n:ℤ)-r).toNat)

abbrev LSource (p : C(U,X)) (l n : ℕ) (i : ℤ) (m : ℕ) :=
  reducedStage (liftSource p l n) ((-i).toNat+m)

def tag (z : Label G u t) (y : (S n k l i m).total) : (M G i m u t).total :=
  smashPair _ _ (.inl z) y

def incoming (f : Maps (LSource p l n i m) (M G i m u t)) : Prop :=
  ∀ z : (stage (liftSource p l n) ((-i).toNat+m)).total,
    let a := changedInput (CollapseComparison.inclusion X n) (source p l unitParam) ((-i).toNat+m) z
    let y := (G.model.transport.run ((-i).toNat+m) (i.toNat+m)).forward (1,a)
    let b := G.model.lift.reduction.e ((-i).toNat+m)
      ((stage (liftSource p l n) ((-i).toNat+m)).collapse z)
    (¬ (G.model.d₂ a.val.1 ∈ openCell X r.toNat u.val ∧
        G.model.d₁ a.val.1 ∈ openCell X ((n:ℤ)-r).toNat t.val) →
      f.map b = (M G i m u t).sec .unit) ∧
    ∀ Z : Label G u t, Z.val.1 = a.val.1 →
      ∃ h, f.map b = tag u t Z (R.pack m Z.val.2.1 Z.val.2.2
        ((R.ref m).read.map ((R.input m u).get Z.val.2.1 y h)))

def outgoing (s : strict p q k l r i m)
    (g : Maps (M G i m u t) (stage (projectedTarget q k n r i) m)) : Prop :=
  ∀ (Z : Label G u t) A B z,
    let T := G.model.transport.run ((-i).toNat+m) (i.toNat+m)
    let E := codomain q k (i.toNat+m)
    let y := (R.input m u).put A ((R.ref m).write.map z)
    ∃ (v : (restrict (domain p l ((-i).toNat+m)) (skeleton X r)).total)
      (e : chart _ u A = E.proj (s.map v).val)
      (w : Graph (Y := TopCat.of (I × sk X n)) G.model.K.toContinuousMap E.proj)
      (b : (rebase (CollapseComparison.inclusion X n) E).total)
      (h : chart _ t Z.val.2.2 = E.proj (T.out (1,b)))
      (o : upper E n r),
      v.val = y ∧
      w.val = ((1,Z.val.1),(R.front m u).put Z.val.2.1
        ((R.front m u).get A (s.map v).val e)) ∧
      b.val = (Z.val.1,T.back w) ∧
      o.val = (R.rear m t).put B ((R.rear m t).get Z.val.2.2 (T.out (1,b)) h) ∧
      g.map (tag u t Z (R.pack m A B z)) =
        (G.model.out r i).reduction m (insertLayer E n r o)

def Factors (R : RectangleModel G r i) : Prop :=
  ∃ N : ℕ, ∀ (m : ℕ), N ≤ m →
    ∀ (u : CellAt X r.toNat) (t : CellAt X ((n:ℤ)-r).toNat),
    CompactSpace (Label G u t) ∧ T2Space (Label G u t) ∧
    ∃ f : Maps (LSource p l n i m) (M G i m u t), incoming R u t f ∧
    ∀ s : strict p q k l r i m, concentrated u s →
    ∃ g : Maps (M G i m u t) (stage (projectedTarget q k n r i) m), outgoing R u t s g ∧
    ∀ (x : G.S.C.E r i) (E : Evaluation G r i x) (hm : E.m = m),
      (hm ▸ E.sectionMap) = s →
      ∀ h : Maps (LSource p l n i E.m) (stage (projectedTarget q k n r i) E.m),
      (∀ z,
        let b := G.model.lift.reduction.e ((-i).toNat+E.m)
          ((stage (liftSource p l n) ((-i).toNat+E.m)).collapse z)
        h.map b = if G.model.d₁ ((stage (liftSource p l n) ((-i).toNat+E.m)).proj z)
              ∈ openCell X ((n:ℤ)-r).toNat t.val then E.output.map b else
                (stage (projectedTarget q k n r i) E.m).sec .unit) →
      Track (renameMap (liftSphere (n+k+l) (-i).toNat E.m) rfl (comp h E.collapseMap))
        (renameMap (liftSphere (n+k+l) (-i).toNat E.m) rfl
          (comp (show Maps (LSource p l n i E.m) (stage (projectedTarget q k n r i) E.m)
            from hm.symm ▸ comp g f) E.collapseMap))

def existence : Prop :=
  ∀ {X U V : TopCat.{u}} [CWStructure X] [ConnectedSpace X] [Finite (Σ j, Cell X j)]
    {p : C(U,X)} {q : C(V,X)} {k l n : ℕ} {a : classes (bare p l) (n+k+l)},
    Spherical p k → Spherical q l → Orientation p k → Orientation q l →
    ∀ (G : Geometric p q k l n a) (r i : ℤ), 0 ≤ r → r ≤ n →
    ∀ base : X,
    (∃ R : RectangleModel G r i, R.base = base ∧ Factors R) ∧
    ∀ (v : Maps (sphere k) (F p base)) (w : Maps (F p base) (sphere k)),
      Track (comp v w) (ident _) → Track (comp w v) (ident _) →
      ∃ R : RectangleModel G r i, R.base = base ∧ HEq (R.ref 0).fromSphere v ∧ Factors R

end RectangleSpec
end IndexGeometry.TOP08.CollapseCap
