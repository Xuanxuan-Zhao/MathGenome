import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.FibreSectionProduct

noncomputable section
open CategoryTheory P202.Cellular JointTopology.CellComparison
open KTheoryFoundations.EquivariantPrismChainsSpec
open JointGeometry.Spectra.Specs
open scoped Classical unitInterval
namespace IndexGeometry.TOP08.CellPages.SectionIncidence
open ThomFamily FibreEvaluationSpec SectionModel SectionDegree Relative
universe u
set_option maxHeartbeats 1800000
namespace DiskCoordinates
variable {X U V Y : TopCat.{u}} {O : Operations.{u}} {P : Precomposition O}
  {L : Cancellation O}

structure Charts where
  contraction : ∀ n, (ContinuousMap.id (disk.{u} n)).Homotopy (.const _ (ULift.up (LocalSpec.centre n)))
  split : ∀ n, disk.{u} (n+1) ≃ₜ disk.{u} n × I
  boundary : ∀ n x, x ∈ rim (n+1) ↔
    (split n x).1 ∈ rim n ∨ (split n x).2 = 0 ∨ (split n x).2 = 1
  inner : ∀ {n}, disk.{u} n → disk.{u} n
  outer : ∀ {n}, I → rim.{u} n → disk.{u} n
  inner_eq : ∀ {n} (x : disk.{u} n), (inner x).down.val = (1/2 : ℝ) • x.down.val
  outer_eq : ∀ {n} t (x : rim.{u} n), (outer t x).down.val =
    ((1+(t:ℝ))/2) • x.val.down.val

def Charts.word (C : Charts.{u}) : ∀ n, disk.{u} n → Word n
  | 0, _ => ()
  | n+1, x => ((C.split n x).2,C.word n (C.split n x).1)

def Lifted (p : C(U,X)) {f g : C(Y,X)} (K : f.Homotopy g)
    (a : Maps (fibreCone (cp p f)) (fibreCone (cp p g))) : Prop :=
  ∃ s : Square (cp p f) (cp p g), s.base = .id _ ∧
    (∃ H : C(I × pullTotal p f,U), (∀ z, H (0,z) = z.val.2) ∧
      (∀ t z, p (H (t,z)) = K (t,z.val.1)) ∧ ∀ z, H (1,z) = (s.total z).val.2) ∧
    (∀ y, a.map (centre (cp p f) y) = centre (cp p g) y) ∧
    ∀ t z, a.map (radius (cp p f) (t,z)) = radius (cp p g) (t,s.total z)

abbrev fixed (p : C(U,X)) (x : X) (n : ℕ) :=
  cp p (show C(disk.{u} n,X) from .const _ x)

structure Reader (p : C(U,X)) (x : X) (n : ℕ) where
  read : C((fibreCone (fixed p x n)).total,(F p x).total)
  axis : ∀ y, read ((fibreCone (fixed p x n)).sec y) = (F p x).sec PUnit.unit
  tip : ∀ y, read (centre (fixed p x n) y) = coneInclusion (plusMap (atPoint p x)) (.inl PUnit.unit)
  line : ∀ t z, read (radius (fixed p x n) (t,z)) =
    coneCylinder (plusMap (atPoint p x)) (t,.inl ⟨z.val.2,z.property.symm⟩)

abbrev flat (p : C(U,X)) (x : X) (n l : ℕ) := source (fixed p x n) l unitParam
abbrev domain (p : C(U,X)) (x : X) (n l : ℕ) := obj (flat p x n l) (rim n)
abbrev rangeObj (q : C(V,X)) (x : X) (n k : ℕ) := bare (fixed q x n) k
abbrev neg (n : ℕ) (b : ℤ) := (-((n:ℤ)-b)).toNat
abbrev pos (n : ℕ) (b : ℤ) := ((n:ℤ)-b).toNat
abbrev suspended (D : Sectioned pt.{u}) (l n : ℕ) (b : ℤ) :=
  stage (stage (stage D l) n) (neg n b)

def cancel (O : Operations.{u}) (L : Cancellation O) (D E : Sectioned pt.{u}) :
    ∀ m, ab O (stage D m) (stage E m) ≃+ ab O D E
  | 0 => AddEquiv.refl _
  | m+1 => (show ab O (stage D (m+1)) (stage E (m+1)) ≃+
      ab O (stage D m) (stage E m) from L.drop _ _ ∅).trans (cancel O L D E m)

def reindex (O : Operations.{u}) {D E S T : Sectioned pt.{u}}
    (h : D = S) (j : E = T) : ab O D E ≃+ ab O S T := by
  subst S T
  exact AddEquiv.refl _

structure Desuspension (C : Charts.{u}) (O : Operations.{u}) (L : Cancellation O)
    (p : C(U,X)) (q : C(V,X)) (x : X) (k l n : ℕ) (b : ℤ) where
  left : Reader p x n
  right : Reader q x n
  src : C((flat p x n l).total,(stage (F p x) l).total)
  src_pair : ∀ w z, src (atWord (tensor (fibreCone (fixed p x n)) unitParam) l w (pair _ unitParam (.inl PUnit.unit,z))) =
    atWord (F p x) l w (left.read z)
  collapse : C((domain p x n l).total,(stage (stage (F p x) l) n).total)
  piece : ∀ z, collapse ((includeBase (flat p x n l) (rim n)).map z) =
    atWord (stage (F p x) l) n (C.word n (C.inner ((flat p x n l).proj z))) (src z)
  edge : ∀ t z, collapse (cylinder (flat p x n l) (rim n) (t,z)) =
    atWord (stage (F p x) l) n (C.word n (C.outer t ⟨(flat p x n l).proj z.val,z.property⟩)) (src z.val)
  adj : ab O (suspended (F p x) l n b) (stage (stage (F q x) k) (pos n b)) ≃+
    degree O (domain p x n l) (rangeObj q x n k) (n-b)
  action : ∀ m (f : Maps (stage (suspended (F p x) l n b) m)
      (stage (stage (stage (F q x) k) (pos n b)) m)),
    ∃ (g : Maps (stage (stage (domain p x n l) (neg n b)) m)
        (stage (stage (rangeObj q x n k) (pos n b)) m))
      (read : C((stage (stage (rangeObj q x n k) (pos n b)) m).total,
        (stage (stage (stage (F q x) k) (pos n b)) m).total)),
      adj (cls (D := suspended (F p x) l n b) (E := stage (stage (F q x) k) (pos n b)) m f) =
        cls (D := stage (domain p x n l) (neg n b)) (E := stage (rangeObj q x n k) (pos n b)) m g ∧
      (∀ u v w z, read (atWord (stage (rangeObj q x n k) (pos n b)) m u (atWord (rangeObj q x n k) (pos n b) v (atWord (fibreCone (fixed q x n)) k w z))) =
        atWord (stage (stage (F q x) k) (pos n b)) m u (atWord (stage (F q x) k) (pos n b) v (atWord (F q x) k w (right.read z)))) ∧
      ∀ u v z, read (g.map (atWord (stage (domain p x n l) (neg n b)) m u (atWord (domain p x n l) (neg n b) v z))) =
        f.map (atWord (suspended (F p x) l n b) m u (atWord (stage (stage (F p x) l) n) (neg n b) v (collapse z)))
  hD : suspended (F p x) l n b = stage (stage (F p x) (l+b.toNat)) (pos n b - (-b).toNat)
  hE : stage (stage (F q x) k) (pos n b) =
    stage (stage (F q x) (k+(-b).toNat)) (pos n b - (-b).toNat)

variable [CWStructure X] {p : C(U,X)} {q : C(V,X)} {k l : ℕ} {b : ℤ}
structure DiskAction (C : Charts.{u}) (O : Operations.{u}) (P : Precomposition O)
    (L : Cancellation O) (p : C(U,X)) (q : C(V,X)) (k l : ℕ) (b : ℤ)
    (n : ℕ) (i : CellAt X n) where
  K : (chart n i).Homotopy (.const _ (point n i))
  K_eq : ∀ t y, K (t,y) = chart n i (C.contraction n (t,y))
  a : Maps (fibreCone (fixed p (point n i) n)) (fibreCone (cp p (chart n i)))
  d : Maps (fibreCone (cp q (chart n i))) (fibreCone (fixed q (point n i) n))
  ha : Lifted p K.symm a
  hd : Lifted q K d
  insert : Maps (flat p (point n i) n l) (chartDom p l n i)
  insert_eq : ∀ w t z, insert.map (atWord (tensor (fibreCone (fixed p (point n i) n)) unitParam) l w (pair _ unitParam (t,z))) =
    atWord (tensor (fibreCone (cp p (chart n i))) unitParam) l w (pair _ unitParam (t,a.map z))
  rel : Maps (domain p (point n i) n l) (obj (chartDom p l n i) (rim n))
  rel_base : ∀ z, rel.map ((includeBase (flat p (point n i) n l) (rim n)).map z) =
    (includeBase (chartDom p l n i) (rim n)).map (insert.map z)
  rel_edge : ∀ t z, rel.map (cylinder (flat p (point n i) n l) (rim n) (t,z)) =
    cylinder (chartDom p l n i) (rim n) (t,⟨insert.map z.val,(insert.over z.val).symm ▸ z.property⟩)
  pathsIn : degree O (obj (chartDom p l n i) (rim n)) (bare (cp q (chart n i)) k) (n-b) ≃+
    diskCo O p q k l b n i
  paths_eq : ∀ z, pathsIn z = FibreStableCone.post O (stage (obj (chartDom p l n i) (rim n)) (neg n b)) (pathIn O (cp q (chart n i)) k (n-b)) z
  trivialize : diskCo O p q k l b n i ≃+
    degree O (domain p (point n i) n l) (rangeObj q (point n i) n k) (n-b)
  transport_eq : ∀ z, trivialize (pathsIn z) =
    FibreStableCone.post O (stage (domain p (point n i) n l) (neg n b)) (O.liftMap (O.liftMap d k) (pos n b))
      (SectionDegree.pull O P (stage (bare (cp q (chart n i)) k) (pos n b)) (O.liftMap rel (neg n b)) z)
  reduction : Desuspension C O L p q (point n i) k l n b

def DiskAction.shift {C : Charts.{u}} {n : ℕ} {i : CellAt X n}
    (A : DiskAction C O P L p q k l b n i) :
    diskCo O p q k l b n i ≃+ mapsAt O p q k l b (point n i) :=
  A.trivialize.trans (A.reduction.adj.symm.trans
    ((reindex O A.reduction.hD A.reduction.hE).trans (cancel O L _ _ _)))
end DiskCoordinates
open DiskCoordinates
variable {X U V : TopCat.{u}} [CWStructure X] {O : Operations.{u}} {P : Precomposition O}
  {L : Cancellation O} {p : C(U,X)} {q : C(V,X)} {k l : ℕ} {b : ℤ}

structure GeometricCoordinates (T : SectionTower O P L p q k l unitParam)
    (M : Coordinates (mapsAt O p q k l b)) where
  data : ProductData T b
  charts : Charts.{u}
  diskAction : ∀ n i, DiskAction charts O P L p q k l b n i
  a : ∀ n, coIndex T.C b n ≃+ (CellAt X n → M.constant)
  eval : ∀ n x i, a n x i = M.frame (point n i)
    (M.atSite (point n i) ((diskAction n i).shift (data.product n x i)))
  inverse : ∀ n z i, data.product n ((a n).symm z) i =
    (diskAction n i).shift.symm ((M.atSite (point n i)).symm ((M.frame (point n i)).symm (z i)))

def coordinatesExist : Prop :=
  ∀ (O : Operations.{u}) (P : Precomposition O) (L : Cancellation O)
    {X U V : TopCat.{u}} [CWStructure X] [Finite (Σ n, Cell X n)]
    (p : C(U,X)) (q : C(V,X)) (k l : ℕ), Spherical p k → Spherical q l →
    Orientation p k → Orientation q l →
    ∀ (ω : ∀ n, DiskOrientation.{u} n)
      (B : ∀ n, Module.Basis (CellAt X n) ℤ ((CCell (emptyPair X)).X n))
      (_hB : ∀ n i, B n i = DeckSpec.diskClass (emptyPair X) n i (ω n))
      (b : ℤ) (T : SectionTower O P L p q k l unitParam)
      (M : Coordinates (mapsAt O p q k l b)), mapTransport O P p q k l b M →
      Nonempty (GeometricCoordinates T M)

end IndexGeometry.TOP08.CellPages.SectionIncidence
