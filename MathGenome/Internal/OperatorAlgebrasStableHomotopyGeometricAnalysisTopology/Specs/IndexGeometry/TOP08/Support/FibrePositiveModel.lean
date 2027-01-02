import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.FibreSectionCoordinates

noncomputable section
open CategoryTheory P202.Cellular JointTopology.CellComparison
open KTheoryFoundations.EquivariantPrismChainsSpec
open scoped Classical unitInterval
namespace IndexGeometry.TOP08.CellPages.SectionIncidence
open ThomFamily FibreEvaluationSpec SectionModel SectionDegree Relative DiskCoordinates
open P202Specs.CellularChains P202Specs.CellularDegrees
universe u
set_option maxHeartbeats 1800000
namespace FaceBoundary
variable {X U V : TopCat.{u}} [CWStructure X] {O : Operations.{u}} {P : Precomposition O}
  {L : Cancellation O} {p : C(U,X)} {q : C(V,X)} {k l : ℕ} {b : ℤ}
  {T : SectionTower O P L p q k l unitParam} {M : Coordinates (mapsAt O p q k l b)}
  (G : GeometricCoordinates T M)

abbrev Hit (n : ℕ) (i : CellAt X n) (j : CellAt X (n+1)) :=
  {h : disk.{u} n × rim.{u} (n+1) // chart n i h.1 = chart (n+1) j h.2.val}

def Constant (n : ℕ) (i : CellAt X n) (j : CellAt X (n+1)) (z : M.constant)
    (Y : diskCo O p q k l b (n+1) j) : Prop :=
  let x := point (n+1) j
  let A := G.diskAction (n+1) j
  let R := A.reduction
  let U := domain p x (n+1) l
  let V := rangeObj q x (n+1) k
  let D := stage (F p x) l
  let E := stage (F q x) k
  let r := neg (n+1) b
  let s := pos (n+1) b
  ∃ (m : ℕ) (g : Maps (stage (stage U r) m) (stage (stage V s) m))
    (read : C((stage (stage V s) m).total,(stage (stage E s) m).total))
    (a : Maps (stage (stage (stage D (n+1)) r) m) (stage (stage E s) m)),
    A.trivialize Y = cls (D := stage U r) (E := stage V s) m g ∧
    (∀ u v w y, read (atWord (stage V s) m u (atWord V s v
      (atWord (fibreCone (fixed q x (n+1))) k w y))) =
        atWord (stage E s) m u (atWord E s v (atWord (F q x) k w (R.right.read y)))) ∧
    M.frame x (M.atSite x (cancel O L _ _ _ (reindex O R.hD R.hE
      (cls (D := stage (stage D (n+1)) r) (E := stage E s) m a)))) = z ∧
    (∀ u v y, read (g.map (atWord (stage U r) m u (atWord U r v
      ((includeBase (DiskCoordinates.flat p x (n+1) l) (rim (n+1))).map y)))) =
        (stage (stage E s) m).sec PUnit.unit) ∧
    ∀ u v t (y : Relative.part (DiskCoordinates.flat p x (n+1) l) (rim (n+1))),
      let e : rim.{u} (n+1) := ⟨(DiskCoordinates.flat p x (n+1) l).proj y.val,y.property⟩
      let out := read (g.map (atWord (stage U r) m u (atWord U r v
        (cylinder (DiskCoordinates.flat p x (n+1) l) (rim (n+1)) (t,y)))))
      (chart (n+1) j e.val ∉ openCell X n i.val → out = (stage (stage E s) m).sec PUnit.unit) ∧
      ∀ h : Hit n i j, h.val.2 = e → out =
        a.map (atWord (stage (stage D (n+1)) r) m u (atWord (stage D (n+1)) r v
          ((stage D n).latitude (t, atWord D n (G.charts.word n h.val.1) (R.src y.val)))))

def Variable (n : ℕ) (i : CellAt X n) (j : CellAt X (n+1)) (z : M.constant)
    (Y : diskCo O p q k l b (n+1) j) : Prop :=
  let x := point (n+1) j
  let A := G.diskAction (n+1) j
  let R := A.reduction
  let U := domain p x (n+1) l
  let V := rangeObj q x (n+1) k
  let D := stage (F p x) l
  let E := stage (F q x) k
  let r := neg (n+1) b
  let s := pos (n+1) b
  ∃ (m : ℕ) (g : Maps (stage (stage U r) m) (stage (stage V s) m))
    (read : C((stage (stage V s) m).total,(stage (stage E s) m).total))
    (a : Hit n i j → Maps (stage (stage (stage D (n+1)) r) m) (stage (stage E s) m)),
    A.trivialize Y = cls (D := stage U r) (E := stage V s) m g ∧
    (∀ u v w y, read (atWord (stage V s) m u (atWord V s v
      (atWord (fibreCone (fixed q x (n+1))) k w y))) =
        atWord (stage E s) m u (atWord E s v (atWord (F q x) k w (R.right.read y)))) ∧
    Continuous (fun w : Hit n i j × (stage (stage (stage D (n+1)) r) m).total => (a w.1).map w.2) ∧
    (∀ h, M.frame x (M.atSite x (cancel O L _ _ _ (reindex O R.hD R.hE
      (cls (D := stage (stage D (n+1)) r) (E := stage E s) m (a h))))) = z) ∧
    (∀ u v y, read (g.map (atWord (stage U r) m u (atWord U r v
      ((includeBase (DiskCoordinates.flat p x (n+1) l) (rim (n+1))).map y)))) =
        (stage (stage E s) m).sec PUnit.unit) ∧
    ∀ u v t (y : Relative.part (DiskCoordinates.flat p x (n+1) l) (rim (n+1))),
      let e : rim.{u} (n+1) := ⟨(DiskCoordinates.flat p x (n+1) l).proj y.val,y.property⟩
      let out := read (g.map (atWord (stage U r) m u (atWord U r v
        (cylinder (DiskCoordinates.flat p x (n+1) l) (rim (n+1)) (t,y)))))
      (chart (n+1) j e.val ∉ openCell X n i.val → out = (stage (stage E s) m).sec PUnit.unit) ∧
      ∀ h : Hit n i j, h.val.2 = e → out =
        (a h).map (atWord (stage (stage D (n+1)) r) m u (atWord (stage D (n+1)) r v
          ((stage D n).latitude (t, atWord D n (G.charts.word n h.val.1) (R.src y.val)))))

end FaceBoundary
def positiveModel : Prop :=
  ∀ (O : Operations.{u}) (P : Precomposition O) (L : Cancellation O)
    {X U V : TopCat.{u}} [CWStructure X] [Finite (Σ n, Cell X n)]
    (p : C(U,X)) (q : C(V,X)) (k l : ℕ), Spherical p k → Spherical q l →
    Orientation p k → Orientation q l →
    ∀ (ω : ∀ n, DiskOrientation.{u} n)
      (B : ∀ n, Module.Basis (CellAt X n) ℤ ((CCell (emptyPair X)).X n))
      (_hB : ∀ n i, B n i = DeckSpec.diskClass (emptyPair X) n i (ω n))
      (b : ℤ) (T : SectionTower O P L p q k l unitParam)
      (M : Coordinates (mapsAt O p q k l b)), mapTransport O P p q k l b M →
      ∀ (G : GeometricCoordinates T M) (n : ℕ), 0 < n → ∃ ε : ℤˣ,
        ∀ (i : CellAt X n) (j : CellAt X (n+1)) (z : M.constant)
          (Y : diskCo O p q k l b (n+1) j), FaceBoundary.Constant G n i j z Y →
          M.frame (point (n+1) j) (M.atSite (point (n+1) j) ((G.diskAction (n+1) j).shift Y)) =
            ((ε : ℤ) * (B n).repr (((CCell (emptyPair X)).d (n+1) n).hom (B (n+1) j)) i) • z

end IndexGeometry.TOP08.CellPages.SectionIncidence
