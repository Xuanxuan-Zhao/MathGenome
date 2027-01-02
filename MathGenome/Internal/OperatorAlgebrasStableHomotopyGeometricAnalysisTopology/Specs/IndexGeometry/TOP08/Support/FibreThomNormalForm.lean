import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.FibreThomIncidence
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HAttachBoundary

noncomputable section
open CategoryTheory JointGeometry.Spectra.Specs P202.Cellular
open JointTopology.CellComparison KTheoryFoundations.EquivariantPrismChainsSpec
open scoped Classical
namespace IndexGeometry.TOP08.CellPages
open TOP05.Couples ThomFamily FibreEvaluationSpec FibreStableCone LocalSpec
universe u
namespace ThomIncidence
open FibreThomTower FibreCone
open JointTopology.Homotopy.HAttachBoundary (Ori Signs Normalization)
open JointTopology.Homotopy.HLayer (origin Fundamental)
namespace NormalDisk
variable {X V : TopCat.{u}} (q : C(V,X))
abbrev proj (n : ℕ) (x : X) := ThomFamily.pull q (show C(disk.{u} n,X) from .const _ x)
abbrev obj {n : ℕ} (x : X) (S : Set (disk.{u} n)) := atPt (thomOn (proj q n x) S)
abbrev v (n : ℕ) (x : X) := sub (proj q n x) (Set.subset_univ (rim n))
abbrev a (l : ℕ) (b : ℤ) (n : ℕ) := pos l (-↑n-b)
abbrev t (l : ℕ) (b : ℤ) (n : ℕ) := neg l (-↑n-b)
abbrev K (O : Operations.{u}) (l : ℕ) (b : ℤ) (n : ℕ) (x : X) :=
  layer O (v q n x) (a l b n) (t l b n)
def pair {n : ℕ} (x : X) {S : Set (disk.{u} n)} (s : S) :
    MapRel (F q x) (obj q x S) ∅ := by
  let d : Square (atPoint q x) (ThomFamily.pull (proj q n x)
      (show C(TopCat.of S,disk n) from ⟨Subtype.val,continuous_subtype_val⟩)) :=
    ⟨⟨fun y => ⟨(s,⟨(s.val,y.val),y.property.symm⟩),rfl⟩,
      (continuous_const.prodMk ((continuous_const.prodMk continuous_subtype_val).subtype_mk _)).subtype_mk _⟩,
      .const _ s,fun _ => rfl⟩
  exact ptMap d.map
def edge {m : ℕ} (x : Sphere m) : rim.{u} m :=
  ⟨ULift.up (boundaryInclusion m x),x,rfl⟩
def full {m : ℕ} (x : Disk m) : (Set.univ : Set (disk.{u} m)) := ⟨ULift.up x,trivial⟩
theorem step (l : ℕ) (b : ℤ) (n : ℕ) :
    SectionDegree.Step (a l b (n+1)) (t l b (n+1)) (a l b n) (t l b n) := by
  unfold SectionDegree.Step a t pos neg
  omega
end NormalDisk
open NormalDisk
structure NormalEntry (O : Operations.{u}) {X V : TopCat.{u}} [CWStructure X]
    (q : C(V,X)) (l : ℕ) (b : ℤ) (η : ∀ n, Ori n) (n : ℕ)
    (j : CellAt X (n+1)) (c : CellAt X n) where
  count : ℕ
  A : Normalization j.val count
  w : Fin count → ℤ
  signs : Signs A (η (n+1)) (fun _ => η n) w
  T : Sectioned pt.{u}
  Q : MapRel (obj q (point n c) (Set.univ : Set (disk n))) T ∅
  kills : ∀ z, Q.map ((v q n (point n c)).map z) = T.sec PUnit.unit
  h : MapRel (cone (O.liftMap (v q n (point n c)) (t l b n))) (stage T (t l b n)) ∅
  onIncl : ∀ z, h.map ((incl (O.liftMap (v q n (point n c)) (t l b n))).map z) =
    (O.liftMap Q (t l b n)).map z
  onCyl : ∀ s z, h.map (cyl (O.liftMap (v q n (point n c)) (t l b n)) (s,z)) =
    (stage T (t l b n)).sec PUnit.unit
  injective : Function.Injective (post O (src (a l b n)) h)
  r : MapRel (obj q (point _ j) (rim (n+1))) T ∅
  rest : ∀ u ∈ A.D.rest, ∀ z, r.map ((pair q (point _ j) (edge u)).map z) = T.sec PUnit.unit
  other : ∀ i, A.c i ≠ c.val → ∀ u z,
    r.map ((pair q (point _ j) (edge (A.D.param i u))).map z) = T.sec PUnit.unit
  f : ∀ i, A.c i = c.val → Disk n → MapRel (F q (point _ j)) (F q (point n c)) ∅
  continuous : ∀ i e, Continuous fun p : Disk n × (F q (point _ j)).total => (f i e p.1).map p.2
  piece : ∀ i e u z, r.map ((pair q (point _ j) (edge (A.D.param i u))).map z) =
    Q.map ((pair q (point n c) (full u)).map ((f i e u).map z))
  path : ∀ i, A.c i = c.val → Path (point _ j) (point n c)
  square : ∀ i, A.c i = c.val → Square (atPoint q (point _ j)) (atPoint q (point n c))
  along : ∀ i e, Along q (path i e) (square i e)
  center : ∀ i e, f i e (origin n) = ptMap (square i e).map

def normalForm : Prop :=
  ∀ (O : Operations.{u}) (P : Precomposition O) (L : Cancellation O)
    {X U V : TopCat.{u}} [CWStructure X] [Finite (Σ n, Cell X n)]
    (p : C(U,X)) (q : C(V,X)) (k l : ℕ), Spherical p k → Spherical q l →
    Orientation p k → Orientation q l →
    ∀ (ω : ∀ n, DiskOrientation.{u} n)
      (B : ∀ n, Module.Basis (CellAt X n) ℤ ((CCell (emptyPair X)).X n)),
      (∀ n i, B n i = DeckSpec.diskClass (emptyPair X) n i (ω n)) →
    ∀ (b : ℤ) (R : FibreThomTower.ThomTower O L q l)
      (N : Coordinates (thomAt O q l b)), thomTransport O q l b N →
    ∃ (η : ∀ n, Ori n) (e : ∀ n, chIndex R.couple b n ≃+ (∀ c : CellAt X n, K q O l b n (point n c))),
      (∀ n, Fundamental n (η n)) ∧
      ∀ n (j : CellAt X (n+1)) (c : CellAt X n), ∃ E : NormalEntry O q l b η n j c,
        (∑ i, if E.A.c i = c.val then E.w i else 0) =
          (B n).repr (((CCell (emptyPair X)).d (n+1) n).hom (B (n+1) j)) c ∧
        ∀ z, post O (src (a l b n)) E.h
          (e n (chFirst R.couple b n ((e (n+1)).symm (Pi.single j z))) c) =
          induced O E.r (a l b n) (t l b n)
            (connecting O L (v q (n+1) (point _ j)) _ _ _ _ (step l b n) z)
end ThomIncidence
end IndexGeometry.TOP08.CellPages
