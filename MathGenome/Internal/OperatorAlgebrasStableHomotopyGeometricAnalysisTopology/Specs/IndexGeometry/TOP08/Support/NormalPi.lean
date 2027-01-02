import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result4_6
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result2_7
import Mathlib.GroupTheory.FinitelyPresentedGroup

noncomputable section
namespace IndexGeometry.TOP08.NormalPiSpec
open NormalSpec NormalMapSpec PDSpec Surgery Surgery.Normal
open Surgery.Effects (piMap)
open P202Specs.Topology P202.Cellular
set_option maxHeartbeats 1200000

variable {X : TopCat.{0}} {Y : Set X} {n : ℕ} {z : H Y n} {ξ : Oriented X}

structure Level {X : TopCat.{0}} {Y : Set X} {n : ℕ} (z : H Y n) (ξ : Oriented X) where
  R : Representative n ξ
  degree : pairDegreeOne (X := space R.M) (Y := X) (A := bd R.M) (B := Y)
    (TopCat.ofHom R.f) R.z z

def pair (L : Level z ξ) : PairMap Y n z := ⟨ξ,L.R,L.degree⟩

/-- One actual interior handle, with a product on a neighborhood of all old faces. -/
structure Move (p : ℕ) (L K : Level z ξ) where
  r : ℕ
  a : Datum L.R.M p r
  ext : Surgery.Normal.Extension (pair L) a
  G : Germs a
  P : Presentation a G
  indices : Indices a P
  f : C(Surgery.Trace a,X)
  glued : Glued (pair L) a ext f
  w : FixedBordism L.R K.R
  realized : Realizes (pair L) a P f K.R w

structure Based {X : TopCat.{0}} {Y : Set X} {n : ℕ} (z : H Y n)
    (ξ : Oriented X) (x : X) where
  L : Level z ξ
  conn : ConnectedSpace L.R.M
  m : L.R.M
  d : Path x (L.R.f m)

variable {x : X}
abbrev fundamental (B : Based z ξ x) := Pi1 B.L.R.M B.m
def induced (B : Based z ξ x) : fundamental B →* Pi1 X x :=
  (changeBasepoint B.d).toMonoidHom.comp (piMap B.L.R.f B.m)

/-- Transport through the marked ends of this very trace. -/
def Through (p : ℕ) (B C' : Based z ξ x) (u : fundamental B →* fundamental C') : Prop :=
  (induced C').comp u = induced B ∧
  ∃ (h : Move p B.L C'.L)
    (i : C(B.L.R.M,h.w.T.W)) (j : C(C'.L.R.M,h.w.T.W)),
    (∀ a, (i a).val = atEnd h.w.bottom a) ∧
    (∀ a, (j a).val = atEnd h.w.top a) ∧
    Function.Bijective (piMap j C'.m) ∧
    ∃ e : Path (i B.m) (j C'.m), ∀ a,
      changeBasepoint e (piMap j C'.m (u a)) = piMap i B.m a

def freeOn {G H : Type} [Group G] [Group H] (u : G →* H) (t : H) : Prop :=
  ∀ (D : Type) [Group D] (v : G →* D) (a : D),
    ∃! w : H →* D, w.comp u = v ∧ w t = a

def cwType : Prop :=
  ∀ (T : Type) [TopologicalSpace T] [CWStructure T] [ConnectedSpace T],
    Finite (Σ k, P202.Cellular.Cell T k) → ∀ t : T, Group.IsFinitelyPresented (Pi1 T t)

def kernelType : Prop :=
  ∀ {G H : Type} [Group G] [Group H] [Group.IsFinitelyPresented G]
    [Group.IsFinitelyPresented H] (f : G →* H), Function.Surjective f →
    f.ker.IsFinitelyNormallyGenerated

def addType : Prop :=
  ∀ {X : TopCat.{0}} {Y : Set X} {n : ℕ} {z : H Y n} {ξ : Oriented X} {x : X},
    5 ≤ n → ∀ (B : Based z ξ x) (b : Pi1 X x),
    ∃ (K : Based z ξ x) (u : fundamental B →* fundamental K) (t : fundamental K),
      Through 0 B K u ∧ freeOn u t ∧ induced K t = b

def killType : Prop :=
  ∀ {X : TopCat.{0}} {Y : Set X} {n : ℕ} {z : H Y n} {ξ : Oriented X} {x : X},
    5 ≤ n → ∀ (B : Based z ξ x) (b : fundamental B), induced B b = 1 →
    ∃ (K : Based z ξ x) (u : fundamental B →* fundamental K),
      Through 1 B K u ∧ Function.Surjective u ∧ u.ker = Subgroup.normalClosure {b}

abbrev Runs (p : ℕ) := Relation.ReflTransGen
  (fun B K : Based z ξ x => ∃ u, Through p B K u)

def reductionType : Prop :=
  ∀ {X : TopCat.{0}} [CWStructure X] [ConnectedSpace X] (A : Subcomplex X)
    {n : ℕ} {z : H (X := X) A.carrier n}, 5 ≤ n → finitePair.{0,0} A n z →
    ∀ (R : PairMap A.carrier n z) (x : X),
    ∃ B C' D : Based z R.ξ x,
      Relation.ReflTransGen (fun L K => Nonempty (Move 0 L K))
        (⟨R.rep,R.degree⟩ : Level z R.ξ) B.L ∧
      Runs 0 B C' ∧ Function.Surjective (induced C') ∧
      Group.IsFinitelyPresented (fundamental C') ∧
      (induced C').ker.IsFinitelyNormallyGenerated ∧
      Runs 1 C' D ∧ Function.Bijective (induced D)

end IndexGeometry.TOP08.NormalPiSpec
