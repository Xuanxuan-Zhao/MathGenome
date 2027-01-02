import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result4_1
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.KernelDuality
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.KernelGenerators
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.PreferredBasis

noncomputable section
namespace IndexGeometry.TOP08.EvenKernel
open SimpleMaps KernelSpec SmoothPDSpec DeckSpec KernelDualitySpec
open P202.Cellular P202Specs.Topology DualCells P202Specs.CupProduct
open JointTopology.Homotopy KTheoryFoundations.EquivariantPrismChainsSpec
open KTheoryFoundations.RelativeObstructionStages P202.Topology.MappingCylinder
open scoped MonoidAlgebra Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {G : Type} [Group G] {A B C D V K R : Chains G}

/-- K is absolute, R relative. The inverse of the middle intersection
adjoint is the simple cap map from the dual of R to K. The last clause
specifies the restriction by evaluation on the source coordinate. -/
def Middle (k : ℕ) {p : Map A B} {r : Map C D} (a : Fiber p R) (l : Fiber r K)
    (q : Map K R) (E : Dual (2*k) A V) (h : Map V C) : Prop :=
  Preferred.Concentrated K k ∧ Preferred.HasBasis K k ∧
  Preferred.Concentrated R k ∧ Preferred.HasBasis R k ∧
  torsion q 0 ∧
  ∃ (T : Chains G) (J : Dual (2*k) R T) (b : Map T K) (c : Map K T),
    torsion b 0 ∧ torsion c 0 ∧ Homotopic (comp c b) (identity T) ∧
    Homotopic (comp b c) (identity K) ∧
    ∀ (i : ℤ) (hi : i+1=k) (v : V.V (i+1)) (y : D.V (i+1+1)),
      V.d i v = 0 → D.d (i+1) y + r.app (i+1) (h.app (i+1) v) = 0 →
      ∃ z : T.V (i+1), T.d i z = 0 ∧
        (∃ w, b.app (i+1) z = l.e (i+1) (y,h.app (i+1) v) + K.d (i+1) w) ∧
        ∀ d x, (∑ j, z (J.index (i+1) (i+1) (by omega) j) * bar (a.e (i+1) (d,x) j)) =
          ∑ j, v (E.index (i+1) (i+1) (by omega) j) * bar (x j)

variable {X Y : TopCat.{0}} [CWStructure X] [CWStructure Y]

def BoundarySimple (S : Subcomplex X) (W : Subcomplex Y) (f : C(X,Y)) :=
  letI := subcomplexCWStructure S
  letI := subcomplexCWStructure W
  ∃ g : C(S,W), (∀ x, (g x).val = f x.val) ∧ SimpleSpec.simple g

/-- The comparison on fibres induces the ordinary absolute-to-relative
quotient on source coordinates, using the same oriented lifts. -/
def ModelResult (S : Subcomplex X) (k : ℕ) (z : PDSpec.H S.carrier (2*k))
    (W : Subcomplex Y) (f : C(X,Y)) (b : Y) : Prop :=
  ∃ (L : Subcomplex X) (N : Subcomplex Y), L.carrier = ∅ ∧ N.carrier = ∅ ∧
  ∃ (ω : ∀ n, DiskOrientation.{0} n) (a : Choices f b S)
    (c : Choices (ContinuousMap.id Y) b W) (a' : Choices f b L)
    (c' : Choices (ContinuousMap.id Y) b N)
    (_ : CWStructure (DeckSpec.Space f b)) (_ : CWStructure (IdSpace b))
    (P : Frame f b S ω a) (Q : Frame (ContinuousMap.id Y) b W ω c)
    (P' : Frame f b L ω a') (Q' : Frame (ContinuousMap.id Y) b N ω c')
    (A B C D V K R : Chains (Pi1 Y b))
    (m : Enumeration P A) (d : Enumeration Q B)
    (m' : Enumeration P' C) (d' : Enumeration Q' D)
    (p : Map A B) (r : Map C D) (u : Fiber p R) (l : Fiber r K) (q : Map K R)
    (E : Dual (2*k) A V) (h : Map V C)
    (v : ZChain (DeckSpec.Space f b) (2*k)) (z' : PDSpec.cycles S.carrier (2*k)),
    KernelDualitySpec.Lift (X := X) (Y := Y) m d p ∧
    KernelDualitySpec.Lift (X := X) (Y := Y) m' d' r ∧
    PDSpec.cls z' = z ∧ push (⟨projection f b, continuous_fst.comp continuous_subtype_val⟩ :
      C(DeckSpec.Space f b,X)) (2*k) v = z'.val ∧
    (∀ (s t : ℕ) (e : s+t=2*k) j i,
      h.app t (Pi.single (E.index s t (by omega) j) 1) i =
        v.sum fun x n => n • (bar (readFace (X := X) (Y := Y) m s (front e x) j) *
          readFace (X := X) (Y := Y) m' t (back e x) i)) ∧
    torsion h 0 ∧
    (∀ (n : ℕ) j, ∃ i, (m'.index n i).val = (m.index n j).val ∧
      (a' n (m'.index n i)).val = (a n (m.index n j)).val ∧
      ∀ y x, ((u.e n).symm (q.app n (l.e n (y,x)))).2 j = x i) ∧
    Middle k u l q E h

open NormalMapSpec in
def Statement : Prop :=
  ∀ {Y : TopCat.{0}} [CWStructure Y] [ConnectedSpace Y] (W : Subcomplex Y)
    (k : ℕ) (_ : 3 ≤ k) (w : PDSpec.H W.carrier (2*k))
    (p : NormalMapSpec.PairMap W.carrier (2*k) w),
    simplePair W (2*k) w →
    HRel.Spec.relativeConnected k (Set.range (bottom p.rep.f)) →
    ∀ P : SimpleSpec.SmoothPair p.rep.M (bd p.rep.M),
      letI := P.cw
      BoundarySimple (X := space p.rep.M) (Y := Y) P.sub W p.rep.f →
      ∀ b : Y, ModelResult (X := space p.rep.M) (Y := Y) P.sub k
        (P.carrier.symm ▸ p.rep.z) W p.rep.f b

end IndexGeometry.TOP08.EvenKernel
