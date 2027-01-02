import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result2_5
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.Covering
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Homology.SpheresDisks

noncomputable section
namespace IndexGeometry.TOP08.Surgery.Effects
open Geometry P202Specs.Topology P202Specs.RelativeSingularChains
open P202Specs.SpheresDisks P202Specs.SingularChains P202Specs.ChainLES
open CategoryTheory CategoryTheory.Limits HomologicalComplex
variable {M : Space} {p q : ℕ}

def attach (A : Datum M p q) : C(S p,M) :=
  ⟨core A, A.embedding.continuous.comp (continuous_id.prodMk continuous_const)⟩

def piMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X,Y)) (x : X) := (show PointedMap X Y x (f x) from ⟨f,rfl⟩).induced

def twoType : Prop :=
  ∀ {M : Space} [ConnectedSpace M] {q : ℕ} (A : Datum M 1 q) (z : S 1),
    ∃ η : Pi1 (S 1) z ≃* Multiplicative ℤ,
      ∀ (x : M) (d : Path x (core A z)),
      ∃ e : Pi1 M x ⧸ Subgroup.normalClosure
        ({(P202.Cellular.DiskAttachment.attachingHom (attach A) z d
          (η.symm (Multiplicative.ofAdd 1)))} : Set _) ≃*
        Pi1 (Trace A) (incoming A x),
        ∀ b : Pi1 M x, e (QuotientGroup.mk b) = piMap (start A) x b

def higherType : Prop :=
  ∀ {M : Space} [ConnectedSpace M] {p q : ℕ} (A : Datum M p q), 2 ≤ p →
    ∀ x : M, Function.Bijective (piMap (start A) x)

def outgoingType : Prop :=
  ∀ {M : Space} [ConnectedSpace M] {p q : ℕ} (A : Datum M p q), 1 ≤ p →
    ConnectedSpace (Outgoing A) → 2 ≤ q →
    ∃ h : Continuous (outgoingMap A), ∀ x : Outgoing A,
      Function.Bijective (piMap ⟨outgoingMap A,h⟩ x)

def tracePair (A : Datum M p q) : Pair :=
  ⟨TopCat.of (Trace A), Set.range (incoming A)⟩

def rim (x : (diskPair (p+1)).sub) : S p :=
  ⟨x.val.val, mem_sphere_zero_iff_norm.mpr x.property⟩

def asBlock (x : (diskPair (p+1)).space) : D p :=
  ⟨x.val, by simpa only [Metric.mem_closedBall, dist_zero_right] using x.property⟩

abbrev K := ordinaryFunctor.{0,0,0} ℤ ℤ
abbrev H (n : ℤ) := relativeHomologyFunctor.{0,0,0} ℤ ℤ n

/-- Both choices of disk orientation are covered by the connecting-map
identity on the entire group. F moves the core boundary down the cylinder. -/
def homologyType : Prop :=
  ∀ {M : Space} [ConnectedSpace M] {p q : ℕ} (A : Datum M p q), 1 ≤ p →
    ∃ (f : diskPair (p+1) ⟶ tracePair A)
      (F : C(unitInterval × (diskPair (p+1)).space,Trace A)),
      (∀ x, F (0,x) = coreDisk A (asBlock x)) ∧
      (∀ t (x : (diskPair (p+1)).sub),
        F (t,x.val) = cylinder A (core A (rim x),unitInterval.symm t)) ∧
      (∀ x, F (1,x) = f.map x) ∧
      (∀ x : (diskPair (p+1)).sub, f.map x.val = incoming A (core A (rim x))) ∧
      IsIso ((H (↑p+1)).map f) ∧
      Nonempty (relativeHomology ℤ ℤ (tracePair A) (↑p+1) ≃ₗ[ℤ] ℤ) ∧
      (∀ j : ℤ, j ≠ ↑p+1 → IsZero (relativeHomology ℤ ℤ (tracePair A) j)) ∧
      ∃ h : ∀ P : Pair, DegreewiseShortExact (sequence K P),
        connecting (h (diskPair (p+1))) (↑p+1) (↑p) (by simp) ≫
          homologyMap (K.map f.restrict) (↑p) =
        (H (↑p+1)).map f ≫ connecting (h (tracePair A)) (↑p+1) (↑p) (by simp)

end IndexGeometry.TOP08.Surgery.Effects
