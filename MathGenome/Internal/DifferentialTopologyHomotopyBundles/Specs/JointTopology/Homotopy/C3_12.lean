import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HKClass
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HFibrationComparison

noncomputable section
universe u
open P202.Cellular P202Specs.Topology
open scoped unitInterval
namespace JointTopology.Homotopy.C3_12.Spec
open HCG HCG.Spec HReplacements.Spec HPi.Spec HUniversal.Spec C3_6.Spec HTrunc.Spec
open HKClass.Spec C1_2.Spec HRel.Spec
set_option backward.isDefEq.respectTransparency false
variable {E B Y A : Type u} [TopologicalSpace E] [TopologicalSpace B]
  [TopologicalSpace Y] [AddCommGroup A] {e : E} {b : B} {y : Y}

def center (k : PointedMap B Y b y) : mappingPath k.map :=
  forgetK.symm ⟨(b,forgetK.symm (ContinuousMap.const I y)),k.point.symm⟩

/-- The class labelled by l maps to its connecting image. The relative
cube has path coordinate last, from the basepoint to the top face. -/
def compatible (q : basedMap e b) (k : PointedMap B Y b y) (n : ℕ)
    (l : positivePi (n+1) (F q) (o q) ≃* Multiplicative A)
    (m : positivePi (n+2) Y y ≃* Multiplicative A)
    (j : C(E,hofib k.map y)) : Prop :=
  ∀ f : CubeMap (n+2) (o q), ∃ (a : CubeMap (n+3) y)
    (r : relativeCube (n+2) {z | pathProj k.map z = y} ⟨center k,rfl⟩),
    m (cubeClass a) = l (cubeClass f) ∧
    (∀ p, pathProj k.map (r.val p) = a.val (snoc p)) ∧
    ∀ z, r.val (z,1) = (forgetK (j (source q (f.val z)))).val

def principal (q : basedMap e b) (n : ℕ)
    (l : positivePi (n+1) (F q) (o q) ≃* Multiplicative A) : Prop :=
  ∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : CWStructure Y)
    (M : Model A (n+2) Y) (h : Hure.{u}) (a : cohom A (n+2) M.point)
    (κ : cohom A (n+2) b) (k : PointedMap B Y b M.point)
    (j : C(E,hofib k.map M.point)),
    normalized h ∧ realizes h M a ∧ represents a ∧ pull k a = κ ∧
    (∀ z, pathSource k.map (forgetK (j z)).val = q.val z) ∧
    compatible q k n l M.label j ∧ weakEquivalence j

def principalStages : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [CWStructure X] [ConnectedSpace X]
    (x : X), x ∈ skeleton X 0 → Subsingleton (positivePi 0 X x) →
    ∃ (P : ∀ n, Stage x 0 n) (q : ∀ r, C((P (r+1)).space,(P r).space)),
      (∀ r, Cellular (q r) ∧ (q r).comp (P (r+1)).i = (P r).i ∧
        C3_11.Spec.fiberType (F := hofib (q r) (q r ((P (r+1)).i x)))
          (forgetK.symm ⟨constantPath (q r) ((P (r+1)).i x),rfl⟩) x r) ∧
      ∀ n : ℕ,
        let e := (P (n+2)).i x
        let Q : basedMap e (q (n+1) e) := ⟨q (n+1),rfl⟩
        ∀ l : positivePi (n+1) (F Q) (o Q) ≃* positivePi (n+1) X x,
          principal (A := additivePi (n+1) X x) Q n l

end JointTopology.Homotopy.C3_12.Spec
