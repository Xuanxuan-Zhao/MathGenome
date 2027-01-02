import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Bundles
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ConnectedLift
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BStiefelConn
open JointTopology.Bundles.Stages P202Specs.Topology
open scoped unitInterval
noncomputable section
namespace IndexGeometry.TOP08.Columns
open P202.Cellular JointTopology.Homotopy HSphereConn.Spec TOP05

abbrev E (n : ℕ) := Ambient ℝ n
def Orth (n : ℕ) := E n ≃ₗᵢ[ℝ] E n
variable {n b : ℕ}
def iso (g : Orth n) : E n ≃ₗᵢ[ℝ] E n := g
def op (g : Orth n) : E n →L[ℝ] E n := (iso g).toContinuousLinearEquiv.toContinuousLinearMap
instance : TopologicalSpace (Orth n) := TopologicalSpace.induced op inferInstance

/-- The flag selects O or SO. The smaller group acts on the perpendicular
r-plane, extended by the identity on the chosen last axis. -/
abbrev GroupSpace (n : ℕ) (oriented : Bool) :=
  {g : Orth n // oriented = true → 0 < (op g).det}
abbrev Fix (oriented : Bool) (v : V ℝ n 1) :=
  {g : GroupSpace n oriented // iso g.val (v.val 0) = v.val 0}

def inclusion {o : Bool} {v : V ℝ n 1} (x : Fix o v) :
    PointedMap (Fix o v) (GroupSpace n o) x x.val :=
  ⟨⟨Subtype.val, continuous_subtype_val⟩, rfl⟩

def induced {o : Bool} {v : V ℝ n 1} (x : Fix o v) (j : ℕ) :
    HomotopyGroup.Pi j (Fix o v) x → HomotopyGroup.Pi j (GroupSpace n o) x.val :=
  Quotient.map (cubeMap (inclusion x)) (fun _ _ => cubeMap_homotopic _)

def stability : Prop :=
  ∀ (r : ℕ) (o : Bool) (v : V ℝ (r+1) 1) (x : Fix o v) (j : ℕ),
    (j + 1 < r → Function.Bijective (induced x j)) ∧
    (j + 1 = r → Function.Surjective (induced x j))

def stiefel : Prop :=
  ∀ a b : ℕ, b ≤ a → ConnectedBelow (a-b) (V ℝ a b)

def perp (a : V ℝ n b) : Set (E n) := {w | ∀ i, inner ℝ (a.val i) w = 0}

/-- A stable frame in orthogonal coordinates is given by the images of
the extra basis vectors and the isomorphism onto their complement.
Postcomposing by the path below produces a frame in the fixed complement. -/
def relative : Prop :=
  ∀ (n b : ℕ), b ≤ n → ∀ (X : Type) [TopologicalSpace X] [CompactSpace X]
    [CWStructure X] (A : Subcomplex X),
    (∀ d, Nonempty (Cell X d) → d < n-b) →
    ∀ (a : C(X,V ℝ n b)) (v : V ℝ n b), (∀ x ∈ A.carrier, a x = v) →
    ∃ T : C(I × X, Orth n),
      (∀ x w, iso (T (0,x)) w = w) ∧
      (∀ t x, 0 < (op (T (t,x))).det) ∧
      (∀ t x, x ∈ A.carrier → ∀ w, iso (T (t,x)) w = w) ∧
      (∀ x i, iso (T (1,x)) ((a x).val i) = v.val i) ∧
      ∀ (D : PlaneBundle ℝ X) (f : ∀ x, D.Fiber x →ₗ[ℝ] E n),
        Continuous (fun p : D.Total => f (D.proj p) (D.vector p)) →
        (∀ x, Function.Injective (f x) ∧ Set.range (f x) = perp (a x)) →
        Continuous (fun z : I × D.Total =>
          iso (T (z.1,D.proj z.2)) (f (D.proj z.2) (D.vector z.2))) ∧
        ∀ x,
          (Function.Injective (fun w => iso (T (1,x)) (f x w)) ∧
           Set.range (fun w => iso (T (1,x)) (f x w)) = perp v)

end IndexGeometry.TOP08.Columns
