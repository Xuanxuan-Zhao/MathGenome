import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result3_1
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.HomotopyLES
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C1_6
import Mathlib.Analysis.Quaternion
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Data.ZMod.Basic

noncomputable section
namespace IndexGeometry.TOP05.ClassicalGroups
open JointTopology.Bundles.Clutch JointGeometry.Spectra.Specs P202Specs.Topology
open BundleKSpec
variable {K : Type} [RCLike K] {n r : ℕ}

abbrev U (K : Type) [RCLike K] (n : ℕ) := Matrix.unitaryGroup (Fin n) K
abbrev SU (K : Type) [RCLike K] (n : ℕ) := {a : U K n // a.val.det = 1}
def origin (K : Type) [RCLike K] (n : ℕ) : SU K n := ⟨1, Matrix.det_one⟩

def block (a : U K n) (d : K) : Matrix (Fin (n+1)) (Fin (n+1)) K :=
  (Matrix.fromBlocks a.val 0 0 (!![d])).submatrix
    finSumFinEquiv.symm finSumFinEquiv.symm

abbrev Inc (K : Type) [RCLike K] (n : ℕ) :=
  PointedMap (U K n) (U K (n+1)) 1 1

def Standard (i : Inc K n) := ∀ a, (i.map a).val = block a 1

def inclusionType : Prop := ∀ (K : Type) [RCLike K] (n : ℕ), ∃ i : Inc K n, Standard i

abbrev T (K : Type) [RCLike K] (b : Rim r) (n : ℕ) := Transition b (U K n)
variable {b : Rim r}
def product (g h : T K b n) : T K b n :=
  ⟨g.map * h.map, by simp [g.point,h.point]⟩

def reflectionType : Prop :=
  ∀ (n : ℕ) (a : U ℝ n), ∃ c : U ℝ (n+1),
    c.val = block a a.val.det⁻¹ ∧ Joined 1 c ∧
    ∀ (i : Inc ℝ n), Standard i → ∀ (r : ℕ) (b : Rim r) (g : T ℝ b n),
      Nonempty ((i.comp g).BasedHomotopy (i.comp ((conjMap a).comp g)))

def StableRange {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {y : Y} (i : PointedMap X Y x y) (d : ℕ) : Prop :=
  ∀ j : ℕ, ∀ b : Rim (j+1),
    (j < d → ∀ h : PointedMap _ Y b y, ∃ g : PointedMap _ X b x,
      Nonempty ((i.comp g).BasedHomotopy h)) ∧
    (j+1 < d → ∀ g h : PointedMap _ X b x,
      Nonempty ((i.comp g).BasedHomotopy (i.comp h)) → Nonempty (g.BasedHomotopy h))

abbrev Column (K : Type) [RCLike K] (n : ℕ) :=
  Metric.sphere (0 : EuclideanSpace K (Fin (n+1))) 1

/-- Local sections and identification of the stabilizer, giving principal bundle charts. -/
def LastColumn {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {y : Y} (i : PointedMap X Y x y) (A : Y → U K (n+1)) : Prop :=
  ∃ p : C(Y, ↥(Column K n)),
    (∀ z k, (p z).val k = (A z).val k (Fin.last n)) ∧
    (∀ v, ∃ V : Set ↥(Column K n), IsOpen V ∧ v ∈ V ∧
      ∃ s : C(↥V,Y), ∀ w, p (s w) = w.val) ∧
    Topology.IsEmbedding i.map ∧ Set.range i.map = {z | p z = p y}

def stabilityType : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (∀ i : Inc ℝ n, Standard i → LastColumn i id ∧ StableRange i n) ∧
    (∀ i : Inc ℂ n, Standard i → LastColumn i id ∧ StableRange i (2*n+1)) ∧
    ∃ i : PointedMap _ _ (origin ℝ n) (origin ℝ (n+1)),
      (∀ a, (i.map a).val.val = block a.val 1) ∧
      LastColumn i Subtype.val ∧ StableRange i n

abbrev red (K : Type) [RCLike K] (b : Rim r) := reduced K (based (Sphere r) b.val)

def Glued (g : T K b n) (E : PlaneBundle K (Sphere r)) : Prop :=
  ∃ f : ∀ i : Bool, ∀ x : ↥(half (n := r) i), (Fin n → K) ≃ₗ[K] E.Fiber x.val,
    (∀ i, Continuous (fun p : ↥(half (n := r) i) × (Fin n → K) =>
      E.point p.1.val (f i p.1 p.2))) ∧
    ∀ x v, f false (edge false x) v = f true (edge true x) ((g.map x).val.mulVec v)

/-- A compatible family identifying the eventually constant homotopy system with reduced K. -/
def Clutching (K : Type) [RCLike K] (j d : ℕ) (b : Rim (j+1)) : Prop :=
  ∃ L : ∀ n, T K b n → red K b,
    (∀ n g, (∃ E, Glued g E) ∧ ∀ E, Glued g E →
      (L n g).val = ofBundle E - ofBundle (.trivial K _ n)) ∧
    (∀ n g h, L n (product g h) = L n g + L n h) ∧
    (∀ n g h, Nonempty (g.BasedHomotopy h) → L n g = L n h) ∧
    (∀ n (i : Inc K n), Standard i → ∀ g, L (n+1) (i.comp g) = L n g) ∧
    ∀ n, d ≤ n → Function.Surjective (L n) ∧
      ∀ g h, L n g = L n h → Nonempty (g.BasedHomotopy h)

def clutchingType : Prop :=
  ∀ (j : ℕ) (b : Rim (j+1)), Clutching ℝ j (j+2) b ∧ Clutching ℂ j (j/2+1) b

def imag (v : Fin 3 → ℝ) : Quaternion ℝ := ⟨0, v 0, v 1, v 2⟩
abbrev SpOne := ↥(Metric.sphere (0 : Quaternion ℝ) 1)
def coverType : Prop :=
  ∃ q : C(SpOne, SU ℝ 3), IsCoveringMap q ∧ Function.Surjective q ∧
    (∀ a b, q a = q b ↔ a.val = b.val ∨ a.val = -b.val) ∧
    ∀ a v, imag ((q a).val.val.mulVec v) = a.val * imag v * star a.val

def componentsType : Prop :=
  ∀ n : ℕ, 1 ≤ n → (∀ a b : U ℝ n, Joined a b ↔ a.val.det = b.val.det) ∧
    (∀ a : U ℝ n, a.val.det = 1 ∨ a.val.det = -1) ∧ ∃ a : U ℝ n, a.val.det = -1

def lowType : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    (∀ b : Rim 2, ∃ L : T ℝ b n → ZMod 2, Function.Surjective L ∧
      (∀ g h, L (product g h) = L g + L h) ∧
      ∀ g h, L g = L h ↔ Nonempty (g.BasedHomotopy h)) ∧
    ∀ (b : Rim 3) (g h : T ℝ b n), Nonempty (g.BasedHomotopy h)

end IndexGeometry.TOP05.ClassicalGroups
