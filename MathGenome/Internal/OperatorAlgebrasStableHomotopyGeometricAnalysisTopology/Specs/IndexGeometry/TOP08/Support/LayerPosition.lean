import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.LayerRemoval
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.RelativePosition

noncomputable section
namespace IndexGeometry.TOP08.LayerPosition
open JointTopology HandleData MorseData SideMorse Crossing TestSphere Set Filter Topology
open scoped Manifold ContDiff
variable {d q r i j : ℕ} {R : Region.{0} d} {J : Height R} {b : ℝ}

structure Model (J : Height R) (b : ℝ) where
  M : GEO12.Manifold
  dim : M.dim = d
  boundary : M.model.boundary M = ∅
  inc : C(M,R.W.X)
  emb : IsEmbedding inc
  image : range inc = level J.h b
  compare : ∀ z, matchesAt (charts M.presentation) (charts R.W.smooth) inc z

def Regular (F : Sheet R (j+1) q) (T : Sheet R (q+1) j) : Prop :=
  ∀ t, axis T t ∈ range (axis F) →
    ∃ e : Coordinates q, Chart e ∧ t = e.symm 0 ∧
    ∃ X : V q → V q,
      (∀ᶠ u in 𝓝 (0 : V q), ∃ p, F p = axis T (e.symm u) ∧ X u = p.2.val) ∧
      Function.Surjective (fderiv ℝ X 0)

def Act (I : Isotopy J b) (T U : Sheet R i j) :=
  ∀ p, ∃ x : level J.h b, x.val = T p ∧ (I.move (x,1)).val = U p

def Supported (I : Isotopy J b) (A : Set R.W.X) :=
  ∃ K : Set R.W.X, IsCompact K ∧ K ⊆ level J.h b ∧ Disjoint K A ∧
    ∀ x : level J.h b, x.val ∉ K → ∀ t, I.move (x,t) = x

def Axes (W : Window J q j) := ⋃ T ∈ W.nextFeet, range (axis T)

def upperType : Prop :=
  ∀ {d q r : ℕ} {R : Region.{0} d} {J : Height R} (W : Window J q (r+1)),
    6 ≤ d+1 → 2 ≤ q → q+4 ≤ d+1 → q+(r+2) = d+1 → ConnectedEnds R → IncomingIso R →
    ∀ F ∈ W.faces, Model J W.b →
    ∃ I : Isotopy J W.b, Supported I ∅ ∧ ∀ T ∈ W.nextFeet,
      ∃ U, Act I T U ∧ Marked J W.b U ∧ ∀ G ∈ W.faces, Regular G U

def extraType : Prop :=
  ∀ {d q r : ℕ} {R : Region.{0} d} {J : Height R} (W : Window J q (r+1)),
    6 ≤ d+1 → 2 ≤ q → q+4 ≤ d+1 → q+(r+2) = d+1 → ConnectedEnds R → IncomingIso R →
    ∀ F ∈ W.faces, Model J W.b → ∀ T : Sheet R (q+1) (r+1), Marked J W.b T →
    Disjoint (range (axis T)) (Axes W) →
    ∃ I : Isotopy J W.b, Supported I (Axes W) ∧
      ∃ U, Act I T U ∧ Marked J W.b U ∧ ∀ G ∈ W.faces, Regular G U

structure AxisModel (D : Model J b) (T : Sheet R (i+1) j) extends PositionSpec.Stratum D.M where
  dim : domain.dim = i
  param : domain ≃ₜ HandleData.Sphere (i+1)
  compare : ∀ z, matchesAt (charts domain.presentation) (ambient Subtype.val) param z
  center : ∀ x, D.inc (incl x) = axis T (param x)

def transferType : Prop :=
  ∀ {d q j : ℕ} {R : Region.{0} d} {J : Height R} {b : ℝ} (D : Model J b)
    (F : Sheet R (j+1) q) (T : Sheet R (q+1) j), q+j = d →
    Marked J b F → Marked J b T → ∀ (B : AxisModel D F) (A : AxisModel D T),
    Regular F T ↔ ∀ x, PositionSpec.transverse A.domain D.M A.incl B.toStratum x

def shiftType : Prop :=
  ∀ {d : ℕ} {R : Region.{0} d} {J : Height R} {b : ℝ} (D : Model J b)
    (f g : ℝ × D.M → D.M) (K : Set D.M),
    ContMDiff (𝓘(ℝ,ℝ).prod D.M.model) D.M.model ∞ f →
    ContMDiff (𝓘(ℝ,ℝ).prod D.M.model) D.M.model ∞ g →
    (∀ z, f (0,z) = z) →
    (∀ t : unitInterval, ∀ z, g (t.val,f (t.val,z)) = z ∧ f (t.val,g (t.val,z)) = z) →
    IsCompact K → (∀ t : unitInterval, ∀ z ∉ K, f (t.val,z) = z) →
    ∃ I : Isotopy J b, (∀ t : unitInterval, ∀ z, ∀ x : level J.h b, x.val = D.inc z →
      (I.move (x,t)).val = D.inc (f (t.val,z)) ∧
      ∀ y : level J.h b, y.val = D.inc (g (t.val,z)) → I.move (y,t) = x) ∧
      ∀ x : level J.h b, x.val ∉ D.inc '' K → ∀ t, I.move (x,t) = x

def markedType : Prop :=
  ∀ {d i j : ℕ} {R : Region.{0} d} {J : Height R} {b : ℝ} (I : Isotopy J b)
    (T : Sheet R i j), Marked J b T → ∃ U, Act I T U ∧ Marked J b U

end IndexGeometry.TOP08.LayerPosition
