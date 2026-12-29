import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.OrthogonalCoordinates
import Mathlib.Geometry.Manifold.Instances.Sphere

/-! AN16 C05-01, lines 16759–16767. The chart indexed by c has pole c
and center -c. Its Euclidean model is cᗮ. Reflection across (c-v)ᗮ
sends c to v and varies smoothly away from the pole. Thus a fixed
orthonormal basis of cᗮ gives the moving offset coordinates. -/
noncomputable section
open JointExpansions.AN19 Metric
open scoped ContDiff
namespace JointExpansions.AN16

def angularParam {n : ℕ} (c : Direction n) (x : perp c) : Direction n :=
  (stereographic (norm_eq_of_mem_sphere c)).symm x

def Expected.angularParamType := {n : ℕ} → (c : Direction n) → perp c → Direction n

def offsetFrame {n : ℕ} (c v : Direction n) : perp c ≃ₗᵢ[ℝ] perp v :=
  let A := (Submodule.span ℝ {c.val - v.val}).orthogonal.reflection
  have h : A c.val = v.val := Submodule.reflection_sub
    ((norm_eq_of_mem_sphere c).trans (norm_eq_of_mem_sphere v).symm)
  have hm : (perp c).map A.toLinearEquiv.toLinearMap = perp v := by
    unfold perp
    rw [Submodule.map_orthogonal_equiv, Submodule.map_span, Set.image_singleton]
    change (Submodule.span ℝ {A c.val}).orthogonal = _
    rw [h]
  (A.submoduleMap (perp c)).trans (LinearIsometryEquiv.ofEq _ _ hm)

def Expected.offsetFrameType :=
  {n : ℕ} → (c v : Direction n) → perp c ≃ₗᵢ[ℝ] perp v

/-- Test on a finite open cover with compact closures inside the pole charts.
The test receives the closed angular sets in Euclidean coordinates. -/
def onAngularCover {n : ℕ} (P : (c : Direction n) → Set (perp c) → Prop) : Prop :=
  ∃ t : Finset (Direction n), ∃ U : Direction n → Set (Direction n),
    (∀ v, ∃ c ∈ t, v ∈ U c) ∧
    ∀ c ∈ t, IsOpen (U c) ∧ IsCompact (closure (U c)) ∧ c ∉ closure (U c) ∧
      P c (angularParam c ⁻¹' closure (U c))

def Expected.onAngularCoverType :=
  {n : ℕ} → ((c : Direction n) → Set (perp c) → Prop) → Prop

/-- The total derivative on the product includes all mixed derivatives.
Order zero bounds the values themselves. -/
def offsetSchwartzOn {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (K : Set A) (f : A × B → ℂ) : Prop :=
  (∀ x ∈ K, ∀ y, ContDiffAt ℝ ∞ f (x, y)) ∧
  ∀ k N : ℕ, ∃ C : ℝ, ∀ x ∈ K, ∀ y : B,
    (1 + ‖y‖) ^ N * ‖iteratedFDeriv ℝ k f (x, y)‖ ≤ C

def Expected.offsetSchwartzOnType :=
  {A B : Type} → [NormedAddCommGroup A] → [NormedSpace ℝ A] →
    [NormedAddCommGroup B] → [NormedSpace ℝ B] → Set A → (A × B → ℂ) → Prop

def hyperplaneChart {n : ℕ} (g : Direction n → ℝ → ℂ) (c : Direction n)
    (p : perp c × ℝ) : ℂ := g (angularParam c p.1) p.2

def Expected.hyperplaneChartType :=
  {n : ℕ} → (Direction n → ℝ → ℂ) → (c : Direction n) → perp c × ℝ → ℂ

def lineChart {n : ℕ} (g : (v : Direction n) → perp v → ℂ) (c : Direction n)
    (p : perp c × perp c) : ℂ :=
  let v := angularParam c p.1
  g v (offsetFrame c v p.2)

def Expected.lineChartType :=
  {n : ℕ} → ((v : Direction n) → perp v → ℂ) → (c : Direction n) → perp c × perp c → ℂ

def smoothHyperplaneData {n : ℕ} (g : Direction n → ℝ → ℂ) : Prop :=
  onAngularCover fun c K => ∀ x ∈ K, ∀ y, ContDiffAt ℝ ∞ (hyperplaneChart g c) (x, y)

def smoothLineData {n : ℕ} (g : (v : Direction n) → perp v → ℂ) : Prop :=
  onAngularCover fun c K => ∀ x ∈ K, ∀ y, ContDiffAt ℝ ∞ (lineChart g c) (x, y)

def uniformSchwartzHyperplane {n : ℕ} (g : Direction n → ℝ → ℂ) : Prop :=
  onAngularCover fun c K => offsetSchwartzOn K (hyperplaneChart g c)

def uniformSchwartzLine {n : ℕ} (g : (v : Direction n) → perp v → ℂ) : Prop :=
  onAngularCover fun c K => offsetSchwartzOn K (lineChart g c)

def uniformCompactHyperplane {n : ℕ} (g : Direction n → ℝ → ℂ) : Prop :=
  ∃ r : ℝ, 0 ≤ r ∧ ∀ v s, r < |s| → g v s = 0

def uniformCompactLine {n : ℕ} (g : (v : Direction n) → perp v → ℂ) : Prop :=
  ∃ r : ℝ, 0 ≤ r ∧ ∀ v (y : perp v), r < ‖y‖ → g v y = 0

def Expected.smoothHyperplaneDataType := {n : ℕ} → (Direction n → ℝ → ℂ) → Prop
def Expected.smoothLineDataType := {n : ℕ} → ((v : Direction n) → perp v → ℂ) → Prop
def Expected.uniformSchwartzHyperplaneType := Expected.smoothHyperplaneDataType
def Expected.uniformSchwartzLineType := Expected.smoothLineDataType
def Expected.uniformCompactHyperplaneType := Expected.smoothHyperplaneDataType
def Expected.uniformCompactLineType := Expected.smoothLineDataType

end JointExpansions.AN16
