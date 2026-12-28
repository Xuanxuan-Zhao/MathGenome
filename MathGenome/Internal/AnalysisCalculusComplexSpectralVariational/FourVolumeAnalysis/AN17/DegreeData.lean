import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.Forms
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.DegreeData

noncomputable section
namespace FourVolumeAnalysis.AN17.Brouwer
open _root_.D04
open Forms
open scoped ContDiff

variable {n : ℕ}

/-- Ambient representatives of maps on the closure of a bounded open set. -/
def admissible (F : E n → E n) (U : Set (E n)) (y : E n) : Prop :=
  IsOpen U ∧ Bornology.IsBounded U ∧ ContinuousOn F (closure U) ∧ y ∉ F '' frontier U

def boundaryDistance (F : E n → E n) (U : Set (E n)) (y : E n) : ℝ :=
  Metric.infDist y (F '' frontier U)

/-- The coordinate half-widths may vary independently. -/
def centeredBox (y : E n) (r : Fin n → ℝ) : Set (E n) :=
  {z | ∀ i, |z i - y i| < r i}

/-- A common bound strictly below the tolerance expresses the strict uniform estimate. -/
def approximation (F : E n → E n) (U : Set (E n)) (δ : ℝ) (G : E n → E n) : Prop :=
  (∃ V, IsOpen V ∧ closure U ⊆ V ∧ ContDiffOn ℝ ∞ G V) ∧
  ∃ ε : ℝ, ε < δ ∧ ∀ x ∈ closure U, ‖G x - F x‖ ≤ ε

def testForm (y : E n) (δ : ℝ) (form : field n n) : Prop :=
  smooth form ∧ integral Set.univ form = 1 ∧
  ∃ r : Fin n → ℝ, (∀ i, 0 < r i) ∧ tsupport form ⊆ centeredBox y r ∧
    centeredBox y r ⊆ Metric.ball y δ

def choice (F : E n → E n) (U : Set (E n)) (y : E n)
    (G : E n → E n) (form : field n n) : Prop :=
  admissible F U y ∧ 1 ≤ n ∧ U.Nonempty ∧
  approximation F U (boundaryDistance F U y / 4) G ∧
  testForm y (boundaryDistance F U y / 4) form

def choiceIntegral (U : Set (E n)) (G : E n → E n) (form : field n n) : ℝ :=
  integral U (pullback G form)

/-- Conditions on integer assignments, including invariance under a change of
representative outside the closure and the two exceptional cases. -/
def conventions (D : (E n → E n) → Set (E n) → E n → ℤ) : Prop :=
  (∀ F U y, admissible F U y → ∀ H, Set.EqOn F H (closure U) → D F U y = D H U y) ∧
  (∀ F y, D F ∅ y = 0) ∧
  (n = 0 → ∀ F U y, admissible F U y → U.Nonempty → D F U y = 1)

end FourVolumeAnalysis.AN17.Brouwer
