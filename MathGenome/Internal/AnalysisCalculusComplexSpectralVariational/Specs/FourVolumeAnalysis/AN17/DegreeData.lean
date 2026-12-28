import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.Forms
import Mathlib.Topology.MetricSpace.HausdorffDistance

noncomputable section
namespace Specs.FourVolumeAnalysis.AN17.Brouwer
open _root_.D04
open Forms
open scoped ContDiff

def admissibleType := {n : ℕ} → (E n → E n) → Set (E n) → E n → Prop
def admissibleValue : admissibleType := fun F U y =>
  IsOpen U ∧ Bornology.IsBounded U ∧ ContinuousOn F (closure U) ∧ y ∉ F '' frontier U

def boundaryDistanceType := {n : ℕ} → (E n → E n) → Set (E n) → E n → ℝ
def boundaryDistanceValue : boundaryDistanceType := fun F U y =>
  Metric.infDist y (F '' frontier U)

def centeredBoxType := {n : ℕ} → E n → (Fin n → ℝ) → Set (E n)
def centeredBoxValue : centeredBoxType := fun y r => {z | ∀ i, |z i - y i| < r i}

def approximationType := {n : ℕ} → (E n → E n) → Set (E n) → ℝ → (E n → E n) → Prop
def approximationValue : approximationType := fun F U δ G =>
  (∃ V, IsOpen V ∧ closure U ⊆ V ∧ ContDiffOn ℝ ∞ G V) ∧
  ∃ ε : ℝ, ε < δ ∧ ∀ x ∈ closure U, ‖G x - F x‖ ≤ ε

def testFormType := {n : ℕ} → E n → ℝ → fieldValue n n → Prop
def testFormValue : testFormType := fun y δ form =>
  smoothValue form ∧ integralValue Set.univ form = 1 ∧
  ∃ r : Fin _ → ℝ, (∀ i, 0 < r i) ∧ tsupport form ⊆ centeredBoxValue y r ∧
    centeredBoxValue y r ⊆ Metric.ball y δ

def choiceType :=
  {n : ℕ} → (E n → E n) → Set (E n) → E n → (E n → E n) → fieldValue n n → Prop
def choiceValue : choiceType := fun {n} F U y G form =>
  admissibleValue F U y ∧ 1 ≤ n ∧ U.Nonempty ∧
  approximationValue F U (boundaryDistanceValue F U y / 4) G ∧
  testFormValue y (boundaryDistanceValue F U y / 4) form

def choiceIntegralType := {n : ℕ} → Set (E n) → (E n → E n) → fieldValue n n → ℝ
def choiceIntegralValue : choiceIntegralType := fun U G form =>
  integralValue U (pullbackValue G form)

def conventionsType := {n : ℕ} → ((E n → E n) → Set (E n) → E n → ℤ) → Prop
def conventionsValue : conventionsType := fun {n} D =>
  (∀ F U y, admissibleValue F U y → ∀ H, Set.EqOn F H (closure U) → D F U y = D H U y) ∧
  (∀ F y, D F ∅ y = 0) ∧
  (n = 0 → ∀ F U y, admissibleValue F U y → U.Nonempty → D F U y = 1)

end Specs.FourVolumeAnalysis.AN17.Brouwer
