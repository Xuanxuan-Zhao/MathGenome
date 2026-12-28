import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.D03_07
import Mathlib.Data.Nat.Find

noncomputable section
namespace Specs.FourVolumeAnalysis.AN09
universe u

def EulerPartitionType := (ℕ → ℝ) → ℕ → ℝ → Prop
def EulerPartition (t : ℕ → ℝ) (N : ℕ) (b : ℝ) : Prop :=
  EulerGrid t N ∧ t N = b

def eulerMeshType := (ℕ → ℝ) → ℕ → ℝ
def eulerMesh (t : ℕ → ℝ) : ℕ → ℝ :=
  Nat.rec 0 (fun i d => max d (t (i+1) - t i))

def eulerIndexType := (ℕ → ℝ) → ℕ → ℝ → ℕ
def eulerIndex (t : ℕ → ℝ) (N : ℕ) (r : ℝ) : ℕ :=
  Nat.findGreatest (fun i => t i ≤ r) N

def eulerStepType := ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X],
  Set (X × X) → X → (ℕ → ℝ) → ℕ → ℝ → X
def eulerStep {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (B : Set (X × X)) (x : X) (t : ℕ → ℝ) (N : ℕ) (r : ℝ) : X :=
  eulerValue B x t (eulerIndex t N r)

def eulerLinearType := ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X],
  Set (X × X) → X → (ℕ → ℝ) → ℕ → ℝ → X
def eulerLinear {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (B : Set (X × X)) (x : X) (t : ℕ → ℝ) (N : ℕ) (r : ℝ) : X :=
  let i := eulerIndex t N r
  if i < N then
    let w := (r - t i) / (t (i+1) - t i)
    (1-w) • eulerValue B x t i + w • eulerValue B x t (i+1)
  else eulerValue B x t i

def euler_step_comparisonType : Prop :=
  ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] {B : Set (X × X)},
  MAccretive B → ∀ {x a : X}, (x,a) ∈ B →
  ∀ {t : ℕ → ℝ} {N : ℕ} {b : ℝ}, EulerPartition t N b →
  ∀ {s : ℕ → ℝ} {M : ℕ}, EulerPartition s M b →
  ∀ r ∈ Set.Icc (0:ℝ) b,
    ‖eulerStep B x t N r - eulerStep B x s M r‖ ≤
      ‖a‖ * Real.sqrt ((eulerMesh t N + eulerMesh s M)^2 + b * (eulerMesh t N + eulerMesh s M))

def euler_step_modulusType : Prop :=
  ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] {B : Set (X × X)},
  MAccretive B → ∀ {x a : X}, (x,a) ∈ B →
  ∀ {t : ℕ → ℝ} {N : ℕ} {b : ℝ}, EulerPartition t N b →
  ∀ r ∈ Set.Icc (0:ℝ) b, ∀ q ∈ Set.Icc (0:ℝ) b,
    ‖eulerStep B x t N r - eulerStep B x t N q‖ ≤ ‖a‖ * (|r-q| + eulerMesh t N)

def euler_linear_errorType : Prop :=
  ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] {B : Set (X × X)},
  MAccretive B → ∀ {x a : X}, (x,a) ∈ B →
  ∀ {t : ℕ → ℝ} {N : ℕ} {b : ℝ}, EulerPartition t N b →
  ∀ r ∈ Set.Icc (0:ℝ) b,
    ‖eulerLinear B x t N r - eulerStep B x t N r‖ ≤ ‖a‖ * eulerMesh t N

def euler_step_contractionType : Prop :=
  ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] {B : Set (X × X)},
  MAccretive B → ∀ {t : ℕ → ℝ} {N : ℕ} {b : ℝ}, EulerPartition t N b →
  ∀ r ∈ Set.Icc (0:ℝ) b, ∀ x y : X,
    ‖eulerStep B x t N r - eulerStep B y t N r‖ ≤ ‖x-y‖

def euler_linear_contractionType : Prop :=
  ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] {B : Set (X × X)},
  MAccretive B → ∀ {t : ℕ → ℝ} {N : ℕ} {b : ℝ}, EulerPartition t N b →
  ∀ r ∈ Set.Icc (0:ℝ) b, ∀ x y : X,
    ‖eulerLinear B x t N r - eulerLinear B y t N r‖ ≤ ‖x-y‖

end Specs.FourVolumeAnalysis.AN09
