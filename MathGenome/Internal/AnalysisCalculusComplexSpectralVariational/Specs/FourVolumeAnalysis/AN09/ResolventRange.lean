import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.D03_01

noncomputable section
open Filter Topology
namespace Specs.FourVolumeAnalysis.AN09
universe u

def rangeResolventType := ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (B : Set (X × X)) (h : ℝ), shiftRange B h → X

def rangeResolvent {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (B : Set (X × X)) (h : ℝ) (z : shiftRange B h) : X :=
  Classical.choose (show ∃ x a, (x,a) ∈ B ∧ z.val = x + h • a from z.property)

def resolventType := ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X],
  Set (X × X) → ℝ → X → X

/-- The fallback is irrelevant on the range, in particular at all positive
steps for m-accretive graphs. -/
def resolvent {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (B : Set (X × X)) (h : ℝ) (z : X) : X := by
  classical
  exact if hz : z ∈ shiftRange B h then rangeResolvent B h ⟨z,hz⟩ else z

def rangeResolvent_iffType : Prop :=
  ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] {B : Set (X × X)},
  Accretive B → ∀ {h : ℝ}, 0 < h → ∀ (z : shiftRange B h) (x : X),
  rangeResolvent B h z = x ↔ ∃ a, (x,a) ∈ B ∧ z.val = x + h • a

def rangeResolvent_contractionType : Prop :=
  ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] {B : Set (X × X)},
  Accretive B → ∀ {h : ℝ}, 0 < h → NonlinearContraction (rangeResolvent B h)

def shiftRange_stepType : Prop :=
  ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {B : Set (X × X)}, Accretive B → ∀ {s h : ℝ}, 0 < s → shiftRange B s = Set.univ →
    s / 2 < h → shiftRange B h = Set.univ

def mAccretive_of_shiftRangeType : Prop :=
  ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {B : Set (X × X)}, Accretive B → ∀ {s : ℝ}, 0 < s → shiftRange B s = Set.univ →
    MAccretive B

def resolvent_iffType : Prop :=
  ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] {B : Set (X × X)},
  MAccretive B → ∀ {h : ℝ}, 0 < h → ∀ z x : X,
  resolvent B h z = x ↔ ∃ a, (x,a) ∈ B ∧ z = x + h • a

def resolvent_contractionType : Prop :=
  ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] {B : Set (X × X)},
  MAccretive B → ∀ {h : ℝ}, 0 < h → NonlinearContraction (resolvent B h)

def isClosed_of_mAccretiveType : Prop :=
  ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] {B : Set (X × X)},
  MAccretive B → IsClosed B

def norm_resolvent_sub_leType : Prop :=
  ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] {B : Set (X × X)},
  MAccretive B → ∀ {h : ℝ}, 0 < h → ∀ {x a : X}, (x,a) ∈ B →
  ‖resolvent B h x - x‖ ≤ h * ‖a‖

def tendsto_resolventType : Prop :=
  ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] {B : Set (X × X)},
  MAccretive B → ∀ {x : X}, x ∈ closure (graphDomain B) →
  NormConverges (fun h => resolvent B h x) (𝓝[>] 0) x

end Specs.FourVolumeAnalysis.AN09
