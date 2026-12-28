import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.ResolventRange

noncomputable section
namespace Specs.FourVolumeAnalysis.AN09
universe u

def yosidaType := ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X],
  Set (X × X) → ℝ → X → X

def yosida {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (B : Set (X × X)) (h : ℝ) (x : X) : X :=
  h⁻¹ • (x - resolvent B h x)

def yosida_memType : Prop :=
  ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] {B : Set (X × X)},
    MAccretive B → ∀ {h : ℝ}, 0 < h → ∀ x : X, (resolvent B h x, yosida B h x) ∈ B

def norm_yosida_leType : Prop :=
  ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] {B : Set (X × X)},
    MAccretive B → ∀ {h : ℝ}, 0 < h → ∀ {x a : X}, (x,a) ∈ B → ‖yosida B h x‖ ≤ ‖a‖

def yosida_lipschitzType : Prop :=
  ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] {B : Set (X × X)},
    MAccretive B → ∀ {h : ℝ}, 0 < h → ∀ x y : X,
      ‖yosida B h x - yosida B h y‖ ≤ (2 / h) * ‖x - y‖

def yosida_inverse_iffType : Prop :=
  ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] {B : Set (X × X)},
    MAccretive B → ∀ {h t : ℝ}, 0 < h → 0 < t → ∀ z x : X,
      z = x + t • yosida B h x ↔
      x = (h+t)⁻¹ • (h • z + t • resolvent B (h+t) z)

def yosida_mAccretiveType : Prop :=
  ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] {B : Set (X × X)},
    MAccretive B → ∀ {h : ℝ}, 0 < h → MAccretive {p : X × X | p.2 = yosida B h p.1}

end Specs.FourVolumeAnalysis.AN09
