import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ASDObstruction

noncomputable section
open scoped Manifold ContDiff Matrix Topology
namespace IndexGeometry.GEO12.ASD.Moduli
open Geometry Gauge Obstruction
set_option maxHeartbeats 2000000
variable {M : Manifold} {r : ℕ} {G : StructureGroup r}
  (B : Principal M G) (g : RiemannianMetric M) (o : Orientation M)
  (dim : M.dim = 4) (A : Loc M r 1)
  {U : Submodule ℝ (Loc M r 0)} {V : Submodule ℝ (Loc M r 1)}
  {W : Submodule ℝ (Loc M r 2)}

def Carries (b c : Loc M r 1) (σ : M → M → Mat r) :=
  (∀ i, SmoothMatrix (B.patch i) (σ i) ∧ ∀ x ∈ B.patch i, σ i x ∈ G.carrier ∧
    ∀ v, transform (b i) (σ i) x v = part (c i) x v) ∧
  ∀ i j x, x ∈ B.patch i ∩ B.patch j → σ j x = (B.t i j x)ᴴ * σ i x * B.t i j x

def Central :=
  ∀ σ, Stabilizes B A σ → ∀ i x, x ∈ B.patch i → ∀ z ∈ G.carrier, z * σ i x = σ i x * z

variable {P : ChartPartition M} {p : ℝ}
  (T : V →ₗ[ℝ] W) (S : V →ₗ[ℝ] U) (Q : W →ₗ[ℝ] V)
  (X : Completion g P G V (wOne g A P p G)) (Y : Completion g P G W (lp g P p G))

abbrev Params := (LinearMap.ker T ⊓ LinearMap.ker S).map X.inc
abbrev Obstructions := (LinearMap.ker Q).map Y.inc

local notation "J" => Params g A T S X
local notation "K" => Obstructions g Q Y

/-- Smooth parametrization in relative Coulomb gauge. The inverse on the slice
is the restriction of a continuous linear map. -/
structure Chart where
  radius : ℝ
  positive : 0 < radius
  a : J → V
  κ : J → K
  proj : X.space.E →L[ℝ] J
  base : a 0 = 0
  smooth : ContDiffOn ℝ ∞ (fun h => X.inc (a h)) (Metric.ball 0 radius)
  joint : ∀ i (c : M) (j : Fin M.dim) (l m : Fin r),
    let e := extChartAt M.model c
    ContDiffOn ℝ ∞ (fun y : J × Model M =>
      part ((a y.1).val i) (e.symm y.2) (chartFrame c (e.symm y.2) j) l m)
      (Metric.ball 0 radius ×ˢ (e.target ∩ e.symm ⁻¹' B.patch i))
  obstruction : ContDiffOn ℝ ∞ κ (Metric.ball 0 radius)
  zero : κ 0 = 0
  derivative : HasFDerivAt κ (0 : J →L[ℝ] K) 0
  graph : ∀ h, ‖h‖ < radius → proj (X.inc (a h)) = h ∧ S (a h) = 0 ∧
    (κ h = 0 ↔ AntiSelfDual B g o dim (A + (a h).val))
  cover : ∃ R : Set X.space.E, IsOpen R ∧ 0 ∈ R ∧
    ∀ b : V, X.inc b ∈ R → S b = 0 → AntiSelfDual B g o dim (A + b.val) →
      ‖proj (X.inc b)‖ < radius ∧ a (proj (X.inc b)) = b
  action : ∀ σ, Stabilizes B A σ →
    ∃ (u : J ≃ₗᵢ[ℝ] J) (w : K ≃ₗᵢ[ℝ] K),
      (∀ b c : V, ∀ h : J, X.inc b = h.val → X.inc c = (u h).val → Conj B σ b.val c.val) ∧
      (∀ b c : W, ∀ h : K, Y.inc b = h.val → Y.inc c = (w h).val → Conj B σ b.val c.val) ∧
      ∀ h, ‖h‖ < radius → Conj B σ (a h).val (a (u h)).val ∧ κ (u h) = w (κ h)

variable (d : Chart B g o dim A T S Q X Y)

def Orbit (h k : J) :=
  ∃ σ, Stabilizes B A σ ∧ ∃ b c : V, X.inc b = h.val ∧ X.inc c = k.val ∧ Conj B σ b.val c.val

def Equivalent (h k : J) :=
  ∃ σ, Carries B (A + (d.a h).val) (A + (d.a k).val) σ

/-- A local inverse on the space of ASD connections (before passing to
orbits), and the precise identifications among parameters. -/
def QuotientChart :=
  ∃ δ : ℝ, 0 < δ ∧ δ ≤ d.radius ∧
    (∃ R : Set X.space.E, IsOpen R ∧ 0 ∈ R ∧ ∃ f : X.space.E → J, f 0 = 0 ∧
      ContDiffOn ℝ ∞ f R ∧ ∀ b : V, X.inc b ∈ R → AntiSelfDual B g o dim (A + b.val) →
        ‖f (X.inc b)‖ < δ ∧ d.κ (f (X.inc b)) = 0 ∧
        ∃ σ, Carries B (A + b.val) (A + (d.a (f (X.inc b))).val) σ) ∧
    (∀ h k, ‖h‖ < δ → ‖k‖ < δ → d.κ h = 0 → d.κ k = 0 →
      (Equivalent B g o dim A T S Q X Y d h k ↔ Orbit B g A T S X h k)) ∧
    (Central B A → LinearMap.ker Q = ⊥ →
      Module.finrank ℝ J = Module.finrank ℝ (LinearMap.ker T ⊓ LinearMap.ker S : Submodule ℝ V) ∧
      (∀ h, ‖h‖ < δ → AntiSelfDual B g o dim (A + (d.a h).val)) ∧
      ∀ h k, ‖h‖ < δ → ‖k‖ < δ → (Equivalent B g o dim A T S Q X Y d h k ↔ h = k))

def result : Prop :=
  ∀ {M : Manifold}, Closed M → ∀ {r : ℕ} {G : StructureGroup r}
    (B : Principal M G) (g : RiemannianMetric M) (o : Orientation M)
    (dim : M.dim = 4) (A : Loc M r 1), AntiSelfDual B g o dim A →
    ∃ (U : Submodule ℝ (Loc M r 0)) (V : Submodule ℝ (Loc M r 1))
      (W : Submodule ℝ (Loc M r 2)) (D : U →ₗ[ℝ] V) (T : V →ₗ[ℝ] W)
      (S : V →ₗ[ℝ] U) (Q : W →ₗ[ℝ] V),
      Operators B g o dim A D T S Q ∧ Symbols B g o dim D T S ∧
      Descent (LinearMap.ker D) ⊥ (LinearMap.ker D) ∧
      Descent (LinearMap.ker T) (LinearMap.range D) (LinearMap.ker T ⊓ LinearMap.ker S) ∧
      Descent ⊤ (LinearMap.range T) (LinearMap.ker Q) ∧
      ∀ (P : ChartPartition M) (p : ℝ), 2 < p → p < 4 →
      ∃ (X : Completion g P G V (wOne g A P p G)) (Y : Completion g P G W (lp g P p G))
        (d : Chart B g o dim A T S Q X Y), QuotientChart B g o dim A T S Q X Y d

end IndexGeometry.GEO12.ASD.Moduli
