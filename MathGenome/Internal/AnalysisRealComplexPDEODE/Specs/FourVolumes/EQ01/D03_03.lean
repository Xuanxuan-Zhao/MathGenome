import Mathlib.Analysis.Calculus.Deriv.MeanValue

open Set Filter Topology
namespace FourVolumes.EQ01.D03_03.Spec

/- Fields are indexed pointwise so no uniform differentiability in space is
required. The index can include components. Time jets are interior derivative
towers with initial traces. -/
def Tower {X E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℝ) (n : ℕ) (U : ℕ → ℝ → X → E) : Prop :=
  (∀ k < n, ∀ t ∈ Ioo 0 T, ∀ x, HasDerivAt (fun r => U k r x) (U (k+1) t x) t) ∧
  ∀ k ≤ n, ∀ x, Tendsto (fun t => U k t x) (𝓝[>] 0) (𝓝 (U k 0 x))

/-- The fixed spatial action can include restriction and evaluation of
spatial derivatives. Its time derivatives and traces commute through order j
exactly in the sense that applying it to the jets gives a tower. -/
def Interior : Prop :=
  ∀ {X Y E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℝ) (_ : 0 < T) (d j : ℕ) (_ : d = 1 ∨ d = 2)
    (i : Y → X) (L : (X → E) → Y → E)
    (U : ℕ → ℝ → X → E) (F : ℕ → ℝ → Y → E),
    Tower T (j+d) U → Tower T j F → Tower T j (fun k t => L (U k t)) →
    (∀ t ∈ Ioo 0 T, ∀ y, U d t (i y) + L (U 0 t) y = F 0 t y) →
    ∀ y, U (j+d) 0 (i y) = F j 0 y - L (U j 0) y

def Boundary : Prop :=
  ∀ {X Y E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (T : ℝ) (_ : 0 < T) (j : ℕ) (B : (X → E) → Y → G)
    (U : ℕ → ℝ → X → E) (H : ℕ → ℝ → Y → G),
    Tower T j U → Tower T j H → Tower T j (fun k t => B (U k t)) →
    (∀ t ∈ Ioo 0 T, B (U 0 t) = H 0 t) →
    B (U j 0) = H j 0

/-- Only pointwise Dirichlet and initial traces of u. The equation and
derivatives are required strictly inside the cylinder. -/
def Heat : Prop :=
  ∀ (T : ℝ) (_ : 0 < T) (u ut us uss : ℝ → ℝ → ℝ),
    (∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo 0 T,
      HasDerivAt (u s) (ut s t) t ∧
      HasDerivAt (fun x => u x t) (us s t) s ∧
      HasDerivAt (fun x => us x t) (uss s t) s ∧ ut s t = uss s t) →
    (∀ s ∈ Ioo (0 : ℝ) 1, Tendsto (u s) (𝓝[>] 0) (𝓝 (s*(1-s)))) →
    ∀ e : ℝ, e = 0 ∨ e = 1 →
    (∀ t ∈ Ioo 0 T, Tendsto (fun s => u s t) (𝓝[Ioo 0 1] e) (𝓝 0)) →
    ∀ A C : ℝ,
    Tendsto (fun p : ℝ × ℝ => ut p.1 p.2) (𝓝[Ioo 0 1] e ×ˢ 𝓝[>] 0) (𝓝 A) →
    Tendsto (fun p : ℝ × ℝ => uss p.1 p.2) (𝓝[Ioo 0 1] e ×ˢ 𝓝[>] 0) (𝓝 C) →
    False

end FourVolumes.EQ01.D03_03.Spec
