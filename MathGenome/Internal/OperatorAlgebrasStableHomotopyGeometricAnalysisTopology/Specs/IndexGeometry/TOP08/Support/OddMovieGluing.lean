import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.MonomorphismObstruction

noncomputable section
open scoped unitInterval Topology
namespace IndexGeometry.TOP08.OddMovieSpec
open MonoSpec JointTopology.Homotopy.HObCo.Spec

abbrev Space (k : ℕ) := ↥(P202.Cellular.Sphere (k+1))
def half : I := ⟨1/2, by constructor <;> norm_num⟩
def quarter : I := ⟨1/4, by constructor <;> norm_num⟩
def late : I := ⟨3/4, by constructor <;> norm_num⟩
def τ (t : I) : I := Set.projIcc 0 1 zero_le_one (2*t.val-1)

def base {k : ℕ} {B : Type} [TopologicalSpace B] (f : C(Movie k,B)) : C(Movie k,B) :=
  ⟨fun y => f (τ y.1,y.2), f.continuous.comp
    ((continuous_projIcc.comp (by fun_prop : Continuous fun y : Movie k =>
      2*y.1.val-1)).prodMk continuous_snd)⟩

def paired : Prop :=
  ∀ r : ℕ, let k := r+2
  ∀ {E B : Type} [TopologicalSpace E] [TopologicalSpace B]
    (p : C(E,B)) (f : C(Movie k,B)) (z : Space k) (G H₀ H₁ : Movie k → E),
    ContinuousOn G {(half,z)}ᶜ → (∀ y, p (G y) = f (0,y.2)) →
    Continuous H₀ → ContinuousOn H₁ {(half,z)}ᶜ →
    (∀ y, p (H₀ y) = f y) → (∀ y, p (H₁ y) = f y) →
    (∀ x, H₀ (0,x) = G (1,x)) → (∀ x, H₁ (0,x) = G (1,x)) →
    let i : Movie k := (late,z)
    let P : Set (Movie k) := {(quarter,z),i}
    let g := base f
    P.Finite ∧ Disjoint P {y | Ends y} ∧
    ∃ (s₀ s₁ : LiftOn g p {y | Ends y}) (u₀ u₁ : LiftOn g p Pᶜ),
      Extends s₀ u₀ ∧ Extends s₁ u₁ ∧
      (∀ x, s₀.map ⟨(0,x),Or.inl rfl⟩ = G (0,x)) ∧
      (∀ x, s₁.map ⟨(0,x),Or.inl rfl⟩ = G (0,x)) ∧
      (∀ x, s₀.map ⟨(1,x),Or.inr rfl⟩ = H₀ (1,x)) ∧
      (∀ x, s₁.map ⟨(1,x),Or.inr rfl⟩ = H₁ (1,x)) ∧
      (∃ U ∈ 𝓝 i, ∃ w : LiftOn g p U, Extends w u₀) ∧
      (∀ x : P, x.val ≠ i → ∀ᶠ y in 𝓝 x.val, ∀ hy : y ∈ Pᶜ,
        u₀.map ⟨y,hy⟩ = u₁.map ⟨y,hy⟩) ∧
      (∀ᶠ y in 𝓝 i, ∀ hy : y ∈ Pᶜ, u₁.map ⟨y,hy⟩ = H₁ (τ y.1,y.2))

end IndexGeometry.TOP08.OddMovieSpec
