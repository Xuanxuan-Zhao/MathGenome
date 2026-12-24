import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Normal
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Ultra
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

open Set Filter D12Complex
open scoped Topology

namespace Specs.YeChenExp.NormalUltra

open Specs.YeChenExp.Limits

/-- Chordal uniform convergence with eventual definition on every compact test set. -/
def SphericalCompactConvergesOn (l : Filter ℕ) (O : ℕ → Set ℂ) (D : Set ℂ)
    (F : ℕ → ℂ → Base.Sphere) (G : ℂ → Base.Sphere) : Prop :=
  ∀ K : Set ℂ, IsCompact K → K ⊆ D →
    (∀ᶠ n in l, K ⊆ O n) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in l, ∀ z ∈ K, Base.chordal (G z) (F n z) < ε

def SphericalCompactConvergesOn_type :=
  Filter ℕ → (ℕ → Set ℂ) → Set ℂ → (ℕ → ℂ → Base.Sphere) → (ℂ → Base.Sphere) → Prop

def spherical_ultralimit_of_normal_type : Prop :=
  ∀ (U : FreeUltrafilter) (O : ℕ → Set ℂ) (D : Set ℂ) (f : ℕ → ℂ → ℂ),
    IsDomain D →
    (∀ z ∈ D, ∃ (r : ℝ) (A : Set ℕ), 0 < r ∧
      Metric.closedBall z r ⊆ D ∧ A ∈ freeFilter U ∧
      (∀ n ∈ A, Metric.ball z r ⊆ O n ∧ HolomorphicOn (Metric.ball z r) (f n)) ∧
      Normal.NormalOn (Metric.ball z r) (f '' A)) →
    ∃ G : ℂ → Base.Sphere,
      SphericalCompactConvergesOn (freeFilter U) O D (fun n => sphereFinite ∘ f n) G

def spherical_ultralimit_of_bounded_type : Prop :=
  ∀ (U : FreeUltrafilter) (O : ℕ → Set ℂ) (D : Set ℂ) (f : ℕ → ℂ → ℂ),
    IsDomain D →
    (∀ᶠ n in freeFilter U, HolomorphicOn (O n) (f n)) →
    (∀ K : Set ℂ, IsCompact K → K ⊆ D → ∃ M : ℝ, ∀ᶠ n in freeFilter U,
      K ⊆ O n ∧ ∀ z ∈ K, ‖f n z‖ ≤ M) →
    ∃ G : ℂ → Base.Sphere,
      SphericalCompactConvergesOn (freeFilter U) O D (fun n => sphereFinite ∘ f n) G

def finite_spherical_ultralimit_type : Prop :=
  ∀ (U : FreeUltrafilter) (O : ℕ → Set ℂ) (D : Set ℂ) (f : ℕ → ℂ → ℂ)
    (G : ℂ → Base.Sphere),
    IsDomain D → (∀ᶠ n in freeFilter U, HolomorphicOn (O n) (f n)) →
    SphericalCompactConvergesOn (freeFilter U) O D (fun n => sphereFinite ∘ f n) G →
    ((∀ z ∈ D, G z ≠ sphereInfty) ∧
      HolomorphicConvergesOn (freeFilter U) O D f (scalarFinitePart G)) ∨
      EqOn G (fun _ => sphereInfty) D

def spherical_ultralimit_of_omits_sections_type : Prop :=
  ∀ (U : FreeUltrafilter) (O : ℕ → Set ℂ) (D : Set ℂ) (f : ℕ → ℂ → ℂ)
    (a : Fin 3 → ℕ → ℂ → Base.Sphere) (A : Fin 3 → ℂ → Base.Sphere),
    IsDomain D → (∀ᶠ n in freeFilter U, HolomorphicOn (O n) (f n)) →
    (∀ i, (∀ᶠ n in freeFilter U, PlaneSphereHolomorphicOn (O n) (a i n)) ∧
      SphericalCompactConvergesOn (freeFilter U) O D (a i) (A i)) →
    (∀ z ∈ D, Function.Injective (fun i : Fin 3 => A i z)) →
    (∀ᶠ n in freeFilter U, ∀ z ∈ O n, ∀ i, sphereFinite (f n z) ≠ a i n z) →
    ∃ G : ℂ → Base.Sphere,
      SphericalCompactConvergesOn (freeFilter U) O D (fun n => sphereFinite ∘ f n) G

def spherical_ultralimit_of_omits_triples_type : Prop :=
  ∀ (U : FreeUltrafilter) (O : ℕ → Set ℂ) (D : Set ℂ) (f : ℕ → ℂ → ℂ)
    (a : Fin 3 → ℕ → Base.Sphere) (A : Fin 3 → Base.Sphere),
    IsDomain D → (∀ᶠ n in freeFilter U, HolomorphicOn (O n) (f n)) →
    (∀ K : Set ℂ, IsCompact K → K ⊆ D → ∀ᶠ n in freeFilter U, K ⊆ O n) →
    (∀ i, Tendsto (a i) (freeFilter U) (𝓝 (A i))) → Function.Injective A →
    (∀ᶠ n in freeFilter U, ∀ z ∈ O n, ∀ i, sphereFinite (f n z) ≠ a i n) →
    ∃ G : ℂ → Base.Sphere,
      SphericalCompactConvergesOn (freeFilter U) O D (fun n => sphereFinite ∘ f n) G

def iteratedDeriv_compactConvergesOn_type : Prop :=
  ∀ {ι : Type*} (l : Filter ι) (O : ι → Set ℂ) (D : Set ℂ)
    (f : ι → ℂ → ℂ) (g : ℂ → ℂ),
    HolomorphicConvergesOn l O D f g → ∀ k : ℕ,
    CompactConvergesOn l O D (fun n => iteratedDeriv k (f n)) (iteratedDeriv k g)

def omitted_moving_value_ultralimit_type : Prop :=
  ∀ (U : FreeUltrafilter) (O : ℕ → Set ℂ) (D : Set ℂ) (f : ℕ → ℂ → ℂ)
    (g : ℂ → ℂ) (a : ℕ → ℂ) (b : ℂ),
    IsDomain D → HolomorphicConvergesOn (freeFilter U) O D f g →
    Tendsto a (freeFilter U) (𝓝 b) →
    (∀ᶠ n in freeFilter U, ∀ z ∈ O n, f n z ≠ a n) →
    (∀ z ∈ D, g z ≠ b) ∨ EqOn g (fun _ => b) D

def injective_or_constant_ultralimit_type : Prop :=
  ∀ (U : FreeUltrafilter) (O : ℕ → Set ℂ) (D : Set ℂ) (f : ℕ → ℂ → ℂ)
    (g : ℂ → ℂ),
    IsDomain D → HolomorphicConvergesOn (freeFilter U) O D f g →
    (∀ K : Set ℂ, IsCompact K → K ⊆ D → ∀ᶠ n in freeFilter U, InjOn (f n) K) →
    InjOn g D ∨ ∃ c : ℂ, EqOn g (fun _ => c) D

end Specs.YeChenExp.NormalUltra
