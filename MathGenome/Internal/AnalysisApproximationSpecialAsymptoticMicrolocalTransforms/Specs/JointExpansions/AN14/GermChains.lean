import Mathlib.Analysis.Meromorphic.IsolatedZeros
import Mathlib.Analysis.Complex.Basic

open Filter Set Topology
namespace JointExpansions.AN14

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Representatives are indexed by occurrences on the path, even at self-intersections.
The domain may for instance be Ico 0 1. -/
def GermChain (R : (ℂ → E) → ℂ → Prop) (s : Set ℝ) (γ : ℝ → ℂ)
    (F : ℝ → ℂ → E) : Prop :=
  ContinuousOn γ s ∧ ∀ t ∈ s, R (F t) (γ t) ∧
    ∀ᶠ u in 𝓝[s] t, F t =ᶠ[𝓝[≠] (γ u)] F u

def HolChain (s : Set ℝ) (γ : ℝ → ℂ) (F : ℝ → ℂ → E) : Prop :=
  GermChain (AnalyticAt ℂ) s γ F

def MerChain (s : Set ℝ) (γ : ℝ → ℂ) (F : ℝ → ℂ → ℂ) : Prop :=
  GermChain MeromorphicAt s γ F

/-- The approach filter must be nontrivial. The parameter b need not belong to s. -/
def ExtendsAcross (R : (ℂ → E) → ℂ → Prop) (s : Set ℝ) (γ : ℝ → ℂ)
    (F : ℝ → ℂ → E) (b : ℝ) (a : ℂ) : Prop :=
  (𝓝[s ∩ Iio b] b).NeBot ∧ Tendsto γ (𝓝[s ∩ Iio b] b) (𝓝 a) ∧
    ∃ r : ℝ, 0 < r ∧ ∃ f : ℂ → E, (∀ z ∈ Metric.ball a r, R f z) ∧
      ∀ᶠ t in 𝓝[s ∩ Iio b] b, γ t ∈ Metric.ball a r ∧ f =ᶠ[𝓝[≠] (γ t)] F t

/-- none denotes infinity. At removable singularities use the finite limit. -/
noncomputable def sphericalValue (f : ℂ → ℂ) (x : ℂ) : Option ℂ :=
  if meromorphicOrderAt f x < 0 then none else some (limUnder (𝓝[≠] x) f)

namespace Expected

def restrictChain : Prop :=
  ∀ {E : Type} {R : (ℂ → E) → ℂ → Prop} {s d : Set ℝ} {γ : ℝ → ℂ} {F : ℝ → ℂ → E},
    GermChain R s γ F → d ⊆ s → GermChain R d γ F

/-- Includes reversal by t ↦ c - t and arbitrary continuous changes of speed. -/
def reparamChain : Prop :=
  ∀ {E : Type} {R : (ℂ → E) → ℂ → Prop} {s d : Set ℝ} {γ : ℝ → ℂ} {F : ℝ → ℂ → E}
    {φ : ℝ → ℝ}, GermChain R s γ F → ContinuousOn φ d → MapsTo φ d s →
      GermChain R d (γ ∘ φ) (F ∘ φ)

def glueChain : Prop :=
  ∀ {E : Type} {R : (ℂ → E) → ℂ → Prop} {s : Set ℝ} {γ : ℝ → ℂ} {F G : ℝ → ℂ → E}
    {c : ℝ}, GermChain R (s ∩ Iic c) γ F → GermChain R (s ∩ Ici c) γ G →
    (c ∈ s → F c =ᶠ[𝓝[≠] (γ c)] G c) →
    GermChain R s γ (fun t => if t ≤ c then F t else G t)

def holUnique : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {s : Set ℝ} {γ : ℝ → ℂ}
    {F G : ℝ → ℂ → E} {c : ℝ}, IsPreconnected s → HolChain s γ F → HolChain s γ G →
    c ∈ s → F c =ᶠ[𝓝 (γ c)] G c → ∀ t ∈ s, F t =ᶠ[𝓝 (γ t)] G t

/-- Both sides of a local meromorphic identity may themselves be continued expressions. -/
def merIdentity : Prop :=
  ∀ {s : Set ℝ} {γ : ℝ → ℂ} {F G : ℝ → ℂ → ℂ} {c : ℝ},
    IsPreconnected s → MerChain s γ F → MerChain s γ G →
    c ∈ s → F c =ᶠ[𝓝[≠] (γ c)] G c → ∀ t ∈ s, F t =ᶠ[𝓝[≠] (γ t)] G t

def sphericalCongr : Prop :=
  ∀ {f g : ℂ → ℂ} {x : ℂ}, f =ᶠ[𝓝[≠] x] g → sphericalValue f x = sphericalValue g x

def sphericalFinite : Prop :=
  ∀ {f : ℂ → ℂ} {x y : ℂ}, MeromorphicAt f x →
    (sphericalValue f x = some y ↔ Tendsto f (𝓝[≠] x) (𝓝 y))

def reverseChain : Prop :=
  ∀ {E : Type} {R : (ℂ → E) → ℂ → Prop} {s : Set ℝ} {γ : ℝ → ℂ} {F : ℝ → ℂ → E}
    (c : ℝ), GermChain R s γ F → GermChain R {t | c - t ∈ s}
      (fun t => γ (c - t)) (fun t => F (c - t))

def sphericalPole : Prop :=
  ∀ {f : ℂ → ℂ} {x : ℂ}, MeromorphicAt f x →
    (sphericalValue f x = none ↔ Tendsto f (𝓝[≠] x) (Bornology.cobounded ℂ))

end Expected
end JointExpansions.AN14
