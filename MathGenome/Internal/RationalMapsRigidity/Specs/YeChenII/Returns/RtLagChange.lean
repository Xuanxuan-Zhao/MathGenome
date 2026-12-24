import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.Lag
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.CompactConvergence

open Set Filter Metric
open scoped Topology

noncomputable section

namespace YeChenII.RtLagChangeSpec

open DiskSpec LagSpec LimitSpec RatdefsSpec

/-- A univalent transition on eventually exhaustive domains, converging to the
identity on plane compacta with every complex derivative. -/
def LagTransitionToId {ι : Type*} (l : Filter ι) (U : ι → Set ℂ)
    (C : ι → ℂ → ℂ) : Prop :=
  (∀ᶠ n in l, UnivalentOn (U n) (C n)) ∧
    ∀ k : ℕ, TendstoLocallyUniformlyOn l dist U
      (fun n => iteratedDeriv k (C n)) univ (iteratedDeriv k id)

/-- The designated iterate must actually land in the chart. Its displacement
is then measured in that chart on the given compact test set. -/
def LagReturnWithin {ι : Type*} {d : ℕ} (l : Filter ι) (f : Rat d)
    (U : ι → Set ℂ) (Y : ι → ℂ → S) (p : ι → ℕ)
    (K : Set ℂ) (b : ι → ℝ) : Prop :=
  ∀ᶠ n in l, ∀ u ∈ K, u ∈ U n ∧ ∃ v ∈ U n,
    ratIterate f (p n) (Y n u) = Y n v ∧ ‖v - u‖ ≤ b n

def LagReturnIdentity {ι : Type*} {d : ℕ} (l : Filter ι) (f : Rat d)
    (U : ι → Set ℂ) (Y : ι → ℂ → S) (p : ι → ℕ) (Ω : Set ℂ) : Prop :=
  ∀ K : Set ℂ, IsCompact K → K ⊆ Ω → ∀ ε : ℝ, 0 < ε →
    LagReturnWithin l f U Y p K (fun _ => ε)

def LagReturnBounded {ι : Type*} {d : ℕ} (l : Filter ι) (f : Rat d)
    (U : ι → Set ℂ) (Y : ι → ℂ → S) (p : ι → ℕ) (Ω : Set ℂ)
    (θ : ι → ℝ) : Prop :=
  ∀ K : Set ℂ, IsCompact K → K ⊆ Ω → ∃ B : ℝ, 0 < B ∧
    LagReturnWithin l f U Y p K (fun n => B * θ n)

def lagTransitionInverse_type : Prop :=
  ∀ {ι : Type*} {l : Filter ι} [l.NeBot] {U : ι → Set ℂ} {C : ι → ℂ → ℂ},
    LagTransitionToId l U C →
    LagTransitionToId l (fun n => C n '' U n) (fun n => chartInverse (U n) (C n))

/-- A change from affine coordinates to local coordinates preserves the proper
time condition and both forms of compact-local control of the designated return. -/
def lagChangeOfCharts_type : Prop :=
  ∀ {ι : Type*} {d : ℕ} {l : Filter ι} [l.NeBot] (f : Rat d)
    (y s : ι → ℂ) (p : ι → ℕ) (_ : AffineLagHypotheses f s p)
    (U : ι → Set ℂ) (C : ι → ℂ → ℂ), LagTransitionToId l U C →
    let X := fun n z => sphereFinite (y n + s n * z)
    let Y := fun n z => X n (C n z)
    (NearDiagonalSeparation l f U Y p ↔
      NearDiagonalSeparation l f (fun _ => univ) X p) ∧
    ∀ Ω : Set ℂ, IsOpen Ω →
      (LagReturnIdentity l f U Y p Ω ↔ LagReturnIdentity l f (fun _ => univ) X p Ω) ∧
      ∀ θ : ι → ℝ, (∀ n, 0 < θ n) → Tendsto θ l (𝓝 0) →
        (LagReturnBounded l f U Y p Ω θ ↔
          LagReturnBounded l f (fun _ => univ) X p Ω θ)

/-- A complex-valued representative is available when a univalent chart omits
infinity. Normalize it by the affine chart matching its value and derivative at zero. -/
def lagTransitionOfUnivalent_type : Prop :=
  ∀ {ι : Type*} {l : Filter ι} [l.NeBot] (R : ι → ℝ) (Y : ι → ℂ → ℂ),
    Tendsto R l atTop →
    (∀ᶠ n in l, UnivalentOn (ball 0 (R n)) (Y n)) →
    (∀ᶠ n in l, deriv (Y n) 0 ≠ 0) ∧
    LagTransitionToId l (fun n => ball 0 (R n))
      (fun n z => (Y n z - Y n 0) / deriv (Y n) 0)

def LagTransitionToId_type := ∀ {ι : Type*}, Filter ι → (ι → Set ℂ) → (ι → ℂ → ℂ) → Prop
def LagReturnWithin_type := ∀ {ι : Type*} {d : ℕ}, Filter ι → Rat d →
  (ι → Set ℂ) → (ι → ℂ → S) → (ι → ℕ) → Set ℂ → (ι → ℝ) → Prop
def LagReturnIdentity_type := ∀ {ι : Type*} {d : ℕ}, Filter ι → Rat d →
  (ι → Set ℂ) → (ι → ℂ → S) → (ι → ℕ) → Set ℂ → Prop
def LagReturnBounded_type := LagReturnWithin_type

end YeChenII.RtLagChangeSpec
