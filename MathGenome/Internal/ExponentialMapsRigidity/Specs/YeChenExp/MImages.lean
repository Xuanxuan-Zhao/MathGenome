import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MRegime
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MWidthTail
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MSingularSet

noncomputable section

open Filter Function Set
open scoped Topology

namespace Specs.YeChenExp.MImages

/-- The source marks, history lengths, and centered charts with their inverses.
The first index of a chart is the scale index and the second is the lag. -/
structure SourceDiskData where
  x : ℕ → ℂ
  q : ℕ → ℕ
  chart : ℕ → ℕ → ℂ → ℂ
  invChart : ℕ → ℕ → ℂ → ℂ

abbrev SourceDiskData_type := Type
abbrev SourceDiskData_value : SourceDiskData_type := SourceDiskData

abbrev IsSourceDiskHistory_type :=
  ℂ → (ℂ → ℂ) → Set ℂ → Limits.FreeUltrafilter → (ℕ → ℝ) → ℕ → SourceDiskData → Prop

/-- The common-source hypotheses of §16.2 at one fixed base depth.
The positive-lag lower bound includes the source at lag `q n`. -/
def IsSourceDiskHistory : IsSourceDiskHistory_type := fun c μ Γ U r m H =>
  let l := Limits.freeFilter U
  let y n i := CPuzzleDef.lagPoint c (H.x n) (H.q n) i
  MRegime.MRegime c μ ∧ CPuzzleDef.PuzzleBoundary c Γ ∧ Scales.IsScale U r ∧
  (∀ᶠ n in l, 1 ≤ H.q n ∧ CPuzzleDef.PuzzleAdmissible c Γ (H.x n) (H.q n) m ∧
    ∀ i ≤ H.q n, CHeightDef.IsLagRiemannPair c Γ (H.x n) (H.q n) m i
      (H.chart n i) (H.invChart n i)) ∧
  Limits.Asymp l (fun n => ‖y n 0‖) r ∧
  (∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in l, ∀ i, 1 ≤ i → i ≤ H.q n → δ * r n ≤ ‖y n i‖) ∧
  Limits.Asymp l (fun n => CWidthDef.relativeWidth c Γ (H.x n) (H.q n) m (H.q n))
    (fun _ => 1)

abbrev sourceImage_type := ℂ → (ℕ → ℝ) → SourceDiskData → ℕ → ℕ → ℂ → ℂ

/-- The image map `gᵢ` on the one source disk, at lags `0 ≤ i ≤ q n`. -/
def sourceImage : sourceImage_type := fun c r H n i z =>
  (Exp.f c)^[H.q n - i] (H.chart n (H.q n) z) / (r n : ℂ)

abbrev sourceTransition_type := ℂ → SourceDiskData → ℕ → ℕ → ℂ → ℂ

/-- The transition `Ψ_{q,i}` from the source chart to the chart at lag `i`. -/
def sourceTransition : sourceTransition_type := fun c H n i =>
  CHeightDef.lagTransition c (H.q n) i (H.chart n (H.q n)) (H.invChart n i)

abbrev sourceHyperbolicDeriv_type := ℂ → SourceDiskData → ℕ → ℕ → ℂ → ℝ

/-- The modulus of the disk hyperbolic derivative of `Ψ_{q,i}` at lags
`1 ≤ i ≤ q n`, using the disk density `2 / (1 - ‖z‖²)`. -/
def sourceHyperbolicDeriv : sourceHyperbolicDeriv_type := fun c H n i z =>
  let ψ := sourceTransition c H n i
  (1 - ‖z‖ ^ 2) * ‖deriv ψ z‖ / (1 - ‖ψ z‖ ^ 2)

abbrev sourceHyperbolicDerivLimit_type :=
  ℂ → Limits.FreeUltrafilter → SourceDiskData → (ℕ → ℕ) → ℂ → ℝ

/-- The pointwise ultralimit `λᵢ*` for a possibly varying positive lag. -/
def sourceHyperbolicDerivLimit : sourceHyperbolicDerivLimit_type := fun c U H i z =>
  limUnder (Limits.freeFilter U) (fun n => sourceHyperbolicDeriv c H n (i n) z)

abbrev IsSourceImageLimit_type :=
  ℂ → Limits.FreeUltrafilter → (ℕ → ℝ) → SourceDiskData → (ℕ → ℕ) →
    (ℂ → Base.Sphere) → Prop

/-- Spherical locally uniform convergence to `Gᵢ` along the fixed ultrafilter.
A varying lag can be represented by any sequence in its eventual equality class. -/
def IsSourceImageLimit : IsSourceImageLimit_type := fun c U r H i G =>
  (∀ᶠ n in Limits.freeFilter U, i n ≤ H.q n) ∧
  ∀ K : Set ℂ, IsCompact K → K ⊆ Base.unitDisk → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n in Limits.freeFilter U, ∀ z ∈ K,
      Base.chordal (G z) (D12Complex.sphereFinite (sourceImage c r H n (i n) z)) < ε

abbrev SourceCapHypotheses_type :=
  ℂ → Set ℂ → Limits.FreeUltrafilter → (ℕ → ℝ) → ℕ → SourceDiskData → (ℂ → ℂ) → Prop

/-- The additional hypotheses of §16.2 for the finite terminal limit `G₀`. -/
def SourceCapHypotheses : SourceCapHypotheses_type := fun c Γ U r m H G₀ =>
  MWidthTail.WidthTailStable U c Γ true H.x H.q (fun _ => m) r ∧
  IsSourceImageLimit c U r H (fun _ => 0) (D12Complex.sphereFinite ∘ G₀) ∧
  Disjoint (G₀ '' Base.unitDisk) (MSingularSet.closedSingularSet c U r)

def sourceImage_factor_type : Prop :=
  ∀ (c : ℂ) (r : ℕ → ℝ) (H : SourceDiskData) (n i : ℕ),
    r n ≠ 0 → i ≤ H.q n →
    sourceImage c r H n 0 =
      Scales.rescaledIterate c r (fun _ => i) n ∘ sourceImage c r H n i

def sourceTransition_on_disk_type : Prop :=
  ∀ (c : ℂ) (Γ : Set ℂ) (m : ℕ) (H : SourceDiskData) (n i : ℕ),
    i ≤ H.q n → CPuzzleDef.PuzzleAdmissible c Γ (H.x n) (H.q n) m →
    CHeightDef.IsLagRiemannPair c Γ (H.x n) (H.q n) m (H.q n)
      (H.chart n (H.q n)) (H.invChart n (H.q n)) →
    CHeightDef.IsLagRiemannPair c Γ (H.x n) (H.q n) m i
      (H.chart n i) (H.invChart n i) →
    D12Complex.HolomorphicOn Base.unitDisk (sourceTransition c H n i) ∧
      MapsTo (sourceTransition c H n i) Base.unitDisk Base.unitDisk ∧
      sourceTransition c H n i 0 = 0

def tendsto_sourceHyperbolicDeriv_type : Prop :=
  ∀ c μ Γ U r m H, IsSourceDiskHistory c μ Γ U r m H →
    ∀ (i : ℕ → ℕ), (∀ᶠ n in Limits.freeFilter U, 1 ≤ i n ∧ i n ≤ H.q n) →
      ∀ z ∈ Base.unitDisk,
        Tendsto (fun n => sourceHyperbolicDeriv c H n (i n) z) (Limits.freeFilter U)
          (𝓝 (sourceHyperbolicDerivLimit c U H i z))

end Specs.YeChenExp.MImages
