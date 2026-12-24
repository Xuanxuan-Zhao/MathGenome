import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiRescaled
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Metric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open Set Filter
open scoped Topology

noncomputable section

namespace YeChenII.HiManyLiftsSpec

open DiskSpec (disk UnivalentOn)
open CoverdefsSpec (planeHyperbolicDistance)
open HiRescaledSpec
open LimitSpec (FreeUltrafilter freeFilter TendstoLocallyUniformlyOn)
open RatdefsSpec (Rat ratIterate)

abbrev rightHalfPlane : Set ℂ := {w | 0 < w.re}

def deckCoordinate (m : ℤ) (w : ℂ) : ℂ :=
  w + (2 * (Real.pi : ℂ) * (m : ℂ)) * Complex.I

/-- The coordinate expression of the integer powers of the deck generator. -/
def deckPower (Φ Ψ : ℂ → ℂ) (m : ℤ) (z : ℂ) : ℂ :=
  Ψ (deckCoordinate m (Φ z))

def criticalCount {d : ℕ} (f : Rat d) : ℕ :=
  (DegreeDefsSpec.criticalSet univ f.val).ncard

def punctureDeckTransformations_type : Prop :=
  ∀ {C : Set ℂ} {Φ Ψ : ℂ → ℂ},
    D12Complex.BiholomorphicPair C rightHalfPlane Φ Ψ →
    EqOn (deckPower Φ Ψ 0) id C ∧
      (∀ m : ℤ, D12Complex.BiholomorphicPair C C
        (deckPower Φ Ψ m) (deckPower Φ Ψ (-m)) ∧
        EqOn (Φ ∘ deckPower Φ Ψ m) (deckCoordinate m ∘ Φ) C) ∧
      ∀ m n : ℤ, EqOn (deckPower Φ Ψ m ∘ deckPower Φ Ψ n) (deckPower Φ Ψ (m + n)) C

def puncturePath_type : Prop :=
  ∀ {C Δ : Set ℂ} {F M MInv Φ Ψ : ℂ → ℂ} {a : ℂ},
    a ∈ Δ → M a = 0 →
    D12Complex.BiholomorphicPair Δ DiskSpec.unitDisk M MInv →
    D12Complex.BiholomorphicPair C rightHalfPlane Φ Ψ →
    MapsTo F C Δ → EqOn (M ∘ F) (fun z => Complex.exp (-Φ z)) C →
    Tendsto (fun ν : ℝ => F (Ψ (ν : ℂ))) atTop (𝓝 a) ∧
    (∀ (ν : ℝ), 0 < ν → ∀ m : ℤ,
      planeHyperbolicDistance C (Ψ (ν : ℂ)) (deckPower Φ Ψ m (Ψ (ν : ℂ))) ≤
        ENNReal.ofReal (2 * Real.pi * |(m : ℝ)| / ν)) ∧
    ∀ m : ℤ, Tendsto
      (fun ν : ℝ => planeHyperbolicDistance C (Ψ (ν : ℂ)) (deckPower Φ Ψ m (Ψ (ν : ℂ))))
      atTop (𝓝 0)

/-- Simultaneous nearby inverse branches of the actual full rescaled iterates. -/
def HasManyLocalLifts {d : ℕ} {f : Rat d} {u : FreeUltrafilter}
    (h : RescaledHistory f u) (α : ℝ) (Φ Ψ : ℂ → ℂ) (z₀ : ℂ) (V : Set ℂ)
    (p : Fin (d ^ criticalCount f + 1) → ℕ → ℂ → ℂ) : Prop :=
  (∃ r > 0, V = disk z₀ r) ∧ V ⊆ h.positiveComponent α ∧
  (∀ᶠ n in freeFilter u,
    Function.Injective (fun m => p m n z₀) ∧
    ∀ m, UnivalentOn V (p m n) ∧ MapsTo (p m n) V (h.prefixDomain 0 n) ∧
      EqOn (h.prefix 0 n ∘ p m n) h.F V) ∧
  ∀ m, TendstoLocallyUniformlyOn (freeFilter u) dist (fun _ => V) (p m) V
    (deckPower Φ Ψ (m.val : ℤ))

def positiveManyLocalLifts_type : Prop :=
  ∀ {d : ℕ} {f : Rat d} {u : FreeUltrafilter}
    (h : RescaledHistory f u) (α : ℝ) {a : ℂ} {M MInv Φ Ψ : ℂ → ℂ},
    IsPositiveRescaledHistory h → ‖h.F 0‖ < α → α < h.α₀ →
    a ∈ disk 0 α → M a = 0 →
    D12Complex.BiholomorphicPair (disk 0 α) DiskSpec.unitDisk M MInv →
    D12Complex.BiholomorphicPair (h.positiveComponent α) rightHalfPlane Φ Ψ →
    EqOn (M ∘ h.F) (fun z => Complex.exp (-Φ z)) (h.positiveComponent α) →
    ∀ z₀ ∈ h.positiveComponent α, ∃ V p, HasManyLocalLifts h α Φ Ψ z₀ V p

/-- At large indices the lags are ordered, while the two label choices at
each selected lag are fixed across indices. -/
def positiveLiftMergers_type : Prop :=
  ∀ {d : ℕ} {f : Rat d} {u : FreeUltrafilter} {h : RescaledHistory f u}
    {α : ℝ} {Φ Ψ : ℂ → ℂ} {z₀ : ℂ} {V : Set ℂ}
    {p : Fin (d ^ criticalCount f + 1) → ℕ → ℂ → ℂ},
    IsPositiveRescaledHistory h → HasManyLocalLifts h α Φ Ψ z₀ V p →
    ∃ (a b : Fin (criticalCount f + 1) → Fin (d ^ criticalCount f + 1))
      (i : ℕ → Fin (criticalCount f + 1) → ℕ),
      (∀ j, a j < b j) ∧ ∀ᶠ n in freeFilter u,
      StrictMono (i n) ∧ ∀ j,
        1 ≤ i n j ∧ i n j ≤ (h.levels.history n).length ∧
        h.physicalPrefix (i n j) n (p (a j) n z₀) ≠
          h.physicalPrefix (i n j) n (p (b j) n z₀) ∧
        ratIterate f ((h.levels.history n).length - i n j + 1)
          (h.sourceChart n (p (a j) n z₀)) =
        ratIterate f ((h.levels.history n).length - i n j + 1)
          (h.sourceChart n (p (b j) n z₀))

end YeChenII.HiManyLiftsSpec
