import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiRadialData
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiPrefix

open Filter Set Metric
open scoped Topology

namespace YeChenII.HiRayRelationSpec

open DiskSpec HiRadialDataSpec HiRescaledSpec LimitSpec RatdefsSpec

noncomputable section

def radialScale (m : ℕ) : ℝ := (2 : ℝ)⁻¹ ^ m

def radialCoordinate (θ t : ℝ) : ℂ := (t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)

def radialBase (θ : ℝ) (m : ℕ) : ℂ := radialCoordinate θ (1 - radialScale m)

def radialSize (G : ℂ → ℂ) (θ : ℝ) (m : ℕ) : ℝ :=
  radialScale m * ‖deriv G (radialBase θ m)‖

/-- The two geometric tail estimates for the selected index. -/
def GoodTail (G : ℂ → ℂ) (θ : ℝ) (m : ℕ) (C c : ℝ) : Prop :=
  0 ≤ C ∧ 0 < c ∧
  (∀ t ∈ Ico (1 - radialScale m) 1,
    ‖G (radialCoordinate θ t) - G (radialBase θ m)‖ ≤ C * radialSize G θ m) ∧
  ball (G (radialBase θ m)) (c * radialSize G θ m) ⊆
    G '' ball (radialBase θ m) (radialScale m / 4)

/-- The actual returning inverse in the terminal chart. The inner disk has
radius `R` in that chart. The branch identity is expressed on its
physical domain by giving the coordinate of each point. -/
def IsChartReturn {d : ℕ} {f : Rat d} {u : FreeUltrafilter} {h : RescaledHistory f u}
    (n j : ℕ) (Z : ℂ) (R D E : ℝ) (J : ℂ → ℂ) : Prop :=
  let V := ball (h.prefix 0 n Z) R
  Z ∈ h.prefixDomain 0 n ∧
  UnivalentOn V J ∧
  h.terminalChart n (J (h.prefix 0 n Z)) = h.physicalPrefix j n Z ∧
  (∀ w ∈ V, ratIterate f j (h.terminalChart n (J w)) = h.terminalChart n w) ∧
  ∀ w ∈ V, ‖J w - w‖ ≤ D ∧ ‖deriv J w - 1‖ ≤ E

/-- The real segment is the short join in the source coordinate. -/
def rayJoin {d : ℕ} {f : Rat d} {u : FreeUltrafilter} {h : RescaledHistory f u}
    (data : RadialData h) (θ t : ℝ) (m : ℕ) (Z : ℂ) : Set ℂ :=
  segment ℝ Z (data.sourcePoint θ t) ∪
    data.sourcePoint θ '' Icc (1 - radialScale m) t

/-- Once the inner disk is larger than the scaled tail, the actual branch
continues along the join and radial arc with a fixed endpoint neighborhood.
The displacement and derivative bounds are in the scaled terminal chart. -/
def rayPrefixContinuation_type : Prop :=
  ∀ {d : ℕ} {f : Rat d} {u : FreeUltrafilter} {h : RescaledHistory f u},
    (IsPositiveRescaledHistory h ∨ IsSmallerRescaledHistory h) →
    ∀ (data : RadialData h) (θ t : ℝ) (m : ℕ) (C c R D E : ℝ)
      (Z : ℕ → ℂ) (j : RescaledLagSequence h) (J : ℕ → ℂ → ℂ),
      t ∈ Ico (1 - radialScale m) 1 →
      GoodTail data.targetMap θ m C c →
      (2 * C + 1) * radialSize data.targetMap θ m < R →
      Tendsto Z (freeFilter u) (𝓝 (data.sourcePoint θ t)) →
      (∀ᶠ n in freeFilter u, 0 < j.val n ∧ IsChartReturn (h := h)
        n (j.val n) (Z n) R D E (J n)) →
      let ζ := radialBase θ m
      let W := data.targetMap ζ
      let V := ball W (radialSize data.targetMap θ m)
      ∃ s > 0, ∃ J₀ H : ℂ → ℂ,
        (∀ᶠ n in freeFilter u,
          V ⊆ ball (h.prefix 0 n (Z n)) R ∧
          (rayJoin data θ t m (Z n) ∪ ball (data.parametrization ζ) s) ⊆
            h.prefixDomain (j.val n) n ∧
          EqOn (h.prefix (j.val n) n) (J n ∘ h.prefix 0 n)
            (rayJoin data θ t m (Z n) ∪ ball (data.parametrization ζ) s)) ∧
        HolomorphicOn V J₀ ∧
        TendstoLocallyUniformlyOn (freeFilter u) dist
          (fun n => ball (h.prefix 0 n (Z n)) R) J V J₀ ∧
        ‖J₀ W - W‖ ≤ D ∧ ‖deriv J₀ W - 1‖ ≤ E ∧
        HasRescaledPrefixLimit (Quotient.mk _ j) H ∧
        EqOn H (J₀ ∘ h.F) (ball (data.parametrization ζ) s)

/-- Quantitative conversion of the returning map to a positive-lag relation
in the source plane. Here `ε` is the chart tolerance, of order `K₀ ξ`. -/
def rayPrefixRelation_type : Prop :=
  ∃ A > (0 : ℝ), ∀ c > (0 : ℝ), ∃ ε₀ > (0 : ℝ),
    ∀ {d : ℕ} {f : Rat d} {u : FreeUltrafilter} {h : RescaledHistory f u},
      HasRescaledHistory h →
      ∀ (data : RadialData h) (θ : ℝ) (m : ℕ) (ε : ℝ) (J₀ H : ℂ → ℂ)
        (j : RescaledLag h),
        0 ≤ ε → ε < ε₀ →
        IsPositiveRescaledLag j → HasRescaledPrefixLimit j H →
        let ζ := radialBase θ m
        let δ := radialScale m
        let G := data.targetMap
        let W := G ζ
        let dₘ := radialSize G θ m
        ball W (c * dₘ) ⊆ G '' ball ζ (δ / 4) →
        AnalyticAt ℂ J₀ W →
        ‖J₀ W - W‖ ≤ ε * dₘ → ‖deriv J₀ W - 1‖ ≤ ε →
        H =ᶠ[𝓝 (data.parametrization ζ)] (J₀ ∘ h.F) →
        ∃ (T₀ T : ℂ → ℂ) (s r : ℝ), 0 < s ∧ 0 < r ∧
          MapsTo T₀ (ball ζ s) (ball ζ (δ / 4)) ∧
          EqOn (G ∘ T₀) (J₀ ∘ G) (ball ζ s) ∧
          EqOn (H ∘ data.parametrization) (G ∘ T₀) (ball ζ s) ∧
          ‖T₀ ζ - ζ‖ ≤ A * ε * δ ∧ ‖deriv T₀ ζ - 1‖ ≤ A * ε ∧
          IsRescaledLocalRelation j (ball (data.parametrization ζ) r) T ∧
          ball (data.parametrization ζ) r ⊆ data.domain ∧
          MapsTo T (ball (data.parametrization ζ) r) data.domain ∧
          (T ∘ data.parametrization) =ᶠ[𝓝 ζ] (data.parametrization ∘ T₀) ∧
          ∃ (a : ℝ) (b : ℂ), a ≠ 0 ∧
            EqOn T (fun z => (a : ℂ) * z + b) (ball (data.parametrization ζ) r) ∧
            |a - 1| ≤ A * ε ∧
            ‖T (data.parametrization ζ) - data.parametrization ζ‖ ≤
              A * ε * δ * ‖deriv data.parametrization ζ‖

end

end YeChenII.HiRayRelationSpec
