import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.PerimeterScaling

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace CompactlySupported

namespace A056

/-- Simultaneous local limits. Pair the outward pushforward with f times
each constant vector v, which tests every component in finite dimension. -/
def perimeterLimitSpec : Prop :=
  ∀ {n : ℕ}, 2 ≤ n → ∀ {Ω s : Set (E n)}, IsOpen Ω →
    HasLocallyFinitePerimeter Ω s → ∀ {μ : Measure Ω} {ν : Ω → E n},
    IsOutwardPolar s μ ν → ∀ x ∈ reducedBoundary μ ν,
    ∀ r : ℕ → ℝ, Tendsto r atTop (𝓝[>] 0) →
    let e := reducedNormal μ ν x
    let m := (H ((n - 1 : ℕ) : ℝ)).restrict {z : E n | ⟪z,e⟫ = 0}
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      TendstoL1Loc Set.univ (fun j => characteristic (η x (r (φ j)) '' s))
        (characteristic {z | ⟪z,e⟫ < 0}) ∧
      VaguelyConverges atTop (fun j => blowUp (n-1) (μ.map Subtype.val) x (r (φ j))) m ∧
      ∀ (v : E n) (f : C_c(E n, ℝ)),
        Tendsto (fun j => ((r (φ j)) ^ (n-1))⁻¹ *
          ∫ y, f (η x (r (φ j)) y.val) * ⟪v,ν y⟫ ∂μ) atTop
          (𝓝 (⟪v,e⟫ * ∫ z, f z ∂m))

end A056
