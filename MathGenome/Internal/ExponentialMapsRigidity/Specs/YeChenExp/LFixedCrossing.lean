import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LFixedLift
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LLiftImage

noncomputable section

open Filter Set
open scoped Function Topology

namespace Specs.YeChenExp.LFixedCrossing

open Base CAnnulusDef CDepthDef CPuzzleDef CReturnDef
open LComponentData L213 LInnerKernel LLiftData LReturns Limits

/-- A premature entry along the lifted stretch gives a nonconstant completed
return in half-plane coordinates, with the Schwarz–Pick bound at the crossing.
Here the band exclusion is the one for the original orbit. All sequences and
limits use the same ultrafilter as the return component. -/
def fixed_disk_crossing_type : Prop :=
  ∀ {c : ℂ} {μ : ℂ → ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ}
    {d : ℕ → ℕ} {mark : ℂ} {Γ E : Set ℂ},
    LComponentData c μ U r d mark → PuzzleBoundary c Γ → LiftLebesgueSet μ E →
    let A := returnComponent c U r d mark
    let S := depthHalfPlane
    let f := Exp.f c
    let l := freeFilter U
    ∀ (P Q : ℂ → ℂ), D12Complex.BiholomorphicPair S A P Q →
    ∀ (p q : ℕ → ℕ) (a b : ℝ) (W V : ℕ → Set ℂ) (Xminus X Xplus : ℝ),
      0 < Xminus → Xminus < X → X < Xplus →
      let chart := fun n Z => (r n : ℂ) * P Z
      let T := fun n => returnTime (p n) (q n)
      let Φ := fun n => annulusPhi f (chart n) (W n) (V n) (p n) (q n) a b
      let D := fun y n => annulusInnerDisk (Φ n) y
      ReturnData U.1 f (Ioi 0) chart p q a b →
      IsSectionAnnulus U Φ chart f p q a b (Ioi 0) X 1 →
      ∀ (N : ℝ), 1 < N →
      ∀ (x : ℕ → ℂ) (s i : ℕ → ℕ) (J : ℕ → ℂ → ℂ),
        (∀ R, StretchNeighborhood R → ∀ᶠ n in l,
          J n 1 = x n ∧ UnivalentOn R (J n) ∧
            UnivalentOn R ((f^[s n + T n]) ∘ J n)) →
        (∀ᶠ n in l,
          x n ∈ E ∧ i n < s n ∧
          (f^[i n]) (x n) ∉ D X n ∧
          (f^[i n]) (x n) ∉ closure (D Xminus n) \ D Xplus n ∧
          (f^[i n]) (J n (N : ℂ)) ∈ D X n) →
        ∃ (v : ℕ → ℝ) (v₀ : ℝ) (j : ℕ → ℤ) (Z : ℕ → ℂ) (Z₀ : ℂ)
          (O : ℕ → Set ℂ) (B₀ : ℂ → ℂ),
          let t := fun n => annulusTime (p n) (q n) (j n)
          let m := fun n => i n + (T n - t n)
          let B := fun n z => (f^[m n]) (J n z) / (r n : ℂ)
          let C := Q ∘ B₀
          v₀ ∈ Icc 1 N ∧ Tendsto v l (𝓝 v₀) ∧
          Tendsto Z l (𝓝 Z₀) ∧ Z₀.re = X ∧
          (∀ᶠ n in l,
            v n ∈ Icc 1 N ∧
            t n < T n ∧ 1 ≤ m n ∧ m n ≤ s n + T n ∧
            (f^[i n]) (J n (v n : ℂ)) ∈ annulusCrossSection (Φ n) X ∧
            (f^[i n]) (J n (v n : ℂ)) = annulusIterateChart f (chart n) (p n) (q n)
              (j n) (Z n) ∧
            UnivalentOn (O n) (B n)) ∧
          CompactConvergesOn l O S B B₀ ∧ UnivalentOn S B₀ ∧
          MapsTo B₀ S A ∧ UnivalentOn S C ∧ MapsTo C S S ∧
          C (v₀ : ℂ) = Z₀ + ((a - b : ℝ) : ℂ) * Complex.I ∧
          (C (v₀ : ℂ)).re = X ∧ ‖deriv C (v₀ : ℂ)‖ ≤ X / v₀ ∧ X / v₀ ≤ X

end Specs.YeChenExp.LFixedCrossing
