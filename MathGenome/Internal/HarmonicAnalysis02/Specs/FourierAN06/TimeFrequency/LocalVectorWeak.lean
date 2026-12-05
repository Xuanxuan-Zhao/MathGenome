import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.TimeFrequency.Tiles

/-! The finite upper-tree square function in the proof of Lemma 8.12. -/

open MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false

namespace Specs.FourierAN06.TimeFrequency

noncomputable section

/-- A packet demodulated by the center of the top frequency interval. -/
def demodulatedPacket (φ : SchwartzMap ℝ ℂ) (Q P : Tile) (y : ℝ) : ℂ :=
  Complex.exp ((↑(-(2 * Real.pi * Q.frequency.center * y)) : ℂ) * Complex.I) *
    packet φ P y

/-- The coefficient of the input against the demodulated packet. -/
def demodulatedCoefficient (φ : SchwartzMap ℝ ℂ) (Q : Tile) (g : ℝ → ℂ) (P : Tile) : ℂ :=
  ∫ y, g y * (starRingEnd ℂ) (demodulatedPacket φ Q P y)

/-- The upper-tree square function with one coordinate for each tile in the finite tree. -/
def localVector (φ : SchwartzMap ℝ ℂ) (T : Finset Tile) (Q : Tile) (g : ℝ → ℂ)
    (x : ℝ) : EuclideanSpace ℂ T :=
  WithLp.toLp 2 fun P : T =>
    P.val.time.carrier.indicator
      (fun _ => ((P.val.length ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        demodulatedCoefficient φ Q g P.val) x

/-- The integral kernel of the upper-tree square function. -/
def localVectorKernel (φ : SchwartzMap ℝ ℂ) (T : Finset Tile) (Q : Tile)
    (x y : ℝ) : EuclideanSpace ℂ T :=
  WithLp.toLp 2 fun P : T =>
    P.val.time.carrier.indicator
      (fun _ => ((P.val.length ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        (starRingEnd ℂ) (demodulatedPacket φ Q P.val y)) x

def DemodulatedPacketType : Type := SchwartzMap ℝ ℂ → Tile → Tile → ℝ → ℂ
def DemodulatedCoefficientType : Type := SchwartzMap ℝ ℂ → Tile → (ℝ → ℂ) → Tile → ℂ
def LocalVectorType : Type :=
  SchwartzMap ℝ ℂ → (T : Finset Tile) → Tile → (ℝ → ℂ) → ℝ → EuclideanSpace ℂ T
def LocalVectorKernelType : Type :=
  SchwartzMap ℝ ℂ → (T : Finset Tile) → Tile → ℝ → ℝ → EuclideanSpace ℂ T

/-- The uniform input-variable smoothness estimate (8.5). -/
def LocalVectorKernelDifference : Prop :=
  ∀ φ : SchwartzMap ℝ ℂ, AdmissibleProfile φ → ∃ C : ℝ, 0 < C ∧
    ∀ (T : Finset Tile) (Q : Tile), IsUpperTree T Q →
      ∀ x y z : ℝ, x ≠ z → 2 * |y - z| ≤ |x - z| →
        ‖localVectorKernel φ T Q x y - localVectorKernel φ T Q x z‖ ≤
          C * |y - z| / |x - z| ^ 2

/-- The exact square-integral formula for the vector, and its uniform bound. -/
def LocalVectorL2 : Prop :=
  ∀ φ : SchwartzMap ℝ ℂ, AdmissibleProfile φ → ∃ C : ℝ, 0 < C ∧
    ∀ (T : Finset Tile) (Q : Tile), IsUpperTree T Q →
      ∀ g : ℝ → ℂ, MemLp g 2 volume →
        MemLp (localVector φ T Q g) 2 volume ∧
          (eLpNorm (localVector φ T Q g) 2 volume).toReal ^ 2 =
            (∑ P ∈ T, ‖demodulatedCoefficient φ Q g P‖ ^ 2) ∧
          (eLpNorm (localVector φ T Q g) 2 volume).toReal ^ 2 ≤
            C * (eLpNorm g 2 volume).toReal ^ 2

/-- Weak type `(1,1)` on the common domain of integrable and square-integrable inputs. -/
def LocalVectorWeakOne : Prop :=
  ∀ φ : SchwartzMap ℝ ℂ, AdmissibleProfile φ → ∃ C : ℝ, 0 < C ∧
    ∀ (T : Finset Tile) (Q : Tile), IsUpperTree T Q →
      ∀ g : ℝ → ℂ, Integrable g volume → MemLp g 2 volume →
        ∀ t : ℝ, 0 < t →
          volume {x | t < ‖localVector φ T Q g x‖} ≤
            ENNReal.ofReal (C / t) * eLpNorm g 1 volume

end

end Specs.FourierAN06.TimeFrequency
