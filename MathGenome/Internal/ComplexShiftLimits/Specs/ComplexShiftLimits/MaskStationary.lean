import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.AbstractMask
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ZeroBackground

open MeasureTheory ProbabilityTheory

namespace ComplexShiftLimits.MaskStationarySpec

open ShiftSpec ResidueSpec AbstractMaskSpec
open ShiftLimits.ProcessSpec (circleHaar Stationary iid)
open EntropySpec (processEntropy)

noncomputable section

def lowerUpdate {k : ℕ} (t : Circle) (a : Fin k → Circle) : Fin k → Circle :=
  fun j => a j * Fin.snoc (α := fun _ => Circle) a t j.succ

def backgroundStep (b : MaskBackground) : MaskBackground :=
  (translate 1 b.1, shift b.2)

def jointStep (x : MaskBackground × Path ℂ) : MaskBackground × Path ℂ :=
  (backgroundStep x.1, shift x.2)

def haarJointStep (x : ProfiniteInt × Path ℂ) : ProfiniteInt × Path ℂ :=
  (translate 1 x.1, shift x.2)

def lowerUpdateStatement : Prop :=
  ∀ (k : ℕ) (t : Circle),
    let μ := Measure.pi fun _ : Fin k => (circleHaar : Measure Circle)
    MeasurePreserving (lowerUpdate t) μ μ ∧
      ∀ a : Fin k → Circle, maskedPolynomial t (lowerUpdate t a) = shift (maskedPolynomial t a)

/-- The shared residue, all lower coefficients and the entire iid innovation
path are preserved jointly, while the leading coefficient stays fixed. -/
def maskParameterStationaryStatement : Prop :=
  ∀ (r : ℕ+) (ρ : MaskNoise) (k : ℕ) (τ : ProbabilityMeasure Circle),
    let μ := residueHaar.prod
      ((Measure.pi fun _ : Fin k => (circleHaar : Measure Circle)).prod
        (iid (maskInnovation r ρ) : Measure (Path (Circle × Circle))))
    (∀ t : Circle, MeasurePreserving
      (Prod.map (translate 1) (Prod.map (lowerUpdate t) shift)) μ μ) ∧
    MeasurePreserving
      (fun x : Circle × (ProfiniteInt × ((Fin k → Circle) × Path (Circle × Circle))) =>
        (x.1, translate 1 x.2.1, lowerUpdate x.1 x.2.2.1, shift x.2.2.2))
      ((τ : Measure Circle).prod μ) ((τ : Measure Circle).prod μ)

def maskKernelEquivarianceStatement : Prop :=
  ∀ (M : ResidueMask) (r : ℕ+) (ρ : MaskNoise),
    (∀ (h : ℤ) (b : MaskBackground),
      maskSiteKernel M r ρ h (backgroundStep b) = maskSiteKernel M r ρ (h + 1) b) ∧
    (∀ b : MaskBackground,
      (maskPathKernel M r ρ b).map shift = maskPathKernel M r ρ (backgroundStep b))

def haarMaskKernelEquivarianceStatement : Prop :=
  ∀ (M : ResidueMask),
    (∀ (h : ℤ) (z : ProfiniteInt),
      haarMaskSiteKernel M h (translate 1 z) = haarMaskSiteKernel M (h + 1) z) ∧
    (∀ z : ProfiniteInt,
      (haarMaskPathKernel M z).map shift = haarMaskPathKernel M (translate 1 z))

def frozenMaskStationaryStatement : Prop :=
  ∀ (M : ResidueMask) (r : ℕ+) (ρ : MaskNoise) (k : ℕ) (t : Circle),
    MeasurePreserving jointStep (frozenMaskJointKernel M r ρ k t)
      (frozenMaskJointKernel M r ρ k t) ∧ Stationary (frozenMaskLaw M r ρ k t)

def maskStationaryStatement : Prop :=
  ∀ (M : ResidueMask) (r : ℕ+) (ρ : MaskNoise) (k : ℕ) (τ : ProbabilityMeasure Circle),
    MeasurePreserving (Prod.map id jointStep) (maskJointLaw M r ρ k τ :
      Measure (Circle × (MaskBackground × Path ℂ))) (maskJointLaw M r ρ k τ :
      Measure (Circle × (MaskBackground × Path ℂ))) ∧ Stationary (maskLaw M r ρ k τ)

def haarMaskStationaryStatement : Prop :=
  ∀ M : ResidueMask,
    MeasurePreserving haarJointStep (haarMaskJointLaw M : Measure (ProfiniteInt × Path ℂ))
      (haarMaskJointLaw M : Measure (ProfiniteInt × Path ℂ)) ∧ Stationary (haarMaskLaw M)

/-- CompProd gives the disintegration identities on all measurable sets. In the
frozen law the leading difference can be read back from the background path. -/
def maskDisintegrationStatement : Prop :=
  ∀ (M : ResidueMask) (r : ℕ+) (ρ : MaskNoise) (k : ℕ),
    (∀ t : Circle,
      frozenMaskJointKernel M r ρ k t =
        maskBackgroundKernel k t ⊗ₘ maskPathKernel M r ρ ∧
      (∀ᵐ x ∂(frozenMaskJointKernel M r ρ k t),
        TopCoordinatesSpec.leadingDifference k x.1.2 = t)) ∧
    (∀ τ : ProbabilityMeasure Circle,
      (maskJointLaw M r ρ k τ : Measure (Circle × (MaskBackground × Path ℂ))).fst =
        (τ : Measure Circle) ∧
      (maskJointLaw M r ρ k τ : Measure (Circle × (MaskBackground × Path ℂ))) =
        (τ : Measure Circle) ⊗ₘ frozenMaskJointKernel M r ρ k ∧
      (∀ᵐ x ∂(maskJointLaw M r ρ k τ : Measure (Circle × (MaskBackground × Path ℂ))),
        TopCoordinatesSpec.leadingDifference k x.2.1.2 = x.1) ∧
      (maskJointLaw M r ρ k τ : Measure (Circle × (MaskBackground × Path ℂ))).snd =
        (maskBackgroundKernel k ∘ₘ (τ : Measure Circle)) ⊗ₘ maskPathKernel M r ρ) ∧
    (∀ b : MaskBackground,
      maskPathKernel M r ρ b = Measure.infinitePi (fun h => maskSiteKernel M r ρ h b))

def haarMaskDisintegrationStatement : Prop :=
  ∀ M : ResidueMask,
    (haarMaskJointLaw M : Measure (ProfiniteInt × Path ℂ)) =
      residueHaar ⊗ₘ haarMaskPathKernel M ∧
    ∀ z : ProfiniteInt,
      haarMaskPathKernel M z = Measure.infinitePi (fun h => haarMaskSiteKernel M h z)

/-- The background process reads the same Haar residue at all translates
together with the polynomial phase at each site. -/
def maskBackgroundPath (b : MaskBackground) : Path (ProfiniteInt × Circle) :=
  fun h => (translate h b.1, b.2 h)

def maskBackgroundEntropyStatement : Prop :=
  ∀ (k : ℕ) (τ : ProbabilityMeasure Circle),
    let ν : ProbabilityMeasure MaskBackground :=
      ⟨maskBackgroundKernel k ∘ₘ (τ : Measure Circle), inferInstance⟩
    Stationary (ν.map maskBackgroundPath) ∧ processEntropy (ν.map maskBackgroundPath) = 0

end
end ComplexShiftLimits.MaskStationarySpec
