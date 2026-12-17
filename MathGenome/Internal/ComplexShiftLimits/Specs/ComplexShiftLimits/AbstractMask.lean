import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Noise
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Residues
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.TopCoordinates
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace ComplexShiftLimits.AbstractMaskSpec
noncomputable section

set_option maxHeartbeats 650000

open ShiftSpec ResidueSpec
open ShiftLimits.ProcessSpec (circleHaar)
open ShiftLimits.LiftingSpec (rootSection uniformRoots)

/-- A finite nonnegative radius, with a phase specified on its live residues. -/
structure ResidueMask where
  radius : ProfiniteInt → ℝ≥0
  measurable_radius : Measurable radius
  live_pos : 0 < residueHaar {z | 0 < radius z}
  livePhase : {z // 0 < radius z} → Circle
  measurable_livePhase : Measurable livePhase

def MaskNoise : Type :=
  {ρ : ProbabilityMeasure Circle // NoiseSpec.stabilizer ρ = {1}}

def maskPhase (M : ResidueMask) (z : ProfiniteInt) : Circle :=
  if hz : 0 < M.radius z then M.livePhase ⟨z, hz⟩ else 1

theorem measurable_maskPhase (M : ResidueMask) : Measurable (maskPhase M) := by
  classical
  have hs : MeasurableSet {z | (0 : ℝ≥0) < M.radius z} :=
    measurableSet_lt measurable_const M.measurable_radius
  exact M.measurable_livePhase.dite measurable_const hs

abbrev MaskBackground := ProfiniteInt × Path Circle

/-- Fixed top coefficient and the independent lower coefficients in binomial coordinates. -/
def maskedPolynomial {k : ℕ} (t : Circle) (lower : Fin k → Circle) : Path Circle :=
  TopCoordinatesSpec.binomialPhase (Fin.snoc lower t)

theorem measurable_maskedPolynomial (k : ℕ) :
    Measurable (fun p : Circle × (Fin k → Circle) => maskedPolynomial p.1 p.2) := by
  apply Measurable.of_eval
  intro h
  unfold maskedPolynomial TopCoordinatesSpec.binomialPhase
  apply Finset.measurable_fun_prod
  intro j _
  have hj : Measurable (fun p : Circle × (Fin k → Circle) => Fin.snoc (α := fun _ => Circle) p.2 p.1 j) := by
    induction j using Fin.lastCases with
    | last => simpa only [Fin.snoc_last] using (measurable_fst : Measurable (Prod.fst : Circle × (Fin k → Circle) → Circle))
    | cast i =>
      simp only [Fin.snoc_castSucc]
      exact (measurable_pi_apply i).comp measurable_snd
  exact (continuous_zpow _).measurable.comp hj

private def sampleKernel {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (ν : ProbabilityMeasure β) (f : α × β → γ) : Kernel α γ :=
  (Kernel.id ×ₖ Kernel.const α (ν : Measure β)).map f

private theorem sampleKernel_markov {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (ν : ProbabilityMeasure β) {f : α × β → γ} (hf : Measurable f) :
    IsMarkovKernel (sampleKernel ν f) :=
  Kernel.IsMarkovKernel.map _ hf

/-- At each top value draw a fresh Haar residue and independent Haar lower coefficients. -/
def maskBackgroundKernel (k : ℕ) : Kernel Circle MaskBackground :=
  let ν : ProbabilityMeasure (ProfiniteInt × (Fin k → Circle)) :=
    ⟨residueHaar.prod (Measure.pi fun _ : Fin k => (circleHaar : Measure Circle)), inferInstance⟩
  sampleKernel ν (fun p => (p.2.1, maskedPolynomial p.1 p.2.2))

instance (k : ℕ) : IsMarkovKernel (maskBackgroundKernel k) :=
  sampleKernel_markov _ (measurable_snd.fst.prodMk
    ((measurable_maskedPolynomial k).comp (measurable_fst.prodMk measurable_snd.snd)))

/-- Scale a circle observation by the radius at the translated residue. -/
def scaleMasked (M : ResidueMask) (h : ℤ) (z : ProfiniteInt) (u : Circle) : ℂ :=
  (((M.radius (translate h z) : ℝ≥0) : ℝ) : ℂ) * (u : ℂ)

private theorem measurable_translate (h : ℤ) : Measurable (translate h) :=
  (continuous_id.add continuous_const).measurable

private theorem measurable_scaleMasked (M : ResidueMask) (h : ℤ) :
    Measurable (fun p : ProfiniteInt × Circle => scaleMasked M h p.1 p.2) := by
  unfold scaleMasked
  exact (Complex.continuous_ofReal.measurable.comp
    (measurable_subtype_coe.comp
      (M.measurable_radius.comp ((measurable_translate h).comp measurable_fst)))).mul
    (measurable_subtype_coe.comp measurable_snd)

/-- With the noise value and the root tag supplied, read one complex observation. -/
def maskedSite (M : ResidueMask) (r : ℕ+) (h : ℤ) (b : MaskBackground)
    (g ε : Circle) : ℂ :=
  scaleMasked M h b.1 (rootSection r (maskPhase M (translate h b.1) * b.2 h * g) * ε)

private theorem measurable_maskedSite (M : ResidueMask) (r : ℕ+) (h : ℤ) :
    Measurable (fun p : MaskBackground × (Circle × Circle) =>
      maskedSite M r h p.1 p.2.1 p.2.2) := by
  unfold maskedSite
  let E := MaskBackground × (Circle × Circle)
  have hZ : Measurable (fun p : E => p.1.1) := measurable_fst.fst
  have hP : Measurable (fun p : E => p.1.2 h) :=
    (measurable_pi_apply h).comp measurable_fst.snd
  have hG : Measurable (fun p : E => p.2.1) := measurable_snd.fst
  have hε : Measurable (fun p : E => p.2.2) := measurable_snd.snd
  have hD := (measurable_maskPhase M).comp ((measurable_translate h).comp hZ)
  have hRoot := (ShiftLimits.LiftingSpec.measurable_rootSection r).comp ((hD.mul hP).mul hG)
  exact (measurable_scaleMasked M h).comp (hZ.prodMk (hRoot.mul hε))

/-- The mutually independent noise and uniform root tag at a single site. -/
def maskInnovation (r : ℕ+) (ρ : MaskNoise) : ProbabilityMeasure (Circle × Circle) :=
  ⟨(ρ.val : Measure Circle).prod (uniformRoots r : Measure Circle), inferInstance⟩

/-- The conditional law at site h given the shared residues and polynomial path. -/
def maskSiteKernel (M : ResidueMask) (r : ℕ+) (ρ : MaskNoise) (h : ℤ) :
    Kernel MaskBackground ℂ :=
  sampleKernel (maskInnovation r ρ) (fun p => maskedSite M r h p.1 p.2.1 p.2.2)

instance (M : ResidueMask) (r : ℕ+) (ρ : MaskNoise) (h : ℤ) :
    IsMarkovKernel (maskSiteKernel M r ρ h) :=
  sampleKernel_markov _ (measurable_maskedSite M r h)

/-- Given the background, use an independent noise and uniform root tag at every site. -/
def maskPathKernel (M : ResidueMask) (r : ℕ+) (ρ : MaskNoise) :
    Kernel MaskBackground (Path ℂ) :=
  sampleKernel (ShiftLimits.ProcessSpec.iid (maskInnovation r ρ))
    (fun p h => maskedSite M r h p.1 (p.2 h).1 (p.2 h).2)

instance (M : ResidueMask) (r : ℕ+) (ρ : MaskNoise) :
    IsMarkovKernel (maskPathKernel M r ρ) :=
  sampleKernel_markov _ (Measurable.of_eval fun h =>
    (measurable_maskedSite M r h).comp
      ((measurable_fst : Measurable (Prod.fst : MaskBackground × Path (Circle × Circle) → _)).prodMk
        ((measurable_pi_apply h).comp measurable_snd)))

/-- Joint conditional law of the background and observations at every fixed top value. -/
def frozenMaskJointKernel (M : ResidueMask) (r : ℕ+) (ρ : MaskNoise) (k : ℕ) :
    Kernel Circle (MaskBackground × Path ℂ) :=
  (Kernel.id ×ₖ maskPathKernel M r ρ) ∘ₖ maskBackgroundKernel k

instance (M : ResidueMask) (r : ℕ+) (ρ : MaskNoise) (k : ℕ) :
    IsMarkovKernel (frozenMaskJointKernel M r ρ k) :=
  inferInstanceAs (IsMarkovKernel ((Kernel.id ×ₖ maskPathKernel M r ρ) ∘ₖ maskBackgroundKernel k))

/-- Observed conditional law, defined also at top values of zero probability. -/
def frozenMaskKernel (M : ResidueMask) (r : ℕ+) (ρ : MaskNoise) (k : ℕ) :
    Kernel Circle (Path ℂ) :=
  maskPathKernel M r ρ ∘ₖ maskBackgroundKernel k

instance (M : ResidueMask) (r : ℕ+) (ρ : MaskNoise) (k : ℕ) :
    IsMarkovKernel (frozenMaskKernel M r ρ k) :=
  inferInstanceAs (IsMarkovKernel (maskPathKernel M r ρ ∘ₖ maskBackgroundKernel k))

def frozenMaskLaw (M : ResidueMask) (r : ℕ+) (ρ : MaskNoise) (k : ℕ) (t : Circle) :
    ProcessLaw ℂ :=
  ⟨frozenMaskKernel M r ρ k t, inferInstance⟩

/-- Sample the top law and retain the top, the background, and the observed path. -/
def maskJointLaw (M : ResidueMask) (r : ℕ+) (ρ : MaskNoise) (k : ℕ)
    (τ : ProbabilityMeasure Circle) : ProbabilityMeasure (Circle × (MaskBackground × Path ℂ)) :=
  ⟨(τ : Measure Circle) ⊗ₘ frozenMaskJointKernel M r ρ k, inferInstance⟩

def maskLaw (M : ResidueMask) (r : ℕ+) (ρ : MaskNoise) (k : ℕ)
    (τ : ProbabilityMeasure Circle) : ProcessLaw ℂ :=
  ⟨frozenMaskKernel M r ρ k ∘ₘ (τ : Measure Circle), inferInstance⟩

/-- The one-site kernel in the Haar branch (r = 0). -/
def haarMaskSiteKernel (M : ResidueMask) (h : ℤ) : Kernel ProfiniteInt ℂ :=
  sampleKernel circleHaar (fun p => scaleMasked M h p.1 p.2)

instance (M : ResidueMask) (h : ℤ) : IsMarkovKernel (haarMaskSiteKernel M h) :=
  sampleKernel_markov _ (measurable_scaleMasked M h)

/-- The Haar branch uses fresh Haar phases, with no dependence on a polynomial. -/
def haarMaskPathKernel (M : ResidueMask) : Kernel ProfiniteInt (Path ℂ) :=
  sampleKernel (ShiftLimits.ProcessSpec.iid circleHaar)
    (fun p h => scaleMasked M h p.1 (p.2 h))

instance (M : ResidueMask) : IsMarkovKernel (haarMaskPathKernel M) :=
  sampleKernel_markov _ (Measurable.of_eval fun h =>
    (measurable_scaleMasked M h).comp
      (measurable_fst.prodMk ((measurable_pi_apply h).comp measurable_snd)))

def haarMaskJointLaw (M : ResidueMask) : ProbabilityMeasure (ProfiniteInt × Path ℂ) :=
  ⟨residueHaar ⊗ₘ haarMaskPathKernel M, inferInstance⟩

def haarMaskLaw (M : ResidueMask) : ProcessLaw ℂ :=
  ⟨haarMaskPathKernel M ∘ₘ residueHaar, inferInstance⟩


def maskedPolynomialZeroStatement : Prop :=
  ∀ (t : Circle) (a : Fin 0 → Circle), maskedPolynomial t a = fun _ => t

def maskPhaseErasureStatement : Prop :=
  ∀ (M : ResidueMask) (z : ProfiniteInt), M.radius z = 0 → maskPhase M z = 1

def maskBackgroundKernelApplyStatement : Prop :=
  ∀ (k : ℕ) (t : Circle), maskBackgroundKernel k t =
    (residueHaar.prod (Measure.pi fun _ : Fin k => (circleHaar : Measure Circle))).map
      (fun p : ProfiniteInt × (Fin k → Circle) => (p.1, maskedPolynomial t p.2))

def maskSiteKernelApplyStatement : Prop :=
  ∀ (M : ResidueMask) (r : ℕ+) (ρ : MaskNoise) (h : ℤ) (b : MaskBackground),
    maskSiteKernel M r ρ h b =
      (NoiseSpec.liftLaw r
        (NoiseSpec.rotateLaw (maskPhase M (translate h b.1) * b.2 h) ρ.val) :
          Measure Circle).map (scaleMasked M h b.1)

def maskPathKernelProductStatement : Prop :=
  ∀ (M : ResidueMask) (r : ℕ+) (ρ : MaskNoise) (b : MaskBackground),
    maskPathKernel M r ρ b = Measure.infinitePi (fun h => maskSiteKernel M r ρ h b)

def maskSiteErasureStatement : Prop :=
  ∀ (M : ResidueMask) (r : ℕ+) (ρ : MaskNoise) (h : ℤ) (b : MaskBackground),
    M.radius (translate h b.1) = 0 → maskSiteKernel M r ρ h b = Measure.dirac 0

def haarMaskSiteKernelApplyStatement : Prop :=
  ∀ (M : ResidueMask) (h : ℤ) (z : ProfiniteInt),
    haarMaskSiteKernel M h z = (circleHaar : Measure Circle).map (scaleMasked M h z)

def haarMaskSiteErasureStatement : Prop :=
  ∀ (M : ResidueMask) (h : ℤ) (z : ProfiniteInt),
    M.radius (translate h z) = 0 → haarMaskSiteKernel M h z = Measure.dirac 0

def haarMaskPathKernelProductStatement : Prop :=
  ∀ (M : ResidueMask) (z : ProfiniteInt),
    haarMaskPathKernel M z = Measure.infinitePi (fun h => haarMaskSiteKernel M h z)

def maskLawMixtureStatement : Prop :=
  ∀ (M : ResidueMask) (r : ℕ+) (ρ : MaskNoise) (k : ℕ)
    (τ : ProbabilityMeasure Circle) {s : Set (Path ℂ)}, MeasurableSet s →
    (maskLaw M r ρ k τ : Measure (Path ℂ)) s =
      ∫⁻ t, (frozenMaskLaw M r ρ k t : Measure (Path ℂ)) s ∂(τ : Measure Circle)


abbrev ResidueMaskType := type_of% @ResidueMask
abbrev ResidueMaskValue : ResidueMaskType := ResidueMask
abbrev MaskNoiseType := type_of% @MaskNoise
abbrev maskPhaseType := type_of% @maskPhase
abbrev MaskBackgroundType := type_of% @MaskBackground
abbrev maskedPolynomialType := type_of% @maskedPolynomial
abbrev maskBackgroundKernelType := type_of% @maskBackgroundKernel
abbrev scaleMaskedType := type_of% @scaleMasked
abbrev maskedSiteType := type_of% @maskedSite
abbrev maskInnovationType := type_of% @maskInnovation
abbrev maskSiteKernelType := type_of% @maskSiteKernel
abbrev maskPathKernelType := type_of% @maskPathKernel
abbrev frozenMaskJointKernelType := type_of% @frozenMaskJointKernel
abbrev frozenMaskKernelType := type_of% @frozenMaskKernel
abbrev frozenMaskLawType := type_of% @frozenMaskLaw
abbrev maskJointLawType := type_of% @maskJointLaw
abbrev maskLawType := type_of% @maskLaw
abbrev haarMaskSiteKernelType := type_of% @haarMaskSiteKernel
abbrev haarMaskPathKernelType := type_of% @haarMaskPathKernel
abbrev haarMaskJointLawType := type_of% @haarMaskJointLaw
abbrev haarMaskLawType := type_of% @haarMaskLaw
abbrev measurable_maskPhaseType := type_of% @measurable_maskPhase
abbrev measurable_maskedPolynomialType := type_of% @measurable_maskedPolynomial

end
end ComplexShiftLimits.AbstractMaskSpec
