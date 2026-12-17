import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.MinimalPower
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Quotient
import Mathlib.RingTheory.RootsOfUnity.Complex
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory Set
open scoped MeasureTheory

namespace ComplexShiftLimits.MinimalPower

open MinimalPowerSpec ShiftSpec ResidueSpec RadialSpec PhaseModelSpec ComplexModelSpec
open ComplexAsMaskSpec AbstractMaskSpec CosetTestSpec TopLawSpec FiniteTestNecessitySpec
open MaskStationarySpec WrappedDensitySpec
open ShiftLimits.ProcessSpec (circleHaar)
open ErgodicComponents.Specs (GeneratesInvariant)
open MeanProjection.Specs (invariantFieldValue)

open private complexBranch top_law_moving_zero top_law_moving_nonzero
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.FiniteTestNecessity
open private fixed_source_top leadingAngle_ne_zero from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Quotient
open private circleHaar_invariant map_exp_restrict_period
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.TopMoments
open private measurable_angleDensity from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.WrappedDensity

noncomputable section

private theorem wrappedEquivHaar (k : ℕ) (b : ℝ) (hk : 0 < k) (hb : b ≠ 0) :
    (WrappedDensitySpec.wrappedLaw k b ≪ (circleHaar : Measure Circle)) ∧
      ((circleHaar : Measure Circle) ≪ WrappedDensitySpec.wrappedLaw k b) := by
  let μ := (volume : Measure ℝ).restrict (Ico 0 (2 * Real.pi))
  let d := fun x => ENNReal.ofReal (WrappedDensitySpec.wrappedDensity k b x)
  have hd : Measurable d := by
    apply Measurable.ennreal_ofReal
    exact Measurable.tsum fun j =>
      (measurable_angleDensity k b).comp (measurable_id.add_const ((2 * Real.pi) * j))
  have hp : ∀ᵐ x ∂μ, d x ≠ 0 :=
    ae_of_all _ fun x => ne_of_gt (ENNReal.ofReal_pos.mpr (wrappedDensityPositive k b hk hb x))
  have he := Circle.exp.continuous.measurable
  have hmap : μ.map Circle.exp = ENNReal.ofReal (2 * Real.pi) • (circleHaar : Measure Circle) := by
    dsimp [μ]
    rw [restrict_Ico_eq_restrict_Ioc]
    simpa only [zero_add] using map_exp_restrict_period 0
  rw [wrappedLawDensity k b hk hb]
  change ((μ.withDensity d).map Circle.exp ≪ _) ∧ (_ ≪ (μ.withDensity d).map Circle.exp)
  have h₁ := (withDensity_absolutelyContinuous μ d).map he
  have h₂ := (withDensity_absolutelyContinuous' hd.aemeasurable hp).map he
  rw [hmap] at h₁ h₂
  exact ⟨h₁.trans Measure.smul_absolutelyContinuous,
    (Measure.absolutelyContinuous_smul (by positivity)).trans h₂⟩

private theorem topDiracOrEquivHaar (s : PhaseModel) :
    (∃ c : Circle, (complexTopLaw s : Measure Circle) = Measure.dirac c) ∨
    ((complexTopLaw s : Measure Circle) ≪ (circleHaar : Measure Circle)) ∧
      ((circleHaar : Measure Circle) ≪ (complexTopLaw s : Measure Circle)) := by
  cases s with
  | fixed t η =>
    rw [fixed_source_top]
    by_cases ht : t = 0
    · subst t
      exact Or.inl ⟨η, fixedTopZero η⟩
    · exact Or.inr (fixedTopEquivHaar η t ht)
  | moving d β =>
    by_cases hβ : β = 0
    · subst β
      rw [top_law_moving_zero]
      exact Or.inr ⟨.rfl, .rfl⟩
    · rw [top_law_moving_nonzero d β hβ]
      exact Or.inr (wrappedEquivHaar d.val _ d.pos (leadingAngle_ne_zero d hβ))

private theorem dvd_of_haar_power_factor {m n : ℕ} (hm : 0 < m)
    {F : Circle → Circle}
    (h : ∀ᵐ t ∂(circleHaar : Measure Circle), t ^ n = F (t ^ m)) : m ∣ n := by
  let z : Circle := Circle.exp (2 * Real.pi / m)
  have hz : IsPrimitiveRoot (z : ℂ) m := by
    have hcoe : (z : ℂ) = Complex.exp (2 * (Real.pi : ℂ) * Complex.I / m) := by
      dsimp only [z, Circle.coe_exp]
      push_cast
      congr 1
      ring
    rw [hcoe]
    exact Complex.isPrimitiveRoot_exp m hm.ne'
  have hzm : z ^ m = 1 := by
    apply Subtype.ext
    simpa only [Circle.coe_pow, Circle.coe_one] using hz.pow_eq_one
  let := circleHaar_invariant
  have hrot := (measurePreserving_mul_left (circleHaar : Measure Circle) z)
  have h' : ∀ᵐ t ∂(circleHaar : Measure Circle), z ^ n = 1 := by
    filter_upwards [h, hrot.quasiMeasurePreserving.ae h] with t ht hzt
    change (z * t) ^ n = F ((z * t) ^ m) at hzt
    rw [mul_pow z t m, hzm, one_mul, ← ht, mul_pow] at hzt
    exact mul_right_cancel (hzt.trans (one_mul _).symm)
  obtain ⟨_, ht⟩ := h'.exists
  exact (hz.pow_eq_one_iff_dvd n).mp (by
    simpa only [Circle.coe_pow, Circle.coe_one] using congrArg (fun c : Circle => (c : ℂ)) ht)

private theorem realizationMaps (B : Set Nat.Primes) (a : RadialLogWeights B) (ℓ : ℝ)
    (p : PhaseModelData) (hp : IsAdmissibleComplexModel (.nonzero B a ℓ p))
    (χ : ModelCharacter) (w : Phase) (s : PhaseModel) (ν : ProbabilityMeasure Circle)
    (hd : sourceData p = some (χ, w, s, ν)) (r : Positive)
    (hr : r.val = phaseModelRootOrder p) :
    let μ := radialLiftJoint B a ℓ χ w r ν s
    let law := (complexModelLaw (.nonzero B a ℓ p) : Measure (Path ℂ))
    MeasurePreserving Prod.fst μ (complexTopLaw s : Measure Circle) ∧
    MeasurePreserving (fun x => x.2.2) μ law ∧
    MeasurePreserving (Prod.map id jointStep) μ μ ∧
    MeasurePreserving (shift : Path ℂ → Path ℂ) law law := by
  obtain ⟨C, M, D, hobs, horder, hM, hdata⟩ := complexBranch B a ℓ p hp
  obtain ⟨r', ρ, rfl, rfl, hν, _, _⟩ := hdata χ w s ν hd
  have hrr : r = r' := Subtype.ext (hr.trans horder.symm)
  subst r'
  change maskLaw M r ρ s.degree (complexTopLaw s) = _ at hobs
  rw [← hobs, ← hν, (radialLiftMaskIntegration M B a ℓ χ w r ρ hM).1 s]
  exact ⟨⟨measurable_fst, ((maskDisintegration M r ρ s.degree).2.1 (complexTopLaw s)).1⟩,
    ⟨measurable_snd.comp measurable_snd, by
      simpa only [Measure.snd, Measure.map_map measurable_snd measurable_snd,
        Function.comp_def] using maskJointLaw_observed M r ρ _ _⟩,
    (maskStationary M r ρ s.degree (complexTopLaw s)).1,
    (ShiftLimits.stationary_iff_measurePreserving _).mp
      (maskStationary M r ρ s.degree (complexTopLaw s)).2⟩

private theorem observedInvariant {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {μ : Measure Ω} {law : Measure X} {R : Ω → Ω} {S : X → X} {x : Ω → X}
    (hx : MeasurePreserving x μ law) (hR : MeasurePreserving R μ μ) (hS : Measurable S)
    (hxR : Function.Semiconj x R S) {T : Ω → Circle} (hTR : ∀ a, T (R a) = T a)
    {f : X → Circle} (hf : Measurable f) (heq : T =ᵐ[μ] f ∘ x) :
    EventuallyMeasurable (invariantFieldValue law S) (ae law) f := by
  have hinv : ∀ᵐ a ∂μ, f (S (x a)) = f (x a) := by
    filter_upwards [heq, hR.quasiMeasurePreserving.ae_eq_comp heq] with a ha hb
    exact (congrArg f (hxR a).symm).trans (hb.symm.trans ((hTR a).trans ha))
  intro U hU
  refine ⟨f ⁻¹' U, ⟨hf hU, ?_⟩, EventuallyEq.rfl⟩
  have hu : ∀ᵐ b ∂law, f (S b) ∈ U ↔ f b ∈ U := by
    rw [← hx.map_eq]
    exact (ae_map_iff hx.measurable.aemeasurable
      (MeasurableSet.iff ((hf.comp hS) hU) (hf hU))).mpr
      (hinv.mono fun a ha => by change f (S (x a)) ∈ U ↔ f (x a) ∈ U; rw [ha])
  exact hu.mono fun b hb => propext hb

theorem observablePowers : observablePowersStatement := by
  intro B a ℓ p hp hne χ w s ν hd r hr n _
  let μ := radialLiftJoint B a ℓ χ w r ν s
  let law := (complexModelLaw (.nonzero B a ℓ p) : Measure (Path ℂ))
  let m := ambiguityOrder B s.degree χ w
  obtain ⟨hT, hx, hR, hS⟩ := realizationMaps B a ℓ p hp χ w s ν hd r hr
  change MeasurePreserving (fun x => x.2.2) μ law at hx
  obtain ⟨g, hg, hgm, hgen⟩ := Quotient.invariantFactor B a ℓ p hp χ w s ν hd r hr
  have hm : 0 < m := by
    obtain ⟨H, hH, hf⟩ := comparisonSelfSubgroup B s.degree χ w
    let : Finite H := hf
    change 0 < (CosetTestSpec.comparisonPhases B s.degree χ χ w w).ncard
    rw [← hH]
    exact Nat.card_pos
  have hHaar : (circleHaar : Measure Circle) ≪ (complexTopLaw s : Measure Circle) := by
    rcases topDiracOrEquivHaar s with ⟨c, hc⟩ | hh
    · exfalso
      apply hne
      apply (FiniteInvariant.ergodicIffConstant law shift hS g hg hgen).mpr
      refine ⟨c ^ m, ?_⟩
      have ht : ∀ᵐ z ∂(complexTopLaw s : Measure Circle), z = c := by
        rw [hc]
        rw [ae_dirac_eq]; simp
      have hgc := ((hT.quasiMeasurePreserving.ae ht).mono (fun _ hz => congrArg (· ^ m) hz))
      rw [← hx.map_eq]
      exact (ae_map_iff hx.measurable.aemeasurable
        (measurableSet_eq_fun hg measurable_const)).mpr (hgm.symm.trans hgc)
    · exact hh.2
  constructor
  · rintro ⟨f, hf, hfn⟩
    have hfi := observedInvariant hx hR hS.measurable (fun _ => rfl) (fun _ => rfl) hf hfn
    obtain ⟨F, hF, hfg⟩ : ∃ F : Circle → Circle, Measurable F ∧
        f =ᵐ[law] fun y => F (g y) := by
      apply (CountableFactors.factorization law g f).mp
      intro U hU
      obtain ⟨A, hA, hUA⟩ := hfi hU
      obtain ⟨V, hV, hAV⟩ := hgen.2 A hA
      exact ⟨g ⁻¹' V, ⟨V, hV, rfl⟩, hUA.trans hAV⟩
    have hcomp := hx.quasiMeasurePreserving.ae_eq_comp hfg
    have hfac : ∀ᵐ x ∂μ, x.1 ^ n = F (x.1 ^ m) := by
      filter_upwards [hfn, hcomp, hgm] with x hn he hm'
      exact hn.trans (he.trans (congrArg F hm'.symm))
    have ht : ∀ᵐ t ∂(complexTopLaw s : Measure Circle), t ^ n = F (t ^ m) := by
      rw [← hT.map_eq]
      exact (ae_map_iff hT.measurable.aemeasurable
        (measurableSet_eq_fun (measurable_id.pow_const n)
          (hF.comp (measurable_id.pow_const m)))).mpr hfac
    exact dvd_of_haar_power_factor hm (hHaar.ae_le ht)
  · rintro ⟨j, hj⟩
    refine ⟨fun y => g y ^ j, hg.pow_const j, ?_⟩
    filter_upwards [hgm] with x hx'
    rw [hj, pow_mul, hx']

theorem constantTopPowers : constantTopPowersStatement := by
  intro B a ℓ p _ χ w s ν _ r _ μ c hc n _
  exact ⟨fun _ => c ^ n, measurable_const, hc.mono fun _ hx => congrArg (· ^ n) hx⟩

end
end ComplexShiftLimits.MinimalPower
