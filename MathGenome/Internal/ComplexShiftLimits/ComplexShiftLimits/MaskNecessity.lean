import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MaskCoset
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LiveKernel
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.HaarDisplacement
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.WrappedTop
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.MaskNecessity
import Batteries.Tactic.OpenPrivate

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped MeasureTheory ProbabilityTheory

namespace ComplexShiftLimits.MaskNecessity

open MaskNecessitySpec LiveKernelSpec TopLawSpec MaskStationarySpec
open StationaryCoupling.Specs
open OrdinaryV89.ApDisintegration.Specs (Disintegrates)
open ShiftLimits.ProcessSpec (circleHaar)
open private measurable_residue measurable_observe translate_zero from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LiveKernel
open private windowError_zero fiber_mul fiber_inv from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MaskClosed
open private background_phasePolynomial measurable_phasePolynomial from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MaskStationary
open private haar_null_singletons from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.WrappedTop

noncomputable section

set_option maxHeartbeats 550000

abbrev classifiedTop := MaskNecessitySpec.classifiedTop
abbrev ClassifiedNoise := MaskNecessitySpec.ClassifiedNoise

private theorem radius_measurable (M N : ResidueMask) :
    MeasurableSet {p : ProfiniteInt × ProfiniteInt | M.radius p.2 = N.radius (p.2 + p.1)} :=
  measurableSet_eq_fun (M.measurable_radius.comp measurable_snd)
    (N.measurable_radius.comp (measurable_snd.add measurable_fst))

theorem haarNecessity : haarNecessityStatement := by
  intro M N he
  let B := Branch.haar
  obtain ⟨κ, η, hκ, hη, hprod, hstat, hr, _, _, _⟩ :=
    LiveKernel.comparison B B M N he
  let μ : Measure B.Sample := B.joint M
  let π := relativeProduct (μ.map B.observe) κ η
  let : IsProbabilityMeasure π := hprod.1
  let Z₁ : B.Sample × B.Sample → ProfiniteInt := Prod.fst ∘ Prod.fst
  let Z₂ : B.Sample × B.Sample → ProfiniteInt := Prod.fst ∘ Prod.snd
  have h₁ : Measurable Z₁ := measurable_fst.comp measurable_fst
  have h₂ : Measurable Z₂ := measurable_fst.comp measurable_snd
  let a : B.Sample × B.Sample → ProfiniteInt := fun x => Z₂ x - Z₁ x
  have ha : Measurable a := h₂.sub h₁
  have hH := HaarDisplacement.conditionalHaar π _ Z₁ a hstat h₁.aemeasurable ha.aemeasurable
    (ae_of_all _ fun _ => rfl)
    (HaarDisplacement.displacementInvariant π _ Z₁ Z₂
      (ae_of_all _ fun _ => rfl) (ae_of_all _ fun _ => rfl))
  unfold Disintegrates at hH
  have hjoin : ∀ᵐ p ∂((π.map a) ⊗ₘ Kernel.const ProfiniteInt residueHaar),
      M.radius p.2 = N.radius (p.2 + p.1) := by
    rw [hH]
    apply (ae_map_iff (ha.prodMk h₁).aemeasurable (radius_measurable M N)).2
    filter_upwards [hr] with p hp
    have hh := (hp 0).1
    change M.radius (ResidueSpec.translate 0 (Z₁ p)) =
      N.radius (ResidueSpec.translate 0 (Z₂ p)) at hh
    simpa [a, translate_zero] using hh
  have : IsProbabilityMeasure (π.map a) :=
    (Measure.isProbabilityMeasure_map_iff ha.aemeasurable).2 inferInstance
  exact (Measure.ae_ae_of_ae_compProd hjoin).exists

theorem haarRootedDistinct : haarRootedDistinctStatement := by
  intro M N r ρ k τ he
  obtain ⟨_, _, _, _, _, _, _, hp, _, _⟩ :=
    LiveKernel.comparison .haar (.rooted r ρ k τ) M N he
  exact r.ne_zero hp.symm

private abbrev RootedSample := Circle × (AbstractMaskSpec.MaskBackground × Path ℂ)

private theorem rooted_fiber (M : ResidueMask) (r : ℕ+) (ρ : MaskNoise)
    (k : ℕ) (τ : ProbabilityMeasure Circle) :
    ∀ᵐ x ∂(maskJointLaw M r ρ k τ : Measure RootedSample), x.2.1.2 ∈ phasePolynomialFiber k x.1 := by
  have hD := (maskDisintegration M r ρ k).2.1 τ
  have hp : ∀ᵐ x ∂(maskJointLaw M r ρ k τ : Measure RootedSample), IsPhasePolynomial k x.2.1.2 := by
    rw [hD.2.1]
    apply Measure.ae_compProd_of_ae_ae (measurable_snd.fst.snd (measurable_phasePolynomial k))
    refine ae_of_all _ fun t => ?_
    rw [((maskDisintegration M r ρ k).1 t).1]
    exact Measure.ae_compProd_of_ae_fst (AbstractMaskSpec.maskPathKernel M r ρ)
      (measurable_snd (measurable_phasePolynomial k)) (background_phasePolynomial k t)
  filter_upwards [hp, hD.2.2.1] with x hx ht
  exact (phasePolynomialFiberIff _ _ _).2 ⟨hx, ht⟩

private theorem measurable_windowMinimum_joint (k : ℕ) (M N : ResidueMask) (n : ℕ) :
    Measurable (fun p : (ProfiniteInt × Circle) × ProfiniteInt =>
      MaskAdmissibilitySpec.maskWindowMinimum k M N p.1.1 p.1.2 n p.2) := by
  classical
  obtain ⟨s, hc, hd⟩ := TopologicalSpace.exists_countable_dense (Fin k → Circle)
  let : Countable s := hc.to_subtype
  have heq (p : (ProfiniteInt × Circle) × ProfiniteInt) :=
    maskWindowMinimumCountable k s hc hd M N p.1.1 p.1.2 n p.2
  simp only [heq]
  apply Measurable.iInf
  intro b
  unfold MaskAdmissibilitySpec.maskWindowError
  apply Finset.measurable_sum
  intro h _
  have hz : Measurable (fun p : (ProfiniteInt × Circle) × ProfiniteInt =>
      ResidueSpec.translate h p.2) := measurable_snd.add measurable_const
  have hza : Measurable (fun p : (ProfiniteInt × Circle) × ProfiniteInt =>
      ResidueSpec.translate h (p.2 + p.1.1)) :=
    (measurable_snd.add measurable_fst.fst).add measurable_const
  have hP : Measurable (fun p : (ProfiniteInt × Circle) × ProfiniteInt =>
      maskedPolynomial p.1.2 b.val h) :=
    (measurable_pi_apply h).comp ((AbstractMaskSpec.measurable_maskedPolynomial k).comp
      (measurable_fst.snd.prodMk measurable_const))
  refine Measurable.ite (measurableSet_lt measurable_const (M.measurable_radius.comp hz)) ?_
    measurable_const
  exact ((Circle.measurable_coe.comp
      ((AbstractMaskSpec.measurable_maskPhase M).comp hz)).sub
    (Circle.measurable_coe.comp
      (((AbstractMaskSpec.measurable_maskPhase N).comp hza).mul hP))).norm

private theorem windowMinimum_zero_of_match {k : ℕ} {M N : ResidueMask}
    {a : ProfiniteInt} {z : ProfiniteInt} {t : Circle} (n : ℕ) {Q : Path Circle}
    (hQ : Q ∈ phasePolynomialFiber k t)
    (h : ∀ i : ℤ, 0 < M.radius (ResidueSpec.translate i z) →
      maskPhase M (ResidueSpec.translate i z) = maskPhase N (ResidueSpec.translate i (z + a)) * Q i) :
    MaskAdmissibilitySpec.maskWindowMinimum k M N a t n z = 0 := by
  have hleast := maskWindowMinimumLeast k M N a t n z
  have hz : MaskAdmissibilitySpec.maskWindowError M N a n z Q = 0 :=
    windowError_zero.mpr (fun i _ => h i)
  exact le_antisymm (hleast.2 ⟨Q, hQ, hz⟩) (by
    obtain ⟨P, _, e⟩ := hleast.1
    rw [← e]
    exact maskWindowError_nonneg M N a n z P)

private theorem admissible_of_conditionalHaar
    {Ω : Type*} [MeasurableSpace Ω] (π : Measure Ω) [IsProbabilityMeasure π]
    (M N : ResidueMask) (k : ℕ) (Z : Ω → ProfiniteInt) (v : Ω → ProfiniteInt × Circle)
    (hZ : Measurable Z) (hv : Measurable v)
    (hH : Disintegrates π v Z (Kernel.const (ProfiniteInt × Circle) residueHaar))
    (h : ∀ᵐ x ∂π, M.radius (Z x) = N.radius (Z x + (v x).1) ∧
      ∃ Q ∈ phasePolynomialFiber k (v x).2, ∀ i : ℤ, 0 < M.radius (ResidueSpec.translate i (Z x)) →
        maskPhase M (ResidueSpec.translate i (Z x)) =
          maskPhase N (ResidueSpec.translate i (Z x + (v x).1)) * Q i) :
    ∀ᵐ x ∂π, MaskAdmissibilitySpec.maskAdmissible k M N (v x).1 (v x).2 := by
  unfold Disintegrates at hH
  let good (p : (ProfiniteInt × Circle) × ProfiniteInt) :=
    M.radius p.2 = N.radius (p.2 + p.1.1) ∧
      ∀ n : ℕ, MaskAdmissibilitySpec.maskWindowMinimum k M N p.1.1 p.1.2 n p.2 = 0
  have hg : MeasurableSet {p | good p} := by
    refine (measurableSet_eq_fun (M.measurable_radius.comp measurable_snd)
      (N.measurable_radius.comp (measurable_snd.add measurable_fst.fst))).inter ?_
    change MeasurableSet {p : (ProfiniteInt × Circle) × ProfiniteInt | ∀ n : ℕ,
      MaskAdmissibilitySpec.maskWindowMinimum k M N p.1.1 p.1.2 n p.2 = 0}
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun n =>
      measurableSet_eq_fun (measurable_windowMinimum_joint k M N n) measurable_const
  have hjoin : ∀ᵐ p ∂((π.map v) ⊗ₘ Kernel.const (ProfiniteInt × Circle) residueHaar),
      good p := by
    rw [hH]
    apply (ae_map_iff (hv.prodMk hZ).aemeasurable hg).2
    filter_upwards [h] with x hx
    obtain ⟨hr, Q, hQ, hmatch⟩ := hx
    exact ⟨hr, fun n => windowMinimum_zero_of_match n hQ hmatch⟩
  let : IsProbabilityMeasure (π.map v) :=
    (Measure.isProbabilityMeasure_map_iff hv.aemeasurable).2 inferInstance
  refine ae_of_ae_map (p := fun p => MaskAdmissibilitySpec.maskAdmissible k M N p.1 p.2)
    hv.aemeasurable ?_
  filter_upwards [Measure.ae_ae_of_ae_compProd hjoin] with p hp
  rw [Kernel.const_apply] at hp
  apply (MaskClosed.admissibleIffFiniteCosts k M N p.1 p.2).2
  refine ⟨hp.mono fun z hz => hz.1, fun n _ => ?_⟩
  have h0 : ∀ᵐ z ∂residueHaar,
      MaskAdmissibilitySpec.maskWindowMinimum k M N p.1 p.2 n z = 0 :=
    hp.mono fun z hz => hz.2 n
  exact (integral_congr_ae h0).trans (by simp)

private theorem admissible_in_rooted_coupling
    (M N : ResidueMask) (r : ℕ+) (ρ : MaskNoise) (k l : ℕ)
    (τ υ : ProbabilityMeasure Circle)
    (π : Measure ((Branch.rooted r ρ k τ).Sample × (Branch.rooted r ρ l υ).Sample))
    [IsProbabilityMeasure π]
    (hfst : π.map Prod.fst = (maskJointLaw M r ρ k τ : Measure _))
    (hsnd : π.map Prod.snd = (maskJointLaw N r ρ l υ : Measure _))
    (hstat : MeasurePreserving (Prod.map (Branch.rooted r ρ k τ).step
      (Branch.rooted r ρ l υ).step) π π)
    (hr : ∀ᵐ p ∂π, ∀ i : ℤ,
      M.radius (ResidueSpec.translate i p.1.2.1.1) =
        N.radius (ResidueSpec.translate i p.2.2.1.1))
    (hs : ∀ᵐ p ∂π, ∀ i, (Branch.rooted r ρ k τ).signal M p.1 i =
      (Branch.rooted r ρ l υ).signal N p.2 i) :
    ∀ᵐ p ∂π, MaskAdmissibilitySpec.maskAdmissible (max k l) M N (p.2.2.1.1 - p.1.2.1.1)
      (MaskAdmissibilitySpec.maskTopAtDegree l (max k l) p.2.1 / MaskAdmissibilitySpec.maskTopAtDegree k (max k l) p.1.1) := by
  let Z₁ := fun p : (Branch.rooted r ρ k τ).Sample × (Branch.rooted r ρ l υ).Sample =>
    p.1.2.1.1
  let Z₂ := fun p : (Branch.rooted r ρ k τ).Sample × (Branch.rooted r ρ l υ).Sample =>
    p.2.2.1.1
  let d := max k l
  let ratio := fun p : (Branch.rooted r ρ k τ).Sample × (Branch.rooted r ρ l υ).Sample =>
    MaskAdmissibilitySpec.maskTopAtDegree l d p.2.1 / MaskAdmissibilitySpec.maskTopAtDegree k d p.1.1
  have hZ₁ : Measurable Z₁ := (measurable_residue (.rooted r ρ k τ)).comp measurable_fst
  have hZ₂ : Measurable Z₂ := (measurable_residue (.rooted r ρ l υ)).comp measurable_snd
  have ht (i : ℕ) : Measurable (MaskAdmissibilitySpec.maskTopAtDegree i d) := by
    by_cases hi : i < d
    · have e : MaskAdmissibilitySpec.maskTopAtDegree i d = (fun _ : Circle => 1) := by
        funext t
        simp [MaskAdmissibilitySpec.maskTopAtDegree, hi]
      rw [e]
      exact measurable_const
    · have e : MaskAdmissibilitySpec.maskTopAtDegree i d = id := by
        funext t
        simp [MaskAdmissibilitySpec.maskTopAtDegree, hi]
      rw [e]
      exact measurable_id
  have hrat : Measurable ratio :=
    ((ht l).comp measurable_snd.fst).div ((ht k).comp measurable_fst.fst)
  have hH := HaarDisplacement.displacementConditionalHaar π _ Z₁ Z₂ ratio hstat
    hZ₁.aemeasurable hZ₂.aemeasurable hrat.aemeasurable
    (ae_of_all _ fun _ => rfl) (ae_of_all _ fun _ => rfl) (ae_of_all _ fun _ => rfl)
  refine admissible_of_conditionalHaar π M N d Z₁ (fun p => (Z₂ p - Z₁ p, ratio p)) hZ₁
    ((hZ₂.sub hZ₁).prodMk hrat) hH ?_
  have hf := rooted_fiber M r ρ k τ
  have hg := rooted_fiber N r ρ l υ
  rw [← hfst] at hf
  rw [← hsnd] at hg
  filter_upwards [hr, hs, ae_of_ae_map measurable_fst.aemeasurable hf,
    ae_of_ae_map measurable_snd.aemeasurable hg] with p hp hsignal hP hR
  have he : Z₁ p + (Z₂ p - Z₁ p) = Z₂ p := by abel
  simp only [he]
  refine ⟨?_, fun i => p.2.2.1.2 i / p.1.2.1.2 i, ?_, ?_⟩
  · simpa only [translate_zero] using hp 0
  · have hP' := maskPolynomialFiberPadded (le_max_left k l) _ hP
    have hR' := maskPolynomialFiberPadded (le_max_right k l) _ hR
    exact fiber_mul hR' (fiber_inv hP')
  · intro i hi
    have hj : 0 < N.radius (ResidueSpec.translate i (Z₂ p)) := (hp i) ▸ hi
    have hm := hsignal i
    change (if 0 < M.radius (ResidueSpec.translate i (Z₁ p)) then
      Sum.inr (liveSignal M p.1.2.1 i) else Sum.inl ()) =
      (if 0 < N.radius (ResidueSpec.translate i (Z₂ p)) then
      Sum.inr (liveSignal N p.2.2.1 i) else Sum.inl ()) at hm
    rw [ite_eq_left hi, ite_eq_left hj] at hm
    have hm' := Sum.inr.inj hm
    change maskPhase M (ResidueSpec.translate i (Z₁ p)) * p.1.2.1.2 i =
      maskPhase N (ResidueSpec.translate i (Z₂ p)) * p.2.2.1.2 i at hm'
    rw [← mul_div_assoc, ← hm', mul_div_cancel_right]

theorem admissibleCoupling : admissibleCouplingStatement := by
  intro M N r ρ k l τ υ he B C μ ν d
  obtain ⟨κ, η, hκ, hη, hprod, hstat, hr, _, _, hs⟩ :=
    LiveKernel.comparison B C M N he
  refine ⟨κ, η, hκ, hη, hprod, hstat, ?_⟩
  let π := relativeProduct (μ.map B.observe) κ η
  let : IsProbabilityMeasure π := hprod.1
  exact admissible_in_rooted_coupling M N r ρ k l τ υ π hprod.2.1 hprod.2.2.1 hstat
    (hr.mono fun _ hp i => (hp i).1) (hs rfl)

private theorem positiveDegree_atomless (u : PhaseModel) (hu : 0 < u.degree) :
    NullSingletonClass (classifiedTop u : Measure Circle) := by
  cases u with
  | fixed => exact (lt_irrefl _ hu).elim
  | moving d β =>
    by_cases hβ : β = 0
    · have e : (circleHaar : Measure Circle) = WrappedTopSpec.haar := by
        unfold ShiftLimits.ProcessSpec.circleHaar OrdinaryV89.AffineRecords.circleLaw
        rfl
      rw [show classifiedTop (.moving d β) = circleHaar by
        simp [classifiedTop, MaskNecessitySpec.classifiedTop, hβ], e]
      exact haar_null_singletons
    · let b : ℝ := (-1 : ℝ) ^ ((d : ℕ) - 1) * (((d : ℕ) - 1).factorial : ℝ) * β
      have hb : b ≠ 0 := by
        dsimp [b]
        exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
          (by exact_mod_cast Nat.factorial_ne_zero _)) hβ
      have hm : Measurable (fun u : ℝ => Circle.exp (b / u ^ (d : ℕ))) :=
        Circle.exp.continuous.measurable.comp (measurable_const.div (measurable_id.pow_const _))
      have htop : (classifiedTop (.moving d β) : Measure Circle) =
          WrappedDensitySpec.wrappedLaw d b := by
        simp only [classifiedTop, MaskNecessitySpec.classifiedTop, ite_eq_right hβ,
          ProbabilityMeasure.toMeasure_map]
        rfl
      rw [htop]
      exact (wrappedTopIdentification d b d.pos hb).2.2.1

private theorem sameLaw_rotate_moving (M : ResidueMask) (r : ℕ+) (ρ σ : MaskNoise)
    (d : ℕ+) (β : ℝ) (w : Circle) (hw : σ.val = NoiseSpec.rotateLaw w ρ.val) :
    maskLaw M r σ (PhaseModel.moving d β).degree (classifiedTop (.moving d β)) =
      maskLaw M r ρ (PhaseModel.moving d β).degree (classifiedTop (.moving d β)) := by
  obtain ⟨h, hp, hm, hz, hH⟩ := LiveKernel.absorption M r ρ w
  have hσ : σ = rotateNoise w ρ h := Subtype.ext hw
  subst σ
  cases he : (PhaseModel.moving d β).degree with
  | succ k => exact hm k _
  | zero =>
    have hβ : β = 0 := by
      by_contra hn
      simp [PhaseModel.degree, hn, d.ne_zero] at he
    simpa [classifiedTop, MaskNecessitySpec.classifiedTop, hβ] using hH

open private rotate_mul rotate_one from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LiveKernel

private theorem align_noise (M N : ResidueMask) (r s : ℕ+) (ρ σ : MaskNoise)
    (u v : PhaseModel) (hu : ClassifiedNoise u ρ) (hv : ClassifiedNoise v σ)
    (w : Circle) (hw : σ.val = NoiseSpec.rotateLaw w ρ.val) :
    ∃ ω : MaskNoise, ClassifiedNoise u ω ∧ ClassifiedNoise v ω ∧
      maskLaw M r ω u.degree (classifiedTop u) = maskLaw M r ρ u.degree (classifiedTop u) ∧
      maskLaw N s ω v.degree (classifiedTop v) = maskLaw N s σ v.degree (classifiedTop v) := by
  have hw' : ρ.val = NoiseSpec.rotateLaw w⁻¹ σ.val := by
    calc
      ρ.val = NoiseSpec.rotateLaw w⁻¹ (NoiseSpec.rotateLaw w ρ.val) := by
        exact (by simpa only [inv_mul_cancel, rotate_one] using (rotate_mul w⁻¹ w ρ.val).symm)
      _ = NoiseSpec.rotateLaw w⁻¹ σ.val := congrArg (NoiseSpec.rotateLaw w⁻¹) hw.symm
  cases v with
  | moving d β =>
    exact ⟨ρ, hu, trivial, rfl, sameLaw_rotate_moving N s σ ρ d β w⁻¹ hw'⟩
  | fixed t η =>
    cases u with
    | moving d β =>
      exact ⟨σ, trivial, hv, sameLaw_rotate_moving M r ρ σ d β w hw, rfl⟩
    | fixed t' η' =>
      have e : ρ = σ := Subtype.ext (hu.trans hv.symm)
      subst σ
      exact ⟨ρ, hu, hv, rfl, rfl⟩

private theorem finiteLeadingSubgroup (k : ℕ) (M : ResidueMask)
    {t : Circle} (ht : t ∈ MaskAdmissibilitySpec.maskLeadingSet k M M) :
    t ^ (MaskAdmissibilitySpec.maskLeadingSet k M M).ncard = 1 := by
  obtain ⟨H, hH, hfin⟩ := MaskCoset.finiteSelfLeadingSet k M
  have htH : t ∈ (H : Set Circle) := by rwa [hH]
  rw [← hH, ← Nat.card_coe_set_eq]
  exact congrArg (fun a : H => (a : Circle)) (pow_card_eq_one' (x := (⟨t, htH⟩ : H)))

private theorem finite_cross {k : ℕ} {M N : ResidueMask} :
    (MaskAdmissibilitySpec.maskLeadingSet k M N).Finite := by
  rcases MaskCoset.leadingSetCoset k M N with he | ⟨ξ, hξ, _, he⟩
  · rw [he]
    exact finite_empty
  · obtain ⟨H, hH, hfin⟩ := MaskCoset.finiteSelfLeadingSet k M
    rw [he, ← hH]
    exact hfin.image _

private theorem not_ae_mem_finite {Ω : Type*} [MeasurableSpace Ω] (π : Measure Ω)
    [IsProbabilityMeasure π] (Y : Ω → Circle) (hY : Measurable Y)
    (τ : ProbabilityMeasure Circle) (hτ : π.map Y = (τ : Measure Circle))
    [NullSingletonClass (τ : Measure Circle)] {S : Set Circle} (hS : S.Finite) :
    ¬ ∀ᵐ p ∂π, Y p ∈ S := by
  intro h
  have h' := (ae_map_iff hY.aemeasurable hS.measurableSet).2 h
  rw [hτ] at h'
  have hn : ∀ᵐ z ∂(τ : Measure Circle), z ∉ S := ae_iff.2 (by
    simpa only [not_not, Set.ofPred_mem_eq] using hS.measure_zero (τ : Measure Circle))
  obtain ⟨z, hz, hnz⟩ := (h'.and hn).exists
  exact hnz hz

theorem classifiedNecessity : classifiedNecessityStatement := by
  intro M N r s ρ σ u v hu hv he
  let B := Branch.rooted r ρ u.degree (classifiedTop u)
  let C := Branch.rooted s σ v.degree (classifiedTop v)
  obtain ⟨_, _, _, _, _, _, _, hp, horbit, _⟩ :=
    LiveKernel.comparison B C M N he
  have hrs : r = s := Subtype.ext hp
  obtain ⟨w, hw⟩ := horbit r.pos
  obtain ⟨ω, hωu, hωv, hM, hN⟩ := align_noise M N r s ρ σ u v hu hv w hw
  subst s
  have ha := hM.trans (he.trans hN.symm)
  obtain ⟨κ, η, hκ, hη, hprod, hstat, hadm⟩ :=
    admissibleCoupling M N r ω u.degree v.degree (classifiedTop u) (classifiedTop v) ha
  let D := Branch.rooted r ω u.degree (classifiedTop u)
  let E := Branch.rooted r ω v.degree (classifiedTop v)
  let μ : Measure D.Sample := D.joint M
  let ν : Measure E.Sample := E.joint N
  let π := relativeProduct (μ.map D.observe) κ η
  let : IsProbabilityMeasure π := hprod.1
  let X : D.Sample × E.Sample → Circle := fun p => p.1.1
  let Y : D.Sample × E.Sample → Circle := fun p => p.2.1
  have hX : Measurable X := measurable_fst.fst
  have hY : Measurable Y := measurable_snd.fst
  have hXlaw : π.map X = (classifiedTop u : Measure Circle) := by
    rw [show X = Prod.fst ∘ Prod.fst from rfl,
      ← Measure.map_map measurable_fst measurable_fst, hprod.2.1]
    exact ((maskDisintegration M r ω u.degree).2.1 (classifiedTop u)).1
  have hYlaw : π.map Y = (classifiedTop v : Measure Circle) := by
    rw [show Y = Prod.fst ∘ Prod.snd from rfl,
      ← Measure.map_map measurable_fst measurable_snd, hprod.2.2.1]
    exact ((maskDisintegration N r ω v.degree).2.1 (classifiedTop v)).1
  let d := max u.degree v.degree
  let L := MaskAdmissibilitySpec.maskLeadingSet d M N
  have hf : L.Finite := finite_cross
  have hratio : ∀ᵐ p ∂π, MaskAdmissibilitySpec.maskTopAtDegree v.degree d (Y p) /
      MaskAdmissibilitySpec.maskTopAtDegree u.degree d (X p) ∈ L :=
    hadm.mono fun p hp => ⟨E.residue p.2 - D.residue p.1, hp⟩
  have hk : u.degree = v.degree := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with h | h
    · let := positiveDegree_atomless v (Nat.zero_le _ |>.trans_lt h)
      apply not_ae_mem_finite π Y hY _ hYlaw hf
      simpa [d, max_eq_right h.le, MaskAdmissibilitySpec.maskTopAtDegree, h]
        using hratio
    · let := positiveDegree_atomless u (Nat.zero_le _ |>.trans_lt h)
      apply not_ae_mem_finite π X hX _ hXlaw (hf.image Inv.inv)
      filter_upwards [hratio] with p hp
      change MaskAdmissibilitySpec.maskTopAtDegree v.degree d (Y p) /
        MaskAdmissibilitySpec.maskTopAtDegree u.degree d (X p) ∈ L at hp
      have hi : (X p)⁻¹ ∈ L := by
        simpa [d, max_eq_left h.le, MaskAdmissibilitySpec.maskTopAtDegree, h]
          using hp
      exact ⟨_, hi, inv_inv _⟩
  have hr : ∀ᵐ p ∂π, Y p / X p ∈ MaskAdmissibilitySpec.maskLeadingSet u.degree M N := by
    simpa [L, d, ← hk, MaskAdmissibilitySpec.maskTopAtDegree] using hratio
  refine ⟨rfl, hk, ⟨w, hw⟩, ⟨ω, hωu, hωv, hM, hN⟩, ?_, ?_⟩
  · obtain ⟨p, hp⟩ := hr.exists
    exact ⟨Y p / X p, hp⟩
  · intro m ξ hξ
    have hcos : MaskAdmissibilitySpec.maskLeadingSet u.degree M N =
        (fun t => ξ * t) '' MaskAdmissibilitySpec.maskLeadingSet u.degree M M := by
      obtain ⟨a, ha⟩ := hξ
      ext t
      constructor
      · rintro ⟨b, hb⟩
        refine ⟨t / ξ, ⟨b - a, (MaskClosed.admissibleCoset ha b t).1.mp hb⟩, ?_⟩
        change ξ * (t / ξ) = t
        rw [mul_comm, div_mul_cancel]
      · rintro ⟨q, ⟨b, hb⟩, rfl⟩
        refine ⟨b + a, (MaskClosed.admissibleCoset ha (b+a) (ξ*q)).1.mpr ?_⟩
        simpa [mul_comm ξ q] using hb
    have hpow : (fun p => Y p ^ m) =ᵐ[π] (fun p => ξ ^ m * X p ^ m) := by
      filter_upwards [hr] with p hp
      rw [hcos] at hp
      obtain ⟨t, ht, heq⟩ := hp
      have e : Y p = (ξ * t) * X p := div_eq_iff_eq_mul.mp heq.symm
      rw [e, mul_pow, mul_pow, finiteLeadingSubgroup _ _ ht, mul_one]
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    have hmp : Measurable (fun t : Circle => t ^ m) := measurable_id.pow_const m
    have hmr : Measurable (fun t : Circle => ξ ^ m * t ^ m) := measurable_const.mul hmp
    rw [← hXlaw, ← hYlaw, Measure.map_map hmp hY, Measure.map_map hmr hX]
    exact Measure.map_congr hpow

theorem observablePower : observablePowerStatement := by
  intro M r ρ k τ B m
  obtain ⟨κ, η, hκ, hη, hprod, hstat, hr, _, _, hs⟩ :=
    LiveKernel.comparison B B M M rfl
  let : IsMarkovKernel κ := hκ
  let : IsMarkovKernel η := hη
  let μ : Measure B.Sample := B.joint M
  let ν := μ.map B.observe
  let π := relativeProduct ν κ η
  obtain ⟨hπ, hp₁, hp₂, hobs, hdis⟩ := hprod
  change π.map Prod.fst = μ at hp₁
  change π.map Prod.snd = μ at hp₂
  let : IsProbabilityMeasure π := hπ
  have ho := measurable_observe B
  let : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff ho.aemeasurable).2 inferInstance
  have hbase : π.map (B.observe ∘ Prod.fst) = ν := by
    rw [← Measure.map_map ho measurable_fst, hp₁]
  unfold Disintegrates at hdis
  change _ = π.map (fun p => (B.observe p.1, p)) at hdis
  rw [hbase] at hdis
  have hgraph : Measurable (fun p : B.Sample × B.Sample => (B.observe p.1, p)) :=
    (ho.comp measurable_fst).prodMk measurable_id
  have hgraph' : Measurable (fun x : B.Sample => (B.observe x, id x)) :=
    ho.prodMk measurable_id
  have hdκ : Disintegrates μ B.observe id κ := by
    unfold Disintegrates
    calc
      ν ⊗ₘ κ = (ν ⊗ₘ (κ ×ₖ η)).map (Prod.map id Prod.fst) := by
        rw [← Measure.compProd_map measurable_fst, ← Kernel.fst_eq, Kernel.fst_prod]
      _ = π.map (fun p => (B.observe p.1, p.1)) := by
        rw [hdis, Measure.map_map (measurable_id.prodMap measurable_fst) hgraph]
        rfl
      _ = μ.map (fun x => (B.observe x, id x)) := by
        rw [← hp₁, Measure.map_map hgraph' measurable_fst]
        rfl
  have hdη : Disintegrates μ B.observe id η := by
    unfold Disintegrates
    calc
      ν ⊗ₘ η = (ν ⊗ₘ (κ ×ₖ η)).map (Prod.map id Prod.snd) := by
        rw [← Measure.compProd_map measurable_snd, ← Kernel.snd_eq, Kernel.snd_prod]
      _ = π.map (fun p => (B.observe p.1, p.2)) := by
        rw [hdis, Measure.map_map (measurable_id.prodMap measurable_snd) hgraph]
        rfl
      _ = π.map (fun p => (B.observe p.2, p.2)) :=
        Measure.map_congr (hobs.mono fun p hp => Prod.ext hp rfl)
      _ = μ.map (fun x => (B.observe x, id x)) := by
        rw [← hp₂, Measure.map_map hgraph' measurable_snd]
        rfl
  have hker := ConditionalLaws.uniqueness μ B.observe id κ η ho.aemeasurable
    aemeasurable_id hdκ hdη
  have hself : π = relativeProduct ν κ κ := by
    unfold π relativeProduct
    apply Measure.comp_congr
    filter_upwards [hker] with b hb
    simp only [Kernel.prod_apply, hb]
  have hA := admissible_in_rooted_coupling M M r ρ k k τ τ π hp₁ hp₂ hstat
    (hr.mono fun _ hp i => (hp i).1) (hs rfl)
  have hpower : ∀ᵐ p ∂π, p.1.1 ^ m = p.2.1 ^ m := by
    filter_upwards [hA] with p hp
    have ht : p.2.1 / p.1.1 ∈ MaskAdmissibilitySpec.maskLeadingSet k M M := by
      refine ⟨B.residue p.2 - B.residue p.1, ?_⟩
      change MaskAdmissibilitySpec.maskAdmissible (max k k) M M
        (B.residue p.2 - B.residue p.1)
        (MaskAdmissibilitySpec.maskTopAtDegree k (max k k) p.2.1 /
          MaskAdmissibilitySpec.maskTopAtDegree k (max k k) p.1.1) at hp
      simpa [MaskAdmissibilitySpec.maskTopAtDegree] using hp
    have e := finiteLeadingSubgroup k M ht
    change (p.2.1 / p.1.1) ^ m = 1 at e
    rw [div_pow, div_eq_one] at e
    exact e.symm
  rw [hself] at hpower
  obtain ⟨f, hf, he⟩ := StationaryCoupling.observableFactorization μ B.observe
    (fun x : B.Sample => x.1 ^ m) κ ho.aemeasurable (measurable_fst.pow_const m).aemeasurable
    hdκ hpower
  exact ⟨f, hf, he.symm⟩

end
end ComplexShiftLimits.MaskNecessity
