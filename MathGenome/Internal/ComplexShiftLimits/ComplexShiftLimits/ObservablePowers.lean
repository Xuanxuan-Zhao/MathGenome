import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ObservablePowers
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PowerIndex
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.NoiseSymmetry
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.FourierTests
import MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.FactorMoments
import MathGenome.Internal.ShiftLimits.ShiftLimits.Prediction.FinitePast
import Mathlib.Probability.Kernel.MeasurableIntegral
import Batteries.Tactic.OpenPrivate

open MeasureTheory ProbabilityTheory
open scoped ComplexConjugate Topology
open ShiftLimits.MomentsSpec ShiftLimits.StructureSpec ShiftLimits.ErasureSpec
open ShiftLimits.SelectedTestsSpec (pastWord)

namespace ComplexShiftLimits

private theorem continuousPhasePower (b : ℤ) : Continuous (fun z : Circle => (z : ℂ) ^ b) := by
  simp only [← Circle.coe_zpow]
  exact continuous_subtype_val.comp (continuous_id.zpow b)

/-- If the index never occurs, every continuous finite-past test has zero correlation. -/
private theorem integral_pastWord_eq_zero {W : ProcessLaw Circle} {b : ℤ}
    (hb : b ≠ 0) (hmissing : b ∉ momentExponents W) (m : ℕ) (hmpos : 1 ≤ m)
    (g : C((Fin m → Circle), ℂ)) :
    (∫ x : Path Circle, (x 0 : ℂ) ^ b * g (pastWord m x) ∂W.toMeasure) = 0 := by
  classical
  let : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  let j (k : Fin m) : ℤ := -(m : ℤ) + k.val
  have hj : Function.Injective j := by
    intro i k h
    apply Fin.ext
    dsimp [j] at h
    omega
  have hjneg (k : Fin m) : j k < 0 := by
    have := k.isLt
    dsimp [j]
    omega
  have hw : Continuous (pastWord m) := continuous_pi fun k => continuous_apply (j k)
  let f (x : Path Circle) : ℂ := (x 0 : ℂ) ^ b
  have hf : Continuous f := (continuousPhasePower b).comp (continuous_apply 0)
  have hint (p : C((Fin m → Circle), ℂ)) :
      Integrable (fun x : Path Circle => f x * p (pastWord m x)) W.toMeasure :=
    (hf.mul (p.continuous.comp hw)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let L : C((Fin m → Circle), ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun p => ∫ x, f x * p (pastWord m x) ∂W.toMeasure
      map_add' := fun p q => by
        simp only [ContinuousMap.add_apply, mul_add, integral_add (hint p) (hint q)]
      map_smul' := fun c p => by
        change (∫ x, f x * (c * p (pastWord m x)) ∂W.toMeasure) = _
        simp_rw [mul_left_comm (f _) c, integral_const_mul]
        rfl }
  have hbound (p : C((Fin m → Circle), ℂ)) : ‖L p‖ ≤ 1 * ‖p‖ := by
    rw [one_mul]
    change ‖∫ x, f x * p (pastWord m x) ∂W.toMeasure‖ ≤ ‖p‖
    simpa only [probReal_univ, mul_one] using
      (norm_integral_le_of_norm_le_const (μ := W.toMeasure) (C := ‖p‖)
        (ae_of_all _ fun x => by
          rw [norm_mul, show ‖f x‖ = 1 by simp [f, norm_zpow], one_mul]
          exact p.norm_coe_le_norm _))
  have hgen (H : Finset (Fin m)) (a : Fin m → ℤ) :
      L (FourierTests.cylinderMonomial H a) = 0 := by
    let H' := H.image j
    let a' (i : ℤ) : ℤ := if i = 0 then b else a (Function.invFun j i)
    have hzero : (0 : ℤ) ∉ H' := by
      intro h
      obtain ⟨k, _, hk⟩ := Finset.mem_image.mp h
      exact (hjneg k).ne hk
    have hm : processMoment W (insert 0 H') a' = 0 := by
      by_contra hn
      exact hmissing ⟨hb, insert 0 H', a', 0, Finset.mem_insert_self .., by simp [a'], hn⟩
    rw [← hm]
    change (∫ x, f x * FourierTests.cylinderMonomial H a (pastWord m x) ∂W.toMeasure) = _
    unfold processMoment
    congr 1
    funext x
    change f x * (∏ k ∈ H, (x (j k) : ℂ) ^ a k) =
      ∏ i ∈ insert 0 H', (x i : ℂ) ^ a' i
    rw [Finset.prod_insert hzero, Finset.prod_image (fun i _ k _ h => hj h)]
    have hinv (k : Fin m) : Function.invFun j (j k) = k :=
      Function.leftInverse_invFun hj k
    simp only [a', ite_eq_left, f, (hjneg _).ne, ite_false, hinv]
  have hspan : Submodule.span ℂ
      (Set.range fun Ha : Finset (Fin m) × (Fin m → ℤ) =>
        FourierTests.cylinderMonomial Ha.1 Ha.2) ≤ LinearMap.ker L := by
    rw [Submodule.span_le]
    rintro _ ⟨⟨H, a⟩, rfl⟩
    exact hgen H a
  have hd := FourierTests.cylinderUniformDensity (ι := Fin m)
  have hclosed : IsClosed (LinearMap.ker L : Set C((Fin m → Circle), ℂ)) :=
    isClosed_eq (L.mkContinuous 1 hbound).continuous continuous_const
  have hg := closure_minimal (fun _ hp => hspan hp) hclosed (hd g)
  exact hg

theorem observableExponents : ObservablePowersSpec.observableExponents := by
  intro W A ρ hr b hb
  constructor
  · rintro ⟨_, H, a, i, hi, hbi, hm⟩ hz
    exact hm (ShiftLimits.processMoment_eq_zero_of_fourierMoment_eq_zero hr.2.2 hi
      (hbi.symm ▸ hz))
  · intro hρ
    by_contra hmissing
    have hs := ShiftLimits.finitePast_predictionSupremum hr b
    have hle : ‖fourierMoment ρ b‖ ≤ 0 := by
      rw [← hs]
      apply csSup_le
      · exact ⟨_, 1, 0, le_rfl, by simp, rfl⟩
      · rintro _ ⟨m, P, hmpos, _, rfl⟩
        let g : C((Fin m → Circle), ℂ) :=
          ⟨fun z => conj (P z), Complex.continuous_conj.comp P.continuous⟩
        rw [show (∫ x : Path Circle, (x 0 : ℂ) ^ b * conj (P (pastWord m x)) ∂W.toMeasure)
            = 0 from integral_pastWord_eq_zero hb hmissing m hmpos g, norm_zero]
    exact hρ (norm_le_zero_iff.mp hle)

theorem observablePowerIndex : ObservablePowersSpec.observablePowerIndex := by
  intro W A ρ hr htrivial
  have hs := (NoiseSymmetry.stabilizer_trivial_iff ρ).mp htrivial
  have hgroup : NoiseSymmetrySpec.fourierSupportGroup ρ =
      AddSubgroup.closure (momentExponents W) := by
    apply le_antisymm
    · apply (AddSubgroup.closure_le _).mpr
      intro b hb
      by_cases h : b = 0
      · simp [h]
      · exact AddSubgroup.subset_closure ((observableExponents hr b h).mpr hb)
    · apply (AddSubgroup.closure_le _).mpr
      intro b hb
      exact AddSubgroup.subset_closure ((observableExponents hr b hb.1).mp hb)
  rw [hgroup, powerIndex_generates] at hs
  have h1 : (1 : ℤ) ∈ AddSubgroup.zmultiples (powerIndex W : ℤ) := by rw [hs]; trivial
  have hd : powerIndex W ∣ 1 := by
    exact_mod_cast (Int.mem_zmultiples_iff.mp h1)
  exact Nat.dvd_one.mp hd

open private circleLaw_eq_of_moments from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.NoiseSymmetry
open private rotateLaw_rotateLaw rotateLaw_one
  from MathGenome.Internal.ShiftLimits.ShiftLimits.Prediction.Erasure

theorem observablePhaseRecovery : ObservablePowersSpec.observablePhaseRecovery := by
  intro W A ρ hr htrivial
  let orbit (v : Circle) (b : ℤ) : ℂ := (v : ℂ) ^ b * fourierMoment ρ b
  have hc : Continuous orbit :=
    continuous_pi fun b => (continuousPhasePower b).mul continuous_const
  have hinj : Function.Injective orbit := by
    intro u v huv
    have he : NoiseSpec.rotateLaw u ρ = NoiseSpec.rotateLaw v ρ := by
      apply circleLaw_eq_of_moments
      intro b
      exact (NoiseSymmetry.fourierMoment_rotateLaw ρ u b).trans
        ((congrFun huv b).trans (NoiseSymmetry.fourierMoment_rotateLaw ρ v b).symm)
    have hrot : NoiseSpec.rotateLaw (u⁻¹ * v) ρ = ρ := by
      simpa only [rotateLaw_rotateLaw, inv_mul_cancel, rotateLaw_one] using
        (congrArg (fun κ => NoiseSpec.rotateLaw u⁻¹ κ) he).symm
    have hm : u⁻¹ * v ∈ NoiseSpec.stabilizer ρ := hrot
    rw [htrivial, Set.mem_singleton_iff] at hm
    exact inv_mul_eq_one.mp hm
  -- Fourier coordinates embed the rotation orbit, so its inverse extends measurably.
  obtain ⟨read, hread, hread_eq⟩ :=
    (hc.isClosedEmbedding hinj).measurableEmbedding.exists_measurable_extend (g := id) measurable_id
      (fun _ => ⟨1⟩)
  let μ : Measure Realization := (productRealization A ρ).toMeasure
  let K (i : ℤ) := siteConditionalLaw μ (observedSites true i) multiplyPaths i
  let obs (i : ℤ) (x : Path Circle) := observedPath (observedSites true i) id x
  let coeff (i : ℤ) (x : Path Circle) (b : ℤ) : ℂ :=
    ∫ z : Circle, (z : ℂ) ^ b ∂K i (obs i x)
  let decodeA (x : Path Circle) (i : ℤ) := read (coeff i x)
  let decodeG (x : Path Circle) (i : ℤ) := x i / decodeA x i
  have hA : Measurable decodeA := by
    apply measurable_pi_iff.mpr
    intro i
    apply hread.comp (measurable_pi_iff.mpr fun b => ?_)
    have hcoeff := (continuousPhasePower b).stronglyMeasurable.integral_kernel (κ := K i)
    exact hcoeff.measurable.comp (ShiftLimits.measurable_observedPath measurable_id)
  have hG : Measurable decodeG :=
    measurable_pi_iff.mpr fun i => (measurable_pi_apply i).div ((measurable_pi_apply i).comp hA)
  refine ⟨decodeA, decodeG, hA, hG, ?_⟩
  filter_upwards [ShiftLimits.erasureLaw_ae hr] with p hp
  have ha (i : ℤ) : decodeA (multiplyPaths p) i = p.1 i := by
    change read (coeff i (multiplyPaths p)) = _
    have hcoeff : coeff i (multiplyPaths p) = orbit (p.1 i) := by
      funext b
      change (∫ z : Circle, (z : ℂ) ^ b ∂ShiftLimits.ErasureSpec.erasureLaw A ρ true i p) = _
      erw [hp i true]
      exact NoiseSymmetry.fourierMoment_rotateLaw ρ (p.1 i) b
    rw [hcoeff]
    exact congrFun hread_eq (p.1 i)
  refine ⟨funext ha, funext fun i => ?_⟩
  simp [decodeG, ShiftLimits.StructureSpec.multiplyPaths, ha]

/-- The same decoders work on any realization of the independent pair. -/
theorem observablePhaseRecovery_on_realization
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W A : ProcessLaw Circle} {ρ : ProbabilityMeasure Circle}
    {X signal noise : Ω → Path Circle}
    (hr : IsNoiseRepresentation W A ρ) (htrivial : NoiseSpec.stabilizer ρ = {1})
    (hlaw : HasLaw (fun ω => (signal ω, noise ω)) (productRealization A ρ).toMeasure μ)
    (hX : X =ᵐ[μ] fun ω i => signal ω i * noise ω i) :
    ∃ decodeA decodeG : Path Circle → Path Circle,
      Measurable decodeA ∧ Measurable decodeG ∧
      ∀ᵐ ω ∂μ, decodeA (X ω) = signal ω ∧ decodeG (X ω) = noise ω := by
  obtain ⟨decodeA, decodeG, hA, hG, h⟩ := observablePhaseRecovery hr htrivial
  rw [← hlaw.map_eq] at h
  refine ⟨decodeA, decodeG, hA, hG, ?_⟩
  filter_upwards [ae_of_ae_map hlaw.aemeasurable h, hX] with ω hω heq
  exact heq.symm ▸ hω

end ComplexShiftLimits
