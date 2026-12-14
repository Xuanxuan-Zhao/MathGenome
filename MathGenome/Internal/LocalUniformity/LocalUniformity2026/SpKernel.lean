import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SpKernelCentral
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SpKernelRestriction
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.SpKernelEstimates

import MathGenome.Internal.LocalUniformity.LocalUniformity2026.SpKernelCentral
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.SpKernelCharacter
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.SpKernelRestriction
open Filter
open scoped BigOperators

namespace LocalUniformity.SpKernel

open SpInvariantSpec SpInterpolateSpec SpGapsSpec SpKernelSpec SpKernelCharacterSpec
open SpKernelEstimates (controlledWith_mono)

noncomputable section

section AssemblyLemmas

universe w u v

variable {ι : Type w} {R : RootData.{w,u,v} ι} {l l' : Filter ι}

private theorem descentState_filter_mono {A : DescentData R} (hle : l' ≤ l)
    (h : IsDescentState l R A) : IsDescentState l' R A := by
  obtain ⟨⟨hScale, ⟨C, hRoot⟩, ⟨b₀, hAmbient⟩⟩, ⟨⟨b₁, hHeight⟩, ⟨b₂, hIntersection⟩⟩,
    ⟨degree, exponent, hPoly⟩, ⟨b₃, hValue⟩, hFactor, hError, ⟨K, hK, hCenter⟩, hIdentities⟩ := h
  exact ⟨⟨hScale.mono_left hle, ⟨C, hRoot.filter_mono hle⟩, ⟨b₀, hAmbient.filter_mono hle⟩⟩,
    ⟨⟨b₁, hHeight.filter_mono hle⟩, ⟨b₂, hIntersection.filter_mono hle⟩⟩,
    ⟨degree, exponent, hPoly.filter_mono hle⟩, ⟨b₃, hValue.filter_mono hle⟩,
    fun C hC j => let ⟨b, hb⟩ := hFactor C hC j; ⟨b, hb.filter_mono hle⟩,
    fun C hC j => let ⟨b, hb⟩ := hError C hC j; ⟨b, hb.filter_mono hle⟩,
    ⟨K, hK, hCenter.filter_mono hle⟩, hIdentities.filter_mono hle⟩

private theorem stateBounds_filter_mono {A : DescentData R} {b : ℕ → ℕ} {m H : ℕ}
    (hle : l' ≤ l) (h : StateBounds l R A b m H) : StateBounds l' R A b m H := by
  obtain ⟨hPoly, hFactor, hError, hHeight⟩ := h
  exact ⟨Eventually.filter_mono hle hPoly, fun C hC j => (hFactor C hC j).filter_mono hle,
    fun C hC j => (hError C hC j).filter_mono hle, hHeight.filter_mono hle⟩

private theorem rationalEntryHeight_mono {x M M' : ℝ}
    (h : RationalEntryHeightAtMost x M) (hle : M ≤ M') : RationalEntryHeightAtMost x M' := by
  obtain ⟨a, ha, hHeight⟩ := h
  exact ⟨a, ha, hHeight.trans hle⟩

private theorem subgroupHeight_mono {i : ι} {G : Subgroup (R.group i).G} {M M' : ℝ}
    (h : (R.basis i).subgroupHeightAtMost G M) (hle : M ≤ M') :
    (R.basis i).subgroupHeightAtMost G M' := by
  obtain ⟨hRational, V, e, basis, hExp, hHeight⟩ := h
  exact ⟨hRational, V, e, basis, hExp, fun j n => rationalEntryHeight_mono (hHeight j n) hle⟩

/-- Extend the coefficient vector by zero to the common degree budget. -/
private theorem logPolynomialWith_mono {g : (i : ι) → ℝ → (R.group i).G} {m m' H H' : ℕ}
    (hN : Tendsto R.scale l atTop) (hm : m ≤ m') (hH : H ≤ H')
    (h : LogPolynomialWith l R m H g) : LogPolynomialWith l R m' H' g := by
  unfold LogPolynomialWith at h ⊢
  filter_upwards [h, hN.eventually_ge_atTop 1] with i hi hNi
  obtain ⟨X, hCoeff, hEval⟩ := hi
  let coeff (j : ℕ) : (R.group i).Algebra := if hj : j < m + 1 then X ⟨j, hj⟩ else 0
  refine ⟨fun j => coeff j, ?_, ?_⟩
  · intro j
    by_cases hj : (j : ℕ) < m + 1
    · simpa only [coeff, dite_eq_left hj] using (hCoeff ⟨j, hj⟩).trans (pow_le_pow_right₀ hNi hH)
    · simp only [coeff, dite_eq_right hj, map_zero, norm_zero]
      exact pow_nonneg (zero_le_one.trans hNi) _
  · intro t
    rw [hEval t]
    calc
      ∑ j : Fin (m + 1), t ^ (j : ℕ) • X j =
          ∑ j ∈ Finset.range (m + 1), t ^ j • coeff j := by
        rw [← Fin.sum_univ_eq_sum_range]
        exact Finset.sum_congr rfl fun j _ => by simp only [coeff, dite_eq_left j.isLt]
      _ = ∑ j ∈ Finset.range (m' + 1), t ^ j • coeff j := by
        refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hm)) ?_
        intro j _ hj
        have hj' : ¬ j < m + 1 := by simpa only [Finset.mem_range] using hj
        simp only [coeff, dite_eq_right hj', smul_zero]
      _ = ∑ j : Fin (m' + 1), t ^ (j : ℕ) • coeff j := (Fin.sum_univ_eq_sum_range _ _).symm

private theorem stateBounds_mono {A : DescentData R} {b b' : ℕ → ℕ} {m m' H H' : ℕ}
    (hN : Tendsto R.scale l atTop) (hb : ∀ j, b j ≤ b' j) (hm : m ≤ m') (hH : H ≤ H')
    (h : StateBounds l R A b m H) : StateBounds l R A b' m' H' := by
  obtain ⟨hPoly, hFactor, hError, hHeights⟩ := h
  refine ⟨logPolynomialWith_mono hN hm hH hPoly, controlledWith_mono hN hb hFactor,
    controlledWith_mono hN hb hError, ?_⟩
  filter_upwards [hHeights, (Real.tendsto_log_atTop.comp hN).eventually_ge_atTop 1] with i hi hS
  have hPower := pow_le_pow_right₀ hS (hb 0)
  exact ⟨fun j k n => rationalEntryHeight_mono (hi.1 j k n) hPower,
    subgroupHeight_mono hi.2.1 hPower, hi.2.2.trans hPower⟩

private theorem centralOutcome_mono {A : DescentData R} {U : ι → ℝ} {b b' : ℕ → ℕ} {H H' : ℕ}
    (hN : Tendsto R.scale l atTop) (hb : ∀ j, b j ≤ b' j) (hH : H ≤ H')
    (h : CentralOutcome l R A U b H) : CentralOutcome l R A U b' H' := by
  obtain ⟨V, Zgroup, L, hL, hData, hFlow⟩ := h
  refine ⟨V, Zgroup, L, controlledWith_mono hN hb hL, ?_, hFlow⟩
  filter_upwards [hData, (Real.tendsto_log_atTop.comp hN).eventually_ge_atTop 1,
    hN.eventually_ge_atTop 1] with i hi hS hNi
  obtain ⟨hHeight, hAbelian, hExp, hV, e₀, Z, hCenter, hApprox, hDirection⟩ := hi
  have hPower := pow_le_pow_right₀ hS (hb 0)
  exact ⟨subgroupHeight_mono hHeight hPower, hAbelian, hExp,
    hV.trans (pow_le_pow_right₀ hNi hH), e₀, Z, hCenter, hApprox.trans hPower, hDirection⟩

private theorem kernelOutcome_mono {A : DescentData R} {U : ι → ℝ} {b b' : ℕ → ℕ}
    {m m' H H' : ℕ} {ρ K₁ K₂ : ℝ}
    (hN : Tendsto R.scale l atTop) (hb : ∀ j, b j ≤ b' j) (hm : m ≤ m') (hH : H ≤ H')
    (h : KernelOutcome l R A U b m H ρ K₁ K₂) : KernelOutcome l R A U b' m' H' ρ K₁ K₂ := by
  obtain ⟨B, χ, r₁, hB, hBounds, ha, haPoly, hData⟩ := h
  refine ⟨B, χ, r₁, hB, stateBounds_mono hN hb hm hH hBounds, controlledWith_mono hN hb ha,
    logPolynomialWith_mono hN hm hH haPoly, ?_⟩
  filter_upwards [hData, (Real.tendsto_log_atTop.comp hN).eventually_ge_atTop 1] with i hi hS
  obtain ⟨hRetained, hSign, hCount, hMember, hNormalize, hLift, hHorizontal, hIntegral,
    hKernel, hDimension, hResidual, hRecurrence⟩ := hi
  exact ⟨hRetained, hSign, hCount, hMember, hNormalize,
    fun j => rationalEntryHeight_mono (hLift j) (pow_le_pow_right₀ hS (hb 0)),
    hHorizontal, hIntegral, hKernel, hDimension, hResidual, hRecurrence⟩

end AssemblyLemmas

/-- Combine the central and character-kernel branches of one descent step. -/
theorem kernelDescent_conditional.{w,u,v}
    (central : SpKernelCentralSpec.centralStatement.{w,u,v})
    (character : SpKernelCharacterSpec.kernelCharacterStatement.{w,u,v})
    (restriction : SpKernelRestrictionSpec.kernelRestrictionStatement.{w,u,v}) :
    kernelDescentStatement.{w,u,v} := by
  intro d k m f
  obtain ⟨c, cW, hcMono, hcPos, _, hEstimates⟩ := SpKernelEstimates.estimates.{w,u,v} d k m
  obtain ⟨cCharacter, _, hCharacter⟩ := character d k
  obtain ⟨cCentral, hCentralPos, hCentral⟩ := central d k m f
  obtain ⟨cKernel, _, hRestriction⟩ := restriction d k m
  let cPayload := cCharacter * (1 + c 0)
  let cDirection := cCharacter * (1 + cW)
  let C := fun j => cCentral j * (1 + cPayload) + cKernel j * (1 + c j + cPayload) +
    cKernel 0 + cDirection
  refine ⟨C, ?_, ?_⟩
  · intro j
    have hPos : 0 < cCentral j * (1 + cPayload) := Nat.mul_pos (hCentralPos j) (by omega)
    dsimp only [C]
    omega
  intro D Δ b H K hD hΔ hWidth hbMono hbPos hK
  let q := fun j => c j * (1 + b 0 + SpScaleSpec.K0 D)
  let p := cCharacter * (1 + q 0 + SpScaleSpec.a0 D + SpScaleSpec.A1 D)
  let HZ := cCharacter * (1 + cW * (1 + H))
  let budget := fun j => 1 + b j + SpScaleSpec.a0 D + SpScaleSpec.A1 D + SpScaleSpec.K0 D
  have hqMono : Monotone q := fun _ _ hj => Nat.mul_le_mul_right _ (hcMono hj)
  have hbq : b 0 ≤ q 0 :=
    (show b 0 ≤ 1 + b 0 + SpScaleSpec.K0 D by omega).trans
      (Nat.le_mul_of_pos_left _ (hcPos 0))
  obtain ⟨K₁, K₂, hK₁, hK₂, hBranches⟩ := hCharacter D (q 0) (cW * (1 + H)) Δ K hD hΔ hWidth hK
  obtain ⟨ρ, hρ, hKernel⟩ := hRestriction K K₁ K₂ hK hK₁ hK₂
  refine ⟨ρ, K₁, K₂, hρ, hK₁, hK₂, ?_⟩
  intro ι l R A U hd hk hf hA hBounds hGram hRecords
  have hList := hRecords.mono fun _ hi => hi.1
  have hSelected : IsSelected l A D U :=
    ⟨K, hList.mono fun _ hi => ⟨hi.2.1, fun e => hi.2.2.2 e e.property⟩⟩
  obtain ⟨hCorrection, hEst⟩ := hEstimates l R A D H U b hd hk hA hSelected hBounds hbPos
  have hReference : ReferenceBounds l A U (q 0) (cW * (1 + H)) :=
    hEst.mono fun _ hi e₀ => ⟨hi.1 e₀, hi.2 e₀⟩
  have hRational : ∀ᶠ i in l,
      IsCharacterTestList D K (R.scale i) (R.primeScale i) (R.radius i) (R.positions i)
        (A.center i) (A.sign i) (U i) (A.retained i) ∧
      (∃ e, HasLieDimension R i (A.subgroup i) (e + 1)) ∧
      (R.basis i).structureConstantsHeightAtMost (logScale R i ^ q 0) ∧
      (R.basis i).subgroupHeightAtMost (A.subgroup i) (logScale R i ^ q 0) := by
    filter_upwards [hRecords, hBounds.2.2.2,
      (Real.tendsto_log_atTop.comp hA.1.1).eventually_ge_atTop 1] with i hi hHeight hS
    have hPower := pow_le_pow_right₀ hS hbq
    exact ⟨hi.1, hi.2, fun j k n => rationalEntryHeight_mono (hHeight.1 j k n) hPower,
      subgroupHeight_mono hHeight.2.1 hPower⟩
  obtain ⟨I, ref, hCentralPayload, hKernelPayload⟩ := hBranches l R A U hd hk hA hGram hRational hReference

  have hLeft : l ⊓ 𝓟 I ≤ l := inf_le_left
  have hRight : l ⊓ 𝓟 Iᶜ ≤ l := inf_le_left
  have hCentralOutcome := hCentral (l ⊓ 𝓟 I) R A D p H HZ U b ref hd hk hf
    (descentState_filter_mono hLeft hA)
    (by obtain ⟨K', h⟩ := hSelected; exact ⟨K', h.filter_mono hLeft⟩)
    (stateBounds_filter_mono hLeft hBounds) hbMono hbPos hCentralPayload
  have hKernelOutcome := hKernel (l ⊓ 𝓟 Iᶜ) R A U D H p b q hd hk hbMono hqMono
    (descentState_filter_mono hRight hA) (stateBounds_filter_mono hRight hBounds)
    (hList.filter_mono hRight) (fun C hC j => (hCorrection C hC j).filter_mono hRight)
    (hKernelPayload.mono fun _ ⟨e₀, _, hPayload⟩ => ⟨e₀, hPayload⟩)

  have hCorrectionBudget (j : ℕ) : 1 + b 0 + SpScaleSpec.K0 D ≤ budget j := by
    have := hbMono (Nat.zero_le j)
    dsimp [budget]
    omega
  have hPayloadBudget (j : ℕ) : p ≤ cPayload * budget j := by
    calc
      p = cCharacter * ((1 + SpScaleSpec.a0 D + SpScaleSpec.A1 D) + q 0) := by dsimp [p]; ring
      _ ≤ cCharacter * (budget j + c 0 * budget j) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add (by dsimp [budget]; omega)
          (Nat.mul_le_mul_left _ (hCorrectionBudget j)))
      _ = cPayload * budget j := by dsimp [cPayload]; ring
  have hCentralBudget (j : ℕ) : cCentral j * (1 + p + b j + SpScaleSpec.K0 D) ≤ C j * budget j := by
    calc
      _ = cCentral j * ((1 + b j + SpScaleSpec.K0 D) + p) := by ring
      _ ≤ cCentral j * (budget j + cPayload * budget j) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add (by dsimp [budget]; omega) (hPayloadBudget j))
      _ = (cCentral j * (1 + cPayload)) * budget j := by ring
      _ ≤ C j * budget j := Nat.mul_le_mul_right _ (by dsimp only [C]; omega)
  have hKernelBudget (j : ℕ) : cKernel j * (1 + b j + q j + p) ≤ C j * budget j := by
    calc
      _ ≤ cKernel j * (budget j + c j * budget j + cPayload * budget j) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.add_le_add (by dsimp [budget]; omega)
          (Nat.mul_le_mul_left _ (hCorrectionBudget j))) (hPayloadBudget j))
      _ = (cKernel j * (1 + c j + cPayload)) * budget j := by ring
      _ ≤ C j * budget j := Nat.mul_le_mul_right _ (by dsimp only [C]; omega)
  have hDirection : HZ ≤ C 0 * (1 + H) := by
    calc
      HZ ≤ cCharacter * ((1 + H) + cW * (1 + H)) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_right (by omega) _)
      _ = cDirection * (1 + H) := by dsimp [cDirection]; ring
      _ ≤ C 0 * (1 + H) := Nat.mul_le_mul_right _ (by dsimp only [C]; omega)
  have hKernelCoef : cKernel 0 ≤ C 0 := by dsimp only [C]; omega
  exact ⟨I, centralOutcome_mono (hA.1.1.mono_left hLeft) hCentralBudget hDirection hCentralOutcome,
    kernelOutcome_mono (hA.1.1.mono_left hRight) hKernelBudget
      (Nat.mul_le_mul_right _ hKernelCoef) (Nat.mul_le_mul_right _ hKernelCoef) hKernelOutcome⟩

end

end LocalUniformity.SpKernel

universe v8_closure_9db23305fe327840_u0 v8_closure_9db23305fe327840_u1 v8_closure_9db23305fe327840_u2
theorem _root_.«LocalUniformity».«SpKernel».«kernelDescent» : _root_.«LocalUniformity».«SpKernelSpec».«kernelDescentStatement».{v8_closure_9db23305fe327840_u0, v8_closure_9db23305fe327840_u1, v8_closure_9db23305fe327840_u2} :=
  @_root_.«LocalUniformity».«SpKernel».«kernelDescent_conditional».{v8_closure_9db23305fe327840_u0, v8_closure_9db23305fe327840_u1, v8_closure_9db23305fe327840_u2} (@_root_.«LocalUniformity».«SpKernelCentral».«central».{v8_closure_9db23305fe327840_u0, v8_closure_9db23305fe327840_u1, v8_closure_9db23305fe327840_u2}) (@_root_.«LocalUniformity».«SpKernelCharacter».«kernelCharacter».{v8_closure_9db23305fe327840_u0, v8_closure_9db23305fe327840_u1, v8_closure_9db23305fe327840_u2}) (@_root_.«LocalUniformity».«SpKernelRestriction».«kernelRestriction».{v8_closure_9db23305fe327840_u0, v8_closure_9db23305fe327840_u1, v8_closure_9db23305fe327840_u2})
