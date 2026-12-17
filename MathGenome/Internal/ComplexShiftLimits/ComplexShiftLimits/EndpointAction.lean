import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.EndpointAction
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Quotient
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Drift
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.CentreRotation

open Filter
open scoped Topology

namespace ComplexShiftLimits

open EndpointActionSpec ComplexModelSpec PhaseModelSpec QuotientSpec
open FiniteTestNecessitySpec (sourceData)
open TopLawSpec (PhaseModel)
open ShiftSpec (Positive)

noncomputable section

/-- Use nearby positive integral cutoffs whose ratio to the original ones
tends to the prescribed real number. -/
private theorem rescaledCutoffs {c : ℝ} (hc : 0 < c) {N : ℕ → Positive}
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop) :
    ∃ M : ℕ → Positive, Tendsto (fun j => (M j : ℕ)) atTop atTop ∧
      Tendsto (fun j => (M j : ℝ) / (N j : ℝ)) atTop (𝓝 c) := by
  let M (j : ℕ) : Positive := ⟨⌊c * (N j : ℝ)⌋₊ + 1, Nat.succ_pos _⟩
  have hNreal : Tendsto (fun j => (N j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_iff.mpr hN
  have hlo (j : ℕ) : c * (N j : ℝ) ≤ (M j : ℝ) := by
    change c * (N j : ℝ) ≤ ((⌊c * (N j : ℝ)⌋₊ + 1 : ℕ) : ℝ)
    push_cast
    exact (Nat.lt_floor_add_one _).le
  have hhi (j : ℕ) : (M j : ℝ) ≤ c * (N j : ℝ) + 1 := by
    change ((⌊c * (N j : ℝ)⌋₊ + 1 : ℕ) : ℝ) ≤ c * (N j : ℝ) + 1
    push_cast
    exact add_le_add_left (Nat.floor_le (by positivity)) 1
  refine ⟨M, tendsto_natCast_atTop_iff.mp
    (tendsto_atTop_mono hlo (hNreal.const_mul_atTop hc)), ?_⟩
  have hupper : Tendsto (fun j => c + (N j : ℝ)⁻¹) atTop (𝓝 c) := by
    simpa only [add_zero, Function.comp_def] using tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp hNreal)
  refine tendsto_const_nhds.squeeze hupper (fun j => ?_) (fun j => ?_)
  · exact (le_div_iff₀ (by positivity)).2 (hlo j)
  · rw [← one_div, ← mul_div_cancel_right₀ c (by positivity : (N j : ℝ) ≠ 0), ← add_div]
    exact div_le_div_of_nonneg_right (hhi j) (by positivity)

private theorem rescaledWindow {c : ℝ} (hc : 0 < c) {M N : ℕ → Positive}
    (h : Tendsto (fun j => (M j : ℝ) / (N j : ℝ)) atTop (𝓝 c)) :
    ∃ A : ℝ, 1 < A ∧
      ∀ᶠ j in atTop, (M j : ℝ) ≤ A * (N j : ℝ) ∧ (N j : ℝ) ≤ A * (M j : ℝ) := by
  let A : ℝ := 1 + c + c⁻¹
  have hA : 1 < A := by dsimp [A]; linarith [inv_pos.mpr hc]
  have hcA : c < A := by dsimp [A]; linarith [inv_pos.mpr hc]
  have hAc : 1 / A < c := by
    apply (div_lt_iff₀ (zero_lt_one.trans hA)).2
    have he : c * c⁻¹ = 1 := mul_inv_cancel₀ hc.ne'
    dsimp [A]
    nlinarith [mul_pos hc hc]
  refine ⟨A, hA, ?_⟩
  filter_upwards [h.eventually_lt_const hcA, h.eventually_const_lt hAc] with j hj₁ hj₂
  have hpos : (0 : ℝ) < (N j : ℝ) := by positivity
  have h₂ := (lt_div_iff₀ hpos).1 hj₂
  rw [one_div, inv_mul_eq_div] at h₂
  refine ⟨((div_lt_iff₀ hpos).1 hj₁).le, ?_⟩
  simpa only [mul_comm] using ((div_lt_iff₀ (zero_lt_one.trans hA)).1 h₂).le

private theorem rescaleFixedCentre (B : Set Nat.Primes) (a : RadialSpec.RadialLogWeights B)
    (ha : RadialSpec.AdmissibleRadial B a) (w : ShiftSpec.Phase)
    (hw : ResidueSpec.AdmissiblePhase w) {c t ℓ : ℝ} (hc : 0 < c) {η : Circle}
    (h : (ℓ, η) ∈ ShiftSpec.cutoffClusterSet (complexCentrePair B a w t)) :
    (ℓ, η * Circle.exp (t * Real.log c)) ∈
      ShiftSpec.cutoffClusterSet (complexCentrePair B a w t) := by
  obtain ⟨N, hN, hlim⟩ := h
  obtain ⟨M, hM, hratio⟩ := rescaledCutoffs hc hN
  obtain ⟨A, hA, hwindow⟩ := rescaledWindow hc hratio
  have hrad : Tendsto (fun j => RadialSpec.radialCentre B a (M j) -
      RadialSpec.radialCentre B a (N j)) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    have hbound := radialCentreWindow B a ha A hA ε hε
    filter_upwards [hN.eventually hbound, hM.eventually hbound, hwindow] with j hjN hjM hj
    rw [Real.dist_eq, sub_zero]
    rcases le_total (N j : ℕ) (M j : ℕ) with hNM | hMN
    · exact hjN _ hNM hj.1
    · rw [abs_sub_comm]
      exact hjM _ hMN hj.2
  have hrot : Tendsto (fun j => ResidueSpec.centreRotation w (M j) /
      ResidueSpec.centreRotation w (N j)) atTop (𝓝 1) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    have hbound := centreRotationUniform w hw A hA ε hε
    filter_upwards [hN.eventually hbound, hM.eventually hbound, hwindow] with j hjN hjM hj
    rcases le_total (N j : ℕ) (M j : ℕ) with hNM | hMN
    · exact hjN _ hNM hj.1
    · have hd (z : Circle) : dist z⁻¹ 1 = dist z 1 := by
        change dist ((z⁻¹ : Circle) : ℂ) (1 : ℂ) = dist (z : ℂ) 1
        rw [Circle.coe_inv_eq_conj, Complex.dist_conj_comm, map_one]
      rw [← inv_div, hd]
      exact hjM _ hMN hj.2
  have htwist : Tendsto (fun j => Circle.exp (t * Real.log ((M j : ℝ) / (N j : ℝ))))
      atTop (𝓝 (Circle.exp (t * Real.log c))) :=
    Circle.exp.continuous.continuousAt.tendsto.comp
      (((Real.continuousAt_log hc.ne').tendsto.comp hratio).const_mul t)
  have hrad' : Tendsto (fun j => RadialSpec.radialCentre B a (M j)) atTop (𝓝 ℓ) := by
    have hlimrad : Tendsto (fun j => RadialSpec.radialCentre B a (N j)) atTop (𝓝 ℓ) :=
      hlim.fst_nhds
    simpa only [zero_add, sub_add_cancel] using hrad.add hlimrad
  have hphase : Tendsto (fun j => fixedPhaseCentre w t (M j))
      atTop (𝓝 (η * Circle.exp (t * Real.log c))) := by
    have hh := hlim.snd_nhds.mul (hrot.mul htwist)
    rw [one_mul] at hh
    apply hh.congr
    intro j
    change (ResidueSpec.centreRotation w (N j) * Circle.exp (t * Real.log (N j : ℝ))) *
      (ResidueSpec.centreRotation w (M j) / ResidueSpec.centreRotation w (N j) *
        Circle.exp (t * Real.log ((M j : ℝ) / (N j : ℝ)))) =
      ResidueSpec.centreRotation w (M j) * Circle.exp (t * Real.log (M j : ℝ))
    rw [Real.log_div (by positivity) (by positivity), mul_sub, Circle.exp_sub]
    rw [mul_mul_mul_comm, mul_div_cancel, mul_div_cancel]
  exact ⟨M, hM, hrad'.prodMk_nhds hphase⟩

theorem rescaleModelAdmissible : rescaleModelAdmissibleStatement := by
  intro c hc m hm
  cases m with
  | zero => exact hm
  | nonzero B a ℓ p =>
    cases p with
    | haar => exact hm
    | moving => exact hm
    | fixed r χ w t η =>
      obtain ⟨ha, hw, hcentre, hbad⟩ := hm
      exact ⟨ha, hw, rescaleFixedCentre B a ha w hw hc hcentre, hbad⟩

private def rescaleTop (c : ℝ) : PhaseModel → PhaseModel
  | .fixed t η => .fixed t (η * Circle.exp (t * Real.log c))
  | .moving d β => .moving d ((c ^ (d : ℕ))⁻¹ * β)

private theorem rescaleTopDegree {c : ℝ} (hc : 0 < c) (s : PhaseModel) :
    (rescaleTop c s).degree = s.degree := by
  cases s with
  | fixed => rfl
  | moving d β =>
    simp [rescaleTop, TopLawSpec.PhaseModel.degree, mul_eq_zero, hc.ne']

private theorem rescaleTopParameters (c : ℝ) (Ξ : Set Circle)
    {s₁ s₂ : PhaseModel} (h : TopParametersAgree Ξ s₁ s₂) :
    TopParametersAgree Ξ (rescaleTop c s₁) (rescaleTop c s₂) := by
  cases s₁ <;> cases s₂
  · obtain ⟨rfl, hη⟩ := h
    exact ⟨rfl, by simpa [rescaleTop] using hη⟩
  · exact h.elim
  · exact h.elim
  · obtain ⟨rfl, rfl, hΞ, hzero | hone⟩ := h
    · exact ⟨rfl, rfl, hΞ, Or.inl (by simp [hzero])⟩
    · exact ⟨rfl, rfl, hΞ, Or.inr hone⟩

private theorem rescaleTopPower {c : ℝ} (hc : 0 < c) {B χ₁ χ₂ w₁ w₂ s₁ s₂}
    (hk : PhaseModel.degree s₁ = PhaseModel.degree s₂)
    (hp : ∀ p ∉ B, LocalPairsSpec.localPhasePair χ₁ w₁ p = LocalPairsSpec.localPhasePair χ₂ w₂ p)
    (he : TopPowerAgreement B χ₁ χ₂ w₁ w₂ s₁ s₂) :
    TopPowerAgreement B χ₁ χ₂ w₁ w₂ (rescaleTop c s₁) (rescaleTop c s₂) := by
  have hh := (Quotient.topParameters B χ₁ χ₂ w₁ w₂ s₁ s₂ hk hp).mp he
  refine (Quotient.topParameters B χ₁ χ₂ w₁ w₂ _ _ ?_ hp).mpr ?_
  · simpa only [rescaleTopDegree hc] using hk
  · simpa only [rescaleTopDegree hc] using rescaleTopParameters c _ hh

private theorem rescaleRootOrder (c : ℝ) (p : PhaseModelData) :
    PhaseModelSpec.phaseModelRootOrder (rescalePhaseData c p) = PhaseModelSpec.phaseModelRootOrder p := by
  cases p <;> rfl

private theorem rescaleSourceData (c : ℝ) (p : PhaseModelData) :
    sourceData (rescalePhaseData c p) =
      (sourceData p).map (fun x => (x.1, x.2.1, rescaleTop c x.2.2.1, x.2.2.2)) := by
  cases p <;> rfl

private theorem rescalePhaseAgreement {c : ℝ} (hc : 0 < c) {B p₁ p₂}
    (h : PhaseAgreement B p₁ p₂) :
    PhaseAgreement B (rescalePhaseData c p₁) (rescalePhaseData c p₂) := by
  unfold PhaseAgreement at h ⊢
  rw [rescaleRootOrder, rescaleRootOrder, rescaleSourceData, rescaleSourceData]
  obtain ⟨hr, h⟩ := h
  refine ⟨hr, ?_⟩
  cases h₁ : sourceData p₁ <;> cases h₂ : sourceData p₂
  · trivial
  · simp only [h₁, h₂] at h
  · simp only [h₁, h₂] at h
  · rename_i d₁ d₂
    obtain ⟨χ₁, w₁, s₁, ν₁⟩ := d₁
    obtain ⟨χ₂, w₂, s₂, ν₂⟩ := d₂
    rw [h₁, h₂] at h
    obtain ⟨hn, hk, hp, he⟩ := h
    exact ⟨hn, (rescaleTopDegree hc s₁).trans (hk.trans (rescaleTopDegree hc s₂).symm),
      hp, rescaleTopPower hc hk hp he⟩

theorem rescaleModelsLawEq : rescaleModelsLawEqStatement := by
  intro c hc m₁ m₂ h₁ h₂ he
  have h := (Quotient.equalityOfLaws m₁ m₂ h₁ h₂).mp he
  refine (Quotient.equalityOfLaws _ _ (rescaleModelAdmissible c hc m₁ h₁)
    (rescaleModelAdmissible c hc m₂ h₂)).mpr ?_
  cases m₁ <;> cases m₂
  · exact h
  · exact h
  · exact h
  · exact ⟨h.1, rescalePhaseAgreement hc h.2⟩

private theorem rescaleModelOne (m : ComplexModelData) : rescaleModelData 1 m = m := by
  cases m with
  | zero => rfl
  | nonzero B a ℓ p => cases p <;> simp [rescaleModelData, rescalePhaseData, Circle.exp_zero]

private theorem rescaleModelMul {c v : ℝ} (hc : 0 < c) (hv : 0 < v) (m : ComplexModelData) :
    rescaleModelData c (rescaleModelData v m) = rescaleModelData (c * v) m := by
  cases m with
  | zero => rfl
  | nonzero B a ℓ p =>
    cases p with
    | haar => rfl
    | fixed =>
      simp only [rescaleModelData, rescalePhaseData, Real.log_mul hc.ne' hv.ne', mul_add, Circle.exp_add]
      congr 2
      ac_rfl
    | moving =>
      simp only [rescaleModelData, rescalePhaseData, mul_pow]
      congr 2
      field_simp [hc.ne', hv.ne']

theorem endpointActionModel : endpointActionModelStatement := by
  intro c hc m hm
  let μ : ComplexModelLaws := ⟨complexModelLaw m, ⟨m, hm, rfl⟩⟩
  obtain ⟨hchosen, heq⟩ := μ.property.choose_spec
  change (endpointAction c μ).val = _
  unfold endpointAction
  rw [dite_eq_left (rescaleModelAdmissible c hc _ hchosen)]
  exact rescaleModelsLawEq c hc _ m hchosen hm heq

theorem endpointActionOne : endpointActionOneStatement := by
  intro μ
  obtain ⟨m, hm, he⟩ := μ.property
  have hμ : μ = ⟨complexModelLaw m, ⟨m, hm, rfl⟩⟩ := Subtype.ext he.symm
  apply Subtype.ext
  rw [hμ, endpointActionModel 1 one_pos m hm, rescaleModelOne]

theorem endpointActionMul : endpointActionMulStatement := by
  intro c v hc hv μ
  obtain ⟨m, hm, he⟩ := μ.property
  have hμ : μ = ⟨complexModelLaw m, ⟨m, hm, rfl⟩⟩ := Subtype.ext he.symm
  have hvμ : endpointAction v μ =
      ⟨complexModelLaw (rescaleModelData v m), ⟨_, rescaleModelAdmissible v hv m hm, rfl⟩⟩ :=
    Subtype.ext (by rw [hμ]; exact endpointActionModel v hv m hm)
  apply Subtype.ext
  rw [hvμ, endpointActionModel c hc _ (rescaleModelAdmissible v hv m hm), hμ,
    endpointActionModel (c * v) (mul_pos hc hv) m hm, rescaleModelMul hc hv]

abbrev rescalePhaseData := EndpointActionSpec.rescalePhaseData
abbrev rescaleModelData := EndpointActionSpec.rescaleModelData
abbrev ComplexModelLaws := EndpointActionSpec.ComplexModelLaws
abbrev endpointAction := EndpointActionSpec.endpointAction

end
end ComplexShiftLimits
