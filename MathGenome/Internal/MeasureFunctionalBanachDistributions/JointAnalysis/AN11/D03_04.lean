import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.D03_04
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.C02_04
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.D03_01
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.CompactFrequency

noncomputable section
namespace JointAnalysis.AN11
open TopologicalSpace P102.U4 Filter Set
open JointAnalysis.AN07 (splitCoords productOpen productTest)
open scoped Topology
namespace Tensor
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {a b c : ℕ} {U : Opens (Space a)} {V : Opens (Space b)}

private theorem absorb (P : Space c →L[ℝ] Space a) (Q : Space c →L[ℝ] Space b)
    (F : Space a → ℂ) (G : Space b → ℂ)
    {Γ : Set (Space a)} (ho : IsOpenCone Γ) (hr : RapidDecayOn F Γ)
    {ζ : Space c} (hz : P ζ ∈ Γ)
    (hg : ∃ m : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ y, ‖G y‖ ≤ B * (1 + ‖y‖)^m) :
    ∃ Δ, IsOpenCone Δ ∧ ζ ∈ Δ ∧ RapidDecayOn (fun w => F (P w) * G (Q w)) Δ := by
  have hp : 0 < ‖P ζ‖ := norm_pos_iff.mpr (fun h => ho.2.1 (h ▸ hz))
  let K := 1 + ‖ζ‖ / ‖P ζ‖
  have hk : 1 ≤ K := le_add_of_nonneg_right (by positivity)
  have hk' : 0 < K := by linarith
  let Δ := P ⁻¹' Γ ∩ {w | ‖w‖ < K * ‖P w‖}
  refine ⟨Δ, ⟨(ho.1.preimage P.continuous).inter
    (isOpen_lt continuous_norm (continuous_const.mul P.continuous.norm)), ?_, ?_⟩,
    ⟨hz, ?_⟩, ?_⟩
  · intro h
    exact ho.2.1 (by simpa using (show P 0 ∈ Γ from h.1))
  · rintro w ⟨hw, hl⟩ t ht
    refine ⟨show P (t • w) ∈ Γ by rw [map_smul]; exact ho.2.2 _ hw _ ht, ?_⟩
    change ‖t • w‖ < K * ‖P (t • w)‖
    rw [map_smul, norm_smul, norm_smul, Real.norm_of_nonneg ht.le, mul_left_comm K]
    exact mul_lt_mul_of_pos_left hl ht
  · change ‖ζ‖ < K * ‖P ζ‖
    dsimp [K]
    rw [add_mul, div_mul_cancel₀ _ hp.ne']
    linarith
  obtain ⟨m,B,hB,hG⟩ := hg
  intro N
  obtain ⟨A,hA⟩ := hr (N+m)
  let L := 1 + ‖Q‖
  have hL : 0 < L := by unfold L; positivity
  refine ⟨A * (B * L^m) * K^(N+m), ?_⟩
  rintro w ⟨hw,hl⟩
  change ‖w‖ < K * ‖P w‖ at hl
  have h₁ : 1 + ‖w‖ ≤ K * (1 + ‖P w‖) := by linarith
  have h₂ : 1 + ‖Q w‖ ≤ L * (1 + ‖w‖) := by
    unfold L
    nlinarith [Q.le_opNorm w, norm_nonneg Q, norm_nonneg w]
  have hf := hA (P w) hw
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)] at hf
  rw [norm_mul, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc
    _ ≤ ‖F (P w)‖ * (B * (L * (1 + ‖w‖))^m) * (1 + ‖w‖)^N := by
      gcongr
      exact (hG _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₂ m) hB)
    _ = ‖F (P w)‖ * (1 + ‖w‖)^(N+m) * (B * L^m) := by rw [mul_pow, pow_add]; ring
    _ ≤ ‖F (P w)‖ * (K * (1 + ‖P w‖))^(N+m) * (B * L^m) := by gcongr
    _ = (‖F (P w)‖ * (1 + ‖P w‖)^(N+m)) * (B * L^m) * K^(N+m) := by
      rw [mul_pow]; ring
    _ ≤ _ := by gcongr

private theorem nearOne {x : Space a} (hx : x ∈ U) :
    ∃ f : TestSpace ℂ U, ∀ᶠ y in 𝓝 x, f y = 1 := by
  obtain ⟨χ, _, W, hw, _, hχ⟩ := P102.U4.cutoff a U ⟨{x}, isCompact_singleton⟩
    (singleton_subset_iff.mpr hx)
  refine ⟨TestFunction.postcompCLM Complex.ofRealCLM χ, ?_⟩
  filter_upwards [W.isOpen.mem_nhds (hw (mem_singleton x))] with y hy
  change (χ y : ℂ) = 1
  rw [hχ y hy, Complex.ofReal_one]

private theorem kill {u : DistributionSpace ℂ U} {x : Space a}
    (hx : x ∈ U) (hs : x ∉ relativeSupport u) :
    ∃ f : TestSpace ℂ U, (∀ᶠ y in 𝓝 x, f y = 1) ∧ ∀ ξ, localizedFourier u f ξ = 0 := by
  have hv : x ∈ vanishingRegion u := Classical.byContradiction fun h => hs ⟨hx,h⟩
  obtain ⟨A, ⟨ho,hi,ha⟩, hA⟩ := mem_sUnion.mp hv
  obtain ⟨g,hg⟩ := nearOne (U := ⟨A,ho⟩) hA
  let f : TestSpace ℂ U := ⟨g,g.contDiff,g.hasCompactSupport,g.tsupport_subset.trans hi⟩
  refine ⟨f,hg,fun ξ => ?_⟩
  apply ha
  let e := Expected.planeWaveValue (WithLp.toLp 2 (fun j => (ξ j : ℂ)))
  exact (tsupport_mul_subset_right (f := e.val) (g := ⇑g)).trans g.tsupport_subset

private theorem growth (v : DistributionSpace ℂ V) (g : TestSpace ℂ V) :
    ∃ m : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ y, ‖localizedFourier v g y‖ ≤ B * (1 + ‖y‖)^m := by
  obtain ⟨h,he⟩ := localizedFourier_spec v g
  rw [he]
  obtain ⟨m,hm⟩ := (compactFrequency (localize v g) h).2.2
  exact ⟨m, hm []⟩

variable {W : Opens (Space c)} {T : DistributionSpace ℂ W}
  {u : DistributionSpace ℂ U} {v : DistributionSpace ℂ V}

private theorem factor (P : Space c →L[ℝ] Space a) (Q : Space c →L[ℝ] Space b)
    {z ζ : Space c} (hw : (z,ζ) ∈ wavefrontSet T)
    (hx : P z ∈ U) (hy : Q z ∈ V)
    (lift : ∀ (f : TestSpace ℂ U) (g : TestSpace ℂ V),
      (∀ᶠ x in 𝓝 (P z), f x = 1) → (∀ᶠ y in 𝓝 (Q z), g y = 1) →
      ∃ χ : TestSpace ℂ W, (∀ᶠ w in 𝓝 z, χ w = 1) ∧
        localizedFourier T χ = fun w => localizedFourier u f (P w) * localizedFourier v g (Q w)) :
    (P z,P ζ) ∈ wavefrontSetZero u := by
  obtain ⟨g,hg⟩ := nearOne hy
  by_cases h : P ζ = 0
  · right
    refine ⟨?_, h⟩
    by_contra hs
    obtain ⟨f,hf,hzero⟩ := kill hx hs
    obtain ⟨χ,hχ,he⟩ := lift f g hf hg
    apply hw.2.2
    refine ⟨χ,hχ,{0}ᶜ,⟨isClosed_singleton.isOpen_compl,by simp,?_⟩,hw.2.1,?_⟩
    · intro w hn t ht
      exact smul_ne_zero ht.ne' (show w ≠ 0 from hn)
    · rw [he]
      intro N
      exact ⟨0,fun w _ => by simp [hzero]⟩
  left
  refine ⟨hx,h,?_⟩
  rintro ⟨f,hf,Γ,ho,hζ,hr⟩
  obtain ⟨χ,hχ,he⟩ := lift f g hf hg
  apply hw.2.2
  refine ⟨χ,hχ,?_⟩
  rw [he]
  exact absorb P Q _ _ ho hr hζ (growth v g)

private def modulate (f : TestSpace ℂ U) (ξ : Space a) : TestSpace ℂ U :=
  let e := Expected.planeWaveValue (WithLp.toLp 2 (fun j => (ξ j : ℂ)))
  coefficientTestProduct ⟨e.val, e.property.1.mono (Set.subset_univ _)⟩ f

private theorem modulate_eval (f : TestSpace ℂ U) (ξ x : Space a) :
    modulate f ξ x =
      Complex.exp (-2 * Real.pi * Complex.I * ∑ j : Fin a, (x j : ℂ) * (ξ j : ℂ)) * f x := rfl

variable {S : DistributionSpace ℂ (productOpen U V)}

theorem localized_product (ht : IteratedPairing (splitCoords a b).symm u v S)
    (f : TestSpace ℂ U) (g : TestSpace ℂ V) (w : Space (a+b)) :
    localizedFourier S (productTest f g) w =
      localizedFourier u f (splitCoords a b w).1 * localizedFourier v g (splitCoords a b w).2 := by
  apply separated ht (modulate (productTest f g) w)
    (modulate f (splitCoords a b w).1) (modulate g (splitCoords a b w).2)
  intro x y
  let E := splitCoords a b
  have hs (p : Space (a+b)) :
      (∑ j : Fin (a+b), (p j : ℂ) * (w j : ℂ)) =
        (∑ j : Fin a, ((E p).1 j : ℂ) * ((E w).1 j : ℂ)) +
        (∑ j : Fin b, ((E p).2 j : ℂ) * ((E w).2 j : ℂ)) := by
    rw [Fin.sum_univ_add]
    rfl
  have he (p) : productTest f g p = f (E p).1 * g (E p).2 := rfl
  rw [modulate_eval,modulate_eval,modulate_eval,hs,he]
  change _ = _
  simp only [E, ContinuousLinearEquiv.apply_symm_apply, mul_add, Complex.exp_add]
  ring

end Tensor

open Tensor

theorem tensorWavefront : Expected.tensorWavefront := by
  intro a b U V u v T ht z ζ hw
  let E := splitCoords a b
  let P := (ContinuousLinearMap.fst ℝ (Space a) (Space b)).comp E.toContinuousLinearMap
  let Q := (ContinuousLinearMap.snd ℝ (Space a) (Space b)).comp E.toContinuousLinearMap
  change (z,ζ) ∈ wavefrontSet T at hw
  have hx : P z ∈ U := hw.1.1
  have hy : Q z ∈ V := hw.1.2
  have hcut (f : TestSpace ℂ U) (g : TestSpace ℂ V)
      (hf : ∀ᶠ x in 𝓝 (P z), f x = 1) (hg : ∀ᶠ y in 𝓝 (Q z), g y = 1) :
      ∀ᶠ p in 𝓝 z, productTest f g p = 1 := by
    filter_upwards [P.continuous.continuousAt.eventually hf,
      Q.continuous.continuousAt.eventually hg] with p hp hq
    change f (P p) * g (Q p) = 1
    rw [hp,hq,one_mul]
  refine ⟨?_,factor (u := u) (v := v) P Q hw hx hy ?_,
    factor (u := v) (v := u) Q P hw hy hx ?_⟩
  · by_contra! h
    apply hw.2.1
    apply E.injective
    rw [map_zero]
    exact Prod.ext h.1 h.2
  · intro f g hf hg
    exact ⟨productTest f g, hcut f g hf hg, funext (localized_product ht f g)⟩
  · intro g f hg hf
    refine ⟨productTest f g, hcut f g hf hg, funext fun w => ?_⟩
    exact (localized_product ht f g w).trans (mul_comm _ _)

end JointAnalysis.AN11
