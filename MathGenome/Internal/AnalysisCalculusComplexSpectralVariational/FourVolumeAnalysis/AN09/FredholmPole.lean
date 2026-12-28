import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.FredholmPole
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.FredholmSchur
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Normed.Module.FiniteDimension
noncomputable section
namespace FourVolumeAnalysis.AN09.FredholmPole
open ContinuousLinearMap Filter FredholmSchur
open scoped Topology
variable {X M N : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup M] [NormedSpace ℂ M] [CompleteSpace M]
    [NormedAddCommGroup N] [NormedSpace ℂ N] [FiniteDimensional ℂ N]
    {a : ℂ}

private theorem adj {s : Set ℂ} (L : ℂ → N →L[ℂ] N) (hl : DifferentiableOn ℂ L s) :
    ∃ W : ℂ → N →L[ℂ] N, DifferentiableOn ℂ W s ∧
      ∀ z n, L z (W z n) = LinearMap.det (L z).toLinearMap • n := by
  let b := Module.finBasis ℂ N
  let T := fun z => LinearMap.toMatrix b b (L z).toLinearMap
  let W := fun z => (Matrix.toLin b b (T z).adjugate).toContinuousLinearMap
  refine ⟨W, ?_, ?_⟩
  · let e := ((Matrix.ofLinearEquiv ℂ).trans (Matrix.toLin b b)).trans
      LinearMap.toContinuousLinearMap
    suffices h : DifferentiableOn ℂ (fun z i j => (T z).adjugate i j) s from
      e.toLinearMap.toContinuousLinearMap.differentiable.comp_differentiableOn h
    apply differentiableOn_pi.mpr
    intro i
    apply differentiableOn_pi.mpr
    intro j
    simp only [Matrix.adjugate_apply, Matrix.det_apply']
    apply DifferentiableOn.fun_sum
    intro σ _
    apply DifferentiableOn.const_mul
    apply DifferentiableOn.fun_finsetProd
    intro k _
    simp only [Matrix.updateRow_apply]
    split_ifs
    · exact differentiableOn_const _
    · exact (b.coord (σ k)).toContinuousLinearMap.differentiable.comp_differentiableOn
        (hl.clm_apply (differentiableOn_const _))
  · intro z n
    have h := congrArg (Matrix.toLin b b) (Matrix.mul_adjugate (T z))
    rw [Matrix.toLin_mul b b b, map_smul, Matrix.toLin_one] at h
    simp only [T, Matrix.toLin_toMatrix, LinearMap.det_toMatrix] at h
    exact DFunLike.congr_fun h n

private theorem slopeAn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → E} (hf : AnalyticAt ℂ f a) : AnalyticAt ℂ (dslope f a) a := by
  obtain ⟨_,hp⟩ := hf
  exact ⟨_,hp.has_fpower_series_dslope_fslope⟩

private theorem expansion (m : ℕ) (P : ℂ → N →L[ℂ] X) (Q : ℂ → X →L[ℂ] N)
    (hp : AnalyticAt ℂ P a) (hq : AnalyticAt ℂ Q a) :
    ∃ (c : ℕ → X →L[ℂ] X) (H : ℂ → X →L[ℂ] X),
      AnalyticAt ℂ H a ∧ (∀ k < m, FiniteDimensional ℂ (c k).range) ∧
      ∀ z : ℂ, z ≠ a → ((z-a)^m)⁻¹ • (P z).comp (Q z) = H z +
        ∑ k ∈ Finset.range m, ((z-a)^(k+1))⁻¹ • c k := by
  have : CompleteSpace N := FiniteDimensional.complete ℂ N
  induction m generalizing P Q with
  | zero =>
    refine ⟨0,fun z => (P z).comp (Q z),?_,by simp,by simp⟩
    obtain ⟨s,hs,ho,ha⟩ := mem_nhds_iff.mp
      (hp.eventually_analyticAt.and hq.eventually_analyticAt)
    have h₁ : DifferentiableOn ℂ P s := fun z hz =>
      (hs hz).1.differentiableAt.differentiableWithinAt
    have h₂ : DifferentiableOn ℂ Q s := fun z hz =>
      (hs hz).2.differentiableAt.differentiableWithinAt
    exact (h₁.clm_comp h₂).analyticOnNhd ho a ha
  | succ m ih =>
    obtain ⟨c,H,hH,hc,e⟩ := ih _ Q (slopeAn hp) hq
    obtain ⟨d,G,hG,hd,g⟩ := ih (fun _ => P a) _ analyticAt_const (slopeAn hq)
    let R := (P a).comp (Q a)
    let b := fun k => if k = m then R else c k + d k
    refine ⟨b,H+G,hH.add hG,?_,?_⟩
    · intro k hk
      by_cases h : k = m
      · rw [show b k = R by simp [b,h]]
        exact Submodule.finiteDimensional_of_le
          (LinearMap.range_comp_le_range (Q a).toLinearMap (P a).toLinearMap)
      · have lt : k < m := by omega
        have := hc k lt
        have := hd k lt
        rw [show b k = c k + d k by simp [b,h]]
        apply Submodule.finiteDimensional_of_le (S₂ := (c k).range ⊔ (d k).range)
        exact LinearMap.range_add_le (c k).toLinearMap (d k).toLinearMap
    intro z hz
    have he : (P z).comp (Q z) = R + (z-a) •
        ((dslope P a z).comp (Q z) + (P a).comp (dslope Q a z)) := by
      rw [smul_add, ← smul_comp, ← comp_smul, sub_smul_dslope, sub_smul_dslope]
      ext x
      simp [R]
    have hu : ((z-a)^(m+1))⁻¹ * (z-a) = ((z-a)^m)⁻¹ := by
      rw [pow_succ, mul_inv, mul_assoc, inv_mul_cancel₀ (sub_ne_zero.mpr hz), mul_one]
    rw [he,smul_add,smul_smul,hu,smul_add,e z hz,g z hz,Finset.sum_range_succ]
    have hb : ∀ k ∈ Finset.range m, ((z-a)^(k+1))⁻¹ • b k =
        ((z-a)^(k+1))⁻¹ • c k + ((z-a)^(k+1))⁻¹ • d k := by
      intro k hk
      simp [b,ne_of_lt (Finset.mem_range.mp hk),smul_add]
    rw [Finset.sum_congr rfl hb, Finset.sum_add_distrib, show b m = R by simp [b], Pi.add_apply]
    abel

omit [CompleteSpace X] [CompleteSpace M] [FiniteDimensional ℂ N] in
private theorem formula (T : X →L[ℂ] X) (ht : IsUnit T)
    (p q : (M × N) ≃L[ℂ] X) (U : N →L[ℂ] M) (V : M →L[ℂ] N)
    (A J : M →L[ℂ] M) (L W : N →L[ℂ] N)
    (aj : A * J = 1)
    (diag : ∀ x : M × N, lower V (A x.1, L x.2) = q.symm (T (p (upper (-U) x))))
    (d : ℂ) (hd : d ≠ 0) (hw : ∀ n, L (W n) = d • n) :
    let Y := (lower (-V)).comp q.symm.toContinuousLinearMap
    let Z := p.toContinuousLinearMap.comp (upper (-U))
    Ring.inverse T =
      Z.comp ((inl ℂ M N).comp (J.comp ((fst ℂ M N).comp Y))) +
      d⁻¹ • (Z.comp ((inr ℂ M N).comp W)).comp ((snd ℂ M N).comp Y) := by
  intro Y Z
  apply ht.mul_right_inj.mp
  rw [Ring.mul_inverse_cancel _ ht]
  ext x
  apply q.symm.injective
  change q.symm x = q.symm (T (Z (J (Y x).1,0) + d⁻¹ • Z (0,W (Y x).2)))
  rw [← map_smul, ← map_add]
  have h : ∀ y, q.symm (T (Z y)) = lower V (A y.1,L y.2) := fun y => (diag y).symm
  have hj : A (J (Y x).1) = (Y x).1 := DFunLike.congr_fun aj _
  rw [h]
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_zero,
    zero_add, add_zero, hj, map_smul, hw, inv_smul_smul₀ hd, Prod.mk.eta]
  exact (DFunLike.congr_fun (shears U V).2 (q.symm x)).symm

omit [CompleteSpace X] in
private theorem noLimit {F : ℂ → X →L[ℂ] X} (hf : AnalyticAt ℂ F a)
    (hs : ¬ IsUnit (F a)) (hu : ∀ᶠ z in 𝓝[≠] a, IsUnit (F z)) :
    ¬ ∃ T, Tendsto (fun z => Ring.inverse (F z)) (𝓝[≠] a) (𝓝 T) := by
  rintro ⟨T,hT⟩
  have h := hf.continuousAt.continuousWithinAt (s := {a}ᶜ) |>.tendsto
  apply hs
  refine isUnit_iff_exists.mpr ⟨T,?_,?_⟩
  · exact tendsto_nhds_unique (h.mul hT) (tendsto_const_nhds.congr'
      (hu.mono fun z hz => (Ring.mul_inverse_cancel _ hz).symm))
  · exact tendsto_nhds_unique (hT.mul h) (tendsto_const_nhds.congr'
      (hu.mono fun z hz => (Ring.inverse_mul_cancel _ hz).symm))

private theorem fromProduct {F : ℂ → X →L[ℂ] X} (hf : AnalyticAt ℂ F a)
    (hs : ¬ IsUnit (F a)) (hu : ∃ᶠ z in 𝓝 a, IsUnit (F z))
    (d : ℂ → ℂ) (hd : AnalyticAt ℂ d a)
    (R : ℂ → X →L[ℂ] X) (P : ℂ → N →L[ℂ] X) (Q : ℂ → X →L[ℂ] N)
    (hr : AnalyticAt ℂ R a) (hp : AnalyticAt ℂ P a) (hq : AnalyticAt ℂ Q a)
    (he : ∀ᶠ z in 𝓝 a, (IsUnit (F z) ↔ d z ≠ 0) ∧
      (d z ≠ 0 → Ring.inverse (F z) = R z + (d z)⁻¹ • (P z).comp (Q z))) :
    Pole F a := by
  obtain ⟨m,u,ha,hne,hfac⟩ := hd.exists_eventuallyEq_pow_smul_nonzero_iff.mpr (by
    intro h
    apply hu
    filter_upwards [he,h] with z hz h0
    exact fun hunit => (hz.1.mp hunit) h0)
  have hdz : ∀ᶠ z in 𝓝[≠] a, d z ≠ 0 := by
    filter_upwards [hfac.filter_mono nhdsWithin_le_nhds,
      (ha.continuousAt.eventually_ne hne).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with z hz hn hza
    rw [hz, smul_eq_mul]
    exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr hza)) hn
  have he' := he.filter_mono (nhdsWithin_le_nhds (s := {a}ᶜ))
  have hunit : ∀ᶠ z in 𝓝[≠] a, IsUnit (F z) :=
    (he'.and hdz).mono fun z hz => hz.1.1.mpr hz.2
  refine ⟨?_, noLimit hf hs hunit, ?_⟩
  · filter_upwards [hunit,hf.eventually_analyticAt.filter_mono nhdsWithin_le_nhds] with z hz h
    exact ⟨hz, (analyticAt_inverse (𝕜 := ℂ) hz.unit).comp (f := F) h⟩
  obtain ⟨c,H,hH,hc,eq⟩ := expansion m _ Q ((ha.inv hne).smul hp) hq
  refine ⟨m,c,R+H,hr.add hH,hc,?_⟩
  filter_upwards [he',hdz,hfac.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
    with z hz hn hfacz hza
  rw [hz.2 hn,Pi.add_apply, add_assoc, ← eq z hza, hfacz, smul_eq_mul, mul_inv,
    show (u⁻¹ • P) z = (u z)⁻¹ • P z from rfl, smul_comp,smul_smul]

theorem pole : Spec.pole := by
  intro X M N _ _ _ _ _ _ _ _ _ F s a p q ho ha red hf hs hu
  obtain ⟨A,J,B,C,D,L,_,hj,_,_,_,hl,hup,hlo,hd,h⟩ := red
  have : CompleteSpace N := FiniteDimensional.complete ℂ N
  let U := fun z => (J z).comp (B z)
  let V := fun z => (C z).comp (J z)
  obtain ⟨hu',hv',_⟩ := inverseShears U V hup hlo
  obtain ⟨W,hw,he⟩ := adj L hl
  let Y := fun z => (lower (-V z)).comp q.symm.toContinuousLinearMap
  let Z := fun z => p.toContinuousLinearMap.comp (upper (-U z))
  have hy : DifferentiableOn ℂ Y s := hv'.clm_comp (differentiableOn_const _)
  have hz : DifferentiableOn ℂ Z s := (differentiableOn_const _).clm_comp hu'
  let R := fun z => (Z z).comp ((inl ℂ M N).comp
    ((J z).comp ((fst ℂ M N).comp (Y z))))
  let P := fun z => (Z z).comp ((inr ℂ M N).comp (W z))
  let Q := fun z => (snd ℂ M N).comp (Y z)
  have hr : DifferentiableOn ℂ R s := hz.clm_comp ((differentiableOn_const _).clm_comp
    (hj.clm_comp ((differentiableOn_const _).clm_comp hy)))
  have hp : DifferentiableOn ℂ P s := hz.clm_comp ((differentiableOn_const _).clm_comp hw)
  have hq : DifferentiableOn ℂ Q s := (differentiableOn_const _).clm_comp hy
  refine fromProduct hf hs hu _ (hd a ha) R P Q (hr.analyticOnNhd ho a ha)
    (hp.analyticOnNhd ho a ha) (hq.analyticOnNhd ho a ha) ?_
  filter_upwards [ho.mem_nhds ha] with z hzs
  obtain ⟨aj,_,_,_,diag,crit,_⟩ := h z hzs
  exact ⟨crit, fun hn => formula _ (crit.mpr hn) p q (U z) (V z) (A z) (J z)
    (L z) (W z) aj diag _ hn (he z)⟩

end FourVolumeAnalysis.AN09.FredholmPole
