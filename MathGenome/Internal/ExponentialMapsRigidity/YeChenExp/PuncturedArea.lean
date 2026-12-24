import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.PuncturedArea
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CuspFlux
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.GreenIntegral
import Batteries.Tactic.OpenPrivate

noncomputable section

open Set Filter MeasureTheory Metric InnerProductSpace Laplacian
open scoped Topology ContDiff BigOperators ENNReal

namespace YeChenExp

open Specs.YeChenExp.PuncturedArea Specs.YeChenExp.GreenIntegral
open private hyperbolicComponent_compl_finite from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CuspFlux

private theorem divergence_gradient_eq_laplacian {u : ℂ → ℝ} {z : ℂ}
    (hu : ContDiffAt ℝ 2 u z) :
    divergence (gradient u) z = laplacian u z := by
  let D := (toDual ℝ ℂ).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hdiff : DifferentiableAt ℝ (fderiv ℝ u) z :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hg : fderiv ℝ (gradient u) z = D.comp (fderiv ℝ (fderiv ℝ u) z) :=
    (D.hasFDerivAt.comp z hdiff.hasFDerivAt).fderiv
  rw [divergence, hg, laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply, ContinuousLinearMap.comp_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  have h (L : ℂ →L[ℝ] ℝ) (v : ℂ) : inner ℝ (D L) v = L v := by
    rw [← toDual_apply_apply]
    exact congrArg (fun A : ℂ →L[ℝ] ℝ => A v) ((toDual ℝ ℂ).apply_symm_apply L)
  have h₁ := h (fderiv ℝ (fderiv ℝ u) z 1) 1
  have h₂ := h (fderiv ℝ (fderiv ℝ u) z Complex.I) Complex.I
  simp [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im] at h₁ h₂
  rw [h₁, h₂]

private theorem circle_flux {U : Set ℂ} {b : ℂ} {t : ℝ}
    (hU : IsOpen U) (hs : sphere b (Real.exp t) ⊆ U)
    (hu : ContDiffOn ℝ 1 (fun z => Real.log (hyperbolicDensity U z)) U) :
    circleFormIntegral (fluxForm (gradient (fun z => Real.log (hyperbolicDensity U z))))
      b (Real.exp t) = (2 * Real.pi) * deriv (cuspCircularMean U b) t := by
  have hm : circularMean (fun z => Real.log (hyperbolicDensity U z)) b = cuspCircularMean U b := by
    funext s
    simp [circularMean, cuspCircularMean, Specs.YeChenExp.CuspFlux.cuspCircularMean,
      circleMap, Specs.YeChenExp.CuspFlux.logRadiusPoint,
      Complex.exp_add, Complex.ofReal_exp]
  have h := circularGradientFlux (fun z => Real.log (hyperbolicDensity U z)) b t U hU hs hu
  rw [hm] at h
  rw [h.deriv, mul_div_cancel₀ _ Real.two_pi_pos.ne']

private theorem excisedDisk_closure_subset {n : ℕ} (p : Fin n → ℂ)
    {r s : ℝ} (hs : 0 < s) :
    closure (excisedDisk 0 r p (fun _ => s)) ⊆ (range p)ᶜ := by
  have hc : closure (excisedDisk 0 r p (fun _ => s)) ⊆ (⋃ i, ball (p i) s)ᶜ :=
    closure_minimal (by
      intro z hz
      exact fun hb => hz.2 (iUnion_mono (fun _ => ball_subset_closedBall) hb))
      (isOpen_iUnion (fun _ => isOpen_ball)).isClosed_compl
  rintro z hz ⟨i, rfl⟩
  exact hc hz (mem_iUnion.2 ⟨i, mem_ball_self hs⟩)

private theorem excisedDisk_isOpen {n : ℕ} (p : Fin n → ℂ) (r s : ℝ) :
    IsOpen (excisedDisk 0 r p (fun _ => s)) :=
  isOpen_ball.sdiff (isClosed_iUnion_of_finite fun _ => isClosed_closedBall)

private theorem eventual_interiorHoles {n : ℕ} (p : Fin n → ℂ) (hp : Function.Injective p) :
    ∀ᶠ t : ℝ in atTop, InteriorHoles 0 (Real.exp t) p (fun _ => Real.exp (-t)) := by
  have hsmall : Tendsto (fun t : ℝ => Real.exp (-t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have houter : ∀ᶠ t : ℝ in atTop, ∀ i, dist (p i) 0 + 1 < Real.exp t :=
    eventually_all.2 fun i => Real.tendsto_exp_atTop.eventually_gt_atTop _
  have hsep : ∀ᶠ t : ℝ in atTop, ∀ i j, i ≠ j → Real.exp (-t) < dist (p i) (p j) / 2 :=
    eventually_all.2 fun i => eventually_all.2 fun j => by
      by_cases h : i = j
      · exact Eventually.of_forall fun _ hij => (hij h).elim
      · exact (hsmall.eventually_lt_const (half_pos (dist_pos.mpr (hp.ne h)))).mono
          (fun _ ht _ => ht)
  filter_upwards [houter, hsmall.eventually_lt_const zero_lt_one, hsep] with t hout ht hsep
  refine ⟨fun i => ⟨Real.exp_pos _, ?_⟩, ?_⟩
  · intro z hz
    have hz' := mem_closedBall.mp hz
    exact mem_ball.mpr (lt_of_le_of_lt (dist_triangle z (p i) 0) (by linarith [hout i]))
  · intro i j hij
    refine disjoint_left.2 fun z hi hj => ?_
    have hi' := mem_closedBall.mp hi
    have hj' := mem_closedBall.mp hj
    linarith [dist_triangle (p i) z (p j), dist_comm (p i) z, hsep i j hij]

private theorem excisedDisk_outer_sphere {n : ℕ} {p : Fin n → ℂ} {r s : ℝ}
    (hh : InteriorHoles 0 r p (fun _ => s)) :
    sphere 0 r ⊆ (range p)ᶜ := by
  rintro z hz ⟨i, rfl⟩
  have hb := (hh.1 i).2 (mem_closedBall_self (hh.1 i).1.le)
  exact (ne_of_lt (mem_ball.mp hb)) (mem_sphere.mp hz)

private theorem excisedDisk_inner_sphere {n : ℕ} {p : Fin n → ℂ} {r s : ℝ}
    (hh : InteriorHoles 0 r p (fun _ => s)) (i : Fin n) :
    sphere (p i) s ⊆ (range p)ᶜ := by
  rintro z hz ⟨j, rfl⟩
  by_cases hij : i = j
  · subst j
    have h : (0 : ℝ) = s := by simpa using mem_sphere.mp hz
    exact (hh.1 i).1.ne' h.symm
  · exact disjoint_left.mp (hh.2 hij) (sphere_subset_closedBall hz)
      (mem_closedBall_self (hh.1 j).1.le)

private theorem excisedDisk_area_flux {n : ℕ} {p : Fin n → ℂ} {U : Set ℂ}
    (hU : U = (range p)ᶜ) (hopen : IsOpen U) (hyp : ∀ z ∈ U, IsHyperbolicComponent U z)
    {t : ℝ} (hh : InteriorHoles 0 (Real.exp t) p (fun _ => Real.exp (-t))) :
    (∫⁻ z in excisedDisk 0 (Real.exp t) p (fun _ => Real.exp (-t)),
        hyperbolicAreaDensity U z ∂planeArea) =
      ENNReal.ofReal ((2 * Real.pi) *
        (deriv (cuspCircularMean U 0) t - ∑ i, deriv (cuspCircularMean U (p i)) (-t))) := by
  let A := excisedDisk 0 (Real.exp t) p (fun _ => Real.exp (-t))
  let u : ℂ → ℝ := fun z => Real.log (hyperbolicDensity U z)
  have hK : closure A ⊆ U := hU.symm ▸ excisedDisk_closure_subset p (Real.exp_pos _)
  have hρ := hyperbolicDensity_contDiffOn hopen hyp
  have hu : ContDiffOn ℝ 2 u U :=
    (hρ.of_le (by simp)).log fun z hz => (hyperbolicDensity_pos (hyp z hz)).ne'
  have hgrad : ContDiffOn ℝ 1 (gradient u) U := by
    exact (toDual ℝ ℂ).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp_contDiffOn
      (hu.fderiv_of_isOpen hopen (by norm_num))
  have hdiv := excisedDiskDivergence n 0 (Real.exp t) p (fun _ => Real.exp (-t)) U
    (gradient u) (Real.exp_pos _) hh hopen hK hgrad
  have hcurl : (∫ z in A, divergence (gradient u) z ∂planeArea) =
      ∫ z in A, hyperbolicDensity U z ^ 2 ∂planeArea := by
    refine setIntegral_congr_fun (excisedDisk_isOpen p _ _).measurableSet fun z hz => ?_
    have hzU := hK (subset_closure hz)
    rw [divergence_gradient_eq_laplacian (hu.contDiffAt (hopen.mem_nhds hzU))]
    exact laplacian_log_hyperbolicDensity hopen hyp z hzU
  have hcompact : IsCompact (closure A) :=
    (isCompact_closedBall (0 : ℂ) (Real.exp t)).of_isClosed_subset isClosed_closure
      (closure_minimal (sdiff_subset.trans ball_subset_closedBall) isClosed_closedBall)
  have hint : IntegrableOn (fun z => hyperbolicDensity U z ^ 2) A planeArea :=
    (((hρ.continuousOn.pow 2).mono hK).integrableOn_compact hcompact).mono_set subset_closure
  change (∫⁻ z in A, ENNReal.ofReal (hyperbolicDensity U z ^ 2) ∂planeArea) = _
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun z => sq_nonneg _),
    ← hcurl]
  rw [hdiv, circle_flux hopen (hU.symm ▸ excisedDisk_outer_sphere hh) (hu.of_le (by simp))]
  have hinner :
      (∑ i, circleFormIntegral (fluxForm (gradient u)) (p i) (Real.exp (-t))) =
        ∑ i, (2 * Real.pi) * deriv (cuspCircularMean U (p i)) (-t) :=
    Finset.sum_congr rfl fun i _ =>
      circle_flux hopen (hU.symm ▸ excisedDisk_inner_sphere hh i) (hu.of_le (by simp))
  rw [hinner, ← Finset.mul_sum, mul_sub]

private theorem tendsto_excisedDisk_area {n : ℕ} (p : Fin n → ℂ) (f : ℂ → ℝ≥0∞) :
    Tendsto (fun k : ℕ =>
      ∫⁻ z in excisedDisk 0 (Real.exp (k : ℝ)) p (fun _ => Real.exp (-(k : ℝ))),
        f z ∂planeArea) atTop (𝓝 (∫⁻ z in (range p)ᶜ, f z ∂planeArea)) := by
  let A (k : ℕ) := excisedDisk 0 (Real.exp (k : ℝ)) p (fun _ => Real.exp (-(k : ℝ)))
  have hm : Monotone A := by
    intro k l hkl z hz
    have hkl' : (k : ℝ) ≤ l := by exact_mod_cast hkl
    exact ⟨ball_subset_ball (Real.exp_le_exp.mpr hkl') hz.1,
      fun hl => hz.2 (iUnion_mono (fun _ =>
        closedBall_subset_closedBall (Real.exp_le_exp.mpr (neg_le_neg hkl'))) hl)⟩
  have hUnion : (⋃ k, A k) = (range p)ᶜ := by
    refine Subset.antisymm (iUnion_subset fun k =>
      subset_closure.trans (excisedDisk_closure_subset p (Real.exp_pos _))) ?_
    intro z hz
    have hlarge := (Real.tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop
      (dist z (0 : ℂ))
    have hsmall := (Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop (R := ℝ))))
    have hsep : ∀ᶠ k : ℕ in atTop, ∀ i, Real.exp (-(k : ℝ)) < dist z (p i) :=
      eventually_all.2 fun i =>
        hsmall.eventually_lt_const (dist_pos.mpr fun he => hz ⟨i, he.symm⟩)
    obtain ⟨k, hk, hki⟩ := (hlarge.and hsep).exists
    exact mem_iUnion.2 ⟨k, mem_ball.mpr hk, fun hc => by
      obtain ⟨i, hi⟩ := mem_iUnion.mp hc
      exact (hki i).not_ge (mem_closedBall.mp hi)⟩
  change Tendsto (fun k => ∫⁻ z in A k, f z ∂planeArea) atTop _
  rw [← hUnion, setLIntegral_iUnion_of_directed f hm.directed_le]
  exact tendsto_atTop_iSup (fun _ _ h => lintegral_mono_set (hm h))

theorem puncturedPlane_area : puncturedPlane_area_type := by
  classical
  intro Z hZ
  let U := (Z : Set ℂ)ᶜ
  let e : ↥(Z : Set ℂ) ≃ Fin Z.card := Z.equivFin
  let p : Fin Z.card → ℂ := fun i => (e.symm i).val
  have hp : Function.Injective p := Subtype.val_injective.comp e.symm.injective
  have hpz (i) : p i ∈ (Z : Set ℂ) := (e.symm i).property
  have hRange : range p = (Z : Set ℂ) := by
    refine Subset.antisymm (range_subset_iff.mpr hpz) ?_
    intro z hz
    exact ⟨e ⟨z, hz⟩, by simp [p]⟩
  have hU : U = (range p)ᶜ := by rw [hRange]
  have hTwo : ∃ a ∈ (Z : Set ℂ), ∃ b ∈ (Z : Set ℂ), a ≠ b :=
    Finset.one_lt_card.mp hZ
  have hopen : IsOpen U := Z.finite_toSet.isClosed.isOpen_compl
  have hyp : ∀ z ∈ U, IsHyperbolicComponent U z :=
    hyperbolicComponent_compl_finite Z.finite_toSet hTwo
  have hOuter : Tendsto (deriv (cuspCircularMean U 0)) atTop (𝓝 (-1)) :=
    (cuspCircularMean_infinite_end Z.finite_toSet hTwo).2
  have hInner (i : Fin Z.card) :
      Tendsto (fun t : ℝ => deriv (cuspCircularMean U (p i)) (-t)) atTop (𝓝 (-1)) :=
    ((cuspCircularMean_finite_end Z.finite_toSet hTwo (p i) (hpz i)).2).comp
      tendsto_neg_atTop_atBot
  have hFlux :
      Tendsto (fun t : ℝ => ENNReal.ofReal ((2 * Real.pi) *
        (deriv (cuspCircularMean U 0) t - ∑ i, deriv (cuspCircularMean U (p i)) (-t))))
        atTop (𝓝 (ENNReal.ofReal (2 * Real.pi * ((Z.card : ℝ) - 1)))) := by
    have h := ENNReal.tendsto_ofReal ((hOuter.sub
      (tendsto_finsetSum Finset.univ fun i _ => hInner i)).const_mul (2 * Real.pi))
    convert h using 2
    simp
    ring_nf
  have hLimit := (tendsto_excisedDisk_area p (hyperbolicAreaDensity U))
  rw [← hU] at hLimit
  refine tendsto_nhds_unique hLimit ((hFlux.comp tendsto_natCast_atTop_atTop).congr' ?_)
  exact (tendsto_natCast_atTop_atTop.eventually (eventual_interiorHoles p hp)).mono
    fun k hk => (excisedDisk_area_flux hU hopen hyp hk).symm

theorem puncturedPlane_area_insert : puncturedPlane_area_insert_type := by
  classical
  intro Z p hZ hp
  have hins : 2 ≤ (insert p Z).card := by rw [Finset.card_insert_of_notMem hp]; omega
  have hcard : (1 : ℝ) ≤ (Z.card : ℝ) := by exact_mod_cast (show 1 ≤ Z.card by omega)
  rw [puncturedPlane_area (insert p Z) hins, puncturedPlane_area Z hZ,
    Finset.card_insert_of_notMem hp, Nat.cast_add, Nat.cast_one,
    ← ENNReal.ofReal_add (mul_nonneg Real.two_pi_pos.le (sub_nonneg.mpr hcard)) Real.two_pi_pos.le]
  congr 1
  ring

end YeChenExp
