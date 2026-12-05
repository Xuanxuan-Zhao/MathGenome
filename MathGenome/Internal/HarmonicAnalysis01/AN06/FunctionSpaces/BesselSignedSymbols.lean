import MathGenome.Internal.HarmonicAnalysis01.AN06.FunctionSpaces.BesselData
import MathGenome.Internal.HarmonicAnalysis01.AN06.FunctionSpaces.DyadicPieces
import MathGenome.Internal.HarmonicAnalysis01.AN06.Multipliers.MihlinData
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.FunctionSpaces.BesselSignedSymbols
import Mathlib.Order.Interval.Finset.Nat

/-! Uniform Mihlin bounds for the two signed Bessel symbol families. -/

open Set Function
open scoped ContDiff BigOperators Topology

namespace AN06.FunctionSpaces

open AN06.Fourier (Euclidean)

noncomputable section

variable {d : ℕ}

abbrev besselReproducingCutoff := @Specs.AN06.FunctionSpaces.besselReproducingCutoff
abbrev besselDyadicSymbol := @Specs.AN06.FunctionSpaces.besselDyadicSymbol
abbrev besselReproducingSymbol := @Specs.AN06.FunctionSpaces.besselReproducingSymbol

private theorem tsupport_norm_le {F : Type*} [Zero F] {f : Euclidean d → F} {R : ℝ}
    (h : ∀ x, R < ‖x‖ → f x = 0) : ∀ x ∈ tsupport f, ‖x‖ ≤ R :=
  closure_minimal (fun x hx => le_of_not_gt (fun hR => hx (h x hR)))
    (isClosed_le continuous_norm continuous_const)

private theorem le_norm_of_mem_tsupport {F : Type*} [Zero F] {f : Euclidean d → F} {R : ℝ}
    (h : ∀ x, ‖x‖ < R → f x = 0) : ∀ x ∈ tsupport f, R ≤ ‖x‖ :=
  closure_minimal (fun x hx => le_of_not_gt (fun hR => hx (h x hR)))
    (isClosed_le continuous_const continuous_norm)

private theorem compactSupport_of_tsupport_norm_le {F : Type*} [Zero F]
    {f : Euclidean d → F} {R : ℝ} (h : ∀ x ∈ tsupport f, ‖x‖ ≤ R) :
    HasCompactSupport f :=
  (isCompact_closedBall (0 : Euclidean d) R).of_isClosed_subset isClosed_closure
    (by simpa only [Metric.mem_closedBall, dist_zero_right, subset_def] using h)

private def scaledCutoff (lo hi : Euclidean d → ℝ) : ℕ → Euclidean d → ℝ
  | 0 => lo
  | k + 1 => fun ξ => hi (((2 : ℝ) ^ (k + 1))⁻¹ • ξ)

private def dyadicProfile (χ : DyadicCutoff d) (ξ : Euclidean d) : ℝ :=
  χ ξ - χ ((2 : ℝ) • ξ)

private def reproducingLow (χ : DyadicCutoff d) (ξ : Euclidean d) : ℝ :=
  χ ((1 / 2 : ℝ) • ξ)

private def reproducingProfile (χ : DyadicCutoff d) (ξ : Euclidean d) : ℝ :=
  reproducingLow χ ξ * (1 - χ ((4 : ℝ) • ξ))

private theorem dyadicSymbol_eq_scaledCutoff (χ : DyadicCutoff d) :
    Specs.AN06.FunctionSpaces.dyadicSymbol χ = scaledCutoff χ (dyadicProfile χ) := by
  funext j ξ
  cases j with
  | zero => rfl
  | succ k =>
    change χ (((2 : ℝ) ^ (k + 1))⁻¹ • ξ) - χ (((2 : ℝ) ^ k)⁻¹ • ξ) = _
    simp only [scaledCutoff, dyadicProfile, smul_smul]
    congr 2
    rw [pow_succ, mul_inv_rev]
    rw [← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul]

private theorem reproducingCutoff_eq_scaledCutoff (χ : DyadicCutoff d) :
    Specs.AN06.FunctionSpaces.besselReproducingCutoff χ = scaledCutoff (reproducingLow χ) (reproducingProfile χ) := by
  funext j ξ
  cases j <;> rfl

private theorem dyadicProfile_smooth (χ : DyadicCutoff d) :
    ContDiff ℝ ∞ (dyadicProfile χ) :=
  χ.smooth.sub (χ.smooth.comp (contDiff_id.const_smul _))

private theorem reproducingLow_smooth (χ : DyadicCutoff d) :
    ContDiff ℝ ∞ (reproducingLow χ) :=
  χ.smooth.comp (contDiff_id.const_smul _)

private theorem reproducingProfile_smooth (χ : DyadicCutoff d) :
    ContDiff ℝ ∞ (reproducingProfile χ) :=
  (reproducingLow_smooth χ).mul
    (contDiff_const.sub (χ.smooth.comp (contDiff_id.const_smul _)))

private theorem dyadicProfile_upper (χ : DyadicCutoff d) :
    ∀ x ∈ tsupport (dyadicProfile χ), ‖x‖ ≤ 2 := by
  apply tsupport_norm_le
  intro x hx
  simp only [dyadicProfile, χ.eq_zero x hx.le, zero_sub, neg_eq_zero]
  apply χ.eq_zero
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  linarith

private theorem dyadicProfile_lower (χ : DyadicCutoff d) :
    ∀ x ∈ tsupport (dyadicProfile χ), 1 / 2 ≤ ‖x‖ := by
  apply le_norm_of_mem_tsupport
  intro x hx
  have hx' : ‖(2 : ℝ) • x‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  rw [dyadicProfile, χ.eq_one x (by linarith), χ.eq_one _ hx', sub_self]

private theorem reproducingLow_upper (χ : DyadicCutoff d) :
    ∀ x ∈ tsupport (reproducingLow χ), ‖x‖ ≤ 4 := by
  apply tsupport_norm_le
  intro x hx
  apply χ.eq_zero
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  linarith

private theorem reproducingProfile_upper (χ : DyadicCutoff d) :
    ∀ x ∈ tsupport (reproducingProfile χ), ‖x‖ ≤ 4 := fun x hx =>
  reproducingLow_upper χ x (tsupport_mul_subset_left hx)

private theorem reproducingProfile_lower (χ : DyadicCutoff d) :
    ∀ x ∈ tsupport (reproducingProfile χ), 1 / 4 ≤ ‖x‖ := by
  apply le_norm_of_mem_tsupport
  intro x hx
  have hx' : ‖(4 : ℝ) • x‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    linarith
  simp [reproducingProfile, χ.eq_one _ hx']

private theorem scaledCutoff_mem_tsupport {lo hi : Euclidean d → ℝ} {k : ℕ} {ξ : Euclidean d}
    (hx : ξ ∈ tsupport (scaledCutoff lo hi (k + 1))) :
    ((2 : ℝ) ^ (k + 1))⁻¹ • ξ ∈ tsupport hi := by
  let g : Euclidean d → Euclidean d := fun x => ((2 : ℝ) ^ (k + 1))⁻¹ • x
  change ξ ∈ tsupport (hi ∘ g) at hx
  change g ξ ∈ tsupport hi
  exact tsupport_comp_subset_preimage hi (f := g) (by exact continuous_id.const_smul (((2 : ℝ) ^ (k + 1))⁻¹)) hx

private theorem norm_scaledPoint (j : ℕ) (ξ : Euclidean d) :
    ‖((2 : ℝ) ^ j)⁻¹ • ξ‖ = ‖ξ‖ / (2 : ℝ) ^ j := by
  rw [norm_smul, Real.norm_of_nonneg (by positivity), div_eq_mul_inv, mul_comm]

private theorem scaledCutoff_upper {lo hi : Euclidean d → ℝ} {R : ℝ}
    (hlo : ∀ x ∈ tsupport lo, ‖x‖ ≤ R) (hhi : ∀ x ∈ tsupport hi, ‖x‖ ≤ R)
    (j : ℕ) (ξ : Euclidean d) (hξ : ξ ∈ tsupport (scaledCutoff lo hi j)) :
    ‖ξ‖ ≤ R * (2 : ℝ) ^ j := by
  cases j with
  | zero => simpa using hlo ξ hξ
  | succ k =>
    have h := hhi _ (scaledCutoff_mem_tsupport hξ)
    rwa [norm_scaledPoint, div_le_iff₀ (by positivity)] at h

private theorem scaledCutoff_lower {lo hi : Euclidean d → ℝ} {R : ℝ}
    (hhi : ∀ x ∈ tsupport hi, R ≤ ‖x‖) (j : ℕ) (hj : 0 < j)
    (ξ : Euclidean d) (hξ : ξ ∈ tsupport (scaledCutoff lo hi j)) :
    R * (2 : ℝ) ^ j ≤ ‖ξ‖ := by
  cases j with
  | zero => omega
  | succ k =>
    have h := hhi _ (scaledCutoff_mem_tsupport hξ)
    rwa [norm_scaledPoint, le_div_iff₀ (by positivity)] at h

private theorem scaledCutoff_smooth {lo hi : Euclidean d → ℝ}
    (hlo : ContDiff ℝ ∞ lo) (hhi : ContDiff ℝ ∞ hi) (j : ℕ) :
    ContDiff ℝ ∞ (scaledCutoff lo hi j) := by
  cases j with
  | zero => exact hlo
  | succ k => exact hhi.comp (contDiff_id.const_smul _)

private theorem reproducingLow_one (χ : DyadicCutoff d) {ξ : Euclidean d} (h : ‖ξ‖ ≤ 2) :
    reproducingLow χ ξ = 1 := by
  apply χ.eq_one
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  linarith

private theorem reproducingProfile_one (χ : DyadicCutoff d) {ξ : Euclidean d}
    (hl : 1 / 2 ≤ ‖ξ‖) (hu : ‖ξ‖ ≤ 2) : reproducingProfile χ ξ = 1 := by
  have hz : χ ((4 : ℝ) • ξ) = 0 := by
    apply χ.eq_zero
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    linarith
  simp [reproducingProfile, reproducingLow_one χ hu, hz]

theorem besselReproducingCutoff_properties :
    Specs.AN06.FunctionSpaces.besselReproducingCutoffPropertiesType := by
  intro d χ j
  rw [reproducingCutoff_eq_scaledCutoff, dyadicSymbol_eq_scaledCutoff]
  have upper := scaledCutoff_upper (reproducingLow_upper χ) (reproducingProfile_upper χ) j
  refine ⟨scaledCutoff_smooth (reproducingLow_smooth χ) (reproducingProfile_smooth χ) j,
    compactSupport_of_tsupport_norm_le upper, ?_, ?_, upper, ?_⟩
  · intro x
    have he (y : Euclidean d) : χ.toFun (-y) = χ.toFun y := χ.even y
    cases j <;> simp [scaledCutoff, reproducingProfile, reproducingLow, smul_neg, he]
  · intro x hx
    cases j with
    | zero =>
      exact reproducingLow_one χ (tsupport_norm_le (fun y hy => χ.eq_zero y hy.le) x hx)
    | succ k =>
      have h := scaledCutoff_mem_tsupport hx
      exact reproducingProfile_one χ (dyadicProfile_lower χ _ h) (dyadicProfile_upper χ _ h)
  · intro hj x hx
    simpa [div_eq_mul_inv, mul_comm] using scaledCutoff_lower (reproducingProfile_lower χ) j hj x hx

private def weightedSymbol (lo hi : Euclidean d → ℝ) (r : ℝ) (j : ℕ) (ξ : Euclidean d) : ℂ :=
  ((2 : ℝ) ^ (-(j : ℝ) * r) : ℝ) * (scaledCutoff lo hi j ξ : ℂ) * besselSymbol r ξ

private theorem weightedSymbol_smooth {lo hi : Euclidean d → ℝ}
    (hlo : ContDiff ℝ ∞ lo) (hhi : ContDiff ℝ ∞ hi) (r : ℝ) (j : ℕ) :
    ContDiff ℝ ∞ (weightedSymbol lo hi r j) :=
  (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
    (scaledCutoff_smooth hlo hhi j))).mul (besselSymbol_hasTemperateGrowth d r).1

private theorem weightedSymbol_tsupport {lo hi : Euclidean d → ℝ} (r : ℝ) (j : ℕ) :
    tsupport (weightedSymbol lo hi r j) ⊆ tsupport (scaledCutoff lo hi j) :=
  tsupport_mul_subset_left.trans
    (tsupport_mul_subset_right.trans (tsupport_comp_subset Complex.ofReal_zero _))

private def rescaledBessel (hi : Euclidean d → ℝ) (r : ℝ) (p : ℝ × Euclidean d) : ℂ :=
  Complex.ofReal (hi p.2 * (p.1 ^ 2 + 4 * Real.pi ^ 2 * ‖p.2‖ ^ 2) ^ (r / 2))

/-- Squaring the extra parameter extends the rescaled family smoothly across
zero on the annulus. Near the only possible zero of the base, the cutoff
vanishes identically. -/
private theorem rescaledBessel_smooth {hi : Euclidean d → ℝ}
    (hhi : ContDiff ℝ ∞ hi) (hz : ∀ ξ, ‖ξ‖ < 1 / 4 → hi ξ = 0) (r : ℝ) :
    ContDiff ℝ ∞ (rescaledBessel hi r) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases hp : ‖p.2‖ < 1 / 4
  · have hsmall : ∀ᶠ q : ℝ × Euclidean d in 𝓝 p, ‖q.2‖ < 1 / 4 :=
      (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const).mem_nhds hp
    apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [hsmall] with q hq
    simp [rescaledBessel, hz _ hq]
  · have hx : 0 < ‖p.2‖ := lt_of_lt_of_le (by norm_num) (le_of_not_gt hp)
    have hsnd : ContDiff ℝ ∞ (Prod.snd : ℝ × Euclidean d → Euclidean d) := contDiff_snd
    have hbase : ContDiff ℝ ∞ (fun q : ℝ × Euclidean d =>
        q.1 ^ 2 + 4 * Real.pi ^ 2 * ‖q.2‖ ^ 2) :=
      (contDiff_fst.pow 2).add (contDiff_const.mul (hsnd.norm_sq ℝ))
    have hb : 0 < p.1 ^ 2 + 4 * Real.pi ^ 2 * ‖p.2‖ ^ 2 := by
      have := Real.pi_pos
      positivity
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp p
      ((hhi.comp contDiff_snd).contDiffAt.mul (hbase.contDiffAt.rpow_const_of_ne hb.ne'))

private theorem rescaledBessel_eq (lo hi : Euclidean d → ℝ) (r : ℝ) (k : ℕ) :
    weightedSymbol lo hi r (k + 1) =
      fun ξ => rescaledBessel hi r
        (((2 : ℝ) ^ (k + 1))⁻¹, ((2 : ℝ) ^ (k + 1))⁻¹ • ξ) := by
  funext ξ
  let a : ℝ := (2 : ℝ) ^ (k + 1)
  have ha : 0 < a := by dsimp [a]; positivity
  have hb (ξ : Euclidean d) : 0 < 1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 := by positivity
  have hbase : a⁻¹ ^ 2 + 4 * Real.pi ^ 2 * ‖a⁻¹ • ξ‖ ^ 2 =
      a⁻¹ ^ 2 * (1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le)]
    ring
  have hpow : (a⁻¹ ^ (2 : ℕ)) ^ (r / 2) = (2 : ℝ) ^ (-((k + 1 : ℕ) : ℝ) * r) := by
    rw [← Real.rpow_natCast a⁻¹ 2, ← Real.rpow_mul (inv_nonneg.mpr ha.le)]
    norm_num only [Nat.cast_ofNat]
    rw [show (2 : ℝ) * (r / 2) = r by ring, ← Real.rpow_neg_eq_inv_rpow]
    change ((2 : ℝ) ^ (k + 1)) ^ (-r) = _
    rw [← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    ring
  change (↑((2 : ℝ) ^ (-((k + 1 : ℕ) : ℝ) * r)) : ℂ) * (hi (a⁻¹ • ξ) : ℂ) *
      Complex.ofReal ((1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ (r / 2)) =
    Complex.ofReal (hi (a⁻¹ • ξ) * (a⁻¹ ^ 2 + 4 * Real.pi ^ 2 * ‖a⁻¹ • ξ‖ ^ 2) ^ (r / 2))
  rw [hbase, Real.mul_rpow (sq_nonneg _) (hb ξ).le, hpow]
  push_cast
  ring

/-- Full derivatives on the product control all the derivatives in the
frequency variable, via the norm-one inclusion into the product. -/
private theorem norm_iteratedFDeriv_slice_le {G : ℝ × Euclidean d → ℂ}
    (hg : ContDiff ℝ ∞ G) (n : ℕ) (t : ℝ) (x : Euclidean d) :
    ‖iteratedFDeriv ℝ n (fun ξ => G (t, ξ)) x‖ ≤ ‖iteratedFDeriv ℝ n G (t, x)‖ := by
  let L : Euclidean d →L[ℝ] ℝ × Euclidean d := ContinuousLinearMap.inr ℝ ℝ (Euclidean d)
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.norm_inr_le_one ℝ ℝ (Euclidean d)
  have hshift : ContDiff ℝ ∞ (fun q : ℝ × Euclidean d => G ((t, 0) + q)) :=
    hg.comp (contDiff_const.add contDiff_id)
  have hcomp : (fun ξ => G (t, ξ)) = (fun q : ℝ × Euclidean d => G ((t, 0) + q)) ∘ L := by
    funext ξ
    simp [L]
  rw [hcomp, L.iteratedFDeriv_comp_right hshift x (by exact_mod_cast le_top),
    iteratedFDeriv_comp_add_left]
  simp only [L, ContinuousLinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  apply mul_le_of_le_one_right (norm_nonneg _)
  simpa using pow_le_one₀ (norm_nonneg L) hL (n := n)

private theorem rescaledBessel_derivative_bound {hi : Euclidean d → ℝ}
    (hhi : ContDiff ℝ ∞ hi) (hl : ∀ x ∈ tsupport hi, 1 / 4 ≤ ‖x‖)
    (r : ℝ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Euclidean d, ‖x‖ ≤ 4 →
      ‖iteratedFDeriv ℝ n (fun ξ => rescaledBessel hi r (t, ξ)) x‖ ≤ C := by
  have hz : ∀ ξ, ‖ξ‖ < 1 / 4 → hi ξ = 0 := by
    intro ξ hξ
    by_contra h
    exact (not_le_of_gt hξ) (hl ξ (subset_tsupport _ h))
  have hs := rescaledBessel_smooth hhi hz r
  have hK := isCompact_Icc (a := (0 : ℝ)) (b := 1) |>.prod
    (isCompact_closedBall (0 : Euclidean d) 4)
  have hc := (hs.continuous_iteratedFDeriv (m := n) (by exact_mod_cast le_top)).norm
  obtain ⟨C, hC⟩ := hK.bddAbove_image hc.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun t ht x hx => ?_⟩
  have hmem : (t, x) ∈ Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : Euclidean d) 4 :=
    ⟨ht, by simpa [Metric.mem_closedBall, dist_zero_right] using hx⟩
  exact (norm_iteratedFDeriv_slice_le hs n t x).trans
    ((hC (mem_image_of_mem _ hmem)).trans (le_max_left _ _))

private theorem weightedSymbol_derivative_bound {lo hi : Euclidean d → ℝ}
    (hlo : ContDiff ℝ ∞ lo) (hhi : ContDiff ℝ ∞ hi)
    (hu₀ : ∀ x ∈ tsupport lo, ‖x‖ ≤ 4)
    (hu : ∀ x ∈ tsupport hi, ‖x‖ ≤ 4)
    (hl : ∀ x ∈ tsupport hi, 1 / 4 ≤ ‖x‖) (r : ℝ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j ξ, ξ ∈ tsupport (scaledCutoff lo hi j) →
      ‖iteratedFDeriv ℝ n (weightedSymbol lo hi r j) ξ‖ * ‖ξ‖ ^ n ≤ C := by
  obtain ⟨Ch, hCh, hhigh⟩ := rescaledBessel_derivative_bound hhi hl r n
  have hc := ((weightedSymbol_smooth hlo hhi r 0).continuous_iteratedFDeriv
    (m := n) (by exact_mod_cast le_top)).norm
  obtain ⟨C₀, hC₀⟩ := (isCompact_closedBall (0 : Euclidean d) 4).bddAbove_image hc.continuousOn
  refine ⟨max C₀ Ch * 4 ^ n, mul_nonneg (hCh.trans (le_max_right _ _)) (by positivity), ?_⟩
  intro j ξ hξ
  cases j with
  | zero =>
    have hx : ‖ξ‖ ≤ 4 := hu₀ ξ hξ
    have hmem : ξ ∈ Metric.closedBall (0 : Euclidean d) 4 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hx
    gcongr
    exact (hC₀ (mem_image_of_mem _ hmem)).trans (le_max_left _ _)
  | succ k =>
    let t : ℝ := ((2 : ℝ) ^ (k + 1))⁻¹
    have ht : 0 ≤ t := by dsimp [t]; positivity
    have ht' : t ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
    have hx : ‖t • ξ‖ ≤ 4 := hu _ (scaledCutoff_mem_tsupport hξ)
    have hz : ∀ x, ‖x‖ < 1 / 4 → hi x = 0 := by
      intro x h
      by_contra hne
      exact h.not_ge (hl x (subset_tsupport _ hne))
    have hs : ContDiff ℝ ∞ (fun x : Euclidean d => rescaledBessel hi r (t, x)) :=
      (rescaledBessel_smooth hhi hz r).comp (contDiff_const.prodMk contDiff_id)
    rw [rescaledBessel_eq]
    change ‖iteratedFDeriv ℝ n (fun x => rescaledBessel hi r (t, t • x)) ξ‖ *
      ‖ξ‖ ^ n ≤ _
    rw [iteratedFDeriv_comp_const_smul t (hs.of_le (by exact_mod_cast le_top))]
    simp only [norm_smul, Real.norm_of_nonneg (pow_nonneg ht _)]
    have hscale : t * ‖ξ‖ = ‖t • ξ‖ := by rw [norm_smul, Real.norm_of_nonneg ht]
    rw [mul_comm (t ^ n), mul_assoc, ← mul_pow, hscale]
    gcongr
    exact (hhigh t ⟨ht, ht'⟩ _ hx).trans (le_max_right _ _)

/-- At a fixed radius, the positive indices that can contribute lie in
an interval of at most five consecutive integers. -/
private theorem dyadic_overlap (K : Finset ℕ) (ρ : ℝ)
    (hK : ∀ j ∈ K, 0 < j → (2 : ℝ) ^ j / 4 ≤ ρ ∧ ρ ≤ 4 * (2 : ℝ) ^ j) :
    K.card ≤ 6 := by
  let P := K.erase 0
  have hP (j : ℕ) (hj : j ∈ P) : (2 : ℝ) ^ j / 4 ≤ ρ ∧ ρ ≤ 4 * (2 : ℝ) ^ j := by
    obtain ⟨hzero, hj'⟩ := Finset.mem_erase.mp hj
    exact hK j hj' (Nat.pos_of_ne_zero hzero)
  have hcard : P.card ≤ 5 := by
    by_cases hne : P.Nonempty
    · let a := P.min' hne
      have ha := hP a (P.min'_mem hne)
      have hsub : P ⊆ Finset.Icc a (a + 4) := by
        intro j hj
        apply Finset.mem_Icc.mpr
        refine ⟨P.min'_le _ hj, (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp ?_⟩
        have hj' := (hP j hj).1
        rw [pow_add]
        norm_num
        linarith
      exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      omega
  have hcard' := Finset.pred_card_le_card_erase (s := K) (a := 0)
  change K.card - 1 ≤ P.card at hcard'
  omega

private theorem exists_uniform_signed_bound {lo hi : Euclidean d → ℝ}
    (hlo : ContDiff ℝ ∞ lo) (hhi : ContDiff ℝ ∞ hi)
    (hu₀ : ∀ x ∈ tsupport lo, ‖x‖ ≤ 4)
    (hu : ∀ x ∈ tsupport hi, ‖x‖ ≤ 4)
    (hl : ∀ x ∈ tsupport hi, 1 / 4 ≤ ‖x‖) (r : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (J : Finset ℕ) (ε : ℕ → ℝ), (∀ j ∈ J, |ε j| ≤ 1) →
      let M := fun ξ => ∑ j ∈ J, (ε j : ℂ) * weightedSymbol lo hi r j ξ
      ContDiff ℝ ∞ M ∧ HasCompactSupport M ∧ Specs.AN06.Multipliers.Mihlin.SymbolBound M A := by
  classical
  let N := Specs.AN06.Multipliers.Mihlin.order d
  choose C hC hbound using weightedSymbol_derivative_bound hlo hhi hu₀ hu hl r
  let B := ∑ n ∈ Finset.range (N + 1), C n
  have hB : 0 ≤ B := Finset.sum_nonneg (fun n _ => hC n)
  have hCB (n : ℕ) (hn : n ≤ N) : C n ≤ B :=
    Finset.single_le_sum (f := C) (fun i _ => hC i) (Finset.mem_range.mpr (by omega))
  refine ⟨6 * B, by positivity, ?_⟩
  intro J ε hε
  let Mj (j : ℕ) := fun ξ => (ε j : ℂ) * weightedSymbol lo hi r j ξ
  have hMj (j : ℕ) : ContDiff ℝ ∞ (Mj j) :=
    contDiff_const.mul (weightedSymbol_smooth hlo hhi r j)
  have hSupp (j : ℕ) : tsupport (Mj j) ⊆ tsupport (scaledCutoff lo hi j) :=
    tsupport_mul_subset_right.trans (weightedSymbol_tsupport r j)
  have hCompact (j : ℕ) : HasCompactSupport (Mj j) :=
    compactSupport_of_tsupport_norm_le (fun ξ hξ =>
      scaledCutoff_upper hu₀ hu j ξ (hSupp j hξ))
  have hsumCompact : HasCompactSupport (fun ξ => ∑ j ∈ J, Mj j ξ) := by
    clear hε
    induction J using Finset.cons_induction with
    | empty =>
      simpa only [Finset.sum_empty, Pi.zero_def] using
        (HasCompactSupport.zero : HasCompactSupport (0 : Euclidean d → ℂ))
    | cons j J hj ih =>
      simp only [Finset.sum_cons]
      exact (hCompact j).add ih
  have hsumSmooth : ContDiff ℝ ∞ (fun ξ => ∑ j ∈ J, Mj j ξ) :=
    ContDiff.sum (fun j _ => hMj j)
  refine ⟨hsumSmooth, hsumCompact, (hsumSmooth.of_le (by exact_mod_cast le_top)).contDiffOn, ?_⟩
  intro n hn β ξ hξ
  let K := J.filter (fun j => ξ ∈ tsupport (scaledCutoff lo hi j))
  have hKcard : K.card ≤ 6 := by
    apply dyadic_overlap K ‖ξ‖
    intro j hj hj'
    have hjmem := (Finset.mem_filter.mp hj).2
    refine ⟨?_, scaledCutoff_upper hu₀ hu j ξ hjmem⟩
    simpa [div_eq_mul_inv, mul_comm] using scaledCutoff_lower hl j hj' ξ hjmem
  have hzero (j : ℕ) (hj : j ∈ J) (hj' : j ∉ K) :
      iteratedFDeriv ℝ n (Mj j) ξ = 0 := by
    by_contra hne
    exact hj' (Finset.mem_filter.mpr ⟨hj, hSupp j (support_iteratedFDeriv_subset n hne)⟩)
  have hderiv :
      iteratedFDeriv ℝ n (fun ξ => ∑ j ∈ J, Mj j ξ) ξ =
        ∑ j ∈ K, iteratedFDeriv ℝ n (Mj j) ξ := by
    rw [iteratedFDeriv_fun_sum_apply
      (fun j _ => ((hMj j).of_le (by exact_mod_cast le_top)).contDiffAt)]
    symm
    exact Finset.sum_subset (Finset.filter_subset _ _) hzero
  have hξpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  have hw (j : ℕ) (hj : j ∈ K) :
      ‖iteratedFDeriv ℝ n (Mj j) ξ‖ ≤ B * (‖ξ‖ ^ n)⁻¹ := by
    obtain ⟨hjJ, hjsupp⟩ := Finset.mem_filter.mp hj
    have hreal : Mj j = fun x => ε j • weightedSymbol lo hi r j x := by
      funext x
      exact Complex.real_smul.symm
    rw [hreal, iteratedFDeriv_const_smul_apply'
      ((weightedSymbol_smooth hlo hhi r j).of_le (by exact_mod_cast le_top)).contDiffAt, norm_smul]
    have he : ‖ε j‖ ≤ 1 := by simpa [Real.norm_eq_abs] using hε j hjJ
    refine (mul_le_of_le_one_left (norm_nonneg _) he).trans ?_
    rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hξpos _)]
    exact (hbound n j ξ hjsupp).trans (hCB n hn)
  change ‖iteratedFDeriv ℝ n (fun ξ => ∑ j ∈ J, Mj j ξ) ξ
    (fun k => Specs.AN06.Fourier.coordinateBasis d (β k))‖ ≤ (6 * B) * ‖ξ‖ ^ (-(n : ℤ))
  rw [zpow_neg, zpow_natCast]
  calc
    _ ≤ ‖iteratedFDeriv ℝ n (fun ξ => ∑ j ∈ J, Mj j ξ) ξ‖ := by
      simpa only [OrthonormalBasis.norm_eq_one, Finset.prod_const_one, mul_one] using
        (iteratedFDeriv ℝ n (fun ξ => ∑ j ∈ J, Mj j ξ) ξ).le_opNorm
          (fun k => Specs.AN06.Fourier.coordinateBasis d (β k))
    _ ≤ ∑ j ∈ K, ‖iteratedFDeriv ℝ n (Mj j) ξ‖ := by
      rw [hderiv]
      exact norm_sum_le _ _
    _ ≤ ∑ _j ∈ K, B * (‖ξ‖ ^ n)⁻¹ := Finset.sum_le_sum hw
    _ ≤ (6 * B) * (‖ξ‖ ^ n)⁻¹ := by
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
      gcongr
      exact_mod_cast hKcard

/-- Both finite signed sums obey the Mihlin hypothesis with one bound
independent of the chosen indices and signs. -/
theorem besselSignedSymbols : Specs.AN06.FunctionSpaces.besselSignedSymbolsType := by
  intro d _ χ s
  have hlow : ∀ ξ ∈ tsupport (χ : Euclidean d → ℝ), ‖ξ‖ ≤ 4 :=
    fun ξ hξ => (tsupport_norm_le (fun x hx => χ.eq_zero x hx.le) ξ hξ).trans (by norm_num)
  obtain ⟨Am, hAm, hm⟩ := exists_uniform_signed_bound χ.smooth (dyadicProfile_smooth χ)
    hlow (fun ξ hξ => (dyadicProfile_upper χ ξ hξ).trans (by norm_num))
    (fun ξ hξ => (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2).trans (dyadicProfile_lower χ ξ hξ)) (-s)
  obtain ⟨An, hAn, hn⟩ := exists_uniform_signed_bound (reproducingLow_smooth χ)
    (reproducingProfile_smooth χ) (reproducingLow_upper χ) (reproducingProfile_upper χ)
    (reproducingProfile_lower χ) s
  refine ⟨max Am An, hAm.trans (le_max_left _ _), ?_⟩
  intro J ε hε
  have hmEq (j : ℕ) :
      Specs.AN06.FunctionSpaces.besselDyadicSymbol χ s j = weightedSymbol χ (dyadicProfile χ) (-s) j := by
    funext ξ
    simp only [Specs.AN06.FunctionSpaces.besselDyadicSymbol, weightedSymbol,
      dyadicSymbol_eq_scaledCutoff, mul_neg, neg_mul, neg_neg]
  have hnEq (j : ℕ) :
      Specs.AN06.FunctionSpaces.besselReproducingSymbol χ s j =
        weightedSymbol (reproducingLow χ) (reproducingProfile χ) s j := by
    funext ξ
    simp only [Specs.AN06.FunctionSpaces.besselReproducingSymbol, weightedSymbol,
      reproducingCutoff_eq_scaledCutoff]
  simp only [hmEq, hnEq]
  obtain ⟨hms, hmc, hmb⟩ := hm J ε hε
  obtain ⟨hns, hnc, hnb⟩ := hn J ε hε
  refine ⟨⟨hms, hmc, hmb.1, ?_⟩, ⟨hns, hnc, hnb.1, ?_⟩⟩
  · intro k hk β ξ hξ
    exact (hmb.2 k hk β ξ hξ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · intro k hk β ξ hξ
    exact (hnb.2 k hk β ξ hξ).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

end

end AN06.FunctionSpaces
