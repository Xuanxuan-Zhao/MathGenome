import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Oscillatory.StationaryPhase
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Oscillatory.QuadraticPhase
import MathGenome.Internal.HarmonicAnalysis01.AN06.Oscillation.GradientShells
import MathGenome.Internal.MultivariableAnalysis.D04.C05.Morse
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.MeasureTheory.Function.Jacobian

open Filter Function MeasureTheory Set
open scoped Asymptotics BigOperators ContDiff Matrix Topology

namespace FourierAN06.Oscillatory

noncomputable section

open Specs.AN06.Fourier (dot)
open Specs.AN06.Oscillation
open Specs.D04.C01.EuclideanInterfaces.Model (standardBasis)
open Specs.D04.C03.Symmetry.Model (hessian)

private abbrev Euclidean (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d : ℕ} {U : Set (Euclidean d)} {φ : Euclidean d → ℝ} {a : Euclidean d → ℂ}

private theorem smoothFDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Euclidean d → F} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (fderiv ℝ f) U := by
  apply (hf.fderivWithin hU.uniqueDiffOn (m := ∞) (by simp)).congr
  intro x hx
  exact (fderivWithin_of_mem_nhds (hU.mem_nhds hx)).symm

private theorem continuousGradientWithin (hU : IsOpen U) (hφ : ContDiffOn ℝ ∞ φ U) :
    ContinuousOn (gradientWithin φ U) U :=
  (InnerProductSpace.toDual ℝ (Euclidean d)).symm.continuous.comp_continuousOn
    (hφ.fderivWithin hU.uniqueDiffOn (m := 0) (by simp)).continuousOn

private theorem exists_gradient_lower_bound (hU : IsOpen U) (hφ : ContDiffOn ℝ ∞ φ U)
    (ha : SmoothCompactAmplitude U a) (hS : stationarySet φ a = ∅) :
    ∃ m : ℝ, 0 < m ∧ ∀ x ∈ tsupport a, m ≤ ‖gradientWithin φ U x‖ := by
  rcases (tsupport a).eq_empty_or_nonempty with hs | hs
  · exact ⟨1, zero_lt_one, by simp [hs]⟩
  · obtain ⟨x, hx, hmin⟩ := ha.2.1.exists_isMinOn hs
      ((continuousGradientWithin hU hφ).norm.mono ha.2.2)
    refine ⟨‖gradientWithin φ U x‖, norm_pos_iff.mpr ?_, fun y hy => hmin hy⟩
    intro hz
    have hder := congrArg (InnerProductSpace.toDual ℝ (Euclidean d)) hz
    rw [toDual_gradientWithin, map_zero,
      fderivWithin_of_mem_nhds (hU.mem_nhds (ha.2.2 hx))] at hder
    have hcrit : x ∈ stationarySet φ a := ⟨hx, hder⟩
    simp [hS] at hcrit

private theorem nonstationary_decay (hU : IsOpen U) (hφ : ContDiffOn ℝ ∞ φ U)
    (ha : SmoothCompactAmplitude U a) (hS : stationarySet φ a = ∅) (N : ℕ)
    (hN : 1 ≤ N) :
    (fun L : ℝ => oscillatoryIntegral U φ a L 0) =O[atTop] (fun L : ℝ => L ^ (-(N : ℝ))) := by
  obtain ⟨m, hm, hmb⟩ := exists_gradient_lower_bound hU hφ ha hS
  let P : Euclidean d → ℝ := fun x => m⁻¹ * φ x
  let ψ : ContDiffBump (0 : Euclidean d) := ⟨1, 2, by norm_num, by norm_num⟩
  have hψ : IsGradientCutoff (ψ : Euclidean d → ℝ) :=
    ⟨ψ.contDiff,
      fun x hx => ψ.one_of_mem_closedBall (by simpa [ψ, Metric.mem_closedBall, dist_zero_right]),
      fun x hx => ψ.zero_of_le_dist (by simpa [ψ, dist_zero_right])⟩
  have hP : ContDiffOn ℝ ∞ P U := contDiffOn_const.mul hφ
  have hscale (x : Euclidean d) (hx : x ∈ tsupport a) :
      translatedGradient U P 0 x = m⁻¹ • gradientWithin φ U x := by
    have hD : HasFDerivWithinAt φ (fderivWithin ℝ φ U x) U x :=
      (hφ.differentiableOn (by simp) x (ha.2.2 hx)).hasFDerivWithinAt
    change (InnerProductSpace.toDual ℝ (Euclidean d)).symm (fderivWithin ℝ P U x) + 0 = _
    have hDP : HasFDerivWithinAt P (m⁻¹ • fderivWithin ℝ φ U x) U x :=
      hD.const_smul m⁻¹
    rw [add_zero, hDP.fderivWithin (hU.uniqueDiffOn x (ha.2.2 hx)), map_smul]
    rfl
  have hampl : (fun x => a x * ((1 - ψ ((1 / 2 : ℝ)⁻¹ • translatedGradient U P 0 x) : ℝ) : ℂ)) = a := by
    funext x
    by_cases hx : x ∈ tsupport a
    · have hn : 2 ≤ ‖(1 / 2 : ℝ)⁻¹ • translatedGradient U P 0 x‖ := by
        rw [hscale x hx, norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm.le)]
        norm_num
        have h := mul_le_mul_of_nonneg_left (hmb x hx) (inv_nonneg.mpr hm.le)
        rw [inv_mul_cancel₀ hm.ne'] at h
        linarith
      rw [hψ.2.2 _ hn]
      simp
    · simp [image_eq_zero_of_notMem_tsupport hx]
  obtain ⟨C, _hC, hbound⟩ := AN06.Oscillation.gradientOuterEstimate hU hP ha hψ N hN
  apply Asymptotics.IsBigO.of_bound (C * (m⁻¹) ^ N)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  have heq : oscillatoryIntegral U P a (m * L) 0 = oscillatoryIntegral U φ a L 0 := by
    unfold oscillatoryIntegral
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      have hphase : m * L * translatedPhase P 0 x = L * translatedPhase φ 0 x := by
        simp only [translatedPhase, dot, inner_zero_left, add_zero, P]
        rw [mul_mul_mul_comm, mul_inv_cancel₀ hm.ne', one_mul]
      dsimp only
      rw [hphase]
  have H := hbound 0 (1 / 2) (m * L) le_rfl (by norm_num) (mul_ne_zero hm.ne' hL.ne')
  simp only [hampl, heq, abs_of_pos (mul_pos hm hL), mul_inv_rev, mul_pow] at H
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hL.le _), Real.rpow_neg hL.le, Real.rpow_natCast,
    ← inv_pow]
  convert H using 1
  ring

private def secondDerivative {n : ℕ} (f : Euclidean n → ℝ) (x : Euclidean n) :
    LinearMap.BilinForm ℝ (Euclidean n) where
  toFun u := (fderiv ℝ (fderiv ℝ f) x u).toLinearMap
  map_add' u v := by ext w; simp
  map_smul' c u := by ext w; simp

private theorem secondDerivative_apply {n : ℕ} (f : Euclidean n → ℝ) (x u v : Euclidean n) :
    secondDerivative f x u v = fderiv ℝ (fderiv ℝ f) x u v := rfl

private theorem hessian_eq_matrix (hU : IsOpen U) (hφ : ContDiffOn ℝ ∞ φ U)
    {x : Euclidean d} (hx : x ∈ U) :
    hessian φ x = LinearMap.toMatrix₂ (standardBasis d) (standardBasis d) (secondDerivative φ x) := by
  ext i j
  let v := standardBasis d j
  let u := standardBasis d i
  rw [LinearMap.toMatrix₂_apply]
  change lineDeriv ℝ (fun z => lineDeriv ℝ φ z v) x u = _
  have hEq : (fun z => lineDeriv ℝ φ z v) =ᶠ[𝓝 x] (fun z => fderiv ℝ φ z v) := by
    filter_upwards [hU.mem_nhds hx] with z hz
    exact ((hφ z hz).contDiffAt (hU.mem_nhds hz)).differentiableAt
      (by simp) |>.lineDeriv_eq_fderiv
  have hD := ((smoothFDeriv hU hφ x hx).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have h := hD.hasFDerivAt.clm_apply (hasFDerivAt_const v x)
  have hline := (h.hasLineDerivAt u).congr_of_eventuallyEq hEq
  rw [hline.lineDeriv]
  simp [secondDerivative_apply, u, v]

private theorem hessian_isSymm (hU : IsOpen U) (hφ : ContDiffOn ℝ ∞ φ U)
    {x : Euclidean d} (hx : x ∈ U) : (hessian φ x).IsSymm := by
  have hC := (D04.smoothOn_iff_contDiffOn U φ hU).mpr hφ
  exact D04.hessian_symmetric U φ x (D04.crOn_timesDifferentiableAt 2 U φ hU (hC 2) x hx)

private theorem stationarySet_isCompact (hU : IsOpen U) (hφ : ContDiffOn ℝ ∞ φ U)
    (ha : SmoothCompactAmplitude U a) : IsCompact (stationarySet φ a) := by
  have hd := (smoothFDeriv hU hφ).continuousOn.mono ha.2.2
  obtain ⟨F, hF, heq⟩ := continuousOn_iff_isClosed.mp hd {0} isClosed_singleton
  have hS : stationarySet φ a = F ∩ tsupport a := by
    rw [← heq]
    ext x
    simp [stationarySet, and_comm]
  rw [hS]
  exact ha.2.1.inter_left hF

private theorem stationarySet_finite (hU : IsOpen U) (hφ : ContDiffOn ℝ ∞ φ U)
    (ha : SmoothCompactAmplitude U a) (hnd : ∀ x ∈ stationarySet φ a, (hessian φ x).det ≠ 0) :
    (stationarySet φ a).Finite := by
  refine (stationarySet_isCompact hU hφ ha).finite (isDiscrete_iff_forall_mem_exists_isOpen.mpr ?_)
  intro x hx
  have hxU := ha.2.2 hx.1
  let D := fderiv ℝ (fderiv ℝ φ) x
  let T := (InnerProductSpace.toDual ℝ (Euclidean d)).symm
  let A := T.toContinuousLinearEquiv.toContinuousLinearMap.comp D
  have hnd' : (LinearMap.toMatrix₂ (standardBasis d) (standardBasis d) (secondDerivative φ x)).det ≠ 0 := by
    rw [← hessian_eq_matrix hU hφ hxU]
    exact hnd x hx
  have hi : Function.Injective A := by
    apply (injective_iff_map_eq_zero A).mpr
    intro u hu
    have he : (secondDerivative φ x) u = 0 := by
      change T (D u) = 0 at hu
      rw [← T.map_zero] at hu
      have hdu := T.injective hu
      change (D u).toLinearMap = 0
      simp [hdu]
    have hb := LinearMap.separatingLeft_of_det_ne_zero (standardBasis d) hnd'
    exact hb u (fun v => by simp [he])
  have hs : Function.Surjective A := LinearMap.injective_iff_surjective.mp hi
  let e : Euclidean d ≃L[ℝ] Euclidean d :=
    ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.mpr hi) (LinearMap.range_eq_top.mpr hs)
  let g := T ∘ fderiv ℝ φ
  have hdiff := (smoothFDeriv hU hφ x hxU).contDiffAt (hU.mem_nhds hxU)
  have hg : ContDiffAt ℝ ∞ g x := T.toContinuousLinearEquiv.contDiff.contDiffAt.comp x hdiff
  have hg' : HasFDerivAt g (e : Euclidean d →L[ℝ] Euclidean d) x :=
    T.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp x
      (hdiff.differentiableAt (by simp)).hasFDerivAt
  let h := (hg.hasStrictFDerivAt' hg' (by simp)).toOpenPartialHomeomorph g
  have hmem : x ∈ h.source := (hg.hasStrictFDerivAt' hg' (by simp)).mem_toOpenPartialHomeomorph_source
  refine ⟨h.source, h.open_source, ?_⟩
  ext y
  constructor
  · intro hy
    apply mem_singleton_iff.mpr
    apply h.injOn hy.1 hmem
    change T (fderiv ℝ φ y) = T (fderiv ℝ φ x)
    rw [hy.2.2, hx.2]
  · rintro (rfl : y = x)
    exact ⟨hmem, hx⟩

private theorem ncard_filter {ι : Type*} [Fintype ι] (p : ι → Prop) [DecidablePred p] :
    {i | p i}.ncard = (Finset.univ.filter p).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext i
  simp

private theorem sign_counts_add {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (hw : ∀ i, w i ≠ 0) : {i | 0 < w i}.ncard + {i | w i < 0}.ncard = Fintype.card ι := by
  rw [ncard_filter, ncard_filter]
  have h : (fun i => w i < 0) = (fun i => ¬ 0 < w i) := by
    funext i
    exact propext ⟨fun hn hp => (not_lt_of_gt hn) hp,
      fun hp => lt_of_le_of_ne (le_of_not_gt hp) (hw i)⟩
  simp only [h, Finset.card_filter_add_card_filter_not, Finset.card_univ]

/-- For a real symmetric Hessian, its inertia indices count the eigenvalues
of each strict sign, with multiplicity. -/
private theorem inertia_eq_eigenvalue_counts {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.IsHermitian) :
    sigPos H.toQuadraticForm' = {i | 0 < hH.eigenvalues i}.ncard ∧
      sigNeg H.toQuadraticForm' = {i | hH.eigenvalues i < 0}.ncard := by
  let P : Matrix (Fin d) (Fin d) ℝ := hH.eigenvectorUnitary
  have hP : IsUnit P := Unitary.isUnit_coe
  let e := Matrix.toLinearEquiv' P hP.invertible
  have he : LinearMap.toMatrix' e.toLinearMap = P := by
    exact LinearMap.toMatrix'_toLin' _
  have hdiag : Pᵀ * H * P = Matrix.diagonal hH.eigenvalues := by
    have h := hH.conjStarAlgAut_star_eigenvectorUnitary
    simpa [P, Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hQ : H.toQuadraticForm'.comp e.toLinearMap =
      QuadraticMap.weightedSumSquares ℝ hH.eigenvalues := by
    apply (QuadraticMap.associated_rightInverse ℝ).injective
    apply (Matrix.toLinearMap₂' ℝ).symm.injective
    change QuadraticForm.toMatrix' (H.toQuadraticForm'.comp e.toLinearMap) =
      QuadraticForm.toMatrix' (QuadraticMap.weightedSumSquares ℝ hH.eigenvalues)
    rw [QuadraticForm.toMatrix'_comp, he,
      D04.Morse.matrix_toMatrix H (Matrix.isHermitian_iff_isSymm.mp hH),
      D04.Morse.diagonal_toMatrix, hdiag]
  have hIso := H.toQuadraticForm'.isometryEquivOfCompLinearEquiv e
  rw [hQ] at hIso
  constructor
  · exact QuadraticForm.sigPos_of_equiv_weightedSumSquares ⟨hIso⟩
  · exact QuadraticForm.sigNeg_of_equiv_weightedSumSquares ⟨hIso⟩

private def orderedSigns (p : ℕ) (i : Fin d) : ℝ :=
  if i.val < p then 1 else -1

private theorem orderedSigns_signed (p : ℕ) (i : Fin d) :
    orderedSigns p i = -1 ∨ orderedSigns p i = 1 := by
  by_cases hi : i.val < p <;> simp [orderedSigns, hi]

private theorem sum_orderedSigns {p q : ℕ} (hpq : p + q = d) :
    (∑ i : Fin d, orderedSigns p i) = (p : ℝ) - (q : ℝ) := by
  have hcard : (Finset.univ.filter (fun i : Fin d => i.val < p)).card = p := by
    rw [Fin.card_filter_val_lt, min_eq_right (by omega)]
  have hCard' := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin d))) (fun i => i.val < p)
  have hcard' : (Finset.univ.filter (fun i : Fin d => ¬ i.val < p)).card = q := by
    rw [hcard, Finset.card_univ, Fintype.card_fin] at hCard'
    omega
  unfold orderedSigns
  rw [Finset.sum_ite]
  simp only [Finset.sum_const, nsmul_eq_mul, hcard, hcard', mul_one, mul_neg, sub_eq_add_neg]

private theorem standardQuadratic_scale (p : ℕ) (y : Euclidean d) :
    Specs.D04.C05.Morse.standardQuadratic p (Real.sqrt (1 / 2) • y) =
      signedSquares (orderedSigns p) y / 2 := by
  unfold Specs.D04.C05.Morse.standardQuadratic signedSquares
  simp only [PiLp.smul_apply, smul_eq_mul, mul_pow,
    Real.sq_sqrt (by norm_num : 0 ≤ (1 / 2 : ℝ))]
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i.val < p
  · simp only [orderedSigns, ite_eq_left hi, ite_eq_right (not_le_of_gt hi), sub_zero, one_mul]
    ring
  · simp only [orderedSigns, ite_eq_right hi, ite_eq_left (Nat.le_of_not_gt hi)]
    ring

private structure StationaryChart (U : Set (Euclidean d)) (φ : Euclidean d → ℝ)
    (x : Euclidean d) (ε : Fin d → ℝ) where
  coord : OpenPartialHomeomorph (Euclidean d) (Euclidean d)
  source_zero : 0 ∈ coord.source
  center : coord 0 = x
  target_subset : coord.target ⊆ U
  smooth : ContDiffOn ℝ ∞ coord coord.source
  smooth_inv : ContDiffOn ℝ ∞ coord.symm coord.target
  normal : ∀ y ∈ coord.source, φ (coord y) = φ x + signedSquares ε y / 2

private theorem exists_stationaryChart (hU : IsOpen U) (hφ : ContDiffOn ℝ ∞ φ U)
    {x : Euclidean d} (hx : x ∈ U) (hc : fderiv ℝ φ x = 0) (hnd : (hessian φ x).det ≠ 0) :
    ∃ ε : Fin d → ℝ, (∀ i, ε i = -1 ∨ ε i = 1) ∧
        (∑ i, ε i) = stationarySignature φ x ∧ Nonempty (StationaryChart U φ x ε) := by
  let H := hessian φ x
  let p := sigPos H.toQuadraticForm'
  let q := sigNeg H.toQuadraticForm'
  have hsym : H.IsSymm := hessian_isSymm hU hφ hx
  have hherm := Matrix.isHermitian_iff_isSymm.mpr hsym
  have hw (i : Fin d) : hherm.eigenvalues i ≠ 0 := by
    intro hi
    have hzero := Finset.prod_eq_zero (Finset.mem_univ i) hi
    exact hnd (hherm.det_eq_prod_eigenvalues.trans hzero)
  have hcount := inertia_eq_eigenvalue_counts hherm
  have hpq : p + q = d := by
    change sigPos H.toQuadraticForm' + sigNeg H.toQuadraticForm' = d
    rw [hcount.1, hcount.2]
    simpa using sign_counts_add hherm.eigenvalues hw
  obtain ⟨X, Y, χ, ψ, hX, hY, hxX, h0Y, hXU, hbij, hmap, hleft, hright,
    hχx, hψ0, hχ, hψ, hnormal⟩ := D04.Morse.morse_smooth U φ x p q hU hx
      ((D04.smoothOn_iff_contDiffOn U φ hU).mpr hφ) hc hsym hnd rfl rfl hpq
  let e : OpenPartialHomeomorph (Euclidean d) (Euclidean d) :=
    { toFun := χ
      invFun := ψ
      source := X
      target := Y
      map_source' := hbij.mapsTo
      map_target' := hmap
      left_inv' := hleft
      right_inv' := hright
      continuousOn_toFun := hχ.continuousOn
      continuousOn_invFun := hψ.continuousOn
      open_source := hX
      open_target := hY }
  let c := Real.sqrt (1 / 2)
  have hc0 : c ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  let R : Euclidean d ≃ₜ Euclidean d := Homeomorph.smulOfNeZero c hc0
  let F := R.toOpenPartialHomeomorph.trans e.symm
  have hs : F.source = {y : Euclidean d | c • y ∈ Y} := by
    simp [F, R, e, Homeomorph.toOpenPartialHomeomorph,
      Homeomorph.toOpenPartialHomeomorphOfImageEq]
    rfl
  have ht : F.target = X := by
    simp [F, R, e, Homeomorph.toOpenPartialHomeomorph,
      Homeomorph.toOpenPartialHomeomorphOfImageEq]
  have hF (y : Euclidean d) : F y = ψ (c • y) := rfl
  have hSign : (∑ i : Fin d, orderedSigns p i) = stationarySignature φ x := by
    rw [sum_orderedSigns hpq, stationarySignature, dite_eq_left hherm]
    change (sigPos H.toQuadraticForm' : ℝ) - (sigNeg H.toQuadraticForm' : ℝ) = _
    rw [hcount.1, hcount.2]
  refine ⟨orderedSigns p, orderedSigns_signed p, hSign, ⟨F, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [hs]
    simpa using h0Y
  · simpa [hF] using hψ0
  · rw [ht]
    exact hXU
  · rw [hs]
    exact hψ.comp (contDiff_id.const_smul c).contDiffOn (fun _ hy => hy)
  · rw [ht]
    change ContDiffOn ℝ ∞ (fun z => c⁻¹ • χ z) X
    exact hχ.const_smul c⁻¹
  · intro y hy
    rw [hs] at hy
    rw [hF, hnormal _ hy, standardQuadratic_scale]

private theorem chart_det_ne_zero {x : Euclidean d} {ε : Fin d → ℝ}
    (c : StationaryChart U φ x ε) {y : Euclidean d} (hy : y ∈ c.coord.source) :
    (fderiv ℝ c.coord y).det ≠ 0 := by
  have hy' := c.coord.map_source hy
  have h₁ := ((c.smooth y hy).contDiffAt (c.coord.open_source.mem_nhds hy)).differentiableAt (by simp)
  have h₂ := ((c.smooth_inv _ hy').contDiffAt (c.coord.open_target.mem_nhds hy')).differentiableAt (by simp)
  have heq : (c.coord.symm ∘ c.coord) =ᶠ[𝓝 y] id := by
    filter_upwards [c.coord.open_source.mem_nhds hy] with z hz
    exact c.coord.left_inv hz
  have hchain : (fderiv ℝ c.coord.symm (c.coord y)).comp (fderiv ℝ c.coord y) = .id ℝ _ := by
    rw [← fderiv_comp y h₂ h₁, heq.fderiv_eq, fderiv_id]
  have hdet := congrArg ContinuousLinearMap.det hchain
  change LinearMap.det
    ((fderiv ℝ c.coord.symm (c.coord y)).toLinearMap.comp (fderiv ℝ c.coord y).toLinearMap)
    = LinearMap.det (LinearMap.id : Euclidean d →ₗ[ℝ] Euclidean d) at hdet
  rw [LinearMap.det_comp, LinearMap.det_id] at hdet
  intro hzero
  change LinearMap.det (fderiv ℝ c.coord y).toLinearMap = 0 at hzero
  rw [hzero, mul_zero] at hdet
  exact zero_ne_one hdet

private theorem secondDerivative_comp_critical {u : Euclidean d} {F : Euclidean d → Euclidean d}
    {V : Set (Euclidean d)} (hU : IsOpen U) (hφ : ContDiffOn ℝ ∞ φ U)
    (hV : IsOpen V) (hF : ContDiffOn ℝ ∞ F V) (hu : u ∈ V) (hmap : MapsTo F V U)
    (hc : fderiv ℝ φ (F u) = 0) :
    secondDerivative (φ ∘ F) u =
      (secondDerivative φ (F u)).compl₁₂ (fderiv ℝ F u).toLinearMap (fderiv ℝ F u).toLinearMap := by
  have hFD : ContDiffAt ℝ ∞ F u := (hF u hu).contDiffAt (hV.mem_nhds hu)
  have hDφ := (smoothFDeriv hU hφ (F u) (hmap hu)).contDiffAt (hU.mem_nhds (hmap hu))
  have hchain : fderiv ℝ (φ ∘ F) =ᶠ[𝓝 u] (fun z => (fderiv ℝ φ (F z)).comp (fderiv ℝ F z)) := by
    filter_upwards [hV.mem_nhds hu] with z hz
    exact fderiv_comp z
      (((hφ (F z) (hmap hz)).contDiffAt (hU.mem_nhds (hmap hz))).differentiableAt (by simp))
      (((hF z hz).contDiffAt (hV.mem_nhds hz)).differentiableAt (by simp))
  have hDφF := (hDφ.differentiableAt (by simp)).comp u (hFD.differentiableAt (by simp))
  have hDF := ((smoothFDeriv hV hF u hu).contDiffAt (hV.mem_nhds hu)).differentiableAt (by simp)
  ext v w
  simp only [secondDerivative_apply, LinearMap.compl₁₂_apply, ContinuousLinearMap.coe_coe]
  have hprod := fderiv_clm_comp hDφF hDF
  dsimp only [Function.comp_apply] at hprod
  rw [hchain.fderiv_eq, hprod, fderiv_comp u
    (hDφ.differentiableAt (by simp)) (hFD.differentiableAt (by simp))]
  change (fderiv ℝ φ (F u)) (fderiv ℝ (fderiv ℝ F) u v w) +
    fderiv ℝ (fderiv ℝ φ) (F u) (fderiv ℝ F u v) (fderiv ℝ F u w) = _
  rw [hc]
  simp

private def quadraticDerivative (ε : Fin d → ℝ) :
    Euclidean d →L[ℝ] (Euclidean d →L[ℝ] ℝ) :=
  ∑ i, (PiLp.proj 2 (fun _ : Fin d => ℝ) i).smulRight (ε i • PiLp.proj 2 _ i)

private theorem quadraticDerivative_apply (ε : Fin d → ℝ) (y z : Euclidean d) :
    quadraticDerivative ε y z = ∑ i, ε i * y i * z i := by
  simp only [quadraticDerivative, sum_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  change y i * (ε i * z i) = ε i * y i * z i
  ring

private theorem fderiv_signedQuadratic (ε : Fin d → ℝ) (y : Euclidean d) (z₀ : ℝ) :
    fderiv ℝ (fun z => z₀ + signedSquares ε z / 2) y = quadraticDerivative ε y := by
  have ht (i : Fin d) :
      HasFDerivAt (fun z : Euclidean d => (1 / 2 : ℝ) * (ε i * z i ^ 2))
        ((ε i * y i) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) i) y := by
    let proj : Euclidean d →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin d => ℝ) i
    have h := (((proj.hasFDerivAt (x := y)).pow 2).const_mul (ε i)).const_mul (1 / 2)
    apply h.congr_fderiv
    ext v
    simp only [smul_apply, smul_eq_mul, Nat.reduceSubDiff, pow_one]
    change (1 / 2 : ℝ) * (ε i * ((2 : ℕ) • proj y * proj v)) = ε i * y i * proj v
    rw [show proj y = y i from rfl, two_nsmul]
    ring
  have h := (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => ht i).const_add z₀
  have heq : (fun z => z₀ + signedSquares ε z / 2) =
      (fun z : Euclidean d => z₀ + ∑ i, (1 / 2 : ℝ) * (ε i * z i ^ 2)) := by
    funext z
    rw [signedSquares, Finset.sum_div]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [heq, h.fderiv]
  ext v
  simp only [sum_apply, smul_apply, smul_eq_mul,
    quadraticDerivative_apply]
  rfl

private theorem matrix_secondDerivative_quad (ε : Fin d → ℝ) (z₀ : ℝ) :
    LinearMap.toMatrix₂ (standardBasis d) (standardBasis d)
      (secondDerivative (fun z => z₀ + signedSquares ε z / 2) 0) = Matrix.diagonal ε := by
  ext i j
  rw [LinearMap.toMatrix₂_apply, secondDerivative_apply]
  have hf : fderiv ℝ (fun z : Euclidean d => z₀ + signedSquares ε z / 2) =
      quadraticDerivative ε := funext fun y => fderiv_signedQuadratic ε y z₀
  rw [hf]
  rw [(quadraticDerivative ε).fderiv, quadraticDerivative_apply]
  simp only [standardBasis, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
    PiLp.single_apply, Matrix.diagonal_apply]
  by_cases h : i = j
  · subst j
    simp [apply_ite, Finset.sum_ite_eq, eq_comm]
  · apply Eq.trans ?_ (ite_eq_right h).symm
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : k = i
    · subst k
      simp [h]
    · simp [hk]

private theorem chart_center_jacobian (hU : IsOpen U) (hφ : ContDiffOn ℝ ∞ φ U)
    {x : Euclidean d} {ε : Fin d → ℝ} (hε : ∀ i, ε i = -1 ∨ ε i = 1)
    (c : StationaryChart U φ x ε) (hc : fderiv ℝ φ x = 0) :
    |(fderiv ℝ c.coord 0).det| = (Real.sqrt |(hessian φ x).det|)⁻¹ := by
  have hx := c.target_subset (c.center ▸ c.coord.map_source c.source_zero)
  let D := (fderiv ℝ c.coord 0).toLinearMap
  let b := standardBasis d
  let M := LinearMap.toMatrix b b D
  have heq : φ ∘ c.coord =ᶠ[𝓝 0] fun y => φ x + signedSquares ε y / 2 := by
    filter_upwards [c.coord.open_source.mem_nhds c.source_zero] with y hy
    exact c.normal y hy
  have hsecond : secondDerivative (φ ∘ c.coord) 0 =
      secondDerivative (fun y => φ x + signedSquares ε y / 2) 0 := by
    ext v w
    simp only [secondDerivative_apply, heq.fderiv.fderiv_eq]
  have hcomp := secondDerivative_comp_critical hU hφ c.coord.open_source c.smooth c.source_zero
    (fun y hy => c.target_subset (c.coord.map_source hy))
    (show fderiv ℝ φ (c.coord 0) = 0 by rw [c.center, hc])
  rw [c.center] at hcomp
  have hmatrix : Mᵀ * hessian φ x * M = Matrix.diagonal ε := by
    have h := congrArg (LinearMap.toMatrix₂ b b) (hcomp.symm.trans hsecond)
    change LinearMap.toMatrix₂ b b ((secondDerivative φ x).compl₁₂ D D) =
      LinearMap.toMatrix₂ b b (secondDerivative (fun y => φ x + signedSquares ε y / 2) 0) at h
    rwa [LinearMap.toMatrix₂_compl₁₂ b b, ← hessian_eq_matrix hU hφ hx,
      matrix_secondDerivative_quad] at h
  have hprod : |∏ i, ε i| = 1 := by
    rw [Finset.abs_prod]
    apply Finset.prod_eq_one
    intro i _
    rcases hε i with he | he <;> simp [he]
  have hdet := congrArg (fun A : Matrix (Fin d) (Fin d) ℝ => |A.det|) hmatrix
  change |(Mᵀ * hessian φ x * M).det| = |(Matrix.diagonal ε).det| at hdet
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal, hprod,
    abs_mul, abs_mul] at hdet
  have hM : M.det = (fderiv ℝ c.coord 0).det := LinearMap.det_toMatrix b D
  rw [hM] at hdet
  have hsq : (|(fderiv ℝ c.coord 0).det| * Real.sqrt |(hessian φ x).det|) ^ 2 = 1 ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (abs_nonneg _)]
    nlinarith only [hdet]
  have hmul : |(fderiv ℝ c.coord 0).det| * Real.sqrt |(hessian φ x).det| = 1 := by
    simpa only [abs_of_nonneg (by positivity : 0 ≤ |(fderiv ℝ c.coord 0).det| *
      Real.sqrt |(hessian φ x).det|), abs_one] using (sq_eq_sq_iff_abs_eq_abs _ _).mp hsq
  exact eq_inv_of_mul_eq_one_left hmul

private theorem contDiffOn_det {V : Set (Euclidean d)} {A : Euclidean d → Euclidean d →L[ℝ] Euclidean d}
    (hA : ContDiffOn ℝ ∞ A V) : ContDiffOn ℝ ∞ (fun y => (A y).det) V := by
  let b := standardBasis d
  have hentry (i j : Fin d) :
      ContDiffOn ℝ ∞ (fun y => LinearMap.toMatrix b b (A y).toLinearMap i j) V := by
    let proj : Euclidean d →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin d => ℝ) i
    simp only [LinearMap.toMatrix_apply]
    change ContDiffOn ℝ ∞ (fun y => proj (A y (b j))) V
    exact proj.contDiff.comp_contDiffOn (hA.clm_apply contDiffOn_const)
  have heq (y : Euclidean d) : (A y).det = (LinearMap.toMatrix b b (A y).toLinearMap).det :=
    (LinearMap.det_toMatrix b _).symm
  simp_rw [heq, Matrix.det_apply']
  exact ContDiffOn.sum fun σ _ =>
    contDiffOn_const.mul (contDiffOn_prod fun i _ => hentry (σ i) i)

private theorem contDiff_of_tsupport {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℂ} (hf : ∀ x ∈ tsupport f, ContDiffAt ℝ ∞ f x) : ContDiff ℝ ∞ f := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ tsupport f
  · exact hf x hx
  · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hx)

private def transportedAmplitude {x : Euclidean d} {ε : Fin d → ℝ}
    (c : StationaryChart U φ x ε) (a : Euclidean d → ℂ) : Euclidean d → ℂ :=
  c.coord.source.indicator (fun y => |(fderiv ℝ c.coord y).det| • a (c.coord y))

private theorem transported_regular {x : Euclidean d} {ε : Fin d → ℝ}
    (c : StationaryChart U φ x ε) (ha : SmoothCompactAmplitude U a)
    (hloc : tsupport a ⊆ c.coord.target) :
    ContDiff ℝ ∞ (transportedAmplitude c a) ∧ HasCompactSupport (transportedAmplitude c a) := by
  let K := c.coord.symm '' tsupport a
  have hK : IsCompact K := ha.2.1.image_of_continuousOn (c.coord.symm.continuousOn.mono hloc)
  have hKsource : K ⊆ c.coord.source := by
    rintro y ⟨z, hz, rfl⟩
    exact c.coord.map_target (hloc hz)
  have hSupp : tsupport (transportedAmplitude c a) ⊆ K := by
    apply closure_minimal _ hK.isClosed
    intro y hy
    have hne : transportedAmplitude c a y ≠ 0 := hy
    by_cases hy' : y ∈ c.coord.source
    · rw [transportedAmplitude, indicator_of_mem hy'] at hne
      have hs : c.coord y ∈ tsupport a := by
        by_contra hh
        rw [image_eq_zero_of_notMem_tsupport hh, smul_zero] at hne
        exact hne rfl
      exact ⟨c.coord y, hs, c.coord.left_inv hy'⟩
    · exact False.elim (hne (indicator_of_notMem hy' _))
  refine ⟨contDiff_of_tsupport ?_, hK.of_isClosed_subset (isClosed_tsupport _) hSupp⟩
  intro y hy
  have hyY := hKsource (hSupp hy)
  have hdet := contDiffOn_det (smoothFDeriv c.coord.open_source c.smooth)
  have hdet' := (hdet y hyY).contDiffAt (c.coord.open_source.mem_nhds hyY)
  have hay : ContDiffOn ℝ ∞ (a ∘ c.coord) c.coord.source :=
    ha.1.comp c.smooth (fun _ hz => c.target_subset (c.coord.map_source hz))
  have hay' := (hay y hyY).contDiffAt (c.coord.open_source.mem_nhds hyY)
  refine ((hdet'.abs (chart_det_ne_zero c hyY)).smul hay').congr_of_eventuallyEq ?_
  filter_upwards [c.coord.open_source.mem_nhds hyY] with z hz
  exact indicator_of_mem hz _

private def phaseWeight (φ : Euclidean d → ℝ) (L : ℝ) (x : Euclidean d) : ℂ :=
  Complex.exp ((↑(L * φ x) : ℂ) * Complex.I)

private theorem oscillatoryIntegral_zero (L : ℝ) :
    oscillatoryIntegral U φ a L 0 = ∫ x in U, phaseWeight φ L x * a x := by
  simp [oscillatoryIntegral, phaseWeight, translatedPhase, dot]

private theorem chart_integral (hU : IsOpen U) {x : Euclidean d} {ε : Fin d → ℝ}
    (c : StationaryChart U φ x ε) (hloc : tsupport a ⊆ c.coord.target) (L : ℝ) :
    oscillatoryIntegral U φ a L 0 =
      phaseWeight φ L x * quadraticIntegral ε (transportedAmplitude c a) L := by
  rw [oscillatoryIntegral_zero]
  have hrestrict : (∫ y in U, phaseWeight φ L y * a y) =
      ∫ y in c.coord.target, phaseWeight φ L y * a y := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU.measurableSet c.target_subset
    intro y hy
    rw [image_eq_zero_of_notMem_tsupport (fun h => hy.2 (hloc h)), mul_zero]
  have hder (y : Euclidean d) (hy : y ∈ c.coord.source) :
      HasFDerivAt c.coord (fderiv ℝ c.coord y) y :=
    (((c.smooth y hy).contDiffAt (c.coord.open_source.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
  rw [hrestrict, integral_target_eq_integral_abs_det_fderiv_smul volume hder,
    quadraticIntegral, ← integral_const_mul]
  symm
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := c.coord.source) (fun y hy => by
    rw [transportedAmplitude, indicator_of_notMem hy, mul_zero, mul_zero])]
  apply setIntegral_congr_fun c.coord.open_source.measurableSet
  intro y hy
  dsimp only
  rw [transportedAmplitude, indicator_of_mem hy, phaseWeight, phaseWeight, c.normal y hy]
  simp only [Complex.real_smul, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]
  have hphase : L * (signedSquares ε y / 2) = L * signedSquares ε y / 2 := by ring
  rw [hphase]
  ring

private theorem local_stationary_expansion (hU : IsOpen U) (hφ : ContDiffOn ℝ ∞ φ U)
    (ha : SmoothCompactAmplitude U a) {x : Euclidean d} {ε : Fin d → ℝ}
    (hε : ∀ i, ε i = -1 ∨ ε i = 1) (hsign : (∑ i, ε i) = stationarySignature φ x)
    (c : StationaryChart U φ x ε) (hc : fderiv ℝ φ x = 0)
    (hloc : tsupport a ⊆ c.coord.target) :
    (fun L : ℝ => oscillatoryIntegral U φ a L 0 -
      (↑((2 * Real.pi / L) ^ ((d : ℝ) / 2) : ℝ) : ℂ) * stationaryContribution φ a x L)
      =O[atTop] (fun L : ℝ => L ^ (-(d : ℝ) / 2 - 1)) := by
  let b := transportedAmplitude c a
  have b0 : b 0 = (↑(Real.sqrt |(hessian φ x).det|) : ℂ)⁻¹ * a x := by
    change transportedAmplitude c a 0 = _
    rw [transportedAmplitude, indicator_of_mem c.source_zero, c.center,
      chart_center_jacobian hU hφ hε c hc, Complex.real_smul, Complex.ofReal_inv]
  have hb := transported_regular c ha hloc
  have H := quadratic_phase d ε hε b hb.1 hb.2
  refine (Asymptotics.isBigO_of_le atTop (g := fun L : ℝ =>
    quadraticIntegral ε b L - quadraticLeadingFactor ε L * b 0) ?_).trans H
  intro L
  have h := chart_integral hU c hloc L
  change oscillatoryIntegral U φ a L 0 = phaseWeight φ L x * quadraticIntegral ε b L at h
  have hmain : phaseWeight φ L x * (quadraticLeadingFactor ε L * b 0) =
      (↑((2 * Real.pi / L) ^ ((d : ℝ) / 2) : ℝ) : ℂ) * stationaryContribution φ a x L := by
    rw [b0, quadraticLeadingFactor, hsign, stationaryContribution, phaseWeight,
      Complex.ofReal_add, add_mul, Complex.exp_add, div_eq_mul_inv]
    ring
  change ‖oscillatoryIntegral U φ a L 0 -
      (↑((2 * Real.pi / L) ^ ((d : ℝ) / 2) : ℝ) : ℂ) * stationaryContribution φ a x L‖ ≤ _
  rw [h, ← hmain, ← mul_sub, norm_mul, phaseWeight, Complex.norm_exp_ofReal_mul_I, one_mul]

private theorem exists_localized_amplitudes (ha : SmoothCompactAmplitude U a)
    (S : Finset (Euclidean d)) (V : Euclidean d → Set (Euclidean d))
    (hV : ∀ x ∈ S, IsOpen (V x) ∧ x ∈ V x) :
    ∃ b : Euclidean d → Euclidean d → ℂ,
      (∀ x ∈ S, SmoothCompactAmplitude U (b x) ∧ tsupport (b x) ⊆ V x ∧ b x x = a x) ∧
      SmoothCompactAmplitude U (fun y => a y - ∑ x ∈ S, b x y) ∧
      tsupport (fun y => a y - ∑ x ∈ S, b x y) ⊆ tsupport a ∧
      ∀ x ∈ S, x ∉ tsupport (fun y => a y - ∑ z ∈ S, b z y) := by
  classical
  have hex (x : Euclidean d) (hx : x ∈ S) : ∃ b : Euclidean d → ℂ,
      ContDiffOn ℝ ∞ b U ∧ tsupport b ⊆ tsupport a ∧
      tsupport b ⊆ V x \ ((↑S : Set (Euclidean d)) \ {x}) ∧ b =ᶠ[𝓝 x] a := by
    let W := V x \ ((↑S : Set (Euclidean d)) \ {x})
    have hW : IsOpen W := (hV x hx).1.sdiff (S.finite_toSet.sdiff (t := {x})).isClosed
    have hxW : x ∈ W := ⟨(hV x hx).2, by simp⟩
    obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hW.mem_nhds hxW)
    let χ : ContDiffBump x := ⟨r / 2, r, by positivity, half_lt_self hr⟩
    let b : Euclidean d → ℂ := fun y => (χ y : ℂ) * a y
    refine ⟨b, (Complex.ofRealCLM.contDiff.comp χ.contDiff).contDiffOn.mul ha.1,
      tsupport_mul_subset_right, ?_, ?_⟩
    · have hχ : tsupport (fun y : Euclidean d => (χ y : ℂ)) ⊆ tsupport (χ : Euclidean d → ℝ) := by
        apply closure_mono
        intro y hy
        exact fun hz => hy (by simp [show χ y = 0 from hz])
      exact tsupport_mul_subset_left.trans (hχ.trans (χ.tsupport_eq ▸ hball))
    · filter_upwards [χ.eventuallyEq_one] with y hy
      change χ y = 1 at hy
      simp [b, hy]
  choose b' hb' ha' hV' he' using hex
  let b (x : Euclidean d) : Euclidean d → ℂ := if hx : x ∈ S then b' x hx else 0
  have hb (x : Euclidean d) (hx : x ∈ S) : b x = b' x hx := dite_eq_left hx
  have hbs (x : Euclidean d) (hx : x ∈ S) : tsupport (b x) ⊆ tsupport a := hb x hx ▸ ha' x hx
  have hbr (x : Euclidean d) (hx : x ∈ S) : SmoothCompactAmplitude U (b x) :=
    ⟨hb x hx ▸ hb' x hx, ha.2.1.of_isClosed_subset (isClosed_tsupport _) (hbs x hx),
      (hbs x hx).trans ha.2.2⟩
  let r : Euclidean d → ℂ := fun y => a y - ∑ x ∈ S, b x y
  have hr : tsupport r ⊆ tsupport a := by
    apply closure_minimal _ (isClosed_tsupport _)
    intro y hy
    by_contra hy'
    have h₁ := image_eq_zero_of_notMem_tsupport hy'
    have h₂ : ∑ x ∈ S, b x y = 0 := Finset.sum_eq_zero fun x hx =>
      image_eq_zero_of_notMem_tsupport (fun h => hy' (hbs x hx h))
    exact hy (sub_eq_zero.mpr (h₁.trans h₂.symm))
  refine ⟨b, ?_, ?_, hr, ?_⟩
  · intro x hx
    refine ⟨hbr x hx, (hb x hx ▸ hV' x hx : tsupport (b x) ⊆ V x \ ((↑S : Set (Euclidean d)) \ {x})).trans
      sdiff_subset, ?_⟩
    exact (hb x hx ▸ he' x hx : b x =ᶠ[𝓝 x] a).eq_of_nhds
  · exact ⟨ha.1.sub (ContDiffOn.sum fun x hx => (hbr x hx).1),
      ha.2.1.of_isClosed_subset (isClosed_tsupport _) hr, hr.trans ha.2.2⟩
  · intro x hx
    have he : ∀ᶠ y in 𝓝 x, ∀ z ∈ S.erase x, b z y = 0 := by
      apply (eventually_all_finset _).mpr
      intro z hz
      have hz' := Finset.mem_of_mem_erase hz
      apply notMem_tsupport_iff_eventuallyEq.mp
      intro h
      have hxV := (hb z hz' ▸ hV' z hz' :
        tsupport (b z) ⊆ V z \ ((↑S : Set (Euclidean d)) \ {z})) h
      exact hxV.2 ⟨hx, by simpa [eq_comm] using Finset.ne_of_mem_erase hz⟩
    apply notMem_tsupport_iff_eventuallyEq.mpr
    filter_upwards [he, (hb x hx ▸ he' x hx : b x =ᶠ[𝓝 x] a)] with y hy hy'
    change a y - ∑ z ∈ S, b z y = 0
    rw [← Finset.sum_erase_add _ _ hx, Finset.sum_eq_zero hy, zero_add, hy', sub_self]

private theorem phaseWeight_integrableOn (hU : IsOpen U) (hφ : ContDiffOn ℝ ∞ φ U)
    (ha : SmoothCompactAmplitude U a) (L : ℝ) :
    IntegrableOn (fun x => phaseWeight φ L x * a x) U := by
  have hc : ContDiff ℝ ∞ (fun x => phaseWeight φ L x * a x) := by
    apply contDiff_of_tsupport
    intro x hx
    have hxU := ha.2.2 (tsupport_mul_subset_right hx)
    have hφ' := (hφ x hxU).contDiffAt (hU.mem_nhds hxU)
    have ha' := (ha.1 x hxU).contDiffAt (hU.mem_nhds hxU)
    have hφL : ContDiffAt ℝ ∞ (fun y => L * φ y) x := contDiffAt_const.mul hφ'
    have hcast := Complex.ofRealCLM.contDiff.contDiffAt.comp x hφL
    exact ((hcast.mul contDiffAt_const).cexp).mul ha'
  exact (hc.continuous.integrable_of_hasCompactSupport
    (ha.2.1.mono (support_mul_subset_right _ _))).integrableOn

private theorem oscillatoryIntegral_sub_sum (hU : IsOpen U) (hφ : ContDiffOn ℝ ∞ φ U)
    (ha : SmoothCompactAmplitude U a) (S : Finset (Euclidean d))
    (b : Euclidean d → Euclidean d → ℂ) (hb : ∀ x ∈ S, SmoothCompactAmplitude U (b x))
    (L : ℝ) :
    oscillatoryIntegral U φ (fun y => a y - ∑ x ∈ S, b x y) L 0 =
      oscillatoryIntegral U φ a L 0 - ∑ x ∈ S, oscillatoryIntegral U φ (b x) L 0 := by
  simp_rw [oscillatoryIntegral_zero]
  have hin (x : Euclidean d) (hx : x ∈ S) :=
    phaseWeight_integrableOn hU hφ (hb x hx) L
  simp_rw [mul_sub, Finset.mul_sum]
  rw [integral_sub (phaseWeight_integrableOn hU hφ ha L) (integrable_finsetSum S hin),
    integral_finsetSum S hin]

private theorem decay_exponent_comparison {N : ℕ} (hn : (d : ℝ) / 2 + 1 ≤ (N : ℝ)) :
    (fun L : ℝ => L ^ (-(N : ℝ))) =O[atTop] (fun L : ℝ => L ^ (-(d : ℝ) / 2 - 1)) := by
  apply Asymptotics.IsBigO.of_bound 1
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with L hL
  have hL' : 0 ≤ L := zero_le_one.trans hL
  simp only [Real.norm_of_nonneg (Real.rpow_nonneg hL' _), one_mul]
  exact Real.rpow_le_rpow_of_exponent_le hL (by linarith)

/-- The leading stationary phase expansion for a smooth real phase and a compactly
supported smooth complex amplitude. -/
theorem stationary_phase : Specs.FourierAN06.Oscillatory.stationaryPhaseType := by
  classical
  intro d U a φ hU ha hφ hnd
  have hS := stationarySet_finite hU hφ ha hnd
  refine ⟨hS, ?_, fun hempty N hN => nonstationary_decay hU hφ ha hempty N hN⟩
  let S := hS.toFinset
  have hcharts (x : Euclidean d) (hx : x ∈ S) :
      ∃ (ε : Fin d → ℝ) (_ : StationaryChart U φ x ε),
        (∀ i, ε i = -1 ∨ ε i = 1) ∧ (∑ i, ε i) = stationarySignature φ x := by
    have hx' : x ∈ stationarySet φ a := hS.mem_toFinset.mp hx
    obtain ⟨ε, hε, hs, ⟨c⟩⟩ := exists_stationaryChart hU hφ (ha.2.2 hx'.1) hx'.2 (hnd x hx')
    exact ⟨ε, c, hε, hs⟩
  choose ε c hc using hcharts
  let V (x : Euclidean d) : Set (Euclidean d) := if hx : x ∈ S then (c x hx).coord.target else ∅
  have hV (x : Euclidean d) (hx : x ∈ S) : IsOpen (V x) ∧ x ∈ V x := by
    rw [show V x = (c x hx).coord.target from dite_eq_left hx]
    let chart := c x hx
    refine ⟨chart.coord.open_target, ?_⟩
    have hmem := chart.coord.map_source chart.source_zero
    rw [chart.center] at hmem
    exact hmem
  obtain ⟨b, hb, hr, hrsub, hrS⟩ := exists_localized_amplitudes ha S V hV
  let r : Euclidean d → ℂ := fun y => a y - ∑ x ∈ S, b x y
  have hEmpty : stationarySet φ r = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact hrS x (hS.mem_toFinset.mpr ⟨hrsub hx.1, hx.2⟩) hx.1
  obtain ⟨N, hN⟩ := exists_nat_gt ((d : ℝ) / 2 + 1)
  have hN' : 1 ≤ N := by
    have : (1 : ℝ) ≤ (N : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) d]
    exact_mod_cast this
  have hRest := (nonstationary_decay hU hφ hr hEmpty N hN').trans
    (decay_exponent_comparison hN.le)
  let main (L : ℝ) : ℂ := ↑((2 * Real.pi / L) ^ ((d : ℝ) / 2) : ℝ)
  have hlocal (x : Euclidean d) (hx : x ∈ S) :
      (fun L : ℝ => oscillatoryIntegral U φ (b x) L 0 - main L * stationaryContribution φ a x L)
        =O[atTop] (fun L : ℝ => L ^ (-(d : ℝ) / 2 - 1)) := by
    have hx' := hS.mem_toFinset.mp hx
    have hsub : tsupport (b x) ⊆ (c x hx).coord.target := by
      simpa only [V, dite_eq_left hx] using (hb x hx).2.1
    have h := local_stationary_expansion hU hφ (hb x hx).1 (hc x hx).1 (hc x hx).2 (c x hx) hx'.2 hsub
    exact h.congr_left fun L => by
      change _ - main L * stationaryContribution φ (b x) x L =
        _ - main L * stationaryContribution φ a x L
      simp [stationaryContribution, (hb x hx).2.2]
  have hsum := Asymptotics.IsBigO.sum hlocal
  apply (hRest.add hsum).congr_left
  intro L
  simp only [Finset.sum_apply]
  change oscillatoryIntegral U φ r L 0 +
    (∑ x ∈ S, (oscillatoryIntegral U φ (b x) L 0 - main L * stationaryContribution φ a x L)) =
      oscillatoryIntegral U φ a L 0 - main L * ∑ x ∈ S, stationaryContribution φ a x L
  rw [oscillatoryIntegral_sub_sum hU hφ ha S b (fun x hx => (hb x hx).1),
    Finset.sum_sub_distrib, ← Finset.mul_sum]
  abel

end

end FourierAN06.Oscillatory
