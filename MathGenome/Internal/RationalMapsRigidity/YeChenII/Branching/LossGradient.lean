import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Branching.LossGradient
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Harmonic
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Metric
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Batteries.Tactic.OpenPrivate

noncomputable section

open Set Filter Metric Function InnerProductSpace
open scoped Topology ContDiff BigOperators Laplacian
open D12Complex (SphereCoordinate sphereCoordinate coordinateLaplacian HasNormalizedLogPole HarmonicOn)
open D12Complex.HarmonicFoundation (harmonicOn_iff_harmonicOnNhd coordinateLaplacian_eq_laplacian)
open private spherePoleInChart from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Harmonic

namespace YeChenII

open LossGradientSpec

abbrev weightedGreen := LossGradientSpec.weightedGreen

private theorem greenPositive {U : Set S} {a : S}
    (hU : IsConnected U) (ha : HasSphereGreen U a) :
    IsSpherePositiveGreen U a (sphereGreen U a) := by
  have hh := (sphereGreen_isLeast ha).1
  rwa [hU.2.connectedComponentIn ha.2.1] at hh

private theorem greenHarmonicAt {U : Set S} {a : S}
    (hU : IsConnected U) (ha : HasSphereGreen U a) {c : SphereCoordinate} {z : ℂ}
    (hz : z ∈ sphereChartRegion c (U \ {a})) :
    HarmonicAt (sphereGreen U a ∘ (sphereCoordinate c).symm) z := by
  have h := (greenPositive hU ha).2.2.1.2 c
  exact (harmonicOn_iff_harmonicOnNhd _ _ h.1).mp h z hz

private theorem harmonicAt_sum {ι : Type*} (P : Finset ι) {f : ι → ℂ → ℝ} {z : ℂ}
    (h : ∀ i ∈ P, HarmonicAt (f i) z) :
    HarmonicAt (fun w => ∑ i ∈ P, f i w) z := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | @insert i P hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

private theorem weightedGreen_harmonicAt {U : Set S} {P : Finset S} {n : S → ℕ}
    (hU : IsConnected U) (hP : ∀ a ∈ P, HasSphereGreen U a)
    {c : SphereCoordinate} {z : ℂ} (hz : z ∈ sphereChartRegion c (U \ (P : Set S))) :
    HarmonicAt (weightedGreen U P n ∘ (sphereCoordinate c).symm) z := by
  apply harmonicAt_sum P
  intro a ha
  exact (greenHarmonicAt hU (hP a ha) ⟨hz.1, hz.2.1,
    fun he => hz.2.2 ((Set.mem_singleton_iff.mp he).symm ▸ (Finset.mem_coe.mpr ha))⟩).const_smul

private theorem weightedGreen_pole {U : Set S} {P : Finset S} {n : S → ℕ}
    (hU : IsConnected U) (hP : ∀ a ∈ P, HasSphereGreen U a)
    {a : S} (ha : a ∈ P) {c : SphereCoordinate} (hc : a ∈ (sphereCoordinate c).source) :
    let z := sphereCoordinate c a
    let B := weightedGreen U P n ∘ (sphereCoordinate c).symm
    ∃ H : ℂ → ℝ, HarmonicAt H z ∧
      H =ᶠ[𝓝[≠] z] fun w => B w + (n a : ℝ) * Real.log ‖w - z‖ := by
  classical
  let z := sphereCoordinate c a
  let e := (sphereCoordinate c).symm
  have hea : e z = a := (sphereCoordinate c).left_inv hc
  have hzt : z ∈ (sphereCoordinate c).target := (sphereCoordinate c).map_source hc
  obtain ⟨r, hr, _, G, hG, hEq⟩ :=
    spherePoleInChart (hP a ha).1 (hP a ha).2.1 (greenPositive hU (hP a ha)).2.2.2.1 hc
  have hGat := (harmonicOn_iff_harmonicOnNhd _ _ hG.1).mp hG z (mem_ball_self hr)
  let other : ℂ → ℝ := fun w => ∑ b ∈ P.erase a, (n b : ℝ) * sphereGreen U b (e w)
  have hother : HarmonicAt other z := by
    apply harmonicAt_sum
    intro b hb
    have hmem := Finset.mem_erase.mp hb
    exact (greenHarmonicAt hU (hP b hmem.2) (c := c)
      ⟨hzt, by rw [Set.mem_preimage, hea]; exact ⟨(hP a ha).2.1, Ne.symm hmem.1⟩⟩).const_smul
  refine ⟨fun w => (n a : ℝ) * G w + other w, hGat.const_smul.add hother, ?_⟩
  have hball : ∀ᶠ w in 𝓝[≠] z, w ∈ ball z r :=
    nhdsWithin_le_nhds (ball_mem_nhds z hr)
  filter_upwards [hball, self_mem_nhdsWithin (s := ({z} : Set ℂ)ᶜ)] with w hw hwz
  change (n a : ℝ) * G w + other w =
    (∑ b ∈ P, (n b : ℝ) * sphereGreen U b (e w)) + (n a : ℝ) * Real.log ‖w - z‖
  have heq := hEq ⟨hw, hwz⟩
  change G w = sphereGreen U a (e w) + Real.log ‖w - z‖ at heq
  rw [heq, ← Finset.sum_erase_add _ _ ha]
  unfold other
  ring

private theorem logCosh_regular_value (b t : ℝ) (ht : 0 < t) (m : ℕ) :
    let H := b + (m : ℝ) * Real.log t
    Real.log ((Real.exp H + Real.exp (-H) * (t ^ 2) ^ m) / 2) =
      Real.log (Real.cosh b) + (m : ℝ) * Real.log t := by
  dsimp
  have hpow : Real.exp ((m : ℝ) * Real.log t) = t ^ m := by
    rw [Real.exp_nat_mul, Real.exp_log ht]
  have hpos := Real.cosh_pos b
  have hmul : (Real.exp (b + (m : ℝ) * Real.log t) +
      Real.exp (-(b + (m : ℝ) * Real.log t)) * (t ^ 2) ^ m) / 2 =
        Real.cosh b * Real.exp ((m : ℝ) * Real.log t) := by
    rw [Real.cosh_eq, Real.exp_add, neg_add, Real.exp_add, Real.exp_neg ((m : ℝ) * Real.log t),
      hpow, pow_right_comm]
    have ht' : t ^ m ≠ 0 := pow_ne_zero _ ht.ne'
    field_simp
  rw [hmul, Real.log_mul hpos.ne' (Real.exp_pos _).ne', Real.log_exp]

theorem weightedGreen_logCosh_regular : weightedGreen_logCosh_regular_type := by
  intro U P n hU hP a ha c hc
  dsimp only
  let z := sphereCoordinate c a
  obtain ⟨H, hH, he⟩ := weightedGreen_pole hU (fun a ha => (hP a ha).2) ha hc (n := n)
  let v : ℂ → ℝ := fun w => ‖w - z‖ ^ 2
  let Q : ℂ → ℝ := fun w => (Real.exp (H w) + Real.exp (-H w) * v w ^ n a) / 2
  have hd : ContDiffAt ℝ ∞ H z := (HarmonicAt.analyticAt hH).contDiffAt
  have hv : ContDiffAt ℝ ∞ v z :=
    (contDiffAt_id.sub contDiffAt_const).norm_sq ℝ
  have hQ : ContDiffAt ℝ ∞ Q z :=
    (hd.exp.add (hd.neg.exp.mul (hv.pow _))).div_const _
  have hQpos : 0 < Q z := by
    dsimp [Q, v]
    positivity
  refine ⟨Real.log ∘ Q, hQ.log hQpos.ne', ?_⟩
  filter_upwards [he, self_mem_nhdsWithin (s := ({z} : Set ℂ)ᶜ)] with w hw hwz
  have hne : w ≠ z := hwz
  change Real.log (Q w) = _
  unfold Q v
  rw [hw]
  exact logCosh_regular_value _ _ (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) _

private theorem logCosh_derivative (t : ℝ) :
    HasDerivAt (fun s => Real.log (Real.cosh s)) (Real.sinh t / Real.cosh t) t :=
  (Real.hasDerivAt_cosh t).log (Real.cosh_pos t).ne'

private theorem logCosh_second (t : ℝ) :
    HasDerivAt (fun s => Real.sinh s / Real.cosh s) (1 / Real.cosh t ^ 2) t := by
  convert (Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t) (Real.cosh_pos t).ne' using 1
  rw [← pow_two (Real.sinh t), ← pow_two (Real.cosh t), Real.cosh_sq_sub_sinh_sq]

private theorem laplacian_logCosh_of_harmonic {u : ℂ → ℝ} {z : ℂ}
    (hu : HarmonicAt u z) :
    coordinateLaplacian (fun w => Real.log (Real.cosh (u w))) z =
      ‖fderiv ℝ u z‖ ^ 2 / Real.cosh (u z) ^ 2 := by
  let L := fun w => Real.log (Real.cosh (u w))
  let d := fun w => Real.sinh (u w) / Real.cosh (u w)
  have hL : ContDiffAt ℝ 2 L z := hu.1.cosh.log (Real.cosh_pos _).ne'
  have hd : HasFDerivAt d ((1 / Real.cosh (u z) ^ 2) • fderiv ℝ u z) z :=
    (logCosh_second (u z)).comp_hasFDerivAt z
      (hu.1.differentiableAt (by norm_num)).hasFDerivAt
  have hdu : DifferentiableAt ℝ (fderiv ℝ u) z :=
    (hu.1.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have heq : fderiv ℝ L =ᶠ[𝓝 z] fun w => d w • fderiv ℝ u w := by
    filter_upwards [hu.1.eventually (by simp)] with w hw
    exact ((logCosh_derivative (u w)).comp_hasFDerivAt w
      (hw.differentiableAt (by norm_num)).hasFDerivAt).fderiv
  have hhess (v : ℂ) : fderiv ℝ (fderiv ℝ L) z v v =
      d z * fderiv ℝ (fderiv ℝ u) z v v +
        (1 / Real.cosh (u z) ^ 2) * (fderiv ℝ u z v) ^ 2 := by
    have hh := (hd.smul hdu.hasFDerivAt).fderiv
    rw [heq.fderiv_eq]
    change fderiv ℝ (d • fderiv ℝ u) z v v = _
    rw [hh]
    simp
    ring
  change coordinateLaplacian L z = _
  rw [coordinateLaplacian_eq_laplacian _ _ hL,
    D12Complex.HarmonicFoundation.laplacian_eq_hessian_trace, hhess, hhess]
  have hz0 : Δ u z = 0 := hu.2.eq_of_nhds
  rw [D12Complex.HarmonicFoundation.laplacian_eq_hessian_trace] at hz0
  have hn := Complex.orthonormalBasisOneI.norm_dual (fderiv ℝ u z)
  change ‖fderiv ℝ u z‖ ^ 2 = _ at hn
  rw [Fin.sum_univ_two] at hn
  have h0 : Complex.orthonormalBasisOneI 0 = 1 := by simp [Complex.orthonormalBasisOneI]
  have h1 : Complex.orthonormalBasisOneI 1 = Complex.I := by simp [Complex.orthonormalBasisOneI]
  rw [h0, h1] at hn
  rw [hn]
  linear_combination d z * hz0

private theorem exp_logCosh (t : ℝ) :
    1 - Real.exp (-2 * Real.log (Real.cosh t)) =
      Real.sinh t ^ 2 / Real.cosh t ^ 2 := by
  rw [show -2 * Real.log (Real.cosh t) = -(↑(2 : ℕ) * Real.log (Real.cosh t)) by push_cast; ring,
    Real.exp_neg, Real.exp_nat_mul, Real.exp_log (Real.cosh_pos _), Real.sinh_sq]
  field_simp

/-- Cancel each logarithmic singularity before taking a harmonic conjugate
on the ball. The logarithms of the polynomial factors restore the moduli. -/
private theorem finitePole_diskMap {r : ℝ} {P : Finset ℂ} {n : ℂ → ℕ} {u : ℂ → ℝ}
    (hu : ∀ w ∈ ball 0 r \ (P : Set ℂ), HarmonicAt u w)
    (hlog : ∀ a ∈ P, ∃ H : ℂ → ℝ, HarmonicAt H a ∧
      H =ᶠ[𝓝[≠] a] fun w => u w + (n a : ℝ) * Real.log ‖w - a‖) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (ball 0 r) ∧
      (∀ a ∈ P, 0 < n a → g a = 0) ∧
      ∀ w ∈ ball 0 r \ (P : Set ℂ), ‖g w‖ = Real.exp (-u w) := by
  classical
  choose H hH heH using hlog
  let term : ℂ → ℂ → ℝ := fun a w => (n a : ℝ) * Real.log ‖w - a‖
  let V : ℂ → ℝ := fun w =>
    if hw : w ∈ P then H w hw w + ∑ a ∈ P.erase w, term a w
    else u w + ∑ a ∈ P, term a w
  have hterm (Q : Finset ℂ) (w : ℂ) (hw : w ∉ Q) :
      HarmonicAt (fun z => ∑ a ∈ Q, term a z) w :=
    harmonicAt_sum Q fun a ha =>
      (D12Complex.HarmonicRemovable.harmonicAt_log_norm a w
        (fun e => hw (e.symm ▸ ha))).const_smul
  have hV : HarmonicOnNhd V (ball 0 r) := by
    intro w hw
    by_cases hp : w ∈ P
    · let J := fun z => H w hp z + ∑ a ∈ P.erase w, term a z
      have hJ : HarmonicAt J w := (hH w hp).add (hterm _ _ (Finset.notMem_erase _ _))
      apply (harmonicAt_congr_nhds (f₁ := J) (f₂ := V) ?_).mp hJ
      have hlocal : ∀ᶠ z in 𝓝 w, z ∉ P.erase w :=
        (P.erase w).finite_toSet.isClosed.isOpen_compl.mem_nhds (Finset.notMem_erase _ _)
      have hEq' := eventually_nhdsWithin_iff.mp (heH w hp)
      filter_upwards [hlocal, hEq'] with z hz hEq
      by_cases e : z = w
      · subst z
        simp [J, V, hp]
      · have hnp : z ∉ P := fun h => hz (Finset.mem_erase.mpr ⟨e, h⟩)
        have hh := hEq (show z ∈ ({w} : Set ℂ)ᶜ from e)
        change H w hp z = u z + term w z at hh
        simp only [J, V, dite_eq_right hnp, hh]
        rw [← Finset.sum_erase_add _ _ hp]
        ring
    · have hlocal : ∀ᶠ z in 𝓝 w, z ∉ P :=
        P.finite_toSet.isClosed.isOpen_compl.mem_nhds hp
      apply (harmonicAt_congr_nhds
        (f₁ := fun z => u z + ∑ a ∈ P, term a z) (f₂ := V) ?_).mp
          ((hu w ⟨hw, hp⟩).add (hterm _ _ hp))
      filter_upwards [hlocal] with z hz
      simp [V, hz]
  obtain ⟨F, hF, hRe⟩ := hV.exists_analyticOnNhd_ball_re_eq
  let g : ℂ → ℂ := fun w => Complex.exp (-F w) * ∏ a ∈ P, (w - a) ^ n a
  refine ⟨g, ?_, ?_, ?_⟩
  · intro w hw
    apply ((hF w hw).neg.cexp).mul
    exact P.analyticAt_fun_prod fun a _ => (analyticAt_id.sub analyticAt_const).pow _
  · intro a ha hn
    change Complex.exp (-F a) * ∏ b ∈ P, (a - b) ^ n b = 0
    rw [Finset.prod_eq_zero ha (by rw [sub_self, zero_pow hn.ne']), mul_zero]
  · intro w hw
    have hp : w ∉ P := hw.2
    have hprod : Real.exp (∑ a ∈ P, term a w) = ∏ a ∈ P, ‖w - a‖ ^ n a := by
      rw [Real.exp_sum]
      apply Finset.prod_congr rfl
      intro a ha
      have hne : w ≠ a := fun e => hp (e.symm ▸ ha)
      rw [show term a w = (n a : ℝ) * Real.log ‖w - a‖ from rfl,
        Real.exp_nat_mul, Real.exp_log (norm_pos_iff.mpr (sub_ne_zero.mpr hne))]
    have hre := hRe hw.1
    change (F w).re = V w at hre
    rw [show V w = u w + ∑ a ∈ P, term a w by simp [V, hp]] at hre
    simp only [g, norm_mul, Complex.norm_exp, Complex.neg_re, norm_prod, norm_pow, hre, ← hprod]
    rw [← Real.exp_add]
    congr 1
    ring

private theorem norm_sq_dual (L : ℂ →L[ℝ] ℝ) :
    ‖L‖ ^ 2 = (L 1) ^ 2 + (L Complex.I) ^ 2 := by
  simpa [Fin.sum_univ_two, Complex.coe_orthonormalBasisOneI] using
    Complex.orthonormalBasisOneI.norm_dual L

open private analytic_germ from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs

private theorem complex_fderiv_apply {F : ℂ → ℂ} {z : ℂ} (hF : DifferentiableAt ℂ F z)
    (v : ℂ) : fderiv ℝ F z v = deriv F z * v := by
  rw [hF.fderiv_restrictScalars (𝕜 := ℝ)]
  exact fderiv_eq_deriv_mul

private theorem norm_fderiv_re {F : ℂ → ℂ} {z : ℂ} (hF : DifferentiableAt ℂ F z) :
    ‖fderiv ℝ (fun w => (F w).re) z‖ = ‖deriv F z‖ := by
  have h := (Complex.reCLM.hasFDerivAt.comp z (hF.restrictScalars ℝ).hasFDerivAt).fderiv
  change fderiv ℝ (fun w => (F w).re) z = _ at h
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_dual, h]
  rw [← Complex.normSq_eq_norm_sq]
  simp [complex_fderiv_apply hF, Complex.normSq_apply, Complex.mul_re, pow_two]

private theorem norm_fderiv_comp_holomorphic {F : ℂ → ℂ} {u : ℂ → ℝ} {z : ℂ}
    (hF : DifferentiableAt ℂ F z) (hu : DifferentiableAt ℝ u (F z)) :
    ‖fderiv ℝ (u ∘ F) z‖ = ‖fderiv ℝ u (F z)‖ * ‖deriv F z‖ := by
  let L := fderiv ℝ u (F z)
  let D := deriv F z
  have htrace := D12Complex.HarmonicFoundation.bilinear_complex_trace (L.smulRight L) D
  simp only [ContinuousLinearMap.smulRight_apply, smul_apply,
    smul_eq_mul] at htrace
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [fderiv_comp z hu (hF.restrictScalars ℝ), norm_sq_dual, mul_pow, norm_sq_dual L]
  simp only [ContinuousLinearMap.comp_apply, complex_fderiv_apply hF, mul_one]
  change (L D) ^ 2 + (L (D * Complex.I)) ^ 2 = _ * ‖D‖ ^ 2
  simp only [pow_two]
  linear_combination htrace

private theorem norm_fderiv_of_exp_modulus {g : ℂ → ℂ} {u : ℂ → ℝ} {z : ℂ}
    (hg : DifferentiableAt ℂ g z) (heq : (fun w => ‖g w‖) =ᶠ[𝓝 z] (fun w => Real.exp (-u w))) :
    ‖fderiv ℝ u z‖ = ‖deriv g z‖ / ‖g z‖ := by
  have hz := heq.eq_of_nhds
  have hn : g z ≠ 0 := norm_ne_zero_iff.mp (hz ▸ (Real.exp_pos (-u z)).ne')
  let q := fun w => g w / g z
  have hqz : q z = 1 := div_self hn
  have hq : HasDerivAt q (deriv g z / g z) z := hg.hasDerivAt.div_const _
  let k := fun w => -(Complex.log (q w))
  have hk : HasDerivAt k (-(deriv g z / g z)) z := by
    have hlog := (Complex.hasDerivAt_log (show q z ∈ Complex.slitPlane by simp [hqz])).comp z hq
    have hneg : HasDerivAt (-(Complex.log ∘ q)) (-(deriv g z / g z)) z := by
      simpa [hqz] using hlog.neg
    exact hneg
  have hreal : (fun w => (k w).re - Real.log ‖g z‖) =ᶠ[𝓝 z] u := by
    filter_upwards [heq] with w hw
    have hnw : ‖g w‖ ≠ 0 := hw ▸ (Real.exp_pos _).ne'
    change -(Complex.log (g w / g z)).re - Real.log ‖g z‖ = u w
    rw [Complex.log_re, norm_div, Real.log_div hnw (norm_ne_zero_iff.mpr hn), hw, Real.log_exp]
    ring
  rw [← hreal.fderiv_eq]
  have hdiff : DifferentiableAt ℝ (fun w => (k w).re) z :=
    Complex.reCLM.differentiableAt.comp z (hk.differentiableAt.restrictScalars ℝ)
  have hs := (hdiff.hasFDerivAt.sub_const (Real.log ‖g z‖)).fderiv
  rw [hs, norm_fderiv_re hk.differentiableAt, hk.deriv, norm_neg, norm_div]

private theorem disk_gradient_on_radius {r : ℝ} {P : Finset ℂ} {n : ℂ → ℕ} {u : ℂ → ℝ}
    (hr : 0 < r) (h0 : 0 ∉ P)
    (hn : ∀ a ∈ P, 0 < n a)
    (hu : ∀ w ∈ ball 0 r \ (P : Set ℂ), HarmonicAt u w)
    (hpos : ∀ w ∈ ball 0 r \ (P : Set ℂ), 0 < u w)
    (hlog : ∀ a ∈ P, ∃ H : ℂ → ℝ, HarmonicAt H a ∧
      H =ᶠ[𝓝[≠] a] fun w => u w + (n a : ℝ) * Real.log ‖w - a‖) :
    r * ‖fderiv ℝ u 0‖ ≤ 2 * Real.sinh (u 0) := by
  obtain ⟨g, hg, hg0, hgmod⟩ := finitePole_diskMap hu hlog
  let d := fun w : ℂ => (r : ℂ) * w
  have hd (w : ℂ) : HasDerivAt d (r : ℂ) w := by
    simpa [d] using (hasDerivAt_id w).const_mul (r : ℂ)
  have hd0 : d 0 = 0 := mul_zero _
  have hmap : MapsTo d unitDisk (ball 0 r) := by
    intro w hw
    have hnorm : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    apply mem_ball_zero_iff.mpr
    simpa [d, norm_mul, Complex.norm_real, abs_of_pos hr] using
      (mul_lt_mul_of_pos_left hnorm hr)
  have hgmap : MapsTo g (ball 0 r) unitDisk := by
    intro w hw
    apply mem_ball_zero_iff.mpr
    by_cases hp : w ∈ P
    · rw [hg0 w hp (hn w hp), norm_zero]
      norm_num
    · rw [hgmod w ⟨hw, hp⟩]
      exact Real.exp_lt_one_iff.mpr (neg_neg_of_pos (hpos w ⟨hw, hp⟩))
  have h0D : (0 : ℂ) ∈ unitDisk := mem_ball_self zero_lt_one
  have h0r : (0 : ℂ) ∈ ball 0 r := mem_ball_self hr
  have hSP := (diskSchwarzPick (g ∘ d)
    ⟨isOpen_ball, fun w hw => (hg (d w) (hmap hw)).differentiableAt.comp w (hd w).differentiableAt⟩
    (hgmap.comp hmap) 0 h0D).2
  have hOuter : HasDerivAt g (deriv g 0) (d 0) := hd0.symm ▸ (hg 0 h0r).differentiableAt.hasDerivAt
  have hder' : deriv (g ∘ d) 0 = deriv g 0 * (r : ℂ) := (hOuter.comp 0 (hd 0)).deriv
  have hgap : 0 < 1 - ‖g 0‖ ^ 2 := by
    have hn0 : ‖g 0‖ < 1 := mem_ball_zero_iff.mp (hgmap h0r)
    nlinarith [sq_nonneg (‖g 0‖ - 1), mul_pos (sub_pos.mpr hn0) (show 0 < 1 + ‖g 0‖ by positivity)]
  change SchwarzSpec.diskDensity (g (d 0)) * ‖deriv (g ∘ d) 0‖ ≤ SchwarzSpec.diskDensity 0 at hSP
  rw [hd0, hder', norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le] at hSP
  simp [SchwarzSpec.diskDensity] at hSP
  have hSP' : r * ‖deriv g 0‖ ≤ 1 - ‖g 0‖ ^ 2 := by
    have hh : 2 * (‖deriv g 0‖ * r) / (1 - ‖g 0‖ ^ 2) ≤ 2 := by
      convert hSP using 1
      ring
    linarith [(div_le_iff₀ hgap).mp hh]
  have hnear : ∀ᶠ w in 𝓝 (0 : ℂ), w ∈ ball 0 r \ (P : Set ℂ) :=
    (isOpen_ball.sdiff P.finite_toSet.isClosed).mem_nhds ⟨h0r, h0⟩
  have hlocal : (fun w => ‖g w‖) =ᶠ[𝓝 (0 : ℂ)] (fun w => Real.exp (-u w)) :=
    hnear.mono hgmod
  rw [norm_fderiv_of_exp_modulus (hg 0 h0r).differentiableAt hlocal]
  have hne : 0 < ‖g 0‖ := (hlocal.eq_of_nhds : ‖g 0‖ = _).symm ▸ Real.exp_pos _
  rw [← mul_div_assoc]
  apply (div_le_iff₀ hne).mpr
  refine hSP'.trans_eq ?_
  rw [hlocal.eq_of_nhds, Real.sinh_eq, Real.exp_neg (u 0)]
  have he := (Real.exp_pos (u 0)).ne'
  field_simp

open GermSpec (Model chart coordinateMap Holomorphic)
open LiftSpec (HolomorphicCover)
open RadiusSpec (PointedDiskCover)
open private cover_norm_pos cover_mapsTo from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Radius
open private coordinate_open coordinate_exists from
  MathGenome.Internal.ComplexAnalysis.D12Complex.Ch07.SphereHolomorphic

private theorem harmonicAt_comp_analytic {u : ℂ → ℝ} {F : ℂ → ℂ} {z : ℂ}
    (hu : HarmonicAt u (F z)) (hF : AnalyticAt ℂ F z) :
    HarmonicAt (u ∘ F) z := by
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp (isOpen_setOfPred_harmonicAt u) (F z) hu
  have hv : HarmonicOnNhd u (ball (F z) r) := fun _ hw => hsub hw
  obtain ⟨G, hG, hEq⟩ := hv.exists_analyticOnNhd_ball_re_eq
  have hGa := (hG _ (mem_ball_self hr)).comp hF
  apply (harmonicAt_congr_nhds (f₁ := fun w => (G (F w)).re) ?_).mp hGa.harmonicAt_re
  have hn : ∀ᶠ w in 𝓝 z, F w ∈ ball (F z) r := hF.continuousAt (ball_mem_nhds _ hr)
  exact hn.mono fun _ hw => hEq hw

private theorem cover_chart_analytic {U : Set S} {p : ℂ → S}
    (hp : HolomorphicCover (E := .plane) (B := .sphere) unitDisk U p)
    {w : ℂ} (hw : w ∈ unitDisk) {c : SphereCoordinate}
    (hc : p w ∈ (sphereCoordinate c).source) :
    AnalyticAt ℂ (sphereCoordinate c ∘ p) w :=
  analytic_germ.mp (((Germs.holomorphic_iff _ _).mp hp.1).2 w hw |>.2 () c (mem_univ _) hc)

private theorem cover_chart_deriv {U : Set S} {p : ℂ → S}
    (hp : HolomorphicCover (E := .plane) (B := .sphere) unitDisk U p)
    {w : ℂ} (hw : w ∈ unitDisk) {c : SphereCoordinate}
    (hc : p w ∈ (sphereCoordinate c).source) :
    GermSpec.derivativeNorm (M := .plane) (N := .sphere) p w =
      ‖deriv (sphereCoordinate c ∘ p) w‖ * sphericalDensity (sphereCoordinate c (p w)) := by
  have h := Germs.derivative_norm_in_charts (M := .plane) (N := .sphere) () c hp.1 hw (mem_univ _) hc
  change _ = ‖deriv (sphereCoordinate c ∘ p) w‖ * sphericalDensity (sphereCoordinate c (p w)) / 1 at h
  rwa [div_one] at h

private theorem cover_lift_harmonic {U : Set S} {P : Finset S} {n : S → ℕ} {p : ℂ → S}
    (hU : IsConnected U) (hP : ∀ a ∈ P, HasSphereGreen U a)
    (hp : HolomorphicCover (E := .plane) (B := .sphere) unitDisk U p)
    {w : ℂ} (hw : w ∈ unitDisk) (hnp : p w ∉ P) :
    HarmonicAt (weightedGreen U P n ∘ p) w := by
  obtain ⟨c, hc⟩ := coordinate_exists (p w)
  let F := sphereCoordinate c ∘ p
  let B := weightedGreen U P n ∘ (sphereCoordinate c).symm
  have hF : AnalyticAt ℂ F w := cover_chart_analytic hp hw hc
  have hz : F w ∈ sphereChartRegion c (U \ (P : Set S)) := by
    refine ⟨(sphereCoordinate c).map_source hc, ?_⟩
    change (sphereCoordinate c).symm (sphereCoordinate c (p w)) ∈ U \ (P : Set S)
    rw [(sphereCoordinate c).left_inv hc]
    exact ⟨cover_mapsTo hp hw, hnp⟩
  have hB : HarmonicAt B (F w) := weightedGreen_harmonicAt hU hP hz
  apply (harmonicAt_congr_nhds (f₁ := B ∘ F) ?_).mp (harmonicAt_comp_analytic hB hF)
  have hcOn := (((Germs.holomorphic_iff _ _).mp hp.1).2 w hw).1
    ((coordinate_open c).mem_nhds hc)
  filter_upwards [hcOn] with y hy
  exact congrArg (weightedGreen U P n) ((sphereCoordinate c).left_inv hy)

private theorem cover_lift_pole {U : Set S} {P : Finset S} {n : S → ℕ} {p : ℂ → S}
    (hU : IsConnected U) (hP : ∀ a ∈ P, HasSphereGreen U a)
    (hp : HolomorphicCover (E := .plane) (B := .sphere) unitDisk U p)
    {a : ℂ} (ha : a ∈ unitDisk) (haP : p a ∈ P) :
    ∃ H : ℂ → ℝ, HarmonicAt H a ∧
      H =ᶠ[𝓝[≠] a] fun w => weightedGreen U P n (p w) + (n (p a) : ℝ) * Real.log ‖w - a‖ := by
  obtain ⟨c, hc⟩ := coordinate_exists (p a)
  let F := sphereCoordinate c ∘ p
  let B := weightedGreen U P n ∘ (sphereCoordinate c).symm
  have hF : AnalyticAt ℂ F a := cover_chart_analytic hp ha hc
  have hd : deriv F a ≠ 0 := by
    intro hd
    have hpos := cover_norm_pos hp ha
    rw [cover_chart_deriv hp ha hc, show deriv (⇑(sphereCoordinate c) ∘ p) a = 0 from hd,
      norm_zero, zero_mul] at hpos
    exact (lt_irrefl _ hpos)
  obtain ⟨q, hq, hqne, hfac⟩ :=
    ((hF.sub analyticAt_const).analyticOrderAt_eq_natCast).mp
      (hF.analyticOrderAt_sub_eq_one_of_deriv_ne_zero hd)
  have hfactor : ∀ᶠ w in 𝓝 a, F w - F a = (w - a) * q w := by
    filter_upwards [hfac] with w hw
    change F w - F a = (w - a) ^ (1 : ℕ) • q w at hw
    simpa only [pow_one, smul_eq_mul] using hw
  obtain ⟨H, hH, he⟩ := weightedGreen_pole hU hP haP hc (n := n)
  have hH' : HarmonicAt (H ∘ F) a := harmonicAt_comp_analytic hH hF
  have hlog := hq.harmonicAt_log_norm hqne
  refine ⟨fun w => H (F w) - (n (p a) : ℝ) * Real.log ‖q w‖,
    hH'.sub (hlog.const_smul), ?_⟩
  have hqnear : ∀ᶠ w in 𝓝 a, q w ≠ 0 := hq.continuousAt.eventually_ne hqne
  have hchart := (((Germs.holomorphic_iff _ _).mp hp.1).2 a ha).1
    ((coordinate_open c).mem_nhds hc)
  have he' := hF.continuousAt (eventually_nhdsWithin_iff.mp he)
  filter_upwards [nhdsWithin_le_nhds hqnear, nhdsWithin_le_nhds hfactor,
    nhdsWithin_le_nhds hchart, nhdsWithin_le_nhds he',
    self_mem_nhdsWithin (s := ({a} : Set ℂ)ᶜ)] with w hqw hfw hcw hHw hw
  have hwa : w ≠ a := hw
  have hne : F w ≠ F a := sub_ne_zero.mp (hfw.symm ▸ mul_ne_zero (sub_ne_zero.mpr hwa) hqw)
  have hEq := hHw hne
  change H (F w) = B (F w) + (n (p a) : ℝ) * Real.log ‖F w - F a‖ at hEq
  have hval : B (F w) = weightedGreen U P n (p w) :=
    congrArg (weightedGreen U P n) ((sphereCoordinate c).left_inv hcw)
  rw [hEq, hval, hfw, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hwa))
    (norm_ne_zero_iff.mpr hqw)]
  ring

/-- Over a smaller closed disk the poles have no accumulation point.
Local covering sheets isolate an individual point over each prescribed pole. -/
private theorem cover_finite_poles {U : Set S} {p : ℂ → S}
    (hp : HolomorphicCover (E := .plane) (B := .sphere) unitDisk U p)
    (P : Finset S) {r : ℝ} (hr : r < 1) :
    ((closedBall 0 r) ∩ p ⁻¹' (P : Set S)).Finite := by
  classical
  let T := closedBall (0 : ℂ) r ∩ p ⁻¹' (P : Set S)
  have hsub : closedBall (0 : ℂ) r ⊆ unitDisk := fun _ hw =>
    mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hw).trans_lt hr)
  have hcont : ContinuousOn p unitDisk := fun w hw =>
    (((Germs.holomorphic_iff _ _).mp hp.1).2 w hw).1.continuousWithinAt
  have hclosed : IsClosed T := (hcont.mono hsub).preimage_isClosed_of_isClosed
    isClosed_closedBall P.finite_toSet.isClosed
  apply (isCompact_closedBall (0 : ℂ) r |>.of_isClosed_subset hclosed inter_subset_left).finite
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro w hw
  obtain ⟨W, Z, v, hW, _, hwW, _, hWD, _, _, _, hv, _, _⟩ := hp.2.2.2 w (hsub hw.1)
  let X := W ∩ p ⁻¹' ((↑(P.erase (p w)) : Set S)ᶜ)
  refine ⟨X, (hcont.mono hWD).isOpen_inter_preimage hW
    (P.erase (p w)).finite_toSet.isClosed.isOpen_compl, ?_⟩
  have hwX : w ∈ X := ⟨hwW, Finset.notMem_erase _ _⟩
  change X ∩ T = {w}
  apply subset_antisymm _ (singleton_subset_iff.mpr (show w ∈ X ∩ T from ⟨hwX, hw⟩))
  intro y hy
  have hpy : p y = p w := by
    by_contra hne
    exact hy.1.2 (Finset.mem_erase.mpr ⟨hne, hy.2.2⟩)
  exact mem_singleton_iff.mpr (hv.injOn hy.1.1 hwW hpy)

private theorem weightedGreen_pos {U : Set S} {P : Finset S} {n : S → ℕ}
    (hU : IsConnected U) (hP : ∀ a ∈ P, 0 < n a ∧ HasSphereGreen U a)
    (hN : P.Nonempty) {x : S} (hx : x ∈ U \ (P : Set S)) :
    0 < weightedGreen U P n x := by
  apply Finset.sum_pos
  · intro a ha
    have hne : x ≠ a := fun e => hx.2 (e.symm ▸ Finset.mem_coe.mpr ha)
    exact mul_pos (by exact_mod_cast (hP a ha).1)
      ((greenPositive hU (hP a ha).2).2.2.2.2 x ⟨hx.1, hne⟩)
  · exact hN

private theorem lifted_gradient {U : Set S} {P : Finset S} {n : S → ℕ} {p : ℂ → S}
    (hU : IsConnected U) (hp : HolomorphicCover (E := .plane) (B := .sphere) unitDisk U p)
    (hP : ∀ a ∈ P, 0 < n a ∧ HasSphereGreen U a)
    (hn : P.Nonempty) (h0 : p 0 ∉ P) :
    ‖fderiv ℝ (weightedGreen U P n ∘ p) 0‖ ≤ 2 * Real.sinh (weightedGreen U P n (p 0)) := by
  let u := weightedGreen U P n ∘ p
  have hrad (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) :
      r * ‖fderiv ℝ u 0‖ ≤ 2 * Real.sinh (u 0) := by
    let T := cover_finite_poles hp P hr.2
    let Q := T.toFinset
    have hmem (w : ℂ) : w ∈ Q ↔ w ∈ closedBall (0 : ℂ) r ∧ p w ∈ P :=
      T.mem_toFinset
    have hzero : (0 : ℂ) ∉ Q := fun h => h0 ((hmem _).mp h).2
    have hball : ball (0 : ℂ) r ⊆ unitDisk := ball_subset_ball hr.2.le
    apply disk_gradient_on_radius (n := n ∘ p) hr.1 hzero
    · intro a ha
      exact (hP _ ((hmem a).mp ha).2).1
    · intro w hw
      exact cover_lift_harmonic hU (fun a ha => (hP a ha).2) hp (hball hw.1) fun h =>
        hw.2 ((hmem _).mpr ⟨ball_subset_closedBall hw.1, h⟩)
    · intro w hw
      exact weightedGreen_pos hU hP hn ⟨cover_mapsTo hp (hball hw.1),
        fun h => hw.2 ((hmem _).mpr ⟨ball_subset_closedBall hw.1, h⟩)⟩
    · intro a ha
      have h := (hmem a).mp ha
      exact cover_lift_pole hU (fun a ha => (hP a ha).2) hp
        (mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp h.1).trans_lt hr.2)) h.2
  have ht : Tendsto (fun r : ℝ => r * ‖fderiv ℝ u 0‖) (𝓝[<] (1 : ℝ))
      (𝓝 ((1 : ℝ) * ‖fderiv ℝ u 0‖)) :=
    ((continuous_id.mul continuous_const).continuousAt (x := (1 : ℝ))).tendsto.mono_left
      nhdsWithin_le_nhds
  have he : ∀ᶠ r in 𝓝[<] (1 : ℝ), r ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
  change ‖fderiv ℝ u 0‖ ≤ 2 * Real.sinh (u 0)
  simpa only [one_mul] using le_of_tendsto ht (he.mono hrad)

theorem weightedGreen_gradient : weightedGreen_gradient_type := by
  intro U P n hU hHyp hP c z hz
  dsimp only
  by_cases hN : P.Nonempty
  · let x := (sphereCoordinate c).symm z
    have hx : x ∈ U \ (P : Set S) := hz.2
    have hc : x ∈ (sphereCoordinate c).source := (sphereCoordinate c).map_target hz.1
    have hcz : sphereCoordinate c x = z := (sphereCoordinate c).right_inv hz.1
    obtain ⟨p, hp⟩ := hHyp.2 x hx.1
    have hp' : PointedDiskCover (M := .sphere) U x p := hp
    have hpc := hp'.2.1
    rw [hU.2.connectedComponentIn hx.1] at hpc
    have hpx : p 0 = x := hp'.2.2
    have h0D : (0 : ℂ) ∈ unitDisk := mem_ball_self zero_lt_one
    have hpn : p 0 ∉ P := hpx.symm ▸ hx.2
    have hLift := lifted_gradient hU hpc hP hN hpn
    let F := sphereCoordinate c ∘ p
    let B := weightedGreen U P n ∘ (sphereCoordinate c).symm
    have hF0 : F 0 = z := by change sphereCoordinate c (p 0) = z; rw [hpx, hcz]
    have hc' : p 0 ∈ (sphereCoordinate c).source := hpx.symm ▸ hc
    have hF := cover_chart_analytic hpc h0D hc'
    have hB : DifferentiableAt ℝ B (F 0) := hF0.symm ▸
      (weightedGreen_harmonicAt (n := n) hU (fun a ha => (hP a ha).2) hz).1.differentiableAt
        (by norm_num)
    have hAgree : B ∘ F =ᶠ[𝓝 0] weightedGreen U P n ∘ p := by
      have hnear : ∀ᶠ w in 𝓝 (0 : ℂ), p w ∈ (sphereCoordinate c).source :=
        (((Germs.holomorphic_iff _ _).mp hpc.1).2 0 h0D).1
          ((coordinate_open c).mem_nhds hc')
      exact hnear.mono fun _ hw => congrArg (weightedGreen U P n) ((sphereCoordinate c).left_inv hw)
    rw [← hAgree.fderiv_eq, norm_fderiv_comp_holomorphic
      (show DifferentiableAt ℂ F 0 from hF.differentiableAt) hB, hF0, hpx] at hLift
    have hDpos : 0 < ‖deriv F 0‖ := by
      have hpD := cover_norm_pos hpc h0D
      rw [cover_chart_deriv hpc h0D hc'] at hpD
      exact pos_of_mul_pos_left hpD (by unfold sphericalDensity DiskSpec.sphericalDensity; positivity)
    have hIso := coveringRadius_liftedDensity hp' 0 h0D
    rw [cover_chart_deriv hpc h0D hc', hpx, hcz] at hIso
    have hIso' : CoverdefsSpec.hyperbolicDensityIn c U z * ‖deriv F 0‖ = 2 := by
      simpa [CoverdefsSpec.hyperbolicDensityIn, x, F, mul_left_comm, mul_assoc, mul_comm] using hIso
    change ‖fderiv ℝ B z‖ ≤ _
    apply le_of_mul_le_mul_right _ hDpos
    rw [mul_assoc, mul_comm (Real.sinh _), ← mul_assoc, hIso']
    exact hLift
  · rw [Finset.not_nonempty_iff_eq_empty.mp hN]
    simp [LossGradientSpec.weightedGreen, Function.comp_def]

theorem weightedGreen_logCosh_laplacian : weightedGreen_logCosh_laplacian_type := by
  intro U P n hU hHyp hP c z hz
  dsimp only
  let B := weightedGreen U P n ∘ (sphereCoordinate c).symm
  have hB : HarmonicAt B z := weightedGreen_harmonicAt hU (fun a ha => (hP a ha).2) hz
  have hgrad := weightedGreen_gradient U P n hU hHyp hP c z hz
  change ‖fderiv ℝ B z‖ ≤ _ at hgrad
  change coordinateLaplacian (fun w => Real.log (Real.cosh (B w))) z ≤ _
  rw [laplacian_logCosh_of_harmonic hB, exp_logCosh]
  have hs : ‖fderiv ℝ B z‖ ^ 2 ≤ (CoverdefsSpec.hyperbolicDensityIn c U z * Real.sinh (B z)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hgrad _
  rw [mul_pow] at hs
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right hs (sq_nonneg _)

end YeChenII
