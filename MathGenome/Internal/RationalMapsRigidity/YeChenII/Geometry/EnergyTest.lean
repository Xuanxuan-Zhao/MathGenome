import MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.EnergyDefs
import MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.Mollify
import MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.Qcweak
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Geometry.EnergyTest
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
import Batteries.Tactic.OpenPrivate

open Filter Set MeasureTheory TopologicalSpace
open scoped ENNReal ContDiff Topology
open D12Complex (SphereCoordinate sphereCoordinate coordinateLaplacian)
open YeChenII.QcSpec (planePartial PlaneTest HasWeakPartial HasW12Derivatives)
open YeChenII.DiskSpec (planeArea)

/-!
# Continuous potentials with measure charge

The charge uses the coordinate Laplacian because the inverse square of the
conformal length density in the spherical Laplacian cancels the square of the
density in the area element. The same factors cancel in the Dirichlet pairing.
The plane proofs below use the two entire chart images and their respective
pushforwards of the restricted charge.
-/

noncomputable section

namespace YeChenII

local instance : planeArea.IsAddHaarMeasure :=
  inferInstanceAs (volume : Measure ℂ).IsAddHaarMeasure

open Mollify (kernel_properties commute_measure_laplacian smooth_measure_bound exists_cutoff)

open private test_product_integrable partial_smooth iterPartial_support iterPartial_smooth from
  MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.Mollify
open private finiteChartGradient from MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Geometry.EnergyDefs

private theorem weakPartial_add {U : Set ℂ} {e : ℂ} {f g a b : ℂ → ℝ}
    (hf : HasWeakPartial U e f a) (hg : HasWeakPartial U e g b) :
    HasWeakPartial U e (f + g) (a + b) := by
  refine ⟨hf.1, hf.2.1.add hg.2.1, hf.2.2.1.add hg.2.2.1, ?_⟩
  intro φ hφ
  have hdc := partial_smooth φ.contDiff e
  have hds := iterPartial_support (φ : ℂ → ℝ) [e]
  change tsupport (planePartial e (φ : ℂ → ℝ)) ⊆ tsupport (φ : ℂ → ℝ) at hds
  have h1 := test_product_integrable hf.1 hf.2.2.1 φ.contDiff.continuous φ.hasCompactSupport hφ
  have h2 := test_product_integrable hf.1 hg.2.2.1 φ.contDiff.continuous φ.hasCompactSupport hφ
  have h3 := test_product_integrable hf.1 hf.2.1 hdc.continuous
    (φ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) hds) (hds.trans hφ)
  have h4 := test_product_integrable hf.1 hg.2.1 hdc.continuous
    (φ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) hds) (hds.trans hφ)
  have hx := hf.2.2.2 φ hφ
  have hy := hg.2.2.2 φ hφ
  unfold QcSpec.planeTestPairing at hx hy ⊢
  simp only [Pi.add_apply, add_mul]
  rw [integral_add h1 h2, integral_add h3 h4, hx, hy, neg_add]

private theorem weakPartial_smul {U : Set ℂ} {e : ℂ} {f g : ℂ → ℝ}
    (a : ℝ) (hf : HasWeakPartial U e f g) :
    HasWeakPartial U e (a • f) (a • g) := by
  refine ⟨hf.1, hf.2.1.smul a, hf.2.2.1.smul a, ?_⟩
  intro φ hφ
  have h := hf.2.2.2 φ hφ
  unfold QcSpec.planeTestPairing at h ⊢
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]
  rw [h, mul_neg]

private theorem w12_add {U : Set ℂ} {f g fx fy gx gy : ℂ → ℝ}
    (hf : HasW12Derivatives U f fx fy) (hg : HasW12Derivatives U g gx gy) :
    HasW12Derivatives U (f + g) (fx + gx) (fy + gy) :=
  ⟨fun K hK hKU => (hf.1 K hK hKU).add (hg.1 K hK hKU),
    fun K hK hKU => (hf.2.1 K hK hKU).add (hg.2.1 K hK hKU),
    fun K hK hKU => (hf.2.2.1 K hK hKU).add (hg.2.2.1 K hK hKU),
    weakPartial_add hf.2.2.2.1 hg.2.2.2.1, weakPartial_add hf.2.2.2.2 hg.2.2.2.2⟩

private theorem w12_smul {U : Set ℂ} {f fx fy : ℂ → ℝ}
    (a : ℝ) (hf : HasW12Derivatives U f fx fy) :
    HasW12Derivatives U (a • f) (a • fx) (a • fy) :=
  ⟨fun K hK hKU => (hf.1 K hK hKU).const_smul a,
    fun K hK hKU => (hf.2.1 K hK hKU).const_smul a,
    fun K hK hKU => (hf.2.2.1 K hK hKU).const_smul a,
    weakPartial_smul a hf.2.2.2.1, weakPartial_smul a hf.2.2.2.2⟩

theorem finiteEnergy_add : EnergyTestSpec.finiteEnergy_add_type := by
  rintro u v ⟨hu, ux, uy, hgu, hux, huy⟩ ⟨hv, vx, vy, hgv, hvx, hvy⟩
  exact ⟨hu.add hv, ux + vx, uy + vy, fun c => w12_add (hgu c) (hgv c),
    hux.add hvx, huy.add hvy⟩

theorem finiteEnergy_smul : EnergyTestSpec.finiteEnergy_smul_type := by
  rintro a u ⟨hu, ux, uy, hgu, hux, huy⟩
  exact ⟨hu.const_smul a, a • ux, a • uy, fun c => w12_smul a (hgu c),
    hux.const_smul a, huy.const_smul a⟩

theorem dirichletPairing_comm : EnergyTestSpec.dirichletPairing_comm_type := by
  intro u v
  unfold EnergySpec.dirichletPairing EnergySpec.dirichletPairingFrom
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun z => by ring)

theorem dirichletPairing_add_left : EnergyTestSpec.dirichletPairing_add_left_type := by
  intro u v w hu hv hw
  obtain ⟨ux, uy, hgu, hux, huy⟩ := hu.2
  obtain ⟨vx, vy, hgv, hvx, hvy⟩ := hv.2
  obtain ⟨wx, wy, hgw, hwx, hwy⟩ := hw.2
  have hsum : SphereWeakGradient (u + v) (ux + vx) (uy + vy) :=
    fun c => w12_add (hgu c) (hgv c)
  rw [dirichletPairing_eq_of_gradients (finiteEnergy_add hu hv) hw hsum hgw,
    dirichletPairing_eq_of_gradients hu hw hgu hgw,
    dirichletPairing_eq_of_gradients hv hw hgv hgw]
  unfold EnergySpec.dirichletPairingFrom
  have h1 := (hux.integrable_mul hwx).add (huy.integrable_mul hwy)
  have h2 := (hvx.integrable_mul hwx).add (hvy.integrable_mul hwy)
  rw [← add_div]
  have hadd := integral_add h1 h2
  simp only [Pi.add_apply, Pi.mul_apply] at hadd
  rw [← hadd]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun z => by simp only [Pi.add_apply]; ring)

theorem dirichletPairing_smul_left : EnergyTestSpec.dirichletPairing_smul_left_type := by
  intro a u v hu hv
  obtain ⟨ux, uy, hgu, hux, huy⟩ := hu.2
  obtain ⟨vx, vy, hgv, hvx, hvy⟩ := hv.2
  have hsmul : SphereWeakGradient (a • u) (a • ux) (a • uy) :=
    fun c => w12_smul a (hgu c)
  rw [dirichletPairing_eq_of_gradients (finiteEnergy_smul a hu) hv hsmul hgv,
    dirichletPairing_eq_of_gradients hu hv hgu hgv]
  unfold EnergySpec.dirichletPairingFrom
  rw [← mul_div_assoc, ← integral_const_mul]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun z => by
    simp only [Pi.smul_apply, smul_eq_mul]
    ring)

private theorem dirichletPairing_self_nonneg (u : S → ℝ) :
    0 ≤ EnergySpec.dirichletPairing u u := by
  unfold EnergySpec.dirichletPairing EnergySpec.dirichletPairingFrom
  exact div_nonneg (integral_nonneg fun z => add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
    (by positivity)

theorem dirichletPairing_sq_le : EnergyTestSpec.dirichletPairing_sq_le_type := by
  intro u v hu hv
  let A := dirichletPairing u u
  let B := dirichletPairing u v
  let C := dirichletPairing v v
  have hquad (t : ℝ) : 0 ≤ A + 2 * t * B + t ^ 2 * C := by
    have ht := finiteEnergy_smul t hv
    have h : 0 ≤ EnergySpec.dirichletPairing (u + t • v) (u + t • v) :=
      dirichletPairing_self_nonneg (u + t • v)
    rw [dirichletPairing_add_left hu ht (finiteEnergy_add hu ht),
      dirichletPairing_comm u (u + t • v), dirichletPairing_comm (t • v) (u + t • v),
      dirichletPairing_add_left hu ht hu, dirichletPairing_add_left hu ht ht,
      dirichletPairing_smul_left t hv hu,
      dirichletPairing_comm u (t • v), dirichletPairing_smul_left t hv hu,
      dirichletPairing_smul_left t hv ht,
      dirichletPairing_comm v (t • v), dirichletPairing_smul_left t hv hv,
      dirichletPairing_comm v u] at h
    dsimp [A, B, C]
    nlinarith only [h]
  change B ^ 2 ≤ A * C
  have hC : 0 ≤ C := dirichletPairing_self_nonneg v
  by_cases hz : C = 0
  · have hB : B = 0 := by
      by_contra hb
      have ht := hquad (-(A + 1) / (2 * B))
      rw [hz, mul_zero, add_zero] at ht
      have he : 2 * (-(A + 1) / (2 * B)) * B = -(A + 1) := by
        field_simp
      linarith
    simp [hz, hB]
  · have ht := mul_nonneg (hquad (-B / C)) (lt_of_le_of_ne hC (Ne.symm hz)).le
    have he : (A + 2 * (-B / C) * B + (-B / C) ^ 2 * C) * C = A * C - B ^ 2 := by
      field_simp
      ring
    linarith


open private partialX_eq partialY_eq from
  MathGenome.Internal.ComplexAnalysis.D12Complex.Ch01.RealComplexDifferential

private def planeLaplacian (f : ℂ → ℝ) : ℂ → ℝ :=
  MollifySpec.iterPartial [1, 1] f + MollifySpec.iterPartial [Complex.I, Complex.I] f

private theorem planeLaplacian_eq {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) :
    planeLaplacian f = coordinateLaplacian f := by
  have hx : D12Complex.partialX f = planePartial 1 f :=
    funext fun z => partialX_eq f z (hf.differentiable (by simp) z)
  have hy : D12Complex.partialY f = planePartial Complex.I f :=
    funext fun z => partialY_eq f z (hf.differentiable (by simp) z)
  funext z
  simp only [planeLaplacian, coordinateLaplacian, hx, hy, Pi.add_apply, MollifySpec.iterPartial]
  rw [partialX_eq _ _ ((partial_smooth hf 1).differentiable (by simp) z),
    partialY_eq _ _ ((partial_smooth hf Complex.I).differentiable (by simp) z)]
  rfl

private theorem plane_ibp {f g : ℂ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) (e : ℂ) :
    (∫ z, f z * planePartial e g z ∂planeArea) =
      -∫ z, planePartial e f z * g z ∂planeArea := by
  change (∫ z, f z * planePartial e g z) = -∫ z, planePartial e f z * g z
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
  · exact ((partial_smooth hf e).continuous.mul hg.continuous).integrable_of_hasCompactSupport
      hgc.mul_left
  · exact (hf.continuous.mul (partial_smooth hg e).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_left (hgc.of_isClosed_subset (isClosed_tsupport _)
        (tsupport_fderiv_apply_subset ℝ e)))
  · exact (hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport hgc.mul_left
  · exact fun x _ => hf.differentiable (by simp) x
  · exact fun x _ => hg.differentiable (by simp) x

private theorem weakPairing_laplacian {f dx dy φ : ℂ → ℝ}
    (hf : HasW12Derivatives univ f dx dy)
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    -(∫ z, f z * coordinateLaplacian φ z ∂planeArea) =
      ∫ z, dx z * planePartial 1 φ z + dy z * planePartial Complex.I φ z ∂planeArea := by
  let test (e : ℂ) : PlaneTest (⊤ : Opens ℂ) ℝ :=
    ⟨planePartial e φ, partial_smooth hφ e,
      hφc.of_isClosed_subset (isClosed_tsupport _) (tsupport_fderiv_apply_subset ℝ e), by simp⟩
  have hx := hf.2.2.2.1.2.2.2 (test 1) (subset_univ _)
  have hy := hf.2.2.2.2.2.2.2 (test Complex.I) (subset_univ _)
  have hint {a : ℂ → ℝ} (ha : LocallyIntegrableOn a univ planeArea) (l : List ℂ) :
      Integrable (fun z => a z * MollifySpec.iterPartial l φ z) planeArea := by
    simpa using test_product_integrable isOpen_univ ha (iterPartial_smooth hφ l).continuous
      (hφc.of_isClosed_subset (isClosed_tsupport _) (iterPartial_support φ l)) (subset_univ _)
  unfold QcSpec.planeTestPairing at hx hy
  simp only [Measure.restrict_univ] at hx hy
  rw [← planeLaplacian_eq hφ]
  unfold planeLaplacian
  simp_rw [Pi.add_apply, mul_add]
  have hadd := integral_add (hint hf.2.2.2.1.2.2.1 [1]) (hint hf.2.2.2.2.2.2.1 [Complex.I])
  simp only [MollifySpec.iterPartial] at hadd
  rw [integral_add (hint hf.2.2.2.1.2.1 [1, 1]) (hint hf.2.2.2.1.2.1 [Complex.I, Complex.I]), hadd]
  change (∫ z, dx z * planePartial 1 φ z ∂planeArea) =
    -(∫ z, f z * planePartial 1 (planePartial 1 φ) z ∂planeArea) at hx
  change (∫ z, dy z * planePartial Complex.I φ z ∂planeArea) =
    -(∫ z, f z * planePartial Complex.I (planePartial Complex.I φ) z ∂planeArea) at hy
  simp only [MollifySpec.iterPartial]
  rw [hx, hy]
  exact neg_add _ _


private theorem partial_mul {f g : ℂ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (e : ℂ) (z : ℂ) :
    planePartial e (f * g) z = planePartial e f z * g z + f z * planePartial e g z := by
  change fderiv ℝ (fun x => f x * g x) z e = _
  rw [fderiv_fun_mul (hf.differentiable (by simp) z) (hg.differentiable (by simp) z)]
  simp [planePartial, mul_comm, add_comm]

private theorem partial_comp_smul (f : ℂ → ℝ) (r : ℝ) (e : ℂ) :
    planePartial e (fun z => f (r • z)) = fun z => r * planePartial e f (r • z) := by
  funext z
  unfold planePartial
  rw [fderiv_comp_smul]
  rfl

private theorem laplacian_comp_smul {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (r : ℝ) :
    planeLaplacian (fun z => f (r • z)) = fun z => r ^ 2 * planeLaplacian f (r • z) := by
  have hd (e : ℂ) : Differentiable ℝ (fun z : ℂ => planePartial e f (r • z)) :=
    ((partial_smooth hf e).comp (contDiff_id.const_smul r)).differentiable (by simp)
  have hes (e : ℂ) :
      planePartial e (planePartial e (fun z => f (r • z))) =
        fun z => r ^ 2 * planePartial e (planePartial e f) (r • z) := by
    rw [partial_comp_smul f r e]
    funext z
    have h := congrFun (partial_comp_smul (planePartial e f) r e) z
    unfold planePartial at ⊢
    change fderiv ℝ (fun w => r • planePartial e f (r • w)) z e = _
    rw [fderiv_fun_const_smul (hd e z)]
    simp only [smul_apply, smul_eq_mul]
    rw [show fderiv ℝ (fun w => planePartial e f (r • w)) z e =
      r * fderiv ℝ (planePartial e f) (r • z) e from h]
    change r * (r * fderiv ℝ (planePartial e f) (r • z) e) =
      r ^ 2 * fderiv ℝ (planePartial e f) (r • z) e
    ring
  funext z
  simp only [planeLaplacian, MollifySpec.iterPartial, Pi.add_apply, hes]
  ring

private theorem laplacian_compact {f : ℂ → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (planeLaplacian f) := by
  have hx : HasCompactSupport (MollifySpec.iterPartial [1, 1] f) :=
    hf.of_isClosed_subset (isClosed_tsupport _) (iterPartial_support f [1, 1])
  have hy : HasCompactSupport (MollifySpec.iterPartial [Complex.I, Complex.I] f) :=
    hf.of_isClosed_subset (isClosed_tsupport _) (iterPartial_support f [Complex.I, Complex.I])
  exact hx.add hy

private theorem laplacian_smooth {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (planeLaplacian f) :=
  (iterPartial_smooth hf [1, 1]).add (iterPartial_smooth hf [Complex.I, Complex.I])

private theorem integral_norm_laplacian_comp_smul {f : ℂ → ℝ}
    (hf : ContDiff ℝ ∞ f) {r : ℝ} (hr : 0 < r) :
    (∫ z, ‖planeLaplacian (fun w => f (r • w)) z‖ ∂planeArea) =
      ∫ z, ‖planeLaplacian f z‖ ∂planeArea := by
  rw [laplacian_comp_smul hf]
  simp_rw [norm_mul, Real.norm_of_nonneg (sq_nonneg r), integral_const_mul]
  change r ^ 2 * (∫ z, (fun w => ‖planeLaplacian f w‖) (r • z)) =
    ∫ z, ‖planeLaplacian f z‖
  have h := Measure.integral_comp_smul_of_nonneg (volume : Measure ℂ)
    (fun w => ‖planeLaplacian f w‖) r (hR := hr.le)
  rw [Complex.finrank_real_complex] at h
  rw [h]
  simp only [smul_eq_mul]
  rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hr.ne'), one_mul]

private theorem smooth_energy_coordinate {w χ : ℂ → ℝ} (hw : ContDiff ℝ ∞ w)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (e : ℂ) :
    (∫ z, χ z * (planePartial e w z) ^ 2 ∂planeArea) =
      -(∫ z, (χ z * w z) * planePartial e (planePartial e w) z ∂planeArea) +
        (∫ z, w z ^ 2 * planePartial e (planePartial e χ) z ∂planeArea) / 2 := by
  let d := planePartial e w
  let k := planePartial e χ
  have hd : ContDiff ℝ ∞ d := partial_smooth hw e
  have hk : ContDiff ℝ ∞ k := partial_smooth hχ e
  have hkc : HasCompactSupport k :=
    hχc.of_isClosed_subset (isClosed_tsupport _) (tsupport_fderiv_apply_subset ℝ e)
  have h1 := plane_ibp hd (hχ.mul hw) hχc.mul_right e
  have h2 := plane_ibp (hw.mul hw) hk hkc e
  change (∫ z, d z * planePartial e (χ * w) z ∂planeArea) = _ at h1
  change _ = -(∫ z, planePartial e (w * w) z * k z ∂planeArea) at h2
  simp_rw [partial_mul hχ hw] at h1
  simp_rw [partial_mul hw hw] at h2
  have hA : Integrable (fun z => d z * (k z * w z)) planeArea :=
    (hd.continuous.mul (hk.continuous.mul hw.continuous)).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_left (hkc.mul_right (f' := w)))
  have hB : Integrable (fun z => d z * (χ z * d z)) planeArea :=
    (hd.continuous.mul (hχ.continuous.mul hd.continuous)).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_left (hχc.mul_right (f' := d)))
  change (∫ z, d z * (k z * w z + χ z * d z) ∂planeArea) = _ at h1
  simp_rw [mul_add] at h1
  rw [integral_add hA hB] at h1
  have hb : (∫ z, d z * (χ z * d z) ∂planeArea) =
      ∫ z, χ z * d z ^ 2 ∂planeArea :=
    integral_congr_ae (Eventually.of_forall fun z => by ring)
  have ha : (∫ z, (d z * w z + w z * d z) * k z ∂planeArea) =
      2 * ∫ z, d z * (k z * w z) ∂planeArea := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun z => by ring)
  change (∫ z, (w z * w z) * planePartial e k z ∂planeArea) =
    -(∫ z, (d z * w z + w z * d z) * k z ∂planeArea) at h2
  rw [ha] at h2
  simp only [← pow_two] at h2
  rw [hb] at h1
  have hright : (∫ z, planePartial e d z * (χ z * w z) ∂planeArea) =
      ∫ z, (χ z * w z) * planePartial e d z ∂planeArea :=
    integral_congr_ae (Eventually.of_forall fun z => by simp [mul_comm])
  rw [hright] at h1
  change (∫ z, χ z * d z ^ 2 ∂planeArea) = _
  linarith


open private coordinate_homeomorph coordinate_inv_continuous from MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.Mollify

private theorem chartRegion_univ (c : SphereCoordinate) :
    GreenSpec.sphereChartRegion c (univ : Set S) = univ := by
  cases c <;>
    simp [GreenSpec.sphereChartRegion, sphereCoordinate, D12Complex.finiteChart,
      D12Complex.infinityChart]

private theorem chart_measurable (c : SphereCoordinate) : Measurable (sphereCoordinate c) := by
  classical
  cases c
  · have hC := D12Complex.finiteChart_homeomorph.1.measurableSet
    change Measurable D12Complex.finiteCoordinate
    convert D12Complex.continuousOn_finiteCoordinate.measurable_piecewise
      (g := fun _ => (0 : ℂ)) continuousOn_const hC using 1
    funext p
    induction p using OnePoint.rec with
    | infty => simp [Set.piecewise, D12Complex.finiteCoordinate, D12Complex.finiteChart,
        D12Complex.sphereInfty]
    | coe z => simp [Set.piecewise, D12Complex.finiteChart, D12Complex.sphereInfty]
  · have hC := D12Complex.infinityChart_homeomorph.1.measurableSet
    change Measurable D12Complex.infinityCoordinate
    convert D12Complex.continuousOn_infinityCoordinate.measurable_piecewise
      (g := fun _ => (0 : ℂ)) continuousOn_const hC using 1
    funext p
    induction p using OnePoint.rec with
    | infty => simp [Set.piecewise, D12Complex.infinityChart, D12Complex.sphereFinite]
    | coe z =>
        by_cases hz : z = 0
        · subst z
          simp [Set.piecewise, D12Complex.infinityChart, D12Complex.infinityCoordinate, D12Complex.sphereFinite]
        · simp [Set.piecewise, D12Complex.infinityChart, D12Complex.sphereFinite, hz]

private def chartMeasure (c : SphereCoordinate) (ρ : Measure S) : Measure ℂ :=
  (ρ.restrict (sphereCoordinate c).source).map (sphereCoordinate c)

private instance (c : SphereCoordinate) (ρ : Measure S) [IsFiniteMeasure ρ] :
    IsFiniteMeasure (chartMeasure c ρ) := by
  unfold chartMeasure
  infer_instance

private theorem integral_chartMeasure (c : SphereCoordinate) (ρ : Measure S)
    {φ : ℂ → ℝ} (hφ : Continuous φ) :
    (∫ z, φ z ∂chartMeasure c ρ) = ∫ p, sphereChartTest c φ p ∂ρ := by
  unfold chartMeasure
  rw [integral_map (chart_measurable c).aemeasurable hφ.aestronglyMeasurable]
  exact (integral_indicator (coordinate_homeomorph c).1.measurableSet).symm

private theorem bounded_integrable {α : Type*} [MeasurableSpace α] {ρ : Measure α}
    [IsFiniteMeasure ρ] {f : α → ℝ} (hf : Measurable f) (hb : BddAbove (range (fun x => ‖f x‖))) :
    Integrable f ρ := by
  obtain ⟨C, hC⟩ := hb
  exact (integrable_const C).mono' hf.aestronglyMeasurable (Eventually.of_forall fun x =>
    hC (mem_range_self x))

private theorem signedIntegralOn_univ {ν : SignedMeasure ℂ} {φ : ℂ → ℝ}
    (hf : Continuous φ) (hb : BddAbove (range (fun z => ‖φ z‖))) :
    MollifySpec.signedIntegralOn univ ν φ = ∫ᵛ p, φ p ∂<•ν := by
  have hint (ρ : Measure ℂ) [IsFiniteMeasure ρ] : ρ.toSignedMeasure.Integrable φ := by
    change Integrable φ ρ.toSignedMeasure.variation
    rw [Measure.variation_toSignedMeasure]
    exact bounded_integrable hf.measurable hb
  conv_rhs => rw [← ν.toSignedMeasure_toJordanDecomposition]
  rw [JordanDecomposition.toSignedMeasure, VectorMeasure.integral_sub_vectorMeasure (hint _) (hint _)]
  simp [MollifySpec.signedIntegralOn]

private def planeCharge (c : SphereCoordinate) (ν : SignedMeasure S) : SignedMeasure ℂ :=
  (- (2 * Real.pi)) •
    ((chartMeasure c ν.toJordanDecomposition.posPart).toSignedMeasure -
      (chartMeasure c ν.toJordanDecomposition.negPart).toSignedMeasure)

private theorem chart_signedIntegral (c : SphereCoordinate) (ν : SignedMeasure S)
    {φ : ℂ → ℝ} (hf : Continuous φ) (hb : BddAbove (range (fun z => ‖φ z‖))) :
    MollifySpec.signedIntegralOn univ (planeCharge c ν) φ =
      (-(2 * Real.pi)) * (∫ᵛ p, sphereChartTest c φ p ∂<•ν) := by
  have hj (ρ : Measure ℂ) [IsFiniteMeasure ρ] : ρ.toSignedMeasure.Integrable (φ : ℂ → ℝ) := by
    change Integrable (φ : ℂ → ℝ) ρ.toSignedMeasure.variation
    rw [Measure.variation_toSignedMeasure]
    exact bounded_integrable hf.measurable hb
  have hk (ρ : Measure S) [IsFiniteMeasure ρ] :
      ρ.toSignedMeasure.Integrable (sphereChartTest c φ) := by
    change Integrable _ ρ.toSignedMeasure.variation
    rw [Measure.variation_toSignedMeasure]
    obtain ⟨C, hC⟩ := hb
    have hC0 := (norm_nonneg (φ 0)).trans (hC (mem_range_self 0))
    have hm : Measurable (sphereChartTest c φ) :=
      (hf.measurable.comp (chart_measurable c)).indicator
        (coordinate_homeomorph c).1.measurableSet
    refine (integrable_const C).mono' hm.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    change ‖(sphereCoordinate c).source.indicator ((φ : ℂ → ℝ) ∘ sphereCoordinate c) p‖ ≤ C
    by_cases hp : p ∈ (sphereCoordinate c).source
    · rw [indicator_of_mem hp]
      exact hC (mem_range_self _)
    · simpa [indicator_of_notMem hp] using hC0
  rw [signedIntegralOn_univ hf hb, planeCharge,
    VectorMeasure.integral_smul_vectorMeasure, VectorMeasure.integral_sub_vectorMeasure (hj _) (hj _)]
  simp only [VectorMeasure.integral_toSignedMeasure, smul_eq_mul]
  rw [integral_chartMeasure c _ hf, integral_chartMeasure c _ hf]
  have hν : (∫ᵛ p, sphereChartTest c φ p ∂<•ν) =
      (∫ p, sphereChartTest c φ p ∂ν.toJordanDecomposition.posPart) -
        ∫ p, sphereChartTest c φ p ∂ν.toJordanDecomposition.negPart := by
    conv_lhs => rw [← ν.toSignedMeasure_toJordanDecomposition]
    rw [JordanDecomposition.toSignedMeasure, VectorMeasure.integral_sub_vectorMeasure (hk _) (hk _)]
    simp
  rw [hν]

private theorem chart_charge {u : S → ℝ} {ν : SignedMeasure S}
    (hu : HasSphereCharge u ν) (c : SphereCoordinate) (φ : PlaneTest (⊤ : Opens ℂ) ℝ) :
    MollifySpec.signedIntegralOn univ (planeCharge c ν) φ =
      QcSpec.planeTestPairing univ (u ∘ (sphereCoordinate c).symm) (planeLaplacian φ) := by
  have hdist := (hu.2 c).2 φ φ.contDiff φ.hasCompactSupport
    (by rw [chartRegion_univ]; exact subset_univ _)
  rw [chartRegion_univ, Measure.restrict_univ] at hdist
  have hb := φ.contDiff.continuous.norm.bddAbove_range_of_hasCompactSupport
    (φ.hasCompactSupport.comp_left norm_zero)
  rw [chart_signedIntegral c ν φ.contDiff.continuous hb, ← hdist, planeLaplacian_eq φ.contDiff]
  unfold QcSpec.planeTestPairing
  rw [Measure.restrict_univ]
  field_simp [Real.pi_ne_zero]

-- Integrate the mixed derivative term by parts a second time. The resulting
-- cutoff error uses the L¹ norm of its Laplacian, which is invariant under dilation.
private theorem smooth_energy_cutoff {w χ : ℂ → ℝ} (hw : ContDiff ℝ ∞ w)
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    (∫ z, χ z * ((planePartial 1 w z)^2 + (planePartial Complex.I w z)^2) ∂planeArea) =
      -(∫ z, (χ z * w z) * planeLaplacian w z ∂planeArea) +
        (∫ z, w z ^ 2 * planeLaplacian χ z ∂planeArea) / 2 := by
  have hx := smooth_energy_coordinate hw hχ hc 1
  have hy := smooth_energy_coordinate hw hχ hc Complex.I
  have hA (e : ℂ) : Integrable (fun z => χ z * (planePartial e w z)^2) planeArea :=
    (hχ.continuous.mul ((partial_smooth hw e).continuous.pow 2)).integrable_of_hasCompactSupport
      hc.mul_right
  have hB (e : ℂ) : Integrable (fun z => (χ z * w z) * planePartial e (planePartial e w) z)
      planeArea :=
    ((hχ.continuous.mul hw.continuous).mul
      (partial_smooth (partial_smooth hw e) e).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_right (hc.mul_right (f' := w)))
  have hC (e : ℂ) : Integrable (fun z => w z ^ 2 * planePartial e (planePartial e χ) z)
      planeArea := by
    have hp : HasCompactSupport (planePartial e (planePartial e χ)) :=
      hc.of_isClosed_subset (isClosed_tsupport _) (iterPartial_support χ [e, e])
    have hh := (hw.continuous.pow 2).mul (partial_smooth (partial_smooth hχ e) e).continuous
    exact hh.integrable_of_hasCompactSupport hp.mul_left
  simp only [planeLaplacian, MollifySpec.iterPartial, Pi.add_apply]
  simp_rw [mul_add]
  rw [integral_add (hA _) (hA _), integral_add (hB _) (hB _), integral_add (hC _) (hC _), hx, hy]
  ring

private theorem smooth_energy_cutoff_le {w χ : ℂ → ℝ} (hw : ContDiff ℝ ∞ w)
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hχ01 : ∀ z, χ z ∈ Icc (0 : ℝ) 1) (B : ℝ)
    (hB : ∀ z, ‖w z‖ ≤ B) (hL : Integrable (planeLaplacian w) planeArea) :
    (∫ z, χ z * ((planePartial 1 w z)^2 + (planePartial Complex.I w z)^2) ∂planeArea) ≤
      B * (∫ z, ‖planeLaplacian w z‖ ∂planeArea) +
        B ^ 2 * (∫ z, ‖planeLaplacian χ z‖ ∂planeArea) / 2 := by
  have hB0 := (norm_nonneg (w 0)).trans (hB 0)
  have hfirst : ‖∫ z, (χ z * w z) * planeLaplacian w z ∂planeArea‖ ≤
      ∫ z, B * ‖planeLaplacian w z‖ ∂planeArea := by
    apply norm_integral_le_of_norm_le (hL.norm.const_mul B)
    filter_upwards with z
    simp only [norm_mul, Real.norm_of_nonneg (hχ01 z).1]
    gcongr
    exact (mul_le_of_le_one_left (norm_nonneg _) (hχ01 z).2).trans (hB z)
  have hsecond : ‖∫ z, w z ^ 2 * planeLaplacian χ z ∂planeArea‖ ≤
      ∫ z, B ^ 2 * ‖planeLaplacian χ z‖ ∂planeArea := by
    have hl := (laplacian_smooth hχ).continuous.integrable_of_hasCompactSupport
      (μ := planeArea) (laplacian_compact hc)
    apply norm_integral_le_of_norm_le (hl.norm.const_mul (B ^ 2))
    filter_upwards with z
    simp only [norm_mul, norm_pow]
    gcongr
    exact hB z
  rw [integral_const_mul] at hfirst hsecond
  rw [smooth_energy_cutoff hw hχ hc]
  rw [Real.norm_eq_abs, abs_le] at hfirst hsecond
  linarith [hfirst.1, hsecond.2]

private theorem integral_sq_partial_bound {w : ℂ → ℝ} (hw : ContDiff ℝ ∞ w)
    (B : ℝ) (hB : ∀ z, ‖w z‖ ≤ B) (hL : Integrable (planeLaplacian w) planeArea)
    {χ : ℂ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hχ01 : ∀ z, χ z ∈ Icc (0 : ℝ) 1)
    (hχone : EqOn χ 1 (Metric.closedBall 0 1))
    (e : ℂ) (he : e = 1 ∨ e = Complex.I) :
    MemLp (planePartial e w) 2 planeArea ∧
      (∫ z, (planePartial e w z)^2 ∂planeArea) ≤
        B * (∫ z, ‖planeLaplacian w z‖ ∂planeArea) +
          B ^ 2 * (∫ z, ‖planeLaplacian χ z‖ ∂planeArea) / 2 := by
  let C := B * (∫ z, ‖planeLaplacian w z‖ ∂planeArea) +
    B ^ 2 * (∫ z, ‖planeLaplacian χ z‖ ∂planeArea) / 2
  have hB0 := (norm_nonneg (w 0)).trans (hB 0)
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  let sq : ℂ → ℝ := fun z => (planePartial e w z)^2
  have hs : Continuous sq := (partial_smooth hw e).continuous.pow 2
  have hs0 : ∀ z, 0 ≤ sq z := fun z => sq_nonneg _
  have hball (n : ℕ) :
      (∫ z in Metric.closedBall (0 : ℂ) n, sq z ∂planeArea) ≤ C := by
    let r : ℝ := ((n : ℝ) + 1)⁻¹
    have hr : 0 < r := by dsimp [r]; positivity
    let ψ : ℂ → ℝ := fun z => χ (r • z)
    have hψ : ContDiff ℝ ∞ ψ := hχ.comp (contDiff_id.const_smul r)
    have hψc : HasCompactSupport ψ := hc.comp_smul hr.ne'
    have hψ1 : ∀ z ∈ Metric.closedBall (0 : ℂ) n, ψ z = 1 := by
      intro z hz
      apply hχone
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hr.le]
      rw [Metric.mem_closedBall, dist_zero_right] at hz
      calc
        r * ‖z‖ ≤ r * ((n : ℝ) + 1) := mul_le_mul_of_nonneg_left (by linarith) hr.le
        _ = 1 := inv_mul_cancel₀ (by positivity)
    let q : ℂ → ℝ := fun z =>
      ψ z * ((planePartial 1 w z)^2 + (planePartial Complex.I w z)^2)
    have hq : Integrable q planeArea :=
      (hψ.continuous.mul (((partial_smooth hw 1).continuous.pow 2).add
        ((partial_smooth hw Complex.I).continuous.pow 2))).integrable_of_hasCompactSupport hψc.mul_right
    have hle : (Metric.closedBall (0 : ℂ) n).indicator sq ≤ q := by
      intro z
      by_cases hz : z ∈ Metric.closedBall (0 : ℂ) n
      · rw [indicator_of_mem hz]
        dsimp [q]
        rw [hψ1 z hz, one_mul]
        rcases he with rfl | rfl
        · dsimp [sq]; exact le_add_of_nonneg_right (sq_nonneg _)
        · dsimp [sq]; exact le_add_of_nonneg_left (sq_nonneg _)
      · rw [indicator_of_notMem hz]
        exact mul_nonneg (hχ01 _).1 (add_nonneg (sq_nonneg _) (sq_nonneg _))
    rw [← integral_indicator Metric.isClosed_closedBall.measurableSet]
    refine (integral_mono_of_nonneg (Eventually.of_forall fun z => indicator_nonneg (fun z _ => hs0 z) z)
      hq (Eventually.of_forall hle)).trans ?_
    have hb := smooth_energy_cutoff_le hw hψ hψc (fun z => hχ01 (r • z)) B hB hL
    change (∫ z, q z ∂planeArea) ≤ _ at hb
    rw [integral_norm_laplacian_comp_smul hχ hr] at hb
    exact hb
  have hlin : (∫⁻ z, ENNReal.ofReal (sq z) ∂planeArea) ≤ ENNReal.ofReal C := by
    rw [← Measure.restrict_univ (μ := planeArea), ← Metric.iUnion_closedBall_nat (0 : ℂ)]
    rw [setLIntegral_iUnion_of_directed _
      (show Directed (· ⊆ ·) (fun n : ℕ => Metric.closedBall (0 : ℂ) n) from
        monotone_nat_of_le_succ (fun n => Metric.closedBall_subset_closedBall (by norm_num))
          |>.directed_le)]
    apply iSup_le
    intro n
    have hint : IntegrableOn sq (Metric.closedBall 0 n) planeArea :=
      hs.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hs0)]
    exact ENNReal.ofReal_le_ofReal (hball n)
  have hsint : Integrable sq planeArea := by
    refine ⟨hs.aestronglyMeasurable, ?_⟩
    have heq : (fun z => ‖sq z‖ₑ) = fun z => ENNReal.ofReal (sq z) := by
      funext z
      rw [Real.enorm_eq_ofReal (hs0 z)]
    rw [hasFiniteIntegral_def, heq]
    exact hlin.trans_lt ENNReal.ofReal_lt_top
  refine ⟨(memLp_two_iff_integrable_sq (partial_smooth hw e).continuous.aestronglyMeasurable).2 hsint, ?_⟩
  change (∫ z, sq z ∂planeArea) ≤ C
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hs0) hs.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin).trans_eq (ENNReal.toReal_ofReal hC)


open private smallRadii_neBot from MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.Qcweak
open private smooth_global smooth_eq_convolution kernel_support eventually_small from
  MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.Mollify

private theorem chart_tendsto_at_infinity (c : SphereCoordinate) :
    ∃ p : S, Tendsto (sphereCoordinate c).symm (cocompact ℂ) (𝓝 p) := by
  cases c
  · exact ⟨D12Complex.sphereInfty, OnePoint.tendsto_coe_infty.mono_left
      cocompact_le_coclosedCompact⟩
  · refine ⟨D12Complex.sphereFinite 0, ?_⟩
    have hv : Tendsto (fun z : ℂ => z⁻¹) (cocompact ℂ) (𝓝 0) := by
      rw [← Metric.cobounded_eq_cocompact]
      exact tendsto_inv₀_cobounded
    have h := D12Complex.continuous_sphereFinite.continuousAt.tendsto.comp hv
    refine h.congr' ?_
    have hlarge := (tendsto_norm_cocompact_atTop (E := ℂ)).eventually_gt_atTop (0 : ℝ)
    filter_upwards [hlarge] with z hz
    exact (D12Complex.infinityParametrization_ne_zero z (norm_pos_iff.mp hz)).symm

private theorem smooth_uniform {f : ℂ → ℝ} (hf : UniformContinuous f) :
    TendstoUniformly (fun r => MollifySpec.smooth r f) f MollifySpec.SmallRadii := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuous_iff.mp hf (ε / 2) (half_pos hε)
  filter_upwards [eventually_small hδ] with r hr z
  rw [dist_comm, smooth_eq_convolution]
  apply (dist_convolution_le (half_pos hε).le (kernel_support r)
    (kernel_properties r).2.1 (kernel_properties r).2.2.2.2
    hf.continuous.aestronglyMeasurable fun y hy => ?_).trans_lt (half_lt_self hε)
  exact (hd ((show dist y z < r.1 from hy).trans hr)).le

private theorem smooth_bound {f : ℂ → ℝ} (hf : Continuous f) {B : ℝ}
    (hB : ∀ z, ‖f z‖ ≤ B) (r : MollifySpec.radius) (z : ℂ) :
    ‖MollifySpec.smooth r f z‖ ≤ B := by
  rw [← dist_zero_right, smooth_eq_convolution]
  exact dist_convolution_le ((norm_nonneg _).trans (hB 0)) (kernel_support r)
    (kernel_properties r).2.1 (kernel_properties r).2.2.2.2
    hf.aestronglyMeasurable fun y _ => by simpa using hB y

private theorem planeLaplacian_sub {f g : ℂ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    planeLaplacian (f - g) = planeLaplacian f - planeLaplacian g := by
  have hs {f g : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (e : ℂ) :
      planePartial e (f - g) = planePartial e f - planePartial e g := by
    funext z
    unfold planePartial
    rw [fderiv_sub (hf.differentiable (by simp) z) (hg.differentiable (by simp) z)]
    rfl
  funext z
  simp only [planeLaplacian, MollifySpec.iterPartial, Pi.add_apply, hs hf hg,
    hs (partial_smooth hf _) (partial_smooth hg _), Pi.sub_apply]
  ring

private theorem l2_inner_toLp {f g : ℂ → ℝ}
    (hf : MemLp f 2 planeArea) (hg : MemLp g 2 planeArea) :
    inner ℝ (hf.toLp f) (hg.toLp g) = ∫ z, f z * g z ∂planeArea := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with z hx hy
  rw [hx, hy, RCLike.inner_apply]
  simp [mul_comm]

private theorem l2_norm_sq_toLp {f : ℂ → ℝ} (hf : MemLp f 2 planeArea) :
    ‖hf.toLp f‖ ^ 2 = ∫ z, (f z)^2 ∂planeArea := by
  rw [← real_inner_self_eq_norm_sq, l2_inner_toLp hf hf]
  simp only [pow_two]

private theorem tendsto_integral_mul_uniform {ι : Type*} {l : Filter ι} {f : ι → ℂ → ℝ}
    {g k : ℂ → ℝ} (hk : Integrable k planeArea)
    (hfk : ∀ i, Integrable (fun z => f i z * k z) planeArea)
    (hgk : Integrable (fun z => g z * k z) planeArea)
    (hf : TendstoUniformly f g l) :
    Tendsto (fun i => ∫ z, f i z * k z ∂planeArea) l (𝓝 (∫ z, g z * k z ∂planeArea)) := by
  let C := ∫ z, ‖k z‖ ∂planeArea
  have hC : 0 ≤ C := integral_nonneg fun _ => norm_nonneg _
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hC1 : 0 < C + 1 := by linarith
  filter_upwards [Metric.tendstoUniformly_iff.mp hf (ε / (C + 1)) (div_pos hε hC1)] with i hi
  rw [dist_eq_norm, ← integral_sub (hfk i) hgk]
  have hbound := norm_integral_le_of_norm_le (hk.norm.const_mul (ε / (C + 1)))
    (f := fun z => f i z * k z - g z * k z) (Eventually.of_forall fun z => by
      rw [← sub_mul, norm_mul]
      exact mul_le_mul_of_nonneg_right (by simpa [dist_comm, dist_eq_norm] using (hi z).le)
        (norm_nonneg _))
  rw [integral_const_mul] at hbound
  refine hbound.trans_lt ?_
  change ε / (C + 1) * C < ε
  rw [div_mul_eq_mul_div, div_lt_iff₀ hC1]
  linarith


-- The same estimate bounds each smooth gradient and makes differences Cauchy.
-- Uniform convergence identifies the L² limits as the weak partials.
private theorem plane_energy_of_charge {f : ℂ → ℝ} {ν : SignedMeasure ℂ}
    (hfu : UniformContinuous f) (hbounded : ∃ B : ℝ, ∀ z, ‖f z‖ ≤ B)
    (hcharge : ∀ φ : PlaneTest (⊤ : Opens ℂ) ℝ,
      MollifySpec.signedIntegralOn univ ν φ = QcSpec.planeTestPairing univ f (planeLaplacian φ)) :
    ∃ dx dy, HasW12Derivatives univ f dx dy ∧ MemLp dx 2 planeArea ∧ MemLp dy 2 planeArea := by
  obtain ⟨B, hB⟩ := hbounded
  have hf := hfu.continuous
  have hloc : LocallyIntegrable f planeArea := hf.locallyIntegrable
  let F := fun r : MollifySpec.radius => MollifySpec.smooth r f
  have hF (r : MollifySpec.radius) : ContDiff ℝ ∞ (F r) := smooth_global hloc r
  have hFb r : ∀ z, ‖F r z‖ ≤ B := smooth_bound hf hB r
  have hunif : TendstoUniformly F f MollifySpec.SmallRadii := smooth_uniform hfu
  have hDelta r : planeLaplacian (F r) = MollifySpec.smooth_measure univ r ν := by
    funext z
    have hz : z ∈ MollifySpec.interior (univ : Set ℂ) r :=
      ⟨r.1 + 1, by linarith, subset_univ _⟩
    have h := commute_measure_laplacian isOpen_univ (locallyIntegrableOn_univ.mpr hloc)
      (fun φ _ => hcharge φ) r z hz
    simpa only [planeLaplacian, Pi.add_apply, F, MollifySpec.localized, indicator_univ] using h
  let TV := (ν.totalVariation univ).toReal
  have hTV : 0 ≤ TV := ENNReal.toReal_nonneg
  have hL r : Integrable (planeLaplacian (F r)) planeArea ∧
      (∫ z, ‖planeLaplacian (F r) z‖ ∂planeArea) ≤ TV := by
    rw [hDelta]
    exact smooth_measure_bound univ r ν
  obtain ⟨χ, hχ, hc, _, hχ01, V, _, hV, hχV⟩ :=
    exists_cutoff (U := univ) (K := Metric.closedBall (0 : ℂ) 1)
      (isCompact_closedBall _ _) isOpen_univ (subset_univ _)
  have hχone := hχV.mono hV
  let Q := ∫ z, ‖planeLaplacian χ z‖ ∂planeArea
  have hQ : 0 ≤ Q := integral_nonneg fun _ => norm_nonneg _
  have weak (e : ℂ) (he : e = 1 ∨ e = Complex.I) :
      ∃ d, HasWeakPartial univ e f d ∧ MemLp d 2 planeArea := by
    have hmem r : MemLp (planePartial e (F r)) 2 planeArea :=
      (integral_sq_partial_bound (hF r) B (hFb r) (hL r).1 hχ hc hχ01 hχone e he).1
    let L := fun r => (hmem r).toLp (planePartial e (F r))
    let : MollifySpec.SmallRadii.NeBot := smallRadii_neBot
    have hC : Cauchy (Filter.map L MollifySpec.SmallRadii) := by
      rw [Metric.cauchy_iff]
      refine ⟨inferInstance, fun ε hε => ?_⟩
      let P := fun b : ℝ => b * (2 * TV) + b ^ 2 * Q / 2
      have hP : Continuous P := by dsimp [P]; fun_prop
      have hP0 : P 0 = 0 := by simp [P]
      have hnear := hP.continuousAt.tendsto.eventually_lt_const (show P 0 < ε ^ 2 by
        rw [hP0]; positivity)
      obtain ⟨δ, hδ, hnearδ⟩ := Metric.mem_nhds_iff.mp hnear
      let A : Set MollifySpec.radius := {r | ∀ z, dist (f z) (F r z) < δ / 4}
      have hA : A ∈ MollifySpec.SmallRadii :=
        Metric.tendstoUniformly_iff.mp hunif _ (by positivity)
      refine ⟨L '' A, ?_, ?_⟩
      · exact Filter.mem_map.mpr (mem_of_superset hA fun r hr => mem_image_of_mem L hr)
      · rintro _ ⟨r, hr, rfl⟩ _ ⟨s, hs, rfl⟩
        have hdiff z : ‖(F r - F s) z‖ ≤ δ / 2 := by
          have ht := dist_triangle (F r z) (f z) (F s z)
          rw [dist_comm (F r z) (f z)] at ht
          rw [Pi.sub_apply, ← dist_eq_norm]
          linarith [hr z, hs z]
        have hDL : Integrable (planeLaplacian (F r - F s)) planeArea := by
          rw [planeLaplacian_sub (hF r) (hF s)]
          exact (hL r).1.sub (hL s).1
        have hDLb : (∫ z, ‖planeLaplacian (F r - F s) z‖ ∂planeArea) ≤ 2 * TV := by
          rw [planeLaplacian_sub (hF r) (hF s)]
          have hle := integral_mono ((hL r).1.sub (hL s).1).norm
            ((hL r).1.norm.add (hL s).1.norm) (fun z => norm_sub_le _ _)
          simp only [Pi.add_apply] at hle
          rw [integral_add (hL r).1.norm (hL s).1.norm] at hle
          linarith [(hL r).2, (hL s).2]
        have hpd : planePartial e (F r - F s) = planePartial e (F r) - planePartial e (F s) := by
          funext z
          unfold planePartial
          rw [fderiv_sub ((hF r).differentiable (by simp) z) ((hF s).differentiable (by simp) z)]
          rfl
        have hb := (integral_sq_partial_bound ((hF r).sub (hF s)) (δ / 2) hdiff hDL
          hχ hc hχ01 hχone e he).2
        have hb' : (∫ z, (planePartial e (F r - F s) z)^2 ∂planeArea) ≤ P (δ / 2) :=
          hb.trans (by
            dsimp [P, Q]
            exact add_le_add (mul_le_mul_of_nonneg_left hDLb (div_nonneg hδ.le (by norm_num : (0 : ℝ) ≤ 2))) le_rfl)
        have hnorm : dist (L r) (L s) ^ 2 =
            ∫ z, (planePartial e (F r - F s) z)^2 ∂planeArea := by
          rw [dist_eq_norm, hpd]
          change ‖(hmem r).toLp _ - (hmem s).toLp _‖ ^ 2 = _
          rw [← MemLp.toLp_sub]
          exact l2_norm_sq_toLp ((hmem r).sub (hmem s))
        have hlt : P (δ / 2) < ε ^ 2 :=
          hnearδ (by simpa [Metric.mem_ball, Real.dist_eq, abs_of_nonneg hδ.le] using half_lt_self hδ)
        have hsq' := hnorm.trans_lt (hb'.trans_lt hlt)
        nlinarith [dist_nonneg (x := L r) (y := L s)]
    obtain ⟨d, hd⟩ := cauchy_map_iff_exists_tendsto.mp hC
    have hdm := Lp.memLp d
    refine ⟨d, ⟨isOpen_univ, locallyIntegrableOn_univ.mpr hloc,
      locallyIntegrableOn_univ.mpr (hdm.locallyIntegrable (by norm_num)), ?_⟩, hdm⟩
    intro φ _
    have hφm : MemLp (φ : ℂ → ℝ) 2 planeArea :=
      φ.contDiff.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport
    have hleft := hd.inner (𝕜 := ℝ) (tendsto_const_nhds (x := hφm.toLp (φ : ℂ → ℝ)))
    have hdl : hdm.toLp (d : ℂ → ℝ) = d := Lp.toLp_coeFn d hdm
    have hleft' : Tendsto (fun r => ∫ z, planePartial e (F r) z * φ z ∂planeArea)
        MollifySpec.SmallRadii (𝓝 (∫ z, d z * φ z ∂planeArea)) := by
      have hh := l2_inner_toLp hdm hφm
      rw [hdl] at hh
      rw [hh] at hleft
      simpa only [L, l2_inner_toLp] using hleft
    let k := planePartial e (φ : ℂ → ℝ)
    have hkc : HasCompactSupport k := φ.hasCompactSupport.of_isClosed_subset
      (isClosed_tsupport _) (tsupport_fderiv_apply_subset ℝ e)
    have hk := (partial_smooth φ.contDiff e).continuous
    have hright := (tendsto_integral_mul_uniform (hk.integrable_of_hasCompactSupport hkc)
      (fun r => ((hF r).continuous.mul hk).integrable_of_hasCompactSupport hkc.mul_left)
      ((hf.mul hk).integrable_of_hasCompactSupport hkc.mul_left) hunif).neg
    have hEq r := plane_ibp (hF r) φ.contDiff φ.hasCompactSupport e
    have hright' : Tendsto (fun r => ∫ z, planePartial e (F r) z * φ z ∂planeArea)
        MollifySpec.SmallRadii (𝓝 (-(∫ z, f z * k z ∂planeArea))) := by
      refine hright.congr ?_
      intro r
      linarith [hEq r]
    simpa [QcSpec.planeTestPairing, k] using tendsto_nhds_unique hleft' hright'
  obtain ⟨dx, hdx, hxm⟩ := weak 1 (Or.inl rfl)
  obtain ⟨dy, hdy, hym⟩ := weak Complex.I (Or.inr rfl)
  refine ⟨dx, dy, ⟨fun K hK _ => ?_, fun K _ _ => hxm.mono_measure Measure.restrict_le_self,
    fun K _ _ => hym.mono_measure Measure.restrict_le_self, hdx, hdy⟩, hxm, hym⟩
  let : IsFiniteMeasure (planeArea.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hK.measure_lt_top (μ := volume)⟩
  exact (memLp_top_of_bound hf.aestronglyMeasurable B
    (Eventually.of_forall hB)).mono_exponent le_top

theorem finiteEnergy_of_charge : EnergyTestSpec.finiteEnergy_of_charge_type := by
  intro u ν hu hν
  have hcharts (c : SphereCoordinate) :
      ∃ dx dy, HasW12Derivatives (GreenSpec.sphereChartRegion c (univ : Set S))
          (u ∘ (sphereCoordinate c).symm) dx dy ∧
        MemLp dx 2 planeArea ∧ MemLp dy 2 planeArea := by
    obtain ⟨p, hp⟩ := chart_tendsto_at_infinity c
    obtain ⟨B, hB⟩ := (isCompact_range hu.norm).bddAbove
    rw [chartRegion_univ]
    exact plane_energy_of_charge
      ((hu.comp (coordinate_inv_continuous c)).uniformContinuous_of_tendsto_cocompact
        (hu.continuousAt.tendsto.comp hp))
      ⟨B, fun z => hB (mem_range_self _)⟩ (chart_charge hν c)
  choose dx dy h using hcharts
  exact ⟨hu, dx, dy, fun c => (h c).1, (h .finite).2.1, (h .finite).2.2⟩


private theorem partial_comp_smul_norm_sq {χ : ℂ → ℝ} (e : ℂ) {r : ℝ} (hr : 0 < r) :
    (∫ z, (planePartial e (fun w => χ (r • w)) z)^2 ∂planeArea) =
      ∫ z, (planePartial e χ z)^2 ∂planeArea := by
  rw [partial_comp_smul]
  simp_rw [mul_pow, integral_const_mul]
  have h := Measure.integral_comp_smul_of_nonneg (volume : Measure ℂ)
    (fun w => (planePartial e χ w)^2) r (hR := hr.le)
  rw [Complex.finrank_real_complex] at h
  change r^2 * (∫ z, (fun w => (planePartial e χ w)^2) (r • z)) = _
  rw [h]
  simp only [smul_eq_mul]
  rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hr.ne'), one_mul]
  rfl

private theorem norm_toLp_cutoff_tail {d : ℂ → ℝ} (hd : MemLp d 2 planeArea) :
    Tendsto (fun n : ℕ => ‖((hd.indicator (Metric.isClosed_closedBall (x := (0 : ℂ))
      (ε := (n : ℝ))).measurableSet.compl.nullMeasurableSet).toLp
        ((Metric.closedBall (0 : ℂ) n)ᶜ.indicator d))‖) atTop (𝓝 0) := by
  let T : ℕ → Set ℂ := fun n => (Metric.closedBall (0 : ℂ) n)ᶜ
  have hm n : MeasurableSet (T n) := Metric.isClosed_closedBall.measurableSet.compl
  have ht (z : ℂ) : ∀ᶠ n in atTop, z ∉ T n := by
    obtain ⟨n, hn⟩ := exists_nat_ge ‖z‖
    filter_upwards [eventually_ge_atTop n] with m hm'
    have hz : ‖z‖ ≤ (m : ℝ) := hn.trans (Nat.cast_le.mpr hm')
    exact fun h => h (by simpa [Metric.mem_closedBall, dist_zero_right] using hz)
  have hlim : Tendsto (fun n : ℕ => ∫ z, ((T n).indicator d z) ^ 2 ∂planeArea) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence (μ := planeArea) (f := fun _ => (0 : ℝ))
      (fun z => (d z)^2)
      (fun n => ((hd.indicator (hm n).nullMeasurableSet).aestronglyMeasurable.aemeasurable.pow_const _).aestronglyMeasurable)
      hd.integrable_sq
      (fun n => Eventually.of_forall fun z => by
        by_cases hz : z ∈ T n <;> simp [hz, Real.norm_eq_abs, sq_nonneg])
      (Eventually.of_forall fun z => tendsto_const_nhds.congr' <|
        (ht z).mono fun n hn => by simp [hn])
  have h := (Real.continuous_sqrt.tendsto 0).comp hlim
  simp only [Real.sqrt_zero] at h
  refine h.congr ?_
  intro n
  change Real.sqrt (∫ z, ((T n).indicator d z) ^ 2 ∂planeArea) = _
  rw [← l2_norm_sq_toLp (hd.indicator (hm n).nullMeasurableSet), Real.sqrt_sq (norm_nonneg _)]

private theorem tendsto_cutoff_error {χ g d : ℂ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hχone : EqOn χ 1 (Metric.closedBall 0 1))
    (hg : Continuous g) (B : ℝ) (hB : ∀ z, ‖g z‖ ≤ B) (hd : MemLp d 2 planeArea) (e : ℂ) :
    Tendsto (fun n : ℕ => ∫ z, d z * (planePartial e
      (fun w : ℂ => χ (((n : ℝ) + 1)⁻¹ • w)) z * g z) ∂planeArea) atTop (𝓝 0) := by
  let r (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹
  let ψ (n : ℕ) (z : ℂ) : ℝ := χ (r n • z)
  have hr n : 0 < r n := by dsimp [r]; positivity
  have hp n : ContDiff ℝ ∞ (ψ n) := hχ.comp (contDiff_id.const_smul (r n))
  have hpc n : HasCompactSupport (ψ n) := hc.comp_smul (hr n).ne'
  have hdz (n : ℕ) (z : ℂ) (hz : z ∈ Metric.closedBall (0 : ℂ) (n : ℝ)) : planePartial e (ψ n) z = 0 := by
    have hz' : r n • z ∈ Metric.ball (0 : ℂ) 1 := by
      simp only [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (hr n).le]
      rw [Metric.mem_closedBall, dist_zero_right] at hz
      calc
        r n * ‖z‖ < r n * ((n : ℝ) + 1) := mul_lt_mul_of_pos_left (by linarith) (hr n)
        _ = 1 := inv_mul_cancel₀ (by positivity)
    have hm : (fun w : ℂ => r n • w) ⁻¹' Metric.ball (0 : ℂ) 1 ∈ 𝓝 z :=
      ((Metric.isOpen_ball.preimage (continuous_id.const_smul (r n))).mem_nhds hz')
    have he : ψ n =ᶠ[𝓝 z] fun _ => (1 : ℝ) :=
      Eventually.mono hm fun w hw => hχone (Metric.ball_subset_closedBall hw)
    unfold planePartial
    rw [he.fderiv_eq]
    simp
  let T (n : ℕ) := (Metric.closedBall (0 : ℂ) n)ᶜ
  let D n := (T n).indicator d
  let H n : ℂ → ℝ := fun z => planePartial e (ψ n) z * g z
  have hD n : MemLp (D n) 2 planeArea := hd.indicator (Metric.isClosed_closedBall (x := (0 : ℂ)) (ε := (n : ℝ))).measurableSet.compl.nullMeasurableSet
  have hH n : MemLp (H n) 2 planeArea := by
    have hk : HasCompactSupport (planePartial e (ψ n)) := (hpc n).of_isClosed_subset
      (isClosed_tsupport _) (tsupport_fderiv_apply_subset ℝ e)
    exact (((partial_smooth (hp n) e).continuous.mul hg).memLp_of_hasCompactSupport hk.mul_right)
  let C := B * Real.sqrt (∫ z, (planePartial e χ z)^2 ∂planeArea)
  have hB0 := (norm_nonneg (g 0)).trans (hB 0)
  have hC : 0 ≤ C := mul_nonneg hB0 (Real.sqrt_nonneg _)
  have hnorm n : ‖(hH n).toLp (H n)‖ ≤ C := by
    have hds : MemLp (planePartial e (ψ n)) 2 planeArea :=
      (partial_smooth (hp n) e).continuous.memLp_of_hasCompactSupport
        ((hpc n).of_isClosed_subset (isClosed_tsupport _) (tsupport_fderiv_apply_subset ℝ e))
    have hb := integral_mono (hH n).integrable_sq (hds.integrable_sq.const_mul (B^2))
      (fun z => show (H n z)^2 ≤ B^2 * (planePartial e (ψ n) z)^2 by
        dsimp [H]
        rw [mul_pow, mul_comm (B^2)]
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        simpa only [Real.norm_eq_abs, sq_abs] using (pow_le_pow_left₀ (abs_nonneg _) (hB z) 2))
    rw [integral_const_mul, partial_comp_smul_norm_sq e (hr n)] at hb
    rw [← l2_norm_sq_toLp (hH n)] at hb
    have hs : C ^ 2 = B ^ 2 * ∫ z, (planePartial e χ z)^2 ∂planeArea := by
      dsimp [C]
      rw [mul_pow, Real.sq_sqrt (integral_nonneg fun z => sq_nonneg _)]
    nlinarith [norm_nonneg ((hH n).toLp (H n))]
  have hlim := (norm_toLp_cutoff_tail hd).mul_const C
  rw [zero_mul] at hlim
  refine squeeze_zero_norm (fun n => ?_) hlim
  have heq : (∫ z, d z * H n z ∂planeArea) = ∫ z, D n z * H n z ∂planeArea := by
    apply integral_congr_ae
    filter_upwards with z
    by_cases hz : z ∈ Metric.closedBall (0 : ℂ) n
    · have hzt : z ∉ T n := fun hn => hn hz
      simp [D, indicator_of_notMem hzt, H, hdz n z hz]
    · have ht : z ∈ T n := hz
      simp [D, indicator_of_mem ht]
  change ‖∫ z, d z * H n z ∂planeArea‖ ≤ ‖(hD n).toLp (D n)‖ * C
  rw [heq, ← l2_inner_toLp (hD n) (hH n), Real.norm_eq_abs]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hnorm n) (norm_nonneg _))


private theorem tendsto_signedIntegral_of_dominated {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {ν : SignedMeasure ℂ} {F : ι → ℂ → ℝ} {f : ℂ → ℝ}
    (B : ℝ) (hF : ∀ i, Measurable (F i)) (hB : ∀ i z, ‖F i z‖ ≤ B)
    (hlim : ∀ z, Tendsto (fun i => F i z) l (𝓝 (f z))) :
    Tendsto (fun i => MollifySpec.signedIntegralOn univ ν (F i)) l
      (𝓝 (MollifySpec.signedIntegralOn univ ν f)) := by
  have ht (μ : Measure ℂ) [IsFiniteMeasure μ] :
      Tendsto (fun i => ∫ z, F i z ∂μ) l (𝓝 (∫ z, f z ∂μ)) :=
    tendsto_integral_filter_of_dominated_convergence (fun _ => B)
      (Eventually.of_forall fun i => (hF i).aestronglyMeasurable)
      (Eventually.of_forall fun i => Eventually.of_forall (hB i)) (integrable_const B)
      (Eventually.of_forall hlim)
  simpa [MollifySpec.signedIntegralOn] using
    (ht ν.toJordanDecomposition.posPart).sub (ht ν.toJordanDecomposition.negPart)

-- Expand a compactly supported test to the whole chart. The derivative of the
-- cutoff is supported in the tail, where the potential's L² gradient tends to zero.
private theorem plane_pairing_smooth {f dx dy g : ℂ → ℝ} {ν : SignedMeasure ℂ}
    (hf : HasW12Derivatives univ f dx dy) (hx : MemLp dx 2 planeArea) (hy : MemLp dy 2 planeArea)
    (hcharge : ∀ φ : PlaneTest (⊤ : Opens ℂ) ℝ,
      MollifySpec.signedIntegralOn univ ν φ = QcSpec.planeTestPairing univ f (planeLaplacian φ))
    (hg : ContDiff ℝ ∞ g) (B : ℝ) (hB : ∀ z, ‖g z‖ ≤ B)
    (hgx : MemLp (planePartial 1 g) 2 planeArea)
    (hgy : MemLp (planePartial Complex.I g) 2 planeArea) :
    (∫ z, dx z * planePartial 1 g z + dy z * planePartial Complex.I g z ∂planeArea) =
      -MollifySpec.signedIntegralOn univ ν g := by
  obtain ⟨χ, hχ, hc, _, hχ01, V, _, hV, hχV⟩ :=
    exists_cutoff (U := univ) (K := Metric.closedBall (0 : ℂ) 1)
      (isCompact_closedBall _ _) isOpen_univ (subset_univ _)
  have hχone := hχV.mono hV
  let r (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹
  let ψ (n : ℕ) (z : ℂ) : ℝ := χ (r n • z)
  have hr n : 0 < r n := by dsimp [r]; positivity
  have hψ n : ContDiff ℝ ∞ (ψ n) := hχ.comp (contDiff_id.const_smul (r n))
  have hψc n : HasCompactSupport (ψ n) := hc.comp_smul (hr n).ne'
  have hψ01 n z : ψ n z ∈ Icc (0 : ℝ) 1 := hχ01 _
  have hψlim z : ∀ᶠ n in atTop, ψ n z = 1 := by
    obtain ⟨n, hn⟩ := exists_nat_ge ‖z‖
    filter_upwards [eventually_ge_atTop n] with m hm
    apply hχone
    simp only [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (hr m).le]
    have hz : ‖z‖ ≤ (m : ℝ) := hn.trans (Nat.cast_le.mpr hm)
    calc
      r m * ‖z‖ ≤ r m * ((m : ℝ) + 1) := mul_le_mul_of_nonneg_left (by linarith) (hr m).le
      _ = 1 := inv_mul_cancel₀ (by positivity)
  let φ (n : ℕ) : PlaneTest (⊤ : Opens ℂ) ℝ :=
    ⟨ψ n * g, (hψ n).mul hg, (hψc n).mul_right, by simp⟩
  have hdist n : (∫ z, dx z * planePartial 1 (φ n) z +
      dy z * planePartial Complex.I (φ n) z ∂planeArea) =
        -MollifySpec.signedIntegralOn univ ν (φ n) := by
    rw [← weakPairing_laplacian hf (φ n).contDiff (φ n).hasCompactSupport,
      hcharge, planeLaplacian_eq (φ n).contDiff, QcSpec.planeTestPairing, Measure.restrict_univ]
  let G (z : ℂ) := dx z * planePartial 1 g z + dy z * planePartial Complex.I g z
  have hG : Integrable G planeArea := (hx.integrable_mul hgx).add (hy.integrable_mul hgy)
  have hmain : Tendsto (fun n => ∫ z, ψ n z * G z ∂planeArea) atTop
      (𝓝 (∫ z, G z ∂planeArea)) :=
    tendsto_integral_of_dominated_convergence (fun z => ‖G z‖)
      (fun n => (hψ n).continuous.aestronglyMeasurable.mul hG.aestronglyMeasurable)
      hG.norm
      (fun n => Eventually.of_forall fun z => by
        rw [norm_mul, Real.norm_of_nonneg (hψ01 n z).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (hψ01 n z).2)
      (Eventually.of_forall fun z => tendsto_const_nhds.congr' <|
        (hψlim z).mono fun n hn => by simp [hn])
  have herrx := tendsto_cutoff_error hχ hc hχone hg.continuous B hB hx 1
  have herry := tendsto_cutoff_error hχ hc hχone hg.continuous B hB hy Complex.I
  have hrhs := (tendsto_signedIntegral_of_dominated (ν := ν) B
    (fun n => (φ n).contDiff.continuous.measurable)
    (fun n z => show ‖ψ n z * g z‖ ≤ B by
      rw [norm_mul, Real.norm_of_nonneg (hψ01 n z).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hψ01 n z).2).trans (hB z))
    (fun z => tendsto_const_nhds.congr' <| (hψlim z).mono fun n hn =>
      show g z = ψ n z * g z by rw [hn, one_mul])).neg
  have heq n : -(MollifySpec.signedIntegralOn univ ν (φ n)) =
      (∫ z, ψ n z * G z ∂planeArea) +
        (∫ z, dx z * (planePartial 1 (ψ n) z * g z) ∂planeArea) +
          ∫ z, dy z * (planePartial Complex.I (ψ n) z * g z) ∂planeArea := by
    rw [← hdist]
    have hI : Integrable (fun z => ψ n z * G z) planeArea :=
      hG.bdd_mul (hψ n).continuous.aestronglyMeasurable
        (Eventually.of_forall fun z => by rw [Real.norm_of_nonneg (hψ01 n z).1]; exact (hψ01 n z).2)
    have hJ (e : ℂ) : MemLp (fun z => planePartial e (ψ n) z * g z) 2 planeArea :=
      ((partial_smooth (hψ n) e).continuous.mul hg.continuous).memLp_of_hasCompactSupport
        (HasCompactSupport.mul_right (f' := g) ((hψc n).of_isClosed_subset
          (isClosed_tsupport _) (tsupport_fderiv_apply_subset ℝ e)))
    have hIx : Integrable (fun z => dx z * (planePartial 1 (ψ n) z * g z)) planeArea :=
      hx.integrable_mul (hJ 1)
    have hIy : Integrable (fun z => dy z * (planePartial Complex.I (ψ n) z * g z)) planeArea :=
      hy.integrable_mul (hJ Complex.I)
    have htotal := (integral_add (hI.add hIx) hIy).trans
      (congrArg (· + (∫ z, dy z * (planePartial Complex.I (ψ n) z * g z) ∂planeArea))
        (integral_add hI hIx))
    simp only [Pi.add_apply] at htotal
    rw [← htotal]
    apply integral_congr_ae
    filter_upwards with z
    change dx z * planePartial 1 (ψ n * g) z + dy z * planePartial Complex.I (ψ n * g) z = _
    rw [partial_mul (hψ n) hg, partial_mul (hψ n) hg]
    dsimp [G]
    ring
  have hh := ((hmain.add herrx).add herry).congr (fun n => (heq n).symm)
  simp only [add_zero] at hh
  exact tendsto_nhds_unique hh hrhs


open private kernelLp kernel_compact kernel_smooth from MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.Mollify
open Mollify (commute_weak_partial)

private theorem smooth_memLp_two {g : ℂ → ℝ} (hg : MemLp g 2 planeArea)
    (r : MollifySpec.radius) : MemLp (MollifySpec.smooth r g) 2 planeArea := by
  have hk : Integrable (MollifySpec.kernel r) planeArea :=
    (kernel_smooth r).continuous.integrable_of_hasCompactSupport (kernel_compact r)
  have ho := P102.U2.Young.young planeArea (p := 1) (q := 2) (r := 2)
    (by norm_num) (by norm_num) (by norm_num) (by simp)
    (memLp_one_iff_integrable.mpr hk) hg
  unfold MollifySpec.smooth
  simpa only [P102.U2.Young.integralConvolution, smul_eq_mul] using ho.2.1

private theorem tendsto_mul_smooth {a b : ℂ → ℝ}
    (ha : MemLp a 2 planeArea) (hb : MemLp b 2 planeArea) :
    Tendsto (fun r => ∫ z, a z * MollifySpec.smooth r b z ∂planeArea) MollifySpec.SmallRadii
      (𝓝 (∫ z, a z * b z ∂planeArea)) := by
  have hL : Tendsto (fun r => (smooth_memLp_two hb r).toLp (MollifySpec.smooth r b))
      MollifySpec.SmallRadii (𝓝 (hb.toLp b)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [← MemLp.toLp_sub, Lp.norm_toLp]
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      (kernelLp (p := 2) (by norm_num) ENNReal.ofNat_ne_top hb)
  have hi := (tendsto_const_nhds (x := ha.toLp a)).inner (𝕜 := ℝ) hL
  simpa only [l2_inner_toLp] using hi

private theorem plane_pairing_continuous {f dx dy g gx gy : ℂ → ℝ}
    {ν : SignedMeasure ℂ}
    (hf : HasW12Derivatives univ f dx dy) (hx : MemLp dx 2 planeArea) (hy : MemLp dy 2 planeArea)
    (hcharge : ∀ φ : PlaneTest (⊤ : Opens ℂ) ℝ,
      MollifySpec.signedIntegralOn univ ν φ = QcSpec.planeTestPairing univ f (planeLaplacian φ))
    (hg : UniformContinuous g) (B : ℝ) (hB : ∀ z, ‖g z‖ ≤ B)
    (hweak : HasW12Derivatives univ g gx gy)
    (hgx : MemLp gx 2 planeArea) (hgy : MemLp gy 2 planeArea) :
    (∫ z, dx z * gx z + dy z * gy z ∂planeArea) =
      -MollifySpec.signedIntegralOn univ ν g := by
  let F := fun r => MollifySpec.smooth r g
  have hF r : ContDiff ℝ ∞ (F r) := smooth_global hg.continuous.locallyIntegrable r
  have hd (e : ℂ) (d : ℂ → ℝ) (hd : HasWeakPartial univ e g d) (r : MollifySpec.radius) :
      planePartial e (F r) = MollifySpec.smooth r d := by
    funext z
    have hz : z ∈ MollifySpec.interior (univ : Set ℂ) r :=
      ⟨r.1 + 1, by linarith, subset_univ _⟩
    simpa only [F, MollifySpec.localized, indicator_univ] using commute_weak_partial hd r z hz
  have hdx := hd 1 gx hweak.2.2.2.1
  have hdy := hd Complex.I gy hweak.2.2.2.2
  have hpair r : (∫ z, dx z * MollifySpec.smooth r gx z +
      dy z * MollifySpec.smooth r gy z ∂planeArea) =
        -MollifySpec.signedIntegralOn univ ν (F r) := by
    have hmx : MemLp (planePartial 1 (F r)) 2 planeArea := hdx r ▸ smooth_memLp_two hgx r
    have hmy : MemLp (planePartial Complex.I (F r)) 2 planeArea := hdy r ▸ smooth_memLp_two hgy r
    simpa only [hdx r, hdy r] using plane_pairing_smooth hf hx hy hcharge (hF r) B
      (smooth_bound hg.continuous hB r) hmx hmy
  have hleft := (tendsto_mul_smooth hx hgx).add (tendsto_mul_smooth hy hgy)
  have hsum r := integral_add (hx.integrable_mul (smooth_memLp_two hgx r))
    (hy.integrable_mul (smooth_memLp_two hgy r))
  have hsum' := integral_add (hx.integrable_mul hgx) (hy.integrable_mul hgy)
  simp only [Pi.mul_apply] at hsum hsum'
  rw [← hsum'] at hleft
  have hleft' := hleft.congr (fun r => (hsum r).symm.trans (hpair r))
  let : MollifySpec.SmallRadii.NeBot := smallRadii_neBot
  have hunif := smooth_uniform hg
  let : MollifySpec.SmallRadii.IsCountablyGenerated := by
    unfold MollifySpec.SmallRadii
    infer_instance
  have hright := (tendsto_signedIntegral_of_dominated (ν := ν) B (fun r => (hF r).continuous.measurable)
    (fun r => smooth_bound hg.continuous hB r)
    (fun z => (hunif.tendsto_at z))).neg
  exact tendsto_nhds_unique hleft' hright


private theorem integral_laplacian_zero {ψ : ℂ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) : (∫ z, planeLaplacian ψ z ∂planeArea) = 0 := by
  have ht (e : ℂ) : (∫ z, planePartial e (planePartial e ψ) z ∂planeArea) = 0 := by
    have hpc : HasCompactSupport (planePartial e ψ) :=
      hc.of_isClosed_subset (isClosed_tsupport _) (tsupport_fderiv_apply_subset ℝ e)
    have h := plane_ibp (f := fun _ => (1 : ℝ)) (g := planePartial e ψ)
      contDiff_const (partial_smooth hψ e) hpc e
    have he : planePartial e (fun _ => (1 : ℝ)) = 0 := by
      funext z
      simp [planePartial]
    simpa [he] using h
  have hi (e : ℂ) : Integrable (planePartial e (planePartial e ψ)) planeArea :=
    (partial_smooth (partial_smooth hψ e) e).continuous.integrable_of_hasCompactSupport
      (hc.of_isClosed_subset (isClosed_tsupport _) (iterPartial_support ψ [e, e]))
  simp only [planeLaplacian, Pi.add_apply, MollifySpec.iterPartial]
  rw [integral_add (hi _) (hi _), ht, ht, add_zero]

private theorem tendsto_signed_sphere {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {ν : SignedMeasure S} {G : ι → S → ℝ} {g : S → ℝ}
    (B : ℝ) (hG : ∀ i, Measurable (G i)) (hB : ∀ i p, ‖G i p‖ ≤ B)
    (hg : Measurable g) (hBg : ∀ p, ‖g p‖ ≤ B)
    (hlim : ∀ p, Tendsto (fun i => G i p) l (𝓝 (g p))) :
    Tendsto (fun i => ∫ᵛ p, G i p ∂<•ν) l (𝓝 (∫ᵛ p, g p ∂<•ν)) := by
  have heq {w : S → ℝ} (hw : Measurable w) (hBw : ∀ p, ‖w p‖ ≤ B) :
      (∫ᵛ p, w p ∂<•ν) =
        (∫ p, w p ∂ν.toJordanDecomposition.posPart) -
          ∫ p, w p ∂ν.toJordanDecomposition.negPart := by
    have hi (ρ : Measure S) [IsFiniteMeasure ρ] : ρ.toSignedMeasure.Integrable w := by
      change Integrable w ρ.toSignedMeasure.variation
      rw [Measure.variation_toSignedMeasure]
      exact (integrable_const B).mono' hw.aestronglyMeasurable (Eventually.of_forall hBw)
    conv_lhs => rw [← ν.toSignedMeasure_toJordanDecomposition]
    rw [JordanDecomposition.toSignedMeasure, VectorMeasure.integral_sub_vectorMeasure (hi _) (hi _)]
    simp
  have ht (μ : Measure S) [IsFiniteMeasure μ] :
      Tendsto (fun i => ∫ p, G i p ∂μ) l (𝓝 (∫ p, g p ∂μ)) :=
    tendsto_integral_filter_of_dominated_convergence (fun _ => B)
      (Eventually.of_forall fun i => (hG i).aestronglyMeasurable)
      (Eventually.of_forall fun i => Eventually.of_forall (hB i)) (integrable_const B)
      (Eventually.of_forall hlim)
  simp_rw [heq (hG _) (hB _), heq hg hBg]
  exact (ht ν.toJordanDecomposition.posPart).sub (ht ν.toJordanDecomposition.negPart)

-- A shrinking bump in the reciprocal chart detects the mass at infinity.
-- Subtract the potential's value at the center since the bump has integral Laplacian zero.
private theorem charge_infty_singleton {u : S → ℝ} {ν : SignedMeasure S}
    (hu : Continuous u) (hν : HasSphereCharge u ν) : ν {D12Complex.sphereInfty} = 0 := by
  classical
  let c : SphereCoordinate := .reciprocal
  let f := u ∘ (sphereCoordinate c).symm
  have hf : Continuous f := hu.comp (coordinate_inv_continuous c)
  obtain ⟨χ, hχ, hc, hχs, hχ01, V, _, hV, hχV⟩ :=
    exists_cutoff (K := ({0} : Set ℂ)) (U := Metric.ball 0 1)
      isCompact_singleton Metric.isOpen_ball (by simp)
  have hχ0 : χ 0 = 1 := hχV (hV (mem_singleton 0))
  let r (n : ℕ) : ℝ := (n : ℝ) + 1
  let ψ (n : ℕ) (z : ℂ) : ℝ := χ (r n • z)
  have hr n : 0 < r n := by dsimp [r]; positivity
  have hψ n : ContDiff ℝ ∞ (ψ n) := hχ.comp (contDiff_id.const_smul (r n))
  have hψc n : HasCompactSupport (ψ n) := hc.comp_smul (hr n).ne'
  have hψb n z : ‖ψ n z‖ ≤ 1 := by
    exact (Real.norm_of_nonneg (hχ01 (r n • z)).1).trans_le (hχ01 (r n • z)).2
  have hout {z : ℂ} (hz : z ∉ Metric.ball 0 1) : χ z = 0 :=
    Function.notMem_support.mp fun h => hz (hχs (subset_tsupport _ h))
  have hlo {z : ℂ} (hz : z ∉ Metric.ball 0 1) : planeLaplacian χ z = 0 := by
    have hzero (es : List ℂ) : MollifySpec.iterPartial es χ z = 0 :=
      Function.notMem_support.mp fun h =>
        hz (hχs (iterPartial_support χ es (subset_tsupport _ h)))
    simp only [planeLaplacian, Pi.add_apply, hzero, add_zero]
  have hdist (n : ℕ) : (-(2 * Real.pi)) * (∫ᵛ p, sphereChartTest c (ψ n) p ∂<•ν) =
      ∫ z, f z * planeLaplacian (ψ n) z ∂planeArea := by
    let φ : PlaneTest (⊤ : Opens ℂ) ℝ := ⟨ψ n, hψ n, hψc n, by simp⟩
    have hh := chart_charge hν c φ
    simp only [QcSpec.planeTestPairing, Measure.restrict_univ] at hh
    change MollifySpec.signedIntegralOn univ (planeCharge c ν) (ψ n) =
      ∫ z, f z * planeLaplacian (ψ n) z ∂planeArea at hh
    rw [← hh]
    symm
    exact chart_signedIntegral c ν (hψ n).continuous ⟨1, by
      rintro _ ⟨z, rfl⟩
      exact hψb n z⟩
  have hlim : Tendsto (fun n => ∫ z, f z * planeLaplacian (ψ n) z ∂planeArea) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let C := ∫ z, ‖planeLaplacian χ z‖ ∂planeArea
    obtain ⟨δ, hδ, hδε⟩ := exists_pos_mul_lt hε C
    obtain ⟨η, hη, hηδ⟩ := Metric.continuousAt_iff.mp hf.continuousAt δ hδ
    obtain ⟨N, hN⟩ := exists_nat_gt (η⁻¹)
    filter_upwards [eventually_ge_atTop N] with n hn
    have hηn : η⁻¹ < r n := hN.trans_le (by
      have hh : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
      dsimp [r]
      linarith)
    have hsub : (∫ z, f z * planeLaplacian (ψ n) z ∂planeArea) =
        ∫ z, (f z - f 0) * planeLaplacian (ψ n) z ∂planeArea := by
      have hcp := laplacian_compact (hψc n)
      have hcont := (laplacian_smooth (hψ n)).continuous
      simp_rw [sub_mul]
      have hi : Integrable (fun z => f z * planeLaplacian (ψ n) z) planeArea :=
        (hf.mul hcont).integrable_of_hasCompactSupport hcp.mul_left
      rw [integral_sub hi (hcont.integrable_of_hasCompactSupport hcp |>.const_mul (f 0)),
        integral_const_mul, integral_laplacian_zero (hψ n) (hψc n), mul_zero, sub_zero]
    rw [dist_zero_right, hsub]
    have hi := (laplacian_smooth (hψ n)).continuous.integrable_of_hasCompactSupport
      (μ := planeArea) (laplacian_compact (hψc n))
    refine (norm_integral_le_of_norm_le (hi.norm.const_mul δ)
      (Eventually.of_forall fun z => ?_)).trans_lt ?_
    · by_cases hz : ‖z‖ < η
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_right
          (by simpa only [dist_eq_norm, dist_zero_right] using (hηδ (x := z) (by simpa using hz)).le)
          (norm_nonneg _)
      · have hz' : r n • z ∉ Metric.ball 0 1 := by
          rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (hr n).le]
          exact not_lt_of_ge (calc
            1 = η⁻¹ * η := (inv_mul_cancel₀ hη.ne').symm
            _ ≤ r n * ‖z‖ := mul_le_mul hηn.le (le_of_not_gt hz) hη.le (hr n).le)
        change ‖(f z - f 0) * planeLaplacian (fun w => χ (r n • w)) z‖ ≤ _
        have hh := congrFun (laplacian_comp_smul hχ (r n)) z
        change planeLaplacian (ψ n) z = _ at hh
        rw [hh, hlo hz']
        simp
    · rw [integral_const_mul, integral_norm_laplacian_comp_smul hχ (hr n), mul_comm]
      exact hδε
  let C : Set S := (sphereCoordinate c).source
  let G n := sphereChartTest c (ψ n)
  let g : S → ℝ := ({D12Complex.sphereInfty} : Set S).indicator 1
  have hG n : Measurable (G n) :=
    ((hψ n).continuous.measurable.comp (chart_measurable c)).indicator
      (coordinate_homeomorph c).1.measurableSet
  have hGB n p : ‖G n p‖ ≤ 1 := by
    change ‖C.indicator (ψ n ∘ sphereCoordinate c) p‖ ≤ 1
    by_cases hp : p ∈ C
    · simpa [hp] using hψb n (sphereCoordinate c p)
    · simp [hp]
  have hglim p : Tendsto (fun n => G n p) atTop (𝓝 (g p)) := by
    change Tendsto (fun n => C.indicator (ψ n ∘ sphereCoordinate c) p) atTop (𝓝 (g p))
    induction p using OnePoint.rec with
    | infty =>
        have hmem : (D12Complex.sphereInfty : S) ∈ C := by
          simp [C, c, sphereCoordinate, D12Complex.infinityChart, D12Complex.sphereFinite,
            D12Complex.sphereInfty]
        have hval : ∀ n, C.indicator (ψ n ∘ sphereCoordinate c) D12Complex.sphereInfty = 1 := by
          intro n
          rw [indicator_of_mem hmem]
          change χ (r n • D12Complex.infinityCoordinate D12Complex.sphereInfty) = 1
          change χ (r n • (0 : ℂ)) = 1
          rw [smul_zero, hχ0]
        have hg1 : g (OnePoint.infty : S) = 1 :=
          indicator_of_mem (mem_singleton D12Complex.sphereInfty) 1
        change Tendsto (fun n : ℕ => C.indicator (ψ n ∘ sphereCoordinate c)
          D12Complex.sphereInfty) atTop (𝓝 (g (OnePoint.infty : S)))
        rw [hg1, show (fun n : ℕ => C.indicator (ψ n ∘ sphereCoordinate c)
          D12Complex.sphereInfty) = (fun _ : ℕ => (1 : ℝ)) from funext hval]
        exact tendsto_const_nhds
    | coe z =>
        have hg0 : g (z : S) = 0 := by simp [g, D12Complex.sphereInfty]
        rw [hg0]
        by_cases hp : (z : S) ∈ C
        · have hz : z ≠ 0 := by
            intro hz
            subst z
            exact hp rfl
          have hcoord : sphereCoordinate c (z : S) = z⁻¹ := rfl
          have hpos : 0 < ‖z⁻¹‖ := norm_pos_iff.mpr (inv_ne_zero hz)
          obtain ⟨N, hN⟩ := exists_nat_ge (‖z⁻¹‖⁻¹)
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [eventually_ge_atTop N] with n hn
          rw [indicator_of_mem hp]
          change 0 = χ (r n • sphereCoordinate c (z : S))
          rw [hcoord]
          refine (hout ?_).symm
          rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (hr n).le]
          have hn' : ‖z⁻¹‖⁻¹ ≤ r n := hN.trans (by
            have hh : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
            dsimp [r]
            linarith)
          exact not_lt_of_ge (calc
            1 = ‖z⁻¹‖⁻¹ * ‖z⁻¹‖ := (inv_mul_cancel₀ hpos.ne').symm
            _ ≤ r n * ‖z⁻¹‖ := mul_le_mul_of_nonneg_right hn' hpos.le)
        · simp [hp]
  have hg : Measurable g := measurable_const.indicator (measurableSet_singleton _)
  have hgb p : ‖g p‖ ≤ 1 := by
    change ‖({D12Complex.sphereInfty} : Set S).indicator 1 p‖ ≤ 1
    by_cases hp : p ∈ ({D12Complex.sphereInfty} : Set S)
    · rw [indicator_of_mem hp]
      simp
    · rw [indicator_of_notMem hp]
      simp
  have hb := (tendsto_signed_sphere (ν := ν) 1 hG hGB hg hgb hglim).const_mul (-(2 * Real.pi))
  have hlim' := hlim.congr fun n => (hdist n).symm
  have hzero := tendsto_nhds_unique hb hlim'
  rw [show (∫ᵛ p, g p ∂<•ν) = ν {D12Complex.sphereInfty} by
    unfold g
    rw [VectorMeasure.integral_indicator (measurableSet_singleton _), VectorMeasure.integral_singleton]
    simp] at hzero
  exact (mul_eq_zero.mp hzero).resolve_left (neg_ne_zero.mpr (mul_ne_zero (by norm_num) Real.pi_ne_zero))


theorem dirichletPairing_charge : EnergyTestSpec.dirichletPairing_charge_type := by
  intro u v ν hu hν hv
  have hue := finiteEnergy_of_charge hu hν
  obtain ⟨ux, uy, hgu, hux, huy⟩ := hue.2
  obtain ⟨vx, vy, hgv, hvx, hvy⟩ := hv.2
  have huf := hgu .finite
  have hvf := hgv .finite
  rw [chartRegion_univ] at huf hvf
  let c : SphereCoordinate := .finite
  let g := v ∘ (sphereCoordinate c).symm
  obtain ⟨p, hp⟩ := chart_tendsto_at_infinity c
  have hg : UniformContinuous g :=
    (hv.1.comp (coordinate_inv_continuous c)).uniformContinuous_of_tendsto_cocompact
      (hv.1.continuousAt.tendsto.comp hp)
  obtain ⟨B, hB⟩ := (isCompact_range hv.1.norm).bddAbove
  have hgb z : ‖g z‖ ≤ B := hB (mem_range_self _)
  have h := plane_pairing_continuous huf hux huy (chart_charge hν c) hg B hgb hvf hvx hvy
  rw [chart_signedIntegral c ν hg.continuous ⟨B, by rintro _ ⟨z, rfl⟩; exact hgb z⟩] at h
  have hchart : sphereChartTest c g = ({D12Complex.sphereInfty}ᶜ : Set S).indicator v := by
    funext p
    have hc : (sphereCoordinate c).source = {D12Complex.sphereInfty}ᶜ := rfl
    change (sphereCoordinate c).source.indicator (g ∘ sphereCoordinate c) p =
      ({D12Complex.sphereInfty}ᶜ : Set S).indicator v p
    by_cases hp : p ∈ (sphereCoordinate c).source
    · rw [indicator_of_mem hp, indicator_of_mem (hc ▸ hp)]
      exact congrArg v ((sphereCoordinate c).left_inv hp)
    · rw [indicator_of_notMem hp, indicator_of_notMem (hc ▸ hp)]
  have hvi : ν.Integrable v := by
    change Integrable v ν.variation
    rw [← SignedMeasure.totalVariation_eq_variation]
    exact bounded_integrable hv.1.measurable ⟨B, hB⟩
  have hatom := charge_infty_singleton hu hν
  have htest : (∫ᵛ p, sphereChartTest c g p ∂<•ν) = ∫ᵛ p, v p ∂<•ν := by
    rw [hchart, VectorMeasure.integral_indicator (measurableSet_singleton _).compl,
      VectorMeasure.setIntegral_compl (measurableSet_singleton _) hvi,
      VectorMeasure.integral_singleton, hatom, map_zero, sub_zero]
  rw [htest] at h
  rw [dirichletPairing_eq_of_gradients hue hv hgu hgv]
  unfold EnergySpec.dirichletPairingFrom
  rw [h]
  field_simp [Real.pi_ne_zero]

end YeChenII
