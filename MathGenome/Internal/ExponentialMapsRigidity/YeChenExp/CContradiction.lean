import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CContradiction
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CLift
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.NormalUltra

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace YeChenExp

open Specs.YeChenExp.CContradiction
open Specs.YeChenExp.Base (planeArea)

universe u v

theorem affine_chart_derivative_ratio : affine_chart_derivative_ratio_type.{u} := by
  intro ι l M O J hM h
  obtain ⟨D, scale, center, slope, offset, hD, hslope, hscale, hconv⟩ := h
  have hone : (1 : ℂ) ∈ D := hD ⟨1, ⟨le_rfl, hM.le⟩, Complex.ofReal_one⟩
  have hMmem : (M : ℂ) ∈ D := hD ⟨M, ⟨hM.le, le_rfl⟩, rfl⟩
  have hderiv := iteratedDeriv_compactConvergesOn l O D _ _ hconv 1
  have hpoint (z : ℂ) (hz : z ∈ D) :
      Tendsto (fun i => scale i * deriv (J i) z) l (𝓝 slope) := by
    have hK : ({z} : Set ℂ) ⊆ D := singleton_subset_iff.mpr hz
    have hc := (hderiv isCompact_singleton hK).2.tendsto_at (mem_singleton z)
    simpa only [iteratedDeriv_one, deriv_add_const, deriv_const_mul_field,
      deriv_const_mul_id] using hc
  have hratio := (hpoint (M : ℂ) hMmem).div (hpoint 1 hone) hslope
  rw [div_self hslope] at hratio
  apply hratio.congr'
  filter_upwards [hscale] with i hi
  exact mul_div_mul_left _ _ hi

theorem uniform_affine_chart_derivative_ratio :
    uniform_affine_chart_derivative_ratio_type.{u,v} := by
  classical
  intro ι l M X O J hM hne hlimit ε hε
  let ratio (i : ι) (x : X i) := ‖deriv (J i x) (M : ℂ) / deriv (J i x) 1‖
  let x (i : ι) : X i :=
    if h : ∃ y : X i, ¬ |ratio i y - 1| < ε then h.choose else (hne i).some
  have h := affine_chart_derivative_ratio l (fun i => O i (x i)) (fun i => J i (x i)) hM
    (hlimit x)
  have hn : Tendsto (fun i => ratio i (x i)) l (𝓝 (1 : ℝ)) := by
    simpa only [norm_one] using h.norm
  have he := (Metric.tendsto_nhds.mp hn) ε hε
  filter_upwards [he] with i hi y
  by_contra hy
  have hbad : ∃ z : X i, ¬ |ratio i z - 1| < ε := ⟨y, hy⟩
  have hx := hbad.choose_spec
  have hclose : |ratio i (x i) - 1| < ε := by
    simpa only [Real.dist_eq] using hi
  exact hx (by simpa only [x, dite_eq_left hbad] using hclose)

theorem lift_area_fixed_stretch : lift_area_fixed_stretch_type.{u,v} := by
  classical
  intro ι l _ M b C hM hb hC h
  rcases h with ⟨S, L, hL, d, B, hS, hdata, hconv⟩
  have hbnd (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) : M * r ^ 2 * b ≤ C := by
    have he : ∀ᶠ i in l, i ∈ S ∧ ∀ hi : i ∈ S, ∀ x : (d ⟨i, hi⟩).A,
        |‖deriv ((d ⟨i, hi⟩).chart x).J (M : ℂ) /
          deriv ((d ⟨i, hi⟩).chart x).J 1‖ - 1| < 1 - r :=
      (show ∀ᶠ i in l, i ∈ S from hS).and (hconv (1 - r) (sub_pos.mpr hr.2))
    obtain ⟨i, hi, hclose⟩ := he.exists
    let j : S := ⟨i, hi⟩
    obtain ⟨hA, hB, hBmeas, hrange, hlabel⟩ := hdata j
    have harea := (CLiftData.lift_area (d j) (B j) hlabel hrange hBmeas).2.2.2.2
    let w (z : ℂ) : ℝ≥0∞ := if hz : z ∈ (d j).A then
      ENNReal.ofReal (‖deriv ((d j).chart ⟨z, hz⟩).J (M : ℂ) /
        deriv ((d j).chart ⟨z, hz⟩).J 1‖ ^ 2) else 0
    have hweight : ENNReal.ofReal (r ^ 2) * planeArea (d j).A ≤
        ∫⁻ z in (d j).A, w z ∂planeArea := by
      rw [← setLIntegral_const]
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem₀ (d j).measurable_A] with z hz
      have hlower : r ≤ ‖deriv ((d j).chart ⟨z, hz⟩).J (M : ℂ) /
          deriv ((d j).chart ⟨z, hz⟩).J 1‖ := by
        have hzclose := (abs_lt.mp (hclose hi ⟨z, hz⟩)).1
        linarith
      simpa only [w, dite_eq_left hz] using
        ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hr.1.le hlower 2)
    apply (ENNReal.ofReal_le_ofReal_iff hC).mp
    rw [ENNReal.ofReal_mul' hb.le, ENNReal.ofReal_mul' (sq_nonneg r), mul_assoc]
    calc
      ENNReal.ofReal M * (ENNReal.ofReal (r ^ 2) * ENNReal.ofReal b) ≤
          ENNReal.ofReal M * (ENNReal.ofReal (r ^ 2) * planeArea (d j).A) := by
        gcongr
      _ ≤ ENNReal.ofReal M * (∫⁻ z in (d j).A, w z ∂planeArea) := by
        gcongr
      _ ≤ planeArea (B j) := harea
      _ ≤ ENNReal.ofReal C := hB
  have hc : Continuous (fun r : ℝ => M * r ^ 2 * b) := by fun_prop
  have hlim : Tendsto (fun r : ℝ => M * r ^ 2 * b) (𝓝[<] (1 : ℝ)) (𝓝 (M * b)) := by
    simpa only [one_pow, mul_one] using
      (hc.continuousAt (x := 1)).tendsto.mono_left nhdsWithin_le_nhds
  exact le_of_tendsto hlim (eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) hbnd)

theorem lift_area_contradiction : lift_area_contradiction_type.{u,v} := by
  intro ι l _ b C hb hC h
  let M : ℝ := max 1 (C / b) + 1
  have hM : 1 < M := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
  have hlarge : C / b < M := lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
  exact ((div_lt_iff₀ hb).mp hlarge).not_ge (lift_area_fixed_stretch l hM hb hC (h M hM))

end YeChenExp
