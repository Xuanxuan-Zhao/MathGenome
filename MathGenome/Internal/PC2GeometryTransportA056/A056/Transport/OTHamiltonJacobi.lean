import Mathlib.Analysis.Calculus.Deriv.Inv
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTHamiltonJacobi
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTHopfBounds
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.LocalExtr.Basic

open MeasureTheory Filter
open scoped NNReal RealInnerProductSpace ContDiff Topology

namespace A056

variable {n : ℕ} {f : E n → ℝ} {L : ℝ≥0}

theorem hopfLax_joint (hf : BddBelow (Set.range f)) (hl : LipschitzWith L f) :
    LipschitzWith (L ^ 2 / 2 + L) (fun p : ℝ × E n => hopfLax p.1 f p.2) := by
  have clamp (r : ℝ) : hopfLax r f = hopfLax (max r 0) f := by
    rcases le_total 0 r with h|h
    · rw [max_eq_left h]
    · rw [max_eq_right h]
      funext x
      simp [hopfLax, not_lt.mpr h]
  apply LipschitzWith.of_dist_le_mul
  intro p q
  rw [clamp p.1, clamp q.1, NNReal.coe_add, add_mul]
  apply (dist_triangle _ (hopfLax (max q.1 0) f p.2) _).trans
  apply add_le_add
  · apply ((hopfLax_temporal hf hl p.2).dist_le_mul _ (le_max_right p.1 0)
      _ (le_max_right q.1 0)).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h := (LipschitzWith.id.max_const 0).dist_le_mul p.1 q.1
    simpa [Prod.dist_eq] using h.trans (show (↑(1 : ℝ≥0) : ℝ) * dist p.1 q.1 ≤ dist p q by
      simp [Prod.dist_eq])
  · apply ((hopfLax_spatial hf hl (le_max_right q.1 0)).dist_le_mul p.2 q.2).trans
    exact mul_le_mul_of_nonneg_left (by simp [Prod.dist_eq]) (by positivity)

local instance : (volume : Measure (ℝ × E n)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure (E n))

theorem hopfLax_weak :
  ∀ {n : ℕ} {f : E n → ℝ} {L : ℝ≥0}, BddBelow (Set.range f) → LipschitzWith L f →
    let Q := fun p : ℝ × E n => hopfLax p.1 f p.2
    LocallyIntegrable Q volume ∧
    ∀ v : ℝ × E n, LocallyIntegrable (fun p => fderiv ℝ Q p v) volume ∧
      ∀ φ : ℝ × E n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        (∫ p, fderiv ℝ Q p v * φ p) = -(∫ p, Q p * fderiv ℝ φ p v) := by
  intro n f L hf hl Q
  have hQ := hopfLax_joint hf hl
  refine ⟨hQ.continuous.locallyIntegrable, fun v => ?_⟩
  have he : (fun p => lineDeriv ℝ Q p v) =ᵐ[volume] fun p => fderiv ℝ Q p v := by
    filter_upwards [hQ.ae_differentiableAt (μ := volume)] with p hp
    exact hp.lineDeriv_eq_fderiv
  refine ⟨(hQ.locallyIntegrable_lineDeriv v).congr he, ?_⟩
  intro φ hd hc
  obtain ⟨D, hφ⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hd (by simp)
  calc
    _ = ∫ p, lineDeriv ℝ Q p v * φ p := integral_congr_ae (he.symm.mul (ae_eq_refl φ))
    _ = ∫ p, lineDeriv ℝ φ p (-v) * Q p := hQ.integral_lineDeriv_mul_eq hφ hc v
    _ = _ := by
      rw [← integral_neg]
      apply integral_congr_ae
      filter_upwards with p
      rw [(hd.differentiable (by simp) p).lineDeriv_eq_fderiv, map_neg, neg_mul, mul_comm]

private theorem contact_time (hf : BddBelow (Set.range f)) {r : ℝ} (hr : 0 < r)
    {x z : E n} (hz : hopfLax r f x = f z + ‖x - z‖ ^ 2 / (2 * r))
    (hd : DifferentiableAt ℝ (fun s => hopfLax s f x) r) :
    deriv (fun s => hopfLax s f x) r = -‖x - z‖ ^ 2 / (2 * r ^ 2) := by
  have hmax : IsLocalMax (fun s => hopfLax s f x - (f z + ‖x - z‖ ^ 2 / (2 * s))) r := by
    filter_upwards [lt_mem_nhds hr] with s hs
    rw [hz, sub_self]
    exact sub_nonpos.mpr (hopfLax_le_cost hf hs x z)
  have h := ((hasDerivAt_const r (‖x - z‖ ^ 2)).fun_div
    ((hasDerivAt_id' r).const_mul 2) (by dsimp; positivity)).const_add (f z)
  refine (sub_eq_zero.mp (hmax.hasDerivAt_eq_zero (hd.hasDerivAt.sub h))).trans ?_
  field_simp
  <;> ring

private theorem contact_space (hf : BddBelow (Set.range f)) {r : ℝ} (hr : 0 < r)
    {x z : E n} (hz : hopfLax r f x = f z + ‖x - z‖ ^ 2 / (2 * r))
    (hd : DifferentiableAt ℝ (hopfLax r f) x) :
    gradient (hopfLax r f) x = r⁻¹ • (x - z) := by
  have hmax : IsLocalMax (fun y => hopfLax r f y - (f z + ‖y - z‖ ^ 2 * (2 * r)⁻¹)) x := by
    filter_upwards with y
    simp only [← div_eq_mul_inv, hz, sub_self]
    exact sub_nonpos.mpr (hopfLax_le_cost hf hr y z)
  have h := ((((hasFDerivAt_id (𝕜 := ℝ) x).sub_const z).norm_sq).mul_const
    (2 * r)⁻¹).const_add (f z)
  have he := sub_eq_zero.mp (hmax.hasFDerivAt_eq_zero (hd.hasFDerivAt.sub h))
  apply ext_inner_right ℝ
  intro v
  rw [inner_gradient_left, he, real_inner_smul_left]
  simp [inner_sub_left]
  <;> field_simp
  <;> ring

theorem hopfLax_equation :
  ∀ {n : ℕ} {f : E n → ℝ} {L : ℝ≥0}, BddBelow (Set.range f) → LipschitzWith L f →
    let Q := fun p : ℝ × E n => hopfLax p.1 f p.2
    ∀ᵐ p : ℝ × E n, 0 < p.1 →
      let t := deriv (fun r => hopfLax r f p.2) p.1
      let g := gradient (hopfLax p.1 f) p.2
      DifferentiableAt ℝ Q p ∧
      fderiv ℝ Q p (1, 0) = t ∧
      (∀ v : E n, fderiv ℝ Q p (0, v) = ⟪g, v⟫) ∧
      t + ‖g‖ ^ 2 / 2 = 0 := by
  intro n f L hf hl Q
  filter_upwards [(hopfLax_joint hf hl).ae_differentiableAt (μ := volume)] with p hp
  rcases p with ⟨r,x⟩
  intro hr t g
  have ht := hp.hasFDerivAt.comp (f := fun s : ℝ => (s, x)) r (hasFDerivAt_prodMk_left r x)
  have hx := hp.hasFDerivAt.comp (f := fun y : E n => (r, y)) x (hasFDerivAt_prodMk_right r x)
  refine ⟨hp, ht.hasDerivAt.deriv.symm, ?_, ?_⟩
  · intro v
    dsimp [g]
    rw [inner_gradient_left]
    exact congrArg (fun A : E n →L[ℝ] ℝ => A v) hx.fderiv.symm
  · obtain ⟨z, hz⟩ := hopfLax_attained hf hl.continuous hr x
    change 0 < r at hr
    change deriv (fun s => hopfLax s f x) r + ‖gradient (hopfLax r f) x‖ ^ 2 / 2 = 0
    rw [contact_time hf hr hz ht.differentiableAt, contact_space hf hr hz hx.differentiableAt,
      norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hr]
    field_simp
    <;> ring

end A056
