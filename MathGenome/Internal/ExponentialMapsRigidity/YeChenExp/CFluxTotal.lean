import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CFluxTotal
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CAnnulus
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Green
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch05.UnivalentHolomorphicInverse
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Harmonic
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Jordan
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CSlope
noncomputable section

open Filter Set
open scoped BigOperators Topology

namespace YeChenExp

open Specs.YeChenExp.CSlope
open Specs.YeChenExp.CFluxTotal

/-- Comparing every slice with a reference slice controls the error from the
common maximum, even when the number of slices varies with the index. -/
private theorem slopes_near_one {ι : Type*} {l : Filter ι} {L : ι → ℕ}
    {u : ι → ℕ → ℂ → ℝ} {mark : ℂ}
    (hA : ∀ᶠ i in l, 0 < sliceHeightMaximum (L i) (u i) mark)
    (hcompare : ∀ ε > (0 : ℝ), ∀ᶠ i in l, ∀ j < L i,
      |u i j mark / sliceHeightMaximum (L i) (u i) mark -
        u i 0 mark / sliceHeightMaximum (L i) (u i) mark| < ε) :
    ∀ ε > (0 : ℝ), ∀ᶠ i in l, ∀ j < L i,
      |u i j mark / sliceHeightMaximum (L i) (u i) mark - 1| < ε := by
  classical
  intro ε hε
  filter_upwards [hA, hcompare (ε / 2) (half_pos hε)] with i hi hcmp
  have hn : (Finset.range (L i)).Nonempty := by
    by_contra! h
    simp [sliceHeightMaximum, h] at hi
  obtain ⟨k, hk, hmax⟩ := Finset.exists_mem_eq_sup' hn (fun j => u i j mark)
  have hk' : k < L i := Finset.mem_range.mp hk
  have heq : u i k mark / sliceHeightMaximum (L i) (u i) mark = 1 := by
    have he : sliceHeightMaximum (L i) (u i) mark = u i k mark := by
      simpa [sliceHeightMaximum, hn] using hmax
    rw [← he, div_self hi.ne']
  intro j hj
  calc
    _ ≤ |u i j mark / sliceHeightMaximum (L i) (u i) mark -
        u i 0 mark / sliceHeightMaximum (L i) (u i) mark| +
        |u i 0 mark / sliceHeightMaximum (L i) (u i) mark - 1| :=
      abs_sub_le _ _ _
    _ < ε := by
      have hkcmp := hcmp k hk'
      rw [heq, abs_sub_comm] at hkcmp
      linarith [hcmp j hj]

/-- Integrating a uniform relative error retains that relative error after
summing the slice fluxes. -/
private theorem flux_sum_limit {ι : Type*} {l : Filter ι} {L : ι → ℕ}
    {A H : ι → ℝ} {F ell : ι → ℕ → ℝ} {C : ℝ} (hC : 0 < C)
    (hpos : ∀ᶠ i in l, 0 < A i ∧ ∀ j < L i, 0 < ell i j)
    (hsum : ∀ᶠ i in l, (∑ j ∈ Finset.range (L i), F i j) = C ∧
      (∑ j ∈ Finset.range (L i), ell i j) = H i)
    (hrel : ∀ δ > (0 : ℝ), ∀ᶠ i in l, ∀ j < L i, |F i j / (A i * ell i j) - 1| < δ) :
    Tendsto (fun i => A i * H i) l (𝓝 C) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := min (1 / 2 : ℝ) (ε / (4 * C))
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos hε (by positivity))
  filter_upwards [hpos, hsum, hrel δ hδ] with i hp hs hr
  have hterm (j : ℕ) (hj : j ∈ Finset.range (L i)) :
      |F i j - A i * ell i j| ≤ δ * (A i * ell i j) := by
    have hd : 0 < A i * ell i j := mul_pos hp.1 (hp.2 j (Finset.mem_range.mp hj))
    calc
      |F i j - A i * ell i j| =
          |F i j / (A i * ell i j) - 1| * (A i * ell i j) := by
        rw [← abs_of_pos hd, ← abs_mul, abs_of_pos hd, sub_mul, div_mul_cancel₀ _ hd.ne', one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hr j (Finset.mem_range.mp hj)).le hd.le
  have hb : |C - A i * H i| ≤ δ * (A i * H i) := by
    rw [← hs.1, ← hs.2, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    calc
      _ ≤ ∑ j ∈ Finset.range (L i), |F i j - A i * ell i j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ _ := Finset.sum_le_sum hterm
  have hAH : 0 ≤ A i * H i := by
    rw [← hs.2]
    exact mul_nonneg hp.1.le (Finset.sum_nonneg fun j hj => (hp.2 j (Finset.mem_range.mp hj)).le)
  have hupper : A i * H i ≤ 2 * C := by
    have hh := mul_le_mul_of_nonneg_right (min_le_left (1 / 2 : ℝ) (ε / (4 * C))) hAH
    linarith [neg_le_abs (C - A i * H i)]
  have hsmall : δ * (2 * C) ≤ ε / 2 := by
    calc
      δ * (2 * C) ≤ (ε / (4 * C)) * (2 * C) :=
        mul_le_mul_of_nonneg_right (min_le_right ..) (by positivity)
      _ = ε / 2 := by field_simp; norm_num
  rw [Real.dist_eq, abs_sub_comm]
  exact lt_of_le_of_lt (hb.trans ((mul_le_mul_of_nonneg_left hupper hδ.le).trans hsmall)) (by linarith)

open D12Complex Specs.YeChenExp.Green Specs.YeChenExp.Geometry

/-- The logarithmic singularities cancel when a holomorphic injection fixes
the marked pole. The maximum principle compares the resulting Green heights. -/
private theorem green_difference_bound {D V : Set ℂ} {c : ℂ} {f : ℂ → ℂ} {M : ℝ}
    (hD : IsRiemannComponent D c) (hcomponent : connectedComponentIn D c = D)
    (hV : IsDomain V) (hVc : c ∈ V) (hbdd : Bornology.IsBounded V)
    (hinner : closure V ⊆ D) (himage : MapsTo f (closure V) D)
    (hf : Differentiable ℂ f) (hinj : InjOn f (closure V)) (hfix : f c = c)
    (hbd : ∀ z ∈ frontier V, |planeGreen D c z - planeGreen D c (f z)| ≤ M) :
    ∀ z ∈ V, z ≠ c → |planeGreen D c z - planeGreen D c (f z)| ≤ M := by
  classical
  let G := planeGreen D c
  let R : ℂ → ℝ := fun z =>
    if z = c then Real.log (conformalRadius D c) else G z + Real.log ‖z - c‖
  let J := dslope f c
  let E : ℂ → ℝ := fun z => R z - (R (f z) - Real.log ‖J z‖)
  have hRc : HarmonicOn D R := by
    have h := planeGreen_regular_part hD
    rw [hcomponent] at h
    exact h
  have hJ : Differentiable ℂ J := by
    have h := (Complex.differentiableOn_dslope (f := f) (c := c)
      (s := univ) univ_mem).2 hf.differentiableOn
    exact differentiableOn_univ.mp h
  have hratio (z : ℂ) (hz : z ≠ c) : J z = (z - c)⁻¹ * (f z - c) := by
    rw [show J = dslope f c from rfl, dslope_of_ne f hz, slope_def_module, smul_eq_mul, hfix]
  have hfne (z : ℂ) (hz : z ∈ closure V) (hne : z ≠ c) : f z ≠ c := by
    intro he
    exact hne (hinj hz (subset_closure hVc) (he.trans hfix.symm))
  have hJne (z : ℂ) (hz : z ∈ closure V) : J z ≠ 0 := by
    by_cases he : z = c
    · subst z
      rw [show J = dslope f c from rfl, dslope_same]
      exact UnivalentHolomorphicInverse.injective_holomorphic_deriv_ne_zero V f hV
        ⟨hV.2.1, fun z _ => hf z⟩ (hinj.mono subset_closure) c hVc
    · rw [hratio z he]
      exact mul_ne_zero (inv_ne_zero (sub_ne_zero.mpr he)) (sub_ne_zero.mpr (hfne z hz he))
  have heq (z : ℂ) (hz : z ∈ closure V) (hne : z ≠ c) : E z = G z - G (f z) := by
    have h1 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
    have h2 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hfne z hz hne))
    dsimp only [E, R]
    rw [ite_eq_right hne, ite_eq_right (hfne z hz hne), hratio z hne, norm_mul, norm_inv,
      Real.log_mul (inv_ne_zero h1) h2, Real.log_inv]
    ring
  have hlog : HarmonicOn V (fun z => Real.log ‖J z‖) := by
    have h := log_norm_harmonic V J ⟨hV.2.1, fun z _ => hJ z⟩
    have hset : V ∩ {z | J z ≠ 0} = V :=
      inter_eq_left.mpr (fun z hz => hJne z (subset_closure hz))
    rwa [hset] at h
  have hE : HarmonicOn V E := HarmonicRemovable.harmonicOn_sub
    (HarmonicRemovable.harmonicOn_mono hRc hV.2.1 (subset_closure.trans hinner))
    (HarmonicRemovable.harmonicOn_sub
      (harmonic_pullback D V R f hRc ⟨hV.2.1, fun z _ => hf z⟩ (himage.mono_left subset_closure))
      hlog)
  have hEc : ContinuousOn E (closure V) := by
    have hRcon := hRc.2.1.continuousOn
    have hcomp : ContinuousOn (fun z => R (f z)) (closure V) :=
      hRcon.comp hf.continuous.continuousOn himage
    have hlogc : ContinuousOn (fun z => Real.log ‖J z‖) (closure V) := by
      intro z hz
      exact ((hJ.continuous.continuousAt.norm).log (norm_ne_zero_iff.mpr (hJne z hz))).continuousWithinAt
    exact (hRcon.mono hinner).sub (hcomp.sub hlogc)
  have hEbd (z : ℂ) (hz : z ∈ frontier V) : |E z| ≤ M := by
    have hne : z ≠ c := by
      intro he
      rw [frontier, hV.2.1.interior_eq] at hz
      exact hz.2 (he ▸ hVc)
    rw [heq z (frontier_subset_closure hz) hne]
    exact hbd z hz
  have hnear (z : ℂ) (hz : z ∈ frontier V) (ε : ℝ) (hε : 0 < ε) :
      ∃ δ > (0 : ℝ), ∀ w ∈ V, dist w z < δ → |E w - E z| < ε := by
    obtain ⟨δ, hδ, hh⟩ :=
      Metric.continuousWithinAt_iff.mp (hEc z (frontier_subset_closure hz)) ε hε
    exact ⟨δ, hδ, fun w hw hdist => by
      simpa only [Real.dist_eq] using hh (subset_closure hw) hdist⟩
  have hup : BoundaryLimsupLE V E M := by
    intro z hz ε hε
    obtain ⟨δ, hδ, h⟩ := hnear z hz ε hε
    exact ⟨δ, hδ, fun w hw hdist => by
      linarith [(abs_le.mp (hEbd z hz)).2, (abs_lt.mp (h w hw hdist)).2]⟩
  have hlow : BoundaryLiminfGE V E (-M) := by
    intro z hz ε hε
    obtain ⟨δ, hδ, h⟩ := hnear z hz ε hε
    exact ⟨δ, hδ, fun w hw hdist => by
      linarith [(abs_le.mp (hEbd z hz)).1, (abs_lt.mp (h w hw hdist)).1]⟩
  intro z hz hne
  rw [← heq z (subset_closure hz) hne]
  exact abs_le.mpr ⟨harmonic_boundary_minimum V E (-M) hbdd hE hlow z hz,
    harmonic_boundary_maximum V E M hbdd hE hup z hz⟩

/-- The logarithmic derivative measures the argument change on an arc.
Rotating its tangent into the normal converts that quantity into Green flux. -/
private theorem log_norm_rotated_derivative {g : ℂ → ℂ} {z T : ℂ} {σ : ℝ}
    (hg : DifferentiableAt ℂ g z) (hn : g z ≠ 0) :
    fderiv ℝ (fun w => -Real.log ‖g w‖) z ((σ : ℂ) * (-Complex.I) * T) =
      -σ * ((deriv g z / g z) * T).im := by
  let k := fun w => Complex.log (g w / g z)
  have hk : HasDerivAt k (deriv g z / g z) z := by
    have h1 : g z / g z ∈ Complex.slitPlane := by
      rw [div_self hn]
      exact Complex.one_mem_slitPlane
    simpa only [k, Function.comp_def, div_self hn, inv_one, one_mul] using
      (Complex.hasDerivAt_log h1).comp z (hg.hasDerivAt.div_const (g z))
  have hkr := hk.hasFDerivAt.restrictScalars ℝ
  have hd : HasFDerivAt (fun w => -(k w).re - Real.log ‖g z‖)
      (-(Complex.reCLM.comp ((ContinuousLinearMap.smulRight
        (1 : ℂ →L[ℂ] ℂ) (deriv g z / g z)).restrictScalars ℝ))) z :=
    ((Complex.reCLM.hasFDerivAt.comp z hkr).neg).sub_const _
  have heq : (fun w => -(k w).re - Real.log ‖g z‖) =ᶠ[𝓝 z]
      fun w => -Real.log ‖g w‖ := by
    have hne : ∀ᶠ w in 𝓝 z, g w ≠ 0 :=
      hg.continuousAt.eventually_ne hn
    filter_upwards [hne] with w hw
    dsimp [k]
    rw [Complex.log_re, norm_div, Real.log_div (norm_ne_zero_iff.mpr hw) (norm_ne_zero_iff.mpr hn)]
    ring
  rw [(hd.congr_of_eventuallyEq heq.symm).fderiv]
  change -(((σ : ℂ) * (-Complex.I) * T) * (deriv g z / g z)).re = _
  rw [show ((σ : ℂ) * (-Complex.I) * T) * (deriv g z / g z) =
      (σ : ℂ) * (-Complex.I * ((deriv g z / g z) * T)) by ring]
  simp [Complex.mul_re, Complex.neg_re]; ring

/-- A pointwise relative flux estimate integrates over each slice with a
factor of exactly the slice height. -/
private theorem relative_slice_integral {A ell δ : ℝ} {f : ℝ → ℝ}
    (hA : 0 < A) (hell : 0 < ell)
    (hf : IntervalIntegrable f MeasureTheory.volume 0 ell)
    (herr : ∀ t ∈ Icc 0 ell, |f t - A| ≤ δ * A) :
    |(∫ t in (0 : ℝ)..ell, f t) / (A * ell) - 1| ≤ δ := by
  have hI : |(∫ t in (0 : ℝ)..ell, f t) - A * ell| ≤ δ * A * ell := by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (f := fun t => f t - A)
      (a := 0) (b := ell) (C := δ * A) (fun t ht => by
        rw [Real.norm_eq_abs]
        exact herr t (by
          rw [Set.uIoc_of_le hell.le] at ht
          exact ⟨ht.1.le, ht.2⟩))
    rw [intervalIntegral.integral_sub hf intervalIntegrable_const, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul, mul_comm ell A, Real.norm_eq_abs, abs_of_pos hell] at hnorm
    exact hnorm
  have hpos := mul_pos hA hell
  rw [show (∫ t in (0 : ℝ)..ell, f t) / (A * ell) - 1 =
    ((∫ t in (0 : ℝ)..ell, f t) - A * ell) / (A * ell) by field_simp]
  rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos, ← mul_assoc]
  exact hI

open private image_cycle_winding trace_eq_range from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Jordan
open Specs.YeChenExp.Jordan (imageTraversal)
open Specs.YeChenExp.Winding (turn)

/-- The absolute normal flux on a contour is the absolute argument increment
of the nonvanishing holomorphic function along that contour. -/
private theorem normal_flux_eq_winding {p : PiecewiseC1Path} (P : C1Partition p.path)
    {g : ℂ → ℂ} {Ω : Set ℂ} {σ : ℝ}
    (hclosed : p.IsClosed) (ha : p.path.a = 0) (hb : p.path.b = 1)
    (hg : HolomorphicOn Ω g) (htrace : p.trace ⊆ Ω)
    (hn : ∀ z ∈ p.trace, g z ≠ 0)
    (hgc : ContinuousOn g (range (affineTraversal p.path))) :
    (∑ j : Fin P.count, ∫ t in P.node j.castSucc..P.node j.succ,
      fderiv ℝ (fun z => -Real.log ‖g z‖) (p t)
        ((σ : ℂ) * (-Complex.I) * derivWithin p (P.pieceSet j) t)) =
      -σ * (2 * Real.pi) * (winding (imageTraversal (affineTraversal p.path) g hgc) 0 : ℝ) := by
  let q : ℂ → ℂ := fun z => deriv g z / g z
  have hqc : ContinuousOn q p.trace := by
    have hd : DifferentiableOn ℂ g Ω := fun z hz => (hg.2 z hz).differentiableWithinAt
    have hder : ContinuousOn (deriv g) Ω :=
      fun z hz => (hd.analyticAt (hg.1.mem_nhds hz)).deriv.continuousAt.continuousWithinAt
    exact (hder.mono htrace).div ((hd.continuousOn).mono htrace) hn
  have hcoeff : Specs.D12Complex.Ch09.LogarithmicDerivative.Objects.coefficient
      (sphereFinite ∘ fun z => g z - 0) = q := by
    have hscalar : scalarFinitePart (sphereFinite ∘ fun z => g z - 0) = g := by
      ext z
      simp [scalarFinitePart, finiteCoordinate_sphereFinite]
    unfold Specs.D12Complex.Ch09.LogarithmicDerivative.Objects.coefficient
    rw [hscalar]
    rfl
  have hw := image_cycle_winding hclosed ha hb hg htrace hn hgc
  rw [hcoeff, IndentedHalfDisk.pathCycle_integral,
    PiecewiseC1Path.integral_eq_partition p P q hqc] at hw
  have hturn : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero]
  have hw' := (div_eq_iff hturn).mp hw
  have hsum :
      (∑ j : Fin P.count, ∫ t in P.node j.castSucc..P.node j.succ,
        fderiv ℝ (fun z => -Real.log ‖g z‖) (p t)
          ((σ : ℂ) * (-Complex.I) * derivWithin p (P.pieceSet j) t)) =
        -σ * (P.integral q).im := by
    unfold C1Partition.integral
    change _ = -σ * Complex.imCLM (∑ j : Fin P.count,
      ∫ t in P.node j.castSucc..P.node j.succ, q (p t) * derivWithin p (P.pieceSet j) t)
    rw [map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hqint := P.piece_integrable q hqc j
    rw [← Complex.imCLM.intervalIntegral_comp_comm hqint, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    have hp' : p t ∈ p.trace := ⟨t, by
      rw [uIcc_of_le (P.piece_lt j).le] at ht
      exact P.piece_subset j ht, rfl⟩
    exact log_norm_rotated_derivative (hg.2 _ (htrace hp')) (hn _ hp')
  rw [hsum, hw']
  simp [Complex.mul_re, Complex.mul_im, Complex.intCast_re, Complex.intCast_im]
  ring

/-- If the normalized derivative and the upward tangent are close to their
limits, the normalized normal derivative, including arclength, is close to one. -/
private theorem normal_derivative_close {D : ℂ →L[ℝ] ℝ} {T : ℂ} {σ δ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hD : ‖D - σ • Complex.reCLM‖ ≤ δ) (hT : ‖T - Complex.I‖ ≤ δ) :
    |D ((σ : ℂ) * (-Complex.I) * T) - 1| ≤ 3 * δ := by
  let N := fun z : ℂ => (σ : ℂ) * (-Complex.I) * z
  have hnorm (z : ℂ) : ‖N z‖ = ‖z‖ := by
    rcases hσ with rfl | rfl <;> simp [N]
  have hni : (σ • Complex.reCLM) (N Complex.I) = 1 := by
    rcases hσ with rfl | rfl <;> simp [N]
  have hNsub : N T - N Complex.I = N (T - Complex.I) := by dsimp [N]; ring
  have hn : ‖N T‖ ≤ 2 := by
    rw [hnorm]
    have hh := norm_add_le (T - Complex.I) Complex.I
    rw [sub_add_cancel, Complex.norm_I] at hh
    linarith
  have happ := (D - σ • Complex.reCLM).le_opNorm (N T)
  have ha : |D (N T) - (σ • Complex.reCLM) (N T)| ≤ δ * 2 := by
    simpa only [sub_apply, Real.norm_eq_abs] using
      happ.trans (mul_le_mul hD hn (norm_nonneg _) hδ)
  have hparts : |(σ • Complex.reCLM) (N T) - 1| ≤ δ := by
    rw [← hni, ← map_sub, hNsub]
    have habs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
    simp only [smul_apply, smul_eq_mul, abs_mul, habs, one_mul,
      Complex.reCLM_apply]
    exact (Complex.abs_re_le_norm _).trans ((hnorm _).le.trans hT)
  exact (abs_sub_le (D (N T)) ((σ • Complex.reCLM) (N T)) 1).trans
    (by linarith)

open Specs.YeChenExp.JordanSides (RegularJordanLoop IsJordanSides)
open private trace_traversal from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.JordanSides

/-- A simple zero inside a Jordan contour gives absolute flux 2π. For a
positive inward flux the sign is then determined. -/
private theorem jordan_log_norm_flux {p : PiecewiseC1Path} (P : C1Partition p.path)
    {c : RegularJordanLoop} {D E Ω : Set ℂ} {g : ℂ → ℂ} {z₀ : ℂ} {σ : ℝ}
    (hclosed : p.IsClosed) (ha : p.path.a = 0) (hb : p.path.b = 1)
    (htraversal : affineTraversal p.path = c.traversal)
    (hside : IsJordanSides c D E) (hcl : closure D ⊆ Ω) (hg : HolomorphicOn Ω g)
    (hn : ∀ z ∈ c.trace, g z ≠ 0) (hσ : σ = 1 ∨ σ = -1)
    (hz₀ : z₀ ∈ D) (hzero : g z₀ = 0) (horder : analyticOrderNatAt g z₀ = 1)
    (hunique : ∀ z ∈ D, g z = 0 → z = z₀) :
    |∑ j : Fin P.count, ∫ t in P.node j.castSucc..P.node j.succ,
      fderiv ℝ (fun z => -Real.log ‖g z‖) (p t)
        ((σ : ℂ) * (-Complex.I) * derivWithin p (P.pieceSet j) t)| = 2 * Real.pi := by
  classical
  have htrace : p.trace = c.trace := by
    rw [trace_eq_range ha hb (γ := c.traversal) (fun t => by
      have ht := congrArg (fun η : Specs.YeChenExp.Winding.ComplexCurve => η t) htraversal
      simpa [affineTraversal, Specs.YeChenExp.Winding.affineTraversal, ha, hb] using ht)]
    exact trace_traversal c
  have hsub (z : ℂ) (hz : z ∈ p.trace) : z ∈ Ω := by
    rw [htrace, ← hside.frontier_inside] at hz
    exact hcl (frontier_subset_closure hz)
  have htraceRange : range c.traversal = c.trace := trace_traversal c
  have hgc : ContinuousOn g (range (affineTraversal p.path)) := by
    rw [htraversal, htraceRange, ← htrace]
    exact (show DifferentiableOn ℂ g Ω from
      fun z hz => (hg.2 z hz).differentiableWithinAt).continuousOn.mono hsub
  have he := normal_flux_eq_winding (σ := σ) P hclosed ha hb hg hsub (fun z hz => hn z (htrace ▸ hz)) hgc
  obtain ⟨k, hk, _, n, hcount, hwind⟩ := jordanArgumentPrinciple c D E Ω g 0 hside hcl hg hn
  obtain ⟨S, hS, _, hsum⟩ := hcount
  have heqS : S = {z₀} := by
    ext z
    rw [hS, Finset.mem_singleton]
    exact ⟨fun h => hunique z h.1 h.2, fun h => h.symm ▸ ⟨hz₀, hzero⟩⟩
  have hn1 : n = 1 := by simpa [heqS, horder] using hsum
  have hww : winding (imageTraversal (affineTraversal p.path) g hgc) 0 = k := by
    have hcgc : ContinuousOn g (range c.traversal) := htraversal ▸ hgc
    have himage : imageTraversal (affineTraversal p.path) g hgc = imageTraversal c.traversal g hcgc := by
      ext t
      change g (affineTraversal p.path t) = g (c.traversal t)
      rw [htraversal]
    rw [himage]
    change Specs.YeChenExp.Winding.winding (imageTraversal c.traversal g hcgc) 0 = k
    rw [hwind hcgc, hn1, Nat.cast_one, mul_one]
  rw [he, hww]
  rcases hσ with rfl | rfl <;> rcases hk with rfl | rfl <;>
    simp [abs_of_pos Real.pi_pos, abs_mul]

/-- Complex differentiability carries the rotated tangent, including its
length, to the rotated image tangent. -/
private theorem conformal_normal_derivative {G : ℂ → ℂ} {u : ℂ → ℝ}
    {z T : ℂ} {σ : ℝ} (hG : DifferentiableAt ℂ G z) (hu : DifferentiableAt ℝ u (G z)) :
    fderiv ℝ (u ∘ G) z ((σ : ℂ) * (-Complex.I) * T) =
      fderiv ℝ u (G z) ((σ : ℂ) * (-Complex.I) * (deriv G z * T)) := by
  rw [(hu.hasFDerivAt.comp z (hG.hasDerivAt.hasFDerivAt.restrictScalars ℝ)).fderiv]
  change fderiv ℝ u (G z) (((σ : ℂ) * (-Complex.I) * T) * deriv G z) = _
  congr 1
  ring

/-- Relative flux on one slice from the first-derivative approximation of the
normalized height and the approximation of the slice tangent. -/
private theorem relative_slice_flux {σ A ell δ : ℝ} {Z : ℝ → ℂ} {h : ℂ → ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hA : 0 < A) (hell : 0 < ell) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hI : IntervalIntegrable (fun t => fderiv ℝ h (Z t) ((σ : ℂ) * (-Complex.I) * deriv Z t))
      MeasureTheory.volume 0 ell)
    (hD : ∀ t ∈ Icc 0 ell, ‖fderiv ℝ (fun z => h z / A) (Z t) - σ • Complex.reCLM‖ ≤ δ)
    (hT : ∀ t ∈ Icc 0 ell, ‖deriv Z t - Complex.I‖ ≤ δ) :
    |sliceInwardFlux σ ell Z h / (A * ell) - 1| ≤ 3 * δ := by
  apply relative_slice_integral hA hell hI
  intro t ht
  have hnorm := normal_derivative_close hσ hδ hδ₁ (hD t ht) (hT t ht)
  let N := (σ : ℂ) * (-Complex.I) * deriv Z t
  have hd : fderiv ℝ (fun z => h z / A) (Z t) = A⁻¹ • fderiv ℝ h (Z t) := by
    simp only [div_eq_inv_mul]
    exact congrFun (fderiv_const_smul_field (𝕜 := ℝ) (f := h) A⁻¹) (Z t)
  change |fderiv ℝ (fun z => h z / A) (Z t) N - 1| ≤ 3 * δ at hnorm
  have hfrac : fderiv ℝ h (Z t) N / A - 1 = (fderiv ℝ h (Z t) N - A) / A := by
    field_simp
  rw [hd, smul_apply, smul_eq_mul, ← div_eq_inv_mul, hfrac,
    abs_div, abs_of_pos hA, div_le_iff₀ hA] at hnorm
  exact hnorm

/-- Once the slice tangents and the normalized height derivatives converge,
the Jordan contour's absolute flux determines the sign and total mass. -/
private theorem flux_limit_of_chart_estimates {ι : Type*} {l : Filter ι} {L : ι → ℕ}
    {A H : ι → ℝ} {ell : ι → ℕ → ℝ} {Z : ι → ℕ → ℝ → ℂ} {h : ι → ℕ → ℂ → ℝ}
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hpos : ∀ᶠ i in l, 0 < A i ∧ ∀ j < L i, 0 < ell i j)
    (hH : ∀ᶠ i in l, (∑ j ∈ Finset.range (L i), ell i j) = H i)
    (hint : ∀ᶠ i in l, ∀ j < L i, IntervalIntegrable
      (fun t => fderiv ℝ (h i j) (Z i j t) ((σ : ℂ) * (-Complex.I) * deriv (Z i j) t))
      MeasureTheory.volume 0 (ell i j))
    (hchart : ∀ δ > (0 : ℝ), ∀ᶠ i in l, ∀ j < L i, ∀ t ∈ Icc 0 (ell i j),
      ‖fderiv ℝ (fun z => h i j z / A i) (Z i j t) - σ • Complex.reCLM‖ ≤ δ ∧
      ‖deriv (Z i j) t - Complex.I‖ ≤ δ)
    (hdegree : ∀ᶠ i in l,
      |∑ j ∈ Finset.range (L i), sliceInwardFlux σ (ell i j) (Z i j) (h i j)| = 2 * Real.pi) :
    let F := fun i j => sliceInwardFlux σ (ell i j) (Z i j) (h i j)
    (∀ᶠ i in l, (∑ j ∈ Finset.range (L i), F i j) = 2 * Real.pi) ∧
    (∀ ε > (0 : ℝ), ∀ᶠ i in l, ∀ j < L i, |F i j / (A i * ell i j) - 1| < ε) ∧
    Tendsto (fun i => A i * H i) l (𝓝 (2 * Real.pi)) := by
  dsimp only
  have hrel (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ i in l, ∀ j < L i,
        |sliceInwardFlux σ (ell i j) (Z i j) (h i j) / (A i * ell i j) - 1| < ε := by
    let δ := min 1 (ε / 4)
    have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
    have hδ₁ : δ ≤ 1 := min_le_left ..
    have hδε : 3 * δ < ε := by linarith [min_le_right 1 (ε / 4)]
    filter_upwards [hpos, hint, hchart δ hδ] with i hp hi hc
    intro j hj
    exact (relative_slice_flux hσ hp.1 (hp.2 j hj) hδ.le hδ₁ (hi j hj)
      (fun t ht => (hc j hj t ht).1) (fun t ht => (hc j hj t ht).2)).trans_lt hδε
  have htot : ∀ᶠ i in l,
      (∑ j ∈ Finset.range (L i), sliceInwardFlux σ (ell i j) (Z i j) (h i j)) = 2 * Real.pi := by
    filter_upwards [hpos, hrel 1 zero_lt_one, hdegree] with i hp hr hd
    have hnonneg : 0 ≤ ∑ j ∈ Finset.range (L i), sliceInwardFlux σ (ell i j) (Z i j) (h i j) := by
      apply Finset.sum_nonneg
      intro j hj
      have hj' := Finset.mem_range.mp hj
      have hquot : 0 < sliceInwardFlux σ (ell i j) (Z i j) (h i j) / (A i * ell i j) := by
        linarith [(abs_lt.mp (hr j hj')).1]
      exact ((div_pos_iff_of_pos_right (mul_pos hp.1 (hp.2 j hj'))).mp hquot).le
    exact (abs_of_nonneg hnonneg).symm.trans hd
  exact ⟨htot, hrel, flux_sum_limit (mul_pos (by norm_num) Real.pi_pos) hpos (htot.and hH) hrel⟩

/-- Derivative of the affine chart profile in the normalization theorem. -/
private theorem fderiv_slice_profile {a x σ : ℝ} (z : ℂ) :
    fderiv ℝ (fun w => a * inwardDistance x σ w) z = (a * σ) • Complex.reCLM := by
  unfold inwardDistance
  have h : HasFDerivAt Complex.reCLM Complex.reCLM z := Complex.reCLM.hasFDerivAt
  have he : (fun w : ℂ => a * (σ * (w.re - x))) =
      (a * σ) • (fun w : ℂ => Complex.reCLM w - x) := by
    funext w
    change a * (σ * (w.re - x)) = (a * σ) * (w.re - x)
    ring
  rw [he]
  exact ((h.sub_const x).const_smul (a * σ)).fderiv

open private inverse_at_center inverse_ne_zero from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Green

/-- The Green flux through a regular inner Jordan loop has magnitude 2π
when the region it encloses contains the pole. -/
private theorem jordan_green_flux {p : PiecewiseC1Path} (P : C1Partition p.path)
    {c : RegularJordanLoop} {D E Ω : Set ℂ} {z₀ : ℂ} {σ : ℝ}
    (hclosed : p.IsClosed) (ha : p.path.a = 0) (hb : p.path.b = 1)
    (htraversal : affineTraversal p.path = c.traversal)
    (hside : IsJordanSides c D E) (hcl : closure D ⊆ Ω)
    (hΩ : IsRiemannComponent Ω z₀) (hcomp : connectedComponentIn Ω z₀ = Ω)
    (hσ : σ = 1 ∨ σ = -1) (hz₀ : z₀ ∈ D) :
    |∑ j : Fin P.count, ∫ t in P.node j.castSucc..P.node j.succ,
      fderiv ℝ (planeGreen Ω z₀) (p t)
        ((σ : ℂ) * (-Complex.I) * derivWithin p (P.pieceSet j) t)| = 2 * Real.pi := by
  obtain ⟨_, hp, h0, _⟩ := normalized_riemann_pair hΩ
  let φ := (normalizedRiemannPair Ω z₀).2
  have hφ0 := inverse_at_center hp h0
  have hφ := hp.2.1
  rw [hcomp] at hφ
  have hinj : InjOn φ Ω := by
    rw [← hcomp]
    exact hp.2.2.2.2.2.injOn
  have hne (z : ℂ) (hz : z ∈ c.trace) : z ≠ z₀ := by
    rw [← hside.frontier_inside, frontier, hside.open_inside.interior_eq] at hz
    rintro rfl
    exact hz.2 hz₀
  have hin (z : ℂ) (hz : z ∈ c.trace) : z ∈ Ω :=
    hcl (frontier_subset_closure (hside.frontier_inside ▸ hz))
  have hnonzero (z : ℂ) (hz : z ∈ c.trace) : φ z ≠ 0 :=
    inverse_ne_zero hp h0 (by rw [hcomp]; exact hin z hz) (hne z hz)
  have hzΩ := hcl (subset_closure hz₀)
  have hder := UnivalentHolomorphicInverse.injective_holomorphic_deriv_ne_zero Ω φ
    ⟨⟨z₀, hzΩ⟩, hΩ.1, hcomp ▸ isPreconnected_connectedComponentIn⟩ hφ hinj z₀ hzΩ
  have han : AnalyticAt ℂ φ z₀ := by
    have hd : DifferentiableOn ℂ φ Ω := fun z hz => (hφ.2 z hz).differentiableWithinAt
    exact hd.analyticAt (hΩ.1.mem_nhds hzΩ)
  have horder : analyticOrderNatAt φ z₀ = 1 := by
    simp [analyticOrderNatAt, han.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hφ0 hder]
  have hresult := jordan_log_norm_flux (σ := σ) P hclosed ha hb htraversal hside hcl hφ hnonzero
    hσ hz₀ hφ0 horder (fun z hz he => hinj (hcl (subset_closure hz)) hzΩ (he.trans hφ0.symm))
  convert hresult using 2
  apply Finset.sum_congr rfl
  intro j _
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le (P.piece_lt j).le] at ht
  have ht' : t ∈ Icc (0 : ℝ) 1 := by simpa only [ha, hb] using P.piece_subset j ht
  have hpoint : p t ∈ c.trace := by
    have htEq := congrArg (fun η : Specs.YeChenExp.Winding.ComplexCurve => η ⟨t, ht'⟩) htraversal
    have htEq' : p t = c.traversal ⟨t, ht'⟩ := by
      simpa [affineTraversal, Specs.YeChenExp.Winding.affineTraversal, ha, hb] using htEq
    rw [htEq']
    rw [← (show range c.traversal = c.trace from trace_traversal c)]
    exact ⟨⟨t, ht'⟩, rfl⟩
  have hnh : Ω \ {z₀} ∈ 𝓝 (p t) :=
    (hΩ.1.sdiff isClosed_singleton).mem_nhds ⟨hin _ hpoint, hne _ hpoint⟩
  have heq : planeGreen Ω z₀ =ᶠ[𝓝 (p t)] fun z => -Real.log ‖φ z‖ := by
    filter_upwards [hnh] with z hz
    exact planeGreen_eq_riemann hΩ hp h0 (by rw [hcomp]; exact hz.1) hz.2
  change fderiv ℝ (planeGreen Ω z₀) (p t) _ = fderiv ℝ (fun z => -Real.log ‖φ z‖) (p t) _
  rw [heq.fderiv_eq]

/-- Identifying one arc of the Jordan traversal with the corresponding slice
changes its contour flux into the integral in the slice coordinates. -/
private theorem contour_piece_eq_slice_flux {p : ComplexPath} (P : C1Partition p)
    (j : Fin P.count) {H B ell σ : ℝ} {Z : ℝ → ℂ} {Ξ : ℂ → ℂ} {h : ℂ → ℝ}
    (hH : 0 < H) (hleft : H * P.node j.castSucc - B = 0)
    (hright : H * P.node j.succ - B = ell)
    (heq : EqOn p (fun t => Ξ (Z (H * t - B))) (P.pieceSet j))
    (hZ : ∀ v ∈ Ioo 0 ell, DifferentiableAt ℝ Z v)
    (hΞ : ∀ v ∈ Ioo 0 ell, DifferentiableAt ℂ Ξ (Z v))
    (hh : ∀ v ∈ Ioo 0 ell, DifferentiableAt ℝ h (Ξ (Z v))) :
    (∫ t in P.node j.castSucc..P.node j.succ,
      fderiv ℝ h (p t) ((σ : ℂ) * (-Complex.I) * derivWithin p (P.pieceSet j) t)) =
      sliceInwardFlux σ ell Z (h ∘ Ξ) := by
  let F := fun v => fderiv ℝ (h ∘ Ξ) (Z v) ((σ : ℂ) * (-Complex.I) * deriv Z v)
  calc
    _ = ∫ t in P.node j.castSucc..P.node j.succ, H * F (H * t - B) := by
      apply intervalIntegral.integral_congr_Ioo_of_le (P.piece_lt j).le
      intro t ht
      let v := H * t - B
      have hv : v ∈ Ioo 0 ell := by
        rw [← hleft, ← hright]
        exact ⟨sub_lt_sub_right (mul_lt_mul_of_pos_left ht.1 hH) _,
          sub_lt_sub_right (mul_lt_mul_of_pos_left ht.2 hH) _⟩
      have hdv : HasDerivAt (fun t => H * t - B) H t :=
        (hasDerivAt_const_mul H).sub_const B
      have hR : HasDerivAt (fun t => Ξ (Z (H * t - B)))
          (H • (deriv Ξ (Z v) * deriv Z v)) t := by
        have hcomp : HasDerivAt (Ξ ∘ Z) (deriv Ξ (Z v) * deriv Z v) v := by
          convert ((hΞ v hv).hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt v
              (hZ v hv).hasDerivAt using 1
          change deriv Ξ (Z v) * deriv Z v = deriv Z v * deriv Ξ (Z v)
          exact mul_comm _ _
        exact hcomp.scomp t hdv
      have hn : P.pieceSet j ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
      have hdp : derivWithin p (P.pieceSet j) t = H • (deriv Ξ (Z v) * deriv Z v) := by
        have hev : p =ᶠ[𝓝 t] fun t => Ξ (Z (H * t - B)) := by
          filter_upwards [hn] with s hs using heq hs
        rw [derivWithin_of_mem_nhds hn, hev.deriv_eq, hR.deriv]
      change fderiv ℝ h (p t) ((σ : ℂ) * (-Complex.I) * derivWithin p (P.pieceSet j) t)
        = H * F v
      rw [heq ⟨ht.1.le, ht.2.le⟩, hdp]
      change fderiv ℝ h (Ξ (Z v)) ((σ : ℂ) * (-Complex.I) * (H • (deriv Ξ (Z v) * deriv Z v)))
        = H * F v
      rw [mul_smul_comm, map_smul]
      dsimp only [F]
      rw [conformal_normal_derivative (hΞ v hv) (hh v hv), smul_eq_mul]
    _ = sliceInwardFlux σ ell Z (h ∘ Ξ) := by
      rw [intervalIntegral.integral_const_mul]
      change H • (∫ t in P.node j.castSucc..P.node j.succ, F (H * t - B)) = _
      rw [intervalIntegral.smul_integral_comp_mul_sub, hleft, hright]
      rfl

end YeChenExp

namespace YeChenExp

open Filter Set Function
open Specs.YeChenExp.CReturnDef (ReturnData ReturnConverges ReturnChartFamily ReturnOverlap)
open private compact_in_rectangle rectangle_compact rectangle_convex from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CReturnTimes
open private intervalExhaustion diagonalChoice from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CNesting

/-- Restricting each chart to a growing compact set preserves the return data. -/
private theorem returnData_of_local_eq {ι : Type} {l : Ultrafilter ι} {f : ℂ → ℂ}
    {I : Set ℝ} {chart chart' : ι → ℂ → ℂ} {p q : ι → ℕ} {a b : ℝ}
    (hd : ReturnData l f I chart p q a b)
    (heq : ∀ K : Set ℂ, IsCompact K → K ⊆ returnStrip I →
      ∀ᶠ i in l.toFilter, EqOn (chart' i) (chart i) K) :
    ReturnData l f I chart' p q a b := by
  obtain ⟨hf, hfne, hopen, hne, hord, ha, hb, hpos, hc, hp, hq, hov⟩ := hd
  have hc' : ReturnChartFamily l.toFilter (returnStrip I) chart' := by
    intro x₀ x₁ y₀ y₁ hR
    obtain ⟨s, t, d, e, hS, hRS⟩ :=
      compact_in_rectangle hopen hord (rectangle_compact x₀ x₁ y₀ y₁) hR
    filter_upwards [hc s t d e hS, heq _ (rectangle_compact s t d e) hS] with i
      ⟨W, hW, hWun⟩ hEq
    refine ⟨interior (returnRectangle s t d e), hRS, ⟨isOpen_interior, ?_⟩, ?_⟩
    · intro z hz
      have he : chart i =ᶠ[𝓝 z] chart' i := by
        filter_upwards [isOpen_interior.mem_nhds hz] with w hw using (hEq (interior_subset hw)).symm
      exact (hWun.1.2 z (hW (interior_subset hz))).congr_of_eventuallyEq he.symm
    · intro z hz w hw hzEq
      exact hWun.2 (hW (interior_subset hz)) (hW (interior_subset hw))
        ((hEq (interior_subset hz)).symm.trans (hzEq.trans (hEq (interior_subset hw))))
  have htransfer {u : ι → ℕ} {c : ℝ}
      (h : ReturnConverges l.toFilter (returnStrip I) f chart u c) :
      ReturnConverges l.toFilter (returnStrip I) f chart' u c := by
    intro K hK hKS
    obtain ⟨s, t, d, e, hR, hKR, hmap, hdom, hlim⟩ := h hK hKS
    let R := returnRectangle s t d e
    have he : ∀ᶠ i in l.toFilter, K ⊆ returnMapDomain f (chart' i) (interior R) (u i) ∧
        EqOn (returnMap f (chart' i) (interior R) (u i))
          (returnMap f (chart i) (interior R) (u i)) K := by
      filter_upwards [hdom, heq R (rectangle_compact s t d e) hR, hc' s t d e hR]
        with i hdi hEi ⟨W, hW, hWinj⟩
      have hin (z : ℂ) (hz : z ∈ K) :
          returnMap f (chart i) (interior R) (u i) z ∈ interior R ∧
          chart' i (returnMap f (chart i) (interior R) (u i) z) =
            (f^[u i]) (chart' i z) := by
        obtain ⟨hmem, hm⟩ := returnMap_spec (hdi hz)
        refine ⟨hmem, ?_⟩
        rw [hEi (interior_subset hmem), hm, hEi (interior_subset (hKR hz))]
      refine ⟨fun z hz => ⟨hKR hz, _, (hin z hz).1, (hin z hz).2⟩, ?_⟩
      intro z hz
      exact returnMap_eq_of_eq (hWinj.2.mono (interior_subset.trans hW))
        (hin z hz).1 (hin z hz).2
    refine ⟨s, t, d, e, hR, hKR, hmap, he.mono fun _ h => h.1, ?_⟩
    rw [Metric.tendstoUniformlyOn_iff] at hlim ⊢
    intro ε hε
    filter_upwards [hlim ε hε, he] with i hi hei z hz
    change dist (z + (c : ℂ) * Complex.I) (returnMap f (chart' i) (interior R) (u i) z) < ε
    rw [hei.2 hz]
    exact hi z hz
  refine ⟨hf, hfne, hopen, hne, hord, ha, hb, hpos, hc', htransfer hp, htransfer hq, ?_⟩
  intro K hK hKS
  obtain ⟨B, hB⟩ := hov hK hKS
  refine ⟨B, fun ε hε => ?_⟩
  filter_upwards [hB ε hε, heq K hK hKS] with i hi hei
  intro u v Z W hu hv hZ hW hZW
  rw [hei hZ, hei hW] at hZW
  exact hi u v Z W hu hv hZ hW hZW

/-- Closed chart rectangles can be chosen to exhaust the strip along the
filter, with simultaneous univalence through all slice times. -/
private theorem exhausting_chart_rectangles {ι : Type} {l : Ultrafilter ι} {f : ℂ → ℂ}
    {I : Set ℝ} {chart : ι → ℂ → ℂ} {p q : ι → ℕ} {a b : ℝ}
    (hd : ReturnData l f I chart p q a b) :
    ∃ K : ι → Set ℂ,
      (∀ i, IsClosed (K i) ∧ Convex ℝ (K i)) ∧
      (∀ S : Set ℂ, IsCompact S → S ⊆ returnStrip I →
        ∀ᶠ i in l.toFilter, S ⊆ interior (K i)) ∧
      ∀ᶠ i in l.toFilter, ∀ u ≤ returnTime (p i) (q i), ∃ U : Set ℂ, K i ⊆ U ∧
        Specs.YeChenExp.Base.UnivalentOn U (fun z => (f^[u]) (chart i z)) := by
  obtain ⟨hf, hfne, hopen, hne, hord, ha, hb, hpos, hc, hp, hq, hov⟩ := hd
  obtain ⟨lo, hi, hI, hcover⟩ := intervalExhaustion hopen hne hord
  let box (n : ℕ) := returnRectangle (lo n) (hi n) (-(n : ℝ)) n
  let good (n : ℕ) (i : ι) := ∀ u ≤ returnTime (p i) (q i), ∃ U : Set ℂ, box n ⊆ U ∧
    Specs.YeChenExp.Base.UnivalentOn U (fun z => (f^[u]) (chart i z))
  have hgood (n : ℕ) : ∀ᶠ i in l.toFilter, good n i := by
    have hbox : box n ⊆ returnStrip I := fun _ hz => (hI n).2 hz.1
    filter_upwards [returnIterates_univalent l f I chart p q a b hf hopen hord hc hp hq 1
      zero_lt_one (lo n) (hi n) (-(n : ℝ)) n hbox] with i ⟨U, hU, hiU⟩ u hu
    exact ⟨U, hU, hiU u (by simpa using (Nat.cast_le.mpr hu : (u : ℝ) ≤ _))⟩
  have hL := returnSliceCount_tendsto l f I chart p q a b hopen hne hord ha hb hpos hc hp hq
  obtain ⟨level, hlevel, hsel⟩ := diagonalChoice hL hgood
  refine ⟨fun i => box (level i), fun i => ⟨(rectangle_compact ..).isClosed, rectangle_convex ..⟩,
    ?_, hsel⟩
  intro S hS hSI
  obtain ⟨x₀, x₁, y₀, y₁, hR, hSR⟩ := compact_in_rectangle hopen hord hS hSI
  rcases S.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · exact Eventually.of_forall fun _ => empty_subset _
  have hz := interior_subset (hSR hz₀)
  have hIR : IsAnnulusInterval I x₀ x₁ :=
    ⟨hz.1.1.trans hz.1.2, fun x h => hR (show (⟨x, z₀.im⟩ : ℂ) ∈
      returnRectangle x₀ x₁ y₀ y₁ from ⟨h, hz.2⟩)⟩
  obtain ⟨n, hn⟩ := hcover hIR
  obtain ⟨m, hm⟩ := exists_nat_gt (max (-y₀) y₁)
  filter_upwards [tendsto_atTop.mp hlevel n, tendsto_atTop.mp hlevel m] with i hni hmi
  apply hSR.trans
  apply interior_mono
  intro z hz
  have hmr : (m : ℝ) ≤ level i := by exact_mod_cast hmi
  have hmy₀ := (le_max_left (-y₀) y₁).trans hm.le
  have hmy₁ := (le_max_right (-y₀) y₁).trans hm.le
  exact ⟨hn _ hni hz.1, by constructor <;> linarith [hz.2.1, hz.2.2]⟩

end YeChenExp

namespace YeChenExp

open Filter Set Function
open private annulusBaseHeight_full annulusSliceHeight_pos from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CSlices
open private strictMono_annulusBaseHeight_nat from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CAnnulusDef
open private eq_of_circle_eq from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CAnnulus

private def cutOffChart (K : Set ℂ) (chart : ℂ → ℂ) : ℂ → ℂ := fun z =>
  open Classical in if z ∈ K then chart z else 0

/-- An arc that stays injective after the cutoff must stay in the closed chart
set, including its endpoint by continuity of the parameter segment. -/
private theorem slice_stays_in_chart {K : Set ℂ} {Z : ℝ → ℂ} {g : ℂ → ℂ} {d : ℂ} {ell : ℝ}
    (hK : IsClosed K) (hZ : Continuous Z) (hell : 0 < ell)
    (hd : ∀ z ∉ K, g z = d)
    (h : InjOn (g ∘ Z) (Ico 0 ell)) : MapsTo Z (Icc 0 ell) K := by
  have hm : MapsTo Z (Ioo 0 ell) K := by
    intro t ht
    by_contra hnt
    have hnh : {s : ℝ | Z s ∉ K ∧ s ∈ Ioo 0 ell} ∈ 𝓝 t :=
      ((hK.isOpen_compl.preimage hZ).inter isOpen_Ioo).mem_nhds ⟨hnt, ht⟩
    have hex : ∀ᶠ s in 𝓝[≠] t, (Z s ∉ K ∧ s ∈ Ioo 0 ell) ∧ s ≠ t :=
      (show ∀ᶠ s in 𝓝[≠] t, Z s ∉ K ∧ s ∈ Ioo 0 ell from
        mem_nhdsWithin_of_mem_nhds hnh).and self_mem_nhdsWithin
    obtain ⟨s, ⟨hs, hsI⟩, hst⟩ := hex.exists
    exact hst (h (Ioo_subset_Ico_self hsI) (Ioo_subset_Ico_self ht) (by
      show g (Z s) = g (Z t)
      rw [hd _ hs, hd _ hnt]))
  have hclosure := closure_minimal hm (hK.preimage hZ)
  rw [closure_Ioo hell.ne] at hclosure
  exact hclosure

/-- The half-open slice formula at arbitrary height measured from slice j. -/
private theorem annulusPhi_slice_parameter {f chart : ℂ → ℂ} {U V : Set ℂ}
    {p q j : ℕ} {a b x v : ℝ} (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) (hb : 0 < b)
    (hj : j < returnSliceCount p q)
    (hv : v ∈ Ico 0 (annulusSliceHeight p q a b j)) :
    annulusPhi f chart U V p q a b x
        (↑(annulusBaseHeight p q a b j + v) : AddCircle (returnHeight p q a b)) =
      annulusSliceMap f chart U V p q a b j x v := by
  have hmono := strictMono_annulusBaseHeight_nat (p := p) (q := q) ha hb
  have hzero := annulusBaseHeight_zero p q a b
  have hfull := annulusBaseHeight_full hp hq a b
  have hH : 0 < returnHeight p q a b := by
    rw [← hfull, ← hzero]
    exact hmono (Nat.zero_lt_of_lt hj)
  have hstep := annulusBaseHeight_succ p q a b j
  have hlow : 0 ≤ annulusBaseHeight p q a b j := hzero ▸ hmono.monotone (Nat.zero_le j)
  have hup : annulusBaseHeight p q a b ((j : ℤ) + 1) ≤ returnHeight p q a b := by
    rw [← hfull, ← Nat.cast_succ]
    exact hmono.monotone (Nat.succ_le_of_lt hj)
  have hnext : annulusBaseHeight p q a b j + v < annulusBaseHeight p q a b ((j : ℤ) + 1) := by
    linarith [hv.2]
  have h := annulusPhi_on_slice (f := f) (chart := chart) (U := U) (V := V)
    (x := x) (j := j) ha hb hH hj
    ⟨add_nonneg hlow hv.1, hnext.trans_le hup⟩
    ⟨le_add_of_nonneg_right hv.1, hnext⟩
  simpa only [add_sub_cancel_left] using h

private theorem annulusPhi_at_seam {f chart : ℂ → ℂ} {U V : Set ℂ}
    {p q j : ℕ} {a b x : ℝ} (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) (hb : 0 < b)
    (hj : j ≤ returnSliceCount p q) (hL : 0 < returnSliceCount p q) :
    annulusPhi f chart U V p q a b x
        (↑(annulusBaseHeight p q a b j) : AddCircle (returnHeight p q a b)) =
      annulusIterateChart f chart p q j x := by
  have hZ (k : ℕ) : annulusSliceMap f chart U V p q a b k x 0 =
      annulusIterateChart f chart p q k x := by
    simp [annulusSliceMap, Specs.YeChenExp.CAnnulusDef.annulusSliceMap,
      Specs.YeChenExp.CAnnulusDef.annulusSliceCoordinate]
  have hlt (k : ℕ) (hk : k < returnSliceCount p q) :
      annulusPhi f chart U V p q a b x
        (↑(annulusBaseHeight p q a b k) : AddCircle (returnHeight p q a b)) =
      annulusIterateChart f chart p q k x := by
    simpa only [add_zero, hZ] using annulusPhi_slice_parameter
      (f := f) (chart := chart) (U := U) (V := V) (x := x) hp hq ha hb hk
      (v := 0) ⟨le_rfl, annulusSliceHeight_pos ha hb _⟩
  rcases lt_or_eq_of_le hj with h | rfl
  · exact hlt j h
  · rw [annulusBaseHeight_full hp hq, AddCircle.coe_period]
    have hzero := hlt 0 hL
    rw [Int.natCast_zero, annulusBaseHeight_zero, AddCircle.coe_zero] at hzero
    rw [hzero]
    have hper := (annulusSlice_periodic hp hq f chart U V a b).1 0
    simpa only [zero_add] using congrFun hper.symm (x : ℂ)

/-- The endpoint of a cutoff slice is forced by its outgoing seam. -/
private theorem cutoff_transition_eq {f chart : ℂ → ℂ} {U V : Set ℂ}
    {p q j : ℕ} {a b x : ℝ} {K : Set ℂ} {z : ℂ}
    (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) (hb : 0 < b)
    (hj : j < returnSliceCount p q) (hK : IsClosed K)
    (hx : (x : ℂ) ∈ K) (hz : z ∈ K)
    (hF : ContinuousOn (annulusIterateChart f chart p q j) K)
    (hInj : InjOn (annulusIterateChart f chart p q j) K)
    (hseam : annulusIterateChart f chart p q j z = annulusIterateChart f chart p q ((j : ℤ) + 1) x)
    (hcont : Continuous (annulusPhi f (cutOffChart K chart) U V p q a b x))
    (hinj : Injective (annulusPhi f (cutOffChart K chart) U V p q a b x)) :
    annulusTransition f (cutOffChart K chart) U V p q j x = z := by
  let ell := annulusSliceHeight p q a b j
  let B := annulusBaseHeight p q a b j
  let H := returnHeight p q a b
  let A := annulusPhi f (cutOffChart K chart) U V p q a b x
  let C := annulusTransition f (cutOffChart K chart) U V p q j x
  let Z : ℝ → ℂ := fun v => (x : ℂ) + ((v / ell : ℝ) : ℂ) * (C - x)
  let G := annulusIterateChart f chart p q j
  let P : ℝ → ℂ := fun v => A (↑(B + v) : AddCircle H)
  have hZ : Continuous Z := by dsimp [Z]; fun_prop
  have hP : Continuous P :=
    hcont.comp ((AddCircle.continuous_mk' H).comp (continuous_const.add continuous_id))
  have hell : 0 < ell := annulusSliceHeight_pos ha hb _
  have hL : 0 < returnSliceCount p q := Nat.zero_lt_of_lt hj
  have hH : 0 < H := by
    dsimp [H]
    rw [← annulusBaseHeight_full hp hq, ← annulusBaseHeight_zero p q a b]
    exact strictMono_annulusBaseHeight_nat ha hb hL
  let : Fact (0 < H) := ⟨hH⟩
  let G' := annulusIterateChart f (cutOffChart K chart) p q j
  have hformula (v : ℝ) (hv : v ∈ Ico 0 ell) : P v = G' (Z v) :=
    annulusPhi_slice_parameter hp hq ha hb hj hv
  have hstep : annulusBaseHeight p q a b ((j : ℤ) + 1) = B + ell := by
    have h := annulusBaseHeight_succ p q a b (j : ℤ)
    linarith only [h]
  have hmono := strictMono_annulusBaseHeight_nat (p := p) (q := q) ha hb
  have hBell : B + ell ≤ H := by
    rw [← hstep, ← Nat.cast_succ, show H = returnHeight p q a b from rfl,
      ← annulusBaseHeight_full hp hq]
    exact hmono.monotone (Nat.succ_le_of_lt hj)
  have hB : 0 ≤ B := by
    dsimp [B]
    rw [← annulusBaseHeight_zero p q a b]
    exact hmono.monotone (Nat.zero_le j)
  have hPi : InjOn P (Ico 0 ell) := by
    intro s hs t ht he
    have hc : (↑(B + s) : AddCircle H) = ↑(B + t) := hinj he
    have hab : |B + s - (B + t)| < H := abs_lt.mpr ⟨by linarith [hs.1, ht.2],
      by linarith [hs.2, ht.1]⟩
    linarith only [eq_of_circle_eq hc hab]
  have hmap : MapsTo Z (Icc 0 ell) K := by
    apply slice_stays_in_chart hK hZ hell (g := G') (d := (f^[annulusTime p q j]) 0)
    · intro w hw
      change (f^[annulusTime p q j]) (cutOffChart K chart w) = _
      rw [cutOffChart, ite_eq_right hw]
    · intro s hs t ht hst
      apply hPi hs ht
      rwa [hformula s hs, hformula t ht]
  have hZell : Z ell = C := by
    change (x : ℂ) + ((ell / ell : ℝ) : ℂ) * (C - x) = C
    rw [div_self hell.ne', Complex.ofReal_one, one_mul]
    abel
  have hclosed : EqOn P (G ∘ Z) (Icc 0 ell) := by
    apply Set.EqOn.of_subset_closure (s := Ico 0 ell) _ hP.continuousOn
      (hF.comp hZ.continuousOn hmap) Ico_subset_Icc_self
    · rw [closure_Ico hell.ne]
    · intro v hv
      rw [hformula v hv]
      change (f^[annulusTime p q j]) (cutOffChart K chart (Z v)) =
        (f^[annulusTime p q j]) (chart (Z v))
      rw [cutOffChart, ite_eq_left (hmap (Ico_subset_Icc_self hv))]
  have hend := hclosed (show ell ∈ Icc 0 ell from ⟨hell.le, le_rfl⟩)
  change A (↑(B + ell) : AddCircle H) = G (Z ell) at hend
  rw [hZell, ← hstep, ← Nat.cast_succ] at hend
  have hseam' := annulusPhi_at_seam (f := f) (chart := cutOffChart K chart)
    (U := U) (V := V) (x := x) hp hq ha hb (Nat.succ_le_of_lt hj) hL
  rw [show (annulusIterateChart f (cutOffChart K chart) p q (↑(j + 1) : ℤ) x) =
      annulusIterateChart f chart p q (↑(j + 1) : ℤ) x from by
        unfold annulusIterateChart Specs.YeChenExp.CAnnulusDef.annulusIterateChart
        rw [cutOffChart, ite_eq_left hx]] at hseam'
  change C = z
  have hCm : C ∈ K := by rw [← hZell]; exact hmap ⟨hell.le, le_rfl⟩
  apply hInj hCm hz
  change G C = _
  rw [← hend]
  exact hseam'.trans (by simpa [Nat.cast_succ] using hseam.symm)

end YeChenExp

namespace YeChenExp

open Filter Set Function
open Specs.YeChenExp.CReturnDef (ReturnData)
open private intervalExhaustion diagonalChoice from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CNesting
open private annulusSliceHeight_pos annulusTime_lt from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CSlices

private def SliceCoordinatesOn {f chart : ℂ → ℂ} {p q : ℕ} {a b : ℝ}
    (U V : Set ℂ) (s t e : ℝ) : Prop :=
  ∀ (j : ℤ) (x : ℝ), x ∈ Icc s t →
    let Z := annulusSliceCoordinate f chart U V p q a b j x
    let Ξ := annulusIterateChart f chart p q
    (Ξ j (annulusTransition f chart U V p q j x) = Ξ (j + 1) x) ∧
    ∀ v ∈ Icc 0 (annulusSliceHeight p q a b j),
      ‖Z v - ((x : ℂ) + (v : ℂ) * Complex.I)‖ < e ∧
      ‖deriv Z v - Complex.I‖ < e ∧
      annulusPhi f chart U V p q a b x
        (↑(annulusBaseHeight p q a b j + v) : AddCircle (returnHeight p q a b)) =
          Ξ j (Z v)

/-- Choose the actual return branches on an exhaustion, retaining the slice
approximation and closed-slice formula on each fixed section interval. -/
private theorem choose_slice_coordinates {ι : Type} {l : Ultrafilter ι} {f : ℂ → ℂ}
    {I : Set ℝ} {chart : ι → ℂ → ℂ} {p q : ι → ℕ} {a b : ℝ}
    (hd : ReturnData l f I chart p q a b) :
    ∃ U V : ι → Set ℂ, ∀ s t, IsAnnulusInterval I s t → ∀ e > (0 : ℝ),
      ∀ᶠ i in l.toFilter, SliceCoordinatesOn (f := f) (chart := chart i)
        (p := p i) (q := q i) (a := a) (b := b) (U i) (V i) s t e := by
  obtain ⟨hf, hfne, hopen, hne, hord, ha, hb, hpos, hc, hp, hq, hov⟩ := hd
  obtain ⟨lo, hi, hI, hcover⟩ := intervalExhaustion hopen hne hord
  have hd' : ReturnData l f I chart p q a b :=
    ⟨hf, hfne, hopen, hne, hord, ha, hb, hpos, hc, hp, hq, hov⟩
  choose U V hest hseam using fun n => annulusSlices hd' (hI n)
  let good (n : ℕ) (i : ι) := SliceCoordinatesOn (f := f) (chart := chart i)
    (p := p i) (q := q i) (a := a) (b := b) (U n i) (V n i) (lo n) (hi n) (1 / (n + 1 : ℝ))
  have hgood (n : ℕ) : ∀ᶠ i in l.toFilter, good n i := by
    filter_upwards [hest n (1 / (n + 1 : ℝ)) (by positivity), hseam n] with i he hs
    intro j x hx
    have hs' := hs.2 j x hx
    refine ⟨?_, fun v hv => ⟨(he j x hx v hv).1, (he j x hx v hv).2.2.1, (hs'.1 v hv)⟩⟩
    exact Filter.EventuallyEq.eq_of_nhds hs'.2.1
  have hL := returnSliceCount_tendsto l f I chart p q a b hopen hne hord ha hb hpos hc hp hq
  obtain ⟨level, hlevel, hsel⟩ := diagonalChoice hL hgood
  refine ⟨fun i => U (level i) i, fun i => V (level i) i, ?_⟩
  intro s t hst e he
  obtain ⟨n, hn⟩ := hcover hst
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / e)
  filter_upwards [hsel, tendsto_atTop.mp hlevel n, tendsto_atTop.mp hlevel m] with i hi hni hmi
  have hm' : (m : ℝ) ≤ level i := by exact_mod_cast hmi
  have hsmall : 1 / ((level i : ℝ) + 1) < e := by
    apply (div_lt_iff₀ (by positivity)).mpr
    have := (div_lt_iff₀ he).mp (hm.trans_le hm')
    nlinarith
  intro j x hx
  have hj := hi j x (hn (level i) hni hx)
  exact ⟨hj.1, fun v hv => ⟨(hj.2 v hv).1.trans hsmall, (hj.2 v hv).2.1.trans hsmall,
    (hj.2 v hv).2.2⟩⟩

open private compact_in_rectangle rectangle_compact from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CReturnTimes

private theorem slice_in_fixed_rectangle {s t a b : ℝ} {I : Set ℝ} (hs : IsAnnulusInterval I s t)
    (hIo : IsOpen I) (hord : I.OrdConnected) :
    ∃ R : Set ℂ, IsCompact R ∧ R ⊆ returnStrip I ∧
      ∃ e > (0 : ℝ), (∀ x ∈ Icc s t, (x : ℂ) ∈ R) ∧
        (∀ (x v : ℝ) (w : ℂ), x ∈ Icc s t → v ∈ Icc 0 (max 0 (max a b)) →
          ‖w - ((x : ℂ) + (v : ℂ) * Complex.I)‖ < e → w ∈ R) := by
  let S := returnRectangle s t 0 (max 0 (max a b))
  have hS : IsCompact S := rectangle_compact ..
  have hSI : S ⊆ returnStrip I := fun _ hz => hs.2 hz.1
  obtain ⟨s', t', d', e', hR, hSR⟩ := compact_in_rectangle hIo hord hS hSI
  let R := returnRectangle s' t' d' e'
  obtain ⟨e, he, heR⟩ := hS.exists_thickening_subset_open isOpen_interior hSR
  refine ⟨R, rectangle_compact .., hR, e, he, ?_, ?_⟩
  · intro x hx
    exact interior_subset (hSR (show (x : ℂ) ∈ S from by
      exact ⟨by simpa using hx, by simp⟩))
  · intro x v w hx hv hh
    have hz : ((x : ℂ) + (v : ℂ) * Complex.I) ∈ S := by
      exact ⟨by simpa [Complex.add_re, Complex.mul_re] using hx,
        by simpa [Complex.add_im, Complex.mul_im] using hv⟩
    exact interior_subset (heR (Metric.mem_thickening_iff.mpr
      ⟨_, hz, by simpa [dist_eq_norm] using hh⟩))

end YeChenExp

namespace YeChenExp

open Filter Set Function
open Specs.YeChenExp.CReturnDef (ReturnData)
open Specs.YeChenExp.CNesting (AnnulusNestingOn)
open private annulusSliceHeight_pos annulusTime_lt from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CSlices

/-- Equality of half-open slice maps determines the glued section. -/
private theorem annulusPhi_eq_of_sliceMaps {f ch ch' : ℂ → ℂ} {U V U' V' : Set ℂ}
    {p q : ℕ} {a b x : ℝ}
    (heq : ∀ j : ℕ, j < returnSliceCount p q →
      ∀ v ∈ Ico 0 (annulusSliceHeight p q a b j),
        annulusSliceMap f ch U V p q a b j x v =
          annulusSliceMap f ch' U' V' p q a b j x v) :
    annulusPhi f ch U V p q a b x = annulusPhi f ch' U' V' p q a b x := by
  funext y
  by_cases hH : 0 < returnHeight p q a b
  · simp only [annulusPhi, Specs.YeChenExp.CAnnulusDef.annulusPhi, dite_eq_left hH]
    split
    · rename_i hj
      obtain ⟨hjL, hjR⟩ := Classical.choose_spec hj
      have hstep := annulusBaseHeight_succ p q a b (Classical.choose hj : ℕ)
      exact heq _ hjL _ ⟨sub_nonneg.mpr hjR.1, by linarith only [hjR.2, hstep]⟩
    · rfl
  · simp only [annulusPhi, Specs.YeChenExp.CAnnulusDef.annulusPhi, dite_eq_right hH]

private theorem split_slice_section {H α γ x : ℝ} {Φ : ℝ → AddCircle H → ℂ}
    (he : Topology.IsEmbedding (annulusCylinderMap Φ α γ)) (hx : x ∈ Icc α γ) :
    Continuous (Φ x) ∧ Injective (Φ x) := by
  let g : AddCircle H → Icc α γ × AddCircle H := fun t => (⟨x, hx⟩, t)
  have hg : Continuous g := continuous_const.prodMk continuous_id
  exact ⟨he.continuous.comp hg,
    he.injective.comp (fun s t h => congrArg Prod.snd (show g s = g t from h))⟩

private theorem norm_section_height_le {p q : ℕ} {a b : ℝ} {j : ℤ} {v : ℝ}
    (hv : v ∈ Icc 0 (annulusSliceHeight p q a b j)) : v ∈ Icc 0 (max 0 (max a b)) := by
  refine ⟨hv.1, hv.2.trans ?_⟩
  unfold annulusSliceHeight Specs.YeChenExp.CAnnulusDef.annulusSliceHeight
  split
  · exact (le_max_left a b).trans (le_max_right 0 _)
  · exact (le_max_right a b).trans (le_max_right 0 _)

/-- All embedded cutoff sections represent the original geometric slices
on any fixed compact section interval. -/
private theorem cutoff_sections_agree {ι : Type} {l : Ultrafilter ι} {f : ℂ → ℂ}
    {I : Set ℝ} {chart : ι → ℂ → ℂ} {p q : ι → ℕ} {a b s t : ℝ}
    {U V U' V' K : ι → Set ℂ} (hd : ReturnData l f I chart p q a b)
    (hst : IsAnnulusInterval I s t) (hK : ∀ i, IsClosed (K i))
    (hKcover : ∀ S : Set ℂ, IsCompact S → S ⊆ returnStrip I →
      ∀ᶠ i in l.toFilter, S ⊆ interior (K i))
    (hKun : ∀ᶠ i in l.toFilter, ∀ u ≤ returnTime (p i) (q i), ∃ W : Set ℂ, K i ⊆ W ∧
      Specs.YeChenExp.Base.UnivalentOn W (fun z => (f^[u]) (chart i z)))
    (hslice : ∀ e > (0 : ℝ), ∀ᶠ i in l.toFilter, SliceCoordinatesOn (f := f) (chart := chart i)
      (p := p i) (q := q i) (a := a) (b := b) (U i) (V i) s t e)
    (hemb : ∀ᶠ i in l.toFilter, Topology.IsEmbedding
      (annulusCylinderMap (annulusPhi f (cutOffChart (K i) (chart i)) (U' i) (V' i)
        (p i) (q i) a b) s t)) :
    ∀ᶠ i in l.toFilter, EqOn
      (annulusPhi f (cutOffChart (K i) (chart i)) (U' i) (V' i) (p i) (q i) a b)
      (annulusPhi f (chart i) (U i) (V i) (p i) (q i) a b) (Icc s t) := by
  obtain ⟨hf, hne, hopen, hIne, hord, ha, hb, hpos, hrest⟩ := hd
  obtain ⟨R, hR, hRI, e, he, hxR, hZ⟩ :=
    slice_in_fixed_rectangle (a := a) (b := b) hst hopen hord
  filter_upwards [hpos, hKcover R hR hRI, hKun, hslice e he, hemb] with i hi hRK hU hs hE
  intro x hx
  obtain ⟨hcont, hinj⟩ := split_slice_section hE hx
  have hxK := interior_subset (hRK (hxR x hx))
  apply annulusPhi_eq_of_sliceMaps
  intro j hj v hv
  have hposT : 0 < returnTime (p i) (q i) := by
    change 0 < p i + q i
    omega
  obtain ⟨W, hW, hWu⟩ := hU (annulusTime (p i) (q i) j) (annulusTime_lt hposT _).le
  have hcont' : ContinuousOn (annulusIterateChart f (chart i) (p i) (q i) j) (K i) :=
    fun z hz => (hWu.1.2 z (hW hz)).continuousAt.continuousWithinAt
  let Z := annulusSliceCoordinate f (chart i) (U i) (V i) (p i) (q i) a b j x
  let ell := annulusSliceHeight (p i) (q i) a b j
  have hell : 0 < ell := annulusSliceHeight_pos ha hb _
  have hZK (v : ℝ) (hv : v ∈ Icc 0 ell) : Z v ∈ K i :=
    interior_subset (hRK (hZ x v (Z v) hx (norm_section_height_le hv) ((hs j x hx).2 v hv).1))
  have hZend : Z ell = annulusTransition f (chart i) (U i) (V i) (p i) (q i) j x := by
    change (x : ℂ) + ((ell / ell : ℝ) : ℂ) * (_ - x) = _
    rw [div_self hell.ne', Complex.ofReal_one, one_mul]
    abel
  have hC := cutoff_transition_eq hi.1 hi.2 ha hb hj (hK i) hxK
    (show annulusTransition f (chart i) (U i) (V i) (p i) (q i) j x ∈ K i by
      rw [← hZend]; exact hZK ell ⟨hell.le, le_rfl⟩)
    hcont' (hWu.2.mono hW) (hs j x hx).1 hcont hinj
  have hCoord : annulusSliceCoordinate f (cutOffChart (K i) (chart i)) (U' i) (V' i)
      (p i) (q i) a b j x v = Z v := by
    unfold Z annulusSliceCoordinate Specs.YeChenExp.CAnnulusDef.annulusSliceCoordinate
    simp only [annulusTransition] at hC
    rw [hC]
  unfold annulusSliceMap Specs.YeChenExp.CAnnulusDef.annulusSliceMap
  simp only [annulusSliceCoordinate] at hCoord
  rw [hCoord]
  change (f^[annulusTime (p i) (q i) j]) (cutOffChart (K i) (chart i) (Z v)) =
    (f^[annulusTime (p i) (q i) j]) (chart i (Z v))
  rw [cutOffChart, ite_eq_left (hZK v (Ico_subset_Icc_self hv))]

end YeChenExp

namespace YeChenExp

open Filter Set Function
open Specs.YeChenExp.CReturnDef (ReturnData)
open Specs.YeChenExp.CNesting (AnnulusNestingOn)
open private compact_in_rectangle rectangle_compact from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CReturnTimes

private theorem inner_disk_congr {H : ℝ} {Φ Ψ : ℝ → AddCircle H → ℂ} {x : ℝ}
    (h : Φ x = Ψ x) : annulusInnerDisk Φ x = annulusInnerDisk Ψ x := by
  unfold annulusInnerDisk Specs.YeChenExp.CAnnulusDef.annulusInnerDisk
    Specs.YeChenExp.CAnnulusDef.annulusCrossSection
  rw [h]

private theorem nesting_on_congr {H s t σ : ℝ} {Φ Ψ : ℝ → AddCircle H → ℂ}
    {F : ℂ → ℂ} (h : EqOn Φ Ψ (Icc s t))
    (hn : AnnulusNestingOn Φ F s t σ) : AnnulusNestingOn Ψ F s t σ := by
  have hb : EqOn (fun x y => F (Φ x y)) (fun x y => F (Ψ x y)) (Icc s t) :=
    fun x hx => funext fun y => congrArg F (congrFun (h hx) y)
  have hD (x : ℝ) (hx : x ∈ Icc s t) :
      Specs.YeChenExp.CAnnulusDef.annulusInnerDisk Φ x =
        Specs.YeChenExp.CAnnulusDef.annulusInnerDisk Ψ x := inner_disk_congr (h hx)
  have hA (x : ℝ) (hx : x ∈ Icc s t) :
      Specs.YeChenExp.CAnnulusDef.annulusInnerDisk (fun y z => F (Φ y z)) x =
        Specs.YeChenExp.CAnnulusDef.annulusInnerDisk (fun y z => F (Ψ y z)) x :=
    inner_disk_congr (Φ := fun y z => F (Φ y z)) (Ψ := fun y z => F (Ψ y z)) (hb hx)
  obtain ⟨he, hj, hmap, hsub⟩ := hn
  refine ⟨?_, ?_, ?_, ?_⟩
  · convert he using 1
    funext z
    exact (congrFun (hb z.1.property) z.2).symm
  · intro x hx
    obtain ⟨c, hc⟩ := hj x hx
    exact ⟨c, fun u => (hc u).trans (congrFun (hb hx) _)⟩
  · intro x hx
    rw [← hD x hx, ← hA x hx]
    exact hmap x hx
  · intro u hu v hv huv
    obtain ⟨hDin, hAin, hr⟩ := hsub u hu v hv huv
    have hst : Icc u v ⊆ Icc s t := Icc_subset_Icc hu.1 hv.2
    have transfer {D D' : ℝ → Set ℂ}
        (heq : ∀ x ∈ Icc s t, D x = D' x)
        (hh : IsAnnulusInwardSign u v D σ) : IsAnnulusInwardSign u v D' σ := by
      refine ⟨hh.1, fun x hx y hy hxy => ?_⟩
      rw [← heq x (hst hx), ← heq y (hst hy)]
      exact hh.2 x hx y hy hxy
    refine ⟨transfer hD hDin, transfer hA hAin, ?_⟩
    have hfun : (fun z : Ioo u v × AddCircle H => F (Φ z.1.val z.2)) =
        fun z : Ioo u v × AddCircle H => F (Ψ z.1.val z.2) := by
      funext z
      exact congrFun (hb (hst (Ioo_subset_Icc_self z.1.property))) z.2
    rw [← hfun, ← hA u hu, ← hA v hv]
    exact hr

open Specs.YeChenExp.CSlope

private def SliceSlopeOn {ι : Type} (l : Ultrafilter ι) {f : ℂ → ℂ}
    (chart : ι → ℂ → ℂ) {p q : ι → ℕ} (D : ι → Set ℂ) (c : ι → ℂ)
    (x σ : ℝ) : Prop :=
  let L := fun i => returnSliceCount (p i) (q i)
  let Ξ := fun i (j : ℕ) => annulusIterateChart f (chart i) (p i) (q i) j
  let h := fun i j z => planeGreen (D i) (c i) (Ξ i j z)
  let mark : ℂ := ((x + σ : ℝ) : ℂ)
  let A := fun i => sliceHeightMaximum (L i) (h i) mark
  let v := fun i j z => h i j z / A i
  let slope := fun i j z => v i j mark * inwardDistance x σ z
  (∀ᶠ i in l.toFilter, 0 < A i ∧ ∀ j < L i, 0 < v i j mark ∧ v i j mark ≤ 1) ∧
  ∀ S : Set ℂ, IsCompact S → S ⊆ inwardHalfPlane x σ →
    ∀ ε > (0 : ℝ), ∀ᶠ i in l.toFilter, ∀ j < L i, ∀ z ∈ S,
      ‖v i j z - slope i j z‖ < ε ∧
        ‖fderiv ℝ (v i j) z - fderiv ℝ (slope i j) z‖ < ε

private theorem inward_half_plane_in_strip {x σ : ℝ} {I : Set ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hray : ∀ r : ℝ, 0 ≤ r → x + σ * r ∈ I) : inwardHalfPlane x σ ⊆ returnStrip I := by
  intro z hz
  change 0 < inwardDistance x σ z at hz
  have h := hray (inwardDistance x σ z) hz.le
  change z.re ∈ I
  convert h using 1
  rcases hσ with rfl | rfl <;> unfold inwardDistance <;> ring

private theorem strip_contains_mark {x σ : ℝ} {I : Set ℝ}
    (hray : ∀ r : ℝ, 0 ≤ r → x + σ * r ∈ I) :
    (((x + σ : ℝ) : ℂ)) ∈ returnStrip I := by
  change (((x + σ : ℝ) : ℂ)).re ∈ I
  simpa using hray 1 zero_le_one

private theorem transfer_slice_slope {ι : Type} {l : Ultrafilter ι} {f : ℂ → ℂ}
    {I : Set ℝ} {chart chart' : ι → ℂ → ℂ} {p q : ι → ℕ}
    {D D' : ι → Set ℂ} {c : ι → ℂ} {x σ : ℝ}
    (hIo : IsOpen I) (hord : I.OrdConnected) (hσ : σ = 1 ∨ σ = -1)
    (hray : ∀ r : ℝ, 0 ≤ r → x + σ * r ∈ I)
    (he : ∀ S : Set ℂ, IsCompact S → S ⊆ returnStrip I →
      ∀ᶠ i in l.toFilter, EqOn (chart' i) (chart i) S)
    (hD : ∀ᶠ i in l.toFilter, D' i = D i)
    (h : SliceSlopeOn (f := f) (p := p) (q := q) l chart' D' c x σ) :
    SliceSlopeOn (f := f) (p := p) (q := q) l chart D c x σ := by
  let L i := returnSliceCount (p i) (q i)
  let h₀ i j z := planeGreen (D i) (c i) (annulusIterateChart f (chart i) (p i) (q i) (j : ℕ) z)
  let h₁ i j z := planeGreen (D' i) (c i) (annulusIterateChart f (chart' i) (p i) (q i) (j : ℕ) z)
  let mark : ℂ := ((x + σ : ℝ) : ℂ)
  let A₀ i := sliceHeightMaximum (L i) (h₀ i) mark
  let A₁ i := sliceHeightMaximum (L i) (h₁ i) mark
  let v₀ i j z := h₀ i j z / A₀ i
  let v₁ i j z := h₁ i j z / A₁ i
  let P₀ i j z := v₀ i j mark * inwardDistance x σ z
  let P₁ i j z := v₁ i j mark * inwardDistance x σ z
  have hh (i : ι) {S : Set ℂ} (hDi : D' i = D i)
      (hEi : EqOn (chart' i) (chart i) S) (j : ℕ) :
      EqOn (h₁ i j) (h₀ i j) S := by
    intro z hz
    dsimp [h₀, h₁, annulusIterateChart, Specs.YeChenExp.CAnnulusDef.annulusIterateChart]
    rw [hDi, hEi hz]
  have hmark : ∀ᶠ i in l.toFilter, A₁ i = A₀ i ∧ ∀ j : ℕ, v₁ i j mark = v₀ i j mark := by
    have hm : {mark} ⊆ returnStrip I := singleton_subset_iff.mpr (strip_contains_mark hray)
    filter_upwards [hD, he {mark} isCompact_singleton hm] with i hiD hiE
    have hp (j : ℕ) : h₁ i j mark = h₀ i j mark := hh i hiD hiE j (mem_singleton _)
    have hA : A₁ i = A₀ i := by simp only [A₁, A₀, sliceHeightMaximum, hp]
    exact ⟨hA, fun j => by dsimp [v₁, v₀]; rw [hp j, hA]⟩
  change (∀ᶠ i in l.toFilter, 0 < A₀ i ∧ ∀ j < L i, 0 < v₀ i j mark ∧ v₀ i j mark ≤ 1) ∧
    ∀ S : Set ℂ, IsCompact S → S ⊆ inwardHalfPlane x σ →
      ∀ ε > (0 : ℝ), ∀ᶠ i in l.toFilter, ∀ j < L i, ∀ z ∈ S,
        ‖v₀ i j z - P₀ i j z‖ < ε ∧
          ‖fderiv ℝ (v₀ i j) z - fderiv ℝ (P₀ i j) z‖ < ε
  change (∀ᶠ i in l.toFilter, 0 < A₁ i ∧ ∀ j < L i, 0 < v₁ i j mark ∧ v₁ i j mark ≤ 1) ∧
    ∀ S : Set ℂ, IsCompact S → S ⊆ inwardHalfPlane x σ →
      ∀ ε > (0 : ℝ), ∀ᶠ i in l.toFilter, ∀ j < L i, ∀ z ∈ S,
        ‖v₁ i j z - P₁ i j z‖ < ε ∧
          ‖fderiv ℝ (v₁ i j) z - fderiv ℝ (P₁ i j) z‖ < ε at h
  constructor
  · filter_upwards [h.1, hmark] with i hi hm
    rw [← hm.1]
    exact ⟨hi.1, fun j hj => by rw [← hm.2 j]; exact hi.2 j hj⟩
  · intro S hS hSh ε hε
    obtain ⟨a₀, a₁, b₀, b₁, hR, hSR⟩ :=
      compact_in_rectangle hIo hord hS (hSh.trans (inward_half_plane_in_strip hσ hray))
    let R := returnRectangle a₀ a₁ b₀ b₁
    filter_upwards [h.2 S hS hSh ε hε, hD, he R (rectangle_compact ..) hR, hmark] with i hi
      hiD hiE hm j hj z hz
    have hv : EqOn (v₁ i j) (v₀ i j) R := by
      intro w hw
      dsimp [v₁, v₀]
      rw [hh i hiD hiE j hw, hm.1]
    have hdv : fderiv ℝ (v₁ i j) z = fderiv ℝ (v₀ i j) z :=
      (hv.eventuallyEq_of_mem (mem_interior_iff_mem_nhds.mp (hSR hz))).fderiv_eq
    have hp : P₁ i j = P₀ i j := by funext w; dsimp [P₁, P₀]; rw [hm.2]
    rw [← hv (interior_subset (hSR hz)), ← hdv, ← hp]
    exact hi j hj z hz

end YeChenExp

namespace YeChenExp

open Filter Set Function D12Complex
open Specs.YeChenExp.CReturnDef (ReturnData)
open Specs.YeChenExp.CSlope
open Specs.YeChenExp.CNesting (AnnulusNestingOn)
open Specs.YeChenExp.JordanSides (RegularJordanLoop IsJordanSides)
open private section_sides period_positive from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CNesting
open private rectangle_compact from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CReturnTimes

private theorem nesting_sign_eq {H s t σ τ : ℝ} {Φ : ℝ → AddCircle H → ℂ}
    (hH : 0 < H) (hst : s < t) (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1)
    (hs : AnnulusNestingOn Φ id s t σ) (ht : AnnulusNestingOn Φ id s t τ) : σ = τ := by
  let D := annulusInnerDisk Φ
  have hsl : s ∈ Icc s t := left_mem_Icc.mpr hst.le
  have htl : t ∈ Icc s t := right_mem_Icc.mpr hst.le
  obtain ⟨c, hc⟩ := hs.2.1 s hsl
  obtain ⟨_, _, hcS⟩ := section_sides hH (fun r => hc r)
  have hl (sig : ℝ) (hh : AnnulusNestingOn Φ id s t sig) := (hh.2.2.2 s hsl t htl hst.le).1.2
  have hcontr (h₁ : closure (D t) ⊆ D s) (h₂ : closure (D s) ⊆ D t) : False := by
    have hcl : IsClosed (D s) :=
      isClosed_of_closure_subset ((h₂.trans subset_closure).trans h₁)
    have he := IsClopen.eq_univ ⟨hcl, hcS.open_inside⟩ hcS.connected_inside.nonempty
    have hne : c.trace.Nonempty := ⟨c.curve 0, mem_range_self _⟩
    have hEq := hcS.frontier_inside
    change frontier (D s) = c.trace at hEq
    rw [he, frontier_univ] at hEq
    exact hne.ne_empty hEq.symm
  rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl
  · rfl
  · exact (hcontr (hl 1 hs s hsl t htl (by linarith))
      (hl (-1) ht t htl s hsl (by linarith))).elim
  · exact (hcontr (hl 1 ht s hsl t htl (by linarith))
      (hl (-1) hs t htl s hsl (by linarith))).elim
  · rfl

private def AnnulusDynamicsOn {ι : Type} (l : Ultrafilter ι) (f : ℂ → ℂ)
    {p q : ι → ℕ} {a b : ℝ} (Φ : (i : ι) → ℝ → AddCircle (returnHeight (p i) (q i) a b) → ℂ)
    (s t σ : ℝ) : Prop :=
  let D i := annulusInnerDisk (Φ i)
  (∀ᶠ i in l.toFilter, ∀ u ≤ returnTime (p i) (q i),
    AnnulusNestingOn (Φ i) (f^[u]) s t σ) ∧
  (∀ y ∈ Ioo s t, ∀ e > (0 : ℝ), ∀ᶠ i in l.toFilter,
    ∀ u ≤ returnTime (p i) (q i), returnGCD (p i) (q i) ∣ u →
      ∀ v, ∃ X ∈ Icc s t, ∃ Y, |X - y| < e ∧ Φ i X Y = (f^[u]) (Φ i y v)) ∧
  ∀ x ∈ Icc s t, ∀ y ∈ Icc s t, 0 < σ * (y - x) →
    ∀ᶠ i in l.toFilter, ∀ u ≤ returnTime (p i) (q i), returnGCD (p i) (q i) ∣ u →
      MapsTo (f^[u]) (closure (D i y)) (D i x)

private theorem normalizedSlope_with_slice_geometry (premise : normalizedSliceSlope_type)
    {ι : Type} {l : Ultrafilter ι} {f : ℂ → ℂ} {I : Set ℝ}
    {chart : ι → ℂ → ℂ} {p q : ι → ℕ} {a b x : ℝ}
    (hd : ReturnData l f I chart p q a b) (hx : x ∈ I) :
    ∃ (U V : ι → Set ℂ) (σ : ℝ) (c : ι → ℂ),
      (σ = 1 ∨ σ = -1) ∧
      let Φ := fun i => annulusPhi f (chart i) (U i) (V i) (p i) (q i) a b
      let D := fun i => annulusInnerDisk (Φ i)
      (∀ s t, IsAnnulusInterval I s t →
        ∀ᶠ i in l.toFilter, AnnulusNestingOn (Φ i) id s t σ) ∧
      (∀ s t, IsAnnulusInterval I s t → ∀ e > (0 : ℝ),
        ∀ᶠ i in l.toFilter, SliceCoordinatesOn (f := f) (chart := chart i)
          (p := p i) (q := q i) (a := a) (b := b) (U i) (V i) s t e) ∧
      (∀ s t, IsAnnulusInterval I s t → s < t →
        AnnulusDynamicsOn l f (p := p) (q := q) (a := a) (b := b) Φ s t σ) ∧
      (∀ y ∈ I, 0 ≤ σ * (y - x) → ∀ᶠ i in l.toFilter,
        c i ∈ D i y ∧ (f^[p i]) (c i) = c i ∧
          (f^[returnGCD (p i) (q i)]) (c i) = c i ∧
          ∀ z ∈ D i y, (f^[p i]) z = z → z = c i) ∧
      ((∀ r : ℝ, 0 ≤ r → x + σ * r ∈ I) →
        (∀ s t d e : ℝ, returnRectangle s t d e ⊆ returnStrip I →
          ∀ᶠ i in l.toFilter, ∀ j < returnSliceCount (p i) (q i),
            ∀ z ∈ returnRectangle s t d e,
              annulusIterateChart f (chart i) (p i) (q i) j z ≠ c i) ∧
        SliceSlopeOn (f := f) (p := p) (q := q) l chart (fun i => D i x) c x σ) := by
  classical
  obtain ⟨K, hK, hKcover, hKun⟩ := exhausting_chart_rectangles hd
  obtain ⟨U, V, hslice⟩ := choose_slice_coordinates hd
  let chart' i := cutOffChart (K i) (chart i)
  have heq (S : Set ℂ) (hS : IsCompact S) (hSI : S ⊆ returnStrip I) :
      ∀ᶠ i in l.toFilter, EqOn (chart' i) (chart i) S := by
    filter_upwards [hKcover S hS hSI] with i hi z hz
    simp only [chart', cutOffChart, ite_eq_left (interior_subset (hi hz))]
  have hd' := returnData_of_local_eq hd heq
  obtain ⟨U', V', σ, c, hσ, hNest', hCenter', hSlope'⟩ := premise hd' hx
  let Φ i := annulusPhi f (chart i) (U i) (V i) (p i) (q i) a b
  let Φ' i := annulusPhi f (chart' i) (U' i) (V' i) (p i) (q i) a b
  let D i := annulusInnerDisk (Φ i)
  let D' i := annulusInnerDisk (Φ' i)
  have hΦ (s t : ℝ) (hst : IsAnnulusInterval I s t) :
      ∀ᶠ i in l.toFilter, EqOn (Φ' i) (Φ i) (Icc s t) :=
    cutoff_sections_agree hd hst (fun i => (hK i).1) hKcover hKun (hslice s t hst)
      ((hNest' s t hst).mono fun _ h => h.1)
  have hD (y : ℝ) (hy : y ∈ I) : ∀ᶠ i in l.toFilter, D' i y = D i y := by
    have hyI : IsAnnulusInterval I y y := ⟨le_rfl, by simpa using singleton_subset_iff.mpr hy⟩
    exact (hΦ y y hyI).mono fun _ eq => inner_disk_congr (eq ⟨le_rfl, le_rfl⟩)
  have hNest (s t : ℝ) (hst : IsAnnulusInterval I s t) :
      ∀ᶠ i in l.toFilter, AnnulusNestingOn (Φ i) id s t σ := by
    filter_upwards [hΦ s t hst, hNest' s t hst] with i he hn
    exact nesting_on_congr he hn
  refine ⟨U, V, σ, c, hσ, hNest, hslice, ?_, ?_, ?_⟩
  · intro s t hst hst'
    obtain ⟨A, B, τ, hτ, hAn, _, hAm, hAi⟩ := annulus hd' hst
    let Ψ i := annulusPhi f (chart' i) (A i) (B i) (p i) (q i) a b
    have hAn₁ := hAn 1 zero_lt_one
    have hΨ : ∀ᶠ i in l.toFilter, EqOn (Ψ i) (Φ i) (Icc s t) :=
      cutoff_sections_agree hd hst (fun i => (hK i).1) hKcover hKun (hslice s t hst)
        (hAn₁.mono fun i h => (h 0 (by simp)).1)
    have hNτ : ∀ᶠ i in l.toFilter, ∀ u ≤ returnTime (p i) (q i),
        AnnulusNestingOn (Φ i) (f^[u]) s t τ := by
      filter_upwards [hAn₁, hΨ] with i hn he u hu
      exact nesting_on_congr he (hn u (by simpa using (Nat.cast_le.mpr hu : (u : ℝ) ≤ _)))
    have hpos := hd.2.2.2.2.2.2.2.1
    have hστ : ∀ᶠ _ in l.toFilter, σ = τ := by
      filter_upwards [hNest s t hst, hNτ, hpos] with i hn hk hP
      exact nesting_sign_eq (period_positive hP.1 hP.2 hd.2.2.2.2.2.1 hd.2.2.2.2.2.2.1)
        hst' hσ hτ hn (hk 0 (Nat.zero_le _))
    have hσeq : σ = τ := by obtain ⟨_, he⟩ := hστ.exists; exact he
    refine ⟨by rwa [hσeq], ?_, ?_⟩
    · intro y hy e he
      have hm := hAm s t Subset.rfl y y hy.1 le_rfl hy.2 1 zero_lt_one e he
      filter_upwards [hm, hΨ] with i hi hE u hu hg v
      obtain ⟨X, hX, Y, he, heq'⟩ := hi u (by simpa using (Nat.cast_le.mpr hu : (u : ℝ) ≤ _))
        hg y ⟨le_rfl, le_rfl⟩ v
      exact ⟨X, Ioo_subset_Icc_self hX, Y, he, by
        change Φ i X Y = (f^[u]) (Φ i y v)
        change Ψ i X Y = (f^[u]) (Ψ i y v) at heq'
        rw [← hE (Ioo_subset_Icc_self hX), ← hE (Ioo_subset_Icc_self hy)]
        exact heq'⟩
    · intro y hy z hz hdir
      have hm := hAi y hy z hz (hσeq ▸ hdir) 1 zero_lt_one
      filter_upwards [hm, hΨ] with i hi he u hu hg
      have heY := inner_disk_congr (he hy)
      have heZ := inner_disk_congr (he hz)
      rw [← heY, ← heZ]
      intro w hw
      exact hi u (by simpa using (Nat.cast_le.mpr hu : (u : ℝ) ≤ _)) hg ⟨w, hw, rfl⟩
  · intro y hy hy'
    filter_upwards [hCenter' y hy hy', hD y hy] with i hi he
    change c i ∈ D' i y ∧ _ ∧ _ ∧ (∀ z ∈ D' i y, (f^[p i]) z = z → z = c i) at hi
    rw [he] at hi
    exact hi
  · intro hr
    obtain ⟨hpole, hNorm, happrox⟩ := hSlope' hr
    refine ⟨?_, transfer_slice_slope hd.2.2.1 hd.2.2.2.2.1 hσ hr heq (hD x hx) ⟨hNorm, happrox⟩⟩
    intro s t d e hR
    filter_upwards [hpole s t d e hR, heq _ (rectangle_compact s t d e) hR] with i hi hE j hj z hz
    have hsame : annulusIterateChart f (chart i) (p i) (q i) j z =
        annulusIterateChart f (chart' i) (p i) (q i) j z := by
      change (f^[annulusTime (p i) (q i) j]) (chart i z) =
        (f^[annulusTime (p i) (q i) j]) (chart' i z)
      rw [hE hz]
    rw [hsame]
    exact hi j hj z hz

end YeChenExp

namespace YeChenExp

open Filter Set Function D12Complex
open Specs.YeChenExp.CReturnDef (ReturnData)
open Specs.YeChenExp.CSlope
open Specs.YeChenExp.JordanSides (RegularJordanLoop IsJordanSides ParameterCircle)
open private strictMono_annulusBaseHeight_nat from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CAnnulusDef
open private annulusBaseHeight_full annulusSliceHeight_pos annulusTime_lt from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CSlices
open private spherical_complement_connected from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.JordanSides
open private compact_in_rectangle from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CReturnTimes

private theorem slice_parameter_cover {p q : ℕ} {a b : ℝ}
    (hp : 0 < p) (hq : 0 < q)
    (hH : 0 < returnHeight p q a b) (v : AddCircle (returnHeight p q a b)) :
    ∃ (j : ℕ) (w : ℝ), j < returnSliceCount p q ∧
      w ∈ Ico 0 (annulusSliceHeight p q a b j) ∧
      v = (↑(annulusBaseHeight p q a b j + w) : AddCircle (returnHeight p q a b)) := by
  classical
  let L := returnSliceCount p q
  let H := returnHeight p q a b
  let : Fact (0 < H) := ⟨hH⟩
  let B : ℕ → ℝ := fun j => annulusBaseHeight p q a b j
  let Y := (AddCircle.equivIco H 0 v).val
  have hY : Y ∈ Ico 0 H := by
    have h := (AddCircle.equivIco H 0 v).property
    simpa [Y] using h
  have hB0 : B 0 = 0 := annulusBaseHeight_zero ..
  have hBL : B L = H := annulusBaseHeight_full hp hq ..
  have hL : 0 < L := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, hB0] at hBL
    exact hH.ne' hBL.symm
  have hlast : Y < B (L - 1 + 1) := by rw [Nat.sub_add_cancel hL, hBL]; exact hY.2
  have he : ∃ j : ℕ, Y < B (j + 1) := ⟨L - 1, hlast⟩
  let j := Nat.find he
  have hle : j ≤ L - 1 := Nat.find_min' he hlast
  have hj : j < L := by omega
  have hlow : B j ≤ Y := by
    by_cases hz : j = 0
    · simpa only [hz, hB0] using hY.1
    · have hsucc : j - 1 + 1 = j := Nat.sub_add_cancel (Nat.pos_of_ne_zero hz)
      have hn := Nat.find_min he (show j - 1 < Nat.find he by change j - 1 < j; omega)
      exact le_of_not_gt (hsucc ▸ hn)
  have hup := Nat.find_spec he
  have hstep : B (j + 1) - B j = annulusSliceHeight p q a b j := by
    simpa only [B, Nat.cast_succ] using annulusBaseHeight_succ p q a b (j : ℤ)
  refine ⟨j, Y - B j, hj, ⟨sub_nonneg.mpr hlow, ?_⟩, ?_⟩
  · change Y - B j < _
    change Y < B (j + 1) at hup
    linarith
  · rw [add_sub_cancel]
    exact ((AddCircle.equivIco H 0).symm_apply_apply v).symm

private theorem riemann_inside_jordan {D E : Set ℂ} {c : RegularJordanLoop} {z : ℂ}
    (hs : IsJordanSides c D E) (hz : z ∈ D) :
    IsRiemannComponent D z ∧ connectedComponentIn D z = D := by
  have hcomp : connectedComponentIn D z = D := subset_antisymm
    (connectedComponentIn_subset _ _) (hs.connected_inside.isPreconnected.subset_connectedComponentIn hz subset_rfl)
  have hd : IsDomain D := ⟨hs.connected_inside.nonempty, hs.open_inside, hs.connected_inside.isPreconnected⟩
  refine ⟨⟨hs.open_inside, hz, ?_, ?_⟩, hcomp⟩ <;> rw [hcomp]
  · exact (simplyConnected_iff_sphericalComplement_connected D hd).mpr (spherical_complement_connected hs)
  · exact fun h => NormedSpace.unbounded_univ ℝ ℂ (h ▸ hs.bounded_inside)

private theorem chart_slices_holomorphic {ι : Type} {l : Ultrafilter ι} {f : ℂ → ℂ}
    {I : Set ℝ} {chart : ι → ℂ → ℂ} {p q : ι → ℕ} {a b s t : ℝ} {U V : ι → Set ℂ}
    (hd : ReturnData l f I chart p q a b)
    (hst : IsAnnulusInterval I s t)
    (hslice : ∀ e > (0 : ℝ), ∀ᶠ i in l.toFilter, SliceCoordinatesOn (f := f) (chart := chart i)
      (p := p i) (q := q i) (a := a) (b := b) (U i) (V i) s t e) :
    ∀ᶠ i in l.toFilter, ∀ j : ℕ, ∃ W,
      HolomorphicOn W (annulusIterateChart f (chart i) (p i) (q i) j) ∧
      ∀ y ∈ Icc s t, MapsTo (annulusSliceCoordinate f (chart i) (U i) (V i) (p i) (q i) a b j y)
        (Icc 0 (annulusSliceHeight (p i) (q i) a b j)) W := by
  obtain ⟨hf, _, hIo, _, hord, ha, hb, hpos, hc, hp, hq, _⟩ := hd
  obtain ⟨R, hR, hRI, e, he, _, hZ⟩ := slice_in_fixed_rectangle (a := a) (b := b) hst hIo hord
  obtain ⟨s', t', d', e', hRQ, hRQ'⟩ := compact_in_rectangle hIo hord hR hRI
  filter_upwards [hslice e he, hpos,
    returnIterates_univalent l f I chart p q a b hf hIo hord hc hp hq 1 zero_lt_one s' t' d' e' hRQ]
      with i hi hP ⟨W, hW, hun⟩ j
  have hT : 0 < returnTime (p i) (q i) := by change 0 < p i + q i; omega
  refine ⟨W, (hun _ (by simpa using
    (Nat.cast_le.mpr (annulusTime_lt hT (j : ℤ)).le : (annulusTime (p i) (q i) j : ℝ) ≤ _))).1, ?_⟩
  intro y hy v hv
  exact hW (interior_subset (hRQ' (hZ y v _ hy (norm_section_height_le hv) ((hi j y hy).2 v hv).1)))

private theorem slice_coordinate_smooth {f ch : ℂ → ℂ} {U V : Set ℂ} {p q : ℕ}
    {a b x : ℝ} {j : ℤ} :
    ContDiff ℝ 1 (annulusSliceCoordinate f ch U V p q a b j x) := by
  unfold annulusSliceCoordinate Specs.YeChenExp.CAnnulusDef.annulusSliceCoordinate
  fun_prop

open Specs.YeChenExp.CFluxTotal
open private section_sides period_positive from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CNesting

private theorem total_green_flux_of_slices {f ch : ℂ → ℂ} {U V Ω E : Set ℂ} {p q : ℕ}
    {a b y σ : ℝ} {c : RegularJordanLoop} {z₀ : ℂ}
    (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) (hb : 0 < b)
    (hσ : σ = 1 ∨ σ = -1)
    (hΩ : IsRiemannComponent Ω z₀) (hcomp : connectedComponentIn Ω z₀ = Ω)
    (hside : IsJordanSides c (annulusInnerDisk (annulusPhi f ch U V p q a b) y) E)
    (hcl : closure (annulusInnerDisk (annulusPhi f ch U V p q a b) y) ⊆ Ω)
    (hz : z₀ ∈ annulusInnerDisk (annulusPhi f ch U V p q a b) y)
    (hparam : ∀ t : ℝ, c.curve (t : ParameterCircle) =
      annulusPhi f ch U V p q a b y (↑(returnHeight p q a b * t)))
    (hSlice : ∀ j : ℕ, j < returnSliceCount p q →
      ∀ v ∈ Icc 0 (annulusSliceHeight p q a b j),
        annulusPhi f ch U V p q a b y (↑(annulusBaseHeight p q a b j + v)) =
          annulusIterateChart f ch p q j (annulusSliceCoordinate f ch U V p q a b j y v))
    (hChart : ∀ j : ℕ, ∃ W,
      HolomorphicOn W (annulusIterateChart f ch p q j) ∧
      MapsTo (annulusSliceCoordinate f ch U V p q a b j y)
        (Icc 0 (annulusSliceHeight p q a b j)) W) :
    |∑ j ∈ Finset.range (returnSliceCount p q),
      sliceInwardFlux σ (annulusSliceHeight p q a b j) (annulusSliceCoordinate f ch U V p q a b j y)
        (planeGreen Ω z₀ ∘ annulusIterateChart f ch p q j)| = 2 * Real.pi := by
  let L := returnSliceCount p q
  let H := returnHeight p q a b
  let B (j : ℕ) := annulusBaseHeight p q a b j
  let ell (j : ℕ) := annulusSliceHeight p q a b j
  let Φ := annulusPhi f ch U V p q a b
  let Ξ (j : ℕ) := annulusIterateChart f ch p q j
  let Z (j : ℕ) := annulusSliceCoordinate f ch U V p q a b j y
  let G := planeGreen Ω z₀
  have hH : 0 < H := period_positive hp hq ha hb
  have hB0 : B 0 = 0 := annulusBaseHeight_zero ..
  have hBL : B L = H := annulusBaseHeight_full hp hq ..
  have hBmono : StrictMono B := strictMono_annulusBaseHeight_nat ha hb
  let p₀ : ComplexPath :=
    ⟨0, 1, zero_le_one, fun t => c.curve (t : ParameterCircle),
      (c.curve.continuous.comp (AddCircle.continuous_mk' 1)).continuousOn⟩
  let node : Fin (L + 1) → ℝ := fun k => B k / H
  have hnode (j : Fin L) :
      H * node j.castSucc - B j = 0 ∧ H * node j.succ - B j = ell j := by
    have hstep : B (j + 1) - B j = ell j := by
      simpa only [B, ell, Nat.cast_succ] using annulusBaseHeight_succ p q a b (j : ℤ)
    constructor <;> dsimp [node] <;> rw [mul_div_cancel₀ _ hH.ne']
    · exact sub_self _
    · exact hstep
  have hparamV (j : Fin L) (t : ℝ) (ht : t ∈ Icc (node j.castSucc) (node j.succ)) :
      H * t - B j ∈ Icc 0 (ell j) := by
    rw [← (hnode j).1, ← (hnode j).2]
    exact ⟨sub_le_sub_right (mul_le_mul_of_nonneg_left ht.1 hH.le) _,
      sub_le_sub_right (mul_le_mul_of_nonneg_left ht.2 hH.le) _⟩
  have hpiece (j : Fin L) : EqOn p₀ (fun t => Ξ j (Z j (H * t - B j)))
      (Icc (node j.castSucc) (node j.succ)) := by
    intro t ht
    change c.curve (t : ParameterCircle) = _
    rw [hparam t]
    have he : H * t = B j + (H * t - B j) := by ring
    rw [he]
    exact hSlice j j.isLt _ (hparamV j t ht)
  have hZ (j : Fin L) : ContDiff ℝ 1 (Z j) := slice_coordinate_smooth
  let P : C1Partition p₀ := {
    count := L
    node := node
    strictMono := fun j k hj => (div_lt_div_iff_of_pos_right hH).mpr (hBmono hj)
    first := by simp [node, p₀, hB0]
    last := by simp [node, p₀, hBL, hH.ne']
    smooth := fun j => by
      obtain ⟨W, hW, hZW⟩ := hChart j
      have hd : DifferentiableOn ℂ (Ξ j) W := fun z hz => (hW.2 z hz).differentiableWithinAt
      have hReal : ContDiffOn ℝ 1 (Ξ j) W :=
        (hd.contDiffOn hW.1).restrict_scalars ℝ
      have hz : ContDiff ℝ 1 (fun t => Z j (H * t - B j)) :=
        (hZ j).comp (by fun_prop)
      exact (hReal.comp hz.contDiffOn (fun t ht => hZW (hparamV j t ht))).congr (hpiece j) }
  let path : PiecewiseC1Path := ⟨p₀, ⟨P⟩⟩
  have hpclosed : path.IsClosed := by
    change c.curve ((1 : ℝ) : ParameterCircle) = c.curve 0
    rw [AddCircle.coe_period]
  have hptr : affineTraversal path.path = c.traversal := by
    ext t
    change c.curve ((0 + (1 - 0) * (t : ℝ) : ℝ) : ParameterCircle) =
      c.curve ((t : ℝ) : ParameterCircle)
    simp
  have hgdiff (w : ℂ) (hwΩ : w ∈ Ω) (hwc : w ≠ z₀) :
      DifferentiableAt ℝ G w := by
    have hh := planeGreen_harmonic hΩ
    rw [hcomp] at hh
    have hh' := (HarmonicFoundation.harmonicOn_iff_harmonicOnNhd _ _ hh.1).mp hh
    exact (hh' w ⟨hwΩ, hwc⟩).1.differentiableAt (by norm_num)
  have hflux := jordan_green_flux (p := path) (σ := σ) P hpclosed rfl rfl hptr hside hcl hΩ hcomp hσ hz
  rw [← hflux]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  symm
  obtain ⟨W, hW, hZW⟩ := hChart j
  apply contour_piece_eq_slice_flux P j hH (hnode j).1 (hnode j).2 (hpiece j)
  · exact fun v _ => (hZ j).differentiable (by norm_num) v
  · exact fun v hv => hW.2 _ (hZW (Ioo_subset_Icc_self hv))
  · intro v hv
    have hbdy : Ξ j (Z j v) ∈ frontier (annulusInnerDisk Φ y) := by
      rw [hside.frontier_inside]
      have htr : c.trace = range (Φ y) := (section_sides hH hparam).1
      rw [htr]
      exact ⟨_, hSlice j j.isLt v (Ioo_subset_Icc_self hv)⟩
    apply hgdiff _ (hcl (frontier_subset_closure hbdy))
    rw [frontier, hside.open_inside.interior_eq] at hbdy
    exact fun he => hbdy.2 (he.symm ▸ hz)

end YeChenExp

namespace YeChenExp

open Filter Set Function D12Complex
open Specs.YeChenExp.CReturnDef (ReturnData)
open Specs.YeChenExp.CSlope
open Specs.YeChenExp.JordanSides (RegularJordanLoop IsJordanSides ParameterCircle)
open private rectangle_compact from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CReturnTimes
open private section_sides period_positive from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CNesting
open private time_dvd annulusTime_lt from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CSlices

private theorem inward_steps {x σ r : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    σ * (x + σ * r - x) = r := by
  rcases hσ with rfl | rfl <;> ring

private theorem nearby_slice_height {x y r σ a b : ℝ} {v : ℝ} {w : ℂ}
    (hσ : σ = 1 ∨ σ = -1) (hr : 0 < r) (hr₁ : r ≤ 1)
    (hy : |y - (x + σ * r)| < r / 4)
    (hw : ‖w - ((y : ℂ) + (v : ℂ) * Complex.I)‖ < r / 4)
    (hv : v ∈ Icc 0 (max 0 (max a b))) :
    let M := max 0 (max a b) + 1
    let Q := returnRectangle (min (x + σ * (r / 2)) (x + σ * (3 * r / 2)))
      (max (x + σ * (r / 2)) (x + σ * (3 * r / 2))) (-M) M
    w ∈ Q ∧ inwardDistance x σ w ≤ 3 * r / 2 := by
  dsimp only
  have hwre : |w.re - y| < r / 4 := by
    have he := (Complex.abs_re_le_norm (w - ((y : ℂ) + (v : ℂ) * Complex.I))).trans_lt hw
    simpa [Complex.sub_re, Complex.add_re, Complex.mul_re] using he
  have hwim : |w.im - v| < r / 4 := by
    have he := (Complex.abs_im_le_norm (w - ((y : ℂ) + (v : ℂ) * Complex.I))).trans_lt hw
    simpa [Complex.sub_im, Complex.add_im, Complex.mul_im] using he
  have him : w.im ∈ Icc (-(max 0 (max a b) + 1)) (max 0 (max a b) + 1) := by
    obtain ⟨h₁, h₂⟩ := abs_lt.mp hwim
    have hM : 0 ≤ max 0 (max a b) := le_max_left ..
    exact ⟨by linarith [hv.1], by linarith [hv.2]⟩
  obtain ⟨h₁, h₂⟩ := abs_lt.mp hwre
  rcases hσ with rfl | rfl
  · simp only [one_mul] at hy ⊢
    have hm : x + r / 2 ≤ x + 3 * r / 2 := by linarith
    obtain ⟨hy₁, hy₂⟩ := abs_lt.mp hy
    exact ⟨⟨by rw [min_eq_left hm, max_eq_right hm]; constructor <;> linarith, him⟩,
      by unfold inwardDistance; linarith⟩
  · have hm : x + (-1) * (3 * r / 2) ≤ x + (-1) * (r / 2) := by linarith
    obtain ⟨hy₁, hy₂⟩ := abs_lt.mp hy
    exact ⟨⟨by rw [min_eq_right hm, max_eq_left hm]; constructor <;> linarith, him⟩,
      by unfold inwardDistance; linarith⟩

private theorem section_heights_bounded {ι : Type} {l : Ultrafilter ι} {f : ℂ → ℂ}
    {chart : ι → ℂ → ℂ} {p q : ι → ℕ} {a b s t x σ r : ℝ}
    {U V : ι → Set ℂ} {c : ι → ℂ}
    (hpos : ∀ᶠ i in l.toFilter, 0 < p i ∧ 0 < q i)
    (ha : 0 < a) (hb : 0 < b) (hσ : σ = 1 ∨ σ = -1) (hr : 0 < r) (hr₁ : r < 1)
    (hslice : ∀ e > (0 : ℝ), ∀ᶠ i in l.toFilter, SliceCoordinatesOn (f := f)
      (chart := chart i) (p := p i) (q := q i) (a := a) (b := b) (U i) (V i) s t e)
    : let Φ i := annulusPhi f (chart i) (U i) (V i) (p i) (q i) a b
     let D := fun i => annulusInnerDisk (Φ i) x
     SliceSlopeOn (f := f) (p := p) (q := q) l chart D c x σ →
    let Φ i := annulusPhi f (chart i) (U i) (V i) (p i) (q i) a b
    let G i := planeGreen (annulusInnerDisk (Φ i) x) (c i)
    let A i := sliceHeightMaximum (returnSliceCount (p i) (q i))
      (fun (j : ℕ) z => G i (annulusIterateChart f (chart i) (p i) (q i) j z))
      (((x + σ : ℝ) : ℂ))
    ∀ᶠ i in l.toFilter, ∀ y ∈ Icc s t, |y - (x + σ * r)| < r / 4 →
      ∀ v, 0 ≤ G i (Φ i y v) ∧ G i (Φ i y v) ≤ (2 * r) * A i := by
  dsimp only
  intro hnorm
  let M := max 0 (max a b) + 1
  let Q := returnRectangle (min (x + σ * (r / 2)) (x + σ * (3 * r / 2)))
    (max (x + σ * (r / 2)) (x + σ * (3 * r / 2))) (-M) M
  have hQ : IsCompact Q := rectangle_compact ..
  have hQin : Q ⊆ inwardHalfPlane x σ := by
    intro w hw
    change 0 < inwardDistance x σ w
    rcases hσ with rfl | rfl
    · have hm : x + 1 * (r / 2) ≤ x + 1 * (3 * r / 2) := by linarith
      have hb := (show w.re ∈ Icc (min (x + 1 * (r / 2)) (x + 1 * (3 * r / 2))) _ from hw.1).1
      rw [min_eq_left hm] at hb
      unfold inwardDistance
      linarith
    · have hm : x + (-1) * (3 * r / 2) ≤ x + (-1) * (r / 2) := by linarith
      have hb := (show w.re ∈ Icc _ (max (x + (-1) * (r / 2)) (x + (-1) * (3 * r / 2))) from hw.1).2
      rw [max_eq_left hm] at hb
      unfold inwardDistance
      linarith
  filter_upwards [hpos, hnorm.1, hnorm.2 Q hQ hQin (r / 2) (by positivity),
    hslice (r / 4) (by positivity)] with i hp hA hE hs y hy hy' v
  obtain ⟨j, w, hj, hw, rfl⟩ :=
    slice_parameter_cover hp.1 hp.2 (period_positive hp.1 hp.2 ha hb) v
  have hS := (hs j y hy).2 w (Ico_subset_Icc_self hw)
  rw [hS.2.2]
  let Z := annulusSliceCoordinate f (chart i) (U i) (V i) (p i) (q i) a b j y w
  have hnear : Z ∈ Q ∧ inwardDistance x σ Z ≤ 3 * r / 2 :=
    nearby_slice_height hσ hr hr₁.le hy' hS.1 (norm_section_height_le (Ico_subset_Icc_self hw))
  have hclose := abs_lt.mp (by simpa only [Real.norm_eq_abs] using (hE j hj Z hnear.1).1)
  obtain ⟨hcPos, hcLe⟩ := hA.2 j hj
  have hlB := mul_le_mul_of_nonneg_left hnear.2 hcPos.le
  have huB := mul_le_mul_of_nonneg_right hcLe (show 0 ≤ 3 * r / 2 by positivity)
  refine ⟨ENNReal.toReal_nonneg, (div_le_iff₀ hA.1).mp ?_⟩
  linarith [hclose.2]

private theorem compare_normalized_slopes {ι : Type} {l : Ultrafilter ι} {f : ℂ → ℂ}
    {chart : ι → ℂ → ℂ} {p q : ι → ℕ} {a b s t x σ : ℝ}
    {U V : ι → Set ℂ} {c : ι → ℂ}
    (hpos : ∀ᶠ i in l.toFilter, 0 < p i ∧ 0 < q i)
    (ha : 0 < a) (hb : 0 < b) (hf : Differentiable ℂ f)
    (hσ : σ = 1 ∨ σ = -1) (hx : x ∈ Ioo s t) (hx₁ : x + σ ∈ Ioo s t)
    (hslice : ∀ e > (0 : ℝ), ∀ᶠ i in l.toFilter, SliceCoordinatesOn (f := f)
      (chart := chart i) (p := p i) (q := q i) (a := a) (b := b) (U i) (V i) s t e) :
    let Φ i := annulusPhi f (chart i) (U i) (V i) (p i) (q i) a b
    let D i := annulusInnerDisk (Φ i)
    let Ξ i (j : ℕ) := annulusIterateChart f (chart i) (p i) (q i) j
    let G i := planeGreen (D i x) (c i)
    let h i j z := G i (Ξ i j z)
    let mark : ℂ := ((x + σ : ℝ) : ℂ)
    let L i := returnSliceCount (p i) (q i)
    let A i := sliceHeightMaximum (L i) (h i) mark
    AnnulusDynamicsOn l f (p := p) (q := q) (a := a) (b := b) Φ s t σ →
    (∀ r ∈ Icc (0 : ℝ) 1, ∀ᶠ i in l.toFilter,
      c i ∈ D i (x + σ * r) ∧ (f^[returnGCD (p i) (q i)]) (c i) = c i) →
    (∀ᶠ i in l.toFilter, ∀ j < L i, Ξ i j mark ≠ c i) →
    SliceSlopeOn (f := f) (p := p) (q := q) l chart (fun i => D i x) c x σ →
    ∀ ε > (0 : ℝ), ∀ᶠ i in l.toFilter, ∀ j < L i, |h i j mark / A i - 1| < ε := by
  dsimp only
  intro hDyn hc hpole hn
  apply slopes_near_one ((hn.1).mono fun _ h => h.1)
  intro ε hε
  let r := min (ε / 4) (1 / 2)
  have hr : 0 < r := lt_min (by positivity) (by norm_num)
  have hr₁ : r < 1 := (min_le_right ..).trans_lt (by norm_num)
  have hεr : 2 * r < ε := by linarith [min_le_left (ε / 4) (1 / 2)]
  let y := x + σ * r
  have hy : y ∈ Ioo s t := by
    have hy_eq : y = (1-r) * x + r * (x+σ) := by dsimp [y]; ring
    rw [hy_eq]
    constructor <;> nlinarith [mul_pos (sub_pos.mpr hr₁) (sub_pos.mpr hx.1),
      mul_pos (sub_pos.mpr hr₁) (sub_pos.mpr hx.2), mul_pos hr (sub_pos.mpr hx₁.1),
      mul_pos hr (sub_pos.mpr hx₁.2)]
  have hin : 0 < σ * (y - x) := by rwa [inward_steps hσ]
  have hin₁ : 0 < σ * ((x + σ) - y) := by
    rw [show (x + σ) - y = σ * (1-r) by dsimp [y]; ring]
    rcases hσ with h | h <;> rw [h] <;> linarith
  have hceil := section_heights_bounded hpos ha hb hσ hr hr₁ hslice hn
  have himage := hDyn.2.2 x (Ioo_subset_Icc_self hx) y (Ioo_subset_Icc_self hy) hin
  have hmotion := hDyn.2.1 y hy (r / 4) (by positivity)
  filter_upwards [hpos, hDyn.1, himage, hmotion, hceil, hc 0 (by norm_num),
    hc r ⟨hr.le, hr₁.le⟩, hpole, hn.1] with i hP hN him hm hbd hcx hcy hPole hAi j hj
  let Φ := annulusPhi f (chart i) (U i) (V i) (p i) (q i) a b
  let D := annulusInnerDisk Φ
  let G := planeGreen (D x) (c i)
  let u := annulusTime (p i) (q i) (j : ℤ)
  let g := f^[u]
  let mark : ℂ := ((x + σ : ℝ) : ℂ)
  let A := sliceHeightMaximum (returnSliceCount (p i) (q i))
    (fun (k : ℕ) z => G (annulusIterateChart f (chart i) (p i) (q i) k z)) mark
  have hAz : 0 < A := hAi.1
  have hT : 0 < returnTime (p i) (q i) := by change 0 < p i + q i; omega
  have hu : u ≤ returnTime (p i) (q i) := (annulusTime_lt hT _).le
  have hg : returnGCD (p i) (q i) ∣ u := time_dvd hT _
  have hN0 := hN 0 (Nat.zero_le _)
  change Specs.YeChenExp.CNesting.AnnulusNestingOn Φ id s t σ at hN0
  have hH := period_positive hP.1 hP.2 ha hb
  obtain ⟨cx, hcxp⟩ := hN0.2.1 x (Ioo_subset_Icc_self hx)
  obtain ⟨cy, hcyp⟩ := hN0.2.1 y (Ioo_subset_Icc_self hy)
  obtain ⟨c₁, hc₁p⟩ := hN0.2.1 (x + σ) (Ioo_subset_Icc_self hx₁)
  obtain ⟨tx, Ex, hsx⟩ := section_sides hH hcxp
  obtain ⟨ty, Ey, hsy⟩ := section_sides hH hcyp
  obtain ⟨t₁, E₁, hs₁⟩ := section_sides hH hc₁p
  have hxC : c i ∈ D x := by simpa using hcx.1
  have hyC : c i ∈ D y := hcy.1
  have ⟨hRx, hcomp⟩ := riemann_inside_jordan hsx hxC
  have hDy : IsDomain (D y) := ⟨⟨_, hyC⟩, hsy.open_inside, hsy.connected_inside.isPreconnected⟩
  have hDel := (hN0.2.2.2 s (left_mem_Icc.mpr (hx.1.le.trans hx.2.le))
    t (right_mem_Icc.mpr (hx.1.le.trans hx.2.le)) (hx.1.le.trans hx.2.le)).1.2
  have hfix : g (c i) = c i := by
    obtain ⟨n, hn⟩ := hg
    change (f^[u]) (c i) = c i
    rw [hn, Function.iterate_mul]
    exact Function.iterate_fixed hcy.2 n
  have hfB : ∀ z ∈ frontier (D y), |G z - G (g z)| ≤ (2*r) * A := by
    intro z hz
    rw [hsy.frontier_inside, ty] at hz
    obtain ⟨v, rfl⟩ := hz
    have hgv := hbd y (Ioo_subset_Icc_self hy) (by simp [y, hr]) v
    obtain ⟨X, hX, Y, hXY, he⟩ := hm u hu hg v
    have hgv' := hbd X hX hXY Y
    change Φ X Y = g (Φ y v) at he
    change 0 ≤ G (Φ X Y) ∧ G (Φ X Y) ≤ 2 * r * A at hgv'
    change 0 ≤ G (Φ y v) ∧ G (Φ y v) ≤ 2 * r * A at hgv
    rw [he] at hgv'
    exact abs_le.mpr ⟨by linarith [hgv.1, hgv'.2], by linarith [hgv.2, hgv'.1]⟩
  have hMark : chart i mark ∈ D y := by
    apply hDel y (Ioo_subset_Icc_self hy) (x+σ) (Ioo_subset_Icc_self hx₁) hin₁
    apply frontier_subset_closure
    rw [hs₁.frontier_inside, t₁]
    have hseam := annulusPhi_at_seam (f := f) (chart := chart i) (U := U i) (V := V i)
      (x := x+σ) (j := 0) hP.1 hP.2 ha hb (Nat.zero_le _) (Nat.zero_lt_of_lt hj)
    simp [annulusBaseHeight_zero, annulusIterateChart, Specs.YeChenExp.CAnnulusDef.annulusIterateChart,
      Specs.YeChenExp.CAnnulusDef.annulusTime] at hseam
    exact ⟨0, by simpa [Φ, mark] using hseam⟩
  have hMarkNe : chart i mark ≠ c i := by
    have h := hPole 0 (Nat.zero_lt_of_lt hj)
    simpa [annulusIterateChart, Specs.YeChenExp.CAnnulusDef.annulusIterateChart, annulusTime,
      Specs.YeChenExp.CAnnulusDef.annulusTime, mark] using h
  have hgInj : InjOn g (closure (D y)) := ((hN u hu).2.2.1 y (Ioo_subset_Icc_self hy)).1.injOn
  have hB := green_difference_bound hRx hcomp hDy hyC hsy.bounded_inside
    (hDel x (Ioo_subset_Icc_self hx) y (Ioo_subset_Icc_self hy) hin) (him u hu hg)
    (hf.iterate u) hgInj hfix hfB (chart i mark) hMark hMarkNe
  have hB' : |G (g (chart i mark)) - G (chart i mark)| ≤ (2*r) * A := by
    simpa only [abs_sub_comm] using hB
  have hQ : |G (g (chart i mark)) / A - G (chart i mark) / A| < ε := by
    rw [← sub_div, abs_div, abs_of_pos hAz, div_lt_iff₀ hAz]
    exact hB'.trans_lt (mul_lt_mul_of_pos_right hεr hAz)
  simpa [G, g, u, A, Φ, D, mark, annulusIterateChart, Specs.YeChenExp.CAnnulusDef.annulusIterateChart,
    show annulusTime (p i) (q i) 0 = 0 by simp [annulusTime, Specs.YeChenExp.CAnnulusDef.annulusTime]] using hQ

end YeChenExp

namespace YeChenExp

open Filter Set Function D12Complex
open Specs.YeChenExp.CFluxTotal
open Specs.YeChenExp.CSlope
open Specs.YeChenExp.CReturnDef (ReturnData)
open private rectangle_compact from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CReturnTimes
open private section_sides period_positive from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CNesting
open private annulusBaseHeight_full annulusSliceHeight_pos from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CSlices

private theorem wide_interval_for_pair {I : Set ℝ} (hIo : IsOpen I) (hord : I.OrdConnected)
    {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
    ∃ s t, IsAnnulusInterval I s t ∧ x ∈ Ioo s t ∧ y ∈ Ioo s t := by
  have hmin : min x y ∈ I := min_rec' _ hx hy
  have hmax : max x y ∈ I := max_rec' _ hx hy
  obtain ⟨s, k, _, hsn, hsi⟩ := exists_Icc_mem_subset_of_mem_nhds (hIo.mem_nhds hmin)
  obtain ⟨z, t, _, htn, hti⟩ := exists_Icc_mem_subset_of_mem_nhds (hIo.mem_nhds hmax)
  have hls : min x y ∈ Ioo s k := by rw [← interior_Icc]; exact mem_interior_iff_mem_nhds.mpr hsn
  have hrt : max x y ∈ Ioo z t := by rw [← interior_Icc]; exact mem_interior_iff_mem_nhds.mpr htn
  have hst : s ≤ t := (hls.1.trans_le (min_le_max)).le.trans hrt.2.le
  exact ⟨s, t, ⟨hst, hord.out (hsi ⟨le_rfl, hls.1.le.trans hls.2.le⟩)
      (hti ⟨hrt.1.le.trans hrt.2.le, le_rfl⟩)⟩,
    ⟨hls.1.trans_le (min_le_left ..), (le_max_left ..).trans_lt hrt.2⟩,
    ⟨hls.1.trans_le (min_le_right ..), (le_max_right ..).trans_lt hrt.2⟩⟩

private theorem green_slice_integrable {f chart : ℂ → ℂ} {U V Ω W : Set ℂ}
    {p q j : ℕ} {a b y σ : ℝ} {c : ℂ}
    (ha : 0 < a) (hb : 0 < b) (hΩ : IsRiemannComponent Ω c) (hcomp : connectedComponentIn Ω c = Ω)
    (hΞ : HolomorphicOn W (annulusIterateChart f chart p q j))
    (hmap : MapsTo (annulusSliceCoordinate f chart U V p q a b j y)
      (Icc 0 (annulusSliceHeight p q a b j)) W)
    (hImage : MapsTo (annulusIterateChart f chart p q j ∘ annulusSliceCoordinate f chart U V p q a b j y)
      (Icc 0 (annulusSliceHeight p q a b j)) (Ω \ {c})) :
    let Z := annulusSliceCoordinate f chart U V p q a b j y
    let h := planeGreen Ω c ∘ annulusIterateChart f chart p q j
    IntervalIntegrable (fun t => fderiv ℝ h (Z t) ((σ : ℂ) * (-Complex.I) * deriv Z t))
      MeasureTheory.volume 0 (annulusSliceHeight p q a b j) := by
  let Z := annulusSliceCoordinate f chart U V p q a b j y
  let Ξ := annulusIterateChart f chart p q j
  let G := planeGreen Ω c
  let W' := W ∩ Ξ ⁻¹' (Ω \ {c})
  let ell := annulusSliceHeight p q a b j
  have hcont : ContinuousOn Ξ W := fun z hz => (hΞ.2 z hz).continuousAt.continuousWithinAt
  have hW' : IsOpen W' := hcont.isOpen_inter_preimage hΞ.1 (hΩ.1.sdiff isClosed_singleton)
  have hG := planeGreen_harmonic hΩ
  rw [hcomp] at hG
  have hΞ' : ContDiffOn ℝ 2 Ξ W := by
    have hd : DifferentiableOn ℂ Ξ W := fun z hz => (hΞ.2 z hz).differentiableWithinAt
    exact (hd.contDiffOn hΞ.1).restrict_scalars ℝ
  have hS : ContDiffOn ℝ 2 (G ∘ Ξ) W' := hG.2.1.comp (hΞ'.mono inter_subset_left)
    (fun z hz => hz.2)
  have hZ : ContDiff ℝ 1 Z := slice_coordinate_smooth
  change IntervalIntegrable (fun t => fderiv ℝ (G ∘ Ξ) (Z t) ((σ : ℂ) * (-Complex.I) * deriv Z t))
    MeasureTheory.volume 0 ell
  apply ContinuousOn.intervalIntegrable_of_Icc (annulusSliceHeight_pos ha hb _).le
  apply ContinuousOn.clm_apply
  · exact (hS.continuousOn_fderiv_of_isOpen hW' (by norm_num)).comp
      hZ.continuous.continuousOn (fun z hz => ⟨hmap hz, hImage hz⟩)
  · exact (continuous_const.mul (hZ.continuous_deriv (by norm_num))).continuousOn

open Specs.YeChenExp.JordanSides (RegularJordanLoop IsJordanSides)

private theorem unit_slice_fluxes {ι : Type} {l : Ultrafilter ι} {f : ℂ → ℂ} {I : Set ℝ}
    {chart : ι → ℂ → ℂ} {p q : ι → ℕ} {a b s t x σ : ℝ} {U V : ι → Set ℂ} {c : ι → ℂ}
    (hd : ReturnData l f I chart p q a b)
    (hst : IsAnnulusInterval I s t) (hσ : σ = 1 ∨ σ = -1)
    (hx : x ∈ Ioo s t) (hx₁ : x + σ ∈ Ioo s t)
    (hslice : ∀ e > (0 : ℝ), ∀ᶠ i in l.toFilter, SliceCoordinatesOn (f := f)
      (chart := chart i) (p := p i) (q := q i) (a := a) (b := b) (U i) (V i) s t e) :
    let Φ i := annulusPhi f (chart i) (U i) (V i) (p i) (q i) a b
    let D i := annulusInnerDisk (Φ i)
    let Ξ i (j : ℕ) := annulusIterateChart f (chart i) (p i) (q i) j
    let Z i (j : ℕ) := annulusSliceCoordinate f (chart i) (U i) (V i) (p i) (q i) a b j (x + σ)
    let G i := planeGreen (D i x) (c i)
    let h i j z := G i (Ξ i j z)
    let mark : ℂ := ((x + σ : ℝ) : ℂ)
    let L i := returnSliceCount (p i) (q i)
    let H i := returnHeight (p i) (q i) a b
    let ell i (j : ℕ) := annulusSliceHeight (p i) (q i) a b j
    let A i := sliceHeightMaximum (L i) (h i) mark
    let F i j := sliceInwardFlux σ (ell i j) (Z i j) (h i j)
    AnnulusDynamicsOn l f (p := p) (q := q) (a := a) (b := b) Φ s t σ →
    (∀ᶠ i in l.toFilter, c i ∈ D i (x + σ)) →
    SliceSlopeOn (f := f) (p := p) (q := q) l chart (fun i => D i x) c x σ →
    (∀ ε > (0 : ℝ), ∀ᶠ i in l.toFilter, ∀ j < L i, |h i j mark / A i - 1| < ε) →
    (∀ᶠ i in l.toFilter, (∑ j ∈ Finset.range (L i), F i j) = 2 * Real.pi) ∧
    (∀ ε > (0 : ℝ), ∀ᶠ i in l.toFilter, ∀ j < L i, |F i j / (A i * ell i j) - 1| < ε) ∧
    Tendsto (fun i => A i * H i) l.toFilter (𝓝 (2 * Real.pi)) := by
  dsimp only
  intro hDyn hc hn hOne
  have ha := hd.2.2.2.2.2.1
  have hb := hd.2.2.2.2.2.2.1
  have hpos := hd.2.2.2.2.2.2.2.1
  let Φ i := annulusPhi f (chart i) (U i) (V i) (p i) (q i) a b
  let D i := annulusInnerDisk (Φ i)
  let Ξ i (j : ℕ) := annulusIterateChart f (chart i) (p i) (q i) j
  let Z i (j : ℕ) := annulusSliceCoordinate f (chart i) (U i) (V i) (p i) (q i) a b j (x + σ)
  let G i := planeGreen (D i x) (c i)
  let h i j z := G i (Ξ i j z)
  let mark : ℂ := ((x + σ : ℝ) : ℂ)
  let L i := returnSliceCount (p i) (q i)
  let H i := returnHeight (p i) (q i) a b
  let ell i (j : ℕ) := annulusSliceHeight (p i) (q i) a b j
  let A i := sliceHeightMaximum (L i) (h i) mark
  let F i j := sliceInwardFlux σ (ell i j) (Z i j) (h i j)
  have hChart := chart_slices_holomorphic hd hst hslice
  have hS :
      ∀ᶠ i in l.toFilter, IsRiemannComponent (D i x) (c i) ∧
        connectedComponentIn (D i x) (c i) = D i x ∧ closure (D i (x + σ)) ⊆ D i x ∧
        ∃ cx E, IsJordanSides cx (D i (x + σ)) E ∧
          frontier (D i (x + σ)) = range (Φ i (x + σ)) ∧
          ∀ t : ℝ, cx.curve (t : Specs.YeChenExp.JordanSides.ParameterCircle) =
            Φ i (x + σ) (↑(H i * t)) := by
    filter_upwards [hDyn.1, hpos, hc] with i hi hp hci
    have hH := period_positive hp.1 hp.2 ha hb
    have h0 := hi 0 (Nat.zero_le _)
    change Specs.YeChenExp.CNesting.AnnulusNestingOn (Φ i) id s t σ at h0
    have hst' := hx.1.le.trans hx.2.le
    have hD := (h0.2.2.2 s (left_mem_Icc.mpr hst') t (right_mem_Icc.mpr hst') hst').1.2
    have hcl : closure (D i (x + σ)) ⊆ D i x :=
      hD x (Ioo_subset_Icc_self hx) (x + σ) (Ioo_subset_Icc_self hx₁)
        (by simpa only [mul_one] using (show 0 < σ * (x + σ * 1 - x) by rw [inward_steps hσ]; norm_num))
    obtain ⟨cx, hcx⟩ := h0.2.1 x (Ioo_subset_Icc_self hx)
    obtain ⟨cy, hcy⟩ := h0.2.1 (x + σ) (Ioo_subset_Icc_self hx₁)
    obtain ⟨_, _, hsideX⟩ := section_sides hH hcx
    obtain ⟨hty, E, hsideY⟩ := section_sides hH hcy
    have hRi := riemann_inside_jordan hsideX (hcl (subset_closure hci))
    exact ⟨hRi.1, hRi.2, hcl, cy, E, hsideY, hsideY.frontier_inside.trans hty, hcy⟩
  have hsumH : ∀ᶠ i in l.toFilter, (∑ j ∈ Finset.range (L i), ell i j) = H i := by
    filter_upwards [hpos] with i hp
    have hh := annulusBaseHeight_full (a := a) (b := b) hp.1 hp.2
    simpa [annulusBaseHeight, Specs.YeChenExp.CAnnulusDef.annulusBaseHeight, L, ell, H] using hh
  have hdegree : ∀ᶠ i in l.toFilter, |∑ j ∈ Finset.range (L i), F i j| = 2 * Real.pi := by
    filter_upwards [hpos, hS, hChart, hc, hslice 1 one_pos] with i hp
      ⟨hΩ, hco, hcl, cy, E, hySide, _, hcy⟩ hCh hiC hiS
    exact total_green_flux_of_slices hp.1 hp.2 ha hb hσ hΩ hco hySide hcl hiC hcy
      (fun j hj v hv => ((hiS j (x + σ) (Ioo_subset_Icc_self hx₁)).2 v hv).2.2)
      (fun j => by
        obtain ⟨W, hW, hZW⟩ := hCh j
        exact ⟨W, hW, hZW _ (Ioo_subset_Icc_self hx₁)⟩)
  have hint : ∀ᶠ i in l.toFilter, ∀ j < L i, IntervalIntegrable
      (fun t => fderiv ℝ (h i j) (Z i j t) ((σ : ℂ) * (-Complex.I) * deriv (Z i j) t))
      MeasureTheory.volume 0 (ell i j) := by
    filter_upwards [hS, hChart, hslice 1 one_pos, hc] with i
      ⟨hΩ, hco, hcl, cy, E, hySide, htrace, hcy⟩ hCh hiS hiC j hj
    obtain ⟨W, hW, hZW⟩ := hCh j
    apply green_slice_integrable ha hb hΩ hco hW (hZW _ (Ioo_subset_Icc_self hx₁))
    intro v hv
    have hsurf : Ξ i j (Z i j v) ∈ frontier (D i (x + σ)) := by
      rw [htrace]
      exact ⟨_, ((hiS j (x + σ) (Ioo_subset_Icc_self hx₁)).2 v hv).2.2⟩
    refine ⟨hcl (frontier_subset_closure hsurf), ?_⟩
    have hd := hsurf
    rw [frontier, hySide.open_inside.interior_eq] at hd
    intro he
    have heq : Ξ i j (Z i j v) = c i := he
    exact hd.2 (heq.symm ▸ hiC)
  have hchart (δ : ℝ) (hδ : 0 < δ) :
      ∀ᶠ i in l.toFilter, ∀ j < L i, ∀ v ∈ Icc 0 (ell i j),
        ‖fderiv ℝ (fun z => h i j z / A i) (Z i j v) - σ • Complex.reCLM‖ ≤ δ ∧
        ‖deriv (Z i j) v - Complex.I‖ ≤ δ := by
    let M := max 0 (max a b) + 1
    let Q := returnRectangle (min (x + σ * (1 / 2)) (x + σ * (3 / 2)))
      (max (x + σ * (1 / 2)) (x + σ * (3 / 2))) (-M) M
    have hQ : IsCompact Q := rectangle_compact ..
    have hQin : Q ⊆ inwardHalfPlane x σ := by
      intro w hw
      obtain ⟨hw, _⟩ := hw
      change 0 < inwardDistance x σ w
      rcases hσ with rfl | rfl
      · have hm : x + 1 * (1 / 2) ≤ x + 1 * (3 / 2) := by linarith
        rw [min_eq_left hm] at hw
        unfold inwardDistance
        linarith [hw.1]
      · have hm : x + (-1) * (3 / 2) ≤ x + (-1) * (1 / 2) := by linarith
        rw [max_eq_left hm] at hw
        unfold inwardDistance
        linarith [hw.2]
    let e := min (δ / 2) (1 / 4)
    have he : 0 < e := lt_min (half_pos hδ) (by norm_num)
    filter_upwards [hslice e he, hn.2 Q hQ hQin (δ / 2) (half_pos hδ),
      hOne (δ / 2) (half_pos hδ)] with i hi hs ho j hj v hv
    have hC := (hi j (x + σ) (Ioo_subset_Icc_self hx₁)).2 v hv
    have hab : |(x + σ) - (x + σ * 1)| < (1 : ℝ) / 4 := by norm_num
    have hw : Z i j v ∈ Q := by
      have hn' := nearby_slice_height hσ (show (0 : ℝ) < 1 by norm_num) (show (1 : ℝ) ≤ 1 by rfl)
        hab (hC.1.trans_le (min_le_right ..)) (norm_section_height_le hv)
      simpa only [Q, M, one_mul, mul_one] using hn'.1
    have hs' := (hs j hj _ hw).2
    change ‖fderiv ℝ (fun z => h i j z / A i) (Z i j v) -
        fderiv ℝ (fun z => (h i j mark / A i) * inwardDistance x σ z) (Z i j v)‖ < δ / 2 at hs'
    rw [fderiv_slice_profile] at hs'
    have hσabs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have hnorm : ‖((h i j mark / A i) * σ) • Complex.reCLM - σ • Complex.reCLM‖ < δ / 2 := by
      rw [← sub_smul ((h i j mark / A i) * σ) σ Complex.reCLM,
        norm_smul, Complex.reCLM_norm, mul_one, Real.norm_eq_abs,
        show (h i j mark / A i) * σ - σ = (h i j mark / A i - 1) * σ by ring,
        abs_mul, hσabs, mul_one]
      exact ho j hj
    constructor
    · calc
        _ ≤ ‖fderiv ℝ (fun z => h i j z / A i) (Z i j v) -
            ((h i j mark / A i) * σ) • Complex.reCLM‖ +
            ‖((h i j mark / A i) * σ) • Complex.reCLM - σ • Complex.reCLM‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ δ / 2 + δ / 2 := add_le_add hs'.le hnorm.le
        _ = δ := add_halves δ
    · exact hC.2.1.le.trans ((min_le_left ..).trans (half_le_self hδ.le))
  exact flux_limit_of_chart_estimates hσ
    (by filter_upwards [hn.1] with i hi; exact ⟨hi.1, fun j _ => annulusSliceHeight_pos ha hb _⟩)
    hsumH hint hchart hdegree

/-- Appendix A.3, conditional on the supplied normalized slice-profile theorem. -/
theorem sliceFluxTotal_conditional (premise : normalizedSliceSlope_type) :
    sliceFluxTotal_type := by
  intro ι l f I chart p q a b x hd hx
  obtain ⟨U, V, σ, c, hσ, hN, hslice, hDyn, hc, hn⟩ :=
    normalizedSlope_with_slice_geometry premise hd hx
  refine ⟨U, V, σ, c, hσ, hN, hc, ?_⟩
  intro hr
  obtain ⟨hpole, hNorm⟩ := hn hr
  refine ⟨hpole, hNorm.1, hNorm.2, ?_⟩
  have hx₁ : x + σ ∈ I := by simpa using hr 1 zero_le_one
  obtain ⟨s, t, hst, hxS, hx₁S⟩ :=
    wide_interval_for_pair hd.2.2.1 hd.2.2.2.2.1 hx hx₁
  have hDyn' := hDyn s t hst (hxS.1.trans hxS.2)
  have hC (r : ℝ) (hR : r ∈ Icc (0 : ℝ) 1) :=
    (hc (x + σ * r) (hr r hR.1) (by rw [inward_steps hσ]; exact hR.1)).mono
      fun _ h => And.intro h.1 h.2.2.1
  have hPos := hd.2.2.2.2.2.2.2.1
  have hA := compare_normalized_slopes hPos hd.2.2.2.2.2.1 hd.2.2.2.2.2.2.1 hd.1 hσ hxS hx₁S
    (hslice s t hst) hDyn' hC
    (hpole (x + σ) (x + σ) 0 0 (by
      intro z hz
      change z.re ∈ I
      rwa [show z.re = x + σ from le_antisymm hz.1.2 hz.1.1])
      |>.mono fun i hi j hj => hi j hj _ ⟨by simp, by simp⟩)
    hNorm
  refine ⟨hA, ?_⟩
  exact unit_slice_fluxes hd hst hσ hxS hx₁S (hslice s t hst) hDyn'
    ((hc (x + σ) hx₁ (by simpa using (show 0 ≤ σ * (x + σ * 1 - x) by
      rw [inward_steps hσ]; norm_num))).mono fun _ h => h.1) hNorm hA

end YeChenExp

theorem _root_.«YeChenExp».«sliceFluxTotal» : _root_.«Specs».«YeChenExp».«CFluxTotal».«sliceFluxTotal_type» :=
  @_root_.«YeChenExp».«sliceFluxTotal_conditional» (@_root_.«YeChenExp».«normalizedSliceSlope»)
