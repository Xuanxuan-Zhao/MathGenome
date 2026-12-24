import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CFlux
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CNesting
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Green
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CFluxTotal
noncomputable section

open Filter Function Set
open scoped Topology

namespace YeChenExp

open Specs.YeChenExp.CFlux
open Specs.YeChenExp.CFluxTotal (sliceFluxTotal_type)
open Specs.YeChenExp.CSlope
open Specs.YeChenExp.CNesting (AnnulusNestingOn)
open Specs.YeChenExp.Base (unitDisk)
open Specs.YeChenExp.Geometry (IsRiemannComponent)

open private section_sides component_eq_side period_positive from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CNesting
open private returnSliceCount_mul from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CSlices

theorem straightCylinderNormalization_conditional : straightCylinderNormalization_type := by
  intro H hH
  let k := -2 * Real.pi / H
  have hk : k < 0 := div_neg_of_neg_of_pos (by linarith [Real.pi_pos]) hH
  change (∀ z : ℂ, -Real.log ‖Complex.exp ((k : ℂ) * z)‖ = 2 * Real.pi * z.re / H) ∧
    (∀ z w : ℂ, Complex.exp ((k : ℂ) * z) = Complex.exp ((k : ℂ) * w) ↔
      z.re = w.re ∧ ∃ n : ℤ, z.im = w.im + (n : ℝ) * H) ∧
    (fun z : ℂ => Complex.exp ((k : ℂ) * z)) '' {z | 0 < z.re} = unitDisk \ {0}
  have hkH : k * H = -(2 * Real.pi) := by
    dsimp [k]
    field_simp
  refine ⟨?_, ?_, ?_⟩
  · intro z
    rw [Complex.norm_exp, Real.log_exp, Complex.re_ofReal_mul]
    dsimp [k]
    ring
  · intro z w
    rw [Complex.exp_eq_exp_iff_exists_int]
    have hre (n : ℤ) : (((n : ℂ) * (2 * Real.pi * Complex.I))).re = 0 := by
      simp [Complex.mul_re, Complex.mul_im]
    have him (n : ℤ) : (((n : ℂ) * (2 * Real.pi * Complex.I))).im = (n : ℝ) * (2 * Real.pi) := by
      simp [Complex.mul_re, Complex.mul_im]
    constructor
    · rintro ⟨n, hn⟩
      have hr := congrArg Complex.re hn
      have hi := congrArg Complex.im hn
      simp only [Complex.re_ofReal_mul, Complex.add_re, hre, add_zero] at hr
      simp only [Complex.im_ofReal_mul, Complex.add_im, him] at hi
      refine ⟨mul_left_cancel₀ hk.ne hr, -n, mul_left_cancel₀ hk.ne ?_⟩
      rw [hi, mul_add]
      push_cast
      rw [show k * (-(n : ℝ) * H) = -(n : ℝ) * (k * H) by ring, hkH]
      ring
    · rintro ⟨hr, n, hi⟩
      refine ⟨-n, Complex.ext ?_ ?_⟩
      · simp only [Complex.re_ofReal_mul, Complex.add_re, hre, add_zero, hr]
      · simp only [Complex.im_ofReal_mul, Complex.add_im, him, hi]
        rw [mul_add, show k * ((n : ℝ) * H) = (n : ℝ) * (k * H) by ring, hkH]
        push_cast
        ring
  · ext w
    change (∃ z : ℂ, 0 < z.re ∧ Complex.exp ((k : ℂ) * z) = w) ↔
      w ∈ Metric.ball (0 : ℂ) 1 \ {0}
    simp only [Set.mem_sdiff, Metric.mem_ball, dist_zero_right, mem_singleton_iff]
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨?_, Complex.exp_ne_zero _⟩
      rw [Complex.norm_exp, Real.exp_lt_one_iff, Complex.re_ofReal_mul]
      exact mul_neg_of_neg_of_pos hk hz
    · rintro ⟨hw, hw₀⟩
      refine ⟨Complex.log w / (k : ℂ), ?_, ?_⟩
      · rw [Complex.div_ofReal_re, Complex.log_re]
        exact div_pos_of_neg_of_neg (Real.log_neg (norm_pos_iff.mpr hw₀) hw) hk
      · rw [mul_comm, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hk.ne), Complex.exp_log hw₀]

private theorem fderiv_negLogNorm {F : ℂ → ℂ} {z : ℂ}
    (hF : DifferentiableAt ℂ F z) (h0 : F z ≠ 0) :
    ∀ w : ℂ, fderiv ℝ (fun v => -Real.log ‖F v‖) z w =
      -((deriv F z / F z) * w).re := by
  have hd := (hF.hasDerivAt.div_const (F z)).clog (by simp [h0])
  rw [div_self h0, div_one] at hd
  have he := Complex.reCLM.hasFDerivAt.comp z (hd.hasFDerivAt.restrictScalars ℝ)
  have hv : (fun v => (Complex.log (F v / F z)).re) =ᶠ[𝓝 z]
      (fun v => Real.log ‖F v‖ - Real.log ‖F z‖) := by
    filter_upwards [hF.continuousAt.eventually_ne h0] with v hv
    simp [Complex.log_re, Real.log_div (norm_ne_zero_iff.mpr hv)
      (norm_ne_zero_iff.mpr h0)]
  have hd' := ((he.congr_of_eventuallyEq hv.symm).add_const (Real.log ‖F z‖)).neg
  have hf : (fun v => -(Real.log ‖F v‖ - Real.log ‖F z‖ + Real.log ‖F z‖)) =
      (fun v => -Real.log ‖F v‖) := by ext v; rw [sub_add_cancel]
  change HasFDerivAt (fun v => -(Real.log ‖F v‖ - Real.log ‖F z‖ + Real.log ‖F z‖)) _ z at hd'
  rw [hf] at hd'
  intro w
  rw [hd'.fderiv]
  simp [mul_comm]

private theorem fderiv_inwardDistance (x σ : ℝ) (z : ℂ) :
    fderiv ℝ (inwardDistance x σ) z = σ • Complex.reCLM := by
  exact ((Complex.reCLM.hasFDerivAt.sub_const x).const_smul σ).fderiv

private theorem fderiv_const_mul_real (k : ℝ) (g : ℂ → ℝ) (z : ℂ) :
    fderiv ℝ (fun w => k * g w) z = k • fderiv ℝ g z :=
  congrFun (fderiv_const_smul_field (𝕜 := ℝ) (f := g) k) z

private theorem scaled_approximation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r B δ s k : ℝ} {v m : E}
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hB : ‖m‖ ≤ B)
    (hv : ‖v - s • m‖ < δ) (hs : |s - 1| < δ) (hk : |k - r| < δ) :
    ‖k • v - r • m‖ ≤ δ * ((|r| + 1) * (1 + B) + B) := by
  have hk' : |k| ≤ |r| + 1 := by
    calc
      |k| = |(k - r) + r| := by rw [sub_add_cancel]
      _ ≤ |k - r| + |r| := abs_add_le _ _
      _ ≤ _ := by linarith
  have hv' : ‖v - m‖ ≤ δ * (1 + B) := by
    calc
      ‖v - m‖ = ‖(v - s • m) + (s - 1) • m‖ := by
        rw [sub_smul, one_smul]
        congr 1
        abel
      _ ≤ ‖v - s • m‖ + |s - 1| * ‖m‖ := by
        simpa [norm_smul, Real.norm_eq_abs] using norm_add_le (v - s • m) ((s - 1) • m)
      _ ≤ δ + δ * B := add_le_add hv.le (mul_le_mul hs.le hB (norm_nonneg _) hδ.le)
      _ = _ := by ring
  calc
    ‖k • v - r • m‖ = ‖k • (v - m) + (k - r) • m‖ := by
      rw [smul_sub, sub_smul]
      congr 1
      abel
    _ ≤ |k| * ‖v - m‖ + |k - r| * ‖m‖ := by
      simpa [norm_smul, Real.norm_eq_abs] using norm_add_le (k • (v - m)) ((k - r) • m)
    _ ≤ (|r| + 1) * (δ * (1 + B)) + δ * B :=
      add_le_add (mul_le_mul hk' hv' (norm_nonneg _) (by positivity))
        (mul_le_mul hk.le hB (norm_nonneg _) hδ.le)
    _ = _ := by ring


private theorem riemann_innerDisk {H x : ℝ} {Φ : ℝ → AddCircle H → ℂ} {c : ℂ}
    (hH : 0 < H) {σ : ℝ} (hn : AnnulusNestingOn Φ id x x σ)
    (hc : c ∈ annulusInnerDisk Φ x) :
    IsRiemannComponent (annulusInnerDisk Φ x) c ∧
      connectedComponentIn (annulusInnerDisk Φ x) c = annulusInnerDisk Φ x := by
  obtain ⟨loop, hloop⟩ := hn.2.1 x ⟨le_rfl, le_rfl⟩
  obtain ⟨_, E, hside⟩ := section_sides hH (fun t => by simpa only [id_eq] using hloop t)
  obtain ⟨D', E', hside', hsc⟩ := regularJordanSeparation loop
  let D := annulusInnerDisk Φ x
  have hcomp := component_eq_side hside hc
  have hc' : c ∈ D' ∪ E' := by
    rw [hside'.union_eq, ← hside.union_eq]
    exact Or.inl hc
  have heq : D = D' := by
    rcases hc' with hi | ho
    · exact hcomp.symm.trans (component_eq_side hside' hi)
    · have hsub : E' ⊆ connectedComponentIn loop.traceᶜ c :=
        hside'.connected_outside.isPreconnected.subset_connectedComponentIn ho
          (fun _ hz => hside'.union_eq ▸ Or.inr hz)
      rw [hcomp] at hsub
      exact (hside'.unbounded_outside (hside.bounded_inside.subset hsub)).elim
  have hcomponent : connectedComponentIn D c = D :=
    hside.connected_inside.isPreconnected.connectedComponentIn hc
  refine ⟨⟨hside.open_inside, hc, ?_⟩, hcomponent⟩
  rw [hcomponent]
  refine ⟨heq ▸ hsc, ?_⟩
  intro hu
  apply hside.unbounded_outside
  have he : E = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro w hw
    exact hside.disjoint.le_bot ⟨(show w ∈ D from hu.symm ▸ mem_univ w), hw⟩
  rw [he]
  exact Bornology.isBounded_empty

private theorem inward_rectangle {I : Set ℝ} {K : Set ℂ} {x σ : ℝ}
    (hI : OrdConnected I) (hs : σ = 1 ∨ σ = -1)
    (hray : ∀ r : ℝ, 0 ≤ r → x + σ * r ∈ I)
    (hK : IsCompact K) (hne : K.Nonempty) (hsub : K ⊆ inwardHalfPlane x σ) :
    ∃ a b d e, K ⊆ returnRectangle a b d e ∧ returnRectangle a b d e ⊆ returnStrip I := by
  have hr : ∀ z ∈ K, z.re ∈ I := by
    intro z hz
    have ht : 0 < inwardDistance x σ z := hsub hz
    have heq : x + σ * inwardDistance x σ z = z.re := by
      rcases hs with rfl | rfl <;> simp [inwardDistance]
    exact heq ▸ hray _ ht.le
  obtain ⟨u, hu, hmin⟩ := hK.exists_isMinOn hne Complex.continuous_re.continuousOn
  obtain ⟨v, hv, hmax⟩ := hK.exists_isMaxOn hne Complex.continuous_re.continuousOn
  obtain ⟨d, -, hd⟩ := hK.exists_isMinOn hne Complex.continuous_im.continuousOn
  obtain ⟨e, -, he⟩ := hK.exists_isMaxOn hne Complex.continuous_im.continuousOn
  exact ⟨u.re, v.re, d.im, e.im,
    fun z hz => ⟨⟨isMinOn_iff.mp hmin z hz, isMaxOn_iff.mp hmax z hz⟩,
      ⟨isMinOn_iff.mp hd z hz, isMaxOn_iff.mp he z hz⟩⟩,
    fun _ hz => hI.out (hr u hu) (hr v hv) hz.1⟩

private theorem annulusChart_reduce (f chart : ℂ → ℂ) {p q : ℕ}
    (hp : 0 < p) (hq : 0 < q) (j : ℤ) :
    ∃ m : ℕ, m < returnSliceCount p q ∧
      annulusIterateChart f chart p q j = annulusIterateChart f chart p q m := by
  let L := returnSliceCount p q
  have hL : 0 < L := by
    by_contra! h
    have hh := returnSliceCount_mul p q
    have hzero : returnSliceCount p q = 0 := Nat.eq_zero_of_le_zero h
    rw [hzero, mul_zero] at hh
    change 0 = p + q at hh
    omega
  have hLi : 0 < (L : ℤ) := by exact_mod_cast hL
  let r := j % (L : ℤ)
  have hr : 0 ≤ r := Int.emod_nonneg _ hLi.ne'
  have hm : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr
  refine ⟨r.toNat, ?_, ?_⟩
  · have hm' : (r.toNat : ℤ) < (L : ℤ) := by rw [hm]; exact Int.emod_lt_of_pos j hLi
    exact_mod_cast hm'
  · have h := (annulusTime_periodic hp hq).int_mul (j / (L : ℤ)) r
    change annulusTime p q (r + j / (L : ℤ) * (L : ℤ)) = annulusTime p q r at h
    rw [show r + j / (L : ℤ) * (L : ℤ) = j from Int.emod_add_ediv_mul j L] at h
    change (fun z => (f^[annulusTime p q j]) (chart z)) =
      (fun z => (f^[annulusTime p q (r.toNat : ℤ)]) (chart z))
    rw [hm, h]

private theorem logarithmicDerivative_approx {F : ℂ → ℂ} {u : ℂ → ℝ} {z : ℂ}
    {H d η : ℝ} (hF : DifferentiableAt ℂ F z) (h0 : F z ≠ 0)
    (heq : u =ᶠ[𝓝 z] (fun w => H * (-Real.log ‖F w‖)))
    (hd : ‖fderiv ℝ u z - d • Complex.reCLM‖ < η) :
    ‖(H : ℂ) * (deriv F z / F z) - ((-d : ℝ) : ℂ)‖ < 2 * η := by
  let w := (H : ℂ) * (deriv F z / F z) - ((-d : ℝ) : ℂ)
  let D := fderiv ℝ u z - d • Complex.reCLM
  have hD (v : ℂ) : D v = -(w * v).re := by
    dsimp [D, w]
    rw [heq.fderiv_eq, fderiv_const_mul_real]
    simp only [sub_apply, smul_apply,
      smul_eq_mul, Complex.reCLM_apply, fderiv_negLogNorm hF h0, sub_mul,
      Complex.sub_re, Complex.re_ofReal_mul, mul_assoc]
    ring
  have hreal : |w.re| < η := by
    have h := D.le_opNorm (1 : ℂ)
    rw [hD, mul_one, norm_neg, Real.norm_eq_abs, norm_one, mul_one] at h
    exact h.trans_lt hd
  have himag : |w.im| < η := by
    have h := D.le_opNorm Complex.I
    rw [hD, Complex.mul_I_re, neg_neg, Real.norm_eq_abs, Complex.norm_I, mul_one] at h
    exact h.trans_lt hd
  exact (Complex.norm_le_abs_re_add_abs_im w).trans_lt (by linarith)

set_option maxHeartbeats 600000 in
theorem sliceGreenScaling_conditional (htotal : sliceFluxTotal_type) : sliceGreenScaling_type := by
  intro ι l f I chart p q a b x data hx
  obtain ⟨U, V, σ, c, hσ, hnest, hcenter, hflux⟩ := htotal data hx
  refine ⟨U, V, σ, c, hσ, hnest, hcenter, ?_⟩
  intro hray
  obtain ⟨hpole, hA, hslope, hmarks, _, _, hscale⟩ := hflux hray
  dsimp only
  intro K hK hKin ε hε
  by_cases hne : K.Nonempty
  swap
  · exact Eventually.of_forall fun _ _ z hz => (hne ⟨z, hz⟩).elim
  obtain ⟨s, t, d, e, hKR, hRI⟩ :=
    inward_rectangle data.2.2.2.2.1 hσ hray hK hne hKin
  let H i := returnHeight (p i) (q i) a b
  let Φ i := annulusPhi f (chart i) (U i) (V i) (p i) (q i) a b
  let D i := annulusInnerDisk (Φ i) x
  let L i := returnSliceCount (p i) (q i)
  let Ξ i (j : ℤ) := annulusIterateChart f (chart i) (p i) (q i) j
  let h i (j : ℤ) z := planeGreen (D i) (c i) (Ξ i j z)
  let A i := sliceHeightMaximum (L i) (fun j => h i j) (↑(x + σ) : ℂ)
  let v i (j : ℤ) z := h i j z / A i
  let u i (j : ℤ) z := H i * h i j z
  let T := inwardDistance x σ
  let r := 2 * Real.pi
  let model z := r * T z
  have hT : Continuous T := continuous_const.mul (Complex.continuous_re.sub continuous_const)
  obtain ⟨zmin, hzmin, hmin⟩ := hK.exists_isMinOn hne hT.continuousOn
  have htm : 0 < T zmin := hKin hzmin
  obtain ⟨B₀, hB₀⟩ := (hK.image hT).isBounded.exists_norm_le
  let B := max B₀ ‖σ • Complex.reCLM‖
  have hB : 0 ≤ B := (norm_nonneg _).trans (le_max_right _ _)
  let C := (|r| + 1) * (1 + B) + B
  have hC : 0 < C := by positivity
  have hr : 0 < r := by dsimp [r]; positivity
  let η := min (ε / 3) (r * T zmin / 2)
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  let δ := min 1 (η / (2 * C))
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have herr : δ * C < η := by
    have hb : δ ≤ η / (2 * C) := min_le_right _ _
    have hb' := (le_div_iff₀ (by positivity : 0 < 2 * C)).mp hb
    nlinarith
  change Tendsto (fun i => A i * H i) l.toFilter (𝓝 r) at hscale
  have hscale' : ∀ᶠ i in l.toFilter, |A i * H i - r| < δ := by
    simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp hscale) δ hδ
  have htest : IsAnnulusInterval I x x :=
    ⟨le_rfl, by simpa only [Icc_self, singleton_subset_iff] using hx⟩
  have hx0 : 0 ≤ σ * (x - x) := by simp
  filter_upwards [data.2.2.2.2.2.2.2.1, data.2.2.2.2.2.2.2.2.1 s t d e hRI,
    hnest x x htest, hcenter x hx hx0, hpole s t d e hRI, hA,
    hslope K hK hKin δ hδ, hmarks δ hδ, hscale'] with i htimes hchart hn hc hp hAi
      hslopei hmarki hki
  have hH : 0 < H i := period_positive htimes.1 htimes.2
    data.2.2.2.2.2.1 data.2.2.2.2.2.2.1
  obtain ⟨hRiemann, hcomponent⟩ := riemann_innerDisk hH hn hc.1
  intro j z hz
  obtain ⟨m, hm, hj⟩ := annulusChart_reduce f (chart i) htimes.1 htimes.2 j
  change Ξ i j = Ξ i (m : ℤ) at hj
  have hu : u i j = u i (m : ℤ) := by simp only [u, h, hj]
  have hru : u i (m : ℤ) = fun w => (A i * H i) * v i m w := by
    funext w
    have hAi' : A i ≠ 0 := ne_of_gt hAi.1
    change H i * h i (m : ℤ) w = (A i * H i) * (h i (m : ℤ) w / A i)
    field_simp [hAi']
  have hmark : |v i m (↑(x + σ) : ℂ) - 1| < δ := hmarki m hm
  obtain ⟨hv, hv'⟩ := hslopei m hm z hz
  have hval : ‖u i j z - model z‖ < η := by
    rw [hu, hru]
    exact (scaled_approximation hδ (min_le_left _ _)
      ((hB₀ _ ⟨z, hz, rfl⟩).trans (le_max_left _ _)) hv hmark hki).trans_lt herr
  have hder : ‖fderiv ℝ (u i j) z - fderiv ℝ model z‖ < η := by
    rw [hu, hru, fderiv_const_mul_real]
    have hv'' : ‖fderiv ℝ (v i m) z -
        v i m (↑(x + σ) : ℂ) • (σ • Complex.reCLM)‖ < δ := by
      simpa only [fderiv_const_mul_real, fderiv_inwardDistance] using hv'
    change ‖(A i * H i) • fderiv ℝ (v i m) z - fderiv ℝ (fun w => r * T w) z‖ < η
    rw [fderiv_const_mul_real, show fderiv ℝ T z = _ from fderiv_inwardDistance x σ z]
    exact (scaled_approximation hδ (min_le_left _ _) (le_max_right _ _) hv'' hmark hki).trans_lt herr
  have hpos : 0 < u i j z := by
    have hlow := mul_le_mul_of_nonneg_left (isMinOn_iff.mp hmin z hz) hr.le
    have hdiff := (abs_lt.mp (show |u i j z - model z| < η from hval)).1
    have hlim : η ≤ r * T zmin / 2 := min_le_right _ _
    change r * T zmin ≤ model z at hlow
    linarith [mul_pos hr htm]
  have hzD : Ξ i j z ∈ D i := by
    by_contra hnD
    have hz0 : planeGreen (D i) (c i) (Ξ i j z) = 0 :=
      planeGreen_zero (by rwa [hcomponent])
    exact hpos.ne' (show H i * planeGreen (D i) (c i) (Ξ i j z) = 0 by rw [hz0, mul_zero])
  have hz0 : Ξ i j z ≠ c i := by
    rw [hj]
    exact hp m hm z (hKR hz)
  have hηε : η ≤ ε / 3 := min_le_left _ _
  have hηε' : η < ε := by linarith
  refine ⟨hzD, hz0, hval.trans hηε', hder.trans hηε', ?_⟩
  intro ψ φ hpair hφ
  obtain ⟨W, hW, hWchart⟩ := hchart
  have hXi : DifferentiableAt ℂ (Ξ i j) z :=
    (data.1.iterate _ _).comp z (hWchart.1.2 z (hW (hKR hz)))
  have hψ : ψ 0 = c i := hφ ▸ hpair.2.2.2.2.2 (show c i ∈ D i from hc.1)
  have hinj : Set.InjOn φ (D i) := hpair.2.2.2.2.2.injOn
  have hF0 : (φ ∘ Ξ i j) z ≠ 0 := fun hn =>
    hz0 (hinj hzD hc.1 (hn.trans hφ.symm))
  have hF : DifferentiableAt ℂ (φ ∘ Ξ i j) z := (hpair.2.1.2 _ hzD).comp z hXi
  have heq : u i j =ᶠ[𝓝 z] (fun w => H i * (-Real.log ‖(φ ∘ Ξ i j) w‖)) := by
    have hDmem : ∀ᶠ w in 𝓝 z, Ξ i j w ∈ D i :=
      hXi.continuousAt.eventually (hRiemann.1.mem_nhds hzD)
    filter_upwards [hDmem, hXi.continuousAt.eventually_ne hz0] with w hw hw'
    change H i * planeGreen (D i) (c i) (Ξ i j w) = _
    have hpair' : D12Complex.BiholomorphicPair unitDisk (connectedComponentIn (D i) (c i)) ψ φ :=
      hcomponent.symm ▸ hpair
    have hwc : Ξ i j w ∈ connectedComponentIn (D i) (c i) := by rwa [hcomponent]
    exact congrArg (fun t : ℝ => H i * t) (planeGreen_eq_riemann hRiemann hpair' hψ hwc hw')
  have hder' : ‖fderiv ℝ (u i j) z - (r * σ) • Complex.reCLM‖ < η := by
    simpa only [model, fderiv_const_mul_real,
      show fderiv ℝ T z = σ • Complex.reCLM from fderiv_inwardDistance x σ z,
      smul_smul] using hder
  have hlog := logarithmicDerivative_approx hF hF0 heq hder'
  have hh : -(r * σ) = -2 * Real.pi * σ := by dsimp [r]; ring
  rw [hh] at hlog
  exact hlog.trans (by linarith)

end YeChenExp

theorem _root_.«YeChenExp».«sliceGreenScaling» : _root_.«Specs».«YeChenExp».«CFlux».«sliceGreenScaling_type» :=
  @_root_.«YeChenExp».«sliceGreenScaling_conditional» (@_root_.«YeChenExp».«sliceFluxTotal»)
theorem _root_.«YeChenExp».«straightCylinderNormalization» : _root_.«Specs».«YeChenExp».«CFlux».«straightCylinderNormalization_type» :=
  @_root_.«YeChenExp».«straightCylinderNormalization_conditional»
