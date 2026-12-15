import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticKernelSeparation
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZRadial
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSeparate
import Batteries.Tactic.OpenPrivate

noncomputable section

open Set LocalUniformity.Eisenstein SeparationSpec
open scoped ContDiff BigOperators Nat Pointwise

namespace OrdinaryV89.SexticKernelSeparation

abbrev kernel : Spec.kernelType := Spec.kernelValue

theorem parameters_in_range : Spec.parametersStatement := by
  intro A B C D R F qr qf qk hD hR hF hr hf hk hcut
  have hr₀ : 0 < qr / R := A.lower_pos.trans_le hr.2.1
  have hC : 0 ≤ C := by
    have h := hk.trans hcut
    exact nonneg_of_mul_nonneg_left h (div_pos hD (sq_pos_of_pos hR))
  constructor
  · rw [mul_div_mul_comm]
    exact ⟨mul_le_mul hr.2.1 hf.2.1 B.lower_pos.le hr₀.le,
      mul_le_mul hr.2.2 hf.2.2 (B.lower_pos.trans_le hf.2.1).le
        (A.lower_pos.trans_le A.lower_le_upper).le⟩
  · refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ hD]
    have hqr : qr ≤ A.upper * R := (div_le_iff₀ hR).mp hr.2.2
    have hqr₀ : 0 ≤ qr := by simpa using ((lt_div_iff₀ hR).mp hr₀).le
    calc
      qk * qr ^ 2 ≤ (C * (D / R ^ 2)) * (A.upper * R) ^ 2 :=
        mul_le_mul hcut (pow_le_pow_left₀ hqr₀ hqr 2) (sq_nonneg _) (by positivity)
      _ = C * A.upper ^ 2 * D := by field_simp

private abbrev Plane := Joint ℝ ℝ
private abbrev Parameters := ℝ × ℝ × Plane
private def positivePlane : Set Plane := WithLp.ofLp ⁻¹' (Ioi 0 ×ˢ Ioi 0)

private theorem positivePlane_open : IsOpen positivePlane :=
  (isOpen_Ioi.prod isOpen_Ioi).preimage (WithLp.homeomorphProd 2 ℝ ℝ).continuous

private def parameterDomain : Set Parameters :=
  Ioi 0 ×ˢ (Ici 0 ×ˢ positivePlane)

private theorem parameterDomain_unique : UniqueDiffOn ℝ parameterDomain := by
  unfold parameterDomain
  exact isOpen_Ioi.uniqueDiffOn.prod ((uniqueDiffOn_Ici 0).prod positivePlane_open.uniqueDiffOn)

private def planeInclusion : Plane →L[ℝ] Parameters :=
  (0 : Plane →L[ℝ] ℝ).prod ((0 : Plane →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Plane))

private theorem norm_planeInclusion : ‖planeInclusion‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun p => by simp [planeInclusion])

private theorem compact_derivative_bound {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {s K : Set E} {f : E → G} {j : ℕ}
    (hs : UniqueDiffOn ℝ s) (hK : IsCompact K) (hsub : K ⊆ s)
    (hf : ContDiffOn ℝ j f s) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ n ≤ j, ∀ x ∈ K, ‖iteratedFDerivWithin ℝ n f s x‖ ≤ M := by
  classical
  have hb (n : ℕ) (hn : n ≤ j) :=
    hK.exists_bound_of_continuousOn
      ((hf.continuousOn_iteratedFDerivWithin (by exact_mod_cast hn) hs).mono hsub)
  choose m hm using hb
  let b (n : ℕ) := if hn : n ≤ j then max 0 (m n hn) else 0
  have hb₀ (n : ℕ) : 0 ≤ b n := by by_cases hn : n ≤ j <;> simp [b, hn]
  refine ⟨1 + ∑ n ∈ Finset.range (j + 1), b n,
    le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hb₀ i), ?_⟩
  intro n hn x hx
  have hn' : n ∈ Finset.range (j + 1) := Finset.mem_range.mpr (by omega)
  calc
    _ ≤ m n hn := hm n hn x hx
    _ ≤ b n := by simp [b, hn]
    _ ≤ ∑ i ∈ Finset.range (j + 1), b i := Finset.single_le_sum (fun i _ => hb₀ i) hn'
    _ ≤ _ := by linarith

private theorem uniform_slice {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (A : CompactRatios) (T : ℝ) (f : Parameters → G) (j : ℕ)
    (hf : ContDiffOn ℝ j f parameterDomain) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ a ∈ Icc A.lower A.upper, ∀ c ∈ Icc 0 T,
      HasCjBound j (jointOuter (Spec.columnWindow A) (Spec.columnWindow A))
        (fun p => f (a, c, p)) M := by
  let lo := 1 / (4 * A.upper)
  let hi := 4 / A.lower
  let rect : Set Plane := WithLp.ofLp ⁻¹' (Icc lo hi ×ˢ Icc lo hi)
  have hlo : 0 < lo := by
    have := A.lower_pos.trans_le A.lower_le_upper
    positivity
  have hrect : IsCompact rect := by
    let e := WithLp.homeomorphProd 2 ℝ ℝ
    change IsCompact (e ⁻¹' (Icc lo hi ×ˢ Icc lo hi))
    rw [← e.image_symm]
    exact (isCompact_Icc.prod isCompact_Icc).image e.symm.continuous
  have hs : Icc A.lower A.upper ×ˢ (Icc 0 T ×ˢ rect) ⊆ parameterDomain := by
    intro z hz
    exact ⟨A.lower_pos.trans_le hz.1.1, hz.2.1.1,
      hlo.trans_le hz.2.2.1.1, hlo.trans_le hz.2.2.2.1⟩
  obtain ⟨M, hM, hb⟩ := compact_derivative_bound parameterDomain_unique
    (isCompact_Icc.prod (isCompact_Icc.prod hrect)) hs hf
  refine ⟨M, hM, ?_⟩
  intro a ha c hc p hp
  have hp' : p ∈ rect := ⟨⟨hp.1.1.le, hp.1.2.le⟩, hp.2.1.le, hp.2.2.le⟩
  have hK : (a, c, p) ∈ Icc A.lower A.upper ×ˢ (Icc 0 T ×ˢ rect) := ⟨ha, hc, hp'⟩
  let t : Parameters := (a, c, 0)
  let s := (fun z : Parameters => t + z) ⁻¹' parameterDomain
  have hs' : UniqueDiffOn ℝ s := by
    have he : s = Ioi (-a) ×ˢ (Ici (-c) ×ˢ positivePlane) := by
      ext z
      simp only [s, t, mem_preimage, parameterDomain, mem_prod, mem_Ioi, mem_Ici,
        Prod.fst_add, Prod.snd_add, zero_add]
      constructor
      · rintro ⟨h₁, h₂, h₃⟩
        exact ⟨by linarith, by linarith, h₃⟩
      · rintro ⟨h₁, h₂, h₃⟩
        exact ⟨by linarith, by linarith, h₃⟩
    rw [he]
    exact isOpen_Ioi.uniqueDiffOn.prod
      ((uniqueDiffOn_Ici _).prod positivePlane_open.uniqueDiffOn)
  have hadd (q : Plane) : t + planeInclusion q = (a, c, q) := by
    simp [t, planeInclusion]
  have hs_pre : planeInclusion ⁻¹' s = positivePlane := by
    ext q
    simp only [mem_preimage, s, hadd]
    exact ⟨fun h => h.2.2, fun h => ⟨A.lower_pos.trans_le ha.1, hc.1, h⟩⟩
  have hfun : (fun q => f (a, c, q)) = (fun z => f (t + z)) ∘ planeInclusion :=
    funext fun q => congrArg f (hadd q).symm
  have hFt : ContDiffOn ℝ j (fun z => f (t + z)) s :=
    hf.comp ((contDiff_const.add contDiff_id).contDiffOn) (fun _ h => h)
  have hsl : ContDiffOn ℝ j (fun q => f (a, c, q)) positivePlane := by
    rw [hfun, ← hs_pre]
    exact hFt.comp_continuousLinearMap planeInclusion
  have hpp : p ∈ positivePlane := (hs hK).2.2
  refine ⟨(hsl p hpp).contDiffAt (positivePlane_open.mem_nhds hpp), ?_⟩
  intro n hn
  rw [← iteratedFDerivWithin_of_isOpen _ positivePlane_open hpp, ← hs_pre, hfun]
  change ‖iteratedFDerivWithin ℝ n ((fun z => f (t + z)) ∘ planeInclusion)
    (planeInclusion ⁻¹' s) p‖ ≤ M
  rw [planeInclusion.iteratedFDerivWithin_comp_right hFt hs'
    (hs_pre ▸ positivePlane_open.uniqueDiffOn) (by rw [← mem_preimage, hs_pre]; exact hpp)
    (by exact_mod_cast hn)]
  have htrans := iteratedFDerivWithin_comp_add_left (𝕜 := ℝ) n t (planeInclusion p)
    (f := f) (s := s)
  have he : t +ᵥ s = parameterDomain := by
    ext z
    change z ∈ (fun x : Parameters => t + x) '' s ↔ z ∈ parameterDomain
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hz
      refine ⟨z - t, ?_, by abel_nf⟩
      change t + (z - t) ∈ parameterDomain
      rwa [show t + (z - t) = z by abel_nf]
  rw [he, hadd] at htrans
  rw [htrans]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hprod : (∏ _ : Fin n, ‖planeInclusion‖) ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => norm_planeInclusion)
  exact (mul_le_mul_of_nonneg_left hprod (norm_nonneg _)).trans
    (by simpa only [mul_one] using hb n hn _ hK)


private def radialFactor (radial : SchwartzMap ℂ ℂ) (v : ℝ) (z : Parameters) : ℂ :=
  let (a, c, p) := z
  (a⁻¹ : ℝ) *
    Complex.exp (((v * Real.log (p.fst / p.snd) : ℝ) : ℂ) * Complex.I) *
    RadialSpec.profile (fourier radial) (c / ((a * p.fst) * (a * p.snd)))

private theorem radialFactor_smooth {radial : SchwartzMap ℂ ℂ} {v : ℝ}
    (h : ContDiffOn ℝ ∞ (RadialSpec.profile (fourier radial)) (Ici 0)) :
    ContDiffOn ℝ ∞ (radialFactor radial v) parameterDomain := by
  have ha : ContDiff ℝ ∞ (fun z : Parameters => z.1) := by fun_prop
  have hc : ContDiff ℝ ∞ (fun z : Parameters => z.2.1) := by fun_prop
  have h₁ : ContDiff ℝ ∞ (fun z : Parameters => z.2.2.fst) :=
    (WithLp.fstL 2 ℝ ℝ ℝ).contDiff.comp (by fun_prop)
  have h₂ : ContDiff ℝ ∞ (fun z : Parameters => z.2.2.snd) :=
    (WithLp.sndL 2 ℝ ℝ ℝ).contDiff.comp (by fun_prop)
  intro z hz
  have ha₀ : 0 < z.1 := hz.1
  have hc₀ : 0 ≤ z.2.1 := hz.2.1
  have h₁₀ : 0 < z.2.2.fst := hz.2.2.1
  have h₂₀ : 0 < z.2.2.snd := hz.2.2.2
  have harg := hc.contDiffAt.div
    ((ha.mul h₁).mul (ha.mul h₂)).contDiffAt
    (show (z.1 * z.2.2.fst) * (z.1 * z.2.2.snd) ≠ 0 by positivity)
  have hprofile : ContDiffWithinAt ℝ ∞ (fun t : Parameters =>
      RadialSpec.profile (fourier radial) (t.2.1 / ((t.1 * t.2.2.fst) * (t.1 * t.2.2.snd))))
      parameterDomain z := by
    apply (h _ (show 0 ≤ z.2.1 / ((z.1 * z.2.2.fst) * (z.1 * z.2.2.snd)) by positivity)).comp z
      harg.contDiffWithinAt
    intro t ht
    have h₁t : 0 < t.2.2.fst := ht.2.2.1
    have h₂t : 0 < t.2.2.snd := ht.2.2.2
    exact div_nonneg ht.2.1 (mul_pos (mul_pos ht.1 h₁t) (mul_pos ht.1 h₂t)).le
  have hlog := (Real.contDiffAt_log.mpr (div_pos h₁₀ h₂₀).ne').comp z
    (h₁.contDiffAt.div h₂.contDiffAt h₂₀.ne')
  have hexp := ((Complex.ofRealCLM.contDiff.contDiffAt.comp z
    ((contDiffAt_const (c := v)).mul hlog)).mul (contDiffAt_const (c := Complex.I))).cexp
  have hinv := Complex.ofRealCLM.contDiff.contDiffAt.comp z (ha.contDiffAt.inv ha₀.ne')
  exact (hinv.mul hexp).contDiffWithinAt.mul hprofile

private theorem mul_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {j : ℕ} {s : Set E} (hs : IsOpen s) {f g : E → ℂ} {M N : ℝ}
    (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hf : HasCjBound j s f M) (hg : HasCjBound j s g N) :
    HasCjBound j s (fun x => f x * g x) (2 ^ j * M * N) := by
  intro x hx
  refine ⟨(hf x hx).1.mul (hg x hx).1, ?_⟩
  intro i hi
  have hb := norm_iteratedFDerivWithin_mul_le
    (fun y hy => (hf y hy).1.contDiffWithinAt)
    (fun y hy => (hg y hy).1.contDiffWithinAt) hs.uniqueDiffOn hx (by exact_mod_cast hi)
  simp only [iteratedFDerivWithin_of_isOpen _ hs hx] at hb
  refine hb.trans ?_
  calc
    _ ≤ ∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ) * M * N := by
      gcongr with k hk
      · exact (hf x hx).2 k (by have := Finset.mem_range.1 hk; omega)
      · exact (hg x hx).2 (i - k) (by omega)
    _ = 2 ^ i * M * N := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
      norm_num
    _ ≤ _ := by gcongr; norm_num

private theorem test_dilate_bound (A : CompactRatios) (B : ℕ → ℝ) :
    ∃ M : ℝ, 1 ≤ M ∧
      ∀ W : SexticEnergy.Spec.weightValue, SexticEnergy.Spec.weightBoundsValue B W →
        ∀ a ∈ Icc A.lower A.upper, ∀ L : Plane →L[ℝ] ℝ, ‖L‖ ≤ 1 →
          HasCjBound 90 univ (fun p => W.val (a * L p)) M := by
  let U := 1 + ∑ k ∈ Finset.range 91, max 0 (B k)
  let D := max 1 A.upper
  have hU : 1 ≤ U := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => le_max_left _ _)
  have hD : 1 ≤ D := le_max_left _ _
  refine ⟨((Nat.factorial 90 : ℕ) : ℝ) * U * D ^ 90, ?_, ?_⟩
  · exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.factorial_pos 90) hU)
      (one_le_pow₀ hD)
  intro W hW a ha L hL p _
  let F : Plane →L[ℝ] ℝ := a • L
  have hF : ‖F‖ ≤ D := by
    rw [show ‖F‖ = |a| * ‖L‖ by simp [F, norm_smul]]
    rw [abs_of_nonneg (A.lower_pos.trans_le ha.1).le]
    exact (mul_le_mul_of_nonneg_left hL (A.lower_pos.trans_le ha.1).le).trans
      (by simpa only [mul_one] using ha.2.trans (le_max_right 1 A.upper))
  have hw : ContDiff ℝ ∞ W.val := W.property.1
  have hcomp : ContDiff ℝ ∞ (W.val ∘ F) := hw.comp F.contDiff
  refine ⟨(hcomp.of_le (by simp)).contDiffAt, ?_⟩
  intro n hn
  have hg (k : ℕ) (hk : k ≤ n) : ‖iteratedFDeriv ℝ k W.val (F p)‖ ≤ U := by
    have hk' : k ∈ Finset.range 91 := Finset.mem_range.mpr (by omega)
    calc
      _ ≤ B k := (hW k (F p) (mem_univ _)).2 k le_rfl
      _ ≤ max 0 (B k) := le_max_right _ _
      _ ≤ ∑ i ∈ Finset.range 91, max 0 (B i) :=
        Finset.single_le_sum (fun i _ => le_max_left 0 (B i)) hk'
      _ ≤ U := by dsimp [U]; linarith
  have hd (k : ℕ) (hk : 1 ≤ k) (_ : k ≤ n) : ‖iteratedFDeriv ℝ k F p‖ ≤ D ^ k := by
    rcases k with _ | k
    · omega
    rcases k with _ | k
    · simpa [norm_iteratedFDeriv_one, F.fderiv] using hF
    · rw [← norm_iteratedFDeriv_fderiv, show fderiv ℝ ⇑F = fun _ => F from funext fun _ => F.fderiv,
        iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]
      positivity
  exact (norm_iteratedFDeriv_comp_le hw F.contDiff (by simp) p hg hd).trans (by gcongr)

private theorem kernel_eq_on_positive {radial : SchwartzMap ℂ ℂ} {v a c : ℝ}
    {W : ℝ → ℂ} {p : Plane} (ha : 0 < a) (hp : p ∈ positivePlane) :
    kernel radial v W a c p =
      (W (a * p.fst) * star (W (a * p.snd))) * radialFactor radial v (a, c, p) := by
  have h₁ : 0 < p.fst := hp.1
  have h₂ : 0 < p.snd := hp.2
  have hsq : p.fst * p.snd / ((a * p.fst) * (a * p.snd)) = (a⁻¹) ^ 2 := by
    field_simp
  simp only [kernel, Spec.kernelValue, radialFactor]
  rw [hsq, Real.sqrt_sq_eq_abs, abs_of_nonneg (inv_nonneg.mpr ha.le)]
  ring

private theorem kernel_derivatives_open
    (A : CompactRatios) (T v : ℝ) (B : ℕ → ℝ) (Φ : ℝ → ℝ)
    (radial : SchwartzMap ℂ ℂ) (CΦ : ℝ)
    (hΦ : SexticIdeals.Spec.majorantValue Φ radial CΦ) :
    ∃ U : ℝ, 0 < U ∧
      ∀ (W : SexticEnergy.Spec.weightValue), SexticEnergy.Spec.weightBoundsValue B W →
        ∀ a ∈ Icc A.lower A.upper, ∀ c ∈ Icc 0 T,
          HasCjBound 90 (jointOuter (Spec.columnWindow A) (Spec.columnWindow A))
            (kernel radial v W.val a c) U := by
  obtain ⟨_, _, _, hradial⟩ := Radial.transform (fun s => (Φ s : ℂ)) radial hΦ.2.2.2.2.1
  obtain ⟨M, hM, hm⟩ := uniform_slice A T (radialFactor radial v) 90
    ((radialFactor_smooth hradial).of_le (by simp))
  obtain ⟨N, hN, hn⟩ := test_dilate_bound A B
  let O := jointOuter (Spec.columnWindow A) (Spec.columnWindow A)
  have hO : IsOpen O := ((Spec.columnWindow A).open_outer.prod
    (Spec.columnWindow A).open_outer).preimage (WithLp.homeomorphProd 2 ℝ ℝ).continuous
  have hpos : O ⊆ positivePlane := by
    have hlo : 0 < 1 / (4 * A.upper) := by
      have := A.lower_pos.trans_le A.lower_le_upper
      positivity
    intro p hp
    exact ⟨hlo.trans hp.1.1, hlo.trans hp.2.1⟩
  refine ⟨2 ^ 90 * (2 ^ 90 * N * N) * M, by positivity, ?_⟩
  intro W hW a ha c hc
  have hfst : ‖WithLp.fstL 2 ℝ ℝ ℝ‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun p => by simpa using WithLp.norm_fst_le ℝ p)
  have hsnd : ‖WithLp.sndL 2 ℝ ℝ ℝ‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun p => by simpa using WithLp.norm_snd_le ℝ p)
  have hleft : HasCjBound 90 O (fun p => W.val (a * p.fst)) N :=
    fun p _ => hn W hW a ha _ hfst p (mem_univ _)
  have hright : HasCjBound 90 O (fun p => star (W.val (a * p.snd))) N := by
    let f := fun p : Plane => W.val (a * p.snd)
    have hf : ContDiff ℝ ∞ f := W.property.1.comp
      (contDiff_const.mul (WithLp.sndL 2 ℝ ℝ ℝ).contDiff)
    intro p _
    refine ⟨Complex.conjLIE.contDiff.contDiffAt.comp p (hf.of_le (by simp)).contDiffAt, ?_⟩
    intro k hk
    exact (Complex.conjLIE.norm_iteratedFDeriv_comp_left f p k).le.trans
      ((hn W hW a ha _ hsnd p (mem_univ _)).2 k hk)
  have hb := mul_bound hO (by positivity) (zero_le_one.trans hM) (mul_bound hO (by positivity)
    (by positivity) hleft hright) (hm a ha c hc)
  intro p hp
  have he : kernel radial v W.val a c =ᶠ[nhds p]
      fun q => (W.val (a * q.fst) * star (W.val (a * q.snd))) * radialFactor radial v (a, c, q) := by
    filter_upwards [positivePlane_open.mem_nhds (hpos hp)] with q hq
    exact kernel_eq_on_positive (A.lower_pos.trans_le ha.1) hq
  refine ⟨(hb p hp).1.congr_of_eventuallyEq he, fun k hk => ?_⟩
  rw [(he.iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds]
  exact (hb p hp).2 k hk

theorem kernel_derivatives : Spec.derivativeStatement := by
  intro A T v B Φ radial CΦ hΦ
  have hu := A.lower_pos.trans_le A.lower_le_upper
  let A' : CompactRatios :=
    ⟨A.lower / 2, 2 * A.upper, div_pos A.lower_pos (by norm_num), by linarith [A.lower_le_upper]⟩
  obtain ⟨U, hU, hder⟩ := kernel_derivatives_open A' T v B Φ radial CΦ hΦ
  have hLower : 1 / (4 * A'.upper) < 1 / (4 * A.upper) := by
    dsimp [A']
    gcongr
    linarith
  have hUpper : 4 / A.lower < 4 / A'.lower := by
    dsimp [A']
    gcongr <;> linarith [A.lower_pos]
  refine ⟨U, hU, fun W hW a ha c hc p hp => ?_⟩
  exact hder W hW a ⟨by dsimp [A']; linarith [ha.1, A.lower_pos],
    by dsimp [A']; linarith [ha.2]⟩ c hc p
    ⟨⟨hLower.trans_le hp.1.1, hp.1.2.trans_lt hUpper⟩,
      ⟨hLower.trans_le hp.2.1, hp.2.2.trans_lt hUpper⟩⟩

private def middleInterval (A : CompactRatios) : Set ℝ :=
  Ioo (1 / (3 * A.upper)) (3 / A.lower)

private def samplingWindow (A : CompactRatios) : Window ℝ where
  core := Icc (1 / (3 * A.upper)) (3 / A.lower)
  outer := (Spec.columnWindow A).outer
  compact_core := isCompact_Icc
  open_outer := (Spec.columnWindow A).open_outer
  core_subset := by
    intro x hx
    have hu := A.lower_pos.trans_le A.lower_le_upper
    exact ⟨(lt_of_lt_of_le (by gcongr; linarith) hx.1),
      lt_of_le_of_lt hx.2 (by gcongr <;> first | exact A.lower_pos | norm_num)⟩

private def cutoffWindow (A : CompactRatios) : Window ℝ where
  core := (Spec.columnWindow A).core
  outer := middleInterval A
  compact_core := (Spec.columnWindow A).compact_core
  open_outer := isOpen_Ioo
  core_subset := by
    intro x hx
    have hu := A.lower_pos.trans_le A.lower_le_upper
    exact ⟨lt_of_lt_of_le (by gcongr; linarith) hx.1,
      lt_of_le_of_lt hx.2 (by gcongr <;> first | exact A.lower_pos | norm_num)⟩

open private cutoff derivBound rowNorm_scale from
  MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSeparate

private theorem filtered_rows (A : CompactRatios) {χ : ℝ → ℂ} (hχ : ContDiff ℝ ∞ χ)
    (hs : tsupport χ ⊆ middleInterval A) {M : ℝ} (hM : 1 ≤ M)
    (hb : HasCjBound 40 univ χ M)
    {ι β : Type} (rows : Finset ι) (cols : Finset β) (b : ι → β → ℂ)
    (y : β → ℝ) (L : ℝ) (hL : SmoothRows (Spec.columnWindow A) 40 rows cols b y L) :
    letI := Classical.propDecidable
    SmoothRows (samplingWindow A) 40 rows
      (cols.filter fun i => y i ∈ (samplingWindow A).core)
      (fun k i => b k i * χ (y i)) y ((2 ^ 40 * M) * L) := by
  classical
  let Q : ℝ := 2 ^ 40 * M
  have hQ : 0 < Q := by positivity
  refine ⟨mul_nonneg hQ.le hL.1, ?_⟩
  intro test ht _ htb
  let g : ℝ → ℂ := fun x => χ x * test x
  let t : ℝ → ℂ := fun x => (Q⁻¹ : ℝ) • g x
  have hg : ContDiff ℝ ∞ g := hχ.mul ht
  have hgb : HasCjBound 40 univ g Q := by
    simpa only [mul_one] using mul_bound isOpen_univ (zero_le_one.trans hM) zero_le_one hb htb
  have ht' : ContDiff ℝ ∞ t := hg.const_smul _
  have htS : tsupport t ⊆ (Spec.columnWindow A).outer := by
    have htg : tsupport t ⊆ tsupport g := closure_mono fun x hx => by
      by_contra h
      exact hx (by simp [t, Function.notMem_support.mp h])
    exact htg.trans (tsupport_mul_subset_left.trans (hs.trans
      ((Ioo_subset_Icc_self : middleInterval A ⊆ (samplingWindow A).core).trans
        (samplingWindow A).core_subset)))
  have htB : HasCjBound 40 univ t 1 := by
    intro x hx
    refine ⟨(ht'.of_le (by simp)).contDiffAt, ?_⟩
    intro i hi
    dsimp only [t]
    rw [iteratedFDeriv_const_smul_apply' ((hg.of_le (by simp)).contDiffAt),
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hQ.le)]
    exact (mul_le_mul_of_nonneg_left ((hgb x hx).2 i hi) (inv_nonneg.mpr hQ.le)).trans
      (by rw [inv_mul_cancel₀ hQ.ne'])
  have he : columnSum (cols.filter fun i => y i ∈ (samplingWindow A).core)
      (fun k i => b k i * χ (y i)) y test =
      fun k => (Q : ℂ) * columnSum cols b y t k := by
    funext k
    simp only [columnSum, Finset.mul_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : y i ∈ (samplingWindow A).core
    · rw [ite_eq_left hi]
      have hne : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
      simp only [t, g, Complex.real_smul, Complex.ofReal_inv]
      field_simp
    · have hzero := image_eq_zero_of_notMem_tsupport
        (show y i ∉ tsupport χ from fun h => hi (Ioo_subset_Icc_self (hs h)))
      simp [hi, t, g, hzero]
  rw [he, rowNorm_scale _ _ _ hQ.le]
  exact mul_le_mul_of_nonneg_left (hL.2 t ht' htS htB) hQ.le

private theorem weight_zero_outside (A : CompactRatios) (W : SexticEnergy.Spec.weightValue)
    {a y : ℝ} (ha : a ∈ Icc A.lower A.upper) (hy : y ∉ (Spec.columnWindow A).core) :
    W.val (a * y) = 0 := by
  by_contra h
  have hW : a * y ∈ Icc (1 / 2 : ℝ) 2 := W.property.2 h
  have ha₀ := A.lower_pos.trans_le ha.1
  have hu := A.lower_pos.trans_le A.lower_le_upper
  apply hy
  have hy₀ : 0 ≤ y := nonneg_of_mul_nonneg_right
    ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans hW.1) ha₀
  constructor
  · apply (div_le_iff₀ (mul_pos (by norm_num) hu)).mpr
    have hle := mul_le_mul_of_nonneg_right ha.2 hy₀
    nlinarith [hW.1]
  · apply (le_div_iff₀ A.lower_pos).mpr
    exact (mul_comm y A.lower ▸ mul_le_mul_of_nonneg_right ha.1 hy₀).trans
      (mul_comm a y ▸ hW.2)

theorem kernel_separation : Spec.separationStatement := by
  classical
  intro A T v B Φ radial CΦ hΦ
  obtain ⟨U, hU, hder⟩ := kernel_derivatives A T v B Φ radial CΦ hΦ
  obtain ⟨χ, hχ, hc, hs, hχone⟩ := cutoff (cutoffWindow A)
  obtain ⟨M, hM, hb⟩ := derivBound 40 hχ hc
  have hχB : HasCjBound 40 univ χ M :=
    fun x _ => ⟨(hχ.of_le (by simp)).contDiffAt, fun n hn => hb n hn x⟩
  let Q : ℝ := 2 ^ 40 * M
  obtain ⟨C, hC, hsep⟩ :=
    Separation.bilinear ℝ ℝ (samplingWindow A) (samplingWindow A) 40 90 (by simp)
  refine ⟨C * U * Q ^ 2, by positivity, ?_⟩
  intro W hW a ha ι β γ rows cols₁ cols₂ b₁ b₂ y₁ y₂ c L₁ L₂ hrows hL₁ hL₂
  let cs₁ := cols₁.filter fun i => y₁ i ∈ (samplingWindow A).core
  let cs₂ := cols₂.filter fun i => y₂ i ∈ (samplingWindow A).core
  let a₁ := fun k i => b₁ k i * χ (y₁ i)
  let a₂ := fun k i => b₂ k i * χ (y₂ i)
  let K := fun k => kernel radial v W.val a (c k)
  have hbound := hsep rows cs₁ cs₂ a₁ a₂ y₁ y₂ K U (Q * L₁) (Q * L₂) hU.le
    (fun i hi => (Finset.mem_filter.mp hi).2) (fun i hi => (Finset.mem_filter.mp hi).2)
    (fun k hk p hp => hder W hW a ha (c k) (hrows k hk) p
      ⟨⟨hp.1.1.le, hp.1.2.le⟩, ⟨hp.2.1.le, hp.2.2.le⟩⟩)
    (filtered_rows A hχ hs hM hχB rows cols₁ b₁ y₁ L₁ hL₁)
    (filtered_rows A hχ hs hM hχB rows cols₂ b₂ y₂ L₂ hL₂)
  have hcsub : (Spec.columnWindow A).core ⊆ (samplingWindow A).core :=
    (cutoffWindow A).core_subset.trans Ioo_subset_Icc_self
  have he (k : ι) :
      (∑ i ∈ cs₁, ∑ j ∈ cs₂, a₁ k i * a₂ k j * K k (join (y₁ i) (y₂ j))) =
      ∑ i ∈ cols₁, ∑ j ∈ cols₂, b₁ k i * b₂ k j * K k (join (y₁ i) (y₂ j)) := by
    simp only [cs₁, cs₂, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : y₁ i ∈ (Spec.columnWindow A).core
    · rw [ite_eq_left (hcsub hi)]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : y₂ j ∈ (Spec.columnWindow A).core
      · rw [ite_eq_left (hcsub hj)]
        simp [a₁, a₂, hχone _ hi, hχone _ hj]
      · have hz : K k (join (y₁ i) (y₂ j)) = 0 := by
          simp [K, kernel, Spec.kernelValue, join, weight_zero_outside A W ha hj]
        simp [hz]
    · have hz (j : γ) : K k (join (y₁ i) (y₂ j)) = 0 := by
        simp [K, kernel, Spec.kernelValue, join, weight_zero_outside A W ha hi]
      simp [hz]
  simp_rw [he] at hbound
  exact hbound.trans (le_of_eq (by ring))

end OrdinaryV89.SexticKernelSeparation
