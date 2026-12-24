import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClKoenigs
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClImplicit
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.Params
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Cycles
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.FunctionSeries

noncomputable section

open Set Filter Function Metric
open scoped Topology
namespace YeChenII

open ClKoenigsSpec

private theorem norm_fderiv_le_cauchy {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → ℂ} {x : E} {r M : ℝ}
    (hr : 0 < r) (hM : 0 ≤ M) (hf : DifferentiableOn ℂ f (closedBall x r))
    (hb : ∀ y ∈ closedBall x r, ‖f y‖ ≤ M) :
    ‖fderiv ℂ f x‖ ≤ M / r := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (div_nonneg hM hr.le)
  intro v hv
  let line := fun z : ℂ => x + z • v
  have hl (z : ℂ) : HasDerivAt line v z := by
    simpa [line] using ((hasDerivAt_id z).smul_const v).const_add x
  have hx : line 0 = x := by simp [line]
  have hm : MapsTo line (closedBall 0 r) (closedBall x r) := by
    intro z hz
    simpa [line, mem_closedBall, dist_eq_norm, norm_smul, hv] using hz
  have hd := hf.comp (fun z _ => (hl z).differentiableAt.differentiableWithinAt) hm
  have hdf : HasFDerivAt f (fderiv ℂ f x) (line 0) := by
    rw [hx]
    exact (hf.differentiableAt (closedBall_mem_nhds _ hr)).hasFDerivAt
  have hc := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
    ⟨hd.mono ball_subset_closedBall, hd.continuousOn.mono closure_ball_subset_closedBall⟩
    (fun z hz => hb (line z) (hm (sphere_subset_closedBall hz)))
  rwa [(hdf.comp_hasDerivAt 0 (hl 0)).deriv] at hc

private theorem differentiableOn_of_uniform_limit {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} {F : ℕ → E → ℂ} {f : E → ℂ}
    (hU : IsOpen U) (hF : ∀ n, DifferentiableOn ℂ (F n) U)
    (hf : TendstoUniformlyOn F f atTop U) : DifferentiableOn ℂ f U := by
  classical
  intro x hx
  obtain ⟨R, hR, hRU⟩ := Metric.isOpen_iff.mp hU x hx
  let r := R / 3
  have hr : 0 < r := by dsimp [r]; linarith
  have hsub (y : E) (hy : y ∈ ball x r) : closedBall y r ⊆ U := by
    intro z hz
    apply hRU
    rw [mem_ball] at hy ⊢
    rw [mem_closedBall] at hz
    have hd := dist_triangle z y x
    dsimp [r] at *
    linarith
  let D := fun n y => fderiv ℂ (F n) y
  have hC : UniformCauchySeqOn D atTop (ball x r) := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    have hεr : 0 < ε * r / 4 := by positivity
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (Metric.tendstoUniformlyOn_iff.mp hf _ hεr)
    refine ⟨N, fun n hn m hm y hy => ?_⟩
    have hyU := hsub y hy (mem_closedBall_self hr.le)
    have hdiff : fderiv ℂ (F n - F m) y = D n y - D m y :=
      ((hF n).differentiableAt (hU.mem_nhds hyU)).hasFDerivAt.sub
        ((hF m).differentiableAt (hU.mem_nhds hyU)).hasFDerivAt |>.fderiv
    have hnorm := norm_fderiv_le_cauchy hr (show 0 ≤ ε * r / 2 by positivity)
      (((hF n).sub (hF m)).mono (hsub y hy)) (fun z hz => by
        change ‖F n z - F m z‖ ≤ ε * r / 2
        rw [← dist_eq_norm]
        have h₁ := hN n hn z (hsub y hy hz)
        have h₂ := hN m hm z (hsub y hy hz)
        linarith [dist_triangle (F n z) (f z) (F m z), dist_comm (F n z) (f z)])
    rw [dist_eq_norm, ← hdiff]
    exact hnorm.trans_lt ((div_lt_iff₀ hr).mpr (by nlinarith))
  have hball : ball x r ⊆ U := fun y hy => hsub y hy (mem_closedBall_self hr.le)
  have hex : ∀ y ∈ ball x r, ∃ l, Tendsto (fun n => D n y) atTop (𝓝 l) :=
    fun y hy => cauchy_iff_exists_le_nhds.mp (hC.cauchy_map hy) |>.elim
      (fun l hl => ⟨l, hl⟩)
  let M := fun y => if hy : y ∈ ball x r then (hex y hy).choose else 0
  have hM := hC.tendstoUniformlyOn_of_tendsto
    (f := M) (fun y hy => by
      change Tendsto _ _ (𝓝 (if h : y ∈ ball x r then (hex y h).choose else 0))
      rw [dite_eq_left hy]
      exact (hex y hy).choose_spec)
  exact (hasFDerivAt_of_tendsto_locally_uniformly_on' isOpen_ball
    hM.tendstoLocallyUniformlyOn (fun n => (hF n).mono hball)
    (fun y hy => hf.tendsto_at (hball hy)) (mem_ball_self hr)).differentiableAt.differentiableWithinAt


private theorem centered_quadratic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {b₀ : E} {R ρ : ℝ} {G : E × ℂ → ℂ}
    (hR : 0 < R) (hρ : 0 < ρ)
    (hG : DifferentiableOn ℂ G (ball b₀ R ×ˢ ball 0 ρ))
    (hzero : ∀ b ∈ ball b₀ R, G (b, 0) = 0) :
    ∃ q > 0, q ≤ R ∧ q ≤ ρ ∧ ∃ C > 0,
      DifferentiableOn ℂ (fun b => deriv (fun z => G (b, z)) 0) (ball b₀ q) ∧
      ∀ b ∈ ball b₀ q, ∀ z ∈ ball 0 q,
        ‖G (b, z) - deriv (fun w => G (b, w)) 0 * z‖ ≤ C * ‖z‖ ^ 2 := by
  let U := ball b₀ R ×ˢ ball (0 : ℂ) ρ
  have hopen : IsOpen U := isOpen_ball.prod isOpen_ball
  let e : E × ℂ := (b₀, 0)
  have he : e ∈ U := ⟨mem_ball_self hR, mem_ball_self hρ⟩
  have hc := (holomorphicFDerivContinuous hopen hG).continuousAt (hopen.mem_nhds he)
  let M := ‖fderiv ℂ G e‖ + 1
  have hM : 0 < M := by dsimp [M]; positivity
  have hlocal : ∀ᶠ x in 𝓝 e, x ∈ U ∧ ‖fderiv ℂ G x‖ < M :=
    (show ∀ᶠ x in 𝓝 e, x ∈ U from hopen.mem_nhds he).and (hc.norm.eventually_lt continuousAt_const (by dsimp [M]; linarith))
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.mp hlocal
  let q := min (min R ρ) (δ / 3)
  have hq : 0 < q := lt_min (lt_min hR hρ) (by positivity)
  have hqR : q ≤ R := (min_le_left _ _).trans (min_le_left _ _)
  have hqρ : q ≤ ρ := (min_le_left _ _).trans (min_le_right _ _)
  have hp (b : E) (hb : b ∈ ball b₀ q) (z : ℂ) (hz : ‖z‖ ≤ 2 * q) :
      (b, z) ∈ U ∧ ‖fderiv ℂ G (b, z)‖ < M := by
    apply hδU
    rw [mem_ball, Prod.dist_eq, max_lt_iff, dist_zero_right]
    have hqδ : q ≤ δ / 3 := min_le_right _ _
    rw [mem_ball] at hb
    exact ⟨by linarith, by linarith⟩
  have hs (b : E) (hb : b ∈ ball b₀ q) :
      DifferentiableOn ℂ (fun z => G (b, z)) (ball 0 (2 * q)) := by
    exact hG.comp ((differentiableOn_const b).prodMk differentiableOn_id)
      (fun z hz => (hp b hb z (by simpa using (mem_ball.mp hz).le)).1)
  let C := M / (q / 2)
  have hC : 0 < C := by dsimp [C]; positivity
  have hDb (b : E) (hb : b ∈ ball b₀ q) (z : ℂ) (hz : z ∈ ball (0 : ℂ) (2 * q)) :
      ‖deriv (fun w => G (b, w)) z‖ ≤ M := by
    have hpair := hp b hb z (by simpa using (mem_ball.mp hz).le)
    have hline : HasDerivAt (fun w : ℂ => (b, w)) (0, 1) z :=
      (hasDerivAt_const z b).prodMk (hasDerivAt_id z)
    have hd := ((hG.differentiableAt (hopen.mem_nhds hpair.1)).hasFDerivAt).comp_hasDerivAt z hline
    change ‖deriv (G ∘ Prod.mk b) z‖ ≤ M
    rw [hd.deriv]
    exact ((fderiv ℂ G (b, z)).le_opNorm (0, 1)).trans (by simpa [Prod.norm_def] using hpair.2.le)
  have hQ : ∀ b ∈ ball b₀ q, ∀ z ∈ ball (0 : ℂ) q,
      ‖G (b, z) - deriv (fun w => G (b, w)) 0 * z‖ ≤ C * ‖z‖ ^ 2 := by
    intro b hb z hz
    let g := fun w : ℂ => G (b, w)
    have hg : DifferentiableOn ℂ g (ball 0 (2 * q)) := hs b hb
    have hg' := (hg.analyticOnNhd isOpen_ball).deriv.differentiableOn
    have hd' (w : ℂ) (hw : w ∈ closedBall 0 ‖z‖) : ‖deriv (deriv g) w‖ ≤ C := by
      have hsub : closedBall w (q / 2) ⊆ ball 0 (2 * q) := by
        intro v hv
        rw [mem_closedBall] at hw hv
        rw [mem_ball] at hz ⊢
        simp only [dist_zero_right] at hw hz ⊢
        have ht := dist_triangle v w (0 : ℂ)
        simp only [dist_zero_right] at ht
        linarith
      rw [norm_deriv_eq_norm_fderiv]
      exact norm_fderiv_le_cauchy (half_pos hq) hM.le (hg'.mono hsub)
        (fun v hv => hDb b hb v (hsub hv))
    have hsub : closedBall (0 : ℂ) ‖z‖ ⊆ ball 0 (2 * q) := by
      apply closedBall_subset_ball
      simpa using (mem_ball.mp hz).trans (show q < 2 * q by linarith)
    have h₀ : 0 ∈ closedBall (0 : ℂ) ‖z‖ := mem_closedBall_self (norm_nonneg _)
    have hz' : z ∈ closedBall (0 : ℂ) ‖z‖ := by simp [mem_closedBall]
    have hdiff (w : ℂ) (hw : w ∈ closedBall 0 ‖z‖) :
        ‖deriv g w - deriv g 0‖ ≤ C * ‖z‖ := by
      have h := Convex.norm_image_sub_le_of_norm_deriv_le
        (fun v hv => hg'.differentiableAt (isOpen_ball.mem_nhds (hsub hv))) hd'
        (convex_closedBall _ _) h₀ hw
      simp only [sub_zero] at h
      exact h.trans (mul_le_mul_of_nonneg_left (by simpa [mem_closedBall] using hw) hC.le)
    let A := fun w => g w - deriv g 0 * w
    have hA (v : ℂ) (hv : v ∈ closedBall 0 ‖z‖) :
        HasDerivAt A (deriv g v - deriv g 0) v := by
      simpa [A, Pi.sub_def] using (hg.differentiableAt (isOpen_ball.mem_nhds (hsub hv))).hasDerivAt.sub
        ((hasDerivAt_id v).const_mul (deriv g 0))
    have h := (convex_closedBall (0 : ℂ) ‖z‖).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun v hv => (hA v hv).hasDerivWithinAt) hdiff h₀ hz'
    have hg0 : g 0 = 0 := hzero b (ball_subset_ball hqR hb)
    simpa [A, hg0, g, pow_two, mul_assoc] using h
  refine ⟨q, hq, hqR, hqρ, C, hC, ?_, hQ⟩
  let a := fun n : ℕ => q / 2 / ((n : ℝ) + 1)
  have ha (n : ℕ) : 0 < a n := by dsimp [a]; positivity
  have haq (n : ℕ) : a n < q := by
    dsimp [a]
    rw [div_lt_iff₀ (by positivity : 0 < (n : ℝ) + 1)]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  let F := fun n (b : E) => G (b, (a n : ℂ)) / (a n : ℂ)
  have hFa (n : ℕ) : (a n : ℂ) ∈ ball 0 q := by
    simpa [mem_ball, abs_of_pos (ha n)] using haq n
  have hF (n : ℕ) : DifferentiableOn ℂ (F n) (ball b₀ q) :=
    by
      have htop : DifferentiableOn ℂ (fun b : E => G (b, (a n : ℂ))) (ball b₀ q) :=
        hG.comp (differentiableOn_id.prodMk (differentiableOn_const (a n : ℂ)))
          (fun b hb => ⟨ball_subset_ball hqR hb, ball_subset_ball hqρ (hFa n)⟩)
      simpa only [F, div_eq_mul_inv] using htop.mul_const ((a n : ℂ)⁻¹)
  have haz : Tendsto a atTop (𝓝 0) := by
    have ht : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    simpa [a, div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp ht).const_mul (q / 2)
  apply differentiableOn_of_uniform_limit isOpen_ball hF
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have ht := Metric.tendsto_nhds.mp (haz.const_mul C) ε hε
  simp only [mul_zero] at ht
  filter_upwards [ht] with n hn b hb
  have h := hQ b hb _ (hFa n)
  have hne : (a n : ℂ) ≠ 0 := by exact_mod_cast (ha n).ne'
  have heq : deriv (fun w => G (b, w)) 0 - F n b =
      -(G (b, (a n : ℂ)) - deriv (fun w => G (b, w)) 0 * (a n : ℂ)) / (a n : ℂ) := by
    dsimp [F]
    field_simp
    ring
  rw [dist_eq_norm, heq, norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (ha n)]
  apply lt_of_le_of_lt ((div_le_iff₀ (ha n)).mpr ?_)
  · simpa [dist_zero_right, Real.norm_eq_abs, abs_of_pos (mul_pos hC (ha n))] using hn
  · simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (ha n), abs_of_pos hC, pow_two, mul_assoc] using h


set_option maxHeartbeats 1200000 in
private theorem koenigsReturn_general :
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {b₀ : E} {R ρ : ℝ} {G : E × ℂ → ℂ},
    0 < R → 0 < ρ →
    DifferentiableOn ℂ G (Metric.ball b₀ R ×ˢ Metric.ball 0 ρ) →
    (∀ b ∈ Metric.ball b₀ R, G (b, 0) = 0) →
    let mult := fun b => deriv (fun z => G (b, z)) 0
    0 < ‖mult b₀‖ → ‖mult b₀‖ < 1 →
    ∃ (r s κ C : ℝ) (L : E × ℂ → ℂ),
      0 < r ∧ r ≤ R ∧ 0 < s ∧ s ≤ ρ ∧ 0 < κ ∧ κ < 1 ∧ 0 < C ∧
      (∃ lower upper : ℝ, κ ^ 2 < lower ∧ upper < κ ∧
        ∀ b ∈ Metric.ball b₀ r, lower ≤ ‖mult b‖ ∧ ‖mult b‖ ≤ upper) ∧
      (∀ b ∈ Metric.ball b₀ r, ∀ z ∈ Metric.ball 0 s, ‖G (b, z)‖ ≤ κ * ‖z‖) ∧
      (∀ b ∈ Metric.ball b₀ r, ∀ z ∈ Metric.ball 0 s, ∀ n : ℕ,
        ‖(mult b)⁻¹ ^ (n + 1) * ((fun w => G (b, w))^[n + 1]) z -
          (mult b)⁻¹ ^ n * ((fun w => G (b, w))^[n]) z‖ ≤
          C * ‖mult b‖⁻¹ ^ (n + 1) * κ ^ (2 * n) * ‖z‖ ^ 2) ∧
      TendstoLocallyUniformlyOn
        (fun n x => (mult x.1)⁻¹ ^ n * ((fun z => G (x.1, z))^[n]) x.2)
        L atTop (Metric.ball b₀ r ×ˢ Metric.ball 0 s) ∧
      DifferentiableOn ℂ L (Metric.ball b₀ r ×ˢ Metric.ball 0 s) ∧
      ∀ b ∈ Metric.ball b₀ r,
        L (b, 0) = 0 ∧ HasDerivAt (fun z => L (b, z)) 1 0 ∧
        ∀ z ∈ Metric.ball 0 s, L (b, G (b, z)) = mult b * L (b, z) := by
  intro E _ _ _ b₀ R ρ G hR hρ hG hzero mult hmult0 hmult1
  obtain ⟨q, hq, hqR, hqρ, C, hC, hmult, hQ⟩ := centered_quadratic hR hρ hG hzero
  obtain ⟨κ, hκm, hκs⟩ := exists_between
    ((Real.lt_sqrt_self_iff).2 ⟨hmult0.ne', hmult1⟩)
  have hκ : 0 < κ := hmult0.trans hκm
  have hκ1 : κ < 1 := hκs.trans (by simpa using Real.sqrt_lt_sqrt hmult0.le hmult1)
  have hκ2 : κ ^ 2 < ‖mult b₀‖ := (Real.lt_sqrt hκ.le).mp hκs
  obtain ⟨a, haκ, ham⟩ := exists_between hκ2
  obtain ⟨k, hkm, hkκ⟩ := exists_between hκm
  have ha : 0 < a := (sq_pos_of_pos hκ).trans haκ
  have hk : 0 < k := hmult0.trans hkm
  have hmc := (hmult.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hq))).continuousAt.norm
  have hnear : ∀ᶠ b in 𝓝 b₀, b ∈ ball b₀ q ∧ a < ‖mult b‖ ∧ ‖mult b‖ < k :=
    (show ∀ᶠ b in 𝓝 b₀, b ∈ ball b₀ q from ball_mem_nhds _ hq).and
      ((continuousAt_const.eventually_lt hmc ham).and (hmc.eventually_lt continuousAt_const hkm))
  obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.mp hnear
  let r' := min r q
  have hr' : 0 < r' := lt_min hr hq
  have hr'q : r' ≤ q := min_le_right _ _
  let s := min q ((κ - k) / C)
  have hs : 0 < s := lt_min hq (div_pos (sub_pos.mpr hkκ) hC)
  have hsq : s ≤ q := min_le_left _ _
  let B := ball b₀ r'
  let V := ball (0 : ℂ) s
  let U := B ×ˢ V
  have hU : IsOpen U := isOpen_ball.prod isOpen_ball
  have hB (b) (hb : b ∈ B) : b ∈ ball b₀ q ∧ a < ‖mult b‖ ∧ ‖mult b‖ < k :=
    hrsub (ball_subset_ball (min_le_left _ _) hb)
  have hfix (b) (hb : b ∈ B) : G (b, 0) = 0 := hzero b (ball_subset_ball (hr'q.trans hqR) hb)
  have hQ' (b) (hb : b ∈ B) (z) (hz : z ∈ V) :=
    hQ b (hB b hb).1 z (ball_subset_ball hsq hz)
  have hnorm (b) (hb : b ∈ B) (z) (hz : z ∈ V) : ‖G (b, z)‖ ≤ κ * ‖z‖ := by
    have hz' : ‖z‖ < s := by simpa using mem_ball.mp hz
    have hCs : C * s ≤ κ - k := by
      rw [mul_comm]
      exact (le_div_iff₀ hC).mp (min_le_right _ _)
    have hadd := norm_add_le (G (b, z) - mult b * z) (mult b * z)
    rw [sub_add_cancel, norm_mul] at hadd
    have hprod := mul_le_mul_of_nonneg_right
      (show C * ‖z‖ + ‖mult b‖ ≤ κ by
        linarith [(mul_le_mul_of_nonneg_left hz'.le hC.le).trans hCs, (hB b hb).2.2]) (norm_nonneg z)
    nlinarith [hQ' b hb z hz]
  let g := fun b z => G (b, z)
  have hmap (b) (hb : b ∈ B) : MapsTo (g b) V V := by
    intro z hz
    have hz' : ‖z‖ < s := by simpa using mem_ball.mp hz
    have h := hnorm b hb z hz
    change dist (G (b, z)) 0 < s
    rw [dist_zero_right]
    exact h.trans_lt ((mul_le_of_le_one_left (norm_nonneg z) hκ1.le).trans_lt hz')
  have hiter (b) (hb : b ∈ B) (z) (hz : z ∈ V) (n : ℕ) :
      ‖(g b)^[n] z‖ ≤ κ ^ n * ‖z‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [iterate_succ_apply', pow_succ']
      exact (hnorm b hb _ ((hmap b hb).iterate n hz)).trans
        (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left ih hκ.le)
  let F := fun (n : ℕ) (x : _ × ℂ) => (mult x.1)⁻¹ ^ n * (g x.1)^[n] x.2
  have hmne (b) (hb : b ∈ B) : mult b ≠ 0 :=
    norm_pos_iff.mp (ha.trans (hB b hb).2.1)
  have hstep (b) (hb : b ∈ B) (z) (hz : z ∈ V) (n : ℕ) :
      ‖F (n + 1) (b, z) - F n (b, z)‖ ≤
        C * ‖mult b‖⁻¹ ^ (n + 1) * κ ^ (2 * n) * ‖z‖ ^ 2 := by
    let w := (g b)^[n] z
    have heq : F (n + 1) (b, z) - F n (b, z) =
        (mult b)⁻¹ ^ (n + 1) * (g b w - mult b * w) := by
      simp only [F, iterate_succ_apply', pow_succ]
      field_simp [hmne b hb, w]
      rfl
    rw [heq, norm_mul, norm_pow, norm_inv]
    have h₁ := hQ' b hb w ((hmap b hb).iterate n hz)
    have h₂ := hiter b hb z hz n
    calc
      _ ≤ ‖mult b‖⁻¹ ^ (n + 1) * (C * ‖w‖ ^ 2) := by gcongr
      _ ≤ ‖mult b‖⁻¹ ^ (n + 1) * (C * (κ ^ n * ‖z‖) ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) h₂ 2) hC.le) (by positivity)
      _ = _ := by rw [mul_pow, ← pow_mul, Nat.mul_comm n 2]; ring
  have hGF : ∀ n : ℕ, DifferentiableOn ℂ (fun x : _ × ℂ => (g x.1)^[n] x.2) U := by
    intro n
    induction n with
    | zero => exact differentiableOn_snd
    | succ n ih =>
      simp only [iterate_succ_apply']
      exact hG.comp (differentiableOn_fst.prodMk ih)
        (fun x hx => ⟨ball_subset_ball (hr'q.trans hqR) hx.1,
          ball_subset_ball (hsq.trans hqρ) ((hmap x.1 hx.1).iterate n hx.2)⟩)
  have hmf : DifferentiableOn ℂ (fun x : E × ℂ => mult x.1) U :=
    hmult.comp (f := Prod.fst) differentiableOn_fst (fun x hx => (hB x.1 hx.1).1)
  have hF (n) : DifferentiableOn ℂ (F n) U :=
    ((hmf.inv (fun x hx => hmne x.1 hx.1)).pow n).fun_mul (hGF n)
  let Δ := fun n x => F (n + 1) x - F n x
  let u := fun n : ℕ => (C * a⁻¹ * s ^ 2) * (κ ^ 2 / a) ^ n
  have hue : Summable u := by
    apply Summable.mul_left
    exact summable_geometric_of_lt_one (by positivity) ((div_lt_iff₀ ha).mpr (by simpa using haκ))
  have hu (n) (x) (hx : x ∈ U) : ‖Δ n x‖ ≤ u n := by
    have hz : ‖x.2‖ ≤ s := by
      have h : x.2 ∈ V := hx.2
      simpa [V] using (mem_ball.mp h).le
    calc
      _ ≤ C * ‖mult x.1‖⁻¹ ^ (n + 1) * κ ^ (2 * n) * ‖x.2‖ ^ 2 :=
        hstep x.1 hx.1 x.2 hx.2 n
      _ ≤ C * a⁻¹ ^ (n + 1) * κ ^ (2 * n) * s ^ 2 := by
        gcongr
        exact (hB x.1 hx.1).2.1.le
      _ = u n := by simp only [u, div_eq_mul_inv, inv_pow, pow_succ, pow_mul]; ring
  let L := fun x => x.2 + ∑' n, Δ n x
  have hsum (n) (x) : x.2 + ∑ i ∈ Finset.range n, Δ i x = F n x := by
    induction n with
    | zero => simp [F, g]
    | succ n ih => rw [Finset.sum_range_succ, ← add_assoc, ih]; simp [Δ]
  have hlim : TendstoUniformlyOn F L atTop U := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (tendstoUniformlyOn_tsum_nat hue hu) ε hε]
      with n hn x hx
    rw [← hsum, show L x = x.2 + ∑' i, Δ i x from rfl, dist_add_left]
    exact hn x hx
  have hLd := differentiableOn_of_uniform_limit hU hF hlim
  refine ⟨r', s, κ, C, L, hr', hr'q.trans hqR, hs, hsq.trans hqρ, hκ, hκ1, hC,
    ⟨a, k, haκ, hkκ, fun b hb => ⟨(hB b hb).2.1.le, (hB b hb).2.2.le⟩⟩,
    hnorm, hstep, hlim.tendstoLocallyUniformlyOn, hLd, ?_⟩
  intro b hb
  have h0 : (0 : ℂ) ∈ V := mem_ball_self hs
  have hlimb : TendstoLocallyUniformlyOn (fun n z => F n (b, z)) (fun z => L (b, z)) atTop V :=
    (Metric.tendstoUniformlyOn_iff.mpr (fun ε hε =>
      (Metric.tendstoUniformlyOn_iff.mp hlim ε hε).mono fun n hn z hz =>
        hn (b, z) ⟨hb, hz⟩)).tendstoLocallyUniformlyOn
  have hFn0 (n) : F n (b, 0) = 0 := by
    have he : g b 0 = 0 := hfix b hb
    simp only [F, iterate_fixed he n, mul_zero]
  have hzeroL := tendsto_nhds_unique (hlimb.tendsto_at h0)
    (show Tendsto (fun n => F n (b, 0)) atTop (𝓝 0) by simp [hFn0])
  have hgb : HasDerivAt (g b) (mult b) 0 := by
    have hb0 : (b, (0 : ℂ)) ∈ ball b₀ R ×ˢ ball 0 ρ :=
      ⟨ball_subset_ball (hr'q.trans hqR) hb, mem_ball_self hρ⟩
    have hline : DifferentiableAt ℂ (fun z : ℂ => (b, z)) 0 :=
      (differentiableAt_const b).prodMk differentiableAt_id
    exact ((hG.differentiableAt ((isOpen_ball.prod isOpen_ball).mem_nhds hb0)).comp 0
      hline).hasDerivAt
  have hiterd (n) : HasDerivAt ((g b)^[n]) (mult b ^ n) 0 := by
    induction n with
    | zero => simpa using hasDerivAt_id (0 : ℂ)
    | succ n ih =>
      rw [pow_succ]
      simpa [Function.iterate_succ, hfix b hb] using
        (show HasDerivAt ((g b)^[n]) (mult b ^ n) (g b 0) by simpa [g, hfix b hb] using ih).comp 0 hgb
  have hFder (n) : HasDerivAt (fun z => F n (b, z)) 1 0 := by
    have h := (hiterd n).const_mul ((mult b)⁻¹ ^ n)
    simpa [F, ← mul_pow, hmne b hb] using h
  have hFdb (n) : DifferentiableOn ℂ (fun z => F n (b, z)) V :=
    (hF n).comp ((differentiableOn_const b).prodMk differentiableOn_id)
      (fun z hz => ⟨hb, hz⟩)
  have hdlim := (hlimb.deriv (Eventually.of_forall hFdb) isOpen_ball).tendsto_at h0
  have hdL := tendsto_nhds_unique hdlim (show
    Tendsto (fun n => deriv (fun z => F n (b, z)) 0) atTop (𝓝 1) by simpa only [show ∀ n, deriv (fun z => F n (b, z)) 0 = 1 from fun n => (hFder n).deriv] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℂ)) atTop (𝓝 1)))
  have hLd0 := ((hlimb.differentiableOn (Eventually.of_forall hFdb) isOpen_ball).differentiableAt
    (isOpen_ball.mem_nhds h0)).hasDerivAt
  refine ⟨hzeroL, hdL ▸ hLd0, fun z hz => ?_⟩
  have he (n) : F n (b, g b z) = mult b * F (n + 1) (b, z) := by
    simp only [F, iterate_succ_apply, pow_succ]
    field_simp [hmne b hb]
  have hf₁ := hlimb.tendsto_at (hmap b hb hz)
  have hf₂ := ((hlimb.tendsto_at hz).comp (tendsto_add_atTop_nat 1)).const_mul (mult b)
  exact tendsto_nhds_unique hf₁ (by simpa only [Function.comp_def, ← he] using hf₂)


theorem koenigsReturn : koenigsReturn_type :=
  fun {_ _ _ _} => koenigsReturn_general

open D12Complex (SphereCoordinate sphereCoordinate)
open ClParamdefsSpec (ParameterSpace CoefficientIndex)

private theorem chart_target (c : SphereCoordinate) (z : ℂ) :
    z ∈ (sphereCoordinate c).target := by
  cases c <;> exact Set.mem_univ _

private theorem chart_source_open (c : SphereCoordinate) :
    IsOpen (sphereCoordinate c).source := by
  cases c
  · exact D12Complex.finiteChart_homeomorph.1
  · exact D12Complex.infinityChart_homeomorph.1

private theorem chart_inverse_continuous (c : SphereCoordinate) :
    Continuous (sphereCoordinate c).symm := by
  cases c
  · exact D12Complex.continuous_sphereFinite
  · exact D12Complex.continuous_infinityParametrization

private theorem degree_chart_source (a : S) :
    a ∈ (sphereCoordinate (DegreeDefsSpec.degreeCoordinate a)).source := by
  classical
  by_cases h : a = DiskSpec.sphereInfty
  · subst a
    rw [DegreeDefsSpec.degreeCoordinate, ite_eq_left rfl]
    exact OnePoint.infty_ne_coe (0 : ℂ)
  · rw [DegreeDefsSpec.degreeCoordinate, ite_eq_right h]
    exact h

private def chartRep (c : SphereCoordinate) (z : ℂ) : ℂ × ℂ :=
  match c with
  | .finite => (z, 1)
  | .reciprocal => (1, z)

private theorem chartRep_ne (c : SphereCoordinate) (z : ℂ) : chartRep c z ≠ 0 := by
  cases c <;> simp [chartRep, Prod.ext_iff]

private theorem projective_chartRep (c : SphereCoordinate) (z : ℂ) :
    RatdefsSpec.projectivePoint (chartRep c z).1 (chartRep c z).2 =
      (sphereCoordinate c).symm z := by
  cases c
  · simp [chartRep, RatdefsSpec.projectivePoint, DiskSpec.sphereFinite]
    rfl
  · change _ = D12Complex.infinityParametrization z
    simp [chartRep, RatdefsSpec.projectivePoint, D12Complex.infinityParametrization,
      DiskSpec.sphereFinite, DiskSpec.sphereInfty, one_div]

private def coeffAt {d : ℕ} (i : CoefficientIndex d) (j : CoefficientIndex d)
    (b : ParameterSpace (2 * d + 1)) : ℂ := ClParamdefsSpec.normalizedCoefficients i b j

private theorem coeffAt_differentiable {d : ℕ} (i j : CoefficientIndex d) :
    Differentiable ℂ (coeffAt i j) := by
  by_cases hij : j = i
  · subst j
    have he : coeffAt i i = fun _ => (1 : ℂ) := by
      funext b
      exact Fin.insertNth_apply_same (α := fun _ => ℂ) i 1 (WithLp.ofLp b)
    rw [he]
    exact differentiable_const _
  · obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hij
    have he : coeffAt i (i.succAbove j') = EuclideanSpace.proj j' := by
      funext b
      exact Fin.insertNth_apply_succAbove (α := fun _ => ℂ) i 1 (WithLp.ofLp b) j'
    rw [he]
    exact (EuclideanSpace.proj (𝕜 := ℂ) j').differentiable

private def chartEvalPair {d : ℕ} (i : CoefficientIndex d) (c : SphereCoordinate)
    (x : ParameterSpace (2 * d + 1) × ℂ) : ℂ × ℂ :=
  let M := (ClParamdefsSpec.pairCoefficients d).symm (ClParamdefsSpec.normalizedCoefficients i x.1)
  let w := chartRep c x.2
  (RatdefsSpec.evalBinaryForm M.1 w.1 w.2, RatdefsSpec.evalBinaryForm M.2 w.1 w.2)

set_option maxHeartbeats 500000 in
private theorem chartEvalPair_differentiable {d : ℕ} (i : CoefficientIndex d)
    (c : SphereCoordinate) : Differentiable ℂ (chartEvalPair i c) := by
  let j : Fin (d + 1) ⊕ Fin (d + 1) ≃ CoefficientIndex d :=
    finSumFinEquiv.trans (finCongr (by omega))
  have h (index : CoefficientIndex d) (k : Fin (d + 1)) :
      Differentiable ℂ (fun x : ParameterSpace (2 * d + 1) × ℂ =>
        coeffAt i index x.1 * ((chartRep c x.2).1 ^ (k : ℕ) * (chartRep c x.2).2 ^ (d - (k : ℕ)))) := by
    have hc : Differentiable ℂ (fun x : ParameterSpace (2 * d + 1) × ℂ => coeffAt i index x.1) :=
      (coeffAt_differentiable i index).comp (f := Prod.fst) differentiable_fst
    cases c
    · exact hc.mul ((differentiable_snd.pow _).mul ((differentiable_const (1 : ℂ)).pow _))
    · exact hc.mul (((differentiable_const (1 : ℂ)).pow _).mul (differentiable_snd.pow _))
  let term := fun index (k : Fin (d + 1)) (x : ParameterSpace (2 * d + 1) × ℂ) =>
    coeffAt i index x.1 * ((chartRep c x.2).1 ^ (k : ℕ) * (chartRep c x.2).2 ^ (d - (k : ℕ)))
  let P := fun x => ∑ k : Fin (d + 1), term (j (.inl k)) k x
  let Q := fun x => ∑ k : Fin (d + 1), term (j (.inr k)) k x
  have hP : Differentiable ℂ P := Differentiable.fun_sum (fun k _ => h _ k)
  have hQ : Differentiable ℂ Q := Differentiable.fun_sum (fun k _ => h _ k)
  have he : chartEvalPair i c = fun x => (P x, Q x) := by
    funext x
    rfl
  rw [he]
  exact hP.prodMk hQ


/-- Invert a family of scalar coordinates on common disks around a centered zero. -/
private theorem centered_inverse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {b₀ : E} {R s : ℝ} {L : E × ℂ → ℂ}
    (hR : 0 < R) (hs : 0 < s)
    (hL : DifferentiableOn ℂ L (ball b₀ R ×ˢ ball 0 s))
    (hzero : ∀ b ∈ ball b₀ R, L (b, 0) = 0)
    (hreg : deriv (fun z => L (b₀, z)) 0 ≠ 0) :
    ∃ s' > 0, s' ≤ s ∧
      (∀ r > 0, r ≤ s' → ∃ R' > 0, R' ≤ R ∧ ∃ t > 0, ∃ K : E × ℂ → ℂ,
        DifferentiableOn ℂ K (ball b₀ R' ×ˢ ball 0 t) ∧
        ∀ b ∈ ball b₀ R', K (b, 0) = 0 ∧ InjOn (fun z => L (b, z)) (ball 0 r) ∧
          ∀ w ∈ ball 0 t, K (b, w) ∈ ball 0 r ∧ L (b, K (b, w)) = w) := by
  let P := fun x : (E × ℂ) × ℂ => L (x.1.1, x.2) - x.1.2
  let U := (ball b₀ R ×ˢ (univ : Set ℂ)) ×ˢ ball (0 : ℂ) s
  have hU : IsOpen U := (isOpen_ball.prod isOpen_univ).prod isOpen_ball
  have hp : DifferentiableOn ℂ P U := by
    refine (hL.comp ((differentiableOn_fst.fst).prodMk differentiableOn_snd) ?_).sub
      differentiableOn_fst.snd
    exact fun x hx => ⟨hx.1.1, hx.2⟩
  have hb₀ : b₀ ∈ ball b₀ R := mem_ball_self hR
  have hreg' : deriv (fun z => P ((b₀, 0), z)) 0 ≠ 0 := by simpa [P] using hreg
  obtain ⟨V, W, K, hVo, hWo, hbV, h0W, hVU, hK0, hKd, hKW, hchar⟩ :=
    holomorphicSimpleZero hU (show ((b₀, 0), 0) ∈ U from
      ⟨⟨hb₀, mem_univ _⟩, mem_ball_self hs⟩) hp
      (show P ((b₀, 0), 0) = 0 by simp [P, hzero b₀ hb₀]) hreg'
  obtain ⟨δ, hδ, hδW⟩ := Metric.isOpen_iff.mp hWo 0 h0W
  obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.mp hVo (b₀, 0) hbV
  have hnear : ∀ᶠ x : E × ℂ in 𝓝 (b₀, 0), x ∈ ball b₀ R ×ˢ ball 0 s ∧ L x ∈ ball 0 ε := by
    have hs0 : (b₀, (0 : ℂ)) ∈ ball b₀ R ×ˢ ball 0 s := ⟨hb₀, mem_ball_self hs⟩
    have hdom := (isOpen_ball.prod isOpen_ball).mem_nhds hs0
    have hc := (hL.differentiableAt hdom).continuousAt
    exact (show ∀ᶠ x : E × ℂ in 𝓝 (b₀, 0), x ∈ ball b₀ R ×ˢ ball 0 s from hdom).and
      (hc (by rw [hzero b₀ hb₀]; exact ball_mem_nhds _ hε))
  obtain ⟨η, hη, hηprop⟩ := Metric.mem_nhds_iff.mp hnear
  let s' := min δ (min s η)
  have hs' : 0 < s' := lt_min hδ (lt_min hs hη)
  have hs's : s' ≤ s := (min_le_right _ _).trans (min_le_left _ _)
  have hs'η : s' ≤ η := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨s', hs', hs's, fun r hr hrs => ?_⟩
  have hKin : ∀ᶠ x : E × ℂ in 𝓝 (b₀, 0), K x ∈ ball 0 r :=
    (hKd.differentiableAt (hVo.mem_nhds hbV)).continuousAt (by rw [hK0]; exact ball_mem_nhds _ hr)
  obtain ⟨τ, hτ, hτK⟩ := Metric.mem_nhds_iff.mp hKin
  let R' := min R (min η (min ε τ))
  let t := min ε τ
  have hR' : 0 < R' := lt_min hR (lt_min hη (lt_min hε hτ))
  have ht : 0 < t := lt_min hε hτ
  have hR'R : R' ≤ R := min_le_left _ _
  have hR'η : R' ≤ η := (min_le_right _ _).trans (min_le_left _ _)
  have hR't : R' ≤ t := (min_le_right _ _).trans (min_le_right _ _)
  have hpair {v : ℝ} {b : E} {z : ℂ} (hb : b ∈ ball b₀ v) (hz : z ∈ ball 0 v) :
      (b, z) ∈ ball (b₀, 0) v := by
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨mem_ball.mp hb, mem_ball.mp hz⟩
  have hBV : ball b₀ R' ×ˢ ball (0 : ℂ) t ⊆ V :=
    fun x hx => hεV (hpair (ball_subset_ball (hR't.trans (min_le_left _ _)) hx.1)
      (ball_subset_ball (min_le_left _ _) hx.2))
  have hW : ball (0 : ℂ) r ⊆ W := (ball_subset_ball (hrs.trans (min_le_left _ _))).trans hδW
  refine ⟨R', hR', hR'R, t, ht, K, hKd.mono hBV, fun b hb => ⟨?_, ?_, ?_⟩⟩
  · exact ((hchar _ (hBV ⟨hb, mem_ball_self ht⟩) 0 h0W).mp
      (by simp [P, hzero b (ball_subset_ball hR'R hb)])).symm
  · intro x hx y hy hxy
    have hw : L (b, x) ∈ ball 0 ε := (hηprop (hpair (ball_subset_ball hR'η hb)
      (ball_subset_ball (hrs.trans hs'η) hx))).2
    have hbW := hεV (hpair (ball_subset_ball (hR't.trans (min_le_left _ _)) hb) hw)
    have hxK := (hchar (b, L (b, x)) hbW x (hW hx)).mp (by simp [P])
    have hyK := (hchar (b, L (b, x)) hbW y (hW hy)).mp
      (by exact sub_eq_zero.mpr hxy.symm)
    exact hxK.trans hyK.symm
  · intro w hw
    have hxV : (b, w) ∈ V := hBV (show (b, w) ∈ ball b₀ R' ×ˢ ball 0 t from ⟨hb, hw⟩)
    have hk := hτK (hpair (ball_subset_ball (hR't.trans (min_le_right _ _)) hb)
      (ball_subset_ball (min_le_right _ _) hw))
    exact ⟨hk, sub_eq_zero.mp ((hchar (b, w) hxV _ (hKW hxV)).mpr rfl)⟩


private theorem projective_chart_coordinate {X Y : ℂ} (c : SphereCoordinate)
    (hn : (X, Y) ≠ 0)
    (h : RatdefsSpec.projectivePoint X Y ∈ (sphereCoordinate c).source) :
    match c with
    | .finite => Y ≠ 0 ∧ sphereCoordinate c (RatdefsSpec.projectivePoint X Y) = X / Y
    | .reciprocal => X ≠ 0 ∧ sphereCoordinate c (RatdefsSpec.projectivePoint X Y) = Y / X := by
  cases c with
  | finite =>
    have hy : Y ≠ 0 := fun he => h (by simp [RatdefsSpec.projectivePoint, he, DiskSpec.sphereInfty])
    exact ⟨hy, by simp [RatdefsSpec.projectivePoint, hy]; rfl⟩
  | reciprocal =>
    by_cases hy : Y = 0
    · subst Y
      have hx : X ≠ 0 := fun he => hn (by simp [he])
      exact ⟨hx, by
        change D12Complex.infinityCoordinate (RatdefsSpec.projectivePoint X 0) = 0 / X
        simp [RatdefsSpec.projectivePoint, DiskSpec.sphereInfty]⟩
    · have hx : X ≠ 0 := fun he => h (by simp [RatdefsSpec.projectivePoint, hy, he, DiskSpec.sphereFinite])
      exact ⟨hx, by
        change D12Complex.infinityCoordinate (RatdefsSpec.projectivePoint X Y) = Y / X
        simp [RatdefsSpec.projectivePoint, hy, DiskSpec.sphereFinite, inv_div]⟩


private def chartDen (c : SphereCoordinate) (w : ℂ × ℂ) : ℂ :=
  match c with
  | .finite => w.2
  | .reciprocal => w.1

private def chartNum (c : SphereCoordinate) (w : ℂ × ℂ) : ℂ :=
  match c with
  | .finite => w.1
  | .reciprocal => w.2

private theorem chart_projective {X Y : ℂ} (c : SphereCoordinate)
    (h : chartDen c (X, Y) ≠ 0) :
    RatdefsSpec.projectivePoint X Y = (sphereCoordinate c).symm
      (chartNum c (X, Y) / chartDen c (X, Y)) := by
  cases c with
  | finite =>
    change Y ≠ 0 at h
    rw [RatdefsSpec.projectivePoint, ite_eq_right h]
    rfl
  | reciprocal =>
    change X ≠ 0 at h
    change RatdefsSpec.projectivePoint X Y = D12Complex.infinityParametrization (Y / X)
    by_cases hy : Y = 0
    · simp [RatdefsSpec.projectivePoint, hy, DiskSpec.sphereInfty]
    · rw [D12Complex.infinityParametrization_ne_zero _ (div_ne_zero hy h), inv_div,
        RatdefsSpec.projectivePoint, ite_eq_right hy]

private theorem chartEvalPair_eq {d : ℕ} {i : CoefficientIndex d} {c : SphereCoordinate}
    {b : ParameterSpace (2 * d + 1)} {z : ℂ}
    (hb : b ∈ ClParamdefsSpec.rationalChartDomain i) (hd : 1 ≤ d) :
    (ClParamdefsSpec.ratInCoefficientChart hd i ⟨b, hb⟩).val ((sphereCoordinate c).symm z) =
      RatdefsSpec.projectivePoint (chartEvalPair i c (b, z)).1 (chartEvalPair i c (b, z)).2 := by
  let M : RatdefsSpec.AdmissiblePair d :=
    ⟨(ClParamdefsSpec.pairCoefficients d).symm (ClParamdefsSpec.normalizedCoefficients i b), hb⟩
  change RatdefsSpec.evalHomogeneousPair M ((sphereCoordinate c).symm z) = _
  rw [← projective_chartRep]
  exact evalHomogeneousPair_projectivePoint_conditional M _ _ (chartRep_ne c z)

private theorem chartEvalPair_ne {d : ℕ} {i : CoefficientIndex d} {c : SphereCoordinate}
    {b : ParameterSpace (2 * d + 1)} {z : ℂ}
    (hb : b ∈ ClParamdefsSpec.rationalChartDomain i) : chartEvalPair i c (b, z) ≠ 0 := by
  rcases hb (chartRep c z).1 (chartRep c z).2 (chartRep_ne c z) with h | h
  · exact fun he => h (congrArg Prod.fst he)
  · exact fun he => h (congrArg Prod.snd he)

private theorem charted_rational_eval {d : ℕ} {i : CoefficientIndex d}
    {f : ParameterSpace (2 * d + 1) → RatdefsSpec.Rat d} {B : Set (ParameterSpace (2 * d + 1))}
    (hd : 1 ≤ d) {b₀ : ParameterSpace (2 * d + 1)} (hB : B ∈ 𝓝 b₀)
    (hf : ∀ b ∈ B, ∃ h : b ∈ ClParamdefsSpec.rationalChartDomain i,
      f b = ClParamdefsSpec.ratInCoefficientChart hd i ⟨b, h⟩)
    (c e : SphereCoordinate) (z₀ : ℂ)
    (he : (f b₀).val ((sphereCoordinate c).symm z₀) ∈ (sphereCoordinate e).source) :
    ∀ᶠ x : ParameterSpace (2 * d + 1) × ℂ in 𝓝 (b₀, z₀),
      (f x.1).val ((sphereCoordinate c).symm x.2) ∈ (sphereCoordinate e).source ∧
      DifferentiableAt ℂ (fun y : ParameterSpace (2 * d + 1) × ℂ =>
        sphereCoordinate e ((f y.1).val ((sphereCoordinate c).symm y.2))) x := by
  let E := ParameterSpace (2 * d + 1) × ℂ
  let P := chartEvalPair i c
  let A := fun x : E => chartNum e (P x)
  let D := fun x : E => chartDen e (P x)
  have hP := chartEvalPair_differentiable i c
  have hA : Differentiable ℂ A := by
    cases e
    · exact hP.fst
    · exact hP.snd
  have hD : Differentiable ℂ D := by
    cases e
    · exact hP.snd
    · exact hP.fst
  have hproj (x : E) (hx : x.1 ∈ B) :
      (f x.1).val ((sphereCoordinate c).symm x.2) = RatdefsSpec.projectivePoint (P x).1 (P x).2 := by
    obtain ⟨hb, hb'⟩ := hf _ hx
    rw [hb']
    exact chartEvalPair_eq hb hd
  have hb := hB |> mem_of_mem_nhds
  obtain ⟨hb', _⟩ := hf _ hb
  have hbase : D (b₀, z₀) ≠ 0 := by
    rw [hproj (b₀, z₀) hb] at he
    have h := projective_chart_coordinate e (chartEvalPair_ne (c := c) (z := z₀) hb') he
    cases e <;> exact h.1
  have hn : ∀ᶠ x : E in 𝓝 (b₀, z₀), x.1 ∈ B ∧ D x ≠ 0 :=
    (show ∀ᶠ x : E in 𝓝 (b₀, z₀), x.1 ∈ B from
      continuous_fst.continuousAt (x := (b₀, z₀)) hB).and
      (hD.continuous.continuousAt.eventually_ne hbase)
  have heq (x : E) (hx : x.1 ∈ B ∧ D x ≠ 0) :
      (f x.1).val ((sphereCoordinate c).symm x.2) = (sphereCoordinate e).symm (A x / D x) :=
    (hproj x hx.1).trans (chart_projective e hx.2)
  filter_upwards [hn, eventually_eventually_nhds.mpr hn] with x hx hx'
  refine ⟨?_, ?_⟩
  · rw [heq x hx]
    exact (sphereCoordinate e).map_target (chart_target e _)
  · have hdiv : DifferentiableAt ℂ (fun y : E => A y / D y) x := by
      simpa only [div_eq_mul_inv] using (hA x).fun_mul ((hD x).fun_inv hx.2)
    apply hdiv.congr_of_eventuallyEq
    filter_upwards [hx'] with y hy
    rw [heq y hy]
    exact (sphereCoordinate e).right_inv (chart_target e _)


private def ChartedAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (F : E → S) (x : E) (c : SphereCoordinate) : Prop :=
  ∀ᶠ y in 𝓝 x, F y ∈ (sphereCoordinate c).source ∧
    DifferentiableAt ℂ (fun v => sphereCoordinate c (F v)) y

private theorem ChartedAt.continuousAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : E → S} {x : E} {c : SphereCoordinate} (h : ChartedAt F x c) : ContinuousAt F x := by
  have hd := h.self_of_nhds.2.continuousAt
  refine ((chart_inverse_continuous c).continuousAt.comp hd).congr_of_eventuallyEq ?_
  exact h.mono fun y hy => ((sphereCoordinate c).left_inv hy.1).symm

private theorem ChartedAt.change_chart {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : E → S} {x : E} {c e : SphereCoordinate} (h : ChartedAt F x c)
    (he : F x ∈ (sphereCoordinate e).source) : ChartedAt F x e := by
  have hT := (D12Complex.holomorphicGermAt_iff_eventually _ _).mp
    (D12Complex.sphereCoordinate_transition c e (F x) h.self_of_nhds.1 he)
  have hc := h.self_of_nhds.2.continuousAt
  have ho := h.continuousAt (chart_source_open e |>.mem_nhds he)
  filter_upwards [ho, h, hc hT, eventually_eventually_nhds.mpr h] with y hy hcy hdy hny
  have hd : DifferentiableAt ℂ (fun z => sphereCoordinate e ((sphereCoordinate c).symm z))
      (sphereCoordinate c (F y)) := hdy
  refine ⟨hy, (hd.comp y hcy.2).congr_of_eventuallyEq ?_⟩
  exact hny.mono fun v hv => congrArg (sphereCoordinate e) ((sphereCoordinate c).left_inv hv.1).symm

private theorem ChartedAt.comp {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {u : E → S} {v : F → E} {x : F} {c : SphereCoordinate} (hu : ChartedAt u (v x) c)
    (hv : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ v y) : ChartedAt (u ∘ v) x c := by
  filter_upwards [hv, hv.self_of_nhds.continuousAt hu] with y hy hy'
  exact ⟨hy'.1, hy'.2.comp y hy⟩

private theorem ChartedAt.lift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {v : E → ℂ} {x : E} (c : SphereCoordinate)
    (hv : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ v y) :
    ChartedAt ((sphereCoordinate c).symm ∘ v) x c := by
  have he : (fun z => sphereCoordinate c ((sphereCoordinate c).symm (v z))) = v :=
    funext fun z => (sphereCoordinate c).right_inv (chart_target c _)
  filter_upwards [hv] with y hy
  exact ⟨(sphereCoordinate c).map_target (chart_target c _), he.symm ▸ hy⟩

private theorem ChartedAt.rat_iterate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {d : ℕ} {i : CoefficientIndex d} {f : ParameterSpace (2 * d + 1) → RatdefsSpec.Rat d}
    {B : Set (ParameterSpace (2 * d + 1))} {b : E → ParameterSpace (2 * d + 1)}
    {F : E → S} {x : E} {c e : SphereCoordinate}
    (hd : 1 ≤ d) (hB : B ∈ 𝓝 (b x))
    (hf : ∀ v ∈ B, ∃ h : v ∈ ClParamdefsSpec.rationalChartDomain i,
      f v = ClParamdefsSpec.ratInCoefficientChart hd i ⟨v, h⟩)
    (hb : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ b y) (hF : ChartedAt F x c)
    (n : ℕ) (he : RatdefsSpec.ratIterate (f (b x)) n (F x) ∈ (sphereCoordinate e).source) :
    ChartedAt (fun y => RatdefsSpec.ratIterate (f (b y)) n (F y)) x e := by
  induction n generalizing e with
  | zero => exact hF.change_chart he
  | succ n ih =>
    let W := fun y => RatdefsSpec.ratIterate (f (b y)) n (F y)
    let t := DegreeDefsSpec.degreeCoordinate (W x)
    have ht := degree_chart_source (W x)
    have hw : ChartedAt W x t := ih ht
    let v := fun y => (b y, sphereCoordinate t (W y))
    have hv : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ v y :=
      hb.mp (hw.mono fun y hy hyb => hyb.prodMk hy.2)
    have htarget : (f (b x)).val ((sphereCoordinate t).symm (sphereCoordinate t (W x))) ∈
        (sphereCoordinate e).source := by
      rw [(sphereCoordinate t).left_inv ht]
      simpa only [W, RatdefsSpec.ratIterate, iterate_succ_apply'] using he
    let Eval := fun z : ParameterSpace (2 * d + 1) × ℂ =>
      (f z.1).val ((sphereCoordinate t).symm z.2)
    have hloc : ChartedAt Eval (v x) e :=
      charted_rational_eval hd hB hf t e _ htarget
    have hh := hloc.comp hv
    have heq : (fun y => RatdefsSpec.ratIterate (f (b y)) (n + 1) (F y)) =ᶠ[𝓝 x] Eval ∘ v :=
      hw.mono fun y hy => by
        simp only [RatdefsSpec.ratIterate, iterate_succ_apply', Function.comp_apply, Eval, v]
        change (f (b y)).val (W y) =
          (f (b y)).val ((sphereCoordinate t).symm (sphereCoordinate t (W y)))
        rw [(sphereCoordinate t).left_inv hy.1]
    filter_upwards [hh, heq, eventually_eventually_nhds.mpr heq] with y hy hye hny
    refine ⟨hye ▸ hy.1, hy.2.congr_of_eventuallyEq ?_⟩
    exact hny.mono fun z hz => congrArg (sphereCoordinate e) hz

private theorem box_of_eventually {E : Type*} [NormedAddCommGroup E]
    {b₀ : E} {P : E × ℂ → Prop} (h : ∀ᶠ x in 𝓝 (b₀, 0), P x) :
    ∃ r > (0 : ℝ), ∀ b ∈ ball b₀ r, ∀ z ∈ ball (0 : ℂ) r, P (b, z) := by
  have hn : {x | P x} ∈ 𝓝 (b₀, (0 : ℂ)) := h
  obtain ⟨r, hr, hrP⟩ := Metric.mem_nhds_iff.mp hn
  exact ⟨r, hr, fun b hb z hz => hrP (by
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨mem_ball.mp hb, mem_ball.mp hz⟩)⟩


private theorem eventually_maps_open {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    {f : E → F} {x : E} {U : Set F} (hf : ContinuousAt f x) (hU : IsOpen U) (hx : f x ∈ U) :
    ∀ᶠ y in 𝓝 x, f y ∈ U := hf (hU.mem_nhds hx)

open RatdefsSpec (Rat ratIterate)
open DynSpec (HasExactPeriod)
open CyclesSpec (returnMultiplierIn returnMultiplier)

set_option maxHeartbeats 1200000 in
theorem koenigsCycle : koenigsCycle_type := by
  classical
  intro d p hd i b₀ R f a₀ hR hf ha hp hmult0 hmult1 a
  let E := ParameterSpace (2 * d + 1)
  let J := Fin (p + 1)
  let B := ball b₀ R
  let x₀ : E × ℂ := (b₀, 0)
  have hb₀ : b₀ ∈ B := mem_ball_self hR
  have hB : B ∈ 𝓝 b₀ := ball_mem_nhds _ hR
  have hd' : 1 ≤ d := by omega
  have hadd (b : E) (m n : ℕ) (z : S) :
      ratIterate (f b) (m + n) z = ratIterate (f b) m (ratIterate (f b) n z) :=
    iterate_add_apply (f b).val m n z
  have ha₀ (b : E) : a b 0 = a₀ b := rfl
  have hper (b : E) (hb : b ∈ B) : ratIterate (f b) (p + 1) (a₀ b) = a₀ b :=
    (hp b hb).2.1
  let c := fun j : J => DegreeDefsSpec.degreeCoordinate (a b₀ j)
  let χ := fun j : J => sphereCoordinate (c j)
  have hbase (j : J) : a b₀ j ∈ (χ j).source := degree_chart_source _
  have hcent (j : J) : ChartedAt (fun b => a b j) b₀ (c j) := by
    obtain ⟨e, U, hU, hxU, _, hmaps, hdiff⟩ := ha.2 b₀ hb₀
    have hnear : ChartedAt a₀ b₀ e :=
      (show ∀ᶠ b in 𝓝 b₀, b ∈ U from hU.mem_nhds hxU).mono
        fun b hb => ⟨hmaps hb, hdiff.differentiableAt (hU.mem_nhds hb)⟩
    exact hnear.rat_iterate hd' hB hf (Eventually.of_forall fun _ => differentiableAt_id)
      j.val (hbase j)
  let lift := fun (b : E) (j : J) (z : ℂ) => (χ j).symm (χ j (a b j) + z)
  let T := fun (j k : J) (n : ℕ) (x : E × ℂ) =>
    χ k (ratIterate (f x.1) n (lift x.1 j x.2)) - χ k (a x.1 k)
  have hLift0 (b : E) (j : J) (hb : a b j ∈ (χ j).source) : lift b j 0 = a b j := by
    dsimp [lift]
    rw [add_zero, (χ j).left_inv hb]
  have hLift (j : J) : ChartedAt (fun x : E × ℂ => lift x.1 j x.2) x₀ (c j) := by
    have hevt : ∀ᶠ x : E × ℂ in 𝓝 x₀,
        DifferentiableAt ℂ (fun y : E × ℂ => χ j (a y.1 j) + y.2) x := by
      have hprod := (hcent j).comp (v := fun x : E × ℂ => x.1) (x := x₀)
        (Eventually.of_forall fun _ => differentiableAt_fst)
      exact hprod.mono fun x hx => hx.2.fun_add differentiableAt_snd
    exact ChartedAt.lift _ hevt
  have hT (j k : J) (n : ℕ) (h : ratIterate (f b₀) n (a b₀ j) = a b₀ k) :
      ∀ᶠ x : E × ℂ in 𝓝 x₀,
        ratIterate (f x.1) n (lift x.1 j x.2) ∈ (χ k).source ∧
        DifferentiableAt ℂ (T j k n) x := by
    have hout : ratIterate (f x₀.1) n (lift x₀.1 j x₀.2) ∈ (χ k).source := by
      change ratIterate (f b₀) n (lift b₀ j 0) ∈ (χ k).source
      rw [hLift0 b₀ j (hbase j), h]
      exact hbase k
    have hh := (hLift j).rat_iterate hd' hB hf
      (Eventually.of_forall fun _ : E × ℂ => differentiableAt_fst) n hout
    have hprod := (hcent k).comp (v := fun x : E × ℂ => x.1) (x := x₀)
      (Eventually.of_forall fun _ => differentiableAt_fst)
    exact hh.mp (hprod.mono fun x hx hy => ⟨hy.1, hy.2.fun_sub hx.2⟩)
  have hPrefix (b : E) (j : J) : ratIterate (f b) j.val (a b 0) = a b j := rfl
  have hTail (b : E) (hb : b ∈ B) (j : J) :
      ratIterate (f b) (p + 1 - j.val) (a b j) = a b 0 := by
    change ratIterate (f b) (p + 1 - j.val) (ratIterate (f b) j.val (a₀ b)) = a₀ b
    rw [← hadd, Nat.sub_add_cancel (by omega : j.val ≤ p + 1), hper b hb]
  let next := fun j : J => if h : j.val + 1 < p + 1 then (⟨j.val + 1, h⟩ : J) else 0
  have hNext (b : E) (hb : b ∈ B) (j : J) :
      ratIterate (f b) 1 (a b j) = a b (next j) := by
    change ratIterate (f b) 1 (ratIterate (f b) j.val (a₀ b)) =
      ratIterate (f b) (next j).val (a₀ b)
    rw [← hadd, Nat.add_comm]
    by_cases h : j.val + 1 < p + 1
    · rw [show next j = ⟨j.val + 1, h⟩ from dite_eq_left h]
    · have he : j.val + 1 = p + 1 := by omega
      rw [show next j = 0 from dite_eq_right h, he]
      exact hper b hb
  let G := T 0 0 (p + 1)
  let P := fun j : J => T 0 j j.val
  let H := fun j : J => T j 0 (p + 1 - j.val)
  let step := fun j : J => T j (next j) 1
  let m := fun b : E => returnMultiplierIn (χ 0) (f b) (a b 0) (p + 1)
  have hmd (b : E) : deriv (fun z => G (b, z)) 0 = m b := by
    let Φ := fun z => χ 0 (ratIterate (f b) (p + 1) ((χ 0).symm z))
    let t := χ 0 (a b 0)
    change deriv (fun z => Φ (t + z) - t) 0 = deriv Φ t
    simp only [deriv_sub_const, add_comm t, deriv_comp_add_const, zero_add]
  have hm₀ : m b₀ = returnMultiplier (f b₀) (a₀ b₀) (p + 1) := rfl
  have hG := hT 0 0 (p + 1) (by simpa only [ha₀] using hper b₀ hb₀)
  have hCenNear : ∀ᶠ x : E × ℂ in 𝓝 x₀, ∀ j, a x.1 j ∈ (χ j).source :=
    eventually_all.mpr fun j => ((hcent j).comp (v := fun x : E × ℂ => x.1) (x := x₀)
      (Eventually.of_forall fun _ => differentiableAt_fst)).mono fun x hx => hx.1
  obtain ⟨ρ, hρ, hbox⟩ := box_of_eventually (b₀ := b₀) (hG.and hCenNear)
  let R₁ := min R ρ
  have hR₁ : 0 < R₁ := lt_min hR hρ
  have hR₁R : R₁ ≤ R := min_le_left _ _
  have hR₁ρ : R₁ ≤ ρ := min_le_right _ _
  have hdG : DifferentiableOn ℂ G (ball b₀ R₁ ×ˢ ball 0 ρ) :=
    fun x hx => (hbox _ (ball_subset_ball hR₁ρ hx.1) _ hx.2).1.2.differentiableWithinAt
  have hfix (b : E) (hb : b ∈ ball b₀ R₁) : G (b, 0) = 0 := by
    change χ 0 (ratIterate (f b) (p + 1) (lift b 0 0)) - χ 0 (a b 0) = 0
    rw [hLift0 b 0 ((hbox _ (ball_subset_ball hR₁ρ hb) _ (mem_ball_self hρ)).2 0),
      ha₀, hper b (ball_subset_ball hR₁R hb), sub_self]
  obtain ⟨r₁, s₁, κ, C, L₀, hr₁, hr₁R, hs₁, hs₁ρ, hκ, hκ1, hC, ⟨lower, upper, hlow, hupp, hmul⟩, hcontract, _, hlim, hL₀, hEq⟩ :=
    koenigsReturn hR₁ hρ hdG hfix (by change 0 < ‖deriv (fun z => G (b₀, z)) 0‖; rwa [hmd, hm₀])
      (by change ‖deriv (fun z => G (b₀, z)) 0‖ < 1; rwa [hmd, hm₀])
  obtain ⟨q, hq, hqR, _, C', hC', hmdiff, _⟩ := centered_quadratic hR₁ hρ hdG hfix
  have hmDiff : DifferentiableOn ℂ m (ball b₀ q) := by simpa only [hmd] using hmdiff
  have hmb (b : E) (hb : b ∈ ball b₀ r₁) : 0 < ‖m b‖ ∧ ‖m b‖ < 1 := by
    have hh := hmul b hb
    change lower ≤ ‖deriv (fun z => G (b, z)) 0‖ ∧ ‖deriv (fun z => G (b, z)) 0‖ ≤ upper at hh
    rw [hmd] at hh
    exact ⟨((sq_pos_of_pos hκ).trans hlow).trans_le hh.1, hh.2.trans_lt (hupp.trans hκ1)⟩
  have hconj (b : E) (hb : b ∈ ball b₀ r₁) (z : ℂ) (hz : z ∈ ball 0 s₁) :
      L₀ (b, G (b, z)) = m b * L₀ (b, z) := by
    have hh := (hEq b hb).2.2 z hz
    change L₀ (b, G (b, z)) = deriv (fun w => G (b, w)) 0 * L₀ (b, z) at hh
    rwa [hmd] at hh
  have hTzero (b : E) (j k : J) (n : ℕ) (hb : a b j ∈ (χ j).source)
      (h : ratIterate (f b) n (a b j) = a b k) : T j k n (b, 0) = 0 := by
    dsimp [T]
    rw [hLift0 b j hb, h, sub_self]
  have hTcomp (b : E) (j k l : J) (n m' : ℕ) (z : ℂ)
      (hy : ratIterate (f b) n (lift b j z) ∈ (χ k).source) :
      T k l m' (b, T j k n (b, z)) = T j l (m' + n) (b, z) := by
    dsimp [T, lift]
    rw [add_sub_cancel, (χ k).left_inv hy, hadd]
  let L := fun j (x : E × ℂ) => if j = 0 then L₀ x else (m x.1)⁻¹ * L₀ (x.1, H j x)
  have hHnear (j : J) := hT j 0 (p + 1 - j.val) (hTail b₀ hb₀ j)
  have hPnear (j : J) := hT 0 j j.val (hPrefix b₀ j)
  have hSnear (j : J) := hT j (next j) 1 (hNext b₀ hb₀ j)
  have hH0 (j : J) : H j x₀ = 0 := hTzero b₀ j 0 _ (hbase j) (hTail b₀ hb₀ j)
  have hP0 (j : J) : P j x₀ = 0 := hTzero b₀ 0 j _ (hbase 0) (hPrefix b₀ j)
  have hS0 (j : J) : step j x₀ = 0 := hTzero b₀ j (next j) _ (hbase j) (hNext b₀ hb₀ j)
  have hU₀ : IsOpen (ball b₀ r₁ ×ˢ ball (0 : ℂ) s₁) := isOpen_ball.prod isOpen_ball
  have hx₀U₀ : x₀ ∈ ball b₀ r₁ ×ˢ ball (0 : ℂ) s₁ :=
    ⟨mem_ball_self hr₁, mem_ball_self hs₁⟩
  have hmnear : ∀ᶠ x : E × ℂ in 𝓝 x₀, DifferentiableAt ℂ (fun y : E × ℂ => m y.1) x ∧
      m x.1 ≠ 0 := by
    have hevt : ∀ᶠ b in 𝓝 b₀, b ∈ ball b₀ q ∧ b ∈ ball b₀ r₁ :=
      (show ∀ᶠ b in 𝓝 b₀, b ∈ ball b₀ q from ball_mem_nhds _ hq).and (ball_mem_nhds _ hr₁)
    have hpre : ∀ᶠ x : E × ℂ in 𝓝 x₀, x.1 ∈ ball b₀ q ∧ x.1 ∈ ball b₀ r₁ :=
      continuous_fst.continuousAt (x := x₀) hevt
    exact hpre.mono fun x hx =>
      ⟨(hmDiff.differentiableAt (isOpen_ball.mem_nhds hx.1)).comp x differentiableAt_fst,
        norm_pos_iff.mp (hmb _ hx.2).1⟩
  have hLnear (j : J) : ∀ᶠ x : E × ℂ in 𝓝 x₀, DifferentiableAt ℂ (L j) x := by
    by_cases hj : j = 0
    · simp only [L, ite_eq_left hj]
      exact (show ∀ᶠ x in 𝓝 x₀, x ∈ ball b₀ r₁ ×ˢ ball 0 s₁ from hU₀.mem_nhds hx₀U₀).mono
        fun x hx => hL₀.differentiableAt (hU₀.mem_nhds hx)
    · let F := fun x : E × ℂ => (x.1, H j x)
      have hF : ∀ᶠ x in 𝓝 x₀, DifferentiableAt ℂ F x :=
        (hHnear j).mono fun x hx => differentiableAt_fst.prodMk hx.2
      have hFF : F x₀ = x₀ := by simp [F, hH0, x₀]
      have ho := hF.self_of_nhds.continuousAt (show ball b₀ r₁ ×ˢ ball 0 s₁ ∈ 𝓝 (F x₀) by
        rw [hFF]; exact hU₀.mem_nhds hx₀U₀)
      filter_upwards [hF, ho, hmnear] with x hd hx hm'
      simpa only [L, ite_eq_right hj, F, Function.comp_apply] using
        (hm'.1.fun_inv hm'.2).fun_mul ((hL₀.differentiableAt (hU₀.mem_nhds hx)).comp x hd)
  have hreg (j : J) : deriv (fun z => L j (b₀, z)) 0 ≠ 0 := by
    have hL0 := (hEq b₀ hx₀U₀.1).2.1
    by_cases hj : j = 0
    · simpa only [L, ite_eq_left hj, hL0.deriv] using (one_ne_zero : (1 : ℂ) ≠ 0)
    · let ℓ := fun z : ℂ => (b₀, z)
      have hdℓ : DifferentiableAt ℂ ℓ 0 := (differentiableAt_const b₀).prodMk differentiableAt_id
      have hdH : DifferentiableAt ℂ (fun z => H j (b₀, z)) 0 :=
        (hHnear j).self_of_nhds.2.comp 0 hdℓ
      have hdP : DifferentiableAt ℂ (fun z => P j (b₀, z)) 0 :=
        (hPnear j).self_of_nhds.2.comp 0 hdℓ
      have hH' : HasDerivAt (fun z => H j (b₀, z)) (deriv (fun z => H j (b₀, z)) 0)
          (P j (b₀, 0)) := by rw [show P j (b₀, 0) = 0 from hP0 j]; exact hdH.hasDerivAt
      have hcomp : (fun z => G (b₀, z)) =ᶠ[𝓝 (0 : ℂ)]
          (fun z => H j (b₀, P j (b₀, z))) := by
        filter_upwards [hdℓ.continuousAt (hPnear j)] with z hz
        have he := hTcomp b₀ 0 j 0 j.val (p + 1 - j.val) z hz.1
        rw [Nat.sub_add_cancel (by omega : j.val ≤ p + 1)] at he
        exact he.symm
      have heq := ((hH'.comp 0 hdP.hasDerivAt).congr_of_eventuallyEq hcomp).deriv
      rw [hmd] at heq
      have hmulne := norm_pos_iff.mp (hmb b₀ hx₀U₀.1).1
      have hderH : deriv (fun z => H j (b₀, z)) 0 ≠ 0 := by
        intro h
        exact hmulne (by simpa [h] using heq)
      have he0 : H j (b₀, 0) = 0 := hH0 j
      have hL0' : HasDerivAt (fun z => L₀ (b₀, z)) 1 (H j (b₀, 0)) := he0.symm ▸ hL0
      have hh : HasDerivAt (fun z => (m b₀)⁻¹ * L₀ (b₀, H j (b₀, z)))
          ((m b₀)⁻¹ * deriv (fun z => H j (b₀, z)) 0) 0 := by
        simpa only [one_mul, Function.comp_apply] using (hL0'.comp 0 hdH.hasDerivAt).const_mul (m b₀)⁻¹
      simp only [L, ite_eq_right hj, hh.deriv]
      exact mul_ne_zero (inv_ne_zero hmulne) hderH
  have hneighborhood : ∀ᶠ x : E × ℂ in 𝓝 x₀,
      x.1 ∈ ball b₀ r₁ ∧ (∀ j, a x.1 j ∈ (χ j).source) ∧
        ∀ j, DifferentiableAt ℂ (L j) x := by
    have hb : ∀ᶠ x : E × ℂ in 𝓝 x₀, x.1 ∈ ball b₀ r₁ :=
      continuous_fst.continuousAt (x := x₀) (ball_mem_nhds b₀ hr₁)
    exact hb.and (hCenNear.and (eventually_all.mpr hLnear))
  obtain ⟨δ, hδ, hδspec⟩ := box_of_eventually (b₀ := b₀) hneighborhood
  let s₂ := min δ s₁
  let r₂ := min δ r₁
  have hs₂ : 0 < s₂ := lt_min hδ hs₁
  have hr₂ : 0 < r₂ := lt_min hδ hr₁
  have hr₂r : r₂ ≤ r₁ := min_le_right _ _
  have hs₂s : s₂ ≤ s₁ := min_le_right _ _
  have hr₂δ : r₂ ≤ δ := min_le_left _ _
  have hs₂δ : s₂ ≤ δ := min_le_left _ _
  have hcent₂ (b : E) (hb : b ∈ ball b₀ r₂) (j : J) : a b j ∈ (χ j).source :=
    (hδspec b (ball_subset_ball hr₂δ hb) 0 (mem_ball_self hδ)).2.1 j
  have hLb₂ (j : J) : DifferentiableOn ℂ (L j) (ball b₀ r₂ ×ˢ ball 0 s₂) :=
    fun x hx => ((hδspec x.1 (ball_subset_ball hr₂δ hx.1) x.2
      (ball_subset_ball hs₂δ hx.2)).2.2 j).differentiableWithinAt
  have hLzero₂ (j : J) (b : E) (hb : b ∈ ball b₀ r₂) : L j (b, 0) = 0 := by
    have hb₁ := ball_subset_ball hr₂r hb
    have hbB := ball_subset_ball (hr₂r.trans (hr₁R.trans hR₁R)) hb
    have hHbz : H j (b, 0) = 0 := hTzero b j 0 _ (hcent₂ b hb j) (hTail b hbB j)
    simp [L, hHbz, (hEq b hb₁).1]
  choose s' hsp hss hInv using fun j => centered_inverse hr₂ hs₂ (hLb₂ j) (hLzero₂ j) (hreg j)
  let s := Finset.univ.inf' Finset.univ_nonempty s'
  have hs : 0 < s := (Finset.lt_inf'_iff _).mpr fun j _ => hsp j
  have hss' (j : J) : s ≤ s' j := Finset.inf'_le _ (Finset.mem_univ j)
  have hss₂ : s ≤ s₂ := (hss' 0).trans (hss 0)
  choose r' hrp hrr t' htp K hKd hKspec using fun j => hInv j s hs (hss' j)
  have hstepNear (j : J) : ∀ᶠ x : E × ℂ in 𝓝 x₀,
      ratIterate (f x.1) 1 (lift x.1 j x.2) ∈ (χ (next j)).source ∧ step j x ∈ ball 0 s :=
    ((hSnear j).mono fun x hx => hx.1).and
      (eventually_maps_open (hSnear j).self_of_nhds.2.continuousAt isOpen_ball
        (by rw [hS0 j]; exact mem_ball_self hs))
  obtain ⟨δ', hδ', huSpec⟩ := box_of_eventually (b₀ := b₀) (eventually_all.mpr hstepNear)
  let r := min δ' (Finset.univ.inf' Finset.univ_nonempty r')
  let t := Finset.univ.inf' Finset.univ_nonempty t'
  let u := min δ' s
  have hr : 0 < r := lt_min hδ' ((Finset.lt_inf'_iff _).mpr fun j _ => hrp j)
  have ht : 0 < t := (Finset.lt_inf'_iff _).mpr fun j _ => htp j
  have hu : 0 < u := lt_min hδ' hs
  have huS : u ≤ s := min_le_right _ _
  have huδ' : u ≤ δ' := min_le_left _ _
  have hrδ' : r ≤ δ' := min_le_left _ _
  have hrr' (j : J) : r ≤ r' j := (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ j))
  have htt' (j : J) : t ≤ t' j := Finset.inf'_le _ (Finset.mem_univ j)
  have hrr₂ : r ≤ r₂ := (hrr' 0).trans (hrr 0)
  have hrr₁ : r ≤ r₁ := hrr₂.trans hr₂r
  have hrrB : r ≤ R := hrr₁.trans (hr₁R.trans hR₁R)
  have hL00 : L 0 = L₀ := funext fun x => ite_eq_left rfl
  have hlimit : TendstoLocallyUniformlyOn
      (fun n (x : E × ℂ) => (m x.1)⁻¹ ^ n * (fun z => G (x.1, z))^[n] x.2)
      (L 0) atTop (ball b₀ r ×ˢ ball 0 s) := by
    simpa only [hL00, hmd] using
      hlim.mono (prod_mono (ball_subset_ball hrr₁) (ball_subset_ball (hss₂.trans hs₂s)))
  refine ⟨r, s, t, c, L, K, hr, hrrB, hs, ht, fun b hb => hmb b (ball_subset_ball hrr₁ hb),
    ?_, hlimit, ?_, fun b hb => ?_, ?_⟩
  · intro b hb z hz
    have hb₁ := ball_subset_ball hrr₁ hb
    have hz₁ := ball_subset_ball (hss₂.trans hs₂s) hz
    have hchart := (hbox b (ball_subset_ball (hr₁R.trans hR₁ρ) hb₁) z
      (ball_subset_ball hs₁ρ hz₁)).1.1
    refine ⟨hchart, ?_⟩
    have hnorm : ‖z‖ < s := by simpa using mem_ball.mp hz
    have hle := (hcontract b hb₁ z hz₁).trans (mul_le_of_le_one_left (norm_nonneg _) hκ1.le)
    change G (b, z) ∈ ball 0 s
    exact mem_ball.mpr (by simpa using hle.trans_lt hnorm)
  · intro j
    refine ⟨(hLb₂ j).mono (prod_mono (ball_subset_ball hrr₂) (ball_subset_ball hss₂)),
      (hKd j).mono (prod_mono (ball_subset_ball (hrr' j)) (ball_subset_ball (htt' j))), ?_⟩
    intro b hb
    obtain ⟨hk0, hinj, hright⟩ := hKspec j b (ball_subset_ball (hrr' j) hb)
    have hb₂ := ball_subset_ball hrr₂ hb
    exact ⟨hcent₂ b hb₂ j, fun z _ => chart_target _ _, hLzero₂ j b hb₂, hk0, hinj,
      fun w hw => hright w (ball_subset_ball (htt' j) hw)⟩
  · simpa only [hL00] using (hEq b (ball_subset_ball hrr₁ hb)).2.1
  · refine ⟨u, hu, huS, ?_⟩
    intro b hb z hz j
    have hbu := ball_subset_ball hrδ' hb
    have hzu := ball_subset_ball huδ' hz
    have hstep := huSpec b hbu z hzu j
    have hb₁ := ball_subset_ball hrr₁ hb
    have hz₁ := ball_subset_ball (huS.trans (hss₂.trans hs₂s)) hz
    change ratIterate (f b) 1 (lift b j z) ∈ (χ (next j)).source ∧
      step j (b, z) ∈ ball 0 s ∧
      L (next j) (b, step j (b, z)) =
        (if j.val + 1 < p + 1 then 1 else m b) * L j (b, z)
    refine ⟨hstep.1, hstep.2, ?_⟩
    have hmn := norm_pos_iff.mp (hmb b hb₁).1
    by_cases hjp : j.val + 1 < p + 1
    · have hnval : (next j).val = j.val + 1 := by rw [show next j = ⟨j.val + 1, hjp⟩ from dite_eq_left hjp]
      have hnzero : next j ≠ 0 := fun h => by
        have he := congrArg Fin.val h
        simp [hnval] at he
      have he := hTcomp b j (next j) 0 1 (p + 1 - (next j).val) z hstep.1
      have htidx : p + 1 - (next j).val + 1 = p + 1 - j.val := by rw [hnval]; omega
      rw [htidx] at he
      have htail : H (next j) (b, step j (b, z)) = H j (b, z) := he
      simp only [ite_eq_left hjp, one_mul, L, ite_eq_right hnzero, htail]
      by_cases hj : j = 0
      · subst j
        change (m b)⁻¹ * L₀ (b, G (b, z)) = L₀ (b, z)
        rw [hconj b hb₁ z hz₁, ← mul_assoc, inv_mul_cancel₀ hmn, one_mul]
      · rw [ite_eq_right hj]
    · have hnzero : next j = 0 := dite_eq_right hjp
      have htidx : p + 1 - j.val = 1 := by omega
      have htail : H j (b, z) = step j (b, z) := by simp [H, step, htidx, hnzero]
      simp only [ite_eq_right hjp, hnzero, L, ite_eq_left rfl]
      by_cases hj : j = 0
      · subst j
        change L₀ (b, step 0 (b, z)) = m b * L₀ (b, z)
        have hg : step 0 (b, z) = G (b, z) := by
          rw [← htail]
          rfl
        rw [hg, hconj b hb₁ z hz₁]
      · rw [ite_eq_right hj, htail, ← mul_assoc, mul_inv_cancel₀ hmn, one_mul]

end YeChenII
