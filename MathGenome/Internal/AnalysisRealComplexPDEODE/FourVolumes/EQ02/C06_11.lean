import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.ViablePolygons
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.C06_11
import Mathlib.Tactic.Module
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
open Filter Set Metric
open scoped Topology
namespace FourVolumes.EQ02
noncomputable section
variable {n : ℕ}
variable {K : Set (EuclideanSpace ℝ (Fin n))} {f : (EuclideanSpace ℝ (Fin n)) → (EuclideanSpace ℝ (Fin n))} {z : (EuclideanSpace ℝ (Fin n))} {T : ℝ}

private theorem forwardBound (p : PolygonData (EuclideanSpace ℝ (Fin n)) 0 T) (a b : ℝ) (ha : 0 ≤ a)
    (hab : a ≤ b) (hb : b ≤ T) (w : (EuclideanSpace ℝ (Fin n))) (C : ℝ)
    (hv : ∀ i : Fin p.n, ∀ r ∈ Icc a b, r ∈ Icc (p.node i.castSucc) (p.node i.succ) →
      ‖p.velocity i - w‖ ≤ C) :
    ‖p.path b - p.path a - (b-a) • w‖ ≤ (b-a)*C := by
  suffices aux : ∀ j : Fin (p.n+1), ∀ t ∈ Icc a b, t ≤ p.node j →
      ‖p.path t - p.path a - (t-a) • w‖ ≤ (t-a)*C from
    aux _ b ⟨hab, le_rfl⟩ (p.last.symm ▸ hb : b ≤ p.node (Fin.last p.n))
  intro j
  induction j using Fin.induction with
  | zero =>
    intro t ht hl
    rw [p.first] at hl
    rw [show t = a by exact le_antisymm (hl.trans ha) ht.1]
    simp
  | succ i ih =>
    intro t ht hl
    by_cases h : t ≤ p.node i.castSucc
    · exact ih t ht h
    let s := max a (p.node i.castSucc)
    have st : s ≤ t := max_le ht.1 (le_of_not_ge h)
    have as' : a ≤ s := le_max_left _ _
    have hs : ‖p.path s - p.path a - (s-a) • w‖ ≤ (s-a)*C := by
      rcases le_total a (p.node i.castSucc) with l|l
      · exact ih s ⟨as',st.trans ht.2⟩ (max_le l le_rfl)
      · simp [s, max_eq_left l]
    have se : s ∈ Icc (p.node i.castSucc) (p.node i.succ) :=
      ⟨le_max_right _ _, st.trans hl⟩
    have te : t ∈ Icc (p.node i.castSucc) (p.node i.succ) := ⟨se.1.trans st,hl⟩
    rw [show p.path t - p.path a - (t-a) • w =
      (p.path s - p.path a - (s-a) • w) + (t-s) • (p.velocity i - w) by
        rw [p.edge i t te, p.edge i s se]; module]
    apply (norm_add_le _ _).trans
    rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr st)]
    linarith [mul_le_mul_of_nonneg_left (hv i t ht te) (sub_nonneg.mpr st)]

private theorem pathBound (p : PolygonData (EuclideanSpace ℝ (Fin n)) 0 T) {a b : ℝ} (ha : a ∈ Icc 0 T)
    (hb : b ∈ Icc 0 T) (w : (EuclideanSpace ℝ (Fin n))) (C : ℝ)
    (hv : ∀ i : Fin p.n, ∀ r ∈ uIcc a b, r ∈ Icc (p.node i.castSucc) (p.node i.succ) →
      ‖p.velocity i - w‖ ≤ C) :
    ‖p.path b - p.path a - (b-a) • w‖ ≤ dist b a * C := by
  rw [Real.dist_eq]
  rcases le_total a b with h|h
  · rw [uIcc_of_le h] at hv
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact forwardBound p a b ha.1 h hb.2 w C hv
  rw [uIcc_of_ge h] at hv
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h), ← norm_neg,
    show -(p.path b - p.path a - (b-a) • w) = p.path a - p.path b - (a-b) • w by module]
  exact forwardBound p b a hb.1 h ha.2 w C hv

private theorem necessary {x : ℝ → (EuclideanSpace ℝ (Fin n))} (ht : 0 < T)
    (h : ClassicalIVP (univ ×ˢ K) (fun _ => f) (Icc 0 T) x 0 z) :
    f z ∈ nagumoCone K z := by
  obtain ⟨⟨_,hg,_,_,hd⟩,h0,rfl⟩ := h
  refine ⟨(hg 0 h0).2, ?_⟩
  have ev : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Icc 0 T := by
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds ht)] with t h1 h2 using ⟨le_of_lt h1,le_of_lt h2⟩
  have d := (hasDerivWithinAt_iff_tendsto.mp (hd 0 h0)).mono_left
    (show 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 T] 0 from le_inf nhdsWithin_le_nhds
      (le_principal_iff.mpr ev))
  have lim : Tendsto (fun t : ℝ => infDist (x 0 + t • f (x 0)) K / t)
      (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds d
    · filter_upwards [ev] with t h using div_nonneg infDist_nonneg h.1
    filter_upwards [ev] with t h
    simp only [sub_zero, Real.norm_of_nonneg h.1, div_eq_mul_inv, mul_comm t⁻¹]
    apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr h.1)
    apply (infDist_le_dist_of_mem (hg t h).2).trans
    rw [dist_comm, dist_eq_norm_sub]
    exact le_of_eq (congrArg (fun u => ‖u‖) (sub_add_eq_sub_sub (x t) (x 0) (t • f (x 0))))
  simpa using (EReal.tendsto_coe.mpr lim).liminf_eq

private theorem limitSolution {I : Set ℝ} (hi : SolutionInterval I) (h0 : (0 : ℝ) ∈ I)
    (hk : IsClosed K) (hz : z ∈ K) (hf : ContinuousOn f K)
    {M : ℝ} (hm : 0 ≤ M) (L : ℕ → ℝ)
    (cover : ∀ t ∈ I, ∀ᶠ j in atTop, t ∈ Icc 0 (L j))
    (ε : ℕ → ℝ) (he : Tendsto ε atTop (𝓝 0))
    (p : ∀ j, PolygonData (EuclideanSpace ℝ (Fin n)) 0 (L j)) (start : ∀ j : ℕ, (p j).path 0 = z)
    (nearK : ∀ j, ∀ t ∈ Icc 0 (L j), infDist ((p j).path t) K ≤ (M+1)*ε j)
    (edges : ∀ j : ℕ, ∀ i : Fin (p j).n, ‖(p j).velocity i‖ ≤ M+1 ∧
      ∃ y ∈ K, ‖((p j).velocity i - f y : (EuclideanSpace ℝ (Fin n)))‖ < ε j ∧
      ∀ r ∈ Icc ((p j).node i.castSucc) ((p j).node i.succ),
        dist ((p j).path r) y ≤ (M+2)*ε j) :
    ∃ x, ClassicalIVP (univ ×ˢ K) (fun _ => f) I x 0 z := by
  classical
  let U := Ultrafilter.of (atTop : Filter ℕ)
  let F := (U : Filter ℕ)
  have sub : F ≤ atTop := Ultrafilter.of_le _
  have lip (j : ℕ) {a b : ℝ} (ha : a ∈ Icc 0 (L j)) (hb : b ∈ Icc 0 (L j)) :
      dist ((p j).path b) ((p j).path a) ≤ dist b a * (M+1) := by
    simpa only [smul_zero, sub_zero, dist_eq_norm_sub] using
      pathBound (p j) ha hb 0 (M+1) (fun i _ _ _ => by simpa using (edges j i).1)
  have compact (t : ℝ) (ht : t ∈ I) :
      ∃ a, Tendsto (fun j => (p j).path t) F (𝓝 a) := by
    have bound : ∀ᶠ j in F, (p j).path t ∈ closedBall z (dist t 0 * (M+1)) := by
      filter_upwards [(cover t ht).filter_mono sub, (cover 0 h0).filter_mono sub] with j hj hj0
      simpa only [mem_closedBall, start j] using lip j hj0 hj
    obtain ⟨a,_,ha⟩ := (isCompact_closedBall z (dist t 0 * (M+1))).ultrafilter_le_nhds'
      (U.map (fun j => (p j).path t)) bound
    exact ⟨a,ha⟩
  choose! x hx using compact
  have e := he.mono_left sub
  have xk : MapsTo x I K := by
    intro t ht
    apply (hk.mem_iff_infDist_zero ⟨_,hz⟩).mpr
    have hlim := (continuous_infDist_pt K).continuousAt.tendsto.comp (hx t ht)
    apply le_antisymm _ infDist_nonneg
    have lim : Tendsto (fun j => (M+1)*ε j) F (𝓝 0) := by
      simpa using e.const_mul (M+1)
    exact le_of_tendsto_of_tendsto hlim lim
      (((cover t ht).filter_mono sub).mono fun j hj => nearK j t hj)
  have hd (a : ℝ) (ha : a ∈ I) : HasDerivWithinAt x (f (x a)) I a := by
    rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨δ,hδ,hcont⟩ := Metric.continuousWithinAt_iff.mp (hf _ (xk ha)) (c/2) (half_pos hc)
    have pos : 0 < M+1 := by linarith
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (ball_mem_nhds a (div_pos (show 0 < δ/3 by positivity) pos))] with b hb hab
    have small := (lt_div_iff₀ pos).mp (mem_ball.mp hab)
    rw [← dist_eq_norm_sub b a, mul_comm c]
    apply le_of_tendsto (( (hx b hb).sub (hx a ha)).sub tendsto_const_nhds).norm
    have elim : Tendsto (fun j => (M+2)*ε j) F (𝓝 0) := by simpa using e.const_mul (M+2)
    filter_upwards [(cover a ha).filter_mono sub, (cover b hb).filter_mono sub,
      e.eventually (gt_mem_nhds (half_pos hc)),
      elim.eventually (gt_mem_nhds (show 0 < δ/3 by positivity)),
      (hx a ha).eventually (ball_mem_nhds _ (show 0 < δ/3 by positivity))]
      with j ja jb je jd jx
    apply pathBound (p j) ja jb
    intro i r hr hre
    obtain ⟨_,y,hy,err,close⟩ := edges j i
    have ry := close r hre
    have ra := lip j ja (ordConnected_Icc.uIcc_subset ja jb hr)
    have dra : dist r a ≤ dist b a := by
      rw [dist_comm r, dist_comm b]
      exact Real.dist_left_le_of_mem_uIcc hr
    have dy : dist y (x a) < δ := by
      have h1 := dist_triangle y ((p j).path r) (x a)
      rw [dist_comm y ((p j).path r)] at h1
      have h2 := dist_triangle ((p j).path r) ((p j).path a) (x a)
      have h3 := mem_ball.mp jx
      change (M+2)*ε j < δ/3 at jd
      linarith [mul_le_mul_of_nonneg_right dra pos.le]
    have df := hcont hy dy
    rw [dist_eq_norm_sub] at df
    change ε j < c/2 at je
    have tri := dist_triangle ((p j).velocity i) (f y) (f (x a))
    simp only [dist_eq_norm_sub] at tri
    linarith
  have hcx : ContinuousOn x I := fun a ha => (hd a ha).continuousWithinAt
  refine ⟨x, ⟨hi, fun t ht => ⟨trivial, xk ht⟩, hcx, hf.comp hcx xk, hd⟩, h0, ?_⟩
  exact tendsto_nhds_unique (hx 0 h0) (tendsto_const_nhds.congr (fun j => (start j).symm))

private theorem constructSolution {I : Set ℝ} (hi : SolutionInterval I) (h0 : (0 : ℝ) ∈ I)
    (hk : IsClosed K) (hz : z ∈ K) (hf : ContinuousOn f K)
    (tan : ∀ y ∈ K, f y ∈ nagumoCone K y)
    {M : ℝ} (hm : 0 ≤ M) (L R : ℕ → ℝ)
    (cover : ∀ t ∈ I, ∀ᶠ j in atTop, t ∈ Icc 0 (L j))
    (pos : ∀ j, 0 < L j) (time : ∀ j, L j * (M+1) < R j)
    (bound : ∀ j, ∀ y ∈ K ∩ closedBall z (R j), ‖f y‖ ≤ M) :
    ∃ x, ClassicalIVP (univ ×ˢ K) (fun _ => f) I x 0 z := by
  let ε (j : ℕ) : ℝ := 1 / ((j : ℝ)+1) / 2
  have he : Tendsto ε atTop (𝓝 0) := by
    simpa [ε] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const 2
  have poly (j : ℕ) :=
    viablePolygons (ρ := R j) (ε := ε j) (M := M) f hk hz
      ((mul_pos (pos j) (by linarith : 0 < M+1)).trans (time j))
      (fun y hy => ⟨tan y hy.1,bound j y hy⟩) (pos j)
      ((lt_div_iff₀ (by linarith : 0 < M+1)).mpr (time j))
      (by unfold ε; positivity) (by
        unfold ε
        rw [div_lt_iff₀ (by norm_num : (0:ℝ)<2), div_lt_iff₀ (by positivity)]
        linarith [(Nat.cast_nonneg (α := ℝ) j)])
  choose p start nearK edges using poly
  apply limitSolution hi h0 hk hz hf hm L cover ε he p start nearK
  intro j i
  obtain ⟨hv,y,hy,err,close⟩ := edges j i
  exact ⟨hv,y,hy.1,err,close⟩

private theorem ray : SolutionInterval (Ici (0:ℝ)) :=
  ⟨ordConnected_Ici, 0, self_mem_Ici, 1, mem_Ici.mpr zero_le_one, zero_ne_one⟩

theorem nagumo : Specs.nagumo := by
  intro n K f _ hk hf
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro sol z hz
    obtain ⟨T,ht,x,hx⟩ := sol z hz
    exact necessary ht hx
  · intro tan z hz
    obtain ⟨M,hm⟩ := ((isCompact_closedBall z 1).inter_left hk).exists_bound_of_continuousOn
      (hf.mono inter_subset_left)
    have hM := (norm_nonneg _).trans (hm z ⟨hz,mem_closedBall_self zero_le_one⟩)
    let T := (1:ℝ) / 2 / (M+1)
    have ht : 0 < T := by unfold T; positivity
    have h0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,ht.le⟩
    refine ⟨T,ht,constructSolution ⟨ordConnected_Icc,0,h0,T,⟨ht.le,le_rfl⟩,ht.ne⟩
      h0 hk hz hf tan hM (fun _ => T) (fun _ => 1)
      (fun _ h => Eventually.of_forall fun _ => h) (fun _ => ht) ?_ (fun _ => hm)⟩
    intro j
    unfold T
    rw [div_mul_cancel₀ _ (by linarith : M+1 ≠ 0)]
    norm_num
  · intro hc tan z hz
    obtain ⟨M,hm⟩ := hc.exists_bound_of_continuousOn hf
    have hM := (norm_nonneg _).trans (hm z hz)
    apply constructSolution ray self_mem_Ici hk hz hf tan hM (fun j => j+1)
      (fun j => ((j:ℝ)+1)*(M+1)+1)
    · intro t ht
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop t)]
        with j hj using ⟨ht, hj.trans (le_add_of_nonneg_right zero_le_one)⟩
    · intro j; positivity
    · intro j; exact lt_add_one _
    · exact fun _ y hy => hm y hy.1

theorem singletonTest : Specs.singletonTest := by
  refine ⟨?_,?_,?_,?_⟩
  · simp [infDist_zero_of_mem (mem_singleton (0:ℝ))]
  · refine ⟨⟨ray,fun _ _ => ⟨trivial,rfl⟩,continuousOn_const,continuousOn_const,
      fun t _ => ?_⟩,self_mem_Ici,rfl⟩
    simpa using (hasDerivAt_const t (0:ℝ)).hasDerivWithinAt (s := Ici 0)
  · have hc : Continuous (fun t : ℝ => t^2/4) := by fun_prop
    refine ⟨⟨ray,fun _ _ => trivial,hc.continuousOn,hc.abs.sqrt.continuousOn,
      fun t ht => ?_⟩,self_mem_Ici,by norm_num⟩
    have ht' : 0 ≤ t := ht
    have eq : Real.sqrt |t^2/4| = 2*t/4 := by
      rw [abs_of_nonneg (by positivity), show t^2/4 = (t/2)^2 by ring,
        Real.sqrt_sq (by positivity)]
      ring
    dsimp only
    rw [eq]
    simpa [Pi.pow_def] using (((hasDerivAt_id' t).pow 2).div_const 4).hasDerivWithinAt (s := Ici 0)
  · intro t ht
    exact (show 0 < t^2/4 by positivity).ne'

end
end FourVolumes.EQ02
