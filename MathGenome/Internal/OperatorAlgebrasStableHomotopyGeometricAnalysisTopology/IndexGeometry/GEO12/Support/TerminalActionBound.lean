import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.TerminalActionBound
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SupportDistribution

noncomputable section
open Set Filter MeasureTheory Metric
open scoped ContDiff Topology
namespace IndexGeometry.GEO12.TerminalActionBound
open SupportDistribution DistanceCutoff Specs.IndexGeometry.GEO12.TerminalActionBound

private theorem uniformTaylor {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K W : Set E} (hk : IsCompact K) (hw : IsOpen W)
    (hkw : K ⊆ W) {F : E → ℝ} (hf : ∀ x ∈ W, ContDiffAt ℝ ∞ F x) :
    ∃ r > (0:ℝ), ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ K, ∀ y, ‖y-x‖ < r →
      y ∈ W ∧ F y ≤ F x + fderiv ℝ F x (y-x) + L * ‖y-x‖^2 := by
  obtain ⟨d,hd,hs⟩ := hk.exists_thickening_subset_open hw hkw
  let S := cthickening (d/2) K
  have hsw : S ⊆ W := (cthickening_subset_thickening' hd (half_lt_self hd) K).trans hs
  have hl : LocallyLipschitzOn S (fderiv ℝ F) := by
    intro x hx
    obtain ⟨L,t,ht,hL⟩ := ((hf x (hsw hx)).fderiv_right (m := 1) (by simp)).exists_lipschitzOnWith
    exact ⟨L,t,mem_nhdsWithin_of_mem_nhds ht,hL⟩
  obtain ⟨L,hL⟩ := hl.exists_lipschitzOnWith_of_compact hk.cthickening
  refine ⟨d/2,by positivity,L,L.coe_nonneg,?_⟩
  intro x hx y hy
  have hsub : closedBall x ‖y-x‖ ⊆ S :=
    fun w hw => mem_cthickening_of_dist_le w x _ K hx ((mem_closedBall.mp hw).trans hy.le)
  have hx' := mem_closedBall_self (x := x) (norm_nonneg (y-x))
  have hy' : y ∈ closedBall x ‖y-x‖ := by simp [mem_closedBall,dist_eq_norm]
  refine ⟨hsw (hsub hy'),?_⟩
  have hb : ∀ w ∈ closedBall x ‖y-x‖, ‖fderiv ℝ F w - fderiv ℝ F x‖ ≤ L * ‖y-x‖ := by
    intro w hw
    rw [← dist_eq_norm]
    exact (hL.dist_le_mul w (hsub hw) x (hsub hx')).trans
      (mul_le_mul_of_nonneg_left (mem_closedBall.mp hw) L.coe_nonneg)
  have he := (convex_closedBall x ‖y-x‖).norm_image_sub_le_of_norm_fderiv_le'
    (fun w hw => (hf w (hsw (hsub hw))).differentiableAt (by simp)) hb hx' hy'
  rw [Real.norm_eq_abs,mul_assoc,← sq] at he
  linarith [(abs_le.mp he).2]

variable {n : ℕ}

private def squares (h : V n) := ∑ i, (h i)^2

private theorem norm_sq_le (h : V n) : ‖h‖^2 ≤ squares h := by
  have hp : 0 ≤ squares h := Finset.sum_nonneg fun _ _ => sq_nonneg _
  apply (Real.le_sqrt (norm_nonneg _) hp).mp
  rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  intro i
  rw [Real.norm_eq_abs,Real.le_sqrt (abs_nonneg _) hp,sq_abs]
  exact Finset.single_le_sum (f := fun j => (h j)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

private theorem smooth_dx {P : V n → ℝ} (hP : ContDiff ℝ ∞ P) (i : Fin n) :
    ContDiff ℝ ∞ (fun x => dx P x i) :=
  (hP.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem polynomial_bound (P : V n → ℝ) (hP : ContDiff ℝ ∞ P) :
    ∃ C : ℝ, ∀ (A : V n →L[ℝ] ℝ) (b : ℝ) (p : V n),
      let f := fun x => b + A (x-p) + P (x-p)
      ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ f x ∧
        ∀ i j, |dx (fun y => dx f y j) x i| ≤ C := by
  let H := fun (x : V n) (i j : Fin n) => dx (fun y => dx P y j) x i
  obtain ⟨B,hB⟩ := (Set.finite_range (fun ij : Fin n × Fin n => |H 0 ij.1 ij.2|)).bddAbove
  refine ⟨B+1,?_⟩
  intro A b p f
  have hs (x : V n) := (hasFDerivAt_id (𝕜 := ℝ) x).sub_const p
  have dh (j : Fin n) : (fun y => dx f y j) = fun y => A (e j) + dx P (y-p) j := by
    funext y
    have hd := ((A.hasFDerivAt.comp y (hs y)).const_add b).add
      (((hP.differentiable (by simp)) (y-p)).hasFDerivAt.comp y (hs y))
    exact congrArg (fun T : V n →L[ℝ] ℝ => T (e j)) hd.fderiv
  have hf : ContDiff ℝ ∞ f := by unfold f; fun_prop
  refine Eventually.and (Eventually.of_forall fun _ => hf.contDiffAt) ?_
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  have ht : Tendsto (fun x => |H (x-p) i j|) (𝓝 p) (𝓝 |H 0 i j|) := by
    have hc : Continuous (fun x => |H (x-p) i j|) :=
      (((smooth_dx (smooth_dx hP j) i).continuous.comp (continuous_id.sub continuous_const))).abs
    simpa using hc.tendsto p
  have hb : |H 0 i j| ≤ B := hB ⟨(i,j),rfl⟩
  filter_upwards [ht.eventually (gt_mem_nhds (show |H 0 i j| < B+1 by linarith))] with x hx
  rw [dh]
  have hd := ((((smooth_dx hP j).differentiable (by simp)) (x-p)).hasFDerivAt.comp x
    (hs x)).const_add (A (e j))
  unfold dx
  erw [hd.fderiv]
  exact le_of_lt hx

private abbrev Params (n : ℕ) := (Space n × V n) × ℝ
private abbrev Input (n : ℕ) := Params n × V n

private def pos (w : Input n) : Space n := (w.1.1.1.1, w.1.1.1.2 + w.1.2 • w.2)
private def energy (G : MetricField 1 n) (δ : ℝ) (w : Input n) :=
  Q G (pos w) (w.1.1.2 + (1/δ) • w.2)

private theorem energy_smooth {U : Set (Space n)} {G : MetricField 1 n} (hg : Regular U G)
    (δ : ℝ) (w : Input n) (hw : pos w ∈ U) : ContDiffAt ℝ ∞ (energy G δ) w := by
  have hp : ContDiff ℝ ∞ (pos (n := n)) := by unfold pos; fun_prop
  unfold energy Q
  apply ContDiffAt.sum
  intro i _
  apply ContDiffAt.sum
  intro j _
  have hc := ((hg.2.2 i j).contDiffAt (hg.1.mem_nhds hw)).comp w hp.contDiffAt
  exact (hc.mul (by fun_prop)).mul (by fun_prop)

private theorem integrated_bound {K : Set (Params n)} (hk : IsCompact K)
    {W : Set (Input n)} (hw : IsOpen W) (hkw : ∀ p ∈ K, (p,0) ∈ W)
    {F : Input n → ℝ} (hf : ∀ x ∈ W, ContDiffAt ℝ ∞ F x)
    (δ : ℝ) :
    ∃ C : ℝ, ∀ (a b : ℝ), a < b → b-a = δ →
      ∀ p : ℝ → Params n, ContinuousOn p (Icc a b) → MapsTo p (Icc a b) K →
      (∀ s ∈ Icc a b, F (p s,0) = 1) → ∀ q : V n,
      (∀ᶠ x in 𝓝 q, ∀ s ∈ Icc a b, (p s,x-q) ∈ W) ∧
      ∃ f : V n → ℝ, f q = b ∧ ∀ᶠ x in 𝓝 q,
        ContDiffAt ℝ ∞ f x ∧ (∀ i j, |dx (fun y => dx f y j) x i| ≤ C) ∧
        a + ((1/2:ℝ) * (∫ s in a..b, F (p s,x-q)) + (b-a)/2) ≤ f x := by
  have hk0 : IsCompact (K ×ˢ ({0} : Set (V n))) := hk.prod isCompact_singleton
  have hsub : K ×ˢ ({0} : Set (V n)) ⊆ W := by
    rintro ⟨p,v⟩ ⟨hp,hv⟩
    change v = 0 at hv
    subst v
    exact hkw _ hp
  obtain ⟨r,hr,L,hL,hT⟩ := uniformTaylor hk0 hw hsub hf
  let P := fun h : V n => (1/2:ℝ) * (δ * (L * squares h))
  have hP : ContDiff ℝ ∞ P := by unfold P squares; fun_prop
  obtain ⟨C,hC⟩ := polynomial_bound P hP
  refine ⟨C,?_⟩
  intro a b hab he p hp hpk h1 q
  let D := fun s => fderiv ℝ F (p s,0)
  have hD : ContinuousOn D (Icc a b) := by
    intro s hs
    exact ((hf _ (hkw _ (hpk hs))).continuousAt_fderiv (by simp)).comp_continuousWithinAt (f := fun t => (p t,0))
      ((hp s hs).prodMk_nhds continuousWithinAt_const)
  let A := (1/2:ℝ) • (∫ s in a..b, D s).comp (ContinuousLinearMap.inr ℝ (Params n) (V n))
  have ht (h : V n) (hh : ‖h‖ < r) (s : ℝ) (hs : s ∈ Icc a b) :
      (p s,h) ∈ W ∧ F (p s,h) ≤ 1 + D s (0,h) + L * squares h := by
    have heq : (p s,h) - (p s,(0 : V n)) = (0,h) := by simp [Prod.mk_sub_mk]
    have hn : ‖((0 : Params n),h)‖ = ‖h‖ := by simp [Prod.norm_def]
    have hh' := hT (p s,0) ⟨hpk hs,rfl⟩ (p s,h) (by rwa [heq,hn])
    rw [heq,hn,h1 s hs] at hh'
    exact ⟨hh'.1,hh'.2.trans (add_le_add_right (mul_le_mul_of_nonneg_left (norm_sq_le h) hL) _)⟩
  have hev : ∀ᶠ x in 𝓝 q, ‖x-q‖ < r := by
    filter_upwards [ball_mem_nhds q hr] with x hx using by rwa [← dist_eq_norm]
  constructor
  · filter_upwards [hev] with x hx using fun s hs => (ht _ hx s hs).1
  refine ⟨fun x => b + A (x-q) + P (x-q),by simp [P,squares],?_⟩
  filter_upwards [hev,hC A b q] with x hx hcx
  refine ⟨hcx.1,hcx.2,?_⟩
  let h := x-q
  have hF : ContinuousOn (fun s => F (p s,h)) (Icc a b) := by
    intro s hs
    exact (hf _ (ht h hx s hs).1).continuousAt.comp_continuousWithinAt (f := fun t => (p t,h))
      ((hp s hs).prodMk_nhds continuousWithinAt_const)
  have hi := hD.intervalIntegrable_of_Icc (μ := volume) hab.le
  have hi' : IntervalIntegrable (fun s => D s (0,h)) volume a b :=
    (hD.clm_apply continuousOn_const).intervalIntegrable_of_Icc hab.le
  have hle := intervalIntegral.integral_mono_on hab.le (hF.intervalIntegrable_of_Icc hab.le)
    ((intervalIntegrable_const (c := (1:ℝ)) |>.add hi').add
      (intervalIntegrable_const (c := L * squares h))) (fun s hs => (ht h hx s hs).2)
  rw [intervalIntegral.integral_add (intervalIntegrable_const.add hi') intervalIntegrable_const,
    intervalIntegral.integral_add intervalIntegrable_const hi',
    ← ContinuousLinearMap.intervalIntegral_apply hi, intervalIntegral.integral_const,
    intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul] at hle
  change a + (1/2 * (∫ s in a..b, F (p s,h)) + (b-a)/2) ≤
    b + 1/2 * (∫ s in a..b, D s) (0,h) + 1/2 * (δ * (L * squares h))
  rw [← he]
  linarith

theorem bound : Specs.IndexGeometry.GEO12.TerminalActionBound.bound := by
  intro n U G hg z hz
  obtain ⟨ρ,hρ,hU⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hg.1.mem_nhds hz)
  refine ⟨ρ,hρ,hU,?_⟩
  intro δ hδ
  let K : Set (Params n) := unitBundle G (closedBall z ρ) ×ˢ Icc 0 1
  have hk : IsCompact K := (unit_compact hg (isCompact_closedBall _ _) hU).prod isCompact_Icc
  let W : Set (Input n) := pos ⁻¹' U
  have hw : IsOpen W := hg.1.preimage (by unfold pos; fun_prop)
  have hkw : ∀ p ∈ K, (p,0) ∈ W := by
    intro p hp
    change pos (p,0) ∈ U
    simpa [pos] using hU hp.1.1
  obtain ⟨C,hC⟩ := integrated_bound hk hw hkw (energy_smooth hg δ) δ
  refine ⟨C,?_⟩
  intro τ a b hab he c hc hm hq
  let p : ℝ → Params n := fun s => (((τ,c s),deriv c s),(s-a)/(b-a))
  have hp : ContinuousOn p (Icc a b) := by
    intro s hs
    have hc' := (hc s hs).continuousAt
    have hd := ((hc s hs).derivWithin (m := 0) (by simp)).continuousAt
    exact (((continuousAt_const.prodMk hc').prodMk hd).prodMk
      ((continuousAt_id.sub continuousAt_const).div_const _)).continuousWithinAt
  have hpk : MapsTo p (Icc a b) K := by
    intro s hs
    refine ⟨⟨hm s hs,?_⟩,?_⟩
    · change Real.sqrt (Q G (τ,c s) (deriv c s)) = 1
      rw [hq s hs,Real.sqrt_one]
    · change (s-a)/(b-a) ∈ Icc (0:ℝ) 1
      exact ⟨div_nonneg (sub_nonneg.mpr hs.1) (sub_nonneg.mpr hab.le),
        (div_le_one (sub_pos.mpr hab)).mpr (by linarith [hs.2])⟩
  have h1 : ∀ s ∈ Icc a b, energy G δ (p s,0) = 1 := by
    intro s hs
    simpa [energy,p,pos] using hq s hs
  have H := hC a b hab he p hp hpk h1 (c b)
  subst δ
  exact H

end IndexGeometry.GEO12.TerminalActionBound
