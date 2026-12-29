import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.C01_09
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
namespace FourVolumes.EQ01.C01_09
open Spatial.Spec Symbols.Spec Filter Topology Set
variable {n : ℕ}

-- Straighten the level function with a change of variables tangent to the identity.
private lemma chart {φ : Space n → ℝ} {p w : Space n} {L : Cov n}
    (h : HasStrictFDerivAt φ L p) (hp : φ p = 0) (hw : L w = 1) (hc : ContDiffAt ℝ 1 φ p) :
    ∃ G : Space n → Space n, G p = p ∧ ContDiffAt ℝ 1 G p ∧
    fderiv ℝ G p = ContinuousLinearMap.id ℝ _ ∧ ∀ᶠ y in 𝓝 p, φ (G y) = L y - L p := by
  let F := fun x => x + (φ x - (L x - L p)) • w
  let e := ContinuousLinearEquiv.refl ℝ (Space n)
  have hf : HasStrictFDerivAt F (e : Space n →L[ℝ] Space n) p := by
    have d := (hasStrictFDerivAt_id (𝕜 := ℝ) p).add
      ((h.sub (L.hasStrictFDerivAt.sub_const (L p))).smul_const w)
    rw [sub_self, show (0 : Cov n).smulRight w = 0 by ext; simp, add_zero] at d
    exact d
  let G := hf.localInverse F e p
  have fp : F p = p := by simp [F,hp]
  have cf : ContDiffAt ℝ 1 F p :=
    contDiffAt_id.add ((hc.sub (L.contDiff.contDiffAt.sub contDiffAt_const)).smul contDiffAt_const)
  have cg : ContDiffAt ℝ 1 G (F p) := cf.to_localInverse hf.hasFDerivAt (by simp)
  have dg : HasFDerivAt G (ContinuousLinearMap.id ℝ _) (F p) :=
    hf.to_localInverse.hasFDerivAt
  have gp : G (F p) = p := hf.localInverse_apply_image
  have fg : ∀ᶠ y in 𝓝 (F p), F (G y) = y := hf.eventually_right_inverse
  rw [fp] at cg dg gp fg
  refine ⟨G,gp,cg,dg.fderiv,?_⟩
  filter_upwards [fg] with y hy
  have he : ∀ x, L (F x) = L p + φ x := by
    intro x
    simp [F, hw]
    ring
  have eq := he (G y)
  rw [hy] at eq
  linarith

open Metric
-- Apply the boundary extension theorem on a convex half-ball in the chart.
-- Only interior derivatives and their limits occur in Side.
private lemma traceDeriv {ψ u : Space n → ℝ} {p w : Space n} {L : Cov n}
    {H : Space n → Hess n} {A : Space n → Hess n →L[ℝ] ℝ} {r : Space n → ℝ}
    {G : Space n → Space n} (gp : G p = p) (cg : ContDiffAt ℝ 1 G p)
    (dg : fderiv ℝ G p = ContinuousLinearMap.id ℝ _)
    (eg : ∀ᶠ y in 𝓝 p, ψ (G y) = L y - L p) (hw : L w = 1)
    (hu : ContDiffAt ℝ 1 u p) (hs : Side u ψ p H A r)
    (a : Space n) (ha : L a = 0) :
    HasDerivAt ((fderiv ℝ u ∘ G) ∘ fun t : ℝ => p + t • a) (H p a) 0 := by
  let U := fderiv ℝ u ∘ G
  let T := {x | L p < L x}
  have tg : Tendsto G (𝓝 p) (𝓝 p) := by simpa only [gp] using cg.continuousAt.tendsto
  have ev : ∀ᶠ y in 𝓝 p, ContinuousAt U y ∧
      (y ∈ T → 0 < ψ (G y) ∧ HasFDerivAt U ((H (G y)).comp (fderiv ℝ G y)) y) := by
    filter_upwards [cg.eventually (by simp), tg.eventually (hu.eventually (by simp)),
      eg, tg.eventually (eventually_nhdsWithin_iff.mp hs.2)] with y cy uy ey hy
    refine ⟨(uy.continuousAt_fderiv (by simp)).comp cy.continuousAt, fun h => ?_⟩
    have e : 0 < ψ (G y) := ey.symm ▸ sub_pos.mpr (show L p < L y from h)
    exact ⟨e, (hy e).1.comp y (cy.differentiableAt (by simp)).hasFDerivAt⟩
  obtain ⟨δ,hδ,hd⟩ := nhds_basis_closedBall.mem_iff.mp ev
  let s := ball p δ ∩ T
  have d : HasFDerivWithinAt U (H p) (closure s) p := by
    apply hasFDerivWithinAt_closure_of_tendsto_fderiv (s := s)
    · exact fun y hy => ((hd (ball_subset_closedBall hy.1)).2 hy.2).2.differentiableAt.differentiableWithinAt
    · exact (convex_ball _ _).inter (convex_halfSpace_gt L.isLinear (L p))
    · exact isOpen_ball.inter (isOpen_lt continuous_const L.continuous)
    · intro y hy
      exact (hd (closure_ball_subset_closedBall
        (closure_mono (show s ⊆ ball p δ from inter_subset_left) hy))).1.continuousWithinAt
    · have t : Tendsto G (𝓝[s] p) (𝓝[{x | 0 < ψ x}] p) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨tg.mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with y hy
        exact ((hd (ball_subset_closedBall hy.1)).2 hy.2).1
      have c : ContinuousWithinAt (H ∘ G) s p := by
        unfold ContinuousWithinAt
        rw [Function.comp_apply, gp]
        exact hs.1.tendsto.comp t
      have b := (c.clm_comp (cg.continuousAt_fderiv (by simp)).continuousWithinAt).tendsto
      simp only [Function.comp_apply, gp, dg, ContinuousLinearMap.comp_id] at b
      apply b.congr'
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact ((hd (ball_subset_closedBall hy.1)).2 hy.2).2.fderiv.symm
  have dl : HasDerivAt (fun t : ℝ => p + t • a) a 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const a).const_add p)
  apply d.comp_hasDerivAt_of_eq 0 dl _ (by simp)
  have near := dl.continuousAt.eventually (ball_mem_nhds (p + (0 : ℝ) • a) hδ)
  simp only [zero_smul, add_zero] at near
  filter_upwards [near] with t ht
  apply isOpen_ball.inter_closure
  refine ⟨ht, ?_⟩
  let y := p + t • a
  have lim : Tendsto (fun b : ℝ => y + b • w) (𝓝[>] 0) (𝓝 y) := by
    simpa [Pi.add_def, y] using (continuous_const.add (continuous_id.smul continuous_const) :
      Continuous (fun b : ℝ => y + b • w)).continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
  apply mem_closure_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with b hb
  change L p < L (y + b • w)
  simpa [y, ha, hw] using (show 0 < b from hb)

private lemma limits {ψ u : Space n → ℝ} {p w : Space n} {L : Cov n}
    {H : Space n → Hess n} {A : Space n → Hess n →L[ℝ] ℝ} {r : Space n → ℝ}
    {G : Space n → Space n} (gp : G p = p) (cg : ContDiffAt ℝ 1 G p)
    (eg : ∀ᶠ y in 𝓝 p, ψ (G y) = L y - L p) (hw : L w = 1)
    (hu : ContDiffAt ℝ 1 u p)
    (ha : ∀ B, ContinuousAt (fun z : Space n × Hess n => A z.1 z.2) (p, B))
    (hr : ContinuousAt r p) (hs : Side u ψ p H A r) :
    A p (H p) = r p ∧ ∀ v z, H p v z = H p z v := by
  let s := {x | 0 < ψ x}
  have t : Tendsto (fun b : ℝ => p + b • w) (𝓝[>] 0) (𝓝 p) := by
    simpa [Pi.add_def] using (continuous_const.add (continuous_id.smul continuous_const) :
      Continuous (fun b : ℝ => p + b • w)).continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
  have tg : Tendsto (G ∘ fun b : ℝ => p + b • w) (𝓝[>] 0) (𝓝[s] p) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [gp] using cg.continuousAt.tendsto.comp t
    filter_upwards [t.eventually eg, self_mem_nhdsWithin] with b he hb
    change 0 < ψ (G (p + b • w))
    rw [he]
    simpa [hw] using (show 0 < b from hb)
  have : (𝓝[s] p).NeBot := tg.neBot
  obtain ⟨hc,he⟩ := hs
  constructor
  · have t : Tendsto (fun x => (x,H x)) (𝓝[s] p) (𝓝 (p,H p)) :=
      tendsto_id.mono_left nhdsWithin_le_nhds |>.prodMk_nhds hc
    exact tendsto_nhds_unique_of_eventuallyEq ((ha _).tendsto.comp t)
      (hr.continuousWithinAt (s := s)) (he.mono fun _ hx => hx.2)
  intro v z
  have tc (a b : Space n) : ContinuousWithinAt (fun x => H x a b) s p :=
    (hc.clm_apply continuousWithinAt_const).clm_apply continuousWithinAt_const
  apply tendsto_nhds_unique_of_eventuallyEq (tc v z) (tc z v)
  have hd : ∀ᶠ x in 𝓝 p, HasFDerivAt u (fderiv ℝ u x) x :=
    (hu.eventually (by simp)).mono fun _ hx => (hx.differentiableAt (by simp)).hasFDerivAt
  filter_upwards [he, hd.eventually_nhds.filter_mono nhdsWithin_le_nhds] with x hx dx
  exact second_derivative_symmetric_of_eventually dx hx.1 v z

theorem jump : JumpStatement := by
  intro n φ u p H K A b d f hφ hu ha hb hd₀ hf hH hK hne
  have hr : ContinuousAt (residual u b d f) p :=
    (hf.sub ((hu.continuousAt_fderiv (by simp)).clm_apply hb)).sub (hd₀.mul hu.continuousAt)
  obtain ⟨hp,hd,hn⟩ := hφ
  let L := fderiv ℝ φ p
  have h : HasStrictFDerivAt φ L p := hd.hasStrictFDerivAt (by norm_num)
  have ex : ∃ v, L v ≠ 0 := by
    by_contra! hz
    apply hn
    ext i
    exact hz (P201Specs.coordinate n i)
  obtain ⟨v,hv⟩ := ex
  let w := (L v)⁻¹ • v
  have hw : L w = 1 := by simp [w, hv]
  obtain ⟨G,gp,cg,dg,eg⟩ := chart h hp hw (hd.of_le (by norm_num))
  have en : ∀ᶠ y in 𝓝 p, (-φ) (G y) = (-L) y - (-L) p := by
    filter_upwards [eg] with y hy
    simp [hy]
    ring
  have wn : (-L) (-w) = 1 := by simp [hw]
  obtain ⟨eqH,sH⟩ := limits gp cg eg hw hu ha hr hH
  obtain ⟨eqK,sK⟩ := limits gp cg en wn hu ha hr hK
  let D := H p - K p
  have tang (a : Space n) (ha' : L a = 0) : D a = 0 := by
    have d₁ := traceDeriv gp cg dg eg hw hu hH a ha'
    have d₂ := traceDeriv gp cg dg en wn hu hK a (by simp [ha'])
    exact sub_eq_zero.mpr (d₁.unique d₂)
  have fac (a : Space n) : D a = L a • D w := by
    have t := tang (a - L a • w) (by simp [hw])
    rw [map_sub, map_smul, sub_eq_zero] at t
    exact t
  have symmD (a b : Space n) : D a b = D b a := by
    simp only [D, sub_apply, sH a b, sK a b]
  have rank : D = D w w • L.smulRight L := by
    ext a b
    rw [fac a, smul_apply, symmD w b, fac b]
    simp only [smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
    ring
  have nz : D w w ≠ 0 := by
    intro he
    rw [he] at rank
    have z : D = 0 := by rw [rank]; ext; simp
    exact hne (sub_eq_zero.mp z)
  have zero : A p D = 0 := by
    have add : D + K p = H p := by ext; simp [D]
    have e := congrArg (fun B => A p B) add
    change A p (D + K p) = A p (H p) at e
    rw [map_add, eqH, eqK] at e
    exact add_right_cancel (e.trans (zero_add _).symm)
  rw [rank, map_smul, smul_eq_mul] at zero
  exact (mul_eq_zero.mp zero).resolve_left nz

private lemma profile (x : ℝ) :
    HasDerivAt (fun t : ℝ => max t 0 ^ 2) (2 * max x 0) x := by
  have sq (a : ℝ) : HasDerivAt (fun t : ℝ => t ^ 2) (2 * a) a := by
    simpa [Pi.pow_def] using (hasDerivAt_id' a).pow 2
  rcases lt_trichotomy x 0 with h|h|h
  · rw [max_eq_right h.le, mul_zero]
    apply (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with t ht
    simp [max_eq_right (le_of_lt ht)]
  · subst x
    simp only [max_self, mul_zero]
    have l : HasDerivWithinAt (fun t : ℝ => max t 0 ^ 2) 0 (Iic 0) 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr
        (fun t ht => by simp [max_eq_right (show t ≤ 0 from ht)]) (by simp)
    have r : HasDerivWithinAt (fun t : ℝ => max t 0 ^ 2) 0 (Ici 0) 0 := by
      have d := sq 0
      rw [mul_zero] at d
      exact d.hasDerivWithinAt.congr
        (fun t ht => by simp [max_eq_left (show 0 ≤ t from ht)]) (by simp)
    exact (l.union r).hasDerivAt (by simp)
  · rw [max_eq_left h.le]
    apply (sq x).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with t ht
    simp [max_eq_left (le_of_lt ht)]

theorem waveExample : WaveStatement := by
  intro c
  have dw (z : Space 2) : HasFDerivAt (wave c) ((2 * max (phase c z) 0) • phase c) z :=
    (profile _).comp_hasFDerivAt z (phase c).hasFDerivAt
  have grad : fderiv ℝ (wave c) = fun z => (2 * max (phase c z) 0) • phase c :=
    funext fun z => (dw z).fderiv
  have pos (z : Space 2) (hz : 0 < phase c z) :
      HasFDerivAt (fderiv ℝ (wave c)) (frontHess c) z := by
    apply (((phase c).hasFDerivAt.const_smul (2 : ℝ)).smul_const (phase c)).congr_of_eventuallyEq
    filter_upwards [(phase c).continuous.continuousAt.eventually (lt_mem_nhds hz)] with y hy
    rw [grad]
    simp [max_eq_left (show 0 ≤ phase c y from le_of_lt hy)]
  have neg (z : Space 2) (hz : phase c z < 0) :
      HasFDerivAt (fderiv ℝ (wave c)) (0 : Hess 2) z := by
    apply (hasFDerivAt_const (𝕜 := ℝ) (0 : Cov 2) z).congr_of_eventuallyEq
    filter_upwards [(phase c).continuous.continuousAt.eventually (gt_mem_nhds hz)] with y hy
    rw [grad]
    simp [max_eq_right (show phase c y ≤ 0 from le_of_lt hy)]
  have x : phase c (P201Specs.coordinate 2 0) = 1 := by
    simp [phase, P201Specs.coordinate, P102.U4.coordinateVector]
  have t : phase c (P201Specs.coordinate 2 1) = -c := by
    simp [phase, P201Specs.coordinate, P102.U4.coordinateVector]
  refine ⟨contDiff_one_iff_fderiv.mpr ⟨fun z => (dw z).differentiableAt, ?_⟩, pos, neg, ?_, ?_⟩
  · rw [grad]
    exact (continuous_const.mul ((phase c).continuous.max continuous_const)).smul continuous_const
  · intro z hz
    rcases lt_or_gt_of_ne hz with h|h
    · simp [(neg z h).fderiv, waveOp]
    · rw [(pos z h).fderiv]
      simp [waveOp, frontHess, x, t]
      ring
  intro p hp
  refine ⟨⟨hp, (phase c).contDiff.contDiffAt, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro he
    have hh := congrArg (fun v : Space 2 => v 0) he
    change fderiv ℝ (phase c) p (P201Specs.coordinate 2 0) = 0 at hh
    rw [(phase c).hasFDerivAt.fderiv, x] at hh
    exact one_ne_zero hh
  · simp [waveOp, x, t, pow_two]
  · exact tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun y hy => (pos y hy).fderiv.symm)
  · exact tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun y hy => (neg y hy).fderiv.symm)
  · intro he
    have hh := congrArg (fun H : Hess 2 => H (P201Specs.coordinate 2 0) (P201Specs.coordinate 2 0)) he
    norm_num [frontHess, x] at hh

end FourVolumes.EQ01.C01_09
