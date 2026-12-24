import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LSameEntry
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CLogStep
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch05.UnivalentHolomorphicInverse
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch09.Rouche

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LFixedCrossing
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LPositiveTranslations
noncomputable section

open Filter Set Function Metric
open scoped ENNReal Topology BigOperators

namespace YeChenExp

open Specs.YeChenExp
open Base CAnnulusDef CDepthDef CPuzzleDef CReturnDef LComponentData L213
  LInnerKernel LLiftData LReturns Limits CLogStep Scales

private theorem compact_moving {l : Filter ℕ} {K : Set ℂ} {F : ℕ → ℂ → ℂ}
    {G : ℂ → ℂ} {u : ℕ → ℂ} {v : ℂ} (h : TendstoUniformlyOn F G l K)
    (hu : Tendsto u l (𝓝 v)) (hK : ∀ᶠ n in l, u n ∈ K)
    (hG : ContinuousAt G v) : Tendsto (fun n => F n (u n)) l (𝓝 (G v)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h (ε / 2) (half_pos hε), hK,
    Metric.tendsto_nhds.mp (hG.tendsto.comp hu) (ε / 2) (half_pos hε)] with n hn hk hg
  have hh := hn (u n) hk
  rw [dist_comm] at hh
  change dist (G (u n)) (G v) < ε / 2 at hg
  exact (dist_triangle _ (G (u n)) _).trans_lt (by linarith)

private theorem eventually_preimage {l : Filter ℕ} {R : Set ℂ} {v : ℂ} {ρ : ℝ}
    {F : ℕ → ℂ → ℂ} {B : ℂ → ℂ} {w : ℕ → ℂ} {w₀ : ℂ}
    (hρ : 0 < ρ) (hK : closedBall v ρ ⊆ R) (hB : UnivalentOn R B)
    (hF : ∀ᶠ n in l, D12Complex.HolomorphicOn R (F n))
    (hconv : TendstoUniformlyOn F B l (closedBall v ρ))
    (hw : Tendsto w l (𝓝 w₀)) (hw₀ : w₀ ∈ B '' ball v ρ) :
    ∀ᶠ n in l, ∃ u ∈ ball v ρ, F n u = w n := by
  obtain ⟨u, hu, rfl⟩ := hw₀
  have hne (z : ℂ) (hz : z ∈ sphere v ρ) : B z ≠ B u := by
    intro he
    have hzu := hB.2 (hK (sphere_subset_closedBall hz)) (hK (ball_subset_closedBall hu)) he
    exact (ne_of_lt (mem_ball.mp hu)) (hzu ▸ mem_sphere.mp hz)
  have hBc : ContinuousOn B (sphere v ρ) := fun z hz =>
    (hB.1.2 z (hK (sphere_subset_closedBall hz))).continuousAt.continuousWithinAt
  have hcont : ContinuousOn (fun z => ‖B z - B u‖) (sphere v ρ) :=
    (hBc.sub continuousOn_const).norm
  obtain ⟨a, ha, hmin⟩ := (isCompact_sphere v ρ).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr hρ.le) hcont
  have hpos : 0 < ‖B a - B u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hne a ha))
  filter_upwards [hF, Metric.tendstoUniformlyOn_iff.mp hconv _ (half_pos hpos),
    Metric.tendsto_nhds.mp hw _ (half_pos hpos)] with n hn hFn hwn
  let L := fun z => B z - B u
  let G := fun z => F n z - w n
  have hboundary (z : ℂ) (hz : z ∈ sphere v ρ) : ‖G z - L z‖ < ‖L z‖ := by
    have he : G z - L z = (F n z - B z) - (w n - B u) := by dsimp [G,L]; ring
    rw [he]
    refine (norm_sub_le _ _).trans_lt ?_
    have h1 := hFn z (sphere_subset_closedBall hz)
    have h2 : ‖B a - B u‖ ≤ ‖L z‖ := hmin hz
    rw [dist_comm, dist_eq_norm] at h1
    rw [dist_eq_norm] at hwn
    linarith
  have hL : D12Complex.HolomorphicOn R L := ⟨hB.1.1, fun z hz => (hB.1.2 z hz).sub_const _⟩
  have hG : D12Complex.HolomorphicOn R G := ⟨hn.1, fun z hz => (hn.2 z hz).sub_const _⟩
  obtain ⟨hord, S, T, hS, hT, hsum⟩ :=
    D12Complex.Rouche.circle R v ρ L G hρ hL hG hK hboundary
  have hLu : L u = 0 := sub_self _
  have huS := (hS u).2 ⟨hu, hLu⟩
  have hpos' : 0 < analyticOrderNatAt L u :=
    (D12Complex.LocalZeroFactorization.finiteOrder_zero_iff _ _ _ (hord u hu).1).1 hLu
  have hsum' : 0 < ∑ a ∈ S, analyticOrderNatAt L a :=
    hpos'.trans_le (Finset.single_le_sum (fun _ _ => Nat.zero_le _) huS)
  rw [hsum] at hsum'
  obtain ⟨z, hz⟩ : T.Nonempty := Finset.nonempty_of_ne_empty (by
    intro he
    simp [he] at hsum')
  exact ⟨z, ((hT z).1 hz).1, sub_eq_zero.mp ((hT z).1 hz).2⟩

private theorem eventual_log_iterates {l : Filter ℕ} [l.NeBot]
    {D : ℕ → Set ℂ} {φ ψ : ℕ → ℂ → ℂ} {H : ℕ → ℝ} {z : ℕ → ℂ}
    {f : ℂ → ℂ} {p q : ℕ → ℕ} {a b : ℝ} {κ : ℝ≥0∞}
    (hF : ∀ᶠ n in l, D12Complex.BiholomorphicPair (D n) unitDisk (φ n) (ψ n) ∧ 0 < H n)
    (hH : Tendsto H l atTop) (hz : ∀ᶠ n in l, z n ∈ D n)
    (hδ : Tendsto (fun n => depthDelta (φ n) (z n)) l (𝓝 0))
    (hδpos : ∀ᶠ n in l, 0 < depthDelta (φ n) (z n))
    (hκ : 0 < κ) (hdepth : Tendsto (markedDepth D φ H z) l (𝓝 κ))
    (hf : Differentiable ℂ f)
    (hrot : ∀ b₀ > (0 : ℝ),
      DepthRotationAt l D φ H f 1 p (fun _ => a) b₀ ∧
      DepthRotationAt l D φ H f 1 q (fun _ => -b) b₀)
    (m j : ℕ) :
    ∃ L : ℕ → ℂ → ℂ,
      LogLift l f (fun n => m * p n + j * q n) (fun n => depthLogChart (φ n) (ψ n) (z n)) L ∧
      ∀ ⦃K : Set ℂ⦄, IsCompact K → K ⊆ depthHalfPlane →
        TendstoUniformlyOn L
          (fun V => V + Complex.I * ((m * a - j * b) * (κ⁻¹).toReal : ℝ)) l K := by
  classical
  let good := fun n => D12Complex.BiholomorphicPair (D n) unitDisk (φ n) (ψ n) ∧ 0 < H n
  obtain ⟨n₀, hn₀⟩ := hF.exists
  let k : ℕ → ℕ := fun n => if good n then n else n₀
  let D' := D ∘ k
  let φ' := φ ∘ k
  let ψ' := ψ ∘ k
  let H' := H ∘ k
  have hk : ∀ᶠ n in l, k n = n := hF.mono fun n hn => ite_eq_left hn
  have hg : ∀ n, good (k n) := by
    intro n
    dsimp [k]
    split_ifs with h
    · exact h
    · exact hn₀
  have hfamily : DepthDiskFamily l D' φ' ψ' H' :=
    ⟨fun n => (hg n).1, fun n => (hg n).2,
      hH.congr' (hk.mono fun n hn => by simp [H', hn])⟩
  have hradius : Tendsto (fun n => depthRadius (φ' n) (z n)) l (𝓝 1) := by
    have he := (Real.continuous_exp.continuousAt.tendsto.comp hδ.neg)
    rw [neg_zero, Real.exp_zero] at he
    apply he.congr'
    filter_upwards [hk, hδpos] with n hn hd
    have hρ : 0 < depthRadius (φ n) (z n) :=
      lt_of_le_of_ne (norm_nonneg _) (by
        intro heq
        change 0 = depthRadius (φ n) (z n) at heq
        simp [CDepthDef.depthDelta, ← heq] at hd)
    simp [φ', hn, CDepthDef.depthDelta, Real.exp_log hρ]
  have hrot' (u : ℕ → ℕ) (β : ℕ → ℝ)
      (h : ∀ b₀ > 0, DepthRotationAt l D φ H f 1 u β b₀) :
      LogRotation l D' φ' H' f 1 u β κ := by
    have h' (b₀ : ℝ) (hb₀ : 0 < b₀) : DepthRotationAt l D' φ' H' f 1 u β b₀ := by
      refine ⟨?_, fun ε hε => ?_⟩
      · filter_upwards [hk, (h b₀ hb₀).1] with n hn hh
        simpa [D', φ', H', hn] using hh
      · filter_upwards [hk, (h b₀ hb₀).2 ε hε] with n hn hh
        simpa [D', φ', H', hn] using hh
    by_cases htop : κ = ∞
    · simp only [LogRotation, ite_eq_left htop]
      exact ⟨1, one_pos, h' 1 one_pos⟩
    · simpa only [LogRotation, ite_eq_right htop] using h'
  obtain ⟨L, hL, hlim⟩ := logarithmic_iterates hfamily
    (hz.congr (hk.mono fun n hn => by simp [D', hn])) hradius hκ
    (hdepth.congr' (hk.mono fun n hn => by simp [CDepthDef.markedDepth, D', φ', H', hn]))
    hf (tendsto_const_nhds (x := a)) (hrot' p (fun _ => a) fun b₀ h => (hrot b₀ h).1)
    m j (fun _ => ⟨tendsto_const_nhds, hrot' q (fun _ => -b) fun b₀ h => (hrot b₀ h).2⟩)
  refine ⟨L, ?_, fun K hK hKS => ?_⟩
  · intro K hK hKS
    filter_upwards [hk, hL hK hKS] with n hn hh
    simpa [φ', ψ', hn] using hh
  · simpa only [Int.cast_one, one_mul] using hlim hK hKS

private theorem advance_commutes {f : ℂ → ℂ} {J Λ : ℂ → ℂ} {R : Set ℂ}
    {s T m τ : ℕ} {u v w : ℂ}
    (hm : m ≤ s + T) (hu : u ∈ R) (hv : v ∈ R) (hw : w ∈ R)
    (hJ : EqOn ((f^[s]) ∘ J) Λ R) (hinj : InjOn ((f^[s + T]) ∘ J) R)
    (he : (f^[m]) (J u) = (f^[τ]) ((f^[m]) (J v)))
    (hΛ : (f^[τ]) (Λ v) = Λ w) : u = w := by
  have hsplit (z : ℂ) : (f^[s + T - m]) ((f^[m]) z) = (f^[s + T]) z := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hm]
  apply hinj hu hw
  simp only [Function.comp_apply]
  calc
    (f^[s + T]) (J u) = (f^[s + T - m]) ((f^[m]) (J u)) :=
      (hsplit _).symm
    _ = (f^[τ]) ((f^[s + T]) (J v)) := by
      rw [he, ← Function.iterate_add_apply, Nat.add_comm (s + T - m) τ,
        Function.iterate_add_apply (f := f) τ (s + T - m), hsplit]
    _ = (f^[s + T]) (J w) := by
      rw [Nat.add_comm s T]
      simp only [Function.iterate_add_apply]
      rw [← Function.iterate_add_apply, Nat.add_comm τ T, Function.iterate_add_apply,
        show (f^[s]) (J v) = Λ v from hJ hv, hΛ,
        show (f^[s]) (J w) = Λ w from hJ hw]


private theorem stretch_ball {v : ℝ} (hv : 1 ≤ v) :
    StretchNeighborhood (ball (v : ℂ) (v - 1 / 2)) := by
  have hr : 0 < v - 1 / 2 := by linarith
  rw [StretchNeighborhood, closure_ball _ hr.ne']
  refine ⟨isOpen_ball, ?_, isCompact_closedBall _ _, ?_⟩
  · rw [mem_ball, dist_eq_norm]
    have he : (1 : ℂ) - (v : ℂ) = ((1 - v : ℝ) : ℂ) := by push_cast; rfl
    rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    linarith
  · intro z hz
    have h := mem_closedBall.mp hz
    rw [dist_eq_norm] at h
    have hp := Complex.abs_re_le_norm (z - (v : ℂ))
    simp only [Complex.sub_re, Complex.ofReal_re] at hp
    change 0 < z.re
    linarith [(neg_le_abs (z.re - v)).trans (hp.trans h)]

private theorem derivative_from_translations {C : ℂ → ℂ} {v : ℂ}
    (hC : D12Complex.HolomorphicOn depthHalfPlane C) (hv : v ∈ depthHalfPlane)
    {κ : ℝ≥0∞} (hκ : 0 < κ) {E : Set ℝ} (hE : Dense E)
    {ε : ℝ} (hε : 0 < ε)
    (he : ∀ t ∈ E ∩ Ioo (-ε) ε,
      C (v + Complex.I * (t * (κ⁻¹).toReal : ℝ)) = C v + (t : ℂ) * Complex.I) :
    κ ≠ ∞ ∧ deriv C v = (κ.toReal : ℂ) := by
  let k := (κ⁻¹).toReal
  let line : ℝ → ℂ := fun t => v + Complex.I * (t * k : ℝ)
  have hline : Continuous line := by dsimp [line]; fun_prop
  have hlmem (t : ℝ) : line t ∈ depthHalfPlane := by
    simpa [line, CDepthDef.depthHalfPlane, Complex.add_re, Complex.mul_re] using hv
  have hCl : Continuous (C ∘ line) := continuous_iff_continuousAt.mpr fun t =>
    (hC.2 _ (hlmem t)).continuousAt.comp hline.continuousAt
  have hr : Continuous (fun t : ℝ => C v + (t : ℂ) * Complex.I) := by fun_prop
  have hall : ∀ t ∈ Ioo (-ε) ε,
      C (line t) = C v + (t : ℂ) * Complex.I := by
    intro t ht
    exact closure_minimal he (isClosed_eq hCl hr)
      (by simpa only [inter_comm] using hE.open_subset_closure_inter isOpen_Ioo ht)
  have hfin : κ ≠ ∞ := by
    intro hinf
    have hh := hall (ε / 2) (by constructor <;> linarith)
    have ht : ((ε / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (half_pos hε).ne'
    have hz : (C v : ℂ) = C v + ((ε / 2 : ℝ) : ℂ) * Complex.I := by
      simpa [line, k, hinf] using hh
    exact (mul_ne_zero ht Complex.I_ne_zero) (by linear_combination -hz)
  refine ⟨hfin, ?_⟩
  have hreal : 0 < κ.toReal := ENNReal.toReal_pos hκ.ne' hfin
  have hk : k = κ.toReal⁻¹ := ENNReal.toReal_inv _
  have hkne : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by rw [hk]; positivity)
  let step : ℝ → ℂ := fun t => Complex.I * (t * k : ℝ)
  have hstep : Continuous step := by dsimp [step]; fun_prop
  have hstep0 : step 0 = 0 := by simp [step]
  have hstep_lim : Tendsto step (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · rw [← hstep0]
      exact hstep.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : t ≠ 0 := ht
      have hcast : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht'
      change step t ≠ 0
      simp only [step, Complex.ofReal_mul]
      exact mul_ne_zero Complex.I_ne_zero (mul_ne_zero hcast hkne)
  have hlim := (hC.2 v hv).hasDerivAt.tendsto_slope_zero.comp hstep_lim
  apply tendsto_nhds_unique hlim
  refine tendsto_const_nhds.congr' ?_
  have hnear : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ∈ Ioo (-ε) ε :=
    nhdsWithin_le_nhds (Ioo_mem_nhds (by linarith) hε)
  filter_upwards [hnear, self_mem_nhdsWithin] with t ht ht'
  have htne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht'
  change (κ.toReal : ℂ) = (step t)⁻¹ * (C (line t) - C v)
  rw [hall t ht, add_sub_cancel_left]
  simp only [step, hk, Complex.ofReal_mul, Complex.ofReal_inv]
  have hκne : (κ.toReal : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hreal.ne'
  field_simp [Complex.I_ne_zero]


theorem fixed_disk_same_entry_conditional
    (crossing : LFixedCrossing.fixed_disk_crossing_type)
    (translations : LPositiveTranslations.positive_translations_type) :
    LSameEntry.fixed_disk_same_entry_type := by
  classical
  intro param μ U r d mark Γ E hd hΓ hE A S f l G hG P Q β hPQ hinj hdis hcoord
    basis p q hp hq hp' hq' a b ha hb hirr W V Xminus X Xplus hXm hX hXp hgap
    chart T H Φ D hreturn hsection φ ψ hfamily hH hrot N hN x s J κ z Λ
    hκ hdepth hδ hfirst hJ
  have : l.NeBot := U.1.neBot
  have hf : Differentiable ℂ f := Complex.differentiable_exp.const_mul _
  have hKpos : 0 < κ :=
    (ENNReal.ofReal_pos.mpr (by linarith : 0 < Xplus - X)).trans_le hκ
  have hend : ∀ᶠ n in l, (f^[s n]) (J n (N : ℂ)) ∈ D X n := by
    have hRN : (N : ℂ) ∈ ball (N : ℂ) (N - 1 / 2) := mem_ball_self (by linarith)
    filter_upwards [hJ _ (stretch_ball hN.le), hfamily, hfirst] with n hn hpq hz
    have hρ : 0 < depthRadius (φ n) (z n) :=
      lt_of_le_of_ne (norm_nonneg _) (by
        intro he
        have hδn := hz.1
        change 0 = depthRadius (φ n) (z n) at he
        simp [CDepthDef.depthDelta, ← he] at hδn)
    have hNmem : (N : ℂ) ∈ depthHalfPlane := by
      change 0 < (N : ℂ).re
      simpa using (show 0 < N by linarith)
    rw [show (f^[s n]) (J n (N : ℂ)) = Λ n (N : ℂ) from hn.2.2.1 hRN]
    exact (depth_logChart_spec hpq.1 hz.2.2.1 hρ).1 hNmem
  refine hend.and ?_
  by_contra hn
  have hbad : ∀ᶠ n in l, ¬ ∀ j < s n, (f^[j]) (J n (N : ℂ)) ∉ D X n :=
    (Ultrafilter.eventually_not (f := U.1)).mpr hn
  have hbad' : ∀ᶠ n in l, ∃ j < s n, (f^[j]) (J n (N : ℂ)) ∈ D X n := by
    filter_upwards [hbad] with n hn'
    push Not at hn'
    exact hn'
  let i : ℕ → ℕ := fun n => if h : ∃ j < s n, (f^[j]) (J n (N : ℂ)) ∈ D X n
    then h.choose else 0
  have hi : ∀ᶠ n in l, i n < s n ∧ (f^[i n]) (J n (N : ℂ)) ∈ D X n := by
    filter_upwards [hbad'] with n hn'
    simpa only [i, dite_eq_left hn'] using hn'.choose_spec
  obtain ⟨v, v₀, j, Z, Z₀, O, B₀, hv, _, _, _, hcross, hB, hB₀, hBA, hC, hCS, _, _, hbound, hbound'⟩ :=
    crossing hd hΓ hE P Q hPQ p q a b W V Xminus X Xplus hXm hX hXp
      hreturn hsection N hN x s i J
      (fun R hR => (hJ R hR).mono fun n hn' => ⟨hn'.1, hn'.2.1, hn'.2.2.2⟩)
      (by
        filter_upwards [hfirst, hi] with n hn' hi'
        exact ⟨hn'.2.1, hi'.1, (hn'.2.2.2 _ hi'.1).1,
          (hn'.2.2.2 _ hi'.1).2, hi'.2⟩)
  let m := fun n => i n + (T n - annulusTime (p n) (q n) (j n))
  let B := fun n w => (f^[m n]) (J n w) / (r n : ℂ)
  let C := Q ∘ B₀
  have hm : ∀ᶠ n in l, m n ≤ s n + T n := hcross.mono fun _ hn' => hn'.2.2.2.1
  have hvS : (v₀ : ℂ) ∈ depthHalfPlane := by
    change 0 < (v₀ : ℂ).re
    simpa using (zero_lt_one.trans_le hv.1)
  obtain ⟨htrans, hdense, _⟩ := translations hd G hG S P Q β (Or.inr rfl)
    hPQ hinj hdis hcoord basis p q hp hq hp' hq' ha (neg_pos.mp hb) hirr
  let R := ball (v₀ : ℂ) (v₀ - 1 / 2)
  let ρ : ℝ := 1 / 4
  have hR := stretch_ball hv.1
  have hρ : 0 < ρ := by norm_num [ρ]
  have hK : closedBall (v₀ : ℂ) ρ ⊆ R := by
    apply closedBall_subset_ball
    dsimp [ρ]
    linarith [hv.1]
  have hKS : closedBall (v₀ : ℂ) ρ ⊆ depthHalfPlane :=
    hK.trans (subset_closure.trans hR.2.2.2)
  have hvK : (v₀ : ℂ) ∈ closedBall (v₀ : ℂ) ρ := mem_closedBall_self hρ.le
  have hvR := hK hvK
  have hBconv : TendstoUniformlyOn B B₀ l (closedBall (v₀ : ℂ) ρ) :=
    (hB (isCompact_closedBall _ _) hKS).2
  have hBhol : ∀ᶠ n in l, D12Complex.HolomorphicOn R (B n) := by
    filter_upwards [hJ R hR] with n hn'
    exact ⟨hR.1, fun w hw => ((hf.iterate (m n) _).comp w (hn'.2.1.1.2 w hw)).div_const _⟩
  have hRsub : R ⊆ depthHalfPlane := subset_closure.trans hR.2.2.2
  have hB₀R : UnivalentOn R B₀ := ⟨⟨hR.1, fun w hw => hB₀.1.2 w (hRsub hw)⟩,
    hB₀.2.mono hRsub⟩
  have hsmallDomain : D12Complex.IsDomain (ball (v₀ : ℂ) ρ) :=
    ⟨⟨_, mem_ball_self hρ⟩, isOpen_ball, (convex_ball _ _).isPreconnected⟩
  have himage : IsOpen (B₀ '' ball (v₀ : ℂ) ρ) :=
    D12Complex.UnivalentHolomorphicInverse.injective_holomorphic_image_open _ _
      hsmallDomain ⟨isOpen_ball, fun w hw => hB₀.1.2 w (hKS (ball_subset_closedBall hw))⟩
      (hB₀.2.mono (ball_subset_closedBall.trans hKS))
  have hvA : B₀ (v₀ : ℂ) ∈ A := hBA hvS
  have hCvS : C (v₀ : ℂ) ∈ depthHalfPlane := hCS hvS
  let translated : ℝ → ℂ := fun u => C (v₀ : ℂ) + (u : ℂ) * Complex.I
  have htranslated : Continuous translated := by dsimp [translated]; fun_prop
  have htranslatedS (u : ℝ) : translated u ∈ depthHalfPlane := by
    simpa [translated, CDepthDef.depthHalfPlane, Complex.add_re, Complex.mul_re] using hCvS
  have hPcont : ContinuousAt (P ∘ translated) 0 := by
    exact (hPQ.1.2 _ (htranslatedS 0)).continuousAt.comp htranslated.continuousAt
  have hP0 : (P ∘ translated) 0 = B₀ (v₀ : ℂ) := by
    simpa [translated, C] using hPQ.2.2.2.2.2 hvA
  have hPnear := hPcont (himage.mem_nhds (show (P ∘ translated) 0 ∈ B₀ '' ball (v₀ : ℂ) ρ by
    rw [hP0]
    exact ⟨_, mem_ball_self hρ, rfl⟩))
  obtain ⟨ε, hε, hεimage⟩ := Metric.mem_nhds_iff.mp hPnear
  let k := (κ⁻¹).toReal
  let ε' := min ε (ρ / (|k| + 1))
  have hε' : 0 < ε' := lt_min hε (div_pos hρ (by positivity))
  have hident (u t : ℕ) (hu : 0 < u) (ht : 0 < t)
      (hsmall : (u * a - t * b : ℝ) ∈ Ioo (-ε') ε') :
      C ((v₀ : ℂ) + Complex.I * ((u * a - t * b) * k : ℝ)) =
        C (v₀ : ℂ) + ((u * a - t * b : ℝ) : ℂ) * Complex.I := by
    let δ : ℝ := u * a - t * b
    let w := (v₀ : ℂ) + Complex.I * (δ * k : ℝ)
    have hδabs : |δ| < ε' := abs_lt.mpr hsmall
    have hwball : w ∈ ball (v₀ : ℂ) ρ := by
      have hδlt : |δ| < ρ / (|k| + 1) := hδabs.trans_le (min_le_right _ _)
      rw [lt_div_iff₀ (by positivity : 0 < |k| + 1)] at hδlt
      rw [mem_ball, dist_eq_norm, show w - (v₀ : ℂ) = Complex.I * (δ * k : ℝ) by
        dsimp [w]; ring, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_mul]
      nlinarith [abs_nonneg δ]
    have hwS := hKS (ball_subset_closedBall hwball)
    have hwR := hK (ball_subset_closedBall hwball)
    let τ := fun n => u * p n + t * q n
    obtain ⟨M, _, _, hM, hMcoord⟩ := htrans u t hu ht
    let F := LAut.toPlaneMap M
    have hFmem : F (B₀ (v₀ : ℂ)) ∈ A := by
      change B₀ (v₀ : ℂ) ∈ returnComponent param U r d mark at hvA
      simp [F, LAut.toPlaneMap, LAut.planeMap, hvA]
    have hFcoord : Q (F (B₀ (v₀ : ℂ))) = translated δ := by
      have hh := hMcoord (hCS hvS)
      simpa [translated, δ, a, b, C, F, hPQ.2.2.2.2.2 hvA] using hh
    have hwl : F (B₀ (v₀ : ℂ)) ∈ B₀ '' ball (v₀ : ℂ) ρ := by
      have hh : δ ∈ ball (0 : ℝ) ε := by
        rw [mem_ball, Real.dist_eq, sub_zero]
        exact hδabs.trans_le (min_le_left _ _)
      simpa [Function.comp_apply, ← hFcoord, hPQ.2.2.2.2.2 hFmem] using hεimage hh
    have hBn := hBconv.tendsto_at hvK
    obtain ⟨η, hη, hηA⟩ := Metric.isOpen_iff.mp hPQ.2.1.1 _ hvA
    let K' := closedBall (B₀ (v₀ : ℂ)) (η / 2)
    have hK'A : K' ⊆ A := (closedBall_subset_ball (half_lt_self hη)).trans hηA
    have hBnK' := hBn.eventually (closedBall_mem_nhds _ (half_pos hη))
    have hFc : ContinuousAt F (B₀ (v₀ : ℂ)) := by
      exact (M.property.1 _ hvA).differentiableAt (hPQ.2.1.1.mem_nhds hvA) |>.continuousAt
    have hFconv : Tendsto (fun n => rescaledIterate param r τ n (B n (v₀ : ℂ))) l
        (𝓝 (F (B₀ (v₀ : ℂ)))) :=
      compact_moving ((tendstoLocallyUniformlyOn_iff_forall_isCompact hPQ.2.1.1).mp hM
        K' hK'A (isCompact_closedBall _ _)) hBn hBnK' hFc
    have hpre := eventually_preimage hρ hK hB₀R hBhol hBconv hFconv hwl
    obtain ⟨L, hL, hLconv⟩ := eventual_log_iterates hfamily hH
      (hfirst.mono fun _ hn' => hn'.2.2.1) hδ (hfirst.mono fun _ hn' => hn'.1)
      hKpos hdepth hf hrot u t
    have hll : Tendsto (fun n => L n (v₀ : ℂ)) l (𝓝 w) :=
      (hLconv (isCompact_closedBall _ _) hKS).tendsto_at hvK
    have hLball := hll.eventually (isOpen_ball.mem_nhds hwball)
    have hEq : ∀ᶠ n in l,
        B n (L n (v₀ : ℂ)) = rescaledIterate param r τ n (B n (v₀ : ℂ)) := by
      filter_upwards [hpre, hLball, hJ R hR, hm, hL (isCompact_closedBall _ _) hKS] with
        n hpn hLn hJn hmn hl
      obtain ⟨y, hy, heB⟩ := hpn
      have hscale : (r n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hd.2.1.1 n).ne'
      have he := heB
      change (f^[m n]) (J n y) / (r n : ℂ) =
        (f^[τ n]) ((r n : ℂ) * ((f^[m n]) (J n (v₀ : ℂ)) / (r n : ℂ))) / (r n : ℂ) at he
      rw [mul_div_cancel₀ _ hscale] at he
      have he' := congrArg (fun z : ℂ => z * (r n : ℂ)) he
      simp only [div_mul_cancel₀ _ hscale] at he'
      have hyEq := advance_commutes hmn (hK (ball_subset_closedBall hy)) hvR
        (hK (ball_subset_closedBall hLn)) hJn.2.2.1 hJn.2.2.2.2
        he' (hl _ hvK).2.2
      exact hyEq ▸ heB
    have hleft := compact_moving hBconv hll (hLball.mono fun _ hn => ball_subset_closedBall hn)
      (hB₀.1.2 w hwS).continuousAt
    have heq := tendsto_nhds_unique (hleft.congr' hEq) hFconv
    exact (congrArg Q heq).trans hFcoord
  obtain ⟨hfinite, hderiv⟩ := derivative_from_translations hC.1 hvS hKpos hdense hε' (by
    rintro δ ⟨⟨u, t, hu, ht, rfl⟩, hsmall⟩
    exact hident u t hu ht hsmall)
  have hkLower : Xplus - X ≤ κ.toReal := by
    rw [← ENNReal.ofReal_toReal hfinite] at hκ
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hκ
  rw [hderiv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg] at hbound
  linarith

end YeChenExp

theorem _root_.«YeChenExp».«fixed_disk_same_entry» : _root_.«Specs».«YeChenExp».«LSameEntry».«fixed_disk_same_entry_type» :=
  @_root_.«YeChenExp».«fixed_disk_same_entry_conditional» (@_root_.«YeChenExp».«fixed_disk_crossing») (@_root_.«YeChenExp».«positive_translations»)
