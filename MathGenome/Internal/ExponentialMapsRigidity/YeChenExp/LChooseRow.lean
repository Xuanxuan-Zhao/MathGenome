import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LChooseRow
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.L235
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CPuzzle
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LEntrySupport
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LRowData
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Orbit
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Ultra

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.L234
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.L235
noncomputable section

open Filter Function MeasureTheory Metric Set Specs.YeChenExp
open scoped ENNReal Topology

namespace YeChenExp

open LEntries Limits LMarkedBranches

/-- A continuous right inverse of a map close to translation stays on the
bounded branch determined by its value at one mark. -/
private theorem inverse_close_to_translation
    {A G : ℂ → ℂ} {D : Set ℂ} {v a : ℂ} {H R ε : ℝ}
    (hD : IsPreconnected D) (ha : a ∈ D)
    (hdom : ∀ z ∈ D, ‖z‖ ≤ H) (hcont : ContinuousOn G D)
    (hinv : EqOn (A ∘ G) id D) (hmark : ‖G a‖ ≤ R)
    (hmargin : H + ‖v‖ + ε < R)
    (hforward : ∀ u, ‖u‖ ≤ R → ‖A u - (u - v)‖ ≤ ε) :
    ∀ z ∈ D, ‖G z - (z + v)‖ ≤ ε := by
  have hinside (z : ℂ) (hz : z ∈ D) (hb : ‖G z‖ ≤ R) :
      ‖G z - (z + v)‖ ≤ ε := by
    have hf := hforward (G z) hb
    have he : A (G z) = z := hinv hz
    rw [he] at hf
    rwa [← norm_neg, show -(G z - (z + v)) = z - (G z - v) by ring]
  have hstrict (z : ℂ) (hz : z ∈ D) (hb : ‖G z‖ ≤ R) : ‖G z‖ < R := by
    have hsum := norm_add_le (G z - (z + v)) (z + v)
    rw [sub_add_cancel] at hsum
    linarith [hinside z hz hb, norm_add_le z v, hdom z hz]
  intro z hz
  apply hinside z hz
  by_contra! hout
  have hiv := hD.intermediate_value ha hz hcont.norm
  obtain ⟨u, hu, he⟩ := hiv (show R ∈ Icc ‖G a‖ ‖G z‖ from ⟨hmark, hout.le⟩)
  exact (hstrict u hu he.le).ne he

private theorem lagPoint_from_later {c x : ℂ} {Q T j : ℕ}
    (hj : j ≤ T) (hT : T ≤ Q) :
    LRecordChart.recordPastPoint c T (CPuzzleDef.lagPoint c x Q T) j = CPuzzleDef.lagPoint c x Q j := by
  change (Specs.YeChenExp.Exp.f c)^[T - j] ((Specs.YeChenExp.Exp.f c)^[Q - T] x) =
    (Specs.YeChenExp.Exp.f c)^[Q - j] x
  rw [← iterate_add_apply, show T - j + (Q - T) = Q - j by omega]

private theorem uniform_chart_estimate {ι : Type} {l : Filter ι} {M : ι → ℂ → ℂ}
    {L : ℂ → ℂ} (hM : TendstoLocallyUniformlyOn M L l univ) (R : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ Z : ℂ, ‖Z‖ ≤ R → ‖M i Z - L Z‖ ≤ ε := by
  have hu := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
    (isCompact_closedBall (0 : ℂ) R)).mp (hM.mono (subset_univ _))
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu ε hε] with i hi Z hZ
  rw [← dist_eq_norm, dist_comm]
  exact (hi Z (by simpa using hZ)).le

private theorem chart_norm {r s : ℝ} {w ξ : ℂ} (hr : 0 < r) (hs : 0 < s)
    (hξ : ‖ξ‖ = 1) (Z : ℂ) :
    ‖recordChart r s w ξ Z / (r : ℂ) - w‖ = s * ‖Z‖ := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  change ‖(r : ℂ) * (w + (s : ℂ) * ξ * Z) / (r : ℂ) - w‖ = _
  rw [mul_div_cancel_left₀ _ hr', add_sub_cancel_left, norm_mul, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg hs.le, hξ, mul_one]

private theorem local_relative_branch {c y : ℂ} {i : ℕ} {U : Set ℂ}
    (hc : c ≠ 0) (hU : IsOpen U) (hy : y ∈ U)
    (hmark : (Specs.YeChenExp.Exp.f c)^[i] y ≠ 0) :
    ∃ ρ > 0, ∃ g : ℂ → ℂ,
      g 0 = y ∧ Base.UnivalentOn (Base.disk 0 ρ) g ∧ MapsTo g (Base.disk 0 ρ) U ∧
      EqOn ((Specs.YeChenExp.Exp.f c)^[i] ∘ g)
        (CWidthDef.relativeTerminal ((Specs.YeChenExp.Exp.f c)^[i] y)) (Base.disk 0 ρ) := by
  let f := (Specs.YeChenExp.Exp.f c)^[i]
  have hfd : Differentiable ℂ (Specs.YeChenExp.Exp.f c) := by
    unfold Specs.YeChenExp.Exp.f
    fun_prop
  have hAnalytic (z : ℂ) : AnalyticAt ℂ f z := (hfd.iterate i).analyticAt z
  have hderiv : deriv f y ≠ 0 := (iterate_conformal hc i).2 y (mem_univ _)
  let hf := (hAnalytic y).hasStrictDerivAt
  let I := hf.localInverse f _ y hderiv
  let τ := CWidthDef.relativeTerminal (f y)
  have hI0 : I (f y) = y :=
    (hf.eventually_left_inverse hderiv).self_of_nhds
  have hI : AnalyticAt ℂ I (f y) := (hAnalytic y).analyticAt_localInverse hderiv
  have hτ : Continuous τ := by unfold τ CWidthDef.relativeTerminal; fun_prop
  have hτ0 : τ 0 = f y := by simp [τ, CWidthDef.relativeTerminal]
  have hτlim : Tendsto τ (𝓝 0) (𝓝 (f y)) := hτ0 ▸ hτ.continuousAt.tendsto
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.mp
    (hτlim.eventually (hI.eventually_analyticAt.and
      ((hf.eventually_right_inverse hderiv).and
        (hI.continuousAt (hI0 ▸ hU.mem_nhds hy)))))
  refine ⟨ρ, hρ, I ∘ τ, ?_, ⟨⟨isOpen_ball, ?_⟩, ?_⟩, ?_, ?_⟩
  · show I (τ 0) = y
    rw [hτ0, hI0]
  · intro z hz
    exact (hball hz).1.differentiableAt.comp z (by unfold τ CWidthDef.relativeTerminal; fun_prop)
  · intro u hu v hv huv
    have h := congrArg f huv
    have hu' := (hball hu).2.1
    have hv' := (hball hv).2.1
    change f (I (τ u)) = f (I (τ v)) at h
    rw [hu', hv'] at h
    change f y * (1 + u) = f y * (1 + v) at h
    exact add_left_cancel (mul_left_cancel₀ hmark h)
  · exact fun z hz => (hball hz).2.2
  · exact fun z hz => (hball hz).2.1

private theorem extend_marked_branch {c x : ℂ} {Γ : Set ℂ} {m q T : ℕ}
    {r R : ℝ} {B : Set ℂ} {γ : ℂ → ℂ}
    (hΓ : CPuzzleDef.PuzzleBoundary c Γ)
    (ha : CPuzzleDef.PuzzleAdmissible c Γ x q m) (hr : 0 < r)
    (hT : 0 < T) (hTq : T ≤ q) (hR : 0 < R)
    (hu : Base.UnivalentOn B γ)
    (hm : γ (rescaledLagPoint c x r q 0) = rescaledLagPoint c x r q T)
    (hmap : MapsTo (fun z => (r : ℂ) * γ z) B (CPuzzleDef.lagPiece c Γ x q m T))
    (hi : EqOn (Specs.YeChenExp.Scales.rescaledIterate c (fun _ => r) (fun _ => T) 0 ∘ γ) id B)
    (hsub : Base.disk (rescaledLagPoint c x r q 0) R ⊆ B) :
    ∃ ρ g, IsRelativeBranchHistory c Γ x q m ρ g ∧
      R = ‖rescaledLagPoint c x r q 0‖ * ρ T ∧
      EqOn (rescaledHistoryBranch r (rescaledLagPoint c x r q 0) g T) γ
        (Base.disk (rescaledLagPoint c x r q 0) R) := by
  classical
  let y := CPuzzleDef.lagPoint c x q
  let a := rescaledLagPoint c x r q 0
  let f := Specs.YeChenExp.Exp.f c
  let τ := CWidthDef.relativeTerminal (y 0)
  have hc := hΓ.1
  have hq : 0 < q := hT.trans_le hTq
  have hy : y 0 ≠ 0 := by
    change f^[q - 0] x ≠ 0
    rw [Nat.sub_zero]
    exact iterate_ne_zero hc hq x
  have hri : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hya : (r : ℂ) * a = y 0 := mul_div_cancel₀ _ hri
  have ha0 : a ≠ 0 := div_ne_zero hy hri
  have hna : 0 < ‖a‖ := norm_pos_iff.mpr ha0
  have hY (j : ℕ) (hj : j ≤ q) : f^[j] (y j) = y 0 := by
    change f^[j] (f^[q - j] x) = f^[q - 0] x
    rw [← iterate_add_apply, Nat.add_sub_of_le hj, Nat.sub_zero]
  have hlocal (j : ℕ) : ∃ (ρ : ℝ) (g : ℂ → ℂ), (1 ≤ j → j ≤ q →
      0 < ρ ∧ g 0 = y j ∧ Base.UnivalentOn (Base.disk 0 ρ) g ∧
      MapsTo g (Base.disk 0 ρ) (CPuzzleDef.lagPiece c Γ x q m j) ∧
      EqOn (f^[j] ∘ g) τ (Base.disk 0 ρ)) := by
    by_cases hj : 1 ≤ j ∧ j ≤ q
    · have hdef := ha j hj.2
      obtain ⟨hdom, _, _⟩ := puzzlePiece_domain hΓ hdef
      have hyj : y j ∈ CPuzzleDef.lagPiece c Γ x q m j := mem_connectedComponentIn hdef
      obtain ⟨ρ, hρ, g, hg0, hgu, hgm, hgi⟩ :=
        local_relative_branch hc hdom.2.1 hyj (by rwa [hY j hj.2])
      rw [hY j hj.2] at hgi
      exact ⟨ρ, g, fun _ _ => ⟨hρ, hg0, hgu, hgm, hgi⟩⟩
    · exact ⟨0, τ, fun h₁ h₂ => (hj ⟨h₁, h₂⟩).elim⟩
  choose ρ g hg using hlocal
  let ρ' := Function.update ρ T (R / ‖a‖)
  let X : ℂ → ℂ := fun u => a * (1 + u)
  let G : ℂ → ℂ := fun u => (r : ℂ) * γ (X u)
  let g' := Function.update (Function.update g 0 τ) T G
  have hR' : ‖a‖ * (R / ‖a‖) = R := mul_div_cancel₀ _ hna.ne'
  have hX (u : ℂ) : ‖X u - a‖ = ‖a‖ * ‖u‖ := by
    change ‖a * (1 + u) - a‖ = _
    rw [show a * (1 + u) - a = a * u by ring, norm_mul]
  have hXB : MapsTo X (Base.disk 0 (R / ‖a‖)) B := by
    intro u hu
    apply hsub
    change dist (X u) a < R
    rw [dist_eq_norm, hX, ← hR']
    apply mul_lt_mul_of_pos_left _ hna
    simpa [Base.disk] using hu
  refine ⟨ρ', g', ⟨ha, hy, by simp [g', Function.update_of_ne hT.ne, τ, y], ?_⟩, ?_, ?_⟩
  · intro j hj hjq
    by_cases hjT : j = T
    · subst j
      simp only [ρ', g', Function.update_self]
      refine ⟨div_pos hR hna, ?_, ⟨⟨isOpen_ball, ?_⟩, ?_⟩, ?_, ?_⟩
      · change (r : ℂ) * γ (a * (1 + 0)) = y T
        rw [add_zero, mul_one, hm]
        exact mul_div_cancel₀ _ hri
      · intro z hz
        exact ((hu.1.2 _ (hXB hz)).comp z (by unfold X; fun_prop)).const_mul _
      · intro u hu' v hv' he
        have he' := hu.2 (hXB hu') (hXB hv') (mul_left_cancel₀ hri he)
        exact add_left_cancel (mul_left_cancel₀ ha0 he')
      · exact fun z hz => hmap (hXB hz)
      · intro z hz
        have hc : f^[T] ((r : ℂ) * γ (X z)) / (r : ℂ) = X z := hi (hXB hz)
        change f^[T] ((r : ℂ) * γ (X z)) = y 0 * (1 + z)
        rw [div_eq_iff hri] at hc
        rw [hc, ← hya]
        unfold X
        ring
    · simpa [ρ', g', Function.update_of_ne hjT, Function.update_of_ne (by omega : j ≠ 0)]
        using hg j hj hjq
  · simpa [ρ'] using hR'.symm
  · intro z hz
    change (if T = 0 then z else g' T (z / a - 1) / (r : ℂ)) = γ z
    rw [ite_eq_right hT.ne', show g' T = G by simp [g']]
    change (r : ℂ) * γ (X (z / a - 1)) / (r : ℂ) = γ z
    rw [mul_div_cancel_left₀ _ hri]
    congr 1
    change a * (1 + (z / a - 1)) = z
    rw [show (1 : ℂ) + (z / a - 1) = z / a by ring, mul_div_cancel₀ _ ha0]

private theorem marked_inverse_chart_estimate {c : ℂ} {r s H ε : ℝ} {w ξ a y v : ℂ}
    {T : ℕ} {γ : ℂ → ℂ}
    (hr : 0 < r) (hs : 0 < s) (hξ : ‖ξ‖ = 1) (hH : 1 ≤ H)
    (ha : ‖a - w‖ < s) (hv : ‖v‖ ≤ 1) (hε : ε ≤ 1)
    (hu : Base.UnivalentOn (Base.disk w ((H + 1) * s)) γ)
    (hm : (r : ℂ) * γ a = y)
    (hi : EqOn (Specs.YeChenExp.Scales.rescaledIterate c (fun _ => r) (fun _ => T) 0 ∘ γ)
      id (Base.disk w ((H + 1) * s)))
    (hy : ‖recordChartInv r s w ξ y - v‖ ≤ ε)
    (hf : ∀ Z : ℂ, ‖Z‖ ≤ H + 4 → ‖recordChartIterate c r s w ξ T Z - (Z - v)‖ ≤ ε) :
    ∀ Z : ℂ, ‖Z‖ ≤ H →
      ‖recordChartInv r s w ξ ((r : ℂ) * γ (recordChart r s w ξ Z / (r : ℂ))) -
        (Z + v)‖ ≤ ε := by
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hξ' : ξ ≠ 0 := by intro h; simp [h] at hξ
  let C := recordChart r s w ξ
  let Cinv := recordChartInv r s w ξ
  have hl : LeftInverse Cinv C := recordChart_leftInverse r s w ξ hr.ne' hs.ne' hξ'
  have hright : RightInverse Cinv C := recordChart_rightInverse r s w ξ hr.ne' hs.ne' hξ'
  let z₀ := Cinv ((r : ℂ) * a)
  have hz₀ : C z₀ / (r : ℂ) = a := by
    change C (Cinv ((r : ℂ) * a)) / (r : ℂ) = a
    rw [hright, mul_div_cancel_left₀ _ hr']
  have hzn := chart_norm (w := w) hr hs hξ z₀
  change ‖C z₀ / (r : ℂ) - w‖ = _ at hzn
  rw [hz₀] at hzn
  have hz₀ball : z₀ ∈ closedBall (0 : ℂ) H := by
    have hz : ‖z₀‖ < 1 := by
      apply lt_of_not_ge
      intro hn
      exact (not_lt_of_ge (le_mul_of_one_le_right hs.le hn)) (hzn ▸ ha)
    simpa using hz.le.trans hH
  let X : ℂ → ℂ := fun Z => C Z / (r : ℂ)
  let G : ℂ → ℂ := fun Z => Cinv ((r : ℂ) * γ (X Z))
  have hX : MapsTo X (closedBall 0 H) (Base.disk w ((H + 1) * s)) := by
    intro Z hZ
    have hb : ‖Z‖ ≤ H := by simpa using hZ
    change dist (C Z / (r : ℂ)) w < _
    rw [dist_eq_norm, chart_norm hr hs hξ]
    exact (mul_lt_mul_of_pos_left (show ‖Z‖ < H + 1 by linarith) hs).trans_eq (mul_comm _ _)
  have hcontX : Continuous X := by unfold X C recordChart LRecordChart.recordChart; fun_prop
  have hcontInv : Continuous Cinv := by unfold Cinv recordChartInv LRecordChart.recordChartInv; fun_prop
  have hcontγ : ContinuousOn γ (Base.disk w ((H + 1) * s)) :=
    fun z hz => (hu.1.2 z hz).continuousAt.continuousWithinAt
  have hcontG : ContinuousOn G (closedBall 0 H) :=
    hcontInv.comp_continuousOn ((continuousOn_const.mul (hcontγ.comp hcontX.continuousOn hX)))
  have hIG : EqOn (recordChartIterate c r s w ξ T ∘ G) id (closedBall 0 H) := by
    intro Z hZ
    have hh : (Specs.YeChenExp.Exp.f c)^[T] ((r : ℂ) * γ (X Z)) / (r : ℂ) = X Z :=
      hi (hX hZ)
    have hh' := (div_eq_div_iff hr' hr').mp (hh.trans (show X Z = C Z / (r : ℂ) from rfl))
    have he := mul_right_cancel₀ hr' hh'
    change Cinv ((Specs.YeChenExp.Exp.f c)^[T] (C (Cinv ((r : ℂ) * γ (X Z))))) = Z
    rw [hright, he, hl]
  have hmG : ‖G z₀‖ ≤ H + 4 := by
    change ‖Cinv ((r : ℂ) * γ (C z₀ / (r : ℂ)))‖ ≤ _
    rw [hz₀, hm]
    have ht := norm_add_le (Cinv y - v) v
    rw [sub_add_cancel] at ht
    linarith
  have hres := inverse_close_to_translation (convex_closedBall (0 : ℂ) H).isPreconnected
    hz₀ball (fun Z hz => by simpa using hz) hcontG hIG hmG (by linarith) hf
  exact fun Z hZ => hres Z (by simpa using hZ)

private theorem return_time_tendsto {c w ξ : ℂ} {U : FreeUltrafilter}
    {r : ℕ → ℝ} {s ε : ℝ} {T : ℕ → ℕ} {v : ℂ}
    (hc : c ≠ 0) (hr : Specs.YeChenExp.Scales.IsScale U r) (hs : 0 < s)
    (hξ : ξ ≠ 0) (hT : ∀ᶠ n in freeFilter U, 0 < T n)
    (hM : ∀ᶠ n in freeFilter U,
      ‖recordChartIterate c (r n) s w ξ (T n) 0 - (0 - v)‖ ≤ ε) :
    Tendsto T (freeFilter U) atTop := by
  let l := freeFilter U
  let Y n := (Specs.YeChenExp.Exp.f c)^[T n] ((r n : ℂ) * w)
  let K := ‖w‖ + s * ‖ξ‖ * (ε + ‖v‖)
  have hyBound : ∀ᶠ n in l, ‖Y n‖ ≤ r n * K := by
    filter_upwards [hM] with n hn
    let Z := recordChartIterate c (r n) s w ξ (T n) 0
    have hZ : ‖Z‖ ≤ ε + ‖v‖ := by
      have hb := norm_add_le (Z - (0 - v)) (0 - v)
      rw [sub_add_cancel] at hb
      simpa using hb.trans (add_le_add hn (le_refl ‖(0 : ℂ) - v‖))
    have hy : Y n = recordChart (r n) s w ξ Z := by
      change Y n = recordChart (r n) s w ξ
        (recordChartInv (r n) s w ξ
          ((Specs.YeChenExp.Exp.f c)^[T n] (recordChart (r n) s w ξ 0)))
      rw [recordChart_rightInverse _ _ _ _ (hr.1 n).ne' hs.ne' hξ]
      simp [Y, recordChart, LRecordChart.recordChart]
    rw [hy]
    change ‖(r n : ℂ) * (w + (s : ℂ) * ξ * Z)‖ ≤ _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr.1 n).le]
    apply mul_le_mul_of_nonneg_left _ (hr.1 n).le
    change ‖w + (s : ℂ) * ξ * Z‖ ≤ ‖w‖ + s * ‖ξ‖ * (ε + ‖v‖)
    refine (norm_add_le _ _).trans (add_le_add (le_refl _) ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le]
    exact mul_le_mul_of_nonneg_left hZ (mul_nonneg hs.le (norm_nonneg _))
  have hY : Tendsto Y l (𝓝 0) := by
    apply squeeze_zero_norm' hyBound
    simpa using hr.2.mul_const K
  have hnEq (k : ℕ) : ∀ᶠ n in l, T n ≠ k := by
    by_cases hk : k = 0
    · simpa [hk] using hT.mono (fun _ h => h.ne')
    by_contra h
    have hEq : ∀ᶠ n in l, T n = k := by
      apply Ultrafilter.frequently_iff_eventually.mp
      change ¬ (∀ᶠ n in (U.1 : Filter ℕ), T n ≠ k) at h
      exact h
    have : NeBot l := U.1.neBot
    have horbit : Tendsto (fun n => (Specs.YeChenExp.Exp.f c)^[k] ((r n : ℂ) * w)) l
        (𝓝 ((Specs.YeChenExp.Exp.f c)^[k] 0)) := by
      have hrc : Tendsto (fun n => (r n : ℂ)) l (𝓝 0) := by
        simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp hr.2
      have hrcw : Tendsto (fun n => (r n : ℂ) * w) l (𝓝 0) := by
        simpa using hrc.mul_const w
      have hcont : Continuous ((Specs.YeChenExp.Exp.f c)^[k]) :=
        (continuous_const.mul Complex.continuous_exp : Continuous (Specs.YeChenExp.Exp.f c)).iterate k
      exact hcont.continuousAt.tendsto.comp hrcw
    have he : Y =ᶠ[l] (fun n => (Specs.YeChenExp.Exp.f c)^[k] ((r n : ℂ) * w)) :=
      hEq.mono fun n hn => by simp [Y, hn]
    exact iterate_ne_zero hc (Nat.pos_of_ne_zero hk) 0
      (tendsto_nhds_unique horbit (hY.congr' he))
  refine tendsto_atTop.2 fun N => ?_
  filter_upwards [(eventually_all_finset (Finset.range N)).2 (fun k _ => hnEq k)] with n hn
  exact Nat.le_of_not_gt (fun he => hn (T n) (Finset.mem_range.mpr he) rfl)

set_option maxHeartbeats 1200000 in
theorem chooseRecordRow_conditional
    (records : L234.consecutiveRecordTranslations_type)
    (common : L235.commonInverseBranch_type) :
    LChooseRow.chooseRecordRow_type := by
  intro c Γ E μ U r α ν hreg hΓ hr hE hα hν m h hh w hw
  classical
  let l := freeFilter U
  let H : ℝ := h
  let ε : ℝ := 1 / H
  have hH : 1 ≤ H := by
    change (1 : ℝ) ≤ (h : ℝ)
    exact_mod_cast hh
  have hHpos : 0 < H := by linarith
  have hε : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := (div_le_iff₀ hHpos).mpr (by linarith)
  have hc : c ≠ 0 := hreg.1.1
  have hαpos : 0 < α := zero_lt_one.trans hα.1.1
  have hwNorm : ‖w‖ = α := (entrySupportCircle hc hE hr hα hν).2.2.2 hw
  obtain ⟨x, hx, ha⟩ := (entrySupportApproximation hE.2.1 hν w hw).2
  have hmarked : IsMarkedEntrySequence c U r α E ν w x := ⟨hw, hx, ha⟩
  obtain ⟨V⟩ := freeUltrafilter_nonempty
  let F := jointFilter (freeFilter V) l
  have : NeBot (freeFilter V) := V.1.neBot
  let Q n := orbitFirstEntryTime c r α n (x n)
  let a n := rescaledFirstEntry c r α n (x n)
  let y n j := CPuzzleDef.lagPoint c (x n) (Q n) j
  let Y n j := rescaledLagPoint c (x n) (r n) (Q n) j
  have hYa (n : ℕ) :
      LMarkedBranches.rescaledLagPoint c (x n) (r n) (LEntries.orbitFirstEntryTime c r α n (x n)) 0 =
        a n := rescaledLagPoint_firstEntry c r α n (x n)
  obtain ⟨p, T, s, ξ, β, htimes, hs, hsz, ⟨hbz, hez, hsez⟩, hξ, hβ,
    ⟨hMp, hMT, hyT⟩, hdist, hmod⟩ := records hreg hΓ hr hE hα hν m hmarked V
  let e (k : ℕ × ℕ) := CWidthDef.relativeWidth c Γ (x k.2) (Q k.2) m (T k)
  let v : ℂ := Complex.I * (β : ℂ)
  have hv : ‖v‖ ≤ 1 := by
    simpa [v, norm_mul, Complex.norm_real, Real.norm_of_nonneg hβ.1] using hβ.2
  have hξNorm : ‖ξ‖ = 1 := by
    rcases hξ with hξ | hξ <;>
      rw [hξ] <;>
      simp [Complex.norm_real, Real.norm_of_nonneg hαpos.le, hwNorm, hαpos.ne']
  have hξ0 : ξ ≠ 0 := by intro h; simp [h] at hξNorm
  have hTrows (j : ℕ) : (fun n => T (j, n)) ∈ Specs.YeChenExp.Scales.effectiveTimes c U r ∧
      ∀ᶠ n in l, 1 ≤ T (j, n) ∧ T (j, n) ≤ Q n :=
    ⟨(htimes j).2.1, (htimes j).2.2.mono (fun _ h => ⟨by omega, h.2.2.1⟩)⟩
  obtain ⟨η, γ, hη, hγ, _, hcompeting⟩ :=
    common (V := V) hreg hΓ hr hE hα hν m hmarked T s hTrows
      (fun j => (hs j).1) hsz hez hsez
  have hratio : ∀ᶠ k in F, s k.1 / e k < η / (H + 3) :=
    hsez.eventually_lt_const (by positivity)
  have bsmall : ∀ᶠ k in F, (Specs.YeChenExp.Exp.b c (T k)).toReal / r k.2 < ε :=
    hbz.eventually_lt_const hε
  have hforwardP : ∀ᶠ k in F, ∀ Z : ℂ, ‖Z‖ ≤ H →
      ‖recordChartIterate c (r k.2) (s k.1) w ξ (p k) Z - (Z + Complex.I)‖ ≤ ε :=
    uniform_chart_estimate hMp H hε
  have hforwardT : ∀ᶠ k in F, ∀ Z : ℂ, ‖Z‖ ≤ H + 4 →
      ‖recordChartIterate c (r k.2) (s k.1) w ξ (T k) Z - (Z - v)‖ ≤ ε :=
    uniform_chart_estimate hMT (H + 4) hε
  have hmarkerr : ∀ᶠ k in F, ‖recordChartInv (r k.2) (s k.1) w ξ (y k.2 (T k)) - v‖ ≤ ε :=
    ((Metric.tendsto_nhds.mp hyT) ε hε).mono fun k hk => by
      rw [dist_eq_norm] at hk
      exact hk.le
  have hsmallS : ∀ᶠ j in freeFilter V, H * s j < ε := by
    have hsV : Tendsto s (freeFilter V) (𝓝 0) := hsz.mono_left V.2
    have hh : Tendsto (fun j => H * s j) (freeFilter V) (𝓝 (H * 0)) := hsV.const_mul H
    rw [mul_zero] at hh
    exact hh.eventually_lt_const hε
  -- Choose the outer index after all the fixed-radius tests have been imposed.
  have hrows := (eventually_curry_iff.mp
    (hratio.and (bsmall.and (hforwardP.and (hforwardT.and (hmarkerr.and
    ((hdist ε hε).and ((hmod ε hε).and (hγ.and (hcompeting H (α / 2) (by positivity)))))))))))
  obtain ⟨j, hsj, hj⟩ := (hsmallS.and hrows).exists
  have hjpos := (hs j).1
  have hclose : ∀ᶠ n in l, ‖a n - w‖ < s j := by
    simpa [dist_eq_norm] using (Metric.tendsto_nhds.mp ha (s j) hjpos)
  have hreturn : Tendsto (fun n => T (j, n)) l atTop :=
    return_time_tendsto hc hr hjpos hξ0 ((hTrows j).2.mono (fun _ ht => ht.1))
      (hj.mono fun _ hn => hn.2.2.2.1 0 (by simp; linarith))
  let R := (H + 2) * s j
  have hR : 0 < R := by dsimp [R]; positivity
  let P (n : ℕ) (ρ : ℕ → ℝ) (g : ℕ → ℂ → ℂ) :=
    IsRelativeBranchHistory c Γ (x n) (Q n) m ρ g ∧ R = ‖a n‖ * ρ (T (j, n)) ∧
    EqOn (rescaledHistoryBranch (r n) (a n) g (T (j, n))) (γ (j, n)) (Base.disk (a n) R)
  have hcommonOn : ∀ᶠ n in l, Base.disk (a n) R ⊆ Base.disk w (η * e (j, n)) := by
    filter_upwards [hj, hclose] with n hn hac
    obtain ⟨hse, _, _, _, _, _, _, hgn, _⟩ := hn
    have haCommon := hgn.1
    rw [hYa] at haCommon
    have hep : 0 < e (j, n) :=
      (mul_pos_iff_of_pos_left hη).mp ((dist_nonneg (x := a n) (y := w)).trans_lt haCommon)
    have hscale : (H + 3) * s j < η * e (j, n) := by
      have hb' := (lt_div_iff₀ (show 0 < H + 3 by linarith)).mp hse
      exact (div_lt_iff₀ hep).mp (show (H + 3) * s j / e (j, n) < η by
        rw [mul_div_assoc, mul_comm]
        exact hb')
    intro z hz
    change dist z (a n) < R at hz
    change dist z w < _
    calc
      dist z w ≤ dist z (a n) + dist (a n) w := dist_triangle _ _ _
      _ < (H + 3) * s j := by rw [dist_eq_norm (a n) w]; dsimp [R] at hz; linarith
      _ ≤ η * e (j, n) := hscale.le
  have hlocal : ∀ᶠ n in l, ∃ ρ g, P n ρ g := by
    filter_upwards [(hTrows j).2, hj, hcommonOn] with n htime hn hsub
    obtain ⟨_, _, _, _, _, _, _, hgn, _⟩ := hn
    obtain ⟨_, hu, hm, hmap, hinv⟩ := hgn
    have hadm : CPuzzleDef.PuzzleAdmissible c Γ (x n) (Q n) m := by
      apply (puzzleAdmissible_iff c Γ (x n) (Q n) m).2
      change (Specs.YeChenExp.Exp.f c)^[m] ((Specs.YeChenExp.Exp.f c)^[Q n - 0] (x n)) ∉ Γ
      rw [← iterate_add_apply, Nat.sub_zero]
      exact (hE.2.2.2.2.1 (x n) (hx n)).2.2.1 (m + Q n)
    have hsub' : Base.disk (Y n 0) R ⊆ Base.disk w (η * e (j, n)) := by
      rw [show Y n 0 = a n from hYa n]
      exact hsub
    obtain ⟨ρ, g, hg, hrad, heq⟩ := extend_marked_branch hΓ hadm (hr.1 n) htime.1 htime.2 hR
      hu hm hmap hinv hsub'
    rw [show rescaledLagPoint c (x n) (r n) (Q n) 0 = a n from hYa n] at hrad heq
    exact ⟨ρ, g, hg, hrad, heq⟩
  have hchoice (n : ℕ) : ∃ ρ g, (∃ ρ g, P n ρ g) → P n ρ g := by
    by_cases h : ∃ ρ g, P n ρ g
    · obtain ⟨ρ, g, hg⟩ := h
      exact ⟨ρ, g, fun _ => hg⟩
    · exact ⟨fun _ => 0, fun _ => id, fun hh => (h hh).elim⟩
  choose ρ g hρg using hchoice
  have hhistory : ∀ᶠ n in l, P n (ρ n) (g n) := hlocal.mono hρg
  refine ⟨x, s j, ξ, β, (fun n => p (j, n)), (fun n => T (j, n)), ρ, g, ?_, hreturn⟩
  refine ⟨hh, hr, hmarked, hαpos, hwNorm, hjpos, hξ, hβ, hsj, (hTrows j).1, ?_⟩
  filter_upwards [(htimes j).2.2, hj, hclose, hhistory, hcommonOn] with n htime htests hac hhist hsub
  obtain ⟨hp, hpT, hTQ, _, _⟩ := htime
  have hTp : 0 < T (j, n) := by omega
  obtain ⟨_, hb, hfp, hft, hy, hdistn, hmodn, hgn, hcomp⟩ := htests
  have hrn := hr.1 n
  have hrC : (r n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrn.ne'
  have hben : Specs.YeChenExp.Exp.b c (T (j, n)) / ENNReal.ofReal (r n) < ENNReal.ofReal ε := by
    have hfinite : Specs.YeChenExp.Exp.b c (T (j, n)) ≠ ⊤ := (b_finite c hTp).ne
    rw [← ENNReal.ofReal_toReal hfinite, ← ENNReal.ofReal_div_of_pos hrn]
    exact (ENNReal.ofReal_lt_ofReal_iff hε).mpr hb
  refine ⟨hp, hpT, hTQ, hben, hhist.1, hy, ?_, ?_⟩
  · constructor
    · intro i hi hiT
      rw [lagPoint_from_later hiT.le hTQ]
      change s j - ε * s j ≤ ‖Y n i - w‖
      rw [show s j - ε * s j = (1 - ε) * s j by ring]
      exact (hdistn i hi hiT).2
    · intro i hi
      rw [lagPoint_from_later hi hTQ]
      obtain ⟨hprev, hnext⟩ := hmodn i hi
      change α - ε * s j ≤ ‖y n i / (r n : ℂ)‖ at hprev
      rw [Complex.norm_div, Complex.norm_real, Real.norm_of_nonneg hrn.le] at hprev
      exact ⟨hprev, hnext⟩
  · let D := Base.disk w ((H + 1) * s j)
    let γ₀ := rescaledHistoryBranch (r n) (a n) (g n) (T (j, n))
    obtain ⟨_, huCommon, hmCommon, _, hiCommon⟩ := hgn
    rw [hYa] at hmCommon
    have hsub₀ : D ⊆ Base.disk (a n) R := by
      intro z hz
      change dist z w < (H + 1) * s j at hz
      change dist z (a n) < R
      have hwA : dist w (a n) < s j := by rw [dist_comm, dist_eq_norm]; exact hac
      exact (dist_triangle _ w _).trans_lt (by dsimp [R]; linarith)
    have hsubCommon := hsub₀.trans hsub
    have huD : Base.UnivalentOn D (γ (j, n)) :=
      ⟨⟨isOpen_ball, fun z hz => huCommon.1.2 z (hsubCommon hz)⟩, huCommon.2.mono hsubCommon⟩
    have hgmark : (r n : ℂ) * γ (j, n) (a n) = y n (T (j, n)) := by
      rw [hmCommon]
      change (r n : ℂ) * (y n (T (j, n)) / (r n : ℂ)) = _
      exact mul_div_cancel₀ _ hrC
    have hinverse := marked_inverse_chart_estimate hrn hjpos hξNorm hH hac hv hε1
      huD hgmark (hiCommon.mono hsubCommon) hy hft
    intro Z hZ
    let z := recordChart (r n) (s j) w ξ Z / (r n : ℂ)
    have hzNorm : ‖z - w‖ ≤ H * s j := by
      rw [chart_norm hrn hjpos hξNorm, mul_comm H]
      exact mul_le_mul_of_nonneg_left hZ hjpos.le
    have hzD : z ∈ D := by
      change dist z w < _
      rw [dist_eq_norm]
      exact hzNorm.trans_lt (by linarith)
    have hzR := hsub₀ hzD
    have heq : γ₀ z = γ (j, n) z := hhist.2.2 hzR
    have hzρ : z ∈ Base.disk (a n) (‖a n‖ * ρ n (T (j, n))) :=
      hhist.2.1 ▸ hzR
    refine ⟨hfp Z hZ, hft Z (by linarith), hzρ, ?_, ?_⟩
    · change ‖recordChartInv (r n) (s j) w ξ ((r n : ℂ) * γ₀ z) - (Z + v)‖ ≤ ε
      rw [heq]
      exact hinverse Z hZ
    · intro x' Q' hx' horbit hend
      have hend' : LMarkedBranches.rescaledLagPoint c x' (r n) Q' 0 = z :=
        congrArg (fun u : ℂ => u / (r n : ℂ)) hend
      have hz' : ‖LMarkedBranches.rescaledLagPoint c x' (r n) Q' 0 - w‖ ≤ H * s j := by rwa [hend']
      obtain ⟨hlen, _, hlift⟩ := hcomp Q' x' hx' hz'
        (fun i hi => by simpa [div_mul_eq_mul_div] using horbit i hi)
      rw [hend', ← heq] at hlift
      exact ⟨hlen, hlift⟩

end YeChenExp

theorem _root_.«YeChenExp».«chooseRecordRow» : _root_.«Specs».«YeChenExp».«LChooseRow».«chooseRecordRow_type» :=
  @_root_.«YeChenExp».«chooseRecordRow_conditional» (@_root_.«YeChenExp».«consecutiveRecordTranslations») (@_root_.«YeChenExp».«commonInverseBranch»)
