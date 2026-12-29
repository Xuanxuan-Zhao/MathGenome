import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.ScalarGuard
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.AnalyticODE
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.ImplicitAnalytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Analytic

open Filter Topology
namespace FourVolumes.EQ01.ScalarGuard

private theorem solve (a c N B : ℝ) :
    ∃ w : ℝ → ℝ, w 0 = 0 ∧ AnalyticAt ℝ w 0 ∧ deriv w 0 = a ∧
      deriv w =ᶠ[𝓝 0] fun s => a + c * ((s + N * w s) * deriv w s +
        B * ((deriv w s - a) * (deriv w s - a))) := by
  let G : (ℝ × ℝ) × ℝ → ℝ := fun z =>
    z.2 - (a + c * ((z.1.1 + N * z.1.2) * z.2 + B * ((z.2 - a) * (z.2 - a))))
  have ag : AnalyticAt ℝ G ((0,0),a) := by
    unfold G
    have x : AnalyticAt ℝ (fun z : (ℝ × ℝ) × ℝ => z.1.1) ((0,0),a) :=
      analyticAt_fst.comp (f := Prod.fst) analyticAt_fst
    have y : AnalyticAt ℝ (fun z : (ℝ × ℝ) × ℝ => z.1.2) ((0,0),a) :=
      analyticAt_snd.comp (f := Prod.fst) analyticAt_fst
    repeat first | assumption | apply AnalyticAt.fun_sub | apply AnalyticAt.fun_add | apply AnalyticAt.fun_mul | exact analyticAt_const | exact analyticAt_snd
  have inv : (fderiv ℝ G ((0,0),a) ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ).IsInvertible := by
    let i := ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ
    have h : HasDerivAt (G ∘ i) 1 a := by
      have hd := (hasDerivAt_id' a).sub_const a
      simpa [G, i, Function.comp_def] using
        (hasDerivAt_id' a).fun_sub (((hd.fun_mul hd).const_mul B |>.const_mul c).const_add a)
    have hg : HasFDerivAt G (fderiv ℝ G ((0,0),a)) (i a) := ag.differentiableAt.hasFDerivAt
    refine ⟨ContinuousLinearEquiv.refl ℝ ℝ, ?_⟩
    have e := (hg.comp a i.hasFDerivAt).unique h.hasFDerivAt
    rw [e]
    apply ContinuousLinearMap.ext
    intro x
    simp
  obtain ⟨P,p0,ap,ep,_⟩ := ImplicitAnalytic.branch (K := ℝ) G (0,0) a ag
    (by simp [G]) inv
  obtain ⟨w,w0,aw,dw,_⟩ := AnalyticODE.scalarODE AnalyticODE.realODE 0 0 P ap
  refine ⟨w,w0,aw,by rw [dw.self_of_nhds.deriv,w0,p0],?_⟩
  have t : Tendsto (fun s => (s,w s)) (𝓝 0) (𝓝 (0,0)) := by
    simpa [w0] using (continuousAt_id.prodMk_nhds aw.continuousAt)
  filter_upwards [dw,t.eventually ep] with s ds es
  rw [ds.deriv]
  exact sub_eq_zero.mp es

private theorem product {f g : ℝ → ℝ} {n : ℕ}
    (af : AnalyticAt ℝ f 0) (ag : AnalyticAt ℝ g 0) (hf : f 0 = 0)
    (h : ∀ i < n, 0 ≤ iteratedDeriv i f 0)
    (k : ∀ i < n, 0 ≤ iteratedDeriv i g 0)
    (last : g 0 = 0 ∨ 0 ≤ iteratedDeriv n f 0) :
    0 ≤ iteratedDeriv n (fun s => f s * g s) 0 := by
  rw [iteratedDeriv_fun_mul af.contDiffAt ag.contDiffAt]
  apply Finset.sum_nonneg
  intro i hi
  rw [Finset.mem_range] at hi
  by_cases iz : i = 0
  · simp [iz,hf]
  by_cases ie : i = n
  · subst i
    rcases last with hz | hn
    · simp [hz]
    · exact mul_nonneg (mul_nonneg (by positivity) hn) (k _ (by omega))
  exact mul_nonneg (mul_nonneg (by positivity) (h _ (by omega))) (k _ (by omega))

private theorem positive {a c N B : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hn : 0 ≤ N) (hb : 0 ≤ B) {w : ℝ → ℝ}
    (w0 : w 0 = 0) (aw : AnalyticAt ℝ w 0) (d0 : deriv w 0 = a)
    (eq : deriv w =ᶠ[𝓝 0] fun s => a + c * ((s + N * w s) * deriv w s +
        B * ((deriv w s - a) * (deriv w s - a)))) :
    ∀ n, 0 ≤ iteratedDeriv n w 0 / (n.factorial : ℝ) := by
  have ap := aw.deriv
  have aq := ap.fun_sub (analyticAt_const (v := a))
  have ax : AnalyticAt ℝ (fun s => s + N * w s) 0 :=
    analyticAt_id.fun_add (analyticAt_const.fun_mul aw)
  have hp (n : ℕ) : 0 ≤ iteratedDeriv n (deriv w) 0 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases nz : n = 0
      · simp [nz,d0,ha.le]
      have hx (i : ℕ) (hi : i ≤ n) : 0 ≤ iteratedDeriv i (fun s => s + N * w s) 0 := by
        rw [iteratedDeriv_fun_add (f := fun s : ℝ => s) contDiffAt_id (analyticAt_const.fun_mul aw).contDiffAt,
          iteratedDeriv_const_mul_field, iteratedDeriv_fun_id_zero]
        refine add_nonneg (by split <;> simp) (mul_nonneg hn ?_)
        cases i with
        | zero => simp [w0]
        | succ j => rw [iteratedDeriv_succ']; exact ih j (by omega)
      have hq (i : ℕ) (hi : i < n) :
          0 ≤ iteratedDeriv i (fun s => deriv w s - a) 0 := by
        rw [iteratedDeriv_fun_sub ap.contDiffAt contDiffAt_const, iteratedDeriv_const]
        by_cases e : i = 0
        · simp [e,d0]
        simpa [e] using ih i hi
      rw [eq.iteratedDeriv_eq n, iteratedDeriv_const_add (Nat.pos_of_ne_zero nz),
        iteratedDeriv_const_mul_field,
        iteratedDeriv_fun_add (ax.fun_mul ap).contDiffAt
          (analyticAt_const.fun_mul (aq.fun_mul aq)).contDiffAt,
        iteratedDeriv_const_mul_field]
      exact mul_nonneg hc.le (add_nonneg
        (product ax ap (by simp [w0]) (fun i hi => hx i hi.le) ih (.inr (hx n le_rfl)))
        (mul_nonneg hb (product aq aq (by simp [d0]) hq hq (.inl (by simp [d0])))))
  intro n
  refine div_nonneg ?_ (by positivity)
  cases n with
  | zero => simp [w0]
  | succ j => rw [iteratedDeriv_succ']; exact hp j

/-- Choose a positive slope small enough for the linearized equation, then
recover the time scaling from the constant term. -/
theorem exists_guard : Spec.guardType := by
  intro M R N d hM hR
  let B : ℝ := N * (d : ℝ)
  have hb : 0 ≤ B := by unfold B; positivity
  let a := min M (R / (2 * B + 1))
  have ha : 0 < a := lt_min hM (by positivity)
  have small : a * (2 * B + 1) ≤ R :=
    (le_div_iff₀ (by positivity : 0 < 2 * B + 1)).mp (min_le_right _ _)
  have gap : 0 < R - 2 * B * a := by linarith
  have bound : B * a < R := by linarith
  have den : 0 < 1 - B * a / R := sub_pos.mpr ((div_lt_one hR).mpr bound)
  let C := a * (1 - B * a / R)
  have cp : 0 < C := mul_pos ha den
  have cm : C ≤ M := by
    apply le_trans _ (show a ≤ M from min_le_left _ _)
    exact mul_le_of_le_one_right ha.le (sub_le_self _ (by positivity))
  obtain ⟨w,w0,aw,d0,eq⟩ := solve a (R - 2 * B * a)⁻¹ N B
  refine ⟨M / C,w,(one_le_div cp).mpr cm,w0,aw,
    positive ha (inv_pos.mpr gap) (by positivity) hb w0 aw d0 eq,by rw [d0]; exact bound,?_⟩
  let D := fun s => 1 - (s + N * w s + B * deriv w s) / R
  have cd : ContinuousAt D 0 := by
    have cw := aw.continuousAt
    have dw := aw.deriv.continuousAt
    unfold D
    fun_prop
  have pd : 0 < D 0 := by simpa [D,w0,d0] using den
  filter_upwards [cd.eventually (lt_mem_nhds pd),eq] with s hs es
  change 0 < D s at hs
  change 0 < D s ∧ M / C * deriv w s = M / D s
  refine ⟨hs, (eq_div_iff (ne_of_gt hs)).mpr ?_⟩
  have h : (R - 2 * B * a) * (deriv w s - a) =
      (s + N * w s) * deriv w s + B * ((deriv w s - a) * (deriv w s - a)) := by
    nth_rw 1 [sub_eq_iff_eq_add'.mpr es]
    rw [mul_inv_cancel_left₀ gap.ne']
  have key : deriv w s * D s = C := by
    unfold D C
    field_simp
    linear_combination h
  rw [mul_assoc,key,div_mul_cancel₀ _ cp.ne']

end FourVolumes.EQ01.ScalarGuard
