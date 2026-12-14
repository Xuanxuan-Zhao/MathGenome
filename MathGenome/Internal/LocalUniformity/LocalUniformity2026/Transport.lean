import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Transport
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Coef
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Grids
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Batteries.Tactic.OpenPrivate

namespace LocalUniformity.Transport

open SpRecordsSpec TransportSpec CoefSpec Polynomial
open scoped BigOperators

set_option maxHeartbeats 1200000

universe u v w z

noncomputable section

open private logPolynomial_spec coeffHeight_le height_le_of_samples listProductBound
  log_inv nat_le_base_pow polynomialOf_eq from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Coef

variable {L : NilpotentLieGroup.{u,v}} {k d : ℕ} {X : FilteredNilmanifold L k}
  {V : Type w} {E : Type z} [Fintype V] [Fintype E] {F : PositionBounds}

private theorem affine_adapted (f : ℝ → L.G) (hf : X.IsAdapted f) (a b : ℝ) :
    X.IsAdapted (fun t => f (a * t + b)) :=
  Word.affine L k X.toFilteredLieGroup a b f hf

private theorem centered_adapted (f : ℝ → L.G) (hf : X.IsAdapted f) (y r : ℝ) :
    X.IsAdapted (fun t => f (y + r * t)) := by
  simpa only [add_comm y] using affine_adapted f hf r y

private theorem eval_iterated (p : ℝ[X]) (m : ℕ) :
    iteratedDeriv m (fun x : ℝ => p.eval x) =
      fun x => ((Polynomial.derivative^[m]) p).eval x := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
    funext x
    exact Polynomial.deriv _

theorem derivative : derivativeStatement.{u,v} := by
  intro k m C hC
  let polys (i : Fin (k + 1)) : ℝ[X] := (Polynomial.derivative^[m]) (Polynomial.X ^ (i : ℕ))
  let M₀ : ℝ := 1 + ∑ i : Fin (k + 1), ∑ j ∈ (polys i).support,
    |(polys i).coeff j| * (max 1 C) ^ j
  have hM₀ : 0 < M₀ := by
    dsimp [M₀]
    positivity
  refine ⟨M₀, hM₀, ?_⟩
  intro L d X b f y r M hf hr hh t ht j
  let f₁ (x : ℝ) := f (y + r * x)
  let p := logPolynomial b LinearMap.id f₁ j
  have hp := logPolynomial_spec X.toFilteredLieGroup b LinearMap.id f₁
    (centered_adapted f hf y r) j
  have hcoeff : ∀ i ≤ k, |p.coeff i| ≤ M := by
    intro i hi
    simpa using (coeffHeight_le.mp hh).2 i hi j
  have hM : 1 ≤ M := (coeffHeight_le.mp hh).1
  have hr0 : 0 < r := by linarith
  have heq : (fun x => b.repr (L.log (f x)) j) = fun x => p.eval (r⁻¹ * (x - y)) := by
    funext x
    rw [hp.2, LinearMap.id_apply]
    change _ = b.repr (L.log (f (y + r * (r⁻¹ * (x - y))))) j
    congr 4
    field_simp
    <;> ring
  have hpcont : ContDiff ℝ m (fun x : ℝ => p.eval x) := by
    rw [show (fun x : ℝ => p.eval x) = fun x => ∑ i ∈ p.support, x ^ i * p.coeff i by
      funext x
      conv_lhs => rw [p.as_sum_support]
      simp only [eval_finsetSum, eval_monomial, mul_comm (p.coeff _)]]
    exact ContDiff.sum (fun i _ => (contDiff_id.pow i).mul contDiff_const)
  rw [heq, iteratedDeriv_comp_sub_const m (fun x => p.eval (r⁻¹ * x)) y,
    iteratedDeriv_comp_const_mul hpcont r⁻¹,
    eval_iterated, abs_mul]
  have ht' : |r⁻¹ * (t - y)| ≤ max 1 C := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hr0)]
    calc
      _ ≤ r⁻¹ * (C * r) := mul_le_mul_of_nonneg_left ht (by positivity)
      _ = C := by field_simp
      _ ≤ _ := le_max_right _ _
  have hder : ((Polynomial.derivative^[m]) p) =
      ∑ i : Fin (k + 1), p.coeff i • polys i := by
    have he : p = ∑ i : Fin (k + 1), p.coeff i • (Polynomial.X : ℝ[X]) ^ (i : ℕ) := by
      simp only [smul_eq_C_mul]
      rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => Polynomial.C (p.coeff i) * Polynomial.X ^ i)]
      exact p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hp.1)
    let D : ℝ[X] →ₗ[ℝ] ℝ[X] := Polynomial.derivative
    change D^[m] p = ∑ i : Fin (k + 1), p.coeff i • D^[m] _
    simp_rw [← Module.End.pow_apply]
    conv_lhs => rw [he]
    simp only [map_sum, map_smul]
  simp only [hder, eval_finsetSum]
  calc
    _ ≤ 1 * (∑ i : Fin (k + 1), M *
        ∑ n ∈ (polys i).support, |(polys i).coeff n| * (max 1 C) ^ n) := by
      apply mul_le_mul
      · rw [abs_of_nonneg (by positivity)]
        exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hr)
      · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [eval_smul, smul_eq_mul, abs_mul]
        apply mul_le_mul (hcoeff i (Nat.le_of_lt_succ i.isLt)) _ (abs_nonneg _) (by linarith)
        conv_lhs => rw [(polys i).as_sum_support]
        simp only [eval_finsetSum, eval_monomial]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ => ?_)
        rw [abs_mul, abs_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ht' _) (abs_nonneg _)
      · positivity
      · norm_num
    _ ≤ M₀ * M := by
      rw [one_mul, ← Finset.mul_sum, mul_comm M]
      exact mul_le_mul_of_nonneg_right (by simp [M₀]) (by linarith)

private def labelRatio (I : Incidence V E) (e : E) : ℝ := (I.p e : ℝ) / I.q e

private inductive Walk (I : Incidence V E) : V → V → ℕ → Type (max w z)
  | nil (a) : Walk I a a 0
  | step (e) {b n} : Walk I (I.dst e) b n → Walk I (I.src e) b (n + 1)

private def Walk.ratio {I : Incidence V E} {a b : V} {n : ℕ} :
    Walk I a b n → ℝ
  | .nil _ => 1
  | .step e W => W.ratio * labelRatio I e

private def Walk.IsRetained {I : Incidence V E} (retained : Finset E)
    {a b : V} {n : ℕ} : Walk I a b n → Prop
  | .nil _ => True
  | .step e W => e ∈ retained ∧ W.IsRetained retained

private theorem ball_root_mem (I : Incidence V E) (retained : Finset E) (root : V) (r : ℕ) :
    root ∈ SpBallSpec.ball I retained root r := by
  classical
  induction r with
  | zero => simp [SpBallSpec.ball]
  | succ r ih =>
    rw [SpBallSpec.ball]
    exact Finset.mem_union_left _ ih

private theorem ball_walk (I : Incidence V E) (retained : Finset E)
    (hsym : ∀ e ∈ retained, I.reverse e ∈ retained) (a : V) (r : ℕ) :
    ∀ b ∈ SpBallSpec.ball I retained a r, ∃ n ≤ r, ∃ W : Walk I b a n,
      W.IsRetained retained := by
  classical
  induction r with
  | zero =>
    intro b hb
    have he : b = a := Finset.mem_singleton.mp hb
    subst b
    exact ⟨0, le_rfl, .nil a, trivial⟩
  | succ r ih =>
    intro b hb
    rw [SpBallSpec.ball, Finset.mem_union] at hb
    rcases hb with hb | hb
    · obtain ⟨n, hn, W⟩ := ih b hb
      exact ⟨n, hn.step, W⟩
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨he, hv⟩ := Finset.mem_filter.mp he
      obtain ⟨n, hn, W, hW⟩ := ih _ hv
      let walk : {Q : Walk I (I.src e) a n // Q.IsRetained retained} := ⟨W, hW⟩
      have tail : {Q : Walk I (I.dst (I.reverse e)) a n // Q.IsRetained retained} :=
        (I.reverse_dst e).symm ▸ walk
      let full : {Q : Walk I (I.src (I.reverse e)) a (n + 1) // Q.IsRetained retained} :=
        ⟨.step (I.reverse e) tail.1, ⟨hsym e he, tail.2⟩⟩
      have result : {Q : Walk I (I.dst e) a (n + 1) // Q.IsRetained retained} :=
        I.reverse_src e ▸ full
      exact ⟨n + 1, Nat.succ_le_succ hn, result.1, result.2⟩

private theorem abs_log_sub_le {a b l ε : ℝ} (hl : 0 < l) (ha : l ≤ a) (hb : l ≤ b)
    (h : |a - b| ≤ ε) : |Real.log a - Real.log b| ≤ ε / l := by
  have ha0 := hl.trans_le ha
  have hb0 := hl.trans_le hb
  have hupper : Real.log a - Real.log b ≤ (a - b) / b := by
    rw [← Real.log_div ha0.ne' hb0.ne', sub_div, div_self hb0.ne']
    exact Real.log_le_sub_one_of_pos (by positivity)
  have hlower : Real.log b - Real.log a ≤ (b - a) / a := by
    rw [← Real.log_div hb0.ne' ha0.ne', sub_div, div_self ha0.ne']
    exact Real.log_le_sub_one_of_pos (by positivity)
  have hε : 0 ≤ ε := (abs_nonneg _).trans h
  have hab := (abs_le.mp h).2
  have hba : b - a ≤ ε := by linarith [(abs_le.mp h).1]
  rw [abs_le]
  constructor
  · have h' : (b - a) / a ≤ ε / l :=
      (div_le_div_of_nonneg_right hba ha0.le).trans
        (div_le_div_of_nonneg_left hε hl ha)
    linarith
  · exact hupper.trans ((div_le_div_of_nonneg_right hab hb0.le).trans
      (div_le_div_of_nonneg_left hε hl hb))

private theorem label_bounds (G : ComparisonGraph X d V E F) (e : E) :
    0 < (G.incidence.p e : ℝ) ∧ 0 < (G.incidence.q e : ℝ) ∧
    G.T ≤ (G.incidence.p e : ℝ) ∧ G.T ≤ (G.incidence.q e : ℝ) := by
  have hc := G.comparison e
  exact ⟨G.T_pos.trans_le hc.1.2.1, G.T_pos.trans_le hc.2.1.2.1, hc.1.2.1, hc.2.1.2.1⟩

private theorem edge_log_discrepancy (G : ComparisonGraph X d V E F)
    (hN : 0 < scale G) (e : E) :
    |Real.log (labelRatio G.incidence e) + Real.log (position G (G.incidence.src e)) -
      Real.log (position G (G.incidence.dst e))| ≤ F.discrepancy / F.lower / scale G := by
  obtain ⟨hp, hq, hpT, hqT⟩ := label_bounds G e
  have hb₁ := (G.positions (G.incidence.src e)).1
  have hb₂ := (G.positions (G.incidence.dst e)).1
  have hpos : 0 < F.lower * scale G := mul_pos F.lower_pos hN
  rw [labelRatio, Real.log_div hp.ne' hq.ne']
  have ha := mul_le_mul hpT hb₁ hpos.le hp.le
  have hb := mul_le_mul hqT hb₂ hpos.le hq.le
  have he := abs_log_sub_le (mul_pos G.T_pos hpos) ha hb (G.position_comparison e)
  rw [Real.log_mul hp.ne' (hpos.trans_le hb₁).ne',
    Real.log_mul hq.ne' (hpos.trans_le hb₂).ne'] at he
  rw [show F.discrepancy / F.lower / scale G =
      F.discrepancy * G.T / (G.T * (F.lower * scale G)) by
    field_simp [G.T_pos.ne', F.lower_pos.ne']] 
  convert he using 2 <;> ring

private theorem walk_log_discrepancy (G : ComparisonGraph X d V E F)
    (hN : 0 < scale G) {a b : V} {n : ℕ} (W : Walk G.incidence a b n) :
    0 < W.ratio ∧ |Real.log W.ratio + Real.log (position G a) -
      Real.log (position G b)| ≤ F.discrepancy / F.lower / scale G * n := by
  induction W with
  | nil a => simp [Walk.ratio]
  | step e W ih =>
    obtain ⟨hp, hq, _, _⟩ := label_bounds G e
    have hr : 0 < labelRatio G.incidence e := div_pos hp hq
    refine ⟨mul_pos ih.1 hr, ?_⟩
    rw [Walk.ratio, Real.log_mul ih.1.ne' hr.ne', Nat.cast_succ, mul_add, mul_one]
    convert (abs_add_le _ _).trans (add_le_add ih.2 (edge_log_discrepancy G hN e)) using 2
    ring

private theorem abs_exp_sub_one_le {x B : ℝ} (h : |x| ≤ B) :
    |Real.exp x - 1| ≤ Real.exp B * |x| := by
  have hB : 0 ≤ B := (abs_nonneg _).trans h
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp_iff.mpr hx)), abs_of_nonneg hx]
    have h' := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
    rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_ne_zero x)] at h'
    have hxB : x ≤ B := (le_abs_self _).trans h
    calc
      Real.exp x - 1 ≤ Real.exp x * x := by nlinarith
      _ ≤ Real.exp B * x := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hxB) hx
  · have hx' := le_of_not_ge hx
    rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr hx')), abs_of_nonpos hx']
    calc
      -(Real.exp x - 1) ≤ -x := by linarith [Real.add_one_le_exp x]
      _ = 1 * -x := by ring
      _ ≤ Real.exp B * -x :=
        mul_le_mul_of_nonneg_right (Real.one_le_exp_iff.mpr hB) (neg_nonneg.mpr hx')

private theorem walk_geometry (F : PositionBounds) (Cball : ℝ) (hCball : 0 ≤ Cball)
    {N r R a b : ℝ} (hN : 0 < N) (hr : 0 ≤ r) (hrN : r ≤ Cball * N)
    (hR : 0 < R) (ha : F.lower * N ≤ a ∧ a ≤ F.upper * N)
    (hb : F.lower * N ≤ b ∧ b ≤ F.upper * N)
    (hlog : |Real.log R + Real.log a - Real.log b| ≤ F.discrepancy / F.lower / N * r) :
    let U := F.upper / F.lower * Real.exp (F.discrepancy / F.lower * Cball)
    let D := F.upper * Real.exp (F.discrepancy / F.lower * Cball) * (F.discrepancy / F.lower)
    U⁻¹ ≤ R ∧ R ≤ U ∧ |R * a - b| ≤ D * r ∧ |b / R - a| ≤ D * r := by
  dsimp only
  let c := F.discrepancy / F.lower
  let x := Real.log R + Real.log a - Real.log b
  have ha₀ : 0 < a := (mul_pos F.lower_pos hN).trans_le ha.1
  have hb₀ : 0 < b := (mul_pos F.lower_pos hN).trans_le hb.1
  have hu : 0 < F.upper := F.lower_pos.trans_le F.lower_le_upper
  have hc : 0 < c := div_pos F.discrepancy_pos F.lower_pos
  have hsmall : |x| ≤ c * Cball := hlog.trans (by
    calc
      c / N * r ≤ c / N * (Cball * N) :=
        mul_le_mul_of_nonneg_left hrN (by positivity)
      _ = _ := by field_simp)
  have hneg : |(-x)| ≤ c * Cball := by simpa using hsmall
  have hExp : Real.exp x = R * a / b := by
    dsimp only [x]
    rw [Real.exp_sub, Real.exp_add, Real.exp_log hR, Real.exp_log ha₀, Real.exp_log hb₀]
  have hExp' : Real.exp (-x) = b / R / a := by
    rw [Real.exp_neg, hExp]
    field_simp
  have hRatio : ∀ {u v : ℝ}, 0 < v → u ≤ F.upper * N → F.lower * N ≤ v →
      u / v ≤ F.upper / F.lower := by
    intro u v hv hu' hv'
    calc
      u / v ≤ F.upper * N / v := div_le_div_of_nonneg_right hu' hv.le
      _ ≤ F.upper * N / (F.lower * N) :=
        div_le_div_of_nonneg_left (mul_pos hu hN).le (mul_pos F.lower_pos hN) hv'
      _ = _ := by field_simp
  have hUpper : R ≤ F.upper / F.lower * Real.exp (c * Cball) := by
    calc
      R = (b / a) * Real.exp x := by rw [hExp]; field_simp
      _ ≤ _ := mul_le_mul (hRatio ha₀ hb.2 ha.1)
        (Real.exp_le_exp.mpr ((le_abs_self _).trans hsmall)) (Real.exp_pos _).le (div_pos hu F.lower_pos).le
  have hInv : R⁻¹ ≤ F.upper / F.lower * Real.exp (c * Cball) := by
    calc
      R⁻¹ = (a / b) * Real.exp (-x) := by rw [hExp']; field_simp
      _ ≤ _ := mul_le_mul (hRatio hb₀ ha.2 hb.1)
        (Real.exp_le_exp.mpr ((le_abs_self _).trans hneg)) (Real.exp_pos _).le (div_pos hu F.lower_pos).le
  have drift {A Z : ℝ} (hA : 0 < A) (hAu : A ≤ F.upper * N)
      (hZ : |Z| ≤ c / N * r) :
      |A * (Real.exp Z - 1)| ≤ F.upper * Real.exp (c * Cball) * c * r := by
    have hZ' : |Z| ≤ c * Cball := hZ.trans (by
      calc
        c / N * r ≤ c / N * (Cball * N) :=
          mul_le_mul_of_nonneg_left hrN (by positivity)
        _ = _ := by field_simp)
    rw [abs_mul, abs_of_pos hA]
    calc
      _ ≤ (F.upper * N) * (Real.exp (c * Cball) * (c / N * r)) :=
        mul_le_mul hAu ((abs_exp_sub_one_le hZ').trans
          (mul_le_mul_of_nonneg_left hZ (by positivity))) (abs_nonneg _) (by positivity)
      _ = _ := by field_simp
  refine ⟨?_, hUpper, ?_, ?_⟩
  · have hU : 0 < F.upper / F.lower * Real.exp (c * Cball) := mul_pos (div_pos hu F.lower_pos) (Real.exp_pos _)
    simpa only [inv_inv] using inv_le_inv₀ hU (inv_pos.mpr hR) |>.mpr hInv
  · convert drift hb₀ hb.2 hlog using 2
    rw [hExp]
    field_simp
  · have hn : |(-x)| ≤ c / N * r := by simpa using hlog
    convert drift ha₀ ha.2 hn using 2
    rw [hExp']
    field_simp

private def Walk.trace {I : Incidence V E} {a b : V} {n : ℕ} :
    Walk I a b n → List (E × ℝ)
  | .nil _ => []
  | .step e W => (e, 1) :: W.trace.map (fun p => (p.1, p.2 * labelRatio I e))

private theorem Walk.trace_length {I : Incidence V E} {a b : V} {n : ℕ}
    (W : Walk I a b n) : W.trace.length = n := by
  induction W with
  | nil => rfl
  | step e W ih => simp [Walk.trace, ih]

private theorem Walk.trace_prefix {I : Incidence V E} {a b : V} {n : ℕ}
    (W : Walk I a b n) (e : E) (R : ℝ) (h : (e, R) ∈ W.trace) :
    ∃ m ≤ n, ∃ P : Walk I a (I.src e) m, P.ratio = R := by
  induction W generalizing R with
  | nil => simp [Walk.trace] at h
  | step e₀ W ih =>
    simp only [Walk.trace, List.mem_cons, List.mem_map] at h
    rcases h with he | ⟨⟨f, R'⟩, hf, he⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact ⟨0, Nat.zero_le _, .nil _, rfl⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      obtain ⟨m, hm, P, hP⟩ := ih R' hf
      exact ⟨m + 1, Nat.succ_le_succ hm, .step e₀ P, by rw [Walk.ratio, hP]⟩

private def edgeError (G : ComparisonGraph X d V E F) (J : Lift G) (e : E)
    (t : ℝ) : L.G := liftError J e (liftLength J * t / (G.incidence.q e : ℝ))

private def pathError (G : ComparisonGraph X d V E F) (J : Lift G)
    {a b : V} {n : ℕ} (W : Walk G.incidence a b n) (t : ℝ) : L.G :=
  (W.trace.map (fun p => edgeError G J p.1 (p.2 * t))).prod

private def pathConstant (G : ComparisonGraph X d V E F) (edgeConstant : E → G.lattice)
    {a b : V} {n : ℕ} : Walk G.incidence a b n → G.lattice
  | .nil _ => 1
  | .step e W => pathConstant G edgeConstant W * edgeConstant e

private theorem path_identity (G : ComparisonGraph X d V E F) (J : Lift G)
    (h : V → ℝ → L.G) (edgeConstant : E → G.lattice)
    (hstep : ∀ e t, h (G.incidence.src e) t =
      edgeError G J e t * h (G.incidence.dst e) (labelRatio G.incidence e * t) *
        (edgeConstant e : L.G))
    {a b : V} {n : ℕ} (W : Walk G.incidence a b n) (t : ℝ) :
    h a t = pathError G J W t * h b (W.ratio * t) *
      (pathConstant G edgeConstant W : L.G) := by
  induction W generalizing t with
  | nil => simp [pathError, pathConstant, Walk.trace, Walk.ratio]
  | step e W ih =>
    rw [hstep e, ih]
    simp only [pathError, Walk.trace, List.map_cons, one_mul, List.map_map,
      Function.comp_def, List.prod_cons, pathConstant, Subgroup.coe_mul, Walk.ratio, mul_assoc]

private theorem root_edge_identity {A : Type*} [Group A] {g₁ g₂ P₁ P₂ error κ₁ κ₂ edgeC : A}
    (h : P₁ * g₁ * κ₁ = error * (P₂ * g₂ * κ₂) * edgeC) :
    g₁ = (P₁⁻¹ * error * P₂) * g₂ * (κ₂ * edgeC * κ₁⁻¹) := by
  calc
    g₁ = P₁⁻¹ * (P₁ * g₁ * κ₁) * κ₁⁻¹ := by simp [mul_assoc]
    _ = _ := by rw [h]; simp only [mul_assoc]
private theorem fixed_le_pow (C : ℝ) : ∃ n : ℕ, ∀ S : ℝ, 2 ≤ S → C ≤ S ^ n := by
  obtain ⟨n, hn⟩ := exists_nat_gt C
  exact ⟨n, fun S hS => hn.le.trans (nat_le_base_pow hS n)⟩

private theorem log_eval_bound (h : ℕ) {b : Module.Basis (Fin d) ℝ L.Algebra}
    {f : ℝ → L.G} (hf : X.IsAdapted f) {S : ℝ} (hS : 2 ≤ S)
    {m : ℕ} (hh : CoefSpec.height k b 1 f ≤ S ^ m) {t : ℝ} (ht : |t| ≤ S ^ h)
    (j : Fin d) : |b.repr (L.log (f t)) j| ≤ S ^ (m + h * k + (k + 1)) := by
  let p := logPolynomial b LinearMap.id f j
  have hp := logPolynomial_spec X.toFilteredLieGroup b LinearMap.id f hf j
  rw [← LinearMap.id_apply (R := ℝ) (x := L.log (f t)), ← hp.2]
  change |p.eval t| ≤ _
  conv_lhs => rw [p.as_sum_range' (k + 1) (Nat.lt_succ_of_le hp.1)]
  simp only [eval_finsetSum, eval_monomial]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ Finset.range (k + 1), S ^ (m + h * k) := by
      apply Finset.sum_le_sum
      intro i hi
      have hik : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      rw [abs_mul, abs_pow, pow_add]
      have hcoeff : |p.coeff i| ≤ S ^ m := by
        simpa using (coeffHeight_le.mp hh).2 i hik j
      apply mul_le_mul hcoeff _ (by positivity) (by positivity)
      exact (pow_le_pow_left₀ (abs_nonneg _) ht _).trans (by
        rw [← pow_mul]
        exact pow_le_pow_right₀ (by linarith) (Nat.mul_le_mul_left _ hik))
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        pow_add S (m + h * k), mul_comm ((k + 1 : ℕ) : ℝ)]
      exact mul_le_mul_of_nonneg_left (nat_le_base_pow hS _) (by positivity)

private theorem height_samples (k : ℕ) :
    ∃ D : ℕ, ∀ {L : NilpotentLieGroup.{u,v}} {X : FilteredNilmanifold L k} {d : ℕ}
      (b : Module.Basis (Fin d) ℝ L.Algebra) (f : ℝ → L.G)
      (hf : X.IsAdapted f) (S : ℝ) (hS : 2 ≤ S) (m : ℕ)
      (hs : ∀ i : Fin (k + 1), ∀ j, |b.repr (L.log (f (i : ℕ))) j| ≤ S ^ m),
      CoefSpec.height k b 1 f ≤ S ^ (m + D) := by
  obtain ⟨D, hD⟩ := height_le_of_samples k
  refine ⟨D, ?_⟩
  intro L X d b f hf S hS m hs
  rw [pow_add]
  have hp (j : Fin d) := logPolynomial_spec X.toFilteredLieGroup b LinearMap.id f hf j
  exact hD _ 1 (S ^ m) S hS (one_le_pow₀ (by linarith)) (fun j => (hp j).1)
    (fun i j => by simpa [(hp j).2] using hs i j)

private theorem log_coeff_height {b : Module.Basis (Fin d) ℝ L.Algebra}
    {f : ℝ → L.G} {M : ℝ} (hM : 1 ≤ M)
    (c : Fin (k + 1) → L.Algebra) (hc : ∀ i j, |b.repr (c i) j| ≤ M)
    (he : ∀ t : ℝ, L.log (f t) = ∑ i : Fin (k + 1), t ^ (i : ℕ) • c i) :
    CoefSpec.height k b 1 f ≤ M := by
  apply coeffHeight_le.mpr
  refine ⟨hM, fun i hi j => ?_⟩
  let p : ℝ[X] := ∑ a : Fin (k + 1), monomial (a : ℕ) (b.repr (c a) j)
  have hp : logPolynomial b LinearMap.id f j = p := by
    apply polynomialOf_eq
    intro t
    rw [LinearMap.id_apply, he]
    simp [p, eval_finsetSum, eval_monomial, map_sum, map_smul, smul_eq_mul, mul_comm]
  rw [hp, one_pow, mul_one]
  let a : Fin (k + 1) := ⟨i, Nat.lt_succ_of_le hi⟩
  change |p.coeff (a : ℕ)| ≤ M
  dsimp only [p]
  rw [finsetSum_coeff, Finset.sum_eq_single a]
  · simpa using hc a j
  · intro x hx hxa
    rw [coeff_monomial, if_neg (fun h => hxa (Fin.ext h))]
  · simp

private theorem adapted_const {g : L.G} : X.IsAdapted (fun _ : ℝ => g) := by
  classical
  let c : Fin (k + 1) → L.Algebra := fun j => if j = 0 then L.log g else 0
  refine ⟨⟨c, ?_⟩, ?_⟩
  · intro j
    by_cases hj : j = 0
    · subst j
      change L.exp (c 0) ∈ X.toFilteredLieGroup.layer 0
      rw [X.toFilteredLieGroup.layer_zero]
      exact Subgroup.mem_top _
    · change L.exp (c j) ∈ X.toFilteredLieGroup.layer _
      simp [c, hj, (ExpDerivative.exponential L).1.1]
  · funext t
    rw [FilteredLieGroup.AdaptedPolynomial.eval]
    have he : (∑ j : Fin (k + 1), t ^ (j : ℕ) • c j) = L.log g := by
      rw [Finset.sum_eq_single (0 : Fin (k + 1))]
      · simp [c]
      · intro j _ hj
        simp [c, hj]
      · simp
    rw [he, (Bch.diffeomorphism L).2.1]

private theorem separated_occupancy {V : Type*} (B : Finset V)
    (y z : V → ℝ) (D r : ℝ) (hD : 0 ≤ D) (hr : 1 ≤ r)
    (hsep : ∀ a b, a ≠ b → 1 ≤ |y a - y b|)
    (hz : ∀ a ∈ B, |z a - y a| ≤ D * r) (x : ℝ) :
    ((B.filter fun a => x ≤ z a ∧ z a ≤ x + 1).card : ℝ) ≤ (2 + 2 * D) * r := by
  classical
  let U := B.filter fun a => x ≤ z a ∧ z a ≤ x + 1
  let f (a : V) : ℤ := ⌊y a - (x - D * r)⌋
  have hmap : ∀ a ∈ U, f a ∈ Finset.Icc 0 ⌊1 + 2 * D * r⌋ := by
    intro a ha
    obtain ⟨haB, ha₁, ha₂⟩ := Finset.mem_filter.mp ha
    obtain ⟨h₁, h₂⟩ := abs_le.mp (hz a haB)
    have hl : 0 ≤ y a - (x - D * r) := by linarith
    have hu : y a - (x - D * r) ≤ 1 + 2 * D * r := by linarith
    exact Finset.mem_Icc.mpr ⟨Int.floor_nonneg.mpr hl, Int.floor_mono hu⟩
  have hinj : Set.InjOn f (↑U : Set V) := by
    intro a ha b hb he
    by_contra hn
    have alo := Int.floor_le (y a - (x - D * r))
    have ahi := Int.lt_floor_add_one (y a - (x - D * r))
    have blo := Int.floor_le (y b - (x - D * r))
    have bhi := Int.lt_floor_add_one (y b - (x - D * r))
    change (f a : ℝ) ≤ _ at alo
    change _ < (f a : ℝ) + 1 at ahi
    change (f b : ℝ) ≤ _ at blo
    change _ < (f b : ℝ) + 1 at bhi
    rw [he] at alo ahi
    have hsmall : |y a - y b| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    exact (not_lt_of_ge (hsep a b hn)) hsmall
  have hcard : U.card ≤ (Finset.Icc (0 : ℤ) ⌊1 + 2 * D * r⌋).card :=
    Finset.card_le_card_of_injOn f hmap hinj
  have hf : 0 ≤ ⌊1 + 2 * D * r⌋ := Int.floor_nonneg.mpr (by positivity)
  calc
    (U.card : ℝ) ≤ ((Finset.Icc (0 : ℤ) ⌊1 + 2 * D * r⌋).card : ℝ) := by exact_mod_cast hcard
    _ = (⌊1 + 2 * D * r⌋ : ℤ) + (1 : ℝ) := by
      rw [Int.card_Icc, sub_zero, Int.toNat_add (by omega) (by omega)]
      push_cast
      exact_mod_cast congrArg (fun a : ℤ => a + 1) (Int.toNat_of_nonneg hf)
    _ ≤ (2 + 2 * D) * r := by linarith [Int.floor_le (1 + 2 * D * r)]

private theorem edge_error_data (G : ComparisonGraph X d V E F) (J : Lift G) (e : E) :
    X.IsAdapted (edgeError G J e) ∧
    ∃ c : Fin (k + 1) → L.Algebra,
      (∀ i j, |G.basis.repr (c i) j| ≤ G.diameter ^ ((k + 1) * k)) ∧
      ∀ t, L.log (edgeError G J e t) =
        ∑ i : Fin (k + 1), (t - position G (G.incidence.src e)) ^ (i : ℕ) • c i := by
  have hd := (G.comparison e).2.2.2.2.2.1
  obtain ⟨_, _, _, hE, c, hc, hcB⟩ := hd
  have hq := (label_bounds G e).2.1
  have hf : 0 < (J.factor : ℝ) := by exact_mod_cast J.factor_pos
  have hh := G.windows.length_pos
  have he (t : ℝ) :
      edgeError G J e t = G.error e ((G.windows.length / G.incidence.q e) * t) := by
    unfold edgeError liftError liftLength
    congr 1
    field_simp
  refine ⟨?_, c, ?_, ?_⟩
  · rw [funext he]
    simpa only [add_zero] using affine_adapted (G.error e) hE
      (G.windows.length / G.incidence.q e) 0
  · intro i j
    classical
    let W (m : ℕ) := G.basis j ∈ X.toFilteredLieGroup.lieLayer m
    let m := Nat.findGreatest W k
    have hm : m ≤ k := Nat.findGreatest_le _
    have h0 : W 0 := by simp [W, FilteredLieGroup.lieLayer, FilteredNilmanifold.toFilteredLieGroup, X.layer_zero]
    have hm₁ : W m := Nat.findGreatest_spec (Nat.zero_le _) h0
    have hm₂ : ¬ W (m + 1) := by
      by_cases h : m + 1 ≤ k
      · exact Nat.findGreatest_is_greatest (Nat.lt_succ_self m) h
      · intro hw
        have hz : L.exp (G.basis j) = 1 := by
          change L.exp (G.basis j) ∈ X.layer (m + 1) at hw
          rw [X.trivial _ (by omega)] at hw
          exact hw
        apply G.basis.ne_zero j
        apply (Bch.diffeomorphism L).1.injective
        rw [hz, (ExpDerivative.exponential L).1.1]
    obtain ⟨hl, hu⟩ := hcB j m ⟨hm₁, hm₂⟩ i
    by_cases hi : (i : ℕ) ≤ m
    · exact (hl hi).trans (pow_le_pow_right₀ (by linarith [G.diameter_ge])
        ((Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ hm)))
    · rw [hu (by omega), abs_zero]
      have := G.diameter_ge
      positivity
  · intro t
    rw [he, hc]
    congr 1
    funext i
    congr 2
    change ((G.windows.length / (G.incidence.q e : ℝ) * t -
      G.windows.left (G.incidence.src e) / G.incidence.q e) /
      (G.windows.length / G.incidence.q e)) = _
    unfold position SpRelationSpec.position
    field_simp

private theorem edge_error_eval (G : ComparisonGraph X d V E F) (J : Lift G)
    {S : ℝ} (hS : 2 ≤ S) (Cmodel H : ℕ) (hD : G.diameter ≤ S ^ Cmodel)
    (e : E) {t : ℝ} (ht : |t - position G (G.incidence.src e)| ≤ S ^ H) (j : Fin d) :
    |G.basis.repr (L.log (edgeError G J e t)) j| ≤
      S ^ (H * k + Cmodel * ((k + 1) * k) + (k + 1)) := by
  obtain ⟨_, c, hc, he⟩ := edge_error_data G J e
  rw [he, map_sum, Finsupp.finsetSum_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin (k + 1), S ^ (H * k + Cmodel * ((k + 1) * k)) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul, abs_mul, abs_pow, pow_add]
      apply mul_le_mul _ _ (abs_nonneg _) (by positivity)
      · exact (pow_le_pow_left₀ (abs_nonneg _) ht _).trans (by
          rw [← pow_mul]
          exact pow_le_pow_right₀ (by linarith) (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ i.isLt)))
      · exact (hc i j).trans (by
          rw [pow_mul S Cmodel]
          have := G.diameter_ge
          exact pow_le_pow_left₀ (by positivity) hD _)
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        pow_add S (H * k + Cmodel * ((k + 1) * k)), mul_comm ((k + 1 : ℕ) : ℝ)]
      exact mul_le_mul_of_nonneg_left (nat_le_base_pow hS _) (by positivity)

private theorem path_error_adapted (G : ComparisonGraph X d V E F) (J : Lift G)
    {a b : V} {n : ℕ} (W : Walk G.incidence a b n) : X.IsAdapted (pathError G J W) := by
  have hg := Word.adaptedGroup L k X.toFilteredLieGroup
  unfold pathError
  generalize W.trace = trace
  induction trace with
  | nil => exact hg.1
  | cons p ps ih =>
    change X.IsAdapted ((fun t => edgeError G J p.1 (p.2 * t)) *
      (fun t => (ps.map (fun q => edgeError G J q.1 (q.2 * t))).prod))
    apply hg.2.1 _ _ _ ih
    simpa only [add_zero] using affine_adapted _ (edge_error_data G J p.1).1 p.2 0

private theorem edge_identity_rescale (G : ComparisonGraph X d V E F) (J : Lift G)
    (T₁ : V → ℝ → L.G) (edgeConstant : E → G.lattice)
    (he : ∀ e t, T₁ (G.incidence.src e) ((G.incidence.q e : ℝ) * t) =
      liftError J e t * T₁ (G.incidence.dst e) ((G.incidence.p e : ℝ) * t) * (edgeConstant e : L.G))
    (e : E) (t : ℝ) :
    T₁ (G.incidence.src e) (liftLength J * t) =
      edgeError G J e t * T₁ (G.incidence.dst e) (liftLength J * (labelRatio G.incidence e * t)) *
        (edgeConstant e : L.G) := by
  have hq := (label_bounds G e).2.1
  have h := he e (liftLength J * t / (G.incidence.q e : ℝ))
  rw [show (G.incidence.q e : ℝ) * (liftLength J * t / G.incidence.q e) =
    liftLength J * t by field_simp,
    show (G.incidence.p e : ℝ) * (liftLength J * t / G.incidence.q e) =
      liftLength J * (labelRatio G.incidence e * t) by unfold labelRatio; ring] at h
  exact h

private theorem product_values (k d cmodel clen cval : ℕ) :
    ∃ D : ℕ, ∀ {L : NilpotentLieGroup.{u,v}} {X : FilteredNilmanifold L k}
      (Λ : Subgroup L.G) (b : Module.Basis (Fin d) ℝ L.Algebra) (A S : ℝ),
      2 ≤ S → A ≤ S ^ cmodel → GridDSpec.ControlledModel X Λ b A →
      ∀ fs : List L.G, (fs.length : ℝ) ≤ S ^ clen →
        (∀ x ∈ fs, ∀ j, |b.repr (L.log x) j| ≤ S ^ cval) →
        ∀ j, |b.repr (L.log fs.prod) j| ≤ S ^ D := by
  obtain ⟨D, hD⟩ := listProductBound.{u,v} k d cval
  let K := cmodel + clen + 1
  refine ⟨K * D, ?_⟩
  intro L X Λ b A S hS hA hmodel fs hlen hval j
  have hS₁ : 1 ≤ S := by linarith
  have hR₁ : S ≤ S ^ K := by
    simpa using pow_le_pow_right₀ hS₁ (show 1 ≤ K by dsimp [K]; omega)
  rw [pow_mul]
  apply hD X.toFilteredLieGroup b A (S ^ K) (hS.trans hR₁)
    (hA.trans (pow_le_pow_right₀ hS₁ (by dsimp [K]; omega))) hmodel.2.2.2.1 hmodel.2.2.2.2.1
    fs.length (hlen.trans (pow_le_pow_right₀ hS₁ (by dsimp [K]; omega))) fs le_rfl
  exact fun x hx l => (hval x hx l).trans (pow_le_pow_left₀ (by positivity) hR₁ _)

private theorem path_error_values (k d Cm : ℕ) (F : PositionBounds)
    (Cball Cwin : ℝ) (hCb : 0 ≤ Cball) (hCw : 0 ≤ Cwin) :
    ∃ D : ℕ, ∀ {L : NilpotentLieGroup.{u,v}} {V : Type w} {E : Type z}
      [Fintype V] [Fintype E] {X : FilteredNilmanifold L k}
      (G : ComparisonGraph X d V E F) (J : Lift G) (r : ℕ),
      let N := scale G
      let S := Real.log N
      0 < N → 2 ≤ S → (r : ℝ) ≤ Cball * S →
      GridDSpec.ControlledModel X G.lattice G.basis (S ^ Cm) → G.diameter ≤ S ^ Cm →
      ∀ {a b : V} {n : ℕ} (W : Walk G.incidence a b n), n ≤ r →
        ∀ t, |t - position G a| ≤ Cwin * r →
        ∀ j, |G.basis.repr (L.log (pathError G J W t)) j| ≤ S ^ D := by
  let U := F.upper / F.lower * Real.exp (F.discrepancy / F.lower * Cball)
  let B := F.upper * Real.exp (F.discrepancy / F.lower * Cball) * (F.discrepancy / F.lower)
  have hu : 0 < F.upper := F.lower_pos.trans_le F.lower_le_upper
  obtain ⟨M, hM⟩ := fixed_le_pow (Cball * (U * Cwin + B))
  obtain ⟨len, hlen⟩ := fixed_le_pow Cball
  obtain ⟨D, hD⟩ := product_values.{u,v} k d Cm (len + 1)
    ((M + 1) * k + Cm * ((k + 1) * k) + (k + 1))
  refine ⟨D, ?_⟩
  intro L V E _ _ X G J r N S hN hS hr hmodel hdiam a b n W hn t ht j
  have hrN : (r : ℝ) ≤ Cball * N :=
    hr.trans (mul_le_mul_of_nonneg_left (Real.log_le_self hN.le) hCb)
  have hnr : (n : ℝ) ≤ r := by exact_mod_cast hn
  unfold pathError
  apply hD G.lattice G.basis (S ^ Cm) S hS le_rfl hmodel _ _ _ j
  · rw [List.length_map, W.trace_length, pow_succ]
    exact hnr.trans (hr.trans (mul_le_mul_of_nonneg_right (hlen S hS) (by linarith)))
  · intro x hx l
    obtain ⟨⟨e, R⟩, he, rfl⟩ := List.mem_map.mp hx
    obtain ⟨m, hm, Q, rfl⟩ := W.trace_prefix e R he
    have hmr : (m : ℝ) ≤ r := by exact_mod_cast hm.trans hn
    obtain ⟨hR, hlog⟩ := walk_log_discrepancy G hN Q
    have hlogr := hlog.trans (mul_le_mul_of_nonneg_left hmr
      (div_nonneg (div_nonneg F.discrepancy_pos.le F.lower_pos.le) hN.le))
    obtain ⟨_, hU, hB, _⟩ := walk_geometry F Cball hCb hN (Nat.cast_nonneg r) hrN
      hR (G.positions a) (G.positions (G.incidence.src e)) hlogr
    apply edge_error_eval G J hS Cm (M + 1) hdiam
    calc
      _ ≤ |Q.ratio * (t - position G a)| +
          |Q.ratio * position G a - position G (G.incidence.src e)| := by
        convert abs_add_le (Q.ratio * (t - position G a))
          (Q.ratio * position G a - position G (G.incidence.src e)) using 2
        ring
      _ ≤ U * (Cwin * r) + B * r := by
        rw [abs_mul, abs_of_pos hR]
        exact add_le_add (mul_le_mul hU ht (abs_nonneg _) (hR.le.trans hU)) hB
      _ = (U * Cwin + B) * r := by ring
      _ ≤ (U * Cwin + B) * (Cball * S) := by
        have hU0 : 0 ≤ U := hR.le.trans hU
        have hB0 : 0 ≤ B := by
          exact (mul_pos (mul_pos hu (Real.exp_pos _))
            (div_pos F.discrepancy_pos F.lower_pos)).le
        exact mul_le_mul_of_nonneg_left hr (by positivity)
      _ ≤ S ^ (M + 1) := by
        rw [pow_succ, ← mul_assoc, mul_comm (U * Cwin + B) Cball]
        exact mul_le_mul_of_nonneg_right (hM S hS) (by linarith)

private theorem bounded_height_abs {x M : ℝ} (h : RationalEntryHeightAtMost x M) :
    |x| ≤ M := by
  obtain ⟨q, rfl, hq⟩ := h
  have hd : (1 : ℝ) ≤ q.den := by exact_mod_cast q.den_pos
  rw [Rat.cast_def, abs_div, abs_of_nonneg (a := (q.den : ℝ)) (Nat.cast_nonneg _), ← Int.cast_abs, ← Nat.cast_natAbs]
  calc
    _ ≤ (q.num.natAbs : ℝ) := div_le_self (Nat.cast_nonneg _) hd
    _ ≤ (rationalHeight q : ℝ) := by exact_mod_cast le_max_left q.num.natAbs q.den
    _ ≤ _ := hq

open private lowerCentral_trivial from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Word

private theorem reduce_point (k d Cm : ℕ) :
    ∃ D : ℕ, ∀ {L : NilpotentLieGroup.{u,v}} {X : FilteredNilmanifold L k}
      (Λ : Subgroup L.G) (b : Module.Basis (Fin d) ℝ L.Algebra) (S : ℝ),
      2 ≤ S → GridDSpec.ControlledModel X Λ b (S ^ Cm) →
      ∀ g : L.G, ∃ γ : Λ, ∀ j, |b.repr (L.log (g * (γ : L.G)⁻¹)) j| ≤ S ^ D := by
  obtain ⟨C, hC⟩ := Grids.fundamentalBox.{u,v} k k
  obtain ⟨M₁, hM₁⟩ := fixed_le_pow (d + 2 : ℕ)
  refine ⟨M₁ * ((d + 2) ^ (3 * C)) + (Cm + 1) * ((d + 2) ^ (3 * C)) + Cm + M₁, ?_⟩
  intro L X Λ b S hS hmodel g
  obtain ⟨B, hB, _, hstr⟩ := hmodel.2.2.2.2.2.1
  let M := ⌈S ^ Cm⌉₊
  have hM : S ^ Cm ≤ M := Nat.le_ceil _
  have hM₂ : (M : ℝ) ≤ S ^ (Cm + 1) := by
    refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ S ^ Cm)).le.trans ?_
    rw [pow_succ]
    nlinarith [hmodel.1]
  have hM₀ : 1 ≤ M := by
    exact_mod_cast (show (1 : ℝ) ≤ (M : ℝ) by linarith [hmodel.1])
  obtain ⟨F, _⟩ := Bch.logarithmFiltration L k X.toFilteredLieGroup
  obtain ⟨hHaar, hBox, _⟩ := hC L d M X B (lowerCentral_trivial F) hM₀
    (fun i j l => by
      obtain ⟨q, hq, hqh⟩ := hstr i j l
      exact ⟨q, hq, hqh.trans hM⟩)
  obtain ⟨g₀, hg₀, _⟩ := hHaar.2.2.2.1 (QuotientGroup.mk g)
  let γ : Λ := ⟨g₀⁻¹ * g, hmodel.2.2.1 (QuotientGroup.eq.mp hg₀.2)⟩
  refine ⟨γ, fun j => ?_⟩
  have he : g * (γ : L.G)⁻¹ = g₀ := by simp [γ, mul_assoc]
  rw [he]
  have hBnorm := (hBox g₀ hg₀.1).1
  let l := (d + 2) ^ (3 * C)
  have hbound : (GridsSpec.budget d M C : ℝ) ≤ S ^ (M₁ * l + (Cm + 1) * l) := by
    change ((((d + 2) * M) ^ l : ℕ) : ℝ) ≤ _
    push_cast
    rw [pow_add, pow_mul S M₁ l, pow_mul S (Cm + 1) l, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul (by simpa only [Nat.cast_add, Nat.cast_ofNat] using hM₁ S hS)
        hM₂ (Nat.cast_nonneg _) (by positivity)) _
  have hrepr (i : Fin d) : |B.basis.repr (L.log g₀) i| ≤ S ^ (M₁ * l + (Cm + 1) * l) := by
    have h := norm_le_pi_norm (ChartSpec.logCoords B.basis g₀) i
    have hh : |B.basis.repr (L.log g₀) i| ≤ (GridsSpec.budget d M C : ℝ) := by
      simpa [Real.norm_eq_abs, ChartSpec.logCoords] using h.trans hBnorm
    exact hh.trans hbound
  conv_lhs =>
    rw [← B.basis.sum_repr (L.log g₀), map_sum, Finsupp.finsetSum_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin d, S ^ (M₁ * l + (Cm + 1) * l + Cm) := by
      apply Finset.sum_le_sum
      intro i _
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul, abs_mul, pow_add]
      exact mul_le_mul (hrepr i) (bounded_height_abs (hB i j)) (abs_nonneg _) (by positivity)
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        pow_add S (M₁ * l + (Cm + 1) * l + Cm), mul_comm (d : ℝ)]
      exact mul_le_mul_of_nonneg_left ((show (d : ℝ) ≤ (d + 2 : ℕ) by exact_mod_cast Nat.le_add_right d 2).trans
        (hM₁ S hS)) (by positivity)

private theorem reduce_trajectory (k d Cm Cs : ℕ) (Cy : ℝ) (hCy : 0 ≤ Cy) :
    ∃ D : ℕ, ∀ {L : NilpotentLieGroup.{u,v}} {X : FilteredNilmanifold L k}
      (Λ : Subgroup L.G) (b : Module.Basis (Fin d) ℝ L.Algebra) (S N y : ℝ)
      (h : ℝ → L.G),
      2 ≤ S → S ≤ N → |y| ≤ Cy * N → GridDSpec.ControlledModel X Λ b (S ^ Cm) →
      X.IsAdapted h → CoefSpec.height k b 1 h ≤ N ^ Cs →
      ∃ γ : Λ, let g := fun t => h t * (γ : L.G)⁻¹
        X.IsAdapted g ∧ CoefSpec.height k b 1 g ≤ N ^ D ∧
        (∀ j, |b.repr (L.log (g y)) j| ≤ S ^ D) ∧
        (∀ j, |b.repr (L.log (γ : L.G)) j| ≤ N ^ D) := by
  obtain ⟨C, hC⟩ := reduce_point.{u,v} k d Cm
  obtain ⟨M, hM⟩ := fixed_le_pow Cy
  obtain ⟨P, hP⟩ := product_values.{u,v} k d Cm 1
    (max C (Cs + (M + 1) * k + (k + 1)))
  obtain ⟨Q, hQ⟩ := product_values.{u,v} k d Cm 1
    (max P (Cs + (k + 1) * k + (k + 1)))
  obtain ⟨I, hI⟩ := height_samples.{u,v} k
  refine ⟨C + P + Q + I, ?_⟩
  intro L X Λ b S N y h hS hSN hy hmodel ha hh
  have hN := hS.trans hSN
  have hN1 : 1 ≤ N := by linarith
  have hS1 : 1 ≤ S := by linarith
  have hA : S ^ Cm ≤ N ^ Cm := pow_le_pow_left₀ (by linarith) hSN _
  obtain ⟨γ, hγ⟩ := hC Λ b S hS hmodel (h y)
  let g (t : ℝ) := h t * (γ : L.G)⁻¹
  refine ⟨γ, ?_⟩
  have hg : X.IsAdapted g := (Word.adaptedGroup L k X.toFilteredLieGroup).2.1 _ _
    ha adapted_const
  have hγprod : γ.val = (g y)⁻¹ * h y := by simp [g]
  have hγN (l : Fin d) : |b.repr (L.log (γ : L.G)) l| ≤ N ^ P := by
    rw [hγprod]
    have hp := hP Λ b (S ^ Cm) N hN hA hmodel [ (g y)⁻¹, h y ] (by simpa) ?_ l
    · simpa using hp
    · intro x hx j
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · rw [log_inv, map_neg, Finsupp.neg_apply, abs_neg]
        exact (hγ j).trans ((pow_le_pow_left₀ (by linarith) hSN C).trans
          (pow_le_pow_right₀ hN1 (le_max_left _ _)))
      · apply (log_eval_bound (M + 1) ha hN hh ?_ j).trans
          (pow_le_pow_right₀ hN1 (le_max_right _ _))
        rw [pow_succ]
        exact hy.trans (mul_le_mul_of_nonneg_right (hM N hN) (by linarith))
  have hgheight : CoefSpec.height k b 1 g ≤ N ^ (Q + I) := by
    apply hI b g hg N hN Q
    intro i j
    have hq := hQ Λ b (S ^ Cm) N hN hA hmodel [h (i : ℕ), (γ : L.G)⁻¹] (by simpa) ?_ j
    · simpa [g] using hq
    · intro x hx l
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · apply (log_eval_bound (k + 1) ha hN hh ?_ l).trans
          (pow_le_pow_right₀ hN1 (le_max_right _ _))
        rw [abs_of_nonneg (Nat.cast_nonneg _)]
        exact (by exact_mod_cast i.isLt.le : (i.val : ℝ) ≤ (k + 1 : ℕ)).trans
          (nat_le_base_pow hN _)
      · rw [log_inv, map_neg, Finsupp.neg_apply, abs_neg]
        exact (hγN l).trans (pow_le_pow_right₀ hN1 (le_max_left _ _))
  exact ⟨hg, hgheight.trans (pow_le_pow_right₀ hN1 (by omega)),
    fun j => (hγ j).trans (pow_le_pow_right₀ hS1 (by omega)),
    fun j => (hγN j).trans (pow_le_pow_right₀ hN1 (by omega))⟩

private theorem transported_gap_bound (G : ComparisonGraph X d V E F) {R : V → ℝ}
    {r : ℝ} (hr : 1 ≤ r) (hN : 0 < scale G) (root : V) (e : E)
    (hv : 0 < R (G.incidence.src e)) (hw : 0 < R (G.incidence.dst e))
    (hlog : ∀ a, a = G.incidence.src e ∨ a = G.incidence.dst e →
      |Real.log (R a) + Real.log (position G a) - Real.log (position G root)| ≤
        F.discrepancy / F.lower / scale G * r) :
    |transportedGap G R e| ≤ (3 * (F.discrepancy / F.lower)) * r := by
  have ⟨hp, hq, _, _⟩ := label_bounds G e
  let ov := Real.log (R (G.incidence.src e)) + Real.log (position G (G.incidence.src e)) -
    Real.log (position G root)
  let ow := Real.log (R (G.incidence.dst e)) + Real.log (position G (G.incidence.dst e)) -
    Real.log (position G root)
  let edge := Real.log (labelRatio G.incidence e) + Real.log (position G (G.incidence.src e)) -
    Real.log (position G (G.incidence.dst e))
  have he := edge_log_discrepancy G hN e
  have heq : transportedGap G R e = scale G * (ov - ow - edge) := by
    unfold transportedGap ov ow edge labelRatio
    rw [Real.log_div (mul_pos hq hv).ne' (mul_pos hp hw).ne', Real.log_mul hq.ne' hv.ne',
      Real.log_mul hp.ne' hw.ne', Real.log_div hp.ne' hq.ne']
    ring
  rw [heq, abs_mul, abs_of_pos hN]
  have hsum : |ov - ow - edge| ≤
      (F.discrepancy / F.lower / scale G) * (3 * r) := by
    have hp₀ : 0 ≤ F.discrepancy / F.lower / scale G :=
      div_nonneg (div_nonneg F.discrepancy_pos.le F.lower_pos.le) hN.le
    calc
      _ ≤ |ov - ow| + |edge| := abs_sub _ _
      _ ≤ (|ov| + |ow|) + |edge| := add_le_add_left (abs_sub _ _) _
      _ ≤ _ := by
        have h₁ := hlog (G.incidence.src e) (Or.inl rfl)
        have h₂ := hlog (G.incidence.dst e) (Or.inr rfl)
        change |ov| ≤ _ at h₁
        change |ow| ≤ _ at h₂
        change |edge| ≤ _ at he
        nlinarith [mul_nonneg hp₀ (sub_nonneg.mpr hr)]
  exact (mul_le_mul_of_nonneg_left hsum hN.le).trans_eq (by field_simp)

theorem transport : transportStatement.{u,v,w,z} := by
  classical
  intro k d Cs Cm F Cball hCb
  let c := F.discrepancy / F.lower
  let U := F.upper / F.lower * Real.exp (c * Cball)
  let B₁ := F.upper * Real.exp (c * Cball) * c
  let K := 1 + U + (2 + 2 * B₁) + 3 * c
  have hu : 0 < F.upper := F.lower_pos.trans_le F.lower_le_upper
  have hc : 0 < c := div_pos F.discrepancy_pos F.lower_pos
  have hU : 0 < U := mul_pos (div_pos hu F.lower_pos) (Real.exp_pos _)
  have hB₁ : 0 < B₁ := mul_pos (mul_pos hu (Real.exp_pos _)) hc
  have hK : 1 ≤ K := by dsimp [K]; linarith
  let W₁ := U * k + B₁
  let Cwin := 2 * W₁ + F.discrepancy + k + 1
  have hCwin : 0 ≤ Cwin := by
    dsimp [Cwin, W₁]
    have := F.discrepancy_pos
    positivity
  obtain ⟨Dp, hp⟩ := path_error_values.{u,v,w,z} k d Cm F Cball Cwin hCb.le hCwin
  obtain ⟨Di, hi⟩ := height_samples.{u,v} k
  obtain ⟨M, hM⟩ := fixed_le_pow (Cwin * Cball)
  let De := (M + 1) * k + Cm * ((k + 1) * k) + (k + 1)
  obtain ⟨Da, ha⟩ := product_values.{u,v} k d Cm 2 (max Dp De)
  obtain ⟨Dr, hroot⟩ := reduce_trajectory.{u,v} k d Cm Cs F.upper hu.le
  let D := Dr + Dp + Da + Di
  refine ⟨K, hK, D, ?_⟩
  intro L V E _ _ X G J retained root r N S B y H hS hr hrS hsym hmodel hdiam T₁ edgeConstant hsplit he
  have hN : 0 < N := div_pos G.Y_pos G.windows.length_pos
  have hSN : S ≤ N := Real.log_le_self hN.le
  have hN1 : 1 ≤ N := by linarith
  have hS1 : 1 ≤ S := by linarith
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hrN : (r : ℝ) ≤ Cball * N := hrS.trans (mul_le_mul_of_nonneg_left hSN hCb.le)
  have hypos (a : V) : 0 < y a := (mul_pos F.lower_pos hN).trans_le (G.positions a).1
  let h (a : V) (t : ℝ) := T₁ a (H * t)
  have hh : X.IsAdapted (h root) := by
    simpa only [add_zero] using affine_adapted (T₁ root) (hsplit root).2.1 H 0
  obtain ⟨_, _, croot, hcroot, hrootpoly⟩ := hsplit root
  have hhheight : CoefSpec.height k G.basis 1 (h root) ≤ N ^ Cs :=
    log_coeff_height (hsplit root).1 croot hcroot hrootpoly
  obtain ⟨γ, hred, hredheight, hredcenter, hγ⟩ :=
    hroot G.lattice G.basis S N (y root) (h root) hS hSN
      (by simpa [abs_of_pos (hypos root)] using (G.positions root).2) hmodel hh hhheight
  let g (t : ℝ) := h root t * (γ : L.G)⁻¹
  have paths (a : V) (haB : a ∈ B) : ∃ (n : ℕ) (W : Walk G.incidence a root n),
      n ≤ r ∧ (a = root → W.ratio = 1) := by
    by_cases h : a = root
    · subst a
      exact ⟨0, .nil root, Nat.zero_le _, fun _ => rfl⟩
    · obtain ⟨n, hn, W, _⟩ := ball_walk G.incidence retained hsym root r a haB
      exact ⟨n, W, hn, fun e => (h e).elim⟩
  choose n W hnr hWr using paths
  have rootmem : root ∈ B :=
    ball_root_mem G.incidence retained root r
  let R (a : V) : ℝ := if haB : a ∈ B then (W a haB).ratio else 1
  let P (a : V) (t : ℝ) : L.G := if haB : a ∈ B then pathError G J (W a haB) t else 1
  let κ (a : V) : G.lattice :=
    if haB : a ∈ B then γ * pathConstant G edgeConstant (W a haB) else 1
  have hRg (a : V) (haB : a ∈ B) : 0 < R a ∧
      |Real.log (R a) + Real.log (y a) - Real.log (y root)| ≤ c / N * r := by
    obtain ⟨hpos, hlog⟩ := walk_log_discrepancy G hN (W a haB)
    have hnr' : (n a haB : ℝ) ≤ r := by exact_mod_cast hnr a haB
    simp only [R, dif_pos haB]
    exact ⟨hpos, hlog.trans (mul_le_mul_of_nonneg_left hnr' (by positivity))⟩
  have hgeo (a : V) (haB : a ∈ B) :
      U⁻¹ ≤ R a ∧ R a ≤ U ∧ |R a * y a - y root| ≤ B₁ * r ∧
        |y root / R a - y a| ≤ B₁ * r :=
    walk_geometry F Cball hCb.le hN (Nat.cast_nonneg _) hrN (hRg a haB).1
      (G.positions a) (G.positions root) (hRg a haB).2
  have hPa (a : V) (haB : a ∈ B) : X.IsAdapted (P a) := by
    rw [show P a = pathError G J (W a haB) by funext t; simp [P, haB]]
    exact path_error_adapted G J _
  have hPv (a : V) (haB : a ∈ B) (t : ℝ) (ht : |t - y a| ≤ Cwin * r) (j : Fin d) :
      |G.basis.repr (L.log (P a t)) j| ≤ S ^ Dp := by
    simp only [P, dif_pos haB]
    exact hp G J r hN hS hrS hmodel hdiam (W a haB) (hnr a haB) t ht j
  have hinterp (a : V) (haB : a ∈ B) (t : ℝ) :
      h a t = P a t * g (R a * t) * (κ a : L.G) := by
    have hstep := edge_identity_rescale G J T₁ edgeConstant he
    have hw := path_identity G J h edgeConstant hstep (W a haB) t
    simp only [R, P, κ, dif_pos haB]
    simpa [g, mul_assoc] using hw
  have hwin_ge : (k : ℝ) ≤ Cwin := by
    dsimp [Cwin, W₁]
    have := F.discrepancy_pos
    nlinarith
  have hsamples (a : V) (i : Fin (k + 1)) :
      |y a + (r : ℝ) * (i : ℕ) - y a| ≤ k * (r : ℝ) := by
    rw [add_sub_cancel_left, abs_of_nonneg (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_of_lt_succ i.isLt) (Nat.cast_nonneg _)
  let Av (e : E) (t : ℝ) := (t / R (G.incidence.dst e)) / labelRatio G.incidence e
  let Aw (e : E) (t : ℝ) := t / R (G.incidence.dst e)
  let A (e : E) (t : ℝ) :=
    (P (G.incidence.src e) (Av e t))⁻¹ * edgeError G J e (Av e t) *
      P (G.incidence.dst e) (Aw e t)
  refine ⟨γ, g, R, P, κ, A, fun _ => rfl, hred,
    hredheight.trans (pow_le_pow_right₀ hN1 (by dsimp [D]; omega)),
    fun j => (hredcenter j).trans (pow_le_pow_right₀ hS1 (by dsimp [D]; omega)),
    fun j => (hγ j).trans (pow_le_pow_right₀ hN1 (by dsimp [D]; omega)),
    by simpa [R, rootmem] using hWr root rootmem rfl, ?_, ?_, ?_⟩
  · intro a haB
    obtain ⟨hl, hu', hδ, hδ'⟩ := hgeo a haB
    have hUK : U ≤ K := by dsimp [K]; linarith
    have hBK : B₁ ≤ K := by dsimp [K]; linarith
    refine ⟨(inv_le_inv₀ (by linarith) hU |>.mpr hUK).trans hl, hu'.trans hUK,
      hδ.trans (mul_le_mul_of_nonneg_right hBK (Nat.cast_nonneg _)),
      hδ'.trans (mul_le_mul_of_nonneg_right hBK (Nat.cast_nonneg _)), hPa a haB, ?_,
      hinterp a haB⟩
    apply (hi G.basis _ (centered_adapted _ (hPa a haB) _ _) S hS Dp ?_).trans
      (pow_le_pow_right₀ hS1 (by dsimp [D]; omega))
    intro i j
    exact hPv a haB _ ((hsamples a i).trans
      (mul_le_mul_of_nonneg_right hwin_ge (Nat.cast_nonneg _))) j
  · intro x
    apply (separated_occupancy B y (fun a => y root / R a) B₁ r hB₁.le hr1 _ _ x).trans
      (mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) (Nat.cast_nonneg _))
    · exact G.windows.separated
    · exact fun a haB => (hgeo a haB).2.2.2
  · intro e heB
    let v := G.incidence.src e
    let w := G.incidence.dst e
    let s := transportedGap G R e
    change s = N * Real.log (((G.incidence.q e : ℝ) * (y root / R w)) /
        ((G.incidence.p e : ℝ) * (y root / R v))) ∧
      |s| ≤ K * r ∧ X.IsAdapted (A e) ∧ centeredHeight (k := k) G.basis (y root) r (A e) ≤ S ^ D ∧ _
    have hb : v ∈ B ∧ w ∈ B := by
      have h := (Finset.mem_inter.mp heB).2
      exact (Finset.mem_filter.mp h).2
    have hv := (hRg v hb.1).1
    have hw := (hRg w hb.2).1
    obtain ⟨hp₀, hq₀, hpT, hqT⟩ := label_bounds G e
    have hratio : 0 < labelRatio G.incidence e := div_pos hp₀ hq₀
    have hs : s = N * Real.log (((G.incidence.q e : ℝ) * (y root / R w)) /
        ((G.incidence.p e : ℝ) * (y root / R v))) := by
      change N * Real.log (((G.incidence.q e : ℝ) * R v) /
          ((G.incidence.p e : ℝ) * R w)) = _
      congr 2
      field_simp [ne_of_gt (hypos root), hp₀.ne', hv.ne', hw.ne']
    have hsbound := transported_gap_bound G hr1 hN root e hv hw (fun a h => by
      rcases h with rfl | rfl
      · exact (hRg v hb.1).2
      · exact (hRg w hb.2).2)
    have hvA : X.IsAdapted (fun t => P v (Av e t)) := by
      convert affine_adapted _ (hPa v hb.1) (1 / R w / labelRatio G.incidence e) 0 using 1
      funext t
      congr 1
      dsimp [Av, w]
      ring
    have hwA : X.IsAdapted (fun t => P w (Aw e t)) := by
      convert affine_adapted _ (hPa w hb.2) (1 / R w) 0 using 1
      funext t
      congr 1
      dsimp [Aw, w]
      ring
    have heA : X.IsAdapted (fun t => edgeError G J e (Av e t)) := by
      convert affine_adapted _ (edge_error_data G J e).1
        (1 / R w / labelRatio G.incidence e) 0 using 1
      funext t
      congr 1
      dsimp [Av, w]
      ring
    have hAa : X.IsAdapted (A e) := by
      have hg := Word.adaptedGroup L k X.toFilteredLieGroup
      exact hg.2.1 _ _ (hg.2.1 _ _ (hg.2.2 _ hvA) heA) hwA
    refine ⟨hs, hsbound.trans (mul_le_mul_of_nonneg_right (by dsimp [K]; linarith)
      (Nat.cast_nonneg _)), hAa, ?_, ?_⟩
    · apply (hi G.basis _ (centered_adapted _ hAa _ _) S hS Da ?_).trans
        (pow_le_pow_right₀ hS1 (by dsimp [D]; omega))
      intro i j
      let t := y root + (r : ℝ) * (i : ℕ)
      have ht : |t - y root| ≤ k * (r : ℝ) := hsamples root i
      have hwi : (R w)⁻¹ ≤ U := by
        simpa only [inv_inv] using inv_le_inv₀ hw (inv_pos.mpr hU) |>.mpr (hgeo w hb.2).1
      have htw : |Aw e t - y w| ≤ W₁ * r := by
        calc
          _ ≤ |(R w)⁻¹ * (t - y root)| + |y root / R w - y w| := by
            convert abs_add_le ((R w)⁻¹ * (t - y root)) (y root / R w - y w) using 2
            dsimp [Aw, w]
            ring
          _ ≤ U * (k * (r : ℝ)) + B₁ * r := by
            rw [abs_mul, abs_of_pos (inv_pos.mpr hw)]
            exact add_le_add (mul_le_mul hwi ht (abs_nonneg _) hU.le) (hgeo w hb.2).2.2.2
          _ = _ := by dsimp [W₁]; ring
      have hcmp := G.position_comparison e
      have hdist : |(G.incidence.q e : ℝ) / G.incidence.p e * y w - y v| ≤ F.discrepancy := by
        rw [show (G.incidence.q e : ℝ) / G.incidence.p e * y w - y v =
            -((G.incidence.p e : ℝ) * y v - (G.incidence.q e : ℝ) * y w) /
              G.incidence.p e by field_simp; ring,
          abs_div, abs_neg, abs_of_pos hp₀, div_le_iff₀ hp₀]
        exact hcmp.trans (mul_le_mul_of_nonneg_left hpT F.discrepancy_pos.le)
      have hq2 : (G.incidence.q e : ℝ) / G.incidence.p e ≤ 2 := by
        have hband := (G.comparison e).2.1.2.2
        rw [div_le_iff₀ hp₀]
        linarith
      have hqp0 : 0 < (G.incidence.q e : ℝ) / G.incidence.p e := div_pos hq₀ hp₀
      have htv : |Av e t - y v| ≤ Cwin * r := by
        calc
          _ ≤ |((G.incidence.q e : ℝ) / G.incidence.p e) * (Aw e t - y w)| +
              |((G.incidence.q e : ℝ) / G.incidence.p e) * y w - y v| := by
            convert abs_add_le (((G.incidence.q e : ℝ) / G.incidence.p e) * (Aw e t - y w))
                (((G.incidence.q e : ℝ) / G.incidence.p e) * y w - y v) using 2
            unfold Av labelRatio
            field_simp [hp₀.ne', hq₀.ne']
            <;> ring
          _ ≤ 2 * (W₁ * r) + F.discrepancy := by
            rw [abs_mul, abs_of_pos hqp0]
            exact add_le_add (mul_le_mul hq2 htw (abs_nonneg _) (by norm_num)) hdist
          _ ≤ Cwin * r := by
            dsimp [Cwin]
            have h := F.discrepancy_pos
            nlinarith [mul_nonneg h.le (sub_nonneg.mpr hr1), Nat.cast_nonneg (α := ℝ) k]
      have htw' : |Aw e t - y w| ≤ Cwin * r := htw.trans
        (mul_le_mul_of_nonneg_right (by
          dsimp [Cwin, W₁]
          have := F.discrepancy_pos
          nlinarith) (Nat.cast_nonneg _))
      have heT : |Av e t - y v| ≤ S ^ (M + 1) := by
        rw [pow_succ]
        exact htv.trans ((mul_le_mul_of_nonneg_left hrS hCwin).trans (by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (hM S hS) (by linarith)))
      have hval := ha G.lattice G.basis (S ^ Cm) S hS le_rfl hmodel
        [(P v (Av e t))⁻¹, edgeError G J e (Av e t), P w (Aw e t)]
        (by simpa using (show (3 : ℝ) ≤ S ^ 2 by nlinarith)) ?_ j
      · simpa [A, t, mul_assoc] using hval
      · intro x hx l
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · rw [log_inv, map_neg, Finsupp.neg_apply, abs_neg]
          exact (hPv v hb.1 _ htv l).trans (pow_le_pow_right₀ hS1 (le_max_left _ _))
        · exact (edge_error_eval G J hS Cm (M + 1) hdiam e heT l).trans
            (pow_le_pow_right₀ hS1 (le_max_right _ _))
        · exact (hPv w hb.2 _ htw' l).trans (pow_le_pow_right₀ hS1 (le_max_left _ _))
    · intro t
      have hhstep := edge_identity_rescale G J T₁ edgeConstant he e (Av e t)
      have haw : labelRatio G.incidence e * Av e t = Aw e t := by
        change labelRatio G.incidence e * ((t / R w) / labelRatio G.incidence e) = t / R w
        field_simp [hratio.ne']
      have hwarg : R w * Aw e t = t := by
        change R w * (t / R w) = t
        field_simp [hw.ne']
      have hvarg : R v * Av e t = Real.exp (s / N) * t := by
        change R v * ((t / R w) / ((G.incidence.p e : ℝ) / G.incidence.q e)) =
          Real.exp ((N * Real.log (((G.incidence.q e : ℝ) * R v) /
            ((G.incidence.p e : ℝ) * R w))) / N) * t
        rw [mul_div_cancel_left₀ _ hN.ne', Real.exp_log (div_pos (mul_pos hq₀ hv) (mul_pos hp₀ hw))]
        field_simp [hw.ne', hp₀.ne', hq₀.ne']
        <;> ring
      change h v (Av e t) =
        edgeError G J e (Av e t) * h w (labelRatio G.incidence e * Av e t) *
          (edgeConstant e : L.G) at hhstep
      rw [haw, hinterp v hb.1, hinterp w hb.2, hwarg, hvarg] at hhstep
      exact root_edge_identity hhstep

end

end LocalUniformity.Transport
