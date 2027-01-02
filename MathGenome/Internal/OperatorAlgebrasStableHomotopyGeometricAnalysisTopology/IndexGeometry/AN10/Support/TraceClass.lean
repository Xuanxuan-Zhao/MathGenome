import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.TraceClass

noncomputable section
namespace IndexGeometry.AN10.TraceClass
open ExpandedFA.TraceIdeals TraceClassDefinitions TraceNormIdeal
open Filter Topology
universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem dist_op (s t : S₁ H) : dist s t = traceNorm (op s - op t) := dist_eq_norm s t

instance : CompleteSpace (S₁ H) := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro s hs
  obtain ⟨L,hL,h⟩ := TraceClassFactorization.trace_norm_complete ℂ H H (fun n => op (s n))
    (fun n => mem (s n)) (by
      have h := Metric.cauchySeq_iff.mp hs
      simp only [dist_op] at h
      exact h)
  refine ⟨⟨L,hL⟩, Metric.tendsto_atTop.mpr ?_⟩
  intro ε hε
  obtain ⟨N,hN⟩ := h ε hε
  exact ⟨N, fun n hn => lt_of_eq_of_lt (dist_op (s n) (⟨L,hL⟩ : S₁ H)) (hN n hn)⟩

theorem banach : Spec.banach.{u} := by
  intro H _ _ _
  refine ⟨inferInstance, fun s => ⟨rfl, opNorm_le_traceNorm _ (mem s)⟩, ?_⟩
  intro s
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨F,hf,hF,_,h⟩ := finite_rank_dense ℂ H H _ (mem s) ε hε
  refine ⟨⟨F,hF⟩, hf, ?_⟩
  apply lt_of_eq_of_lt (dist_op s (⟨F,hF⟩ : S₁ H))
  exact h

theorem estimates : Spec.estimates.{u} := by
  intro H _ _ _ s A B
  obtain ⟨h,k⟩ := two_sided_ideal ℂ H H H H _ A B (mem s)
  obtain ⟨a,b,c⟩ := TraceBasisCyclicity.rectangular_cyclicity ℂ H H (op s) A (.inl (mem s))
  refine ⟨h,k,a,b,c,trace_bound ℂ H _ (mem s), (trace_bound ℂ H _ a).trans ?_⟩
  have ht := (two_sided_ideal ℂ H H H H _ A (1 : H →L[ℂ] H) (mem s)).2
  change traceNorm (A * (op s * 1)) ≤ ‖A‖ * ‖s‖ * ‖(1 : H →L[ℂ] H)‖ at ht
  rw [mul_one] at ht
  exact ht.trans (mul_le_of_le_one_right (by positivity) ContinuousLinearMap.norm_id_le)

theorem rankFormula : Spec.rankFormula.{u} := by
  intro H _ _ _ x y A
  constructor
  · apply le_antisymm
    · refine (traceClass_of_finite_family_bound _ (mem (theta x y)).1 (‖x‖ * ‖y‖) ?_).2
      intro n a b ha hb
      change ∑ i, ‖inner ℂ (a i) (inner ℂ y (b i) • x)‖ ≤ _
      simp only [inner_smul_right, norm_mul, norm_inner_symm y, mul_comm ‖inner ℂ _ y‖]
      apply (Real.sum_mul_le_sqrt_mul_sqrt _ (fun i => ‖inner ℂ (a i) x‖)
        (fun i => ‖inner ℂ (b i) y‖)).trans
      exact mul_le_mul (Real.sqrt_le_iff.mpr ⟨norm_nonneg _, ha.sum_inner_products_le x⟩)
        (Real.sqrt_le_iff.mpr ⟨norm_nonneg _, hb.sum_inner_products_le y⟩)
        (Real.sqrt_nonneg _) (norm_nonneg _)
    · exact (InnerProductSpace.norm_rankOne (𝕜 := ℂ) x y).symm.le.trans
        (opNorm_le_traceNorm _ (mem (theta x y)))
  · have e : A * op (theta x y) = rankOne (𝕜 := ℂ) (A x) y := by
      ext z
      exact map_smul A (inner ℂ y z) x
    rw [e]
    exact rankOne_trace ℂ H _ _

def inclusion : S₁ H →L[ℂ] (H →L[ℂ] H) :=
  LinearMap.mkContinuous
    ({ toFun := op, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
      S₁ H →ₗ[ℂ] (H →L[ℂ] H)) 1 (fun s => by
        rw [one_mul]
        exact opNorm_le_traceNorm _ (mem s))

def pairing (A : H →L[ℂ] H) : S₁ H →L[ℂ] ℂ := by
  let b := TraceClassDefinitions.Spec.chosenBasis (𝕜 := ℂ) (H := H)
  have diag (s : S₁ H) := (diagonal_trace ℂ H (A * op s)
    (estimates H s A A).2.2.1 _ b).2
  refine LinearMap.mkContinuous
    ({ toFun := fun s => trace (A * op s), map_add' := ?_, map_smul' := ?_ } :
      S₁ H →ₗ[ℂ] ℂ) ‖A‖ (fun s => (estimates H s A A).2.2.2.2.2.2)
  · intro s t
    apply (diag (s+t)).unique
    change HasSum (fun i => inner ℂ (b i) ((A * (op s + op t)) (b i))) _
    simpa only [mul_add, add_apply, inner_add_right] using
      (diag s).add (diag t)
  · intro c s
    apply (diag (c • s)).unique
    change HasSum (fun i => inner ℂ (b i) ((A * (c • op s)) (b i))) (c • _)
    simpa only [mul_smul_comm, smul_apply, inner_smul_right, smul_eq_mul]
      using (diag s).const_smul c

private theorem sumTheta {ι : Type*} (x y : ι → H)
    (hx : Summable fun i => ‖x i‖ ^ 2) (hy : Summable fun i => ‖y i‖ ^ 2) :
    Summable fun i => theta (x i) (y i) := by
  apply Summable.of_norm
  apply Summable.of_nonneg_of_le (fun i => norm_nonneg _) _ (hx.add hy)
  intro i
  rw [(rankFormula H _ _ 0).1]
  nlinarith [sq_nonneg (‖x i‖ - ‖y i‖)]

theorem convergence : Spec.convergence.{u} := by
  intro H _ _ _ x y hx hy
  have h := (sumTheta x y hx hy).hasSum
  refine ⟨_,h,fun A => ?_⟩
  have e : (pairing A) ∘ (fun i => theta (x i) (y i)) =
      fun i => inner ℂ (y i) (A (x i)) := funext fun i => (rankFormula H _ _ A).2
  rw [← e]
  exact h.map (pairing A) (pairing A).continuous

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
private theorem pad {ι : Type*} (e : ι → ℕ) (he : Function.Injective e)
    (x : ι → H) (hx : Summable fun i => ‖x i‖ ^ 2) :
    Square (Function.extend e x 0) := by
  unfold Square
  apply (he.summable_iff ?_).mp
  · simpa only [Function.comp_def, he.extend_apply] using hx
  · intro n hn
    simp [Function.extend_apply' (f := e) x (0 : ℕ → H) n hn]

theorem expansion : Spec.expansion.{u} := by
  intro H _ _ _ s
  obtain ⟨S⟩ := ExpandedFA.CompactSpectral.SingularExpansion.compact_singular_system
    ℂ H H (op s) (mem s).1
  let c (i : S.Index) : ℂ := ↑(Real.sqrt (S.sigma i))
  let x (i : S.Index) := c i • S.leftVector i
  let y (i : S.Index) := c i • S.rightVector i
  have hs := (singularSystem_sum ℂ H H _ (mem s) S).1
  have hx : Summable fun i => ‖x i‖ ^ 2 := by
    apply hs.congr
    intro i
    simp [x,c,norm_smul,S.left_orthonormal.norm_eq_one,Real.sq_sqrt (S.positive i).le]
  have hy : Summable fun i => ‖y i‖ ^ 2 := by
    apply hs.congr
    intro i
    simp [y,c,norm_smul,S.right_orthonormal.norm_eq_one,Real.sq_sqrt (S.positive i).le]
  obtain ⟨t, ht⟩ := sumTheta x y hx hy
  have eq : t = s := by
    apply ext
    ext z
    let ev := (ContinuousLinearMap.apply ℂ H z).comp (inclusion (H := H))
    apply (ht.map ev ev.continuous).unique
    apply (S.expansion z).congr_fun
    intro i
    change inner ℂ (y i) z • x i = _
    dsimp only [x,y,c]
    rw [inner_smul_left, Complex.conj_ofReal, smul_smul, mul_right_comm,
      ← Complex.ofReal_mul, Real.mul_self_sqrt (S.positive i).le]
    rfl
  subst t
  have := S.countable
  obtain ⟨e,he⟩ := Countable.exists_injective_nat S.Index
  refine ⟨Function.extend e x 0, Function.extend e y 0, pad e he x hx, pad e he y hy, ?_⟩
  apply (he.hasSum_iff ?_).mp
  · simpa only [Function.comp_def, he.extend_apply] using ht
  · intro n hn
    rw [Function.extend_apply' (f := e) x (0 : ℕ → H) n hn]
    apply norm_eq_zero.mp
    rw [(rankFormula H _ _ 0).1, Pi.zero_apply, norm_zero, zero_mul]

theorem diagonal : Spec.diagonal.{u} := by
  intro H _ _ _ x hx
  obtain ⟨s,hs,_⟩ := convergence H x x hx hx
  refine ⟨s,hs,?_⟩
  let F := fun i => op (theta (x i) (x i))
  have h : HasSum F (op s) := hs.map inclusion inclusion.continuous
  have hp (t : Finset ℕ) : (∑ i ∈ t, F i).IsPositive :=
    ContinuousLinearMap.isPositive_sum t fun i _ =>
      InnerProductSpace.isPositive_rankOne_self (𝕜 := ℂ) (x i)
  rw [ContinuousLinearMap.isPositive_iff_complex]
  intro z
  have ht : Tendsto (fun t : Finset ℕ => ∑ i ∈ t, F i) atTop (𝓝 (op s)) := h
  have lim := ((ContinuousLinearMap.apply ℂ H z).continuous.tendsto (op s)).comp ht
  have hl := lim.inner (𝕜 := ℂ) (tendsto_const_nhds (x := z))
  have hr := Complex.continuous_re.continuousAt.tendsto.comp hl
  have hq (t : Finset ℕ) := ((ContinuousLinearMap.isPositive_iff_complex _).mp (hp t)) z
  exact ⟨tendsto_nhds_unique_of_eventuallyEq
    (Complex.continuous_ofReal.continuousAt.tendsto.comp hr) hl
    (Eventually.of_forall fun t => (hq t).1),
    ge_of_tendsto hr (Eventually.of_forall fun t => (hq t).2)⟩

end IndexGeometry.AN10.TraceClass
