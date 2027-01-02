import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.D03.DiagonalWeight
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.DiagonalIdeal

noncomputable section
namespace IndexGeometry.AN10.DiagonalWeight
open HilbertTensor SchmidtModel DiagonalIdeal Filter InnerProductSpace
open scoped ENNReal Classical InnerProductSpace ComplexConjugate
universe u v w
variable {I : Type u} {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [CompleteSpace K]
set_option maxHeartbeats 210000

section
variable (M : K ≃ₗᵢ[ℂ] Scalar I) (a : I → ℝ)

omit [CompleteSpace K] in
lemma positive_diag (ha : ∀ p, 0 ≤ a p) : positiveSA (diag M a) := by
  constructor
  · intro x y
    constructor
    · intro h z w g
      rw [← M.inner_map_map w, ← M.inner_map_map z, lp.inner_eq_tsum, lp.inner_eq_tsum]
      apply tsum_congr
      intro p
      rw [g p, h p]
      simp [mul_assoc, mul_left_comm]
    · intro h p
      have e := h (M.symm (lp.single 2 p 1)) (M.symm (lp.single 2 p (a p : ℂ))) (by
        intro i
        by_cases hi : p = i <;> simp [lp.single_apply, hi])
      rw [← M.inner_map_map _ x, ← M.inner_map_map _ y, M.apply_symm_apply,
        M.apply_symm_apply, lp.inner_single_left, lp.inner_single_left] at e
      simpa [RCLike.inner_apply', mul_comm] using e.symm
  · intro x y h
    rw [← M.inner_map_map, lp.inner_eq_tsum, Complex.re_tsum (lp.summable_inner _ _)]
    apply tsum_nonneg
    intro p
    rw [h p, ← smul_eq_mul, inner_smul_right, Complex.re_ofReal_mul]
    exact mul_nonneg (ha p) (inner_self_nonneg (𝕜 := ℂ) (x := M x p))

omit [CompleteSpace K] in
lemma square_diag (ha : ∀ p, 0 ≤ a p) (x z : K) :
    diag M a x z ↔ ∃ y, diag M (fun p => Real.sqrt (a p)) x y ∧
      diag M (fun p => Real.sqrt (a p)) y z := by
  have sq (p : I) : (Real.sqrt (a p) : ℂ) * (Real.sqrt (a p) : ℂ) = a p := by
    exact_mod_cast Real.mul_self_sqrt (ha p)
  constructor
  · intro h
    let f := fun p => (Real.sqrt (a p) : ℂ) * M x p
    have hf : Memℓp f 2 := by
      rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
      have hs := (lp.summable_inner (𝕜 := ℂ) (M x) (M z)).norm
      convert hs using 1
      funext p
      simp only [f, h p, RCLike.inner_apply', norm_mul, mul_pow, Complex.norm_real,
        Real.norm_eq_abs, sq_abs, Real.sq_sqrt (ha p), abs_of_nonneg (ha p),
        RCLike.norm_conj, ENNReal.toReal_ofNat, Real.rpow_ofNat]
      ring
    refine ⟨M.symm ⟨f,hf⟩, fun p => by rw [M.apply_symm_apply], ?_⟩
    intro p
    rw [M.apply_symm_apply, h p]
    change _ = _ * ((Real.sqrt (a p) : ℂ) * M x p)
    rw [← mul_assoc, sq]
  · rintro ⟨y,h,g⟩ p
    rw [g p, h p, ← mul_assoc, sq]

lemma phase_norm (t r : ℝ) : ‖phase t r‖ = 1 := by
  simp [phase, Complex.norm_exp]

def rotate (t : ℝ) (x : K) : Scalar I :=
  ⟨fun i => phase t (a i) * M x i,
    (lp.memℓp (M x)).mono' (by intro i; simp [phase_norm])⟩

def evolution (t : ℝ) : K →L[ℂ] K :=
  LinearMap.mkContinuous
    (show K →ₗ[ℂ] K from
    { toFun := fun x => M.symm (rotate M a t x)
      map_add' := by
        intro x y
        rw [← map_add]
        apply congrArg M.symm
        apply lp.ext
        funext i
        change phase t (a i) * M (x+y) i = _ + _
        simp [rotate, mul_add]
      map_smul' := by
        intro c x
        simp only [RingHom.id_apply, ← map_smul]
        apply congrArg M.symm
        apply lp.ext
        funext i
        simp [rotate, mul_left_comm] })
    1 (by
      intro x
      change ‖M.symm (rotate M a t x)‖ ≤ _
      rw [M.symm.norm_map, one_mul, ← M.norm_map x]
      apply lp.norm_mono (by norm_num)
      intro i
      change ‖phase t (a i) * M x i‖ ≤ _
      simp [phase_norm])

omit [CompleteSpace K] in
lemma evolve (t : ℝ) (x : K) (p : I) :
    M (evolution M a t x) p = phase t (a p) * M x p := by
  change M (M.symm (rotate M a t x)) p = _
  rw [M.apply_symm_apply]
  rfl

lemma power_laws : powers M a (evolution M a) := by
  refine ⟨evolve M a, ?_, ?_, ?_⟩
  · apply ContinuousLinearMap.ext
    intro x
    apply M.injective
    apply lp.ext
    funext p
    rw [evolve]
    simp [phase]
  · intro s t
    apply ContinuousLinearMap.ext
    intro x
    apply M.injective
    apply lp.ext
    funext p
    rw [evolve, mul_apply_eq_comp, evolve, evolve]
    simp [phase, add_mul, Complex.exp_add, mul_assoc]
  · intro t
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_right ℂ
    intro y
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
      ← M.inner_map_map x, ← M.inner_map_map _ y, lp.inner_eq_tsum, lp.inner_eq_tsum]
    apply tsum_congr
    intro i
    rw [evolve, evolve]
    simp [phase, ← Complex.exp_conj, mul_assoc, mul_comm, mul_left_comm]
end

variable (b : HilbertBasis I ℂ K) (d : I → ℝ)

def matrix : HS I K ≃ₗᵢ[ℂ] Scalar (I × I) :=
  LinearIsometryEquiv.ofSurjective (coords b) (onto b)

lemma coeff (X : HS I K) (j i : I) :
    matrix b X (j,i) = ⟪b i, X j⟫_ℂ := by
  rw [← col b X]
  exact entry b X j i

lemma jcoeff (Y : HS I K) (j i : I) :
    matrix b (conjugation b Y) (j,i) = ⟪Y i, b j⟫_ℂ := by
  change coords b _ _ = _
  rw [entry, J_eq, ContinuousLinearMap.adjoint_inner_right, col]

lemma graph_iff (hd : ∀ j, 0 < d j) (X Y : HS I K) :
    (X,Y) ∈ initial b d ↔
      (∃ A : K →L[ℂ] K, ∀ j, X j = (Real.sqrt (d j) : ℂ) • A (b j)) ∧
      diag (matrix b) (fun p => Real.sqrt (ratio d p)) X (conjugation b Y) := by
  have aux (A : K →L[ℂ] K) (hx : ∀ j, X j = (Real.sqrt (d j) : ℂ) • A (b j))
      (j i : I) :
      (Real.sqrt (ratio d (j,i)) : ℂ) * matrix b X (j,i) =
      ⟪(Real.sqrt (d i) : ℂ) • (star A) (b i), b j⟫_ℂ := by
    rw [coeff, hx, inner_smul_right, inner_smul_left, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_left, ratio, Real.sqrt_div (hd i).le,
      Complex.ofReal_div, Complex.conj_ofReal, ← mul_assoc, div_mul_cancel₀]
    exact_mod_cast (Real.sqrt_pos.mpr (hd j)).ne'
  constructor
  · rintro ⟨A,hx,hy⟩
    refine ⟨⟨A,hx⟩, ?_⟩
    rintro ⟨j,i⟩
    rw [jcoeff, aux A hx, show Y i = _ from hy i]
  · rintro ⟨⟨A,hx⟩,g⟩
    refine ⟨A,hx,fun i => ?_⟩
    apply b.repr.injective
    apply lp.ext
    funext j
    have e := g (j,i)
    rw [jcoeff, aux A hx] at e
    rw [b.repr_apply_apply, b.repr_apply_apply, ← inner_conj_symm, e, inner_conj_symm]

def trunc {α : Type u} [DecidableEq α] (s : Finset α) (x : Scalar α) : Scalar α :=
  ∑ i ∈ s, lp.single 2 i (x i)

lemma trunc_eval {α : Type u} [DecidableEq α] (s : Finset α) (x : Scalar α) (p : α) :
    trunc s x p = if p ∈ s then x p else 0 := by
  let E := lp.evalCLM ℂ (fun _ : α => ℂ) 2 p
  change E (∑ i ∈ s, lp.single 2 i (x i)) = _
  rw [map_sum]
  by_cases h : p ∈ s
  · rw [Finset.sum_eq_single_of_mem p h, ite_eq_left h]
    · change (lp.single 2 p (x p) : Scalar α) p = _
      rw [lp.single_apply_self]
    · intro i _ hi
      change (lp.single 2 i (x i) : Scalar α) p = _
      rw [lp.single_apply_ne _ _ _ (Ne.symm hi)]
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro i hi
    change (lp.single 2 i (x i) : Scalar α) p = _
    rw [lp.single_apply_ne _ _ _ (show p ≠ i by rintro rfl; contradiction)]

lemma finite_columns (hd : ∀ j, 0 < d j) (s : Finset (I × I)) (X : HS I K)
    (h : ∀ p, p ∉ s → matrix b X p = 0) :
    ∃ A : K →L[ℂ] K, ∀ j, X j = (Real.sqrt (d j) : ℂ) • A (b j) := by
  let F := s.image Prod.fst
  let T := fun j => rankOne ℂ ((Real.sqrt (d j) : ℂ)⁻¹ • X j) (b j)
  refine ⟨∑ j ∈ F, T j, fun j => ?_⟩
  rw [sum_apply]
  have off (i : I) (hi : i ≠ j) : T i (b j) = 0 := by
    simp [T, rankOne_apply, orthonormal_iff_ite.mp b.orthonormal, hi]
  by_cases hj : j ∈ F
  · rw [Finset.sum_eq_single_of_mem j hj (fun i _ hi => off i hi)]
    have hn : (Real.sqrt (d j) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (hd j)).ne'
    simp [T, rankOne_apply, b.orthonormal.norm_eq_one, smul_inv_smul₀ hn]
  · rw [Finset.sum_eq_zero (fun i hi => off i (by rintro rfl; contradiction)), smul_zero]
    apply b.repr.injective
    apply lp.ext
    funext i
    rw [b.repr_apply_apply, ← coeff, h (j,i) (fun hi => hj (Finset.mem_image_of_mem _ hi))]
    simp

lemma closure_graph (hd : ∀ j, 0 < d j) (X Y : HS I K) :
    (X,Y) ∈ closure (initial b d) ↔
      diag (matrix b) (fun p => Real.sqrt (ratio d p)) X (conjugation b Y) := by
  let M := matrix b
  let J := conjugation b
  constructor
  · intro h p
    let E := lp.evalCLM ℂ (fun _ : I × I => ℂ) 2 p
    let r := (Real.sqrt (ratio d p) : ℂ)
    have hc : IsClosed {P : HS I K × HS I K | E (M (J P.2)) = r * E (M P.1)} :=
      isClosed_eq (E.continuous.comp (M.continuous.comp (J.continuous.comp continuous_snd)))
        (continuous_const.mul (E.continuous.comp (M.continuous.comp continuous_fst)))
    have sub : initial b d ⊆ {P : HS I K × HS I K | E (M (J P.2)) = r * E (M P.1)} := by
      rintro ⟨A,B⟩ hp
      exact ((graph_iff b d hd A B).mp hp).2 p
    have he := closure_minimal sub hc h
    exact he
  · intro h
    have lim (Z : HS I K) :
        Tendsto (fun s => M.symm (trunc s (M Z))) atTop (nhds Z) := by
      simpa only [Function.comp_def, M.symm_apply_apply] using
        (M.symm.continuous.tendsto (M Z)).comp
          (show Tendsto (fun s => trunc s (M Z)) atTop (nhds (M Z)) from
            lp.hasSum_single ENNReal.ofNat_ne_top (M Z))
    have ly := (J.continuous.tendsto (J Y)).comp (lim (J Y))
    rw [show J (J Y) = Y from JJ b Y] at ly
    apply mem_closure_of_tendsto ((lim X).prodMk_nhds ly)
    apply Eventually.of_forall
    intro s
    change (M.symm (trunc s (M X)), J (M.symm (trunc s (M (J Y))))) ∈ initial b d
    rw [graph_iff b d hd]
    constructor
    · apply finite_columns b d hd s
      intro p hp
      change M (M.symm _) p = _
      rw [M.apply_symm_apply, trunc_eval, ite_eq_right hp]
    · intro p
      change M (conjugation b (conjugation b _)) p = _ * M (M.symm _) p
      rw [JJ, M.apply_symm_apply, M.apply_symm_apply, trunc_eval, trunc_eval]
      split
      · exact h p
      · simp

omit [CompleteSpace K] in
lemma eigen (t : ℝ) (j : I) :
    evolution b.repr d t (b j) = phase t (d j) • b j := by
  apply b.repr.injective
  apply lp.ext
  funext i
  rw [evolve, map_smul, b.repr_self]
  by_cases h : j = i <;> simp [lp.single_apply, h]

lemma implement (hd : ∀ j, 0 < d j) (t : ℝ) (X : HS I K) :
    op b (evolution (matrix b) (ratio d) t X) =
      evolution b.repr d t * op b X * evolution b.repr d (-t) := by
  apply basis_ext b
  intro j
  apply b.repr.injective
  apply lp.ext
  funext i
  rw [b.repr_apply_apply, col, ← coeff, evolve, mul_apply_eq_comp, mul_apply_eq_comp,
    eigen, map_smul, map_smul, map_smul, lp.coeFn_smul, Pi.smul_apply, evolve,
    b.repr_apply_apply, col, coeff]
  unfold phase
  rw [ratio, Real.log_div (hd i).ne' (hd j).ne', mul_sub, Complex.ofReal_sub, sub_mul,
    sub_eq_add_neg, Complex.exp_add, neg_mul, Complex.ofReal_neg, neg_mul, smul_eq_mul]
  ring

lemma cancel {U : ℝ → K →L[ℂ] K} {M : K ≃ₗᵢ[ℂ] Scalar I} {a : I → ℝ}
    (h : powers M a U) (t : ℝ) : U (-t) * U t = 1 := by
  rw [← h.2.2.1, neg_add_cancel, h.2.1]

lemma cancel' {U : ℝ → K →L[ℂ] K} {M : K ≃ₗᵢ[ℂ] Scalar I} {a : I → ℝ}
    (h : powers M a U) (t : ℝ) : U t * U (-t) = 1 := by
  rw [← h.2.2.1, add_neg_cancel, h.2.1]

lemma action [Nontrivial K] (hd : ∀ j, 0 < d j) (t : ℝ) (A : K →L[ℂ] K) :
    let V := evolution (matrix b) (ratio d)
    let U := evolution b.repr d
    V t * left b A * V (-t) = left b (U t * A * U (-t)) := by
  intro V U
  apply ContinuousLinearMap.ext
  intro X
  apply inj b
  change op b (evolution (matrix b) (ratio d) t
    (left b A (evolution (matrix b) (ratio d) (-t) X))) = _
  rw [implement b d hd, L_eq, L_eq, implement b d hd, neg_neg]
  change U t * (A * (U (-t) * op b X * U t)) * U (-t) = U t * A * U (-t) * op b X
  simp only [mul_assoc, show U t * U (-t) = 1 from cancel' (power_laws b.repr d) t, mul_one]

lemma agreement (hd : ∀ j, 0 < d j) : initialAgreement b d := by
  intro N Λ hn hl X Y
  have memN (A : K →L[ℂ] K) (Z : HS I K)
      (h : ∀ j, Z j = (Real.sqrt (d j) : ℂ) • A (b j)) : A ∈ N := by
    rw [hn, ← mem_ideal b d hd]
    change Memℓp (columns b d A) 2
    rw [show columns b d A = ⇑Z from (funext h).symm]
    exact lp.memℓp Z
  constructor
  · rintro ⟨A,hx,hy⟩
    refine ⟨⟨A,memN A X hx⟩, ⟨star A,memN _ Y hy⟩, rfl, ?_, ?_⟩
    · exact lp.ext (funext fun j => (hl _ j).trans (hx j).symm)
    · exact lp.ext (funext fun j => (hl _ j).trans (hy j).symm)
  · rintro ⟨A,B,hB,rfl,rfl⟩
    refine ⟨A.val,hl A,?_⟩
    rw [← hB]
    exact hl B

theorem result : Spec.result.{u,v,w} := by
  refine ⟨laws, realization, ?_⟩
  intro I K _ _ _ _ _ b d hd
  have hr (p : I × I) : 0 ≤ ratio d p := (div_pos (hd p.2) (hd p.1)).le
  let U := evolution b.repr d
  have hu : powers b.repr d U := power_laws _ _
  refine ⟨matrix b, conjugation b, left b, U, evolution (matrix b) (ratio d),
    fun X i j => entry b X j i, J_eq b, JJ b, L_eq b, commutes b,
    positive_diag b.repr d (fun j => (hd j).le), agreement b d hd,
    closure_graph b d hd, positive_diag _ _ (fun p => Real.sqrt_nonneg _),
    positive_diag _ _ hr, square_diag _ _ hr, hu, power_laws _ _, implement b d hd,
    action b d hd, ?_⟩
  intro I' _ c e he
  let W := evolution c.repr e
  have hw : powers c.repr e W := power_laws _ _
  have cu (t : ℝ) (A : K →L[ℂ] K) : U (-t) * (U t * A) = A := by
    rw [← mul_assoc, cancel hu, one_mul]
  have cw (t : ℝ) (A : K →L[ℂ] K) : W (-t) * (W t * A) = A := by
    rw [← mul_assoc, cancel hw, one_mul]
  refine ⟨W, hw, ?_, ?_, ?_⟩
  · intro t
    simp only [star_mul, hu.2.2.2, hw.2.2.2, neg_neg, mul_assoc, cw, cu,
      cancel' hu, cancel' hw]
    exact ⟨trivial,trivial⟩
  · intro s t
    dsimp only
    rw [hw.2.2.1, neg_add_rev, hu.2.2.1 (-t) (-s)]
    simp only [mul_assoc, cu]
  · intro t A
    simp only [star_mul, hu.2.2.2, hw.2.2.2, neg_neg, mul_assoc, cu]

end IndexGeometry.AN10.DiagonalWeight
