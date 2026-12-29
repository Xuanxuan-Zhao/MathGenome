import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.PhaseConversion
import Mathlib.Analysis.Matrix.Spectrum

noncomputable section
open scoped Real ContDiff Topology Matrix
open Matrix QuadraticForm
namespace JointExpansions.AN19.Conversion
set_option maxHeartbeats 1000000
variable {m k N : ℕ}

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

private lemma equivCongr (A P : Matrix ι ι ℝ) (hp : IsUnit P) :
    QuadraticMap.Equivalent (Pᵀ * A * P).toQuadraticForm' A.toQuadraticForm' := by
  refine ⟨⟨P.toLinearEquiv' hp.invertible, ?_⟩⟩
  intro x
  change A.toQuadraticForm' (P *ᵥ x) = _
  simp only [Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply,
    Matrix.toLinearMap₂'_apply', ← mulVec_mulVec]
  rw [dotProduct_mulVec x Pᵀ, vecMul_transpose]

private lemma inertia {A : Matrix (Idx k N) (Idx k N) ℝ} (ha : A.IsHermitian) :
    sig A = (sigPos A.toQuadraticForm' : ℤ) - sigNeg A.toQuadraticForm' := by
  let U := ha.eigenvectorUnitary
  have hu : IsUnit (star U.val) := by
    exact ⟨⟨_, U.val, U.property.1, U.property.2⟩, rfl⟩
  have he : A = (star U.val)ᵀ * diagonal ha.eigenvalues *
      star U.val := by
    simpa [Unitary.conjStarAlgAut_apply, U, Matrix.star_eq_conjTranspose] using ha.spectral_theorem
  have eqv : QuadraticMap.Equivalent A.toQuadraticForm'
      (QuadraticMap.weightedSumSquares ℝ ha.eigenvalues) := by
    have hd : (diagonal ha.eigenvalues).toQuadraticForm' =
        QuadraticMap.weightedSumSquares ℝ ha.eigenvalues := by
      ext x
      simp only [Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply,
        Matrix.toLinearMap₂'_apply', QuadraticMap.weightedSumSquares_apply,
        dotProduct, mulVec_diagonal, smul_eq_mul]
      apply Finset.sum_congr rfl
      intros
      ring
    rw [← hd]
    have h := equivCongr (diagonal ha.eigenvalues) _ hu
    rw [← he] at h
    exact h
  rw [sigPos_of_equiv_weightedSumSquares eqv, sigNeg_of_equiv_weightedSumSquares eqv]
  simp only [sig, AN15.hessianSignature, charpoly_reindex, ha.roots_charpoly_eq_eigenvalues,
    Multiset.countP_map, Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq,
    Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
  rfl
end

variable {φ : Space m k N → ℝ} {q : Space m k N}

private lemma herm (h : ContDiffAt ℝ ∞ φ q) : (H φ q).IsHermitian := by
  apply isHermitian_iff_isSymm.mpr
  ext i j
  exact h.isSymmSndFDerivAt (by simp) _ _

private lemma dpart (h : ContDiffAt ℝ ∞ φ q) (i : Idx k N) :
    HasFDerivAt (partialsJ φ i) ((AN15.hess φ q).flip (axis i)) q := by
  have hd := (h.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have ht := hd.hasFDerivAt.clm_apply
    (hasFDerivAt_const (𝕜 := ℝ) (axis (m := m) i) q)
  simp at ht
  exact ht

private lemma jac_det (h : ContDiffAt ℝ ∞ φ q) : (jac φ q).det = (H φ q).det := by
  unfold jac
  erw [det_fromBlocks_zero₁₂, det_one, one_mul]
  simp only [(dpart h _).fderiv]
  rfl

private lemma block (B : Matrix (Fin k) (Fin k) ℝ)
    (ha : (fromBlocks (0 : Matrix (Fin k) (Fin k) ℝ) 1 1 B).IsHermitian) :
    |(fromBlocks (0 : Matrix (Fin k) (Fin k) ℝ) 1 1 B).det| = 1 ∧ sig (fromBlocks (0 : Matrix (Fin k) (Fin k) ℝ) 1 1 B) = 0 := by
  have hb : Bᵀ = B := by
    ext i j
    exact congrFun (congrFun (isHermitian_iff_isSymm.mp ha).eq (.inr i)) (.inr j)
  constructor
  · let W : Matrix (Idx k k) (Idx k k) ℝ := fromBlocks 0 1 1 0
    have hw : W * W = 1 := by simp [W, fromBlocks_multiply, fromBlocks_one]
    have hw' : |W.det| = 1 := by
      have e := congrArg Matrix.det hw
      rw [det_mul, det_one, ← sq] at e
      rw [← Real.sqrt_sq_eq_abs, e, Real.sqrt_one]
    have e : (fromBlocks (0 : Matrix (Fin k) (Fin k) ℝ) 1 1 B * W).det = 1 := by
      simp [W, fromBlocks_multiply]
    simpa [det_mul, abs_mul, hw'] using congrArg abs e
  · let P : Matrix (Idx k k) (Idx k k) ℝ := fromBlocks (-1) (-B) 0 1
    have hp : IsUnit P := by
      rw [isUnit_iff_isUnit_det]
      simp [P, det_neg]
    have e := equivCongr (fromBlocks (0 : Matrix (Fin k) (Fin k) ℝ) 1 1 B) P hp
    have eq : Pᵀ * fromBlocks (0 : Matrix (Fin k) (Fin k) ℝ) 1 1 B * P = -fromBlocks (0 : Matrix (Fin k) (Fin k) ℝ) 1 1 B := by
      simp [P, fromBlocks_transpose, fromBlocks_multiply, hb, fromBlocks_neg]
    rw [eq] at e
    have en : (-fromBlocks (0 : Matrix (Fin k) (Fin k) ℝ) 1 1 B).toQuadraticForm' =
        -(fromBlocks (0 : Matrix (Fin k) (Fin k) ℝ) 1 1 B).toQuadraticForm' := by
      ext x
      simp [Matrix.toQuadraticForm']
    rw [en] at e
    rw [inertia ha, sigNeg, e.sigPos_eq, sub_self]


theorem mixedPhase_conditional : Expected.mixedPhase := by
  intro m k S q hs
  have hv : ContDiffAt ℝ ∞ (fun x : Space m k k => (x.1.1,x.2)) q := by fun_prop
  have h : ContDiffAt ℝ ∞ (mixed S) q :=
    ((contDiffAt_id.fst.snd).inner ℝ contDiffAt_id.snd).add (hs.comp q hv)
  have row (i : Fin k) (j : Idx k k) :
      H (mixed S) q (.inl i) j = inner ℝ (EuclideanSpace.single i 1) (axis (m := m) j).2 := by
    have he : partialsJ (mixed S) (.inl i) =ᶠ[𝓝 q]
        fun x => inner ℝ (EuclideanSpace.single i 1) x.2 := by
      filter_upwards [hv.continuousAt.eventually
        ((hs.of_le (show 1 ≤ (∞ : ℕ∞ω) by simp)).eventually (by simp))] with x hx
      have hd := hasFDerivAt_id (𝕜 := ℝ) x
      have hf := (hd.fst.snd.inner ℝ hd.snd).add
        ((hx.differentiableAt one_ne_zero).hasFDerivAt.comp x (hd.fst.fst.prodMk hd.snd))
      change HasFDerivAt (mixed S) _ x at hf
      simp [partialsJ, hf.fderiv, axis, fderivInnerCLM_apply]
      exact map_zero (fderiv ℝ S (x.1.1,x.2))
    have hd := (hasFDerivAt_const (𝕜 := ℝ) (EuclideanSpace.single i (1 : ℝ)) q).inner ℝ
      (hasFDerivAt_id (𝕜 := ℝ) q).snd
    have e := (dpart h (.inl i)).unique (hd.congr_of_eventuallyEq he)
    change ((AN15.hess (mixed S) q).flip (axis (.inl i))) (axis j) = _
    rw [e]
    simp [fderivInnerCLM_apply]
  let B : Matrix (Fin k) (Fin k) ℝ := fun i j => H (mixed S) q (.inr i) (.inr j)
  have eh : H (mixed S) q = fromBlocks (0 : Matrix (Fin k) (Fin k) ℝ) 1 1 B := by
    ext (i|i) (j|j)
    · simp [row, axis]
    · simp [row, axis, EuclideanSpace.inner_single_left, one_apply]
    · rw [(isHermitian_iff_isSymm.mp (herm h)).apply]
      simp [row, axis, EuclideanSpace.inner_single_left, one_apply, eq_comm]
    · rfl
  have ha := herm h
  rw [eh] at ha
  obtain ⟨hd,hz⟩ := block B ha
  simp [transition, density, jac_det h, eh, hd, hz]

private def weight (R : ℝ) : Idx k N → ℝ := Sum.elim (fun _ => 1) (fun _ => R)

private lemma scaleH {Ω : Set (Space m k N)} (h : IsPhase Ω φ) (hq : q ∈ Ω)
    {R : ℝ} (hr : 0 < R) :
    let D := diagonal (fun i : Idx k N => Real.sqrt R / weight R i)
    H φ (q.1,R • q.2) = Dᵀ * H φ q * D := by
  let L : Space m k N →L[ℝ] Space m k N :=
    (ContinuousLinearMap.fst ℝ _ _).prod (R • ContinuousLinearMap.snd ℝ _ _)
  have ax (i : Idx k N) : L (axis i) = weight R i • axis i := by
    cases i <;> simp [L, axis, weight, Prod.smul_mk]
  have sm (x) (hx : x ∈ Ω) := h.2.1.contDiffAt (h.1.1.mem_nhds hx)
  have mem (x) (hx : x ∈ Ω) : L x ∈ Ω := (h.1.2 x hx).2 R hr
  have first (x) (hx : x ∈ Ω) (i : Idx k N) :
      weight R i * partialsJ φ i (L x) = R * partialsJ φ i x := by
    have he : φ ∘ L =ᶠ[𝓝 x] fun y => R * φ y := by
      filter_upwards [h.1.1.mem_nhds hx] with y hy using h.2.2 y hy R hr
    have e := (((sm _ (mem x hx)).differentiableAt (by simp)).hasFDerivAt.comp x
      L.hasFDerivAt).unique ((((sm x hx).differentiableAt (by simp)).hasFDerivAt.const_mul R).congr_of_eventuallyEq he)
    simpa [ax, partialsJ] using DFunLike.congr_fun e (axis i)
  intro D
  ext i j
  have he : (fun x => weight R i * partialsJ φ i (L x)) =ᶠ[𝓝 q]
      fun x => R * partialsJ φ i x := by
    filter_upwards [h.1.1.mem_nhds hq] with x hx using first x hx i
  have e := (((dpart (sm _ (mem q hq)) i).comp q L.hasFDerivAt).const_mul (weight R i)).unique
    (((dpart (sm _ hq) i).const_mul R).congr_of_eventuallyEq he)
  have ee : weight R i * (weight R j * H φ (L q) i j) = R * H φ q i j := by
    simpa [ax, H] using DFunLike.congr_fun e (axis j)
  have nz (a : Idx k N) : weight R a ≠ 0 := by cases a <;> simp [weight, hr.ne']
  change H φ (L q) i j = _
  rw [show Dᵀ = D from diagonal_transpose _, mul_diagonal, diagonal_mul]
  field_simp [nz]
  linear_combination ee - H φ q i j * Real.sq_sqrt hr.le


theorem conversion_conditional : Expected.conversion := by
  intro m k N Ω φ h q hq
  have sm (x) (hx : x ∈ Ω) := h.1.2.1.contDiffAt (h.1.1.1.mem_nhds hx)
  have hq' := sm q hq.1
  refine ⟨jac_det hq', by rw [density, jac_det hq'], ?_⟩
  intro R hr p
  have hp : ContDiffAt ℝ ∞ φ p := sm p ((h.1.1.2 q hq.1).2 R hr)
  let D := diagonal (fun i : Idx k N => Real.sqrt R / weight R i)
  have he : H φ p = Dᵀ * H φ q * D := scaleH h.1 hq.1 hr
  have hd : D.det ^ 2 = R ^ ((k : ℝ) - N) := by
    simp [D, det_diagonal, Fintype.prod_sum_type, weight, Real.rpow_sub hr,
      div_pow]
    rw [← pow_mul, Nat.mul_comm (k + N), pow_mul, Real.sq_sqrt hr.le, pow_add]
    field_simp
  have hu : IsUnit D := by
    rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro hz
    rw [hz, zero_pow (by decide : 2 ≠ 0)] at hd
    exact (Real.rpow_pos_of_pos hr _).ne hd
  have det : (H φ p).det = R ^ ((k : ℝ) - N) * (H φ q).det := by
    rw [he, det_mul, det_mul, det_transpose, ← hd]
    ring
  have eqv := equivCongr (H φ q) D hu
  rw [← he] at eqv
  have hs : sig (H φ p) = sig (H φ q) := by
    rw [inertia (herm hp), inertia (herm hq'), eqv.sigPos_eq, eqv.sigNeg_eq]
  refine ⟨det, hs, ?_⟩
  rw [jac_det hq']
  intro hn
  have hdens : Real.sqrt (density φ p) =
      R ^ (((N : ℝ) - k) / 2) / Real.sqrt |(H φ q).det| := by
    rw [density, jac_det hp, det, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr _),
      ← neg_sub (N : ℝ) k, Real.rpow_neg hr.le, inv_mul_eq_div,
      inv_div, Real.sqrt_div (Real.rpow_nonneg hr.le _), Real.sqrt_eq_rpow,
      ← Real.rpow_mul hr.le]
    ring_nf
  constructor
  · rw [hdens]
    positivity
  · intro a
    rw [transition, hs, hdens, Complex.ofReal_div]
    ring

end JointExpansions.AN19.Conversion

theorem _root_.«JointExpansions».«AN19».«Conversion».«conversion» : _root_.«JointExpansions».«AN19».«Conversion».«Expected».«conversion» :=
  @_root_.«JointExpansions».«AN19».«Conversion».«conversion_conditional»
theorem _root_.«JointExpansions».«AN19».«Conversion».«mixedPhase» : _root_.«JointExpansions».«AN19».«Conversion».«Expected».«mixedPhase» :=
  @_root_.«JointExpansions».«AN19».«Conversion».«mixedPhase_conditional»
