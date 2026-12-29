import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Inertia
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.QuadraticForm.Real

noncomputable section
namespace FourVolumes.EQ01.Inertia
open QuadraticMap QuadraticForm P201Specs.QuadraticClassification
open P201Specs.Operators FourVolumes.EQ01.Spatial.Spec

variable {n : ℕ}

private theorem normal (Q : QuadraticForm ℝ (Space n)) :
    ∃ w : Fin n → ℝ, (∀ i, w i = -1 ∨ w i = 0 ∨ w i = 1) ∧
      Equivalent Q (weightedSumSquares ℝ w) := by
  have h := Q.equivalent_one_zero_neg_one_weighted_sum_squared
  rw [show Module.finrank ℝ (Space n) = n from finrank_euclideanSpace_fin] at h
  exact h

private theorem nullCount {Q : QuadraticForm ℝ (Space n)} {w : Fin n → ℝ}
    (e : Equivalent Q (weightedSumSquares ℝ w)) :
    Module.finrank ℝ Q.radical = {i | w i = 0}.ncard := by
  rw [e.rank_radical_eq, radical_weightedSumSquares, Pi.dim_spanSubset]

private theorem fiberCount (w : Fin n → ℝ) (hw : ∀ i, w i = -1 ∨ w i = 0 ∨ w i = 1)
    (c : ℝ) :
    {i | w i = c}.ncard =
    if c = 1 then {i | 0 < w i}.ncard else if c = -1 then {i | w i < 0}.ncard
    else if c = 0 then {i | w i = 0}.ncard else 0 := by
  split_ifs <;> try {congr 1; ext i; simp only [Set.mem_ofPred_eq]; specialize hw i; grind}
  rw [Set.ncard_eq_zero, Set.eq_empty_iff_forall_notMem]
  intro i
  simp only [Set.mem_ofPred_eq]
  specialize hw i
  grind

theorem classification : Spec.classification := by
  intro n A B _ _
  refine ⟨fun e => ⟨e.sigPos_eq, e.sigNeg_eq, e.rank_radical_eq⟩, ?_⟩
  rintro ⟨hp, hm, hz⟩
  obtain ⟨u, hu, eu⟩ := normal (matrixForm A)
  obtain ⟨v, hv, ev⟩ := normal (matrixForm B)
  rw [sigPos_of_equiv_weightedSumSquares eu, sigPos_of_equiv_weightedSumSquares ev] at hp
  rw [sigNeg_of_equiv_weightedSumSquares eu, sigNeg_of_equiv_weightedSumSquares ev] at hm
  rw [nullCount eu, nullCount ev] at hz
  have h (c : ℝ) : Nonempty ({i // v i = c} ≃ {i // u i = c}) := by
    apply Finite.card_eq.mp
    change {i | v i = c}.ncard = {i | u i = c}.ncard
    rw [fiberCount u hu, fiberCount v hv, hp, hm, hz]
  let f := fun c => Classical.choice (h c)
  let e := Equiv.ofFiberEquiv f
  refine eu.trans (Equivalent.trans ?_ ev.symm)
  refine ⟨⟨LinearEquiv.funCongrLeft ℝ ℝ e, fun x => ?_⟩⟩
  rw [weightedSumSquares_apply, weightedSumSquares_apply]
  apply Fintype.sum_equiv e
  intro i
  rw [show u (e i) = v i from Equiv.ofFiberEquiv_map f i]
  rfl

private theorem signed (Q : QuadraticForm ℝ (Space n)) (C : ℕ → ℕ → Prop) :
    Spec.signedModel Q C ↔ Module.finrank ℝ Q.radical = 0 ∧ C (sigPos Q) (sigNeg Q) := by
  constructor
  · rintro ⟨w, hw, hc, e⟩
    rw [nullCount e, sigPos_of_equiv_weightedSumSquares e, sigNeg_of_equiv_weightedSumSquares e]
    refine ⟨?_, hc⟩
    rw [Set.ncard_eq_zero, Set.eq_empty_iff_forall_notMem]
    intro i
    simp only [Set.mem_ofPred_eq]
    rcases hw i with h|h <;> norm_num [h]
  · rintro ⟨hz, hc⟩
    obtain ⟨w, hw, e⟩ := normal Q
    rw [nullCount e, Set.ncard_eq_zero, Set.eq_empty_iff_forall_notMem] at hz
    rw [sigPos_of_equiv_weightedSumSquares e, sigNeg_of_equiv_weightedSumSquares e] at hc
    refine ⟨w, fun i => ?_, hc, e⟩
    have h : w i ≠ 0 := hz i
    exact (hw i).imp_right (fun a => a.resolve_left h)

theorem signatures : Spec.signatures := by
  intro n A _
  exact ⟨sigPos_add_sigNeg_add_radical.trans finrank_euclideanSpace_fin, signed _ _, signed _ _⟩

theorem ellipticity : Spec.ellipticity := P201.QuadraticClassification.ellipticIffDefinite

theorem operatorTest : Spec.operatorTest := by
  intro n hn A ha D x h
  rw [← P201.QuadraticClassification.anisotropic_iff_definite]
  simp only [Symbols.Spec.EllipticAt, Symbols.Spec.Noncharacteristic,
    Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_one, h, isUnit_iff_ne_zero,
    ne_eq, neg_eq_zero, Complex.ofReal_eq_zero, QuadraticMap.Anisotropic,
    P201.QuadraticClassification.matrixFormRealization]
  exact ⟨fun a ξ hξ => by_contra fun hn' => a ξ hn' hξ, fun a ξ hn' hξ => hn' (a ξ hξ)⟩

open Spec (V model)
private def binary (a b c : ℝ) (x : V) := a*x 0^2 + 2*b*x 0*x 1 + c*x 1^2

private theorem viaMatrix {q f : V → ℝ} (k : ℝ) (hk : k ≠ 0)
    (M : Matrix (Fin 2) (Fin 2) ℝ) (h : M.det ≠ 0)
    (he : ∀ x, q x = k * f (M.mulVec x)) : model q f :=
  ⟨k, hk, M.toLinearEquiv' (M.invertibleOfIsUnitDet (isUnit_iff_ne_zero.mpr h)), he⟩

private theorem pivot {a b c : ℝ} (ha : a ≠ 0) :
    (b^2-a*c < 0 → model (binary a b c) (fun y => y 0^2 + y 1^2)) ∧
    (0 < b^2-a*c → model (binary a b c) (fun y => y 0*y 1)) ∧
    (b^2-a*c = 0 → model (binary a b c) (fun y => y 0^2)) := by
  refine ⟨fun hd => ?_, fun hd => ?_, fun hd => ?_⟩
  · have ht : 0 < a*c-b^2 := by linarith
    refine viaMatrix a⁻¹ (inv_ne_zero ha) !![a,b;0,Real.sqrt (a*c-b^2)] ?_ ?_
    · simpa [Matrix.det_fin_two] using mul_ne_zero ha (Real.sqrt_pos.mpr ht).ne'
    intro x
    simp [binary, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_pow, Real.sq_sqrt ht.le]
    field_simp
    ring
  · let t := Real.sqrt (b^2-a*c)
    have ht : 0 < t := Real.sqrt_pos.mpr hd
    refine viaMatrix a⁻¹ (inv_ne_zero ha) !![a,b+t;a,b-t] ?_ ?_
    · simp [Matrix.det_fin_two]
      intro h
      apply mul_ne_zero ha ht.ne'
      linarith
    intro x
    simp [binary, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    field_simp
    have ht2 : t^2 = b^2-a*c := Real.sq_sqrt hd.le
    linear_combination (x 1)^2 * ht2
  · refine viaMatrix a⁻¹ (inv_ne_zero ha) !![a,b;0,1] ?_ ?_
    · simpa [Matrix.det_fin_two] using ha
    intro x
    simp [binary, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    field_simp
    linear_combination -(x 1)^2 * hd

private theorem flip {a b c : ℝ} {f : V → ℝ} (h : model (binary c b a) f) :
    model (binary a b c) f := by
  obtain ⟨k,hk,L,hL⟩ := h
  let S := LinearEquiv.funCongrLeft ℝ ℝ (Equiv.swap (0 : Fin 2) 1)
  refine ⟨k,hk,S.trans L,fun x => ?_⟩
  rw [LinearEquiv.trans_apply, ← hL]
  have h0 : S x 0 = x 1 := by change x (Equiv.swap (0 : Fin 2) 1 0) = _; simp
  have h1 : S x 1 = x 0 := by change x (Equiv.swap (0 : Fin 2) 1 1) = _; simp
  simp only [binary, h0, h1]
  ring

private theorem rankOne (A : Matrix (Fin 2) (Fin 2) ℝ) (j : Fin 2)
    (hn : A.col j ≠ 0) (h : ∀ i, ∃ t : ℝ, t • A.col j = A.col i) : A.rank = 1 := by
  rw [Matrix.rank_eq_finrank_span_cols]
  have he : Submodule.span ℝ (Set.range A.col) = Submodule.span ℝ {A.col j} := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact Submodule.mem_span_singleton.mpr (h i)
    exact Submodule.span_mono (Set.singleton_subset_iff.mpr ⟨j,rfl⟩)
  rw [he, finrank_span_singleton hn]

private theorem singular {a b c : ℝ} (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0)
    (hd : b^2-a*c = 0) : (!![a,b;b,c] : Matrix (Fin 2) (Fin 2) ℝ).rank = 1 := by
  by_cases ha : a = 0
  · subst a
    have hb : b = 0 := by simpa using hd
    subst b
    have hc : c ≠ 0 := by simpa using h
    apply rankOne _ 1
    · exact fun he => hc (congrFun he 1)
    intro i
    fin_cases i
    · exact ⟨0, by rw [zero_smul]; funext j; fin_cases j <;> rfl⟩
    · exact ⟨1, one_smul _ _⟩
  apply rankOne _ 0
  · exact fun he => ha (congrFun he 0)
  intro i
  fin_cases i
  · exact ⟨1, one_smul _ _⟩
  refine ⟨b/a, ?_⟩
  funext j
  fin_cases j
  · change b/a*a = b
    field_simp
  · change b/a*b = c
    field_simp
    linarith

private theorem definite {q : V → ℝ} (h : model q (fun y => y 0^2 + y 1^2)) :
    (∀ x, x ≠ 0 → 0 < q x) ∨ (∀ x, x ≠ 0 → q x < 0) := by
  obtain ⟨k,hk,L,hL⟩ := h
  have hp (x : V) (hx : x ≠ 0) : 0 < L x 0^2 + L x 1^2 := by
    by_cases h0 : L x 0 = 0
    · have h1 : L x 1 ≠ 0 := by
        intro he
        apply hx
        apply L.injective
        rw [map_zero]
        funext i
        fin_cases i
        · exact h0
        · exact he
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h1)
    exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h0) (sq_nonneg _)
  rcases lt_or_gt_of_ne hk with hneg|hpos
  · right
    intro x hx
    rw [hL]
    exact mul_neg_of_neg_of_pos hneg (hp x hx)
  left
  intro x hx
  rw [hL]
  exact mul_pos hpos (hp x hx)

private theorem indefinite {q : V → ℝ} (h : model q (fun y => y 0*y 1)) :
    ∃ x y, 0 < q x ∧ q y < 0 := by
  obtain ⟨k,hk,L,hL⟩ := h
  refine ⟨L.symm ![k,1], L.symm ![k,-1], ?_⟩
  simp [hL, mul_self_pos.mpr hk]

theorem planar : Spec.planar := by
  intro a b c h
  have models :
      (b^2-a*c < 0 → model (binary a b c) (fun y => y 0^2 + y 1^2)) ∧
      (0 < b^2-a*c → model (binary a b c) (fun y => y 0*y 1)) ∧
      (b^2-a*c = 0 → model (binary a b c) (fun y => y 0^2)) := by
    by_cases ha : a = 0
    · by_cases hc : c = 0
      · subst a c
        have hb : b ≠ 0 := by simpa using h
        have hp := sq_pos_of_ne_zero hb
        refine ⟨fun hd => by linarith, fun _ => ?_, fun hd => by linarith⟩
        refine ⟨2*b, mul_ne_zero two_ne_zero hb, LinearEquiv.refl ℝ V, fun x => ?_⟩
        simp [binary, mul_assoc]
      rw [mul_comm a c]
      obtain ⟨he,hh,hr⟩ := pivot (b := b) (c := a) hc
      exact ⟨fun hd => flip (he hd), fun hd => flip (hh hd), fun hd => flip (hr hd)⟩
    exact pivot ha
  obtain ⟨he,hh,hr⟩ := models
  exact ⟨fun hd => ⟨definite (he hd), he hd⟩,
    fun hd => ⟨indefinite (hh hd), hh hd⟩, fun hd => ⟨singular h hd, hr hd⟩⟩

end FourVolumes.EQ01.Inertia
