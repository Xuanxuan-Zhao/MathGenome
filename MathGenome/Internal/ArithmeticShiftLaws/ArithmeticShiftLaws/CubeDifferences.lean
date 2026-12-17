import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.CubeDifferences
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Positivity

open scoped BigOperators
open Finset Function

namespace ArithmeticShiftLaws

private abbrev Point (d : ℕ) := Fin d → ℝ
private abbrev Form (d n : ℕ) := (Point d) [×n]→L[ℝ] ℂ

private noncomputable def polyFun {d : ℕ} (P : MvPolynomial (Fin d) ℂ) (y : Point d) : ℂ :=
  MvPolynomial.eval (fun i => (y i : ℂ)) P

open MvPolynomial in
private lemma translatedPolynomial {d : ℕ} (P : MvPolynomial (Fin d) ℂ) (x : Point d) :
    ∃ Q : MvPolynomial (Fin d) ℂ, Q.totalDegree ≤ P.totalDegree ∧
      ∀ y, polyFun Q y = polyFun P (x + y) := by
  classical
  let g : Fin d → MvPolynomial (Fin d) ℂ := fun i => C (x i : ℂ) + X i
  let Q := eval₂Hom C g P
  refine ⟨Q, ?_, fun y => ?_⟩
  · dsimp only [Q]
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
    apply totalDegree_finsetSum_le
    intro m hm
    rw [eval₂Hom_monomial]
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add, Finsupp.prod]
    refine (totalDegree_finsetProd _ _).trans ((sum_le_sum fun i _ => ?_).trans
      (le_totalDegree hm))
    refine (totalDegree_pow _ _).trans ?_
    have hg : (g i).totalDegree ≤ 1 := (totalDegree_add _ _).trans (by simp)
    simpa using Nat.mul_le_mul_left (m i) hg
  · simp only [Q, polyFun, coe_eval₂Hom, eval_eval₂, eval_C, g, map_add, eval_X,
      Pi.add_apply, Complex.ofReal_add]
    congr 1
    ext c
    simp

private noncomputable def coordinate {d : ℕ} (i : Fin d) : Point d →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (ContinuousLinearMap.proj i)

/-- A monomial is the diagonal of a multilinear product of coordinate maps. -/
private noncomputable def monomialForm {d : ℕ} (m : Fin d →₀ ℕ) (n : ℕ) :
    Form d n :=
  if h : n = m.toMultiset.toList.length then
    (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin n) ℂ).compContinuousLinearMap
      (fun i => coordinate (m.toMultiset.toList.get (Fin.cast h i)))
  else 0

private lemma monomialForm_diagonal {d : ℕ} (m : Fin d →₀ ℕ) (y : Point d) :
    monomialForm m m.toMultiset.toList.length (fun _ => y) =
      m.prod (fun i e => (y i : ℂ) ^ e) := by
  classical
  simp only [monomialForm, dite_true, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebra_apply, Fin.cast_eq_self, coordinate,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, Complex.ofRealCLM_apply,
    ← List.prod_ofFn]
  change (List.ofFn ((fun i : Fin d => (y i : ℂ)) ∘ m.toMultiset.toList.get)).prod = _
  rw [← List.map_ofFn, List.ofFn_get]
  rw [← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]
  induction m using Finsupp.induction with
  | zero => simp
  | single_add i n m hi hn ih =>
    rw [Finsupp.toMultiset_add, Multiset.map_add, Multiset.prod_add, ih,
      Finsupp.toMultiset_single, Multiset.map_nsmul, Multiset.prod_nsmul,
      Multiset.map_singleton, Multiset.prod_singleton,
      Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add ..),
      Finsupp.prod_single_index (h := fun i e => (y i : ℂ) ^ e) (pow_zero _)]

private lemma monomial_length {d : ℕ} {Q : MvPolynomial (Fin d) ℂ}
    {m : Fin d →₀ ℕ} (hm : m ∈ Q.support) :
    m.toMultiset.toList.length ≤ Q.totalDegree := by
  rw [Multiset.length_toList, Finsupp.card_toMultiset]
  exact MvPolynomial.le_totalDegree hm

private noncomputable def polynomialSeries {d : ℕ} (Q : MvPolynomial (Fin d) ℂ) :
    FormalMultilinearSeries ℝ (Point d) ℂ :=
  fun n => ∑ m ∈ Q.support, Q.coeff m • monomialForm m n

private lemma polynomialSeries_zero {d : ℕ} {Q : MvPolynomial (Fin d) ℂ}
    {n : ℕ} (hn : Q.totalDegree < n) : polynomialSeries Q n = 0 := by
  classical
  apply sum_eq_zero
  intro m hm
  simp only [monomialForm, show n ≠ m.toMultiset.toList.length from
    ne_of_gt ((monomial_length hm).trans_lt hn), dite_false]
  ext v
  simp

private lemma polynomialSeries_sum {d D : ℕ} (Q : MvPolynomial (Fin d) ℂ)
    (hQ : Q.totalDegree ≤ D) (y : Point d) :
    polyFun Q y = ∑ n ∈ range (D + 1), polynomialSeries Q n (fun _ => y) := by
  classical
  simp only [polynomialSeries, _root_.sum_apply,
    smul_apply, smul_eq_mul]
  rw [sum_comm]
  conv_lhs => rw [Q.as_sum]
  simp only [polyFun, map_sum, MvPolynomial.eval_monomial]
  apply sum_congr rfl
  intro m hm
  rw [sum_eq_single m.toMultiset.toList.length]
  · rw [monomialForm_diagonal]
  · intro n _ hn
    simp only [monomialForm, hn, dite_false, zero_apply, mul_zero]
  · exact fun h => (h (mem_range.mpr (Nat.lt_succ_of_le ((monomial_length hm).trans hQ)))).elim

private lemma polynomialSeries_at {d D : ℕ} (P : MvPolynomial (Fin d) ℂ)
    (hP : P.totalDegree ≤ D) (x : Point d) :
    ∃ p : FormalMultilinearSeries ℝ (Point d) ℂ,
      HasFPowerSeriesOnBall (polyFun P) p x ⊤ ∧
      ∀ y, polyFun P (x + y) = ∑ n ∈ range (D + 1), p n (fun _ => y) := by
  obtain ⟨Q, hQ, heval⟩ := translatedPolynomial P x
  have hQ' := hQ.trans hP
  let p := polynomialSeries Q
  have hsum : ∀ y, polyFun P (x + y) = ∑ n ∈ range (D + 1), p n (fun _ => y) :=
    fun y => (heval y).symm.trans (polynomialSeries_sum Q hQ' y)
  refine ⟨p, ⟨?_, by simp, ?_⟩, hsum⟩
  · exact le_of_eq (p.radius_eq_top_of_forall_image_add_eq_zero (D + 1)
      fun n => polynomialSeries_zero (by omega)).symm
  · intro y _
    rw [hsum]
    apply hasSum_sum_of_ne_finset_zero
    intro n hn
    rw [show p n = 0 from polynomialSeries_zero (by simp at hn; omega)]
    rfl

private noncomputable def taylorForm {d : ℕ} (f : Point d → ℂ) (x : Point d) (n : ℕ) :
    Form d n :=
  (n.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ n f x

private lemma taylorForm_symm {d n : ℕ} {f : Point d → ℂ} {x : Point d}
    (hf : ContDiffAt ℝ (⊤ : WithTop ℕ∞) f x)
    (a : Fin n → Point d) (e : Equiv.Perm (Fin n)) :
    taylorForm f x n (a ∘ e) = taylorForm f x n a := by
  simp only [taylorForm, smul_apply]
  rw [hf.iteratedFDeriv_comp_perm a e]

private lemma polynomialTaylor {d D : ℕ} (P : MvPolynomial (Fin d) ℂ)
    (hP : P.totalDegree ≤ D) (x : Point d) :
    ContDiffAt ℝ (⊤ : WithTop ℕ∞) (polyFun P) x ∧
    ∀ y, polyFun P (x + y) =
      ∑ n ∈ range (D + 1), taylorForm (polyFun P) x n (fun _ => y) := by
  obtain ⟨p, hp, heval⟩ := polynomialSeries_at P hP x
  refine ⟨hp.analyticAt.contDiffAt, fun y => (heval y).trans ?_⟩
  apply sum_congr rfl
  intro n _
  have hn : (n.factorial : ℝ) ≠ 0 := by positivity
  simp only [taylorForm, smul_apply, hp.iteratedFDeriv_eq_sum_of_completeSpace,
    sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, inv_mul_cancel₀ hn, one_smul]

private noncomputable def difference {d j : ℕ} (f : Point d → ℂ) (v : Fin j → Point d) : ℂ :=
  ∑ s ∈ (univ : Finset (Fin j)).powerset, (-1 : ℂ) ^ (j - s.card) * f (∑ i ∈ s, v i)

private lemma difference_bound {d j : ℕ} (f : Point d → ℂ) (v : Fin j → Point d)
    (M : ℝ) (hM : ∀ s : Finset (Fin j), ‖f (∑ i ∈ s, v i)‖ ≤ M) :
    ‖difference f v‖ ≤ (2 : ℝ) ^ j * M := by
  classical
  refine (norm_sum_le _ _).trans ?_
  simpa only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    sum_const, card_powerset, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
    Nat.cast_ofNat] using
    (sum_le_sum fun s (_ : s ∈ (univ : Finset (Fin j)).powerset) => hM s)

private lemma masked_expansion {d j l : ℕ} (A : Form d l)
    (v : Fin j → Point d) (s : Finset (Fin j)) :
    A (fun _ => ∑ i ∈ s, v i) =
      ∑ a : Fin l → Fin j, if ∀ i, a i ∈ s then A (v ∘ a) else 0 := by
  classical
  let w : Fin j → Point d := fun i => if i ∈ s then v i else 0
  have hw : ∑ i, w i = ∑ i ∈ s, v i := by simp [w]
  rw [← hw, A.map_sum (fun _ i => w i)]
  apply sum_congr rfl
  intro a _
  by_cases ha : ∀ i, a i ∈ s
  · rw [ite_eq_left ha]
    congr 1
    funext i
    simp [w, ha i]
  · obtain ⟨i, hi⟩ := not_forall.mp ha
    rw [ite_eq_right ha]
    exact A.map_coord_zero i (ite_eq_right hi)

/-- A missing edge pairs subsets with opposite signs. A surjection leaves only the full set. -/
private lemma signed_supersets {j l : ℕ} (a : Fin l → Fin j) :
    ∑ s ∈ (univ : Finset (Fin j)).powerset,
      (if ∀ i, a i ∈ s then (-1 : ℂ) ^ (j - s.card) else 0) =
        if Surjective a then 1 else 0 := by
  classical
  by_cases ha : Surjective a
  · rw [ite_eq_left ha, sum_eq_single univ]
    · simp
    · intro s _ hs
      apply ite_eq_right
      intro h
      apply hs
      exact eq_univ_of_forall fun i => by obtain ⟨k, rfl⟩ := ha i; exact h k
    · simp
  · rw [ite_eq_right ha]
    obtain ⟨i, hi⟩ := not_forall.mp ha
    let t := (univ : Finset (Fin j)).erase i
    have hit : i ∉ t := notMem_erase _ _
    have huniv : insert i t = univ := insert_erase (mem_univ _)
    conv_lhs => rw [← huniv, sum_powerset_insert hit]
    rw [← sum_add_distrib]
    apply sum_eq_zero
    intro s hs
    have his : i ∉ s := fun h => hit ((mem_powerset.mp hs) h)
    have hc : s.card < j := by
      suffices s.card < (univ : Finset (Fin j)).card by simpa using this
      apply card_lt_card
      exact Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _, fun h => his (h ▸ mem_univ i)⟩
    have htest : (∀ k, a k ∈ insert i s) ↔ (∀ k, a k ∈ s) := by
      simp only [mem_insert]
      exact forall_congr' fun k => or_iff_right (fun h => hi ⟨k, h⟩)
    by_cases h : ∀ k, a k ∈ s
    · simp only [ite_eq_left h, ite_eq_left (htest.mpr h), card_insert_of_notMem his]
      rw [show j - s.card = (j - (s.card + 1)) + 1 by omega, pow_succ]
      ring
    · simp only [ite_eq_right h, ite_eq_right (fun h' => h (htest.mp h')), add_zero]

private lemma difference_form {d j l : ℕ} (A : Form d l) (v : Fin j → Point d) :
    difference (fun y => A (fun _ => y)) v =
      ∑ a ∈ univ.filter (fun a : Fin l → Fin j => Surjective a), A (v ∘ a) := by
  classical
  unfold difference
  simp_rw [masked_expansion A v, mul_sum]
  rw [sum_comm, sum_filter]
  apply sum_congr rfl
  intro a _
  calc
    _ = (∑ s ∈ (univ : Finset (Fin j)).powerset,
        (if ∀ i, a i ∈ s then (-1 : ℂ) ^ (j - s.card) else 0)) * A (v ∘ a) := by
          rw [sum_mul]
          apply sum_congr rfl
          intro s _
          split_ifs <;> simp
    _ = _ := by rw [signed_supersets]; split_ifs <;> simp

private def suffix {N n : ℕ} (hn : n ≤ N) (i : Fin n) : Fin N :=
  ⟨N - n + i.val, by omega⟩

private lemma suffix_injective {N n : ℕ} (hn : n ≤ N) : Injective (suffix hn) := by
  intro i k h
  apply Fin.ext
  have hv := congrArg Fin.val h
  dsimp [suffix] at hv
  omega

private lemma suffix_comp {N n j : ℕ} (hn : n ≤ N) (hj : j ≤ n) (i : Fin j) :
    suffix hn (suffix hj i) = suffix (hj.trans hn) i := by
  apply Fin.ext
  dsimp [suffix]
  omega

private lemma suffix_before {N n j : ℕ} (hn : n ≤ N) (hj : j ≤ n)
    (i : Fin n) (hi : i ∉ Set.range (suffix hj)) (k : Fin j) :
    suffix hn i < suffix (hj.trans hn) k := by
  have hsmall : i.val < n - j := by
    by_contra! h
    apply hi
    refine ⟨⟨i.val - (n - j), by omega⟩, Fin.ext ?_⟩
    dsimp [suffix]
    omega
  change N - n + i.val < N - j + k.val
  omega

/-- Reorder the arguments to retain one occurrence of each direction in its original basis.
Expand the extra occurrences in the preceding bases using the coefficient bound. -/
private lemma repeatedDirections {d D j l : ℕ}
    (b : Fin D → Module.Basis (Fin d) ℝ (Point d))
    (hb : ∀ a b' : Fin D, a < b' → ∀ i q, |(b a).repr (b b' i) q| ≤ 1)
    (hl : l ≤ D) (hj : j ≤ l) (u : Fin j → Fin d)
    (A : Form d l) (hsymm : ∀ w (e : Equiv.Perm (Fin l)), A (w ∘ e) = A w)
    (K : ℝ)
    (hbound : ∀ r : Fin l → Fin d, ‖A (fun i => b (suffix hl i) (r i))‖ ≤ K)
    (a : Fin l → Fin j) (ha : Surjective a) :
    ‖A (fun i => b (suffix (hj.trans hl) (a i)) (u (a i)))‖ ≤ (d : ℝ) ^ l * K := by
  classical
  obtain ⟨r, hr⟩ := ha.hasRightInverse
  obtain ⟨e, he⟩ := Equiv.Perm.exists_extending_pair (suffix hj) r
    (suffix_injective hj) hr.injective
  let w : Fin l → Point d := fun i => b (suffix (hj.trans hl) (a i)) (u (a i))
  change ‖A w‖ ≤ _
  rw [← hsymm w e]
  let c : Fin l → Fin d → ℝ := fun i q => (b (suffix hl i)).repr (w (e i)) q
  have hc : ∀ i q, ‖c i q‖ ≤ 1 := by
    intro i q
    by_cases hi : i ∈ Set.range (suffix hj)
    · obtain ⟨k, rfl⟩ := hi
      have he' : a (e (suffix hj k)) = k := by rw [he, hr k]
      dsimp only [c, w]
      rw [suffix_comp, he', Module.Basis.repr_self]
      by_cases h : u k = q <;> simp [h]
    · rw [Real.norm_eq_abs]
      exact hb _ _ (suffix_before hl hj i hi (a (e i))) _ _
  have h_exp : w ∘ e = fun i => ∑ q : Fin d, c i q • b (suffix hl i) q := by
    funext i
    exact ((b (suffix hl i)).sum_repr (w (e i))).symm
  rw [h_exp, A.map_sum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin l → Fin d, K := by
      apply sum_le_sum
      intro t _
      rw [A.map_smul_univ, norm_smul]
      refine mul_le_of_le_one_left (norm_nonneg _) ?_ |>.trans (hbound t)
      rw [norm_prod]
      exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => hc i (t i))
    _ = _ := by simp [nsmul_eq_mul]

private lemma leadingTerm {d j : ℕ} (A : Form d j) (v : Fin j → Point d)
    (hsymm : ∀ (e : Equiv.Perm (Fin j)), A (v ∘ e) = A v) :
    ∑ a ∈ univ.filter (fun a : Fin j → Fin j => Surjective a), A (v ∘ a) =
      (j.factorial : ℝ) • A v := by
  classical
  let s := univ.filter (fun a : Fin j → Fin j => Surjective a)
  have hs : s.card = j.factorial := by
    have hc : Fintype.card (Equiv.Perm (Fin j)) = j.factorial := by
      rw [Fintype.card_perm, Fintype.card_fin]
    rw [← Fintype.card_coe, ← hc]
    apply Fintype.card_congr
    refine
      { toFun := fun a => Equiv.ofBijective a.val
          ⟨Finite.injective_iff_surjective.mpr (mem_filter.mp a.property).2,
            (mem_filter.mp a.property).2⟩
        invFun := fun e => ⟨e, mem_filter.mpr ⟨mem_univ _, e.surjective⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun e => Equiv.ext fun _ => rfl }
  change ∑ a ∈ s, _ = _
  calc
    _ = ∑ _ ∈ s, A v := by
      apply sum_congr rfl
      intro a ha
      have hb : Bijective a :=
        ⟨Finite.injective_iff_surjective.mpr (mem_filter.mp ha).2, (mem_filter.mp ha).2⟩
      exact hsymm (Equiv.ofBijective a hb)
    _ = _ := by rw [sum_const, hs, Nat.cast_smul_eq_nsmul]

private lemma vanishingTerm {d j l : ℕ} (hl : l < j) (A : Form d l) (v : Fin j → Point d) :
    (∑ a ∈ univ.filter (fun a : Fin l → Fin j => Surjective a), A (v ∘ a)) = 0 := by
  classical
  apply sum_eq_zero
  intro a ha
  have h := Fintype.card_le_of_surjective _ (mem_filter.mp ha).2
  simp at h
  omega

private lemma difference_taylor {d j D : ℕ} (f : Point d → ℂ) (x : Point d)
    (A : ∀ l, Form d l) (v : Fin j → Point d)
    (hTaylor : ∀ y, f (x + y) = ∑ l ∈ range (D + 1), A l (fun _ => y)) :
    difference (fun y => f (x + y)) v =
      ∑ l ∈ range (D + 1),
        ∑ a ∈ univ.filter (fun a : Fin l → Fin j => Surjective a), A l (v ∘ a) := by
  classical
  unfold difference
  simp_rw [hTaylor, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro l _
  exact difference_form (A l) v

private lemma norm_taylorForm_le {d n : ℕ} {f : Point d → ℂ} {x : Point d}
    (v : Fin n → Point d) :
    ‖taylorForm f x n v‖ ≤ ‖iteratedFDeriv ℝ n f x v‖ := by
  have hn : (1 : ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_pos n
  rw [taylorForm, smul_apply, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (n.factorial : ℝ)⁻¹)]
  exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hn)

private lemma leadingDerivative {d j : ℕ} (f : Point d → ℂ) (x : Point d)
    (hf : ContDiffAt ℝ (⊤ : WithTop ℕ∞) f x) (v : Fin j → Point d) :
    ∑ a ∈ univ.filter (fun a : Fin j → Fin j => Surjective a),
      taylorForm f x j (v ∘ a) = iteratedFDeriv ℝ j f x v := by
  classical
  have hj : (j.factorial : ℝ) ≠ 0 := by positivity
  rw [leadingTerm _ _ (taylorForm_symm hf v), taylorForm, smul_apply, smul_smul,
    mul_inv_cancel₀ hj, one_smul]

private lemma polynomialDifferenceBound {d D : ℕ} (hd : 0 < d) (hD : 0 < D)
    (b : Fin D → Module.Basis (Fin d) ℝ (Point d))
    (hb : ∀ a b' : Fin D, a < b' → ∀ i q, |(b a).repr (b b' i) q| ≤ 1)
    (P : MvPolynomial (Fin d) ℂ) (hP : P.totalDegree ≤ D) (x : Point d)
    (M : ℝ) (hM : 0 ≤ M)
    (hvertex : ∀ j (hj : j ≤ D) (u : Fin j → Fin d) (s : Finset (Fin j)),
      ‖polyFun P (x + ∑ i ∈ s, b (suffix hj i) (u i))‖ ≤ M) :
    let B : ℝ := 2 ^ D + (D + 1 : ℝ) * (D : ℝ) ^ D * (d : ℝ) ^ D
    ∀ j (hj : j ≤ D) (u : Fin j → Fin d),
      ‖iteratedFDeriv ℝ j (polyFun P) x (fun i => b (suffix hj i) (u i))‖ ≤
        B ^ (D - j + 1) * M := by
  classical
  dsimp only
  set B : ℝ := 2 ^ D + (D + 1 : ℝ) * (D : ℝ) ^ D * (d : ℝ) ^ D
  have hB : 1 ≤ B :=
    (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans (le_add_of_nonneg_right (by positivity))
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hD' : (1 : ℝ) ≤ D := by exact_mod_cast hD
  obtain ⟨hf, hTaylor⟩ := polynomialTaylor P hP x
  let A := taylorForm (polyFun P) x
  -- Induct on the gap to the highest order, using the estimate at every larger order.
  have hdesc : ∀ gap j, D - j = gap → ∀ (hj : j ≤ D) (u : Fin j → Fin d),
      ‖iteratedFDeriv ℝ j (polyFun P) x (fun i => b (suffix hj i) (u i))‖ ≤
        B ^ (gap + 1) * M := by
    intro gap
    induction gap using Nat.strong_induction_on with
    | h gap ih =>
      intro j hgap hj u
      let v : Fin j → Point d := fun i => b (suffix hj i) (u i)
      let delta := difference (fun y => polyFun P (x + y)) v
      let T : ℕ → ℂ := fun l =>
        ∑ a ∈ univ.filter (fun a : Fin l → Fin j => Surjective a), A l (v ∘ a)
      let R := (range (D + 1)).erase j
      have hjmem : j ∈ range (D + 1) := mem_range.mpr (Nat.lt_succ_of_le hj)
      have hdelta : delta = (∑ l ∈ R, T l) + T j :=
        (difference_taylor _ _ _ _ hTaylor).trans (sum_erase_add _ _ hjmem).symm
      have hlead : T j = iteratedFDeriv ℝ j (polyFun P) x v := leadingDerivative _ _ hf _
      have hdeltaBound : ‖delta‖ ≤ (2 : ℝ) ^ D * M :=
        (difference_bound _ _ M (hvertex j hj u)).trans
          (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) hM)
      let K := B ^ gap * M
      have hK : 0 ≤ K := by dsimp [K]; positivity
      have hMK : M ≤ K := by
        dsimp only [K]
        exact le_mul_of_one_le_left hM (one_le_pow₀ hB)
      have hterm : ∀ l ∈ R, ‖T l‖ ≤ (D : ℝ) ^ D * (d : ℝ) ^ D * K := by
        intro l hl
        obtain ⟨hlj, hlmem⟩ := mem_erase.mp hl
        have hlD : l ≤ D := Nat.lt_succ_iff.mp (mem_range.mp hlmem)
        rcases lt_or_gt_of_ne hlj with hlt | hlt
        · rw [show T l = 0 from vanishingTerm hlt _ _, norm_zero]
          positivity
        · have hprev : ∀ t : Fin l → Fin d,
              ‖A l (fun i => b (suffix hlD i) (t i))‖ ≤ K := by
            intro t
            exact (norm_taylorForm_le _).trans
              ((ih (D - l) (by omega) l rfl hlD t).trans
                (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB (by omega)) hM))
          have hline : ∀ a : Fin l → Fin j, Surjective a →
              ‖A l (v ∘ a)‖ ≤ (d : ℝ) ^ D * K := by
            intro a ha
            exact (repeatedDirections b hb hlD hlt.le u (A l) (taylorForm_symm hf)
              K hprev a ha).trans
              (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hd' hlD) hK)
          let S := univ.filter (fun a : Fin l → Fin j => Surjective a)
          have hcard : (S.card : ℝ) ≤ (D : ℝ) ^ D := by
            have hcard' : S.card ≤ j ^ l := by
              simpa using (card_le_card (filter_subset _ (univ : Finset (Fin l → Fin j))))
            have hcard'' : (S.card : ℝ) ≤ (j : ℝ) ^ l := by exact_mod_cast hcard'
            exact hcard''.trans ((pow_le_pow_left₀ (by positivity) (by exact_mod_cast hj) l).trans
              (pow_le_pow_right₀ hD' hlD))
          refine (norm_sum_le _ _).trans ?_
          calc
            _ ≤ ∑ _ ∈ S, (d : ℝ) ^ D * K := sum_le_sum
              (fun a ha => hline a (mem_filter.mp ha).2)
            _ = (S.card : ℝ) * ((d : ℝ) ^ D * K) := by rw [sum_const, nsmul_eq_mul]
            _ ≤ _ := by
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_right hcard (by positivity)
      have hrest : ‖∑ l ∈ R, T l‖ ≤ (D + 1 : ℝ) * (D : ℝ) ^ D * (d : ℝ) ^ D * K := by
        have hcard : (R.card : ℝ) ≤ D + 1 := by
          exact_mod_cast (card_erase_le : ((range (D + 1)).erase j).card ≤ (range (D + 1)).card).trans_eq
            (card_range _)
        refine (norm_sum_le _ _).trans ((sum_le_sum hterm).trans ?_)
        rw [sum_const, nsmul_eq_mul]
        calc
          _ ≤ (D + 1 : ℝ) * ((D : ℝ) ^ D * (d : ℝ) ^ D * K) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
          _ = _ := by ring
      change ‖iteratedFDeriv ℝ j (polyFun P) x v‖ ≤ _
      rw [← hlead, show T j = delta - ∑ l ∈ R, T l by rw [hdelta, add_comm]; simp]
      refine (norm_sub_le _ _).trans ((add_le_add hdeltaBound hrest).trans ?_)
      calc
        _ ≤ (2 : ℝ) ^ D * K + (D + 1 : ℝ) * (D : ℝ) ^ D * (d : ℝ) ^ D * K := by
          gcongr
        _ = B ^ (gap + 1) * M := by rw [pow_succ]; dsimp [B, K]; ring
  exact fun j hj u => hdesc (D - j) j rfl hj u

/-- The ordered-basis derivative bound at a vertex of an additive cube. -/
theorem cubeDifferences : Specs.cubeDifferences := by
  classical
  intro d D hd hD
  let B : ℝ := 2 ^ D + (D + 1 : ℝ) * (D : ℝ) ^ D * (d : ℝ) ^ D
  refine ⟨B ^ (D + 1), by dsimp [B]; positivity, ?_⟩
  intro x edge b idx hidx hedge hb P hP j _ hj u
  dsimp only
  let all := (univ : Finset (Fin (d * (D + 1)))).powerset
  let M := all.sup' (by simp [all]) (fun s => ‖polyFun P (x + ∑ i ∈ s, edge i)‖)
  change ‖iteratedFDeriv ℝ j (polyFun P) x (fun i => b (suffix hj i) (u i))‖ ≤
    B ^ (D + 1) * M
  have hupper : ∀ s : Finset (Fin (d * (D + 1))), ‖polyFun P (x + ∑ i ∈ s, edge i)‖ ≤ M :=
    fun s => le_sup' (f := fun s => ‖polyFun P (x + ∑ i ∈ s, edge i)‖)
      (mem_powerset.mpr (subset_univ s))
  have hM : 0 ≤ M := (norm_nonneg _).trans (hupper ∅)
  have hvertex : ∀ l (hl : l ≤ D) (r : Fin l → Fin d) (s : Finset (Fin l)),
      ‖polyFun P (x + ∑ i ∈ s, b (suffix hl i) (r i))‖ ≤ M := by
    intro l hl r s
    let e : Fin l ↪ Fin (d * (D + 1)) :=
      ⟨fun i => idx (suffix hl i) (r i), fun i k h =>
        suffix_injective hl (congrArg Prod.fst (hidx h : (suffix hl i, r i) = (suffix hl k, r k)))⟩
    have he (i : Fin l) : edge (e i) = b (suffix hl i) (r i) := (hedge _ _).symm
    simpa only [sum_map, he] using hupper (s.map e)
  have hB : 1 ≤ B :=
    (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans (le_add_of_nonneg_right (by positivity))
  exact (polynomialDifferenceBound hd hD b hb P hP x M hM hvertex j hj u).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB (by omega)) hM)

end ArithmeticShiftLaws
