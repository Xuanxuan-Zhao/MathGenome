import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaTsen
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Adjoin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.RingTheory.Finiteness.Subalgebra
import Mathlib.Algebra.MvPolynomial.Monad

/-!
# Tsen's theorem for transcendence degree one

For the homogeneous-equation step of ETA-A01, work in the finitely generated
k-algebra A of coefficients. Noether normalization gives at most one parameter t.
Choose a finite-dimensional space W containing 1, the coefficients and module
generators for A over k[t]. Write V(n) = W + tW + ... + t^n W.

The spaces exhaust A, so W^(d+1) lies in some V(c). Evaluating on V(n) thus
lands in V(nd+c). Splitting the powers of t into two blocks shows that
r(n) = dim V(n) is subadditive. If r is unbounded, take r(n) > r(c) to get
r(nd+c) < m r(n). If bounded, take n maximizing r. The coordinate equations
over k vanish at zero and are fewer than the unknowns, so the height theorem
and Nullstellensatz give a nonzero solution.
-/

open MvPolynomial Module
namespace GeoVolumeTwo.Tsen
noncomputable section
variable {k F ι : Type*} [Field k] [Field F] [Algebra k F]

open scoped Classical in
private def cut (k : Type*) [Field k] (s : Finset ι) : ι → MvPolynomial ι k :=
  fun i => if i ∈ s then 0 else X i

private theorem height_cut (k : Type*) [Field k] (s : Finset ι) :
    (s.card : ℕ∞) ≤ (RingHom.ker (bind₁ (cut k s))).height := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    have := RingHom.ker_isPrime (bind₁ (cut k s))
    have := RingHom.ker_isPrime (bind₁ (cut k (insert i s)))
    refine le_trans (add_le_add_left ih _) (Ideal.height_add_one_le_of_lt_of_isPrime ?_)
    constructor
    · intro p hp
      rw [RingHom.mem_ker] at hp ⊢
      have e : (fun j => bind₁ (cut k (insert i s)) (cut k s j)) = cut k (insert i s) := by
        funext j
        by_cases hj : j ∈ s <;> simp [cut, hj]
      simpa only [bind₁_bind₁, e, map_zero] using congrArg (bind₁ (cut k (insert i s))) hp
    · intro h
      have := h (show X i ∈ RingHom.ker (bind₁ (cut k (insert i s))) by
        simp [RingHom.mem_ker, cut])
      simp [RingHom.mem_ker, cut, hi] at this

/-- Fewer equations than variables cannot cut out only the origin. -/
theorem common_zero [IsAlgClosed k] [Fintype ι] {J : Type*} [Fintype J]
    (q : J → MvPolynomial ι k) (hq : ∀ j, aeval (0 : ι → k) (q j) = 0)
    (hlt : Fintype.card J < Fintype.card ι) :
    ∃ x : ι → k, x ≠ 0 ∧ ∀ j, aeval x (q j) = 0 := by
  classical
  by_contra! h
  let I := Ideal.span (Set.range q)
  let M : Ideal (MvPolynomial ι k) := RingHom.ker (aeval (0 : ι → k))
  have hm : M ∈ I.minimalPrimes := by
    refine ⟨⟨RingHom.ker_isPrime _, Ideal.span_le.mpr ?_⟩, ?_⟩
    · rintro _ ⟨j,rfl⟩
      exact hq j
    · intro J' hJ _
      apply le_trans _ (hJ.1.radical_le_iff.mpr (show I ≤ J' from hJ.2) : I.radical ≤ J')
      rw [← vanishingIdeal_zeroLocus_eq_radical (K := k)]
      intro p hp
      apply mem_vanishingIdeal_iff.mpr
      intro x hx
      rw [zeroLocus_span] at hx
      by_cases hx0 : x = 0
      · subst x; exact hp
      obtain ⟨j,hj⟩ := h x hx0
      exact (hj (hx _ ⟨j,rfl⟩)).elim
  have hh := Ideal.height_le_ncard_of_mem_minimalPrimes_span (Set.finite_range q) hm
  have hl : RingHom.ker (bind₁ (cut k (Finset.univ : Finset ι))) ≤ M := by
    intro p hp
    rw [RingHom.mem_ker] at hp
    simpa [aeval_bind₁, cut, Pi.zero_def, M, RingHom.mem_ker] using
      congrArg (aeval (0 : ι → k)) hp
  have := (height_cut k (Finset.univ : Finset ι)).trans ((Ideal.height_mono hl).trans hh)
  rw [Finset.card_univ, Nat.cast_le] at this
  apply hlt.not_ge
  apply this.trans
  rw [← Set.image_univ, ← Nat.card_eq_fintype_card, ← Set.ncard_univ]
  exact Set.ncard_image_le

open Submodule

private def stepSpace (k : Type*) [Field k] [Algebra k F] (t : F) : Submodule k F :=
  1 ⊔ span k {t}

private theorem step_fg (t : F) : (stepSpace k t).FG := by
  unfold stepSpace
  rw [one_eq_span]
  exact (fg_span_singleton _).sup (fg_span_singleton _)

private theorem step_mono (t : F) (W : Submodule k F) :
    Monotone (fun n : ℕ => stepSpace k t ^ n * W) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [pow_succ', mul_assoc, stepSpace, Submodule.sup_mul, one_mul]
  exact le_sup_left


private theorem step_succ (t : F) (W : Submodule k F) (n : ℕ) :
    stepSpace k t ^ (n+1) * W ≤ W ⊔ span k {t} * (stepSpace k t ^ n * W) := by
  rw [pow_succ', mul_assoc, stepSpace, Submodule.sup_mul, one_mul]
  refine sup_le ?_ le_sup_right
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' (1 ⊔ span k {t}), mul_assoc, Submodule.sup_mul, one_mul]
    exact (sup_le ih le_sup_right).trans (sup_le_sup_left
      (mul_le_mul_right le_sup_left _) _)

open scoped Pointwise in
private theorem split_step (t : F) (W : Submodule k F) (m n : ℕ) :
    stepSpace k t ^ (m+n) * W ≤ stepSpace k t ^ m * W ⊔
      span k {t ^ m} * (stepSpace k t ^ n * W) := by
  induction m with
  | zero => simp [← one_eq_span]
  | succ m ih =>
    rw [Nat.succ_add]
    apply (step_succ t W _).trans
    refine sup_le (le_trans ?_ le_sup_left) ((mul_le_mul_right ih (span k {t})).trans ?_)
    · simpa using step_mono t W (Nat.zero_le (m+1))
    rw [Submodule.mul_sup, ← mul_assoc (span k {t}) (span k {t ^ m}), span_mul_span,
        Set.singleton_mul_singleton, ← pow_succ']
    refine sup_le_sup ?_ le_rfl
    rw [pow_succ' (stepSpace k t), mul_assoc, stepSpace, Submodule.sup_mul, one_mul]
    exact le_sup_right

private theorem rank_add (t : F) {W : Submodule k F} (hw : W.FG) (m n : ℕ) :
    finrank k ↥(stepSpace k t ^ (m+n) * W) ≤
    finrank k ↥(stepSpace k t ^ m * W) + finrank k ↥(stepSpace k t ^ n * W) := by
  let A := stepSpace k t ^ m * W
  let B := stepSpace k t ^ n * W
  let f := LinearMap.mulLeft k (t ^ m)
  have ha : Module.Finite k A := .of_fg (((step_fg t).pow _).mul hw)
  have hb : Module.Finite k B := .of_fg (((step_fg t).pow _).mul hw)
  have h := split_step t W m n
  rw [show span k {t ^ m} * B = B.map f by ext; exact mem_span_singleton_mul] at h
  apply (finrank_mono h).trans
  have := finrank_sup_add_finrank_inf_eq A (B.map f)
  have := finrank_map_le f B
  change finrank k ↥(A ⊔ B.map f) ≤ finrank k A + finrank k B
  omega

private theorem rank_choice (r : ℕ → ℕ) (ha : ∀ a b, r (a+b) ≤ r a + r b)
    (h0 : 0 < r 0) (d m c : ℕ) (hd : 0 < d) (hm : d < m) :
    ∃ n, r (n*d+c) < m * r n := by
  by_cases hb : BddAbove (Set.range r)
  · obtain ⟨n,hn⟩ := Nat.sSup_mem (Set.range_nonempty r) hb
    have hh (i : ℕ) : r i ≤ r n := hn.symm ▸ le_csSup hb (Set.mem_range_self i)
    exact ⟨n, (hh _).trans_lt (by nlinarith [hh 0])⟩
  · obtain ⟨n,hn⟩ : ∃ n, r c < r n := by
      by_contra! h
      exact hb ⟨r c, by rintro _ ⟨i,rfl⟩; exact h i⟩
    have h (i : ℕ) : r (n*i+c) ≤ i * r n + r c := by
      induction i with
      | zero => simp
      | succ i ih =>
        rw [Nat.mul_succ, add_right_comm]
        exact (ha _ _).trans (by nlinarith)
    exact ⟨n, (h d).trans_lt (by nlinarith)⟩

private theorem normalization (ht : Algebra.trdeg k F = 1) (A : Subalgebra k F)
    [Algebra.FiniteType k A] :
    ∃ (t : F) (B : Set F), B.Finite ∧ B ⊆ A ∧
      ∀ W : Submodule k F, B ⊆ W → A.toSubmodule ≤ ⨆ n : ℕ, stepSpace k t ^ n * W := by
  classical
  obtain ⟨s,g,hinj,hfin⟩ := exists_finite_inj_algHom_of_fg k A
  have hi := (algebraicIndependent_X (Fin s) k).map' (f := A.val.comp g)
    (Subtype.val_injective.comp hinj)
  have hs := hi.lift_cardinalMk_le_trdeg
  rw [ht] at hs
  simp at hs
  have hxs : ∃ t : F, ∀ i, (g (X i) : F) = t := by
    cases s with
    | zero => exact ⟨0, fun i => Fin.elim0 i⟩
    | succ s =>
      have : s = 0 := by omega
      subst s
      exact ⟨g (X 0), fun i => by rw [show i = 0 by omega]⟩
  obtain ⟨t,htg⟩ := hxs
  let := g.toRingHom.toAlgebra
  have hf : Module.Finite (MvPolynomial (Fin s) k) A := hfin
  obtain ⟨b,hb⟩ := hf.fg_top
  refine ⟨t, Subtype.val '' (b : Set A), b.finite_toSet.image _, ?_, ?_⟩
  · rintro _ ⟨z,_,rfl⟩; exact z.property
  intro W hw
  let V := fun n : ℕ => stepSpace k t ^ n * W
  let U := ⨆ n, V n
  have hmul (p : MvPolynomial (Fin s) k) (y : F) (hy : y ∈ U) :
      (g p : F) * y ∈ U := by
    induction p using MvPolynomial.induction_on with
    | C a =>
      rw [show C a = algebraMap k (MvPolynomial (Fin s) k) a from rfl, g.commutes]
      simpa [Algebra.smul_def] using U.smul_mem a hy
    | add p q hp hq => simpa [add_mul] using U.add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul, Subalgebra.coe_mul, htg, mul_comm _ t, mul_assoc]
      obtain ⟨n,hn⟩ := (mem_iSup_of_directed V (step_mono t W).directed_le).mp hp
      apply (le_iSup V (n+1) : V (n+1) ≤ U)
      unfold V
      rw [pow_succ', mul_assoc]
      exact mul_mem_mul (show t ∈ stepSpace k t from
        (le_sup_right : span k {t} ≤ stepSpace k t) (subset_span (Set.mem_singleton t))) hn
  intro x hx
  let z : A := ⟨x,hx⟩
  have hz : z ∈ span (MvPolynomial (Fin s) k) (b : Set A) := by rw [hb]; trivial
  change (z : F) ∈ U
  clear_value z
  induction hz using Submodule.span_induction with
  | mem y hy =>
    apply (le_iSup V 0 : V 0 ≤ U)
    simpa [V] using hw (show (y : F) ∈ Subtype.val '' (b : Set A) from ⟨y,hy,rfl⟩)
  | zero => exact U.zero_mem
  | add _ _ _ _ hx hy => exact U.add_mem hx hy
  | smul p y _ hy =>
    rw [Algebra.smul_def]
    exact hmul p _ hy

private theorem spaces (ht : Algebra.trdeg k F = 1) {S : Set F} (hs : S.Finite)
    {d m : ℕ} (hd : 0 < d) (hm : d < m) :
    ∃ V U : Submodule k F, V.FG ∧ U.FG ∧ finrank k U < m * finrank k V ∧
      ∀ a ∈ S, ∀ x ∈ V ^ d, a * x ∈ U := by
  let A := Algebra.adjoin k S
  have : Algebra.FiniteType k A := Algebra.FiniteType.adjoin_of_finite hs
  obtain ⟨t,B,hb,hba,hgen⟩ := normalization ht A
  let W := span k (insert 1 (S ∪ B))
  have hw : W.FG := fg_span ((hs.union hb).insert _)
  have hw1 : (1 : F) ∈ W := subset_span (Set.mem_insert _ _)
  have hws : S ⊆ W := fun _ ha => subset_span (.inr (.inl ha))
  have hwa : W ≤ A.toSubmodule :=
    span_le.mpr (Set.insert_subset (A.one_mem) (Set.union_subset Algebra.subset_adjoin hba))
  have hh : W * W ^ d ≤ A.toSubmodule := by
    have hpow (i : ℕ) : W ^ i ≤ A.toSubmodule := by
      induction i with
      | zero => rw [pow_zero]; exact one_le.mpr A.one_mem
      | succ i ih =>
        rw [pow_succ]
        exact mul_le.mpr fun _ hx _ hy => A.mul_mem (ih hx) (hwa hy)
    rw [← pow_succ']
    exact hpow _
  let V := fun n : ℕ => stepSpace k t ^ n * W
  have hv (n : ℕ) : (V n).FG := ((step_fg t).pow _).mul hw
  have hc := (fg_iff_compact _).mp (hw.mul (hw.pow d))
  obtain ⟨_,⟨c,rfl⟩,hc⟩ := (isCompactElement_iff_le_of_directed_sSup_le _).mp hc
    (Set.range V) (Set.range_nonempty _) (step_mono t W).directed_le.directedOn_range
    (hh.trans (hgen W (fun _ ha => subset_span (.inr (.inr ha)))))
  have h0 : 0 < finrank k (V 0) := by
    have := Module.Finite.of_fg hw
    have : Nontrivial W := ⟨⟨⟨1,hw1⟩, 0, by simp⟩⟩
    change 0 < finrank k ↥(stepSpace k t ^ 0 * W)
    rw [pow_zero, one_mul]
    exact finrank_pos
  obtain ⟨n,hn⟩ := rank_choice (fun i => finrank k (V i)) (rank_add t hw) h0 d m c hd hm
  refine ⟨V n, V (n*d+c), hv _, hv _, hn, ?_⟩
  intro a ha x hx
  have he : W * V n ^ d ≤ V (n*d+c) := by
    unfold V
    rw [mul_pow, ← pow_mul, pow_add, mul_assoc, mul_left_comm W]
    exact mul_le_mul_right hc _
  exact he (mul_mem_mul (hws ha) hx)

private theorem eval_mem {d : ℕ} {P : MvPolynomial ι F} (hp : P.IsHomogeneous d)
    {V U : Submodule k F} (h : ∀ a ∈ P.coeff '' (P.support : Set (ι →₀ ℕ)),
      ∀ y ∈ V ^ d, a * y ∈ U) (x : ι → F) (hx : ∀ i, x i ∈ V) :
    eval x P ∈ U := by
  classical
  rw [eval_eq]
  apply U.sum_mem
  intro b hb
  apply h _ ⟨b,hb,rfl⟩
  have he : b.degree = d := by
    by_contra hn
    exact (mem_support_iff.mp hb) (hp.coeff_eq_zero hn)
  rw [← he, Finsupp.degree_apply]
  generalize b.support = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, pow_add]
    exact mul_mem_mul (V.pow_mem_pow (hx i) _) ih

private def tuple {J : Type*} [Fintype J] (b : J → F) (x : ι × J → k) (i : ι) : F :=
  ∑ j, x (i,j) • b j

private theorem coordinate {J : Type*} [Fintype J] (b : J → F) (P : MvPolynomial ι F)
    (l : F →ₗ[k] k) :
    ∃ q : MvPolynomial (ι × J) k, ∀ x : ι × J → k,
      aeval x q = l (eval (tuple b x) P) := by
  induction P using MvPolynomial.induction_on generalizing l with
  | C a => exact ⟨C (l a), fun x => by simp⟩
  | add p q hp hq =>
    obtain ⟨u,hu⟩ := hp l
    obtain ⟨v,hv⟩ := hq l
    exact ⟨u+v, fun x => by simp only [map_add, hu, hv]⟩
  | mul_X p i hp =>
    choose q hq using fun j => hp (l.comp (LinearMap.mulRight k (b j)))
    refine ⟨∑ j, X (i,j) * q j, fun x => ?_⟩
    simp only [map_sum, map_mul, aeval_X, hq, LinearMap.comp_apply,
      LinearMap.mulRight_apply, eval_X]
    unfold tuple
    rw [Finset.mul_sum, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_smul_comm, map_smul, smul_eq_mul]

private theorem solve [IsAlgClosed k] [Fintype ι] {d : ℕ} (hd : 0 < d)
    (P : MvPolynomial ι F) (hp : P.IsHomogeneous d)
    (V U : Submodule k F) [Module.Finite k V] [Module.Finite k U]
    (hlt : finrank k U < Fintype.card ι * finrank k V)
    (h : ∀ a ∈ P.coeff '' (P.support : Set (ι →₀ ℕ)), ∀ y ∈ V ^ d, a * y ∈ U) :
    ∃ x : ι → F, x ≠ 0 ∧ eval x P = 0 := by
  classical
  let B := finBasis k V
  let b := fun j => (B j : F)
  let D := finBasis k U
  obtain ⟨r,hr⟩ := LinearMap.exists_leftInverse_of_injective U.subtype
    (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  choose q hq using fun j => coordinate b P ((D.coord j).comp r)
  have hq0 (j) : aeval (0 : ι × Fin (finrank k V) → k) (q j) = 0 := by
    rw [hq, show tuple b (0 : ι × Fin (finrank k V) → k) = 0 by ext; simp [tuple],
      eval_zero, constantCoeff_eq, hp.coeff_eq_zero (by simp [hd.ne]), map_zero]
  obtain ⟨x,hx,hqx⟩ := common_zero q hq0 (by simpa using hlt)
  refine ⟨tuple b x, ?_, ?_⟩
  · intro he
    apply hx
    funext ⟨i,j⟩
    have hi : B.equivFun.symm (fun a => x (i,a)) = 0 := by
      apply V.subtype_injective
      rw [Basis.equivFun_symm_apply, map_sum, map_zero]
      simp only [map_smul]
      exact congrFun he i
    have hh := congrArg B.equivFun hi
    rw [LinearEquiv.apply_symm_apply, map_zero] at hh
    exact congrFun hh j
  · have hy : eval (tuple b x) P ∈ U :=
      eval_mem hp h _ fun i => V.sum_mem fun j _ => V.smul_mem _ (B j).property
    let y : U := ⟨_,hy⟩
    have hry : r (U.subtype y) = y := LinearMap.congr_fun hr y
    suffices y = 0 from congrArg U.subtype this
    apply D.ext_elem_iff.mpr
    intro j
    rw [map_zero, Finsupp.zero_apply]
    have hj := hqx j
    rw [hq, LinearMap.comp_apply] at hj
    change D.coord j (r (U.subtype y)) = 0 at hj
    rw [hry] at hj
    exact hj

end
end GeoVolumeTwo.Tsen

/-- Every field of transcendence degree one over an algebraically closed field is C₁. -/
theorem GeoVolumeTwo.etaTsen (k F : Type*) [Field k] [Field F] [Algebra k F]
    [IsAlgClosed k] (ht : Algebra.trdeg k F = 1) (ι : Type*) [Fintype ι]
    (d : ℕ) (hd : 0 < d) (hm : d < Fintype.card ι) (P : MvPolynomial ι F)
    (hp : P.IsHomogeneous d) : ∃ x : ι → F, x ≠ 0 ∧ eval x P = 0 := by
  obtain ⟨V,U,hv,hu,hlt,h⟩ := GeoVolumeTwo.Tsen.spaces ht
    (P.support.finite_toSet.image P.coeff) hd hm
  have := Module.Finite.of_fg hv
  have := Module.Finite.of_fg hu
  exact GeoVolumeTwo.Tsen.solve hd P hp V U hlt h
