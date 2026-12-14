import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Net
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Controlled
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.FiniteModels
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Substitute
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Quant
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Word
import Mathlib.Data.Finsupp.Multiset
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Data.Nat.Choose.Bounds
import Batteries.Tactic.OpenPrivate

open Filter
open scoped BigOperators

namespace LocalUniformity.Net

noncomputable section

open NetSpec FiniteModelsSpec WordSpec
open private modelClass rationalBasis_mono pow_add_bound mul_exp_bound add_exp_bound
  observable_lipschitz from MathGenome.Internal.LocalUniformity.LocalUniformity2026.FiniteModels
open private basis_respectsFiltration chainDistance_le_stepCost quotientDistance_le
  orderedChart_one exp_neg_eq_inv from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ChainMetric
open private mem_tail_iff_coords from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Basis
open private exp_zero factor factor_adapted factor_nat_grid factor_grid_int wordPrefix
  prefix_congr prefix_grid_trim extendCoefficients taylor_eq_prefix from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Word

private theorem exp_one_of_zero (G : NilpotentLieGroup) : G.exp 0 = 1 :=
  exp_zero Bch.integerPower G

private theorem log_zero_of_one (G : NilpotentLieGroup) : G.log 1 = 0 := by
  rw [← exp_one_of_zero G]
  exact (Bch.diffeomorphism G).1 0

theorem test_translate : translateStatement := Controlled.test_translate
theorem test_contract : contractStatement := Controlled.test_contract

private theorem ordered_tail {k d : ℕ} (A : Model k d) (i : ℕ) (g : A.group.G) :
    g ∈ A.space.layer i ↔ ∀ j : Fin d, j.val < A.layerStart i → A.basis.orderedChart g j = 0 := by
  have ht : A.space.lieLayer i =
      (basisTail (fun j => A.basis.basis j) (A.layerStart i) : Set A.group.Algebra) :=
    (Nat.find_spec (A.basis.adapted_tail i)).2
  have hlog : A.group.log g ∈ basisTail (fun j => A.basis.basis j) (A.layerStart i) ↔
      g ∈ A.space.layer i := by
    rw [← SetLike.mem_coe, ← ht]
    change A.group.exp (A.group.log g) ∈ A.space.layer i ↔ _
    rw [(Bch.diffeomorphism A.group).2.1]
  rw [← hlog, mem_tail_iff_coords]
  let E := orderedExponential (fun j => A.basis.basis j)
  let x := A.basis.orderedChart g
  let y : Fin d → ℝ := fun j => A.basis.basis.repr (A.group.log g) j
  have hEx : E x = g := A.basis.orderedChart.symm_apply_apply g
  have hEy : A.group.exp (A.basis.basis.equivFun.symm y) = g := by
    change A.group.exp (A.basis.basis.equivFun.symm
      (A.basis.basis.equivFun (A.group.log g))) = g
    rw [LinearEquiv.symm_apply_apply, (Bch.diffeomorphism A.group).2.1]
  constructor
  · intro hy j hj
    obtain ⟨p, hp, he⟩ := (Basis.triangularChartLaws A.basis).2.1 j
    have h := he (fun q => y q.2)
    change A.basis.orderedChart (A.group.exp (A.basis.basis.equivFun.symm y)) j =
      y j + (p.eval fun q => y q.2) at h
    rw [hEy] at h
    rw [h, show y j = 0 from hy j hj, zero_add]
    have hzero := he (0 : Unit × Fin d → ℝ)
    simp only [Pi.zero_apply, zero_add] at hzero
    have hp0 : (p.eval fun q => y q.2) = p.eval 0 :=
      HaarSubgroupGeometry.correctionCongr (fun a ha => (hp a ha).2)
        (fun q hq => hy q.2 ((show q.2.val < j.val from hq).trans hj))
    rw [hp0, ← hzero]
    simp [exp_one_of_zero, orderedChart_one]
  · intro hx j hj
    obtain ⟨p, hp, he⟩ := (Basis.triangularChartLaws A.basis).1 j
    have h := he (fun q => x q.2)
    change A.basis.basis.repr (A.group.log (E x)) j = x j + (p.eval fun q => x q.2) at h
    rw [hEx] at h
    rw [h, show x j = 0 from hx j hj, zero_add]
    have hp0 : (p.eval fun q => x q.2) = p.eval 0 :=
      HaarSubgroupGeometry.correctionCongr (fun a ha => (hp a ha).2)
        (fun q hq => hx q.2 ((show q.2.val < j.val from hq).trans hj))
    have hzero := he (0 : Unit × Fin d → ℝ)
    simp only [Pi.zero_apply, zero_add] at hzero
    rw [hp0, ← hzero]
    simp [orderedExponential, exp_one_of_zero, log_zero_of_one]

private theorem layer_box {k d : ℕ} (A : Model k d) (i : ℕ) (g : A.group.G)
    (hg : g ∈ A.space.layer i) :
    ∃ x : Fin d → ℝ, ‖x‖ ≤ 1 ∧
      let b := orderedExponential (fun j => A.basis.basis j) x
      b ∈ A.space.layer i ∧ g⁻¹ * b ∈ A.space.lattice := by
  let B := A.basis
  let E := orderedExponential (fun j => B.basis j)
  obtain ⟨_, ⟨⟨x, hx, rfl⟩, hcoset⟩, _⟩ :=
    HaarBox.uniqueRepresentatives B (QuotientGroup.mk g)
  have hgamma := QuotientGroup.eq.mp hcoset.symm
  -- The ordered coordinates of the inverse lattice factor are still integers.
  obtain ⟨v, hv⟩ : (g⁻¹ * E x)⁻¹ ∈ Set.range (fun z : Fin d → ℤ => E (fun j => (z j : ℝ))) := by
    rw [B.integral]
    exact A.space.lattice.inv_mem hgamma
  have hprod : E x * E (fun j => (v j : ℝ)) = g := by
    change E (fun j => (v j : ℝ)) = (g⁻¹ * E x)⁻¹ at hv
    rw [hv, mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul, inv_inv]
  have hfirst (j : Fin d) (hj : j.val < A.layerStart i) : x j = 0 ∧ v j = 0 := by
    induction j using (InvImage.wf Fin.val Nat.lt_wfRel.wf).induction with
    | h j ih =>
      obtain ⟨p, hp, he⟩ := (Basis.triangularChartLaws B).2.2.1 j
      let a (q : Bool × Fin d) := if q.1 then (v q.2 : ℝ) else x q.2
      have h := he a
      change B.orderedChart (E x * E (fun j => (v j : ℝ))) j =
        x j + (v j : ℝ) + p.eval a at h
      rw [hprod] at h
      have h' := h
      have hz : p.eval a = p.eval 0 := by
        apply HaarSubgroupGeometry.correctionCongr (fun α hα => (hp α hα).2)
        intro q hq
        have hq' := ih q.2 hq ((show q.2.val < j.val from hq).trans hj)
        simp [a, hq'.1, hq'.2]
      have hz' : p.eval 0 = 0 := by
        have H := he 0
        simp [orderedExponential, exp_one_of_zero, orderedChart_one] at H
        simpa using H.symm
      rw [(ordered_tail A i g).mp hg j hj, hz, hz', add_zero] at h'
      have hf := congrArg Int.floor h'
      rw [Int.floor_zero, Int.floor_add_intCast, Int.floor_eq_zero_iff.mpr (hx j (Set.mem_univ j)),
        zero_add] at hf
      simp [← hf] at h'
      exact ⟨h'.symm, hf.symm⟩
  refine ⟨x, (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun j => ?_), ?_, hgamma⟩
  · have hj := hx j (Set.mem_univ j)
    exact (Real.norm_of_nonneg hj.1).trans_le hj.2.le
  · apply (ordered_tail A i (E x)).mpr
    intro j hj
    change B.orderedChart (B.orderedChart.symm x) j = 0
    rw [Equiv.apply_symm_apply]
    exact (hfirst j hj).1

private theorem taylor_sample {k : ℕ} {G : NilpotentLieGroup} (c : Fin (k + 1) → G.G)
    (j : Fin (k + 1)) :
    taylorWord 1 c (j.val : ℝ) = wordPrefix 1 (extendCoefficients c) j.val (j.val : ℝ) * c j := by
  rw [taylor_eq_prefix]
  have h := prefix_grid_trim Bch.integerPower (r := (1 : ℝ)) one_ne_zero
    (extendCoefficients c) j.isLt
  simpa only [one_mul, extendCoefficients, dite_eq_left j.isLt, Fin.eta] using h

private theorem reduction_step {k d : ℕ} (A : Model k d)
    (p : A.space.AdaptedPolynomial) (m : Fin (k + 1))
    (c : TaylorCoefficients A.space.toFilteredLieGroup)
    (hc : taylorWord 1 c.coefficient = FilteredLieGroup.AdaptedPolynomial.eval p) :
    ∃ q : A.space.AdaptedPolynomial, ∃ e : TaylorCoefficients A.space.toFilteredLieGroup,
      taylorWord 1 e.coefficient = FilteredLieGroup.AdaptedPolynomial.eval q ∧
      (∀ j < m, e.coefficient j = c.coefficient j) ∧
      (∃ x : Fin d → ℝ, ‖x‖ ≤ 1 ∧
        e.coefficient m = orderedExponential (fun j => A.basis.basis j) x) ∧
      ∀ n : ℤ, (QuotientGroup.mk (FilteredLieGroup.AdaptedPolynomial.eval q (n : ℝ)) :
        A.space.Quotient) = QuotientGroup.mk (FilteredLieGroup.AdaptedPolynomial.eval p (n : ℝ)) := by
  classical
  let E := orderedExponential (fun j => A.basis.basis j)
  obtain ⟨x, hx, hb, hγ⟩ := layer_box A m (c.coefficient m) (c.mem_layer m)
  let γ := (c.coefficient m)⁻¹ * E x
  let f := factor (N := A.group) 1 m.val γ
  have hγlayer : γ ∈ A.space.layer m :=
    (A.space.layer m).mul_mem ((A.space.layer m).inv_mem (c.mem_layer m)) hb
  have hf := factor_adapted Bch.logarithmFiltration Bch.diffeomorphism
    (F := A.space.toFilteredLieGroup) 1 (j := m.val) (c := γ) hγlayer
  obtain ⟨q, hq⟩ := (Word.adaptedGroup A.group k A.space.toFilteredLieGroup).2.1
    _ _ ⟨p, rfl⟩ hf
  obtain ⟨e, he, _⟩ := Word.taylor A.group k A.space.toFilteredLieGroup 1 zero_lt_one _ ⟨q, rfl⟩
  have hfactor (j : Fin (k + 1)) : f (j.val : ℝ) = γ ^ j.val.choose m.val := by
    simpa only [one_mul] using factor_nat_grid Bch.integerPower one_ne_zero γ m.val j.val
  have hsample (j : Fin (k + 1)) :=
    congrFun (he.trans hq) (j.val : ℝ)
  have hpref (j : Fin (k + 1)) (hj : ∀ i < j, e.coefficient i = c.coefficient i) :
      wordPrefix 1 (extendCoefficients e.coefficient) j.val (j.val : ℝ) =
        wordPrefix 1 (extendCoefficients c.coefficient) j.val (j.val : ℝ) := by
    apply prefix_congr
    intro i hi
    have hi' : i < k + 1 := hi.trans j.isLt
    simpa only [extendCoefficients, dite_eq_left hi'] using hj ⟨i, hi'⟩ hi
  have hbefore (j : Fin (k + 1)) (hj : j < m) : e.coefficient j = c.coefficient j := by
    induction j using (InvImage.wf Fin.val Nat.lt_wfRel.wf).induction with
    | h j ih =>
      have H := hsample j
      change taylorWord 1 e.coefficient (j.val : ℝ) =
        FilteredLieGroup.AdaptedPolynomial.eval p (j.val : ℝ) * f (j.val : ℝ) at H
      rw [← hc, taylor_sample, taylor_sample, hpref j (fun i hi => ih i hi (hi.trans hj)),
        hfactor, Nat.choose_eq_zero_of_lt hj, pow_zero, mul_one] at H
      exact mul_left_cancel H
  refine ⟨q, e, he, hbefore, ⟨x, hx, ?_⟩, ?_⟩
  · have H := hsample m
    change taylorWord 1 e.coefficient (m.val : ℝ) =
      FilteredLieGroup.AdaptedPolynomial.eval p (m.val : ℝ) * f (m.val : ℝ) at H
    rw [← hc, taylor_sample, taylor_sample, hpref m (fun i hi => hbefore i hi),
      hfactor, Nat.choose_self, pow_one, mul_assoc, show γ = (c.coefficient m)⁻¹ * E x from rfl, mul_inv_cancel_left] at H
    exact mul_left_cancel H
  · intro n
    apply QuotientGroup.eq.mpr
    have H := congrFun hq (n : ℝ)
    change FilteredLieGroup.AdaptedPolynomial.eval q (n : ℝ) =
      FilteredLieGroup.AdaptedPolynomial.eval p (n : ℝ) * f (n : ℝ) at H
    rw [H, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
    apply A.space.lattice.inv_mem
    have hf' : f (n : ℝ) = γ ^ Ring.choose n m.val := by
      simpa only [one_mul] using factor_grid_int Bch.integerPower one_ne_zero γ m.val n
    rw [hf']
    exact A.space.lattice.zpow_mem hγ _

private theorem reduceOrderedTaylor {k d : ℕ} (A : Model k d) (p : A.space.AdaptedPolynomial) :
    ∃ c : TaylorCoefficients A.space.toFilteredLieGroup,
      (∀ j, ∃ x : Fin d → ℝ, ‖x‖ ≤ 1 ∧
        c.coefficient j = orderedExponential (fun i => A.basis.basis i) x) ∧
      ∀ n : ℤ, (QuotientGroup.mk (taylorWord 1 c.coefficient (n : ℝ)) :
        A.space.Quotient) = QuotientGroup.mk (FilteredLieGroup.AdaptedPolynomial.eval p (n : ℝ)) := by
  have h (m : ℕ) (hm : m ≤ k + 1) :
      ∃ (q : A.space.AdaptedPolynomial) (c : TaylorCoefficients A.space.toFilteredLieGroup),
        taylorWord 1 c.coefficient = FilteredLieGroup.AdaptedPolynomial.eval q ∧
        (∀ j : Fin (k + 1), j.val < m → ∃ x : Fin d → ℝ, ‖x‖ ≤ 1 ∧
          c.coefficient j = orderedExponential (fun i => A.basis.basis i) x) ∧
        ∀ n : ℤ, (QuotientGroup.mk (FilteredLieGroup.AdaptedPolynomial.eval q (n : ℝ)) :
          A.space.Quotient) = QuotientGroup.mk (FilteredLieGroup.AdaptedPolynomial.eval p (n : ℝ)) := by
    induction m with
    | zero =>
      obtain ⟨c, hc, _⟩ := Word.taylor A.group k A.space.toFilteredLieGroup 1 zero_lt_one
        _ ⟨p, rfl⟩
      exact ⟨p, c, hc, by simp, fun _ => rfl⟩
    | succ m ih =>
      obtain ⟨q, c, hc, hb, hcoset⟩ := ih (Nat.le_of_succ_le hm)
      let j : Fin (k + 1) := ⟨m, hm⟩
      obtain ⟨s, e, he, hbefore, hthis, hs⟩ := reduction_step A q j c hc
      refine ⟨s, e, he, ?_, fun n => (hs n).trans (hcoset n)⟩
      intro i hi
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | heq
      · rw [hbefore i hlt]
        exact hb i hlt
      · exact (Fin.ext heq : i = j) ▸ hthis
  obtain ⟨q, c, hc, hb, hcoset⟩ := h (k + 1) le_rfl
  refine ⟨c, fun j => hb j j.isLt, ?_⟩
  simpa only [hc] using hcoset

theorem reduce_taylor : reduceTaylorStatement := by
  intro k
  obtain ⟨_, C, hChart⟩ := Chart.coordinateChanges.{0,0} k k
  obtain ⟨a, ha⟩ := Grids.budget.2.2 C 1 1
  refine ⟨a, ?_⟩
  intro d M hM A hA p
  let m := ⌊M⌋₊
  let t := 2 + (d : ℝ) + Real.log (2 * M)
  have hm : 1 ≤ m := Nat.le_floor (show ((1 : ℕ) : ℝ) ≤ M by push_cast; linarith)
  have hml : (m : ℝ) ≤ M := Nat.floor_le (by linarith)
  have htlog : 0 ≤ Real.log (2 * M) := Real.log_nonneg (by linarith)
  have hd : (d : ℝ) ≤ t := by dsimp [t]; linarith
  have ht : 2 ≤ t := by dsimp [t]; linarith [Nat.cast_nonneg (α := ℝ) d]
  have hmt : (m : ℝ) ≤ Real.exp t := by
    refine hml.trans ((show M ≤ 2 * M by linarith).trans ?_)
    rw [← Real.exp_log (show 0 < 2 * M by positivity)]
    exact Real.exp_le_exp.mpr (by dsimp [t]; linarith)
  obtain ⟨_, _, _, hLog, _, _, _⟩ := hChart A.group d m A.space.toFilteredLieGroup
    A.basis.basis (modelClass A) hm hA (basis_respectsFiltration A.basis)
  obtain ⟨_, _, _, _, _, hbounds⟩ := hLog
  obtain ⟨c, hc, hcoset⟩ := reduceOrderedTaylor A p
  refine ⟨c, fun j => ?_, hcoset⟩
  obtain ⟨x, hx, hcx⟩ := hc j
  have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm
  rw [hcx]
  exact (hbounds x (hx.trans hmr)).1.trans (ha t d m ht hm (by simpa using hd) (by simpa using hmt))

private theorem product_estimates {ι : Type} (l : Multiset ι) (x y : ι → ℝ) {R E : ℝ}
    (hR : 1 ≤ R) (hE : 0 ≤ E)
    (hx : ∀ i, ‖x i‖ ≤ R) (hy : ∀ i, ‖y i‖ ≤ R) (hd : ∀ i, ‖x i - y i‖ ≤ E) :
    ‖(l.map x).prod‖ ≤ R ^ l.card ∧
      ‖(l.map x).prod - (l.map y).prod‖ ≤ (l.card : ℝ) * R ^ l.card * E := by
  induction l using Multiset.induction_on with
  | empty => simp
  | cons i l ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    constructor
    · rw [norm_mul, pow_succ]
      calc
        _ ≤ R * R ^ l.card := mul_le_mul (hx i) ih.1 (norm_nonneg _) (by linarith)
        _ = _ := mul_comm ..
    · let a := (l.map x).prod
      let b := (l.map y).prod
      have he : x i * a - y i * b = (x i - y i) * a + y i * (a - b) := by ring
      change ‖x i * a - y i * b‖ ≤ _
      rw [he]
      calc
        _ ≤ ‖(x i - y i) * a‖ + ‖y i * (a - b)‖ := norm_add_le _ _
        _ ≤ E * R ^ l.card + R * ((l.card : ℝ) * R ^ l.card * E) := by
          simp only [norm_mul]
          exact add_le_add (mul_le_mul (hd i) ih.1 (norm_nonneg _) hE)
            (mul_le_mul (hy i) ih.2 (norm_nonneg _) (by linarith))
        _ ≤ (l.card.succ : ℝ) * R ^ l.card.succ * E := by
          rw [Nat.cast_succ, pow_succ]
          nlinarith [mul_nonneg (mul_nonneg (by linarith : 0 ≤ R - 1)
            (pow_nonneg (by linarith : 0 ≤ R) l.card)) hE]

private theorem support_card_le {ι : Type} [Fintype ι] (p : MvPolynomial ι ℚ)
    (D : ℕ) (hD : p.totalDegree ≤ D) :
    p.support.card ≤ (D + 1) ^ Fintype.card ι := by
  classical
  have hindex (a : p.support) (i : ι) : a.val i < D + 1 := by
    apply Nat.lt_succ_of_le
    by_cases hi : i ∈ a.val.support
    · exact (Finset.single_le_sum (fun j _ => Nat.zero_le (a.val j)) hi).trans
        ((MvPolynomial.le_totalDegree a.property).trans hD)
    · simp [Finsupp.notMem_support_iff.mp hi]
  let code (a : p.support) (i : ι) : Fin (D + 1) := ⟨a.val i, hindex a i⟩
  have hinj : Function.Injective code := by
    intro a b h
    exact Subtype.ext (Finsupp.ext fun i => congrArg (fun f => (f i).val) h)
  simpa using Fintype.card_le_of_injective code hinj

private theorem norm_rat_le_height (q : ℚ) :
    ‖(q : ℝ)‖ ≤ (RationalOpsSpec.height q : ℝ) := by
  rw [Rat.cast_def, norm_div, Real.norm_natCast, Real.norm_eq_abs, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  exact (div_le_self (by positivity) (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr q.den_nz)).trans
    (by exact_mod_cast le_max_left q.num.natAbs q.den)

private theorem polynomial_estimates {ι : Type} [Fintype ι] (p : MvPolynomial ι ℚ)
    {D H : ℕ} (hD : p.totalDegree ≤ D) (hH : ∀ a, RationalOpsSpec.height (p.coeff a) ≤ H)
    (x y : ι → ℝ) {R E : ℝ} (hR : 1 ≤ R) (hE : 0 ≤ E)
    (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) (hd : ‖x - y‖ ≤ E) :
    let K : ℝ := (H : ℝ) * ((D + 1 : ℕ) ^ Fintype.card ι : ℕ)
    ‖ChartSpec.eval p x‖ ≤ K * R ^ D ∧
      ‖ChartSpec.eval p x - ChartSpec.eval p y‖ ≤ K * D * R ^ D * E := by
  classical
  intro K
  let v (z : ι → ℝ) (a : ι →₀ ℕ) := (a.toMultiset.map z).prod
  have eval_eq (z : ι → ℝ) :
      ChartSpec.eval p z = ∑ a ∈ p.support, (p.coeff a : ℝ) * v z a := by
    rw [ChartSpec.eval, MvPolynomial.eval₂_eq]
    apply Finset.sum_congr rfl
    intro a ha
    congr 1
    unfold v
    rw [Finsupp.toMultiset_map, Finsupp.prod_toMultiset]
    exact (Finsupp.prod_mapDomain_index (by simp) (by simp [pow_add])).symm
  have term (a : ι →₀ ℕ) (ha : a ∈ p.support) :
      ‖v x a‖ ≤ R ^ D ∧ ‖v x a - v y a‖ ≤ D * R ^ D * E := by
    have hlen : a.toMultiset.card ≤ D := by
      rw [Finsupp.card_toMultiset]
      exact (MvPolynomial.le_totalDegree ha).trans hD
    have est := product_estimates a.toMultiset x y hR hE
      (fun j => (norm_le_pi_norm x j).trans hx) (fun j => (norm_le_pi_norm y j).trans hy)
      (fun j => (norm_le_pi_norm (x - y) j).trans hd)
    have hpow := pow_le_pow_right₀ hR hlen
    have hlen' : (a.toMultiset.card : ℝ) ≤ D := by exact_mod_cast hlen
    exact ⟨est.1.trans hpow, est.2.trans (by gcongr)⟩
  have hq (a : ι →₀ ℕ) : ‖(p.coeff a : ℝ)‖ ≤ H :=
    (norm_rat_le_height _).trans (by exact_mod_cast hH a)
  have hcard : (p.support.card : ℝ) ≤ ((D + 1 : ℕ) ^ Fintype.card ι : ℕ) := by
    exact_mod_cast support_card_le p D hD
  constructor
  · rw [eval_eq]
    calc
      _ ≤ ∑ a ∈ p.support, ‖(p.coeff a : ℝ) * v x a‖ := norm_sum_le ..
      _ ≤ ∑ _a ∈ p.support, (H : ℝ) * R ^ D := by
        exact Finset.sum_le_sum fun a ha => by
          rw [norm_mul]
          exact mul_le_mul (hq a) (term a ha).1 (norm_nonneg _) (Nat.cast_nonneg _)
      _ ≤ K * R ^ D := by
        simp only [Finset.sum_const, nsmul_eq_mul, K]
        calc
          _ ≤ (((D + 1 : ℕ) ^ Fintype.card ι : ℕ) : ℝ) * (H * R ^ D) := by
            exact mul_le_mul_of_nonneg_right hcard (by positivity)
          _ = _ := by ring
  · rw [eval_eq, eval_eq, ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ a ∈ p.support, ‖(p.coeff a : ℝ) * v x a - (p.coeff a : ℝ) * v y a‖ :=
        norm_sum_le ..
      _ ≤ ∑ _a ∈ p.support, (H : ℝ) * (D * R ^ D * E) := by
        exact Finset.sum_le_sum fun a ha => by
          rw [← mul_sub, norm_mul]
          exact mul_le_mul (hq a) (term a ha).2 (norm_nonneg _) (Nat.cast_nonneg _)
      _ ≤ K * D * R ^ D * E := by
        simp only [Finset.sum_const, nsmul_eq_mul, K]
        calc
          _ ≤ (((D + 1 : ℕ) ^ Fintype.card ι : ℕ) : ℝ) * (H * (D * R ^ D * E)) := by
            exact mul_le_mul_of_nonneg_right hcard (by positivity)
          _ = _ := by ring

private theorem boundedMap_estimates {ι : Type} [Fintype ι] {d M D C : ℕ}
    {f : (ι → ℝ) → Fin d → ℝ} (hf : ChartSpec.BoundedMap d M D C f)
    (x y : ι → ℝ) {R E : ℝ} (hR : 1 ≤ R) (hE : 0 ≤ E)
    (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) (hd : ‖x - y‖ ≤ E) :
    let K : ℝ := (GridsSpec.budget d M C : ℝ) * ((D + 1 : ℕ) ^ Fintype.card ι : ℕ)
    ‖f x‖ ≤ K * R ^ D ∧ ‖f x - f y‖ ≤ K * D * R ^ D * E := by
  intro K
  obtain ⟨p, hp, hh, _, he, _⟩ := hf
  have est (j : Fin d) := polynomial_estimates (p j) (hp j) (hh j) x y hR hE hx hy hd
  constructor
  · apply (pi_norm_le_iff_of_nonneg (by dsimp [K]; positivity)).mpr
    intro j
    simpa only [he] using (est j).1
  · apply (pi_norm_le_iff_of_nonneg (by dsimp [K]; positivity)).mpr
    intro j
    simpa only [Pi.sub_apply, he] using (est j).2


private theorem controlledNet_of_internal (hnet : internalNetStatement) :
    controlledNetStatement.{w} := by
  intro ι l t h P ζ N r k S hg hN hζ hζQ hS
  obtain ⟨J, hJ⟩ := hnet k
  obtain ⟨B, hB⟩ := hN
  obtain ⟨a, ha, hqa⟩ := hζQ
  obtain ⟨c, hc, hqc⟩ := hS
  obtain ⟨b, hb, hqb⟩ := Quant.log_powers_qBound l t h P hg 1
  let A := max a c
  let U : ℝ := (A + 1) * J
  refine ⟨U + b + 3, by dsimp [U, A]; positivity, ?_⟩
  filter_upwards [hB, hζ, hqa, hqc, hqb, hg.2.1,
    hg.1.eventually_ge_atTop (max 6 (2 + (B : ℝ)))] with i hiN hiζ hiζQ hiS hiP hiPos hti
  have ht6 : 6 ≤ t i := (le_max_left _ _).trans hti
  have ht1 : 1 ≤ t i := by linarith
  have htB : 2 + (B : ℝ) ≤ t i := (le_max_right _ _).trans hti
  let D := ⌊t i ^ c⌋₊
  let M := Real.exp (t i ^ c)
  have hD : (D : ℝ) ≤ t i ^ c := Nat.floor_le (by positivity)
  have hM : 2 ≤ M := Real.exp_one_gt_two.le.trans
    (Real.exp_le_exp.mpr (Real.one_le_rpow ht1 hc.le))
  obtain ⟨q, center, hcenter, hq⟩ := hJ D (N i) M (ζ i) hM hiζ.1 hiζ.2 (r i) (S i)
    (fun f hf => by
      obtain ⟨G, j, hj, X, d, basis, F, hd, hdata, hlip, hF⟩ := hiS f hf
      exact ⟨G, j, hj, X, d, basis, F, by exact_mod_cast Nat.le_floor hd, hdata, hlip, hF⟩)
  refine ⟨q, center, hcenter, hq.trans ?_⟩
  have hpC : t i ^ c ≤ t i ^ A := Real.rpow_le_rpow_of_exponent_le ht1 (le_max_right _ _)
  have hpA : t i ^ a ≤ t i ^ A := Real.rpow_le_rpow_of_exponent_le ht1 (le_max_left _ _)
  have hA0 : 0 ≤ A := ha.le.trans (le_max_left _ _)
  have hp1 : 1 ≤ t i ^ A := Real.one_le_rpow ht1 hA0
  have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (x := (2 : ℝ)) (by norm_num)]
  have hlogζ : Real.log ((ζ i)⁻¹) ≤ t i ^ a := by
    rw [← Real.log_exp (t i ^ a)]
    exact Real.log_le_log (inv_pos.mpr hiζ.1)
      (le_trans (le_abs_self _) hiζQ)
  have hbase : 2 + (D : ℝ) + Real.log (2 * M / ζ i) ≤ t i ^ (A + 1) := by
    rw [div_eq_mul_inv, Real.log_mul (show 2 * M ≠ 0 by positivity) (inv_ne_zero hiζ.1.ne'),
      Real.log_mul (by norm_num) (show M ≠ 0 from Real.exp_ne_zero _)]
    change 2 + (D : ℝ) + (Real.log 2 + Real.log (Real.exp (t i ^ c)) +
      Real.log ((ζ i)⁻¹)) ≤ _
    rw [Real.log_exp, Real.rpow_add (by positivity), Real.rpow_one]
    nlinarith [mul_nonneg (show 0 ≤ t i - 6 by linarith) (show 0 ≤ t i ^ A by positivity)]
  have hbase0 : 0 ≤ 2 + (D : ℝ) + Real.log (2 * M / ζ i) := by
    have hh : 1 ≤ 2 * M / ζ i := (le_div_iff₀ hiζ.1).mpr (by linarith [hiζ.2])
    have := Real.log_nonneg hh
    positivity
  have hexp : Real.exp ((2 + (D : ℝ) + Real.log (2 * M / ζ i)) ^ J) ≤
      Real.exp (t i ^ U) := by
    apply Real.exp_le_exp.mpr
    dsimp only [U]
    rw [Real.rpow_mul (by positivity), Real.rpow_natCast]
    exact pow_le_pow_left₀ hbase0 hbase J
  have hlogP : Real.log (P i) ≤ Real.exp (t i ^ b) := by
    exact (le_abs_self _).trans (by simpa only [Real.rpow_one] using hiP)
  have hlogN : Real.log (1 + (N i : ℝ)) ≤ 1 + (B : ℝ) * Real.log (P i) := by
    have hPP : 1 ≤ P i ^ B := one_le_pow₀ hiPos.2.le
    calc
      _ ≤ Real.log (2 * P i ^ B) := Real.log_le_log (by positivity) (by linarith)
      _ = Real.log 2 + (B : ℝ) * Real.log (P i) := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      _ ≤ _ := by linarith
  have hrem : 1 + Real.log (1 + (N i : ℝ)) ≤ Real.exp (t i ^ (b + 2)) := by
    have h1 : 1 ≤ Real.exp (t i ^ b) := Real.one_le_exp (by positivity)
    calc
      _ ≤ (2 + (B : ℝ)) * Real.exp (t i ^ b) := by
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) B)
          (sub_nonneg.mpr hlogP)]
      _ ≤ t i * Real.exp (t i ^ b) := mul_le_mul_of_nonneg_right htB (by positivity)
      _ ≤ Real.exp (t i ^ (b + 2)) := by
        have hte : t i ≤ Real.exp (t i) := by linarith [Real.add_one_le_exp (t i)]
        refine (mul_le_mul_of_nonneg_right hte (by positivity)).trans ?_
        rw [← Real.exp_add, Real.rpow_add (by positivity) b 2]
        apply Real.exp_le_exp.mpr
        have htb : 1 ≤ t i ^ b := Real.one_le_rpow ht1 hb.le
        have h_sq : t i + 1 ≤ t i ^ (2 : ℝ) := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          nlinarith
        calc
          t i + t i ^ b ≤ (t i + 1) * t i ^ b := by nlinarith
          _ ≤ t i ^ (2 : ℝ) * t i ^ b := mul_le_mul_of_nonneg_right h_sq (by positivity)
          _ = _ := mul_comm ..
  have hrem0 : 0 ≤ 1 + Real.log (1 + (N i : ℝ)) := by
    linarith [Real.log_nonneg (le_add_of_nonneg_right (Nat.cast_nonneg (α := ℝ) (N i)))]
  refine (mul_le_mul hexp hrem hrem0 (by positivity)).trans ?_
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have h1 : t i ^ U ≤ t i ^ (U + b + 2) :=
    Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
  have h2 : t i ^ (b + 2) ≤ t i ^ (U + b + 2) :=
    Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
  have h3 : 0 ≤ t i ^ (U + b + 2) := by positivity
  rw [show U + b + 3 = (U + b + 2) + 1 by ring, Real.rpow_add (by positivity) (U + b + 2) 1, Real.rpow_one]
  nlinarith [mul_nonneg h3 (show 0 ≤ t i - 2 by linarith)]

private theorem multiplication_estimates {k d m D C : ℕ} (A : Model k d)
    (hLaw : ChartSpec.BoundedMap d m D C (fun z : Fin 2 × Fin d → ℝ =>
      ChartSpec.logCoords A.basis.basis
        (A.group.exp (ChartSpec.fromCoords A.basis.basis (fun i => z (0, i))) *
         A.group.exp (ChartSpec.fromCoords A.basis.basis (fun i => z (1, i))))))
    {R ε : ℝ} (hR : 1 ≤ R) (hε : 0 ≤ ε) (x y x' y' : A.group.G)
    (hx : ‖ChartSpec.logCoords A.basis.basis x‖ ≤ R)
    (hy : ‖ChartSpec.logCoords A.basis.basis y‖ ≤ R)
    (hx' : ‖ChartSpec.logCoords A.basis.basis x'‖ ≤ R)
    (hy' : ‖ChartSpec.logCoords A.basis.basis y'‖ ≤ R)
    (hdx : ‖ChartSpec.logCoords A.basis.basis x - ChartSpec.logCoords A.basis.basis x'‖ ≤ ε)
    (hdy : ‖ChartSpec.logCoords A.basis.basis y - ChartSpec.logCoords A.basis.basis y'‖ ≤ ε) :
    let K : ℝ := ((GridsSpec.budget d m C : ℝ) * ((D + 1 : ℕ) ^ (2 * d) : ℕ)) * (D + 1)
    ‖ChartSpec.logCoords A.basis.basis (x * y)‖ ≤ K * R ^ D ∧
      ‖ChartSpec.logCoords A.basis.basis (x' * y')‖ ≤ K * R ^ D ∧
      ‖ChartSpec.logCoords A.basis.basis (x * y) -
        ChartSpec.logCoords A.basis.basis (x' * y')‖ ≤ K * R ^ D * ε := by
  intro K
  let X := ChartSpec.logCoords A.basis.basis
  let z (u v : A.group.G) (i : Fin 2 × Fin d) : ℝ :=
    if i.1 = 0 then X u i.2 else X v i.2
  have h_z (u v : A.group.G) (hu : ‖X u‖ ≤ R) (hv : ‖X v‖ ≤ R) : ‖z u v‖ ≤ R := by
    apply (pi_norm_le_iff_of_nonneg (by linarith)).mpr
    intro i
    by_cases hi : i.1 = 0
    · simpa only [z, hi, ite_true] using (norm_le_pi_norm (X u) i.2).trans hu
    · simpa only [z, hi, ite_false] using (norm_le_pi_norm (X v) i.2).trans hv
  have hδ : ‖z x y - z x' y'‖ ≤ ε := by
    apply (pi_norm_le_iff_of_nonneg hε).mpr
    intro i
    by_cases hi : i.1 = 0
    · simpa only [Pi.sub_apply, z, hi, ite_true] using
        (norm_le_pi_norm (X x - X x') i.2).trans hdx
    · simpa only [Pi.sub_apply, z, hi, ite_false] using
        (norm_le_pi_norm (X y - X y') i.2).trans hdy
  have h_z₀ (u v : A.group.G) : (fun i => z u v (0,i)) = X u := by funext i; simp [z]
  have h_z₁ (u v : A.group.G) : (fun i => z u v (1,i)) = X v := by funext i; simp [z]
  have hExp (g : A.group.G) : A.group.exp (ChartSpec.fromCoords A.basis.basis (X g)) = g := by
    rw [show ChartSpec.fromCoords A.basis.basis (X g) = A.group.log g from A.basis.basis.sum_repr _,
      (Bch.diffeomorphism A.group).2.1]
  have hxy := boundedMap_estimates hLaw (z x y) (z x' y') hR hε
    (h_z x y hx hy) (h_z x' y' hx' hy') hδ
  have hxx := boundedMap_estimates hLaw (z x' y') (z x' y') hR (le_rfl : (0 : ℝ) ≤ 0)
    (h_z x' y' hx' hy') (h_z x' y' hx' hy') (by simp)
  simp only [Fintype.card_prod, Fintype.card_fin, h_z₀, h_z₁, hExp] at hxy hxx
  let H : ℝ := (GridsSpec.budget d m C : ℝ) * ((D + 1 : ℕ) ^ (2 * d) : ℕ)
  have hH : H ≤ K := le_mul_of_one_le_right (by dsimp [H]; positivity) (by linarith [Nat.cast_nonneg (α := ℝ) D])
  have hHD : H * D ≤ K := mul_le_mul_of_nonneg_left (by linarith) (by dsimp [H]; positivity)
  exact ⟨hxy.1.trans (mul_le_mul_of_nonneg_right hH (by positivity)),
    hxx.1.trans (mul_le_mul_of_nonneg_right hH (by positivity)),
    hxy.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hHD (by positivity)) hε)⟩

private theorem prefix_estimates {k d m D C : ℕ} (A : Model k d)
    (hLaw : ChartSpec.BoundedMap d m D C (fun z : Fin 2 × Fin d → ℝ =>
      ChartSpec.logCoords A.basis.basis
        (A.group.exp (ChartSpec.fromCoords A.basis.basis (fun i => z (0, i))) *
         A.group.exp (ChartSpec.fromCoords A.basis.basis (fun i => z (1, i))))))
    {R ε : ℝ} (hR : 1 ≤ R) (hε : 0 ≤ ε)
    (hK : ((GridsSpec.budget d m C : ℝ) * ((D + 1 : ℕ) ^ (2 * d) : ℕ)) * (D + 1) ≤ R)
    (u v : ℕ → A.group.G) (q : ℕ)
    (hu : ∀ j < q, ‖ChartSpec.logCoords A.basis.basis (u j)‖ ≤ R)
    (hv : ∀ j < q, ‖ChartSpec.logCoords A.basis.basis (v j)‖ ≤ R)
    (hd : ∀ j < q, ‖ChartSpec.logCoords A.basis.basis (u j) -
      ChartSpec.logCoords A.basis.basis (v j)‖ ≤ R * ε) :
    let ρ := R ^ ((D + 2) ^ q)
    let x := (List.ofFn (fun j : Fin q => u j.val)).prod
    let y := (List.ofFn (fun j : Fin q => v j.val)).prod
    ‖ChartSpec.logCoords A.basis.basis x‖ ≤ ρ ∧
      ‖ChartSpec.logCoords A.basis.basis y‖ ≤ ρ ∧
      ‖ChartSpec.logCoords A.basis.basis x - ChartSpec.logCoords A.basis.basis y‖ ≤ ρ * ε := by
  induction q with
  | zero =>
    have : ChartSpec.logCoords A.basis.basis (1 : A.group.G) = 0 := by
      ext i
      simp [ChartSpec.logCoords, log_zero_of_one]
    simp [this, show 0 ≤ R * ε from mul_nonneg (by linarith) hε, show 0 ≤ R by linarith]
  | succ q ih =>
    let X := ChartSpec.logCoords A.basis.basis
    let ρ := R ^ ((D + 2) ^ q)
    let x := (List.ofFn (fun j : Fin q => u j.val)).prod
    let y := (List.ofFn (fun j : Fin q => v j.val)).prod
    have h₀ : 1 ≤ ρ := one_le_pow₀ hR
    have h₁ : R ≤ ρ := by
      nth_rw 1 [← pow_one R]
      exact pow_le_pow_right₀ hR (Nat.one_le_pow _ _ (by omega))
    have h := ih (fun j hj => hu j (by omega)) (fun j hj => hv j (by omega))
      (fun j hj => hd j (by omega))
    have hs := multiplication_estimates A hLaw h₀ (show 0 ≤ ρ * ε by positivity)
      x (u q) y (v q) h.1 ((hu q (by omega)).trans h₁) h.2.1 ((hv q (by omega)).trans h₁)
      h.2.2 ((hd q (by omega)).trans (mul_le_mul_of_nonneg_right h₁ hε))
    let K : ℝ := ((GridsSpec.budget d m C : ℝ) * ((D + 1 : ℕ) ^ (2 * d) : ℕ)) * (D + 1)
    have hKρ : K ≤ ρ := hK.trans h₁
    have hKbound : K * ρ ^ D ≤ ρ ^ (D + 1) := by
      rw [pow_succ, mul_comm (ρ ^ D)]
      exact mul_le_mul_of_nonneg_right hKρ (by positivity)
    have hKbound' : K * ρ ^ D ≤ ρ ^ (D + 2) :=
      hKbound.trans (pow_le_pow_right₀ h₀ (by omega))
    have hδbound : K * ρ ^ D * (ρ * ε) ≤ ρ ^ (D + 2) * ε := calc
      _ ≤ ρ ^ (D + 1) * (ρ * ε) := mul_le_mul_of_nonneg_right hKbound (by positivity)
      _ = _ := by rw [show D + 2 = (D + 1) + 1 by omega, pow_succ]; ring
    simp only [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton, Fin.val_castSucc, Fin.val_last]
    rw [pow_succ (D + 2), pow_mul]
    exact ⟨hs.1.trans hKbound', hs.2.1.trans hKbound', hs.2.2.trans hδbound⟩


private theorem fixed_pow_exp (p b : ℕ) :
    ∃ a : ℕ, ∀ t : ℝ, 2 ≤ t → ∀ d : ℕ, (d : ℝ) ≤ t →
      (p : ℝ) ^ (b * d + 1) ≤ Real.exp (t ^ a) := by
  obtain ⟨a, ha⟩ := pow_unbounded_of_one_lt ((b + 1 : ℕ) * (p : ℝ))
    (show (1 : ℝ) < 2 by norm_num)
  refine ⟨a + 1, ?_⟩
  intro t ht d hd
  rcases Nat.eq_zero_or_pos p with hp | hp
  · simp [hp, (Real.exp_pos _).le]
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  rw [← Real.exp_log (pow_pos hp' _), Real.log_pow]
  apply Real.exp_le_exp.mpr
  have hlog : Real.log (p : ℝ) ≤ p := by linarith [Real.log_le_sub_one_of_pos hp']
  have hpow := pow_le_pow_left₀ (show (0 : ℝ) ≤ 2 by norm_num) ht a
  have hlin : ((b * d + 1 : ℕ) : ℝ) ≤ (b + 1 : ℝ) * t := by
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) b) (sub_nonneg.mpr hd)]
  calc
    _ ≤ (((b * d + 1 : ℕ) : ℝ)) * p := mul_le_mul_of_nonneg_left hlog (by positivity)
    _ ≤ ((b + 1 : ℝ) * t) * p := mul_le_mul_of_nonneg_right hlin (by positivity)
    _ ≤ _ := by
      rw [pow_succ]
      have hconst : (b + 1 : ℝ) * p ≤ t ^ a := by
        push_cast at ha
        exact ha.le.trans hpow
      calc
        _ = ((b + 1 : ℝ) * p) * t := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hconst (by linarith)

private theorem raise_exp_bound (a b : ℕ) :
    ∃ c : ℕ, ∀ t : ℝ, 2 ≤ t → ∀ x : ℝ, 0 ≤ x →
      x ≤ Real.exp (t ^ a) → x ^ b ≤ Real.exp (t ^ c) := by
  obtain ⟨c, hc⟩ := pow_unbounded_of_one_lt (b : ℝ) (show (1 : ℝ) < 2 by norm_num)
  refine ⟨a + c, fun t ht x hx hh => (pow_le_pow_left₀ hx hh b).trans ?_⟩
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  rw [pow_add, mul_comm (t ^ a)]
  exact mul_le_mul_of_nonneg_right (hc.le.trans (pow_le_pow_left₀ (by norm_num) ht c))
    (by positivity)

private theorem inv_logCoords {k d : ℕ} (A : Model k d) (g : A.group.G) :
    ChartSpec.logCoords A.basis.basis g⁻¹ = - ChartSpec.logCoords A.basis.basis g := by
  have h : A.group.exp (-A.group.log g) = g⁻¹ := by
    rw [exp_neg_eq_inv, (Bch.diffeomorphism A.group).2.1]
  have hl := congrArg A.group.log h
  rw [(Bch.diffeomorphism A.group).1] at hl
  ext j
  simp [ChartSpec.logCoords, ← hl]

theorem taylor_continuity : taylorContinuityStatement := by
  intro k
  obtain ⟨D, C₁, hMul⟩ := Chart.multiplication.{0,0} k
  obtain ⟨E, C₂, hChart⟩ := Chart.coordinateChanges.{0,0} k k
  obtain ⟨a₁, ha₁⟩ := Grids.budget.2.2 C₁ 1 1
  obtain ⟨a₂, ha₂⟩ := Grids.budget.2.2 C₂ 1 1
  obtain ⟨b₁, hb₁⟩ := fixed_pow_exp (D + 1) 2
  obtain ⟨b₂, hb₂⟩ := fixed_pow_exp (E + 1) 1
  let a := (a₁ + b₁ + 1) + (a₂ + b₂ + 1) + 4
  let w := (D + 2) ^ (k + 1) * (D + 2) * (E + 3)
  obtain ⟨C, hC⟩ := raise_exp_bound a w
  refine ⟨C, k * w, ?_⟩
  intro d M R hM hR A hA F hF c c' hc hc' ε hε hδ n
  let m := ⌊M⌋₊
  let t := 2 + (d : ℝ) + Real.log (2 * M) + Real.log R
  have hm : 1 ≤ m := Nat.le_floor (show ((1 : ℕ) : ℝ) ≤ M by push_cast; linarith)
  have hml : (m : ℝ) ≤ M := Nat.floor_le (by linarith)
  have hlogM : 0 ≤ Real.log (2 * M) := Real.log_nonneg (by linarith)
  have hlogR : 0 ≤ Real.log R := Real.log_nonneg hR
  have ht : 2 ≤ t := by dsimp [t]; linarith [Nat.cast_nonneg (α := ℝ) d]
  have hdt : (d : ℝ) ≤ t := by dsimp [t]; linarith
  have hRt : R ≤ Real.exp t := by
    rw [← Real.exp_log (show 0 < R by linarith)]
    exact Real.exp_le_exp.mpr (by dsimp [t]; linarith [Nat.cast_nonneg (α := ℝ) d])
  have hMt : M ≤ Real.exp t := by
    refine (show M ≤ 2 * M by linarith).trans ?_
    rw [← Real.exp_log (show 0 < 2 * M by linarith)]
    exact Real.exp_le_exp.mpr (by dsimp [t]; linarith [Nat.cast_nonneg (α := ℝ) d])
  have hmt := hml.trans hMt
  obtain ⟨hLaw, _⟩ := hMul A.group d m A.basis.basis (modelClass A) hm hA
  obtain ⟨O, hOleft, _, _, hO, _, _⟩ := hChart A.group d m A.space.toFilteredLieGroup
    A.basis.basis (modelClass A) hm hA (basis_respectsFiltration A.basis)
  let K₁ : ℝ := (GridsSpec.budget d m C₁ : ℝ) * ((D + 1 : ℕ) ^ (2 * d) : ℕ) * (D + 1)
  let K₂ : ℝ := (GridsSpec.budget d m C₂ : ℝ) * ((E + 1 : ℕ) ^ d : ℕ) * (E + 1)
  have hKt₁ : K₁ ≤ Real.exp (t ^ (a₁ + b₁ + 1)) := by
    have hk : K₁ = (GridsSpec.budget d m C₁ : ℝ) * (D + 1 : ℝ) ^ (2 * d + 1) := by
      dsimp [K₁]
      push_cast
      rw [pow_succ, mul_assoc]
    rw [hk]
    exact mul_exp_bound ht
      (ha₁ t d m ht hm (by simpa using hdt) (by simpa using hmt)) (by
        simpa using hb₁ t ht d hdt) (by positivity)
  have hKt₂ : K₂ ≤ Real.exp (t ^ (a₂ + b₂ + 1)) := by
    have hk : K₂ = (GridsSpec.budget d m C₂ : ℝ) * (E + 1 : ℝ) ^ (d + 1) := by
      dsimp [K₂]
      push_cast
      rw [pow_succ, mul_assoc]
    rw [hk]
    exact mul_exp_bound ht
      (ha₂ t d m ht hm (by simpa using hdt) (by simpa using hmt)) (by
        simpa using hb₂ t ht d hdt) (by positivity)
  let K := max (max K₁ K₂) (max R M)
  have hK : 1 ≤ K := hR.trans ((le_max_left _ _).trans (le_max_right _ _))
  have hK₁ : K₁ ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have hK₂ : K₂ ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  have hKR : R ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hKM : M ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have hKt : K ≤ Real.exp (t ^ a) := by
    have hmono {u : ℕ} (hu : u ≤ a) :
        Real.exp (t ^ u) ≤ Real.exp (t ^ a) :=
      Real.exp_le_exp.mpr (pow_le_pow_right₀ (by linarith) hu)
    have h₁ : a₁ + b₁ + 1 ≤ a := by dsimp [a]; omega
    have h₂ : a₂ + b₂ + 1 ≤ a := by dsimp [a]; omega
    have h₃ : 1 ≤ a := by dsimp [a]; omega
    exact max_le (max_le (hKt₁.trans (hmono h₁)) (hKt₂.trans (hmono h₂)))
      (max_le (hRt.trans (by simpa using hmono h₃)) (hMt.trans (by simpa using hmono h₃)))
  let T := K * (1 + (n : ℝ)) ^ k
  have hKT : K ≤ T := le_mul_of_one_le_right (by linarith) (one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg (α := ℝ) n)))
  have hT : 1 ≤ T := hK.trans hKT
  let X := ChartSpec.logCoords A.basis.basis
  let u (j : ℕ) := factor (N := A.group) 1 j (extendCoefficients c.coefficient j) (n : ℝ)
  let v (j : ℕ) := factor (N := A.group) 1 j (extendCoefficients c'.coefficient j) (n : ℝ)
  have choose_bound (j : ℕ) (hj : j < k + 1) :
      (n.choose j : ℝ) ≤ (1 + (n : ℝ)) ^ k := by
    calc
      _ ≤ (n : ℝ) ^ j := by exact_mod_cast Nat.choose_le_pow n j
      _ ≤ (1 + (n : ℝ)) ^ j := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ ≤ _ := pow_le_pow_right₀ (le_add_of_nonneg_right (Nat.cast_nonneg (α := ℝ) n)) (by omega)
  have power_coords (g : A.group.G) (j : ℕ) :
      X (factor 1 j g (n : ℝ)) = (n.choose j : ℝ) • X g := by
    unfold factor NilpotentLieGroup.realPower X ChartSpec.logCoords
    rw [div_one, Ring.choose_natCast, (Bch.diffeomorphism A.group).1]
    ext i
    simp
  have prep (e : TaylorCoefficients A.space.toFilteredLieGroup)
      (he : ∀ j, ‖X (e.coefficient j)‖ ≤ R) (j : ℕ) (hj : j < k + 1) :
      ‖X (factor 1 j (extendCoefficients e.coefficient j) (n : ℝ))‖ ≤ T := by
    rw [power_coords, norm_smul, Real.norm_natCast, extendCoefficients, dite_eq_left hj]
    calc
      _ ≤ (1 + (n : ℝ)) ^ k * K := mul_le_mul (choose_bound j hj) ((he ⟨j,hj⟩).trans hKR)
        (norm_nonneg _) (by positivity)
      _ = T := mul_comm ..
  have hδ' (j : ℕ) (hj : j < k + 1) : ‖X (u j) - X (v j)‖ ≤ T * ε := by
    dsimp only [u,v]
    rw [power_coords, power_coords, ← smul_sub, norm_smul, Real.norm_natCast,
      extendCoefficients, dite_eq_left hj, extendCoefficients, dite_eq_left hj]
    have hb := mul_le_mul_of_nonneg_right (choose_bound j hj) hε
    exact (mul_le_mul_of_nonneg_left (hδ ⟨j,hj⟩) (by positivity)).trans
      (hb.trans (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left (by positivity) hK) hε))
  have hw := prefix_estimates A hLaw hT hε (hK₁.trans hKT) u v (k + 1)
    (prep c hc) (prep c' hc') hδ'
  let x := taylorWord 1 c.coefficient (n : ℝ)
  let y := taylorWord 1 c'.coefficient (n : ℝ)
  have hu_word : (List.ofFn (fun j : Fin (k + 1) => u j.val)).prod = x := by
    unfold x taylorWord
    congr 1
    apply congrArg List.ofFn
    funext j
    simp only [u, extendCoefficients, dite_eq_left j.isLt, Fin.eta, factor]
  have hv_word : (List.ofFn (fun j : Fin (k + 1) => v j.val)).prod = y := by
    unfold y taylorWord
    congr 1
    apply congrArg List.ofFn
    funext j
    simp only [v, extendCoefficients, dite_eq_left j.isLt, Fin.eta, factor]
  dsimp only at hw
  rw [hu_word, hv_word] at hw
  let ρ := T ^ ((D + 2) ^ (k + 1))
  have hρ : 1 ≤ ρ := one_le_pow₀ hT
  have hTρ : T ≤ ρ := by
    dsimp [ρ]
    nth_rw 1 [← pow_one T]
    exact pow_le_pow_right₀ hT (Nat.one_le_pow _ _ (by omega))
  have hInv : ‖X y⁻¹‖ ≤ ρ := by
    change ‖ChartSpec.logCoords A.basis.basis y⁻¹‖ ≤ ρ
    rw [inv_logCoords, norm_neg]
    exact hw.2.1
  have hdiff := multiplication_estimates A hLaw hρ (show 0 ≤ ρ * ε by positivity)
    x y⁻¹ y y⁻¹ hw.1 hInv hw.2.1 hInv hw.2.2 (by simpa using mul_nonneg (by linarith) hε)
  have hKρ : K ≤ ρ := hKT.trans hTρ
  let S := ρ ^ (D + 2)
  have hS : 1 ≤ S := one_le_pow₀ hρ
  have hρS : ρ ≤ S := by
    dsimp [S]
    nth_rw 1 [← pow_one ρ]
    exact pow_le_pow_right₀ hρ (by omega)
  have hscale : K₁ * ρ ^ D ≤ ρ ^ (D + 1) := by
    rw [pow_succ, mul_comm (ρ ^ D)]
    exact mul_le_mul_of_nonneg_right (hK₁.trans hKρ) (by positivity)
  have hxx : ‖X (x * y⁻¹)‖ ≤ S :=
    hdiff.1.trans (hscale.trans (pow_le_pow_right₀ hρ (by omega)))
  have hdx : ‖X (x * y⁻¹) - X 1‖ ≤ S * ε := by
    calc
      _ ≤ K₁ * ρ ^ D * (ρ * ε) := by simpa only [mul_inv_cancel] using hdiff.2.2
      _ ≤ ρ ^ (D + 1) * (ρ * ε) :=
        mul_le_mul_of_nonneg_right hscale (by positivity)
      _ = _ := by dsimp [S]; rw [show D + 2 = D + 1 + 1 by omega, pow_succ]; ring
  have hXOne : X 1 = 0 := by ext i; simp [X, ChartSpec.logCoords, log_zero_of_one]
  have hOrder (g : A.group.G) : O (X g) = A.basis.orderedChart g := by
    have hh := hOleft (A.basis.orderedChart g)
    change O (X (A.basis.orderedChart.symm (A.basis.orderedChart g))) = _ at hh
    rwa [A.basis.orderedChart.symm_apply_apply] at hh
  have hOrderDiff := (boundedMap_estimates hO (X (x * y⁻¹)) (X 1) hS
    (show 0 ≤ S * ε by positivity) hxx (by rw [hXOne, norm_zero]; linarith) hdx).2
  have hOrderBound : ‖O (X (x * y⁻¹)) - O (X 1)‖ ≤ S ^ (E + 2) * ε := by
    have hle : (GridsSpec.budget d m C₂ : ℝ) * ((E + 1 : ℕ) ^ d : ℕ) * E ≤ K₂ := by
      dsimp [K₂]
      gcongr
      linarith
    calc
      _ ≤ (((GridsSpec.budget d m C₂ : ℝ) * ((E + 1 : ℕ) ^ d : ℕ)) * E) * S ^ E * (S * ε) := by
        simpa using hOrderDiff
      _ ≤ S * S ^ E * (S * ε) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (hle.trans (hK₂.trans (hKρ.trans hρS))) (by positivity)) (by positivity)
      _ = _ := by rw [pow_add, pow_two]; ring
  change ‖F (QuotientGroup.mk x) - F (QuotientGroup.mk y)‖ ≤ _
  calc
    _ ≤ M * A.basis.quotientDistance (QuotientGroup.mk x) (QuotientGroup.mk y) :=
      observable_lipschitz hF _ _
    _ ≤ M * A.basis.chainDistance x y := mul_le_mul_of_nonneg_left (quotientDistance_le _ _ _) (by linarith)
    _ ≤ M * A.basis.stepCost x y := mul_le_mul_of_nonneg_left (chainDistance_le_stepCost _ _ _) (by linarith)
    _ ≤ M * ‖O (X (x * y⁻¹)) - O (X 1)‖ := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      rw [hOrder, hOrder, orderedChart_one, sub_zero]
      exact min_le_left ..
    _ ≤ S * (S ^ (E + 2) * ε) :=
      mul_le_mul (hKM.trans (hKρ.trans hρS)) hOrderBound (norm_nonneg _) (by positivity)
    _ = T ^ w * ε := by
      dsimp [w, S, ρ]
      rw [pow_mul, pow_mul, pow_succ]
      ring
    _ ≤ _ := by
      dsimp [T]
      rw [mul_pow, ← pow_mul]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hC t ht K (by linarith) hKt) (by positivity)) hε


private def coefficientCell (R η : ℝ) (hη : 0 < η) (x : ℝ) (hx : |x| ≤ R) :
    Fin (⌊2 * R / η⌋₊ + 1) :=
  ⟨⌊(x + R) / η⌋₊, Nat.lt_succ_of_le
    (Nat.floor_mono (div_le_div_of_nonneg_right (by linarith [(abs_le.mp hx).2]) hη.le))⟩

private theorem coefficientCell_close {R η x y : ℝ} (hη : 0 < η)
    (hx : |x| ≤ R) (hy : |y| ≤ R)
    (h : coefficientCell R η hη x hx = coefficientCell R η hη y hy) :
    |x - y| ≤ η := by
  have hxy : ⌊(x + R) / η⌋₊ = ⌊(y + R) / η⌋₊ := congrArg Fin.val h
  have hx0 : 0 ≤ (x + R) / η :=
    div_nonneg (by linarith [(abs_le.mp hx).1]) hη.le
  have hy0 : 0 ≤ (y + R) / η :=
    div_nonneg (by linarith [(abs_le.mp hy).1]) hη.le
  have hx' := Nat.floor_eq_iff hx0 |>.mp hxy
  have hy' := Nat.floor_eq_iff hy0 |>.mp rfl
  apply abs_le.mpr
  have hlo : (y + R) / η - (x + R) / η ≤ 1 := by linarith
  have hhi : (x + R) / η - (y + R) / η ≤ 1 := by linarith
  rw [← sub_div, show y + R - (x + R) = y - x by ring, div_le_iff₀ hη, one_mul] at hlo
  rw [← sub_div, show x + R - (y + R) = x - y by ring, div_le_iff₀ hη, one_mul] at hhi
  exact ⟨by linarith, hhi⟩

private theorem coefficient_cover {k d : ℕ} (A : Model k d) (R η : ℝ)
    (hR : 0 ≤ R) (hη : 0 < η) :
    let K := (⌊2 * R / η⌋₊ + 1) ^ ((k + 1) * d)
    ∃ L : Fin K → TaylorCoefficients A.space.toFilteredLieGroup,
      (∀ i j, ‖ChartSpec.logCoords A.basis.basis ((L i).coefficient j)‖ ≤ R) ∧
      ∀ c : TaylorCoefficients A.space.toFilteredLieGroup,
        (∀ j, ‖ChartSpec.logCoords A.basis.basis (c.coefficient j)‖ ≤ R) →
        ∃ i : Fin K, ∀ j, ‖ChartSpec.logCoords A.basis.basis (c.coefficient j) -
          ChartSpec.logCoords A.basis.basis ((L i).coefficient j)‖ ≤ η := by
  classical
  let X := ChartSpec.logCoords A.basis.basis
  let T := {c : TaylorCoefficients A.space.toFilteredLieGroup //
    ∀ j, ‖X (c.coefficient j)‖ ≤ R}
  let : Nonempty T := ⟨⟨⟨fun _ => 1, fun _ => Subgroup.one_mem _⟩,
    fun j => by
      have hone : X 1 = 0 := by ext i; simp [X, ChartSpec.logCoords, log_zero_of_one]
      change ‖X 1‖ ≤ R
      simpa [hone] using hR⟩⟩
  let B := Fin (k + 1) × Fin d → Fin (⌊2 * R / η⌋₊ + 1)
  let code (c : T) (j : Fin (k + 1) × Fin d) : Fin (⌊2 * R / η⌋₊ + 1) :=
    coefficientCell R η hη (X (c.val.coefficient j.1) j.2) (by
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm (X (c.val.coefficient j.1)) j.2).trans (c.property j.1))
  have hcard : Fintype.card B = (⌊2 * R / η⌋₊ + 1) ^ ((k + 1) * d) := by
    simp [B]
  let e : Fin (Fintype.card B) ≃ B := (Fintype.equivFin B).symm
  intro K
  have hk : K = Fintype.card B := hcard.symm
  let e' : Fin K ≃ B := (finCongr hk).trans e
  refine ⟨fun i => (Function.invFun code (e' i)).val, fun i => (Function.invFun code (e' i)).property,
    fun c hc => ?_⟩
  let a : T := ⟨c, hc⟩
  let i := e'.symm (code a)
  refine ⟨i, fun j => ?_⟩
  have he : e' i = code a := e'.apply_symm_apply _
  dsimp only
  rw [he]
  have hinv : code (Function.invFun code (code a)) = code a := Function.invFun_eq ⟨a, rfl⟩
  apply (pi_norm_le_iff_of_nonneg hη.le).mpr
  intro l
  have hh := congrFun hinv (j, l)
  change coefficientCell R η hη _ _ = coefficientCell R η hη _ _ at hh
  simpa only [Pi.sub_apply, Real.norm_eq_abs] using coefficientCell_close hη _ _ hh.symm

private def IsExternalCover (S : Set IntegerSequence) (N : ℕ) (ζ : ℝ)
    {p : ℕ} (L : Fin p → IntegerSequence) : Prop :=
  ∀ f ∈ S, ∃ j : Fin p, ∀ n : Fin N,
    ‖f ((n : ℕ) + 1) - L j ((n : ℕ) + 1)‖ ≤ ζ

private theorem internalize {S S' : Set IntegerSequence} {N : ℕ} {ζ : ℝ} {r : ℤ}
    {p : ℕ} (_hζ : 0 ≤ ζ) (L : Fin p → IntegerSequence)
    (hL : IsExternalCover S' N (ζ / 2) L)
    (hS : ∀ a ∈ S, ControlledSpec.translate r a ∈ S') :
    ∃ (q : ℕ) (centers : Fin q → IntegerSequence), IsInternalNet S r N ζ centers ∧ q ≤ p := by
  classical
  let near (j : Fin p) (a : IntegerSequence) :=
    a ∈ S ∧ ∀ n : Fin N, ‖a (r + (n : ℕ) + 1) - L j ((n : ℕ) + 1)‖ ≤ ζ / 2
  let J := {j : Fin p // ∃ a, near j a}
  let e : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  let centers : Fin (Fintype.card J) → IntegerSequence := fun i => (e i).property.choose
  refine ⟨Fintype.card J, centers, ⟨fun i => (e i).property.choose_spec.1, ?_⟩, ?_⟩
  · intro a ha
    obtain ⟨j, hj⟩ := hL (ControlledSpec.translate r a) (hS a ha)
    have hnear : near j a := ⟨ha, fun n => by
      specialize hj n
      simpa only [ControlledSpec.translate, add_assoc, add_comm, add_left_comm] using hj⟩
    let u : J := ⟨j, a, hnear⟩
    let i := e.symm u
    have hi : (e i).val = j := congrArg Subtype.val (e.apply_symm_apply u)
    refine ⟨i, fun n => ?_⟩
    have hcenter := (e i).property.choose_spec.2 n
    change ‖centers i (r + (n : ℕ) + 1) - L (e i).val ((n : ℕ) + 1)‖ ≤ ζ / 2 at hcenter
    rw [hi] at hcenter
    have hh := dist_triangle (a (r + (n : ℕ) + 1)) (L j ((n : ℕ) + 1)) (centers i (r + (n : ℕ) + 1))
    simp only [dist_eq_norm] at hh
    rw [norm_sub_rev (L j ((n : ℕ) + 1))] at hh
    linarith [hnear.2 n]
  · exact (Fintype.card_le_of_injective (Subtype.val : J → Fin p) Subtype.val_injective).trans_eq
      (Fintype.card_fin p)


private def modelOrbits {k d : ℕ} (A : Model k d) (M : ℝ) : Set IntegerSequence :=
  {a | ∃ F, Observable A M F ∧ ∃ p : A.space.AdaptedPolynomial, ControlledSpec.orbit F p = a}

private theorem model_cover (k : ℕ) :
    ∃ C : ℕ, ∀ (D d N : ℕ) (M ζ : ℝ), d ≤ D → 2 ≤ M → 0 < ζ → ζ ≤ 1 →
      ∀ A : Model.{0,0} k d, A.HasComplexity ⌊M⌋₊ →
        ∃ (q : ℕ) (L : Fin q → IntegerSequence), IsExternalCover (modelOrbits A M) N ζ L ∧
          Real.log (q : ℝ) ≤ Real.exp ((2 + (D : ℝ) + Real.log (2 * M / ζ)) ^ C) *
            (1 + Real.log (1 + (N : ℝ))) := by
  obtain ⟨a, ha⟩ := reduce_taylor k
  obtain ⟨c, b, hc⟩ := taylor_continuity k
  obtain ⟨o, ho⟩ := FiniteModels.observableNet.{0,0} k
  let J := (a + 2) * c
  obtain ⟨cp, hcp⟩ := pow_unbounded_of_one_lt (4 + (b : ℝ)) (show (1 : ℝ) < 2 by norm_num)
  obtain ⟨ck, hck⟩ := pow_unbounded_of_one_lt (k + 1 : ℝ) (show (1 : ℝ) < 2 by norm_num)
  let E := (cp + 1 + a + 1 + J + 1) + 1 + 1
  let C := ck + 1 + E + 1 + o + 1
  refine ⟨C, ?_⟩
  intro D d N M ζ hd hM hζ hζ1 A hA
  let t := 2 + (D : ℝ) + Real.log (2 * M / ζ)
  let t₀ := 2 + (d : ℝ) + Real.log (2 * M)
  let R := Real.exp (t₀ ^ a)
  let K := Real.exp (t ^ J) * (1 + (N : ℝ)) ^ b
  let η := ζ / (2 * K)
  let qg := ⌊2 * R / η⌋₊ + 1
  let H := 1 + Real.log (1 + (N : ℝ))
  have hlog : 0 ≤ Real.log (2 * M / ζ) :=
    Real.log_nonneg ((le_div_iff₀ hζ).mpr (by linarith))
  have ht : 2 ≤ t := by dsimp [t]; linarith [Nat.cast_nonneg (α := ℝ) D]
  have ht₀ : 2 ≤ t₀ := by
    dsimp [t₀]
    linarith [Nat.cast_nonneg (α := ℝ) d, Real.log_nonneg (show 1 ≤ 2 * M by linarith)]
  have hd' : (d : ℝ) ≤ D := by exact_mod_cast hd
  have ht₀t : t₀ ≤ t := by
    have hmul : 2 * M ≤ 2 * M / ζ := le_div_self (by positivity) hζ hζ1
    dsimp [t₀,t]
    linarith [Real.log_le_log (show 0 < 2 * M by linarith) hmul]
  have hR : 1 ≤ R := Real.one_le_exp (by positivity)
  have hK : 1 ≤ K := one_le_mul_of_one_le_of_one_le
    (Real.one_le_exp (by positivity)) (one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg _)))
  have hη : 0 < η := div_pos hζ (by linarith)
  have hH : 1 ≤ H := le_add_of_nonneg_right
    (Real.log_nonneg (le_add_of_nonneg_right (Nat.cast_nonneg _)))
  have hö : 0 ≤ 1 + (D : ℝ) + Real.log (2 * M / (ζ / 2)) := by
    have := Real.log_nonneg (show 1 ≤ 2 * M / (ζ / 2) from
      (le_div_iff₀ (by positivity : 0 < ζ / 2)).mpr (by linarith))
    positivity
  have hobsbase : 1 + (D : ℝ) + Real.log (2 * M / (ζ / 2)) ≤ t := by
    rw [show 2 * M / (ζ / 2) = 2 * (2 * M / ζ) by ring,
      Real.log_mul (by norm_num) (by positivity)]
    dsimp [t]
    linarith [Real.log_le_sub_one_of_pos (x := (2 : ℝ)) (by norm_num)]
  obtain ⟨qo, obs, hobs, hcover, hqo⟩ := ho D M hM d hd A hA (ζ / 2) (by positivity) (by linarith)
  have hqo' : Real.log (qo : ℝ) ≤ Real.exp (t ^ o) :=
    hqo.trans (Real.exp_le_exp.mpr (pow_le_pow_left₀ hö hobsbase _))
  obtain ⟨coef, hcoef, hgrid⟩ := coefficient_cover A R η (by linarith) hη
  let Q := Fin qo × Fin (qg ^ ((k + 1) * d))
  have hQ : Fintype.card Q = qo * qg ^ ((k + 1) * d) := by simp [Q]
  let e : Fin (Fintype.card Q) ≃ Q := (Fintype.equivFin Q).symm
  let L (i : Fin (Fintype.card Q)) : IntegerSequence := fun n =>
    obs (e i).1 (QuotientGroup.mk (taylorWord 1 (coef (e i).2).coefficient (n : ℝ)))
  refine ⟨Fintype.card Q, L, ?_, ?_⟩
  · rintro f ⟨F, hF, p, rfl⟩
    obtain ⟨u, hu, hus⟩ := ha d M hM A hA p
    obtain ⟨j, hj⟩ := hcover F hF
    obtain ⟨l, hl⟩ := hgrid u hu
    let i := e.symm (j, l)
    refine ⟨i, fun n => ?_⟩
    let s := n.val + 1
    have hs : s ≤ N := n.isLt
    have he : e i = (j, l) := e.apply_symm_apply _
    have hsZ : (((n : ℕ) : ℤ) + 1 : ℤ) = (s : ℤ) := by push_cast [s]; rfl
    simp only [L, he, hsZ, Int.cast_natCast, ControlledSpec.orbit]
    have hOrb := hus (s : ℤ)
    rw [Int.cast_natCast] at hOrb
    rw [← hOrb]
    let x := QuotientGroup.mk (s := A.space.lattice) (taylorWord 1 u.coefficient (s : ℝ))
    let y := QuotientGroup.mk (s := A.space.lattice) (taylorWord 1 (coef l).coefficient (s : ℝ))
    have hcont := hc d M R hM hR A hA (obs j) (hobs j) u (coef l) hu (hcoef l) η hη.le hl s
    have hcontBound : ‖obs j x - obs j y‖ ≤ ζ / 2 := by
      have hpar : 0 ≤ 2 + (d : ℝ) + Real.log (2 * M) + Real.log R := by
        change 0 ≤ t₀ + Real.log R
        linarith [Real.log_nonneg hR]
      have ht1 : t₀ + Real.log R ≤ t ^ (a + 2) := by
        rw [show Real.log R = t₀ ^ a from Real.log_exp _]
        exact (add_le_add ht₀t (pow_le_pow_left₀ (by linarith) ht₀t a)).trans (by
          simpa [add_comm, add_left_comm, add_assoc] using pow_add_bound ht 1 a)
      have he' : Real.exp ((t₀ + Real.log R) ^ c) ≤ Real.exp (t ^ J) := by
        apply Real.exp_le_exp.mpr
        dsimp [J]
        rw [pow_mul]
        exact pow_le_pow_left₀ hpar ht1 c
      have hbound : Real.exp ((t₀ + Real.log R) ^ c) * (1 + (s : ℝ)) ^ b ≤ K :=
        mul_le_mul he' (by gcongr) (by positivity) (by positivity)
      exact hcont.trans ((mul_le_mul_of_nonneg_right hbound hη.le).trans_eq (by
        dsimp [η]
        field_simp))
    have hh := dist_triangle (F x) (obs j x) (obs j y)
    simp only [dist_eq_norm] at hh
    linarith [hj x]
  · by_cases hqo0 : qo = 0
    · rw [hQ, hqo0, zero_mul, Nat.cast_zero, Real.log_zero]
      exact mul_nonneg (Real.exp_pos _).le (by linarith)
    rw [hQ]
    push_cast
    rw [Real.log_mul, Real.log_pow]
    · have hqg1 : 1 ≤ qg := by dsimp [qg]; omega
      have hqg1' : (1 : ℝ) ≤ qg := by exact_mod_cast hqg1
      have hηle : η ≤ 1 := (div_le_iff₀ (show 0 < 2 * K by linarith)).mpr (by linarith)
      have hlarge : 1 ≤ 2 * R / η := (le_div_iff₀ hη).mpr (by linarith)
      have hqg : (qg : ℝ) ≤ 2 * (2 * R / η) := by
        dsimp [qg]
        push_cast
        linarith [Nat.floor_le (show 0 ≤ 2 * R / η by positivity)]
      have hlogqg : Real.log (qg : ℝ) ≤
          4 + t ^ a + t ^ J + (b : ℝ) * Real.log (1 + (N : ℝ)) + t := by
        refine (Real.log_le_log (show 0 < (qg : ℝ) by linarith) hqg).trans ?_
        have hfactor : 2 * (2 * R / η) = 8 * R * K / ζ := by
          dsimp [η]
          field_simp
          <;> ring
        rw [hfactor, Real.log_div (by positivity) hζ.ne', Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by norm_num) (by positivity)]
        have hlogK : Real.log K = t ^ J + (b : ℝ) * Real.log (1 + (N : ℝ)) := by
          dsimp [K]
          rw [Real.log_mul (Real.exp_ne_zero _) (by positivity), Real.log_exp, Real.log_pow]
        have hζlog : -Real.log ζ ≤ t := by
          dsimp [t]
          rw [Real.log_div (by positivity) hζ.ne']
          linarith [Real.log_nonneg (show 1 ≤ 2 * M by linarith), Nat.cast_nonneg (α := ℝ) D]
        have h8 : Real.log 8 ≤ 4 := by
          rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]
          norm_num
          linarith [Real.log_le_sub_one_of_pos (x := (2 : ℝ)) (by norm_num)]
        rw [hlogK, show Real.log R = t₀ ^ a from Real.log_exp _]
        linarith [pow_le_pow_left₀ (show 0 ≤ t₀ by linarith) ht₀t a]
      have hpoly : 4 + (b : ℝ) + t ^ a + t ^ J + t ≤ Real.exp (t ^ E) := by
        have he₀ : 4 + (b : ℝ) ≤ Real.exp (t ^ (cp + 1)) := by
          refine (hcp.le.trans (pow_le_pow_left₀ (by norm_num) ht cp)).trans ?_
          refine (pow_le_pow_right₀ (show 1 ≤ t by linarith) (Nat.le_succ cp)).trans ?_
          change t ^ (cp + 1) ≤ Real.exp (t ^ (cp + 1))
          linarith [Real.add_one_le_exp (t ^ (cp + 1))]
        have he₁ : t ^ a ≤ Real.exp (t ^ a) := by linarith [Real.add_one_le_exp (t ^ a)]
        have he₂ : t ^ J ≤ Real.exp (t ^ J) := by linarith [Real.add_one_le_exp (t ^ J)]
        have he₃ : t ≤ Real.exp (t ^ (1 : ℕ)) := by
          rw [pow_one]
          linarith [Real.add_one_le_exp t]
        have hfinal := add_exp_bound ht (add_exp_bound ht (add_exp_bound ht he₀ he₁) he₂) he₃
        simpa only [E] using hfinal
      have hlogg' : Real.log (qg : ℝ) ≤ Real.exp (t ^ E) * H := by
        have hnon : 0 ≤ 4 + t ^ a + t ^ J + t := by positivity
        refine hlogqg.trans ?_
        calc
          _ ≤ (4 + (b : ℝ) + t ^ a + t ^ J + t) * H := by
            dsimp [H]
            nlinarith [mul_nonneg hnon (Real.log_nonneg (le_add_of_nonneg_right
              (Nat.cast_nonneg (α := ℝ) N))), Nat.cast_nonneg (α := ℝ) b]
          _ ≤ _ := mul_le_mul_of_nonneg_right hpoly (by linarith)
      have hkd : ((k + 1) * d : ℕ) ≤ Real.exp (t ^ (ck + 1)) := by
        push_cast
        have hdt : (d : ℝ) ≤ t := by dsimp [t]; linarith
        calc
          _ ≤ t ^ ck * t := mul_le_mul
            (hck.le.trans (pow_le_pow_left₀ (by norm_num) ht ck)) hdt (by positivity) (by positivity)
          _ ≤ _ := by rw [← pow_succ]; linarith [Real.add_one_le_exp (t ^ (ck + 1))]
      change Real.log (qo : ℝ) + (((k + 1) * d : ℕ) : ℝ) * Real.log (qg : ℝ) ≤ _
      calc
        _ ≤ (Real.exp (t ^ o) + Real.exp (t ^ (ck + 1)) * Real.exp (t ^ E)) * H := by
          simp only [add_mul, mul_assoc]
          apply add_le_add
          · exact hqo'.trans (le_mul_of_one_le_right (by positivity) hH)
          · exact mul_le_mul (by simpa only [Nat.add_mul] using hkd) hlogg' (Real.log_nonneg hqg1') (by positivity)
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (by linarith)
          dsimp [C]
          rw [add_comm (ck + 1 + E + 1) o]
          exact add_exp_bound ht le_rfl (mul_exp_bound ht le_rfl le_rfl (by positivity))
    · exact_mod_cast hqo0
    · exact pow_ne_zero _ (by exact_mod_cast Nat.succ_ne_zero ⌊2 * R / η⌋₊)


private theorem combine_covers {ι : Type} [Fintype ι] {N : ℕ} {ζ E : ℝ} (hE : 0 ≤ E)
    (S : ι → Set IntegerSequence)
    (h : ∀ j, ∃ (q : ℕ) (L : Fin q → IntegerSequence),
      IsExternalCover (S j) N ζ L ∧ Real.log (q : ℝ) ≤ E) :
    ∃ (q : ℕ) (L : Fin q → IntegerSequence),
      IsExternalCover (⋃ j, S j) N ζ L ∧ Real.log (q : ℝ) ≤ Real.log (Fintype.card ι : ℝ) + E := by
  classical
  choose q L hL hq using h
  let I := Σ j : ι, Fin (q j)
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  refine ⟨Fintype.card I, fun i => L (e i).1 (e i).2, ?_, ?_⟩
  · intro f hf
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hf
    obtain ⟨a, ha⟩ := hL j f hj
    let x : I := ⟨j,a⟩
    refine ⟨e.symm x, ?_⟩
    dsimp only
    rw [e.apply_symm_apply x]
    exact ha
  · by_cases hI : Fintype.card I = 0
    · rw [hI, Nat.cast_zero, Real.log_zero]
      exact add_nonneg (Real.log_natCast_nonneg _) hE
    have hI' : (0 : ℝ) < Fintype.card I := by exact_mod_cast Nat.pos_of_ne_zero hI
    have hι : (0 : ℝ) < Fintype.card ι := by
      let : Nonempty I := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hI)
      let : Nonempty ι := ⟨(Classical.choice ‹Nonempty I›).1⟩
      exact_mod_cast Fintype.card_pos (α := ι)
    have hcount : (Fintype.card I : ℝ) ≤ (Fintype.card ι : ℝ) * Real.exp E := by
      simp only [I, Fintype.card_sigma, Fintype.card_fin, Nat.cast_sum]
      calc
        _ ≤ ∑ _ : ι, Real.exp E := Finset.sum_le_sum fun j _ => by
          by_cases hj : q j = 0
          · rw [hj, Nat.cast_zero]
            exact (Real.exp_pos _).le
          · exact Real.le_exp_of_log_le (hq j)
        _ = _ := by simp [nsmul_eq_mul]
    simpa only [Real.log_mul hι.ne' (Real.exp_ne_zero _), Real.log_exp] using
      Real.log_le_log hI' hcount

private theorem pullback_observable {k d : ℕ} {A B : Model k d} (I : Identification A B)
    {M : ℝ} {F : B.space.Quotient → ℂ} (hF : Observable B M F) :
    Observable A M (F ∘ I.quotient) := by
  refine ⟨fun x => hF.1 _, ?_, ?_⟩
  · obtain ⟨C, hC, hh⟩ := hF.2.1
    exact ⟨C, hC, fun x y => by simpa only [Function.comp_apply, I.quotient_dist] using
        (hh (I.quotient x) (I.quotient y))⟩
  · have hrange : (Set.range fun x => ‖(F ∘ I.quotient) x‖) = Set.range fun x => ‖F x‖ := by
      ext z
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨I.quotient x, rfl⟩
      · rintro ⟨x, rfl⟩
        obtain ⟨y, rfl⟩ := I.quotient.surjective x
        exact ⟨y, rfl⟩
    have hC : {C : ℝ | 0 ≤ C ∧ ∀ x y, ‖(F ∘ I.quotient) x - (F ∘ I.quotient) y‖ ≤
        C * A.basis.quotientDistance x y} =
      {C : ℝ | 0 ≤ C ∧ ∀ x y, ‖F x - F y‖ ≤ C * B.basis.quotientDistance x y} := by
      ext C
      constructor
      · rintro ⟨hC, hh⟩
        refine ⟨hC, fun x y => ?_⟩
        obtain ⟨x, rfl⟩ := I.quotient.surjective x
        obtain ⟨y, rfl⟩ := I.quotient.surjective y
        simpa only [Function.comp_apply, I.quotient_dist] using hh x y
      · rintro ⟨hC, hh⟩
        exact ⟨hC, fun x y => by simpa only [Function.comp_apply, I.quotient_dist] using
            (hh (I.quotient x) (I.quotient y))⟩
    simpa only [AdaptedIntegralBasis.lipschitzNorm, iSup, hrange, hC] using hF.2.2

private def testOrbits (k D : ℕ) (M : ℝ) : Set IntegerSequence :=
  {f | ∃ (d : ℕ) (_ : d ≤ D) (A : Model.{0,0} k d), A.HasComplexity ⌊M⌋₊ ∧ f ∈ modelOrbits A M}

private theorem degree_cover (k : ℕ) :
    ∃ C : ℕ, ∀ (D N : ℕ) (M ζ : ℝ), 2 ≤ M → 0 < ζ → ζ ≤ 1 →
      ∃ (q : ℕ) (L : Fin q → IntegerSequence), IsExternalCover (testOrbits k D M) N ζ L ∧
        Real.log (q : ℝ) ≤ Real.exp ((2 + (D : ℝ) + Real.log (2 * M / ζ)) ^ C) *
          (1 + Real.log (1 + (N : ℝ))) := by
  obtain ⟨c, hc⟩ := FiniteModels.modelCount.{0,0} k
  obtain ⟨b, hb⟩ := model_cover k
  refine ⟨c + b + 1, ?_⟩
  intro D N M ζ hM hζ hζ1
  let t := 2 + (D : ℝ) + Real.log (2 * M / ζ)
  let H := 1 + Real.log (1 + (N : ℝ))
  have ht : 2 ≤ t := by
    dsimp [t]
    linarith [Nat.cast_nonneg (α := ℝ) D, Real.log_nonneg
      ((le_div_iff₀ hζ).mpr (show 1 * ζ ≤ 2 * M by linarith))]
  have hH : 1 ≤ H := le_add_of_nonneg_right
    (Real.log_nonneg (le_add_of_nonneg_right (Nat.cast_nonneg _)))
  obtain ⟨p, A, hA, hp⟩ := hc D M hM
  have hpLog : Real.log (p : ℝ) ≤ Real.exp (t ^ c) := by
    by_cases hp0 : p = 0
    · simp [hp0, (Real.exp_pos _).le]
    have hpPos : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero hp0
    have hx : 0 ≤ 1 + (D : ℝ) + Real.log (2 * M) := by
      linarith [Nat.cast_nonneg (α := ℝ) D, Real.log_nonneg (show 1 ≤ 2 * M by linarith)]
    have hxt : 1 + (D : ℝ) + Real.log (2 * M) ≤ t := by
      dsimp [t]
      linarith [Real.log_le_log (show 0 < 2 * M by positivity)
        (le_div_self (show 0 ≤ 2 * M by positivity) hζ hζ1)]
    exact (Real.log_le_log hpPos hp).trans (by
      rw [Real.log_exp]
      exact (pow_le_pow_left₀ hx hxt c).trans (by linarith [Real.add_one_le_exp (t ^ c)]))
  obtain ⟨q, L, hL, hq⟩ := combine_covers (N := N) (ζ := ζ)
    (show 0 ≤ Real.exp (t ^ b) * H by exact mul_nonneg (Real.exp_pos _).le (by linarith))
    (fun j => modelOrbits (A j).2 M) (fun j =>
      hb D (A j).1 N M ζ (hA.1 j).1 hM hζ hζ1 (A j).2 (hA.1 j).2)
  refine ⟨q, L, ?_, ?_⟩
  · rintro f ⟨d, hd, B, hB, F, hF, z, rfl⟩
    obtain ⟨j, hj, hdata⟩ := hA.2 d hd B hB
    have hm : ControlledSpec.orbit F z ∈ modelOrbits (A j).2 M := by
      cases hj
      obtain ⟨I⟩ := FiniteModels.identification _ _ hdata
      let w := I.polynomial.symm z
      refine ⟨F ∘ I.quotient, pullback_observable I hF, w, ?_⟩
      have hh := I.nilsequence F w
      rw [I.polynomial.apply_symm_apply] at hh
      exact hh.symm
    exact hL _ (Set.mem_iUnion.mpr ⟨j, hm⟩)
  · refine hq.trans ?_
    rw [Fintype.card_fin]
    calc
      _ ≤ (Real.exp (t ^ c) + Real.exp (t ^ b)) * H := by
        rw [add_mul]
        have hh := le_mul_of_one_le_right (Real.exp_pos (t ^ c)).le hH
        linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (add_exp_bound ht le_rfl le_rfl) (by linarith)

theorem internal_net : internalNetStatement := by
  classical
  intro k
  choose c hc using degree_cover
  let B := ∑ j : Fin (k + 1), c j.val
  obtain ⟨a, ha⟩ := pow_unbounded_of_one_lt (Real.log (k + 1 : ℝ)) (show (1 : ℝ) < 2 by norm_num)
  refine ⟨2 * (a + B + 1), ?_⟩
  intro D N M ζ hM hζ hζ1 r S hS
  let t := 2 + (D : ℝ) + Real.log (2 * M / ζ)
  let s := 2 + (D : ℝ) + Real.log (2 * M / (ζ / 2))
  let H := 1 + Real.log (1 + (N : ℝ))
  have ht : 2 ≤ t := by
    dsimp [t]
    linarith [Nat.cast_nonneg (α := ℝ) D, Real.log_nonneg
      ((le_div_iff₀ hζ).mpr (show 1 * ζ ≤ 2 * M by linarith))]
  have hs : 2 ≤ s := by
    dsimp [s]
    linarith [Nat.cast_nonneg (α := ℝ) D, Real.log_nonneg
      ((le_div_iff₀ (show 0 < ζ / 2 by positivity)).mpr (show 1 * (ζ / 2) ≤ 2 * M by linarith))]
  have hH : 1 ≤ H := le_add_of_nonneg_right
    (Real.log_nonneg (le_add_of_nonneg_right (Nat.cast_nonneg _)))
  have hst : s ≤ t ^ 2 := by
    dsimp [s]
    rw [show 2 * M / (ζ / 2) = 2 * (2 * M / ζ) by ring,
      Real.log_mul (by norm_num) (by positivity)]
    rw [show 2 + (D : ℝ) + (Real.log 2 + Real.log (2 * M / ζ)) = t + Real.log 2 by dsimp [t]; ring]
    nlinarith [Real.log_le_sub_one_of_pos (x := (2 : ℝ)) (by norm_num)]
  obtain ⟨q, L, hL, hq⟩ := combine_covers (N := N) (ζ := ζ / 2)
    (show 0 ≤ Real.exp (s ^ B) * H by exact mul_nonneg (Real.exp_pos _).le (by linarith))
    (fun j : Fin (k + 1) => testOrbits j.val D M) (fun j => by
      obtain ⟨q, L, hL, hq⟩ := hc j.val D N M (ζ / 2) hM (by positivity) (by linarith)
      have hj : c j.val ≤ B :=
        Finset.single_le_sum (f := fun i : Fin (k + 1) => c i.val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      exact ⟨q, L, hL, hq.trans (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (pow_le_pow_right₀ (show 1 ≤ s by linarith) hj)) (by linarith))⟩)
  obtain ⟨p, centers, hcenters, hp⟩ := internalize hζ.le L hL (r := r) (S := S) (fun f hf => by
    obtain ⟨G, j, hj, X, d, V, F, hd, hdata, hlip, hF, hunit, z, he⟩ :=
      test_translate k D M M f r (hS f hf)
    let A : Model j d := ⟨G, X, V⟩
    have hA : A.HasComplexity ⌊M⌋₊ :=
      (FiniteModels.complexityFloor A (show 0 ≤ M by linarith)).mpr hdata
    exact Set.mem_iUnion.mpr ⟨⟨j, Nat.lt_succ_of_le hj⟩, d, by exact_mod_cast hd,
      A, hA, F, ⟨hunit, hF, hlip⟩, z, he⟩)
  have hqa : Real.log (Fintype.card (Fin (k + 1)) : ℝ) ≤ Real.exp (s ^ a) := by
    simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one]
    exact (ha.le.trans (pow_le_pow_left₀ (by norm_num) hs a)).trans
      (by linarith [Real.add_one_le_exp (s ^ a)])
  refine ⟨p, centers, hcenters, ?_⟩
  by_cases hp0 : p = 0
  · rw [hp0, Nat.cast_zero, Real.log_zero]
    exact mul_nonneg (Real.exp_pos _).le (by linarith)
  calc
    _ ≤ Real.log (q : ℝ) := Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hp0)
      (by exact_mod_cast hp)
    _ ≤ Real.log (Fintype.card (Fin (k + 1)) : ℝ) + Real.exp (s ^ B) * H := hq
    _ ≤ (Real.exp (s ^ a) + Real.exp (s ^ B)) * H := by
      rw [add_mul]
      linarith [hqa.trans (le_mul_of_one_le_right (Real.exp_pos (s ^ a)).le hH)]
    _ ≤ Real.exp (s ^ (a + B + 1)) * H :=
      mul_le_mul_of_nonneg_right (add_exp_bound hs le_rfl le_rfl) (by linarith)
    _ ≤ _ := by
      rw [pow_mul]
      exact mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (pow_le_pow_left₀ (by linarith) hst _)) (by linarith)

theorem controlled_net : controlledNetStatement.{w} := controlledNet_of_internal internal_net


open scoped Manifold ContDiff
open Manifold

set_option backward.isDefEq.respectTransparency false

private def exponentialHomeomorph (G : NilpotentLieGroup.{0,0}) : G.Model ≃ₜ G.G :=
  let h := Bch.diffeomorphism G
  ⟨⟨G.exp, G.log, h.1, h.2.1⟩, h.2.2.1.continuous, h.2.2.2.continuous⟩

private local instance productChart (G H : NilpotentLieGroup.{0,0}) :
    ChartedSpace (G.Model × H.Model) (G.G × H.G) :=
  prodChartedSpace G.Model G.G H.Model H.G

private abbrev productGroup (G H : NilpotentLieGroup.{0,0}) : NilpotentLieGroup.{0,0} where
  Model := G.Model × H.Model
  G := G.G × H.G
  manifold := by
    rw [modelWithCornersSelf_prod]
    exact inferInstanceAs (IsManifold (𝓘(ℝ, G.Model).prod 𝓘(ℝ, H.Model)) ∞ (G.G × H.G))
  lieGroup := by
    rw [modelWithCornersSelf_prod]
    exact inferInstanceAs (LieGroup (𝓘(ℝ, G.Model).prod 𝓘(ℝ, H.Model)) ∞ (G.G × H.G))
  simplyConnected := by
    let : ContractibleSpace (G.G × H.G) :=
      ((exponentialHomeomorph G).prodCongr (exponentialHomeomorph H)).symm.contractibleSpace
    infer_instance

private theorem product_exp (G H : NilpotentLieGroup.{0,0}) (X : (productGroup G H).Algebra) :
    (productGroup G H).exp X = (G.exp X.1, H.exp X.2) := by
  let P := productGroup G H
  let e (V : P.Algebra) : P.G := (G.exp V.1, H.exp V.2)
  suffices he : P.IsExponential e from congrFun ((ExpDerivative.exponential P).2 e he).symm X
  have hG := (ExpDerivative.exponential G).1
  have hH := (ExpDerivative.exponential H).1
  constructor
  · exact Prod.ext hG.1 hH.1
  intro V
  change ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, G.Model × H.Model) 1
    (fun t : ℝ => (G.exp (t • V.1), H.exp (t • V.2))) ∧ _
  refine ⟨by rw [modelWithCornersSelf_prod]; exact (hG.2 V.1).1.prodMk (hH.2 V.2).1, ?_⟩
  intro t
  let g := G.exp (t • V.1)
  let h := H.exp (t • V.2)
  let I := 𝓘(ℝ, G.Model)
  let J := 𝓘(ℝ, H.Model)
  let W := (NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1
  have dg : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun s : ℝ => G.exp (s • V.1)) t :=
    (hG.2 V.1).1.contMDiffAt.mdifferentiableAt (by simp)
  have dh : MDifferentiableAt 𝓘(ℝ, ℝ) J (fun s : ℝ => H.exp (s • V.2)) t :=
    (hH.2 V.2).1.contMDiffAt.mdifferentiableAt (by simp)
  have dl : MDifferentiableAt I I (fun x : G.G => g * x) 1 :=
    (contMDiff_mul_left (n := ∞)).contMDiffAt.mdifferentiableAt (by simp)
  have dr : MDifferentiableAt J J (fun y : H.G => h * y) 1 :=
    (contMDiff_mul_left (n := ∞)).contMDiffAt.mdifferentiableAt (by simp)
  change (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, G.Model × H.Model)
    (fun s : ℝ => (G.exp (s • V.1), H.exp (s • V.2))) t) W =
    (mfderiv 𝓘(ℝ, G.Model × H.Model) 𝓘(ℝ, G.Model × H.Model)
      (Prod.map (fun x : G.G => g * x) (fun y : H.G => h * y)) (1, 1)) V
  rw [modelWithCornersSelf_prod, mfderiv_prodMk dg dh, mfderiv_prodMap dl dr]
  exact Prod.ext ((hG.2 V.1).2 t) ((hH.2 V.2).2 t)

private theorem product_adjoint (G H : NilpotentLieGroup.{0,0}) (g : G.G) (h : H.G)
    (Y : (productGroup G H).Algebra) :
    ExpDerivative.adjoint (productGroup G H) (g,h) Y =
      (ExpDerivative.adjoint G g Y.1, ExpDerivative.adjoint H h Y.2) := by
  let I := 𝓘(ℝ, G.Model)
  let J := 𝓘(ℝ, H.Model)
  have dg : MDifferentiableAt I I (fun z : G.G => g * z * g⁻¹) 1 :=
    ((contMDiff_const.mul contMDiff_id).mul contMDiff_const : ContMDiff I I ∞ _)
      |>.contMDiffAt.mdifferentiableAt (by simp)
  have dh : MDifferentiableAt J J (fun z : H.G => h * z * h⁻¹) 1 :=
    ((contMDiff_const.mul contMDiff_id).mul contMDiff_const : ContMDiff J J ∞ _)
      |>.contMDiffAt.mdifferentiableAt (by simp)
  change (mfderiv 𝓘(ℝ, G.Model × H.Model) 𝓘(ℝ, G.Model × H.Model)
    (Prod.map (fun z : G.G => g * z * g⁻¹) (fun z : H.G => h * z * h⁻¹)) (1, 1)) Y = _
  rw [modelWithCornersSelf_prod, mfderiv_prodMap dg dh]
  rfl

private theorem product_bracket (G H : NilpotentLieGroup.{0,0}) (X Y : (productGroup G H).Algebra) :
    (⁅X,Y⁆ : (productGroup G H).Algebra) = (LieAlgebra.ad ℝ G.Algebra X.1 Y.1, LieAlgebra.ad ℝ H.Algebra X.2 Y.2) := by
  let P := productGroup G H
  have hp := ExpDerivative.hasDerivAt_adjoint_exp_zero P X Y
  have hg := ExpDerivative.hasDerivAt_adjoint_exp_zero G X.1 Y.1
  have hh := ExpDerivative.hasDerivAt_adjoint_exp_zero H X.2 Y.2
  have hfun : (fun t : ℝ => (show P.Model from ExpDerivative.adjoint P (P.exp (t • X)) Y)) =
      fun t : ℝ => (ExpDerivative.adjoint G (G.exp (t • X.1)) Y.1,
        ExpDerivative.adjoint H (H.exp (t • X.2)) Y.2) := by
    funext t
    change ExpDerivative.adjoint P ((productGroup G H).exp (t • X)) Y = _
    rw [product_exp, product_adjoint]
    rfl
  rw [hfun] at hp
  have hj : HasDerivAt (fun t : ℝ =>
      ((show G.Model from ExpDerivative.adjoint G (G.exp (t • X.1)) Y.1),
        (show H.Model from ExpDerivative.adjoint H (H.exp (t • X.2)) Y.2)))
      ((show G.Model from LieAlgebra.ad ℝ G.Algebra X.1 Y.1),
        (show H.Model from LieAlgebra.ad ℝ H.Algebra X.2 Y.2)) 0 :=
    HasDerivAt.prodMk (F := G.Model) (G := H.Model) hg hh
  exact hp.unique hj

private theorem product_discrete {G H : Type} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] (Γ : Subgroup G) (Λ : Subgroup H)
    [DiscreteTopology Γ] [DiscreteTopology Λ] :
    DiscreteTopology (Γ.prod Λ) :=
  (Homeomorph.Set.prod (Γ : Set G) (Λ : Set H)).discreteTopology_iff.mpr inferInstance

private def productQuotientMap {G H : Type} [Group G] [Group H]
    (Γ : Subgroup G) (Λ : Subgroup H) :
    (G ⧸ Γ) × (H ⧸ Λ) → (G × H) ⧸ (Γ.prod Λ) := fun p =>
  Quotient.liftOn₂ p.1 p.2 (fun x y => QuotientGroup.mk (x,y)) (by
    intro x y x' y' hx hy
    apply QuotientGroup.eq.mpr
    exact ⟨(QuotientGroup.leftRel_apply).mp hx, (QuotientGroup.leftRel_apply).mp hy⟩)

private theorem product_lattice {G H : Type} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup G] [IsTopologicalGroup H]
    (Γ : Subgroup G) (Λ : Subgroup H) (hΓ : IsLattice Γ) (hΛ : IsLattice Λ) :
    IsLattice (Γ.prod Λ) := by
  let : DiscreteTopology Γ := hΓ.1
  let : DiscreteTopology Λ := hΛ.1
  let : CompactSpace (G ⧸ Γ) := hΓ.2
  let : CompactSpace (H ⧸ Λ) := hΛ.2
  refine ⟨product_discrete Γ Λ, ?_⟩
  have hsurj : Function.Surjective (productQuotientMap Γ Λ) := by
    intro z
    obtain ⟨⟨x,y⟩, rfl⟩ := QuotientGroup.mk_surjective z
    exact ⟨(QuotientGroup.mk x, QuotientGroup.mk y), rfl⟩
  have hcon : Continuous (productQuotientMap Γ Λ) := by
    rw [← ((QuotientGroup.isOpenQuotientMap_mk (N := Γ)).prodMap
      (QuotientGroup.isOpenQuotientMap_mk (N := Λ))).continuous_comp_iff]
    exact QuotientGroup.continuous_mk
  exact hsurj.compactSpace hcon


private theorem lattice_of_mulEquiv {G H : Type} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H]
    (e : G ≃* H) (h : G ≃ₜ H) (he : ∀ x, h x = e x)
    (Γ : Subgroup G) (Λ : Subgroup H) (hΛ : ∀ x, e x ∈ Λ ↔ x ∈ Γ)
    (hΓ : IsLattice Γ) : IsLattice Λ := by
  letI : DiscreteTopology Γ := hΓ.1
  letI : CompactSpace (G ⧸ Γ) := hΓ.2
  have he' : ∀ x, h x ∈ (Λ : Set H) ↔ x ∈ (Γ : Set G) := fun x => by
    rw [he]
    exact hΛ x
  refine ⟨(h.subtype (fun x => (he' x).symm)).discreteTopology_iff.mp inferInstance, ?_⟩
  let f : G ⧸ Γ → H ⧸ Λ := Quotient.lift (fun x => QuotientGroup.mk (e x)) (by
    intro x y hxy
    apply QuotientGroup.eq.mpr
    rw [← map_inv, ← map_mul, hΛ]
    exact QuotientGroup.leftRel_apply.mp hxy)
  have hsurj : Function.Surjective f := by
    intro q
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨x, rfl⟩ := e.surjective y
    exact ⟨QuotientGroup.mk x, rfl⟩
  have hcon : Continuous f := by
    have hq := (QuotientGroup.isQuotientMap_mk Γ).continuous_iff (g := f)
    apply hq.mpr
    change Continuous (fun x => QuotientGroup.mk (e x) : G → H ⧸ Λ)
    simp_rw [← he]
    exact (QuotientGroup.continuous_mk (N := Λ)).comp h.continuous
  exact hsurj.compactSpace hcon

private theorem subgroupOf_product_lattice {G H : Type} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup G] [IsTopologicalGroup H]
    (X : Subgroup G) (Y : Subgroup H) (Γ : Subgroup G) (Λ : Subgroup H)
    (hΓ : IsLattice (Γ.subgroupOf X)) (hΛ : IsLattice (Λ.subgroupOf Y)) :
    IsLattice ((Γ.prod Λ).subgroupOf (X.prod Y)) := by
  let h : (X × Y) ≃ₜ (X.prod Y) := (Homeomorph.Set.prod (X : Set G) (Y : Set H)).symm
  let e : (X × Y) ≃* (X.prod Y) := ⟨h.toEquiv, fun _ _ => rfl⟩
  exact lattice_of_mulEquiv e h (fun _ => rfl) _ _ (fun _ => Iff.rfl) (product_lattice _ _ hΓ hΛ)

private def productSpace {G H : NilpotentLieGroup.{0,0}} {k : ℕ}
    (A : FilteredNilmanifold G k) (B : FilteredNilmanifold H k) :
    FilteredNilmanifold (productGroup G H) k where
  lattice := A.lattice.prod B.lattice
  isLattice := product_lattice _ _ A.isLattice B.isLattice
  layer i := (A.layer i).prod (B.layer i)
  layer_zero := by simp [A.layer_zero, B.layer_zero, Subgroup.top_prod_top]
  layer_one := by simp [A.layer_one, B.layer_one, Subgroup.top_prod_top]
  decreasing _ _ h := fun _ hx => ⟨A.decreasing h hx.1, B.decreasing h hx.2⟩
  trivial i hi := by simp [A.trivial i hi, B.trivial i hi, Subgroup.bot_prod_bot]
  commutator_le i j := (Subgroup.commutator_prod_prod (A.layer i) (A.layer j) (B.layer i) (B.layer j)).le.trans
    (fun _ hx => ⟨A.commutator_le i j hx.1, B.commutator_le i j hx.2⟩)
  closed i := (A.closed i).prod (B.closed i)
  connected i := (A.connected i).prod (B.connected i)
  rational i := subgroupOf_product_lattice _ _ _ _ (A.rational i) (B.rational i)

private abbrev extendDegree {G : NilpotentLieGroup.{0,0}} {j k : ℕ}
    (A : FilteredNilmanifold G j) (h : j ≤ k) : FilteredNilmanifold G k where
  lattice := A.lattice
  isLattice := A.isLattice
  layer := A.layer
  layer_zero := A.layer_zero
  layer_one := A.layer_one
  decreasing := A.decreasing
  trivial n hn := A.trivial n (h.trans_lt hn)
  commutator_le := A.commutator_le
  closed := A.closed
  connected := A.connected
  rational := A.rational

private abbrev extendBasis {G : NilpotentLieGroup.{0,0}} {j k d : ℕ}
    {A : FilteredNilmanifold G j} (V : AdaptedIntegralBasis A d) (h : j ≤ k) :
    AdaptedIntegralBasis (extendDegree A h) d where
  basis := V.basis
  ideal_tail := V.ideal_tail
  adapted_tail := V.adapted_tail
  bijective := V.bijective
  integral := V.integral

private theorem extendDegree_distance {G : NilpotentLieGroup.{0,0}} {j k d : ℕ}
    {A : FilteredNilmanifold G j} (V : AdaptedIntegralBasis A d) (h : j ≤ k)
    (x y : A.Quotient) :
    (extendBasis V h).quotientDistance x y = V.quotientDistance x y := by
  let W := extendBasis V h
  have hstep (x y : G.G) : W.stepCost x y = V.stepCost x y := rfl
  have hchain (s : List G.G) (x y : G.G) : W.chainCost x s y = V.chainCost x s y := by
    induction s generalizing x with
    | nil => exact hstep _ _
    | cons z s ih =>
      change W.stepCost x z + W.chainCost z s y = V.stepCost x z + V.chainCost z s y
      rw [hstep, ih]
  have hd (x y : G.G) : W.chainDistance x y = V.chainDistance x y := by
    simp only [AdaptedIntegralBasis.chainDistance, hchain]
  change W.quotientDistance x y = _
  simp only [AdaptedIntegralBasis.quotientDistance, hd]

private theorem extendDegree_lip {G : NilpotentLieGroup.{0,0}} {j k d : ℕ}
    {A : FilteredNilmanifold G j} (V : AdaptedIntegralBasis A d) (h : j ≤ k)
    (F : A.Quotient → ℂ) :
    ((extendBasis V h).LipschitzObservable F ↔ V.LipschitzObservable F) ∧
      (extendBasis V h).lipschitzNorm F = V.lipschitzNorm F := by
  constructor
  · simp only [AdaptedIntegralBasis.LipschitzObservable, extendDegree_distance]
  · simp only [AdaptedIntegralBasis.lipschitzNorm, extendDegree_distance]

private def extendTrajectory {G : NilpotentLieGroup.{0,0}} {j k : ℕ}
    {A : FilteredNilmanifold G j} (p : A.AdaptedPolynomial) (h : j ≤ k) :
    (extendDegree A h).AdaptedPolynomial :=
  ⟨fun i => if hi : i.val < j + 1 then p.coefficient ⟨i.val, hi⟩ else 0, fun i => by
    split
    · rename_i hi
      exact p.mem_layer ⟨i.val, hi⟩
    · change G.exp 0 ∈ A.layer i
      rw [exp_one_of_zero]
      exact Subgroup.one_mem _⟩

private theorem extendTrajectory_eval {G : NilpotentLieGroup.{0,0}} {j k : ℕ}
    {A : FilteredNilmanifold G j} (p : A.AdaptedPolynomial) (h : j ≤ k) (t : ℝ) :
    FilteredLieGroup.AdaptedPolynomial.eval (extendTrajectory p h) t =
      FilteredLieGroup.AdaptedPolynomial.eval p t := by
  unfold FilteredLieGroup.AdaptedPolynomial.eval
  congr 1
  change (∑ i : Fin (k + 1), t ^ i.val •
    (if hi : i.val < j + 1 then p.coefficient ⟨i.val, hi⟩ else 0)) =
      ∑ i : Fin (j + 1), t ^ i.val • p.coefficient i
  let p' (i : ℕ) := t ^ i • (if hi : i < j + 1 then p.coefficient ⟨i, hi⟩ else 0)
  have hp' (i : Fin (j + 1)) : p' i.val = t ^ i.val • p.coefficient i := by simp only [p', dite_eq_left i.isLt, Fin.eta]
  change (∑ i : Fin (k + 1), p' i.val) = _
  simp_rw [← hp']
  rw [Fin.sum_univ_eq_sum_range, Fin.sum_univ_eq_sum_range]
  symm
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro i _ hi
  simp only [p', dite_eq_right (fun h => hi (Finset.mem_range.mpr h)), smul_zero]


private theorem upper_set_tail {d : ℕ} (P : Fin d → Prop) (hP : ∀ i j, i ≤ j → P i → P j) :
    ∃ q ≤ d, ∀ i, P i ↔ q ≤ (i : ℕ) := by
  classical
  let S := Finset.univ.filter P
  by_cases hS : S.Nonempty
  · let j := S.min' hS
    have hj : P j := (Finset.mem_filter.mp (S.min'_mem hS)).2
    exact ⟨j, j.isLt.le, fun i =>
      ⟨fun hi => S.min'_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩),
        fun hi => hP j i hi hj⟩⟩
  · refine ⟨d, le_rfl, fun i => ⟨fun hi => ?_, fun hi => (i.isLt.not_ge hi).elim⟩⟩
    exact (hS ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩).elim

private noncomputable def filtrationRank {k d : ℕ} (A : Model.{0,0} k d) (j : Fin d) : ℕ :=
  letI := Classical.decPred (fun i => A.basis.basis j ∈ A.space.lieLayer i)
  Nat.findGreatest (fun i => A.basis.basis j ∈ A.space.lieLayer i) k

private theorem rank_iff {k d : ℕ} (A : Model.{0,0} k d) (j : Fin d) {i : ℕ}
    (hi : i ≤ k) : i ≤ filtrationRank A j ↔ A.basis.basis j ∈ A.space.lieLayer i := by
  classical
  constructor
  · intro h
    by_cases h0 : filtrationRank A j = 0
    · obtain rfl : i = 0 := by omega
      change A.group.exp (A.basis.basis j) ∈ A.space.layer 0
      simp [A.space.layer_zero]
    · exact A.space.decreasing h (Nat.findGreatest_of_ne_zero (P := fun n => A.basis.basis j ∈ A.space.lieLayer n) rfl h0)
  · exact Nat.le_findGreatest (P := fun n => A.basis.basis j ∈ A.space.lieLayer n) hi

private theorem rank_mono {k d : ℕ} (A : Model.{0,0} k d) : Monotone (filtrationRank A) := by
  classical
  intro a b hab
  have hka : filtrationRank A a ≤ k := Nat.findGreatest_le (P := fun n => A.basis.basis a ∈ A.space.lieLayer n) k
  apply (rank_iff A b hka).mpr
  have ha := (rank_iff A a hka).mp le_rfl
  obtain ⟨q, _, hq⟩ := A.basis.adapted_tail (filtrationRank A a)
  rw [hq] at ha ⊢
  have ha' : q ≤ a.val := by
    by_contra h'
    have := (mem_tail_iff_coords A.basis.basis q _).mp ha a (by omega)
    simpa using this
  exact Submodule.subset_span ⟨b, ha'.trans hab, rfl⟩

private theorem merge_ranks {k d e : ℕ} (A : Model.{0,0} k d) (B : Model.{0,0} k e) :
    ∃ σ : Fin (d + e) ≃ (Fin d ⊕ Fin e),
      Monotone (Sum.elim (filtrationRank A) (filtrationRank B) ∘ σ) ∧
      StrictMono (fun i => σ.symm (Sum.inl i)) ∧
      StrictMono (fun i => σ.symm (Sum.inr i)) := by
  let w := Sum.elim (filtrationRank A) (filtrationRank B)
  let ix : Fin d ⊕ Fin e ≃ Fin (d + e) := finSumFinEquiv
  let key (i : Fin d ⊕ Fin e) := toLex (w i, ix i)
  have hkey : Function.Injective key := fun i j h =>
    ix.injective (congrArg (fun z => (ofLex z).2) h)
  let T := Set.range key
  let e' : (Fin d ⊕ Fin e) ≃ T := Equiv.ofInjective key hkey
  let : Fintype T := Fintype.ofEquiv (Fin d ⊕ Fin e) e'
  have hcard : Fintype.card T = d + e := (Fintype.card_congr e').symm.trans (by simp)
  let o := Fintype.orderIsoFinOfCardEq T hcard
  let σ := o.toEquiv.trans e'.symm
  have hval (i : Fin (d + e)) : (o i : ℕ ×ₗ Fin (d + e)) = key (σ i) := by
    have h := e'.apply_symm_apply (o i)
    exact (congrArg Subtype.val h).symm
  have hkeyord (i j : Fin (d + e)) : key (σ i) < key (σ j) ↔ i < j := by
    rw [← hval, ← hval]
    exact o.lt_iff_lt
  refine ⟨σ, ?_, ?_, ?_⟩
  · intro i j hij
    rcases hij.lt_or_eq with hlt | rfl
    · exact (Prod.Lex.toLex_lt_toLex'.mp ((hkeyord i j).mpr hlt)).1
    · exact le_rfl
  · intro i j hij
    rw [← hkeyord, σ.apply_symm_apply, σ.apply_symm_apply]
    apply Prod.Lex.toLex_lt_toLex'.mpr
    exact ⟨rank_mono A hij.le, fun _ => hij⟩
  · intro i j hij
    rw [← hkeyord, σ.apply_symm_apply, σ.apply_symm_apply]
    apply Prod.Lex.toLex_lt_toLex'.mpr
    refine ⟨rank_mono B hij.le, fun _ => ?_⟩
    change d + i.val < d + j.val
    omega

private def leftTag {α β : Type} : α ⊕ β → Option α
  | .inl a => some a
  | .inr _ => none

private def rightTag {α β : Type} : α ⊕ β → Option β
  | .inl _ => none
  | .inr b => some b

private theorem left_sorted {d e : ℕ} (σ : Fin (d + e) ≃ (Fin d ⊕ Fin e))
    (hs : StrictMono (fun i => σ.symm (Sum.inl i))) :
    (List.ofFn σ).filterMap leftTag = List.ofFn (fun i : Fin d => i) := by
  have hp : (List.ofFn σ).Pairwise (fun a b => σ.symm a < σ.symm b) := by
    rw [List.pairwise_ofFn]
    simpa
  have hsort := hp.filterMap (S := (· < ·)) leftTag (fun a b hab x hx y hy => by
    cases a <;> cases b <;> simp_all [leftTag, hs.lt_iff_lt])
  have hid : (List.ofFn (fun i : Fin d => i)).Pairwise (· < ·) := by
    rw [List.pairwise_ofFn]
    exact fun _ _ h => h
  apply List.SortedLT.eq_of_mem_iff hsort.sortedLT hid.sortedLT
  intro i
  simp [List.mem_filterMap, leftTag, Sum.exists, σ.surjective.exists]
  exact ⟨σ.symm (Sum.inl i), by simp⟩

private theorem right_sorted {d e : ℕ} (σ : Fin (d + e) ≃ (Fin d ⊕ Fin e))
    (hs : StrictMono (fun i => σ.symm (Sum.inr i))) :
    (List.ofFn σ).filterMap rightTag = List.ofFn (fun i : Fin e => i) := by
  have hp : (List.ofFn σ).Pairwise (fun a b => σ.symm a < σ.symm b) := by
    rw [List.pairwise_ofFn]
    simpa
  have hsort := hp.filterMap (S := (· < ·)) rightTag (fun a b hab x hx y hy => by
    cases a <;> cases b <;> simp_all [rightTag, hs.lt_iff_lt])
  have hid : (List.ofFn (fun i : Fin e => i)).Pairwise (· < ·) := by
    rw [List.pairwise_ofFn]
    exact fun _ _ h => h
  apply List.SortedLT.eq_of_mem_iff hsort.sortedLT hid.sortedLT
  intro i
  simp [List.mem_filterMap, rightTag, Sum.exists, σ.surjective.exists]
  exact ⟨σ.symm (Sum.inr i), by simp⟩

private theorem left_prod {α β G : Type} [Monoid G] (l : List (α ⊕ β)) (a : α → G) :
    (l.map (Sum.elim a (fun _ => 1))).prod = ((l.filterMap leftTag).map a).prod := by
  induction l with
  | nil => rfl
  | cons t l ih => cases t <;> simp [List.filterMap_cons, leftTag, ih]

private theorem right_prod {α β G : Type} [Monoid G] (l : List (α ⊕ β)) (b : β → G) :
    (l.map (Sum.elim (fun _ => 1) b)).prod = ((l.filterMap rightTag).map b).prod := by
  induction l with
  | nil => rfl
  | cons t l ih => cases t <;> simp [List.filterMap_cons, rightTag, ih]


private theorem layer_mem_support {k d : ℕ} (A : Model.{0,0} k d) (i : ℕ) (x : A.group.Algebra) :
    x ∈ A.space.lieLayer i ↔
      ∀ j : Fin d, ¬ i ≤ filtrationRank A j → A.basis.basis.repr x j = 0 := by
  classical
  obtain ⟨q, hq, h⟩ := A.basis.adapted_tail i
  have H (j : Fin d) : q ≤ j.val ↔ A.basis.basis j ∈ A.space.lieLayer i := by
    rw [h]
    change q ≤ j.val ↔ A.basis.basis j ∈ basisTail (fun l => A.basis.basis l) q
    rw [mem_tail_iff_coords A.basis.basis]
    constructor
    · intro hj l hl
      have hne : j ≠ l := fun he => by subst l; omega
      simp [hne]
    · intro hj
      by_contra hn
      have hh := hj j (by omega)
      simpa using hh
  have H' (j : Fin d) : i ≤ filtrationRank A j ↔ A.basis.basis j ∈ A.space.lieLayer i := by
    by_cases hi : i ≤ k
    · exact rank_iff A j hi
    · have hr : filtrationRank A j ≤ k := Nat.findGreatest_le (P := fun n => A.basis.basis j ∈ A.space.lieLayer n) k
      have hn : ¬ i ≤ filtrationRank A j := by omega
      simp only [hn, false_iff]
      intro hj
      change A.group.exp (A.basis.basis j) ∈ A.space.layer i at hj
      rw [A.space.trivial i (by omega), Subgroup.mem_bot, ← exp_one_of_zero A.group] at hj
      exact A.basis.basis.ne_zero j ((Bch.diffeomorphism A.group).1.injective hj)
  rw [h]
  change x ∈ basisTail (fun l => A.basis.basis l) q ↔ _
  rw [mem_tail_iff_coords A.basis.basis]
  exact forall_congr' fun j => by rw [H', ← H, not_le]

private theorem product_basis {k d e : ℕ} (A : Model.{0,0} k d) (B : Model.{0,0} k e)
    (M : ℝ) (hM : 1 ≤ M) (hA : A.basis.structureConstantsHeightAtMost M)
    (hB : B.basis.structureConstantsHeightAtMost M) :
    ∃ V : AdaptedIntegralBasis (productSpace A.space B.space) (d + e),
      V.structureConstantsHeightAtMost M ∧
      ∀ g : (productGroup A.group B.group).G,
        ‖A.basis.orderedChart g.1‖ ≤ ‖V.orderedChart g‖ ∧
        ‖B.basis.orderedChart g.2‖ ≤ ‖V.orderedChart g‖ := by
  classical
  let P := productGroup A.group B.group
  let a := A.basis.basis
  let b := B.basis.basis
  obtain ⟨σ, hσ, hleft, hright⟩ := merge_ranks A B
  let w := Sum.elim (filtrationRank A) (filtrationRank B) ∘ σ
  let V : Module.Basis (Fin (d + e)) ℝ P.Algebra := (a.prod b).reindex σ.symm
  have hrepr (x : P.Algebra) (j : Fin d ⊕ Fin e) :
      V.repr x (σ.symm j) = Sum.elim (fun i => a.repr x.1 i) (fun i => b.repr x.2 i) j := by
    have hh := (a.prod b).repr_reindex_apply (x : A.group.Algebra × B.group.Algebra) σ.symm (σ.symm j)
    change V.repr x (σ.symm j) = (a.prod b).repr x (σ (σ.symm j)) at hh
    rw [σ.apply_symm_apply] at hh
    exact hh.trans (by cases j <;> rfl)
  have hv (j : Fin d ⊕ Fin e) :
      V (σ.symm j) = Sum.elim (fun i => (a i, 0)) (fun i => (0, b i)) j := by
    have hh := (a.prod b).reindex_apply σ.symm (σ.symm j)
    change V (σ.symm j) = (a.prod b) (σ (σ.symm j)) at hh
    rw [σ.apply_symm_apply] at hh
    refine hh.trans ?_
    cases j <;> apply Prod.ext <;>
      simp [Module.Basis.prod_apply_inl_fst, Module.Basis.prod_apply_inl_snd,
        Module.Basis.prod_apply_inr_fst, Module.Basis.prod_apply_inr_snd]
  let E := orderedExponential (N := P) (fun i => V i)
  let EA := orderedExponential (fun i => a i)
  let EB := orderedExponential (fun i => b i)
  have hE (x : Fin (d + e) → ℝ) :
      E x = (EA (fun i => x (σ.symm (Sum.inl i))), EB (fun i => x (σ.symm (Sum.inr i)))) := by
    have hsplit (j : Fin d ⊕ Fin e) :
        P.exp (x (σ.symm j) • V (σ.symm j)) =
          Sum.elim (fun i => (A.group.exp (x (σ.symm (Sum.inl i)) • a i), 1))
            (fun i => (1, B.group.exp (x (σ.symm (Sum.inr i)) • b i))) j := by
      change (productGroup A.group B.group).exp _ = _
      rw [product_exp, hv]
      cases j with
      | inl i =>
        change (A.group.exp (x (σ.symm (.inl i)) • a i), B.group.exp (x (σ.symm (.inl i)) • 0)) = _
        simp [exp_one_of_zero]
      | inr i =>
        change (A.group.exp (x (σ.symm (.inr i)) • 0), B.group.exp (x (σ.symm (.inr i)) • b i)) = _
        simp [exp_one_of_zero]
    let f (j : Fin d ⊕ Fin e) := P.exp (x (σ.symm j) • V (σ.symm j))
    have hh : E x = ((List.ofFn σ).map f).prod := by
      unfold E orderedExponential
      rw [List.map_ofFn]
      congr 1
      apply congrArg List.ofFn
      funext i
      simp [f, Function.comp_def]
    apply Prod.ext
    · change (MonoidHom.fst A.group.G B.group.G) (E x) = _
      rw [hh, ← List.prod_map_hom]
      have hf : (fun j => (MonoidHom.fst A.group.G B.group.G) (f j)) =
          Sum.elim (fun i => A.group.exp (x (σ.symm (Sum.inl i)) • a i)) (fun _ => 1) := by
        funext j
        change (P.exp (x (σ.symm j) • V (σ.symm j))).1 = _
        rw [hsplit]
        cases j <;> rfl
      change ((List.ofFn σ).map (fun j => (MonoidHom.fst A.group.G B.group.G) (f j))).prod = _
      rw [hf, left_prod, left_sorted σ hleft, List.map_ofFn]
      rfl
    · change (MonoidHom.snd A.group.G B.group.G) (E x) = _
      rw [hh, ← List.prod_map_hom]
      have hf : (fun j => (MonoidHom.snd A.group.G B.group.G) (f j)) =
          Sum.elim (fun _ => 1) (fun i => B.group.exp (x (σ.symm (Sum.inr i)) • b i)) := by
        funext j
        change (P.exp (x (σ.symm j) • V (σ.symm j))).2 = _
        rw [hsplit]
        cases j <;> rfl
      change ((List.ofFn σ).map (fun j => (MonoidHom.snd A.group.G B.group.G) (f j))).prod = _
      rw [hf, right_prod, right_sorted σ hright, List.map_ofFn]
      rfl
  have hBij : Function.Bijective E := by
    constructor
    · intro x y h
      rw [hE, hE, Prod.mk.injEq] at h
      have h₁ := A.basis.bijective.injective h.1
      have h₂ := B.basis.bijective.injective h.2
      funext j
      obtain ⟨i, rfl⟩ := σ.symm.surjective j
      cases i
      · exact congrFun h₁ _
      · exact congrFun h₂ _
    · rintro ⟨g,h⟩
      obtain ⟨x, hx⟩ := A.basis.bijective.surjective g
      obtain ⟨y, hy⟩ := B.basis.bijective.surjective h
      refine ⟨Sum.elim x y ∘ σ, ?_⟩
      rw [hE]
      simp [Function.comp_def, show EA x = g from hx, show EB y = h from hy]
  have hInt : Set.range (fun z : Fin (d + e) → ℤ => E (fun j => (z j : ℝ))) =
      ((productSpace A.space B.space).lattice : Set P.G) := by
    ext g
    constructor
    · rintro ⟨z, rfl⟩
      change E (fun j => (z j : ℝ)) ∈ _
      rw [hE]
      have h₁ : EA (fun i => (z (σ.symm (.inl i)) : ℝ)) ∈ A.space.lattice :=
        SetLike.mem_coe.mp (A.basis.integral ▸ ⟨fun i => z (σ.symm (.inl i)), rfl⟩)
      have h₂ : EB (fun i => (z (σ.symm (.inr i)) : ℝ)) ∈ B.space.lattice :=
        SetLike.mem_coe.mp (B.basis.integral ▸ ⟨fun i => z (σ.symm (.inr i)), rfl⟩)
      exact ⟨h₁, h₂⟩
    · intro hg
      change g.1 ∈ A.space.lattice ∧ g.2 ∈ B.space.lattice at hg
      obtain ⟨x, hx⟩ : g.1 ∈ Set.range (fun z : Fin d → ℤ => EA (fun j => (z j : ℝ))) := by
        rw [A.basis.integral]; exact hg.1
      obtain ⟨y, hy⟩ : g.2 ∈ Set.range (fun z : Fin e → ℤ => EB (fun j => (z j : ℝ))) := by
        rw [B.basis.integral]; exact hg.2
      refine ⟨Sum.elim x y ∘ σ, ?_⟩
      change E (fun j => ((Sum.elim x y (σ j) : ℤ) : ℝ)) = g
      rw [hE]
      exact Prod.ext (by simpa using hx) (by simpa using hy)
  have htail (n : ℕ) : ∃ l ≤ d, ∃ r ≤ e, ∀ x : P.Algebra,
      x ∈ basisTail (fun j => V j) n ↔
        x.1 ∈ basisTail (fun j => a j) l ∧ x.2 ∈ basisTail (fun j => b j) r := by
    obtain ⟨l, hl, hleft'⟩ := upper_set_tail (fun i => n ≤ (σ.symm (Sum.inl i)).val)
      (fun i j h hij => hij.trans (hleft.monotone h))
    obtain ⟨r, hr, hright'⟩ := upper_set_tail (fun i => n ≤ (σ.symm (Sum.inr i)).val)
      (fun i j h hij => hij.trans (hright.monotone h))
    refine ⟨l, hl, r, hr, fun x => ?_⟩
    erw [mem_tail_iff_coords V n x, mem_tail_iff_coords a l x.1, mem_tail_iff_coords b r x.2]
    constructor
    · intro h
      exact ⟨fun i hi => by
        have hh := h (σ.symm (Sum.inl i)) (by simpa only [← not_le, hleft'] using hi)
        simpa only [hrepr, Sum.elim_inl] using hh,
        fun i hi => by
          have hh := h (σ.symm (Sum.inr i)) (by simpa only [← not_le, hright'] using hi)
          simpa only [hrepr, Sum.elim_inr] using hh⟩
    · rintro ⟨ha,hb⟩ i hi
      obtain ⟨j,rfl⟩ := σ.symm.surjective i
      rw [hrepr]
      cases j with
      | inl j => exact ha j (by simpa only [← not_le, hleft'] using hi)
      | inr j => exact hb j (by simpa only [← not_le, hright'] using hi)
  let W : AdaptedIntegralBasis (productSpace A.space B.space) (d + e) :=
    { basis := V
      bijective := hBij
      integral := hInt
      ideal_tail := fun n x z hz => by
        obtain ⟨l,_,r,_,h⟩ := htail n
        obtain ⟨h₁,h₂⟩ := (h z).mp hz
        apply (h _).mpr
        rw [product_bracket]
        exact ⟨A.basis.ideal_tail l _ _ h₁, B.basis.ideal_tail r _ _ h₂⟩
      adapted_tail := fun i => by
        obtain ⟨n,hn,h⟩ := upper_set_tail (fun j => i ≤ w j)
          (fun a b hab ha => ha.trans (hσ hab))
        refine ⟨n, hn, ?_⟩
        ext x
        change (productGroup A.group B.group).exp x ∈ (A.space.layer i).prod (B.space.layer i) ↔ _
        rw [product_exp]
        change (x.1 ∈ A.space.lieLayer i ∧ x.2 ∈ B.space.lieLayer i) ↔ _
        erw [layer_mem_support A i x.1, layer_mem_support B i x.2]
        change _ ↔ x ∈ basisTail (fun j => V j) n
        rw [mem_tail_iff_coords V]
        constructor
        · rintro ⟨ha,hb⟩ j hj
          have hn' : ¬ i ≤ w j := fun h' => hj.not_ge ((h j).mp h')
          obtain ⟨l,rfl⟩ := σ.symm.surjective j
          rw [hrepr]
          have h' : ¬ i ≤ Sum.elim (filtrationRank A) (filtrationRank B) l := by
            simpa [w, Function.comp_def] using hn'
          cases l with
          | inl l => exact ha l h'
          | inr l => exact hb l h'
        · intro hz
          constructor
          · intro j hj
            simpa only [hrepr, Sum.elim_inl] using hz (σ.symm (Sum.inl j)) (by
              rw [← not_le, ← h]; simpa [w, Function.comp_def] using hj)
          · intro j hj
            simpa only [hrepr, Sum.elim_inr] using hz (σ.symm (Sum.inr j)) (by
              rw [← not_le, ← h]; simpa [w, Function.comp_def] using hj) }
  refine ⟨W, ?_, fun g => ?_⟩
  · have h0 : RationalEntryHeightAtMost 0 M := ⟨0, by simp, by simpa [rationalHeight] using hM⟩
    intro i j l
    obtain ⟨i, rfl⟩ := σ.symm.surjective i
    obtain ⟨j, rfl⟩ := σ.symm.surjective j
    obtain ⟨l, rfl⟩ := σ.symm.surjective l
    change RationalEntryHeightAtMost (V.repr ⁅V (σ.symm i), V (σ.symm j)⁆ (σ.symm l)) M
    rw [hrepr, product_bracket, hv, hv]
    have hA1 (v : A.group.Algebra) : LieAlgebra.ad ℝ A.group.Algebra v 0 = 0 := by simp only [map_zero]
    have hB1 (v : B.group.Algebra) : LieAlgebra.ad ℝ B.group.Algebra v 0 = 0 := by simp only [map_zero]
    cases i <;> cases j <;> cases l <;>
      simp only [Sum.elim_inl, Sum.elim_inr, hA1, hB1, map_zero, LinearMap.zero_apply, Finsupp.zero_apply] <;>
      first | exact h0 | exact hA _ _ _ | exact hB _ _ _
  · have hg : E (W.orderedChart g) = g := W.orderedChart.symm_apply_apply g
    rw [hE] at hg
    have hg₁ := A.basis.bijective.injective ((congrArg Prod.fst hg).trans
      (A.basis.orderedChart.symm_apply_apply g.1).symm)
    have hg₂ := B.basis.bijective.injective ((congrArg Prod.snd hg).trans
      (B.basis.orderedChart.symm_apply_apply g.2).symm)
    rw [← hg₁, ← hg₂]
    exact ⟨(pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      (fun i => norm_le_pi_norm (W.orderedChart g) (σ.symm (Sum.inl i))),
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      (fun i => norm_le_pi_norm (W.orderedChart g) (σ.symm (Sum.inr i)))⟩


private def quotientOfHom {G H : Type} [Group G] [Group H]
    {Γ : Subgroup G} {Λ : Subgroup H} (f : G →* H) (hf : ∀ x ∈ Γ, f x ∈ Λ) :
    G ⧸ Γ → H ⧸ Λ :=
  Quotient.lift (fun x => QuotientGroup.mk (f x)) (by
    intro x y h
    apply QuotientGroup.eq.mpr
    rw [← map_inv, ← map_mul]
    exact hf _ (QuotientGroup.leftRel_apply.mp h))

open private chainDistance_le_of_step quotientDistance_le_of_lift quotientDistance_nonneg
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ChainMetric

private theorem projection_distance
    {G H : NilpotentLieGroup.{0,0}} {k l d e : ℕ} {A : FilteredNilmanifold G k}
    {B : FilteredNilmanifold H l} (V : AdaptedIntegralBasis A d)
    (W : AdaptedIntegralBasis B e) (f : G.G →* H.G) (hf : ∀ x ∈ A.lattice, f x ∈ B.lattice)
    (h : ∀ x, ‖W.orderedChart (f x)‖ ≤ ‖V.orderedChart x‖) (x y : A.Quotient) :
    W.quotientDistance (quotientOfHom f hf x) (quotientOfHom f hf y) ≤
      V.quotientDistance x y := by
  have hchain := chainDistance_le_of_step V W f 1 zero_le_one (fun g g' => by
    simp only [one_mul]
    refine (chainDistance_le_stepCost W _ _).trans ?_
    unfold AdaptedIntegralBasis.stepCost
    rw [← map_inv, ← map_inv, ← map_mul, ← map_mul]
    exact min_le_min (h _) (h _))
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨v, rfl⟩ := QuotientGroup.mk_surjective y
  exact (quotientDistance_le_of_lift V W f 1 zero_le_one
    (fun g a => by rw [map_mul, QuotientGroup.mk_mul_of_mem _ (hf a a.property)])
    hchain u v).trans_eq (one_mul _)

private def lipConstants {G : NilpotentLieGroup.{0,0}} {k d : ℕ} {A : FilteredNilmanifold G k}
    (V : AdaptedIntegralBasis A d) (F : A.Quotient → ℂ) : Set ℝ :=
  {c | 0 ≤ c ∧ ∀ x y, ‖F x - F y‖ ≤ c * V.quotientDistance x y}

private theorem leastLip {G : NilpotentLieGroup.{0,0}} {k d : ℕ} {A : FilteredNilmanifold G k}
    (V : AdaptedIntegralBasis A d) (F : A.Quotient → ℂ) (h : V.LipschitzObservable F) :
    sInf (lipConstants V F) ∈ lipConstants V F := by
  have he : (lipConstants V F).Nonempty := h
  refine ⟨le_csInf he (fun _ hz => hz.1), fun x y => ?_⟩
  rcases (quotientDistance_nonneg V x y).eq_or_lt with hd | hd
  · obtain ⟨c, hc⟩ := he
    simpa [← hd] using hc.2 x y
  · apply (div_le_iff₀ hd).mp
    exact le_csInf he (fun z hz => (div_le_iff₀ hd).mpr (hz.2 x y))

private theorem observable_product
    {G H P : NilpotentLieGroup.{0,0}} {j k l d e m : ℕ}
    {A : FilteredNilmanifold G j} {B : FilteredNilmanifold H k} {X : FilteredNilmanifold P l}
    (V : AdaptedIntegralBasis A d) (W : AdaptedIntegralBasis B e)
    (U : AdaptedIntegralBasis X m) (p : X.Quotient → A.Quotient) (q : X.Quotient → B.Quotient)
    (hp : ∀ x y, V.quotientDistance (p x) (p y) ≤ U.quotientDistance x y)
    (hq : ∀ x y, W.quotientDistance (q x) (q y) ≤ U.quotientDistance x y)
    (F : A.Quotient → ℂ) (J : B.Quotient → ℂ)
    (hF : V.LipschitzObservable F) (hJ : W.LipschitzObservable J)
    (hF₁ : ∀ x, ‖F x‖ ≤ 1) (hJ₁ : ∀ x, ‖J x‖ ≤ 1) :
    let H := fun x => F (p x) * J (q x)
    U.LipschitzObservable H ∧ (∀ x, ‖H x‖ ≤ 1) ∧
      U.lipschitzNorm H ≤ V.lipschitzNorm F + W.lipschitzNorm J := by
  intro H
  let c := sInf (lipConstants V F)
  let e := sInf (lipConstants W J)
  have hc := leastLip V F hF
  have he := leastLip W J hJ
  have hce : c + e ∈ lipConstants U H := by
    refine ⟨add_nonneg hc.1 he.1, fun x y => ?_⟩
    have ha : H x - H y = (F (p x) - F (p y)) * J (q x) +
        F (p y) * (J (q x) - J (q y)) := by dsimp [H]; ring
    rw [ha]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul]
    rw [add_mul]
    apply add_le_add
    · exact (mul_le_of_le_one_right (norm_nonneg _) (hJ₁ _)).trans
        ((hc.2 _ _).trans (mul_le_mul_of_nonneg_left (hp x y) hc.1))
    · exact (mul_le_of_le_one_left (norm_nonneg _) (hF₁ _)).trans
        ((he.2 _ _).trans (mul_le_mul_of_nonneg_left (hq x y) he.1))
  have hunit (x : X.Quotient) : ‖H x‖ ≤ 1 := by
    rw [show H x = F (p x) * J (q x) from rfl, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hJ₁ _)).trans (hF₁ _)
  refine ⟨⟨c + e, hce⟩, hunit, ?_⟩
  have hLip : sInf (lipConstants U H) ≤ c + e :=
    csInf_le ⟨0, fun _ hz => hz.1⟩ hce
  have hsup : (⨆ x, ‖H x‖) ≤ ⨆ x, ‖F x‖ := by
    apply ciSup_le
    intro x
    refine (show ‖H x‖ ≤ ‖F (p x)‖ by
      rw [show H x = F (p x) * J (q x) from rfl, norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hJ₁ _)).trans ?_
    exact le_ciSup ⟨1, Set.forall_mem_range.mpr hF₁⟩ (p x)
  have hJ0 : 0 ≤ ⨆ x, ‖J x‖ :=
    (norm_nonneg (J (QuotientGroup.mk 1))).trans
      (le_ciSup ⟨1, Set.forall_mem_range.mpr hJ₁⟩ (QuotientGroup.mk 1))
  change (⨆ x, ‖H x‖) + sInf (lipConstants U H) ≤
    ((⨆ x, ‖F x‖) + c) + ((⨆ x, ‖J x‖) + e)
  linarith

private abbrev constantGroup : NilpotentLieGroup.{0,0} where
  Model := PUnit
  G := PUnit
  lieGroup := { contMDiff_mul := contMDiff_of_subsingleton, contMDiff_inv := contMDiff_of_subsingleton }

private def constantSpace (k : ℕ) : FilteredNilmanifold constantGroup k where
  lattice := ⊤
  isLattice := ⟨inferInstance, inferInstance⟩
  layer := fun _ => ⊤
  layer_zero := rfl
  layer_one := rfl
  decreasing := fun _ _ _ => le_rfl
  trivial := fun _ _ => Subsingleton.elim _ _
  commutator_le := fun _ _ => le_top
  closed := fun _ => isClosed_univ
  connected := fun _ => isConnected_univ
  rational := fun _ => ⟨inferInstance, inferInstance⟩

private theorem constant_one_test (k : ℕ) (M L : ℝ) (hL : 1 ≤ L) :
    ControlledSpec.HasTestBounds.{0,0} k 0 M L (fun _ => 1) := by
  letI : Subsingleton constantGroup.Algebra := ⟨fun x y =>
    @Subsingleton.elim PUnit inferInstance x y⟩
  let A := constantSpace k
  let V : AdaptedIntegralBasis A 0 :=
    { basis := Module.Basis.empty _
      ideal_tail := fun _ x z _ => by
        have hz : (⁅x,z⁆ : constantGroup.Algebra) = 0 := Subsingleton.elim _ _
        rw [hz]
        exact Submodule.zero_mem _
      adapted_tail := fun _ => ⟨0, le_rfl, (show A.lieLayer _ = Set.univ by
          apply Set.eq_univ_of_forall
          intro x
          change constantGroup.exp x ∈ (⊤ : Subgroup constantGroup.G)
          exact Subgroup.mem_top _)
        |>.trans (Set.eq_univ_of_forall (fun x => by
          rw [Subsingleton.eq_zero x]
          exact Submodule.zero_mem _)).symm⟩
      bijective := ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩
      integral := Set.eq_univ_of_forall (fun _ => ⟨0, Subsingleton.elim _ _⟩) }
  let F : A.Quotient → ℂ := fun _ => 1
  have hLip : V.LipschitzObservable F := ⟨0, le_rfl, by simp [F]⟩
  have h0 : 0 ∈ lipConstants V F := ⟨le_rfl, by simp [F]⟩
  have hNorm : V.lipschitzNorm F ≤ L := by
    change (⨆ x, ‖F x‖) + sInf (lipConstants V F) ≤ L
    have hsup : (⨆ x, ‖F x‖) ≤ 1 := ciSup_le (by simp [F])
    have hinf : sInf (lipConstants V F) ≤ 0 := csInf_le ⟨0, fun _ hz => hz.1⟩ h0
    linarith
  exact ⟨constantGroup, k, le_rfl, A, 0, V, F, by simp, isEmptyElim, hNorm,
    hLip, by simp [F], ⟨fun _ => 0, fun i => by
      change constantGroup.exp 0 ∈ (⊤ : Subgroup constantGroup.G)
      exact Subgroup.mem_top _⟩, rfl⟩

private theorem binary_test (k : ℕ) (D E M L T : ℝ) (a b : IntegerSequence)
    (hM : 1 ≤ M)
    (ha : ControlledSpec.HasTestBounds.{0,0} k D M L a)
    (hb : ControlledSpec.HasTestBounds.{0,0} k E M T b) :
    ControlledSpec.HasTestBounds.{0,0} k (D + E) M (L + T) (fun n => a n * b n) := by
  obtain ⟨G, j, hj, U, d, V, F, hd, hV, hL, hF, hunitF, p, rfl⟩ := ha
  obtain ⟨H, l, hl, Y, e, W, J, he, hW, hT, hJ, hunitJ, q, rfl⟩ := hb
  let A : Model k d := ⟨G, extendDegree U hj, extendBasis V hj⟩
  let B : Model k e := ⟨H, extendDegree Y hl, extendBasis W hl⟩
  obtain ⟨R, hR, hcoord⟩ := product_basis A B M hM hV hW
  let fst := MonoidHom.fst G.G H.G
  let snd := MonoidHom.snd G.G H.G
  let hfst (x : (productGroup G H).G) (hx : x ∈ (productSpace A.space B.space).lattice) :
      fst x ∈ A.space.lattice := hx.1
  let hsnd (x : (productGroup G H).G) (hx : x ∈ (productSpace A.space B.space).lattice) :
      snd x ∈ B.space.lattice := hx.2
  let f := quotientOfHom fst hfst
  let g := quotientOfHom snd hsnd
  obtain ⟨hobs, hunit, hnorm⟩ := observable_product A.basis B.basis R f g
    (projection_distance R A.basis fst hfst (fun x => (hcoord x).1))
    (projection_distance R B.basis snd hsnd (fun x => (hcoord x).2))
    F J ((extendDegree_lip V hj F).1.mpr hF) ((extendDegree_lip W hl J).1.mpr hJ) hunitF hunitJ
  let p' := extendTrajectory p hj
  let q' := extendTrajectory q hl
  let v : (productSpace A.space B.space).AdaptedPolynomial :=
    ⟨fun i => (p'.coefficient i, q'.coefficient i), fun i => by
      change (productGroup G H).exp (p'.coefficient i, q'.coefficient i) ∈ (A.space.layer i).prod (B.space.layer i)
      erw [product_exp G H (p'.coefficient i, q'.coefficient i)]
      exact ⟨p'.mem_layer i, q'.mem_layer i⟩⟩
  refine ⟨productGroup G H, k, le_rfl, productSpace A.space B.space, d + e, R,
    fun x => F (f x) * J (g x), by push_cast; exact add_le_add hd he, hR,
    hnorm.trans (add_le_add ((extendDegree_lip V hj F).2.trans_le hL)
      ((extendDegree_lip W hl J).2.trans_le hT)), hobs, hunit, v, ?_⟩
  funext n
  have hv : FilteredLieGroup.AdaptedPolynomial.eval v (n : ℝ) =
      (FilteredLieGroup.AdaptedPolynomial.eval p (n : ℝ),
        FilteredLieGroup.AdaptedPolynomial.eval q (n : ℝ)) := by
    unfold FilteredLieGroup.AdaptedPolynomial.eval
    rw [product_exp]
    let X (i : Fin (k + 1)) : G.Algebra × H.Algebra :=
      (n : ℝ) ^ i.val • (p'.coefficient i, q'.coefficient i)
    change (G.exp (∑ i, X i).1, H.exp (∑ i, X i).2) = _
    rw [Prod.fst_sum, Prod.snd_sum]
    exact Prod.ext (extendTrajectory_eval p hj _) (extendTrajectory_eval q hl _)
  change F (f (QuotientGroup.mk (FilteredLieGroup.AdaptedPolynomial.eval v (n : ℝ)))) *
      J (g (QuotientGroup.mk (FilteredLieGroup.AdaptedPolynomial.eval v (n : ℝ)))) = _
  rw [hv]
  rfl

theorem test_product : productStatement := by
  intro k m D M L a hD hM hL ha
  induction m with
  | zero => simpa using constant_one_test k M L hL
  | succ m ih =>
    cases m with
    | zero =>
      simpa using ha 0
    | succ m =>
      have hrest := ih (fun i => a i.succ) (fun i => ha i.succ)
      have hb := binary_test k D ((m + 1 : ℕ) * D) M L ((max 1 (m + 1) : ℕ) * L)
        (a 0) (fun n => ∏ i : Fin (m + 1), a i.succ n) hM (ha 0) hrest
      simpa only [Fin.prod_univ_succ, max_eq_right (show 1 ≤ m + 1 by omega),
        max_eq_right (show 1 ≤ m + 1 + 1 by omega), Nat.cast_add, Nat.cast_one,
        add_mul, one_mul, add_comm D, add_comm L] using hb

theorem controlled_product : controlledProductStatement.{w} := by
  intro ι l t k m a ht ha
  obtain ⟨C, f, hC, hf⟩ := ha
  let B := (max 1 m : ℕ)
  refine ⟨C + 1, by linarith, ?_⟩
  filter_upwards [hf, ht.eventually_ge_atTop (max 1 (B : ℝ))] with i hi hti
  have ht1 : 1 ≤ t i := (le_max_left _ _).trans hti
  have htB : (B : ℝ) ≤ t i := (le_max_right _ _).trans hti
  have he : 1 ≤ Real.exp (t i ^ C) := Real.one_le_exp (by positivity)
  obtain ⟨G, j, hj, X, d, V, F, hd, hM, hL, hF⟩ := test_product k m (t i ^ C)
    (Real.exp (t i ^ C)) (Real.exp (t i ^ C)) (fun j => f j i) (by positivity) he he hi.1
  have hd' : (d : ℝ) ≤ t i ^ (C + 1) := by
    rw [Real.rpow_add (by positivity), Real.rpow_one, mul_comm]
    exact hd.trans (mul_le_mul_of_nonneg_right
      ((show (m : ℝ) ≤ B by exact_mod_cast le_max_right 1 m).trans htB) (by positivity))
  have hM' : Real.exp (t i ^ C) ≤ Real.exp (t i ^ (C + 1)) :=
    Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le ht1 (by linarith))
  have hL' : (B : ℝ) * Real.exp (t i ^ C) ≤ Real.exp (t i ^ (C + 1)) := by
    have hbt : Real.log (B : ℝ) ≤ t i - 1 := by
      have hB0 : (0 : ℝ) < B := by dsimp [B]; positivity
      linarith [Real.log_le_sub_one_of_pos hB0]
    have htc : 1 ≤ t i ^ C := Real.one_le_rpow ht1 hC.le
    rw [← Real.exp_log (show (0 : ℝ) < B by dsimp [B]; positivity), ← Real.exp_add,
      Real.rpow_add (by positivity), Real.rpow_one]
    exact Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr htc) (sub_nonneg.mpr ht1)])
  have hfun : a i = fun n => ∏ j, f j i n := funext hi.2
  rw [hfun]
  exact ⟨G, j, hj, X, d, V, F, hd', (fun x y z => by
    obtain ⟨q, hq, hh⟩ := hM x y z
    exact ⟨q, hq, hh.trans hM'⟩), hL.trans hL', hF⟩


end

end LocalUniformity.Net
