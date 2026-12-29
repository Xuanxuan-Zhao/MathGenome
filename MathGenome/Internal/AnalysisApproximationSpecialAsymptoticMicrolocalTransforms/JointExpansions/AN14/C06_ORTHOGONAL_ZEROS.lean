import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.C06_ORTHOGONAL_ZEROS
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.MonicRecursion
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Linarith
open MeasureTheory Polynomial NumAnalysis206.Quadrature

namespace JointExpansions.AN14

private lemma gap_sign {k : ℕ} (x : Fin k → ℝ) (i : ℕ) (t : ℝ)
    (hl : ∀ j, j.val < i → x j < t) (hr : ∀ j, i ≤ j.val → t < x j) :
    0 < (-1 : ℝ)^(k-i) * eval t (∏ j, (X - C (x j))) := by
  have count : (Finset.univ.filter (fun j : Fin k => i ≤ j.val)).card = k-i := by
    by_cases h : i < k
    · rw [show Finset.univ.filter (fun j : Fin k => i ≤ j.val) =
          Finset.Ici (⟨i,h⟩ : Fin k) by ext j; simp [Fin.le_def]]
      exact Fin.card_Ici _
    · rw [Finset.filter_eq_empty_iff.mpr (by intro j _; omega), Finset.card_empty]
      omega
  rw [← count, ← Finset.prod_const, Finset.prod_filter, eval_prod, ← Finset.prod_mul_distrib]
  apply Finset.prod_pos
  intro j _
  simp only [eval_sub, eval_X, eval_C]
  split
  · rename_i h
    simpa using sub_pos.mpr (hr j h)
  · rename_i h
    simpa using sub_pos.mpr (hl j (by omega))

private lemma fill_gaps {k : ℕ} (x : Fin k → ℝ) (hx : StrictMono x)
    (q : ℝ[X]) (z : Fin (k+1) → ℝ) (fac : q = ∏ j, (X - C (z j)))
    (sg : ∀ j : Fin k, 0 < (-1 : ℝ)^(k-j.val) * q.eval (x j)) :
    ∃ y : Fin (k+1) → ℝ, StrictMono y ∧ (∀ i, q.IsRoot (y i)) ∧
      (∀ j : Fin k, y j.castSucc < x j ∧ x j < y j.succ) := by
  obtain ⟨L,hL⟩ := ((Set.finite_range x).union (Set.finite_range z)).bddBelow
  obtain ⟨R,hR⟩ := ((Set.finite_range x).union (Set.finite_range z)).bddAbove
  have gaps (i : Fin (k+1)) :
      ∃ t, q.IsRoot t ∧ (∀ j : Fin k, j.val < i.val → x j < t) ∧
        (∀ j : Fin k, i.val ≤ j.val → t < x j) := by
    have left : ∃ a, 0 < (-1 : ℝ)^(k-i.val+1) * q.eval a ∧
        (∀ j : Fin k, j.val < i.val → x j ≤ a) ∧
        (∀ j : Fin k, i.val ≤ j.val → a < x j) ∧ a ≤ R := by
      by_cases hi : i.val = 0
      · refine ⟨L-1, ?_, by intro j h; omega, ?_, ?_⟩
        · rw [fac, hi, Nat.sub_zero]
          exact gap_sign z 0 _ (by intro j h; omega) (fun j _ =>
            lt_of_lt_of_le (sub_one_lt _) (hL (Or.inr ⟨j,rfl⟩)))
        · exact fun j _ => lt_of_lt_of_le (sub_one_lt _) (hL (Or.inl ⟨j,rfl⟩))
        · exact (sub_one_lt L).le.trans ((hL (Or.inr ⟨0,rfl⟩)).trans (hR (Or.inr ⟨0,rfl⟩)))
      · let m : Fin k := ⟨i.val-1,by omega⟩
        refine ⟨x m, ?_, ?_, ?_, hR (Or.inl ⟨m,rfl⟩)⟩
        · rw [show k-i.val+1 = k-m.val by dsimp [m]; omega]
          exact sg m
        · exact fun j h => hx.monotone (by simp only [Fin.le_def, m]; omega)
        · exact fun j h => hx (by simp only [Fin.lt_def, m]; omega)
    obtain ⟨a,ha,al,ar,aR⟩ := left
    have right : ∃ b, 0 < (-1 : ℝ)^(k-i.val) * q.eval b ∧
        (∀ j : Fin k, i.val ≤ j.val → b ≤ x j) ∧ a < b := by
      by_cases hi : i.val < k
      · let m : Fin k := ⟨i.val,hi⟩
        exact ⟨x m, sg m, fun j h => hx.monotone (show m ≤ j from h), ar m le_rfl⟩
      · refine ⟨R+1, ?_, by intro j h; omega, aR.trans_lt (lt_add_one R)⟩
        rw [fac, show k-i.val = k+1-(k+1) by omega]
        exact gap_sign z (k+1) _ (fun j _ =>
          (hR (Or.inr ⟨j,rfl⟩)).trans_lt (lt_add_one R)) (by intro j h; omega)
    obtain ⟨b,hb,br,ab⟩ := right
    rw [pow_succ, mul_neg_one, neg_mul, neg_pos] at ha
    obtain ⟨t,ht,he⟩ := intermediate_value_Ioo ab.le
      (continuous_const.mul q.continuous).continuousOn (show _ ∈ Set.Ioo _ _ from ⟨ha,hb⟩)
    exact ⟨t, (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ (by simp)),
      fun j h => (al j h).trans_lt ht.1, fun j h => ht.2.trans_le (br j h)⟩
  choose y hy yl yr using gaps
  refine ⟨y, ?_, hy, fun j => ⟨yr _ j le_rfl, yl _ j (by simp)⟩⟩
  intro i j h
  let m : Fin k := ⟨i.val,by omega⟩
  exact (yr i m le_rfl).trans (yl j m h)

private lemma node_roots {n : ℕ} (z : Fin n → ℝ) (t : ℝ) :
    IsRoot (∏ i, (X - C (z i))) t ↔ ∃ i, z i = t := by
  simp [IsRoot, eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero]
  exact exists_congr (fun i => eq_comm)

private lemma converse {μ : Measure ℝ} {n : ℕ} (hn : 1 ≤ n) (z w : Fin n → ℝ)
    (he : ∀ r : ℝ[X], r.natDegree ≤ 2*n-1 →
        (∫ t : ℝ, r.eval t ∂μ) = ∑ i, w i * r.eval (z i)) :
    IsMonicOrthogonal μ n (∏ i, (X - C (z i))) := by
  let d : ℝ[X] := ∏ i, (X - C (z i))
  have hd : d.natDegree = n := by
    unfold d
    rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
    simp
  refine ⟨monic_prod_X_sub_C _ _, hd, ?_⟩
  intro r hr
  have hr' : r.natDegree < n := by
    by_cases h : r = 0
    · simpa [h] using (show 0 < n from hn)
    exact (natDegree_lt_iff_degree_lt h).mpr hr
  have h := he (d*r) (natDegree_mul_le.trans (by omega))
  have hz (i : Fin n) : d.eval (z i) = 0 := (node_roots z _).mpr ⟨i,rfl⟩
  simp only [eval_mul, hz, zero_mul, mul_zero, Finset.sum_const_zero] at h
  exact h

theorem orthogonal_zeros : Specs.orthogonalZeros := by
  intro μ n hn hm hs
  obtain ⟨p, _, hp, recu⟩ := monic_recursion μ n hn hm hs
  have ordered (k : ℕ) (hk : k ≤ n+1) (x : Fin k → ℝ)
      (hx : StrictMono x) (hr : ∀ i, (p k).IsRoot (x i)) :
      Specs.orderedZeros μ k (p k) x := by
    obtain ⟨ho, hu, _, z, _, fac, roots, mult, loc⟩ := hp k hk
    choose f hf using fun i => (roots _).mp (hr i)
    have inj : Function.Injective f := by
      intro i j hij
      apply hx.injective
      rw [← hf i, ← hf j, hij]
    have sur := Finite.injective_iff_surjective.mp inj
    refine ⟨ho, hu, hx, ?_, ?_, ?_, ?_⟩
    · rw [fac, ← Equiv.prod_comp (Equiv.ofBijective f ⟨inj,sur⟩)
        (fun j => X - C (z j))]
      apply Finset.prod_congr rfl
      intro i _
      change X - C (z (f i)) = X - C (x i)
      rw [hf]
    · intro t
      refine ⟨fun ht => ?_, ?_⟩
      · obtain ⟨j,rfl⟩ := (roots _).mp ht
        obtain ⟨i,rfl⟩ := sur j
        exact ⟨i,(hf i).symm⟩
      · rintro ⟨i,rfl⟩
        exact hr i
    · intro i
      rw [← hf i]
      exact mult _
    · intro i
      rw [← hf i]
      exact loc _
  have pairs (k : ℕ) (hk : k ≤ n) :
      ∃ (x : Fin k → ℝ) (y : Fin (k+1) → ℝ),
        Specs.orderedZeros μ k (p k) x ∧ Specs.orderedZeros μ (k+1) (p (k+1)) y ∧
          ∀ i, y i.castSucc < x i ∧ x i < y i.succ := by
    induction k with
    | zero =>
      obtain ⟨_, _, _, z, _, _, roots, _⟩ := hp 1 (by omega)
      refine ⟨Fin.elim0, z, ordered _ (by omega) _ ?_ (fun i => Fin.elim0 i),
        ordered _ (by omega) _ ?_ (fun i => (roots _).mpr ⟨i,rfl⟩), fun i => Fin.elim0 i⟩
      · intro i
        exact Fin.elim0 i
      · intro i j h
        omega
    | succ k ih =>
      obtain ⟨u,x,ou,ox,inter⟩ := ih (by omega)
      obtain ⟨b,c,hc,_,step⟩ := recu (k+1) (by omega) hk
      obtain ⟨_, _, _, z, _, fac, _⟩ := hp (k+1+1) (by omega)
      have sx := ox.2.2.1
      have sg (i : Fin (k+1)) :
          0 < (-1 : ℝ)^(k+1-i.val) * (p (k+1+1)).eval (x i) := by
        have sign : 0 < (-1 : ℝ)^(k-i.val) * (p k).eval (x i) := by
          rw [ou.2.2.2.1]
          apply gap_sign
          · exact fun j hj => (inter j).2.trans_le (sx.monotone (by simp [Fin.le_def]; omega))
          · exact fun j hj => (sx.monotone (show i ≤ j.castSucc from hj)).trans_lt (inter j).1
        have zero : (p (k+1)).eval (x i) = 0 := (ox.2.2.2.2.1 _).mpr ⟨i,rfl⟩
        rw [step, eval_sub, eval_mul, zero, mul_zero, zero_sub, eval_mul, eval_C,
          Nat.add_sub_cancel, show k+1-i.val = k-i.val+1 by omega, pow_succ,
          mul_neg_one, neg_mul_neg, mul_left_comm]
        exact mul_pos hc sign
      obtain ⟨y,sy,ry,hy⟩ := fill_gaps x sx _ z fac sg
      exact ⟨x,y,ox,ordered _ (by omega) y sy ry,hy⟩
  obtain ⟨x,y,ox,oy,inter⟩ := pairs n le_rfl
  have : IsFiniteMeasure μ := by
    apply (integrable_const_iff_isFiniteMeasure (one_ne_zero : (1 : ℝ) ≠ 0)).mp
    simpa [FiniteMoment] using hm 0 (by omega)
  have hG := gram_posDef_of_le μ (show n ≤ n+1 by omega)
    ((gram_support μ (n+1) (hm _ (by omega))).mpr hs)
  have hr (i : Fin n) := (ox.2.2.2.2.1 (x i)).mpr ⟨i,rfl⟩
  have ht := hm (2*n) (by omega)
  refine ⟨p n,p (n+1),x,y,ox,oy,inter,?_,?_,?_⟩
  · exact fun i => (gaussian_weights μ n hn ht hG _ ox.1 x ox.2.2.1.injective hr i).2
  · exact gaussian_exactness μ n hn ht _ ox.1 x ox.2.2.1.injective hr
  · intro z w he
    have eq := ox.2.1 _ (converse hn z w he)
    exact ⟨eq, eq ▸ node_roots z⟩

end JointExpansions.AN14
