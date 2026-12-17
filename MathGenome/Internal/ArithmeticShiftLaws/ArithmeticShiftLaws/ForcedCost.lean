import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.PrimeParts
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.RankBound
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ForcedCost
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.LinearAlgebra.Matrix.Block

namespace ArithmeticShiftLaws

open scoped BigOperators
open Polynomial

noncomputable section

private theorem prod_monomials {A : Type*} [CommRing A] {ι : Type*}
    (S : Finset ι) (j : ι → ℕ) (c : ι → A) :
    (∏ p ∈ S, monomial (j p) (c p)) =
      monomial (∑ p ∈ S, j p) (∏ p ∈ S, c p) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hp ih =>
      simp [Finset.prod_insert hp, Finset.sum_insert hp, ih, monomial_mul_monomial]

private theorem forced_upper (F g : ℕ → ℂ) (S : Finset ℕ) (w : ℕ → ℕ → ℂ) (d : ℕ)
    (hF : ∃ n : ℕ, 0 < n ∧ F n ≠ 0) (hS : IsPrimeSet S)
    (hw : ∀ p ∈ S, w p 0 = 0)
    (hfactor : ∀ s v : ℕ, 0 < s → 0 < v → SupportedOnPrimes s S → Avoids v S →
      F (s * v) = g v * ∏ p ∈ S, w p (primeExponent p s))
    (hrep : ForcedCostSpec.HasRepresentationAwayOfDimension g S d) :
    0 < (S.card + 1) * d ∧ HasRepresentationOfDimension F ((S.card + 1) * d) := by
  classical
  obtain ⟨A, _, _, _, hd, V, L, h1, hmul, hobs⟩ := hrep
  have hnt : Nontrivial A := by
    obtain ⟨n, hn, hne⟩ := hF
    obtain ⟨hs, hv, hsS, hvS, _, he⟩ := primeParts_spec S n hS hn
    have hne' : L (V (primeFreePart S n)) ≠ 0 := by
      intro hz
      apply hne
      rw [← he, hfactor _ _ hs hv hsS hvS, hobs _ hv hvS, hz, zero_mul]
    exact ⟨⟨V (primeFreePart S n), 0, fun h => hne' (by rw [h, map_zero])⟩⟩
  let : Nontrivial A := hnt
  have hdpos : 0 < d := hd ▸ Module.finrank_pos
  let k := S.card
  let P : A[X] := X ^ (k + 1)
  have hP : P.Monic := monic_X_pow _
  let : Module.Free A (AdjoinRoot P) := hP.free_adjoinRoot
  let : Module.Finite A (AdjoinRoot P) := hP.finite_adjoinRoot
  let : FiniteDimensional ℂ (AdjoinRoot P) := Module.Finite.trans A _
  let E : ℕ → ℕ → ℕ := fun n p => primeExponent p n
  let j : ℕ → ℕ → ℕ := fun n p => if E n p = 0 then 0 else 1
  let c : ℕ → ℕ → A := fun n p =>
    if E n p = 0 then 1 else algebraMap ℂ A (w p (E n p))
  let W : ℕ → A[X] := fun n =>
    C (V (primeFreePart S n)) * ∏ p ∈ S, monomial (j n p) (c n p)
  let L' : AdjoinRoot P →ₗ[ℂ] ℂ :=
    L.comp (((lcoeff A k).comp (AdjoinRoot.modByMonicHom hP)).restrictScalars ℂ)
  refine ⟨Nat.mul_pos (Nat.succ_pos _) hdpos, AdjoinRoot P, inferInstance, inferInstance,
    inferInstance, ?_, (AdjoinRoot.mk P) ∘ W, L', ⟨?_, ?_⟩, ?_⟩
  · rw [← Module.finrank_mul_finrank ℂ A (AdjoinRoot P), hd,
      (AdjoinRoot.powerBasis' hP).finrank, AdjoinRoot.powerBasis'_dim,
      show P.natDegree = k + 1 from natDegree_X_pow _, mul_comm]
  · change AdjoinRoot.mk P (W 1) = 1
    have hf : primeFreePart S 1 = 1 :=
      (primeParts_unique S 1 1 1 hS (by decide) (by decide)
        (fun p hp h => (hp.not_dvd_one h).elim)
        (fun p hp => (hS p hp).not_dvd_one)).2.symm
    simp [W, hf, h1, j, c, E, CoreSpec.primeExponent]
  · intro m n hm hn hcop
    change AdjoinRoot.mk P (W (m * n)) = _
    have hW : W (m * n) = W m * W n := by
      obtain ⟨_, hfree⟩ := primeParts_mul S m n hS hm hn
      obtain ⟨_, hm', _, ham, _, hem⟩ := primeParts_spec S m hS hm
      obtain ⟨_, hn', _, han, _, hen⟩ := primeParts_spec S n hS hn
      have hc' : (primeFreePart S m).Coprime (primeFreePart S n) :=
        (hcop.of_dvd_left ⟨primePart S m, by rw [mul_comm, hem]⟩).of_dvd_right
          ⟨primePart S n, by rw [mul_comm, hen]⟩
      simp only [W, hfree, hmul _ _ hm' hn' ham han hc', map_mul, mul_mul_mul_comm]
      congr 1
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro p hp
      have hadd : E (m * n) p = E m p + E n p := by
        simp [E, CoreSpec.primeExponent, Nat.factorization_mul hm.ne' hn.ne']
      have hz : E m p = 0 ∨ E n p = 0 := by
        by_contra! h
        exact (Nat.Prime.not_coprime_iff_dvd.mpr
          ⟨p, hS p hp, Nat.dvd_of_factorization_pos h.1, Nat.dvd_of_factorization_pos h.2⟩) hcop
      rcases hz with hz | hz <;> simp [j, c, hadd, hz]
    exact (congrArg (AdjoinRoot.mk P) hW).trans (map_mul _ _ _)
  · intro n hn
    obtain ⟨hs, hv, hsS, hvS, _, he⟩ := primeParts_spec S n hS hn
    let r := ∑ p ∈ S, j n p
    have hr : r ≤ k := by
      calc
        r ≤ ∑ _p ∈ S, (1 : ℕ) := Finset.sum_le_sum fun p _ => by simp [j]; split <;> omega
        _ = k := by simp [k]
    have hE (p : ℕ) (hp : p ∈ S) : primeExponent p (primePart S n) = E n p := by
      have hh := congrArg (fun x : ℕ => x.factorization p) he
      simpa [E, CoreSpec.primeExponent, Nat.factorization_mul hs.ne' hv.ne',
        Nat.factorization_eq_zero_of_not_dvd (hvS p hp)] using hh
    have hW : W n = monomial r (V (primeFreePart S n) * ∏ p ∈ S, c n p) := by
      dsimp only [W]
      rw [prod_monomials, ← monomial_zero_left,
        monomial_mul_monomial, zero_add]
    have hmod : W n %ₘ P = W n := (modByMonic_eq_self_iff hP).2 <| by
      rw [hW, show P.degree = (↑(k + 1) : WithBot ℕ) from degree_X_pow _]
      exact (degree_monomial_le _ _).trans_lt (by exact_mod_cast Nat.lt_succ_of_le hr)
    have hFn : F n = g (primeFreePart S n) * ∏ p ∈ S, w p (E n p) := by
      calc
        F n = _ := he ▸ hfactor _ _ hs hv hsS hvS
        _ = _ := by
          congr 1
          exact Finset.prod_congr rfl fun p hp => congrArg (w p) (hE p hp)
    change F n = L (((lcoeff A k).comp (AdjoinRoot.modByMonicHom hP))
      (AdjoinRoot.mk P (W n)))
    rw [LinearMap.comp_apply, AdjoinRoot.modByMonicHom_mk, hmod, lcoeff_apply,
      hW, coeff_monomial, hFn]
    by_cases h : ∀ p ∈ S, E n p ≠ 0
    · have hrk : r = k := by
        unfold r
        exact (Finset.sum_congr rfl fun p hp => ite_eq_right (h p hp)).trans (by simp [k])
      have hc : (∏ p ∈ S, c n p) = algebraMap ℂ A (∏ p ∈ S, w p (E n p)) := by
        rw [map_prod]
        exact Finset.prod_congr rfl fun p hp => ite_eq_right (h p hp)
      rw [hrk, ite_eq_left rfl, hc, mul_comm (V _), ← Algebra.smul_def, L.map_smul,
        ← hobs _ hv hvS, smul_eq_mul, mul_comm]
    · push Not at h
      obtain ⟨p, hp, hz⟩ := h
      have hrk : r < k := by
        change (∑ p ∈ S, j n p) < k
        calc
          _ < ∑ _p ∈ S, (1 : ℕ) := Finset.sum_lt_sum
            (fun q _ => by simp [j]; split <;> omega) ⟨p, hp, by simp [j, hz]⟩
          _ = k := by simp [k]
      have hp0 : ∏ q ∈ S, w q (E n q) = 0 :=
        Finset.prod_eq_zero hp (by rw [hz, hw p hp])
      rw [ite_eq_right (by omega), map_zero, hp0, mul_zero]


private theorem forced_lower {F g : ℕ → ℂ} {S : Finset ℕ} {w : ℕ → ℕ → ℂ} {d : ℕ}
    (hS : IsPrimeSet S)
    (hw : ∀ p ∈ S, w p 0 = 0 ∧ ∃ e : ℕ, w p e ≠ 0)
    (hfactor : ∀ s v : ℕ, 0 < s → 0 < v → SupportedOnPrimes s S → Avoids v S →
      F (s * v) = g v * ∏ p ∈ S, w p (primeExponent p s))
    (a b : Fin d → ℕ+) (hab : Admissible a b)
    (ha : ∀ i, Avoids (a i : ℕ) S) (hb : ∀ j, Avoids (b j : ℕ) S)
    (hdet : (rectangleMatrix g a b).det ≠ 0)
    {A : Type} [CommRing A] [Algebra ℂ A] [FiniteDimensional ℂ A]
    {V : ℕ → A} {L : A →ₗ[ℂ] ℂ} (hrep : IsRepresentation F V L) :
    (S.card + 1) * d ≤ Module.finrank ℂ A := by
  classical
  have he' : ∀ p, ∃ e : ℕ, p ∈ S → w p e ≠ 0 := by
    intro p
    by_cases hp : p ∈ S
    · obtain ⟨e, he⟩ := (hw p hp).2
      exact ⟨e, fun _ => he⟩
    · exact ⟨0, fun h => (hp h).elim⟩
  choose e he using he'
  let Q : Finset ℕ → ℕ := fun T => ∏ p ∈ T, p ^ e p
  have hQpos {T : Finset ℕ} (hT : T ⊆ S) : 0 < Q T :=
    Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr
      fun p hp => pow_ne_zero _ (hS p (hT hp)).ne_zero)
  have hQexp {T : Finset ℕ} (hT : T ⊆ S) (p : ℕ) :
      (Q T).factorization p = if p ∈ T then e p else 0 := by
    dsimp only [Q]
    rw [Nat.factorization_prod_apply (fun q hq => pow_ne_zero _ (hS q (hT hq)).ne_zero)]
    calc
      _ = ∑ q ∈ T, if q = p then e q else 0 := by
        apply Finset.sum_congr rfl
        intro q hq
        rw [(hS q (hT hq)).factorization_pow, Finsupp.single_apply]
      _ = _ := Finset.sum_ite_eq' _ _ _
  have hQsup {T : Finset ℕ} (hT : T ⊆ S) : SupportedOnPrimes (Q T) T := by
    intro p hp hdiv
    have hpos := hp.factorization_pos_of_dvd (hQpos hT).ne' hdiv
    by_contra hn
    simp [hQexp hT, hn] at hpos
  let ord : S ≃ Fin S.card := Fintype.equivFinOfCardEq (by simp)
  let index : ℕ → ℕ := fun p => if h : p ∈ S then (ord ⟨p, h⟩).val else 0
  let I := Fin (S.card + 1)
  let pre : I → Finset ℕ := fun i => S.filter fun p => index p < i.val
  let suf : I → Finset ℕ := fun j => S.filter fun p => j.val ≤ index p
  have hpre (i : I) : pre i ⊆ S := Finset.filter_subset _ _
  have hsuf (j : I) : suf j ⊆ S := Finset.filter_subset _ _
  let row : I × Fin d → ℕ := fun i => (a i.2 : ℕ) * Q (pre i.1)
  let col : I × Fin d → ℕ := fun j => (b j.2 : ℕ) * Q (suf j.1)
  have hrow (i : I × Fin d) : 0 < row i := Nat.mul_pos (a i.2).pos (hQpos (hpre i.1))
  have hcol (j : I × Fin d) : 0 < col j := Nat.mul_pos (b j.2).pos (hQpos (hsuf j.1))
  have hcop (i j : I × Fin d) (hij : i.1 ≤ j.1) : (row i).Coprime (col j) := by
    by_contra hc
    obtain ⟨p, hp, hpi, hpj⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    rcases hp.dvd_mul.mp hpi with hai | hqi <;> rcases hp.dvd_mul.mp hpj with hbj | hqj
    · exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, hai, hbj⟩) (hab i.2 j.2)
    · exact ha i.2 p (hsuf _ (hQsup (hsuf _) p hp hqj)) hai
    · exact hb j.2 p (hpre _ (hQsup (hpre _) p hp hqi)) hbj
    · have hlt := (Finset.mem_filter.mp (hQsup (hpre _) p hp hqi)).2
      have hle := (Finset.mem_filter.mp (hQsup (hsuf _) p hp hqj)).2
      exact (Nat.not_lt_of_ge (Nat.le_trans (show i.1.val ≤ j.1.val from hij) hle)) hlt
  let M : Matrix (I × Fin d) (I × Fin d) ℂ :=
    Matrix.of fun i j => L (V (row i) * V (col j))
  have hentry (i j : I × Fin d) (hij : i.1 ≤ j.1) :
      M i j = g ((a i.2 : ℕ) * (b j.2 : ℕ)) *
        ∏ p ∈ S, w p ((if p ∈ pre i.1 then e p else 0) + (if p ∈ suf j.1 then e p else 0)) := by
    change L (V (row i) * V (col j)) = _
    rw [← hrep.1.2 _ _ (hrow i) (hcol j) (hcop i j hij)]
    change CoreSpec.observe V L (row i * col j) = _
    rw [← hrep.2 _ (Nat.mul_pos (hrow i) (hcol j))]
    have hswap : row i * col j =
        (Q (pre i.1) * Q (suf j.1)) * ((a i.2 : ℕ) * (b j.2 : ℕ)) := by
      dsimp only [row, col]
      ac_rfl
    rw [hswap, hfactor _ _
      (Nat.mul_pos (hQpos (hpre _)) (hQpos (hsuf _))) (Nat.mul_pos (a i.2).pos (b j.2).pos)
      (fun p hp h => (hp.dvd_mul.mp h).elim
        (fun hd => hpre _ (hQsup (hpre _) p hp hd))
        (fun hd => hsuf _ (hQsup (hsuf _) p hp hd)))
      (fun p hp hd => ((hS p hp).dvd_mul.mp hd).elim (ha i.2 p hp) (hb j.2 p hp))]
    simp [CoreSpec.primeExponent, Nat.factorization_mul (hQpos (hpre _)).ne'
      (hQpos (hsuf _)).ne', hQexp (hpre _), hQexp (hsuf _)]
  have htri : M.BlockTriangular (fun i : I × Fin d => OrderDual.toDual i.1) := by
    intro i j hlt
    have hij : i.1.val < j.1.val := hlt
    rw [hentry i j (Fin.le_of_lt hlt)]
    let p : S := ord.symm ⟨i.1.val, by have := j.1.isLt; omega⟩
    have hp : (p : ℕ) ∈ S := p.2
    have hidx : index p = i.1.val := by simp [index, p.property, p]
    have hpi : (p : ℕ) ∉ pre i.1 := by simp [pre, hp, hidx]
    have hpj : (p : ℕ) ∉ suf j.1 := by simp [suf, hp, hidx, Nat.not_le_of_gt hij]
    rw [Finset.prod_eq_zero hp (by simp [hpi, hpj, (hw _ hp).1]), mul_zero]
  let c : ℂ := ∏ p ∈ S, w p (e p)
  have hc : c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => he p hp
  have hdiag (i : I) (α β : Fin d) :
      M (i, α) (i, β) = (c • rectangleMatrix g a b) α β := by
    rw [hentry (i, α) (i, β) le_rfl, Matrix.smul_apply]
    change _ = c * g ((a α : ℕ) * (b β : ℕ))
    rw [mul_comm c]
    congr 1
    apply Finset.prod_congr rfl
    intro p hp
    by_cases hh : index p < i.val
    · simp [pre, suf, hp, hh, Nat.not_le_of_gt hh]
    · simp [pre, suf, hp, hh, Nat.le_of_not_gt hh]
  have hMdet : M.det ≠ 0 := by
    rw [htri.det_fintype]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    let equiv : {x : I × Fin d // OrderDual.toDual x.1 = i} ≃ Fin d :=
      { toFun := fun x => x.val.2
        invFun := fun j => ⟨(OrderDual.ofDual i, j), rfl⟩
        left_inv := fun ⟨⟨j, l⟩, hj⟩ => by
          have : j = OrderDual.ofDual i := hj
          subst j
          rfl
        right_inv := fun _ => rfl }
    have hblock : M.toSquareBlock (fun x : I × Fin d => OrderDual.toDual x.1) i =
        (c • rectangleMatrix g a b).submatrix equiv equiv := by
      ext ⟨⟨j, α⟩, hj⟩ ⟨⟨l, β⟩, hl⟩
      have hj' : j = OrderDual.ofDual i := hj
      have hl' : l = OrderDual.ofDual i := hl
      subst j
      subst l
      exact hdiag (OrderDual.ofDual i) α β
    rw [hblock, Matrix.det_submatrix_equiv_self, Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ hc) hdet
  have hbound := pairing_rank_le L (fun i => V (row i)) (fun j => V (col j))
  change M.rank ≤ _ at hbound
  simpa [Matrix.rank_of_det_ne_zero hMdet, Fintype.card_prod, I] using hbound

theorem minimumDimension_eq_of_forced_primes : ForcedCostSpec.forcedCostStatement := by
  intro F g S w d hF hS hw hfactor hrep hminor
  obtain ⟨hpos, hupper⟩ := forced_upper F g S w d hF hS (fun p hp => (hw p hp).1) hfactor hrep
  apply le_antisymm
  · exact iInf_le_of_le _ (iInf_le _ ⟨hpos, hupper⟩)
  · obtain ⟨a, b, hab, ha, hb, hdet⟩ := hminor
    refine le_iInf fun k => le_iInf fun hk => ?_
    obtain ⟨A, _, _, _, hkdim, V, L, hVL⟩ := hk.2
    exact_mod_cast (forced_lower hS hw hfactor a b hab ha hb hdet hVL).trans_eq hkdim

end
end ArithmeticShiftLaws
