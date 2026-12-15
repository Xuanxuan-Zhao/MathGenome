import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApTopBracket
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Logic.Equiv.Option

open scoped BigOperators Classical

namespace OrdinaryV89.ApTopBracket

private abbrev fiberFst {B : Type*} (T : B → Type*) (b : B) :
    Fiber (Sigma.fst : Sigma T → B) b ≃ T b := Equiv.sigmaSubtype b

private def equivFiber {A T B : Type*} (p : T → B) (e : A ≃ T) (b : B) :
    Fiber (p ∘ e) b ≃ Fiber p b :=
  e.subtypeEquiv (fun _ => Iff.rfl)

/-- Group an equivalence by the assignment it induces on the colors of its target. -/
private def equivByAssignment {A T B : Type*} (p : T → B) (P : (A → B) → Prop) :
    {e : A ≃ T // P (p ∘ e)} ≃
      Σ f : Subtype P, ∀ b, Fiber f.val b ≃ Fiber p b where
  toFun e := ⟨⟨p ∘ e.val, e.property⟩, equivFiber p e.val⟩
  invFun f := ⟨Equiv.ofFiberEquiv f.2, by
    have h : p ∘ Equiv.ofFiberEquiv f.2 = f.1.val :=
      funext (Equiv.ofFiberEquiv_map f.2)
    rw [h]
    exact f.1.property⟩
  left_inv e := by
    apply Subtype.ext
    apply Equiv.ext
    intro a
    rfl
  right_inv := by
    rintro ⟨⟨f, hf⟩, es⟩
    have h : p ∘ Equiv.ofFiberEquiv es = f := funext (Equiv.ofFiberEquiv_map es)
    refine Sigma.ext (Subtype.ext h) ?_
    have aux (g : A → B) (hg : g = f) (E : ∀ b, Fiber g b ≃ Fiber p b)
        (he : ∀ b a, (E b a).val = Equiv.ofFiberEquiv es a.val) : HEq E es := by
      subst g
      apply heq_of_eq
      funext b
      apply Equiv.ext
      rintro ⟨a, ha⟩
      apply Subtype.ext
      rw [he]
      change (Equiv.ofFiberEquiv es a : T) = (es b ⟨a, ha⟩).val
      subst b
      rfl
    exact aux _ h _ (fun _ _ => rfl)

private theorem slotCoefficient_eq_sum {A R K : Type*}
    [Fintype A] [Fintype R] [Field K] [DecidableEq A] (γ : MultiDegree R) (slope : A → R → K) :
    slotCoefficient γ slope =
      ∑ f : {f : A → R // ∀ r, Fintype.card (Fiber f r) = γ r}, ∏ i, slope i (f.val i) := by
  classical
  simp only [slotCoefficient, slopePolynomial, Fintype.prod_sum, MvPolynomial.coeff_sum]
  have hmon (f : A → R) (S : Finset A) :
      (∏ i ∈ S, MvPolynomial.C (slope i (f i)) * MvPolynomial.X (f i)) =
        MvPolynomial.monomial (∑ i ∈ S, Finsupp.single (f i) 1)
          (∏ i ∈ S, slope i (f i)) := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp only [Finset.prod_insert ha, Finset.sum_insert ha,
        MvPolynomial.C_mul_X_eq_monomial]
      simpa only [MvPolynomial.C_mul_X_eq_monomial] using
        congrArg (fun p => MvPolynomial.monomial (Finsupp.single (f a) 1)
          (slope a (f a)) * p) ih |>.trans MvPolynomial.monomial_mul_monomial
  have hexp (f : A → R) :
      (∑ i, Finsupp.single (f i) (1 : ℕ)) = Finsupp.equivFunOnFinite.symm γ ↔
        ∀ r, Fintype.card (Fiber f r) = γ r := by
    rw [Finsupp.ext_iff]
    apply forall_congr'
    intro r
    simp only [Finsupp.finsetSum_apply, Finsupp.single_apply,
      Finsupp.coe_equivFunOnFinite_symm, Fiber, Fintype.card_subtype,
      Finset.card_eq_sum_ones, Finset.sum_filter]
  simp only [hmon, MvPolynomial.coeff_monomial, hexp, ← Finset.sum_filter]
  rw [← Finset.sum_subtype_eq_sum_filter]
  simp

/-- Each variable assignment has one factorial of lifts per color. -/
private theorem sum_occurrences {A T R K : Type*}
    [Fintype A] [Fintype T] [Fintype R] [Field K] [DecidableEq A] [DecidableEq T]
    (p : T → R) (slope : A → R → K) :
    (∑ e : A ≃ T, ∏ i, slope i (p (e i))) =
      (multiFactorial (fun r => Fintype.card (Fiber p r)) : K) *
        slotCoefficient (fun r => Fintype.card (Fiber p r)) slope := by
  classical
  let P (f : A → R) : Prop := ∀ r, Fintype.card (Fiber f r) = Fintype.card (Fiber p r)
  let lift : A ≃ T → {e : A ≃ T // P (p ∘ e)} :=
    fun e => ⟨e, fun r => Fintype.card_congr (equivFiber p e r)⟩
  let E : (A ≃ T) ≃ {e : A ≃ T // P (p ∘ e)} :=
    ⟨lift, Subtype.val, fun _ => rfl, fun _ => Subtype.ext rfl⟩
  rw [Fintype.sum_equiv (E.trans (equivByAssignment p P)) (fun e => ∏ i, slope i (p (e i)))
      (fun z => ∏ i, slope i (z.1.val i)) (fun _ => rfl), Fintype.sum_sigma,
    slotCoefficient_eq_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro f _
  change (∑ _ : ∀ r, Fiber f.val r ≃ Fiber p r, ∏ i, slope i (f.val i)) = _
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_pi]
  congr 1
  unfold multiFactorial
  congr 1
  apply Finset.prod_congr rfl
  intro r _
  rw [Fintype.card_equiv (Fintype.equivOfCardEq (f.property r)), f.property r]


private abbrev BlockOccurrences {B R : Type*} (β : B → MultiDegree R) (b : B) :=
  Σ r : R, Fin (β b r)

private abbrev Occurrences {B R : Type*} (β : B → MultiDegree R) :=
  Σ b : B, BlockOccurrences β b

private abbrev Assignments {A B R : Type*} (β : B → MultiDegree R) (b₀ : B) :=
  {e : Option A ≃ Occurrences β // (e none).fst = b₀}

private theorem sum_by_block {A B R K : Type*}
    [Fintype A] [Fintype B] [Fintype R] [Field K]
    (β : B → MultiDegree R) (b₀ : B) (slope : Option A → R → K) :
    (∑ e : Assignments (A := A) β b₀, ∏ i, slope i (e.val i).snd.fst) =
      ((∏ b, multiFactorial (β b) : ℕ) : K) * partitionCoefficient β b₀ slope := by
  classical
  let p : Occurrences β → B := Sigma.fst
  let P (f : Option A → B) :=
    f none = b₀ ∧ ∀ b, Fintype.card (Fiber f b) = degree (β b)
  have hcard (b : B) : Fintype.card (Fiber p b) = degree (β b) := by
    rw [Fintype.card_congr (fiberFst (BlockOccurrences β) b)]
    simp [degree, Fintype.card_sigma]
  let E : Assignments (A := A) β b₀ ≃ {e : Option A ≃ Occurrences β // P (p ∘ e)} :=
    { toFun e := ⟨e.val, e.property, fun b =>
        (Fintype.card_congr (equivFiber p e.val b)).trans (hcard b)⟩
      invFun e := ⟨e.val, e.property.1⟩
      left_inv _ := Subtype.ext rfl
      right_inv _ := Subtype.ext rfl }
  let w (z : Σ f : Partition (A := A) β b₀, ∀ b, Fiber f.val b ≃ Fiber p b) : K :=
    ∏ b, ∏ i : Fiber z.1.val b, slope i.val (((z.2 b) i).val.snd.fst)
  have hsum := Fintype.sum_equiv (E.trans (equivByAssignment p P))
    (fun e => ∏ i, slope i (e.val i).snd.fst) w (fun e => by
      change (∏ i, slope i (e.val i).snd.fst) =
        ∏ b, ∏ i : Fiber (p ∘ e.val) b, slope i.val (e.val i.val).snd.fst
      rw [← Fintype.prod_sigma (fun z : Σ b, Fiber (p ∘ e.val) b =>
        slope z.snd.val (e.val z.snd.val).snd.fst)]
      exact Fintype.prod_equiv (Equiv.sigmaFiberEquiv (p ∘ e.val)).symm _ _ (fun _ => rfl))
  rw [hsum, Fintype.sum_sigma, partitionCoefficient, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro f _
  change (∑ es : ∀ b, Fiber f.val b ≃ Fiber p b,
    ∏ b, ∏ i : Fiber f.val b, slope i.val ((es b i).val.snd.fst)) = _
  rw [← Fintype.prod_sum (fun b (e : Fiber f.val b ≃ Fiber p b) =>
    ∏ i : Fiber f.val b, slope i.val (e i).val.snd.fst), Nat.cast_prod,
    ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro b _
  rw [Fintype.sum_equiv (Equiv.equivCongr (Equiv.refl _) (fiberFst (BlockOccurrences β) b))
    (fun e => ∏ i : Fiber f.val b, slope i.val (e i).val.snd.fst)
    (fun e => ∏ i : Fiber f.val b, slope i.val (e i).fst)]
  · refine (sum_occurrences (Sigma.fst : BlockOccurrences β b → R)
      (fun i : Fiber f.val b => slope i.val)).trans ?_
    have h : (fun r => Fintype.card (Fiber (Sigma.fst : BlockOccurrences β b → R) r)) = β b := by
      funext r
      rw [Fintype.card_congr (fiberFst (fun r => Fin (β b r)) r), Fintype.card_fin]
    rw [h]
  · intro e
    apply Finset.prod_congr rfl
    rintro ⟨i, hi⟩ _
    change slope i (e ⟨i, hi⟩).val.snd.fst =
      slope i (fiberFst (BlockOccurrences β) b (e ⟨i, hi⟩)).fst
    rcases e ⟨i, hi⟩ with ⟨⟨c, t⟩, hc⟩
    change c = b at hc
    subst c
    rfl


private theorem card_fiber_remove {T R : Type*} [Fintype T] [DecidableEq T] (p : T → R) (x : T) (r : R) :
    Fintype.card (Fiber (fun t : {t : T // t ≠ x} => p t.val) r) =
      Fintype.card (Fiber p r) - if r = p x then 1 else 0 := by
  classical
  let E : Fiber (fun t : {t : T // t ≠ x} => p t.val) r ≃
      {t : Fiber p r // t.val ≠ x} :=
    ⟨fun t => ⟨⟨t.val.val, t.property⟩, t.val.property⟩,
      fun t => ⟨⟨t.val.val, t.property⟩, t.val.property⟩, fun _ => rfl, fun _ => rfl⟩
  rw [Fintype.card_congr E]
  by_cases hr : r = p x
  · subst r
    rw [ite_eq_left rfl, Fintype.card_congr
      (Equiv.subtypeEquivRight (q := fun t : Fiber p (p x) => t ≠ ⟨x, rfl⟩) (fun t => by
        constructor
        · intro h he
          exact h (congrArg Subtype.val he)
        · intro h he
          apply h
          exact Subtype.ext he))]
    rw [Fintype.card_subtype_compl (fun t : Fiber p (p x) => t = ⟨x, rfl⟩),
      Fintype.card_subtype_eq]
  · rw [ite_eq_right hr, Nat.sub_zero]
    exact Fintype.card_congr (Equiv.subtypeUnivEquiv fun t h =>
      hr (h ▸ t.property.symm))

private theorem card_variable_occurrences {B R : Type*} [Fintype B] [Fintype R]
    (β : B → MultiDegree R) (r : R) :
    Fintype.card (Fiber (fun t : Occurrences β => t.snd.fst) r) = totalDegree β r := by
  let T (r : R) := Σ b : B, Fin (β b r)
  let E : Occurrences β ≃ Sigma T :=
    ⟨fun ⟨b, r, n⟩ => ⟨r, b, n⟩, fun ⟨r, b, n⟩ => ⟨b, r, n⟩,
      fun ⟨_, _, _⟩ => rfl, fun ⟨_, _, _⟩ => rfl⟩
  let e : Fiber (fun t : Occurrences β => t.snd.fst) r ≃ Fiber (Sigma.fst : Sigma T → R) r :=
    E.subtypeEquiv (fun ⟨_, _, _⟩ => Iff.rfl)
  rw [Fintype.card_congr (e.trans (fiberFst T r))]
  simp [T, totalDegree, Fintype.card_sigma]

/-- Choose the occurrence at the first slot, then biject the remaining slots with its complement. -/
private noncomputable def equivByFirst {A B R : Type*} (β : B → MultiDegree R) (b₀ : B) :
    Assignments (A := A) β b₀ ≃
      Σ t : BlockOccurrences β b₀, A ≃ {u : Occurrences β // u ≠ ⟨b₀, t⟩} := by
  classical
  let p : Occurrences β → B := Sigma.fst
  let E : Assignments (A := A) β b₀ ≃
      Σ t : Fiber p b₀, A ≃ {u : Occurrences β // u ≠ t.val} :=
    { toFun e := ⟨⟨e.val none, e.property⟩, Equiv.optionSubtype (e.val none) ⟨e.val, rfl⟩⟩
      invFun z := ⟨((Equiv.optionSubtype z.1.val).symm z.2).val, z.1.property⟩
      left_inv e := by
        apply Subtype.ext
        exact congrArg (fun z : {f : Option A ≃ Occurrences β // f none = e.val none} => z.val)
          ((Equiv.optionSubtype (e.val none)).symm_apply_apply ⟨e.val, rfl⟩)
      right_inv := by
        rintro ⟨⟨t, ht⟩, e⟩
        refine Sigma.ext rfl ?_
        exact heq_of_eq ((Equiv.optionSubtype t).apply_symm_apply e) }
  let e := fiberFst (BlockOccurrences β) b₀
  have ht (t : Fiber p b₀) : (⟨b₀, e t⟩ : Occurrences β) = t.val :=
    congrArg Subtype.val (e.symm_apply_apply t)
  exact E.trans (Equiv.sigmaCongr e fun t =>
    Equiv.equivCongr (Equiv.refl A) (Equiv.subtypeEquivRight fun _ => by rw [ht t]))

private theorem sum_by_first {A B R K : Type*}
    [Fintype A] [Fintype B] [Fintype R] [Field K]
    (β : B → MultiDegree R) (b₀ : B) (slope : Option A → R → K) :
    (∑ e : Assignments (A := A) β b₀, ∏ i, slope i (e.val i).snd.fst) =
      ∑ r ∈ Finset.univ.filter (fun r => 0 < β b₀ r),
        (β b₀ r : K) * (multiFactorial (removeOne (totalDegree β) r) : K) *
          slope none r *
          slotCoefficient (removeOne (totalDegree β) r) (fun i => slope (some i)) := by
  classical
  let F (r : R) := (multiFactorial (removeOne (totalDegree β) r) : K) *
    slotCoefficient (removeOne (totalDegree β) r) (fun i : A => slope (some i))
  let w (z : Σ t : BlockOccurrences β b₀, A ≃ {u : Occurrences β // u ≠ ⟨b₀, t⟩}) :=
    slope none z.1.fst * ∏ i : A, slope (some i) (z.2 i).val.snd.fst
  have hsum := Fintype.sum_equiv (equivByFirst (A := A) β b₀)
    (fun e => ∏ i, slope i (e.val i).snd.fst) w (fun e => by
      rw [Fintype.prod_option]
      have hf : (⟨b₀, ((equivByFirst β b₀) e).fst⟩ : Occurrences β) = e.val none :=
        congrArg Subtype.val ((fiberFst (BlockOccurrences β) b₀).symm_apply_apply
          ⟨e.val none, e.property⟩)
      change slope none (e.val none).snd.fst *
        (∏ i : A, slope (some i) (e.val (some i)).snd.fst) =
        slope none ((equivByFirst β b₀ e).fst).fst *
          (∏ i : A, slope (some i) (e.val (some i)).snd.fst)
      rw [← hf])
  rw [hsum, Fintype.sum_sigma]
  have hlift (t : BlockOccurrences β b₀) :
      (∑ e : A ≃ {u : Occurrences β // u ≠ ⟨b₀, t⟩},
        ∏ i : A, slope (some i) (e i).val.snd.fst) = F t.fst := by
    refine (sum_occurrences
      (fun u : {u : Occurrences β // u ≠ ⟨b₀, t⟩} => u.val.snd.fst)
      (fun i : A => slope (some i))).trans ?_
    have hc : (fun r => Fintype.card
      (Fiber (fun u : {u : Occurrences β // u ≠ ⟨b₀, t⟩} => u.val.snd.fst) r)) =
        removeOne (totalDegree β) t.fst := by
      funext r
      rw [card_fiber_remove (fun u : Occurrences β => u.snd.fst) ⟨b₀, t⟩ r,
        card_variable_occurrences]
      rfl
    rw [hc]
  calc
    _ = ∑ t : BlockOccurrences β b₀, slope none t.fst * F t.fst := by
      apply Finset.sum_congr rfl
      intro t _
      simp only [w, ← Finset.mul_sum, hlift]
    _ = ∑ r : R, (β b₀ r : K) * (slope none r * F r) := by
      rw [Fintype.sum_sigma]
      simp [nsmul_eq_mul]
    _ = _ := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro r _
      by_cases hr : 0 < β b₀ r
      · rw [ite_eq_left hr]
        unfold F
        ac_rfl
      · have hz : β b₀ r = 0 := Nat.eq_zero_of_not_pos hr
        simp [hz]

private theorem block_factorial_ne_zero {B R K : Type*}
    [Fintype B] [Fintype R] [Field K] [CharZero K] (β : B → MultiDegree R) :
    ((∏ b, multiFactorial (β b) : ℕ) : K) ≠ 0 := by
  apply Nat.cast_ne_zero.mpr
  exact Finset.prod_ne_zero_iff.mpr fun b _ =>
    Finset.prod_ne_zero_iff.mpr fun r _ => Nat.factorial_ne_zero _

theorem coefficient_formula : Formula := by
  intro A B R K _ _ _ _ _ β b₀ _ _ slope
  have h := (sum_by_block β b₀ slope).symm.trans (sum_by_first β b₀ slope)
  let d : K := ((∏ b, multiFactorial (β b) : ℕ) : K)
  have hd : d ≠ 0 := block_factorial_ne_zero β
  unfold firstSlotFormula
  rw [← h, ← mul_assoc, inv_mul_cancel₀ hd, one_mul]


theorem symmetric_multilinearity : SymmetricMultilinearity := by
  classical
  intro A B R K M _ _ _ _ _ _ _ β b₀ hm hn fixed
  let d : K := ((∏ b, multiFactorial (β b) : ℕ) : K)
  have hd : d ≠ 0 := block_factorial_ne_zero β
  let W (e : Assignments (A := A) β b₀) :
      MultilinearMap K (fun _ : Option A => R → K) K :=
    (MultilinearMap.mkPiAlgebra K (Option A) K).compLinearMap
      (fun i => LinearMap.proj (e.val i).snd.fst)
  let m := (LinearMap.toSpanSingleton K M fixed).compMultilinearMap
    (d⁻¹ • ∑ e, W e)
  have heval (slope : Option A → R → K) :
      m slope = partitionCoefficient β b₀ slope • fixed := by
    change ((d⁻¹ • ∑ e, W e) slope) • fixed = _
    congr 1
    simp only [smul_apply, sum_apply, W,
      MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
      LinearMap.proj_apply, smul_eq_mul]
    rw [sum_by_block, ← mul_assoc, inv_mul_cancel₀ hd, one_mul]
  refine ⟨m, heval, fun π slope => ?_⟩
  rw [heval, heval, coefficient_formula β b₀ hm hn, coefficient_formula β b₀ hm hn]
  congr 1
  unfold firstSlotFormula
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  simp only [Function.comp_apply]
  congr 1
  unfold slotCoefficient
  exact congrArg (fun p : MvPolynomial R K => p.coeff _)
    (Fintype.prod_equiv π (fun i => slopePolynomial (slope (some (π i))))
      (fun i => slopePolynomial (slope (some i))) (fun _ => rfl))

theorem scalar_symmetric_multilinearity : ScalarSymmetricMultilinearity := by
  intro A B R K _ _ _ _ _ β b₀ hm hn
  obtain ⟨m, heval, hperm⟩ := symmetric_multilinearity (K := K) β b₀ hm hn (1 : K)
  exact ⟨m, fun slope => by simpa [smul_eq_mul] using heval slope, hperm⟩

end OrdinaryV89.ApTopBracket
