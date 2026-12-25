import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C04_01
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C04_02_Criterion
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic.Abel

namespace JointGeometry.GEO02.ModuleBuchberger

open Specs.JointGeometry.GEO02.ModuleDefs
open Specs.JointGeometry.GEO02.ModuleDivision
open Specs.JointGeometry.GEO02.StandardTerms
open Specs.JointGeometry.GEO02.ModuleBuchberger

open private coefficient_shifted support_shifted support_sub shift_divisor
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C04_01_Divide
open private normal_eq_zero sum_quotients_mem from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C04_01

noncomputable section

variable {k : Type*} [Field k] {n r s : ℕ}

private def shift (a : Specs.JointGeometry.GEO02.ModuleDefs.Exponent n) (f : FreeModule k n r) : FreeModule k n r :=
  MvPolynomial.monomial a (1 : k) • f

private theorem shift_shift (a b : Specs.JointGeometry.GEO02.ModuleDefs.Exponent n) (f : FreeModule k n r) :
    shift a (shift b f) = shift (a + b) f := by
  simp [shift, smul_smul, MvPolynomial.monomial_mul_monomial]

private theorem multiplyTerm_assoc (a b : Specs.JointGeometry.GEO02.ModuleDefs.Exponent n) (t : Term n r) :
    multiplyTerm a (multiplyTerm b t) = multiplyTerm (a + b) t := by
  simp [multiplyTerm, add_assoc]

private theorem coeff_smul (c : k) (f : FreeModule k n r) (t : Term n r) :
    coefficient (c • f) t = c * coefficient f t := by
  change (c • f t.2).coeff t.1 = _
  simp [coefficient]

private theorem smul_shift (c : k) (a : Specs.JointGeometry.GEO02.ModuleDefs.Exponent n) (f : FreeModule k n r) :
    c • shift a f = MvPolynomial.monomial a c • f := by
  funext j
  change c • (MvPolynomial.monomial a (1 : k) * f j) = MvPolynomial.monomial a c * f j
  simp [MvPolynomial.smul_eq_C_mul, ← mul_assoc, MvPolynomial.C_mul_monomial]

private def productSpan (G : Fin s → FreeModule k n r) (H : Fin s → Term n r)
    (P : Term n r → Prop) : Submodule k (FreeModule k n r) :=
  Submodule.span k {f | ∃ i a, P (multiplyTerm a (H i)) ∧ f = shift a (G i)}

private theorem shift_mem_productSpan (G : Fin s → FreeModule k n r) (H : Fin s → Term n r)
    (P : Term n r → Prop) (i : Fin s) (a : Specs.JointGeometry.GEO02.ModuleDefs.Exponent n) (h : P (multiplyTerm a (H i))) :
    shift a (G i) ∈ productSpan G H P :=
  Submodule.subset_span ⟨i, a, h, rfl⟩

private theorem productSpan_mono (G : Fin s → FreeModule k n r) (H : Fin s → Term n r)
    {P Q : Term n r → Prop} (h : ∀ t, P t → Q t) :
    productSpan G H P ≤ productSpan G H Q := by
  apply Submodule.span_mono
  rintro f ⟨i, a, ha, rfl⟩
  exact ⟨i, a, h _ ha, rfl⟩

private theorem sum_mem_productSpan (G : Fin s → FreeModule k n r) (H : Fin s → Term n r)
    (P : Term n r → Prop) (q : Fin s → Polynomial k n)
    (hq : ∀ i a, a ∈ (q i).support → P (multiplyTerm a (H i))) :
    (∑ i, q i • G i) ∈ productSpan G H P := by
  apply Submodule.sum_mem
  intro i _
  have heq : q i • G i = ∑ a ∈ (q i).support, MvPolynomial.monomial a ((q i).coeff a) • G i := by
    conv_lhs => rw [(q i).as_sum, Finset.sum_smul]
  rw [heq]
  apply Submodule.sum_mem
  intro a ha
  rw [← smul_shift]
  exact Submodule.smul_mem _ _ (shift_mem_productSpan G H P i a (hq i a ha))

private theorem shift_mem_below (o : TermOrder n r) (G : Fin s → FreeModule k n r)
    (H : Fin s → Term n r) (a : Specs.JointGeometry.GEO02.ModuleDefs.Exponent n) (T : Term n r)
    {f : FreeModule k n r} (hf : f ∈ productSpan G H (fun t => o.order.lt t T)) :
    shift a f ∈ productSpan G H (fun t => o.order.lt t (multiplyTerm a T)) := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨i, b, hb, rfl⟩ := hf
    rw [shift_shift]
    apply shift_mem_productSpan
    rw [← multiplyTerm_assoc]
    exact o.multiply_lt a _ _ hb
  | zero => simp [shift]
  | add f g _ _ hf hg =>
    rw [shift, smul_add]
    exact Submodule.add_mem _ hf hg
  | smul c f _ hf =>
    rw [shift, smul_comm]
    exact Submodule.smul_mem _ c hf

private theorem support_shift_le (o : TermOrder n r)
    (f : FreeModule k n r) (hf : f ≠ 0) (a : Specs.JointGeometry.GEO02.ModuleDefs.Exponent n)
    (t : Term n r) (ht : t ∈ support (shift a f)) :
    o.order.le t (multiplyTerm a (leadingTerm o f hf)) := by
  obtain ⟨v, hv, rfl⟩ := support_shifted (a := a) (c := (1 : k)) (p := f) ht
  rcases @lt_or_eq_of_le _ o.order.toPartialOrder _ _
      ((JointGeometry.GEO02.ModuleDefs.leadingTerm_spec o f hf).2 v hv) with h | heq
  · exact @le_of_lt _ o.order.toPreorder _ _ (o.multiply_lt a _ _ h)
  · rw [heq]
    exact @le_rfl _ o.order.toPreorder _

private theorem coeff_shift_head (o : TermOrder n r)
    (f : FreeModule k n r) (hf : f ≠ 0) (hm : leadingCoefficient o f hf = 1)
    (a : Specs.JointGeometry.GEO02.ModuleDefs.Exponent n) :
    coefficient (shift a f) (multiplyTerm a (leadingTerm o f hf)) = 1 := by
  rw [shift, coefficient_shifted, one_mul]
  exact hm

private theorem head_divides_shift (a : Specs.JointGeometry.GEO02.ModuleDefs.Exponent n) (t : Term n r) :
    divides t (multiplyTerm a t) :=
  ⟨rfl, fun i => by simp only [multiplyTerm, Finsupp.add_apply]; omega⟩

private theorem pair_divisors (H : Fin s → Term n r) (i j : Fin s)
    (hij : (H i).2 = (H j).2) :
    divides (H i) (pairLCM H i j) ∧ divides (H j) (pairLCM H i j) :=
  ⟨⟨rfl, fun l => (le_sup_left : (H i).1 ≤ (H i).1 ⊔ (H j).1) l⟩,
    ⟨hij.symm, fun l => (le_sup_right : (H j).1 ≤ (H i).1 ⊔ (H j).1) l⟩⟩

/-- Both monic multiples cancel at the LCM, and their tails lie below it. -/
theorem sVector_support_lt (o : TermOrder n r) (G : Fin s → FreeModule k n r)
    (hG : ∀ i, G i ≠ 0) (hm : ∀ i, leadingCoefficient o (G i) (hG i) = 1)
    (i j : Fin s) (hij : (heads o G hG i).2 = (heads o G hG j).2) :
    ∀ t ∈ support (sVector o (G i) (G j) (hG i) (hG j) hij),
      o.order.lt t (pairLCM (heads o G hG) i j) := by
  let H := heads o G hG
  let L := pairLCM H i j
  obtain ⟨hi, hj⟩ := pair_divisors H i j hij
  have hi' : multiplyTerm (L.1 - (H i).1) (H i) = L := shift_divisor hi
  have hj' : multiplyTerm (L.1 - (H j).1) (H j) = L := shift_divisor hj
  let p := shift (L.1 - (H i).1) (G i)
  let q := shift (L.1 - (H j).1) (G j)
  intro t ht
  change t ∈ support (p - q) at ht
  have hle : o.order.le t L := by
    rcases support_sub p q ht with h | h
    · rw [← hi']
      exact support_shift_le o (G i) (hG i) _ _ h
    · rw [← hj']
      exact support_shift_le o (G j) (hG j) _ _ h
  refine @lt_of_le_of_ne _ o.order.toPartialOrder _ _ hle ?_
  rintro rfl
  have hp : coefficient p L = 1 := by
    conv_lhs => arg 2; rw [← hi']
    exact coeff_shift_head o (G i) (hG i) (hm i) _
  have hq : coefficient q L = 1 := by
    conv_lhs => arg 2; rw [← hj']
    exact coeff_shift_head o (G j) (hG j) (hm j) _
  exact (mem_support _ _).mp ht (show coefficient p L - coefficient q L = 0 by rw [hp, hq, sub_self])

private theorem shifted_pair_difference (o : TermOrder n r) (G : Fin s → FreeModule k n r)
    (hG : ∀ i, G i ≠ 0) (i j : Fin s) (a b : Specs.JointGeometry.GEO02.ModuleDefs.Exponent n) (T : Term n r)
    (ha : multiplyTerm a (heads o G hG i) = T)
    (hb : multiplyTerm b (heads o G hG j) = T)
    (hpair : SamePositionPairs o G hG (BoundedRepresentation o G hG)) :
    shift a (G i) - shift b (G j) ∈ productSpan G (heads o G hG) (fun t => o.order.lt t T) := by
  let H := heads o G hG
  have hi := ha ▸ head_divides_shift a (H i)
  have hj := hb ▸ head_divides_shift b (H j)
  have hij : (H i).2 = (H j).2 := hi.1.trans hj.1.symm
  let L := pairLCM H i j
  have hLT : divides L T := ⟨hi.1, fun l => (sup_le hi.2 hj.2 : (H i).1 ⊔ (H j).1 ≤ T.1) l⟩
  let d := T.1 - L.1
  have hd : multiplyTerm d L = T := shift_divisor hLT
  obtain ⟨hLi, hLj⟩ := pair_divisors H i j hij
  have exponent_eq (u : Term n r) (e : Specs.JointGeometry.GEO02.ModuleDefs.Exponent n)
      (he : multiplyTerm e u = T) (hu : divides u L) : d + (L.1 - u.1) = e := by
    apply add_right_cancel (b := u.1)
    rw [add_assoc]
    have h₁ : L.1 - u.1 + u.1 = L.1 := congrArg Prod.fst (shift_divisor hu)
    rw [h₁]
    exact (congrArg Prod.fst hd).trans (congrArg Prod.fst he).symm
  obtain ⟨q, hq, hbound⟩ := hpair i j hij
  have hp : sVector o (G i) (G j) (hG i) (hG j) hij ∈
      productSpan G H (fun t => o.order.lt t L) := by
    rw [hq]
    exact sum_mem_productSpan G H _ q hbound
  have hs := shift_mem_below o G H d L hp
  rw [hd] at hs
  change shift d (shift (L.1 - (H i).1) (G i) - shift (L.1 - (H j).1) (G j)) ∈ _ at hs
  rw [show ∀ f g : FreeModule k n r, shift d (f - g) = shift d f - shift d g
    from fun f g => smul_sub _ f g, shift_shift, shift_shift,
    exponent_eq _ _ ha hLi, exponent_eq _ _ hb hLj] at hs
  exact hs

private theorem support_productSpan (o : TermOrder n r) (G : Fin s → FreeModule k n r)
    (hG : ∀ i, G i ≠ 0) (T : Term n r)
    {f : FreeModule k n r} (hf : f ∈ productSpan G (heads o G hG) (fun t => o.order.le t T)) :
    ∀ t ∈ support f, o.order.le t T := by
  intro t ht
  by_contra hn
  have hz : ∀ v ∈ productSpan G (heads o G hG) (fun u => o.order.le u T),
      coefficient v t = 0 := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨i, a, ha, rfl⟩ := hv
      apply (not_ne_iff.mp _)
      intro h
      exact hn (@le_trans _ o.order.toPreorder _ _ _
        (support_shift_le o (G i) (hG i) a t ((mem_support _ _).mpr h)) ha)
    | zero => simp [coefficient]
    | add v w _ _ hv hw =>
      change coefficient v t + coefficient w t = 0
      simp [hv, hw]
    | smul c v _ hv => rw [coeff_smul, hv, mul_zero]
  exact (mem_support _ _).mp ht (hz f hf)

private theorem exists_product_bound (o : TermOrder n r) (G : Fin s → FreeModule k n r)
    (H : Fin s → Term n r) (anchor : Term n r)
    {f : FreeModule k n r} (hf : f ∈ generated G) :
    ∃ T, f ∈ productSpan G H (fun t => o.order.le t T) := by
  classical
  obtain ⟨q, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun (Polynomial k n)).mp hf
  let terms := Finset.univ.biUnion fun i : Fin s =>
    (q i).support.image fun a => multiplyTerm a (H i)
  let bounds := insert anchor terms
  have hne : bounds.Nonempty := ⟨anchor, Finset.mem_insert_self ..⟩
  refine ⟨@Finset.max' _ o.order bounds hne, sum_mem_productSpan G H _ q ?_⟩
  intro i a ha
  exact @Finset.le_max' _ o.order bounds _ (Finset.mem_insert_of_mem
    (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image.mpr ⟨a, ha, rfl⟩⟩))

private theorem exists_lower_bound (o : TermOrder n r) (G : Fin s → FreeModule k n r)
    (H : Fin s → Term n r) (T : Term n r)
    {f : FreeModule k n r} (hf : f ∈ productSpan G H (fun t => o.order.lt t T)) :
    f = 0 ∨ ∃ U, o.order.lt U T ∧ f ∈ productSpan G H (fun t => o.order.le t U) := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨i, a, ha, rfl⟩ := hf
    exact Or.inr ⟨multiplyTerm a (H i), ha, shift_mem_productSpan G H _ i a (@le_rfl _ o.order.toPreorder _)⟩
  | zero => exact Or.inl rfl
  | add f g _ _ hf hg =>
    rcases hf with rfl | ⟨U, hU, hf⟩
    · simpa only [zero_add] using hg
    rcases hg with rfl | ⟨V, hV, hg⟩
    · simpa only [add_zero] using Or.inr ⟨U, hU, hf⟩
    rcases o.order.le_total U V with huv | hvu
    · exact Or.inr ⟨V, hV, Submodule.add_mem _
        (productSpan_mono G H (fun _ ht => @le_trans _ o.order.toPreorder _ _ _ ht huv) hf) hg⟩
    · exact Or.inr ⟨U, hU, Submodule.add_mem _ hf
        (productSpan_mono G H (fun _ ht => @le_trans _ o.order.toPreorder _ _ _ ht hvu) hg)⟩
  | smul c f _ hf =>
    rcases hf with rfl | ⟨U, hU, hf⟩
    · exact Or.inl (smul_zero c)
    · exact Or.inr ⟨U, hU, Submodule.smul_mem _ c hf⟩

/-- Subtract the coefficient at the bound times a fixed monic product
with that head. Each generator of the weakly bounded span then lies
in the strictly bounded span. -/
private theorem cancel_at_bound (o : TermOrder n r) (G : Fin s → FreeModule k n r)
    (hG : ∀ i, G i ≠ 0) (hm : ∀ i, leadingCoefficient o (G i) (hG i) = 1)
    (hpair : SamePositionPairs o G hG (BoundedRepresentation o G hG))
    (T : Term n r) (j : Fin s) (b : Specs.JointGeometry.GEO02.ModuleDefs.Exponent n)
    (hb : multiplyTerm b (heads o G hG j) = T)
    {f : FreeModule k n r} (hf : f ∈ productSpan G (heads o G hG) (fun t => o.order.le t T)) :
    f - coefficient f T • shift b (G j) ∈ productSpan G (heads o G hG) (fun t => o.order.lt t T) := by
  let H := heads o G hG
  let p := shift b (G j)
  change f - coefficient f T • p ∈ _
  induction hf using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨i, a, ha, rfl⟩ := hv
    rcases @lt_or_eq_of_le _ o.order.toPartialOrder _ _ ha with ha | ha
    · have hz : coefficient (shift a (G i)) T = 0 := by
        apply not_ne_iff.mp
        intro hc
        exact (@not_le_of_gt _ o.order.toPreorder _ _ ha) (support_shift_le o (G i) (hG i) a T ((mem_support _ _).mpr hc))
      rw [hz, zero_smul, sub_zero]
      exact shift_mem_productSpan G H _ i a ha
    · have hc : coefficient (shift a (G i)) T = 1 := by
        rw [← ha]
        exact coeff_shift_head o (G i) (hG i) (hm i) _
      rw [hc, one_smul]
      exact shifted_pair_difference o G hG i j a b T ha hb hpair
  | zero =>
    have hz : coefficient (0 : FreeModule k n r) T = 0 := by simp [coefficient]
    simp [hz]
  | add v w _ _ hv hw =>
    change v + w - (coefficient v T + coefficient w T) • p ∈ _
    rw [add_smul, show ∀ x y z u : FreeModule k n r, x + y - (z + u) = (x - z) + (y - u)
      from fun x y z u => by abel]
    exact Submodule.add_mem _ hv hw
  | smul c v _ hv =>
    rw [coeff_smul, ← smul_smul, ← smul_sub]
    exact Submodule.smul_mem _ c hv

private theorem lead_divisible_of_bounded (o : TermOrder n r) (G : Fin s → FreeModule k n r)
    (hG : ∀ i, G i ≠ 0) (hm : ∀ i, leadingCoefficient o (G i) (hG i) = 1)
    (hpair : SamePositionPairs o G hG (BoundedRepresentation o G hG))
    (f : FreeModule k n r) (hf : f ∈ generated G) (hne : f ≠ 0) :
    ∃ i, divides (heads o G hG i) (leadingTerm o f hne) := by
  classical
  let H := heads o G hG
  let L := leadingTerm o f hne
  obtain ⟨T, hT, hmin⟩ := o.wellFounded.has_min
    {T | f ∈ productSpan G H (fun t => o.order.le t T)} (exists_product_bound o G H L hf)
  have no_lower : f ∉ productSpan G H (fun t => o.order.lt t T) := by
    intro h
    rcases exists_lower_bound o G H T h with hzero | ⟨U, hU, hfU⟩
    · exact hne hzero
    · exact hmin U hfU hU
  have hpivot : ∃ i a, multiplyTerm a (H i) = T := by
    by_contra! h
    apply no_lower
    apply Submodule.span_le.mpr _ hT
    rintro v ⟨i, a, ha, rfl⟩
    exact shift_mem_productSpan G H _ i a (@lt_of_le_of_ne _ o.order.toPartialOrder _ _ ha (h i a))
  obtain ⟨j, b, hb⟩ := hpivot
  have hle : o.order.le L T := support_productSpan o G hG T hT L
    (JointGeometry.GEO02.ModuleDefs.leadingTerm_spec o f hne).1
  have heq : L = T := by
    by_contra hne'
    have hc : coefficient f T = 0 := by
      apply not_ne_iff.mp
      intro h
      exact (@not_le_of_gt _ o.order.toPreorder _ _ (@lt_of_le_of_ne _ o.order.toPartialOrder _ _ hle hne'))
        ((JointGeometry.GEO02.ModuleDefs.leadingTerm_spec o f hne).2 T ((mem_support _ _).mpr h))
    apply no_lower
    simpa only [hc, zero_smul, sub_zero] using cancel_at_bound o G hG hm hpair T j b hb hT
  refine ⟨j, ?_⟩
  change divides (H j) L
  rw [heq, ← hb]
  exact head_divides_shift b (H j)

private theorem groebner_of_bounded (o : TermOrder n r) (G : Fin s → FreeModule k n r)
    (hG : ∀ i, G i ≠ 0) (hm : ∀ i, leadingCoefficient o (G i) (hG i) = 1)
    (hpair : SamePositionPairs o G hG (BoundedRepresentation o G hG)) :
    isGroebnerBasis o G (generated G) := by
  refine ⟨hG, rfl, le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)⟩
  · rintro v ⟨i, rfl⟩
    exact Submodule.subset_span ⟨G i, Submodule.subset_span (Set.mem_range_self i), hG i, rfl⟩
  · rintro v ⟨f, hf, hne, rfl⟩
    exact (JointGeometry.GEO02.StandardTerms.memHeadSpan (k := k) (heads o G hG) _).mpr
      (lead_divisible_of_bounded o G hG hm hpair f hf hne)

private theorem zero_of_groebner (o : TermOrder n r) (G : Fin s → FreeModule k n r)
    (hG : ∀ i, G i ≠ 0) (hm : ∀ i, leadingCoefficient o (G i) (hG i) = 1)
    (hGB : isGroebnerBasis o G (generated G))
    {f : FreeModule k n r} (hf : f ∈ generated G) {es : List (Entry k n r s)}
    (hrun : Runs o G hG f es) : remainder es = 0 := by
  obtain ⟨_, _, hinit⟩ := hGB
  obtain ⟨heq, hnorm, _⟩ := JointGeometry.GEO02.ModuleDivision.divisionCorrect o G hG hm f es hrun
  apply normal_eq_zero o G hG hinit _ _ hnorm
  have hrem : remainder es = f - ∑ i, quotients es i • G i := by
    rw [heq, add_sub_cancel_left]
  rw [hrem]
  exact Submodule.sub_mem _ hf (sum_quotients_mem G _)

private theorem sVector_mem (o : TermOrder n r) (G : Fin s → FreeModule k n r)
    (hG : ∀ i, G i ≠ 0) (i j : Fin s)
    (hij : (heads o G hG i).2 = (heads o G hG j).2) :
    sVector o (G i) (G j) (hG i) (hG j) hij ∈ generated G :=
  Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j)))

private theorem bounded_of_zero (o : TermOrder n r) (G : Fin s → FreeModule k n r)
    (hG : ∀ i, G i ≠ 0) (hm : ∀ i, leadingCoefficient o (G i) (hG i) = 1)
    (i j : Fin s) (hij : (heads o G hG i).2 = (heads o G hG j).2)
    (es : List (Entry k n r s))
    (hrun : Runs o G hG (sVector o (G i) (G j) (hG i) (hG j) hij) es)
    (hr : remainder es = 0) :
    BoundedRepresentation o G hG (sVector o (G i) (G j) (hG i) (hG j) hij)
      (pairLCM (heads o G hG) i j) := by
  classical
  let f := sVector o (G i) (G j) (hG i) (hG j) hij
  by_cases hf : f = 0
  · refine ⟨fun _ => 0, ?_, ?_⟩
    · change f = _
      simp [hf]
    · simp
  have heq := (JointGeometry.GEO02.ModuleDivision.divisionCorrect o G hG hm f es hrun).1
  refine ⟨quotients es, by simpa only [hr, add_zero] using heq, ?_⟩
  intro l a ha
  have hle := (JointGeometry.GEO02.ModuleDivision.divisionQuotientBound o G hG hm f es hrun hf l).2 a ha
  exact @lt_of_le_of_lt _ o.order.toPreorder _ _ _ hle (sVector_support_lt o G hG hm i j hij _
    (JointGeometry.GEO02.ModuleDefs.leadingTerm_spec o f hf).1)

theorem boundedCriterion : boundedCriterionType := by
  intro k _ n r s o G hG hm
  constructor
  · intro hGB i j hij
    obtain ⟨es, hrun⟩ := JointGeometry.GEO02.ModuleDivision.divisionTerminates o G hG hm
      (sVector o (G i) (G j) (hG i) (hG j) hij)
    exact bounded_of_zero o G hG hm i j hij es hrun
      (zero_of_groebner o G hG hm hGB (sVector_mem o G hG i j hij) hrun)
  · exact groebner_of_bounded o G hG hm

theorem existsDivisionCriterion : existsDivisionCriterionType := by
  intro k _ n r s o G hG hm
  constructor
  · intro hGB i j hij
    obtain ⟨es, hrun⟩ := JointGeometry.GEO02.ModuleDivision.divisionTerminates o G hG hm
      (sVector o (G i) (G j) (hG i) (hG j) hij)
    exact ⟨es, hrun, zero_of_groebner o G hG hm hGB (sVector_mem o G hG i j hij) hrun⟩
  · intro hex
    apply (boundedCriterion o G hG hm).mpr
    intro i j hij
    obtain ⟨es, hrun, hzero⟩ := hex i j hij
    exact bounded_of_zero o G hG hm i j hij es hrun hzero

theorem divisionCriterion : divisionCriterionType := by
  intro k _ n r s o G hG hm
  constructor
  · intro hGB i j hij es hrun
    exact zero_of_groebner o G hG hm hGB (sVector_mem o G hG i j hij) hrun
  · intro hall
    apply (existsDivisionCriterion o G hG hm).mpr
    intro i j hij
    obtain ⟨es, hrun⟩ := JointGeometry.GEO02.ModuleDivision.divisionTerminates o G hG hm
      (sVector o (G i) (G j) (hG i) (hG j) hij)
    exact ⟨es, hrun, hall i j hij es hrun⟩

end

end JointGeometry.GEO02.ModuleBuchberger
