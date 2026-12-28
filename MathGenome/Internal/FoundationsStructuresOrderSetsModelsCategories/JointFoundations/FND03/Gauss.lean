import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Gauss
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Values
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Tame
import Mathlib.RingTheory.AlgebraicIndependent.RankAndCardinality
import Mathlib.LinearAlgebra.Basis.VectorSpace

noncomputable section
namespace JointFoundations.FND03.Valued.Gauss
open MvPolynomial
universe u v w i j
variable {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L]
  {A : ValuationSubring K} {B : ValuationSubring L}
  {h : IsValuedEmbedding A B (algebraMap K L)}
  {I : Type i} {J : Type j} {x : I → Lˣ} {y : J → L}

private lemma red_sum {α : Type*} (s : Finset α) (f : α → L)
    (hf : ∀ i ∈ s, f i ∈ B) :
    residue B (∑ i ∈ s, f i) = ∑ i ∈ s, residue B (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [(residue_arithmetic B).1]
  | @insert a s ha ih =>
    have hs := fun i (hi : i ∈ s) => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih hs]
    exact ((residue_arithmetic B).2.2 ⟨_,hf a (by simp)⟩ ⟨_,B.sum_mem hs⟩).1

def reduced (A : ValuationSubring K) (p : MvPolynomial J K) (c : K) :=
  ∑ e ∈ p.support, monomial e (residue A (p.coeff e / c))

-- Divide by a coefficient of minimal value before reducing the polynomial.
private lemma inner (h : IsValuedEmbedding A B (algebraMap K L))
    (hy : ∀ j, y j ∈ B) (p : MvPolynomial J K) (c : K) (hc : c ≠ 0)
    (hm : ∀ e ∈ p.support, value A c ≤ value A (p.coeff e)) :
    letI := (residueMap h).toAlgebra
    residue B (aeval y p / algebraMap K L c) =
      aeval (residue B ∘ y) (reduced A p c) := by
  let := (residueMap h).toAlgebra
  let Y : J → B := fun j => ⟨_,hy j⟩
  let m (e : J →₀ ℕ) : B := ∏ i ∈ e.support, Y i ^ e i
  have me (e) : (m e : L) = ∏ i ∈ e.support, y i ^ e i := by
    change B.subtype (m e) = _
    simp only [m, map_prod, map_pow]; rfl
  have mr (e) : residue B (m e) = ∏ i ∈ e.support, residue B (y i) ^ e i := by
    rw [residue_integral]
    simp only [m, map_prod, map_pow]
    exact Finset.prod_congr rfl fun i _ => congrArg (· ^ e i) (residue_integral B (Y i)).symm
  have hc' (e) (he : e ∈ p.support) : algebraMap K L (p.coeff e / c) ∈ B :=
    (h.mem_iff _).mp ((divides_iff_div_mem hc).mp ((divides_iff_value_le A _ _).mpr (hm e he)))
  have eq : aeval y p / algebraMap K L c =
      ∑ e ∈ p.support, algebraMap K L (p.coeff e / c) * (m e : L) := by
    change eval₂ (algebraMap K L) y p / _ = _
    rw [eval₂_eq, div_eq_mul_inv, Finset.sum_mul]
    exact Finset.sum_congr rfl fun e _ => by rw [map_div₀, me, div_mul_eq_mul_div, div_eq_mul_inv]
  rw [eq, red_sum _ _ (fun e he => mul_mem (hc' e he) (m e).property), reduced, map_sum]
  apply Finset.sum_congr rfl
  intro e he
  rw [aeval_monomial]
  change _ = residueMap h _ * _
  rw [residueMap_residue]
  exact (((residue_arithmetic B).2.2 ⟨_,hc' e he⟩ (m e)).2.1).trans (congrArg (_ * ·) (mr e))

private lemma unit_ratio {a b : L} (hb : b ≠ 0) :
    residue B (a / b) ≠ 0 ↔ value B a = value B b := by
  rw [residue_ne_zero_iff]
  have hn := mt (value_eq_top_iff B b).mp hb
  have e : value B (a/b) + value B b = value B a := by rw [← value_mul, div_mul_cancel₀ _ hb]
  exact ⟨fun h => by rwa [h, zero_add, eq_comm] at e, fun h => WithTop.add_right_cancel hn (by rw [e,h,zero_add])⟩

private lemma min_exists (A : ValuationSubring K) (p : MvPolynomial J K) (hp : p ≠ 0) :
    ∃ e ∈ p.support, ∀ b ∈ p.support, value A (p.coeff e) ≤ value A (p.coeff b) :=
  Finset.exists_min_image _ _ (support_nonempty.mpr hp)

private def idx (A : ValuationSubring K) (p : MvPolynomial J K) :=
  open Classical in if hp : p ≠ 0 then (min_exists A p hp).choose else 0

private lemma idx_spec (A : ValuationSubring K) {p : MvPolynomial J K} (hp : p ≠ 0) :
    idx A p ∈ p.support ∧ ∀ b ∈ p.support, value A (p.coeff (idx A p)) ≤ value A (p.coeff b) := by
  rw [idx, dite_eq_left hp]
  exact (min_exists A p hp).choose_spec

private def base (A : ValuationSubring K) (p : MvPolynomial J K) := p.coeff (idx A p)

private lemma base_ne (A : ValuationSubring K) {p : MvPolynomial J K} (hp : p ≠ 0) :
    base A p ≠ 0 := mem_support_iff.mp (idx_spec A hp).1

private lemma inner_ne (H : Independent h x y) {p : MvPolynomial J K} (hp : p ≠ 0) :
    letI := (residueMap h).toAlgebra
    aeval (residue B ∘ y) (reduced A p (base A p)) ≠ 0 := by
  classical
  let := (residueMap h).toAlgebra
  intro e
  have eq := algebraicIndependent_iff.mp H.2 _ e
  have ec := congrArg (fun q : MvPolynomial J (Residue A) => q.coeff (idx A p)) eq
  simp only [reduced, coeff_sum, coeff_monomial, Finset.sum_ite_eq', ite_eq_left (idx_spec A hp).1,
    AddMonoidAlgebra.coeff_zero] at ec
  exact (unit_ratio (B := A) (base_ne A hp)).mpr rfl ec

private lemma y_mem (H : Independent h x y) (j : J) : y j ∈ B := by
  let := (residueMap h).toAlgebra
  exact (mem_iff_value_nonneg B _).mpr ((residue_ne_zero_iff B _).mp (H.2.ne_zero j)).ge

private lemma inner_value (H : Independent h x y) {p : MvPolynomial J K} (hp : p ≠ 0) :
    value B (aeval y p) = value B (algebraMap K L (base A p)) := by
  apply (unit_ratio (by simpa using base_ne A hp)).mp
  rw [inner h (y_mem H) p _ (base_ne A hp) (idx_spec A hp).2]
  exact inner_ne H hp

private def monoX (x : I → Lˣ) (d : I →₀ ℕ) : L := ∏ i ∈ d.support, (x i : L) ^ d i

private lemma mono_ne (x : I → Lˣ) (d : I →₀ ℕ) : monoX x d ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (x i).ne_zero

private lemma mono_val (B : ValuationSubring L) (x : I → Lˣ) (d : I →₀ ℕ) :
    value B (monoX x d) = ↑(weight (B := B) x d) := by
  classical
  have powv (i : I) (n : ℕ) : value B ((x i : L) ^ n) = ↑(n • finiteValue B (x i)) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, value_mul, ih, value_unit, succ_nsmul, WithTop.coe_add]
  unfold monoX weight Finsupp.sum
  induction d.support using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, value_mul, ih, powv, WithTop.coe_add]

-- Rationalization kills the base values. Independence then recovers every exponent.
private lemma exponent_eq (H : Independent h x y) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0)
    {d e : I →₀ ℕ}
    (eq : value B (algebraMap K L a) + ↑(weight (B := B) x d) =
          value B (algebraMap K L b) + ↑(weight (B := B) x e)) : d = e := by
  classical
  have bv (z : K) (hz : z ≠ 0) :
      value B (algebraMap K L z) = ↑(valueHom h (finiteValue A (Units.mk0 z hz))) := by
    change value B ↑(Units.map (algebraMap K L).toMonoidHom (Units.mk0 z hz)) = _
    rw [value_unit, show valueHom h _ = _ from valueMap_finiteValue h (Units.mk0 z hz)]
  rw [bv a ha, bv b hb, ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_eq_coe] at eq
  let R := ((TensorProduct.mk ℤ ℚ (Gamma B ⧸ (valueHom h).range)) 1).toAddMonoidHom.comp
    (QuotientAddGroup.mk' (valueHom h).range)
  have R0 (g : Gamma A) : R (valueHom h g) = 0 := by
    rw [AddMonoidHom.comp_apply, show QuotientAddGroup.mk' _ _ = 0 from
      (QuotientAddGroup.eq_zero_iff (N := (valueHom h).range) _).mpr ⟨g,rfl⟩, map_zero]
  let s := d.support ∪ e.support
  have Rs (m : I →₀ ℕ) (hm : m.support ⊆ s) :
      R (weight (B := B) x m) = ∑ i ∈ s, (m i : ℚ) • rationalize h (finiteValue B (x i)) := by
    rw [weight, Finsupp.sum_of_support_subset m hm _ (by simp), map_sum]
    simp only [map_nsmul, Nat.cast_smul_eq_nsmul]; rfl
  have er := congrArg R eq
  rw [map_add, map_add, R0, R0, zero_add, zero_add, Rs d Finset.subset_union_left,
    Rs e Finset.subset_union_right] at er
  ext i
  by_cases hi : i ∈ s
  · have hzero := linearIndependent_iff'.mp H.1 s (fun i => (d i : ℚ) - e i)
      (by simp only [sub_smul, Finset.sum_sub_distrib, er, sub_self]) i hi
    exact_mod_cast sub_eq_zero.mp hzero
  · simp [s] at hi
    exact hi.1.trans hi.2.symm

private def cost (_h : IsValuedEmbedding A B (algebraMap K L)) (x : I → Lˣ)
    (q : MvPolynomial I (MvPolynomial J K)) (d : I →₀ ℕ) :=
  value B (algebraMap K L (base A (q.coeff d))) + ↑(weight (B := B) x d)

private def term (x : I → Lˣ) (y : J → L) (q : MvPolynomial I (MvPolynomial J K))
    (d : I →₀ ℕ) := aeval y (q.coeff d) * monoX x d

private lemma expand (x : I → Lˣ) (y : J → L) (p : MvPolynomial (I ⊕ J) K) :
    let q := sumAlgEquiv K I J p
    aeval (family x y) p = ∑ d ∈ q.support, term x y q d := by
  let f := eval₂Hom (aeval y (R := K)).toRingHom (fun i => (x i : L))
  have he : (aeval (family x y) (R := K)).toRingHom =
      f.comp (sumAlgEquiv K I J).toRingEquiv.toRingHom := by
    apply ringHom_ext
    · intro r
      change aeval _ (C r) = f (sumAlgEquiv K I J (C r))
      rw [sumAlgEquiv_C_inl, aeval_C, eval₂Hom_C]; exact (aeval_C _ _).symm
    · intro a
      change aeval _ (X a) = f (sumAlgEquiv K I J (X a))
      cases a <;> simp [f, family]
  change (aeval (family x y) (R := K)).toRingHom p = _
  rw [he]
  exact eval₂_eq _ _ _

private lemma least (H : Independent h x y) {q : MvPolynomial I (MvPolynomial J K)}
    (hq : q ≠ 0) :
    ∃ d ∈ q.support, ∀ e ∈ q.support, e ≠ d → cost h x q d < cost h x q e := by
  obtain ⟨d,hd,hm⟩ := Finset.exists_min_image _ (cost h x q) (support_nonempty.mpr hq)
  exact ⟨d, hd, fun e he en => lt_of_le_of_ne (hm e he) fun eq =>
    en (exponent_eq H (base_ne A (mem_support_iff.mp he))
      (base_ne A (mem_support_iff.mp hd)) eq.symm)⟩

private lemma term_val (H : Independent h x y) {q : MvPolynomial I (MvPolynomial J K)}
    {d : I →₀ ℕ} (hd : d ∈ q.support) :
    value B (term x y q d) = cost h x q d := by
  rw [term, value_mul, inner_value H (mem_support_iff.mp hd), mono_val, cost]

private def scale (A : ValuationSubring K) (x : I → Lˣ)
    (q : MvPolynomial I (MvPolynomial J K)) (d : I →₀ ℕ) :=
  algebraMap K L (base A (q.coeff d)) * monoX x d

private lemma scale_ne (A : ValuationSubring K) (x : I → Lˣ)
    {q : MvPolynomial I (MvPolynomial J K)} {d : I →₀ ℕ} (hd : d ∈ q.support) :
    scale A x q d ≠ 0 :=
  mul_ne_zero (by simpa using base_ne A (mem_support_iff.mp hd)) (mono_ne x d)

private lemma scale_val (h : IsValuedEmbedding A B (algebraMap K L)) (x : I → Lˣ)
    (q : MvPolynomial I (MvPolynomial J K)) (d : I →₀ ℕ) :
    value B (scale A x q d) = cost h x q d := by
  rw [scale, value_mul, mono_val, cost]

-- After normalization only the unique least group contributes to the residue.
private lemma outer (h : IsValuedEmbedding A B (algebraMap K L)) (hy : ∀ j, y j ∈ B)
    {p : MvPolynomial (I ⊕ J) K} {q : MvPolynomial I (MvPolynomial J K)}
    (eq : sumAlgEquiv K I J p = q)
    {d : I →₀ ℕ} (hd : d ∈ q.support)
    (hm : ∀ e ∈ q.support, e ≠ d → cost h x q d < cost h x q e)
    (ht : ∀ e ∈ q.support, value B (term x y q e) = cost h x q e) :
    letI := (residueMap h).toAlgebra
    residue B (aeval (family x y) p / scale A x q d) =
      aeval (residue B ∘ y) (reduced A (q.coeff d) (base A (q.coeff d))) := by
  let := (residueMap h).toAlgebra
  have hn := scale_ne A x hd
  have hi (e) (he : e ∈ q.support) : term x y q e / scale A x q d ∈ B := by
    rw [← divides_iff_div_mem hn, divides_iff_value_le, scale_val h, ht e he]
    exact (eq_or_ne e d).elim (fun h => h ▸ le_rfl) fun ne => (hm e he ne).le
  have ex := expand x y p
  dsimp only at ex
  rw [eq] at ex
  rw [ex, div_eq_mul_inv, Finset.sum_mul]
  simp_rw [← div_eq_mul_inv]
  rw [red_sum _ _ hi,
    Finset.sum_eq_single_of_mem d hd]
  · change residue B (term x y q d / scale A x q d) = _
    rw [term, scale, mul_div_mul_right _ _ (mono_ne x d)]
    exact inner h hy _ _ (base_ne A (mem_support_iff.mp hd)) (idx_spec A (mem_support_iff.mp hd)).2
  · intro e he en
    by_contra hnz
    have e' := (unit_ratio (B := B) (a := term x y q e) hn).mp hnz
    rw [ht e he, scale_val h] at e'
    exact (hm e he en).ne e'.symm

private lemma eval_val (H : Independent h x y) {p : MvPolynomial (I ⊕ J) K}
    {q : MvPolynomial I (MvPolynomial J K)} (eq : sumAlgEquiv K I J p = q)
    {d : I →₀ ℕ} (hd : d ∈ q.support)
    (hm : ∀ e ∈ q.support, e ≠ d → cost h x q d < cost h x q e) :
    value B (aeval (family x y) p) = cost h x q d := by
  rw [← scale_val h, ← unit_ratio (scale_ne A x hd),
    outer h (y_mem H) eq hd hm (fun _ he => term_val H he)]
  exact inner_ne H (mem_support_iff.mp hd)

private lemma independent (H : Independent h x y) : AlgebraicIndependent K (family x y) := by
  apply algebraicIndependent_iff.mpr
  intro p e
  by_contra hp
  obtain ⟨d,hd,hm⟩ := least H (q := sumAlgEquiv K I J p) (by simpa)
  have ev := eval_val H rfl hd hm
  rw [e, value_zero, ← scale_val h] at ev
  exact scale_ne A x hd ((value_eq_top_iff _ _).mp ev.symm)

theorem formula : formulaType.{u,v,i,j} := by
  intro K _ L _ _ A B h I J x y H
  refine ⟨independent H, ?_⟩
  intro p hp q t
  obtain ⟨d,hd,hm⟩ := least H (q := q) (by simpa [q])
  refine ⟨d,hd,_,(idx_spec A (mem_support_iff.mp hd)).1,eval_val H rfl hd hm,?_⟩
  intro a ha b hb
  have le : cost h x q d ≤ cost h x q a :=
    (eq_or_ne a d).elim (fun e => e ▸ le_rfl) fun ne => (hm a ha ne).le
  apply le.trans
  apply add_le_add_left
  rw [← divides_iff_value_le, ← h, divides_iff_value_le]
  exact (idx_spec A (mem_support_iff.mp ha)).2 b hb

theorem inequality : inequalityType.{u,v} := by
  intro K _ L _ _ A B h
  let := (residueMap h).toAlgebra
  let f := rationalize h ∘ finiteValue B
  have sp : ⊤ ≤ Submodule.span ℚ (Set.range f) := by
    intro z hz
    clear hz
    induction z using TensorProduct.inductionOn with
    | add _ _ ha hb => exact Submodule.add_mem _ ha hb
    | tmul a b =>
      obtain ⟨g,rfl⟩ := QuotientAddGroup.mk'_surjective (valueHom h).range b
      obtain ⟨u,rfl⟩ := finiteValue_surjective B g
      have e := Submodule.smul_mem (Submodule.span ℚ (Set.range f)) a
        (Submodule.subset_span (Set.mem_range_self u))
      simp only [f, Function.comp_apply, rationalize, TensorProduct.smul_tmul', smul_eq_mul,
        mul_one] at e
      exact e
  let b := Module.Basis.ofSpan sp
  have ex := fun i => Module.Basis.ofSpan_subset sp (Set.mem_range_self i)
  choose x hx using ex
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis (Residue A) (Residue B)
  choose y hy using fun j : s => residue_surj B j.val
  have H : Independent h x y := by
    constructor
    · change LinearIndependent ℚ (f ∘ x)
      rw [show f ∘ x = ⇑b from funext hx]
      exact b.linearIndependent
    · rw [show residue B ∘ y = Subtype.val from funext hy]
      exact hs.1
  have le := (independent H).cardinalMk_le_trdeg
  rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id, hs.cardinalMk_eq_trdeg] at le
  have br := b.mk_eq_rank
  rw [Cardinal.lift_id, Cardinal.lift_id] at br
  rw [br] at le
  exact le

private def group (h : IsValuedEmbedding A B (algebraMap K L)) (x : I → Lˣ) :=
  (valueHom h).range ⊔ AddSubgroup.closure (Set.range (finiteValue B ∘ x))

private lemma poly_group (H : Independent h x y) {p : MvPolynomial (I ⊕ J) K} (hp : p ≠ 0) :
    ∃ g ∈ group h x, value B (aeval (family x y) p) = ↑g := by
  obtain ⟨d,hd,hm⟩ := least H (q := sumAlgEquiv K I J p) (by simpa)
  rw [eval_val H rfl hd hm, cost]
  let a := Units.mk0 _ (base_ne A (mem_support_iff.mp hd))
  have hv : value B (algebraMap K L a) = ↑(valueHom h (finiteValue A a)) := by
    change value B ↑(Units.map (algebraMap K L).toMonoidHom a) = _
    rw [value_unit, show valueHom h _ = _ from valueMap_finiteValue h a]
  refine ⟨valueHom h (finiteValue A a) + weight (B := B) x d, ?_, ?_⟩
  · apply AddSubgroup.mem_sup.mpr
    refine ⟨_,⟨_,rfl⟩,_,?_,rfl⟩
    unfold weight Finsupp.sum
    exact AddSubgroup.sum_mem _ fun i _ =>
      AddSubgroup.nsmul_mem _ (AddSubgroup.subset_closure (Set.mem_range_self i)) _
  · rw [WithTop.coe_add, ← hv]; rfl

private lemma group_forward (H : Independent h x y) (z : Lˣ)
    (hz : (z : L) ∈ IntermediateField.adjoin K (Set.range (family x y))) :
    finiteValue B z ∈ group h x := by
  obtain ⟨p,q,e⟩ := (IntermediateField.mem_adjoin_range_iff K _ _).mp hz
  obtain ⟨g,hg,vg⟩ := poly_group H (p := p) (fun hp => z.ne_zero (by simp [e,hp]))
  obtain ⟨t,ht,vt⟩ := poly_group H (p := q) (fun hq => z.ne_zero (by simp [e,hq]))
  have he := value_unit B z
  rw [e,value_div,vg,vt,← WithTop.LinearOrderedAddCommGroup.coe_sub,WithTop.coe_eq_coe] at he
  rw [← he]
  exact (group h x).sub_mem hg ht

private lemma group_reverse (h : IsValuedEmbedding A B (algebraMap K L)) (x : I → Lˣ)
    (y : J → L) {g : Gamma B} (hg : g ∈ group h x) :
    ∃ z : Lˣ, (z : L) ∈ IntermediateField.adjoin K (Set.range (family x y)) ∧ finiteValue B z = g := by
  let E := IntermediateField.adjoin K (Set.range (family x y))
  let P := fun g => ∃ z : Lˣ, (z : L) ∈ E ∧ finiteValue B z = g
  have add {a b} : P a → P b → P (a+b) := by
    rintro ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩
    exact ⟨u*v,mul_mem hu hv,finiteValue_mul B u v⟩
  obtain ⟨a,⟨b,rfl⟩,t,ht,rfl⟩ := AddSubgroup.mem_sup.mp hg
  apply add
  · obtain ⟨u,rfl⟩ := finiteValue_surjective A b
    exact ⟨Units.map (algebraMap K L).toMonoidHom u, E.algebraMap_mem _, (valueMap_finiteValue h u).symm⟩
  clear hg
  induction ht using AddSubgroup.closure_induction with
  | mem _ hi =>
    obtain ⟨i,rfl⟩ := hi
    exact ⟨x i,IntermediateField.subset_adjoin K _ (Set.mem_range_self (Sum.inl i)),rfl⟩
  | zero =>
    refine ⟨1,one_mem E,?_⟩
    exact WithTop.coe_eq_coe.mp ((value_unit B 1).symm.trans (value_one B))
  | add _ _ _ _ ha hb => exact add ha hb
  | neg _ _ ha =>
    obtain ⟨z,hz,rfl⟩ := ha
    refine ⟨z⁻¹,by rw [Units.val_inv_eq_inv_val]; exact E.inv_mem hz,?_⟩
    apply WithTop.coe_eq_coe.mp
    rw [← value_unit,Units.val_inv_eq_inv_val,value_inv,value_unit,
      WithTop.LinearOrderedAddCommGroup.coe_neg]

private lemma red_mul {a b : L} (ha : value B a = 0) (hb : value B b = 0) :
    residue B (a*b) = residue B a * residue B b :=
  ((residue_arithmetic B).2.2 ⟨a,(mem_iff_value_nonneg B _).mpr ha.ge⟩
    ⟨b,(mem_iff_value_nonneg B _).mpr hb.ge⟩).2.1

private lemma red_div {a b : L} (ha : value B a = 0) (hb : value B b = 0) :
    residue B (a/b) = residue B a / residue B b := by
  have bn : b ≠ 0 := fun e => by simp [e] at hb
  apply (eq_div_iff ((residue_ne_zero_iff B b).mpr hb)).mpr
  rw [← red_mul (by rw [value_div,ha,hb,sub_eq_add_neg,neg_zero,add_zero]) hb, div_mul_cancel₀ _ bn]

-- A unit fraction has equal leading exponents, so the monomial factors cancel.
private lemma res_forward (H : Independent h x y) {z : L}
    (hz : z ∈ IntermediateField.adjoin K (Set.range (family x y))) :
    letI := (residueMap h).toAlgebra
    residue B z ∈ IntermediateField.adjoin (Residue A) (Set.range (residue B ∘ y)) := by
  let := (residueMap h).toAlgebra
  let R := IntermediateField.adjoin (Residue A) (Set.range (residue B ∘ y))
  by_cases he : residue B z = 0
  · rw [he]; exact zero_mem _
  obtain ⟨p,q,rfl⟩ := (IntermediateField.mem_adjoin_range_iff K _ _).mp hz
  have hp : p ≠ 0 := fun e => he (by simp [e,(residue_arithmetic B).1])
  have hq : q ≠ 0 := fun e => he (by simp [e,(residue_arithmetic B).1])
  let P := sumAlgEquiv K I J p
  let Q := sumAlgEquiv K I J q
  obtain ⟨d,hd,dm⟩ := least H (q := P) (by simpa [P])
  obtain ⟨e,he',em⟩ := least H (q := Q) (by simpa [Q])
  have eq := (unit_ratio (B := B) (a := aeval (family x y) p)
    (b := aeval (family x y) q) (fun e => he (by simp [e,(residue_arithmetic B).1]))).mp he
  rw [eval_val H rfl hd dm,eval_val H rfl he' em] at eq
  have de := exponent_eq H (base_ne A (mem_support_iff.mp hd))
    (base_ne A (mem_support_iff.mp he')) eq
  subst e
  have aux (r : MvPolynomial (I ⊕ J) K) (T : MvPolynomial I (MvPolynomial J K))
      (et : sumAlgEquiv K I J r = T) (ht : d ∈ T.support)
      (tm : ∀ a ∈ T.support, a ≠ d → cost h x T d < cost h x T a) :
      value B (aeval (family x y) r / scale A x T d) = 0 ∧
      residue B (aeval (family x y) r / scale A x T d) ∈ R := by
    constructor
    · rw [← residue_ne_zero_iff,unit_ratio (scale_ne A x ht),scale_val h]
      exact eval_val H et ht tm
    · rw [outer h (y_mem H) et ht tm (fun _ ha => term_val H ha)]
      apply IntermediateField.algebra_adjoin_le_adjoin
      rw [Algebra.adjoin_range_eq_range_aeval]
      exact ⟨_,rfl⟩
  obtain ⟨vp,rp⟩ := aux p P rfl hd dm
  obtain ⟨vq,rq⟩ := aux q Q rfl he' em
  have vs : value B (scale A x P d / scale A x Q d) = 0 := by
    rw [← residue_ne_zero_iff,unit_ratio (scale_ne A x he'),scale_val h,scale_val h,eq]
  have rs : residue B (scale A x P d / scale A x Q d) ∈ R := by
    rw [scale,scale,mul_div_mul_right _ _ (mono_ne x d),← map_div₀,← residueMap_residue h]
    exact R.algebraMap_mem _
  have ident (a b : L) : a/b = (a/scale A x P d)/(b/scale A x Q d) *
      (scale A x P d / scale A x Q d) := by
    rw [div_div_div_comm, div_mul_cancel₀ _ (div_ne_zero (scale_ne A x hd) (scale_ne A x he'))]
  rw [ident,red_mul (by rw [value_div,vp,vq,sub_eq_add_neg,neg_zero,add_zero]) vs,red_div vp vq]
  exact mul_mem (R.div_mem rp rq) rs

private lemma lift_res {D F : Type*} [Field D] [Field F]
    (h : IsValuedEmbedding A B (algebraMap K L)) (y : J → L)
    (i : D →+* Residue B) (j : D →+* F) (τ : Residue B →+* F)
    (hb : ∀ a, ∃ r, i r = residueMap h a ∧ j r = τ (residueMap h a))
    (hy : ∀ l, ∃ r, i r = residue B (y l) ∧ j r = τ (residue B (y l))) :
    letI := (residueMap h).toAlgebra
    ∀ a ∈ IntermediateField.adjoin (Residue A) (Set.range (residue B ∘ y)),
      ∃ r, i r = a ∧ j r = τ a := by
  let := (residueMap h).toAlgebra
  intro a ha
  induction ha using IntermediateField.adjoin_induction with
  | mem _ he => obtain ⟨l,rfl⟩ := he; exact hy l
  | algebraMap a => exact hb a
  | add a b _ _ ha hb =>
    obtain ⟨r,rfl,hr⟩ := ha
    obtain ⟨s,rfl,hs⟩ := hb
    exact ⟨r+s,map_add _ _ _,by rw [map_add,hr,hs,map_add]⟩
  | mul a b _ _ ha hb =>
    obtain ⟨r,rfl,hr⟩ := ha
    obtain ⟨s,rfl,hs⟩ := hb
    exact ⟨r*s,map_mul _ _ _,by rw [map_mul,hr,hs,map_mul]⟩
  | inv a _ ha =>
    obtain ⟨r,rfl,hr⟩ := ha
    exact ⟨r⁻¹,map_inv₀ _ _,by rw [map_inv₀,hr,map_inv₀]⟩

lemma incl (B : ValuationSubring L) (E : IntermediateField K L) :
    IsValuedEmbedding (B.comap E.val.toRingHom) B E.val.toRingHom :=
  extends_iff_comap.mpr rfl

theorem sides : sidesType.{u,v,i,j} := by
  intro K _ L _ _ A B h I J x y H E
  let := (residueMap h).toAlgebra
  refine ⟨fun g => ⟨?_,group_reverse h x y⟩,Set.ext fun r => ⟨?_,?_⟩⟩
  · rintro ⟨z,hz,rfl⟩
    exact group_forward H z hz
  · rintro ⟨z,hz,rfl⟩
    exact res_forward H hz
  · intro hr
    let i := residueMap (incl B E)
    have hi (z : E) : i (residue (B.comap E.val.toRingHom) z) = residue B z :=
      residueMap_residue (incl B E) z
    obtain ⟨s,hs,_⟩ := lift_res h y i i (RingHom.id _) (by
      intro a
      obtain ⟨c,rfl⟩ := residue_surj A a
      rw [residueMap_residue]
      exact ⟨_,hi (algebraMap K E c),hi (algebraMap K E c)⟩) (by
      intro l
      let z : E := ⟨y l,IntermediateField.subset_adjoin K _ (Set.mem_range_self (Sum.inr l))⟩
      exact ⟨_,hi z,hi z⟩) r hr
    obtain ⟨z,rfl⟩ := residue_surj (B.comap E.val.toRingHom) s
    exact ⟨z,z.property,(hi z).symm.trans hs⟩

section Transport
variable {M : Type w} [Field M] [Algebra K M] {C : ValuationSubring M}
  {k : IsValuedEmbedding A C (algebraMap K M)}
  {σ : Gamma B →+ Gamma C} {τ : Residue B →+* Residue C}
  {x' : I → Mˣ} {y' : J → M}

private lemma base_val (hs : ∀ g, σ (valueMap h g) = valueMap k g) (a : K) :
    value C (algebraMap K M a) = WithTop.map σ (value B (algebraMap K L a)) := by
  rw [← (side_embeddings h).2.2.2.2.2.2.1, ← (side_embeddings k).2.2.2.2.2.2.1]
  cases value A a using WithTop.recTopCoe <;> simp [hs]

private lemma cost_map (hs : ∀ g, σ (valueMap h g) = valueMap k g)
    (hx : ∀ i, finiteValue C (x' i) = σ (finiteValue B (x i)))
    (q : MvPolynomial I (MvPolynomial J K)) (d : I →₀ ℕ) :
    cost k x' q d = WithTop.map σ (cost h x q d) := by
  simp only [cost,base_val hs,WithTop.map_add,WithTop.map_coe,weight,Finsupp.sum,
    map_sum,map_nsmul,hx]

-- The same least exponent works in the target, and its reduction is mapped by τ.
private lemma transport (H : Independent h x y) (sm : StrictMono σ)
    (hs : ∀ g, σ (valueMap h g) = valueMap k g)
    (ht : ∀ r, τ (residueMap h r) = residueMap k r)
    (hx : ∀ i, finiteValue C (x' i) = σ (finiteValue B (x i)))
    (hy : ∀ j, residue C (y' j) = τ (residue B (y j)))
    (p : MvPolynomial (I ⊕ J) K) :
    value C (aeval (family x' y') p) = WithTop.map σ (value B (aeval (family x y) p)) := by
  let := (residueMap h).toAlgebra
  let := (residueMap k).toAlgebra
  have ym (j : J) : y' j ∈ C := by
    apply (mem_iff_value_nonneg _ _).mpr
    exact ((residue_ne_zero_iff _ _).mp (by rw [hy,map_ne_zero_iff _ τ.injective]; exact H.2.ne_zero j)).ge
  have ec : (aeval (residue C ∘ y') (R := Residue A)).toRingHom =
      τ.comp (aeval (residue B ∘ y) (R := Residue A)).toRingHom := by
    apply ringHom_ext
    · intro a
      simp only [AlgHom.toRingHom_eq_coe, RingHom.comp_apply, AlgHom.coe_toRingHom, aeval_C]
      exact (ht a).symm
    · intro j
      simp [hy]
  have en (r : MvPolynomial J K) (hr : r ≠ 0) :
      aeval (residue C ∘ y') (reduced A r (base A r)) ≠ 0 := by
    change (aeval _ (R := Residue A)).toRingHom _ ≠ 0
    rw [ec,RingHom.comp_apply]
    exact (map_ne_zero_iff _ τ.injective).mpr (inner_ne H hr)
  by_cases hp : p = 0
  · simp [hp]
  let q := sumAlgEquiv K I J p
  obtain ⟨d,hd,hm⟩ := least H (q := q) (by simpa [q])
  have hm' (e) (he : e ∈ q.support) (ne : e ≠ d) : cost k x' q d < cost k x' q e := by
    rw [cost_map hs hx, cost_map hs hx]
    exact sm.withTop_map (hm e he ne)
  have tv (e) (he : e ∈ q.support) : value C (term x' y' q e) = cost k x' q e := by
    rw [term,value_mul,mono_val,cost]
    congr 1
    have hn := mem_support_iff.mp he
    apply (unit_ratio (by simpa using base_ne A hn)).mp
    rw [inner k ym _ _ (base_ne A hn) (idx_spec A hn).2]
    exact en _ hn
  rw [eval_val H rfl hd hm, ← cost_map hs hx, ← scale_val k,
    ← unit_ratio (scale_ne A x' hd), outer k ym rfl hd hm' tv]
  exact en _ (mem_support_iff.mp hd)

private lemma map_diff (σ : Gamma B →+ Gamma C) (a b : WithTop (Gamma B)) :
    WithTop.map σ (a-b) = WithTop.map σ a - WithTop.map σ b := by
  rw [sub_eq_add_neg,sub_eq_add_neg,WithTop.map_add]
  cases b using WithTop.recTopCoe with
  | top => simp
  | coe b => rw [← WithTop.LinearOrderedAddCommGroup.coe_neg, WithTop.map_coe,
      map_neg,WithTop.map_coe,WithTop.LinearOrderedAddCommGroup.coe_neg]

end Transport

theorem embedding : embeddingType.{u,v,w,i,j} := by
  intro K _ L _ _ A B h I J x y H M _ _ C k σ τ sm hs ht x' y' hx hy E
  have tr := transport H sm hs ht hx hy
  have ai := independent H
  have ai' : AlgebraicIndependent K (family x' y') := by
    apply algebraicIndependent_iff.mpr
    intro p hp
    apply algebraicIndependent_iff.mp ai
    rw [← value_eq_top_iff B, ← WithTop.map_eq_top_iff (f := ⇑σ), ← tr, hp, value_zero]
  let E' := IntermediateField.adjoin K (Set.range (family x' y'))
  let f : E →ₐ[K] M := E'.val.comp (ai'.aevalEquivField.toAlgHom.comp ai.reprField)
  have fe (z) : f (ai.aevalEquivField z) = (ai'.aevalEquivField z : M) := by
    change (ai'.aevalEquivField (ai.aevalEquivField.symm (ai.aevalEquivField z)) : M) = _
    rw [AlgEquiv.symm_apply_apply]
  have fg (a : I ⊕ J) :
      f ⟨family x y a, IntermediateField.subset_adjoin K _ (Set.mem_range_self a)⟩ =
        family x' y' a := by
    let z := algebraMap (MvPolynomial (I ⊕ J) K) (FractionRing (MvPolynomial (I ⊕ J) K)) (X a)
    have ez : (⟨family x y a, IntermediateField.subset_adjoin K _ (Set.mem_range_self a)⟩ : E) =
        ai.aevalEquivField z := by
      apply Subtype.ext
      rw [show (ai.aevalEquivField z : L) = _ from ai.aevalEquivField_algebraMap_apply_coe (X a),
        aeval_X]
    rw [ez,fe]
    exact (ai'.aevalEquivField_algebraMap_apply_coe (X a)).trans (aeval_X _ _)
  have fv (z : E) : value C (f z) = WithTop.map σ (value B z) := by
    obtain ⟨t,rfl⟩ := ai.aevalEquivField.surjective z
    rw [fe]
    obtain ⟨p,q,_,rfl⟩ := IsFractionRing.div_surjective (MvPolynomial (I ⊕ J) K) t
    rw [map_div₀,map_div₀,IntermediateField.coe_div,IntermediateField.coe_div,
      ai'.aevalEquivField_algebraMap_apply_coe, ai'.aevalEquivField_algebraMap_apply_coe,
      ai.aevalEquivField_algebraMap_apply_coe, ai.aevalEquivField_algebraMap_apply_coe,
      value_div,value_div,tr,tr,map_diff]
  refine ⟨f,fg,fv,?_⟩
  let D := B.comap E.val.toRingHom
  have vf : IsValuedEmbedding D C f.toRingHom := by
    intro a b
    rw [incl B E a b,divides_iff_value_le,divides_iff_value_le]
    change value B a ≤ value B b ↔ value C (f a) ≤ value C (f b)
    rw [fv,fv,sm.withTop_map.le_iff_le]
  let i := residueMap (incl B E)
  let j := residueMap vf
  have hi (z : E) : i (residue D z) = residue B z := residueMap_residue (incl B E) z
  have hj (z : E) : j (residue D z) = residue C (f z) := residueMap_residue vf z
  intro z
  obtain ⟨s,hi',hj'⟩ := lift_res h y i j τ (by
    intro a
    obtain ⟨c,rfl⟩ := residue_surj A a
    refine ⟨residue D (algebraMap K E c),?_,?_⟩
    · rw [hi,residueMap_residue]; rfl
    · rw [hj,f.commutes,ht,residueMap_residue]) (by
    intro l
    let t : E := ⟨y l,IntermediateField.subset_adjoin K _ (Set.mem_range_self (Sum.inr l))⟩
    exact ⟨_,hi t,(hj t).trans ((congrArg (residue C) (fg (Sum.inr l))).trans (hy l))⟩)
    _ (res_forward H z.property)
  rw [← hj, ← i.injective ((hi z).trans hi'.symm).symm]
  exact hj'

/-- Choose the lifts using surjectivity on each side. The two equalities compare
the induced maps with the given maps after restriction to the generated field. -/
theorem realize (H : Independent h x y)
    {M : Type w} [Field M] [Algebra K M] {C : ValuationSubring M}
    (k : IsValuedEmbedding A C (algebraMap K M))
    (σ : Gamma B →+ Gamma C) (τ : Residue B →+* Residue C)
    (sm : StrictMono σ) (hs : ∀ g, σ (valueMap h g) = valueMap k g)
    (ht : ∀ r, τ (residueMap h r) = residueMap k r) :
    let E := IntermediateField.adjoin K (Set.range (family x y))
    ∃ f : E →ₐ[K] M, ∃ hf : IsValuedEmbedding (B.comap E.val.toRingHom) C f.toRingHom,
      valueMap hf = σ ∘ valueMap (incl B E) ∧
      residueMap hf = τ.comp (residueMap (incl B E)) := by
  intro E
  choose x' hx using fun i => finiteValue_surjective C (σ (finiteValue B (x i)))
  choose y' hy using fun j => residue_surj C (τ (residue B (y j)))
  obtain ⟨f,_,fv,fr⟩ := embedding h x y H k σ τ sm hs ht x' y' hx hy
  have hf : IsValuedEmbedding (B.comap E.val.toRingHom) C f.toRingHom := by
    intro a b
    rw [incl B E a b,divides_iff_value_le,divides_iff_value_le]
    change value B a ≤ value B b ↔ value C (f a) ≤ value C (f b)
    rw [fv,fv,sm.withTop_map.le_iff_le]
  refine ⟨f,hf,?_,?_⟩
  · funext g
    obtain ⟨a,rfl⟩ := finiteValue_surjective (B.comap E.val.toRingHom) g
    apply WithTop.coe_eq_coe.mp
    rw [Function.comp_apply,valueMap_finiteValue,valueMap_finiteValue,
      ← value_unit, ← WithTop.map_coe, ← value_unit]
    exact fv a
  · apply RingHom.ext
    intro r
    obtain ⟨a,rfl⟩ := residue_surj (B.comap E.val.toRingHom) r
    rw [RingHom.comp_apply,residueMap_residue,residueMap_residue]
    exact fr a

end JointFoundations.FND03.Valued.Gauss
