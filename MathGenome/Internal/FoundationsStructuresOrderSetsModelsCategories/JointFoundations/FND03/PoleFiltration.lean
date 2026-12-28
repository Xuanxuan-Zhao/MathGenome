import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.PoleFiltration
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.SumFormula
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace JointFoundations.FND03.Valued
open Polynomial
open private count_local from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.SumFormula
universe u
variable {k R : Type u} [Field k] [Field R]

private theorem rat_ind [IsAlgClosed k] (P : RatFunc k → Prop)
    (hc : ∀ c : k, c ≠ 0 → P (RatFunc.C c))
    (hl : ∀ c : k, P (RatFunc.X - RatFunc.C c))
    (hm : ∀ x y, P x → P y → P (x * y))
    (hd : ∀ x y, P x → P y → P (x / y))
    (x : RatFunc k) (hx : x ≠ 0) : P x := by
  have aux (f : k[X]) : f ≠ 0 → P (algebraMap k[X] (RatFunc k) f) := by
    have hf := IsAlgClosed.splits f
    induction hf using Submonoid.closure_induction with
    | mem f hf =>
      rintro h
      rcases hf with (⟨c,rfl⟩ | ⟨c,rfl⟩)
      · rw [RatFunc.algebraMap_C]
        exact hc c (by rintro rfl; simp at h)
      · simpa [map_add, RatFunc.algebraMap_X, RatFunc.algebraMap_C] using hl (-c)
    | one => intro; simpa using hc 1 one_ne_zero
    | mul a b _ _ ha hb =>
      intro h
      rw [map_mul]
      exact hm _ _ (ha (left_ne_zero_of_mul h)) (hb (right_ne_zero_of_mul h))
  induction x using RatFunc.induction_on with
  | f a b hb =>
    exact hd _ _ (aux a (by rintro rfl; simp at hx)) (aux b hb)

private theorem constv [Algebra k R] (A : ValuationSubring R)
    (h : ∀ c : k, algebraMap k R c ∈ A) (c : k) (hc : c ≠ 0) :
    value A (algebraMap k R c) = 0 := by
  apply (isUnit_iff_value_zero A ⟨_,h c⟩).mp
  exact isUnit_iff_exists_inv.mpr ⟨⟨_,h c⁻¹⟩, Subtype.ext (by
    change algebraMap k R c * algebraMap k R c⁻¹ = 1
    rw [← map_mul, mul_inv_cancel₀ hc, map_one])⟩

private abbrev lin (c : k) := RatFunc.X - RatFunc.C c

private lemma lin_ne (c : k) : lin c ≠ 0 := by
  simpa [lin, RatFunc.algebraMap_X, RatFunc.algebraMap_C] using
    RatFunc.algebraMap_ne_zero (X_sub_C_ne_zero c)

private lemma inf_iff (A : ValuationSubring (RatFunc k)) :
    rationalCenter k A none ↔ value A RatFunc.X < 0 := by
  rw [rationalCenter, ← not_le, ← not_le (a := (0 : WithTop (Gamma A))),
    ← mem_iff_value_nonneg, A.valuation_le_one_iff]

private lemma fin_iff (A : ValuationSubring (RatFunc k)) (c : k) :
    rationalCenter k A (some c) ↔ 0 < value A (lin c) := by
  simp only [rationalCenter, lin, ← not_le, ← value_one A, value_le_iff, map_one]

private lemma inf_lin (A : ValuationSubring (RatFunc k))
    (h : ∀ c : k, algebraMap k (RatFunc k) c ∈ A)
    (ht : value A RatFunc.X < 0) (c : k) :
    value A (lin c) = value A RatFunc.X := by
  have le := (mem_iff_value_nonneg A _).mp (h c)
  exact (value_sub_eq_min A _ _ (ht.trans_le le).ne).trans (min_eq_left (ht.le.trans le))

private lemma fin_lin (A : ValuationSubring (RatFunc k))
    (h : ∀ c : k, algebraMap k (RatFunc k) c ∈ A)
    {a : k} (ha : 0 < value A (lin a)) {c : k} (hc : c ≠ a) :
    value A (lin c) = 0 := by
  have he : value A (RatFunc.C (c-a)) = 0 := constv A h _ (sub_ne_zero.mpr hc)
  rw [show lin c = lin a - RatFunc.C (c-a) by simp [lin,map_sub],
    value_sub_eq_min _ _ _ (by rw [he]; exact ha.ne'),
    he, min_eq_right ha.le]


variable [IsAlgClosed k]
private lemma center_exists (A : ValuationSubring (RatFunc k))
    (h : ∀ c : k, algebraMap k (RatFunc k) c ∈ A) (hn : ∃ x, x ∉ A) :
    ∃! c, rationalCenter k A c := by
  by_cases ht : value A RatFunc.X < 0
  · refine ⟨none,(inf_iff A).mpr ht,?_⟩
    rintro (_|a) ha
    · rfl
    · have hp := (fin_iff A a).mp ha
      rw [inf_lin A h ht] at hp
      exact (asymm hp ht).elim
  have ex : ∃ a, 0 < value A (lin a) := by
    by_contra! hh
    have hl (c : k) : value A (lin c) = 0 :=
      le_antisymm (hh c) ((mem_iff_value_nonneg A _).mp
        (A.sub_mem ((mem_iff_value_nonneg A _).mpr (le_of_not_gt ht)) (h c)))
    obtain ⟨x,hx⟩ := hn
    apply hx
    rw [mem_iff_value_nonneg]
    exact le_of_eq (rat_ind (fun y => value A y = 0) (constv A h) hl
      (fun a b ha hb => by rw [value_mul,ha,hb,zero_add])
      (fun a b ha hb => by rw [value_div,ha,hb,sub_zero])
      x (by rintro rfl; exact hx A.zero_mem)).symm
  obtain ⟨a,ha⟩ := ex
  refine ⟨some a,(fin_iff A a).mpr ha,?_⟩
  rintro (_|b) hb
  · exact (ht ((inf_iff A).mp hb)).elim
  · by_cases he : b = a
    · rw [he]
    · exact ((fin_iff A b |>.mp hb).ne (fin_lin A h ha he).symm).elim

open scoped Classical
private def exponentAt (b : Option k) (c : k) : ℤ :=
  match b with
  | none => -1
  | some a => if c = a then 1 else 0

omit [IsAlgClosed k] in
private lemma param (A : ValuationSubring (RatFunc k))
    (h : ∀ c : k, algebraMap k (RatFunc k) c ∈ A)
    {b : Option k} (hb : rationalCenter k A b) :
    ∃ g : Gamma A, 0 < g ∧ ∀ c : k, value A (lin c) = ↑(exponentAt b c • g) := by
  cases b with
  | none =>
    have ht := (inf_iff A).mp hb
    let u := Units.mk0 (RatFunc.X : RatFunc k) RatFunc.X_ne_zero
    have he : value A RatFunc.X = ↑(finiteValue A u) := value_unit A u
    rw [he, ← WithTop.coe_zero, WithTop.coe_lt_coe] at ht
    refine ⟨-finiteValue A u, neg_pos.mpr ht, fun c => ?_⟩
    rw [inf_lin A h ((inf_iff A).mp hb),he]
    simp [exponentAt]
  | some a =>
    have ha := (fin_iff A a).mp hb
    let u := Units.mk0 (lin a) (lin_ne a)
    have he : value A (lin a) = ↑(finiteValue A u) := value_unit A u
    refine ⟨finiteValue A u, by rwa [he, ← WithTop.coe_zero, WithTop.coe_lt_coe] at ha, fun c => ?_⟩
    by_cases hc : c = a
    · subst c; simpa [exponentAt] using he
    · simp [exponentAt,hc,fin_lin A h ha hc]

-- Compute the same integer exponent at both places by multiplicative induction.
private lemma combined (A B : ValuationSubring (RatFunc k))
    (h : ∀ c : k, algebraMap k (RatFunc k) c ∈ A)
    (j : ∀ c : k, algebraMap k (RatFunc k) c ∈ B)
    {b : Option k} (ha : rationalCenter k A b) (hb : rationalCenter k B b) :
    IsAddCyclic (Gamma A) ∧ A = B := by
  obtain ⟨g,hg,eg⟩ := param A h ha
  obtain ⟨d,hd,ed⟩ := param B j hb
  have aux (x : RatFunc k) (hx : x ≠ 0) :
      ∃ n : ℤ, value A x = ↑(n • g) ∧ value B x = ↑(n • d) := by
    refine rat_ind (fun y => ∃ n : ℤ, value A y = ↑(n • g) ∧ value B y = ↑(n • d))
      (fun c hc => ⟨0, by simpa using constv A h c hc, by simpa using constv B j c hc⟩)
      (fun c => ⟨_,eg c,ed c⟩) ?_ ?_ x hx
    · rintro a t ⟨n,hn,hn'⟩ ⟨m,hm,hm'⟩
      exact ⟨n+m, by rw [value_mul,hn,hm,add_zsmul,WithTop.coe_add],
        by rw [value_mul,hn',hm',add_zsmul,WithTop.coe_add]⟩
    · rintro a t ⟨n,hn,hn'⟩ ⟨m,hm,hm'⟩
      exact ⟨n-m, by rw [value_div,hn,hm,sub_zsmul,← sub_eq_add_neg,WithTop.LinearOrderedAddCommGroup.coe_sub],
        by rw [value_div,hn',hm',sub_zsmul,← sub_eq_add_neg,WithTop.LinearOrderedAddCommGroup.coe_sub]⟩
  constructor
  · refine ⟨g,fun a => ?_⟩
    obtain ⟨u,rfl⟩ := finiteValue_surjective A a
    obtain ⟨n,hn,_⟩ := aux u u.ne_zero
    rw [value_unit,WithTop.coe_eq_coe] at hn
    exact ⟨n,hn.symm⟩
  · ext x
    by_cases hx : x = 0
    · simp [hx]
    obtain ⟨n,hn,hm⟩ := aux x hx
    rw [mem_iff_value_nonneg,mem_iff_value_nonneg,hn,hm,← WithTop.coe_zero,
      ← WithTop.coe_zero,WithTop.coe_le_coe,WithTop.coe_le_coe]
    simpa using (zsmul_le_zsmul_iff_left (m := 0) (n := n) hg).trans
      (zsmul_le_zsmul_iff_left hd).symm

variable [Algebra k R]

-- The constants are integrally closed in R, so valuation rings separate them from x.
private lemma has_pole (x : R) (hx : x ∉ Set.range (algebraMap k R)) :
    ∃ A : FunctionPlace k R, x ∉ A.val := by
  let f := algebraMap k R
  let e := RingEquiv.ofBijective f.rangeRestrict ⟨fun _ _ h => f.injective (congrArg Subtype.val h),f.rangeRestrict_surjective⟩
  have : IsIntegrallyClosedIn f.range R := by
    apply Subring.isIntegrallyClosedIn_iff.mpr
    intro y hy
    have hcomp : f.comp e.symm.toRingHom =
        (RingHom.id R).comp (algebraMap f.range R) := by
      ext t
      exact congrArg Subtype.val (e.apply_symm_apply t)
    have hi : IsIntegral k y :=
      IsIntegral.map_of_comp_eq e.symm.toRingHom (RingHom.id R) hcomp hy
    obtain ⟨a,ha⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral
      (k := k) (K := integralClosure k R)).2 ⟨y,hi⟩
    exact ⟨a,congrArg Subtype.val ha⟩
  obtain ⟨V,hl,hn⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn
    (R := f.range) (x := x) hx
  exact ⟨⟨V,fun c => hl ⟨c,rfl⟩,x,hn⟩, hn⟩

private lemma nontriv (A : ValuationSubring R) (hn : ∃ x, x ∉ A) :
    Nontrivial (Gamma A) := by
  obtain ⟨x,hx⟩ := hn
  let u := Units.mk0 x (by rintro rfl; exact hx A.zero_mem)
  refine ⟨finiteValue A u,0,fun e => hx ?_⟩
  rw [mem_iff_value_nonneg,show value A x = ↑(finiteValue A u) from value_unit A u,e,
    WithTop.coe_zero]

-- Multiplication by the index embeds the extended group into the cyclic image.
private lemma discrete_over {K : Type u} [Field K] [Algebra K R] [FiniteDimensional K R]
    {A : ValuationSubring K} {B : ValuationSubring R}
    (h : IsValuedEmbedding A B (algebraMap K R)) (hn : ∃ x, x ∉ B)
    [IsAddCyclic (Gamma A)] : Nonempty (Gamma B ≃+o ℤ) := by
  let := nontriv B hn
  apply LinearOrderedAddCommGroup.isAddCyclic_iff_nonempty_equiv_int.mp
  let H := (valueHom h).range
  have : H.FiniteIndex := (fundamental_inequality h inferInstance).1
  have : IsAddCyclic H := isAddCyclic_of_surjective (valueHom h).rangeRestrict
    (valueHom h).rangeRestrict_surjective
  let f : Gamma B →+ H := (nsmulAddMonoidHom H.index).codRestrict H H.nsmul_index_mem
  exact isAddCyclic_of_injective f (fun a b he =>
    smul_right_injective (Gamma B) (AddSubgroup.FiniteIndex.index_ne_zero (H := H))
      (congrArg Subtype.val he))

variable [Algebra (RatFunc k) R] [IsScalarTower k (RatFunc k) R]
  [FiniteDimensional (RatFunc k) R]

omit [IsAlgClosed k] [FiniteDimensional (RatFunc k) R] in
private lemma below_const (A : FunctionPlace k R) (c : k) :
    algebraMap k (RatFunc k) c ∈ placeBelow k R A := by
  change algebraMap (RatFunc k) R (algebraMap k (RatFunc k) c) ∈ A.val
  rw [← IsScalarTower.algebraMap_apply]
  exact A.property.1 c

omit [IsAlgClosed k] [Algebra k R] [IsScalarTower k (RatFunc k) R] in
private lemma integral_coeff (V : ValuationSubring R) (x : R)
    (h : ∀ n, algebraMap (RatFunc k) R ((minpoly (RatFunc k) x).coeff n) ∈ V) :
    x ∈ V := by
  let p := minpoly (RatFunc k) x
  let q := p.map (algebraMap (RatFunc k) R)
  have hl : q ∈ lifts V.subtype := by
    apply (lifts_iff_coeff_lifts q).mpr
    intro n
    rw [show q = _ from rfl,coeff_map]
    exact ⟨⟨_, h n⟩,rfl⟩
  obtain ⟨r,hr,_,hm⟩ := lifts_and_degree_eq_and_monic hl
    ((minpoly.monic (Algebra.IsIntegral.isIntegral (R := RatFunc k) x)).map _)
  apply monic_root_mem V r x hm
  rw [← eval_map,hr,show q = _ from rfl,eval_map,← aeval_def]
  exact minpoly.aeval _ _

private lemma centers (A : FunctionPlace k R) :
    ∃! c, rationalCenter k (placeBelow k R A) c := by
  apply center_exists _ (below_const A)
  by_contra! h
  obtain ⟨x,hx⟩ := A.property.2
  exact hx (integral_coeff (k := k) A.val x (fun n => h _))

omit [FiniteDimensional (RatFunc k) R] in
private lemma same_center (c : Option k) (A B : FunctionPlace k R)
    (ha : rationalCenter k (placeBelow k R A) c)
    (hb : rationalCenter k (placeBelow k R B) c) :
    placeBelow k R A = placeBelow k R B :=
  (combined _ _ (below_const A) (below_const B) ha hb).2

private lemma discrete_place (A : FunctionPlace k R) :
    Nonempty (Gamma A.val ≃+o ℤ) := by
  obtain ⟨c,hc,_⟩ := centers A
  let := (combined _ _ (below_const A) (below_const A) hc hc).1
  exact discrete_over (A := placeBelow k R A) (extends_iff_comap.mpr rfl) A.property.2

private lemma finite_center (c : Option k) :
    {A : FunctionPlace k R | rationalCenter k (placeBelow k R A) c}.Finite := by
  let S := {A : FunctionPlace k R | rationalCenter k (placeBelow k R A) c}
  by_cases hs : S.Nonempty
  · obtain ⟨A,ha⟩ := hs
    let D := placeBelow k R A
    obtain ⟨W,hw⟩ := exists_extension D (algebraMap (RatFunc k) (AlgebraicClosure (RatFunc k)))
    obtain ⟨inst,_⟩ := count_local (M := R) hw
    let f : S → Prolongations D R := fun B =>
      ⟨B.val.val,extends_iff_comap.mpr (same_center c B.val A B.property ha)⟩
    exact Set.finite_coe_iff.mp (Finite.of_injective f
      (fun a b he => Subtype.ext (Subtype.ext (congrArg (fun p : Prolongations D R => p.val) he))))
  · change S.Finite
    rw [Set.not_nonempty_iff_eq_empty.mp hs]
    exact Set.finite_empty

-- Track both zeros and poles on the base so that division preserves finite support.
private lemma rat_support (x : RatFunc k) (hx : x ≠ 0) :
    {A : FunctionPlace k R | value (placeBelow k R A) x ≠ 0}.Finite := by
  refine rat_ind (fun y => {A : FunctionPlace k R | value (placeBelow k R A) y ≠ 0}.Finite)
    ?_ ?_ ?_ ?_ x hx
  · intro c hc
    exact Set.finite_empty.subset (fun A ha => (ha (constv _ (below_const A) c hc)).elim)
  · intro c
    apply ((finite_center (R := R) (k := k) none).union (finite_center (some c))).subset
    intro A ha
    obtain ⟨_|a,hb,_⟩ := centers A
    · exact Or.inl hb
    · by_cases e : c = a
      · subst c; exact Or.inr hb
      · exact (ha (fin_lin _ (below_const A) ((fin_iff _ a).mp hb) e)).elim
  · intro a b ha hb
    apply (ha.union hb).subset
    intro A h
    simp only [Set.mem_union,Set.mem_ofPred_eq,ne_eq] at *
    by_contra! he
    exact h (by rw [value_mul,he.1,he.2,zero_add])
  · intro a b ha hb
    apply (ha.union hb).subset
    intro A h
    simp only [Set.mem_union,Set.mem_ofPred_eq,ne_eq] at *
    by_contra! he
    exact h (by rw [value_div,he.1,he.2,sub_zero])

private lemma support_finite (x : R) :
    {A : FunctionPlace k R | x ∉ A.val}.Finite := by
  let p := minpoly (RatFunc k) x
  apply (p.support.finite_toSet.biUnion (fun n hn =>
    rat_support (R := R) (p.coeff n) (mem_support_iff.mp hn))).subset
  intro A ha
  by_contra h
  apply ha
  apply integral_coeff (k := k)
  intro n
  change p.coeff n ∈ placeBelow k R A
  by_cases hn : p.coeff n = 0
  · rw [hn]; exact (placeBelow k R A).zero_mem
  rw [mem_iff_value_nonneg]
  exact le_of_eq (not_not.mp (fun he => h (Set.mem_biUnion (mem_support_iff.mpr hn) he))).symm

section Filtration
variable (e : ∀ A : FunctionPlace k R, Gamma A.val ≃+o ℤ)

private def poleSpace (n : ℕ) : Submodule k R where
  carrier := {x | poleBound k R e n x}
  zero_mem' A := by simp
  add_mem' {x y} hx hy A :=
    (le_min (hx A) (hy A)).trans (value_add_ge A.val x y)
  smul_mem' c x hx A := by
    by_cases hc : c = 0
    · simp [hc]
    rw [Algebra.smul_def,value_mul,constv A.val A.property.1 c hc,zero_add]
    exact hx A

private def poleOrder (x : R) (A : FunctionPlace k R) : ℕ :=
  if h : x = 0 then 0 else (-(e A) (finiteValue A.val (Units.mk0 x h))).toNat

omit [IsAlgClosed k] [FiniteDimensional (RatFunc k) R] [IsScalarTower k (RatFunc k) R] [Algebra (RatFunc k) R] in
private lemma order_le (x : R) (A : FunctionPlace k R) (n : ℕ) :
    poleOrder e x A ≤ n ↔
      (↑((e A).symm (-(n : ℤ))) : WithTop (Gamma A.val)) ≤ value A.val x := by
  by_cases hx : x = 0
  · simp [hx,poleOrder]
  simp only [poleOrder,dite_eq_right hx,value,WithTop.coe_le_coe,Int.toNat_le]
  rw [← map_le_map_iff (e A),(e A).apply_symm_apply]
  omega

omit [IsAlgClosed k] [FiniteDimensional (RatFunc k) R] [IsScalarTower k (RatFunc k) R] [Algebra (RatFunc k) R] in
private lemma order_pow (x : R) (A : FunctionPlace k R) (p : ℕ) (hp : 0 < p) :
    poleOrder e (x ^ p) A = p * poleOrder e x A := by
  by_cases hx : x = 0
  · simp [hx,poleOrder,zero_pow hp.ne']
  let u := Units.mk0 x hx
  have he : Units.mk0 (x ^ p) (pow_ne_zero p hx) = u ^ p := Units.ext rfl
  simp only [poleOrder,dite_eq_right hx,dite_eq_right (pow_ne_zero p hx),he,finiteValue_pow,map_nsmul]
  change (- (p • (e A) (finiteValue A.val u))).toNat =
    p * (-(e A) (finiteValue A.val u)).toNat
  rw [nsmul_eq_mul,← mul_neg]
  by_cases h : 0 ≤ -(e A) (finiteValue A.val u)
  · rw [Int.toNat_mul (by omega) h,Int.toNat_natCast]
  · rw [Int.toNat_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by omega) (le_of_not_ge h)),
      Int.toNat_of_nonpos (le_of_not_ge h),mul_zero]

private def maxPole (x : R) :=
  (support_finite (k := k) x).toFinset.sup (poleOrder e x)

private lemma max_le (x : R) (n : ℕ) :
    maxPole e x ≤ n ↔ ∀ A, poleOrder e x A ≤ n := by
  rw [maxPole,Finset.sup_le_iff]
  refine ⟨fun h A => ?_,fun h A _ => h A⟩
  by_cases ha : x ∈ A.val
  · apply le_trans _ (Nat.zero_le n)
    rw [order_le]
    simpa using (mem_iff_value_nonneg A.val x).mp ha
  · exact h A (((support_finite (k := k) x).mem_toFinset).mpr ha)

private lemma max_pow (x : R) (p : ℕ) (hp : 0 < p) :
    maxPole e (x ^ p) = p * maxPole e x := by
  apply le_antisymm
  · rw [max_le]
    intro A
    rw [order_pow e x A p hp]
    exact Nat.mul_le_mul_left _ ((max_le e x _).mp le_rfl A)
  · rw [mul_comm,← Nat.le_div_iff_mul_le hp,max_le]
    intro A
    rw [Nat.le_div_iff_mul_le hp,mul_comm,← order_pow e x A p hp]
    exact (max_le e (x ^ p) _).mp le_rfl A

private lemma space_iff (n : ℕ) (x : R) : x ∈ poleSpace e n ↔ maxPole e x ≤ n := by
  rw [max_le]
  exact forall_congr' fun A => (order_le e x A n).symm
end Filtration

theorem pole_filtration : Laws.pole_filtration.{u} := by
  intro k R _ _ _ p hp _ _ _ _ _ _
  refine ⟨centers,same_center,finite_center,support_finite,has_pole,?_⟩
  let e := fun A : FunctionPlace k R => Classical.choice (discrete_place A)
  refine ⟨e,poleSpace e,maxPole e,fun _ _ => Iff.rfl,?_,?_,?_,space_iff e,
    fun x => max_pow e x p hp.out.pos⟩
  · intro a b hab x hx
    exact (space_iff e b x).mpr (((space_iff e a x).mp hx).trans hab)
  · intro x
    exact ⟨_,(space_iff e _ x).mpr le_rfl⟩
  · intro x
    change poleBound k R e 0 x ↔ _
    simp only [poleBound,Nat.cast_zero,neg_zero,map_zero,WithTop.coe_zero,
      ← mem_iff_value_nonneg]
    constructor
    · intro h
      by_contra hn
      obtain ⟨A,ha⟩ := has_pole x hn
      exact ha (h A)
    · rintro ⟨c,rfl⟩ A
      exact A.property.1 c
end JointFoundations.FND03.Valued
