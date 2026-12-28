import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.KummerReduce
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.LowPowers
import Mathlib.FieldTheory.KummerPolynomial

noncomputable section
namespace JointFoundations.FND03.Valued
open private vp high principal nonzero divPos from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.KummerPrecision
open private row_value from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Fundamental
open private leading from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.ValueDensity
open Polynomial Submodule
universe u v w
variable {K : Type u} [Field K] {F : Type v} [Field F] [Algebra K F]
  {A : ValuationSubring K} {B : ValuationSubring F}
  {i : IsValuedEmbedding A B (algebraMap K F)} {p : ℕ} {t C : F}

namespace KummerReduction
variable {W : Submodule K F} {x y : F}
private def Movable (B : ValuationSubring F) (p : ℕ) (W : Submodule K F) (x : F) :=
  ∀ r : F, value B (p : F) < value B r →
    ∃ z : F, z ≠ 0 ∧ ∃ y ∈ W, value B (p : F) < value B y ∧
      1+r+x = z^p * (1+r+y)

private lemma stay (hx : x ∈ W) (hv : value B (p : F) < value B x) :
    Movable B p W x := fun _ _ => ⟨1,one_ne_zero,x,hx,hv,by simp⟩

private lemma combine (hx : Movable B p W x) (hy : Movable B p W y)
    (vy : value B (p : F) < value B y) : Movable B p W (x+y) := by
  intro r hr
  obtain ⟨a,ha,u,hu,vu,ea⟩ := hx (r+y) (high B hr vy)
  obtain ⟨b,hb,v,hv,vv,eb⟩ := hy (r+u) (high B hr vu)
  refine ⟨a*b,mul_ne_zero ha hb,u+v,W.add_mem hu hv,high B vu vv,?_⟩
  rw [mul_pow, mul_assoc, ← add_assoc (1+r) u v,
    add_assoc 1 r u, ← eb, show 1+(r+u)+y = 1+(r+y)+u by ring, ← ea]
  ring

variable [CharZero F] [CharP (Residue B) p]
private lemma descend (hp : p.Prime) (hh : Henselian B) (hc : C^(p-1) = -(p : F))
    (hv : value B (p : F) < value B (x^p))
    (h : value B (p : F) < value B (-(p : F)*x) → Movable B p W (-(p : F)*x)) :
    Movable B p W (x^p) := by
  intro r hr
  obtain ⟨vl,_,_,_,z,hz,e⟩ :=
    (kummerPrecision B p hp hh C hc).2.2.2.2.2 x r hv hr
  obtain ⟨a,ha,y,hy,vy,ea⟩ := h vl r hr
  refine ⟨z*a,mul_ne_zero hz ha,y,hy,vy,?_⟩
  rw [e, sub_eq_add_neg, ← neg_mul, ea, mul_pow, mul_assoc]

private lemma constant [IsAlgClosed K] (hp : p.Prime) (hh : Henselian B)
    (hc : C^(p-1) = -(p : F)) (c : K)
    (hv : value B (p : F) < value B (algebraMap K F c)) :
    Movable B p W (algebraMap K F c) := by
  intro r hr
  obtain ⟨⟨hl,_,ht⟩,_,_,_,eq,_⟩ := kummerPrecision B p hp hh C hc
  let a := algebraMap K F c
  have va := hl.trans hv
  have vr := hl.trans hr
  have hprod : value B (C^p) < value B (a*r) := by
    rw [value_mul]
    exact ht.trans_lt (WithTop.add_lt_add hv hr)
  have e : 1+(r+a+a*r) = (1+a)*(1+r) := by ring
  obtain ⟨z,hz,ez⟩ := eq (r+a) (r+a+a*r) (high B vr va)
    (high B (high B vr va) (by rw [value_mul]; simpa using WithTop.add_lt_add va vr))
    (by rw [← sub_sub, sub_self, zero_sub, value_neg]; exact hprod)
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq (1+c) hp.pos
  have eb : (algebraMap K F b)^p = 1+a := by rw [← map_pow,hb,map_add,map_one]
  have bn : algebraMap K F b ≠ 0 := by
    intro h
    rw [h,zero_pow hp.ne_zero] at eb
    exact nonzero B (principal B va) eb.symm
  refine ⟨z*algebraMap K F b,mul_ne_zero hz bn,0,W.zero_mem,?_,?_⟩
  · simpa using lt_top_iff_ne_top.mpr (mt (value_eq_top_iff B (p : F)).mp
      (Nat.cast_ne_zero.mpr hp.ne_zero))
  rw [add_zero,mul_pow,eb,mul_assoc,← e,← ez,add_assoc]

omit [CharP (Residue B) p] in
private lemma splitList (hp : p.Prime) (L : List F)
    (h : ∀ x ∈ L, 0 < value B x ∧
      (x ∈ W ∨ (value B (p : F) < value B x ∧ Movable B p W x))) :
    ∃ r ∈ W, 0 < value B r ∧ ∃ y : F, value B (p : F) < value B y ∧
      Movable B p W y ∧ L.sum = r+y := by
  induction L with
  | nil =>
    have hz : value B (p : F) < value B 0 := by simp [lt_top_iff_ne_top,value_eq_top_iff,hp.ne_zero]
    exact ⟨0,W.zero_mem,by simp,0,hz,stay W.zero_mem hz,by simp⟩
  | cons x L ih =>
    obtain ⟨r,hr,vr,y,vy,hy,e⟩ := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    obtain ⟨vx,hx⟩ := h x (by simp)
    rw [List.sum_cons,e]
    rcases hx with hx|⟨v,m⟩
    · exact ⟨x+r,W.add_mem hx hr,high B vx vr,y,vy,hy,(add_assoc ..).symm⟩
    exact ⟨r,hr,vr,x+y,high B v vy,combine m hy vy,add_left_comm ..⟩

private def Reduced (B : ValuationSubring F) (p : ℕ) (C : F) (W : Submodule K F)
    (a : F) : Prop :=
  ∃ z : F, z ≠ 0 ∧ (a = z^p ∨ ∃ b : F, a = z^p * (1+b) ∧
    0 < value B b ∧ value B b ≤ value B (C^p) ∧
    ∃ r ∈ W, value B b < value B (b-r))

private lemma reduce (hp : p.Prime) (hh : Henselian B) (hc : C^(p-1) = -(p : F))
    {T : Set F} (low : LowReduction B p T)
    (good : ∀ x ∈ T, x ∈ W ∨ PowerTerm T p x)
    (move : ∀ x ∈ T, value B (p : F) < value B x → Movable B p W x)
    (b : F) (hb : 0 < value B b) : Reduced B p C W (1+b) := by
  obtain ⟨z,L,hz,e,hL⟩ := low.2 C hc b hb
  obtain ⟨r,hr,vr,y,vy,hy,es⟩ := splitList (W := W) (B := B) hp L (by
    intro x hx
    obtain ⟨ht,v,g⟩ := hL x hx
    exact ⟨v,(good x ht).imp_right fun h => ⟨g h,move x ht (g h)⟩⟩)
  obtain ⟨⟨hl,_,_⟩,_,_,triv,_,_⟩ := kummerPrecision B p hp hh C hc
  have ht : value B (C^p) < ⊤ := by
    have hn : C ≠ 0 := by
      intro h
      rw [h,zero_pow (Nat.sub_ne_zero_of_lt hp.one_lt)] at hc
      simp [hp.ne_zero] at hc
    exact lt_top_iff_ne_top.mpr (mt (value_eq_top_iff B _).mp (pow_ne_zero p hn))
  suffices ∃ a : F, a ≠ 0 ∧ ∃ d : F, 1+b = a^p*(1+d) ∧ 0 < value B d ∧
      (d ∈ W ∨ ∃ u ∈ W, value B d < value B (d-u)) by
    obtain ⟨a,ha,d,ed,vd,hd⟩ := this
    rcases lt_or_ge (value B (C^p)) (value B d) with lt|le
    · obtain ⟨w,hw,ew⟩ := triv d lt
      exact ⟨a*w,mul_ne_zero ha hw,Or.inl (by rw [ed,mul_pow,ew])⟩
    refine ⟨a,ha,Or.inr ⟨d,ed,vd,le,hd.elim (fun h => ⟨d,h,?_⟩) id⟩⟩
    simpa using le.trans_lt ht
  rw [es] at e
  rcases lt_or_ge (value B (p : F)) (value B r) with v|v
  · obtain ⟨w,hw,u,hu,vu,ew⟩ := hy r v
    exact ⟨z*w,mul_ne_zero hz hw,r+u,by rw [e,← add_assoc,ew,mul_pow,mul_assoc,add_assoc],
      high B vr (hl.trans vu),Or.inl (W.add_mem hr hu)⟩
  refine ⟨z,hz,r+y,e,high B vr (hl.trans vy),Or.inr ⟨r,hr,?_⟩⟩
  rw [add_sub_cancel_left,value_add_eq_min B _ _ (v.trans_lt vy).ne,min_eq_left (v.trans vy.le)]
  exact v.trans_lt vy

private lemma chain [IsAlgClosed K] (hp : p.Prime) (hh : Henselian B)
    (hc : C^(p-1) = -(p : F)) (hx : x ∈ W) (n : ℕ) (a : K)
    (hv : value B (p : F) < value B (a • x^(p^n))) :
    Movable B p W (a • x^(p^n)) := by
  induction n generalizing a with
  | zero => exact stay (W.smul_mem a (by simpa using hx)) hv
  | succ n ih =>
    obtain ⟨b,rfl⟩ := IsAlgClosed.exists_pow_nat_eq a hp.pos
    rw [pow_succ,pow_mul,← smul_pow] at hv ⊢
    apply descend hp hh hc hv
    rw [show -(p : F)*(b • x^(p^n)) = (-(p : K)*b) • x^(p^n) by
      simp [Algebra.smul_def,mul_assoc]]
    exact ih _

end KummerReduction

set_option maxHeartbeats 800000
theorem kummerTests : Laws.kummerTests.{v,w} := by
  intro F _ L _ _ B D j p hp _ hd a ha z hz
  let : Fact p.Prime := ⟨hp⟩
  have := Module.finite_of_finrank_pos (hd.symm ▸ hp.pos : 0 < Module.finrank F L)
  obtain ⟨hi,hf,bound⟩ := fundamental_inequality j this
  rw [hd] at bound
  let := (residueMap j).toAlgebra
  have ep : 0 < ramificationIndex j :=
    Nat.pos_of_ne_zero AddSubgroup.FiniteIndex.index_ne_zero
  have fp : 0 < residueDegree j := Module.finrank_pos
  have zn : z ≠ 0 := by
    intro e
    rw [e,zero_pow hp.ne_zero] at hz
    exact ha ((map_eq_zero_iff _ (algebraMap F L).injective).mp hz.symm)
  let g := finiteValue D (Units.mk0 z zn)
  let d := finiteValue B (Units.mk0 a ha)
  have eq : p • g = valueHom j d := by
    apply WithTop.coe_injective
    rw [WithTop.coe_nsmul]
    change p • (↑(finiteValue D (Units.mk0 z zn)) : WithTop (Gamma D)) =
      ↑(valueMap j (finiteValue B (Units.mk0 a ha)))
    rw [← value_unit, ← vp, valueMap_finiteValue, ← value_unit]
    exact congrArg (value D) hz
  constructor
  · intro h
    let q : Gamma D ⧸ (valueHom j).range := g
    have hq : p • q = 0 := by
      rw [show q = QuotientAddGroup.mk g from rfl, ← QuotientAddGroup.mk_nsmul,
        QuotientAddGroup.eq_zero_iff]
      exact ⟨d,eq.symm⟩
    have nq : q ≠ 0 := by
      intro e
      obtain ⟨r,er⟩ := (QuotientAddGroup.eq_zero_iff (N := (valueHom j).range) g).mp e
      obtain ⟨u,rfl⟩ := finiteValue_surjective B r
      have eu : p • finiteValue B u = d := by
        apply (side_embeddings j).1
        change valueHom j _ = valueHom j _
        rw [map_nsmul,er,eq]
      apply h
      refine ⟨u,?_⟩
      rw [vp,value_unit,← WithTop.coe_nsmul,eu]
      exact (value_unit B (Units.mk0 a ha)).symm
    have dv : p ∣ ramificationIndex j := by
      rw [← addOrderOf_eq_prime hq nq]
      exact addOrderOf_dvd_natCard q
    exact le_antisymm ((Nat.le_mul_of_pos_right _ fp).trans bound) (Nat.le_of_dvd ep dv)
  intro va h
  have dz : d = 0 := WithTop.coe_injective ((value_unit B (Units.mk0 a ha)).symm.trans va)
  rw [dz,map_zero] at eq
  have gz : g = 0 := (smul_eq_zero.mp eq).resolve_left hp.ne_zero
  have vz : value D z = 0 := (value_unit D (Units.mk0 z zn)).trans (congrArg (fun x : Gamma D => (x : WithTop (Gamma D))) gz)
  let y : D := ⟨z,(mem_iff_value_nonneg D _).mpr vz.ge⟩
  have ey : IsLocalRing.residue D y ^ p = algebraMap (Residue B) (Residue D) (residue B a) := by
    rw [← map_pow,← residue_integral]
    change residue D (z^p) = residueMap j _
    rw [hz,residueMap_residue]
  have ir := X_pow_sub_C_irreducible_of_prime hp (a := residue B a) (fun x ex => h ⟨x,ex⟩)
  have em := minpoly.eq_of_irreducible_of_monic (x := IsLocalRing.residue D y)
    ir (by simp [ey]) (monic_X_pow_sub_C _ hp.ne_zero)
  have le := minpoly.natDegree_le (A := Residue B) (IsLocalRing.residue D y)
  rw [← em,natDegree_X_pow_sub_C] at le
  exact le_antisymm ((Nat.le_mul_of_pos_left _ ep).trans bound) le

namespace KummerReduction
private lemma close {b r : F} (h : value B b < value B (b-r)) :
    value B b = value B r ∧ r ≠ 0 := by
  have e := value_sub_eq_min B b (b-r) h.ne
  rw [sub_sub_cancel,min_eq_left h.le] at e
  exact ⟨e.symm,mt (value_eq_top_iff B _).mpr (e ▸ h.ne_top)⟩

private def Laurent (K : Type u) [Field K] [Algebra K F] (p : ℕ) (t : F) :=
  span K (Set.range fun n : {n : ℤ // ¬ (p : ℤ) ∣ n} => t^n.val)

private lemma laurentInitial (h : ValueCoordinate i p t) {b r : F}
    (hr : r ∈ Laurent K p t) (e : value B b < value B (b-r)) :
    ∃ (n : ℤ) (c : K), ¬ (p : ℤ) ∣ n ∧
      value B b = value B (algebraMap K F c * t^n) ∧
      value B b < value B (b - algebraMap K F c * t^n) := by
  obtain ⟨ev,rn⟩ := close e
  obtain ⟨d,ed⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hr
  let f := Function.Embedding.subtype (fun n : ℤ => ¬ (p : ℤ) ∣ n)
  let c := d.embDomain f
  have ec : (c.sum fun j a => algebraMap K F a * t^j) = r := by
    unfold c
    rw [Finsupp.sum_embDomain]
    simpa only [Algebra.smul_def] using! ed
  have cn : c ≠ 0 := by intro z; simp [z,rn.symm] at ec
  obtain ⟨n,hn,he,_⟩ := leading h c cn
  have nd : ¬ (p : ℤ) ∣ n := by
    rw [show c = d.embDomain f from rfl,Finsupp.support_embDomain] at hn
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hn
    exact j.property
  let y := algebraMap K F (c n)*t^n
  change B.valuation ((c.sum fun j a => algebraMap K F a * t^j)-y) < B.valuation y at he
  rw [ec] at he
  have hy : value B y < value B (r-y) := by rw [← not_le,value_le_iff]; exact he.not_ge
  have er := value_add_eq_min B (r-y) y hy.ne'
  rw [sub_add_cancel,min_eq_right hy.le] at er
  refine ⟨n,c n,nd,ev.trans er,?_⟩
  simpa only [sub_add_sub_cancel] using high B e ((ev.trans er).symm ▸ hy :
    value B b < value B (r-y))

variable [CharZero F]
private lemma laurentReduce (h : ValueCoordinate i p t)
    (hc : C^(p-1) = -(p : F)) (b : F) (hb : 0 < value B b) :
    Reduced B p C (Laurent K p t) (1+b) := by
  obtain ⟨hp,hch,hk,hh,_⟩ := h.1
  have mem (n : ℤ) (hn : ¬ (p : ℤ) ∣ n) : t^n ∈ Laurent K p t :=
    subset_span ⟨⟨n,hn⟩,rfl⟩
  refine reduce hp hh hc ((lowPowers i p t).1 h) ?_ ?_ b hb
  · rintro _ ⟨n,a,rfl⟩
    by_cases hn : (p : ℤ) ∣ n
    · obtain ⟨m,rfl⟩ := hn
      obtain ⟨c,rfl⟩ := IsAlgClosed.exists_pow_nat_eq a hp.pos
      exact Or.inr ⟨_,⟨m,c,rfl⟩,by rw [mul_pow,map_pow,mul_comm (p : ℤ),zpow_mul,zpow_natCast]⟩
    rw [← Algebra.smul_def]
    exact Or.inl ((Laurent K p t).smul_mem a (mem n hn))
  rintro _ ⟨n,a,rfl⟩
  by_cases hn : n = 0
  · rw [hn,zpow_zero,mul_one]
    exact constant hp hh hc a
  have hm : FiniteMultiplicity (p : ℤ) n :=
    Int.finiteMultiplicity_iff.mpr ⟨by simpa using hp.ne_one,hn⟩
  obtain ⟨m,e,nd⟩ := hm.exists_eq_pow_mul_and_not_dvd
  rw [e,mul_comm _ m,zpow_mul,← Nat.cast_pow,zpow_natCast]
  rw [← Algebra.smul_def]
  exact chain hp hh hc (mem m nd) _ a

omit [CharZero F] in
private lemma divZero {a b : F} (ha : a ≠ 0) (e : value B b = value B a) :
    value B (b/a) = 0 := by
  obtain ⟨g,hg⟩ := WithTop.ne_top_iff_exists.mp (mt (value_eq_top_iff B a).mp ha)
  rw [div_eq_mul_inv,value_mul,value_inv,e,← hg,
    ← WithTop.LinearOrderedAddCommGroup.coe_neg,← WithTop.coe_add,add_neg_cancel,WithTop.coe_zero]

omit [CharZero F] in
private lemma resClose {b r a : F} (ha : a ≠ 0) (v : value B r = value B a)
    (e : value B b < value B (b-r)) :
    residue B (b/a) = residue B (r/a) := by
  have w := (close e).1.trans v
  let x : B := ⟨b/a,(mem_iff_value_nonneg B _).mpr (divZero ha w).ge⟩
  let y : B := ⟨r/a,(mem_iff_value_nonneg B _).mpr (divZero ha v).ge⟩
  apply (residue_eq_iff B x y).mpr
  change 0 < value B (b/a-r/a)
  rw [← sub_div]
  exact divPos B ha (w ▸ e)

private def heads (S : Set (Residue B)) (p : ℕ) :=
  S \ (insert 1 ((fun x : Residue B => x^p) '' S))

variable {S : Set (Residue B)} {l : Residue B → F}

omit [CharZero F] in
private lemma residueInitial (hS : ChainBasis i p S)
    (hl : ∀ x ∈ S, l x ∈ B ∧ residue B (l x) = x ∧ l (x^p) = l x ^ p)
    {b r : F} (hr : r ∈ span K (l '' heads S p))
    (e : value B b < value B (b-r)) :
    ∃ c : K, value B b = value B (algebraMap K F c) ∧
      ¬ ∃ x : Residue B, x^p = residue B (b / algebraMap K F c) := by
  classical
  let := (residueMap i).toAlgebra
  obtain ⟨ev,rn⟩ := close e
  let H := heads S p
  rw [Set.image_eq_range] at hr
  obtain ⟨c,hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hr
  have ne : c ≠ 0 := by intro z; simp [z,rn.symm] at hc
  obtain ⟨m,hm,hmn⟩ := c.support.exists_min_image (fun j => value A (c j))
    (Finsupp.support_nonempty_iff.mpr ne)
  have hd : ∀ j ∈ c.support, Divides A (c m) (c j) :=
    fun j hj => (value_le_iff A _ _).mp (hmn j hj)
  have cn := Finsupp.mem_support_iff.mp hm
  have an : algebraMap K F (c m) ≠ 0 := by simp [cn]
  let y : c.support → B := fun j => ⟨l j.val,(hl _ j.val.property.1).1⟩
  have hy (j : c.support) : IsLocalRing.residue B (y j) = (j.val.val : Residue B) :=
    (residue_integral B _).symm.trans (hl _ j.val.property.1).2.1
  have lin : LinearIndependent (Residue A) (fun j => IsLocalRing.residue B (y j)) := by
    simp only [hy]
    exact (hS.2.1.mono (show H ⊆ S from fun _ h => h.1)).comp
      (fun j : c.support => j.val) Subtype.val_injective
  have sum : (∑ j : c.support, algebraMap K F (c j.val) * (y j : F)) = r := by
    unfold Finsupp.sum at hc
    rw [← Finset.sum_attach] at hc
    simp only [Algebra.smul_def] at hc
    exact hc
  have v := row_value i y lin (fun j => c j.val) ⟨m,hm⟩ (fun j => hd _ j.property)
  rw [sum] at v
  refine ⟨c m,ev.trans v,?_⟩
  rw [resClose an v e]
  rintro ⟨x,hx⟩
  let d : c.support → A := fun j => ⟨c j.val / c m,(divides_iff_div_mem cn).mp (hd _ j.property)⟩
  let z : B := ∑ j, integralMap i (d j) * y j
  have ez : r/algebraMap K F (c m) = (z : F) := by
    rw [← sum,div_eq_mul_inv,Finset.sum_mul]
    change _ = B.subtype (∑ j, integralMap i (d j) * y j)
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_mul]
    change _ = algebraMap K F (c j.val / c m) * (y j : F)
    rw [map_div₀,div_mul_eq_mul_div,div_eq_mul_inv]
  have mem : residue B (r/algebraMap K F (c m)) ∈ span (Residue A) H := by
    rw [ez,residue_integral]
    simp only [z,map_sum,map_mul,hy]
    apply Submodule.sum_mem
    intro j _
    have h := (span (Residue A) H).smul_mem (IsLocalRing.residue A (d j))
      (subset_span (show j.val.val ∈ H from j.val.property))
    rw [Algebra.smul_def] at h
    exact h
  let P := insert 1 ((fun x : Residue B => x^p) '' S)
  have sub : P ⊆ S := Set.insert_subset hS.1 (Set.image_subset_iff.mpr
    (fun j hj => hS.2.2.2.1 j hj))
  have dis : Disjoint (span (Residue A) H) (span (Residue A) P) :=
    ((linearIndepOn_id_union_iff (show Disjoint H P from Set.disjoint_sdiff_left)).mp
      (hS.2.1.mono (Set.union_subset (fun _ h => h.1) sub))).2.2
  have pm : residue B (r/algebraMap K F (c m)) ∈ span (Residue A) P := by
    change _ ∈ (span (Residue A) P : Set (Residue B))
    rw [show (span (Residue A) P : Set (Residue B)) = Set.range (fun x : Residue B => x^p)
      from hS.2.2.2.2.2.2]
    exact ⟨x,hx⟩
  exact (residue_ne_zero_iff B _).mpr (divZero an v) (disjoint_def.mp dis _ mem pm)

private lemma residueReduce (h : ResidueCoordinate i p t)
    (hc : C^(p-1) = -(p : F)) (b : F) (hb : 0 < value B b) :
    ∃ (S : Set (Residue B)) (l : Residue B → F), ChainBasis i p S ∧
      (∀ x ∈ S, l x ∈ B ∧ residue B (l x) = x ∧ l (x^p) = l x ^ p) ∧
      Reduced B p C (span K (l '' heads S p)) (1+b) := by
  classical
  obtain ⟨hp,hch,hk,hh,_⟩ := h.1
  obtain ⟨S,l,hS,h1,hl,low⟩ := (lowPowers i p t).2 h
  let W := span K (l '' heads S p)
  have mem (s : Residue B) (hs : s ∈ S)
      (hn : s ∉ (fun x : Residue B => x^p) '' S) : l s ∈ W := by
    have ne : s ≠ 1 := by
      intro e
      exact hn ⟨1,hS.1,by simp [e]⟩
    exact subset_span ⟨s,⟨hs,by simp [ne,hn]⟩,rfl⟩
  refine ⟨S,l,hS,hl,reduce hp hh hc low ?_ ?_ b hb⟩
  · rintro _ ⟨s,hs,a,rfl⟩
    by_cases hs' : s ∈ (fun x : Residue B => x^p) '' S
    · obtain ⟨y,hy,rfl⟩ := hs'
      obtain ⟨c,rfl⟩ := IsAlgClosed.exists_pow_nat_eq a hp.pos
      exact Or.inr ⟨_,⟨y,hy,c,rfl⟩,by rw [smul_pow,(hl y hy).2.2]⟩
    exact Or.inl (W.smul_mem a (mem s hs hs'))
  rintro _ ⟨s,hs,a,rfl⟩
  by_cases he : s = 1
  · rw [he,h1,Algebra.smul_def,mul_one]
    exact constant hp hh hc a
  obtain ⟨⟨x,n⟩,hx,ex⟩ := hS.2.2.2.2.2.1.2.2 ⟨hs,he⟩
  change x^(p^n) = s at ex
  have lift (k : ℕ) : x^(p^k) ∈ S ∧ l (x^(p^k)) = l x ^ (p^k) := by
    induction k with
    | zero => simpa using hx.1.1
    | succ k ih =>
      rw [pow_succ,pow_mul,pow_mul,(hl _ ih.1).2.2,ih.2]
      exact ⟨hS.2.2.2.1 _ ih.1,rfl⟩
  rw [← ex,(lift n).2]
  exact chain hp hh hc (mem x hx.1.1 hx.1.2) n a

omit [CharZero F] in
private lemma divisible (h : ResidueCoordinate i p t) (a : F) (ha : a ≠ 0) :
    ∃ x : F, value B (x^p) = value B a := by
  have := h.1.2.2.1
  obtain ⟨S,hS⟩ := coordinateChains i p t h
  obtain ⟨_,M,b,_,_,_,_,_,_,_,_,hl,_,dense,_⟩ := coordinateDensity i p t h S hS
  have near : CoordinateApprox.Near B (span K (b '' S)) a := by
    intro r hr
    obtain ⟨u,eu⟩ := B.valuation_surjective r
    have un : u ≠ 0 := by intro e; simp [e,hr.symm] at eu
    obtain ⟨y,hy,ey⟩ := dense a (finiteValue B (Units.mk0 u un))
    rw [← value_unit,← not_le,value_le_iff] at ey
    exact ⟨y,hy,eu ▸ (lt_of_not_ge ey : B.valuation (a-y) < B.valuation u)⟩
  obtain ⟨c,ec⟩ := CoordinateApprox.normalizer hS hl near ha
  obtain ⟨x,rfl⟩ := IsAlgClosed.exists_pow_nat_eq c h.1.1.pos
  refine ⟨algebraMap K F x,?_⟩
  rw [← map_pow]
  exact le_antisymm ((value_le_iff B _ _).mpr ec.le) ((value_le_iff B _ _).mpr ec.ge)

omit [CharZero F] in
private lemma exclusive (h : ValueCoordinate i p t) (g : ResidueCoordinate i p t) : False := by
  obtain ⟨ht,ht'⟩ := h.2.1
  have hz : finiteValue B (Units.mk0 t ht) = 0 :=
    WithTop.coe_injective ((value_unit B (Units.mk0 t ht)).symm.trans g.2.1.1)
  exact ht' 1 one_pos (by simp [hz])

omit [CharZero F] in
private lemma principalize (hp : p.Prime) {a : F} (ha : value B a = 0)
    (h : ∃ x : Residue B, x^p = residue B a) :
    ∃ y : F, y ≠ 0 ∧ ∃ b : F, 0 < value B b ∧ a = y^p*(1+b) := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨y,rfl⟩ := residue_surj B x
  have vy : value B y = 0 := by
    apply (residue_ne_zero_iff B _).mp
    intro e
    rw [e,zero_pow hp.ne_zero] at hx
    exact (residue_ne_zero_iff B _).mpr ha hx.symm
  let u : B := ⟨y,(mem_iff_value_nonneg B _).mpr vy.ge⟩
  let v : B := ⟨a,(mem_iff_value_nonneg B _).mpr ha.ge⟩
  have e : residue B v = residue B ↑(u^p) := by
    rw [residue_integral B (u^p),map_pow,← residue_integral]
    exact hx.symm
  have hn := nonzero B vy
  refine ⟨y,hn,(a-y^p)/y^p,?_,?_⟩
  · rw [value_div,vp,vy,smul_zero,sub_zero]
    exact (residue_eq_iff B v (u^p)).mp e
  rw [mul_add,mul_one,mul_div_cancel₀ _ (pow_ne_zero p hn),add_sub_cancel]

end KummerReduction

open KummerReduction in
theorem kummerReduce : Laws.kummerReduce.{u,v} := by
  classical
  intro K _ F _ _ _ A B i p t coord C hc a ha
  have hp : p.Prime := coord.elim (fun h => h.1.1) (fun h => h.1.1)
  by_cases hv : ∃ x : F, value B (x^p) = value B a
  case neg => exact Or.inl ⟨hv,fun h => hv (divisible h a ha)⟩
  right
  obtain ⟨x,hx⟩ := hv
  have xn : x ≠ 0 := by
    intro e
    rw [e,zero_pow hp.ne_zero,value_zero] at hx
    exact ha ((value_eq_top_iff B _).mp hx.symm)
  have va := divZero (pow_ne_zero p xn) hx.symm
  by_cases hr : ∃ y : Residue B, y^p = residue B (a/x^p)
  case neg => exact ⟨x,xn,Or.inl ⟨va,hr⟩⟩
  obtain ⟨y,yn,b,hb,eb⟩ := principalize hp va hr
  have ea : a = (x*y)^p*(1+b) := by
    rw [mul_pow,mul_assoc,← eb,mul_div_cancel₀ _ (pow_ne_zero p xn)]
  have en := mul_ne_zero xn yn
  suffices ∃ W : Submodule K F, Reduced B p C W (1+b) ∧
      ∀ d r : F, r ∈ W → value B d < value B (d-r) →
        (ValueCoordinate i p t →
          ∃ (n : ℤ) (c : K), ¬ (p : ℤ) ∣ n ∧
            value B d = value B (algebraMap K F c * t^n) ∧
            value B d < value B (d - algebraMap K F c * t^n)) ∧
        (ResidueCoordinate i p t →
          ∃ c : K, value B d = value B (algebraMap K F c) ∧
            ¬ ∃ x : Residue B, x^p = residue B (d / algebraMap K F c)) by
    obtain ⟨W,⟨z,hz,ez⟩,initial⟩ := this
    refine ⟨x*y*z,mul_ne_zero en hz,Or.inr ?_⟩
    rcases ez with ez|⟨d,ed,hd,vd,r,hr,er⟩
    · exact Or.inl (by rw [ea,ez,mul_pow (x*y) z])
    exact Or.inr ⟨d,by rw [ea,ed,mul_pow (x*y) z,mul_assoc],hd,vd,initial d r hr er⟩
  rcases coord with h|h
  · exact ⟨_,laurentReduce h hc b hb,fun _ _ hr e =>
      ⟨fun _ => laurentInitial h hr e,fun g => (exclusive h g).elim⟩⟩
  obtain ⟨S,l,hS,hl,red⟩ := residueReduce h hc b hb
  exact ⟨_,red,fun _ _ hr e =>
    ⟨fun g => (exclusive g h).elim,fun _ => residueInitial hS hl hr e⟩⟩

end JointFoundations.FND03.Valued
