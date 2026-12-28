import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.MixedCoordinate
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.KummerReduce
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.CyclicForms
import Batteries.Tactic.OpenPrivate
noncomputable section
namespace JointFoundations.FND03.Valued
open Polynomial Finset
namespace Mixed
variable {K F L : Type*} [Field K] [Field F] [Field L] [Algebra K F] [Algebra F L]
  {A : ValuationSubring K} {B : ValuationSubring F} {D : ValuationSubring L}
  {i : IsValuedEmbedding A B (algebraMap K F)} {p : ℕ} {t : F}
open private vp divPos high from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.KummerPrecision
open JointFoundations.FND03.ValueDensity
open private distinct from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.ValueDensity
open private KummerReduction.close KummerReduction.divZero from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.KummerReduce

/-- Density and uniqueness of the Laurent leading exponent detect values outside pΓ. -/
lemma outside (h : ValueCoordinate i p t) {b : F} (hb : b ≠ 0)
    {n : ℤ} {c : K} (hn : ¬ (p : ℤ) ∣ n)
    (e : value B b = value B (algebraMap K F c * t^n)) :
    ¬ ∃ x : F, value B (x^p) = value B b := by
  rintro ⟨x,hx⟩
  have hp := h.1.1
  have cn : c ≠ 0 := by
    intro he
    apply hb
    apply (value_eq_top_iff B _).mp
    simpa [he] using e
  have xn : x ≠ 0 := by
    intro he
    apply hb
    apply (value_eq_top_iff B _).mp
    simpa [he,zero_pow hp.ne_zero] using hx.symm
  obtain ⟨d,hd⟩ := ValueDensity.density i h x (finiteValue B (Units.mk0 x xn))
  have lt : value B x < value B (x - d.sum fun j a => algebraMap K F a * t^j) :=
    (value_unit B (Units.mk0 x xn)).trans_lt hd
  have dn : d ≠ 0 := by intro he; simp [he] at lt
  obtain ⟨m,hm,em,-⟩ := ValueDensity.minimum i h d dn
  have xm := (KummerReduction.close lt).1.trans em
  have eq : value B (algebraMap K F (d m ^ p) * t^(m * (p : ℤ))) =
      value B (algebraMap K F c * t^n) := by
    rw [map_pow,zpow_mul,zpow_natCast,← mul_pow,vp,← xm,← vp,hx,e]
  have ev := le_antisymm ((value_le_iff B _ _).mp eq.ge) ((value_le_iff B _ _).mp eq.le)
  have dm := pow_ne_zero p (Finsupp.mem_support_iff.mp hm)
  rcases lt_trichotomy (m * (p : ℤ)) n with l|l|l
  · exact distinct h cn dm l ev.symm
  · exact hn ⟨m,l.symm.trans (mul_comm _ _)⟩
  · exact distinct h dm cn l ev

lemma sumHigh (B : ValuationSubring F) {g : WithTop (Gamma B)} (hg : g ≠ ⊤)
    (s : Finset ℕ) (f : ℕ → F) (h : ∀ k ∈ s, g < value B (f k)) :
    g < value B (∑ k ∈ s, f k) := by
  induction s using Finset.induction_on with
  | empty => simpa using (lt_top_iff_ne_top.mpr hg)
  | @insert a s ha ih =>
    rw [sum_insert ha]
    exact high B (h a (by simp)) (ih fun k hk => h k (by simp [hk]))

lemma err (B : ValuationSubring F) (a : ℕ → F)
    (ha : ∀ k ∈ Ico 2 p, 0 < value B (a k)) (y : F) (hy : 0 ≤ value B y) :
    0 < value B (∑ k ∈ Ico 2 p, a k*y^k) := by
  apply sumHigh B (by simp)
  intro k hk
  rw [value_mul,vp]
  exact (ha k hk).trans_le (le_add_of_nonneg_right (nsmul_nonneg hy _))

/-- At negative value the top power dominates all lower terms of D06.3. -/
lemma dominant (B : ValuationSubring F) (hp : p.Prime) (a : ℕ → F)
    (ha : ∀ k ∈ Ico 2 p, 0 < value B (a k)) {y d : F} (hy : value B y < 0)
    (eq : y^p-y + ∑ k ∈ Ico 2 p, a k*y^k = d) :
    value B d = value B (y^p) ∧ value B d < value B (d-y^p) ∧ value B d < 0 := by
  have yn : y ≠ 0 := by intro h; simp [h] at hy
  let g := finiteValue B (Units.mk0 y yn)
  have eg : value B y = ↑g := value_unit B (Units.mk0 y yn)
  have ng : g < 0 := WithTop.coe_lt_coe.mp (eg ▸ hy : (g : WithTop (Gamma B)) < ↑(0 : Gamma B))
  have dec (k : ℕ) (hk : k < p) : value B (y^p) < value B (y^k) := by
    rw [vp,vp,eg,← WithTop.coe_nsmul,← WithTop.coe_nsmul,WithTop.coe_lt_coe]
    simpa using nsmul_lt_nsmul_left (neg_pos.mpr ng) hk
  have low : value B (y^p) < value B y := by simpa using dec 1 hp.one_lt
  have h : value B (y^p) < value B (d-y^p) := by
    rw [← eq,show y^p-y + (∑ k ∈ Ico 2 p, a k*y^k) - y^p =
      -y + (∑ k ∈ Ico 2 p, a k*y^k) by ring]
    apply high B (by rwa [value_neg])
    apply sumHigh B (ne_of_lt (low.trans_le le_top))
    intro k hk
    rw [value_mul]
    exact (dec k (mem_Ico.mp hk).2).trans_le (le_add_of_nonneg_left (ha k hk).le)
  have ed : value B d = value B (y^p) := by
    rw [← sub_add_cancel d (y^p),value_add_eq_min _ _ _ h.ne',min_eq_right h.le]
  exact ⟨ed,ed.trans_lt h,ed.trans_lt (low.trans hy)⟩

variable (j : IsValuedEmbedding B D (algebraMap F L))
include j in
lemma leMap (x y : F) : value D (algebraMap F L x) ≤ value D (algebraMap F L y) ↔
    value B x ≤ value B y := by
  rw [value_le_iff,value_le_iff]
  exact (j x y).symm

include j in
lemma posMap (x : F) (h : 0 < value B x) : 0 < value D (algebraMap F L x) := by
  simpa using (not_congr (leMap j x 1)).mpr (by simpa using h)

variable [FiniteDimensional F L]
lemma ramified (hp : p.Prime) (hd : Module.finrank F L = p)
    {b : F} {z : L} (hb : b ≠ 0) (he : value D (z^p) = value D (algebraMap F L b))
    (ho : ¬ ∃ x : F, value B (x^p) = value B b) : ramificationIndex j = p := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨hi,hf,bound⟩ := fundamental_inequality j inferInstance
  let := (residueMap j).toAlgebra
  have ep : 0 < ramificationIndex j := Nat.pos_of_ne_zero AddSubgroup.FiniteIndex.index_ne_zero
  have fp : 0 < residueDegree j := Module.finrank_pos
  rw [hd] at bound
  have zn : z ≠ 0 := by
    intro hz
    rw [hz,zero_pow hp.ne_zero,value_zero] at he
    exact ((_root_.map_ne_zero (algebraMap F L)).mpr hb) ((value_eq_top_iff D _).mp he.symm)
  let g := finiteValue D (Units.mk0 z zn)
  let q : Gamma D ⧸ (valueHom j).range := g
  have hq : p • q = 0 := by
    rw [show q = QuotientAddGroup.mk g from rfl, ← QuotientAddGroup.mk_nsmul,
      QuotientAddGroup.eq_zero_iff]
    refine ⟨finiteValue B (Units.mk0 b hb),?_⟩
    apply WithTop.coe_injective
    change (↑(valueMap j _) : WithTop (Gamma D)) = ↑(p • finiteValue D (Units.mk0 z zn))
    rw [WithTop.coe_nsmul,← value_unit,← vp,valueMap_finiteValue,← value_unit]
    exact he.symm
  have nq : q ≠ 0 := by
    intro h
    obtain ⟨r,hr⟩ := (QuotientAddGroup.eq_zero_iff (N := (valueHom j).range) g).mp h
    obtain ⟨u,rfl⟩ := finiteValue_surjective B r
    have eq : value D (algebraMap F L u) = value D z := by
      change valueMap j _ = _ at hr
      rw [valueMap_finiteValue] at hr
      exact (value_unit D (Units.map (algebraMap F L).toMonoidHom u)).trans
        ((congrArg (fun a : Gamma D => (a : WithTop (Gamma D))) hr).trans
          (value_unit D (Units.mk0 z zn)).symm)
    apply ho
    refine ⟨u,?_⟩
    rw [le_antisymm_iff,← leMap j,← leMap j b,map_pow,vp,eq,← vp,he]
    exact ⟨le_rfl,le_rfl⟩
  have dv : p ∣ ramificationIndex j := by
    rw [← addOrderOf_eq_prime hq nq]
    exact addOrderOf_dvd_natCard q
  exact le_antisymm ((Nat.le_mul_of_pos_right _ fp).trans bound) (Nat.le_of_dvd ep dv)

lemma full (hd : Module.finrank F L = p) (f : (Residue B)[X]) (x : Residue D)
    (ir : Irreducible f) (hm : f.Monic) (deg : f.natDegree = p)
    (he : letI := (residueMap j).toAlgebra
          aeval x f = 0) : residueDegree j = p := by
  obtain ⟨hi,hf,bound⟩ := fundamental_inequality j inferInstance
  let := (residueMap j).toAlgebra
  have ep : 0 < ramificationIndex j := Nat.pos_of_ne_zero AddSubgroup.FiniteIndex.index_ne_zero
  rw [hd] at bound
  have em := minpoly.eq_of_irreducible_of_monic (x := x) ir he hm
  have le := minpoly.natDegree_le (A := Residue B) x
  rw [← em,deg] at le
  exact le_antisymm ((Nat.le_mul_of_pos_left _ ep).trans bound) le

lemma pure (hp : p.Prime) (hd : Module.finrank F L = p)
    {d x : F} {y : L} (xn : x ≠ 0) (vx : value B d = value B (x^p))
    (ho : ¬ ∃ r : Residue B, r^p = residue B (d/x^p))
    (he : value D (algebraMap F L d) = value D (y^p))
    (lt : value D (algebraMap F L d) < value D (algebraMap F L d-y^p)) :
    residueDegree j = p := by
  let φ := algebraMap F L
  have vn : φ x ^ p ≠ 0 := pow_ne_zero p ((_root_.map_ne_zero φ).mpr xn)
  have ve : value D (φ d) = value D (φ x ^ p) := by
    rw [← map_pow,le_antisymm_iff,leMap j,leMap j,vx]
    exact ⟨le_rfl,le_rfl⟩
  have vy : 0 ≤ value D (y/φ x) := by
    have h := KummerReduction.divZero vn (he.symm.trans ve)
    rw [← div_pow,vp] at h
    by_contra! hn
    have hn' := nsmul_le_nsmul_right hn.le (p-1)
    rw [← Nat.sub_add_cancel hp.pos,succ_nsmul] at h
    apply hn.not_ge
    rw [← h]
    exact add_le_of_nonpos_left (by simpa using hn')
  let u : D := ⟨_,(mem_iff_value_nonneg D _).mpr vy⟩
  let v : D := ⟨_,(mem_iff_value_nonneg D _).mpr (KummerReduction.divZero vn ve).ge⟩
  have eq : residue D v = residue D ↑(u^p) := by
    apply (residue_eq_iff D _ _).mpr
    change 0 < value D (φ d/φ x^p - (y/φ x)^p)
    rw [div_pow,← sub_div]
    exact divPos D vn (ve.symm.trans_lt lt)
  rw [residue_integral D (u^p),map_pow] at eq
  let := (residueMap j).toAlgebra
  have ey : IsLocalRing.residue D u ^ p = algebraMap (Residue B) (Residue D) (residue B (d/x^p)) := by
    change _ = residueMap j _
    rw [residueMap_residue,map_div₀,map_pow]
    exact eq.symm
  exact full j hd _ (IsLocalRing.residue D u)
    (X_pow_sub_C_irreducible_of_prime hp (a := residue B (d/x^p)) (fun r hr => ho ⟨r,hr⟩))
    (monic_X_pow_sub_C _ hp.ne_zero) (natDegree_X_pow_sub_C ..) (by simp [ey])

lemma artin (hp : p.Prime) [CharP (Residue B) p] (hd : Module.finrank F L = p)
    (d : F) (a : ℕ → L) (ha : ∀ k ∈ Ico 2 p, 0 < value D (a k))
    (y : L) (hy : 0 ≤ value D y)
    (eq : y^p-y + ∑ k ∈ Ico 2 p, a k*y^k = algebraMap F L d)
    (ho : d ∈ B → ¬ ∃ r : Residue B, r^p-r = residue B d) : residueDegree j = p := by
  let u : D := ⟨_,(mem_iff_value_nonneg D _).mpr hy⟩
  have hv : algebraMap F L d ∈ D := by
    rw [← eq]
    exact D.toSubring.add_mem (D.sub_mem (D.pow_mem u.property _) u.property)
      ((mem_iff_value_nonneg D _).mpr (err D a ha y hy).le)
  let v : D := ⟨_,hv⟩
  have ed : residue D v = residue D ↑(u^p-u) := by
    apply (residue_eq_iff D _ _).mpr
    change 0 < value D (algebraMap F L d - (y^p-y))
    rw [← eq,add_sub_cancel_left]
    exact err D a ha y hy
  rw [residue_integral D (u^p-u), map_sub,map_pow] at ed
  let := (residueMap j).toAlgebra
  have ey : IsLocalRing.residue D u ^ p - IsLocalRing.residue D u =
      algebraMap (Residue B) (Residue D) (residue B d) := by
    change _ = residueMap j _
    rw [residueMap_residue]
    exact ed.symm
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨ir,deg⟩ := (CyclicForms.artinSchreierDichotomy _ p (residue B d)).resolve_left (ho ((j.mem_iff d).mpr hv))
  refine full j hd _ (IsLocalRing.residue D u) ir ?_ deg (by simp [ey])
  rw [sub_sub]
  apply monic_X_pow_sub
  rw [degree_X_add_C]
  exact_mod_cast hp.one_lt


/-- A residue root gives a principal unit agreeing above τ with an explicit p-th power. -/
lemma noLift [CharZero F] [CharP (Residue B) p] (hp : p.Prime) (hh : Henselian B)
    {b c : F} (hc : c^(p-1) = -(p : F)) (cn : c ≠ 0)
    (hb : 0 < value B b) (hβ : value B b ≤ value B (c^p))
    (np : ¬ ∃ z : F, z^p = 1+b) (hd : b/c^p ∈ B) :
    ¬ ∃ r : Residue B, r^p-r = residue B (b/c^p) := by
  rintro ⟨r,hr⟩
  obtain ⟨u,hu⟩ := IsLocalRing.residue_surjective r
  let d : B := ⟨_,hd⟩
  have h : 0 < value B (b/c^p - ((u : F)^p-u)) := by
    apply (residue_eq_iff B d (u^p-u)).mp
    rw [residue_integral B (u^p-u),map_sub,map_pow,hu,hr]
  let a := fun k : ℕ => (p.choose k : F)*c^k/c^p
  obtain ⟨-,ha,tr,-,prec,-⟩ := kummerPrecision B p hp hh c hc
  let s := ∑ k ∈ Ico 2 p, a k*(u : F)^k
  have hs : 0 < value B (-s) := by
    rw [value_neg]
    exact err B a ha u ((mem_iff_value_nonneg B _).mp u.property)
  let e := ((u : F)^p-u+s)*c^p
  have cp := pow_ne_zero p cn
  have he : (1+c*u)^p = 1+e :=
    (tr e u).mpr (mul_div_cancel_right₀ _ cp).symm
  have lt : value B (c^p) < value B (b-e) := by
    have hv := high B h hs
    rw [← sub_eq_add_neg,sub_sub] at hv
    have aux := WithTop.add_lt_add_right (mt (value_eq_top_iff B _).mp cp) hv
    rw [zero_add,← value_mul,sub_mul,div_mul_cancel₀ _ cp] at aux
    exact aux
  have pe : 0 < value B e := by
    have v := value_sub_eq_min B b (b-e) (hβ.trans_lt lt).ne
    rw [sub_sub_cancel,min_eq_left (hβ.trans_lt lt).le] at v
    exact hb.trans_eq v.symm
  obtain ⟨z,-,ez⟩ := prec b e hb pe lt
  exact np ⟨z*(1+c*u),by rw [mul_pow,he,← ez]⟩

open IntermediateField in
omit [FiniteDimensional F L] in
lemma nonpower (hp : p.Prime) (hd : Module.finrank F L = p)
    {ζ : F} (hζ : IsPrimitiveRoot ζ p)
    {z : L} {a : F} (hz : z^p = algebraMap F L a) (gen : F⟮z⟯ = ⊤) :
    ¬ ∃ x : F, x^p = a := by
  rintro ⟨x,rfl⟩
  have nz : z ∉ (⊥ : IntermediateField F L) := by
    intro h
    have e := adjoin_simple_eq_bot_iff.mpr h
    rw [gen] at e
    have eq := finrank_eq_one_iff.mpr e
    rw [finrank_top',hd] at eq
    exact hp.ne_one eq
  apply nz
  rw [mem_bot]
  rw [map_pow] at hz
  by_cases h : algebraMap F L x = 0
  · rw [h,zero_pow hp.ne_zero] at hz
    exact ⟨0,by rw [map_zero,(eq_zero_of_pow_eq_zero hz)]⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨k,-,hk⟩ := (hζ.map_of_injective (algebraMap F L).injective).eq_pow_of_pow_eq_one
    (ξ := z / algebraMap F L x) (by rw [div_pow,hz,div_self (pow_ne_zero _ h)])
  exact ⟨ζ^k*x,by rw [map_mul,map_pow,hk,div_mul_cancel₀ _ h]⟩

include K in
lemma primitive [CharZero F] [IsAlgClosed K] (hp : p.Prime) :
    ∃ ζ : F, IsPrimitiveRoot ζ p := by
  let := (algebraMap K F).charZero
  let : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_root (cyclotomic p K) (by
    rw [degree_eq_natDegree (cyclotomic_ne_zero p K),natDegree_cyclotomic]
    exact_mod_cast (Nat.totient_pos.mpr hp.pos).ne')
  exact ⟨_, (isRoot_cyclotomic_iff.mp hr).map_of_injective (algebraMap K F).injective⟩

open private transform from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.KummerPrecision

/-- Split by the sign of the value of Y = (z-1)/c in D06.3. -/
lemma principal [CharZero F] [CharP (Residue B) p]
    (hp : p.Prime) (hh : Henselian B) (hd : Module.finrank F L = p)
    {c b : F} (hc : c^(p-1) = -(p : F)) (cn : c ≠ 0)
    (hb : 0 < value B b) (hβ : value B b ≤ value B (c^p))
    (np : ¬ ∃ z : F, z^p = 1+b)
    (z : L) (hz : z^p = algebraMap F L (1+b))
    (red : (¬ ∃ x : F, value B (x^p) = value B b) ∨
      ∃ x : F, x ≠ 0 ∧ value B b = value B (x^p) ∧
        ¬ ∃ r : Residue B, r^p = residue B (b/x^p)) :
    ramificationIndex j = p ∨ residueDegree j = p := by
  let φ := algebraMap F L
  let y := (z-1)/φ c
  have nc := (_root_.map_ne_zero φ).mpr cn
  have eq : φ c ^ p = -(p : L)*φ c := by
    have e : c^p = -(p : F)*c := by
      rw [← hc,← pow_succ,Nat.sub_add_cancel hp.pos]
    rw [← map_pow,e,map_mul,map_neg,map_natCast]
  let a := fun k : ℕ => (p.choose k : L)*(φ c)^k/(φ c)^p
  have ha : ∀ k ∈ Ico 2 p, 0 < value D (a k) := by
    intro k hk
    have h := posMap j _ ((kummerPrecision B p hp hh c hc).2.1 k hk)
    rw [map_div₀,map_mul,map_natCast,map_pow,map_pow] at h
    exact h
  have ey : y^p-y + ∑ k ∈ Ico 2 p, a k*y^k = φ b/φ c^p := by
    apply (transform hp.two_le nc eq (φ b) y).mp
    unfold y
    rw [mul_div_cancel₀ _ nc,add_sub_cancel,hz,map_add,map_one]
  rcases lt_or_ge (value D y) 0 with low|hi
  · obtain ⟨he,lt,-⟩ := dominant D hp a ha low ey
    have cp := pow_ne_zero p nc
    have ve := congrArg (· + value D (φ c^p)) he
    have vl := WithTop.add_lt_add_right (mt (value_eq_top_iff D _).mp cp) lt
    rw [← value_mul,← value_mul,div_mul_cancel₀ _ cp,← mul_pow] at ve
    rw [← value_mul,← value_mul,sub_mul,div_mul_cancel₀ _ cp,← mul_pow] at vl
    have bn : b ≠ 0 := mt (value_eq_top_iff B b).mpr
      (ne_of_lt (lt_of_le_of_lt hβ (lt_top_iff_ne_top.mpr
        (mt (value_eq_top_iff B _).mp (pow_ne_zero _ cn)))))
    rcases red with ho|⟨x,xn,vx,ho⟩
    · exact Or.inl (ramified j hp hd bn ve.symm ho)
    exact Or.inr (pure j hp hd xn vx ho ve vl)
  · rw [← map_pow,← map_div₀] at ey
    exact Or.inr (artin j hp hd _ a ha y hi ey (noLift hp hh hc cn hb hβ np))

end Mixed

theorem mixedCoordinate : Laws.mixedCoordinate := by
  intro K _ F _ _ _ A B i p t coord L _ _ D j _ _ _ hd
  have base : CoordinateBase i p := coord.elim And.left And.left
  obtain ⟨hp,hchar,hclosed,hh,-⟩ := base
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨ζ,hζ⟩ := Mixed.primitive (F := F) (K := K) hp
  obtain ⟨z,a,hz,gen⟩ := CyclicForms.kummerGenerator F L p hd
    ⟨ζ,(mem_primitiveRoots hp.pos).mpr hζ⟩
  have np := Mixed.nonpower hp hd hζ hz gen
  have an : a ≠ 0 := fun e => np ⟨0,(zero_pow hp.ne_zero).trans e.symm⟩
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq (-(p : K)) (Nat.sub_pos_of_lt hp.one_lt)
  let c := algebraMap K F w
  have hc : c^(p-1) = -(p : F) := by unfold c; rw [← map_pow,hw,map_neg,map_natCast]
  have cn : c ≠ 0 := by
    intro e
    rw [e,zero_pow (Nat.sub_pos_of_lt hp.one_lt).ne'] at hc
    exact (Nat.cast_ne_zero.mpr hp.ne_zero : (p : F) ≠ 0) (neg_eq_zero.mp hc.symm)
  rcases kummerReduce i p t coord c hc a an with ⟨ho,-⟩|⟨s,sn,hs⟩
  · exact Or.inl ((kummerTests j p hp hd a an z hz).1 ho)
  have eq : (z / algebraMap F L s)^p = algebraMap F L (a/s^p) := by
    rw [div_pow,hz,map_div₀,map_pow]
  rcases hs with ⟨v,h⟩|e|⟨b,e,hb,hβ,hv,hr⟩
  · exact Or.inr ((kummerTests j p hp hd _ (div_ne_zero an (pow_ne_zero _ sn)) _ eq).2 v h)
  · exact (np ⟨s,e.symm⟩).elim
  rw [e,mul_div_cancel_left₀ _ (pow_ne_zero _ sn)] at eq
  have np' : ¬ ∃ x : F, x^p = 1+b := by
    rintro ⟨x,hx⟩
    exact np ⟨s*x,by rw [mul_pow,hx,e]⟩
  apply Mixed.principal j hp hh hd hc cn hb hβ np' _ eq
  have bn : b ≠ 0 := mt (value_eq_top_iff B b).mpr
    (ne_of_lt (lt_of_le_of_lt hβ (lt_top_iff_ne_top.mpr
      (mt (value_eq_top_iff B _).mp (pow_ne_zero _ cn)))))
  rcases coord with h|h
  · obtain ⟨n,d,hn,ev,-⟩ := hv h
    exact Or.inl (Mixed.outside h bn hn ev)
  obtain ⟨d,ev,ho⟩ := hr h
  obtain ⟨x,rfl⟩ := IsAlgClosed.exists_pow_nat_eq d hp.pos
  right
  rw [map_pow] at ev ho
  refine ⟨algebraMap K F x,?_,ev,ho⟩
  intro hx
  rw [hx,zero_pow hp.ne_zero,value_zero] at ev
  exact bn ((value_eq_top_iff B _).mp ev)

end JointFoundations.FND03.Valued
