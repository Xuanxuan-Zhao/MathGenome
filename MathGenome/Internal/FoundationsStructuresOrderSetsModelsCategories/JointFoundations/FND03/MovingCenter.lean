import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.MovingCenter
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Taylor
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.KummerPrecision
import Mathlib.Data.Nat.Factorization.Basic

noncomputable section
namespace JointFoundations.FND03.Valued
open Polynomial Filter IntermediateField LinearOrderedAddCommGroupWithTop
open private transport_lt immediate_criterion from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.MaximalImmediate
open private finite_mult val_pow higher_sum eq_of_better from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Taylor
open private high from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.KummerPrecision
universe u v
namespace Moving
variable {K : Type u} {L : Type v} [Field K] [Field L] [alg : Algebra K L]
  {A : ValuationSubring K} {B : ValuationSubring L} {p : ℕ} {x : L}

local notation "ι" => algebraMap K L
local notation "λv" => value B (p : L)

/-- The inverse Kummer step uses only powers and scalar multiplication. -/
def up (p : ℕ) (y : L) := (y / -(p : L)) ^ p

def Eqv (p : ℕ) (y z : L) := ∃ a : L, a ≠ 0 ∧ 1+y = a^p * (1+z)

theorem Eqv.refl (y : L) : Eqv p y y := ⟨1, one_ne_zero, by simp⟩

theorem Eqv.trans {y z w : L} (h : Eqv p y z) (k : Eqv p z w) : Eqv p y w := by
  obtain ⟨a,ha,e⟩ := h
  obtain ⟨b,hb,f⟩ := k
  exact ⟨a*b,mul_ne_zero ha hb,by rw [e,f,mul_pow,mul_assoc]⟩

theorem Eqv.symm {y z : L} (h : Eqv p y z) : Eqv p z y := by
  obtain ⟨a,ha,e⟩ := h
  exact ⟨a⁻¹,inv_ne_zero ha,by rw [e,inv_pow,inv_mul_cancel_left₀ (pow_ne_zero _ ha)]⟩

/-- One step can be reversed in the presence of any high background term. -/
def Rule (B : ValuationSubring L) (p : ℕ) :=
  ∀ y : L, value B (p : L) < value B (up p y) → value B (p : L) < value B y ∧
    ∀ w : L, value B (p : L) < value B w → Eqv p (w + up p y) (w + y)

include alg in
theorem rule [IsAlgClosed K] [CharZero L] (hB : Henselian B)
    (hp : p.Prime) [CharP (Residue B) p] : Rule B p := by
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (-(p : K)) (Nat.sub_pos_of_lt hp.one_lt)
  have he : ι a ^ (p-1) = -(p : L) := by rw [← map_pow,ha,map_neg,map_natCast]
  have hn : -(p : L) ≠ 0 := neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hp.ne_zero)
  intro y hy
  have h := (kummerPrecision B p hp hB _ he).2.2.2.2.2
  have e : -(p : L) * (y / -(p : L)) = y := mul_div_cancel₀ _ hn
  constructor
  · simpa only [e] using (h (y / -(p : L)) (up p y) hy hy).1
  intro w hw
  have k := (h (y / -(p : L)) w hy hw).2.2.2.2
  unfold Eqv up
  rw [← add_assoc, ← add_assoc, show 1+w+y = 1+w-(p : L)*(y / -(p : L)) by
    rw [sub_eq_add_neg, ← neg_mul,e]]
  exact k

theorem descend (r : Rule B p) (d : ℕ) (y : L) (hy : λv < value B ((up p)^[d] y)) :
    λv < value B y ∧ ∀ w : L, λv < value B w → Eqv p (w + (up p)^[d] y) (w + y) := by
  induction d with
  | zero => exact ⟨hy, fun _ _ => Eqv.refl _⟩
  | succ d ih =>
    rw [Function.iterate_succ_apply'] at hy ⊢
    obtain ⟨h,k⟩ := r _ hy
    exact ⟨(ih h).1,fun w hw => (k w hw).trans ((ih h).2 w hw)⟩

theorem up_eq {y z : L} (e : value B y = value B z) (d : ℕ) :
    value B ((up p)^[d] y) = value B ((up p)^[d] z) := by
  induction d with
  | zero => exact e
  | succ d ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    simp only [up,val_pow,value_div,ih]

def monoTerm (x : L) (i : ℕ) (P : K[X]) (c : K) := ι (P.eval c) * (x - ι c)^i

def liftP (p : ℕ) (P : K[X]) := (P * C (-(p : K))⁻¹)^p

theorem lift_eq (i d : ℕ) (P : K[X]) (c : K) :
    monoTerm x (p^d*i) ((liftP p)^[d] P) c = (up p)^[d] (monoTerm x i P c) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, pow_succ', mul_assoc]
    simp only [monoTerm,liftP,eval_pow,eval_mul,eval_C,map_pow,map_mul,map_inv₀,map_neg,
      map_natCast, up, div_eq_mul_inv, mul_pow, mul_comm p (p^d*i), pow_mul]
    ring

theorem reduce [CharZero L] [IsAlgClosed K] (hp : p.Prime) (i d : ℕ) (b : K) (t : L) :
    ∃ a : K, (up p)^[d] (ι a * t^i) = ι b * t^(p^d*i) := by
  induction d generalizing b with
  | zero => exact ⟨b,by simp⟩
  | succ d ih =>
    obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq b hp.pos
    obtain ⟨a,ha⟩ := ih (-(p : K)*u)
    refine ⟨a,?_⟩
    rw [Function.iterate_succ_apply',ha,map_mul,map_neg,map_natCast,up,
      mul_assoc,mul_div_cancel_left₀ _ (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hp.ne_zero)),
      mul_pow,← map_pow,hu,pow_succ',mul_assoc,mul_comm p (p^d*i),pow_mul t (p^d*i) p]


def centers (K : Type u) [Field K] [Algebra K L] (B : ValuationSubring L) (x : L) :
    Filter K :=
  ⨅ a : K, 𝓟 {c : K | value B (x - algebraMap K L a) < value B (x - algebraMap K L c)}

theorem later (a : K) : ∀ᶠ c in centers K B x, value B (x - ι a) < value B (x - ι c) :=
  Eventually.filter_mono (iInf_le _ a) (eventually_principal.mpr fun _ h => h)

/-- Over closed constants each polynomial splits into factors whose values stabilize. -/
theorem stable [IsAlgClosed K] (P : K[X]) :
    ∀ᶠ c in centers K B x, value B (ι (P.eval c)) = value B (aeval x P) := by
  induction (IsAlgClosed.splits P) using Submonoid.closure_induction with
  | mem f hf =>
    obtain (⟨r,rfl⟩|⟨a,rfl⟩) := hf
    · simp
    · filter_upwards [later (B := B) (x := x) (-a)] with c hc
      simp only [eval_add,eval_X,eval_C,map_add,aeval_X,aeval_C]
      apply eq_of_better
      simpa [sub_eq_add_neg,add_assoc] using hc
  | one => simp
  | mul f g _ _ hf hg =>
    filter_upwards [hf,hg] with c hc hd
    rw [eval_mul,map_mul,map_mul,value_mul,value_mul,hc,hd]



theorem diff_ne (hx : Transcendental K x) (c : K) : x - ι c ≠ 0 := by
  rw [Ne,_root_.sub_eq_zero]
  exact fun e => hx (by rw [e]; exact isAlgebraic_algebraMap c)

theorem improve (h : IsValuedEmbedding A B ι) (hi : ImmediateIntermediate A B K⟮x⟯)
    (hx : Transcendental K x) (a : K) :
    ∃ b : K, value B (x - ι a) < value B (x - ι a - ι b) :=
  (immediate_criterion h _).mp hi _ (K⟮x⟯.sub_mem (mem_adjoin_simple_self K x)
    (K⟮x⟯.algebraMap_mem a)) (diff_ne hx a)

theorem inhabited (h : IsValuedEmbedding A B ι) (hi : ImmediateIntermediate A B K⟮x⟯)
    (hx : Transcendental K x) : (centers K B x).NeBot := by
  apply iInf_neBot_of_directed
  · intro a b
    rcases le_total (value B (x - ι a)) (value B (x - ι b)) with e|e
    · exact ⟨b,principal_mono.mpr (fun _ h => e.trans_lt h),le_rfl⟩
    · exact ⟨a,le_rfl,principal_mono.mpr (fun _ h => e.trans_lt h)⟩
  · intro a
    obtain ⟨b,hb⟩ := improve h hi hx a
    exact principal_neBot_iff.mpr ⟨a+b, by simpa [map_add,sub_add_eq_sub_sub] using hb⟩

theorem separate [IsAlgClosed K] (hx : Transcendental K x)
    {i j : ℕ} (ij : i < j) (P Q : K[X]) (hq : Q ≠ 0) :
    ∀ᶠ c in centers K B x, value B (monoTerm x i P c) ≠ value B (monoTerm x j Q c) := by
  let f := fun (R : K[X]) (n : ℕ) (c : K) =>
    value B (aeval x R) + n • value B (x - ι c)
  have e : ∀ᶠ c in centers K B x, f P i c ≠ f Q j c := by
    by_cases ha : ∃ a, f P i a = f Q j a
    · obtain ⟨a,ha⟩ := ha
      filter_upwards [later (B := B) (x := x) a] with c hc
      intro he
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ij.le
      have fin (b : K) : value B (x - ι b) ≠ ⊤ := mt (value_eq_top_iff _ _).mp (diff_ne hx b)
      unfold f at ha he
      rw [add_nsmul,add_comm (i • _),← add_assoc,WithTop.add_right_inj (finite_mult (fin a) i)] at ha
      rw [add_nsmul,add_comm (i • _),← add_assoc,WithTop.add_right_inj (finite_mult (fin c) i)] at he
      have hq' : value B (aeval x Q) ≠ ⊤ := mt (value_eq_top_iff _ _).mp (fun e => hx ⟨Q,hq,e⟩)
      have eq := WithTop.add_left_cancel hq' (ha.symm.trans he)
      obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp (fin a)
      obtain ⟨v,hv⟩ := WithTop.ne_top_iff_exists.mp (fin c)
      rw [← hu,← hv,← WithTop.coe_nsmul,← WithTop.coe_nsmul,WithTop.coe_eq_coe] at eq
      rw [← hu,← hv,WithTop.coe_lt_coe] at hc
      exact (nsmul_lt_nsmul_right (show k ≠ 0 by omega) hc).ne eq
    exact Eventually.of_forall fun c h => ha ⟨c,h⟩
  filter_upwards [e,stable (B := B) (x := x) P,stable (B := B) (x := x) Q] with c hc hp hq
  simpa only [monoTerm,value_mul,val_pow,hp,hq,f] using hc


variable [CharZero L]
theorem finiteP (B : ValuationSubring L) (hp : p.Prime) : value B (p : L) ≠ ⊤ :=
  mt (value_eq_top_iff _ _).mp (Nat.cast_ne_zero.mpr hp.ne_zero)

/-- A tail presentation keeps the constant Taylor term separate from its positive support. -/
def Pres (B : ValuationSubring L) (p : ℕ) (x : L) (g : K[X]) (s : Finset ℕ) (P : ℕ → K[X]) :=
  (∀ i ∈ s, 0 < i) ∧
  ∀ᶠ c in centers K B x, value B (p : L) < value B (ι (g.eval c)) ∧
    (∀ i ∈ s, value B (p : L) < value B (monoTerm x i (P i) c)) ∧
    Eqv p (aeval x g) (ι (g.eval c) + ∑ i ∈ s, monoTerm x i (P i) c)

theorem initial (h : IsValuedEmbedding A B ι) (hp : p.Prime)
    (hx : value B x = 0) (g : K[X]) (hg : ∀ i, value A (p : K) < value A (g.coeff i)) :
    Pres B p x g ((Finset.range (g.natDegree+1)).erase 0) (fun i => hasseDeriv i g) := by
  refine ⟨fun i hi => Nat.pos_of_ne_zero (Finset.mem_erase.mp hi).1,?_⟩
  filter_upwards [later (B := B) (x := x) (0 : K)] with c hc
  rw [map_zero,sub_zero] at hc
  have ce := eq_of_better hc
  rw [hx] at hc ce
  have highEval (P : K[X]) (hP : ∀ i, λv < value B (ι (P.coeff i))) :
      λv < value B (ι (P.eval c)) := by
    rw [eval_eq_sum_range,map_sum]
    apply higher_sum (finiteP B hp)
    intro j _
    simpa only [map_mul,map_pow,value_mul,val_pow,ce,smul_zero,add_zero] using hP j
  have hcoeff (j : ℕ) : λv < value B (ι (g.coeff j)) := by
    simpa only [map_natCast] using (transport_lt h _ _).mpr (hg j)
  refine ⟨highEval g hcoeff,?_,?_⟩
  · intro i _
    have hd : λv < value B (ι ((hasseDeriv i g).eval c)) := by
      apply highEval
      intro j
      rw [hasseDeriv_coeff,map_mul,map_natCast,value_mul]
      have hn (n : ℕ) : 0 ≤ value B (n : L) := (mem_iff_value_nonneg B _).mp (by
        rw [← map_natCast B.subtype n]; exact (n : B).property)
      exact (hcoeff _).trans_le (le_add_of_nonneg_left (hn _))
    rw [monoTerm,value_mul,val_pow]
    exact hd.trans_le (le_add_of_nonneg_right (nsmul_nonneg hc.le _))
  · have he : aeval x g = ∑ i ∈ Finset.range (g.natDegree+1), monoTerm x i (hasseDeriv i g) c := by
      rw [← eval_map_algebraMap, ← taylor_eval_sub (ι c), ← map_taylor,
        eval_eq_sum_range,natDegree_map,natDegree_taylor]
      simp only [coeff_map,taylor_coeff,monoTerm]
    rw [he, ← Finset.add_sum_erase _ _ (show 0 ∈ Finset.range (g.natDegree+1) by simp)]
    simp only [monoTerm,hasseDeriv_zero,LinearMap.id_apply,pow_zero,mul_one]
    exact Eqv.refl _

variable {g : K[X]} {s : Finset ℕ} {P : ℕ → K[X]}

def MinimalPres (B : ValuationSubring L) (p : ℕ) (x : L) (g : K[X])
    (s : Finset ℕ) (P : ℕ → K[X]) :=
  Pres B p x g s P ∧ ∀ t Q, Pres B p x g t Q → s.card ≤ t.card

omit [CharZero L] in
theorem nonzero (m : MinimalPres B p x g s P) {i : ℕ} (hi : i ∈ s) : P i ≠ 0 := by
  intro e
  apply (Finset.card_erase_lt_of_mem hi).not_ge
  apply m.2 _ P
  refine ⟨fun _ hj => m.1.1 _ (Finset.mem_of_mem_erase hj),?_⟩
  filter_upwards [m.1.2] with c hc
  refine ⟨hc.1,fun _ hj => hc.2.1 _ (Finset.mem_of_mem_erase hj),?_⟩
  have he := hc.2.2
  rw [← Finset.sum_erase_add _ _ hi,show monoTerm x i (P i) c = 0 by simp [monoTerm,e],add_zero] at he
  exact he


/-- Lift the lower exponent to the higher one. A persistent tie guarantees that the
lifted term is high, so adding its polynomial to the other removes one index. -/
theorem merge (hp : p.Prime) (r : Rule B p) (m : MinimalPres B p x g s P)
    {i j : ℕ} (hi : i ∈ s) (hj : j ∈ s) (ij : i ≠ j) (d : ℕ) (e : p^d*i = j)
    (tie : ∀ᶠ c in centers K B x,
      value B ((up p)^[d] (monoTerm x i (P i) c)) = value B (monoTerm x j (P j) c)) :
    False := by
  classical
  let Q := Function.update P j ((liftP p)^[d] (P i) + P j)
  apply (Finset.card_erase_lt_of_mem hi).not_ge
  apply m.2 _ Q
  refine ⟨fun _ hk => m.1.1 _ (Finset.mem_of_mem_erase hk),?_⟩
  filter_upwards [m.1.2,tie] with c hc ht
  let f := fun k => monoTerm x k (P k) c
  let q := fun k => monoTerm x k (Q k) c
  have hl : λv < value B ((up p)^[d] (f i)) := ht.symm ▸ hc.2.1 j hj
  have hq : q j = (up p)^[d] (f i) + f j := by
    change monoTerm x j (Q j) c = (up p)^[d] (monoTerm x i (P i) c) + _
    rw [← lift_eq, e]
    simp [Q,f,monoTerm,add_mul]
  have same (k : ℕ) (hk : k ≠ j) : q k = f k := by simp [q,f,Q,hk]
  refine ⟨hc.1,?_,hc.2.2.trans ?_⟩
  · intro k hk
    change λv < value B (q k)
    by_cases h : k = j
    · rw [h,hq]
      exact high B hl (hc.2.1 j hj)
    rw [same k h]
    exact hc.2.1 _ (Finset.mem_of_mem_erase hk)
  · have hj' := Finset.mem_erase.mpr ⟨ij.symm,hj⟩
    have hs : ∑ k ∈ (s.erase i).erase j, q k = ∑ k ∈ (s.erase i).erase j, f k :=
      Finset.sum_congr rfl fun k hk => same k (Finset.mem_erase.mp hk).1
    have hw : λv < value B (ι (g.eval c) + ∑ k ∈ s.erase i, f k) :=
      high B hc.1 (higher_sum (finiteP B hp) _ _ fun _ hk => hc.2.1 _ (Finset.mem_of_mem_erase hk))
    have he : ∑ k ∈ s.erase i, q k = (∑ k ∈ s.erase i, f k) + (up p)^[d] (f i) := by
      rw [← Finset.sum_erase_add _ q hj',← Finset.sum_erase_add _ f hj',hs,hq]
      abel
    change Eqv p (ι (g.eval c) + ∑ k ∈ s, f k) (ι (g.eval c) + ∑ k ∈ s.erase i, q k)
    rw [he,← Finset.sum_erase_add _ _ hi,← add_assoc,← add_assoc]
    exact ((descend r d _ hl).2 _ hw).symm

/-- Compare two terms after lifting the first through any fixed number of levels.
Different slopes separate, and equal slopes cannot stay tied by minimality. -/
theorem distinct [IsAlgClosed K] [CharZero K] (hp : p.Prime) (r : Rule B p)
    (hx : Transcendental K x) (m : MinimalPres B p x g s P)
    {i j : ℕ} (hi : i ∈ s) (hj : j ∈ s) (ij : i ≠ j) (d : ℕ) :
    ∀ᶠ c in centers K B x, value B ((up p)^[d] (monoTerm x i (P i) c)) ≠
      value B (monoTerm x j (P j) c) := by
  let R := (liftP p)^[d] (P i)
  have hn : R ≠ 0 := by
    unfold R
    induction d with
    | zero => exact nonzero m hi
    | succ d ih =>
      rw [Function.iterate_succ_apply',liftP]
      exact pow_ne_zero _ (mul_ne_zero ih (by simp [hp.ne_zero]))
  simp_rw [← lift_eq]
  rcases lt_trichotomy (p^d*i) j with h|h|h
  · exact separate hx h _ _ (nonzero m hj)
  · have ne : value B (aeval x R) ≠ value B (aeval x (P j)) := by
      intro eq
      apply merge hp r m hi hj ij d h
      filter_upwards [stable (B := B) (x := x) R,stable (B := B) (x := x) (P j)] with c ha hb
      rw [← lift_eq,h,monoTerm,monoTerm,value_mul,value_mul,ha,hb,eq]
    rw [h]
    filter_upwards [stable (B := B) (x := x) R,stable (B := B) (x := x) (P j)] with c ha hb
    rw [monoTerm,monoTerm,value_mul,value_mul,ha,hb,Ne,WithTop.add_right_inj
      (mt (value_eq_top_iff _ _).mp (pow_ne_zero _ (diff_ne hx c)))]
    exact ne
  · exact (separate (B := B) hx h (P j) R hn).mono fun _ h => h.symm


theorem sum_descend (hp : p.Prime) (r : Rule B p) (d : ℕ → ℕ) (f : ℕ → L)
    (hf : ∀ i ∈ s, λv < value B ((up p)^[d i] (f i))) (w : L) (hw : λv < value B w) :
    Eqv p (w + ∑ i ∈ s, (up p)^[d i] (f i)) (w + ∑ i ∈ s, f i) := by
  induction s using Finset.induction_on generalizing w with
  | empty => exact Eqv.refl _
  | @insert i t hi ih =>
    have h := descend r (d i) (f i) (hf i (by simp))
    have hs := fun j (hj : j ∈ t) => hf j (Finset.mem_insert_of_mem hj)
    have he := h.2 _ (high B hw (higher_sum (finiteP B hp) t _ hs))
    rw [Finset.sum_insert hi,Finset.sum_insert hi,add_comm ((up p)^[d i] (f i)),← add_assoc,
      ← add_assoc]
    apply he.trans
    rw [add_right_comm]
    exact ih hs _ (high B hw h.1)

omit [CharZero L] in
theorem coeff_high {t : WithTop (Gamma B)} (ht : t ≠ ⊤) (b : ℕ → K) (n : ℕ → ℕ)
    (hb : ∀ i ∈ s, t < value B (ι (b i))) (j : ℕ) :
    t < value B (ι ((∑ i ∈ s, C (b i) * X ^ n i).coeff j)) := by
  rw [finsetSum_coeff,map_sum]
  apply higher_sum ht
  intro i hi
  rw [coeff_C_mul_X_pow]
  split
  · exact hb i hi
  · simpa using lt_top_iff_ne_top.mpr ht

/-- Collect the scaled monomials. Even when exponents repeat, all other contributions
to the leading coefficient have strictly higher value. -/
theorem package (h : IsValuedEmbedding A B ι) (hp : p.Prime) (z : L)
    (b : ℕ → K) (n : ℕ → ℕ) (hn : ∀ i ∈ s, 0 < n i ∧ ¬ p ∣ n i)
    (hb : ∀ i ∈ s, λv < value B (ι (b i)))
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → value B (ι (b i)) ≠ value B (ι (b j)))
    (w : K) (hw : λv < value B (ι w))
    (he : Eqv p (aeval x g) (ι w + ∑ i ∈ s, ι (b i) * z ^ n i))
    (hne : s.Nonempty) (hnz : ∀ i ∈ s, b i ≠ 0) :
    ∃ H : K[X], (∀ j, value A (p : K) < value A (H.coeff j)) ∧
      Eqv p (aeval x g) (aeval z H) ∧
      ∃ i : ℕ, 0 < i ∧ ¬ p ∣ i ∧ H.coeff i ≠ 0 ∧
        ∀ j : ℕ, 0 < j → j ≠ i → value A (H.coeff i) < value A (H.coeff j) := by
  let F := fun i => C (b i) * X ^ n i
  let H := C w + ∑ i ∈ s, F i
  refine ⟨H,?_,?_,?_⟩
  · intro j
    apply (transport_lt h _ _).mp
    unfold H
    rw [map_natCast,coeff_add,map_add]
    apply high B _ (coeff_high (finiteP B hp) b n hb j)
    rw [coeff_C]
    split
    · exact hw
    · simpa using lt_top_iff_ne_top.mpr (finiteP B hp)
  · simpa [H,F,map_sum] using he
  obtain ⟨i,hi,hl⟩ := Finset.exists_min_image s (fun i => value B (ι (b i))) hne
  have fin : value B (ι (b i)) ≠ ⊤ := mt (value_eq_top_iff _ _).mp ((_root_.map_ne_zero ι).mpr (hnz i hi))
  have ht (j : ℕ) := coeff_high fin b n (s := s.erase i) (fun k hk =>
    (hl k (Finset.mem_erase.mp hk).2).lt_of_ne (hd i hi k (Finset.mem_erase.mp hk).2
      (Finset.mem_erase.mp hk).1.symm)) j
  have e (j : ℕ) (hj : 0 < j) :
      ι (H.coeff j) = (if j = n i then ι (b i) else 0) + ι ((∑ k ∈ s.erase i, F k).coeff j) := by
    unfold H
    rw [← Finset.add_sum_erase _ _ hi,coeff_add,coeff_C,ite_eq_right hj.ne',zero_add,coeff_add,map_add]
    simp [F,apply_ite]
  have eq : value B (ι (H.coeff (n i))) = value B (ι (b i)) := by
    rw [e _ (hn i hi).1,ite_eq_left rfl,value_add_eq_min _ _ _ (ht _).ne,min_eq_left (ht _).le]
  refine ⟨n i,(hn i hi).1,(hn i hi).2,fun h0 => fin (by rw [← eq,h0,map_zero,value_zero]),?_⟩
  intro j hj hji
  apply (transport_lt h _ _).mp
  rw [eq,e j hj,ite_eq_right hji,zero_add]
  exact ht j



theorem minimal_exists (h : IsValuedEmbedding A B ι) (hp : p.Prime)
    (hx : value B x = 0) (hg : ∀ i, value A (p : K) < value A (g.coeff i)) :
    ∃ s P, MinimalPres B p x g s P := by
  classical
  have ha : ∃ n : ℕ, ∃ s : Finset ℕ, ∃ P, s.card = n ∧ Pres B p x g s P :=
    ⟨_,_,_,rfl,initial h hp hx g hg⟩
  obtain ⟨s,P,he,hp'⟩ := Nat.find_spec ha
  exact ⟨s,P,hp',fun t Q ht => he ▸ Nat.find_min' ha ⟨t,Q,rfl,ht⟩⟩

theorem chooseCenter [IsAlgClosed K] [CharZero K] (hp : p.Prime) (r : Rule B p)
    (hx : Transcendental K x) (m : MinimalPres B p x g s P)
    (d : ℕ → ℕ) [(centers K B x).NeBot] :
    ∃ c : K, (λv < value B (ι (g.eval c)) ∧
      (∀ i ∈ s, λv < value B (monoTerm x i (P i) c)) ∧
      Eqv p (aeval x g) (ι (g.eval c) + ∑ i ∈ s, monoTerm x i (P i) c)) ∧
      (∀ i ∈ s, monoTerm x i (P i) c ≠ 0) ∧
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
        value B ((up p)^[d j - d i] (monoTerm x i (P i) c)) ≠
          value B (monoTerm x j (P j) c) := by
  apply Eventually.exists (f := centers K B x)
  refine m.1.2.and (Eventually.and ?_ ?_)
  · apply (eventually_all_finset s).mpr
    intro i hi
    filter_upwards [stable (B := B) (x := x) (P i)] with c hc
    apply mul_ne_zero _ (pow_ne_zero _ (diff_ne hx c))
    intro e
    rw [e,value_zero,eq_comm,value_eq_top_iff] at hc
    exact hx ⟨P i,nonzero m hi,hc⟩
  · apply (eventually_all_finset s).mpr
    intro i hi
    apply (eventually_all_finset s).mpr
    intro j hj
    by_cases e : i = j
    · exact Eventually.of_forall fun _ hn => (hn e).elim
    exact (distinct hp r hx m hi hj e (d j - d i)).mono fun _ h _ => h

omit [CharZero L] in
theorem injectWeights (d : ℕ → ℕ) (f : ℕ → L)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      value B ((up p)^[d j - d i] ((up p)^[d i] (f i))) ≠ value B ((up p)^[d j] (f j))) :
    ∀ i ∈ s, ∀ j ∈ s, i ≠ j → value B (f i) ≠ value B (f j) := by
  have aux (i) (hi : i ∈ s) (j) (hj : j ∈ s) (ij : i ≠ j) (le : d i ≤ d j) :
      value B (f i) ≠ value B (f j) := by
    intro e
    apply hd i hi j hj ij
    rw [← Function.iterate_add_apply,Nat.sub_add_cancel le]
    exact up_eq e _
  intro i hi j hj ij
  rcases le_total (d i) (d j) with l|l
  · exact aux i hi j hj ij l
  exact (aux j hj i hi ij.symm l).symm

end Moving
open Moving

/-- Mixed-characteristic moving-center reduction. Keeping terms above the precision
threshold is harmless because the reduced term values are already pairwise distinct. -/
theorem movingCenter : Laws.movingCenter.{u,v} := by
  classical
  intro K L _ _ alg _ _ A B h hB p hp _ x hx hi hv g hg hnt
  let : CharZero K := ⟨fun a b e => Nat.cast_injective (R := L) (by
    simpa only [map_natCast] using congrArg (algebraMap K L) e)⟩
  let e := algebraMap K L
  let := inhabited h hi hx
  have r := rule (K := K) hB hp
  obtain ⟨s,P,m⟩ := minimal_exists h hp hv hg
  have factors (i : ℕ) : ∃ d n : ℕ, i ∈ s → (0 < n ∧ ¬ p ∣ n) ∧ i = p^d*n := by
    by_cases his : i ∈ s
    · obtain ⟨d,n,hn,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd (m.1.1 i his).ne' p hp.ne_one
      exact ⟨d,n,fun _ => ⟨⟨Nat.pos_of_ne_zero (fun h0 => hn (h0 ▸ dvd_zero p)),hn⟩,eq⟩⟩
    exact ⟨0,0,fun hi => (his hi).elim⟩
  choose d n hn using factors
  obtain ⟨c,⟨hw,hf,he⟩,hnz,hd⟩ := chooseCenter hp r hx m d
  have sne : s.Nonempty := by
    by_contra hs
    rw [Finset.not_nonempty_iff_eq_empty.mp hs,Finset.sum_empty,add_zero] at he
    obtain ⟨u,_,hu⟩ := he
    obtain ⟨v,hv⟩ := IsAlgClosed.exists_pow_nat_eq (1+g.eval c) hp.pos
    exact hnt ⟨u * e v,by rw [mul_pow,← map_pow,hv,map_add,map_one,hu]⟩
  obtain ⟨a,ha⟩ := improve h hi hx c
  have va := eq_of_better ha
  have an : e a ≠ 0 := by
    intro eq
    rw [eq,sub_zero] at ha
    exact ha.false
  let z := (x - e c) / e a
  have vz : value B z = 0 := by
    unfold z e
    rw [value_div,va,sub_self_eq_zero_of_ne_top (mt (value_eq_top_iff B _).mp (diff_ne hx c))]
  refine ⟨c,a,fun eq => an (by rw [eq,map_zero]),vz,?_⟩
  have red (i : ℕ) : ∃ b : K, i ∈ s →
      (up p)^[d i] (e b * z ^ n i) = monoTerm x i (P i) c := by
    obtain ⟨b,hb⟩ := reduce hp (n i) (d i) ((P i).eval c * a ^ i) z
    refine ⟨b,fun his => ?_⟩
    rw [hb,← (hn i his).2,map_mul,map_pow,mul_assoc,← mul_pow,
      show e a * z = x - e c from mul_div_cancel₀ _ an]
    rfl
  choose b hb using red
  let f := fun i => e (b i) * z ^ n i
  have vf (i : ℕ) : value B (f i) = value B (e (b i)) := by
    rw [show f i = _ from rfl,value_mul,val_pow,vz,smul_zero,add_zero]
  have highf (i) (his : i ∈ s) : value B (p : L) < value B ((up p)^[d i] (f i)) := by
    rw [show (up p)^[d i] (f i) = _ from hb i his]
    exact hf i his
  have eq : Eqv p (aeval x g) (e (g.eval c) + ∑ i ∈ s, f i) := by
    apply he.trans
    rw [← Finset.sum_congr (s₁ := s) (s₂ := s) rfl hb]
    exact sum_descend hp r d f highf _ hw
  have inj := injectWeights (B := B) (p := p) (s := s) d f (by
    intro i his j hjs ij
    unfold f
    rw [hb i his,hb j hjs]
    exact hd i his j hjs ij)
  apply package h hp z b n (fun i his => (hn i his).1) _ _ (g.eval c) hw eq sne
  · intro i his hz
    apply hnz i his
    rw [← hb i his,hz,map_zero,zero_mul]
    exact Function.iterate_fixed (show up p (0 : L) = 0 by simp [up,hp.ne_zero]) _
  · intro i his
    rw [← vf]
    exact (descend r (d i) _ (highf i his)).1
  · intro i his j hjs hij
    rw [← vf,← vf]
    exact inj i his j hjs hij

end JointFoundations.FND03.Valued

