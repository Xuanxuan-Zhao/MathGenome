import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.KummerPolynomial
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Slope
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.KummerPrecision

noncomputable section
namespace JointFoundations.FND03.Valued
open Polynomial IntermediateField RankOne Filter Finset
open private near eq_of_better val_pow finite_gamma close_ev from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Taylor
open private transport_lt immediate_criterion from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.MaximalImmediate
open private dense_hensel val_lt from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Slope
open private pow_small from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.RankOne
universe u
variable {K L : Type u} [Field K] [Field L] [Algebra K L]
  {A : ValuationSubring K} {B : ValuationSubring L}
  {h : IsValuedEmbedding A B (algebraMap K L)} {x : L}


namespace KP
variable {r s : A.ValueGroup} {f g : K[X]} {p : ℕ}

private def Small (A : ValuationSubring K) (r : A.ValueGroup) (f : K[X]) :=
  ∀ i, A.valuation (f.coeff i) < r

private def Bound (A : ValuationSubring K) (r : A.ValueGroup) (f : K[X]) :=
  ∀ i, A.valuation (f.coeff i) ≤ r

private lemma Small.add (hf : Small A r f) (hg : Small A r g) : Small A r (f+g) := by
  intro i
  rw [coeff_add]
  exact A.valuation.map_add_lt (hf i) (hg i)

private lemma Small.neg (hf : Small A r f) : Small A r (-f) := by
  intro i
  rw [coeff_neg,Valuation.map_neg]
  exact hf i

private lemma Small.le (hf : Small A r f) : Bound A r f := fun i => (hf i).le

private lemma Small.mono (hf : Small A r f) (hrs : r ≤ s) : Small A s f :=
  fun i => (hf i).trans_le hrs

private lemma smallZero (hr : 0 < r) : Small A r 0 := by intro i; simpa using hr

private lemma smallMono (i : ℕ) {a : K} (ha : A.valuation a < r) :
    Small A r (monomial i a) := by
  intro j
  rw [coeff_monomial]
  split
  · exact ha
  · rw [map_zero]; exact zero_le.trans_lt ha

private lemma boundOne (A : ValuationSubring K) : Bound A 1 1 := by
  intro i
  rw [coeff_one]
  split <;> simp

private lemma Bound.mul (hf : Bound A r f) (hg : Bound A s g) :
    Bound A (r*s) (f*g) := by
  intro i
  rw [coeff_mul]
  apply A.valuation.map_sum_le
  intro j _
  rw [map_mul]
  exact mul_le_mul (hf _) (hg _) zero_le zero_le

private lemma Bound.pow (hf : Bound A r f) (n : ℕ) : Bound A (r^n) (f^n) := by
  induction n with
  | zero => simpa using boundOne A
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul hf

private lemma Bound.unitPow (hf : Bound A 1 f) (n : ℕ) : Bound A 1 (f^n) := by
  simpa using hf.pow n

private lemma Small.mul (hf : Small A r f) (hg : Bound A 1 g) :
    Small A r (f*g) := by
  intro i
  rw [coeff_mul]
  apply A.valuation.map_sum_lt' (zero_le.trans_lt (hf 0))
  intro j _
  rw [map_mul]
  exact (mul_le_of_le_one_right zero_le (hg _)).trans_lt (hf _)

private lemma Small.scale (hf : Small A 1 f) (hg : Bound A r g) (hr : 0 < r) :
    Small A r (f*g) := by
  intro i
  rw [coeff_mul]
  apply A.valuation.map_sum_lt' hr
  intro j _
  rw [map_mul]
  exact (mul_le_mul_of_nonneg_left (hg _) zero_le).trans_lt (mul_lt_of_lt_one_left hr (hf _))

private lemma Small.pow (hf : Small A 1 f) (hn : 0 < p) : Small A 1 (f^p) := by
  cases p with
  | zero => omega
  | succ n => rw [pow_succ']; exact hf.mul (hf.le.unitPow n)

private lemma Small.unit (hf : Small A 1 (f-1)) : Bound A 1 f := by
  intro i
  rw [← sub_add_cancel f 1,coeff_add]
  exact A.valuation.map_add_le (hf i).le (boundOne A i)

private lemma smallSum {ι : Type*} {t : Finset ι} {F : ι → K[X]} (hr : 0 < r)
    (hf : ∀ i ∈ t, Small A r (F i)) : Small A r (∑ i ∈ t, F i) := by
  intro j
  rw [finsetSum_coeff]
  exact A.valuation.map_sum_lt' hr fun i hi => hf i hi j

private lemma binomial (hp : p.Prime) (hr : 0 < r) (hl : A.valuation (p : K) ≤ r)
    (hf : Bound A 1 f) (hg : Small A 1 g) :
    Small A r ((f+g)^p - f^p - g^p) := by
  have e : (f+g)^p - f^p - g^p =
      ∑ j ∈ Ico 1 p, g^j * f^(p-j) * (p.choose j : K[X]) := by
    rw [add_comm, add_pow, sum_range_succ, ← sum_range_add_sum_Ico _ hp.pos]
    simp
    ring
  rw [e]
  apply smallSum hr
  intro j hj
  obtain ⟨lo,hi⟩ := mem_Ico.mp hj
  obtain ⟨k,hk⟩ := hp.dvd_choose_self (by omega) hi
  apply ((hg.pow lo).mul (hf.unitPow _)).scale _ hr
  rw [← C_eq_natCast]
  intro i
  rw [coeff_C]
  split
  · have hnat : A.valuation (k : K) ≤ 1 := by
      exact (A.valuation_le_one_iff _).mpr (by rw [← map_natCast A.subtype k]; exact (k : A).property)
    rw [hk,Nat.cast_mul,map_mul]
    exact (mul_le_of_le_one_right zero_le hnat).trans hl
  · simp

private lemma collect [IsAlgClosed K] (hp : p.Prime) (hr : 0 < r)
    (hl : A.valuation (p : K) ≤ r) (hf : Small A 1 f)
    (hc : ∀ i, ¬p ∣ i → A.valuation (f.coeff i) < r) :
    ∃ w : K[X], Small A 1 (w-1) ∧ Small A r (1+f-w^p) := by
  suffices ∀ t : Finset ℕ, ∃ w : K[X], Small A 1 (w-1) ∧
      Small A r (1+(∑ i ∈ t, monomial i (f.coeff i))-w^p) by
    simpa only [show (∑ i ∈ f.support, monomial i (f.coeff i)) = f from sum_monomial_eq f]
      using this f.support
  intro t
  induction t using Finset.induction_on with
  | empty => exact ⟨1,by simpa using smallZero (A := A) zero_lt_one,by simpa using smallZero hr⟩
  | @insert i t hi ih =>
    rw [sum_insert hi]
    obtain ⟨w,hw,he⟩ := ih
    by_cases hd : p ∣ i
    · obtain ⟨j,hj⟩ := hd
      obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (f.coeff i) hp.pos
      have hsmall : Small A 1 (monomial j a) := by
        apply smallMono
        by_contra! hle
        have heq := hf i
        rw [← ha,map_pow] at heq
        exact heq.not_ge (one_le_pow₀ hle)
      refine ⟨w + monomial j a, ?_, ?_⟩
      · rw [add_sub_right_comm]; exact hw.add hsmall
      have eq : monomial j a ^ p = monomial i (f.coeff i) := by
        rw [monomial_pow,ha, mul_comm j,hj]
      rw [← eq]
      convert he.add (binomial hp hr hl hw.unit hsmall).neg using 1
      ring
    · refine ⟨w,hw,?_⟩
      convert he.add (smallMono i (hc i hd)) using 1
      ring

private lemma invert (hrank : IsRankOne (Gamma A)) (hr : 0 < r) (hf : Small A 1 (f-1)) :
    ∃ v : K[X], Small A 1 (v-1) ∧ Small A r (f*v-1) := by
  let t := 1-f
  have ht : Small A 1 t := by simpa [t] using hf.neg
  let s := t.support.sup fun i => A.valuation (t.coeff i)
  have hs : s < 1 := by
    apply (Finset.sup_lt_iff (show (⊥ : A.ValueGroup) < 1 from bot_le.trans_lt (ht 0))).mpr
    exact fun i _ => ht i
  have hb : Bound A s t := by
    intro i
    by_cases hi : i ∈ t.support
    · exact Finset.le_sup (f := fun i => A.valuation (t.coeff i)) hi
    · rw [notMem_support_iff.mp hi,map_zero]; exact zero_le
  obtain ⟨n,hn⟩ := pow_small A hrank s r hs hr.ne'
  have geom (m : ℕ) : ∃ v : K[X], Small A 1 (v-1) ∧ f*v-1 = -(t^(m+1)) := by
    induction m with
    | zero => exact ⟨1,by simpa using smallZero (A := A) zero_lt_one,by simp [t]⟩
    | succ m ih =>
      obtain ⟨v,hv,he⟩ := ih
      refine ⟨1+t*v, by simpa using ht.mul hv.unit, ?_⟩
      rw [pow_succ, ← neg_mul, ← he]
      unfold t
      ring
  obtain ⟨v,hv,he⟩ := geom n
  refine ⟨v,hv,?_⟩
  rw [he]
  apply Small.neg
  intro i
  apply (hb.pow _ i).trans_lt
  rw [pow_succ]
  exact (mul_le_of_le_one_right zero_le hs.le).trans_lt hn

private lemma powerError (he : Small A r (f-1)) (hb : Bound A 1 f) (n : ℕ) :
    Small A r (f^n-1) := by
  induction n with
  | zero => simpa using smallZero (zero_le.trans_lt (he 0))
  | succ n ih =>
    rw [pow_succ]
    convert (ih.mul hb).add he using 1
    ring

private lemma reduce [IsAlgClosed K] (hrank : IsRankOne (Gamma A)) (hp : p.Prime)
    (hr : 0 < r) (hl : A.valuation (p : K) ≤ r) (hf : Small A 1 f)
    (hb : A.valuation (f.coeff 1) ≤ r)
    (hc : ∀ i, 1 < i → ¬p ∣ i → A.valuation (f.coeff i) < r) :
    ∃ v : K[X], Small A 1 (v-1) ∧
      Small A r ((1+f)*v^p-1-monomial 1 (f.coeff 1)) := by
  let b := monomial 1 (f.coeff 1)
  have hu : Small A 1 b := smallMono _ (hf 1)
  have hd : Bound A r b := by
    intro i
    unfold b; rw [coeff_monomial]
    split
    · exact hb
    · simp
  have ht : Small A 1 (f-b) := by rw [sub_eq_add_neg]; exact hf.add hu.neg
  have hm : ∀ i, ¬p ∣ i → A.valuation ((f-b).coeff i) < r := by
    intro i hi
    have : i ≠ 0 := by rintro rfl; exact hi (dvd_zero _)
    by_cases he : 1 = i
    · subst i; simpa [b] using hr
    simpa [b,coeff_monomial,he] using hc i (by omega) hi
  obtain ⟨w,hw,he⟩ := collect hp hr hl ht hm
  obtain ⟨v,hv,hv'⟩ := invert hrank hr hw
  refine ⟨v,hv,?_⟩
  have hb' := hw.unit.mul hv.unit
  rw [one_mul] at hb'
  have h1 := powerError hv' hb' p
  rw [mul_pow] at h1
  have h2 := (powerError hv hv.unit p).scale hd hr
  change Small A r (_ - b)
  convert ((he.mul (hv.unit.unitPow p)).add h1).add h2 using 1
  ring

private lemma posval {a : K} : 0 < value A a ↔ A.valuation a < 1 := by
  simpa using (val_lt (B := A) (a := 1) (b := a))

private lemma dichotomy [IsAlgClosed K] [CharZero K] (hrank : IsRankOne (Gamma A))
    (hp : p.Prime) (hl : 0 < value A (p : K)) (hf : Small A 1 f)
    (hc : ∀ i, 1 < i → ¬p ∣ i → f.coeff i ≠ 0 →
      value A (f.coeff 1) < value A (f.coeff i)) :
    ∃ v g : K[X], Small A 1 (v-1) ∧ 1+g = (1+f)*v^p ∧ Small A 1 g ∧
      ((g.coeff 1 ≠ 0 ∧ ∀ i, 1 < i → value A (g.coeff 1) < value A (g.coeff i)) ∨
       ∀ i, value A (p : K) < value A (g.coeff i)) := by
  let r := max (A.valuation (p : K)) (A.valuation (f.coeff 1))
  have hr : 0 < r := lt_of_lt_of_le (pos_of_ne_zero (by simp [hp.ne_zero] :
    A.valuation (p : K) ≠ 0)) (le_max_left _ _)
  have hr1 : r < 1 := max_lt (posval.mp hl) (hf 1)
  have haux : ∀ i, 1 < i → ¬p ∣ i → A.valuation (f.coeff i) < r := by
    intro i hi hd
    by_cases he : f.coeff i = 0
    · rw [he,map_zero]; exact hr
    exact (val_lt.mp (hc i hi hd he)).trans_le (le_max_right _ _)
  obtain ⟨v,hv,he⟩ := reduce hrank hp hr (le_max_left _ _) hf (le_max_right _ _) haux
  let g := (1+f)*v^p-1
  let b := monomial 1 (f.coeff 1)
  change Small A r (g-b) at he
  refine ⟨v,g,hv,by unfold g; ring,?_,?_⟩
  · simpa [b] using (he.mono hr1.le).add (smallMono 1 (hf 1))
  rcases lt_or_ge (A.valuation (f.coeff 1)) (A.valuation (p : K)) with ht|ht
  · right
    have hg : Small A r g := by
      simpa [b] using he.add (smallMono 1 (ht.trans_le (le_max_left _ _)))
    unfold r at hg
    rw [max_eq_left ht.le] at hg
    exact fun i => val_lt.mpr (hg i)
  · left
    unfold r at he hr
    rw [max_eq_right ht] at he hr
    have hh := he 1
    simp [b] at hh
    have eq : A.valuation (g.coeff 1) = A.valuation (f.coeff 1) := by
      simpa using A.valuation.map_add_eq_of_lt_right hh
    constructor
    · intro hz
      rw [hz,map_zero] at eq
      exact hr.ne eq
    intro i hi
    rw [val_lt,eq]
    simpa [b,coeff_monomial,hi.ne] using he i

private lemma immediateH (h : IsValuedEmbedding A B (algebraMap K L))
    (hr : IsRankOne (Gamma A)) (hi : ImmediateIntermediate A B K⟮x⟯)
    (hh : GeneratedHensel B K x) : Immediate h := by
  apply immediate_of_ratio
  intro y hy
  obtain ⟨k,hk⟩ := hi
  obtain ⟨z,hz⟩ := dense_hensel (immediate_rank k hk hr) hh y y hy
  have ez := eq_of_better hz
  have zn : (z : L) ≠ 0 := by
    intro e
    change value B y < value B (y - (z : L)) at hz
    rw [e,sub_zero] at hz
    exact hz.false
  obtain ⟨a,ha⟩ := (immediate_criterion h _).mp ⟨k,hk⟩ z z.property zn
  have lt : value B y < value B (y - algebraMap K L a) := by
    rw [← sub_add_sub_cancel y (z : L) (algebraMap K L a)]
    exact (lt_min hz (ez.symm.trans_lt ha)).trans_le (value_add_ge B _ _)
  have hn : algebraMap K L a ≠ 0 := by
    intro e
    rw [e,sub_zero] at lt
    exact lt.false
  refine ⟨a,fun e => hn (by rw [e,map_zero]),?_⟩
  rw [div_sub_one hn,value_div,eq_of_better lt,LinearOrderedAddCommGroupWithTop.sub_pos]
  exact Or.inl lt

private lemma principalPoly [IsAlgClosed K] [CharZero K] (hi : Immediate h)
    (hr : IsRankOne (Gamma A)) (hh : GeneratedHensel B K x)
    (hp : p.Prime) [CharP (Residue A) p] {y : L} (hy : y ≠ 0) :
    0 < value A (p : K) ∧ ∃ (f : K[X]) (d : L), d ≠ 0 ∧
      y = d^p * (1 + aeval x f) ∧ 0 < value B (aeval x f) := by
  let : CharZero L := charZero_of_injective_ringHom (algebraMap K L).injective
  let : CharP (Residue B) p := charP_of_injective_ringHom (residueMap h).injective p
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq (-(p : K)) (n := p-1)
    (Nat.sub_pos_of_lt hp.one_lt)
  let C₀ := algebraMap K L c
  have e : C₀^(p-1) = -(p : L) := by unfold C₀; rw [← map_pow,hc,map_neg,map_natCast]
  obtain ⟨⟨hl,_,_⟩,_,_,_,prec,_⟩ := kummerPrecision B p hp hh.2.2.1 C₀ e
  refine ⟨?_,?_⟩
  · simpa using (transport_lt h 1 (p : K)).mp (by simpa using hl)
  have cn : C₀ ≠ 0 := by
    intro he
    rw [he,zero_pow (Nat.sub_pos_of_lt hp.one_lt).ne'] at e
    exact (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hp.ne_zero)) e.symm
  have ht : 0 < value B (C₀^p) := by
    have hs : B.valuation C₀ < 1 := by
      by_contra! hs
      have hb := one_le_pow₀ hs (n := p-1)
      rw [← map_pow,e,Valuation.map_neg] at hb
      exact (posval.mp hl).not_ge hb
    rw [posval,map_pow]
    exact pow_lt_one₀ zero_le hs hp.ne_zero
  obtain ⟨a,ha⟩ := immediate_improve h hi y hy
  have hn : algebraMap K L a ≠ 0 := by
    intro he
    rw [he,sub_zero] at ha
    exact ha.false
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq a hp.pos
  let u := y / algebraMap K L a - 1
  have hu : 0 < value B u := by
    unfold u
    rw [div_sub_one hn,value_div,eq_of_better ha,LinearOrderedAddCommGroupWithTop.sub_pos]
    exact Or.inl ha
  obtain ⟨f,hf⟩ := polynomial_density h hi hr x hh u (C₀^p) (pow_ne_zero _ cn)
  have hf' : 0 < value B (aeval x f) := by
    have ht' := value_add_ge B u (-(u-aeval x f))
    rw [value_neg,← sub_eq_add_neg,sub_sub_cancel] at ht'
    exact (lt_min hu (ht.trans hf)).trans_le ht'
  obtain ⟨z,hz,he⟩ := prec u _ hu hf' hf
  have bn : algebraMap K L b ≠ 0 := by
    intro h0
    rw [← hb,map_pow,h0,zero_pow hp.ne_zero] at hn
    contradiction
  refine ⟨f,algebraMap K L b*z,mul_ne_zero bn hz,?_,hf'⟩
  rw [mul_pow,← map_pow,hb,mul_assoc,← he]
  unfold u
  rw [add_sub_cancel, mul_div_cancel₀ _ hn]

private lemma scaleCoeff (f : K[X]) (a : K) (i : ℕ) :
    (f.comp (C a * X)).coeff i = f.coeff i * a^i := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [add_comp,coeff_add,hf,hg,coeff_add,add_mul]
  | monomial n b =>
    rw [monomial_comp,mul_pow,← C_pow,← mul_assoc,← C_mul,C_mul_X_pow_eq_monomial,
      coeff_monomial,coeff_monomial]
    split
    · subst i; rfl
    · simp

private lemma normalize [IsAlgClosed K] [CharZero K] (hi : Immediate h)
    (hx : Transcendental K x) (p : ℕ) [CharP (Residue A) p]
    (hf : 0 < f.natDegree) (hv : 0 < value B (aeval x f)) :
    ∃ (c a : K) (q : K[X]), a ≠ 0 ∧
      let z := (x - algebraMap K L c) / algebraMap K L a
      value B z = 0 ∧ aeval z q = aeval x f ∧ Small A 1 q ∧
      ∀ j, 1 < j → ¬p ∣ j → q.coeff j ≠ 0 → value A (q.coeff 1) < value A (q.coeff j) := by
  have hm : AlgebraicallyMaximal A := by
    intro E _ _ _ _ _ _
    exact IsAlgClosed.algebraMap_bijective_of_isIntegral.2
  obtain ⟨i,hip,_,hs,_⟩ := taylor_slope h hm hi x hx f hf
  have hn : f ≠ 0 := by rintro rfl; simp at hf
  have ev : ∀ᶠ c in near K B x, ∀ j ∈ range (f.natDegree+1),
      value B (algebraMap K L ((hasseDeriv j f).eval c)) =
        value B (aeval x (hasseDeriv j f)) ∧
      (1 < j → ¬p ∣ j → hasseDeriv j f ≠ 0 →
        taylorValue B x f 1 c < taylorValue B x f j c) := by
    rw [eventually_all_finset]
    intro j _
    by_cases hj : hasseDeriv j f = 0
    · exact Eventually.of_forall fun c => by simp [hj]
    refine ((close_ev h hm hi hx hj).mono fun _ e => e.1).and ?_
    by_cases hu : 1 < j ∧ ¬p ∣ j
    · have hl : ∀ᶠ c in near K B x, taylorValue B x f 1 c < taylorValue B x f j c :=
        taylor_linear_lt h hm hi x hx f j hu.1 (mt (CharP.cast_eq_zero_iff _ p j).mp hu.2) hj
      exact hl.mono fun _ e _ _ _ => e
    exact Eventually.of_forall fun _ hj' hd => (hu ⟨hj',hd⟩).elim
  have allc : ∀ᶠ c in near K B x,
      (∀ j, 0 < taylorValue B x f j c) ∧
      (∀ j, value B (algebraMap K L ((hasseDeriv j f).eval c)) =
        value B (aeval x (hasseDeriv j f)) ∧
        (1 < j → ¬p ∣ j → hasseDeriv j f ≠ 0 →
          taylorValue B x f 1 c < taylorValue B x f j c)) := by
    have hs' : ∀ᶠ c in near K B x, value B (aeval x f - algebraMap K L (f.eval c)) =
        taylorValue B x f i c ∧ ∀ j, 0 < j → j ≠ i →
          taylorValue B x f i c < taylorValue B x f j c := hs
    filter_upwards [ev,hs',close_ev h hm hi hx hn] with c ec sc fc
    constructor
    · intro j
      by_cases hj : j = 0
      · simpa [hj,taylorValue,hasseDeriv_zero] using hv
      have hi' := hv.trans (fc.2.trans_eq sc.1)
      by_cases he : j = i
      · rwa [he]
      exact hi'.trans (sc.2 j (Nat.pos_of_ne_zero hj) he)
    intro j
    by_cases hj : j ≤ f.natDegree
    · exact ec j (mem_range.mpr (by omega))
    simp [hasseDeriv_eq_zero_of_lt_natDegree f j (by omega)]
  obtain ⟨d,hd⟩ := allc
  obtain ⟨c,hc⟩ := (immediate_approx h hi x (by
    rintro ⟨k,rfl⟩
    exact hx (isAlgebraic_algebraMap k))).1 d
  obtain ⟨ht,he⟩ := hd c hc
  have hx' : x - algebraMap K L c ≠ 0 := mt (value_eq_top_iff B _).mpr (finite_gamma hx c)
  obtain ⟨a,ha⟩ := immediate_improve h hi _ hx'
  have an : algebraMap K L a ≠ 0 := by
    intro h0
    rw [h0,sub_zero] at ha
    exact ha.false
  let q := (taylor c f).comp (C a * X)
  have eq (j : ℕ) : value B (algebraMap K L (q.coeff j)) = taylorValue B x f j c := by
    unfold q
    rw [scaleCoeff,taylor_coeff,map_mul,map_pow,value_mul,val_pow,eq_of_better ha,(he j).1]
    rfl
  refine ⟨c,a,q,fun e => an (by rw [e,map_zero]),?_,?_,?_,?_⟩
  · rw [value_div,eq_of_better ha]
    obtain ⟨v,hv⟩ := WithTop.ne_top_iff_exists.mp (finite_gamma (B := B) hx c)
    rw [← hv,← WithTop.LinearOrderedAddCommGroup.coe_sub,sub_self,WithTop.coe_zero]
  · unfold q
    rw [aeval_comp,taylor_apply,aeval_comp]
    simp only [map_mul,aeval_C,aeval_X,map_add,mul_div_cancel₀ _ an,sub_add_cancel]
  · intro j
    rw [← posval,← value_one A,← transport_lt h,map_one,value_one,eq]
    exact ht j
  intro j hj hp hj'
  rw [← transport_lt h,eq,eq]
  apply (he j).2 hj hp
  intro e
  exact hj' (by simp [q,taylor_coeff,e])

private lemma evalUnit (h : IsValuedEmbedding A B (algebraMap K L))
    (hx : value B x = 0) (hf : Small A 1 (f-1)) : aeval x f ≠ 0 := by
  have he : B.valuation (aeval x (f-1)) < 1 := by
    rw [aeval_eq_sum_range]
    apply B.valuation.map_sum_lt' zero_lt_one
    intro i _
    rw [Algebra.smul_def,← posval,value_mul,val_pow,hx,smul_zero,add_zero,
      ← value_one B,← map_one (algebraMap K L),transport_lt h,value_one]
    exact posval.mpr (hf i)
  intro hz
  rw [map_sub,hz,map_one,zero_sub,Valuation.map_neg,map_one] at he
  exact he.false

end KP
open KP

theorem kummerPolynomial : Laws.kummerPolynomial.{u} := by
  intro K L _ _ _ _ _ A B h hr p hp _ x hx him hh y hy hy'
  have hi := immediateH h hr him hh
  obtain ⟨hl,f,d,hd,ey,hf⟩ := principalPoly hi hr hh hp hy
  have hdeg : 0 < f.natDegree := by
    by_contra! hn
    rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hn),aeval_C] at ey
    obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq (1 + f.coeff 0) hp.pos
    apply hy' (d * algebraMap K L b)
    rw [mul_pow,← map_pow,hb,map_add,map_one,← ey]
  obtain ⟨c,a,q,ha,hx',eq,hq,hc⟩ := normalize hi hx p hdeg hf
  obtain ⟨v,g,hv,eg,hg,alt⟩ := dichotomy hr hp hl hq hc
  let t := (x - algebraMap K L c) / algebraMap K L a
  have hn : aeval t v ≠ 0 := evalUnit h hx' hv
  refine ⟨c,a,g,d / aeval t v,ha,div_ne_zero hd hn,hx',?_,fun i => posval.mpr (hg i),alt⟩
  have ev := congrArg (aeval t) eg
  simp only [map_add,map_one,map_mul,map_pow] at ev
  change y = (d / aeval t v)^p * (1 + aeval t g)
  rw [ev,eq,ey,div_pow]
  field_simp

end JointFoundations.FND03.Valued
