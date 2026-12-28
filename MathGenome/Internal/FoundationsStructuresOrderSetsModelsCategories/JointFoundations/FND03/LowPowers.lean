import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.LowPowers
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.ValueDensity
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.KummerPrecision

import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.CoordinateDensity
noncomputable section
namespace JointFoundations.FND03.Valued
open private high vp principal nonzero from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.KummerPrecision
open Finset
universe u v
variable {F : Type v} [Field F] {B : ValuationSubring F} {p : ℕ} {T : Set F}

private def DenseTerms (B : ValuationSubring F) (T : Set F) : Prop :=
  ∀ x : F, ∀ g : Gamma B, ∃ L : List F, ↑g < value B (x-L.sum) ∧
    ∀ y ∈ L, y ∈ T ∧ value B L.sum ≤ value B y

private lemma approx (hd : DenseTerms B T) (x : F) (g : WithTop (Gamma B)) (hg : g ≠ ⊤) :
    ∃ L : List F, g < value B (x-L.sum) ∧ ∀ y ∈ L, y ∈ T ∧ value B x ≤ value B y := by
  by_cases hx : x = 0
  · exact ⟨[], by simpa [hx] using lt_top_iff_ne_top.mpr hg, by simp⟩
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp hg
  obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.mp (mt (value_eq_top_iff B x).mp hx)
  obtain ⟨L,hL,h⟩ := hd x (max a b)
  rw [WithTop.coe_max, ha, hb, max_lt_iff] at hL
  refine ⟨L,hL.1,fun y hy => ⟨(h y hy).1, le_trans ?_ (h y hy).2⟩⟩
  have e := value_sub_eq_min B x (x-L.sum) hL.2.ne
  rw [sub_sub_cancel, min_eq_left hL.2.le] at e
  exact e.ge

private lemma lower (L : List F) {g : WithTop (Gamma B)}
    (h : ∀ x ∈ L, g ≤ value B x) : g ≤ value B L.sum := by
  induction L with
  | nil => simp
  | cons x L ih =>
    exact (le_min (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))).trans
      (value_add_ge B x L.sum)

variable [CharZero F]
private lemma mixed (hp : p.Prime) (x y : F) (hx : 0 < value B x)
    (hy : 0 ≤ value B y) :
    value B (p : F) < value B ((x+y)^p - (x^p+y^p)) := by
  have hl : value B (p : F) ≠ ⊤ := by simp [value_eq_top_iff, hp.ne_zero]
  rw [add_pow, sum_range_succ, ← sum_range_add_sum_Ico _ hp.pos]
  simp only [sum_range_one, pow_zero, tsub_zero, one_mul, Nat.choose_zero_right,
    Nat.cast_one, mul_one, tsub_self, Nat.choose_self]
  rw [show ∀ a b c : F, a+b+c-(c+a) = b by intros; ring]
  apply sum_induction _ (fun z => value B (p : F) < value B z) (fun _ _ => high B)
    (by simpa using lt_top_iff_ne_top.mpr hl)
  intro j hj
  obtain ⟨lo, hi⟩ := mem_Ico.mp hj
  obtain ⟨k,hk⟩ := hp.dvd_choose_self (by omega) hi
  have hn : 0 ≤ value B (k : F) := (mem_iff_value_nonneg B _).mp
    (by rw [← map_natCast B.subtype k]; exact (k : B).property)
  rw [hk, Nat.cast_mul, mul_comm _ ((p : F)*_), mul_assoc, value_mul, value_mul,
    value_mul, vp, vp]
  exact (add_zero (value B (p : F))).ge.trans_lt (WithTop.add_lt_add_left hl
    (((hx.trans_le (by simpa using nsmul_le_nsmul_left hx.le lo : value B x ≤ j • value B x)).trans_le
      (le_add_of_nonneg_right (nsmul_nonneg hy (p-j)))).trans_le (le_add_of_nonneg_left hn)))

omit [CharZero F] in
private lemma posSum (L : List F) (h : ∀ x ∈ L, 0 < value B x) :
    0 < value B L.sum := by
  induction L with
  | nil => simp
  | cons x L ih => exact high B (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

private lemma denominator (hp : p.Prime) (U : List F)
    (h : ∀ u ∈ U, 0 < value B (u^p)) :
    value B (1+U.sum) = 0 ∧
    value B (p : F) < value B ((1+U.sum)^p - (1+(U.map (· ^ p)).sum)) := by
  have hu : ∀ u ∈ U, 0 < value B u := by
    intro u e
    by_contra! hn
    apply (h u e).not_ge
    rw [vp]
    exact nsmul_nonpos hn _
  refine ⟨principal B (posSum U hu), ?_⟩
  induction U with
  | nil => simp [lt_top_iff_ne_top, value_eq_top_iff, hp.ne_zero]
  | cons x U ih =>
    have ht : ∀ y ∈ U, 0 < value B y := fun y e => hu y (by simp [e])
    have a := mixed hp x (1+U.sum) (hu x (by simp)) (principal B (posSum U ht)).ge
    have b := ih (fun y e => h y (by simp [e])) ht
    simp only [List.map_cons, List.sum_cons]
    rw [show 1+(x+U.sum) = x+(1+U.sum) by ring]
    convert high B a b using 2
    ring

omit [CharZero F] in
private lemma divideZero {d : F} (hd : value B d = 0) (x : F) :
    value B (x/d) = value B x := by rw [value_div, hd, sub_zero]

private lemma step (hp : p.Prime) (hd : DenseTerms B T)
    (δ m : Gamma B) (hδ : 0 < δ) (hm : 0 < m)
    (U : List F) (h : ∀ u ∈ U, ↑m ≤ value B (u^p))
    (r : F) (hr : ↑δ ≤ value B r) :
    let P := (U.map (· ^ p)).sum
    let q := (1+P+r)/(1+U.sum)^p - 1
    value B (1+U.sum) = 0 ∧
    value B (p : F) < value B (q - r/(1+P)) ∧
    ∃ D : List F, (∀ x ∈ D, x ∈ T ∧ ↑(m+δ) ≤ value B x) ∧
      value B (p : F) < value B (q - (r+D.sum)) := by
  intro P q
  have hm' : (0 : WithTop (Gamma B)) < ↑m := by exact_mod_cast hm
  have hδ' : (0 : WithTop (Gamma B)) < ↑δ := by exact_mod_cast hδ
  have hP : ↑m ≤ value B P := by
    apply lower
    intro x hx
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
    exact h u hu
  obtain ⟨hv,he⟩ := denominator hp U (fun u e => hm'.trans_le (h u e))
  have ha := principal B (hm'.trans_le hP)
  have hb : value B ((1+U.sum)^p) = 0 := by rw [vp,hv,smul_zero]
  have hn := nonzero B ha
  have hk := nonzero B hb
  have hq : value B (p : F) < value B (q-r/(1+P)) := by
    rw [show q-r/(1+P) = -(((1+U.sum)^p-(1+P))*(1+P+r))/((1+U.sum)^p*(1+P)) by
      unfold q
      field_simp
      ring]
    rw [divideZero (by rw [value_mul,hb,ha,zero_add]), value_neg,value_mul,
      value_add_eq_min _ _ _ (show value B (1+P) ≠ value B r by
        rw [ha]; exact (hδ'.trans_le hr).ne), ha, min_eq_left (hδ'.trans_le hr).le, add_zero]
    exact he
  refine ⟨hv,hq,?_⟩
  obtain ⟨D,hD,hx⟩ := approx hd (r/(1+P)-r) (value B (p : F)) (by simp [value_eq_top_iff, hp.ne_zero])
  refine ⟨D,fun x e => ⟨(hx x e).1, le_trans ?_ (hx x e).2⟩,?_⟩
  · rw [show r/(1+P)-r = -(P*r)/(1+P) by field_simp; ring,
      divideZero ha, value_neg, value_mul, WithTop.coe_add]
    exact add_le_add hP hr
  · convert high B hq hD using 2
    ring

private def Good (B : ValuationSubring F) (T : Set F) (p : ℕ) (x : F) :=
  x ∈ T ∧ 0 < value B x ∧ (PowerTerm T p x → value B (p : F) < value B x)

omit [CharZero F] in
private lemma splitTerms (δ m : Gamma B) (hδ : 0 < δ) (L : List F)
    (h : ∀ x ∈ L, x ∈ T ∧ ↑δ ≤ value B x ∧
      (PowerTerm T p x → value B x ≤ value B (p : F) → ↑m ≤ value B x)) :
    ∃ U R : List F, L.sum = (U.map (· ^ p)).sum + R.sum ∧
      (∀ u ∈ U, ↑m ≤ value B (u^p)) ∧
      (∀ x ∈ R, Good B T p x ∧ ↑δ ≤ value B x) := by
  induction L with
  | nil => exact ⟨[],[], by simp⟩
  | cons x L ih =>
    obtain ⟨U,R,e,a,b⟩ := ih (fun y hy => h y (by simp [hy]))
    obtain ⟨hx,hv,hm⟩ := h x (by simp)
    by_cases c : PowerTerm T p x ∧ value B x ≤ value B (p : F)
    · have w := hm c.1 c.2
      obtain ⟨u,_,rfl⟩ := c.1
      exact ⟨u::U,R,by simp [e,add_assoc], by simpa using And.intro w a,b⟩
    · have g : Good B T p x := ⟨hx,lt_of_lt_of_le (by exact_mod_cast hδ) hv,
        fun f => lt_of_not_ge (fun l => c ⟨f,l⟩)⟩
      exact ⟨U,x::R,by simp [e,add_left_comm],a,by simpa using And.intro (And.intro g hv) b⟩

private lemma terminate (hp : p.Prime) (hd : DenseTerms B T)
    (δ : Gamma B) (hδ : 0 < δ) (n : ℕ) (m : Gamma B) (hm : 0 < m)
    (bound : value B (p : F) < ↑(m + n • δ))
    (b : F) (L : List F) (err : value B (p : F) < value B (b-L.sum))
    (h : ∀ x ∈ L, x ∈ T ∧ ↑δ ≤ value B x ∧
      (PowerTerm T p x → value B x ≤ value B (p : F) → ↑m ≤ value B x)) :
    ∃ (z : F) (R : List F), z ≠ 0 ∧ (∀ x ∈ R, Good B T p x) ∧
      value B (p : F) < value B ((1+b)/z^p - 1 - R.sum) := by
  induction n generalizing m b L with
  | zero =>
    simp only [zero_smul,add_zero] at bound
    refine ⟨1,L,one_ne_zero,?_,by simpa using err⟩
    intro x e
    obtain ⟨a,d,f⟩ := h x e
    exact ⟨a,lt_of_lt_of_le (by exact_mod_cast hδ) d,
      fun g => lt_of_not_ge fun l => l.not_gt (bound.trans_le (f g l))⟩
  | succ n ih =>
    obtain ⟨U,R,e,a,c⟩ := splitTerms δ m hδ L h
    obtain ⟨hv,_,D,d,w⟩ := step hp hd δ m hδ hm U a R.sum (lower R (fun y hy => (c y hy).2))
    let u := 1+U.sum
    have hu : u ≠ 0 := nonzero B hv
    have hv' : value B (u^p) = 0 := by rw [vp, show value B u = 0 from hv,smul_zero]
    have he : value B (p : F) < value B ((1+b)/u^p-1-(R++D).sum) := by
      have f : value B (p : F) < value B ((b-L.sum)/u^p) := by rwa [divideZero hv']
      rw [List.sum_append]
      convert high B f w using 2
      unfold u
      rw [e]
      ring
    have ht : ∀ x ∈ R++D, x ∈ T ∧ ↑δ ≤ value B x ∧
        (PowerTerm T p x → value B x ≤ value B (p : F) → ↑(m+δ) ≤ value B x) := by
      intro x hx
      rcases List.mem_append.mp hx with r|r
      · obtain ⟨⟨s,_,g⟩,v⟩ := c x r
        exact ⟨s,v,fun q l => absurd l (g q).not_ge⟩
      · obtain ⟨s,v⟩ := d x r
        exact ⟨s,le_trans (WithTop.coe_le_coe.mpr (le_add_of_nonneg_left hm.le)) v,
          fun _ _ => v⟩
    obtain ⟨z,N,hz,g,j⟩ := ih (m+δ) (add_pos hm hδ)
      (by simpa [succ_nsmul,add_assoc,add_left_comm,add_comm] using bound)
      _ _ he ht
    refine ⟨u*z,N,mul_ne_zero hu hz,g,?_⟩
    rw [mul_pow,← div_div]; simpa using j


omit [CharZero F] in
private lemma rankBound (hr : valuationRank B = 1) (δ : Gamma B) (hd : 0 < δ)
    (l : Gamma B) : ∃ n : ℕ, l < δ + n • δ := by
  have hrank : RankOne.IsRankOne (Gamma B) := by
    refine ⟨⟨0,δ,hd.ne⟩,?_⟩
    intro H h hbot
    by_contra htop
    let f : Fin 3 → AddSubgroup (Gamma B) := ![⊥,H,⊤]
    have hf : StrictMono f := by
      intro j k hjk
      have a := bot_lt_iff_ne_bot.mpr hbot
      have b := lt_top_iff_ne_top.mpr htop
      fin_cases j <;> fin_cases k <;> first | exact absurd hjk (by decide) | exact a | exact b | exact a.trans b
    have ho : ∀ j, Set.OrdConnected (f j : Set (Gamma B)) := by
      intro j
      fin_cases j
      · exact (inferInstance : Set.OrdConnected ({0} : Set (Gamma B)))
      · exact h
      · exact Set.ordConnected_univ
    have bad : (2 : ℕ∞) ≤ valuationRank B :=
      le_iSup_of_le 2 (le_iSup_of_le ⟨f,hf,ho⟩ le_rfl)
    rw [hr] at bad
    norm_num at bad
  obtain ⟨n,hn⟩ := (RankOne.coordinates hrank δ hd).1 l
  exact ⟨n,((le_abs_self _).trans hn).trans_lt (lt_add_of_pos_left _ hd)⟩

private lemma reduceTerms (hp : p.Prime) [CharP (Residue B) p] (hh : Henselian B)
    (hr : valuationRank B = 1) (hd : DenseTerms B T) : LowReduction B p T := by
  constructor
  · intro δ m hδ hm U h r hr'
    exact (step hp hd δ m hδ hm U (fun u e => (h u e).2) r hr').2
  intro C hC b hb
  by_cases bz : b = 0
  · exact ⟨1,[],one_ne_zero,by simp [bz],by simp⟩
  have k := kummerPrecision B p hp hh C hC
  have hl := k.1.1
  have ht : value B (C^p) ≠ ⊤ := by
    have cn : C ≠ 0 := by
      intro e
      have h := hp.two_le
      rw [e,zero_pow (by omega : p-1 ≠ 0)] at hC
      exact (Nat.cast_ne_zero.mpr hp.ne_zero : (p : F) ≠ 0) (neg_eq_zero.mp hC.symm)
    exact mt (value_eq_top_iff B _).mp (pow_ne_zero p cn)
  have lf : value B (p : F) ≠ ⊤ := by simp [value_eq_top_iff,hp.ne_zero]
  obtain ⟨δ,ed⟩ := WithTop.ne_top_iff_exists.mp (mt (value_eq_top_iff B b).mp bz)
  obtain ⟨l,el⟩ := WithTop.ne_top_iff_exists.mp lf
  have hδ : 0 < δ := WithTop.coe_lt_coe.mp (by rw [ed,WithTop.coe_zero]; exact hb)
  obtain ⟨n,hn⟩ := rankBound hr δ hδ l
  obtain ⟨L,e,h⟩ := approx hd b (max (value B (p : F)) (value B (C^p)))
    (max_lt (lt_top_iff_ne_top.mpr lf) (lt_top_iff_ne_top.mpr ht)).ne
  obtain ⟨z,R,hz,g,j⟩ := terminate hp hd δ hδ n δ hδ
    (by rw [← el]; exact WithTop.coe_lt_coe.mpr hn) b L (max_lt_iff.mp e).1
    (fun x hx => by rw [ed]; exact ⟨(h x hx).1,(h x hx).2,fun _ _ => (h x hx).2⟩)
  let a := (1+b)/z^p - 1
  obtain ⟨D,d,w⟩ := approx hd (a-R.sum) _ ht
  have gg : ∀ x ∈ R++D, Good B T p x := by
    intro x hx
    rcases List.mem_append.mp hx with r|r
    · exact g x r
    · have s := j.trans_le (w x r).2
      exact ⟨(w x r).1,hl.trans s,fun _ => s⟩
  have ha : 0 < value B a := by
    have r := high B (hl.trans j) (posSum R (fun x hx => (g x hx).2.1))
    rw [sub_add_cancel] at r
    exact r
  obtain ⟨y,hy,ey⟩ := k.2.2.2.2.1 a (R++D).sum ha
    (posSum _ (fun x hx => (gg x hx).2.1)) (by rw [List.sum_append,← sub_sub]; exact d)
  refine ⟨z*y,R++D,mul_ne_zero hz hy,?_,gg⟩
  rw [mul_pow,mul_assoc,← ey,show 1+a = (1+b)/z^p by unfold a; ring,
    mul_div_cancel₀ _ (pow_ne_zero p hz)]


theorem lowPowers_conditional (chains : Laws.coordinateChains.{u,v})
    (density : Laws.coordinateDensity.{u,v}) : Laws.lowPowers.{u,v} := by
  intro K _ E _ _ _ A V i q t
  constructor
  · intro h
    obtain ⟨hp,hc,_,hh,hr,_⟩ := h.1
    apply reduceTerms hp hh hr
    intro x γ
    obtain ⟨c,e⟩ := ValueDensity.density i h x γ
    let f := fun j : ℤ => algebraMap K E (c j) * t ^ j
    refine ⟨c.support.toList.map f, by rw [sum_map_toList]; exact e, ?_⟩
    intro y hy
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hy
    have hj' := mem_toList.mp hj
    refine ⟨⟨j,c j,rfl⟩,?_⟩
    rw [sum_map_toList]
    have cn : c ≠ 0 := by intro z; simp [z] at hj'
    obtain ⟨m,_,em,hm⟩ := ValueDensity.minimum i h c cn
    change value V (c.sum fun j a => algebraMap K E a * t ^ j) ≤ _
    rw [em]
    by_cases ej : j = m
    · subst j; exact le_rfl
    exact (hm j hj' ej).le
  · intro h
    obtain ⟨hp,hc,_,hh,hr,_⟩ := h.1
    obtain ⟨S,hS⟩ := chains i q t h
    obtain ⟨_,_,b,_,_,_,_,_,_,_,b1,lift,ind,dense,_⟩ := density i q t h S hS
    refine ⟨S,b,hS,b1,fun s hs => (lift s hs).2,reduceTerms hp hh hr ?_⟩
    intro x γ
    obtain ⟨y,hy,e⟩ := dense x γ
    rw [Set.image_eq_range] at hy
    obtain ⟨c,rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hy
    let f := fun j : S => c j • b j
    refine ⟨c.support.toList.map f, by rw [sum_map_toList]; exact e, ?_⟩
    intro z hz
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hz
    have hj' := mem_toList.mp hj
    refine ⟨⟨j,j.property,c j,rfl⟩,?_⟩
    rw [sum_map_toList]
    obtain ⟨m,hm,hmn⟩ := c.support.exists_min_image (fun k => value A (c k)) ⟨j,hj'⟩
    have hdiv : ∀ k ∈ c.support, Divides A (c m) (c k) :=
      fun k hk => (value_le_iff A _ _).mp (hmn k hk)
    have bj : value V (b j) = 0 := by
      apply (residue_ne_zero_iff V _).mp
      rw [(lift j j.property).2.2.1]
      let := (residueMap i).toAlgebra
      exact hS.2.1.ne_zero j.property
    unfold f
    rw [ind _ _ m hm hdiv, Algebra.smul_def, value_mul, bj, add_zero]
    exact (value_le_iff V _ _).mpr ((i _ _).mp (hdiv j hj'))

theorem lowPowers : Laws.lowPowers.{u,v} :=
  lowPowers_conditional.{u,v} coordinateChains.{u,v} coordinateDensity.{u,v}

end JointFoundations.FND03.Valued
