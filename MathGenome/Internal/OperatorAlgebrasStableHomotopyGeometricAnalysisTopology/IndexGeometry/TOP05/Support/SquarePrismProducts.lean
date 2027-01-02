import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.SquarePrismProducts
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SquarePrismConvergence
noncomputable section
namespace IndexGeometry.TOP05.UniversalSquareStep
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace Borel
open Comparison
attribute [local instance] Pages.addE Pages.addZ
variable {I : Type} [DecidableEq I] {w : I → ℕ} {p q : ℤ}
namespace Evaluation
variable {B : Pages} (e : Evaluation w B)

lemma tensor (hs : e.Splits p q) (hp : Function.Bijective (e.comparison.f 0 p 0)) :
    Function.Bijective (e.comparison.f 0 p q) := by
  obtain ⟨t,ht⟩ := hs
  let R := AddEquiv.ofBijective (e.row p) (hp.comp (baseEquiv w p).bijective)
  let L : (Fiber w q × Base w p →₀ K₂) ≃+ (Fiber w q →₀ B.E 0 p 0) :=
    Finsupp.curryAddEquiv.trans (Finsupp.mapRange.addEquiv R)
  let f := (t.toAddMonoidHom.comp (e.comparison.f 0 p q)).comp
    (assemble w p q).toAddEquiv.toAddMonoidHom
  have eq : f = L.toAddMonoidHom := by
    apply singles_ext
    rintro ⟨s,m⟩
    change t (e.f 0 p q (assemble w p q (Finsupp.single (s,m) 1)).val) =
      (Finsupp.single (s,m) (1 : K₂)).curry.mapRange R (map_zero _)
    rw [assemble_one,ht,Finsupp.curry_single,Finsupp.mapRange_single]
    exact congrArg (Finsupp.single s) (e.row_one m).symm
  apply (Function.Bijective.of_comp_iff' t.bijective _).mp
  apply (Function.Bijective.of_comp_iff _ (assemble w p q).bijective).mp
  change Function.Bijective f
  rw [eq]
  exact L.bijective

theorem polynomial (hc : Converges B) (hl : ∀ q, Function.Bijective (e.column q))
    (hs : ∀ p, 0 < p → ∀ q, e.Splits p q) (d : ℕ) :
    Function.Bijective (e.row d) := by
  refine Function.Bijective.comp (f := baseEquiv w d) (g := e.comparison.f 0 d 0) ?_ (baseEquiv w d).bijective
  apply e.bottom hc _ (fun p hp hb q => e.tensor (hs p hp q) hb)
  exact fun q => (Function.Bijective.of_comp_iff _ (fiberEquiv w q).bijective).mp (hl q)

end Evaluation
end Borel
namespace Filtered
open Borel Comparison
attribute [local instance] Complex.add Comparison.Pages.addE Comparison.Pages.addZ
open scoped Classical

/-- One cochain for each product, used on every page on which it survives.
The differential check is modulo higher filtration and earlier boundaries. -/
structure Representatives {I : Type} [DecidableEq I] (w : I → ℕ) (A : Complex) where
  c : V I →+ A.C
  filtered : ∀ (r : ℕ) (p q : ℤ) m s, At w r p q m s →
    c (v m s) ∈ A.Z (p+q) p (p+((r : ℤ)+2))
  boundary : ∀ (r : ℕ) (p q : ℤ) m s, At w r p q m s →
    A.D (c (v m s)) - c (D w r (v m s)) ∈ A.N (p+q+1) (p+((r : ℤ)+2)) (r+2)

namespace Representatives
variable {I : Type} [DecidableEq I] {w : I → ℕ} {A : Complex}
  (R : Representatives w A) {r : ℕ} {p q : ℤ}

lemma on_mem {x : V I} (hx : x ∈ E w r p q) :
    R.c x ∈ A.Z (p+q) p (p+((r : ℤ)+2)) := by
  refine Evaluation.induction_add (C := fun x => R.c x ∈ A.Z (p+q) p (p+((r : ℤ)+2)))
    hx (by simp) ?_ (R.filtered _ _ _)
  intro x y ha hb
  rw [map_add]
  exact AddSubgroup.add_mem _ ha hb

def restrict (w : I → ℕ) (r : ℕ) (p q : ℤ) : V I →+ E w r p q :=
  (Finsupp.restrictDom K₂ K₂ {u : Multiset I × Finset I | At w r p q u.1 u.2}).toAddMonoidHom

lemma restrict_eq {x : V I} (hx : x ∈ E w r p q) :
    (restrict w r p q x).val = x := by
  apply (Finsupp.filter_eq_self_iff _ x).mpr
  intro u hu
  exact (Finsupp.mem_supported K₂ x).mp hx (Finsupp.mem_support_iff.mpr hu)

def value (r : ℕ) (p q : ℤ) : V I →+ A.pages.E r p q :=
  (QuotientAddGroup.mk' _).comp
    ((R.c.comp ((E w r p q).subtype.toAddMonoidHom.comp (restrict w r p q))).codRestrict
      (A.Z (p+q) p (p+((r : ℤ)+2))) (fun x => R.on_mem (restrict w r p q x).property))

lemma value_eq {x : V I} (hx : x ∈ E w r p q) :
    R.value r p q x = A.cls (r+2) (R.c x) (R.on_mem hx) := by
  exact congrArg (QuotientAddGroup.mk' _)
    (show (⟨R.c (restrict w r p q x).val,R.on_mem (restrict w r p q x).property⟩ :
      A.Z (p+q) p (p+((r : ℤ)+2))) = ⟨R.c x,R.on_mem hx⟩ from
        Subtype.ext (congrArg R.c (restrict_eq hx)))

def evaluation : Evaluation w A.pages where
  f := R.value
  differential := by
    intro r p q i j a b m s h
    rw [R.value_eq h.mem,R.value_eq (D_mem a b h.mem),A.diff_at a b,eq_comm]
    apply A.mk_eq.mpr
    rw [show i+j = p+q+1 by omega,show i = p+((r : ℤ)+2) by omega]
    exact R.boundary _ _ _ _ _ h
  survivor := by
    intro r p q m s h
    have hz : R.c (v m s) ∈ A.Z (p+q) p (p+((r : ℤ)+2)+1) := by
      rw [show p+((r : ℤ)+2)+1 = p+((↑(r+1 : ℕ) : ℤ)+2) by omega]
      exact R.filtered _ _ _ _ _ h
    refine ⟨A.cls (r+2) _ hz,?_,?_⟩
    · rw [R.value_eq h.back.1.mem]
      rfl
    · rw [R.value_eq h.mem]
      rfl

end Representatives
end Filtered
namespace Prisms
variable {B : Type} [TopologicalSpace B] {b : B} {p q i j : ℤ}
attribute [local instance] Filtered.Complex.add
lemma cycle_iff {x : Co b} : x ∈ Cycle b p q ↔
    x ∈ pieces b false p (p+q) ∧ D b x ∈ pieces b false (p+2) (p+q+1) := Iff.rfl

lemma prodCycle {x y : Co b} (hx : x ∈ Cycle b p q) (hy : y ∈ Cycle b i j) :
    cup x y ∈ Cycle b (p+i) (q+j) := by
  obtain ⟨u,v⟩ := cycle_iff.mp hx
  obtain ⟨s,t⟩ := cycle_iff.mp hy
  rw [cycle_iff,D_cup]
  constructor
  · convert cup_mem u s using 2; ring
  · apply AddSubgroup.add_mem
    · convert cup_mem v s using 2 <;> ring
    · convert cup_mem u t using 2 <;> ring

lemma oneCycle (b : B) : one b ∈ Cycle b 0 0 := by
  rw [cycle_iff]
  constructor
  · intro p q u h
    have : ¬ (p ≠ 0 ∨ q ≠ 0) := fun e => h (one_zero u e)
    simp at this
    simp [this]
  · have h := D_cup (one b) (one b)
    rw [one_cup,cup_one,one_cup] at h
    rw [show D b (one b) = 0 from (add_left_cancel (h.symm.trans (add_zero _).symm))]
    exact AddSubgroup.zero_mem _

lemma trivialProduct {x z : Co b} (hx : x ∈ Cycle b p q)
    (hz : z ∈ pieces b false (p-2+1) (p+q-1))
    (he : x - D b z ∈ pieces b false (p+1) (p+q)) :
    x ∈ (total b false).N (p+q) p 2 := by
  apply (total b false).memN.mpr
  refine ⟨x - D b z,⟨he,?_⟩,z,⟨hz,?_⟩,sub_add_cancel x (D b z)⟩
  · change D b (x - D b z) ∈ pieces b false (p+2) (p+q+1)
    rw [map_sub,square,sub_zero]
    exact hx.2
  · change D b z ∈ pieces b false p (p+q-1+1)
    rw [sub_add_cancel]
    have h := (total b false).anti (by omega : p ≤ p+1) (t := p+q) he
    convert (pieces b false p (p+q)).sub_mem (cycle_iff.mp hx).1 h using 1
    abel

def cupL (x : Co b) : Co b →+ Co b := AddMonoidHom.mk' (cup x) (cup_add_right x)
def cupR (y : Co b) : Co b →+ Co b :=
  AddMonoidHom.mk' (fun x => cup x y) (fun x z => cup_add_left x z y)

lemma subL (x y z : Co b) : cup x (y-z) = cup x y - cup x z := map_sub (cupL x) y z
lemma subR (x y z : Co b) : cup (x-y) z = cup x z - cup y z := map_sub (cupR z) x y

lemma nullLeft {x y : Co b} (hx : x ∈ Cycle b p q) (hy : y ∈ Cycle b i j)
    (h : x ∈ (total b false).N (p+q) p 2) :
    cup x y ∈ (total b false).N (p+i+(q+j)) (p+i) 2 := by
  obtain ⟨a,ha,z,hz,rfl⟩ := (total b false).memN.mp h
  change Co b at a z
  apply trivialProduct (z := cup z y) (prodCycle hx hy)
  · convert cup_mem hz.1 hy.1 using 2 <;> ring
  · change cup (a + D b z) y - D b (cup z y) ∈ _
    rw [cup_add_left,D_cup,add_comm (cup (D b z) y),add_sub_add_right_eq_sub]
    apply AddSubgroup.sub_mem
    · convert cup_mem ha.1 hy.1 using 2 <;> ring
    · convert cup_mem hz.1 (cycle_iff.mp hy).2 using 2 <;> ring

lemma nullRight {x y : Co b} (hx : x ∈ Cycle b p q) (hy : y ∈ Cycle b i j)
    (h : y ∈ (total b false).N (i+j) i 2) :
    cup x y ∈ (total b false).N (p+i+(q+j)) (p+i) 2 := by
  obtain ⟨a,ha,z,hz,rfl⟩ := (total b false).memN.mp h
  change Co b at a z
  apply trivialProduct (z := cup x z) (prodCycle hx hy)
  · convert cup_mem hx.1 hz.1 using 2 <;> ring
  · change cup x (a + D b z) - D b (cup x z) ∈ _
    rw [cup_add_right,D_cup,add_sub_add_right_eq_sub]
    apply AddSubgroup.sub_mem
    · convert cup_mem hx.1 ha.1 using 2 <;> ring
    · convert cup_mem (cycle_iff.mp hx).2 hz.1 using 2 <;> ring

lemma rep_spec (x : Page b p q) :
    ∃ h : rep₂ x ∈ Cycle b p q, (total b false).cls 2 (rep₂ x) h = x :=
  ((total b false).reps x).choose_spec

lemma class_eq {x : Co b} (h : x ∈ Cycle b p q) :
    class₂ p q x = (total b false).cls 2 x h := dite_eq_left h

lemma formula {x y : Co b} (hx : x ∈ Cycle b p q) (hy : y ∈ Cycle b i j) :
    cup₂ (class₂ p q x) (class₂ i j y) = class₂ (p+i) (q+j) (cup x y) := by
  rw [class_eq hx,class_eq hy]
  obtain ⟨u,hu⟩ := rep_spec ((total b false).cls 2 x hx : Page b p q)
  obtain ⟨v,hv⟩ := rep_spec ((total b false).cls 2 y hy : Page b i j)
  unfold cup₂
  rw [class_eq (prodCycle u v),class_eq (prodCycle hx hy)]
  apply (total b false).mk_eq.mpr
  have l := nullLeft ((Cycle b p q).sub_mem u hx) v ((total b false).mk_eq.mp hu)
  have r := nullRight hx ((Cycle b i j).sub_mem v hy) ((total b false).mk_eq.mp hv)
  rw [subR] at l
  rw [subL] at r
  simpa only [sub_add_sub_cancel] using AddSubgroup.add_mem _ l r

lemma reprPage (x : Page b p q) : ∃ a : Co b, a ∈ Cycle b p q ∧ x = class₂ p q a := by
  obtain ⟨h,e⟩ := rep_spec x
  exact ⟨_,h,e.symm.trans (class_eq h).symm⟩

lemma reprGraded (x : Graded b) :
    ∃ (p q : ℤ) (a : Co b), a ∈ Cycle b p q ∧ x = pack p q a := by
  obtain ⟨p,q,x⟩ := x
  obtain ⟨a,h,rfl⟩ := reprPage x
  exact ⟨_,_,_,h,rfl⟩

lemma mulPack {x y : Co b} (hx : x ∈ Cycle b p q) (hy : y ∈ Cycle b i j) :
    mul₂ (pack p q x) (pack i j y) = pack (p+i) (q+j) (cup x y) :=
  congrArg (Graded.mk _ _) (formula hx hy)

lemma classAdd {x y : Co b} (hx : x ∈ Cycle b p q) (hy : y ∈ Cycle b p q) :
    class₂ p q (x+y) = class₂ p q x + class₂ p q y := by
  rw [class_eq ((Cycle b p q).add_mem hx hy),class_eq hx,class_eq hy]
  rfl

theorem laws (b : B) : Laws b := by
  refine ⟨fun hx hy => ⟨prodCycle hx hy,formula hx hy⟩,⟨oneCycle b,rfl⟩,?_,?_,?_,?_,?_⟩
  · intro p q i j x y z
    obtain ⟨a,u,rfl⟩ := reprPage x
    obtain ⟨c,v,rfl⟩ := reprPage y
    obtain ⟨d,t,rfl⟩ := reprPage z
    rw [← classAdd u v,formula ((Cycle b p q).add_mem u v) t,formula u t,formula v t,
      cup_add_left,classAdd (prodCycle u t) (prodCycle v t)]
  · intro p q i j x y z
    obtain ⟨a,u,rfl⟩ := reprPage x
    obtain ⟨c,v,rfl⟩ := reprPage y
    obtain ⟨d,t,rfl⟩ := reprPage z
    rw [← classAdd v t,formula u ((Cycle b i j).add_mem v t),formula u v,formula u t,
      cup_add_right,classAdd (prodCycle u v) (prodCycle u t)]
  · intro p q i j c x y
    have h : c.val = 0 ∨ c.val = 1 := by have := c.val_lt; omega
    rcases h with h|h
    · simp only [h,zero_nsmul]
      obtain ⟨a,u,rfl⟩ := reprPage x
      obtain ⟨d,t,rfl⟩ := reprPage y
      have z (p q : ℤ) : class₂ p q (0 : Co b) = 0 := by
        rw [class_eq ((Cycle b p q).zero_mem)]
        rfl
      rw [← z p q,← z i j,formula (Cycle b p q).zero_mem t,formula u (Cycle b i j).zero_mem,
        show cup 0 d = 0 from map_zero (cupR d),show cup a 0 = 0 from map_zero (cupL a),z]
      exact ⟨rfl,rfl⟩
    · simp [h]
  · intro x y z
    obtain ⟨p,q,a,u,rfl⟩ := reprGraded x
    obtain ⟨i,j,c,v,rfl⟩ := reprGraded y
    obtain ⟨k,l,d,t,rfl⟩ := reprGraded z
    rw [mulPack u v,mulPack (prodCycle u v) t,mulPack v t,mulPack u (prodCycle v t),
      add_assoc,add_assoc q,cup_assoc]
  · intro x
    obtain ⟨p,q,a,u,rfl⟩ := reprGraded x
    change mul₂ (pack 0 0 (one b)) _ = _ ∧ mul₂ _ (pack 0 0 (one b)) = _
    rw [mulPack (oneCycle b) u,mulPack u (oneCycle b),one_cup,cup_one]
    simp

open Borel hiding D
variable {I : Type} [DecidableEq I] (w : I → ℕ) (Y : I → Co b)

/-- Use the first occurrence of each fiber index. The list depends only on total
 multiplicities, so erasing a fiber index changes just one letter. -/
def word : List I → Finset I → List (I ⊕ I)
  | [], _ => []
  | a :: l, s => (if a ∈ s then Sum.inl a else Sum.inr a) :: word l (s.erase a)

def ordered : List I → Finset I → Co b
  | [], _ => one b
  | a :: l, s => cup (if a ∈ s then Y a else D b (Y a)) (ordered l (s.erase a))

lemma orderedD (l : List I) (s : Finset I) (hs : s ⊆ l.toFinset) :
    D b (ordered Y l s) = ∑ a ∈ s, ordered Y l (s.erase a) := by
  induction l generalizing s with
  | nil =>
    have e : s = ∅ := by simpa using hs
    have h := D_cup (one b) (one b)
    rw [one_cup,cup_one,one_cup] at h
    simpa [ordered,e] using (show D b (one b) = 0 from add_left_cancel (h.symm.trans (add_zero _).symm))
  | cons a l ih =>
    have ht : s.erase a ⊆ l.toFinset := by
      intro c hc
      have ⟨ne,mem⟩ := Finset.mem_erase.mp hc
      simpa [ne] using hs mem
    let y := if a ∈ s then Y a else D b (Y a)
    have eq : cup y (∑ c ∈ s.erase a, ordered Y l ((s.erase a).erase c)) =
        ∑ c ∈ s.erase a, ordered Y (a :: l) (s.erase c) := by
      change cupL y _ = _
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro c hc
      have ne := (Finset.mem_erase.mp hc).1.symm
      change cup y _ = _
      rw [ordered,Finset.erase_right_comm (a := c) (b := a)]
      simp [ne,y]
    rw [ordered,D_cup,ih _ ht,eq]
    by_cases ha : a ∈ s
    · rw [ite_eq_left ha,← s.add_sum_erase _ ha]
      congr 1
      simp [ordered]
    · rw [ite_eq_right ha,square,show cup 0 _ = 0 from map_zero (cupR _),zero_add,
        Finset.erase_eq_of_notMem ha]

abbrev Zr (b : B) (r : ℕ) (p q : ℤ) :=
  (total b false).Z (p+q) p (p+((r : ℤ)+2))

lemma multZ {r : ℕ} {x y : Co b} (hx : x ∈ Zr b r p q) (hy : y ∈ Zr b r i j) :
    cup x y ∈ Zr b r (p+i) (q+j) := by
  have u : x ∈ pieces b false p (p+q) := hx.1
  have v : D b x ∈ pieces b false (p+(↑r+2)) (p+q+1) := hx.2
  have s : y ∈ pieces b false i (i+j) := hy.1
  have t : D b y ∈ pieces b false (i+(↑r+2)) (i+j+1) := hy.2
  refine ⟨?_,?_⟩
  · change cup x y ∈ pieces b false (p+i) (p+i+(q+j))
    convert cup_mem u s using 2; ring
  · change D b (cup x y) ∈ pieces b false (p+i+((r : ℤ)+2)) (p+i+(q+j)+1)
    rw [D_cup]
    apply AddSubgroup.add_mem
    · convert cup_mem v s using 2 <;> ring
    · convert cup_mem u t using 2 <;> ring

lemma initial {r : ℕ} {x : Co b} (h : x ∈ Zr b r p q) : x ∈ Cycle b p q :=
  ⟨h.1,(total b false).anti (by omega : p+2 ≤ p+((r : ℤ)+2)) h.2⟩


variable (hy : ∀ a, Y a ∈ pieces b false 0 (w a))
  (hx : ∀ a, D b (Y a) ∈ pieces b false (↑(w a)+1) (↑(w a)+1))

lemma listCons {α : Type} (a : α) (l : List α) : ((a :: l : List α) : Multiset α) = a ::ₘ (l : Multiset α) := rfl
def foldWord (l : List (I ⊕ I)) := (l.map (letters w Y)).foldr mul₂ (unit₂ b)

include hy hx in
lemma orderedData (r : ℕ) (l : List I) (s : Finset I) (m : Multiset I)
    (h : (l : Multiset I) = s.val + m) (hb : ∀ a ∈ l, r+1 ≤ w a) :
    ordered Y l s ∈ Zr b r (mass w m) (∑ a ∈ s, w a : ℕ) ∧
    pack (↑(mass w m)) (↑(∑ a ∈ s, w a : ℕ)) (ordered Y l s) = foldWord w Y (word l s) ∧
    (word l s : Multiset (I ⊕ I)) = s.val.map Sum.inl + m.map Sum.inr := by
  induction l generalizing s m with
  | nil =>
    have e : s = ∅ ∧ m = 0 := by simpa using h.symm
    obtain ⟨rfl,rfl⟩ := e
    simp [mass,ordered,word,foldWord]
    have hd := D_cup (one b) (one b)
    rw [one_cup,cup_one,one_cup] at hd
    have dz : D b (one b) = 0 := add_left_cancel (hd.symm.trans (add_zero _).symm)
    refine ⟨⟨(oneCycle b).1,?_⟩,rfl⟩
    change D b (one b) ∈ pieces b false _ _
    rw [dz]
    exact AddSubgroup.zero_mem _
  | cons a l ih =>
    have ht : ∀ c ∈ l, r+1 ≤ w c := fun c hc => hb c (by simp [hc])
    have ha := hb a (by simp)
    change a ::ₘ (l : Multiset I) = s.val + m at h
    by_cases ha' : a ∈ s
    · have es : s.val = a ::ₘ (s.erase a).val := (Multiset.cons_erase (s := s.val) ha').symm
      rw [es,Multiset.cons_add,Multiset.cons_inj_right] at h
      obtain ⟨u,v,t⟩ := ih _ _ h ht
      have z : Y a ∈ Zr b r 0 (w a) := by
        refine ⟨?_,?_⟩
        · rw [zero_add]; exact hy a
        · rw [zero_add (↑(w a) : ℤ)]
          exact (total b false).anti (by omega : 0+((r : ℤ)+2) ≤ ↑(w a)+1) (hx a)
      rw [ordered,word,ite_eq_left ha',ite_eq_left ha']
      have eq : (↑(∑ c ∈ s, w c : ℕ) : ℤ) = ↑(w a) + ↑(∑ c ∈ s.erase a, w c : ℕ) := by
        rw [← s.add_sum_erase w ha',Nat.cast_add]
      rw [eq]
      refine ⟨by simpa only [zero_add] using multZ z u,?_,?_⟩
      · change _ = mul₂ (pack 0 (w a) (Y a)) (foldWord w Y _)
        rw [← v,mulPack (initial z) (initial u),zero_add]
      · rw [es,Multiset.map_cons,Multiset.cons_add,listCons,t]
    · have hm : a ∈ m := by
        have mem : a ∈ s.val + m := h ▸ Multiset.mem_cons_self _ _
        exact (Multiset.mem_add.mp mem).resolve_left ha'
      have em := (Multiset.cons_erase hm).symm
      rw [em,Multiset.add_cons,Multiset.cons_inj_right] at h
      obtain ⟨u,v,t⟩ := ih _ _ h ht
      have z : D b (Y a) ∈ Zr b r (↑(w a)+1) 0 := by
        refine ⟨?_,?_⟩
        · rw [add_zero]; exact hx a
        · change D b (D b (Y a)) ∈ pieces b false _ _
          rw [square]; exact AddSubgroup.zero_mem _
      rw [ordered,word,ite_eq_right ha',ite_eq_right ha',Finset.erase_eq_of_notMem ha']
      have eq : (mass w m : ℤ) = ↑(w a)+1 + (mass w (m.erase a) : ℤ) := by
        conv => lhs; rw [em]
        simp [mass]
      rw [eq]
      refine ⟨by simpa only [zero_add] using multZ z u,?_,?_⟩
      · change _ = mul₂ (pack (↑(w a)+1) 0 (D b (Y a))) (foldWord w Y _)
        rw [← v,mulPack (initial z) (initial u),zero_add]
      · rw [listCons,t,← Multiset.add_cons,← Multiset.map_cons,Multiset.cons_erase hm]

def products : V I →+ Co b :=
  (Finsupp.linearCombination K₂ (fun u : Multiset I × Finset I =>
    ordered Y u.1.toList u.2)).toAddMonoidHom

lemma products_v (m : Multiset I) (s : Finset I) :
    products Y (v m s) = ordered Y m.toList s := by
  simp [products,v,Finsupp.linearCombination_single]

include hy hx in
lemma productsZ (r : ℕ) (p q : ℤ) (m : Multiset I) (s : Finset I)
    (h : At w r p q m s) : products Y (v m s) ∈ Zr b r p q := by
  obtain ⟨n,hn,hp⟩ := h.remaining
  rw [products_v,hp,h.vertical]
  exact (orderedData w Y hy hx r m.toList s n (by simpa using hn)
    (by simpa using h.bound)).1

lemma shifted {r : ℕ} {m : Multiset I} {s : Finset I} (h : At w r p q m s)
    (a : I) (ha : a ∈ s) :
    At w r (p+(↑(w a)+1)) (q-↑(w a)) m (s.erase a) := by
  have h₁ := s.sum_erase_add (fun a => w a + 1) ha
  have h₂ := s.sum_erase_add w ha
  have := h.horizontal
  have := h.vertical
  exact ⟨(Finset.erase_subset _ _).trans h.subset,h.bound,by omega,by omega⟩

include hy hx in
lemma boundary (r : ℕ) (p q : ℤ) (m : Multiset I) (s : Finset I)
    (h : At w r p q m s) :
    D b (products Y (v m s)) - products Y (Borel.D w r (v m s)) ∈
      (total b false).N (p+q+1) (p+((r : ℤ)+2)) (r+2) := by
  have hs : s ⊆ m.toList.toFinset := by
    intro a ha
    simpa using h.subset ha
  have hd : D b (products Y (v m s)) = ∑ a ∈ s, products Y (v m (s.erase a)) := by
    simp only [products_v,orderedD Y _ _ hs]
  rw [hd,D_v,map_sum]
  unfold active
  rw [← Finset.sum_filter_add_sum_filter_not s (fun a => w a = r+1)
      (fun a => products Y (v m (s.erase a))),add_sub_cancel_left]
  apply AddSubgroup.sum_mem
  intro a ha
  obtain ⟨mem,ne⟩ := Finset.mem_filter.mp ha
  have bound := h.bound a (Multiset.mem_toFinset.mp (h.subset mem))
  have z := productsZ w Y hy hx _ _ _ _ _ (shifted w h a mem)
  unfold Zr at z
  rw [show p+(↑(w a)+1)+(q-↑(w a)) = p+q+1 by omega] at z
  apply (total b false).higher
  exact ⟨(total b false).anti (by omega : p+((r : ℤ)+2)+1 ≤ p+(↑(w a)+1)) z.1,
    (total b false).anti (by omega : p+((r : ℤ)+2)+(r+2) ≤ p+(↑(w a)+1)+(r+2)) z.2⟩

def representatives (hy : ∀ a, Y a ∈ pieces b false 0 (w a))
    (hx : ∀ a, D b (Y a) ∈ pieces b false (↑(w a)+1) (↑(w a)+1)) :
    Filtered.Representatives w (total b false) where
  c := products Y
  filtered := productsZ w Y hy hx
  boundary := boundary w Y hy hx

theorem evaluation (w : I → ℕ) (hw : ∀ a, 0 < w a) (Y : I → Co b)
    (hy : ∀ a, Y a ∈ pieces b false 0 (w a))
    (hx : ∀ a, D b (Y a) ∈ pieces b false (↑(w a)+1) (↑(w a)+1))
    (hc : Commutative₂ b) :
    ∃ e : Evaluation w (total b false).pages, Formula w Y e := by
  let R := representatives w Y hy hx
  refine ⟨R.evaluation,?_⟩
  intro p q s m l hl
  let n := s.val.val + m.val
  have h : At w 0 p q n s.val := join_at s m
  have hv : R.evaluation.f 0 p q (v n s.val) =
      class₂ p q (ordered Y n.toList s.val) := by
    change R.value 0 p q _ = _
    rw [R.value_eq h.mem]
    have e : R.c (v n s.val) = ordered Y n.toList s.val := products_v Y n s.val
    rw [← e,class_eq (initial (r := 0) (R.on_mem h.mem))]
    rfl
  change Graded.mk p q (R.evaluation.f 0 p q (v n s.val)) = _
  rw [hv]
  change pack p q _ = _
  obtain ⟨_,eq,ew⟩ := orderedData w Y hy hx 0 n.toList s.val m.val
    (Multiset.coe_toList n) (fun a _ => hw a)
  refine (congrArg₂ (fun i j => pack i j (ordered Y n.toList s.val)) m.property.2 s.property.2).trans (eq.trans ?_)
  have perm := Multiset.coe_eq_coe.mp (ew.trans hl.symm)
  apply (perm.map (letters w Y)).foldr_eq'
  intro x _ y _ z
  rw [← (laws b).assoc,hc y x,(laws b).assoc]

end Prisms
end IndexGeometry.TOP05.UniversalSquareStep
