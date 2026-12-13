import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.HilbertPolynomial
import Mathlib.Order.Int.LeastGreatest
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Dimension.RankNullity
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.DOP01
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DopGrowth
import Mathlib.Tactic.Abel
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Ideal.GoingUp

noncomputable section

namespace GeoVolumeTwo.DopGrowth
open GeoVolumeTwo.Differential DOP01 DopParts
open Specs.GeoVolumeTwo.DopParts
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} {i j : ℤ} {P Q : Weyl n}

lemma monoStep (n : ℕ) : Monotone (step n) := by
  intro i j h
  apply Submodule.span_mono
  rintro _ ⟨l,hl,rfl⟩
  exact ⟨l,hl.trans h,rfl⟩

lemma unitStep (n : ℕ) : (1 : Weyl n) ∈ step n 0 :=
  Submodule.subset_span ⟨[],le_rfl,rfl⟩

lemma letterStep (x : Letter n) : letter x ∈ step n 1 := by
  apply Submodule.subset_span
  exact ⟨[x], by cases x <;> simp [degree], by simp⟩

lemma mulStep (hp : P ∈ step n i) (hq : Q ∈ step n j) : P*Q ∈ step n (i+j) := by
  induction hp using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ ha hb => rw [add_mul]; exact Submodule.add_mem _ ha hb
  | smul c _ _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ ha
  | mem p h =>
    obtain ⟨l,hl,rfl⟩ := h
    induction hq using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
    | smul c _ _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ha
    | mem q h =>
      obtain ⟨k,hk,rfl⟩ := h
      exact Submodule.subset_span ⟨l ++ k,by simpa using add_le_add hl hk,by simp⟩

lemma commLetter (x y : Letter n) :
    letter x * letter y - letter y * letter x ∈ step n 0 := by
  cases x with
  | inl x =>
    cases y with
    | inl y => change coord x * coord y - coord y * coord x ∈ _; rw [(xx x y).eq,sub_self]; simp
    | inr y =>
      change coord x * deriv y - deriv y * coord x ∈ _
      rw [dx, sub_add_cancel_left]
      split
      · exact Submodule.neg_mem _ (unitStep _)
      · simp
  | inr x =>
    cases y with
    | inr y => change deriv x * deriv y - deriv y * deriv x ∈ _; rw [(dd x y).eq,sub_self]; simp
    | inl y =>
      change deriv x * coord y - coord y * deriv x ∈ _
      rw [dx, add_sub_cancel_left]
      split
      · exact unitStep _
      · simp

lemma commStep (x : Letter n) (h : P ∈ step n i) :
    letter x * P - P * letter x ∈ step n (i-1) := by
  induction h using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb =>
    rw [mul_add,add_mul,add_sub_add_comm]
    exact Submodule.add_mem _ ha hb
  | smul c a _ ha =>
    rw [mul_smul_comm,smul_mul_assoc,← smul_sub]
    exact Submodule.smul_mem _ _ ha
  | mem p h =>
    obtain ⟨l,hl,rfl⟩ := h
    induction l generalizing i with
    | nil => simp
    | cons y l ih =>
      have e : degree .total y = 1 := by cases y <;> rfl
      rw [List.map_cons,List.sum_cons,e] at hl
      have ht : (l.map (degree .total)).sum ≤ i-1 := by omega
      have hs : (l.map letter).prod ∈ step n (i-1) := Submodule.subset_span ⟨l,ht,rfl⟩
      rw [List.map_cons,List.prod_cons]
      let T := (l.map letter).prod
      rw [show letter x * (letter y * T) - letter y * T * letter x =
        (letter x * letter y - letter y * letter x)*T +
        letter y * (letter x*T - T*letter x) by simp only [sub_mul,mul_sub,mul_assoc]; abel]
      exact Submodule.add_mem _ (monoStep n (by omega) (mulStep (commLetter x y) hs))
        (monoStep n (by omega) (mulStep (letterStep y) (ih ht)))

lemma powStep {v : Fin n → Weyl n} (hc : ∀ i j, Commute (v i) (v j))
    (hv : ∀ i, v i ∈ step n 1) (a : Fin n → ℕ) :
    powerWord v a ∈ step n (total a) := by
  induction a using exp_ind with
  | hz => simpa [powerZero,total] using unitStep n
  | hs a j ih =>
    rw [powerInc hc]
    apply monoStep n _ (mulStep (hv j) ih)
    simp [total,inc_sum,add_comm]

lemma pbwStep (a : Exp n) : pbw a ∈ step n (wt a) := by
  rw [wt,Nat.cast_add]
  exact mulStep (powStep xx (fun j => letterStep (.inl j)) a.1)
    (powStep dd (fun j => letterStep (.inr j)) a.2)

def raise (x : Letter n) (a : Exp n) : Exp n :=
  x.elim (fun j => (inc a.1 j,a.2)) (fun j => (a.1,inc a.2 j))

lemma wtRaise (x : Letter n) (a : Exp n) : wt (raise x a) = 1 + wt a := by
  cases x <;> simp [raise,wt,total,inc_sum] <;> omega

lemma leading (x : Letter n) (a : Exp n) :
    letter x * pbw a - pbw (raise x a) ∈ step n (wt a) := by
  cases x with
  | inl j => simp [raise,pbw,powerInc xx,mul_assoc,coord]
  | inr j =>
    change deriv j * (powerWord coord a.1 * powerWord deriv a.2) -
      powerWord coord a.1 * powerWord deriv (inc a.2 j) ∈ _
    rw [powerInc dd,← mul_assoc,← mul_assoc,← sub_mul]
    apply monoStep n _ (mulStep (commStep (.inr j)
      (powStep xx (fun k => letterStep (.inl k)) a.1))
      (powStep dd (fun k => letterStep (.inr k)) a.2))
    unfold wt
    omega

lemma incAdd (a b : Fin n → ℕ) (j : Fin n) : inc a j + b = inc (a+b) j := by
  funext k
  simp only [inc,Pi.add_apply]
  omega

lemma prodTop (a b : Exp n) :
    pbw a * pbw b - pbw (a+b) ∈ step n (wt a + wt b - 1) := by
  have aux (x : Letter n) (a : Exp n) (e : pbw (raise x a) = letter x * pbw a)
      (ih : pbw a * pbw b - pbw (a+b) ∈ step n (wt a + wt b - 1)) :
      pbw (raise x a) * pbw b - pbw (raise x a+b) ∈ step n (wt (raise x a) + wt b - 1) := by
    have h : raise x a + b = raise x (a+b) := by
      cases x <;> apply Prod.ext <;> simp [raise,incAdd]
    have w : wt (a+b) = wt a + wt b := by
      simp [wt,total,Finset.sum_add_distrib]
      omega
    rw [e,h,wtRaise,mul_assoc,← sub_add_sub_cancel _ (letter x * pbw (a+b)),← mul_sub]
    exact Submodule.add_mem _ (monoStep n (by omega) (mulStep (letterStep x) ih))
      (monoStep n (by omega) (leading x (a+b)))
  obtain ⟨c,d⟩ := a
  induction c using exp_ind with
  | hs c j ih =>
    exact aux (.inl j) (c,d) (by simp [raise,pbw,powerInc xx,mul_assoc,coord]) ih
  | hz =>
    induction d using exp_ind with
    | hz =>
      change pbw (0 : Exp n) * pbw b - pbw (0+b) ∈ _
      rw [zero_add,show pbw (0 : Exp n) = 1 by simp [pbw,powerZero],one_mul,sub_self]
      simp
    | hs d j ih =>
      exact aux (.inr j) (0,d) (by simp [raise,pbw,powerInc dd,powerZero,deriv]) ih

lemma wordTop (l : List (Letter n)) : ∃ a : Exp n, wt a = (l.map (degree .total)).sum ∧
    (l.map letter).prod - pbw a ∈ step n (wt a - 1) := by
  induction l with
  | nil => exact ⟨(0,0),by simp [wt,total],by simp [pbw,powerZero]⟩
  | cons x l ih =>
    obtain ⟨a,ha,hd⟩ := ih
    refine ⟨raise x a,by rw [wtRaise,ha,List.map_cons,List.sum_cons]; cases x <;> rfl,?_⟩
    rw [List.map_cons,List.prod_cons,wtRaise,← sub_add_sub_cancel _ (letter x * pbw a),← mul_sub]
    exact Submodule.add_mem _ (monoStep n (by omega) (mulStep (letterStep x) hd))
      (monoStep n (by omega) (leading x a))

lemma splitStep (n : ℕ) (i : ℤ) : step n i = step n (i-1) ⊔ layer n i := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨l,h,rfl⟩
    obtain ⟨a,ha,hd⟩ := wordTop l
    by_cases e : wt a = i
    · exact Submodule.mem_sup.mpr ⟨_,monoStep n (by omega) hd,pbw a,
        Submodule.subset_span ⟨a,e,rfl⟩,sub_add_cancel _ _⟩
    · exact (show step n (i-1) ≤ step n (i-1) ⊔ layer n i from le_sup_left)
        (Submodule.subset_span ⟨l,by omega,rfl⟩)
  · apply sup_le (monoStep n (by omega))
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl,rfl⟩
    exact pbwStep a

lemma negStep (n : ℕ) (h : i < 0) : step n i = ⊥ := by
  apply eq_bot_iff.mpr
  apply Submodule.span_le.mpr
  rintro _ ⟨l,hl,rfl⟩
  have : 0 ≤ (l.map (degree .total)).sum := by
    apply List.sum_nonneg
    intro x hx
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
    cases y <;> exact zero_le_one
  omega

lemma spanStep (n : ℕ) (i : ℤ) : step n i ≤
    Submodule.span ℂ (pbw '' {a : Exp n | wt a ≤ i}) := by
  suffices h : ∀ k : ℕ, i < k → step n i ≤
      Submodule.span ℂ (pbw '' {a : Exp n | wt a ≤ i}) from h (i.toNat+1) (by omega)
  intro k
  induction k generalizing i with
  | zero => intro h; rw [negStep n (by omega)]; exact bot_le
  | succ k ih =>
    intro h
    rw [splitStep]
    apply sup_le
    · exact (ih (i-1) (by omega)).trans (Submodule.span_mono
        (Set.image_mono (fun a (ha : wt a ≤ i-1) => show wt a ≤ i by omega)))
    · apply Submodule.span_mono
      rintro _ ⟨a,ha,rfl⟩
      exact ⟨a,ha.le,rfl⟩

theorem graded : Specs.GeoVolumeTwo.DopGrowth.graded := by
  intro n
  refine ⟨(weyl n).1,fun i => ⟨splitStep n i,?_⟩,prodTop⟩
  obtain ⟨b,hb⟩ := (weyl n).1
  have li : LinearIndependent ℂ (pbw (n := n)) := funext hb ▸ b.linearIndependent
  apply Disjoint.mono (spanStep n (i-1)) (show layer n i ≤
    Submodule.span ℂ (pbw '' {a : Exp n | wt a = i}) from ?_) (li.disjoint_span_image ?_)
  · apply Submodule.span_mono
    rintro _ ⟨a,ha,rfl⟩
    exact ⟨a,ha,rfl⟩
  · exact Set.disjoint_left.mpr fun a (ha : wt a ≤ i-1) (he : wt a = i) => by omega

open MvPolynomial in
lemma constant_of_partials (p : Poly n) (h : ∀ i, pderiv i p = 0) :
    p = C (p.coeff 0) := by
  ext m
  by_cases hm : m = 0
  · simp [hm]
  rw [coeff_C_of_ne_zero hm]
  obtain ⟨i,hi⟩ : ∃ i, m i ≠ 0 := by
    by_contra! ht
    exact hm (Finsupp.ext ht)
  have le : Finsupp.single i 1 ≤ m := by
    intro j
    by_cases hj : i = j
    · subst j; simp; omega
    · simp [hj]
  have e := coeff_pderiv (i := i) p (m - Finsupp.single i 1)
  rw [h,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply,tsub_add_cancel_of_le le] at e
  exact (mul_eq_zero.mp e.symm).resolve_right (by norm_cast)

open MvPolynomial in
lemma central (h : ∀ x : Letter n, letter x * P = P * letter x) :
    ∃ c : ℂ, P = c • (1 : Weyl n) := by
  obtain ⟨r,hinj,hx,hd,_⟩ := (weyl n).2
  have hp : ∀ i, pderiv i (r P 1) = 0 := by
    intro i
    have e := congrArg r (show deriv i * P = P * deriv i from h (.inr i))
    rw [map_mul,map_mul,hd] at e
    simpa using DFunLike.congr_fun e 1
  let c := (r P 1).coeff 0
  have hc : r P 1 = c • (1 : Poly n) := by
    rw [constant_of_partials _ hp]
    exact (Algebra.smul_def c (1 : Poly n) |>.trans (mul_one _)).symm
  refine ⟨c,hinj ?_⟩
  rw [map_smul,map_one]
  apply LinearMap.ext
  intro p
  change r P p = c • p
  induction p using MvPolynomial.induction_on with
  | C a =>
    have ea : (C a : Poly n) = a • (1 : Poly n) :=
      (Algebra.smul_def a (1 : Poly n) |>.trans (mul_one _)).symm
    rw [ea,map_smul,hc,smul_comm]
  | add p q ih ik => rw [map_add,ih,ik,smul_add]
  | mul_X p i ih =>
    have e := congrArg r (show coord i * P = P * coord i from h (.inl i))
    rw [map_mul,map_mul,hx] at e
    have eq : X i * r P p = r P (X i * p) := DFunLike.congr_fun e p
    rw [mul_comm p,← eq,ih,mul_smul_comm]

variable {M : Type*} [AddCommGroup M] [Module ℂ M] [Module (Weyl n) M]
  [IsScalarTower ℂ (Weyl n) M] {V : Submodule ℂ M}

lemma genMono (n : ℕ) [Module (Weyl n) M] (V : Submodule ℂ M) :
    Monotone (generated n V) := by
  intro i j h
  apply Submodule.span_mono
  rintro _ ⟨p,hp,v,hv,rfl⟩
  exact ⟨p,monoStep n h hp,v,hv,rfl⟩

lemma genZero (n : ℕ) [Module (Weyl n) M] (V : Submodule ℂ M) : V ≤ generated n V 0 := by
  intro v hv
  exact Submodule.subset_span ⟨1,unitStep n,v,hv,(one_smul _ _).symm⟩

lemma genAct (hp : P ∈ step n i) {s : M} (hs : s ∈ generated n V j) :
    P • s ∈ generated n V (i+j) := by
  induction hs using Submodule.span_induction with
  | mem t h =>
    obtain ⟨q,hq,v,hv,rfl⟩ := h
    exact Submodule.subset_span ⟨_,mulStep hp hq,v,hv,(mul_smul _ _ _).symm⟩
  | zero => simp
  | add a b _ _ ha hb => rw [smul_add]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha =>
    rw [← IsScalarTower.algebraMap_smul (Weyl n) c a,← mul_smul,
      ← Algebra.commutes, mul_smul, IsScalarTower.algebraMap_smul]
    exact Submodule.smul_mem _ _ ha

lemma detect (hv : V ≠ ⊥) (k : ℕ) (hp : P ∈ step n k)
    (h : ∀ v ∈ generated n V k, P • v = 0) : P = 0 := by
  induction k generalizing P with
  | zero =>
    have hc (x : Letter n) := commStep x hp
    have he (x : Letter n) : letter x * P = P * letter x := by
      have e := hc x
      rw [negStep n (by norm_num),Submodule.mem_bot,sub_eq_zero] at e
      exact e
    obtain ⟨c,rfl⟩ := central he
    obtain ⟨v,hv',hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hv
    have e := h v (genZero n V hv')
    rw [smul_assoc,one_smul] at e
    rw [(smul_eq_zero.mp e).resolve_right hne,zero_smul]
  | succ k ih =>
    have he (x : Letter n) : letter x * P = P * letter x := by
      apply sub_eq_zero.mp
      apply ih (monoStep n (by omega) (commStep x hp))
      intro v hmem
      rw [sub_smul,mul_smul,mul_smul,h _ (genMono n V (by omega) hmem),
        h _ (genMono n V (by omega) (genAct (letterStep x) hmem)),smul_zero,sub_zero]
    obtain ⟨c,rfl⟩ := central he
    exact ih (Submodule.smul_mem _ _ (monoStep n (by omega) (unitStep n)))
      (fun v mem => h v (genMono n V (by omega) mem))

lemma exhaustiveStep (P : Weyl n) : ∃ i, P ∈ step n i := by
  have ht := spansW n (show P ∈ (⊤ : Submodule ℂ (Weyl n)) from trivial)
  induction ht using Submodule.span_induction with
  | mem p h =>
    obtain ⟨a,rfl⟩ := h
    exact ⟨_,pbwStep a⟩
  | zero => exact ⟨0,Submodule.zero_mem _⟩
  | add a b _ _ ha hb =>
    obtain ⟨i,hi⟩ := ha
    obtain ⟨j,hj⟩ := hb
    exact ⟨max i j,Submodule.add_mem _ (monoStep n (le_max_left _ _) hi)
      (monoStep n (le_max_right _ _) hj)⟩
  | smul c a _ ha =>
    obtain ⟨i,hi⟩ := ha
    exact ⟨i,Submodule.smul_mem _ c hi⟩

lemma goodGenerated (hf : Module.Finite ℂ V)
    (ht : Submodule.span (Weyl n) (V : Set M) = ⊤) :
    WeylGood n .total M (generated n V) := by
  refine ⟨genMono n V,?_,⟨-1,?_⟩,fun _ _ _ hp _ hs => genAct hp hs,?_⟩
  · intro v
    have h : v ∈ Submodule.span (Weyl n) (V : Set M) := by rw [ht]; trivial
    induction h using Submodule.span_induction with
    | mem s hs => exact ⟨0, genZero n V hs⟩
    | zero => exact ⟨0,Submodule.zero_mem _⟩
    | add a b _ _ ha hb =>
      obtain ⟨i,hi⟩ := ha
      obtain ⟨j,hj⟩ := hb
      exact ⟨max i j,Submodule.add_mem _ (genMono n V (le_max_left _ _) hi)
        (genMono n V (le_max_right _ _) hj)⟩
    | smul p a _ ha =>
      obtain ⟨i,hi⟩ := ha
      obtain ⟨j,hj⟩ := exhaustiveStep p
      exact ⟨_,genAct hj hi⟩
  · apply eq_bot_iff.mpr
    apply Submodule.span_le.mpr
    rintro _ ⟨p,hp,v,hv,rfl⟩
    rw [negStep n (by norm_num),Submodule.mem_bot] at hp
    simp [hp]
  · let r := Module.finrank ℂ V
    let b := Module.finBasis ℂ V
    let v : Fin r → M := fun j => (b j).val
    refine ⟨r,fun _ => 0,v,fun j => genZero n V (b j).property,?_⟩
    intro t s hs
    suffices h : ∃ a : Fin r → Weyl n, (∀ j, a j ∈ step n t) ∧ s = ∑ j, a j • v j by
      obtain ⟨a,ha,he⟩ := h
      exact ⟨a,fun j => by simpa using ha j,by rw [he,sub_self]; simp⟩
    induction hs using Submodule.span_induction with
    | mem s h =>
      obtain ⟨p,hp,u,hu,rfl⟩ := h
      let w : V := ⟨u,hu⟩
      let c := b.repr w
      refine ⟨fun j => c j • p,fun j => Submodule.smul_mem _ _ hp,?_⟩
      have e : (∑ j, c j • v j) = u := by
        have he := congrArg V.subtype (b.sum_repr w)
        rw [map_sum] at he
        simp only [map_smul] at he
        exact he
      rw [← e,Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [smul_assoc,smul_comm]
    | zero => exact ⟨fun _ => 0,fun _ => Submodule.zero_mem _,by simp⟩
    | add s z _ _ hs hz =>
      obtain ⟨a,ha,ea⟩ := hs
      obtain ⟨b,hb,eb⟩ := hz
      exact ⟨fun j => a j + b j,fun j => Submodule.add_mem _ (ha j) (hb j),
        by simp only [add_smul,Finset.sum_add_distrib,ea,eb]⟩
    | smul c s _ hs =>
      obtain ⟨a,ha,ea⟩ := hs
      exact ⟨fun j => c • a j,fun j => Submodule.smul_mem _ c (ha j),
        by simp only [smul_assoc,ea,Finset.smul_sum]⟩

theorem embedding : Specs.GeoVolumeTwo.DopGrowth.embedding := by
  intro n M _ _ _ _ V hf hv ht
  refine ⟨goodGenerated hf ht,fun i => ?_⟩
  let f : step n i →ₗ[ℂ] (generated n V i →ₗ[ℂ] generated n V (2*i)) :=
    { toFun := fun P =>
        { toFun := fun v => ⟨P.val • v.val,genMono n V (by omega) (genAct P.property v.property)⟩
          map_add' := fun a b => Subtype.ext (smul_add _ _ _)
          map_smul' := fun c v => Subtype.ext (smul_comm _ _ _) }
      map_add' := fun P Q => LinearMap.ext fun v => Subtype.ext (add_smul _ _ _)
      map_smul' := fun c P => LinearMap.ext fun v => Subtype.ext (smul_assoc _ _ _) }
  refine ⟨f,?_,fun _ _ => rfl⟩
  intro P Q h
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply detect hv i (Submodule.sub_mem _ P.property Q.property)
  intro v hv'
  rw [sub_smul,sub_eq_zero]
  exact congrArg Subtype.val (DFunLike.congr_fun h ⟨v,hv'⟩)

lemma cumulative {F : ℤ → Submodule ℂ M} (hm : Monotone F)
    (hf : ∀ i, Module.Finite ℂ (F i)) (b : ℤ) (hb : F b = ⊥) (i : ℤ) :
    extendedHilbert F b i = Module.finrank ℂ (F i) := by
  have low (j : ℤ) (hj : j ≤ b) : extendedHilbert F b j = Module.finrank ℂ (F j) := by
    have hz : F j = ⊥ := eq_bot_iff.mpr ((hm hj).trans hb.le)
    rw [hz]; simp [extendedHilbert,Finset.Ioc_eq_empty_of_le hj]
  induction i using Int.inductionOn' _ b with
  | zero => exact low b le_rfl
  | pred k hk _ => exact low _ (by omega)
  | succ k hk ih =>
    have hi : Finset.Ioc b (k+1) = insert (k+1) (Finset.Ioc b k) := by
      ext j
      simp only [Finset.mem_Ioc,Finset.mem_insert]
      omega
    unfold extendedHilbert at *
    rw [hi,Finset.sum_insert (by simp),ih]
    have e := ((F k).comap (F (k+1)).subtype).finrank_quotient_add_finrank
    rw [(Submodule.comapSubtypeEquivOfLe (hm (show k ≤ k+1 by omega))).finrank_eq] at e
    unfold piece
    rw [add_sub_cancel_right]
    exact e

abbrev Box (n k : ℕ) := (Fin n → Fin (k+1)) × (Fin n → Fin (k+1))
def exps {k : ℕ} (a : Box n k) : Exp n := (fun j => a.1 j,fun j => a.2 j)

lemma boxSpan (n : ℕ) (i : ℤ) : step n i ≤
    Submodule.span ℂ (Set.range (fun a : Box n i.toNat => pbw (exps a))) := by
  apply (spanStep n i).trans
  apply Submodule.span_mono
  rintro _ ⟨a,ha,rfl⟩
  change (↑(total a.1 + total a.2) : ℤ) ≤ i at ha
  refine ⟨(fun j => ⟨a.1 j,?_⟩,fun j => ⟨a.2 j,?_⟩),rfl⟩
  · have hj : a.1 j ≤ total a.1 := Finset.single_le_sum (f := a.1)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    omega
  · have hj : a.2 j ≤ total a.2 := Finset.single_le_sum (f := a.2)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    omega

lemma finiteStep (n : ℕ) (i : ℤ) : Module.Finite ℂ (step n i) := by
  have := Module.Finite.span_of_finite ℂ (Set.finite_range (fun a : Box n i.toNat => pbw (exps a)))
  exact Submodule.finiteDimensional_of_le (boxSpan n i)

variable {F H : ℤ → Submodule ℂ M}
lemma exactPresentation (h : WeylGood n .total M F) :
    ∃ r : ℕ, ∃ d : Fin r → ℤ, ∃ v : Fin r → M, (∀ j, v j ∈ F (d j)) ∧
      ∀ t, ∀ s ∈ F t, ∃ a : Fin r → Weyl n,
        (∀ j, a j ∈ step n (t - d j)) ∧ s = ∑ j, a j • v j := by
  obtain ⟨hm,_,⟨b,hb⟩,_,r,d,v,hv,hg⟩ := h
  refine ⟨r,d,v,hv,?_⟩
  intro t
  induction t using Int.inductionOn' _ b with
  | zero =>
    intro s hs
    rw [hb,Submodule.mem_bot] at hs
    exact ⟨fun _ => 0,fun _ => Submodule.zero_mem _,by simp [hs]⟩
  | pred k hk _ =>
    intro s hs
    have hz : s = 0 := (Submodule.mem_bot ℂ).mp (hb.le (hm (by omega : k-1 ≤ b) hs))
    exact ⟨fun _ => 0,fun _ => Submodule.zero_mem _,by simp [hz]⟩
  | succ k hk ih =>
    intro s hs
    obtain ⟨a,ha,he⟩ := hg _ s hs
    rw [add_sub_cancel_right] at he
    obtain ⟨c,hc,ec⟩ := ih _ he
    refine ⟨fun j => c j + a j,fun j =>
      Submodule.add_mem _ (monoStep n (by omega) (hc j)) (ha j),?_⟩
    simp only [add_smul,Finset.sum_add_distrib,← ec,sub_add_cancel]

lemma finiteGood (h : WeylGood n .total M F) (i : ℤ) : Module.Finite ℂ (F i) := by
  obtain ⟨r,d,v,hv,hg⟩ := exactPresentation h
  have hf (j : Fin r) := finiteStep n (i-d j)
  let f : (∀ j, step n (i-d j)) →ₗ[ℂ] F i :=
    { toFun := fun a => ⟨∑ j, (a j).val • v j, Submodule.sum_mem _ fun j _ => by
        simpa using h.2.2.2.1 _ _ _ (a j).property _ (hv j)⟩
      map_add' := fun a b => Subtype.ext (by simp [add_smul,Finset.sum_add_distrib])
      map_smul' := fun c a => Subtype.ext (by simp [smul_assoc,Finset.smul_sum]) }
  apply Module.Finite.of_surjective f
  intro s
  obtain ⟨a,ha,he⟩ := hg i s s.property
  exact ⟨fun j => ⟨a j,ha j⟩,Subtype.ext he.symm⟩

lemma compareGood (h : WeylGood n .total M F) (g : WeylGood n .total M H) :
    ∃ c : ℕ, ∀ i : ℤ, F i ≤ H (i+c) := by
  obtain ⟨r,d,v,_,hg⟩ := exactPresentation h
  choose k hk using fun j => g.2.1 (v j)
  let c := ∑ j, (k j-d j).toNat
  refine ⟨c,fun i s hs => ?_⟩
  obtain ⟨a,ha,he⟩ := hg i s hs
  rw [he]
  apply Submodule.sum_mem
  intro j _
  have hc : (k j-d j).toNat ≤ c := Finset.single_le_sum (f := fun j => (k j-d j).toNat)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  exact g.1 (by omega) (g.2.2.2.1 _ _ _ (ha j) _ (hk j))

lemma dimUpper (n : ℕ) [Module (Weyl n) M] (F : ℤ → Submodule ℂ M) :
    supportDim n F ≤ ↑(2*n) := by
  apply (ringKrullDim_quotient_le (ann n F)).trans
  unfold Symbols
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,ringKrullDim_eq_zero_of_field]
  simp [Letter,Nat.card_eq_fintype_card,two_mul]

lemma boxLower (n k : ℕ) :
    (k+1)^(2*n) ≤ Module.finrank ℂ (step n (↑(2*n*k))) := by
  have hf := finiteStep n (↑(2*n*k))
  have hw (a : Box n k) : wt (exps a) ≤ ↑(2*n*k) := by
    have ht (b : Fin n → Fin (k+1)) : (∑ j, (b j).val) ≤ n*k := by
      simpa using (Finset.sum_le_sum (s := Finset.univ)
        (f := fun j => (b j).val) (g := fun _ => k) (fun j _ => Nat.le_of_lt_succ (b j).isLt))
    simp only [wt,total,exps,Int.ofNat_le]
    rw [mul_assoc,two_mul]
    exact add_le_add (ht _) (ht _)
  let v : Box n k → step n (↑(2*n*k)) := fun a =>
    ⟨pbw (exps a),monoStep n (hw a) (pbwStep _)⟩
  have hi : Function.Injective (exps (n := n) (k := k)) := by
    intro a b hab
    exact Prod.ext (funext fun i => Fin.ext (congrFun (congrArg Prod.fst hab) i))
      (funext fun i => Fin.ext (congrFun (congrArg Prod.snd hab) i))
  obtain ⟨b,hb⟩ := (weyl n).1
  have li : LinearIndependent ℂ (pbw (n := n)) := funext hb ▸ b.linearIndependent
  have hv : LinearIndependent ℂ v :=
    LinearIndependent.of_comp (step n (↑(2*n*k))).subtype (li.comp exps hi)
  simpa [Box,Fintype.card_fun,two_mul,pow_add] using hv.fintype_card_le_finrank

open Filter Polynomial in
lemma degreeCompare {p q : Polynomial ℚ} (hp : 0 < p.leadingCoeff)
    (h : ∀ᶠ i : ℕ in atTop, p.eval (i : ℚ) ≤ q.eval (i : ℚ)) :
    p.natDegree ≤ q.natDegree := by
  by_contra! he
  have hd := degree_lt_degree he
  have hpos : 0 < (p-q).degree := by
    rw [degree_sub_eq_left_of_degree_lt hd]
    simpa using (degree_lt_degree (p := (1 : Polynomial ℚ)) (q := p) (by simp; omega))
  have hlim := (p-q).tendsto_atTop_of_leadingCoeff_nonneg hpos
    (by rw [leadingCoeff_sub_of_degree_lt hd]; exact hp.le)
  obtain ⟨i,hi,hi'⟩ := (h.and ((hlim.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_gt_atTop 0))).exists
  exact (not_lt_of_ge hi) (sub_pos.mp (by simpa using hi'))


open Filter Polynomial in
lemma growth_le {d e : ℕ} (h : WeylGood n .total M F) (g : WeylGood n .total M H)
    (hd : growth F d) (he : growth H e) : d ≤ e := by
  obtain ⟨c,hc⟩ := compareGood h g
  obtain ⟨_,_,p,hp,rfl,N,hN⟩ := hd
  obtain ⟨hf,_,q,_,rfl,L,hL⟩ := he
  suffices ht : p.natDegree ≤ (q.comp (X + C (c:ℚ))).natDegree by rw [natDegree_comp,natDegree_add_C,natDegree_X,mul_one] at ht; exact ht
  apply degreeCompare hp
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop L] with i hi hj
  rw [eval_comp,eval_add,eval_X,eval_C,← Nat.cast_add,hN i hi,hL _ (by omega)]
  have := hf ((i : ℤ)+c)
  push_cast
  exact_mod_cast Submodule.finrank_mono (hc i)

lemma genEstimate (hf : Module.Finite ℂ V) (hv : V ≠ ⊥)
    (ht : Submodule.span (Weyl n) (V : Set M) = ⊤) (k : ℕ) :
    (k+1)^(2*n) ≤ Module.finrank ℂ (generated n V (↑(2*n*k))) *
      Module.finrank ℂ (generated n V (↑(2*(2*n*k)))) := by
  obtain ⟨h,he⟩ := embedding n M V hf hv ht
  obtain ⟨f,hi,_⟩ := he (2*n*k)
  have hfin := finiteGood h
  have e := LinearMap.finrank_le_finrank_of_injective hi
  rw [Module.finrank_linearMap] at e
  apply (boxLower n k).trans
  rw [show (↑(2*(2*n*k)) : ℤ) = 2 * ↑(2*n*k) by omega]
  exact e

open Filter Polynomial in
lemma growthLower {d : ℕ} (hf : Module.Finite ℂ V) (hv : V ≠ ⊥)
    (ht : Submodule.span (Weyl n) (V : Set M) = ⊤)
    (hd : growth (generated n V) d) : n ≤ d := by
  by_cases hn : n = 0
  · omega
  obtain ⟨_,_,p,hp,rfl,N,hN⟩ := hd
  let q (m : ℕ) := p.comp (C (m:ℚ) * X)
  have hq (m : ℕ) : (q m).natDegree ≤ p.natDegree := by
    apply natDegree_comp_le.trans
    have hu : (C (m:ℚ) * X).natDegree ≤ 1 := natDegree_mul_le.trans (by simp)
    simpa using Nat.mul_le_mul_left p.natDegree hu
  have hdeg : ((X + 1 : Polynomial ℚ) ^ (2*n)).natDegree ≤
      (q (2*n) * q (2*(2*n))).natDegree := by
    apply degreeCompare (by have hm : (X + 1 : Polynomial ℚ).Monic := by simpa using monic_X_add_C (1:ℚ)
                            rw [(hm.pow _).leadingCoeff]; norm_num)
    filter_upwards [eventually_ge_atTop N] with k hk
    have hi : N ≤ 2*n*k := hk.trans (Nat.le_mul_of_pos_left _ (by omega))
    have hj : N ≤ 2*(2*n)*k := hk.trans (Nat.le_mul_of_pos_left _ (by omega))
    simp only [q,eval_pow,eval_add,eval_X,eval_one,eval_mul,eval_comp,eval_C,
      ← Nat.cast_mul,hN _ hi,hN _ hj]
    rw [mul_assoc 2 (2*n) k]
    exact_mod_cast genEstimate hf hv ht k
  have he := hdeg.trans (natDegree_mul_le.trans (add_le_add (hq _) (hq _)))
  simp at he
  omega

lemma generatingSpace (n : ℕ) [Module (Weyl n) M] [Module.Finite (Weyl n) M] [Nontrivial M] :
    ∃ V : Submodule ℂ M, Module.Finite ℂ V ∧ V ≠ ⊥ ∧ Submodule.span (Weyl n) (V : Set M) = ⊤ := by
  obtain ⟨s,hs⟩ := Module.Finite.fg_top (R := Weyl n) (M := M)
  let V := Submodule.span ℂ (s : Set M)
  have he : Submodule.span (Weyl n) (V : Set M) = ⊤ := by
    apply top_unique
    rw [← hs]
    exact Submodule.span_mono (show (s : Set M) ⊆ V from Submodule.subset_span)
  refine ⟨V,Module.Finite.span_of_finite _ s.finite_toSet,?_,he⟩
  intro hz
  rw [hz] at he
  change Submodule.span (Weyl n) ({0} : Set M) = ⊤ at he
  rw [Submodule.span_singleton_eq_bot.mpr rfl] at he
  exact bot_ne_top he

/-- Reduction to the Hilbert polynomial theorem for the extension by
one variable. This lemma alone does not supply that theorem. -/
lemma bound_of_extendedHilbert [Nontrivial M] [Module.Finite (Weyl n) M]
    (hilb : ∀ F, WeylGood n .total M F →
      ∃ b : ℤ, F b = ⊥ ∧ ∃ p : Polynomial ℚ, 0 < p.leadingCoeff ∧
        supportDim n F = ↑p.natDegree ∧
        ∃ N : ℕ, ∀ i : ℕ, N ≤ i → p.eval (i : ℚ) = (extendedHilbert F b i : ℚ)) :
    ∃ d : ℕ, n ≤ d ∧ d ≤ 2*n ∧
      ∀ F, WeylGood n .total M F → growth F d ∧ supportDim n F = d := by
  have aux (F) (h : WeylGood n .total M F) :
      ∃ d, growth F d ∧ supportDim n F = d := by
    obtain ⟨b,hb,p,hp,hd,N,hN⟩ := hilb F h
    have hc := cumulative h.1 (finiteGood h)
    exact ⟨p.natDegree,⟨finiteGood h,hc,p,hp,rfl,N,fun i hi => by
      rw [hN i hi,hc b hb]⟩,hd⟩
  obtain ⟨V,hf,hv,ht⟩ := generatingSpace (M := M) n
  have g := goodGenerated hf ht
  obtain ⟨d,hd,he⟩ := aux _ g
  refine ⟨d,growthLower hf hv ht hd,?_,?_⟩
  · have hu := dimUpper n (generated n V)
    rw [he] at hu
    exact_mod_cast hu
  · intro F h
    obtain ⟨e,he,hs⟩ := aux F h
    have eq := le_antisymm (growth_le g h hd he) (growth_le h g he hd)
    exact eq.symm ▸ (show growth F e ∧ supportDim n F = e from ⟨he,hs⟩)

lemma firstLayer [Nontrivial M] (h : WeylGood n .total M F) :
    ∃ j, F j ≠ ⊥ ∧ F (j-1) = ⊥ := by
  obtain ⟨b,hb⟩ := h.2.2.1
  obtain ⟨v,hv⟩ := exists_ne (0 : M)
  obtain ⟨k,hk⟩ := h.2.1 v
  have hne : F k ≠ ⊥ := fun e => hv ((Submodule.mem_bot ℂ).mp (e.le hk))
  obtain ⟨j,hj,hm⟩ := Int.exists_least_of_bdd (P := fun i => F i ≠ ⊥)
    ⟨b,fun i hi => le_of_not_gt (fun e => hi (eq_bot_iff.mpr ((h.1 e.le).trans hb.le)))⟩
    ⟨k,hne⟩
  exact ⟨j,hj,by by_contra he; exact (show ¬j ≤ j-1 by omega) (hm _ he)⟩

lemma wt_zero {a : Exp n} (h : wt a = 0) : a = 0 := by
  unfold wt at h
  apply Prod.ext
  · funext j
    have hj : a.1 j ≤ total a.1 := Finset.single_le_sum (f := a.1)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    change a.1 j = 0
    omega
  · funext j
    have hj : a.2 j ≤ total a.2 := Finset.single_le_sum (f := a.2)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    change a.2 j = 0
    omega

lemma dimNonneg [Nontrivial M] (h : WeylGood n .total M F) : 0 ≤ supportDim n F := by
  classical
  obtain ⟨j,hj,hz⟩ := firstLayer h
  obtain ⟨v,hv,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hj
  have ha : ann n F ≤ RingHom.ker (MvPolynomial.constantCoeff (σ := Letter n) (R := ℂ)) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,s,c,hs,rfl,hp⟩
    by_cases hi : i = 0
    · subst i
      have e := hp j v hv
      rw [zero_add,hz,Submodule.mem_bot] at e
      have he : ∑ a ∈ s, c a • pbw a = (∑ a ∈ s, c a) • (1 : Weyl n) := by
        rw [Finset.sum_smul]
        exact Finset.sum_congr rfl fun a hmem => by simp [wt_zero (hs a hmem),pbw,powerZero]
      rw [he,smul_assoc,one_smul] at e
      have ec := (smul_eq_zero.mp e).resolve_right hne
      have eq : ∑ a ∈ s, c a • symbol a = (∑ a ∈ s, c a) • symbol (0 : Exp n) := by
        rw [Finset.sum_smul]
        exact Finset.sum_congr rfl fun a hmem => by rw [wt_zero (hs a hmem)]
      rw [eq,ec,zero_smul]
      exact Ideal.zero_mem _
    · apply RingHom.mem_ker.mpr
      rw [map_sum]
      apply Finset.sum_eq_zero
      intro a hm
      have hn : Finsupp.equivFunOnFinite.symm (Sum.elim a.1 a.2) ≠ 0 := by
        intro e
        have he := congrArg Finsupp.equivFunOnFinite e
        rw [Equiv.apply_symm_apply] at he
        have ha : a = 0 := Prod.ext (funext fun l => congrFun he (.inl l))
          (funext fun l => congrFun he (.inr l))
        exact hi (by rw [← hs a hm,ha]; simp [wt,total])
      rw [Algebra.smul_def,map_mul,symbol,MvPolynomial.constantCoeff_monomial,ite_eq_right hn,mul_zero]
  apply zero_le_ringKrullDim_iff_nontrivial.mpr
  apply Ideal.Quotient.nontrivial_iff.mpr
  intro e
  have he := ha (show (1 : Symbols n) ∈ ann n F by rw [e]; trivial)
  simpa using RingHom.mem_ker.mp he

lemma zeroVariables [Module (Weyl 0) M] [IsScalarTower ℂ (Weyl 0) M] [Nontrivial M]
    (h : WeylGood 0 .total M F) : growth F 0 ∧ supportDim 0 F = 0 := by
  have hstep (t : ℤ) : step 0 t ≤ step 0 0 := by
    apply (spanStep 0 t).trans
    apply Submodule.span_le.mpr
    rintro _ ⟨a,_,rfl⟩
    exact monoStep 0 (by simp [wt,total]) (pbwStep a)
  obtain ⟨r,d,v,hv,hg⟩ := exactPresentation h
  let k := ∑ j, (d j).toNat
  have he (i : ℤ) (hi : (k : ℤ) ≤ i) : F i = ⊤ := by
    apply top_unique
    intro s _
    obtain ⟨t,ht⟩ := h.2.1 s
    obtain ⟨a,ha,hs⟩ := hg t s ht
    rw [hs]
    apply Submodule.sum_mem
    intro j _
    have hj : (d j).toNat ≤ k := Finset.single_le_sum (f := fun j => (d j).toNat)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    exact h.1 (by omega) (h.2.2.2.1 _ _ _ (hstep _ (ha j)) _ (hv j))
  have hf := finiteGood h
  have ht := hf k
  rw [he _ le_rfl] at ht
  have : Module.Finite ℂ M := Module.Finite.of_surjective
    (⊤ : Submodule ℂ M).subtype (fun s => ⟨⟨s,trivial⟩,rfl⟩)
  refine ⟨⟨hf,cumulative h.1 hf,Polynomial.C (Module.finrank ℂ M : ℚ),?_,by simp,k,?_⟩,
    le_antisymm (by simpa using dimUpper 0 F) (dimNonneg h)⟩
  · rw [Polynomial.leadingCoeff_C]
    exact_mod_cast Module.finrank_pos (R := ℂ) (M := M)
  · intro i hi
    rw [he _ (by omega),Polynomial.eval_C,finrank_top]

/-- The degree i component after adjoining the variable t. Index j
corresponds to t^(i-j) times the original degree j summand. -/
abbrev extendedPiece (F : ℤ → Submodule ℂ M) (b i : ℤ) :=
  ∀ j : Finset.Ioc b i, piece F j.val

lemma extendedRank (h : WeylGood n .total M F) (b i : ℤ) :
    Module.finrank ℂ (extendedPiece F b i) = extendedHilbert F b i := by
  have hf := finiteGood h
  unfold extendedPiece extendedHilbert
  rw [Module.finrank_pi_fintype]
  exact Finset.sum_attach (Finset.Ioc b i) (fun j => Module.finrank ℂ (piece F j))

open AlgebraicGeometry CategoryTheory in
lemma projectiveTransfer [Nontrivial M] (h : WeylGood n .total M F)
    (b : ℤ) (hb : F b = ⊥)
    {X : Scheme.{0}} [CompactSpace X] {p : X ⟶ Spec (CommRingCat.of ℂ)}
    (hp : ClassicallyProjective p) {L : LineBundle X} (hL : IsAmple L)
    {G : X.Modules} (hg : IsCoherent G)
    (hs : topologicalKrullDim (sheafSupport G) = supportDim n F)
    (ht : ∃ N : ℕ, ∀ i : ℕ, N ≤ i → Nonempty (extendedPiece F b i ≃ₗ[ℂ]
      (baseCohomology p ⊤ 0).obj (tensor G (intPower L.val i)))) :
    ∃ q : Polynomial ℚ, 0 < q.leadingCoeff ∧ supportDim n F = ↑q.natDegree ∧
      ∃ N : ℕ, ∀ i : ℕ, N ≤ i → q.eval (i : ℚ) = (extendedHilbert F b i : ℚ) := by
  obtain ⟨q,_,⟨N,hN⟩,hz,hq,_⟩ := HilbertPolynomial.result p hp L hL G hg
  obtain ⟨K,hK⟩ := ht
  have he (i : ℕ) (hi : max N K ≤ i) : q.eval (i : ℚ) = (extendedHilbert F b i : ℚ) := by
    obtain ⟨e⟩ := hK i (by omega)
    rw [hN i (by omega),cohomologyDimension,← e.finrank_eq,extendedRank h]
  have hn : ¬ CategoryTheory.Limits.IsZero G := by
    intro hzero
    obtain ⟨j,hj,_⟩ := firstLayer h
    let i := max (max N K) j.toNat
    have ht := he i (le_max_left _ _)
    rw [hz hzero,Polynomial.eval_zero,cumulative h.1 (finiteGood h) b hb] at ht
    have hf := finiteGood h i
    have hne : F i ≠ ⊥ := fun e => hj (eq_bot_iff.mpr ((h.1
      (show j ≤ (i : ℤ) by unfold i; omega)).trans e.le))
    obtain ⟨v,hv,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have : Nontrivial (F i) := ⟨⟨⟨v,hv⟩,0,fun e => hne (congrArg Subtype.val e)⟩⟩
    have := Module.finrank_pos (R := ℂ) (M := F i)
    exact this.ne' (by exact_mod_cast ht.symm)
  exact ⟨q,(hq hn).2,hs.symm.trans (hq hn).1,max N K,he⟩

end GeoVolumeTwo.DopGrowth

namespace GeoVolumeTwo.DopGrowth
/-! The direct sum of the quotients carries the action of the polynomial
symbol algebra. Its kernel is tested degree by degree on representatives. -/
open GeoVolumeTwo.Differential DOP01 DopParts
open DirectSum
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
  [Module (Weyl n) M] [IsScalarTower ℂ (Weyl n) M]
  {F : ℤ → Submodule ℂ M}

abbrev Gr (F : ℤ → Submodule ℂ M) := ⨁ j : ℤ, piece F j

def cls (F : ℤ → Submodule ℂ M) (j : ℤ) : F j →ₗ[ℂ] Gr F :=
  (lof ℂ ℤ (piece F) j).comp ((F (j-1)).comap (F j).subtype).mkQ

lemma cls_zero {i : ℤ} (v : F i) : cls F i v = 0 ↔ v.val ∈ F (i-1) := by
  change lof ℂ ℤ (piece F) i (Submodule.Quotient.mk v) = 0 ↔ _
  constructor
  · intro h
    have e := congrArg (component ℂ ℤ (piece F) i) h
    rw [component.lof_self,map_zero] at e
    exact (Submodule.Quotient.mk_eq_zero ((F (i-1)).comap (F i).subtype)).mp e
  · intro h
    rw [(Submodule.Quotient.mk_eq_zero ((F (i-1)).comap (F i).subtype)).mpr h,map_zero]

lemma cls_eq {i j : ℤ} {u : F i} {v : F j} (e : i = j) (h : u.val - v.val ∈ F (j-1)) :
    cls F i u = cls F j v := by
  subst i
  apply sub_eq_zero.mp
  rw [← map_sub (cls F j),cls_zero]
  exact h

lemma gr_ext {f g : Module.End ℂ (Gr F)}
    (e : ∀ i (v : F i), f (cls F i v) = g (cls F i v)) : f = g := by
  apply DirectSum.linearMap_ext
  intro i
  apply LinearMap.ext
  intro x
  obtain ⟨v,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact e i v

variable (h : WeylGood n .total M F)
def onReps (a : Exp n) (j : ℤ) : F j →ₗ[ℂ] F (wt a+j) where
  toFun v := ⟨pbw a • v.val,h.2.2.2.1 _ _ _ (pbwStep a) _ v.property⟩
  map_add' _ _ := Subtype.ext (smul_add _ _ _)
  map_smul' _ _ := Subtype.ext (smul_comm _ _ _)

lemma lowerAct (a : Exp n) (j : ℤ) : (F (j-1)).comap (F j).subtype ≤
    LinearMap.ker ((cls F (wt a+j)).comp (onReps h a j)) := by
  intro v hv
  change cls F (wt a+j) (onReps h a j v) = 0
  rw [cls_zero,add_sub_assoc]
  exact h.2.2.2.1 _ _ _ (pbwStep a) _ hv

def layerAct (a : Exp n) (j : ℤ) : piece F j →ₗ[ℂ] Gr F :=
  ((F (j-1)).comap (F j).subtype).liftQ (τ₁₂ := RingHom.id ℂ) (M₂ := Gr F)
    ((cls F (wt a+j)).comp (onReps h a j)) (lowerAct h a j)

def monoAct (a : Exp n) : Module.End ℂ (Gr F) :=
  DirectSum.toModule ℂ ℤ (Gr F) (M := piece F) (layerAct h a)

lemma monoAct_cls (a : Exp n) (i : ℤ) (v : F i) :
    monoAct h a (cls F i v) = cls F (wt a+i) (onReps h a i v) := by
  unfold cls monoAct
  rw [LinearMap.comp_apply,DirectSum.toModule_lof]
  rfl

lemma wt_add (a b : Exp n) : wt (a+b) = wt a + wt b := by
  simp [wt,total,Finset.sum_add_distrib]
  omega

lemma monoAct_mul (a b : Exp n) : monoAct h (a+b) = monoAct h a * monoAct h b := by
  apply gr_ext
  intro i v
  rw [Module.End.mul_apply,monoAct_cls,monoAct_cls,monoAct_cls]
  symm
  apply cls_eq (by rw [wt_add,add_assoc])
  change pbw a • pbw b • v.val - pbw (a+b) • v.val ∈ _
  rw [← mul_smul,← sub_smul,wt_add,show wt a + wt b + i - 1 = wt a + wt b - 1 + i by omega]
  exact h.2.2.2.1 _ _ _ (prodTop a b) _ v.property

lemma monoAct_one : monoAct h (0 : Exp n) = 1 := by
  apply gr_ext
  intro i v
  rw [Module.End.one_apply,monoAct_cls]
  apply cls_eq (by simp [wt,total])
  change pbw (0 : Exp n) • v.val - v.val ∈ _
  simp [pbw,powerZero]

abbrev unpack (a : Letter n →₀ ℕ) : Exp n :=
  (fun j => a (.inl j), fun j => a (.inr j))

def monoidAction : Multiplicative (Letter n →₀ ℕ) →* Module.End ℂ (Gr F) where
  toFun a := monoAct h (unpack a.toAdd)
  map_one' := monoAct_one h
  map_mul' a b := monoAct_mul h (unpack a.toAdd) (unpack b.toAdd)

def symbolAction : Symbols n →ₐ[ℂ] Module.End ℂ (Gr F) :=
  AddMonoidAlgebra.lift ℂ _ _ (monoidAction h)

lemma action_symbol (a : Exp n) : symbolAction h (symbol a) = monoAct h a := by
  unfold symbolAction symbol
  rw [← MvPolynomial.single_eq_monomial,AddMonoidAlgebra.lift_single,one_smul]
  rfl

lemma expansion (p : Symbols n) :
    ∃ (s : Finset (Exp n)) (c : Exp n → ℂ), p = ∑ a ∈ s, c a • symbol a := by
  have hspan : p ∈ Submodule.span ℂ (Set.range (symbol (n := n))) := by
    have he : (⊤ : Submodule ℂ (Symbols n)) ≤ Submodule.span ℂ (Set.range symbol) := by
      rw [← (MvPolynomial.basisMonomials (Letter n) ℂ).span_eq]
      apply Submodule.span_mono
      rintro _ ⟨a,rfl⟩
      refine ⟨unpack a,?_⟩
      have e : Sum.elim (unpack a).1 (unpack a).2 = Finsupp.equivFunOnFinite a := by
        funext x
        cases x <;> rfl
      rw [symbol,e,Equiv.symm_apply_apply]
      rfl
    exact he trivial
  obtain ⟨c,hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hspan
  exact ⟨c.support,c,hc.symm⟩

def proj (F : ℤ → Submodule ℂ M) (i : ℤ) : Module.End ℂ (Gr F) :=
  (lof ℂ ℤ (piece F) i).comp (component ℂ ℤ (piece F) i)

lemma proj_cls (i j : ℤ) (v : F j) :
    proj F i (cls F j v) = if j = i then cls F j v else 0 := by
  by_cases e : j = i
  · subst j
    simp [proj,cls]
  · simp [proj,cls,component.of,e]

lemma homogeneousAct (i : ℤ) (s : Finset (Exp n)) (c : Exp n → ℂ)
    (hs : ∀ a ∈ s, wt a = i) (j : ℤ) (v : F j) :
    ∃ w : F (i+j), w.val = (∑ a ∈ s, c a • pbw a) • v.val ∧
      cls F (i+j) w = symbolAction h (∑ a ∈ s, c a • symbol a) (cls F j v) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨w,hw,he⟩ := ih fun b hb => hs b (Finset.mem_insert_of_mem hb)
    have ea := hs a (Finset.mem_insert_self _ _)
    let u : F (i+j) := ⟨pbw a • v.val,h.2.2.2.1 _ _ _ (monoStep n ea.le (pbwStep a)) _ v.property⟩
    have hu : cls F (i+j) u = monoAct h a (cls F j v) := by
      rw [monoAct_cls]
      apply cls_eq (by omega)
      change pbw a • v.val - pbw a • v.val ∈ _
      simp
    refine ⟨c a • u + w,?_,?_⟩
    · rw [Finset.sum_insert ha,add_smul,smul_assoc,← hw]
      rfl
    · rw [Finset.sum_insert ha,map_add,map_smul,hu,he,map_add,map_smul,action_symbol]
      rfl

lemma action_ann : RingHom.ker (symbolAction h) = ann n F := by
  classical
  apply le_antisymm
  · intro p hp
    obtain ⟨s,c,rfl⟩ := expansion p
    rw [RingHom.mem_ker] at hp
    rw [← Finset.sum_fiberwise_of_maps_to (g := wt)
      (t := s.image wt) (fun a ha => Finset.mem_image_of_mem _ ha)]
    apply Ideal.sum_mem
    intro i _
    have hs : ∀ a ∈ s.filter (fun a => wt a = i), wt a = i :=
      fun _ ha => (Finset.mem_filter.mp ha).2
    refine Ideal.subset_span ⟨i,_,c,hs,rfl,?_⟩
    intro j v hv
    obtain ⟨w,hw,he⟩ := homogeneousAct h i _ c hs j ⟨v,hv⟩
    have e := congrArg (fun f : Module.End ℂ (Gr F) =>
      proj F (i+j) (f (cls F j ⟨v,hv⟩))) hp
    have hz : cls F (i+j) w = 0 := by
      rw [he,map_sum,LinearMap.sum_apply,Finset.sum_filter]
      simpa only [map_sum,LinearMap.sum_apply,map_smul,action_symbol,monoAct_cls,
        proj_cls,add_left_inj,LinearMap.smul_apply,LinearMap.zero_apply,map_zero,
        smul_ite,smul_zero,apply_ite] using e
    rw [cls_zero,hw] at hz
    exact hz
  · apply Ideal.span_le.mpr
    rintro _ ⟨i,s,c,hs,rfl,ha⟩
    apply RingHom.mem_ker.mpr
    apply gr_ext
    intro j v
    obtain ⟨w,hw,he⟩ := homogeneousAct h i _ c hs j v
    rw [← he,LinearMap.zero_apply,cls_zero,hw]
    exact ha j _ v.property

lemma cls_span (F : ℤ → Submodule ℂ M) (U : Submodule ℂ (Gr F))
    (hu : ∀ i (v : F i), cls F i v ∈ U) : U = ⊤ := by
  apply top_unique
  intro x hx0; clear hx0
  induction x using DirectSum.induction_on with
  | zero => exact U.zero_mem
  | add _ _ hx hy => exact U.add_mem hx hy
  | of i x =>
    obtain ⟨v,rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact hu i v

lemma cls_smul_mem (U : Submodule ℂ (Gr F)) (i j : ℤ) (v : F j)
    (hu : ∀ a : Exp n, wt a + j = i → monoAct h a (cls F j v) ∈ U)
    (p : Weyl n) (hp : p ∈ step n (i-j)) :
    ∃ w : F i, w.val = p • v.val ∧ cls F i w ∈ U := by
  have ht := spanStep n (i-j) hp
  clear hp
  induction ht using Submodule.span_induction with
  | zero => exact ⟨0,by simp,by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨x,hx,ex⟩ := ha
    obtain ⟨y,hy,ey⟩ := hb
    exact ⟨x+y,by simp [hx,hy,add_smul],by rw [map_add]; exact U.add_mem ex ey⟩
  | smul c p _ ih =>
    obtain ⟨x,hx,ex⟩ := ih
    exact ⟨c • x,by simp [hx,smul_assoc],by rw [map_smul]; exact U.smul_mem _ ex⟩
  | mem p hmem =>
    obtain ⟨a,ha,rfl⟩ := hmem
    change wt a ≤ i-j at ha
    let w := onReps h a j v
    refine ⟨⟨w.val,h.1 (by omega) w.property⟩,rfl,?_⟩
    by_cases e : wt a + j = i
    · have he := hu a e
      rw [monoAct_cls] at he
      rwa [cls_eq e.symm (v := w) (by simp)]
    · rw [(cls_zero (i := i) ⟨w.val,h.1 (by omega) w.property⟩).mpr (h.1 (by omega) w.property)]
      exact U.zero_mem

lemma finiteGens :
    ∃ r : ℕ, ∃ d : Fin r → ℤ, ∃ v : ∀ j, F (d j),
      ∀ i (x : F i) (U : Submodule ℂ (Gr F)),
      (∀ j (a : Exp n), wt a + d j = i → monoAct h a (cls F (d j) (v j)) ∈ U) →
        cls F i x ∈ U := by
  obtain ⟨r,d,v,hv,hg⟩ := exactPresentation h
  refine ⟨r,d,fun j => ⟨v j,hv j⟩,?_⟩
  intro i x U hu
  obtain ⟨a,ha,he⟩ := hg i x x.property
  choose w hw hm using fun j => cls_smul_mem h U i (d j) ⟨v j,hv j⟩ (hu j) (a j) (ha j)
  have e : x = ∑ j, w j := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    simpa only [hw] using he
  rw [e,map_sum]
  exact U.sum_mem fun j _ => hm j

def Stable (U : Submodule ℂ (Gr F)) : Prop :=
  ∀ (a : Exp n) (x : Gr F), x ∈ U → monoAct h a x ∈ U

abbrev grModule : Module (Symbols n) (Gr F) := Module.compHom _ (symbolAction h).toRingHom

lemma grTower : letI := grModule h; IsScalarTower ℂ (Symbols n) (Gr F) := by
  let _ := grModule h
  constructor
  intro c p v
  change symbolAction h (c • p) v = c • symbolAction h p v
  rw [map_smul]
  rfl

lemma grFinite : letI := grModule h; Module.Finite (Symbols n) (Gr F) := by
  classical
  let _ := grModule h
  have := grTower h
  obtain ⟨r,d,v,hv⟩ := finiteGens h
  let g := fun j => cls F (d j) (v j)
  let U := Submodule.span (Symbols n) (Set.range g)
  have he : U.restrictScalars ℂ = ⊤ := by
    apply cls_span
    intro i x
    apply hv
    intro j a _
    rw [← action_symbol h]
    exact U.smul_mem (symbol a) (Submodule.subset_span (Set.mem_range_self j))
  apply Module.finite_def.mpr
  refine ⟨Finset.univ.image g,?_⟩
  rw [Finset.coe_image,Finset.coe_univ,Set.image_univ]
  exact top_unique fun x _ => show x ∈ U.restrictScalars ℂ by rw [he]; trivial

def stableSub (U : Submodule ℂ (Gr F)) (hu : Stable h U) :
    letI := grModule h; Submodule (Symbols n) (Gr F) := by
  let _ := grModule h
  refine { U.toAddSubmonoid with smul_mem' := ?_ }
  intro p x hx
  change symbolAction h p x ∈ U
  obtain ⟨s,c,rfl⟩ := expansion p
  rw [map_sum,LinearMap.sum_apply]
  apply U.sum_mem
  intro a _
  rw [map_smul,action_symbol]
  exact U.smul_mem _ (hu _ _ hx)

lemma stableInduction {P : Submodule ℂ (Gr F) → Prop}
    (step : ∀ U, Stable h U → (∀ V, U < V → Stable h V → P V) → P U)
    (U) (hu : Stable h U) : P U := by
  let _ := grModule h
  have := grTower h
  have hf : Module.Finite (Symbols n) (Gr F) := grFinite h
  have hn : IsNoetherian (Symbols n) (Gr F) := isNoetherian_of_isNoetherianRing_of_finite (Symbols n) (Gr F)
  suffices aux : ∀ W : Submodule (Symbols n) (Gr F), P (W.restrictScalars ℂ) from
    aux (stableSub h U hu)
  apply IsNoetherian.induction
  intro W ih
  apply step
  · intro a x hx
    rw [← action_symbol h]
    exact W.smul_mem (symbol a) hx
  · intro V hv hV
    exact ih (stableSub h V hV) hv

def D (F : ℤ → Submodule ℂ M) (i : ℤ) := LinearMap.range (cls F i)
def Homog (U : Submodule ℂ (Gr F)) : Prop := ∀ i x, x ∈ U → proj F i x ∈ U

lemma proj_mem (i : ℤ) (x : Gr F) : proj F i x ∈ D F i := by
  obtain ⟨v,hv⟩ := Submodule.Quotient.mk_surjective _ (component ℂ ℤ (piece F) i x)
  exact ⟨v,congrArg (lof ℂ ℤ (piece F) i) hv⟩

lemma proj_id {i : ℤ} {x : Gr F} (hx : x ∈ D F i) : proj F i x = x := by
  obtain ⟨v,rfl⟩ := hx
  rw [proj_cls,ite_eq_left rfl]

lemma proj_act (i : ℤ) (a : Exp n) (x : Gr F) :
    proj F i (monoAct h a x) = monoAct h a (proj F (i - wt a) x) := by
  suffices e : proj F i * monoAct h a = monoAct h a * proj F (i - wt a) from DFunLike.congr_fun e x
  apply gr_ext
  intro j v
  rw [Module.End.mul_apply,Module.End.mul_apply,monoAct_cls,proj_cls,proj_cls]
  by_cases he : wt a + j = i
  · rw [ite_eq_left he,ite_eq_left (by omega),monoAct_cls]
  · rw [ite_eq_right he,ite_eq_right (by omega),map_zero]

lemma d_map (i : ℤ) (a : Exp n) : (D F i).map (monoAct h a) ≤ D F (wt a+i) := by
  rintro _ ⟨_,⟨v,rfl⟩,rfl⟩
  exact ⟨_,(monoAct_cls h a i v).symm⟩

include h in
lemma d_finite (i : ℤ) : Module.Finite ℂ (D F i) := by
  have := finiteGood h i
  unfold D
  infer_instance

open Module in
lemma mapRank {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Module ℂ A] [Module ℂ B]
    (f : A →ₗ[ℂ] B) (L : Submodule ℂ A) [Module.Finite ℂ L] :
    finrank ℂ (L.map f) + finrank ℂ (L ⊓ LinearMap.ker f : Submodule ℂ A) = finrank ℂ L := by
  have e := (f.domRestrict L).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict] at e
  have eq : (L ⊓ LinearMap.ker f : Submodule ℂ A).comap L.subtype =
      (LinearMap.ker f).comap L.subtype := by
    ext x
    exact and_iff_right x.property
  rw [← eq,(Submodule.comapSubtypeEquivOfLe inf_le_left).finrank_eq] at e
  exact e

open Module
def qDim (U : Submodule ℂ (Gr F)) (i : ℤ) : ℚ :=
  (finrank ℂ (D F i) : ℚ) - finrank ℂ (D F i ⊓ U : Submodule ℂ (Gr F))

lemma rankRec {A : Type*} [AddCommMonoid A] [Module ℂ A] (f : A →ₗ[ℂ] A)
    (U L T : Submodule ℂ A) [Module.Finite ℂ L] [Module.Finite ℂ T] (incl : L.map f ≤ T)
    (hsup : T ⊓ (U ⊔ LinearMap.range f) = (T ⊓ U) ⊔ L.map f) :
    (finrank ℂ T : ℚ) - finrank ℂ (T ⊓ U : Submodule ℂ A) =
    ((finrank ℂ L : ℚ) - finrank ℂ (L ⊓ U.comap f : Submodule ℂ A)) +
    ((finrank ℂ T : ℚ) - finrank ℂ (T ⊓ (U ⊔ LinearMap.range f) : Submodule ℂ A)) := by
  let _ : AddCommGroup A := Module.addCommMonoidToAddCommGroup ℂ
  have he : (T ⊓ U) ⊓ L.map f = L.map f ⊓ U := by
    rw [inf_comm,← inf_assoc,inf_eq_left.mpr incl]
  have htu := Submodule.finiteDimensional_inf_left T U
  have hlf : Module.Finite ℂ (L.map f) := Submodule.finiteDimensional_of_le (K := ℂ) (V := A) incl
  have hs := Submodule.finrank_sup_add_finrank_inf_eq (T ⊓ U) (L.map f)
  rw [← hsup,he] at hs
  have e := mapRank (U.mkQ.comp f) L
  have e' := mapRank U.mkQ (L.map f)
  rw [LinearMap.ker_comp,Submodule.ker_mkQ,Submodule.map_comp] at e
  rw [Submodule.ker_mkQ] at e'
  have eq : finrank ℂ (T ⊓ (U ⊔ LinearMap.range f) : Submodule ℂ (A)) +
      finrank ℂ (L ⊓ U.comap f : Submodule ℂ (A)) =
      finrank ℂ (T ⊓ U : Submodule ℂ (A)) + finrank ℂ L := by omega
  have ec := congrArg (Nat.cast : ℕ → ℚ) eq
  rw [Nat.cast_add,Nat.cast_add] at ec
  linear_combination ec

/-- Multiplication by a degree-one monomial identifies the degree i part
modulo the colon submodule with its image in degree i+1 modulo U. -/
lemma recurrence {U : Submodule ℂ (Gr F)} (hu : Homog U)
    (a : Exp n) (ha : wt a = 1) (i : ℤ) :
    qDim U (i+1) = qDim (U.comap (monoAct h a)) i +
      qDim (U ⊔ LinearMap.range (monoAct h a)) (i+1) := by
  let f : Gr F →ₗ[ℂ] Gr F := monoAct h a
  let L := D F i
  let T := D F (i+1)
  have hl : Module.Finite ℂ L := d_finite h i
  have ht : Module.Finite ℂ T := d_finite h _
  have incl : L.map f ≤ T := by
    have e := d_map h i a
    rw [ha,add_comm] at e
    exact e
  have hsup : T ⊓ (U ⊔ LinearMap.range f) = (T ⊓ U) ⊔ L.map f := by
    apply le_antisymm
    · intro x hx
      obtain ⟨u,hu',_,⟨y,rfl⟩,he⟩ := Submodule.mem_sup.mp hx.2
      have e := congrArg (proj F (i+1)) he
      rw [map_add,proj_id hx.1] at e
      unfold f at e
      rw [proj_act,ha,add_sub_cancel_right] at e
      exact Submodule.mem_sup.mpr ⟨_,⟨proj_mem _ _,hu _ _ hu'⟩,_,⟨_,proj_mem _ _,rfl⟩,e⟩
    · exact sup_le (inf_le_inf_left _ le_sup_left)
        (le_inf incl (le_sup_of_le_right (by rintro _ ⟨x,_,rfl⟩; exact ⟨x,rfl⟩)))
  exact rankRec (A := Gr F) f U L T incl hsup

lemma stableRange (a : Exp n) : Stable h (LinearMap.range (monoAct h a)) := by
  rintro b _ ⟨x,rfl⟩
  exact ⟨monoAct h b x,by rw [← Module.End.mul_apply,← monoAct_mul,add_comm,monoAct_mul,Module.End.mul_apply]⟩

lemma stableColon (a : Exp n) {U : Submodule ℂ (Gr F)} (hu : Stable h U) :
    Stable h (U.comap (monoAct h a)) := by
  intro b x hx
  rw [Submodule.mem_comap,← Module.End.mul_apply,← monoAct_mul,add_comm,monoAct_mul,Module.End.mul_apply]
  exact hu _ _ hx

lemma homogColon (a : Exp n) {U : Submodule ℂ (Gr F)} (hu : Homog U) :
    Homog (U.comap (monoAct h a)) := by
  intro i x hx
  have he := hu (i+wt a) _ (show monoAct h a x ∈ U from hx)
  rw [proj_act,add_sub_cancel_right] at he
  exact he

lemma homogSup (a : Exp n) {U : Submodule ℂ (Gr F)} (hu : Homog U) :
    Homog (U ⊔ LinearMap.range (monoAct h a)) := by
  intro i x hx
  obtain ⟨u,hu',_,⟨y,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add,proj_act]
  exact Submodule.mem_sup.mpr ⟨_,hu _ _ hu',_,⟨_,rfl⟩,rfl⟩

def EventuallyPoly (f : ℤ → ℚ) : Prop :=
  ∃ p : Polynomial ℚ, ∃ N : ℤ, ∀ i ≥ N, p.eval (i : ℚ) = f i

open Polynomial in
lemma integrateTail (f : ℤ → ℚ) (hd : EventuallyPoly (fwdDiff 1 f)) : EventuallyPoly f := by
  obtain ⟨p,N,hN⟩ := hd
  let g : ℤ → ℚ := fun i => if N ≤ i then f i else f N - ∑ j ∈ Finset.Ico i N, p.eval (j:ℚ)
  have low (i : ℤ) (hi : i ≤ N) : g i = f N - ∑ j ∈ Finset.Ico i N, p.eval (j:ℚ) := by
    rcases hi.eq_or_lt with rfl | h
    · simp [g]
    · simp [g,h.not_ge]
  have e : fwdDiff 1 g = fun i : ℤ => p.eval (i:ℚ) := by
    funext i
    change g (i+1) - g i = _
    by_cases hi : N ≤ i
    · rw [hN i hi]
      simp [fwdDiff,g,hi,show N ≤ i+1 by omega]
    rw [low _ (by omega),low _ (by omega)]
    have step : Finset.Ico i N = insert i (Finset.Ico (i+1) N) := by
      ext t
      simp only [Finset.mem_Ico,Finset.mem_insert]
      omega
    rw [step,Finset.sum_insert (by simp)]
    abel
  have commute (d : ℕ) :
      (fwdDiff 1)^[d] (fun i : ℤ => p.eval (i:ℚ)) =
      fun i : ℤ => (fwdDiff 1)^[d] p.eval (i:ℚ) := by
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply']
      funext i
      simp [fwdDiff]
  have ed : (fwdDiff 1)^[p.natDegree+2] g = fun _ => (0:ℚ) := by
    rw [Function.iterate_succ_apply,e,commute,p.fwdDiff_iter_degree_add_one_eq_zero]
    rfl
  obtain ⟨q,hq,_⟩ := HilbertPolynomial.polynomial_of_difference g _ _ ed
  exact ⟨q,N,fun i hi => by rw [hq]; simp [g,hi]⟩
lemma splitExp (a : Exp n) (ha : a ≠ 0) : ∃ b c : Exp n, wt b = 1 ∧ a = b+c := by
  obtain ⟨u,v⟩ := a
  induction u using exp_ind with
  | hs u j ih =>
    refine ⟨(inc 0 j,0),(u,v),by simp [wt,total,inc_sum],?_⟩
    apply Prod.ext
    · change inc u j = inc 0 j + u
      rw [incAdd,zero_add]
    · simp
  | hz =>
    induction v using exp_ind with
    | hz => exact False.elim (ha rfl)
    | hs v j ih =>
      refine ⟨(0,inc 0 j),(0,v),by simp [wt,total,inc_sum],?_⟩
      apply Prod.ext
      · simp
      · change inc v j = inc 0 j + v
        rw [incAdd,zero_add]

/-- Noetherian induction. If the colon is unchanged, the recurrence
gives a polynomial first difference. Otherwise both larger submodules
have eventual polynomials by induction. -/
lemma polyQuotient (U : Submodule ℂ (Gr F)) (hu : Stable h U) (hg : Homog U) :
    EventuallyPoly (qDim U) := by
  revert hg
  refine stableInduction h (P := fun U => Homog U → EventuallyPoly (qDim U)) ?_ U hu
  clear U hu
  intro U hu ih hg
  by_cases hkill : ∀ a : Exp n, wt a = 1 → LinearMap.range (monoAct h a) ≤ U
  · obtain ⟨r,d,v,hv⟩ := finiteGens h
    let k := ∑ j, (d j).toNat
    refine ⟨0,(k:ℤ)+1,fun i hi => ?_⟩
    have he : D F i ≤ U := by
      rintro _ ⟨x,rfl⟩
      apply hv
      intro j a ha
      have hj : (d j).toNat ≤ k := Finset.single_le_sum (f := fun j => (d j).toNat)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      have hn : a ≠ 0 := by
        intro e
        rw [e,show wt (0 : Exp n) = 0 by simp [wt,total]] at ha
        omega
      obtain ⟨b,c,hb,rfl⟩ := splitExp a hn
      rw [monoAct_mul,Module.End.mul_apply]
      exact hkill b hb ⟨_,rfl⟩
    rw [qDim,inf_eq_left.mpr he,sub_self,Polynomial.eval_zero]
  push Not at hkill
  obtain ⟨a,ha,hn⟩ := hkill
  let V := U ⊔ LinearMap.range (monoAct h a)
  have hv : Stable h V := by
    intro b x hx
    obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add]
    exact Submodule.mem_sup.mpr ⟨_,hu b y hy,_,stableRange h a b z hz,rfl⟩
  obtain ⟨q,K,hK⟩ := ih V (lt_of_le_not_ge le_sup_left (fun e => hn (le_sup_right.trans e)))
    hv (homogSup h a hg)
  have le : U ≤ U.comap (monoAct h a) := fun x hx => hu a x hx
  rcases le.eq_or_lt with e | lt
  · apply integrateTail
    refine ⟨q.comp (Polynomial.X + 1),K,fun i hi => ?_⟩
    change _ = qDim U (i+1) - qDim U i
    rw [recurrence h hg a ha,← e,add_sub_cancel_left,← hK (i+1) (by omega)]
    simp
  · obtain ⟨p,L,hL⟩ := ih _ lt (stableColon h a hu) (homogColon h a hg)
    refine ⟨p.comp (Polynomial.X - 1) + q,max K (L+1),fun i hi => ?_⟩
    have e := recurrence h hg a ha (i-1)
    rw [sub_add_cancel,← hK i (by omega),← hL (i-1) (by omega)] at e
    simpa using e.symm
include h in
lemma rankDiff (i : ℤ) : finrank ℂ (D F (i+1)) + finrank ℂ (F i) = finrank ℂ (F (i+1)) := by
  have := finiteGood h (i+1)
  have e := LinearMap.finrank_range_add_finrank_ker (K := ℂ) (V := ↥(F (i+1))) (V₂ := Gr F) (cls F (i+1))
  have hk : LinearMap.ker (cls F (i+1)) = (F i).comap (F (i+1)).subtype := by
    ext x
    rw [LinearMap.mem_ker,cls_zero,add_sub_cancel_right]
    rfl
  rw [hk,(Submodule.comapSubtypeEquivOfLe (h.1 (show i ≤ i+1 by omega))).finrank_eq] at e
  exact e

include h in
lemma eventualGrowth : EventuallyPoly (fun i => (finrank ℂ (F i) : ℚ)) := by
  obtain ⟨q,N,hq⟩ := polyQuotient h ⊥ (by
    intro a x hx
    rw [Submodule.mem_bot] at hx
    simp [hx]) (by
    intro i x hx
    rw [Submodule.mem_bot] at hx
    simp [hx])
  apply integrateTail
  refine ⟨q.comp (Polynomial.X + 1),N,fun i hi => ?_⟩
  have e := hq (i+1) (by omega)
  rw [qDim,inf_bot_eq,finrank_bot,Nat.cast_zero,sub_zero,Int.cast_add,Int.cast_one] at e
  rw [Polynomial.eval_comp,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one,e]
  change _ = (finrank ℂ (F (i+1)) : ℚ) - finrank ℂ (F i)
  rw [eq_sub_iff_add_eq,← Nat.cast_add,rankDiff h]

include h in
open Filter in
lemma hasGrowth [Nontrivial M] : ∃ d, growth F d := by
  obtain ⟨q,N,hN⟩ := eventualGrowth h
  obtain ⟨v,hv⟩ := exists_ne (0 : M)
  obtain ⟨j,hj⟩ := h.2.1 v
  let k := (max N j).toNat
  have he (i : ℕ) (hi : k ≤ i) : q.eval (i:ℚ) = (finrank ℂ (F i) : ℚ) := by
    unfold k at hi
    simpa using hN (i:ℤ) (by omega)
  have hf := finiteGood h
  refine ⟨q.natDegree,hf,cumulative h.1 hf,q,?_,rfl,k,he⟩
  have pos (i : ℕ) (hi : k ≤ i) : 0 < q.eval (i:ℚ) := by
    rw [he i hi,Nat.cast_pos]
    have hm := h.1 (show j ≤ (i:ℤ) by unfold k at hi; omega) hj
    have : Nontrivial (F i) := ⟨⟨⟨v,hm⟩,0,fun e => hv (congrArg Subtype.val e)⟩⟩
    exact Module.finrank_pos
  by_contra! hn
  by_cases hd : 0 < q.degree
  · have ht := (q.tendsto_atBot_of_leadingCoeff_nonpos hd hn).comp
      (tendsto_natCast_atTop_atTop (R := ℚ))
    obtain ⟨i,hi,hlt⟩ := ((eventually_ge_atTop k).and (ht.eventually_lt_atBot 0)).exists
    exact (pos i hi).not_ge hlt.le
  · have eq := Polynomial.eq_C_of_degree_le_zero (le_of_not_gt hd)
    have hp := pos k le_rfl
    rw [eq,Polynomial.eval_C] at hp
    rw [eq,Polynomial.leadingCoeff_C] at hn
    exact hp.not_ge hn

end GeoVolumeTwo.DopGrowth

namespace GeoVolumeTwo.DopGrowth
/-! For a faithful action of a polynomial algebra with finitely many module
generators, bound the dimension of the spans obtained by applying all
monomials of individual exponents at most k. -/
open Module
set_option backward.isDefEq.respectTransparency false

open GeoVolumeTwo.Differential DOP01 DopParts

abbrev Pol (s : ℕ) := MvPolynomial (Fin s) ℂ
def Spanning {G : Type*} [AddCommMonoid G] [Module ℂ G] {s : ℕ} {ι : Type}
    (ψ : Pol s →ₐ[ℂ] Module.End ℂ G) (v : ι → G) : Prop :=
  ∀ U : Submodule ℂ G, (∀ i p, ψ p (v i) ∈ U) → U = ⊤
section Cube
variable {s : ℕ} {ι : Type} [Fintype ι] {G : Type*} [AddCommMonoid G] [Module ℂ G]
  (ψ : Pol s →ₐ[ℂ] Module.End ℂ G) (v : ι → G)

def mon (a : Fin s → ℕ) : Pol s :=
  MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm a) 1

lemma mon_zero : mon (0 : Fin s → ℕ) = 1 := by
  have e : Finsupp.equivFunOnFinite.symm (0 : Fin s → ℕ) = 0 := by ext; rfl
  rw [mon,e]; rfl

lemma mon_mul (a b : Fin s → ℕ) : mon a * mon b = mon (a+b) := by
  simp only [mon,MvPolynomial.monomial_mul_monomial,one_mul]
  rw [show Finsupp.equivFunOnFinite.symm a + Finsupp.equivFunOnFinite.symm b = Finsupp.equivFunOnFinite.symm (a+b) by ext; rfl]

lemma mon_inc (a : Fin s → ℕ) (j : Fin s) :
    mon (inc a j) = mon (inc 0 j) * mon a := by rw [mon_mul,incAdd,zero_add]

abbrev Cube (s k : ℕ) := Fin s → Fin (k+1)
def toNatVec {k : ℕ} (a : Cube s k) : Fin s → ℕ := fun j => (a j).val
def B (k : ℕ) : Submodule ℂ G :=
  Submodule.span ℂ (Set.range (fun z : Cube s k × ι => ψ (mon (toNatVec z.1)) (v z.2)))

omit [Fintype ι] in
lemma Bmem (j : ι) {k : ℕ} {a : Fin s → ℕ} (ha : ∀ i, a i ≤ k) :
    ψ (mon a) (v j) ∈ B ψ v k :=
  Submodule.subset_span ⟨(fun i => ⟨a i,Nat.lt_succ_of_le (ha i)⟩,j),rfl⟩

lemma Bzero (j : ι) : v j ∈ B ψ v 0 := by
  simpa [mon_zero] using Bmem ψ v j (k := 0) (a := 0) (fun _ => le_rfl)

lemma Bmono : Monotone (B ψ v) := by
  intro i j hij
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨a,l⟩,rfl⟩
  exact Bmem ψ v l fun t => (Nat.le_of_lt_succ (a t).isLt).trans hij

lemma Bmul {x : G} {k l : ℕ} {a : Fin s → ℕ} (ha : ∀ i, a i ≤ k) (hx : x ∈ B ψ v l) :
    ψ (mon a) x ∈ B ψ v (k+l) := by
  induction hx using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ hu hw => rw [map_add]; exact Submodule.add_mem _ hu hw
  | smul c _ _ hu => rw [map_smul]; exact Submodule.smul_mem _ c hu
  | mem x hx =>
    obtain ⟨⟨b,j⟩,rfl⟩ := hx
    rw [← Module.End.mul_apply,← map_mul,mon_mul]
    exact Bmem ψ v j fun i => add_le_add (ha i) (Nat.le_of_lt_succ (b i).isLt)

lemma Bfinite (k : ℕ) : Module.Finite ℂ (B ψ v k) :=
  Module.Finite.span_of_finite ℂ (Set.finite_range _)

lemma Bupper (k : ℕ) : finrank ℂ (B ψ v k) ≤ (k+1)^s * Fintype.card ι := by
  have e := finrank_range_le_card (R := ℂ)
    (fun z : Cube s k × ι => ψ (mon (toNatVec z.1)) (v z.2))
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at e
  exact e

lemma Bexhaust (hv : Spanning ψ v) (x : G) : ∃ k, x ∈ B ψ v k := by
  have he : ⨆ k, B ψ v k = ⊤ := by
    apply hv
    intro i p
    induction p using MvPolynomial.induction_on' with
    | add p q hp hq => rw [map_add,LinearMap.add_apply]; exact Submodule.add_mem _ hp hq
    | monomial a c =>
      let k := ∑ j, a j
      have e : MvPolynomial.monomial a c = c • mon (Finsupp.equivFunOnFinite a) := by
        rw [mon,Equiv.symm_apply_apply,← map_smul,smul_eq_mul,mul_one]
      rw [e,map_smul,LinearMap.smul_apply]
      apply Submodule.smul_mem
      apply (show B ψ v k ≤ ⨆ k, B ψ v k from le_iSup _ _)
      exact Bmem ψ v i fun j => Finset.single_le_sum (f := fun j => a j)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  exact (Submodule.mem_iSup_of_directed _ (Bmono ψ v).directed_le).mp
    (show x ∈ ⨆ k, B ψ v k by rw [he]; trivial)

lemma Blower (hv : Spanning ψ v) (hi : Function.Injective ψ) (k : ℕ) :
    (k+1)^s ≤ Fintype.card ι * finrank ℂ (B ψ v k) := by
  let _ : AddCommGroup G := Module.addCommMonoidToAddCommGroup ℂ
  let eval : Pol s →ₗ[ℂ] (ι → G) :=
    { toFun := fun p j => ψ p (v j)
      map_add' := fun p q => by ext; simp
      map_smul' := fun c p => by ext; simp }
  have inj : Function.Injective eval := by
    intro p q e
    have hker : LinearMap.ker (ψ p - ψ q) = ⊤ := by
      apply hv
      intro i r
      rw [LinearMap.mem_ker,LinearMap.sub_apply,← Module.End.mul_apply,← Module.End.mul_apply,
        ← map_mul,← map_mul,mul_comm p,mul_comm q,map_mul,map_mul,Module.End.mul_apply,
        Module.End.mul_apply,show ψ p (v i) = ψ q (v i) from congrFun e i,sub_self]
    exact hi (sub_eq_zero.mp (LinearMap.ker_eq_top.mp hker))
  let u : Cube s k → ι → B ψ v k := fun a i =>
    ⟨ψ (mon (toNatVec a)) (v i),Bmem ψ v i (fun j => Nat.le_of_lt_succ (a j).isLt)⟩
  let incl : (ι → B ψ v k) →ₗ[ℂ] (ι → G) :=
    { toFun := fun w i => (w i).val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have li : LinearIndependent ℂ u := by
    apply LinearIndependent.of_comp incl
    have hli := (MvPolynomial.basisMonomials (Fin s) ℂ).linearIndependent
    have hb : Function.Injective (fun a : Cube s k => Finsupp.equivFunOnFinite.symm (toNatVec a)) :=
      fun a b e => funext fun j => Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective e) j)
    exact (hli.comp _ hb).map' eval (LinearMap.ker_eq_bot.mpr inj)
  have := Bfinite ψ v k
  simpa [Cube,Fintype.card_fun,Module.finrank_pi_fintype] using li.fintype_card_le_finrank
end Cube

lemma uniformBound {ι : Type} [Fintype ι] {P : ι → ℕ → Prop}
    (ex : ∀ i, ∃ k, P i k) (mon : ∀ i k l, k ≤ l → P i k → P i l) :
    ∃ c, ∀ i, P i c := by
  choose k hk using ex
  exact ⟨∑ i, k i,fun i => mon i _ _
    (Finset.single_le_sum (f := k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) (hk i)⟩

open Polynomial Filter in
lemma polynomialUpper {s d r c : ℕ} (p : Polynomial ℚ) (hp : 0 < p.leadingCoeff)
    (he : p.natDegree = d) (hu : ∀ᶠ k : ℕ in atTop,
      p.eval (k:ℚ) ≤ (((c*k+c+1)^s * r : ℕ) : ℚ)) : d ≤ s := by
  let q := C (c:ℚ) * X + C (c:ℚ) + 1
  have hq : q.natDegree ≤ 1 := by
    unfold q
    apply (natDegree_add_le _ _).trans
    rw [natDegree_add_C]
    exact max_le (natDegree_mul_le.trans (by simp)) (by simp)
  have hl : p.natDegree ≤ (q ^ s * C (r:ℚ)).natDegree := by
    apply degreeCompare hp
    filter_upwards [hu] with k hk
    simpa [q] using hk
  rw [← he]
  apply hl.trans
  apply natDegree_mul_le.trans
  rw [natDegree_C,add_zero,natDegree_pow]
  simpa using Nat.mul_le_mul_left s hq

open Polynomial Filter in
lemma polynomialLower {s d r c : ℕ} (p : Polynomial ℚ)
    (he : p.natDegree = d) (hl : ∀ᶠ k : ℕ in atTop,
      (((k+1)^s : ℕ) : ℚ) ≤ r * p.eval ((c*k+c : ℕ) : ℚ)) : s ≤ d := by
  let q := C (c:ℚ) * X + C (c:ℚ)
  have hq : q.natDegree ≤ 1 := by
    unfold q
    rw [natDegree_add_C]
    exact natDegree_mul_le.trans (by simp)
  have hu : ((X+1 : Polynomial ℚ)^s).natDegree ≤ (C (r:ℚ) * p.comp q).natDegree := by
    apply degreeCompare
    · have hm : (X+1 : Polynomial ℚ).Monic := by simpa using monic_X_add_C (1:ℚ)
      rw [(hm.pow _).leadingCoeff]; norm_num
    filter_upwards [hl] with k hk
    simpa [q] using hk
  have e := hu.trans natDegree_mul_le
  simp only [natDegree_C,zero_add,natDegree_comp,natDegree_pow,he] at e
  simp at e
  exact e.trans (by simpa using Nat.mul_le_mul_left d hq)

end GeoVolumeTwo.DopGrowth

namespace GeoVolumeTwo.DopGrowth
/-! Normalize the quotient by the annihilator. The normalization need not
preserve degrees. We prove linear bounds for both changes of filtration. -/
open Module
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
lemma dimIntegral {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [Algebra.IsIntegral R A] (hi : Function.Injective (algebraMap R A)) :
    ringKrullDim A = ringKrullDim R := by
  let f := PrimeSpectrum.comap (algebraMap R A)
  have mono : StrictMono f := by
    intro x y h
    exact Ideal.IsIntegral.under_lt_under (R := R) (show x.asIdeal < y.asIdeal from h)
  have lift (x : PrimeSpectrum A) (y : PrimeSpectrum R) (h : f x < y) :
      ∃ z, x < z ∧ f z = y := by
    obtain ⟨Q,hQ,hp,he⟩ := Ideal.exists_ideal_over_prime_of_isIntegral y.asIdeal x.asIdeal h.le
    let z : PrimeSpectrum A := ⟨Q,hp⟩
    have ez : f z = y := PrimeSpectrum.ext he
    exact ⟨z,lt_of_le_of_ne hQ (fun e => h.ne (by rw [show x = z from e,ez])),ez⟩
  apply le_antisymm (Order.krullDim_le_of_strictMono f mono)
  rw [Order.krullDim_eq_iSup_coheight]
  apply iSup_le
  intro y
  obtain ⟨Q,_,hp,he⟩ := Ideal.exists_ideal_over_prime_of_isIntegral y.asIdeal (⊥ : Ideal A)
    (by rw [Ideal.under,← RingHom.ker_eq_comap_bot,(RingHom.injective_iff_ker_eq_bot _).mp hi]; exact bot_le)
  let z : PrimeSpectrum A := ⟨Q,hp⟩
  have ez : f z = y := PrimeSpectrum.ext he
  rw [← ez,← Order.coheight_eq_of_strictMono f mono lift z]
  exact Order.coheight_le_krullDim _

open GeoVolumeTwo.Differential DOP01 DopParts
variable {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
  [Module (Weyl n) M] [IsScalarTower ℂ (Weyl n) M]
  {F : ℤ → Submodule ℂ M} (h : WeylGood n .total M F)

def fil (F : ℤ → Submodule ℂ M) (i : ℤ) := ⨆ j ≤ i, D F j

lemma d_le {i j : ℤ} (hji : j ≤ i) : D F j ≤ fil F i :=
  le_iSup_of_le j (le_iSup_of_le hji le_rfl)

lemma filMono (F : ℤ → Submodule ℂ M) : Monotone (fil F) :=
  fun _ _ hij => iSup_le fun _ => iSup_le fun hj => d_le (hj.trans hij)

lemma filSucc (F : ℤ → Submodule ℂ M) (i : ℤ) : fil F (i+1) = D F (i+1) ⊔ fil F i := by
  apply le_antisymm
  · apply iSup_le
    intro j
    apply iSup_le
    intro hj
    rcases hj.eq_or_lt with rfl | hj
    · exact le_sup_left
    · exact le_sup_of_le_right (d_le (by omega))
  · exact sup_le (d_le le_rfl) (filMono F (by omega))

lemma filDisjoint (F : ℤ → Submodule ℂ M) (i : ℤ) : Disjoint (D F (i+1)) (fil F i) := by
  have le : fil F i ≤ LinearMap.ker (proj F (i+1)) := by
    apply iSup_le
    intro j
    apply iSup_le
    intro hj
    rintro _ ⟨x,rfl⟩
    rw [LinearMap.mem_ker,proj_cls,ite_eq_right (by omega)]
  exact Submodule.disjoint_def.mpr fun x hx hy =>
    (proj_id hx).symm.trans (LinearMap.mem_ker.mp (le hy))

lemma supDim {G : Type*} [AddCommMonoid G] [Module ℂ G] (U V : Submodule ℂ G)
    [Module.Finite ℂ U] [Module.Finite ℂ V] (hd : Disjoint U V) :
    Module.Finite ℂ ↥(U ⊔ V : Submodule ℂ G) ∧
    finrank ℂ ↥(U ⊔ V : Submodule ℂ G) = finrank ℂ U + finrank ℂ V := by
  let _ : AddCommGroup G := Module.addCommMonoidToAddCommGroup ℂ
  have e := Submodule.finrank_sup_add_finrank_inf_eq U V
  rw [hd.eq_bot,finrank_bot,add_zero] at e
  exact ⟨inferInstance,e⟩

include h in
lemma filDim (i : ℤ) : Module.Finite ℂ (fil F i) ∧ finrank ℂ (fil F i) = finrank ℂ (F i) := by
  obtain ⟨b,hb⟩ := h.2.2.1
  have low (k : ℤ) (hk : k ≤ b) : Module.Finite ℂ (fil F k) ∧
      finrank ℂ (fil F k) = finrank ℂ (F k) := by
    have hz : fil F k = ⊥ := by
      apply eq_bot_iff.mpr
      apply iSup_le
      intro j
      apply iSup_le
      intro hj
      rintro _ ⟨x,rfl⟩
      have he : x = 0 := Subtype.ext ((Submodule.mem_bot ℂ).mp
        (hb.le (h.1 (hj.trans hk) x.property)))
      simp [he]
    rw [hz,eq_bot_iff.mpr ((h.1 hk).trans hb.le),finrank_bot,finrank_bot]
    exact ⟨inferInstance,rfl⟩
  induction i using Int.inductionOn' _ b with
  | zero => exact low _ le_rfl
  | pred k hk _ => exact low _ (by omega)
  | succ k hk ih =>
    obtain ⟨hf,he⟩ := ih
    have hd := d_finite h (k+1)
    rw [filSucc]
    obtain ⟨ht,et⟩ := supDim _ _ (filDisjoint F k)
    rw [he,rankDiff h] at et
    exact ⟨ht,et⟩

lemma filAct (a : Exp n) {i : ℤ} {x : Gr F} (hx : x ∈ fil F i) :
    monoAct h a x ∈ fil F (wt a+i) := by
  suffices le : fil F i ≤ (fil F (wt a+i)).comap (monoAct h a) from le hx
  refine iSup_le fun j => iSup_le fun hj => Submodule.map_le_iff_le_comap.mp ?_
  exact (d_map h j a).trans (d_le (by omega))

lemma normalizedGeneral {R G : Type*} [CommRing R] [Algebra ℂ R] [Algebra.FiniteType ℂ R]
    [AddCommMonoid G] [Module ℂ G] (ρ : R →ₐ[ℂ] Module.End ℂ G)
    (ha : Nontrivial (R ⧸ RingHom.ker ρ))
    {r : ℕ} (u : Fin r → G)
    (hu' : ∀ U : Submodule ℂ G, (∀ j p, ρ p (u j) ∈ U) → U = ⊤) :
    ∃ s : ℕ, ringKrullDim (R ⧸ RingHom.ker ρ) = ↑s ∧ ∃ ψ : Pol s →ₐ[ℂ] Module.End ℂ (G),
      Function.Injective ψ ∧ (∀ p, ∃ q, ψ p = ρ q) ∧
      ∃ (ι : Type) (_ : Fintype ι) (v : ι → G), Spanning ψ v := by
  let A := R ⧸ RingHom.ker ρ
  obtain ⟨s,g,hi,hf⟩ := exists_finite_inj_algHom_of_fg ℂ A
  let _ := g.toRingHom.toAlgebra
  have hfin : Module.Finite (Pol s) A := hf
  have hd := dimIntegral (R := Pol s) (A := A) hi
  have hdim : ringKrullDim (R ⧸ RingHom.ker ρ) = ↑s := by
    rw [hd]
    simp [Pol,MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,ringKrullDim_eq_zero_of_field]
  let φ : A →ₐ[ℂ] Module.End ℂ (G) := Ideal.kerLiftAlg ρ
  refine ⟨s,hdim,φ.comp g,(Ideal.kerLiftAlg_injective _).comp hi,?_,?_⟩
  · intro p
    obtain ⟨q,hq⟩ := Ideal.Quotient.mk_surjective (g p)
    exact ⟨q,by rw [AlgHom.comp_apply,← hq]; rfl⟩
  obtain ⟨t,w,hw⟩ := Module.Finite.exists_fin (R := Pol s) (M := A)
  refine ⟨Fin t × Fin r,inferInstance,fun z => φ (w z.1) (u z.2),?_⟩
  intro U hu
  have aux (j : Fin r) (x : A) : ∀ p : Pol s, φ (g p * x) (u j) ∈ U := by
    have hx : x ∈ Submodule.span (Pol s) (Set.range w) := by rw [hw]; trivial
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k,rfl⟩ := hx
      intro p
      rw [map_mul,Module.End.mul_apply]
      exact hu (k,j) p
    | zero => intro p; simp
    | add x y _ _ ex ey =>
      intro p
      rw [mul_add,map_add,LinearMap.add_apply]
      exact U.add_mem (ex p) (ey p)
    | smul q x _ ex =>
      intro p
      change φ (g p * (g q * x)) (u j) ∈ U
      rw [← mul_assoc,← map_mul]
      exact ex _
  apply hu'
  intro j p
  have he := aux j (Ideal.Quotient.mk _ p) 1
  rw [map_one,one_mul] at he
  exact he

lemma normalized [Nontrivial M] :
    ∃ s : ℕ, supportDim n F = ↑s ∧ ∃ ψ : Pol s →ₐ[ℂ] Module.End ℂ (Gr F),
      Function.Injective ψ ∧ (∀ p, ∃ q, ψ p = symbolAction h q) ∧
      ∃ (ι : Type) (_ : Fintype ι) (v : ι → Gr F), Spanning ψ v := by
  have eq : supportDim n F = ringKrullDim (Symbols n ⧸ RingHom.ker (symbolAction h)) := by
    unfold supportDim; rw [action_ann]
  obtain ⟨r,d,v,hv⟩ := finiteGens h
  rw [eq]
  apply normalizedGeneral (symbolAction h) (zero_le_ringKrullDim_iff_nontrivial.mp
    (eq ▸ dimNonneg h)) (fun j => cls F (d j) (v j))
  intro U hu
  apply cls_span
  intro i x
  apply hv
  intro j a _
  rw [← action_symbol h]
  exact hu j _

variable {s : ℕ} {ι : Type} [Fintype ι]
    (ψ : Pol s →ₐ[ℂ] Module.End ℂ (Gr F)) (v : ι → Gr F)
    (hψ : ∀ p, ∃ q, ψ p = symbolAction h q)

lemma filExhaust (x : Gr F) : ∃ k : ℕ, x ∈ fil F k := by
  induction x using DirectSum.induction_on with
  | zero => exact ⟨0,Submodule.zero_mem _⟩
  | add x y hx hy =>
    obtain ⟨i,hi⟩ := hx
    obtain ⟨j,hj⟩ := hy
    exact ⟨i+j,Submodule.add_mem _ (filMono F (by omega) hi) (filMono F (by omega) hj)⟩
  | of i x =>
    obtain ⟨y,rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact ⟨i.toNat,d_le (show i ≤ (i.toNat:ℤ) by omega) ⟨y,rfl⟩⟩

include hψ in
lemma psiShift (p : Pol s) : ∃ k : ℕ, ∀ i, ∀ x ∈ fil F i, ψ p x ∈ fil F (k+i) := by
  obtain ⟨q,hq⟩ := hψ p
  obtain ⟨t,c,rfl⟩ := expansion q
  let k := ∑ a ∈ t, (wt a).toNat
  refine ⟨k,fun i x hx => ?_⟩
  rw [hq,map_sum,LinearMap.sum_apply]
  apply Submodule.sum_mem
  intro a ha
  rw [map_smul,action_symbol,LinearMap.smul_apply]
  have he : (wt a).toNat ≤ k := Finset.single_le_sum (f := fun a => (wt a).toNat)
    (fun _ _ => Nat.zero_le _) ha
  exact Submodule.smul_mem _ _ (filMono F (by omega) (filAct h a hx))

include hψ in
lemma B_le_fil : ∃ c : ℕ, 0 < c ∧ ∀ k : ℕ, B ψ v k ≤ fil F (↑(c*k+c)) := by
  obtain ⟨l,hl⟩ := uniformBound (P := fun j k => v j ∈ fil F k)
    (fun j => filExhaust (v j)) (fun _ _ _ hle hx => filMono F (by omega) hx)
  obtain ⟨m,hm⟩ := uniformBound
    (P := fun j k => ∀ i, ∀ x ∈ fil F i, ψ (mon (inc (0 : Fin s → ℕ) j)) x ∈ fil F (k+i))
    (fun j => psiShift h ψ hψ _) (fun _ _ _ he hx i x hmem => filMono F (by omega) (hx i x hmem))
  let c := m*s+l+1
  refine ⟨c,by unfold c; omega,fun k => Submodule.span_le.mpr ?_⟩
  rintro _ ⟨⟨a,j⟩,rfl⟩
  have aux (b : Fin s → ℕ) : ψ (mon b) (v j) ∈ fil F (↑(m * total b + l)) := by
    induction b using exp_ind with
    | hz => simpa [total,mon_zero] using hl j
    | hs b i ih =>
      rw [mon_inc,map_mul,Module.End.mul_apply]
      apply filMono F _ (hm i _ _ ih)
      simp only [total,inc_sum,Nat.mul_add,Nat.mul_one]
      omega
  have he : total (toNatVec a) ≤ s*k := by
    simpa [total] using Finset.sum_le_sum (s := Finset.univ) (f := toNatVec a)
      (g := fun _ => k) (fun j _ => Nat.le_of_lt_succ (a j).isLt)
  apply filMono F _ (aux (toNatVec a))
  have hub := Nat.mul_le_mul_left m he
  rw [← mul_assoc] at hub
  have he' := Nat.mul_le_mul_right k (show m*s ≤ c by unfold c; omega)
  have : l ≤ c := by unfold c; omega
  omega

include hψ in
lemma letterShift (hv : Spanning ψ v) :
    ∃ m : ℕ, ∀ (z : Letter n) k, ∀ x ∈ B ψ v k,
      monoAct h (raise z 0) x ∈ B ψ v (k+m) := by
  obtain ⟨m,hm⟩ := uniformBound
    (P := fun z : Letter n × ι => fun m => monoAct h (raise z.1 0) (v z.2) ∈ B ψ v m)
    (fun z => Bexhaust ψ v hv _) (fun _ _ _ he hx => Bmono ψ v he hx)
  refine ⟨m,fun z k x hx => ?_⟩
  induction hx using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ hu hw => rw [map_add]; exact Submodule.add_mem _ hu hw
  | smul c _ _ hu => rw [map_smul]; exact Submodule.smul_mem _ c hu
  | mem x hx =>
    obtain ⟨⟨a,j⟩,rfl⟩ := hx
    have e : monoAct h (raise z 0) * ψ (mon (toNatVec a)) =
        ψ (mon (toNatVec a)) * monoAct h (raise z 0) := by
      obtain ⟨p,hp⟩ := hψ (mon (toNatVec a))
      rw [hp,← action_symbol h,← map_mul,← map_mul,mul_comm]
    rw [← Module.End.mul_apply,e,Module.End.mul_apply]
    exact Bmul ψ v (k := k) (fun i => Nat.le_of_lt_succ (a i).isLt) (hm (z,j))

include hψ in
lemma fil_le_B (hv : Spanning ψ v) : ∃ c : ℕ, ∀ k : ℕ, fil F k ≤ B ψ v (c*k+c) := by
  obtain ⟨r,d,u,hu⟩ := finiteGens h
  obtain ⟨l,hl⟩ := uniformBound (P := fun j l => cls F (d j) (u j) ∈ B ψ v l)
    (fun j => Bexhaust ψ v hv _) (fun _ _ _ he hx => Bmono ψ v he hx)
  obtain ⟨m,hm⟩ := letterShift h ψ v hψ hv
  have aux (j : Fin r) (a : Exp n) :
      monoAct h a (cls F (d j) (u j)) ∈ B ψ v (m * (wt a).toNat + l) := by
    have step (z : Letter n) (b : Exp n)
        (hb : monoAct h b (cls F (d j) (u j)) ∈ B ψ v (m * (wt b).toNat + l)) :
        monoAct h (raise z b) (cls F (d j) (u j)) ∈ B ψ v (m * (wt (raise z b)).toNat + l) := by
      have he : raise z b = raise z 0 + b := by
        cases z <;> apply Prod.ext <;> simp [raise,incAdd]
      have w : (wt (raise z b)).toNat = (wt b).toNat + 1 := by
        rw [wtRaise]
        unfold wt
        omega
      rw [w,Nat.mul_add,mul_one,show m * (wt b).toNat + m + l = m * (wt b).toNat + l + m by omega,
        he,monoAct_mul,Module.End.mul_apply]
      exact hm z _ _ hb
    obtain ⟨a,b⟩ := a
    induction a using exp_ind with
    | hs a i ih => exact step (.inl i) (a,b) ih
    | hz =>
      induction b using exp_ind with
      | hs b i ih => exact step (.inr i) (0,b) ih
      | hz =>
        change monoAct h (0 : Exp n) _ ∈ _
        rw [monoAct_one,Module.End.one_apply]
        exact Bmono ψ v (by omega) (hl j)
  let t := ∑ j, (-(d j)).toNat
  let c := m + m*t + l
  refine ⟨c,fun k => iSup_le fun i => iSup_le fun hi => ?_⟩
  rintro _ ⟨x,rfl⟩
  apply hu
  intro j a ha
  have hj : (-d j).toNat ≤ t := Finset.single_le_sum (f := fun j => (-d j).toNat)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  apply Bmono ψ v _ (aux j a)
  have he := Nat.mul_le_mul_left m (show (wt a).toNat ≤ k+t by omega)
  rw [Nat.mul_add] at he
  have he' := Nat.mul_le_mul_right k (show m ≤ c by unfold c; omega)
  have : m*t+l ≤ c := by unfold c; omega
  omega

open Filter in
include h in
lemma growthDim [Nontrivial M] {d : ℕ} (hg : growth F d) : supportDim n F = ↑d := by
  obtain ⟨s,hs,ψ,hi,hr,ι,hι,v,hv⟩ := normalized h
  obtain ⟨_,_,p,hp,hd,N,hN⟩ := hg
  have hf (i : ℤ) := (filDim h i).1
  have hb := Bfinite ψ v
  suffices e : d = s by rw [e,hs]
  apply le_antisymm
  · obtain ⟨c,hc⟩ := fil_le_B h ψ v hr hv
    apply polynomialUpper (r := Fintype.card ι) (c := c) p hp hd
    filter_upwards [eventually_ge_atTop N] with k hk
    rw [hN k hk,← (filDim h k).2]
    exact_mod_cast (Submodule.finrank_mono (hc k)).trans (Bupper ψ v _)
  · obtain ⟨c,hc,hB⟩ := B_le_fil h ψ v hr
    apply polynomialLower (r := Fintype.card ι) (c := c) p hd
    filter_upwards [eventually_ge_atTop N] with k hk
    have hn : N ≤ c*k+c := (hk.trans (Nat.le_mul_of_pos_left _ hc)).trans (Nat.le_add_right _ _)
    rw [hN _ hn,← (filDim h _).2]
    exact_mod_cast (Blower ψ v hv hi k).trans (Nat.mul_le_mul_left _ (Submodule.finrank_mono (hB k)))

/-- Compute the Hilbert polynomial of the extra-variable extension
algebraically. Its degree-i dimension telescopes to that of F i, and
the degree comparison works even for a constant nonzero polynomial. -/
theorem bound : Specs.GeoVolumeTwo.DopGrowth.bound := by
  intro n M _ _ _ _ _ _
  apply bound_of_extendedHilbert
  intro F h
  obtain ⟨d,hg⟩ := hasGrowth h
  have hd := growthDim h hg
  obtain ⟨_,hc,p,hp,rfl,N,hN⟩ := hg
  obtain ⟨b,hb⟩ := h.2.2.1
  exact ⟨b,hb,p,hp,hd,N,fun i hi => by rw [hc b hb,hN i hi]⟩

end GeoVolumeTwo.DopGrowth
