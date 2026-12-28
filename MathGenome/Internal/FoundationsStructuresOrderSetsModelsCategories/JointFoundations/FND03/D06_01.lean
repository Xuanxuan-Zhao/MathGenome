import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.D06_01
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.TranscendentalSigns
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.RealizeTypes

namespace JointFoundations.FND03.Valued
open ValuedSyntax FirstOrder FirstOrder.Language Polynomial Cardinal
universe u v w z
noncomputable section
namespace OnePoint
variable {A : Type u} {K : Type v} {B : Type w} [Field A] [Field K] [Field B]

abbrev Vars (A : Type u) := (A ⊕ Fin 1) ⊕ Fin 0

def poly (t : divLanguage.Term (Vars A)) : A[X] :=
  letI := RingTranslation.model (R := RingTranslation.Binary) (K := A[X]) (fun _ _ => False)
  t.realize (Sum.elim (Sum.elim C (fun _ => X)) Fin.elim0)

theorem poly_eval (W : ValuationSubring K) (i : A →+* K) (a : K)
    (t : divLanguage.Term (Vars A)) :
    letI := divStructure W
    eval₂RingHom i a (poly t) =
      t.realize (Sum.elim (Sum.elim i (fun _ => a)) default) := by
  let := divStructure W
  induction t with
  | var x =>
    rcases x with (x|x)|x
    · exact eval₂_C ..
    · exact eval₂_X ..
    · exact Fin.elim0 x
  | func f ts ih =>
    cases f
    · exact (map_add (eval₂RingHom i a) (poly (ts 0)) (poly (ts 1))).trans
        (congrArg₂ (· + ·) (ih 0) (ih 1))
    · exact (map_mul (eval₂RingHom i a) (poly (ts 0)) (poly (ts 1))).trans
        (congrArg₂ (· * ·) (ih 0) (ih 1))
    · exact (map_neg (eval₂RingHom i a) (poly (ts 0))).trans (congrArg Neg.neg (ih 0))
    · exact map_zero (eval₂RingHom i a)
    · exact map_one (eval₂RingHom i a)

variable (W : ValuationSubring K) (U : ValuationSubring B)
  (i : A →+* K) (j : A →+* B) (a : K)

def Matches (b : B) (p q : A[X]) : Prop :=
  (eval₂RingHom i a p = eval₂RingHom i a q ↔ eval₂RingHom j b p = eval₂RingHom j b q) ∧
  (Divides W (eval₂RingHom i a p) (eval₂RingHom i a q) ↔
    Divides U (eval₂RingHom j b p) (eval₂RingHom j b q))

theorem supportQF (φ : divLanguage.Formula (A ⊕ Fin 1)) (h : φ.IsQF) :
    letI := divStructure W
    letI := divStructure U
    ∃ P : Finset A[X], ∀ b : B, (∀ p ∈ P, ∀ q ∈ P, Matches W U i j a b p q) →
      (φ.Realize (Sum.elim i (fun _ => a)) ↔ φ.Realize (Sum.elim j (fun _ => b))) := by
  classical
  let := divStructure W
  let := divStructure U
  induction h with
  | falsum => exact ⟨∅, fun _ _ => Iff.rfl⟩
  | of_isAtomic h =>
    cases h with
    | equal t s =>
      refine ⟨{poly t, poly s}, fun b hb => ?_⟩
      have e := (hb (poly t) (by simp) (poly s) (by simp)).1
      rw [poly_eval W, poly_eval W, poly_eval U, poly_eval U] at e
      exact e
    | rel r ts =>
      cases r
      refine ⟨{poly (ts 0), poly (ts 1)}, fun b hb => ?_⟩
      have e := (hb (poly (ts 0)) (by simp) (poly (ts 1)) (by simp)).2
      rw [poly_eval W, poly_eval W, poly_eval U, poly_eval U] at e
      exact e
  | imp _ _ h₁ h₂ =>
    obtain ⟨P,hP⟩ := h₁
    obtain ⟨Q,hQ⟩ := h₂
    refine ⟨P ∪ Q, fun b hb => imp_congr (hP b ?_) (hQ b ?_)⟩
    · exact fun p hp q hq => hb p (Finset.mem_union_left _ hp) q (Finset.mem_union_left _ hq)
    · exact fun p hp q hq => hb p (Finset.mem_union_right _ hp) q (Finset.mem_union_right _ hq)

abbrev Params (j : A →+* B) := Set.range j
abbrev assignment (j : A →+* B) (x : Fin 1 → B) : Params j ⊕ Fin 1 → B :=
  Sum.elim Subtype.val x

theorem termOf (p : A[X]) :
    letI := divStructure U
    ∃ t : divLanguage.Term (Params j ⊕ Fin 1), ∀ x : Fin 1 → B,
      t.realize (assignment j x) = eval₂RingHom j (x 0) p := by
  let := divStructure U
  induction p using Polynomial.induction_on with
  | C c =>
    exact ⟨.var (.inl ⟨j c,c,rfl⟩), fun x => (eval₂_C ..).symm⟩
  | add p q hp hq =>
    obtain ⟨t,ht⟩ := hp
    obtain ⟨s,hs⟩ := hq
    refine ⟨.func ringFunc.add ![t,s], fun x => ?_⟩
    rw [map_add, ← ht, ← hs]
    rfl
  | monomial n c h =>
    obtain ⟨t,ht⟩ := h
    refine ⟨.func ringFunc.mul ![t,.var (.inr 0)], fun x => ?_⟩
    rw [pow_succ, ← mul_assoc, map_mul, ← ht]
    exact congrArg (t.realize (assignment j x) * ·) (eval₂_X ..).symm

theorem testOf (p q : A[X]) :
    letI := divStructure U
    ∃ φ : divLanguage[[Params j]].Formula (Fin 1), ∀ x : Fin 1 → B,
      φ.Realize x ↔ Divides U (eval₂RingHom j (x 0) p) (eval₂RingHom j (x 0) q) := by
  let := divStructure U
  obtain ⟨t,ht⟩ := termOf U j p
  obtain ⟨s,hs⟩ := termOf U j q
  let r : divLanguage.Relations 2 := RingTranslation.Binary.symbol
  let ψ := r.formula₂ t s
  refine ⟨BoundedFormula.constantsVarsEquiv.symm ψ, fun x => ?_⟩
  rw [← ht, ← hs]
  unfold Formula.Realize
  rw [← BoundedFormula.realize_constantsVarsEquiv, Equiv.apply_symm_apply]
  exact Formula.realize_rel₂ (R := r) (v := assignment j x) (t₁ := t) (t₂ := s)

theorem smallRange (κ : Cardinal.{z}) (h : lift.{z} (#A) < lift.{u} κ) :
    lift.{z} (#(Params j)) < lift.{w} κ := by
  apply (lift_lt.{_,u}).mp
  have h₁ := (lift_le.{z}).mpr (mk_range_le_lift (f := j))
  have h₂ := (lift_lt.{_,w}).mpr h
  simp only [lift_lift] at *
  exact h₁.trans_lt h₂

/-- Each comparison or its negation cuts out a closed set of complete types. -/
theorem allSigns
    (fin : ∀ P : Finset A[X], ∃ b : B, ∀ p ∈ P, ∀ q ∈ P, Matches W U i j a b p q)
    (κ : Cardinal.{z}) (h : lift.{z} (#A) < lift.{u} κ)
    (sat : letI := divStructure U
           Specs.JointFoundations.FND03.IsSaturated_value divLanguage B κ) :
    ∃ b : B, ∀ p q, Matches W U i j a b p q := by
  classical
  let := divStructure U
  let T := namedTheory divLanguage (Params j)
  choose φ hφ using testOf U j
  let D (r : A[X] × A[X]) := Divides W (eval₂RingHom i a r.1) (eval₂RingHom i a r.2)
  let S (r : A[X] × A[X]) : Set (T.CompleteType (Fin 1)) :=
    {t | D r ↔ Formula.equivSentence (φ r.1 r.2) ∈ t}
  have closed (r) : IsClosed (S r) := by
    have hc := _root_.CompleteType.isClopen_typesWith (T := T)
      (Formula.equivSentence (φ r.1 r.2))
    by_cases e : D r
    · simp only [S,e,true_iff]
      exact hc.isClosed
    · simp only [S,e,false_iff]
      exact hc.isOpen.isClosed_compl
  have mem (r : A[X] × A[X]) (x : Fin 1 → B) :
      T.typeOf x ∈ S r ↔ (D r ↔ Divides U (eval₂RingHom j (x 0) r.1)
        (eval₂RingHom j (x 0) r.2)) :=
    iff_congr Iff.rfl (Theory.CompleteType.formula_mem_typeOf.trans (hφ _ _ x))
  have finiteMeet (s : Finset (A[X] × A[X])) : (⋂ r ∈ s, S r).Nonempty := by
    obtain ⟨b,hb⟩ := fin (s.image Prod.fst ∪ s.image Prod.snd)
    refine ⟨T.typeOf (fun _ : Fin 1 => b), Set.mem_iInter₂.mpr fun r hr =>
      (mem r _).mpr (hb r.1 ?_ r.2 ?_).2⟩
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hr)
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hr)
  obtain ⟨t,ht⟩ := CompactSpace.iInter_nonempty closed finiteMeet
  obtain ⟨x,rfl⟩ := sat.2 (Params j) (smallRange j κ h) t
  have hd (p q : A[X]) := (mem (p,q) x).mp (Set.mem_iInter.mp ht (p,q))
  refine ⟨x 0, fun p q => ⟨?_,hd p q⟩⟩
  simpa only [D,map_zero,map_sub,zero_divides_iff,sub_eq_zero] using hd 0 (p-q)

/-- Transfer evaluation through fractions. A denominator evaluating to zero
in a representation of zero can always be replaced by one. -/
theorem fractions [Algebra A K] (b : B)
    (hm : ∀ p q, Matches W U (algebraMap A K) j a b p q) :
    let E := IntermediateField.adjoin A ({a} : Set K)
    ∃ f : E →+* B, (∀ c : A, f (algebraMap A E c) = j c) ∧
      ∀ x y : E, Divides W (x : K) (y : K) ↔ Divides U (f x) (f y) := by
  let E := IntermediateField.adjoin A ({a} : Set K)
  let l := eval₂RingHom (algebraMap A K) a
  let r := eval₂RingHom j b
  have eq (p q) : l p = l q ↔ r p = r q := (hm p q).1
  have nz (p) (hp : l p ≠ 0) : r p ≠ 0 := by
    simpa only [map_zero] using (eq p 0).not.mp (by simpa only [map_zero] using hp)
  have repr (x : E) : ∃ p q, l q ≠ 0 ∧ (x : K) = l p / l q := by
    obtain ⟨p,q,hx⟩ := (IntermediateField.mem_adjoin_simple_iff A (x : K)).mp x.property
    change (x : K) = l p / l q at hx
    by_cases hq : l q = 0
    · exact ⟨0,1,by simp,by simp [hx,hq]⟩
    exact ⟨p,q,hq,hx⟩
  choose P Q hn he using repr
  let f (x : E) := r (P x) / r (Q x)
  have calcF (x : E) (p q) (hq : l q ≠ 0) (hx : (x : K) = l p / l q) :
      f x = r p / r q := by
    apply (div_eq_div_iff (nz _ (hn x)) (nz _ hq)).mpr
    rw [← map_mul, ← map_mul, ← eq, map_mul, map_mul]
    exact (div_eq_div_iff (hn x) hq).mp ((he x).symm.trans hx)
  have const (x : E) (p) (hx : (x : K) = l p) : f x = r p := by
    simpa using calcF x p 1 (by simp) (by simpa using hx)
  let F : E →+* B := {
    toFun := f
    map_zero' := by simpa using const 0 0 (by simp)
    map_one' := by simpa using const 1 1 (by simp)
    map_add' := by
      intro x y
      have e := calcF (x+y) (P x * Q y + Q x * P y) (Q x * Q y)
        (by rw [map_mul]; exact mul_ne_zero (hn x) (hn y)) (by
          change (x : K) + (y : K) = _
          rw [he x, he y, div_add_div _ _ (hn x) (hn y), map_add, map_mul, map_mul, map_mul])
      change f (x+y) = r (P x) / r (Q x) + r (P y) / r (Q y)
      rw [e, map_add, map_mul, map_mul, map_mul,
        div_add_div _ _ (nz _ (hn x)) (nz _ (hn y))]
    map_mul' := by
      intro x y
      have e := calcF (x*y) (P x * P y) (Q x * Q y)
        (by rw [map_mul]; exact mul_ne_zero (hn x) (hn y)) (by
          change (x : K) * (y : K) = _
          rw [he x, he y, div_mul_div_comm, map_mul, map_mul])
      change f (x*y) = r (P x) / r (Q x) * (r (P y) / r (Q y))
      rw [e, map_mul, map_mul, div_mul_div_comm] }
  refine ⟨F,fun c => ?_,fun x y => ?_⟩
  · exact (const _ (C c) (eval₂_C ..).symm).trans (eval₂_C ..)
  · change Divides W (x : K) (y : K) ↔
      Divides U (r (P x) / r (Q x)) (r (P y) / r (Q y))
    rw [he x, he y, divides_fractions W _ _ _ _ (hn x) (hn y),
      divides_fractions U _ _ _ _ (nz _ (hn x)) (nz _ (hn y)),
      ← map_mul, ← map_mul, ← map_mul, ← map_mul]
    exact (hm _ _).2

end OnePoint

open OnePoint in
theorem transcendentalExtension : Laws.transcendentalExtension.{u,v,w,z} := by
  classical
  intro A K B _ _ _ _ _ _ V W U _ j hi hj a ha
  let := divStructure W
  let := divStructure U
  have fin : ∀ P : Finset A[X], ∃ b : B,
      ∀ p ∈ P, ∀ q ∈ P, Matches W U (algebraMap A K) j a b p q :=
    transcendentalSigns V W U j hi hj a ha
  constructor
  · intro s hs
    choose P hP using fun φ : s =>
      supportQF W U (algebraMap A K) j a φ.val (hs _ φ.property)
    obtain ⟨b,hb⟩ := fin (Finset.univ.biUnion P)
    refine ⟨b,fun φ hφ => hP ⟨φ,hφ⟩ b ?_⟩
    have sub : P ⟨φ,hφ⟩ ⊆ Finset.univ.biUnion P :=
      fun _ hp => Finset.mem_biUnion.mpr ⟨⟨φ,hφ⟩,Finset.mem_univ _,hp⟩
    exact fun p hp q hq => hb p (sub hp) q (sub hq)
  · intro κ hκ _ sat
    obtain ⟨b,hb⟩ := allSigns W U (algebraMap A K) j a fin κ hκ sat
    exact fractions W U j a b hb

end
end JointFoundations.FND03.Valued
