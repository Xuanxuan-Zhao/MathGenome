import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.RingTranslation
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.ACVF
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.QE
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.D06_01
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.ValuedInterpret
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Conjugacy
import Mathlib.FieldTheory.AlgebraicClosure

open FirstOrder FirstOrder.Language
namespace JointFoundations.FND03
open RingTranslation MvPolynomial
namespace Valued.ACVF

variable {K B : Type} [Field K] [Field B] (W : ValuationSubring K) (U : ValuationSubring B)
  {n : ℕ}

theorem polynomialSigns (x : Fin n → K) (y : Fin n → B) :
    letI := divStructure W
    letI := divStructure U
    SameQF (L := divLanguage) x y →
    ∀ p q : Poly (Fin n), Divides W (aeval x p) (aeval x q) ↔
      Divides U (aeval y p) (aeval y q) := by
  let := divStructure W
  let := divStructure U
  intro h p q
  let r : divLanguage.Relations 2 := Binary.symbol
  let t := asTerm Binary p
  let s := asTerm Binary q
  have H := h (r.formula₂ t s) (BoundedFormula.IsAtomic.rel _ _).isQF
  rw [Formula.realize_rel₂, Formula.realize_rel₂] at H
  change Divides W (t.realize x) (s.realize x) ↔ Divides U (t.realize y) (s.realize y) at H
  unfold t s at H
  rw [evalTerm (divRel W.valuation), evalTerm (divRel W.valuation),
    evalTerm (divRel U.valuation), evalTerm (divRel U.valuation)] at H
  exact H

theorem ringStep (x : Fin n → K) (y : Fin n → B)
    (h : ∀ p q : Poly (Fin n), Divides W (aeval x p) (aeval x q) ↔
      Divides U (aeval y p) (aeval y q)) :
    ∃ (R : Subring K) (j : R →+* B), Function.Injective j ∧
      (∀ a b : R, Divides W a b ↔ Divides U (j a) (j b)) ∧
      ∀ i, ∃ a : R, (a : K) = x i ∧ j a = y i := by
  let l : Poly (Fin n) →+* K := (aeval x).toRingHom
  let r : Poly (Fin n) →+* B := (aeval y).toRingHom
  have hz (p) : l p = 0 ↔ r p = 0 := by
    have e : Divides W (l 0) (l p) ↔ Divides U (r 0) (r p) := h 0 p
    simpa only [map_zero, zero_divides_iff] using e
  let f := l.rangeRestrict
  have hf : Function.Surjective f := by
    rintro ⟨_,p,rfl⟩
    exact ⟨p,rfl⟩
  have hk : RingHom.ker f ≤ RingHom.ker r := by
    intro p hp
    exact (hz p).mp (congrArg Subtype.val (show f p = 0 from hp))
  let j := f.liftOfSurjective hf ⟨r,hk⟩
  have hj (p) : j (f p) = r p := RingHom.liftOfSurjective_comp_apply f hf ⟨r,hk⟩ p
  refine ⟨l.range,j,?_,?_,?_⟩
  · intro a b hab
    obtain ⟨p,hp⟩ := hf (a-b)
    have e : r p = 0 := by rw [← hj, hp, map_sub, hab, sub_self]
    exact sub_eq_zero.mp (hp.symm.trans (Subtype.ext ((hz p).mpr e)))
  · intro a b
    obtain ⟨p,rfl⟩ := hf a
    obtain ⟨q,rfl⟩ := hf b
    rw [hj,hj]
    exact h p q
  · intro i
    refine ⟨f (X i),aeval_X x i, (hj _).trans (aeval_X y i)⟩

theorem fractions (R : Subring K) (j : R →+* B) (hj : Function.Injective j)
    (h : ∀ a b : R, Divides W a b ↔ Divides U (j a) (j b)) :
    ∃ (i : FractionRing R →+* K) (k : FractionRing R →+* B),
      (∀ a b, Divides W (i a) (i b) ↔ Divides U (k a) (k b)) ∧
      ∀ a : R, i (algebraMap R (FractionRing R) a) = a ∧
        k (algebraMap R (FractionRing R) a) = j a := by
  have hi : Function.Injective R.subtype := Subtype.val_injective
  let i : FractionRing R →+* K := IsFractionRing.lift hi
  let k : FractionRing R →+* B := IsFractionRing.lift hj
  let f := algebraMap R (FractionRing R)
  have ei (a) : i (f a) = R.subtype a := IsFractionRing.lift_algebraMap hi a
  have ek (a) : k (f a) = j a := IsFractionRing.lift_algebraMap hj a
  refine ⟨i,k,?_,fun a => ⟨ei a,ek a⟩⟩
  intro x y
  obtain ⟨a,b,hb,rfl⟩ := IsFractionRing.div_surjective R x
  obtain ⟨c,d,hd,rfl⟩ := IsFractionRing.div_surjective R y
  have nb := nonZeroDivisors.ne_zero hb
  have nd := nonZeroDivisors.ne_zero hd
  simp only [map_div₀, IsFractionRing.lift_algebraMap, i, k]
  rw [divides_fractions W _ _ _ _ ((map_ne_zero_iff _ hi).mpr nb)
      ((map_ne_zero_iff _ hi).mpr nd),
    divides_fractions U _ _ _ _ ((map_ne_zero_iff _ hj).mpr nb)
      ((map_ne_zero_iff _ hj).mpr nd), ← map_mul, ← map_mul, ← map_mul, ← map_mul]
  exact h (a*d) (c*b)

variable [IsAlgClosed K] [IsAlgClosed B]

theorem closedBase (x : Fin n → K) (y : Fin n → B) :
    letI := divStructure W
    letI := divStructure U
    SameQF (L := divLanguage) x y →
    ∃ (A : Type) (_ : Field A) (_ : Algebra A K) (_ : IsAlgClosed A)
      (V : ValuationSubring A) (j : A →+* B) (t : Fin n → A),
      IsValuedEmbedding V W (algebraMap A K) ∧ IsValuedEmbedding V U j ∧
      algebraMap A K ∘ t = x ∧ j ∘ t = y := by
  intro h
  obtain ⟨R,j,hj,hd,ht⟩ := ringStep W U x y (polynomialSigns W U x y h)
  obtain ⟨i,k,hik,he⟩ := fractions W U R j hj hd
  let F := FractionRing R
  let : Algebra F K := i.toAlgebra
  let A := algebraicClosure F K
  let V := W.comap (algebraMap A K)
  let D := W.comap i
  have hw : IsValuedEmbedding V W (algebraMap A K) := extends_iff_comap.mpr rfl
  have hi : IsValuedEmbedding D W i := extends_iff_comap.mpr rfl
  have hk : IsValuedEmbedding D U k := fun a b => (hi a b).trans (hik a b)
  have hv : IsValuedEmbedding D V (algebraMap F A) :=
    fun a b => (hi a b).trans (hw (algebraMap F A a) (algebraMap F A b)).symm
  obtain ⟨f,hf,ef⟩ := extend_valued_embedding hv hk
  choose t tx ty using ht
  refine ⟨A,inferInstance,inferInstance,IsAlgClosure.isAlgClosed F,
    V,f,fun m => algebraMap F A (algebraMap R F (t m)),hw,hf,?_,?_⟩
  · exact funext fun m => ((he (t m)).1.trans (tx m))
  · exact funext fun m => (ef _).trans ((he (t m)).2.trans (ty m))

omit [IsAlgClosed K] [IsAlgClosed B] in
theorem preserve (j : K →+* B) (hj : IsValuedEmbedding W U j)
    {α : Type} (p : divLanguage.Formula α) (hp : p.IsQF) (x : α → K) :
    letI := divStructure W
    letI := divStructure U
    p.Realize (j ∘ x) ↔ p.Realize x := by
  let := divStructure W
  let := divStructure U
  let e : K ↪[divLanguage] B := {
    toFun := j
    inj' := j.injective
    map_fun' := by
      intro m f z
      cases f
      · exact map_add j _ _
      · exact map_mul j _ _
      · exact map_neg j _
      · exact map_zero j
      · exact map_one j
    map_rel' := by
      intro m r z
      cases r
      exact (hj (z 0) (z 1)).symm }
  have H := hp.realize_embedding e (v := x) (xs := default)
  rw [Subsingleton.elim (e ∘ (default : Fin 0 → K)) default] at H
  exact H

omit [IsAlgClosed K] in
theorem point {A : Type} [Field A] [Algebra A K] [IsAlgClosed A]
    (V : ValuationSubring A) (j : A →+* B)
    (hw : IsValuedEmbedding V W (algebraMap A K)) (hj : IsValuedEmbedding V U j)
    [Nontrivial (Gamma U)] (z : K) (s : Finset (divLanguage.Formula (A ⊕ Fin 1)))
    (hs : ∀ p ∈ s, p.IsQF) :
    letI := divStructure W
    letI := divStructure U
    ∃ b : B, ∀ p ∈ s, p.Realize (Sum.elim (algebraMap A K) (fun _ => z)) ↔
      p.Realize (Sum.elim j (fun _ => b)) := by
  by_cases hz : IsAlgebraic A z
  · have hm : z ∈ algebraicClosure A K := mem_algebraicClosure_iff.mpr hz
    rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure A K)] at hm
    obtain ⟨c,rfl⟩ := IntermediateField.mem_bot.mp hm
    refine ⟨j c,fun p hp => ?_⟩
    let w : A ⊕ Fin 1 → A := Sum.elim id (fun _ => c)
    have e {E : Type} [Field E] (g : A →+* E) :
        g ∘ w = Sum.elim g (fun _ => g c) := by funext a; cases a <;> rfl
    rw [← e,← e]
    exact (preserve V W _ hw p (hs p hp) w).trans (preserve V U _ hj p (hs p hp) w).symm
  · exact (transcendentalExtension.{0,0,0,0} V W U j hw hj z hz).1 s hs

omit [IsAlgClosed B] in
theorem gammaNontrivial (h : ∃ x : B, x ∉ U) : Nontrivial (Gamma U) := by
  obtain ⟨x,hx⟩ := h
  have hn : x ≠ 0 := by rintro rfl; exact hx U.zero_mem
  refine ⟨finiteValue U 1,finiteValue U (Units.mk0 x hn),fun e => hx ?_⟩
  have d := (finiteValue_le_iff U 1 (Units.mk0 x hn)).mp e.le
  change U.valuation x ≤ U.valuation 1 at d
  rwa [map_one, U.valuation_le_one_iff] at d

theorem transfer (hu : ∃ b : B, b ∉ U) (x : Fin n → K) (y : Fin n → B)
    (s : List (TupleFormula divLanguage (n+1))) (hs : ∀ p ∈ s, IsLiteral p) :
    letI := divStructure W
    letI := divStructure U
    SameQF (L := divLanguage) x y →
    (∃ z : K, ∀ p ∈ s, p.Realize (Fin.snoc x z)) →
    ∃ b : B, ∀ p ∈ s, p.Realize (Fin.snoc y b) := by
  classical
  let := divStructure W
  let := divStructure U
  rintro h ⟨z,hz⟩
  obtain ⟨A,fa,ak,ca,V,j,t,hw,hj,rfl,rfl⟩ := closedBase W U x y h
  let := gammaNontrivial U hu
  let g : Fin (n+1) → A ⊕ Fin 1 := Fin.snoc (Sum.inl ∘ t) (.inr 0)
  let f := fun p : TupleFormula divLanguage (n+1) => Formula.relabel g p
  have hq : ∀ p ∈ s.toFinset.image f, p.IsQF := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    have hqf : q.IsQF := by
      rcases hs q (List.mem_toFinset.mp hq) with a | ⟨r,a,rfl⟩
      · exact a.isQF
      · exact a.isQF.not
    exact hqf.relabel (n := 0) (Sum.inl ∘ g)
  obtain ⟨b,hb⟩ := point W U V j hw hj z _ hq
  refine ⟨b,fun p hp => ?_⟩
  have e {E : Type} (k : A → E) (w : E) :
      Sum.elim k (fun _ : Fin 1 => w) ∘ g = Fin.snoc (k ∘ t) w := by
    funext i
    cases i using Fin.lastCases <;> simp [g]
  have H := hb (f p) (Finset.mem_image_of_mem f (List.mem_toFinset.mpr hp))
  simp only [f, Formula.realize_relabel,e] at H
  exact H.mp (hz p hp)

end Valued.ACVF

open ValuedSyntax

theorem acvfQE : Specs.JointFoundations.FND03.acvfQE_type := by
  obtain ⟨_,T,hT⟩ := Interpret.fieldTheory.{0}
  refine ⟨T,?_,fun F _ _ => (hT F).2⟩
  apply qeOfLiterals
  intro M N n x y h s hs
  obtain ⟨fm,W,em,cm,hm⟩ := (hT M).2.mp (by infer_instance)
  obtain ⟨fnn,U,en,cn,hn⟩ := (hT N).2.mp (by infer_instance)
  rw [em,en] at h ⊢
  exact ⟨Valued.ACVF.transfer W U hn x y s hs h,
    Valued.ACVF.transfer U W hm y x s hs (fun p hp => (h p hp).symm)⟩

end JointFoundations.FND03
