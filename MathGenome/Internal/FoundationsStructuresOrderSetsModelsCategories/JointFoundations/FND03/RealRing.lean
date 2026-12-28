import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Order.Ring.InjSurj
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.RealRing
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Elimination
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.RingTranslation
import Mathlib.ModelTheory.Algebra.Field.IsAlgClosed
import Mathlib.Algebra.Order.Ring.Cone
import Mathlib.Analysis.Polynomial.Order
import Mathlib.Analysis.Real.Sqrt

open FirstOrder FirstOrder.Language FirstOrder.Ring FirstOrder.Field Polynomial
universe u v
noncomputable section
namespace JointFoundations.FND03.RealRing

theorem orderFormula (K : Type u) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [IsRealClosed K] (x y : K) : x < y ↔ ∃ z : K, z ≠ 0 ∧ y - x = z ^ 2 := by
  rw [← sub_pos]
  constructor
  · intro h
    obtain ⟨z,hz⟩ := IsRealClosed.nonneg_iff_isSquare.mp h.le
    exact ⟨z, fun e => h.ne' (by simp [hz,e]), by rw [hz, sq]⟩
  · rintro ⟨z,hz,e⟩
    rw [e]
    exact sq_pos_of_ne_zero hz

theorem embeddingOrder {K : Type u} {L : Type v} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [IsRealClosed K] [CompatibleRing K] [Field L] [LinearOrder L]
    [IsStrictOrderedRing L] [IsRealClosed L] [CompatibleRing L]
    (f : K ↪[Language.ring] L) (x y : K) : f x < f y ↔ x < y := by
  have ha (a b : K) : f (a + b) = f a + f b := by
    simpa using! f.map_fun addFunc ![a,b]
  have hm (a b : K) : f (a * b) = f a * f b := by
    simpa using! f.map_fun mulFunc ![a,b]
  suffices StrictMono f from this.lt_iff_lt
  intro a b h
  obtain ⟨z,hz⟩ := IsRealClosed.nonneg_iff_isSquare.mp (sub_nonneg.mpr h.le)
  have e := ha (b-a) a
  rw [sub_add_cancel, hz, hm] at e
  exact lt_of_le_of_ne (by rw [e]; exact le_add_of_nonneg_left (mul_self_nonneg _))
    (f.injective.ne h.ne)

open BoundedFormula

private def totalAx : Language.ring.Sentence :=
  ∀' ((∃' (&0 =' (&1 * &1))) ⊔ (∃' ((-&0) =' (&1 * &1))))

private def addAx : Language.ring.Sentence :=
  ∀' ∀' ∃' (((&0 * &0) + (&1 * &1)) =' (&2 * &2))

private def properAx : Language.ring.Sentence :=
  ∀' ∀' (((&0 * &0) =' (-(&1 * &1))) ⟹ ((&0 * &0) =' 0))

section
variable (K : Type v) [Field K] [CompatibleRing K]

private theorem totalSpec : K ⊨ totalAx ↔ ∀ x : K, IsSquare x ∨ IsSquare (-x) := by
  simp [totalAx, IsSquare, Sentence.Realize, Formula.Realize, Fin.snoc]

private theorem addSpec : K ⊨ addAx ↔ ∀ x y : K, IsSquare (x*x+y*y) := by
  simp [addAx, IsSquare, Sentence.Realize, Formula.Realize, Fin.snoc]

private theorem properSpec : K ⊨ properAx ↔ ∀ x y : K, x*x = -(y*y) → x*x = 0 := by
  simp [properAx, Sentence.Realize, Formula.Realize, Fin.snoc]

private theorem oddRoots [common.{u}.Model K] {p : K[X]} (hp : Odd p.natDegree) :
    ∃ x, p.IsRoot x := by
  have hmem : genericMonicPolyHasRoot p.natDegree ∈ common.{u} := by
    intro R _ _ _ _
    let := compatibleRingOfRing R
    apply (realize_genericMonicPolyHasRoot _).mpr
    rintro ⟨q,_,hq⟩
    exact IsRealClosed.exists_isRoot_of_odd_natDegree (f := q) (hq.symm ▸ hp)
  have hn : p ≠ 0 := by rintro rfl; simp at hp
  obtain ⟨x,hx⟩ := (realize_genericMonicPolyHasRoot (K := K) _).mp
    (Theory.realize_sentence_of_mem common.{u} hmem)
    ⟨_,monic_mul_leadingCoeff_inv hn,natDegree_mul_leadingCoeff_inv p hn⟩
  exact ⟨x, by simpa [IsRoot,eval_mul,leadingCoeff_ne_zero.mpr hn] using hx⟩
end

private theorem leSquare (K : Type v) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [IsRealClosed K] (x y : K) : x ≤ y ↔ IsSquare (y-x) :=
  sub_nonneg.symm.trans IsRealClosed.nonneg_iff_isSquare

private theorem buildOrder (K : Type v) [Field K] [CompatibleRing K]
    [common.{u}.Model K] : IsRealClosed K ∧
      ∃! o : LinearOrder K, @IsStrictOrderedRing K _ o.toPartialOrder := by
  classical
  have ht : totalAx ∈ common.{u} := by
    intro R _ _ _ _
    let := compatibleRingOfRing R
    exact (totalSpec R).mpr IsRealClosed.isSquare_or_isSquare_neg
  have ha : addAx ∈ common.{u} := by
    intro R _ _ _ _
    let := compatibleRingOfRing R
    exact (addSpec R).mpr fun x y => IsSquare.of_nonneg
      (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
  have hp : properAx ∈ common.{u} := by
    intro R _ _ _ _
    let := compatibleRingOfRing R
    apply (properSpec R).mpr
    intro x y h
    exact le_antisymm (h.le.trans (neg_nonpos.mpr (mul_self_nonneg y))) (mul_self_nonneg x)
  have total := (totalSpec K).mp (Theory.realize_sentence_of_mem common.{u} ht)
  have add := (addSpec K).mp (Theory.realize_sentence_of_mem common.{u} ha)
  have proper := (properSpec K).mp (Theory.realize_sentence_of_mem common.{u} hp)
  let C : RingCone K :=
    { carrier := {x | IsSquare x}
      zero_mem' := IsSquare.zero
      one_mem' := IsSquare.one
      add_mem' := by
        rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
        exact add a b
      mul_mem' := fun hx hy => IsSquare.mul hx hy
      eq_zero_of_mem_of_neg_mem' := by
        rintro _ ⟨a,rfl⟩ ⟨b,hb⟩
        exact proper a b (by rw [← hb, neg_neg]) }
  let : HasMemOrNegMem C := ⟨total⟩
  let o : LinearOrder K := .mkOfAddGroupCone C
  have : IsOrderedRing K := .mkOfCone C
  have rc : IsRealClosed K := IsRealClosed.of_linearOrderedField
    (fun {x} hx => by change IsSquare (x - 0) at hx; simpa using hx)
    (fun h => oddRoots.{u,v} K h)
  refine ⟨rc,o,inferInstance,?_⟩
  intro o' ho'
  exact LinearOrder.ext fun x y =>
    (@leSquare K _ o' ho' rc x y).trans (@leSquare K _ o (by infer_instance) rc x y).symm

theorem expansion (K : Type v) [s : Language.ring.Structure K] [Nonempty K]
    [h : common.{u}.Model K] :
    ∃ _ : Field K, (∃ c : CompatibleRing K, c.toStructure = s) ∧ IsRealClosed K ∧
      ∃! o : LinearOrder K, @IsStrictOrderedRing K _ o.toPartialOrder := by
  have : Theory.field.Model K := Theory.Model.mono h (by
    intro p hp R _ _ _ _
    let := compatibleRingOfRing R
    exact Theory.realize_sentence_of_mem Theory.field hp)
  let := fieldOfModelField K
  let := compatibleRingOfModelField K
  exact ⟨inferInstance, ⟨compatibleRingOfModelField K,rfl⟩, buildOrder.{u,v} K⟩


private theorem polyTerm (K : Type u) [Field K] [CompatibleRing K]
    (t : Language.ring.Term (Fin 1 ⊕ Fin 0)) :
    ∃ p : K[X], ∀ x : K, t.realize (Sum.elim (fun _ => x) default) = p.eval x := by
  induction t with
  | var i =>
    refine ⟨X, fun x => ?_⟩
    cases i with
    | inl => simp
    | inr i => exact Fin.elim0 i
  | func f ts ih =>
    choose p hp using ih
    cases f with
    | add => exact ⟨p 0 + p 1, fun x => by
        change Term.realize _ (Term.func addFunc ts) = _
        simp [Term.realize_func,hp]⟩
    | mul => exact ⟨p 0 * p 1, fun x => by
        change Term.realize _ (Term.func mulFunc ts) = _
        simp [Term.realize_func,hp]⟩
    | neg => exact ⟨-p 0, fun x => by
        change Term.realize _ (Term.func negFunc ts) = _
        simp [Term.realize_func,hp]⟩
    | zero => exact ⟨0, fun x => by
        change Term.realize _ (Term.func zeroFunc ts) = _
        simp [Term.realize_func]⟩
    | one => exact ⟨1, fun x => by
        change Term.realize _ (Term.func oneFunc ts) = _
        simp [Term.realize_func]⟩

theorem unary (K : Type u) [Field K] [CompatibleRing K] (p : Language.ring.Formula (Fin 1))
    (h : p.IsQF) : {x : K | p.Realize (fun _ => x)}.Finite ∨
      {x : K | ¬ p.Realize (fun _ => x)}.Finite := by
  induction h with
  | falsum => left; simp [Formula.Realize, BoundedFormula.Realize]
  | of_isAtomic h =>
    cases h with
    | rel r => cases r
    | equal t s =>
      obtain ⟨a,ha⟩ := polyTerm K t
      obtain ⟨b,hb⟩ := polyTerm K s
      change {x : K | t.realize (Sum.elim (fun _ => x) default) =
        s.realize (Sum.elim (fun _ => x) default)}.Finite ∨ _
      by_cases he : a = b
      · right
        change {x : K | ¬ t.realize (Sum.elim (fun _ => x) default) =
          s.realize (Sum.elim (fun _ => x) default)}.Finite
        simp [ha,hb,he]
      · left
        exact (finite_setOfPred_isRoot (sub_ne_zero.mpr he)).subset fun x hx => by
          simpa [Set.mem_ofPred_eq, IsRoot,eval_sub,sub_eq_zero,ha,hb] using hx
  | imp _ _ ih iq =>
    rcases ih with h|h
    · right
      exact h.subset fun x hx => Classical.byContradiction fun hn => hx fun hp => (hn hp).elim
    rcases iq with q|q
    · left
      exact (h.union q).subset fun x hx => or_iff_not_imp_left.mpr fun hh => hx (not_not.mp hh)
    · right
      exact q.subset fun x hx hq => hx fun _ => hq

theorem realClosedReal : IsRealClosed ℝ := by
  apply IsRealClosed.of_linearOrderedField
  · exact fun {x} h => ⟨Real.sqrt x, (Real.mul_self_sqrt h).symm⟩
  intro p hp
  by_contra! hn
  have h₁ (y : ℝ) (h : p.IsRoot y) : y < 0 := (hn y h).elim
  have h₂ (y : ℝ) (h : p.IsRoot y) : 0 < y := (hn y h).elim
  have e : Int.negOnePow (p.natDegree : ℤ) = -1 := Int.negOnePow_odd _ (by simpa)
  rcases le_total 0 p.leadingCoeff with h|h
  · have hl := zero_lt_eval_of_roots_lt_of_leadingCoeff_nonneg h₁ h
    have hr := zero_lt_negOnePow_mul_eval_of_lt_roots_of_leadingCoeff_nonneg h₂ h
    rw [e] at hr
    exact hl.not_ge (by simpa using hr.le)
  · have hl := eval_lt_zero_of_roots_lt_of_leadingCoeff_nonpos h₁ h
    have hr := negOnePow_mul_eval_lt_zero_of_lt_roots_of_leadingCoeff_nonpos h₂ h
    rw [e] at hr
    exact hl.not_ge (by simpa using hr.le)

private theorem noQE (K : Type u) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [IsRealClosed K] : ¬ EliminatesQuantifiers common.{u} := by
  let := compatibleRingOfRing K
  have : common.{u}.Model K := ⟨fun p hp => hp K⟩
  let p : Language.ring.Formula (Fin 1) := ∃' (Term.var (Sum.inl 0) =' (&0 * &0))
  intro h
  obtain ⟨q,hq,he⟩ := h 1 p
  have eq (x : K) : q.Realize (fun _ => x) ↔ 0 ≤ x := by
    rw [← he.realize_iff, IsRealClosed.nonneg_iff_isSquare]
    simp [p,Formula.Realize,Fin.snoc,IsSquare]
  rcases unary K q hq with h|h
  · exact Set.Ici_infinite (0 : K) (h.subset fun x hx => (eq x).mpr hx)
  · exact Set.Iio_infinite (0 : K) (h.subset fun x hx hq => (not_le.mpr hx) ((eq x).mp hq))

theorem nonElimination : ¬ EliminatesQuantifiers common.{u} := by
  have : IsStrictOrderedRing (ULift.{u} ℝ) :=
    Function.Injective.isStrictOrderedRing ULift.down rfl rfl
      (fun _ _ => rfl) (fun _ _ => rfl) Iff.rfl Iff.rfl
  have : IsRealClosed (ULift.{u} ℝ) := by
    have := realClosedReal
    apply IsRealClosed.of_linearOrderedField
    · intro x hx
      obtain ⟨y,hy⟩ := IsSquare.of_nonneg (show 0 ≤ x.down from hx)
      exact ⟨ULift.up y, ULift.ext hy⟩
    intro p hp
    let e : ULift.{u} ℝ ≃+* ℝ := ULift.ringEquiv
    obtain ⟨x,hx⟩ := IsRealClosed.exists_isRoot_of_odd_natDegree
      (f := p.map e.toRingHom) (by rw [natDegree_map_eq_of_injective e.injective]; exact hp)
    refine ⟨e.symm x, e.injective ?_⟩
    change e.toRingHom (p.eval (e.symm x)) = e.toRingHom 0
    rw [← eval_map_apply, map_zero]
    simpa using hx
  exact noQE (ULift.{u} ℝ)

end JointFoundations.FND03.RealRing
