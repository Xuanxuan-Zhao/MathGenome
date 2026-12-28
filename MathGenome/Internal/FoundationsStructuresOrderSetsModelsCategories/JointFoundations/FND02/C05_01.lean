import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.C05_01
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ClassReflection
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_05
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language
universe w
namespace JointFoundations.FND02
open Core Core.Omega Reflection
namespace Reflection
variable {M : Type w} [Nonempty M] {E : M → M → Prop}

open private realizeMember realizeEqual from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.OrdinalOrder

private theorem limitStage {b : M} (h : truth E (Core.nonzeroLimit ()) (fun _ => b)) :
    OrdinalRec.limitAt E b := by
  let _ := Core.interpret E
  unfold truth at h
  simp only [Core.nonzeroLimit,Core.ordinalZero,Core.ordinalSucc,Core.empty,Core.successor,
    Core.bex,Formula.realize_inf,Formula.realize_not,existClause,univClause,Formula.realize_iff,
    Formula.realize_sup,realizeMember,realizeEqual,Option.elim] at h
  refine ⟨h.1.2,?_⟩
  rintro ⟨t,ht⟩
  exact h.2 ⟨t,(ht t).mpr (.inr rfl),ht⟩

-- instanceRel puts the output first, Core.stageAt puts the index first.
private def reverseSlots : Option (Option (Fin 0)) → Option (Option (Fin 0))
  | none => some none
  | some none => none
  | some (some i) => some (some i)

private theorem stageRelation (E : M → M → Prop) (q : ClassRec.Rel 0) (v : Fin 0 → M) :
    Core.stageAt E (Formula.relabel reverseSlots q) v = instanceRel E q v := by
  funext a s
  let _ := Core.interpret E
  apply propext
  unfold Core.stageAt instanceRel Core.satisfies
  refine Formula.realize_relabel.trans (iff_of_eq ?_)
  congr 1
  funext i
  cases i with
  | none => rfl
  | some j => cases j <;> rfl

private def whole (M : Type w) : ClassCode M := ⟨0, Core.eq none none, Fin.elim0⟩

private theorem allMem (E : M → M → Prop) (x : M) : x ∈ classSet E (whole M) := by
  change x = x
  rfl

private theorem ambient (E : M → M → Prop) {n} (p : TupleForm n)
    (s : Fin n → classSet E (whole M)) :
    truth E p (fun i => (s i).val) ↔ inside E (classSet E (whole M)) p s := by
  let W := classSet E (whole M)
  let _ := Core.interpret E
  let _ := Core.interpret (fun x y : W => E x.val y.val)
  let e : W ≃[L] M := {
    toFun := Subtype.val
    invFun := fun x => ⟨x,allMem E x⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_fun' := fun f => nomatch f
    map_rel' := fun _ _ => Iff.rfl }
  exact StrongHomClass.realize_formula e p (v := s)

private theorem rankExhaustion {R : M → M → Prop} {q : ClassRec.Rel 0} {v : Fin 0 → M}
    (h : hierarchy E R (instanceRel E q v)) :
    Core.continuousExhaustion E (classSet E (whole M)) (Formula.relabel reverseSlots q) v := by
  unfold Core.continuousExhaustion
  rw [stageRelation]
  obtain ⟨_,ord,st,prop,cover⟩ := h
  refine ⟨fun a ha => st a ((ordIff E a).mp ha),fun a s _ hs => (prop a s hs).1,
    fun a b s t _ _ ab hs ht => (prop a s hs).2.2.2.2.1 b t ht ab,?_,?_⟩
  · intro b t l ht x
    rw [(prop b t ht).2.2.2.1 (limitStage l) x]
    exact ⟨fun ⟨a,ab,s,hs,m⟩ => ⟨a,s,ab,hs,m⟩,fun ⟨a,s,ab,hs,m⟩ => ⟨a,ab,s,hs,m⟩⟩
  · intro x
    obtain ⟨a,s,hs,m⟩ := cover x
    exact ⟨fun _ => ⟨a,s,(ordIff E a).mpr (ord a s hs),hs,m⟩,fun _ => allMem E x⟩
end Reflection

theorem finiteReflection : Specs.JointFoundations.FND02.finiteReflection_type.{w} := by
  obtain ⟨r,q,hq⟩ := cumulativeHierarchy.{w}
  refine ⟨classReflection,r,q,?_⟩
  intro M _ E H v
  have h := hq E H v
  refine ⟨h,?_⟩
  intro Φ γ hγ A
  obtain ⟨a,s,hs,m⟩ := h.2.2.2.2 A
  have ne : (classSet E (whole M)).Nonempty := ⟨A,allMem E A⟩
  have tr : transitiveClass E (classSet E (whole M)) := fun x _ _ _ => allMem E x
  have f := classReflection E H (whole M) ne tr _ v (rankExhaustion h) Φ γ hγ A
  rw [stageRelation] at f
  obtain ⟨η,t,l,lt,gt,nt,sub,i,agree,sat⟩ :=
    f ⟨a,s,(ordIff E a).mpr (h.2.1 a s hs),hs,(h.2.2.2.1 a s hs).1 A m⟩
  refine ⟨η,t,l,lt,gt,nt,sub,?_,?_⟩
  · intro n p hp u
    exact (ambient E p (fun j => ⟨(u j).val,i _ (u j).property⟩)).trans (agree n p hp u)
  · intro o ho D P laws rep
    obtain ⟨e,he,k⟩ := sat o ho D P laws rep
    refine ⟨e,he,?_⟩
    intro n p hp u
    obtain ⟨z,hz,vals,hp'⟩ := k n p hp u
    exact ⟨z,hz,vals,(ambient E p (fun j => ⟨(u j).val,i _ (u j).property⟩)).trans hp'⟩

end JointFoundations.FND02
