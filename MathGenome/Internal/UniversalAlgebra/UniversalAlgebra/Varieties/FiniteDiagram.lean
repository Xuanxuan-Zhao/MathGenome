import Mathlib.Data.Set.Finite.Lattice
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Varieties.FiniteDiagram
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Identities.Renaming
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Varieties.OperationDiagram
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Varieties.QuasiIdentitySemantics

universe s u w x y z

namespace UniversalAlgebra

private theorem eval_renameOn_eq_iff {S : Signature.{s}} {X : Type x} {Y : Type y}
    {T : Type z} {M : Algebra S T} {p q : Term S X} {C : Set X}
    {hp : p.support ⊆ C} {hq : q.support ⊆ C} {f : C → Y} {v : X → T} {w : Y → T}
    (agree : ∀ c : C, w (f c) = v c.val) :
    (p.renameOn C hp f).eval M w = (q.renameOn C hq f).eval M w ↔
      p.eval M v = q.eval M v := by
  rw [p.eval_renameOn_of_agree M C hp f v w (fun _ _ => agree _),
      q.eval_renameOn_of_agree M C hq f v w (fun _ _ => agree _)]

/-- A finite part of the operation diagram of a model of the quasi-identities
valid in `K` has a realization in an original member of `K` distinguishing
any specified distinct pair. -/
theorem exists_finiteDiagram_witness {S : Signature.{s}}
    (K : SetAlgClass.{s, w} S) (A : NonemptyAlg.{s, u} S)
    (hA : ∀ q : QuasiIdentity S,
      (∀ B : SetAlg.{s, w} S, K B → B.algebra.SatisfiesQuasiIdentity q) →
      A.val.algebra.SatisfiesQuasiIdentity q)
    (a b : A.val.Carrier) (hab : a ≠ b)
    (d : Set (Term S A.val.Carrier × Term S A.val.Carrier)) (hd : d.Finite)
    (hsub : d ⊆ operationDiagram A) :
    ∃ B : SetAlg.{s, w} S, K B ∧ ∃ v : A.val.Carrier → B.Carrier,
      (∀ e ∈ d, e.1.eval B.algebra v = e.2.eval B.algebra v) ∧ v a ≠ v b := by
  classical
  by_contra noWitness
  let : Finite d := hd
  obtain ⟨m, ⟨index⟩⟩ := Finite.exists_equiv_fin d
  let names : Term S A.val.Carrier × Term S A.val.Carrier := (.var a, .var b)
  let C := names.1.identitySupport names.2 ∪ ⋃ e : d, e.val.1.identitySupport e.val.2
  let : Finite C := (names.1.identitySupport_finite names.2).union
    (Set.finite_iUnion fun e : d => e.val.1.identitySupport_finite e.val.2)
  obtain ⟨n, ⟨enumerate⟩⟩ := Finite.exists_equiv_fin C
  have namesSupport : names.1.identitySupport names.2 ⊆ C := Set.subset_union_left
  have premiseSupport (e : d) : e.val.1.identitySupport e.val.2 ⊆ C :=
    fun _ hx => Or.inr (Set.mem_iUnion_of_mem e hx)
  let rename (e : Term S A.val.Carrier × Term S A.val.Carrier)
      (he : e.1.identitySupport e.2 ⊆ C) : Term S (Fin n) × Term S (Fin n) :=
    (e.1.renameOn C (Set.subset_union_left.trans he) enumerate,
     e.2.renameOn C (Set.subset_union_right.trans he) enumerate)
  let q := QuasiIdentity.ofEquations n m
    (fun i => rename (index.symm i).val (premiseSupport (index.symm i)))
    (rename names namesSupport)
  have valid : ∀ B : SetAlg.{s, w} S, K B → B.algebra.SatisfiesQuasiIdentity q := by
    intro B hB w hw
    let : Nonempty B.Carrier := B.nonempty
    obtain ⟨v, hv⟩ := exists_assignment_extension (fun c : C => c.val) Subtype.val_injective
      (w ∘ enumerate)
    have agree (c : C) : w (enumerate c) = v c.val := (congrFun hv c).symm
    have satisfies : ∀ e ∈ d, e.1.eval B.algebra v = e.2.eval B.algebra v := by
      intro e he
      simpa only [q, QuasiIdentity.ofEquations, Equiv.symm_apply_apply, rename,
        eval_renameOn_eq_iff (M := B.algebra) agree] using hw (index ⟨e, he⟩)
    have coincide : v a = v b := by
      by_contra distinct
      exact noWitness ⟨B, hB, v, satisfies, distinct⟩
    change (rename names namesSupport).1.eval B.algebra w =
      (rename names namesSupport).2.eval B.algebra w
    exact (eval_renameOn_eq_iff (M := B.algebra) agree).2 coincide
  let wA (i : Fin n) : A.val.Carrier := (enumerate.symm i).val
  have agreeA (c : C) : wA (enumerate c) = id c.val := by simp [wA]
  have satisfiesA (e : d) : e.val.1.eval A.val.algebra id = e.val.2.eval A.val.algebra id := by
    obtain ⟨σ, c, hc⟩ := hsub e.property
    rw [hc]
    rfl
  have conclusion := hA q valid wA (fun i => by
    simpa only [q, QuasiIdentity.ofEquations, rename,
      eval_renameOn_eq_iff (M := A.val.algebra) agreeA] using satisfiesA (index.symm i))
  apply hab
  simpa only [q, QuasiIdentity.ofEquations, rename,
    eval_renameOn_eq_iff (M := A.val.algebra) agreeA, names, Term.eval_var, id_eq] using conclusion

end UniversalAlgebra
