import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.EvaluationNaturality
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Products
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Subuniverses
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Varieties.QuasiIdentitySemantics
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Varieties.Ultraproduct
import Mathlib.Order.Filter.Finite

universe s u v w x

namespace UniversalAlgebra

open Filter

private theorem satisfiesQuasiIdentity_of_injective {S : Signature.{s}}
    {A : Type u} {B : Type v} {M : Algebra S A} {N : Algebra S B}
    (f : Hom M N) (hf : Function.Injective f) {q : QuasiIdentity S}
    (h : N.SatisfiesQuasiIdentity q) : M.SatisfiesQuasiIdentity q := by
  intro a ha
  apply hf
  rw [f.map_eval, f.map_eval]
  apply h (f ∘ a)
  intro j
  simpa only [f.map_eval] using congrArg (fun b => f b) (ha j)

/-- Isomorphic algebras satisfy the same quasi-identities. -/
theorem AlgIso.satisfiesQuasiIdentity_iff {S : Signature.{s}}
    {A : Type u} {B : Type v} {M : Algebra S A} {N : Algebra S B}
    (e : AlgIso M N) (q : QuasiIdentity S) :
    M.SatisfiesQuasiIdentity q ↔ N.SatisfiesQuasiIdentity q :=
  ⟨satisfiesQuasiIdentity_of_injective e.symm.toHom e.toEquiv.symm.injective,
    satisfiesQuasiIdentity_of_injective e.toHom e.toEquiv.injective⟩

/-- Satisfaction passes to each nonempty subalgebra along its inclusion. -/
theorem Subalgebra.satisfiesQuasiIdentity {S : Signature.{s}}
    {A : Type u} {M : Algebra S A} (B : Subalgebra M) {q : QuasiIdentity S}
    (h : M.SatisfiesQuasiIdentity q) : B.toNonemptyAlg.val.algebra.SatisfiesQuasiIdentity q :=
  satisfiesQuasiIdentity_of_injective (IsSubuniverse.inclusion B.val.property)
    Subtype.val_injective h

private theorem eval_pi_apply {S : Signature.{s}} {I : Type w} {A : I → Type u} {X : Type x}
    (M : ∀ i, Algebra S (A i)) (a : X → ∀ i, A i) (t : Term S X) (i : I) :
    t.eval (Algebra.pi M) a i = t.eval (M i) (fun z => a z i) :=
  (Hom.piProj M i).map_eval a t

/-- Each coordinate of a product satisfies the conclusion when the premises hold there. -/
theorem NonemptyAlg.satisfiesQuasiIdentity_pi {S : Signature.{s}} {I : Type w}
    (M : I → NonemptyAlg.{s, u} S) {q : QuasiIdentity S}
    (h : ∀ i, (M i).val.algebra.SatisfiesQuasiIdentity q) :
    (NonemptyAlg.pi M).val.algebra.SatisfiesQuasiIdentity q := by
  let N (i : I) := (M i).val.algebra
  change (Algebra.pi N).SatisfiesQuasiIdentity q
  intro a ha
  apply funext
  intro i
  have hi := h i (fun z => a z i) (fun j => by
    simpa only [eval_pi_apply] using congrFun (ha j) i)
  simpa only [eval_pi_apply] using hi

/-- The one-element empty product satisfies every quasi-identity. -/
theorem NonemptyAlg.satisfiesQuasiIdentity_pi_empty {S : Signature.{s}} {I : Type w}
    [IsEmpty I] (M : I → NonemptyAlg.{s, u} S) (q : QuasiIdentity S) :
    (NonemptyAlg.pi M).val.algebra.SatisfiesQuasiIdentity q :=
  NonemptyAlg.satisfiesQuasiIdentity_pi M (fun i => isEmptyElim i)

/-- An equation at a valuation represented by tuples holds exactly on an ultrafilter-large set. -/
theorem Algebra.ultraproduct_eval_eq_iff {S : Signature.{s}} {I : Type w}
    {A : I → Type u} {X : Type x} (M : ∀ i, Algebra S (A i)) (U : Ultrafilter I)
    (a : X → ∀ i, A i) (p q : Term S X) :
    p.eval (Algebra.ultraproduct M U) (Algebra.ultraproductProjection M U ∘ a) =
        q.eval (Algebra.ultraproduct M U) (Algebra.ultraproductProjection M U ∘ a) ↔
      {i | p.eval (M i) (fun z => a z i) = q.eval (M i) (fun z => a z i)} ∈ U := by
  rw [← (Algebra.ultraproductProjection M U).map_eval a p,
    ← (Algebra.ultraproductProjection M U).map_eval a q, Algebra.ultraproductProjection_eq_iff]
  simp only [eval_pi_apply]

/-- The finite premise equations hold simultaneously on a set in the ultrafilter. -/
theorem NonemptyAlg.satisfiesQuasiIdentity_ultraproduct {S : Signature.{s}} {I : Type w}
    (M : I → NonemptyAlg.{s, u} S) (U : Ultrafilter I) {q : QuasiIdentity S}
    (h : ∀ i, (M i).val.algebra.SatisfiesQuasiIdentity q) :
    (NonemptyAlg.ultraproduct M U).val.algebra.SatisfiesQuasiIdentity q := by
  let N (i : I) := (M i).val.algebra
  change (Algebra.ultraproduct N U).SatisfiesQuasiIdentity q
  intro a
  obtain ⟨representative, hrepresentative⟩ :=
    (Algebra.ultraproductProjection_surjective N U).hasRightInverse
  let b := representative ∘ a
  have ha : Algebra.ultraproductProjection N U ∘ b = a :=
    funext fun z => hrepresentative (a z)
  rw [← ha]
  intro hp
  have hAll : ∀ᶠ i in (U : Filter I), ∀ j : Fin q.premiseCount,
      (q.premises j).1.eval (N i) (fun z => b z i) =
        (q.premises j).2.eval (N i) (fun z => b z i) :=
    eventually_all.mpr fun j => (Algebra.ultraproduct_eval_eq_iff N U b _ _).mp (hp j)
  exact (Algebra.ultraproduct_eval_eq_iff N U b _ _).mpr <|
    hAll.mono fun i hi => h i (fun z => b z i) hi

end UniversalAlgebra
