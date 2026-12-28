import Mathlib.ModelTheory.Satisfiability

open FirstOrder FirstOrder.Language
universe u v a b c d e f
namespace Specs.JointFoundations.FND03

/-- The ambient language may also contain unused symbols. For inclusions of
the common language only the covering direction of exact intersection is needed. -/
def robinson_type : Prop :=
  ∀ {L : Language.{u,v}} {A : Language.{a,b}} {B : Language.{c,d}}
    {K : Language.{e,f}} (i : L →ᴸ A) (j : L →ᴸ B) (p : A →ᴸ K) (q : B →ᴸ K),
    p.Injective → q.Injective →
    (∀ {n} (x : A.Functions n) (y : B.Functions n), p.onFunction x = q.onFunction y →
      ∃ z : L.Functions n, i.onFunction z = x ∧ j.onFunction z = y) →
    (∀ {n} (x : A.Relations n) (y : B.Relations n), p.onRelation x = q.onRelation y →
      ∃ z : L.Relations n, i.onRelation z = x ∧ j.onRelation z = y) →
    ∀ (U : L.Theory) (S : A.Theory) (T : B.Theory),
    U.IsComplete → i.onTheory U ⊆ S → j.onTheory U ⊆ T →
    S.IsSatisfiable → T.IsSatisfiable →
    (p.onTheory S ∪ q.onTheory T).IsSatisfiable

end Specs.JointFoundations.FND03
