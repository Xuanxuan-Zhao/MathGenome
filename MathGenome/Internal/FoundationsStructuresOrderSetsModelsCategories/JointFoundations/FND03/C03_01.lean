import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.RealizeTypes
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.TypeSpace

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure TopologicalSpace
universe u v w z

namespace JointFoundations.FND03

theorem realizePartialTypeOver :
  ∀ (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M]
    (A : Set M) {n : ℕ} (s : Set (TupleFormula L[[A]] n)),
    IsPartialTypeOver L A s →
    ∃ (N : Type (max u v w)) (_ : L.Structure N) (_ : Nonempty N)
      (e : M ↪ₑ[L] N) (a : Fin n → N),
      letI := constantsOn.structure (fun b : A => e b.val)
      ∀ φ ∈ s, φ.Realize a := by
  intro L M _ _ A n s hs
  obtain ⟨N, inst, hN, e, a, ha⟩ :=
    realizeFamily L (fun _ : Unit => A) (fun _ => Fin n) (fun _ => s) (fun _ => hs)
  exact ⟨N, inst, hN, e, a (), ha ()⟩

theorem uniqueExtensionTupleType :
  ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M]
    {N : Type z} [L.Structure N] [Nonempty N] (e : M ↪ₑ[L] N)
    (A : Set M) {n : ℕ} (a : Fin n → N),
    ∃! p : TypesOver L A n,
      letI := constantsOn.structure (fun b : A => e b.val)
      ∀ φ : TupleFormula L[[A]] n, p ∈ typeBasic (namedTheory L A) φ ↔ φ.Realize a := by
  intro L M _ _ N _ _ e A n a
  obtain ⟨p, hp⟩ := extensionTupleType e A a
  refine ⟨p, hp, ?_⟩
  intro q hq
  apply SetLike.ext
  intro σ
  obtain ⟨φ, rfl⟩ := Formula.equivSentence.surjective σ
  exact (hq φ).trans (hp φ).symm

theorem stoneSpaceOverParameters :
  ∀ (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M] (A : Set M) (n : ℕ),
    IsTopologicalBasis (Set.range (typeBasic (namedTheory L A) (n := n))) ∧
    (∀ φ : TupleFormula L[[A]] n, IsClopen (typeBasic (namedTheory L A) φ)) ∧
    CompactSpace (TypesOver L A n) ∧ T2Space (TypesOver L A n) := typesOver_topology

theorem stoneSpaceOverTheory :
  ∀ {L : Language.{u,v}} (T : L.Theory) (n : ℕ),
    IsTopologicalBasis (Set.range (typeBasic T (n := n))) ∧
    (∀ φ : TupleFormula L n, IsClopen (typeBasic T φ)) ∧
    CompactSpace (TypeSpace T n) ∧ T2Space (TypeSpace T n) := by
  intro L T n
  exact ⟨typeBasic_basis T n, typeBasic_clopen T, typeSpace_compactHausdorff T n⟩

end JointFoundations.FND03
