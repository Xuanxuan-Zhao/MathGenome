import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.DivTree
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.D01_01
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Cardinal Set
universe u v
namespace JointFoundations.FND03
open private templateCount from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.D01_01
open private finiteRealizations instF realizeInst from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Fork

variable {L : Language.{u,v}} {T : L.Theory} {M : Type (max u v)}
  [L.Structure M] [Nonempty M] {κ : Cardinal.{max u v}} {m d : ℕ} {B : Set M}

private lemma smallerBase {A D : Set M} (h : A ⊆ D)
    {φ : L.Formula (Fin m ⊕ Fin d)} {b : Fin d → M}
    (hd : DividesOver L κ D φ b) : DividesOver L κ A φ b := by
  obtain ⟨I,o,i,hi,s,j,hj,e,indis,bad⟩ := hd
  refine ⟨I,o,i,hi,s,j,hj,e,?_,bad⟩
  intro n x y hx hy
  have he := indis n x y hx hy
  let g := L.lhomWithConstantsMap (Set.inclusion h)
  apply SetLike.ext
  intro σ
  obtain ⟨ψ,rfl⟩ := Formula.equivSentence.surjective σ
  rw [Theory.CompleteType.formula_mem_typeOf, Theory.CompleteType.formula_mem_typeOf,
    ← g.realize_onFormula ψ, ← g.realize_onFormula ψ,
    ← Theory.CompleteType.formula_mem_typeOf (T := namedTheory L D),
    ← Theory.CompleteType.formula_mem_typeOf (T := namedTheory L D), he]

private lemma noChain (hs : Stable T) (ha : IsAmbient T M κ)
    (φ : L.Formula (Fin m ⊕ Fin d)) (C : DivTree.Chain L M m)
    (same : ∀ n, (⟨C.d n,C.φ n⟩ : Σ r, L.Formula (Fin m ⊕ Fin r)) = ⟨d,φ⟩) :
    False := by
  obtain ⟨μ,hm,hc,hp⟩ := largeBranching (tau L)
  let J := μ.ord.ToType
  have hj : #J = μ := by simp [J]
  rw [← hj] at hm hc hp
  obtain ⟨N,S,ne,A,t,hA,_,_,_,many⟩ := dividingTree C J hc hp
  have : N ⊨ T := ((t.copy []).theory_model_iff T).mp ha.2.1
  apply (many d φ same).not_ge
  simpa using! stableLocalBound ha.1 hs (Theory.ModelType.of T N) A (#J)
    (by simpa using hm.le) (by simpa using hA) φ

/-- With one schema fixed, a finite base suffices for all its instances in p.
Otherwise repeatedly add the parameters of a dividing instance. -/
private lemma schemaBase (hs : Stable T) (ha : IsAmbient T M κ)
    (p : TypesOver L B m) (φ : L.Formula (Fin m ⊕ Fin d)) :
    ∃ A : Set M, A ⊆ B ∧ A.Finite ∧
      ∀ b : Fin d → B, instanceSentence φ b ∈ p →
        ¬ DividesOver L κ A φ (fun i => (b i).val) := by
  classical
  let S := {A : Set M // A ⊆ B ∧ A.Finite}
  by_contra h
  have step (A : S) : ∃ b : Fin d → B, instanceSentence φ b ∈ p ∧
      DividesOver L κ A.val φ (fun i => (b i).val) := by
    by_contra hh
    exact h ⟨A.val,A.property.1,A.property.2,fun b hb hd => hh ⟨b,hb,hd⟩⟩
  choose b hb using step
  let c (A : S) (i : Fin d) := (b A i).val
  let add (A : S) : S :=
    ⟨A.val ∪ range (c A), union_subset A.property.1 (range_subset_iff.mpr
      (fun i => (b A i).property)), A.property.2.union (finite_range _)⟩
  let F : ℕ → S := Nat.rec ⟨∅,empty_subset _,finite_empty⟩ (fun _ A => add A)
  have witness (n : ℕ) : ∃ k : ℕ, 0 < k ∧
      ∃ (I : Type (max u v)) (_ : LinearOrder I) (_ : Infinite I)
        (s : I → Fin d → M) (i : I), (∀ j, i ≤ j) ∧ s i = c (F n) ∧
        IsIndiscernibleOver L (F n).val s ∧
        ∀ j : Fin k → I, Function.Injective j →
          ¬ ∃ a : Fin m → M, ∀ r, φ.Realize (Sum.elim a (s (j r))) := by
    obtain ⟨I,o,inf,_,s,i,hi,e,indis,k,pos,bad⟩ := (hb (F n)).2
    exact ⟨k,pos,I,o,inf,s,i,hi,e,indis,bad⟩
  choose k hk using witness
  have con (D : Finset ℕ) : ∃ a : Fin m → M,
      ∀ n ∈ D, φ.Realize (Sum.elim a (c (F n))) := by
    let g (n : ℕ) := instF φ (b (F n))
    have fin := (finiteRealizations M g).mp (p.isMaximal.1.mono (union_subset p.subset
      (by rintro _ ⟨n,rfl⟩; exact (hb (F n)).1)))
    obtain ⟨a,hr⟩ := fin D
    exact ⟨a,fun n hn => (realizeInst _ _ _).mp (hr n hn)⟩
  let C : DivTree.Chain L M m := {
    F := fun n => (F n).val
    finite := fun n => (F n).property.2
    mono := monotone_nat_of_le_succ (fun _ => subset_union_left)
    d := fun _ => d
    φ := fun _ => φ
    b := fun n => c (F n)
    mem := fun _ i => Or.inr ⟨i,rfl⟩
    consistent := con
    k := k
    pos := fun n => (hk n).1
    witness := fun n => (hk n).2 }
  exact noChain hs ha φ C (fun _ => rfl)

theorem stableSimple (hs : Stable T) : SimpleTheory T := by
  intro M S ne κ ha B _ m p
  let Schema := Σ d : ℕ, L.Formula (Fin m ⊕ Fin d)
  choose A hA using fun s : Schema => schemaBase hs ha p s.2
  refine ⟨⋃ s, A s, iUnion_subset (fun s => (hA s).1), ?_, ?_⟩
  · have hi : ℵ₀ ≤ tau L := le_max_right _ _
    apply (mk_iUnion_le A).trans
    refine (mul_le_mul' (templateCount L m) ?_).trans (mul_eq_self hi).le
    apply ciSup_le'
    intro s
    let := (hA s).2.1.fintype
    exact mk_le_aleph0.trans hi
  · rintro ⟨d,φ,b,hb,hd⟩
    exact (hA ⟨d,φ⟩).2.2 b hb (smallerBase (subset_iUnion A ⟨d,φ⟩) hd)

end JointFoundations.FND03
