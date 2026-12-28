import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Sound
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Hilbert
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.C01_01
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.C01_02

open FirstOrder FirstOrder.Language
universe u v w

namespace JointFoundations.FND03
variable {L : Language.{u,v}} {T : L.Theory} {p : NamedFormula L}

theorem HilbertTree.finiteSymbols (d : HilbertTree T p) : d.usedSymbols.Finite := by
  induction d with
  | premise => exact (Finset.finite_toSet _).union (Finset.finite_toSet _)
  | taut a f h =>
    exact (Finset.finite_toSet _).union (Set.finite_iUnion fun i =>
      (formulaSymbols (f i)).finite_toSet)
  | inst | dist =>
    exact (Finset.finite_toSet _).union ((Finset.finite_toSet _).union (Finset.finite_toSet _))
  | refl => exact (Finset.finite_toSet _).union (Finset.finite_toSet _)
  | replace =>
    exact (Finset.finite_toSet _).union (((Finset.finite_toSet _).union
      (Finset.finite_toSet _)).union (Finset.finite_toSet _))
  | mp _ _ ih ik => exact (Finset.finite_toSet _).union (ih.union ik)
  | gen _ _ ih => exact (Finset.finite_toSet _).union ih

theorem treeSupport (d : HilbertTree T p) :
    d.usedSymbols.Finite ∧ (d.premises : L.Theory) ⊆ T ∧
      ∀ U : L.Theory, (d.premises : L.Theory) ⊆ U → Derives U p := by
  classical
  refine ⟨d.finiteSymbols, ?_⟩
  induction d with
  | premise s h =>
    simp only [HilbertTree.premises, Finset.coe_singleton, Set.singleton_subset_iff]
    exact ⟨h, fun _ hs => ⟨.premise s hs⟩⟩
  | mp e f ih ik =>
    rw [HilbertTree.premises, Finset.coe_union]
    exact ⟨Set.union_subset ih.1 ik.1, fun U h =>
      (ih.2 U (Set.Subset.trans Set.subset_union_left h)).mp
        (ik.2 U (Set.Subset.trans Set.subset_union_right h))⟩
  | gen x e ih => exact ⟨ih.1, fun U h => (ih.2 U h).gen x⟩
  | taut a f h => exact ⟨by simp [HilbertTree.premises], fun _ _ => ⟨.taut a f h⟩⟩
  | inst x a t => exact ⟨by simp [HilbertTree.premises], fun _ _ => ⟨.inst x a t⟩⟩
  | dist x a b h => exact ⟨by simp [HilbertTree.premises], fun _ _ => ⟨.dist x a b h⟩⟩
  | refl t => exact ⟨by simp [HilbertTree.premises], fun _ _ => ⟨.refl t⟩⟩
  | replace x a s t => exact ⟨by simp [HilbertTree.premises], fun _ _ => ⟨.replace x a s t⟩⟩

section
variable {M : Type w} [L.Structure M]

theorem realizeAsNamed (a : L.Sentence) (s : ℕ → M) :
    (asNamed a).Realize s ↔ M ⊨ a := by
  unfold asNamed Sentence.Realize
  rw [Formula.realize_relabel, Subsingleton.elim (s ∘ Empty.elim) (default : Empty → M)]

theorem PropPattern.realizeInstantiate {n : ℕ} (a : PropPattern n)
    (f : Fin n → NamedFormula L) (s : ℕ → M) :
    (a.instantiate f).Realize s ↔ a.eval (fun i => (f i).Realize s) := by
  induction a with
  | atom | falsum => rfl
  | imp a b ih ik => exact imp_congr ih ik

theorem realizeSubstName (x : ℕ) (t : NamedTerm L) (a : NamedFormula L) (s : ℕ → M) :
    (substName x t a).Realize s ↔ a.Realize (Function.update s x (t.realize s)) := by
  have e : (fun y => (Function.update Term.var x t y).realize s) =
      Function.update s x (t.realize s) := by
    funext y
    by_cases h : y = x <;> simp [h]
  unfold substName Formula.Realize
  rw [BoundedFormula.realize_subst, e]

end

theorem derivesSound (h : Derives T p) (M : Type w) [L.Structure M] [Nonempty M]
    [M ⊨ T] (s : ℕ → M) : p.Realize s := by
  obtain ⟨d⟩ := h
  induction d generalizing s with
  | premise a ha => exact (realizeAsNamed a s).mpr (T.realize_sentence_of_mem ha)
  | taut a f ha => exact (a.realizeInstantiate f s).mpr (ha _)
  | inst x a t =>
    intro hall
    exact (realizeSubstName x t a s).mpr ((allName s x a).mp hall _)
  | dist x a b hx =>
    intro hall ha
    apply (allName s x b).mpr
    intro m
    have e := formulaLocal a s (Function.update s x m) default
      (fun y hy => (Function.update_of_ne (show y ≠ x from
        fun he => hx (he ▸ hy)) m s).symm)
    exact (allName s x (a.imp b)).mp hall m (e.mp ha)
  | refl t => exact Formula.realize_equal.mpr rfl
  | replace x a t r =>
    intro he ht
    apply (realizeSubstName x r a s).mpr
    rw [← Formula.realize_equal.mp he]
    exact (realizeSubstName x t a s).mp ht
  | mp _ _ ih ik => exact ih s (ik s)
  | gen x e ih => exact (allName s x _).mpr fun m => ih (Function.update s x m)

theorem provesSound {p : L.Sentence} (h : Proves T p) (M : Type w) [L.Structure M]
    [Nonempty M] [M ⊨ T] : M ⊨ p := by
  obtain ⟨m⟩ := ‹Nonempty M›
  exact (realizeAsNamed p (fun _ => m)).mp (derivesSound h M _)

end JointFoundations.FND03
