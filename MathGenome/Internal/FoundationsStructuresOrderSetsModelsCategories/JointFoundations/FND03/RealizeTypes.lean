import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Types
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.RealizeTypes

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Filter
universe u v w z t r
namespace JointFoundations.FND03

private theorem finiteWitness (L : Language.{u,v}) (M : Type w) [L.Structure M] [Nonempty M]
    {α : Type t} (s : Set (L.Formula α)) (hs : IsPartialType (L.completeTheory M) s)
    (d : Finset s) : ∃ a : α → M, ∀ φ ∈ d, φ.val.Realize a := by
  classical
  obtain ⟨P⟩ := hs
  let := (L.lhomWithConstants α).reduct P
  have : P ⊨ L.completeTheory M := by
    apply ((L.lhomWithConstants α).onTheory_model _).mp
    apply (Theory.model_iff _).mpr
    intro σ h
    exact P.is_model.realize_of_mem σ (.inl h)
  let ψ := Formula.iInf (fun b : d => b.val.val)
  have ht : ψ.Realize (fun x => (L.con x : P)) := by
    apply Formula.realize_iInf.mpr
    intro b
    apply (Formula.realize_equivSentence P _).mp
    exact P.is_model.realize_of_mem _ (.inr ⟨_, b.val.property, rfl⟩)
  have hc : M ⊨ ψ.exClosure :=
    (realize_iff_of_model_completeTheory M P _).mp
      (Formula.realize_exClosure_of_realize_equivSentence
        ((Formula.realize_equivSentence P ψ).mpr ht))
  obtain ⟨a, ha⟩ := Formula.exists_realize_equivSentence_iff_realize_exClosure.mpr hc
  let := constantsOn.structure a
  exact ⟨a, fun φ h => Formula.realize_iInf.mp
    ((Formula.realize_equivSentence M ψ).mp ha) ⟨φ,h⟩⟩

theorem realizeFamily (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M]
    {ι : Type r} (A : ι → Set M) (α : ι → Type t)
    (s : ∀ i, Set (L[[A i]].Formula (α i))) (hs : ∀ i, IsPartialTypeOver L (A i) (s i)) :
    ∃ (N : Type (max u v w t r)) (_ : L.Structure N) (_ : Nonempty N)
      (e : M ↪ₑ[L] N) (a : ∀ i, α i → N), ∀ i,
        letI := constantsOn.structure (fun b : A i => e b.val)
        ∀ φ ∈ s i, φ.Realize (a i) := by
  classical
  choose x hx using fun i => finiteWitness L[[A i]] M (s i) (hs i)
  let D := ∀ i, Finset (s i)
  let U := Ultrafilter.of (atTop : Filter D)
  let N := Filter.Product (U : Filter D) (fun _ => M)
  let diag : M → N := fun m => ((fun _ : D => m) : N)
  let e : M ↪ₑ[L] N := {
    toFun := diag
    map_formula' := by
      intro n φ a
      exact (Ultraproduct.realize_formula_cast (u := U) (M := fun _ => M)
        φ (fun i _ => a i)).trans eventually_const }
  let a : ∀ i, α i → N := fun i b => ((fun d : D => x i (d i) b) : N)
  refine ⟨N, inferInstance, inferInstance, e, a, ?_⟩
  intro i
  let := constantsOn.structure (fun b : A i => e b.val)
  intro φ hφ
  apply BoundedFormula.realize_constantsVarsEquiv.mp
  let y : (A i ⊕ α i) → D → M :=
    Sum.elim (fun b _ => b.val) (fun b d => x i (d i) b)
  have hy : Sum.elim (fun b : A i => (L.con b : N)) (a i) =
      (fun b => (y b : N)) := by funext b; cases b <;> rfl
  rw [hy]
  apply (Ultraproduct.realize_formula_cast (u := U) (M := fun _ => M)
    (BoundedFormula.constantsVarsEquiv φ) y).mpr
  apply Eventually.filter_mono (Ultrafilter.of_le _)
  let b : s i := ⟨φ,hφ⟩
  let d₀ : D := Function.update (fun _ => ∅) i {b}
  filter_upwards [eventually_ge_atTop d₀] with d hd
  have hb : b ∈ d i := hd i (by simp [d₀])
  have he : (fun j => y j d) =
      Sum.elim (fun c : A i => (L.con c : M)) (x i (d i)) := by
    funext j; cases j <;> rfl
  rw [he]
  exact BoundedFormula.realize_constantsVarsEquiv.mpr (hx i (d i) b hb)

private theorem namedModel {L : Language.{u,v}} {M : Type w} [L.Structure M]
    {N : Type z} [L.Structure N] (e : M ↪ₑ[L] N) (A : Set M) :
    letI := constantsOn.structure (fun b : A => e b.val)
    N ⊨ namedTheory L A := by
  let := constantsOn.structure (fun b : A => e b.val)
  apply (Theory.model_iff _).mpr
  intro σ hσ
  apply (Formula.realize_equivSentence_symm_con N σ).mp
  exact (e.map_formula _ (fun b : A => b.val)).mpr
    ((Formula.realize_equivSentence_symm_con M σ).mpr hσ)

theorem extensionTupleType {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M]
    {N : Type z} [L.Structure N] [Nonempty N] (e : M ↪ₑ[L] N)
    (A : Set M) {α : Type t} (a : α → N) :
    ∃ p : (namedTheory L A).CompleteType α,
      letI := constantsOn.structure (fun b : A => e b.val)
      ∀ φ : L[[A]].Formula α, Formula.equivSentence φ ∈ p ↔ φ.Realize a := by
  let := constantsOn.structure (fun b : A => e b.val)
  have : N ⊨ namedTheory L A := namedModel e A
  exact ⟨(namedTheory L A).typeOf a, fun _ => Theory.CompleteType.formula_mem_typeOf⟩

theorem extendPartialType (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M]
    {A B : Set M} (h : A ⊆ B) {α : Type t} (s : Set (L[[A]].Formula α))
    (hs : IsPartialTypeOver L A s) :
    ∃ q : (namedTheory L B).CompleteType α,
      ∀ φ ∈ s, Formula.equivSentence φ ∈ restrictType h q := by
  obtain ⟨N, S, ne, e, a, ha⟩ := realizeFamily L (fun _ : Unit => A)
    (fun _ => α) (fun _ => s) (fun _ => hs)
  let := constantsOn.structure (fun b : A => e b.val)
  let := constantsOn.structure (fun b : B => e b.val)
  have : N ⊨ namedTheory L B := namedModel e B
  refine ⟨(namedTheory L B).typeOf (a ()), ?_⟩
  intro φ hφ
  let := constantsOn.structure (a ())
  have : (LHom.constantsOnMap (Set.inclusion h)).IsExpansionOn N :=
    constantsOnMap_isExpansionOn (fβ := fun b : B => e b.val) rfl
  have : (L.lhomWithConstantsMap (Set.inclusion h)).IsExpansionOn N :=
    LHom.sumMap_isExpansionOn _ _ _
  let g := (L.lhomWithConstantsMap (Set.inclusion h)).addConstants α
  change N ⊨ g.onSentence (Formula.equivSentence φ)
  exact (g.realize_onSentence N _).mpr ((Formula.realize_equivSentence N φ).mpr (ha () φ hφ))

theorem restrictType_surjective (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M]
    {A B : Set M} (h : A ⊆ B) (α : Type t) :
    Function.Surjective (restrictType (L := L) (α := α) h) := by
  intro p
  let s := Formula.equivSentence ⁻¹' p.toTheory
  have hs : IsPartialTypeOver L A s := by
    apply p.isMaximal.1.mono
    refine Set.union_subset p.subset ?_
    exact Set.image_preimage_subset _ _
  obtain ⟨q, hq⟩ := extendPartialType L h s hs
  have sub (σ) (hσ : σ ∈ p) : σ ∈ restrictType h q := by
    obtain ⟨φ,rfl⟩ := Formula.equivSentence.surjective σ
    exact hq φ hσ
  refine ⟨q, SetLike.ext fun σ => ⟨?_, sub σ⟩⟩
  intro ht
  exact (p.mem_or_not_mem σ).resolve_right fun hn =>
    ((restrictType h q).not_mem_iff σ).mp (sub _ hn) ht

end JointFoundations.FND03
