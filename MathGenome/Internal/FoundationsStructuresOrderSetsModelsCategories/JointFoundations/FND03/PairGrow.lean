import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.PairGrow
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.PrimeOver
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Pair
import Mathlib.ModelTheory.Ultraproducts
import Mathlib.Order.Filter.Cocardinal
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Cardinal Set Filter
universe u v w z
namespace JointFoundations.FND03
open private isoHull tupleSingle from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.PrimeOver
variable {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M]

private lemma large [Uncountable M] (ht : IsTotallyTranscendental L M) :
    ∃ D : Set M, ¬ D.Countable ∧ ∀ E : Set M, (univ : Set M).Definable₁ L E →
      (D ∩ E).Countable ∨ (D \ E).Countable := by
  classical
  by_contra! bad
  let C := {D : Set M // (univ : Set M).Definable₁ L D ∧ ¬ D.Countable}
  let root : C := ⟨univ, definable_univ, not_countable_univ⟩
  have split (c : C) : ∃ f : Bool → C, (∀ i, (f i).val ⊆ c.val) ∧
      Disjoint (f false).val (f true).val := by
    obtain ⟨E,hE,h₁,h₂⟩ := bad c.val c.property.2
    have hc := c.property.1
    unfold Definable₁ at hc hE
    refine ⟨fun b => cond b ⟨c.val \ E,hc.sdiff hE,h₂⟩ ⟨c.val ∩ E,hc.inter hE,h₁⟩,?_,?_⟩
    · intro b; cases b <;> exact fun _ h => h.1
    · exact disjoint_left.mpr fun _ h k => k.2 h.2
  choose f hf using split
  let node (s : List Bool) := s.foldl f root
  apply ht 1 (fun s => {x | x 0 ∈ (node s).val})
  intro s
  obtain ⟨a,ha⟩ := Set.nonempty_iff_ne_empty.mpr
    (show (node s).val ≠ ∅ from fun h => (node s).property.2 (h.symm ▸ countable_empty))
  refine ⟨⟨fun _ => a,ha⟩,(node s).property.1,?_,?_,?_⟩
  all_goals simp only [node,List.foldl_append,List.foldl_cons,List.foldl_nil]
  · exact fun _ h => (hf (node s)).1 false h
  · exact fun _ h => (hf (node s)).1 true h
  · exact disjoint_left.mpr fun _ h k => disjoint_left.mp (hf (node s)).2 h k

open scoped Filter
private lemma selectFilter [Uncountable M] (ht : IsTotallyTranscendental L M) :
    ∃ U : Ultrafilter M, (U : Filter M) ≤ cocountable ∧
      ∃ D ∈ U, ∀ F : Set M, (univ : Set M).Definable₁ L F → F ∉ U → (D ∩ F).Countable := by
  obtain ⟨D,hD,hs⟩ := large ht
  have hn : (cocountable ⊓ 𝓟 D).NeBot := frequently_mem_iff_neBot.mp (by
    intro h
    exact hD (by simpa using mem_cocountable.mp (show Dᶜ ∈ cocountable from h)))
  let U := Ultrafilter.of (cocountable ⊓ 𝓟 D)
  have hu : (U : Filter M) ≤ cocountable := (Ultrafilter.of_le _).trans inf_le_left
  have hd : D ∈ U := le_principal_iff.mp ((Ultrafilter.of_le _).trans inf_le_right)
  have aux (F : Set M) (hf : (univ : Set M).Definable₁ L F) (h : F ∉ U) :
      (D ∩ F).Countable := by
    refine (hs F hf).resolve_right fun hc => h ?_
    have hh : (D \ F)ᶜ ∈ (U : Filter M) := hu (mem_cocountable.mpr (by simpa))
    exact mem_of_superset (inter_mem hd hh) fun x hx => by
      by_contra h'
      exact hx.2 ⟨hx.1,h'⟩
  exact ⟨U,hu,D,hd,aux⟩

namespace Grow
variable (U : Ultrafilter M)
abbrev Pow := Filter.Product (U : Filter M) (fun _ => M)

def diag (L : Language.{u,v}) [L.Structure M] : M ↪ₑ[L] Pow U where
  toFun m := ((fun _ : M => m) : Pow U)
  map_formula' := by
    intro n φ a
    exact (Ultraproduct.realize_formula_cast (u := U) (M := fun _ => M)
      φ (fun i _ => a i)).trans eventually_const

def pt : Pow U := ((fun x : M => x) : Pow U)

variable {U} {D : Set M}
omit [Nonempty M] in
private lemma simultaneous (hu : (U : Filter M) ≤ cocountable) (hd : D ∈ U)
    (hs : ∀ F : Set M, (univ : Set M).Definable₁ L F → F ∉ U → (D ∩ F).Countable)
    {ι : Type z} [Countable ι] (E : ι → Set M)
    (he : ∀ i, (univ : Set M).Definable₁ L (E i)) (hn : ∀ i, E i ∉ U) :
    ∀ᶠ x in U, ∀ i, x ∉ E i := by
  have hc := countable_iUnion (fun i => hs _ (he i) (hn i))
  have hk : (⋃ i, D ∩ E i)ᶜ ∈ (U : Filter M) := hu (mem_cocountable.mpr (by simpa only [compl_compl] using hc))
  exact mem_of_superset (inter_mem hd hk) fun x h i hi => h.2 (mem_iUnion.mpr ⟨i,h.1,hi⟩)

omit [Nonempty M] in
private lemma unary {α : Type z} (φ : L.Formula α) (t : α → M → M)
    (h : ∀ i, t i = id ∨ ∃ b, t i = fun _ => b) :
    (univ : Set M).Definable₁ L {x | φ.Realize (fun i => t i x)} := by
  have hx (i : α) : ∃ k : (univ : Set M) ⊕ Fin 1, ∀ x : Fin 1 → M,
      Sum.elim Subtype.val x k = t i (x 0) := by
    rcases h i with hi|⟨b,hi⟩
    · exact ⟨.inr 0,fun x => by rw [hi]; rfl⟩
    · exact ⟨.inl ⟨b,trivial⟩,fun x => by rw [hi]; rfl⟩
  choose k hk using hx
  apply definable_iff_exists_formula_sum.mpr
  refine ⟨φ.relabel k,Set.ext fun x => ?_⟩
  simp only [mem_ofPred_eq,Formula.realize_relabel,Function.comp_def,hk]

private lemma namedLos (U : Ultrafilter M) (φ : L[[(univ : Set M)]].Formula (Fin 1)) :
    letI := constantsOn.structure (fun b : (univ : Set M) => diag U L b.val)
    φ.Realize (fun _ => pt U) ↔ ∀ᶠ x in (U : Filter M), φ.Realize (fun _ => x) := by
  let := constantsOn.structure (fun b : (univ : Set M) => diag U L b.val)
  let y : (univ : Set M) ⊕ Fin 1 → M → M := Sum.elim (fun b _ => b.val) (fun _ => id)
  have he : Sum.elim (fun b : (univ : Set M) => (L.con b : Pow U)) (fun _ : Fin 1 => pt U) =
      (fun i => (y i : Pow U)) := by funext i; cases i <;> rfl
  refine (BoundedFormula.realize_constantsVarsEquiv (φ := φ)).symm.trans ?_
  rw [he]
  refine (Ultraproduct.realize_formula_cast (u := U) (M := fun _ => M)
    (BoundedFormula.constantsVarsEquiv φ) y).trans ?_
  apply eventually_congr
  filter_upwards with x
  have hx : (fun i => y i x) =
      Sum.elim (fun b : (univ : Set M) => (L.con b : M)) (fun _ : Fin 1 => x) := by
    funext i; cases i <;> rfl
  rw [hx]
  exact BoundedFormula.realize_constantsVarsEquiv

private lemma genericType (hu : (U : Filter M) ≤ cocountable) (hd : D ∈ U)
    (hs : ∀ F : Set M, (univ : Set M).Definable₁ L F → F ∉ U → (D ∩ F).Countable) :
    ∃ q : TypesOver L (univ : Set M) 1,
      (∀ x : Fin 1 → M, tupleTypeOver L univ x ≠ q) ∧
      (∀ Δ : Set (L[[(univ : Set M)]].Formula (Fin 1)), Δ.Countable →
        (∀ φ ∈ Δ, Formula.equivSentence φ ∈ q) →
        ∃ x : Fin 1 → M, ∀ φ ∈ Δ, φ.Realize x) ∧
      (letI := constantsOn.structure (fun b : (univ : Set M) => diag U L b.val)
       ∀ φ : L[[(univ : Set M)]].Formula (Fin 1),
         Formula.equivSentence φ ∈ q ↔ φ.Realize (fun _ => pt U)) := by
  let := Classical.inhabited_of_nonempty (α := M)
  let := constantsOn.structure (fun b : (univ : Set M) => diag U L b.val)
  have : Pow U ⊨ namedTheory L (univ : Set M) := by
    apply (Theory.model_iff _).mpr
    intro σ hσ
    apply (Formula.realize_equivSentence_symm_con (Pow U) σ).mp
    exact ((diag U L).map_formula _ (fun b : (univ : Set M) => b.val)).mpr
      ((Formula.realize_equivSentence_symm_con M σ).mpr hσ)
  let q := (namedTheory L (univ : Set M)).typeOf (fun _ : Fin 1 => pt U)
  have hq (φ : L[[(univ : Set M)]].Formula (Fin 1)) :
      Formula.equivSentence φ ∈ q ↔ ∀ᶠ x in (U : Filter M), φ.Realize (fun _ => x) :=
    Theory.CompleteType.formula_mem_typeOf.trans (namedLos U φ)
  refine ⟨q,?_,?_,fun _ => Theory.CompleteType.formula_mem_typeOf⟩
  · intro x hx
    obtain ⟨φ,hφ⟩ := Set.Definable.singleton_of_mem L (mem_univ (x 0))
    have hm : Formula.equivSentence φ ∈ q := by
      rw [← hx]
      exact Theory.CompleteType.formula_mem_typeOf.mpr ((Set.ext_iff.mp hφ x).mp rfl)
    have hn : ∀ᶠ y in (U : Filter M), y ≠ x 0 := hu (eventually_cocardinal_ne (x 0))
    obtain ⟨y,hy,he⟩ := (hn.and ((hq φ).mp hm)).exists
    exact hy ((Set.ext_iff.mp hφ (fun _ => y)).mpr he)
  · intro Δ hc hΔ
    let := hc.to_subtype
    let E (i : Δ) := {x : M | ¬ i.val.Realize (fun _ => x)}
    have he (i : Δ) : (univ : Set M).Definable₁ L (E i) := by
      refine ⟨i.val.not,Set.ext fun x => ?_⟩
      have ex : (fun _ : Fin 1 => x 0) = x := funext fun j => congrArg x (Subsingleton.elim _ _)
      simp only [E,mem_ofPred_eq,ex,Formula.realize_not]
    have hn (i : Δ) : E i ∉ U :=
      Ultrafilter.compl_mem_iff_notMem.mp (by
        simpa only [E,Set.compl_ofPred,not_not] using
          (show {x : M | i.val.Realize (fun _ => x)} ∈ U from (hq _).mp (hΔ _ i.property)))
    obtain ⟨x,hx⟩ := (simultaneous hu hd hs E he hn).exists
    exact ⟨fun _ => x,fun φ h => not_not.mp (hx ⟨φ,h⟩)⟩

private lemma sumLos {α : Type*} {β : Type z} (φ : L.Formula (α ⊕ β)) (r : α → M → M)
    (s : β → M → M) :
    φ.Realize (Sum.elim (fun i => (r i : Pow U)) (fun j => (s j : Pow U))) ↔
      ∀ᶠ x in (U : Filter M), φ.Realize (Sum.elim (fun i => r i x) (fun j => s j x)) := by
  have e : Sum.elim (fun i => (r i : Pow U)) (fun j => (s j : Pow U)) =
      fun k => ((Sum.elim r s k : M → M) : Pow U) := by funext i; cases i <;> rfl
  rw [e,Ultraproduct.realize_formula_cast]
  apply eventually_congr
  filter_upwards with x
  have h : (fun k => Sum.elim r s k x) = Sum.elim (fun i => r i x) (fun j => s j x) := by
    funext i; cases i <;> rfl
  rw [h]

/-- If an isolated tuple belongs to a countable old fiber, an old solution
satisfies its isolating formula. Otherwise the countably many failures
hold together on a large set of indices, contradicting Łoś's theorem. -/
private lemma oldTuple (hu : (U : Filter M) ≤ cocountable) (hd : D ∈ U)
    (hs : ∀ F : Set M, (univ : Set M).Definable₁ L F → F ∉ U → (D ∩ F).Countable)
    {n m : ℕ} (δ : L.Formula (Fin n ⊕ Fin m)) (b : Fin m → M)
    (hc : (formulaFiber δ b).Countable) (c : Fin n → Pow U)
    (hi : IsIsolatedType (tupleTypeOver L (insert (pt U) (range (diag U L))) c))
    (hc' : c ∈ formulaFiber δ (diag U L ∘ b)) :
    ∃ y ∈ formulaFiber δ b, diag U L ∘ y = c := by
  classical
  let A := insert (pt U) (range (diag U L))
  obtain ⟨E,hE,he,hmin⟩ := (isoHull c).mp hi
  obtain ⟨φ,rfl⟩ := definable_iff_exists_formula_sum.mp hE
  have rep (i : A) : ∃ t : M → M, (t : Pow U) = i.val ∧ (t = id ∨ ∃ a, t = fun _ => a) := by
    rcases i.property with h|⟨a,h⟩
    · exact ⟨id,h.symm,.inl rfl⟩
    · exact ⟨fun _ => a,h,.inr ⟨a,rfl⟩⟩
  choose t ht using rep
  have et : (fun i => (t i : Pow U)) = (Subtype.val : A → Pow U) := funext fun i => (ht i).1
  have reps (j : Fin n) : ∃ r : M → M, (r : Pow U) = c j := Quotient.exists_rep (c j)
  choose r hr using reps
  have er : (fun j => (r j : Pow U)) = c := funext hr
  have hφ := (sumLos (U := U) φ t r).mp (by rw [et,er]; exact he rfl)
  have hδ := (sumLos (U := U) δ r (fun j _ => b j)).mp (by rw [er]; exact hc')
  let := hc.to_subtype
  let F (y : formulaFiber δ b) := {x : M | φ.Realize (Sum.elim (fun i => t i x) y.val)}
  have hf (y : formulaFiber δ b) : (univ : Set M).Definable₁ L (F y) := by
    let k := Sum.elim t (fun j (_ : M) => y.val j)
    have ek (x : M) : Sum.elim (fun i => t i x) y.val = fun i => k i x := by
      funext i; cases i <;> rfl
    have eq : F y = {x | φ.Realize (fun i => k i x)} := by
      ext x; exact iff_of_eq (congrArg φ.Realize (ek x))
    rw [eq]
    apply unary φ k
    rintro (i|j)
    · exact (ht i).2
    · exact .inr ⟨_,rfl⟩
  have ex : ∃ y, F y ∈ U := by
    by_contra! hn
    obtain ⟨x,hx,h₁,h₂⟩ := ((simultaneous hu hd hs F hf hn).and (hφ.and hδ)).exists
    exact hx ⟨fun j => r j x,h₂⟩ h₁
  obtain ⟨y,hy⟩ := ex
  refine ⟨y.val,y.property,?_⟩
  have hold := (sumLos (U := U) φ t (fun j _ => y.val j)).mpr hy
  rw [et] at hold
  by_contra hne
  have hdef : A.Definable L {diag U L ∘ y.val} :=
    tupleSingle _ (fun i => mem_insert_of_mem _ ⟨_,rfl⟩)
  exact (hmin _ hdef.compl (singleton_subset_iff.mpr (Ne.symm hne)) hold) rfl

omit [Nonempty M] in
private lemma fiberMap {N : Type z} [L.Structure N] (e : M ↪ₑ[L] N)
    {n m : ℕ} (δ : L.Formula (Fin n ⊕ Fin m)) (b : Fin m → M) (y : Fin n → M) :
    e ∘ y ∈ formulaFiber δ (e ∘ b) ↔ y ∈ formulaFiber δ b := by
  have h : Sum.elim (e ∘ y) (e ∘ b) = e ∘ Sum.elim y b := by
    funext i; cases i <;> rfl
  simp only [formulaFiber,mem_ofPred_eq,h,e.map_formula]

end Grow
open Grow

theorem pairGrow : Specs.JointFoundations.FND03.pairGrow_type.{u,v,w,z} := by
  intro L M _ _ _ hL ht
  classical
  obtain ⟨U,hu,D,hd,hs⟩ := selectFilter (ht M (.refl L M))
  obtain ⟨q,hq,hfrag,hreal⟩ := genericType hu hd hs
  let e := diag U L
  let a := pt U
  let A := insert a (range e)
  obtain ⟨S,hA,hsize,hprime,hat⟩ := existsPrimeAtomic.{u,v,w,z} hL (ht (Pow U) e) A
  let j : M ↪ₑ[L] S := {
    toFun x := ⟨e x,hA (mem_insert_of_mem _ ⟨x,rfl⟩)⟩
    map_formula' := by
      intro n φ b
      exact (S.subtype.map_formula φ _).symm.trans (e.map_formula φ b) }
  refine ⟨q,hq,hfrag,Pow U,inferInstance,inferInstance,e,a,hreal,
    S,hA,j,fun _ => rfl,?_,?_,hprime,hat,?_⟩
  · intro h
    obtain ⟨x,hx⟩ := h ⟨a,hA (mem_insert _ _)⟩
    have he : e x = a := congrArg Subtype.val hx
    have eq : ∀ᶠ y in (U : Filter M), x = y := Quotient.exact he
    have hn : ∀ᶠ y in (U : Filter M), y ≠ x := hu (eventually_cocardinal_ne x)
    obtain ⟨y,hy,hne⟩ := (eq.and hn).exists
    exact hne hy.symm
  · have hw : ℵ₀ ≤ #M := aleph0_le_mk M
    exact le_antisymm (hsize.trans (add_le_of_le hw
      (mk_insert_le.trans (add_le_of_le hw mk_range_le (one_le_aleph0.trans hw))) hw))
      (mk_le_of_injective j.injective)
  · intro n m δ b hc
    apply Set.Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact (fiberMap j δ b x).mpr hx
    intro c h
    obtain ⟨y,hy,he⟩ := oldTuple hu hd hs δ b hc (Subtype.val ∘ c) (hat n c)
      ((fiberMap S.subtype δ (j ∘ b) c).mpr h)
    exact ⟨y,hy,funext fun i => Subtype.ext (congrFun he i)⟩
end JointFoundations.FND03
