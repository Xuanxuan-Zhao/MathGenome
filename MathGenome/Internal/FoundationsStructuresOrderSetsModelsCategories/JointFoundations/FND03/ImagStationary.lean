import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.DefinitionCodes
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.CommuteTypes
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.ImagStationary

open FirstOrder Cardinal Set
namespace JointFoundations.FND03.Imaginary.Transfer
open Sorted
universe u v w t

section Compression
variable {S : Signature.{u,v}} (N : Sorted.Model.{u,v,w} S)
  {V : Type t} {τ : V → S.S} {Γ : List S.S}

/-- Only the coordinates occurring in a term need to be available in the new context. -/
private lemma compressTerm {s} (p : Term S (Ctx (L := S) τ Γ) s) :
    ∃ F : Set V, F.Finite ∧ ∀ {W : Type} (σ : W → S.S)
      (R : Assignment N τ → Assignment N σ → Prop),
      (∀ i ∈ F, ∃ j, σ j = τ i ∧ ∀ a b, R a b → HEq (b j) (a i)) →
      ∃ q : Term S (Ctx (L := S) σ Γ) s, ∀ a b, R a b → ∀ d : Bound N Γ,
        eval N (env N b d) q = eval N (env N a d) p := by
  induction p with
  | var x =>
    cases x with
    | inr i => exact ⟨∅,finite_empty,fun σ R _ => ⟨Term.var (L := S) (τ := Ctx (L := S) σ Γ) (Sum.inr i),fun _ _ _ _ => rfl⟩⟩
    | inl i =>
      refine ⟨{i},finite_singleton _,?_⟩
      intro W σ R h
      obtain ⟨j,e,hj⟩ := h i (mem_singleton _)
      have aux (s : S.S) (e : σ j = s) (x : Assignment N τ → N.D s)
          (g : ∀ a b, R a b → HEq (b j) (x a)) :
          ∃ q : Term S (Ctx (L := S) σ Γ) s, ∀ a b, R a b → ∀ d : Bound N Γ,
            eval N (env N b d) q = x a := by
        subst s
        exact ⟨Term.var (L := S) (τ := Ctx (L := S) σ Γ) (Sum.inl j),fun a b r _ => eq_of_heq (g a b r)⟩
      exact aux _ e (fun a => a i) hj
  | app f x ih =>
    choose F fin H using ih
    refine ⟨⋃ i, F i,finite_iUnion fin,?_⟩
    intro W σ R h
    choose q hq using fun i => H i σ R (fun j hj => h j (mem_iUnion.mpr ⟨i,hj⟩))
    refine ⟨.app f q,fun a b r d => ?_⟩
    simp only [eval,fun i => hq i a b r d]

private lemma compressFormula (p : BFormula S τ Γ) :
    ∃ F : Set V, F.Finite ∧ ∀ {W : Type} (σ : W → S.S)
      (R : Assignment N τ → Assignment N σ → Prop),
      (∀ i ∈ F, ∃ j, σ j = τ i ∧ ∀ a b, R a b → HEq (b j) (a i)) →
      ∃ q : BFormula S σ Γ, ∀ a b, R a b → ∀ d : Bound N Γ,
        Satisfies N b q d ↔ Satisfies N a p d := by
  induction p with
  | bot => exact ⟨∅,finite_empty,fun σ R _ => ⟨.bot,fun _ _ _ _ => Iff.rfl⟩⟩
  | eq x y =>
    obtain ⟨F,f,hx⟩ := compressTerm N x
    obtain ⟨G,g,hy⟩ := compressTerm N y
    refine ⟨F ∪ G,f.union g,?_⟩
    intro W σ R h
    obtain ⟨l,hl⟩ := hx σ R (fun i hi => h i (.inl hi))
    obtain ⟨r,hr⟩ := hy σ R (fun i hi => h i (.inr hi))
    exact ⟨.eq l r,fun a b e d => by simp only [Satisfies,hl a b e d,hr a b e d]⟩
  | rel P x =>
    choose F fin H using fun i => compressTerm N (x i)
    refine ⟨⋃ i, F i,finite_iUnion fin,?_⟩
    intro W σ R h
    choose q hq using fun i => H i σ R (fun j hj => h j (mem_iUnion.mpr ⟨i,hj⟩))
    refine ⟨.rel P q,fun a b r d => ?_⟩
    simp only [Satisfies,fun i => hq i a b r d]
  | imp _ _ ih ik =>
    obtain ⟨F,f,hx⟩ := ih
    obtain ⟨G,g,hy⟩ := ik
    refine ⟨F ∪ G,f.union g,?_⟩
    intro W σ R h
    obtain ⟨l,hl⟩ := hx σ R (fun i hi => h i (.inl hi))
    obtain ⟨r,hr⟩ := hy σ R (fun i hi => h i (.inr hi))
    exact ⟨.imp l r,fun a b e d => imp_congr (hl a b e d) (hr a b e d)⟩
  | ex s _ ih =>
    obtain ⟨F,f,H⟩ := ih
    refine ⟨F,f,?_⟩
    intro W σ R h
    obtain ⟨q,hq⟩ := H σ R h
    exact ⟨.ex s q,fun a b e d => exists_congr fun x => hq a b e (cons N x d)⟩
end Compression


variable {L : Language.{u,v}} {T : L.Theory} {M : Type w} [L.Structure M] [Nonempty M]
  {κ : Cardinal.{w}} {A : Set (Point L M)}
  {α : Type t} {τ : α → Kind L} {n m : ℕ} {σ : Fin n → Kind L}
  {p : Set (Over A τ)} {q : Global M τ}

private lemma enumerate {I : Type*} {F : Set I} (h : F.Finite) :
    ∃ n, ∃ f : Fin n → I, ∀ i ∈ F, ∃ j, f j = i := by
  let := h.fintype
  let e := Fintype.equivFin F
  exact ⟨_,fun j => (e.symm j).val,fun i hi => ⟨e ⟨i,hi⟩,by simp⟩⟩

private abbrev select (f : Fin m → α) (a : Tuple M τ) : Tuple M (τ ∘ f) :=
  fun i => a (f i)

private lemma finiteTest (φ : Over (univ : Set (Point L M)) τ) :
    ∃ m, ∃ f : Fin m → α, ∃ n, ∃ σ : Fin n → Kind L, ∃ b : Tuple M σ,
      ∃ ψ : Test (τ ∘ f) σ, ∀ a, a ∈ region φ ↔ select f a ∈ locus ψ b := by
  let B : Set (Point L M) := univ
  obtain ⟨F,hF,H⟩ := compressFormula (expansion L M) φ
  obtain ⟨m,f,hf⟩ := enumerate (hF.preimage Sum.inl_injective.injOn)
  obtain ⟨n,g,hg⟩ := enumerate (hF.preimage Sum.inr_injective.injOn)
  let σ := fun j => (g j).val.1
  let b : Tuple M σ := fun j => (g j).val.2
  let R := fun (a : Tuple M (Imaginary.names B τ)) (c : Tuple M (Sum.elim (τ ∘ f) σ)) =>
    ∀ j : Fin m ⊕ Fin n, HEq (c j) (a (Sum.map f g j))
  obtain ⟨ψ,hψ⟩ := H (Sum.elim (τ ∘ f) σ) R (by
    rintro (i|i) hi
    · obtain ⟨j,rfl⟩ := hf i hi
      exact ⟨.inl j,rfl,fun _ _ h => h (.inl j)⟩
    · obtain ⟨j,rfl⟩ := hg i hi
      exact ⟨.inr j,rfl,fun _ _ h => h (.inr j)⟩)
  refine ⟨m,f,n,σ,b,ψ,fun a => (holds_region φ a).trans ?_⟩
  exact (hψ (args B a) (RealComparison.combine (select f a) b)
    (by rintro (i|i) <;> rfl) (fun i => Fin.elim0 i)).symm

open Filter

private lemma traceBase (hp : complete A τ p) (hq : Extension κ p q) (d : Over A τ) :
    traceOver d ∈ traces q ↔ d ∈ p := by
  obtain ⟨θ,e⟩ := weakenRegion (subset_univ A) d
  obtain ⟨U,u⟩ := represent hq.1
  change traceOver θ = traceOver d at e
  rw [← e,trace_mem_iff hq.1,u]
  change region θ = region d at e
  rw [e]
  have mem (ψ : Over A τ) (hψ : ψ ∈ p) : region ψ ∈ U := by
    obtain ⟨χ,hχ,sub⟩ := hq.2.1 ψ hψ
    exact mem_of_superset ((u _).mp hχ) sub
  refine ⟨fun h => ?_,mem d⟩
  obtain ⟨W,hw⟩ := represent hp
  by_contra hn
  have hneg : d.neg ∈ p := (hw _).mpr (Ultrafilter.eventually_not.mpr (mt (hw _).mpr hn))
  obtain ⟨a,ha,hna⟩ := (show ∀ᶠ a in U, a ∈ region d from h).and
    (show ∀ᶠ a in U, a ∈ region (A := A) (τ := τ) d.neg from mem _ hneg) |>.exists
  exact hna ha

private lemma definitionOver (amb : IsAmbient T M κ) (hs : Stable T)
    (hk : lift.{w} (tau L) < lift.{max u v} κ) (ha : HasCardinalLT A κ)
    (cl : closure A = A) (hq : complete univ τ q) (nf : Nonforking κ A q)
    (φ : Test τ σ) :
    ∃ d : Over A σ, ∀ b, b ∈ traceOver d ↔ locus φ b ∈ traces q := by
  obtain ⟨_,_,_,_,_,_,H⟩ := definitionCodes amb hs hk ha hq nf φ
  rw [cl] at H
  obtain ⟨d,hd⟩ := H
  obtain ⟨U,u⟩ := represent hq
  refine ⟨d,fun b => (hd b).trans ((accept_iff u φ b).trans ?_)⟩
  obtain ⟨ψ,e⟩ := locusRegion φ b (A := univ) (fun _ => trivial)
  rw [← e]
  exact (u ψ).symm.trans (trace_mem_iff hq ψ).symm

private lemma completeTuple (A : Set (Point L M)) (b : Tuple M σ) :
    complete A σ (Imaginary.tupleType A σ b) := by
  have h := limitsComplete (pure () : Ultrafilter Unit) (fun _ => b) A
  simpa [region] using h


/-- Both extensions can be compared against the same definition of the
dual test in an auxiliary global type of the parameter tuple. -/
private lemma compareTests (amb : IsAmbient T M κ) (hs : Stable T)
    (hk : lift.{w} (tau L) < lift.{max u v} κ) (ha : HasCardinalLT A κ)
    (cl : closure A = A) (hp : complete A τ p)
    (f : Fin m → α) (ψ : Test (τ ∘ f) σ) (b : Tuple M σ) :
    ∃ d : Over A τ, ∀ r : Global M τ, Extension κ p r →
      ({a | select f a ∈ locus ψ b} ∈ traces r ↔ d ∈ p) := by
  have : M ⊨ T := amb.2.1
  have hb := completeTuple A b
  obtain ⟨s,hs'⟩ := globalExtension amb hs ha hb
  let flip : Ren (L := signature L) (Sum.elim (τ ∘ f) σ) (Sum.elim σ (τ ∘ f)) :=
    ⟨Sum.swap,by rintro (i|i) <;> rfl⟩
  obtain ⟨e,he⟩ := definitionOver amb hs hk ha cl hs'.1 hs'.2.2 (reindex flip ψ)
  let liftVars : Ren (L := signature L) (Imaginary.names A (τ ∘ f)) (Imaginary.names A τ) :=
    ⟨Sum.map f id,by rintro (i|i) <;> rfl⟩
  let d : Over A τ := reindex liftVars e
  let inc : Ren (L := signature L) (Sum.elim (τ ∘ f) σ) (Sum.elim τ σ) :=
    ⟨Sum.map f id,by rintro (i|i) <;> rfl⟩
  let φ : Test τ σ := reindex inc ψ
  let addBase : Ren (L := signature L) (Sum.elim τ σ) (Imaginary.names A (Sum.elim τ σ)) :=
    ⟨Sum.inl,fun _ => rfl⟩
  let θ : Over A (Sum.elim τ σ) := reindex addBase φ
  have mat (a : Tuple M τ) (c : Tuple M σ) :
      matrix θ a c ↔ a ∈ locus φ c := by
    refine (holds_region θ (Imaginary.combine a c)).trans ?_
    exact reindex_holds addBase φ (RealComparison.combine a c) _
      (by rintro (i|i) <;> rfl)
  have evalTest (a : Tuple M τ) (c : Tuple M σ) :
      a ∈ locus φ c ↔ select f a ∈ locus ψ c :=
    reindex_holds inc ψ (RealComparison.combine (select f a) c)
      (RealComparison.combine a c) (by rintro (i|i) <;> rfl)
  have dual (a : Tuple M τ) : a ∈ traceOver d ↔ {c | matrix θ a c} ∈ traces s := by
    refine (holds_region d a).trans ((reindex_holds liftVars e (args A (select f a))
      (args A a) (by rintro (i|i) <;> rfl)).trans ((holds_region e _).symm.trans
        ((he _).trans ?_)))
    have eq : locus (reindex flip ψ) (select f a) = {c | matrix θ a c} := by
      refine Set.ext fun c => Iff.trans ?_ (((mat a c).trans (evalTest a c)).symm)
      exact reindex_holds flip ψ (RealComparison.combine (select f a) c)
        (RealComparison.combine c (select f a)) (by rintro (i|i) <;> rfl)
    rw [eq]
  refine ⟨d,fun r hr => ?_⟩
  obtain ⟨g,hg⟩ := definitionOver amb hs hk ha cl hr.1 hr.2.2 φ
  have direct (c : Tuple M σ) : c ∈ traceOver g ↔ {a | matrix θ a c} ∈ traces r := by
    rw [show {a | matrix θ a c} = locus φ c from Set.ext fun a => mat a c]
    exact hg c
  have comm := commuteTypes amb.1 hs (Language.Theory.ModelType.of T M)
    A r s hr.1 hs'.1 θ g d direct dual
  rw [show {a | select f a ∈ locus ψ b} = locus φ b from
    Set.ext fun a => (evalTest a b).symm]
  exact (hg b).symm.trans ((traceBase hb hs' g).symm.trans (comm.trans (traceBase hp hr d)))

theorem imagStationary (amb : IsAmbient T M κ) (hs : Stable T)
    (hk : lift.{w} (tau L) < lift.{max u v} κ)
    {A : Set (Point L M)} (ha : HasCardinalLT A κ) (cl : closure A = A)
    {α : Type t} {τ : α → Kind L} {p : Set (Over A τ)} (hp : complete A τ p) :
    ∃! q : Global M τ, Extension κ p q := by
  obtain ⟨q,hq⟩ := globalExtension amb hs ha hp
  refine ⟨q,hq,fun r hr => Set.ext fun φ => ?_⟩
  obtain ⟨m,f,n,σ,b,ψ,H⟩ := finiteTest φ
  obtain ⟨d,hd⟩ := compareTests amb hs hk ha cl hp f ψ b
  rw [← trace_mem_iff hr.1,← trace_mem_iff hq.1,
    show traceOver φ = {a | select f a ∈ locus ψ b} from Set.ext H]
  exact (hd r hr).trans (hd q hq).symm

end JointFoundations.FND03.Imaginary.Transfer

