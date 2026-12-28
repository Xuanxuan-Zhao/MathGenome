import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Dim
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Geometry
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Bases
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.D01_01
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.DimAdd
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Cardinal Set
open private uniformCut cut_spec bound cut Covered Covered.fin finiteCover from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Geometry
open private boundedFiber boundedFiber_iff from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.AclLaws
universe u v w z t
namespace JointFoundations.FND03
variable {L : Language.{u,v}} {T : L.Theory} {n : ℕ} {δ : TupleFormula L (n+1)}
  {N : Type z} [L.Structure N] [Nonempty N]

theorem StronglyMinimal.of_same_type {P : Type t} [L.Structure P] [Nonempty P]
    {c : Fin n → P} {b : Fin n → N} (h : StronglyMinimal δ c)
    (ht : ∀ φ : TupleFormula L n, φ.Realize c ↔ φ.Realize b) :
    StronglyMinimal δ b := by
  classical
  constructor
  · intro hf
    obtain ⟨m,hm⟩ := finiteCover hf
    let p := boundedFiber δ (id : Fin n → Fin n) m
    have hp : p.Realize b := (boundedFiber_iff _ _ _ _).mpr hm
    obtain ⟨a,ha⟩ := (boundedFiber_iff _ _ _ _).mp ((ht p).mpr hp)
    exact h.1 ((finite_range a).subset ha)
  intro Q _ _ f k ψ d
  obtain ⟨m,hm⟩ := uniformCut h ψ
  let p := Formula.iAlls (Fin k) (Formula.iSup fun i : Bool => bound (cut δ ψ i) m)
  have hp : p.Realize c := by
    apply Formula.realize_iAlls.mpr
    intro a
    obtain ⟨i,hi⟩ := hm a
    exact Formula.realize_iSup.mpr ⟨i,(cut_spec _ _ _ _).mpr hi⟩
  have hq := (f.map_formula p b).mpr ((ht p).mp hp)
  obtain ⟨i,hi⟩ := Formula.realize_iSup.mp (Formula.realize_iAlls.mp hq d)
  have hf := Covered.fin ((cut_spec (δ := δ) (c := f ∘ b) ψ d i m).mp hi)
  cases i
  · exact Or.inl hf
  · exact Or.inr hf

private theorem dimGeometry {b : Fin n → N} (h : StronglyMinimal δ b)
    {C : Set N} (hc : range b ⊆ C) :
    IsPregeometryOn (unarySolutions δ b) (fun X => acl L (X ∪ C) ∩ unarySolutions δ b) := by
  obtain ⟨bd,ext,mon,idem,fin,ex⟩ := aclPregeometry h C hc
  refine ⟨fun _ => bd _, fun hx => ext _ hx, ?_, ?_, fun _ _ hy => ex _ _ _ hy⟩
  · intro X Y _ _ hs
    exact (mon hs).trans (idem Y).subset
  · intro X x _ hx
    obtain ⟨F,hf,hs,hm⟩ := (fin X x).mp hx
    exact ⟨F,hs,hf,hm⟩

private theorem aclOfFormula {α : Type*} {A : Set N} (p : L.Formula (α ⊕ Unit))
    (a : α → N) (ha : ∀ i, a i ∈ A) {x : N}
    (hx : p.Realize (Sum.elim a (fun _ => x)))
    (hf : {y | p.Realize (Sum.elim a (fun _ => y))}.Finite) : x ∈ acl L A := by
  classical
  let s := p.freeVarFinset.toLeft
  let E := Fintype.equivFin s
  let d := fun i => a (E.symm i).val
  let f : p.freeVarFinset → Fin (Fintype.card s + 1)
    | ⟨.inl j,h⟩ => (E ⟨j,Finset.mem_toLeft.mpr h⟩).succ
    | ⟨.inr _,_⟩ => 0
  have eq : unarySolutions (p.restrictFreeVar f) d =
      {y | p.Realize (Sum.elim a (fun _ => y))} := by
    ext y
    apply BoundedFormula.realize_restrictFreeVar
    rintro ⟨j|j,h⟩
    · simp [f,d]
    · simp [f]
  refine ⟨_,p.restrictFreeVar f,d,range_subset_iff.mpr (fun i => ha _),?_⟩
  rw [eq]
  exact ⟨hx,hf⟩

section
variable (hT : CompleteWithInfiniteModel T) (hs : Stable T)
    (M : Theory.ModelType.{u,v,w} T) (e : M ↪ₑ[L] N) (b : Fin n → M)

private noncomputable def traceSentence {R : Type w} {D : Set R} {k r : ℕ}
    (δ : TupleFormula L (n+1)) (b : Fin n → R) (q : L.Formula (D ⊕ Fin r))
    (φ : L.Formula (Fin k ⊕ Fin r)) (a : Fin k → R) : L.Formula R :=
  let guard : L.Formula (R ⊕ Fin r) := Formula.iInf fun i : Fin r =>
    Formula.relabel (Fin.cons (.inr i) (Sum.inl ∘ b)) δ
  Formula.iAlls (Fin r) (guard.imp
    ((q.relabel (Sum.map Subtype.val id)).iff (φ.relabel (Sum.map a id))))

private theorem traceSem {S : Type w} {D : Set S} {k r : ℕ}
    (δ : TupleFormula L (n+1)) (b : Fin n → S) (q : L.Formula (D ⊕ Fin r))
    (φ : L.Formula (Fin k ⊕ Fin r)) (a : Fin k → S)
    {R : Type*} [L.Structure R] (f : S → R) :
      (traceSentence δ b q φ a).Realize f ↔ ∀ y : Fin r → R, (∀ i, y i ∈ unarySolutions δ (f ∘ b)) →
        (q.Realize (Sum.elim (f ∘ Subtype.val) y) ↔ φ.Realize (Sum.elim (f ∘ a) y)) := by
    simp only [traceSentence,Formula.realize_iAlls,Formula.realize_imp,Formula.realize_iInf,
      Formula.realize_iff,Formula.realize_relabel,Fin.comp_cons,Sum.elim_inr,
      ← Function.comp_assoc,Sum.elim_comp_inl,Sum.elim_comp_map,Function.comp_id]
    rfl

omit [Nonempty N] in
include hT hs in
private theorem locusTrace (δ : TupleFormula L (n+1)) {k r : ℕ}
    (φ : L.Formula (Fin k ⊕ Fin r)) (a : Fin k → M) :
    ∃ q : L.Formula (unarySolutions δ b ⊕ Fin r), ∀ y : Fin r → N,
      (∀ i, y i ∈ unarySolutions δ (e ∘ b)) →
      (q.Realize (Sum.elim (e ∘ Subtype.val) y) ↔ φ.Realize (Sum.elim (e ∘ a) y)) := by
  classical
  let D := unarySolutions δ b
  obtain ⟨ψ,hψ⟩ := stableExternalTrace hT hs M D (ElementaryEmbedding.refl L M) φ a
  let q : L.Formula (D ⊕ Fin r) := BoundedFormula.constantsVarsEquiv ψ
  refine ⟨q,(traceSem δ b q φ a e).mp ((e.map_formula (traceSentence δ b q φ a) id).mpr ((traceSem δ b q φ a id).mpr ?_))⟩
  intro y hy
  let t : Fin r → D := fun i => ⟨y i,hy i⟩
  exact (show q.Realize (Sum.elim (id ∘ Subtype.val) y) ↔ ψ.Realize (Subtype.val ∘ t)
    from BoundedFormula.realize_constantsVarsEquiv).trans (hψ t)

omit [Nonempty N] in
private theorem mapLocus (δ : TupleFormula L (n+1)) {x : M}
    (hx : x ∈ unarySolutions δ b) : e x ∈ unarySolutions δ (e ∘ b) := by
  change δ.Realize (Fin.cons (e x) (e ∘ b))
  rw [← Fin.comp_cons,e.map_formula]
  exact hx

include hT hs in
private theorem locusAcl (h : StronglyMinimal δ b) {X : Set N}
    (hX : X ⊆ unarySolutions δ (e ∘ b)) {x : N} (hx : x ∈ unarySolutions δ (e ∘ b))
    (hm : x ∈ acl L (X ∪ range e)) :
    x ∈ acl L (X ∪ e '' unarySolutions δ b ∪ range (e ∘ b)) := by
  classical
  obtain ⟨k,p,d,hd,hp,hf⟩ := hm
  let D := unarySolutions δ b
  obtain ⟨o,ho⟩ := h.1.nonempty
  have split : ∀ i, ∃ (a : M) (y : N) (s : Bool),
      y ∈ X ∪ e '' D ∧ (if s then e a else y) = d i := by
    intro i
    rcases hd ⟨i,rfl⟩ with hi | ⟨a,ha⟩
    · exact ⟨o,d i,false,.inl hi,rfl⟩
    · exact ⟨a,e o,true,.inr ⟨o,ho,rfl⟩,ha⟩
  choose a y s hy he using split
  have hy' (i) : y i ∈ unarySolutions δ (e ∘ b) := by
    rcases hy i with hi | ⟨j,hj,hj'⟩
    · exact hX hi
    · rw [← hj']
      exact mapLocus M e b δ hj
  let g : Fin k → Fin k ⊕ Fin (k+1) := fun i =>
    if s i then .inl i else .inr i.succ
  let φ := Formula.relabel (Fin.cons (.inr 0) g) p
  obtain ⟨q,hq⟩ := locusTrace hT hs M e b δ φ a
  have rel (z : N) (hz : z ∈ unarySolutions δ (e ∘ b)) :
      q.Realize (Sum.elim (e ∘ Subtype.val) (Fin.cons z y)) ↔ z ∈ unarySolutions p d := by
    have allD : ∀ i, (Fin.cons z y : Fin (k+1) → N) i ∈ unarySolutions δ (e ∘ b) := by
      intro i
      cases i using Fin.cases <;> simp [hz,hy']
    unfold φ at *; rw [hq _ allD,Formula.realize_relabel,Fin.comp_cons]
    have eq : Sum.elim (e ∘ a) (Fin.cons z y) ∘ g = d := by
      funext i
      simpa [g,apply_ite] using he i
    rw [eq]
    rfl
  let A := D ⊕ Fin k ⊕ Fin n
  let vals : A → N := Sum.elim (e ∘ Subtype.val) (Sum.elim y (e ∘ b))
  let r : L.Formula (A ⊕ Unit) :=
    Formula.relabel (Fin.cons (.inr ()) (fun i => .inl (.inr (.inr i)))) δ ⊓
    q.relabel (Sum.elim (Sum.inl ∘ Sum.inl)
      (Fin.cons (.inr ()) (fun i => .inl (.inr (.inl i)))))
  have spec (z : N) : r.Realize (Sum.elim vals (fun _ => z)) ↔
      z ∈ unarySolutions δ (e ∘ b) ∧ z ∈ unarySolutions p d := by
    rw [Formula.realize_inf,Formula.realize_relabel,Formula.realize_relabel]
    have eq : Sum.elim vals (fun _ : Unit => z) ∘
        (Sum.elim (Sum.inl ∘ Sum.inl)
          (Fin.cons (.inr ()) (fun i : Fin k => .inl (.inr (.inl i)))) :
            D ⊕ Fin (k+1) → A ⊕ Unit) =
        Sum.elim (e ∘ Subtype.val) (Fin.cons z y) := by
      funext i
      rcases i with j|j
      · rfl
      cases j using Fin.cases <;> simp [vals]
    rw [eq,Fin.comp_cons]
    exact and_congr_right (fun hz => rel z hz)
  refine aclOfFormula r vals ?_ ((spec x).mpr ⟨hx,hp⟩)
    (hf.subset fun z hz => ((spec z).mp hz).2)
  rintro (i|i|i)
  · exact .inl (.inr ⟨i.val,i.property,rfl⟩)
  · exact .inl (hy i)
  · exact .inr ⟨i,rfl⟩
end

private theorem dimExists {b : Fin n → N} (h : StronglyMinimal δ b)
    {C : Set N} (hc : range b ⊆ C) : ∃ κ, HasDimOver δ b C κ := by
  obtain ⟨B,_,hb⟩ := (dimGeometry h hc).extendBasis (empty_subset _) (by
    intro x hx
    cases hx)
  exact ⟨#B,h,hc,B,hb,rfl⟩

/-- Additivity for elementary extensions in a stable theory. The parameters
may be transported from any realization of their complete type. -/
theorem dimAdd :
  ∀ {L : Language.{u,v}} {T : L.Theory}, CompleteWithInfiniteModel T → Stable T →
    ∀ {P : Type t} [L.Structure P] [Nonempty P] {n : ℕ}
      {δ : TupleFormula L (n+1)} {c : Fin n → P}, StronglyMinimal δ c →
    ∀ (M : Theory.ModelType.{u,v,w} T) {N : Type z} [L.Structure N] [Nonempty N]
      (e : M ↪ₑ[L] N) (b : Fin n → M), (∀ φ : TupleFormula L n, φ.Realize c ↔ φ.Realize b) →
    (∃ μ ν κ, HasDim δ b μ ∧ HasDimOver δ (e ∘ b) (Set.range e) ν ∧
      HasDim δ (e ∘ b) κ) ∧
    ∀ μ ν κ, HasDim δ b μ → HasDimOver δ (e ∘ b) (Set.range e) ν →
      HasDim δ (e ∘ b) κ → lift.{w} κ = lift.{z} μ + lift.{w} ν := by
  intro L T hT hs P _ _ n δ c hc M N _ _ e b ht
  have hm := hc.of_same_type ht
  have hn : StronglyMinimal δ (e ∘ b) :=
    hm.of_same_type (fun φ => (e.map_formula φ b).symm)
  have sub := range_comp_subset_range b e
  constructor
  · obtain ⟨μ,hμ⟩ := dimExists hm (Subset.rfl)
    obtain ⟨ν,hν⟩ := dimExists hn sub
    obtain ⟨κ,hκ⟩ := dimExists hn (Subset.rfl)
    exact ⟨μ,ν,κ,hμ,hν,hκ⟩
  rintro μ ν κ ⟨_,_,I,hI,rfl⟩ ⟨_,_,J,hJ,rfl⟩ ⟨_,_,K,hK,rfl⟩
  let D := unarySolutions δ (e ∘ b)
  let cl := fun X => acl L (X ∪ range (e ∘ b)) ∩ D
  have geo := dimGeometry hn (Subset.rfl)
  have incl : e '' I ⊆ D := by
    rintro _ ⟨x,hx,rfl⟩
    exact mapLocus M e b δ (hI.1 hx)
  have ind : ClIndependent cl (e '' I) := by
    rintro _ ⟨x,hx,rfl⟩ ⟨ha,_⟩
    apply hI.2.1 x hx
    refine ⟨?_,hI.1 hx⟩
    change e x ∈ acl L ((e '' I \ {e x}) ∪ range (e ∘ b)) at ha
    rw [← image_singleton,← image_sdiff e.injective,range_comp,← image_union,acl_image] at ha
    exact (e.injective.mem_set_image).mp ha
  obtain ⟨B,hIB,hB⟩ := geo.extendBasis incl ind
  have span : e '' unarySolutions δ b ⊆ acl L (e '' I ∪ range (e ∘ b)) := by
    rw [range_comp,← image_union,acl_image]
    exact image_mono (hI.2.2.trans inter_subset_left)
  have rel : ClBasis (fun X => acl L (X ∪ range e) ∩ D) D (B \ e '' I) := by
    refine ⟨sdiff_subset.trans hB.1,?_,?_⟩
    · intro x hx ha
      have hd := hB.1 hx.1
      have alg := locusAcl hT hs M e b hm
        (sdiff_subset.trans (sdiff_subset.trans hB.1)) hd ha.1
      apply hB.2.1 x hx.1
      refine ⟨?_,hd⟩
      let A := (B \ {x}) ∪ range (e ∘ b)
      have hi : e '' I ⊆ B \ {x} := fun y hy =>
        ⟨hIB hy,fun hxy => hx.2 ((show y = x from hxy) ▸ hy)⟩
      have hdA : e '' unarySolutions δ b ⊆ acl L A :=
        span.trans (acl_mono L (union_subset_union_left _ hi))
      have sm : ((B \ e '' I) \ {x}) ⊆ A := by
        intro y hy
        exact .inl ⟨hy.1.1,hy.2⟩
      have big := union_subset (union_subset (sm.trans (subset_acl L A)) hdA)
        (subset_union_right.trans (subset_acl L A))
      exact (acl_idem L A).subset (acl_mono L big alg)
    · intro x hx
      refine ⟨acl_mono L (union_subset ?_ (sub.trans subset_union_right)) (hB.2.2 hx).1,hx⟩
      intro y hy
      by_cases hi : y ∈ e '' I
      · exact .inr (image_subset_range _ _ hi)
      · exact .inl ⟨hy,hi⟩
  rw [geo.basisCardinal hK hB, (dimGeometry hn sub).basisCardinal hJ rel,
    ← mk_sdiff_add_mk hIB,lift_add, mk_image_eq_of_injOn_lift e I e.injective.injOn,add_comm]

end JointFoundations.FND03
