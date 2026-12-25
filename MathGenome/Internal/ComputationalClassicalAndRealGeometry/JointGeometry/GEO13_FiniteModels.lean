import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_FiniteModels
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_ElementaryExpansion
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Triangulation
import Batteries.Tactic.OpenPrivate

namespace JointGeometry.GEO13_FiniteModels

open Set FirstOrder Language Filter Topology
open Specs.JointGeometry.GEO13_OMin
open Specs.JointGeometry.GEO13_Complexes
open Specs.JointGeometry.GEO13_FiniteModels
open Specs.JointGeometry.GEO13_Definability (graph graphLimit fiber)
open scoped FirstOrder

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

universe u v w
variable {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]

local instance : TopologicalSpace F := Preorder.topology F
local instance : OrderTopology F := ⟨rfl⟩

open private graphLimit_iff_boxes from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Definability
open private boxFormula realize_box from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_ElementaryExpansion

private def swapGraph {n : ℕ} (R : Set ((Fin n ⊕ Fin n) → F)) :
    Set ((Fin n ⊕ Fin n) → F) :=
  {z | Sum.elim (z ∘ Sum.inr) (z ∘ Sum.inl) ∈ R}

private theorem mem_graph {n : ℕ} {A : Set (Fin n → F)} (f : A → Fin n → F)
    (x y : Fin n → F) :
    Sum.elim x y ∈ graph f ↔ ∃ a : A, a.val = x ∧ f a = y := by
  simp only [graph, mem_ofPred_eq, Sum.elim_comp_inl, Sum.elim_comp_inr, eq_comm]

private theorem graphLimit_of_graph {n : ℕ} {A B : Set (Fin n → F)} (f : A → B)
    (x : A) :
    graphLimit (graph (fun a => (f a).val)) x.val (f x).val ↔ ContinuousAt f x :=
  (JointGeometry.GEO13.graphLimit_continuousAt_iff (fun a => (f a).val) x).trans
    IsInducing.subtypeVal.continuousAt_iff.symm

/-- Conditions on an ambient graph, including continuity in both directions. -/
private def GoodGraph {n k : ℕ} (D A : Set (Fin n → F))
    (P B : Fin k → Set (Fin n → F)) (R : Set ((Fin n ⊕ Fin n) → F)) : Prop :=
  (∀ x y, Sum.elim x y ∈ R → x ∈ D ∧ y ∈ A) ∧
  (∀ x ∈ D, ∃! y, Sum.elim x y ∈ R) ∧
  (∀ y ∈ A, ∃! x, Sum.elim x y ∈ R) ∧
  ∀ x y, Sum.elim x y ∈ R →
    (∀ i, x ∈ P i ↔ y ∈ B i) ∧ graphLimit R x y ∧ graphLimit (swapGraph R) y x

private theorem goodGraph_iff {n k : ℕ} {D A : Set (Fin n → F)}
    {P B : Fin k → Set (Fin n → F)} {R : Set ((Fin n ⊕ Fin n) → F)}
    (hB : ∀ i, B i ⊆ A) :
    GoodGraph D A P B R ↔
      ∃ h : CoordinateHomeomorph D A, R = graph (fun x => (h x).val) ∧
        ∀ i, (fun x : D => (h x).val) '' (Subtype.val ⁻¹' P i) = B i := by
  classical
  constructor
  · rintro ⟨hdom, hfun, hinv, hprop⟩
    let f (x : D) : A :=
      ⟨(hfun x.val x.property).choose, (hdom _ _ (hfun _ x.property).choose_spec.1).2⟩
    let g (y : A) : D :=
      ⟨(hinv y.val y.property).choose, (hdom _ _ (hinv _ y.property).choose_spec.1).1⟩
    have hf (x : D) : Sum.elim x.val (f x).val ∈ R := (hfun _ x.property).choose_spec.1
    have hg (y : A) : Sum.elim (g y).val y.val ∈ R := (hinv _ y.property).choose_spec.1
    have hfx (x : D) {y : Fin n → F} (hy : Sum.elim x.val y ∈ R) : y = (f x).val :=
      (hfun _ x.property).choose_spec.2 _ hy
    have hgy (y : A) {x : Fin n → F} (hx : Sum.elim x y.val ∈ R) : x = (g y).val :=
      (hinv _ y.property).choose_spec.2 _ hx
    have hfg (y : A) : f (g y) = y := Subtype.ext ((hfx _ (hg y)).symm)
    have hgf (x : D) : g (f x) = x := Subtype.ext ((hgy _ (hf x)).symm)
    have hr : R = graph (fun x => (f x).val) := by
      ext z
      rw [← Sum.elim_comp_inl_inr z, mem_graph]
      exact ⟨fun hz => ⟨⟨_, (hdom _ _ hz).1⟩, rfl, (hfx _ hz).symm⟩,
        fun ⟨a, ha, hb⟩ => ha ▸ hb ▸ hf a⟩
    have hs : swapGraph R = graph (fun y => (g y).val) := by
      ext z
      rw [← Sum.elim_comp_inl_inr z, mem_graph]
      change Sum.elim (z ∘ Sum.inr) (z ∘ Sum.inl) ∈ R ↔ _
      exact ⟨fun hz => ⟨⟨_, (hdom _ _ hz).2⟩, rfl, (hgy _ hz).symm⟩,
        fun ⟨a, ha, hb⟩ => ha ▸ hb ▸ hg a⟩
    let h : CoordinateHomeomorph D A :=
      { toEquiv := ⟨f, g, hgf, hfg⟩
        continuous_toFun := continuous_iff_continuousAt.mpr fun x =>
          (graphLimit_of_graph f x).mp (hr ▸ (hprop _ _ (hf x)).2.1)
        continuous_invFun := continuous_iff_continuousAt.mpr fun y =>
          (graphLimit_of_graph g y).mp (hs ▸ (hprop _ _ (hg y)).2.2) }
    refine ⟨h, hr, fun i => ?_⟩
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ((hprop _ _ (hf x)).1 i).mp hx
    · intro hy
      let a : A := ⟨y, hB i hy⟩
      exact ⟨g a, ((hprop _ _ (hg a)).1 i).mpr hy, congrArg Subtype.val (hfg a)⟩
  · rintro ⟨h, rfl, hm⟩
    let f : D → Fin n → F := fun x => (h x).val
    have hs : swapGraph (graph f) = graph (fun y : A => (h.symm y).val) := by
      ext z
      rw [← Sum.elim_comp_inl_inr z, mem_graph]
      change Sum.elim (z ∘ Sum.inr) (z ∘ Sum.inl) ∈ graph f ↔ _
      rw [mem_graph]
      constructor
      · rintro ⟨x, hx, hy⟩
        exact ⟨h x, hy, by simpa using hx⟩
      · rintro ⟨y, hy, hx⟩
        exact ⟨h.symm y, hx, by simpa [f] using hy⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x y hz
      obtain ⟨a, rfl, rfl⟩ := (mem_graph f x y).mp hz
      exact ⟨a.property, (h a).property⟩
    · intro x hx
      let a : D := ⟨x, hx⟩
      refine ⟨f a, (mem_graph f _ _).mpr ⟨a, rfl, rfl⟩, ?_⟩
      intro y hy
      obtain ⟨b, hb, rfl⟩ := (mem_graph f _ _).mp hy
      exact congrArg f (Subtype.ext hb)
    · intro y hy
      let a : A := ⟨y, hy⟩
      refine ⟨(h.symm a).val, (mem_graph f _ _).mpr ⟨h.symm a, rfl, by simp [f, a]⟩, ?_⟩
      intro x hx
      obtain ⟨b, rfl, hb⟩ := (mem_graph f _ _).mp hx
      have he : h b = a := Subtype.ext hb
      simpa using congrArg (fun p => (h.symm p).val) he
    · intro x y hz
      obtain ⟨a, rfl, rfl⟩ := (mem_graph f x y).mp hz
      refine ⟨fun i => ?_, (graphLimit_of_graph h a).mpr h.continuous.continuousAt, ?_⟩
      · rw [← hm i]
        exact ⟨fun ha => ⟨a, ha, rfl⟩, fun ⟨c, hc, he⟩ =>
          (h.injective (Subtype.ext he)) ▸ hc⟩
      · rw [hs]
        simpa [f] using (graphLimit_of_graph h.symm (h a)).mpr h.symm.continuous.continuousAt


private def swapFormula {L : Language} {α : Type*} {n : ℕ}
    (R : L.Formula (α ⊕ (Fin n ⊕ Fin n))) :=
  R.relabel (Sum.map id (Equiv.sumComm (Fin n) (Fin n)))

private theorem realize_swapFormula {L : Language} [L.Structure F] {α : Type*}
    {n : ℕ} (R : L.Formula (α ⊕ (Fin n ⊕ Fin n))) (p : α → F)
    (z : (Fin n ⊕ Fin n) → F) :
    (swapFormula R).Realize (Sum.elim p z) ↔
      R.Realize (Sum.elim p (Sum.elim (z ∘ Sum.inr) (z ∘ Sum.inl))) := by
  rw [swapFormula, Formula.realize_relabel]
  exact iff_of_eq (congrArg R.Realize (funext fun a => by
    rcases a with a | (a | a) <;> rfl))

private def graphLimitFormula {L : Language} (inc : orderedRingLanguage →ᴸ L)
    {α : Type*} {n : ℕ} (R : L.Formula (α ⊕ (Fin n ⊕ Fin n))) :
    L.Formula (α ⊕ (Fin n ⊕ Fin n)) :=
  let x := Sum.inl ∘ Sum.inl ∘ Sum.inr ∘ (Sum.inl : Fin n → Fin n ⊕ Fin n)
  let y := Sum.inl ∘ Sum.inr ∘ (Sum.inr : Fin n → Fin n ⊕ Fin n)
  let lo : Fin n → Fin n ⊕ Fin n := Sum.inl
  let hi : Fin n → Fin n ⊕ Fin n := Sum.inr
  let A : (Fin n ⊕ Fin n) → (((α ⊕ (Fin n ⊕ Fin n)) ⊕
    (Fin n ⊕ Fin n)) ⊕ (Fin n ⊕ Fin n)) := Sum.inr
  let B : (Fin n ⊕ Fin n) → ((α ⊕ (Fin n ⊕ Fin n)) ⊕ (Fin n ⊕ Fin n)) := Sum.inr
  let test :
      L.Formula ((((α ⊕ (Fin n ⊕ Fin n)) ⊕ (Fin n ⊕ Fin n)) ⊕
        (Fin n ⊕ Fin n)) ⊕ (Fin n ⊕ Fin n)) :=
    (R.relabel (Sum.elim (Sum.inl ∘ Sum.inl ∘ Sum.inl ∘ Sum.inl) Sum.inr)).imp
      ((boxFormula inc (Sum.inl ∘ A ∘ lo) (Sum.inl ∘ A ∘ hi) (Sum.inr ∘ lo)).imp
        (boxFormula inc (Sum.inl ∘ Sum.inl ∘ B ∘ lo)
          (Sum.inl ∘ Sum.inl ∘ B ∘ hi) (Sum.inr ∘ hi)))
  ((boxFormula inc (B ∘ lo) (B ∘ hi) y).imp
    ((boxFormula inc (A ∘ lo) (A ∘ hi) x ⊓
      test.iAlls (Fin n ⊕ Fin n)).iExs (Fin n ⊕ Fin n))).iAlls (Fin n ⊕ Fin n)

private theorem realize_graphLimitFormula (E : Expansion.{u,v,w} F)
    {α : Type*} {n : ℕ} (R : E.language.Formula (α ⊕ (Fin n ⊕ Fin n)))
    (p : α → F) (z : (Fin n ⊕ Fin n) → F) :
    letI := E.interpretation
    (graphLimitFormula E.inclusion R).Realize (Sum.elim p z) ↔
      graphLimit {q | R.Realize (Sum.elim p q)} (z ∘ Sum.inl) (z ∘ Sum.inr) := by
  letI := E.interpretation
  rw [graphLimit_iff_boxes]
  simp only [graphLimitFormula, Formula.realize_iAlls, Formula.realize_iExs,
    Formula.realize_inf, Formula.realize_imp, realize_box, Formula.realize_relabel,
    Sum.comp_elim, mem_ofPred_eq]
  rfl

private def goodGraphFormula {L : Language} (inc : orderedRingLanguage →ᴸ L)
    {α : Type*} {n k : ℕ} (D A : L.Formula (α ⊕ Fin n))
    (P B : Fin k → L.Formula (α ⊕ Fin n)) (R : L.Formula (α ⊕ (Fin n ⊕ Fin n))) :
    L.Formula α :=
  let atLeft := fun φ : L.Formula (α ⊕ Fin n) => φ.relabel (Sum.map id Sum.inl)
  let atRight := fun φ : L.Formula (α ⊕ Fin n) => φ.relabel (Sum.map id Sum.inr)
  let unpair := Equiv.sumAssoc α (Fin n) (Fin n)
  let total := fun (S : L.Formula (α ⊕ Fin n)) (G : L.Formula (α ⊕ (Fin n ⊕ Fin n))) =>
    (S.imp ((G.relabel unpair.symm).iExsUnique (Fin n))).iAlls (Fin n)
  (R.imp (atLeft D ⊓ atRight A)).iAlls (Fin n ⊕ Fin n) ⊓
    (total D R ⊓ (total A (swapFormula R) ⊓
      (R.imp (Formula.iInf (fun i => (atLeft (P i)).iff (atRight (B i))) ⊓
        (graphLimitFormula inc R ⊓ (graphLimitFormula inc (swapFormula R)).relabel
          (Sum.map id (Equiv.sumComm (Fin n) (Fin n)))))).iAlls (Fin n ⊕ Fin n)))

private theorem sumAssoc_assignment {α β γ M : Type*} (p : α → M)
    (x : β → M) (y : γ → M) :
    Sum.elim (Sum.elim p x) y ∘ (Equiv.sumAssoc α β γ).symm =
      Sum.elim p (Sum.elim x y) := by
  funext a
  rcases a with a | (a | a) <;> rfl

private theorem forall_pair_assignment {α β M : Type*} {P : (α ⊕ β → M) → Prop} :
    (∀ z, P z) ↔ (∀ x y, P (Sum.elim x y)) :=
  ⟨fun h _ _ => h _, fun h z => Sum.elim_comp_inl_inr z ▸ h (z ∘ Sum.inl) (z ∘ Sum.inr)⟩

private theorem realize_goodGraphFormula (E : Expansion.{u,v,w} F)
    {α : Type*} {n k : ℕ} (D A : E.language.Formula (α ⊕ Fin n))
    (P B : Fin k → E.language.Formula (α ⊕ Fin n))
    (R : E.language.Formula (α ⊕ (Fin n ⊕ Fin n))) (p : α → F) :
    letI := E.interpretation
    (goodGraphFormula E.inclusion D A P B R).Realize p ↔
      GoodGraph {x | D.Realize (Sum.elim p x)} {x | A.Realize (Sum.elim p x)}
        (fun i => {x | (P i).Realize (Sum.elim p x)})
        (fun i => {x | (B i).Realize (Sum.elim p x)})
        {z | R.Realize (Sum.elim p z)} := by
  letI := E.interpretation
  simp only [goodGraphFormula, Formula.realize_inf, Formula.realize_iAlls, Formula.realize_imp,
    Formula.realize_iExsUnique, Formula.realize_iInf, Formula.realize_iff,
    Formula.realize_relabel, Sum.elim_comp_map, Function.comp_id, sumAssoc_assignment,
    realize_graphLimitFormula, realize_swapFormula, GoodGraph,
    mem_ofPred_eq, Sum.elim_comp_inl, Sum.elim_comp_inr]
  have hswap : {q | R.Realize (Sum.elim p (Sum.elim (q ∘ Sum.inr) (q ∘ Sum.inl)))} =
      swapGraph {q | R.Realize (Sum.elim p q)} := rfl
  rw [hswap]
  rw [forall_pair_assignment (P := fun z => R.Realize (Sum.elim p z) → _),
    forall_pair_assignment (P := fun z => R.Realize (Sum.elim p z) → _)]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
  exact Iff.rfl

open Specs.JointGeometry.GEO13_ElementaryExpansion (HasOMinimalReduct)
open JointGeometry.GEO13_ElementaryExpansion (expansion_compactness)

private theorem realize_namedFormula {L : Language.{v,w}} {α : Type*}
    {K : Type*} {C : Type*} [L.Structure K] [L[[C]].Structure K]
    [(L.lhomWithConstants C).IsExpansionOn K] (φ : L.Formula (C ⊕ α)) (b : α → K) :
    Formula.Realize (BoundedFormula.constantsVarsEquiv.symm φ : L[[C]].Formula α) b ↔
      φ.Realize (Sum.elim (fun c => (L.con c : K)) b) := by
  simpa only [Formula.Realize, Equiv.apply_symm_apply] using
    (BoundedFormula.realize_constantsVarsEquiv
      (φ := BoundedFormula.constantsVarsEquiv.symm φ) (v := b) (xs := (default : Fin 0 → K))).symm

/-- If no finite set of formulas covers the base, one parameter tuple in an
o-minimal elementary extension avoids every formula in the family. -/
private theorem exists_avoiding_extension (E : Expansion.{u,v,w} F) (ho : IsOMinimal E)
    {ι : Type*} {m : ℕ} (φ : ι → E.language.Formula (F ⊕ Fin m))
    (h : ∀ S : Finset ι, ∃ b : Fin m → F,
      letI := E.interpretation
      ∀ i ∈ S, ¬ (φ i).Realize (Sum.elim id b)) :
    ∃ (K : Type (max u v w)) (s : E.language.Structure K)
      (e : @ElementaryEmbedding E.language F K E.interpretation s),
      HasOMinimalReduct E s ∧ ∃ b : Fin m → K,
        letI := s
        ∀ i, ¬ (φ i).Realize (Sum.elim e b) := by
  classical
  letI := E.interpretation
  let L := E.language
  let j := (L[[F]]).lhomWithConstants (Fin m)
  let Δ := j.onTheory (L.elementaryDiagram F)
  let σ (i : ι) : L[[F]][[Fin m]].Sentence :=
    Formula.equivSentence (BoundedFormula.constantsVarsEquiv.symm (φ i)).not
  let T := Set.range σ
  have hfin (U : Finset L[[F]][[Fin m]].Sentence) (hU : (U : L[[F]][[Fin m]].Theory) ⊆ T) :
      (Δ ∪ (U : L[[F]][[Fin m]].Theory)).IsSatisfiable := by
    have hU' : (U : Set _) ⊆ σ '' Set.univ := by
      rwa [Set.image_univ]
    obtain ⟨S, _, hS, hSU⟩ := U.finite_toSet.exists_subset_finite_image_eq hU'
    obtain ⟨b, hb⟩ := h hS.toFinset
    letI := constantsOn.structure b
    haveI hmodel : F ⊨ Δ ∪ (U : L[[F]][[Fin m]].Theory) := by
      refine (Theory.model_iff _).2 ?_
      intro τ hτ
      rcases hτ with hτ | hτ
      · obtain ⟨ψ, hψ, rfl⟩ := hτ
        exact (j.realize_onFormula ψ (v := default)).mpr (L[[F]].mem_completeTheory.mp hψ)
      · have hτ' : τ ∈ σ '' S := hSU.symm ▸ hτ
        obtain ⟨i, hi, rfl⟩ := hτ'
        change (Formula.equivSentence _).Realize F
        rw [Formula.realize_equivSentence, Formula.realize_not, realize_namedFormula]
        exact hb i (hS.mem_toFinset.mpr hi)
    exact Theory.Model.isSatisfiable F
  obtain ⟨M, _, hOM⟩ := expansion_compactness E ho T hfin
  letI := j.reduct M
  let s := (L.lhomWithConstants F).reduct M
  letI := s
  letI : (L.lhomWithConstants F).IsExpansionOn M := LHom.isExpansionOn_reduct _ _
  letI : j.IsExpansionOn M := LHom.isExpansionOn_reduct _ _
  haveI : M ⊨ L.elementaryDiagram F :=
    (j.onTheory_model _).mp (M.is_model.mono Set.subset_union_left)
  let e : F ↪ₑ[L] M := ElementaryEmbedding.ofModelsElementaryDiagram _ _ _
  refine ⟨M, s, e, hOM, fun i => L[[F]].con i, fun i => ?_⟩
  have hσ := M.is_model.realize_of_mem (σ i) (Set.mem_union_right _ (Set.mem_range_self i))
  change (Formula.equivSentence _).Realize M at hσ
  rw [Formula.realize_equivSentence, Formula.realize_not, realize_namedFormula] at hσ
  exact hσ

open scoped BigOperators
open private termLeFormula realize_termLe from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_ElementaryExpansion

private abbrev ringInc : Language.ring →ᴸ orderedRingLanguage :=
  Language.LHom.sumInl

private def ringSum {α ι : Type*} [Fintype ι] (f : ι → Language.ring.Term α) :
    Language.ring.Term α :=
  (Finset.univ.toList.map f).foldr (· + ·) 0

private theorem realize_ringSum {α ι : Type*} [Fintype ι]
    (f : ι → Language.ring.Term α) (a : α → F) :
    letI := (FirstOrder.Ring.compatibleRingOfRing F).toStructure
    (ringSum f).realize a = ∑ i, (f i).realize a := by
  letI := FirstOrder.Ring.compatibleRingOfRing F
  have aux (l : List (Language.ring.Term α)) :
      (l.foldr (· + ·) 0).realize a = (l.map (Term.realize a)).sum := by
    induction l with
    | nil => simp [FirstOrder.Ring.realize_zero]
    | cons t l ih => simp [FirstOrder.Ring.realize_add, ih]
  rw [ringSum, aux, List.map_map, Finset.sum_map_toList]
  rfl

private theorem realize_ringTerm (E : Expansion.{u,v,w} F) {α : Type*}
    (t : Language.ring.Term α) (p : α → F) :
    letI := E.interpretation
    letI := (FirstOrder.Ring.compatibleRingOfRing F).toStructure
    (E.inclusion.onTerm (ringInc.onTerm t)).realize p = t.realize p := by
  letI := E.interpretation
  letI := orderedRingStructure F
  letI := E.preserves
  letI := FirstOrder.Ring.compatibleRingOfRing F
  rw [E.inclusion.realize_onTerm, ringInc.realize_onTerm]

private def weightsFormula {L : Language} (inc : orderedRingLanguage →ᴸ L)
    {α ι : Type*} [Fintype ι] {n : ℕ} (v : ι → Fin n → α) (x : Fin n → α)
    (q : ι → α) : L.Formula α :=
  let t := fun s : Language.ring.Term α => inc.onTerm (ringInc.onTerm s)
  let w := fun i => (Term.var (q i) : Language.ring.Term α)
  (t (ringSum w)).equal (t 1) ⊓
    Formula.iInf fun j =>
      (t (ringSum fun i => w i * Term.var (v i j))).equal (Term.var (x j))

private theorem realize_weightsFormula (E : Expansion.{u,v,w} F)
    {α ι : Type*} [Fintype ι] {n : ℕ} (v : ι → Fin n → α) (x : Fin n → α)
    (q : ι → α) (p : α → F) :
    letI := E.interpretation
    (weightsFormula E.inclusion v x q).Realize p ↔
      (∑ i, p (q i)) = 1 ∧ (∑ i, p (q i) • (p ∘ v i)) = p ∘ x := by
  letI := E.interpretation
  letI := FirstOrder.Ring.compatibleRingOfRing F
  simp only [weightsFormula, Formula.realize_inf, Formula.realize_iInf, Formula.realize_equal,
    realize_ringTerm, realize_ringSum, FirstOrder.Ring.realize_mul, FirstOrder.Ring.realize_one,
    Term.realize_var, funext_iff, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply]

/-- A closed or open simplex described using a finite tuple of weights. -/
private def simplexFormula {L : Language} (inc : orderedRingLanguage →ᴸ L)
    {α ι : Type*} [Fintype ι] {n : ℕ} (strict : Bool)
    (v : ι → Fin n → α) (x : Fin n → α) : L.Formula α :=
  let zero := inc.onTerm (ringInc.onTerm (0 : Language.ring.Term (α ⊕ ι)))
  let nonneg := Formula.iInf fun i : ι =>
    if strict then (termLeFormula inc (Term.var (Sum.inr i)) zero).not
    else termLeFormula inc zero (Term.var (Sum.inr i))
  (nonneg ⊓ weightsFormula inc (fun j => Sum.inl ∘ v j) (Sum.inl ∘ x) Sum.inr).iExs ι

private theorem realize_simplexFormula (E : Expansion.{u,v,w} F)
    {α ι : Type*} [Fintype ι] {n : ℕ} (strict : Bool)
    (v : ι → Fin n → α) (x : Fin n → α) (p : α → F) :
    letI := E.interpretation
    (simplexFormula E.inclusion strict v x).Realize p ↔
      ∃ q : ι → F, (∀ i, if strict then 0 < q i else 0 ≤ q i) ∧
        (∑ i, q i) = 1 ∧ (∑ i, q i • (p ∘ v i)) = p ∘ x := by
  letI := E.interpretation
  letI := FirstOrder.Ring.compatibleRingOfRing F
  cases strict <;>
    simp only [simplexFormula, Bool.false_eq_true, ↓reduceIte, Formula.realize_iExs,
      Formula.realize_inf, Formula.realize_iInf, Formula.realize_not, realize_weightsFormula,
      realize_termLe, realize_ringTerm, FirstOrder.Ring.realize_zero, Term.realize_var,
      Sum.elim_inr, not_le] <;> rfl

section Extension

universe z

variable {K : Type z} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K]
variable (E : Expansion.{u,v,w} F) (G : Expansion.{z,v,w} K)
variable (hL : G.language = E.language) (hi : hL ▸ G.inclusion = E.inclusion)

include hi in
private theorem elementary_map_ringTerm
    (e : @ElementaryEmbedding E.language F K E.interpretation (hL ▸ G.interpretation))
    {α : Type*} (t : Language.ring.Term α) (p : α → F) :
    letI := (FirstOrder.Ring.compatibleRingOfRing F).toStructure
    letI := (FirstOrder.Ring.compatibleRingOfRing K).toStructure
    t.realize (e ∘ p) = e (t.realize p) := by
  cases G with
  | mk L s inc hfn hrel hpres =>
    change L = E.language at hL
    subst L
    change inc = E.inclusion at hi
    subst inc
    let G : Expansion.{z,v,w} K :=
      ⟨E.language, s, E.inclusion, hfn, hrel, hpres⟩
    letI := E.interpretation
    letI := s
    rw [← realize_ringTerm E, ← realize_ringTerm G, HomClass.realize_term]

private def elementaryRingHom
    (e : @ElementaryEmbedding E.language F K E.interpretation (hL ▸ G.interpretation)) :
    F →+* K where
  toFun := e
  map_zero' := by
    letI := FirstOrder.Ring.compatibleRingOfRing F
    letI := FirstOrder.Ring.compatibleRingOfRing K
    simpa only [FirstOrder.Ring.realize_zero] using
      (elementary_map_ringTerm E G hL hi e (0 : Language.ring.Term Empty)
        (Empty.elim : Empty → F)).symm
  map_one' := by
    letI := FirstOrder.Ring.compatibleRingOfRing F
    letI := FirstOrder.Ring.compatibleRingOfRing K
    simpa only [FirstOrder.Ring.realize_one] using
      (elementary_map_ringTerm E G hL hi e (1 : Language.ring.Term Empty)
        (Empty.elim : Empty → F)).symm
  map_add' a b := by
    letI := FirstOrder.Ring.compatibleRingOfRing F
    letI := FirstOrder.Ring.compatibleRingOfRing K
    exact (elementary_map_ringTerm E G hL hi e
        (Term.var (0 : Fin 2) + Term.var 1) ![a,b]).symm
  map_mul' a b := by
    letI := FirstOrder.Ring.compatibleRingOfRing F
    letI := FirstOrder.Ring.compatibleRingOfRing K
    exact (elementary_map_ringTerm E G hL hi e
        (Term.var (0 : Fin 2) * Term.var 1) ![a,b]).symm

end Extension

private def rationalPoint (F : Type*) [Field F] [CharZero F] (n : ℕ) :
    (Fin n → ℚ) ↪ (Fin n → F) :=
  ⟨fun x j => x j, fun _ _ h => funext fun j => Rat.cast_injective (congrFun h j)⟩

private abbrev rationalFace (F : Type*) [Field F] [CharZero F] (n : ℕ) :=
  Finset.mapEmbedding (rationalPoint F n)

private def rationalFaceFormula (E : Expansion.{u,v,w} F) {α : Type*}
    {n : ℕ} (strict : Bool) (S : Finset (Fin n → ℚ))
    (c : F → α) (x : Fin n → α) : E.language.Formula α :=
  simplexFormula E.inclusion strict (fun s : S => fun j => c (s.val j)) x

private theorem simplex_member_iff {V : Type*} [AddCommGroup V] [Module F V]
    {s : Finset V} {x : V} (positive : F → Prop) :
    (∃ q : V → F, (∀ i ∈ s, positive (q i)) ∧
      (∑ i ∈ s, q i) = 1 ∧ (∑ i ∈ s, q i • i) = x) ↔
    ∃ q : s → F, (∀ i, positive (q i)) ∧
      (∑ i, q i) = 1 ∧ (∑ i, q i • i.val) = x := by
  classical
  constructor
  · rintro ⟨q, hp, hsum, hx⟩
    exact ⟨q ∘ Subtype.val, fun i => hp i.val i.property,
      by simpa only [Function.comp_apply, Finset.sum_coe_sort] using hsum,
      (Finset.sum_finset_coe (fun j : V => q j • j) s).trans hx⟩
  · rintro ⟨q, hp, hsum, hx⟩
    let r (i : V) := if h : i ∈ s then q ⟨i,h⟩ else 0
    have hr (i : s) : r i.val = q i := dite_eq_left i.property
    refine ⟨r, fun i hi => (hr ⟨i,hi⟩).symm ▸ hp ⟨i,hi⟩, ?_, ?_⟩
    · rw [← Finset.sum_coe_sort]
      simpa only [hr] using hsum
    · rw [← Finset.sum_coe_sort]
      simpa only [hr] using hx

private theorem realize_rationalFaceFormula
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K]
    (E : Expansion.{u,v,w} F) (G : Expansion K)
    (hL : G.language = E.language) (hi : hL ▸ G.inclusion = E.inclusion)
    (e : @ElementaryEmbedding E.language F K E.interpretation (hL ▸ G.interpretation))
    {α : Type*} {n : ℕ} (strict : Bool) (S : Finset (Fin n → ℚ))
    (c : F → α) (x : Fin n → α) (p : α → K) (hp : ∀ t, p (c t) = e t) :
    letI : E.language.Structure K := hL ▸ G.interpretation
    (rationalFaceFormula E strict S c x).Realize p ↔
      if strict then p ∘ x ∈ openSimplex (rationalFace K n S)
      else p ∘ x ∈ convexHull K (↑(rationalFace K n S) : Set (Fin n → K)) := by
  classical
  cases G with
  | mk L s inc hfn hrel hpres =>
    change L = E.language at hL
    subst L
    change inc = E.inclusion at hi
    subst inc
    let G : Expansion K := ⟨E.language, s, E.inclusion, hfn, hrel, hpres⟩
    letI := s
    rw [rationalFaceFormula, realize_simplexFormula G]
    have hr (i : S) : p ∘ (fun j => c (i.val j)) = rationalPoint K n i.val := by
      funext j
      change p (c (i.val j : F)) = (i.val j : K)
      rw [hp]
      exact map_ratCast (elementaryRingHom E G rfl rfl e) (i.val j)
    simp only [hr]
    let eqv : S ≃ (rationalFace K n S) := Finset.equivMap (rationalPoint K n) S
    have equivWeights (positive : K → Prop) :
        (∃ q : S → K, (∀ i, positive (q i)) ∧
          (∑ i, q i) = 1 ∧ (∑ i, q i • rationalPoint K n i.val) = p ∘ x) ↔
        ∃ q : (rationalFace K n S) → K, (∀ i, positive (q i)) ∧
          (∑ i, q i) = 1 ∧ (∑ i, q i • i.val) = p ∘ x := by
      constructor
      · rintro ⟨q, hpos, hsum, hpt⟩
        refine ⟨q ∘ eqv.symm, fun i => hpos (eqv.symm i), ?_, ?_⟩
        · rw [← eqv.sum_comp]
          simpa only [Function.comp_apply, Equiv.symm_apply_apply] using hsum
        · rw [← eqv.sum_comp]
          simp only [Function.comp_apply, Equiv.symm_apply_apply]
          exact hpt
      · rintro ⟨q, hpos, hsum, hpt⟩
        refine ⟨q ∘ eqv, fun i => hpos (eqv i), ?_, ?_⟩
        · exact (eqv.sum_comp q).trans hsum
        · rw [← eqv.sum_comp] at hpt
          exact hpt
    cases strict
    · simp only [Bool.false_eq_true, ↓reduceIte, Finset.mem_convexHull']
      exact (equivWeights fun y => 0 ≤ y).trans (simplex_member_iff _).symm
    · change _ ↔ p ∘ x ∈ openSimplex _
      exact (equivWeights fun y => 0 < y).trans (simplex_member_iff _).symm

private abbrev castFaces (F : Type*) [Field F] [CharZero F] {n : ℕ}
    (S : Set (Finset (Fin n → ℚ))) : Set (Finset (Fin n → F)) :=
  rationalFace F n '' S

private theorem complex_faces_in_range {n : ℕ} (C : FiniteSimplicialComplex F n)
    (hC : C.HasRationalVertices) : C.faces ⊆ range (rationalFace F n) := by
  classical
  intro t ht
  have hv (x : Fin n → F) (hx : x ∈ t) : x ∈ range (rationalPoint F n) := by
    have hx' : x ∈ C.toSimplicialComplex.vertices := by
      rw [Geometry.SimplicialComplex.vertices_eq]
      exact mem_iUnion₂.mpr ⟨t, ht, hx⟩
    choose q hq using hC x hx'
    exact ⟨q, funext hq⟩
  refine ⟨t.preimage (rationalPoint F n) (rationalPoint F n).injective.injOn, ?_⟩
  apply Finset.ext
  intro x
  change x ∈ Finset.map _ _ ↔ x ∈ t
  rw [Finset.mem_map]
  exact ⟨fun ⟨q, hq, he⟩ => he ▸ Finset.mem_preimage.mp hq, fun hx => by
    obtain ⟨q, rfl⟩ := hv x hx
    exact ⟨q, Finset.mem_preimage.mpr hx, rfl⟩⟩

section Transfer

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K]
variable (E : Expansion.{u,v,w} F) (G : Expansion K)
variable (hL : G.language = E.language) (hi : hL ▸ G.inclusion = E.inclusion)
variable (e : @ElementaryEmbedding E.language F K E.interpretation (hL ▸ G.interpretation))

include hi in
private theorem rationalHull_transfer {n : ℕ} (s : Finset (Fin n → ℚ)) (x : Fin n → F) :
    x ∈ convexHull F (↑(rationalFace F n s) : Set (Fin n → F)) ↔
      e ∘ x ∈ convexHull K (↑(rationalFace K n s) : Set (Fin n → K)) := by
  letI := E.interpretation
  letI : E.language.Structure K := hL ▸ G.interpretation
  let φ := rationalFaceFormula E false s Sum.inl (Sum.inr : Fin n → F ⊕ Fin n)
  have h₁ := realize_rationalFaceFormula E E rfl rfl (ElementaryEmbedding.refl E.language F)
    false s Sum.inl Sum.inr (Sum.elim id x) (fun _ => rfl)
  have h₂ := realize_rationalFaceFormula E G hL hi e
    false s Sum.inl Sum.inr (e ∘ Sum.elim id x) (fun _ => rfl)
  exact h₁.symm.trans ((e.map_formula φ _).symm.trans h₂)

include hi e in
private theorem rationalIndependent_descend {n : ℕ} (s : Finset (Fin n → ℚ))
    (hK : AffineIndependent K
      (Subtype.val : (rationalFace K n s) → (Fin n → K))) :
    AffineIndependent F (Subtype.val : (rationalFace F n s) → (Fin n → F)) := by
  apply (affineIndependent_equiv (Finset.equivMap (rationalPoint F n) s)).mp
  have hK' := (affineIndependent_equiv (Finset.equivMap (rationalPoint K n) s)).mpr hK
  change AffineIndependent K (fun i : s => rationalPoint K n i.val) at hK'
  change AffineIndependent F (fun i : s => rationalPoint F n i.val)
  rw [affineIndependent_iff_eq_of_fintype_affineCombination_eq] at hK' ⊢
  intro a b ha hb hab
  rw [Finset.affineCombination_eq_linear_combination _ _ _ ha,
    Finset.affineCombination_eq_linear_combination _ _ _ hb] at hab
  let f := elementaryRingHom E G hL hi e
  have ha' : ∑ i, (f ∘ a) i = 1 := by simp only [Function.comp_apply, ← map_sum, ha, map_one]
  have hb' : ∑ i, (f ∘ b) i = 1 := by simp only [Function.comp_apply, ← map_sum, hb, map_one]
  have hh := hK' (f ∘ a) (f ∘ b) ha' hb'
  rw [Finset.affineCombination_eq_linear_combination _ _ _ ha',
    Finset.affineCombination_eq_linear_combination _ _ _ hb'] at hh
  apply f.injective.comp_left
  apply hh
  funext j
  have h := congrArg (fun v : Fin n → F => f (v j)) hab
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul,
    Function.comp_apply] at h ⊢
  change (∑ i : s, f (a i) * f (↑(i.val j) : F)) =
    ∑ i : s, f (b i) * f (↑(i.val j) : F) at h
  change (∑ i : s, f (a i) * (↑(i.val j) : K)) =
    ∑ i : s, f (b i) * (↑(i.val j) : K)
  simpa only [map_ratCast] using h

include hi in
/-- Rebuild an extension complex over the ground field from its rational faces. -/
private def descendComplex {n : ℕ} (C : FiniteSimplicialComplex K n)
    (S : Set (Finset (Fin n → ℚ))) (hS : castFaces K S = C.faces) :
    FiniteSimplicialComplex F n where
  faces := castFaces F S
  finite_faces := by
    have hfin : (castFaces K S).Finite := hS.symm ▸ C.finite_faces
    exact (hfin.of_finite_image (rationalFace K n).injective.injOn).image _
  isRelLowerSet_faces := by
    rintro _ ⟨s, hs, rfl⟩
    have hsK : rationalFace K n s ∈ C.faces := hS ▸ mem_image_of_mem _ hs
    have hsne := C.toSimplicialComplex.nonempty_of_mem_faces hsK
    refine ⟨?_, ?_⟩
    · obtain ⟨x, hx⟩ := hsne
      obtain ⟨q, hq, _⟩ := Finset.mem_map.mp hx
      exact (show s.Nonempty from ⟨q,hq⟩).map
    · intro t hts ht
      obtain ⟨tq, htq, rfl⟩ := Finset.subset_map_iff.mp hts
      have htqne : tq.Nonempty := by
        obtain ⟨x, hx⟩ := ht
        obtain ⟨q, hq, _⟩ := Finset.mem_map.mp hx
        exact ⟨q,hq⟩
      have htK := C.toSimplicialComplex.down_closed hsK (Finset.map_subset_map.mpr htq) htqne.map
      have htS : rationalFace K n tq ∈ castFaces K S := hS.symm ▸ htK
      obtain ⟨r, hr, he⟩ := htS
      exact ⟨tq, (rationalFace K n).injective he ▸ hr, rfl⟩
  indep := by
    rintro _ ⟨s, hs, rfl⟩
    have hsK : rationalFace K n s ∈ C.faces := hS ▸ mem_image_of_mem _ hs
    exact rationalIndependent_descend E G hL hi e s (C.toSimplicialComplex.indep hsK)
  inter_subset_convexHull := by
    classical
    rintro _ _ ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩ x ⟨hx, hy⟩
    have hsK : rationalFace K n s ∈ C.faces := hS ▸ mem_image_of_mem _ hs
    have htK : rationalFace K n t ∈ C.faces := hS ▸ mem_image_of_mem _ ht
    have h := C.toSimplicialComplex.inter_subset_convexHull hsK htK
      ⟨(rationalHull_transfer E G hL hi e s x).mp hx,
        (rationalHull_transfer E G hL hi e t x).mp hy⟩
    change e ∘ x ∈ convexHull K
      ((↑(s.map (rationalPoint K n)) : Set _) ∩ ↑(t.map (rationalPoint K n))) at h
    rw [← Finset.coe_inter, ← Finset.map_inter] at h
    have hx' := (rationalHull_transfer E G hL hi e (s ∩ t) x).mpr h
    change x ∈ convexHull F
      ((↑(s.map (rationalPoint F n)) : Set _) ∩ ↑(t.map (rationalPoint F n)))
    rw [← Finset.coe_inter, ← Finset.map_inter]
    exact hx'

end Transfer

open private nhds_openBox from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Definability
open private cubeFormula realize_cube from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_ElementaryExpansion

private def closedCubeAtFormula {L : Language} (inc : orderedRingLanguage →ᴸ L)
    {α : Type*} {n : ℕ} (A : L.Formula (α ⊕ Fin n)) : L.Formula α :=
  let lo := Sum.inr ∘ (Sum.inl : Fin n → Fin n ⊕ Fin n)
  let hi := Sum.inr ∘ (Sum.inr : Fin n → Fin n ⊕ Fin n)
  let around := boxFormula inc lo hi (Sum.inl ∘ Sum.inr)
  let hasPoint := ((boxFormula inc (Sum.inl ∘ lo) (Sum.inl ∘ hi) Sum.inr) ⊓
    A.relabel (Sum.elim (Sum.inl ∘ Sum.inl ∘ Sum.inl) Sum.inr)).iExs (Fin n)
  let inClosure := (around.imp hasPoint).iAlls (Fin n ⊕ Fin n)
  ((inClosure.imp A) ⊓ (A.imp (cubeFormula inc Sum.inr))).iAlls (Fin n)

private theorem realize_closedCubeAtFormula (E : Expansion.{u,v,w} F)
    {α : Type*} {n : ℕ} (A : E.language.Formula (α ⊕ Fin n)) (a : α → F) :
    letI := E.interpretation
    (closedCubeAtFormula E.inclusion A).Realize a ↔
      let X : Set (Fin n → F) := {x | A.Realize (Sum.elim a x)}
      IsClosed X ∧ ∀ x ∈ X, ∀ j, -(1 : F) ≤ x j ∧ x j ≤ 1 := by
  letI := E.interpretation
  simp only [closedCubeAtFormula, Formula.realize_iAlls, Formula.realize_inf,
    Formula.realize_imp, Formula.realize_iExs, Formula.realize_relabel, realize_box,
    realize_cube, Sum.comp_elim, Sum.elim_inr, Sum.elim_comp_inr, forall_and,
    ← closure_subset_iff_isClosed]
  apply and_congr_left_iff.mpr
  intro _
  change (∀ x, ((∀ B : Fin n ⊕ Fin n → F, x ∈ openBox (B ∘ Sum.inl) (B ∘ Sum.inr) →
    ∃ y ∈ openBox (B ∘ Sum.inl) (B ∘ Sum.inr), A.Realize (Sum.elim a y)) →
    A.Realize (Sum.elim a x))) ↔ closure {x | A.Realize (Sum.elim a x)} ⊆ _
  rw [Set.subset_def]
  apply forall_congr' fun x => ?_
  rw [mem_closure_iff_nhds_basis (nhds_openBox x)]
  simp only [mem_ofPred_eq, and_comm]

private theorem parameterFormula (E : Expansion.{u,v,w} F) {α : Type*}
    {A : Set (α → F)} (hA : Definable E A) :
    letI := E.interpretation
    ∃ φ : E.language.Formula (F ⊕ α), A = {x | φ.Realize (Sum.elim id x)} := by
  letI := E.interpretation
  obtain ⟨φ, he⟩ := Set.definable_iff_exists_formula_sum.mp hA
  refine ⟨φ.relabel (Sum.map Subtype.val id), ?_⟩
  rw [he]
  ext x
  simp only [mem_ofPred_eq, Formula.realize_relabel, Sum.elim_comp_map, Function.comp_id,
    Function.id_comp]

private theorem definable_formulaSection (E : Expansion.{u,v,w} F) {α β : Type*}
    (φ : E.language.Formula (α ⊕ β)) (p : α → F) :
    letI := E.interpretation
    Definable E {x | φ.Realize (Sum.elim p x)} := by
  letI := E.interpretation
  apply Set.definable_iff_exists_formula_sum.mpr
  refine ⟨φ.relabel (Sum.map (fun i => ⟨p i, trivial⟩) id), ?_⟩
  ext x
  simp only [mem_ofPred_eq, Formula.realize_relabel, Sum.elim_comp_map, Function.comp_id]
  rfl

private theorem finiteParameterFormula (E : Expansion.{u,v,w} F) {α : Type*}
    {A : Set (α → F)} (hA : Definable E A) :
    letI := E.interpretation
    ∃ (p : ℕ) (φ : E.language.Formula (Fin p ⊕ α)) (a : Fin p → F),
      A = {x | φ.Realize (Sum.elim a x)} := by
  letI := E.interpretation
  obtain ⟨C, _, hC⟩ := Set.definable_iff_finitely_definable.mp hA
  obtain ⟨φ, hφ⟩ := Set.definable_iff_exists_formula_sum.mp hC
  let e := Fintype.equivFin (C : Set F)
  refine ⟨_, φ.relabel (Sum.map e id), fun j => (e.symm j).val, ?_⟩
  rw [hφ]
  ext x
  simp only [mem_ofPred_eq, Formula.realize_relabel, Sum.elim_comp_map, Function.comp_id]
  exact iff_of_eq (congrArg φ.Realize (funext fun a => by
    cases a <;> simp [e]))

/-- The rational coordinates of the faces, used to interpret the same model in another field. -/
private structure EncodedTemplate (E : Expansion.{u,v,w} F) (m n k : ℕ) where
  template : ModelTemplate E m n k
  faces : Set (Finset (Fin n → ℚ))
  faceEq : castFaces F faces = template.complex.faces
  marks : Fin k → Set (Finset (Fin n → ℚ))
  marks_sub : ∀ i, marks i ⊆ faces
  markEq : ∀ i, castFaces F (marks i) = template.faces i

private def rationalUnionFormula (E : Expansion.{u,v,w} F) {α : Type*} {n : ℕ}
    (strict : Bool) (S : Set (Finset (Fin n → ℚ))) (hS : S.Finite)
    (c : F → α) (x : Fin n → α) : E.language.Formula α :=
  letI := hS.to_subtype
  Formula.iSup fun s : S => rationalFaceFormula E strict s.val c x

private theorem realize_rationalUnionFormula
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K]
    (E : Expansion.{u,v,w} F) (G : Expansion K)
    (hL : G.language = E.language) (hi : hL ▸ G.inclusion = E.inclusion)
    (e : @ElementaryEmbedding E.language F K E.interpretation (hL ▸ G.interpretation))
    {α : Type*} {n : ℕ} (strict : Bool) (S : Set (Finset (Fin n → ℚ))) (hS : S.Finite)
    (c : F → α) (x : Fin n → α) (p : α → K) (hp : ∀ t, p (c t) = e t) :
    letI : E.language.Structure K := hL ▸ G.interpretation
    (rationalUnionFormula E strict S hS c x).Realize p ↔
      ∃ t ∈ castFaces K S,
        if strict then p ∘ x ∈ openSimplex t else p ∘ x ∈ convexHull K (t : Set _) := by
  letI : E.language.Structure K := hL ▸ G.interpretation
  letI := hS.to_subtype
  simp only [rationalUnionFormula, Formula.realize_iSup,
    realize_rationalFaceFormula E G hL hi e _ _ _ _ p hp]
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨_, mem_image_of_mem _ s.property, hs⟩
  · rintro ⟨_, ⟨s, hs, rfl⟩, ht⟩
    exact ⟨⟨s, hs⟩, ht⟩

private theorem EncodedTemplate.finite_faces {E : Expansion.{u,v,w} F} {m n k : ℕ}
    (T : EncodedTemplate E m n k) : T.faces.Finite := by
  have hf : (castFaces F T.faces).Finite := T.faceEq.symm ▸ T.template.complex.finite_faces
  exact hf.of_finite_image (rationalFace F n).injective.injOn

private def witnessFormula {E : Expansion.{u,v,w} F} {m n k : ℕ}
    (A : E.language.Formula ((F ⊕ Fin m) ⊕ Fin n))
    (B : Fin k → E.language.Formula ((F ⊕ Fin m) ⊕ Fin n))
    (T : EncodedTemplate E m n k) : E.language.Formula ((F ⊕ Fin m) ⊕ Fin T.template.parameters) :=
  let c := Sum.inl ∘ Sum.inl ∘ Sum.inl
  let D := rationalUnionFormula E false T.faces T.finite_faces c Sum.inr
  let P := fun i => rationalUnionFormula E true (T.marks i) (T.finite_faces.subset (T.marks_sub i))
    c Sum.inr
  let lift := Sum.map Sum.inl (id : Fin n → Fin n)
  let R := T.template.formula.relabel
    (Sum.map (Sum.map Sum.inr id) (id : Fin n ⊕ Fin n → Fin n ⊕ Fin n))
  goodGraphFormula E.inclusion D (A.relabel lift) P (fun i => (B i).relabel lift) R

private def expansionWithField {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [IsRealClosed K] (E : Expansion.{u,v,w} F) (s : E.language.Structure K)
    (p : @LHom.IsExpansionOn _ _ E.inclusion K (orderedRingStructure K) s) : Expansion K :=
  ⟨E.language, s, E.inclusion, E.injectiveFunctions, E.injectiveRelations, p⟩

private theorem realize_witnessFormula
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K]
    (E : Expansion.{u,v,w} F) (s : E.language.Structure K)
    (pres : @LHom.IsExpansionOn _ _ E.inclusion K (orderedRingStructure K) s)
    (e : @ElementaryEmbedding E.language F K E.interpretation s)
    {m n k : ℕ} (A : E.language.Formula ((F ⊕ Fin m) ⊕ Fin n))
    (B : Fin k → E.language.Formula ((F ⊕ Fin m) ⊕ Fin n))
    (T : EncodedTemplate E m n k) (b : Fin m → K) (p : Fin T.template.parameters → K)
    (C : FiniteSimplicialComplex K n) (hC : castFaces K T.faces = C.faces) :
    letI := s
    (witnessFormula A B T).Realize (Sum.elim (Sum.elim e b) p) ↔
      GoodGraph C.realization {y | A.Realize (Sum.elim (Sum.elim e b) y)}
        (fun i => openFaceUnion (castFaces K (T.marks i)))
        (fun i => {y | (B i).Realize (Sum.elim (Sum.elim e b) y)})
        {z | T.template.formula.Realize (Sum.elim (Sum.elim b p) z)} := by
  letI := s
  let G := expansionWithField E s pres
  unfold witnessFormula
  refine (realize_goodGraphFormula G _ _ _ _ _ _).trans ?_
  let q := Sum.elim (Sum.elim e b) p
  let c : F → ((F ⊕ Fin m) ⊕ Fin T.template.parameters) ⊕ Fin n :=
    Sum.inl ∘ Sum.inl ∘ Sum.inl
  have hD :
      {x | (rationalUnionFormula E false T.faces T.finite_faces c Sum.inr).Realize
        (Sum.elim q x)} = C.realization := by
    ext x
    rw [show x ∈ C.realization ↔ ∃ t ∈ C.faces, x ∈ convexHull K (t : Set _) from
      Geometry.SimplicialComplex.mem_space_iff]
    refine (realize_rationalUnionFormula E G rfl rfl e false T.faces T.finite_faces c Sum.inr
      (Sum.elim q x) (fun _ => rfl)).trans ?_
    rw [hC]
    rfl
  have hP (i : Fin k) :
      {x | (rationalUnionFormula E true (T.marks i) (T.finite_faces.subset (T.marks_sub i))
        c Sum.inr).Realize (Sum.elim q x)} = openFaceUnion (castFaces K (T.marks i)) := by
    ext x
    rw [openFaceUnion, mem_iUnion₂]
    refine (realize_rationalUnionFormula E G rfl rfl e true (T.marks i)
      (T.finite_faces.subset (T.marks_sub i)) c Sum.inr (Sum.elim q x) (fun _ => rfl)).trans ?_
    constructor
    · rintro ⟨t, ht, hx⟩
      exact ⟨t, ht, hx⟩
    · rintro ⟨t, ht, hx⟩
      exact ⟨t, ht, hx⟩
  have hLift (H : E.language.Formula ((F ⊕ Fin m) ⊕ Fin n)) :
      {x | (H.relabel (Sum.map Sum.inl (id : Fin n → Fin n))).Realize (Sum.elim q x)} =
        {x | H.Realize (Sum.elim (Sum.elim e b) x)} := by
    ext x
    simp only [mem_ofPred_eq, Formula.realize_relabel, Sum.elim_comp_map, Function.comp_id]
    rfl
  have hR :
      {z | (T.template.formula.relabel (Sum.map (Sum.map Sum.inr id)
        (id : Fin n ⊕ Fin n → Fin n ⊕ Fin n))).Realize (Sum.elim q z)} =
        {z | T.template.formula.Realize (Sum.elim (Sum.elim b p) z)} := by
    ext z
    simp only [mem_ofPred_eq, Formula.realize_relabel, q, Sum.elim_comp_map,
      Function.comp_id, Sum.elim_comp_inr]
  have hp' := funext hP
  have hb' := funext (fun i : Fin k => hLift (B i))
  change GoodGraph
    {x | (rationalUnionFormula E false T.faces T.finite_faces c Sum.inr).Realize (Sum.elim q x)}
    {x | (A.relabel (Sum.map Sum.inl id)).Realize (Sum.elim q x)}
    (fun i => {x | (rationalUnionFormula E true (T.marks i)
      (T.finite_faces.subset (T.marks_sub i)) c Sum.inr).Realize (Sum.elim q x)})
    (fun i => {x | ((B i).relabel (Sum.map Sum.inl id)).Realize (Sum.elim q x)})
    {z | (T.template.formula.relabel
      (Sum.map (Sum.map Sum.inr id) id)).Realize (Sum.elim q z)} ↔ _
  rw [hD, hLift A, hp', hb', hR]

private theorem descended_hasRationalVertices
    {n : ℕ} (C : FiniteSimplicialComplex F n) {S : Set (Finset (Fin n → ℚ))}
    (hC : castFaces F S = C.faces) : C.HasRationalVertices := by
  intro x hx j
  have hx' : {x} ∈ C.faces := hx
  rw [← hC] at hx'
  obtain ⟨s, _, hs⟩ := hx'
  have hm : x ∈ s.map (rationalPoint F n) := by
    change x ∈ rationalFace F n s
    rw [hs]
    exact Finset.mem_singleton_self x
  obtain ⟨q, _, hq⟩ := Finset.mem_map.mp hm
  exact ⟨q j, congrFun hq j⟩

private theorem extension_has_witness
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K]
    (E : Expansion.{u,v,w} F) (s : E.language.Structure K)
    (pres : @LHom.IsExpansionOn _ _ E.inclusion K (orderedRingStructure K) s)
    (e : @ElementaryEmbedding E.language F K E.interpretation s)
    (ho : IsOMinimal (expansionWithField E s pres))
    {m n k : ℕ} (A : E.language.Formula ((F ⊕ Fin m) ⊕ Fin n))
    (B : Fin k → E.language.Formula ((F ⊕ Fin m) ⊕ Fin n)) (b : Fin m → K)
    (hA : letI := E.interpretation
      ∀ b : Fin m → F, (closedCubeAtFormula E.inclusion A).Realize (Sum.elim id b))
    (hB : letI := E.interpretation
      ∀ i (b : Fin m → F), ((B i).imp A).iAlls (Fin n) |>.Realize (Sum.elim id b)) :
    letI := s
    ∃ T : EncodedTemplate E m n k,
      ((witnessFormula A B T).iExs (Fin T.template.parameters)).Realize (Sum.elim e b) := by
  classical
  let G := expansionWithField E s pres
  letI := E.interpretation
  letI := s
  letI : G.language.Structure K := G.interpretation
  have transfer (φ : E.language.Formula (F ⊕ Fin m))
      (hφ : ∀ a : Fin m → F, φ.Realize (Sum.elim id a)) :
      φ.Realize (Sum.elim e b) := by
    have hf := (Formula.realize_iAlls (φ := φ) (v := id)).mpr hφ
    have hk := (e.map_formula _ id).mpr hf
    have hr := Formula.realize_iAlls.mp hk b
    exact hr
  let X := {y | A.Realize (Sum.elim (Sum.elim e b) y)}
  let Y (i : Fin k) := {y | (B i).Realize (Sum.elim (Sum.elim e b) y)}
  have hXdef : Definable G X := definable_formulaSection G A _
  have hYdef (i) : Definable G (Y i) := definable_formulaSection G (B i) _
  have hYX (i) : Y i ⊆ X := by
    have h := transfer (((B i).imp A).iAlls (Fin n)) (hB i)
    intro x hx
    exact Formula.realize_imp.mp (Formula.realize_iAlls.mp h x) hx
  have hXcl : IsClosed X ∧ ∀ x ∈ X, ∀ j, -(1 : K) ≤ x j ∧ x j ≤ 1 :=
    (realize_closedCubeAtFormula G A _).mp (transfer _ hA)
  have hXbd : ∃ c : K, ∀ x ∈ X, ∀ j, |x j| ≤ c :=
    ⟨1, fun x hx j => abs_le.mpr (hXcl.2 x hx j)⟩
  obtain ⟨C, hrat, h, hgraph, hmarked⟩ :=
    JointGeometry.GEO13.closed_triangulation G ho X Y hXdef hXcl.1 hXbd
      (fun i => ⟨hYdef i, hYX i⟩)
  choose M hMsub hM using hmarked
  obtain ⟨r, ψ, p, hψ⟩ := finiteParameterFormula G hgraph
  let S := (rationalFace K n) ⁻¹' C.faces
  let N (i : Fin k) := (rationalFace K n) ⁻¹' M i
  have hs : castFaces K S = C.faces :=
    image_preimage_eq_of_subset (complex_faces_in_range C hrat)
  have hn (i : Fin k) : castFaces K (N i) = M i :=
    image_preimage_eq_of_subset ((hMsub i).trans (complex_faces_in_range C hrat))
  let D := descendComplex E G rfl rfl e C S hs
  have hD : castFaces F S = D.faces := rfl
  let T : EncodedTemplate E m n k :=
    ⟨{ complex := D
       rational := descended_hasRationalVertices D hD
       faces := fun i => castFaces F (N i)
       faces_subset := fun i => image_mono (preimage_mono (hMsub i))
       parameters := r
       formula := ψ.relabel (Sum.map Sum.inr id) },
     S, hD, N, fun i => preimage_mono (hMsub i), fun _ => rfl⟩
  refine ⟨T, Formula.realize_iExs.mpr ⟨p, ?_⟩⟩
  apply (realize_witnessFormula E s pres e A B T b p C hs).mpr
  apply (goodGraph_iff hYX).mpr
  refine ⟨h, ?_, ?_⟩
  · change graph (fun x : C.realization => (h x).val) = _ at hψ
    rw [hψ]
    ext z
    change ((ψ.relabel (Sum.map Sum.inr id)).Realize (Sum.elim (Sum.elim b p) z)) ↔ _
    rw [Formula.realize_relabel, Sum.elim_comp_map, Sum.elim_comp_inr, Function.comp_id]
    rfl
  · intro i
    exact hn i ▸ hM i

private theorem assemble_selection (E : Expansion.{u,v,w} F) (ho : IsOMinimal E)
    {m n k : ℕ} (X : Set ((Fin m ⊕ Fin n) → F)) (Y : Fin k → Set ((Fin m ⊕ Fin n) → F))
    (L : List (ModelTemplate E m n k))
    (hcover : ∀ b, ∃ i : Fin L.length, ∃ p, (L.get i).Witness X Y b p)
    (hdef : ∀ i : Fin L.length, Definable E
      {z : (Fin m ⊕ Fin (L.get i).parameters) → F |
        (L.get i).Witness X Y (z ∘ Sum.inl) (z ∘ Sum.inr)}) :
    let applicable := fun i : Fin L.length => {b | ∃ p, (L.get i).Witness X Y b p}
    (∀ b, ∃ i, b ∈ applicable i) ∧
    ∀ i : Fin L.length,
      let B := {b | b ∈ applicable i ∧ ∀ j : Fin L.length, j < i → b ∉ applicable j}
      Definable E B ∧
      ∃ select : B → Fin (L.get i).parameters → F,
        DefinableMap E select ∧ ∀ b, (L.get i).Witness X Y b.val (select b) := by
  classical
  letI := E.interpretation
  let applies := fun i : Fin L.length => {b | ∃ p, (L.get i).Witness X Y b p}
  have happ (i) : Definable E (applies i) := by
    exact (JointGeometry.GEO13.definable_projection E (hdef i)).1
  refine ⟨hcover, fun i => ?_⟩
  let Q (j : Fin L.length) : Set (Fin m → F) := if j < i then (applies j)ᶜ else univ
  have hQ (j) : Definable E (Q j) := by
    by_cases hj : j < i
    · change Definable E (if j < i then (applies j)ᶜ else univ)
      rw [ite_eq_left hj]
      exact (happ j).compl
    · change Definable E (if j < i then (applies j)ᶜ else univ)
      rw [ite_eq_right hj]
      exact Set.definable_univ
  let B := {b | b ∈ applies i ∧ ∀ j : Fin L.length, j < i → b ∉ applies j}
  have hB : Definable E B := by
    have h : B = applies i ∩ ⋂ j, Q j := by
      ext b
      simp only [B, mem_ofPred_eq, mem_inter_iff, mem_iInter]
      apply and_congr_right
      intro _
      apply forall_congr' fun j => ?_
      by_cases hj : j < i <;> simp [Q, hj]
    rw [h]
    exact (happ i).inter (Set.definable_iInter_of_finite hQ)
  refine ⟨hB, ?_⟩
  obtain ⟨select, hsel, hval⟩ := JointGeometry.GEO13.definable_choice E ho hB (hdef i)
    (fun b hb => hb.1)
  exact ⟨select, hsel, hval⟩

/-- A finite list of compatible rational models with definably selected graph parameters. -/
theorem finite_models : finiteModelsStatement.{u,v,w} := by
  classical
  intro F _ _ _ _ E ho m n k X Y hX hY hclosed
  letI := E.interpretation
  obtain ⟨a, ha⟩ := parameterFormula E hX
  choose g hg using fun i => parameterFormula E (hY i).1
  let A := a.relabel (Equiv.sumAssoc F (Fin m) (Fin n)).symm
  let B (i : Fin k) := (g i).relabel (Equiv.sumAssoc F (Fin m) (Fin n)).symm
  have hx (b : Fin m → F) :
      fiber X b = {y | A.Realize (Sum.elim (Sum.elim id b) y)} := by
    ext y
    change Sum.elim b y ∈ X ↔ _
    rw [ha]
    simp only [A, mem_ofPred_eq, Formula.realize_relabel, sumAssoc_assignment]
  have hy (i : Fin k) (b : Fin m → F) :
      fiber (Y i) b = {y | (B i).Realize (Sum.elim (Sum.elim id b) y)} := by
    ext y
    change Sum.elim b y ∈ Y i ↔ _
    rw [hg]
    simp only [B, mem_ofPred_eq, Formula.realize_relabel, sumAssoc_assignment]
  have hA (b : Fin m → F) : (closedCubeAtFormula E.inclusion A).Realize (Sum.elim id b) := by
    apply (realize_closedCubeAtFormula E A _).mpr
    rw [← hx]
    exact hclosed b
  have hB (i : Fin k) (b : Fin m → F) :
      (((B i).imp A).iAlls (Fin n)).Realize (Sum.elim id b) := by
    simp only [Formula.realize_iAlls, Formula.realize_imp]
    intro x h
    have hyx : fiber (Y i) b ⊆ fiber X b := fun x hx => (hY i).2 hx
    rw [hx, hy] at hyx
    exact hyx h
  have hw (T : EncodedTemplate E m n k) (b : Fin m → F)
      (p : Fin T.template.parameters → F) :
      (witnessFormula A B T).Realize (Sum.elim (Sum.elim id b) p) ↔
        T.template.Witness X Y b p := by
    have h := realize_witnessFormula E E.interpretation E.preserves
      (ElementaryEmbedding.refl E.language F) A B T b p T.template.complex T.faceEq
    have hre : (⇑(ElementaryEmbedding.refl E.language F) : F → F) = id := rfl
    rw [hre] at h
    rw [← hx] at h
    have hy' : (fun i => {y | (B i).Realize (Sum.elim (Sum.elim id b) y)}) =
        (fun i => fiber (Y i) b) := funext fun i => (hy i b).symm
    rw [hy'] at h
    simp only [T.markEq] at h
    exact h.trans (goodGraph_iff fun i => fun _ hx => (hY i).2 hx)
  let φ (T : EncodedTemplate E m n k) := (witnessFormula A B T).iExs (Fin T.template.parameters)
  have hfinite : ∃ U : Finset (EncodedTemplate E m n k), ∀ b : Fin m → F,
      ∃ T ∈ U, (φ T).Realize (Sum.elim id b) := by
    by_contra! hc
    obtain ⟨K, s, e, ⟨f, o, hr, rc, pres, hom⟩, b, hb⟩ :=
      exists_avoiding_extension E ho φ hc
    letI := f
    letI := o
    letI := hr
    letI := rc
    obtain ⟨T, hT⟩ := extension_has_witness E s pres e hom A B b hA hB
    exact hb T hT
  obtain ⟨U, hU⟩ := hfinite
  let L := U.toList.map EncodedTemplate.template
  refine ⟨L, assemble_selection E ho X Y L ?_ ?_⟩
  · intro b
    obtain ⟨T, hT, hW⟩ := hU b
    have hmem : T.template ∈ L := List.mem_map.mpr
      ⟨T, Finset.mem_toList.mpr hT, rfl⟩
    obtain ⟨i, hi, he⟩ := List.getElem_of_mem hmem
    refine ⟨⟨i, hi⟩, ?_⟩
    change ∃ p, (L[i]'hi).Witness X Y b p
    rw [he]
    obtain ⟨p, hp⟩ := Formula.realize_iExs.mp hW
    exact ⟨p, (hw T b p).mp hp⟩
  · intro i
    have hi : L.get i ∈ L := List.getElem_mem i.isLt
    obtain ⟨T, _, he⟩ := List.mem_map.mp hi
    rw [← he]
    have hF := definable_formulaSection E
      ((witnessFormula A B T).relabel (Equiv.sumAssoc F (Fin m) (Fin T.template.parameters)))
      (id : F → F)
    convert hF using 1
    ext z
    simp only [mem_ofPred_eq, Formula.realize_relabel]
    have hz : Sum.elim id z ∘ Equiv.sumAssoc F (Fin m) (Fin T.template.parameters) =
        Sum.elim (Sum.elim id (z ∘ Sum.inl)) (z ∘ Sum.inr) := by
      funext a
      rcases a with (a | a) | a <;> rfl
    rw [hz, hw]

end

end JointGeometry.GEO13_FiniteModels
