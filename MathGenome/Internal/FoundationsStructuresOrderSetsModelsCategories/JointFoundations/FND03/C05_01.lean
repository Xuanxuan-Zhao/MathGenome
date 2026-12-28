import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Skeleton
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.C05_01

open FirstOrder FirstOrder.Language
universe u v w j t i z
namespace JointFoundations.FND03
open private originalTypes from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Skeleton
open private typeEq paramRealize from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Extraction

theorem emExtraction : Specs.JointFoundations.FND03.extractIndiscernible_type.{u,v,w,t,i,j} :=
  @extractIndiscernible

theorem emStretch : Specs.JointFoundations.FND03.stretchSkeleton_type.{u,v,w,z,i,j} :=
  @stretchSkeleton

variable {K : Language.{u,v}} {N : Type w} [K.Structure N] [Nonempty N]
    {J : Type j} [LinearOrder J] {r : J → N}

private theorem samePattern
    (hr : IsIndiscernibleOver K ∅ (fun a (_ : Unit) => r a))
    {A : Type t} (x y : A → J) (h : ∀ a b, x a ≤ x b ↔ y a ≤ y b)
    (φ : K.Formula A) : φ.Realize (r ∘ x) ↔ φ.Realize (r ∘ y) := by
  classical
  let S := φ.freeVarFinset.image x
  let e := S.orderIsoOfFin rfl
  have hex (i : Fin S.card) : ∃ a, x a = (e i).val :=
    let ⟨a,_,ha⟩ := Finset.mem_image.mp (e i).property
    ⟨a,ha⟩
  choose g hg using hex
  have hx : StrictMono (x ∘ g) := by
    intro a b hab
    simp only [Function.comp_apply, hg]
    exact e.strictMono hab
  have hy : StrictMono (y ∘ g) := by
    intro a b hab
    exact lt_of_not_ge (fun hb => (hx hab).not_ge ((h _ _).mpr hb))
  let f : φ.freeVarFinset → Fin S.card := fun a =>
    e.symm ⟨x a, Finset.mem_image_of_mem x a.property⟩
  have hf (a : φ.freeVarFinset) : x (g (f a)) = x a := by
    rw [hg]; simp [f]
  have hf' (a : φ.freeVarFinset) : y (g (f a)) = y a :=
    le_antisymm ((h _ _).mp (hf a).le) ((h _ _).mp (hf a).ge)
  have ht := originalTypes hr hx hy (φ.restrictFreeVar f)
  unfold Formula.Realize at *
  rw [BoundedFormula.realize_restrictFreeVar (f := f) (v := r ∘ x ∘ g) (r ∘ x) (fun a => congrArg r (hf a)),
      BoundedFormula.realize_restrictFreeVar (f := f) (v := r ∘ y ∘ g) (r ∘ y) (fun a => congrArg r (hf' a))] at ht
  exact ht

omit [Nonempty N] [LinearOrder J] in
private theorem templates {n : ℕ} (a : Fin n → N)
    (ha : ∀ i, a i ∈ Substructure.closure K (Set.range r)) :
    ∃ (k : ℕ) (t : Fin n → K.Term (Fin k)) (x : Fin k → J),
      ∀ i, (t i).realize (r ∘ x) = a i := by
  classical
  choose t ht using fun i => Substructure.mem_closure_iff_exists_term.mp (ha i)
  let S := Finset.univ.biUnion fun i => (t i).varFinset
  let e := Fintype.equivFin S
  let f (i : Fin n) (b : (t i).varFinset) : Fin (Fintype.card S) :=
    e ⟨b, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, b.property⟩⟩
  choose g hg using fun b : Set.range r => b.property
  refine ⟨_, fun i => (t i).restrictVar (f i), fun j => g (e.symm j).val, ?_⟩
  intro i
  apply Eq.trans _ (ht i)
  apply Term.realize_restrictVar
  intro b
  simp [f, hg]

variable [WellFoundedLT J]

private theorem countCuts {D : Type t} [Countable D] (d : D → J)
    (P : J → J → Prop) (hp : ∀ a b c, P a b → b ≤ c → P a c) :
    (Set.range (fun a => {i | P a (d i)} : J → Set D)).Countable := by
  apply ((Set.countable_range (fun i => {j | d i ≤ d j} : D → Set D)).insert ∅).mono
  rintro _ ⟨a,rfl⟩
  by_cases h : (Set.range d ∩ {b | P a b}).Nonempty
  · obtain ⟨b,⟨⟨i,rfl⟩,hi⟩,hm⟩ := wellFounded_lt.has_min _ h
    right
    refine ⟨i, ?_⟩
    ext j
    exact ⟨hp _ _ _ hi, fun hj => le_of_not_gt (hm (d j) ⟨Set.mem_range_self j,hj⟩)⟩
  · left
    exact Set.eq_empty_of_forall_notMem fun i hi => h ⟨d i,Set.mem_range_self i,hi⟩

private theorem countPatterns {D : Type t} [Countable D] (d : D → J)
    {k : ℕ} {Y : Type z} [Nonempty Y] (F : (Fin k → J) → Y)
    (hf : ∀ x y, (∀ a b, Sum.elim d x a ≤ Sum.elim d x b ↔
      Sum.elim d y a ≤ Sum.elim d y b) → F x = F y) :
    (Set.range F).Countable := by
  classical
  let lo := fun a => {i | a ≤ d i}
  let hi := fun a => {i | a < d i}
  have : Countable (Set.range lo) :=
    (countCuts d (· ≤ ·) (fun _ _ _ => le_trans)).to_subtype
  have : Countable (Set.range hi) :=
    (countCuts d (· < ·) (fun _ _ _ => lt_of_lt_of_le)).to_subtype
  let code := fun x : Fin k → J =>
    (Set.rangeFactorization lo ∘ x, Set.rangeFactorization hi ∘ x,
      fun a b => decide (x a ≤ x b))
  have h : Function.FactorsThrough F code := by
    intro x y he
    obtain ⟨hl,hh,hb⟩ := (show _ ∧ _ ∧ _ from by
      simpa only [code, Prod.mk.injEq] using he)
    apply hf
    rintro (a|a) (b|b)
    · rfl
    · have e : hi (x b) = hi (y b) := congrArg Subtype.val (congrFun hh b)
      exact not_lt.symm.trans ((not_congr (Set.ext_iff.mp e a)).trans not_lt)
    · have e : lo (x a) = lo (y a) := congrArg Subtype.val (congrFun hl a)
      exact Set.ext_iff.mp e b
    · simpa only [decide_eq_decide, Sum.elim_inr] using congrFun (congrFun hb a) b
  obtain ⟨g,hg⟩ := (Function.factorsThrough_iff F).mp h
  rw [hg]
  exact (Set.countable_range g).mono (Set.range_comp_subset_range _ _)

private theorem countDiagrams [Countable K.Symbols]
    (hr : IsIndiscernibleOver K ∅ (fun a (_ : Unit) => r a))
    {B : Type t} [Countable B] (b : B → N)
    (hb : ∀ i, b i ∈ Substructure.closure K (Set.range r))
    {A : Type z} {n : ℕ} (a : A → Fin n → N)
    (ha : ∀ x i, a x i ∈ Substructure.closure K (Set.range r)) :
    (Set.range (fun x => fun φ : K.Formula (B ⊕ Fin n) =>
      φ.Realize (Sum.elim b (a x)))).Countable := by
  classical
  choose m u v hv using fun i => templates (fun _ : Fin 1 => b i) (fun _ => hb i)
  let D := Σ i : B, Fin (m i)
  let d : D → J := fun p => v p.1 p.2
  let F := fun (k : ℕ) (t : Fin n → K.Term (Fin k)) (x : Fin k → J)
    (φ : K.Formula (B ⊕ Fin n)) =>
    φ.Realize (Sum.elim b (fun i => (t i).realize (r ∘ x)))
  have hc (k : ℕ) (t : Fin n → K.Term (Fin k)) : (Set.range (F k t)).Countable := by
    apply countPatterns d
    intro x y h
    let s : B ⊕ Fin n → K.Term (D ⊕ Fin k) := Sum.elim
      (fun i => (u i 0).relabel (fun j => Sum.inl ⟨i,j⟩))
      (fun i => (t i).relabel Sum.inr)
    have he (z : Fin k → J) :
        (fun i => (s i).realize (r ∘ Sum.elim d z)) =
        Sum.elim b (fun i => (t i).realize (r ∘ z)) := by
      funext i
      cases i with
      | inl i =>
        simp only [s, Sum.elim_inl, Term.realize_relabel]
        exact hv i 0
      | inr i =>
        simp only [s, Sum.elim_inr, Term.realize_relabel]
        rfl
    funext φ
    apply propext
    have hh := samePattern hr _ _ h (φ.subst s)
    unfold Formula.Realize at hh
    rw [BoundedFormula.realize_subst, BoundedFormula.realize_subst, he x, he y] at hh
    exact hh
  apply (Set.countable_iUnion fun k => Set.countable_iUnion (hc k)).mono
  rintro _ ⟨x,rfl⟩
  obtain ⟨k,t,z,hz⟩ := templates (a x) (ha x)
  exact Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨t,z,by simp only [F,hz]⟩⟩

theorem ordinalHullTypes : Specs.JointFoundations.FND03.ordinalHullTypes_type.{u,v,w,j} := by
  intro L hL N st ne J ord wf inf r hr ι H he E neE B hB n
  let _ := ι.reduct N
  classical
  have : Countable B := hB.to_subtype
  let b : B → N := fun i => E.subtype i.val
  let a := fun x : Fin n → E => E.subtype ∘ x
  let diagram := fun x : Fin n → E => fun φ : (L.sum L.skolem₁).Formula (B ⊕ Fin n) =>
    φ.Realize (Sum.elim b (a x))
  have hc : (Set.range diagram).Countable :=
    countDiagrams (r := r) hr b (fun i => i.val.property) a (fun x i => (x i).property)
  let F := fun x : Fin n → E => (namedTheory L B).typeOf x
  have hf : Function.FactorsThrough F diagram := by
    intro x y eq
    apply typeEq
    intro φ
    let ψ : L.Formula (B ⊕ Fin n) := BoundedFormula.constantsVarsEquiv φ
    have hx (z : Fin n → E) : φ.Realize z ↔ diagram z (ι.onFormula ψ) := by
      rw [paramRealize]
      unfold diagram
      rw [LHom.realize_onFormula]
      have hcomp : Sum.elim b (a z) =
          E.subtype ∘ Sum.elim (fun i : B => i.val) z := by
        funext i
        cases i <;> rfl
      rw [hcomp, E.subtype.map_formula]
    rw [hx, hx, eq]
  have : Nonempty (TypesOver L B n) := ⟨F (fun _ => Classical.arbitrary E)⟩
  obtain ⟨g,hg⟩ := (Function.factorsThrough_iff F).mp hf
  change (Set.range F).Countable
  rw [hg, Set.range_comp]
  exact hc.image g

end JointFoundations.FND03
