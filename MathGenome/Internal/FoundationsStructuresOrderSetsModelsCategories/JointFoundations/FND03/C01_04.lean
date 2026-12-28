import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.C01_04

open FirstOrder FirstOrder.Language
universe u v w w'
namespace JointFoundations.FND03

variable {L : Language.{u,v}} {M : Type w} [L.Structure M]
  {A : Set M}

theorem naming {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M]
    (A : Set M) {n : ℕ} (S : Set (Fin n → M)) :
    A.Definable L S ↔ (∅ : Set M).Definable L[[A]] S :=
  Set.definable_iff_empty_definable_with_params

theorem mem_dcl_iff {x : M} :
    x ∈ dcl L A ↔ ∃ p : L.Formula (A ⊕ Fin 1),
      ∀ t : Fin 1 → M, p.Realize (Sum.elim Subtype.val t) ↔ t 0 = x := by
  change A.Definable L {t : Fin 1 → M | t 0 = x} ↔ _
  rw [Set.definable_iff_exists_formula_sum]
  exact exists_congr fun p => ⟨fun h t => (Set.ext_iff.mp h t).symm,
    fun h => Set.ext fun t => (h t).symm⟩

private theorem composeDefinitions {x : M} (hx : x ∈ dcl L (dcl L A)) : x ∈ dcl L A := by
  change (dcl L A).Definable L {t : Fin 1 → M | t 0 = x} at hx
  obtain ⟨s, hs, hd⟩ := Set.definable_iff_finitely_definable.mp hx
  obtain ⟨p, hp⟩ := mem_dcl_iff (A := (s : Set M)) (L := L) (x := x) |>.mp hd
  let T : Set ((Fin 1 ⊕ ↥s) → M) := {t | p.Realize (t ∘ Sum.swap)}
  have hT : A.Definable L T :=
    (Set.empty_definable_iff.mpr ⟨p.relabel Sum.swap, Set.ext fun _ =>
      Formula.realize_relabel.symm⟩).mono (Set.empty_subset A)
  let U (i : ↥s) : Set ((Fin 1 ⊕ ↥s) → M) := {t | t (.inr i) = i.val}
  have hU : ∀ i, A.Definable L (U i) := by
    intro i
    have hi : A.Definable L {t : Fin 1 → M | t 0 = i.val} := hs i.property
    exact hi.preimage_comp (fun _ => Sum.inr i)
  have h := (hT.inter (Set.definable_iInter_of_finite hU)).exists_of_finite
  change A.Definable L {t : Fin 1 → M | t 0 = x}
  convert h using 1
  ext t
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, U, Sum.elim_inr]
  have he : (Sum.elim t (Subtype.val : ↥s → M)) ∘ Sum.swap =
      Sum.elim Subtype.val t := by funext i; cases i <;> rfl
  constructor
  · intro ht
    refine ⟨Subtype.val, ?_, fun _ => rfl⟩
    exact show p.Realize _ from he.symm ▸ (hp t).mpr ht
  · rintro ⟨z, hz, hu⟩
    have : z = Subtype.val := funext hu
    subst z
    exact (hp t).mp (he ▸ (show p.Realize _ from hz))

theorem dclClosure (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M] (A : Set M) :
    A ⊆ dcl L A ∧ (∀ B : Set M, A ⊆ B → dcl L A ⊆ dcl L B) ∧
    dcl L (dcl L A) = dcl L A ∧
    ∀ x : M, x ∈ dcl L A ↔ ∃ s : Finset M, ↑s ⊆ A ∧ x ∈ dcl L (s : Set M) := by
  refine ⟨fun _ h => Set.Definable.singleton_of_mem L h, ?_,
    Set.Subset.antisymm (fun _ => composeDefinitions)
      (fun _ h => Set.Definable.singleton_of_mem L h), ?_⟩
  · intro B h x hx
    exact Set.Definable.mono hx h
  · intro x
    exact Set.definable_iff_finitely_definable

theorem invariant {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M]
    {A : Set M} {n : ℕ} {S : Set (Fin n → M)} (h : A.Definable L S)
    (e : M ≃[L] M) (he : ∀ x ∈ A, e x = x) (a : Fin n → M) : e ∘ a ∈ S ↔ a ∈ S := by
  obtain ⟨p, rfl⟩ := Set.definable_iff_exists_formula_sum.mp h
  have eq : e ∘ Sum.elim (Subtype.val : A → M) a = Sum.elim Subtype.val (e ∘ a) := by
    funext i
    cases i with
    | inl x => exact he _ x.property
    | inr => rfl
  simp only [Set.mem_ofPred_eq, ← eq, StrongHomClass.realize_formula]

theorem dclFixed {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M]
    {A : Set M} (e : M ≃[L] M) (he : ∀ x ∈ A, e x = x) :
    ∀ x ∈ dcl L A, e x = x := by
  intro x hx
  have h : A.Definable L {t : Fin 1 → M | t 0 = x} := hx
  exact (invariant h e he (fun _ => x)).mpr rfl

private theorem dclWithParams {ι : Type*} (a : ι → M) (ha : Set.range a = A) (x : M) :
    x ∈ dcl L A ↔ ∃ p : L.Formula (ι ⊕ Fin 1),
      ∀ t : Fin 1 → M, p.Realize (Sum.elim a t) ↔ t 0 = x := by
  rw [mem_dcl_iff]
  constructor
  · rintro ⟨p, hp⟩
    have h : ∀ i : A, ∃ j, a j = i.val := fun i =>
      show i.val ∈ Set.range a from ha.symm ▸ i.property
    choose g hg using h
    refine ⟨p.relabel (Sum.map g id), fun t => ?_⟩
    have eq : Sum.elim a t ∘ Sum.map g (id : Fin 1 → Fin 1) =
        Sum.elim Subtype.val t := by
      funext i
      cases i with
      | inl j => exact hg j
      | inr => rfl
    rw [Formula.realize_relabel, eq, hp]
  · rintro ⟨p, hp⟩
    let g : ι → A := fun i => ⟨a i, by rw [← ha]; exact Set.mem_range_self i⟩
    refine ⟨p.relabel (Sum.map g id), fun t => ?_⟩
    have eq : Sum.elim Subtype.val t ∘ Sum.map g (id : Fin 1 → Fin 1) =
        Sum.elim a t := by funext i; cases i <;> rfl
    rw [Formula.realize_relabel, eq, hp]

theorem dclElementary [Nonempty M] {N : Type w'} [L.Structure N] [Nonempty N]
    (f : M ↪ₑ[L] N) (A : Set M) : dcl L (f '' A) = f '' dcl L A := by
  let a : A → M := Subtype.val
  have hr : Set.range (f ∘ a) = f '' A := by
    ext y
    exact ⟨fun ⟨i, hi⟩ => ⟨i.val, i.property, hi⟩, fun ⟨x, hx, h⟩ => ⟨⟨x,hx⟩, h⟩⟩
  have tr (p : L.Formula (A ⊕ Fin 1)) (t : Fin 1 → M) :
      p.Realize (Sum.elim (f ∘ a) (f ∘ t)) ↔ p.Realize (Sum.elim a t) := by
    have eq : Sum.elim (f ∘ a) (f ∘ t) = f ∘ Sum.elim a t := by
      funext i; cases i <;> rfl
    rw [eq, f.map_formula]
  ext y
  rw [dclWithParams _ hr]
  constructor
  · rintro ⟨p, hp⟩
    have hex := (f.map_formula (p.iExs (Fin 1)) a).mp
      (Formula.realize_iExs.mpr ⟨fun _ => y, (hp _).mpr rfl⟩)
    obtain ⟨t, ht⟩ := Formula.realize_iExs.mp hex
    have hy : f (t 0) = y := (hp _).mp ((tr p t).mpr ht)
    refine ⟨t 0, mem_dcl_iff.mpr ⟨p, fun s => ?_⟩, hy⟩
    change p.Realize (Sum.elim a s) ↔ _
    rw [← tr, hp, ← hy, Function.comp_apply, f.injective.eq_iff]
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨p, hp⟩ := mem_dcl_iff.mp hx
    let t : Fin 1 → M := fun _ => x
    have hu : ∃! s : Fin 1 → M, p.Realize (Sum.elim a s) := by
      refine ⟨t, (hp t).mpr rfl, fun s hs => ?_⟩
      funext i
      rw [Subsingleton.elim i 0]
      exact (hp s).mp hs
    have hn := Formula.realize_iExsUnique.mp
      ((f.map_formula (p.iExsUnique (Fin 1)) a).mpr (Formula.realize_iExsUnique.mpr hu))
    have ht := (tr p t).mpr ((hp t).mpr rfl)
    refine ⟨p, fun s => ⟨fun hs => congrFun (hn.unique hs ht) 0, fun hs => ?_⟩⟩
    have eq : s = f ∘ t := by
      funext i
      rw [Subsingleton.elim i 0]
      exact hs
    exact eq.symm ▸ ht

theorem invariantNonconverse :
    ∃ S : Set (Fin 1 → ℕ), (∀ e : ℕ ≃[constantsOn ℕ] ℕ, ∀ a, e ∘ a ∈ S ↔ a ∈ S) ∧
      ¬ (∅ : Set ℕ).Definable (constantsOn ℕ) S := by
  let F := (constantsOn ℕ).Formula (Fin 1)
  have : Nonempty F := ⟨⊥⟩
  obtain ⟨g, hg⟩ := exists_surjective_nat F
  have h : ∃ S : Set (Fin 1 → ℕ), ¬ (∅ : Set ℕ).Definable (constantsOn ℕ) S := by
    by_contra! hall
    apply Function.cantor_surjective (fun n => {x : ℕ | (g n).Realize (fun _ => x)})
    intro U
    obtain ⟨p, hp⟩ := Set.empty_definable_iff.mp (hall {t | t 0 ∈ U})
    obtain ⟨n, rfl⟩ := hg p
    exact ⟨n, Set.ext fun x => (Set.ext_iff.mp hp (fun _ => x)).symm⟩
  obtain ⟨S, hS⟩ := h
  refine ⟨S, fun e a => ?_, hS⟩
  have eq : e ∘ a = a := funext fun i => e.map_constants (a i)
  rw [eq]

end JointFoundations.FND03
