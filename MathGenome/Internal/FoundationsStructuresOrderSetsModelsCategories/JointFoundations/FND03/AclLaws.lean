import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Acl
import Mathlib.ModelTheory.Encoding

open FirstOrder FirstOrder.Language Cardinal
universe u v w z
namespace JointFoundations.FND03

variable (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M]

theorem subset_acl (A : Set M) : A ⊆ acl L A := by
  intro x hx
  let p : TupleFormula L 2 := (Term.var 0).equal (Term.var 1)
  have h : unarySolutions p (fun _ => x) = {x} := by
    ext y
    simp [unarySolutions, p, Term.realize]
  refine ⟨1, p, fun _ => x, Set.range_subset_iff.mpr (fun _ => hx), ?_⟩
  rw [h]
  exact ⟨rfl, Set.finite_singleton x⟩

theorem acl_mono : Monotone (acl L (M := M)) := by
  rintro A B h x ⟨n,p,b,hb,hx,hf⟩
  exact ⟨n,p,b,hb.trans h,hx,hf⟩

theorem acl_finite_character (A : Set M) (x : M) :
    x ∈ acl L A ↔ ∃ B : Set M, B.Finite ∧ B ⊆ A ∧ x ∈ acl L B := by
  constructor
  · rintro ⟨n,p,b,hb,hx,hf⟩
    exact ⟨_, Set.finite_range b, hb, n,p,b,Set.Subset.rfl,hx,hf⟩
  · rintro ⟨_,_,h,hx⟩
    exact acl_mono L h hx

section
variable {L} {n : ℕ} {α : Type*} {ι : Type*} [Finite ι]

private noncomputable def covers (p : TupleFormula L (n+1)) (b : Fin n → α)
    (t : ι → α) : L.Formula α :=
  Formula.iAlls Unit ((Formula.relabel (Fin.cons (.inr ()) (Sum.inl ∘ b)) p).imp
    (Formula.iSup fun i => (Term.var (.inl (t i))).equal (.var (.inr ()))))

omit [Nonempty M] in
private theorem covers_iff (p : TupleFormula L (n+1)) (b : Fin n → α)
    (t : ι → α) (a : α → M) :
    (covers p b t).Realize a ↔ unarySolutions p (a ∘ b) ⊆ Set.range (a ∘ t) := by
  simp only [covers, Formula.realize_iAlls, Formula.realize_imp, Formula.realize_relabel,
    Formula.realize_iSup, Formula.realize_equal, Term.realize, Fin.comp_cons,
    Sum.elim_inr, Sum.elim_inl, ← Function.comp_assoc, Sum.elim_comp_inl]
  exact ⟨fun h x hx => h (fun _ => x) hx, fun h f hx => h hx⟩

end

variable {N : Type z} [L.Structure N] [Nonempty N] (e : M ↪ₑ[L] N)

theorem finiteSolutions_image {n : ℕ} (p : TupleFormula L (n+1)) (b : Fin n → M)
    (hf : (unarySolutions p b).Finite) :
    e '' unarySolutions p b = unarySolutions p (e ∘ b) := by
  let := hf.to_subtype
  let t : unarySolutions p b → M := Subtype.val
  have h : (covers p b t).Realize id := (covers_iff _ _ _ _).mpr fun x hx => ⟨⟨x,hx⟩, rfl⟩
  have ht := (covers_iff _ _ _ _).mp ((e.map_formula _ id).mpr h)
  apply Set.Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    change p.Realize (Fin.cons (e x) (e ∘ b))
    rw [← Fin.comp_cons, e.map_formula]
    exact hx
  · intro y hy
    obtain ⟨x,hx⟩ := ht hy
    exact ⟨_,x.property,hx⟩

theorem acl_image (A : Set M) : acl L (e '' A) = e '' acl L A := by
  apply Set.Subset.antisymm
  · rintro y ⟨n,p,b,hb,hy,hf⟩
    choose a ha he using Set.range_subset_iff.mp hb
    rw [← show e ∘ a = b from funext he] at hy hf
    have fin : (unarySolutions p a).Finite := by
      apply (hf.preimage e.injective.injOn).subset
      intro x hx
      change p.Realize (Fin.cons (e x) (e ∘ a))
      rw [← Fin.comp_cons, e.map_formula]
      exact hx
    rw [← finiteSolutions_image L e p a fin] at hy
    obtain ⟨x,hx,rfl⟩ := hy
    exact ⟨x,⟨n,p,a,Set.range_subset_iff.mpr ha,hx,fin⟩,rfl⟩
  · rintro _ ⟨x,⟨n,p,b,hb,hx,hf⟩,rfl⟩
    refine ⟨n,p,e ∘ b,Set.range_subset_iff.mpr (fun i => ⟨_,hb ⟨i,rfl⟩,rfl⟩),?_⟩
    rw [← finiteSolutions_image L e p b hf]
    exact ⟨Set.mem_image_of_mem _ hx,hf.image _⟩

theorem acl_subset_range (A : Set N) (h : A ⊆ Set.range e) : acl L A ⊆ Set.range e := by
  refine (acl_mono L (h.trans (Set.image_univ.symm.subset))).trans ?_
  rw [acl_image]
  exact Set.image_subset_range _ _

section
variable {L} {n : ℕ} {α : Type*}

/-- At most k solutions, expressed by a covering tuple of length k. -/
private noncomputable def boundedFiber (p : TupleFormula L (n+1)) (b : Fin n → α)
    (k : ℕ) : L.Formula α :=
  Formula.iExs (Fin k) (covers p (Sum.inl ∘ b) Sum.inr)

omit [Nonempty M] in
private theorem boundedFiber_iff (p : TupleFormula L (n+1)) (b : Fin n → α)
    (k : ℕ) (a : α → M) :
    (boundedFiber p b k).Realize a ↔
      ∃ t : Fin k → M, unarySolutions p (a ∘ b) ⊆ Set.range t := by
  simp only [boundedFiber, Formula.realize_iExs, covers_iff, ← Function.comp_assoc,
    Sum.elim_comp_inl, Sum.elim_comp_inr]

end

theorem acl_idem (A : Set M) : acl L (acl L A) = acl L A := by
  classical
  refine Set.Subset.antisymm ?_ (subset_acl L _)
  rintro x ⟨n,p,b,hb,hx,hf⟩
  have ha : ∀ i, b i ∈ acl L A := Set.range_subset_iff.mp hb
  unfold acl at ha
  simp only [Set.mem_ofPred_eq] at ha
  choose m q c hc hq hfin using ha
  let E := Fintype.equivFin (Σ i, Fin (m i))
  let r := Fintype.card (Σ i, Fin (m i))
  let d : Fin r → M := fun j => c (E.symm j).1 (E.symm j).2
  have hd : Set.range d ⊆ A := Set.range_subset_iff.mpr fun j => hc _ ⟨_,rfl⟩
  let := hf.fintype
  let k := Fintype.card (unarySolutions p b)
  let f : TupleFormula L (r+1) := Formula.iExs (Fin n)
    (Formula.relabel (Fin.cons (.inl 0) Sum.inr) p ⊓
      Formula.iInf (fun i => Formula.relabel
        (Fin.cons (.inr i) (fun j => .inl (E ⟨i,j⟩).succ)) (q i)) ⊓
      boundedFiber p Sum.inr k)
  have spec (y : M) : y ∈ unarySolutions f d ↔
      ∃ a : Fin n → M, (y ∈ unarySolutions p a ∧ ∀ i, a i ∈ unarySolutions (q i) (c i)) ∧
        ∃ t : Fin k → M, unarySolutions p a ⊆ Set.range t := by
    change f.Realize (Fin.cons y d) ↔ _
    simp only [f, Formula.realize_iExs, Formula.realize_inf, Formula.realize_relabel,
      Formula.realize_iInf, boundedFiber_iff, Fin.comp_cons, Sum.elim_inl,
      Sum.elim_inr, Fin.cons_zero, Sum.elim_comp_inr]
    have he (a : Fin n → M) (i : Fin n) :
        Sum.elim (Fin.cons y d) a ∘ (fun j : Fin (m i) => Sum.inl (E ⟨i,j⟩).succ) = c i := by
      funext j
      simp only [Function.comp_apply, Sum.elim_inl, Fin.cons_succ]
      exact congrArg (fun z : Σ i, Fin (m i) => c z.1 z.2) (E.symm_apply_apply ⟨i,j⟩)
    simp only [he]
    rfl
  refine ⟨r,f,d,hd,(spec x).mpr ?_,?_⟩
  · let g := Fintype.equivFin (unarySolutions p b)
    refine ⟨b,⟨hx,hq⟩,fun j => (g.symm j).val,?_⟩
    intro y hy
    exact ⟨g ⟨y,hy⟩,by simp⟩
  · let S := {a : Fin n → M | (∀ i, a i ∈ unarySolutions (q i) (c i)) ∧
        ∃ t : Fin k → M, unarySolutions p a ⊆ Set.range t}
    have hs : S.Finite := (Set.Finite.pi' hfin).subset fun _ h => h.1
    have hu : (⋃ a ∈ S, unarySolutions p a).Finite := hs.biUnion fun a h => by
      obtain ⟨t,ht⟩ := h.2
      exact (Set.finite_range t).subset ht
    apply hu.subset
    intro y hy
    obtain ⟨a,⟨hy',ha'⟩,ht⟩ := (spec y).mp hy
    exact Set.mem_biUnion ⟨ha',ht⟩ hy'

theorem card_acl_le (A : Set M) :
    lift.{max u v} #(acl L A) ≤ lift.{max u v} #A + max ℵ₀ (lift.{w} L.card) := by
  classical
  let S (p : L.Formula (Option A)) : Set M :=
    {x | p.Realize (fun i => i.elim x Subtype.val)}
  let T (p : L.Formula (Option A)) := if (S p).Finite then S p else ∅
  have ht (p) : (T p).Finite := by
    unfold T
    split
    · assumption
    · exact Set.finite_empty
  have sub : acl L A ⊆ ⋃ p, T p := by
    rintro x ⟨n,p,b,hb,hx,hf⟩
    let g : Fin n → Option A := fun i => some ⟨b i,hb ⟨i,rfl⟩⟩
    let q := Formula.relabel (Fin.cons none g) p
    have hq : S q = unarySolutions p b := by
      ext y
      change q.Realize _ ↔ p.Realize _
      rw [Formula.realize_relabel, Fin.comp_cons]
      rfl
    apply Set.mem_iUnion.mpr
    refine ⟨q,?_⟩
    simpa only [T,hq,ite_eq_left hf] using hx
  let K := lift.{max u v} #A + max ℵ₀ (lift.{w} L.card)
  have hk : ℵ₀ ≤ K := (le_max_left _ _).trans (self_le_add_left _ _)
  have hp : #(L.Formula (Option A)) ≤ K := by
    have inj : Function.Injective (Sigma.mk (β := L.BoundedFormula (Option A)) 0) := by
      intro a b h
      cases h
      rfl
    refine (mk_le_of_injective inj).trans ?_
    refine BoundedFormula.card_le.trans (max_le hk ?_)
    rw [mk_option, lift_add, lift_one, add_assoc]
    apply add_le_add le_rfl
    exact (add_le_add one_le_aleph0 le_rfl).trans (add_eq_max le_rfl).le
  have h := (lift_le.mpr (mk_le_mk_of_subset sub)).trans (mk_iUnion_le_lift T)
  rw [lift_id'.{w,max u v}, lift_umax.{w,max u v}] at h
  refine h.trans ((mul_le_mul' hp ?_).trans (mul_eq_self hk).le)
  apply ciSup_le'
  intro p
  let := (ht p).to_subtype
  exact (lift_le_aleph0.mpr mk_lt_aleph0.le).trans hk

end JointFoundations.FND03
