import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Derivative
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Rank
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.TypeSpace
open FirstOrder FirstOrder.Language CantorBendixson Set
universe u v w z
namespace JointFoundations.FND03

noncomputable def cbStage (X : Type w) [TopologicalSpace X] (a : Ordinal.{z}) : Set X :=
  Ordinal.limitRecOn (motive := fun _ => Set X) a Set.univ
    (fun _ s => relDerivedSet s) (fun b _ f => ⋂ i : Set.Iio b, f i i.property)

def HasCBRank {X : Type w} [TopologicalSpace X] (x : X) (a : Ordinal.{z}) : Prop :=
  x ∈ cbStage X a ∧ x ∉ cbStage X (a + 1)

def HasInfiniteCBRank {X : Type w} [TopologicalSpace X] (x : X) : Prop :=
  ∀ a : Ordinal.{w}, x ∈ cbStage X a

variable {X : Type w} [TopologicalSpace X]

@[simp] theorem cbStage_zero : cbStage X (0 : Ordinal.{z}) = univ := by
  simp only [cbStage, Ordinal.limitRecOn_zero]

theorem cbStage_succ (a : Ordinal.{z}) :
    cbStage X (a+1) = relDerivedSet (cbStage X a) := by
  simp only [cbStage, Ordinal.limitRecOn_add_one]

theorem cbStage_limit {a : Ordinal.{z}} (h : Order.IsSuccLimit a) :
    cbStage X a = ⋂ i : Iio a, cbStage X i.val := by
  unfold cbStage
  rw [Ordinal.limitRecOn_limit _ _ _ _ h]

theorem cbStage_closed [T1Space X] (a : Ordinal.{z}) : IsClosed (cbStage X a) := by
  induction a using Ordinal.limitRecOn with
  | zero => rw [cbStage_zero]; exact isClosed_univ
  | add_one a ih => rw [cbStage_succ, ih.relDerivedSet_eq]; exact isClosed_derivedSet _
  | limit a h ih => rw [cbStage_limit h]; exact isClosed_iInter fun i => ih i i.property

theorem cbStage_anti : Antitone (cbStage.{w,z} X) := by
  intro a b
  induction b using Ordinal.limitRecOn with
  | zero => intro h; rw [le_zero_iff.mp h]
  | add_one b ih =>
    intro h
    rcases h.eq_or_lt with e|l
    · rw [e]
    rw [cbStage_succ]
    exact relDerivedSet_subset.trans (ih (Order.lt_succ_iff.mp l))
  | limit b h ih =>
    intro hab
    rcases hab.eq_or_lt with e|l
    · rw [e]
    rw [cbStage_limit h]
    exact iInter_subset _ (⟨a,l⟩ : Iio b)

variable {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M]
  {A : Set M} {n : ℕ}

private theorem basic_realized (φ : TupleFormula L[[A]] n) :
    (typeBasic (namedTheory L A) φ).Nonempty ↔ ∃ x : Fin n → M, φ.Realize x := by
  constructor
  · rintro ⟨p,hp⟩
    obtain ⟨N,x,rfl⟩ := (namedTheory L A).exists_modelType_is_realized_in p
    let σ : L[[A]].Sentence := Formula.iExs (Fin n) (φ.relabel (Sum.inr : Fin n → Empty ⊕ Fin n))
    have hs : N ⊨ σ := by
      simp only [σ, Sentence.Realize, Formula.realize_iExs, Formula.realize_relabel]
      exact ⟨x, (typeOf_mem_typeBasic _ x φ).mp hp⟩
    have hm := (realize_iff_of_model_completeTheory M N σ).mp hs
    simpa [σ, Sentence.Realize, Formula.realize_iExs, Formula.realize_relabel,
      Function.comp_def] using hm
  · rintro ⟨x,hx⟩
    exact ⟨(namedTheory L A).typeOf x, (typeOf_mem_typeBasic _ x φ).mpr hx⟩

private theorem basic_sub {φ ψ : TupleFormula L[[A]] n}
    (h : ∀ x : Fin n → M, φ.Realize x → ψ.Realize x) :
    typeBasic (namedTheory L A) φ ⊆ typeBasic (namedTheory L A) ψ := by
  intro p hp
  by_contra hn
  have e : (typeBasic (namedTheory L A) (φ ⊓ ψ.not)).Nonempty := by
    rw [(typeBasic_boolean _ _ _).1, (typeBasic_boolean _ ψ ψ).2.1]
    exact ⟨p,hp,hn⟩
  obtain ⟨x,hx⟩ := (basic_realized _).mp e
  rw [Formula.realize_inf, Formula.realize_not] at hx
  exact hx.2 (h x hx.1)

private theorem split_basic {K : Language.{u,v}} {T : K.Theory}
    {φ : TupleFormula K n} {s : Set (TypeSpace T n)}
    (h : (typeBasic T φ ∩ relDerivedSet s).Nonempty) :
    ∃ f : ℕ → TupleFormula K n,
      (∀ i, typeBasic T (f i) ⊆ typeBasic T φ ∧ (typeBasic T (f i) ∩ s).Nonempty) ∧
      Pairwise (fun i j => Disjoint (typeBasic T (f i)) (typeBasic T (f j))) := by
  obtain ⟨p,hp,ha,_⟩ := h
  let U := {ψ : TupleFormula K n // p ∈ typeBasic T ψ}
  have shrink (u : U) : ∃ v : U, typeBasic T v.val ⊆ typeBasic T u.val ∧
      ((typeBasic T u.val \ typeBasic T v.val) ∩ s).Nonempty := by
    obtain ⟨q,⟨hq,hs⟩,hne⟩ := accPt_iff_nhds.mp ha _
      ((typeBasic_clopen _ _).isOpen.mem_nhds u.property)
    obtain ⟨θ,ht,hq',hd⟩ := typeBasic_separates p q hne.symm
    have e := (typeBasic_boolean T u.val θ).1
    refine ⟨⟨u.val ⊓ θ, e.symm ▸ (show p ∈ typeBasic T u.val ∩ typeBasic T θ from
      ⟨u.property,ht⟩)⟩, ?_⟩
    simp only [e]
    exact ⟨inter_subset_left, q, ⟨hq, fun hq'' => disjoint_left.mp hd hq''.2 hq'⟩,hs⟩
  choose g hg using shrink
  let f : ℕ → U := Nat.rec ⟨φ,hp⟩ (fun _ u => g u)
  let B := fun i => typeBasic T (f i).val
  have anti : Antitone B := antitone_nat_of_succ_le fun i => (hg (f i)).1
  let d := fun i => (f i).val ⊓ (f (i+1)).val.not
  have eq (i : ℕ) : typeBasic T (d i) = B i \ B (i+1) := by
    unfold d
    rw [(typeBasic_boolean _ _ _).1, (typeBasic_boolean _ _ (f i).val).2.1]
    rfl
  have dis (i j : ℕ) (hij : i < j) : Disjoint (typeBasic T (d i)) (typeBasic T (d j)) := by
    rw [eq, eq]
    exact disjoint_left.mpr fun _ hi hj => hi.2 (anti hij hj.1)
  refine ⟨d, fun i => ?_, fun i j hne => ?_⟩
  · rw [eq]
    exact ⟨sdiff_subset.trans (anti (Nat.zero_le i)), (hg (f i)).2⟩
  · exact hne.lt_or_gt.elim (dis i j) (fun h => (dis j i h).symm)

theorem rankGEOver_iff_meets (L : Language.{u,v}) {M : Type w} [L.Structure M]
    [Nonempty M] (A : Set M) {n : ℕ} (φ : TupleFormula L[[A]] n) (a : Ordinal.{z}) :
    rankGEOver L A {x : Fin n → M | φ.Realize x} a ↔
    (typeBasic (namedTheory L A) φ ∩ cbStage (TypesOver L A n) a).Nonempty := by
  let T := namedTheory L A
  induction a using Ordinal.limitRecOn generalizing φ with
  | zero =>
    simp only [rankGEOver, Ordinal.limitRecOn_zero, cbStage_zero, inter_univ]
    exact (basic_realized φ).symm
  | add_one a ih =>
    rw [cbStage_succ]
    simp only [rankGEOver, Ordinal.limitRecOn_add_one] at ih ⊢
    constructor
    · rintro ⟨D,hD,hd⟩
      choose f hf using fun i => (hD i).2.1
      have meet (i : ℕ) : (typeBasic T (f i) ∩ cbStage (TypesOver L A n) a).Nonempty := by
        apply (ih _).mp
        have hi := (hD i).2.2
        rw [hf i] at hi
        exact hi
      choose p hp using meet
      have inj : Function.Injective p := by
        intro i j e
        by_contra ne
        have sub : typeBasic T (f i) ⊆ typeBasic T (f j).not := by
          apply basic_sub
          intro x hx
          rw [Formula.realize_not]
          have h : Disjoint (D i) (D j) := hd ne
          rw [hf i,hf j] at h
          exact disjoint_left.mp h hx
        have hi := sub (hp i).1
        rw [e, (typeBasic_boolean T (f j) (f j)).2.1] at hi
        exact hi (hp j).1
      have hc := ((typeBasic_clopen T φ).isClosed.inter
        (cbStage_closed (X := TypesOver L A n) a)).isCompact
      have sub : range p ⊆ typeBasic T φ ∩ cbStage (TypesOver L A n) a := by
        rintro _ ⟨i,rfl⟩
        have h := (hD i).1
        rw [hf i] at h
        exact ⟨basic_sub (φ := f i) (ψ := φ) (fun _ => @h _) (hp i).1, (hp i).2⟩
      obtain ⟨q,hq,ha⟩ := hc.isCountablyCompact.exists_accPt_of_infinite sub
        (infinite_range_of_injective inj)
      exact ⟨q,hq.1,ha.mono (Filter.principal_mono.mpr (sub.trans inter_subset_right)),hq.2⟩
    · intro h
      obtain ⟨f,hf,hd⟩ := split_basic h
      refine ⟨fun i => {x | (f i).Realize x}, fun i => ⟨?_, ⟨f i,rfl⟩,
        (ih _).mpr (hf i).2⟩, ?_⟩
      · intro x hx
        exact (typeOf_mem_typeBasic T x φ).mp
          ((hf i).1 ((typeOf_mem_typeBasic T x (f i)).mpr hx))
      · intro i j ne
        exact disjoint_left.mpr fun x hi hj => disjoint_left.mp (hd ne)
          ((typeOf_mem_typeBasic T x (f i)).mpr hi) ((typeOf_mem_typeBasic T x (f j)).mpr hj)
  | limit a ha ih =>
    have eq : ∀ Y : Set (Fin n → M), rankGEOver L A Y a ↔
        ∀ b < a, rankGEOver L A Y b := by
      intro Y
      unfold rankGEOver
      rw [Ordinal.limitRecOn_limit _ _ _ _ ha]
    rw [eq, cbStage_limit ha]
    constructor
    · intro h
      let _ : Nonempty (Iio a) := ⟨⟨0,ha.pos⟩⟩
      let t := fun i : Iio a => typeBasic T φ ∩ cbStage (TypesOver L A n) i.val
      have closed (i) : IsClosed (t i) :=
        (typeBasic_clopen T φ).isClosed.inter (cbStage_closed _)
      have dir : Directed (· ⊇ ·) t := by
        intro i j
        exact ⟨max i j, inter_subset_inter_right _ (cbStage_anti (show i.val ≤ (max i j).val from le_max_left i j)),
          inter_subset_inter_right _ (cbStage_anti (show j.val ≤ (max i j).val from le_max_right i j))⟩
      obtain ⟨p,hp⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed t dir
        (fun i => (ih i i.property φ).mp (h i i.property)) (fun i => (closed i).isCompact) closed
      exact ⟨p,(mem_iInter.mp hp ⟨0,ha.pos⟩).1,mem_iInter.mpr fun i => (mem_iInter.mp hp i).2⟩
    · rintro ⟨p,hp,hs⟩ b hb
      exact (ih b hb φ).mpr ⟨p,hp,mem_iInter.mp hs ⟨b,hb⟩⟩

theorem mem_cbStage_iff (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M]
    {A : Set M} {n : ℕ} (p : TypesOver L A n) (a : Ordinal.{z}) :
    p ∈ cbStage (TypesOver L A n) a ↔
      ∀ φ : TupleFormula L[[A]] n, Formula.equivSentence φ ∈ p.toTheory →
        rankGEOver L A {x : Fin n → M | φ.Realize x} a := by
  constructor
  · intro hp φ hφ
    exact (rankGEOver_iff_meets L A φ a).mpr ⟨p,hφ,hp⟩
  · intro h
    by_contra hn
    obtain ⟨_,⟨φ,rfl⟩,hp,hs⟩ :=
      (typeBasic_basis (namedTheory L A) n).exists_subset_of_mem_open
        (show p ∈ (cbStage (TypesOver L A n) a)ᶜ from hn) (cbStage_closed a).isOpen_compl
    obtain ⟨q,hq,hqa⟩ := (rankGEOver_iff_meets L A φ a).mp (h φ hp)
    exact hs hq hqa

end JointFoundations.FND03
