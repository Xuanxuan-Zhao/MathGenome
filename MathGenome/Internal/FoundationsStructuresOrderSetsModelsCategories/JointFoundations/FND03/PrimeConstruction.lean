import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.PrimeConstruction
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Rank
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.TypeSpace
import Mathlib.ModelTheory.Encoding

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Cardinal Set
universe u v w
namespace JointFoundations.FND03
variable {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M]

private theorem basic_realized {B : Set M} {n : ℕ} {φ : TupleFormula L[[B]] n}
    (h : (typeBasic (namedTheory L B) φ).Nonempty) :
    ∃ a : Fin n → M, φ.Realize a := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨N,a,rfl⟩ := Theory.exists_modelType_is_realized_in _ p
  let := constantsOn.structure a
  have ht : N ⊨ φ.exClosure := Formula.realize_exClosure_of_realize_equivSentence
    ((Formula.realize_equivSentence N φ).mpr ((typeOf_mem_typeBasic _ a φ).mp hp))
  obtain ⟨b,hb⟩ := Formula.exists_realize_equivSentence_iff_realize_exClosure.mpr
    ((realize_iff_of_model_completeTheory M N φ.exClosure).mp ht)
  let := constantsOn.structure b
  exact ⟨b,(Formula.realize_equivSentence M φ).mp hb⟩

theorem isolatedTypesDense (h : IsTotallyTranscendental L M) (B : Set M) (n : ℕ) :
    Dense {p : TypesOver L B n | IsIsolatedType p} := by
  classical
  let T := namedTheory L B
  rw [dense_iff_inter_open]
  rintro U hU ⟨p,hp⟩
  by_contra bad
  let C := {φ : TupleFormula L[[B]] n // (typeBasic T φ).Nonempty ∧ typeBasic T φ ⊆ U}
  obtain ⟨_,⟨φ,rfl⟩,hpφ,hφ⟩ := (typeBasic_basis T n).exists_subset_of_mem_open hp hU
  let root : C := ⟨φ,⟨p,hpφ⟩,hφ⟩
  have split : ∀ c : C, ∃ f : Bool → C,
      (∀ b, typeBasic T (f b).val ⊆ typeBasic T c.val) ∧
      Disjoint (typeBasic T (f false).val) (typeBasic T (f true).val) := by
    intro c
    obtain ⟨x,hx⟩ := c.property.1
    have : ∃ y ∈ typeBasic T c.val, x ≠ y := by
      by_contra! he
      apply bad
      exact ⟨x,c.property.2 hx,c.val,Set.Subset.antisymm (fun y hy => (he y hy).symm)
        (singleton_subset_iff.mpr hx)⟩
    obtain ⟨y,hy,hne⟩ := this
    obtain ⟨ψ,hxψ,hyψ,hd⟩ := typeBasic_separates x y hne
    have sub (θ : TupleFormula L[[B]] n) :
        typeBasic T (c.val ⊓ θ) ⊆ typeBasic T c.val := by
      rw [(typeBasic_boolean T _ _).1]
      exact inter_subset_left
    let child (θ : TupleFormula L[[B]] n) (z : TypesOver L B n)
        (hz : z ∈ typeBasic T c.val) (ht : z ∈ typeBasic T θ) : C :=
      ⟨c.val ⊓ θ, ⟨z, by rw [(typeBasic_boolean T _ _).1]; exact ⟨hz,ht⟩⟩,
        (sub θ).trans c.property.2⟩
    refine ⟨fun b => cond b (child ψ.not y hy hyψ) (child ψ x hx hxψ), ?_, ?_⟩
    · intro b
      cases b
      · exact sub ψ
      · exact sub ψ.not
    · change Disjoint (typeBasic T (c.val ⊓ ψ)) (typeBasic T (c.val ⊓ ψ.not))
      rw [(typeBasic_boolean T _ _).1,(typeBasic_boolean T _ _).1]
      exact hd.mono inter_subset_right inter_subset_right
  choose f hf using split
  let node (s : List Bool) := s.foldl f root
  let X (s : List Bool) := {a : Fin n → M | T.typeOf a ∈ typeBasic T (node s).val}
  apply h n X
  intro s
  obtain ⟨a,ha⟩ := basic_realized (node s).property.1
  refine ⟨⟨a,(typeOf_mem_typeBasic T _ _).mpr ha⟩, ?_, ?_, ?_, ?_⟩
  · apply Set.Definable.mono (A := B) _ (subset_univ _)
    exact ⟨(node s).val, Set.ext fun x => typeOf_mem_typeBasic T x _⟩
  all_goals
    simp only [X,node,List.foldl_append,List.foldl_cons,List.foldl_nil, mem_ofPred_eq]
  · exact fun x ha => (hf (node s)).1 false ha
  · exact fun x ha => (hf (node s)).1 true ha
  · exact disjoint_left.mpr fun x hx hy => disjoint_left.mp (hf (node s)).2 hx hy

private theorem isolatedWitness (h : IsTotallyTranscendental L M) (B D : Set M)
    (hn : D.Nonempty) (hd : B.Definable₁ L D) :
    ∃ x ∈ D, IsIsolatedType (tupleTypeOver L B (fun _ : Fin 1 => x)) := by
  let T := namedTheory L B
  obtain ⟨φ,hφ⟩ := hd
  have he (a : Fin 1 → M) : a 0 ∈ D ↔ T.typeOf a ∈ typeBasic T φ :=
    (Set.ext_iff.mp hφ a).trans (typeOf_mem_typeBasic T a φ).symm
  obtain ⟨x,hx⟩ := hn
  obtain ⟨p,hp,ψ,hψ⟩ := dense_iff_inter_open.mp (isolatedTypesDense h B 1)
    _ (typeBasic_clopen T φ).isOpen ⟨_,(he (fun _ => x)).mp hx⟩
  change typeBasic T ψ = {p} at hψ
  obtain ⟨a,ha⟩ := basic_realized (φ := ψ) (hψ.symm ▸ singleton_nonempty p)
  have eq : T.typeOf a = p := by
    have hm := (typeOf_mem_typeBasic T a ψ).mpr ha
    rw [hψ] at hm
    exact hm
  refine ⟨a 0,(he a).mpr (eq.symm ▸ hp),ψ,?_⟩
  have ea : (fun _ : Fin 1 => a 0) = a := funext fun i => congrArg a (Subsingleton.elim _ _)
  rw [ea]
  exact hψ.trans (congrArg singleton eq.symm)

omit [Nonempty M] in
private theorem schedule {J : Type w} (hL : L.card ≤ ℵ₀) (hj : ℵ₀ ≤ #J)
    (B : Set M) (hb : #B ≤ #J) :
    ∃ d : J → Set M, (∀ j, B.Definable₁ L (d j)) ∧
      ∀ D, B.Definable₁ L D → ∃ j, d j = D := by
  classical
  have hω : ℵ₀ ≤ lift.{max u v} #J := by simpa using lift_le.{max u v}.mpr hj
  have hc : #(B ⊕ Fin 1) ≤ #J := by
    rw [mk_sum, lift_uzero]
    exact add_le_of_le hj hb (by simpa using (one_le_aleph0.trans hj))
  have hσ : #(Σ n, L.BoundedFormula (B ⊕ Fin 1) n) ≤ lift.{max u v} #J :=
    BoundedFormula.card_le.trans (max_le hω (add_le_of_le hω (lift_le.mpr hc)
      ((lift_le.mpr hL).trans (by simpa using hω))))
  have he : Nonempty (L.Formula (B ⊕ Fin 1) ↪ J) := by
    apply lift_mk_le'.mp
    rw [lift_id'.{w,max u v}, lift_umax.{w,max u v}]
    exact (mk_le_of_injective (f := fun φ : L.Formula (B ⊕ Fin 1) =>
      (⟨0,φ⟩ : Σ n, L.BoundedFormula (B ⊕ Fin 1) n)) (by intro x y e; simpa using e)).trans hσ
  obtain ⟨e⟩ := he
  let f := Function.invFun e
  refine ⟨fun j => {x | (f j).Realize (Sum.elim Subtype.val (fun _ => x))}, ?_, ?_⟩
  · intro j
    apply definable_iff_exists_formula_sum.mpr
    refine ⟨f j, Set.ext fun a => ?_⟩
    have ea : (fun _ : Fin 1 => a 0) = a := funext fun i => congrArg a (Subsingleton.elim _ _)
    simp only [mem_ofPred_eq, ea]
  · intro D hd
    obtain ⟨φ,hφ⟩ := definable_iff_exists_formula_sum.mp hd
    obtain ⟨j,rfl⟩ := Function.invFun_surjective e.injective φ
    exact ⟨j, Set.ext fun x => (Set.ext_iff.mp hφ (fun _ => x)).symm⟩

private theorem witnessRound {J : Type w} (hL : L.card ≤ ℵ₀)
    (h : IsTotallyTranscendental L M) (hj : ℵ₀ ≤ #J) (B : Set M) (hb : #B ≤ #J) :
    ∃ a : J → M, (∀ j, IsIsolatedType (tupleTypeOver L
        (B ∪ a '' {k | WellOrderingRel k j}) (fun _ : Fin 1 => a j))) ∧
      ∀ D : Set M, D.Nonempty → B.Definable₁ L D → ∃ j, a j ∈ D := by
  classical
  obtain ⟨d,hd,hs⟩ := schedule hL hj B hb
  have step (j : J) (C : Set M) (hc : B ⊆ C) :
      ∃ x, IsIsolatedType (tupleTypeOver L C (fun _ : Fin 1 => x)) ∧
        ((d j).Nonempty → x ∈ d j) := by
    by_cases hn : (d j).Nonempty
    · obtain ⟨x,hx,hi⟩ := isolatedWitness h C (d j) hn (Set.Definable.mono (hd j) hc)
      exact ⟨x,hi,fun _ => hx⟩
    · obtain ⟨x,_,hi⟩ := isolatedWitness h C univ univ_nonempty Set.definable_univ
      exact ⟨x,hi,fun h' => (hn h').elim⟩
  choose g hg using step
  let wf : WellFounded (WellOrderingRel (α := J)) := IsWellOrder.wf
  let F (j : J) (f : ∀ k, WellOrderingRel k j → M) :=
    g j (B ∪ range (fun k : {k // WellOrderingRel k j} => f k k.property)) subset_union_left
  let a := wf.fix (C := fun _ => M) F
  have ha (j : J) : a j = g j (B ∪ a '' {k | WellOrderingRel k j}) subset_union_left := by
    have e : range (fun k : {k // WellOrderingRel k j} => a k) =
        a '' {k | WellOrderingRel k j} := by
      ext x
      exact ⟨fun ⟨k,hk⟩ => ⟨k,k.property,hk⟩,fun ⟨k,hk,e⟩ => ⟨⟨k,hk⟩,e⟩⟩
    rw [← e]
    exact wf.fix_eq F j
  refine ⟨a,fun j => ?_,fun D hn hd' => ?_⟩
  · exact (ha j).symm ▸ (hg j (B ∪ a '' {k | WellOrderingRel k j}) subset_union_left).1
  · obtain ⟨j,rfl⟩ := hs D hd'
    exact ⟨j, (ha j).symm ▸ (hg j _ subset_union_left).2 hn⟩

omit [Nonempty M] in
private theorem meetsRounds (B : ℕ → Set M) (hm : Monotone B)
    (hw : ∀ n (D : Set M), D.Nonempty → (B n).Definable₁ L D →
      (D ∩ B (n+1)).Nonempty) : L.MeetsDefinable (⋃ n, B n) := by
  intro D hn hd
  obtain ⟨C,hC,hdef⟩ := definable_iff_finitely_definable.mp hd
  obtain ⟨s,hs,hsC⟩ := finite_subset_iUnion C.finite_toSet hC
  obtain ⟨n,hn'⟩ := hs.exists_le
  have sub : (C : Set M) ⊆ B n := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hsC hx)
    obtain ⟨hsi,hxi⟩ := mem_iUnion.mp hi
    exact hm (hn' i hsi) hxi
  obtain ⟨x,hx,hx'⟩ := hw n D hn (hdef.mono sub)
  exact ⟨x,hx,mem_iUnion.mpr ⟨_,hx'⟩⟩

theorem primeConstruction (hL : L.card ≤ ℵ₀) (h : IsTotallyTranscendental L M) (A : Set M) :
    ∃ (S : L.ElementarySubstructure M) (I : Type w) (r : I → I → Prop) (a : I → M),
      A ⊆ (S : Set M) ∧ #S ≤ #A + ℵ₀ ∧ #I ≤ #A + ℵ₀ ∧ IsWellOrder I r ∧
      (S : Set M) = A ∪ Set.range a ∧
      ∀ i, IsIsolatedType (tupleTypeOver L
        (A ∪ a '' {j | r j i}) (fun _ : Fin 1 => a i)) := by
  classical
  let J := A ⊕ ℕ
  have ej : #J = #A + ℵ₀ := by simp [J,mk_sum]
  have hj : ℵ₀ ≤ #J := ej.symm ▸ le_add_self
  have ha : #A ≤ #J := ej.symm ▸ le_self_add
  let Y := {C : Set M // #C ≤ #J}
  choose g hg using fun C : Y => witnessRound hL h hj C.val C.property
  let nextStage (C : Y) : Y := ⟨C.val ∪ range (g C),
    (mk_union_le _ _).trans (add_le_of_le hj C.property mk_range_le)⟩
  let stages : ℕ → Y := Nat.rec ⟨A,ha⟩ (fun _ C => nextStage C)
  let B (n : ℕ) := (stages n).val
  let a (i : ℕ × J) := g (stages i.1) i.2
  have step (n : ℕ) : B (n+1) = B n ∪ range (g (stages n)) := rfl
  have mono : Monotone B := monotone_nat_of_le_succ fun n => by
    rw [step]
    exact subset_union_left
  have meet : L.MeetsDefinable (⋃ n, B n) := by
    apply meetsRounds B mono
    intro n D hn hd
    obtain ⟨j,hj'⟩ := (hg (stages n)).2 D hn hd
    rw [step]
    exact ⟨_,hj',Or.inr ⟨j,rfl⟩⟩
  let S := meet.toElementarySubstructure
  have es : (S : Set M) = ⋃ n, B n := meet.closure_eq_self
  have prefix_mem (n : ℕ) (x : M) : x ∈ B n ↔
      x ∈ A ∨ ∃ (m : ℕ) (j : J), m < n ∧ a (m,j) = x := by
    induction n with
    | zero => simp [show B 0 = A from rfl]
    | succ n ih =>
      rw [step,mem_union,ih]
      constructor
      · rintro (hx | ⟨j,hj'⟩)
        · exact hx.imp_right fun ⟨m,j,hm,he⟩ => ⟨m,j,Nat.lt_succ_of_lt hm,he⟩
        · exact Or.inr ⟨n,j,Nat.lt_succ_self _,hj'⟩
      · rintro (hx | ⟨m,j,hm,he⟩)
        · exact Or.inl (Or.inl hx)
        rcases (Nat.lt_succ_iff.mp hm).eq_or_lt with rfl | hl
        · exact Or.inr ⟨j,he⟩
        · exact Or.inl (Or.inr ⟨m,j,hl,he⟩)
  have e : (S : Set M) = A ∪ range a := by
    rw [es]
    ext x
    rw [mem_iUnion]
    constructor
    · rintro ⟨n,hn⟩
      exact ((prefix_mem n x).mp hn).imp_right fun ⟨m,j,_,he⟩ => ⟨(m,j),he⟩
    · rintro (hx | ⟨⟨m,j⟩,he⟩)
      · exact ⟨0,hx⟩
      · exact ⟨m+1,(prefix_mem _ _).mpr (.inr ⟨m,j,Nat.lt_succ_self _,he⟩)⟩
  have hi : #(ℕ × J) ≤ #J := by
    rw [mk_prod,mk_nat,lift_aleph0,lift_uzero,mul_eq_max le_rfl hj,max_eq_right hj]
  let r := Prod.Lex (fun m n : ℕ => m < n) (WellOrderingRel (α := J))
  refine ⟨S,ℕ × J,r,a,by rw [e]; exact subset_union_left,?_,hi.trans ej.le,
    inferInstance,e,?_⟩
  · change #(S : Set M) ≤ _
    rw [e,← ej]
    exact (mk_union_le _ _).trans (add_le_of_le hj ha (mk_range_le.trans hi))
  · rintro ⟨n,j⟩
    have eq : A ∪ a '' {i | r i (n,j)} =
        B n ∪ g (stages n) '' {k | WellOrderingRel k j} := by
      ext x
      rw [mem_union,mem_union,prefix_mem]
      constructor
      · rintro (hx | ⟨⟨m,k⟩,hr,he⟩)
        · exact .inl (.inl hx)
        cases hr with
        | left _ _ hl => exact .inl (.inr ⟨m,k,hl,he⟩)
        | right _ hl => exact .inr ⟨k,hl,he⟩
      · rintro ((hx | ⟨m,k,hl,he⟩) | ⟨k,hl,he⟩)
        · exact .inl hx
        · exact .inr ⟨(m,k),Prod.Lex.left _ _ hl,he⟩
        · exact .inr ⟨(n,k),Prod.Lex.right _ hl,he⟩
    rw [eq]
    exact (hg (stages n)).1 j

end JointFoundations.FND03
