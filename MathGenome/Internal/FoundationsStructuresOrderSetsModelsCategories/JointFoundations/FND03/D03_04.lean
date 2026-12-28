import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Derivative
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.RankTransport
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.D03_04
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language Cardinal Set CantorBendixson
universe u v w z i t
namespace JointFoundations.FND03
open private split_basic basic_realized from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Derivative

theorem saturatedRankComparison :
  ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M]
    {N : Type z} [L.Structure N] [Nonempty N] {κ : Cardinal.{t}},
    IsSaturated L M (ℵ₀ : Cardinal.{0}) → IsSaturated L N κ →
    ∀ (e : M ↪ₑ[L] N) {n : ℕ} (p : TypesOver L (univ : Set M) n) (a : Ordinal.{i}),
    p ∈ cbStage _ a ↔
      ∀ φ : L[[(univ : Set M)]].Formula (Fin n), Formula.equivSentence φ ∈ p.toTheory →
        rankGEOver L univ {x : Fin n → N |
          Formula.Realize (BoundedFormula.constantsVarsEquiv φ)
            (Sum.elim (fun m => e m.val) x)} a := by
  intro L M _ _ N _ _ κ sm sn e n p a
  rw [mem_cbStage_iff]
  apply forall_congr'
  intro φ
  apply forall_congr'
  intro _
  let ψ : L.Formula ((univ : Set M) ⊕ Fin n) := BoundedFormula.constantsVarsEquiv φ
  let X := {x : Fin n → N | ψ.Realize (Sum.elim (fun m => e m.val) x)}
  have d : (range e).Definable L X := by
    rw [definable_iff_exists_formula_sum]
    let k : ↥(univ : Set M) → ↥(range e) := fun m => ⟨e m.val,mem_range_self _⟩
    refine ⟨ψ.relabel (Sum.map k id), ?_⟩
    ext x
    simp only [X, mem_ofPred_eq, Formula.realize_relabel]
    apply iff_of_eq
    apply congrArg ψ.Realize
    funext j
    cases j <;> rfl
  refine Iff.trans ?_ (rankGEOver_trace sm sn e X d a).symm
  suffices h : (fun x : Fin n → M => e ∘ x) ⁻¹' X = {x | φ.Realize x} by rw [h]
  ext x
  change ψ.Realize (Sum.elim (fun m => e m.val) (e ∘ x)) ↔ φ.Realize x
  have eq : Sum.elim (fun m : (univ : Set M) => e m.val) (e ∘ x) =
      e ∘ Sum.elim Subtype.val x := by funext j; cases j <;> rfl
  rw [eq, e.map_formula]
  exact BoundedFormula.realize_constantsVarsEquiv

variable {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M]
  {A B : Set M} {n : ℕ}

private lemma liftBasic (h : A ⊆ B) (φ : L[[A]].Formula (Fin n)) :
    ∃ ψ : L[[B]].Formula (Fin n),
      typeBasic (namedTheory L B) ψ =
        restrictParameters h ⁻¹' typeBasic (namedTheory L A) φ ∧
      {x : Fin n → M | ψ.Realize x} = {x | φ.Realize x} := by
  let g := (L.lhomWithConstantsMap (Set.inclusion h)).addConstants (Fin n)
  let σ := g.onSentence (Formula.equivSentence φ)
  refine ⟨Formula.equivSentence.symm σ, ?_, ?_⟩
  · rw [typeBasic_eq, Equiv.apply_symm_apply]
    rfl
  · ext x
    let := constantsOn.structure x
    exact (Formula.realize_equivSentence_symm M σ x).trans
      ((g.realize_onSentence M _).trans (Formula.realize_equivSentence M φ))

theorem rankSuccessorExtension :
  ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M]
    {A : Set M} {n : ℕ} (p : TypesOver L A n) (a : Ordinal.{w}),
    typeMorleyRankGE L p (a+1) ↔
      ∃ (B : Set M) (h : A ⊆ B) (q : TypesOver L B n),
        restrictParameters h q = p ∧
        q ∈ derivedSet {r : TypesOver L B n | typeMorleyRankGE L r a} := by
  intro L M _ _ A n p a
  constructor
  · intro hp
    let U : Set M := univ
    let h : A ⊆ U := subset_univ _
    let f : TypesOver L U n → TypesOver L A n := restrictParameters h
    have cont : Continuous f := by
      apply (typeBasic_basis _ _).continuous_iff.mpr
      rintro _ ⟨φ,rfl⟩
      obtain ⟨ψ,he,_⟩ := liftBasic h φ
      unfold f
      rw [← he]
      exact (typeBasic_clopen _ _).isOpen
    let K := cbStage (TypesOver L U n) (a+1)
    have hc : IsClosed (f '' K) := ((cbStage_closed _).isCompact.image cont).isClosed
    have mem : p ∈ f '' K := by
      by_contra hn
      obtain ⟨_,⟨φ,rfl⟩,hφ,hs⟩ := (typeBasic_basis _ n).exists_subset_of_mem_open
        (show p ∈ (f '' K)ᶜ from hn) hc.isOpen_compl
      obtain ⟨ψ,he,hr⟩ := liftBasic h φ
      have rank : rankGEOver L U {x : Fin n → M | ψ.Realize x} (a+1) := by
        rw [hr]
        exact hp φ hφ
      obtain ⟨q,hq,hk⟩ := (rankGEOver_iff_meets L U ψ _).mp rank
      rw [he] at hq
      exact hs hq ⟨q,hk,rfl⟩
    obtain ⟨q,hq,eq⟩ := mem
    refine ⟨U,h,q,eq,?_⟩
    unfold K at hq
    rw [cbStage_succ] at hq
    have eqs : {r : TypesOver L U n | typeMorleyRankGE L r a} = cbStage _ a := by
      ext r
      exact (mem_cbStage_iff L r a).symm
    rw [eqs]
    exact hq.1
  · rintro ⟨B,h,q,rfl,ha⟩ φ hφ
    obtain ⟨ψ,he,hr⟩ := liftBasic h φ
    have hψ : q ∈ typeBasic (namedTheory L B) ψ := by rw [he]; exact hφ
    let S := {r : TypesOver L B n | typeMorleyRankGE L r a}
    have hq : q ∈ S := by
      intro θ ht
      obtain ⟨r,⟨hr',hs⟩,_⟩ := accPt_iff_nhds.mp ha _
        ((typeBasic_clopen (namedTheory L B) θ).isOpen.mem_nhds ht)
      exact hs θ hr'
    obtain ⟨g,hg,hd⟩ := split_basic (s := S) (φ := ψ) ⟨q,hψ,ha,hq⟩
    unfold formulaMorleyRankGE
    rw [← hr, morleyRankGE_add_one]
    let T := namedTheory L B
    refine ⟨fun i => {x | (g i).Realize x}, fun i => ⟨?_, ?_, ?_⟩, ?_⟩
    · intro x hx
      exact (typeOf_mem_typeBasic T x ψ).mp
        ((hg i).1 ((typeOf_mem_typeBasic T x (g i)).mpr hx))
    · exact (show B.Definable L {x : Fin n → M | (g i).Realize x} from
        ⟨g i,rfl⟩).mono (subset_univ _)
    · obtain ⟨r,hr',hs⟩ := (hg i).2
      exact hs (g i) hr'
    · intro i j ne
      exact disjoint_left.mpr fun x hi hj => disjoint_left.mp (hd ne)
        ((typeOf_mem_typeBasic T x (g i)).mpr hi) ((typeOf_mem_typeBasic T x (g j)).mpr hj)

section Equality
variable {P : Type w} [Language.empty.Structure P]

private lemma homogeneousOutside {S : Set P} {D : Set (Fin 1 → P)}
    (hd : S.Definable Language.empty D) {x y : Fin 1 → P}
    (hx : x 0 ∉ S) (hy : y 0 ∉ S) (h : x ∈ D) : y ∈ D := by
  classical
  obtain ⟨φ,rfl⟩ := definable_iff_exists_formula_sum.mp hd
  let e : P ≃[Language.empty] P := { toEquiv := Equiv.swap (x 0) (y 0) }
  have eq : e.toElementaryEmbedding ∘ Sum.elim (Subtype.val : S → P) x =
      Sum.elim Subtype.val y := by
    funext j
    cases j with
    | inl s =>
      exact Equiv.swap_apply_of_ne_of_ne (fun he => hx (he ▸ s.property))
        (fun he => hy (he ▸ s.property))
    | inr i =>
      rw [Fin.eq_zero i]
      exact Equiv.swap_apply_left _ _
  have ht := (e.toElementaryEmbedding.map_formula φ (Sum.elim Subtype.val x)).mpr h
  rw [eq] at ht
  exact ht

private lemma rankOneCofinite [Nonempty P] {D : Set (Fin 1 → P)}
    (hd : (univ : Set P).Definable Language.empty D)
    (hr : morleyRankGE Language.empty D 1) :
    ∃ S : Set P, S.Finite ∧ ∀ y : Fin 1 → P, y 0 ∉ S → y ∈ D := by
  obtain ⟨s,_,hs⟩ := definable_iff_finitely_definable.mp hd
  rw [← zero_add (1 : Ordinal.{w})] at hr
  obtain ⟨F,hF,dis⟩ := (morleyRankGE_add_one _ _ 0).mp hr
  choose x hx using fun i => (morleyRankGE_zero _ _).mp (hF i).2.2
  have inj : Function.Injective (fun i => x i 0) := by
    intro i j he
    have eq : x i = x j := by funext k; rw [Fin.eq_zero k]; exact he
    by_contra ne
    exact disjoint_left.mp (dis ne) (hx i) (eq.symm ▸ hx j)
  have ex : ∃ i, x i 0 ∉ (s : Set P) := by
    by_contra! hn
    exact (infinite_range_of_injective inj) (s.finite_toSet.subset (range_subset_iff.mpr hn))
  obtain ⟨i,hi⟩ := ex
  exact ⟨s,s.finite_toSet,fun y hy => homogeneousOutside hs hi hy ((hF i).1 (hx i))⟩

end Equality

theorem equalityRankExample :
  ∀ (M : Type w) [Language.empty.Structure M] [Infinite M],
    ∃ p : TypesOver Language.empty (∅ : Set M) 1,
      (∀ q : TypesOver Language.empty (∅ : Set M) 1, q = p) ∧
      IsIsolatedType p ∧ HasTypeMorleyRank Language.empty p 1 := by
  intro M _ _
  let T := namedTheory Language.empty (∅ : Set M)
  let p : TypesOver Language.empty (∅ : Set M) 1 :=
    T.typeOf (fun _ => Classical.arbitrary M)
  have all (φ : TupleFormula Language.empty[[(∅ : Set M)]] 1)
      (h : (typeBasic T φ).Nonempty) : ∀ x : Fin 1 → M, φ.Realize x := by
    obtain ⟨y,hy⟩ := (basic_realized _).mp h
    exact fun x => homogeneousOutside
      (show (∅ : Set M).Definable Language.empty {z : Fin 1 → M | φ.Realize z}
        from ⟨φ,rfl⟩) (x := y) (y := x) (by simp) (by simp) hy
  have uniq (q : TypesOver Language.empty (∅ : Set M) 1) : q = p := by
    by_contra ne
    obtain ⟨φ,hq,hp,hd⟩ := typeBasic_separates q p ne
    exact disjoint_left.mp hd ((typeOf_mem_typeBasic T _ φ).mpr
      (all φ ⟨q,hq⟩ (fun _ => Classical.arbitrary M))) hp
  refine ⟨p,uniq,?_,?_,?_⟩
  · apply (isolated_iff_open p).mpr
    have eq : ({p} : Set (TypeSpace T 1)) = Set.univ :=
      eq_univ_of_forall fun q => uniq q
    rw [eq]
    exact isOpen_univ
  · intro φ hφ
    let f := Infinite.natEmbedding M
    unfold formulaMorleyRankGE
    rw [← zero_add (1 : Ordinal.{w})]
    apply (morleyRankGE_add_one _ _ 0).mpr
    refine ⟨fun i => {x | x 0 ∈ ({f i} : Set M)}, fun i =>
      ⟨fun x _ => all φ ⟨p,hφ⟩ x, Definable.singleton_of_mem _ (mem_univ _),
        (morleyRankGE_zero _ _).mpr ⟨fun _ => f i,rfl⟩⟩, ?_⟩
    intro i j ne
    exact disjoint_left.mpr fun x (hi : x 0 = f i) (hj : x 0 = f j) =>
      ne (f.injective (hi.symm.trans hj))
  · intro hr
    have ht : p ∈ typeBasic T (⊤ : TupleFormula Language.empty[[(∅ : Set M)]] 1) := by
      rw [(typeBasic_boolean T ⊤ ⊤).2.2.2.1]
      exact mem_univ _
    obtain ⟨D,hD,hd⟩ := (morleyRankGE_add_one _ _ 1).mp (hr ⊤ ht)
    obtain ⟨S,hs,hs'⟩ := rankOneCofinite (hD 0).2.1 (hD 0).2.2
    obtain ⟨R,hr',hr''⟩ := rankOneCofinite (hD 1).2.1 (hD 1).2.2
    obtain ⟨x,hx⟩ := (hs.union hr').exists_notMem
    exact disjoint_left.mp (hd Nat.zero_ne_one) (hs' (fun _ => x) (fun h => hx (.inl h)))
      (hr'' (fun _ => x) (fun h => hx (.inr h)))

end JointFoundations.FND03
