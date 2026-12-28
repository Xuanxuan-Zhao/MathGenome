import Mathlib.Tactic.FinCases
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.OExchange
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Unary
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Bases
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.AclLaws

open FirstOrder FirstOrder.Language Set Cardinal
universe u v w
namespace JointFoundations.FND03
variable {L : Language.{u,v}} {M : Type w} [L.Structure M] {A : Set M}

lemma solutionsDef {n : ℕ} (p : TupleFormula L (n+1)) (a : Fin n → M)
    (ha : range a ⊆ A) : A.Definable₁ L (unarySolutions p a) := by
  let g : Fin (n+1) → A ⊕ Fin 1 := Fin.cons (.inr 0)
    (fun i => .inl ⟨a i, ha (mem_range_self i)⟩)
  apply definable_iff_exists_formula_sum.mpr
  refine ⟨p.relabel g, Set.ext fun t => ?_⟩
  change p.Realize (Fin.cons (t 0) a) ↔ (p.relabel g).Realize (Sum.elim Subtype.val t)
  rw [Formula.realize_relabel]
  have e : Sum.elim Subtype.val t ∘ g = Fin.cons (t 0) a := by
    funext i
    cases i using Fin.cases <;> simp [g]
  rw [e]

lemma dcl_subset_acl [Nonempty M] : dcl L A ⊆ acl L A := by
  classical
  intro x hx
  change A.Definable L {t : Fin 1 → M | t 0 = x} at hx
  obtain ⟨s,hs,hd⟩ := definable_iff_finitely_definable.mp hx
  obtain ⟨p,hp⟩ := definable_iff_exists_formula_sum.mp hd
  let e := Fintype.equivFin ↥s
  let g : ↥s ⊕ Fin 1 → Fin (Fintype.card ↥s + 1) :=
    Sum.elim (fun i => (e i).succ) (fun _ => 0)
  let a := fun i => (e.symm i).val
  have eq : unarySolutions (p.relabel g) a = {x} := by
    ext y
    change (p.relabel g).Realize (Fin.cons y a) ↔ y = x
    have h : Fin.cons y a ∘ g = Sum.elim Subtype.val (fun _ : Fin 1 => y) := by
      funext i
      cases i <;> simp [g,a]
    rw [Formula.realize_relabel,h]
    exact (Set.ext_iff.mp hp (fun _ => y)).symm
  refine ⟨_,p.relabel g,a,range_subset_iff.mpr (fun i => hs (e.symm i).property),?_⟩
  rw [eq]
  exact ⟨rfl,finite_singleton _⟩

variable [LinearOrder M]

lemma finiteDefSubset (o : OMinimal L M) {S : Set M} (h : A.Definable₁ L S)
    (hs : S.Finite) : S ⊆ dcl L A := by
  induction hn : S.ncard using Nat.strong_induction_on generalizing S with
  | h n ih =>
    intro y hy
    obtain ⟨⟨x,hx,hmin⟩,_⟩ := finiteExtrema o.1 h hs ⟨y,hy⟩
    by_cases he : y = x
    · exact he.symm ▸ hx
    have h1 : A.Definable₁ L {x} := hx
    have lt : (S \ {x}).ncard < n := hn ▸ ncard_lt_ncard
      ⟨sdiff_subset,fun sub => (sub hmin.1).2 rfl⟩ hs
    exact ih _ lt (show A.Definable₁ L (S \ {x}) from Definable.sdiff h h1) (hs.subset sdiff_subset) rfl ⟨hy,he⟩

theorem acl_eq_dcl [Nonempty M] (o : OMinimal L M) (A : Set M) :
    acl L A = dcl L A := by
  refine Set.Subset.antisymm ?_ dcl_subset_acl
  rintro x ⟨_,p,a,ha,hx,hf⟩
  exact finiteDefSubset o (solutionsDef p a ha) hf hx

theorem card_dcl_le (o : OMinimal L M) (A : Set M) :
    lift.{max u v} #(dcl L A) ≤ max (lift.{max u v} #A) (max ℵ₀ (lift.{w} L.card)) := by
  have := o.1.1
  rw [← acl_eq_dcl o, ← Cardinal.add_eq_max' (le_max_left ℵ₀ (lift.{w} L.card))]
  exact card_acl_le L A

open Unary

/-- Replace the distinguished parameter by the first variable and retain
the least solution where it exists. At c the solution is unique. -/
lemma partialDefinition (o : OMinimal L M) {b c : M} (hb : b ∈ dcl L (insert c A)) :
    ∃ (D : Set M) (f : M → M), A.Definable₂ L (UnaryGraph D f) ∧ c ∈ D ∧ f c = b := by
  classical
  change (insert c A : Set M).Definable L {t : Fin 1 → M | t 0 = b} at hb
  obtain ⟨p,hp⟩ := definable_iff_exists_formula_sum.mp hb
  let g : ↥(insert c A : Set M) ⊕ Fin 1 → A ⊕ Fin 2 :=
    Sum.elim (fun i => if h : i.val = c then .inr 0 else
      .inl ⟨i.val, (mem_insert_iff.mp i.property).resolve_left h⟩) (fun _ => .inr 1)
  let R := fun x y : M => (p.relabel g).Realize (Sum.elim Subtype.val ![x,y])
  have hr : A.Definable₂ L {z | R z.1 z.2} := by
    apply definable_iff_exists_formula_sum.mpr
    refine ⟨p.relabel g, Set.ext fun t => ?_⟩
    change R (t 0) (t 1) ↔ _
    have e : ![t 0,t 1] = t := by funext i; fin_cases i <;> rfl
    unfold R
    rw [e]
    rfl
  have hc (y : M) : R c y ↔ y = b := by
    have e : Sum.elim Subtype.val ![c,y] ∘ g =
        Sum.elim Subtype.val (fun _ : Fin 1 => y) := by
      funext i
      cases i with
      | inl i => by_cases h : i.val = c <;> simp [g,h]
      | inr => rfl
    unfold R
    rw [Formula.realize_relabel,e]
    exact (Set.ext_iff.mp hp (fun _ => y)).symm
  let G := fun x y => R x y ∧ ∀ z, R x z → y ≤ z
  have hd : A.Definable₂ L {z | G z.1 z.2} := by
    change Form L A (fun t : Fin 2 → M => R (t 0) (t 1) ∧ ∀ z, R (t 0) z → t 1 ≤ z)
    apply conjF (binaryF (R := R) hr _ _)
    apply allF
    exact impF (binaryF (R := R) hr _ _) (leF o _ _)
  let D := {x | ∃ y, G x y}
  let f := fun x => if h : x ∈ D then Classical.choose (show ∃ y, G x y from h) else b
  have hf (x) (h : x ∈ D) : G x (f x) := by
    simp only [f,dite_eq_left h]
    exact Classical.choose_spec (show ∃ y, G x y from h)
  have dc : c ∈ D := ⟨b,(hc b).mpr rfl,fun z hz => le_of_eq ((hc z).mp hz).symm⟩
  refine ⟨D,f,?_,dc,(hc _).mp (hf c dc).1⟩
  have e : UnaryGraph D f = {z | G z.1 z.2} := by
    ext ⟨x,y⟩
    change x ∈ D ∧ y = f x ↔ G x y
    constructor
    · rintro ⟨h,rfl⟩
      exact hf x h
    · intro h
      have hx : x ∈ D := ⟨y,h⟩
      exact ⟨hx,le_antisymm (h.2 _ (hf x hx).1) ((hf x hx).2 _ h.1)⟩
  rwa [e]

theorem dclExchange (o : OMinimal L M) {b c : M}
    (hb : b ∈ dcl L (insert c A)) (hn : b ∉ dcl L A) : c ∈ dcl L (insert b A) := by
  let : TopologicalSpace M := Preorder.topology M
  have : OrderTopology M := ⟨rfl⟩
  obtain ⟨D,f,h,dc,fc⟩ := partialDefinition o hb
  obtain ⟨P,_,hp,_,prep⟩ := unaryPartition o h
  obtain ⟨S,hs,hc⟩ := mem_sUnion.mp (show c ∈ ⋃₀ P by rwa [hp])
  have sub : S ⊆ D := hp ▸ subset_sUnion_of_mem hs
  obtain ⟨hd,_,_,k,hk⟩ := prep S hs
  by_cases he : k = .eq
  · have eq : f '' S = {b} := by
      refine Set.Subset.antisymm ?_ (singleton_subset_iff.mpr (mem_image_of_mem f hc |> fun h => fc ▸ h))
      rintro _ ⟨x,hx,rfl⟩
      change f x = b
      rw [← fc]
      rcases lt_trichotomy x c with l|rfl|l
      · exact compare_eq_iff_eq.mp ((hk x hx c hc l).trans he)
      · rfl
      · exact (compare_eq_iff_eq.mp ((hk c hc x hx l).trans he)).symm
    apply (hn _).elim
    change A.Definable₁ L {b}
    rw [← eq]
    exact imageDef h hd sub
  have eq : S ∩ f ⁻¹' {b} = {c} := by
    refine Set.Subset.antisymm ?_ (singleton_subset_iff.mpr (show c ∈ S ∩ f ⁻¹' {b} from ⟨hc,fc⟩))
    rintro x ⟨hx,hfx⟩
    have e : f x = f c := Eq.trans hfx fc.symm
    rcases lt_trichotomy x c with l|rfl|l
    · exact (he ((hk x hx c hc l).symm.trans (compare_eq_iff_eq.mpr e))).elim
    · rfl
    · exact (he ((hk c hc x hx l).symm.trans (compare_eq_iff_eq.mpr e.symm))).elim
  change (insert b A : Set M).Definable₁ L {c}
  rw [← eq]
  exact preDef (Definable.mono h (subset_insert b A)) (Definable.mono hd (subset_insert b A))
    (Definable.singleton_of_mem L (mem_insert b A)) sub

theorem dclGeometry (o : OMinimal L M) : IsPregeometryOn univ (dcl L (M := M)) where
  bounded _ := subset_univ _
  extensive _ := fun _ hx => Definable.singleton_of_mem L hx
  trans := by
    have := o.1.1
    intro X Y _ _ sub
    simp only [← acl_eq_dcl o] at sub ⊢
    exact (acl_mono L sub).trans (acl_idem L Y).le
  finitary := by
    have := o.1.1
    intro X x _ hx
    rw [← acl_eq_dcl o] at hx
    obtain ⟨B,hf,hs,hb⟩ := (acl_finite_character L X x).mp hx
    exact ⟨B,hs,hf,acl_eq_dcl o B ▸ hb⟩
  exchange _ _ _ := dclExchange o

/-- An independent selection of coordinates uses each value at most once.
Taking its set of values thus counts precisely its length. -/
noncomputable def tupleRank (L : Language.{u,v}) {M : Type w} [L.Structure M]
    (A : Set M) {n : ℕ} (t : Fin n → M) : ℕ :=
  sSup {k | ∃ I ⊆ range t, ClIndependent (fun X => dcl L (X ∪ A)) I ∧ I.ncard = k}

theorem tupleRank_spec (o : OMinimal L M) (A : Set M) {n : ℕ} (t : Fin n → M) :
    let P := fun I => I ⊆ range t ∧ ClIndependent (fun X => dcl L (X ∪ A)) I
    (∃ I, Maximal P I) ∧ ∀ I, Maximal P I →
      range t ⊆ dcl L (I ∪ A) ∧ tupleRank L A t = I.ncard := by
  let cl := fun X => dcl L (X ∪ A) ∩ range t
  have g : IsPregeometryOn (range t) cl :=
    (dclGeometry o).induced (subset_univ _) (subset_univ _)
  have ind {I : Set M} (hi : I ⊆ range t) :
      ClIndependent (fun X => dcl L (X ∪ A)) I ↔ ClIndependent cl I :=
    ⟨fun h x hx hm => h x hx hm.1, fun h x hx hm => h x hx ⟨hm,hi hx⟩⟩
  constructor
  · obtain ⟨B,_,hb,bi,span⟩ := g.extendBasis (empty_subset _) (by intro x hx; cases hx)
    refine ⟨B,⟨hb,(ind hb).mpr bi⟩,?_⟩
    intro J hj sub x hx
    by_contra hn
    apply (ind hj.1).mp hj.2 x hx
    exact g.mono (show B ⊆ J \ {x} by grind) (sdiff_subset.trans hj.1) (span (hj.1 hx))
  intro I hi
  obtain ⟨sub,indI⟩ := hi.prop
  obtain ⟨B,hIB,hb,bi,span⟩ := g.extendBasis sub ((ind sub).mp indI)
  have hBI : B ⊆ I := hi.2 ⟨hb,(ind hb).mpr bi⟩ hIB
  have sp : range t ⊆ cl I := span.trans (g.mono hBI sub)
  refine ⟨sp.trans inter_subset_left, IsGreatest.csSup_eq ?_⟩
  refine ⟨⟨I,sub,indI,rfl⟩,?_⟩
  rintro k ⟨J,hj,ji,rfl⟩
  have fin := (finite_range t).subset sub
  have bound := g.finiteComparison hj ((ind hj).mp ji) sub fin (hj.trans sp)
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp bound
  have := fin.to_subtype
  exact Nat.card_le_card_of_injective e e.injective

end JointFoundations.FND03
