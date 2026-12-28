import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Cells

open FirstOrder Set
universe u v w
namespace JointFoundations.FND03

def isOMinimal (L : Language.{u,v}) (M : Type w) [L.Structure M] [LinearOrder M] : Prop :=
  OMinimal L M

def decompositionAt (L : Language.{u,v}) {M : Type w} [L.Structure M]
    [LinearOrder M] [TopologicalSpace M] [OrderTopology M] (A : Set M) (n : ℕ) : Prop :=
  ∀ (S : Set (Set (Power M n))) (G : Set (Set (Power M n) × (Power M n → M))),
    S.Finite → G.Finite → (∀ D ∈ S, A.Definable L D) →
    (∀ g ∈ G, DefScalar L A g.1 g.2) →
    ∃ P, Cylindrical L A P ∧ (∀ D ∈ S, Compatible P D) ∧
      ∀ g ∈ G, Compatible P g.1 ∧ ContinuousOnCells P g.1 g.2

def uniformFinitenessAt (L : Language.{u,v}) {M : Type w} [L.Structure M]
    (A : Set M) (n : ℕ) : Prop :=
  ∀ Y : Set (Power M (n+1)), A.Definable L Y → ∃ N, FiberBound Y N

variable {L : Language.{u,v}} {M : Type w} [L.Structure M] [LinearOrder M] {A S : Set M}

omit [LinearOrder M] in
private lemma avoidRelation (hS : A.Definable₁ L S) (R : M → M → Prop)
    (hR : A.Definable L {x : Fin 2 → M | R (x 0) (x 1)}) :
    A.Definable₁ L {x | ∀ y ∈ S, ¬ R x y} := by
  unfold Set.Definable₁ at *
  have h := ((hR.inter (hS.preimage_comp (fun _ : Fin 1 => (1 : Fin 2)))).image_comp
    (fun _ : Fin 1 => (0 : Fin 2))).compl
  convert h using 1
  ext x
  change (∀ y ∈ S, ¬ R (x 0) y) ↔
    ¬ ∃ v : Fin 2 → M, (R (v 0) (v 1) ∧ v 1 ∈ S) ∧ (fun _ : Fin 1 => v 0) = x
  constructor
  · rintro hx ⟨v, ⟨hr, hs⟩, rfl⟩
    exact hx _ hs hr
  · intro hx y hy hr
    refine hx ⟨![x 0, y], ⟨hr, hy⟩, ?_⟩
    funext i
    rw [Subsingleton.elim i 0]
    rfl

lemma definableBounds (ho : OrderedExpansion L M) (hS : A.Definable₁ L S) :
    A.Definable₁ L (lowerBounds S) ∧ A.Definable₁ L (upperBounds S) := by
  have h : A.Definable L {x : Fin 2 → M | x 0 < x 1} :=
    Set.Definable.mono ho.2.2.2.2 (empty_subset A)
  have lo := avoidRelation hS (fun x y => y < x)
    (h.preimage_comp (![1, 0] : Fin 2 → Fin 2))
  have hi := avoidRelation hS (fun x y => x < y) h
  constructor
  · convert lo using 1
    ext x
    simp [lowerBounds, not_lt]
  · convert hi using 1
    ext x
    simp [upperBounds, not_lt]

theorem definableEndpoints (ho : OrderedExpansion L M) {A S : Set M} (hS : A.Definable₁ L S)
    (x : M) (hx : IsGLB S x ∨ IsLUB S x) : x ∈ dcl L A := by
  obtain ⟨hl, hu⟩ := definableBounds ho hS
  change A.Definable₁ L {x}
  rcases hx with hx | hx
  · have e : {x} = lowerBounds S ∩ upperBounds (lowerBounds S) := by
      ext y
      exact ⟨fun h => (mem_singleton_iff.mp h).symm ▸ hx,
        fun h => IsGreatest.unique h hx⟩
    rw [e]
    exact Set.Definable.inter hl (definableBounds ho hl).2
  · have e : {x} = upperBounds S ∩ lowerBounds (upperBounds S) := by
      ext y
      exact ⟨fun h => (mem_singleton_iff.mp h).symm ▸ hx,
        fun h => IsLeast.unique h hx⟩
    rw [e]
    exact Set.Definable.inter hu (definableBounds ho hu).1

theorem finiteExtrema (ho : OrderedExpansion L M) {A S : Set M} (hS : A.Definable₁ L S)
    (hf : S.Finite) (hne : S.Nonempty) :
    (∃ x ∈ dcl L A, IsLeast S x) ∧ (∃ x ∈ dcl L A, IsGreatest S x) := by
  obtain ⟨x, hx, hmin⟩ := Set.exists_min_image S id hf hne
  obtain ⟨y, hy, hmax⟩ := Set.exists_max_image S id hf hne
  have l : IsLeast S x := ⟨hx, fun z hz => hmin z hz⟩
  have u : IsGreatest S y := ⟨hy, fun z hz => hmax z hz⟩
  exact ⟨⟨x, definableEndpoints ho hS x (.inl l.isGLB), l⟩,
    ⟨y, definableEndpoints ho hS y (.inr u.isLUB), u⟩⟩

lemma image_openInterval (a b : WithBotTop M) :
    WithBotTop.coe '' openInterval a b = Ioo a b := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · intro hz
    cases z using WithBotTop.rec with
    | bot => exact (not_lt_bot hz.1).elim
    | top => exact (not_top_lt hz.2).elim
    | coe x => exact ⟨x, hz, rfl⟩

private lemma pieceBounds [DenselyOrdered M] [NoMinOrder M] [NoMaxOrder M] [Nonempty M]
    (h : LinePiece S) :
    ∃ a b : WithBotTop M, IsGLB (WithBotTop.coe '' S) a ∧ IsLUB (WithBotTop.coe '' S) b := by
  rcases h with ⟨x, rfl⟩ | ⟨a, b, hab, rfl⟩
  · rw [image_singleton]
    exact ⟨_, _, isGLB_singleton, isLUB_singleton⟩
  · rw [image_openInterval]
    exact ⟨a, b, isGLB_Ioo hab, isLUB_Ioo hab⟩

theorem noUnrealizedCuts (ho : OMinimal L M) {A S : Set M} (hS : A.Definable₁ L S) :
    ∃ a b : WithBotTop M, IsGLB (WithBotTop.coe '' S) a ∧ IsLUB (WithBotTop.coe '' S) b := by
  obtain ⟨P, hf, hp, rfl⟩ := ho.2 A S hS
  obtain ⟨hne, hd, hl, hu, _⟩ := ho.1
  clear hS
  induction P, hf using Set.Finite.induction_on with
  | empty =>
    rw [sUnion_empty, image_empty]
    exact ⟨_, _, isGLB_empty, isLUB_empty⟩
  | @insert T P _ _ ih =>
    obtain ⟨a, b, ha, hb⟩ := pieceBounds (hp T (mem_insert _ _))
    obtain ⟨c, d, hc, hd'⟩ := ih (fun U hU => hp U (mem_insert_of_mem _ hU))
    rw [sUnion_insert, image_union]
    exact ⟨_, _, ha.union hc, hb.union hd'⟩

lemma OrderedExpansion.ofSymbol [Nonempty M] [DenselyOrdered M] [NoMinOrder M] [NoMaxOrder M]
    (R : L.Relations 2) (h : ∀ v : Fin 2 → M, Language.Structure.RelMap R v ↔ v 0 < v 1) :
    OrderedExpansion L M := by
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  unfold Set.Definable₂
  rw [Set.empty_definable_iff]
  refine ⟨R.formula Language.Term.var, ?_⟩
  ext v
  change v 0 < v 1 ↔ (R.formula Language.Term.var).Realize v
  rw [Language.Formula.realize_rel]
  exact (h v).symm

lemma definableFiniteEndpoint (ho : OrderedExpansion L M) (hS : A.Definable₁ L S)
    (x : M) (hx : IsGLB (WithBotTop.coe '' S) (WithBotTop.coe x) ∨
      IsLUB (WithBotTop.coe '' S) (WithBotTop.coe x)) : x ∈ dcl L A := by
  apply definableEndpoints ho hS
  rcases hx with h | h
  · left
    refine ⟨fun y hy => WithBotTop.coe_le_coe.mp (h.1 (mem_image_of_mem _ hy)), ?_⟩
    intro z hz
    apply WithBotTop.coe_le_coe.mp
    apply h.2
    rintro _ ⟨y, hy, rfl⟩
    exact WithBotTop.coe_le_coe.mpr (hz hy)
  · right
    refine ⟨fun y hy => WithBotTop.coe_le_coe.mp (h.1 (mem_image_of_mem _ hy)), ?_⟩
    intro z hz
    apply WithBotTop.coe_le_coe.mp
    apply h.2
    rintro _ ⟨y, hy, rfl⟩
    exact WithBotTop.coe_le_coe.mpr (hz hy)

end JointFoundations.FND03
