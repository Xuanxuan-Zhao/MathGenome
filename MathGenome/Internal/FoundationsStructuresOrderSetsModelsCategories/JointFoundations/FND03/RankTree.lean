import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Rank
import Mathlib.SetTheory.Ordinal.Family

open FirstOrder Set
universe u v w
namespace JointFoundations.FND03
variable {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M]
  {n : ℕ} {X Y : Set (Fin n → M)} {α β : Ordinal.{w}}

theorem morleyRankGE_mono (h : X ⊆ Y) (r : morleyRankGE L X α) :
    morleyRankGE L Y α := by
  induction α using Ordinal.limitRecOn with
  | zero => exact (morleyRankGE_zero ..).2 (((morleyRankGE_zero ..).1 r).mono h)
  | add_one a _ =>
    obtain ⟨D, d, p⟩ := (morleyRankGE_add_one ..).1 r
    exact (morleyRankGE_add_one ..).2 ⟨D, fun i => ⟨(d i).1.trans h, (d i).2⟩, p⟩
  | limit a ha ih =>
    exact (morleyRankGE_limit _ _ _ ha).2 fun b hb =>
      ih b hb ((morleyRankGE_limit _ _ _ ha).1 r b hb)

theorem morleyRankGE_anti (h : β ≤ α) (r : morleyRankGE L X α) :
    morleyRankGE L X β := by
  induction α using Ordinal.limitRecOn with
  | zero => rwa [le_antisymm h bot_le]
  | add_one a ih =>
    rcases h.eq_or_lt with e | lt
    · rwa [e]
    obtain ⟨D, d, _⟩ := (morleyRankGE_add_one ..).1 r
    exact ih (Order.lt_succ_iff.mp lt) (morleyRankGE_mono (d 0).1 (d 0).2.2)
  | limit a ha _ =>
    rcases h.eq_or_lt with e | lt
    · rwa [e]
    exact (morleyRankGE_limit _ _ _ ha).1 r β lt

private theorem rankPieces {D : ℕ → Set (Fin n → M)}
    (d : ∀ i, (univ : Set M).Definable L (D i))
    (p : Pairwise (fun i j => Disjoint (D i) (D j)))
    (x : (univ : Set M).Definable L X)
    (h : {i | morleyRankGE L (D i ∩ X) α}.Infinite) :
    morleyRankGE L X (α + 1) := by
  let e := h.natEmbedding _
  refine (morleyRankGE_add_one ..).2 ⟨fun i => D (e i) ∩ X,
    fun i => ⟨inter_subset_right, (d _).inter x, (e i).property⟩, ?_⟩
  intro i j hij
  exact (p (show (e i).val ≠ (e j).val from fun eq =>
    hij (e.injective (Subtype.ext eq)))).mono inter_subset_left inter_subset_left

theorem morleyRankGE_union (x : (univ : Set M).Definable L X)
    (y : (univ : Set M).Definable L Y) :
    morleyRankGE L (X ∪ Y) α ↔ morleyRankGE L X α ∨ morleyRankGE L Y α := by
  refine ⟨?_, Or.rec (morleyRankGE_mono subset_union_left)
    (morleyRankGE_mono subset_union_right)⟩
  intro r
  induction α using Ordinal.limitRecOn generalizing X Y with
  | zero => simpa only [morleyRankGE_zero, union_nonempty] using r
  | add_one a ih =>
    obtain ⟨D, d, p⟩ := (morleyRankGE_add_one ..).1 r
    have df := fun i => (d i).2.1
    by_cases h : {i | morleyRankGE L (D i ∩ X) a}.Infinite
    · exact .inl (rankPieces df p x h)
    right
    apply rankPieces df p y
    intro hf
    apply (infinite_univ (α := ℕ))
    apply ((not_infinite.mp h).union hf).subset
    intro i _
    apply ih ((df i).inter x) ((df i).inter y)
    rw [← inter_union_distrib_left, inter_eq_self_of_subset_left (d i).1]
    exact (d i).2.2
  | limit a ha ih =>
    simp only [morleyRankGE_limit _ _ a ha] at r ⊢
    by_contra! h
    obtain ⟨⟨b,hb,nb⟩, c,hc,nc⟩ := h
    have lt := max_lt hb hc
    exact (ih _ lt x y (r _ lt)).elim
      (fun t => nb (morleyRankGE_anti (le_max_left ..) t))
      (fun t => nc (morleyRankGE_anti (le_max_right ..) t))

omit [Nonempty M] in
private theorem definableFiniteUnion {S : Set (Set (Fin n → M))} (hs : S.Finite)
    (d : ∀ X ∈ S, (univ : Set M).Definable L X) :
    (univ : Set M).Definable L (⋃₀ S) := by
  induction S, hs using Set.Finite.induction_on with
  | empty => rw [sUnion_empty]; exact definable_empty
  | @insert A S _ _ ih =>
    rw [sUnion_insert]
    exact (d A (mem_insert ..)).union (ih fun B h => d B (mem_insert_of_mem _ h))

theorem morleyRankGE_sUnion {S : Set (Set (Fin n → M))} {α : Ordinal.{w}}
    (hs : S.Finite) (d : ∀ X ∈ S, (univ : Set M).Definable L X) :
    morleyRankGE L (⋃₀ S) α ↔ ∃ X ∈ S, morleyRankGE L X α := by
  refine ⟨?_, fun ⟨_,h,r⟩ => morleyRankGE_mono (subset_sUnion_of_mem h) r⟩
  induction S, hs using Set.Finite.induction_on with
  | empty =>
    rw [sUnion_empty]
    intro r
    exact (not_nonempty_empty ((morleyRankGE_zero ..).1
      (morleyRankGE_anti bot_le r))).elim
  | @insert A S _ hs ih =>
    have ds := fun B (h : B ∈ S) => d B (mem_insert_of_mem A h)
    rw [sUnion_insert, morleyRankGE_union (d A (mem_insert ..)) (definableFiniteUnion hs ds)]
    rintro (h|h)
    · exact ⟨A, mem_insert .., h⟩
    obtain ⟨B,hB,r⟩ := ih ds h
    exact ⟨B, mem_insert_of_mem _ hB, r⟩

theorem HasMorleyRank.unique (h : HasMorleyRank L X α) (k : HasMorleyRank L X β) :
    α = β := by
  rcases lt_trichotomy α β with lt | e | gt
  · exact (h.2 (morleyRankGE_anti (Order.succ_le_iff.mpr lt) k.1)).elim
  · exact e
  · exact (k.2 (morleyRankGE_anti (Order.succ_le_iff.mpr gt) h.1)).elim

theorem morleyRank_bounded (L : Language.{u,v}) (M : Type w) [L.Structure M] [Nonempty M] :
    ∃ γ : Ordinal.{w}, ∀ (n : ℕ) (X : Set (Fin n → M)) (α : Ordinal.{w}),
      HasMorleyRank L X α → α < γ := by
  let I := {p : (Σ n : ℕ, Set (Fin n → M)) // ∃ a, HasMorleyRank L p.2 a}
  let f : I → Ordinal.{w} := fun p => p.property.choose
  refine ⟨⨆ i, f i + 1, ?_⟩
  intro n X a h
  let i : I := ⟨⟨n, X⟩, a, h⟩
  have e : a = f i := h.unique i.property.choose_spec
  rw [e]
  exact Ordinal.lt_iSup_add_one f i

theorem infiniteRank_of_no_rank (x : X.Nonempty) (h : ¬ ∃ a, HasMorleyRank L X a) :
    HasInfiniteMorleyRank L X := by
  intro a
  induction a using Ordinal.limitRecOn with
  | zero => exact (morleyRankGE_zero ..).2 x
  | add_one b ih =>
    by_contra hn
    exact h ⟨b, ih, hn⟩
  | limit a ha ih => exact (morleyRankGE_limit _ _ _ ha).2 ih

theorem tree_of_infiniteRank (d : (univ : Set M).Definable L X)
    (r : HasInfiniteMorleyRank L X) :
    ∃ T : List Bool → Set (Fin n → M), T [] = X ∧ IsDefinableBinaryTree L T := by
  obtain ⟨γ, bound⟩ := morleyRank_bounded L M
  let I := {Y : Set (Fin n → M) // (univ : Set M).Definable L Y ∧ HasInfiniteMorleyRank L Y}
  have split : ∀ Y : I, ∃ f : Bool → I, (f false).val ⊆ Y.val ∧
      (f true).val ⊆ Y.val ∧ Disjoint (f false).val (f true).val := by
    intro Y
    obtain ⟨D, h, p⟩ := (morleyRankGE_add_one ..).1 (Y.property.2 (γ + 1))
    have inf (i : ℕ) : HasInfiniteMorleyRank L (D i) := by
      have hi := (h i).2.2
      apply infiniteRank_of_no_rank ((morleyRankGE_zero ..).1 (morleyRankGE_anti bot_le hi))
      rintro ⟨a, ha⟩
      exact ha.2 (morleyRankGE_anti (Order.succ_le_iff.mpr (bound n _ a ha)) hi)
    let node : ℕ → I := fun i => ⟨D i, (h i).2.1, inf i⟩
    exact ⟨fun b => if b then node 1 else node 0, (h 0).1, (h 1).1, p (show 0 ≠ 1 by decide)⟩
  choose f hf using split
  let F (s : List Bool) := s.foldl f (⟨X, d, r⟩ : I)
  refine ⟨fun s => (F s).val, rfl, fun s => ?_⟩
  refine ⟨(morleyRankGE_zero ..).1 ((F s).property.2 0), (F s).property.1, ?_⟩
  simpa only [F, List.foldl_append, List.foldl_cons, List.foldl_nil] using hf (F s)

/-- Right siblings along the left branch supply a countable splitting family. -/
theorem IsDefinableBinaryTree.infiniteRank {T : List Bool → Set (Fin n → M)}
    (h : IsDefinableBinaryTree L T) (s : List Bool) : HasInfiniteMorleyRank L (T s) := by
  intro a
  induction a using Ordinal.limitRecOn generalizing s with
  | zero => exact (morleyRankGE_zero ..).2 (h s).1
  | limit a ha ih => exact (morleyRankGE_limit _ _ _ ha).2 fun b hb => ih b hb s
  | add_one a ih =>
    let path : ℕ → List Bool := Nat.rec s (fun _ t => t ++ [false])
    let side (i : ℕ) := path i ++ [true]
    have down : Antitone (fun i => T (path i)) :=
      antitone_nat_of_succ_le fun i => (h (path i)).2.2.1
    have sub (i : ℕ) : T (side i) ⊆ T (path i) := (h (path i)).2.2.2.1
    have sep (i j : ℕ) (lt : i < j) : Disjoint (T (side i)) (T (side j)) :=
      (h (path i)).2.2.2.2.symm.mono_right ((sub j).trans (down (show i + 1 ≤ j from lt)))
    refine (morleyRankGE_add_one ..).2 ⟨fun i => T (side i), fun i =>
      ⟨(sub i).trans (down (Nat.zero_le i)), (h (side i)).2.1, ih (side i)⟩, ?_⟩
    intro i j ne
    exact (lt_or_gt_of_ne ne).elim (sep i j) fun lt => (sep j i lt).symm

theorem totallyTranscendental_iff_rank (L : Language.{u,v}) (M : Type w)
    [L.Structure M] [Nonempty M] :
    IsTotallyTranscendental L M ↔
      ∀ (n : ℕ) (X : Set (Fin n → M)), (univ : Set M).Definable L X →
        X.Nonempty → ∃ α, HasMorleyRank L X α := by
  constructor
  · intro tt n X d x
    by_contra hn
    obtain ⟨T, _, h⟩ := tree_of_infiniteRank d (infiniteRank_of_no_rank x hn)
    exact tt n T h
  · intro ranks n T h
    obtain ⟨a, r⟩ := ranks n (T []) (h []).2.1 (h []).1
    exact r.2 (h.infiniteRank [] (a + 1))

end JointFoundations.FND03
