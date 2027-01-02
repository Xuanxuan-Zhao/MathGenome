import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.C01_07
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.C01_04

namespace PC2D1.FND04.Search
open FirstOrder PC2D1.FND04.FOL Sequents ProofHeight
universe u v
variable {L : Language.{u,v}} [DecidableEq (Pure L)]

private theorem finiteRounds {α : Type*} (U : Finset α) (P M : Nat → α → Prop)
    (inside : ∀ n x, P n x → x ∈ U)
    (mono : ∀ n x, M n x → M (n+1) x)
    (base : ∀ x, P 0 x → M 0 x)
    (step : ∀ n k, (∀ x, P n x → M k x) → ∀ x, P (n+1) x → M (k+1) x)
    (n : Nat) (x : α) (h : P n x) : M (min U.card n) x := by
  classical
  have grow (i j : Nat) (ij : i ≤ j) (y : α) (m : M i y) : M j y := by
    induction ij with
    | refl => exact m
    | step _ ih => exact mono _ _ ih
  let T (i : Nat) := U.filter (M i)
  have plateau : ∃ k ≤ U.card, T (k+1) ⊆ T k := by
    by_contra! bad
    have growth (i : Nat) (hi : i ≤ U.card + 1) : i ≤ (T i).card := by
      induction i with
      | zero => omega
      | succ i ih =>
        have sub : T i ⊆ T (i+1) := by
          intro y hy
          obtain ⟨a,b⟩ := Finset.mem_filter.mp hy
          exact Finset.mem_filter.mpr ⟨a, mono i y b⟩
        have lt := Finset.card_lt_card (show T i ⊂ T (i+1) from ⟨sub, bad i (by omega)⟩)
        exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega)) lt)
    exact Nat.not_succ_le_self U.card ((growth _ le_rfl).trans
      (Finset.card_le_card (Finset.filter_subset _ _)))
  obtain ⟨k,hk,stable⟩ := plateau
  have cap (j : Nat) : ∀ y, P j y → M k y := by
    induction j with
    | zero => exact fun y p => grow 0 k (Nat.zero_le _) y (base y p)
    | succ j ih =>
      intro y p
      exact (Finset.mem_filter.mp (stable (Finset.mem_filter.mpr
        ⟨inside _ _ p, step j k ih y p⟩))).2
  have height (j : Nat) : ∀ y, P j y → M j y := by
    induction j with
    | zero => exact base
    | succ j ih => exact step j j ih
  rcases le_total U.card n with hn|hn
  · rw [min_eq_left hn]
    exact grow _ _ hk _ (cap n x h)
  · rw [min_eq_right hn]
    exact height n x h

variable {s : List (Pure L)} {A B C : Pure L} {Γ Δ : Context L} {b : Bool}

private def Good (s : List (Pure L)) (A : Pure L) :=
  ∀ B ∈ parts A, B ∈ s ∧ plain B

private def Fits (s : List (Pure L)) (Γ : Context L) := ∀ A ∈ Γ, Good s A

omit [DecidableEq (Pure L)] in
private theorem Good.root (h : Good s A) : A ∈ s ∧ plain A :=
  h A (by cases A <;> simp [parts])

private theorem Fits.add (h : Fits s Γ) (a : Good s A) : Fits s (insert A Γ) := by
  intro D hd
  rcases Finset.mem_insert.mp hd with rfl|m
  · exact a
  · exact h D m

private theorem Fits.sub (h : Fits s Γ) : Γ ⊆ s.toFinset :=
  fun A m => List.mem_toFinset.mpr (h A m).root.1

private theorem initial {l : List (Pure L)} (e : l.toFinset = Γ)
    (p : PropContext Γ) : Fits (pool l) Γ := by
  intro A a B m
  refine ⟨?_, p A a B m⟩
  simp only [pool, List.mem_dedup, List.mem_flatMap]
  exact ⟨A, List.mem_toFinset.mp (e.symm ▸ a), m⟩

private theorem paired {α β γ : Type*} (f : α → β → γ) (x : Option α) (y : Option β) :
    (pairProof f x y).isSome = true ↔ x.isSome ∧ y.isSome := by
  cases x <;> cases y <;> simp [pairProof]

omit [DecidableEq (Pure L)] in
private theorem Good.conj (h : Good s (Formula.conj A B)) : Good s A ∧ Good s B := by
  constructor <;> intro D d <;> apply h D <;> simp [parts, d]

omit [DecidableEq (Pure L)] in
private theorem Good.disj (h : Good s (Formula.disj A B)) : Good s A ∧ Good s B := by
  constructor <;> intro D d <;> apply h D <;> simp [parts, d]

omit [DecidableEq (Pure L)] in
private theorem Good.imp (h : Good s (Formula.imp A B)) : Good s A ∧ Good s B := by
  constructor <;> intro D d <;> apply h D <;> simp [parts, d]

private theorem monoK (b : Bool) (s : List (Pure L)) (n : Nat)
    (Γ : Context L) (Δ : Context L) (h : (roundK b s n Γ Δ).isSome) :
    (roundK b s (n+1) Γ Δ).isSome := by
  simp only [roundK, Option.isSome_or, h, Bool.true_or]

private theorem leafK (b : Bool) (s : List (Pure L)) (n : Nat)
    (h : closes Γ Δ) : (roundK b s n Γ Δ).isSome := by
  induction n with
  | zero => simp [roundK, h]
  | succ n ih => exact monoK _ _ _ _ _ ih

private theorem completeK (b : Bool) (l0 : Fits s Γ) (r0 : Fits s Δ)
    (n : Nat) (d : LKFree Γ Δ) (hd : d.height ≤ n) :
    (roundK b s (min (sizeK s) n) Γ Δ).isSome := by
  let U := s.toFinset.powerset ×ˢ s.toFinset.powerset
  have card : U.card = sizeK s := by
    unfold U
    rw [sizeK, Finset.card_product, Finset.card_powerset, ← mul_pow]; rfl
  let P (i : Nat) (x : Context L × Context L) := Fits s x.1 ∧ Fits s x.2 ∧
    ∃ p : LKFree x.1 x.2, p.height ≤ i
  let M (i : Nat) (x : Context L × Context L) := (roundK b s i x.1 x.2).isSome = true
  rw [← card]
  refine finiteRounds U P M ?_ (fun i x => monoK b s i x.1 x.2) ?_ ?_ n (Γ, Δ)
    ⟨l0, r0, d, hd⟩
  · rintro i ⟨G,D⟩ ⟨l,r,_⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr l.sub, Finset.mem_powerset.mpr r.sub⟩
  · rintro ⟨G,D⟩ ⟨_,_,p,hp⟩
    dsimp only at p hp ⊢
    cases p <;> simp [LK.height] at hp
    exact leafK _ _ _ (by assumption)
  · rintro i k ih ⟨G,D⟩ ⟨l,r,p,hp⟩
    change Fits s G at l
    change Fits s D at r
    change LKFree G D at p
    change (roundK b s (k+1) G D).isSome = true
    have use {X : Context L} {Y : Context L} (a : Fits s X) (c : Fits s Y)
        (q : LKFree X Y) (hq : q.height ≤ i) :
        (roundK b s k X Y).isSome = true := ih (X,Y) ⟨a,c,q,hq⟩
    cases p with
    | leaf h => exact leafK _ _ _ h
    | conjL h p  =>
      have g := l _ h
      obtain ⟨a,z⟩ := g.conj
      simp only [LK.height, Nat.succ_le_succ_iff] at hp
      simp only [roundK, Option.isSome_or, Bool.or_eq_true, List.isSome_findSome?, List.any_eq_true]
      refine Or.inr (Or.inl ?_)
      refine ⟨_, g.root.1, ?_⟩
      simp only [leftK, dite_eq_left h, Option.isSome_map]
      exact use ((l.add z).add a) r p hp
    | disjL h p q  =>
      have g := l _ h
      obtain ⟨a,z⟩ := g.disj
      simp only [LK.height, Nat.succ_le_succ_iff, max_le_iff] at hp
      simp only [roundK, Option.isSome_or, Bool.or_eq_true, List.isSome_findSome?, List.any_eq_true]
      refine Or.inr (Or.inl ?_)
      refine ⟨_, g.root.1, ?_⟩
      simp only [leftK, dite_eq_left h, paired]
      exact ⟨use (l.add a) r p hp.1, use (l.add z) r q hp.2⟩
    | impL h p q  =>
      have g := l _ h
      obtain ⟨a,z⟩ := g.imp
      simp only [LK.height, Nat.succ_le_succ_iff, max_le_iff] at hp
      simp only [roundK, Option.isSome_or, Bool.or_eq_true, List.isSome_findSome?, List.any_eq_true]
      refine Or.inr (Or.inl ?_)
      refine ⟨_, g.root.1, ?_⟩
      simp only [leftK, dite_eq_left h, paired]
      exact ⟨use l (r.add a) p hp.1, use (l.add z) r q hp.2⟩
    | conjR h p q  =>
      have g := r _ h
      obtain ⟨a,z⟩ := g.conj
      simp only [LK.height, Nat.succ_le_succ_iff, max_le_iff] at hp
      simp only [roundK, Option.isSome_or, Bool.or_eq_true, List.isSome_findSome?, List.any_eq_true]
      refine Or.inr (Or.inr ?_)
      refine ⟨_, g.root.1, ?_⟩
      simp only [rightK, dite_eq_left h, paired]
      exact ⟨use l (r.add a) p hp.1, use l (r.add z) q hp.2⟩
    | impR h p  =>
      have g := r _ h
      obtain ⟨a,z⟩ := g.imp
      simp only [LK.height, Nat.succ_le_succ_iff] at hp
      simp only [roundK, Option.isSome_or, Bool.or_eq_true, List.isSome_findSome?, List.any_eq_true]
      refine Or.inr (Or.inr ?_)
      refine ⟨_, g.root.1, ?_⟩
      simp only [rightK, dite_eq_left h, Option.isSome_map]
      exact use (l.add a) (r.add z) p hp
    | disjR h p  =>
      have g := r _ h
      obtain ⟨a,z⟩ := g.disj
      simp only [LK.height, Nat.succ_le_succ_iff] at hp
      simp only [roundK, Option.isSome_or, Bool.or_eq_true, List.isSome_findSome?, List.any_eq_true]
      refine Or.inr (Or.inr ?_)
      refine ⟨_, g.root.1, ?_⟩
      simp only [rightK, dite_eq_left h, Option.isSome_map]
      exact use l ((r.add z).add a) p hp
    | allL h => exact False.elim (l _ h).root.2
    | exL h => exact False.elim (l _ h).root.2
    | allR h => exact False.elim (r _ h).root.2
    | exR h => exact False.elim (r _ h).root.2
    | cut h => cases h

private theorem monoJ (b : Bool) (s : List (Pure L)) (n : Nat)
    (Γ : Context L) (C : Pure L) (h : (roundJ b s n Γ C).isSome) :
    (roundJ b s (n+1) Γ C).isSome := by
  simp only [roundJ, Option.isSome_or, h, Bool.true_or]

private theorem leafJ (b : Bool) (s : List (Pure L)) (n : Nat)
    (h : closes Γ {C}) : (roundJ b s n Γ C).isSome := by
  induction n with
  | zero => simp [roundJ, h]
  | succ n ih => exact monoJ _ _ _ _ _ ih

private theorem completeJ (b : Bool) (l0 : Fits s Γ) (r0 : Good s C)
    (n : Nat) (d : LJFree Γ C) (hd : d.height ≤ n) :
    (roundJ b s (min (sizeJ s) n) Γ C).isSome := by
  let U := s.toFinset.powerset ×ˢ s.toFinset
  have card : U.card = sizeJ s := by
    unfold U
    rw [sizeJ, Finset.card_product, Finset.card_powerset, Nat.mul_comm]
  let P (i : Nat) (x : Context L × Pure L) := Fits s x.1 ∧ Good s x.2 ∧
    ∃ p : LJFree x.1 x.2, p.height ≤ i
  let M (i : Nat) (x : Context L × Pure L) := (roundJ b s i x.1 x.2).isSome = true
  rw [← card]
  refine finiteRounds U P M ?_ (fun i x => monoJ b s i x.1 x.2) ?_ ?_ n (Γ, C)
    ⟨l0, r0, d, hd⟩
  · rintro i ⟨G,D⟩ ⟨l,r,_⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr l.sub, List.mem_toFinset.mpr r.root.1⟩
  · rintro ⟨G,D⟩ ⟨_,_,p,hp⟩
    dsimp only at p hp ⊢
    cases p <;> simp [LJ.height] at hp
    exact leafJ _ _ _ (by assumption)
  · rintro i k ih ⟨G,D⟩ ⟨l,r,p,hp⟩
    change Fits s G at l
    change Good s D at r
    change LJFree G D at p
    change (roundJ b s (k+1) G D).isSome = true
    have use {X : Context L} {Y : Pure L} (a : Fits s X) (c : Good s Y)
        (q : LJFree X Y) (hq : q.height ≤ i) :
        (roundJ b s k X Y).isSome = true := ih (X,Y) ⟨a,c,q,hq⟩
    cases p with
    | leaf h => exact leafJ _ _ _ h
    | conjL h p  =>
      have g := l _ h
      obtain ⟨a,z⟩ := g.conj
      simp only [LJ.height, Nat.succ_le_succ_iff] at hp
      simp only [roundJ, Option.isSome_or, Bool.or_eq_true, List.isSome_findSome?, List.any_eq_true]
      refine Or.inr (Or.inl ?_)
      refine ⟨_, g.root.1, ?_⟩
      simp only [leftJ, dite_eq_left h, Option.isSome_map]
      exact use ((l.add z).add a) r p hp
    | disjL h p q  =>
      have g := l _ h
      obtain ⟨a,z⟩ := g.disj
      simp only [LJ.height, Nat.succ_le_succ_iff, max_le_iff] at hp
      simp only [roundJ, Option.isSome_or, Bool.or_eq_true, List.isSome_findSome?, List.any_eq_true]
      refine Or.inr (Or.inl ?_)
      refine ⟨_, g.root.1, ?_⟩
      simp only [leftJ, dite_eq_left h, paired]
      exact ⟨use (l.add a) r p hp.1, use (l.add z) r q hp.2⟩
    | impL h p q  =>
      have g := l _ h
      obtain ⟨a,z⟩ := g.imp
      simp only [LJ.height, Nat.succ_le_succ_iff, max_le_iff] at hp
      simp only [roundJ, Option.isSome_or, Bool.or_eq_true, List.isSome_findSome?, List.any_eq_true]
      refine Or.inr (Or.inl ?_)
      refine ⟨_, g.root.1, ?_⟩
      simp only [leftJ, dite_eq_left h, paired]
      exact ⟨use l a p hp.1, use (l.add z) r q hp.2⟩
    | conjR p q  =>
      have g := r
      obtain ⟨a,z⟩ := g.conj
      simp only [LJ.height, Nat.succ_le_succ_iff, max_le_iff] at hp
      simp only [roundJ, Option.isSome_or, Bool.or_eq_true, List.isSome_findSome?, List.any_eq_true]
      refine Or.inr (Or.inr ?_)
      simp only [rightJ, paired]
      exact ⟨use l a p hp.1, use l z q hp.2⟩
    | impR p  =>
      have g := r
      obtain ⟨a,z⟩ := g.imp
      simp only [LJ.height, Nat.succ_le_succ_iff] at hp
      simp only [roundJ, Option.isSome_or, Bool.or_eq_true, List.isSome_findSome?, List.any_eq_true]
      refine Or.inr (Or.inr ?_)
      simp only [rightJ, Option.isSome_map]
      exact use (l.add a) z p hp
    | disjR₁ p  =>
      have g := r
      obtain ⟨a,z⟩ := g.disj
      simp only [LJ.height, Nat.succ_le_succ_iff] at hp
      simp only [roundJ, Option.isSome_or, Bool.or_eq_true, List.isSome_findSome?, List.any_eq_true]
      refine Or.inr (Or.inr ?_)
      simp only [rightJ, Option.isSome_map, Option.isSome_or, Bool.or_eq_true]
      exact Or.inl (use l a p hp)
    | disjR₂ p  =>
      have g := r
      obtain ⟨a,z⟩ := g.disj
      simp only [LJ.height, Nat.succ_le_succ_iff] at hp
      simp only [roundJ, Option.isSome_or, Bool.or_eq_true, List.isSome_findSome?, List.any_eq_true]
      refine Or.inr (Or.inr ?_)
      simp only [rightJ, Option.isSome_map, Option.isSome_or, Bool.or_eq_true]
      exact Or.inr (use l z p hp)
    | allL h => exact False.elim (l _ h).root.2
    | exL h => exact False.elim (l _ h).root.2
    | allR => exact False.elim (r).root.2
    | exR => exact False.elim (r).root.2
    | cut h => cases h

theorem classicalSearch : Expected.classicalSearch.{u,v} := by
  intro L inst Γ Δ l e h
  have f := initial e h
  have a : Fits (pool l) Γ := fun A m => f A (Finset.mem_union_left Δ m)
  have c : Fits (pool l) Δ := fun A m => f A (Finset.mem_union_right Γ m)
  have bounded (p : LK true Γ Δ) (r : Nat) (hr : rankK p ≤ r) (b : Bool) :
      (roundK b (pool l) (min (sizeK (pool l)) (bound r p.height)) Γ Δ).isSome := by
    obtain ⟨q,_,hq⟩ := boundedK p r hr
    exact completeK b a c _ q hq
  refine ⟨⟨fun m => ⟨Option.get _ m⟩, ?_⟩, bounded, fun p b => completeK b a c _ p le_rfl⟩
  rintro ⟨p⟩
  have m := bounded p (rankK p) le_rfl true
  exact (show Monotone (fun n => (roundK true (pool l) n Γ Δ).isSome = true) from
    monotone_nat_of_le_succ (fun i => monoK _ _ i _ _)) (min_le_left _ _) m

theorem intuitionisticSearch : Expected.intuitionisticSearch.{u,v} := by
  intro L inst Γ C l e h
  have f := initial e h
  have a : Fits (pool l) Γ := fun A m => f A (Finset.mem_insert_of_mem m)
  have c := f C (Finset.mem_insert_self _ _)
  have bounded (p : LJ true Γ C) (r : Nat) (hr : rankJ p ≤ r) (b : Bool) :
      (roundJ b (pool l) (min (sizeJ (pool l)) (bound r p.height)) Γ C).isSome := by
    obtain ⟨q,_,hq⟩ := boundedJ p r hr
    exact completeJ b a c _ q hq
  refine ⟨⟨fun m => ⟨Option.get _ m⟩, ?_⟩, bounded, fun p b => completeJ b a c _ p le_rfl⟩
  rintro ⟨p⟩
  have m := bounded p (rankJ p) le_rfl true
  exact (show Monotone (fun n => (roundJ true (pool l) n Γ C).isSome = true) from
    monotone_nat_of_le_succ (fun i => monoJ _ _ i _ _)) (min_le_left _ _) m

def decideK (g d : List (Pure L)) (h : PropContext (g.toFinset ∪ d.toFinset)) :
    Decidable (Nonempty (LK true g.toFinset d.toFinset)) :=
  decidable_of_iff _ (classicalSearch _ _ (g ++ d) (by simp) h).1

def decideJ (g : List (Pure L)) (D : Pure L) (h : PropContext (insert D g.toFinset)) :
    Decidable (Nonempty (LJ true g.toFinset D)) :=
  decidable_of_iff _ (intuitionisticSearch _ _ (D :: g) (by simp) h).1

end PC2D1.FND04.Search
