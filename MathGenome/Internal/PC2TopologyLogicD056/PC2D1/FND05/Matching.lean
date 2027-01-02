import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.Matching
import Mathlib.Logic.Relation
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Logic.Equiv.Basic

namespace PC2D1.FND05.Matching
open Function

/-- If the opposite orbit is exhausted, the starting orbit must be finite.
On it the two-step map is then a permutation, so its membership predicate
extends across both sides. The old matching would exhaust this orbit too. -/
theorem orbitTerminates : orbitSpec := by
  classical
  intro f g hf hg k a b ha hb hpair x hx
  by_contra h
  push Not at h
  let S := Set.range (fun n : ℕ => (g ∘ f)^[n] x)
  have hits : Set.MapsTo f S (Set.range b) := by
    rintro _ ⟨n,rfl⟩
    exact h n
  have fin : S.Finite :=
    Set.Finite.of_injOn hits hf.injOn ((Set.finite_range_iff hb).2 inferInstance)
  let : Finite S := fin
  have closed : Set.MapsTo (g ∘ f) S S := by
    rintro _ ⟨n,rfl⟩
    exact ⟨n+1, iterate_succ_apply' _ _ _⟩
  let t : S → S := fun z => ⟨_, closed z.property⟩
  have ti : Injective t := fun _ _ e => Subtype.ext ((hg.comp hf) (congrArg Subtype.val e))
  have edge : ∀ i, i ∈ S ↔ g (f i) ∈ S := by
    intro i
    refine ⟨fun hi => closed hi, fun hi => ?_⟩
    obtain ⟨z,hz⟩ := Finite.surjective_of_injective ti ⟨_,hi⟩
    have eq : z.val = i := (hg.comp hf) (congrArg Subtype.val hz)
    exact eq ▸ z.property
  choose idx he using fun z : S => hits z.property
  let u : S → S := fun z => ⟨a (idx z),
    (hpair (idx z) (· ∈ S) (fun j => g j ∈ S) edge (fun _ => Iff.rfl)).2
      (by rw [he z]; exact closed z.property)⟩
  have ui : Injective u := by
    intro z w e
    have ei : idx z = idx w := ha (congrArg Subtype.val e)
    exact Subtype.ext (hf ((he z).symm.trans ((congrArg b ei).trans (he w))))
  obtain ⟨z,hz⟩ := Finite.surjective_of_injective ui ⟨x,0,rfl⟩
  exact hx ⟨idx z, congrArg Subtype.val hz⟩

private abbrev Moves := List (ℕ × ℕ)
private abbrev State := Moves × Moves
private def act (l : Moves) (x : ℕ) :=
  l.foldr (fun p y => Equiv.swap p.1 p.2 y) x

private theorem act_comp : Computable₂ act := by
  have sw : Primrec fun p : (ℕ × ℕ) × ℕ => Equiv.swap p.1.1 p.1.2 p.2 := by
    simp only [Equiv.swap_apply_def]
    exact Primrec.ite (Primrec.eq.comp .snd (Primrec.fst.comp .fst)) (Primrec.snd.comp .fst)
      (Primrec.ite (Primrec.eq.comp .snd (Primrec.snd.comp .fst)) (Primrec.fst.comp .fst) .snd)
  exact (Primrec.list_foldr (h := fun _ p => Equiv.swap p.1.1 p.1.2 p.2)
    (Primrec.fst (α := Moves) (β := ℕ)) .snd (sw.comp Primrec.snd).to₂).to_comp

private theorem act_inj (l : Moves) : Injective (act l) := by
  induction l with
  | nil => exact injective_id
  | cons p l ih => exact (Equiv.swap p.1 p.2).injective.comp ih

variable (f g : ℕ → ℕ)

private def out (l : Moves) (x : ℕ) := act l (f x)

/-- Match n to its current image by swapping two outputs of the opposite
injection. Return the state with sides reversed for the next half step. -/
private def turn (n : ℕ) (s : State) : State :=
  ((n, out g s.2 (out f s.1 n)) :: s.2, s.1)

private def stage : ℕ → State :=
  Nat.rec (motive := fun _ => State) ([], []) fun n s => turn g f n (turn f g n s)

private theorem out_comp (hf : Computable f) : Computable₂ (out f) :=
  act_comp.comp Computable.fst (hf.comp Computable.snd)

private theorem turn_comp (hf : Computable f) (hg : Computable g) :
    Computable₂ (turn f g) := by
  open Computable in
    exact pair (list_cons.comp (pair fst ((out_comp g hg).comp (snd.comp snd)
      ((out_comp f hf).comp (fst.comp snd) fst))) (snd.comp snd)) (fst.comp snd)

private theorem stage_comp (hf : Computable f) (hg : Computable g) :
    Computable (stage f g) := by
  open Computable in
    exact nat_rec (h := fun _ p => turn g f p.1 (turn f g p.1 p.2)) Computable.id
      (const ([], [])) ((turn_comp g f hg hf).comp (fst.comp snd)
        ((turn_comp f g hf hg).comp (fst.comp snd) (snd.comp snd))).to₂

private def Paired (s : State) (x y : ℕ) : Prop :=
  out f s.1 x = y ∧ out g s.2 y = x

private theorem newPair (n : ℕ) (s : State) :
    Paired g f (turn f g n s) (out f s.1 n) n :=
  ⟨Equiv.swap_apply_right _ _, rfl⟩

private theorem keepPair (hf : Injective f) (hg : Injective g)
    (n : ℕ) {s : State} {x y : ℕ} (h : Paired f g s x y) :
    Paired g f (turn f g n s) y x := by
  refine ⟨?_, h.1⟩
  change Equiv.swap n (out g s.2 (out f s.1 n)) (out g s.2 y) = x
  rw [h.2]
  by_cases e : x = n
  · rw [← e, h.1, h.2, Equiv.swap_apply_left]
  apply Equiv.swap_apply_of_ne_of_ne e
  intro he
  have eq := ((act_inj s.2).comp hg) (h.2.trans he)
  exact e (((act_inj s.1).comp hf) (h.1.trans eq))

private def Respects (P Q : ℕ → Prop) (s : State) : Prop :=
  (∀ i, P i ↔ Q (out f s.1 i)) ∧ (∀ j, Q j ↔ P (out g s.2 j))

private theorem turn_respects {P Q : ℕ → Prop} {s : State}
    (h : Respects f g P Q s) (n : ℕ) :
    Respects g f Q P (turn f g n s) := by
  refine ⟨fun j => (h.2 j).trans ?_, h.1⟩
  change P (out g s.2 j) ↔ P (Equiv.swap n (out g s.2 (out f s.1 n)) (out g s.2 j))
  have e := (h.1 n).trans (h.2 (out f s.1 n))
  rw [Equiv.swap_apply_def]
  split
  · rename_i he
    rw [he]
    exact e
  split
  · rename_i he
    rw [he]
    exact e.symm
  exact Iff.rfl

private theorem stage_respects {P Q : ℕ → Prop}
    (h : ∀ i, P i ↔ Q (f i)) (k : ∀ j, Q j ↔ P (g j)) (n : ℕ) :
    Respects f g P Q (stage f g n) := by
  induction n with
  | zero => exact ⟨h,k⟩
  | succ n ih => exact turn_respects g f (turn_respects f g ih n) n

private def forward (x : ℕ) := out f (stage f g (x+1)).1 x
private def backward (y : ℕ) := out g (stage f g (y+1)).2 y

variable {f g} (hf : Injective f) (hg : Injective g)
include hf hg

private theorem persists {m n x y : ℕ} (le : m ≤ n)
    (h : Paired f g (stage f g m) x y) : Paired f g (stage f g n) x y := by
  induction le with
  | refl => exact h
  | step le ih => exact keepPair g f hg hf _ (keepPair f g hf hg _ ih)

private theorem coversLeft (x : ℕ) :
    Paired f g (stage f g (x+1)) x (forward f g x) := by
  have h := keepPair g f hg hf x (newPair f g x (stage f g x))
  change Paired f g (stage f g (x+1)) x (out f (stage f g x).1 x) at h
  unfold forward
  rw [h.1]
  exact h

omit hf hg in
private theorem coversRight (y : ℕ) :
    Paired f g (stage f g (y+1)) (backward f g y) y :=
  newPair g f y (turn f g y (stage f g y))

private theorem inversePair (x y : ℕ) : forward f g x = y ↔ backward f g y = x := by
  have l := persists hf hg (le_max_left (x+1) (y+1)) (coversLeft hf hg x)
  have r := persists hf hg (le_max_right (x+1) (y+1)) (coversRight (f := f) (g := g) y)
  constructor
  · intro e
    rw [e] at l
    exact r.2.symm.trans l.2
  · intro e
    rw [e] at r
    exact l.1.symm.trans r.1

omit hf hg in
theorem computableMatching : matchingSpec := by
  intro f g cf cg hf hg
  let e : Equiv.Perm ℕ :=
    { toFun := forward f g
      invFun := backward f g
      left_inv := fun x => (inversePair hf hg x _).mp rfl
      right_inv := fun y => (inversePair hf hg _ y).mpr rfl }
  have cs := (stage_comp f g cf cg).comp Computable.succ
  have hc : ∀ x, Connected f g x (e x) := by
    intro x P Q h k
    exact (stage_respects f g h k (x+1)).1 x
  refine ⟨e, (out_comp f cf).comp (Computable.fst.comp cs) Computable.id,
    (out_comp g cg).comp (Computable.snd.comp cs) Computable.id, hc, ?_⟩
  intro α L R h k x
  exact (hc x (fun i => L x = L i) (fun j => L x = R j)
    (fun i => by rw [h i]) (fun j => by rw [k j])).mp rfl

omit hf hg in
/-- The invariant-predicate representation is exactly undirected connectivity
in the graph of the two injections, even for arbitrary total maps. -/
theorem connected_iff_path (x y : ℕ) :
    Connected f g x y ↔
      Relation.EqvGen (fun u v : ℕ ⊕ ℕ =>
        Sum.elim (fun i => Sum.inr (f i)) (fun j => Sum.inl (g j)) u = v)
        (.inl x) (.inr y) := by
  let step : ℕ ⊕ ℕ → ℕ ⊕ ℕ :=
    Sum.elim (fun i => Sum.inr (f i)) (fun j => Sum.inl (g j))
  let path := Relation.EqvGen (fun u v => step u = v)
  constructor
  · intro h
    have move (u : ℕ ⊕ ℕ) : path (.inl x) u ↔ path (.inl x) (step u) := by
      have e : path u (step u) := .rel _ _ rfl
      exact ⟨fun p => .trans _ _ _ p e, fun p => .trans _ _ _ p (.symm _ _ e)⟩
    exact (h (fun i => path (.inl x) (.inl i)) (fun j => path (.inl x) (.inr j))
      (fun i => move (.inl i)) (fun j => move (.inr j))).mp (.refl _)
  · intro h P Q l r
    have inv (u v) (p : path u v) : Sum.elim P Q u ↔ Sum.elim P Q v := by
      induction p with
      | rel u v e =>
        subst v
        cases u with
        | inl i => exact l i
        | inr j => exact r j
      | refl => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ a b => exact a.trans b
    exact inv _ _ h

end PC2D1.FND05.Matching
