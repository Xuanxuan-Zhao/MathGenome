import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.GameRules
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.LimitCover
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Cover
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.SequenceTrees

namespace PC2D1.FND06.LimitCover
open GameRules Cover
open PC2D1.FND05.SequenceTrees (initial body cylinder cylinder_initial length_initial)
open scoped List
universe u v w

theorem assemble {M : Type u} (a : ℕ → List M) (hl : ∀ n, (a n).length = n)
    (hp : ∀ n, a n <+: a (n+1)) : ∃ x, ∀ n, initial x n = a n := by
  have hm : ∀ i j : ℕ, i ≤ j → a i <+: a j := by
    intro i j h
    induction h with
    | refl => exact List.prefix_refl _
    | step _ ih => exact ih.trans (hp _)
  refine ⟨fun i => (a (i+1))[i]'(by rw [hl]; omega), fun n => ?_⟩
  apply List.ext_getElem
  · simp [hl]
  intro i hi hj
  simp only [initial, List.getElem_ofFn]
  exact (hm (i+1) n (by simpa [hl] using hj)).getElem _

theorem branch : Expected.branch.{u,v} := by
  intro M N _ _ _ _ S T k π
  have ex (x : body S.tree) : ∃ y : body T.tree, ∀ n,
      (π.project ⟨initial x.val n, x.property n⟩).val = initial y.val n := by
    let a := fun n => π.project ⟨initial x.val n, x.property n⟩
    obtain ⟨y, hy⟩ := assemble (fun n => (a n).val)
      (fun n => (π.length_eq _).trans (length_initial _ _)) (by
        intro n
        apply π.prefix_map
        exact ⟨[x.val n], by simp only [initial, List.ofFn_succ_last]; rfl⟩)
    exact ⟨⟨y, fun n => hy n ▸ (a n).property⟩, fun n => (hy n).symm⟩
  choose f hf using ex
  refine ⟨f, hf, continuous_induced_rng.mpr (continuous_pi fun n => ?_)⟩
  apply continuous_iff_continuousAt.mpr
  intro x
  have op := (PiNat.isOpen_cylinder (fun _ => M) x.val (n+1)).preimage
    (continuous_subtype_val (p := fun z => z ∈ body S.tree))
  apply (continuousAt_const (y := (f x).val n)).congr
  filter_upwards [op.mem_nhds (show x.val ∈ PiNat.cylinder x.val (n+1) from
    PiNat.mem_cylinder_iff.mpr (fun _ _ => rfl))] with y hy
  change y.val ∈ PiNat.cylinder x.val (n+1) at hy
  rw [← cylinder_initial] at hy
  change initial y.val (initial x.val (n+1)).length = _ at hy
  rw [length_initial] at hy
  have he := (hf x (n+1)).symm.trans ((congrArg (fun s => (π.project s).val)
    (Subtype.ext hy.symm)).trans (hf y (n+1)))
  exact congrFun (List.ofFn_inj.mp he) ⟨n, by omega⟩

theorem win : Expected.win.{u,v} := by
  intro M N S T k C f hf h p A ha
  refine ⟨((C.transfer p).send A).property, ?_⟩
  intro y hy
  obtain ⟨x,hx,he⟩ := (C.transfer p).lift A y hy
  let z : body S.tree := ⟨x, fun n => (he n).choose⟩
  have e : (f z).val = y := by
    funext n
    have q := (hf z (n+1)).symm.trans (he (n+1)).choose_spec
    exact congrFun (List.ofFn_inj.mp q) ⟨n, by omega⟩
  rw [← e]
  have hw := ha.2 x hx
  have eq : x ∈ S.payoff ↔ (f z).val ∈ T.payoff := h z
  cases p
  · exact eq.mp hw
  · exact mt eq.mpr hw

theorem matching {M : Type u} {O : Type w} (R : M → O → Prop)
    (left : ∀ a b c, R a c → R b c → a = b)
    (right : ∀ a b c, R a b → R a c → b = c) :
    ∃ (i : M ↪ M ⊕ O) (j : O ↪ M ⊕ O), ∀ a b, R a b → i a = j b := by
  classical
  let f (a : M) : M ⊕ O := if h : ∃ b, R a b then .inr h.choose else .inl a
  have inj : Function.Injective f := by
    intro a b e
    unfold f at e
    split at e <;> split at e <;> try simp only [Sum.inr.injEq, Sum.inl.injEq] at e
    · rename_i h g
      exact left a b _ h.choose_spec (e.symm ▸ g.choose_spec)
    all_goals first | contradiction | assumption
  refine ⟨⟨f,inj⟩, ⟨Sum.inr, Sum.inr_injective⟩, ?_⟩
  intro a b h
  have e : ∃ b, R a b := ⟨b,h⟩
  change f a = Sum.inr b
  unfold f
  rw [dite_eq_left e, right a _ b e.choose_spec h]

theorem ontoEarly {M : Type u} {N : Type v} {S : Game M} {T : Game N}
    {k : ℕ} (π : Projection k S T) (t : Subgame T) (h : t.val.length ≤ 2*k) :
    ∃ s, π.project s = t := by
  obtain ⟨i,j,e,g⟩ := π.early
  have q : t.val.map j ∈ List.map i '' (through S.tree (2*k)).val :=
    e.symm ▸ (show t.val.map j ∈ List.map j '' (through T.tree (2*k)).val from
      ⟨_,⟨t.property,h⟩,rfl⟩)
  obtain ⟨s,⟨hs,hl⟩,he⟩ := q
  exact ⟨⟨s,hs⟩,Subtype.ext (List.map_injective_iff.mpr j.injective
    ((g ⟨s,hs⟩ hl).symm.trans he))⟩

theorem compose : Expected.compose.{u,v,w} := by
  intro M N O S T U k l C D
  obtain ⟨a,b,_,hab⟩ := C.early
  obtain ⟨c,d,_,hcd⟩ := D.early
  obtain ⟨i,j,g⟩ := matching (fun x z => ∃ y, a x = b y ∧ c y = d z)
    (by
      rintro x x' z ⟨y,h,e⟩ ⟨y',h',e'⟩
      obtain rfl := c.injective (e.trans e'.symm)
      exact a.injective (h.trans h'.symm))
    (by
      rintro x z z' ⟨y,h,e⟩ ⟨y',h',e'⟩
      obtain rfl := b.injective (h.symm.trans h')
      exact d.injective (e.symm.trans e'))
  have maps (x : List M) (y : List N) (z : List O)
      (h : x.map a = y.map b) (e : y.map c = z.map d) : x.map i = z.map j := by
    induction x generalizing y z with
    | nil => cases y <;> cases z <;> simp_all only [List.map_nil,List.map_cons,List.cons_ne_nil,not_false_eq_true, reduceCtorEq]
    | cons x xs ih =>
      cases y <;> cases z <;> simp at h e ⊢
      exact ⟨g _ _ ⟨_,h.1,e.1⟩,ih _ _ h.2 e.2⟩
  have early (s : Subgame S) (h : s.val.length ≤ 2*min k l) :
      s.val.map i = (D.project (C.project s)).val.map j :=
    maps _ _ _ (hab s (by omega)) (hcd _ (by rw [C.length_eq]; omega))
  have len (s : Subgame S) : (D.project (C.project s)).val.length = s.val.length :=
    (D.length_eq _).trans (C.length_eq _)
  let π : Projection (min k l) S U := {
    project := fun s => D.project (C.project s)
    length_eq := len
    prefix_map := fun s t h => D.prefix_map _ _ (C.prefix_map _ _ h)
    early := by
      refine ⟨i,j,Set.Subset.antisymm ?_ ?_,early⟩
      · rintro _ ⟨s,⟨hs,h⟩,rfl⟩
        let x : Subgame S := ⟨s,hs⟩
        exact ⟨_,⟨(D.project (C.project x)).property,(len x).le.trans h⟩,(early x h).symm⟩
      · rintro _ ⟨t,⟨ht,h⟩,rfl⟩
        obtain ⟨y,ey⟩ := ontoEarly D.toProjection ⟨t,ht⟩ (show t.length ≤ 2*l by omega)
        have hy : y.val.length = t.length := (D.length_eq y).symm.trans (congrArg Subtype.val ey |> congrArg List.length)
        obtain ⟨x,ex⟩ := ontoEarly C.toProjection y (by omega)
        have eq : D.project (C.project x) = (⟨t,ht⟩ : Subgame U) :=
          (congrArg D.project ex).trans ey
        have hx : x.val.length ≤ 2*min k l := by rw [← len x,eq]; exact h
        exact ⟨_,⟨x.property,hx⟩,(early x hx).trans (congrArg (fun z => z.val.map j) eq)⟩ }
  refine ⟨⟨π,fun p => ⟨fun A => (D.transfer p).send ((C.transfer p).send A),
    ?_,?_,?_⟩⟩,fun _ => rfl,fun _ _ => rfl⟩
  · intro A s h
    exact ((D.transfer p).early _ (C.project s) (by rw [C.length_eq]; omega)).trans
      ((C.transfer p).early A s (by omega))
  · intro m A B h
    exact (D.transfer p).through_eq m _ _ ((C.transfer p).through_eq m A B h)
  · intro A z hz
    obtain ⟨y,hy,ey⟩ := (D.transfer p).lift _ z hz
    obtain ⟨x,hx,ex⟩ := (C.transfer p).lift A y hy
    refine ⟨x,hx,fun n => ?_⟩
    obtain ⟨h,e⟩ := ex n
    obtain ⟨h',e'⟩ := ey n
    exact ⟨h,(congrArg (fun s => (D.project s).val) (Subtype.ext e)).trans e'⟩

/-- Choose a coherent sequence through a specified term. Below that term
we choose predecessors, above it we choose successors. -/
theorem thread {X : ℕ → Type u} (R : ∀ i, X i → X (i+1) → Prop)
    (down : ∀ i y, ∃ x, R i x y) (n : ℕ) (a : X n)
    (up : ∀ i, n ≤ i → ∀ x, ∃ y, R i x y) :
    ∃ x : ∀ i, X i, x n = a ∧ ∀ i, R i (x i) (x (i+1)) := by
  induction n generalizing X with
  | zero =>
    choose f hf using fun i => up i (Nat.zero_le i)
    exact ⟨Nat.rec (motive := X) a f, rfl, fun i => hf i _⟩
  | succ n ih =>
    obtain ⟨y,hy,hR⟩ := ih (X := fun i => X (i+1)) (fun i => R (i+1))
      (fun i => down (i+1)) a (fun i hi => up (i+1) (Nat.succ_le_succ hi))
    obtain ⟨b,hb⟩ := down 0 (y 0)
    refine ⟨(fun i => Nat.casesOn (motive := X) i b y),hy,?_⟩
    rintro (_ | i)
    · exact hb
    · exact hR i

abbrev Level {M : Type u} (G : Game M) (m : ℕ) :=
  {s : Subgame G // s.val.length = m}

def projectLevel {M N : Type u} {G : Game M} {H : Game N} {k m : ℕ}
    (π : Projection k G H) (s : Level G m) : Level H m :=
  ⟨π.project s.val,(π.length_eq _).trans s.property⟩

theorem stableLevel {M N : Type u} {G : Game M} {H : Game N} {k m : ℕ}
    (π : Projection k G H) (h : m ≤ 2*k) :
    Function.Bijective (projectLevel (m := m) π) := by
  constructor
  · intro s t e
    obtain ⟨i,j,_,g⟩ := π.early
    have he : π.project s.val = π.project t.val := congrArg Subtype.val e
    apply Subtype.ext
    apply Subtype.ext
    apply List.map_injective_iff.mpr i.injective
    rw [g s.val (s.property.le.trans h),g t.val (t.property.le.trans h),he]
  · intro t
    obtain ⟨s,hs⟩ := ontoEarly π t.val (t.property.le.trans h)
    exact ⟨⟨s,by rw [← π.length_eq s,hs]; exact t.property⟩,Subtype.ext hs⟩

section Tower
variable {k : ℕ} {M : ℕ → Type u} {T : ∀ i, Game (M i)}
  (C : ∀ i, KCover (k+i) (T (i+1)) (T i))

abbrev Cone (m : ℕ) :=
  {x : ∀ i, Level (T i) m // ∀ i, projectLevel (C i).toProjection (x (i+1)) = x i}

theorem coneLevel (m n : ℕ) (h : m ≤ 2*(k+n)) :
    Function.Bijective (fun x : Cone C m => x.val n) := by
  constructor
  · intro x y e
    apply Subtype.ext
    funext i
    change x.val n = y.val n at e
    rcases le_total n i with hi | hi
    · induction i, hi using Nat.le_induction with
      | base => exact e
      | succ i hi ih =>
        apply (stableLevel (C i).toProjection (m := m) (by omega)).1
        rw [x.property,y.property,ih]
    · induction hi using Nat.decreasingInduction with
      | self => exact e
      | of_succ i _ ih => rw [← x.property i,← y.property i,ih]
  · intro a
    obtain ⟨x,hx,he⟩ := thread (X := fun i => Level (T i) m)
      (fun i s t => projectLevel (C i).toProjection t = s)
      (fun _ _ => ⟨_,rfl⟩) n a
      (fun i hi => (stableLevel (C i).toProjection (m := m) (by omega)).2)
    exact ⟨⟨x,he⟩,hx⟩

abbrev Labels (M : ℕ → Type u) (i : ℕ) :=
  {f : M i ↪ Sigma M // ∀ x, (f x).1 ≤ i}

theorem extendLabels (i : ℕ) (f : Labels M i) :
    ∃ g : Labels M (i+1), ∀ s : Subgame (T (i+1)), s.val.length ≤ 2*(k+i) →
      s.val.map g.val = ((C i).project s).val.map f.val := by
  classical
  obtain ⟨a,b,_,h⟩ := (C i).early
  let g (x : M (i+1)) : Sigma M :=
    if e : ∃ y, a x = b y then f.val e.choose else ⟨i+1,x⟩
  have bound (x : M i) (y : M (i+1)) : f.val x ≠ ⟨i+1,y⟩ := by
    intro e
    have q := f.property x
    rw [e] at q
    exact Nat.not_succ_le_self i q
  have inj : Function.Injective g := by
    intro x y e
    unfold g at e
    split at e <;> split at e
    · rename_i p q
      exact a.injective (p.choose_spec.trans
        ((congrArg b (f.val.injective e)).trans q.choose_spec.symm))
    · exact (bound _ _ e).elim
    · exact (bound _ _ e.symm).elim
    · simpa using e
  have gb : ∀ x, (g x).1 ≤ i+1 := by
    intro x
    unfold g
    split
    · exact Nat.le.step (f.property _)
    · exact le_rfl
  refine ⟨⟨⟨g,inj⟩,gb⟩,?_⟩
  have aux (x : List (M (i+1))) (y : List (M i)) (e : x.map a = y.map b) :
      x.map g = y.map f.val := by
    induction x generalizing y with
    | nil => cases y <;> simp_all only [List.map_nil,List.map_cons,reduceCtorEq]
    | cons x xs ih =>
      cases y with
      | nil => simp at e
      | cons y ys =>
        simp only [List.map_cons,List.cons.injEq] at e ⊢
        have p : ∃ y, a x = b y := ⟨y,e.1⟩
        exact ⟨by unfold g; rw [dite_eq_left p,b.injective (p.choose_spec.symm.trans e.1)],
          ih ys e.2⟩
  exact fun s hs => aux _ _ (h s hs)

theorem names :
    ∃ f : ∀ i, M i ↪ Sigma M, ∀ i (s : Subgame (T (i+1))), s.val.length ≤ 2*(k+i) →
      s.val.map (f (i+1)) = ((C i).project s).val.map (f i) := by
  choose nextLabel hn using extendLabels C
  let startLabel : Labels M 0 := ⟨⟨Sigma.mk 0,by intro a b e; simpa using e⟩,fun _ => le_rfl⟩
  let f := Nat.rec (motive := Labels M) startLabel nextLabel
  exact ⟨fun i => (f i).val, fun i => hn i (f i)⟩

structure Naming where
  label : ∀ i, M i ↪ Sigma M
  step : ∀ i (s : Subgame (T (i+1))), s.val.length ≤ 2*(k+i) →
      s.val.map (label (i+1)) = ((C i).project s).val.map (label i)

variable {C} (F : Naming C)

def Legal (s : List (Sigma M)) : Prop :=
  ∀ i, s.length ≤ 2*(k+i) → ∃ t : Subgame (T i), t.val.map (F.label i) = s

theorem sameWord {m : ℕ} (x : Cone C m) (i j : ℕ)
    (hi : m ≤ 2*(k+i)) (hj : m ≤ 2*(k+j)) :
    (x.val i).val.val.map (F.label i) = (x.val j).val.val.map (F.label j) := by
  suffices h : ∀ a b : ℕ, m ≤ 2*(k+a) → a ≤ b →
      (x.val a).val.val.map (F.label a) = (x.val b).val.val.map (F.label b) by
    rcases le_total i j with e | e
    · exact h i j hi e
    · exact (h j i hj e).symm
  intro a b ha hab
  induction b,hab using Nat.le_induction with
  | base => rfl
  | succ b hb ih =>
    have e : (C b).project (x.val (b+1)).val = (x.val b).val :=
      congrArg Subtype.val (x.property b)
    rw [F.step b _ ((x.val (b+1)).property.le.trans (by omega)),e]
    exact ih

theorem legalMap (i : ℕ) (t : Subgame (T i)) (h : t.val.length ≤ 2*(k+i)) :
    Legal F (t.val.map (F.label i)) := by
  obtain ⟨x,hx⟩ := (coneLevel C _ i h).2 ⟨t,rfl⟩
  intro j hj
  rw [List.length_map] at hj
  refine ⟨(x.val j).val, (sameWord F x j i hj h).trans ?_⟩
  change x.val i = _ at hx
  rw [hx]

noncomputable def limitGame : Game (Sigma M) where
  tree := ⟨Legal F, by
    intro s t hp ht i hi
    let j := t.length
    obtain ⟨u,hu⟩ := ht j (by unfold j; omega)
    rw [← hu] at hp
    obtain ⟨v,hv,rfl⟩ := List.prefix_map_iff.mp hp
    exact legalMap F j ⟨v,(T j).tree.property hv u.property⟩
      (hv.length_le.trans (by have e := congrArg List.length hu
                              rw [List.length_map] at e
                              unfold j; omega)) i hi⟩
  root := fun i _ => ⟨start _,rfl⟩
  pruned := by
    intro s hs
    let i := s.length + 1
    obtain ⟨t,ht⟩ := hs i (by unfold i; omega)
    obtain ⟨a,ha⟩ := (T i).pruned _ t.property
    refine ⟨F.label i a,?_⟩
    have e := congrArg List.length ht
    rw [List.length_map] at e
    have h := legalMap F i ⟨_,ha⟩ (by
      change (t.val ++ [a]).length ≤ _
      simp only [List.length_append,List.length_cons,List.length_nil]
      unfold i; omega)
    change Legal F ((t.val ++ [a]).map _) at h
    rw [List.map_append,ht] at h
    exact h
  payoff := ∅
  legal := Set.empty_subset _

theorem represents (s : Subgame (limitGame F)) :
    ∃ x : Cone C s.val.length, ∀ i, s.val.length ≤ 2*(k+i) →
      (x.val i).val.val.map (F.label i) = s.val := by
  let j := s.val.length
  have hj : s.val.length ≤ 2*(k+j) := by unfold j; omega
  obtain ⟨t,ht⟩ := s.property j hj
  obtain ⟨x,hx⟩ := (coneLevel C _ j hj).2
    ⟨t,by simpa using congrArg List.length ht⟩
  refine ⟨x,fun i hi => (sameWord F x i j hi hj).trans ?_⟩
  change x.val j = _ at hx
  rw [hx]
  exact ht

noncomputable def coord (i : ℕ) (s : Subgame (limitGame F)) : Subgame (T i) :=
  ((represents F s).choose.val i).val

theorem coordStep (i : ℕ) (s : Subgame (limitGame F)) :
    coord F i s = (C i).project (coord F (i+1) s) :=
  congrArg Subtype.val ((represents F s).choose.property i).symm

theorem coordLength (i : ℕ) (s : Subgame (limitGame F)) :
    (coord F i s).val.length = s.val.length :=
  ((represents F s).choose.val i).property

theorem coordEarly (i : ℕ) (s : Subgame (limitGame F)) (h : s.val.length ≤ 2*(k+i)) :
    (coord F i s).val.map (F.label i) = s.val :=
  (represents F s).choose_spec i h

theorem coordPrefix (i : ℕ) (s t : Subgame (limitGame F)) (h : s.val <+: t.val) :
    (coord F i s).val <+: (coord F i t).val := by
  let j := i + t.val.length
  have hij : i ≤ j := by unfold j; omega
  induction hij using Nat.decreasingInduction with
  | self =>
    have hst := h.length_le
    rw [← coordEarly F j s (by unfold j; omega),← coordEarly F j t (by unfold j; omega)] at h
    obtain ⟨v,hv,e⟩ := List.prefix_map_iff.mp h
    rw [List.map_injective_iff.mpr (F.label j).injective e]
    exact hv
  | of_succ n _ ih =>
    rw [coordStep F n s,coordStep F n t]
    exact (C n).prefix_map _ _ ih

noncomputable def leg (i : ℕ) : Projection (k+i) (limitGame F) (T i) where
  project := coord F i
  length_eq := coordLength F i
  prefix_map := coordPrefix F i
  early := by
    let a : Sigma M ↪ Sigma M ⊕ M i := ⟨Sum.inl,Sum.inl_injective⟩
    let b := (F.label i).trans a
    have eq (s : Subgame (limitGame F)) (h : s.val.length ≤ 2*(k+i)) :
        s.val.map a = (coord F i s).val.map b := by
      rw [← coordEarly F i s h,List.map_map]
      rfl
    refine ⟨a,b,Set.Subset.antisymm ?_ ?_,eq⟩
    · rintro _ ⟨s,⟨hs,h⟩,rfl⟩
      let x : Subgame (limitGame F) := ⟨s,hs⟩
      exact ⟨_,⟨(coord F i x).property,(coordLength F i x).le.trans h⟩,(eq x h).symm⟩
    · rintro _ ⟨t,⟨ht,h⟩,rfl⟩
      exact ⟨_,⟨legalMap F i ⟨t,ht⟩ h,by simpa using h⟩,List.map_map ..⟩

theorem extendStrategy (i : ℕ) (p : Player) (A : Strategies (limitGame F) p) :
    ∃ B : Strategies (T i) p, ∀ t : Subgame (T i), t.val.length ≤ 2*(k+i) →
      (t.val ∈ B.val.val ↔ t.val.map (F.label i) ∈ A.val.val) := by
  classical
  let d := 2*(k+i)
  let f := F.label i
  obtain ⟨ar,asub,apr,ao,au⟩ := (strategy_iff _ _ _).mp A.property
  choose move hm using (T i).pruned
  let P (s : List (M i)) : Prop := s ∈ (T i).tree.val ∧
    (∀ t, t <+: s → t.length ≤ d → t.map f ∈ A.val.val) ∧
    ∀ t a, t ++ [a] <+: s → d ≤ t.length → turn t = p →
      ∀ h : t ∈ (T i).tree.val, a = move t h
  have early (s : List (M i)) (hs : s ∈ (T i).tree.val) (e : s.length ≤ d) :
      P s ↔ s.map f ∈ A.val.val := by
    refine ⟨fun h => h.2.1 _ (List.prefix_refl _) e,fun h => ⟨hs,?_,?_⟩⟩
    · intro t ht _
      exact A.val.property (ht.map f) h
    · intro t a ht hd
      have q := ht.length_le
      simp at q
      omega
  let B : PC2D1.FND05.SequenceTrees.Tree (M i) := ⟨P, by
    intro s t h ht
    exact ⟨(T i).tree.property h ht.1,fun v hv => ht.2.1 v (hv.trans h),
      fun v a hv => ht.2.2 v a (hv.trans h)⟩⟩
  have late (s : List (M i)) (hs : P s) (e : d ≤ s.length) (a : M i)
      (ha : s ++ [a] ∈ (T i).tree.val) (he : turn s = p → a = move s hs.1) :
      P (s ++ [a]) := by
    refine ⟨ha,?_,?_⟩
    · intro t ht hl
      rcases List.prefix_or_prefix_of_prefix ht (List.prefix_append s [a]) with h|h
      · exact hs.2.1 _ h hl
      · rw [← h.eq_of_length_le (by omega)]
        exact hs.2.1 _ (List.prefix_refl _) (by have := h.length_le; omega)
    · intro t b ht hd hp h
      rcases List.prefix_or_prefix_of_prefix ht (List.prefix_append s [a]) with q|q
      · exact hs.2.2 _ _ q hd hp h
      · have l := q.length_le
        have m := ht.length_le
        simp at l m
        by_cases r : t.length < s.length
        · have eq := q.eq_of_length_le (by simp; omega)
          exact hs.2.2 _ _ (eq ▸ List.prefix_refl _) hd hp h
        · obtain ⟨rfl,hb⟩ := List.append_inj' (ht.eq_of_length_le (by simp; omega)) rfl
          obtain rfl := List.cons.inj hb |>.1
          exact he hp
  have child (s : List (M i)) (hs : P s) (e : s.length < d) (b : Sigma M)
      (hb : s.map f ++ [b] ∈ A.val.val) : ∃ a, f a = b ∧ P (s ++ [a]) := by
    have hl : (s.map f ++ [b]).length ≤ d := by simpa using e
    obtain ⟨t,ht⟩ := asub hb i hl
    have h : s.map f <+: t.val.map f := by rw [show t.val.map f = _ from ht]; exact List.prefix_append _ _
    obtain ⟨u,hu,eq⟩ := List.prefix_map_iff.mp h
    rw [← List.map_injective_iff.mpr f.injective eq] at hu
    obtain ⟨l,el⟩ := hu
    change t.val.map f = _ at ht
    rw [← el,List.map_append] at ht
    have q := List.append_cancel_left ht
    cases l with
    | nil => simp at q
    | cons a l =>
      simp at q
      obtain ⟨rfl,rfl⟩ := q
      have ha := el.symm ▸ t.property
      exact ⟨a,rfl,(early _ ha (by simpa using e)).mpr (by simpa using hb)⟩
  have pr (s) (hs : P s) : ∃ a, P (s ++ [a]) := by
    rcases lt_or_ge s.length d with h|h
    · obtain ⟨b,hb⟩ := apr _ ((early _ hs.1 h.le).mp hs)
      obtain ⟨a,_,ha⟩ := child s hs h b hb
      exact ⟨a,ha⟩
    · exact ⟨_,late s hs h _ (hm s hs.1) (fun _ => rfl)⟩
  refine ⟨⟨B,(strategy_iff _ _ _).mpr ⟨(early [] (T i).root (Nat.zero_le _)).mpr ar,
    fun _ h => h.1,pr,?_,?_⟩⟩,fun t => early _ t.property⟩
  · intro s hs hp a ha
    change P s at hs
    rcases lt_or_ge s.length d with h|h
    · have hl : (s ++ [a]).length ≤ d := by simpa using h
      apply (early _ ha hl).mpr
      rw [List.map_append]
      exact ao _ ((early _ hs.1 h.le).mp hs) (by simpa [turn] using hp) (f a)
        (by change Legal F (s.map f ++ [f a]); simpa [f] using legalMap F i ⟨_,ha⟩ hl)
    · exact late s hs h a ha (fun e => (hp e).elim)
  · intro s hs hp
    obtain ⟨a,ha⟩ := pr s hs
    refine ⟨a,ha,?_⟩
    intro b hb
    change P (s ++ [b]) at hb
    change P s at hs
    rcases lt_or_ge s.length d with h|h
    · have hu := au _ ((early _ hs.1 h.le).mp hs) (by simpa [turn] using hp)
      apply f.injective
      exact hu.unique (by simpa using (early _ hb.1 (by simpa using h)).mp hb)
        (by simpa using (early _ ha.1 (by simpa using h)).mp ha)
    · exact (hb.2.2 _ _ (List.prefix_refl _) h hp hs.1).trans
        (ha.2.2 _ _ (List.prefix_refl _) h hp hs.1).symm

variable {p : Player}
noncomputable def approx (A : Strategies (limitGame F) p) (n i : ℕ) : Strategies (T i) p :=
  if i < n then ((C i).transfer p).send (approx A n (i+1))
  else (extendStrategy F i p A).choose
termination_by n-i

theorem approxEarly (A : Strategies (limitGame F) p) (n i : ℕ)
    (t : Subgame (T i)) (h : t.val.length ≤ 2*(k+i)) :
    t.val ∈ (approx F A n i).val.val ↔ t.val.map (F.label i) ∈ A.val.val := by
  rw [approx]
  split
  · obtain ⟨s,rfl⟩ := ontoEarly (C i).toProjection t h
    rw [(C i).length_eq] at h
    rw [((C i).transfer p).early _ s h,← F.step i s h]
    exact approxEarly A n (i+1) s (by omega)
  · exact (extendStrategy F i p A).choose_spec t h
termination_by n-i

open PC2D1.FND05.SequenceTrees renaming Tree → PlayTree

theorem thru {X : Type u} {A B : PlayTree X} {m : ℕ} :
    through A m = through B m ↔
      ∀ s : List X, s.length ≤ m → (s ∈ A.val ↔ s ∈ B.val) := by
  constructor
  · intro h s hs
    exact ⟨fun a => (show s ∈ (through B m).val by rw [← h]; exact ⟨a,hs⟩).1,
      fun b => (show s ∈ (through A m).val by rw [h]; exact ⟨b,hs⟩).1⟩
  · intro h
    apply Subtype.ext
    ext s
    exact ⟨fun a => ⟨(h s a.2).mp a.1,a.2⟩,fun b => ⟨(h s b.2).mpr b.1,b.2⟩⟩

theorem approxStep (A : Strategies (limitGame F) p) (n i : ℕ) (h : i < n) :
    approx F A n i = ((C i).transfer p).send (approx F A n (i+1)) := by
  rw [approx,if_pos h]

theorem approxAgree (A B : Strategies (limitGame F) p) (n l m i : ℕ)
    (hn : m ≤ n) (hl : m ≤ l) (h : through A.val m = through B.val m) :
    through (approx F A n i).val m = through (approx F B l i).val m := by
  by_cases hi : m ≤ i
  · apply thru.mpr
    intro s hs
    by_cases ht : s ∈ (T i).tree.val
    · let t : Subgame (T i) := ⟨s,ht⟩
      have e : t.val.length ≤ 2*(k+i) := hs.trans (by omega)
      exact (approxEarly F A n i t e).trans ((thru.mp h _ (by simpa [t] using hs)).trans
        (approxEarly F B l i t e).symm)
    · exact iff_of_false (fun q => ht (((approx F A n i).property.1.2.1 q).1))
        (fun q => ht (((approx F B l i).property.1.2.1 q).1))
  · rw [approxStep F A n i (by omega),approxStep F B l i (by omega)]
    exact ((C i).transfer p).through_eq m _ _ (approxAgree A B n l m (i+1) hn hl h)
termination_by m-i

theorem glue {X : Type u} {G : Game X} (B : ℕ → Strategies G p)
    (h : ∀ m n, m ≤ n → through (B m).val m = through (B n).val m) :
    ∃ D : Strategies G p, ∀ m, through D.val m = through (B m).val m := by
  let P (s : List X) := s ∈ (B s.length).val.val
  have eq (n : ℕ) (s : List X) (hs : s.length ≤ n) : P s ↔ s ∈ (B n).val.val :=
    thru.mp (h _ _ hs) s le_rfl
  let D : PlayTree X := ⟨P,by
    intro s t hp ht
    exact (eq _ _ hp.length_le).mpr ((B t.length).val.property hp ht)⟩
  have child (s : List X) (a : X) : P (s ++ [a]) ↔ s ++ [a] ∈ (B (s.length+1)).val.val :=
    eq _ _ (by simp)
  have st (n : ℕ) := (strategy_iff _ _ _).mp (B n).property
  have mem (s) (hs : P s) := (eq (s.length+1) s (by omega)).mp hs
  refine ⟨⟨D,(strategy_iff _ _ _).mpr ⟨(st 0).1,fun s hs => (st s.length).2.1 hs,?_,?_,?_⟩⟩,
    fun m => thru.mpr (eq m)⟩
  · intro s hs
    obtain ⟨a,ha⟩ := (st _).2.2.1 _ (mem s hs)
    exact ⟨a,(child s a).mpr ha⟩
  · intro s hs hp a ha
    exact (child s a).mpr ((st _).2.2.2.1 _ (mem s hs) hp a ha)
  · intro s hs hp
    obtain ⟨a,ha,ua⟩ := (st _).2.2.2.2 _ (mem s hs) hp
    exact ⟨a,(child s a).mpr ha,fun b hb => ua b ((child s b).mp hb)⟩

theorem sendExists (A : Strategies (limitGame F) p) (i : ℕ) :
    ∃ D : Strategies (T i) p, ∀ m, through D.val m = through (approx F A m i).val m :=
  glue (fun n => approx F A n i) (fun m n h => approxAgree F A A m n m i le_rfl h rfl)

noncomputable def send (A : Strategies (limitGame F) p) (i : ℕ) := (sendExists F A i).choose

theorem sendApprox (A : Strategies (limitGame F) p) (i m n : ℕ) (h : m ≤ n) :
    through (send F A i).val m = through (approx F A n i).val m :=
  ((sendExists F A i).choose_spec m).trans (approxAgree F A A m n m i le_rfl h rfl)

theorem sendStep (A : Strategies (limitGame F) p) (i : ℕ) :
    send F A i = ((C i).transfer p).send (send F A (i+1)) := by
  apply Subtype.ext
  apply Subtype.ext
  ext s
  refine (thru (A := (send F A i).val) (B := (((C i).transfer p).send (send F A (i+1))).val) (m := s.length)).mp ?_ s le_rfl
  rw [sendApprox F A i s.length (s.length+i+1) (by omega),approxStep F A _ i (by omega)]
  exact ((C i).transfer p).through_eq _ _ _ (sendApprox F A (i+1) _ _ (by omega)).symm

theorem sendEarly (A : Strategies (limitGame F) p) (i : ℕ) (t : Subgame (T i))
    (h : t.val.length ≤ 2*(k+i)) :
    t.val ∈ (send F A i).val.val ↔ t.val.map (F.label i) ∈ A.val.val :=
  (thru.mp (sendApprox F A i _ _ le_rfl) t.val le_rfl).trans (approxEarly F A _ i t h)

abbrev Path (A : Strategies (limitGame F) p) (i : ℕ) := ↥(body (send F A i).val)

def node (A : Strategies (limitGame F) p) (i : ℕ) (x : Path F A i) (n : ℕ) :
    Subgame (T i) := ⟨initial x.val n,((send F A i).property.1.2.1 (x.property n)).1⟩

theorem pathStep (A : Strategies (limitGame F) p) (i : ℕ) (x : Path F A i) :
    ∃ z : Path F A (i+1), ∀ n,
      (C i).project (node F A (i+1) z n) = node F A i x n := by
  have h := (congrArg (fun b : Strategies (T i) p => x.val ∈ body b.val) (sendStep F A i)).mp x.property
  obtain ⟨z,hz,he⟩ := ((C i).transfer p).lift _ x.val h
  exact ⟨⟨z,hz⟩,fun n => Subtype.ext (he n).choose_spec⟩

theorem liftPath (A : Strategies (limitGame F) p) (i : ℕ) (y : Path F A i) :
    ∃ x ∈ body A.val, ∀ n, ∃ h : initial x n ∈ (limitGame F).tree.val,
      (coord F i ⟨initial x n,h⟩).val = initial y.val n := by
  choose nextRun hn using pathStep F A
  let z : ∀ j, Path F A (i+j) :=
    Nat.rec (motive := fun j => Path F A (i+j)) y (fun j => nextRun (i+j))
  let t := fun j n => node F A (i+j) (z j) n
  have step (j n : ℕ) : (C (i+j)).project (t (j+1) n) = t j n := hn (i+j) (z j) n
  have len (j n : ℕ) : (t j n).val.length = n := length_initial _ _
  let w := fun j n => (t j n).val.map (F.label (i+j))
  have stable (n j : ℕ) (h : n ≤ j) : w j n = w n n := by
    induction j,h using Nat.le_induction with
    | base => rfl
    | succ j hj ih =>
      change (t (j+1) n).val.map (F.label (i+j+1)) = _
      rw [F.step (i+j) _ (by rw [len]; omega),step]
      exact ih
  obtain ⟨x,hx⟩ := assemble (fun n => w n n)
    (fun n => (List.length_map ..).trans (len n n)) (by
      intro n
      rw [← stable n (n+1) (by omega)]
      apply List.IsPrefix.map
      exact ⟨[(z (n+1)).val n],by simp only [t,node,initial,List.ofFn_succ_last]; rfl⟩)
  refine ⟨x,?_,?_⟩
  · intro n
    rw [hx]
    exact (sendEarly F A (i+n) (t n n) (by rw [len]; omega)).mp ((z n).property n)
  · intro n
    have h : initial x n ∈ (limitGame F).tree.val := by
      rw [hx]
      exact legalMap F (i+n) (t n n) (by rw [len]; omega)
    let s : Subgame (limitGame F) := ⟨_,h⟩
    have down (j : ℕ) (e : coord F (i+j) s = t j n) : coord F i s = t 0 n := by
      induction j with
      | zero => exact e
      | succ j ih =>
        apply ih
        exact (coordStep F (i+j) s).trans ((congrArg (C (i+j)).project e).trans (step j n))
    have e : coord F (i+n) s = t n n := by
      apply Subtype.ext
      apply List.map_injective_iff.mpr (F.label (i+n)).injective
      rw [coordEarly F _ s (by change (initial x n).length ≤ _; rw [length_initial]; omega)]
      exact hx n
    exact ⟨h,congrArg Subtype.val (down n e)⟩

noncomputable def limitCover (i : ℕ) : KCover (k+i) (limitGame F) (T i) where
  toProjection := leg F i
  transfer p := {
    send := fun A => send F A i
    early := by
      intro A s hs
      exact (sendEarly F A i (coord F i s) ((coordLength F i s).le.trans hs)).trans
        (by rw [coordEarly F i s hs])
    through_eq := by
      intro m A B h
      exact (sendApprox F A i m m le_rfl).trans
        ((approxAgree F A B m m m i le_rfl le_rfl h).trans (sendApprox F B i m m le_rfl).symm)
    lift := fun A y hy => liftPath F A i ⟨y,hy⟩ }
end Tower

theorem tower : Expected.tower.{u} := by
  intro k M T C
  obtain ⟨f,hf⟩ := names C
  let F : Naming C := ⟨f,hf⟩
  exact ⟨Sigma M,limitGame F,limitCover F,coordStep F,fun i _ A => sendStep F A i⟩

end PC2D1.FND06.LimitCover
