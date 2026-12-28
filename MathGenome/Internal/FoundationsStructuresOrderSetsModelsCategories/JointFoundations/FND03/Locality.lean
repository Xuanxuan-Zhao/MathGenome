import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.FiniteLogic
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Locality

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure
open Specs.JointFoundations.FND03
open scoped Classical
universe u v w z d
namespace JointFoundations.FND03
namespace Locality
set_option linter.unusedSectionVars false
variable {L : Language.{u,v}} [L.IsRelational] [Finite (Σ n, L.Relations n)]
  {M : Type w} [L.Structure M] [Finite M] [Nonempty M]
  {N : Type z} [L.Structure N] [Finite N] [Nonempty N]
  {P : Type d} [L.Structure P] [Finite P] [Nonempty P]
  {A C : Set M} {B D : Set N} {f : M → N} {g : N → M}
  {x y t : M} {r s : ℕ}

lemma center (L : Language) [L.IsRelational] [Finite (Σ n, L.Relations n)]
    {X : Type*} [L.Structure X] [Finite X] [Nonempty X] (a : X) (n : ℕ) :
    a ∈ gaifmanBall L a n :=
  (mem_gaifmanBall L _ _ _).2 ⟨.nil, Nat.zero_le _⟩

lemma enlarge (h : y ∈ gaifmanBall L x r) (le : r ≤ s) : y ∈ gaifmanBall L x s := by
  obtain ⟨p,hp⟩ := (mem_gaifmanBall L _ _ _).1 h
  exact (mem_gaifmanBall L _ _ _).2 ⟨p,hp.trans le⟩

lemma reverseBall (h : y ∈ gaifmanBall L x r) : x ∈ gaifmanBall L y r := by
  obtain ⟨p,hp⟩ := (mem_gaifmanBall L _ _ _).1 h
  exact (mem_gaifmanBall L _ _ _).2 ⟨p.reverse, by simpa using hp⟩

lemma chain (h : y ∈ gaifmanBall L x r) (j : t ∈ gaifmanBall L y s) :
    t ∈ gaifmanBall L x (r+s) := by
  obtain ⟨p,hp⟩ := (mem_gaifmanBall L _ _ _).1 h
  obtain ⟨q,hq⟩ := (mem_gaifmanBall L _ _ _).1 j
  exact (mem_gaifmanBall L _ _ _).2 ⟨p.append q, by simpa using Nat.add_le_add hp hq⟩

lemma coord {k} {R : L.Relations k} {a : Fin k → M} (h : RelMap R a)
    {i : Fin k} (hi : a i = x) (j : Fin k) : a j ∈ gaifmanBall L x 1 := by
  by_cases e : x = a j
  · rw [← e]; exact center _ _ _
  have adj : (gaifmanGraph L M).Adj x (a j) := ⟨e,k,R,a,h,⟨i,hi⟩,⟨j,rfl⟩⟩
  exact (mem_gaifmanBall L _ _ _).2 ⟨.cons adj .nil, le_rfl⟩

lemma flipIso (h : InducedIso L A B f g) : InducedIso L B A g f := by
  refine ⟨h.backward,h.forward,h.right,h.left,?_⟩
  intro k R a ha
  have e : f ∘ (g ∘ a) = a := funext fun i => h.right _ (ha i)
  have z := (h.rel R (g ∘ a) (fun i => h.backward _ (ha i))).symm
  rw [e] at z
  exact z

lemma restrictIso (h : InducedIso L A B f g) (ca : C ⊆ A) (db : D ⊆ B)
    (fw : ∀ x ∈ C, f x ∈ D) (bw : ∀ y ∈ D, g y ∈ C) : InducedIso L C D f g :=
  ⟨fw,bw,fun a ha => h.left a (ca ha),fun b hb => h.right b (db hb),
    fun R a ha => h.rel R a fun i => ca (ha i)⟩

lemma mapBall (h : InducedIso L A B f g) (sub : gaifmanBall L x r ⊆ A)
    (hy : y ∈ gaifmanBall L x r) : f y ∈ gaifmanBall L (f x) r := by
  obtain ⟨p,hp⟩ := (mem_gaifmanBall L _ _ _).1 hy
  clear hy
  induction p generalizing r with
  | nil => exact center _ _ _
  | @cons a b c e p ih =>
    rw [SimpleGraph.Walk.length_cons] at hp
    obtain ⟨_,k,R,t,ht,⟨i,hi⟩,⟨j,hj⟩⟩ := e
    have hab := coord ht hi j
    rw [hj] at hab
    have hall : ∀ l, t l ∈ A := fun l => sub (enlarge (coord ht hi l) (by omega))
    have step := coord ((h.rel R t hall).mp ht) (i := i) (congrArg f hi) j
    simp only [Function.comp_apply,hj] at step
    exact enlarge (chain step (ih (r := p.length)
      (fun _ hz => sub (enlarge (chain hab hz) (by omega))) le_rfl)) (by omega)

lemma ballIso (h : InducedIso L A B f g) (sub : gaifmanBall L x r ⊆ A)
    (sub' : gaifmanBall L (f x) r ⊆ B) :
    InducedIso L (gaifmanBall L x r) (gaifmanBall L (f x) r) f g := by
  refine restrictIso h sub sub' (fun _ => mapBall h sub) ?_
  intro b hb
  simpa only [h.left x (sub (center L x r))] using mapBall (flipIso h) sub' hb

lemma reflRoot (L : Language.{u,v}) [L.IsRelational] [Finite (Σ n, L.Relations n)]
    {X : Type*} [L.Structure X] [Finite X] [Nonempty X] (n : ℕ) (a : X) :
    rootedIso L n a a :=
  ⟨id,id,rfl,fun _ h => h,fun _ h => h,fun _ _ => rfl,fun _ _ => rfl,fun _ _ _ => Iff.rfl⟩

lemma revRoot {b : N} (h : rootedIso L r x b) : rootedIso L r b x := by
  obtain ⟨f,g,rfl,h⟩ := h
  exact ⟨g,f,h.left _ (center _ _ _),flipIso h⟩

lemma joinRoot {b : N} {c : P} (h : rootedIso L r x b) (j : rootedIso L r b c) :
    rootedIso L r x c := by
  obtain ⟨f,g,rfl,h⟩ := h
  obtain ⟨u,v,rfl,j⟩ := j
  refine ⟨u ∘ f,g ∘ v,rfl,fun _ ha => j.forward _ (h.forward _ ha),
    fun _ hc => h.backward _ (j.backward _ hc),?_,?_,?_⟩
  · intro a ha
    simp only [Function.comp_apply,j.left _ (h.forward _ ha),h.left _ ha]
  · intro c hc
    simp only [Function.comp_apply,h.right _ (j.backward _ hc),j.right _ hc]
  · intro k R t ht
    exact (h.rel R t ht).trans (j.rel R _ fun i => h.forward _ (ht i))

lemma shrinkRoot {b : N} (h : rootedIso L r x b) (le : s ≤ r) : rootedIso L s x b := by
  obtain ⟨f,g,rfl,h⟩ := h
  exact ⟨f,g,rfl,ballIso h (fun _ ha => enlarge ha le) (fun _ hb => enlarge hb le)⟩

private noncomputable def pairSets {X Y : Type*} [Finite X] [Finite Y]
    (a : Set X) (b : Set Y) (h : Nat.card a = Nat.card b) : a ≃ b := by
  letI := Fintype.ofFinite a
  letI := Fintype.ofFinite b
  exact Fintype.equivOfCardEq (by simpa only [Nat.card_eq_fintype_card] using h)

private lemma pairInj {X Y : Type*} [Finite X] [Finite Y]
    {a c : Set X} {b d : Set Y} {h : Nat.card a = Nat.card b}
    {j : Nat.card c = Nat.card d} {x : a} {y : c} (e : a = c) (l : b = d)
    (k : (pairSets a b h x).val = (pairSets c d j y).val) : x.val = y.val := by
  subst c d
  exact congrArg Subtype.val ((pairSets a b h).injective (Subtype.ext k))

lemma matching (hc : equalRootCounts L r M N) :
    ∃ p : M → N, Function.Injective p ∧ ∀ a, rootedIso L r a (p a) := by
  let a : M → Set M := fun x => {y | rootedIso L r x y}
  let b : M → Set N := fun x => {y | rootedIso L r x y}
  let p := fun x => pairSets (a x) (b x) (hc.1 x) ⟨x,reflRoot L r x⟩
  refine ⟨fun x => (p x).val,?_,fun x => (p x).property⟩
  intro x y e
  have hx : rootedIso L r x (p x).val := (p x).property
  change (p x).val = (p y).val at e
  rw [e] at hx
  have hy : rootedIso L r y (p y).val := (p y).property
  have h := joinRoot hx (revRoot hy)
  apply pairInj (x := (⟨x,reflRoot L r x⟩ : a x)) (y := (⟨y,reflRoot L r y⟩ : a y))
    (b := b x) (d := b y) (h := hc.1 x) (j := hc.1 y) _ _ e
  all_goals
    exact Set.ext fun _ => ⟨joinRoot (revRoot h),joinRoot h⟩

def Apart (L : Language.{u,v}) [L.IsRelational] [Finite (Σ n, L.Relations n)]
    {X : Type*} [L.Structure X] [Finite X] [Nonempty X] (U V : Set X) : Prop :=
  ∀ a ∈ U, ∀ b ∈ V, b ∉ gaifmanBall L a 1

lemma outside (h : Apart L A C) (hx : x ∈ C) : x ∉ A :=
  fun ha => h x ha x hx (center _ _ _)

private lemma glueForward {u : M → N} {v : N → M}
    (h : InducedIso L A B f g) (j : InducedIso L C D u v)
    (ac : Apart L A C)
    (F : M → N) (G : N → M)
    (fa : ∀ x ∈ A, F x = f x) (fc : ∀ x ∈ C, F x = u x)
    (gb : ∀ y ∈ B, G y = g y) (gd : ∀ y ∈ D, G y = v y) :
    (∀ a ∈ A ∪ C, F a ∈ B ∪ D) ∧ (∀ a ∈ A ∪ C, G (F a) = a) ∧
    ∀ {k} (R : L.Relations k) (t : Fin k → M), (∀ i, t i ∈ A ∪ C) →
      RelMap R t → RelMap R (F ∘ t) := by
  refine ⟨?_,?_,?_⟩
  · rintro a (ha|ha)
    · rw [fa a ha]; exact Or.inl (h.forward a ha)
    · rw [fc a ha]; exact Or.inr (j.forward a ha)
  · rintro a (ha|ha)
    · rw [fa a ha,gb _ (h.forward a ha),h.left a ha]
    · rw [fc a ha,gd _ (j.forward a ha),j.left a ha]
  · intro k R t ht hr
    by_cases e : ∃ i, t i ∈ A
    · obtain ⟨i,hi⟩ := e
      have allA : ∀ l, t l ∈ A := fun l =>
        (ht l).resolve_right fun hl => ac _ hi _ hl (coord hr (i := i) rfl l)
      rw [show F ∘ t = f ∘ t from funext fun l => fa _ (allA l)]
      exact (h.rel R t allA).mp hr
    · have allC : ∀ l, t l ∈ C := fun l =>
        (ht l).resolve_left fun hl => e ⟨l,hl⟩
      rw [show F ∘ t = u ∘ t from funext fun l => fc _ (allC l)]
      exact (j.rel R t allC).mp hr

lemma glue {u : M → N} {v : N → M}
    (h : InducedIso L A B f g) (j : InducedIso L C D u v)
    (ac : Apart L A C) (bd : Apart L B D) :
    ∃ F G, InducedIso L (A ∪ C) (B ∪ D) F G ∧
      (∀ x ∈ A, F x = f x) ∧ (∀ x ∈ C, F x = u x) := by
  let F := fun x => if x ∈ A then f x else u x
  let G := fun y => if y ∈ B then g y else v y
  have fa : ∀ x ∈ A, F x = f x := fun _ ha => ite_eq_left ha
  have fc : ∀ x ∈ C, F x = u x := fun _ hc => ite_eq_right (outside ac hc)
  have gb : ∀ y ∈ B, G y = g y := fun _ hb => ite_eq_left hb
  have gd : ∀ y ∈ D, G y = v y := fun _ hd => ite_eq_right (outside bd hd)
  obtain ⟨fw,left,fr⟩ := glueForward h j ac F G fa fc gb gd
  obtain ⟨bw,right,br⟩ := glueForward (flipIso h) (flipIso j) bd G F gb gd fa fc
  refine ⟨F,G,⟨fw,bw,left,right,?_⟩,fa,fc⟩
  intro k R t ht
  refine ⟨fr R t ht,fun hr => ?_⟩
  have z := br R (F ∘ t) (fun i => fw _ (ht i)) hr
  rwa [show G ∘ (F ∘ t) = t from funext fun i => left _ (ht i)] at z

variable {m : ℕ} {a : Fin m → M} {b : Fin m → N}

def region (L : Language.{u,v}) [L.IsRelational] [Finite (Σ n, L.Relations n)]
    {X : Type*} [L.Structure X] [Finite X] [Nonempty X]
    (a : Fin m → X) (r : ℕ) : Set X :=
  {x | ∃ i, x ∈ gaifmanBall L (a i) r}

lemma old (L : Language.{u,v}) [L.IsRelational] [Finite (Σ n, L.Relations n)]
    {X : Type*} [L.Structure X] [Finite X] [Nonempty X]
    (a : Fin m → X) (r : ℕ) (i : Fin m) : a i ∈ region L a r :=
  ⟨i,center _ _ _⟩

lemma monoRegion (le : s ≤ r) : region L a s ⊆ region L a r := by
  rintro x ⟨i,hi⟩
  exact ⟨i,enlarge hi le⟩

lemma farApart (hx : x ∉ region L a (2*s+1)) :
    Apart L (region L a s) (gaifmanBall L x s) := by
  rintro y ⟨i,hi⟩ z hz adj
  exact hx ⟨i,enlarge (chain (chain hi adj) (reverseBall hz)) (by omega)⟩

lemma nearSub (hx : x ∈ region L a (2*s+1)) :
    gaifmanBall L x s ⊆ region L a (3*s+1) := by
  obtain ⟨i,hi⟩ := hx
  exact fun _ hz => ⟨i,enlarge (chain hi hz) (by omega)⟩

lemma snocRegion : region L (Fin.snoc a x) s = region L a s ∪ gaifmanBall L x s := by
  ext y
  constructor
  · rintro ⟨i,hi⟩
    induction i using Fin.lastCases with
    | last => exact Or.inr (by simpa using hi)
    | cast i => exact Or.inl ⟨i,by simpa using hi⟩
  · rintro (⟨i,hi⟩|hi)
    · exact ⟨i.castSucc,by simpa using hi⟩
    · exact ⟨Fin.last m,by simpa using hi⟩

def Position (L : Language.{u,v}) [L.IsRelational] [Finite (Σ n, L.Relations n)]
    {X : Type w} [L.Structure X] [Finite X] [Nonempty X]
    {Y : Type z} [L.Structure Y] [Finite Y] [Nonempty Y]
    (r : ℕ) (a : Fin m → X) (b : Fin m → Y) : Prop :=
  ∃ F G, InducedIso L (region L a r) (region L b r) F G ∧ ∀ i, F (a i) = b i

lemma reverseNames (h : InducedIso L (region L a r) (region L b r) f g)
    (e : ∀ i, f (a i) = b i) : ∀ i, g (b i) = a i := by
  intro i
  rw [← e i,h.left _ (old L a r i)]

lemma reversePos (h : Position L r a b) : Position L r b a := by
  obtain ⟨f,g,h,e⟩ := h
  exact ⟨g,f,flipIso h,reverseNames h e⟩

lemma mapRegion (h : InducedIso L (region L a r) (region L b r) f g)
    (e : ∀ i, f (a i) = b i) (le : s ≤ r) :
    ∀ x ∈ region L a s, f x ∈ region L b s := by
  rintro x ⟨i,hi⟩
  refine ⟨i,?_⟩
  rw [← e i]
  exact mapBall h (fun _ hz => ⟨i,enlarge hz le⟩) hi

lemma smaller (h : InducedIso L (region L a r) (region L b r) f g)
    (e : ∀ i, f (a i) = b i) (le : s ≤ r) :
    InducedIso L (region L a s) (region L b s) f g :=
  restrictIso h (monoRegion le) (monoRegion le) (mapRegion h e le)
    (mapRegion (flipIso h) (reverseNames h e) le)

lemma nearIso (h : InducedIso L (region L a (3*s+1)) (region L b (3*s+1)) f g)
    (e : ∀ i, f (a i) = b i) (hx : x ∈ region L a (2*s+1)) :
    InducedIso L (gaifmanBall L x s) (gaifmanBall L (f x) s) f g :=
  ballIso h (nearSub hx) (nearSub (mapRegion h e (by omega) x hx))

/-- If all matching roots were near, the global matching followed by the inverse
local map would inject the finite small type class into itself, missing x. -/
lemma farMatch (h : InducedIso L (region L a (3*s+1)) (region L b (3*s+1)) f g)
    (e : ∀ i, f (a i) = b i) (hx : x ∉ region L a (2*s+1))
    (hc : equalRootCounts L r M N) (le : s ≤ r) :
    ∃ y : N, y ∉ region L b (2*s+1) ∧ rootedIso L s x y := by
  obtain ⟨p,inj,hp⟩ := matching hc
  by_contra! bad
  let T := {z : M // rootedIso L s x z}
  have same (z : T) : rootedIso L s x (p z.val) :=
    joinRoot z.property (shrinkRoot (hp z.val) le)
  have near (z : T) : p z.val ∈ region L b (2*s+1) := by
    by_contra hn
    exact bad _ hn (same z)
  have back (z : T) : rootedIso L s (p z.val) (g (p z.val)) :=
    ⟨g,f,rfl,nearIso (flipIso h) (reverseNames h e) (near z)⟩
  let F : T → T := fun z => ⟨g (p z.val),joinRoot (same z) (back z)⟩
  have checkF (z : T) : f (F z).val = p z.val :=
    h.right _ (monoRegion (by omega) (near z))
  have fi : Function.Injective F := by
    intro z w eq
    apply Subtype.ext
    apply inj
    rw [← checkF z,eq,checkF w]
  obtain ⟨z,hz⟩ := Finite.surjective_of_injective fi ⟨x,reflRoot L s x⟩
  apply hx
  have eq : (F z).val = x := congrArg Subtype.val hz
  rw [← eq]
  exact mapRegion (flipIso h) (reverseNames h e) (by omega) _ (near z)

lemma extendPos {y : N} (h : InducedIso L (region L a s ∪ gaifmanBall L x s)
    (region L b s ∪ gaifmanBall L y s) f g)
    (e : ∀ i, f (a i) = b i) (ex : f x = y) :
    Position L s (Fin.snoc a x) (Fin.snoc b y) := by
  refine ⟨f,g,by rw [snocRegion,snocRegion]; exact h,?_⟩
  intro i
  induction i using Fin.lastCases with
  | last => simpa using ex
  | cast i => simpa using e i

lemma move (pos : Position L (3*s+1) a b)
    (hc : equalRootCounts L r M N) (le : s ≤ r) (x : M) :
    ∃ y : N, Position L s (Fin.snoc a x) (Fin.snoc b y) := by
  obtain ⟨f,g,h,e⟩ := pos
  have small := smaller h e (s := s) (by omega)
  by_cases hx : x ∈ region L a (2*s+1)
  · have j := nearIso h e hx
    have hy := mapRegion h e (by omega) x hx
    refine ⟨f x,extendPos (g := g) ?_ e rfl⟩
    apply restrictIso h (Set.union_subset (monoRegion (by omega)) (nearSub hx))
      (Set.union_subset (monoRegion (by omega)) (nearSub hy))
    · exact fun _ hz => Or.imp (small.forward _) (j.forward _) hz
    · exact fun _ hz => Or.imp (small.backward _) (j.backward _) hz
  · obtain ⟨y,hy,u,v,ey,j⟩ := farMatch h e hx hc le
    obtain ⟨F,G,k,fa,fx⟩ := glue small j (farApart hx) (farApart hy)
    exact ⟨y,extendPos k (fun i => (fa _ (old L a s i)).trans (e i))
      ((fx _ (center _ _ _)).trans ey)⟩

lemma finish (pos : Position L r a b) : tuplePartialIso L a b := by
  obtain ⟨f,g,h,e⟩ := pos
  constructor
  · intro i j
    constructor
    · intro eq
      rw [← e i,eq,e j]
    · intro eq
      have d := reverseNames h e
      rw [← d i,eq,d j]
  · intro k R t
    have eq : f ∘ (a ∘ t) = b ∘ t := funext fun i => e (t i)
    rw [← eq]
    exact h.rel R _ fun i => old L a r (t i)

lemma strategy (hc : equalRootCounts L r M N) (q : ℕ)
    (le : localityRadius q ≤ r) (pos : Position L (localityRadius q) a b) :
    efWin L q a b := by
  induction q generalizing m with
  | zero =>
    rw [efWin,efWin_value]
    exact finish pos
  | succ q ih =>
    rw [localityRadius] at le pos
    have ls : localityRadius q ≤ r := by omega
    rw [efWin,efWin_value]
    constructor
    · intro x
      obtain ⟨y,h⟩ := move pos hc ls x
      exact ⟨y,ih ls h⟩
    · intro y
      have hc' : equalRootCounts L r N M := ⟨hc.2,hc.1⟩
      obtain ⟨x,h⟩ := move (reversePos pos) hc' ls y
      exact ⟨x,ih ls (reversePos h)⟩

/-- Restrict one matched pair of balls to the empty regions. This retains
agreement of all relations of arity zero, even for a zero-round game. -/
lemma start (hc : equalRootCounts L r M N) :
    Position L r (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N) := by
  obtain ⟨p,_,hp⟩ := matching hc
  obtain ⟨x⟩ := ‹Nonempty M›
  obtain ⟨f,g,_,h⟩ := hp x
  refine ⟨f,g,restrictIso h ?_ ?_ ?_ ?_,fun i => i.elim0⟩
  all_goals rintro _ ⟨i,_⟩; exact i.elim0

end Locality

theorem locality (L : Language.{u,v}) [L.IsRelational] [Finite (Σ n, L.Relations n)]
    (M : Type w) (N : Type z)
    [L.Structure M] [Finite M] [Nonempty M]
    [L.Structure N] [Finite N] [Nonempty N] (q : ℕ)
    (hc : equalRootCounts L (localityRadius q) M N) :
    efWin L q (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N) :=
  Locality.strategy hc q le_rfl (Locality.start hc)

end JointFoundations.FND03
