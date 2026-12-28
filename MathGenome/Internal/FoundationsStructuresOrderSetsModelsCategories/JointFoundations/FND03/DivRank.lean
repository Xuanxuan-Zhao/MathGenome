import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.DivRank
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Fork
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Ambient
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Extraction
import Batteries.Tactic.OpenPrivate
open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Cardinal Filter Set
universe u v w z t
namespace JointFoundations.FND03
namespace DR
open BF

set_option linter.unusedSectionVars false
variable {L : Language.{u,v}} {n d k : ℕ} {m : Fin d → ℕ}
  {Δ : ∀ i, L.Formula (Fin n ⊕ Fin (m i))}
  {M : Type w} [L.Structure M] [Nonempty M]
  {N : Type z} [L.Structure N] [Nonempty N] {κ : Cardinal.{z}}

def Bad {p : ℕ} (φ : L.Formula (Fin n ⊕ Fin p)) (k : ℕ)
    (s : ℕ → Fin p → M) :=
  ∀ j : Fin k → ℕ, Function.Injective j →
    ¬ ∃ a : Fin n → M, ∀ r, φ.Realize (Sum.elim a (s (j r)))

noncomputable def joint {p : ℕ} (φ : L.Formula (Fin n ⊕ Fin p)) (k : ℕ) :
    L.Formula (Fin k × Fin p) :=
  (Formula.iInf fun r : Fin k =>
    φ.relabel (Sum.elim Sum.inr (fun i => Sum.inl (r,i)))).iExs (Fin n)

lemma joint_iff {p : ℕ} (φ : L.Formula (Fin n ⊕ Fin p)) (s : ℕ → Fin p → M)
    (j : Fin k → ℕ) :
    (joint φ k).Realize (subtuple s j) ↔
      ∃ a : Fin n → M, ∀ r, φ.Realize (Sum.elim a (s (j r))) := by
  rw [joint, Formula.realize_iExs]
  apply exists_congr
  intro a
  rw [Formula.realize_iInf]
  apply forall_congr'
  intro r
  apply Formula.realize_relabel.trans
  exact iff_of_eq (congrArg φ.Realize (funext fun x => by cases x <;> rfl))

lemma mono {P Q : Set (Fin n → M)} {h : ℕ} (r : divRankGE Δ k P h)
    (hp : P ⊆ Q) (l : ℕ) (hl : l ≤ h) : divRankGE Δ k Q l := by
  induction h generalizing P Q l with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hl
    rw [divRankGE] at *
    exact r.mono hp
  | succ h ih =>
    rw [divRankGE] at r
    obtain ⟨i,s,b,f⟩ := r
    cases l with
    | zero => exact ih (f 0) (fun _ a => hp a.1) 0 (Nat.zero_le _)
    | succ l =>
      rw [divRankGE]
      exact ⟨i,s,b,fun j => ih (Q := {a | a ∈ Q ∧ (Δ i).Realize (Sum.elim a (s j))}) (f j) (fun _ a => ⟨hp a.1,a.2⟩) l (by omega)⟩

lemma countSmall {α : Type t} [Countable α] (hk : ℵ₀ < κ) : Below κ α := by
  unfold Below
  exact (Cardinal.lift_le.mpr (mk_le_aleph0 (α := α))).trans_lt (by simpa using lift_lt.{z,t}.mpr hk)

/-- Transport a tree along a partial elementary relation into a saturated target.
At each node extend the relation to include all countably many children. -/
lemma move {P : Set (Fin n → M)} {Q : Set (Fin n → N)} {h : ℕ}
    (hs : IsSaturated L N κ) (hk : ℵ₀ < κ) {R : Set (M × N)}
    (g : Good L R) (hr : Below κ R)
    (r : divRankGE Δ k P h)
    (hp : ∀ {S : Set (M × N)}, Good L S → R ⊆ S →
      ∀ a b, (∀ j, (a j,b j) ∈ S) → a ∈ P → b ∈ Q) :
    divRankGE Δ k Q h := by
  induction h generalizing R P Q with
  | zero =>
    rw [divRankGE] at r ⊢
    obtain ⟨a,ha⟩ := r
    obtain ⟨S,b,g',sub,hb⟩ := Good.many hs a g hr
    exact ⟨b,hp g' sub a b hb ha⟩
  | succ h ih =>
    rw [divRankGE] at r ⊢
    obtain ⟨i,s,b,f⟩ := r
    let x := fun l : ℕ × Fin (m i) => s l.1 l.2
    obtain ⟨S,g',sub,sm,cov⟩ := Ambient.extendLeft g hs hr _ ((countSmall hk).rng x)
    choose y hy using fun l => cov (x l) (mem_range_self l)
    let t := fun j a => y (j,a)
    refine ⟨i,t,?_,fun j => ih g' sm (f j) ?_⟩
    · intro j hj a
      apply b j hj
      rw [← joint_iff] at a ⊢
      exact (g'.all (subtuple s j) (subtuple t j) (fun r => hy (j r.1,r.2)) _).mpr a
    · intro U gu su a c hac ha
      refine ⟨hp gu (sub.trans su) a c hac ha.1,?_⟩
      apply (gu.all (Sum.elim a (s j)) (Sum.elim c (t j)) _ (Δ i)).mp ha.2
      rintro (l|l)
      · exact hac l
      · exact su (hy (j,l))



section Ultra
variable {D : Type t} {U : Ultrafilter D}
abbrev PowM (U : Ultrafilter D) (M : Type w) :=
  Filter.Product (U : Filter D) (fun _ => M)
def limT (U : Ultrafilter D) {α : Type*} (x : D → α → M) : α → PowM U M :=
  fun i => ((fun d => x d i) : PowM U M)

lemma los {α : Type*} (φ : L.Formula α) (x : D → α → M) :
    φ.Realize (limT U x) ↔ ∀ᶠ e in U, φ.Realize (x e) :=
  Ultraproduct.realize_formula_cast (u := U) (M := fun _ => M) φ (fun i e => x e i)

lemma pick {α : Type*} [Nonempty α] {P : D → α → Prop}
    (h : ∀ᶠ e in U, ∃ a, P e a) : ∃ f : D → α, ∀ᶠ e in U, P e (f e) := by
  classical
  refine ⟨fun e => if he : ∃ a, P e a then he.choose else Classical.arbitrary _, ?_⟩
  filter_upwards [h] with e he
  rw [dite_eq_left he]
  exact he.choose_spec

lemma badLim {p : ℕ} {φ : L.Formula (Fin n ⊕ Fin p)} {s : D → ℕ → Fin p → M}
    (b : ∀ j : Fin k → ℕ, Function.Injective j → ∀ᶠ e in U, ¬ ∃ a, ∀ r, φ.Realize (Sum.elim a (s e (j r)))) : Bad φ k (fun l => limT U (fun e => s e l)) := by
  intro j hj a
  rw [← joint_iff φ (fun l => limT U (fun e => s e l)) j] at a
  have t := (los (U := U) (joint φ k) (fun e => subtuple (s e) j)).mp a
  obtain ⟨e,be,te⟩ := ((b j hj).and t).exists
  exact be ((joint_iff _ _ _).mp te)

/-- Each finite height persists in the ultraproduct. Finiteness of the schema
list lets the ultrafilter pick a single schema at the root. -/
lemma rankLim {P : D → Set (Fin n → M)} {Q : Set (Fin n → PowM U M)} {h : ℕ}
    (r : ∀ᶠ e in U, divRankGE Δ k (P e) h)
    (hp : ∀ a : D → Fin n → M, (∀ᶠ e in U, a e ∈ P e) → limT U a ∈ Q) :
    divRankGE Δ k Q h := by
  induction h generalizing P Q with
  | zero =>
    simp only [divRankGE, Set.Nonempty] at r ⊢
    obtain ⟨a,ha⟩ := pick r
    exact ⟨_, hp a ha⟩
  | succ h ih =>
    simp only [divRankGE] at r ⊢
    obtain ⟨i,hi⟩ := Ultrafilter.eventually_exists_iff.mp r
    obtain ⟨s,hs⟩ := pick hi
    refine ⟨i,fun l => limT U (fun e => s e l),badLim (fun j hj => hs.mono fun _ a => a.1 j hj),?_⟩
    intro l
    refine ih (P := fun e => {a | a ∈ P e ∧ (Δ i).Realize (Sum.elim a (s e l))})
      (hs.mono fun _ a => a.2 l) ?_
    intro a ha
    refine ⟨hp a (ha.mono fun _ b => b.1),?_⟩
    have t := (los (U := U) (Δ i) (fun e => Sum.elim (a e) (s e l))).mpr
      (ha.mono fun _ b => b.2)
    convert t using 1
    funext x
    cases x <;> rfl
end Ultra



abbrev Block {d : ℕ} (m : Fin d → ℕ) (N : Type z) := Σ i, Fin (m i) → N
def params (X : Set (Block m N)) : Set N := {x | ∃ b ∈ X, x ∈ range b.2}
def holds (Δ : ∀ i, L.Formula (Fin n ⊕ Fin (m i))) (b : Block m N) (a : Fin n → N) :=
  (Δ b.1).Realize (Sum.elim a b.2)
def paths (Δ : ∀ i, L.Formula (Fin n ⊕ Fin (m i))) (F : Finset (Block m N)) :
    Set (Fin n → N) := {a | ∀ b ∈ F, holds Δ b a}
def Rich (Δ : ∀ i, L.Formula (Fin n ⊕ Fin (m i))) (k : ℕ) (X : Set (Block m N)) :=
  ∀ F : Finset (Block m N), ↑F ⊆ X → ∀ h, divRankGE Δ k (paths Δ F) h

variable {X : Set (Block m N)} {A : Set N} {D : Type t}
def diag (U : Ultrafilter D) (x : N) : PowM U N := ((fun _ : D => x) : PowM U N)

lemma realizeLim (hs : IsSaturated L N κ) (hk : ℵ₀ < κ) (ha : #A < κ)
    (U : Ultrafilter D) {α : Type*} [Countable α] (x : α → PowM U N) :
    ∃ (S : Set (PowM U N × N)) (y : α → N), Good L S ∧ Below κ S ∧
      (∀ a ∈ A, (diag U a,a) ∈ S) ∧ ∀ i, (x i,y i) ∈ S := by
  let R := range (fun a : A => (diag U a.val,a.val))
  have hr : Below κ R := Below.rng (show Below κ A by simpa [Below]) _
  have g : Good L R := by
    intro l a b hab φ
    have he : a = limT U (fun _ => b) := by
      funext i
      obtain ⟨j,hj⟩ := hab i
      exact (congrArg Prod.fst hj).symm.trans (congrArg (diag U) (congrArg Prod.snd hj))
    rw [he,los,eventually_const]
  obtain ⟨S,g',sub,sm,cov⟩ := Ambient.extendLeft g hs hr _ ((countSmall hk).rng x)
  choose y hy using fun i => cov (x i) (mem_range_self i)
  exact ⟨S,y,g',sm,fun a h => sub ⟨⟨a,h⟩,rfl⟩,hy⟩

lemma testLim {U : Ultrafilter D} {S : Set (PowM U N × N)} (g : Good L S)
    {α β : Type*} (φ : L.Formula (α ⊕ β)) (x : D → α → N) (y : α → N)
    (z : D → β → N) (w : β → N)
    (h : ∀ i, (limT U x i,y i) ∈ S) (f : ∀ j, (limT U z j,w j) ∈ S) :
    φ.Realize (Sum.elim y w) ↔ ∀ᶠ e in U, φ.Realize (Sum.elim (x e) (z e)) := by
  rw [← los]
  exact (g.all _ _ (fun i => by cases i with
    | inl i => exact h i
    | inr i => exact f i) φ).symm

/-- Realize a limit of sibling sequences over the old parameters. The same
partial elementary relation transports the rank witnesses for every finite subpath. -/
lemma siblings (hs : IsSaturated L N κ) (hk : ℵ₀ < κ) (ha : #A < κ)
    (sub : params X ⊆ A)
    (U : Ultrafilter D) (i : Fin d) (s : D → ℕ → Fin (m i) → N)
    (bad : ∀ j : Fin k → ℕ, Function.Injective j → ∀ᶠ e in U, ¬ ∃ a, ∀ r, (Δ i).Realize (Sum.elim a (s e (j r))))
    (r : ∀ F : Finset (Block m N), ↑F ⊆ X → ∀ h,
      ∀ᶠ e in U, ∀ l, divRankGE Δ k {a | a ∈ paths Δ F ∧ (Δ i).Realize (Sum.elim a (s e l))} h) :
    ∃ y : ℕ → Fin (m i) → N, Bad (Δ i) k y ∧ (∀ l, Rich Δ k (insert ⟨i,y l⟩ X)) ∧
    ∀ (l : ℕ) (j : Fin l → ℕ) (φ : L.Formula (A ⊕ (Fin l × Fin (m i)))),
      φ.Realize (Sum.elim Subtype.val (subtuple y j)) ↔
        ∀ᶠ e in U, φ.Realize (Sum.elim Subtype.val (subtuple (s e) j)) := by
  classical
  let x := fun l => limT U (fun e => s e l)
  obtain ⟨S,t,g,sm,fix,ht⟩ := realizeLim hs hk ha U
    (fun p : ℕ × Fin (m i) => x p.1 p.2)
  let y := fun l a => t (l,a)
  refine ⟨y,?_,?_,?_⟩
  · intro j hj a
    apply badLim bad j hj
    apply (joint_iff _ x j).mp
    exact (g.all (subtuple x j) (subtuple y j) (fun r => ht (j r.1,r.2)) _).mpr
      ((joint_iff _ y j).mpr a)
  · intro l F hf h
    let b : Block m N := ⟨i,y l⟩
    let E := F.erase b
    have he : ↑E ⊆ X := by
      intro c hc
      obtain ⟨ne,mc⟩ := Finset.mem_erase.mp hc
      exact (hf mc).resolve_left ne
    let P := fun e => {a | a ∈ paths Δ E ∧ (Δ i).Realize (Sum.elim a (s e l))}
    let Q := {a | ∃ z : D → Fin n → N, a = limT U z ∧ ∀ᶠ e in U, z e ∈ P e}
    have rq : divRankGE Δ k Q h := rankLim (P := P) ((r E he h).mono fun _ p => p l) (fun a ha => ⟨a,rfl,ha⟩)
    apply move hs hk g sm rq
    rintro R gr sr _ a hza ⟨z,rfl,hz⟩ c hc
    by_cases eq : c = b
    · subst c
      exact (testLim gr (Δ i) z a (fun e => s e l) (y l) hza
        (fun j => sr (ht (l,j)))).mpr (hz.mono fun _ u => u.2)
    · have mc : c ∈ E := Finset.mem_erase.mpr ⟨eq,hc⟩
      exact (testLim gr (Δ c.1) z a (fun _ => c.2) c.2 hza
        (fun j => sr (fix _ (sub ⟨c,he mc,j,rfl⟩)))).mpr (hz.mono fun _ u => u.1 c mc)
  · intro l j φ
    exact testLim g φ (fun _ => Subtype.val) Subtype.val (fun e => subtuple (s e) j)
      (subtuple y j) (fun a => fix _ a.property) (fun p => ht (j p.1,p.2))

open private sampling typeEq from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Extraction
open private instF realizeInst closureRealize from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Fork


/-- Take a limit over finite fragments and requested heights to retain unbounded
rank along each successor. -/
lemma first (hs : IsSaturated L N κ) (hk : ℵ₀ < κ) (ha : #A < κ)
    (sub : params X ⊆ A) (rx : Rich Δ k X) :
    ∃ (i : Fin d) (s : ℕ → Fin (m i) → N), Bad (Δ i) k s ∧
      ∀ l, Rich Δ k (insert ⟨i,s l⟩ X) := by
  classical
  let D := Finset X × ℕ
  let U := Ultrafilter.of (atTop : Filter D)
  let F := fun e : D => e.1.image (Subtype.val : X → Block m N)
  have h : ∀ᶠ e in U, divRankGE Δ k (paths Δ (F e)) (e.2+1) := by
    filter_upwards with e
    apply rx
    intro b hb
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hb
    exact a.property
  simp only [divRankGE] at h
  obtain ⟨i,hi⟩ := Ultrafilter.eventually_exists_iff.mp h
  obtain ⟨s,ht⟩ := pick hi
  have hb : ∀ᶠ e in U, Bad (Δ i) k (s e) := ht.mono fun _ b => b.1
  have hr (E : Finset (Block m N)) (he : ↑E ⊆ X) (l : ℕ) :
      ∀ᶠ e in U, ∀ j, divRankGE Δ k
        {a | a ∈ paths Δ E ∧ (Δ i).Realize (Sum.elim a (s e j))} l := by
    let G := E.attach.image (fun c => (⟨c.val,he c.property⟩ : X))
    have ge : ∀ᶠ e in U, (G,l) ≤ e :=
      (eventually_ge_atTop _).filter_mono (Ultrafilter.of_le _)
    filter_upwards [ht,ge] with e te le j
    apply mono (te.2 j) _ _ le.2
    rintro a ⟨pa,qa⟩
    refine ⟨fun c hc => pa c ?_,qa⟩
    exact Finset.mem_image.mpr ⟨⟨c,he hc⟩,le.1 (Finset.mem_image.mpr
      ⟨⟨c,hc⟩,Finset.mem_attach _ _,rfl⟩),rfl⟩

  obtain ⟨y,b,hy,_⟩ := siblings hs hk ha sub U i s
    (fun j hj => hb.mono fun _ p => p j hj) hr
  exact ⟨i,y,b,hy⟩

/-- Sample these successors by Ramsey and take a second limit. All tests over
the old parameters become indiscernible, so the first block divides. -/
lemma step (hs : IsSaturated L N κ) (hk : ℵ₀ < κ) (ha : #A < κ)
    (sub : params X ⊆ A) (rx : Rich Δ k X) (pos : 0 < k) :
    ∃ b : Block m N, Rich Δ k (insert b X) ∧
      ∀ B ⊆ A, DividesOver L κ B (Δ b.1) b.2 := by
  classical
  obtain ⟨i,s,b,rs⟩ := first hs hk ha sub rx
  let T := Σ l : ℕ, L.Formula (A ⊕ (Fin l × Fin (m i)))
  let test := fun q : T => fun j : Fin q.1 → ℕ =>
    q.2.Realize (Sum.elim Subtype.val (subtuple s j))
  obtain ⟨U,f,hf,ht⟩ := sampling ℕ (fun q : T => q.1) test
  let t := fun e => s ∘ f e
  obtain ⟨y,by',ry,ty⟩ := siblings (k := k) hs hk ha sub U i t (by
    intro j hj
    let E := Finset.univ.image j
    have he : E.card = k := by simp [E,Finset.card_image_of_injective _ hj]
    let a := E.orderEmbOfFin he
    filter_upwards [hf k a a.strictMono] with e h
    apply b (f e ∘ j)
    intro r l eq
    have mem (r) : j r ∈ range a := by
      simp [a,Finset.range_orderEmbOfFin,E]
    obtain ⟨p,hp⟩ := mem r
    obtain ⟨q,hq⟩ := mem l
    apply hj
    rw [← hp,← hq]
    apply congrArg a
    apply h.injective
    simpa only [Function.comp_apply,hp,hq] using eq)
    (by
      intro F hF h
      filter_upwards with e l
      have r := rs (f e l) (insert (⟨i,t e l⟩ : Block m N) F) (by
        simpa [t] using Set.insert_subset_insert (a := (⟨i,t e l⟩ : Block m N)) hF) h
      apply mono r _ _ le_rfl
      intro a h
      exact ⟨fun c hc => h c (Finset.mem_insert_of_mem hc), h _ (Finset.mem_insert_self ..)⟩)
  refine ⟨⟨i,y 0⟩,ry 0,?_⟩
  intro B hB
  refine ⟨ULift.{z} ℕ,inferInstance,inferInstance,by simpa using hk,
    y ∘ ULift.down,⟨0⟩,fun j => Nat.zero_le j.down,rfl,?_,k,pos,?_⟩
  · intro l a c ha hc
    apply typeEq
    intro φ
    let ψ := Formula.relabel
      (Sum.map (Set.inclusion hB) id) (BoundedFormula.constantsVarsEquiv φ)
    have bridge (j : Fin l → ULift.{z} ℕ) :
        φ.Realize (subtuple (y ∘ ULift.down) j) ↔
        ψ.Realize (Sum.elim Subtype.val (subtuple y (ULift.down ∘ j))) := by
      unfold ψ
      rw [Formula.realize_relabel]
      apply BoundedFormula.realize_constantsVarsEquiv.symm.trans
      exact iff_of_eq (congrArg (Formula.Realize (BoundedFormula.constantsVarsEquiv φ))
        (funext fun x => by cases x <;> rfl))
    rw [bridge,bridge,ty,ty]
    exact eventually_congr (ht ⟨l,ψ⟩ (ULift.down ∘ a) (ULift.down ∘ c)
      (fun _ _ h => ha h) (fun _ _ h => hc h))
  · intro j hj
    exact by' (ULift.down ∘ j) (ULift.down_injective.comp hj)



lemma realizeRich (hs : IsSaturated L N κ) (hk : ℵ₀ < κ)
    (ha : #(params X) < κ) (rx : Rich Δ k X) :
    ∃ a, ∀ b ∈ X, holds Δ b a := by
  classical
  have aux (e : Finset X) : ∃ a, ∀ b ∈ e, holds Δ b.val a := by
    have r := rx (e.image Subtype.val) (by
      intro b hb
      obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hb
      exact c.property) 0
    rw [divRankGE] at r
    obtain ⟨a,h⟩ := r
    exact ⟨a,fun b hb => h _ (Finset.mem_image_of_mem _ hb)⟩
  choose x hx using aux
  let U := Ultrafilter.of (atTop : Filter (Finset X))
  obtain ⟨S,y,g,_,fix,hy⟩ := realizeLim hs hk ha U (limT U x)
  refine ⟨y,fun b hb => ?_⟩
  apply (testLim g (Δ b.1) x y (fun _ => b.2) b.2 hy (fun j => fix _ ⟨b,hb,j,rfl⟩)).mpr
  apply Eventually.filter_mono (Ultrafilter.of_le _)
  filter_upwards [eventually_ge_atTop ({⟨b,hb⟩} : Finset X)] with e he
  exact hx e ⟨b,hb⟩ (he (Finset.mem_singleton_self _))

lemma smallParams {I : Type z} (p : I → Block m N) (hk : ℵ₀ < κ) (hi : #I < κ) :
    #(params (range p)) < κ := by
  classical
  let f := fun q : I × ULift.{z} ℕ =>
    if h : q.2.down < m (p q.1).1 then (p q.1).2 ⟨q.2.down,h⟩ else Classical.arbitrary N
  have sub : params (range p) ⊆ range f := by
    rintro a ⟨_,⟨j,rfl⟩,i,rfl⟩
    exact ⟨(j,⟨i.val⟩),by simp [f,i.isLt]⟩
  apply (mk_le_mk_of_subset sub).trans_lt
  apply mk_range_le.trans_lt
  rw [mk_prod]
  simp only [lift_id, mk_uLift, mk_nat, lift_aleph0]
  apply lt_of_le_of_lt _ (max_lt hi hk)
  exact (mul_le_mul' (le_max_left _ _) (le_max_right _ _)).trans
    (mul_eq_self (le_max_right _ _)).le



lemma limit {I : Type z} [LinearOrder I] (r : Rich Δ k (∅ : Set (Block m N)))
    (p : I → Block m N) (D : Set I)
    (h : ∀ j ∈ D, Rich Δ k (insert (p j) (p '' Iio j))) : Rich Δ k (p '' D) := by
  rcases D.eq_empty_or_nonempty with e|e
  · simpa [e] using r
  intro F hf l
  have : Nonempty D := e.to_subtype
  have ex (b : F) : ∃ j : D, p j = b.val := by
    obtain ⟨j,hj,eq⟩ := hf b.property
    exact ⟨⟨j,hj⟩,eq⟩
  choose j hj using ex
  obtain ⟨a,ha⟩ := (directed_id : Directed (· ≤ ·) (id : D → D)).finite_le j
  apply h a a.property F _ l
  intro b hb
  rw [← show p (j ⟨b,hb⟩) = b from hj ⟨b,hb⟩]
  rcases (show (j ⟨b,hb⟩).val ≤ a.val from ha ⟨b,hb⟩).eq_or_lt with eq|lt
  · rw [eq]
    exact mem_insert _ _
  · exact mem_insert_of_mem _ ⟨_,lt,rfl⟩

/-- At limit stages each finite fragment is covered by a single earlier stage.
Realize the resulting path in the ambient model. -/
lemma branch {I : Type z} [LinearOrder I] [WellFoundedLT I]
    (hi : #I < κ) (hs : IsSaturated L N κ) (hk : ℵ₀ < κ)
    (pos : 0 < k) (r : Rich Δ k (∅ : Set (Block m N))) :
    ∃ (p : I → Block m N) (a : Fin n → N), (∀ i, holds Δ (p i) a) ∧
      ∀ i, ∀ B ⊆ params (p '' Iio i), DividesOver L κ B (Δ (p i).1) (p i).2 := by
  classical
  obtain ⟨b,_,_⟩ := step hs hk (A := ∅) (by simpa using (aleph0_pos.trans hk))
    (by rintro x ⟨_,h,_⟩; cases h) r pos
  have next (j : I) (q : ∀ l : I, l < j → Block m N) :
      ∃ c : Block m N, let X := range (fun l : Iio j => q l l.property)
                       Rich Δ k X → Rich Δ k (insert c X) ∧
                         ∀ B ⊆ params X, DividesOver L κ B (Δ c.1) c.2 := by
    let X := range (fun l : Iio j => q l l.property)
    by_cases h : Rich Δ k X
    · obtain ⟨c,u⟩ := step hs hk (smallParams _ hk ((mk_set_le (Iio j)).trans_lt hi))
        Set.Subset.rfl h pos
      exact ⟨c,fun _ => u⟩
    · exact ⟨b,fun a => (h a).elim⟩
  choose G hG using next
  let p := wellFounded_lt.fix (C := fun _ : I => Block m N) G
  have eq (j : I) : p j = G j (fun l _ => p l) := wellFounded_lt.fix_eq G j
  have aux (j : I) : Rich Δ k (insert (p j) (p '' Iio j)) ∧
      ∀ B ⊆ params (p '' Iio j), DividesOver L κ B (Δ (p j).1) (p j).2 := by
    induction j using WellFoundedLT.induction with
    | ind j ih =>
      have h := hG j (fun l _ => p l)
      dsimp only at h
      rw [eq,image_eq_range]
      apply h
      rw [← image_eq_range]
      exact limit r p _ (fun l hl => (ih l hl).1)
  have rich : Rich Δ k (range p) := by
    rw [← image_univ]
    exact limit r p _ (fun l _ => (aux l).1)
  obtain ⟨a,ha⟩ := realizeRich hs hk (smallParams p hk hi) rich
  exact ⟨p,a,fun i => ha _ (mem_range_self i),fun i => (aux i).2⟩

lemma contradictionSimple {T : L.Theory} (simple : SimpleTheory T)
    {N : Type (max u v)} [L.Structure N] [Nonempty N]
    {κ : Cardinal.{max u v}} (amb : IsAmbient T N κ)
    (big : Order.succ (tau L) < κ) (pos : 0 < k)
    (r : Rich Δ k (∅ : Set (Block m N))) : False := by
  let I := (Order.succ (tau L)).ord.ToType
  have hi : #I < κ := by simpa [I]
  have hc : Order.succ (tau L) ≤ Order.cof I := by
    unfold I
    rw [Ordinal.cof_toType,(isRegular_succ (show ℵ₀ ≤ tau L from le_max_right _ _)).cof_ord]
  obtain ⟨p,a,ha,hp⟩ := branch hi amb.2.2.2.1 amb.2.2.1 pos r
  let B := params (range p)
  obtain ⟨A,sub,sm,nd⟩ := simple N κ amb B (smallParams p amb.2.2.1 hi) n
    ((namedTheory L B).typeOf a)
  have ex (x : A) : ∃ i, x.val ∈ range (p i).2 := by
    obtain ⟨_,⟨i,rfl⟩,h⟩ := sub x.property
    exact ⟨i,h⟩
  choose f hf using ex
  obtain ⟨j,hj⟩ := Saturation.strictBound hc
    (Cardinal.lift_lt.mpr (sm.trans_lt (Order.lt_succ _))) f
  have hA : A ⊆ params (p '' Iio j) := fun x hx =>
    ⟨_,⟨f ⟨x,hx⟩,hj ⟨x,hx⟩,rfl⟩,hf ⟨x,hx⟩⟩
  let b : Fin (m (p j).1) → B := fun l =>
    ⟨(p j).2 l,_,mem_range_self j,l,rfl⟩
  apply nd
  refine ⟨_,Δ (p j).1,b,?_,hp j A hA⟩
  change Formula.equivSentence (instF (Δ (p j).1) b) ∈ _
  rw [Theory.CompleteType.mem_typeOf,Equiv.symm_apply_apply,realizeInst]
  exact ha j



lemma emptyGood {T : L.Theory} [M ⊨ T] [N ⊨ T] (c : T.IsComplete) :
    Good L (∅ : Set (M × N)) := by
  intro l a b h φ
  have : IsEmpty (Fin l) := ⟨fun i => h i⟩
  have eq : M ⊨ φ.exClosure ↔ N ⊨ φ.exClosure :=
    (c.realize_sentence_iff _ M).trans (c.realize_sentence_iff _ N).symm
  rw [closureRealize,closureRealize] at eq
  constructor
  · intro ha
    obtain ⟨x,hx⟩ := eq.mp ⟨a,ha⟩
    exact Subsingleton.elim x b ▸ hx
  · intro hb
    obtain ⟨x,hx⟩ := eq.mpr ⟨b,hb⟩
    exact Subsingleton.elim x a ▸ hx

end DR

open DR in
/-- Uniform finite bound for the dividing trees of a fixed finite list of schemata. -/
theorem divRankBound {L : Language.{u,v}} {T : L.Theory} (c : CompleteWithInfiniteModel T)
    (simple : SimpleTheory T) {n d : ℕ} {m : Fin d → ℕ}
    (Δ : ∀ i, L.Formula (Fin n ⊕ Fin (m i))) (k : ℕ) (pos : 0 < k) :
    ∃ h : ℕ, ∀ (M : Type w) [L.Structure M] [Nonempty M] [M ⊨ T],
      ¬ divRankGE Δ k (Set.univ : Set (Fin n → M)) h := by
  classical
  let κ := Order.succ (Order.succ (tau L))
  have big : Order.succ (tau L) < κ := Order.lt_succ _
  have hk : ℵ₀ < κ := (show ℵ₀ ≤ tau L from le_max_right _ _).trans_lt
    ((Order.lt_succ _).trans big)
  obtain ⟨M₀,_⟩ := c.2
  obtain ⟨N,s,ne,⟨e⟩,hs,hom⟩ := ambientExtension L M₀ κ hk.le
  have : N ⊨ T := (e.theory_model_iff T).mp inferInstance
  have amb : IsAmbient T N κ :=
    ⟨c,inferInstance,hk,hs,fun A h f hf => hom A f hf (Cardinal.lift_lt.mpr h)⟩
  by_contra fail
  apply contradictionSimple simple amb big pos (Δ := Δ)
  intro F hf h
  have ex : ∃ (M : Type w) (_ : L.Structure M) (_ : Nonempty M) (_ : M ⊨ T),
      divRankGE Δ k (Set.univ : Set (Fin n → M)) h := by
    by_contra no
    exact fail ⟨h,fun M s ne mb r => no ⟨M,s,ne,mb,r⟩⟩
  obtain ⟨M,sM,neM,mb,r⟩ := ex
  apply move hs hk (emptyGood (M := M) (N := N) c.1) (countSmall hk) r
  intro S g sub a b hab ha x hx
  exact (hf hx).elim

end JointFoundations.FND03

