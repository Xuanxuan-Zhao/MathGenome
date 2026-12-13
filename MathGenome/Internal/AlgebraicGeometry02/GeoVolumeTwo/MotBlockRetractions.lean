import Mathlib.Data.Set.Finite.Lemmas
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotBlockRetractions
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Rank

open CategoryTheory Opposite SSet
open scoped Simplicial
noncomputable section
universe u
namespace GeoVolumeTwo.Mot.Based.Blocks
namespace Words
set_option backward.isDefEq.respectTransparency false
variable {n d : ℕ}
abbrev L (n : ℕ) := Listing (⟨n⟩ : PointedArity.{u+2})
abbrev O (n : ℕ) : L.{u} n := nil _
abbrev V (i : Fin n) : L.{u} n := single (inert.{u+2} n i)
abbrev X (n : ℕ) : SSet.{u+1} := smallObjects n
abbrev Chain (n d : ℕ) := ComposableArrows (L.{u} n) d
def good (x : L.{u} n) := x = O n ∨ ∃ i, x = V i

lemma vertices (x : X.{u} n _⦋d⦌) (j : Fin (d+1)) :
    good ((show Chain n d from x.val).obj j) := by
  obtain ⟨i,a,h⟩ := x.property (SimplexCategory.const ⦋0⦌ ⦋d⦌ j).op
  cases i with
  | none => exact .inl (congrArg nerveEquiv h.symm)
  | some i =>
    obtain ⟨a,rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective a
    fin_cases a
    · exact .inl (congrArg nerveEquiv h.symm)
    · exact .inr ⟨i,congrArg nerveEquiv h.symm⟩

lemma masked (i : Fin n) (s : Set (Fin 1)) :
    mask ((V.{u} i).route i) s = ∅ := by
  ext j
  change Fin 1 at j
  have hj : j = 0 := Subsingleton.elim _ _
  subst j
  simp [V,single,inert,mask]

lemma dichotomy {a b : L.{u} n} (ha : good a) (hb : good b) (f : a ⟶ b) :
    f = zero _ _ ∨ ∃ e : a = b, f = eqToHom e := by
  rcases hb with rfl | ⟨i,rfl⟩
  · left; apply Operation.ext; funext s; ext j; exact Fin.elim0 j
  rcases ha with rfl | ⟨j,rfl⟩
  · left; apply Operation.ext; funext s
    have h := f.equivariant i s
    rw [masked,show (O n).route i = none from rfl,mask_none] at h
    exact h
  by_cases e : j = i
  · subst j
    have empty := f.equivariant i Set.univ
    rw [masked,masked] at empty
    have dich (s : Set (Fin 1)) : s = ∅ ∨ s = Set.univ := by
      by_cases h : (0 : Fin 1) ∈ s
      · right; ext j; rw [Subsingleton.elim j 0]; simp [h]
      · left; ext j; rw [Subsingleton.elim j 0]; simp [h]
    rcases dich (f.run Set.univ) with h|h
    · left; apply Operation.ext; funext s; rcases dich s with rfl|rfl
      · exact empty
      · exact h
    · right; refine ⟨rfl,?_⟩; apply Operation.ext; funext s; rcases dich s with rfl|rfl
      · exact empty
      · exact h
  · left; apply Operation.ext; funext s
    have h := f.equivariant i s
    rw [masked,show (V j).route i = none by simp [V,single,inert,Ne.symm e],mask_none] at h
    exact h

abbrev chain (x : X.{u} n _⦋d⦌) : Chain n d := x.val

lemma distinct (x : X.{u} n _⦋d⦌) (hx : x ∈ (X n).nonDegenerate _)
    (a b : Fin (d+1)) (hab : b.val = a.val + 1)
    (e : (chain x).obj a = (chain x).obj b) :
    (chain x).map (homOfLE (show a ≤ b by omega)) ≠ eqToHom e := by
  intro he
  let g : ⦋d⦌ ⟶ ⦋d⦌ := SimplexCategory.Hom.mk
    ⟨fun i => if i = a then b else i,by intro i j h; dsimp; split_ifs <;> omega⟩
  have ge (i : Fin (d+1)) : i ≤ g.toOrderHom i := by
    change i ≤ if i = a then b else i
    split <;> omega
  have h (i : Fin (d+1)) : ∃ p : (chain x).obj i = (chain x).obj (g.toOrderHom i),
      (chain x).map (homOfLE (ge i)) = eqToHom p := by
    suffices ∀ t : Fin (d+1), g.toOrderHom i = t → ∀ h : i ≤ t, ∃ p : (chain x).obj i = (chain x).obj t, (chain x).map (homOfLE h) = eqToHom p from this _ rfl _
    intro t ht hh
    change (if i = a then b else i) = t at ht
    split at ht
    · subst i t; exact ⟨e,he⟩
    · subst t; exact ⟨rfl,(chain x).map_id _⟩
  choose p hp using h
  have eq : (chain x) = (show Chain n d from (K n).map g.op x.val) := by
    refine CategoryTheory.Functor.ext p ?_
    intro i j f
    apply (cancel_mono (eqToHom (p j))).mp
    rw [Category.assoc,Category.assoc,eqToHom_trans,eqToHom_refl,Category.comp_id,← hp j,← hp i]
    change _ = _ ≫ (chain x).map _
    rw [← CategoryTheory.Functor.map_comp,← CategoryTheory.Functor.map_comp]
    congr 1
  have mono := (K n).mono_of_nonDegenerate
    ⟨x.val,((smallObjects n).mem_nonDegenerate_iff x).mp hx⟩ g x.val eq.symm
  have inj := SimplexCategory.mono_iff_injective.mp mono
  have : a = b := inj (show (if a = a then b else a) = (if b = a then b else b) by simp)
  omega

abbrev Seq (n d : ℕ) := Fin (d+1) → L.{u} n
def sep (w : Seq.{u} n d) : Prop :=
  ∀ a b, b.val = a.val + 1 → w a = O n → w b ≠ O n

def flat (w : Seq.{u} n d) : Chain n d where
  obj := w
  map {i j} _ := if h : i = j then eqToHom (congrArg w h) else zero _ _
  map_id i := by simp
  map_comp {i j k} f g := by
    have := leOfHom f
    have := leOfHom g
    by_cases e : i = j
    · subst j; simp
    by_cases t : j = k
    · subst k; simp
    rw [dite_eq_right e,dite_eq_right t,dite_eq_right (show i ≠ k by omega)]
    rfl

lemma flatMap (w : Seq.{u} n d) {i j : Fin (d+1)} (h : i < j) :
    (flat w).map (homOfLE h.le) = zero _ _ := dite_eq_right h.ne

lemma flatEq (x : X.{u} n _⦋d⦌) (hx : x ∈ (X n).nonDegenerate _) :
    chain x = flat (chain x).obj := by
  refine ComposableArrows.ext (fun _ => rfl) ?_
  intro i hi
  rw [eqToHom_refl,eqToHom_refl,Category.id_comp,Category.comp_id]
  let a : Fin (d+1) := ⟨i,by omega⟩
  let b : Fin (d+1) := ⟨i+1,by omega⟩
  have lt : a < b := by exact Nat.lt_succ_self _
  rw [show (flat (chain x).obj).map' i (i+1) = zero _ _ from flatMap _ lt]
  exact (dichotomy (vertices x a) (vertices x b) _).resolve_right
    (fun ⟨e,h⟩ => distinct x hx a b rfl e h)

lemma separated (x : X.{u} n _⦋d⦌) (hx : x ∈ (X n).nonDegenerate _) :
    sep (chain x).obj := by
  intro a b h ha hb
  apply distinct x hx a b h (ha.trans hb.symm)
  suffices ∀ (A B : L.{u} n), B = O n → Subsingleton (A ⟶ B) by
    exact (this _ _ hb).elim _ _
  rintro A _ rfl
  exact ⟨fun f g => Operation.ext (by funext s; ext j; exact Fin.elim0 j)⟩

def simplex (w : Seq.{u} n d) (hw : ∀ j, good (w j)) : X.{u} n _⦋d⦌ :=
  ⟨flat w,by
    intro f
    rcases hw (f.unop.toOrderHom 0) with h|⟨i,h⟩
    · refine ⟨none,stdSimplex.obj₀Equiv.symm 0,nerveEquiv.injective ?_⟩
      exact h.symm
    · refine ⟨some i,stdSimplex.obj₀Equiv.symm 1,nerveEquiv.injective ?_⟩
      exact h.symm⟩

lemma zeroId {a : L.{u} n} (h : zero a a = 𝟙 a) : a = O n := by
  obtain ⟨k,r⟩ := a
  cases k with
  | zero =>
    apply congrArg (Listing.mk 0)
    funext i
    cases r i with
    | none => rfl
    | some j => exact Fin.elim0 j
  | succ k =>
    have e := congrArg (fun f => (Operation.run f) Set.univ) h
    exact absurd (show (0 : Fin (k+1)) ∈ (∅ : Set (Fin (k+1))) by
      rw [show (∅ : Set (Fin (k+1))) = Set.univ from e]; trivial) (by simp)

lemma flatND (w : Seq.{u} n d) (hw : ∀ j, good (w j)) (hs : sep w) :
    simplex w hw ∈ (X n).nonDegenerate _ := by
  apply ((smallObjects n).mem_nonDegenerate_iff _).mpr
  rw [mem_nonDegenerate_iff_notMem_degenerate]
  rintro ⟨m,hm,f,y,hy⟩
  have h : ¬ StrictMono f.toOrderHom := by
    intro hf
    have := Fintype.card_le_of_injective _ hf.injective
    simp at this
    omega
  rw [Fin.strictMono_iff_lt_succ] at h
  push Not at h
  obtain ⟨i,hi⟩ := h
  have eq := le_antisymm (f.toOrderHom.monotone i.castSucc_le_succ) hi
  have aux (z : Chain.{u} n d) (hz : z = (K n).map f.op y) :
      ∃ e : z.obj i.castSucc = z.obj i.succ,
        z.map (homOfLE i.castSucc_le_succ) = eqToHom e := by
    subst z
    let Y : Chain n m := y
    refine ⟨congrArg Y.obj eq,?_⟩
    change Y.map _ = _
    exact (congrArg Y.map (Subsingleton.elim _ (eqToHom eq))).trans (eqToHom_map Y eq)
  obtain ⟨e,he⟩ := aux (flat w) hy.symm
  rw [flatMap w i.castSucc_lt_succ] at he
  have z : ∀ {a b : L.{u} n} (e : a = b), zero a b = eqToHom e → a = O n := by
    rintro a _ rfl; exact zeroId
  exact hs _ _ rfl (z e he) (e.symm.trans (z e he))

def edge {a b : Fin (d+1)} (h : a ≤ b) : ⦋1⦌ ⟶ ⦋d⦌ :=
  SimplexCategory.Hom.mk ⟨fun i => if i = 0 then a else b,by
    intro i j hij; dsimp; split_ifs <;> omega⟩

lemma restrictFlat (w : Seq.{u} n d) {m : ℕ} (f : ⦋m⦌ ⟶ ⦋d⦌)
    (hf : StrictMono f.toOrderHom) :
    (K n).map f.op (flat w) = flat (d := m) (w ∘ f.toOrderHom) := by
  refine ComposableArrows.ext (fun _ => rfl) ?_
  intro i hi
  rw [eqToHom_refl,eqToHom_refl,Category.id_comp,Category.comp_id]
  change i < m at hi
  let a : Fin (m+1) := ⟨i,by omega⟩
  let b : Fin (m+1) := ⟨i+1,by omega⟩
  have lt : a < b := Nat.lt_succ_self _
  exact (flatMap w (hf lt)).trans (flatMap (w ∘ f.toOrderHom) lt).symm

lemma edgeFlat (w : Seq.{u} n d) {a b : Fin (d+1)} (h : a < b) :
    (K n).map (edge h.le).op (flat w) =
      ComposableArrows.mk₁ (zero (w a) (w b)) := by
  refine ComposableArrows.ext₁ rfl rfl ?_
  rw [eqToHom_refl,eqToHom_refl,Category.id_comp,Category.comp_id]
  exact flatMap w h

lemma outside (w : Seq.{u} n d) {a b : Fin (d+1)} (h : a < b)
    (ha : w a ≠ O n) (hb : w b ≠ O n) : flat w ∉ (weak n).obj (op ⦋d⦌) := by
  intro hw
  have hs : (K n).map (edge h.le).op (flat w) ∈ (star n).obj _ := by
    by_contra k
    exact hb (congrArg nerveEquiv (hw _ k))
  rw [edgeFlat w h] at hs
  obtain ⟨i,t,ht⟩ := hs
  cases i with
  | none => exact ha (congrArg (fun z : Chain n 1 => z.obj 0) ht.symm)
  | some i =>
    obtain ⟨f,rfl⟩ := stdSimplex.objEquiv.symm.surjective t
    have h0 : f.toOrderHom 0 ≠ 0 := by
      intro e
      apply ha
      have l := congrArg (fun z : Chain n 1 => z.obj 0) ht.symm
      change w a = (ComposableArrows.mk₁ (zero (O n) (V i))).obj (f.toOrderHom 0) at l
      rw [l,e]; rfl
    have e : f = SimplexCategory.const _ _ 1 := by
      ext j
      have := f.toOrderHom.monotone (Fin.zero_le j)
      change (f.toOrderHom j).val = 1
      have h1 : f.toOrderHom 0 = (1 : Fin 2) := by revert h0; generalize f.toOrderHom 0 = q; change Fin 2 at q; fin_cases q <;> decide
      exact congrArg Fin.val (le_antisymm (Fin.le_last (n := 1) _) (by rw [h1] at this; exact this))
    subst f
    have E : ComposableArrows.mk₁ (𝟙 (V i)) = ComposableArrows.mk₁ (zero (w a) (w b)) := by
      refine Eq.trans ?_ ht
      exact ComposableArrows.ext₁ rfl rfl (by apply Operation.ext; rfl)
    have aux {A B D : L.{u} n}
        (e : ComposableArrows.mk₁ (𝟙 D) = ComposableArrows.mk₁ (zero A B)) : A = O n := by
      have l : D = A := congrArg (fun z : Chain n 1 => z.obj 0) e
      have r : D = B := congrArg (fun z : Chain n 1 => z.obj 1) e
      subst A B
      apply zeroId
      have hh {x y : Chain.{u} n 1} (h : x = y) : HEq x.hom y.hom := by subst y; rfl
      exact eq_of_heq (hh e.symm)
    exact ha (aux E)

lemma two (w : Seq.{u} n d) (hw : ∀ j, good (w j)) (hs : sep w)
    (h : flat w ∉ (weak n).obj (op ⦋d⦌)) :
    ∃ a b, a < b ∧ w a ≠ O n ∧ w b ≠ O n := by
  by_contra! hh
  apply h
  intro m f hn
  let b : Fin (d+1) := f.unop.toOrderHom (Fin.last _)
  by_cases hb : w b = O n
  · exact nerveEquiv.injective hb
  obtain ⟨i,hi⟩ := (hw b).resolve_left hb
  have prev (a : Fin (d+1)) (ha : a < b) : w a = O n := by
    by_contra k
    exact hb (hh a b ha k)
  have low : b.val ≤ 1 := by
    by_contra! k
    exact hs 0 ⟨1,by omega⟩ rfl (prev 0 (by exact Nat.lt_of_succ_lt k)) (prev _ (by omega))
  apply False.elim
  apply hn
  have le (j) : f.unop.toOrderHom j ≤ b := f.unop.toOrderHom.monotone (Fin.le_last j)
  by_cases e : b = 0
  · have eq : f.unop = m.unop.const ⦋0⦌ 0 ≫ SimplexCategory.const ⦋0⦌ ⦋d⦌ b := by
      ext j
      exact congrArg Fin.val (le_antisymm (le j) (e.symm ▸ Fin.zero_le _))
    rw [← Quiver.Hom.op_unop f,eq,op_comp,CategoryTheory.Functor.map_comp_apply]
    apply (star n).map
    exact ⟨some i,stdSimplex.obj₀Equiv.symm 1,nerveEquiv.injective hi.symm⟩
  · have lt : 0 < b := Fin.pos_iff_ne_zero.mpr e
    let g : m.unop ⟶ ⦋1⦌ := SimplexCategory.Hom.mk
      ⟨fun j => if f.unop.toOrderHom j = 0 then 0 else 1,by
        intro j k hjk
        have t := f.unop.toOrderHom.monotone hjk
        dsimp; split_ifs <;> simp_all only [Fin.le_refl,Fin.zero_le]; omega⟩
    have eq : f.unop = g ≫ edge lt.le := by
      ext j
      change (f.unop.toOrderHom j).val =
        (if (if f.unop.toOrderHom j = 0 then (0 : Fin 2) else 1) = 0 then (0 : Fin (d+1)) else b).val
      have := le j
      split_ifs <;> omega
    rw [← Quiver.Hom.op_unop f,eq,op_comp,CategoryTheory.Functor.map_comp_apply,edgeFlat _ lt,
      prev _ lt,hi]
    apply (star n).map
    exact ⟨some i,stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),rfl⟩


/-- The first two non-root entries occur at a and a+g+1. -/
structure Prefix (w : Seq.{u} n d) (a g : ℕ) : Prop where
  start : a ≤ 1
  bound : a+g+1 ≤ d
  test : ∀ i, i.val ≤ a+g+1 → (w i ≠ O n ↔ i.val = a ∨ i.val = a+g+1)

lemma Prefix.pair {w : Seq.{u} n d} {a g} (p : Prefix w a g) :
    ∃ i j, i < j ∧ w i ≠ O n ∧ w j ≠ O n := by
  have := p.bound
  exact ⟨⟨a,by omega⟩,⟨a+g+1,by omega⟩,by simp,
    (p.test _ (by simp; omega)).2 (.inl rfl),(p.test _ le_rfl).2 (.inr rfl)⟩

lemma Prefix.unique {w : Seq.{u} n d} {a b g k}
    (p : Prefix w a g) (q : Prefix w b k) : a = b ∧ g = k := by
  have := p.bound
  have := q.bound
  have h := p.test 0 (by simp)
  have l := q.test 0 (by simp)
  simp only [Fin.val_zero] at h l
  have pa := p.start
  have qb := q.start
  have e : a = b := by by_cases t : w 0 ≠ O n <;> simp [t] at h l <;> omega
  subst b
  let i : Fin (d+1) := ⟨a+min g k+1,by omega⟩
  have j := p.test i (by dsimp [i]; omega)
  have r := q.test i (by dsimp [i]; omega)
  have := j.symm.trans r
  dsimp [i] at this
  exact ⟨rfl,by omega⟩

lemma prefixExists {w : Seq.{u} n d} (hs : sep w)
    (h : ∃ i j, i < j ∧ w i ≠ O n ∧ w j ≠ O n) :
    ∃ a, Prefix w a 0 ∨ Prefix w a 1 := by
  classical
  obtain ⟨i,j,ij,hi,hj⟩ := h
  let s := {k : Fin (d+1) | w k ≠ O n}
  obtain ⟨a,ha,ma⟩ := Set.exists_min_image s Fin.val (Set.toFinite _) ⟨i,hi⟩
  have ai := ma i hi
  let t := {k : Fin (d+1) | a < k ∧ w k ≠ O n}
  obtain ⟨b,hb,mb⟩ := Set.exists_min_image t Fin.val (Set.toFinite _) ⟨j,by exact ⟨by omega,hj⟩⟩
  change w a ≠ O n at ha
  change a < b ∧ w b ≠ O n at hb
  have before (k : Fin (d+1)) (hk : k < a) : w k = O n := by
    by_contra h; exact (not_le.mpr hk) (ma k h)
  have between (k : Fin (d+1)) (l : a < k) (r : k < b) : w k = O n := by
    by_contra h; exact (not_le.mpr r) (mb k ⟨l,h⟩)
  have pa : a.val ≤ 1 := by
    by_contra! H
    exact hs 0 ⟨1,by omega⟩ rfl (before 0 (by exact Nat.lt_of_succ_lt H)) (before _ (by omega))
  have pb : b.val ≤ a.val+2 := by
    by_contra! H
    exact hs ⟨a.val+1,by omega⟩ ⟨a.val+2,by omega⟩ rfl
      (between _ (by exact Nat.lt_succ_self _) (by change a.val+1 < b.val; omega))
      (between _ (by change a.val < a.val+2; omega) H)
  have aux (g : ℕ) (e : b.val = a.val+g+1) : Prefix w a.val g := by
    refine ⟨pa,by omega,fun k hk => ?_⟩
    rw [← e]
    constructor
    · intro l
      by_contra! H
      rcases lt_or_ge k a with h|h
      · exact l (before _ h)
      · exact l (between _ (by omega) (by omega))
    · rintro (l|l)
      · exact (Fin.ext l : k = a).symm ▸ ha
      · rw [Fin.ext l]; exact hb.2
  exact ⟨a.val,by by_cases h : b.val = a.val+1
                  · exact .inl (aux 0 h)
                  · exact .inr (aux 1 (by omega))⟩

lemma skip (p : Fin (d+2)) (i : Fin (d+1)) :
    (p.succAbove i).val = if i.val < p.val then i.val else i.val+1 := by
  split
  · rw [Fin.succAbove_of_castSucc_lt p i (by assumption)]; rfl
  · rw [Fin.succAbove_of_le_castSucc p i (by exact le_of_not_gt (by assumption))]; rfl

structure Cell (n : ℕ) where
  d : ℕ
  w : Seq.{u} n d
  hw : ∀ i, good (w i)
  hs : sep w
  a : ℕ
  hp : Prefix w a 0

namespace Cell
variable (c : Cell.{u} n)
def pivot : Fin (c.d+2) := ⟨c.a+1,by have := c.hp.bound; omega⟩
def big : Seq n (c.d+1) := Fin.insertNth (α := fun _ => L n) c.pivot (O n) c.w
lemma atPivot : c.big c.pivot = O n := Fin.insertNth_apply_same _ _ _
lemma away (i) : c.big (c.pivot.succAbove i) = c.w i := Fin.insertNth_apply_succAbove _ _ _ _
lemma valid (i) : good (c.big i) := by
  refine Fin.succAboveCases c.pivot ?_ (fun j => ?_) i
  · rw [atPivot]; exact .inl rfl
  · rw [away]; exact c.hw _

lemma bigPrefix : Prefix c.big c.a 1 := by
  refine ⟨c.hp.start,by have := c.hp.bound; omega,?_⟩
  intro i
  refine Fin.succAboveCases c.pivot ?_ (fun j => ?_) i
  · rw [atPivot]; simp [pivot]
  · rw [away,skip]
    have hp : c.pivot.val = c.a+1 := rfl
    intro h
    rw [c.hp.test j (by split at h <;> omega)]
    split <;> omega

lemma bigSep : sep c.big := by
  intro i j hij hi hj
  have hp : c.pivot.val = c.a+1 := rfl
  have early (k) (hk : k.val = c.a ∨ k.val = c.a+2) : c.big k ≠ O n :=
    (c.bigPrefix.test k (by omega)).2 (by omega)
  revert hij hi hj
  refine Fin.succAboveCases c.pivot ?_ (fun a => ?_) i
  · intro h _ l
    exact early j (by omega) l
  · refine Fin.succAboveCases c.pivot ?_ (fun b => ?_) j
    · intro h l _
      exact early _ (by omega) l
    · rw [away,away,skip,skip]
      split_ifs <;> intro h <;> exact c.hs a b (by omega)

def upper := simplex c.big c.valid
def lower := simplex c.w c.hw

lemma face : (X n).δ c.pivot c.upper = c.lower := by
  apply Subtype.ext
  refine (restrictFlat c.big (SimplexCategory.δ c.pivot) (Fin.strictMono_succAbove _)).trans ?_
  exact congrArg flat (funext c.away)
end Cell

lemma reconstruct {w : Seq.{u} n (d+1)} (hw : ∀ i, good (w i)) (hs : sep w)
    {a : ℕ} (p : Prefix w a 1) :
    ∃ c : Cell n, S.mk (simplex w hw) = S.mk c.upper := by
  have bound := p.bound
  let j : Fin (d+2) := ⟨a+1,by omega⟩
  have hj : j.val = a+1 := rfl
  let v : Seq n d := w ∘ j.succAbove
  have hv : Prefix v a 0 := by
    refine ⟨p.start,by omega,fun i hi => ?_⟩
    change w (j.succAbove i) ≠ O n ↔ _
    rw [p.test _ (by rw [skip]; split <;> omega),skip]
    split <;> omega
  have sv : sep v := by
    intro i k hik h
    by_cases e : i.val = a
    · exact absurd h ((hv.test _ (by omega)).2 (.inl e))
    exact hs _ _ (by rw [skip,skip]; split_ifs <;> omega) h
  let c : Cell n := ⟨d,v,fun i => hw _,sv,a,hv⟩
  have eq : w = c.big := by
    funext i
    refine Fin.succAboveCases c.pivot ?_ (fun k => ?_) i
    · rw [Cell.atPivot]
      by_contra h
      have : c.pivot.val = a+1 := rfl
      have := (p.test c.pivot (by omega)).mp h
      omega
    · exact (c.away k).symm
  refine ⟨c,congrArg (fun y : X n _⦋d+1⦌ => S.mk y) (Subtype.ext ?_)⟩
  exact congrArg flat eq

abbrev A (n : ℕ) := Subcomplex.range (toSmall.{u} n)
lemma memA (x : X.{u} n _⦋d⦌) : x ∈ (A n).obj _ ↔ x.val ∈ (weak n).obj _ := by
  constructor
  · rintro ⟨y,rfl⟩; exact y.property
  · intro h; exact ⟨⟨x.val,h⟩,rfl⟩

lemma cover (x : X.{u} n _⦋d⦌) (hx : x ∈ (X n).nonDegenerate _) (hn : x ∉ (A n).obj _) :
    ∃ c : Cell n, S.mk x = S.mk c.upper ∨ S.mk x = S.mk c.lower := by
  let w := (chain x).obj
  have hw := vertices x
  have hs := separated x hx
  have eq : x = simplex w hw := Subtype.ext (flatEq x hx)
  rw [eq] at hn ⊢
  obtain ⟨a,p|p⟩ := prefixExists hs (two w hw hs (fun h => hn ((memA _).mpr h)))
  · exact ⟨⟨d,w,hw,hs,a,p⟩,.inr rfl⟩
  · cases d with
    | zero => have := p.bound; omega
    | succ d =>
      obtain ⟨c,hc⟩ := reconstruct hw hs p
      exact ⟨c,.inl hc⟩

lemma samePrefix {m a b g k : ℕ} {x : X.{u} n _⦋d⦌} {y : X n _⦋m⦌}
    (p : Prefix (chain x).obj a g) (q : Prefix (chain y).obj b k)
    (h : S.mk x = S.mk y) : a = b ∧ g = k := by
  obtain ⟨rfl,e⟩ := S.mk.inj h
  obtain rfl := eq_of_heq e
  exact p.unique q

lemma lowerInj {s t : Cell.{u} n} (h : S.mk s.lower = S.mk t.lower) : s = t := by
  have e := (samePrefix (x := s.lower) (y := t.lower) s.hp t.hp h).1
  cases s
  cases t
  obtain ⟨rfl,h⟩ := S.mk.inj h
  have he := congrArg (fun x => (chain x).obj) (eq_of_heq h)
  simp only [Cell.lower,chain,simplex,flat] at he
  simp only at e
  subst_vars
  rfl

lemma upperInj {s t : Cell.{u} n} (h : S.mk s.upper = S.mk t.upper) : s = t := by
  have e := (samePrefix (x := s.upper) (y := t.upper) s.bigPrefix t.bigPrefix h).1
  apply lowerInj
  rw [← s.face,← t.face]
  cases s
  cases t
  obtain ⟨hd,h⟩ := S.mk.inj h
  simp only [Nat.succ.injEq] at hd
  simp only at e
  subst_vars
  rw [eq_of_heq h]
  rfl

lemma notMem {w : Seq.{u} n d} {a g} (hw : ∀ i, good (w i)) (p : Prefix w a g) :
    simplex w hw ∉ (A n).obj _ := by
  obtain ⟨i,j,h,l,r⟩ := p.pair
  exact fun k => outside w h l r ((memA _).mp k)

def core (n : ℕ) : (A.{u} n).PairingCore where
  ι := Cell n
  dim c := c.d
  simplex c := c.upper
  index c := c.pivot
  nonDegenerate₁ c := flatND _ _ c.bigSep
  nonDegenerate₂ c := by rw [c.face]; exact flatND _ _ c.hs
  notMem₁ c := notMem _ c.bigPrefix
  notMem₂ c := by rw [c.face]; exact notMem _ c.hp
  injective_type₁' h := upperInj h
  injective_type₂' {s t} h := by rw [s.face,t.face] at h; exact lowerInj h
  type₁_ne_type₂' s t := by
    rw [t.face]
    intro h
    exact Nat.one_ne_zero (samePrefix (x := s.upper) (y := t.lower) s.bigPrefix t.hp h).2
  surjective' x := by
    obtain ⟨c,h⟩ := cover x.simplex x.nonDegenerate x.notMem
    exact ⟨c,by rw [c.face]; exact h⟩

/-- A competing face of type II must introduce a leading root. -/
lemma forced {w : Seq.{u} n (d+1)} {v : Seq n d} {a b : ℕ}
    (p : Prefix v a 0) (q : Prefix w b 1) (le : a ≤ b)
    (j : Fin (d+2)) (eq : ∀ i, w (j.succAbove i) = v i) :
    j.val = b+1 := by
  have bd := p.bound
  have h (i : Fin (d+1)) (lo : a ≤ i.val) (hi : i.val ≤ a+1) :
      (j.succAbove i).val = b ∨ (j.succAbove i).val = b+1+1 := by
    apply (q.test _ (by rw [skip]; split <;> omega)).mp
    rw [eq]
    exact (p.test _ hi).mpr (by omega)
  have l := h ⟨a,by omega⟩ le_rfl (by simp)
  have r := h ⟨a+1,by omega⟩ (by simp) le_rfl
  rw [skip] at l r
  simp only at l r
  split_ifs at l r <;> omega

instance proper (n : ℕ) : (core.{u} n).IsProper where
  isUniquelyCodimOneFace c := by
    change Cell n at c
    apply (S.IsUniquelyCodimOneFace.iff ((X n).δ c.pivot c.upper) c.upper).mpr
    refine ⟨c.pivot,rfl,fun j hj => ?_⟩
    rw [c.face] at hj
    exact Fin.ext (forced c.hp c.bigPrefix le_rfl j (fun i =>
      congrArg (fun x => (chain x).obj i) hj))

instance inner (n : ℕ) : (core.{u} n).IsInner where
  ne_zero c := by
    change Cell n at c
    change c.pivot ≠ 0
    simp [Cell.pivot]
  ne_last c := by
    change Cell n at c
    change c.pivot ≠ Fin.last _
    have := c.hp.bound
    intro e
    have h : c.a+1 = c.d+1 := congrArg Fin.val e
    omega

def ranking (n : ℕ) : (core.{u} n).WeakRankFunction ℕ where
  rank c := 1 - c.a
  lt := by
    intro s t h hd
    change Cell n at s t
    obtain ⟨ne,lt⟩ := h
    cases s with
    | mk d v hv sv a p =>
      cases t with
      | mk e w hw sw b q =>
        obtain rfl : d = e := hd
        let s : Cell n := ⟨d,v,hv,sv,a,p⟩
        let t : Cell n := ⟨d,w,hw,sw,b,q⟩
        obtain ⟨f,hf,hδ⟩ := SSet.N.le_iff_exists_mono.mp lt.le
        change ⦋d⦌ ⟶ ⦋d+1⦌ at f
        obtain ⟨i,rfl⟩ := SimplexCategory.eq_δ_of_mono f
        change (X n).δ i t.upper = (X n).δ s.pivot s.upper at hδ
        rw [s.face] at hδ
        change 1 - a < 1 - b
        by_contra! k
        have le : a ≤ b := by have := p.start; omega
        have hi : i = t.pivot := Fin.ext (forced s.hp t.bigPrefix le i
          (fun j => congrArg (fun x => (chain x).obj j) hδ))
        rw [hi,t.face] at hδ
        exact ne (lowerInj (s := s) (t := t) (congrArg (fun x : X n _⦋d⦌ => S.mk x) hδ.symm))

end Words

theorem retractions (n : ℕ) : SSet.innerAnodyneExtensions (toSmall.{u} n) := by
  let := (Words.ranking.{u} n).isRegular
  exact SSet.strongInnerAnodyneExtensions_le_innerAnodyneExtensions _
    ⟨inferInstance,(Words.core n).pairing,inferInstance,inferInstance⟩

end GeoVolumeTwo.Mot.Based.Blocks
