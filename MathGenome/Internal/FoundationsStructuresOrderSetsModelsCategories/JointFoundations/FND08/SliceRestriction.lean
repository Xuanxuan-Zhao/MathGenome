import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.SliceRestriction
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.Cells
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.Slices

import Mathlib.CategoryTheory.LiftingProperties.Limits

/-! Slice restriction and one-sided lifting (FND08-D01-A01).
We work with the quotient join of the shared slice definitions. -/

open CategoryTheory CategoryTheory.Limits Opposite SSet
open scoped Simplicial
open Specs.JointFoundations.FND08
open Blocks Gluing Gluing.Piece
open stdSimplex (objEquiv)
noncomputable section
universe u
namespace SliceJoinProof
set_option backward.isDefEq.respectTransparency false
variable {p q r s t : SimplexCategory}

def Low (a : t ⟶ cat p q) (i : Fin (t.len+1)) := (a.toOrderHom i).val < p.len+1

lemma frontFactor (a : t ⟶ cat p q) (h : ∀ i, Low a i) :
    ∃ b : t ⟶ p, a = b ≫ left p q :=
  ⟨SimplexCategory.Hom.mk ⟨fun i => ⟨_, h i⟩, fun _ _ e => a.toOrderHom.monotone e⟩, by ext i : 3; rfl⟩

lemma backFactor (a : t ⟶ cat p q) (h : ∀ i, ¬ Low a i) :
    ∃ b : t ⟶ q, a = b ≫ right p q := by
  let b : t ⟶ q := SimplexCategory.Hom.mk
    ⟨fun i => ⟨(a.toOrderHom i).val - (p.len+1), by
      have e : (a.toOrderHom i).val < p.len+1+q.len+1 := (a.toOrderHom i).isLt
      omega⟩, fun _ _ e => Nat.sub_le_sub_right (a.toOrderHom.monotone e) _⟩
  refine ⟨b, ?_⟩
  ext i : 3
  exact Fin.ext (Nat.add_sub_of_le (le_of_not_gt (h i))).symm

lemma mixedFactor (a : cat r s ⟶ cat p q)
    (hl : ∀ i, Low (left r s ≫ a) i) (hr : ∀ i, ¬ Low (right r s ≫ a) i) :
    ∃ (f : r ⟶ p) (g : s ⟶ q), a = block f g := by
  obtain ⟨f,hf⟩ := frontFactor _ hl
  obtain ⟨g,hg⟩ := backFactor _ hr
  exact ⟨f,g,both (by rw [left_block, hf]) (by rw [right_block, hg])⟩

/- Cut an ordinal at the first vertex mapping into the second block. -/
lemma splitMap (P : ∀ t : SimplexCategory, (t ⟶ cat p q) → Prop)
    (l : ∀ t (a : t ⟶ p), P t (a ≫ left p q))
    (b : ∀ t (a : t ⟶ q), P t (a ≫ right p q))
    (m : ∀ r s (f : r ⟶ p) (g : s ⟶ q), P (cat r s) (block f g))
    (t : SimplexCategory) (a : t ⟶ cat p q) : P t a := by
  classical
  by_cases h : ∀ i, Low a i
  · obtain ⟨f,rfl⟩ := frontFactor a h
    exact l _ _
  by_cases k : ∀ i, ¬ Low a i
  · obtain ⟨f,rfl⟩ := backFactor a k
    exact b _ _
  push Not at h k
  have ex : ∃ n : ℕ, ∃ e : n < t.len+1, ¬ Low a ⟨n,e⟩ := by
    obtain ⟨i,hi⟩ := h
    exact ⟨_,i.isLt,hi⟩
  obtain ⟨d,hd⟩ := Nat.find_spec ex
  have hd' : ∀ i : Fin (t.len+1), Low a i ↔ i.val < Nat.find ex := by
    intro i
    constructor
    · intro e
      exact lt_of_not_ge fun ge => hd (lt_of_le_of_lt
        (show (a.toOrderHom ⟨_,d⟩).val ≤ (a.toOrderHom i).val from
          a.toOrderHom.monotone ge) e)
    · intro e
      exact by_contradiction fun ne => (Nat.find_min ex e) ⟨i.isLt,ne⟩
  obtain ⟨i,hi⟩ := k
  have pos := (hd' i).mp hi
  generalize Nat.find ex = c at hd' d pos
  obtain _|c := c
  · omega
  obtain ⟨n⟩ := t
  change c+1 < n+1 at d
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le (show c+1 ≤ n by omega)
  subst n
  obtain ⟨f,g,rfl⟩ := mixedFactor (r := ⦋c⦌) (s := ⦋v⦌) a
    (fun i => (hd' _).mpr i.isLt)
    (fun j hj => (Nat.not_lt_of_le (Nat.le_add_right (c+1) j.val)) ((hd' _).mp hj))
  exact m _ _ _ _

lemma low_block (a : t ⟶ cat r s) (f : r ⟶ p) (g : s ⟶ q) (i : Fin (t.len+1)) :
    Low (a ≫ block f g) i ↔ Low a i := by
  change ((if h : (a.toOrderHom i).val < r.len+1 then _ else _ ) : Fin ((cat p q).len+1)).val < _ ↔ _
  unfold Low
  split
  next h => exact iff_of_true (f.toOrderHom ⟨_,h⟩).isLt h
  next h => exact iff_of_false (Nat.not_lt_of_ge (Nat.le_add_right _ _)) h

lemma left_cancel {a b : t ⟶ p} (h : a ≫ left p q = b ≫ left p q) : a = b := by
  ext i : 3
  exact Fin.ext (congrArg (fun z : t ⟶ cat p q => (SimplexCategory.Hom.toOrderHom z i).val) h)

lemma right_cancel {a b : t ⟶ q} (h : a ≫ right p q = b ≫ right p q) : a = b := by
  ext i : 3
  exact Fin.ext (Nat.add_left_cancel (congrArg (fun z => (SimplexCategory.Hom.toOrderHom z i).val) h))

variable {A B C D X Y : SSet.{u}}
def F (x : A.obj (op t)) : (Join A B).obj (op t) := Quot.mk _ (front x)
def G (y : B.obj (op t)) : (Join A B).obj (op t) := Quot.mk _ (back y)
def M (x : A.obj (op r)) (y : B.obj (op s)) : (Join A B).obj (op (cat r s)) :=
  Quot.mk _ (pair x y (𝟙 _))

def flat (f : A ⟶ Std p) (g : B ⟶ Std q) := JoinMap f g ≫ (JoinSimplexIso p q).hom

/- For a map into a join of representables, the image determines the shape
of a representative. The relations of the quotient reduce it to this shape. -/
lemma recognizeL (f : A ⟶ Std p) (g : B ⟶ Std q) (z : (Join A B).obj (op t))
    (a : t ⟶ p) (h : objEquiv ((flat f g).app _ z) = a ≫ left p q) :
    ∃ x : A.obj (op t), z = F x ∧ objEquiv (f.app _ x) = a := by
  revert h
  refine Quot.inductionOn z ?_
  intro w h
  cases w with
  | front x => exact ⟨x,rfl,left_cancel (q := q) h⟩
  | back y =>
    have e : p.len+1+((objEquiv (g.app _ y)).toOrderHom 0).val = (a.toOrderHom 0).val :=
      congrArg (fun z => (SimplexCategory.Hom.toOrderHom z 0).val) h
    omega
  | @pair r s x y b =>
    change b ≫ block (objEquiv (f.app _ x)) (objEquiv (g.app _ y)) = _ at h
    obtain ⟨c,rfl⟩ := frontFactor b (fun i =>
      (low_block b (objEquiv (f.app _ x)) (objEquiv (g.app _ y)) i).mp (by
        rw [h]; exact (a.toOrderHom i).isLt))
    rw [Category.assoc,left_block] at h
    refine ⟨_, Quot.sound (Glue.frontFace x y c), ?_⟩
    rw [NatTrans.naturality_apply]
    exact left_cancel h

lemma recognizeR (f : A ⟶ Std p) (g : B ⟶ Std q) (z : (Join A B).obj (op t))
    (a : t ⟶ q) (h : objEquiv ((flat f g).app _ z) = a ≫ right p q) :
    ∃ y : B.obj (op t), z = G y ∧ objEquiv (g.app _ y) = a := by
  revert h
  refine Quot.inductionOn z ?_
  intro w h
  cases w with
  | back y => exact ⟨y,rfl,right_cancel (p := p) h⟩
  | front x =>
    have e : ((objEquiv (f.app _ x)).toOrderHom 0).val = p.len+1+(a.toOrderHom 0).val :=
      congrArg (fun z => (SimplexCategory.Hom.toOrderHom z 0).val) h
    omega
  | @pair r s x y b =>
    change b ≫ block (objEquiv (f.app _ x)) (objEquiv (g.app _ y)) = _ at h
    obtain ⟨c,rfl⟩ := backFactor b (fun i hi => by
      have e := (low_block b (objEquiv (f.app _ x)) (objEquiv (g.app _ y)) i).mpr hi
      rw [h] at e
      exact Nat.not_lt_of_ge (Nat.le_add_right (p.len+1) (a.toOrderHom i).val) e)
    rw [Category.assoc,right_block] at h
    refine ⟨_, Quot.sound (Glue.backFace x y c), ?_⟩
    rw [NatTrans.naturality_apply]
    exact right_cancel h

lemma recognizeM (f : A ⟶ Std p) (g : B ⟶ Std q) (z : (Join A B).obj (op (cat r s)))
    (a : r ⟶ p) (b : s ⟶ q) (h : objEquiv ((flat f g).app _ z) = block a b) :
    ∃ (x : A.obj (op r)) (y : B.obj (op s)), z = M x y ∧
      objEquiv (f.app _ x) = a ∧ objEquiv (g.app _ y) = b := by
  revert h
  refine Quot.inductionOn z ?_
  intro w h
  have hl := congrArg (fun z => left r s ≫ z) h
  have hr := congrArg (fun z => right r s ≫ z) h
  rw [left_block] at hl
  rw [right_block] at hr
  cases w with
  | front x =>
    have e : ((objEquiv (f.app _ x)).toOrderHom ((right r s).toOrderHom 0)).val =
        p.len+1+(b.toOrderHom 0).val :=
      congrArg (fun z => (SimplexCategory.Hom.toOrderHom z 0).val) hr
    omega
  | back y =>
    have e : p.len+1+((objEquiv (g.app _ y)).toOrderHom ((left r s).toOrderHom 0)).val =
        (a.toOrderHom 0).val :=
      congrArg (fun z => (SimplexCategory.Hom.toOrderHom z 0).val) hl
    omega
  | @pair v w x y c =>
    let d := objEquiv (f.app _ x)
    let e := objEquiv (g.app _ y)
    change c ≫ block d e = _ at h
    obtain ⟨i,j,rfl⟩ := mixedFactor c (fun k =>
      (low_block (left r s ≫ c) d e k).mp (by
        rw [Category.assoc,h,left_block]; exact (a.toOrderHom k).isLt))
      (fun k hk => by
        have u := (low_block (right r s ≫ c) d e k).mpr hk
        rw [Category.assoc,h,right_block] at u
        exact Nat.not_lt_of_ge (Nat.le_add_right (p.len+1) (b.toOrderHom k).val) u)
    rw [block_comp] at h
    have l := congrArg (fun z => left r s ≫ z) h
    have k := congrArg (fun z => right r s ≫ z) h
    simp only [left_block] at l
    simp only [right_block] at k
    refine ⟨A.map i.op x,B.map j.op y,?_,?_,?_⟩
    · have eq := Quot.sound (Glue.reindex (i := op (cat r s)) x y i j (𝟙 _))
      rw [Category.id_comp] at eq
      exact eq
    · rw [NatTrans.naturality_apply]; exact left_cancel l
    · rw [NatTrans.naturality_apply]; exact right_cancel k

section
variable {U : (Std.{u} p).Subcomplex} {V : (Std.{u} q).Subcomplex}
  {l : Join U (Std q) ⟶ X} {b : Join (Std p) V ⟶ X}

/- The values prescribed by either of the two maps on the union. -/
def Rel (l : Join U (Std q) ⟶ X) (b : Join (Std p) V ⟶ X)
    (a : t ⟶ cat p q) (x : X.obj (op t)) : Prop :=
  (∃ z, objEquiv ((flat U.ι (𝟙 (Std q))).app (op t) z) = a ∧ l.app _ z = x) ∨
  (∃ z, objEquiv ((flat (𝟙 (Std p)) V.ι).app (op t) z) = a ∧ b.app _ z = x)

lemma relL (h : JoinMap (𝟙 _) V.ι ≫ l = JoinMap U.ι (𝟙 _) ≫ b)
    (a : t ⟶ p) (x : X.obj (op t)) :
    Rel l b (a ≫ left p q) x ↔ b.app _ (F (objEquiv.symm a)) = x := by
  constructor
  · rintro (⟨z,e,rfl⟩|⟨z,e,rfl⟩)
    · obtain ⟨w,rfl,rfl⟩ := recognizeL _ _ _ _ e
      rw [Equiv.symm_apply_apply]
      exact (congrArg (fun k : Join U V ⟶ X => NatTrans.app k (op t) (F w)) h).symm
    · obtain ⟨w,rfl,rfl⟩ := recognizeL _ _ _ _ e
      rw [Equiv.symm_apply_apply]; rfl
  · intro e
    exact .inr ⟨_,rfl,e⟩

lemma relR (h : JoinMap (𝟙 _) V.ι ≫ l = JoinMap U.ι (𝟙 _) ≫ b)
    (a : t ⟶ q) (x : X.obj (op t)) :
    Rel l b (a ≫ right p q) x ↔ l.app _ (G (objEquiv.symm a)) = x := by
  constructor
  · rintro (⟨z,e,rfl⟩|⟨z,e,rfl⟩)
    · obtain ⟨w,rfl,rfl⟩ := recognizeR _ _ _ _ e
      rw [Equiv.symm_apply_apply]; rfl
    · obtain ⟨w,rfl,rfl⟩ := recognizeR _ _ _ _ e
      rw [Equiv.symm_apply_apply]
      exact congrArg (fun k : Join U V ⟶ X => NatTrans.app k (op t) (G w)) h
  · intro e
    exact .inl ⟨_,rfl,e⟩

lemma relM (a : r ⟶ p) (c : s ⟶ q) (x : X.obj (op (cat r s))) :
    Rel l b (block a c) x ↔
      (∃ h : objEquiv.symm a ∈ U.obj (op r),
        l.app _ (M ⟨objEquiv.symm a,h⟩ (objEquiv.symm c)) = x) ∨
      (∃ h : objEquiv.symm c ∈ V.obj (op s),
        b.app _ (M (objEquiv.symm a) ⟨objEquiv.symm c,h⟩) = x) := by
  constructor
  · rintro (⟨z,e,rfl⟩|⟨z,e,rfl⟩)
    · obtain ⟨w,v,rfl,rfl,rfl⟩ := recognizeM _ _ _ _ _ e
      simp only [Equiv.symm_apply_apply]
      exact .inl ⟨w.property,rfl⟩
    · obtain ⟨w,v,rfl,rfl,rfl⟩ := recognizeM _ _ _ _ _ e
      simp only [Equiv.symm_apply_apply]
      exact .inr ⟨v.property,rfl⟩
  · rintro (⟨h,e⟩|⟨h,e⟩)
    · exact .inl ⟨_,rfl,e⟩
    · exact .inr ⟨_,rfl,e⟩

lemma rel_unique (h : JoinMap (𝟙 _) V.ι ≫ l = JoinMap U.ι (𝟙 _) ≫ b)
    (t : SimplexCategory) (a : t ⟶ cat p q) :
    ∀ x y, Rel l b a x → Rel l b a y → x = y := by
  induction t,a using splitMap with
  | l t a => simp only [relL h]; grind
  | b t a => simp only [relR h]; grind
  | m r s a c =>
    simp only [relM]
    rintro x y (⟨e,rfl⟩|⟨f,rfl⟩) (⟨g,rfl⟩|⟨i,rfl⟩)
    · rfl
    · exact congrArg (fun k : Join U V ⟶ X => NatTrans.app k (op (cat r s))
        (M ⟨objEquiv.symm a,e⟩ ⟨objEquiv.symm c,i⟩)) h
    · exact (congrArg (fun k : Join U V ⟶ X => NatTrans.app k (op (cat r s))
        (M ⟨objEquiv.symm a,g⟩ ⟨objEquiv.symm c,f⟩)) h).symm
    · rfl

lemma decomp (z : Fin ((cat p q).len+1)) :
    (∃ i, (left p q).toOrderHom i = z) ∨ (∃ i, (right p q).toOrderHom i = z) := by
  by_cases h : z.val < p.len+1
  · exact .inl ⟨⟨_,h⟩,rfl⟩
  · have e : z.val < p.len+1+q.len+1 := z.isLt
    exact .inr ⟨⟨z.val-(p.len+1),by omega⟩,Fin.ext (Nat.add_sub_of_le (by omega))⟩

lemma disjointLR (i : Fin (p.len+1)) (j : Fin (q.len+1)) :
    (left p q).toOrderHom i ≠ (right p q).toOrderHom j := by
  intro h
  have e : i.val = p.len+1+j.val := congrArg Fin.val h
  omega

lemma injL : Function.Injective (left p q).toOrderHom :=
  fun _ _ h => Fin.ext (congrArg (@Fin.val ((cat p q).len+1)) h)
lemma injR : Function.Injective (right p q).toOrderHom :=
  fun _ _ h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

lemma rangeL (a : r ⟶ p) (c : s ⟶ q) (i : Fin (p.len+1)) :
    (left p q).toOrderHom i ∈ Set.range (block a c).toOrderHom ↔
      i ∈ Set.range a.toOrderHom := by
  constructor
  · rintro ⟨z,h⟩
    rcases decomp z with ⟨j,rfl⟩|⟨j,rfl⟩
    · change (left r s ≫ block a c).toOrderHom j = _ at h
      rw [left_block] at h
      exact ⟨j,injL h⟩
    · change (right r s ≫ block a c).toOrderHom j = _ at h
      rw [right_block] at h
      exact (disjointLR i (c.toOrderHom j) h.symm).elim
  · rintro ⟨j,rfl⟩
    exact ⟨_,congrArg (fun f => SimplexCategory.Hom.toOrderHom f j) (left_block a c)⟩

lemma rangeR (a : r ⟶ p) (c : s ⟶ q) (i : Fin (q.len+1)) :
    (right p q).toOrderHom i ∈ Set.range (block a c).toOrderHom ↔
      i ∈ Set.range c.toOrderHom := by
  constructor
  · rintro ⟨z,h⟩
    rcases decomp z with ⟨j,rfl⟩|⟨j,rfl⟩
    · change (left r s ≫ block a c).toOrderHom j = _ at h
      rw [left_block] at h
      exact (disjointLR (a.toOrderHom j) i h).elim
    · change (right r s ≫ block a c).toOrderHom j = _ at h
      rw [right_block] at h
      exact ⟨j,injR h⟩
  · rintro ⟨j,rfl⟩
    exact ⟨_,congrArg (fun f => SimplexCategory.Hom.toOrderHom f j) (right_block a c)⟩

variable {i : Fin ((cat p q).len+1)}
/- The allowed omissions in the two blocks are exactly the vertices other than i. -/
structure Fits (U : (Std.{u} p).Subcomplex) (V : (Std.{u} q).Subcomplex)
    (i : Fin ((cat p q).len+1)) : Prop where
  L : ∀ {r} (a : r ⟶ p), objEquiv.symm a ∈ U.obj (op r) ↔
    ∃ j, (left p q).toOrderHom j ≠ i ∧ j ∉ Set.range a.toOrderHom
  R : ∀ {s} (c : s ⟶ q), objEquiv.symm c ∈ V.obj (op s) ↔
    ∃ j, (right p q).toOrderHom j ≠ i ∧ j ∉ Set.range c.toOrderHom
  lo : 0 < i
  hi : i < Fin.last (cat p q).len

lemma covered (h : JoinMap (𝟙 _) V.ι ≫ l = JoinMap U.ι (𝟙 _) ≫ b)
    (fit : Fits U V i) (t : SimplexCategory) (a : t ⟶ cat p q) :
    (∃ x, Rel l b a x) ↔ objEquiv.{u}.symm a ∈ (horn _ i).obj (op t) := by
  rw [mem_horn_iff_notMem_range]
  simp only [exists_prop]
  change _ ↔ ∃ j, j ≠ i ∧ j ∉ Set.range a.toOrderHom
  induction t,a using splitMap with
  | l t a =>
    simp only [relL h, exists_eq', true_iff]
    refine ⟨Fin.last _,ne_of_gt fit.hi,?_⟩
    rintro ⟨j,e⟩
    have w : (a.toOrderHom j).val = p.len+1+q.len := congrArg Fin.val e
    omega
  | b t a =>
    simp only [relR h, exists_eq', true_iff]
    refine ⟨0,ne_of_lt fit.lo,?_⟩
    rintro ⟨j,e⟩
    have w : p.len+1+(a.toOrderHom j).val = 0 := congrArg Fin.val e
    omega
  | m r s a c =>
    simp only [relM, exists_or, exists_comm (α := X.obj _) (β := _), exists_eq', exists_prop, and_true]
    rw [fit.L,fit.R]
    constructor
    · rintro (⟨j,hj,e⟩|⟨j,hj,e⟩)
      · exact ⟨_,hj,mt (rangeL a c j).mp e⟩
      · exact ⟨_,hj,mt (rangeR a c j).mp e⟩
    · rintro ⟨j,hj,e⟩
      rcases decomp j with ⟨k,rfl⟩|⟨k,rfl⟩
      · exact .inl ⟨_,hj,mt (rangeL a c k).mpr e⟩
      · exact .inr ⟨_,hj,mt (rangeR a c k).mpr e⟩

lemma rel_map (a : t ⟶ cat p q) (x : X.obj (op t)) (e : Rel l b a x) (k : s ⟶ t) :
    Rel l b (k ≫ a) (X.map k.op x) := by
  rcases e with ⟨z,rfl,rfl⟩|⟨z,rfl,rfl⟩
  · refine .inl ⟨(Join U (Std q)).map k.op z,?_,NatTrans.naturality_apply ..⟩
    rw [NatTrans.naturality_apply]; rfl
  · refine .inr ⟨(Join (Std p) V).map k.op z,?_,NatTrans.naturality_apply ..⟩
    rw [NatTrans.naturality_apply]; rfl

/- Extension against the union of the two indicated subjoins, relative to π. -/
def Box (j : A ⟶ B) (k : C ⟶ D) (π : X ⟶ Y) : Prop :=
  ∀ (l : Join A D ⟶ X) (b : Join B C ⟶ X) (y : Join B D ⟶ Y),
    JoinMap (𝟙 _) k ≫ l = JoinMap j (𝟙 _) ≫ b →
    l ≫ π = JoinMap j (𝟙 _) ≫ y → b ≫ π = JoinMap (𝟙 _) k ≫ y →
    ∃ z : Join B D ⟶ X, JoinMap j (𝟙 _) ≫ z = l ∧ JoinMap (𝟙 _) k ≫ z = b ∧ z ≫ π = y

/- Use coverage and uniqueness to descend the two maps to a single horn.
The filler restricts to both maps because every prescribed value occurs in Rel. -/
theorem box_of_fits (fit : Fits U V i) (π : X ⟶ Y) (hp : InnerFibration π) :
    Box U.ι V.ι π := by
  intro l b y h hl hb
  let H := horn.{u} _ i
  have ex (t : SimplexCategoryᵒᵖ) (a : H.toSSet.obj t) :
      ∃ x, Rel l b (objEquiv a.val) x :=
    (covered h fit _ _).mpr (by rw [Equiv.symm_apply_apply]; exact a.property)
  let w : H.toSSet ⟶ X := {
    app t := TypeCat.ofHom fun a => (ex t a).choose
    naturality := by
      intro t s k
      apply ConcreteCategory.hom_ext
      intro a
      exact rel_unique h _ _ _ _ (ex s (H.toSSet.map k a)).choose_spec
        (rel_map _ _ (ex t a).choose_spec k.unop) }
  let E := JoinSimplexIso.{u} p q
  have sq : CommSq w H.ι π (E.inv ≫ y) := by
    constructor
    apply NatTrans.ext; funext t; apply ConcreteCategory.hom_ext; intro a
    change π.app t (ex t a).choose = (E.inv ≫ y).app t a.val
    rcases (ex t a).choose_spec with ⟨z,e,d⟩|⟨z,e,d⟩
    · rw [← d, ← objEquiv.injective e]
      change (l ≫ π).app t z = (JoinMap U.ι (𝟙 _) ≫ E.hom ≫ E.inv ≫ y).app t z
      rw [hl,Iso.hom_inv_id_assoc]
    · rw [← d, ← objEquiv.injective e]
      change (b ≫ π).app t z = (JoinMap (𝟙 _) V.ι ≫ E.hom ≫ E.inv ≫ y).app t z
      rw [hb,Iso.hom_inv_id_assoc]
  have : HasLiftingProperty H.ι π := hp.mem _ (horn_ι_mem_innerHornInclusions fit.lo fit.hi)
  have eval (t : SimplexCategoryᵒᵖ) (a : (Std (cat p q)).obj t) (x : X.obj t)
      (e : Rel l b (objEquiv a) x) : sq.lift.app t a = x := by
    have ha := (covered h fit _ _).mp ⟨_,e⟩
    rw [Equiv.symm_apply_apply] at ha
    let c : H.toSSet.obj t := ⟨a,ha⟩
    change (H.ι ≫ sq.lift).app t c = x
    rw [sq.fac_left]
    exact rel_unique h _ _ _ _ (ex t c).choose_spec e
  refine ⟨E.hom ≫ sq.lift,?_,?_,by rw [Category.assoc,sq.fac_right,Iso.hom_inv_id_assoc]⟩
  · apply NatTrans.ext; funext t; apply ConcreteCategory.hom_ext; intro z
    exact eval t ((flat U.ι (𝟙 (Std q))).app t z) _ (.inl ⟨z,rfl,rfl⟩)
  · apply NatTrans.ext; funext t; apply ConcreteCategory.hom_ext; intro z
    exact eval t ((flat (𝟙 (Std p)) V.ι).app t z) _ (.inr ⟨z,rfl,rfl⟩)
end

lemma box_right {n : ℕ} {i : Fin (n+2)} (hi : 0 < i) (r : ℕ)
    (π : X ⟶ Y) (hp : InnerFibration π) : Box Λ[n+1,i].ι ∂Δ[r].ι π := by
  apply box_of_fits (i := (left ⦋n+1⦌ ⦋r⦌).toOrderHom i) _ π hp
  constructor
  · intro t a
    rw [mem_horn_iff_notMem_range]
    simp only [exists_prop, ne_eq, injL.eq_iff]
    rfl
  · intro t a
    rw [mem_boundary_iff_notMem_range]
    simp only [Ne.symm (disjointLR i _), ne_eq, not_false_eq_true, true_and]
    rfl
  · exact hi
  · change i.val < n+1+1+r
    omega

lemma box_left {n : ℕ} {i : Fin (n+2)} (hi : i < Fin.last (n+1)) (r : ℕ)
    (π : X ⟶ Y) (hp : InnerFibration π) : Box ∂Δ[r].ι Λ[n+1,i].ι π := by
  apply box_of_fits (i := (right ⦋r⦌ ⦋n+1⦌).toOrderHom i) _ π hp
  constructor
  · intro t a
    rw [mem_boundary_iff_notMem_range]
    simp only [disjointLR, ne_eq, not_false_eq_true, true_and]
    rfl
  · intro t a
    rw [mem_horn_iff_notMem_range]
    simp only [exists_prop, ne_eq, injR.eq_iff]
    rfl
  · change 0 < r+1+i.val
    omega
  · exact Nat.add_lt_add_left (show i.val < n+1 from hi) (r+1)

/- Uncurrying on the right slice. On a mixed cell evaluate the slice simplex
at the universal simplex in the variable block. The dual formulas follow below. -/
namespace R
variable {f : B ⟶ X}

def atCell (u : A ⟶ Slice f) (x : A.obj (op t)) : Join (Std t) B ⟶ X :=
  (u.app _ x).val

lemma at_map (u : A ⟶ Slice f) (x : A.obj (op t)) (k : r ⟶ t) :
    atCell u (A.map k.op x) = JoinMap (stdSimplex.map k) (𝟙 _) ≫ atCell u x :=
  by have e := NatTrans.naturality_apply u k.op x; exact congrArg (fun z : (Slice f).obj (op r) => z.val) e

lemma at_fixed (u : A ⟶ Slice f) (x : A.obj (op t)) :
    JoinRight _ B ≫ atCell u x = f := (u.app _ x).property

def read (u : A ⟶ Slice f) (i : SimplexCategoryᵒᵖ) (w : Piece A B i) : X.obj i := match w with
  | front x => (u ≫ SliceProjection f).app i x
  | back y => f.app i y
  | @Piece.pair _ _ _ p _ x y a => (atCell u x).app i (Quot.mk _ (Piece.pair (unitCell p) y a))

lemma sound (u : A ⟶ Slice f) (i : SimplexCategoryᵒᵖ) (a b : Piece A B i)
    (e : Glue A B i a b) : read u i a = read u i b := by
  cases e with
  | @frontFace p q x y k =>
    simp only [read]
    rw [Quot.sound (Glue.frontFace (i := i) (unitCell p) y k),
      NatTrans.naturality_apply (u ≫ SliceProjection f)]
    change (JoinLeft _ B ≫ atCell u x).app _ ((Std p).map k.op (unitCell p)) =
      X.map k.op ((JoinLeft _ B ≫ atCell u x).app _ (unitCell p))
    exact NatTrans.naturality_apply ..
  | @backFace p q x y k =>
    simp only [read]
    rw [Quot.sound (Glue.backFace (i := i) (unitCell p) y k)]
    exact congrArg (fun v : B ⟶ X => v.app i (B.map k.op y)) (at_fixed u x)
  | @reindex p q r s x y k j a =>
    simp only [read]
    rw [Quot.sound (Glue.reindex (i := i) (unitCell r) y k j a),at_map]
    rfl

def unc (u : A ⟶ Slice f) : Join A B ⟶ X where
  app i := TypeCat.ofHom (Quot.lift (read u i) (sound u i))
  naturality i j h := by
    apply ConcreteCategory.hom_ext
    intro z
    refine Quot.inductionOn z ?_
    intro w
    cases w with
    | front x => exact NatTrans.naturality_apply (u ≫ SliceProjection f) h x
    | back y => exact NatTrans.naturality_apply f h y
    | @pair p q x y a =>
      exact NatTrans.naturality_apply (atCell u x) h (Quot.mk _ (pair (unitCell p) y a))

lemma fixed (u : A ⟶ Slice f) : JoinRight _ B ≫ unc u = f := rfl
lemma proj (u : A ⟶ Slice f) : JoinLeft _ B ≫ unc u = u ≫ SliceProjection f := rfl

lemma test (u : A ⟶ Slice f) (x : A.obj (op t)) :
    JoinMap (yonedaEquiv.symm x) (𝟙 B) ≫ unc u = atCell u x := by
  apply NatTrans.ext; funext i; apply ConcreteCategory.hom_ext; intro z
  refine Quot.inductionOn z ?_
  intro w
  cases w with
  | front a =>
    change (u ≫ SliceProjection f).app i (A.map (objEquiv a).op x) =
      (JoinLeft _ B ≫ atCell u x).app i a
    erw [NatTrans.naturality_apply, ← NatTrans.naturality_apply (JoinLeft _ B ≫ atCell u x)
      (objEquiv a).op (unitCell t), unit_pull]
  | back y => exact congrArg (fun k : B ⟶ X => k.app i y) (at_fixed u x).symm
  | @pair p q a y k =>
    change (atCell u (A.map (objEquiv a).op x)).app i (Quot.mk _ (pair (unitCell p) y k)) = _
    rw [at_map]
    have e : (stdSimplex.map (objEquiv a)).app _ (unitCell p) = a := by
      change objEquiv.symm (𝟙 p ≫ objEquiv a) = a
      simp
    change (atCell u x).app i (Quot.mk _ (pair ((stdSimplex.map (objEquiv a)).app _ (unitCell p)) y k)) = _
    rw [e]

lemma unc_inj : Function.Injective (unc (A := A) (f := f)) := by
  intro u v e
  apply NatTrans.ext; funext i; apply ConcreteCategory.hom_ext; intro x
  apply Subtype.ext
  change atCell u x = atCell v x
  rw [← test, ← test v, e]

def cur (f : B ⟶ X) (z : Join A B ⟶ X) (e : JoinRight A B ≫ z = f) :
    A ⟶ Slice f where
  app i := TypeCat.ofHom fun x => ⟨JoinMap (yonedaEquiv.symm x) (𝟙 B) ≫ z, by
    change JoinRight _ B ≫ JoinMap (yonedaEquiv.symm x) (𝟙 B) ≫ z = f
    rw [right_map_assoc,Category.id_comp,e]⟩
  naturality i j h := by
    apply ConcreteCategory.hom_ext; intro x; apply Subtype.ext
    change JoinMap (yonedaEquiv.symm (A.map h.unop.op x)) (𝟙 B) ≫ z =
      JoinMap (stdSimplex.map h.unop) (𝟙 B) ≫ JoinMap (yonedaEquiv.symm x) (𝟙 B) ≫ z
    rw [← Category.assoc,join_comp,Category.id_comp,yonedaEquiv_symm_naturality_left]

lemma unc_cur (z : Join A B ⟶ X) (e : JoinRight A B ≫ z = f) : unc (cur f z e) = z := by
  apply NatTrans.ext; funext i; apply ConcreteCategory.hom_ext; intro w
  refine Quot.inductionOn w ?_
  intro a
  cases a with
  | front x =>
    change z.app i (Quot.mk _ (front ((yonedaEquiv.symm x).app i (unitCell i.unop)))) = _
    erw [yonedaEquiv_symm_app_id]
  | back y => exact congrArg (fun v : B ⟶ X => v.app i y) e.symm
  | @pair p q x y k =>
    change z.app i (Quot.mk _ (pair ((yonedaEquiv.symm x).app _ (unitCell p)) y k)) = _
    erw [yonedaEquiv_symm_app_id]

lemma pre (u : A ⟶ Slice f) (j : C ⟶ A) :
    unc (j ≫ u) = JoinMap j (𝟙 B) ≫ unc u := by
  apply NatTrans.ext; funext i; apply ConcreteCategory.hom_ext; intro z
  refine Quot.inductionOn z ?_
  intro w; cases w <;> rfl

lemma post (u : A ⟶ Slice f) (π : X ⟶ Y) :
    unc (u ≫ SlicePost f π) = unc u ≫ π := by
  apply NatTrans.ext; funext i; apply ConcreteCategory.hom_ext; intro z
  refine Quot.inductionOn z ?_
  intro w; cases w <;> rfl

lemma res (u : A ⟶ Slice f) (j : C ⟶ B) :
    unc (u ≫ SliceRestrict f j) = JoinMap (𝟙 A) j ≫ unc u := by
  apply NatTrans.ext; funext i; apply ConcreteCategory.hom_ext; intro z
  refine Quot.inductionOn z ?_
  intro w; cases w <;> rfl
end R

namespace L
variable {f : B ⟶ X}

def atCell (u : A ⟶ DualSlice f) (x : A.obj (op t)) : Join B (Std t) ⟶ X :=
  (u.app _ x).val

lemma at_map (u : A ⟶ DualSlice f) (x : A.obj (op t)) (k : r ⟶ t) :
    atCell u (A.map k.op x) = JoinMap (𝟙 _) (stdSimplex.map k) ≫ atCell u x :=
  by have e := NatTrans.naturality_apply u k.op x; exact congrArg (fun z : (DualSlice f).obj (op r) => z.val) e

lemma at_fixed (u : A ⟶ DualSlice f) (x : A.obj (op t)) :
    JoinLeft B _ ≫ atCell u x = f := (u.app _ x).property

def read (u : A ⟶ DualSlice f) (i : SimplexCategoryᵒᵖ) (w : Piece B A i) : X.obj i := match w with
  | back x => (u ≫ DualSliceProjection f).app i x
  | front y => f.app i y
  | @Piece.pair _ _ _ _ p y x a => (atCell u x).app i (Quot.mk _ (Piece.pair y (unitCell p) a))

lemma sound (u : A ⟶ DualSlice f) (i : SimplexCategoryᵒᵖ) (a b : Piece B A i)
    (e : Glue B A i a b) : read u i a = read u i b := by
  cases e with
  | @backFace q p y x k =>
    simp only [read]
    rw [Quot.sound (Glue.backFace (i := i) y (unitCell p) k),
      NatTrans.naturality_apply (u ≫ DualSliceProjection f)]
    change (JoinRight B _ ≫ atCell u x).app _ ((Std p).map k.op (unitCell p)) =
      X.map k.op ((JoinRight B _ ≫ atCell u x).app _ (unitCell p))
    exact NatTrans.naturality_apply ..
  | @frontFace q p y x k =>
    simp only [read]
    rw [Quot.sound (Glue.frontFace (i := i) y (unitCell p) k)]
    exact congrArg (fun v : B ⟶ X => v.app i (B.map k.op y)) (at_fixed u x)
  | @reindex q p s r y x j k a =>
    simp only [read]
    rw [Quot.sound (Glue.reindex (i := i) y (unitCell r) j k a),at_map]
    rfl

def unc (u : A ⟶ DualSlice f) : Join B A ⟶ X where
  app i := TypeCat.ofHom (Quot.lift (read u i) (sound u i))
  naturality i j h := by
    apply ConcreteCategory.hom_ext
    intro z
    refine Quot.inductionOn z ?_
    intro w
    cases w with
    | back x => exact NatTrans.naturality_apply (u ≫ DualSliceProjection f) h x
    | front y => exact NatTrans.naturality_apply f h y
    | @pair q p y x a =>
      exact NatTrans.naturality_apply (atCell u x) h (Quot.mk _ (pair y (unitCell p) a))

lemma fixed (u : A ⟶ DualSlice f) : JoinLeft B _ ≫ unc u = f := rfl
lemma proj (u : A ⟶ DualSlice f) : JoinRight B _ ≫ unc u = u ≫ DualSliceProjection f := rfl

lemma test (u : A ⟶ DualSlice f) (x : A.obj (op t)) :
    JoinMap (𝟙 B) (yonedaEquiv.symm x) ≫ unc u = atCell u x := by
  apply NatTrans.ext; funext i; apply ConcreteCategory.hom_ext; intro z
  refine Quot.inductionOn z ?_
  intro w
  cases w with
  | back a =>
    change (u ≫ DualSliceProjection f).app i (A.map (objEquiv a).op x) =
      (JoinRight B _ ≫ atCell u x).app i a
    erw [NatTrans.naturality_apply, ← NatTrans.naturality_apply (JoinRight B _ ≫ atCell u x)
      (objEquiv a).op (unitCell t), unit_pull]
  | front y => exact congrArg (fun k : B ⟶ X => k.app i y) (at_fixed u x).symm
  | @pair q p y a k =>
    change (atCell u (A.map (objEquiv a).op x)).app i (Quot.mk _ (pair y (unitCell p) k)) = _
    rw [at_map]
    have e : (stdSimplex.map (objEquiv a)).app _ (unitCell p) = a := by
      change objEquiv.symm (𝟙 p ≫ objEquiv a) = a
      simp
    change (atCell u x).app i (Quot.mk _ (pair y ((stdSimplex.map (objEquiv a)).app _ (unitCell p)) k)) = _
    rw [e]

lemma unc_inj : Function.Injective (unc (A := A) (f := f)) := by
  intro u v e
  apply NatTrans.ext; funext i; apply ConcreteCategory.hom_ext; intro x
  apply Subtype.ext
  change atCell u x = atCell v x
  rw [← test, ← test v, e]

def cur (f : B ⟶ X) (z : Join B A ⟶ X) (e : JoinLeft B A ≫ z = f) :
    A ⟶ DualSlice f where
  app i := TypeCat.ofHom fun x => ⟨JoinMap (𝟙 B) (yonedaEquiv.symm x) ≫ z, by
    change JoinLeft B _ ≫ JoinMap (𝟙 B) (yonedaEquiv.symm x) ≫ z = f
    rw [left_map_assoc,Category.id_comp,e]⟩
  naturality i j h := by
    apply ConcreteCategory.hom_ext; intro x; apply Subtype.ext
    change JoinMap (𝟙 B) (yonedaEquiv.symm (A.map h.unop.op x)) ≫ z =
      JoinMap (𝟙 B) (stdSimplex.map h.unop) ≫ JoinMap (𝟙 B) (yonedaEquiv.symm x) ≫ z
    rw [← Category.assoc,join_comp,Category.id_comp,yonedaEquiv_symm_naturality_left]

lemma unc_cur (z : Join B A ⟶ X) (e : JoinLeft B A ≫ z = f) : unc (cur f z e) = z := by
  apply NatTrans.ext; funext i; apply ConcreteCategory.hom_ext; intro w
  refine Quot.inductionOn w ?_
  intro a
  cases a with
  | back x =>
    change z.app i (Quot.mk _ (back ((yonedaEquiv.symm x).app i (unitCell i.unop)))) = _
    erw [yonedaEquiv_symm_app_id]
  | front y => exact congrArg (fun v : B ⟶ X => v.app i y) e.symm
  | @pair q p y x k =>
    change z.app i (Quot.mk _ (pair y ((yonedaEquiv.symm x).app _ (unitCell p)) k)) = _
    erw [yonedaEquiv_symm_app_id]

lemma pre (u : A ⟶ DualSlice f) (j : C ⟶ A) :
    unc (j ≫ u) = JoinMap (𝟙 B) j ≫ unc u := by
  apply NatTrans.ext; funext i; apply ConcreteCategory.hom_ext; intro z
  refine Quot.inductionOn z ?_
  intro w; cases w <;> rfl

lemma post (u : A ⟶ DualSlice f) (π : X ⟶ Y) :
    unc (u ≫ DualSlicePost f π) = unc u ≫ π := by
  apply NatTrans.ext; funext i; apply ConcreteCategory.hom_ext; intro z
  refine Quot.inductionOn z ?_
  intro w; cases w <;> rfl

lemma res (u : A ⟶ DualSlice f) (j : C ⟶ B) :
    unc (u ≫ DualSliceRestrict f j) = JoinMap j (𝟙 A) ≫ unc u := by
  apply NatTrans.ext; funext i; apply ConcreteCategory.hom_ext; intro z
  refine Quot.inductionOn z ?_
  intro w; cases w <;> rfl
end L

namespace R
variable {j : A ⟶ B} {k : C ⟶ D} {π : X ⟶ Y}

lemma solve (h : Box j k π) (f : D ⟶ X)
    (u : A ⟶ Slice f) (v : B ⟶ Slice (k ≫ f)) (w : B ⟶ Slice (f ≫ π))
    (a : u ≫ SliceRestrict f k = j ≫ v)
    (b : u ≫ SlicePost f π = j ≫ w)
    (c : v ≫ SlicePost (k ≫ f) π = w ≫ SliceRestrict (f ≫ π) k) :
    ∃ z : B ⟶ Slice f, j ≫ z = u ∧ z ≫ SliceRestrict f k = v ∧ z ≫ SlicePost f π = w := by
  obtain ⟨z,hz,hv,hw⟩ := h (unc u) (unc v) (unc w)
    (by rw [← res,← pre,a])
    (by rw [← post,← pre,b])
    (by rw [← post,← res,c])
  have e : JoinRight B D ≫ z = f := by
    have eq := congrArg (fun g => JoinRight A D ≫ g) hz
    rwa [right_map_assoc,Category.id_comp,fixed] at eq
  refine ⟨cur f z e,unc_inj ?_,unc_inj ?_,unc_inj ?_⟩
  · rw [pre,unc_cur,hz]
  · rw [res,unc_cur,hv]
  · rw [post,unc_cur,hw]

lemma relative (h : Box j k π) (f : D ⟶ X)
    (e : SliceRestrict f k ≫ SlicePost (k ≫ f) π =
      SlicePost f π ≫ SliceRestrict (f ≫ π) k) :
    HasLiftingProperty j (pullback.lift (SliceRestrict f k) (SlicePost f π) e) := by
  constructor
  intro u v sq
  obtain ⟨z,hz,hv,hw⟩ := solve h f u (v ≫ pullback.fst _ _) (v ≫ pullback.snd _ _)
    (by rw [← Category.assoc,← sq.w,Category.assoc,pullback.lift_fst])
    (by rw [← Category.assoc,← sq.w,Category.assoc,pullback.lift_snd])
    (by rw [Category.assoc v,Category.assoc v (pullback.snd _ _),pullback.condition])
  refine CommSq.HasLift.mk' ⟨z,hz,?_⟩
  apply pullback.hom_ext
  · rw [Category.assoc,pullback.lift_fst,hv]
  · rw [Category.assoc,pullback.lift_snd,hw]

lemma absolute (h : Box j k (terminal.from X)) (f : D ⟶ X) :
    HasLiftingProperty j (SliceRestrict f k) := by
  constructor
  intro u v sq
  obtain ⟨z,hz,hv,_⟩ := h (unc u) (unc v) (terminal.from _)
    (by rw [← res,← pre,sq.w]) (Subsingleton.elim ..) (Subsingleton.elim ..)
  have e : JoinRight B D ≫ z = f := by
    have eq := congrArg (fun g => JoinRight A D ≫ g) hz
    rwa [right_map_assoc,Category.id_comp,fixed] at eq
  exact CommSq.HasLift.mk' { l := cur f z e
                             fac_left := unc_inj (by rw [pre,unc_cur,hz])
                             fac_right := unc_inj (by rw [res,unc_cur,hv]) }
end R

lemma empty0 (i : SimplexCategoryᵒᵖ) : IsEmpty ((∂Δ[0] : SSet.{u}).obj i) := by
  rw [boundary_zero]
  exact ⟨fun x => x.property⟩

namespace R
variable {j : A ⟶ B} {π : X ⟶ Y}

lemma proj_inj {f : (∂Δ[0] : SSet) ⟶ X} {u v : A ⟶ Slice f}
    (e : u ≫ SliceProjection f = v ≫ SliceProjection f) : u = v := by
  apply unc_inj
  apply (cancel_epi (JointFoundations.FND08.joinEmptyRight A _ empty0).hom).mp
  exact e

lemma vertex (h : Box j ∂Δ[0].ι π) (f : Δ[0] ⟶ X)
    (e : SliceProjection f ≫ π = SlicePost f π ≫ SliceProjection (f ≫ π)) :
    HasLiftingProperty j (pullback.lift (SliceProjection f) (SlicePost f π) e) := by
  constructor
  intro u v sq
  let a := v ≫ pullback.fst π (SliceProjection (f ≫ π))
  let w := v ≫ pullback.snd π (SliceProjection (f ≫ π))
  let E := JointFoundations.FND08.joinEmptyRight B _ empty0
  let d := cur (∂Δ[0].ι ≫ f) (E.inv ≫ a) (boundary.hom_ext₀)
  have hd : d ≫ SliceProjection _ = a := by
    rw [← proj,unc_cur]
    exact E.hom_inv_id_assoc a
  have ha : u ≫ SliceProjection f = j ≫ a := by
    unfold a
    rw [← Category.assoc,← sq.w,Category.assoc,pullback.lift_fst]
  have hw : u ≫ SlicePost f π = j ≫ w := by
    unfold w
    rw [← Category.assoc,← sq.w,Category.assoc,pullback.lift_snd]
  have hc : a ≫ π = w ≫ SliceProjection (f ≫ π) := by
    unfold a w
    rw [Category.assoc,Category.assoc,pullback.condition]
  have hr : SliceRestrict f ∂Δ[0].ι ≫ SliceProjection _ = SliceProjection f :=
    JointFoundations.FND08.sliceRestrict_projection _ _
  have hr' : SliceRestrict (f ≫ π) ∂Δ[0].ι ≫ SliceProjection _ = SliceProjection (f ≫ π) :=
    JointFoundations.FND08.sliceRestrict_projection _ _
  have hp : SlicePost (∂Δ[0].ι ≫ f) π ≫ SliceProjection _ =
      SliceProjection (∂Δ[0].ι ≫ f) ≫ π := rfl
  obtain ⟨z,hz,hv,hs⟩ := solve h f u d w
    (proj_inj (by rw [Category.assoc,hr,Category.assoc,hd,ha])) hw
    (proj_inj (by erw [Category.assoc d,hp,← Category.assoc d,hd,Category.assoc w,hr',hc]))
  refine CommSq.HasLift.mk' ⟨z,hz,?_⟩
  apply pullback.hom_ext
  · rw [Category.assoc,pullback.lift_fst,← hr,← Category.assoc,hv,hd]
  · rw [Category.assoc,pullback.lift_snd,hs]
end R

namespace L
variable {j : A ⟶ B} {k : C ⟶ D} {π : X ⟶ Y}

lemma solve (h : Box k j π) (f : D ⟶ X)
    (u : A ⟶ DualSlice f) (v : B ⟶ DualSlice (k ≫ f)) (w : B ⟶ DualSlice (f ≫ π))
    (a : u ≫ DualSliceRestrict f k = j ≫ v)
    (b : u ≫ DualSlicePost f π = j ≫ w)
    (c : v ≫ DualSlicePost (k ≫ f) π = w ≫ DualSliceRestrict (f ≫ π) k) :
    ∃ z : B ⟶ DualSlice f, j ≫ z = u ∧ z ≫ DualSliceRestrict f k = v ∧ z ≫ DualSlicePost f π = w := by
  obtain ⟨z,hv,hz,hw⟩ := h (unc v) (unc u) (unc w)
    (by rw [← res,← pre,← a])
    (by rw [← post,← res,c])
    (by rw [← post,← pre,b])
  have e : JoinLeft D B ≫ z = f := by
    have eq := congrArg (fun g => JoinLeft D A ≫ g) hz
    rwa [left_map_assoc,Category.id_comp,fixed] at eq
  refine ⟨cur f z e,unc_inj ?_,unc_inj ?_,unc_inj ?_⟩
  · rw [pre,unc_cur,hz]
  · rw [res,unc_cur,hv]
  · rw [post,unc_cur,hw]

lemma relative (h : Box k j π) (f : D ⟶ X)
    (e : DualSliceRestrict f k ≫ DualSlicePost (k ≫ f) π =
      DualSlicePost f π ≫ DualSliceRestrict (f ≫ π) k) :
    HasLiftingProperty j (pullback.lift (DualSliceRestrict f k) (DualSlicePost f π) e) := by
  constructor
  intro u v sq
  obtain ⟨z,hz,hv,hw⟩ := solve h f u (v ≫ pullback.fst _ _) (v ≫ pullback.snd _ _)
    (by rw [← Category.assoc,← sq.w,Category.assoc,pullback.lift_fst])
    (by rw [← Category.assoc,← sq.w,Category.assoc,pullback.lift_snd])
    (by rw [Category.assoc v,Category.assoc v (pullback.snd _ _),pullback.condition])
  refine CommSq.HasLift.mk' ⟨z,hz,?_⟩
  apply pullback.hom_ext
  · rw [Category.assoc,pullback.lift_fst,hv]
  · rw [Category.assoc,pullback.lift_snd,hw]

lemma absolute (h : Box k j (terminal.from X)) (f : D ⟶ X) :
    HasLiftingProperty j (DualSliceRestrict f k) := by
  constructor
  intro u v sq
  obtain ⟨z,hv,hz,_⟩ := h (unc v) (unc u) (terminal.from _)
    (by rw [← res,← pre,← sq.w]) (Subsingleton.elim ..) (Subsingleton.elim ..)
  have e : JoinLeft D B ≫ z = f := by
    have eq := congrArg (fun g => JoinLeft D A ≫ g) hz
    rwa [left_map_assoc,Category.id_comp,fixed] at eq
  exact CommSq.HasLift.mk' { l := cur f z e
                             fac_left := unc_inj (by rw [pre,unc_cur,hz])
                             fac_right := unc_inj (by rw [res,unc_cur,hv]) }
end L

namespace L
variable {j : A ⟶ B} {π : X ⟶ Y}

lemma proj_inj {f : (∂Δ[0] : SSet) ⟶ X} {u v : A ⟶ DualSlice f}
    (e : u ≫ DualSliceProjection f = v ≫ DualSliceProjection f) : u = v := by
  apply unc_inj
  apply (cancel_epi (JointFoundations.FND08.joinEmptyLeft _ A empty0).hom).mp
  exact e

lemma vertex (h : Box ∂Δ[0].ι j π) (f : Δ[0] ⟶ X)
    (e : DualSliceProjection f ≫ π = DualSlicePost f π ≫ DualSliceProjection (f ≫ π)) :
    HasLiftingProperty j (pullback.lift (DualSliceProjection f) (DualSlicePost f π) e) := by
  constructor
  intro u v sq
  let a := v ≫ pullback.fst π (DualSliceProjection (f ≫ π))
  let w := v ≫ pullback.snd π (DualSliceProjection (f ≫ π))
  let E := JointFoundations.FND08.joinEmptyLeft _ B empty0
  let d := cur (∂Δ[0].ι ≫ f) (E.inv ≫ a) (boundary.hom_ext₀)
  have hd : d ≫ DualSliceProjection _ = a := by
    rw [← proj,unc_cur]
    exact E.hom_inv_id_assoc a
  have ha : u ≫ DualSliceProjection f = j ≫ a := by
    unfold a
    rw [← Category.assoc,← sq.w,Category.assoc,pullback.lift_fst]
  have hw : u ≫ DualSlicePost f π = j ≫ w := by
    unfold w
    rw [← Category.assoc,← sq.w,Category.assoc,pullback.lift_snd]
  have hc : a ≫ π = w ≫ DualSliceProjection (f ≫ π) := by
    unfold a w
    rw [Category.assoc,Category.assoc,pullback.condition]
  have hr : DualSliceRestrict f ∂Δ[0].ι ≫ DualSliceProjection _ = DualSliceProjection f :=
    JointFoundations.FND08.dualSliceRestrict_projection _ _
  have hr' : DualSliceRestrict (f ≫ π) ∂Δ[0].ι ≫ DualSliceProjection _ = DualSliceProjection (f ≫ π) :=
    JointFoundations.FND08.dualSliceRestrict_projection _ _
  have hp : DualSlicePost (∂Δ[0].ι ≫ f) π ≫ DualSliceProjection _ =
      DualSliceProjection (∂Δ[0].ι ≫ f) ≫ π := rfl
  obtain ⟨z,hz,hv,hs⟩ := solve h f u d w
    (proj_inj (by rw [Category.assoc,hr,Category.assoc,hd,ha])) hw
    (proj_inj (by erw [Category.assoc d,hp,← Category.assoc d,hd,Category.assoc w,hr',hc]))
  refine CommSq.HasLift.mk' ⟨z,hz,?_⟩
  apply pullback.hom_ext
  · rw [Category.assoc,pullback.lift_fst,← hr,← Category.assoc,hv,hd]
  · rw [Category.assoc,pullback.lift_snd,hs]
end L

/- Transposing exchanges the two lifting variables. The opposite restriction
lifts every boundary, so the cell attachment theorem gives a section. -/
lemma R.projection (j : A ⟶ B) (f : D ⟶ X)
    (h : ∀ n : ℕ, Box j ∂Δ[n].ι (terminal.from X)) :
    HasLiftingProperty j (SliceProjection f) := by
  constructor
  intro u v sq
  obtain ⟨s,hs,_⟩ := JointFoundations.FND08.sectionHomotopy (DualSliceRestrict v j)
    (fun n => L.absolute (h n) v)
  let a := L.cur (j ≫ v) (R.unc u) ((R.proj u).trans sq.w)
  let z := L.unc (a ≫ s)
  have hz : JoinMap j (𝟙 D) ≫ z = R.unc u := by
    unfold z
    rw [← L.res,Category.assoc,hs,Category.comp_id]
    exact L.unc_cur _ _
  have e : JoinRight B D ≫ z = f := by
    have eq := congrArg (fun g => JoinRight A D ≫ g) hz
    rwa [right_map_assoc,Category.id_comp,R.fixed] at eq
  refine CommSq.HasLift.mk' ⟨R.cur f z e,R.unc_inj ?_,?_⟩
  · rw [R.pre,R.unc_cur,hz]
  · rw [← R.proj,R.unc_cur]
    exact L.fixed _

lemma L.projection (j : A ⟶ B) (f : D ⟶ X)
    (h : ∀ n : ℕ, Box ∂Δ[n].ι j (terminal.from X)) :
    HasLiftingProperty j (DualSliceProjection f) := by
  constructor
  intro u v sq
  obtain ⟨s,hs,_⟩ := JointFoundations.FND08.sectionHomotopy (SliceRestrict v j)
    (fun n => R.absolute (h n) v)
  let a := R.cur (j ≫ v) (L.unc u) ((L.proj u).trans sq.w)
  let z := R.unc (a ≫ s)
  have hz : JoinMap (𝟙 D) j ≫ z = L.unc u := by
    unfold z
    rw [← R.res,Category.assoc,hs,Category.comp_id]
    exact R.unc_cur _ _
  have e : JoinLeft D B ≫ z = f := by
    have eq := congrArg (fun g => JoinLeft D A ≫ g) hz
    rwa [left_map_assoc,Category.id_comp,L.fixed] at eq
  refine CommSq.HasLift.mk' ⟨L.cur f z e,L.unc_inj ?_,?_⟩
  · rw [L.pre,L.unc_cur,hz]
  · rw [← L.proj,L.unc_cur]
    exact R.fixed _

/-- The auxiliary projection from the relative target in the outer horn argument. -/
lemma relativeTargetRight (π : X ⟶ Y) (hy : Quasicategory Y) (r : ℕ) (f : Δ[r] ⟶ X) :
    IsRightFibration (pullback.fst (SlicePost (∂Δ[r].ι ≫ f) π)
      (SliceRestrict (f ≫ π) ∂Δ[r].ι)) := by
  intro n i hi
  have := R.absolute (box_right hi r _ ((quasicategory_iff_innerFibration Y).mp hy)) (f ≫ π)
  unfold HornInclusion
  infer_instance

lemma relativeTargetLeft (π : X ⟶ Y) (hy : Quasicategory Y) (r : ℕ) (f : Δ[r] ⟶ X) :
    IsLeftFibration (pullback.fst (DualSlicePost (∂Δ[r].ι ≫ f) π)
      (DualSliceRestrict (f ≫ π) ∂Δ[r].ι)) := by
  intro n i hi
  have := L.absolute (box_left hi r _ ((quasicategory_iff_innerFibration Y).mp hy)) (f ≫ π)
  unfold HornInclusion
  infer_instance

end SliceJoinProof

open SliceJoinProof
namespace JointFoundations.FND08

theorem sliceBoundaryComparison : SliceBoundaryComparisonType.{u} := by
  intro X Y π hp r f n i hi
  unfold SliceBoundaryComparison
  exact R.relative (box_right hi r π hp) f _

theorem sliceVertexComparison : SliceVertexComparisonType.{u} := by
  intro X Y π hp f n i hi
  unfold SliceVertexComparison
  exact R.vertex (box_right hi 0 π hp) f _

theorem sliceProjectionRight : SliceProjectionRightType.{u} := by
  intro A X hx f n i hi
  exact R.projection _ f (fun r =>
    box_right hi r _ ((quasicategory_iff_innerFibration X).mp hx))

theorem dualSliceBoundaryComparison : DualSliceBoundaryComparisonType.{u} := by
  intro X Y π hp r f n i hi
  unfold DualSliceBoundaryComparison
  exact L.relative (box_left hi r π hp) f _

theorem dualSliceVertexComparison : DualSliceVertexComparisonType.{u} := by
  intro X Y π hp f n i hi
  unfold DualSliceVertexComparison
  exact L.vertex (box_left hi 0 π hp) f _

theorem dualSliceProjectionLeft : DualSliceProjectionLeftType.{u} := by
  intro A X hx f n i hi
  exact L.projection _ f (fun r =>
    box_left hi r _ ((quasicategory_iff_innerFibration X).mp hx))

end JointFoundations.FND08

