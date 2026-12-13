import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotDayMotionHorns
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotDayRelativeInterpolation
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotCategoriesQuasi

import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotDayRelativePairs
open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u v

namespace GeoVolumeTwo.MotDay.Restriction.Relative.Filling
open Mot SSet MotMappingCore.LongHom MotKan Opposite
variable {n : SimplexCategory} {a b i : Index n}

/-- A flag with a shared cut, or with a missing vertex other than i, is prescribed.
Insertion of i deforms the whole cube into this union and preserves the union. -/
lemma innerAnodyne (ha : a < i) (hb : i < b) :
    anodyneExtensions (box.{v} a b i).ι := by
  intro E S p hp
  have : HomotopicalAlgebra.Fibration p :=
    (HomotopicalAlgebra.fibration_iff _).mpr hp
  constructor
  intro f g sq
  obtain ⟨H,_,r,w⟩ := MotKan.prism (box a b i) p 1
    (insertAll ha hb ≫ f) (insertBox ha hb ≫ f) (insertAt ha hb ≫ g)
    (by rw [Category.assoc,sq.w]; rfl) (by rw [Category.assoc,sq.w]; rfl) rfl
  have zero : endpoint _ 0 ≫ insertAt.{v} ha hb = 𝟙 _ := by
    ext m z
    apply ULift.ext
    apply Subtype.ext
    funext t
    apply Set.ext
    intro j
    change (j ∈ z.down.val t ∨ j = i ∧ (0 : Fin 2) = 1) ↔ j ∈ z.down.val t
    simp
  refine ⟨⟨⟨endpoint _ 0 ≫ H, ?_, ?_⟩⟩⟩
  · change endpoint _ 0 ≫ ((box a b i).ι ▷ Δ[1]) ≫ H = f
    rw [r,← Category.assoc,insertBox_zero ha hb,Category.id_comp]
  · rw [Category.assoc,w,← Category.assoc,zero,Category.id_comp]

/-- Fill the missing inner face simultaneously for all times, relative to both
actual endpoint actions and the given homotopies on all supplied flags. -/
lemma innerMotion {D : SSet.{v}} [D.KanComplex] (ha : a < i) (hb : i < b)
    (f g : cube a b ⟶ D)
    (K : (box a b i : SSet) ⊗ Δ[1] ⟶ D)
    (h : ι₀ ≫ K = (box a b i).ι ≫ f) (l : ι₁ ≫ K = (box a b i).ι ≫ g) :
    ∃ H : cube a b ⊗ Δ[1] ⟶ D, ι₀ ≫ H = f ∧ ι₁ ≫ H = g ∧
      ((box a b i).ι ▷ _) ≫ H = K := by
  let B := box.{v} a b i
  let s := Subcomplex.unionProd.isPushout B ∂Δ[1]
  have eq : (B.ι ▷ (∂Δ[1] : SSet)) ≫ both f g =
      (B : SSet) ◁ ∂Δ[1].ι ≫ K := by
    apply both_ext
    · exact h.symm
    · exact l.symm
  let u := s.desc _ _ eq
  have : HasLiftingProperty (B.unionProd ∂Δ[1]).ι (terminal.from D) :=
    anodyneExtensions_unionProd_ι' B _ (innerAnodyne ha hb) _
      ((HomotopicalAlgebra.fibration_iff _).mp inferInstance)
  have sq : CommSq u (B.unionProd ∂Δ[1]).ι (terminal.from D) (terminal.from _) :=
    ⟨by simp⟩
  have e : cube a b ◁ ∂Δ[1].ι ≫ sq.lift = both f g := by
    rw [← Subcomplex.unionProd.ι₁_ι B ∂Δ[1],Category.assoc,sq.fac_left]
    exact s.inl_desc _ _ eq
  refine ⟨sq.lift,congrArg (ins _ 0 ≫ ·) e,congrArg (ins _ 1 ≫ ·) e,?_⟩
  rw [← Subcomplex.unionProd.ι₂_ι B ∂Δ[1],Category.assoc,sq.fac_left]
  exact s.inr_desc _ _ eq

end GeoVolumeTwo.MotDay.Restriction.Relative.Filling

namespace GeoVolumeTwo.MotDay.Restriction.Relative.Filling
open Mot SSet MotMappingCore.LongHom MotMappingCore.Pointwise Opposite
variable {n m : SimplexCategory} {a b c i : Index n} {s : Flag n m}
  {O : Index n → InfinityCategory.{v}}

abbrev Time (m : SimplexCategory) := (Δ[1] : SSet.{v}).obj (op m)
abbrev Input (O : Index n → InfinityCategory.{v}) (a : Index n) (m : SimplexCategory) :=
  (O a).val.obj (op m)

/-- Endpoint actions in common object coordinates. -/
structure EndRow (O : Index n → InfinityCategory.{v}) where
  map : ∀ a b, cube a b ⊗ (O a).val ⟶ (O b).val
  good : ∀ a b (z : (cube a b) _⦋1⦌) (x : Vertex (O a).val),
    Good ((map a b).app _ (z,(O a).val.σ 0 x))
  comp : ∀ a b c m (s t r : Flag n m) (h : Admissible a b s)
    (g : Admissible b c t) (d : Admissible a c r), (∀ j, r j = s j ∪ t j) →
    ∀ x, (map a c).app (op m) (⟨⟨r,d⟩⟩,x) =
      (map b c).app (op m) (⟨⟨t,g⟩⟩,(map a b).app (op m) (⟨⟨s,h⟩⟩,x))

abbrev EndRow.eval (R : EndRow O) (h : Admissible a b s) (x : Input O a m) :=
  (R.map a b).app (op m) (⟨⟨s,h⟩⟩,x)

structure FacesInTime (i : Index n) (O : Index n → InfinityCategory.{v})
    (R : Fin 2 → EndRow O) where
  act : ∀ a b m (s : Flag n m), Admissible a b s → Visible i s →
    Time.{v} m → Input O a m → Input O b m
  nat : ∀ a b m s h k (l : SimplexCategory) (f : l ⟶ m)
    (g : Admissible a b (s ∘ f.toOrderHom)) u x,
    act a b l _ g (visible_restrict k f) (Δ[1].map f.op u) ((O a).val.map f.op x) =
      (O b).val.map f.op (act a b m s h k u x)
  good : ∀ a b s h k u x, Good x → Good (act a b ⦋1⦌ s h k u x)
  unit : ∀ a m s h k u x, act a a m s h k u x = x
  comp : ∀ a b c m s t r h g d p q w u, (∀ j, r j = s j ∪ t j) →
    ∀ x, act a c m r d w u x = act b c m t g q u (act a b m s h p u x)
  ends : ∀ a b m s h k j x, act a b m s h k (stdSimplex.const 1 j _) x =
    (R j).eval h x

variable {R : Fin 2 → EndRow O} (P : FacesInTime i O R)
namespace FacesInTime

def cutAction (h : Admissible a b s) (d : Cut i a b s) (u : Time.{v} m)
    (x : Input O a m) : Input O b m :=
  P.act _ _ _ _ (d.rhs h) d.right u (P.act _ _ _ _ (d.lhs h) d.left u x)

lemma changeCut (h : Admissible a b s) (d e : Cut i a b s) u x :
    P.cutAction h d u x = P.cutAction h e u x := by
  wlog l : d.j ≤ e.j generalizing d e
  · exact (this e d (le_of_not_ge l)).symm
  have mid := part_ok h.1 d.mem e.mem l
  have v : Visible i (part s d.j e.j) := by
    obtain ⟨j,hj,hx⟩ := e.left
    exact ⟨j,hj,fun t z => hx t ⟨z.1,((h.2 t).2.2 (d.mem t)).1.trans z.2.1,z.2.2⟩⟩
  unfold cutAction
  rw [P.comp _ _ _ _ _ _ _ mid (e.rhs h) (d.rhs h) v e.right d.right u
      (part_join s l ((h.2 0).2.2 (e.mem 0)).2),
    P.comp _ _ _ _ _ _ _ (d.lhs h) mid (e.lhs h) d.left v e.left u
      (part_join s ((h.2 0).2.2 (d.mem 0)).1 l)]

lemma splitAtCut (h : Admissible a b s) (d : Cut i a b s) (t : Index m) :
    s t = part s a d.j t ∪ part s d.j b t := by
  obtain ⟨l,r⟩ := (h.2 t).2.2 (d.mem t)
  rw [← part_join s l r]
  exact (Set.inter_eq_self_of_subset_left (h.2 t).2.2).symm

lemma agrees (h : Admissible a b s) (d : Cut i a b s) (k : Visible i s) u x :
    P.cutAction h d u x = P.act _ _ _ _ h k u x :=
  (P.comp _ _ _ _ _ _ _ (d.lhs h) (d.rhs h) h d.left d.right k u (splitAtCut h d) x).symm

lemma atEnd (h : Admissible a b s) (d : Cut i a b s) j x :
    P.cutAction h d (stdSimplex.const 1 j _) x = (R j).eval h x := by
  unfold cutAction
  rw [P.ends,P.ends]
  exact ((R j).comp _ _ _ _ _ _ _ (d.lhs h) (d.rhs h) h (splitAtCut h d) x).symm

lemma cutNatural (h : Admissible a b s) (d : Cut i a b s) {l : SimplexCategory} (f : l ⟶ m)
    (g : Admissible a b (s ∘ f.toOrderHom)) (e : Cut i a b (s ∘ f.toOrderHom)) u x :
    P.cutAction g e (Δ[1].map f.op u) ((O a).val.map f.op x) =
      (O b).val.map f.op (P.cutAction h d u x) := by
  rw [P.changeCut g e (d.restrict f)]
  unfold cutAction
  rw [← P.nat _ _ _ _ (d.rhs h) d.right _ f ((d.restrict f).rhs g),
    ← P.nat _ _ _ _ (d.lhs h) d.left _ f ((d.restrict f).lhs g)]
  rfl

open MotCategoriesQuasi

lemma extendCoreMotion {A B : SSet.{v}} [B.Quasicategory] (ha : a < i) (hb : i < b)
    (p : ((box a b i : SSet) ⊗ Δ[1]) ⊗ A ⟶ B)
    (hp : ∀ (z : ((box a b i : SSet) ⊗ Δ[1]) _⦋1⦌) (x : Vertex A),
      Good (p.app _ (z,A.σ 0 x)))
    (e : Fin 2 → (cube a b ⊗ A ⟶ B))
    (he : ∀ j (z : (cube a b) _⦋1⦌) (x : Vertex A), Good ((e j).app _ (z,A.σ 0 x)))
    (ep : ∀ j, (MotKan.endpoint _ j ▷ A) ≫ p = ((box a b i).ι ▷ A) ≫ e j) :
    ∃ q : (cube a b ⊗ Δ[1]) ⊗ A ⟶ B,
      (((box a b i).ι ▷ Δ[1]) ▷ A) ≫ q = p ∧
      (∀ j, (MotKan.endpoint _ j ▷ A) ≫ q = e j) ∧
      ∀ (z : (cube a b ⊗ Δ[1]) _⦋1⦌) (x : Vertex A), Good (q.app _ (z,A.σ 0 x)) := by
  have : (Mapping A B).Quasicategory := MotMappingCore.exponentials.2 A B
  have : (core (Mapping A B)).toSSet.KanComplex := coreKan
  let pack {T : SSet.{v}} (r : T ⊗ A ⟶ B)
      (hr : ∀ (z : T _⦋1⦌) (x : Vertex A), Good (r.app _ (z,A.σ 0 x))) :=
    toCore (curry ((β_ _ _).hom ≫ r)) (by
      intro z
      apply detect
      intro x
      rw [evalParam,uncurry_curry]
      exact hr z x)
  have endEq (j : Fin 2) : MotKan.endpoint _ j ≫ pack p hp =
      (box a b i).ι ≫ pack (e j) (he j) := by
    apply (cancel_mono (core (Mapping A B)).ι).mp
    change MotKan.endpoint _ j ≫ curry ((β_ _ _).hom ≫ p) =
      (box a b i).ι ≫ curry ((β_ _ _).hom ≫ e j)
    rw [← curry_natural_left,← curry_natural_left]
    exact congrArg (fun r => curry ((β_ _ _).hom ≫ r)) (ep j)
  obtain ⟨H,h₀,h₁,hK⟩ := innerMotion ha hb _ _ (pack p hp) (endEq 0) (endEq 1)
  let r := H ≫ (core (Mapping A B)).ι
  have recover {T : SSet.{v}} (j : T ⟶ cube a b ⊗ Δ[1]) (w : T ⊗ A ⟶ B) hw
      (eq : j ≫ H = pack w hw) : (j ▷ A) ≫ (β_ _ _).hom ≫ uncurry r = w := by
    have h : j ≫ r = curry ((β_ _ _).hom ≫ w) := by
      unfold r
      rw [← Category.assoc,eq]
      rfl
    have t := congrArg uncurry h
    rw [uncurry_natural_left,uncurry_curry] at t
    exact congrArg ((β_ _ _).hom ≫ ·) t
  refine ⟨(β_ _ _).hom ≫ uncurry r,recover _ p hp hK,?_,?_⟩
  · intro j
    fin_cases j
    · exact recover _ _ (he 0) h₀
    · exact recover _ _ (he 1) h₁
  · intro z x
    change Good ((uncurry r).app _ (A.σ 0 x,z))
    rw [← evalParam]
    exact good_map _ (coreEdge (H.app _ z))

variable (hi : 0 < i) (hl : i < Fin.last n.len)
include hi hl in
lemma extendRow (a b : Index n) :
    ∃ q : (cube a b ⊗ Δ[1]) ⊗ (O a).val ⟶ (O b).val,
      (∀ (z : (cube a b ⊗ Δ[1]) _⦋1⦌) (x : Vertex (O a).val),
        Good (q.app _ (z,(O a).val.σ 0 x))) ∧
      (∀ j, (MotKan.endpoint _ j ▷ _) ≫ q = (R j).map a b) ∧
      ∀ m (s : Flag n m) (h : Admissible a b s) (d : Cut i a b s) u x,
        q.app (op m) ((⟨⟨s,h⟩⟩,u),x) = P.cutAction h d u x := by
  by_cases short : a ≠ 0 ∨ b ≠ Fin.last n.len
  · let p : (cube a b ⊗ Δ[1]) ⊗ (O a).val ⟶ (O b).val :=
      { app := fun l => ↾fun z => P.act a b l.unop _ z.1.1.down.property
          (shortVisible hi hl z.1.1.down.property short) z.1.2 z.2
        naturality := by
          intro l m f
          ext z
          exact P.nat _ _ _ _ z.1.1.down.property (shortVisible hi hl z.1.1.down.property short)
            _ f.unop ((cube a b).map f z.1.1).down.property _ _ }
    refine ⟨p,fun z x => P.good _ _ _ z.1.down.property
      (shortVisible hi hl z.1.down.property short) _ _ (goodConstant _ x),?_,?_⟩
    · intro j
      ext l z
      exact P.ends _ _ _ _ z.1.down.property (shortVisible hi hl z.1.down.property short) j z.2
    · intro m s h d u x
      exact (P.agrees h d (shortVisible hi hl h short) u x).symm
  push Not at short
  have : (O b).val.Quasicategory := (O b).property
  let cut {l} (z : (box.{v} a b i : SSet).obj l) :=
    (hasCut hi hl z.val.down.property (Or.inr (Or.inr z.property))).some
  let p : ((box a b i : SSet) ⊗ Δ[1]) ⊗ (O a).val ⟶ (O b).val :=
    { app := fun l => ↾fun z => P.cutAction z.1.1.val.down.property (cut z.1.1) z.1.2 z.2
      naturality := by
        intro l m f
        ext z
        exact P.cutNatural z.1.1.val.down.property (cut z.1.1) f.unop
          ((cube a b).map f z.1.1.val).down.property (cut ((box a b i : SSet).map f z.1.1)) _ _ }
  obtain ⟨q,hq,ends,good⟩ := extendCoreMotion (a := a) (b := b) (i := i)
    (by rw [short.1]; exact hi) (by rw [short.2]; exact hl) p
    (fun z x => P.good _ _ _ ((cut z.1).rhs z.1.val.down.property) (cut z.1).right _ _
      (P.good _ _ _ ((cut z.1).lhs z.1.val.down.property) (cut z.1).left _ _ (goodConstant _ x)))
    (fun j => (R j).map a b) (fun j => (R j).good a b) (by
      intro j
      ext l z
      exact P.atEnd z.1.val.down.property (cut z.1) j z.2)
  refine ⟨q,good,ends,?_⟩
  intro m s h d u x
  have known : Known a b i s := by
    by_cases k : Visible i s
    · exact ((supplied_visible h k).resolve_left (not_not.mpr short.1)).resolve_left
        (not_not.mpr short.2)
    have l := (h.2 0).2.2 (d.mem 0)
    have full : part s a b = s := funext fun t => Set.inter_eq_self_of_subset_left (h.2 t).2.2
    refine ⟨d.j,lt_of_le_of_ne l.1 ?_,lt_of_le_of_ne l.2 ?_,Or.inl d.mem⟩
    · intro e
      exact k (by simpa only [← e,full] using d.right)
    · intro e
      exact k (by simpa only [e,full] using d.left)
  let z : (box.{v} a b i : SSet).obj (op m) := ⟨⟨⟨s,h⟩⟩,known⟩
  refine Eq.trans ?_ (P.changeCut h (cut z) d u x)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app hq (op m)) (show (((box a b i : SSet) ⊗ Δ[1]) ⊗ (O a).val).obj (op m) from ((z,u),x))


open Interpolation

abbrev clock {m : SimplexCategory} (u : Index m →o Fin 2) : Time.{v} m :=
  stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk u)

/- Relative inner horn filling in the enriched time direction.
The evaluations on visible flags and at the endpoints are specified in all degrees. -/
include hi hl in
theorem fill :
    ∃ q : ∀ a b m (s : Flag n m), Admissible a b s → (Index m →o Fin 2) →
        Mot.Family m (O a).val (O b).val,
      (∀ a b m s h k u x, run (q a b m s h u) x = P.act a b m s h k (clock u) x) ∧
      (∀ a b m s h j x, run (q a b m s h (OrderHom.const _ j)) x = (R j).eval h x) ∧
      ∃ X : Track.{v} n, X.ob = O ∧ HEq X.act q := by
  choose L good ends cuts using P.extendRow hi hl
  let flag := fun (a b : Index n) (m : SimplexCategory) (s : Flag n m) (h : Admissible a b s)
      (u : Index m →o Fin 2) =>
    SSet.yonedaEquiv.symm (show (cube.{v} a b ⊗ Δ[1]).obj (op m) from (⟨⟨s,h⟩⟩,clock u))
  let q := fun a b m s h u => (flag a b m s h u ▷ (O a).val) ≫ L a b
  have matchCut : ∀ a b m s h d u x,
      run (q a b m s h u) x = P.cutAction h d (clock u) x :=
    fun a b m s h d u x => cuts a b m s h d (clock u) x
  have vis : ∀ a b m s h k u x, run (q a b m s h u) x = P.act a b m s h k (clock u) x := by
    intro a b m s h k u x
    exact (matchCut a b m s h (atStart h k) u x).trans (P.agrees h _ k _ x)
  have unit : ∀ a m s h u x, run (q a a m s h u) x = x := by
    intro a m s h u x
    have k : Visible i s := shortVisible hi hl h (or_iff_not_imp_left.mpr (by
      intro e
      rw [not_not] at e
      exact e.symm ▸ (hi.trans hl).ne))
    exact (vis _ _ _ _ h k u x).trans (P.unit _ _ _ _ _ _ _)
  refine ⟨q,vis,?_,⟨O,q,?_,?_,unit,?_⟩,rfl,HEq.rfl⟩
  · intro a b m s h j x
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (ends a b j) (op m))
      (show (cube a b ⊗ (O a).val).obj (op m) from (⟨⟨s,h⟩⟩,x))
  · intro a b m s h u e x
    exact good a b ((flag a b m s h u).app _ (stdSimplex.objEquiv.symm e)) x
  · intros
    rfl
  · intro a b c m s t r h g d u e x
    by_cases l : a = b
    · subst b
      have eq : r = t := by
        funext z
        rw [e z,singletonFlag h z,Set.union_eq_self_of_subset_left
          (Set.singleton_subset_iff.mpr (g.2 z).1)]
      subst r
      rw [unit]
    by_cases w : b = c
    · subst c
      have eq : r = s := by
        funext z
        rw [e z,singletonFlag g z,Set.union_eq_self_of_subset_right
          (Set.singleton_subset_iff.mpr (h.2 z).2.1)]
      subst r
      rw [unit]
    have ab := lt_of_le_of_ne ((h.2 0).2.2 (h.2 0).1).2 l
    have bc := lt_of_le_of_ne ((g.2 0).2.2 (g.2 0).1).2 w
    obtain ⟨hs,ht⟩ := parts_of_union h g e
    subst s t
    have left := shortVisible hi hl h (.inr (bc.trans_le (Fin.le_last _)).ne)
    have right := shortVisible hi hl g (.inl (lt_of_le_of_lt (Fin.zero_le _) ab).ne')
    let cut : Cut i a c r := ⟨b,fun z => ((h.2 z).2.1).1,left,right⟩
    rw [matchCut _ _ _ _ d cut,vis _ _ _ _ h left,vis _ _ _ _ g right]
    rfl

end FacesInTime
open MotCategoriesQuasi Interpolation

/-- Read an actual endpoint diagram without choosing representatives of its actions. -/
def EndRow.ofCell (X : Cell.{v} n) : EndRow X.ob where
  map a b :=
    { app := fun l => ↾fun z => run (X.act a b _ _ z.1.down.property) z.2
      naturality := by
        intro l m f
        ext z
        change run (X.act a b m.unop _ ((cube a b).map f z.1).down.property)
          ((X.ob a).val.map f z.2) = _
        erw [X.natural _ _ _ _ z.1.down.property _ f.unop ((cube a b).map f z.1).down.property]
        exact NatTrans.naturality_apply (X.act a b _ _ z.1.down.property) f
          (show (stdSimplex.obj l.unop ⊗ (X.ob a).val).obj l from
            (stdSimplex.objEquiv.symm (𝟙 _),z.2)) }
  good _ _ z x := X.inv _ _ _ _ z.down.property rfl (𝟙 _) x
  comp _ _ _ _ _ _ _ h g d := X.comp _ _ _ _ _ _ _ h g d

def EndRow.Represents (W : EndRow O) (X : Cell.{v} n) : Prop :=
  O = X.ob ∧ ∀ a b m (s : Flag n m) (h : Admissible a b s),
    HEq (W.eval h) (evaluateFlag X h)

lemma endRows (D : Fin 2 → Cell.{v} n) (o : ∀ j, O = (D j).ob) :
    ∃ R : Fin 2 → EndRow O, ∀ j, (R j).Represents (D j) := by
  suffices ∀ j, ∃ W : EndRow O, W.Represents (D j) from Classical.axiomOfChoice this
  intro j
  generalize hx : D j = X
  have h := (o j).trans (congrArg CoherentSimplex.ob hx)
  subst O
  exact ⟨EndRow.ofCell X,rfl,fun _ _ _ _ _ => HEq.rfl⟩

abbrev readTrack (X : Track.{v} n) (h : Admissible a b s) (u : Index m →o Fin 2) :=
  run (X.act _ _ _ _ h u)

lemma stillOfRun (X : Track.{v} n) (a b : Index n)
    (e : ∀ m (s : Flag n m) (h : Admissible a b s) u w, readTrack X h u = readTrack X h w) :
    X.Still a b := by
  intro m s h u w
  ext l z
  let f := stdSimplex.objEquiv z.1
  have k : Admissible a b (s ∘ f.toOrderHom) := ⟨h.1.comp f.toOrderHom.monotone,fun _ => h.2 _⟩
  have t := e _ _ k (u.comp f.toOrderHom) (w.comp f.toOrderHom)
  unfold readTrack at t
  rw [X.natural _ _ _ _ h u _ f k,X.natural _ _ _ _ h w _ f k] at t
  have ht := congrFun t z.2
  change (X.act a b m s h u).app l (stdSimplex.objEquiv.symm (𝟙 _ ≫ f),z.2) =
    (X.act a b m s h w).app l (stdSimplex.objEquiv.symm (𝟙 _ ≫ f),z.2) at ht
  rw [Category.id_comp,show stdSimplex.objEquiv.{v}.symm f = z.1 from
    stdSimplex.objEquiv.symm_apply_apply _] at ht
  exact ht

lemma runTransfer (X : Track.{v} n)
    (q : ∀ a b m (s : Flag n m), Admissible a b s → (Index m →o Fin 2) →
        Mot.Family m (O a).val (O b).val)
    (hO : X.ob = O) (hq : HEq X.act q)
    (h : Admissible a b s) u : HEq (readTrack X h u) (run (q _ _ _ _ h u)) := by
  subst O
  cases hq
  rfl

/-- A time-changing inner cell with the given actual endpoints, stationary on
every interval not crossing into time 2. -/
theorem FacesInTime.fillActual (hi : 0 < i) (hl : i < Fin.last n.len)
    (D : Fin 2 → Cell.{v} n) (hr : ∀ j, (R j).Represents (D j))
    (t : n ⟶ ⦋2⦌) (start : t.toOrderHom 0 < 2) (finish : t.toOrderHom (Fin.last n.len) = 2)
    (still : ∀ a b, (t.toOrderHom b < 2 ∨ ¬ t.toOrderHom a < 2) →
      ∀ m s h k u w, P.act a b m s h k u = P.act a b m s h k w) :
    ∃ X : Track.{v} n, X.ob = O ∧ X.Stable t ∧ (∀ j, X.atTime j = D j) ∧
      ∀ a b m (s : Flag n m) (h : Admissible a b s) k u,
        HEq (readTrack X h u) (P.act a b m s h k (clock u)) := by
  obtain ⟨q,v,e,X,o,hq⟩ := P.fill hi hl
  have vis : ∀ a b m (s : Flag n m) (h : Admissible a b s) k u,
      HEq (readTrack X h u) (P.act a b m s h k (clock u)) :=
    fun a b m s h k u => (runTransfer X q o hq h u).trans
      (heq_of_eq (funext (v a b m s h k u)))
  refine ⟨X,o,?_,?_,vis⟩
  · intro a b ht
    apply stillOfRun
    intro m s h u w
    have k := shortVisible hi hl h (show a ≠ 0 ∨ b ≠ Fin.last n.len from by
      by_contra! z
      rw [z.1,z.2,finish] at ht
      exact ht.elim (lt_irrefl _) (fun f => f start))
    exact eq_of_heq ((vis a b m s h k u).trans
      ((heq_of_eq (still a b ht m s h k _ _)).trans (vis a b m s h k w).symm))
  · intro j
    apply diagram_ext _ _ (o.trans (hr j).1)
    intro a b m s h
    exact (runTransfer X q o hq h (OrderHom.const _ j)).trans
      ((heq_of_eq (funext (e a b m s h j))).trans ((hr j).2 a b m s h))


/-- Compatible lower cells, indexed by simplex operators landing in the horn. -/
def Lands (i : Index n) {l : SimplexCategory} (p : l ⟶ n) :=
  ∃ j, j ≠ i ∧ ∀ x, p.toOrderHom x ≠ j

structure HornData (i : Index n) (t : n ⟶ ⦋2⦌) (D : Fin 2 → Cell.{v} n) where
  atOp : ∀ {l : SimplexCategory} (p : l ⟶ n), Lands i p → Track.{v} l
  natural : ∀ {l k : SimplexCategory} (p : l ⟶ n) (e : Lands i p)
    (f : k ⟶ l) (g : Lands i (f ≫ p)), (atOp p e).restrict f = atOp _ g
  ends : ∀ {l} (p : l ⟶ n) e j, (atOp p e).atTime j = (D j).restrict p
  stable : ∀ {l} (p : l ⟶ n) e, (atOp p e).Stable (p ≫ t)

namespace HornData
variable {t : n ⟶ ⦋2⦌} {D : Fin 2 → Cell.{v} n} (B : HornData i t D)

lemma obj {p : n ⟶ n} (e : Lands i p) (j : Fin 2) (a : Index n)
    (h : p.toOrderHom a = a) : (D j).ob a = (B.atOp p e).ob a := by
  have eq : (B.atOp p e).ob a = (D j).ob (p.toOrderHom a) :=
    congrArg (fun X => X.ob a) (B.ends p e j)
  rw [h] at eq
  exact eq.symm

lemma fixTrack (X : Track.{v} n) (h : Admissible a b s) u {p : n ⟶ n} (f : Fixes p s) :
    HEq (readTrack (X.restrict p) h u) (readTrack X h u) := by
  have aux {j k : Index n} {z : Flag n m} (g : Admissible j k z)
      (ej : j = a) (ek : k = b) (ez : z = s) :
      HEq (readTrack X g u) (readTrack X h u) := by subst_vars; rfl
  exact aux (admissible_image p h) (f 0 _ (h.2 0).1) (f 0 _ (h.2 0).2.1) (fix_image f)

lemma common (h : Admissible a b s) (v : Visible i s) (u : Time.{v} m) :
    ∃ g : Action ((D 0).ob a) ((D 0).ob b) m,
      ∀ r (d : Lands i (l := n) r), Fixes r s →
        HEq g (readTrack (B.atOp r d) h (stdSimplex.asOrderHom u)) := by
  obtain ⟨p,e,f,w⟩ := adapted h v
  have eq : Action ((D 0).ob a) ((D 0).ob b) m =
      Action ((B.atOp p e).ob a) ((B.atOp p e).ob b) m := by
    rw [B.obj e 0 a (f 0 _ (h.2 0).1),B.obj e 0 b (f 0 _ (h.2 0).2.1)]
  refine ⟨cast eq.symm (readTrack (B.atOp p e) h (stdSimplex.asOrderHom u)),?_⟩
  intro r d k
  have ep := w r k
  have same : (B.atOp r d).restrict p = B.atOp p e := by
    rw [B.natural r d p (show Lands i (p ≫ r) by rw [ep]; exact e)]
    exact (by congr 1)
  refine (cast_heq _ _).trans ?_
  rw [← same]
  exact fixTrack _ h _ f

lemma visibleRows {E : Fin 2 → EndRow (D 0).ob} (hr : ∀ j, (E j).Represents (D j)) :
    ∃ P : FacesInTime i (D 0).ob E,
      (∀ a b m s h k u r (d : Lands i (l := n) r), Fixes r s →
        HEq (P.act a b m s h k u) (readTrack (B.atOp r d) h (stdSimplex.asOrderHom u))) ∧
      ∀ a b, (t.toOrderHom b < 2 ∨ ¬ t.toOrderHom a < 2) →
        ∀ m s h k u w, P.act a b m s h k u = P.act a b m s h k w := by
  choose A ha using fun a b m (s : Flag n m) (h : Admissible a b s) k u => B.common h k u
  refine ⟨⟨A,?_,?_,?_,?_,?_⟩,ha,?_⟩
  · intro a b m s h k l f g u
    obtain ⟨r,d,w,_⟩ := adapted h k
    refine moveNat f (B.obj d 0 a (w 0 _ (h.2 0).1)) (B.obj d 0 b (w 0 _ (h.2 0).2.1))
      (ha _ _ _ _ h k u r d w)
      (ha _ _ _ _ g (visible_restrict k f) _ r d (fun _ => w _)) ?_
    intro x
    unfold readTrack
    erw [(B.atOp r d).natural _ _ _ _ h (stdSimplex.asOrderHom u) _ f g]
    exact NatTrans.naturality_apply ((B.atOp r d).act _ _ _ _ h (stdSimplex.asOrderHom u)) f.op
      (show (stdSimplex.obj m ⊗ ((B.atOp r d).ob a).val).obj (op m) from
        (stdSimplex.objEquiv.symm (𝟙 m),x))
  · intro a b s h k u
    obtain ⟨r,d,w,_⟩ := adapted h k
    exact transportGood (B.obj d 0 a (w 0 _ (h.2 0).1)) (B.obj d 0 b (w 0 _ (h.2 0).2.1))
      (ha _ _ _ _ h k u r d w) (runGood _ ((B.atOp r d).inv _ _ _ _ h _))
  · intro a m s h k u
    obtain ⟨r,d,w,_⟩ := adapted h k
    exact moveUnit (B.obj d 0 a (w 0 _ (h.2 0).1)) (ha _ _ _ _ h k u r d w)
      ((B.atOp r d).unit _ _ _ h _)
  · intro a b c m s z y h g j k l p u e
    obtain ⟨r,d,w,_⟩ := adapted j p
    have ws : Fixes r s := fun x q hq => w x q (by rw [e]; exact Or.inl hq)
    have wz : Fixes r z := fun x q hq => w x q (by rw [e]; exact Or.inr hq)
    exact moveComp (B.obj d 0 a (ws 0 _ (h.2 0).1)) (B.obj d 0 b (wz 0 _ (g.2 0).1))
      (B.obj d 0 c (wz 0 _ (g.2 0).2.1)) (ha _ _ _ _ h k u r d ws)
      (ha _ _ _ _ g l u r d wz) (ha _ _ _ _ j p u r d w)
      ((B.atOp r d).comp _ _ _ _ _ _ _ h g j _ e)
  · intro a b m s h k j x
    obtain ⟨r,d,w,_⟩ := adapted h k
    have he : HEq (A a b m s h k (stdSimplex.const 1 j _))
        (evaluateFlag ((B.atOp r d).atTime j) h) :=
      ha _ _ _ _ h k _ r d w
    erw [B.ends] at he
    exact congrFun (eq_of_heq (he.trans ((fixedAction (D j) h w).trans
      ((hr j).2 a b m s h).symm))) x
  · intro a b e m s h k u y
    obtain ⟨r,d,w,_⟩ := adapted h k
    have cond : (r ≫ t).toOrderHom b < 2 ∨ ¬ (r ≫ t).toOrderHom a < 2 := by
      change t.toOrderHom (r.toOrderHom b) < 2 ∨ ¬ t.toOrderHom (r.toOrderHom a) < 2
      rw [w 0 _ (h.2 0).1,w 0 _ (h.2 0).2.1]
      exact e
    apply eq_of_heq
    refine (ha _ _ _ _ h k u r d w).trans (HEq.trans ?_ (ha _ _ _ _ h k y r d w).symm)
    exact heq_of_eq (congrArg run (B.stable r d a b cond m s h _ _))


lemma trackExt {l : SimplexCategory} (X Y : Track.{v} l) (o : X.ob = Y.ob)
    (e : ∀ a b m (s : Flag l m) (h : Admissible a b s) u,
      HEq (readTrack X h u) (readTrack Y h u)) : X = Y := by
  cases X with
  | mk ob act inv nat unit comp =>
    cases Y with
    | mk ob' act' inv' nat' unit' comp' =>
      change ob = ob' at o
      subst ob'
      suffices act = act' by subst act'; rfl
      funext a b m s h u
      ext k z
      let f := stdSimplex.objEquiv z.1
      have g : Admissible a b (s ∘ f.toOrderHom) :=
        ⟨h.1.comp f.toOrderHom.monotone,fun _ => h.2 _⟩
      have w : run (act a b k.unop _ g (u.comp f.toOrderHom)) =
          run (act' a b k.unop _ g (u.comp f.toOrderHom)) := eq_of_heq (e _ _ _ _ g _)
      rw [nat _ _ _ _ h u _ f g,nat' _ _ _ _ h u _ f g] at w
      have ht := congrFun w z.2
      change (act a b m s h u).app k (stdSimplex.objEquiv.symm (𝟙 _ ≫ f),z.2) =
        (act' a b m s h u).app k (stdSimplex.objEquiv.symm (𝟙 _ ≫ f),z.2) at ht
      rw [Category.id_comp,show stdSimplex.objEquiv.{v}.symm f = z.1 from
        stdSimplex.objEquiv.symm_apply_apply _] at ht
      exact ht

lemma ofVisible {E : Fin 2 → EndRow (D 0).ob} (P : FacesInTime i (D 0).ob E)
    (matchP : ∀ a b m s h k u r (d : Lands i (l := n) r), Fixes r s →
        HEq (P.act a b m s h k u) (readTrack (B.atOp r d) h (stdSimplex.asOrderHom u)))
    (X : Track.{v} n) (o : X.ob = (D 0).ob)
    (vis : ∀ a b m (s : Flag n m) (h : Admissible a b s) k u,
      HEq (readTrack X h u) (P.act a b m s h k (FacesInTime.clock u))) :
    ∀ {l} (p : l ⟶ n) (d : Lands i p), X.restrict p = B.atOp p d := by
  intro l p d
  obtain ⟨r,e,w⟩ := coverRange p d
  have eq : p ≫ r = p := by
    ext : 2
    exact funext w
  have same : (B.atOp r e).restrict p = B.atOp p d := by
    rw [B.natural r e p (show Lands i (p ≫ r) by rw [eq]; exact d)]
    congr 1
  rw [← same]
  apply trackExt
  · funext a
    exact (congrFun o (p.toOrderHom a)).trans (B.obj e 0 _ (w a))
  intro a b m s h u
  have k : Visible i (imageFlag p s) := by
    obtain ⟨j,hj,hx⟩ := d
    exact ⟨j,hj,fun _ z => by obtain ⟨x,_,he⟩ := z; exact hx x he⟩
  have f : Fixes r (imageFlag p s) := by
    rintro _ _ ⟨x,_,rfl⟩
    exact w x
  exact (vis _ _ _ _ (admissible_image p h) k u).trans
    (matchP _ _ _ _ (admissible_image p h) k (FacesInTime.clock u) r e f)

/-- The extension agrees strictly with every lower track in the horn,
including those indexed by degenerate simplices. -/
theorem fill (hi : 0 < i) (hl : i < Fin.last n.len)
    (start : t.toOrderHom 0 < 2) (finish : t.toOrderHom (Fin.last n.len) = 2) :
    ∃ X : Track.{v} n, X.Stable t ∧ (∀ j, X.atTime j = D j) ∧
      ∀ {l} (p : l ⟶ n) (d : Lands i p), X.restrict p = B.atOp p d := by
  obtain ⟨E,hr⟩ := endRows (O := (D 0).ob) D (by
    intro j
    funext a
    have d : Lands i (n.const n a) := missConst hi hl a
    exact (B.obj d 0 a rfl).trans (B.obj d j a rfl).symm)
  obtain ⟨P,matchP,still⟩ := B.visibleRows hr
  obtain ⟨X,o,st,en,vis⟩ := P.fillActual hi hl D hr t start finish still
  exact ⟨X,st,en,B.ofVisible P matchP X o vis⟩

end HornData
end GeoVolumeTwo.MotDay.Restriction.Relative.Filling
namespace GeoVolumeTwo.MotDay.Restriction.Relative.Filling.Outer
open Mot Mot.SmallCategories MotYonedaFree MotMappingCore MotMappingCore.Pointwise
open SSet SSet.HomotopyCategory Opposite Long

variable {A B D U V : SSet.{v}}

/-- An edge of a full part is invertible if its image is invertible.
Both inverse triangles use only the two original vertices. -/
lemma fullReflect [B.Quasicategory] (P : Vertex B → Prop)
    (e : (fullPart B P).toSSet _⦋1⦌) (h : Good e.val) : Good e := by
  let S := fullPart B P
  have member (x : Vertex S.toSSet) : P x.val := by
    have w := x.property (𝟙 _)
    simpa using w
  have edge {x y : Vertex S.toSSet} (a : Edge x.val y.val) :
      ∃ f : Edge x y, f.map S.ι = a := by
    have m : a.edge ∈ S.obj (op ⦋1⦌) := by
      intro i
      have cases : i.unop = SimplexCategory.δ 1 ∨ i.unop = SimplexCategory.δ 0 :=
        by
          have z : i.unop.toOrderHom 0 = 0 ∨ i.unop.toOrderHom 0 = 1 := (show ∀ x : Fin 2, x = 0 ∨ x = 1 by decide) _
          rcases z with z|z
          · left; ext : 2; funext k; rw [show k = 0 from Subsingleton.elim (α := Fin 1) k 0]; exact z
          · right; ext : 2; funext k; rw [show k = 0 from Subsingleton.elim (α := Fin 1) k 0]; exact z
      change P (B.map i.unop.op a.edge)
      rcases cases with r|r
      · rw [r]; change P (B.δ 1 a.edge); rw [a.src_eq]; exact member x
      · rw [r]; change P (B.δ 0 a.edge); rw [a.tgt_eq]; exact member y
    exact ⟨Edge.mk ⟨a.edge,m⟩ (Subtype.ext a.src_eq) (Subtype.ext a.tgt_eq),rfl⟩
  have rel {x y : Vertex S.toSSet} (a : Edge x y) (b : Edge y x)
      (r : homMk (a.map S.ι) ≫ homMk (b.map S.ι) = 𝟙 _) :
      homMk a ≫ homMk b = 𝟙 _ := by
    obtain ⟨w⟩ := triangle (a.map S.ι) (b.map S.ι) (.id _) (by rw [homMk_id]; exact r)
    have hw : w.simplex ∈ S.obj (op ⦋2⦌) := by
      intro i
      have cases : ∃ (j : Fin 3) (f : ⦋0⦌ ⟶ ⦋1⦌), j ≠ 1 ∧ i.unop = f ≫ SimplexCategory.δ j :=
        by
          have z : i.unop.toOrderHom 0 = 0 ∨ i.unop.toOrderHom 0 = 1 ∨ i.unop.toOrderHom 0 = 2 := (show ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 by decide) _
          rcases z with z|z|z
          · refine ⟨2, SimplexCategory.δ 1, by decide, ?_⟩
            ext : 2; funext k; rw [show k = 0 from Subsingleton.elim (α := Fin 1) k 0]; exact z
          · refine ⟨2, SimplexCategory.δ 0, by decide, ?_⟩
            ext : 2; funext k; rw [show k = 0 from Subsingleton.elim (α := Fin 1) k 0]; exact z
          · refine ⟨0, SimplexCategory.δ 0, by decide, ?_⟩
            ext : 2; funext k; rw [show k = 0 from Subsingleton.elim (α := Fin 1) k 0]; exact z
      obtain ⟨j,f,hj,hf⟩ := cases
      change P (B.map i.unop.op w.simplex)
      rw [hf,op_comp,Functor.map_comp,ConcreteCategory.comp_apply]
      change P (B.map f.op (B.δ j w.simplex))
      fin_cases j
      · erw [w.d₀]; exact b.edge.property f.op
      · contradiction
      · erw [w.d₂]; exact a.edge.property f.op
    rw [← homMk_id]
    apply homMk_comp_homMk
    exact Edge.CompStruct.mk ⟨w.simplex,hw⟩ (Subtype.ext w.d₂) (Subtype.ext w.d₀)
      (Subtype.ext w.d₁)
  let a := Edge.mk' (X := S.toSSet) e
  have : IsIso (homMk (a.map S.ι)) := (good_iff _).mp h
  obtain ⟨b,hb⟩ := representative (inv (homMk (a.map S.ι)))
  obtain ⟨g,hg⟩ := edge (x := S.toSSet.δ 0 e) (y := S.toSSet.δ 1 e) b
  exact (good_iff a).mpr ⟨homMk g,rel a g (by erw [hg,hb,IsIso.hom_inv_id]),
    rel g a (by erw [hg,hb,IsIso.inv_hom_id])⟩

abbrev SpaceOf (A B : SSet.{v}) := (core (Mapping A B)).toSSet

lemma partLift [D.Quasicategory] {P : Vertex (Mapping B D) → Prop}
    (a : U ⟶ SpaceOf B D) (h : ∀ x : Vertex U, P (a.app _ x).val) :
    ∃ b : U ⟶ (core (fullPart _ P).toSSet).toSSet,
      b ≫ Core.induced (fullPart _ P).ι = a := by
  let f := a ≫ (core _).ι
  have r : Subcomplex.range f ≤ fullPart _ P := by
    rintro l _ ⟨z,rfl⟩ i
    rw [← NatTrans.naturality_apply]
    exact h _
  let g := Subcomplex.lift f r
  have : (Mapping B D).Quasicategory := MotMappingCore.exponentials.2 B D
  exact ⟨MotCategoriesQuasi.toCore g (fun e =>
    fullReflect P (g.app _ e) (MotCategoriesQuasi.coreEdge (a.app _ e))),rfl⟩

variable {w : A ⟶ B} {P : Vertex (Mapping B D) → Prop}

abbrev tracePath (b : U ⟶ bundle w P) := uncurry (b ≫ second _ _)

lemma traceBase (b : U ⟶ bundle w P) :
    MappingCore.atEnd 0 _ ≫ tracePath b = b ≫ direct _ := by
  rw [tracePath,end_uncurry,Category.assoc]

lemma traceTip (b : U ⟶ bundle w P) :
    MappingCore.atEnd 1 _ ≫ tracePath b =
      b ≫ Long.readAction w P ≫ Core.induced ((pre w).app D) := by
  rw [tracePath,end_uncurry]
  ext l z
  exact (b.app l z).property.symm

lemma tracePull (b : U ⟶ bundle w P) (a : V ⟶ U) :
    tracePath (a ≫ b) = Δ[1] ◁ a ≫ tracePath b := by
  rw [tracePath,Category.assoc,uncurry_natural_left]

lemma bundleExt {a b : U ⟶ bundle w P}
    (e : a ≫ Long.readAction w P = b ≫ Long.readAction w P)
    (h : tracePath a = tracePath b) : a = b := by
  apply over_ext
  · ext l z
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun p : (core (Mapping B D)).toSSet.obj l => p.val) (ConcreteCategory.congr_hom (NatTrans.congr_app e l) z)
  · simpa only [tracePath,curry_uncurry] using congrArg curry h

lemma makeBundle [D.Quasicategory] (a : U ⟶ SpaceOf B D) (e : Δ[1] ⊗ U ⟶ SpaceOf A D)
    (allowed : ∀ x : Vertex U, P (a.app _ x).val)
    (tip : MappingCore.atEnd 1 _ ≫ e = a ≫ Core.induced ((pre w).app D)) :
    ∃ b : U ⟶ bundle w P, b ≫ Long.readAction w P = a ∧ tracePath b = e := by
  obtain ⟨g,hg⟩ := partLift a allowed
  have eq : g ≫ Core.induced (testMap w P) = curry e ≫ evalAt _ 1 1 := by
    rw [← end_uncurry,uncurry_curry,tip,← hg]
    rfl
  refine ⟨pairOver g (curry e) eq,hg,?_⟩
  exact uncurry_curry e


/-- A lifting problem over the flag boundary. The bit is on the left of the
product and the comparison time is on the right. -/
lemma liftSquare [D.Quasicategory] (liftPairs : Long.Expected.extendPairs.{v})
    (triv : Mot.Kan.Trivial (direct (Core.induced (testMap w P))))
    (S : U.Subcomplex) (b : Fin 2 → (U ⟶ bundle w P))
    (a : (S : SSet) ⊗ Δ[1] ⟶ SpaceOf B D)
    (e : Δ[1] ⊗ ((S : SSet) ⊗ Δ[1]) ⟶ SpaceOf A D)
    (l : U ⊗ Δ[1] ⟶ SpaceOf A D)
    (ha : ∀ j, MotKan.endpoint _ j ≫ a = S.ι ≫ b j ≫ Long.readAction w P)
    (he : ∀ j, Δ[1] ◁ MotKan.endpoint _ j ≫ e = Δ[1] ◁ S.ι ≫ tracePath (b j))
    (hl : ∀ j, MotKan.endpoint _ j ≫ l = b j ≫ direct _)
    (base : MappingCore.atEnd 0 _ ≫ e = (S.ι ▷ _) ≫ l)
    (tip : MappingCore.atEnd 1 _ ≫ e = a ≫ Core.induced ((pre w).app D)) :
    ∃ H : U ⊗ Δ[1] ⟶ bundle w P,
      (∀ j, MotKan.endpoint _ j ≫ H = b j) ∧
      (S.ι ▷ _) ≫ H ≫ Long.readAction w P = a ∧
      Δ[1] ◁ (S.ι ▷ _) ≫ tracePath H = e ∧ H ≫ direct _ = l := by
  have good (x : Vertex ((S : SSet) ⊗ Δ[1])) : P (a.app _ x).val := by
    let j := stdSimplex.obj₀Equiv x.2
    have r : (MotKan.endpoint (S : SSet) j).app _ x.1 = x := by
      apply Prod.ext
      · rfl
      apply stdSimplex.obj₀Equiv.injective
      rfl
    have H := ConcreteCategory.congr_hom (NatTrans.congr_app (ha j) (op ⦋0⦌)) x.1
    rw [NatTrans.comp_app,ConcreteCategory.comp_apply,r] at H
    rw [H]
    have k := ((b j ≫ first _ _).app _ x.1.val).val.property (𝟙 _)
    rw [CategoryTheory.Functor.map_id,ConcreteCategory.id_apply] at k
    exact k
  obtain ⟨K,ka,ke⟩ := makeBundle a e good tip
  have ends (j) : MotKan.endpoint _ j ≫ K = S.ι ≫ b j := by
    apply bundleExt
    · rw [Category.assoc,ka,ha,Category.assoc]
    · rw [tracePull,tracePull,ke,he]
  have cl : (S.ι ▷ _) ≫ l = K ≫ direct _ := by
    rw [← base,← ke,traceBase]
  obtain ⟨H,h₀,h₁,r,t⟩ := liftPairs triv S (b 0) (b 1) K l (ends 0) (ends 1) (hl 0) (hl 1) cl
  refine ⟨H,?_,?_,?_,t⟩
  · intro j; fin_cases j
    · exact h₀
    · exact h₁
  · rw [← Category.assoc,r,ka]
  · rw [← tracePull,r,ke]


/- A family of flags admitting cuts on the supplied faces. -/
open MotMappingCore.LongHom
variable {n m : SimplexCategory} {a b j k : Index n}
    {O : Index n → InfinityCategory.{v}} {R : Fin 2 → EndRow O}
    (F : FacesInTime 0 O R)

abbrev HasCuts (r : U ⟶ Core.flags a b) (idx : Index n := 0) : Prop :=
  ∀ (m : SimplexCategory) (z : U.obj (op m)),
    Nonempty (Cut idx a b (r.app _ z).down.val)

abbrev act (d : U ⟶ SpaceOf A D) (z : U.obj (op m)) (x : A.obj (op m)) :=
  (uncurry (d ≫ (core _).ι)).app _ (x,z)

lemma actExt {d e : U ⟶ SpaceOf A D}
    (h : ∀ m (z : U.obj (op m)) x, act d z x = act e z x) : d = e := by
  apply (cancel_mono (core _).ι).mp
  suffices uncurry (d ≫ (core _).ι) = uncurry (e ≫ (core _).ι) by
    simpa only [curry_uncurry] using congrArg curry this
  ext l z
  exact h l.unop z.2 z.1

lemma actPull (d : U ⟶ SpaceOf A D) (f : V ⟶ U) (z : V.obj (op m)) x :
    act (f ≫ d) z x = act d (f.app _ z) x := by
  unfold act
  rw [Category.assoc,uncurry_natural_left]
  rfl

lemma actPre (d : U ⟶ SpaceOf B D) (w : A ⟶ B) (z : U.obj (op m)) x :
    act (d ≫ Core.induced ((pre w).app D)) z x = act d z (w.app _ x) := by
  unfold act
  change (uncurry ((d ≫ (core _).ι) ≫ (pre w).app D)).app _ (x,z) = _
  rw [uncurry_pre_app]
  rfl

lemma cutMap {idx : Index n} (F : FacesInTime idx O R) (r : U ⟶ Core.flags a b) (h : HasCuts r idx) :
    ∃ d : U ⊗ Δ[1] ⟶ SpaceOf (O a).val (O b).val,
      ∀ m (z : U.obj (op m)) (c : Cut idx a b (r.app _ z).down.val) u x,
        act d (m := m) (z,u) x = F.cutAction (r.app _ z).down.property c u x := by
  have : (O b).val.Quasicategory := (O b).property
  let p : (O a).val ⊗ (U ⊗ Δ[1]) ⟶ (O b).val :=
    { app := fun l => ↾fun z => F.cutAction (r.app _ z.2.1).down.property
        (h l.unop z.2.1).some z.2.2 z.1
      naturality := by
        intro l t f
        ext z
        let y := r.app _ z.2.1
        have aux (y' : (Core.flags.{v} a b).obj t) (e : y' = (Core.flags a b).map f y)
            (c : Cut idx a b y'.down.val) :
            F.cutAction y'.down.property c (Δ[1].map f z.2.2) ((O a).val.map f z.1) =
              (O b).val.map f (F.cutAction y.down.property (h l.unop z.2.1).some z.2.2 z.1) := by
          subst y'
          exact F.cutNatural _ _ f.unop _ _ _ _
        exact aux _ (NatTrans.naturality_apply r f z.2.1) (h t.unop (U.map f z.2.1)).some }
  have hp : ∀ z, Good ((curry p).app (op ⦋1⦌) z) := by
    intro z
    apply detect
    intro x
    rw [MotCategoriesQuasi.evalParam,uncurry_curry]
    let c := (h ⦋1⦌ z.1).some
    let g := (r.app _ z.1).down.property
    exact F.good _ _ _ (c.rhs g) c.right _ _
      (F.good _ _ _ (c.lhs g) c.left _ _ (goodConstant _ x))
  refine ⟨MotCategoriesQuasi.toCore (curry p) hp,?_⟩
  intro m z c u x
  change (uncurry (curry p)).app _ (x,(z,u)) = _
  rw [uncurry_curry]
  exact F.changeCut _ _ c u x


variable (adj : j.val = 1) (lt : j < k) (C : Long.Cube.{v} (0 : Index n) j k)
    (coord : Coordinates C)

include adj in
lemma zero_lt : 0 < j := Fin.lt_def.mpr (by rw [adj]; exact Nat.zero_lt_one)

include adj lt in
lemma faceCuts : HasCuts (show (box.{v} j k 0 : SSet) ⟶ Core.flags j k from (box j k 0).ι) := by
  intro m z
  let s := z.val.down.val
  let h := z.val.down.property
  obtain ⟨r,l,b,v|⟨e,v⟩⟩ := z.property
  · exact ⟨⟨r,v,⟨k,ne_of_gt ((zero_lt adj).trans lt),fun _ w => b.not_ge w.2.2⟩,
      ⟨j,ne_of_gt (zero_lt adj),fun _ w => l.not_ge w.2.1⟩⟩⟩
  · exact ⟨atStart h ⟨r,e,v⟩⟩

abbrev wall := (show (box.{v} j k 0 : SSet) ⊗ Δ[1] ⟶ Core.flags (0 : Index n) k from
  ((box j k 0).ι ▷ _) ≫ C.hom)

include adj lt coord in
lemma wallCuts : HasCuts (wall C) := by
  intro m z
  let s := z.1.val
  have e := coord m s z.2
  obtain ⟨r,l,b,v|⟨d,v⟩⟩ := z.1.property
  · refine ⟨⟨r,?_,⟨k,ne_of_gt ((zero_lt adj).trans lt),fun _ w => b.not_ge w.2.2⟩,
      ⟨j,ne_of_gt (zero_lt adj),fun _ w => l.not_ge w.2.1⟩⟩⟩
    intro x
    change r ∈ (C.hom.app _ (s,z.2)).down.val x
    rw [e]
    exact Or.inr ⟨v x,Or.inl l.ne'⟩
  · refine ⟨atStart ((wall C).app _ z).down.property ⟨r,d,?_⟩⟩
    intro x
    change r ∉ (C.hom.app _ (s,z.2)).down.val x
    rw [e]
    exact fun h => h.elim d (fun w => v x w.1)

include adj coord in
lemma floorCuts : HasCuts (ι₀ ≫ C.hom) := by
  intro m z
  refine ⟨atStart ((ι₀ ≫ C.hom).app _ z).down.property ⟨j,(zero_lt adj).ne',?_⟩⟩
  intro x
  change j ∉ (C.hom.app _ (z,stdSimplex.const 1 0 _)).down.val x
  rw [coord]
  rintro (e|⟨_,e|e⟩)
  · exact (zero_lt adj).ne' e
  · exact e rfl
  · exact (show (0 : Fin 2) ≠ 1 by decide) e

variable {s r : Flag n m}

def short (j : Index n) : Flag n m := fun _ => {0,j}

lemma shortOk (j : Index n) : Admissible 0 j (short (m := m) j) := by
  refine ⟨monotone_const,fun t => ⟨Or.inl rfl,Or.inr rfl,?_⟩⟩
  rintro x (rfl|h)
  · exact ⟨le_rfl,Fin.zero_le _⟩
  · exact ⟨Fin.zero_le _,le_of_eq (show x = j from h)⟩

include adj lt in
lemma shortVis : Visible 0 (short (n := n) (m := m) j) :=
  ⟨k,((zero_lt adj).trans lt).ne',fun _ v =>
    v.elim ((zero_lt adj).trans lt).ne' lt.ne'⟩

/- When the bit is one the two boundary rows differ by the action of 01.
A cut of the right row may be invisible as a face of the full horn. -/
include adj lt in
lemma tipCut (h : Admissible j k s) (g : Admissible 0 k r)
    (union : ∀ z, r z = insert 0 (s z)) (d : Cut 0 j k s) (c : Cut 0 0 k r) u x :
    F.cutAction g c u x = F.cutAction h d u
      (F.act _ _ _ _ (shortOk j) (shortVis adj lt) u x) := by
  have jd := ((h.2 0).2.2 (d.mem 0)).1
  have pos := (zero_lt adj).trans_le jd
  have right : part r d.j k = part s d.j k := by
    funext z
    ext y
    simp only [part,union,Set.mem_inter_iff,Set.mem_insert_iff,Set.mem_Icc]
    exact ⟨fun w => ⟨w.1.resolve_left (fun e => pos.not_ge (w.2.1.trans_eq e)),w.2⟩,
      fun w => ⟨Or.inr w.1,w.2⟩⟩
  have left : ∀ z, part r 0 d.j z = short j z ∪ part s j d.j z := by
    intro z
    ext y
    simp only [part,union,short,Set.mem_inter_iff,Set.mem_insert_iff,Set.mem_Icc,
      Set.mem_union,Set.mem_singleton_iff]
    constructor
    · rintro ⟨e|w,_,l⟩
      · exact Or.inl (Or.inl e)
      · exact Or.inr ⟨w,((h.2 z).2.2 w).1,l⟩
    · rintro ((rfl|rfl)|w)
      · exact ⟨Or.inl rfl,le_rfl,pos.le⟩
      · exact ⟨Or.inr (h.2 z).1,Fin.zero_le _,jd⟩
      · exact ⟨Or.inr w.1,Fin.zero_le _,w.2.2⟩
  have vl : Visible 0 (part r 0 d.j) := by
    obtain ⟨y,hy,miss⟩ := d.left
    refine ⟨y,hy,fun z w => ?_⟩
    rw [left] at w
    exact w.elim (fun v => v.elim hy (fun eq => miss z (by
      rw [show y = j from eq]; exact ⟨(h.2 z).1,le_rfl,jd⟩))) (miss z)
  let f : Cut 0 0 k r := ⟨d.j,fun z => by rw [union]; exact Or.inr (d.mem z),
    vl,by rw [right]; exact d.right⟩
  rw [F.changeCut g c f]
  unfold FacesInTime.cutAction
  rw [F.comp _ _ _ _ _ _ _ (shortOk j) (d.lhs h) (f.lhs g)
    (shortVis adj lt) d.left f.left u left]
  have eq : F.act d.j k m _ (f.rhs g) f.right u = F.act d.j k m _ (d.rhs h) d.right u := by
    congr 1
  rw [eq]


abbrev swapTime (U : SSet.{v}) : Δ[1] ⊗ (U ⊗ Δ[1]) ⟶ (U ⊗ Δ[1]) ⊗ Δ[1] :=
  (α_ _ _ _).inv ≫ ((β_ _ _).hom ▷ _)

abbrev rim (j k : Index n) : (Core.flags.{v} j k).Subcomplex := box j k 0

/-- The paired endpoints, expressed in the common coordinates of the horn. -/
structure Joint (C : Long.Cube.{v} (0 : Index n) j k) (R : Fin 2 → EndRow O) where
  edge : (O 0).val ⟶ (O j).val
  prop : Vertex (Mapping (O j).val (O k).val) → Prop
  trivial : Mot.Kan.Trivial (direct (Core.induced (testMap edge prop)))
  b : Fin 2 → (Core.flags j k ⟶ bundle edge prop)
  side : ∀ l m (z : (Core.flags j k).obj (op m)) x,
    act (b l ≫ Long.readAction edge prop) z x = (R l).eval z.down.property x
  top : ∀ l m (z : (Core.flags j k).obj (op m)) (v : Time m) x,
    act (tracePath (b l)) (m := m) (v,z) x =
      (R l).eval (C.hom.app _ (z,v)).down.property x
  first : ∀ m x, (R 0).eval (shortOk (m := m) j) x = edge.app _ x

include adj lt coord in
theorem liftFlags (liftPairs : Long.Expected.extendPairs.{v}) (J : Joint C R)
    (fixed : ∀ m u x, F.act 0 j m _ (shortOk j) (shortVis adj lt) u x =
      (R 0).eval (shortOk j) x) :
    ∃ H : Core.flags j k ⊗ Δ[1] ⟶ bundle J.edge J.prop,
      (∀ l, MotKan.endpoint _ l ≫ H = J.b l) ∧
      (∀ m (z : (rim j k : SSet).obj (op m)) u x (d : Cut 0 j k z.val.down.val),
        act (H ≫ Long.readAction J.edge J.prop) (m := m) (z.val,u) x =
          F.cutAction z.val.down.property d u x) ∧
      (∀ m (z : (rim j k : SSet).obj (op m)) v u x
        (d : Cut 0 0 k (C.hom.app _ (z.val,v)).down.val),
        act (tracePath H) (m := m) (v,z.val,u) x =
          F.cutAction (C.hom.app _ (z.val,v)).down.property d u x) ∧
      ∀ m (z : (Core.flags j k).obj (op m)) u x
        (d : Cut 0 0 k ((ι₀ ≫ C.hom).app _ z).down.val),
        act (H ≫ direct _) (m := m) (z,u) x =
          F.cutAction ((ι₀ ≫ C.hom).app _ z).down.property d u x := by
  have : (O k).val.Quasicategory := (O k).property
  let S := rim.{v} j k
  obtain ⟨a,ha⟩ := cutMap F S.ι (faceCuts adj lt)
  obtain ⟨g,hg⟩ := cutMap F (wall C) (wallCuts adj lt C coord)
  obtain ⟨l,hl⟩ := cutMap F (ι₀ ≫ C.hom) (floorCuts adj C coord)
  let e := swapTime (S : SSet) ≫ g
  have evalE (m) (z : (S : SSet).obj (op m)) (v u : Time.{v} m) x
      (c : Cut 0 0 k (C.hom.app _ (z.val,v)).down.val) :
      act e (m := m) (v,z,u) x = F.cutAction (C.hom.app _ (z.val,v)).down.property c u x := by
    unfold e; erw [actPull]
    exact hg m (z,v) c u x
  have ea (p) : MotKan.endpoint _ p ≫ a = S.ι ≫ J.b p ≫ Long.readAction J.edge J.prop := by
    apply actExt
    intro m z x
    rw [actPull,actPull,J.side]
    let c := (faceCuts adj lt m z).some
    exact (ha m z c _ x).trans (F.atEnd _ c p x)
  have ee (p) : Δ[1] ◁ MotKan.endpoint _ p ≫ e = Δ[1] ◁ S.ι ≫ tracePath (J.b p) := by
    apply actExt
    intro m z x
    rw [actPull,actPull]
    let c := (wallCuts adj lt C coord m (z.2,z.1)).some
    exact (evalE m z.2 z.1 _ x c).trans ((F.atEnd _ c p x).trans (J.top p m z.2.val z.1 x).symm)
  have el (p) : MotKan.endpoint _ p ≫ l = J.b p ≫ direct _ := by
    apply actExt
    intro m z x
    rw [← traceBase,actPull,actPull]
    let c := (floorCuts adj C coord m z).some
    exact (hl m z c _ x).trans ((F.atEnd _ c p x).trans (J.top p m z _ x).symm)
  have base : MappingCore.atEnd 0 _ ≫ e = (S.ι ▷ _) ≫ l := by
    apply actExt
    intro m z x
    rw [actPull,actPull]
    let c := (floorCuts adj C coord m z.1.val).some
    exact (evalE m z.1 _ z.2 x c).trans (hl m z.1.val c z.2 x).symm
  have tip : MappingCore.atEnd 1 _ ≫ e = a ≫ Core.induced ((pre J.edge).app _) := by
    apply actExt
    intro m z x
    rw [actPull,actPre]
    let d := (faceCuts adj lt m z.1).some
    let v := stdSimplex.const.{v} 1 1 (op m)
    let c := (wallCuts adj lt C coord m (z.1,v)).some
    refine (evalE m z.1 v z.2 x c).trans ?_
    refine Eq.trans ?_ (ha m z.1 d z.2 _).symm
    have union (y : Index m) : (C.hom.app _ (z.1.val,v)).down.val y =
        insert 0 (z.1.val.down.val y) := by
      rw [coord]
      simp [show stdSimplex.asOrderHom v y = 1 from rfl]
    rw [tipCut F adj lt z.1.val.down.property _ union d c,fixed,J.first]
    rfl
  obtain ⟨H,ends,h₁,h₂,h₃⟩ := liftSquare liftPairs J.trivial S J.b a e l ea ee el base tip
  refine ⟨H,ends,?_,?_,?_⟩
  · intro m z u x d
    have t := ha m z d u x
    erw [← h₁,actPull] at t
    exact t
  · intro m z v u x d
    have t := evalE m z v u x d
    erw [← h₂,actPull] at t
    exact t
  · intro m z u x d
    rw [h₃]
    exact hl m z d u x


open MotCategoriesQuasi (evaluateFlag)

lemma actEncode (d : U ⟶ SpaceOf A D) (z : U.obj (op m)) :
    act d z = run (Core.family (d.app _ z).val) := by
  have h : SSet.yonedaEquiv.symm (d.app _ z).val =
      SSet.yonedaEquiv.symm z ≫ d ≫ (core _).ι := by
    rw [SSet.yonedaEquiv_symm_comp]
    rfl
  unfold Core.family
  rw [h,uncurry_natural_left]
  funext x
  change _ = (uncurry (d ≫ (core _).ι)).app _ (x,(SSet.yonedaEquiv.symm z).app _
    (stdSimplex.objEquiv.symm (𝟙 m)))
  rw [show (SSet.yonedaEquiv.symm z).app _ (stdSimplex.objEquiv.symm (𝟙 m)) = z from
    SSet.yonedaEquiv.apply_symm_apply z]

lemma pairedEval (X : cell.{v} n) {b : Core.flags j k ⟶ bundle w P}
    (h : Paired X C b) :
    (∀ m (z : (Core.flags.{v} j k).obj (op m)),
      HEq (act (b ≫ Long.readAction w P) z) (evaluateFlag X z.down.property)) ∧
    (∀ m (z : (Core.flags.{v} j k).obj (op m)) (v : Time.{v} m),
      HEq (act (tracePath b) (m := m) (v,z)) (evaluateFlag X (C.hom.app _ (z,v)).down.property)) := by
  obtain ⟨s,t,u,d,e,rd,re,hd,he,_⟩ := h
  subst A B D
  constructor
  · intro m z
    rw [hd]
    change HEq (act d z) _
    rw [actEncode,rd,Core.family_encode]
    rfl
  · intro m z v
    rw [tracePath,he,uncurry_curry]
    change HEq (act ((β_ _ _).hom ≫ C.hom ≫ e) (m := m) (v,z)) _
    erw [actEncode]
    change HEq (run (Core.family (e.app _ (C.hom.app _ (z,v))).val)) _
    rw [re,Core.family_encode]
    rfl

lemma firstEval (X : cell.{v} n) (p : (0 : Index n) ≤ j) (m : SimplexCategory) x :
    evaluateFlag X (shortOk (m := m) j) x =
      (edgeFunctor (X.restrict (line p))).app (op m) x := by
  let f := m.const ⦋0⦌ 0
  let s : Flag n ⦋0⦌ := imageFlag (line p) (fun _ => Set.univ)
  have eq : s ∘ f.toOrderHom = short (m := m) j := by
    funext t
    ext y
    change (∃ a : Fin 2, a ∈ Set.univ ∧ (if a = 0 then (0 : Index n) else j) = y) ↔
      y ∈ ({0,j} : Set _)
    constructor
    · rintro ⟨a,_,rfl⟩
      fin_cases a <;> simp
    · rintro (e|e)
      · exact ⟨0,Set.mem_univ _,e.symm⟩
      · exact ⟨1,Set.mem_univ _,(show y = j from e).symm⟩
  have hs : Admissible 0 j s := admissible_image (line p)
    (i := 0) (j := 1) (s := fun _ => Set.univ) ⟨monotone_const,
    fun _ => ⟨Set.mem_univ _,Set.mem_univ _,fun _ _ => ⟨Fin.zero_le _,Fin.le_last _⟩⟩⟩
  have g : Admissible 0 j (s ∘ f.toOrderHom) := eq.symm ▸ shortOk j
  have t : evaluateFlag X g = evaluateFlag X (shortOk (m := m) j) := by
    unfold evaluateFlag
    congr 2
  rw [← t,evaluateFlag,X.natural _ _ _ _ hs _ f g]
  change (X.act 0 j _ _ hs).app _ (stdSimplex.objEquiv.symm (𝟙 _ ≫ f),x) = _
  rw [Category.id_comp]
  rfl

lemma jointOfPaired {X : Fin 2 → cell.{v} n} (hr : ∀ l, (R l).Represents (X l))
    (p : (0 : Index n) ≤ j) (hw : Monoidal.Realizes ((X 0).restrict (line p)) w)
    (tr : Mot.Kan.Trivial (direct (Core.induced (testMap w P))))
    (b : Fin 2 → (Core.flags j k ⟶ bundle w P))
    (hb : ∀ l, Paired (X l) C (b l)) : Nonempty (Joint C R) := by
  have h₀ := (hr 0).1
  have e := hb 0
  obtain ⟨s,t,u,_⟩ := e
  subst O
  subst A B D
  refine ⟨⟨w,P,tr,b,?_,?_,?_⟩⟩
  · intro l m z x
    exact congrFun (eq_of_heq (((pairedEval C _ (hb l)).1 m z).trans
      ((hr l).2 _ _ _ _ z.down.property).symm)) x
  · intro l m z v x
    exact congrFun (eq_of_heq (((pairedEval C _ (hb l)).2 m z v).trans
      ((hr l).2 _ _ _ _ (C.hom.app _ (z,v)).down.property).symm)) x
  · intro m x
    obtain ⟨s,t,rfl⟩ := hw
    change (R 0).eval (shortOk j) x =
      (𝟙 _ ≫ edgeFunctor ((X 0).restrict (line p)) ≫ 𝟙 _).app _ x
    rw [Category.id_comp,Category.comp_id]
    exact (congrFun (eq_of_heq ((hr 0).2 _ _ _ _ (shortOk (m := m) j))) x).trans
      (firstEval (X 0) p m x)

open Mot.Day Transitions MotYonedaFree.Transport
variable {T : SSet.{v+1}} {F₀ G E : SymmetricMonoidal.{v}} {J : Vertex (strong F₀ G)}
    {b₀ : T ⟶ strong F₀ E}

lemma firstLine {h : T ⟶ Mapping Δ[2] Monoidal.Ambient.{v}}
    (H : Family.{u,v} J b₀ h) (x : base.obj (op n)) (t : n ⟶ ⦋2⦌)
    (z : T.obj (op n)) (p : (0 : Index n) ≤ j)
    (l : line p ≫ t = SimplexCategory.δ 2) {r : ℕ}
    (a : base.map (line p).op x = arityEdge (some : Fin r → Option (Fin r))) :
    (tile h x t z).restrict (line p) =
      Transitions.diagonal (F := F₀) (G := G) J (some : Fin r → Option (Fin r)) := by
  rw [tileFace,l,a]
  let d := (forgetEndpoints _ _).app _ J
  have eq : h ≫ edgeRestriction _ 2 = toUnit T ≫ SSet.const (X := 𝟙_ SSet) d := H.1
  have e := congrArg (fun f => uncurry (uncurry f)) eq
  dsimp only [edgeRestriction] at e
  rw [uncurry_pre_app,uncurry_natural_left,uncurry_natural_left,uncurry_natural_left] at e
  have w := ConcreteCategory.congr_hom (NatTrans.congr_app e (op ⦋1⦌))
    (show (base ⊗ (Δ[1] ⊗ T)).obj (op ⦋1⦌) from
      (arityEdge (some : Fin r → Option (Fin r)),stdSimplex.objEquiv.symm (𝟙 _),T.map (line p).op z))
  unfold Transitions.diagonal prism unname
  rw [uncurry_natural_left]
  exact w

include adj lt coord in
theorem activeJoint (pairs : Long.Expected.pairedFlags.{u,v})
    (hc : Compatible.{u,v} E)
    {f : value F₀.val 1 ⟶ value G.val 1} (hj : component (F := F₀) (G := G) J f)
    (r : ℕ) (hy : CategoricalEquivalence (Operations.restriction.{u,v} f (value E.val 1) r))
    (x : base.obj (op n)) (t : n ⟶ ⦋2⦌) (z : T.obj (op n))
    (p : (0 : Index n) ≤ j) (q : j ≤ k)
    (l : line p ≫ t = SimplexCategory.δ 2) (m : line q ≫ t = SimplexCategory.δ 0)
    (o : line (p.trans q) ≫ t = SimplexCategory.δ 1)
    (a : base.map (line p).op x = arityEdge (some : Fin r → Option (Fin r)))
    (c : base.map (line q).op x = arityEdge (collapse r))
    (e : base.map (line (p.trans q)).op x = arityEdge (collapse r))
    (h : Fin 2 → (T ⟶ Mapping Δ[2] Monoidal.Ambient.{v}))
    (hh : ∀ i, Family.{u,v} J b₀ (h i))
    (hr : ∀ i, (R i).Represents (tile (h i) x t z)) :
    Nonempty (Joint C R) := by
  obtain ⟨w,hw,tr,all⟩ := pairs hc hj r hy x t z p q l m o a c e adj.symm lt C coord
  choose g hg using fun i => all _ (hh i)
  apply jointOfPaired C hr p _ tr g hg
  rw [firstLine (hh 0) x t z p l a]
  exact hw

abbrev Row (O : Index n → InfinityCategory.{v}) (a b : Index n) :=
  Core.flags a b ⊗ Δ[1] ⟶ SpaceOf (O a).val (O b).val

def Matches (L : Row O a b) : Prop :=
  (∀ m (z : (Core.flags.{v} a b).obj (op m)) u x (c : Cut 0 a b z.down.val),
    act L (m := m) (z,u) x = F.cutAction z.down.property c u x) ∧
  (∀ l m (z : (Core.flags.{v} a b).obj (op m)) x,
    act L (m := m) (z,stdSimplex.const 1 l _) x = (R l).eval z.down.property x)

include adj coord in

lemma classify (z : (Core.flags.{v} j k).obj (op m)) (v : Time.{v} m)
    (last : k = Fin.last n.len) (c : Cut 0 0 k (C.hom.app _ (z,v)).down.val) :
    z ∈ (rim j k).obj (op m) ∨ v = stdSimplex.const 1 0 _ := by
  have miss (y : Index n) (hy : y ≠ 0)
      (e : ∀ x, y ∉ (C.hom.app _ (z,v)).down.val x) :
      z ∈ (rim j k).obj (op m) ∨ v = stdSimplex.const 1 0 _ := by
    by_cases hj : j = y
    · subst y
      right
      apply stdSimplex.ext
      intro x
      change stdSimplex.asOrderHom v x = 0
      have h : stdSimplex.asOrderHom v x ≠ 1 := by
        intro hv
        apply e x
        rw [coord]
        exact Or.inr ⟨(z.down.property.2 x).1,Or.inr hv⟩
      exact (show ∀ a : Fin 2, a ≠ 1 → a = 0 by decide) _ h
    have jy : j < y := by
      have hy' := Fin.pos_of_ne_zero hy
      exact lt_of_le_of_ne (Fin.le_def.mpr (adj.trans_le (show 1 ≤ y.val from hy'))) hj
    have hz (x) : y ∉ z.down.val x := by
      intro h
      apply e x
      rw [coord]
      exact Or.inr ⟨h,Or.inl (Ne.symm hj)⟩
    have yk : y < k := by
      have l := (z.down.property.2 0).2.1
      by_contra! notlt
      have hk : k ≤ y := notlt
      have y_le : y ≤ k := last.symm ▸ Fin.le_last _
      exact hz 0 (le_antisymm y_le hk ▸ l)
    exact Or.inl ⟨y,jy,yk,Or.inr ⟨hy,hz⟩⟩
  by_cases l : c.j ≤ j
  · obtain ⟨y,hy,e⟩ := c.right
    apply miss y hy
    intro x h
    have jy : j ≤ y := by
      have hy' := Fin.pos_of_ne_zero hy
      exact Fin.le_def.mpr (adj.trans_le (show 1 ≤ y.val from hy'))
    exact e x ⟨h,l.trans jy,(((C.hom.app _ (z,v)).down.property.2 x).2.2 h).2⟩
  by_cases d : c.j = k
  · obtain ⟨y,hy,e⟩ := c.left
    apply miss y hy
    intro x h
    exact e x ⟨h,by rw [d]; exact ((C.hom.app _ (z,v)).down.property.2 x).2.2 h⟩
  have h : c.j ≤ k := (((C.hom.app _ (z,v)).down.property.2 0).2.2 (c.mem 0)).2
  refine Or.inl ⟨c.j,lt_of_not_ge l,lt_of_le_of_ne h d,Or.inl ?_⟩
  intro x
  have u := c.mem x
  rw [coord] at u
  exact (u.resolve_left (fun e => l (e.trans_le (Fin.zero_le _)))).1

include adj in
lemma cutRim (last : k = Fin.last n.len) (z : (Core.flags.{v} j k).obj (op m))
    (c : Cut 0 j k z.down.val) : z ∈ (rim j k).obj (op m) := by
  have visible (e : Visible 0 z.down.val) : z ∈ (rim j k).obj (op m) := by
    obtain ⟨y,hy,h⟩ := e
    have jy : j ≤ y := Fin.le_def.mpr (adj.trans_le (show 1 ≤ y.val from Fin.pos_of_ne_zero hy))
    have yk : y ≤ k := last.symm ▸ Fin.le_last _
    exact ⟨y,lt_of_le_of_ne jy (fun e => h 0 (e ▸ (z.down.property.2 0).1)),
      lt_of_le_of_ne yk (fun e => h 0 (e.symm ▸ (z.down.property.2 0).2.1)),Or.inr ⟨hy,h⟩⟩
  have full : part z.down.val j k = z.down.val :=
    funext fun t => Set.inter_eq_self_of_subset_left (z.down.property.2 t).2.2
  obtain ⟨l,r⟩ := (z.down.property.2 0).2.2 (c.mem 0)
  rcases l.eq_or_lt with e|l
  · exact visible (by simpa only [← e,full] using c.right)
  rcases r.eq_or_lt with e|r
  · exact visible (by simpa only [e,full] using c.left)
  exact ⟨c.j,l,r,Or.inl c.mem⟩

def unroll (H : Δ[1] ⊗ (Core.flags j k ⊗ Δ[1]) ⟶ SpaceOf A D) :
    Core.flags 0 k ⊗ Δ[1] ⟶ SpaceOf A D :=
  (C.inv ▷ _) ≫ ((β_ _ _).hom ▷ _) ≫ (α_ _ _ _).hom ≫ H

lemma unrollAct (H : Δ[1] ⊗ (Core.flags j k ⊗ Δ[1]) ⟶ SpaceOf A D)
    (z : (Core.flags j k).obj (op m)) v u x :
    act (unroll C H) (m := m) (C.hom.app _ (z,v),u) x = act H (m := m) (v,z,u) x := by
  have eq : C.inv.app (op m) (C.hom.app _ (z,v)) = (z,v) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app C.hom_inv_id _) _
  unfold unroll
  erw [actPull,actPull,actPull]
  change act H (m := m) ((C.inv.app _ (C.hom.app _ (z,v))).2,
    (C.inv.app _ (C.hom.app _ (z,v))).1,u) x = _
  erw [eq]

def Linked (L : Row O 0 k) (M : Row O j k) : Prop :=
  ∀ m (s : Flag n m) (h : Admissible j k s) (r : Flag n m) (g : Admissible 0 k r),
    (∀ t, r t = insert 0 (s t)) → ∀ u x,
      act L (m := m) (⟨⟨r,g⟩⟩,u) x =
        act M (m := m) (⟨⟨s,h⟩⟩,u) ((R 0).eval (shortOk j) x)

lemma tipApply (H : U ⊗ Δ[1] ⟶ bundle w P) (z : U.obj (op m)) (u : Time.{v} m) x :
    act (tracePath H) (m := m) (stdSimplex.const 1 1 _,z,u) x =
      act (H ≫ Long.readAction w P) (m := m) (z,u) (w.app _ x) := by
  let y : (U ⊗ Δ[1]).obj (op m) := (z,u)
  have e := congrArg (fun p => act p y x) (traceTip H)
  rw [actPull,← Category.assoc,actPre] at e
  exact e

include adj lt coord in
lemma pairRows (last : k = Fin.last n.len) (liftPairs : Long.Expected.extendPairs.{v})
    (J : Joint C R)
    (fixed : ∀ m u x, F.act 0 j m _ (shortOk j) (shortVis adj lt) u x =
      (R 0).eval (shortOk j) x) :
    ∃ (L : Row O 0 k) (M : Row O j k), Matches F L ∧ Matches F M ∧ Linked (R := R) L M := by
  obtain ⟨H,ends,side,top,floor⟩ := liftFlags F adj lt C coord liftPairs J fixed
  let L := unroll C (tracePath H)
  let M := H ≫ Long.readAction J.edge J.prop
  have surj (m) (z : (Core.flags.{v} (0 : Index n) k).obj (op m)) :
      ∃ (s : (Core.flags j k).obj (op m)) (v : Time.{v} m), z = C.hom.app _ (s,v) :=
    ⟨(C.inv.app _ z).1,(C.inv.app _ z).2,
      (congrArg (fun f : Core.flags.{v} (0 : Index n) k ⟶ Core.flags 0 k => f.app (op m) z) C.inv_hom_id).symm⟩
  refine ⟨L,M,⟨?_,?_⟩,⟨?_,?_⟩,?_⟩
  · intro m z u x d
    obtain ⟨s,v,rfl⟩ := surj m z
    unfold L
    erw [unrollAct]
    rcases classify adj C coord s v last d with h|rfl
    · exact top m ⟨s,h⟩ v u x d
    · have e := floor m s u x d
      erw [← traceBase,actPull] at e
      exact e
  · intro l m z x
    obtain ⟨s,v,rfl⟩ := surj m z
    unfold L
    erw [unrollAct]
    have e := J.top l m s v x
    erw [← ends l,tracePull,actPull] at e
    exact e
  · intro m z u x d
    exact side m ⟨z,cutRim adj last z d⟩ u x d
  · intro l m z x
    have e := J.side l m z x
    rw [← ends l,Category.assoc,actPull] at e
    exact e
  · intro m s h r g eq u x
    let z : (Core.flags.{v} j k).obj (op m) := ⟨⟨s,h⟩⟩
    let v := stdSimplex.const.{v} 1 1 (op m)
    have e : (show (Core.flags.{v} 0 k).obj (op m) from ⟨⟨r,g⟩⟩) = C.hom.app _ (z,v) := by
      apply ULift.ext
      apply Subtype.ext
      funext t
      change r t = _
      rw [eq,coord]
      simp [show stdSimplex.asOrderHom v t = 1 from rfl]
      rfl
    unfold L
    refine (congrArg (fun q : (Core.flags.{v} 0 k).obj (op m) => act (unroll C (tracePath H)) (m := m) (q,u) x) e).trans ?_
    exact (unrollAct C (tracePath H) z v u x).trans (by
      rw [J.first]
      exact tipApply H z u x)

open Interpolation FacesInTime

include adj lt in
lemma visibleShort (last : k = Fin.last n.len) (h : Admissible a b s)
    (miss : b ≠ k ∨ j < a) : Visible 0 s := by
  rcases miss with h'|l
  · exact ⟨k,((zero_lt adj).trans lt).ne',fun z e =>
      h' (le_antisymm (last.symm ▸ Fin.le_last _) ((h.2 z).2.2 e).2)⟩
  · exact ⟨j,(zero_lt adj).ne',fun z e => l.not_ge ((h.2 z).2.2 e).1⟩

include adj lt in
lemma rows (last : k = Fin.last n.len) (L : Row O 0 k) (M : Row O j k)
    (hl : Matches F L) (hm : Matches F M) (link : Linked (R := R) L M) :
    ∃ f : Actions O, (∀ a b, Matches F (f a b)) ∧ Linked (R := R) (f 0 k) (f j k) := by
  have each (a b : Index n) :
      ∃ q : Row O a b, Matches F q ∧ (a = 0 → b = k → HEq q L) ∧
        (a = j → b = k → HEq q M) := by
    by_cases z : b = k ∧ a = 0
    · obtain ⟨rfl,rfl⟩ := z
      exact ⟨L,hl,fun _ _ => HEq.rfl,fun e => ((zero_lt adj).ne e).elim⟩
    by_cases y : b = k ∧ a = j
    · obtain ⟨rfl,rfl⟩ := y
      exact ⟨M,hm,fun e => ((zero_lt adj).ne' e).elim,fun _ _ => HEq.rfl⟩
    have miss : b ≠ k ∨ j < a := by
      by_cases e : b = k
      · have l := Fin.pos_of_ne_zero (show a ≠ 0 from fun h => z ⟨e,h⟩)
        exact Or.inr (lt_of_le_of_ne (Fin.le_def.mpr
          (adj.trans_le (show 1 ≤ a.val from l))) (fun h => y ⟨e,h.symm⟩))
      · exact Or.inl e
    have h : HasCuts (𝟙 (Core.flags.{v} a b)) := fun _ z =>
      ⟨atStart z.down.property (visibleShort adj lt last z.down.property miss)⟩
    obtain ⟨q,hq⟩ := cutMap F _ h
    refine ⟨q,⟨fun m z u x c => hq m z c u x,?_⟩,fun l r => (z ⟨r,l⟩).elim,fun l r => (y ⟨r,l⟩).elim⟩
    intro l m z x
    exact (hq m z (h m z).some _ x).trans (F.atEnd _ _ l x)
  choose f hf eq₁ eq₂ using each
  refine ⟨f,hf,?_⟩
  rw [eq_of_heq (eq₁ 0 k rfl rfl),eq_of_heq (eq₂ j k rfl rfl)]
  exact link

abbrev read (f : Actions O) (h : Admissible a b s) u :=
  run (Interpolation.readAction (f a b) h u)

lemma readEq (f : Actions O) (h : Admissible a b s) u :
    read f h u = act (f a b) (m := m) (⟨⟨s,h⟩⟩,clock u) :=
  (actEncode _ _).symm

variable (f : Actions O) (matchRows : ∀ a b, Matches F (f a b))

include matchRows in
lemma readVis (h : Admissible a b s) (v : Visible 0 s) u x :
    read f h u x = F.act _ _ _ _ h v (clock u) x := by
  rw [readEq]
  exact ((matchRows a b).1 m ⟨⟨s,h⟩⟩ _ x (atStart h v)).trans (F.agrees h _ v _ _)

include matchRows adj lt in
lemma unitRows (last : k = Fin.last n.len) : Unital f := by
  intro a m s h u x
  have miss : a ≠ k ∨ j < a := by
    by_cases e : a = k
    · exact Or.inr (e.symm ▸ lt)
    exact Or.inl e
  let v := visibleShort adj lt last h miss
  exact (readVis F f matchRows h v u x).trans (F.unit _ _ _ _ _ _ _)

include matchRows adj lt in
lemma composeRows (last : k = Fin.last n.len)
    (link : Linked (R := R) (f 0 k) (f j k))
    (fixed : ∀ m u x, F.act 0 j m _ (shortOk j) (shortVis adj lt) u x =
      (R 0).eval (shortOk j) x) : Composable f := by
  intro a b c m s t r h g d u e x
  have unit := unitRows F adj lt f matchRows last
  by_cases l : a = b
  · subst b
    have eq : r = t := by
      funext z
      rw [e z,singletonFlag h z,Set.union_eq_self_of_subset_left
        (Set.singleton_subset_iff.mpr (g.2 z).1)]
    subst r
    rw [unit _ _ _ h u]
  by_cases w : b = c
  · subst c
    have eq : r = s := by
      funext z
      rw [e z,singletonFlag g z,Set.union_eq_self_of_subset_right
        (Set.singleton_subset_iff.mpr (h.2 z).2.1)]
    subst r
    rw [unit _ _ _ g u]
  have ab := lt_of_le_of_ne ((h.2 0).2.2 (h.2 0).1).2 l
  have bc := lt_of_le_of_ne ((g.2 0).2.2 (g.2 0).1).2 w
  by_cases special : b = j ∧ c = k
  · obtain ⟨rfl,rfl⟩ := special
    have az : a = 0 := Fin.ext (by have ha : a.val < b.val := ab; change a.val = 0; omega)
    subst a
    have eq : s = short b := by
      funext i
      ext y
      change y ∈ s i ↔ y = 0 ∨ y = b
      constructor
      · intro hy
        have yb := ((h.2 i).2.2 hy).2
        by_cases z : y = 0
        · exact Or.inl z
        have y0 : 1 ≤ y.val := Fin.pos_of_ne_zero z
        exact Or.inr (le_antisymm yb (Fin.le_def.mpr (adj.trans_le y0)))
      · rintro (rfl|rfl)
        · exact (h.2 i).1
        · exact (h.2 i).2.1
    subst s
    have eqr (i) : r i = insert 0 (t i) := by
      rw [e]
      ext y
      simp only [short,Set.mem_union,Set.mem_insert_iff,Set.mem_singleton_iff]
      exact ⟨fun z => z.elim (fun w => w.imp_right (fun eq : y = b => eq.symm ▸ (g.2 i).1)) Or.inr,
        fun z => z.imp_left Or.inl⟩
    change read f d u x = read f g u (read f h u x)
    rw [readVis F f matchRows h (shortVis adj lt),fixed,readEq,readEq]
    exact link m t g r d eqr _ x
  obtain ⟨hs,ht⟩ := parts_of_union h g e
  subst s t
  have left := visibleShort adj lt last h (.inl (bc.trans_le (last.symm ▸ Fin.le_last _)).ne)
  have miss : c ≠ k ∨ j < b := by
    by_cases z : c = k
    · exact Or.inr (lt_of_le_of_ne (Fin.le_def.mpr
        (adj.trans_le (show 1 ≤ b.val from (Fin.zero_le a).trans_lt ab)))
        (fun h => special ⟨h.symm,z⟩))
    exact Or.inl z
  have right := visibleShort adj lt last g miss
  let cut : Cut 0 a c r := ⟨b,fun z => ((h.2 z).2.1).1,left,right⟩
  change read f d u x = read f g u (read f h u x)
  rw [readVis F f matchRows h left,readVis F f matchRows g right,readEq]
  exact (matchRows a c).1 m ⟨⟨r,d⟩⟩ _ x cut

lemma recoverAct (X : Track.{v} n) (e : Recovers X f)
    (h : Admissible a b s) u : HEq (readTrack X h u) (read f h u) := by
  obtain ⟨o,hf⟩ := e
  subst O
  have w := eq_of_heq (hf a b m ⟨⟨s,h⟩⟩ (clock u))
  have v := congrArg Core.family w
  rw [Core.family_encode] at v
  exact heq_of_eq (congrArg run v)

include adj lt coord in
theorem fillOuter (last : k = Fin.last n.len)
    (assemble : Interpolation.Expected.assemble.{v})
    (liftPairs : Long.Expected.extendPairs.{v})
    {t : n ⟶ ⦋2⦌} {X : Fin 2 → cell.{v} n}
    (start : t.toOrderHom j < 2) (finish : t.toOrderHom k = 2)
    (B : HornData 0 t X)
    (joint : ∀ R : Fin 2 → EndRow (X 0).ob, (∀ l, (R l).Represents (X l)) →
      Nonempty (Joint C R)) :
    ∃ Y : Track.{v} n, Y.Stable t ∧ (∀ l, Y.atTime l = X l) ∧
      ∀ {l} (p : l ⟶ n) (d : Lands 0 p), Y.restrict p = B.atOp p d := by
  obtain ⟨R,hr⟩ := endRows (O := (X 0).ob) X (by
    intro l
    funext a
    have d : Lands 0 (n.const n a) := by
      by_cases e : a = j
      · exact ⟨k,((zero_lt adj).trans lt).ne',fun _ => e ▸ lt.ne⟩
      · exact ⟨j,(zero_lt adj).ne',fun _ => e⟩
    exact (B.obj d 0 a rfl).trans (B.obj d l a rfl).symm)
  obtain ⟨P,matchP,still⟩ := B.visibleRows hr
  obtain ⟨J⟩ := joint R hr
  have fixed (m) u x : P.act 0 j m _ (shortOk j) (shortVis adj lt) u x =
      (R 0).eval (shortOk j) x := by
    rw [still 0 j (Or.inl start) _ _ _ _ u (stdSimplex.const 1 0 _)]
    exact P.ends _ _ _ _ _ _ _ _
  obtain ⟨L,M,hL,hM,link⟩ := pairRows P adj lt C coord last liftPairs J fixed
  obtain ⟨f,hf,sem⟩ := rows P adj lt last L M hL hM link
  obtain ⟨Y,recov,_⟩ := assemble f (unitRows P adj lt f hf last)
    (composeRows P adj lt f hf last sem fixed)
  have vis : ∀ a b m (s : Flag n m) (h : Admissible a b s) k u,
      HEq (readTrack Y h u) (P.act a b m s h k (clock u)) :=
    fun _ _ _ _ h k u => (recoverAct f Y recov h u).trans
      (heq_of_eq (funext (readVis P f hf h k u)))
  refine ⟨Y,?_,?_,B.ofVisible P matchP Y recov.1 vis⟩
  · intro a b e
    apply stillOfRun
    intro m s h u w
    have miss : b ≠ k ∨ j < a := by
      by_cases eq : b = k
      · subst b
        exact Or.inr (lt_of_not_ge fun ha =>
          (e.resolve_left (by rw [finish]; exact lt_irrefl _))
            ((t.toOrderHom.monotone ha).trans_lt start))
      · exact Or.inl eq
    let v := visibleShort adj lt last h miss
    exact eq_of_heq ((vis _ _ _ _ h v u).trans
      ((heq_of_eq (still _ _ e _ _ _ v _ _)).trans (vis _ _ _ _ h v w).symm))
  · intro l
    apply MotCategoriesQuasi.diagram_ext _ _ (recov.1.trans (hr l).1)
    intro a b m s h
    refine (recoverAct f Y recov h (OrderHom.const _ l)).trans (HEq.trans ?_ ((hr l).2 _ _ _ _ h))
    apply heq_of_eq
    rw [readEq]
    exact funext ((hf a b).2 l m ⟨⟨s,h⟩⟩)


/- Relative lifting for an outer horn with arbitrary internal transitions,
an identity arity edge at the start and total collapse on the tail. -/
include adj lt in
theorem fillActive (last : k = Fin.last n.len)
    (assemble : Interpolation.Expected.assemble.{v})
    (flagCube : Long.Expected.flagCube.{v})
    (pairs : Long.Expected.pairedFlags.{u,v})
    (liftPairs : Long.Expected.extendPairs.{v})
    (hc : Compatible.{u,v} E)
    {f : value F₀.val 1 ⟶ value G.val 1} (hj : component (F := F₀) (G := G) J f)
    (r : ℕ) (hy : CategoricalEquivalence (Operations.restriction.{u,v} f (value E.val 1) r))
    (x : base.obj (op n)) (t : n ⟶ ⦋2⦌) (z : T.obj (op n))
    (p : (0 : Index n) ≤ j) (q : j ≤ k)
    (l : line p ≫ t = SimplexCategory.δ 2) (m : line q ≫ t = SimplexCategory.δ 0)
    (o : line (p.trans q) ≫ t = SimplexCategory.δ 1)
    (a : base.map (line p).op x = arityEdge (some : Fin r → Option (Fin r)))
    (c : base.map (line q).op x = arityEdge (collapse r))
    (e : base.map (line (p.trans q)).op x = arityEdge (collapse r))
    (h : Fin 2 → (T ⟶ Mapping Δ[2] Monoidal.Ambient.{v}))
    (hh : ∀ i, Family.{u,v} J b₀ (h i))
    (B : HornData 0 t (fun i => tile (h i) x t z)) :
    ∃ Y : Track.{v} n, Y.Stable t ∧ (∀ i, Y.atTime i = tile (h i) x t z) ∧
      ∀ {l} (p : l ⟶ n) (d : Lands 0 p), Y.restrict p = B.atOp p d := by
  obtain ⟨C,coord,_⟩ := flagCube 0 j k adj.symm lt
  have start : t.toOrderHom j = 1 := congrArg (fun y => y.toOrderHom 0) m
  have finish : t.toOrderHom k = 2 := congrArg (fun y => y.toOrderHom 1) m
  refine fillOuter adj lt C coord last assemble liftPairs (by rw [start]; decide) finish B ?_
  intro R hr
  exact activeJoint adj lt C coord pairs hc hj r hy x t z p q l m o a c e h hh hr

end GeoVolumeTwo.MotDay.Restriction.Relative.Filling.Outer

namespace GeoVolumeTwo.MotDay.Restriction.Relative.Filling.Gluing
open HomotopicalAlgebra SSet
variable {A B E Z : SSet.{v}} {i : A ⟶ B} {p : E ⟶ Z} {b : B ⟶ Z}
open Mot Mot.Day Interpolation Opposite Transitions Long
variable {n l k : SimplexCategory} {T : SSet.{v+1}}
variable (h : Fin 2 → (T ⟶ Mapping Δ[2] Monoidal.Ambient.{v}))
variable {d : ℕ} {i : Fin (d+1)}

def point (a : l ⟶ ⦋d⦌) (e : Lands i a) : (horn.{v} d i : SSet).obj (op l) :=
  ⟨stdSimplex.objEquiv.symm a, (mem_horn_iff_notMem_range _ _).2 (by
    obtain ⟨j,f,g⟩ := e
    exact ⟨j,f,fun ⟨x,hx⟩ => g x hx⟩)⟩

def lower (x : (domain T) _⦋d⦌) (a : (horn d i : SSet) ⟶ total h)
    (w : a ≫ proj h = (horn d i).ι ≫ SSet.yonedaEquiv.symm x) :
    HornData i (stdSimplex.objEquiv x.1) (endsAt h x) where
  atOp p e := (a.app _ (point p e)).val.2
  natural p e f g := by
    have eq := NatTrans.naturality_apply a f.op (point.{v+1} p e)
    exact congrArg (fun z : Data h _ => z.val.2) eq.symm
  ends p e j := by
    have eq : (a.app _ (point p e)).val.1 = (domain T).map p.op x :=
      congrArg (fun f : (horn d i : SSet) ⟶ domain T => f.app _ (point p e)) w
    exact ((a.app _ (point p e)).property.2 j).trans
      ((congrArg (fun y => endsAt h y j) eq).trans
        (Outer.tileFace (h j) x.2.1 (stdSimplex.objEquiv x.1) x.2.2 p).symm)
  stable p e := by
    have eq : (a.app _ (point p e)).val.1 = (domain T).map p.op x :=
      congrArg (fun f : (horn d i : SSet) ⟶ domain T => f.app _ (point p e)) w
    have st := (a.app _ (point p e)).property.1
    rw [eq] at st
    exact st

lemma hornLift (x : (domain T) _⦋d⦌)
    (H : ∀ B : HornData i (stdSimplex.objEquiv x.1) (endsAt h x),
      ∃ X : Track.{v} ⦋d⦌, X.Stable (stdSimplex.objEquiv x.1) ∧ (∀ j, X.atTime j = endsAt h x j) ∧
        ∀ {l} (p : l ⟶ ⦋d⦌) (e : Lands i p), X.restrict p = B.atOp p e) :
    Ext (horn d i).ι (proj h) (SSet.yonedaEquiv.symm x) := by
  intro a w
  obtain ⟨X,st,en,eq⟩ := H (lower h x a w)
  let z : (total h) _⦋d⦌ := ⟨(x,X),st,en⟩
  refine ⟨SSet.yonedaEquiv.symm z,?_,?_⟩
  · apply NatTrans.ext
    funext m
    apply ConcreteCategory.hom_ext
    rintro ⟨s,hs⟩
    obtain ⟨p,rfl⟩ := stdSimplex.objEquiv.symm.surjective s
    have e : Lands i p := by
      obtain ⟨j,f,g⟩ := (mem_horn_iff_notMem_range _ _).mp hs
      exact ⟨j,f,fun x hx => g ⟨x,hx⟩⟩
    apply Subtype.ext
    apply Prod.ext
    · exact (congrArg (fun f : (horn d i : SSet) ⟶ domain T => f.app m (point p e)) w).symm
    · exact eq p e
  · rfl


lemma lineEq {a b : ⦋1⦌ ⟶ n} (e : a.toOrderHom 0 = b.toOrderHom 0)
    (f : a.toOrderHom 1 = b.toOrderHom 1) : a = b := by
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext i
  fin_cases i
  · exact e
  · exact f

variable {F₀ G E₀ : SymmetricMonoidal.{v}} {J : Vertex (strong F₀ G)}
    {b₀ : T ⟶ strong F₀ E₀}

def still (X : Cell.{v} n) : Track.{v} n where
  ob := X.ob
  act i j m s g _ := X.act i j m s g
  inv i j m s g _ := X.inv i j m s g rfl
  natural i j m s g _ := X.natural i j m s g
  unit i m s g _ := X.unit i m s g (MotMappingCore.LongHom.singletonFlag g)
  comp i j k m s t r a b c _ := X.comp i j k m s t r a b c

variable {U V : SSet.{v+1}}

def stationary (f : V ⟶ domain T)
    (e : ∀ n (x : V.obj (op n)) j, endsAt h (f.app _ x) 0 = endsAt h (f.app _ x) j) :
    V ⟶ total h where
  app m := ↾fun x => ⟨(f.app m x, still (endsAt h (f.app m x) 0)),
    fun _ _ _ _ _ _ _ _ => rfl, e _ x⟩
  naturality a b p := by
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    apply Prod.ext
    · exact f.naturality_apply p x
    · change still (endsAt h (f.app b (V.map p x)) 0) =
        (still (endsAt h (f.app a x) 0)).restrict p.unop
      rw [f.naturality_apply]
      exact congrArg still (Outer.tileFace (h 0) _ _ _ p.unop).symm

abbrev side := horn.{v+1} 2 0

set_option maxHeartbeats 500000 in
lemma onSide (hh : ∀ i, Family.{u,v} J b₀ (h i)) (n : SimplexCategory)
    (x : ((side : SSet.{v+1}) ⊗ (base ⊗ T)).obj (op n)) (j : Fin 2) :
    endsAt h ((side.ι ▷ (base ⊗ T)).app _ x) 0 =
      endsAt h ((side.ι ▷ (base ⊗ T)).app _ x) j := by
  obtain ⟨i,hi,g⟩ := (mem_horn_iff_notMem_range _ _).mp x.1.property
  obtain ⟨s,e⟩ := SimplexCategory.eq_comp_δ_of_not_surjective' (n := 1)
    (stdSimplex.objEquiv x.1.val) i (fun a ha => g ⟨a,ha⟩)
  have w : h 0 ≫ edgeRestriction _ i = h j ≫ edgeRestriction _ i := by
    fin_cases i
    · exact False.elim (hi rfl)
    · exact (hh 0).2.1.trans (hh j).2.1.symm
    · exact (hh 0).1.trans (hh j).1.symm
  have u := congrArg (fun f => uncurry (uncurry f)) w
  dsimp only [edgeRestriction] at u
  rw [uncurry_pre_app,uncurry_pre_app,uncurry_natural_left,uncurry_natural_left] at u
  change tile (h 0) x.2.1 (stdSimplex.objEquiv x.1.val) x.2.2 =
    tile (h j) x.2.1 (stdSimplex.objEquiv x.1.val) x.2.2
  rw [e]
  have z := ConcreteCategory.congr_hom (NatTrans.congr_app u (op n))
    (show (base ⊗ (Δ[1] ⊗ T)).obj (op n) from
      (x.2.1,stdSimplex.objEquiv.symm s,x.2.2))
  exact z

lemma onBase (f : U ⟶ T) (hf : ∀ j, f ≫ h 0 = f ≫ h j) (n : SimplexCategory)
    (x : (Δ[2] ⊗ (base ⊗ U)).obj (op n)) (j : Fin 2) :
    endsAt h ((Δ[2] ◁ (base ◁ f)).app _ x) 0 = endsAt h ((Δ[2] ◁ (base ◁ f)).app _ x) j := by
  have w := congrArg (fun g => uncurry (uncurry g)) (hf j)
  rw [uncurry_natural_left,uncurry_natural_left,uncurry_natural_left,uncurry_natural_left] at w
  have z := ConcreteCategory.congr_hom (NatTrans.congr_app w (op n))
    (show (base ⊗ (Δ[2] ⊗ U)).obj (op n) from (x.2.1,x.1,x.2.2))
  exact z

def motion (s : domain T ⟶ total h) (e : s ≫ proj h = 𝟙 _) : Motion.{v} T where
  track x t z := (s.app _ (stdSimplex.objEquiv.symm t,x,z)).val.2
  stable {n} x t z := by
    let y : (domain T).obj (op n) := (stdSimplex.objEquiv.symm t,x,z)
    have eq : (s.app _ y).val.1 = y := congrArg (fun f : domain T ⟶ domain T => f.app _ y) e
    have st := (s.app _ y).property.1
    rw [eq] at st
    exact st
  natural {n l} x t z a := by
    let y : (domain T).obj (op n) := (stdSimplex.objEquiv.symm t,x,z)
    have eq := NatTrans.naturality_apply s a.op y
    exact congrArg (fun z : Data h l => z.val.2) eq.symm

lemma stillAt (X : Track.{v} n) (e : ∀ i j, X.Still i j) :
    still (X.atTime 0) = X := by
  apply trackEq
  · rfl
  apply heq_of_eq
  funext i j m s g u
  exact e i j m s g _ u

lemma innerSection (hh : ∀ j, Family.{u,v} J b₀ (h j))
    (hi : 0 < i) (hl : i < Fin.last d) (x : (domain T) _⦋d⦌) :
    Ext (horn d i).ι (proj h) (SSet.yonedaEquiv.symm x) := by
  apply hornLift
  intro B
  let t := (stdSimplex.objEquiv x.1).toOrderHom
  by_cases cross : t 0 < 2 ∧ t (Fin.last d) = 2
  · exact B.fill hi hl cross.1 cross.2
  have cond (a b : Fin (d+1)) : t b < 2 ∨ ¬ t a < 2 := by
    by_cases e : t a < 2
    · left
      refine lt_of_le_of_lt (t.monotone (Fin.le_last b)) ?_
      exact lt_of_le_of_ne (Fin.le_last _) fun w =>
        cross ⟨lt_of_le_of_lt (t.monotone (Fin.zero_le a)) e,w⟩
    · exact Or.inr e
  have land : Lands 0 (stdSimplex.objEquiv x.1) := by
    rcases cond 0 (Fin.last d) with low|high
    · exact ⟨2,by decide,fun a => (lt_of_le_of_lt (t.monotone (Fin.le_last a)) low).ne⟩
    · refine ⟨1,by decide,fun a e => high ?_⟩
      exact lt_of_le_of_lt (t.monotone (Fin.zero_le a)) (lt_of_eq_of_lt e (by decide))
  refine ⟨still (endsAt h x 0), fun _ _ _ _ _ _ _ _ => rfl,?_,?_⟩
  · intro j
    have eq := onSide h hh ⦋d⦌ (point _ land,x.2) j
    exact eq
  · intro l p e
    change still ((endsAt h x 0).restrict p) = _
    rw [← B.ends p e 0]
    exact stillAt _ fun a b => B.stable p e a b (cond _ _)

lemma innerProjection (hh : ∀ j, Family.{u,v} J b₀ (h j)) : innerFibrations (proj h) := by
  intro A B f hf
  obtain ⟨i,hi,hl⟩ := hf
  constructor
  intro a b sq
  obtain ⟨x,rfl⟩ := SSet.yonedaEquiv.symm.surjective b
  obtain ⟨d,e,g⟩ := innerSection h hh hi hl x a sq.w
  exact ⟨⟨d,e,g⟩⟩

/-- Pairing two arity simplices across an inner face requires no hypothesis on
their arity transitions. Both prescribed triangle edges remain fixed. -/
lemma innerPrism (hh : ∀ j, Family.{u,v} J b₀ (h j)) (S : V.Subcomplex)
    (e : innerAnodyneExtensions S.ι) (y : V ⟶ base ⊗ T) :
    Ext (side.unionProd S).ι (proj h) (Δ[2] ◁ y) := by
  have : HasLiftingProperty (side.unionProd S).ι (proj h) :=
    innerAnodyneExtensions_unionProd_ι _ _ e _ (innerProjection h hh)
  intro a w
  have sq : CommSq a (side.unionProd S).ι (proj h) (Δ[2] ◁ y) := ⟨w⟩
  exact ⟨sq.lift,sq.fac_left,sq.fac_right⟩


private lemma skipIdentity {C : Type*} [Category C] {X Y Z R : C}
    (a : X ⟶ Y) (b : Y ⟶ Z) (e : Arrow.mk a = Arrow.mk (𝟙 R)) :
    Arrow.mk (a ≫ b) = Arrow.mk b := by
  obtain rfl : X = R := congr(Arrow.leftFunc.obj $e)
  obtain rfl : Y = X := congr(Arrow.rightFunc.obj $e)
  rw [Arrow.mk_inj] at e
  rw [e, Category.id_comp]

lemma collapseComposite (x : base.{v}.obj (op n)) (j : Index n) (r : ℕ)
    (a : base.map (line (Fin.zero_le j)).op x = arityEdge (some : Fin r → Option (Fin r)))
    (b : base.map (line (Fin.le_last j)).op x = arityEdge (collapse r)) :
    base.map (line ((Fin.zero_le j).trans (Fin.le_last j))).op x = arityEdge (collapse r) := by
  refine Eq.trans ?_ b
  apply ComposableArrows.arrowEquiv.injective
  change Arrow.mk (x.map (homOfLE ((Fin.zero_le j).trans (Fin.le_last j)))) =
    Arrow.mk (x.map (homOfLE (Fin.le_last j)))
  refine Eq.trans (congrArg Arrow.mk (x.map_comp (homOfLE (Fin.zero_le j)) (homOfLE (Fin.le_last j)))) ?_
  exact skipIdentity _ _ (R := (⟨r⟩ : PointedArity.{v+1}))
    (congrArg ComposableArrows.arrowEquiv a)

theorem horns_conditional.{u',v'} (liftPairs : Long.Expected.extendPairs.{v'})
    (flagCube : Long.Expected.flagCube.{v'})
    (pairs : Long.Expected.pairedFlags.{u',v'}) : Expected.horns.{u',v'} := by
  intro F G E J f hc hj hy N b h hh
  refine ⟨innerProjection h hh, ?_⟩
  intro d y rel j adj t₀ t₁ _ r a c
  let t := stdSimplex.objEquiv y.1
  have t₂ : t.toOrderHom (Fin.last d) = 2 := by
    obtain ⟨l,e⟩ := rel.2.2.1
    exact le_antisymm (Fin.le_last _) (le_trans (le_of_eq e.symm)
      (t.toOrderHom.monotone (Fin.le_last l)))
  have lt : j < Fin.last d := t.toOrderHom.monotone.reflect_lt
    (show stdSimplex.asOrderHom y.1 j < t.toOrderHom (Fin.last d) by rw [t₁,t₂]; decide)
  apply hornLift
  intro B
  exact Outer.fillActive adj lt rfl (@Interpolation.assemble) flagCube pairs liftPairs
    hc hj r (hy r) y.2.1 t y.2.2 (Fin.zero_le j) (Fin.le_last j)
    (lineEq t₀ t₁) (lineEq t₁ t₂) (lineEq t₀ t₂) a c
    (collapseComposite y.2.1 j r a c) h hh B

end GeoVolumeTwo.MotDay.Restriction.Relative.Filling.Gluing

universe v8_closure_b49265f552da1afe_u0 v8_closure_b49265f552da1afe_u1
theorem _root_.«GeoVolumeTwo».«MotDay».«Restriction».«Relative».«Filling».«Gluing».«horns» : _root_.«GeoVolumeTwo».«MotDay».«Restriction».«Relative».«Filling».«Gluing».«Expected».«horns».{v8_closure_b49265f552da1afe_u0, v8_closure_b49265f552da1afe_u1} :=
  @_root_.«GeoVolumeTwo».«MotDay».«Restriction».«Relative».«Filling».«Gluing».«horns_conditional».{v8_closure_b49265f552da1afe_u0, v8_closure_b49265f552da1afe_u1} (@_root_.«GeoVolumeTwo».«MotDay».«Restriction».«Relative».«Long».«extendPairs».{v8_closure_b49265f552da1afe_u1}) (@_root_.«GeoVolumeTwo».«MotDay».«Restriction».«Relative».«Long».«flagCube».{v8_closure_b49265f552da1afe_u1}) (@_root_.«GeoVolumeTwo».«MotDay».«Restriction».«Relative».«Long».«pairedFlags».{v8_closure_b49265f552da1afe_u0, v8_closure_b49265f552da1afe_u1})
