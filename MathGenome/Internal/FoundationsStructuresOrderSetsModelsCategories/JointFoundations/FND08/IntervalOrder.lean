import Mathlib.Topology.LocallyConstant.Basic
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.IntervalOrder
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.D04_05
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.OrderedOperads
import Mathlib.Data.Fintype.Card

noncomputable section
namespace JointFoundations.FND08
open Specs.JointFoundations.FND08 (IntervalOrders assValue discreteTop intervalComp)
open Filter Topology
universe w
variable {A : Type w} [Finite A]

abbrev intervalOrder (b : LittleCubes 1 A) := Specs.JointFoundations.FND08.intervalOrder b

namespace Intervals

theorem before (b : LittleCubes 1 A) (i j : A) :
    (intervalOrder b).lt i j ↔ (b.val i 0).2 ≤ (b.val j 0).1 := by
  have hi := (b.property.1 i 0).2.1
  have hj := (b.property.1 j 0).2.1
  constructor
  · intro h
    have ne : i ≠ j := by rintro rfl; exact (intervalOrder b).irrefl i h
    change ((b.val i 0).1 + (b.val i 0).2) / 2 <
      ((b.val j 0).1 + (b.val j 0).2) / 2 at h
    by_contra! bad
    have gap : max (b.val i 0).1 (b.val j 0).1 < min (b.val i 0).2 (b.val j 0).2 :=
      max_lt (lt_min hi (by linarith)) (lt_min bad hj)
    obtain ⟨x,hx,hy⟩ := exists_between gap
    apply b.property.2 i j ne (fun _ => x)
    · intro k
      rw [Subsingleton.elim k (0 : Fin 1)]
      exact ⟨(max_lt_iff.mp hx).1, (lt_min_iff.mp hy).1⟩
    · intro k
      rw [Subsingleton.elim k (0 : Fin 1)]
      exact ⟨(max_lt_iff.mp hx).2, (lt_min_iff.mp hy).2⟩
  · intro h
    change ((b.val i 0).1 + (b.val i 0).2) / 2 <
      ((b.val j 0).1 + (b.val j 0).2) / 2
    linarith

theorem cont [TopologicalSpace (IntervalOrders A)] :
    Continuous (intervalOrder (A := A)) := by
  apply continuous_iff_continuousAt.mpr
  intro b
  have c (i : A) : Continuous (fun a : LittleCubes 1 A => (cubeCenters a).val i 0) :=
    (continuous_apply _).comp ((continuous_apply _).comp
      (continuous_subtype_val.comp continuous_cubeCenters))
  have ev : ∀ᶠ a in 𝓝 b, ∀ i j, (intervalOrder b).lt i j → (intervalOrder a).lt i j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j =>
      eventually_all.mpr fun h => ?_
    exact (isOpen_lt (c i) (c j)).eventually_mem h
  exact (continuousAt_const (y := intervalOrder b)).congr
    (ev.mono fun a h => Ordered.Operation.ext _ _ h)

theorem bounds (p q : ℝ × ℝ) (hp : p.1 < p.2)
    (hq : 0 ≤ q.1 ∧ q.1 < q.2 ∧ q.2 ≤ 1) :
    p.1 ≤ (intervalComp p q).1 ∧ (intervalComp p q).2 ≤ p.2 := by
  have m := (affineCoord_strictMono hp).monotone
  constructor
  · simpa [intervalComp, affineCoord, Specs.JointFoundations.FND08.affineCoord] using m hq.1
  · simpa [intervalComp, affineCoord, Specs.JointFoundations.FND08.affineCoord] using m hq.2.2

def morphism : (littleCubesOperad.{w} 1).Hom (discreteTop assValue) where
  color := id
  map b := intervalOrder b
  map_reindex := by intros; rfl
  map_unit := by
    intro z
    symm
    apply Ordered.Operation.ext
    exact fun _ _ h => False.elim h
  map_subst := by
    intro J _ I _ y z x g f
    change LittleCubes 1 J at g
    change ∀ j, LittleCubes 1 (I j) at f
    symm
    apply Ordered.Operation.ext
    rintro _ _ (⟨a,b,h⟩ | ⟨a,b,h⟩)
    · apply (before (cubeSubst g f) _ _).mpr
      exact (bounds _ _ (g.property.1 _ 0).2.1 ((f _).property.1 a 0)).2.trans
        (((before g _ _).mp h).trans (bounds _ _ (g.property.1 _ 0).2.1
          ((f _).property.1 b 0)).1)
    · apply (before (cubeSubst g f) _ _).mpr
      exact (affineCoord_strictMono (g.property.1 _ 0).2.1).monotone
        ((before (f _) a b).mp h)
  continuous_map := by
    intro B _ x z
    let : TopologicalSpace (IntervalOrders B) := ⊥
    exact cont (A := B)

theorem realize (o : IntervalOrders A) : ∃ b : LittleCubes 1 A, intervalOrder b = o := by
  classical
  let := Fintype.ofFinite A
  let pred (i : A) := Finset.univ.filter (fun j => o.lt j i)
  let d : ℝ := Fintype.card A + (2 : ℝ)
  have hd : 0 < d := by unfold d; positivity
  let c (i : A) (_ : Fin 1) := ((pred i).card + (1 : ℝ)) / d
  have mono (i j : A) (h : o.lt i j) : c i 0 < c j 0 := by
    have sub : pred i ⊂ pred j := by
      constructor
      · intro k hk
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, o.trans (Finset.mem_filter.mp hk).2 h⟩
      · intro back
        exact o.irrefl i (Finset.mem_filter.mp
          (back (Finset.mem_filter.mpr ⟨Finset.mem_univ i,h⟩))).2
    exact div_lt_div_of_pos_right (add_lt_add_left
      (Nat.cast_lt.mpr (Finset.card_lt_card sub)) _) hd
  have cfg : (∀ i k, 0 < c i k ∧ c i k < 1) ∧ Function.Injective c := by
    constructor
    · intro i k
      have le : ((pred i).card : ℝ) ≤ Fintype.card A := Nat.cast_le.mpr (Finset.card_le_univ _)
      exact ⟨div_pos (by positivity) hd, (div_lt_one hd).mpr (by unfold d; linarith)⟩
    · intro i j e
      rcases o.tri i j with h | h | h
      · exact ((mono i j h).ne (congrFun e 0)).elim
      · exact h
      · exact ((mono j i h).ne (congrFun e.symm 0)).elim
  let C : CubeConfigurations 1 A := ⟨c,cfg⟩
  refine ⟨CubeDeformation.standard C, ?_⟩
  symm
  apply Ordered.Operation.ext
  intro i j h
  change (cubeCenters (CubeDeformation.standard C)).val i 0 <
    (cubeCenters (CubeDeformation.standard C)).val j 0
  rw [CubeDeformation.centers_standard]
  exact mono i j h

def mix (t : unitInterval) (x y : ℝ) := (1 - (t : ℝ)) * x + (t : ℝ) * y

theorem mix_le (t : unitInterval) {x y u v : ℝ} (hx : x ≤ u) (hy : y ≤ v) :
    mix t x y ≤ mix t u v :=
  add_le_add (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr t.property.2))
    (mul_le_mul_of_nonneg_left hy t.property.1)

theorem mix_lt (t : unitInterval) {x y u v : ℝ} (hx : x < u) (hy : y < v) :
    mix t x y < mix t u v := by
  rcases t.property.1.eq_or_lt with h | h
  · simp [mix, ← h, hx]
  exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hx.le (sub_nonneg.mpr t.property.2))
    (mul_lt_mul_of_pos_left hy h)

def slide (t : unitInterval) (a b : LittleCubes 1 A) (e : intervalOrder a = intervalOrder b) :
    LittleCubes 1 A := by
  let p (i : A) (_ : Fin 1) :=
    (mix t (a.val i 0).1 (b.val i 0).1, mix t (a.val i 0).2 (b.val i 0).2)
  have sep (i j : A) (h : (intervalOrder a).lt i j) : (p i 0).2 ≤ (p j 0).1 :=
    mix_le t ((before a i j).mp h) ((before b i j).mp (e ▸ h))
  refine ⟨p, ?_, ?_⟩
  · intro i k
    obtain ⟨l,m,r⟩ := a.property.1 i 0
    obtain ⟨u,v,w⟩ := b.property.1 i 0
    refine ⟨?_, mix_lt t m v, ?_⟩
    · simpa [p,mix] using mix_le t l u
    · simpa [p,mix] using mix_le t r w
  · intro i j ne x hi hj
    rcases (intervalOrder a).tri i j with h | h | h
    · exact ((hi 0).2.trans_le (sep i j h)).not_ge (hj 0).1.le
    · exact ne h
    · exact ((hj 0).2.trans_le (sep j i h)).not_ge (hi 0).1.le

theorem slide_order (t : unitInterval) (a b : LittleCubes 1 A)
    (e : intervalOrder a = intervalOrder b) : intervalOrder (slide t a b e) = intervalOrder a := by
  symm
  apply Ordered.Operation.ext
  intro i j h
  exact (before _ i j).mpr (mix_le t ((before a i j).mp h) ((before b i j).mp (e ▸ h)))

theorem slide_start (a b : LittleCubes 1 A) (e : intervalOrder a = intervalOrder b) :
    slide 0 a b e = a := by
  apply Subtype.ext
  funext i k
  rw [Subsingleton.elim k (0 : Fin 1)]
  simp [slide, mix]

theorem slide_end (a b : LittleCubes 1 A) (e : intervalOrder a = intervalOrder b) :
    slide 1 a b e = b := by
  apply Subtype.ext
  funext i k
  rw [Subsingleton.elim k (0 : Fin 1)]
  simp [slide, mix]

theorem slide_cont {X : Type*} [TopologicalSpace X] {a b : X → LittleCubes 1 A}
    (ha : Continuous a) (hb : Continuous b) (e : ∀ x, intervalOrder (a x) = intervalOrder (b x)) :
    Continuous (fun p : unitInterval × X => slide p.1 (a p.2) (b p.2) (e p.2)) := by
  apply Continuous.subtype_mk
  refine continuous_pi fun i => continuous_pi fun k => ?_
  have coord {f : X → LittleCubes 1 A} (hf : Continuous f) :
      Continuous (fun p : unitInterval × X => (f p.2).val i 0) :=
    (continuous_apply _).comp ((continuous_apply _).comp
      (continuous_subtype_val.comp (hf.comp continuous_snd)))
  have ht : Continuous (fun p : unitInterval × X => (p.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hs : Continuous (fun p : unitInterval × X => 1 - (p.1 : ℝ)) := continuous_const.sub ht
  exact ((hs.mul (coord ha).fst).add (ht.mul (coord hb).fst)).prodMk
    ((hs.mul (coord ha).snd).add (ht.mul (coord hb).snd))

end Intervals
open Intervals

theorem intervalOrderMorphism : Specs.JointFoundations.FND08.intervalOrderMorphismType.{w} :=
  ⟨morphism, by intros; rfl⟩

theorem intervalOrderFiber : Specs.JointFoundations.FND08.intervalOrderFiberType.{w} := by
  intro B _ o
  obtain ⟨b,hb⟩ := realize o
  let X := {a : LittleCubes 1 B // intervalOrder a = o}
  have e (a : X) : intervalOrder a.val = intervalOrder b := a.property.trans hb.symm
  apply (contractible_iff_id_nullhomotopic X).mpr
  refine ⟨⟨b,hb⟩, ⟨{
    toFun := fun p => ⟨slide p.1 p.2.val b (e p.2),
      (slide_order _ _ _ _).trans p.2.property⟩
    continuous_toFun := ?_
    map_zero_left := fun a => Subtype.ext (slide_start a.val b (e a))
    map_one_left := fun a => Subtype.ext (slide_end a.val b (e a))
  }⟩⟩
  exact (slide_cont (a := fun a : X => a.val) (b := fun _ => b)
    continuous_subtype_val continuous_const e).subtype_mk _

theorem intervalOrderEquiv : Specs.JointFoundations.FND08.intervalOrderEquivType.{w} := by
  intro B _
  let : TopologicalSpace (IntervalOrders B) := ⊥
  have : DiscreteTopology (IntervalOrders B) := discreteTopology_bot _
  choose s hs using (realize (A := B))
  have cs : Continuous s := continuous_of_discreteTopology
  refine ⟨{
    toFun := ⟨intervalOrder, cont⟩
    invFun := ⟨s,cs⟩
    left_inv := ?_
    right_inv := ?_
  }, fun _ => rfl⟩
  · exact ⟨{
      toFun := fun p => slide p.1 (s (intervalOrder p.2)) p.2 (hs _)
      continuous_toFun := slide_cont (cs.comp cont) continuous_id (fun a => hs (intervalOrder a))
      map_zero_left := fun a => slide_start _ a (hs _)
      map_one_left := fun a => slide_end _ a (hs _)
    }⟩
  · have he : (ContinuousMap.mk intervalOrder (cont (A := B))).comp ⟨s,cs⟩ =
        ContinuousMap.id (IntervalOrders B) := ContinuousMap.ext hs
    rw [he]

theorem intervalOrderEmpty : Specs.JointFoundations.FND08.intervalOrderEmptyType.{w} := by
  intro B _ _
  obtain ⟨u⟩ := assNullary B
  obtain ⟨b,_⟩ := realize (A := B) u.default
  exact ⟨⟨⟨⟨b⟩, fun a => Subtype.ext (funext fun i => isEmptyElim i)⟩⟩, ⟨u⟩⟩

theorem Intervals.slide_fixed (t : unitInterval) (a b : LittleCubes 1 A)
    (e : intervalOrder a = intervalOrder b) (h : a = b) : slide t a b e = a := by
  subst b
  apply Subtype.ext
  funext i k
  rw [Subsingleton.elim k (0 : Fin 1)]
  apply Prod.ext <;> dsimp [slide,mix] <;> ring

theorem intervalOrderWeak : Specs.JointFoundations.FND08.intervalOrderWeakType.{w} := by
  classical
  intro B _
  let : TopologicalSpace (IntervalOrders B) := ⊥
  have : DiscreteTopology (IntervalOrders B) := discreteTopology_bot _
  refine ⟨cont, ?_⟩
  intro x n
  let f : C(LittleCubes 1 B, IntervalOrders B) := ⟨intervalOrder,cont⟩
  constructor
  · intro u v
    refine Quotient.inductionOn₂ u v ?_
    intro a b h
    let post (p : GenLoop (Fin n) (LittleCubes 1 B) x) : GenLoop (Fin n) (IntervalOrders B) (f x) :=
      ⟨f.comp p.val, fun y hy => congrArg f (p.property y hy)⟩
    have rel : GenLoop.Homotopic (post a) (post b) := Quotient.exact h
    obtain ⟨H⟩ := rel
    have e (y : Fin n → unitInterval) : intervalOrder (a.val y) = intervalOrder (b.val y) := by
      have hc : Continuous (fun t : unitInterval => H (t,y)) :=
        H.continuous.comp (continuous_id.prodMk continuous_const)
      exact (H.apply_zero y).symm.trans
        ((((IsLocallyConstant.iff_continuous _).mpr hc).apply_eq_of_preconnectedSpace 0 1).trans
          (H.apply_one y))
    apply Quotient.sound
    change GenLoop.Homotopic a b
    exact ⟨{
      toFun := fun p => slide p.1 (a.val p.2) (b.val p.2) (e p.2)
      continuous_toFun := slide_cont a.val.continuous b.val.continuous e
      map_zero_left := fun y => slide_start _ _ (e y)
      map_one_left := fun y => slide_end _ _ (e y)
      prop' := fun t y hy => slide_fixed t _ _ (e y)
        ((a.property y hy).trans (b.property y hy).symm)
    }⟩
  · intro u
    refine Quotient.inductionOn u ?_
    intro p
    choose s hs using (realize (A := B))
    let g : C(IntervalOrders B, LittleCubes 1 B) :=
      ⟨fun o => if o = f x then x else s o, continuous_of_discreteTopology⟩
    have hg (o) : f (g o) = o := by
      change f (if o = f x then x else s o) = o
      split
      · exact Eq.symm (by assumption)
      · exact hs o
    have gx : g (f x) = x := ite_eq_left rfl
    let q : GenLoop (Fin n) (LittleCubes 1 B) x :=
      ⟨g.comp p.val, fun y hy => (congrArg g (p.property y hy)).trans gx⟩
    refine ⟨Quotient.mk _ q, ?_⟩
    apply congrArg (Quotient.mk (GenLoop.Homotopic.setoid (Fin n) (f x)))
    exact Subtype.ext (ContinuousMap.ext fun y => hg (p.val y))

end JointFoundations.FND08
