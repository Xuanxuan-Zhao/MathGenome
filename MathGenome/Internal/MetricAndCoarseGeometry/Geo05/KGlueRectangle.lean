import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KSeam
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KGlueRectangle
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Function Metric Set
open Geo05.Specs (RectanglePlane rectangleBox EuclideanSquare squareEdge)

namespace Geo05

private def point (x y : ℝ) : RectanglePlane :=
  WithLp.toLp 2 ![x, y]

@[simp] private theorem point_zero (x y : ℝ) : point x y 0 = x := rfl
@[simp] private theorem point_one (x y : ℝ) : point x y 1 = y := rfl

private theorem plane_ext {p q : RectanglePlane} (h₀ : p 0 = q 0) (h₁ : p 1 = q 1) :
    p = q := by
  ext i
  fin_cases i
  · exact h₀
  · exact h₁

private def other (i : Fin 2) : Fin 2 := if i = 0 then 1 else 0

private def orientedPoint (i : Fin 2) (x y : ℝ) : RectanglePlane :=
  if i = 0 then point y x else point x y

@[simp] private theorem orientedPoint_along (i : Fin 2) (x y : ℝ) :
    orientedPoint i x y (other i) = x := by
  fin_cases i <;> rfl

@[simp] private theorem orientedPoint_across (i : Fin 2) (x y : ℝ) :
    orientedPoint i x y i = y := by
  fin_cases i <;> rfl

private theorem oriented_ext (i : Fin 2) {p q : RectanglePlane}
    (hx : p (other i) = q (other i)) (hy : p i = q i) : p = q := by
  fin_cases i
  · exact plane_ext hy hx
  · exact plane_ext hx hy

private theorem square_along {l : ℝ} (p : EuclideanSquare l) (i : Fin 2) :
    p.val (other i) ∈ Icc 0 l := by
  fin_cases i
  · exact p.property.2
  · exact p.property.1

private theorem square_across {l : ℝ} (p : EuclideanSquare l) (i : Fin 2) :
    p.val i ∈ Icc 0 l := by
  fin_cases i
  · exact p.property.1
  · exact p.property.2

private def squarePoint {l : ℝ} (i : Fin 2) (x y : Icc (0 : ℝ) l) : EuclideanSquare l :=
  ⟨orientedPoint i x y, by
    fin_cases i
    · exact ⟨y.property, x.property⟩
    · exact ⟨x.property, y.property⟩⟩

private theorem plane_dist_sq (i : Fin 2) (p q : RectanglePlane) :
    dist p q ^ 2 = (p (other i) - q (other i)) ^ 2 + (p i - q i) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]
  fin_cases i
  · exact add_comm _ _
  · rfl

private def edgePoint {l : ℝ} (hl : 0 ≤ l) (i : Fin 2) (u : Bool)
    (t : Icc (0 : ℝ) l) : squareEdge l i u :=
  ⟨squarePoint i t ⟨if u then l else 0, by cases u <;> simp [hl]⟩,
    orientedPoint_across _ _ _⟩

private def edgeChart {l : ℝ} (hl : 0 ≤ l) (i : Fin 2) (u : Bool) :
    squareEdge l i u ≃ᵢ Icc (0 : ℝ) l where
  toFun p := ⟨p.val.val (other i), square_along p.val i⟩
  invFun := edgePoint hl i u
  left_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    apply oriented_ext i
    · exact orientedPoint_along _ _ _
    · exact (orientedPoint_across _ _ _).trans p.property.symm
  right_inv t := Subtype.ext (orientedPoint_along _ _ _)
  isometry_toFun := Isometry.of_dist_eq fun p q => by
    change dist (p.val.val (other i)) (q.val.val (other i)) = dist p.val.val q.val.val
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [plane_dist_sq i, Real.dist_eq, sq_abs]
    have hp := p.property
    have hq := q.property
    change p.val.val i = _ at hp
    change q.val.val i = _ at hq
    rw [hp, hq, sub_self, zero_pow (by decide : 2 ≠ 0), add_zero]

private def reflect (l : ℝ) (b : Bool) (t : ℝ) : ℝ :=
  if b then l - t else t

private theorem reflect_mem {l t : ℝ} (b : Bool) (ht : t ∈ Icc 0 l) :
    reflect l b t ∈ Icc 0 l := by
  cases b
  · exact ht
  · exact ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩

@[simp] private theorem reflect_reflect (l : ℝ) (b : Bool) (t : ℝ) :
    reflect l b (reflect l b t) = t := by cases b <;> simp [reflect]

private theorem reflect_sub_sq (l : ℝ) (b : Bool) (s t : ℝ) :
    (reflect l b s - reflect l b t) ^ 2 = (s - t) ^ 2 := by
  cases b <;> simp [reflect]; ring

private theorem interval_isometry {l : ℝ} (hl : 0 ≤ l)
    (k : Icc (0 : ℝ) l ≃ᵢ Icc (0 : ℝ) l) :
    ∃ b : Bool, ∀ t : Icc (0 : ℝ) l, (k t : ℝ) = reflect l b t := by
  let a : Icc (0 : ℝ) l := ⟨0, le_rfl, hl⟩
  let z : Icc (0 : ℝ) l := ⟨l, hl, le_rfl⟩
  have hends := k.isometry.dist_eq a z
  change dist (k a : ℝ) (k z : ℝ) = dist (0 : ℝ) l at hends
  rw [dist_comm (0 : ℝ) l, Real.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg hl,
    abs_eq hl] at hends
  have ha := (k a).property
  have hz := (k z).property
  rcases hends with h | h
  · have he : (k a : ℝ) = l := by linarith [ha.2, hz.1]
    refine ⟨true, fun t => ?_⟩
    have hd := k.isometry.dist_eq a t
    change dist (k a : ℝ) (k t : ℝ) = dist (0 : ℝ) (t : ℝ) at hd
    rw [he, dist_comm (0 : ℝ) _, Real.dist_eq, Real.dist_eq, sub_zero,
      abs_of_nonneg t.property.1,
      abs_of_nonneg (sub_nonneg.mpr (k t).property.2)] at hd
    simp only [reflect, ite_true]
    linarith
  · have he : (k a : ℝ) = 0 := by linarith [ha.1, hz.2]
    refine ⟨false, fun t => ?_⟩
    have hd := k.isometry.dist_eq t a
    change dist (k t : ℝ) (k a : ℝ) = dist (t : ℝ) (0 : ℝ) at hd
    simp only [he, Real.dist_eq, sub_zero, abs_of_nonneg t.property.1,
      abs_of_nonneg (k t).property.1] at hd
    exact hd

private def place {l : ℝ} (i : Fin 2) (u b : Bool) (s : ℝ)
    (p : EuclideanSquare l) : RectanglePlane :=
  point (reflect l b (p.val (other i))) (s * reflect l u (p.val i))

private theorem place_isometry {l s : ℝ} (hs : s ^ 2 = 1)
    (i : Fin 2) (u b : Bool) : Isometry (place (l := l) i u b s) := by
  refine Isometry.of_dist_eq fun p q => (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_
  change dist (place i u b s p) (place i u b s q) ^ 2 = dist p.val q.val ^ 2
  rw [plane_dist_sq 1, plane_dist_sq i p.val q.val]
  simp only [place, show other 1 = 0 from rfl, point_zero, point_one, reflect_sub_sq]
  rw [← mul_sub, mul_pow, hs, one_mul, reflect_sub_sq]

private theorem range_place {l s : ℝ} (hs : s = -1 ∨ s = 1)
    (i : Fin 2) (u b : Bool) :
    range (place (l := l) i u b s) =
      {p | p 0 ∈ Icc 0 l ∧ s * p 1 ∈ Icc 0 l} := by
  have hs' : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  ext p
  constructor
  · rintro ⟨q, rfl⟩
    change reflect l b (q.val (other i)) ∈ Icc 0 l ∧
      s * (s * reflect l u (q.val i)) ∈ Icc 0 l
    rw [← mul_assoc, hs', one_mul]
    exact ⟨reflect_mem b (square_along q i), reflect_mem u (square_across q i)⟩
  · rintro ⟨hx, hy⟩
    refine ⟨squarePoint i ⟨_, reflect_mem b hx⟩ ⟨_, reflect_mem u hy⟩, plane_ext ?_ ?_⟩
    · simp [place, squarePoint]
    · simp [place, squarePoint, ← mul_assoc, hs']

private theorem place_edge {l : ℝ} (hl : 0 ≤ l) (i : Fin 2) (u b : Bool) (s : ℝ)
    (a : squareEdge l i u) :
    place i u b s a.val = point (reflect l b (edgeChart hl i u a)) 0 := by
  have ha : a.val.val i = if u then l else 0 := a.property
  simp only [place, show (edgeChart hl i u a : ℝ) = a.val.val (other i) from rfl, ha]
  cases u <;> simp [reflect]

/-- The segment joining opposite half-planes meets the common horizontal line. -/
private theorem crossing {l : ℝ} {p q : RectanglePlane}
    (hp : p 0 ∈ Icc 0 l) (hq : q 0 ∈ Icc 0 l) (hp' : p 1 ≤ 0) (hq' : 0 ≤ q 1) :
    ∃ t : Icc (0 : ℝ) l, dist p (point t 0) + dist (point t 0) q = dist p q := by
  by_cases h : p 1 = 0
  · have he : point (p 0) 0 = p := plane_ext rfl h.symm
    exact ⟨⟨p 0, hp⟩, by simp [he]⟩
  let a : ℝ := -(p 1) / (q 1 - p 1)
  have hden : 0 < q 1 - p 1 := by
    have := lt_of_le_of_ne hp' h
    linarith
  have ha₀ : 0 ≤ a := div_nonneg (neg_nonneg.mpr hp') hden.le
  have ha₁ : a ≤ 1 := (div_le_one hden).mpr (by linarith)
  have ha : a * (q 1 - p 1) = -(p 1) := div_mul_cancel₀ _ hden.ne'
  let w := AffineMap.lineMap p q a
  have hw (i : Fin 2) : w i = (1 - a) * p i + a * q i := by
    dsimp only [w]
    rw [AffineMap.lineMap_apply_module]
    rfl
  have hw₁ : w 1 = 0 := by rw [hw]; nlinarith only [ha]
  have hw₀ : w 0 ∈ Icc 0 l := by
    rw [hw]
    have hb : 0 ≤ 1 - a := sub_nonneg.mpr ha₁
    refine ⟨add_nonneg (mul_nonneg hb hp.1) (mul_nonneg ha₀ hq.1), ?_⟩
    calc
      _ ≤ (1 - a) * l + a * l :=
        add_le_add (mul_le_mul_of_nonneg_left hp.2 hb) (mul_le_mul_of_nonneg_left hq.2 ha₀)
      _ = l := by ring
  refine ⟨⟨w 0, hw₀⟩, ?_⟩
  have he : point (w 0) 0 = w := plane_ext rfl hw₁.symm
  change dist p (point (w 0) 0) + dist (point (w 0) 0) q = _
  rw [he]
  dsimp only [w]
  rw [dist_left_lineMap, dist_lineMap_right, Real.norm_of_nonneg ha₀,
    Real.norm_of_nonneg (sub_nonneg.mpr ha₁)]
  ring

private theorem glueToRectangle
    {A X Y : Type*} [MetricSpace A] [MetricSpace X] [MetricSpace Y] [Nonempty A]
    {i : A → X} {j : A → Y} (hi : Isometry i) (hj : Isometry j)
    {l : ℝ} (f : X → rectangleBox l (-l) l) (g : Y → rectangleBox l (-l) l)
    (hf : Isometry f) (hg : Isometry g)
    (he : ∀ a, f (i a) = g (j a))
    (hc : ∀ x y, ∃ a, dist (f x) (f (i a)) + dist (f (i a)) (g y) = dist (f x) (g y))
    (hs : range f ∪ range g = univ) :
    Nonempty (GlueSpace hi hj ≃ᵢ rectangleBox l (-l) l) := by
  have hcross (x : X) (y : Y) :
      dist (f x) (g y) = dist (toGlueL hi hj x) (toGlueR hi hj y) := by
    rw [dist_toGlueL_toGlueR hi hj]
    apply le_antisymm
    · apply le_ciInf
      intro a
      rw [← hf.dist_eq, ← hg.dist_eq, ← he, dist_comm (g y)]
      exact dist_triangle _ _ _
    · obtain ⟨a, ha⟩ := hc x y
      rw [← ha, he a, dist_comm _ (g y), hg.dist_eq, ← he a, hf.dist_eq]
      apply ciInf_le
      exact ⟨0, forall_mem_range.mpr fun b => add_nonneg dist_nonneg dist_nonneg⟩
  let q : X ⊕ Y → GlueSpace hi hj := Sum.elim (toGlueL hi hj) (toGlueR hi hj)
  let k : X ⊕ Y → rectangleBox l (-l) l := Sum.elim f g
  have hd (a b : X ⊕ Y) : dist (k a) (k b) = dist (q a) (q b) := by
    rcases a with x | y <;> rcases b with x' | y'
    · exact (hf.dist_eq _ _).trans ((toGlueL_isometry hi hj).dist_eq _ _).symm
    · exact hcross _ _
    · exact (dist_comm _ _).trans ((hcross _ _).trans (dist_comm _ _))
    · exact (hg.dist_eq _ _).trans ((toGlueR_isometry hi hj).dist_eq _ _).symm
  let K : GlueSpace hi hj → rectangleBox l (-l) l := Quotient.lift k (by
    intro a b hab
    have hq : q a = q b := by
      have h := Quotient.sound hab
      cases a <;> cases b <;> exact h
    exact dist_eq_zero.mp (by rw [hd, hq, dist_self]))
  have hK : Isometry K := Isometry.of_dist_eq fun a b => by
    refine Quotient.inductionOn₂ a b fun x y => ?_
    cases x <;> cases y <;> exact hd _ _
  have hKs : Surjective K := by
    intro p
    have hp : p ∈ range f ∪ range g := hs.symm ▸ mem_univ p
    rcases hp with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact ⟨toGlueL hi hj x, rfl⟩
    · exact ⟨toGlueR hi hj y, rfl⟩
  exact ⟨{ toEquiv := Equiv.ofBijective K ⟨hK.injective, hKs⟩, isometry_toFun := hK }⟩

theorem glueRectangle : Specs.glueRectangle := by
  intro X Y _ _ l hl cx cy i j u v e
  let a0 : Icc (0 : ℝ) l := ⟨0, le_rfl, hl.le⟩
  let nonemptyEdge : Nonempty (squareEdge l i u) := ⟨edgePoint hl.le i u a0⟩
  refine ⟨nonemptyEdge, ?_⟩
  let c₁ := edgeChart hl.le i u
  let c₂ := edgeChart hl.le j v
  obtain ⟨b, hb⟩ := interval_isometry hl.le ((c₁.symm.trans e).trans c₂)
  have halign (a : squareEdge l i u) :
      reflect l b (c₂ (e a)) = c₁ a := by
    have h := hb (c₁ a)
    change (c₂ (e (c₁.symm (c₁ a))) : ℝ) = _ at h
    rw [c₁.symm_apply_apply] at h
    rw [h, reflect_reflect]
  let F := place (l := l) i u false (-1)
  let G := place (l := l) j v b 1
  have hF : range F = {p | p 0 ∈ Icc 0 l ∧ (-1) * p 1 ∈ Icc 0 l} :=
    range_place (Or.inl rfl) i u false
  have hG : range G = {p | p 0 ∈ Icc 0 l ∧ (1 : ℝ) * p 1 ∈ Icc 0 l} :=
    range_place (Or.inr rfl) j v b
  have hneg (p : EuclideanSquare l) : (F p) 0 ∈ Icc 0 l ∧ -(F p) 1 ∈ Icc 0 l := by
    have h := hF ▸ mem_range_self p
    simpa only [mem_ofPred_eq, neg_mul, one_mul] using h
  have hpos (p : EuclideanSquare l) : (G p) 0 ∈ Icc 0 l ∧ (G p) 1 ∈ Icc 0 l := by
    have h := hG ▸ mem_range_self p
    simpa only [mem_ofPred_eq, one_mul] using h
  let f (x : X) : rectangleBox l (-l) l := ⟨F (cx x), by
    have h := hneg (cx x)
    exact ⟨h.1, by linarith [h.2.2], by linarith [h.2.1, hl.le]⟩⟩
  let g (y : Y) : rectangleBox l (-l) l := ⟨G (cy y), by
    have h := hpos (cy y)
    exact ⟨h.1, by linarith [h.2.1, hl.le], h.2.2⟩⟩
  have hf : Isometry f := Isometry.of_dist_eq fun x x' =>
    ((place_isometry (s := -1) (by norm_num) i u false).comp cx.isometry).dist_eq x x'
  have hg : Isometry g := Isometry.of_dist_eq fun y y' =>
    ((place_isometry (s := 1) (by norm_num) j v b).comp cy.isometry).dist_eq y y'
  have hseam (a : squareEdge l i u) : (f (cx.symm a.val)).val = point (c₁ a) 0 := by
    change F (cx (cx.symm a.val)) = _
    rw [cx.apply_symm_apply]
    exact place_edge hl.le i u false (-1) a
  apply glueToRectangle _ _ f g hf hg
  · intro a
    apply Subtype.ext
    rw [hseam]
    change point (c₁ a) 0 = G (cy (cy.symm (e a).val))
    rw [cy.apply_symm_apply, show G (e a).val = point (reflect l b (c₂ (e a))) 0 from
      place_edge hl.le j v b 1 (e a), halign]
  · intro x y
    have hx := hneg (cx x)
    have hy := hpos (cy y)
    obtain ⟨t, ht⟩ := crossing hx.1 hy.1 (neg_nonneg.mp hx.2.1) hy.2.1
    refine ⟨c₁.symm t, ?_⟩
    change dist (F (cx x)) (f (cx.symm (c₁.symm t).val)).val +
      dist (f (cx.symm (c₁.symm t).val)).val (G (cy y)) = _
    rw [hseam, c₁.apply_symm_apply]
    exact ht
  · refine eq_univ_of_forall fun p => ?_
    have hp := p.property
    change p.val 0 ∈ Icc 0 l ∧ p.val 1 ∈ Icc (-l) l at hp
    by_cases hn : p.val 1 ≤ 0
    · have hm : p.val ∈ range F := hF.symm ▸ show
          p.val 0 ∈ Icc 0 l ∧ (-1) * p.val 1 ∈ Icc 0 l from
        ⟨hp.1, by constructor <;> linarith [hp.2.1]⟩
      obtain ⟨q, hq⟩ := hm
      exact Or.inl ⟨cx.symm q, Subtype.ext (by
        change F (cx (cx.symm q)) = _
        rw [cx.apply_symm_apply, hq])⟩
    · have hm : p.val ∈ range G := hG.symm ▸ show
          p.val 0 ∈ Icc 0 l ∧ (1 : ℝ) * p.val 1 ∈ Icc 0 l from
        ⟨hp.1, by simpa only [one_mul, mem_Icc] using And.intro (le_of_not_ge hn) hp.2.2⟩
      obtain ⟨q, hq⟩ := hm
      exact Or.inr ⟨cy.symm q, Subtype.ext (by
        change G (cy (cy.symm q)) = _
        rw [cy.apply_symm_apply, hq])⟩

end Geo05
