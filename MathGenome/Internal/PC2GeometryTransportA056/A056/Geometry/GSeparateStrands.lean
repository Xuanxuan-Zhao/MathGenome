import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GSeparateStrands
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith

noncomputable section
open Specs.FiniteCombinatorics.Graph.Plane.Foundations Set Filter Topology
namespace A056.Strands

/-!
We translate a long central subsegment of each edge perpendicular to its direction.
Two short ramps connect it to unchanged ends. Projection onto the original direction
recovers the parameter, so no perturbed arc crosses itself. Compactness confines
all interior meetings to the central pieces for sufficiently small translations.
Within this open neighborhood we choose translations one edge at a time to avoid
the finitely many intersections of previously chosen nonparallel lines.
-/

structure Rod where
  a : Point
  b : Point
  ne : a ≠ b

namespace Rod
variable (R S : Rod)
def d : Point := R.b - R.a
def n : Point := (-R.d.2, R.d.1)
def line (z t : ℝ) : Point := R.a + t • R.d + z • R.n
def cross (x y : Point) := x.1 * y.2 - x.2 * y.1
def transverse := cross R.d S.d ≠ 0

lemma pos : 0 < cross R.d R.n := by
  have h : R.d ≠ 0 := sub_ne_zero.mpr R.ne.symm
  simp only [cross,n]
  by_cases e : R.d.1 = 0
  · have f : R.d.2 ≠ 0 := fun f => h (Prod.ext e f)
    nlinarith [sq_pos_of_ne_zero f]
  · nlinarith [sq_pos_of_ne_zero e, sq_nonneg R.d.2]

lemma delta (z t s : ℝ) : R.line z t - R.line z s = (t-s) • R.d := by
  unfold line
  module

lemma scale (x y : Point) (u v : ℝ) :
    cross (u • x) (v • y) = u*v*cross x y := by
  simp [cross]; ring

lemma unique {x y : Point} {u v : ℝ} (h : cross x y ≠ 0)
    (e : u • x = v • y) : u = 0 := by
  have a := scale x y u 1
  rw [e, one_smul, mul_one] at a
  exact (mul_eq_zero.mp (a.symm.trans (by simp [cross]; ring))).resolve_right h

lemma coords {z w t s : ℝ} (h : R.line z t = R.line w s) : t = s ∧ z = w := by
  have e : (t-s) • R.d = (w-z) • R.n := by
    unfold line at h
    rw [sub_smul,sub_smul]
    linear_combination (norm := abel) (exp := 1) h
  exact ⟨sub_eq_zero.mp (unique R.pos.ne' e),
    (sub_eq_zero.mp (unique (show cross R.n R.d ≠ 0 by
      have := R.pos
      unfold cross at *
      linarith) e.symm)).symm⟩

lemma meet_unique (h : R.transverse S) {z w t s u v : ℝ}
    (e : R.line z t = S.line w u) (f : R.line z s = S.line w v) : t = s := by
  apply sub_eq_zero.mp
  apply unique (v := u-v) h
  rw [← delta, ← delta, e, f]

lemma seg : segment ℝ R.a R.b = R.line 0 '' Icc 0 1 := by
  rw [segment_eq_image]
  congr 1
  ext t : 1
  simp only [line, d]
  module

lemma from_subsegments {a b c d : Point}
    (ab : segment ℝ a b ⊆ segment ℝ R.a R.b)
    (cd : segment ℝ c d ⊆ segment ℝ S.a S.b)
    (h : (b.1-a.1)*(d.2-c.2) ≠ (b.2-a.2)*(d.1-c.1)) : R.transverse S := by
  rw [seg] at ab cd
  obtain ⟨i,_,rfl⟩ := ab (left_mem_segment ℝ a b)
  obtain ⟨j,_,rfl⟩ := ab (right_mem_segment ℝ _ b)
  obtain ⟨k,_,rfl⟩ := cd (left_mem_segment ℝ c d)
  obtain ⟨l,_,rfl⟩ := cd (right_mem_segment ℝ _ d)
  intro hz
  apply sub_ne_zero.mpr h
  change cross (_ - _) (_ - _) = 0
  rw [delta, delta, scale, hz, mul_zero]


/-- Zero on the end intervals of length r, constant r on [2r,1-2r]. -/
def bump (r t : ℝ) := max 0 (min r (min (t-r) (1-r-t)))
def path (r z t : ℝ) := R.line (bump r t * z) t
def trace (r z : ℝ) := R.path r z '' Icc 0 1

lemma piece {r z l u m k : ℝ} (h : l ≤ u)
    (e : ∀ t ∈ Icc l u, bump r t = m*t+k) :
    R.path r z '' Icc l u = segment ℝ (R.path r z l) (R.path r z u) := by
  have f : ∀ t ∈ Icc l u, R.path r z t = AffineMap.lineMap
      (R.a + (k*z) • R.n) (R.a + R.d + ((m+k)*z) • R.n) t := by
    intro t ht
    rw [path, e t ht, line, AffineMap.lineMap_apply_module]
    module
  rw [image_congr f, f l (left_mem_Icc.mpr h), f u (right_mem_Icc.mpr h),
    ← image_segment, segment_eq_Icc h]

variable {r : ℝ} (hr : 0 < r) (hs : 2*r < 1-2*r)
include hr hs in
lemma polygon (z : ℝ) : IsPolygonal (R.trace r z) := by
  let p := R.path r z
  refine ⟨5, ![p 0,p r,p (2*r),p (1-2*r),p (1-r)],
    ![p r,p (2*r),p (1-2*r),p (1-r),p 1], ?_⟩
  have split : Icc (0:ℝ) 1 = Icc 0 r ∪ (Icc r (2*r) ∪
      (Icc (2*r) (1-2*r) ∪ (Icc (1-2*r) (1-r) ∪ Icc (1-r) 1))) := by
    repeat rw [Icc_union_Icc_eq_Icc (by linarith) (by linarith)]
  rw [trace, split]
  simp only [image_union, iUnion_fin_add_one_eq_iUnion_succ, iUnion_of_empty, union_empty,
    Matrix.cons_val_zero, p]
  refine congrArg₂ (· ∪ ·) (R.piece (m:=0) (k:=0) (by linarith) ?_)
    (congrArg₂ (· ∪ ·) (R.piece (m:=1) (k:= -r) (by linarith) ?_)
    (congrArg₂ (· ∪ ·) (R.piece (m:=0) (k:=r) (by linarith) ?_)
    (congrArg₂ (· ∪ ·) (R.piece (m:= -1) (k:=1-r) (by linarith) ?_)
      (R.piece (m:=0) (k:=0) (by linarith) ?_))))
  all_goals
    rintro t ⟨ht,hu⟩
    unfold bump
    simp only [max_def,min_def]; split_ifs <;> linarith

include hr in
lemma start (z : ℝ) : R.path r z 0 = R.a := by
  have : bump r 0 = 0 := max_eq_left (min_le_of_right_le (min_le_of_left_le (by linarith)))
  simp [path,this,line]
include hr in
lemma finish (z : ℝ) : R.path r z 1 = R.b := by
  have : bump r 1 = 0 := max_eq_left (min_le_of_right_le (min_le_of_right_le (by linarith)))
  simp [path,this,line,d]

include hr hs in
lemma arc (z : ℝ) : IsSimplePolygonalArc R.a R.b (R.trace r z) := by
  refine ⟨R.polygon hr hs z, ⟨⟨fun t => R.path r z t, ?_⟩,
    R.start hr z, R.finish hr z⟩, ?_, ?_⟩
  · unfold path line bump
    fun_prop
  · exact fun _ _ h => Subtype.ext (R.coords h).1
  · exact Set.range_domRestrict (R.path r z) unitInterval

include hr in
lemma center {z t : ℝ} (ht : t ∈ Icc (2*r) (1-2*r)) :
    R.path r z t = R.line (r*z) t := by
  obtain ⟨h,k⟩ := ht
  rw [path,bump,min_eq_left (show r ≤ min _ _ from le_min (by linarith) (by linarith)),
    max_eq_right hr.le]

lemma middle (z l u : ℝ) :
    segment ℝ (R.line z l) (R.line z u) = R.line z '' segment ℝ l u ∧
    openSegment ℝ (R.line z l) (R.line z u) = R.line z '' openSegment ℝ l u := by
  have e : R.line z = ⇑(AffineMap.lineMap (R.line z 0) (R.line z 1)) := by
    ext t : 1
    rw [AffineMap.lineMap_apply_module]
    unfold line
    module
  rw [e, image_segment, image_openSegment]
  exact ⟨rfl,rfl⟩


include hr hs in
lemma chord (z : ℝ) {t : ℝ} (ht : t ∈ Ioo (2*r) (1-2*r)) :
    segment ℝ (R.line (r*z) (2*r)) (R.line (r*z) (1-2*r)) ⊆ R.trace r z ∧
    R.path r z t ∈ openSegment ℝ (R.line (r*z) (2*r)) (R.line (r*z) (1-2*r)) := by
  rw [(R.middle _ _ _).1, (R.middle _ _ _).2, segment_eq_Icc hs.le, openSegment_eq_Ioo hs,
    R.center hr (Ioo_subset_Icc_self ht)]
  refine ⟨?_, mem_image_of_mem _ ht⟩
  rintro _ ⟨s,h,rfl⟩
  exact ⟨s, ⟨by linarith [h.1],by linarith [h.2]⟩, R.center hr h⟩

lemma old (r t : ℝ) : R.path r 0 t = R.line 0 t := by simp [path]
lemma fixed {t : ℝ} (h : t < r ∨ 1-r < t) (z : ℝ) :
    R.path r z t = R.line 0 t := by
  have e : bump r t = 0 := by
    apply max_eq_left
    apply min_le_of_right_le
    rcases h with h|h
    · exact min_le_of_left_le (by linarith)
    · exact min_le_of_right_le (by linarith)
  simp [path,e]

end Rod
open Rod

variable {ι : Type*} [Finite ι] (L : ι → Rod)

def Free (r : ℝ) (z : ι → ℝ) (s : Finset ι) :=
  ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, i ≠ j → j ≠ k → i ≠ k →
    (L i).transverse (L j) → (L j).transverse (L k) → (L i).transverse (L k) →
    ∀ a b c, (L i).line (r*z i) a = (L j).line (r*z j) b →
      (L i).line (r*z i) a ≠ (L k).line (r*z k) c

lemma avoid {r : ℝ} (hr : 0 < r) (z : ι → ℝ) (k : ι) :
    ∀ᶠ w in 𝓝[≠] (z k), ∀ i j, (L i).transverse (L j) →
      ∀ a b c, (L i).line (r*z i) a = (L j).line (r*z j) b →
        (L i).line (r*z i) a ≠ (L k).line (r*w) c := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases h : (L i).transverse (L j)
  · by_cases bad : ∃ w a b c, (L i).line (r*z i) a = (L j).line (r*z j) b ∧
        (L i).line (r*z i) a = (L k).line (r*w) c
    · obtain ⟨w,a,b,c,e,f⟩ := bad
      have hn : ∀ᶠ x in 𝓝[≠] (z k), x ≠ w := by
        by_cases hw : z k = w
        · rw [← hw]; exact self_mem_nhdsWithin
        exact (isOpen_ne.eventually_mem hw).filter_mono nhdsWithin_le_nhds
      filter_upwards [hn] with x hx _ a' b' c' e' f'
      have ha := (L i).meet_unique (L j) h e' e
      subst a'
      exact hx (mul_left_cancel₀ hr.ne' ((L k).coords (f'.symm.trans f)).2)
    · exact Eventually.of_forall fun w _ a b c e f => bad ⟨w,a,b,c,e,f⟩
  exact Eventually.of_forall fun _ ht => (h ht).elim

lemma generic {r : ℝ} (hr : 0 < r) {U : Set (ι → ℝ)} (hu : IsOpen U) (h0 : (0 : ι → ℝ) ∈ U)
    (s : Finset ι) : ∃ z ∈ U, Free L r z s := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,h0,by simp [Free]⟩
  | @insert k s hk ih =>
    obtain ⟨z,hz,h⟩ := ih
    have cont : Continuous (fun w => Function.update z k w) := by
      apply continuous_pi
      intro i
      by_cases e : i = k
      · subst i; simp; exact continuous_id
      · simp [Function.update_of_ne e]; exact continuous_const
    have near := (cont.continuousWithinAt (x:=z k) (s:={z k}ᶜ)).eventually
      (hu.eventually_mem (show Function.update z k (z k) ∈ U by simpa))
    obtain ⟨w,hw,havoid⟩ := (near.and (avoid L hr z k)).exists
    refine ⟨_,hw,?_⟩
    intro i hi j hj l hl hij hjl hil tij tjl til a b c e f
    simp only [Finset.mem_insert] at hi hj hl
    by_cases ik : i = k
    · subst i
      rw [Function.update_self, Function.update_of_ne hij.symm] at e
      rw [Function.update_self, Function.update_of_ne hil.symm] at f
      exact havoid j l tjl b c a (e.symm.trans f) e.symm
    by_cases jk : j = k
    · subst j
      rw [Function.update_self, Function.update_of_ne ik] at e
      rw [Function.update_of_ne ik, Function.update_of_ne hjl.symm] at f
      exact havoid i l til a c b f e
    rw [Function.update_of_ne ik, Function.update_of_ne jk] at e
    rw [Function.update_of_ne ik] at f
    by_cases lk : l = k
    · subst l
      rw [Function.update_self] at f
      exact havoid i j tij a b c e f
    rw [Function.update_of_ne lk] at f
    exact h i (hi.resolve_left ik) j (hj.resolve_left jk) l (hl.resolve_left lk)
      hij hjl hil tij tjl til a b c e f


/-- Compactness makes local control uniform in the path parameters. -/
lemma uniform {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y]
    (x : X) (p : X → Y → Prop)
    (h : ∀ y, ∀ᶠ q : X × Y in 𝓝 (x,y), p q.1 q.2) :
    ∀ᶠ z in 𝓝 x, ∀ y, p z y := by
  have sub : ({x} : Set X) ×ˢ (univ : Set Y) ⊆ interior {q : X × Y | p q.1 q.2} := by
    rintro ⟨z,y⟩ ⟨(rfl : z = x),_⟩
    exact mem_interior_iff_mem_nhds.mpr (h y)
  obtain ⟨u,v,hu,_,hx,hy,hs⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_univ isOpen_interior sub
  filter_upwards [hu.mem_nhds (hx (mem_singleton x))] with z hz y
  exact (interior_subset (s:={q : X × Y | p q.1 q.2}) (a:=(z,y))) (hs (show (z,y) ∈ u ×ˢ v from ⟨hz,hy (mem_univ _)⟩))

variable {V : Type*} [Finite V] {G : SimpleGraph V} {D : PlaneDrawing G}

structure Frame (D : PlaneDrawing G) where
  rod : G.edgeSet → Rod
  ends : ∀ e, ∃ a b, e.val = s(a,b) ∧ (rod e).a = D.point a ∧ (rod e).b = D.point b
  edge : ∀ e, D.edge e = segment ℝ (rod e).a (rod e).b
  clean : ∀ e v, D.point v ∉ D.edgeInterior e
  meet : ∀ e f, e ≠ f → ∀ x ∈ D.edgeInterior e ∩ D.edgeInterior f,
    (∀ v : V, v ∈ e.val → v ∉ f.val) ∧ D.TransverseAt e f x

namespace Frame
variable (F : Frame D) {r : ℝ} (hr : 0 < r) (hs : 2*r < 1-2*r)

def draw (hr : 0 < r) (hs : 2*r < 1-2*r) (z : G.edgeSet → ℝ) : PlaneDrawing G where
  point := D.point
  point_injective := D.point_injective
  edge e := (F.rod e).trace r (z e)
  edge_arc a b h := by
    let e : G.edgeSet := ⟨s(a,b),h⟩
    obtain ⟨i,j,he,ha,hb⟩ := F.ends e
    have arc := (F.rod e).arc hr hs (z e)
    rw [ha,hb] at arc
    change s(a,b) = s(i,j) at he
    rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact arc
    · obtain ⟨hp,p,hi,hp'⟩ := arc
      exact ⟨hp,p.symm,hi.comp unitInterval.symm_involutive.injective,p.symm_range.trans hp'⟩

lemma endpoints (e : G.edgeSet) (x : Point) :
    x ∈ D.point '' {v | v ∈ e.val} ↔ x = (F.rod e).a ∨ x = (F.rod e).b := by
  obtain ⟨i,j,he,ha,hb⟩ := F.ends e
  simp [he,ha,hb,Sym2.mem_iff,or_and_right,exists_or,eq_comm]

lemma inside (e : G.edgeSet) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    (F.rod e).line 0 t ∈ D.edgeInterior e ↔ t ∈ Ioo (0:ℝ) 1 := by
  let R := F.rod e
  have a : R.line 0 0 = R.a := by simp [line]
  have b : R.line 0 1 = R.b := by simp [line,d]
  rw [PlaneDrawing.edgeInterior,Set.mem_sdiff,F.edge,seg,F.endpoints]
  refine ⟨fun h => ⟨lt_of_le_of_ne ht.1 ?_,lt_of_le_of_ne ht.2 ?_⟩,fun h =>
    ⟨mem_image_of_mem _ ht,?_⟩⟩
  · rintro rfl; exact h.2 (.inl a)
  · rintro rfl; exact h.2 (.inr b)
  · rintro (e|e)
    · exact h.1.ne' (R.coords (e.trans a.symm)).1
    · exact h.2.ne (R.coords (e.trans b.symm)).1

lemma directions (e f : G.edgeSet) (hne : e ≠ f)
    (h : (D.edgeInterior e ∩ D.edgeInterior f).Nonempty) :
    (F.rod e).transverse (F.rod f) := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨a,b,c,d,hab,hcd,_,_,ht⟩ := (F.meet e f hne x hx).2
  rw [F.edge] at hab hcd
  exact from_subsegments _ _ hab hcd ht

def Margin (r : ℝ) := ∀ e f : G.edgeSet, e ≠ f →
    ∀ t u : ℝ, t ∈ Ioo (0:ℝ) 1 → u ∈ Ioo (0:ℝ) 1 →
    (F.rod e).line 0 t = (F.rod f).line 0 u → t ∈ Ioo (2*r) (1-2*r)

lemma margin : ∀ᶠ r in 𝓝 (0:ℝ), F.Margin r := by
  unfold Margin
  refine eventually_all.mpr fun e => eventually_all.mpr fun f => ?_
  by_cases he : e = f
  · exact Eventually.of_forall fun _ h => (h he).elim
  by_cases meet : ∃ t u : ℝ, t ∈ Ioo (0:ℝ) 1 ∧ u ∈ Ioo (0:ℝ) 1 ∧
      (F.rod e).line 0 t = (F.rod f).line 0 u
  · obtain ⟨t,u,ht,hu,h⟩ := meet
    have tr := F.directions e f he ⟨_,(F.inside e (Ioo_subset_Icc_self ht)).mpr ht,
      h.symm ▸ (F.inside f (Ioo_subset_Icc_self hu)).mpr hu⟩
    filter_upwards [Ioo_mem_nhds (show -1 < (0:ℝ) by norm_num)
      (show 0 < min t (1-t) / 2 from by have := ht.1; have := ht.2; positivity)]
      with r hr _ a b ha hb hab
    rw [meet_unique _ _ tr hab h]
    exact ⟨by linarith [hr.2,min_le_left t (1-t)],by linarith [hr.2,min_le_right t (1-t)]⟩
  exact Eventually.of_forall fun _ _ t u ht hu h => (meet ⟨t,u,ht,hu,h⟩).elim


lemma near_end {t : unitInterval} (ht : (t:ℝ) ∉ Ioo (0:ℝ) 1) (hr : 0 < r) :
    (t:ℝ) < r ∨ 1-r < (t:ℝ) := by
  by_contra! h
  exact ht ⟨by linarith [h.1],by linarith [h.2]⟩

lemma actual {e : G.edgeSet} {t : ℝ} {z : G.edgeSet → ℝ}
    (hr : 0 < r) (hs : 2*r < 1-2*r) (ht : t ∈ Icc (0:ℝ) 1)
    (h : (F.rod e).path r (z e) t ∈ (F.draw hr hs z).edgeInterior e) :
    t ∈ Ioo (0:ℝ) 1 := by
  have he := mt (F.endpoints e _).mpr h.2
  refine ⟨lt_of_le_of_ne ht.1 ?_,lt_of_le_of_ne ht.2 ?_⟩
  · rintro rfl; exact he (.inl ((F.rod e).start hr _))
  · rintro rfl; exact he (.inr ((F.rod e).finish hr _))

def Safe (r : ℝ) (z : G.edgeSet → ℝ) :=
  ∀ e f : G.edgeSet, e ≠ f → ∀ t u : unitInterval,
    (t:ℝ) ∈ Ioo (0:ℝ) 1 → (u:ℝ) ∈ Ioo (0:ℝ) 1 →
    (F.rod e).path r (z e) t = (F.rod f).path r (z f) u →
    (t:ℝ) ∈ Ioo (2*r) (1-2*r) ∧ (D.edgeInterior e ∩ D.edgeInterior f).Nonempty

lemma endpoint_of_out (e : G.edgeSet) (t : unitInterval)
    (h : (t:ℝ) ∉ Ioo (0:ℝ) 1) : ∃ v, D.point v = (F.rod e).line 0 t := by
  have he : (F.rod e).line 0 t ∈ D.edge e := by
    rw [F.edge,seg]; exact mem_image_of_mem _ t.property
  by_contra hn
  exact h ((F.inside e t.property).mp ⟨he,fun ⟨v,_,hv⟩ => hn ⟨v,hv⟩⟩)

lemma also_out (e f : G.edgeSet) (t u : unitInterval)
    (h : (t:ℝ) ∉ Ioo (0:ℝ) 1) (eq : (F.rod e).line 0 t = (F.rod f).line 0 u) :
    (u:ℝ) ∉ Ioo (0:ℝ) 1 := by
  obtain ⟨v,hv⟩ := F.endpoint_of_out e t h
  intro hu
  exact F.clean f v ((hv.trans eq).symm ▸ (F.inside f u.property).mpr hu)

-- At equal original points either both parameters are interior (use the margin)
-- or both are endpoints (use the fixed pieces). Unequal points stay separated locally.
include hr in
lemma safe_near (m : F.Margin r) : ∀ᶠ z in 𝓝 (0 : G.edgeSet → ℝ), F.Safe r z := by
  unfold Safe
  refine eventually_all.mpr fun e => eventually_all.mpr fun f => ?_
  by_cases hef : e = f
  · exact Eventually.of_forall fun _ h => (h hef).elim
  let X := (G.edgeSet → ℝ) × unitInterval × unitInterval
  let p := fun (z : G.edgeSet → ℝ) (y : unitInterval × unitInterval) =>
    (y.1:ℝ) ∈ Ioo (0:ℝ) 1 → (y.2:ℝ) ∈ Ioo (0:ℝ) 1 →
    (F.rod e).path r (z e) y.1 = (F.rod f).path r (z f) y.2 →
    (y.1:ℝ) ∈ Ioo (2*r) (1-2*r) ∧ (D.edgeInterior e ∩ D.edgeInterior f).Nonempty
  suffices h : ∀ᶠ z in 𝓝 (0 : G.edgeSet → ℝ), ∀ y, p z y from
    h.mono fun z hz _ t u => hz (t,u)
  apply uniform
  rintro ⟨t,u⟩
  let x : X := (0,t,u)
  by_cases eq : (F.rod e).line 0 t = (F.rod f).line 0 u
  · by_cases ht : (t:ℝ) ∈ Ioo (0:ℝ) 1
    · have hu : (u:ℝ) ∈ Ioo (0:ℝ) 1 := by
        by_contra hn; exact F.also_out f e u t hn eq.symm ht
      have hm := m e f hef t u ht hu eq
      have c : Continuous (fun q : X => (q.2.1:ℝ)) := by unfold X; fun_prop
      filter_upwards [c.continuousAt (x:=x) (isOpen_Ioo.mem_nhds hm)] with q h _ _ _
      exact ⟨h,_,(F.inside e t.property).mpr ht,eq.symm ▸ (F.inside f u.property).mpr hu⟩
    have hu := F.also_out e f t u ht eq
    let W := Iio r ∪ Ioi (1-r)
    have op : IsOpen W := isOpen_Iio.union isOpen_Ioi
    have c : Continuous (fun q : X => (q.2.1:ℝ)) := by unfold X; fun_prop
    have d : Continuous (fun q : X => (q.2.2:ℝ)) := by unfold X; fun_prop
    filter_upwards [c.continuousAt (x:=x) (op.mem_nhds (near_end ht hr)),
      d.continuousAt (x:=x) (op.mem_nhds (near_end hu hr))] with q h k a b g
    rw [fixed _ h, fixed _ k] at g
    have v := m e f hef _ _ a b g
    rcases h with h|h
    · change (q.2.1:ℝ) < r at h; linarith [v.1]
    · change 1-r < (q.2.1:ℝ) at h; linarith [v.2]
  have c : Continuous (fun q : X => (F.rod e).path r (q.1 e) q.2.1 -
      (F.rod f).path r (q.1 f) q.2.2) := by unfold X path line bump; fun_prop
  have a := (isOpen_ne (x:=(0:Point))).mem_nhds
    (show (F.rod e).path r (x.1 e) x.2.1 - (F.rod f).path r (x.1 f) x.2.2 ≠ 0 by
      simpa [x,old,sub_eq_zero] using eq)
  filter_upwards [c.continuousAt (x:=x) a] with q h _ _ g
  exact (h (sub_eq_zero.mpr g)).elim


include hr hs in
lemma clean_near : ∀ᶠ z in 𝓝 (0 : G.edgeSet → ℝ),
    ∀ e v, D.point v ∉ (F.draw hr hs z).edgeInterior e := by
  refine eventually_all.mpr fun e => eventually_all.mpr fun v => ?_
  let X := (G.edgeSet → ℝ) × unitInterval
  let p := fun (z : G.edgeSet → ℝ) (t : unitInterval) =>
    (t:ℝ) ∈ Ioo (0:ℝ) 1 → (F.rod e).path r (z e) t ≠ D.point v
  suffices h : ∀ᶠ z in 𝓝 (0 : G.edgeSet → ℝ), ∀ t, p z t by
    filter_upwards [h] with z hz hv
    obtain ⟨t,ht,he⟩ := hv.1
    exact hz ⟨t,ht⟩ (F.actual (e:=e) (z:=z) hr hs ht (he.symm ▸ hv)) he
  apply uniform
  intro t
  let x : X := (0,t)
  by_cases ht : (t:ℝ) ∈ Ioo (0:ℝ) 1
  · have eq : (F.rod e).line 0 t ≠ D.point v :=
      fun eq => F.clean e v (eq ▸ (F.inside e t.property).mpr ht)
    have c : Continuous (fun q : X => (F.rod e).path r (q.1 e) q.2) := by
      unfold X path line bump; fun_prop
    have a := (isOpen_ne (x:=D.point v)).mem_nhds
      (show (F.rod e).path r (x.1 e) x.2 ≠ D.point v by simpa [x,old] using eq)
    filter_upwards [c.continuousAt (x:=x) a] with q h _
    exact h
  have c : Continuous (fun q : X => (q.2:ℝ)) := by unfold X; fun_prop
  have op : IsOpen (Iio r ∪ Ioi (1-r)) := isOpen_Iio.union isOpen_Ioi
  filter_upwards [c.continuousAt (x:=x) (op.mem_nhds (near_end ht hr))] with q h a g
  rw [fixed _ h] at g
  exact F.clean e v (g ▸ (F.inside e q.2.property).mpr a)

variable {z : G.edgeSet → ℝ} (safe : F.Safe r z)
include hr hs safe in
lemma locate {e f : G.edgeSet} (hef : e ≠ f) {x : Point}
    (he : x ∈ (F.draw hr hs z).edgeInterior e) (hf : x ∈ (F.draw hr hs z).edgeInterior f) :
    (D.edgeInterior e ∩ D.edgeInterior f).Nonempty ∧
    ∃ t ∈ Ioo (2*r) (1-2*r), (F.rod e).line (r*z e) t = x := by
  obtain ⟨t,ht,et⟩ := he.1
  obtain ⟨u,hu,eu⟩ := hf.1
  have a := F.actual (e:=e) (z:=z) hr hs ht (et.symm ▸ he)
  have b := F.actual (e:=f) (z:=z) hr hs hu (eu.symm ▸ hf)
  have h := safe e f hef ⟨t,ht⟩ ⟨u,hu⟩ a b (et.trans eu.symm)
  exact ⟨h.2,t,h.1,((F.rod e).center hr (Ioo_subset_Icc_self h.1)).symm.trans et⟩

include hr hs safe in
lemma pair (e f : G.edgeSet) (hef : e ≠ f) :
    ((F.draw hr hs z).edgeInterior e ∩ (F.draw hr hs z).edgeInterior f).Subsingleton ∧
    (((F.draw hr hs z).edgeInterior e ∩ (F.draw hr hs z).edgeInterior f).Nonempty →
      (D.edgeInterior e ∩ D.edgeInterior f).Nonempty) := by
  constructor
  · rintro x ⟨a,b⟩ y ⟨c,d⟩
    obtain ⟨m,t,_,ht⟩ := F.locate hr hs safe hef a b
    obtain ⟨_,u,_,hu⟩ := F.locate hr hs safe hef.symm b a
    obtain ⟨_,s,_,hs'⟩ := F.locate hr hs safe hef c d
    obtain ⟨_,v,_,hv⟩ := F.locate hr hs safe hef.symm d c
    have eq := meet_unique _ _ (F.directions e f hef m) (ht.trans hu.symm) (hs'.trans hv.symm)
    subst s
    exact ht.symm.trans hs'
  · rintro ⟨x,a,b⟩
    exact (F.locate hr hs safe hef a b).1

include hr hs safe in
lemma transverseAt {e f : G.edgeSet} (hef : e ≠ f) {x : Point}
    (a : x ∈ (F.draw hr hs z).edgeInterior e) (b : x ∈ (F.draw hr hs z).edgeInterior f) :
    (F.draw hr hs z).TransverseAt e f x := by
  obtain ⟨m,t,ht,et⟩ := F.locate hr hs safe hef a b
  obtain ⟨_,u,hu,eu⟩ := F.locate hr hs safe hef.symm b a
  have he := (F.rod e).chord hr hs (z e) ht
  have hf := (F.rod f).chord hr hs (z f) hu
  rw [center _ hr (Ioo_subset_Icc_self ht),et] at he
  rw [center _ hr (Ioo_subset_Icc_self hu),eu] at hf
  refine ⟨_,_,_,_,he.1,hf.1,he.2,hf.2,?_⟩
  apply sub_ne_zero.mp
  change cross (_ - _) (_ - _) ≠ 0
  rw [delta,delta,scale]
  exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hs.ne') (sub_ne_zero.mpr hs.ne'))
    (F.directions e f hef m)

include hr hs safe in
lemma good [Fintype G.edgeSet] (free : Free F.rod r z Finset.univ)
    (clean : ∀ e v, D.point v ∉ (F.draw hr hs z).edgeInterior e) :
    (F.draw hr hs z).Good := by
  refine ⟨clean,?_⟩
  rintro e f hef x ⟨a,b⟩
  obtain ⟨m,t,_,et⟩ := F.locate hr hs safe hef a b
  obtain ⟨_,u,_,eu⟩ := F.locate hr hs safe hef.symm b a
  have tr := F.directions e f hef m
  obtain ⟨y,hy⟩ := m
  refine ⟨(F.meet e f hef y hy).1,F.transverseAt hr hs safe hef a b,?_⟩
  intro g c
  by_cases eg : e = g
  · exact .inl eg.symm
  by_cases fg : f = g
  · exact .inr fg.symm
  obtain ⟨_,v,_,ev⟩ := F.locate hr hs safe (Ne.symm eg) c a
  exact (free e (Finset.mem_univ _) f (Finset.mem_univ _) g (Finset.mem_univ _)
    hef fg eg tr (F.directions f g fg (F.locate hr hs safe fg b c).1)
    (F.directions e g eg (F.locate hr hs safe eg a c).1) t u v
    (et.trans eu.symm) (et.trans ev.symm)).elim


end Frame
end A056.Strands

namespace A056
open Strands
universe u

theorem separateStrands :
  ∀ {V : Type u} [Finite V] {G : SimpleGraph V} (D : PlaneDrawing G),
    (∀ (a b : V) (h : G.Adj a b),
      D.edge ⟨s(a,b), h⟩ = segment ℝ (D.point a) (D.point b)) →
    (∀ (e : G.edgeSet) (v : V), D.point v ∉ D.edgeInterior e) →
    (∀ e f : G.edgeSet, e ≠ f → ∀ x ∈ D.edgeInterior e ∩ D.edgeInterior f,
      (∀ v : V, v ∈ e.val → v ∉ f.val) ∧ D.TransverseAt e f x) →
    ∃ P : PlaneDrawing G, P.point = D.point ∧ P.Good ∧
      ∀ e f : G.edgeSet, e ≠ f →
        (P.edgeInterior e ∩ P.edgeInterior f).Subsingleton ∧
        ((P.edgeInterior e ∩ P.edgeInterior f).Nonempty →
          (D.edgeInterior e ∩ D.edgeInterior f).Nonempty) := by
  classical
  intro V inst G D straight clean meet
  have orient : ∀ e : G.edgeSet, ∃ R : Rod,
      (∃ a b, e.val = s(a,b) ∧ R.a = D.point a ∧ R.b = D.point b) ∧
      D.edge e = segment ℝ R.a R.b := by
    rintro ⟨e,h⟩
    induction e using Sym2.inductionOn with
    | _ a b =>
      change G.Adj a b at h
      exact ⟨⟨D.point a,D.point b,D.point_injective.ne h.ne⟩,
        ⟨a,b,rfl,rfl,rfl⟩,straight a b h⟩
  choose L hL using orient
  let F : Frame D := ⟨L,fun e => (hL e).1,fun e => (hL e).2,clean,meet⟩
  have small : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r ∧ 2*r < 1-2*r ∧ F.Margin r := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (show (0:ℝ) < 1/4 by norm_num)), F.margin.filter_mono nhdsWithin_le_nhds]
      with r hr h m
    exact ⟨hr,by linarith [show r < 1/4 from h],m⟩
  obtain ⟨r,hr,hs,m⟩ := small.exists
  let _ := Fintype.ofFinite G.edgeSet
  have ok := (F.safe_near hr m).and (F.clean_near hr hs)
  obtain ⟨U,sub,op,h0⟩ := mem_nhds_iff.mp ok
  obtain ⟨z,hz,free⟩ := generic F.rod hr op h0 Finset.univ
  obtain ⟨safe,hclean⟩ := sub hz
  exact ⟨F.draw hr hs z,rfl,F.good hr hs safe free hclean,F.pair hr hs safe⟩

end A056

