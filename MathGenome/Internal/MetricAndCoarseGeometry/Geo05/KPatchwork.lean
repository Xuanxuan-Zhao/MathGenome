import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KInheritance
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KPatchwork

/-! Local comparison propagates across a continuous radial ruling. -/

set_option autoImplicit false

open Set unitInterval
open scoped ENNReal
open LinearAlgebraicGroups.Geometry.GeodesicSegment (subpath reverse)
open Geo05.SplitBoundSpec (triangle firstTriangle secondTriangle)

namespace Geo05.KPatchwork

universe u
variable {X : Type u} [MetricSpace X]

private noncomputable def join
    (h : ∀ a b : X, Nonempty (GeodesicSegment a b) ∧ Subsingleton (GeodesicSegment a b))
    (a b : X) : GeodesicSegment a b := (h a b).1.some

private theorem join_eq
    (h : ∀ a b : X, Nonempty (GeodesicSegment a b) ∧ Subsingleton (GeodesicSegment a b))
    {a b : X} (p : GeodesicSegment a b) : join h a b = p :=
  (h a b).2.elim _ _

variable (J : ∀ a b : X, GeodesicSegment a b)

private def Hinge (p x y : X) : Prop :=
  ∀ s t : I, dist ((J p x).val s) ((J p y).val t) ≤
    KModels.sidePointDistance 0 (dist p x) (dist p y) (dist x y) (s : ℝ) (t : ℝ)

private theorem flatModel_swap (a b c s t : ℝ) :
    KModels.sidePointDistance 0 a b c s t = KModels.sidePointDistance 0 b a c t s := by
  unfold KModels.sidePointDistance Specs.Geo05.KModels.sidePointDistanceValue
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb]
  congr 1
  ring

private theorem Hinge.swap {p x y : X} (h : Hinge J p x y) : Hinge J p y x := by
  intro s t
  rw [dist_comm ((J p y).val s), flatModel_swap, dist_comm y x]
  exact h t s

private def Good (a b c : X) : Prop :=
  Hinge J a b c ∧ Hinge J b c a ∧ Hinge J c a b

private theorem Good.rotate {a b c : X} (h : Good J a b c) : Good J b c a :=
  ⟨h.2.1, h.2.2, h.1⟩

private theorem Good.flip {a b c : X} (h : Good J a b c) : Good J a c b :=
  ⟨h.1.swap J, h.2.2.swap J, h.2.1.swap J⟩

variable (huniq : ∀ a b : X, Nonempty (GeodesicSegment a b) ∧
  Subsingleton (GeodesicSegment a b))

private theorem good_iff (T : GeodesicTriangle X) :
    Good (join huniq) (T.v 0) (T.v 1) (T.v 2) ↔ UpperComparison 0 T := by
  have cyclic (i : Fin 3) :
      Hinge (join huniq) (T.v (i + 1)) (T.v i) (T.v (i + 1 + 1)) ↔
        ∀ s t : I, dist ((T.side i).val s) ((T.side (i + 1)).val t) ≤
          modelSideDistance 0 T.v i (i + 1) s t := by
    unfold Hinge
    rw [join_eq huniq (reverse (T.side i)), join_eq huniq (T.side (i + 1))]
    constructor
    · intro h s t
      have hh := h (σ s) t
      rw [SegmentLaws.reverse_apply, symm_symm, coe_symm_eq] at hh
      rwa [modelSideDistance_next]
    · intro h s t
      have hh := h (σ s) t
      rw [modelSideDistance_next, coe_symm_eq,
        show 1 - (1 - (s : ℝ)) = (s : ℝ) by ring] at hh
      rwa [SegmentLaws.reverse_apply]
  rw [upperComparison_iff_cyclic]
  constructor
  · intro h i
    apply (cyclic i).mp
    fin_cases i
    · exact h.2.1.swap _
    · exact h.2.2.swap _
    · exact h.1.swap _
  · intro h
    exact ⟨((cyclic 2).mpr (h 2)).swap _, ((cyclic 0).mpr (h 0)).swap _,
      ((cyclic 1).mpr (h 1)).swap _⟩

private theorem good_triangle_iff {a b c : X} (ab : GeodesicSegment a b)
    (bc : GeodesicSegment b c) (ca : GeodesicSegment c a) :
    Good (join huniq) a b c ↔ UpperComparison 0 (triangle ab bc ca) :=
  good_iff huniq (triangle ab bc ca)

private theorem good_split {p x y : X} (xy : GeodesicSegment x y) (s : I)
    (hx : Good (join huniq) p x (xy.val s))
    (hy : Good (join huniq) p (xy.val s) y) :
    Good (join huniq) p x y := by
  let px := join huniq p x
  let yp := join huniq y p
  let pz := join huniq p (xy.val s)
  have hfirst : UpperComparison 0 (firstTriangle xy s px pz) := by
    apply (good_iff huniq _).mp
    exact hx.rotate (join huniq) |>.rotate (join huniq)
  have hsecond : UpperComparison 0 (secondTriangle xy s yp pz) := by
    apply (good_iff huniq _).mp
    exact (hy.flip (join huniq)).rotate (join huniq) |>.rotate (join huniq)
  have h := (good_triangle_iff huniq xy yp px).mpr
    (KInheritance.upperComparison_of_split xy yp px s pz hfirst hsecond)
  exact (h.rotate (join huniq)).rotate (join huniq)

private def restrictSegment {C : Set X} (hC : GeodesicConvex C)
    {a b : C} (p : GeodesicSegment (a : X) (b : X)) : GeodesicSegment a b :=
  ⟨{ toFun := fun t => ⟨p.val t, hC a.prop b.prop p t⟩
     continuous_toFun := p.val.continuous.subtype_mk _
     source' := Subtype.ext p.val.source
     target' := Subtype.ext p.val.target }, p.prop⟩

private theorem comparison_in_convex {C : Set X} (hC : GeodesicConvex C)
    (hCAT : CAT 0 C) (T : GeodesicTriangle X) (hT : ∀ i, T.v i ∈ C) :
    UpperComparison 0 T := by
  let U : GeodesicTriangle C :=
    ⟨fun i => ⟨T.v i, hT i⟩, fun i => restrictSegment hC (T.side i)⟩
  have hD : Specs.Geo05.KModels.DValue 0 = ⊤ := ite_eq_right (lt_irrefl (0 : ℝ))
  have hU : UpperComparison 0 U := hCAT.2 U (by simp [hD])
  apply (upperComparison_iff_cyclic 0 T).mpr
  intro i s t
  have h := hU i (i + 1) s t
  change _ ≤ modelSideDistance 0 U.v i (i + 1) s t at h
  rw [modelSideDistance_next] at h ⊢
  exact h

private theorem good_in_convex {C : Set X} (hC : GeodesicConvex C) (hCAT : CAT 0 C)
    {a b c : X} (ha : a ∈ C) (hb : b ∈ C) (hc : c ∈ C) :
    Good (join huniq) a b c := by
  apply (good_triangle_iff huniq (join huniq a b) (join huniq b c) (join huniq c a)).mpr
  apply comparison_in_convex hC hCAT
  intro i
  fin_cases i <;> assumption

private theorem good_split_subpath {a b p : X} (c : GeodesicSegment a b)
    {l m r : I} (hl : l ≤ m) (hr : m ≤ r)
    (hleft : Good (join huniq) p (c.val l) (c.val m))
    (hright : Good (join huniq) p (c.val m) (c.val r)) :
    Good (join huniq) p (c.val l) (c.val r) := by
  obtain ⟨s, hs⟩ : ∃ s : I, m = Icc.convexComb l r s :=
    ⟨_, Icc.eq_convexComb hl hr⟩
  have hcut : (subpath c l r).val s = c.val m := by
    rw [SegmentLaws.subpath_apply, ← hs]
  apply good_split huniq (subpath c l r) s <;> rwa [hcut]

private theorem good_split_initial {a b p : X} (c : GeodesicSegment a b)
    {m r : I} (hr : m ≤ r)
    (hleft : Good (join huniq) p a (c.val m))
    (hright : Good (join huniq) p (c.val m) (c.val r)) :
    Good (join huniq) p a (c.val r) := by
  have h := good_split_subpath huniq c (l := 0) (unitInterval.nonneg m) hr
    (by simpa only [Path.source] using hleft) hright
  simpa only [Path.source] using h

private theorem good_strip {o a b : X}
    (x : GeodesicSegment o a) (y : GeodesicSegment o b)
    (grid : ℕ → I) (hzero : grid 0 = 0) (hmono : Monotone grid)
    (hbase : Good (join huniq) o o o)
    (hcells : ∀ j,
      Good (join huniq) (x.val (grid j)) (y.val (grid j)) (y.val (grid (j + 1))) ∧
      Good (join huniq) (y.val (grid (j + 1))) (x.val (grid j)) (x.val (grid (j + 1)))) :
    ∀ j, Good (join huniq) o (x.val (grid j)) (y.val (grid j)) := by
  intro j
  induction j with
  | zero => simpa only [hzero, Path.source] using hbase
  | succ j ih =>
    have hmono' := hmono (Nat.le_succ j)
    have hfirst := good_split_initial huniq y hmono'
      ((ih.rotate (join huniq)).flip (join huniq)) (hcells j).1
    have hfirst' := ((hfirst.rotate (join huniq)).rotate (join huniq)).flip (join huniq)
    exact (good_split_initial huniq x hmono' hfirst' (hcells j).2).rotate (join huniq)

/-- Local CAT(0) comparison on a finite subdivision of the radial ruling
extends to the entire geodesic triangle. -/
theorem upperComparison_of_continuous_radial :
    KPatchworkSpec.upperComparison_of_continuous_radial := by
  intro X _ huniq hlocal T radial hcontinuous
  choose r hr hconv hcat using hlocal
  let F : I × I → X := fun st => (radial st.1).val st.2
  let cover (x : X) : Set (I × I) := F ⁻¹' Metric.ball x (r x)
  have hopen (x : X) : IsOpen (cover x) := Metric.isOpen_ball.preimage hcontinuous
  have hcover : univ ⊆ ⋃ x, cover x := by
    intro st _
    exact mem_iUnion.mpr ⟨F st, Metric.mem_ball_self (hr (F st))⟩
  obtain ⟨grid, hzero, hmono, ⟨n, hn⟩, hgrid⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval_prod_self hopen hcover
  let o := T.v 0
  let c := T.side 1
  have hbase : Good (join huniq) o o o :=
    good_in_convex huniq (hconv o) (hcat o)
      (Metric.mem_ball_self (hr o)) (Metric.mem_ball_self (hr o)) (Metric.mem_ball_self (hr o))
  have hstep (i : ℕ) : grid i ≤ grid (i + 1) := hmono (Nat.le_succ i)
  have hstrip (i : ℕ) : Good (join huniq) o (c.val (grid i)) (c.val (grid (i + 1))) := by
    have hcells (j : ℕ) :
        Good (join huniq) (F (grid i, grid j)) (F (grid (i + 1), grid j))
          (F (grid (i + 1), grid (j + 1))) ∧
        Good (join huniq) (F (grid (i + 1), grid (j + 1))) (F (grid i, grid j))
          (F (grid i, grid (j + 1))) := by
      obtain ⟨x, hx⟩ := hgrid i j
      have h00 := hx (show (grid i, grid j) ∈ _ from ⟨⟨le_rfl, hstep i⟩, ⟨le_rfl, hstep j⟩⟩)
      have h01 := hx (show (grid i, grid (j + 1)) ∈ _ from
        ⟨⟨le_rfl, hstep i⟩, ⟨hstep j, le_rfl⟩⟩)
      have h10 := hx (show (grid (i + 1), grid j) ∈ _ from
        ⟨⟨hstep i, le_rfl⟩, ⟨le_rfl, hstep j⟩⟩)
      have h11 := hx (show (grid (i + 1), grid (j + 1)) ∈ _ from
        ⟨⟨hstep i, le_rfl⟩, ⟨hstep j, le_rfl⟩⟩)
      exact ⟨good_in_convex huniq (hconv x) (hcat x) h00 h10 h11,
        good_in_convex huniq (hconv x) (hcat x) h11 h00 h01⟩
    have h := good_strip huniq (radial (grid i)) (radial (grid (i + 1))) grid
      hzero hmono hbase hcells n
    simpa only [hn n le_rfl, Path.target] using h
  have hfan (i : ℕ) : Good (join huniq) o (c.val 0) (c.val (grid (i + 1))) := by
    induction i with
    | zero => simpa only [hzero] using hstrip 0
    | succ i ih =>
      exact good_split_subpath huniq c (unitInterval.nonneg _) (hstep (i + 1))
        ih (hstrip (i + 1))
  apply (good_iff huniq T).mp
  simpa only [hn (n + 1) (Nat.le_succ n), Path.source, Path.target,
    show (1 : Fin 3) + 1 = 2 from rfl, o] using hfan n

end Geo05.KPatchwork
