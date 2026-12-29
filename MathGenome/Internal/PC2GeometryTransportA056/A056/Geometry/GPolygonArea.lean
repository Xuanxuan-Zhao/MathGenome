import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GFacets
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GPolygonAngularOrder
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GPolygonEdgeDirections
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.InnerProductSpace.TwoDim
import Mathlib.Analysis.Convex.Join
import Mathlib.Tactic.Module
import Mathlib.MeasureTheory.Measure.Real
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GPolygonArea
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
open MeasureTheory Real
namespace A056.Geometry.GPolygonArea

theorem sine_bound {m : ℕ} (hm : m ≤ 6) (t : Fin m → ℝ)
    (ht : ∀ i, t i ∈ Set.Ioo 0 π) (hs : ∑ i, t i = 2 * π) :
    ∑ i, sin (t i) ≤ 3 * √3 ∧
    (∑ i, sin (t i) = 3 * √3 → m = 6 ∧ ∀ i, t i = π / 3) := by
  let w : Option (Fin m) → ℝ := fun i => i.elim ((6 - m : ℝ) / 6) (fun _ => 1 / 6)
  let p : Option (Fin m) → ℝ := fun i => i.elim 0 t
  have hw : ∀ i ∈ Finset.univ, 0 ≤ w i := by
    have h : (m : ℝ) ≤ 6 := by exact_mod_cast hm
    rintro (_|i) _
    · change 0 ≤ (6 - m : ℝ) / 6
      linarith
    · norm_num [w]
  have hw1 : ∑ i, w i = 1 := by
    rw [Fintype.sum_option]
    simp [w]
    ring
  have hp : ∀ i ∈ Finset.univ, p i ∈ Set.Icc 0 π := by
    rintro (_|i) _
    · exact ⟨le_rfl, pi_pos.le⟩
    · exact ⟨(ht i).1.le, (ht i).2.le⟩
  have hmean : ∑ i, w i • p i = π / 3 := by
    rw [Fintype.sum_option]
    simp [w, p, ← Finset.mul_sum, hs]
    ring
  have hsin : ∑ i, w i • sin (p i) = (1 / 6 : ℝ) * ∑ i, sin (t i) := by
    rw [Fintype.sum_option]
    simp [w, p, Finset.mul_sum]
  have h := strictConcaveOn_sin_Icc.concaveOn.le_map_sum hw hw1 hp
  have he := strictConcaveOn_sin_Icc.map_sum_eq_iff' hw hw1 hp
  rw [hmean, sin_pi_div_three, hsin] at h he
  refine ⟨by linarith, fun eq => ?_⟩
  have e := he.mp (by linarith)
  constructor
  · by_contra ne
    have hn : (m : ℝ) ≠ 6 := by exact_mod_cast ne
    have hz := e none (Finset.mem_univ _) (div_ne_zero (sub_ne_zero.mpr hn.symm) (by norm_num))
    change (0 : ℝ) = π / 3 at hz
    linarith [pi_pos]
  · exact fun i => e (some i) (Finset.mem_univ _) (by norm_num [w])

variable {P : Set (E 2)} {m : ℕ} {v : Fin m → E 2}

theorem Cycle.edge_count (c : Cycle P v) : Set.ncard {F | IsEdge P F} = m := by
  simpa [Set.ncard_univ] using c.edges.ncard_eq.symm

def term (v : Fin m → E 2) (i : Fin m) : ℝ :=
  ‖v i‖ * ‖v (finRotate m i)‖ * sin (gap v i) / 2

theorem Cycle.estimate (c : Cycle P v) (hm : m ≤ 6) {R : ℝ}
    (hr : ∀ x ∈ P, ‖x‖ ≤ R) :
    ∑ i, term v i ≤ 3 * √3 / 2 * R ^ 2 ∧
    (∑ i, term v i = 3 * √3 / 2 * R ^ 2 → RegularHexagon P R) := by
  have hv (i : Fin m) : ‖v i‖ ≤ R :=
    hr _ (c.vertices.mapsTo (Set.mem_univ i)).1
  have hR : 0 < R := by
    by_contra! hn
    have hz (i : Fin m) := norm_le_zero_iff.mp ((hv i).trans hn)
    have hm3 := c.three
    let i : Fin m := ⟨0, by omega⟩
    let j : Fin m := ⟨1, by omega⟩
    have he := c.vertices.injOn (Set.mem_univ i) (Set.mem_univ j) ((hz i).trans (hz j).symm)
    exact Nat.zero_ne_one (congrArg Fin.val he)
  have hpos (i : Fin m) := sin_pos_of_pos_of_lt_pi (c.angles i).1 (c.angles i).2
  have step (i : Fin m) :
      term v i ≤ ‖v i‖ * R * sin (gap v i) / 2 := by
    unfold term
    gcongr
    · exact (hpos i).le
    · exact hv _
  have bound : ∀ i ∈ Finset.univ, term v i ≤ R ^ 2 / 2 * sin (gap v i) := by
    intro i _
    refine (step i).trans ?_
    nlinarith [mul_le_mul_of_nonneg_right (hv i) (mul_nonneg hR.le (hpos i).le)]
  obtain ⟨hs, eq⟩ := sine_bound hm _ c.angles c.total
  have h := Finset.sum_le_sum bound
  rw [← Finset.mul_sum] at h
  have h' := mul_le_mul_of_nonneg_left hs (show 0 ≤ R ^ 2 / 2 by positivity)
  refine ⟨by linarith, fun e => ?_⟩
  have he : ∑ i, sin (gap v i) = 3 * √3 :=
    mul_left_cancel₀ (show R ^ 2 / 2 ≠ 0 by positivity) (by linarith)
  have same := (Finset.sum_eq_sum_iff_of_le bound).mp (by rw [← Finset.mul_sum]; linarith)
  obtain ⟨rfl, ht⟩ := eq he
  refine ⟨v, c, fun i => ⟨le_antisymm (hv i) ?_, ht i⟩⟩
  by_contra! lt
  have hh := same i (Finset.mem_univ _)
  nlinarith [step i, mul_lt_mul_of_pos_right lt (mul_pos hR (hpos i))]

theorem radial_null (x : E 2) : volume (segment ℝ 0 x) = 0 := by
  have hne : Submodule.span ℝ ({x} : Set (E 2)) ≠ ⊤ := by
    intro e
    have h := finrank_span_le_card (R := ℝ) ({x} : Set (E 2))
    rw [e] at h
    simp [E] at h
  exact measure_mono_null
    ((Submodule.span ℝ ({x} : Set (E 2))).convex.segment_subset (Submodule.zero_mem _)
      (Submodule.subset_span (Set.mem_singleton x))) (Measure.addHaar_submodule volume _ hne)

theorem Cycle.sum_area (c : Cycle P v) :
    volume.real P = ∑ i, volume.real (sector v i) := by
  have hc (i : Fin m) : IsCompact (sector v i) :=
    Set.Finite.isCompact_convexHull ℝ (by simp)
  rw [← c.cover]
  have hd : Set.Pairwise (↑(Finset.univ : Finset (Fin m)) : Set (Fin m))
      (fun i j => AEDisjoint volume (sector v i) (sector v j)) := by
    intro i _ j _ hij
    exact measure_mono_null (c.faces i j hij) (measure_union_null (radial_null _) (radial_null _))
  simpa using measureReal_biUnion_finset₀ (μ := volume) (f := sector v) hd
    (fun i _ => (hc i).measurableSet.nullMeasurableSet) (fun i _ => (hc i).measure_lt_top.ne)

theorem area_of_cycle (hc : ∃ (m : ℕ) (v : Fin m → E 2), Cycle P v)
    (tri : ∀ (x y : E 2), InnerProductGeometry.angle x y ∈ Set.Ioo 0 π →
      volume.real (convexHull ℝ {0, x, y}) =
        ‖x‖ * ‖y‖ * sin (InnerProductGeometry.angle x y) / 2)
    {R : ℝ} (hm : Set.ncard {F | IsEdge P F} ≤ 6) (hr : ∀ x ∈ P, ‖x‖ ≤ R) :
    volume.real P ≤ 3 * √3 / 2 * R ^ 2 ∧
    (volume.real P = 3 * √3 / 2 * R ^ 2 ↔ RegularHexagon P R) := by
  have formula {n : ℕ} {u : Fin n → E 2} (d : Cycle P u) :
      volume.real P = ∑ i, term u i := by
    rw [d.sum_area]
    exact Finset.sum_congr rfl fun i _ => tri _ _ (d.angles i)
  obtain ⟨n, u, d⟩ := hc
  rw [d.edge_count] at hm
  obtain ⟨le, eq⟩ := d.estimate hm hr
  refine ⟨(formula d).trans_le le, fun e => eq ((formula d).symm.trans e), ?_⟩
  rintro ⟨w, hw, reg⟩
  rw [formula hw]
  simp [term, fun i => (reg i).1, fun i => (reg i).2, sin_pi_div_three]
  ring

open Module Set
open MeasureTheory.Measure
private theorem triangle_coords (x y z : E 2) :
    z ∈ convexHull ℝ {0,x,y} ↔
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b ≤ 1 ∧ a • x + b • y = z := by
  constructor
  · rw [convexHull_insert (insert_nonempty _ _), convexHull_pair, convexJoin_singleton_left]
    simp only [mem_iUnion]
    rintro ⟨w, ⟨a,b,ha,hb,hab,rfl⟩, c,d,hc,hd,hcd,rfl⟩
    exact ⟨d*a,d*b,mul_nonneg hd ha,mul_nonneg hd hb, by rw [← mul_add, hab]; linarith,
      by simp [smul_add, mul_smul]⟩
  · rintro ⟨a,b,ha,hb,hab,rfl⟩
    have h := (convex_convexHull ℝ ({0,x,y} : Set (E 2))).sum_mem
      (t := Finset.univ) (w := ![1-a-b,a,b]) (z := ![0,x,y])
      (by intro i _; fin_cases i <;> simp <;> linarith)
      (by simp [Fin.sum_univ_succ])
      (by intro i _; apply subset_convexHull; fin_cases i <;> simp)
    simpa [Fin.sum_univ_succ] using h

private theorem split_para (x y : E 2) :
    parallelepiped ![x,y] = convexHull ℝ {0,x,y} ∪
      (fun z => x+y-z) ⁻¹' convexHull ℝ {0,x,y} := by
  ext z
  rw [mem_parallelepiped_iff, mem_union, mem_preimage, triangle_coords, triangle_coords]
  constructor
  · rintro ⟨t, ⟨ht,ht'⟩,rfl⟩
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    by_cases h : t 0 + t 1 ≤ 1
    · exact Or.inl ⟨_,_,ht 0,ht 1,h,rfl⟩
    · right
      exact ⟨1-t 0,1-t 1,sub_nonneg.mpr (ht' 0),sub_nonneg.mpr (ht' 1),by linarith,by module⟩
  · rintro (⟨a,b,ha,hb,hab,rfl⟩|⟨a,b,ha,hb,hab,e⟩)
    · refine ⟨![a,b], ⟨?_,?_⟩, by simp [Fin.sum_univ_two]⟩ <;>
        intro i <;> fin_cases i <;> simp <;> linarith
    · refine ⟨![1-a,1-b], ⟨?_,?_⟩, ?_⟩
      · intro i; fin_cases i <;> simp <;> linarith
      · intro i; fin_cases i <;> simp <;> linarith
      · simp [Fin.sum_univ_two]
        rw [show z = x + y - (a • x + b • y) by rw [e]; abel]
        module

theorem triangle_area (x y : E 2) :
    volume.real (convexHull ℝ {0,x,y}) =
      ‖x‖ * ‖y‖ * sin (InnerProductGeometry.angle x y) / 2 := by
  let : Fact (finrank ℝ (E 2) = 2) := ⟨finrank_euclideanSpace_fin⟩
  let o := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation
  let T : Set (E 2) := convexHull ℝ {0,x,y}
  let U := (fun z => x+y-z) ⁻¹' T
  have vol : volume (T ∪ U) = ENNReal.ofReal |o.areaForm x y| := by
    rw [← split_para, ← o.measure_eq_volume, AlternatingMap.measure_parallelepiped,
      o.areaForm_to_volumeForm]
  have det : ‖x‖ * ‖y‖ * sin (InnerProductGeometry.angle x y) = |o.areaForm x y| := by
    rw [mul_comm, InnerProductGeometry.sin_angle_mul_norm_mul_norm,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ← o.inner_sq_add_areaForm_sq,
      ← sq, add_sub_cancel_left, Real.sqrt_sq_eq_abs]
  rw [det]
  by_cases h : o.areaForm x y = 0
  · rw [h, abs_zero, ENNReal.ofReal_zero] at vol
    have ht : volume T = 0 := measure_mono_null subset_union_left vol
    change volume.real T = _
    simp [measureReal_def, ht, h]
  have hd : AEDisjoint volume T U := by
    have hn : volume (segment ℝ x y) = 0 := by
      rw [← measure_preimage_add volume x]
      have e := segment_translate_preimage ℝ x 0 (y-x)
      rw [add_zero, add_sub_cancel] at e
      rw [e, radial_null]
    apply measure_mono_null _ hn
    rintro z ⟨hz,hu⟩
    obtain ⟨a,b,ha,hb,hab,e⟩ := (triangle_coords x y z).mp hz
    obtain ⟨c,d,hc,hd,hcd,f⟩ := (triangle_coords x y (x+y-z)).mp hu
    rw [← e] at f
    have he := congrArg (o.areaForm (x-y)) f
    simp only [map_add, map_sub, map_smul, LinearMap.sub_apply, o.areaForm_apply_self,
      o.areaForm_swap y x, smul_eq_mul] at he
    have eq : c+d = 2-(a+b) := mul_right_cancel₀ h (by linarith)
    exact ⟨a,b,ha,hb,by linarith,e⟩
  have hu : volume U = volume T := by
    change volume (Neg.neg ⁻¹' ((fun z => x+y+z) ⁻¹' T)) = _
    have e := (LinearIsometryEquiv.neg ℝ (E := E 2)).measurePreserving
    exact (e.measure_preimage (s := (fun z => x+y+z) ⁻¹' T)
      ((show IsCompact T from Set.Finite.isCompact_convexHull ℝ (by simp)).measurableSet.preimage
        (by fun_prop)).nullMeasurableSet).trans (measure_preimage_add volume _ _)
  have hc : IsCompact T := Set.Finite.isCompact_convexHull ℝ (by simp)
  have hm : MeasurableSet U := hc.measurableSet.preimage (by fun_prop)
  have hv := measureReal_union₀ hm.nullMeasurableSet hd hc.measure_lt_top.ne
    (hu.trans_ne hc.measure_lt_top.ne)
  simp only [measureReal_def, vol, ENNReal.toReal_ofReal (abs_nonneg _), hu] at hv
  change (volume T).toReal = _
  linarith

theorem area_of_cyclic (cycle_exists : Spec.cyclic) : Spec.area := by
  intro P R hP h0 hm hr
  exact area_of_cycle (cycle_exists P hP h0) (fun x y _ => triangle_area x y) hm hr


open scoped RealInnerProductSpace

theorem full_span (h : (0 : E 2) ∈ interior P) : affineSpan ℝ P = ⊤ :=
  top_unique ((isOpen_interior.affineSpan_eq_top ⟨_,h⟩).symm.le.trans
    (affineSpan_mono ℝ interior_subset))

theorem full_dim (h : (0 : E 2) ∈ interior P) : affineDim P = 2 := by
  unfold affineDim
  rw [full_span h, AffineSubspace.direction_top]
  simp [E]

theorem ray_edge (hp : IsPolytope P) (h0 : 0 ∈ interior P) {x : E 2} (hx : x ∈ P)
    (hne : x ≠ 0) : ∃ F, IsEdge P F ∧ ∃ y ∈ F, x ∈ segment ℝ 0 y := by
  classical
  obtain ⟨ι, hi, a, b, h⟩ := hp.1
  have pres : ∀ z, z ∈ P ↔ z ∈ affineSpan ℝ P ∧ z ∈ rowPolyhedron a b := by
    simp [full_span h0, ← h]
  obtain ⟨S, hs⟩ := delete_redundant_rows pres
  have pos (i : S) : 0 < b i := by
    simpa using hs.strict hp.1.convex (interior_subset_intrinsicInterior h0) i
  have mem (z : E 2) : z ∈ P ↔ ∀ i : S, ⟪a i, z⟫ ≤ b i := by
    simpa [full_span h0, rowPolyhedron] using hs.1 z
  have ex : ∃ i : S, 0 < ⟪a i, x⟫ := by
    by_contra! no
    obtain ⟨C,hC⟩ := hp.2.exists_norm_le
    have hc := (norm_nonneg _).trans (hC x hx)
    have nx := norm_pos_iff.mpr hne
    let r := (C+1)/‖x‖
    have hr : 0 < r := by unfold r; positivity
    have hrx : r • x ∈ P := by
      apply (mem _).mpr
      intro i
      rw [real_inner_smul_right]
      exact (mul_nonpos_of_nonneg_of_nonpos hr.le (no i)).trans (pos i).le
    have he := hC _ hrx
    rw [norm_smul, Real.norm_of_nonneg hr.le, show r * ‖x‖ = C+1 from div_mul_cancel₀ _ nx.ne'] at he
    linarith
  obtain ⟨j,hj⟩ := ex
  let _ := Fintype.ofFinite S
  let f (i : S) := ⟪a i, x⟫ / b i
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ f ⟨j,Finset.mem_univ _⟩
  have hfi : 0 < f i := (div_pos hj (pos j)).trans_le (hi j (Finset.mem_univ _))
  have hle : f i ≤ 1 := (div_le_one (pos i)).mpr ((mem x).mp hx i)
  have hy : (f i)⁻¹ • x ∈ P := by
    apply (mem _).mpr
    intro k
    rw [real_inner_smul_right, inv_mul_le_iff₀ hfi]
    exact (div_le_iff₀ (pos k)).mp (hi k (Finset.mem_univ _))
  obtain ⟨hf,hn,_,hd⟩ := hs.row_facet hp.1.convex ⟨x,hx⟩ i
  rw [full_dim h0] at hd
  refine ⟨_, ⟨hf,hn,Nat.succ.inj hd⟩, (f i)⁻¹ • x, ⟨hy,?_⟩,
    1-f i,f i,sub_nonneg.mpr hle,hfi.le,by ring,?_⟩
  · rw [real_inner_smul_right, ← mul_right_inj' hfi.ne', mul_inv_cancel_left₀ hfi.ne']
    exact (div_mul_cancel₀ _ (pos i).ne').symm
  · simp [smul_smul, hfi.ne']

theorem ray_unique (hp : IsPolytope P) (h0 : 0 ∈ interior P) {F G : Set (E 2)}
    (hf : IsEdge P F) (hg : IsEdge P G) {x y z : E 2}
    (hx : x ∈ F) (hy : y ∈ G) (hz : z ≠ 0)
    (h : z ∈ segment ℝ 0 x) (k : z ∈ segment ℝ 0 y) : x = y := by
  obtain ⟨_,a,_,ha,_,e⟩ := h
  obtain ⟨_,b,_,hb,_,f⟩ := k
  simp only [smul_zero,zero_add] at e f
  have pa := ha.lt_of_ne (by rintro rfl; simp [hz.symm] at e)
  have pb := hb.lt_of_ne (by rintro rfl; simp [hz.symm] at f)
  have step {s t : ℝ} {u w : E 2} {H : Set (E 2)} (hh : IsEdge P H)
      (hu : u ∈ P) (hw : w ∈ H) (hs : 0 < s) (ht : 0 < t)
      (eq : s • u = t • w) : t ≤ s := by
    by_contra! lt
    apply GPolygonEdgeDirections.avoids hp h0 hh
    apply hh.1.2.left_mem_of_mem_openSegment (interior_subset h0) hu hw
    refine ⟨1-s/t,s/t,sub_pos.mpr ((div_lt_one ht).mpr lt),div_pos hs ht,by ring,?_⟩
    rw [smul_zero, zero_add, div_eq_inv_mul, mul_smul, eq, inv_smul_smul₀ ht.ne']
  have eq := e.trans f.symm
  have ab := le_antisymm (step hf (hg.1.2.subset hy) hx pb pa eq.symm)
    (step hg (hf.1.2.subset hx) hy pa pb eq)
  subst b
  exact smul_right_injective _ pa.ne' eq

theorem sector_iff {i : Fin m} {z : E 2} : z ∈ sector v i ↔
    ∃ x ∈ segment ℝ (v i) (v (finRotate m i)), z ∈ segment ℝ 0 x := by
  simp only [sector, convexHull_insert (insert_nonempty _ _), convexHull_pair,
    convexJoin_singleton_left, mem_iUnion, exists_prop]

theorem cycle_of_order (hp : IsPolytope P) (h0 : 0 ∈ interior P)
    (hv : BijOn v univ (P.extremePoints ℝ))
    (he : BijOn (fun i => segment ℝ (v i) (v (finRotate m i))) univ {F | IsEdge P F})
    (ha : ∀ i, gap v i ∈ Ioo 0 π) (hs : ∑ i, gap v i = 2 * π) : Cycle P v := by
  have hm : 3 ≤ m := by
    by_contra! lt
    interval_cases m <;> simp [Fin.sum_univ_succ] at hs
    · linarith [(ha 0).2, pi_pos]
    · linarith [(ha 0).2, (ha 1).2]
  let F (i : Fin m) := segment ℝ (v i) (v (finRotate m i))
  have edge (i : Fin m) : IsEdge P (F i) := he.mapsTo (mem_univ i)
  refine ⟨hm,hv,he,ha,hs,?_,?_⟩
  · ext z
    rw [mem_iUnion]
    constructor
    · rintro ⟨i,hi⟩
      obtain ⟨x,hx,hz⟩ := sector_iff.mp hi
      exact hp.1.convex.segment_subset (interior_subset h0) ((edge i).1.2.subset hx) hz
    · intro hz
      by_cases h : z = 0
      · subst z
        let i : Fin m := ⟨0,by omega⟩
        exact ⟨i,sector_iff.mpr ⟨v i, left_mem_segment _ _ _, left_mem_segment _ _ _⟩⟩
      obtain ⟨G,hG,x,hx,k⟩ := ray_edge hp h0 hz h
      obtain ⟨i,_,rfl⟩ := he.surjOn hG
      exact ⟨i,sector_iff.mpr ⟨x,hx,k⟩⟩
  · rintro i j hij z ⟨hi,hj⟩
    by_cases h : z = 0
    · subst z
      exact Or.inl (left_mem_segment _ _ _)
    obtain ⟨x,hx,hzx⟩ := sector_iff.mp hi
    obtain ⟨y,hy,hzy⟩ := sector_iff.mp hj
    have eq := ray_unique hp h0 (edge i) (edge j) hx hy h hzx hzy
    subst y
    rw [← insert_endpoints_openSegment] at hx
    rcases hx with rfl | rfl | ho
    · exact Or.inl hzx
    · exact Or.inr hzx
    · have sub : F i ⊆ F j := (edge j).1.1.segment_subset
        ((edge j).1.2.left_mem_of_mem_openSegment (hv.mapsTo (mem_univ i)).1
          (hv.mapsTo (mem_univ _)).1 hy ho)
        ((edge j).1.2.right_mem_of_mem_openSegment (hv.mapsTo (mem_univ i)).1
          (hv.mapsTo (mem_univ _)).1 hy ho)
      have ne : F i ≠ F j := fun e => hij (he.injOn (mem_univ i) (mem_univ j) e)
      have d := (face_nested (edge j).1 (edge i).1 sub).dim_lt (edge j).1.1 (edge i).2.1 ne
      rw [(edge i).2.2,(edge j).2.2] at d
      exact False.elim (lt_irrefl _ d)

/-- Assembly from the four properties of a cyclic enumeration. -/
theorem cyclic_of_ordering
    (order : ∀ Q : Set (E 2), IsPolytope Q → 0 ∈ interior Q →
      ∃ (n : ℕ) (u : Fin n → E 2),
        BijOn u univ (Q.extremePoints ℝ) ∧
        BijOn (fun i => segment ℝ (u i) (u (finRotate n i))) univ {F | IsEdge Q F} ∧
        (∀ i, gap u i ∈ Ioo 0 π) ∧ ∑ i, gap u i = 2 * π) : Spec.cyclic := by
  intro Q hQ h0
  obtain ⟨n,u,hv,he,ha,hs⟩ := order Q hQ h0
  exact ⟨n,u,cycle_of_order hQ h0 hv he ha hs⟩

/-- The consecutive pairs in angular order give precisely the edges of the polygon. -/
theorem cyclic : Spec.cyclic := by
  apply cyclic_of_ordering
  intro Q hQ h0
  obtain ⟨hf, hz, hr, hw, edges⟩ := GPolygonEdgeDirections.directions Q hQ h0
  obtain ⟨n, u, hv, pairs, ha, hs⟩ :=
    GPolygonAngularOrder.angularOrder (Q.extremePoints ℝ) hf hz hr hw
  exact ⟨n, u, hv, edges.comp pairs, ha, hs⟩

/-- Sharp area bound and equality case for at most six edges. -/
theorem area : Spec.area := area_of_cyclic cyclic

end A056.Geometry.GPolygonArea
