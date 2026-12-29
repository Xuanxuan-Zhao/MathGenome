import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GPolygonEdgeDirections
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GFacets
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Strict.Extreme

noncomputable section
open Set Filter Topology
open scoped RealInnerProductSpace
namespace A056.Geometry.GPolygonEdgeDirections

variable {P F : Set (E 2)} {x y z : E 2}

theorem finite_vertices (hp : IsPolyhedron P) : (P.extremePoints ℝ).Finite := by
  obtain ⟨ι, _, a, b, rfl⟩ := hp
  refine Set.Finite.of_injOn (f := activeIndices a b) (mapsTo_univ _ _) ?_ (finite_univ)
  intro x hx y hy he
  have hs : IsFace (rowPolyhedron a b) {y} :=
    ⟨convex_singleton _, isExtreme_singleton.mpr hy⟩
  exact (activeFace_least hy.1).2.2 _ hs rfl
    ⟨hx.1, fun i hi => show i ∈ activeIndices a b x by rwa [he]⟩

theorem hull (hp : IsPolytope P) : convexHull ℝ (P.extremePoints ℝ) = P := by
  have hc := Metric.isCompact_iff_isClosed_bounded.mpr ⟨hp.1.isClosed, hp.2⟩
  rw [← ((finite_vertices hp.1).isClosed_convexHull ℝ).closure_eq]
  exact closure_convexHull_extremePoints hc hp.1.convex

def D (x y : E 2) : ℝ := x 0 * y 1 - x 1 * y 0

@[simp] theorem diag (x : E 2) : D x x = 0 := by unfold D; ring

theorem flip (x y : E 2) : D x y = -D y x := by unfold D; ring

theorem expand (x y z : E 2) : D z y • x + D x z • y = D x y • z := by
  ext i
  fin_cases i <;> simp [D] <;> ring

theorem lin (x : E 2) : IsLinearMap ℝ (D x) := by
  constructor
  · intro a b; simp [D]; ring
  · intro a b; simp [D]; ring

theorem positive (hp : IsPolytope P) (h0 : 0 ∈ interior P) (w : E 2) (hw : w ≠ 0) :
    ∃ x ∈ P.extremePoints ℝ, 0 < D w x := by
  by_contra! h
  have hh : P ⊆ {x | D w x ≤ 0} := by
    have hs : P.extremePoints ℝ ⊆ {x | D w x ≤ 0} := fun _ hx => h _ hx
    exact hull hp ▸ (show convexHull ℝ (P.extremePoints ℝ) ⊆ _ from
      convexHull_min hs (convex_halfSpace_le (lin w) 0))
  let u : E 2 := !₂[-w 1, w 0]
  have ht : Tendsto (fun t : ℝ => t • u) (𝓝 0) (𝓝 0) :=
    (continuous_id.smul continuous_const).tendsto' _ _ (by simp)
  obtain ⟨t,htp,htm⟩ := (ht.eventually (mem_interior_iff_mem_nhds.mp h0)).exists_gt
  have hn : 0 < w 0 ^ 2 + w 1 ^ 2 := by
    by_contra! hne
    apply hw
    ext i
    fin_cases i <;> simp <;> nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
  have hl : D w (t • u) ≤ 0 := hh htm
  simp [D,u] at hl
  nlinarith [mul_pos htp hn]

theorem ray (h0 : (0 : E 2) ∈ P) (hx : x ∈ P.extremePoints ℝ)
    (hy : y ∈ P.extremePoints ℝ) (t : ℝ) (ht : 0 < t) (he : t • x = y) : x = y := by
  rcases lt_trichotomy t 1 with h|h|h
  · exact hy.2 hx.1 h0 ⟨t,1-t,ht,by linarith,by ring,by simpa using he⟩
  · simpa [h] using he
  · apply Eq.symm
    apply hx.2 hy.1 h0
    refine ⟨1/t,1-1/t,by positivity,sub_pos.mpr ((div_lt_one ht).mpr h),by ring,?_⟩
    rw [← he, smul_zero, add_zero, smul_smul, div_mul_cancel₀ _ ht.ne', one_smul]

theorem endpoint (hc : Convex ℝ P) (h0 : (0 : E 2) ∈ P)
    (hx : x ∈ P.extremePoints ℝ) (hy : y ∈ P) (hz : z ∈ P)
    {a b d : ℝ} (hd : 0 < d) (hs : d ≤ a + b) (hb : b ≤ 0)
    (he : a • x + b • y = d • z) : z = x := by
  rcases (show d ≤ a by linarith).eq_or_lt with heq|hlt
  · have h : b = 0 := by linarith
    rw [h, zero_smul, add_zero, ← heq] at he
    exact (smul_right_injective _ hd.ne' he).symm
  have ha : 0 < a := hd.trans hlt
  have hda : 0 < a - d := by linarith
  have hm : (-b / (a-d)) • y ∈ P := by
    have h := hc hy h0 (div_nonneg (neg_nonneg.mpr hb) hda.le)
      (show 0 ≤ 1 - (-b / (a-d)) from sub_nonneg.mpr ((div_le_one hda).mpr (by linarith))) (by ring)
    simpa using h
  apply hx.2 hz hm
  refine ⟨d/a,(a-d)/a,by positivity,by positivity,by field_simp; ring,?_⟩
  apply smul_right_injective _ ha.ne'
  dsimp only
  rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ ha.ne',
    mul_div_cancel₀ _ ha.ne', smul_smul, mul_div_cancel₀ _ hda.ne', ← he, neg_smul]
  abel

theorem chord (x y z : E 2) : D (x-y) z = D z y + D x z := by simp [D]; ring

theorem chord_left (x y : E 2) : D (x-y) x = D x y := by rw [chord,diag,add_zero]
theorem chord_right (x y : E 2) : D (x-y) y = D x y := by rw [chord,diag,zero_add]

theorem beyond (hc : Convex ℝ P) (h0 : (0 : E 2) ∈ P)
    (hx : x ∈ P.extremePoints ℝ) (hy : y ∈ P.extremePoints ℝ)
    (hd : 0 < D x y) (hz : z ∈ P) (hs : D x y ≤ D (x-y) z) :
    z = x ∨ z = y ∨ (0 < D x z ∧ 0 < D z y) := by
  rw [chord] at hs
  by_cases h : 0 < D x z
  · by_cases k : 0 < D z y
    · exact .inr (.inr ⟨h,k⟩)
    exact .inr (.inl (endpoint hc h0 hy hx.1 hz hd (by rwa [add_comm]) (le_of_not_gt k)
      (by rw [add_comm]; exact expand x y z)))
  exact .inl (endpoint hc h0 hx hy.1 hz hd hs (le_of_not_gt h) (expand x y z))

theorem on_chord (hc : Convex ℝ P) (h0 : (0 : E 2) ∈ P)
    (hx : x ∈ P.extremePoints ℝ) (hy : y ∈ P.extremePoints ℝ)
    (hd : 0 < D x y) (hz : z ∈ P) (hs : D (x-y) z = D x y) :
    z ∈ segment ℝ x y := by
  rcases beyond hc h0 hx hy hd hz hs.ge with rfl|rfl|⟨h,k⟩
  · exact left_mem_segment _ _ _
  · exact right_mem_segment _ _ _
  rw [chord] at hs
  refine ⟨D z y / D x y, D x z / D x y, by positivity, by positivity,
    by rw [← add_div, hs, div_self hd.ne'], ?_⟩
  apply smul_right_injective _ hd.ne'
  dsimp only
  rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hd.ne', mul_div_cancel₀ _ hd.ne',
    expand]

theorem edge (hp : IsPolytope P) (h0 : (0 : E 2) ∈ P)
    (hx : x ∈ P.extremePoints ℝ) (hy : y ∈ P.extremePoints ℝ)
    (hd : 0 < D x y) (hn : ¬ ∃ z ∈ P.extremePoints ℝ, 0 < D x z ∧ 0 < D z y) :
    IsEdge P (segment ℝ x y) := by
  have hc := hp.1.convex
  have hl : P.extremePoints ℝ ⊆ {z | D (x-y) z ≤ D x y} := by
    intro z hz
    change D (x-y) z ≤ D x y
    by_contra! h
    rcases beyond hc h0 hx hy hd hz.1 h.le with rfl|rfl|k
    · exact h.ne (chord_left _ _).symm
    · exact h.ne (chord_right _ _).symm
    · exact hn ⟨z,hz,k⟩
  have bound := convexHull_min hl (convex_halfSpace_le (lin (x-y)) (D x y))
  rw [hull hp] at bound
  have hne : x ≠ y := by rintro rfl; simp at hd
  refine ⟨⟨convex_segment _ _, hc.segment_subset hx.1 hy.1, ?_⟩,
    ⟨x,left_mem_segment _ _ _⟩, ?_⟩
  · rintro u hu v hv _ ⟨a,b,ha,hb,hab,rfl⟩ ⟨c,d,hc',hd',hcd,he⟩
    apply on_chord hc h0 hx hy hd hu
    have e := congrArg (D (x-y)) he
    simp only [(lin (x-y)).map_add, (lin (x-y)).map_smul, smul_eq_mul,
      chord_left, chord_right] at e
    have h1 : D (x-y) u ≤ D x y := bound hu
    have h2 : D (x-y) v ≤ D x y := bound hv
    apply h1.eq_or_lt.resolve_right
    intro h
    nlinarith [mul_lt_mul_of_pos_left h hc', mul_le_mul_of_nonneg_left h2 hd'.le,
      congrArg (· * D x y) hab, congrArg (· * D x y) hcd]
  · unfold affineDim
    rw [← convexHull_pair, affineSpan_convexHull, direction_affineSpan, vectorSpan_pair,
      vsub_eq_sub, finrank_span_singleton (sub_ne_zero.mpr hne)]

theorem empty_cone (hc : Convex ℝ P) (h0 : (0 : E 2) ∈ P)
    (hx : x ∈ P) (hy : y ∈ P) (hd : 0 < D x y)
    (hs : ∀ z ∈ P, D (x-y) z ≤ D x y) :
    ¬ ∃ z ∈ P.extremePoints ℝ, 0 < D x z ∧ 0 < D z y := by
  rintro ⟨z,hz,h,k⟩
  let s := D z y + D x z
  have hsp : 0 < s := add_pos k h
  have hsd : s ≤ D x y := by simpa only [chord] using hs z hz.1
  let q := (D z y / s) • x + (D x z / s) • y
  have hq : q ∈ openSegment ℝ x y :=
    ⟨_,_,div_pos k hsp,div_pos h hsp,by rw [← add_div]; exact div_self hsp.ne',rfl⟩
  have hzq : z ∈ segment ℝ q 0 := by
    refine ⟨s / D x y, 1 - s / D x y, (div_pos hsp hd).le,
      sub_nonneg.mpr ((div_le_one hd).mpr hsd),by ring,?_⟩
    apply smul_right_injective _ hd.ne'
    dsimp only [q]
    rw [smul_zero,add_zero,smul_smul,mul_div_cancel₀ _ hd.ne',smul_add,
      smul_smul,smul_smul,mul_div_cancel₀ _ hsp.ne',mul_div_cancel₀ _ hsp.ne',expand]
  rcases (mem_extremePoints_iff_forall_segment.mp hz).2 q
    (hc.segment_subset hx hy (openSegment_subset_segment _ _ _ hq)) 0 h0 hzq with e|e
  · have ex := hz.2 hx hy (e ▸ hq)
    rw [← ex,diag] at h
    exact lt_irrefl _ h
  · simp [← e,D] at h

theorem support_identity {u : E 2} (he : ⟪u,x⟫ = ⟪u,y⟫) (z : E 2) :
    D (x-y) z * ⟪u,x⟫ = D x y * ⟪u,z⟫ := by
  have e := congrArg (fun v => ⟪u,v⟫) (expand x y z)
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_smul_right, ← he, ← add_mul, ← chord] at e
  exact e

theorem two_vertices (hp : IsPolytope P) (hf : IsEdge P F) :
    (F.extremePoints ℝ).Nontrivial := by
  have hF : IsPolytope F := ⟨face_polyhedral hp.1 hf.1, hp.2.subset hf.1.2.subset⟩
  have hk := Metric.isCompact_iff_isClosed_bounded.mpr ⟨hF.1.isClosed,hF.2⟩
  obtain ⟨u,hu⟩ := hk.extremePoints_nonempty hf.2.1
  apply Set.not_subsingleton_iff.mp
  intro hs
  have e := hull hF
  rw [hs.eq_singleton_of_mem hu,convexHull_singleton] at e
  have hh := hf.2.2
  rw [← e] at hh
  rw [affineDim, direction_affineSpan, vectorSpan_singleton] at hh
  simp at hh

theorem avoids (hp : IsPolytope P) (h0 : 0 ∈ interior P) (hf : IsEdge P F) :
    0 ∉ F := by
  intro h
  have hself : IsFace P P := ⟨hp.1.convex, IsExtreme.rfl⟩
  have he := Set.Subset.antisymm hf.1.2.subset
    (hself.subset_of_intrinsicInterior_mem hf.1 (interior_subset_intrinsicInterior h0) h)
  have hspan : affineSpan ℝ P = ⊤ :=
    top_unique ((isOpen_interior.affineSpan_eq_top ⟨_,h0⟩).symm.le.trans
      (affineSpan_mono ℝ interior_subset))
  have hdim := hf.2.2
  rw [he, affineDim, hspan, AffineSubspace.direction_top] at hdim
  simp [E] at hdim

theorem supported_pair (hp : IsPolytope P) (h0 : 0 ∈ interior P) (hf : IsEdge P F)
    (hx : x ∈ F) (hy : y ∈ F) :
    ∃ u : E 2, 0 < ⟪u,x⟫ ∧ ⟪u,x⟫ = ⟪u,y⟫ ∧
      (∀ z ∈ P, ⟪u,z⟫ ≤ ⟪u,x⟫) ∧ (∀ z ∈ F, ⟪u,z⟫ = ⟪u,x⟫) := by
  obtain ⟨u,he⟩ := face_exposed hp.1 hf.1 hf.2.1
  have he' : ∀ z ∈ F, ∀ v ∈ P, ⟪u,v⟫ ≤ ⟪u,z⟫ :=
    fun z hz => (show z ∈ exposedFace P u from he ▸ hz).2
  have heq : ∀ z ∈ F, ⟪u,z⟫ = ⟪u,x⟫ := fun z hz =>
    le_antisymm (he' x hx z (hf.1.2.subset hz)) (he' z hz x (hf.1.2.subset hx))
  refine ⟨u, ?_, (heq y hy).symm, he' x hx, heq⟩
  by_contra! h
  apply avoids hp h0 hf
  rw [he]
  refine ⟨interior_subset h0, fun z hz => ?_⟩
  rw [inner_zero_right]
  exact (he' x hx z hz).trans h

theorem orient (hp : IsPolytope P) (h0 : 0 ∈ interior P) (hf : IsEdge P F) :
    ∃ x ∈ F.extremePoints ℝ, ∃ y ∈ F.extremePoints ℝ, 0 < D x y := by
  obtain ⟨x,hx,y,hy,hne⟩ := two_vertices hp hf
  rcases lt_trichotomy 0 (D x y) with h|h|h
  · exact ⟨x,hx,y,hy,h⟩
  · obtain ⟨u,hu,he,-⟩ := supported_pair hp h0 hf hx.1 hy.1
    obtain ⟨z,_,hz⟩ := positive hp h0 (x-y) (sub_ne_zero.mpr hne)
    have e := support_identity he z
    rw [← h,zero_mul] at e
    exact absurd e (mul_pos hz hu).ne'
  · exact ⟨y,hy,x,hx,by rw [flip]; exact neg_pos.mpr h⟩

theorem ordered_unique {u v : E 2} (hx : x ∈ P.extremePoints ℝ)
    (hy : y ∈ P.extremePoints ℝ) (hu : u ∈ P) (hv : v ∈ P)
    (hd : 0 < D x y) (hk : 0 < D u v) (he : segment ℝ x y = segment ℝ u v) :
    (x,y) = (u,v) := by
  have ha := (mem_extremePoints_iff_forall_segment.mp hx).2 u hu v hv
    (he ▸ left_mem_segment ℝ x y)
  have hb := (mem_extremePoints_iff_forall_segment.mp hy).2 u hu v hv
    (he ▸ right_mem_segment ℝ x y)
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
  · simp at hd
  · rfl
  · rw [flip] at hk; linarith
  · simp at hd

theorem directions : Spec.directions := by
  intro P hp h0
  have hc := hp.1.convex
  have hz : (0 : E 2) ∈ P := interior_subset h0
  refine ⟨finite_vertices hp.1, disjoint_left.mp (disjoint_interior_extremePoints P) h0,
    fun _ hx _ hy => ray hz hx hy, positive hp h0, ?_, ?_, ?_⟩
  · rintro ⟨x,y⟩ ⟨hx,hy,hd,hn⟩
    exact edge hp hz hx hy hd hn
  · rintro ⟨x,y⟩ ⟨hx,hy,hd,_⟩ ⟨u,v⟩ ⟨hu,hv,hk,_⟩ he
    exact ordered_unique hx hy hu.1 hv.1 hd hk he
  · intro F hf
    change IsEdge P F at hf
    obtain ⟨x,hx,y,hy,hd⟩ := orient hp h0 hf
    have hx' := hf.1.2.extremePoints_subset_extremePoints hx
    have hy' := hf.1.2.extremePoints_subset_extremePoints hy
    obtain ⟨u,hu,he,hb,heq⟩ := supported_pair hp h0 hf hx.1 hy.1
    have hl : ∀ z ∈ P, D (x-y) z ≤ D x y := by
      intro z hz'
      apply le_of_mul_le_mul_right _ hu
      rw [support_identity he]
      exact mul_le_mul_of_nonneg_left (hb z hz') hd.le
    refine ⟨(x,y), ⟨hx',hy',hd,empty_cone hc hz hx'.1 hy'.1 hd hl⟩,
      Set.Subset.antisymm (hf.1.1.segment_subset hx.1 hy.1) ?_⟩
    intro z hzf
    apply on_chord hc hz hx' hy' hd (hf.1.2.subset hzf)
    apply mul_right_cancel₀ hu.ne'
    rw [support_identity he,heq z hzf]

end A056.Geometry.GPolygonEdgeDirections
