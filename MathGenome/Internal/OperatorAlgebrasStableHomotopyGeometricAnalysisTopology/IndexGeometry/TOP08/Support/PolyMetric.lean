import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.PolyMetric
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.Refine
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Affine

noncomputable section
open Classical Filter Topology
open scoped ContDiff
namespace IndexGeometry.TOP08.PolyMetric
open Refinement Structures
variable {E F X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace X]

lemma compact_hull (s : Finset E) : IsCompact (hull s) :=
  s.finite_toSet.isCompact_convexHull ℝ

lemma compact_poly {P : Set E} (h : Poly P) : IsCompact P := by
  obtain ⟨T,ht,rfl⟩ := h
  exact ht.isCompact_biUnion fun s _ => compact_hull s

/-- In a simplex of the product triangulation, the vertices off the
diagonal span a compact face disjoint from the diagonal. For a point
on a segment from (z,z) to that face, both the broken path length
and the endpoint distance scale by the same segment parameter. -/
private lemma split_face {K : Mesh (E × E)} {A : Set (E × E)}
    (ha : Respects K A) {s : Finset (E × E)} (hs : s ∈ K.faces)
    (hd : ∀ p ∈ hull s, p ∈ A ↔ p.1 = p.2) :
    ∀ᶠ C : ℝ in atTop, ∀ p ∈ hull s, C * dist p.1 p.2 < 1 →
      ∃ z : E, (z,z) ∈ hull s ∧ dist p.1 z + dist p.2 z ≤ C * dist p.1 p.2 := by
  let t := s.filter fun p => p ∉ A
  let u := s.filter fun p => p ∈ A
  have ht : t ⊆ s := Finset.filter_subset _ _
  have hu : u ⊆ s := Finset.filter_subset _ _
  have bad : ∀ p ∈ hull t, p.1 ≠ p.2 := by
    intro p hp he
    have hm := (hd p (hull_mono ht hp)).mpr he
    rw [← ha] at hm
    obtain ⟨r,hr,hpr⟩ := Set.mem_iUnion₂.mp hm
    letI : DecidableEq (E × E) := fun a b => Classical.propDecidable (a = b)
    have hi : t ∩ r = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro q hq
      obtain ⟨h1,h2⟩ := Finset.mem_inter.mp hq
      exact (Finset.mem_filter.mp h1).2 (hr.2 (subset_convexHull ℝ (r : Set (E × E)) h2))
    have hh : p ∈ hull t ∩ hull r := ⟨hp,hpr⟩
    rw [K.meet t (K.down hs ht) r hr.1] at hh
    change p ∈ hull (t ∩ r) at hh
    rw [hi] at hh
    simp [hull] at hh
  have good : ∀ p ∈ hull u, p.1 = p.2 := by
    intro p hp
    exact convexHull_min (s := (u : Set (E × E))) (t := {q : E × E | q.1 = q.2})
      (fun q hq => (hd q (subset_convexHull ℝ (s : Set (E × E)) (hu hq))).mp
        (Finset.mem_filter.mp hq).2)
      (by intro x hx y hy a b _ _ _; change x.1 = x.2 at hx; change y.1 = y.2 at hy
          change a • x.1 + b • y.1 = a • x.2 + b • y.2
          rw [hx,hy]) hp
  have eq : (s : Set (E × E)) = (u : Set (E × E)) ∪ (t : Set (E × E)) := by
    ext p
    simp only [Set.mem_union,Finset.mem_coe,u,t,Finset.mem_filter]
    tauto
  obtain ⟨B,hB⟩ := (compact_hull s).exists_bound_of_continuousOn continuousOn_id
  have hb : ∀ p ∈ hull s, ‖p.1‖ ≤ B ∧ ‖p.2‖ ≤ B := by
    intro p hp
    exact max_le_iff.mp (hB p hp)
  obtain ⟨M,hM⟩ := (compact_hull t).bddAbove_image
    (f := fun p => (1 + 4 * B) / dist p.1 p.2)
    (continuousOn_const.div (continuous_fst.dist continuous_snd).continuousOn
      (fun p hp => dist_ne_zero.mpr (bad p hp)))
  filter_upwards [eventually_ge_atTop M] with C hC
  have est : ∀ p ∈ hull t, 1 + 4 * B ≤ C * dist p.1 p.2 := by
    intro p hp
    exact (div_le_iff₀ (dist_pos.mpr (bad p hp))).mp ((hM ⟨p,hp,rfl⟩).trans hC)
  intro p hp hsmall
  have hB0 := norm_nonneg p.1 |>.trans (hb p hp).1
  have hun : (u : Set (E × E)).Nonempty := by
    by_contra! h
    have he : (s : Set (E × E)) = ↑t := by simpa [h] using eq
    have hpt : p ∈ hull t := by unfold hull; rw [← he]; exact hp
    linarith [est p hpt]
  by_cases htn : (t : Set (E × E)).Nonempty
  · have hp' := hp
    rw [hull,eq,convexHull_union hun htn,mem_convexJoin] at hp'
    obtain ⟨⟨z,w⟩,hz,q,hq,hseg⟩ := hp'
    obtain rfl : z = w := good _ hz
    refine ⟨z,hull_mono hu hz,?_⟩
    rw [segment_eq_image] at hseg
    obtain ⟨r,hr,rfl⟩ := hseg
    have aux (x : E) : dist ((1-r) • z + r • x) z = r * dist x z := by
      rw [dist_eq_norm, show (1-r) • z + r • x - z = r • (x-z) by module,
        norm_smul, Real.norm_of_nonneg hr.1,dist_eq_norm]
    change dist ((1-r) • z + r • q.1) z + dist ((1-r) • z + r • q.2) z ≤
      C * dist ((1-r) • z + r • q.1) ((1-r) • z + r • q.2)
    rw [aux,aux,dist_add_left,dist_smul₀,Real.norm_of_nonneg hr.1,← mul_add,mul_left_comm C]
    apply mul_le_mul_of_nonneg_left _ hr.1
    obtain ⟨h1,h2⟩ := hb q (hull_mono ht hq)
    have h3 : ‖z‖ ≤ B := (hb _ (hull_mono hu hz)).1
    linarith [est q hq,dist_le_norm_add_norm q.1 z,dist_le_norm_add_norm q.2 z]
  · have he : (s : Set (E × E)) = ↑u := by simpa [Set.not_nonempty_iff_eq_empty.mp htn] using eq
    have hd' := good p (by unfold hull; rw [← he]; exact hp)
    cases p with
    | mk x y =>
      change x = y at hd'
      subst y
      exact ⟨x,hp,by simp⟩

variable [FiniteDimensional ℝ E]

/-- Triangulate the product of the two polytopes compatibly with
its diagonal slice. The bend belongs to both polytopes. -/
lemma face_pair (s t : Finset E) :
    ∀ᶠ C : ℝ in atTop, ∀ x ∈ hull s, ∀ y ∈ hull t, C * dist x y < 1 →
      ∃ z ∈ hull s ∩ hull t, dist x z + dist y z ≤ C * dist x y := by
  let L := (LinearMap.fst ℝ E E - LinearMap.snd ℝ E E).toAffineMap
  obtain ⟨u,hu⟩ := slice_hull (s ×ˢ t) {0} L
  have hprod : hull (s ×ˢ t) = hull s ×ˢ hull t := by
    simp [hull,convexHull_prod]
  have hsub : hull u ⊆ hull (s ×ˢ t) := by rw [hu]; exact Set.inter_subset_left
  obtain ⟨K,hK,hA⟩ := common (E × E) _ {hull u}
    ⟨poly_hull (s ×ˢ t),Set.finite_singleton _,by
      rintro _ (rfl : _ = hull u); exact ⟨poly_hull _,hsub⟩⟩
  have hm : ∀ᶠ C : ℝ in atTop, ∀ r ∈ K.faces, ∀ p ∈ hull r, C * dist p.1 p.2 < 1 →
      ∃ z : E, (z,z) ∈ hull r ∧ dist p.1 z + dist p.2 z ≤ C * dist p.1 p.2 := by
    rw [eventually_all_finite K.fin]
    intro r hr
    apply split_face (hA _ (Set.mem_singleton _)).1 hr
    intro p hp
    have hps : p ∈ hull (s ×ˢ t) := hK ▸ in_space hr hp
    rw [hu,Set.mem_inter_iff,and_iff_right hps,Set.mem_preimage]
    change p.1 - p.2 ∈ hull ({0} : Finset E) ↔ _
    simp [hull,sub_eq_zero]
  filter_upwards [hm] with C hC
  intro x hx y hy hxy
  have hp : (x,y) ∈ space K := by rw [hK,hprod]; exact ⟨hx,hy⟩
  obtain ⟨r,hr,hpr⟩ := Set.mem_iUnion₂.mp hp
  obtain ⟨z,hz,hb⟩ := hC r hr _ hpr hxy
  have hz' := in_space hr hz
  rw [hK,hprod] at hz'
  exact ⟨z,⟨hz'.1,hz'.2⟩,hb⟩

lemma short_paths {P : Set E} (hp : Poly P) :
    ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ShortPaths P C ρ := by
  obtain ⟨T,hT,rfl⟩ := hp
  obtain ⟨C,hC,hm⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (hT.eventually_all.mpr fun s _ => hT.eventually_all.mpr fun t _ => face_pair s t)).exists
  refine ⟨C,1/C,hC,by positivity,?_⟩
  intro x hx y hy he
  obtain ⟨s,hs,hx⟩ := Set.mem_iUnion₂.mp hx
  obtain ⟨t,ht,hy⟩ := Set.mem_iUnion₂.mp hy
  obtain ⟨z,hz,hb⟩ := hm s hs t ht x hx y hy (by rw [mul_comm]; exact (lt_div_iff₀ hC).mp he)
  exact ⟨z,(convex_convexHull ℝ _).segment_subset hx hz.1 |>.trans (fun _ h => Set.mem_iUnion₂.mpr ⟨s,hs,h⟩),
    (convex_convexHull ℝ _).segment_subset hy hz.2 |>.trans (fun _ h => Set.mem_iUnion₂.mpr ⟨t,ht,h⟩),hb⟩

omit [FiniteDimensional ℝ E] in
/-- At a parameter strictly before the end, all sufficiently nearby
faces contain the current point. A face containing a nearby point
ahead therefore contains a whole right interval by convexity. -/
lemma segment_bound {T : Set (Finset E)} (ht : T.Finite) {P : Set E}
    (he : (⋃ s ∈ T, hull s) = P) {u : E → F} {ε : ℝ} (hc : ContinuousOn u P)
    (hd : ∀ s ∈ T, ∀ x ∈ hull s, ∃ D : E →L[ℝ] F,
      HasFDerivWithinAt u D (hull s) x ∧ ∀ v ∈ directions (hull s), ‖D v‖ ≤ ε * ‖v‖)
    {x y : E} (hs : segment ℝ x y ⊆ P) : dist (u x) (u y) ≤ ε * dist x y := by
  let g := (AffineMap.lineMap x y : ℝ → E)
  have hg : Continuous g := (AffineMap.lineMap x y : ℝ →ᵃ[ℝ] E).continuous_of_finiteDimensional
  have hm : Set.MapsTo g (Set.Icc 0 1) P := fun _ h => hs (lineMap_mem_segment ℝ x y h)
  have step : ∀ a ∈ Set.Ico (0 : ℝ) 1, ∃ v, HasDerivWithinAt (u ∘ g) v (Set.Ici a) a ∧
      ‖v‖ ≤ ε * ‖y-x‖ := by
    intro a ha
    have near : ∀ᶠ b in 𝓝[>] a, ∀ s ∈ T, g b ∈ hull s → g a ∈ hull s := by
      rw [ht.eventually_all]
      intro s _
      by_cases h : g a ∈ hull s
      · exact Eventually.of_forall fun _ _ => h
      · filter_upwards [hg.continuousWithinAt.preimage_mem_nhdsWithin
          ((compact_hull s).isClosed.isOpen_compl.mem_nhds h)] with b hb
        exact fun h' => False.elim (hb h')
    obtain ⟨b,hb,hab,hb1⟩ := (near.and
      (Eventually.and self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ha.2)) :
        ∀ᶠ b in 𝓝[>] a, b ∈ Set.Ioi a ∧ b < 1)).exists
    have hbp := hm (show b ∈ Set.Icc (0:ℝ) 1 from ⟨ha.1.trans (le_of_lt hab),hb1.le⟩)
    rw [← he] at hbp
    obtain ⟨s,hst,hbs⟩ := Set.mem_iUnion₂.mp hbp
    have has := hb s hst hbs
    obtain ⟨D,hD,hbnd⟩ := hd s hst _ has
    have maps : Set.MapsTo g (Set.Icc a b) (hull s) := by
      have cv := (convex_convexHull ℝ (s : Set E)).affine_preimage
        (AffineMap.lineMap x y : ℝ →ᵃ[ℝ] E)
      exact cv.ordConnected.out (show a ∈ g ⁻¹' hull s from has) hbs
    refine ⟨D (y-x),?_,hbnd _ ?_⟩
    · apply HasDerivWithinAt.mono_of_mem_nhdsWithin _ (Icc_mem_nhdsGE hab)
      simpa using hD.comp_hasDerivWithinAt a (AffineMap.hasDerivWithinAt_lineMap) maps
    · have hv : g b - g a ∈ directions (hull s) := AffineSubspace.vsub_mem_direction
        (subset_affineSpan ℝ _ hbs) (subset_affineSpan ℝ _ has)
      have eq : g b - g a = (b-a) • (y-x) := by
        simp only [g,AffineMap.lineMap_apply_module']; module
      rw [eq] at hv
      simpa [smul_smul,sub_ne_zero.mpr (ne_of_gt (show a < b from hab))] using
        (directions (hull s)).smul_mem (b-a)⁻¹ hv
  choose! v hv hbound using step
  have h := norm_image_sub_le_of_norm_deriv_right_le_segment
    (hc.comp hg.continuousOn hm) hv hbound 1 (Set.right_mem_Icc.mpr zero_le_one)
  rw [dist_comm,dist_comm x,dist_eq_norm,dist_eq_norm]
  simpa [g] using h

theorem metric : Specs.IndexGeometry.TOP08.PolyMetric.metric := by
  intro E _ _ _ P hp
  obtain ⟨C,ρ,hC,hρ,hp⟩ := short_paths hp
  refine ⟨C,ρ,hC,hρ,hp,?_⟩
  intro F _ _ _ K he u ε hε hc hd x hx y hy hr
  obtain ⟨z,hx',hy',hz⟩ := hp x hx y hy hr
  calc
    _ ≤ dist (u x) (u z) + dist (u y) (u z) := dist_triangle_right _ _ _
    _ ≤ ε * dist x z + ε * dist y z :=
      add_le_add (segment_bound K.fin he hc hd hx') (segment_bound K.fin he hc hd hy')
    _ ≤ _ := by rw [← mul_add,mul_comm C ε,mul_assoc]; exact mul_le_mul_of_nonneg_left hz hε

lemma affine_bound {P : Set E} {f : E → F} (hf : Piecewise P f) :
    ContinuousOn f P ∧ ∃ B ρ : ℝ, 0 < B ∧ 0 < ρ ∧
      ∀ x ∈ P, ∀ y ∈ P, dist x y < ρ → dist (f x) (f y) ≤ B * dist x y := by
  obtain ⟨T,ht,he,hf⟩ := hf
  have hh : ∀ s : ↥T, ∃ L : E →ᴬ[ℝ] F, Set.EqOn f L (hull s.val) := by
    intro s
    obtain ⟨L,hL⟩ := hf _ s.property
    exact ⟨⟨L,L.continuous_of_finiteDimensional⟩,hL⟩
  choose L hL using hh
  letI := ht.fintype
  have hc : ContinuousOn f P := by
    have eq : (⋃ s : ↥T, hull s.val) = P := by simpa only [Set.iUnion_subtype] using he
    rw [← eq]
    apply (locallyFinite_of_finite (fun s : ↥T => hull s.val)).continuousOn_iUnion
    · exact fun s => (compact_hull _).isClosed
    · exact fun s => (L s).continuous.continuousOn.congr (hL s)
  obtain ⟨ε,hε,hd⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (eventually_all.mpr fun s : ↥T => eventually_ge_atTop ‖(L s).contLinear‖)).exists
  have aux : ∀ x y, segment ℝ x y ⊆ P → dist (f x) (f y) ≤ ε * dist x y := by
    intro x y hs
    refine segment_bound ht he hc ?_ hs
    intro s hs x hx
    let i : ↥T := ⟨s,hs⟩
    exact ⟨(L i).contLinear, (L i).hasFDerivAt.hasFDerivWithinAt.congr (hL i) (hL i hx),
      fun v _ => (L i).contLinear.le_of_opNorm_le (hd i) v⟩
  obtain ⟨C,ρ,hC,hρ,hp⟩ := short_paths (P := P) ⟨T,ht,he⟩
  refine ⟨hc, ε*C,ρ,mul_pos hε hC,hρ,?_⟩
  intro x hx y hy hr
  obtain ⟨z,h1,h2,hz⟩ := hp x hx y hy hr
  apply (dist_triangle_right _ _ (f z)).trans
  apply (add_le_add (aux _ _ h1) (aux _ _ h2)).trans
  rw [← mul_add,mul_assoc]
  exact mul_le_mul_of_nonneg_left hz hε.le

variable [FiniteDimensional ℝ F]

lemma affine_bi {P : Set E} {Q : Set F} {f : E → F} {g : F → E}
    (hf : Piecewise P f) (hg : Piecewise Q g) (hm : Set.MapsTo f P Q)
    (hi : Set.LeftInvOn g f P) (x : E) (hx : x ∈ P) : BiAt P f x := by
  obtain ⟨hc,B,r,hB,hr,hb⟩ := affine_bound hf
  obtain ⟨_,C,t,hC,ht,hc'⟩ := affine_bound hg
  obtain ⟨U,hU,hu⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
    ((hc x hx).preimage_mem_nhdsWithin (Metric.ball_mem_nhds (f x) (half_pos ht)))
  refine ⟨U ∩ Metric.ball x (r/2),inter_mem hU (Metric.ball_mem_nhds x (half_pos hr)),
    C⁻¹,B,inv_pos.mpr hC,hB,?_⟩
  rintro y ⟨hy,hyU,hyr⟩ z ⟨hz,hzU,hzr⟩
  have hyt : dist (f y) (f x) < t/2 := hu ⟨hyU,hy⟩
  have hzt : dist (f z) (f x) < t/2 := hu ⟨hzU,hz⟩
  constructor
  · rw [inv_mul_le_iff₀ hC]
    simpa only [hi hy,hi hz] using hc' _ (hm hy) _ (hm hz)
      (by linarith [dist_triangle_right (f y) (f z) (f x)])
  · apply hb y hy z hz
    rw [Metric.mem_ball] at hyr hzr
    linarith [dist_triangle_right y z x]

theorem affine : Specs.IndexGeometry.TOP08.PolyMetric.affine := by
  intro E _ _ _ F _ _ _ P Q f g hf hg hm hn hi
  exact ⟨affine_bi hf hg hm hi.1,affine_bi hg hf hn hi.2⟩

section Stability
variable {P D : Set E} {A : Set (Patch X F)} {a b : Patch X F}
  {K L : Mesh E} {f h : E → X} {u : E → F} {δ : ℝ}

lemma directions_mono {S T : Set E} (h : S ⊆ T) : directions S ≤ directions T := by
  simp only [directions,direction_affineSpan]
  exact vectorSpan_mono ℝ h

lemma SmallChange.bound (hs : SmallChange L u δ) : BoundedOnPieces L u δ := by
  intro s hsl x hx
  obtain ⟨g,hg,hb⟩ := hs.2.2 s hsl x hx
  exact ⟨_,((hg.1.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt.congr_of_eventuallyEq hg.2 (hg.2.eq_of_nhdsWithin hx)),hb⟩

lemma lower_linear (V : Submodule ℝ E) (d : E →L[ℝ] F) (hi : Set.InjOn d V) :
    ∃ c : ℝ, 0 < c ∧ ∀ v ∈ V, c * ‖v‖ ≤ ‖d v‖ := by
  let l := d.toLinearMap.comp V.subtype
  have hin : Function.Injective l := fun x y he => Subtype.ext (hi x.property y.property he)
  obtain ⟨B,hB,hb⟩ := l.injective_iff_antilipschitz.mp hin
  have hp : 0 < (B : ℝ) := by exact_mod_cast hB
  refine ⟨(B : ℝ)⁻¹,inv_pos.mpr hp,?_⟩
  intro v hv
  rw [inv_mul_le_iff₀ hp]
  simpa [l] using hb.le_mul_dist (⟨v,hv⟩ : V) 0

def StrongAt (S : Set E) (w : E → F) (δ : ℝ) (x : E) : Prop :=
  ∃ g, ExtensionAt S w x g ∧ ∀ v ∈ directions S, v ≠ 0 → δ * ‖v‖ < ‖fderiv ℝ g x v‖

/-- The derivative of a single local extension remains bounded below
on the old tangent space near each point. Compactness makes the
threshold uniform before a subdivision is chosen. -/
lemma uniform_rank (S : Set E) (w : E → F) (hc : IsCompact D)
    (he : ∀ x ∈ D, ∃ g, ExtensionAt S w x g ∧ Set.InjOn (fderiv ℝ g x) (directions S)) :
    ∀ᶠ δ : ℝ in 𝓝 0, ∀ x ∈ D, StrongAt S w δ x := by
  apply hc.eventually_forall_of_forall_eventually
  intro x hx
  obtain ⟨g,⟨hs,hg⟩,hi⟩ := he x hx
  obtain ⟨c,hc,hl⟩ := lower_linear _ _ hi
  have hnear : ∀ᶠ y in 𝓝 x, ExtensionAt S w y g := by
    have hg' : ∀ᶠ y in 𝓝 x, y ∈ S → w y = g y := eventually_nhdsWithin_iff.mp hg
    filter_upwards [hs.eventually_nhds,hg'.eventually_nhds] with y hy hy'
    exact ⟨hy,eventually_nhdsWithin_iff.mpr hy'⟩
  have hder := hs.self_of_nhds.continuousAt_fderiv (by simp)
  have ht : ∀ᶠ p : ℝ × E in 𝓝 (0,x),
      p.1 + ‖fderiv ℝ g p.2 - fderiv ℝ g x‖ < c := by
    have hct : ContinuousAt (fun p : ℝ × E => p.1 + ‖fderiv ℝ g p.2 - fderiv ℝ g x‖) (0,x) := by
      exact continuousAt_fst.add ((hder.comp (f := Prod.snd) (x := (0,x)) continuousAt_snd).sub continuousAt_const).norm
    exact hct.eventually (gt_mem_nhds (by simpa using hc))
  filter_upwards [ht, continuousAt_snd.tendsto.eventually hnear] with p hp hy
  refine ⟨g,hy,?_⟩
  intro v hv hn
  have h1 := (fderiv ℝ g p.2 - fderiv ℝ g x).le_opNorm v
  rw [sub_apply] at h1
  have h2 := norm_sub_norm_le (fderiv ℝ g x v) (fderiv ℝ g p.2 v)
  rw [norm_sub_rev] at h2
  have h3 := mul_lt_mul_of_pos_right hp (norm_pos_iff.mpr hn)
  rw [add_mul] at h3
  linarith [hl v hv]

lemma old_rank (hf : Admissible A K f) (ha : a ∈ A) (hc : IsCompact D)
    (hd : D ⊆ space K ∩ f ⁻¹' a.dom) :
    ∀ᶠ δ : ℝ in 𝓝 0, ∀ s ∈ K.faces, ∀ x ∈ hull s ∩ D,
      StrongAt (hull s) (a.coord ∘ f) δ x := by
  rw [K.fin.eventually_all]
  intro s hs
  exact uniform_rank _ _ ((compact_hull s).inter hc)
    fun x hx => (hf.2 a ha).2 s hs x hx.1 (hd hx.2).2

lemma chart_nhds (hA : ChartFamily A) (ha : a ∈ A) {x : X} (hx : x ∈ a.dom)
    {V : Set X} (hv : V ∈ 𝓝 x) :
    ∃ r : ℝ, 0 < r ∧ ∀ y ∈ a.dom, dist (a.coord y) (a.coord x) < r → y ∈ V := by
  let z : ↥a.dom := ⟨x,hx⟩
  have h : Subtype.val ⁻¹' V ∈ 𝓝 z := continuous_subtype_val.continuousAt.preimage_mem_nhds hv
  rw [(hA.2.1 a ha).2.isInducing.nhds_eq_comap] at h
  obtain ⟨U,hu,hs⟩ := mem_comap.mp h
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp hu
  exact ⟨r,hr,fun y hy hd => hs (a := (⟨y,hy⟩ : ↥a.dom)) (hb hd)⟩

lemma coord_cont (hA : ChartFamily A) (ha : a ∈ A) {x : X} (hx : x ∈ a.dom) :
    ContinuousAt a.coord x :=
  (hA.2.1 a ha).1.continuousOn_iff.mp
    (continuousOn_iff_continuous_domRestrict.mpr (hA.2.1 a ha).2.continuous) hx

lemma Changed.local_eq (ch : Changed P D a f h u) (hf : ContinuousOn f P)
    (hA : ChartFamily A) (ha : a ∈ A) {x : E} (hx : x ∈ P) (hx' : f x ∈ a.dom) :
    ∀ᶠ y in 𝓝[P] x, h y ∈ a.dom ∧ a.coord (h y) = a.coord (f y) + u y := by
  filter_upwards [self_mem_nhdsWithin,(hf x hx).preimage_mem_nhdsWithin
    ((hA.2.1 a ha).1.mem_nhds hx')] with y hy hy'
  by_cases hd : y ∈ D
  · exact ch.2 y hd
  · obtain ⟨hu,hh⟩ := ch.1 y ⟨hy,hd⟩
    rw [hh,hu,add_zero]
    exact ⟨hy',rfl⟩

lemma Changed.away (ch : Changed P D a f h u) (hc : IsCompact D) {x : E} (hx : x ∉ D) :
    h =ᶠ[𝓝[P] x] f := by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (hc.isClosed.isOpen_compl.mem_nhds hx)] with y hy hy'
  exact (ch.1 y ⟨hy,hy'⟩).2

lemma Changed.cont (ch : Changed P D a f h u) (hf : ContinuousOn f P)
    (hA : ChartFamily A) (ha : a ∈ A) (hc : IsCompact D) (hd : D ⊆ P ∩ f ⁻¹' a.dom)
    (hu : ContinuousOn u P) : ContinuousOn h P := by
  intro x hx
  by_cases hx' : x ∈ D
  · have hfx := (hd hx').2
    have he := ch.local_eq hf hA ha hx hfx
    have ht := ((coord_cont hA ha hfx).tendsto.comp (hf x hx).tendsto).add (hu x hx).tendsto
    rw [ContinuousWithinAt,tendsto_def]
    intro V hv
    obtain ⟨r,hr,hb⟩ := chart_nhds hA ha (ch.2 x hx').1 hv
    rw [(ch.2 x hx').2] at hb
    filter_upwards [he,ht (Metric.ball_mem_nhds _ hr)] with y hy hy'
    exact hb _ hy.1 (hy.2.symm ▸ (show dist (a.coord (f y) + u y) _ < r from hy'))
  · exact (hf x hx).congr_of_eventuallyEq (ch.away hc hx') ((ch.1 x ⟨hx,hx'⟩).2)

lemma close_values (hf : ContinuousOn f P) (hA : ChartFamily A) (ha : a ∈ A)
    (hc : IsCompact D) (hd : D ⊆ P ∩ f ⁻¹' a.dom) {x : E} (hx : x ∈ P)
    {V : Set X} (hv : V ∈ 𝓝 (f x)) :
    ∀ᶠ p : ℝ × E in 𝓝 (0,x), p.2 ∈ P → ∀ u h, Changed P D a f h u →
      ‖u p.2‖ < p.1 → h p.2 ∈ V := by
  by_cases hx' : x ∈ D
  · obtain ⟨r,hr,hb⟩ := chart_nhds hA ha (hd hx').2 hv
    have he := eventually_nhdsWithin_iff.mp
      (((coord_cont hA ha (hd hx').2).tendsto.comp (hf x hx).tendsto).eventually
        (Metric.ball_mem_nhds _ (half_pos hr)))
    rw [nhds_prod_eq]
    have he0 := eventually_nhdsWithin_iff.mp ((hf x hx).tendsto.eventually hv)
    filter_upwards [prod_mem_prod (gt_mem_nhds (half_pos hr)) (inter_mem he he0)] with p hp
    intro hy u h ch hu
    have h1 : dist (a.coord (f p.2)) (a.coord (f x)) < r/2 := hp.2.1 hy
    have h2 : p.1 < r/2 := hp.1
    by_cases hy' : p.2 ∈ D
    · apply hb _ (ch.2 _ hy').1
      rw [(ch.2 _ hy').2]
      have ht := dist_triangle (a.coord (f p.2) + u p.2) (a.coord (f p.2)) (a.coord (f x))
      rw [show dist (a.coord (f p.2) + u p.2) (a.coord (f p.2)) = ‖u p.2‖ by
        rw [dist_eq_norm,add_sub_cancel_left]] at ht
      linarith
    · rw [(ch.1 _ ⟨hy,hy'⟩).2]
      exact hp.2.2 hy
  · rw [nhds_prod_eq]
    have he := eventually_nhdsWithin_iff.mp ((hf x hx).tendsto.eventually hv)
    filter_upwards [prod_mem_prod (univ_mem : Set.univ ∈ 𝓝 (0:ℝ))
      (inter_mem he (hc.isClosed.isOpen_compl.mem_nhds hx'))] with p hp
    intro hy u h ch _
    rw [(ch.1 _ ⟨hy,hp.2.2⟩).2]
    exact hp.2.1 hy

lemma plus_bounds {x y v w : F} {c B d e : ℝ} (hd : 0 ≤ d)
    (hl : c*d ≤ dist x y) (hb : dist x y ≤ B*d) (hu : dist v w ≤ e*d) (he : e < c/2) :
    c/2*d ≤ dist (x+v) (y+w) ∧ dist (x+v) (y+w) ≤ (B+c/2)*d := by
  have h1 : dist (x+v) (y+w) ≤ dist x y + dist v w := dist_add_add_le _ _ _ _
  have h2 : dist x y ≤ dist (x+v) (y+w) + dist v w := by
    simpa using (show dist (x+v + -v) (y+w + -w) ≤
      dist (x+v) (y+w) + dist (-v) (-w) from dist_add_add_le _ _ _ _)
  constructor <;> linarith [mul_le_mul_of_nonneg_right he.le hd]

variable [T2Space X]

/-- Compactness on the support times the entire source handles
both cases at once. Near diagonal pairs we retain half the lower
bound. Away from the diagonal the two images stay in disjoint opens. -/
lemma uniform_pairs (hf : Admissible A K f) (hA : ChartFamily A) (ha : a ∈ A)
    (hc : IsCompact D) (hd : D ⊆ space K ∩ f ⁻¹' a.dom) :
    ∀ᶠ δ : ℝ in 𝓝 0, ∀ p ∈ D ×ˢ space K, ∀ L, Subdivision K L → ∀ u h,
      SmallChange L u δ → Changed (space K) D a f h u →
      h p.1 = h p.2 → p.1 = p.2 ∧ BiAt (space K) (a.coord ∘ h) p.1 := by
  have cf := continuousOn_iff_continuous_domRestrict.mpr hf.1.continuous
  obtain ⟨C,r,hC,hr,_,hlip⟩ := metric E _ (poly_space K)
  suffices aux : ∀ᶠ δ : ℝ in 𝓝 0, ∀ p ∈ D ×ˢ space K, p ∈ D ×ˢ space K →
      ∀ L, Subdivision K L → ∀ u h, SmallChange L u δ → Changed (space K) D a f h u →
      h p.1 = h p.2 → p.1 = p.2 ∧ BiAt (space K) (a.coord ∘ h) p.1 from
    aux.mono fun _ he p hp => he p hp hp
  apply (hc.prod (compact_poly (poly_space K))).eventually_forall_of_forall_eventually
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  change x ∈ D at hx
  change y ∈ space K at hy
  obtain ⟨hxK,hxa⟩ := hd hx
  by_cases hxy : x = y
  · subst y
    obtain ⟨U,hU,c,B,hc0,hB,hbi⟩ := (hf.2 a ha).1 x hxK hxa
    obtain ⟨W,hW,hw⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
      ((cf x hxK).preimage_mem_nhdsWithin ((hA.2.1 a ha).1.mem_nhds hxa))
    obtain ⟨V,hV,hopen,hxV⟩ := mem_nhds_iff.mp
      (inter_mem hU (inter_mem hW (Metric.ball_mem_nhds x (half_pos hr))))
    have small : ∀ᶠ δ : ℝ in 𝓝 0, C*δ < c/2 :=
      (continuousAt_const.mul continuousAt_id).eventually
        (gt_mem_nhds (by simpa using half_pos hc0))
    rw [nhds_prod_eq,nhds_prod_eq]
    filter_upwards [prod_mem_prod small (prod_mem_prod (hopen.mem_nhds hxV)
      (hopen.mem_nhds hxV))] with p hp
    intro hpD L hL u h hs ch he
    have hδ : 0 ≤ p.1 := (norm_nonneg _).trans (hs.2.1 x (hL.1.symm ▸ hxK)).le
    have hl := hlip F L hL.1 u p.1 hδ (hL.1 ▸ hs.1) hs.bound
    have eq : ∀ z ∈ space K ∩ V, a.coord (h z) = a.coord (f z) + u z := by
      intro z hz
      exact ((ch.local_eq cf hA ha hz.1 (hw ⟨(hV hz.2).2.1,hz.1⟩)).self_of_nhdsWithin hz.1).2
    have est : ∀ z ∈ space K ∩ V, ∀ w ∈ space K ∩ V,
        c/2 * dist z w ≤ dist (a.coord (h z)) (a.coord (h w)) ∧
        dist (a.coord (h z)) (a.coord (h w)) ≤ (B+c/2) * dist z w := by
      intro z hz w hw'
      have hz' : dist z x < r/2 := (hV hz.2).2.2
      have hw'' : dist w x < r/2 := (hV hw'.2).2.2
      have hb := hbi z ⟨hz.1,(hV hz.2).1⟩ w ⟨hw'.1,(hV hw'.2).1⟩
      rw [eq z hz,eq w hw']
      exact plus_bounds dist_nonneg hb.1 hb.2 (hl z hz.1 w hw'.1
        (by linarith [dist_triangle_right z w x])) hp.1
    -- Restrict the ambient neighborhood assertion to the compact set.
    have hpK : p.2.1 ∈ space K := (hd hpD.1).1
    have hqK : p.2.2 ∈ space K := hpD.2
    refine ⟨?_,V,hopen.mem_nhds hp.2.1,c/2,B+c/2,half_pos hc0,by positivity,est⟩
    have hb := (est _ ⟨hpK,hp.2.1⟩ _ ⟨hqK,hp.2.2⟩).1
    rw [he,dist_self] at hb
    exact dist_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right hb (half_pos hc0)) dist_nonneg)
  · have hne : f x ≠ f y := fun he => hxy (congrArg Subtype.val
      (hf.1.injective (a₁ := ⟨x,hxK⟩) (a₂ := ⟨y,hy⟩) he))
    obtain ⟨U,V,ho,hv,hxU,hyV,huv⟩ := t2_separation hne
    have hx' := close_values cf hA ha hc hd hxK (ho.mem_nhds hxU)
    have hy' := close_values cf hA ha hc hd hy (hv.mem_nhds hyV)
    have h1 : ContinuousAt (fun p : ℝ × E × E => (p.1,p.2.1)) (0,x,y) := by fun_prop
    have h2 : ContinuousAt (fun p : ℝ × E × E => (p.1,p.2.2)) (0,x,y) := by fun_prop
    filter_upwards [h1.eventually hx',h2.eventually hy'] with p hp hq
    intro hpD L hL u h hs ch he
    have hpK : p.2.1 ∈ space K := (hd hpD.1).1
    have hqK : p.2.2 ∈ space K := hpD.2
    have hu := hp hpK u h ch (hs.2.1 _ (hL.1.symm ▸ hpK))
    have hv' := hq hqK u h ch (hs.2.1 _ (hL.1.symm ▸ hqK))
    exact (Set.disjoint_left.mp huv hu (he.symm ▸ hv')).elim

lemma chart_estimate (hA : ChartFamily A) (ha : a ∈ A) (hb : b ∈ A)
    {x : E} (hx : x ∈ P) (hh : ContinuousOn h P) (hx' : h x ∈ a.dom ∩ b.dom) :
    ∃ U ∈ 𝓝 x, ∃ B : ℝ, 0 < B ∧ ∀ y ∈ P ∩ U, ∀ z ∈ P ∩ U,
      dist (b.coord (h y)) (b.coord (h z)) ≤ B * dist (a.coord (h y)) (a.coord (h z)) := by
  obtain ⟨g,hg,_,he⟩ := hA.2.2 a ha b hb _ hx'
  obtain ⟨B,V,hV,hl⟩ := (hg.self_of_nhds.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).exists_lipschitzOnWith
  have hm := (hh x hx).tendsto.eventually
    (he.and ((coord_cont hA ha hx'.1).eventually hV))
  obtain ⟨U,hU,hu⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hm
  refine ⟨U,hU,(B : ℝ)+1,by positivity,?_⟩
  rintro y ⟨hy,hy'⟩ z ⟨hz,hz'⟩
  obtain ⟨ey,vy⟩ := hu ⟨hy',hy⟩
  obtain ⟨ez,vz⟩ := hu ⟨hz',hz⟩
  rw [ey,ez]
  exact (hl.dist_le_mul _ vy _ vz).trans (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg)

lemma transfer_bi (hA : ChartFamily A) (ha : a ∈ A) (hb : b ∈ A)
    {x : E} (hx : x ∈ P) (hh : ContinuousOn h P) (hx' : h x ∈ a.dom ∩ b.dom)
    (hbi : BiAt P (a.coord ∘ h) x) : BiAt P (b.coord ∘ h) x := by
  obtain ⟨U,hU,c,B,hc,hB,hl⟩ := hbi
  obtain ⟨V,hV,M,hM,hm⟩ := chart_estimate hA ha hb hx hh hx'
  obtain ⟨W,hW,N,hN,hn⟩ := chart_estimate hA hb ha hx hh ⟨hx'.2,hx'.1⟩
  refine ⟨U ∩ V ∩ W,inter_mem (inter_mem hU hV) hW,c/N,M*B,div_pos hc hN,mul_pos hM hB,?_⟩
  rintro y ⟨hy,⟨hyU,hyV⟩,hyW⟩ z ⟨hz,⟨hzU,hzV⟩,hzW⟩
  obtain ⟨lo,up⟩ := hl y ⟨hy,hyU⟩ z ⟨hz,hzU⟩
  constructor
  · rw [div_mul_eq_mul_div,div_le_iff₀ hN,mul_comm _ N]
    exact lo.trans (hn y ⟨hy,hyW⟩ z ⟨hz,hzW⟩)
  · rw [mul_assoc]
    exact (hm y ⟨hy,hyV⟩ z ⟨hz,hzV⟩).trans (mul_le_mul_of_nonneg_left up hM.le)

def RegularAt (S : Set E) (w : E → F) (x : E) : Prop :=
  ∃ g, ExtensionAt S w x g ∧ Set.InjOn (fderiv ℝ g x) (directions S)

lemma transfer_rank (hA : ChartFamily A) (ha : a ∈ A) (hb : b ∈ A)
    {x : E} (hx : x ∈ P) (hh : ContinuousOn h P) (hx' : h x ∈ a.dom ∩ b.dom)
    (hr : RegularAt P (a.coord ∘ h) x) : RegularAt P (b.coord ∘ h) x := by
  obtain ⟨g,⟨hg,eg⟩,hi⟩ := hr
  obtain ⟨k,hk,hi',ek⟩ := hA.2.2 a ha b hb _ hx'
  have eq : a.coord (h x) = g x := eg.eq_of_nhdsWithin hx
  rw [eq] at hk hi'
  refine ⟨k ∘ g,⟨?_,?_⟩,?_⟩
  · filter_upwards [hg,hg.self_of_nhds.continuousAt.eventually hk] with y hy hy'
    exact hy'.comp y hy
  · filter_upwards [eg,(hh x hx).tendsto.eventually ek] with y hy hy'
    exact hy'.trans (congrArg k hy)
  · rw [fderiv_comp x (hk.self_of_nhds.differentiableAt (by simp))
      (hg.self_of_nhds.differentiableAt (by simp))]
    exact fun _ hv _ hw he => hi hv hw (hi'.1 he)

lemma add_rank {S T : Set E} {w : E → F} {x : E} (hst : S ⊆ T)
    (hr : StrongAt T w δ x) {g : E → F} (hg : ExtensionAt S u x g)
    (hb : ∀ v ∈ directions S, ‖fderiv ℝ g x v‖ ≤ δ * ‖v‖) :
    RegularAt S (w + u) x := by
  obtain ⟨k,⟨hk,ek⟩,hl⟩ := hr
  refine ⟨k+g,⟨?_,(ek.filter_mono (nhdsWithin_mono x hst)).add hg.2⟩,?_⟩
  · filter_upwards [hk,hg.1] with y hy hy'
    exact hy.add hy'
  · rw [fderiv_add (hk.self_of_nhds.differentiableAt (by simp))
      (hg.1.self_of_nhds.differentiableAt (by simp))]
    intro v hv w hw he
    by_contra hn
    have hmem := (directions S).sub_mem hv hw
    have heq := map_sub (fderiv ℝ k x + fderiv ℝ g x) v w
    rw [he,sub_self] at heq
    have hz : fderiv ℝ k x (v-w) = -fderiv ℝ g x (v-w) := eq_neg_of_add_eq_zero_left heq
    have ht := hl _ (directions_mono hst hmem) (sub_ne_zero.mpr hn)
    rw [hz,norm_neg] at ht
    exact ht.not_ge (hb _ hmem)

lemma BiAt.congr {w v : E → F} {x : E} (hw : BiAt P w x) (he : v =ᶠ[𝓝[P] x] w) :
    BiAt P v x := by
  obtain ⟨U,hU,c,B,hc,hB,hl⟩ := hw
  obtain ⟨V,hV,hv⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp he
  refine ⟨U ∩ V,inter_mem hU hV,c,B,hc,hB,?_⟩
  rintro y ⟨hy,hyU,hyV⟩ z ⟨hz,hzU,hzV⟩
  rw [show v y = w y from hv ⟨hyV,hy⟩,show v z = w z from hv ⟨hzV,hz⟩]
  exact hl _ ⟨hy,hyU⟩ _ ⟨hz,hzU⟩

lemma RegularAt.restrict {S T : Set E} {w v : E → F} {x : E} (hr : RegularAt T w x)
    (hs : S ⊆ T) (he : v =ᶠ[𝓝[S] x] w) : RegularAt S v x := by
  obtain ⟨g,⟨hg,eg⟩,hi⟩ := hr
  exact ⟨g,⟨hg,he.trans (eg.filter_mono (nhdsWithin_mono x hs))⟩,
    hi.mono (directions_mono hs)⟩

end Stability

theorem stability : Specs.IndexGeometry.TOP08.PolyMetric.stability := by
  intro E _ _ _ F _ _ _ X _ _ A hA K f hf a ha D hc hd
  obtain ⟨δ,hδ,hpair,hrank⟩ := (Eventually.and (self_mem_nhdsWithin :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ∈ Set.Ioi (0:ℝ))
    (((uniform_pairs hf hA ha hc hd).and (old_rank hf ha hc hd)).filter_mono
      nhdsWithin_le_nhds)).exists
  refine ⟨δ,hδ,?_⟩
  intro L hL u h hs ch
  have cf := continuousOn_iff_continuous_domRestrict.mpr hf.1.continuous
  have hh := ch.cont cf hA ha hc hd (hL.1 ▸ hs.1)
  have hi : Set.InjOn h (space K) := by
    intro x hx y hy he
    by_cases hx' : x ∈ D
    · exact (hpair (x,y) ⟨hx',hy⟩ L hL u h hs ch he).1
    by_cases hy' : y ∈ D
    · exact (hpair (y,x) ⟨hy',hx⟩ L hL u h hs ch he.symm).1.symm
    rw [(ch.1 _ ⟨hx,hx'⟩).2,(ch.1 _ ⟨hy,hy'⟩).2] at he
    exact congrArg Subtype.val (hf.1.injective (a₁ := ⟨x,hx⟩) (a₂ := ⟨y,hy⟩) he)
  refine ⟨?_,?_⟩
  · rw [hL.1]
    letI : CompactSpace ↥(space K) := isCompact_iff_compactSpace.mp (compact_poly (poly_space K))
    exact ((continuousOn_iff_continuous_domRestrict.mp hh).isClosedEmbedding
      (fun x y he => Subtype.ext (hi x.property y.property he))).isEmbedding
  intro b hb
  constructor
  · rw [hL.1]
    intro x hx hxb
    by_cases hx' : x ∈ D
    · exact transfer_bi hA ha hb hx hh ⟨(ch.2 x hx').1,hxb⟩
        (hpair (x,x) ⟨hx',hx⟩ L hL u h hs ch rfl).2
    · rw [(ch.1 _ ⟨hx,hx'⟩).2] at hxb
      exact ((hf.2 b hb).1 x hx hxb).congr ((ch.away hc hx').fun_comp b.coord)
  · intro s hsl x hx hxb
    obtain ⟨t,ht,hst⟩ := hL.2.1 s hsl
    have hsk : hull s ⊆ space K := hst.trans (in_space ht)
    have hxK := hsk hx
    by_cases hx' : x ∈ D
    · apply transfer_rank hA ha hb hx (hh.mono hsk) ⟨(ch.2 x hx').1,hxb⟩
      obtain ⟨g,hg,hbnd⟩ := hs.2.2 s hsl x hx
      have hr := add_rank hst (hrank t ht x ⟨hst hx,hx'⟩) hg hbnd
      apply hr.restrict Set.Subset.rfl
      filter_upwards [(ch.local_eq cf hA ha hxK (hd hx').2).filter_mono
        (nhdsWithin_mono x hsk)] with y hy
      exact hy.2
    · rw [(ch.1 _ ⟨hxK,hx'⟩).2] at hxb
      have hr : RegularAt (hull t) (b.coord ∘ f) x := (hf.2 b hb).2 t ht x (hst hx) hxb
      exact hr.restrict hst (((ch.away hc hx').fun_comp b.coord).filter_mono
        (nhdsWithin_mono x hsk))

end IndexGeometry.TOP08.PolyMetric
