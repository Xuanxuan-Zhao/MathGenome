import Mathlib.Topology.Compactness.LocallyFinite
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.Refine
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Order.Preorder.Finite
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Module

/-!
# Finite refinements for TOP-08

The meshes here are straight complexes whose vertex labels are ambient points.
Their faces include the empty face, as in Structures.Complex.

* An affine slice of two polytopes has finitely many extreme points.
* Chains of centroids give barycentric subdivision. The same radial geometry
  allows a prescribed subcomplex subdivision to be extended one face at a time.
* To match two sources, refine the common part using pullbacks of all target
  faces. Transport that mesh and extend both subdivisions.
* The common triangulation uses the affine coordinate hyperplanes of the old
  simplices. Choose one point in each nonempty sign stratum and take chains
  ordered by inclusion of the corresponding closed cells.

See paper.tex, TOP-08, proof of finite smooth chart assembly, and J. L. Bryant,
“Piecewise Linear Topology”, §1 on subdivisions.
-/
noncomputable section
open Classical Filter Topology
namespace IndexGeometry.TOP08.Refinement
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private def weights (s : Finset E) (x : E) : E → ℝ :=
  if h : x ∈ hull s then (Finset.mem_convexHull'.mp h).choose else 0

private theorem weights_spec {s : Finset E} {x : E} (hx : x ∈ hull s) :
    (∀ i ∈ s, 0 ≤ weights s x i) ∧ s.sum (weights s x) = 1 ∧
      ∑ i ∈ s, weights s x i • i = x := by
  rw [weights, dite_eq_left hx]
  exact (Finset.mem_convexHull'.mp hx).choose_spec

private def active (s : Finset E) (x : E) : Set E :=
  {i ∈ s | 0 < weights s x i}

private lemma wiggle {s : Finset E} {x y : E} (hx : x ∈ hull s) (hy : y ∈ hull s)
    (h : active s x = active s y) :
    ∀ᶠ r : ℝ in 𝓝 0, r • (x - y) + x ∈ hull s := by
  obtain ⟨ha,hb,hc⟩ := weights_spec hx
  obtain ⟨hd,he,hf⟩ := weights_spec hy
  have good : ∀ᶠ r : ℝ in 𝓝 0, ∀ i ∈ s,
      0 ≤ r * (weights s x i - weights s y i) + weights s x i := by
    rw [eventually_all_finset]
    intro i hi
    by_cases hp : 0 < weights s x i
    · have ht : Continuous (fun r : ℝ => r * (weights s x i - weights s y i) +
          weights s x i) := by fun_prop
      exact (ht.continuousAt.eventually (lt_mem_nhds (by simpa using hp))).mono
        fun _ hr => le_of_lt hr
    · have hq : ¬ 0 < weights s y i := fun p =>
        hp (show i ∈ active s x from h.symm ▸ (show i ∈ active s y from ⟨hi,p⟩)).2
      simp [le_antisymm (not_lt.mp hp) (ha i hi), le_antisymm (not_lt.mp hq) (hd i hi)]
  filter_upwards [good] with r hr
  refine Finset.mem_convexHull'.mpr ⟨fun i => r * (weights s x i - weights s y i) +
    weights s x i, hr, ?_, ?_⟩
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hb, he]
    simp
  · simp_rw [add_smul, mul_smul, sub_smul, Finset.sum_add_distrib, ← Finset.smul_sum,
      Finset.sum_sub_distrib, hc, hf]

/-- Two points with the same positive supports in both lists of convex
coefficients admit small extrapolations in both directions. Extremality
therefore makes the pair of supports an injective finite label. -/
theorem finite_extreme_slice (s : Finset E) (t : Finset F) (L : E →ᵃ[ℝ] F) :
    ((hull s ∩ L ⁻¹' hull t).extremePoints ℝ).Finite := by
  apply Set.Finite.of_injOn (f := fun x => (active s x, active t (L x))) _ _
    (s.finite_toSet.powerset.prod t.finite_toSet.powerset)
  · intro x _
    exact ⟨fun _ hi => hi.1, fun _ hi => hi.1⟩
  · intro x hx y hy h
    have ev : ∀ᶠ r : ℝ in 𝓝 0, r • (x - y) + x ∈ hull s ∩ L ⁻¹' hull t := by
      filter_upwards [wiggle hx.1.1 hy.1.1 (congrArg Prod.fst h),
        wiggle (s := t) (x := L x) (y := L y) hx.1.2 hy.1.2 (congrArg Prod.snd h)]
        with r hr hr'
      refine ⟨hr, ?_⟩
      change L (r • (x -ᵥ y) +ᵥ x) ∈ hull t
      rw [L.map_vadd, map_smul, L.linear_apply_vsub]
      exact hr'
    have en := (continuous_neg.continuousAt (x := (0 : ℝ))).eventually
      (show ∀ᶠ r : ℝ in 𝓝 (-0), r • (x - y) + x ∈ hull s ∩ L ⁻¹' hull t by simpa only [neg_zero] using ev)
    obtain ⟨r,hr,hp,hn⟩ := ((show ∀ᶠ r : ℝ in 𝓝[≠] 0, r ≠ 0 from self_mem_nhdsWithin).and
      ((ev.and en).filter_mono nhdsWithin_le_nhds)).exists
    rw [add_comm] at hp
    change -r • (x - y) + x ∈ _ at hn
    rw [neg_smul, add_comm, ← sub_eq_add_neg] at hn
    have eq := hx.2 hn hp (mem_openSegment_sub_add (𝕜 := ℝ) x (r • (x - y)))
    exact sub_eq_zero.mp ((smul_eq_zero.mp (sub_eq_self.mp eq)).resolve_left hr)

theorem slice_hull [FiniteDimensional ℝ E] (s : Finset E) (t : Finset F) (L : E →ᵃ[ℝ] F) :
    ∃ u : Finset E, hull u = hull s ∩ L ⁻¹' hull t := by
  have fin := finite_extreme_slice s t L
  refine ⟨fin.toFinset, ?_⟩
  rw [hull, Set.Finite.coe_toFinset, ← (fin.isCompact_convexHull ℝ).isClosed.closure_eq]
  apply closure_convexHull_extremePoints
  · exact (s.finite_toSet.isCompact_convexHull ℝ).inter_right
      ((t.finite_toSet.isCompact_convexHull ℝ).isClosed.preimage L.continuous_of_finiteDimensional)
  · exact (convex_convexHull ℝ _).inter (Convex.affine_preimage L (convex_convexHull ℝ _))

theorem inverseImage : Specs.IndexGeometry.TOP08.Refine.inverseImage := by
  intro E _ _ _ F _ _ _ P Q f hP hQ
  obtain ⟨S,hS,rfl,hf⟩ := hP
  obtain ⟨T,hT,rfl⟩ := hQ
  choose L hL using hf
  have H : ∀ s ∈ S, ∀ t ∈ T, ∃ u, hull u = hull s ∩ f ⁻¹' hull t := by
    intro s hs t _
    obtain ⟨u,hu⟩ := slice_hull s t (L s hs)
    refine ⟨u, hu.trans ?_⟩
    ext x
    by_cases hx : x ∈ hull s
    · simp [hx, hL s hs hx]
    · simp [hx]
  choose! u hu using H
  refine ⟨(fun p : Finset E × Finset F => u p.1 p.2) '' (S ×ˢ T),
    (hS.prod hT).image _, ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨_,⟨⟨s,t⟩,⟨hs,ht⟩,rfl⟩,hx⟩ := Set.mem_iUnion₂.mp hx
    change x ∈ hull (u s t) at hx
    rw [hu s hs t ht] at hx
    exact ⟨Set.mem_iUnion₂.mpr ⟨s,hs,hx.1⟩, Set.mem_iUnion₂.mpr ⟨t,ht,hx.2⟩⟩
  · rintro ⟨hx,hy⟩
    obtain ⟨s,hs,hx⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨t,ht,hy⟩ := Set.mem_iUnion₂.mp hy
    refine Set.mem_iUnion₂.mpr ⟨u s t, ⟨(s,t),⟨hs,ht⟩,rfl⟩, ?_⟩
    rw [hu s hs t ht]
    exact ⟨hx,hy⟩

lemma hull_mono {s t : Finset E} (h : s ⊆ t) : hull s ⊆ hull t :=
  convexHull_mono (Finset.coe_subset.mpr h)

/-! ## Barycentric subdivision -/
lemma centroid_carrier {K : Mesh E} {s t : Finset E} (hs : s ∈ K.faces)
    (ht : t ∈ K.faces) (hne : s.Nonempty) (hx : s.centroid ℝ id ∈ hull t) : s ⊆ t := by
  have hm : s.centroid ℝ id ∈ hull (s ∩ t) := by
    rw [← K.meet s hs t ht]
    exact ⟨s.centroid_mem_convexHull hne, hx⟩
  obtain ⟨w, -, hw, he⟩ := Finset.mem_convexHull'.mp hm
  have hc := s.sum_centroidWeights_eq_one_of_nonempty ℝ hne
  rw [Finset.centroid, Finset.affineCombination_eq_linear_combination _ _ _ hc] at he
  let d := fun i => s.centroidWeights ℝ i - (if i ∈ t then w i else 0)
  have hd : s.sum d = 0 := by
    simp only [d, Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      hc, hw, sub_self]
  have hz : ∑ i ∈ s, d i • i = 0 := by
    simp only [d, sub_smul, ite_smul, zero_smul, Finset.sum_sub_distrib,
      ← Finset.sum_filter, Finset.filter_mem_eq_inter, he, id_eq, sub_self]
  intro i hi
  by_contra hi'
  have hp : (0 : ℝ) < s.card := by exact_mod_cast Finset.card_pos.mpr hne
  have hi0 := (K.indep s hs).eq_zero_of_sum_eq_zero_subtype hd hz i hi
  exact (inv_pos.mpr hp).ne' (by simpa [d, hi'] using hi0)

lemma hull_of_centroid_mem {K : Mesh E} {A : Set E} (hA : Respects K A)
    {s : Finset E} (hs : s ∈ K.faces) (hne : s.Nonempty)
    (hx : s.centroid ℝ id ∈ A) : hull s ⊆ A := by
  obtain ⟨t,ht,hxt⟩ := Set.mem_iUnion₂.mp (hA.symm ▸ hx :
    s.centroid ℝ id ∈ ⋃ t ∈ part K A, hull t)
  exact (hull_mono (centroid_carrier hs ht.1 hne hxt)).trans ht.2

lemma Respects.refine {K L : Mesh E} {A : Set E} (hA : Respects K A)
    (h : ∀ s ∈ K.faces, Respects L (hull s)) : Respects L A := by
  apply Set.Subset.antisymm
  · exact Set.iUnion₂_subset fun _ ht => ht.2
  intro x hx
  obtain ⟨s,hs,hx⟩ := Set.mem_iUnion₂.mp (hA.symm ▸ hx : x ∈ ⋃ s ∈ part K A, hull s)
  obtain ⟨t,ht,hx⟩ := Set.mem_iUnion₂.mp ((h s hs.1).symm ▸ hx :
    x ∈ ⋃ t ∈ part L (hull s), hull t)
  exact Set.mem_iUnion₂.mpr ⟨t, ⟨ht.1, ht.2.trans hs.2⟩, hx⟩

lemma chain_top {K : Mesh E} {c : Finset (Finset E)} (hc : c ∈ chains K)
    (hne : c.Nonempty) : ∃ t ∈ c, ∀ s ∈ c, s ⊆ t := by
  obtain ⟨t,ht,h⟩ := c.exists_max_image Finset.card hne
  refine ⟨t,ht,fun s hs => ?_⟩
  rcases hc.2 s hs t ht with hst|hts
  · exact hst
  · exact (Finset.eq_of_subset_of_card_le hts (h s hs)).symm.subset

lemma chain_hull {K : Mesh E} {c : Finset (Finset E)} (hc : c ∈ chains K)
    {t : Finset E} (h : ∀ s ∈ c, s ⊆ t) :
    hull (c.image (fun s => s.centroid ℝ id)) ⊆ hull t := by
  apply convexHull_min _ (convex_convexHull ℝ _)
  intro x hx
  obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hx
  exact hull_mono (h s hs) (s.centroid_mem_convexHull (hc.1 s hs).2)

theorem bary_full {K L : Mesh E} (hf : L.faces = baryFaces K) (hd : Subdivision K L)
    {A : Set E} (hA : Respects K A) : Full L A := by
  refine ⟨hA.refine hd.2.2, ?_⟩
  intro u hu hv
  rw [hf] at hu
  obtain ⟨c,hc,rfl⟩ := hu
  rcases c.eq_empty_or_nonempty with rfl|hne
  · simp [hull]
  obtain ⟨s,hs,ht⟩ := chain_top hc hne
  exact (chain_hull hc ht).trans (hull_of_centroid_mem hA (hc.1 s hs).1
    (hc.1 s hs).2 (hv (Finset.mem_image.mpr ⟨s,hs,rfl⟩)))

/-- Radial decomposition using a smallest barycentric coordinate. -/
lemma cone_step (s : Finset E) {x : E} (hx : x ∈ hull s) :
    x = s.centroid ℝ id ∨ ∃ (i : E) (y : E), i ∈ s ∧ y ∈ hull (s.erase i) ∧
      x ∈ segment ℝ (s.centroid ℝ id) y := by
  obtain ⟨w,hw,hs,hxw⟩ := Finset.mem_convexHull'.mp hx
  have hn : s.Nonempty := by
    by_contra! h
    simp [h] at hs
  obtain ⟨i,hi,hmin⟩ := s.exists_min_image w hn
  let d := fun j => w j - w i
  have hd : ∀ j ∈ s, 0 ≤ d j := fun j hj => sub_nonneg.mpr (hmin j hj)
  let b := s.sum d
  have hb : b = 1 - (s.card : ℝ) * w i := by
    simp [b,d,Finset.sum_sub_distrib,hs]
  have hp : (0 : ℝ) < s.card := by exact_mod_cast Finset.card_pos.mpr hn
  have hc : ((s.card : ℝ) * w i) • s.centroid ℝ id + ∑ j ∈ s, d j • j = x := by
    rw [Finset.centroid, Finset.affineCombination_eq_linear_combination _ _ _
      (s.sum_centroidWeights_eq_one_of_nonempty ℝ hn), Finset.smul_sum, ← Finset.sum_add_distrib,
      ← hxw]
    apply Finset.sum_congr rfl
    intro j _
    simp only [id_eq, Finset.centroidWeights_apply, smul_smul, ← add_smul]
    rw [mul_comm (s.card : ℝ), mul_assoc, mul_inv_cancel₀ hp.ne', mul_one,
      show w i + d j = w j by simp [d]]
  rcases (Finset.sum_nonneg hd : 0 ≤ b).eq_or_lt with hz|hb'
  · left
    have hd0 := (Finset.sum_eq_zero_iff_of_nonneg hd).mp hz.symm
    have hz' : ∑ j ∈ s, d j • j = (0 : E) :=
      Finset.sum_eq_zero fun j hj => by rw [hd0 j hj, zero_smul]
    have ha : (s.card : ℝ) * w i = 1 := by linarith
    simpa [hz',ha] using hc.symm
  right
  refine ⟨i,b⁻¹ • ∑ j ∈ s, d j • j,hi,?_, (s.card : ℝ) * w i,b,
    mul_nonneg hp.le (hw i hi),hb'.le,by linarith,?_⟩
  · refine Finset.mem_convexHull'.mpr ⟨fun j => b⁻¹ * d j,
      fun j hj => mul_nonneg (inv_nonneg.mpr hb'.le) (hd j (Finset.mem_of_mem_erase hj)),?_,?_⟩
    · have he := Finset.sum_erase_add s d hi
      rw [show d i = 0 by simp [d], add_zero] at he
      rw [← Finset.mul_sum, he]
      exact inv_mul_cancel₀ hb'.ne'
    · simp_rw [mul_smul, ← Finset.smul_sum]
      have he := Finset.sum_erase_add s (fun j => d j • j) hi
      rw [show d i = 0 by simp [d], zero_smul, add_zero] at he
      rw [he]
  · rw [smul_inv_smul₀ hb'.ne', hc]

lemma chain_cover {K : Mesh E} {s : Finset E} (hs : s ∈ K.faces) {x : E}
    (hx : x ∈ hull s) : ∃ c ∈ chains K, (∀ t ∈ c, t ⊆ s) ∧
      x ∈ hull (c.image (fun t => t.centroid ℝ id)) := by
  induction s using Finset.strongInductionOn generalizing x with
  | _ s ih =>
    have hn : s.Nonempty := by
      by_contra! h
      simp [h,hull] at hx
    rcases cone_step s hx with rfl|⟨i,y,hi,hy,hxy⟩
    · refine ⟨{s}, ?_, ?_, ?_⟩
      · simp [chains,hs,hn]
      · simp
      · simp [hull]
    obtain ⟨c,hc,ht,hcy⟩ := ih (s.erase i) (Finset.erase_ssubset hi)
      (K.down hs (Finset.erase_subset _ _)) hy
    have sub : ∀ t ∈ c, t ⊆ s := fun t hu => (ht t hu).trans (Finset.erase_subset _ _)
    refine ⟨insert s c, ⟨?_,?_⟩,?_,?_⟩
    · intro t h
      rcases Finset.mem_insert.mp h with rfl|h
      · exact ⟨hs,hn⟩
      · exact hc.1 t h
    · intro t h u g
      rcases Finset.mem_insert.mp h with rfl|hh <;>
        rcases Finset.mem_insert.mp g with rfl|g
      · exact Or.inl (Finset.Subset.refl _)
      · exact Or.inr (sub _ g)
      · exact Or.inl (sub _ hh)
      · exact hc.2 t hh u g
    · intro t h
      rcases Finset.mem_insert.mp h with rfl|h
      · exact Finset.Subset.refl _
      · exact sub t h
    · rw [Finset.image_insert]
      exact (convex_convexHull ℝ _).segment_subset
        (subset_convexHull ℝ _ (Finset.mem_insert_self _ _))
        (hull_mono (Finset.subset_insert _ _) hcy) hxy

lemma bary_subdivision {K L : Mesh E} (h : L.faces = baryFaces K) : Subdivision K L := by
  have res : ∀ s ∈ K.faces, Respects L (hull s) := by
    intro s hs
    apply Set.Subset.antisymm (Set.iUnion₂_subset fun _ ht => ht.2)
    intro x hx
    obtain ⟨c,hc,ht,hu⟩ := chain_cover hs hx
    exact Set.mem_iUnion₂.mpr ⟨_,⟨h.symm ▸ (show _ ∈ baryFaces K from ⟨c,hc,rfl⟩),
      chain_hull hc ht⟩, hu⟩
  have sub : ∀ t ∈ L.faces, ∃ s ∈ K.faces, hull t ⊆ hull s := by
    rw [h]
    rintro _ ⟨c,hc,rfl⟩
    rcases c.eq_empty_or_nonempty with rfl|hne
    · exact ⟨∅, K.empty, by simp [hull]⟩
    obtain ⟨t,ht,hs⟩ := chain_top hc hne
    exact ⟨t,(hc.1 t ht).1,chain_hull hc hs⟩
  refine ⟨?_,sub,res⟩
  ext x
  constructor
  · intro hx
    obtain ⟨t,ht,hx⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨s,hs,hu⟩ := sub t ht
    exact Set.mem_iUnion₂.mpr ⟨s,hs,hu hx⟩
  · intro hx
    obtain ⟨s,hs,hx⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨t,ht,hx⟩ := Set.mem_iUnion₂.mp ((res s hs).symm ▸ hx :
      x ∈ ⋃ t ∈ part L (hull s), hull t)
    exact Set.mem_iUnion₂.mpr ⟨t,ht.1,hx⟩

lemma centroid_span {K : Mesh E} {s t : Finset E} (hs : s ∈ K.faces)
    (ht : t ⊆ s) (hne : s.Nonempty) (hx : s.centroid ℝ id ∈ affineSpan ℝ (t : Set E)) :
    s ⊆ t := by
  obtain ⟨u,w,hu,hw,he⟩ := eq_affineCombination_of_mem_affineSpan_image
    (show s.centroid ℝ id ∈ affineSpan ℝ (id '' (t : Set E)) by simpa using hx)
  have sub := (Finset.coe_subset.mp hu).trans ht
  have hc := s.sum_centroidWeights_eq_one_of_nonempty ℝ hne
  rw [Finset.centroid, Finset.affineCombination_eq_linear_combination _ _ _ hc,
    Finset.affineCombination_eq_linear_combination _ _ _ hw] at he
  let d := fun i => s.centroidWeights ℝ i - (if i ∈ u then w i else 0)
  have hd : s.sum d = 0 := by
    simp only [d, Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr sub, hc, hw, sub_self]
  simp only [id_eq] at he
  have hz : ∑ i ∈ s, d i • i = 0 := by
    simp only [d, sub_smul, ite_smul, zero_smul, Finset.sum_sub_distrib,
      ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr sub, he, sub_self]
  intro i hi
  apply hu
  change i ∈ u
  by_contra hi'
  have hp : (0 : ℝ) < s.card := by exact_mod_cast Finset.card_pos.mpr hne
  have hi0 := (K.indep s hs).eq_zero_of_sum_eq_zero_subtype hd hz i hi
  exact (inv_pos.mpr hp).ne' (by simpa [d, hi'] using hi0)

def centers (c : Finset (Finset E)) := c.image (fun s => s.centroid ℝ id)

lemma erase_chain {K : Mesh E} {c : Finset (Finset E)} (hc : c ∈ chains K)
    (s : Finset E) : c.erase s ∈ chains K :=
  ⟨fun t ht => hc.1 t (Finset.mem_of_mem_erase ht), fun t ht u hu =>
    hc.2 t (Finset.mem_of_mem_erase ht) u (Finset.mem_of_mem_erase hu)⟩

lemma chain_indep {K : Mesh E} {c : Finset (Finset E)} (hc : c ∈ chains K) :
    AffineIndepOn ℝ id (centers c : Set E) := by
  induction c using Finset.strongInductionOn with
  | _ c ih =>
    rcases c.eq_empty_or_nonempty with rfl|hne
    · simp [centers]
    obtain ⟨s,hs,hsub⟩ := chain_top hc hne
    have hce := erase_chain hc s
    have he : centers c = insert (s.centroid ℝ id) (centers (c.erase s)) := by
      unfold centers
      exact (congrArg (fun a => Finset.image (fun b : Finset E => b.centroid ℝ id) a) (Finset.insert_erase hs)).symm.trans (Finset.image_insert _ _ _)
    rw [he, Finset.coe_insert]
    apply (ih _ (Finset.erase_ssubset hs) hce).id_insert
    intro hx
    rcases (c.erase s).eq_empty_or_nonempty with hem|hne'
    · simp [hem, centers] at hx; exact hx
    obtain ⟨t,ht,hmax⟩ := chain_top hce hne'
    have hst := hsub t (Finset.mem_of_mem_erase ht)
    have hi : (centers (c.erase s) : Set E) ⊆ hull t :=
      (subset_convexHull ℝ _).trans (chain_hull hce hmax)
    have ha := affineSpan_mono ℝ hi
    unfold hull at ha
    rw [affineSpan_convexHull] at ha
    exact (Finset.mem_erase.mp ht).1 (Finset.Subset.antisymm hst
      (centroid_span (hc.1 s hs).1 hst (hc.1 s hs).2 (ha hx)))

lemma strict_carrier {K : Mesh E} {s t : Finset E} (hs : s ∈ K.faces)
    (ht : t ∈ K.faces) (hne : s.Nonempty) {y : E} (hy : y ∈ hull s)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (hx : (1-r) • s.centroid ℝ id + r • y ∈ hull t) : s ⊆ t := by
  have hm : (1-r) • s.centroid ℝ id + r • y ∈ hull (s ∩ t) := by
    rw [← K.meet s hs t ht]
    exact ⟨convex_convexHull ℝ _ (s.centroid_mem_convexHull hne) hy
      (sub_nonneg.mpr hr'.le) hr (sub_add_cancel _ _), hx⟩
  obtain ⟨w, -, hw, he⟩ := Finset.mem_convexHull'.mp hm
  obtain ⟨v,hv,hv1,rfl⟩ := Finset.mem_convexHull'.mp hy
  have hc := s.sum_centroidWeights_eq_one_of_nonempty ℝ hne
  rw [Finset.centroid, Finset.affineCombination_eq_linear_combination _ _ _ hc] at he
  simp only [id_eq] at he
  let d := fun i => ((1-r) * s.centroidWeights ℝ i + r * v i) - (if i ∈ t then w i else 0)
  have hd : s.sum d = 0 := by
    simp only [d, Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.sum_add_distrib, ← Finset.mul_sum,hv1,hc,hw,mul_one,sub_add_cancel,sub_self]
  have hz : ∑ i ∈ s, d i • i = 0 := by
    simp only [d, sub_smul, add_smul, mul_smul, ite_smul, zero_smul, Finset.sum_sub_distrib,
      ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.sum_add_distrib, ← Finset.smul_sum,
      he, sub_self]
  intro i hi
  by_contra hi'
  have hp : (0 : ℝ) < s.card := by exact_mod_cast Finset.card_pos.mpr hne
  have hi0 := (K.indep s hs).eq_zero_of_sum_eq_zero_subtype hd hz i hi
  have hpos := add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hr') (inv_pos.mpr hp))
    (mul_nonneg hr (hv i hi))
  exact hpos.ne' (by simpa [d,hi'] using hi0)

lemma centers_erase (c : Finset (Finset E)) {s : Finset E} (hs : s ∈ c) :
    centers c = insert (s.centroid ℝ id) (centers (c.erase s)) := by
  unfold centers
  exact (congrArg (fun a => Finset.image (fun b : Finset E => b.centroid ℝ id) a)
    (Finset.insert_erase hs)).symm.trans (Finset.image_insert _ _ _)

def ray (p y : E) (r : ℝ) := (1-r) • p + r • y

lemma ray_comp (p y : E) (r t : ℝ) : ray p (ray p y r) t = ray p y (r*t) := by
  unfold ray
  module

lemma ray_inj {p y z : E} {r : ℝ} (hr : 0 < r) (h : ray p y r = ray p z r) : y = z :=
  (smul_right_injective E hr.ne') (add_left_cancel h)

lemma chain_split {K : Mesh E} {c : Finset (Finset E)} (hc : c ∈ chains K)
    {s : Finset E} (hs : s ∈ c) (ht : ∀ t ∈ c, t ⊆ s) {x : E} (hx : x ∈ hull (centers c)) :
    x ∈ hull (centers (c.erase s)) ∨
    ((∀ u ∈ K.faces, x ∈ hull u → s ⊆ u) ∧
      (x = s.centroid ℝ id ∨ ∃ y ∈ hull (centers (c.erase s)), ∃ r : ℝ,
        0 < r ∧ r ≤ 1 ∧ x = ray (s.centroid ℝ id) y r)) := by
  have hap : x = s.centroid ℝ id → ∀ u ∈ K.faces, x ∈ hull u → s ⊆ u := by
    rintro rfl u hu h
    exact centroid_carrier (hc.1 s hs).1 hu (hc.1 s hs).2 h
  rw [centers_erase c hs, hull, Finset.coe_insert] at hx
  rcases (centers (c.erase s)).eq_empty_or_nonempty with he|hn
  · simp [he] at hx
    exact Or.inr ⟨hap hx, Or.inl hx⟩
  rw [convexHull_insert (Finset.coe_nonempty.mpr hn),convexJoin_singleton_left] at hx
  obtain ⟨y,hy,a,b,ha,hb,hab,rfl⟩ := Set.mem_iUnion₂.mp hx
  rcases ha.eq_or_lt with h|h
  · left
    simpa [← h,show b = 1 by linarith] using (show y ∈ hull (centers (c.erase s)) from hy)
  right
  rw [show a = 1-b by linarith]
  constructor
  · intro u hu hxu
    have hy' : y ∈ hull s := chain_hull (erase_chain hc s)
      (fun t h => ht t (Finset.mem_of_mem_erase h)) hy
    exact strict_carrier (hc.1 s hs).1 hu (hc.1 s hs).2 hy' hb (by linarith) hxu
  · rcases hb.eq_or_lt with h0|h0
    · left; simp [← h0]
    · exact Or.inr ⟨y,hy,b,h0,by linarith,rfl⟩

lemma base_hull {K : Mesh E} {c : Finset (Finset E)} (hc : c ∈ chains K)
    {s : Finset E} (ht : ∀ t ∈ c, t ⊆ s) {x : E} (hx : x ∈ hull (centers (c.erase s))) :
    x ∈ hull s ∧ ∃ t ∈ K.faces, x ∈ hull t ∧ ¬ s ⊆ t := by
  have hn : (c.erase s).Nonempty := by
    by_contra! h
    simp [h,centers,hull] at hx
  obtain ⟨t,ht',hu⟩ := chain_top (erase_chain hc s) hn
  have h := chain_hull (erase_chain hc s) hu hx
  have hts := ht t (Finset.mem_of_mem_erase ht')
  exact ⟨hull_mono hts h,t, (erase_chain hc s |>.1 t ht').1,h,
    fun hst => (Finset.mem_erase.mp ht').1 (Finset.Subset.antisymm hts hst)⟩

lemma ray_order {K : Mesh E} {s : Finset E} (hs : s ∈ K.faces) (hn : s.Nonempty)
    {y z : E} (hy : y ∈ hull s) (hz : ∃ t ∈ K.faces, z ∈ hull t ∧ ¬ s ⊆ t)
    {r q : ℝ} (hr : 0 < r) (hq : 0 < q)
    (h : ray (s.centroid ℝ id) y r = ray (s.centroid ℝ id) z q) : q ≤ r := by
  by_contra! hlt
  obtain ⟨t,ht,hzt,hst⟩ := hz
  apply hst
  have he : ray (s.centroid ℝ id) y (r/q) = z := by
    apply ray_inj hq (p := s.centroid ℝ id)
    rw [ray_comp, div_mul_cancel₀ _ hq.ne', h]
  rw [← he] at hzt
  exact strict_carrier hs ht hn hy (div_nonneg hr.le hq.le)
    ((div_lt_one hq).mpr hlt) hzt

lemma centers_mono {c d : Finset (Finset E)} (h : c ⊆ d) : centers c ⊆ centers d :=
  Finset.image_mono (fun s : Finset E => s.centroid ℝ id) h

lemma chain_inter {K : Mesh E} {c d : Finset (Finset E)} (hc : c ∈ chains K)
    (hd : d ∈ chains K) {x : E} (hx : x ∈ hull (centers c)) (hy : x ∈ hull (centers d)) :
    x ∈ hull (centers c ∩ centers d) := by
  induction c using Finset.strongInductionOn generalizing d x with
  | _ c ih =>
    induction d using Finset.strongInductionOn with
    | _ d jh =>
      have cn : c.Nonempty := by
        by_contra! h
        simp [h,centers,hull] at hx
      have dn : d.Nonempty := by
        by_contra! h
        simp [h,centers,hull] at hy
      obtain ⟨s,hs,hs'⟩ := chain_top hc cn
      obtain ⟨t,ht,ht'⟩ := chain_top hd dn
      rcases chain_split hc hs hs' hx with h|⟨hcs,hx'⟩
      · exact hull_mono (Finset.inter_subset_inter (centers_mono (Finset.erase_subset _ _))
          (Finset.Subset.refl _)) (ih _ (Finset.erase_ssubset hs) (erase_chain hc s) hd h hy)
      rcases chain_split hd ht ht' hy with h|⟨hdt,hy'⟩
      · exact hull_mono (Finset.inter_subset_inter (Finset.Subset.refl _)
          (centers_mono (Finset.erase_subset _ _))) (jh _ (Finset.erase_ssubset ht)
            (erase_chain hd t) h)
      have eq := Finset.Subset.antisymm (hcs t (hd.1 t ht).1 (chain_hull hd ht' hy))
        (hdt s (hc.1 s hs).1 (chain_hull hc hs' hx))
      subst t
      have ha : s.centroid ℝ id ∈ hull (centers c ∩ centers d) :=
        subset_convexHull ℝ _ (Finset.mem_inter.mpr
          ⟨Finset.mem_image.mpr ⟨s,hs,rfl⟩,Finset.mem_image.mpr ⟨s,ht,rfl⟩⟩)
      rcases hx' with h|⟨y,hcy,r,hr,hr',hxr⟩
      · rwa [h]
      rcases hy' with h|⟨z,hdz,q,hq,_,hxq⟩
      · rwa [h]
      have by' := base_hull hc hs' hcy
      have bz := base_hull hd ht' hdz
      have he := hxr.symm.trans hxq
      have hsn := hc.1 s hs
      have eq := le_antisymm (ray_order hsn.1 hsn.2 bz.1 by'.2 hq hr he.symm)
        (ray_order hsn.1 hsn.2 by'.1 bz.2 hr hq he)
      subst q
      have eq := ray_inj hr he
      subst z
      have hi := ih _ (Finset.erase_ssubset hs) (erase_chain hc s) (erase_chain hd s) hcy hdz
      have hm : y ∈ hull (centers c ∩ centers d) := hull_mono
        (Finset.inter_subset_inter (centers_mono (Finset.erase_subset _ _))
          (centers_mono (Finset.erase_subset _ _))) hi
      rw [hxr]
      exact convex_convexHull ℝ _ ha hm (sub_nonneg.mpr hr') hr.le (sub_add_cancel _ _)

lemma bary_finite (K : Mesh E) : (baryFaces K).Finite := by
  apply Set.Finite.image
  apply (K.fin.toFinset.powerset.finite_toSet).subset
  intro c hc
  exact Finset.mem_powerset.mpr fun s hs => K.fin.mem_toFinset.mpr (hc.1 s hs).1

lemma bary_down (K : Mesh E) {s t : Finset E} (ht : t ∈ baryFaces K) (h : s ⊆ t) :
    s ∈ baryFaces K := by
  obtain ⟨c,hc,rfl⟩ := ht
  refine ⟨c.filter (fun u => u.centroid ℝ id ∈ s), ⟨?_,?_⟩,?_⟩
  · exact fun u hu => hc.1 u (Finset.mem_filter.mp hu).1
  · exact fun u hu v hv => hc.2 u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1
  · ext x
    constructor
    · intro hx
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
      exact (Finset.mem_filter.mp hu).2
    · intro hx
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp (h hx)
      exact Finset.mem_image.mpr ⟨u,Finset.mem_filter.mpr ⟨hu,hx⟩,rfl⟩

def baryMesh (K : Mesh E) : Mesh E where
  faces := baryFaces K
  empty := ⟨∅,by simp [chains],by simp⟩
  down := bary_down K
  finiteStar _ := (bary_finite K).subset fun _ h => h.1
  fin := bary_finite K
  indep := by
    rintro _ ⟨c,hc,rfl⟩
    exact chain_indep hc
  meet := by
    rintro _ ⟨c,hc,rfl⟩ _ ⟨d,hd,rfl⟩
    exact Set.Subset.antisymm (fun _ h => chain_inter hc hd h.1 h.2)
      (Set.subset_inter (hull_mono Finset.inter_subset_left) (hull_mono Finset.inter_subset_right))

theorem barycentric : Specs.IndexGeometry.TOP08.Refine.barycentric := by
  intro E _ _ _ K
  have h : (baryMesh K).faces = baryFaces K := rfl
  exact ⟨_,h,bary_subdivision h,fun _ => bary_full h (bary_subdivision h)⟩

/-! ## Extension by coning

A base simplex lies in a proper old face. The new apex is the centroid.
The strict carrier property separates the open cones from old simplices,
and uniqueness of the radial parameter controls intersections of cones.
-/
def Base (s u : Finset E) : Prop := ∃ t ⊂ s, hull u ⊆ hull t

lemma Base.point {K : Mesh E} {s u : Finset E} (hs : s ∈ K.faces) (h : Base s u)
    {x : E} (hx : x ∈ hull u) :
    x ∈ hull s ∧ ∃ t ∈ K.faces, x ∈ hull t ∧ ¬ s ⊆ t := by
  obtain ⟨t,ht,hu⟩ := h
  exact ⟨hull_mono ht.1 (hu hx),t,K.down hs ht.1,hu hx,ht.2⟩

lemma Base.cone {s u : Finset E} (hn : s.Nonempty) (h : Base s u) :
    hull (insert (s.centroid ℝ id) u) ⊆ hull s := by
  obtain ⟨t,ht,hu⟩ := h
  apply convexHull_min _ (convex_convexHull ℝ _)
  rw [Finset.coe_insert]
  exact Set.insert_subset (s.centroid_mem_convexHull hn)
    ((subset_convexHull ℝ _).trans (hu.trans (hull_mono ht.1)))

lemma Base.indep {K M : Mesh E} {s u : Finset E} (hs : s ∈ K.faces) (hn : s.Nonempty)
    (hu : u ∈ M.faces) (h : Base s u) :
    AffineIndepOn ℝ id (insert (s.centroid ℝ id) (u : Set E)) := by
  apply AffineIndepOn.id_insert (show AffineIndepOn ℝ id (u : Set E) from M.indep u hu)
  obtain ⟨t,ht,hut⟩ := h
  intro hx
  have ha := affineSpan_mono ℝ ((subset_convexHull ℝ _).trans hut)
  unfold hull at ha
  rw [affineSpan_convexHull] at ha
  exact ht.2 (centroid_span hs ht.1 hn (ha hx))

lemma cone_split {K : Mesh E} {s u : Finset E} (hs : s ∈ K.faces) (hn : s.Nonempty)
    (hu : Base s u) {x : E} (hx : x ∈ hull (insert (s.centroid ℝ id) u)) :
    x ∈ hull u ∨ (∀ t ∈ K.faces, x ∈ hull t → s ⊆ t) := by
  rcases u.eq_empty_or_nonempty with rfl|hne
  · simp [hull] at hx
    exact Or.inr fun _ ht hy => centroid_carrier hs ht hn (hx ▸ hy)
  rw [hull,Finset.coe_insert,convexHull_insert (Finset.coe_nonempty.mpr hne),
    convexJoin_singleton_left] at hx
  obtain ⟨y,hy,a,b,ha,hb,hab,rfl⟩ := Set.mem_iUnion₂.mp hx
  rcases ha.eq_or_lt with h|h
  · left
    simpa [← h, show b = 1 by linarith] using (show y ∈ hull u from hy)
  right
  rw [show a = 1-b by linarith]
  exact fun _ ht hxt => strict_carrier hs ht hn (hu.point hs hy).1 hb (by linarith) hxt

lemma cone_ray {p x : E} {u : Finset E} (hx : x ∈ hull (insert p u)) (hp : x ≠ p) :
    ∃ y ∈ hull u, ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ x = ray p y r := by
  rcases u.eq_empty_or_nonempty with rfl|hne
  · simp [hull,hp] at hx
  rw [hull,Finset.coe_insert,convexHull_insert (Finset.coe_nonempty.mpr hne),
    convexJoin_singleton_left] at hx
  obtain ⟨y,hy,a,b,ha,hb,hab,rfl⟩ := Set.mem_iUnion₂.mp hx
  rcases hb.eq_or_lt with h|h
  · exact False.elim (hp (by simp [← h, show a = 1 by linarith]))
  exact ⟨y,hy,b,h,by linarith,by rw [ray,show a = 1-b by linarith]⟩

lemma cone_inter {K M : Mesh E} {s u v : Finset E} (hs : s ∈ K.faces) (hn : s.Nonempty)
    (hu : u ∈ M.faces) (hv : v ∈ M.faces) (bu : Base s u) (bv : Base s v)
    {x : E} (hx : x ∈ hull (insert (s.centroid ℝ id) u))
    (hy : x ∈ hull (insert (s.centroid ℝ id) v)) :
    x ∈ hull (insert (s.centroid ℝ id) u ∩ insert (s.centroid ℝ id) v) := by
  have ha : s.centroid ℝ id ∈ hull (insert (s.centroid ℝ id) u ∩ insert (s.centroid ℝ id) v) :=
    subset_convexHull ℝ _ (Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _,
      Finset.mem_insert_self _ _⟩)
  by_cases hp : x = s.centroid ℝ id
  · rwa [hp]
  obtain ⟨y,hcy,r,hr,hr',hxr⟩ := cone_ray hx hp
  obtain ⟨z,hdz,q,hq,_,hxq⟩ := cone_ray hy hp
  have by' := bu.point hs hcy
  have bz := bv.point hs hdz
  have he := hxr.symm.trans hxq
  have eq := le_antisymm (ray_order hs hn bz.1 by'.2 hq hr he.symm)
    (ray_order hs hn by'.1 bz.2 hr hq he)
  subst q
  have eq := ray_inj hr he
  subst z
  have hi : y ∈ hull (u ∩ v) := by rw [← M.meet u hu v hv]; exact ⟨hcy,hdz⟩
  have hm := hull_mono (Finset.inter_subset_inter (Finset.subset_insert (s.centroid ℝ id) u)
    (Finset.subset_insert (s.centroid ℝ id) v)) hi
  rw [hxr]
  exact convex_convexHull ℝ _ ha hm (sub_nonneg.mpr hr') hr.le (sub_add_cancel _ _)

def attachFaces (M : Mesh E) (s : Finset E) :=
  M.faces ∪ (fun u => insert (s.centroid ℝ id) u) '' {u ∈ M.faces | Base s u}

lemma attach_fin (M : Mesh E) (s : Finset E) : (attachFaces M s).Finite :=
  M.fin.union ((M.fin.subset (fun _ h => h.1)).image _)

lemma attach_down {M : Mesh E} {s u v : Finset E} (hu : u ∈ attachFaces M s)
    (hv : v ⊆ u) : v ∈ attachFaces M s := by
  rcases hu with hu|⟨w,⟨hw,t,ht,hw'⟩,rfl⟩
  · exact Or.inl (M.down hu hv)
  have h : v.erase (s.centroid ℝ id) ⊆ w := by
    intro i hi
    exact (Finset.mem_insert.mp (hv (Finset.mem_of_mem_erase hi))).resolve_left
      (Finset.mem_erase.mp hi).1
  by_cases hp : s.centroid ℝ id ∈ v
  · exact Or.inr ⟨_, ⟨M.down hw h,t,ht,(hull_mono h).trans hw'⟩,Finset.insert_erase hp⟩
  rw [Finset.erase_eq_of_notMem hp] at h
  exact Or.inl (M.down hw h)

def Outside (K M : Mesh E) (s : Finset E) :=
  ∀ u ∈ M.faces, ∃ t ∈ K.faces, hull u ⊆ hull t ∧ ¬ s ⊆ t

lemma attach_cross {K M : Mesh E} {s u v : Finset E} (hs : s ∈ K.faces)
    (hn : s.Nonempty) (ho : Outside K M s) (hu : u ∈ M.faces)
    (hv : v ∈ M.faces) (bv : Base s v) {x : E} (hx : x ∈ hull u)
    (hy : x ∈ hull (insert (s.centroid ℝ id) v)) :
    x ∈ hull (u ∩ insert (s.centroid ℝ id) v) := by
  obtain ⟨t,ht,hut,hst⟩ := ho u hu
  rcases cone_split hs hn bv hy with h|h
  · apply hull_mono (Finset.inter_subset_inter (Finset.Subset.refl _) (Finset.subset_insert _ _))
    rw [← M.meet u hu v hv]
    exact ⟨hx,h⟩
  exact False.elim (hst (h t ht (hut hx)))

def attachMesh {K M : Mesh E} {s : Finset E} (hs : s ∈ K.faces) (hn : s.Nonempty)
    (ho : Outside K M s) : Mesh E where
  faces := attachFaces M s
  empty := Or.inl M.empty
  down := attach_down
  finiteStar _ := (attach_fin M s).subset fun _ h => h.1
  fin := attach_fin M s
  indep := by
    rintro u (hu|⟨v,⟨hv,bv⟩,rfl⟩)
    · exact M.indep u hu
    · change AffineIndepOn ℝ id (↑(insert (s.centroid ℝ id) v) : Set E)
      rw [Finset.coe_insert]
      exact bv.indep hs hn hv
  meet := by
    intro u hu v hv
    apply Set.Subset.antisymm _ (Set.subset_inter (hull_mono Finset.inter_subset_left)
      (hull_mono Finset.inter_subset_right))
    rintro x ⟨hx,hy⟩
    rcases hu with hu|⟨a,⟨ha,ba⟩,rfl⟩ <;> rcases hv with hv|⟨b,⟨hb,bb⟩,rfl⟩
    · rw [← M.meet u hu v hv]; exact ⟨hx,hy⟩
    · exact attach_cross hs hn ho hu hb bb hx hy
    · rw [Finset.inter_comm]; exact attach_cross hs hn ho hv ha ba hy hx
    · exact cone_inter hs hn ha hb ba bb hx hy

lemma attach_respects {K M : Mesh E} {s : Finset E} (hs : s ∈ K.faces) (hn : s.Nonempty)
    (ho : Outside K M s) (h : ∀ t ⊂ s, Respects M (hull t)) :
    Respects (attachMesh hs hn ho) (hull s) := by
  apply Set.Subset.antisymm (Set.iUnion₂_subset fun _ ht => ht.2)
  intro x hx
  have H : ∀ u ∈ M.faces, Base s u →
      insert (s.centroid ℝ id) u ∈ part (attachMesh hs hn ho) (hull s) :=
    fun u hu bu => ⟨Or.inr ⟨u,⟨hu,bu⟩,rfl⟩,bu.cone hn⟩
  rcases cone_step s hx with rfl|⟨i,y,hi,hy,hxy⟩
  · have b : Base s ∅ := ⟨∅,Finset.empty_ssubset.mpr hn,Set.Subset.rfl⟩
    exact Set.mem_iUnion₂.mpr ⟨_,H _ M.empty b,subset_convexHull ℝ _
      (Finset.mem_insert_self _ _)⟩
  have he := Finset.erase_ssubset hi
  obtain ⟨u,hu,hy⟩ := Set.mem_iUnion₂.mp ((h _ he).symm ▸ hy :
    y ∈ ⋃ u ∈ part M (hull (s.erase i)), hull u)
  refine Set.mem_iUnion₂.mpr ⟨_,H _ hu.1 ⟨_,he,hu.2⟩,?_⟩
  exact (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _
    (Finset.mem_insert_self _ _)) (hull_mono (Finset.subset_insert _ _) hy) hxy

lemma Respects.mono {K L : Mesh E} {A : Set E} (h : Respects K A)
    (hkl : K.faces ⊆ L.faces) : Respects L A := by
  apply Set.Subset.antisymm (Set.iUnion₂_subset fun _ ht => ht.2)
  intro x hx
  obtain ⟨u,hu,hx⟩ := Set.mem_iUnion₂.mp (h.symm ▸ hx : x ∈ ⋃ u ∈ part K A, hull u)
  exact Set.mem_iUnion₂.mpr ⟨u,⟨hkl hu.1,hu.2⟩,hx⟩

/-- Downward closed families already subdivided, with agreement on H.
A maximal family contains every face by the one-simplex extension. -/
def Stages (K H L : Mesh E) : Set (Set (Finset E)) :=
  {D | H.faces ⊆ D ∧ D ⊆ K.faces ∧ (∀ s ∈ D, ∀ t ⊆ s, t ∈ D) ∧
    ∃ M : Mesh E, part M (space H) = L.faces ∧
      (∀ u ∈ M.faces, ∃ t ∈ D, hull u ⊆ hull t) ∧ ∀ t ∈ D, Respects M (hull t)}

lemma stage_step {K H L : Mesh E} {D : Set (Finset E)} (hD : D ∈ Stages K H L)
    {s : Finset E} (hs : s ∈ K.faces) (hnot : s ∉ D) (hbd : ∀ t ⊂ s, t ∈ D) :
    insert s D ∈ Stages K H L := by
  obtain ⟨hH,hK,hd,M,hM,hsub,hres⟩ := hD
  have hn : s.Nonempty := by
    by_contra! h
    exact hnot (h.symm ▸ hH H.empty)
  have ho : Outside K M s := by
    intro u hu
    obtain ⟨t,ht,hut⟩ := hsub u hu
    exact ⟨t,hK ht,hut,fun h => hnot (hd t ht s h)⟩
  refine ⟨hH.trans (Set.subset_insert _ _),Set.insert_subset hs hK,?_,
    attachMesh hs hn ho,?_,?_,?_⟩
  · rintro u (rfl|hu) t h
    · by_cases ht : u ⊆ t
      · exact Or.inl (Finset.Subset.antisymm h ht)
      · exact Or.inr (hbd t ⟨h,ht⟩)
    · exact Or.inr (hd u hu t h)
  · rw [← hM]
    ext u
    constructor
    · rintro ⟨hu,h⟩
      rcases hu with hu|⟨v,_,rfl⟩
      · exact ⟨hu,h⟩
      have hc : s.centroid ℝ id ∈ space H := h (subset_convexHull ℝ _
        (Finset.mem_insert_self _ _))
      obtain ⟨t,ht,hct⟩ := Set.mem_iUnion₂.mp hc
      exact False.elim (hnot (hd t (hH ht) s (centroid_carrier hs (hK (hH ht)) hn hct)))
    · exact fun h => ⟨Or.inl h.1,h.2⟩
  · rintro u (hu|⟨v,⟨_,bv⟩,rfl⟩)
    · obtain ⟨t,ht,h⟩ := hsub u hu
      exact ⟨t,Or.inr ht,h⟩
    · exact ⟨s,Or.inl rfl,bv.cone hn⟩
  · rintro t (rfl|ht)
    · exact attach_respects hs hn ho fun u hu => hres u (hbd u hu)
    · exact (hres t ht).mono fun _ hu => Or.inl hu

lemma subdivision_of_pieces {K L : Mesh E}
    (h : ∀ u ∈ L.faces, ∃ t ∈ K.faces, hull u ⊆ hull t)
    (r : ∀ t ∈ K.faces, Respects L (hull t)) : Subdivision K L := by
  refine ⟨?_,h,r⟩
  apply Set.Subset.antisymm
  · apply Set.iUnion₂_subset
    intro u hu
    obtain ⟨t,ht,hs⟩ := h u hu
    exact hs.trans (Set.subset_iUnion₂ (s := fun t _ => hull t) t ht)
  · apply Set.iUnion₂_subset
    intro t ht
    rw [show hull t = ⋃ u ∈ part L (hull t), hull u from (r t ht).symm]
    exact Set.iUnion₂_subset fun u hu => Set.subset_iUnion₂ (s := fun t _ => hull t) u hu.1

theorem extend : Specs.IndexGeometry.TOP08.Refine.extend := by
  intro E _ _ _ K H L hkh hl
  have hstart : H.faces ∈ Stages K H L := by
    refine ⟨Set.Subset.rfl,hkh,fun _ hs _ ht => H.down hs ht,L,?_,hl.2.1,hl.2.2⟩
    ext t
    refine ⟨fun h => h.1,fun ht => ⟨ht,?_⟩⟩
    rw [← hl.1]
    exact fun x hx => Set.mem_iUnion₂.mpr ⟨t,ht,hx⟩
  have hf : (Stages K H L).Finite := K.fin.powerset.subset fun _ h => h.2.1
  obtain ⟨D,hD,hmax⟩ := hf.exists_maximal ⟨_,hstart⟩
  have he : D = K.faces := by
    refine Set.Subset.antisymm hD.2.1 ?_
    by_contra h
    obtain ⟨s,⟨hs,hnot⟩,hmin⟩ := ((show (K.faces \ D).Finite from K.fin.sdiff)).exists_minimal
      (Set.not_subset.mp h |>.imp fun _ hx => hx)
    have hb : ∀ t ⊂ s, t ∈ D := by
      intro t ht
      by_contra ht'
      exact ht.2 (hmin ⟨K.down hs ht.1,ht'⟩ ht.1)
    exact hnot (hmax (stage_step hD hs hnot hb) (Set.subset_insert _ _) (Set.mem_insert _ _))
  subst D
  obtain ⟨_,_,_,M,hM,hsub,hres⟩ := hD
  exact ⟨M,subdivision_of_pieces hsub hres,hM⟩

/-! ## Compatible subdivisions of the two sources -/
lemma in_space {K : Mesh E} {s : Finset E} (hs : s ∈ K.faces) : hull s ⊆ space K :=
  fun _ hx => Set.mem_iUnion₂.mpr ⟨s,hs,hx⟩

lemma poly_hull (s : Finset E) : Poly (hull s) :=
  ⟨{s},Set.finite_singleton _,by simp⟩

lemma poly_space (K : Mesh E) : Poly (space K) := ⟨_,K.fin,rfl⟩

lemma Respects.subset {K : Mesh E} {A : Set E} (h : Respects K A) : A ⊆ space K := by
  intro x hx
  obtain ⟨s,hs,hx⟩ := Set.mem_iUnion₂.mp (h.symm ▸ hx : x ∈ ⋃ s ∈ part K A, hull s)
  exact in_space hs.1 hx

def restrictMesh (K : Mesh E) (A : Set E) : Mesh E where
  faces := part K A
  empty := ⟨K.empty,by simp [hull]⟩
  down := fun h h' => ⟨K.down h.1 h',(hull_mono h').trans h.2⟩
  finiteStar v := (K.finiteStar v).subset fun _ h => ⟨h.1.1,h.2⟩
  fin := K.fin.subset fun _ h => h.1
  indep := fun _ h => K.indep _ h.1
  meet := fun _ h _ h' => K.meet _ h.1 _ h'.1

lemma Full.refine {K M : Mesh E} {A : Set E} (h : Full K A)
    (hd : Subdivision K M) : Full M A := by
  refine ⟨h.1.refine hd.2.2, ?_⟩
  intro u hu hv
  obtain ⟨s,hs,hsub⟩ := hd.2.1 u hu
  let t := s.filter (· ∈ A)
  have ht : t ⊆ s := Finset.filter_subset _ _
  apply Set.Subset.trans _ (h.2 t (K.down hs ht) (fun _ hx => (Finset.mem_filter.mp hx).2))
  apply convexHull_min _ (convex_convexHull ℝ _)
  intro x hx
  obtain ⟨v,⟨hvk,hva⟩,hxv⟩ := Set.mem_iUnion₂.mp
    (h.1.symm ▸ hv hx : x ∈ ⋃ v ∈ part K A, hull v)
  have hm : x ∈ hull (s ∩ v) := by
    rw [← K.meet s hs v hvk]
    exact ⟨hsub (subset_convexHull ℝ _ hx),hxv⟩
  apply hull_mono _ hm
  intro y hy
  obtain ⟨hy,hy'⟩ := Finset.mem_inter.mp hy
  exact Finset.mem_filter.mpr ⟨hy,hva (subset_convexHull ℝ _ hy')⟩

def OnFaces (K : Mesh E) (f : E → F) : Prop :=
  ∀ s ∈ K.faces, ∃ L : E →ᵃ[ℝ] F, Set.EqOn f L (hull s)

lemma OnFaces.image {K : Mesh E} {f : E → F} (h : OnFaces K f)
    {s : Finset E} (hs : s ∈ K.faces) : f '' hull s = hull (s.image f) := by
  obtain ⟨L,hL⟩ := h s hs
  rw [hL.image_eq, hull, L.image_convexHull, hull, Finset.coe_image,
    (hL.mono (subset_convexHull ℝ _)).image_eq]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] in
lemma lift_subface {s : Finset E} {t : Finset F} {f : E → F} (h : t ⊆ s.image f) :
    ∃ u ⊆ s, u.image f = t := by
  refine ⟨s.filter (fun x => f x ∈ t),Finset.filter_subset _ _,?_⟩
  ext y
  constructor
  · intro hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    exact (Finset.mem_filter.mp hx).2
  · intro hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp (h hy)
    exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,hy⟩,rfl⟩

/-- If an image simplex were dependent, Carathéodory would put the
image of its centroid in the image of a proper face. Injectivity rules this out. -/
lemma OnFaces.indep {K : Mesh E} {f : E → F} (h : OnFaces K f) (hi : Set.InjOn f (space K))
    {s : Finset E} (hs : s ∈ K.faces) :
    AffineIndependent ℝ (fun x : ↥(s.image f) => x.val) := by
  rcases s.eq_empty_or_nonempty with rfl|hn
  · change AffineIndepOn ℝ id (↑((∅ : Finset E).image f) : Set F)
    simp
  by_contra hbad
  have hx : f (s.centroid ℝ id) ∈ hull (s.image f) := by
    rw [← h.image hs]
    exact Set.mem_image_of_mem f (s.centroid_mem_convexHull hn)
  obtain ⟨y,hy⟩ := Caratheodory.mem_convexHull_erase hbad hx
  obtain ⟨u,hu,he⟩ := lift_subface (Finset.erase_subset y.val (s.image f))
  have huk := K.down hs hu
  change f (s.centroid ℝ id) ∈ hull ((s.image f).erase y.val) at hy
  rw [← he, ← h.image huk] at hy
  obtain ⟨z,hz,hz'⟩ := hy
  have eq := hi (in_space huk hz) (in_space hs (s.centroid_mem_convexHull hn)) hz'
  subst z
  have heq := Finset.Subset.antisymm hu (centroid_carrier hs huk hn hz)
  subst u
  exact (Finset.erase_ssubset y.property).ne he.symm

lemma OnFaces.meet {K : Mesh E} {f : E → F} (h : OnFaces K f) (hi : Set.InjOn f (space K))
    {s t : Finset E} (hs : s ∈ K.faces) (ht : t ∈ K.faces) :
    hull (s.image f) ∩ hull (t.image f) = hull (s.image f ∩ t.image f) := by
  apply Set.Subset.antisymm _ (Set.subset_inter (hull_mono Finset.inter_subset_left)
    (hull_mono Finset.inter_subset_right))
  rw [← h.image hs, ← h.image ht]
  rintro _ ⟨⟨x,hx,rfl⟩,y,hy,he⟩
  have eq := hi (in_space ht hy) (in_space hs hx) he
  subst y
  have hm : x ∈ hull (s ∩ t) := by rw [← K.meet s hs t ht]; exact ⟨hx,hy⟩
  have hm' := Set.mem_image_of_mem f hm
  rw [h.image (K.down hs Finset.inter_subset_left)] at hm'
  exact hull_mono (Finset.subset_inter (Finset.image_mono f Finset.inter_subset_left)
    (Finset.image_mono f Finset.inter_subset_right)) hm'

def pushMesh {K : Mesh E} {f : E → F} (h : OnFaces K f) (hi : Set.InjOn f (space K)) :
    Mesh F where
  faces := (fun s : Finset E => s.image f) '' K.faces
  empty := ⟨∅,K.empty,by simp⟩
  down := by
    rintro t _ ⟨s,hs,rfl⟩ hsub
    obtain ⟨u,hu,he⟩ := lift_subface hsub
    exact ⟨u,K.down hs hu,he⟩
  finiteStar _ := (K.fin.image _).subset fun _ h => h.1
  fin := K.fin.image _
  indep := by
    rintro _ ⟨s,hs,rfl⟩
    exact h.indep hi hs
  meet := by
    rintro _ ⟨s,hs,rfl⟩ _ ⟨t,ht,rfl⟩
    exact h.meet hi hs ht

lemma space_push {K : Mesh E} {f : E → F} (h : OnFaces K f) (hi : Set.InjOn f (space K)) :
    space (pushMesh h hi) = f '' space K := by
  ext y
  constructor
  · intro hy
    obtain ⟨_,⟨s,hs,rfl⟩,hy⟩ := Set.mem_iUnion₂.mp hy
    exact Set.image_mono (in_space hs) (by rwa [h.image hs])
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨s,hs,hx⟩ := Set.mem_iUnion₂.mp hx
    exact Set.mem_iUnion₂.mpr ⟨s.image f,⟨s,hs,rfl⟩,by rw [← h.image hs]; exact ⟨x,hx,rfl⟩⟩

lemma cover_face {K : Mesh E} {s : Finset E} (hs : s ∈ K.faces) {ι : Type}
    {T : Set ι} {g : ι → Set E} (h : ∀ i ∈ T, Respects K (g i))
    (he : (⋃ i ∈ T, g i) = space K) (hn : T.Nonempty) : ∃ i ∈ T, hull s ⊆ g i := by
  rcases s.eq_empty_or_nonempty with rfl|hne
  · obtain ⟨i,hi⟩ := hn
    exact ⟨i,hi,by simp [hull]⟩
  have hx := in_space hs (s.centroid_mem_convexHull hne)
  rw [← he] at hx
  obtain ⟨i,hi,hx⟩ := Set.mem_iUnion₂.mp hx
  exact ⟨i,hi,hull_of_centroid_mem (h i hi) hs hne hx⟩

lemma sub_of_respects {K L : Mesh E} (he : space L = space K)
    (h : ∀ s ∈ K.faces, Respects L (hull s)) : Subdivision K L :=
  subdivision_of_pieces (fun _ ht => cover_face ht h he.symm ⟨∅,K.empty⟩) h

lemma push_respects {K : Mesh E} {f : E → F} (h : OnFaces K f) (hi : Set.InjOn f (space K))
    {B : Set F} (hb : B ⊆ f '' space K) (hr : Respects K (space K ∩ f ⁻¹' B)) :
    Respects (pushMesh h hi) B := by
  apply Set.Subset.antisymm (Set.iUnion₂_subset fun _ ht => ht.2)
  intro y hy
  obtain ⟨x,hx,rfl⟩ := hb hy
  have hm : x ∈ space K ∩ f ⁻¹' B := ⟨hx,hy⟩
  rw [← show (⋃ s ∈ part K (space K ∩ f ⁻¹' B), hull s) = _ from hr] at hm
  obtain ⟨s,hs,hx⟩ := Set.mem_iUnion₂.mp hm
  refine Set.mem_iUnion₂.mpr ⟨s.image f,⟨⟨s,hs.1,rfl⟩,?_⟩,?_⟩ <;> rw [← h.image hs.1]
  · rintro _ ⟨z,hz,rfl⟩
    exact (hs.2 hz).2
  · exact ⟨x,hx,rfl⟩

lemma Poly.image {A : Set E} {f : E → F} (hp : Piecewise A f) : Poly (f '' A) := by
  obtain ⟨T,hT,rfl,hf⟩ := hp
  refine ⟨(fun s : Finset E => s.image f) '' T,hT.image _,?_⟩
  have he : ∀ s ∈ T, f '' hull s = hull (s.image f) := by
    intro s hs
    obtain ⟨L,hL⟩ := hf s hs
    rw [hL.image_eq,hull,L.image_convexHull,hull,Finset.coe_image,
      (hL.mono (subset_convexHull ℝ _)).image_eq]
  ext y
  constructor
  · intro hy
    obtain ⟨_,⟨s,hs,rfl⟩,hy⟩ := Set.mem_iUnion₂.mp hy
    exact Set.image_mono (show hull s ⊆ ⋃ s ∈ T, hull s from
      fun x hx => Set.mem_iUnion₂.mpr ⟨s,hs,hx⟩) (by rwa [he s hs])
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨s,hs,hx⟩ := Set.mem_iUnion₂.mp hx
    exact Set.mem_iUnion₂.mpr ⟨s.image f,⟨s,hs,rfl⟩,by rw [← he s hs]; exact ⟨x,hx,rfl⟩⟩

lemma Family.insert {P A : Set E} {D : Set (Set E)} (h : Family P D) (ha : Poly A)
    (hs : A ⊆ P) : Family P (insert A D) :=
  ⟨h.1,h.2.1.insert _,by rintro U (rfl|hu); exact ⟨ha,hs⟩; exact h.2.2 U hu⟩

lemma Family.union {P : Set E} {D G : Set (Set E)} (h : Family P D)
    (g : Family P G) : Family P (D ∪ G) :=
  ⟨h.1,h.2.1.union g.2.1, fun U hu => hu.elim (h.2.2 U) (g.2.2 U)⟩

lemma family_hulls {T : Set (Finset E)} (h : T.Finite) :
    Family (⋃ s ∈ T, hull s) (hull '' T) := by
  refine ⟨⟨T,h,rfl⟩,h.image _,?_⟩
  rintro _ ⟨s,hs,rfl⟩
  exact ⟨poly_hull s,fun x hx => Set.mem_iUnion₂.mpr ⟨s,hs,hx⟩⟩

lemma match_subdivision [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (hc : Specs.IndexGeometry.TOP08.Refine.common)
    (K : Mesh E) (L : Mesh F) (f : E → F) (hp : Piecewise (space K) f)
    (hb : Set.BijOn f (space K) (space L)) :
    ∃ (M : Mesh E) (N : Mesh F), Subdivision K M ∧ Subdivision L N ∧
      (fun s : Finset E => s.image f) '' M.faces = N.faces ∧ OnFaces M f := by
  obtain ⟨T,hT,he,hf⟩ := hp
  have ha : Piecewise (space K) f := ⟨T,hT,he,hf⟩
  let g := fun s : Finset F => space K ∩ f ⁻¹' hull s
  have hG : Family (space K) (g '' L.faces) := by
    refine ⟨poly_space K,L.fin.image _,?_⟩
    rintro _ ⟨s,hs,rfl⟩
    exact ⟨inverseImage E F _ _ _ ha (poly_hull s),Set.inter_subset_left⟩
  have ht : Family (space K) (hull '' T) := he ▸ family_hulls hT
  have hk : Family (space K) (hull '' K.faces) := family_hulls K.fin
  obtain ⟨M,hm,hr⟩ := hc E _ _ ((hk.union ht).union hG)
  have hkm : Subdivision K M := sub_of_respects hm fun s hs =>
    (hr _ (Or.inl (Or.inl ⟨s,hs,rfl⟩))).1
  have hmf : OnFaces M f := by
    intro s hs
    by_cases hn : T.Nonempty
    · have hr' : ∀ t ∈ T, Respects M (hull t) :=
        fun t ht => (hr _ (Or.inl (Or.inr ⟨t,ht,rfl⟩))).1
      obtain ⟨t,ht',hst⟩ := cover_face hs hr' (he.trans hm.symm) hn
      obtain ⟨a,ha⟩ := hf t ht'
      exact ⟨a,ha.mono hst⟩
    · have hem : space M = ∅ := by rw [hm,← he,Set.not_nonempty_iff_eq_empty.mp hn]; simp
      exact ⟨0,fun _ hx => False.elim (by have := in_space hs hx; rwa [hem] at this)⟩
  have hi : Set.InjOn f (space M) := hm.symm ▸ hb.injOn
  have he' : f '' space M = space L := by rw [hm,hb.image_eq]
  refine ⟨M,pushMesh hmf hi,hkm,sub_of_respects ((space_push hmf hi).trans he') ?_,rfl,hmf⟩
  intro s hs
  apply push_respects hmf hi (he'.symm ▸ in_space hs)
  rw [hm]
  exact (hr _ (Or.inr ⟨s,hs,rfl⟩)).1

lemma extend_part [FiniteDimensional ℝ E] {K M : Mesh E} {A : Set E}
    (h : Respects K A) (hd : Subdivision (restrictMesh K A) M) :
    ∃ K' : Mesh E, Subdivision K K' ∧ part K' A = M.faces := by
  obtain ⟨K',hk',he⟩ := extend E K (restrictMesh K A) M (fun _ ht => ht.1) hd
  rw [show space (restrictMesh K A) = A from h] at he
  exact ⟨K',hk',he⟩

theorem simultaneous_of_common (hc : Specs.IndexGeometry.TOP08.Refine.common) :
    Specs.IndexGeometry.TOP08.Refine.simultaneous := by
  intro E _ _ _ F _ _ _ P A Q B D G f hP hQ hA hB hp hb
  have pa : Poly A := by obtain ⟨T,hT,he,_⟩ := hp; exact ⟨T,hT,he⟩
  have pb := Poly.image hp
  rw [hb.image_eq] at pb
  obtain ⟨K,hk,hd⟩ := hc E _ _ (hP.insert pa hA)
  obtain ⟨L,hl,hg⟩ := hc F _ _ (hQ.insert pb hB)
  have ha := hd A (Set.mem_insert _ _)
  have hb' := hg B (Set.mem_insert _ _)
  have he : space (restrictMesh K A) = A := ha.1
  have he' : space (restrictMesh L B) = B := hb'.1
  obtain ⟨M,N,hm,hn,hf,hf'⟩ := match_subdivision hc (restrictMesh K A)
    (restrictMesh L B) f (by rwa [he]) (by rwa [he,he'])
  obtain ⟨K',hk',hkm⟩ := extend_part ha.1 hm
  obtain ⟨L',hl',hln⟩ := extend_part hb'.1 hn
  refine ⟨K',L',hk'.1.trans hk,hl'.1.trans hl,
    fun U hu => (hd U (Or.inr hu)).refine hk',fun U hu => (hg U (Or.inr hu)).refine hl',
    ha.refine hk',hb'.refine hl',?_⟩
  rw [Matched,hkm,hln]
  exact ⟨hf,hf'⟩


/-! ## Hyperplane refinement

A profile records all nonnegative tests. Including both signs of each
test records vanishing too. Enlarging a profile moves to a face of the
closed cell. Stability means that these moves stay inside the given set.
-/
abbrev Tests (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := Set (E →ᵃ[ℝ] ℝ)

def profile (T : Tests E) (x : E) : Tests E := {g ∈ T | 0 ≤ g x}

def Stable (T : Tests E) (A : Set E) : Prop :=
  ∀ x ∈ A, ∀ y, profile T x ⊆ profile T y → y ∈ A

lemma Stable.mono {T U : Tests E} {A : Set E} (h : Stable T A) (ht : T ⊆ U) :
    Stable U A := by
  intro x hx y hxy
  exact h x hx y fun g hg => ⟨hg.1,(hxy ⟨ht hg.1,hg.2⟩).2⟩

lemma collect_tests {ι : Type} {I : Set ι} {A : ι → Set E} (hi : I.Finite)
    (h : ∀ i ∈ I, ∃ T : Tests E, T.Finite ∧ Stable T (A i)) :
    ∃ T : Tests E, T.Finite ∧ ∀ i ∈ I, Stable T (A i) := by
  choose! U hu hs using h
  exact ⟨⋃ i ∈ I, U i, hi.biUnion hu,fun i h' => (hs i h').mono fun g hg =>
    Set.mem_iUnion₂.mpr ⟨i,h',hg⟩⟩

lemma simplex_tests [FiniteDimensional ℝ E] (s : Finset E)
    (hs : AffineIndependent ℝ (fun x : ↥s => x.val)) :
    ∃ T : Tests E, T.Finite ∧ Stable T (hull s) := by
  obtain ⟨t,hst,ht,htop⟩ := exists_subset_affineIndependent_affineSpan_eq_top hs
  let b : AffineBasis (↥t) ℝ E := ⟨Subtype.val,ht,by rw [Subtype.range_coe,htop]⟩
  let := b.finite
  let := Fintype.ofFinite (↥t)
  refine ⟨Set.range b.coord ∪ Set.range (fun i => -b.coord i),
    (Set.finite_range _).union (Set.finite_range _),?_⟩
  intro x hx y hxy
  have hsub : (s : Set E) ⊆ Set.range b := fun z hz => ⟨⟨z,hst hz⟩,rfl⟩
  have hnx : ∀ i, 0 ≤ b.coord i x := by
    have hm := convexHull_mono (𝕜 := ℝ) hsub hx
    rwa [b.convexHull_eq_nonneg_coord] at hm
  have hny : ∀ i, 0 ≤ b.coord i y :=
    fun i => (hxy (show b.coord i ∈ _ from ⟨Or.inl ⟨i,rfl⟩,hnx i⟩)).2
  have zero : ∀ i, b i ∉ s → b.coord i y = 0 := by
    intro i hi
    have hz : x ∈ (b.coord i) ⁻¹' ({0} : Set ℝ) := by
      refine convexHull_min ?_ (Convex.affine_preimage _ (convex_singleton _)) hx
      intro z hz
      obtain ⟨j,rfl⟩ := hsub hz
      exact b.coord_apply_ne (fun he => hi (he.symm ▸ hz))
    change b.coord i x = 0 at hz
    have hneg : 0 ≤ (-b.coord i) y :=
      (hxy (show -b.coord i ∈ _ from ⟨Or.inr ⟨i,rfl⟩,by simp [hz]⟩)).2
    exact le_antisymm (by simpa using hneg) (hny i)
  let U := Finset.univ.filter (fun i => b i ∈ s)
  have hU : ∀ i ∈ Finset.univ, i ∉ U → b.coord i y = 0 :=
    fun i _ hi => zero i (fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
  have hsum : ∑ i ∈ U, b.coord i y = 1 :=
    (Finset.sum_subset (Finset.subset_univ _) hU).trans (b.sum_coord_apply_eq_one y)
  have hm := U.centerMass_mem_convexHull (w := fun i => b.coord i y)
    (z := b) (s := (s : Set E)) (fun i _ => hny i) (by rw [hsum]; norm_num)
    (fun i hi => (Finset.mem_filter.mp hi).2)
  rw [Finset.centerMass_eq_of_sum_1 _ _ hsum,Finset.sum_subset (Finset.subset_univ U)
    (fun i hi hn => by rw [hU i hi hn,zero_smul]),
    ← Finset.affineCombination_eq_linear_combination _ _ _ (b.sum_coord_apply_eq_one y),
    b.affineCombination_coord_eq_self] at hm
  exact hm

lemma hull_tests [FiniteDimensional ℝ E] (s : Finset E) :
    ∃ T : Tests E, T.Finite ∧ Stable T (hull s) := by
  let I := {t : Finset E | t ⊆ s ∧ AffineIndependent ℝ (fun x : ↥t => x.val)}
  have hi : I.Finite := s.powerset.finite_toSet.subset fun _ h => Finset.mem_powerset.mpr h.1
  obtain ⟨T,hT,ht⟩ := collect_tests (A := hull) hi (fun t h => simplex_tests t h.2)
  refine ⟨T,hT,?_⟩
  intro x hx y hy
  rw [hull,convexHull_eq_union] at hx
  simp only [Set.mem_iUnion,exists_prop] at hx
  obtain ⟨t,hts,hti,hx⟩ := hx
  exact hull_mono (Finset.coe_subset.mp hts) (ht t ⟨Finset.coe_subset.mp hts,hti⟩ x hx y hy)

lemma Poly.tests [FiniteDimensional ℝ E] {P : Set E} (h : Poly P) :
    ∃ T : Tests E, T.Finite ∧ Stable T P := by
  obtain ⟨S,hS,rfl⟩ := h
  obtain ⟨T,hT,ht⟩ := collect_tests (A := hull) hS (fun t _ => hull_tests t)
  refine ⟨T,hT,?_⟩
  intro x hx y hy
  obtain ⟨s,hs,hx⟩ := Set.mem_iUnion₂.mp hx
  exact Set.mem_iUnion₂.mpr ⟨s,hs,ht s hs x hx y hy⟩

structure Arrangement (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  tests : Tests E
  fin : tests.Finite
  neg : ∀ g ∈ tests, -g ∈ tests
  reps : Set E
  inj : Set.InjOn (profile tests) reps

namespace Arrangement
variable (a : Arrangement E)
abbrev sig := profile a.tests

def faces := {s : Finset E | (s : Set E) ⊆ a.reps ∧
  ∀ p ∈ s, ∀ q ∈ s, a.sig p ⊆ a.sig q ∨ a.sig q ⊆ a.sig p}

lemma down {s t : Finset E} (hs : s ∈ a.faces) (ht : t ⊆ s) : t ∈ a.faces :=
  ⟨fun _ hx => hs.1 (ht hx),fun p hp q hq => hs.2 p (ht hp) q (ht hq)⟩

lemma finite : a.faces.Finite := by
  have h : a.reps.Finite := Set.Finite.of_injOn (f := a.sig) (t := 𝒫 a.tests)
    (fun _ _ _ hg => hg.1) a.inj a.fin.powerset
  exact h.toFinset.powerset.finite_toSet.subset fun _ hs =>
    Finset.mem_powerset.mpr fun _ hp => h.mem_toFinset.mpr (hs.1 hp)

lemma top {s : Finset E} (hs : s ∈ a.faces) (hn : s.Nonempty) :
    ∃ p ∈ s, ∀ q ∈ s, a.sig p ⊆ a.sig q := by
  obtain ⟨p,hp,hmin⟩ := Finset.exists_minimalFor a.sig s hn
  exact ⟨p,hp,fun q hq => (hs.2 p hp q hq).elim id (hmin hq)⟩

lemma in_cell {p x : E} {s : Finset E} (ht : ∀ q ∈ s, a.sig p ⊆ a.sig q)
    (hx : x ∈ hull s) : a.sig p ⊆ a.sig x := by
  intro g hg
  refine ⟨hg.1,?_⟩
  change x ∈ g ⁻¹' Set.Ici 0
  exact convexHull_min (fun q hq => (ht q hq hg).2)
    (Convex.affine_preimage g (convex_Ici _)) hx

lemma diff {p q : E} (hle : a.sig p ⊆ a.sig q) (hne : ¬ a.sig q ⊆ a.sig p) :
    ∃ g ∈ a.tests, g p < 0 ∧ ∀ x, a.sig q ⊆ a.sig x → g x = 0 := by
  obtain ⟨g,hg,hg'⟩ := Set.not_subset.mp hne
  have hp : g p < 0 := lt_of_not_ge fun h => hg' ⟨hg.1,h⟩
  have hneg : -g ∈ a.sig p := ⟨a.neg _ hg.1,neg_nonneg.mpr hp.le⟩
  exact ⟨g,hg.1,hp,fun x hx => le_antisymm
    (neg_nonneg.mp (show 0 ≤ -(g x) from (hx (hle hneg)).2)) (hx hg).2⟩

lemma tail {s : Finset E} (hs : s ∈ a.faces) {p : E} (hp : p ∈ s)
    (ht : ∀ q ∈ s, a.sig p ⊆ a.sig q) (hn : (s.erase p).Nonempty) :
    ∃ q ∈ s.erase p, a.sig p ⊆ a.sig q ∧ ¬ a.sig q ⊆ a.sig p ∧
      ∀ z ∈ s.erase p, a.sig q ⊆ a.sig z := by
  obtain ⟨q,hq,hz⟩ := a.top (a.down hs (Finset.erase_subset p _)) hn
  have hq' := Finset.mem_of_mem_erase hq
  exact ⟨q,hq,ht q hq', fun h => (Finset.mem_erase.mp hq).1
    (a.inj (hs.1 hq') (hs.1 hp) (Set.Subset.antisymm h (ht q hq'))),hz⟩

lemma indep {s : Finset E} (hs : s ∈ a.faces) : AffineIndepOn ℝ id (s : Set E) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|hn
    · simp
    obtain ⟨p,hp,ht⟩ := a.top hs hn
    have hi := ih _ (Finset.erase_ssubset hp) (a.down hs (Finset.erase_subset _ _))
    have he : (s : Set E) = insert p (↑(s.erase p) : Set E) := by
      rw [← Finset.coe_insert,Finset.insert_erase hp]
    rw [he]
    apply hi.id_insert
    intro hx
    rcases (s.erase p).eq_empty_or_nonempty with hem|hn'
    · simp [hem] at hx; exact hx
    obtain ⟨q,_,hpq,hqp,hq⟩ := a.tail hs hp ht hn'
    obtain ⟨g,_,hg,hz⟩ := a.diff hpq hqp
    obtain ⟨u,w,hu,hw,heq⟩ := eq_affineCombination_of_mem_affineSpan_image
      (show p ∈ affineSpan ℝ (id '' (↑(s.erase p) : Set E)) by simpa using hx)
    have hgp : g p = 0 := by
      rw [heq,u.map_affineCombination id w hw g,
        u.affineCombination_eq_linear_combination _ _ hw]
      exact Finset.sum_eq_zero fun i h => by simp [hz i (hq i (hu h))]
    exact hg.ne hgp

lemma apply_ray (g : E →ᵃ[ℝ] ℝ) (p x : E) (r : ℝ) :
    g (ray p x r) = (1-r) * g p + r * g x := by
  rw [ray,← AffineMap.lineMap_apply_module,AffineMap.lineMap_apply,g.map_vadd,
    map_smul,g.linear_apply_vsub]
  simp only [vadd_eq_add,vsub_eq_sub,smul_eq_mul]
  ring

lemma ray_sig {p y : E} (hy : a.sig p ⊆ a.sig y) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    a.sig (ray p y r) ⊆ a.sig p := by
  intro g hg
  refine ⟨hg.1,?_⟩
  by_contra! h
  have hm : -g ∈ a.sig p := ⟨a.neg _ hg.1,neg_nonneg.mpr h.le⟩
  have hn : g y ≤ 0 := neg_nonneg.mp (show 0 ≤ -(g y) from (hy hm).2)
  have hv := hg.2
  rw [apply_ray] at hv
  exact (add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (sub_pos.mpr hr') h)
    (mul_nonpos_of_nonneg_of_nonpos hr hn)).not_ge hv

lemma split_top {s : Finset E} {p x : E} (hp : p ∈ s)
    (ht : ∀ q ∈ s, a.sig p ⊆ a.sig q) (hx : x ∈ hull s) :
    x ∈ hull (s.erase p) ∨ a.sig x = a.sig p := by
  by_cases he : x = p
  · exact Or.inr (congrArg _ he)
  have hx' := hx
  rw [← Finset.insert_erase hp] at hx'
  obtain ⟨y,hy,r,hr,hr',rfl⟩ := cone_ray hx' he
  rcases hr'.eq_or_lt with h|h
  · left; simpa [h,ray] using hy
  have hpy := a.in_cell (fun q hq => ht q (Finset.mem_of_mem_erase hq)) hy
  exact Or.inr (Set.Subset.antisymm (a.ray_sig hpy hr.le h) (a.in_cell ht hx))

lemma tail_sig {s : Finset E} (hs : s ∈ a.faces) {p y : E} (hp : p ∈ s)
    (ht : ∀ q ∈ s, a.sig p ⊆ a.sig q) (hy : y ∈ hull (s.erase p)) :
    a.sig p ⊆ a.sig y ∧ ¬ a.sig y ⊆ a.sig p := by
  have hn : (s.erase p).Nonempty := by
    by_contra! h
    simp [h,hull] at hy
  obtain ⟨q,_,hpq,hqp,hq⟩ := a.tail hs hp ht hn
  have hqy := a.in_cell hq hy
  exact ⟨hpq.trans hqy,fun h => hqp (hqy.trans h)⟩

lemma compare_ray {p y z : E} (hy : a.sig p ⊆ a.sig y) (hz : ¬ a.sig z ⊆ a.sig p)
    {r q : ℝ} (hr : 0 < r) (hq : 0 < q) (h : ray p y r = ray p z q) : q ≤ r := by
  by_contra! hlt
  have he : ray p y (r/q) = z := by
    apply ray_inj hq (p := p)
    rw [ray_comp, div_mul_cancel₀ _ hq.ne', h]
  apply hz
  rw [← he]
  exact a.ray_sig hy (div_nonneg hr.le hq.le) ((div_lt_one hq).mpr hlt)

lemma meet {s t : Finset E} (hs : s ∈ a.faces) (ht : t ∈ a.faces) {x : E}
    (hx : x ∈ hull s) (hy : x ∈ hull t) : x ∈ hull (s ∩ t) := by
  induction s using Finset.strongInductionOn generalizing t x with
  | _ s ih =>
    induction t using Finset.strongInductionOn with
    | _ t jh =>
      have sn : s.Nonempty := by by_contra! h; simp [h,hull] at hx
      have tn : t.Nonempty := by by_contra! h; simp [h,hull] at hy
      obtain ⟨p,hp,hp'⟩ := a.top hs sn
      obtain ⟨q,hq,hq'⟩ := a.top ht tn
      rcases a.split_top hp hp' hx with h|hx'
      · exact hull_mono (Finset.inter_subset_inter (Finset.erase_subset _ _) (Finset.Subset.refl _))
          (ih _ (Finset.erase_ssubset hp) (a.down hs (Finset.erase_subset _ _)) ht h hy)
      rcases a.split_top hq hq' hy with h|hy'
      · exact hull_mono (Finset.inter_subset_inter (Finset.Subset.refl _) (Finset.erase_subset _ _))
          (jh _ (Finset.erase_ssubset hq) (a.down ht (Finset.erase_subset _ _)) h)
      have eq := a.inj (hs.1 hp) (ht.1 hq) (hx'.symm.trans hy')
      subst q
      have ha : p ∈ hull (s ∩ t) := subset_convexHull ℝ _ (Finset.mem_inter.mpr ⟨hp,hq⟩)
      by_cases he : x = p
      · rwa [he]
      rw [← Finset.insert_erase hp] at hx
      rw [← Finset.insert_erase hq] at hy
      obtain ⟨y,hcy,r,hr,hr',hxr⟩ := cone_ray hx he
      obtain ⟨z,hdz,b,hb,_,hxb⟩ := cone_ray hy he
      have by' := a.tail_sig hs hp hp' hcy
      have bz := a.tail_sig ht hq hq' hdz
      have he' := hxr.symm.trans hxb
      have eq := le_antisymm (a.compare_ray bz.1 by'.2 hb hr he'.symm)
        (a.compare_ray by'.1 bz.2 hr hb he')
      subst b
      have eq := ray_inj hr he'
      subst z
      have hi := ih _ (Finset.erase_ssubset hp) (a.down hs (Finset.erase_subset _ _))
        (a.down ht (Finset.erase_subset _ _)) hcy hdz
      have hm : y ∈ hull (s ∩ t) := hull_mono
        (Finset.inter_subset_inter (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hi
      rw [hxr]
      exact convex_convexHull ℝ _ ha hm (sub_nonneg.mpr hr') hr.le (sub_add_cancel _ _)

def mesh : Mesh E where
  faces := a.faces
  empty := by simp [faces]
  down := a.down
  finiteStar _ := a.finite.subset fun _ h => h.1
  fin := a.finite
  indep := fun _ hs => a.indep hs
  meet := fun _ hs _ ht => Set.Subset.antisymm (fun _ h => a.meet hs ht h.1 h.2)
    (Set.subset_inter (hull_mono Finset.inter_subset_left) (hull_mono Finset.inter_subset_right))

lemma exit_ray {P : Set E} (hc : IsCompact P) (hP : Stable a.tests P)
    {p x : E} (hp : p ∈ P) (hne : x ≠ p) :
    ∃ g ∈ a.sig p, g x < g p := by
  by_contra! h
  obtain ⟨b,hb⟩ := hc.bddAbove_image (f := fun z => ‖z - p‖)
    (continuous_id.sub continuous_const |>.norm.continuousOn)
  have hn : 0 < ‖x-p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hb0 : 0 ≤ b := le_trans (norm_nonneg (p-p)) (hb (Set.mem_image_of_mem _ hp))
  let r := (b+1) / ‖x-p‖
  have hr : 0 ≤ r := div_nonneg (by linarith) hn.le
  have hy : ray p x r ∈ P := by
    apply hP p hp
    intro g hg
    refine ⟨hg.1,?_⟩
    rw [apply_ray]
    have hv := mul_nonneg hr (sub_nonneg.mpr (h g hg))
    linarith [hg.2]
  have hbound : ‖ray p x r - p‖ ≤ b := hb (Set.mem_image_of_mem _ hy)
  rw [show ray p x r - p = r • (x-p) by unfold ray; module,
    norm_smul,Real.norm_eq_abs,abs_of_nonneg hr,
    show r * ‖x-p‖ = b+1 from div_mul_cancel₀ _ hn.ne'] at hbound
  linarith

/-- The first test to become zero determines where the ray hits the
boundary. Compactness guarantees that some test decreases. -/
lemma boundary {P : Set E} (hc : IsCompact P) (hP : Stable a.tests P)
    {p x : E} (hp : p ∈ P) (hne : x ≠ p) (hs : a.sig p = a.sig x) :
    ∃ y ∈ P, a.sig p ⊂ a.sig y ∧ x ∈ segment ℝ p y := by
  let I := {g ∈ a.sig p | g x < g p}
  have hf : I.Finite := a.fin.subset fun _ h => h.1.1
  have hn : I.Nonempty := by
    obtain ⟨g,hg,h⟩ := a.exit_ray hc hP hp hne
    exact ⟨g,hg,h⟩
  let ratio := fun g : E →ᵃ[ℝ] ℝ => g p / (g p - g x)
  obtain ⟨g,hg,hmin⟩ := hf.toFinset.exists_min_image ratio
    (by obtain ⟨g,hg⟩ := hn; exact ⟨g,hf.mem_toFinset.mpr hg⟩)
  obtain ⟨hg,hlt⟩ := hf.mem_toFinset.mp hg
  let r := ratio g
  have hx : 0 ≤ g x := (show g ∈ a.sig x from hs ▸ hg).2
  have hd := sub_pos.mpr hlt
  have hr : 1 ≤ r := (le_div_iff₀ hd).mpr (by linarith)
  have hr0 : 0 < r := by linarith
  have he : r * (g p - g x) = g p := div_mul_cancel₀ _ hd.ne'
  have hin : a.sig p ⊆ a.sig (ray p x r) := by
    intro l hl
    refine ⟨hl.1,?_⟩
    rw [apply_ray]
    by_cases hl' : l x < l p
    · have h : r ≤ l p / (l p - l x) := hmin l (hf.mem_toFinset.mpr ⟨hl,hl'⟩)
      linarith [(le_div_iff₀ (sub_pos.mpr hl')).mp h]
    · linarith [mul_nonneg hr0.le (sub_nonneg.mpr (not_lt.mp hl')),hl.2]
  refine ⟨_,hP p hp _ hin,⟨hin,?_⟩,1-r⁻¹,r⁻¹,
    sub_nonneg.mpr (inv_le_one_of_one_le₀ hr),inv_nonneg.mpr hr0.le,sub_add_cancel _ _,?_⟩
  · intro h
    have hz : g (ray p x r) = 0 := by rw [apply_ray]; linarith
    have hv : -g ∈ a.sig (ray p x r) := ⟨a.neg _ hg.1,by simp [hz]⟩
    have hp' : 0 ≤ -(g p) := (h hv).2
    linarith
  · change ray p (ray p x r) r⁻¹ = x
    rw [ray_comp,mul_inv_cancel₀ hr0.ne']
    simp [ray]

def Covered (x : E) :=
  ∃ s ∈ a.faces, x ∈ hull s ∧ ∀ z ∈ s, a.sig x ⊆ a.sig z

/-- A maximal uncovered profile leads to a covered boundary point.
Coning its simplex to the representative of this profile covers the original point. -/
lemma cover {P : Set E} (hc : IsCompact P) (hP : Stable a.tests P)
    (hr : ∀ x ∈ P, ∃ p ∈ a.reps, a.sig p = a.sig x) :
    ∀ x ∈ P, a.Covered x := by
  by_contra! h
  let bad := {x ∈ P | ¬ a.Covered x}
  have hf : (a.sig '' bad).Finite := a.fin.powerset.subset (by
    rintro _ ⟨x,_,rfl⟩
    exact fun _ hg => hg.1)
  obtain ⟨x,⟨hx,hbad⟩,hmax⟩ := Set.Finite.exists_maximalFor' a.sig bad hf h
  obtain ⟨p,hp,hs⟩ := hr x hx
  apply hbad
  by_cases he : x = p
  · subst x
    exact ⟨{p},by simp [faces,hp],by simp [hull],by simp⟩
  obtain ⟨y,hy,⟨hpy,hyp⟩,hseg⟩ := a.boundary hc hP (hP x hx p hs.symm.subset) he hs
  have hcy : a.Covered y := by
    by_contra hn
    exact hyp ((hmax (show y ∈ bad from ⟨hy,hn⟩) (hs.symm.subset.trans hpy)).trans hs.symm.subset)
  obtain ⟨s,hs',hys,hz⟩ := hcy
  have sub : ∀ z ∈ s, a.sig p ⊆ a.sig z := fun z h => hpy.trans (hz z h)
  refine ⟨insert p s, ⟨?_,?_⟩,?_,?_⟩
  · rw [Finset.coe_insert]; exact Set.insert_subset hp hs'.1
  · intro z h w k
    rcases Finset.mem_insert.mp h with rfl|h' <;>
      rcases Finset.mem_insert.mp k with rfl|k'
    · exact Or.inl Set.Subset.rfl
    · exact Or.inl (sub _ k')
    · exact Or.inr (sub _ h')
    · exact hs'.2 z h' w k'
  · exact (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _
      (Finset.mem_insert_self _ _)) (hull_mono (Finset.subset_insert _ _) hys) hseg
  · rw [← hs]
    intro z hz'
    rcases Finset.mem_insert.mp hz' with rfl|hz'
    · exact Set.Subset.rfl
    · exact sub z hz'

lemma full {A : Set E} (h : Stable a.tests A) (hc : ∀ x ∈ A, a.Covered x) : Full a.mesh A := by
  constructor
  · apply Set.Subset.antisymm (Set.iUnion₂_subset fun _ ht => ht.2)
    intro x hx
    obtain ⟨s,hs,hx',hs'⟩ := hc x hx
    exact Set.mem_iUnion₂.mpr ⟨s,⟨hs,fun y hy => h x hx y (a.in_cell hs' hy)⟩,hx'⟩
  · intro s hs hsub x hx
    have hn : s.Nonempty := by by_contra! he; simp [he,hull] at hx
    obtain ⟨p,hp,ht⟩ := a.top hs hn
    exact h p (hsub hp) x (a.in_cell ht hx)

lemma space_eq {P : Set E} (h : Stable a.tests P) (hc : ∀ x ∈ P, a.Covered x)
    (hr : a.reps ⊆ P) : space a.mesh = P := by
  refine Set.Subset.antisymm ?_ (a.full h hc).1.subset
  exact Set.iUnion₂_subset fun s hs => (a.full h hc).2 s hs
    ((show s ∈ a.faces from hs).1.trans hr)

end Arrangement

lemma Poly.compact {P : Set E} (hp : Poly P) : IsCompact P := by
  obtain ⟨S,hS,rfl⟩ := hp
  exact hS.isCompact_biUnion fun s _ => s.finite_toSet.isCompact_convexHull ℝ

theorem common : Specs.IndexGeometry.TOP08.Refine.common := by
  intro E _ _ _ P D h
  have hD := h.insert h.1 Set.Subset.rfl
  obtain ⟨T,hT,ht⟩ := collect_tests (A := id) hD.2.1 (fun i hi => (hD.2.2 i hi).1.tests)
  let U : Tests E := T ∪ (fun g => -g) '' T
  have hn : ∀ g ∈ U, -g ∈ U := by
    rintro g (hg|⟨f,hf,rfl⟩)
    · exact Or.inr ⟨g,hg,rfl⟩
    · rw [neg_neg]; exact Or.inl hf
  have hex : ∀ S ∈ profile U '' P, ∃ p ∈ P, profile U p = S := fun _ h => h
  choose! rep hr he using hex
  let R := rep '' (profile U '' P)
  have hi : Set.InjOn (profile U) R := by
    rintro _ ⟨s,hs,rfl⟩ _ ⟨t,ht',rfl⟩ eq
    rw [he s hs,he t ht'] at eq
    rw [eq]
  let a : Arrangement E := ⟨U,hT.union (hT.image _),hn,R,hi⟩
  have stable : ∀ A ∈ insert P D, Stable a.tests A :=
    fun A hA => (ht A hA).mono Set.subset_union_left
  have hp := stable P (Set.mem_insert _ _)
  have hcov : ∀ x ∈ P, a.Covered x := by
    apply a.cover h.1.compact hp
    intro x hx
    have hm := Set.mem_image_of_mem (profile U) hx
    exact ⟨rep _,Set.mem_image_of_mem rep hm,he _ hm⟩
  refine ⟨a.mesh,a.space_eq hp hcov ?_,fun A hA =>
    a.full (stable A (Or.inr hA)) fun x hx => hcov x ((h.2.2 A hA).2 hx)⟩
  rintro _ ⟨s,hs,rfl⟩
  exact hr s hs

theorem simultaneous : Specs.IndexGeometry.TOP08.Refine.simultaneous :=
  simultaneous_of_common common


/-- On compact coordinate images the locally finite simplices of the atlas
definition give a finite affine cover. Empty simplices may be dropped. -/
lemma Piecewise.of_PLOn {X : Type} {D : Set X} {a : X → E} {f : E → F}
    (hc : IsCompact (a '' D)) (h : Structures.PLOn D a (f ∘ a)) :
    Piecewise (a '' D) f := by
  obtain ⟨T,_,he,hl,_,ha⟩ := h
  let _ : CompactSpace ↥(a '' D) := isCompact_iff_compactSpace.mp hc
  let U := {s : ↥T | {x : ↥(a '' D) | x.val ∈ hull s.val}.Nonempty}
  have hu : U.Finite := hl.finite_nonempty_of_compact
  refine ⟨Subtype.val '' U,hu.image _,?_,?_⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨_,⟨s,_,rfl⟩,hx⟩ := Set.mem_iUnion₂.mp hx
      rw [← he]
      exact Set.mem_iUnion₂.mpr ⟨s.val,s.property,hx⟩
    · intro hx
      obtain ⟨s,hs,hx'⟩ := Set.mem_iUnion₂.mp (he.symm ▸ hx :
        x ∈ ⋃ s ∈ T, hull s)
      exact Set.mem_iUnion₂.mpr ⟨s,⟨⟨s,hs⟩,⟨⟨x,hx⟩,hx'⟩,rfl⟩,hx'⟩
  · rintro _ ⟨s,_,rfl⟩
    obtain ⟨L,hL⟩ := ha s.val s.property
    refine ⟨L,?_⟩
    intro x hx
    have hx' : x ∈ a '' D := by
      rw [← he]
      exact Set.mem_iUnion₂.mpr ⟨s.val,s.property,hx⟩
    obtain ⟨z,hz,rfl⟩ := hx'
    exact (hL z hz hx).symm

/-- The common triangulation also converts arbitrary finite affine covers
to the face-to-face cover required by the atlas definition. -/
lemma Piecewise.plOn [FiniteDimensional ℝ E] {X : Type} {D : Set X} {a : X → E}
    {f : E → F} (hp : Piecewise (a '' D) f) : Structures.PLOn D a (f ∘ a) := by
  obtain ⟨T,hT,he,hf⟩ := hp
  obtain ⟨K,hK,hr⟩ := common E _ _ (family_hulls hT)
  refine ⟨K.faces,K.indep,hK.trans he,?_,?_,?_⟩
  · let _ := K.fin.fintype
    exact locallyFinite_of_finite _
  · intro s hs t ht
    simpa only [hull,Finset.coe_inter] using K.meet s hs t ht
  · intro s hs
    by_cases hn : T.Nonempty
    · have hr' : ∀ t ∈ T, Respects K (hull t) := fun t ht => (hr _ ⟨t,ht,rfl⟩).1
      obtain ⟨t,ht,hst⟩ := cover_face hs hr' hK.symm hn
      obtain ⟨L,hL⟩ := hf t ht
      exact ⟨L,fun _ _ hx => (hL (hst hx)).symm⟩
    · have hem : space K = ∅ := by rw [hK,Set.not_nonempty_iff_eq_empty.mp hn]; simp
      exact ⟨0,fun _ _ hx => False.elim (by have := in_space hs hx; rwa [hem] at this)⟩

end IndexGeometry.TOP08.Refinement
