import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Affine.Convex
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.LocalInterpolation
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.Refine
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith

noncomputable section
open Classical Filter Topology
open scoped ContDiff
namespace IndexGeometry.TOP08.Interpolation
open Refinement
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {K L : Mesh E} {f p : E → F} {χ : E → ℝ} {height : F →L[ℝ] ℝ}
  {U C B S : Set E} {V : Set F} {ε t : ℝ}


lemma vertex_height {s : Finset E} (hs : s ∈ L.faces) (hb : Full L B)
    (hp : AffinePieces L p)
    (hv : ∀ v ∈ s, 0 ≤ height (p v) ∧ (height (p v) = 0 ↔ v ∈ B))
    {x : E} (hx : x ∈ hull s) :
    0 ≤ height (p x) ∧ (height (p x) = 0 ↔ x ∈ B) := by
  obtain ⟨a,ha⟩ := hp s hs
  have formula : ∀ u : Finset E, u ⊆ s → ∀ w : E → ℝ, ∑ i ∈ u, w i = 1 →
      ∑ i ∈ u, w i • i = x → height (p x) = ∑ i ∈ u, w i * height (p i) := by
    intro u hu w hw he
    have eq : u.affineCombination ℝ id w = x := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hw]; exact he
    rw [ha hx, ← eq, u.map_affineCombination id w hw a,
      u.affineCombination_eq_linear_combination _ _ hw, map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    simp [ha (subset_convexHull ℝ (s : Set E) (hu hi))]
  obtain ⟨w,hw,hw1,he⟩ := Finset.mem_convexHull'.mp hx
  have hn : ∀ i ∈ s, 0 ≤ w i * height (p i) := fun i hi =>
    mul_nonneg (hw i hi) (hv i hi).1
  have hsum := formula s (Finset.Subset.refl _) w hw1 he
  refine ⟨hsum.symm ▸ Finset.sum_nonneg hn, ?_, ?_⟩
  · intro hz
    have hz' := (Finset.sum_eq_zero_iff_of_nonneg hn).mp (hsum.symm.trans hz)
    have sub : ∀ i ∈ s, w i ≠ 0 → i ∈ B := fun i hi h =>
      (hv i hi).2.mp ((mul_eq_zero.mp (hz' i hi)).resolve_left h)
    apply hb.2 (s.filter (· ∈ B)) (L.down hs (Finset.filter_subset _ _))
      (fun _ h => (Finset.mem_filter.mp h).2)
    apply Finset.mem_convexHull'.mpr
    refine ⟨w,fun i hi => hw i (Finset.mem_filter.mp hi).1,?_,?_⟩
    · exact (Finset.sum_filter_of_ne sub).trans hw1
    · rw [Finset.sum_filter_of_ne]; exact he
      exact fun i hi h => sub i hi (fun e => h (by rw [e,zero_smul]))
  · intro h
    obtain ⟨u,⟨hu,hub⟩,hxu⟩ := Set.mem_iUnion₂.mp
      (hb.1.symm ▸ h : x ∈ ⋃ u ∈ part L B, hull u)
    have hi : x ∈ hull (s ∩ u) := by rw [← L.meet s hs u hu]; exact ⟨hx,hxu⟩
    obtain ⟨c,_,hc,hec⟩ := Finset.mem_convexHull'.mp hi
    rw [formula _ Finset.inter_subset_left c hc hec]
    apply Finset.sum_eq_zero
    intro i hi
    obtain ⟨his,hiu⟩ := Finset.mem_inter.mp hi
    rw [(hv i his).2.mpr (hub (subset_convexHull ℝ _ hiu)), mul_zero]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma move_height {x : E} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hχ : χ x ∈ Set.Icc (0 : ℝ) 1)
    (hf : 0 ≤ height (f x) ∧ (height (f x) = 0 ↔ x ∈ B))
    (hp : 0 ≤ height (p x) ∧ (height (p x) = 0 ↔ x ∈ B)) :
    0 ≤ height (f x + move f p χ t x) ∧
      (height (f x + move f p χ t x) = 0 ↔ x ∈ B) := by
  have h0 := mul_nonneg ht.1 hχ.1
  have h1 := (mul_le_of_le_one_left hχ.1 ht.2).trans hχ.2
  have e : height (f x + move f p χ t x) =
      (1 - t * χ x) * height (f x) + (t * χ x) * height (p x) := by
    simp only [move,map_add,map_smul,map_sub,smul_eq_mul]; ring
  rw [e]
  by_cases h : x ∈ B
  · simp [hf.2.mpr h,hp.2.mpr h,h]
  have a := lt_of_le_of_ne hf.1 (Ne.symm (mt hf.2.mp h))
  have b := lt_of_le_of_ne hp.1 (Ne.symm (mt hp.2.mp h))
  have pos : 0 < (1 - t * χ x) * height (f x) + (t * χ x) * height (p x) := by
    rcases h0.eq_or_lt with h'|h'
    · rw [← h']; simpa using a
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr h1) hf.1) (mul_pos h' b)
  exact ⟨pos.le,iff_of_false pos.ne' h⟩


lemma small_move {A : Set E} {M δ : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hM : 0 ≤ M) (hδ : 0 < δ) (he : (1 + M) * δ ≤ ε)
    (hc : Set.MapsTo χ A (Set.Icc 0 1)) (hd : Small A χ M)
    (hp : Small A (p - f) δ) : Small A (move f p χ t) ε := by
  intro x hx
  obtain ⟨hv,g,hg,eg,dg⟩ := hp x hx
  obtain ⟨_,a,ha,ea,da⟩ := hd x hx
  have ht' : ‖t‖ ≤ 1 := by rw [Real.norm_of_nonneg ht.1]; exact ht.2
  have htx : ‖t * χ x‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (mul_nonneg ht.1 (hc hx).1)]
    exact (mul_le_of_le_one_left (hc hx).1 ht.2).trans (hc hx).2
  have ev : g x = (p - f) x := eg.eq_of_nhdsWithin hx
  have ec : a x = χ x := ea.eq_of_nhdsWithin hx
  constructor
  · rw [move,norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) htx).trans_lt
      (hv.trans_le (by nlinarith))
  refine ⟨(t • a) • g,(ha.and hg).mono (fun _ h => (contDiffAt_const.smul h.1).smul h.2),?_,?_⟩
  · filter_upwards [ea,eg] with y hy hy'
    change (t * a y) • g y = _
    rw [hy,hy']; rfl
  have d := ((ha.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.const_smul t).smul
    (hg.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  rw [d.fderiv]
  apply lt_of_le_of_lt (norm_add_le _ _)
  rw [norm_smul, Pi.smul_apply,smul_eq_mul, ec,
      ContinuousLinearMap.norm_smulRight_apply, norm_smul, ev]
  have h1 := (mul_le_of_le_one_left (norm_nonneg _) htx).trans_lt dg
  have h2 := (mul_le_of_le_one_left (norm_nonneg _) ht').trans da.le
  have h3 := mul_le_mul h2 hv.le (norm_nonneg _) hM
  exact (add_lt_add_of_lt_of_le h1 h3).trans_le (by rwa [add_mul,one_mul] at he)

lemma continuous_move (h : LocalData K f U C B V height)
    (hp : ContinuousOn p (space K)) (hc : ContinuousOn χ (space K))
    (hs : IsCompact S) (hu : S ⊆ space K ∩ U) (hz : Set.EqOn χ (fun _ => 0) (space K \ S)) :
    ContinuousOn (fun z : ℝ × E => move f p χ z.1 z.2) (Set.Icc 0 1 ×ˢ space K) := by
  have hcont : ContinuousOn (move f p χ 1) (space K) := by
    intro x hx
    by_cases hxu : x ∈ U
    · have hf := (h.cont x ⟨hx,hxu⟩).mono_of_mem_nhdsWithin
        (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (h.source.mem_nhds hxu)) :
          space K ∩ U ∈ 𝓝[space K] x)
      exact (continuousWithinAt_const.mul (hc x hx)).smul ((hp x hx).sub hf)
    · have ho : Sᶜ ∈ 𝓝 x := hs.isClosed.isOpen_compl.mem_nhds (fun e => hxu (hu e).2)
      apply (continuousWithinAt_const (b := (0 : F))).congr_of_eventuallyEq
      · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds ho] with y hy hy'
        simp [move,hz (show y ∈ space K \ S from ⟨hy,hy'⟩)]
      · simp [move,hz (show x ∈ space K \ S from ⟨hx,fun e => hxu (hu e).2⟩)]
  have hh : ContinuousOn (fun z : ℝ × E => z.1 • move f p χ 1 z.2)
      (Set.Icc 0 1 ×ˢ space K) :=
    continuous_fst.continuousOn.smul (hcont.comp continuous_snd.continuousOn (fun _ h => h.2))
  simpa only [move,one_mul,mul_smul] using hh


structure Cutoff (K : Mesh E) (χ : E → ℝ) (U C S : Set E) : Prop where
  cont : ContinuousOn χ (space K)
  bounds : Set.MapsTo χ (space K) (Set.Icc 0 1)
  plateau : ∃ W : Set E, IsOpen W ∧ C ⊆ W ∧ Set.EqOn χ (fun _ => 1) (space K ∩ W)
  compact : IsCompact S
  inside : S ⊆ space K ∩ U
  zero : Set.EqOn χ (fun _ => 0) (space K \ S)

structure Approximation (K L : Mesh E) (f p : E → F) (χ : E → ℝ)
    (U S : Set E) (M δ : ℝ) : Prop where
  subdiv : Subdivision K L
  cutoff : AffinePieces L χ
  deriv : ∀ s ∈ L.faces, Small (hull s) χ M
  affine : AffinePieces L p
  continuous : ContinuousOn p (space K)
  samples : ∀ s ∈ L.faces, ∀ v ∈ s, p v = f v
  near : ∀ s ∈ L.faces, (hull s ∩ S).Nonempty → hull s ⊆ U ∧ Small (hull s) (p - f) δ

theorem changes_of_approximation (h : LocalData K f U C B V height)
    (c : Cutoff K χ U C S) {M : ℝ} (hM : 0 ≤ M) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (L : Mesh E) (p : E → F), Approximation K L f p χ U S M δ →
      Changes K L f p χ U C B V height ε := by
  obtain ⟨ρ,hρ,hV⟩ := (c.compact.image_of_continuousOn (h.cont.mono c.inside)
    ).exists_thickening_subset_open h.target (h.into.mono_left c.inside).image_subset
  let δ := min ε ρ / (1 + M)
  have h1 : 0 < 1 + M := by linarith
  have hδ : 0 < δ := div_pos (lt_min he hρ) h1
  have hle : (1 + M) * δ ≤ min ε ρ := by
    unfold δ
    rw [mul_div_cancel₀ _ h1.ne']
  refine ⟨δ,hδ,?_⟩
  intro L p a
  have hb := h.full.refine a.subdiv
  have inc : ∀ s ∈ L.faces, hull s ⊆ space K := fun s hs =>
    a.subdiv.1 ▸ in_space hs
  refine ⟨a.subdiv,hb,a.cutoff,c.cont,c.bounds,c.plateau,
    ⟨S,c.compact,c.inside,c.zero⟩,a.affine,a.samples,
    continuous_move h a.continuous c.cont c.compact c.inside c.zero,?_⟩
  intro t ht
  have sm : ∀ s ∈ L.faces, Small (hull s) (move f p χ t) (min ε ρ) := by
    intro s hs
    by_cases hn : (hull s ∩ S).Nonempty
    · exact small_move ht hM hδ hle (c.bounds.mono_left (inc s hs))
        (a.deriv s hs) (a.near s hs hn).2
    have zero : ∀ x ∈ hull s, move f p χ t x = 0 := by
      intro x hx
      simp [move,c.zero (show x ∈ space K \ S from ⟨inc s hs hx,fun e => hn ⟨x,hx,e⟩⟩)]
    intro x hx
    refine ⟨by rw [zero x hx,norm_zero]; exact lt_min he hρ,
      fun _ => 0,Eventually.of_forall (fun _ => contDiffAt_const),?_,by simpa using lt_min he hρ⟩
    filter_upwards [self_mem_nhdsWithin] with y hy using (zero y hy).symm
  constructor
  · intro s hs x hx
    obtain ⟨hv,g,hg,eq,dg⟩ := sm s hs x hx
    exact ⟨lt_of_lt_of_le hv (min_le_left _ _),g,hg,eq,lt_of_lt_of_le dg (min_le_left _ _)⟩
  intro x hx
  by_cases hxS : x ∈ S
  · obtain ⟨s,hs,hxs⟩ := Set.mem_iUnion₂.mp (show x ∈ space L by rw [a.subdiv.1]; exact hx.1)
    have hu := (a.near s hs ⟨x,hxs,hxS⟩).1
    have hv : ∀ v ∈ s, 0 ≤ height (p v) ∧ (height (p v) = 0 ↔ v ∈ B) := by
      intro v hv
      have hy : v ∈ hull s := subset_convexHull ℝ _ hv
      have hy' := And.intro (inc s hs hy) (hu hy)
      rw [a.samples s hs v hv]
      exact ⟨h.positive v hy',h.boundary v hy'⟩
    refine ⟨hV (Metric.mem_thickening_iff.mpr ⟨f x,⟨x,hxS,rfl⟩,?_⟩),
      move_height ht (c.bounds hx.1) ⟨h.positive x hx,h.boundary x hx⟩
        (vertex_height hs hb a.affine hv hxs)⟩
    rw [dist_eq_norm,add_sub_cancel_left]
    exact lt_of_lt_of_le (sm s hs x hxs).1 (min_le_right _ _)
  · simpa [move,c.zero (show x ∈ space K \ S from ⟨hx.1,hxS⟩)] using
      And.intro (h.into hx) (And.intro (h.positive x hx) (h.boundary x hx))



variable [FiniteDimensional ℝ E]

lemma extend_vertices (s : Finset E) (hi : AffineIndependent ℝ (fun x : ↥s => x.val))
    (f : E → F) : ∃ a : E →ᵃ[ℝ] F, ∀ v ∈ s, a v = f v := by
  obtain ⟨t,hst,ht,htop⟩ := exists_subset_affineIndependent_affineSpan_eq_top hi
  let b : AffineBasis (↥t) ℝ E := ⟨Subtype.val,ht,by rw [Subtype.range_coe,htop]⟩
  let := b.finite
  let := Fintype.ofFinite (↥t)
  let A := fun i => (LinearMap.toSpanSingleton ℝ F (f (b i))).toAffineMap.comp (b.coord i)
  refine ⟨∑ i, A i,?_⟩
  intro v hv
  let j : ↥t := ⟨v,hst hv⟩
  let ev : (E →ᵃ[ℝ] F) →+ F := ⟨⟨fun a => a (b j),rfl⟩,fun _ _ => rfl⟩
  change ev (∑ i, A i) = f (b j)
  rw [map_sum,Finset.sum_eq_single j]
  · change b.coord j (b j) • f (b j) = _
    rw [b.coord_apply,ite_eq_left rfl,one_smul]
  · intro i _ hn
    change b.coord i (b j) • f (b i) = _
    rw [b.coord_apply,ite_eq_right hn,zero_smul]
  · simp

lemma AffinePieces.continuous (ha : AffinePieces L p) : ContinuousOn p (space L) := by
  suffices ∀ T : Set (Finset E), T.Finite → T ⊆ L.faces →
      IsClosed (⋃ s ∈ T, hull s) ∧ ContinuousOn p (⋃ s ∈ T, hull s) from
    (this _ L.fin Set.Subset.rfl).2
  intro T ht
  induction T,ht using Set.Finite.induction_on with
  | empty => simp
  | @insert s T _ _ ih =>
    intro hsub
    obtain ⟨hc,hp⟩ := ih (Set.Subset.trans (Set.subset_insert _ _) hsub)
    obtain ⟨a,h⟩ := ha s (hsub (Set.mem_insert _ _))
    have hs : IsClosed (hull s) := (s.finite_toSet.isCompact_convexHull ℝ).isClosed
    rw [Set.biUnion_insert]
    exact ⟨hs.union hc, (a.continuous_of_finiteDimensional.continuousOn.congr h
      ).union_of_isClosed hp hs hc⟩

theorem interpolate (L : Mesh E) (f : E → F) :
    ∃ p : E → F, AffinePieces L p ∧ ∀ s ∈ L.faces, ∀ v ∈ s, p v = f v := by
  choose! a ha using fun s hs => extend_vertices s (L.indep s hs) f
  have cover : ∀ x ∈ space L, ∃ s ∈ L.faces, x ∈ hull s := by
    intro x hx
    obtain ⟨s,hs,hxs⟩ := Set.mem_iUnion₂.mp hx
    exact ⟨s,hs,hxs⟩
  choose! u hu hx using cover
  let p := fun x => a (u x) x
  have hp : ∀ s ∈ L.faces, Set.EqOn p (a s) (hull s) := by
    intro s hs x hxs
    have h := in_space hs hxs
    have hm : x ∈ hull (u x ∩ s) := by rw [← L.meet _ (hu x h) s hs]; exact ⟨hx x h,hxs⟩
    apply AffineMap.eqOn_affineSpan (f := a (u x)) (g := a s)
      (s := (↑(u x ∩ s) : Set E)) _ (convexHull_subset_affineSpan _ hm)
    intro v hv
    obtain ⟨h1,h2⟩ := Finset.mem_inter.mp hv
    exact (ha _ (hu x h) v h1).trans (ha s hs v h2).symm
  exact ⟨p,fun s hs => ⟨a s,hp s hs⟩,fun s hs v hv =>
    (hp s hs (subset_convexHull ℝ _ hv)).trans (ha s hs v hv)⟩


def Fine (K : Mesh E) (r : ℝ) : Prop :=
  ∀ s ∈ K.faces, ∀ x ∈ hull s, ∀ y ∈ hull s, dist x y < r

theorem fine_subdivision (K : Mesh E) {r : ℝ} (hr : 0 < r) :
    ∃ L, Subdivision K L ∧ Fine L r := by
  have pos := half_pos hr
  have localHull : ∀ x : E, ∃ s : Finset E, x ∈ interior (hull s) ∧
      hull s ⊆ Metric.ball x (r/2) := by
    intro x
    obtain ⟨b,hx,hb⟩ := exists_mem_interior_convexHull_affineBasis (Metric.ball_mem_nhds x pos)
    refine ⟨(Set.finite_range b).toFinset,?_⟩
    rw [hull,Set.Finite.coe_toFinset]
    exact ⟨hx,hb⟩
  choose s hs hsub using localHull
  obtain ⟨D,hD⟩ := (poly_space K).compact.elim_finite_subcover
    (fun x => interior (hull (s x))) (fun _ => isOpen_interior)
    (fun x _ => Set.mem_iUnion.mpr ⟨x,hs x⟩)
  let T := insert (0 : E) (D : Set E)
  let g := fun x => space K ∩ hull (s x)
  have hp : Piecewise (space K) id :=
    ⟨K.faces,K.fin,rfl,fun _ _ => ⟨AffineMap.id ℝ E,fun _ _ => rfl⟩⟩
  have fam : Family (space K) (g '' T) := by
    refine ⟨poly_space K,(D.finite_toSet.insert 0).image _,?_⟩
    rintro _ ⟨x,_,rfl⟩
    exact ⟨inverseImage E E _ _ id hp (poly_hull (s x)),Set.inter_subset_left⟩
  obtain ⟨L,hL,hf⟩ := common E _ _ (fam.union (family_hulls K.fin))
  have eq : (⋃ x ∈ T, g x) = space L := by
    rw [hL]
    refine Set.Subset.antisymm (Set.iUnion₂_subset fun _ _ => Set.inter_subset_left) ?_
    intro x hx
    obtain ⟨y,hy,hxy⟩ := Set.mem_iUnion₂.mp (hD hx)
    exact Set.mem_iUnion₂.mpr ⟨y,Or.inr hy,hx,interior_subset hxy⟩
  refine ⟨L,sub_of_respects hL (fun t ht => (hf _ (Or.inr ⟨t,ht,rfl⟩)).1),?_⟩
  intro t ht x hx y hy
  obtain ⟨z,_,hz⟩ := cover_face ht (fun i hi => (hf _ (Or.inl ⟨i,hi,rfl⟩)).1)
    eq ⟨0,Set.mem_insert _ _⟩
  have a := Metric.mem_ball.mp (hsub z (hz hx).2)
  have b := Metric.mem_ball.mp (hsub z (hz hy).2)
  linarith [dist_triangle_right x y z]


omit [FiniteDimensional ℝ E] in
lemma convex_values {s : Finset E} (ha : AffinePieces L p) (hs : s ∈ L.faces)
    {D : Set F} (hd : Convex ℝ D) (hv : ∀ v ∈ s, p v ∈ D) :
    Set.MapsTo p (hull s) D := by
  obtain ⟨a,h⟩ := ha s hs
  intro x hx
  rw [h hx]
  apply convexHull_min (s := (s : Set E)) _ (hd.affine_preimage a) hx
  intro v hv'
  change a v ∈ D
  rw [← h (subset_convexHull ℝ _ hv')]
  exact hv v hv'

open Metric in
theorem cutoff_exists (K : Mesh E) (hc : IsCompact C) (hu : IsOpen U) (hcu : C ⊆ U) :
    ∃ (L : Mesh E) (χ : E → ℝ) (S : Set E),
      Subdivision K L ∧ AffinePieces L χ ∧ Cutoff K χ U C S := by
  obtain ⟨r,hr,hsub⟩ := hc.exists_thickening_subset_open hu hcu
  let d := r / 4
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨L,hL,hfine⟩ := fine_subdivision K hd
  let w : E → ℝ := fun x => if x ∈ thickening (2*d) C then 1 else 0
  obtain ⟨χ,ha,hv⟩ := interpolate L w
  let S := space K ∩ cthickening (3*d) C
  have cover : ∀ x ∈ space K, ∃ s ∈ L.faces, x ∈ hull s := by
    intro x hx
    rw [← hL.1] at hx
    obtain ⟨s,hs,hxs⟩ := Set.mem_iUnion₂.mp hx
    exact ⟨s,hs,hxs⟩
  refine ⟨L,χ,S,hL,ha,?_,?_,⟨thickening d C,isOpen_thickening,
    self_subset_thickening hd C,?_⟩,(poly_space K).compact.inter_right isClosed_cthickening,?_,?_⟩
  · rw [← hL.1]; exact ha.continuous
  · intro x hx
    obtain ⟨s,hs,hxs⟩ := cover x hx
    apply convex_values ha hs (convex_Icc _ _) _ hxs
    intro v h
    rw [hv s hs v h]
    unfold w
    split <;> simp
  · intro x hx
    obtain ⟨s,hs,hxs⟩ := cover x hx.1
    obtain ⟨z,hz,hxz⟩ := mem_thickening_iff.mp hx.2
    change χ x ∈ ({1} : Set ℝ)
    apply convex_values ha hs (convex_singleton _) _ hxs
    intro v h
    have hvx := hfine s hs v (subset_convexHull ℝ _ h) x hxs
    have e : v ∈ thickening (2*d) C :=
      mem_thickening_iff.mpr ⟨z,hz,by linarith [dist_triangle v x z]⟩
    simp [hv s hs v h,w,e]
  · exact fun _ hx => ⟨hx.1,hsub (cthickening_subset_thickening' hr
      (show 3*d < r by unfold d; linarith) C hx.2)⟩
  · intro x hx
    obtain ⟨s,hs,hxs⟩ := cover x hx.1
    change χ x ∈ ({0} : Set ℝ)
    apply convex_values ha hs (convex_singleton _) _ hxs
    intro v h
    have e : v ∉ thickening (2*d) C := by
      intro he
      obtain ⟨z,hz,hvz⟩ := mem_thickening_iff.mp he
      have hxv := hfine s hs x hxs v (subset_convexHull ℝ _ h)
      exact hx.2 ⟨hx.1,thickening_subset_cthickening _ _
        (mem_thickening_iff.mpr ⟨z,hz,by linarith [dist_triangle x v z]⟩)⟩
    simp [hv s hs v h,w,e]


lemma cutoff_bound (hc : Cutoff K χ U C S) (hs : Subdivision K L)
    (ha : AffinePieces L χ) : ∃ M : ℝ, 0 < M ∧ ∀ s ∈ L.faces, Small (hull s) χ M := by
  choose! a he using ha
  let D := fun s => (a s).linear.toContinuousLinearMap
  obtain ⟨b,hb⟩ := (L.fin.image (fun s => ‖D s‖)).bddAbove
  let M := max b 1 + 1
  have h1 : 1 < M := lt_add_of_le_of_pos (le_max_right _ _) one_pos
  refine ⟨M,zero_lt_one.trans h1,?_⟩
  intro s h x hx
  have hχ := hc.bounds (show x ∈ space K by rw [← hs.1]; exact in_space h hx)
  refine ⟨by rw [Real.norm_of_nonneg hχ.1]; exact hχ.2.trans_lt h1,
    fun y => D s y + a s 0, Eventually.of_forall (fun _ => (D s).contDiff.contDiffAt.add contDiffAt_const),?_,?_⟩
  · filter_upwards [self_mem_nhdsWithin] with y hy
    rw [he s h hy]
    exact (congrFun (a s).decomp y).symm
  · rw [((D s).hasFDerivAt.add_const (a s 0)).fderiv]
    exact lt_add_of_le_of_pos (le_trans (hb (Set.mem_image_of_mem _ h)) (le_max_left _ _)) one_pos

omit [FiniteDimensional ℝ E] in
lemma Small.restrict {A D : Set E} (h : Small A f ε) (hd : D ⊆ A) : Small D f ε := by
  intro x hx
  obtain ⟨hv,g,hg,he,hdg⟩ := h x (hd hx)
  exact ⟨hv,g,hg,he.filter_mono (nhdsWithin_mono x hd),hdg⟩

omit [FiniteDimensional ℝ E] in
lemma subdiv_trans {J : Mesh E} (h : Subdivision K L) (g : Subdivision L J) :
    Subdivision K J := by
  refine ⟨g.1.trans h.1,?_,fun s hs => (h.2.2 s hs).refine g.2.2⟩
  intro s hs
  obtain ⟨u,hu,hsu⟩ := g.2.1 s hs
  obtain ⟨v,hv,huv⟩ := h.2.1 u hu
  exact ⟨v,hv,hsu.trans huv⟩

/-- Uniform shape and mesh size conditions proved in Grid.regular below. -/
def RegularMeshes (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∀ K : Mesh E, ∃ T : Set (Finset E), T.Finite ∧ ∀ η : ℝ, 0 < η →
    ∃ (L : Mesh E) (r : ℝ), Subdivision K L ∧ 0 < r ∧ r < η ∧ Shapes L T r ∧ Fine L η

/-- Local analytic consistency on a single old face. -/
def Consistent (K : Mesh E) (f : E → F) (U S : Set E) : Prop :=
  ∀ (T : Set (Finset E)), T.Finite → ∀ δ : ℝ, 0 < δ →
    ∃ η : ℝ, 0 < η ∧ ∀ s ∈ K.faces, ∀ u : Finset E, hull u ⊆ hull s →
      (hull u ∩ S).Nonempty → (∀ x ∈ hull u, ∀ y ∈ hull u, dist x y < η) →
      (∃ a ∈ T, ∃ (b : E) (r : ℝ), 0 < r ∧ r < η ∧ u = a.image (fun x => b + r • x)) →
      AffineIndependent ℝ (fun x : ↥u => x.val) →
      ∀ p : E →ᵃ[ℝ] F, (∀ v ∈ u, p v = f v) →
        hull u ⊆ U ∧ Small (hull u) ((⇑p) - f) δ

lemma approximation_step (hm : RegularMeshes E) (hc : Consistent K f U S)
    (hs : Subdivision K L) (ha : AffinePieces L χ)
    {M : ℝ} (hM : ∀ s ∈ L.faces, Small (hull s) χ M) :
    ∃ T : Set (Finset E), T.Finite ∧ ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ →
      ∃ (J : Mesh E) (p : E → F) (r : ℝ),
        0 < r ∧ r < ε ∧ Shapes J T r ∧ Approximation K J f p χ U S M δ := by
  obtain ⟨T,hT,ht⟩ := hm L
  refine ⟨T,hT,?_⟩
  intro ε he δ hd
  obtain ⟨η,hη,hc'⟩ := hc T hT δ hd
  obtain ⟨J,r,hj,hr,hr',sh,fine⟩ := ht (min ε η) (lt_min he hη)
  obtain ⟨p,hp,hv⟩ := interpolate J f
  have sub := subdiv_trans hs hj
  refine ⟨J,p,r,hr,lt_of_lt_of_le hr' (min_le_left _ _),sh,sub,?_,?_,hp,
    by rw [← sub.1]; exact hp.continuous,hv,?_⟩
  · intro s h
    obtain ⟨u,hu,hsub⟩ := hj.2.1 s h
    obtain ⟨a,heq⟩ := ha u hu
    exact ⟨a,heq.mono hsub⟩
  · intro s h
    obtain ⟨u,hu,hsub⟩ := hj.2.1 s h
    exact (hM u hu).restrict hsub
  intro u hu hnu
  obtain ⟨s,h,hsub⟩ := sub.2.1 u hu
  obtain ⟨a,ha',b,eq⟩ := sh u hu
  obtain ⟨q,hq⟩ := hp u hu
  obtain ⟨hin,sm⟩ := hc' s h u hsub hnu
    (fun x hx y hy => lt_of_lt_of_le (fine u hu x hx y hy) (min_le_right _ _))
    ⟨a,ha',b,r,hr,lt_of_lt_of_le hr' (min_le_right _ _),eq⟩ (J.indep u hu) q
    (fun v h => (hq (subset_convexHull ℝ _ h)).symm.trans (hv u hu v h))
  refine ⟨hin,?_⟩
  intro x hx
  obtain ⟨hval,g,hg,eg,dg⟩ := sm x hx
  refine ⟨by simpa only [Pi.sub_apply,hq hx] using hval,g,hg,eg.trans ?_,dg⟩
  filter_upwards [self_mem_nhdsWithin] with y hy
  simp only [Pi.sub_apply,hq hy]


theorem interpolation_of_meshes_and_consistency
    (hm : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
      RegularMeshes E)
    (hc : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
      ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F],
      ∀ (K : Mesh E) (f : E → F) (U C B S : Set E) (V : Set F) (height : F →L[ℝ] ℝ),
        LocalData K f U C B V height → IsCompact S → S ⊆ space K ∩ U → Consistent K f U S) :
    Specs.IndexGeometry.TOP08.LocalInterpolation.localInterpolation := by
  intro E _ _ _ F _ _ _ K f U C B V height h
  obtain ⟨L,χ,S,hs,ha,c⟩ := cutoff_exists K h.compact h.source
    (h.inside.trans Set.inter_subset_right)
  obtain ⟨M,hM,hder⟩ := cutoff_bound c hs ha
  obtain ⟨T,hT,happ⟩ := approximation_step (hm E)
    (hc E F K f U C B S V height h c.compact c.inside) hs ha hder
  refine ⟨T,χ,hT,?_⟩
  intro ε he
  obtain ⟨δ,hd,hc'⟩ := changes_of_approximation h c hM.le he
  obtain ⟨J,p,r,hr,hr',sh,a⟩ := happ ε he δ hd
  exact ⟨J,p,r,hr,hr',sh,hc' J p a⟩



variable [FiniteDimensional ℝ F]

/-- A controlled lift of edge data. Only differences within the affine span
are prescribed, so an ambient inverse matrix is unnecessary. -/
lemma edge_lift (a : Finset E) (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] : ∃ M : ℝ, 0 ≤ M ∧
    ∀ (A : E →L[ℝ] F) (c : ℝ), 0 ≤ c →
      (∀ v ∈ a, ∀ w ∈ a, ‖A (v - w)‖ ≤ c * ‖v - w‖) →
      ∃ D : E →L[ℝ] F, ‖D‖ ≤ M * c ∧ ∀ v ∈ a, ∀ w ∈ a, D (v-w) = A (v-w) := by
  let I := ↥a × ↥a
  let e : I → E := fun i => i.1.val - i.2.val
  let R : (E →L[ℝ] F) →ₗ[ℝ] (I → F) :=
    { toFun := fun A i => A (e i)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  obtain ⟨g,hg⟩ := R.rangeRestrict.exists_rightInverse_of_surjective R.range_rangeRestrict
  let G := g.toContinuousLinearMap
  refine ⟨‖G‖ * ‖e‖,mul_nonneg (norm_nonneg G) (norm_nonneg e),?_⟩
  intro A c hc h
  let y := R.rangeRestrict A
  refine ⟨G y,?_,?_⟩
  · have hy : ‖y‖ ≤ c * ‖e‖ := by
      change ‖R A‖ ≤ _
      apply (pi_norm_le_iff_of_nonneg (mul_nonneg hc (norm_nonneg _))).mpr
      intro i
      exact (h _ i.1.property _ i.2.property).trans
        (mul_le_mul_of_nonneg_left (norm_le_pi_norm e i) hc)
    exact (G.le_opNorm y).trans ((mul_le_mul_of_nonneg_left hy (norm_nonneg G)).trans
      (by rw [mul_comm c,← mul_assoc]))
  · intro v hv w hw
    have hy : R.rangeRestrict (g y) = y := DFunLike.congr_fun hg y
    exact congrFun (congrArg Subtype.val hy) (⟨v,hv⟩,⟨w,hw⟩)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
lemma scaled_edge_lift {a u : Finset E} {b : E} {r c : ℝ} (hr : 0 < r)
    (hu : u = a.image (fun x => b + r • x)) (A : E →L[ℝ] F)
    (h : ∀ v ∈ u, ∀ w ∈ u, ‖A (v-w)‖ ≤ c * ‖v-w‖) :
    ∀ v ∈ a, ∀ w ∈ a, ‖A (v-w)‖ ≤ c * ‖v-w‖ := by
  subst u
  intro v hv w hw
  have hh := h _ (Finset.mem_image_of_mem _ hv) _ (Finset.mem_image_of_mem _ hw)
  rw [add_sub_add_left_eq_sub,← smul_sub,map_smul,norm_smul,norm_smul,
    Real.norm_of_nonneg hr.le,mul_left_comm c] at hh
  exact le_of_mul_le_mul_left hh hr

lemma uniform_edge_lift (T : Set (Finset E)) (ht : T.Finite)
    (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u : Finset E,
      (∃ a ∈ T, ∃ (b : E) (r : ℝ), 0 < r ∧ u = a.image (fun x => b + r • x)) →
      ∀ (A : E →L[ℝ] F) (c : ℝ), 0 ≤ c →
      (∀ v ∈ u, ∀ w ∈ u, ‖A (v-w)‖ ≤ c * ‖v-w‖) →
      ∃ D : E →L[ℝ] F, ‖D‖ ≤ M * c ∧ ∀ v ∈ u, ∀ w ∈ u, D (v-w) = A (v-w) := by
  choose m hm he using fun a : Finset E => edge_lift a F
  obtain ⟨M,hM⟩ := (ht.image m).bddAbove
  refine ⟨max M 0,le_max_right _ _,?_⟩
  rintro u ⟨a,ha,b,r,hr,hu⟩ A c hc h
  obtain ⟨D,hD,hd⟩ := he a A c hc (scaled_edge_lift hr hu A h)
  refine ⟨D,hD.trans (mul_le_mul_of_nonneg_right
    ((hM (Set.mem_image_of_mem m ha)).trans (le_max_left _ _)) hc),?_⟩
  subst u
  intro v hv w hw
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hw
  rw [add_sub_add_left_eq_sub,← smul_sub,map_smul,map_smul,hd x hx y hy]


open Metric

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- Common radius on the compact part of one old closed simplex. -/
lemma local_control (h : LocalData K f U C B V height)
    (hs : IsCompact S) (hu : S ⊆ space K ∩ U) {c δ : ℝ} (hc : 0 < c) (hd : 0 < δ)
    (s : Finset E) (hface : s ∈ K.faces) :
    ∃ η : ℝ, 0 < η ∧ ∀ u : Finset E, hull u ⊆ hull s → (hull u ∩ S).Nonempty →
      (∀ x ∈ hull u, ∀ y ∈ hull u, dist x y < η) →
      hull u ⊆ U ∧ ∃ (g : E → F) (φ : E →L[ℝ] F) (z : F),
        Set.EqOn g f (hull u) ∧ ∀ y ∈ hull u,
          (∀ᶠ w in 𝓝 y, ContDiffAt ℝ ∞ g w) ∧ ‖fderiv ℝ g y - φ‖ ≤ c ∧ dist (g y) z < δ := by
  let A := hull s ∩ S
  have ha : IsCompact A := (s.finite_toSet.isCompact_convexHull ℝ).inter hs
  have patches : ∀ x : ↥A, ∃ (g : E → F) (W : Set E), IsOpen W ∧ x.val ∈ W ∧ W ⊆ U ∧
      Set.EqOn g f (W ∩ hull s) ∧ ∀ y ∈ W, ContDiffAt ℝ ∞ g y ∧
        ‖fderiv ℝ g y - fderiv ℝ g x.val‖ ≤ c ∧ dist (g y) (g x.val) < δ := by
    intro x
    have xu := (hu x.property.2).2
    obtain ⟨g,hg,eq⟩ := h.smooth s hface x.val ⟨x.property.1,xu⟩
    have c1 := hg.self_of_nhds.continuousAt_fderiv (by simp)
    have c0 := hg.self_of_nhds.continuousAt
    have ev := (((hg.and (eventually_nhdsWithin_iff.mp eq)).and
      (c1.eventually (ball_mem_nhds _ hc))).and (c0.eventually (ball_mem_nhds _ hd))).and
      (show ∀ᶠ y in 𝓝 x.val, y ∈ U from h.source.mem_nhds xu)
    obtain ⟨W,hW,ho,hx⟩ := _root_.mem_nhds_iff.mp ev
    refine ⟨g,W,ho,hx,fun _ hy => (hW hy).2,
      fun _ hy => (hW hy.1).1.1.1.2 hy.2,?_⟩
    intro y hy
    obtain ⟨⟨⟨⟨hy',_⟩,hy1⟩,hy0⟩,_⟩ := hW hy
    exact ⟨hy',by rw [← dist_eq_norm]; exact (mem_ball.mp hy1).le,mem_ball.mp hy0⟩
  choose g W ho hx hi he hg using patches
  obtain ⟨η,hη,hball⟩ := lebesgue_number_lemma_of_metric ha ho
    (fun x h => Set.mem_iUnion.mpr ⟨⟨x,h⟩,hx _⟩)
  refine ⟨η,hη,?_⟩
  rintro u sub ⟨x,hxu,hxs⟩ fine
  obtain ⟨i,hb⟩ := hball x ⟨sub hxu,hxs⟩
  have inc : hull u ⊆ W i := fun y hy => hb (mem_ball.mpr (fine y hy x hxu))
  refine ⟨inc.trans (hi i),g i,fderiv ℝ (g i) i.val,g i i.val,
    fun y hy => he i ⟨inc hy,sub hy⟩,?_⟩
  intro y hy
  exact ⟨(ho i).eventually_mem (inc hy) |>.mono (fun z hz => (hg i z hz).1),
    (hg i y (inc hy)).2⟩


omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
lemma uniform_radius (T : Set (Finset E)) (ht : T.Finite)
    (P : Finset E → ℝ → Prop) (h : ∀ s ∈ T, ∃ r : ℝ, 0 < r ∧ P s r) :
    ∃ η : ℝ, 0 < η ∧ ∀ s ∈ T, ∃ r : ℝ, η ≤ r ∧ P s r := by
  have ev : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ s ∈ T, ∃ r : ℝ, η ≤ r ∧ P s r := by
    rw [eventually_all_finite ht]
    intro s hs
    obtain ⟨r,hr,hp⟩ := h s hs
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)] with y hy
    exact ⟨r,le_of_lt hy,hp⟩
  exact ((show ∀ᶠ y in 𝓝[>] (0 : ℝ), 0 < y from self_mem_nhdsWithin).and ev).exists

theorem consistent (h : LocalData K f U C B V height)
    (hs : IsCompact S) (hu : S ⊆ space K ∩ U) : Consistent K f U S := by
  intro T ht δ hd
  obtain ⟨M,hM,liftD⟩ := uniform_edge_lift T ht F
  let c := δ / 2 / (M + 1)
  have hc : 0 < c := by unfold c; positivity
  have small : M*c + c < δ := by
    rw [← add_one_mul,show c = δ / 2 / (M + 1) from rfl,mul_div_cancel₀ _ (by positivity)]
    exact half_lt_self hd
  obtain ⟨η,hη,hη'⟩ := uniform_radius K.faces K.fin _
    (local_control h hs hu hc (half_pos hd))
  refine ⟨η,hη,?_⟩
  rintro s hface u sub hn fine ⟨a,ha,b,r,hr,_,eq⟩ _ p hp
  obtain ⟨ρ,hρ,hcover⟩ := hη' s hface
  obtain ⟨hin,g,φ,z,he,hg⟩ := hcover u sub hn
    (fun x hx y hy => (fine x hx y hy).trans_le hρ)
  have hmem : ∀ v ∈ u, v ∈ hull u := fun _ hv => subset_convexHull ℝ _ hv
  have hv : ∀ v ∈ u, p v = g v := fun v hh => (hp v hh).trans (he (hmem v hh)).symm
  have hdiff : ∀ y ∈ hull u, DifferentiableAt ℝ g y :=
    fun y hy => (hg y hy).1.self_of_nhds.differentiableAt (by simp)
  let A := p.linear.toContinuousLinearMap - φ
  have edges : ∀ v ∈ u, ∀ w ∈ u, ‖A (v-w)‖ ≤ c * ‖v-w‖ := by
    intro v h1 w h2
    have e : p.linear (v - w) = p v - p w := p.linear_apply_vsub v w
    change ‖p.linear (v-w) - φ (v-w)‖ ≤ _
    rw [e,hv v h1,hv w h2]
    exact (convex_convexHull ℝ (u : Set E)).norm_image_sub_le_of_norm_fderiv_le'
      hdiff (fun y hy => (hg y hy).2.1) (hmem w h2) (hmem v h1)
  obtain ⟨D,hD,hagree⟩ := liftD u ⟨a,ha,b,r,hr,eq⟩ A c hc.le edges
  obtain ⟨w,hw⟩ := u.eq_empty_or_nonempty.resolve_left (by
    intro e; simp [e,hull] at hn)
  let H := D + φ
  let q : E →ᵃ[ℝ] F := H.toLinearMap.toAffineMap + AffineMap.const ℝ E (p w - H w)
  have eqp : Set.EqOn q p (hull u) := by
    apply Set.EqOn.mono (convexHull_subset_affineSpan _) (AffineMap.eqOn_affineSpan _)
    intro v hv'
    have h' := hagree v hv' w hw
    change D (v-w) = p.linear (v-w) - φ (v-w) at h'
    rw [show p.linear (v-w) = p v - p w from p.linear_apply_vsub v w] at h'
    have e : H v - H w = p v - p w := by
      rw [← map_sub,show H (v-w) = D (v-w) + φ (v-w) from rfl,h',sub_add_cancel]
    change H v + (p w - H w) = p v
    rw [← sub_add_cancel (p v) (p w),← e]
    abel
  have ballp : p '' hull u ⊆ ball z (δ/2) := by
    rw [hull,p.image_convexHull]
    apply convexHull_min _ (convex_ball _ _)
    rintro _ ⟨v,hv',rfl⟩
    rw [hv v hv']
    exact mem_ball.mpr (hg v (hmem v hv')).2.2
  refine ⟨hin,?_⟩
  intro x hx
  have hb := mem_ball.mp (ballp ⟨x,hx,rfl⟩)
  refine ⟨?_,fun y => H y + (p w - H w) - g y,?_,?_,?_⟩
  · rw [Pi.sub_apply,← he hx,← dist_eq_norm]
    linarith [(hg x hx).2.2,dist_triangle_right (p x) (g x) z]
  · filter_upwards [(hg x hx).1] with y hy
    exact (H.contDiff.contDiffAt.add contDiffAt_const).sub hy
  · filter_upwards [self_mem_nhdsWithin] with y hy
    change q y - g y = p y - f y
    rw [eqp hy,he hy]
  · change ‖fderiv ℝ ((fun y => H y + (p w - H w)) - g) x‖ < δ
    rw [((H.hasFDerivAt.add_const (p w - H w)).sub (hdiff x hx).hasFDerivAt).fderiv]
    have e : H - fderiv ℝ g x = D - (fderiv ℝ g x - φ) := by unfold H; abel
    rw [e]
    exact ((norm_sub_le _ _).trans (add_le_add hD (hg x hx).2.1)).trans_lt small


theorem interpolation_of_regularMeshes
    (hm : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
      RegularMeshes E) :
    Specs.IndexGeometry.TOP08.LocalInterpolation.localInterpolation :=
  interpolation_of_meshes_and_consistency hm
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h hs hu => consistent h hs hu)


/-! ## Compatible shape-controlled meshes

Lift all vertices to distinct unit vectors. Each old simplex then has a
description by coordinate signs, vanishing, and total mass one. Cut the
coordinates at multiples of 1/n and triangulate by chains of cells using
Refinement.Arrangement. For a representative in a cell the fractional
coordinates after rescaling by n can be chosen from a fixed finite set:
their sum is an integer between zero and the number of vertices, and
only their zero set matters for the tests. Along a chain each integer
part changes by at most one. Thus the possible rescaled offsets are
finite even after the linear map back to the original polyhedron.
-/
namespace Grid
variable {ι : Type} [Fintype ι]

def unit (i : ι) : ι → ℝ := fun j => if i = j then 1 else 0

def total : (ι → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ i, x i
  map_add' := by intros; simp [Finset.sum_add_distrib]
  map_smul' := by intros; simp [Finset.mul_sum]

def face (D : Set ι) : Set (ι → ℝ) :=
  {x | total x = 1 ∧ (∀ i, 0 ≤ x i) ∧ ∀ i, i ∉ D → x i = 0}

lemma face_eq (D : Set ι) : face D = convexHull ℝ (unit '' D) := by
  apply Set.Subset.antisymm
  · rintro x ⟨h,hp,hz⟩
    let u := Finset.univ.filter (· ∈ D)
    have hw : ∑ i ∈ u, x i = 1 :=
      (Finset.sum_filter_of_ne (fun i _ hi => by_contra fun e => hi (hz i e))).trans h
    have hm := u.centerMass_mem_convexHull (w := x) (z := unit) (s := unit '' D)
      (fun i _ => hp i) (by rw [hw]; norm_num)
      (fun i hi => Set.mem_image_of_mem _ (Finset.mem_filter.mp hi).2)
    rw [Finset.centerMass_eq_of_sum_1 _ _ hw] at hm
    have he : ∑ i ∈ u, x i • unit i = x := by
      ext j
      rw [Finset.sum_apply]
      by_cases hj : j ∈ D
      · simp [unit,u,hj]
      · simp [unit,u,hj,hz j hj]
    rwa [he] at hm
  · apply convexHull_min
    · rintro _ ⟨i,hi,rfl⟩
      refine ⟨?_,fun j => ?_,fun j hj => ?_⟩
      · change ∑ j, unit i j = 1
        simp [unit]
      · unfold unit; split <;> simp
      · simp [unit,show i ≠ j from fun e => hj (e ▸ hi)]
    · rintro x ⟨hx,hx',hx''⟩ y ⟨hy,hy',hy''⟩ a b ha hb hab
      refine ⟨by simp [map_add,map_smul,hx,hy,hab],fun i => ?_,fun i hi => ?_⟩
      · exact add_nonneg (mul_nonneg ha (hx' i)) (mul_nonneg hb (hy' i))
      · simp [hx'' i hi,hy'' i hi]

def coord (i : ι) : (ι → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj i
def cut (n : ℕ) (i : ι) (j : ℕ) : (ι → ℝ) →ᵃ[ℝ] ℝ :=
  (n : ℝ) • (coord i).toAffineMap - AffineMap.const ℝ _ (j : ℝ)
def sumCut : (ι → ℝ) →ᵃ[ℝ] ℝ :=
  total.toAffineMap - AffineMap.const ℝ _ 1

def base (ι : Type) [Fintype ι] (n : ℕ) : Tests (ι → ℝ) :=
  insert sumCut (⋃ i : ι, cut n i '' Set.Iic n)
def tests (ι : Type) [Fintype ι] (n : ℕ) : Tests (ι → ℝ) :=
  base ι n ∪ Neg.neg '' base ι n

lemma fin (n : ℕ) : (tests ι n).Finite := by
  have h : (base ι n).Finite := (Set.finite_iUnion fun i =>
    (Set.finite_Iic n).image (cut n i)).insert _
  exact h.union (h.image _)

lemma neg (n : ℕ) : ∀ g ∈ tests ι n, -g ∈ tests ι n := by
  rintro g (hg|⟨f,hf,rfl⟩)
  · exact Or.inr ⟨g,hg,rfl⟩
  · rw [neg_neg]; exact Or.inl hf

variable {n : ℕ} {x y : ι → ℝ}
abbrev sig (n : ℕ) (x : ι → ℝ) := profile (tests ι n) x

lemma compare (h : sig n x ⊆ sig n y) (i : ι) (j : ℕ) (hj : j ≤ n) :
    ((j : ℝ) ≤ n * x i → (j : ℝ) ≤ n * y i) ∧
    ((n : ℝ) * x i ≤ j → (n : ℝ) * y i ≤ j) := by
  have hc : cut n i j ∈ tests ι n := Or.inl (Or.inr
    (Set.mem_iUnion.mpr ⟨i,j,hj,rfl⟩))

  constructor
  · intro e
    have he : 0 ≤ cut n i j x := sub_nonneg.mpr e
    exact sub_nonneg.mp (show 0 ≤ (n : ℝ) * y i - j from (h ⟨hc,he⟩).2)
  · intro e
    have he : cut n i j x ≤ 0 := sub_nonpos.mpr e
    exact sub_nonpos.mp (show (n : ℝ) * y i - j ≤ 0 from
      neg_nonneg.mp ((h ⟨neg n _ hc,neg_nonneg.mpr he⟩).2 : 0 ≤ -cut n i j y))

lemma stable (hn : 0 < (n : ℝ)) (D : Set ι) : Stable (tests ι n) (face D) := by
  rintro x ⟨hx,hp,hz⟩ y h
  have ht : sumCut ∈ tests ι n := Or.inl (Set.mem_insert _ _)
  have he : sumCut x = 0 := sub_eq_zero.mpr hx
  have h1 : 0 ≤ total y - 1 := (h ⟨ht,he.ge⟩).2
  have h2 : 0 ≤ -(total y - 1) := (h ⟨neg n _ ht,neg_nonneg.mpr he.le⟩).2
  have pos (i : ι) : 0 ≤ y i := by
    have h' := (compare h i 0 (Nat.zero_le n)).1 (by simpa using mul_nonneg hn.le (hp i))
    simp only [Nat.cast_zero] at h'
    exact nonneg_of_mul_nonneg_right h' hn
  refine ⟨by linarith,pos,?_⟩
  intro i hi
  have h' := (compare h i 0 (Nat.zero_le n)).2 (by simp [hz i hi])
  simp only [Nat.cast_zero] at h'
  exact le_antisymm (nonpos_of_mul_nonpos_right h' hn) (pos i)


def whole (n : ℕ) (x : ι → ℝ) (i : ι) := ⌊(n : ℝ) * x i⌋₊
def rem (n : ℕ) (x : ι → ℝ) (i : ι) := (n : ℝ) * x i - whole n x i
def digit (x : ι → ℝ) := ∀ i, x i ∈ Set.Ico (0 : ℝ) 1

omit [Fintype ι] in
lemma rem_digit (n : ℕ) (hx : ∀ i, 0 ≤ x i) : digit (rem n x) :=
  fun i => ⟨sub_nonneg.mpr (Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (hx i))),
    sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one _)⟩

lemma palette (ι : Type) [Fintype ι] :
    ∃ R : Set (ι → ℝ), R.Finite ∧ ∀ z : ι → ℝ, digit z →
      (∃ k : ℤ, total z = k) →
      ∃ u ∈ R, digit u ∧ total u = total z ∧ ∀ i, u i = 0 ↔ z i = 0 := by
  let P := fun (k : ℤ) (s : Set ι) (z : ι → ℝ) =>
    digit z ∧ total z = k ∧ {i | z i = 0} = s
  let pick := fun k s => if h : ∃ z, P k s z then h.choose else 0
  let I := Set.Icc (0 : ℤ) (Fintype.card ι)
  refine ⟨⋃ k ∈ I, Set.range (pick k), (Set.finite_Icc _ _).biUnion
    (fun _ _ => Set.finite_range _),?_⟩
  rintro z hz ⟨k,hk⟩
  have h0 : 0 ≤ total z := Finset.sum_nonneg (fun i _ => (hz i).1)
  have h1 : total z ≤ (Fintype.card ι : ℝ) := by
    change ∑ i, z i ≤ _
    simpa using (Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hz i).2.le))
  rw [hk] at h0 h1
  have hi : k ∈ I := ⟨by exact_mod_cast h0,by exact_mod_cast h1⟩
  let s := {i | z i = 0}
  have hex : ∃ u, P k s u := ⟨z,hz,hk,rfl⟩
  have hp : P k s (pick k s) := by
    unfold pick; rw [dite_eq_left hex]; exact hex.choose_spec
  exact ⟨pick k s,Set.mem_iUnion₂.mpr ⟨k,hi,s,rfl⟩,hp.1,hp.2.1.trans hk.symm,
    fun i => Set.ext_iff.mp hp.2.2 i⟩

lemma sign_eq {a b : ℝ} {m j : ℕ} (ha : a ∈ Set.Ico (0 : ℝ) 1)
    (hb : b ∈ Set.Ico (0 : ℝ) 1) (hz : a = 0 ↔ b = 0) :
    (0 ≤ (m : ℝ) + a - j ↔ 0 ≤ (m : ℝ) + b - j) ∧
    ((m : ℝ) + a - j ≤ 0 ↔ (m : ℝ) + b - j ≤ 0) := by
  rcases lt_trichotomy m j with h|h|h
  · have e : (m : ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt h
    constructor <;> constructor <;> intro <;> linarith [ha.2,hb.2]
  · subst j
    constructor
    · constructor <;> intro <;> linarith [ha.1,hb.1]
    constructor
    · intro h; rw [hz.mp (by linarith [ha.1])]; linarith
    · intro h; rw [hz.mpr (by linarith [hb.1])]; linarith
  · have e : (j : ℝ) < m := by exact_mod_cast h
    constructor <;> constructor <;> intro <;> linarith [ha.1,hb.1]

def Allowed (R : Set (ι → ℝ)) (n : ℕ) (y : ι → ℝ) := rem n y ∈ R

lemma representatives (ι : Type) [Fintype ι] :
    ∃ R : Set (ι → ℝ), R.Finite ∧ ∀ n : ℕ, 0 < (n : ℝ) →
    ∀ x : ι → ℝ, total x = 1 → (∀ i, 0 ≤ x i) →
      ∃ y, Allowed R n y ∧ sig n y = sig n x := by
  obtain ⟨R,hR,h⟩ := palette ι
  refine ⟨R,hR,?_⟩
  intro n hn x ht hx
  have remsum : total (rem n x) = (n : ℝ) - ∑ i, (whole n x i : ℝ) := by
    change ∑ i, ((n : ℝ) * x i - (whole n x i : ℝ)) = _
    change ∑ i, x i = 1 at ht
    rw [Finset.sum_sub_distrib,← Finset.mul_sum,ht,mul_one]
  obtain ⟨z,hz,hd,hs,hzero⟩ := h (rem n x) (rem_digit n hx)
    ⟨(n : ℤ) - ∑ i, (whole n x i : ℤ),by push_cast; exact remsum⟩
  let y := fun i => ((whole n x i : ℝ) + z i) / n
  have hy (i) : (n : ℝ) * y i = whole n x i + z i := mul_div_cancel₀ _ hn.ne'
  have ty : total y = 1 := by
    change ∑ i, y i = 1
    unfold y
    rw [← Finset.sum_div,Finset.sum_add_distrib,div_eq_iff hn.ne',one_mul]
    change ∑ i, (whole n x i : ℝ) + total z = _
    rw [hs,remsum]; ring
  have eq : rem n y = z := by
    ext i
    have hw : whole n y i = whole n x i := by
      unfold whole
      rw [hy]
      exact Nat.floor_eq_iff (mul_nonneg hn.le (show 0 ≤ y i by
        exact div_nonneg (add_nonneg (Nat.cast_nonneg _) (hd i).1) hn.le) |>
        fun h => hy i ▸ h) |>.mpr ⟨le_add_of_nonneg_right (hd i).1,
          add_lt_add_right (hd i).2 _⟩
    unfold rem
    rw [hy,hw]; ring
  refine ⟨y,show rem n y ∈ R by rwa [eq],?_⟩
  have signs : ∀ g ∈ base ι n, (0 ≤ g y ↔ 0 ≤ g x) ∧ (g y ≤ 0 ↔ g x ≤ 0) := by
    rintro g (rfl|hg)
    · rw [show sumCut y = 0 from sub_eq_zero.mpr ty,show sumCut x = 0 from sub_eq_zero.mpr ht]
      simp
    obtain ⟨i,j,_,rfl⟩ := Set.mem_iUnion.mp hg
    change (0 ≤ (n : ℝ) * y i - j ↔ 0 ≤ (n : ℝ) * x i - j) ∧
      ((n : ℝ) * y i - j ≤ 0 ↔ (n : ℝ) * x i - j ≤ 0)
    rw [hy,show (n : ℝ) * x i = whole n x i + rem n x i by unfold rem; ring]
    exact sign_eq (hd i) (rem_digit n hx i) (hzero i)
  ext g
  change (g ∈ tests ι n ∧ 0 ≤ g y) ↔ (g ∈ tests ι n ∧ 0 ≤ g x)
  apply and_congr_right
  rintro (hg|⟨a,ha,rfl⟩)
  · exact (signs g hg).1
  · change 0 ≤ -a y ↔ 0 ≤ -a x
    simpa using (signs a ha).2


lemma bound {D : Set ι} (hx : x ∈ face D) (n : ℕ) (i : ι) :
    whole n x i ≤ n := by
  have h : x i ≤ 1 := (Finset.single_le_sum (f := x) (fun j _ => hx.2.1 j)
    (Finset.mem_univ i)).trans hx.1.le
  have h' := (Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) (hx.2.1 i))).trans
    (mul_le_of_le_one_right (Nat.cast_nonneg n) h)
  unfold whole
  exact_mod_cast h'

lemma near {D G : Set ι} (hx : x ∈ face D) (hy : y ∈ face G)
    (h : sig n x ⊆ sig n y) (i : ι) :
    whole n x i ≤ whole n y i ∧ whole n y i ≤ whole n x i + 1 := by
  have le (z : ι → ℝ) (hz : 0 ≤ z i) : (whole n z i : ℝ) ≤ n * z i :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) hz)
  constructor
  · exact Nat.le_floor ((compare h i _ (bound hx n i)).1 (le x (hx.2.1 i)))
  by_cases e : whole n x i + 1 ≤ n
  · have u := (compare h i _ e).2 (by push_cast; exact (Nat.lt_floor_add_one _).le)
    exact_mod_cast (le y (hy.2.1 i)).trans u
  exact (bound hy n i).trans (le_of_not_ge e)

lemma offsets {R : Set (ι → ℝ)} (hR : R.Finite) :
    ∃ A : Set (ι → ℝ), A.Finite ∧ ∀ n : ℕ, ∀ x y : ι → ℝ, Allowed R n x → Allowed R n y →
      x ∈ face Set.univ → y ∈ face Set.univ → sig n x ⊆ sig n y →
      (n : ℝ) • (y - x) ∈ A := by
  let code := fun s : Set ι => fun i => if i ∈ s then (1 : ℝ) else 0
  let A := fun p : Set ι × (ι → ℝ) × (ι → ℝ) => code p.1 + p.2.1 - p.2.2
  refine ⟨A '' (Set.univ ×ˢ R ×ˢ R), ((Set.finite_univ).prod (hR.prod hR)).image A,?_⟩
  intro n x y h1 h2 hx hy h
  let S := {i | whole n x i < whole n y i}
  refine ⟨(S,rem n y,rem n x),⟨Set.mem_univ _,h2,h1⟩,?_⟩
  ext i
  simp only [A,code,S,Set.mem_ofPred_eq,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,rem]
  obtain ⟨ha,hb⟩ := near hx hy h i
  split
  · rw [show whole n y i = whole n x i + 1 by omega]
    push_cast; ring
  · rw [show whole n y i = whole n x i by omega]
    ring

lemma mesh_of_reps (P : Set (ι → ℝ)) (hc : IsCompact P) (hp : Stable (tests ι n) P)
    {R : Set (ι → ℝ)} (hr : ∀ x ∈ P, ∃ y, Allowed R n y ∧ sig n y = sig n x) :
    ∃ L : Mesh (ι → ℝ), space L = P ∧
      (∀ B ⊆ P, Stable (tests ι n) B → Respects L B) ∧
      (∀ s ∈ L.faces, s.Nonempty → ∃ p ∈ s, ∀ q ∈ s,
        Allowed R n p ∧ Allowed R n q ∧ sig n p ⊆ sig n q) := by
  have hex : ∀ S ∈ sig n '' P, ∃ y ∈ P, Allowed R n y ∧ sig n y = S := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy,eq⟩ := hr x hx
    exact ⟨y,hp x hx y eq.symm.subset,hy,eq⟩
  choose! rep hrp hgood he using hex
  let Q := rep '' (sig n '' P)
  have hi : Set.InjOn (sig n) Q := by
    rintro _ ⟨s,hs,rfl⟩ _ ⟨t,ht,rfl⟩ eq
    rw [he s hs,he t ht] at eq
    rw [eq]
  let a : Arrangement (ι → ℝ) := ⟨tests ι n,fin n,neg n,Q,hi⟩
  have hcov : ∀ x ∈ P, a.Covered x := by
    apply a.cover hc hp
    intro x hx
    have hm := Set.mem_image_of_mem (sig n) hx
    exact ⟨rep _,Set.mem_image_of_mem rep hm,he _ hm⟩
  have good : ∀ x ∈ Q, Allowed R n x := by
    rintro _ ⟨s,hs,rfl⟩; exact hgood s hs
  refine ⟨a.mesh,a.space_eq hp hcov ?_,fun B hb hs =>
    (a.full hs fun x hx => hcov x (hb hx)).1,?_⟩
  · rintro _ ⟨s,hs,rfl⟩; exact hrp s hs
  · intro s hs hn
    change s ∈ a.faces at hs
    obtain ⟨p,hp,ht⟩ := a.top hs hn
    exact ⟨p,hp,fun q hq => ⟨good p (hs.1 hp),good q (hs.1 hq),ht q hq⟩⟩


def realize (v : ι → E) : (ι → ℝ) →ₗ[ℝ] E where
  toFun x := ∑ i, x i • v i
  map_add' := by intros; simp [add_smul,Finset.sum_add_distrib]
  map_smul' := by intros; simp [Finset.smul_sum,mul_smul]

lemma coordinates (K : Mesh E) :
    ∃ (I : Type) (_ : Fintype I) (p : E → I → ℝ) (R : (I → ℝ) →ₗ[ℝ] E),
      Set.LeftInvOn R p (space K) ∧ ContinuousOn p (space K) ∧
      ∀ s ∈ K.faces, ∃ D, p '' hull s = face D := by
  let V := ⋃ s ∈ K.faces, (s : Set E)
  have hV : V.Finite := K.fin.biUnion (fun s _ => s.finite_toSet)
  let : Fintype ↥V := hV.fintype
  let f := fun v : E => if h : v ∈ V then unit (⟨v,h⟩ : ↥V) else 0
  let R := realize (Subtype.val : ↥V → E)
  obtain ⟨p,ha,hv⟩ := interpolate K f
  have sub : ∀ s ∈ K.faces, (s : Set E) ⊆ V := fun s hs v h =>
    Set.mem_iUnion₂.mpr ⟨s,hs,h⟩
  refine ⟨↥V,inferInstance,p,R,?_,ha.continuous,?_⟩
  · intro x hx
    obtain ⟨s,hs,hxs⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨a,he⟩ := ha s hs
    rw [he hxs]
    change (R.toAffineMap.comp a) x = (AffineMap.id ℝ E) x
    apply AffineMap.eqOn_affineSpan (s := (s : Set E)) _ (convexHull_subset_affineSpan _ hxs)
    intro v h
    change R (a v) = v
    rw [← he (subset_convexHull ℝ _ h),hv s hs v h,show f v = unit (⟨v,sub s hs h⟩ : ↥V) by
      simp [f,sub s hs h]]
    change ∑ i : ↥V, unit (⟨v,sub s hs h⟩ : ↥V) i • i.val = v
    simp [unit]
  · intro s hs
    let D := {i : ↥V | i.val ∈ s}
    refine ⟨D,?_⟩
    obtain ⟨a,he⟩ := ha s hs
    rw [face_eq,he.image_eq,hull,a.image_convexHull,← (he.mono (subset_convexHull ℝ _)).image_eq]
    congr 1
    apply Set.Subset.antisymm
    · rintro _ ⟨v,h,rfl⟩
      refine ⟨⟨v,sub s hs h⟩,h,?_⟩
      rw [hv s hs v h]; simp [f,sub s hs h]
    · rintro _ ⟨i,hi,rfl⟩
      refine ⟨i.val,hi,?_⟩
      rw [hv s hs i.val hi]; simp [f,i.property]

omit [FiniteDimensional ℝ E] in
lemma transport {p : E → ι → ℝ} {R : (ι → ℝ) →ₗ[ℝ] E}
    {J : Mesh (ι → ℝ)} (hi : Set.LeftInvOn R p (space K))
    (hj : space J = p '' space K) (h : ∀ s ∈ K.faces, Respects J (p '' hull s)) :
    ∃ L : Mesh E, Subdivision K L ∧ L.faces = (fun s : Finset (ι → ℝ) => s.image R) '' J.faces := by
  have hR : OnFaces J R := fun _ _ => ⟨R.toAffineMap,fun _ _ => rfl⟩
  have inj : Set.InjOn R (space J) := by
    rw [hj]
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ eq
    rw [hi hx,hi hy] at eq
    rw [eq]
  refine ⟨pushMesh hR inj,sub_of_respects ?_ ?_,rfl⟩
  · rw [space_push,hj,Set.image_image]
    exact (Set.EqOn.image_eq (show Set.EqOn (fun x => R (p x)) id (space K) from
      fun _ hx => hi hx)).trans (Set.image_id _)
  · intro s hs
    apply push_respects hR inj
    · intro x hx
      exact ⟨p x,by rw [hj]; exact Set.mem_image_of_mem p (in_space hs hx),hi (in_space hs hx)⟩
    have eq : space J ∩ R ⁻¹' hull s = p '' hull s := by
      rw [hj]
      apply Set.Subset.antisymm
      · rintro _ ⟨⟨x,hx,rfl⟩,hy⟩
        exact ⟨x,by simpa only [Set.mem_preimage,hi hx] using hy,rfl⟩
      · rintro _ ⟨x,hx,rfl⟩
        exact ⟨Set.mem_image_of_mem p (in_space hs hx),by
          simpa only [Set.mem_preimage,hi (in_space hs hx)]⟩
    rw [eq]
    exact h s hs


omit [FiniteDimensional ℝ E] in
lemma regular_of_offsets (K : Mesh E) (A : Set E) (ha : A.Finite)
    (h : ∀ n : ℕ, 0 < (n : ℝ) → ∃ L, Subdivision K L ∧
      ∀ s ∈ L.faces, ∃ b : E, ∀ q ∈ s, (n : ℝ) • (q-b) ∈ A) :
    ∃ T : Set (Finset E), T.Finite ∧ ∀ η : ℝ, 0 < η →
      ∃ (L : Mesh E) (r : ℝ), Subdivision K L ∧ 0 < r ∧ r < η ∧ Shapes L T r ∧ Fine L η := by
  obtain ⟨B,hB⟩ := (ha.image norm).bddAbove
  refine ⟨↑ha.toFinset.powerset,Finset.finite_toSet _,?_⟩
  intro η hη
  obtain ⟨n,hn⟩ := exists_nat_gt (max (1/η) (B/(η/2)))
  obtain ⟨h1,h2⟩ := max_lt_iff.mp hn
  have pos : 0 < (n : ℝ) := (one_div_pos.mpr hη).trans h1
  obtain ⟨L,hL,hface⟩ := h n pos
  refine ⟨L,(n : ℝ)⁻¹,hL,inv_pos.mpr pos,?_,?_,?_⟩
  · rw [inv_eq_one_div,div_lt_iff₀ pos]
    exact (div_lt_iff₀ hη).mp h1 |>.trans_eq (mul_comm _ _)
  · intro s hs
    obtain ⟨b,hb⟩ := hface s hs
    refine ⟨s.image (fun q => (n : ℝ) • (q-b)),Finset.mem_powerset.mpr ?_,b,?_⟩
    · intro z hz
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hz
      exact ha.mem_toFinset.mpr (hb q hq)
    · rw [Finset.image_image]
      simp [Function.comp_def,inv_smul_smul₀ pos.ne']
  · intro s hs x hx y hy
    obtain ⟨b,hb⟩ := hface s hs
    have sub : hull s ⊆ ball b (η/2) := by
      apply convexHull_min _ (convex_ball _ _)
      intro q hq
      have le : ‖(n : ℝ) • (q-b)‖ ≤ B := hB (Set.mem_image_of_mem norm (hb q hq))
      rw [norm_smul,Real.norm_of_nonneg pos.le] at le
      rw [mem_ball,dist_eq_norm]
      exact lt_of_mul_lt_mul_left (le.trans_lt ((div_lt_iff₀ (half_pos hη)).mp h2)) pos.le
    linarith [mem_ball.mp (sub hx),mem_ball.mp (sub hy),dist_triangle_right x y b]

theorem regular (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    RegularMeshes E := by
  intro K
  obtain ⟨I,inst,p,R,hi,hp,hface⟩ := coordinates K
  let P := p '' space K
  have hc : IsCompact P := (poly_space K).compact.image_of_continuousOn hp
  have hu : P ⊆ face Set.univ := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨s,hs,hxs⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨D,hd⟩ := hface s hs
    have h : p x ∈ face D := hd ▸ Set.mem_image_of_mem p hxs
    exact ⟨h.1,h.2.1,fun i e => False.elim (e (Set.mem_univ i))⟩
  obtain ⟨B,hB,hrep⟩ := representatives I
  obtain ⟨A,hA,hoff⟩ := offsets hB
  apply regular_of_offsets K (R '' A) (hA.image _)
  intro n hn
  have stableP : Stable (tests I n) P := by
    rintro _ ⟨x,hx,rfl⟩ y hy
    obtain ⟨s,hs,hxs⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨D,hd⟩ := hface s hs
    have h : p x ∈ face D := hd ▸ Set.mem_image_of_mem p hxs
    have e := stable hn D _ h y hy
    rw [← hd] at e
    exact Set.image_mono (in_space hs) e
  obtain ⟨J,hj,hres,hchain⟩ := mesh_of_reps P hc stableP
    (R := B) (fun x hx => hrep n hn x (hu hx).1 (hu hx).2.1)
  have hres' : ∀ s ∈ K.faces, Respects J (p '' hull s) := by
    intro s hs
    apply hres _ (Set.image_mono (in_space hs))
    obtain ⟨D,hd⟩ := hface s hs
    rw [hd]; exact stable hn D
  obtain ⟨L,hL,he⟩ := transport hi hj hres'
  refine ⟨L,hL,?_⟩
  rw [he]
  rintro _ ⟨s,hs,rfl⟩
  rcases s.eq_empty_or_nonempty with rfl|hne
  · exact ⟨0,by simp⟩
  obtain ⟨b,hb,ht⟩ := hchain s hs hne
  have sub : ∀ v ∈ s, v ∈ face Set.univ := by
    intro v hv
    apply hu
    rw [← hj]
    exact in_space hs (subset_convexHull ℝ _ hv)
  refine ⟨R b,?_⟩
  intro q hq
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨h1,h2,h3⟩ := ht v hv
  exact ⟨_,hoff n b v h1 h2 (sub b hb) (sub v hv) h3,by rw [map_smul,map_sub]⟩

end Grid

theorem localInterpolation : Specs.IndexGeometry.TOP08.LocalInterpolation.localInterpolation :=
  interpolation_of_regularMeshes Grid.regular



section Consequences
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
variable (h : Changes K L f p χ U C B V height ε)
include h

lemma Changes.endpoint :
    ∃ W : Set E, IsOpen W ∧ C ⊆ W ∧
      ∀ s ∈ L.faces, ∃ a : E →ᵃ[ℝ] F,
        Set.EqOn (fun x => f x + move f p χ 1 x) a (hull s ∩ W) := by
  obtain ⟨sub,_,_,_,_,⟨W,ho,hc,hw⟩,_,hp,_⟩ := h
  refine ⟨W,ho,hc,?_⟩
  intro s hs
  obtain ⟨a,ha⟩ := hp s hs
  refine ⟨a,?_⟩
  intro x hx
  have hxK : x ∈ space K := by rw [← sub.1]; exact in_space hs hx.1
  simp [move,hw (show x ∈ space K ∩ W from ⟨hxK,hx.2⟩),ha hx.1]

/-- Apply on the glued complex first. Both restrictions use literally the
same functions and the same refined faces on the intersection. -/
lemma Changes.restrict {A : Set E} (ha : Respects K A) :
    Changes (restrictMesh K A) (restrictMesh L A) f p χ U (C ∩ A) (B ∩ A) V height ε := by
  obtain ⟨sub,hb,aff,hc,bd,⟨W,ho,hw,eqw⟩,⟨D,hd,hi,eqd⟩,ap,vs,cont,sm⟩ := h
  have aK : space (restrictMesh K A) = A := ha
  have aL : space (restrictMesh L A) = A := ha.refine sub.2.2
  have inc : space (restrictMesh K A) ⊆ space K := aK.subset.trans ha.subset
  have res : ∀ Z, Respects L Z → Respects (restrictMesh L A) (Z ∩ A) := by
    intro Z hz
    apply Set.Subset.antisymm (Set.iUnion₂_subset fun _ h => h.2)
    rintro x ⟨hx,hx'⟩
    obtain ⟨s,hs,hxs⟩ := Set.mem_iUnion₂.mp
      (hz.symm ▸ hx : x ∈ ⋃ s ∈ part L Z, hull s)
    obtain ⟨u,hu,hxu⟩ := Set.mem_iUnion₂.mp
      (aL.symm ▸ hx' : x ∈ space (restrictMesh L A))
    have hv : hull (s ∩ u) ⊆ Z ∩ A := by
      rw [← L.meet _ hs.1 _ hu.1]
      exact Set.inter_subset_inter hs.2 hu.2
    refine Set.mem_iUnion₂.mpr ⟨s ∩ u,⟨⟨L.down hs.1 Finset.inter_subset_left,
      hv.trans Set.inter_subset_right⟩,hv⟩,?_⟩
    rw [← L.meet _ hs.1 _ hu.1]; exact ⟨hxs,hxu⟩
  refine ⟨sub_of_respects (aL.trans aK.symm) ?_,⟨res B hb.1,?_⟩,
    fun s hs => aff s hs.1,hc.mono inc,bd.mono_left inc,
    ⟨W,ho,Set.inter_subset_left.trans hw,eqw.mono (Set.inter_subset_inter inc Set.Subset.rfl)⟩,
    ⟨D ∩ A,hd.inter (aK ▸ (poly_space (restrictMesh K A)).compact),?_,?_⟩,
    fun s hs => ap s hs.1,fun s hs => vs s hs.1,
    cont.mono (Set.prod_mono Set.Subset.rfl inc),?_⟩
  · intro s hs
    have e := res _ (sub.2.2 s hs.1)
    rwa [Set.inter_eq_self_of_subset_left hs.2] at e
  · intro s hs hv
    exact Set.subset_inter (hb.2 s hs.1 (hv.trans Set.inter_subset_left)) hs.2
  · intro x hx
    exact ⟨aK.symm ▸ hx.2,(hi hx.1).2⟩
  · intro x hx
    exact eqd ⟨inc hx.1,fun e => hx.2 ⟨e,aK ▸ hx.1⟩⟩
  · intro t ht
    refine ⟨fun s hs => (sm t ht).1 s hs.1,?_⟩
    intro x hx
    have hxa : x ∈ A := aK ▸ hx.1
    simpa only [Set.mem_inter_iff,hxa,and_true] using (sm t ht).2 x ⟨inc hx.1,hx.2⟩

end Consequences
end IndexGeometry.TOP08.Interpolation
