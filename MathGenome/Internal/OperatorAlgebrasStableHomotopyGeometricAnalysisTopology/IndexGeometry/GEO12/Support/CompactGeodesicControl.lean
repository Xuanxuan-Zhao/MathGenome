import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.CompactGeodesicControl
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp

open Set Metric
namespace IndexGeometry.GEO12.CompactGeodesicControl
open IndexGeometry.GEO12.SupportDistribution

/-- Stop at the first hit of the sphere, parametrizing either time direction by [0,1]. -/
private theorem short_curve {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f v : ℝ → E} {s D r : ℝ} (hr : 0 < r) (hsmall : |s| * D < r)
    (hd : ∀ t : ℝ, |t| ≤ |s| → HasDerivAt f (v t) t)
    (hv : ∀ t : ℝ, |t| ≤ |s| → dist (f t) (f 0) ≤ r → ‖v t‖ ≤ D) :
    dist (f s) (f 0) < r := by
  let F := fun u : ℝ => f (u * s)
  let d := fun u => dist (F u) (f 0)
  have ht : ∀ u ∈ Icc (0 : ℝ) 1, |u * s| ≤ |s| := by
    intro u hu
    rw [abs_mul, abs_of_nonneg hu.1]
    exact mul_le_of_le_one_left (abs_nonneg _) hu.2
  have hF : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt F (s • v (u*s)) u := by
    intro u hu
    have h : HasDerivAt (fun x : ℝ => x*s) s u := by
      simpa using (hasDerivAt_id' u).mul_const s
    exact (hd _ (ht u hu)).scomp u h
  have hc : ContinuousOn d (Icc 0 1) :=
    fun u hu => ((hF u hu).continuousAt.continuousWithinAt).dist (tendsto_const_nhds (x := f 0))
  have h0 : d 0 ≤ r := by simp [d, F, hr.le]
  by_contra! h
  have h1 : r ≤ d 1 := by simpa [d,F] using h
  obtain ⟨u,hu,he⟩ := intermediate_value_Icc zero_le_one hc ⟨h0,h1⟩
  let B := {x : Icc (0 : ℝ) 1 | d x = r}
  have hB : IsCompact B := (isClosed_eq (continuousOn_iff_continuous_domRestrict.mp hc)
    (continuous_const (y := r))).isCompact
  obtain ⟨x,hx,hmin⟩ := hB.exists_isLeast ⟨⟨u,hu⟩,he⟩
  have sub : Icc 0 x.val ⊆ Icc 0 (1 : ℝ) := Icc_subset_Icc_right x.property.2
  have bound : ∀ y ∈ Icc 0 x.val, d y ≤ r := by
    intro y hy
    by_contra! hy'
    obtain ⟨w,hw,hw'⟩ := intermediate_value_Icc hy.1
      (hc.mono (Icc_subset_Icc_right (sub hy).2)) ⟨h0,hy'.le⟩
    have hle : x.val ≤ w := hmin (show (⟨w,sub ⟨hw.1, hw.2.trans hy.2⟩⟩ : Icc (0:ℝ) 1) ∈ B from hw')
    exact hy'.ne (by rw [← le_antisymm hw.2 (hy.2.trans hle), hw'])
  have hb : ∀ y ∈ Icc 0 x.val, ‖s • v (y*s)‖ ≤ |s| * D := by
    intro y hy
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hv _ (ht _ (sub hy)) (bound _ hy)) (abs_nonneg _)
  have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun y hy => (hF y (sub hy)).hasDerivWithinAt) hb (convex_Icc _ _)
    (left_mem_Icc.mpr x.property.1) (right_mem_Icc.mpr x.property.1)
  have hx' : d x = r := hx
  have heq : ‖F x - F 0‖ = r := by simpa [d, F, dist_eq_norm] using hx'
  rw [heq, sub_zero, Real.norm_eq_abs, abs_of_nonneg x.property.1] at hm
  have hn := (norm_nonneg _).trans (hb 0 (left_mem_Icc.mpr x.property.1))
  exact hsmall.not_ge (hm.trans (mul_le_of_le_one_right hn x.property.2))

private theorem compact_buffer {X : Type} [MetricSpace X] [LocallyCompactSpace X]
    {T U : Set X} (hT : IsCompact T) (ho : IsOpen U) (htu : T ⊆ U) :
    ∃ (K : Set X) (r : ℝ), IsCompact K ∧ T ⊆ interior K ∧ K ⊆ U ∧ 0 < r ∧
      ∀ x ∈ T, ∀ y, dist y x ≤ r → y ∈ K := by
  obtain ⟨K,hK,hi,hu⟩ := exists_compact_between hT ho htu
  obtain ⟨r,hr,hsub⟩ := hT.exists_cthickening_subset_open isOpen_interior hi
  exact ⟨K,r,hK,hi,hu,hr,fun x hx y hy =>
    interior_subset (hsub (mem_cthickening_of_dist_le y x r T hx hy))⟩

theorem control : Specs.IndexGeometry.GEO12.CompactGeodesicControl.control := by
  intro m n U g hg P T hT hTU hcompact hgamma ok hflow
  obtain ⟨K,r,hK,hTK,hKU,hr,h₁⟩ := compact_buffer hT hg.1 hTU
  obtain ⟨S,q,hS,hKS,hSU,hq,h₂⟩ := compact_buffer hK hg.1 hKU
  obtain ⟨L,p,hL,_,hLU,hp,h₃⟩ := compact_buffer hS hg.1 hSU
  obtain ⟨η,hη,_,hsupp,_⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hK isOpen_interior hKS
  obtain ⟨b,hb,hP⟩ := hflow S hS hSU
  let B := {x : Domain m n × V n | x.1 ∈ L ∧ speed g x.1 x.2 = 1}
  have hB : IsCompact B := hcompact L hL hLU
  let acc := fun x : Domain m n × V n => (fun k =>
    -(∑ i, ∑ j, gamma g x.1 k i j * x.2 i * x.2 j) : V n)
  have hc : ContinuousOn acc B := by
    apply continuousOn_pi.mpr
    intro k
    apply ContinuousOn.neg
    apply continuousOn_finsetSum
    intro i _
    apply continuousOn_finsetSum
    intro j _
    exact (((hgamma k i j).comp continuous_fst.continuousOn
      (fun x hx => hLU hx.1)).mul ((continuous_apply i).comp continuous_snd).continuousOn).mul
        ((continuous_apply j).comp continuous_snd).continuousOn
  obtain ⟨D₀,hD₀⟩ := hB.exists_bound_of_continuousOn continuous_snd.continuousOn
  obtain ⟨A,hA⟩ := hB.exists_bound_of_continuousOn hc
  let D := max D₀ 1
  have hD : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let δ := min p (min q r)
  have hδ : 0 < δ := lt_min hp (lt_min hq hr)
  let a := min b (δ / D)
  have ha : 0 < a := lt_min hb (div_pos hδ hD)
  have move : ∀ z ∈ S, ∀ v, speed g z v = 1 → ∀ s : ℝ, |s| < a →
      dist (z.1,(P z v s).1) z ≤ δ := by
    intro z hz v hv s hs
    obtain ⟨hz0,ht⟩ := hP z hz v hv
    have htime : ∀ t : ℝ, |t| ≤ |s| → |t| < b :=
      fun _ h => h.trans_lt (lt_of_lt_of_le hs (min_le_left _ _))
    have aux : ∀ t : ℝ, dist (z.1,(P z v t).1) z =
        dist (P z v t).1 (P z v 0).1 := by
      intro t
      simp [Prod.dist_eq,hz0]
    rw [aux]
    apply le_of_lt
    apply short_curve (v := fun t => (P z v t).2) hδ
      ((lt_div_iff₀ hD).mp (lt_of_lt_of_le hs (min_le_right _ _)))
    · intro t ht'
      exact (hasFDerivAt_fst (𝕜 := ℝ) (p := P z v t)).comp_hasDerivAt t
        (ht t (htime t ht')).2.1.2
    · intro t ht' hd
      rw [← aux] at hd
      exact (hD₀ ((z.1,(P z v t).1),(P z v t).2)
        ⟨h₃ z hz _ (hd.trans (min_le_left _ _)), (ht t (htime t ht')).2.2⟩).trans
          (le_max_left _ _)
  have incl : K ⊆ S := hKS.trans interior_subset
  refine ⟨K,S,η,a,D,max A 0,hK,hS,hTK.trans interior_subset,incl,hSU,
    η.continuous,fun _ hz => hη hz,hsupp.trans interior_subset,ha,hD.le,le_max_right _ _,?_,?_⟩
  · intro z hz v hv s hs
    have hd := (move z hz v hv s hs).trans
      (show δ ≤ r from (min_le_right _ _).trans (min_le_right _ _))
    exact ⟨((hP z hz v hv).2 s (hs.trans_le (min_le_left _ _))).1,
      fun ht => h₁ z ht _ hd, fun ht => h₁ _ ht z (by rw [dist_comm]; exact hd)⟩
  · intro z hz v hv
    obtain ⟨h0,ht⟩ := hP z (incl hz) v hv
    refine ⟨h0,?_⟩
    intro s hs
    have hd := move z (incl hz) v hv s hs
    obtain ⟨_,hspray,hspeed⟩ := ht s (hs.trans_le (min_le_left _ _))
    have hx : ((z.1,(P z v s).1),(P z v s).2) ∈ B :=
      ⟨h₃ z (incl hz) _ (hd.trans (min_le_left _ _)),hspeed⟩
    exact ⟨hspray,h₂ z hz _ (hd.trans ((min_le_right _ _).trans (min_le_left _ _))),
      (hD₀ _ hx).trans (le_max_left _ _), (hA _ hx).trans (le_max_left _ _)⟩

end IndexGeometry.GEO12.CompactGeodesicControl
