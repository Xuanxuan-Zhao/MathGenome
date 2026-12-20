import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.SplittingLeaves
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.MaximalIntegralLeaves
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.CurvatureAlgebra
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.SmoothMetrics
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch07.PathIntegration

set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section

namespace Geo0702.Holonomy.SplittingLeaves

open Specs.Geo0702.Holonomy.SplittingLeaves
open SmoothManifolds (ModelKind differential)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.TangentData SmoothManifolds.BundleOperationsData
  SmoothManifolds.DistributionData SmoothManifolds.DistributionTests
  SmoothManifolds.FrobeniusData SmoothManifolds.LeafData
open P202.ConnectionData P202.MetricData P202.LeviCivitaData P202.TorsionMetricData
open P202.Geometry.ConnectionForms (covOn_global)
open Set Filter
open scoped Topology

universe u v

theorem parallel_involutive : ParallelInvolutive.{u} := by
  intro n k M _ S C E hC hE U hU X Y Z hX hY hZ hXE hYE p hp
  let B := canonicalCotangent S
  obtain ⟨X₀, hX₀⟩ := localField_extension (C := B) U hU X hX p hp
  obtain ⟨Y₀, hY₀⟩ := localField_extension (C := B) U hU Y hY p hp
  let X₁ : Field S := realizedField X₀
  let Y₁ : Field S := realizedField Y₀
  have hb := global_bracket_isLocal (C := B) univ originalBracket
    (P202.Geometry.TorsionAndMetric.originalBracket_rule (S := S))
    (originalField S X₁) (originalField S Y₁)
  have hz : Z p = (bracket X₁ Y₁).val p :=
    local_bracket_germ_value (C := B) U univ X Y Z X₁.val Y₁.val
      (bracket X₁ Y₁).val hZ hb p hp (mem_univ _) (hX₀.mono fun _ h => h.symm) (hY₀.mono fun _ h => h.symm)
  have hG : {q | q ∈ U ∧ X₁.val q = X q ∧ Y₁.val q = Y q} ∈ 𝓝 p := by
    filter_upwards [hU.mem_nhds hp, hX₀, hY₀] with q hq hx hy
    exact ⟨hq, hx, hy⟩
  obtain ⟨V, hVsub, hV, hpV⟩ := mem_nhds_iff.mp hG
  let Xv := restrictGlobalSection X₁ V hV
  let Yv := restrictGlobalSection Y₁ V hV
  have hx (q : V) : Xv.val q ∈ E.fiber q.val := by
    change X₁.val q.val ∈ E.fiber q.val
    rw [(hVsub q.property).2.1]
    exact hXE _ (hVsub q.property).1
  have hy (q : V) : Yv.val q ∈ E.fiber q.val := by
    change Y₁.val q.val ∈ E.fiber q.val
    rw [(hVsub q.property).2.2]
    exact hYE _ (hVsub q.property).1
  have hxy := hE V hV Xv Yv hy ⟨p, hpV⟩
  have hyx := hE V hV Yv Xv hx ⟨p, hpV⟩
  change covOn C V hV Xv Yv ⟨p, hpV⟩ ∈ E.fiber p at hxy
  change covOn C V hV Yv Xv ⟨p, hpV⟩ ∈ E.fiber p at hyx
  simp only [Xv, Yv, covOn_global] at hxy hyx
  change Z p ∈ E.fiber p
  rw [hz, P202.Geometry.CurvatureAlgebra.bracket_cov C hC]
  exact (E.fiber p).add_mem hxy ((E.fiber p).smul_mem (-1 : ℝ) hyx)

theorem riemannian_leaves : RiemannianLeaves.{u,v} := by
  intro n k M _ S C D g hD
  have ha := (Geo06.FrobeniusCoordinates.adapted_coordinates D).mp hD
  obtain ⟨A, hA, hp, hd, hleaf⟩ := Geo06.MaximalIntegralLeaves.global_leaves.{u,v} D ha
  refine ⟨ha, A, hA, hp, hd,
    Geo06.MaximalIntegralLeaves.maximal_leaf_sets.{u,v} D A hA, ?_⟩
  intro p
  letI := leafTopology A k p
  obtain ⟨T, hconn, _, hcharts, hinc, hfactor⟩ := hleaf p
  let f : leafSet A k p → M := Subtype.val
  have hs : IsSmoothMap T S f := hinc.1
  let i : SmoothImmersion T S f :=
    ⟨hs, differential T S f hs, SmoothManifolds.differential_spec T S f hs,
      fun x => SmoothManifolds.GlobalLeaves.differential_injective T S f hs hinc.2.1 x _
        (SmoothManifolds.differential_spec T S f hs x)⟩
  exact ⟨T, hconn, hcharts, hinc, hfactor,
    P202.Geometry.SmoothMetrics.pullbackMetric g f i, hs, fun _ _ _ => rfl⟩


section Paths

open SmoothManifolds.PathIntegration SmoothManifolds.GlobalLeaves


private theorem eq_of_piecewise_deriv_zero {a b x y : ℝ}
    (s : Subdivision a b) (F : ℝ → ℝ) (hxy : x ≤ y)
    (hx : a ≤ x) (hy : y ≤ b) (hF : ContinuousOn F (Icc x y))
    (hderiv : ∀ i < s.count, ∀ t ∈ Ioo x y ∩ Ioo (s.point i) (s.point (i+1)),
      HasDerivAt F 0 t) : F x = F y := by
  classical
  let cuts := ((Finset.range (s.count + 1)).image s.point).filter (· ∈ Icc x y)
  let points := insert x (insert y cuts)
  have hpoints (z : ℝ) (hz : z ∈ points) : z ∈ Icc x y := by
    simp only [points, Finset.mem_insert] at hz
    rcases hz with rfl | rfl | hz
    · exact ⟨le_rfl, hxy⟩
    · exact ⟨hxy, le_rfl⟩
    · exact (Finset.mem_filter.mp hz).2
  have hleft : x ∈ points := Finset.mem_insert_self _ _
  have hright : y ∈ points := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  let r := Subdivision.ofFinset points hleft hright hpoints
  have hstep (j : ℕ) (hj : j < r.count) : F (r.point j) = F (r.point (j+1)) := by
    have hlt := Subdivision.start_lt_end r hj
    have hl := Subdivision.point_mem r hj.le
    have hr := Subdivision.point_mem r (Nat.succ_le_of_lt hj)
    obtain ⟨i, hi, hil, hir⟩ := Subdivision.exists_piece_containing s hlt (hx.trans hl.1)
      (hr.2.trans hy) (by
        intro l hls hbad
        have hmem : s.point l ∈ points := by
          apply Finset.mem_insert_of_mem
          apply Finset.mem_insert_of_mem
          exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
            ⟨l, Finset.mem_range.mpr (Nat.lt_succ_of_le hls), rfl⟩,
            ⟨hl.1.trans hbad.1.le, hbad.2.le.trans hr.2⟩⟩
        exact Subdivision.ofFinset_avoids points hleft hright hpoints hj _ hmem hbad)
    have hz (t : ℝ) (ht : t ∈ Ioo (r.point j) (r.point (j+1))) : HasDerivAt F 0 t :=
      hderiv i hi t ⟨⟨hl.1.trans_lt ht.1, ht.2.trans_le hr.2⟩,
        hil.trans_lt ht.1, ht.2.trans_le hir⟩
    obtain ⟨t, ht, heq⟩ := exists_deriv_eq_slope F hlt
      (hF.mono (Icc_subset_Icc hl.1 hr.2)) (fun t ht => (hz t ht).differentiableAt.differentiableWithinAt)
    rw [(hz t ht).deriv] at heq
    exact (sub_eq_zero.mp ((div_eq_zero_iff.mp heq.symm).resolve_right (sub_ne_zero.mpr hlt.ne'))).symm
  have hAll (j : ℕ) (hj : j ≤ r.count) : F (r.point 0) = F (r.point j) := by
    induction j with
    | zero => rfl
    | succ j ih => exact (ih (by omega)).trans (hstep j (by omega))
  simpa only [r.first, r.last] using hAll r.count le_rfl

private theorem transverse_eqOn_interval {n k : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} {C : CotangentBundle S}
    (D : SmoothDistribution C k) {a b : ℝ} (γ : PiecewiseSmoothPath S a b)
    (hγ : IsTangentPath D γ) (e : ModelChart n .euclidean M)
    (he : e ∈ S.smoothStructure.val) (had : IsAdaptedChart D e he)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b)
    (hchart : ∀ t ∈ uIcc x y, IccExtend γ.ordered γ.toFun t ∈ e.source) :
    transverseCoordinates k (e (IccExtend γ.ordered γ.toFun x)).val =
      transverseCoordinates k (e (IccExtend γ.ordered γ.toFun y)).val := by
  let f := IccExtend γ.ordered γ.toFun
  obtain ⟨s, hs, htangent⟩ := hγ
  have hcont : Continuous f := continuous_IccExtend_iff.mpr γ.continuous
  funext j
  let idx : Fin n := ⟨k + j.val, by omega⟩
  let F : ℝ → ℝ := fun t => (e (f t)).val idx
  change F x = F y
  have hconst (l r : ℝ) (hl : a ≤ l) (hr : r ≤ b) (hlr : l ≤ r)
      (hsub : Icc l r ⊆ uIcc x y) : F l = F r := by
    apply eq_of_piecewise_deriv_zero s F hlr hl hr
    · exact (continuous_apply idx).comp_continuousOn
        (continuous_subtype_val.comp_continuousOn
          (e.continuousOn.comp hcont.continuousOn (fun t ht => hchart t (hsub ht))))
    · intro i hi t ht
      have hp : f t ∈ e.source := hchart t (hsub ⟨ht.1.1.le, ht.1.2.le⟩)
      have hb := Subdivision.start_lt_end s hi
      have hti : t ∈ Icc (s.point i) (s.point (i+1)) := ⟨ht.2.1.le, ht.2.2.le⟩
      have hnhds := mem_of_superset (Ioo_mem_nhds ht.2.1 ht.2.2) Ioo_subset_Icc_self
      have hdiff := curve_coordinates_contDiffWithinAt S f hb (hs i hi) hti e he hp
      have hdF : DifferentiableAt ℝ F t := by
        change DifferentiableAt ℝ ((fun v : Euclidean n => v idx) ∘ fun y => (e (f y)).val) t
        exact (differentiableAt_apply idx _).comp t
          ((hdiff.differentiableWithinAt (by norm_num)).differentiableAt hnhds)
      have hv := velocity_coordinates_within S f hb (hs i hi) hti C.tangent.fiberCoordinates e he hp idx
      have hside : SmoothManifolds.PathIntegrationData.sideAt (s.point i) (s.point (i+1)) t = .twoSided := by
        simp [SmoothManifolds.PathIntegrationData.sideAt, ht.2.1.ne', ht.2.2.ne]
      rw [hside, derivWithin_of_mem_nhds hnhds] at hv
      have hzero := (had (f t) hp _).mp (htangent i hi t ht.2)
      have hcoord := hzero idx (by change k ≤ k + j.val; omega)
      change C.tangent.fiberCoordinates.equiv e he (f t) hp (velocity S f .twoSided t) idx = deriv F t at hv
      have hz : deriv F t = 0 := hv.symm.trans hcoord
      simpa only [hz] using hdF.hasDerivAt
  rcases le_total x y with h | h
  · exact hconst x y hx.1 hy.2 h (by rw [uIcc_of_le h])
  · exact (hconst y x hy.1 hx.2 h (by rw [uIcc_comm, uIcc_of_le h])).symm


private theorem side_eventually_mem {l r t : ℝ} (hlt : l < r) (ht : t ∈ Icc l r) :
    ∀ᶠ h in 𝓝[curveParameterSet (sideAt l r t)] 0, t + h ∈ Icc l r := by
  rcases eq_or_lt_of_le ht.1 with rfl | hl
  · have hs : sideAt l r l = .forward := by simp [SmoothManifolds.PathIntegrationData.sideAt]
    rw [hs]
    have hev : ∀ᶠ h in 𝓝 (0 : ℝ), h < r - l :=
      gt_mem_nhds (sub_pos.mpr hlt)
    filter_upwards [self_mem_nhdsWithin, hev.filter_mono nhdsWithin_le_nhds] with h h₀ hh
    change 0 ≤ h at h₀
    exact ⟨by linarith, by linarith⟩
  · rcases eq_or_lt_of_le ht.2 with heq | hr
    · subst t
      have hs : sideAt l r r = .backward := by simp [SmoothManifolds.PathIntegrationData.sideAt, hl.ne']
      rw [hs]
      have hev : ∀ᶠ h in 𝓝 (0 : ℝ), l - r < h :=
        lt_mem_nhds (sub_neg.mpr hlt)
      filter_upwards [self_mem_nhdsWithin, hev.filter_mono nhdsWithin_le_nhds] with h h₀ hh
      change h ≤ 0 at h₀
      exact ⟨by linarith, by linarith⟩
    · have hs : sideAt l r t = .twoSided := by simp [SmoothManifolds.PathIntegrationData.sideAt, hl.ne', hr.ne]
      rw [hs]
      have hev : ∀ᶠ h : ℝ in 𝓝 0, h ∈ Ioo (l - t) (r - t) :=
        Ioo_mem_nhds (sub_neg.mpr hl) (sub_pos.mpr hr)
      filter_upwards [hev.filter_mono nhdsWithin_le_nhds] with h hh
      exact ⟨by linarith [hh.1], by linarith [hh.2]⟩

theorem tangent_path_lift : TangentPathLift.{u} := by
  intro n k M _ S C D A hA a b γ hγ p
  letI := leafTopology A k p
  intro T hcharts
  let f := IccExtend γ.ordered γ.toFun
  have hf : Continuous f := continuous_IccExtend_iff.mpr γ.continuous
  have hlocal (t : ℝ) (ht : t ∈ Icc a b) :
      ∃ e ∈ A, ∃ z : Euclidean (n-k),
        f t ∈ coordinateSlice e k z ∧
          ∀ᶠ y in 𝓝[Icc a b] t, f y ∈ coordinateSlice e k z := by
    obtain ⟨e, he, hte⟩ := hA.2.1 (f t)
    obtain ⟨heS, had, _⟩ := hA.2.2 e he
    obtain ⟨l, r, htr, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
      (hf.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hte))
    refine ⟨e, he, _, ⟨hte, rfl⟩, ?_⟩
    have hev : ∀ᶠ y in 𝓝 t, y ∈ Ioo l r := Ioo_mem_nhds htr.1 htr.2
    filter_upwards [self_mem_nhdsWithin, hev.filter_mono nhdsWithin_le_nhds] with y hy hyr
    exact ⟨hsub hyr, transverse_eqOn_interval D γ hγ e heS had hy ht
      (fun q hq => hsub ((show OrdConnected (Ioo l r) from inferInstance).uIcc_subset hyr htr hq))⟩
  have hsub (t : Icc a b) :
      ∃ e ∈ A, ∃ z : Euclidean (n-k), γ t ∈ coordinateSlice e k z ∧
        ∀ᶠ y in 𝓝 t, γ y ∈ coordinateSlice e k z := by
    obtain ⟨e, he, z, hte, hev⟩ := hlocal t.val t.property
    have hval : Tendsto (Subtype.val : Icc a b → ℝ) (𝓝 t) (𝓝[Icc a b] t.val) :=
      by rw [nhdsWithin_eq_map_subtype_coe t.property]; exact le_rfl
    refine ⟨e, he, z, ?_, ?_⟩
    · simpa only [f, IccExtend_val] using hte
    · simpa only [f, IccExtend_val] using hval.eventually hev
  have hrel (t : Icc a b) : ∀ᶠ y in 𝓝 t, SamePlaque A k (γ t) (γ y) := by
    obtain ⟨e, he, z, hte, hev⟩ := hsub t
    exact hev.mono fun _ hy => ⟨e, he, z, hte, hy⟩
  let Q := γ.toFun ⁻¹' leafSet A k p
  have hstable (t : Icc a b) : ∀ᶠ y in 𝓝 t, y ∈ Q ↔ t ∈ Q := by
    filter_upwards [hrel t] with y hy
    have hty := Relation.EqvGen.rel (γ t) (γ y) hy
    exact ⟨fun h => Relation.EqvGen.trans _ _ _ h (Relation.EqvGen.symm _ _ hty),
      fun h => Relation.EqvGen.trans _ _ _ h hty⟩
  have hopen : IsOpen Q := isOpen_iff_mem_nhds.mpr fun t ht =>
    (hstable t).mono fun _ h => h.mpr ht
  have hclosed : IsClosed Q := isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun t ht =>
    (hstable t).mono fun _ h hy => ht (h.mp hy))
  letI : ConnectedSpace (Icc a b) := Subtype.connectedSpace (isConnected_Icc γ.ordered)
  have hall : Q = univ := IsClopen.eq_univ ⟨hclosed, hopen⟩
    ⟨⟨a, left_mem_Icc.mpr γ.ordered⟩, Relation.EqvGen.refl p⟩
  have hmem (t : Icc a b) : γ t ∈ leafSet A k p := by
    change t ∈ Q
    rw [hall]
    exact mem_univ _
  let g : Icc a b → leafSet A k p := fun t => ⟨γ t, hmem t⟩
  have hg : Continuous g := by
    rw [continuous_def]
    intro V hV
    change @IsOpen _ ((plaqueTopology A k).induced Subtype.val) V at hV
    obtain ⟨W, hW, rfl⟩ := (@isOpen_induced_iff _ _ (plaqueTopology A k) _ _).mp hV
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    obtain ⟨e, he, z, hte, hev⟩ := hsub t
    have hW' := hW e he z
    obtain ⟨O, hO, hOeq⟩ := isOpen_induced_iff.mp hW'
    have htO : γ t ∈ O := by
      have hh : (⟨γ t, hte⟩ : coordinateSlice e k z) ∈ Subtype.val ⁻¹' W := ht
      rwa [← hOeq] at hh
    filter_upwards [hev, γ.continuous.continuousAt.preimage_mem_nhds (hO.mem_nhds htO)] with y hy hyO
    have hh : (⟨γ y, hy⟩ : coordinateSlice e k z) ∈ Subtype.val ⁻¹' O := hyO
    rwa [hOeq] at hh
  let G := IccExtend γ.ordered g
  have hG : Continuous G := continuous_IccExtend_iff.mpr hg
  obtain ⟨s, hs, _⟩ := hγ
  have hGpw : PiecewiseSmoothOn T G a b := by
    refine ⟨γ.ordered, hG.continuousOn, s, ?_⟩
    intro i hi
    let l := s.point i
    let r := s.point (i+1)
    have hlr : l < r := Subdivision.start_lt_end s hi
    have hsub_piece : Icc l r ⊆ Icc a b := Icc_subset_Icc
      (Subdivision.point_mem s hi.le).1 (Subdivision.point_mem s (Nat.succ_le_of_lt hi)).2
    refine ⟨hlr.le, hG.continuousOn, ?_⟩
    intro t ht _
    let side := sideAt l r t
    let hside := 𝓝[curveParameterSet side] (0 : ℝ)
    have hadd : ContinuousAt (fun h : ℝ => t+h) 0 :=
      (continuous_const.add continuous_id).continuousAt
    have hshift : Tendsto (fun h : ℝ => t+h) hside (𝓝[Icc a b] t) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa only [add_zero] using hadd.tendsto.mono_left nhdsWithin_le_nhds)
        ((side_eventually_mem hlr ht).mono fun _ hh => hsub_piece hh)
    refine ⟨by simp, (hG.comp (continuous_const.add continuous_id)).continuousWithinAt, ?_⟩
    intro d hd hdt
    obtain ⟨e, he, z, hte, hpl⟩ := hlocal t (hsub_piece ht)
    have hsub_leaf := plaque_subset_leaf A p e he z (f t) (G t).property hte
    obtain ⟨hk, c, hc, hcsrc, hcoord⟩ := hcharts e he z hsub_leaf
    have hct : G t ∈ c.source := by rw [hcsrc]; exact hte
    obtain ⟨heS, _, _⟩ := hA.2.2 e he
    obtain ⟨W, hW, h0W, F, hF, hrep⟩ := ((hs i hi).2.2 t ht hlr).2.2 e heS hte.1
    let L := longitudinalLinear hk
    let H : ℝ → Euclidean k := fun x => L (F x)
    have hH : ContDiffOn ℝ (⊤ : ℕ∞) H W := L.contDiff.comp_contDiffOn hF
    have hrepl : (fun h => (c (G (t+h))).val) =ᶠ[hside] H := by
      filter_upwards [hshift.eventually hpl, hrep] with h hh heq
      have hhc : G (t+h) ∈ c.source := by rw [hcsrc]; exact hh
      rw [hcoord _ hhc]
      change L (e (f (t+h))).val = L (F h)
      exact congrArg L heq
    have h0side : (0 : ℝ) ∈ curveParameterSet side := by
      cases side <;> simp [curveParameterSet]
    have hH0 : H 0 = (c (G t)).val := by
      simpa only [add_zero] using (hrepl.eq_of_nhdsWithin h0side).symm
    let V := SmoothManifolds.PlaqueOverlap.transitionDomain c d
    have htV : H 0 ∈ V := by
      rw [hH0]
      change SmoothManifolds.Frobenius.modelPoint (c (G t)).val ∈ (c.symm.trans d).source
      simpa [SmoothManifolds.Frobenius.modelPoint, OpenPartialHomeomorph.trans_source,
        c.map_source hct, c.left_inv hct] using hdt
    refine ⟨W ∩ H ⁻¹' V, hH.continuousOn.isOpen_inter_preimage hW
      (SmoothManifolds.PlaqueOverlap.transitionDomain_isOpen c d), ⟨h0W, htV⟩,
      SmoothManifolds.PlaqueOverlap.transitionMap c d ∘ H,
      (SmoothManifolds.PlaqueOverlap.transitionMap_contDiffOn c d hc hd).comp
        (hH.mono inter_subset_left) (fun _ hx => hx.2), ?_⟩
    filter_upwards [hrepl, hshift.eventually hpl] with h hh hp
    have hhc : G (t+h) ∈ c.source := by rw [hcsrc]; exact hp
    rw [Function.comp_apply, ← hh]
    simp [SmoothManifolds.PlaqueOverlap.transitionMap, SmoothManifolds.Frobenius.modelPoint,
      c.left_inv hhc]
  let η : PiecewiseSmoothPath T a b := ⟨γ.ordered, g, hGpw⟩
  refine ⟨η, fun _ => rfl, ?_⟩
  intro η' hη'
  apply PiecewiseSmoothPath.ext
  intro t
  exact Subtype.ext (hη' t)

end Paths

end Geo0702.Holonomy.SplittingLeaves
