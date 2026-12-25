import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_D01_03
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_D01_01
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_AnalyticInverse
import Batteries.Tactic.OpenPrivate

open Set
open scoped Topology

namespace JointGeometry.Nash

noncomputable section

open private graphSet graphSet_iff semialgebraic_inter semialgebraic_ball
  semialgebraic_linear_preimage semialgebraic_range firstBlock semialgebraic_cartesian
  embedded_open embedded_inter_open analyticMap_of_localExtension
  IsAnalyticMap.localExtension
  AnalyticGraphChart.project AnalyticGraphChart.lift AnalyticGraphChart.lift_analytic
  AnalyticGraphChart.lift_project AnalyticGraphChart.project_lift AnalyticGraphChart.param_project
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_D01_01

private theorem graph_restrict {n m : ℕ} {D M : Set (Euclidean n)} {P N : Set (Euclidean m)}
    {f : M → N} {g : D → P} (hDM : D ⊆ M) (hD : IsSemialgebraic D)
    (hf : HasSemialgebraicGraph f)
    (hg : ∀ x : D, (g x).val = (f ⟨x.val, hDM x.property⟩).val) :
    HasSemialgebraicGraph g := by
  apply (graphSet_iff g).mp
  suffices graphSet g = graphSet f ∩ firstBlock n m ⁻¹' D by
    rw [this]
    exact semialgebraic_inter ((graphSet_iff f).mpr hf)
      (semialgebraic_linear_preimage hD _)
  ext z
  constructor
  · rintro ⟨x, hx, hfx⟩
    refine ⟨⟨⟨x.val, hDM x.property⟩, hx, (hg x).symm.trans hfx⟩, ?_⟩
    change (EuclideanSpace.finAddEquivProd (n := n) (m := m) z).1 ∈ D
    rw [← hx]
    exact x.property
  · rintro ⟨⟨x, hx, hfx⟩, hz⟩
    let y : D := ⟨x.val, hx.symm ▸ hz⟩
    exact ⟨y, hx, (hg y).trans hfx⟩

private theorem nashOpenRestriction {n m : ℕ}
    {M : Set (Euclidean n)} {N : Set (Euclidean m)} {f : M → N}
    {U : Set (Euclidean n)} {V : Set (Euclidean m)}
    {g : (M ∩ U : Set (Euclidean n)) → (N ∩ V : Set (Euclidean m))}
    (hf : IsNashMap f) (hU : IsOpen U) (hV : IsOpen V) (hUs : IsSemialgebraic U)
    (hg : ∀ x, (g x).val = (f ⟨x.val, x.property.1⟩).val)
    (hsurj : Function.Surjective g) :
    IsNashMap g := by
  have hD := semialgebraic_inter hf.1.2 hUs
  have hP := graph_restrict inter_subset_left hD hf.2.2.2 hg
  have hr : (range fun x => (g x).val) = N ∩ V := by
    ext y
    exact ⟨fun ⟨x, hx⟩ => hx ▸ (g x).property, fun hy => by
      obtain ⟨x, hx⟩ := hsurj ⟨y, hy⟩
      exact ⟨x, congrArg Subtype.val hx⟩⟩
  have hM := embedded_inter_open hf.1.1 hU
  have hN := embedded_inter_open hf.2.1.1 hV
  refine ⟨⟨hM, hD⟩, ⟨hN, hr ▸ semialgebraic_range hP⟩,
    analyticMap_of_localExtension hM hN ?_, hP⟩
  intro x
  obtain ⟨O, F, ho, hx, hF, hEq⟩ := IsAnalyticMap.localExtension hf.2.2.1
    ⟨x.val, x.property.1⟩
  exact ⟨O, F, ho, hx, hF, fun y hy => (hEq ⟨y.val, y.property.1⟩ hy).trans (hg y).symm⟩

theorem nashInverse : Specs.GEO13_D01_03.NashInverse := by
  intro n m M N f x hf hdiff
  obtain ⟨d, k, e, l, c, b, W, h, A, hxc, _, hW, hxW, hh, hA, hWc, hmap⟩ := hdiff
  obtain ⟨i, hi, hxi, _, hiW, _, hiInv⟩ := JointGeometry.analyticInverse hW hxW hh hA
  -- Make the source semialgebraic by cutting inside the analytic inverse neighborhood.
  let O := c.ambient ∩ AnalyticGraphChart.project c ⁻¹' i.source
  have hO : IsOpen O :=
    c.isOpen_ambient.inter (i.open_source.preimage (AnalyticGraphChart.project c).continuous)
  obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.mp hO x.val ⟨hxc, hxi⟩
  let U := Metric.ball x.val r
  have hU : IsOpen U := Metric.isOpen_ball
  have hxU : x.val ∈ U := Metric.mem_ball_self hr
  let S := i.source ∩ AnalyticGraphChart.lift c ⁻¹' U
  have hSc : S ⊆ c.base := fun _ hz => hWc (hiW hz.1)
  have hcCont := ((AnalyticGraphChart.lift_analytic c).mono (hiW.trans hWc)).continuousOn
  have hS : IsOpen S := hcCont.isOpen_inter_preimage i.open_source hU
  let T := i '' S
  have hT : IsOpen T := i.isOpen_image_of_subset_source hS inter_subset_left
  have hTb : T ⊆ b.base := by
    rintro _ ⟨z, hz, rfl⟩
    rw [congrFun hi]
    exact (hmap ⟨z, hiW hz.1⟩).choose
  have hTi : T ⊆ i.target := by
    rintro _ ⟨z, hz, rfl⟩
    exact i.map_source hz.1
  have hiS : MapsTo i.symm T S := by
    rintro _ ⟨z, hz, rfl⟩
    rwa [i.left_inv hz.1]
  let V := b.ambient ∩ (AnalyticGraphChart.project b) ⁻¹' T
  have hV : IsOpen V := b.isOpen_ambient.inter (hT.preimage (AnalyticGraphChart.project b).continuous)
  let ec : (M ∩ U : Set (Euclidean n)) ≃ S :=
    { toFun := fun y => ⟨(AnalyticGraphChart.project c) y.val, (hrsub y.property.2).2, by
        change (AnalyticGraphChart.lift c) ((AnalyticGraphChart.project c) y.val) ∈ U
        rw [AnalyticGraphChart.lift_project c ⟨y.property.1, (hrsub y.property.2).1⟩]
        exact y.property.2⟩
      invFun := fun z => ⟨(AnalyticGraphChart.lift c) z.val, (c.param ⟨z.val, hSc z.property⟩).property, z.property.2⟩
      left_inv := fun y => Subtype.ext ((AnalyticGraphChart.lift_project c) ⟨y.property.1, (hrsub y.property.2).1⟩)
      right_inv := fun z => Subtype.ext ((AnalyticGraphChart.project_lift c) z.val) }
  let eb : (N ∩ V : Set (Euclidean m)) ≃ T :=
    { toFun := fun y => ⟨(AnalyticGraphChart.project b) y.val, y.property.2.2⟩
      invFun := fun w => ⟨(AnalyticGraphChart.lift b) w.val, (b.param ⟨w.val, hTb w.property⟩).property,
        b.param_mem_ambient ⟨w.val, hTb w.property⟩, by
          change (AnalyticGraphChart.project b) ((AnalyticGraphChart.lift b) w.val) ∈ T
          rw [AnalyticGraphChart.project_lift b]
          exact w.property⟩
      left_inv := fun y => Subtype.ext ((AnalyticGraphChart.lift_project b) ⟨y.property.1, y.property.2.1⟩)
      right_inv := fun w => Subtype.ext ((AnalyticGraphChart.project_lift b) w.val) }
  let ei : S ≃ T :=
    { toFun := fun z => ⟨i z.val, mem_image_of_mem _ z.property⟩
      invFun := fun w => ⟨i.symm w.val, hiS w.property⟩
      left_inv := fun z => Subtype.ext (i.left_inv z.property.1)
      right_inv := fun w => Subtype.ext (i.right_inv (hTi w.property)) }
  let E := (ec.trans ei).trans eb.symm
  have hEq (y : (M ∩ U : Set (Euclidean n))) :
      (E y).val = (f ⟨y.val, y.property.1⟩).val := by
    have hy := (hrsub y.property.2).1
    have hp : (AnalyticGraphChart.project c) y.val ∈ W := hiW (ec y).property.1
    obtain ⟨_, hEq⟩ := hmap ⟨(AnalyticGraphChart.project c) y.val, hp⟩
    have heq := congrArg Subtype.val hEq
    change (f (c.param ⟨(AnalyticGraphChart.project c) y.val, hWc hp⟩)).val = (AnalyticGraphChart.lift b) (h ((AnalyticGraphChart.project c) y.val)) at heq
    rw [(AnalyticGraphChart.param_project c) ⟨y.val, y.property.1⟩ hy] at heq
    change (AnalyticGraphChart.lift b) (i ((AnalyticGraphChart.project c) y.val)) = _
    rw [congrFun hi]
    exact heq.symm
  have hxV : (f x).val ∈ V := hEq ⟨x.val, x.property, hxU⟩ ▸ (E ⟨x.val, x.property, hxU⟩).property.2
  have heN := nashOpenRestriction hf hU hV (semialgebraic_ball _ hr) hEq E.surjective
  have heA : IsAnalyticMap E.symm :=
    analyticMap_of_localExtension heN.2.1.1 heN.1.1 (by
      intro y
      refine ⟨V, AnalyticGraphChart.lift c ∘ (i.symm ∘ AnalyticGraphChart.project b), hV, y.property.2, ?_, fun _ _ => rfl⟩
      intro z hz
      have hcoord : AnalyticAt ℝ (i.symm ∘ AnalyticGraphChart.project b) z :=
        (hiInv _ (hTi hz.2)).comp ((AnalyticGraphChart.project b).analyticAt z)
      exact AnalyticAt.comp (AnalyticGraphChart.lift_analytic c _ (hSc (hiS hz.2))) hcoord)
  exact ⟨U, V, hU, hV, hxU, hxV, E, ⟨heN, nashInverses E heN heA⟩, hEq⟩

theorem nashImplicit : Specs.GEO13_D01_03.NashImplicit := by
  intro p q U F a b B hU hab hNash hzero hB
  let E := EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := p) (m := q)
  let D := E ⁻¹' U
  let f : D → (univ : Set (Euclidean q)) := fun z => ⟨F (E z.val), mem_univ _⟩
  change IsNashMap f at hNash
  have hD : IsOpen D := hU.preimage E.continuous
  have hFa : AnalyticOnNhd ℝ (fun z => F (E z)) D := by
    intro z hz
    obtain ⟨O, H, hO, hzO, hH, hEq⟩ := IsAnalyticMap.localExtension hNash.2.2.1 ⟨z, hz⟩
    apply (hH z hzO).congr
    filter_upwards [(hO.inter hD).mem_nhds ⟨hzO, hz⟩] with w hw
    exact hEq ⟨w, hw.2⟩ hw.1
  have hF : AnalyticOnNhd ℝ F U := by
    intro z hz
    have hd : E.symm z ∈ D := by
      change E (E.symm z) ∈ U
      rwa [E.apply_symm_apply]
    have h := (hFa _ hd).comp (E.symm.toContinuousLinearMap.analyticAt z)
    simpa only [ContinuousLinearEquiv.coe_coe, Function.comp_def,
      ContinuousLinearEquiv.apply_symm_apply] using h
  obtain ⟨V₀, W₀, g₀, hV₀, hW₀, ha₀, hb₀, hprod, hga, hg₀, _, hzeros⟩ :=
    JointGeometry.analyticImplicit hU hab hF hzero hB
  obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.mp hW₀ b hb₀
  let W := Metric.ball b r
  have hW : IsOpen W := Metric.isOpen_ball
  have hb : b ∈ W := Metric.mem_ball_self hr
  have hVW : IsOpen (V₀ ∩ g₀ ⁻¹' W) :=
    hg₀.continuousOn.isOpen_inter_preimage hV₀ hW
  have haVW : a ∈ V₀ ∩ g₀ ⁻¹' W := ⟨ha₀, by simpa only [mem_preimage, hga] using hb⟩
  obtain ⟨s, hs, hssub⟩ := Metric.isOpen_iff.mp hVW a haVW
  let V := Metric.ball a s
  have hV : IsOpen V := Metric.isOpen_ball
  have ha : a ∈ V := Metric.mem_ball_self hs
  have hVs := semialgebraic_ball a hs
  have hWs := semialgebraic_ball b hr
  have hsub : V ×ˢ W ⊆ U := fun _ h => hprod ⟨(hssub h.1).1, hrsub h.2⟩
  let g : V → W := fun x => ⟨g₀ x.val, (hssub x.property).2⟩
  have hzeroOn (x : V) (y : W) : F (x.val, y.val) = 0 ↔ y = g x := by
    rw [hzeros _ (hssub x.property).1 _ (hrsub y.property)]
    exact ⟨fun hy => Subtype.ext hy, fun hy => congrArg Subtype.val hy⟩
  refine ⟨V, W, g, hV, hW, hVs, hWs, ha, hb, hsub, ?_, Subtype.ext hga, hzeroOn⟩
  have hVe := embedded_open hV
  have hWe := embedded_open hW
  refine ⟨⟨hVe, hVs⟩, ⟨hWe, hWs⟩,
    analyticMap_of_localExtension hVe hWe
      (fun x => ⟨V₀, g₀, hV₀, (hssub x.property).1, hg₀, fun _ _ => rfl⟩), ?_⟩
  -- Slice the graph of F at output zero, on the chosen product of balls.
  let L : Euclidean (p + q) →L[ℝ] Euclidean ((p + q) + q) :=
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := p + q) (m := q)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inl ℝ (Euclidean (p + q)) (Euclidean q))
  apply (graphSet_iff g).mp
  suffices graphSet g = cartesian V W ∩ L ⁻¹' graphSet f by
    rw [this]
    exact semialgebraic_inter (semialgebraic_cartesian hVs hWs)
      (semialgebraic_linear_preimage ((graphSet_iff f).mpr hNash.2.2.2) L)
  ext z
  have hL : EuclideanSpace.finAddEquivProd (L z) = (z, (0 : Euclidean q)) := by
    change EuclideanSpace.finAddEquivProd (EuclideanSpace.finAddEquivProd.symm _) = _
    exact ContinuousLinearEquiv.apply_symm_apply _ _
  change (∃ x : V, x.val = (E z).1 ∧ (g x).val = (E z).2) ↔
    E z ∈ V ×ˢ W ∧ ∃ w : D, w.val = (EuclideanSpace.finAddEquivProd (L z)).1 ∧
      (f w).val = (EuclideanSpace.finAddEquivProd (L z)).2
  rw [hL]
  constructor
  · rintro ⟨x, hx, hgx⟩
    have hxy : E z ∈ V ×ˢ W := ⟨hx ▸ x.property, hgx ▸ (g x).property⟩
    refine ⟨hxy, ⟨z, hsub hxy⟩, rfl, ?_⟩
    have h := (hzeroOn x (g x)).mpr rfl
    change F (E z) = 0
    rwa [← Prod.eta (E z), ← hx, ← hgx]
  · rintro ⟨hxy, w, hw, hf⟩
    let x : V := ⟨(E z).1, hxy.1⟩
    let y : W := ⟨(E z).2, hxy.2⟩
    have hz : F (x.val, y.val) = 0 := by
      change F (E w.val) = 0 at hf
      simpa only [hw, Prod.eta] using hf
    exact ⟨x, rfl, congrArg Subtype.val ((hzeroOn x y).mp hz).symm⟩

end

end JointGeometry.Nash
