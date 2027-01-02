import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.GaugeBundleAtlas
import MathGenome.Internal.FourierSobolev.P102.U4.SobolevSpace
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

noncomputable section
open MeasureTheory TopologicalSpace P102.U4 P102.Sobolev Set Filter Topology
open scoped NNReal ENNReal ContDiff Manifold
namespace IndexGeometry.GEO12.GaugeBundleAtlas
open Gauge GaugeSpaces
variable {M : Manifold} {r : ℕ} {G : StructureGroup r} {B : Principal M G}
variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

private theorem scalar (p : ℝ≥0∞) [Fact (1 ≤ p)] (V : Opens X)
    {S K : Set X} (ho : IsOpen S) (hk : IsCompact K) (hV : (V : Set X) ⊆ K)
    (hs : K ⊆ S) (f : X → ℂ) (hf : ContDiffOn ℝ ∞ f S) :
    ∃ w : P102.U4.Sobolev ℂ V 1 p, ∀ᵐ x ∂volume.restrict (V : Set X),
      sobolevUnderlying w x = f x ∧ ∀ i : I,
        sobolevDerivative w (firstIndex i) x = fderiv ℝ f x (coordinateVector 4 i) := by
  have incl := hV.trans hs
  have rep (g : X → ℂ) (hg : ContinuousOn g S) :
      ∃ u : DomainLp ℂ V p, regularDistribution V u = regularDistribution V g ∧
        ⇑u =ᵐ[volume.restrict (V : Set X)] g := by
    obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn (hg.mono hs)
    let : IsFiniteMeasure (volume.restrict (V : Set X)) :=
      isFiniteMeasure_restrict.mpr (lt_of_le_of_lt (measure_mono hV) hk.measure_lt_top).ne
    have h : MemLp g p (volume.restrict (V : Set X)) :=
      MemLp.of_bound ((hg.mono incl).aestronglyMeasurable V.isOpen.measurableSet) C
        ((ae_restrict_mem V.isOpen.measurableSet).mono fun x hx => hC x (hV hx))
    exact ⟨h.toLp g, (regular_injectivity 4 ℂ V _ _ (domainLp_locallyIntegrable V p _)
      ((hg.mono incl).locallyIntegrableOn V.isOpen.measurableSet)).mpr h.coeFn_toLp, h.coeFn_toLp⟩
  obtain ⟨u,hu,eu⟩ := rep f hf.continuousOn
  let D := fun (i : I) (x : X) => fderiv ℝ f x (coordinateVector 4 i)
  choose v hv ev using fun i : I => rep (D i)
    ((hf.fderiv_of_isOpen (m := 1) ho (by simp)).continuousOn.clm_apply continuousOn_const)
  have eq (i : I) : distributionPartial {i} (regularDistribution V u) =
      regularDistribution V (v i) := by
    rw [hu,hv]
    simpa only [multiPartial, Multiset.sort_singleton, partialWord, D] using
      derivative_classicalCompatibility 4 ℂ V {i} f ((hf.mono incl).of_le (by simp))
  have hu' : HasSobolevDerivatives V 1 p u := by
    intro α hα
    by_cases hz : α.card = 0
    · obtain rfl := Multiset.card_eq_zero.mp hz
      exact ⟨u, derivative_zero 4 ℂ V _⟩
    obtain ⟨i,rfl⟩ := Multiset.card_eq_one.mp (by omega : α.card = 1)
    exact ⟨v i, eq i⟩
  obtain ⟨w,hw⟩ := (Set.ext_iff.mp (sobolev_range V 1 p) u).mpr hu'
  refine ⟨w, ?_⟩
  filter_upwards [eu, ae_all_iff.mpr ev] with x hx he
  rw [hw]
  refine ⟨hx, fun i => ?_⟩
  rw [← sobolev_derivative_unique V 1 p w (firstIndex i) (v i) (by rw [hw]; exact eq i)]
  exact he i

private theorem centered (h : Closed M) (hd : M.dim = 4) (B : Principal M G) (x : M) :
    ∃ a : Patch B, x ∈ a.region := by
  let E := Fin M.dim → ℝ
  let e := extChartAt M.model x
  have hx : x ∈ e.source := mem_extChartAt_source x
  have hi : e x ∈ interior e.target := by
    apply ModelWithCorners.isInteriorPoint_iff.mp
    apply (M.model.isInteriorPoint_iff_not_isBoundaryPoint x).mpr
    intro hb
    have : x ∈ M.model.boundary M := hb
    rw [h.2] at this
    exact this
  let L : X ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq (by
    simp [X, Space, E, finrank_euclideanSpace, hd])
  let T := interior e.target ∩ e.symm ⁻¹' B.patch x
  have he : ContMDiffOn 𝓘(ℝ, E) M.model ∞ e.symm e.target :=
    contMDiffOn_extChartAt_symm x
  have ht : IsOpen T := (he.continuousOn.mono interior_subset).isOpen_inter_preimage
    isOpen_interior (B.opened x)
  have ht0 : e x ∈ T := ⟨hi, show e.symm (e x) ∈ B.patch x by rw [e.left_inv hx]; exact B.covers x⟩
  have hn : (fun z : X => L z + e x) ⁻¹' T ∈ 𝓝 0 :=
    (ht.preimage (L.continuous.add continuous_const)).mem_nhds (by
      change L 0 + e x ∈ T
      simpa using ht0)
  obtain ⟨s,hs,hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hn
  let f := fun z : X => L (s • z) + e x
  let g := fun y : E => s⁻¹ • L.symm (y - e x)
  have gf (z) : g (f z) = z := by simp [f,g,inv_smul_smul₀ hs.ne']
  have fg (y) : f (g y) = y := by simp [f,g,smul_inv_smul₀ hs.ne']
  have hf : ContDiff ℝ ∞ f := by unfold f; fun_prop
  have hg : ContDiff ℝ ∞ g := by unfold g; fun_prop
  let D := f ⁻¹' T
  have large : Metric.closedBall 0 1 ⊆ D := by
    intro z hz
    apply hball (a := s • z)
    rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hs]
    rw [Metric.mem_closedBall,dist_zero_right] at hz
    exact mul_le_of_le_one_right hs.le hz
  have ec : ContMDiffOn M.model 𝓘(ℝ,E) ∞ e e.source := by
    unfold e
    rw [extChartAt_source]
    exact contMDiffOn_extChartAt (I := M.model) (x := x) (n := ∞)
  let W := e.source ∩ e ⁻¹' T
  have map : MapsTo f D e.target := fun _ hz => interior_subset hz.1
  let a : Patch B := {
    frame := x
    param := e.symm ∘ f
    coord := g ∘ e
    D := D
    W := W
    openD := ht.preimage hf.continuous
    openW := ec.continuousOn.isOpen_inter_preimage (isOpen_extChartAt_source x) ht
    large := large
    sub := by
      rintro y ⟨hy,hy'⟩
      have hy'' : e.symm (e y) ∈ B.patch x := hy'.2
      rwa [e.left_inv hy] at hy''
    forward := by
      intro z hz
      refine ⟨e.map_target (map hz), ?_⟩
      change e (e.symm (f z)) ∈ T
      rwa [e.right_inv (map hz)]
    backward := by
      intro y hy
      change f (g (e y)) ∈ T
      rw [fg]
      exact hy.2
    left := by
      intro z hz
      change g (e (e.symm (f z))) = z
      rw [e.right_inv (map hz), gf]
    right := by
      intro y hy
      change e.symm (f (g (e y))) = y
      rw [fg, e.left_inv hy.1]
    smooth := he.comp hf.contDiffOn.contMDiffOn map
    inverse := hg.contMDiff.comp_contMDiffOn (ec.mono inter_subset_left) }
  refine ⟨a,0,Metric.mem_ball_self one_pos,?_⟩
  change e.symm (L (s • (0 : X)) + e x) = x
  simp [e.left_inv hx]

variable (a b : Patch B)

private theorem inside : (Ω : Set X) ⊆ a.D := Metric.ball_subset_closedBall.trans a.large

private theorem region_sub : a.region ⊆ a.W := (a.forward.mono_left (inside a)).image_subset

private theorem coord_mem {y : M} (hy : y ∈ a.region) : a.coord y ∈ Ω := by
  obtain ⟨z,hz,rfl⟩ := hy
  rwa [a.left (inside a hz)]

private theorem region_open : IsOpen a.region := by
  have eq : a.region = a.W ∩ a.coord ⁻¹' (Ω : Set X) := by
    ext y
    exact ⟨fun h => ⟨region_sub a h, coord_mem a h⟩,
      fun h => ⟨a.coord y, h.2, a.right h.1⟩⟩
  rw [eq]
  exact a.inverse.continuousOn.isOpen_inter_preimage a.openW Ω.isOpen

private theorem dom_open : IsOpen (domain a b) :=
  (b.smooth.continuousOn.mono (inside b)).isOpen_inter_preimage Ω.isOpen (region_open a)

private def changeMap := a.coord ∘ b.param

private theorem change_smooth : ContDiffOn ℝ ∞ (changeMap a b) (domain a b) :=
  (a.inverse.comp (b.smooth.mono (show domain a b ⊆ b.D from
    fun _ h => inside b h.1)) (fun _ h => region_sub a h.2)).contDiffOn

private theorem change_left : LeftInvOn (changeMap b a) (changeMap a b) (domain a b) := by
  intro x hx
  simp only [changeMap, Function.comp_apply, a.right (region_sub a hx.2), b.left (inside b hx.1)]

private theorem change_maps : MapsTo (changeMap a b) (domain a b) (domain b a) := by
  intro x hx
  refine ⟨coord_mem a hx.2, ?_⟩
  change a.param (a.coord (b.param x)) ∈ b.region
  rw [a.right (region_sub a hx.2)]
  exact ⟨x,hx.1,rfl⟩

private theorem frames : MapsTo b.param (domain a b) (B.patch a.frame ∩ B.patch b.frame) :=
  fun _ h => ⟨a.sub (region_sub a h.2), b.sub (b.forward (inside b h.1))⟩

private theorem piece (p : ℝ≥0∞) [Fact (1 ≤ p)] (x : X) (hx : x ∈ domain a b) :
    ∃ d : Overlap Ω p G, Represents a b d ∧ x ∈ d.V := by
  have hy := change_maps a b hx
  have loc {a b : Patch B} {x : X} (h : x ∈ domain a b) :=
    (((change_smooth a b).of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).contDiffAt
      ((dom_open a b).mem_nhds h)).exists_lipschitzOnWith
  obtain ⟨L,S,hS,l⟩ := loc hx
  obtain ⟨K,T,hT,k⟩ := loc hy
  have hn := (dom_open a b).mem_nhds hx
  have hp := ((change_smooth a b).continuousOn.continuousAt hn).preimage_mem_nhds hT
  obtain ⟨s,hs,hs'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem hn (inter_mem hS hp))
  let V : Opens X := ⟨Metric.ball x s, Metric.isOpen_ball⟩
  have sub : (V : Set X) ⊆ Metric.closedBall x s := Metric.ball_subset_closedBall
  have subD : (V : Set X) ⊆ domain a b := fun _ h => (hs' (sub h)).1
  let U : Opens X := ⟨domain b a ∩ changeMap b a ⁻¹' (V : Set X),
    (change_smooth b a).continuousOn.isOpen_inter_preimage (dom_open b a) V.isOpen⟩
  have subT : (U : Set X) ⊆ T := by
    intro y h
    have m : changeMap a b (changeMap b a y) ∈ T := (hs' (sub h.2)).2.2
    rwa [change_left b a h.1] at m
  let c : BiLipschitzChart U V L K := {
    toFun := changeMap a b
    invFun := changeMap b a
    mapsTo := fun z h => ⟨change_maps a b (subD h),
      show changeMap b a (changeMap a b z) ∈ V by rwa [change_left a b (subD h)]⟩
    inv_mapsTo := fun _ h => h.2
    left_inv := fun _ h => change_left a b (subD h)
    right_inv := fun _ h => change_left b a h.1
    lipschitz := l.mono fun _ h => (hs' (sub h)).2.1
    inv_lipschitz := k.mono subT }
  have smooth (u v : Fin r) : ContDiffOn ℝ ∞ (fun y => transition a b y u v) (domain a b) :=
    ((B.smooth a.frame b.frame u v).comp (b.smooth.mono
      (show domain a b ⊆ b.D from fun _ h => inside b h.1)) (frames a b)).contDiffOn
  choose t ht using fun u v => scalar p V (dom_open a b) (isCompact_closedBall x s)
    sub (fun _ h => (hs' h).1) _ (smooth u v)
  have he : ∀ᵐ y ∂volume.restrict (V : Set X), value t y = transition a b y ∧
      ∀ (i : I) u v, partialAt t i y u v =
        fderiv ℝ (fun z => transition a b z u v) y (coordinateVector 4 i) := by
    filter_upwards [ae_all_iff.mpr fun u => ae_all_iff.mpr (ht u)] with y h
    exact ⟨Matrix.ext fun u v => (h u v).1, fun i u v => (h u v).2 i⟩
  have hg : ∀ᵐ y ∂volume.restrict (V : Set X), value t y ∈ G.carrier := by
    filter_upwards [he, ae_restrict_mem V.isOpen.measurableSet] with y h h'
    rw [h.1]
    exact B.group _ _ _ (frames a b (subD h'))
  exact ⟨⟨U,V,fun _ h => h.1.1,fun _ h => (subD h).1,L,K,c,t,hg⟩,
    ⟨subD,fun _ _ => rfl,he⟩,Metric.mem_ball_self hs⟩

private theorem family (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ s : Set (Overlap Ω p G), s.Countable ∧ (∀ d ∈ s, Represents a b d) ∧
      ∀ x ∈ domain a b, ∃ d ∈ s, x ∈ d.V := by
  let J := {d : Overlap Ω p G // Represents a b d}
  have cov : domain a b ⊆ ⋃ d : J, (d.val.V : Set X) := by
    intro x hx
    obtain ⟨d,hd,hx'⟩ := piece a b p x hx
    exact mem_iUnion.mpr ⟨⟨d,hd⟩,hx'⟩
  obtain ⟨s,hs,hc⟩ := (HereditarilyLindelofSpace.isLindelof (domain a b)).elim_countable_subcover
    (fun d : J => (d.val.V : Set X)) (fun d => d.val.V.isOpen) cov
  refine ⟨Subtype.val '' s, hs.image _, ?_, ?_⟩
  · rintro _ ⟨d,_,rfl⟩
    exact d.property
  intro x hx
  obtain ⟨d,hd,hx'⟩ := mem_iUnion₂.mp (hc hx)
  exact ⟨d.val,mem_image_of_mem _ hd,hx'⟩

theorem exists_presentation : Specs.IndexGeometry.GEO12.GaugeBundleAtlas.existence := by
  classical
  intro M h hd r G B p inst _ _
  let : CompactSpace M := h.1
  have cov : (univ : Set M) ⊆ ⋃ a : Patch B, a.region :=
    fun x _ => mem_iUnion.mpr (centered h hd B x)
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover Patch.region region_open cov
  let e := Fintype.equivFin ↥s
  let A := fun i => (e.symm i).val
  choose pieces hc hv ho using fun i j => family (A i) (A j) p
  refine ⟨⟨_, A, fun i => region_open (A i), ?_, pieces, hc, hv, ho⟩⟩
  intro x
  obtain ⟨a,ha,hx⟩ := mem_iUnion₂.mp (hs (mem_univ x))
  refine ⟨e ⟨a,ha⟩, ?_⟩
  simpa only [A, Equiv.symm_apply_apply] using hx

end IndexGeometry.GEO12.GaugeBundleAtlas
