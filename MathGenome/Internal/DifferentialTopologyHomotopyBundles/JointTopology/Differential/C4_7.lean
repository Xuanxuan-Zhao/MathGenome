import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.C4_7
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DSurfaceJets
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DSurfaceCurve
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C4_1
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C4_4
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C4_6

namespace JointTopology.GenericSurface
noncomputable section
open SmoothManifolds JetAtlas SurfaceGerm SurfaceGerm.SurfaceCurve Filter Topology
open DJetAtlas JetTest JetFamily DJetTest Set MeasureTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
universe u v
variable {α β : ModelKind} {M : Type u} {N : Type v}
  [TopologicalSpace M] [TopologicalSpace N] {S : Manifold 2 α M} {T : Manifold 2 β N}

abbrev J := SurfaceJets.J
abbrev B := Base 2 1
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

def hits (G : P × B → J) (s : Set J) :=
  (coord P ∘ Prod.fst) '' {z | Local G z ∧ Function.Surjective (fderiv ℝ G z) ∧ G z ∈ s}

/-- In the joint submersion domain the parameter projection of a hit has measure zero.
A regular slice would map a two-dimensional space onto the normal space. -/
theorem null_hits (G : P × B → J) (s : Set J) {k : ℕ} (hk : 2 < k)
    (hc : ∀ w ∈ s, RankJets.CodimAt s w k) : volume (hits G s) = 0 := by
  let := finite_second P
  apply Ch04.SardVanishingLayer.image_null_of_locally_image_null
  rintro z ⟨hG,hA,hz⟩
  obtain ⟨V,_,_,_,hv,g,hg,hs,he⟩ := hc _ hz
  have hl : Local g (G z) := hg
  have hd : Function.Surjective (fderiv ℝ (g ∘ G) z) := by
    rw [fderiv_comp _ (hl.atPoint.differentiableAt (by simp)) (hG.atPoint.differentiableAt (by simp))]
    exact hs.comp hA
  obtain ⟨N,hn,hn'⟩ := slice_null (hl.compose hG) (he.self_of_nhds.mp hz) hd
  obtain ⟨U,hu,ho,hm⟩ := mem_nhds_iff.mp (hn'.and (hG.atPoint.continuousAt.eventually he))
  refine ⟨U,ho,hm,measure_mono_null ?_ hn⟩
  rintro _ ⟨y,⟨⟨_,_,hy⟩,hy'⟩,rfl⟩
  by_contra h
  have ht := ((hu hy').1 ((hu hy').2.mp hy) h).2
  have hle := LinearMap.finrank_le_finrank_of_surjective
    (f := (fderiv ℝ (fun b => (g ∘ G) (y.1,b)) y.2).toLinearMap) ht
  have hb : Module.finrank ℝ B = 2 := by simp [B,Base,ModelData.Euclidean,Module.finrank_pi_fintype]
  exact hk.not_ge (hv ▸ hb ▸ hle)

theorem null_bad (G : P × B → J) : volume (hits G SurfaceJets.goodᶜ) = 0 := by
  let Z : Set J := {p | RankJets.rank (SurfaceJets.first p) = 0}
  have h0 := null_hits G Z (k := 4) (by decide) SurfaceJets.zeroLaw
  have h1 : volume (⋃ m, ⋃ l, hits G (SurfaceJets.bad m l)) = 0 :=
    measure_iUnion_null fun m => measure_iUnion_null fun l =>
      null_hits G _ (k := 3) (by decide) (SurfaceJets.badLaw m l)
  apply measure_mono_null _ (measure_union_null h0 h1)
  rintro _ ⟨z,⟨h,h',hn⟩,rfl⟩
  by_cases hz : RankJets.rank (SurfaceJets.first (G z)) = 0
  · exact Or.inl ⟨z,⟨h,h',hz⟩,rfl⟩
  obtain ⟨m,hm⟩ := SurfaceJets.existsMinor _ hz
  obtain ⟨l,hl⟩ := not_forall.mp (mt (SurfaceJets.minorLaw.2 m _ hm).2.mpr hn)
  exact Or.inr (mem_iUnion₂.mpr ⟨m,l,z,⟨h,h',not_not.mp hl⟩,rfl⟩)

def allowed (f : SmoothMaps S T) (x : M) :=
  ∃ (i : Index S T) (p : J), HasJetCoordinates i.1.val i.2.val (jetExtension 3 f x) p ∧
    p ∈ SurfaceJets.good

def jetMaps (S : Manifold 2 α M) (T : Manifold 2 β N) : Set (SmoothMaps S T) :=
  {f | ∀ x, allowed f x}

theorem allowed_iff (hS : IsBoundaryless S) (hT : IsBoundaryless T)
    {f : SmoothMaps S T} {x : M} (i : Index S T) {p : J}
    (hp : HasJetCoordinates i.1.val i.2.val (jetExtension 3 f x) p) :
    allowed f x ↔ p ∈ SurfaceJets.good := by
  constructor
  · rintro ⟨j,q,hq,h⟩
    exact (SurfaceJets.invariantLaw hS hT _ j i _ _ hq hp).mp h
  exact fun h => ⟨i,p,hp,h⟩

theorem jetOpen [CompactSpace M] (hS : IsBoundaryless S) (hT : IsBoundaryless T) :
    @IsOpen _ (smoothTopology S T) (jetMaps S T) := by
  let := smoothTopology S T
  apply isOpen_iff_mem_nhds.mpr
  intro f hf
  suffices ∀ᶠ t in 𝓝 f, ∀ y ∈ (univ : Set M), allowed t y from
    this.mono fun _ ht y => ht y trivial
  apply tube (P := allowed) isCompact_univ
  intro x _
  obtain ⟨⟨c,d⟩,hc,hd⟩ := base_cover S T x (f.val x)
  have hv : Valid c d (f,x) := ⟨hc,hd⟩
  have eq (z : SmoothMaps S T × M) (hz : Valid c d z) :=
    allowed_iff hS hT (f := z.1) (x := z.2) (c,d)
      (pack_graph (r := 3) hS c d ⟨_,z.1.property z.2⟩ hz.1 hz.2 (rep_ok hz))
  filter_upwards [valid_near hv,(pack_cont hv 3).eventually
    ((show IsOpen SurfaceJets.good from SurfaceJets.openLaw).eventually_mem ((eq _ hv).mp (hf x)))]
    with z hz hg using (eq _ hz).mpr hg

/-- Use the full family for one point over the compact source. Each local expression
avoids all the bad arrays outside a null set of parameters. Second countability
then gives a single null set for the entire family. -/
theorem jetDense [CompactSpace M] (hS : IsBoundaryless S) (hT : IsBoundaryless T) :
    @Dense _ (smoothTopology S T) (jetMaps S T) := by
  obtain ⟨t,_,_,_,_,_,e,_,he,_⟩ := atlasLaw S T hS hT 3
  apply approx_dense
  intro f
  obtain ⟨P,_,_,_,F,δ,U,ht,_,hu,ho⟩ := DJetFamily.full hS hT (q := 1) (by decide) 3 f
    univ isCompact_univ (fun _ _ => Function.injective_of_subsingleton _)
  refine ⟨P,_,_,F,δ,ht,?_⟩
  let := S.topologicalManifold.secondCountable
  let := finite_second P
  let A : Set (P × (Fin 1 → M)) := {z | z.1 ∈ Metric.ball 0 δ ∧ ¬ allowed (F z.1) (z.2 0)}
  let bad := (coord P ∘ Prod.fst) '' A
  have hb : volume bad = 0 := by
    apply Ch04.SardVanishingLayer.image_null_of_locally_image_null
    rintro ⟨p,x⟩ ⟨hp,_⟩
    obtain ⟨i,G,hG,hs,eg⟩ := joint (F := F) hS (show Compatible e from he)
      (ht.2.2.1 p hp) ((ho x (hu trivial)).2 p hp)
    let L : Space 2 2 3 1 →L[ℝ] J := ContinuousLinearMap.proj 0
    have hl : Function.Surjective L := fun v => ⟨fun _ => v,rfl⟩
    obtain ⟨hg,ha⟩ := linear_post (W := J) (H := G) L hl hG hs
    let I := fun z : P × (Fin 1 → M) => (z.1,base i z.2)
    have hi : ContinuousAt I (p,x) := continuousAt_fst.prodMk
      ((base_cont (show Compatible e from he) eg.self_of_nhds.1).comp continuousAt_snd)
    have ev := hi.eventually (hg.eventually.and
      ((hg.atPoint.continuousAt_fderiv (by simp)).eventually (onto_near ha)))
    obtain ⟨W,hw,hw',ha'⟩ := mem_nhds_iff.mp (eg.and ev)
    refine ⟨W,hw',ha',measure_mono_null ?_ (null_bad (L ∘ G))⟩
    rintro _ ⟨z,⟨⟨_,hn⟩,hz⟩,rfl⟩
    obtain ⟨⟨hm,hq⟩,hl',hs'⟩ := hw hz
    refine ⟨I z,⟨hl',hs',fun h => hn ⟨i 0,_,?_,h⟩⟩,rfl⟩
    exact ((he (i 0)).2.2 _ _).mpr ⟨hm 0 trivial,congrFun hq 0⟩
  by_contra! h
  have hm : bad ∈ 𝓝 (coord P 0) := by
    change bad ∈ 𝓝 ((coord P).toHomeomorph 0)
    rw [← (coord P).toHomeomorph.map_nhds_eq 0]
    apply mem_map.mpr
    filter_upwards [h,Metric.ball_mem_nhds (0:P) ht.1] with p hn hp
    obtain ⟨x,hx⟩ := not_forall.mp (show ¬ ∀ x, allowed (F p) x from hn)
    exact ⟨(p,fun _ => x),⟨hp,hx⟩,rfl⟩
  exact (volume.measure_pos_of_mem_nhds hm).ne' hb

local notation "D" => fderiv ℝ
open ContDiff
open private changeD from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DSurfaceCurve

theorem near_comp {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f : X → Y} {g : Y → Z} {x : X} (hg : SmoothNear g (f x)) (hf : SmoothNear f x) :
    SmoothNear (g ∘ f) x := by
  filter_upwards [hf,hf.self_of_nhds.continuousAt.eventually hg] with y hy hz using hz.comp y hy

theorem smoothPlane {G : E → E} {x : E} (h : Local G x) :
    SmoothNear (planeMap G) (pair x) := by
  have hg : SmoothNear G x := h.eventually.mono fun _ hy => hy.atPoint
  apply near_comp (f := pair.symm) (g := pair ∘ G)
  · rw [pair.symm_apply_apply]
    exact near_comp (g := pair) (Eventually.of_forall fun _ => pair.contDiff.contDiffAt) hg
  exact Eventually.of_forall fun _ => pair.symm.contDiff.contDiffAt

section
variable {f g h a b : Plane → Plane} {x y z : Plane}

theorem change_comp (h₁ : LocalChange a x y) (h₂ : LocalChange b y z) :
    LocalChange (b ∘ a) x z := by
  obtain ⟨rfl,ha,u,hu,hl,hr⟩ := h₁
  obtain ⟨rfl,hb,v,hv,hm,hn⟩ := h₂
  have eq := hm.self_of_nhds
  refine ⟨rfl,near_comp hb ha,u ∘ v,near_comp (by rw [eq]; exact hu) hv,?_,?_⟩
  · filter_upwards [hl,ha.self_of_nhds.continuousAt.eventually hm] with p hp hq
    simp only [Function.comp_apply,hq,hp]
  · have ht := hv.self_of_nhds.continuousAt.tendsto
    rw [eq] at ht
    filter_upwards [hn,ht.eventually hr] with p hp hq
    simp only [Function.comp_apply,hq,hp]

theorem rl_trans (_hf : SmoothNear f x) (h₁ : RightLeft f x g y) (h₂ : RightLeft g y h z) :
    RightLeft f x h z := by
  obtain ⟨a,b,ha,hb,he⟩ := h₁
  obtain ⟨c,d,hc,hd,hk⟩ := h₂
  refine ⟨_,_,change_comp ha hc,change_comp hb hd,?_⟩
  have ht := ha.2.1.self_of_nhds.continuousAt.tendsto
  rw [ha.1] at ht
  filter_upwards [he,ht.eventually hk] with p hp hq
  simp only [Function.comp_apply,hp,hq]

theorem rl_symm (hf : SmoothNear f x) (h₁ : RightLeft f x g y) : RightLeft g y f x := by
  obtain ⟨a,b,⟨rfl,ha,u,hu,hl,hr⟩,hb,he⟩ := h₁
  obtain ⟨eb,hb,v,hv,hm,hn⟩ := hb
  have ev : v (g (a x)) = f x := by rw [← eb]; exact hm.self_of_nhds
  refine ⟨u,v,⟨hl.self_of_nhds,hu,a,ha,hr,hl⟩,⟨ev,hv,b,hb,hn,hm⟩,?_⟩
  have ht := hu.self_of_nhds.continuousAt.tendsto
  rw [hl.self_of_nhds] at ht
  filter_upwards [hr,ht.eventually he,ht.eventually (hf.self_of_nhds.continuousAt.eventually hm)]
    with p hp hq hr'
  rw [hp] at hq
  rw [← hq,hr']

theorem derivPlane {G : E → E} {p : E} (h : Local G p) (v : Plane) :
    D (planeMap G) (pair p) v = pair (D G p (pair.symm v)) := by
  have hd := (pair.hasFDerivAt.comp p (SurfaceJets.hasD h))
  have he := (show HasFDerivAt (pair ∘ G) _ (pair.symm (pair p)) from by rw [pair.symm_apply_apply]; exact hd).comp (pair p) pair.symm.hasFDerivAt
  rw [show D (planeMap G) (pair p) = _ from he.fderiv]
  rfl

theorem planeChange {G : E → E} {p q : E} (h : Local G p) (he : G p = q)
    (hs : Function.Surjective (D G p)) : LocalChange (planeMap G) (pair p) (pair q) := by
  have ht : Function.Surjective (D (planeMap G) (pair p)) := by
    intro v
    obtain ⟨w,hw⟩ := hs (pair.symm v)
    exact ⟨pair w,by rw [derivPlane h,pair.symm_apply_apply,hw,pair.apply_symm_apply]⟩
  let A := (LinearEquiv.ofBijective (D (planeMap G) (pair p)).toLinearMap
    ⟨LinearMap.injective_iff_surjective.mpr ht,ht⟩).toContinuousLinearEquiv
  have hd := ((smoothPlane h).self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  have hc := localChange_of_deriv (A := A) (smoothPlane h) hd
  simpa only [planeMap,Function.comp_apply,pair.symm_apply_apply,he] using hc
end

variable {f : SmoothMaps S T} {x : M} {c c' : Chart S} {d d' : Chart T} {G H : E → E}

/-- Two coordinate expressions of the same map differ by smooth local changes. -/
theorem chartEquiv (hS : IsBoundaryless S) (hT : IsBoundaryless T)
    (hg : InCharts f x c d G) (hh : InCharts f x c' d' H) :
    RightLeft (planeMap G) (pos c x) (planeMap H) (pos c' x) := by
  obtain ⟨A,hA⟩ := transition c c' hg.1 hh.1
  obtain ⟨L,hL⟩ := transition d d' hg.2.1 hh.2.1
  have ha := planeChange (unpack hA).1 (unpack hA).2.eq_of_nhds
    (SurfaceJets.ontoChange hS c' c hh.1 hg.1 hA)
  have hb := planeChange (unpack hL).1 (unpack hL).2.eq_of_nhds
    (SurfaceJets.ontoChange hT d' d hh.2.1 hg.2.1 hL)
  refine ⟨_,planeMap L,ha,?_,?_⟩
  · simp only [pos,planeMap,Function.comp_apply,pair.symm_apply_apply,
      (unpack hg.2.2).2.eq_of_nhds,(unpack hh.2.2).2.eq_of_nhds]
    exact hb
  · unfold pos
    change ∀ᶠ y in 𝓝 (pair.toHomeomorph (c.val x).val), planeMap L (planeMap G y) = planeMap H (planeMap A y)
    rw [← pair.toHomeomorph.map_nhds_eq,← coord_nhds hS c hg.1]
    apply eventually_map.mpr
    apply eventually_map.mpr
    filter_upwards [(unpack hg.2.2).2,(unpack hh.2.2).2,(unpack hA).2,
      (f.property x).1.eventually (unpack hL).2] with y hy hz hu hv
    simp only [planeMap,Function.comp_apply,ContinuousLinearEquiv.coe_toHomeomorph,
      pair.symm_apply_apply,hy,hu,hz,hv,id_eq]

theorem cusp_iff (hS : IsBoundaryless S) (hT : IsBoundaryless T)
    (hg : InCharts f x c d G) : x ∈ cusps f ↔ IsCusp (planeMap G) (pos c x) := by
  constructor
  · rintro ⟨c',d',H,hh,h⟩
    exact rl_trans (smoothPlane (unpack hg.2.2).1) (chartEquiv hS hT hg hh) h
  exact fun h => ⟨c,d,G,hg,h⟩

theorem singular_iff (hS : IsBoundaryless S) (hT : IsBoundaryless T)
    (hf : f ∈ maps S T) (hg : InCharts f x c d G) :
    x ∈ singular f ↔ RankOne (planeMap G) (pos c x) := by
  constructor
  · rintro ⟨c',d',H,hh,h⟩
    have hs := smoothPlane (unpack hg.2.2).1
    apply (localResult _ _ hs (hf _ _ _ _ hg)).2.1.mp
    have he := chartEquiv hS hT hg hh
    exact ((hf _ _ _ _ hh).resolve_left h).imp (fun h => rl_trans hs he h) (fun h => rl_trans hs he h)
  rintro ⟨_,v,hv,hk⟩
  exact ⟨c,d,G,hg,fun hi => hv (hi (by rw [hk,map_zero]))⟩

theorem nearbyCharts (hg : InCharts f x c d G) :
    ∀ᶠ y in 𝓝 x, InCharts f y c d G :=
  (c.val.open_source.eventually_mem hg.1).and
    (((f.property x).1.eventually (d.val.open_source.eventually_mem hg.2.1)).and
      (nearby hg.1 hg.2.2))

theorem posCont (hx : x ∈ c.val.source) : ContinuousAt (pos c) x :=
  pair.continuous.continuousAt.comp (continuous_subtype_val.continuousAt.comp (c.val.continuousAt hx))

theorem charts_exist (f : SmoothMaps S T) (x : M) : ∃ c d G, InCharts f x c d G := by
  obtain ⟨⟨c,d⟩,hc,hd⟩ := base_cover S T x (f.val x)
  obtain ⟨G,hG⟩ := extension (x := x) ⟨f.val,f.property x⟩ c d hc hd
  exact ⟨c,d,G,hc,hd,hG⟩

theorem conclusion (eq : ∀ {α β : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N] (S : Manifold 2 α M) (T : Manifold 2 β N),
    IsBoundaryless S → IsBoundaryless T → maps S T = jetMaps S T) : statement.{u,v} := by
  intro α β M N _ _ _ S T hS hT
  let := smoothTopology S T
  refine ⟨by rw [eq S T hS hT]; exact jetOpen hS hT,
    by rw [eq S T hS hT]; exact jetDense hS hT,?_⟩
  intro f hf
  have hc := globalResult (cusps f) (by
    intro x
    obtain ⟨c,d,G,hg⟩ := charts_exist f x
    refine ⟨pos c,planeMap G,posCont hg.1,smoothPlane (unpack hg.2.2).1,hf _ _ _ _ hg,?_⟩
    filter_upwards [nearbyCharts hg] with y hy
    exact ⟨fun h => chart_inj hy.1 hg.1 (pair.injective h),cusp_iff hS hT hy⟩)
  refine ⟨hc.2.2 inferInstance,hc.2.1,?_⟩
  intro x c d G hg
  have hr := singular_iff hS hT hf hg
  obtain ⟨_,he,hl⟩ := localResult _ _ (smoothPlane (unpack hg.2.2).1) (hf _ _ _ _ hg)
  refine ⟨cusp_iff hS hT hg,hr,?_,fun h => (hl (he.mp (.inl h))).2.2.2.2.2.2.1 h,
    fun h => (hl (he.mp (.inr h))).2.2.2.2.2.2.2 h⟩
  intro hx
  obtain ⟨_,_,hj,⟨a,ha,ea⟩,_⟩ := hl (hr.mp hx)
  refine ⟨a,ha,?_⟩
  filter_upwards [nearbyCharts hg,(posCont hg.1).eventually hj] with y hy hz
  rw [ea]
  exact (singular_iff hS hT hf hy).trans hz

section
open SurfaceJets
def liftMap (g : Plane → Plane) : E → E := pair.symm ∘ g ∘ pair
variable {g h : Plane → Plane} {p q : Plane}

theorem liftLocal (hg : SmoothNear g p) : Local (liftMap g) (pair.symm p) := by
  obtain ⟨U,hu,ho,hp⟩ := mem_nhds_iff.mp hg
  have hl : Local g (pair (pair.symm p)) := by
    rw [pair.apply_symm_apply]
    exact ⟨U,ho,hp,fun y hy => (show ContDiffAt ℝ ∞ g y from hu hy).contDiffWithinAt⟩
  exact Local.compose (g := pair.symm) (local_of_smooth pair.symm.contDiff)
    (hl.compose (local_of_smooth pair.contDiff))

theorem liftDeriv (hg : SmoothNear g p) (v : E) :
    D (liftMap g) (pair.symm p) v = pair.symm (D g p (pair v)) := by
  have hd : DifferentiableAt ℝ g (pair (pair.symm p)) := by
    rw [pair.apply_symm_apply]
    exact hg.self_of_nhds.differentiableAt (by simp)
  change D ((pair.symm ∘ g) ∘ pair) (pair.symm p) v = _
  rw [fderiv_comp _ (pair.symm.differentiableAt.comp _ hd) pair.differentiableAt,
    fderiv_comp _ pair.symm.differentiableAt hd,pair.apply_symm_apply,pair.fderiv,pair.symm.fderiv]
  rfl

theorem liftOnto (ha : LocalChange g p q) : Function.Surjective (D (liftMap g) (pair.symm p)) := by
  obtain ⟨u,_,_,_,hu⟩ := changeD ha
  intro v
  refine ⟨pair.symm (D u (g p) (pair v)),?_⟩
  rw [liftDeriv ha.2.1,pair.apply_symm_apply,hu.self_of_nhds.2.2.2,pair.symm_apply_apply]

theorem fails_congr {F H : E → E} {z : E} (e : F =ᶠ[𝓝 z] H) :
    Fails F z ↔ Fails H z := by
  unfold Fails
  rw [e.fderiv_eq,e.fderiv.fderiv_eq,e.fderiv.fderiv.fderiv_eq]

theorem fails_back (hg : SmoothNear g p) (hh : SmoothNear h q)
    (r : RightLeft g p h q) (hf : Fails (liftMap h) (pair.symm q)) :
    Fails (liftMap g) (pair.symm p) := by
  obtain ⟨a,b,ha,hb,he⟩ := r
  obtain ⟨u,hu,_,_,hm⟩ := changeD hb
  have ea : liftMap a (pair.symm p) = pair.symm q := by simp [liftMap,ha.1]
  have eb : (liftMap h ∘ liftMap a) (pair.symm p) = pair.symm (h q) := by
    rw [Function.comp_apply,ea]; simp [liftMap]
  have hl := liftLocal ha.2.1
  have hk : Local (liftMap h) (liftMap a (pair.symm p)) := by rw [ea]; exact liftLocal hh
  have hn := preFails hl hk (liftOnto ha) (by rw [ea]; exact hf)
  have ht := pair.continuous.continuousAt (x := pair.symm p) |>.tendsto
  rw [pair.apply_symm_apply] at ht
  apply (fails_congr (H := liftMap u ∘ (liftMap h ∘ liftMap a)) ?_).mpr
  · exact postFails (hk.compose hl) (by rw [eb]; exact liftLocal hu) hn
  filter_upwards [ht.eventually he,ht.eventually (hg.self_of_nhds.continuousAt.eventually hm)]
    with y hy hz
  simp only [liftMap,Function.comp_apply,pair.apply_symm_apply,← hy,hz.1]

theorem fails_iff (hg : SmoothNear g p) (hh : SmoothNear h q) (r : RightLeft g p h q) :
    Fails (liftMap g) (pair.symm p) ↔ Fails (liftMap h) (pair.symm q) :=
  ⟨fails_back hh hg (rl_symm hg r),fails_back hg hh r⟩
end

section
open Cusp SurfaceJets
open private xeq yeq from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DCuspDivision
def ex := pair.symm (1,0)
def ey := pair.symm (0,1)

theorem graphSmooth {g : Scalar} (hg : SmoothNear g 0) : SmoothNear (GraphMap g) 0 :=
  hg.mono fun _ h => contDiffAt_fst.prodMk h

theorem graphD {g : Scalar} {p : Plane} (hg : SmoothNear g p) (v : E) :
    pair (D (liftMap (GraphMap g)) (pair.symm p) v) = ((pair v).1,D g p (pair v)) := by
  have h : SmoothNear (GraphMap g) p := hg.mono fun _ h => contDiffAt_fst.prodMk h
  have hd : HasFDerivAt (GraphMap g) _ p :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.prodMk
      (hg.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  rw [liftDeriv h,pair.apply_symm_apply,hd.fderiv]
  rfl

theorem nextD {F : E → E} {g : Scalar} {p : Plane} (hg : SmoothNear g p)
    (hf : DifferentiableAt ℝ F (pair.symm p))
    (he : ∀ᶠ x in 𝓝 p, pair (F (pair.symm x)) = (0,g x)) (v : E) :
    pair (D F (pair.symm p) v) = (0,D g p (pair v)) := by
  have hd := pair.hasFDerivAt.comp p (hf.hasFDerivAt.comp p pair.symm.hasFDerivAt)
  have hl := (hasFDerivAt_const (𝕜 := ℝ) (0:ℝ) p).prodMk
    (hg.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  have eq := hd.unique (hl.congr_of_eventuallyEq he)
  have ev := DFunLike.congr_fun eq (pair v)
  simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
    pair.symm_apply_apply,ContinuousLinearMap.prod_apply,zero_apply] using ev

/-- Evaluate the intrinsic second and third derivative obstruction in graph coordinates.
The first component is linear, so the acceleration correction vanishes. -/
theorem graphFails {g : Scalar} (hg : SmoothNear g 0) (hy : Y g 0 = 0) :
    Fails (liftMap (GraphMap g)) (pair.symm 0) ↔ ¬ OK (Y (Y g) 0) (X (Y g) 0) (Y (Y (Y g)) 0) := by
  let F := liftMap (GraphMap g)
  let z := pair.symm 0
  have hf : Local F z := liftLocal (graphSmooth hg)
  have ve : pair ex = (1,0) := pair.apply_symm_apply _
  have vk : pair ey = (0,1) := pair.apply_symm_apply _
  have h1 : ∀ᶠ x in 𝓝 (0:Plane), pair (D F (pair.symm x) ey) = (0,Y g x) := by
    filter_upwards [hg.eventually_nhds] with x hx
    rw [graphD hx,vk,yeq hx.self_of_nhds]
  have h2 : ∀ᶠ x in 𝓝 (0:Plane), ∀ v, pair (D (D F) (pair.symm x) v ey) =
      (0,D (Y g) x (pair v)) := by
    filter_upwards [h1.eventually_nhds,hg.eventually_nhds] with x hx ho v
    have hh : Local F (pair.symm x) := liftLocal (ho.mono fun _ h => contDiffAt_fst.prodMk h)
    have hd := (hasDD hh).clm_apply (hasFDerivAt_const (𝕜 := ℝ) ey (pair.symm x))
    have ht := nextD (F := fun w => D F w ey) (smoothY ho) hd.differentiableAt hx v
    rw [hd.fderiv] at ht
    simpa using ht
  have hyy : ∀ᶠ x in 𝓝 (0:Plane), pair (D (D F) (pair.symm x) ey ey) = (0,Y (Y g) x) := by
    filter_upwards [h2,smoothY hg] with x hx hs
    rw [hx,vk,yeq hs]
  have hxy : pair (D (D F) z ey ex) = (0,X (Y g) 0) := by
    rw [(hf.atPoint.isSymmSndFDerivAt (by simp)).eq ey ex,h2.self_of_nhds,ve,
      xeq (smoothY hg).self_of_nhds]
  have hyyy : pair (D (D (D F)) z ey ey ey) = (0,Y (Y (Y g)) 0) := by
    have hc := hasFDerivAt_const (𝕜 := ℝ) ey z
    have hd := ((hasDDD hf).clm_apply hc).clm_apply hc
    have ht := nextD (F := fun w => D (D F) w ey ey) (smoothY (smoothY hg)) hd.differentiableAt hyy ey
    rw [hd.fderiv,vk,← yeq (smoothY (smoothY hg)).self_of_nhds] at ht
    simpa using ht
  let A := (LinearMap.fst ℝ ℝ ℝ).comp pair.toLinearEquiv.toLinearMap
  let R := (LinearMap.snd ℝ ℝ ℝ).comp pair.toLinearEquiv.toLinearMap
  let t := D g 0 (1,0)
  let N := R - t • A
  have hd : pair (D F z ex) = (1,t) := by rw [graphD hg,ve]
  have hk : ey ≠ 0 := by intro e; simp [e] at vk; exact zero_ne_one (α := ℝ) (congrArg Prod.snd vk)
  have he : D F z ex ≠ 0 := by intro e; simp [e] at hd; exact zero_ne_one (α := ℝ) (congrArg Prod.fst hd)
  have hl : D F z ey = 0 := pair.injective (by rw [h1.self_of_nhds,hy,map_zero]; rfl)
  have span (v : E) : ∃ r s : ℝ, v = r • ex + s • ey := by
    refine ⟨(pair v).1,(pair v).2,pair.injective ?_⟩
    simp [ve,vk]
  have hn (v : E) : N v = 0 ↔ A v • D F z ex = v := by
    change (pair v).2 - t * (pair v).1 = 0 ↔ (pair v).1 • D F z ex = v
    rw [← pair.injective.eq_iff (a := (pair v).1 • D F z ex) (b := v),map_smul,hd]
    rw [sub_eq_zero]
    simp [Prod.ext_iff,mul_comm,eq_comm]
  have na (v : E) : N (D F z v) = 0 := by
    obtain ⟨r,s,rfl⟩ := span v
    rw [map_add,map_smul,map_smul,hl,smul_zero,add_zero,map_smul,(hn _).mpr
      (show A (D F z ex) • D F z ex = D F z ex by
        change (pair (D F z ex)).1 • _ = _
        rw [hd]; simp),smul_zero]
  have H := frameFails ex ey N A hk he hl span hn na
  have n (v : E) : N v = (pair v).2 - t * (pair v).1 := rfl
  have a (v : E) : A v = (pair v).1 := rfl
  rw [n,n,n,a,hxy,hyyy,hyy.self_of_nhds] at H
  simpa only [mul_zero,sub_zero,zero_mul] using H

theorem foldPass : ¬ Fails (liftMap (fun z => (z.1,z.2 ^ 2))) (pair.symm 0) := by
  let g : Scalar := fun z => z.2 ^ 2
  have hg : SmoothNear g 0 := Eventually.of_forall fun z => by unfold g; fun_prop
  have hy : Y g = fun z => 2 * z.2 := by
    funext z
    simp [Y,g]
  have hyy : Y (Y g) 0 = 2 := by
    rw [hy]
    simp [Y]
  exact fun hf => (graphFails hg (by rw [hy]; simp)).mp hf (.inl (by rw [hyy]; norm_num))

theorem cuspPass : ¬ Fails (liftMap (GraphMap Cusp.model)) (pair.symm 0) := by
  have hg : SmoothNear Cusp.model 0 :=
    Eventually.of_forall fun z => by unfold Cusp.model; fun_prop
  have hy : Y Cusp.model = fun p => p.1 + 3 * p.2 ^ 2 := by
    funext p
    simpa [Y,Cusp.model,Pi.pow_def,Pi.add_def] using
      (((hasDerivAt_id' p.2).const_mul p.1).add ((hasDerivAt_id' p.2).pow 3)).deriv
  have hxy : X (Y Cusp.model) 0 = 1 := by
    rw [hy]
    simp [X]
  have hyy : Y (Y Cusp.model) = fun z => 6 * z.2 := by
    rw [hy]
    funext z
    have h := ((((hasDerivAt_id' z.2).pow 2).const_mul (3:ℝ)).const_add z.1).deriv
    change deriv (fun t => z.1 + 3 * t ^ 2) z.2 = _
    convert h using 1
    ring
  have hyyy : Y (Y (Y Cusp.model)) 0 = 6 := by
    rw [hyy]
    simp [Y]
  exact fun hf => (graphFails hg (by rw [hy]; simp)).mp hf
    (.inr ⟨by rw [hxy]; norm_num,by rw [hyyy]; norm_num⟩)

theorem normalPass {g : Plane → Plane} {p : Plane} (hg : SmoothNear g p)
    (h : IsFold g p ∨ IsCusp g p) : ¬ Fails (liftMap g) (pair.symm p) := by
  rcases h with h | h
  · exact mt ((fails_iff hg (Eventually.of_forall fun z => by fun_prop)
      (show RightLeft g p (fun z => (z.1,z.2 ^ 2)) 0 from h)).mp) foldPass
  · exact mt ((fails_iff hg (graphSmooth (g := Cusp.model)
      (Eventually.of_forall fun z => by unfold Cusp.model; fun_prop))
      (show RightLeft g p (GraphMap Cusp.model) 0 from h)).mp) cuspPass

theorem normal_of_pass {g : Plane → Plane} {p : Plane} (hg : SmoothNear g p)
    (hr : RankOne g p) (h : ¬ Fails (liftMap g) (pair.symm p)) : IsFold g p ∨ IsCusp g p := by
  obtain ⟨u,hu,h0,he,hy⟩ := DGerms.reduction _ _ hg hr
  have hy' : Y u 0 = 0 := (yeq hu.self_of_nhds).trans hy
  have hn := mt (fails_iff hg (graphSmooth hu) he).mpr h
  have ok := not_not.mp (mt (graphFails hu hy').mpr hn)
  by_cases hz : Y (Y u) 0 = 0
  · obtain ⟨hx,ht⟩ := ok.resolve_left (not_not.mpr hz)
    exact Or.inr (rl_trans hg he (cuspNormalForm u h0 ⟨hu,hy',hz,hx,ht⟩))
  have eq : Y u =ᶠ[𝓝 0] fun z => D u z (0,1) := hu.mono fun _ hw => yeq hw
  rw [yeq (smoothY hu).self_of_nhds,eq.fderiv_eq] at hz
  exact Or.inl (rl_trans hg he (foldNormalForm u hu h0 hy hz))
end

section
open SurfaceJets
variable {p : J} {z : E}

theorem lin_eq (h : SurfaceJets.Represents p G z) :
    lin p = (D G z).toLinearMap := by
  have eq (j : Fin 2) : lin p (axis j) = D G z (axis j) := by
    funext i
    rw [col,one h]
  apply LinearMap.ext
  intro v
  rw [axisSplit v 0,map_add,map_add,map_smul,map_smul,map_smul,map_smul,eq,eq]
  rfl

theorem rank_of_kernel (h : SurfaceJets.Represents p G z) (m : Minor) (hm : p ∈ patch m)
    {v : E} (hv : v ≠ 0) (hk : D G z v = 0) : RankJets.rank (first p) = 1 := by
  have hr := nonzeroRank m p hm
  have hn : LinearMap.ker (lin p) ≠ ⊥ := by
    intro he
    apply hv
    apply (LinearMap.ker_eq_bot.mp he)
    rw [map_zero,lin_eq h]
    exact hk
  have hi := Submodule.one_le_finrank_iff.mpr hn
  have hd := (lin p).finrank_range_add_finrank_ker
  rw [show Module.finrank ℝ E = 2 by simp [E,ModelData.Euclidean]] at hd
  change Module.finrank ℝ (LinearMap.range (lin p)) ≠ 0 at hr
  change Module.finrank ℝ (LinearMap.range (lin p)) = 1
  omega

/-- In nonzero rank the obstruction is exactly failure of the array tests.
A nontrivial kernel forces rank one, where the minor calculation applies. -/
theorem passes (h : SurfaceJets.Represents p G z) (hg : Local G z) :
    p ∈ good ↔ D G z ≠ 0 ∧ ¬ Fails G z := by
  constructor
  · rintro ⟨m,hm,hp⟩
    constructor
    · intro he
      have hn : D G z (axis m.2) m.1 ≠ 0 := by rw [one h]; exact hm
      exact hn (by rw [he]; rfl)
    intro hf
    have ⟨v,hv,hk,_⟩ := hf
    exact (bridge h hg m hm (rank_of_kernel h m hm hv hk)).mp hf hp
  rintro ⟨hn,hf⟩
  have hr : RankJets.rank (first p) ≠ 0 := by
    intro he
    have hl : LinearMap.range (lin p) = ⊥ := Submodule.finrank_eq_zero.mp he
    rw [lin_eq h,LinearMap.range_eq_bot] at hl
    exact hn (ContinuousLinearMap.ext fun v => DFunLike.congr_fun hl v)
  obtain ⟨m,hm⟩ := existsMinor p hr
  refine ⟨m,hm,fun l e => ?_⟩
  have h1 := (rankTest m p hm).mpr (congrArg Prod.fst e)
  exact hf ((bridge h hg m hm h1).mpr fun ht => ht l e)

theorem planePass (hg : Local G z) :
    SurfaceCurve.Good (planeMap G) (pair z) ↔ D G z ≠ 0 ∧ ¬ Fails G z := by
  have hs := smoothPlane hg
  have eq : liftMap (planeMap G) = G := by
    funext v
    simp [liftMap,planeMap]
  have hz : D (planeMap G) (pair z) = 0 ↔ D G z = 0 := by
    constructor
    · intro he
      apply ContinuousLinearMap.ext
      intro v
      have hv := derivPlane hg (pair v)
      rw [he,pair.symm_apply_apply,zero_apply] at hv
      exact pair.injective (by rw [← hv,zero_apply,map_zero])
    intro he
    exact ContinuousLinearMap.ext fun v => by rw [derivPlane hg,he,zero_apply,map_zero,zero_apply]
  constructor
  · rintro (hi | h)
    · have hin : Function.Injective (D G z) := by
        intro u v he
        exact pair.injective (hi (by
          rw [derivPlane hg,derivPlane hg,pair.symm_apply_apply,pair.symm_apply_apply,he]))
      refine ⟨fun e => ?_,?_⟩
      · have he := hin (a₁ := (1:E)) (a₂ := 0) (by rw [e]; rfl)
        exact one_ne_zero he
      rintro ⟨v,hv,hk,_⟩
      exact hv (hin (by rw [hk,map_zero]))
    have hr := (localResult _ _ hs (Or.inr h)).2.1.mp h
    have hf := normalPass hs h
    rw [eq,pair.symm_apply_apply] at hf
    exact ⟨mt hz.mpr hr.1,hf⟩
  rintro ⟨hn,hf⟩
  by_cases hi : Function.Injective (D (planeMap G) (pair z))
  · exact Or.inl hi
  right
  apply normal_of_pass hs
  · refine ⟨mt hz.mp hn,?_⟩
    unfold Function.Injective at hi
    push Not at hi
    obtain ⟨u,v,he,hne⟩ := hi
    exact ⟨u-v,sub_ne_zero.mpr hne,by rw [map_sub,he,sub_self]⟩
  rwa [eq,pair.symm_apply_apply]

/-- Comparison with the actual map germ in any chart pair. -/
theorem good_iff (hS : IsBoundaryless S) (hT : IsBoundaryless T) (hc : InCharts f x c d G) :
    SurfaceCurve.Good (planeMap G) (pos c x) ↔ allowed f x := by
  have hg := (unpack hc.2.2).1
  have hp : SurfaceJets.Represents (pack 3 G (c.val x).val) G (c.val x).val :=
    fun i => project_eq (permute i.val hg)
  have ha := allowed_iff hS hT (f := f) (x := x) (c,d)
    (pack_graph (r := 3) hS c d ⟨_,f.property x⟩ hc.1 hc.2.1 hc.2.2)
  exact (planePass hg).trans ((passes hp hg).symm.trans ha.symm)
end

theorem genericSurface : statement.{u,v} := by
  apply conclusion
  intro α β M N _ _ S T hS hT
  ext f
  constructor
  · intro hf x
    obtain ⟨c,d,G,hg⟩ := charts_exist f x
    exact (good_iff hS hT hg).mp (hf _ _ _ _ hg)
  intro hf x c d G hg
  exact (good_iff hS hT hg).mpr (hf x)

end
end JointTopology.GenericSurface
