import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.LayerPosition
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.TestLongitudeCore
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.AtlasComparison
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.TestSphere

noncomputable section
namespace IndexGeometry.TOP08.LayerPosition
open JointTopology HandleData MorseData SideMorse Crossing TestSphere Set Filter Topology
open scoped Manifold ContDiff
variable {d q r i j : ℕ} {R : Region.{0} d} {J : Height R} {b : ℝ}
set_option maxHeartbeats 1000000

theorem marked : markedType := by
  intro d i j R J b I T h
  obtain ⟨g,c,e⟩ := I.carries 1
  let a : Wall i j → level J.h b := fun p => ⟨T p,h.2.1 (mem_range_self _)⟩
  have ha : Framed R _ a :=
    ⟨IsEmbedding.subtypeVal.of_comp_iff.mp h.1,h.2.2⟩
  have hg := c.2 a ha
  exact ⟨Subtype.val ∘ g ∘ a,fun p => ⟨a p,rfl,congrArg Subtype.val (e _).symm⟩,
    IsEmbedding.subtypeVal.comp hg.1,by rintro _ ⟨p,rfl⟩; exact (g (a p)).property,hg.2⟩

def Model.equiv (D : Model J b) : D.M ≃ₜ ↥(level J.h b) :=
  D.emb.toHomeomorph.trans (Homeomorph.setCongr D.image)

lemma Model.plots (D : Model J b) {n : ℕ} {s : Set (SmoothManifolds.ModelData.Euclidean n)}
    (p : s → level J.h b) (x : s) :
    plotsOn R _ s p x ↔ charts D.M.presentation s (D.equiv.symm ∘ p) x := by
  have e : D.inc ∘ (D.equiv.symm ∘ p) = Subtype.val ∘ p :=
    funext fun y => congrArg Subtype.val (D.equiv.apply_symm_apply (p y))
  refine Iff.trans ?_ (D.compare _ n s (D.equiv.symm ∘ p) x rfl).symm
  change _ ↔ charts R.W.smooth s (D.inc ∘ (D.equiv.symm ∘ p)) x
  rw [e]

lemma smoothPlot (M : GEO12.Manifold) (bd : M.model.boundary M = ∅)
    (f : ℝ × M → M) (hf : ContMDiff (𝓘(ℝ,ℝ).prod M.model) M.model ∞ f)
    {n : ℕ} {s : Set (SmoothManifolds.ModelData.Euclidean n)}
    (p : s → M) (t : s → unitInterval) (x : s)
    (hp : charts M.presentation s p x) (ht : ambient Subtype.val s t x) :
    charts M.presentation s (fun y => f ((t y).val,p y)) x := by
  let L := 𝓘(ℝ,ℝ).prod M.model
  let k := fun y => ((t y).val,p y)
  have h : Atlas.Plot (fun y => (t y).val) x := ht
  have c : ContinuousAt k x := h.cont.prodMk_nhds hp.1
  have a : Atlas.Plot (extChartAt L (k x) ∘ k) x := by
    unfold L
    rw [extChartAt_prod]
    exact h.pair (Atlas.plotChart (M := M) hp)
  have hr : range L ∈ 𝓝 (extChartAt L (k x) (k x)) := by
    have hb : extChartAt M.model (p x) (p x) ∈ interior (range M.model) :=
      (M.model.isInteriorPoint_iff_not_isBoundaryPoint _).mpr
        (show p x ∉ M.model.boundary M by rw [bd]; simp)
    unfold L
    rw [extChartAt_prod]
    filter_upwards [continuous_snd.continuousAt (mem_interior_iff_mem_nhds.mp hb)] with z hz
    obtain ⟨v,hv⟩ := hz
    exact ⟨(z.1,v),Prod.ext rfl hv⟩
  have hd := (contMDiff_iff.mp hf).2 (k x) (f (k x))
  have hu : (extChartAt L (k x)).target ∩
      (extChartAt L (k x)).symm ⁻¹' f ⁻¹' (extChartAt M.model (f (k x))).source ∈
      𝓝 (extChartAt L (k x) (k x)) := by
    rw [← nhdsWithin_eq_nhds.mpr hr]
    refine inter_mem (extChartAt_target_mem_nhdsWithin _) ?_
    rw [← mem_map, map_extChartAt_symm_nhdsWithin_range]
    exact hf.continuous.continuousAt (extChartAt_source_mem_nhds _)
  obtain ⟨U,sub,o,m⟩ := mem_nhds_iff.mp hu
  refine Atlas.chartPlot (M := M) (g := f ∘ k) (hf.continuous.continuousAt.comp c)
    (a.comp o m (hd.mono sub) ?_)
  filter_upwards [c (extChartAt_source_mem_nhds (I := L) _)] with y hy
  exact congrArg (extChartAt M.model (f (k x)) ∘ f) ((extChartAt L (k x)).left_inv hy)

open SideMorse.Simultaneous.Avoidance

def Model.track (D : Model J b) (f : ℝ × D.M → D.M) (p : Track J b) : Track J b :=
  (D.equiv (f (p.2.val,D.equiv.symm p.1)),p.2)

lemma Model.trackPlot (D : Model J b) (f : ℝ × D.M → D.M)
    (hf : ContMDiff (𝓘(ℝ,ℝ).prod D.M.model) D.M.model ∞ f)
    {n : ℕ} {s : Set (SmoothManifolds.ModelData.Euclidean n)}
    (p : s → Track J b) (x : s) (h : trackPlots J b s p x) :
    trackPlots J b s (D.track f ∘ p) x := by
  refine ⟨(D.plots _ _).mpr ?_,h.2⟩
  have a := smoothPlot D.M D.boundary f hf _ (Prod.snd ∘ p) x
    ((D.plots (Prod.fst ∘ p) x).mp h.1) h.2
  simpa only [Function.comp_def,Model.track,Homeomorph.symm_apply_apply] using a

theorem shift : shiftType := by
  intro d R J b D f g K hf hg start inv compact fixed
  have cont (u : ℝ × D.M → D.M) (hu : Continuous u) : Continuous (D.track u) :=
    (D.equiv.continuous.comp (hu.comp ((continuous_subtype_val.comp continuous_snd).prodMk
      (D.equiv.symm.continuous.comp continuous_fst)))).prodMk continuous_snd
  let e : Track J b ≃ₜ Track J b :=
    { toFun := D.track f
      invFun := D.track g
      left_inv := by
        rintro ⟨x,t⟩
        simp only [Model.track,Homeomorph.symm_apply_apply,(inv t _).1,Homeomorph.apply_symm_apply]
      right_inv := by
        rintro ⟨x,t⟩
        simp only [Model.track,Homeomorph.symm_apply_apply,(inv t _).2,Homeomorph.apply_symm_apply]
      continuous_toFun := cont f hf.continuous
      continuous_invFun := cont g hg.continuous }
  have fix (x : level J.h b) (t : unitInterval) (hx : x.val ∉ D.inc '' K) : e (x,t) = (x,t) := by
    have out : D.equiv.symm x ∉ K :=
      fun h => hx ⟨_,h,congrArg Subtype.val (D.equiv.apply_symm_apply x)⟩
    change D.track f _ = _
    simp only [Model.track,fixed _ _ out,Homeomorph.apply_symm_apply]
  let A : Motion J b :=
    { e := e
      smooth := by
        intro z n s p x _
        refine ⟨D.trackPlot f hf p x,fun h => ?_⟩
        have a : trackPlots J b s (e.symm ∘ (e ∘ p)) x := D.trackPlot g hg _ _ h
        rwa [← Function.comp_assoc,Homeomorph.symm_comp_self,Function.id_comp] at a
      time := fun _ => rfl
      start := by
        intro x
        change (D.equiv (f (0,D.equiv.symm x)),(0 : unitInterval)) = _
        rw [start,Homeomorph.apply_symm_apply]
      support := ⟨_,compact.image D.inc.continuous,fix⟩ }
  refine ⟨A.isotopy,?_,fun x h t => congrArg Prod.fst (fix x t h)⟩
  intro t z x hx
  have ex : x = D.equiv z := Subtype.ext hx
  subst x
  constructor
  · change (D.equiv (f (t.val,D.equiv.symm (D.equiv z)))).val = _
    rw [Homeomorph.symm_apply_apply]
    rfl
  intro y hy
  have ey : y = D.equiv (g (t.val,z)) := Subtype.ext hy
  change D.equiv (f (t.val,D.equiv.symm y)) = _
  rw [ey,Homeomorph.symm_apply_apply,(inv t z).2]

open JointTopology.Surgery.CrossingProof SmoothManifolds.ModelData
open TestSphere.Longitude.Atlas
section Local
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {M : GEO12.Manifold}

/-- A parametrization at zero whose plot tests detect smoothness in both directions. -/
structure Local (M : GEO12.Manifold) (u : E → M) : Prop where
  cont : ∀ᶠ z in 𝓝 (0 : E), ContinuousAt u z
  inj : ∃ U ∈ 𝓝 (0 : E), InjOn u U
  test : ∀ {m} (s : Set (Euclidean m)) (p : s → E) (x : s),
    p x = 0 → ContinuousAt p x → (Germ x p ↔ charts M.presentation s (u ∘ p) x)

lemma Local.coord {u : E → M} (h : Local M u) :
    let F := extChartAt M.model (u 0) ∘ u
    ContDiffAt ℝ ∞ F 0 ∧ Function.Injective (fderiv ℝ F 0) := by
  let n := Module.finrank ℝ E
  let L : Euclidean n ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq (by simp [Euclidean,n])
  let c := extChartAt M.model (u 0)
  let F := c ∘ u
  have test : TestsAt (F ∘ L) 0 := by
    intro m s p x e cp
    have z : (L ∘ p) x = 0 := by simp [e]
    have a : ContinuousAt (L ∘ p) x := L.continuous.continuousAt.comp cp
    have b : ContinuousAt u ((L ∘ p) x) := z.symm ▸ h.cont.self_of_nhds
    refine Iff.trans ?_ ((h.test s _ x z a).trans
      (atCenter M (congrArg u z) (b.comp a)))
    constructor
    · intro hp
      exact Germ.map (f := p) hp L L.contDiff
    intro hp
    have g := hp.map L.symm L.symm.contDiff
    simpa only [Surgery.CrossingProof.Germ,Function.comp_def,L.symm_apply_apply] using g
  have sm := readSmooth test
  have sf : ContDiffAt ℝ ∞ F 0 := by
    have a := (show ContDiffAt ℝ ∞ (F ∘ L) (L.symm 0) by simpa using sm).comp (0 : E) L.symm.contDiff.contDiffAt
    simpa only [Function.comp_def,L.apply_symm_apply] using a
  refine ⟨sf,?_⟩
  obtain ⟨U,m,i⟩ := h.inj
  have near : ∀ᶠ z in 𝓝 (0 : Euclidean n),
      ContinuousAt u (L z) ∧ L z ∈ U ∧ u (L z) ∈ c.source := by
    have t : Tendsto L (𝓝 0) (𝓝 0) := by simpa using L.continuous.tendsto 0
    exact t.eventually (h.cont.and ((eventually_mem_set.mpr m).and
      (h.cont.self_of_nhds.eventually (extChartAt_source_mem_nhds (I := M.model) (u 0)))))
  obtain ⟨V,s,o,z⟩ := mem_nhds_iff.mp near
  have inj : Function.Injective (fderiv ℝ (F ∘ L) 0) := by
    apply readInjective test o z
    · intro a ha
      exact ((continuousAt_extChartAt' (I := M.model) (x := u 0) (s ha).2.2).comp (f := u ∘ L) ((s ha).1.comp
        L.continuous.continuousAt)).continuousWithinAt
    intro a ha b hb eq
    exact L.injective (i (s ha).2.1 (s hb).2.1
      (c.injOn (s ha).2.2 (s hb).2.2 eq))
  rw [fderiv_comp _ (by rw [map_zero]; exact sf.differentiableAt (by simp))
    L.differentiableAt, map_zero, L.fderiv] at inj
  intro a b eq
  apply L.symm.injective
  change fderiv ℝ F 0 a = fderiv ℝ F 0 b at eq
  exact inj (by simpa using eq)


/-- In equal dimensions the plot tests give an invertible differential and an open image near the center. -/
lemma Local.full {u : E → M} (h : Local M u) (dim : Module.finrank ℝ E = M.dim) :
    ContMDiffAt 𝓘(ℝ,E) M.model ∞ u 0 ∧
    Function.Bijective (mfderiv 𝓘(ℝ,E) M.model u 0) ∧
    map u (𝓝 0) = 𝓝 (u 0) := by
  let c := extChartAt M.model (u 0)
  let F := c ∘ u
  obtain ⟨sm,inj⟩ := h.coord
  have sur : Function.Surjective (fderiv ℝ F 0) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (fderiv ℝ F 0).toLinearMap) (by simp [Euclidean,dim])).mp inj
  have md : ContMDiffAt 𝓘(ℝ,E) M.model ∞ u 0 :=
    contMDiffAt_iff.mpr ⟨h.cont.self_of_nhds,sm.contDiffWithinAt⟩
  refine ⟨md,?_,le_antisymm h.cont.self_of_nhds ?_⟩
  · rw [mfderiv,ite_eq_left (md.mdifferentiableAt (by simp)),modelWithCornersSelf_coe,
      range_id,fderivWithin_univ]
    exact ⟨inj,sur⟩
  have eq : map F (𝓝 0) = 𝓝 (F 0) := (sm.hasStrictFDerivAt (by simp)).map_nhds_eq_of_surj
    (LinearMap.range_eq_top.mpr sur)
  intro S hs
  have m : F '' (u ⁻¹' S ∩ u ⁻¹' c.source) ∈ 𝓝 (F 0) := by
    rw [← eq]
    exact image_mem_map (inter_mem hs (h.cont.self_of_nhds.preimage_mem_nhds (extChartAt_source_mem_nhds _)))
  filter_upwards [(continuousAt_extChartAt (I := M.model) (u 0)).preimage_mem_nhds m,
    extChartAt_source_mem_nhds (I := M.model) (u 0)] with z hz hz'
  obtain ⟨x,hx,ex⟩ := hz
  exact (c.injOn hx.2 hz' ex) ▸ (show u x ∈ S from hx.1)

end Local
open private JointTopology.Surgery.centered from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.C6_10

lemma sphereTest {e : Coordinates i} (he : Chart e) {m : ℕ} (s : Set (Euclidean m))
    (p : s → V i) (x : s) (z : p x = 0) (cp : ContinuousAt p x) :
    Surgery.CrossingProof.Germ x p ↔ ambient Subtype.val s (e.symm ∘ p) x := by
  have h : p x ∈ e.target := z.symm ▸ he.1
  have a := he.2 (e.symm ∘ p) x ((e.symm.continuousAt h).comp cp) (e.map_target h)
  have eq : e ∘ e.symm ∘ p =ᶠ[𝓝 x] p := by
    filter_upwards [cp (e.open_target.mem_nhds h)] with y hy using e.right_inv hy
  exact Iff.trans ⟨fun t => t.replace eq.symm,fun t => Germ.replace (f := e ∘ e.symm ∘ p) t eq⟩ a.symm

variable {D : Model J b}
def AxisModel.patch {T : Sheet R (i+1) j} (A : AxisModel D T) (e : Coordinates i) :=
  A.param.symm ∘ e.symm

lemma AxisModel.patchLocal {T : Sheet R (i+1) j} (A : AxisModel D T)
    {e : Coordinates i} (he : Chart e) : Local A.domain (A.patch e) := by
  refine ⟨?_,⟨_,e.open_target.mem_nhds he.1,A.param.symm.injective.comp_injOn e.symm.injOn⟩,?_⟩
  · filter_upwards [e.open_target.mem_nhds he.1] with z hz using
      A.param.symm.continuous.continuousAt.comp (e.symm.continuousAt hz)
  intro m s p x z cp
  refine (sphereTest he s p x z cp).trans (Iff.trans ?_
    (A.compare _ m s (A.patch e ∘ p) x rfl).symm)
  simp only [AxisModel.patch,Function.comp_def,Homeomorph.apply_symm_apply]

def lift (D : Model J b) {F : Sheet R i j} (h : Marked J b F) (p : Wall i j) : D.M :=
  D.equiv.symm ⟨F p,h.2.1 (mem_range_self _)⟩

lemma lift_eq {F : Sheet R i j} (h : Marked J b F) (p : Wall i j) :
    D.inc (lift D h p) = F p :=
  congrArg Subtype.val (D.equiv.apply_symm_apply ⟨F p,h.2.1 (mem_range_self _)⟩)

lemma lift_emb (D : Model J b) {F : Sheet R i j} (h : Marked J b F) :
    IsEmbedding (lift D h) :=
  D.emb.of_comp_iff.mp (by rw [show D.inc ∘ lift D h = F from funext (lift_eq h)]; exact h.1)

lemma diskCont {z : V i} (hz : ‖z‖ < 1) : ContinuousAt (@Crossing.disk i) z := by
  apply IsInducing.subtypeVal.continuousAt_iff.mpr
  apply continuousAt_id.congr
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hz)] with v hv
  simp [Crossing.disk,(show ‖v‖ < 1 from hv).le]

lemma wallLocal (D : Model J b) {F : Sheet R (i+1) j} (h : Marked J b F)
    {e : Coordinates i} (he : Chart e) : Local D.M (lift D h ∘ param e) := by
  constructor
  · have a : ∀ᶠ p in 𝓝 (0 : V i × V j), ‖p.2‖ < 1 :=
      continuous_snd.norm.continuousAt.eventually (gt_mem_nhds (by simp))
    filter_upwards [a,continuous_fst.continuousAt.preimage_mem_nhds
      (e.open_target.mem_nhds he.1)] with p hp hu
    exact (lift_emb D h).continuous.continuousAt.comp (f := param e)
      (((e.symm.continuousAt hu).comp continuousAt_fst).prodMk_nhds
        ((diskCont hp).comp continuousAt_snd))
  · refine ⟨_,(param_read (q := j) he),?_⟩
    intro x hx y hy eq
    exact Eq.trans (Eq.symm (show readWall e (param e x) = x from hx))
      ((congrArg (readWall e) ((lift_emb D h).injective eq)).trans hy)
  intro m s p x z cp
  refine Iff.trans ?_ (D.compare _ m s ((lift D h ∘ param e) ∘ p) x rfl).symm
  change _ ↔ charts R.W.smooth s ((D.inc ∘ lift D h) ∘ param e ∘ p) x
  rw [show D.inc ∘ lift D h = F from funext (lift_eq h)]
  refine Iff.trans ?_ (h.2.2 _ m s (param e ∘ p) x rfl)
  have a := sphereTest he s (Prod.fst ∘ p) x (by simp [z]) cp.fst
  have eq : (fun y => (param e (p y)).2.val) =ᶠ[𝓝 x] (Prod.snd ∘ p) :=
    (show Tendsto (Prod.snd ∘ p) (𝓝 x) (𝓝 0) by
      simpa [Function.comp_def,z] using cp.snd.tendsto).eventually disk_near
  constructor
  · intro hp
    have u : Surgery.CrossingProof.Germ x (fun y => (param e (p y)).1.val) := a.mp hp.fst
    exact u.pair (hp.snd.replace eq.symm)
  intro hp
  have v : Surgery.CrossingProof.Germ x (fun y =>
      ((param e (p y)).1.val,(param e (p y)).2.val)) := hp
  exact (a.mpr v.fst).pair (v.snd.replace eq)

section Compare
variable {E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  {M : GEO12.Manifold}

lemma Local.change {u : E → M} (h : Local M u) (dim : Module.finrank ℝ E = M.dim)
    {v : P → M} (hv : ContMDiffAt 𝓘(ℝ,P) M.model ∞ v 0) (eq : v 0 = u 0) :
    ∃ g : P → E, g 0 = 0 ∧ ContDiffAt ℝ ∞ g 0 ∧ u ∘ g =ᶠ[𝓝 0] v := by
  let c := extChartAt M.model (u 0)
  let F := c ∘ u
  obtain ⟨sm,inj⟩ := h.coord
  have sur : Function.Surjective (fderiv ℝ F 0) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (fderiv ℝ F 0).toLinearMap) (by simp [Euclidean,dim])).mp inj
  let A : E ≃L[ℝ] Euclidean M.dim :=
    ContinuousLinearEquiv.ofBijective (fderiv ℝ F 0) (LinearMap.ker_eq_bot.mpr inj)
      (LinearMap.range_eq_top.mpr sur)
  have der : HasFDerivAt F (A : E →L[ℝ] Euclidean M.dim) 0 :=
    (sm.differentiableAt (by simp)).hasFDerivAt
  have nz : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let G := sm.localInverse der nz
  have d : ContDiffAt ℝ ∞ (c ∘ v) 0 := by
    have a := (contMDiffAt_iff.mp hv).2
    rw [modelWithCornersSelf_coe,range_id,contDiffWithinAt_univ,eq] at a
    exact a
  have e : (c ∘ v) 0 = F 0 := congrArg c eq
  have left : G (F 0) = 0 := sm.localInverse_apply_image der nz
  have right : ∀ᶠ y in 𝓝 (F 0), F (G y) = y :=
    (sm.hasStrictFDerivAt' der nz).eventually_right_inverse
  let g := G ∘ c ∘ v
  have z : g 0 = 0 := (congrArg G e).trans left
  have dg : ContDiffAt ℝ ∞ g 0 :=
    (show ContDiffAt ℝ ∞ G ((c ∘ v) 0) by rw [e]; exact sm.to_localInverse der nz).comp _ d
  have t : Tendsto g (𝓝 0) (𝓝 0) := z ▸ dg.continuousAt.tendsto
  have tv : Tendsto v (𝓝 0) (𝓝 (u 0)) := eq ▸ hv.continuousAt.tendsto
  have tc : Tendsto (c ∘ v) (𝓝 0) (𝓝 (F 0)) := e ▸ d.continuousAt.tendsto
  refine ⟨g,z,dg,?_⟩
  filter_upwards [(h.cont.self_of_nhds.tendsto.comp t).eventually
    (extChartAt_source_mem_nhds (I := M.model) _),
    tv.eventually (extChartAt_source_mem_nhds (I := M.model) _),
    tc.eventually right] with x hx hy he using c.injOn hx hy he

def raw (M : GEO12.Manifold) (v : E → M) : E →ₗ[ℝ] Euclidean M.dim :=
  (mfderiv 𝓘(ℝ,E) M.model v 0).toLinearMap

omit [FiniteDimensional ℝ E] in
lemma raw_comp {u : E → M} (h : ContMDiffAt 𝓘(ℝ,E) M.model ∞ u 0)
    {v : P → M} {g : P → E} (z : g 0 = 0) (dg : ContDiffAt ℝ ∞ g 0)
    (eq : u ∘ g =ᶠ[𝓝 0] v) :
    raw M v = (raw M u).comp (fderiv ℝ g 0).toLinearMap := by
  have dg' : MDifferentiableAt 𝓘(ℝ,P) 𝓘(ℝ,E) g 0 :=
    mdifferentiableAt_iff_differentiableAt.mpr (dg.differentiableAt (by simp))
  have du : MDifferentiableAt 𝓘(ℝ,E) M.model u (g 0) := by
    rw [z]; exact h.mdifferentiableAt (by simp)
  unfold raw
  rw [eq.symm.mfderiv_eq,mfderiv_comp _ du dg',mfderiv_eq_fderiv]
  apply LinearMap.ext; intro x
  let H := fun a : E => @id (Euclidean M.dim) (mfderiv 𝓘(ℝ,E) M.model u a (fderiv ℝ g 0 x))
  exact congrArg H z

end Compare

lemma span_iff {n : ℕ} (L : V j × V q →ₗ[ℝ] Euclidean n) (bij : Function.Bijective L)
    (g : V q →ₗ[ℝ] V j × V q) :
    LinearMap.range (L.comp g) ⊔ LinearMap.range (L.comp (LinearMap.inl ℝ (V j) (V q))) = ⊤ ↔
      Function.Surjective (fun v => (g v).2) := by
  constructor
  · intro h w
    have a : L (0,w) ∈ LinearMap.range (L.comp g) ⊔
        LinearMap.range (L.comp (LinearMap.inl ℝ (V j) (V q))) := by rw [h]; trivial
    obtain ⟨_,⟨v,rfl⟩,_,⟨u,rfl⟩,e⟩ := Submodule.mem_sup.mp a
    change L (g v) + L (u,0) = _ at e
    rw [← map_add] at e
    exact ⟨v,by simpa using congrArg Prod.snd (bij.1 e)⟩
  intro h
  apply top_unique
  intro z _
  obtain ⟨⟨a,b⟩,rfl⟩ := bij.2 z
  obtain ⟨v,hv⟩ := h b
  refine Submodule.mem_sup.mpr ⟨_,⟨v,rfl⟩,_,⟨a-(g v).1,rfl⟩,?_⟩
  change L (g v) + L (a-(g v).1,0) = _
  rw [← map_add]
  exact congrArg L (Prod.ext (by simp) (by simpa using hv))

def AxisModel.plane {T : Sheet R (i+1) j} (A : AxisModel D T) (x : A.domain) :
    Submodule ℝ (Euclidean D.M.dim) :=
  LinearMap.range (mfderiv A.domain.model D.M.model A.incl x).toLinearMap

lemma AxisModel.plane_eq {T : Sheet R (i+1) j} (A : AxisModel D T)
    {e : Coordinates i} (he : Chart e) {x : A.domain} (hx : A.param x = e.symm 0) :
    A.plane x = LinearMap.range (raw D.M (A.incl ∘ A.patch e)) := by
  have z : A.patch e 0 = x := A.param.symm_apply_eq.mpr hx.symm
  obtain ⟨sm,bij,_⟩ := (A.patchLocal he).full (by simp [A.dim,V])
  have df := (A.embedded.1.1 (A.patch e 0)).mdifferentiableAt (by simp)
  have dm := mfderiv_comp 0 df (sm.mdifferentiableAt (by simp))
  have h : A.plane (A.patch e 0) = LinearMap.range (raw D.M (A.incl ∘ A.patch e)) := by
    unfold AxisModel.plane raw
    rw [dm]
    ext y
    constructor
    · rintro ⟨v,rfl⟩
      obtain ⟨w,rfl⟩ := bij.2 v
      exact ⟨w,rfl⟩
    rintro ⟨v,rfl⟩
    exact ⟨mfderiv 𝓘(ℝ,V i) A.domain.model (A.patch e) 0 v,rfl⟩
  rwa [z] at h

lemma AxisModel.patch_eq {T : Sheet R (i+1) j} (A : AxisModel D T)
    (e : Coordinates i) (v : V i) :
    D.inc ((A.incl ∘ A.patch e) v) = axis T (e.symm v) := by
  rw [Function.comp_apply,A.center]
  simp [AxisModel.patch]

def coreMap (D : Model J b) {T : Sheet R (i+1) j} (h : Marked J b T)
    (e : Coordinates i) : V i → D.M :=
  fun w => lift D h (e.symm w,Crossing.disk 0)

lemma coreData (D : Model J b) {T : Sheet R (i+1) j} (h : Marked J b T)
    {e : Coordinates i} (he : Chart e) (dim : i+j = d) :
    let u := lift D h ∘ (param e : V i × V j → _)
    ContMDiffAt 𝓘(ℝ,V i) D.M.model ∞ (coreMap D h e) 0 ∧
    raw D.M (coreMap D h e) = (raw D.M u).comp (LinearMap.inl ℝ (V i) (V j)) := by
  let l : V i → V i × V j := fun x => (x,0)
  have dl : ContDiffAt ℝ ∞ l 0 := contDiffAt_id.prodMk contDiffAt_const
  have el : fderiv ℝ l 0 = ContinuousLinearMap.inl ℝ (V i) (V j) :=
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) (0 : V i) (0 : V j)).fderiv
  have sm := ((wallLocal D h he).full (by simp [Module.finrank_prod,V,dim,D.dim])).1
  have eq := raw_comp sm (g := l) rfl dl EventuallyEq.rfl
  rw [el] at eq
  exact ⟨sm.comp (f := l) 0 (contMDiffAt_iff_contDiffAt.mpr dl),eq⟩

/-- Read one central sphere in coordinates of the other wall. The disk derivative is onto exactly when the two central tangent images span the level. -/
lemma normalDerivative (D : Model J b) {F : Sheet R (j+1) q} {T : Sheet R (q+1) j}
    (hF : Marked J b F) (hT : Marked J b T) (dim : q+j = d)
    {a : Coordinates j} {e : Coordinates q} (ha : Chart a) (he : Chart e)
    (hit : axis T (e.symm 0) = axis F (a.symm 0)) :
    ∃ X : V q → V q, X 0 = 0 ∧ ContDiffAt ℝ ∞ X 0 ∧
      (∀ᶠ w in 𝓝 (0 : V q), ∃ p, F p = axis T (e.symm w) ∧ X w = p.2.val) ∧
      (LinearMap.range (raw D.M (coreMap D hT e)) ⊔
        LinearMap.range (raw D.M (coreMap D hF a)) = ⊤ ↔ Function.Surjective (fderiv ℝ X 0)) := by
  let u := lift D hF ∘ (param a : V j × V q → _)
  have hu : Local D.M u := wallLocal D hF ha
  have dm : Module.finrank ℝ (V j × V q) = D.M.dim := by
    simp [Module.finrank_prod,V,D.dim,← dim,add_comm]
  obtain ⟨sm,bij,_⟩ := hu.full dm
  have eq : coreMap D hT e 0 = u 0 :=
    D.emb.injective ((lift_eq hT _).trans (hit.trans (lift_eq hF _).symm))
  obtain ⟨g,z,dg,eg⟩ := hu.change dm (coreData D hT he dim).1 eq
  refine ⟨fun w => (g w).2,by simp [z],dg.snd,?_,?_⟩
  · have near := dg.continuousAt.tendsto
    rw [z] at near
    filter_upwards [eg,near.eventually (param_read (q := q) ha)] with w hw hm
    exact ⟨param a (g w),(lift_eq (D := D) hF _).symm.trans
      ((congrArg D.inc hw).trans (lift_eq hT _)),(congrArg Prod.snd hm).symm⟩
  rw [raw_comp sm z dg eg,(coreData D hF ha ((add_comm j q).trans dim)).2,
    fderiv.snd (dg.differentiableAt (by simp))]
  exact span_iff (raw D.M u) bij (fderiv ℝ g 0).toLinearMap

lemma compareAt {F : Sheet R (j+1) q} {T : Sheet R (q+1) j} (hF : Marked J b F)
    (hT : Marked J b T) (B : AxisModel D F) (A : AxisModel D T) (dim : q + j = d)
    {x : A.domain} {y : B.domain} (hit : A.incl x = B.incl y)
    {e : Coordinates q} (he : Chart e) (hx : A.param x = e.symm 0) :
    ∃ X : V q → V q,
      (∀ᶠ u in 𝓝 (0 : V q), ∃ p, F p = axis T (e.symm u) ∧ X u = p.2.val) ∧
      (A.plane x ⊔ B.plane y = ⊤ ↔ Function.Surjective (fderiv ℝ X 0)) := by
  obtain ⟨a,ha,hy⟩ := JointTopology.Surgery.centered (B.param y)
  have hit' : axis T (e.symm 0) = axis F (a.symm 0) := by
    rw [← hx,hy,← A.center,← B.center,hit]
  obtain ⟨X,_,_,m,c⟩ := normalDerivative D hF hT dim ha he hit'
  have ea : A.incl ∘ A.patch e = coreMap D hT e := funext fun z =>
    D.emb.injective ((A.patch_eq e z).trans (lift_eq hT _).symm)
  have eb : B.incl ∘ B.patch a = coreMap D hF a := funext fun z =>
    D.emb.injective ((B.patch_eq a z).trans (lift_eq hF _).symm)
  refine ⟨X,m,?_⟩
  rw [A.plane_eq he hx,B.plane_eq ha hy.symm,ea,eb]
  exact c

theorem transfer : transferType := by
  intro d q j R J b D F T dim hF hT B A
  constructor
  · intro reg x y hit
    have m : axis T (A.param x) ∈ range (axis F) :=
      ⟨B.param y,by rw [← A.center,← B.center,hit]⟩
    obtain ⟨e,he,hx,X,hX,sur⟩ := reg _ m
    obtain ⟨Y,hY,c⟩ := compareAt hF hT B A dim hit he hx
    have eq : Y =ᶠ[𝓝 0] X := by
      filter_upwards [hX,hY] with w a b
      obtain ⟨p,hp,ep⟩ := a
      obtain ⟨t,ht,et⟩ := b
      rw [ep,et,hF.1.injective (ht.trans hp.symm)]
    exact c.mpr (by rw [eq.fderiv_eq]; exact sur)
  intro tr t m
  obtain ⟨w,hw⟩ := m
  obtain ⟨x,hx⟩ := A.param.surjective t
  obtain ⟨y,hy⟩ := B.param.surjective w
  have hit : A.incl x = B.incl y := D.emb.injective (by rw [A.center,B.center,hx,hy,hw])
  obtain ⟨e,he,ht⟩ := JointTopology.Surgery.centered t
  obtain ⟨X,hX,c⟩ := compareAt hF hT B A dim hit he (hx.trans ht.symm)
  exact ⟨e,he,ht.symm,X,hX,c.mp (tr x y hit)⟩

open MeasureTheory

/-- Only differentiable points of the function enter the critical set. This allows arbitrary values outside the marked wall. -/
lemma sard (f : V j → V j) :
    ∀ᵐ z ∂volume, ∀ x, f x = z → DifferentiableAt ℝ f x →
      Function.Surjective (fderiv ℝ f x) := by
  let S := {x | DifferentiableAt ℝ f x ∧ ¬Function.Surjective (fderiv ℝ f x)}
  have h : volume (f '' S) = 0 := by
    apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume (f' := fderiv ℝ f)
    · exact fun _ hx => hx.1.hasFDerivAt.hasFDerivWithinAt
    intro x hx
    rw [ContinuousLinearMap.det,LinearMap.det_eq_zero_iff_ker_ne_bot,
      ne_eq,LinearMap.ker_eq_bot,LinearMap.injective_iff_surjective]
    exact hx.2
  filter_upwards [ae_iff.mpr (show volume {z | ¬ z ∉ f '' S} = 0 by simpa only [not_not,ofPred_mem_eq] using h)]
    with z hz x e hd
  exact Classical.byContradiction fun hn => hz ⟨x,⟨hd,hn⟩,e⟩

def GoodValue (f : HandleData.Sphere (j+1) → V j) (z : V j) :=
  ∀ x, f x = z → ∃ a : Coordinates j, Chart a ∧ a.symm 0 = x ∧
    (DifferentiableAt ℝ (f ∘ a.symm) 0 → Function.Surjective (fderiv ℝ (f ∘ a.symm) 0))

lemma genericValue (f : HandleData.Sphere (j+1) → V j) : ∀ᵐ z ∂volume, GoodValue f z := by
  choose c hc eq using fun x : HandleData.Sphere (j+1) => JointTopology.Surgery.centered x
  have cov : univ ⊆ ⋃ x, (c x).source := by
    intro x _
    have m := (c x).map_target (hc x).1
    rw [eq x] at m
    exact mem_iUnion.mpr ⟨x,m⟩
  obtain ⟨S,ct,sub⟩ := TopologicalSpace.isOpen_iUnion_countable (fun x => (c x).source)
    (fun x => (c x).open_source)
  filter_upwards [(ae_ball_iff ct).mpr fun x _ => sard (f ∘ (c x).symm)] with z hz y hy
  obtain ⟨x,hx,m⟩ := mem_iUnion₂.mp (sub.symm ▸ cov (mem_univ y) :
    y ∈ ⋃ x ∈ S, (c x).source)
  let a := c x
  let b := a.trans (Homeomorph.addRight (-(a y))).toOpenPartialHomeomorph
  have src : y ∈ b.source := ⟨m,trivial⟩
  have zero : b y = 0 := add_neg_cancel _
  refine ⟨b,⟨zero ▸ b.map_source src,?_⟩,zero ▸ b.left_inv src,?_⟩
  · intro n s p t cp h
    refine ((hc x).2 p t cp h.1).trans ?_
    constructor
    · rintro ⟨U,o,k,g,d,e⟩
      exact ⟨U,o,k,fun w => g w + -a y,d.add contDiffOn_const,
        e.mono fun _ h => congrArg (· + -a y) h⟩
    rintro ⟨U,o,k,g,d,e⟩
    refine ⟨U,o,k,fun w => g w + a y,d.add contDiffOn_const,?_⟩
    filter_upwards [e] with w hw
    change g w.val = a (p w) + -a y at hw
    rw [hw,add_assoc,neg_add_cancel,add_zero]
    rfl
  intro hd
  have h : (f ∘ b.symm) ∘ (fun w => w - a y) = f ∘ a.symm := by
    funext w
    change f (a.symm (w - a y - -a y)) = _
    rw [sub_neg_eq_add,sub_add_cancel]
    rfl
  have d := ((hasFDerivAt_id (𝕜 := ℝ) (a y)).sub_const (a y))
  have diff : DifferentiableAt ℝ (f ∘ b.symm) (id (a y) - a y) := by simpa using hd
  have der := diff.hasFDerivAt.comp (a y) (f := fun w => id w - a y) d
  rw [show (f ∘ b.symm) ∘ (fun w => id w - a y) = f ∘ a.symm from h] at der
  have sur := hz x hx (a y) (by rw [Function.comp_apply,a.left_inv m,hy]) der.differentiableAt
  change Function.Surjective (fderiv ℝ (f ∘ a.symm) (a y)) at sur
  rw [der.fderiv] at sur
  simpa using sur

/-- The projected belt has a regular value at the chosen translation. Apply the normal derivative criterion twice to exchange the roles of the spheres. -/
lemma regular_of_value (D : Model J b) {F : Sheet R (j+1) q} {U : Sheet R (q+1) j}
    (hF : Marked J b F) (hU : Marked J b U) (dim : q+j = d)
    (π : R.W.X → V j) (z : V j) (val : GoodValue (π ∘ axis F) z)
    (near : ∀ᶠ v in 𝓝 (0 : V j), ∀ s, π (U (s,Crossing.disk v)) = v + z) :
    Regular F U := by
  rintro t ⟨w,hw⟩
  have eq : (π ∘ axis F) w = z := by
    rw [Function.comp_apply,hw]
    exact (near.self_of_nhds t).trans (zero_add _)
  obtain ⟨a,ha,aw,good⟩ := val w eq
  obtain ⟨e,he,et⟩ := JointTopology.Surgery.centered t
  have hit : axis U (e.symm 0) = axis F (a.symm 0) := by rw [et,aw,hw]
  obtain ⟨X,_,_,m,c⟩ := normalDerivative D hF hU dim ha he hit
  obtain ⟨Y,y,dy,n,k⟩ := normalDerivative D hU hF ((add_comm j q).trans dim) he ha hit.symm
  refine ⟨e,he,et.symm,X,m,c.mp ?_⟩
  rw [sup_comm]
  apply k.mpr
  have ty := dy.continuousAt.tendsto
  rw [y] at ty
  have g : ((π ∘ axis F) ∘ a.symm) =ᶠ[𝓝 0] (fun v => Y v + z) := by
    filter_upwards [n,ty.eventually near] with v hv h
    obtain ⟨p,hp,ep⟩ := hv
    have e' : Crossing.disk (Y v) = p.2 := by
      rw [ep]
      exact Subtype.ext (by simp [Crossing.disk,p.2.property])
    rw [Function.comp_apply,Function.comp_apply,← hp,← h p.1,e']
  have d := (dy.differentiableAt (by simp)).hasFDerivAt.add_const z
  have l := d.congr_of_eventuallyEq g
  have s := good l.differentiableAt
  rwa [l.fderiv] at s

/-- Include the translation parameter as a fixed coordinate in a compactly supported space-time diffeomorphism. Restriction to each parameter gives the required smooth inverse. -/
lemma translations (j : ℕ) :
    ∀ᶠ z in 𝓝 (0 : V j), ∃ S : Squeeze j 1,
      ∀ᶠ x in 𝓝 (0 : V j), (S.e (x,1)).1 = x + z := by
  let χ : ContDiffBump (0 : V j) := ⟨1/2,1,by norm_num,by norm_num⟩
  let ψ : ContDiffBump (0 : ℝ) := ⟨1,2,by norm_num,by norm_num⟩
  let f := fun p : ℝ × (V j × ℝ) × V j =>
    ((p.2.1.1 + (p.1 * p.2.1.2 * χ p.2.1.1 * ψ p.2.1.2 * χ p.2.2) • p.2.2,p.2.1.2),p.2.2)
  have sm : ContDiff ℝ ∞ f := by
    have c : ContDiff ℝ ∞ χ := χ.contDiff
    have m : ContDiff ℝ ∞ ψ := ψ.contDiff
    unfold f
    fun_prop
  have out (x : V j) (hx : 1 ≤ ‖x‖) : χ x = 0 :=
    χ.zero_of_le_dist (by rw [dist_zero_right]; exact hx)
  have near := BallTube.RimAlignment.ambientStep f
    (((isCompact_closedBall (0:V j) 1).prod (isCompact_closedBall (0:ℝ) 2)).prod
      (isCompact_closedBall (0:V j) 1))
    (a := 0) (fun x => by simp [f]) (fun t p hp => by
      by_cases hx : 1 ≤ ‖p.1.1‖
      · simp [f,out _ hx]
      by_cases hz : 1 ≤ ‖p.2‖
      · simp [f,out _ hz]
      have e : ψ p.1.2 = 0 := ψ.zero_of_le_dist (le_of_not_gt fun m =>
        hp ⟨⟨mem_closedBall_zero_iff.mpr (not_le.mp hx).le,m.le⟩,
          mem_closedBall_zero_iff.mpr (not_le.mp hz).le⟩)
      simp [f,e]) (fun _ _ => ⟨univ,isOpen_univ,mem_univ _,sm.contDiffOn⟩)
  obtain ⟨t,⟨F,eq,fw,bw⟩,ht⟩ := (near.filter_mono nhdsWithin_le_nhds |>.and
    (self_mem_nhdsWithin (s := Set.Ioi 0) (a := (0:ℝ)) : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t)).exists
  have back (p) : (F.symm p).2 = p.2 := by
    have h := F.apply_symm_apply p
    rw [eq] at h
    exact (congrArg Prod.snd h : (f (t,F.symm p)).2 = p.2)
  have lim : Tendsto (fun z : V j => t⁻¹ • z) (𝓝 0) (𝓝 0) := by
    simpa using (by fun_prop : Continuous (fun z : V j => t⁻¹ • z)).tendsto 0
  filter_upwards [lim.eventually χ.eventuallyEq_one] with z hz
  let v := t⁻¹ • z
  let E : (V j × ℝ) ≃ₜ (V j × ℝ) :=
    { toFun := fun x => (F (x,v)).1
      invFun := fun x => (F.symm (x,v)).1
      left_inv := fun x => congrArg Prod.fst
        ((congrArg F.symm (show ((F (x,v)).1,v) = F (x,v) by rw [eq])).trans
          (F.symm_apply_apply _))
      right_inv := fun x => congrArg Prod.fst
        ((congrArg F (show ((F.symm (x,v)).1,v) = F.symm (x,v) from Prod.ext rfl (back (x,v)).symm)).trans
          (F.apply_symm_apply _))
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have ev (x) : E x = (f (t,x,v)).1 := congrArg Prod.fst (eq _)
  refine ⟨⟨E,(fw.comp (contDiff_id.prodMk contDiff_const)).fst,
    (bw.comp (contDiff_id.prodMk contDiff_const)).fst,fun p => by rw [ev],
    fun x => by rw [ev]; simp [f],fun x y h => by rw [ev]; simp [f,out _ h]⟩,?_⟩
  have hψ : ψ 1 = 1 := ψ.one_of_mem_closedBall (by simp [ψ])
  filter_upwards [χ.eventuallyEq_one] with x hx
  change χ v = 1 at hz
  rw [ev]
  simp [f,hx,hψ,hz,v,smul_inv_smul₀ ht.ne']

lemma room (D : Model J b) {T : Sheet R (q+1) j} (h : Marked J b T)
    (dim : q+j = d) (s : HandleData.Sphere (q+1)) :
    lift D h (s,Crossing.disk 0) ∈ interior (range (lift D h)) := by
  obtain ⟨e,he,hs⟩ := JointTopology.Surgery.centered s
  obtain ⟨_,_,m⟩ := (wallLocal D h he).full (by simp [Module.finrank_prod,V,dim,D.dim])
  apply mem_interior_iff_mem_nhds.mpr
  rw [← hs]
  change range (lift D h) ∈ 𝓝 ((lift D h ∘ (param e : V q × V j → _)) 0)
  rw [← m]
  exact mem_map.mpr (mem_of_superset univ_mem fun x _ => ⟨param e x,rfl⟩)

lemma scaledTube (D : Model J b) {T : Sheet R (q+1) j} (h : Marked J b T)
    {ρ : ℝ} (pos : 0 < ρ) (small : ρ * 2 ≤ 1)
    (inside : ∀ p, ‖p.2.val‖ ≤ ρ * 2 → lift D h p ∈ interior (range (lift D h))) :
    ∃ (w : Sheet R (q+1) j) (A : Extended J b w), A.radius = 2 ∧
      ∀ p, ∃ z : Disk j, z.val = ρ • p.2.val ∧ (A.chart p).val = T (p.1,z) := by
  have fit (v : Metric.ball (0 : V j) 2) : ‖ρ • v.val‖ < ρ * 2 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos pos]
    exact mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp v.property) pos
  let l : Tube (q+1) j 2 → Wall (q+1) j := fun p => (p.1,⟨_,(fit p.2).le.trans small⟩)
  have el : IsOpenEmbedding l := by
    let r : Wall (q+1) j → HandleData.Sphere (q+1) × V j := fun p => (p.1,ρ⁻¹ • p.2.val)
    have er : IsEmbedding l := IsEmbedding.of_comp (g := r)
      (by unfold l; fun_prop) (by unfold r; fun_prop)
      (by
        have e : r ∘ l = Prod.map id Subtype.val := by
          funext x; simp [l,r,inv_smul_smul₀ pos.ne']; rfl
        rw [e]
        exact IsEmbedding.id.prodMap IsEmbedding.subtypeVal)
    refine ⟨er,?_⟩
    have e : range l = {p : Wall (q+1) j | ‖p.2.val‖ < ρ * 2} := by
      ext p
      constructor
      · rintro ⟨v,rfl⟩
        exact fit v.2
      intro m
      have hv : ρ⁻¹ • p.2.val ∈ Metric.ball (0:V j) 2 := by
        rw [mem_ball_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pos),
          inv_mul_lt_iff₀ pos]
        exact m
      exact ⟨(p.1,⟨_,hv⟩),Prod.ext rfl (Subtype.ext (smul_inv_smul₀ pos.ne' _))⟩
    rw [e]
    exact isOpen_lt (by fun_prop) continuous_const
  let u := lift D h ∘ l
  have eu : IsOpenEmbedding u := by
    refine ⟨(lift_emb D h).comp el.isEmbedding, isOpen_iff_mem_nhds.mpr ?_⟩
    rintro _ ⟨p,rfl⟩
    have m := mem_interior_iff_mem_nhds.mp (inside (l p) (fit p.2).le)
    have e : map u (𝓝 p) = 𝓝 (u p) := by
      unfold u
      rw [← map_map,el.map_nhds_eq,(lift_emb D h).map_nhds_eq,nhdsWithin_eq_nhds.mpr m]
      rfl
    rw [← e]
    exact mem_map.mpr (mem_of_superset univ_mem fun x _ => ⟨x,rfl⟩)
  let a := D.equiv ∘ u
  have eq (p) : (a p).val = T (l p) := lift_eq h _
  have prod : openProduct (tubePlots (q+1) j 2) (plotsOn R _) a := by
    refine ⟨D.equiv.isOpenEmbedding.comp eu,?_⟩
    intro z n s p x _
    change _ ↔ charts R.W.smooth s ((Subtype.val ∘ a) ∘ p) x
    rw [show Subtype.val ∘ a = T ∘ l from funext eq]
    refine Iff.trans ?_ (h.2.2 _ n s (l ∘ p) x rfl)
    constructor
    · rintro ⟨hs,hp⟩
      have g : Surgery.CrossingProof.Germ x (fun y => (p y).1.val) := hs
      have k : Surgery.CrossingProof.Germ x (fun y => (p y).2.val) := hp
      exact g.pair (k.map (fun v => ρ • v) (by fun_prop))
    intro hp
    have k : Surgery.CrossingProof.Germ x (fun y => ((p y).1.val,ρ • (p y).2.val)) := hp
    refine ⟨k.fst,?_⟩
    have m := k.snd.map (fun v => ρ⁻¹ • v) (by fun_prop)
    simp only [Function.comp_def,inv_smul_smul₀ pos.ne'] at m
    exact m
  have two : (1:ℝ) < 2 := by norm_num
  exact ⟨fun p => T (l (includeWall two p)),⟨2,two,a,prod,fun _ => eq _⟩,
    rfl,fun p => ⟨(l p).2,rfl,eq p⟩⟩

def PositionedSheet (M : Motion J b) (T : Sheet R (q+1) j)
    (B : Set (Sheet R (j+1) q)) :=
  ∃ U, Act M.isotopy T U ∧ Marked J b U ∧ ∀ G ∈ B, Regular G U

/-- Use compactness of the wall to choose a thin open tube avoiding the obstacle. Translate in its disk coordinate by one regular value for all belts. -/
lemma single (D : Model J b) {T : Sheet R (q+1) j} (h : Marked J b T)
    (dim : q+j = d) {B : Set (Sheet R (j+1) q)} (fin : B.Finite)
    (marks : ∀ F ∈ B, Marked J b F) {K : Set R.W.X} (cl : IsClosed K)
    (dis : Disjoint (range (axis T)) K) :
    ∃ M : Motion J b, Supported M.isotopy K ∧
      (∀ x : level J.h b, x.val ∉ range T → ∀ t, M.e (x,t) = (x,t)) ∧
      PositionedSheet M T B := by
  let := (show CompactSpace (HandleData.Sphere (q+1)) from Surgery.Radial.sphereCompact)
  let := (show CompactSpace (Disk j) from Surgery.Radial.ballCompact)
  let O := (lift D h ⁻¹' interior (range (lift D h))) ∩ T ⁻¹' Kᶜ
  have op : IsOpen O := (isOpen_interior.preimage (lift_emb D h).continuous).inter
    (cl.isOpen_compl.preimage h.1.continuous)
  have good (p : Wall (q+1) j) (hp : p ∈ Oᶜ) : 0 < ‖p.2.val‖ := by
    apply norm_pos_iff.mpr
    intro eq
    have e : p = (p.1,Crossing.disk 0) :=
      Prod.ext rfl (Subtype.ext (eq.trans disk_zero.symm))
    apply hp
    rw [e]
    exact ⟨room D h dim _,disjoint_left.mp dis (mem_range_self p.1)⟩
  obtain ⟨δ,hδ,lb⟩ := op.isClosed_compl.isCompact.exists_forall_le'
    (f := fun p => ‖p.2.val‖) (by fun_prop) good
  obtain ⟨ρ,pos,lt⟩ := exists_between (show 0 < min δ 1 / 2 by positivity)
  have small : ρ * 2 < min δ 1 := (lt_div_iff₀ (by norm_num : (0:ℝ) < 2)).mp lt
  let C := {p : Wall (q+1) j | ‖p.2.val‖ ≤ ρ * 2}
  have sub : C ⊆ O := by
    intro p hp
    by_contra hn
    exact (lt_min_iff.mp small).1.not_ge ((lb p hn).trans hp)
  have cp : IsCompact C := (isClosed_le (by fun_prop) continuous_const).isCompact
  obtain ⟨w,A,ar,chart⟩ := scaledTube D h pos (lt_min_iff.mp small).2.le
    (fun p hp => (sub hp).1)
  have part (p) : (A.chart p).val ∈ T '' C := by
    obtain ⟨v,hv,e⟩ := chart p
    refine ⟨(p.1,v),?_,e.symm⟩
    change ‖v.val‖ ≤ ρ * 2
    rw [hv,norm_smul,Real.norm_eq_abs,abs_of_pos pos,← ar]
    exact mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp p.2.property).le pos.le
  let π : R.W.X → V j := Function.extend T (fun p => p.2.val) 0
  have read (p) : π (T p) = p.2.val := h.1.injective.extend_apply _ _ _
  have lim : Tendsto (fun z : V j => ρ⁻¹ • z) (𝓝 0) (𝓝 0) := by
    simpa using (show Continuous (fun z : V j => ρ⁻¹ • z) by fun_prop).tendsto 0
  obtain ⟨ε,pe,all⟩ := Metric.nhds_basis_ball.mem_iff.mp (lim.eventually (translations j))
  have ae : ∀ᵐ z ∂volume, ∀ F ∈ B, GoodValue (π ∘ axis F) z :=
    (ae_ball_iff fin.countable).mpr fun F _ => genericValue _
  obtain ⟨z,hz,reg⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (Metric.measure_ball_pos (volume : Measure (V j)) 0 pe).ne' (ae_restrict_of_ae ae)
  obtain ⟨S,trans⟩ := all hz
  obtain ⟨M,off,act⟩ := S.extend A A.large
  have fixed (x : level J.h b) (hx : x.val ∉ T '' C) : ∀ t, M.e (x,t) = (x,t) :=
    off x (by rintro ⟨p,rfl⟩; exact hx (part p))
  refine ⟨M,⟨T '' C,cp.image h.1.continuous,(image_subset_range _ _).trans h.2.1,
    disjoint_left.mpr ?_,fun x hx t => congrArg Prod.fst (fixed x hx t)⟩,
    fun x hx => fixed x (fun m => hx (image_subset_range _ _ m)),?_⟩
  · rintro _ ⟨p,hp,rfl⟩
    exact (sub hp).2
  obtain ⟨U,au,hu⟩ := marked M.isotopy T h
  refine ⟨U,au,hu,fun F hf => regular_of_value D (marks F hf) hu dim π z (reg F hf) ?_⟩
  have ball : Metric.ball (0 : V j) A.radius ∈ 𝓝 0 :=
    Metric.ball_mem_nhds _ (zero_lt_one.trans A.large)
  filter_upwards [lim.eventually trans,lim ball,disk_near] with v hv vb vd
  intro s
  let p : Tube (q+1) j A.radius := (s,⟨ρ⁻¹ • v,vb⟩)
  have e : (A.chart p).val = T (s,Crossing.disk v) := by
    obtain ⟨u,eu,ec⟩ := chart p
    rw [ec]
    exact congrArg T (Prod.ext rfl (Subtype.ext (eu.trans ((smul_inv_smul₀ pos.ne' v).trans vd.symm))))
  obtain ⟨x,hx,move⟩ := au (s,Crossing.disk v)
  have ex : x = A.chart p := Subtype.ext (hx.trans e.symm)
  subst x
  obtain ⟨u,eu,ec⟩ := chart (S.act A.large (p,1)).1
  rw [← move,show M.isotopy.move (A.chart p,1) = _ from act (p,1),ec,read]
  change u.val = _
  rw [eu]
  change ρ • (S.e (ρ⁻¹ • v,1)).1 = _
  change (S.e (ρ⁻¹ • v,1)).1 = ρ⁻¹ • v + ρ⁻¹ • z at hv
  rw [hv,smul_add,smul_inv_smul₀ pos.ne',smul_inv_smul₀ pos.ne']

/-- Each motion preserves its own wall setwise and fixes every other wall pointwise. Thus composition preserves all the chosen endpoints. -/
lemma family (D : Model J b) (dim : q+j = d)
    {B : Set (Sheet R (j+1) q)} (fin : B.Finite) (marks : ∀ F ∈ B, Marked J b F)
    (A : Set (Sheet R (q+1) j)) (fa : A.Finite) (ma : ∀ T ∈ A, Marked J b T)
    (apart : ∀ T ∈ A, ∀ U ∈ A, ∀ p v, T p = U v → T = U) :
    ∃ M : Motion J b,
      (∀ x : level J.h b, (∀ T ∈ A, x.val ∉ range T) → ∀ t, M.e (x,t) = (x,t)) ∧
      ∀ T ∈ A, PositionedSheet M T B := by
  induction A,fa using Set.Finite.induction_on with
  | empty =>
    exact ⟨⟨Homeomorph.refl _,fun _ _ _ _ _ _ => Iff.rfl,fun _ => rfl,fun _ => rfl,
      ⟨∅,isCompact_empty,fun _ _ _ => rfl⟩⟩,fun _ _ _ => rfl,by simp⟩
  | @insert T A ht fa ih =>
    obtain ⟨M,_,off,m⟩ := single D (ma T (.inl rfl)) dim fin marks isClosed_empty
      (disjoint_empty _)
    obtain ⟨N,out,n⟩ := ih (fun U h => ma U (.inr h))
      (fun U h V k => apart U (.inr h) V (.inr k))
    have sep (U) (hu : U ∈ A) (p v) (eq : T p = U v) : False :=
      ht ((apart T (.inl rfl) U (.inr hu) p v eq).symm ▸ hu)
    refine ⟨M.thenDo N,fun x hx t => ?_,?_⟩
    · exact (congrArg N.e (off x (hx T (.inl rfl)) t)).trans
        (out x (fun U h => hx U (.inr h)) t)
    rintro U (rfl|hu)
    · obtain ⟨V,a,hV,reg⟩ := m
      refine ⟨V,fun p => ?_,hV,reg⟩
      obtain ⟨x,hx,e⟩ := a p
      let y := M.e (x,1)
      have my : y.1.val ∈ range U := by
        by_contra hn
        have eq : M.e y = y := off y.1 hn y.2
        have ey : y = (x,1) := M.e.injective eq
        exact hn ⟨p,by rw [ey]; exact hx.symm⟩
      have same : N.e y = y := out y.1 (by
        rintro G hg ⟨v,hv⟩
        obtain ⟨w,hw⟩ := my
        exact sep G hg w v (hw.trans hv.symm)) y.2
      exact ⟨x,hx,(congrArg (fun z : Track J b => z.1.val) same).trans e⟩
    obtain ⟨V,a,hV,reg⟩ := n U hu
    refine ⟨V,fun p => ?_,hV,reg⟩
    obtain ⟨x,hx,e⟩ := a p
    have eq := off x (by rintro ⟨w,hw⟩; exact sep U hu w p (hw.trans hx)) 1
    exact ⟨x,hx,(congrArg (fun z : Track J b => (N.e z).1.val) eq).trans e⟩

theorem upper : upperType := by
  intro d q r R J W _ _ _ dim _ _ _ _ D
  have h := (Longitude.markedWalls W.high).1
  obtain ⟨M,off,done⟩ := family D (by omega : q+(r+1) = d)
    (Longitude.finiteWalls W.low).2 (Longitude.markedWalls W.low).2
    W.nextFeet (footFacts W.high).1 h (footFacts W.high).2
  let := (show CompactSpace (HandleData.Sphere (q+1)) from Surgery.Radial.sphereCompact)
  let := (show CompactSpace (Disk (r+1)) from Surgery.Radial.ballCompact)
  refine ⟨M.isotopy,⟨⋃ T ∈ W.nextFeet, range T,
    (footFacts W.high).1.isCompact_biUnion fun T ht => isCompact_range (h T ht).1.continuous,
    iUnion₂_subset fun T ht => (h T ht).2.1,disjoint_empty _,?_⟩,done⟩
  exact fun x hx t => congrArg Prod.fst (off x (fun T ht m => hx (mem_iUnion₂.mpr ⟨T,ht,m⟩)) t)

theorem extra : extraType := by
  intro d q r R J W _ _ _ dim _ _ _ _ D T h dis
  let := R.W.smooth.topologicalManifold.hausdorff
  let := (show CompactSpace (HandleData.Sphere (q+1)) from Surgery.Radial.sphereCompact)
  have cl : IsClosed (Axes W) := (Longitude.finiteWalls W.high).1.isClosed_biUnion
    fun F hf => (isCompact_range (Longitude.embeddedAxis
      ((Longitude.markedWalls W.high).1 F hf).1).continuous).isClosed
  obtain ⟨M,supp,_,reg⟩ := single D h (by omega) (Longitude.finiteWalls W.low).2
    (Longitude.markedWalls W.low).2 cl dis
  exact ⟨M.isotopy,supp,reg⟩

end IndexGeometry.TOP08.LayerPosition
