import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Orientations.Boundary
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.RoundingCenterSigns
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.AtlasComparison
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.STraceFrames

noncomputable section
open scoped Manifold ContDiff Topology Classical
open Set JointTopology.HandleData IndexGeometry.GEO12 IndexGeometry.TOP08.Geometry
open SmoothManifolds.OrientationData JointTopology.Surgery.TraceCharts
open Filter Topology
namespace IndexGeometry.TOP08.Surgery.Rounding.CenterSigns
variable {M : Geometry.Space} {p q : ℕ} {A : Datum M p q} {G : Germs A}
    (P : Presentation A G)

lemma meet {c : M × unitInterval} {h : D p × D q}
    (e : cylinder A c = block A h) :
    ∃ z : Foot p q, c = (A.a z,1) ∧ h = (edge z.1,z.2) := by
  let F : Trace A → Prop := Quot.lift
    (Sum.elim (fun y => c = y) (fun b => ∃ z : Foot p q, c = (A.a z,1) ∧ b = (edge z.1,z.2)))
    (by
      rintro _ _ ⟨z,rfl,rfl⟩
      apply propext
      refine ⟨fun he => ⟨z,he,rfl⟩, ?_⟩
      rintro ⟨w,hw,eq⟩
      have : z = w := Prod.ext (Subtype.ext (congrArg (fun a : D p × D q => a.1.val) eq))
        (congrArg (fun a : D p × D q => a.2) eq)
      subst w
      exact hw)
  exact (congrArg F e).mp (show F (cylinder A c) from rfl)

lemma attached (A : Datum M p q) (z : Foot p q) :
    cylinder A (A.a z,1) = block A (edge z.1,z.2) :=
  Quot.sound ⟨z,rfl,rfl⟩

lemma norm_edge (x : S p) : ‖(edge x).val‖ = 1 :=
  mem_sphere_zero_iff_norm.mp x.property

variable {n : ℕ} {s : Set (SmoothManifolds.ModelData.Euclidean n)} {x : s}
lemma casesPlot {f : s → Trace A} (h : tracePlots A G s f x) :
    oldSmooth A s f x ∨ newSmooth A s f x ∨ wallSmooth A s f x ∨
    (∃ z : RingFace p q, f x = block A (edge z.1,edge z.2)) ∨
    ∃ c : M × unitInterval, c.1 ∈ M.model.boundary M ∧ f x = cylinder A c := by
  rcases h with a|a|a|⟨g,r,t,_,hr,_,he⟩|⟨top,g,r,t,_,hr,_,he⟩
  · exact .inl a
  · exact .inr (.inl a)
  · exact .inr (.inr (.inl a))
  · refine .inr (.inr (.inr (.inl ⟨g x,?_⟩)))
    have hc := he.self_of_nhds.2.2
    simp only [hr,ray,zero_mul] at hc
    rcases hc with ⟨v,u,hv,hu,e⟩|⟨b,hb,hd,e⟩
    · have eg := G.agrees (g x,v) (edge (g x).2) (by simp [hv,edge])
      have eu : u = 1 := Subtype.ext (by simpa using hu)
      rw [e,eg,eu]
      exact attached A (_, _)
    · rw [e]
      exact congrArg (block A) (Prod.ext (Subtype.ext (by simpa [edge] using hb))
        (Subtype.ext (by simpa [edge] using hd)))
  · have hc := he.self_of_nhds.2.2
    simp only [hr,ray,zero_mul,sideCorner,G.product.zero] at hc
    obtain ⟨u,_,e⟩ := hc
    exact .inr (.inr (.inr (.inr ⟨_,G.full ▸ mem_range_self (g x),e⟩)))

open JointTopology.Surgery.Radial

lemma blockForward {f : s → D p × D q} (hf : (f x).2 = center q)
    (h : handlePlots _ _ s f x) : tracePlots A G s (block A ∘ f) x := by
  by_cases ht : ‖(f x).1.val‖ < 1
  · exact .inr (.inl ⟨f,ht,h,.rfl⟩)
  have hu := le_antisymm (f x).1.property (le_of_not_gt ht)
  let v := fun t => (f t).1.val
  have hn : v x ≠ 0 := norm_ne_zero_iff.mp (hu ▸ one_ne_zero) 
  let a : s → S p := fun t => if he : v t ≠ 0 then
    ⟨normalizeV (v t),mem_sphere_zero_iff_norm.mpr (normalizeV_norm he)⟩
    else ⟨v x,mem_sphere_zero_iff_norm.mpr hu⟩
  obtain ⟨hv,hw⟩ : Good x v ∧ Good x (fun t => (f t).2.val) := goodPair.mp h
  have hn' := (goodContinuous hv).eventually (isOpen_ne_fun continuous_id
    (continuous_const (y := (0 : V (p+1)) )) |>.eventually_mem hn)
  refine .inr (.inr (.inl ⟨fun t => (a t,(f t).2),fun t => 1 - ‖v t‖,
    by simp [hf,center],sub_eq_zero.mpr hu.symm,?_,?_⟩))
  · apply goodPair.mpr
    refine ⟨?_,goodPair.mpr ⟨hw,(hv.norm hn).oneSub⟩⟩
    refine (ambientCongr id (f := fun t => normalizeV (v t)) (g := fun t => (a t).val)
      ?_).mp (hv.normalized hn)
    filter_upwards [hn'] with t h using by simp [a,show v t ≠ 0 from h]
  · filter_upwards [hn'] with t h
    refine .inr ⟨(f t).1,?_,rfl⟩
    change v t = (1 - (1 - ‖v t‖)) • (a t).val
    have hne : v t ≠ 0 := h
    simp [a,hne,normalizeV,smul_smul,norm_ne_zero_iff.mpr hne]

lemma insideA (z : Foot p q) : A.a z ∉ M.model.boundary M :=
  disjoint_left.mp M.model.disjoint_interior_boundary (A.inside (mem_range_self z))

lemma blockMatch (hb : IsClosedEmbedding (block A)) (b : D p) :
    matchesAt (ambient handleVal) (charts P.W.presentation) (P.body ∘ block A)
      (b,center q) := by
  intro m s f x ex
  refine Iff.trans ?_ (P.traceAtlas _ m s (block A ∘ f) x rfl)
  constructor
  · exact blockForward (congrArg Prod.snd ex)
  intro h
  rcases casesPlot h with ⟨g,ho,_,_,e⟩|⟨g,_,hg,e⟩|⟨z,u,_,_,hg,e⟩|⟨z,e⟩|⟨c,hc,e⟩
  · obtain ⟨z,hz,_⟩ := meet e.eq_of_nhds.symm
    exact (ho (congrArg Prod.snd hz) ⟨z,(congrArg Prod.fst hz).symm⟩).elim
  · exact (ambientCongr handleVal (f := g) (g := f)
      (e.mono fun _ he => hb.injective he.symm)).mp hg
  · obtain ⟨ha,hd⟩ := goodPair.mp hg
    obtain ⟨hd,hu⟩ := goodPair.mp hd
    refine (ambientCongr id (f := fun t => ((1-u t) • (z t).1.val,(z t).2.val))
      (g := handleVal ∘ f) ?_).mp (goodPair.mpr ⟨hu.oneSub.smul ha,hd⟩)
    filter_upwards [e] with t ht
    rcases ht with ⟨w,hw,he⟩|⟨w,hw,he⟩
    · obtain ⟨a,hc,he'⟩ := meet he.symm
      have ez := A.embedding.injective (congrArg Prod.fst hc)
      have eu : u t = 0 := by
        have : w.val = 1 := congrArg (fun a : M × unitInterval => a.2.val) hc
        linarith
      simp [Function.comp_apply,he',eu,ez,handleVal,edge]
    · simp [Function.comp_apply,hb.injective he,handleVal,hw]
  · have et := (congrArg Prod.snd (ex.symm.trans (hb.injective e)))
    have hn := congrArg (fun a : D q => ‖a.val‖) et
    simp only [norm_edge,center,norm_zero,zero_ne_one] at hn
  · obtain ⟨z,hz,_⟩ := meet e.symm
    exact (insideA (A := A) z (by rw [hz] at hc; exact hc)).elim

lemma diameter (hb : IsClosedEmbedding (block A))
    {r : ∀ z, DeterminantRay P.W.presentation (P.body (block A z))}
    (hr : Along P.W.presentation (P.body ∘ block A) r) (a b : D p) :
    ∃ R T, IsParamFrame P.W.presentation handleVal (P.body ∘ block A) (a,center q) R ∧
      IsParamFrame P.W.presentation handleVal (P.body ∘ block A) (b,center q) T ∧
      ∃ u, r (a,center q) = readFrame P.W.presentation _ R u ∧
        r (b,center q) = readFrame P.W.presentation _ T u := by
  let path : unitInterval → D p × D q := fun t =>
    (⟨(1-t.val) • a.val + t.val • b.val, by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr t.property.2),
        Real.norm_of_nonneg t.property.1]
      exact (add_le_add (mul_le_of_le_one_right (sub_nonneg.mpr t.property.2) a.property)
        (mul_le_of_le_one_right t.property.1 b.property)).trans (by simp)⟩,center q)
  have dim : Module.finrank ℝ (V (p+1) × V (q+1)) = P.W.dim := by
    simp [V,Module.finrank_prod,P.traceDim,A.dim]; omega
  obtain ⟨T,hT,u,et,R,hR,er⟩ := transferRead handleEmb
    (P.body.isEmbedding.comp hb.isEmbedding) handleUnique dim hr path
    (by unfold path; fun_prop) (x := (a,center q)) (y := (b,center q))
    (Prod.ext (Subtype.ext (by simp [path])) rfl)
    (Prod.ext (Subtype.ext (by simp [path])) rfl) (fun t => blockMatch P hb (path t).1)
    (fun u => ∃ R, IsParamFrame P.W.presentation handleVal (P.body ∘ block A) (a,center q) R ∧
      r (a,center q) = readFrame P.W.presentation _ R u)
    (fun R hR _ he => ⟨R,hR,he⟩)
  exact ⟨R,T,hR,hT,u,er,et⟩

section Clock
variable {B : Datum M 0 q} (a : S 0)
def slice (B : Datum M 0 q) (a : S 0) : V (q+1) → M :=
  fun v => extend (M := M) B.a (a,v)

lemma slice_eq (v : D q) : slice B a v.val = B.a (a,v) := by
  simp [slice,extend,v.property]

lemma slice_data (B : Datum M 0 q) :
    ContMDiffAt 𝓘(ℝ,V (q+1)) M.model ∞ (slice B a) 0 ∧
    ∀ v, mfderiv 𝓘(ℝ,V (q+1)) M.model (slice B a) 0 v = splitting B a (0,v) := by
  have hn : cut 0 q ∈ 𝓝 (a, (0 : V (q+1))) :=
    (continuous_snd.continuousAt.norm.eventually
      (gt_mem_nhds (by simp : ‖(0 : V (q+1))‖ < 1))).mono fun _ h => le_of_lt h
  have hc := B.smooth.contMDiffAt hn
  have hi : ContMDiffAt 𝓘(ℝ,V (q+1)) (model 0 q) ∞
      (fun v : V (q+1) => (a,v)) 0 := contMDiffAt_const.prodMk contMDiffAt_id
  refine ⟨hc.comp _ hi,fun v => ?_⟩
  unfold slice
  rw [show (fun w => extend (M := M) B.a (a,w)) =
    extend (M := M) B.a ∘ (fun w => (a,w)) from rfl,
    mfderiv_comp _ (hc.mdifferentiableAt (by simp)) (hi.mdifferentiableAt (by simp))]
  have e := mfderiv_prodMk (x := (0 : V (q+1))) (I := 𝓘(ℝ,V (q+1))) (I' := 𝓘(ℝ,V 0)) (I'' := 𝓘(ℝ,V (q+1))) (f := fun _ => a) mdifferentiableAt_const mdifferentiableAt_id
  rw [mfderiv_const,mfderiv_id] at e
  change mfderiv (model 0 q) M.model (extend (M := M) B.a) (a,0) ((mfderiv 𝓘(ℝ,V (q+1)) (model 0 q) (fun v => (a,id v)) 0) v) = (mfderivWithin (model 0 q) M.model (extend (M := M) B.a) (cut 0 q) (a,0)) (0,v)
  rw [mfderivWithin_of_mem_nhds hn]
  unfold model
  rw [e]
  rfl

open SmoothManifolds.ModelData
lemma chart_deriv {F : V (q+1) → M} (h : ContMDiffAt 𝓘(ℝ,V (q+1)) M.model ∞ F 0) (v) :
    fderiv ℝ (extChartAt M.model (F 0) ∘ F) 0 v =
    mfderiv 𝓘(ℝ,V (q+1)) M.model F 0 v := by
  have md := h.mdifferentiableAt (by simp)
  simp only [mfderiv,ite_eq_left md,writtenInExtChartAt,modelWithCornersSelf_coe,
    range_id,fderivWithin_univ,extChartAt_model_space_eq_id]
  rfl

open IndexGeometry.TOP08.Atlas
lemma plotComp {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : s → E} {g : s → F}
    (h : Good x f) (H : E → F) (hd : ∀ᶠ y in 𝓝 (f x), ContDiffAt ℝ ∞ H y)
    (he : H ∘ f =ᶠ[𝓝 x] g) : Good x g := by
  obtain ⟨U,hs,ho,hx⟩ := mem_nhds_iff.mp hd
  exact Plot.comp (g := f) h ho hx (fun y hy => (show ContDiffAt ℝ ∞ H y from
    hs hy).contDiffWithinAt) he

lemma slicePlot (B : Datum M 0 q) {g : s → D q} (hg : g x = center q) :
    Good x (fun t => (g t).val) ↔ charts M.presentation s (fun t => B.a (a,g t)) x := by
  let F := slice B a
  let H := extChartAt M.model (F 0) ∘ F
  have sm : ∀ᶠ v in 𝓝 0, ContDiffAt ℝ ∞ H v := by
    filter_upwards [((slice_data a B).1.continuousAt.eventually
      ((chartAt (ModelSpace M.dim M.kind) (F 0)).open_source.mem_nhds (mem_chart_source _ _))),
      continuousAt_id.norm.eventually (gt_mem_nhds (show ‖(0 : V (q+1))‖ < 1 by simp))]
      with v hv h
    have hn : cut 0 q ∈ 𝓝 (a,v) :=
      (continuous_snd.continuousAt.norm.eventually (gt_mem_nhds h)).mono fun _ t => le_of_lt t
    have sf : ContMDiffAt 𝓘(ℝ,V (q+1)) M.model ∞ F v :=
      (B.smooth.contMDiffAt hn).comp v (contMDiffAt_const.prodMk contMDiffAt_id)
    exact ((contMDiffAt_extChartAt' hv).comp v sf).contDiffAt
  have e : (fun t => B.a (a,g t)) = F ∘ (fun t => (g t).val) :=
    funext fun t => (slice_eq a (g t)).symm
  rw [e]
  let v := fun t => (g t).val
  have ez : v x = 0 := by simp [v,hg,center]
  have eq : extChartAt M.model ((F ∘ v) x) ∘ (F ∘ v) = H ∘ v := by
    change extChartAt M.model (F (v x)) ∘ _ = _
    rw [ez]; rfl
  constructor
  · intro h
    apply chartPlot (g := F ∘ v)
    · exact ContinuousAt.comp (f := v) (g := F) (by rw [ez]; exact (slice_data a B).1.continuousAt)
        (goodContinuous h)
    rw [eq]
    exact plotComp (f := v) h H (ez.symm ▸ sm) .rfl
  intro h
  have cv : ContinuousAt v x := by
    have k : ContinuousAt (fun t => (a,g t)) x :=
      B.embedding.toIsInducing.continuousAt_iff.mpr (by rw [← e] at h; exact h.1)
    exact continuousAt_subtype_val.comp k.snd
  have hc := plotChart h
  change Plot (extChartAt M.model ((F ∘ v) x) ∘ (F ∘ v)) x at hc
  rw [eq] at hc
  have hi : (fderiv ℝ H 0).IsInvertible := by
    have inj : Function.Injective (fderiv ℝ H 0).toLinearMap := by
      intro y z he
      change fderiv ℝ H 0 y = fderiv ℝ H 0 z at he
      unfold H F at he
      have e1 := (chart_deriv (slice_data a B).1 y).trans ((slice_data a B).2 y)
      have e2 := (chart_deriv (slice_data a B).1 z).trans ((slice_data a B).2 z)
      exact congrArg (fun t : V 0 × V (q+1) => t.2) ((splitting B a).injective (e1.symm.trans (he.trans e2)))
    have bij := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (fderiv ℝ H 0).toLinearMap) (by simp [V,Euclidean,B.dim])).mp inj
    exact ⟨(LinearEquiv.ofBijective _ ⟨inj,bij⟩).toContinuousLinearEquiv,rfl⟩
  obtain ⟨L,hL⟩ := hi
  have d := sm.self_of_nhds
  have df : HasFDerivAt H (L : _ →L[ℝ] _) 0 := hL.symm ▸ (d.differentiableAt (by simp)).hasFDerivAt
  let j := d.toOpenPartialHomeomorph H df (by simp)
  have hj : 0 ∈ j.source := d.mem_toOpenPartialHomeomorph_source df (by simp)
  apply plotComp (f := H ∘ v) hc j.symm
  · rw [Function.comp_apply,ez]
    have ht : H 0 ∈ j.target := j.map_source hj
    have ct : Tendsto j.symm (𝓝 (H 0)) (𝓝 0) := by
      simpa only [show j.symm (H 0) = 0 from j.left_inv hj] using j.symm.continuousAt ht |>.tendsto
    have inv := (d.continuousAt_fderiv (by simp)).eventually
      (ContinuousLinearMap.IsInvertible.eventually_nhds (show (fderiv ℝ H 0).IsInvertible from ⟨L,hL⟩))
    filter_upwards [j.open_target.eventually_mem ht,ct.eventually sm,ct.eventually inv]
      with y hy hs hi
    obtain ⟨K,hk⟩ := hi
    apply j.contDiffAt_symm (f₀' := K) hy _ hs
    rw [hk]
    exact (hs.differentiableAt (by simp)).hasFDerivAt
  · filter_upwards [cv.eventually (j.open_source.eventually_mem (ez.symm ▸ hj))]
      with t ht using j.left_inv ht

def clock (B : Datum M 0 q) (a : S 0) (y : unitInterval × D q) : M × unitInterval :=
  (B.a (a,y.2),y.1)
def timeVal (y : unitInterval × D q) := (y.1.val,y.2.val)

variable {J : Germs B} (Q : Presentation B J)
lemma clockMatch (hc : IsClosedEmbedding (cylinder B)) (t : unitInterval) :
    matchesAt (ambient timeVal) (charts Q.W.presentation) (Q.body ∘ cylinder B ∘ clock B a)
      (t,center q) := by
  intro m s f x ex
  refine Iff.trans ?_ (Q.traceAtlas _ m s (cylinder B ∘ clock B a ∘ f) x rfl)
  have ef : (f x).2 = center q := congrArg Prod.snd ex
  constructor
  · intro h
    obtain ⟨ht,hd⟩ : Good x (fun y => (f y).1.val) ∧ Good x (fun y => (f y).2.val) :=
      goodPair.mp h
    by_cases he : (f x).1 = 1
    · refine .inr (.inr (.inl ⟨fun y => (a,(f y).2), fun y => -(1-(f y).1.val),
        by simp [ef,center],by simp [he],?_,?_⟩))
      · exact goodPair.mpr ⟨⟨univ,isOpen_univ,mem_univ _,fun _ => a.val,contDiffOn_const,.rfl⟩,
          goodPair.mpr ⟨hd,ht.oneSub.neg⟩⟩
      · exact Eventually.of_forall fun y => .inl ⟨(f y).1,by ring,rfl⟩
    · exact .inl ⟨clock B a ∘ f,fun eq => (he eq).elim,
        fun h => (insideA (A := B) _ h).elim,
        ⟨(slicePlot a B ef).mp hd,ht⟩,.rfl⟩
  intro h
  rcases casesPlot h with ⟨g,_,_,hg,e⟩|⟨g,hn,_,e⟩|⟨z,u,_,uz,hg,e⟩|⟨z,e⟩|⟨c,hd,e⟩
  · have eq : g =ᶠ[𝓝 x] clock B a ∘ f := e.mono fun _ h => hc.injective h.symm
    exact goodPair.mpr ⟨(ambientCongr Subtype.val (eq.fun_comp Prod.snd)).mp hg.2,
      (slicePlot a B ef).mpr ((JointTopology.DGlue.chartsCongr _ (eq.fun_comp Prod.fst)).mp hg.1)⟩
  · obtain ⟨w,_,ew⟩ := meet e.eq_of_nhds
    rw [ew,norm_edge] at hn
    exact (lt_irrefl _ hn).elim
  · obtain ⟨_,hd⟩ := goodPair.mp hg
    obtain ⟨hd,hu⟩ := goodPair.mp hd
    refine (ambientCongr id (f := fun y => (1 - -u y,(z y).2.val))
      (g := timeVal ∘ f) ?_).mp (goodPair.mpr ⟨hu.neg.oneSub,hd⟩)
    filter_upwards [e,(goodContinuous hu).eventually (gt_mem_nhds (show u x < 1 by rw [uz]; norm_num))] with y hy hyu
    rcases hy with ⟨w,hw,he⟩|⟨w,hw,he⟩
    · have eq := hc.injective he
      have ez : (a,(f y).2) = z y := B.embedding.injective (congrArg Prod.fst eq)
      have ew : (f y).1 = w := congrArg Prod.snd eq
      simp [Function.comp_apply,timeVal,← ez,ew,hw]
    · obtain ⟨b,eb,eb'⟩ := meet he
      have ez : (a,(f y).2) = b := B.embedding.injective (congrArg Prod.fst eb)
      have ew : (f y).1 = 1 := congrArg Prod.snd eb
      have ed : (z y).2 = (f y).2 := by rw [ez.symm] at eb'; exact congrArg Prod.snd eb'
      have en : ‖w.val‖ = 1 := by
        rw [show w = edge b.1 from congrArg Prod.fst eb',norm_edge]
      rw [hw,norm_smul,show ‖(z y).1.val‖ = 1 from norm_edge _,mul_one,Real.norm_eq_abs] at en
      rw [abs_of_pos (sub_pos.mpr hyu)] at en
      have hu' : u y = 0 := by linarith
      simp [Function.comp_apply,timeVal,hu',ew,ed]
  · obtain ⟨w,ew,ew'⟩ := meet e
    have ez : (a,(f x).2) = w := B.embedding.injective (congrArg Prod.fst ew)
    rw [← ez,ef] at ew'
    have hh := congrArg (fun z : D 0 × D q => ‖z.2.val‖) ew'
    simp [norm_edge,center] at hh
  · have eq := hc.injective e
    rw [← eq] at hd
    exact (insideA (A := B) _ hd).elim

lemma timeEmb : IsEmbedding (@timeVal q) :=
  IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal
lemma timeUnique : UniqueDiffOn ℝ (range (@timeVal q)) := by
  change UniqueDiffOn ℝ (range (Prod.map (fun t : unitInterval => t.val) (fun v : D q => v.val)))
  rw [range_prodMap,Subtype.range_val,Subtype.range_val_subtype]
  refine (uniqueDiffOn_Icc zero_lt_one).prod ?_
  simpa only [Metric.closedBall,dist_zero_right] using
    uniqueDiffOn_convex (convex_closedBall (0 : V (q+1)) 1)
      ⟨0,mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds _ zero_lt_one)⟩

lemma clockEmb (B : Datum M 0 q) : IsEmbedding (clock B a) :=
  (B.embedding.prodMap IsEmbedding.id).comp
    ((Homeomorph.prodComm _ _).isEmbedding.comp (IsEmbedding.id.prodMap (isEmbedding_prodMkRight a)))

abbrev clockMap (a : S 0) (Q : Presentation B J) := Q.body ∘ cylinder B ∘ clock B a

lemma timeTransport (hc : IsClosedEmbedding (cylinder B))
    {l : ∀ z, DeterminantRay Q.W.presentation (Q.body (cylinder B z))}
    (hl : Along Q.W.presentation (Q.body ∘ cylinder B) l) :
    ∃ R T, IsParamFrame Q.W.presentation timeVal (clockMap a Q) (0,center q) R ∧
      IsParamFrame Q.W.presentation timeVal (clockMap a Q) (1,center q) T ∧
      ∃ u, l (core B a,0) = readFrame Q.W.presentation _ R u ∧
        l (core B a,1) = readFrame Q.W.presentation _ T u := by
  have dim : Module.finrank ℝ (ℝ × V (q+1)) = Q.W.dim := by
    simp [V,Module.finrank_prod,Q.traceDim,B.dim]; omega
  obtain ⟨T,hT,u,et,R,hR,er⟩ := transferRead timeEmb
    ((Q.body.isEmbedding.comp hc.isEmbedding).comp (clockEmb a B)) timeUnique dim
    (hl.comp (clockEmb a B).continuous) (fun t => (t,center q))
    (by fun_prop) rfl rfl (clockMatch a Q hc)
    (fun u => ∃ R, IsParamFrame Q.W.presentation timeVal (clockMap a Q) (0,center q) R ∧
      l (core B a,0) = readFrame Q.W.presentation _ R u)
    (fun R hR _ he => ⟨R,hR,he⟩)
  exact ⟨R,T,hR,hT,u,er,et⟩

open GEO12.Atlas SmoothManifolds
lemma faceCoord {W : Geometry.Space} {w : W} (h : w ∈ W.model.boundary W) :
    ∃ i : Fin W.dim, i.val + 1 = W.dim ∧ (chart W w w).val i = 0 ∧
      ∀ y, 0 ≤ (chart W w y).val i := by
  rw [IndexGeometry.TOP08.Atlas.boundary] at h
  have hh := (intrinsicBoundary_iff_chart W.presentation (chart W w)
    (W.compatible (chart_mem_atlas _ w)) w (mem_chart_source _ _)).mp h
  suffices ∀ {n : ℕ} {k : ModelKind} (v : ModelData.ModelSpace n k), v.val ∈ modelFace n k →
      ∃ i : Fin n, i.val + 1 = n ∧ v.val i = 0 ∧ ∀ y : ModelData.ModelSpace n k, 0 ≤ y.val i by
    obtain ⟨i,hi,he,hp⟩ := this _ hh
    exact ⟨i,hi,he,fun y => hp _⟩
  rintro (_|n) (_|_) v hv <;> try contradiction
  exact ⟨Fin.last n,rfl,hv,fun y => y.property⟩

lemma timeRange {v : ℝ × V (q+1)} (hv : 0 ≤ v.1) (U : Set (ℝ × V (q+1)))
    (hU : ∀ᶠ y in 𝓝 ((0,center q) : unitInterval × D q), timeVal y ∈ U) :
    ∀ᶠ t in 𝓝[≥] (0:ℝ), t • v ∈ U := by
  have hh : U ∈ 𝓝[range timeVal] (timeVal ((0,center q) : unitInterval × D q)) := by
    rw [← timeEmb.map_nhds_eq]
    exact hU
  have ht : Tendsto (fun t : ℝ => t • v) (𝓝[≥] 0) (𝓝 (0 : ℝ × V (q+1))) := by
    simpa using (show Continuous (fun t : ℝ => t • v) by fun_prop).continuousWithinAt
      (s := Ici 0) (x := 0) |>.tendsto
  apply (tendsto_nhdsWithin_iff.mpr ⟨ht,?_⟩ : Tendsto _ _ (𝓝[range timeVal] 0)) hh
  filter_upwards [self_mem_nhdsWithin,(continuous_fst.tendsto _ |>.comp ht).eventually (gt_mem_nhds zero_lt_one),
    ((continuous_snd.norm.tendsto _).comp ht).eventually (gt_mem_nhds (by simp : ‖(0 : V (q+1))‖ < 1))] with t ht' h1 h2
  exact ⟨(⟨_,mul_nonneg ht' hv,le_of_lt h1⟩,⟨_,le_of_lt h2⟩),rfl⟩

abbrev Start (a : S 0) (Q : Presentation B J) := bottom J Q (core B a)
lemma startFrame (hc : IsClosedEmbedding (cylinder B)) (hb : Embedding M Q.W (bottom J Q))
    {R} (hr : IsParamFrame Q.W.presentation timeVal (clockMap a Q) (0,center q) R) :
    Outward Q.W (Start a Q) ((tangentEquiv Q.W _).symm (R (-1,0))) ∧
    ∀ v, R (0,v) = tangentEquiv Q.W (Start a Q)
      (mfderiv M.model Q.W.model (bottom J Q) (core B a) (splitting B a (0,v))) := by
  let w := Start a Q
  let c := chart Q.W w
  have hm := Q.W.compatible (chart_mem_atlas _ w)
  have hw : w ∈ c.source := mem_chart_source _ _
  obtain ⟨H,hH,eH⟩ := chartExtension timeEmb.continuous timeEmb.injective (clockMatch a Q hc 0)
    c hm hw
  have d : DifferentiableAt ℝ H 0 := hH.differentiableAt (by simp)
  have eq : ∀ v, coords Q.W w (R v) = fderiv ℝ H 0 v :=
    hr c hm hw (coords Q.W w) (coordinateDerivationEquiv_isChartCoordinates _ _ _ hm hw) H d eH
  constructor
  · have bd : w ∈ Q.W.model.boundary Q.W := by
      rw [Q.boundary]; exact .inl (.inl ⟨core B a,rfl⟩)
    obtain ⟨i,hi,hi0,hip⟩ := faceCoord bd
    have hn (v : ℝ × V (q+1)) (hv : 0 ≤ v.1) : 0 ≤ fderiv ℝ H 0 v i := by
      have hd : HasDerivAt (fun t : ℝ => t • v) v 0 := by simpa using (hasDerivAt_id' (0:ℝ)).smul_const v
      have der := d.hasFDerivAt.comp_hasDerivAt_of_eq 0 hd (by simp)
      have hp := hasDerivWithinAt_pi.mp (der.hasDerivWithinAt (s := Ici 0)) i
      apply neg_nonpos.mp
      apply JointTopology.DGlue.slopeNonpos hp.neg
      have h0 : H 0 i = 0 := (congrFun eH.self_of_nhds i).trans hi0
      have ht := timeRange hv {u | 0 ≤ H u i} (eH.mono fun y he => by
        change 0 ≤ H (timeVal y) i; rw [he]; exact hip _)
      filter_upwards [ht] with t h
      simpa [Function.comp_apply,h0] using (neg_le_neg (show 0 ≤ H (t • v) i from h))
    refine ⟨bd,i,hi,?_⟩
    change coords Q.W w (R (-1,0)) i < 0
    rw [eq]
    obtain ⟨v,hv⟩ := ((coords Q.W w).surjective.comp R.surjective) (fun _ => -1)
    have hv' : fderiv ℝ H 0 v i = -1 := (congrFun (eq v) i).symm.trans (congrFun hv i)
    have hneg : v.1 < 0 := by by_contra! h; linarith [hn v h]
    have hh := hn (v + v.1 • ((-1,0) : ℝ × V (q+1))) (by simp)
    rw [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,hv'] at hh
    by_contra! h
    linarith [mul_nonpos_of_nonpos_of_nonneg hneg.le h]
  · intro v
    let F := bottom J Q ∘ slice B a
    have e0 : slice B a 0 = core B a := slice_eq a (center q)
    have eF : F 0 = w := congrArg (bottom J Q) e0
    have hs := (slice_data a B).1
    have hf : ContMDiffAt 𝓘(ℝ,V (q+1)) Q.W.model ∞ F 0 :=
      (hb.1.1 _).comp _ hs
    let I := ContinuousLinearMap.inr ℝ ℝ (V (q+1))
    have ge : H ∘ I =ᶠ[𝓝 0] extChartAt Q.W.model (F 0) ∘ F := by
      have h : ∀ᶠ y in 𝓝 (center q), H (0,y.val) = (c (bottom J Q (B.a (a,y)))).val :=
        (continuous_const.prodMk continuous_id).continuousAt.eventually eH
      have h' : ∀ᶠ y in 𝓝[range (fun y : D q => y.val)] (0 : V (q+1)),
          H (0,y) = (c (F y)).val := by
        change ∀ᶠ y in 𝓝[range (fun y : D q => y.val)] (center q).val, _
        rw [← IsEmbedding.subtypeVal.map_nhds_eq]
        exact eventually_map.mpr (h.mono fun y he => by simp [F,slice_eq,he])
      rw [nhdsWithin_eq_nhds.mpr (by
        rw [Subtype.range_val_subtype]
        exact (continuousAt_id.norm.eventually (gt_mem_nhds (by simp : ‖(0 : V (q+1))‖ < 1))).mono
          fun _ ht => le_of_lt ht)] at h'
      filter_upwards [h'] with y hy
      rw [Function.comp_apply,Function.comp_apply,GEO12.Support.AtlasComparison.extValue,eF]
      exact hy
    have de := ge.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp _ (by simpa using d) I.differentiableAt, I.fderiv,map_zero] at de
    have em := chart_deriv hf v
    rw [← de] at em
    apply (coords Q.W w).injective
    rw [eq]
    refine em.trans ?_
    unfold F
    rw [mfderiv_comp _ ((hb.1.1 _).mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp))]
    change mfderiv M.model Q.W.model (bottom J Q) (slice B a 0)
        (mfderiv 𝓘(ℝ,V (q+1)) M.model (slice B a) 0 v) =
      coords Q.W (Start a Q) (tangentEquiv Q.W (Start a Q) _)
    simp only [tangentEquiv,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
    have he := (slice_data a B).2 v
    generalize mfderiv 𝓘(ℝ,V (q+1)) M.model (slice B a) 0 v = z at he ⊢
    change z = _ at he
    subst z
    exact congrArg (fun u : M => @id (Fin Q.W.dim → ℝ)
      (mfderiv M.model Q.W.model (bottom J Q) u (splitting B a (0,v)))) e0

def radialDisk (a : S 0) (t : unitInterval) : D 0 :=
  ⟨t.val • a.val, by
    rw [norm_smul,Real.norm_of_nonneg t.property.1,show ‖a.val‖ = 1 from norm_edge a,mul_one]
    exact t.property.2⟩

def wallPath (B : Datum M 0 q) (a : S 0) (z : ℝ × V (q+1)) : Trace B :=
  if h : ‖z.2‖ ≤ 1 then
    if k : 1+z.1 ∈ unitInterval then cylinder B (B.a (a,⟨z.2,h⟩),⟨_,k⟩)
    else if l : 1-z.1 ∈ unitInterval then block B (radialDisk a ⟨_,l⟩,⟨z.2,h⟩)
    else cylinder B (core B a,1)
  else cylinder B (core B a,1)

lemma wallLeft (B : Datum M 0 q) (y : unitInterval × D q) :
    wallPath B a (y.1.val-1,y.2.val) = cylinder B (clock B a y) := by
  simp [wallPath,clock,y.2.property,y.1.property]

lemma wallRight (B : Datum M 0 q) (y : unitInterval × D q) :
    wallPath B a (1-y.1.val,y.2.val) = block B (radialDisk a y.1,y.2) := by
  by_cases e : y.1 = 1
  · have h : radialDisk a y.1 = edge a := Subtype.ext (by simp [e,radialDisk,edge])
    rw [h,← attached B (a,y.2)]
    simp [wallPath,e,y.2.property]
  have hn : 1 + (1-y.1.val) ∉ unitInterval := by
    intro h
    exact e (Subtype.ext (le_antisymm y.1.property.2 (by change 1 ≤ y.1.val; linarith [h.2])))
  simp [wallPath,y.2.property,hn,y.1.property]

lemma wallChart (c : ModelData.ModelChart Q.W.dim Q.W.kind Q.W)
    (hc : c ∈ Q.W.presentation.smoothStructure.val)
    (hw : Q.body (wallPath B a 0) ∈ c.source) :
    ∃ H : ℝ × V (q+1) → ModelData.Euclidean Q.W.dim, DifferentiableAt ℝ H 0 ∧
      ∀ᶠ z in 𝓝 0, H z = (c (Q.body (wallPath B a z))).val := by
  let e : (ℝ × V (q+1)) ≃L[ℝ] ModelData.Euclidean (Module.finrank ℝ (ℝ × V (q+1))) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [ModelData.Euclidean])
  let s := (univ : Set (ModelData.Euclidean (Module.finrank ℝ (ℝ × V (q+1)))))
  let x : s := ⟨e 0,mem_univ _⟩
  let v : s → ℝ × V (q+1) := fun y => e.symm y.val
  have vx : v x = 0 := e.symm_apply_apply _
  let d : s → D q := fun y => if h : ‖(v y).2‖ ≤ 1 then ⟨_,h⟩ else center q
  have cv : Continuous v := e.symm.continuous.comp continuous_subtype_val
  have hd : ∀ᶠ y in 𝓝 x, ‖(v y).2‖ < 1 :=
    cv.snd.norm.continuousAt.eventually (gt_mem_nhds (by simp [vx]))
  have ht : tracePlots B J s (wallPath B a ∘ v) x := by
    refine .inr (.inr (.inl ⟨fun y => (a,d y),fun y => (v y).1,by simp [d,vx],
      by simp [vx],?_,?_⟩))
    · refine ⟨univ,isOpen_univ,mem_univ _,fun z => (a.val,(e.symm z).2,(e.symm z).1),
        by fun_prop,?_⟩
      filter_upwards [hd] with y hy
      simp [d,hy.le,v]
    · filter_upwards [hd,cv.fst.continuousAt.eventually (Ioo_mem_nhds
        (show -1 < (v x).1 by simp [vx]) (show (v x).1 < 1 by simp [vx]))] with y hy hu
      by_cases h : 1 + (v y).1 ∈ unitInterval
      · exact .inl ⟨⟨_,h⟩,rfl,by simp [wallPath,d,hy.le,h]⟩
      have l : 1 - (v y).1 ∈ unitInterval := by
        simp only [unitInterval,mem_Icc] at h ⊢
        push Not at h
        constructor <;> linarith [hu.1,hu.2,h (by linarith [hu.1])]
      exact .inr ⟨radialDisk a ⟨_,l⟩,rfl,by simp [wallPath,d,hy.le,h,l]⟩
  obtain ⟨U,ho,hx,H,hH,he⟩ := ((Q.traceAtlas _ _ _ _ x rfl).mp ht).2 c hc
    (by simpa only [Function.comp_apply,vx] using hw)
  change e 0 ∈ U at hx
  refine ⟨H ∘ e,((hH.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)).comp _
    e.differentiableAt,?_⟩
  have ct : Continuous (fun z => (⟨e z,mem_univ _⟩ : s)) := e.continuous.subtype_mk _
  filter_upwards [(ct.tendsto 0).eventually he] with z hz
  simpa [v,Function.comp_apply,mem_ofPred_eq] using hz

def radialLinear (a : S 0) (q : ℕ) : (ℝ × V (q+1)) →L[ℝ] (V 1 × V (q+1)) :=
  ((ContinuousLinearMap.fst ℝ ℝ (V (q+1))).smulRight a.val).prod
    (ContinuousLinearMap.snd ℝ ℝ (V (q+1)))

def reflectTime (q : ℕ) : (ℝ × V (q+1)) →L[ℝ] (ℝ × V (q+1)) :=
  (-(ContinuousLinearMap.fst ℝ ℝ (V (q+1)))).prod (ContinuousLinearMap.snd ℝ ℝ (V (q+1)))

lemma seamCoord (hb : IsClosedEmbedding (block B))
    {T R} (ht : IsParamFrame Q.W.presentation timeVal (clockMap a Q) (1,center q) T)
    (hr : IsParamFrame Q.W.presentation handleVal (Q.body ∘ block B) (edge a,center q) R)
    (v : ℝ × V (q+1)) :
    coords Q.W _ (T v) = coords Q.W _ (R (-v.1 • a.val,v.2)) := by
  let y : unitInterval × D q := (1,center q)
  let b := (edge a,center q)
  let w := Q.body (block B b)
  let c := chart Q.W w
  have hm := Q.W.compatible (chart_mem_atlas _ w)
  have hw : w ∈ c.source := mem_chart_source _ _
  have eq : clockMap a Q y = w := congrArg Q.body (attached B (a,center q))
  have hw' : Q.body (wallPath B a 0) ∈ c.source := by
    have h := wallLeft a B y
    have e : (y.1.val-1,y.2.val) = 0 := by simp [y,center]
    rw [e] at h
    rw [h]; change clockMap a Q y ∈ c.source; rw [eq]; exact hw
  obtain ⟨H,dH,eH⟩ := wallChart a Q c hm hw'
  let L := fun z : ℝ × V (q+1) => z - timeVal y
  have dl : HasFDerivAt L (ContinuousLinearMap.id ℝ _) (timeVal y) :=
    (hasFDerivAt_id _).sub_const _
  have dz : L (timeVal y) = 0 := sub_self _
  have de := (show DifferentiableAt ℝ H (L (timeVal y)) by rw [dz];exact dH).hasFDerivAt.comp
    _ dl
  have ge : ∀ᶠ z in 𝓝 y, (H ∘ L) (timeVal z) = (chart Q.W (clockMap a Q y) (clockMap a Q z)).val := by
    have cp : Tendsto (L ∘ timeVal) (𝓝 y) (𝓝 0) :=
      dz ▸ (dl.continuousAt.tendsto.comp (timeEmb.continuous.tendsto y))
    filter_upwards [cp.eventually eH] with z hz
    rw [eq]
    refine hz.trans ?_
    have el : L (timeVal z) = (z.1.val-1,z.2.val) := Prod.ext rfl (sub_zero _)
    simp only [Function.comp_apply,el,wallLeft]; rfl
  have ht' := ht _ (Q.W.compatible (chart_mem_atlas _ (clockMap a Q y))) (mem_chart_source _ _)
    (coords Q.W _) (coordinateDerivationEquiv_isChartCoordinates _ _ _ _ _) _ de.differentiableAt ge v
  rw [de.fderiv,dz] at ht'
  obtain ⟨K,hK,eK⟩ := chartExtension handleEmb.continuous handleEmb.injective (blockMatch Q hb (edge a))
    c hm hw
  have dk := hK.differentiableAt (by simp)
  let reflT := reflectTime q
  let J' := radialLinear a q
  have ej : J' (timeVal y) = handleVal b := Prod.ext (one_smul ℝ a.val) rfl
  have dj := (show DifferentiableAt ℝ K (J' (timeVal y)) by rw [ej]; exact dk).hasFDerivAt.comp _
    (J'.hasFDerivAt (x := timeVal y))
  have df := reflT.hasFDerivAt.comp (timeVal y) dl
  have ez : (reflT ∘ L) (timeVal y) = 0 := by simp [dz]
  have dg := (show DifferentiableAt ℝ H ((reflT ∘ L) (timeVal y)) by rw [ez];exact dH).hasFDerivAt.comp _ df
  have gg : ∀ᶠ z in 𝓝 y, (H ∘ (reflT ∘ L)) (timeVal z) = (K ∘ J') (timeVal z) := by
    have cp : Tendsto ((reflT ∘ L) ∘ timeVal) (𝓝 y) (𝓝 0) :=
      ez ▸ df.continuousAt.tendsto.comp (timeEmb.continuous.tendsto y)
    let g := fun z : unitInterval × D q => (radialDisk a z.1,z.2)
    have cg : Continuous g := by unfold g radialDisk; fun_prop
    have gy : g y = b := Prod.ext (Subtype.ext (one_smul ℝ a.val)) rfl
    have cg' : Tendsto g (𝓝 y) (𝓝 b) := gy ▸ cg.tendsto y
    filter_upwards [cp.eventually eH,cg'.eventually eK] with z hz hz'
    refine hz.trans (Eq.trans ?_ hz'.symm)
    have el : reflT (L (timeVal z)) = (1-z.1.val,z.2.val) := Prod.ext (neg_sub _ _) (sub_zero _)
    simp only [Function.comp_apply,el,wallRight]; rfl
  have ee := paramUnique timeEmb (timeUnique _ (mem_range_self y))
    dg.differentiableAt dj.differentiableAt gg
  rw [dg.fderiv,dj.fderiv,ez,ej] at ee
  have er := hr c hm hw (coords Q.W w) (coordinateDerivationEquiv_isChartCoordinates _ _ _ hm hw)
    K dk eK (-v.1 • a.val,v.2)
  refine ht'.trans (Eq.trans ?_ er.symm)
  have ev := DFunLike.congr_fun ee (reflT v)
  have ed : reflT (reflT v) = v := Prod.ext (neg_neg _) rfl
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,ed] at ev
  exact ev
end Clock

open SmoothManifolds GEO12.Atlas IndexGeometry.TOP08.Atlas
open OrientationProductData
open OrientationResults BoundaryOrientations

lemma antipodal {a b : S 0} (hne : a ≠ b) : b.val = -a.val := by
  have ha : ‖a.val‖ = 1 := norm_edge a
  have hb : ‖b.val‖ = 1 := norm_edge b
  have hn := norm_ne_zero_iff.mp (ne_of_eq_of_ne ha one_ne_zero)
  obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_nonzero' (K := ℝ) a.val hn).mp
    (by simp [V]) b.val
  rw [← hc,norm_smul,ha,mul_one,Real.norm_eq_abs] at hb
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hb with he|he
  · exact (hne (Subtype.ext (by simpa [he] using hc))).elim
  · simpa [he] using hc.symm

section Algebra
variable {W : Geometry.Space} {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

abbrev push {w : W} (L : E ≃ₗ[ℝ] TangentData.TangentSpace W.presentation w) :=
  determinantMap (V := E) (W := TangentData.TangentSpace W.presentation w) W.dim L

lemma mapWord {U Z : Type} [AddCommGroup U] [Module ℝ U] [AddCommGroup Z] [Module ℝ Z]
    {n : ℕ} (L : U ≃ₗ[ℝ] Z) (f : Fin n → U) :
    determinantMap n L (exteriorPower.ιMulti ℝ n f) = exteriorPower.ιMulti ℝ n (L ∘ f) :=
  exteriorPower.map_apply_ιMulti L.toLinearMap f


lemma negTest {w : W} (u : DeterminantRay W.presentation w)
    {v : DeterminantLine W.presentation w} (hv : v ≠ 0) :
    IsPositive u (-v) ↔ ¬ IsPositive u v := by
  let r := rayOfNeZero ℝ v hv
  have a : IsPositive u v ↔ r = u := ⟨fun h => h.choose_spec, fun h => ⟨hv,h⟩⟩
  have b : IsPositive u (-v) ↔ -r = u := by
    unfold r
    rw [neg_rayOfNeZero]
    exact ⟨fun h => h.choose_spec,fun h => ⟨_,h⟩⟩
  rw [a,b]
  rcases determinant_ray_eq_or_neg W.presentation w u r with h|h <;>
    simp [h,Module.Ray.ne_neg_self,Ne.symm (Module.Ray.ne_neg_self r)]

lemma testEq {w : W} (u r : DeterminantRay W.presentation w)
    {v : DeterminantLine W.presentation w} (hv : v ≠ 0) :
    u = r ↔ (IsPositive u v ↔ IsPositive r v) := by
  refine ⟨by rintro rfl; rfl,fun h => ?_⟩
  by_cases hp : IsPositive u v
  · exact hp.choose_spec.symm.trans (h.mp hp).choose_spec
  exact ((negTest u hv).mpr hp).choose_spec.symm.trans
    ((negTest r hv).mpr (mt h.mpr hp)).choose_spec

set_option maxHeartbeats 1000000 in
lemma compareWords {w z : W} (ew : w = z)
    (L : E ≃ₗ[ℝ] TangentData.TangentSpace W.presentation w)
    (R : F ≃ₗ[ℝ] TangentData.TangentSpace W.presentation z)
    (u : Module.Ray ℝ (⋀[ℝ]^W.dim E)) (r : Module.Ray ℝ (⋀[ℝ]^W.dim F))
    (f : Fin W.dim → E) (g : Fin W.dim → F)
    (he : ∀ i, coords W w (L (f i)) = coords W z (R (g i)))
    (hn : exteriorPower.ιMulti ℝ W.dim f ≠ 0) :
    (HEq (readFrame W.presentation w L u) (readFrame W.presentation z R r) ↔
      (IsPositive u (exteriorPower.ιMulti ℝ W.dim f) ↔
        IsPositive r (exteriorPower.ιMulti ℝ W.dim g))) ∧
    (IsPositive r (-(exteriorPower.ιMulti ℝ W.dim g)) ↔
      ¬ IsPositive r (exteriorPower.ιMulti ℝ W.dim g)) := by
  subst z
  have heq : L ∘ f = R ∘ g := funext fun i => (coords W w).injective (he i)
  have hd : push (W := W) L (exteriorPower.ιMulti ℝ W.dim f) =
      push (W := W) R (exteriorPower.ιMulti ℝ W.dim g) := by
    unfold push
    rw [mapWord,mapWord,heq]
  have hv := (push (W := W) L).map_ne_zero_iff.mpr hn
  rw [hd] at hv
  unfold readFrame
  constructor
  · rw [heq_iff_eq,testEq _ _ hv,positive_map_iff,← hd,positive_map_iff]
  · rw [← positive_map_iff (push (W := W) R) r _,map_neg,negTest _ hv,positive_map_iff]
end Algebra

section Test
variable {B : Datum M 0 q} {J : Germs B} (Q : Presentation B J)
    (b : Module.Basis (Fin M.dim) ℝ (V 0 × V (q+1)))

def clockWord (i : Fin Q.W.dim) : ℝ × V (q+1) :=
  Fin.cons (α := fun _ => ℝ × V (q+1)) (-1,0) (fun j => (0,(b j).2)) (Fin.cast Q.traceDim i)

def handleWord (a : S 0) (i : Fin Q.W.dim) : V 1 × V (q+1) :=
  Fin.cons (α := fun _ => V 1 × V (q+1)) (a.val,0) (fun j => (0,(b j).2)) (Fin.cast Q.traceDim i)

lemma wordNeg {a c : S 0} (h : a ≠ c) :
    exteriorPower.ιMulti ℝ Q.W.dim (handleWord Q b c) =
      -exteriorPower.ιMulti ℝ Q.W.dim (handleWord Q b a) := by
  let i := Fin.cast Q.traceDim.symm 0
  have e : handleWord Q b c = Function.update (handleWord Q b a) i (-(handleWord Q b a i)) := by
    funext j
    by_cases hj : j = i
    · subst j
      simp [i,handleWord,antipodal h]
    rw [Function.update_of_ne hj]
    have hn : Fin.cast Q.traceDim j ≠ 0 := fun he => hj (Fin.ext (congrArg (fun t : Fin (M.dim+1) => t.val) he))
    unfold handleWord
    generalize Fin.cast Q.traceDim j = k at *
    cases k using Fin.cases with
    | zero => contradiction
    | succ => simp
  rw [e,AlternatingMap.map_update_neg,Function.update_eq_self]

lemma bySlots {U : Type} {f g : Fin Q.W.dim → U}
    (hz : f (Fin.cast Q.traceDim.symm 0) = g (Fin.cast Q.traceDim.symm 0))
    (hs : ∀ i : Fin M.dim, f (Fin.cast Q.traceDim.symm i.succ) =
      g (Fin.cast Q.traceDim.symm i.succ)) : f = g := by
  funext i
  have h : ∀ j, f (Fin.cast Q.traceDim.symm j) = g (Fin.cast Q.traceDim.symm j) :=
    Fin.cases hz hs
  simpa using h (Fin.cast Q.traceDim i)

variable (a : S 0)
lemma slotChange : (fun i => (-(clockWord Q b i).1 • a.val,(clockWord Q b i).2)) =
    handleWord Q b a := by
  apply bySlots Q <;> simp [clockWord,handleWord]

variable {o : GEO12.Orientation M}
    {l : ∀ z, DeterminantRay Q.W.presentation (Q.body (cylinder B z))}
    {r : ∀ z, DeterminantRay Q.W.presentation (Q.body (block B z))}

set_option maxHeartbeats 1000000 in
lemma bottomTest (hc : IsClosedEmbedding (cylinder B)) (hb : Embedding M Q.W (bottom J Q))
    (fit : Fits Q o (fun x => l (x,0)))
    {R} (hr : IsParamFrame Q.W.presentation timeVal (clockMap a Q) (0,center q) R)
    {u} (hu : l (core B a,0) = readFrame Q.W.presentation _ R u) :
    exteriorPower.ιMulti ℝ Q.W.dim (clockWord Q b) ≠ 0 ∧
      (IsPositive u (exteriorPower.ιMulti ℝ Q.W.dim (clockWord Q b)) ↔
        o.sign _ (b.map (splitting B a)) = -1) := by
  obtain ⟨hout,hor⟩ := startFrame a Q hc hb hr
  obtain ⟨d,h0,hs,hp⟩ := fit _ (b.map (splitting B a)) _ hout
  have he : R ∘ clockWord Q b = (fun i => tangentEquiv Q.W (Start a Q) (d i)) := by
    apply bySlots Q
    · simp only [Function.comp_apply,clockWord,Fin.cast_cast,Fin.cast_refl,id_eq,Fin.cons_zero,h0]
      exact ((tangentEquiv Q.W (Start a Q)).apply_symm_apply _).symm
    · intro i
      simp only [Function.comp_apply,clockWord,Fin.cast_cast,Fin.cast_refl,id_eq,Fin.cons_succ,hs,
        Module.Basis.map_apply]
      have hi : (0,(b i).2) = b i := Prod.ext (Subsingleton.elim _ _) rfl
      simpa only [hi] using hor (b i).2
  have hdet : push (W := Q.W) R (exteriorPower.ιMulti ℝ Q.W.dim (clockWord Q b)) =
      wedge (Start a Q) d := by
    unfold push
    rw [mapWord,he]
    rfl
  refine ⟨(push (W := Q.W) R).map_ne_zero_iff.mp (hdet.symm ▸ wedge_ne (Start a Q) d),?_⟩
  change IsPositive (l (core B a,0)) (wedge (Start a Q) d) ↔ _ at hp
  rw [hu,← hdet] at hp
  exact (positive_map_iff (push (W := Q.W) R) u _).symm.trans hp

set_option maxHeartbeats 1000000 in
lemma centerTest (hc : IsClosedEmbedding (cylinder B)) (hh : IsClosedEmbedding (block B))
    (hb : Embedding M Q.W (bottom J Q))
    (hl : Along Q.W.presentation (Q.body ∘ cylinder B) l) (fit : Fits Q o (fun x => l (x,0)))
    {R} (hr : IsParamFrame Q.W.presentation handleVal (Q.body ∘ block B) (edge a,center q) R)
    {u} (hu : r (edge a,center q) = readFrame Q.W.presentation _ R u) :
    (HEq (l (core B a,1)) (r (edge a,center q)) ↔
      (o.sign _ (b.map (splitting B a)) = -1 ↔
        IsPositive u (exteriorPower.ιMulti ℝ Q.W.dim (handleWord Q b a)))) ∧
      (IsPositive u (-(exteriorPower.ιMulti ℝ Q.W.dim (handleWord Q b a))) ↔
        ¬ IsPositive u (exteriorPower.ιMulti ℝ Q.W.dim (handleWord Q b a))) := by
  obtain ⟨L,T,hL,hT,v,ev,et⟩ := timeTransport a Q hc hl
  obtain ⟨hn,hp⟩ := bottomTest Q b a (l := l) hc hb fit hL ev
  have hs := compareWords (W := Q.W) (congrArg Q.body (attached B (a,center q)))
    T R v u (clockWord Q b) (handleWord Q b a) (by
      intro i
      rw [← slotChange]
      exact seamCoord a Q hh hT hr _) hn
  rw [et,hu,← hp]
  exact hs
end Test

set_option maxHeartbeats 1000000 in
theorem comparison : CenterComparison := by
  intro M p q A G _ _ P hc hh _ _ hb o ho hp l r hl hr fit x y hxy he
  subst p
  let b := Module.finBasisOfFinrankEq ℝ (V 0 × V (q+1)) (n := M.dim)
    (by simp [V,Module.finrank_prod,A.dim])
  obtain ⟨R,T,hR,hT,u,eR,eT⟩ := diameter P hh hr (edge x) (edge y)
  obtain ⟨cx,nx⟩ := centerTest P b x (r := r) hc hh hb hl fit hR eR
  have cy := (centerTest P b y (r := r) hc hh hb hl fit hT eT).1
  apply cy.mpr
  rw [wordNeg P b hxy,nx,← cx.mp he,ho rfl x y hxy b]
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp (o.unit _ (b.map (splitting A y))) with h|h <;>
    norm_num [h]

end IndexGeometry.TOP08.Surgery.Rounding.CenterSigns
