import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.C5_2
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C5_1
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DImmOpen
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DFamily
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.WeakWhitney
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace JointTopology.Differential
open SmoothManifolds RegularLevelData FiniteRegularityData Filter Topology Set
  MeasureTheory DoubleData Contracts
universe u v
open private control evaluation from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DImmOpen
set_option maxHeartbeats 800000

/- A finite cover by compact neighborhoods reduces the assertion to a finite
intersection of open dense sets in the space of smooth maps. -/
private theorem compactDense {X : Type u} {Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    (W : X → Y → Prop) (ho : IsOpen {p : X × Y | W p.1 p.2})
    (K : Set Y) (hk : IsCompact K)
    (hl : ∀ y ∈ K, ∃ V ∈ 𝓝 y, ∀ x : X, ∀ U ∈ 𝓝 x,
      ∃ g ∈ U, ∀ z ∈ V, W g z) :
    ∀ x : X, ∀ U ∈ 𝓝 x, ∃ g ∈ U, ∀ z ∈ K, W g z := by
  classical
  have aux (y : K) : ∃ V ∈ 𝓝 y.val, IsCompact V ∧ Dense {g | ∀ z ∈ V, W g z} := by
    obtain ⟨V,hv,h⟩ := hl y y.property
    obtain ⟨L,⟨hn,hc⟩,hs⟩ := (compact_basis_nhds y.val).mem_iff.mp hv
    refine ⟨L,hn,hc,fun x => mem_closure_iff.mpr ?_⟩
    intro U hu hx
    obtain ⟨g,hg,hw⟩ := h x U (hu.mem_nhds hx)
    exact ⟨g,hg,fun z hz => hw z (hs hz)⟩
  choose L hn hc hd using aux
  obtain ⟨s,hs⟩ := hk.elim_finite_subcover (fun y => interior (L y))
    (fun _ => isOpen_interior) (fun y hy => mem_iUnion.mpr
      ⟨⟨y,hy⟩,mem_interior_iff_mem_nhds.mpr (hn ⟨y,hy⟩)⟩)
  have hop (y : K) : IsOpen {g | ∀ z ∈ L y, W g z} := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    obtain ⟨U,V,hu,_,ha,hb,hh⟩ := generalized_tube_lemma
      (isCompact_singleton (x := x)) (hc y) ho (by
        rintro ⟨a,b⟩ ⟨ha,hb⟩
        change a = x at ha
        subst a
        exact hx b hb)
    exact mem_of_superset (hu.mem_nhds (ha (mem_singleton x)))
      (fun g hg z hz => @hh (g,z) ⟨hg,hb hz⟩)
  have step (t : Finset K) : ∀ x : X, ∀ U ∈ 𝓝 x,
      ∃ g ∈ U, ∀ y ∈ t, ∀ z ∈ L y, W g z := by
    induction t using Finset.induction_on with
    | empty => exact fun x U hu => ⟨x,mem_of_mem_nhds hu,by simp⟩
    | @insert y t _ ih =>
      intro x U hu
      obtain ⟨a,ha,h⟩ := mem_closure_iff.mp (hd y x) (interior U) isOpen_interior
        (mem_interior_iff_mem_nhds.mpr hu)
      obtain ⟨g,⟨hg,hw⟩,ht⟩ := ih a _ (inter_mem (mem_interior_iff_mem_nhds.mp ha)
        ((hop y).mem_nhds h))
      refine ⟨g,hg,?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl|hi
      · exact hw
      exact ht i hi
  intro x U hu
  obtain ⟨g,hg,h⟩ := step s x U hu
  refine ⟨g,hg,fun z hz => ?_⟩
  obtain ⟨y,hy,hz'⟩ := mem_iUnion₂.mp (hs hz)
  exact h y hy z (interior_subset hz')

/- Transport the domain to the target and use the equal-dimensional
Jacobian theorem on the singular locus. -/
private theorem criticalNull {D V : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [FiniteDimensional ℝ D] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasureSpace V] [BorelSpace V]
    [Measure.IsAddHaarMeasure (volume : Measure V)]
    (dim : Module.finrank ℝ V = Module.finrank ℝ D) (F : D → V) :
    volume {v | ∃ x, ∃ (A : D →L[ℝ] V), HasFDerivAt F A x ∧ ¬Function.Injective A ∧ F x = v} = 0 := by
  let e : V ≃L[ℝ] D := ContinuousLinearEquiv.ofFinrankEq dim
  let H := F ∘ e
  let B := {x | DifferentiableAt ℝ H x ∧ ¬Function.Injective (fderiv ℝ H x)}
  have hn : volume (H '' B) = 0 := by
    apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (f' := fun x => fderiv ℝ H x)
    · exact fun x h => h.1.hasFDerivAt.hasFDerivWithinAt
    intro x hx
    rw [ContinuousLinearMap.det, LinearMap.det_eq_zero_iff_ker_ne_bot,
      ne_eq, LinearMap.ker_eq_bot]
    exact hx.2
  apply measure_mono_null _ hn
  rintro _ ⟨x,A,hA,hi,rfl⟩
  obtain ⟨y,rfl⟩ := e.surjective x
  have h := hA.comp y e.hasFDerivAt
  refine ⟨y,⟨h.differentiableAt,?_⟩,rfl⟩
  rw [show fderiv ℝ H y = _ from h.fderiv]
  intro hin
  apply hi
  intro a b hab
  obtain ⟨a,rfl⟩ := e.surjective a
  obtain ⟨b,rfl⟩ := e.surjective b
  exact congrArg e (hin hab)

private theorem avoid {Y V : Type*} [TopologicalSpace Y] [TopologicalSpace V]
    [MeasureSpace V] [Measure.IsOpenPosMeasure (volume : Measure V)]
    (K : Set Y) (hk : IsCompact K) (P : V → Y → Prop)
    (hl : ∀ y ∈ K, ∃ L ∈ 𝓝 y, ∃ B : Set V, volume B = 0 ∧
      ∀ p ∉ B, ∀ z ∈ L, P p z) (x : V) (U : Set V) (hu : U ∈ 𝓝 x) :
    ∃ p ∈ U, ∀ z ∈ K, P p z := by
  classical
  choose L hn B hb h using fun y : K => hl y y.property
  obtain ⟨s,hs⟩ := hk.elim_finite_subcover (fun y => interior (L y))
    (fun _ => isOpen_interior) (fun y hy => mem_iUnion.mpr
      ⟨⟨y,hy⟩,mem_interior_iff_mem_nhds.mpr (hn ⟨y,hy⟩)⟩)
  have hnul : volume (⋃ y ∈ s, B y) = 0 :=
    (measure_biUnion_null_iff s.countable_toSet).2 fun i _ => hb i
  obtain ⟨p,hp,hp'⟩ := Set.not_subset.mp (show ¬ U ⊆ ⋃ y ∈ s, B y from
    fun sub => (Measure.measure_pos_of_mem_nhds volume hu).ne' (measure_mono_null sub hnul))
  refine ⟨p,hp,fun z hz => ?_⟩
  obtain ⟨y,hy,hz'⟩ := mem_iUnion₂.mp (hs hz)
  exact h y p (fun hh => hp' (mem_iUnion₂.mpr ⟨y,hy,hh⟩)) z (interior_subset hz')

variable {m n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : Manifold m a M} {T : Manifold n .euclidean (Euclidean n)}
local instance maps (S : Manifold m a M) (T : Manifold n .euclidean (Euclidean n)) :
    TopologicalSpace (SmoothMaps S T) := mapTopology S T 1

private lemma rawSmooth (ht : HasStandardEuclideanChart T) (f : SmoothMaps S T) :
    GoodProjectionData.IsSmoothEuclidean S f.val := by
  obtain ⟨d,hd,hs,he⟩ := ht
  intro x
  refine ⟨(f.property x).1,?_⟩
  intro c hc hx
  obtain ⟨U,ho,hu,G,hG,eg⟩ := (f.property x).2 c hc d hd hx (by rw [hs]; trivial)
  exact ⟨U,ho,hu,G,hG,eg.trans (Eventually.of_forall fun y => he _)⟩

private lemma germ (ht : HasStandardEuclideanChart T) (f : SmoothMaps S T) (x : M) :
    ∃ c ∈ S.smoothStructure.val, ∃ G : Euclidean m → Euclidean n,
    ∀ᶠ y in 𝓝 x, y ∈ c.source ∧ ContDiffAt ℝ (⊤ : ℕ∞) G (c y).val ∧
      (fun z => G (c z).val) =ᶠ[𝓝 y] f.val := by
  obtain ⟨c,hc,hx⟩ := S.smoothStructure.property.1.1 x
  obtain ⟨U,ho,hu,G,hG,eg⟩ := (rawSmooth ht f x).2 c hc hx
  refine ⟨c,hc,G,?_⟩
  filter_upwards [c.open_source.mem_nhds hx,eg.eventuallyEq_nhds,
    (continuous_subtype_val.continuousAt.comp (c.continuousAt hx)) (ho.mem_nhds hu)]
    with y hy he hm
  exact ⟨hy,hG.contDiffAt (ho.mem_nhds hm),he⟩

private abbrev WeightFn (S : Manifold m a M) :=
  {w : M → ℝ // PartitionData.ScalarSmooth S.smoothStructure.val w}

private lemma bump (S : Manifold m a M) (x y z : M) (h : x ≠ y) (k : x ≠ z) :
    ∃ w : WeightFn S, (∀ᶠ t in 𝓝 x, w.val t = 1) ∧
      (∀ᶠ t in 𝓝 y, w.val t = 0) ∧ (∀ᶠ t in 𝓝 z, w.val t = 0) := by
  let := S.topologicalManifold.hausdorff
  obtain ⟨w,hw,_,hs,V,hV,hx,he⟩ := fixedCutoff S {x} {y,z}ᶜ isCompact_singleton
    (Set.finite_singleton z |>.insert y |>.isClosed.isOpen_compl) (by simp [h,k])
  exact ⟨⟨_,hw⟩, (hV.eventually_mem (hx (mem_singleton _))).mono (fun _ ht => he _ ht),
    notMem_tsupport_iff_eventuallyEq.mp (fun ht => hs ht (by simp)),
    notMem_tsupport_iff_eventuallyEq.mp (fun ht => hs ht (by simp))⟩


/- In the global Euclidean chart this is a linear perturbation. Compose
with the parameter and target chart transitions to apply continuousSlices. -/
private lemma shift {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (ht : HasStandardEuclideanChart T) (f : SmoothMaps S T)
    (w b : WeightFn S) (L R : V →L[ℝ] Euclidean n) :
    ∃ g : V → SmoothMaps S T,
      (∀ p x, (g p).val x = f.val x + w.val x • L p + b.val x • R p) ∧
      g 0 = f ∧ Continuous g ∧ @Continuous _ _ _ (smoothTopology S T) g := by
  let r := Module.finrank ℝ V
  let e : Euclidean r ≃L[ℝ] V := ContinuousLinearEquiv.ofFinrankEq (by
    simp [Euclidean, ModelData.Euclidean,r])
  let A := RegularLevels.standardEuclideanManifold r
  let F := fun z : Euclidean r × M =>
    f.val z.2 + w.val z.2 • L (e z.1) + b.val z.2 • R (e z.1)
  have cw (v : WeightFn S) : Continuous v.val :=
    (continuous_apply (0 : Fin 1)).comp
      (continuous_iff_continuousAt.mpr fun x => ((v.property x).1))
  have cf : Continuous f.val := continuous_iff_continuousAt.mpr fun x => (f.property x).1
  have cF : Continuous F := ((cf.comp continuous_snd).add
    ((cw w |>.comp continuous_snd).smul (L.continuous.comp (e.continuous.comp continuous_fst)))).add
      ((cw b |>.comp continuous_snd).smul (R.continuous.comp (e.continuous.comp continuous_fst)))
  have fam : IsSmoothFamily A S T F := by
    refine ⟨cF,?_⟩
    intro z p hp c hc d hd hz hx hy
    obtain ⟨i,hi,si,ei⟩ := RegularLevels.standardEuclideanManifold_standard r
    obtain ⟨j,hj,sj,ej⟩ := ht
    obtain ⟨U,hu,zu,P,hP,ep⟩ := (manifoldContDiff_id ⊤ _ A.smoothStructure.property.1 z.1).2
      p hp i hi hz (by rw [si]; trivial)
    obtain ⟨Y,hy',zy,Q,hQ,eq⟩ := (manifoldContDiff_id ⊤ _ T.smoothStructure.property.1 (F z)).2
      j hj d hd (by rw [sj]; trivial) hy
    obtain ⟨W,hw,zw,B,hB,eb⟩ := (w.property z.2).2 c hc hx
    obtain ⟨D,hd',zd,C,hC,ec⟩ := (b.property z.2).2 c hc hx
    obtain ⟨Z,hZ,zz,G,hG,eg⟩ := (rawSmooth ⟨j,hj,sj,ej⟩ f z.2).2 c hc hx
    let H := fun t : Euclidean r × Euclidean m =>
      G t.2 + B t.2 0 • L (e (P t.1)) + C t.2 0 • R (e (P t.1))
    let t := ((p z.1).val,(c z.2).val)
    let O := U ×ˢ (W ∩ D ∩ Z)
    have ho : IsOpen O := hu.prod ((hw.inter hd').inter hZ)
    have htO : t ∈ O := ⟨zu,⟨zw,zd⟩,zz⟩
    have hH : ContDiffOn ℝ (⊤ : ℕ∞) H O := by
      have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (P ∘ Prod.fst) O :=
        hP.comp contDiffOn_fst (fun _ h => h.1)
      have h2 := e.contDiff.comp_contDiffOn h1
      have h5 := contDiff_apply ℝ (fun _ : Fin 1 => ℝ) 0 (n := (⊤ : ℕ∞))
      exact ((hG.comp contDiffOn_snd (fun _ h => h.2.2)).add
        ((h5.comp_contDiffOn (hB.comp contDiffOn_snd (fun _ h => h.2.1.1))).smul
          (L.contDiff.comp_contDiffOn h2))).add
        ((h5.comp_contDiffOn (hC.comp contDiffOn_snd (fun _ h => h.2.1.2))).smul
          (R.contDiff.comp_contDiffOn h2))
    have he : (fun y : Euclidean r × M => H ((p y.1).val,(c y.2).val)) =ᶠ[𝓝 z] F := by
      filter_upwards [ep.prod_nhds (eb.and (ec.and eg))] with y hy
      simp only [H,F,hy.1,hy.2.1,hy.2.2.1,hy.2.2.2,id_eq,ei]
    have ht' : H t = F z := he.eq_of_nhds
    change (j (F z)).val ∈ Y at zy
    rw [ej,← ht'] at zy
    let J := interior (O ∩ H ⁻¹' Y)
    have htJ : t ∈ J := mem_interior_iff_mem_nhds.mpr (inter_mem (ho.mem_nhds htO)
      ((hH.contDiffAt (ho.mem_nhds htO)).continuousAt (hy'.mem_nhds zy)))
    refine ⟨J,isOpen_interior,htJ,Q ∘ H,hQ.comp (hH.mono
      (interior_subset.trans inter_subset_left)) (fun _ h => (interior_subset h).2),?_⟩
    filter_upwards [he,eq.comp_tendsto (cF.continuousAt (x := z))] with y h1 h2
    simpa only [Function.comp_apply,h1,ej,id_eq] using h2
  obtain ⟨g,hg,hc⟩ := DFamily.continuousSlices A S T F fam
  refine ⟨g ∘ e.symm,fun p x => ?_,?_,(hc 1).comp e.symm.continuous,
    @Continuous.comp _ _ _ _ _ (smoothTopology S T) _ _ (hc ⊤) e.symm.continuous⟩
  · simp only [Function.comp_apply,hg,F,e.apply_symm_apply]
  · apply Subtype.ext
    funext x
    simp [hg,F]

private lemma finer (f : SmoothMaps S T) :
    @nhds _ (smoothTopology S T) f ≤ 𝓝 f := by
  apply nhds_mono
  apply TopologicalSpace.generateFrom_anti
  rintro B ⟨c,hc,d,hd,K,hk,hs,g,hg,r,_,ε,he,h⟩
  exact ⟨c,hc,d,hd,K,hk,hs,g,hg,r,le_top,ε,he,h⟩

private lemma derivContinuous [CompactSpace M] (ht : HasStandardEuclideanChart T)
    (f : SmoothMaps S T) {x : M} {c : ModelChart m a M}
    (hc : c ∈ S.smoothStructure.val) (hx : x ∈ c.source) :
    ContinuousAt (fun z : SmoothMaps S T × M => coordinateDerivative c z.1.val z.2) (f,x) := by
  obtain ⟨d,hd,hs,he⟩ := ht
  apply Metric.tendsto_nhds.mpr
  intro ε heps
  obtain ⟨K,hk,_,h⟩ := control f hc hd hx (by rw [hs]; trivial) heps
  rw [nhds_prod_eq]
  filter_upwards [prod_mem_prod h hk] with z hz
  rw [dist_eq_norm]
  have hd' : FiniteRegularityData.chartDerivative c d z.1.val z.2 =
      coordinateDerivative c z.1.val z.2 := by simp [FiniteRegularityData.chartDerivative,he]
  have hf' : FiniteRegularityData.chartDerivative c d f.val x =
      coordinateDerivative c f.val x := by simp [FiniteRegularityData.chartDerivative,he]
  rw [← hd',← hf']
  exact (hz.1 z.2 hz.2).2.2

private def diffBlock {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (A B : E →L[ℝ] V) : E × E →L[ℝ] V :=
  A.comp (ContinuousLinearMap.fst ℝ E E) - B.comp (ContinuousLinearMap.snd ℝ E E)

private def pairOK (f : SmoothMaps S T) (p : M × M) : Prop :=
  f.val p.1 = f.val p.2 →
    ∃ c ∈ S.smoothStructure.val, p.1 ∈ c.source ∧
    ∃ d ∈ S.smoothStructure.val, p.2 ∈ d.source ∧
      Function.Injective (diffBlock (coordinateDerivative c f.val p.1)
        (coordinateDerivative d f.val p.2))

private def tripleOK (f : SmoothMaps S T) (p : M × M × M) : Prop :=
  ¬(f.val p.1 = f.val p.2.2 ∧ f.val p.2.1 = f.val p.2.2)

private lemma liftCont {Y : Type} [TopologicalSpace Y] {f : SmoothMaps S T} {x : M}
    {H : SmoothMaps S T × M → Y} (h : ContinuousAt H (f,x)) :
    letI : TopologicalSpace (SmoothMaps S T) := smoothTopology S T
    ContinuousAt H (f,x) := by
  unfold ContinuousAt at *
  apply h.mono_left
  simp only [nhds_prod_eq]
  exact Filter.prod_mono (finer f) le_rfl

section
local instance smoothMaps (S : Manifold m a M) (T : Manifold n .euclidean (Euclidean n)) :
    TopologicalSpace (SmoothMaps S T) := smoothTopology S T

variable [CompactSpace M]

private lemma pullEval {X : Type u} [TopologicalSpace X] (f : SmoothMaps S T)
    (p : X) (l : X → M) (hl : Continuous l) :
    ContinuousAt (fun z : SmoothMaps S T × X => z.1.val (l z.2)) (f,p) := by
  apply (liftCont (H := fun z : SmoothMaps S T × M => z.1.val z.2) (f := f) (x := l p) (evaluation f (l p))).tendsto.comp (f := fun z : SmoothMaps S T × X => (z.1,l z.2))
  exact continuousAt_fst.prodMk
    (hl.continuousAt.comp continuousAt_snd)

private lemma pairOpen (ht : HasStandardEuclideanChart T) :
    IsOpen {z : SmoothMaps S T × (M × M) | pairOK z.1 z.2} := by
  rw [isOpen_iff_mem_nhds]
  rintro ⟨f,p⟩ h
  by_cases eq : f.val p.1 = f.val p.2
  · obtain ⟨c,hc,hx,d,hd,hy,hi⟩ := h eq
    have dx := liftCont (derivContinuous ht f hc hx)
    have dy := liftCont (derivContinuous ht f hd hy)
    let X := SmoothMaps S T × (M × M)
    have hx' : ContinuousAt (fun z : X => coordinateDerivative c z.1.val z.2.1) (f,p) := by
      apply dx.tendsto.comp (f := fun z : X => (z.1,z.2.1))
      exact continuousAt_fst.prodMk
        (continuousAt_fst.comp continuousAt_snd)
    have hy' : ContinuousAt (fun z : X => coordinateDerivative d z.1.val z.2.2) (f,p) := by
      apply dy.tendsto.comp (f := fun z : X => (z.1,z.2.2))
      exact continuousAt_fst.prodMk
        (continuousAt_snd.comp continuousAt_snd)
    have hh : ContinuousAt (fun z : X => diffBlock (coordinateDerivative c z.1.val z.2.1)
        (coordinateDerivative d z.1.val z.2.2)) (f,p) :=
      (hx'.clm_comp continuousAt_const).sub (hy'.clm_comp continuousAt_const)
    filter_upwards [hh (ContinuousLinearMap.isOpen_injective.mem_nhds hi),
      continuousAt_snd (p := (f,p)) ((c.open_source.prod d.open_source).mem_nhds ⟨hx,hy⟩)]
      with z hz hp
    exact fun _ => ⟨c,hc,hp.1,d,hd,hp.2,hz⟩
  · filter_upwards [((pullEval f p _ continuous_fst).sub
      (pullEval f p _ continuous_snd)).eventually_ne (sub_ne_zero.mpr eq)] with z hz
    exact fun e => (hz (sub_eq_zero.mpr e)).elim

private lemma tripleOpen :
    IsOpen {z : SmoothMaps S T × (M × M × M) | tripleOK z.1 z.2} := by
  have ev (l : M × M × M → M) (h : Continuous l) :
      Continuous (fun z : SmoothMaps S T × (M × M × M) => z.1.val (l z.2)) :=
    continuous_iff_continuousAt.mpr fun z => pullEval z.1 z.2 l h
  have hz := ev _ (continuous_snd.comp continuous_snd)
  exact ((isClosed_eq (ev _ continuous_fst) hz).inter
    (isClosed_eq (ev _ (continuous_fst.comp continuous_snd)) hz)).isOpen_compl

variable {R : Manifold (2*m) .euclidean (Euclidean (2*m))}

private lemma densePairs (ht : HasStandardEuclideanChart R)
    (K : Set (M × M)) (hk : IsCompact K) (hd : ∀ p ∈ K, p.1 ≠ p.2) :
    ∀ f : SmoothMaps S R, ∀ U ∈ 𝓝 f, ∃ g ∈ U, ∀ p ∈ K, pairOK g p := by
  let := S.topologicalManifold.hausdorff
  apply compactDense _ (pairOpen ht) K hk
  rintro ⟨x,y⟩ hxy
  have h : y ≠ x := (hd _ hxy).symm
  obtain ⟨w,hy,hx,_⟩ := bump S y x x h h
  obtain ⟨L,⟨hl,hlc⟩,hs⟩ := (compact_basis_nhds (x,y)).mem_iff.mp
    (hx.eventually_nhds.prod_nhds hy.eventually_nhds)
  refine ⟨L,hl,?_⟩
  intro f U hu
  obtain ⟨g,hg,h0,_,cg⟩ := shift ht f w w (ContinuousLinearMap.id ℝ _) 0
  have hv : g ⁻¹' U ∈ 𝓝 0 := cg.continuousAt (x := 0) (by rwa [h0])
  suffices ∃ p ∈ g ⁻¹' U, ∀ z ∈ L, pairOK (g p) z by
    obtain ⟨p,hp,hz⟩ := this
    exact ⟨g p,hp,hz⟩
  apply avoid L hlc (fun p z => pairOK (g p) z) _ 0 _ hv
  rintro ⟨a,b⟩ hab
  obtain ⟨c,hc,F,hF⟩ := germ ht f a
  obtain ⟨d,hd',G,hG⟩ := germ ht f b
  let H := fun t : Euclidean m × Euclidean m => F t.1 - G t.2
  have dim : Module.finrank ℝ (Euclidean (2*m)) =
      Module.finrank ℝ (Euclidean m × Euclidean m) := by
    simp [Module.finrank_prod,Euclidean,ModelData.Euclidean,two_mul]
  refine ⟨_,(hF.and (hs hab).1.eventually_nhds).prod_nhds
    (hG.and (hs hab).2.eventually_nhds),_,criticalNull dim H,?_⟩
  rintro p hp ⟨u,v⟩ ⟨⟨⟨hu,hfu,eu⟩,wu⟩,⟨⟨hv,hgv,ev⟩,wv⟩⟩ eq
  have e1 : (fun z => F (c z).val) =ᶠ[𝓝 u] (g p).val := by
    filter_upwards [eu,wu] with z hz hw
    simp [hg,hw,hz]
  have e2 : (fun z => G (d z).val + p) =ᶠ[𝓝 v] (g p).val := by
    filter_upwards [ev,wv] with z hz hw
    simp [hg,hw,hz]
  have du := (hfu.differentiableAt (by simp)).hasFDerivAt
  have dv := (hgv.differentiableAt (by simp)).hasFDerivAt
  refine ⟨c,hc,hu,d,hd',hv,?_⟩
  change Function.Injective (diffBlock (coordinateDerivative c (g p).val u)
    (coordinateDerivative d (g p).val v))
  rw [FiniteRegularity.coordinateDerivative_eq c _ u hu _ ⟨F,du,e1⟩,
      FiniteRegularity.coordinateDerivative_eq d _ v hv _ ⟨_,dv.add_const p,e2⟩]
  let t := ((c u).val,(d v).val)
  intro i j hij
  by_contra hn
  apply hp
  refine ⟨t,_,(du.comp t hasFDerivAt_fst).sub (dv.comp t hasFDerivAt_snd),
    fun hin => hn (hin hij),?_⟩
  change F (c u).val - G (d v).val = p
  rw [sub_eq_iff_eq_add',e1.eq_of_nhds,e2.eq_of_nhds]
  exact eq

private lemma denseTriples (hm : 0 < m) (ht : HasStandardEuclideanChart R)
    (K : Set (M × M × M)) (hk : IsCompact K)
    (hd : ∀ p ∈ K, p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2) :
    ∀ f : SmoothMaps S R, ∀ U ∈ 𝓝 f, ∃ g ∈ U, ∀ p ∈ K, tripleOK g p := by
  let := S.topologicalManifold.hausdorff
  apply compactDense _ tripleOpen K hk
  rintro ⟨x,y,z⟩ hxyz
  obtain ⟨hxy,hxz,hyz⟩ := hd _ hxyz
  obtain ⟨w,wx,wy,wz⟩ := bump S x y z hxy hxz
  obtain ⟨b,by',bx,bz⟩ := bump S y x z hxy.symm hyz
  obtain ⟨L,⟨hl,hlc⟩,hs⟩ := (compact_basis_nhds (x,y,z)).mem_iff.mp
    (((wx.and bx).eventually_nhds).prod_nhds ((wy.and by').eventually_nhds.prod_nhds (wz.and bz).eventually_nhds))
  refine ⟨L,hl,?_⟩
  intro f U hu
  let V := Euclidean (2*m)
  obtain ⟨g,hg,h0,_,cg⟩ := shift ht f w b (ContinuousLinearMap.fst ℝ V V)
    (ContinuousLinearMap.snd ℝ V V)
  have hv : g ⁻¹' U ∈ 𝓝 0 := cg.continuousAt (x := 0) (by rwa [h0])
  suffices ∃ p ∈ g ⁻¹' U, ∀ t ∈ L, tripleOK (g p) t by
    obtain ⟨p,hp,hz⟩ := this
    exact ⟨g p,hp,hz⟩
  apply avoid L hlc (fun p t => tripleOK (g p) t) _ 0 _ hv
  rintro ⟨i,j,k⟩ hijk
  obtain ⟨c,_,F,hF⟩ := germ ht f i
  obtain ⟨d,_,G,hG⟩ := germ ht f j
  obtain ⟨e,_,J,hJ⟩ := germ ht f k
  let E := Euclidean m
  -- A fourth, unused m-dimensional variable makes source and target
  -- equidimensional. Every derivative then has a nonzero kernel.
  let H := fun t : E × E × E => (J t.2.2 - F t.1, J t.2.2 - G t.2.1)
  have dim : Module.finrank ℝ (V × V) =
      Module.finrank ℝ ((E × E × E) × E) := by
    simp [Module.finrank_prod,E,V,Euclidean,ModelData.Euclidean]
    omega
  have hb := hs hijk
  have hn : ∀ᶠ t : M × M × M in 𝓝 (i,j,k),
      (w.val t.1 = 1 ∧ b.val t.1 = 0) ∧
      (w.val t.2.1 = 0 ∧ b.val t.2.1 = 1) ∧ w.val t.2.2 = 0 ∧ b.val t.2.2 = 0 := by
    exact hb.1.prod_nhds (hb.2.1.prod_nhds hb.2.2)
  have : Measure.IsAddHaarMeasure (volume : Measure (V × V)) := by
    change Measure.IsAddHaarMeasure ((volume : Measure V).prod volume)
    exact Measure.prod.instIsAddHaarMeasure (volume : Measure V) (volume : Measure V)
  refine ⟨_,hn.and (hF.prod_nhds (hG.prod_nhds hJ)),_,criticalNull dim (H ∘ Prod.fst),?_⟩
  rintro p hp ⟨u,v,l⟩ ⟨⟨⟨wu,bu⟩,⟨wv,bv⟩,wl,bl⟩,
    ⟨_,hu,eu⟩,⟨_,hv,ev⟩,⟨_,hl,el⟩⟩ ⟨h1,h2⟩
  apply hp
  let t := ((c u).val,(d v).val,(e l).val)
  have du := hu.differentiableAt (by simp)
  have dv := hv.differentiableAt (by simp)
  have dl := hl.differentiableAt (by simp)
  have dh : DifferentiableAt ℝ H t := by
    have a := dl.comp t (f := fun z : E × E × E => z.2.2) (by fun_prop)
    exact (a.sub (du.comp t (f := Prod.fst) differentiableAt_fst)).prodMk
      (a.sub (dv.comp t (f := fun z : E × E × E => z.2.1) (by fun_prop)))
  refine ⟨(t,(0 : E)),_,dh.hasFDerivAt.comp (t,(0 : E)) (f := Prod.fst) hasFDerivAt_fst,?_,?_⟩
  · intro inj
    have bad := inj (a₁ := (0,fun _ => (1 : ℝ))) (a₂ := (0,0)) rfl
    exact one_ne_zero (congrFun (congrArg Prod.snd bad) ⟨0,hm⟩)
  · change (g p).val u = (g p).val l at h1
    change (g p).val v = (g p).val l at h2
    simp [hg,wu,bu,wv,bv,wl,bl] at h1 h2
    change (J (e l).val - F (c u).val,J (e l).val - G (d v).val) = p
    rw [eu.eq_of_nhds,ev.eq_of_nhds,el.eq_of_nhds]
    exact Prod.ext (sub_eq_iff_eq_add'.mpr h1.symm) (sub_eq_iff_eq_add'.mpr h2.symm)

omit [CompactSpace M] in
private lemma chartRange (ht : HasStandardEuclideanChart T) (f : SmoothMaps S T)
    {x : M} {c d : ModelChart m a M} (hc : c ∈ S.smoothStructure.val) (hx : x ∈ c.source)
    (hd : d ∈ S.smoothStructure.val) (hy : x ∈ d.source) :
    LinearMap.range (coordinateDerivative c f.val x).toLinearMap =
    LinearMap.range (coordinateDerivative d f.val x).toLinearMap := by
  obtain ⟨j,hj,hs,he⟩ := ht
  have hxj : f.val x ∈ j.source := by rw [hs]; trivial
  obtain ⟨F,G,L,hL⟩ := MapClasses.exists_differential_model S T f.val
    (manifoldContDiff_of_le ⊤ 1 _ _ _ (by simp) f.property) x
  let := F.group
  let := F.module
  let := G.group
  let := G.module
  have h (e : ModelChart m a M) (ha : e ∈ S.smoothStructure.val) (hb : x ∈ e.source) :
      LinearMap.range (coordinateDerivative e f.val x).toLinearMap =
      LinearMap.range ((G.coordinates j hj hxj).toLinearMap.comp L) := by
    have eq := hL e j ha hj hb hxj
    simp only [FiniteRegularityData.chartDerivative,he] at eq
    apply le_antisymm
    · rintro _ ⟨v,rfl⟩
      obtain ⟨w,rfl⟩ := (F.coordinates e ha hb).surjective v
      exact ⟨w,eq w⟩
    · rintro _ ⟨w,rfl⟩
      exact ⟨_,(eq w).symm⟩
  exact (h c hc hx).trans (h d hd hy).symm

private lemma blockOnto {A B : Euclidean m →L[ℝ] Euclidean (2*m)}
    (hi : Function.Injective (diffBlock A B)) : Function.Surjective (diffBlock A B) := by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (diffBlock A B).toLinearMap) _).mp hi
  simp [Module.finrank_prod,Euclidean,ModelData.Euclidean,two_mul]

private lemma blockCompl {A B : Euclidean m →L[ℝ] Euclidean (2*m)}
    (hi : Function.Injective (diffBlock A B)) :
    IsCompl (LinearMap.range A.toLinearMap) (LinearMap.range B.toLinearMap) := by
  constructor
  · rw [Submodule.disjoint_def]
    rintro _ ⟨x,rfl⟩ ⟨y,hy⟩
    have he : (x,y) = 0 := hi (by
      rw [map_zero]
      exact sub_eq_zero.mpr hy.symm)
    change A x = 0
    rw [show x = 0 from congrArg Prod.fst he,map_zero]
  · rw [codisjoint_iff_le_sup]
    intro z _
    obtain ⟨⟨x,y⟩,h⟩ := blockOnto hi z
    refine Submodule.mem_sup.mpr ⟨A x,⟨x,rfl⟩,B (-y),⟨-y,rfl⟩,?_⟩
    rw [map_neg,← sub_eq_add_neg]
    exact h

omit [CompactSpace M] in
private lemma isolated (ht : HasStandardEuclideanChart R) (f : SmoothMaps S R)
    (p : M × M) (he : f.val p.1 = f.val p.2) (hp : pairOK f p) :
    ∀ᶠ z : M × M in 𝓝 p, f.val z.1 = f.val z.2 → z = p := by
  obtain ⟨c,hc,hx,d,hd,hy,hi⟩ := hp he
  obtain ⟨U,hu,hU,F,hF,eF⟩ := (rawSmooth ht f p.1).2 c hc hx
  obtain ⟨W,hw,hW,G,hG,eG⟩ := (rawSmooth ht f p.2).2 d hd hy
  have df := (hF.contDiffAt (hu.mem_nhds hU)).hasStrictFDerivAt (by simp)
  have dg := (hG.contDiffAt (hw.mem_nhds hW)).hasStrictFDerivAt (by simp)
  rw [FiniteRegularity.coordinateDerivative_eq c _ _ hx _ ⟨F,df.hasFDerivAt,eF⟩,
      FiniteRegularity.coordinateDerivative_eq d _ _ hy _ ⟨G,dg.hasFDerivAt,eG⟩] at hi
  let A := diffBlock (fderiv ℝ F (c p.1).val) (fderiv ℝ G (d p.2).val)
  let L := ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr (blockOnto hi))
  let H := fun t : Euclidean m × Euclidean m => F t.1 - G t.2
  let i := fun z : M × M => ((c z.1).val,(d z.2).val)
  have h : HasStrictFDerivAt H (L : _ →L[ℝ] _) (i p) :=
    (df.comp (i p) (f := Prod.fst) (ContinuousLinearMap.fst ℝ (Euclidean m) (Euclidean m)).hasStrictFDerivAt).sub
      (dg.comp (i p) (f := Prod.snd) (ContinuousLinearMap.snd ℝ (Euclidean m) (Euclidean m)).hasStrictFDerivAt)
  let j := h.toOpenPartialHomeomorph H
  have hj : i p ∈ j.source := h.mem_toOpenPartialHomeomorph_source
  have ci : ContinuousAt i p :=
    (continuous_subtype_val.continuousAt.comp ((c.continuousAt hx).comp continuousAt_fst)).prodMk
      (continuous_subtype_val.continuousAt.comp ((d.continuousAt hy).comp continuousAt_snd))
  filter_upwards [ci (j.open_source.mem_nhds hj), (c.open_source.prod d.open_source).mem_nhds
    (show p ∈ c.source ×ˢ d.source from ⟨hx,hy⟩), eF.prod_nhds eG] with z hz hcd ev
  intro ez
  have eq : i z = i p := j.injOn hz hj (by
    change F (c z.1).val - G (d z.2).val = F (c p.1).val - G (d p.2).val
    rw [ev.1,ev.2,eF.eq_of_nhds,eG.eq_of_nhds,ez,he,sub_self,sub_self])
  exact Prod.ext (c.injOn hcd.1 hx (Subtype.ext (congrArg Prod.fst eq)))
    (d.injOn hcd.2 hy (Subtype.ext (congrArg Prod.snd eq)))

private lemma finishGood (ht : HasStandardEuclideanChart R) (f : SmoothMaps S R)
    (hf : IsSmoothImmersion S R f.val) (D : Set (M × M)) (ho : IsOpen D)
    (diag : ∀ x, (x,x) ∈ D) (hi : ∀ x y, (x,y) ∈ D → f.val x = f.val y → x = y)
    (hp : ∀ p ∈ Dᶜ, pairOK f p)
    (hq : ∀ p : M × M × M, (p.1,p.2.1) ∉ D ∧ (p.1,p.2.2) ∉ D ∧ p.2 ∉ D →
      tripleOK f p) : goodImmersion S R f := by
  have out (x y : M) (h : DoublePair f.val x y) : (x,y) ∉ D :=
    fun e => h.1 (hi x y e h.2)
  refine ⟨hf,?_,?_,?_⟩
  · intro z
    by_cases hs : Set.Subsingleton {x | f.val x = z}
    · exact Or.inl hs
    right
    unfold Set.Subsingleton at hs
    push Not at hs
    obtain ⟨x,hx,y,hy,hne⟩ := hs
    change f.val x = z at hx
    change f.val y = z at hy
    refine ⟨x,y,?_⟩
    intro t ht
    by_contra! h
    exact hq (x,y,t) ⟨out x y ⟨hne,hx.trans hy.symm⟩,
      out x t ⟨h.1.symm,hx.trans ht.symm⟩,out y t ⟨h.2.symm,hy.trans ht.symm⟩⟩
      ⟨hx.trans ht.symm,hy.trans ht.symm⟩
  · let A := {p : M × M | DoublePair f.val p.1 p.2}
    have hc : Continuous f.val := continuous_iff_continuousAt.mpr fun x => (f.property x).1
    have ha : IsCompact A := by
      have eq : A = Dᶜ ∩ {p | f.val p.1 = f.val p.2} := by
        ext p
        exact ⟨fun h => ⟨out _ _ h,h.2⟩,
          fun h => ⟨fun e => h.1 (by change (p.1,p.2) ∈ D; rw [e]; exact diag _),h.2⟩⟩
      rw [eq]
      exact (ho.isClosed_compl.inter (isClosed_eq (hc.comp continuous_fst)
        (hc.comp continuous_snd))).isCompact
    apply ha.finite
    rw [isDiscrete_iff_forall_mem_exists_isOpen]
    intro p h
    have he := isolated ht f p h.2 (hp p (out _ _ h))
    obtain ⟨U,hu,hop,hp⟩ := mem_nhds_iff.mp he
    exact ⟨U,hop,Set.eq_singleton_iff_unique_mem.mpr
      ⟨⟨hp,h⟩,fun q hq => hu hq.1 hq.2.2⟩⟩
  · intro x y h c hc hx d hd hy
    obtain ⟨e,he,hu,j,hj,hv,hin⟩ := hp (x,y) (out x y h) h.2
    rw [chartRange ht f hc hx he hu,chartRange ht f hd hy hj hv]
    exact blockCompl hin

private lemma approximate (hm : 0 < m) (ht : HasStandardEuclideanChart R)
    (f : SmoothMaps S R) (hf : IsSmoothImmersion S R f.val)
    (U : Set (SmoothMaps S R)) (hu : U ∈ 𝓝 f) :
    ∃ g ∈ U, goodImmersion S R g := by
  obtain ⟨D,ho,hd,hs⟩ := DImmOpen.stability S R f hf
  let K := {p : M × M × M | (p.1,p.2.1) ∉ D ∧ (p.1,p.2.2) ∉ D ∧ p.2 ∉ D}
  have hk : IsCompact K := by
    exact ((ho.isClosed_compl.preimage (continuous_fst.prodMk
      (continuous_fst.comp continuous_snd))).inter
        ((ho.isClosed_compl.preimage (continuous_fst.prodMk
          (continuous_snd.comp continuous_snd))).inter
          (ho.isClosed_compl.preimage continuous_snd))).isCompact
  have ne (x y : M) (h : (x,y) ∉ D) : x ≠ y := by
    rintro rfl
    exact h (hd x)
  let B := {g : SmoothMaps S R | IsSmoothImmersion S R g.val ∧
    ∀ x y, (x,y) ∈ D → g.val x = g.val y → x = y}
  have hb : B ∈ 𝓝 f := finer f (hs.mono fun _ h => ⟨h.1,h.2.1⟩)
  obtain ⟨g,hg,hq⟩ := denseTriples hm ht K hk
    (fun p h => ⟨ne _ _ h.1,ne _ _ h.2.1,ne _ _ h.2.2⟩)
    f (interior (U ∩ B)) (interior_mem_nhds.mpr (inter_mem hu hb))
  obtain ⟨V,W,hv,_,ha,hw,hh⟩ := generalized_tube_lemma (isCompact_singleton (x := g))
    hk tripleOpen (by
      rintro ⟨l,p⟩ ⟨hl,hp⟩
      change l = g at hl
      subst l
      exact hq p hp)
  obtain ⟨l,⟨⟨hl,hi,hj⟩,hlv⟩,hp⟩ := densePairs ht Dᶜ ho.isClosed_compl.isCompact
    (fun p h => ne _ _ h) g _ (inter_mem (mem_interior_iff_mem_nhds.mp hg)
      (hv.mem_nhds (ha (mem_singleton g))))
  exact ⟨l,hl,finishGood ht l hi D ho hd hj hp (fun p h => @hh (l,p) ⟨hlv,hw h⟩)⟩

end

/-- TOP02-5.2. The two stages use small translations on compact patches,
first removing triples and then making all double pairs transverse. -/
theorem transverseDoublePoints : Contracts.transverseDoublePointsType.{u} := by
  intro m hm a M _ S hS
  let := hS.1
  refine ⟨?_,fun T ht f hf U hu => approximate hm ht f hf U hu⟩
  obtain ⟨T,ht,f,hf⟩ := JointTopology.WeakWhitney.existsImmersion S
  obtain ⟨g,_,hg⟩ := approximate hm ht (S := S) ⟨f,hf.1⟩ hf univ univ_mem
  exact ⟨T,ht,g,hg⟩

end JointTopology.Differential
