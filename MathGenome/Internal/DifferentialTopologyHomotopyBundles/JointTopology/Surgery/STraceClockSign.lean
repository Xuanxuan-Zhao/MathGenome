import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.STraceLocal
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.STraceClockSign
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C3_1
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.STraceFrames
noncomputable section
namespace JointTopology.Surgery.TraceCharts
open SmoothManifolds HandleData SurgeryData TraceData Set ModelData OrientationData
  OrientationProducts OrientationProductData C3_1
universe u
variable {d k q : ℕ}
open TangentBundleData Filter Topology
universe v w
open BoundaryOrientationData BoundaryOrientations DifferentialData
open scoped ContDiff
set_option maxHeartbeats 300000

namespace ClockProof
/-- Test a plot equivalence using the entire parameter set in linear coordinates. -/
lemma chartExtension {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {n : ℕ} {b : ModelKind} {S : Manifold n b X}
    {i : Y → E} {j : Y → X} {y : Y}
    (ci : Continuous i) (inj : Function.Injective i)
    (h : matchesAt (ambient i) (charts S) j y)
    (c : ModelData.ModelChart n b X) (hc : c ∈ S.smoothStructure.val) (hy : j y ∈ c.source) :
    ∃ g : E → ModelData.Euclidean n, ContDiffAt ℝ ∞ g (i y) ∧
      ∀ᶠ t in 𝓝 y, g (i t) = (c (j t)).val := by
  let m := Module.finrank ℝ E
  let e : E ≃L[ℝ] ModelData.Euclidean m :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [ModelData.Euclidean,m])
  let a := Equiv.ofInjective (e ∘ i) (e.injective.comp inj)
  have p : ambient i (range (e ∘ i)) a.symm (a y) := by
    refine ⟨univ,isOpen_univ,mem_univ _,e.symm,e.symm.contDiff.contDiffOn,?_⟩
    filter_upwards with t
    apply e.injective
    rw [e.apply_symm_apply]
    exact (congrArg Subtype.val (a.apply_symm_apply t)).symm
  have t := ((h m _ a.symm (a y) (a.symm_apply_apply y)).mp p).2 c hc
    (by simpa only [Function.comp_apply,Equiv.symm_apply_apply] using hy)
  obtain ⟨U,hU,hm,g,hg,he⟩ := t
  have ca : Continuous a := (e.continuous.comp ci).subtype_mk _
  refine ⟨g ∘ e,(hg.contDiffAt (hU.mem_nhds hm)).comp (i y) e.contDiff.contDiffAt,?_⟩
  filter_upwards [(ca.tendsto y).eventually he] with z hz
  simp only [Function.comp_apply,Equiv.symm_apply_apply] at hz
  exact hz

lemma inverseChartExtension {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {b : ModelKind} {S : Manifold n b X}
    {i : Y → E} {j : Y → X} {y : Y}
    (cj : Continuous j) (inj : Function.Injective j)
    (h : matchesAt (ambient i) (charts S) j y)
    (c : ModelData.ModelChart n b X) (hc : c ∈ S.smoothStructure.val) (hy : j y ∈ c.source) :
    ∃ g : ModelData.Euclidean n → E, ContDiffAt ℝ ∞ g (c (j y)).val ∧
      ∀ᶠ t in 𝓝 y, g (c (j t)).val = i t := by
  let U := j ⁻¹' c.source
  let a : U → ModelData.Euclidean n := fun t => (c (j t.val)).val
  have ia : Function.Injective a := fun t s e => Subtype.ext
    (inj (c.injOn t.property s.property (Subtype.ext e)))
  let e := Equiv.ofInjective a ia
  let x : U := ⟨y,hy⟩
  let f : range a → Y := Subtype.val ∘ e.symm
  have ef : f (e x) = y := congrArg Subtype.val (e.symm_apply_apply x)
  have eq (z : range a) : (c (j (f z))).val = z.val :=
    congrArg Subtype.val (e.apply_symm_apply z)
  have hm (z : range a) : j (f z) ∈ c.source := (e.symm z).property
  have cf : ContinuousAt (j ∘ f) (e x) := by
    have co : Continuous (c ∘ (j ∘ f)) :=
      continuous_induced_rng.mpr (show Continuous (Subtype.val ∘ (c ∘ (j ∘ f))) from
        by rw [show Subtype.val ∘ (c ∘ (j ∘ f)) = Subtype.val from funext eq]; exact continuous_subtype_val)
    have ce : c.symm ∘ (c ∘ (j ∘ f)) = j ∘ f := funext fun z => c.left_inv (hm z)
    rw [← ce]
    exact (c.symm.continuousAt (c.map_source (hm (e x)))).comp (f := c ∘ (j ∘ f)) co.continuousAt
  have hp : charts S _ (j ∘ f) (e x) := by
    refine (DGlue.testChart S hc _ _ _ (hm _)).mpr ⟨cf,?_⟩
    exact ⟨univ,isOpen_univ,mem_univ _,id,contDiffOn_id,Eventually.of_forall fun z =>
      (eq z).symm⟩
  obtain ⟨V,hV,hx,g,hg,he⟩ := (h n _ f (e x) ef).mpr hp
  have ca : Continuous e := (continuous_subtype_val.comp
    (c.continuousOn.comp_continuous (cj.comp continuous_subtype_val)
      (fun t : U => t.property))).subtype_mk _
  refine ⟨g,hg.contDiffAt (hV.mem_nhds hx),?_⟩
  have ev := (ca.tendsto x).eventually he
  rw [nhds_subtype_eq_comap, eventually_comap] at ev
  filter_upwards [ev,(cj.tendsto y).eventually (c.open_source.mem_nhds hy)] with t ht hm'
  have et := ht (⟨t,hm'⟩ : U) rfl
  exact et.trans (congrArg i (congrArg Subtype.val (e.symm_apply_apply _)))

section PathFrames
variable {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ} {b : ModelKind} {S : Manifold n b X}
  {i : Y → E} {j : Y → X} {y : Y}

omit [FiniteDimensional ℝ E] in
lemma paramUnique {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (hi : IsEmbedding i) (hu : UniqueDiffWithinAt ℝ (range i) (i y))
    {f g : E → V} (hf : DifferentiableAt ℝ f (i y)) (hg : DifferentiableAt ℝ g (i y))
    (e : ∀ᶠ t in 𝓝 y, f (i t) = g (i t)) :
    fderiv ℝ f (i y) = fderiv ℝ g (i y) := by
  have he : f =ᶠ[𝓝[range i] (i y)] g := by
    rw [← hi.map_nhds_eq]
    exact e
  exact hu.eq (hf.hasFDerivAt.hasFDerivWithinAt.congr_of_eventuallyEq
    he.symm e.self_of_nhds.symm) hg.hasFDerivAt.hasFDerivWithinAt

end PathFrames
end ClockProof
open ClockProof
section BottomFrame
variable {L : Closed.{u} d} {a : Framing L k q} {P : Joined (topFoot a)}
  {D : Prepared P} {A : Prepared.Atlas D}
  {c : ModelData.ModelChart d L.kind L.X}

lemma oldChartNhds (oldEmb : oldEmbType.{u}) (P : Joined (topFoot a)) (x : c.source) :
    map (oldChart P c) (𝓝 (0,x)) = 𝓝 (P.bottom x.val) := by
  let U := (c.source ×ˢ ({1} : Set unitInterval)ᶜ)
  have ho : IsOpen (P.old '' U) := by
    rw [← P.quotient.isCoinducing.isOpen_preimage,isOpen_sum_iff]
    change IsOpen (P.old ⁻¹' (P.old '' U)) ∧ IsOpen (P.block ⁻¹' (P.old '' U))
    rw [preimage_image_eq _ P.left.injective]
    refine ⟨c.open_source.prod isClosed_singleton.isOpen_compl,?_⟩
    convert isOpen_empty (X := Handle k q) using 1
    ext z
    simp only [mem_preimage,mem_image,mem_empty_iff_false,iff_false]
    rintro ⟨w,hw,he⟩
    obtain ⟨p,rfl,_⟩ := (P.meet _ _).mp he
    exact hw.2 rfl
  rw [(oldEmb P c).map_nhds_eq]
  apply nhdsWithin_eq_nhds.mpr
  filter_upwards [ho.mem_nhds (show oldChart P c (0,x) ∈ P.old '' U from
    ⟨(x.val,0),⟨x.property,zero_ne_one⟩,rfl⟩)]
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨(z.2,⟨_,hz.1⟩),rfl⟩

lemma frameInverse {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {n : ℕ} {b : ModelKind} {S : Manifold n b X}
    {i : Y → E} {j : Y → X} {y : Y}
    (hi : IsEmbedding i) (hu : UniqueDiffWithinAt ℝ (range i) (i y))
    (h : matchesAt (ambient i) (charts S) j y)
    {R : E ≃ₗ[ℝ] TangentSpace S (j y)} (hr : IsParamFrame S i j y R)
    (e : ModelData.ModelChart n b X) (he : e ∈ S.smoothStructure.val) (hy : j y ∈ e.source)
    (C : TangentSpace S (j y) ≃ₗ[ℝ] ModelData.Euclidean n)
    (hC : IsChartCoordinates S (j y) e C) {G : ModelData.Euclidean n → E}
    (dg : DifferentiableAt ℝ G (e (j y)).val)
    (eg : ∀ᶠ t in 𝓝 y, G (e (j t)).val = i t) (v : E) :
    fderiv ℝ G (e (j y)).val (C (R v)) = v := by
  obtain ⟨F,hF,eF⟩ := chartExtension hi.continuous hi.injective h e he hy
  have df := hF.differentiableAt (by simp)
  have dg' : DifferentiableAt ℝ G (F (i y)) := eF.self_of_nhds.symm ▸ dg
  have eq := paramUnique hi hu (dg'.comp (i y) df) (differentiableAt_id (𝕜 := ℝ)) (by
    filter_upwards [eF,eg] with t ht ht'
    exact (congrArg G ht).trans ht')
  rw [fderiv_comp _ dg' df,fderiv_id,eF.self_of_nhds] at eq
  rw [hr e he hy C hC F df eF v]
  exact DFunLike.congr_fun eq v

lemma clockNoForward (clockEmb : clockEmbType.{u}) (clockUnique : clockUniqueType.{u}) (oldEmb : oldEmbType.{u}) (x : c.source)
    (hm : matchesAt (ambient (clockVal c)) (charts A.S) (oldChart P c) (0,x))
    (R : Clock d ≃ₗ[ℝ] TangentSpace A.S (P.bottom x.val))
    (hr : IsParamFrame A.S (clockVal c) (oldChart P c) (0,x) R) :
    NoForward A.S (P.bottom x.val) (R (-1,0)) := by
  rintro ⟨γ,hγ⟩
  obtain ⟨e,he,hy⟩ := A.S.smoothStructure.property.1.1 (P.bottom x.val)
  let C := coordinateDerivationEquiv A.S (P.bottom x.val) e he hy
  have hC := coordinateDerivationEquiv_isChartCoordinates A.S (P.bottom x.val) e he hy
  obtain ⟨G,hG,eg⟩ := inverseChartExtension (oldEmb P c).continuous (oldEmb P c).injective hm e he hy
  have dg := hG.differentiableAt (by simp)
  have inv := frameInverse (clockEmb c) (clockUnique c _ (mem_range_self _)) hm hr
    e he hy C hC dg eg (-1,0)
  have hd : HasDerivWithinAt (fun t => (e (γ t)).val) (C (R (-1,0))) (Ici 0) 0 :=
    hasDerivWithinAt_pi.mpr fun i =>
      hγ.2 (coordinateGerm A.S _ e he hy i) (fun y => (e y).val i) rfl
  have h := dg.hasFDerivAt.comp_hasDerivWithinAt_of_eq 0 hd
    (by rw [hγ.1.1]; rfl)
  erw [inv] at h
  have pos : ∀ᶠ z in 𝓝 (P.bottom x.val), 0 ≤ (G (e z).val).1 := by
    rw [← oldChartNhds oldEmb P x]
    exact eventually_map.mpr (eg.mono fun t ht => by rw [ht]; exact t.1.property.1)
  have ct : Tendsto γ (𝓝[Ici (0:ℝ)] 0) (𝓝 (P.bottom x.val)) := by
    rw [← hγ.1.1]; exact hγ.1.2.1
  have hf : HasDerivWithinAt (fun t => (G (e (γ t)).val).1) (-1) (Ici 0) 0 :=
    (ContinuousLinearMap.fst ℝ ℝ (ModelData.Euclidean d)).hasFDerivAt.comp_hasDerivWithinAt 0 h
  have bad := DGlue.slopeNonpos hf.neg (by
    filter_upwards [ct.eventually pos] with t ht
    change -(G (e (γ t)).val).1 ≤ -(G (e (γ 0)).val).1
    rw [hγ.1.1,show G (e (P.bottom x.val)).val = _ from eg.self_of_nhds]
    exact neg_le_neg ht)
  exact (not_le_of_gt (neg_pos.mpr (neg_one_lt_zero (R := ℝ)))) bad

lemma clockHorizontal (clockEmb : clockEmbType.{u}) (spaceEmb : spaceEmbType.{u}) (hc : c ∈ L.smooth.smoothStructure.val) (x : c.source)
    (hm : matchesAt (ambient (clockVal c)) (charts A.S) (oldChart P c) (0,x))
    (R : Clock d ≃ₗ[ℝ] TangentSpace A.S (P.bottom x.val))
    (hr : IsParamFrame A.S (clockVal c) (oldChart P c) (0,x) R)
    (E : TangentSpace L.smooth x.val ≃ₗ[ℝ] ModelData.Euclidean d)
    (hE : IsChartCoordinates L.smooth x.val c E)
    (hs : IsSmooth L.smooth A.S P.bottom)
    (i : TangentSpace L.smooth x.val →ₗ[ℝ] TangentSpace A.S (P.bottom x.val))
    (hi : IsDifferential L.smooth A.S P.bottom x.val i)
    (v : TangentSpace L.smooth x.val) : i v = R (0,E v) := by
  obtain ⟨e,he,hy⟩ := A.S.smoothStructure.property.1.1 (P.bottom x.val)
  obtain ⟨K⟩ := TangentBundle.fiberCoordinates_exists A.S
  let C := K.equiv e he _ hy
  have hC := K.isCoordinates e he _ hy
  obtain ⟨F,hF,eF⟩ := chartExtension (clockEmb c).continuous (clockEmb c).injective hm e he hy
  obtain ⟨U,ho,hu,H,hH,eH⟩ := (hs x.val).2 c hc e he x.property hy
  let J := ContinuousLinearMap.inr ℝ ℝ (ModelData.Euclidean d)
  have df := hF.differentiableAt (by simp)
  have dh := (hH.contDiffAt (ho.mem_nhds hu)).differentiableAt (by simp)
  have ud : UniqueDiffWithinAt ℝ (range (fun z : c.source => (c z.val).val)) (c x.val).val := by
    apply (uniqueDiffOn_modelDomain c.open_target _ ⟨_,c.map_source x.property,rfl⟩).mono
    rintro _ ⟨p,hp,rfl⟩
    exact ⟨⟨_,c.map_target hp⟩,congrArg Subtype.val (c.right_inv hp)⟩
  have dF : DifferentiableAt ℝ F (J (c x.val).val) := df
  have eq := paramUnique (y := x) (spaceEmb c) ud dh
    (dF.comp _ J.differentiableAt) (by
      filter_upwards [(continuous_subtype_val.tendsto x).eventually eH,
        ((continuous_const (y := (0 : unitInterval))).prodMk continuous_id).tendsto x |>.eventually eF]
        with y ey ey'
      exact ey.trans ey'.symm)
  apply C.injective
  have e1 := differential_jacobian L.smooth A.S P.bottom hs x.val i hi c e hc he
    x.property hy E C hE hC U H ho hu hH eH v
  have e2 := hr e he hy C hC F df eF (0,E v)
  rw [fderiv_comp _ dF J.differentiableAt,J.fderiv] at eq
  exact e1.trans ((DFunLike.congr_fun eq (E v)).trans e2.symm)

def ClockPositive {U : Type u} [AddCommGroup U] [Module ℝ U]
    (E : U ≃ₗ[ℝ] ModelData.Euclidean d) (o : Module.Ray ℝ (⋀[ℝ]^d U))
    (r : Module.Ray ℝ (⋀[ℝ]^(d+1) (Clock d))) : Prop :=
  ∀ η, IsPositive o η → IsPositive r (normalWedge (lateral E) (1,0) η)

lemma clockTime {U V : Type u} [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    (E : U ≃ₗ[ℝ] ModelData.Euclidean d) (R : Clock d ≃ₗ[ℝ] V)
    (i : U →ₗ[ℝ] V) (hi : ∀ v, i v = R (0,E v))
    (o : Module.Ray ℝ (⋀[ℝ]^d U)) (r : Module.Ray ℝ (⋀[ℝ]^(d+1) (Clock d)))
    (h : ∀ η, IsPositive (-o) η →
      IsPositive (Module.Ray.map (determinantMap (d+1) R) r) (normalWedge i (R (-1,0)) η)) :
    ClockPositive E o r := by
  intro η hη
  have hneg : IsPositive (-o) (-η) := (posOpposite _ _).mpr (by rwa [neg_neg])
  have e : i = R.toLinearMap.comp (lateral E) := LinearMap.ext hi
  have ht := h _ hneg
  rw [show R (-1,0) = -R (1,0) by rw [← map_neg]; simp,Time.reverseWedge,e,
    ← normalWedge_map] at ht
  exact (positive_map_iff _ _ _).mp ht

end BottomFrame
set_option Elab.async false
set_option maxHeartbeats 150000
section ClockEnd
variable {L : Closed.{u} d} {a : Framing L k q} {P : Joined (topFoot a)}
    {D : Prepared P} {A : Prepared.Atlas D}



lemma clockStart (clockEmb : clockEmbType.{u}) (clockUnique : clockUniqueType.{u}) (oldEmb : oldEmbType.{u}) (spaceEmb : spaceEmbType.{u}) {o : Orientation L.smooth} {l : ∀ p, DeterminantRay A.S (P.old p)}
    (low : BottomRays A o l)
    (hs : IsSmooth L.smooth A.S P.bottom)
    (c : ModelData.ModelChart d L.kind L.X) (hc : c ∈ L.smooth.smoothStructure.val)
    (x : c.source)
    (E : TangentData.TangentSpace L.smooth x.val ≃ₗ[ℝ] ModelData.Euclidean d)
    (hE : IsChartCoordinates L.smooth x.val c E)
    (hm : matchesAt (ambient (clockVal c)) (charts A.S) (oldChart P c) (0,x))
    (R : Clock d ≃ₗ[ℝ] TangentData.TangentSpace A.S (P.bottom x.val))
    (hR : IsParamFrame A.S (clockVal c) (oldChart P c) (0,x) R)
    (r : Module.Ray ℝ (⋀[ℝ]^(d+1) (Clock d)))
    (er : l (x.val,0) = readFrame A.S (P.bottom x.val) R r) :
    ClockPositive E (o.val x.val) r := by
  obtain ⟨i,hi,pos⟩ := low x.val
  have no := clockNoForward (A := A) clockEmb clockUnique oldEmb x hm R hR
  have hor := clockHorizontal (A := A) clockEmb spaceEmb hc x hm R hR E hE hs i hi
  have step := clockTime (U := TangentData.TangentSpace L.smooth x.val)
    (V := TangentData.TangentSpace A.S (P.bottom x.val)) E R i hor (o.val x.val) r
  have h := pos _ no
  rw [er] at h
  have done := step h
  exact done
end ClockEnd

theorem clockEndFrame_conditional (clockEmb : clockEmbType.{u}) (clockUnique : clockUniqueType.{u}) (oldEmb : oldEmbType.{u}) (oldMatch : oldMatchType.{u}) (spaceEmb : spaceEmbType.{u}) (transferRead : transferReadType.{u,u}) :
    clockEndFrameType.{u} := by
  intro d k q L a P D A o l hl low hs p hp c hc hx E hE
  let x : c.source := ⟨a.a p,hx⟩
  let path := fun t : unitInterval => (t,x)
  have cp : Continuous path := continuous_id.prodMk continuous_const
  have hm := oldMatch A p hp c hc hx
  have dim : Module.finrank ℝ (Clock d) = d+1 := by
    simp [Clock,ModelData.Euclidean,Module.finrank_prod,Nat.add_comm]
  have ha : Along A.S (oldChart P c) (fun y => l (y.2.val,y.1)) :=
    by
      have cont : Continuous (fun y : unitInterval × c.source => (y.2.val,y.1)) := by fun_prop
      exact fun K b hb y hy => (cont.tendsto y).eventually (hl K b hb _ hy)
  have tr := transferRead (E := Clock d) (S := A.S) (x := (0,x)) (y := (1,x)) (clockEmb c) (oldEmb P c) (clockUnique c) dim ha path cp
    rfl rfl hm (ClockPositive E (o.val (a.a p)))
  have start := clockStart (A := A) (o := o) (l := l) clockEmb clockUnique oldEmb spaceEmb low hs c hc x E hE (hm 0)
  have done := tr start
  exact done
end JointTopology.Surgery.TraceCharts

universe v8_closure_9de1c0051e7008b2_u0
theorem _root_.«JointTopology».«Surgery».«TraceCharts».«clockEndFrame» : _root_.«JointTopology».«Surgery».«TraceCharts».«clockEndFrameType».{v8_closure_9de1c0051e7008b2_u0} :=
  @_root_.«JointTopology».«Surgery».«TraceCharts».«clockEndFrame_conditional».{v8_closure_9de1c0051e7008b2_u0} (@_root_.«JointTopology».«Surgery».«TraceCharts».«clockEmb».{v8_closure_9de1c0051e7008b2_u0}) (@_root_.«JointTopology».«Surgery».«TraceCharts».«clockUnique».{v8_closure_9de1c0051e7008b2_u0}) (@_root_.«JointTopology».«Surgery».«TraceCharts».«oldEmb».{v8_closure_9de1c0051e7008b2_u0}) (@_root_.«JointTopology».«Surgery».«TraceCharts».«oldMatch».{v8_closure_9de1c0051e7008b2_u0}) (@_root_.«JointTopology».«Surgery».«TraceCharts».«spaceEmb».{v8_closure_9de1c0051e7008b2_u0}) (@_root_.«JointTopology».«Surgery».«TraceCharts».«transferRead».{v8_closure_9de1c0051e7008b2_u0, v8_closure_9de1c0051e7008b2_u0})
