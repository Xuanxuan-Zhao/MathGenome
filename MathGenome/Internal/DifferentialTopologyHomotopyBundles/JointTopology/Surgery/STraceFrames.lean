import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.STraceLocal
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.STraceFrames
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C3_1

noncomputable section
namespace JointTopology.Surgery.TraceCharts
open SmoothManifolds HandleData SurgeryData TraceData Set ModelData OrientationData
  OrientationProducts OrientationProductData C3_1
universe u
variable {d k q : ℕ}
set_option maxHeartbeats 170000

open TangentBundleData Filter Topology
universe v w
section Along
variable {X : Type u} [TopologicalSpace X] {n : ℕ} {b : ModelKind}
    (S : Manifold n b X) {Y : Type v} [TopologicalSpace Y]

variable {S}
lemma Along.comp {f : Y → X} {r : ∀ y, DeterminantRay S (f y)}
    (h : Along S f r) {Z : Type w} [TopologicalSpace Z] {g : Z → Y} (hg : Continuous g) :
    Along S (f ∘ g) (fun z => r (g z)) :=
  fun K c hc z hz => (hg.tendsto z).eventually (h K c hc _ hz)

private lemma compareEq {A B C : Type*} (i : A ≃ C) (j : B ≃ C)
    {a a' : A} {b b' : B} (h : i a = j b) (h' : i a' = j b') :
    (a = a') = (b = b') := by
  rw [← i.injective.eq_iff, ← j.injective.eq_iff, h,h']

lemma Along.agree [PreconnectedSpace Y] {f g : Y → X}
    {r : ∀ y, DeterminantRay S (f y)} {s : ∀ y, DeterminantRay S (g y)}
    (hr : Along S f r) (hs : Along S g s) (e : ∀ y, f y = g y)
    (y : Y) (hy : HEq (r y) (s y)) (z : Y) : HEq (r z) (s z) := by
  obtain rfl := funext e
  obtain ⟨K⟩ := TangentBundle.fiberCoordinates_exists S
  have h : IsLocallyConstant (fun t => r t = s t) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro t
    obtain ⟨c,hc,ht⟩ := S.smoothStructure.property.1.1 (f t)
    filter_upwards [hr K c hc t ht,hs K c hc t ht] with a ha hb
    obtain ⟨ha,ea⟩ := ha
    obtain ⟨_,eb⟩ := hb
    exact compareEq (Module.Ray.map (determinantCoordinates K c hc ⟨f a,ha⟩))
      (Module.Ray.map (determinantCoordinates K c hc ⟨f t,ht⟩)) ea eb
  exact heq_of_eq ((h.apply_eq_of_preconnectedSpace y z).mp (eq_of_heq hy))

end Along
open BoundaryOrientationData BoundaryOrientations
open scoped ContDiff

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

section Avoid
open RimData
variable {L : Closed.{u} d} {a : Framing L k q} {P : Joined (topFoot a)}
    (D : Prepared P)

lemma coreOutside {p : Handle k q} (hp : p.2.val = 0) : P.block p ∉ D.zone := by
  rintro ⟨z,_,hz⟩
  exact (D.toCorner.block_ne p ⟨_,hz⟩).2 hp

lemma axisOutside (p : Wall k q) (hp : p.2.val = 0) (t : unitInterval) :
    P.old (a.a p,t) ∉ D.zone := by
  rintro ⟨z,_,hz⟩
  change D.j (z.1,D.change.symm z.2) = _ at hz
  generalize (z.1,D.change.symm z.2) = w at hz
  rcases splitAngle w with ⟨x,rfl⟩|⟨x,rfl⟩
  · have e := P.left.injective ((D.old x).symm.trans hz)
    have eq := D.full.1.injective ((D.agrees p).trans (congrArg Prod.fst e).symm)
    have hn : ‖p.2.val‖ = 1 - x.2.val.2 :=
      (congrArg (fun v : Wide k q D.R => ‖v.2.val‖) eq).trans (leftNorm D.small D.bound x)
    rw [hp,norm_zero] at hn
    linarith [D.small,(abs_lt.mp x.2.property.1.2).2]
  · obtain ⟨v,hv,he⟩ := (P.meet _ _).mp (hz.symm.trans (D.block x))
    have ev : v = p := a.emb.injective (congrArg Prod.fst hv)
    subst v
    exact (D.toCorner.block_ne (wall p) ⟨_,(D.block x).trans (congrArg P.block he.symm)⟩).2 hp
end Avoid

set_option maxHeartbeats 200000

open DifferentialData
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

lemma frameFromChart (hi : IsEmbedding i) (hj : Continuous j)
    (hu : UniqueDiffWithinAt ℝ (range i) (i y))
    (K : FiberCoordinates S)
    (c : ModelData.ModelChart n b X) (hc : c ∈ S.smoothStructure.val) (hy : j y ∈ c.source)
    (F : E → ModelData.Euclidean n) (hf : DifferentiableAt ℝ F (i y))
    (ef : ∀ᶠ t in 𝓝 y, F (i t) = (c (j t)).val)
    (L : E ≃ₗ[ℝ] TangentSpace S (j y))
    (eq : ∀ z, K.equiv c hc (j y) hy (L z) = fderiv ℝ F (i y) z) :
    IsParamFrame S i j y L := by
  intro a ha hya C hC G hg eg z
  obtain ⟨U,hU,hm,H,hH,eH⟩ :=
    chartContDiffAt_of_compatible (S.smoothStructure.property.1.2 c hc a ha) hy hya
  have dh : DifferentiableAt ℝ H (F (i y)) := by
    rw [ef.self_of_nhds]
    exact (hH.contDiffAt (hU.mem_nhds hm)).differentiableAt (by simp)
  have e : ∀ᶠ t in 𝓝 y, (H ∘ F) (i t) = G (i t) := by
    filter_upwards [ef,eg,(hj.tendsto y).eventually eH] with t ht ht' h
    exact (congrArg H ht).trans (h.trans ht'.symm)
  rw [← paramUnique hi hu (dh.comp (i y) hf) hg e, fderiv_comp _ dh hf,
    ContinuousLinearMap.comp_apply,ef.self_of_nhds,← eq,
    TangentBundle.chartCoordinates_unique hC (K.isCoordinates a ha _ hya)]
  exact TangentBundle.transition_jacobian S K c a hc ha _ hy hya U H hU hm hH eH (L z)

lemma paramFrame_exists (hi : IsEmbedding i) (hj : IsEmbedding j)
    (hu : UniqueDiffWithinAt ℝ (range i) (i y))
    (dim : Module.finrank ℝ E = n)
    (h : matchesAt (ambient i) (charts S) j y) :
    ∃ L, IsParamFrame S i j y L := by
  obtain ⟨K⟩ := TangentBundle.fiberCoordinates_exists S
  obtain ⟨c,hc,hy⟩ := S.smoothStructure.property.1.1 (j y)
  obtain ⟨F,hF,eF⟩ := chartExtension hi.continuous hi.injective h c hc hy
  obtain ⟨G,hG,eG⟩ := inverseChartExtension hj.continuous hj.injective h c hc hy
  have df := hF.differentiableAt (by simp)
  have dg : DifferentiableAt ℝ G (F (i y)) := by
    rw [eF.self_of_nhds]
    exact hG.differentiableAt (by simp)
  have e := paramUnique hi hu (dg.comp (i y) df) (differentiableAt_id (𝕜 := ℝ)) (by
    filter_upwards [eF,eG] with t ht ht'
    exact (congrArg G ht).trans ht')
  rw [fderiv_comp _ dg df,fderiv_id] at e
  have hinj : Function.Injective (fderiv ℝ F (i y)).toLinearMap :=
    Function.LeftInverse.injective (g := fderiv ℝ G (F (i y))) (fun z => DFunLike.congr_fun e z)
  have bij : Function.Bijective (fderiv ℝ F (i y)).toLinearMap :=
    ⟨hinj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp [ModelData.Euclidean,dim])).mp hinj⟩
  let C := K.equiv c hc (j y) hy
  let L := (LinearEquiv.ofBijective _ bij).trans C.symm
  exact ⟨L,frameFromChart hi hj.continuous hu K c hc hy F df eF L
    (fun z => C.apply_symm_apply _)⟩

lemma mapFrameRay {U : Type*} {V : Type*} {W : Type*}
    [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (n : ℕ) (L : U ≃ₗ[ℝ] V) (C : V ≃ₗ[ℝ] W)
    (r : Module.Ray ℝ (⋀[ℝ]^n U)) :
    Module.Ray.map (determinantMap n C) (Module.Ray.map (determinantMap n L) r) =
    Module.Ray.map (determinantMap n (L.trans C)) r := by
  rw [determinantMap_trans,rayMap_trans]

lemma nearbySign (L : E ≃ₗ[ℝ] ModelData.Euclidean n)
    {x : E} {F : E → ModelData.Euclidean n} (hf : ContDiffAt ℝ ∞ F x)
    (he : ∀ v, L v = fderiv ℝ F x v) :
    ∀ᶠ z in 𝓝 x, ∀ M : E ≃ₗ[ℝ] ModelData.Euclidean n,
      (∀ v, M v = fderiv ℝ F z v) → 0 < (L.symm.trans M).toLinearMap.det := by
  let A := L.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hc : ContinuousAt (fun z => ((fderiv ℝ F z).comp A).det) x :=
    ContinuousLinearMap.continuous_det.continuousAt.comp
      (f := fun z => (fderiv ℝ F z).comp A)
      ((hf.fderiv_right (m := 1) (by simp)).continuousAt.clm_comp continuousAt_const)
  have h : 0 < ((fderiv ℝ F x).comp A).det := by
    have eq : (fderiv ℝ F x).comp A = ContinuousLinearMap.id ℝ _ := by
      apply ContinuousLinearMap.ext; intro v
      rw [ContinuousLinearMap.comp_apply,← he]
      exact L.apply_symm_apply _
    rw [eq]
    change 0 < (LinearMap.id (R := ℝ) (M := ModelData.Euclidean n)).det
    simp
  filter_upwards [hc.eventually (lt_mem_nhds h)] with z hz
  intro M hm
  have eq : (L.symm.trans M).toLinearMap = ((fderiv ℝ F z).comp A).toLinearMap :=
    LinearMap.ext fun v => hm (L.symm v)
  rw [eq]
  exact hz

omit [FiniteDimensional ℝ E] in
lemma sameFrameRay (L M : E ≃ₗ[ℝ] ModelData.Euclidean n)
    (h : 0 < (L.symm.trans M).toLinearMap.det) (r : Module.Ray ℝ (⋀[ℝ]^n E)) :
    Module.Ray.map (determinantMap n M) r = Module.Ray.map (determinantMap n L) r := by
  have eq : L.trans (L.symm.trans M) = M := by ext v; simp
  have he := mapFrameRay n L (L.symm.trans M) r
  rw [eq,topExterior_ray_map,ite_eq_left h] at he
  exact he.symm

variable {Z : Type w} [TopologicalSpace Z] {p : Z → Y}


lemma familyRay {U : Z → Prop} (x : Z) (hx : U x)
    (B : ∀ t, U t → E ≃ₗ[ℝ] ModelData.Euclidean n)
    (u : Z → E) (hu : Continuous u) (F : E → ModelData.Euclidean n)
    (hf : ContDiffAt ℝ ∞ F (u x)) (r : Module.Ray ℝ (⋀[ℝ]^n E))
    (h : ∀ᶠ t in 𝓝 x, ∃ ht, ∀ v, B t ht v = fderiv ℝ F (u t) v) :
    ∀ᶠ t in 𝓝 x, ∃ ht, Module.Ray.map (determinantMap n (B t ht)) r =
      Module.Ray.map (determinantMap n (B x hx)) r := by
  have hsign := nearbySign (B x hx) hf h.self_of_nhds.choose_spec
  filter_upwards [h,(hu.tendsto x).eventually hsign] with t ht he
  obtain ⟨ht,eq⟩ := ht
  exact ⟨ht,sameFrameRay _ _ (he _ eq) r⟩

omit [FiniteDimensional ℝ E] in
lemma frameCoordinateEq (x : X) (K : FiberCoordinates S)
    (c : ModelData.ModelChart n b X) (hc : c ∈ S.smoothStructure.val) (hx : x ∈ c.source)
    (L : E ≃ₗ[ℝ] TangentSpace S x) (r : Module.Ray ℝ (⋀[ℝ]^n E)) :
    Module.Ray.map (determinantCoordinates K c hc ⟨x,hx⟩) (Module.Ray.map (determinantMap n L) r) =
    Module.Ray.map (determinantMap n (L.trans (K.equiv c hc x hx))) r := by
  have h : determinantCoordinates K c hc ⟨x,hx⟩ = determinantMap n (K.equiv c hc x hx) := rfl
  rw [h,mapFrameRay]

lemma alongFrames (hi : IsEmbedding i) (hj : Continuous j)
    (hp : Continuous p) (hm : ∀ z, matchesAt (ambient i) (charts S) j (p z))
    (L : ∀ z, E ≃ₗ[ℝ] TangentSpace S (j (p z)))
    (hl : ∀ z, IsParamFrame S i j (p z) (L z)) (r : Module.Ray ℝ (⋀[ℝ]^n E)) :
    Along S (j ∘ p) (fun z => Module.Ray.map (determinantMap n (L z)) r) := by
  intro K c hc z hz
  obtain ⟨F,hF,eF⟩ := chartExtension hi.continuous hi.injective (hm z) c hc hz
  let C (t) (ht : j (p t) ∈ c.source) := K.equiv c hc (j (p t)) ht
  let B (t) (ht : j (p t) ∈ c.source) := (L t).trans (C t ht)
  have ev := familyRay (U := fun t => j (p t) ∈ c.source) z hz B (i ∘ p)
      (hi.continuous.comp hp) F hF r (by
    have df := (hF.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)
    filter_upwards [((hi.continuous.comp hp).tendsto z).eventually df,
      (hp.tendsto z).eventually (eventually_eventually_nhds.mpr eF),
      ((hj.comp hp).tendsto z).eventually (c.open_source.eventually_mem hz)] with t dt et mt
    exact ⟨mt,hl t c hc mt (C t mt) (K.isCoordinates c hc _ mt) F
      (dt.differentiableAt (by simp)) et⟩)
  refine ev.mono ?_
  rintro t ⟨mt,eq⟩
  exact ⟨mt,(frameCoordinateEq (j (p t)) K c hc mt (L t) r).trans
    (eq.trans (frameCoordinateEq (j (p z)) K c hc hz (L z) r).symm)⟩

lemma frameTransport [PreconnectedSpace Z] (hi : IsEmbedding i) (hj : Continuous j)
    (hp : Continuous p) (hm : ∀ z, matchesAt (ambient i) (charts S) j (p z))
    (L : ∀ z, E ≃ₗ[ℝ] TangentSpace S (j (p z)))
    (hl : ∀ z, IsParamFrame S i j (p z) (L z))
    {s : ∀ z, DeterminantRay S (j (p z))} (hs : Along S (j ∘ p) s)
    (r : Module.Ray ℝ (⋀[ℝ]^n E)) (x : Z)
    (hx : s x = Module.Ray.map (determinantMap n (L x)) r) (y : Z) :
    s y = Module.Ray.map (determinantMap n (L y)) r :=
  eq_of_heq (hs.agree (alongFrames hi hj hp hm L hl r) (fun _ => rfl) x (heq_of_eq hx) y)

end PathFrames

section TransferFrames
variable {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ} {b : ModelKind} {S : Manifold n b X}
  {i : Y → E} {j : Y → X}

lemma transferFrames (hi : IsEmbedding i) (hj : IsEmbedding j)
    (hu : UniqueDiffOn ℝ (range i)) (dim : Module.finrank ℝ E = n)
    {s : ∀ y, DeterminantRay S (j y)} (hs : Along S j s)
    {x y : Y} (p : unitInterval → Y) (hp : Continuous p)
    (e0 : p 0 = x) (e1 : p 1 = y)
    (hm : ∀ t, matchesAt (ambient i) (charts S) j (p t))
    (Q : Module.Ray ℝ (⋀[ℝ]^n E) → Prop)
    (start : ∀ R, IsParamFrame S i j x R → ∀ r,
      s x = Module.Ray.map (determinantMap n R) r → Q r) :
    ∃ R, IsParamFrame S i j y R ∧ ∃ r,
      s y = Module.Ray.map (determinantMap n R) r ∧ Q r := by
  subst x y
  choose L hl using fun t => paramFrame_exists hi hj (hu _ (mem_range_self (p t))) dim (hm t)
  obtain ⟨r,er⟩ := (Module.Ray.map (determinantMap n (L 0))).surjective (s (p 0))
  have last := frameTransport hi hj.continuous hp hm L hl (hs.comp hp) r 0 er.symm 1
  exact ⟨L 1,hl 1,r,last,start _ (hl 0) _ er.symm⟩

end TransferFrames

section Shift
variable {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n : ℕ} {b : ModelKind} {S : Manifold n b X}
  {i : Y → E} {j : Y → X}

variable [FiniteDimensional ℝ E]

lemma transferRead (hi : IsEmbedding i) (hj : IsEmbedding j)
    (hu : UniqueDiffOn ℝ (range i)) (dim : Module.finrank ℝ E = n)
    {s : ∀ y, DeterminantRay S (j y)} (hs : Along S j s)
    {x y : Y} (p : unitInterval → Y) (hp : Continuous p)
    (e0 : p 0 = x) (e1 : p 1 = y)
    (hm : ∀ t, matchesAt (ambient i) (charts S) j (p t))
    (Q : Module.Ray ℝ (⋀[ℝ]^n E) → Prop)
    (start : ∀ R, IsParamFrame S i j x R → ∀ r,
      s x = readFrame S (j x) R r → Q r) :
    ∃ R, IsParamFrame S i j y R ∧ ∃ r, s y = readFrame S (j y) R r ∧ Q r :=
  transferFrames hi hj hu dim hs p hp e0 e1 hm Q start
lemma transferFixed (hi : IsEmbedding i) (hj : IsEmbedding j)
    (hu : UniqueDiffOn ℝ (range i)) (dim : Module.finrank ℝ E = n)
    {s : ∀ y, DeterminantRay S (j y)} (hs : Along S j s)
    {x y : Y} (p : unitInterval → Y) (hp : Continuous p)
    (e0 : p 0 = x) (e1 : p 1 = y)
    (hm : ∀ t, matchesAt (ambient i) (charts S) j (p t))
    (h : Module.Ray ℝ (⋀[ℝ]^n E))
    (start : ∀ R, IsParamFrame S i j x R →
      s x = readFrame S (j x) R h) :
    ∃ R, IsParamFrame S i j y R ∧ s y = readFrame S (j y) R h := by
  obtain ⟨R,hR,r',er,eq⟩ := transferRead hi hj hu dim hs p hp e0 e1 hm
    (fun v => h = v) (fun B hB u hu =>
      (readFrame S (j x) B).injective ((start B hB).symm.trans hu))
  exact ⟨R,hR,eq.symm ▸ er⟩

end Shift

section AxisPlots

lemma ambientCongr {Y : Type*} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Y → E) {n : ℕ} {s : Set (ModelData.Euclidean n)} {f g : s → Y} {x : s}
    (e : f =ᶠ[𝓝 x] g) : ambient i s f x ↔ ambient i s g x :=
  ⟨fun ⟨U,ho,hu,F,hF,he⟩ => ⟨U,ho,hu,F,hF,he.trans (e.fun_comp i)⟩,
   fun ⟨U,ho,hu,F,hF,he⟩ => ⟨U,ho,hu,F,hF,he.trans (e.symm.fun_comp i)⟩⟩

lemma goodContinuous {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {s : Set (ModelData.Euclidean n)} {x : s} {f : s → E}
    (h : Good x f) : ContinuousAt f x := by
  obtain ⟨U,ho,hu,F,hF,he⟩ := h
  exact (((hF.contDiffAt (ho.mem_nhds hu)).continuousAt).comp continuousAt_subtype_val).congr he

lemma restrictTest {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]
    {Z : Type w} [TopologicalSpace Z] {n : ℕ} {b : ModelKind} {S : Manifold n b X}
    {j : Y → X} {i : Z → Y} (hj : IsEmbedding j) (hi : IsOpenEmbedding i)
    {R : Plots Y} {y : Y} (hy : y ∈ range i)
    (congr : ∀ m (s : Set (ModelData.Euclidean m)) (f g : s → Y) x,
      f =ᶠ[𝓝 x] g → (R s f x ↔ R s g x))
    (cont : ∀ m (s : Set (ModelData.Euclidean m)) (f : s → Y) x,
      R s f x → ContinuousAt f x)
    (test : ∀ m (s : Set (ModelData.Euclidean m)) (f : s → Z) x,
      R s (i ∘ f) x ↔ charts S s (j ∘ i ∘ f) x) :
    matchesAt R (charts S) j y := by
  intro m s f x ex
  have transfer (cf : ContinuousAt f x) : R s f x ↔ charts S s (j ∘ f) x := by
    have : Nonempty Z := ⟨hy.choose⟩
    let g := Function.invFun i ∘ f
    have e : i ∘ g =ᶠ[𝓝 x] f := by
      filter_upwards [cf.eventually (hi.isOpen_range.eventually_mem (show f x ∈ range i by rw [ex]; exact hy))] with z hz
      exact Function.invFun_eq hz
    exact (congr m s _ _ x e).symm.trans ((test _ _ g x).trans (DGlue.chartsCongr S (e.fun_comp j)))
  exact ⟨fun h => (transfer (cont m s f x h)).mp h, fun h =>
    (transfer (hj.toIsInducing.continuousAt_iff.mpr h.1)).mpr h⟩

variable {L : Closed.{u} d} {a : Framing L k q} {P : Joined (topFoot a)}
    {D : Prepared P} (A : Prepared.Atlas D)

def bandStart (D : Prepared P) (p : Wall k q) (hp : p.2.val = 0) :
    inside k q (D.s/2) × Half D.r :=
  (⟨p,by change ‖p.2.val‖ < _; rw [hp,norm_zero]; linarith [D.smaller,D.small]⟩,
    ⟨0,le_rfl,D.pos⟩)

lemma cylinderMatch (p : Wall k q) (hp : p.2.val = 0) (t : unitInterval) :
    matchesAt (cyl L) (charts A.S) P.old (a.a p,t) := by
  by_cases e : t = 1
  · subst t
    have h := cylinderBandProduct a D.small (insideOpen (D.s/2)) (insideSub (half_pos D.spos))
    refine restrictTest P.left h.1 ⟨bandStart D p hp,Prod.ext rfl (Subtype.ext (sub_zero _))⟩ ?_ ?_ ?_
    · intro m s f g x e
      exact and_congr (DGlue.chartsCongr _ (e.fun_comp Prod.fst))
        (ambientCongr Subtype.val (e.fun_comp Prod.snd))
    · intro m s f x h
      exact h.1.1.prodMk_nhds (IsInducing.subtypeVal.continuousAt_iff.mpr
        (goodContinuous (f := fun z => (f z).2.val) h.2))
    · intro m s f x
      let g := fun z => ((f z).1,plus (f z).2)
      have eq : P.old ∘ cylinderBand a D.small ∘ f = D.band ∘ g :=
        funext fun z => (D.plusEq (f z)).symm
      rw [eq]
      exact (h.2 _ m s f x rfl).symm.trans (A.bandPlot _ m s g x rfl)
  · exact A.original _ (axisOutside D p hp t) (by
      rintro ⟨z,h⟩
      exact e (congrArg Prod.snd h).symm)

lemma wallMatch (p : Wall k q) (hp : p.2.val = 0) :
    matchesAt (handlePlots k q) (charts A.S) P.block (wall p) := by
  have h := diskBandProduct D.small (insideOpen (k := k) (q := q) (D.s/2))
  have e : diskBand D.small (bandStart D p hp) = wall p := by
    refine Prod.ext (Subtype.ext ?_) rfl
    change ((1:ℝ) - 0) • p.1.val = p.1.val
    simp
  refine restrictTest P.right h.1 ⟨_,e⟩ ?_ ?_ ?_
  · exact fun _ _ _ _ _ eq => ambientCongr handleVal eq
  · intro m s f x ht
    have emb : IsEmbedding (@handleVal k q) := IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal
    exact emb.toIsInducing.continuousAt_iff.mpr (goodContinuous (f := handleVal ∘ f) ht)
  · intro m s f x
    let g := fun z => ((f z).1,minus (f z).2)
    have eq : P.block ∘ diskBand D.small ∘ f = D.band ∘ g :=
      funext fun z => (D.minusEq (f z)).symm
    rw [eq]
    refine (h.2 _ m s f x rfl).symm.trans (Iff.trans ?_ (A.bandPlot _ m s g x rfl))
    change Good x (fun z => ((f z).1.val.1.val,(f z).1.val.2.val,(f z).2.val)) ↔
      Good x (fun z => ((f z).1.val.1.val,(f z).1.val.2.val,-(f z).2.val))
    simp only [goodPair,goodNeg]
end AxisPlots

section ParamDomains
variable {L : Closed.{u} d} {a : Framing L k q} {P : Joined (topFoot a)}
  {D : Prepared P} {X : Type u} [TopologicalSpace X] {b : ModelKind}

lemma spaceEmb (c : ModelData.ModelChart d b X) :
    IsEmbedding (fun z : c.source => (c z.val).val) :=
  IsEmbedding.subtypeVal.comp (IsEmbedding.subtypeVal.comp c.toHomeomorphSourceTarget.isEmbedding)

lemma clockEmb (c : ModelData.ModelChart d b X) : IsEmbedding (clockVal c) :=
  IsEmbedding.subtypeVal.prodMap (spaceEmb c)

lemma clockUnique (c : ModelData.ModelChart d b X) :
    UniqueDiffOn ℝ (range (clockVal c)) := by
  have eq : range (fun z : c.source => (c z.val).val) = Subtype.val '' c.target := by
    ext z
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨_,c.map_source x.property,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨_,c.map_target hx⟩,congrArg Subtype.val (c.right_inv hx)⟩
  change UniqueDiffOn ℝ (range (Prod.map (fun z : unitInterval => z.val)
    (fun z : c.source => (c z.val).val)))
  rw [range_prodMap,eq,Subtype.range_val]
  exact (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_modelDomain c.open_target)

lemma oldEmb (P : Joined (topFoot a)) (c : ModelData.ModelChart d L.kind L.X) :
    IsEmbedding (oldChart P c) :=
  P.left.comp ((IsEmbedding.subtypeVal.prodMap IsEmbedding.id).comp
    (Homeomorph.prodComm _ _).isEmbedding)

lemma oldMatch (A : Prepared.Atlas D) (p : Wall k q) (hp : p.2.val = 0)
    (c : ModelData.ModelChart d L.kind L.X) (hc : c ∈ L.smooth.smoothStructure.val)
    (hx : a.a p ∈ c.source) (t : unitInterval) :
    matchesAt (ambient (clockVal c)) (charts A.S) (oldChart P c) (t,⟨a.a p,hx⟩) := by
  intro m s f x e
  let g := fun z => ((f z).2.val,(f z).1)
  have eg : g x = (a.a p,t) := by simp [g,e]
  refine Iff.trans ?_ (cylinderMatch A p hp t m s g x eg)
  change Good x (fun z => ((f z).1.val,(c (f z).2.val).val)) ↔
    charts L.smooth s (Prod.fst ∘ g) x ∧ Good x (fun z => (f z).1.val)
  rw [goodPair,and_comm]
  refine and_congr_left fun _ => ?_
  refine Iff.trans ?_ (DGlue.testChart L.smooth hc _ _ _ (f x).2.property).symm
  refine ⟨fun h => ⟨?_,h⟩,fun h => h.2⟩
  exact continuousAt_subtype_val.comp (f := Prod.snd ∘ f)
    ((spaceEmb c).toIsInducing.continuousAt_iff.mpr (goodContinuous h))

lemma handleEmb : IsEmbedding (@handleVal k q) :=
  IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal

lemma handleUnique : UniqueDiffOn ℝ (range (@handleVal k q)) := by
  have disk (m : ℕ) : UniqueDiffOn ℝ (range (fun z : Disk m => z.val)) := by
    rw [Subtype.range_val_subtype]
    simpa only [Metric.closedBall,dist_zero_right] using
      uniqueDiffOn_convex (convex_closedBall (0 : V m) 1)
        ⟨0,mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds _ zero_lt_one)⟩
  change UniqueDiffOn ℝ (range (Prod.map (fun z : Disk k => z.val) (fun z : Disk q => z.val)))
  rw [range_prodMap]
  exact (disk k).prod (disk q)
end ParamDomains

end JointTopology.Surgery.TraceCharts
