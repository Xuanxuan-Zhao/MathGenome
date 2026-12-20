import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.OrbitData
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false

namespace Geo0702.Holonomy.OrbitData

open SmoothManifolds (differential manifoldContDiffAt_comp manifoldContDiff_id)
open SmoothManifolds.AtlasData (SmoothManifold)
open SmoothManifolds.MapData (ManifoldSmoothAt ManifoldSmoothOn ChartContDiffAt)
open SmoothManifolds.TangentData (TangentSpace)
open SmoothManifolds.DifferentialData (IsDifferential)
open Set Filter Topology
open scoped Topology

noncomputable abbrev openManifold := @Specs.Geo0702.Holonomy.OrbitData.openManifold
abbrev LocalField := @Specs.Geo0702.Holonomy.OrbitData.LocalField
noncomputable abbrev maximalFlow := @Specs.Geo0702.Holonomy.OrbitData.maximalFlow
noncomputable abbrev flowDomain := @Specs.Geo0702.Holonomy.OrbitData.flowDomain
noncomputable abbrev flowValue := @Specs.Geo0702.Holonomy.OrbitData.flowValue
abbrev Word := @Specs.Geo0702.Holonomy.OrbitData.Word
noncomputable abbrev endpoint := @Specs.Geo0702.Holonomy.OrbitData.endpoint
noncomputable abbrev admissible := @Specs.Geo0702.Holonomy.OrbitData.admissible
abbrev inverseWord := @Specs.Geo0702.Holonomy.OrbitData.inverseWord
abbrev timedWord := @Specs.Geo0702.Holonomy.OrbitData.timedWord
noncomputable abbrev endpointMap := @Specs.Geo0702.Holonomy.OrbitData.endpointMap
abbrev FixedWordDiffeomorphism := @Specs.Geo0702.Holonomy.OrbitData.FixedWordDiffeomorphism
noncomputable abbrev orbit := @Specs.Geo0702.Holonomy.OrbitData.orbit
noncomputable abbrev pushedValues := @Specs.Geo0702.Holonomy.OrbitData.pushedValues
noncomputable abbrev distribution := @Specs.Geo0702.Holonomy.OrbitData.distribution

open SmoothManifolds.ModelData (Euclidean)
open SmoothManifolds.MaximalFlowData (flow FlowSmoothAt)
open Specs.Geo0702.Holonomy.OrbitData (maximalFlow_isMaximal openManifold_atlas)

universe u v
variable {n : ℕ} {P : Type u} [TopologicalSpace P]
  {S : SmoothManifold n .euclidean P} {ι : Type v}

private def includePoint (X : LocalField S) (z : ℝ × X.domain) : ℝ × P :=
  (z.1, z.2.val)

private theorem includePoint_openEmbedding (X : LocalField S) :
    IsOpenEmbedding (includePoint X) :=
  (Homeomorph.refl ℝ).isOpenEmbedding.prodMap X.domain.isOpen.isOpenEmbedding_subtypeVal

@[simp] theorem flowValue_coe (X : LocalField S) (t : ℝ) (p : X.domain) :
    flowValue X t p.val = ((maximalFlow X).curve p t).val := by
  change Specs.Geo0702.Holonomy.OrbitData.flowValue X t p.val = _
  simp only [Specs.Geo0702.Holonomy.OrbitData.flowValue, dite_eq_left p.property]

theorem flowDomain_isOpen (X : LocalField S) : IsOpen (flowDomain X) :=
  (includePoint_openEmbedding X).isOpenMap _
    (SmoothManifolds.MaximalFlow.domain_open_smooth _ _ _ _ (maximalFlow_isMaximal X)).1

theorem flowValue_continuousAt (X : LocalField S) {z : ℝ × P} (hz : z ∈ flowDomain X) :
    ContinuousAt (fun w : ℝ × P => flowValue X w.1 w.2) z := by
  obtain ⟨w, hw, rfl⟩ := hz
  have h := (SmoothManifolds.MaximalFlow.domain_open_smooth _ _ _ _
    (maximalFlow_isMaximal X)).2 w hw
  change ContinuousAt (fun w : ℝ × P => flowValue X w.1 w.2) (includePoint X w)
  unfold ContinuousAt Tendsto
  rw [← (includePoint_openEmbedding X).map_nhds_eq w, Filter.map_map]
  simpa only [Function.comp_def, includePoint, flowValue_coe, flow, ContinuousAt, Tendsto] using
    (continuousAt_subtype_val.comp h.1 :
      ContinuousAt (fun a : ℝ × X.domain => (flow (maximalFlow X) a).val) w)

private theorem restrictedChart_mem (U : TopologicalSpace.Opens P) (p : U)
    {e : SmoothManifolds.ModelData.ModelChart n .euclidean P}
    (he : e ∈ S.smoothStructure.val) :
    e.subtypeRestr (s := U) ⟨p⟩ ∈ (openManifold S U).smoothStructure.val := by
  rw [openManifold_atlas]
  exact SmoothManifolds.subset_maximalExtension
    (SmoothManifolds.openSubsetAtlas_isContDiffAtlas (⊤ : ℕ∞) _
      S.smoothStructure.property.1 _ _) ⟨⟨p⟩, e, he, rfl⟩

/-- Smoothness in joint time and ambient state coordinates on the actual domain. -/
theorem flowValue_chart_smooth (X : LocalField S) {z : ℝ × P} (hz : z ∈ flowDomain X)
    {e d : SmoothManifolds.ModelData.ModelChart n .euclidean P}
    (he : e ∈ S.smoothStructure.val) (hd : d ∈ S.smoothStructure.val)
    (hze : z.2 ∈ e.source) (hzd : flowValue X z.1 z.2 ∈ d.source) :
    ∃ V : Set (ℝ × Euclidean n), IsOpen V ∧ (z.1, (e z.2).val) ∈ V ∧
      ∃ G : ℝ × Euclidean n → Euclidean n, ContDiffOn ℝ (⊤ : ℕ∞) G V ∧
        (fun w : ℝ × P => G (w.1, (e w.2).val)) =ᶠ[𝓝 z]
          (fun w => (d (flowValue X w.1 w.2)).val) := by
  obtain ⟨w, hw, rfl⟩ := hz
  have h := (SmoothManifolds.MaximalFlow.domain_open_smooth _ _ _ _
    (maximalFlow_isMaximal X)).2 w hw
  obtain ⟨V, hV, hwV, G, hG, heq⟩ := h.2 _
    (restrictedChart_mem X.domain w.2 he) _ (restrictedChart_mem X.domain w.2 hd)
    (by simpa [includePoint] using hze)
    (by simpa [includePoint, flow] using hzd)
  refine ⟨V, hV, hwV, G, hG, ?_⟩
  change _ =ᶠ[𝓝 (includePoint X w)] _
  rw [← (includePoint_openEmbedding X).map_nhds_eq w]
  simpa [Filter.EventuallyEq, Filter.eventually_map, includePoint, flow] using heq

theorem flowValue_smoothAt (X : LocalField S) {t : ℝ} {p : P}
    (hp : (t, p) ∈ flowDomain X) :
    ManifoldSmoothAt S.smoothStructure.val S.smoothStructure.val (flowValue X t) p := by
  have ht : ContinuousAt (fun q : P => (t, q)) p :=
    continuousAt_const.prodMk continuousAt_id
  refine ⟨(flowValue_continuousAt X hp).comp ht, ?_⟩
  intro e he d hd hpe hpd
  obtain ⟨V, hV, hpV, G, hG, heq⟩ := flowValue_chart_smooth X hp he hd hpe hpd
  refine ⟨(fun x : Euclidean n => (t, x)) ⁻¹' V,
    hV.preimage (continuous_const.prodMk continuous_id), hpV, fun x => G (t, x), ?_,
    heq.comp_tendsto ht⟩
  exact hG.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hx => hx)

private theorem reverse_step (X : LocalField S) {t : ℝ} {p : P}
    (hp : (t, p) ∈ flowDomain X) :
    (-t, flowValue X t p) ∈ flowDomain X ∧ flowValue X (-t) (flowValue X t p) = p := by
  obtain ⟨⟨s, x⟩, hs, heq⟩ := hp
  change (s, x.val) = (t, p) at heq
  cases heq
  let F := maximalFlow X
  have hF := maximalFlow_isMaximal X
  have h := SmoothManifolds.MaximalFlow.lifespan_flow_law _ _ _ _ hF x t hs
  have hzero : t + -t ∈ (F.interval x).carrier := by simpa using (hF x).1
  have hneg : -t ∈ (F.interval (F.curve x t)).carrier := by
    rw [h.1]
    exact hzero
  simp only [flowValue_coe]
  refine ⟨⟨(-t, F.curve x t), hneg, rfl⟩, ?_⟩
  change (F.curve (F.curve x t) (-t)).val = x.val
  rw [h.2 (-t) hzero, add_neg_cancel, (hF x).2.1]

theorem endpoint_smoothAt (X : ι → LocalField S) (w : Word ι) {p : P}
    (hp : admissible X w p) :
    ManifoldSmoothAt S.smoothStructure.val S.smoothStructure.val (endpoint X w) p := by
  induction w generalizing p with
  | nil => exact manifoldContDiff_id _ _ S.smoothStructure.property.1 p
  | cons a w ih =>
    obtain ⟨i, t⟩ := a
    change (t, p) ∈ flowDomain (X i) ∧ admissible X w (flowValue (X i) t p) at hp
    exact manifoldContDiffAt_comp S.smoothStructure.property.1.1
      (flowValue_smoothAt (X i) hp.1) (ih hp.2)

theorem admissible_isOpen (X : ι → LocalField S) (w : Word ι) :
    IsOpen {p | admissible X w p} := by
  induction w with
  | nil => exact isOpen_univ
  | cons a w ih =>
    obtain ⟨i, t⟩ := a
    let U := (fun p : P => (t, p)) ⁻¹' flowDomain (X i)
    have hU : IsOpen U := (flowDomain_isOpen (X i)).preimage
      (continuous_const.prodMk continuous_id)
    have hc : ContinuousOn (flowValue (X i) t) U :=
      fun _ h => (flowValue_smoothAt (X i) h).1.continuousWithinAt
    exact hc.isOpen_inter_preimage hU ih

@[simp] theorem endpoint_append (X : ι → LocalField S) (w w' : Word ι) (p : P) :
    endpoint X (w ++ w') p = endpoint X w' (endpoint X w p) := by
  induction w generalizing p with
  | nil => rfl
  | cons a w ih => exact ih (flowValue (X a.1) a.2 p)

theorem admissible_append (X : ι → LocalField S) (w w' : Word ι) (p : P) :
    admissible X (w ++ w') p ↔ admissible X w p ∧ admissible X w' (endpoint X w p) := by
  induction w generalizing p with
  | nil => change admissible X w' p ↔ True ∧ admissible X w' p; simp
  | cons a w ih =>
    obtain ⟨i, t⟩ := a
    change (_ ∧ admissible X (w ++ w') (flowValue (X i) t p)) ↔
      (_ ∧ admissible X w (flowValue (X i) t p)) ∧
        admissible X w' (endpoint X w (flowValue (X i) t p))
    rw [ih, and_assoc]

@[simp] theorem inverseWord_inverseWord (w : Word ι) : inverseWord (inverseWord w) = w := by
  simp [Specs.Geo0702.Holonomy.OrbitData.inverseWord, List.map_reverse, List.map_map,
    Function.comp_def]

theorem reverse_endpoint (X : ι → LocalField S) (w : Word ι) {p : P}
    (hp : admissible X w p) :
    admissible X (inverseWord w) (endpoint X w p) ∧
      endpoint X (inverseWord w) (endpoint X w p) = p := by
  induction w generalizing p with
  | nil => exact ⟨trivial, rfl⟩
  | cons a w ih =>
    obtain ⟨i, t⟩ := a
    change (t, p) ∈ flowDomain (X i) ∧ admissible X w (flowValue (X i) t p) at hp
    obtain ⟨hdom, he⟩ := ih hp.2
    obtain ⟨hneg, hback⟩ := reverse_step (X i) hp.1
    have hi : inverseWord ((i, t) :: w) = inverseWord w ++ [(i, -t)] := by
      simp [Specs.Geo0702.Holonomy.OrbitData.inverseWord]
    rw [hi, admissible_append, endpoint_append]
    change (_ ∧ admissible X [(i, -t)] (endpoint X (inverseWord w)
      (endpoint X w (flowValue (X i) t p)))) ∧
      endpoint X [(i, -t)] (endpoint X (inverseWord w)
        (endpoint X w (flowValue (X i) t p))) = p
    rw [he]
    exact ⟨⟨hdom, hneg, trivial⟩, hback⟩

private theorem wordDiffeomorphismAux (X : ι → LocalField S) (w : Word ι) :
    FixedWordDiffeomorphism X w := by
  have hback (q : P) (hq : admissible X (inverseWord w) q) :=
    reverse_endpoint X (inverseWord w) hq
  simp only [inverseWord_inverseWord] at hback
  let h : OpenPartialHomeomorph P P :=
    { toFun := endpoint X w
      invFun := endpoint X (inverseWord w)
      source := {p | admissible X w p}
      target := {q | admissible X (inverseWord w) q}
      map_source' := fun _ hp => (reverse_endpoint X w hp).1
      map_target' := fun q hq => (hback q hq).1
      left_inv' := fun _ hp => (reverse_endpoint X w hp).2
      right_inv' := fun q hq => (hback q hq).2
      continuousOn_toFun := fun p hp => (endpoint_smoothAt X w hp).1.continuousWithinAt
      continuousOn_invFun := fun q hq =>
        (endpoint_smoothAt X (inverseWord w) hq).1.continuousWithinAt
      open_source := admissible_isOpen X w
      open_target := admissible_isOpen X (inverseWord w) }
  exact ⟨h, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun _ hp => endpoint_smoothAt X w hp, fun _ hq => endpoint_smoothAt X (inverseWord w) hq⟩

theorem wordDiffeomorphism : Specs.Geo0702.Holonomy.OrbitData.WordDiffeomorphismType.{u,v} :=
  fun X w => wordDiffeomorphismAux X w

open SmoothManifolds.TangentData (SmoothGerm germEvaluation)
open private scalar_comp_at germPullbackRaw
  from MathGenome.Internal.SmoothManifolds.SmoothManifolds.Tangent.Differential

/-- The algebra map on smooth germs needs smoothness only at the base point. -/
private def localGermPullback (f : P → P) (p : P)
    (hf : ManifoldSmoothAt S.smoothStructure.val S.smoothStructure.val f p) :
    SmoothGerm S (f p) →ₐ[ℝ] SmoothGerm S p where
  toFun h := ⟨germPullbackRaw f p hf.1 h.val, by
    obtain ⟨r, hr, he⟩ :=
      (SmoothManifolds.mem_smoothGermAlgebra_iff S (f p) h.val).mp h.property
    have hr' := scalar_comp_at hf hr
    rw [he]
    exact Algebra.subset_adjoin ⟨r ∘ f, hr', rfl⟩⟩
  map_zero' := Subtype.ext (map_zero (germPullbackRaw f p hf.1))
  map_one' := Subtype.ext (map_one (germPullbackRaw f p hf.1))
  map_add' h k := Subtype.ext (map_add (germPullbackRaw f p hf.1) h.val k.val)
  map_mul' h k := Subtype.ext (map_mul (germPullbackRaw f p hf.1) h.val k.val)
  commutes' r := Subtype.ext ((germPullbackRaw f p hf.1).commutes r)

private theorem localGermPullback_rep (f : P → P) (p : P)
    (hf : ManifoldSmoothAt S.smoothStructure.val S.smoothStructure.val f p)
    (h : SmoothGerm S (f p)) (r : P → ℝ) (hr : Germ.ofFun r = h.val) :
    (localGermPullback f p hf h).val = Germ.ofFun (r ∘ f) := by
  change germPullbackRaw f p hf.1 h.val = _
  rw [← hr]
  rfl

/-- Intrinsic differential of a representative smooth on a neighborhood of the point. -/
def localDifferential (f : P → P) (p : P)
    (hf : ManifoldSmoothAt S.smoothStructure.val S.smoothStructure.val f p) :
    TangentSpace S p →ₗ[ℝ] TangentSpace S (f p) where
  toFun v := ⟨v.val.comp (localGermPullback f p hf).toLinearMap, by
    intro h k
    change v.val (localGermPullback f p hf (h * k)) = _
    rw [map_mul, v.property]
    have heval (j : SmoothGerm S (f p)) :
        germEvaluation S p (localGermPullback f p hf j) = germEvaluation S (f p) j := by
      change (germPullbackRaw f p hf.1 j.val).value = j.val.value
      induction j.val using Germ.inductionOn with | _ r => rfl
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, heval]⟩
  map_add' v w := by
    apply Subtype.ext
    apply LinearMap.ext
    intro h
    rfl
  map_smul' r v := by
    apply Subtype.ext
    apply LinearMap.ext
    intro h
    rfl

theorem localDifferential_spec (f : P → P) (p : P)
    (hf : ManifoldSmoothAt S.smoothStructure.val S.smoothStructure.val f p) :
    IsDifferential S S f p (localDifferential f p hf) := by
  intro v h k r hr hk
  change v.val (localGermPullback f p hf h) = v.val k
  exact congrArg v.val (Subtype.ext ((localGermPullback_rep f p hf h r hr).trans hk))

theorem localDifferential_unique (f : P → P) (p : P)
    (hf : ManifoldSmoothAt S.smoothStructure.val S.smoothStructure.val f p)
    (L : TangentSpace S p →ₗ[ℝ] TangentSpace S (f p))
    (hL : IsDifferential S S f p L) :
    L = localDifferential f p hf := by
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  apply LinearMap.ext
  intro h
  obtain ⟨r, _, hr⟩ :=
    (SmoothManifolds.mem_smoothGermAlgebra_iff S (f p) h.val).mp h.property
  exact hL v h (localGermPullback f p hf h) r hr.symm
    (localGermPullback_rep f p hf h r hr.symm).symm

theorem wordDifferential :
    Specs.Geo0702.Holonomy.OrbitData.WordDifferentialType.{u,v} := by
  intro n P _ S ι _ X w p hp
  let hf := endpoint_smoothAt X w hp
  exact ⟨localDifferential (endpoint X w) p hf,
    localDifferential_spec _ _ hf, fun L hL => localDifferential_unique _ _ hf L hL⟩


@[simp] theorem timedWord_nil (t : Fin ([] : List ι).length → ℝ) :
    timedWord [] t = [] := rfl

@[simp] theorem timedWord_cons (i : ι) (indices : List ι)
    (t : Fin (i :: indices).length → ℝ) :
    timedWord (i :: indices) t = (i, t 0) :: timedWord indices (fun j => t j.succ) := by
  simp [Specs.Geo0702.Holonomy.OrbitData.timedWord, List.ofFn_succ]

/-- Joint evaluation with varying times and initial point is continuous at
admissible inputs, and those inputs form an open set. -/
theorem timedEndpoint_continuous (X : ι → LocalField S) (indices : List ι) :
    let A : Set ((Fin indices.length → ℝ) × P) :=
      {z | admissible X (timedWord indices z.1) z.2}
    IsOpen A ∧ ∀ z ∈ A, ContinuousAt
      (fun z : (Fin indices.length → ℝ) × P => endpoint X (timedWord indices z.1) z.2) z := by
  induction indices with
  | nil =>
    exact ⟨isOpen_univ, fun _ _ => continuous_snd.continuousAt⟩
  | cons i indices ih =>
    let first : (Fin (i :: indices).length → ℝ) × P → ℝ × P :=
      fun z => (z.1 0, z.2)
    let rest : (Fin (i :: indices).length → ℝ) × P → (Fin indices.length → ℝ) × P :=
      fun z => (fun j => z.1 j.succ, flowValue (X i) (z.1 0) z.2)
    let U := first ⁻¹' flowDomain (X i)
    let V : Set ((Fin indices.length → ℝ) × P) :=
      {z | admissible X (timedWord indices z.1) z.2}
    have hfirst : Continuous first :=
      ((continuous_apply 0).comp continuous_fst).prodMk continuous_snd
    have hrest (z : (Fin (i :: indices).length → ℝ) × P) (hz : z ∈ U) :
        ContinuousAt rest z :=
      (continuous_pi (fun j => (continuous_apply j.succ).comp
        continuous_fst)).continuousAt.prodMk
        ((flowValue_continuousAt (X i) hz).comp hfirst.continuousAt)
    have hU : IsOpen U := (flowDomain_isOpen (X i)).preimage hfirst
    change IsOpen {z : (Fin (i :: indices).length → ℝ) × P |
      admissible X (timedWord (i :: indices) z.1) z.2} ∧ _
    have hdomain : {z : (Fin (i :: indices).length → ℝ) × P |
        admissible X (timedWord (i :: indices) z.1) z.2} =
        U ∩ rest ⁻¹' V := by
      ext z
      simp only [mem_ofPred_eq, timedWord_cons]
      rfl
    have hc : ContinuousOn rest U := fun z hz => (hrest z hz).continuousWithinAt
    refine ⟨hdomain.symm ▸ hc.isOpen_inter_preimage hU ih.1, ?_⟩
    intro z hz
    have hz' : z ∈ U ∩ rest ⁻¹' V := hdomain ▸ hz
    simpa only [timedWord_cons, rest, Function.comp_def,
      Specs.Geo0702.Holonomy.OrbitData.endpoint] using
      (ih.2 (rest z) hz'.2).comp (hrest z hz'.1)

/-- A concrete partial diffeomorphism, with its two open sets recorded by the word. -/
noncomputable def fixedTimeMap (X : ι → LocalField S) (w : Word ι) :
    OpenPartialHomeomorph P P :=
  (wordDiffeomorphismAux X w).choose

theorem fixedTimeMap_spec (X : ι → LocalField S) (w : Word ι) :
    let h := fixedTimeMap X w
    h.source = {p | admissible X w p} ∧
    h.target = {q | admissible X (inverseWord w) q} ∧
    EqOn h (endpoint X w) h.source ∧
    EqOn h.symm (endpoint X (inverseWord w)) h.target ∧
    ManifoldSmoothOn S.smoothStructure.val S.smoothStructure.val (endpoint X w) h.source ∧
    ManifoldSmoothOn S.smoothStructure.val S.smoothStructure.val
      (endpoint X (inverseWord w)) h.target :=
  (wordDiffeomorphismAux X w).choose_spec

theorem field_mem_distribution (X : ι → LocalField S) (i : ι) (p : (X i).domain) :
    differential (openManifold S (X i).domain) S Subtype.val
      (Specs.Geo0702.Holonomy.OrbitData.openManifold_inclusion S (X i).domain) p
      ((X i).field.val p) ∈ distribution X p.val := by
  apply Submodule.subset_span
  exact ⟨i, p, [], LinearMap.id, rfl, trivial, SmoothManifolds.differential_id S p.val, rfl⟩

end Geo0702.Holonomy.OrbitData
