import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.FlowBoxesAndFlowout
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.MaximalSmoothFlow
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.InteriorInverseFunction
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.EmbeddedSubmanifoldSlices
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch06.Flowout
import Batteries.Tactic.OpenPrivate

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Geo06.FlowBoxesAndFlowout

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.BoundaryData
  _root_.SmoothManifolds.FiniteRegularityData _root_.SmoothManifolds.TangentData
  _root_.SmoothManifolds.TangentBundleData _root_.SmoothManifolds.VectorFieldData
open _root_.SmoothManifolds.DifferentialData
open Specs.Geo06.FlowBoxesAndFlowout
open Specs.Geo06.MaximalSmoothFlow (CurveFamily IsMaximalFamily flowDomain FlowSmoothAt)
open Specs.Geo06.IntrinsicBoundary (mixedIntrinsicBoundaryValue)
open Specs.Geo06.ManifoldMapClasses (IsContDiffEmbeddingValue)
open Set Filter
open scoped Topology ContDiff

universe u v

open private ambientChart modelInteriorChart coordinateDerivative_eq_at_interior
  from MathGenome.Internal.SmoothManifoldCalculus.Geo06.InteriorInverseFunction
open private chart_germ_of_compatible from MathGenome.Internal.SmoothManifoldCalculus.Geo06.ManifoldMaps
open private atlas_mono from MathGenome.Internal.SmoothManifoldCalculus.Geo06.FiniteRegularityTangent
open private chartODE chartODE_contDiffOn chartODE_flow_regular chartODE_eval
  chartCoefficient chartStateDomain modelPoint modelPoint_val modelPoint_subtype_val
  chartStateDomain_subset_interior chartPoint_mem_domain modelPoint_mem_target chartFlow_agrees
  from MathGenome.Internal.SmoothManifoldCalculus.Geo06.MaximalSmoothFlow

private theorem ambient_apply {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (e : ModelChart n a M) (p : M) : ambientChart e p = (e p).val := rfl

private theorem ambient_mem {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {e : ModelChart n a M} {p : M} (hp : p ∈ e.source)
    (hi : (e p).val ∉ modelFace n a) : p ∈ (ambientChart e).source :=
  ⟨hp, Classical.not_not.mp (fun h =>
    hi ((SmoothManifolds.mem_modelFace_iff_not_mem_interior (e p)).mpr h))⟩

private theorem ambient_mem_smooth {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} (hS : intrinsicBoundary S = ∅)
    {e : ModelChart n a M} (he : e ∈ S.smoothStructure.val) {p : M}
    (hp : p ∈ e.source) : p ∈ (ambientChart e).source := by
  apply ambient_mem hp
  intro hf
  have : p ∈ intrinsicBoundary S := ⟨e, he, hp, hf⟩
  simp [hS] at this

private theorem ambient_mem_atlas {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {A : Set (ModelChart n a M)}
    (hA : mixedIntrinsicBoundaryValue ((fun e => ⟨a,e⟩) '' A) = ∅)
    {e : ModelChart n a M} (he : e ∈ A) {p : M}
    (hp : p ∈ e.source) : p ∈ (ambientChart e).source := by
  apply ambient_mem hp
  intro hf
  have : p ∈ mixedIntrinsicBoundaryValue ((fun e => ⟨a,e⟩) '' A) :=
    ⟨⟨a,e⟩, ⟨e, he, rfl⟩, hp, hf⟩
  simp [hA] at this

private theorem ambient_transition {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {r : ℕ∞} {e d : ModelChart n a M} (h : ContDiffCompatible r e d) :
    let j := (ambientChart e).symm.trans (ambientChart d)
    ContDiffOn ℝ r j j.source := by
  dsimp only
  let E := ambientChart e
  let D := ambientChart d
  intro y hy
  have hE : E.symm y ∈ E.source := E.map_target hy.1
  have hD : E.symm y ∈ D.source := hy.2
  obtain ⟨U, hU, hyU, g, hg, heq⟩ :=
    chart_germ_of_compatible h (show E.symm y ∈ e.source from hE.1)
      (show E.symm y ∈ d.source from hD.1)
  have heq' := heq.comp_tendsto (E.symm.continuousAt hy.1)
  have hEq : g =ᶠ[𝓝 y] (E.symm.trans D) := by
    filter_upwards [heq', E.open_target.mem_nhds hy.1] with z hz hzE
    change g (E (E.symm z)) = D (E.symm z) at hz
    change g z = D (E.symm z)
    rwa [E.right_inv hzE] at hz
  have hyU' : y ∈ U := by
    change E (E.symm y) ∈ U at hyU
    rwa [E.right_inv hy.1] at hyU
  exact ((hg.contDiffAt (hU.mem_nhds hyU')).congr_of_eventuallyEq hEq.symm).contDiffWithinAt

private theorem partial_comp {E G K : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup K] [NormedSpace ℝ K] {r : ℕ∞}
    (b : OpenPartialHomeomorph E G) (c : OpenPartialHomeomorph G K)
    (hb : ContDiffOn ℝ r b b.source) (hc : ContDiffOn ℝ r c c.source) :
    ContDiffOn ℝ r (b.trans c) (b.trans c).source :=
  hc.comp (hb.mono inter_subset_left) (fun _ h => h.2)

private theorem local_inverse {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (r : ℕ∞) (hr : 1 ≤ r) (f : E → G) (U : Set E) (hU : IsOpen U)
    (hf : ContDiffOn ℝ r f U) (x : E) (hx : x ∈ U)
    (hbij : Function.Bijective (fderiv ℝ f x)) :
    ∃ j : OpenPartialHomeomorph E G, x ∈ j.source ∧ j.source ⊆ U ∧
      (j : E → G) = f ∧ ContDiffOn ℝ r j.symm j.target := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let A := (LinearEquiv.ofBijective (fderiv ℝ f x).toLinearMap hbij).toContinuousLinearEquiv
  have hA : (A : E →L[ℝ] G) = fderiv ℝ f x := by ext; rfl
  have hr' : (1 : ℕ∞ω) ≤ r := by exact_mod_cast hr
  have hr0 : (r : ℕ∞ω) ≠ 0 := by
    exact ne_of_gt (lt_of_lt_of_le (by decide : (0 : ℕ∞ω) < 1) hr')
  have hfx := hf.contDiffAt (hU.mem_nhds hx)
  have hdf : HasFDerivAt f (A : E →L[ℝ] G) x := by
    rw [hA]
    exact (hfx.differentiableAt hr0).hasFDerivAt
  let j₀ := hfx.toOpenPartialHomeomorph f hdf hr0
  let W := U ∩ (fderiv ℝ f) ⁻¹' Set.range (fun e : E ≃L[ℝ] G => (e : E →L[ℝ] G))
  have hW : IsOpen W :=
    (hf.continuousOn_fderiv_of_isOpen hU hr').isOpen_inter_preimage hU ContinuousLinearEquiv.isOpen
  let j := j₀.restrOpen W hW
  refine ⟨j, ⟨hfx.mem_toOpenPartialHomeomorph_source hdf hr0, hx, A, hA⟩,
    fun _ h => h.2.1, rfl, ?_⟩
  intro y hy
  have hsy := j.map_target hy
  obtain ⟨D, hD⟩ := hsy.2.2
  have hd : HasFDerivAt f (D : E →L[ℝ] G) (j.symm y) := by
    change (D : E →L[ℝ] G) = _ at hD
    rw [hD]
    exact ((hf.contDiffAt (hU.mem_nhds hsy.2.1)).differentiableAt hr0).hasFDerivAt
  exact (j.contDiffAt_symm hy hd (hf.contDiffAt (hU.mem_nhds hsy.2.1))).contDiffWithinAt

private def param {H : Type u} {M : Type v} (F : CurveFamily M) (i : H → M)
    (z : ℝ × H) : M := F.curve (i z.2) z.1

private def domain {H : Type u} {M : Type v} (F : CurveFamily M) (i : H → M) :
    Set (ℝ × H) := (fun z : ℝ × H => (z.1, i z.2)) ⁻¹' flowDomain F

section Parameter

variable {k n : ℕ} {a b : ModelKind} {H : Type u} {M : Type v}
  [TopologicalSpace H] [TopologicalSpace M]
  {A : Set (ModelChart k a H)} {S : SmoothManifold n b M}
  {B : TangentBundleStructure S} {X : SmoothField B} {F : CurveFamily M}
  {i : H → M} {r : ℕ∞}

omit [TopologicalSpace H] in
private theorem param_zero (hF : IsMaximalFamily X F) (q : H) :
    param F i (0,q) = i q := (hF (i q)).2.1

private theorem param_regular (hS : intrinsicBoundary S = ∅) (hF : IsMaximalFamily X F)
    (hi : ManifoldContDiff r A S.smoothStructure.val i) (z : ℝ × H) (hz : z ∈ domain F i) :
    ContinuousAt (param F i) z ∧
    ∀ e ∈ A, ∀ d ∈ S.smoothStructure.val, z.2 ∈ e.source → param F i z ∈ d.source →
      CoordinateGerm r (fun w : ℝ × H => (w.1,(e w.2).val))
        (fun w => (d (param F i w)).val) z := by
  have hs := (Geo06.MaximalSmoothFlow.domain_open_smooth S B hS X F hF).2 (z.1, i z.2) hz
  have hι : ContinuousAt (fun w : ℝ × H => (w.1, i w.2)) z :=
    continuousAt_fst.prodMk ((hi z.2).1.comp continuousAt_snd)
  refine ⟨hs.1.comp (f := fun w : ℝ × H => (w.1, i w.2)) hι, ?_⟩
  intro e he d hd hze hzd
  obtain ⟨c, hc, hic⟩ := S.smoothStructure.property.1.1 (i z.2)
  obtain ⟨V, hV, hzV, I, hI, heI⟩ := (hi z.2).2 e he c hc hze hic
  obtain ⟨W, hW, hzW, G, hG, heG⟩ := hs.2 c hc d hd hic hzd
  let J : ℝ × Euclidean k → ℝ × Euclidean n := fun w => (w.1, I w.2)
  let U : Set (ℝ × Euclidean k) := Prod.snd ⁻¹' V ∩ J ⁻¹' W
  have hJ : ContDiffOn ℝ r J (Prod.snd ⁻¹' V) :=
    contDiffOn_fst.prodMk (hI.comp contDiffOn_snd (fun _ h => h))
  have hU := hJ.continuousOn.isOpen_inter_preimage (hV.preimage continuous_snd) hW
  refine ⟨U, hU, ⟨hzV, ?_⟩, G ∘ J,
    (hG.of_le (WithTop.coe_le_coe.mpr le_top)).comp (hJ.mono inter_subset_left) (fun _ h => h.2), ?_⟩
  · change (z.1, I (e z.2).val) ∈ W
    rw [heI.eq_of_nhds]
    exact hzW
  · filter_upwards [heI.comp_tendsto continuousAt_snd, heG.comp_tendsto hι] with w hwI hwG
    change I (e w.2).val = (c (i w.2)).val at hwI
    change G (w.1, I (e w.2).val) = _
    rw [hwI]
    exact hwG

private theorem param_derivative_zero (hF : IsMaximalFamily X F)
    (hr : 1 ≤ r) (q : H) (e : ModelChart k a H) (d : ModelChart n b M)
    (hd : d ∈ S.smoothStructure.val) (hqe : q ∈ (ambientChart e).source)
    (hqd : i q ∈ d.source)
    {U : Set (ℝ × Euclidean k)} {G : ℝ × Euclidean k → Euclidean n}
    (hU : IsOpen U) (hyU : (0,(e q).val) ∈ U) (hG : ContDiffOn ℝ r G U)
    (heG : (fun z : ℝ × H => G (z.1,(e z.2).val)) =ᶠ[𝓝 (0,q)]
      (fun z => (d (param F i z)).val)) :
    ∀ z : ℝ × Euclidean k,
      fderiv ℝ G (0,(e q).val) z =
        z.1 • B.fiberCoordinates.equiv d hd (i q) hqd (X.val (i q)) +
          chartDerivative e d i q z.2 := by
  let D := fderiv ℝ G (0,(e q).val)
  have hdG : HasFDerivAt G D (0,(e q).val) :=
    (((hG.contDiffAt (hU.mem_nhds hyU)).of_le (by exact_mod_cast hr : (1 : ℕ∞ω) ≤ r)).differentiableAt_one).hasFDerivAt
  have ht0 := heG.comp_tendsto (continuousAt_id.prodMk continuousAt_const :
      ContinuousAt (fun t : ℝ => (t,q)) 0)
  have hzero := (hF (i q)).2.1
  have htcurve := ((hF (i q)).2.2.1.2 0 (hF (i q)).1 d hd (hzero.symm ▸ hqd)).2
  have ht : HasDerivAt (fun t => G (t,(e q).val))
      (B.fiberCoordinates.equiv d hd (i q) hqd (X.val (i q))) 0 := by
    apply (htcurve.congr_of_eventuallyEq ht0).congr_deriv
    exact congrArg (fun p : d.source =>
      B.fiberCoordinates.equiv d hd p.val p.property (X.val p.val))
      (Subtype.ext hzero : (⟨F.curve (i q) 0, hzero.symm ▸ hqd⟩ : d.source) = ⟨i q,hqd⟩)
  have htD := hdG.comp (0 : ℝ)
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) (0 : ℝ) (e q).val)
  have htime (t : ℝ) : D (t,0) =
      t • B.fiberCoordinates.equiv d hd (i q) hqd (X.val (i q)) :=
    congrArg (fun J : ℝ →L[ℝ] Euclidean n => J t) (htD.unique ht.hasFDerivAt)
  have hspaceEq : (fun p : H => G (0,(e p).val)) =ᶠ[𝓝 q] (fun p => (d (i p)).val) := by
    filter_upwards [heG.comp_tendsto (continuousAt_const.prodMk continuousAt_id :
        ContinuousAt (fun p : H => ((0 : ℝ),p)) q)] with p hp
    exact hp.trans (congrArg (fun x => (d x).val) (param_zero (i := i) hF p))
  have hCd := hdG.comp (e q).val (hasFDerivAt_prodMk_right (𝕜 := ℝ) (0 : ℝ) (e q).val)
  have hspace := coordinateDerivative_eq_at_interior e q hqe (fun p => (d (i p)).val)
    (D.comp (ContinuousLinearMap.inr ℝ ℝ (Euclidean k))) ⟨_, hCd, hspaceEq⟩
  intro z
  change D z = _
  rw [chartDerivative, hspace, ← htime]
  change D z = D (z.1,0) + D (0,z.2)
  rw [← map_add]
  congr 1
  ext <;> simp

end Parameter

section LocalFlowout

variable {k : ℕ} {a b : ModelKind} {H : Type u} {M : Type v}
  [TopologicalSpace H] [TopologicalSpace M]
  {A : Set (ModelChart k a H)} {S : SmoothManifold (k+1) b M}
  {B : TangentBundleStructure S} {X : SmoothField B} {F : CurveFamily M}
  {i : H → M} {r : ℕ∞}

private def inverseRegularAt (g : M → ℝ × H) (p : M) : Prop :=
  ∀ d ∈ S.smoothStructure.val, ∀ e ∈ A, p ∈ d.source → (g p).2 ∈ e.source →
    CoordinateGerm r (fun q => (d q).val) (fun q => ((g q).1,(e (g q).2).val)) p

private theorem inverseRegularAt_congr {f g : M → ℝ × H} {p : M}
    (hf : inverseRegularAt (A := A) (S := S) (r := r) f p) (heq : g =ᶠ[𝓝 p] f) :
    inverseRegularAt (A := A) (S := S) (r := r) g p := by
  intro d hd e he hpd hge
  obtain ⟨U, hU, hpU, G, hG, hagree⟩ :=
    hf d hd e he hpd (heq.eq_of_nhds ▸ hge)
  refine ⟨U, hU, hpU, G, hG, hagree.trans ?_⟩
  filter_upwards [heq] with y hy
  rw [hy]

private theorem inverse_coordinates (hA : IsContDiffAtlas r A)
    (hAb : mixedIntrinsicBoundaryValue ((fun e => ⟨a,e⟩) '' A) = ∅)
    (hS : intrinsicBoundary S = ∅)
    (e : ModelChart k a H) (he : e ∈ A)
    (d : ModelChart (k+1) b M) (hd : d ∈ S.smoothStructure.val)
    (j : OpenPartialHomeomorph (ℝ × Euclidean k) (Euclidean (k+1)))
    (hji : ContDiffOn ℝ r j.symm j.target) :
    let C := (OpenPartialHomeomorph.refl ℝ).prod (ambientChart e)
    let h := C.trans (j.trans (ambientChart d).symm)
    ∀ p ∈ h.target, inverseRegularAt (A := A) (S := S) (r := r) h.symm p := by
  dsimp only
  let E := ambientChart e
  let D := ambientChart d
  let C := (OpenPartialHomeomorph.refl ℝ).prod E
  intro p hp d' hd' e' he' hpd' hpe'
  let D' := ambientChart d'
  let E' := ambientChart e'
  let K := D'.symm.trans D
  let J := E.symm.trans E'
  let P := (OpenPartialHomeomorph.refl ℝ).prod J
  let l := K.trans (j.symm.trans P)
  change (p ∈ D.source ∧ D p ∈ j.target) ∧ j.symm (D p) ∈ C.target at hp
  have hpD' : p ∈ D'.source := ambient_mem_smooth hS hd' hpd'
  have hpK : D' p ∈ K.source := by
    refine ⟨D'.map_source hpD', ?_⟩
    change D'.symm (D' p) ∈ D.source
    rw [D'.left_inv hpD']
    exact hp.1.1
  have hJ : (j.symm (D p)).2 ∈ J.source := by
    refine ⟨hp.2.2, ?_⟩
    exact ambient_mem_atlas hAb he' hpe'
  have hpl : D' p ∈ l.source := by
    refine ⟨hpK, ?_, ?_⟩
    · change D (D'.symm (D' p)) ∈ j.target
      rw [D'.left_inv hpD']
      exact hp.1.2
    · change j.symm (D (D'.symm (D' p))) ∈ P.source
      rw [D'.left_inv hpD']
      exact ⟨Set.mem_univ _, hJ⟩
  have hP : ContDiffOn ℝ r P P.source :=
    contDiffOn_fst.prodMk ((ambient_transition (hA.2 e he e' he')).comp
      contDiffOn_snd (fun _ hz => hz.2))
  have hK : ContDiffOn ℝ r K K.source :=
    (ambient_transition (S.smoothStructure.property.1.2 d' hd' d hd)).of_le (WithTop.coe_le_coe.mpr le_top)
  have hl := partial_comp K (j.symm.trans P) hK (partial_comp j.symm P hji hP)
  refine ⟨l.source, l.open_source, hpl, l, hl, ?_⟩
  filter_upwards [D'.open_source.mem_nhds hpD'] with y hy
  change P (j.symm (D (D'.symm (D' y)))) = _
  rw [D'.left_inv hy]
  rfl

private theorem param_derivative_bijective (hF : IsMaximalFamily X F)
    (hr : 1 ≤ r) (ht : Transverse A S X i)
    (q : H) (e : ModelChart k a H) (d : ModelChart (k+1) b M)
    (he : e ∈ A) (hd : d ∈ S.smoothStructure.val) (hqe : q ∈ (ambientChart e).source)
    (hqd : i q ∈ d.source)
    {U : Set (ℝ × Euclidean k)} {G : ℝ × Euclidean k → Euclidean (k+1)}
    (hU : IsOpen U) (hyU : (0,(e q).val) ∈ U) (hG : ContDiffOn ℝ r G U)
    (heG : (fun z : ℝ × H => G (z.1,(e z.2).val)) =ᶠ[𝓝 (0,q)]
      (fun z => (d (param F i z)).val)) :
    Function.Bijective (fderiv ℝ G (0,(e q).val)) := by
  obtain ⟨P, Q, L, K, hL, hK, hspan⟩ := ht q
  let := P.group
  let := P.module
  let := Q.group
  let := Q.module
  let E := B.fiberCoordinates.equiv d hd (i q) hqd
  let J := (fderiv ℝ G (0,(e q).val)).toLinearMap
  have hsurj : Function.Surjective J := by
    intro y
    obtain ⟨t, v, hv⟩ := hspan (E.symm y)
    refine ⟨(t, P.coordinates e he hqe.1 v), ?_⟩
    change fderiv ℝ G (0,(e q).val) _ = y
    rw [param_derivative_zero (i := i) hF hr q e d hd hqe hqd hU hyU hG heG,
      ← hL e d he hd hqe.1 hqd, ← hK d hd hqd E (B.fiberCoordinates.isCoordinates d hd _ hqd)]
    change t • E (X.val (i q)) + E (K (L v)) = y
    rw [← map_smul, ← map_add, hv, LinearEquiv.apply_symm_apply]
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := J) (by
    simp [Module.finrank_prod, Euclidean, Nat.add_comm])).mpr hsurj, hsurj⟩

private theorem local_flowout (hr : 1 ≤ r) (hA : IsContDiffAtlas r A)
    (hAb : mixedIntrinsicBoundaryValue ((fun e => ⟨a,e⟩) '' A) = ∅)
    (hS : intrinsicBoundary S = ∅) (hF : IsMaximalFamily X F)
    (hi : ManifoldContDiff r A S.smoothStructure.val i) (ht : Transverse A S X i)
    (hdom : IsOpen (domain F i)) (q : H) :
    ∃ h : OpenPartialHomeomorph (ℝ × H) M,
      (0,q) ∈ h.source ∧ h.source ⊆ domain F i ∧ EqOn h (param F i) h.source ∧
      ∀ p ∈ h.target, inverseRegularAt (A := A) (S := S) (r := r) h.symm p := by
  obtain ⟨e, he, hqe⟩ := hA.1 q
  obtain ⟨d, hd, hqd⟩ := S.smoothStructure.property.1.1 (i q)
  have hzdom : (0,q) ∈ domain F i := (hF (i q)).1
  have hs := param_regular hS hF hi (0,q) hzdom
  obtain ⟨U, hU, hyU, G, hG, heG⟩ := hs.2 e he d hd hqe ((param_zero hF q).symm ▸ hqd)
  let E := ambientChart e
  let D := ambientChart d
  let C := (OpenPartialHomeomorph.refl ℝ).prod E
  have hqE : q ∈ E.source := ambient_mem_atlas hAb he hqe
  have hiqD : i q ∈ D.source := ambient_mem_smooth hS hd hqd
  have hbij := param_derivative_bijective hF hr ht q e d he hd hqE hqd hU hyU hG heG
  obtain ⟨j, hyj, _, hj, hji⟩ := local_inverse r hr G U hU hG (0,(e q).val) hyU hbij
  let h₀ := C.trans (j.trans D.symm)
  have hG0 : G (0,(e q).val) = D (i q) := by
    simpa only [D, ambient_apply, param_zero hF q] using heG.eq_of_nhds
  have hq₀ : (0,q) ∈ h₀.source := by
    refine ⟨⟨Set.mem_univ _, hqE⟩, hyj, ?_⟩
    change j (0,(e q).val) ∈ D.target
    rw [hj, hG0]
    exact D.map_source hiqD
  have hEqNear : (h₀ : ℝ × H → M) =ᶠ[𝓝 (0,q)] param F i := by
    have hpD : param F i (0,q) ∈ D.source := param_zero hF q ▸ hiqD
    filter_upwards [heG, hs.1.preimage_mem_nhds (D.open_source.mem_nhds hpD)] with z hz hzD
    change D.symm (j (z.1,(e z.2).val)) = param F i z
    rw [hj, hz]
    exact D.left_inv hzD
  have hnear : {z : ℝ × H | z ∈ domain F i ∧ h₀ z = param F i z} ∈ 𝓝 (0,q) :=
    inter_mem (hdom.mem_nhds hzdom) hEqNear
  obtain ⟨W, hWsub, hW, hqW⟩ := mem_nhds_iff.mp hnear
  let h := h₀.restrOpen W hW
  exact ⟨h, ⟨hq₀, hqW⟩, fun _ hz => (hWsub hz.2).1, fun _ hz => (hWsub hz.2).2,
    fun p hp => inverse_coordinates hA hAb hS e he d hd j hji p hp.1⟩

end LocalFlowout

/-- The class-r flowout on the actual parameter domain, including the empty
hypersurface. The local inverse charts are glued after injective shrinking. -/
theorem hypersurface_flowout : hypersurface_flowoutType.{u} := by
  classical
  intro k a b H M _ _ r hr A hA hAb S hS B X F hF i hi ht
  cases isEmpty_or_nonempty H with
  | inl hH =>
    let : IsEmpty H := hH
    refine ⟨∅, ∅, isOpen_empty, isOpen_empty, Homeomorph.empty,
      isEmptyElim, empty_subset _, (fun z => z.property.elim), ?_,
      (fun z => z.property.elim), (fun p => p.property.elim), (fun z => z.property.elim)⟩
    rintro _ ⟨q, rfl⟩
    exact isEmptyElim q
  | inr hH =>
    let : Nonempty H := hH
    let D := domain F i
    let Z : Set (ℝ × H) := {z | z.1 = 0}
    let f := param F i
    have hD : IsOpen D :=
      (Geo06.MaximalSmoothFlow.domain_open_smooth S B hS X F hF).1.preimage
        (continuous_fst.prodMk ((continuous_iff_continuousAt.mpr
          (fun q => (hi.2 q).1)).comp continuous_snd))
    have hzero : ∀ z : Z, f z.val = i z.val.2 := by
      rintro ⟨⟨t,q⟩, ht⟩
      change t = 0 at ht
      subst t
      exact param_zero hF q
    obtain ⟨e, he⟩ := hi.1.2.2
    have hEmb : Topology.IsEmbedding i := by
      have he' := (Topology.IsEmbedding.subtypeVal (p := range i)).comp e.isEmbedding
      convert he' using 1
      exact funext (fun q => (he q).symm)
    have hZE : Topology.IsEmbedding (fun z : Z => f z.val) := by
      have he' := hEmb.comp (SmoothManifolds.Flowout.zeroTimeHomeomorph H).symm.isEmbedding
      convert he' using 1
      exact funext hzero
    have hZD : Z ⊆ D := by
      rintro ⟨t,q⟩ ht
      change t = 0 at ht
      subst t
      exact (hF (i q)).1
    have him : f '' Z = range i := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨z.2, (hzero ⟨z,hz⟩).symm⟩
      · rintro ⟨q, rfl⟩
        exact ⟨(0,q), rfl, param_zero hF q⟩
    have hSm : mixedIntrinsicBoundaryValue
        ((fun d => ⟨b,d⟩) '' S.smoothStructure.val) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro p ⟨_, ⟨d, hd, rfl⟩, hpd, hface⟩
      have hp : p ∈ intrinsicBoundary S := ⟨d,hd,hpd,hface⟩
      simp [hS] at hp
    obtain ⟨O, hO, hiO, hiClosed⟩ := Geo06.EmbeddedSubmanifoldSlices.locally_closed_image
      r hr hA (atlas_mono S.smoothStructure.property.1 le_top) hSm i hi
    obtain ⟨C, hC, hCO⟩ := isClosed_induced_iff.mp hiClosed
    have hClosed : IsLocallyClosed (f '' Z) := by
      rw [him]
      refine ⟨O, C, hO, hC, ?_⟩
      ext p
      constructor
      · intro hp
        exact ⟨hiO hp, show (⟨p, hiO hp⟩ : O) ∈ Subtype.val ⁻¹' C from hCO.symm ▸ hp⟩
      · intro hp
        exact show (⟨p, hp.1⟩ : O) ∈ Subtype.val ⁻¹' range i from hCO ▸ hp.2
    have hcharts := local_flowout hr hA hAb hS hF hi.2 ht hD
    choose c hc0 hcD hceq hcinv using hcharts
    have hloc : ∀ z ∈ Z, ∃ W : Set (ℝ × H), IsOpen W ∧ z ∈ W ∧ InjOn f W := by
      rintro ⟨t,q⟩ ht
      change t = 0 at ht
      subst t
      exact ⟨(c q).source, (c q).open_source, hc0 q,
        (c q).injOn.congr (hceq q)⟩
    have hcont : ContinuousOn f D := fun z hz =>
      (param_regular hS hF hi.2 z hz).1.continuousWithinAt
    obtain ⟨V₀, hV₀, hZV, hVD, hinj⟩ :=
      SmoothManifolds.Flowout.injective_shrinking_within_open
        S.topologicalManifold f D Z hD hZD hcont hZE hClosed hloc
    let V := V₀ ∩ ⋃ q, (c q).source
    have hV : IsOpen V := hV₀.inter (isOpen_iUnion fun q => (c q).open_source)
    let P (g : OpenPartialHomeomorph (ℝ × H) M) :=
      ∀ y ∈ g.target, inverseRegularAt (A := A) (S := S) (r := r) g.symm y
    have hlocal : ∀ z ∈ V, ∃ g : OpenPartialHomeomorph (ℝ × H) M,
        z ∈ g.source ∧ EqOn g f g.source ∧ P g := by
      intro z hz
      obtain ⟨q, hq⟩ := mem_iUnion.mp hz.2
      exact ⟨c q, hq, hceq q, hcinv q⟩
    obtain ⟨g, hgs, hgf, hgt, hgInv⟩ :=
      SmoothManifolds.Flowout.exists_openPartialHomeomorph_of_locally_eq_with_property
        f V hV (hinj.mono inter_subset_left)
        (hcont.mono (fun _ hz => hVD hz.1)) P hlocal
    have hz : ∀ q, (0,q) ∈ g.source := by
      intro q
      rw [hgs]
      exact ⟨hZV rfl, mem_iUnion.mpr ⟨q, hc0 q⟩⟩
    have hgD : g.source ⊆ D := fun z hm => hVD ((hgs ▸ hm : z ∈ V).1)
    refine ⟨g.source, g.target, g.open_source, g.open_target, g.toHomeomorphSourceTarget,
      hz, hgD, (fun z => congrFun hgf z.val), ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨q, rfl⟩
      simpa only [hgf, f, param_zero hF q] using g.map_source (hz q)
    · intro z e he d hd hze hzd
      have hz' : f z.val ∈ d.source := (congrFun hgf z.val) ▸ hzd
      obtain ⟨U, hU, hzU, G, hG, heG⟩ :=
        (param_regular hS hF hi.2 z.val (hgD z.property)).2 e he d hd hze hz'
      refine ⟨U,hU,hzU,G,hG, ?_⟩
      filter_upwards [heG.comp_tendsto (continuous_subtype_val.continuousAt (x := z))] with w hw
      change G (w.val.1,(e w.val.2).val) = (d (g w.val)).val
      rw [hgf]
      exact hw
    · intro p d hd e he hpd hpe
      obtain ⟨b, hb, hpb, hEq⟩ := hgInv p.val p.property
      obtain ⟨U,hU,hpU,G,hG,heG⟩ :=
        inverseRegularAt_congr (hb p.val hpb) hEq d hd e he hpd hpe
      exact ⟨U,hU,hpU,G,hG,heG.comp_tendsto continuous_subtype_val.continuousAt⟩
    · intro z d hd hp
      have hder := ((hF (i z.val.2)).2.2.1.2 z.val.1 (hgD z.property) d hd hp).2
      apply hder.congr_of_eventuallyEq
      have ht : ContinuousAt (fun t : ℝ => (t,z.val.2)) z.val.1 :=
        continuousAt_id.prodMk continuousAt_const
      filter_upwards [ht.preimage_mem_nhds (g.open_source.mem_nhds z.property)] with t ht
      change (d (if hmem : (t,z.val.2) ∈ g.source then g (t,z.val.2) else g z.val)).val = _
      have ht' : (t,z.val.2) ∈ g.source := ht
      simp [ht', hgf, f, param]

private theorem ambient_inverse_eq {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (e : ModelChart n a M) {x : Euclidean n} (hx : x ∈ chartStateDomain e) :
    (ambientChart e).symm x = e.symm (modelPoint x) := by
  obtain ⟨z, hz, rfl⟩ := hx
  rw [modelPoint_subtype_val]
  change e.symm ((modelInteriorChart n a).symm z.val) = e.symm z
  congr 1
  apply Subtype.ext
  simp [modelInteriorChart, z.property]

/-- The Euclidean flow box of the chart ODE gives a chart on the manifold.
Its translation law is transported to the given maximal manifold curve. -/
theorem flow_box : flow_boxType.{u} := by
  intro n a M _ S hS B X F hF p hXp
  obtain ⟨e, he, hp⟩ := S.smoothStructure.property.1.1 p
  let A := ambientChart e
  have hpA : p ∈ A.source := ambient_mem_smooth hS he hp
  have hn : 0 < n := by
    by_contra h
    have hz : n = 0 := Nat.eq_zero_of_not_pos h
    subst n
    exact hXp ((B.fiberCoordinates.equiv e he p hp).injective (Subsingleton.elim _ _))
  refine ⟨hn, ?_⟩
  suffices ∃ h : OpenPartialHomeomorph M (ℝ × Euclidean (Module.finrank ℝ (Euclidean n)-1)),
      IsFlowBox S F p h by
    have hdim : Module.finrank ℝ (Euclidean n) = n := by simp [Euclidean]
    change ∃ h : OpenPartialHomeomorph M (ℝ × Euclidean (Module.finrank ℝ (Euclidean n)-1)),
      IsFlowBox S F p h at this
    rwa [hdim] at this
  let O := chartODE hS B X e he
  have hep : (e p).val ∈ O.domain := chartPoint_mem_domain hp
  have hOv : O.eval (e p).val ≠ 0 := by
    rw [chartODE_eval hS B X e he hep]
    unfold chartCoefficient
    rw [modelPoint_subtype_val, e.left_inv hp, dite_eq_left hp]
    exact fun hz => hXp ((B.fiberCoordinates.equiv e he p hp).injective (by simpa using hz))
  obtain ⟨c, hc, hci⟩ := SmoothManifolds.Flowout.smooth_euclidean_flowbox O
    (chartODE_contDiffOn hS B X e he) (chartODE_flow_regular hS B X e he).2 (e p).val hep hOv
  let h := A.trans c.coord.symm
  have hc0 : (0,0) ∈ c.coord.source := by
    rw [c.source_eq]
    exact ⟨⟨neg_neg_of_pos c.ε_pos, c.ε_pos⟩, c.transverse_zero⟩
  have hpH : p ∈ h.source := ⟨hpA, c.target_point⟩
  have horigin : h p = (0,0) := by
    change c.coord.symm (e p).val = (0,0)
    exact (congrArg c.coord.symm c.origin).symm.trans (c.coord.left_inv hc0)
  refine ⟨h, hpH, horigin, ?_, ?_, ?_⟩
  · intro q hq d hd hqd
    let D := ambientChart d
    let j := D.symm.trans A
    let l := j.trans c.coord.symm
    have hqD : q ∈ D.source := ambient_mem_smooth hS hd hqd
    have hql : D q ∈ l.source := by
      change q ∈ A.source ∧ A q ∈ c.coord.target at hq
      refine ⟨⟨D.map_source hqD, ?_⟩, ?_⟩
      · change D.symm (D q) ∈ A.source
        rw [D.left_inv hqD]
        exact hq.1
      · change A (D.symm (D q)) ∈ c.coord.target
        rw [D.left_inv hqD]
        exact hq.2
    refine ⟨l.source, l.open_source, hql, l,
      partial_comp j c.coord.symm (ambient_transition (S.smoothStructure.property.1.2 d hd e he)) hci, ?_⟩
    filter_upwards [D.open_source.mem_nhds hqD] with y hy
    change c.coord.symm (A (D.symm (D y))) = c.coord.symm (A y)
    rw [D.left_inv hy]
  · intro z hz d hd hzd
    let D := ambientChart d
    let j := A.symm.trans D
    let l := c.coord.trans j
    have hDz : h.symm z ∈ D.source := ambient_mem_smooth hS hd hzd
    have hzl : z ∈ l.source := ⟨hz.1, hz.2, hDz⟩
    exact ⟨l.source, l.open_source, hzl, l,
      partial_comp c.coord j hc (ambient_transition (S.smoothStructure.property.1.2 e he d hd)),
      Eventually.of_forall (fun _ => rfl)⟩
  · intro q hq
    let z := h q
    have hz : z ∈ c.coord.source := (h.map_source hq).1
    have hqe : q ∈ e.source := (show q ∈ A.source from hq.1).1
    have hAz : c.coord z = A q := c.coord.right_inv hq.2
    have hshift : ContinuousAt (fun t : ℝ => (z.1+t,z.2)) 0 :=
      (continuousAt_const.add continuousAt_id).prodMk continuousAt_const
    have hnear := hshift.preimage_mem_nhds (c.coord.open_source.mem_nhds (by simpa using hz))
    have hevent : (fun t => h (F.curve q t)) =ᶠ[𝓝 (0 : ℝ)] (fun t => (z.1+t,z.2)) := by
      filter_upwards [hnear] with t ht
      obtain ⟨hdom, htrans⟩ := c.translation z hz t ht
      rw [hAz] at hdom htrans
      have hagree := chartFlow_agrees hS F hF e he (t,q) hqe hdom
      have hstate : c.coord (z.1+t,z.2) ∈ chartStateDomain e :=
        c.target_domain (c.coord.map_source ht)
      have hinv := ambient_inverse_eq e hstate
      have hvalue : F.curve q t = A.symm (c.coord (z.1+t,z.2)) := by
        have hManifold : F.curve q t =
            e.symm (modelPoint (D13Unified.Ch06.StateDerivative.flow O t (A q))) := hagree.2
        rw [hManifold, htrans]
        exact hinv.symm
      have htarget : c.coord (z.1+t,z.2) ∈ A.target := by
        refine ⟨chartStateDomain_subset_interior hS he hstate, ?_⟩
        change (modelInteriorChart n a).symm (c.coord (z.1+t,z.2)) ∈ e.target
        have hm := interior_subset (chartStateDomain_subset_interior hS he hstate)
        simpa [modelInteriorChart, modelPoint, hm] using modelPoint_mem_target hstate
      change c.coord.symm (A (F.curve q t)) = (z.1+t,z.2)
      rw [hvalue, A.right_inv htarget, c.coord.left_inv ht]
    have hder : HasDerivAt (fun t : ℝ => (z.1+t,z.2)) (1,0) 0 := by
      simpa using ((hasDerivAt_const (0 : ℝ) z.1).add (hasDerivAt_id (0 : ℝ))).prodMk
        (hasDerivAt_const (0 : ℝ) z.2)
    exact hder.congr_of_eventuallyEq hevent

end Geo06.FlowBoxesAndFlowout
