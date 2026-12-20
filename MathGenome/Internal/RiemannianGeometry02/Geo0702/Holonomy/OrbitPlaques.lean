import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.OrbitPlaques
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.OrbitData
import Mathlib.LinearAlgebra.Basis.Basic
import MathGenome.Internal.MultivariableAnalysis.D04.C04.ConstantRank
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.Pi

set_option autoImplicit false

namespace Geo0702.Holonomy.OrbitPlaques

open SmoothManifolds (mem_smoothGermAlgebra_iff differential_id)
open SmoothManifolds.AtlasData (SmoothManifold)
open SmoothManifolds.MapData (ManifoldSmoothAt)
open SmoothManifolds.ModelData (Euclidean ModelChart)
open SmoothManifolds.TangentData (TangentSpace SmoothGerm)
open SmoothManifolds.DifferentialData (IsDifferential IsChartCoordinates)
open Specs.Geo0702.Holonomy.OrbitData (maximalFlow_isMaximal openManifold_inclusion)
open OrbitData
open Specs.Geo0702.Holonomy.OrbitPlaques
open Set Filter Topology
open scoped Topology

universe u v
variable {n : ℕ} {P : Type u} [TopologicalSpace P]
  {S : SmoothManifold n .euclidean P} {ι : Type v}

open private restrictedChart_mem from MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.OrbitData
open private localGermPullback localGermPullback_rep from MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.OrbitData

/-- The germ characterization with an explicitly chosen target base point. -/
private def DifferentialTo (f : P → P) (p q : P)
    (L : TangentSpace S p →ₗ[ℝ] TangentSpace S q) : Prop :=
  ∀ (v : TangentSpace S p) (h : SmoothGerm S q) (k : SmoothGerm S p)
    (r : P → ℝ), Germ.ofFun r = h.val → Germ.ofFun (r ∘ f) = k.val →
      (L v).val h = v.val k

private theorem DifferentialTo.congr {f g : P → P} {p q : P}
    {L : TangentSpace S p →ₗ[ℝ] TangentSpace S q}
    (hL : DifferentialTo f p q L) (hfg : f =ᶠ[𝓝 p] g) :
    DifferentialTo g p q L := by
  intro v h k r hr hk
  exact hL v h k r hr ((Germ.coe_eq.mpr (hfg.fun_comp r)).trans hk)

private def rebase {p q r : P} (h : q = r)
    (L : TangentSpace S p →ₗ[ℝ] TangentSpace S q) :
    TangentSpace S p →ₗ[ℝ] TangentSpace S r := h ▸ L

private theorem rebase_apply {p q r : P} (h : q = r)
    (L : TangentSpace S p →ₗ[ℝ] TangentSpace S q) (v : TangentSpace S p) :
    rebase h L v = h ▸ L v := by cases h; rfl

private theorem transport_inverse {q r : P} (h : q = r) (z : TangentSpace S r) :
    (h ▸ ((h.symm ▸ z) : TangentSpace S q) : TangentSpace S r) = z := by
  cases h
  rfl

private theorem differentialTo_rebase {f : P → P} {p q r : P} (h : q = r)
    {L : TangentSpace S p →ₗ[ℝ] TangentSpace S q}
    (hL : DifferentialTo f p q L) : DifferentialTo f p r (rebase h L) := by
  cases h
  exact hL

private theorem rebase_distribution_le {p q r : P} (X : ι → LocalField S) (h : q = r)
    {L : TangentSpace S p →ₗ[ℝ] TangentSpace S q}
    (hL : Submodule.map L (distribution X p) ≤ distribution X q) :
    Submodule.map (rebase h L) (distribution X p) ≤ distribution X r := by
  cases h
  exact hL

private theorem differentialTo_comp' {f g : P → P} {p q r : P}
    (hf' : f p = q)
    (hg : ManifoldSmoothAt S.smoothStructure.val S.smoothStructure.val g q)
    (hg' : g q = r)
    {L : TangentSpace S p →ₗ[ℝ] TangentSpace S q}
    {K : TangentSpace S q →ₗ[ℝ] TangentSpace S r}
    (hL : DifferentialTo f p q L) (hK : DifferentialTo g q r K) :
    DifferentialTo (g ∘ f) p r (K.comp L) := by
  subst q
  subst r
  intro v h k a ha hk
  let b := localGermPullback g (f p) hg h
  have hb : Germ.ofFun (a ∘ g) = b.val :=
    (localGermPullback_rep _ _ hg h a ha).symm
  exact (hK (L v) h b a ha hb).trans (hL v b k (a ∘ g) hb hk)

private theorem map_distribution_le (X : ι → LocalField S)
    (w : Word ι) (p : P) (hp : admissible X w p)
    (L : TangentSpace S p →ₗ[ℝ] TangentSpace S (endpoint X w p))
    (hL : IsDifferential S S (endpoint X w) p L) :
    Submodule.map L (distribution X p) ≤ distribution X (endpoint X w p) := by
  rw [show distribution X p = Submodule.span ℝ (pushedValues X p) by rfl,
    Submodule.map_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨v, hv, rfl⟩
  obtain ⟨i, a, vword, K, he, hadm, hK, rfl⟩ := hv
  subst p
  have hcomp : DifferentialTo (endpoint X (vword ++ w)) a.val
      (endpoint X w (endpoint X vword a.val)) (L.comp K) := by
    apply (differentialTo_comp' rfl (endpoint_smoothAt X w hp) rfl hK hL).congr
    exact Filter.Eventually.of_forall (fun x => (endpoint_append X vword w x).symm)
  have htarget := endpoint_append X vword w a.val
  have hadm' := (admissible_append X vword w a.val).2 ⟨hadm, hp⟩
  apply Submodule.subset_span
  refine ⟨i, a, vword ++ w, rebase htarget.symm (L.comp K), htarget, hadm',
    differentialTo_rebase htarget.symm hcomp, ?_⟩
  rw [rebase_apply]
  exact (transport_inverse htarget _).symm

private theorem word_roundtrip_differential (X : ι → LocalField S)
    (w w' : Word ι) (hw' : w' = inverseWord w)
    (p q : P) (hp : admissible X w p)
    (hq : endpoint X w p = q)
    (L : TangentSpace S p →ₗ[ℝ] TangentSpace S q)
    (hL : DifferentialTo (endpoint X w) p q L)
    (K : TangentSpace S q →ₗ[ℝ] TangentSpace S p)
    (hK : DifferentialTo (endpoint X w') q p K) :
    K.comp L = LinearMap.id := by
  subst q
  subst w'
  obtain ⟨hi, hback⟩ := reverse_endpoint X w hp
  have hid : DifferentialTo id p p (K.comp L) :=
    (differentialTo_comp' rfl (endpoint_smoothAt X (inverseWord w) hi) hback hL hK).congr
      ((admissible_isOpen X w).eventually_mem hp |>.mono fun x hx =>
        (reverse_endpoint X w hx).2)
  have hs := SmoothManifolds.manifoldContDiff_id _ _ S.smoothStructure.property.1 p
  exact (localDifferential_unique (S := S) id p hs _ hid).trans
    (localDifferential_unique (S := S) id p hs _ (differential_id S p)).symm

/-- The tangent differential of a fixed word restricts to an isomorphism on the
distribution. The reverse differential is taken along the actual inverse word. -/
theorem distribution_invariant : DistributionInvariant.{u,v} := by
  intro n P _ S ι _ X w p hp L hL
  apply le_antisymm (map_distribution_le X w p hp L hL)
  obtain ⟨hi, hback⟩ := reverse_endpoint X w hp
  have h := endpoint_smoothAt X (inverseWord w) hi
  let J := rebase hback (localDifferential _ _ h)
  have hJ := differentialTo_rebase hback (localDifferential_spec _ _ h)
  have hm := rebase_distribution_le X hback
    (map_distribution_le X (inverseWord w) _ hi _ (localDifferential_spec _ _ h))
  have hr : L.comp J = LinearMap.id :=
    word_roundtrip_differential X (inverseWord w) w (inverseWord_inverseWord w).symm
      _ p hi hback J hJ L hL
  intro y hy
  refine ⟨J y, hm ⟨y, hy, rfl⟩, ?_⟩
  exact LinearMap.congr_fun hr y

theorem orbit_rank_constant : OrbitRankConstant.{u,v} := by
  intro n P _ S ι _ X p q hq
  obtain ⟨w, hw, rfl⟩ := hq
  let L := localDifferential (endpoint X w) p (endpoint_smoothAt X w hw)
  have hL := localDifferential_spec (endpoint X w) p (endpoint_smoothAt X w hw)
  have hmap := distribution_invariant X w p hw L hL
  obtain ⟨hi, hback⟩ := reverse_endpoint X w hw
  let J := rebase hback (localDifferential _ _ (endpoint_smoothAt X (inverseWord w) hi))
  have hJ := differentialTo_rebase hback
    (localDifferential_spec _ _ (endpoint_smoothAt X (inverseWord w) hi))
  have hinj : Function.Injective L :=
    (show Function.LeftInverse J L from
      fun x => LinearMap.congr_fun (word_roundtrip_differential X w _ rfl p _ hw rfl L hL J hJ) x).injective
  exact (Submodule.equivMapOfInjective L hinj (distribution X p)).finrank_eq.trans
    (congrArg (fun D : Submodule ℝ (TangentSpace S (endpoint X w p)) => Module.finrank ℝ D) hmap)

section Parameters

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Coordinate smoothness propagates through a word with smooth real time
parameters. All germ comparisons take place at admissible inputs. -/
theorem endpoint_smooth_parameters (X : ι → LocalField S) (indices : List ι)
    {p : E → P} {x : E} (hp : ContinuousAt p x)
    (hpc : ∀ e : ModelChart n .euclidean P, e ∈ S.smoothStructure.val →
      p x ∈ e.source → ContDiffAt ℝ (⊤ : ℕ∞) (fun y => (e (p y)).val) x)
    (times : E → (Fin indices.length → ℝ))
    (ht : ContDiffAt ℝ (⊤ : ℕ∞) times x)
    (hx : admissible X (timedWord indices (times x)) (p x)) :
    let f := fun y => endpoint X (timedWord indices (times y)) (p y)
    ContinuousAt f x ∧ ∀ d : ModelChart n .euclidean P, d ∈ S.smoothStructure.val →
      f x ∈ d.source → ContDiffAt ℝ (⊤ : ℕ∞) (fun y => (d (f y)).val) x := by
  induction indices generalizing p with
  | nil =>
    simpa only [timedWord_nil, Specs.Geo0702.Holonomy.OrbitData.endpoint] using And.intro hp hpc
  | cons i indices ih =>
    rw [timedWord_cons] at hx
    change (times x 0, p x) ∈ flowDomain (X i) ∧
      admissible X (timedWord indices (fun j => times x j.succ))
          (flowValue (X i) (times x 0) (p x)) at hx
    let next := fun y => flowValue (X i) (times y 0) (p y)
    have h₀ : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => times y 0) x := (contDiffAt_pi.mp ht) 0
    have htogether : ContinuousAt (fun y => (times y 0, p y)) x :=
      h₀.continuousAt.prodMk hp
    have hflow : ContinuousAt (fun w : ℝ × P => flowValue (X i) w.1 w.2)
        (times x 0, p x) := flowValue_continuousAt (X i) hx.1
    have hn : ContinuousAt next x := hflow.comp₂ h₀.continuousAt hp
    have hnc (d : ModelChart n .euclidean P) (hd : d ∈ S.smoothStructure.val)
        (hnd : next x ∈ d.source) :
        ContDiffAt ℝ (⊤ : ℕ∞) (fun y => (d (next y)).val) x := by
      obtain ⟨e, he, hpe⟩ := S.smoothStructure.property.1.1 (p x)
      obtain ⟨U, hU, hxU, G, hG, hEq⟩ :=
        flowValue_chart_smooth (X i) hx.1 he hd hpe hnd
      exact ((hG.contDiffAt (hU.mem_nhds hxU)).comp x (h₀.prodMk (hpc e he hpe))).congr_of_eventuallyEq
        (hEq.comp_tendsto htogether).symm
    have hr : ContDiffAt ℝ (⊤ : ℕ∞) (fun (y : E) (j : Fin indices.length) => times y j.succ) x :=
      contDiffAt_pi.mpr (fun j => (contDiffAt_pi.mp ht) j.succ)
    simpa only [timedWord_cons, Specs.Geo0702.Holonomy.OrbitData.endpoint, next] using
      ih hn hnc _ hr hx.2

end Parameters

section FlowVelocity

/-- The generating vector in the ambient tangent space at a point of its open
domain, obtained by differentiating the actual inclusion. -/
noncomputable def ambientFieldValue (Y : LocalField S) (p : Y.domain) :
    TangentSpace S p.val :=
  SmoothManifolds.differential (openManifold S Y.domain) S Subtype.val
    (openManifold_inclusion S Y.domain) p (Y.field.val p)

theorem flow_at_zero (Y : LocalField S) (p : Y.domain) :
    (0, p.val) ∈ flowDomain Y ∧ flowValue Y 0 p.val = p.val := by
  have h := maximalFlow_isMaximal Y p
  exact ⟨⟨(0, p), h.1, rfl⟩, (flowValue_coe Y 0 p).trans (congrArg Subtype.val h.2.1)⟩

private theorem ambientFieldValue_coordinates (Y : LocalField S)
    (z a : Y.domain) {q : P} (hz : z.val = q) (d : ModelChart n .euclidean P)
    (hd : d ∈ S.smoothStructure.val)
    (he : z ∈ (d.subtypeRestr (s := Y.domain) ⟨a⟩).source)
    {B : TangentSpace S q ≃ₗ[ℝ] Euclidean n} (hB : IsChartCoordinates S q d B) :
    B (hz ▸ ambientFieldValue Y z) =
      Y.bundle.fiberCoordinates.equiv _ (restrictedChart_mem Y.domain a hd) z he
        (Y.field.val z) := by
  subst q
  obtain ⟨c, hc, hBc⟩ := hB
  obtain ⟨c', hc', hBc'⟩ := Y.bundle.fiberCoordinates.isCoordinates _
    (restrictedChart_mem Y.domain a hd) z he
  ext j
  rw [hBc, hBc']
  exact SmoothManifolds.differential_spec (openManifold S Y.domain) S Subtype.val
    (openManifold_inclusion S Y.domain) z (Y.field.val z) (c j) (c' j)
    (fun x => (d x).val j) (hc j).symm (hc' j).symm

/-- The time derivative of a generating flow written in any ambient chart. -/
theorem flow_hasDerivAt (Y : LocalField S) {t : ℝ} {p : P}
    (ht : (t, p) ∈ flowDomain Y)
    (d : ModelChart n .euclidean P) (hd : d ∈ S.smoothStructure.val)
    (hpd : flowValue Y t p ∈ d.source)
    {B : TangentSpace S (flowValue Y t p) ≃ₗ[ℝ] Euclidean n}
    (hB : IsChartCoordinates S (flowValue Y t p) d B) :
    ∃ z : Y.domain, ∃ hz : z.val = flowValue Y t p,
      HasDerivAt (fun s => (d (flowValue Y s p)).val)
        (B (hz ▸ ambientFieldValue Y z)) t := by
  obtain ⟨⟨s, a⟩, ha, hEq⟩ := ht
  change (s, a.val) = (t, p) at hEq
  cases hEq
  let z := (maximalFlow Y).curve a t
  have hz : z.val = flowValue Y t a.val := (flowValue_coe Y t a).symm
  refine ⟨z, hz, ?_⟩
  let e := d.subtypeRestr (s := Y.domain) ⟨a⟩
  have he := restrictedChart_mem Y.domain a hd
  have hze : z ∈ e.source := by
    dsimp only [e]
    rw [OpenPartialHomeomorph.subtypeRestr_source]
    change z.val ∈ d.source
    rwa [hz]
  have hv := ((maximalFlow_isMaximal Y a).2.2.1.2 t ha e he hze).2
  convert hv using 1
  · ext r j
    rw [flowValue_coe]
    rfl
  · exact ambientFieldValue_coordinates Y z a hz d hd hze hB

end FlowVelocity

section Coordinates

open SmoothManifolds (coordinate_tangent_model)
open SmoothManifolds.TangentData (GermChartExtension)

private theorem local_jacobian {f : P → P} {p : P}
    (hf : ManifoldSmoothAt S.smoothStructure.val S.smoothStructure.val f p)
    {L : TangentSpace S p →ₗ[ℝ] TangentSpace S (f p)}
    (hL : IsDifferential S S f p L)
    (e d : ModelChart n .euclidean P) (he : e ∈ S.smoothStructure.val)
    (hpe : p ∈ e.source)
    (E : TangentSpace S p ≃ₗ[ℝ] Euclidean n) (hE : IsChartCoordinates S p e E)
    (D : TangentSpace S (f p) ≃ₗ[ℝ] Euclidean n) (hD : IsChartCoordinates S (f p) d D)
    {U : Set (Euclidean n)} (hU : IsOpen U) (hpU : (e p).val ∈ U)
    {G : Euclidean n → Euclidean n} (hG : ContDiffOn ℝ (⊤ : ℕ∞) G U)
    (hEq : (fun x => G (e x).val) =ᶠ[𝓝 p] (fun x => (d (f x)).val))
    (v : TangentSpace S p) :
    D (L v) = fderiv ℝ G (e p).val (E v) := by
  classical
  obtain ⟨xs, _, _, hxs, _, _, hformula⟩ := coordinate_tangent_model S p e he hpe
  obtain ⟨xs', hxs', hE⟩ := hE
  obtain ⟨ys, hys, hD⟩ := hD
  have hsame (i : Fin n) : xs i = xs' i :=
    Subtype.ext ((hxs i).trans (hxs' i).symm)
  have hv : E v = ∑ i, (v.val (xs i)) • Pi.single i (1 : ℝ) := by
    ext j
    simp [hE, hsame, Pi.single_apply]
  have hGd : DifferentiableAt ℝ G (e p).val :=
    (hG.contDiffAt (hU.mem_nhds hpU)).differentiableAt (by simp)
  ext j
  let k := localGermPullback f p hf (ys j)
  have hk : Germ.ofFun ((fun z => (d z).val j) ∘ f) = k.val :=
    (localGermPullback_rep _ _ hf (ys j) _ (hys j).symm).symm
  have hkG : GermChartExtension S p e k (fun z => G z j) :=
    ⟨⟨U, hU, hpU, (contDiffOn_pi.mp hG) j⟩,
      (Germ.coe_eq.mpr (hEq.mono (fun _ hy => congrFun hy j))).trans hk⟩
  calc
    D (L v) j = (L v).val (ys j) := hD _ _
    _ = v.val k := hL v (ys j) k _ (hys j).symm hk
    _ = ∑ i, v.val (xs i) * fderiv ℝ (fun z => G z j) (e p).val (Pi.single i 1) :=
      hformula v k _ hkG
    _ = fderiv ℝ (fun z => G z j) (e p).val (E v) := by
      rw [hv, map_sum]
      simp only [map_smul, smul_eq_mul]
    _ = (fderiv ℝ G (e p).val (E v)) j := by rw [fderiv_apply hGd]; rfl

end Coordinates

section ParameterTangents

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If the initial-state derivatives lie in the invariant distribution, so do
the derivatives after one flowing step with a variable time. -/
private theorem ambientFieldValue_mem_of_eq (X : ι → LocalField S) (i : ι)
    (z : (X i).domain) {q : P} (hz : z.val = q) :
    (hz ▸ ambientFieldValue (X i) z : TangentSpace S q) ∈ distribution X q := by
  subst q
  exact field_mem_distribution X i z

private theorem flow_parameters_tangent (X : ι → LocalField S) (i : ι)
    {p : E → P} {t : E → ℝ} {x : E} (hp : ContinuousAt p x)
    (ht : ContDiffAt ℝ (⊤ : ℕ∞) t x)
    (hx : (t x, p x) ∈ flowDomain (X i))
    {e d : ModelChart n .euclidean P} (he : e ∈ S.smoothStructure.val)
    (hd : d ∈ S.smoothStructure.val) (hpe : p x ∈ e.source)
    (hpd : flowValue (X i) (t x) (p x) ∈ d.source)
    (heSm : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => (e (p y)).val) x)
    {C : TangentSpace S (p x) ≃ₗ[ℝ] Euclidean n} (hC : IsChartCoordinates S (p x) e C)
    {D : TangentSpace S (flowValue (X i) (t x) (p x)) ≃ₗ[ℝ] Euclidean n}
    (hD : IsChartCoordinates S (flowValue (X i) (t x) (p x)) d D)
    (hTan : LinearMap.range (fderiv ℝ (fun y => (e (p y)).val) x).toLinearMap ≤
      Submodule.map C.toLinearMap (distribution X (p x))) :
    LinearMap.range (fderiv ℝ (fun y => (d (flowValue (X i) (t y) (p y))).val) x).toLinearMap ≤
      Submodule.map D.toLinearMap (distribution X (flowValue (X i) (t x) (p x))) := by
  obtain ⟨U, hU, hxU, G, hG, hEq⟩ := flowValue_chart_smooth (X i) hx he hd hpe hpd
  let J := fderiv ℝ G (t x, (e (p x)).val)
  have hG' : HasFDerivAt G J (t x, (e (p x)).val) :=
    ((hG.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp)).hasFDerivAt
  have hStateAt : ContinuousAt (fun y : P => (t x, y)) (p x) :=
    continuousAt_const.prodMk continuousAt_id
  let hs := flowValue_smoothAt (X i) hx
  let L := localDifferential (flowValue (X i) (t x)) (p x) hs
  have hL := localDifferential_spec (flowValue (X i) (t x)) (p x) hs
  have hSlice (v : TangentSpace S (p x)) : J (0, C v) = D (L v) := by
    have hJac := local_jacobian hs hL e d he hpe C hC D hD
      (hU.preimage (continuous_const.prodMk continuous_id)) hxU
      (hG.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ a => a))
      (hEq.comp_tendsto hStateAt) v
    have hSliceDeriv := hG'.comp (e (p x)).val
      ((hasFDerivAt_const (t x) (e (p x)).val).prodMk (hasFDerivAt_id (e (p x)).val))
    rw [hJac]
    change J (0, C v) = fderiv ℝ (G ∘ Prod.mk (t x)) (e (p x)).val (C v)
    rw [hSliceDeriv.fderiv]
    rfl
  obtain ⟨z, hz, hv⟩ := flow_hasDerivAt (X i) hx d hd hpd hD
  have hTimeAt : ContinuousAt (fun s : ℝ => (s, p x)) (t x) :=
    continuousAt_id.prodMk continuousAt_const
  have hTime : J (1, 0) = D (hz ▸ ambientFieldValue (X i) z) :=
    ((hG'.comp_hasDerivAt (t x) ((hasDerivAt_id (t x)).prodMk
      (hasDerivAt_const (t x) (e (p x)).val))).congr_of_eventuallyEq
        (hEq.comp_tendsto hTimeAt).symm).unique hv
  have hVel : (hz ▸ ambientFieldValue (X i) z : TangentSpace S (flowValue (X i) (t x) (p x))) ∈
      distribution X (flowValue (X i) (t x) (p x)) := by
    exact ambientFieldValue_mem_of_eq X i z hz
  have hparam := (ht.differentiableAt (by simp)).hasFDerivAt.prodMk
    (heSm.differentiableAt (by simp)).hasFDerivAt
  have hEq' := hEq.comp_tendsto (ht.continuousAt.prodMk hp)
  have hder : HasFDerivAt (fun y => (d (flowValue (X i) (t y) (p y))).val)
      (J.comp ((fderiv ℝ t x).prod (fderiv ℝ (fun y => (e (p y)).val) x))) x :=
    (hG'.comp x hparam).congr_of_eventuallyEq hEq'.symm
  rw [hder.fderiv]
  rintro _ ⟨a, rfl⟩
  obtain ⟨v, hvD, hvEq⟩ := hTan ⟨a, rfl⟩
  have hSplit : (fderiv ℝ t x a, fderiv ℝ (fun y => (e (p y)).val) x a) =
      fderiv ℝ t x a • (1, 0) + (0, C v) := by
    change C v = fderiv ℝ (fun y => (e (p y)).val) x a at hvEq
    rw [← hvEq]
    simp [Prod.smul_mk, Prod.mk_add_mk]
  have hMap := map_distribution_le X [(i, t x)] (p x) ⟨hx, trivial⟩ L hL
  change J (fderiv ℝ t x a, fderiv ℝ (fun y => (e (p y)).val) x a) ∈ _
  rw [hSplit, map_add, map_smul, hSlice, hTime]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ ⟨_, hVel, rfl⟩)
    ⟨L v, hMap ⟨v, hvD, rfl⟩, rfl⟩

/-- The tangent image of a parametrized endpoint stays in the distribution
when the initial-state parametrization already has this property. -/
theorem endpoint_parameters_tangent (X : ι → LocalField S) (indices : List ι)
    {p : E → P} {x : E} (hp : ContinuousAt p x)
    (hpc : ∀ e : ModelChart n .euclidean P, e ∈ S.smoothStructure.val →
      p x ∈ e.source → ContDiffAt ℝ (⊤ : ℕ∞) (fun y => (e (p y)).val) x)
    (hTan : ∀ e : ModelChart n .euclidean P, e ∈ S.smoothStructure.val →
      p x ∈ e.source → ∀ C : TangentSpace S (p x) ≃ₗ[ℝ] Euclidean n,
      IsChartCoordinates S (p x) e C →
      LinearMap.range (fderiv ℝ (fun y => (e (p y)).val) x).toLinearMap ≤
        Submodule.map C.toLinearMap (distribution X (p x)))
    (times : E → (Fin indices.length → ℝ))
    (ht : ContDiffAt ℝ (⊤ : ℕ∞) times x)
    (hx : admissible X (timedWord indices (times x)) (p x)) :
    let f := fun y => endpoint X (timedWord indices (times y)) (p y)
    ∀ d : ModelChart n .euclidean P, d ∈ S.smoothStructure.val → f x ∈ d.source →
      ∀ D : TangentSpace S (f x) ≃ₗ[ℝ] Euclidean n, IsChartCoordinates S (f x) d D →
        LinearMap.range (fderiv ℝ (fun y => (d (f y)).val) x).toLinearMap ≤
          Submodule.map D.toLinearMap (distribution X (f x)) := by
  induction indices generalizing p with
  | nil =>
    exact hTan
  | cons i indices ih =>
    rw [timedWord_cons] at hx
    change (times x 0, p x) ∈ flowDomain (X i) ∧
      admissible X (timedWord indices (fun j => times x j.succ))
          (flowValue (X i) (times x 0) (p x)) at hx
    let next := fun y => flowValue (X i) (times y 0) (p y)
    have h₀ : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => times y 0) x := (contDiffAt_pi.mp ht) 0
    have hn : ContinuousAt next x :=
      (flowValue_continuousAt (X i) hx.1).comp₂ h₀.continuousAt hp
    obtain ⟨e, he, hpe⟩ := S.smoothStructure.property.1.1 (p x)
    have hnc (d : ModelChart n .euclidean P) (hd : d ∈ S.smoothStructure.val)
        (hnd : next x ∈ d.source) :
        ContDiffAt ℝ (⊤ : ℕ∞) (fun y => (d (next y)).val) x := by
      obtain ⟨U, hU, hxU, G, hG, hEq⟩ :=
        flowValue_chart_smooth (X i) hx.1 he hd hpe hnd
      exact ((hG.contDiffAt (hU.mem_nhds hxU)).comp x (h₀.prodMk (hpc e he hpe))).congr_of_eventuallyEq
        (hEq.comp_tendsto (h₀.continuousAt.prodMk hp)).symm
    obtain ⟨_, _, C, hC₁, hC₂, _, _⟩ := SmoothManifolds.coordinate_tangent_model S (p x) e he hpe
    have hr : ContDiffAt ℝ (⊤ : ℕ∞) (fun (y : E) (j : Fin indices.length) => times y j.succ) x :=
      contDiffAt_pi.mpr (fun j => (contDiffAt_pi.mp ht) j.succ)
    have hnew (d : ModelChart n .euclidean P) (hd : d ∈ S.smoothStructure.val)
        (hnd : next x ∈ d.source) (D : TangentSpace S (next x) ≃ₗ[ℝ] Euclidean n)
        (hD : IsChartCoordinates S (next x) d D) :
        LinearMap.range (fderiv ℝ (fun y => (d (next y)).val) x).toLinearMap ≤
          Submodule.map D.toLinearMap (distribution X (next x)) :=
      flow_parameters_tangent X i hp h₀ hx.1 he hd hpe hnd (hpc e he hpe)
        ⟨_, hC₁, hC₂⟩ hD (hTan e he hpe C ⟨_, hC₁, hC₂⟩)
    let f := fun y => endpoint X (timedWord (i :: indices) (times y)) (p y)
    let g := fun y => endpoint X (timedWord indices (fun j => times y j.succ)) (next y)
    have hfg : f = g := funext (fun y => by
      dsimp only [f, g, next]
      rw [timedWord_cons]
      rfl)
    change ∀ d : ModelChart n .euclidean P, d ∈ S.smoothStructure.val → f x ∈ d.source →
      ∀ D : TangentSpace S (f x) ≃ₗ[ℝ] Euclidean n, IsChartCoordinates S (f x) d D →
        LinearMap.range (fderiv ℝ (fun y => (d (f y)).val) x).toLinearMap ≤
          Submodule.map D.toLinearMap (distribution X (f x))
    rw [hfg]
    exact ih hn hnc hnew _ hr hx.2

end ParameterTangents

section BasisBlocks

open SmoothManifolds (tangent_dimension)

private theorem exists_basis_pushedValues (X : ι → LocalField S) (q : P) :
    ∃ (b : Module.Basis (Fin (Module.finrank ℝ (distribution X q))) ℝ (distribution X q)),
      ∀ j, (b j).val ∈ pushedValues X q := by
  classical
  let : FiniteDimensional ℝ (TangentSpace S q) := (tangent_dimension S q).1
  obtain ⟨C, hC, hSp, hLI⟩ := exists_linearIndependent ℝ (pushedValues X q)
  have hRange : Set.range (Subtype.val : C → TangentSpace S q) = C := Subtype.range_coe
  have hD : Submodule.span ℝ (Set.range (Subtype.val : C → TangentSpace S q)) =
      distribution X q := by rw [hRange]; exact hSp
  let b₁ := (Module.Basis.span hLI).map (LinearEquiv.ofEq _ _ hD)
  have hb₁ (j : C) : (b₁ j).val = j.val := by simp [b₁]
  let : Module.Finite ℝ (distribution X q) :=
    FiniteDimensional.finiteDimensional_submodule (K := ℝ) (V := TangentSpace S q) (distribution X q)
  let : Finite C := Module.Finite.finite_basis b₁
  let : Fintype C := Fintype.ofFinite C
  let e : C ≃ Fin (Module.finrank ℝ (distribution X q)) :=
    (Fintype.equivFin C).trans (finCongr (Module.finrank_eq_card_basis b₁).symm)
  exact ⟨b₁.reindex e, fun j => by rw [Module.Basis.reindex_apply, hb₁]; exact hC (e.symm j).property⟩

private def coordinateWord {k : ℕ} :
    (blocks : List (ι × Word ι)) → (Fin blocks.length → Euclidean k → ℝ) →
      List (ι × (Euclidean k → ℝ))
  | [], _ => []
  | (i, w) :: rest, time =>
    ((inverseWord w).map fun a => (a.1, fun _ => a.2)) ++ [(i, time 0)] ++
      (w.map fun a => (a.1, fun _ => a.2)) ++ coordinateWord rest (fun j => time j.succ)

private theorem coordinateWord_eval {k : ℕ} (blocks : List (ι × Word ι))
    (time : Fin blocks.length → Euclidean k → ℝ) (t : Euclidean k) :
    (coordinateWord blocks time).map (fun a => (a.1, a.2 t)) =
      conjugateBlocks blocks (fun j => time j t) := by
  induction blocks with
  | nil => rfl
  | cons block rest ih =>
    obtain ⟨i, w⟩ := block
    simp [coordinateWord, conjugateBlocks, ih, Function.comp_def]

private theorem coordinateWord_smooth {k : ℕ} (blocks : List (ι × Word ι))
    (time : Fin blocks.length → Euclidean k → ℝ)
    (h : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (time j)) :
    ∀ a ∈ coordinateWord blocks time, ContDiff ℝ (⊤ : ℕ∞) a.2 := by
  induction blocks with
  | nil => simp [coordinateWord]
  | cons b rest ih =>
    obtain ⟨i, w⟩ := b
    intro a ha
    simp only [coordinateWord, List.mem_append, List.mem_map, List.mem_singleton] at ha
    rcases ha with ((⟨z, _, rfl⟩ | rfl) | ⟨z, _, rfl⟩) | ha
    · exact contDiff_const
    · exact h 0
    · exact contDiff_const
    · exact ih _ (fun j => h j.succ) a ha

private theorem timedWord_map {E : Type*} (W : List (ι × (E → ℝ))) (t : E) :
    timedWord (W.map Prod.fst) (fun j => (W.get (Fin.cast (List.length_map _) j)).2 t) =
      W.map (fun a => (a.1, a.2 t)) := by
  induction W with
  | nil => rfl
  | cons a W ih =>
    change timedWord (a.1 :: W.map Prod.fst) _ = _
    rw [timedWord_cons]
    exact congrArg (List.cons (a.1, a.2 t)) ih

private theorem conjugateBlocks_as_timedWord (blocks : List (ι × Word ι)) :
    ∃ (I : List ι) (time : Euclidean blocks.length → (Fin I.length → ℝ)),
      ContDiff ℝ (⊤ : ℕ∞) time ∧ ∀ t, timedWord I (time t) = conjugateBlocks blocks t := by
  let W := coordinateWord blocks (fun j (t : Euclidean blocks.length) => t j)
  refine ⟨W.map Prod.fst, fun t j => (W.get (Fin.cast (List.length_map _) j)).2 t, ?_, ?_⟩
  · refine contDiff_pi.mpr fun j => ?_
    exact coordinateWord_smooth blocks _ (fun l => contDiff_apply ℝ (fun _ : Fin blocks.length => ℝ) l) _ (List.get_mem _ _)
  · intro t
    exact (timedWord_map W t).trans (coordinateWord_eval blocks _ t)

private theorem exists_basis_blocks (X : ι → LocalField S) (q : P) :
    ∃ (blocks : List (ι × Word ι)) (b : Module.Basis (Fin blocks.length) ℝ (distribution X q)),
      ∀ j, ∃ (p : (X (blocks.get j).1).domain)
        (L : TangentSpace S p.val →ₗ[ℝ] TangentSpace S (endpoint X (blocks.get j).2 p.val))
        (h : endpoint X (blocks.get j).2 p.val = q),
        admissible X (blocks.get j).2 p.val ∧
        IsDifferential S S (endpoint X (blocks.get j).2) p.val L ∧
        (b j).val = h ▸ L (ambientFieldValue (X (blocks.get j).1) p) := by
  classical
  obtain ⟨b, hb⟩ := exists_basis_pushedValues X q
  have hw (j : Fin (Module.finrank ℝ (distribution X q))) :
      ∃ (iw : ι × Word ι) (p : (X iw.1).domain)
        (L : TangentSpace S p.val →ₗ[ℝ] TangentSpace S (endpoint X iw.2 p.val))
        (h : endpoint X iw.2 p.val = q),
        admissible X iw.2 p.val ∧ IsDifferential S S (endpoint X iw.2) p.val L ∧
          (b j).val = h ▸ L (ambientFieldValue (X iw.1) p) := by
    obtain ⟨i, p, w, L, h, hadm, hL, hv⟩ := hb j
    exact ⟨(i, w), p, L, h, hadm, hL, hv⟩
  choose iw hiw using hw
  let blocks := List.ofFn iw
  have hlen : blocks.length = Module.finrank ℝ (distribution X q) := List.length_ofFn
  refine ⟨blocks, b.reindex (finCongr hlen.symm), fun j => ?_⟩
  rw [Module.Basis.reindex_apply, List.get_ofFn]
  exact hiw (Fin.cast hlen j)

end BasisBlocks

section LocalEmbedding

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [CompleteSpace E]

private theorem local_embedding_of_injective_fderiv {f : E → F} {x : E}
    (hf : ContDiffAt ℝ (⊤ : ℕ∞) f x) (hinj : Function.Injective (fderiv ℝ f x)) :
    ∃ U : Set E, IsOpen U ∧ x ∈ U ∧
      ∀ V : Set E, V ⊆ U → IsOpen V → Topology.IsEmbedding (fun v : V => f v.val) := by
  let L := fderiv ℝ f x
  let A := L.toLinearMap.leftInverse
  let G := A.toContinuousLinearMap
  have hL : G.comp L = ContinuousLinearMap.id ℝ E := by
    ext a
    exact LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr hinj) a
  have hdf : HasFDerivAt f L x := (hf.differentiableAt (by simp)).hasFDerivAt
  have hder : HasFDerivAt (G ∘ f) (ContinuousLinearMap.id ℝ E) x := by
    simpa only [hL] using G.hasFDerivAt.comp x hdf
  have hstrict := (G.contDiff.contDiffAt.comp x hf).hasStrictFDerivAt'
    (f' := ContinuousLinearEquiv.refl ℝ E) hder (by simp)
  let h := hstrict.toOpenPartialHomeomorph (G ∘ f)
  obtain ⟨U₀, hU₀, hf₀⟩ := hf.contDiffOn (m := 1) (by simp) (by simp)
  obtain ⟨U, hUU₀, hU, hxU⟩ := mem_nhds_iff.mp hU₀
  have hfc := hf₀.mono hUU₀
  refine ⟨U ∩ h.source, hU.inter h.open_source,
    ⟨hxU, hstrict.mem_toOpenPartialHomeomorph_source⟩, ?_⟩
  intro V hV _
  have hh : Topology.IsEmbedding (fun v : V => h v.val) :=
    h.isEmbedding_restrict.comp (Topology.IsEmbedding.inclusion (fun _ ha => (hV ha).2))
  have hc : Continuous (fun v : V => f v.val) :=
    (hfc.continuousOn.mono (fun _ ha => (hV ha).1)).domRestrict
  have hcoe : (h : E → E) = G ∘ f := hstrict.toOpenPartialHomeomorph_coe
  exact Topology.IsEmbedding.of_comp hc G.continuous (by simpa only [hcoe, Function.comp_def] using hh)

end LocalEmbedding

section BlockEndpoints

private theorem flow_zero_of_mem (Y : LocalField S) {p : P}
    (h : (0, p) ∈ flowDomain Y) : flowValue Y 0 p = p := by
  obtain ⟨⟨t, a⟩, _, he⟩ := h
  change (t, a.val) = (0, p) at he
  cases he
  exact (flow_at_zero Y a).2

private theorem zero_block_endpoint (X : ι → LocalField S) (i : ι) (w : Word ι)
    (q : P) (hq : admissible X ((inverseWord w ++ [(i, 0)]) ++ w) q) :
    endpoint X ((inverseWord w ++ [(i, 0)]) ++ w) q = q := by
  obtain ⟨hq, _⟩ := (admissible_append X _ _ q).1 hq
  obtain ⟨hi, h0⟩ := (admissible_append X _ _ q).1 hq
  have hv := flow_zero_of_mem (X i) h0.1
  have hb := (reverse_endpoint X (inverseWord w) hi).2
  rw [inverseWord_inverseWord] at hb
  rwa [endpoint_append, endpoint_append, show endpoint X [(i, 0)] (endpoint X (inverseWord w) q) =
    flowValue (X i) 0 (endpoint X (inverseWord w) q) from rfl, hv]

private theorem zero_block_admissible (X : ι → LocalField S) (i : ι) (w : Word ι)
    (p : (X i).domain) (q : P) (h : endpoint X w p.val = q)
    (hw : admissible X w p.val) : admissible X ((inverseWord w ++ [(i, 0)]) ++ w) q := by
  subst q
  obtain ⟨hi, hb⟩ := reverse_endpoint X w hw
  obtain ⟨hd, hz⟩ := flow_at_zero (X i) p
  rw [admissible_append, admissible_append, endpoint_append, hb]
  change (admissible X (inverseWord w) (endpoint X w p.val) ∧
    ((0, p.val) ∈ flowDomain (X i) ∧ True)) ∧ admissible X w (flowValue (X i) 0 p.val)
  exact ⟨⟨hi, hd, trivial⟩, hz.symm ▸ hw⟩

private theorem zero_blocks_endpoint (X : ι → LocalField S) (blocks : List (ι × Word ι))
    (q : P) (hq : admissible X (conjugateBlocks blocks 0) q) :
    endpoint X (conjugateBlocks blocks 0) q = q := by
  induction blocks generalizing q with
  | nil => rfl
  | cons a rest ih =>
    obtain ⟨i, w⟩ := a
    change admissible X (((inverseWord w ++ [(i, 0)]) ++ w) ++ conjugateBlocks rest 0) q at hq
    obtain ⟨h₁, h₂⟩ := (admissible_append X _ _ q).1 hq
    exact (endpoint_append X _ _ q).trans ((ih _ h₂).trans (zero_block_endpoint X i w q h₁))

private theorem zero_blocks_admissible (X : ι → LocalField S) (blocks : List (ι × Word ι))
    (q : P) (h : ∀ a ∈ blocks, ∃ p : (X a.1).domain,
      endpoint X a.2 p.val = q ∧ admissible X a.2 p.val) :
    admissible X (conjugateBlocks blocks 0) q := by
  induction blocks generalizing q with
  | nil => trivial
  | cons a rest ih =>
    obtain ⟨i, w⟩ := a
    obtain ⟨p, hq, hp⟩ := h (i, w) (List.mem_cons_self ..)
    have h₁ := zero_block_admissible X i w p q hq hp
    have h₂ := zero_block_endpoint X i w q h₁
    change admissible X (((inverseWord w ++ [(i, 0)]) ++ w) ++ conjugateBlocks rest 0) q
    exact (admissible_append X _ _ q).2
      ⟨h₁, h₂.symm ▸ ih q (fun a ha => h a (List.mem_cons_of_mem _ ha))⟩

private theorem word_hasDerivAt_of_curve (X : ι → LocalField S) (w : Word ι)
    {p q : P} (hw : admissible X w p) (hq : endpoint X w p = q)
    (L : TangentSpace S p →ₗ[ℝ] TangentSpace S q)
    (hL : DifferentialTo (endpoint X w) p q L)
    (c : ℝ → P) (hc₀ : c 0 = p) (hc : ContinuousAt c 0)
    (v : TangentSpace S p)
    (e d : ModelChart n .euclidean P) (he : e ∈ S.smoothStructure.val)
    (hd : d ∈ S.smoothStructure.val) (hpe : p ∈ e.source) (hqd : q ∈ d.source)
    {C : TangentSpace S p ≃ₗ[ℝ] Euclidean n} (hC : IsChartCoordinates S p e C)
    {D : TangentSpace S q ≃ₗ[ℝ] Euclidean n} (hD : IsChartCoordinates S q d D)
    (hc' : HasDerivAt (fun t => (e (c t)).val) (C v) 0) :
    HasDerivAt (fun t => (d (endpoint X w (c t))).val) (D (L v)) 0 := by
  subst q
  subst p
  have hs := endpoint_smoothAt X w hw
  obtain ⟨U, hU, h0U, G, hG, hg⟩ := hs.2 e he d hd hpe hqd
  have hG' := ((hG.contDiffAt (hU.mem_nhds h0U)).differentiableAt (by simp)).hasFDerivAt
  have hv := (hG'.comp_hasDerivAt 0 hc').congr_of_eventuallyEq (hg.comp_tendsto hc).symm
  rwa [← local_jacobian hs hL e d he hpe C hC D hD hU h0U hG hg v] at hv

private theorem single_block_hasDerivAt (X : ι → LocalField S) (i : ι) (w : Word ι)
    (p : (X i).domain) (q : P) (h : endpoint X w p.val = q)
    (hw : admissible X w p.val)
    (L : TangentSpace S p.val →ₗ[ℝ] TangentSpace S (endpoint X w p.val))
    (hL : IsDifferential S S (endpoint X w) p.val L)
    (d : ModelChart n .euclidean P) (hd : d ∈ S.smoothStructure.val) (hqd : q ∈ d.source)
    {D : TangentSpace S q ≃ₗ[ℝ] Euclidean n} (hD : IsChartCoordinates S q d D) :
    HasDerivAt (fun t => (d (endpoint X ((inverseWord w ++ [(i, t)]) ++ w) q)).val)
      (D (h ▸ L (ambientFieldValue (X i) p))) 0 := by
  obtain ⟨_, hback⟩ := reverse_endpoint X w hw
  have hb : endpoint X (inverseWord w) q = p.val := h ▸ hback
  obtain ⟨h0, hz⟩ := flow_at_zero (X i) p
  obtain ⟨e, he, hpe⟩ := S.smoothStructure.property.1.1 p.val
  obtain ⟨_, _, C, hC₁, hC₂, _, _⟩ := SmoothManifolds.coordinate_tangent_model S p.val e he hpe
  have hC : IsChartCoordinates S p.val e C := ⟨_, hC₁, hC₂⟩
  have hcont : ContinuousAt (fun t : ℝ => flowValue (X i) t p.val) 0 :=
    (flowValue_continuousAt (X i) h0).comp₂ continuousAt_id continuousAt_const
  let e' := e.subtypeRestr (s := (X i).domain) ⟨p⟩
  have he' := restrictedChart_mem (X i).domain p he
  have hp' : (maximalFlow (X i)).curve p 0 ∈ e'.source := by
    rw [(maximalFlow_isMaximal (X i) p).2.1]
    simpa only [e', OpenPartialHomeomorph.subtypeRestr_source, mem_preimage] using hpe
  have hvel := ((maximalFlow_isMaximal (X i) p).2.2.1.2 0
    (maximalFlow_isMaximal (X i) p).1 e' he' hp').2
  have hc' : HasDerivAt (fun t => (e (flowValue (X i) t p.val)).val)
      (C (ambientFieldValue (X i) p)) 0 := by
    obtain ⟨c', hc', hCc'⟩ := (X i).bundle.fiberCoordinates.isCoordinates e' he' _ hp'
    obtain ⟨c, hc, hCc⟩ := hC
    have htraj : (maximalFlow (X i)).curve p 0 = p := (maximalFlow_isMaximal (X i) p).2.1
    have hcoord (r : (X i).domain) (hr : r = p)
        (R : TangentSpace (openManifold S (X i).domain) r ≃ₗ[ℝ] Euclidean n)
        (hR : IsChartCoordinates (openManifold S (X i).domain) r e' R) :
        R ((X i).field.val r) = C (ambientFieldValue (X i) p) := by
      subst r
      obtain ⟨cr, hcr, hR⟩ := hR
      ext j
      rw [hR, hCc]
      exact (SmoothManifolds.differential_spec (openManifold S (X i).domain) S Subtype.val
        (openManifold_inclusion S (X i).domain) p ((X i).field.val p) (c j) (cr j)
        (fun x => (e x).val j) (hc j).symm (hcr j).symm).symm
    rw [hcoord _ htraj _ ⟨_, hc', hCc'⟩] at hvel
    convert hvel using 1
    ext t j
    rw [flowValue_coe]
    rfl
  have hder := word_hasDerivAt_of_curve X w hw h (rebase h L)
    (differentialTo_rebase h hL) _ hz hcont _ e d he hd hpe hqd hC hD hc'
  have hword (t : ℝ) : endpoint X ((inverseWord w ++ [(i, t)]) ++ w) q =
      endpoint X w (flowValue (X i) t p.val) := by
    rw [endpoint_append, endpoint_append, hb]
    rfl
  simpa only [rebase_apply, hword] using hder

private theorem conjugateBlocks_single_endpoint (X : ι → LocalField S)
    (blocks : List (ι × Word ι)) (j : Fin blocks.length) (q : P) (t : ℝ)
    (hz : admissible X (conjugateBlocks blocks 0) q)
    (ht : admissible X (conjugateBlocks blocks (Pi.single j t)) q) :
    endpoint X (conjugateBlocks blocks (Pi.single j t)) q =
      endpoint X ((inverseWord (blocks.get j).2 ++ [((blocks.get j).1, t)]) ++
        (blocks.get j).2) q := by
  classical
  induction blocks with
  | nil => exact Fin.elim0 j
  | cons a rest ih =>
    obtain ⟨i, w⟩ := a
    have h0 : admissible X ((inverseWord w ++ [(i, 0)]) ++ w) q :=
      ((admissible_append X _ _ q).1 hz).1
    have hq := zero_block_endpoint X i w q h0
    have hz' : admissible X (conjugateBlocks rest 0) q :=
      hq ▸ ((admissible_append X _ _ q).1 hz).2
    refine Fin.cases ?_ (fun l => ?_) j ht
    · intro ht
      have htimes : (fun j : Fin rest.length => Pi.single (M := fun _ => ℝ) (0 : Fin (rest.length + 1)) t j.succ) = 0 := by
        ext j
        simp [Fin.succ_ne_zero]
      have hw : conjugateBlocks ((i, w) :: rest) (Pi.single 0 t) =
          ((inverseWord w ++ [(i, t)]) ++ w) ++ conjugateBlocks rest 0 := by
        rw [conjugateBlocks, htimes, Pi.single_eq_same]
      rw [hw, endpoint_append]
      exact zero_blocks_endpoint X rest _ ((admissible_append X _ _ q).1 (hw ▸ ht)).2
    · intro ht
      have htimes : (fun j : Fin rest.length => Pi.single (M := fun _ => ℝ) l.succ t j.succ) = Pi.single l t := by
        ext j
        simp [Pi.single_apply]
      have hw : conjugateBlocks ((i, w) :: rest) (Pi.single l.succ t) =
          ((inverseWord w ++ [(i, 0)]) ++ w) ++ conjugateBlocks rest (Pi.single l t) := by
        simp [conjugateBlocks, htimes, Fin.succ_ne_zero]
      rw [hw, endpoint_append, hq]
      exact ih l hz' (hq ▸ ((admissible_append X _ _ q).1 (hw ▸ ht)).2)

private theorem conjugateBlocks_derivative_column (X : ι → LocalField S)
    (blocks : List (ι × Word ι)) (q : P)
    (I : List ι) (time : Euclidean blocks.length → (Fin I.length → ℝ))
    (htime : ContDiff ℝ (⊤ : ℕ∞) time)
    (htimed : ∀ t, timedWord I (time t) = conjugateBlocks blocks t)
    (hz : admissible X (conjugateBlocks blocks 0) q)
    (d : ModelChart n .euclidean P) (hd : d ∈ S.smoothStructure.val) (hqd : q ∈ d.source)
    {D : TangentSpace S q ≃ₗ[ℝ] Euclidean n} (hD : IsChartCoordinates S q d D)
    (j : Fin blocks.length) (p : (X (blocks.get j).1).domain)
    (L : TangentSpace S p.val →ₗ[ℝ] TangentSpace S (endpoint X (blocks.get j).2 p.val))
    (h : endpoint X (blocks.get j).2 p.val = q)
    (hw : admissible X (blocks.get j).2 p.val)
    (hL : IsDifferential S S (endpoint X (blocks.get j).2) p.val L) :
    HasDerivAt (fun t => (d (endpoint X (timedWord I (time (Pi.single j t))) q)).val)
      (D (h ▸ L (ambientFieldValue (X (blocks.get j).1) p))) 0 := by
  classical
  have hline : Continuous (fun t : ℝ => (Pi.single j t : Euclidean blocks.length)) :=
    continuous_pi (fun k => by
      by_cases hk : k = j
      · simp only [hk, Pi.single_eq_same]
        exact continuous_id
      · simpa [hk] using (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ))))
  have hdom : ∀ᶠ t : ℝ in 𝓝 0, admissible X (conjugateBlocks blocks (Pi.single j t)) q := by
    have hco : Continuous (fun t : ℝ => (time (Pi.single j t), q)) :=
      (htime.continuous.comp hline).prodMk continuous_const
    have hmem : (time (Pi.single j (0 : ℝ)), q) ∈
        {z | admissible X (timedWord I z.1) z.2} := by
      change admissible X (timedWord I (time (Pi.single j 0))) q
      rw [Pi.single_zero, htimed]
      exact hz
    exact (hco.continuousAt.eventually ((timedEndpoint_continuous X I).1.eventually_mem hmem)).mono
      (fun t ht => by simpa only [mem_ofPred_eq, htimed] using ht)
  have hv := single_block_hasDerivAt X (blocks.get j).1 (blocks.get j).2 p q h hw L hL d hd hqd hD
  apply hv.congr_of_eventuallyEq
  filter_upwards [hdom] with t ht
  rw [htimed, conjugateBlocks_single_endpoint X blocks j q t hz ht]

end BlockEndpoints

/-- The basis of pushed generators gives full rank at time zero. Shrinking in
parameter space preserves injectivity and makes the actual image embedded. -/
theorem plaque_exists : PlaqueExists.{u,v} := by
  intro n P _ S ι _ X q
  classical
  obtain ⟨blocks, b, hb⟩ := exists_basis_blocks X q
  obtain ⟨I, time, htime, htimed⟩ := conjugateBlocks_as_timedWord blocks
  have hzero : admissible X (conjugateBlocks blocks 0) q :=
    zero_blocks_admissible X blocks q (fun a ha => by
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp ha
      obtain ⟨p, _, h, hp, _, _⟩ := hb j
      exact ⟨p, h, hp⟩)
  let f := fun t => endpoint X (timedWord I (time t)) q
  have hcenter : f 0 = q := by
    dsimp only [f]
    rw [htimed]
    exact zero_blocks_endpoint X blocks q hzero
  obtain ⟨d, hd, hqd⟩ := S.smoothStructure.property.1.1 q
  let G := fun t => (d (f t)).val
  let U := {t | admissible X (timedWord I (time t)) q}
  have hU : IsOpen U :=
    (timedEndpoint_continuous X I).1.preimage (htime.continuous.prodMk continuous_const)
  have h0U : 0 ∈ U := by simpa only [U, mem_ofPred_eq, htimed] using hzero
  have hfAt (t : Euclidean blocks.length) (ht : t ∈ U) :
      ContinuousAt f t ∧ ∀ e : ModelChart n .euclidean P, e ∈ S.smoothStructure.val →
        f t ∈ e.source → ContDiffAt ℝ (⊤ : ℕ∞) (fun y => (e (f y)).val) t :=
    endpoint_smooth_parameters X I continuousAt_const
      (fun _ _ _ => contDiffAt_const) time htime.contDiffAt ht
  have hG0 := (hfAt 0 h0U).2 d hd (hcenter.symm ▸ hqd)
  obtain ⟨_, _, D, hD₁, hD₂, _, _⟩ := SmoothManifolds.coordinate_tangent_model S q d hd hqd
  have hD : IsChartCoordinates S q d D := ⟨_, hD₁, hD₂⟩
  have hcol (j : Fin blocks.length) : fderiv ℝ G 0 (Pi.single j 1) = D (b j).val := by
    obtain ⟨p, L, h, hw, hL, hv⟩ := hb j
    have hcolumn := conjugateBlocks_derivative_column X blocks q I time htime htimed hzero
      d hd hqd hD j p L h hw hL
    have hline := (hG0.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0
      (hasDerivAt_single j (0 : ℝ)) (Pi.single_zero _).symm
    rw [hv]
    exact hline.unique hcolumn
  have hlin :
      (fderiv ℝ G 0).toLinearMap =
        D.toLinearMap.comp ((distribution X q).subtype.comp b.equivFun.symm.toLinearMap) := by
    apply (Pi.basisFun ℝ (Fin blocks.length)).ext
    intro j
    simp only [Pi.basisFun_apply, ContinuousLinearMap.coe_coe, LinearMap.comp_apply,
      LinearEquiv.coe_coe, Submodule.coe_subtype]
    rw [hcol, Module.Basis.equivFun_symm_apply]
    simp [Pi.single_apply]
  have hinj : Function.Injective (fderiv ℝ G 0) := by
    change Function.Injective (fderiv ℝ G 0).toLinearMap
    rw [hlin]
    exact D.injective.comp (Subtype.val_injective.comp b.equivFun.symm.injective)
  obtain ⟨V, hV, h0V, hEmb⟩ := local_embedding_of_injective_fderiv hG0 hinj
  have hnear := (hG0.continuousAt_fderiv (by simp)).eventually
    (ContinuousLinearMap.isOpen_injective.mem_nhds hinj)
  have hChart := (hfAt 0 h0U).1.eventually (d.open_source.mem_nhds (hcenter.symm ▸ hqd))
  obtain ⟨T, hTsub, hT, h0T⟩ := mem_nhds_iff.mp (hnear.and hChart)
  let W := (U ∩ V) ∩ T
  have hW : IsOpen W := (hU.inter hV).inter hT
  have h0W : 0 ∈ W := ⟨⟨h0U, h0V⟩, h0T⟩
  have hWchart (t : Euclidean blocks.length) (ht : t ∈ W) : f t ∈ d.source :=
    (hTsub ht.2).2
  have hfw : Continuous (fun t : W => f t.val) := by
    have h : ContinuousOn f W := fun t ht => (hfAt t ht.1.1).1.continuousWithinAt
    exact h.domRestrict
  let f' : W → d.source := fun t => ⟨f t.val, hWchart _ t.property⟩
  have hf' : Continuous f' := hfw.subtype_mk _
  have hEmb' : Topology.IsEmbedding f' :=
    Topology.IsEmbedding.of_comp hf'
      (continuous_subtype_val.comp d.continuousOn.domRestrict)
      (hEmb W (fun _ ht => ht.1.2) hW)
  have hEmbedded : Topology.IsEmbedding (fun t : W => f t.val) :=
    Topology.IsEmbedding.subtypeVal.comp hEmb'
  have hTang (t : Euclidean blocks.length) (ht : t ∈ W) :
      ∃ E : TangentSpace S (f t) ≃ₗ[ℝ] Euclidean n, IsChartCoordinates S (f t) d E ∧
        Function.Injective (fderiv ℝ G t) ∧
          LinearMap.range (fderiv ℝ G t).toLinearMap =
            Submodule.map E.toLinearMap (distribution X (f t)) := by
    obtain ⟨_, _, E, hE₁, hE₂, _, _⟩ :=
      SmoothManifolds.coordinate_tangent_model S (f t) d hd (hWchart t ht)
    have hi : Function.Injective (fderiv ℝ G t) := (hTsub ht.2).1
    have hEt : IsChartCoordinates S (f t) d E := ⟨_, hE₁, hE₂⟩
    have hle : LinearMap.range (fderiv ℝ G t).toLinearMap ≤
        Submodule.map E.toLinearMap (distribution X (f t)) := by
      have hconst (e : ModelChart n .euclidean P) (_ : e ∈ S.smoothStructure.val)
          (_ : q ∈ e.source) (C : TangentSpace S q ≃ₗ[ℝ] Euclidean n)
          (_ : IsChartCoordinates S q e C) :
          LinearMap.range (fderiv ℝ (fun _ : Euclidean blocks.length => (e q).val) t).toLinearMap ≤
            Submodule.map C.toLinearMap (distribution X q) := by
        rw [(hasFDerivAt_const (e q).val t).fderiv, ContinuousLinearMap.toLinearMap_zero,
          LinearMap.range_zero]
        exact bot_le
      exact endpoint_parameters_tangent X I (p := fun _ => q) continuousAt_const
        (fun _ _ _ => contDiffAt_const) hconst time htime.contDiffAt ht.1.1 d hd (hWchart t ht) E hEt
    have hr := orbit_rank_constant X ⟨timedWord I (time t), ht.1.1, rfl⟩
    refine ⟨E, hEt, hi, Submodule.eq_of_le_of_finrank_eq hle ?_⟩
    rw [LinearMap.finrank_range_of_inj hi, LinearEquiv.finrank_map_eq]
    rw [← hr, Module.finrank_eq_card_basis b]
    simp [Euclidean]
  let A : Plaque X q blocks.length :=
    { domain := W
      isOpen_domain := hW
      zero_mem := h0W
      indexWord := I
      times := time
      smooth_times := htime.contDiffOn
      isAdmissible := fun _ ht => ht.1.1
      center := hcenter
      chart := d
      chart_mem := hd
      mapsTo_chart := hWchart
      smooth_coordinates := fun t ht => ((hfAt t ht.1.1).2 d hd (hWchart t ht)).contDiffWithinAt
      embedded := hEmbedded
      tangent_image := hTang }
  exact ⟨blocks, A, fun t _ => htimed t, b, hb⟩

section ConstantRankGraph

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]

omit [FiniteDimensional ℝ G] in
private theorem projection_injective_on_range
    (A : E × F →L[ℝ] G) (C : G →L[ℝ] E)
    (hrank : Module.finrank ℝ (LinearMap.range A.toLinearMap) ≤ Module.finrank ℝ E)
    (hs : Function.Surjective (C.comp A)) :
    Set.InjOn C (LinearMap.range A.toLinearMap : Set G) := by
  let R := LinearMap.range A.toLinearMap
  let L := C.toLinearMap.comp R.subtype
  have hL : Function.Surjective L := by
    intro x
    obtain ⟨v, hv⟩ := hs x
    exact ⟨⟨A v, ⟨v, rfl⟩⟩, hv⟩
  have heq : Module.finrank ℝ R = Module.finrank ℝ E :=
    le_antisymm hrank (LinearMap.finrank_le_finrank_of_surjective hL)
  have hi := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).mpr hL
  intro x hx y hy hxy
  exact congrArg Subtype.val (hi (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) hxy)

omit [FiniteDimensional ℝ G] in
private theorem projected_graph {U : Set (E × F)} (hU : IsOpen U)
    (H : E × F → G) (hH : ContDiffOn ℝ (⊤ : ℕ∞) H U)
    (a : E) (b : F) (hab : (a, b) ∈ U)
    (hr : ∀ z ∈ U, Module.finrank ℝ (LinearMap.range (fderiv ℝ H z).toLinearMap) ≤
      Module.finrank ℝ E)
    (C : G →L[ℝ] E)
    (hLeft : ∀ v, C (fderiv ℝ H (a, b) (v, 0)) = v) :
    ∃ (K : E → G), (∀ᶠ x in 𝓝 a, H (x, b) = K (C (H (x, b)))) ∧
      (∀ᶠ y in 𝓝 b, H (a, y) = K (C (H (a, y)))) := by
  let T := fun z : E × F => (C (H z), z.2)
  have hT : ContDiffOn ℝ (⊤ : ℕ∞) T U :=
    (C.contDiff.comp_contDiffOn hH).prodMk contDiff_snd.contDiffOn
  have hD (z : E × F) (hz : z ∈ U) : DifferentiableAt ℝ H z :=
    (hH.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  let L := (C.comp (fderiv ℝ H (a, b))).prod (ContinuousLinearMap.snd ℝ E F)
  have hDT : HasFDerivAt T L (a, b) :=
    (C.hasFDerivAt.comp (a, b) (hD _ hab).hasFDerivAt).prodMk hasFDerivAt_snd
  have hLin : Function.Injective L := by
    change Function.Injective L.toLinearMap
    apply (injective_iff_map_eq_zero _).2
    intro z hz
    have hzEq : (C (fderiv ℝ H (a, b) z), z.2) = (0, 0) := hz
    have hs := congrArg Prod.snd hzEq
    have hf := congrArg Prod.fst hzEq
    have he : z = (z.1, 0) := Prod.ext rfl hs
    change C (fderiv ℝ H (a, b) z) = 0 at hf
    have hx : z.1 = 0 := by rwa [he, hLeft] at hf
    exact Prod.ext hx hs
  let Liso := (LinearEquiv.ofInjectiveEndo L.toLinearMap hLin).toContinuousLinearEquiv
  have hA : HasFDerivAt T Liso.toContinuousLinearMap (a, b) := by
    have hIso : Liso.toContinuousLinearMap = L := by
      apply ContinuousLinearMap.ext
      intro z
      simp [Liso]
    rwa [hIso]
  obtain ⟨e, he, ha, hsub, heSm, heiSm⟩ :=
    D04.ConstantRank.exists_inverse_chart (⊤ : ℕ∞) (by simp) U hU T hT (a, b) hab Liso hA
  let Tinv := fun z : E × F => H (e.symm z)
  have hinv (z : E × F) (hz : z ∈ e.target) : C (Tinv z) = z.1 := by
    have hw := e.right_inv hz
    rw [he] at hw
    exact congrArg Prod.fst hw
  have hinvDiff (z : E × F) (hz : z ∈ e.target) :
      HasFDerivAt Tinv
        ((fderiv ℝ H (e.symm z)).comp (fderiv ℝ e.symm z)) z :=
    (hD _ (hsub (e.map_target hz))).hasFDerivAt.comp z
      ((heiSm.contDiffAt (e.open_target.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have hVertical (z : E × F) (hz : z ∈ e.target) (y : F) :
      fderiv ℝ Tinv z (0, y) = 0 := by
    let A := fderiv ℝ Tinv z
    have hCA : C.comp A = ContinuousLinearMap.fst ℝ E F := by
      have h' := C.hasFDerivAt.comp z (hinvDiff z hz)
      have h'' := h'.congr_of_eventuallyEq
        ((e.open_target.eventually_mem hz).mono fun w hw => (hinv w hw).symm)
      change C.comp (fderiv ℝ Tinv z) = _
      rw [(hinvDiff z hz).fderiv]
      exact h''.unique hasFDerivAt_fst
    have hAS : Function.Surjective (C.comp A) := by
      rw [hCA]
      exact fun x => ⟨(x, 0), rfl⟩
    have hle : Module.finrank ℝ (LinearMap.range A.toLinearMap) ≤ Module.finrank ℝ E := by
      change Module.finrank ℝ (LinearMap.range (fderiv ℝ Tinv z).toLinearMap) ≤ _
      rw [(hinvDiff z hz).fderiv]
      exact (Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)).trans
        (hr _ (hsub (e.map_target hz)))
    apply projection_injective_on_range A C hle hAS ⟨(0, y), rfl⟩
      (Submodule.zero_mem _) 
    exact (congrArg (fun f : E × F →L[ℝ] E => f (0, y)) hCA).trans (map_zero C).symm
  have heab : (C (H (a, b)), b) ∈ e.target := by simpa only [he, T] using e.map_source ha
  obtain ⟨U₁, hU₁, V₁, hV₁, hprod⟩ := mem_nhds_prod_iff.mp (e.open_target.mem_nhds heab)
  obtain ⟨r, hrp, hrb⟩ := Metric.mem_nhds_iff.mp hV₁
  let K := fun x : E => Tinv (x, b)
  have hgraph (x : E) (hx : x ∈ U₁) (y : F) (hy : y ∈ Metric.ball b r) :
      Tinv (x, y) = K x := by
    have htarget (z : F) (hz : z ∈ Metric.ball b r) : (x, z) ∈ e.target :=
      hprod ⟨hx, hrb hz⟩
    have hder (z : F) (hz : z ∈ Metric.ball b r) :
        HasFDerivAt (𝕜 := ℝ) (fun w : F => Tinv (x, w)) 0 z := by
      have hTinv := (hinvDiff (x, z) (htarget z hz)).differentiableAt.hasFDerivAt
      have hzder := hTinv.comp z ((hasFDerivAt_const x z).prodMk (hasFDerivAt_id z))
      have hzEq : (fderiv ℝ Tinv (x, z)).comp
          ((0 : F →L[ℝ] E).prod (ContinuousLinearMap.id ℝ F)) = 0 := by
        ext u
        exact hVertical (x, z) (htarget z hz) u
      rwa [hzEq] at hzder
    refine (convex_ball b r).is_const_of_fderivWithin_eq_zero
      (fun z hz => (hder z hz).differentiableAt.differentiableWithinAt) (fun z hz => ?_)
      hy (Metric.mem_ball_self hrp)
    exact (hder z hz).hasFDerivWithinAt.fderivWithin (Metric.isOpen_ball.uniqueDiffWithinAt hz)
  have hNear : ∀ᶠ z in 𝓝 (a, b), H z = K (C (H z)) := by
    have ht := (hT.contDiffAt (hU.mem_nhds hab)).continuousAt
    filter_upwards [e.open_source.eventually_mem ha, ht.eventually
      ((mem_nhds_prod_iff.mpr ⟨U₁, hU₁, Metric.ball b r, Metric.ball_mem_nhds b hrp, Subset.rfl⟩) :
        U₁ ×ˢ Metric.ball b r ∈ 𝓝 (T (a, b)))] with z hz hz'
    have hE : e z = T z := he z
    have heq : e.symm (T z) = z := hE ▸ e.left_inv hz
    change (T z).1 ∈ U₁ ∧ (T z).2 ∈ Metric.ball b r at hz'
    have hG := hgraph _ hz'.1 _ hz'.2
    change H (e.symm (T z)) = K (C (H z)) at hG
    rwa [heq] at hG
  have ha' : ContinuousAt (fun x : E => (x, b)) a := continuousAt_id.prodMk continuousAt_const
  have hb' : ContinuousAt (fun y : F => (a, y)) b := continuousAt_const.prodMk continuousAt_id
  exact ⟨K, ha'.eventually hNear, hb'.eventually hNear⟩

private theorem common_graph_chart {U : Set (E × F)} (hU : IsOpen U)
    (H : E × F → G) (hH : ContDiffOn ℝ (⊤ : ℕ∞) H U)
    (a : E) (b : F) (hab : (a, b) ∈ U)
    (hr : ∀ z ∈ U, Module.finrank ℝ (LinearMap.range (fderiv ℝ H z).toLinearMap) ≤
      Module.finrank ℝ E)
    (hinj₁ : Function.Injective (fderiv ℝ (fun x => H (x, b)) a))
    (hinj₂ : Function.Injective (fderiv ℝ (fun y => H (a, y)) b))
    (hdim : Module.finrank ℝ F = Module.finrank ℝ E)
    (N₁ : Set E) (N₂ : Set F) (hn₁ : N₁ ∈ 𝓝 a) (hn₂ : N₂ ∈ 𝓝 b) :
    ∃ h : OpenPartialHomeomorph E F,
      h.source ⊆ N₁ ∧ h.target ⊆ N₂ ∧ a ∈ h.source ∧ h a = b ∧
      ContDiffOn ℝ (⊤ : ℕ∞) h h.source ∧ ContDiffOn ℝ (⊤ : ℕ∞) h.symm h.target ∧
      ∀ x ∈ h.source, H (x, b) = H (a, h x) := by
  let A := fderiv ℝ H (a, b)
  let u := fun x : E => H (x, b)
  let v := fun y : F => H (a, y)
  have hA := ((hH.contDiffAt (hU.mem_nhds hab)).differentiableAt (by simp)).hasFDerivAt
  have hu : fderiv ℝ u a = A.comp (ContinuousLinearMap.inl ℝ E F) :=
    (hA.comp a ((hasFDerivAt_id a).prodMk (hasFDerivAt_const b a))).fderiv
  have hv : fderiv ℝ v b = A.comp (ContinuousLinearMap.inr ℝ E F) :=
    (hA.comp b ((hasFDerivAt_const a b).prodMk (hasFDerivAt_id b))).fderiv
  let C := (fderiv ℝ u a).toLinearMap.leftInverse.toContinuousLinearMap
  have hLeft (z : E) : C (A (z, 0)) = z := by
    have h : C ((fderiv ℝ u a) z) = z :=
      LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr hinj₁) z
    rw [hu] at h
    exact h
  have hCA : Function.Surjective (C.comp A) := fun x => ⟨(x, 0), hLeft x⟩
  have hC := projection_injective_on_range A C (hr _ hab) hCA
  obtain ⟨K, hKu, hKv⟩ := projected_graph hU H hH a b hab hr C hLeft
  let u' := C ∘ u
  let v' := C ∘ v
  have hpre₁ : Continuous (fun x : E => (x, b)) := continuous_id.prodMk continuous_const
  have hpre₂ : Continuous (fun y : F => (a, y)) := continuous_const.prodMk continuous_id
  have hDom₁ := hpre₁.continuousAt (x := a) (hU.mem_nhds hab)
  have hDom₂ := hpre₂.continuousAt (x := b) (hU.mem_nhds hab)
  obtain ⟨V₁, hV₁sub, hV₁, ha⟩ := mem_nhds_iff.mp (inter_mem (inter_mem hn₁ hDom₁) hKu)
  obtain ⟨V₂, hV₂sub, hV₂, hb⟩ := mem_nhds_iff.mp (inter_mem (inter_mem hn₂ hDom₂) hKv)
  have hu'Sm : ContDiffOn ℝ (⊤ : ℕ∞) u' V₁ :=
    C.contDiff.comp_contDiffOn
      (hH.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ hx => (hV₁sub hx).1.2))
  have hv'Sm : ContDiffOn ℝ (⊤ : ℕ∞) v' V₂ :=
    C.contDiff.comp_contDiffOn
      (hH.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hx => (hV₂sub hx).1.2))
  have hu'D : HasFDerivAt u' (ContinuousLinearEquiv.refl ℝ E).toContinuousLinearMap a := by
    have h := C.hasFDerivAt.comp a (hA.comp a ((hasFDerivAt_id a).prodMk (hasFDerivAt_const b a)))
    have heq : C.comp (A.comp (ContinuousLinearMap.inl ℝ E F)) = ContinuousLinearMap.id ℝ E :=
      ContinuousLinearMap.ext hLeft
    change HasFDerivAt u' (C.comp (A.comp (ContinuousLinearMap.inl ℝ E F))) a at h
    rw [heq] at h
    exact h
  let B := C.comp (A.comp (ContinuousLinearMap.inr ℝ E F))
  have hBi : Function.Injective B := by
    intro x y hxy
    apply hinj₂
    rw [hv]
    exact hC ⟨(0, x), rfl⟩ ⟨(0, y), rfl⟩ hxy
  let Biso := (LinearEquiv.ofInjectiveOfFinrankEq B.toLinearMap hBi hdim).toContinuousLinearEquiv
  have hv'D : HasFDerivAt v' Biso.toContinuousLinearMap b := by
    have h := C.hasFDerivAt.comp b (hA.comp b ((hasFDerivAt_const a b).prodMk (hasFDerivAt_id b)))
    have heq : Biso.toContinuousLinearMap = B := by
      apply ContinuousLinearMap.ext
      intro z
      change ((LinearEquiv.ofInjectiveOfFinrankEq B.toLinearMap hBi hdim).toLinearMap) z = B z
      rw [LinearEquiv.coe_ofInjectiveOfFinrankEq]
      rfl
    rw [heq]
    change HasFDerivAt v' (C.comp (A.comp (ContinuousLinearMap.inr ℝ E F))) b at h
    exact h
  obtain ⟨e₁, he₁, hea, he₁sub, he₁s, he₁i⟩ :=
    D04.ConstantRank.exists_inverse_chart (⊤ : ℕ∞) (by simp) V₁ hV₁ u' hu'Sm a ha _ hu'D
  obtain ⟨e₂, he₂, heb, he₂sub, he₂s, he₂i⟩ :=
    D04.ConstantRank.exists_inverse_chart (⊤ : ℕ∞) (by simp) V₂ hV₂ v' hv'Sm b hb _ hv'D
  let h := e₁.trans e₂.symm
  have hEq : e₁ a = e₂ b := by rw [he₁, he₂]; rfl
  have hsource (x : E) (hx : x ∈ h.source) : x ∈ e₁.source ∧ e₁ x ∈ e₂.target := hx
  have htarget (y : F) (hy : y ∈ h.target) : y ∈ e₂.source ∧ e₂ y ∈ e₁.target := hy
  refine ⟨h, fun x hx => (hV₁sub (he₁sub (hsource x hx).1)).1.1,
    fun y hy => (hV₂sub (he₂sub (htarget y hy).1)).1.1,
    ?_, ?_, ?_, ?_, ?_⟩
  · change a ∈ e₁.source ∧ e₁ a ∈ e₂.target
    exact ⟨hea, hEq.symm ▸ e₂.map_source heb⟩
  · change e₂.symm (e₁ a) = b
    rw [hEq, e₂.left_inv heb]
  · exact he₂i.comp (he₁s.mono (fun x hx => (hsource x hx).1)) (fun x hx => (hsource x hx).2)
  · exact he₁i.comp (he₂s.mono (fun y hy => (htarget y hy).1)) (fun y hy => (htarget y hy).2)
  · intro x hx
    have h₁ := (hV₁sub (he₁sub (hsource x hx).1)).2
    have h₂ := (hV₂sub (he₂sub (htarget (h x) (h.map_source hx)).1)).2
    have hmatch : e₂ (h x) = e₁ x := e₂.right_inv (hsource x hx).2
    rw [he₂, he₁] at hmatch
    exact h₁.trans ((congrArg K hmatch.symm).trans h₂.symm)

end ConstantRankGraph

section TangentParameters

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def TangentParametersAt (X : ι → LocalField S) (f : E → P) (x : E) : Prop :=
  ContinuousAt f x ∧ ∀ e : ModelChart n .euclidean P, e ∈ S.smoothStructure.val →
    f x ∈ e.source →
      ContDiffAt ℝ (⊤ : ℕ∞) (fun y => (e (f y)).val) x ∧
      ∀ C : TangentSpace S (f x) ≃ₗ[ℝ] Euclidean n, IsChartCoordinates S (f x) e C →
        LinearMap.range (fderiv ℝ (fun y => (e (f y)).val) x).toLinearMap ≤
          Submodule.map C.toLinearMap (distribution X (f x))

private theorem constant_tangentParametersAt (X : ι → LocalField S) (q : P) (x : E) :
    TangentParametersAt X (fun _ => q) x := by
  refine ⟨continuousAt_const, fun e _ _ => ⟨contDiffAt_const, fun C _ => ?_⟩⟩
  have h : HasFDerivAt (𝕜 := ℝ) (fun _ : E => (e q).val) 0 x := hasFDerivAt_const _ x
  rw [h.fderiv, ContinuousLinearMap.toLinearMap_zero, LinearMap.range_zero]
  exact bot_le

private theorem TangentParametersAt.timed (X : ι → LocalField S) (indices : List ι)
    {p : E → P} {x : E} (hp : TangentParametersAt X p x)
    (t : E → (Fin indices.length → ℝ)) (ht : ContDiffAt ℝ (⊤ : ℕ∞) t x)
    (hx : admissible X (timedWord indices (t x)) (p x)) :
    TangentParametersAt X (fun y => endpoint X (timedWord indices (t y)) (p y)) x := by
  have hs := endpoint_smooth_parameters X indices hp.1 (fun e he hpe => (hp.2 e he hpe).1) t ht hx
  have hTan := endpoint_parameters_tangent X indices hp.1
    (fun e he hpe => (hp.2 e he hpe).1) (fun e he hpe => (hp.2 e he hpe).2) t ht hx
  exact ⟨hs.1, fun e he hp => ⟨hs.2 e he hp, hTan e he hp⟩⟩

private theorem TangentParametersAt.fixed (X : ι → LocalField S) (w : Word ι)
    {p : E → P} {x : E} (hp : TangentParametersAt X p x) (hx : admissible X w (p x)) :
    TangentParametersAt X (fun y => endpoint X w (p y)) x := by
  let I := w.map Prod.fst
  let t : Fin I.length → ℝ := fun j => (w.get (Fin.cast (List.length_map _) j)).2
  have hw : timedWord I t = w := by
    change List.ofFn (fun j => (I.get j, t j)) = w
    have hget (j : Fin I.length) : (I.get j, t j) =
        w.get (Fin.cast (List.length_map _) j) := by
      simp [I, t, List.get_eq_getElem]
    simp_rw [hget]
    rw [List.ofFn_congr (List.length_map _)]
    exact List.ofFn_get w
  simpa only [hw] using hp.timed X I (fun _ => t) contDiffAt_const (hw.symm ▸ hx)

private theorem plaque_param_tangent (X : ι → LocalField S) {q : P} {k : ℕ}
    (A : Plaque X q k) {f : E → Euclidean k} {x : E} (hf : ContDiffAt ℝ (⊤ : ℕ∞) f x)
    (hx : f x ∈ A.domain) :
    TangentParametersAt X (fun y => A.param X (f y)) x :=
  (constant_tangentParametersAt X q x).timed X A.indexWord (A.times ∘ f)
    ((A.smooth_times.contDiffAt (A.isOpen_domain.mem_nhds hx)).comp x hf)
    (A.isAdmissible _ hx)

private theorem plaque_chart_injective_derivative (X : ι → LocalField S)
    {q : P} {k : ℕ} (A : Plaque X q k) {t : Euclidean k} (ht : t ∈ A.domain)
    (d : ModelChart n .euclidean P) (hd : d ∈ S.smoothStructure.val)
    (hdt : A.param X t ∈ d.source) :
    Function.Injective (fderiv ℝ (fun y => (d (A.param X y)).val) t) := by
  have hA := plaque_param_tangent X A (f := id) contDiff_id.contDiffAt ht
  let z := A.param X t
  let hId := SmoothManifolds.manifoldContDiff_id (⊤ : ℕ∞) _
    S.smoothStructure.property.1 z
  obtain ⟨V, hV, hzV, g, hg, heq⟩ := hId.2 d hd A.chart A.chart_mem hdt (A.mapsTo_chart t ht)
  have hf := (hA.2 d hd hdt).1.differentiableAt (by simp)
  have hdf := (hg.contDiffAt (hV.mem_nhds hzV)).differentiableAt (by simp)
  have hder := (hdf.hasFDerivAt.comp t hf.hasFDerivAt).congr_of_eventuallyEq
    (heq.comp_tendsto hA.1).symm
  obtain ⟨_, _, hi, _⟩ := A.tangent_image t ht
  have hEq : fderiv ℝ (fun y => (A.chart (A.param X y)).val) t = _ := hder.fderiv
  exact fun x y hxy => hi (show fderiv ℝ (fun y => (A.chart (A.param X y)).val) t x =
      fderiv ℝ (fun y => (A.chart (A.param X y)).val) t y by
        rw [hEq]
        exact congrArg (fderiv ℝ g (d z).val) hxy)

end TangentParameters

private theorem plaque_rank (X : ι → LocalField S) {p : P} {k : ℕ}
    (A : Plaque X p k) (s : Euclidean k) (hs : s ∈ A.domain) :
    Module.finrank ℝ (distribution X (A.param X s)) = Module.finrank ℝ (Euclidean k) := by
  obtain ⟨C, _, hInj, hRan⟩ := A.tangent_image s hs
  exact (C.finrank_map_eq _).symm.trans
    ((congrArg (fun R : Submodule ℝ (Euclidean n) => Module.finrank ℝ R) hRan).symm.trans
      (LinearMap.finrank_range_of_inj hInj))

/-- At an intersection, a joint endpoint family has rank bounded by the orbit
rank. Its two slices are the two plaques. A projection onto the tangent
coordinates gives a shared graph germ and smooth changes of parameters. -/
theorem plaque_common_germ : PlaqueCommonGerm.{u,v} := by
  intro n P _ S ι _ X p q k l A B s t hs ht hst
  let w := timedWord B.indexWord (B.times t)
  have hw : admissible X w q := B.isAdmissible t ht
  obtain ⟨hInv, hBack⟩ := reverse_endpoint X w hw
  change admissible X (inverseWord w) (B.param X t) at hInv
  change endpoint X (inverseWord w) (B.param X t) = q at hBack
  let pre : Euclidean k → P := fun a => endpoint X (inverseWord w) (A.param X a)
  have hpre : pre s = q := by
    change endpoint X (inverseWord w) (A.param X s) = q
    rw [hst, hBack]
  have hcontA : ContinuousAt (A.param X) s :=
    (plaque_param_tangent X A (f := id) contDiff_id.contDiffAt hs).1
  have hInvA : admissible X (inverseWord w) (A.param X s) := hst.symm ▸ hInv
  have hInvNear : ∀ᶠ a in 𝓝 s, admissible X (inverseWord w) (A.param X a) :=
    hcontA.eventually ((admissible_isOpen X (inverseWord w)).eventually_mem hInvA)
  have hcontPre : ContinuousAt pre s :=
    (TangentParametersAt.fixed X (inverseWord w)
      (plaque_param_tangent X A (f := id) contDiff_id.contDiffAt hs) hInvA).1
  let F : Euclidean k × Euclidean l → P := fun z =>
    endpoint X (timedWord B.indexWord (B.times z.2)) (pre z.1)
  let d := A.chart
  let H : Euclidean k × Euclidean l → Euclidean n := fun z => (d (F z)).val
  have hFs (b : Euclidean l) : F (s, b) = B.param X b := by
    change endpoint X (timedWord B.indexWord (B.times b)) (pre s) = _
    rw [hpre]
    rfl
  have hFt (a : Euclidean k) (ha : admissible X (inverseWord w) (A.param X a)) :
      F (a, t) = A.param X a := by
    simpa only [F, pre, w, inverseWord_inverseWord] using
      (reverse_endpoint X (inverseWord w) ha).2
  have hdom : ∀ᶠ z : Euclidean k × Euclidean l in 𝓝 (s, t),
      admissible X (timedWord B.indexWord (B.times z.2)) (pre z.1) := by
    have hbSm := B.smooth_times.contDiffAt (B.isOpen_domain.mem_nhds ht)
    have hsnd : ContinuousAt (Prod.snd : Euclidean k × Euclidean l → Euclidean l) (s, t) :=
      continuous_snd.continuousAt
    have hfst : ContinuousAt (Prod.fst : Euclidean k × Euclidean l → Euclidean k) (s, t) :=
      continuous_fst.continuousAt
    have hbCont := hbSm.continuousAt.comp hsnd
    have hpCont := hcontPre.comp hfst
    have hpair : ContinuousAt (fun z : Euclidean k × Euclidean l => (B.times z.2, pre z.1)) (s, t) :=
      hbCont.prodMk hpCont
    have hz : admissible X (timedWord B.indexWord (B.times t)) (pre s) := hpre.symm ▸ hw
    exact hpair.eventually ((timedEndpoint_continuous X B.indexWord).1.eventually_mem hz)
  have hPar (z : Euclidean k × Euclidean l) (ha : z.1 ∈ A.domain)
      (hb : z.2 ∈ B.domain) (hi : admissible X (inverseWord w) (A.param X z.1))
      (hf : admissible X (timedWord B.indexWord (B.times z.2)) (pre z.1)) :
      TangentParametersAt X F z := by
    have hp := plaque_param_tangent X A (f := Prod.fst) contDiff_fst.contDiffAt ha
    have hp' := hp.fixed X (inverseWord w) hi
    have htime := (B.smooth_times.contDiffAt (B.isOpen_domain.mem_nhds hb)).comp z contDiff_snd.contDiffAt
    exact hp'.timed X B.indexWord (B.times ∘ Prod.snd) htime hf
  have hChart : ∀ᶠ z in 𝓝 (s, t), F z ∈ d.source :=
    (hPar (s, t) hs ht hInvA hdom.self_of_nhds).1.eventually
      (d.open_source.eventually_mem ((hFs t).symm ▸ hst ▸ A.mapsTo_chart s hs))
  have hAllowed : ∀ᶠ z : Euclidean k × Euclidean l in 𝓝 (s, t),
      z.1 ∈ A.domain ∧ z.2 ∈ B.domain ∧
        admissible X (inverseWord w) (A.param X z.1) ∧
        admissible X (timedWord B.indexWord (B.times z.2)) (pre z.1) ∧ F z ∈ d.source := by
    filter_upwards [(continuous_fst.continuousAt (x := (s,t))).eventually
      (A.isOpen_domain.eventually_mem hs), (continuous_snd.continuousAt (x := (s,t))).eventually
        (B.isOpen_domain.eventually_mem ht),
        (continuous_fst.continuousAt (x := (s,t))).eventually hInvNear, hdom, hChart] with z ha hb hi hf hd
    exact ⟨ha, hb, hi, hf, hd⟩
  obtain ⟨U, hUsub, hU, hstU⟩ := mem_nhds_iff.mp hAllowed
  have hRankA := plaque_rank X A s hs
  have hRankB := plaque_rank X B t ht
  have hdim := hRankB.symm.trans ((congrArg
    (fun z => Module.finrank ℝ (distribution X z)) hst).symm.trans hRankA)
  have hRankP : Module.finrank ℝ (distribution X p) = Module.finrank ℝ (Euclidean k) :=
    (orbit_rank_constant X ⟨timedWord A.indexWord (A.times s), A.isAdmissible s hs, rfl⟩).trans hRankA
  have hH (z : Euclidean k × Euclidean l) (hz : z ∈ U) :
      ContDiffAt ℝ (⊤ : ℕ∞) H z ∧
        Module.finrank ℝ (LinearMap.range (fderiv ℝ H z).toLinearMap) ≤ Module.finrank ℝ (Euclidean k) := by
    obtain ⟨ha, hb, hi, hf, hchart⟩ := hUsub hz
    have hParz := hPar z ha hb hi hf
    obtain ⟨_, _, C, hc₁, hc₂, _, _⟩ :=
      SmoothManifolds.coordinate_tangent_model S (F z) d A.chart_mem hchart
    have hAct := hParz.2 d A.chart_mem hchart
    have hreach : F z ∈ orbit X p := by
      let wA := timedWord A.indexWord (A.times z.1)
      let wB := timedWord B.indexWord (B.times z.2)
      refine ⟨(wA ++ inverseWord w) ++ wB, ?_, ?_⟩
      · change admissible X ((wA ++ inverseWord w) ++ wB) p
        rw [admissible_append, admissible_append, endpoint_append]
        exact ⟨⟨A.isAdmissible _ ha, hi⟩, hf⟩
      · change endpoint X ((wA ++ inverseWord w) ++ wB) p = F z
        rw [endpoint_append, endpoint_append]
        rfl
    have hLe := Submodule.finrank_mono (hAct.2 C ⟨_, hc₁, hc₂⟩)
    refine ⟨hAct.1, ?_⟩
    rwa [LinearEquiv.finrank_map_eq, ← orbit_rank_constant X hreach, hRankP] at hLe
  have hSlice₁ : (fun a => H (a, t)) =ᶠ[𝓝 s] (fun a => (d (A.param X a)).val) :=
    hInvNear.mono (fun a ha => congrArg (fun x : P => (d x).val) (hFt a ha))
  have hD₁ : Function.Injective (fderiv ℝ (fun a => H (a, t)) s) := by
    rw [hSlice₁.fderiv_eq]
    exact plaque_chart_injective_derivative X A hs d A.chart_mem (A.mapsTo_chart s hs)
  have hBt : B.param X t ∈ d.source := hst ▸ A.mapsTo_chart s hs
  have hD₂ : Function.Injective (fderiv ℝ (fun b => H (s, b)) t) := by
    have hslice : (fun b => H (s, b)) = fun b => (d (B.param X b)).val :=
      funext (fun b => congrArg (fun x : P => (d x).val) (hFs b))
    rw [hslice]
    exact plaque_chart_injective_derivative X B ht d A.chart_mem hBt
  have hcontB := (plaque_param_tangent X B (f := id) contDiff_id.contDiffAt ht).1
  have hN₁ : {a | a ∈ A.domain ∧ admissible X (inverseWord w) (A.param X a)} ∈ 𝓝 s :=
    (A.isOpen_domain.eventually_mem hs).and hInvNear
  have hN₂ : {b | b ∈ B.domain ∧ B.param X b ∈ d.source} ∈ 𝓝 t :=
    (B.isOpen_domain.eventually_mem ht).and (hcontB.eventually (d.open_source.eventually_mem hBt))
  obtain ⟨h, hsrc, htgt, hsh, hst', hhs, hhis, heq⟩ :=
    common_graph_chart hU H (fun z hz => (hH z hz).1.contDiffWithinAt) s t hstU
      (fun z hz => (hH z hz).2) hD₁ hD₂ hdim _ _ hN₁ hN₂
  refine ⟨h, fun a ha => (hsrc ha).1, fun b hb => (htgt hb).1, hsh, hst', hhs, hhis, ?_⟩
  intro a ha
  have hsides := heq a ha
  change (d (F (a, t))).val = (d (F (s, h a))).val at hsides
  rw [hFt a (hsrc ha).2, hFs] at hsides
  exact d.injOn (A.mapsTo_chart a (hsrc ha).1)
    (htgt (h.map_source ha)).2 (Subtype.ext hsides)

end Geo0702.Holonomy.OrbitPlaques
