import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.PerimeterStationarity
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.SmoothSupportSides
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C02_AREA
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.MinimalLink
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.SmoothSupportSides
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.PerimeterStationarity
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.MassRatioData
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.GrassmannPush
import Mathlib.Tactic.FieldSimp

noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace ContDiff Topology ENNReal
namespace A056.MinimalLink
open SmoothLink
variable {m : ℕ} {C : Varifold (univ : Set (E (m+1))) m}

theorem homogeneous (hc : C.IsCone) {r : ℝ} (hr : 0 < r) :
    blowUp m C.ambientWeight 0 r = C.ambientWeight := by
  rw [← C.rescale_weight 0 r hr]
  unfold Varifold.ambientWeight Varifold.weight
  rw [Measure.map_map measurable_subtype_coe measurable_fst, ← hc r hr]
  unfold Varifold.ambientRescale
  rw [Measure.map_map (measurable_subtype_coe.comp measurable_fst)
    (by exact (measurable_subtype_coe.comp measurable_fst |>.subtype_mk).prodMk measurable_snd)]
  rfl

abbrev carrier (C : Varifold (univ : Set (E (m+1))) m) := Subtype.val '' C.M
abbrev link (C : Varifold (univ : Set (E (m+1))) m) := carrier C ∩ Metric.sphere 0 1

theorem compact_link (C : Varifold (univ : Set (E (m+1))) m) : IsCompact (link C) :=
  (isCompact_sphere _ _).inter_left
    (isClosed_univ.isClosedEmbedding_subtypeVal.isClosedMap _ Measure.isClosed_support)

theorem carrier_eq : carrier C = C.ambientWeight.support := by
  ext x
  let i : E (m+1) → (univ : Set (E (m+1))) := fun y => ⟨y, trivial⟩
  have hi : Continuous i := continuous_id.subtype_mk _
  unfold carrier Varifold.M
  rw [Measure.support_eq_forall_isOpen, Measure.support_eq_forall_isOpen]
  constructor
  · rintro ⟨y, hy, rfl⟩ U hu ho
    rw [Varifold.ambientWeight, Measure.map_apply measurable_subtype_coe ho.measurableSet]
    exact hy _ hu (ho.preimage continuous_subtype_val)
  · intro h
    refine ⟨i x, ?_, rfl⟩
    intro U hu ho
    have hp := h (i ⁻¹' U) hu (ho.preimage hi)
    rw [Varifold.ambientWeight, Measure.map_apply measurable_subtype_coe (ho.preimage hi).measurableSet] at hp
    exact hp

theorem ray (hc : C.IsCone) {x} (hx : x ∈ carrier C) {r : ℝ} (hr : 0 < r) :
    r • x ∈ carrier C := by
  rw [carrier_eq] at hx ⊢
  rw [← homogeneous hc (inv_pos.mpr hr), Measure.support_eq_forall_isOpen]
  intro U hu ho
  have hη : Continuous (η (0 : E (m+1)) r⁻¹) := by unfold η; fun_prop
  rw [blowUp, Measure.smul_apply, smul_eq_mul, Measure.map_apply hη.measurable ho.measurableSet]
  refine ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (ENNReal.pow_ne_top (ENNReal.ofReal_ne_top) )) ((Measure.mem_support_iff_forall _).mp hx _
    ((ho.preimage hη).mem_nhds ?_)).ne'
  simpa [η] using hu

theorem punctured (hc : C.IsCone) : regularCone (link C) = carrier C \ {0} := by
  ext y
  constructor
  · rintro ⟨r,hr,x,hx,rfl⟩
    have e : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx.2
    exact ⟨ray hc hx.1 hr, smul_ne_zero hr.ne' (norm_pos_iff.mp (by rw [e]; norm_num))⟩
  · rintro ⟨hy,hn⟩
    have h := norm_pos_iff.mpr (show y ≠ 0 from hn)
    refine ⟨‖y‖,h,‖y‖⁻¹ • y,⟨ray hc hy (inv_pos.mpr h),?_⟩,(smul_inv_smul₀ h.ne' y).symm⟩
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ h.ne']

theorem noVertexMass (hc : C.IsCone) (hm : 2 ≤ m) : C.ambientWeight {0} = 0 := by
  have : IsLocallyFiniteMeasure C.weight := (GrassmannPush.weight_radon C).2.1
  have hf : C.ambientWeight {0} ≠ ⊤ := by
    rw [Varifold.ambientWeight, Measure.map_apply measurable_subtype_coe (measurableSet_singleton _)]
    have e : (Subtype.val : ↥(univ : Set (E (m+1))) → E (m+1)) ⁻¹' {0} = {⟨0,trivial⟩} := by ext; simp [Subtype.ext_iff]
    rw [e]
    exact (isCompact_singleton.measure_lt_top (μ := C.weight)).ne
  have hη : Continuous (η (0 : E (m+1)) 2) := by unfold η; fun_prop
  have he := congrArg (fun μ : Measure (E (m+1)) => μ {0}) (homogeneous hc (by norm_num : (0:ℝ) < 2))
  have hp : η (0 : E (m+1)) 2 ⁻¹' {0} = {0} := by ext; simp [η]
  dsimp only [blowUp] at he
  rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply hη.measurable (measurableSet_singleton _), hp] at he
  by_contra hn
  have h := congrArg ENNReal.toReal he
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by norm_num)] at h
  have heq := mul_right_cancel₀ (ENNReal.toReal_pos hn hf).ne' (h.trans (one_mul _).symm)
  exact (inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by norm_num : (1:ℝ) < 2) (by omega : m ≠ 0))).ne heq


theorem nonempty_link (hc : C.IsCone) (hm : 2 ≤ m) (hn : C.val ≠ 0) :
    (link C).Nonempty := by
  have h : C.ambientWeight ≠ 0 := by
    unfold Varifold.ambientWeight Varifold.weight
    rwa [Ne,Measure.map_eq_zero_iff measurable_subtype_coe.aemeasurable,
      Measure.map_eq_zero_iff measurable_fst.aemeasurable]
  have hp : 0 < C.ambientWeight ({0}ᶜ) := by
    by_contra! he
    apply h
    apply Measure.measure_univ_eq_zero.mp
    refine (congrArg (fun A => C.ambientWeight A) (union_compl_self ({0} : Set (E (m+1)))).symm).trans ?_
    exact le_zero_iff.mp ((measure_union_le _ _).trans (by rw [noVertexMass hc hm, zero_add]; exact he))
  obtain ⟨x,hx,hs⟩ := Measure.nonempty_inter_support_of_pos hp
  rw [← carrier_eq] at hs
  have hh : x ∈ regularCone (link C) := (punctured hc).symm ▸ (show x ∈ carrier C \ {0} from ⟨hs,hx⟩)
  obtain ⟨_,_,y,hy,_⟩ := hh
  exact ⟨y,hy⟩

theorem radial_tangent (hc : C.IsCone) {x} (hx : x ∈ carrier C)
    {g : E (m+1) → ℝ} (hg : DifferentiableAt ℝ g x)
    (hz : ∀ᶠ y in 𝓝 x, y ∈ carrier C → g y = 0) :
    ⟪_root_.gradient g x, x⟫_ℝ = 0 := by
  rw [inner_gradient_left]
  have hd : HasDerivAt (fun r : ℝ => r • x) x 1 := by
    simpa using (hasDerivAt_id' (1:ℝ)).smul_const x
  have hg' : DifferentiableAt ℝ g ((fun r : ℝ => r • x) 1) := by simpa using hg
  have he : g ∘ (fun r : ℝ => r • x) =ᶠ[𝓝 1] fun _ => 0 := by
    have ht : Tendsto (fun r : ℝ => r • x) (𝓝 1) (𝓝 x) := by
      simpa using hd.continuousAt.tendsto
    filter_upwards [ht.eventually hz, lt_mem_nhds zero_lt_one] with r h hr
    exact h (ray hc hx hr)
  have h := (hg'.hasFDerivAt.comp_hasDerivAt _ hd).unique
    ((hasDerivAt_const (1:ℝ) (0:ℝ)).congr_of_eventuallyEq he)
  simpa using h

def NormalPlanes (C : Varifold (univ : Set (E (m+1))) m)
    (n : ↥(univ : Set (E (m+1))) → E (m+1)) : Prop :=
  ∃ L : ↥(univ : Set (E (m+1))) → G (m+1) m, AEMeasurable L C.weight ∧
    (∀ᵐ y ∂C.weight, ∀ v, (L y).val v = v - ⟪n y,v⟫_ℝ • n y) ∧
    C.val = C.weight.map (fun y => (y,L y))

theorem oriented (sides : smoothSupportSidesSpec) {s : Set (E (m+1))}
    (hmin : GloballyMinimizesPerimeter s) (hb : C.IsUnitBoundary s) (hc : C.IsCone)
    (hsm : ∀ y ∈ C.M, y.val ≠ 0 → IsSmoothSupportPoint m C.weight y) :
    ∃ n, IsOutwardPolar s C.weight n ∧ NormalPlanes C n ∧
      Smooth (regularCone (link C)) (reducedNormal C.weight n) ∧
      ∀ y ∈ regularCone (link C), y ∈ reducedBoundary C.weight n ∧
        ‖reducedNormal C.weight n y‖ = 1 ∧ ⟪reducedNormal C.weight n y, y⟫_ℝ = 0 := by
  obtain ⟨_,n,L,hn,hmL,haL,heL⟩ := hb
  rw [punctured hc]
  refine ⟨n,hn,⟨L,hmL,haL,heL⟩,?_⟩
  suffices ∀ y ∈ carrier C \ {0}, (∃ g, ContDiffAt ℝ ∞ g y ∧
      reducedNormal C.weight n =ᶠ[𝓝[carrier C \ {0}] y] g) ∧
      y ∈ reducedBoundary C.weight n ∧ ‖reducedNormal C.weight n y‖ = 1 ∧
        ⟪reducedNormal C.weight n y, y⟫_ℝ = 0 from
    ⟨fun y hy => (this y hy).1, fun y hy => (this y hy).2⟩
  rintro _ ⟨⟨y,hy,rfl⟩,hne⟩
  obtain ⟨W,g,N,ho,hw,_,hg,_,_,_,hN,H,_⟩ :=
    sides isOpen_univ hmin.2.1 hn y (hsm y hy hne)
  have hmem : y.val ∈ carrier C := ⟨y,hy,rfl⟩
  obtain ⟨hgn,hNg,hz,hnr⟩ := H y.val hw
  obtain ⟨hred,he⟩ := hnr (hz.mp hmem)
  refine ⟨⟨N,hN.contDiffAt (ho.mem_nhds hw),?_⟩,hred,?_⟩
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hw), self_mem_nhdsWithin] with z hz' h
    exact ((H z hz').2.2.2 ((H z hz').2.2.1.mp h.1)).2
  · have ht := radial_tangent hc hmem ((hg.contDiffAt (ho.mem_nhds hw)).differentiableAt (by simp))
      (by filter_upwards [ho.mem_nhds hw] with z hw'; exact (H z hw').2.2.1.mp)
    rw [he,hNg,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hgn),
      real_inner_smul_left,ht,mul_zero]
    exact ⟨rfl,rfl⟩

variable {S : Set (E (m+1))} {T P : E (m+1) → Submodule ℝ (E (m+1))}
    {ν : E (m+1) → E (m+1)} {x : E (m+1)} {r : ℝ}

theorem splitMetric (hx : ‖x‖ = 1) (hT : ∀ v ∈ T x, ⟪x,v⟫_ℝ = 0)
    (hP : ∀ (a : ℝ) (v : E (m+1)), v ∈ T x → a • x + r • v ∈ P (r • x))
    (a b : ℝ) (v w : E (m+1)) (hv : v ∈ T x) (hw : w ∈ T x) :
    coneMetric P (r • x) (a • x + r • v) (b • x + r • w) =
      a*b + r^2 * SmoothLink.metric T x v w := by
  unfold coneMetric SmoothLink.metric project
  rw [Submodule.starProjection_eq_self_iff.mpr (hP a v hv),
    Submodule.starProjection_eq_self_iff.mpr (hP b w hw),
    Submodule.starProjection_eq_self_iff.mpr hv, Submodule.starProjection_eq_self_iff.mpr hw]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hx, hT w hw, (show ⟪v,x⟫_ℝ = 0 by rw [real_inner_comm, hT v hv])]
  ring

theorem smoothDeriv (h : Smooth S ν) (hx : x ∈ S) :
    HasFDerivWithinAt ν (fderivWithin ℝ ν S x) S x := by
  obtain ⟨g,hg,he⟩ := h x hx
  exact ((hg.differentiableAt (by simp)).differentiableWithinAt.congr_of_eventuallyEq_of_mem
    he hx).hasFDerivWithinAt

theorem radialShape (hs : Smooth (regularCone S) ν)
    (hn : ∀ t : ℝ, 0 < t → ν (t • x) = ν x)
    (hx : x ∈ S) (hr : 0 < r) (hp : x ∈ P (r • x)) :
    coneShape S P ν (r • x) x = 0 := by
  have hd : HasDerivAt (fun t : ℝ => t • x) x r := by
    simpa using (hasDerivAt_id' r).smul_const x
  have hm : ∀ᶠ t : ℝ in 𝓝 r, t • x ∈ regularCone S := by
    filter_upwards [lt_mem_nhds hr] with t ht
    exact ⟨t,ht,x,hx,rfl⟩
  have h := (smoothDeriv hs ⟨r,hr,x,hx,rfl⟩).comp_hasDerivAt r hd hm
  unfold coneShape shape project
  rw [Submodule.starProjection_eq_self_iff.mpr hp, neg_eq_zero]
  apply h.unique
  apply (hasDerivAt_const r (ν x)).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hr] with t ht using hn t ht

theorem angularShape (hl : IsLink S T) (hs : Smooth (regularCone S) ν)
    (hn : ∀ y ∈ S, ν (r • y) = ν y) (hx : x ∈ S) (hr : 0 < r)
    {v} (hv : v ∈ T x) (hp : v ∈ P (r • x)) :
    coneShape S P ν (r • x) v = r⁻¹ • shape S T ν x v := by
  have sub : S ⊆ regularCone S := fun y hy => ⟨1,one_pos,y,hy,(one_smul ℝ y).symm⟩
  have hS : Smooth S ν := by
    intro y hy
    obtain ⟨g,hg,he⟩ := hs y (sub hy)
    exact ⟨g,hg,he.filter_mono (nhdsWithin_mono _ sub)⟩
  obtain ⟨D,O,p,hD,_,ho,hi,_,hd,ht⟩ := hl.2.2 x hx
  have hmem : x ∈ p '' D := by rw [hi]; exact ⟨hx,ho⟩
  obtain ⟨u,hu,rfl⟩ := hmem
  rw [← (ht u hu).2] at hv
  obtain ⟨w,rfl⟩ := hv
  have hd' := ((hd.contDiffAt (hD.mem_nhds hu)).differentiableAt (by simp)).hasFDerivAt
  have hm : ∀ᶠ z in 𝓝 u, p z ∈ S := by
    filter_upwards [hD.mem_nhds hu] with z hz
    have e : p z ∈ p '' D := mem_image_of_mem p hz
    rw [hi] at e
    exact e.1
  have h₁ := (smoothDeriv hS hx).comp_hasFDerivAt u hd' hm
  have h₂ := (smoothDeriv hs ⟨r,hr,p u,hx,rfl⟩).comp_hasFDerivAt u (hd'.const_smul r)
    (hm.mono fun z hz => show r • p z ∈ regularCone S from ⟨r,hr,p z,hz,rfl⟩)
  have eq := h₂.unique (h₁.congr_of_eventuallyEq (hm.mono fun z hz => hn _ hz))
  have ev := DFunLike.congr_fun eq w
  change fderivWithin ℝ ν (regularCone S) (r • p u) (r • fderiv ℝ p u w) =
    fderivWithin ℝ ν S (p u) (fderiv ℝ p u w) at ev
  unfold coneShape shape project
  rw [Submodule.starProjection_eq_self_iff.mpr hp,
    Submodule.starProjection_eq_self_iff.mpr ((ht u hu).2 ▸
      (show fderiv ℝ p u w ∈ (fderiv ℝ p u).range from ⟨w,rfl⟩))]
  erw [← ev,
    map_smul, smul_neg, inv_smul_smul₀ hr.ne']

  rfl

theorem kernel_inclusion {g h : E (m+1) → ℝ}
    (hg : ContDiffAt ℝ ∞ g x) (hs : (fderiv ℝ g x).range = ⊤)
    (hh : DifferentiableAt ℝ h x)
    (he : ∀ᶠ y in 𝓝 x, g y = g x → h y = h x)
    {v} (hv : fderiv ℝ g x v = 0) : fderiv ℝ h x v = 0 := by
  have hd := hg.hasStrictFDerivAt (by simp)
  let L := fderiv ℝ g x
  let p := hd.implicitFunction g L hs (g x)
  have hp : HasFDerivAt p L.ker.subtypeL 0 := (hd.to_implicitFunction hs).hasFDerivAt
  have h0 : p 0 = x := hd.implicitFunction_apply_image hs
  have ht : Tendsto p (𝓝 0) (𝓝 x) := h0 ▸ hp.continuousAt.tendsto
  have hf : Tendsto (fun t : L.ker => (g x,t)) (𝓝 0) (𝓝 (g x,0)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have heq : h ∘ p =ᶠ[𝓝 0] fun _ => h x := by
    filter_upwards [ht.eventually he, hf.eventually (hd.map_implicitFunction_eq hs)] with t h1 h2
    exact h1 h2
  have hd2 : HasFDerivAt h (fderiv ℝ h x) (p 0) := by rw [h0]; exact hh.hasFDerivAt
  have eq := (hd2.comp 0 hp).unique
    ((hasFDerivAt_const (𝕜 := ℝ) (h x) (0 : L.ker)).congr_of_eventuallyEq heq)
  exact DFunLike.congr_fun eq (⟨v,hv⟩ : L.ker)


theorem normalGerm (sides : smoothSupportSidesSpec) {s : Set (E (m+1))}
    (hmin : GloballyMinimizesPerimeter s) {n} (hn : IsOutwardPolar s C.weight n)
    (hsm : ∀ y ∈ C.M, y.val ≠ 0 → IsSmoothSupportPoint m C.weight y)
    (hx : x ∈ carrier C \ {0}) :
    ∃ g : E (m+1) → ℝ, ContDiffAt ℝ ∞ g x ∧ (fderiv ℝ g x).range = ⊤ ∧
      (∀ᶠ y in 𝓝 x, y ∈ carrier C ↔ g y = g x) ∧
      (∀ v, ⟪reducedNormal C.weight n x,v⟫_ℝ = 0 ↔ fderiv ℝ g x v = 0) ∧
      ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ g z ∧ (z ∈ carrier C → ∀ v,
        ⟪reducedNormal C.weight n z,v⟫_ℝ = 0 ↔ fderiv ℝ g z v = 0) := by
  obtain ⟨⟨y,hy,rfl⟩,hne⟩ := hx
  obtain ⟨W,g,N,ho,hw,_,hg,_,_,_,_,H,_⟩ := sides isOpen_univ hmin.2.1 hn y (hsm y hy hne)
  obtain ⟨hgn,hNg,hz,hnr⟩ := H y.val hw
  have h0 := hz.mp ⟨y,hy,rfl⟩
  refine ⟨g,hg.contDiffAt (ho.mem_nhds hw),?_,?_,?_,?_⟩
  · apply LinearMap.range_eq_top.mpr
    intro t
    let v := _root_.gradient g y.val
    have h : fderiv ℝ g y.val v ≠ 0 := by
      rw [← inner_gradient_left]
      exact inner_self_ne_zero.mpr hgn
    refine ⟨(t / fderiv ℝ g y.val v) • v,?_⟩
    change fderiv ℝ g y.val _ = t
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ h]
  · filter_upwards [ho.mem_nhds hw] with z hw'
    rw [h0]
    exact (H z hw').2.2.1
  · intro v
    rw [(hnr h0).2,hNg,real_inner_smul_left,inner_gradient_left,
      mul_eq_zero, or_iff_right (inv_ne_zero (norm_ne_zero_iff.mpr hgn))]
  · filter_upwards [ho.mem_nhds hw] with z hw'
    refine ⟨hg.contDiffAt (ho.mem_nhds hw'),?_⟩
    intro hz' v
    obtain ⟨h1,h2,h3,h4⟩ := H z hw'
    rw [(h4 (h3.mp hz')).2,h2,real_inner_smul_left,inner_gradient_left,
      mul_eq_zero, or_iff_right (inv_ne_zero (norm_ne_zero_iff.mpr h1))]

theorem rayNormal (sides : smoothSupportSidesSpec) {s : Set (E (m+1))}
    (hmin : GloballyMinimizesPerimeter s) {n} (hn : IsOutwardPolar s C.weight n)
    (hc : C.IsCone) (hsm : ∀ y ∈ C.M, y.val ≠ 0 → IsSmoothSupportPoint m C.weight y)
    (hs : Smooth (regularCone (link C)) (reducedNormal C.weight n))
    (hu : ∀ y ∈ regularCone (link C), ‖reducedNormal C.weight n y‖ = 1)
    (hx : x ∈ link C) (hr : 0 < r) :
    reducedNormal C.weight n (r • x) = reducedNormal C.weight n x := by
  let N := reducedNormal C.weight n
  have hmem : ∀ t : ℝ, 0 < t → t • x ∈ regularCone (link C) := fun t ht => ⟨t,ht,x,hx,rfl⟩
  have hmx : x ∈ regularCone (link C) := by simpa using hmem 1 one_pos
  have hnx : ‖N x‖ = 1 := hu _ hmx
  have hxx : ⟪N x,N x⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq,hnx,one_pow]
  obtain ⟨g,hg,hsg,eg,kg,_⟩ := normalGerm sides hmin hn hsm (punctured hc ▸ hmx : x ∈ carrier C \ {0})
  let f := fun t : ℝ => ⟪N (t • x),N x⟫_ℝ
  have hf : ContinuousOn f (Ioi 0) := by
    have hcont : ContinuousOn N (regularCone (link C)) :=
      fun y hy => (smoothDeriv hs hy).continuousWithinAt
    exact (hcont.comp (continuous_id.smul continuous_const).continuousOn hmem).inner continuousOn_const
  have hsq : ∀ t : ℝ, 0 < t → (f t)^2 = 1 := by
    intro t ht
    obtain ⟨h,hh,_,eh,kh,_⟩ := normalGerm sides hmin hn hsm
      (punctured hc ▸ hmem t ht : t • x ∈ carrier C \ {0})
    let v := N (t • x) - f t • N x
    have hv : fderiv ℝ g x v = 0 := by
      apply (kg v).mp
      change ⟪N x,N (t • x) - f t • N x⟫_ℝ = 0
      rw [inner_sub_right,real_inner_smul_right,hxx,mul_one,real_inner_comm]
      exact sub_self _
    have hd := ((hh.differentiableAt (by simp)).hasFDerivAt.comp x
      ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul t))
    have htend : Tendsto (fun y : E (m+1) => t • y) (𝓝 x) (𝓝 (t • x)) :=
      (show Continuous (fun y : E (m+1) => t • y) by fun_prop).continuousAt.tendsto
    have hzero := kernel_inclusion hg hsg hd.differentiableAt
      (by filter_upwards [eg,htend.eventually eh] with z hz he
          exact fun hz' => he.mp (ray hc (hz.mpr hz') ht)) hv
    rw [hd.fderiv] at hzero
    change fderiv ℝ h (t • x) (t • v) = 0 at hzero
    rw [map_smul,smul_eq_mul] at hzero
    have horth := (kh v).mpr ((mul_eq_zero.mp hzero).resolve_left ht.ne')
    change ⟪N (t • x),N (t • x) - f t • N x⟫_ℝ = 0 at horth
    rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
      show ‖N (t • x)‖ = 1 from hu _ (hmem t ht),one_pow] at horth
    rw [sq]
    exact (sub_eq_zero.mp horth).symm
  have hfr : f r = 1 := by
    rcases sq_eq_one_iff.mp (hsq r hr) with h|h
    · exact h
    have h1 : f 1 = 1 := by simpa [f] using hxx
    obtain ⟨t,ht,he⟩ := isPreconnected_Ioi.intermediate_value hr one_pos hf
      (show (0:ℝ) ∈ Icc (f r) (f 1) by rw [h,h1]; constructor <;> norm_num)
    have := hsq t ht
    norm_num [he] at this
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  have he := norm_sub_sq_real (N (r • x)) (N x)
  rw [hnx,show ‖N (r • x)‖ = 1 from hu _ (hmem r hr),show ⟪N (r • x),N x⟫_ℝ = 1 from hfr] at he
  change ‖N (r • x) - N x‖ = 0
  nlinarith


def conePlane (ν : E (m+1) → E (m+1)) (y : E (m+1)) : Submodule ℝ (E (m+1)) :=
  (innerSL ℝ (ν y)).ker

def linkPlane (ν : E (m+1) → E (m+1)) (y : E (m+1)) : Submodule ℝ (E (m+1)) :=
  conePlane ν y ⊓ (innerSL ℝ y).ker

theorem splitPlane (hx : ‖x‖ = 1) (ho : ⟪ν x,x⟫_ℝ = 0)
    (he : ν (r • x) = ν x) (hr : 0 < r) (v : E (m+1)) :
    v ∈ conePlane ν (r • x) ↔
      ∃ (a : ℝ) (w : E (m+1)), w ∈ linkPlane ν x ∧ v = a • x + r • w := by
  change ⟪ν (r • x),v⟫_ℝ = 0 ↔ _
  rw [he]
  constructor
  · intro hv
    refine ⟨⟪x,v⟫_ℝ,r⁻¹ • (v - ⟪x,v⟫_ℝ • x),⟨?_,?_⟩,?_⟩
    · change ⟪ν x,r⁻¹ • (v - ⟪x,v⟫_ℝ • x)⟫_ℝ = 0
      simp [real_inner_smul_right,inner_sub_right,ho,hv]
    · change ⟪x,r⁻¹ • (v - ⟪x,v⟫_ℝ • x)⟫_ℝ = 0
      simp [real_inner_smul_right,inner_sub_right,hx]
    · rw [smul_inv_smul₀ hr.ne',add_sub_cancel]
  · rintro ⟨a,w,hw,rfl⟩
    simp [inner_add_right,real_inner_smul_right,ho,show ⟪ν x,w⟫_ℝ = 0 from hw.1]

set_option maxHeartbeats 900000 in
theorem levelEmbedded {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {d : ℕ} (hd : Module.finrank ℝ F + d = m+1)
    (h : ∀ x ∈ S, ∃ g : E (m+1) → F, (fderiv ℝ g x).range = ⊤ ∧
      ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ g y ∧ (y ∈ S ↔ g y = g x) ∧
        (y ∈ S → (fderiv ℝ g y).ker = T y)) : Embedded d S T := by
  have := FiniteDimensional.complete ℝ F
  intro z hz
  obtain ⟨g,hs,hg⟩ := h z hz
  let L := fderiv ℝ g z
  let K := L.ker
  have hdK : Module.finrank ℝ (E d) = Module.finrank ℝ K := by
    have hk := L.toLinearMap.finrank_range_add_finrank_ker
    rw [show L.range = ⊤ from hs, finrank_top, finrank_euclideanSpace_fin] at hk
    rw [finrank_euclideanSpace_fin]
    exact Nat.add_left_cancel (hd.trans hk.symm)
  let e := ContinuousLinearEquiv.ofFinrankEq hdK
  have h0 : HasStrictFDerivAt g L z := hg.self_of_nhds.1.hasStrictFDerivAt (by simp)
  have hc := L.ker_closedComplemented_of_finiteDimensional_range
  let A := Classical.choose hc
  let φ := h0.implicitFunctionDataOfComplemented g L hs hc
  let q := φ.toOpenPartialHomeomorph
  have hq : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ q y := by
    filter_upwards [hg] with y hy
    exact hy.1.prodMk (A.contDiff.contDiffAt.comp y (contDiffAt_id.sub contDiffAt_const))
  have hi : (fderiv ℝ q z).IsInvertible := φ.isInvertible_fderiv_prodFun
  have hnear := (hq.self_of_nhds.continuousAt_fderiv (by simp)).eventually hi.eventually_nhds
  obtain ⟨O,hO,ho,hzO⟩ := mem_nhds_iff.mp
    (inter_mem (q.open_source.mem_nhds (show z ∈ q.source from φ.pt_mem_toOpenPartialHomeomorph_source))
      (inter_mem hg (inter_mem hq hnear)))
  let i : E d → F × K := fun u => (g z,e u)
  let p := q.symm ∘ i
  let D := i ⁻¹' (q.target ∩ q.symm ⁻¹' O)
  have ci : Continuous i := continuous_const.prodMk e.continuous
  have hD : IsOpen D := (q.symm.isOpen_inter_preimage ho).preimage ci
  have him : p '' D = S ∩ O := by
    ext y
    constructor
    · rintro ⟨u,hu,rfl⟩
      have hp : p u ∈ O := hu.2
      exact ⟨(hO hp).2.1.2.1.mpr (congrArg Prod.fst (q.right_inv hu.1)),hp⟩
    · rintro ⟨hy,hyO⟩
      have hyq := (hO hyO).1
      have heq : i (e.symm (q y).2) = q y := Prod.ext ((hO hyO).2.1.2.1.mp hy).symm
        (e.apply_symm_apply _)
      refine ⟨e.symm (q y).2,?_,?_⟩
      · change i _ ∈ q.target ∩ q.symm ⁻¹' O
        rw [heq]
        exact ⟨q.map_source hyq,show q.symm (q y) ∈ O by rwa [q.left_inv hyq]⟩
      · change q.symm (i _) = y
        rw [heq,q.left_inv hyq]
  have hpy : ∀ u ∈ D, ContDiffAt ℝ ∞ p u := by
    intro u hu
    have hv := (hO (show p u ∈ O from hu.2)).2.2
    obtain ⟨B,hB⟩ := hv.2
    have hb : HasFDerivAt q (B : E (m+1) →L[ℝ] F × K) (p u) := by
      rw [hB]; exact ((show ContDiffAt ℝ ∞ q (p u) from hv.1).differentiableAt (by simp)).hasFDerivAt
    exact (q.contDiffAt_symm hu.1 hb (show ContDiffAt ℝ ∞ q (p u) from hv.1)).comp u (contDiffAt_const.prodMk e.contDiff.contDiffAt)
  have hpd : ContDiffOn ℝ ∞ p D := fun u hu => (hpy u hu).contDiffWithinAt
  refine ⟨D,O,p,hD,ho,hzO,him,?_,hpd,?_⟩
  · let j : E (m+1) → E d := fun y => e.symm (A (y-z))
    have cj : Continuous j := by unfold j; fun_prop
    apply Topology.IsEmbedding.of_comp (continuousOn_iff_continuous_domRestrict.mp hpd.continuousOn) cj
    have he : j ∘ D.domRestrict p = (Subtype.val : ↥D → E d) := by
      funext u
      exact (congrArg e.symm (congrArg Prod.snd (q.right_inv (show i u.val ∈ q.target from u.property.1)))).trans
        (e.symm_apply_apply u.val)
    rw [he]
    exact Topology.IsEmbedding.subtypeVal
  · intro u hu
    have hv := hO (show p u ∈ O from hu.2)
    have hmem : p u ∈ S := (him ▸ (show p u ∈ p '' D from ⟨u,hu,rfl⟩) : p u ∈ S ∩ O).1
    obtain ⟨B,hB⟩ := hv.2.2.2
    have hb : HasFDerivAt q (B : E (m+1) →L[ℝ] F × K) (p u) := by
      rw [hB]; exact ((show ContDiffAt ℝ ∞ q (p u) from hv.2.2.1).differentiableAt (by simp)).hasFDerivAt
    have di := (hasFDerivAt_const (𝕜 := ℝ) (g z) u).prodMk (e.hasFDerivAt)
    have dp := (q.hasFDerivAt_symm hu.1 hb).comp u di
    have bf : ∀ v, (B v).1 = fderiv ℝ g (p u) v := fun v => by
      exact DFunLike.congr_fun hb.fst.fderiv.symm v
    rw [show fderiv ℝ p u = _ from dp.fderiv, ← hv.2.1.2.2 hmem]
    constructor
    · intro a b hab
      exact e.injective (congrArg Prod.snd (B.symm.injective hab))
    · ext v
      constructor
      · rintro ⟨w,rfl⟩
        change fderiv ℝ g (p u) (B.symm (0,e w)) = 0
        rw [← bf,B.apply_symm_apply]
      · intro hv'
        refine ⟨e.symm (B v).2,?_⟩
        change B.symm (0,e (e.symm (B v).2)) = v
        apply B.symm_apply_eq.mpr
        exact Prod.ext ((bf v).trans hv').symm (e.apply_symm_apply _)


theorem charts (sides : smoothSupportSidesSpec) {s : Set (E (m+1))}
    (hm : 2 ≤ m) (hmin : GloballyMinimizesPerimeter s) {n} (hn : IsOutwardPolar s C.weight n)
    (hc : C.IsCone) (hsm : ∀ y ∈ C.M, y.val ≠ 0 → IsSmoothSupportPoint m C.weight y) :
    IsRegularCone (link C) (conePlane (reducedNormal C.weight n)) ∧
    IsLink (link C) (linkPlane (reducedNormal C.weight n)) := by
  constructor
  · apply levelEmbedded (F := ℝ) (by rw [Module.finrank_self]; omega)
    intro y hy
    rw [punctured hc] at hy
    obtain ⟨g,_,hs,he,_,hg⟩ := normalGerm sides hmin hn hsm hy
    refine ⟨g,hs,?_⟩
    rw [punctured hc]
    filter_upwards [he,hg,isClosed_singleton.isOpen_compl.mem_nhds
      (show y ∈ ({0} : Set (E (m+1)))ᶜ from hy.2)] with z hz hgz hne
    refine ⟨hgz.1,⟨fun h => hz.mp h.1, fun h => ⟨hz.mpr h,hne⟩⟩,?_⟩
    intro h
    ext v
    exact (hgz.2 h.1 v).symm
  · refine ⟨by omega,inter_subset_right,?_⟩
    apply levelEmbedded (F := ℝ × ℝ) (by rw [Module.finrank_prod,Module.finrank_self]; omega)
    intro y hy
    have hy1 := mem_sphere_zero_iff_norm.mp hy.2
    have hne : y ≠ 0 := norm_pos_iff.mp (by rw [hy1]; norm_num)
    obtain ⟨g,hd,hs,he,_,hg⟩ := normalGerm sides hmin hn hsm
      (show y ∈ carrier C \ {0} from ⟨hy.1,hne⟩)
    let f := fun z => (g z,⟪z,z⟫_ℝ)
    have df : ∀ z, ContDiffAt ℝ ∞ g z → ∀ v, fderiv ℝ f z v = (fderiv ℝ g z v,2 * ⟪z,v⟫_ℝ) := by
      intro z hz v
      have hi := hasFDerivAt_id (𝕜 := ℝ) z
      unfold f
      erw [((hz.differentiableAt (by simp)).hasFDerivAt.prodMk (hi.inner ℝ hi)).fderiv]
      change (fderiv ℝ g z v,⟪z,v⟫_ℝ + ⟪v,z⟫_ℝ) = _
      rw [real_inner_comm z v,two_mul]
    refine ⟨f,?_,?_⟩
    · have hz : fderiv ℝ g y y = 0 := by
        rw [← inner_gradient_left]
        have ht := radial_tangent hc hy.1 (g := fun w => g w - g y)
          ((hd.differentiableAt (by simp)).sub_const _) (by
            filter_upwards [he] with z h using fun hz => sub_eq_zero.mpr (h.mp hz))
        rw [inner_gradient_left,((hd.differentiableAt (by simp)).hasFDerivAt.sub_const (g y)).fderiv] at ht
        rwa [inner_gradient_left]
      apply LinearMap.range_eq_top.mpr
      rintro ⟨a,b⟩
      obtain ⟨v,hv⟩ := LinearMap.range_eq_top.mp hs a
      change fderiv ℝ g y v = a at hv
      refine ⟨v + (b/2 - ⟪y,v⟫_ℝ) • y,?_⟩
      change fderiv ℝ f y _ = _
      rw [df y hd,map_add,map_smul,hv,hz,smul_zero,add_zero,inner_add_right,
        real_inner_smul_right,real_inner_self_eq_norm_sq,hy1]
      congr 1
      ring
    · filter_upwards [he,hg] with z hz hgz
      refine ⟨hgz.1.prodMk (contDiffAt_id.inner ℝ contDiffAt_id),?_,?_⟩
      · change z ∈ carrier C ∩ Metric.sphere 0 1 ↔ (g z,⟪z,z⟫_ℝ) = (g y,⟪y,y⟫_ℝ)
        rw [mem_inter_iff,hz,Prod.mk.injEq,mem_sphere_zero_iff_norm,
          real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,hy1]
        exact and_congr_right fun _ => ⟨fun h => by rw [h], fun h => by nlinarith [norm_nonneg z]⟩
      · intro h
        ext v
        change fderiv ℝ f z v = 0 ↔ ⟪reducedNormal C.weight n z,v⟫_ℝ = 0 ∧ ⟪z,v⟫_ℝ = 0
        rw [df z hgz.1,hgz.2 h.1]
        simp


theorem polarGeometry (sides : smoothSupportSidesSpec) {s : Set (E (m+1))}
    (hm : 2 ≤ m) (hmin : GloballyMinimizesPerimeter s) (hb : C.IsUnitBoundary s) (hc : C.IsCone)
    (hsm : ∀ y ∈ C.M, y.val ≠ 0 → IsSmoothSupportPoint m C.weight y) :
    ∃ n, IsOutwardPolar s C.weight n ∧ NormalPlanes C n ∧
      let N := reducedNormal C.weight n
      let S := link C
      let T := linkPlane N
      let P := conePlane N
      (∀ y ∈ regularCone S, y ∈ reducedBoundary C.weight n) ∧
      IsLink S T ∧ IsRegularCone S P ∧
      LinkNormal S T N ∧ UnitNormal (regularCone S) P N ∧
      ∀ x ∈ S, ∀ r : ℝ, 0 < r →
        N (r • x) = N x ∧
        (∀ v, v ∈ P (r • x) ↔ ∃ (a : ℝ) (w : E (m+1)), w ∈ T x ∧ v = a • x + r • w) ∧
        (∀ (a b : ℝ) (v w : E (m+1)), v ∈ T x → w ∈ T x →
          coneMetric P (r • x) (a • x + r • v) (b • x + r • w) =
            a*b + r^2 * SmoothLink.metric T x v w) ∧
        coneShape S P N (r • x) x = 0 ∧
        (∀ v ∈ T x, coneShape S P N (r • x) v = r⁻¹ • shape S T N x v) := by
  obtain ⟨n,hn,hpl,hs,hu⟩ := oriented sides hmin hb hc hsm
  let N := reducedNormal C.weight n
  have sub : link C ⊆ regularCone (link C) := fun y hy => ⟨1,one_pos,y,hy,(one_smul ℝ y).symm⟩
  have hray := fun y hy t ht => rayNormal sides hmin hn hc hsm hs
    (fun z hz => (hu z hz).2.1) (x := y) hy (r := t) ht
  obtain ⟨hp,hl⟩ := charts sides hm hmin hn hc hsm
  refine ⟨n,hn,hpl,fun y hy => (hu y hy).1,hl,hp,⟨⟨?_,?_⟩,fun y hy => (hu _ (sub hy)).2.2⟩,
    ⟨hs,?_⟩,?_⟩
  · intro y hy
    obtain ⟨g,hg,he⟩ := hs y (sub hy)
    exact ⟨g,hg,he.filter_mono (nhdsWithin_mono _ sub)⟩
  · intro y hy
    exact ⟨(hu _ (sub hy)).2.1,(Submodule.mem_orthogonal' _ _).mpr fun v hv => hv.1⟩
  · intro y hy
    exact ⟨(hu _ hy).2.1,(Submodule.mem_orthogonal' _ _).mpr fun v hv => hv⟩
  · intro y hy t ht
    have he : N (t • y) = N y := hray y hy t ht
    have hnorm := mem_sphere_zero_iff_norm.mp hy.2
    have ho : ⟪N y,y⟫_ℝ = 0 := (hu _ (sub hy)).2.2
    have hsplit := splitPlane hnorm ho he ht
    refine ⟨he,hsplit,splitMetric hnorm (fun _ hv => hv.2)
      (fun a v hv => (hsplit _).mpr ⟨a,v,hv,rfl⟩),radialShape hs (hray y hy) hy ht ?_,?_⟩
    · change ⟪N (t • y),y⟫_ℝ = 0
      rw [he,ho]
    · intro v hv
      apply angularShape hl hs (fun z hz => hray z hz t ht) hy ht hv
      change ⟪N (t • y),v⟫_ℝ = 0
      rw [he]
      exact hv.1



theorem projCone (hn : ‖ν x‖ = 1) (v : E (m+1)) :
    project (conePlane ν) x v = v - ⟪ν x,v⟫_ℝ • ν x := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · change ⟪ν x,_⟫_ℝ = 0
    simp [inner_sub_right,real_inner_smul_right,hn]
  · intro w hw
    change ⟪ν x,w⟫_ℝ = 0 at hw
    simp [real_inner_smul_left,hw]

theorem projLink (hn : ‖ν x‖ = 1) (hx : ‖x‖ = 1) (ho : ⟪ν x,x⟫_ℝ = 0) (v : E (m+1)) :
    project (linkPlane ν) x v = v - ⟪ν x,v⟫_ℝ • ν x - ⟪x,v⟫_ℝ • x := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · constructor
    · change ⟪ν x,_⟫_ℝ = 0
      simp [inner_sub_right,real_inner_smul_right,hn,ho]
    · change ⟪x,_⟫_ℝ = 0
      simp [inner_sub_right,real_inner_smul_right,hx,
        real_inner_comm (ν x) x,ho]
  · rintro w ⟨h,k⟩
    change ⟪ν x,w⟫_ℝ = 0 at h
    change ⟪x,w⟫_ℝ = 0 at k
    simp [inner_sub_left,real_inner_smul_left,h,k]

def tr (A : E (m+1) →L[ℝ] E (m+1)) := LinearMap.trace ℝ (E (m+1)) A.toLinearMap

theorem tr_cont : Continuous (tr (m := m)) :=
  ((LinearMap.trace ℝ (E (m+1))).comp (ContinuousLinearMap.coeLM ℝ)).continuous_of_finiteDimensional

set_option maxHeartbeats 800000 in
theorem tr_frame (A : E (m+1) →L[ℝ] E (m+1)) :
    tr (A.comp (project T x)) = ∑ i, ⟪A (frame T x i), frame T x i⟫_ℝ := by
  change LinearMap.trace ℝ _ ((A.comp (T x).subtypeL).toLinearMap.comp
    (T x).orthogonalProjectionOnto.toLinearMap) = _
  rw [LinearMap.trace_comp_comm', LinearMap.trace_eq_matrix_trace ℝ
    (stdOrthonormalBasis ℝ (T x)).toBasis, Matrix.trace]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply, OrthonormalBasis.coe_toBasis]
  rw [real_inner_comm]
  exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right (stdOrthonormalBasis ℝ (T x) i) (A (frame T x i))

theorem tangent_unique {d : ℕ} (he : Embedded d S T) (hx : x ∈ S)
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E (m+1) → F} {A B : E (m+1) →L[ℝ] F}
    (ha : HasFDerivWithinAt f A S x) (hb : HasFDerivWithinAt f B S x)
    {v} (hv : v ∈ T x) : A v = B v := by
  obtain ⟨D,O,p,hD,_,ho,hi,_,hd,ht⟩ := he x hx
  have hmem : x ∈ p '' D := by rw [hi]; exact ⟨hx,ho⟩
  obtain ⟨u,hu,rfl⟩ := hmem
  rw [← (ht u hu).2] at hv
  obtain ⟨w,rfl⟩ := hv
  have hd' := ((hd.contDiffAt (hD.mem_nhds hu)).differentiableAt (by simp)).hasFDerivAt
  have hm : ∀ᶠ z in 𝓝 u, p z ∈ S := by
    filter_upwards [hD.mem_nhds hu] with z hz
    exact (show p z ∈ S ∩ O by rw [← hi]; exact mem_image_of_mem p hz).1
  exact DFunLike.congr_fun ((ha.comp_hasFDerivAt u hd' hm).unique
    (hb.comp_hasFDerivAt u hd' hm)) w

theorem second_eq (hl : IsLink S (linkPlane ν)) (hn : LinkNormal S (linkPlane ν) ν)
    (hx : x ∈ S) (v : E (m+1)) :
    secondForm S (linkPlane ν) ν x (fun _ => v) =
    -⟪fderivWithin ℝ ν S x (project (linkPlane ν) x v),project (linkPlane ν) x v⟫_ℝ := by
  let Y := fun y => project (linkPlane ν) y v
  have hy : Smooth S Y := by
    intro y h
    obtain ⟨g,hg,he⟩ := hn.1.1 y h
    refine ⟨fun z => v - ⟪g z,v⟫_ℝ • g z - ⟪z,v⟫_ℝ • z,
      (contDiffAt_const.sub ((hg.inner ℝ contDiffAt_const).smul hg)).sub
        ((contDiffAt_id.inner ℝ contDiffAt_const).smul contDiffAt_id),?_⟩
    filter_upwards [he,self_mem_nhdsWithin] with z hz hzs
    exact (projLink (hn.1.2 z hzs).1 (mem_sphere_zero_iff_norm.mp (hl.2.1 hzs))
      (hn.2 z hzs) v).trans (by rw [hz])
  have hzero (z) (hz : z ∈ S) : ⟪ν z,Y z⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal' _ _).mp (hn.1.2 z hz).2 _ (Submodule.coe_mem _)
  have hd := (smoothDeriv hn.1.1 hx).inner ℝ (smoothDeriv hy hx)
  have h := tangent_unique hl.2.2 hx hd
    ((hasFDerivWithinAt_const (𝕜 := ℝ) (0 : ℝ) x S).congr_of_eventuallyEq
      (Filter.Eventually.mono self_mem_nhdsWithin hzero) (hzero x hx)) (show Y x ∈ linkPlane ν x from Submodule.coe_mem _)
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,fderivInnerCLM_apply,
    zero_apply] at h
  rw [real_inner_comm (fderivWithin ℝ Y S x (Y x)) (ν x)] at h
  exact eq_neg_of_add_eq_zero_left h

def scalarDiv (N : E (m+1) → E (m+1)) (z : E (m+1)) :=
  tr (fderiv ℝ N z) - ⟪N z,fderiv ℝ N z (N z)⟫_ℝ

theorem tr_proj (A : E (m+1) →L[ℝ] E (m+1)) (hn : ‖ν x‖ = 1) :
    tr ((project (conePlane ν) x).comp A) = tr A - ⟪ν x,A (ν x)⟫_ℝ := by
  have he : ((project (conePlane ν) x).comp A).toLinearMap = A.toLinearMap -
      (((innerSL ℝ (ν x)).comp A).toLinearMap.smulRight (ν x)) := by
    ext1 v
    exact projCone hn (A v)
  unfold tr
  rw [he,map_sub,LinearMap.trace_smulRight]
  rfl

theorem testDiv (g : E (m+1) → ℝ) (hg : DifferentiableAt ℝ g x)
    (hd : DifferentiableAt ℝ ν x) (hn : ‖ν x‖ = 1) (L : G (m+1) m)
    (hL : ∀ v, L.val v = v - ⟪ν x,v⟫_ℝ • ν x) :
    tangentialDiv L (g • ν) x = g x • scalarDiv ν x := by
  have he : L.val = project (conePlane ν) x :=
    ContinuousLinearMap.ext fun v => (hL v).trans (projCone hn v).symm
  have hz : L.val (ν x) = 0 := by simp [hL,hn]
  have h : (L.val.comp (fderiv ℝ (g • ν) x)).toLinearMap =
      g x • (L.val.comp (fderiv ℝ ν x)).toLinearMap := by
    rw [(hg.hasFDerivAt.smul hd.hasFDerivAt).fderiv]
    ext1 v
    simp [hz]
  unfold tangentialDiv
  rw [h,map_smul,he]
  exact congrArg (g x • ·) (tr_proj _ hn)

set_option maxHeartbeats 800000 in
theorem localTrace (hstat : C.Stationary) (hfin : IsLocallyFiniteMeasure C.weight)
    (hx : x ∈ (C.weight.map Subtype.val).support)
    {W : Set (E (m+1))} (ho : IsOpen W) (hw : x ∈ W)
    (hN : ContDiffOn ℝ ∞ ν W)
    {L : ↥(univ : Set (E (m+1))) → G (m+1) m}
    (hm : AEMeasurable L C.weight) (he : C.val = C.weight.map (fun y => (y,L y)))
    (ha : ∀ᵐ y ∂C.weight, y.val ∈ W → ‖ν y.val‖ = 1 ∧
      ∀ v, (L y).val v = v - ⟪ν y.val,v⟫_ℝ • ν y.val) :
    scalarDiv ν x = 0 := by
  have : IsFiniteMeasureOnCompacts (C.weight.map Subtype.val) := by
    constructor
    intro K hk
    rw [Measure.map_apply measurable_subtype_coe hk.measurableSet]
    exact ((Homeomorph.Set.univ _).isCompact_preimage.mpr hk).measure_lt_top
  have hd := hN.continuousOn_fderiv_of_isOpen ho (by simp)
  have hcont : ContinuousOn (scalarDiv ν) W :=
    (tr_cont.comp_continuousOn hd).sub (hN.continuousOn.inner
      (hd.clm_apply hN.continuousOn))
  have hae : ∀ᵐ z ∂C.weight.map Subtype.val, z ∈ W → scalarDiv ν z = 0 := by
    apply ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hcont.locallyIntegrableOn ho.measurableSet)
    intro g hg hk hs
    have ht : tsupport (g • ν) ⊆ tsupport g := by
      apply closure_mono
      intro z hz h
      exact hz (by simp [h])
    have hdiff : ContDiff ℝ 1 (g • ν) := by
      rw [contDiff_iff_contDiffAt]
      intro z
      by_cases h : z ∈ W
      · exact ((hg.contDiffAt.smul (hN.contDiffAt (ho.mem_nhds h))).of_le (by simp))
      · exact contDiffAt_const.congr_of_eventuallyEq
          (notMem_tsupport_iff_eventuallyEq.mp (fun hz => h (hs (ht hz))))
    let X : VariationTest (univ : Set (E (m+1))) :=
      ⟨g • ν,hdiff,hk.of_isClosed_subset (isClosed_tsupport _) ht,subset_univ _⟩
    have hz := hstat X
    have hc : Continuous (fun z : GrassmannBundle (univ : Set (E (m+1))) m =>
        tangentialDiv z.2 X.val z.1.val) :=
      tr_cont.comp ((continuous_subtype_val.comp continuous_snd).mul
        ((hdiff.continuous_fderiv one_ne_zero).comp (continuous_subtype_val.comp continuous_fst)))
    erw [Varifold.firstVariation,he,integral_map (aemeasurable_id.prodMk hm)
      hc.aestronglyMeasurable] at hz
    rw [(MeasurableEmbedding.subtype_coe (isOpen_univ.measurableSet)).integral_map,← hz]
    apply integral_congr_ae
    filter_upwards [ha] with y hy
    by_cases h : y.val ∈ W
    · exact (testDiv g (hg.differentiable (by simp) _) ((hN.contDiffAt
        (ho.mem_nhds h)).differentiableAt (by simp)) (hy h).1 _ (hy h).2).symm
    · have h' : y.val ∉ tsupport g := mt (@hs _) h
      change g y.val • _ = tangentialDiv (L y) (g • ν) y.val
      rw [image_eq_zero_of_notMem_tsupport h',zero_smul,tangentialDiv,
        fderiv_of_notMem_tsupport ℝ (mt (@ht _) h')]
      simp
  by_contra h
  have hn := (hcont.continuousAt (ho.mem_nhds hw)).eventually_ne h
  have hp := (Measure.mem_support_iff_forall x).mp hx _ (inter_mem (ho.mem_nhds hw) hn)
  apply hp.ne'
  refine measure_mono_null ?_ (ae_iff.mp hae)
  exact fun z hz hh => hz.2 (hh hz.1)

theorem coneTraceOfLocal (hp : IsRegularCone S (conePlane ν))
    (hu : UnitNormal (regularCone S) (conePlane ν) ν)
    (hx : x ∈ regularCone S) {N : E (m+1) → E (m+1)}
    (hd : DifferentiableAt ℝ N x) (he : ν =ᶠ[𝓝[regularCone S] x] N)
    (hz : scalarDiv N x = 0) :
    tr ((fderivWithin ℝ ν (regularCone S) x).comp (project (conePlane ν) x)) = 0 := by
  have h := he.eq_of_nhdsWithin hx
  have eq : (fderivWithin ℝ ν (regularCone S) x).comp (project (conePlane ν) x) =
      (fderiv ℝ N x).comp (project (conePlane ν) x) := by
    ext1 v
    exact tangent_unique hp hx (smoothDeriv hu.1 hx)
      (hd.hasFDerivAt.hasFDerivWithinAt.congr_of_eventuallyEq he h) (Submodule.coe_mem _)
  rw [eq]
  change LinearMap.trace ℝ _ ((fderiv ℝ N x).toLinearMap.comp
    (project (conePlane ν) x).toLinearMap) = _
  rw [LinearMap.trace_comp_comm']
  exact (tr_proj (fderiv ℝ N x) (hu.2 x hx).1).trans (by rw [h]; exact hz)

set_option maxHeartbeats 600000 in
theorem linkTrace (hl : IsLink S (linkPlane ν)) (hn : LinkNormal S (linkPlane ν) ν)
    (hu : UnitNormal (regularCone S) (conePlane ν) ν) (hx : x ∈ S)
    (hr : coneShape S (conePlane ν) ν x x = 0)
    (hz : tr ((fderivWithin ℝ ν (regularCone S) x).comp (project (conePlane ν) x)) = 0) :
    (∑ i, secondForm S (linkPlane ν) ν x (fun _ => frame (linkPlane ν) x i)) = 0 := by
  have sub : S ⊆ regularCone S := fun y hy => ⟨1,one_pos,y,hy,(one_smul ℝ y).symm⟩
  have hn' := (hn.1.2 x hx).1
  have ho := hn.2 x hx
  have hrad : fderivWithin ℝ ν (regularCone S) x x = 0 := by
    unfold coneShape shape project at hr
    rwa [Submodule.starProjection_eq_self_iff.mpr (show x ∈ conePlane ν x from ho),
      neg_eq_zero] at hr
  have eq : (fderivWithin ℝ ν S x).comp (project (linkPlane ν) x) =
      (fderivWithin ℝ ν (regularCone S) x).comp (project (conePlane ν) x) := by
    ext1 v
    simp only [ContinuousLinearMap.comp_apply]
    rw [tangent_unique hl.2.2 hx (smoothDeriv hn.1.1 hx)
      ((smoothDeriv hu.1 (sub hx)).mono sub)
      (show project (linkPlane ν) x v ∈ linkPlane ν x from Submodule.coe_mem _),
      projLink hn' (mem_sphere_zero_iff_norm.mp (hl.2.1 hx)) ho,projCone hn',
      map_sub,map_smul,hrad,smul_zero,sub_zero]
  rw [← eq,tr_frame] at hz
  rw [← neg_zero,← hz,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [second_eq hl hn hx,project,Submodule.starProjection_eq_self_iff.mpr
    (show frame (linkPlane ν) x i ∈ linkPlane ν x from Submodule.coe_mem _)]
theorem traceOnCone (sides : smoothSupportSidesSpec) {s : Set (E (m+1))}
    (hmin : GloballyMinimizesPerimeter s) (hstat : C.Stationary)
    {n} (hn : IsOutwardPolar s C.weight n) (hplanes : NormalPlanes C n)
    (hsm : ∀ y ∈ C.M, y.val ≠ 0 → IsSmoothSupportPoint m C.weight y)
    (hfin : IsLocallyFiniteMeasure C.weight)
    (hcar : carrier C = (C.weight.map Subtype.val).support)
    (hpun : regularCone S = carrier C \ {0})
    (hp : IsRegularCone S (conePlane (reducedNormal C.weight n)))
    (hu : UnitNormal (regularCone S) (conePlane (reducedNormal C.weight n)) (reducedNormal C.weight n))
    (hx : x ∈ regularCone S) :
    tr ((fderivWithin ℝ (reducedNormal C.weight n) (regularCone S) x).comp
      (project (conePlane (reducedNormal C.weight n)) x)) = 0 := by
  obtain ⟨L,hm,ha,he⟩ := hplanes
  obtain ⟨⟨y,hy,rfl⟩,hne⟩ := (show x ∈ carrier C \ {0} by rw [← hpun]; exact hx)
  obtain ⟨W,g,N,ho,hw,_,_,_,_,_,hN,H,hν,_⟩ :=
    sides isOpen_univ hmin.2.1 hn y (hsm y hy hne)
  have hmem : y.val ∈ carrier C := ⟨y,hy,rfl⟩
  apply coneTraceOfLocal hp hu hx ((hN.contDiffAt (ho.mem_nhds hw)).differentiableAt (by simp))
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hw),self_mem_nhdsWithin] with z hz h
    rw [hpun] at h
    exact ((H z hz).2.2.2 ((H z hz).2.2.1.mp h.1)).2
  · apply localTrace hstat hfin (hcar ▸ hmem) ho hw hN hm he
    filter_upwards [ha,hν,hn.2.1] with z hz hνz hnz hzw
    rw [← hνz hzw]
    exact ⟨hnz,hz⟩

end A056.MinimalLink

namespace A056.MinimalLink
open SmoothLink
variable {d n : ℕ}
def splitIso (d : ℕ) : E (d+1) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × E d) := by
  let F := WithLp 2 (ℝ × E d)
  have h : Module.finrank ℝ F = d+1 := by
    rw [(WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (E d)).toLinearEquiv.finrank_eq,
      Module.finrank_prod,Module.finrank_self,finrank_euclideanSpace_fin,add_comm]
  exact ((stdOrthonormalBasis ℝ F).reindex (finCongr h)).repr.symm

def splitCoord (d : ℕ) : E (d+1) ≃L[ℝ] ℝ × E d :=
  (splitIso d).toContinuousLinearEquiv.trans (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (E d))

theorem split_inner (x y : E (d+1)) :
    ⟪x,y⟫_ℝ = (splitCoord d x).1 * (splitCoord d y).1 +
      ⟪(splitCoord d x).2,(splitCoord d y).2⟫_ℝ := by
  rw [← (splitIso d).inner_map_map x y, WithLp.prod_inner_apply,Real.inner_apply]
  rfl

set_option maxHeartbeats 700000 in
theorem gramPolar {x : E n} (hx : ‖x‖ = 1) {r : ℝ} (hr : 0 < r)
    (A : E d →L[ℝ] E n) (ho : ∀ w, ⟪x,A w⟫_ℝ = 0)
    (B : E (d+1) →L[ℝ] E n)
    (hb : ∀ z, B z = (splitCoord d z).1 • x + r • A (splitCoord d z).2) :
    columnJacobian B = r^d * columnJacobian A := by
  let e := (splitCoord d).toLinearEquiv
  let G := (LinearMap.adjoint A.toLinearMap).comp A.toLinearMap
  let P := LinearMap.prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ) (r^2 • G)
  have he : (LinearMap.adjoint B.toLinearMap).comp B.toLinearMap =
      e.symm.toLinearMap.comp (P.comp e.toLinearMap) := by
    ext1 z
    apply ext_inner_right ℝ
    intro w
    rw [LinearMap.comp_apply,LinearMap.adjoint_inner_left,LinearMap.comp_apply,
      split_inner (e.symm.toLinearMap _)]
    change ⟪B z,B w⟫_ℝ = (e (e.symm (P (e z)))).1 * (e w).1 +
      ⟪(e (e.symm (P (e z)))).2,(e w).2⟫_ℝ
    rw [e.apply_symm_apply,hb,hb]
    change _ = (e z).1 * (e w).1 + ⟪r^2 • G (e z).2,(e w).2⟫_ℝ
    have ho' (v) : ⟪A v,x⟫_ℝ = 0 := by rw [real_inner_comm,ho]
    simp [G,LinearMap.adjoint_inner_left,inner_add_left,inner_add_right,
      real_inner_smul_left,real_inner_smul_right,hx,ho,ho',e]
    ring
  unfold columnJacobian
  rw [he]
  erw [LinearMap.det_conj P e.symm]
  unfold P
  rw [LinearMap.det_prodMap,LinearMap.det_id,
    one_mul,LinearMap.det_smul,finrank_euclideanSpace_fin,← pow_mul,mul_comm 2 d,
    pow_mul,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)]


open private A056.Area.jac_meas from MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C02_AREA

variable {D B : Set (E d)} {p : E d → E n}

theorem patchLip (ho : IsOpen D) (hd : ContDiffOn ℝ ∞ p D) :
    LocallyLipschitzOn D p := by
  intro x hx
  obtain ⟨K,t,ht,hl⟩ := ((hd.contDiffAt (ho.mem_nhds hx)).of_le
    (show 1 ≤ (∞ : ℕ∞ω) by simp)).exists_lipschitzOnWith
  exact ⟨K,t,mem_nhdsWithin_of_mem_nhds ht,hl⟩

theorem preimagePatch (hc : ContinuousOn p B) (hb : MeasurableSet B)
    {U : Set (E n)} (hu : MeasurableSet U) : MeasurableSet (p ⁻¹' U ∩ B) := by
  have h := (MeasurableEmbedding.subtype_coe hb).measurableSet_image'
    (hc.domRestrict.measurable hu)
  rw [show p ⁻¹' U ∩ B = Subtype.val '' (B.domRestrict p ⁻¹' U) by
    ext y
    exact ⟨fun hy => ⟨⟨y,hy.2⟩,hy.1,rfl⟩, by rintro ⟨y,hy,rfl⟩; exact ⟨hy,y.property⟩⟩]
  exact h

theorem patchArea (hm : 1 ≤ d) (hn : d ≤ n) (ho : IsOpen D) (hd : ContDiffOn ℝ ∞ p D)
    (hi : InjOn p D) (hj : ∀ a ∈ D, Function.Injective (fderiv ℝ p a))
    (hb : MeasurableSet B) (hs : B ⊆ D) :
    (H d).restrict (p '' B) =
      ((volume.restrict B).withDensity (columnJacobianAtENNReal p)).map p := by
  ext U hu
  have hc := hd.continuousOn.mono hs
  have hpre := preimagePatch hc hb hu
  rw [Measure.map_apply_of_aemeasurable ((hc.aemeasurable hb).mono_ac (withDensity_absolutelyContinuous _ _)) hu,
    withDensity_apply',Measure.restrict_restrict' hb,Measure.restrict_apply hu]
  have hl := patchLip ho hd
  rw [(fullColumnArea hm hn ho hl hpre.nullMeasurableSet
    (fun u h => ⟨⟨hs h.2,(hd.contDiffAt (ho.mem_nhds (hs h.2))).differentiableAt
      (by simp)⟩,hj _ (hs h.2)⟩)).2]
  have hcount : (fun y => ((fiber (p ⁻¹' U ∩ B) p y).encard : ℝ≥0∞)) =
      (U ∩ p '' B).indicator (fun _ => (1 : ℝ≥0∞)) := by
    funext y
    by_cases h : y ∈ U ∩ p '' B
    · rw [indicator_of_mem h]
      obtain ⟨hy,u,hu',rfl⟩ := h
      have hsing : fiber (p ⁻¹' U ∩ B) p (p u) = {u} := by
        ext v
        exact ⟨fun hv => hi (hs hv.1.2) (hs hu') hv.2, by rintro rfl; exact ⟨⟨hy,hu'⟩,rfl⟩⟩
      simp [hsing]
    · rw [indicator_of_notMem h, show fiber (p ⁻¹' U ∩ B) p y = ∅ from
        eq_empty_of_forall_notMem fun u hu => h ⟨hu.2 ▸ (show p u ∈ U from hu.1.1),u,hu.1.2,hu.2⟩]
      simp
  rw [hcount,lintegral_indicator (hu.inter (hb.image_of_continuousOn_injOn hc (hi.mono hs))),
    setLIntegral_one]


def coneChart (p : E d → E n) (z : E (d+1)) :=
  (splitCoord d z).1 • p (splitCoord d z).2

theorem polarDeriv (ho : IsOpen D) (hd : ContDiffOn ℝ ∞ p D)
    (hj : ∀ a ∈ D, Function.Injective (fderiv ℝ p a))
    (hu : ∀ a ∈ D, ‖p a‖ = 1) (z : E (d+1))
    (hz : splitCoord d z ∈ Ioi (0 : ℝ) ×ˢ D) :
    ContDiffAt ℝ ∞ (coneChart p) z ∧
    Function.Injective (fderiv ℝ (coneChart p) z) ∧
    columnJacobianAtENNReal (coneChart p) z =
      ENNReal.ofReal ((splitCoord d z).1 ^ d) *
        columnJacobianAtENNReal p (splitCoord d z).2 := by
  let e := splitCoord d
  let a := (e z).2
  let r := (e z).1
  have hr : 0 < r := hz.1
  have ha : a ∈ D := hz.2
  have hp := hd.contDiffAt (ho.mem_nhds ha)
  have hd' := (hp.differentiableAt (by simp)).hasFDerivAt
  have hm : ContDiffAt ℝ ∞ (coneChart p) z :=
    e.contDiff.contDiffAt.fst.smul (hp.comp z e.contDiff.contDiffAt.snd)
  have hor (v) : ⟪p a,fderiv ℝ p a v⟫_ℝ = 0 := by
    have h := (hd'.inner ℝ hd').unique ((hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) a).congr_of_eventuallyEq
      (by filter_upwards [ho.mem_nhds ha] with u h using by simp [hu u h]))
    have hh := DFunLike.congr_fun h v
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,
      fderivInnerCLM_apply,zero_apply] at hh
    rw [real_inner_comm (p a)] at hh
    linarith
  have hb (v) : fderiv ℝ (coneChart p) z v = (e v).1 • p a + r • fderiv ℝ p a (e v).2 := by
    have H := (e.hasFDerivAt (x := z)).fst.smul (hd'.comp z (e.hasFDerivAt.snd))
    rw [show fderiv ℝ (coneChart p) z = _ from H.fderiv]
    rw [add_comm ((e v).1 • p a)]
    rfl
  refine ⟨hm,?_,?_⟩
  · intro u v huv
    rw [hb,hb] at huv
    have he := congrArg (fun w => ⟪p a,w⟫_ℝ) huv
    simp [inner_add_right,real_inner_smul_right,hu a ha,hor] at he
    rw [he] at huv
    exact e.injective (Prod.ext he (hj a ha (smul_right_injective (E n) hr.ne' (add_left_cancel huv))))
  · simp only [columnJacobianAtENNReal,columnJacobianAt,ite_eq_left (hm.differentiableAt (by simp)),
      ite_eq_left (show DifferentiableAt ℝ p (splitCoord d z).2 from hd'.differentiableAt)]
    rw [gramPolar (hu a ha) hr _ hor _ hb,ENNReal.ofReal_mul (by positivity)]

def radialMeasure (d : ℕ) :=
  (volume.restrict (Ioi (0 : ℝ))).withDensity (fun r => ENNReal.ofReal (r ^ d))

theorem uniqueRay {u v : E n} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (h : r • u = t • v) : r = t ∧ u = v := by
  have he := congrArg norm h
  simp [norm_smul,hu,hv,abs_of_pos hr,abs_of_pos ht] at he
  subst t
  exact ⟨rfl,smul_right_injective (E n) hr.ne' h⟩

theorem splitMeasure (d : ℕ) : MeasurePreserving (splitCoord d) volume
    (volume.prod volume) :=
  (WithLp.volume_preserving_ofLp ℝ (E d)).comp (splitIso d).measurePreserving

set_option maxHeartbeats 900000 in
theorem chartMeasure (ho : IsOpen D) (hd : ContDiffOn ℝ ∞ p D)
    (hj : ∀ a ∈ D, Function.Injective (fderiv ℝ p a))
    (hu : ∀ a ∈ D, ‖p a‖ = 1) (hb : MeasurableSet B) (hs : B ⊆ D) :
    let V := Ioi (0 : ℝ) ×ˢ B
    ((volume.restrict (splitCoord d ⁻¹' V)).withDensity
        (columnJacobianAtENNReal (coneChart p))).map (coneChart p) =
      ((radialMeasure d).prod (((volume.restrict B).withDensity
        (columnJacobianAtENNReal p)).map p)).map (fun z : ℝ × E n => z.1 • z.2) := by
  intro V
  let e := splitCoord d
  let J := columnJacobianAtENNReal p
  let g := fun z : ℝ × E d => ENNReal.ofReal (z.1 ^ d) * J z.2
  have hV : MeasurableSet V := measurableSet_Ioi.prod hb
  have he := e.continuous.measurable hV
  have hc : ContinuousOn (coneChart p) (e ⁻¹' V) :=
    fun z hz => (polarDeriv ho hd hj hu z ⟨hz.1,hs hz.2⟩).1.continuousAt.continuousWithinAt
  have hp := ((hd.continuousOn.mono hs).aemeasurable hb (μ := volume)).mono_ac
    (withDensity_absolutelyContinuous _ J)
  have hJ : AEMeasurable J (volume.restrict B) :=
    (A056.Area.jac_meas ho (patchLip ho hd)).ennreal_ofReal.mono_measure
      (Measure.restrict_mono hs le_rfl)
  have hr : AEMeasurable (fun r : ℝ => ENNReal.ofReal (r^d)) (volume.restrict (Ioi 0)) :=
    (measurable_id.pow_const d).ennreal_ofReal.aemeasurable
  have hmap := Measure.map_prod_map_of_aemeasurable (radialMeasure d) _ aemeasurable_id hp
  rw [Measure.map_id] at hmap
  ext U hU
  have hm : Measurable (fun z : ℝ × E n => z.1 • z.2) := measurable_fst.smul measurable_snd
  rw [Measure.map_apply_of_aemeasurable ((hc.aemeasurable he).mono_ac
    (withDensity_absolutelyContinuous _ _)) hU,Measure.map_apply hm hU,hmap,
    Measure.map_apply_of_aemeasurable (aemeasurable_id.prodMap hp) (hm hU)]
  unfold radialMeasure
  rw [prod_withDensity₀ hr hJ,Measure.prod_restrict,withDensity_apply',withDensity_apply',
    Measure.restrict_restrict' he,Measure.restrict_restrict' hV]
  let A := (fun z : ℝ × E d => z.1 • p z.2) ⁻¹' U ∩ V
  change (∫⁻ z in e ⁻¹' A, columnJacobianAtENNReal (coneChart p) z) =
    ∫⁻ z in A, g z ∂volume.prod volume
  have h := (splitMeasure d).setLIntegral_comp_emb e.toHomeomorph.measurableEmbedding g (e ⁻¹' A)
  rw [show splitCoord d '' (e ⁻¹' A) = A from e.surjective.image_preimage A] at h
  rw [← h]
  apply setLIntegral_congr_fun (preimagePatch hc he hU)
  intro z hz
  exact (polarDeriv ho hd hj hu z ⟨hz.2.1,hs hz.2.2⟩).2.2

def AreaLaw {m : ℕ} (S : Set (E (m+1))) : Prop :=
  MeasurableSet (regularCone S) ∧ SFinite (linkArea S) ∧
    coneArea S = ((radialMeasure (m-1)).prod (linkArea S)).map
      (fun z : ℝ × E (m+1) => z.1 • z.2)

set_option maxHeartbeats 800000 in
theorem chartLaw {q : E d → E (d+1+1)} (hm : 1 ≤ d) (ho : IsOpen D)
    (hd : ContDiffOn ℝ ∞ q D) (hi : InjOn q D)
    (hj : ∀ a ∈ D, Function.Injective (fderiv ℝ q a))
    (hu : ∀ a ∈ D, ‖q a‖ = 1) (hb : MeasurableSet B) (hs : B ⊆ D) :
    AreaLaw (q '' B) := by
  let e := splitCoord d
  let V := e ⁻¹' (Ioi (0 : ℝ) ×ˢ D)
  let U := e ⁻¹' (Ioi (0 : ℝ) ×ˢ B)
  have hV : IsOpen V := (isOpen_Ioi.prod ho).preimage e.continuous
  have hU : MeasurableSet U := e.continuous.measurable (measurableSet_Ioi.prod hb)
  have hsub : U ⊆ V := fun z hz => ⟨hz.1,hs hz.2⟩
  have hdiff : ContDiffOn ℝ ∞ (coneChart q) V :=
    fun z hz => (polarDeriv ho hd hj hu z hz).1.contDiffWithinAt
  have hinj : InjOn (coneChart q) V := by
    intro z hz w hw he
    have hh := uniqueRay (hu _ hz.2) (hu _ hw.2) hz.1 hw.1 he
    exact e.injective (Prod.ext hh.1 (hi hz.2 hw.2 hh.2))
  have him : regularCone (q '' B) = coneChart q '' U := by
    ext y
    constructor
    · rintro ⟨r,hr,_,⟨a,ha,rfl⟩,rfl⟩
      refine ⟨e.symm (r,a),?_,?_⟩
      · change e (e.symm (r,a)) ∈ Ioi (0 : ℝ) ×ˢ B
        rw [e.apply_symm_apply]
        exact ⟨hr,ha⟩
      · change (e (e.symm (r,a))).1 • q (e (e.symm (r,a))).2 = _
        rw [e.apply_symm_apply]
    · rintro ⟨z,hz,rfl⟩
      exact ⟨(e z).1,hz.1,_,mem_image_of_mem q hz.2,rfl⟩
  have harea : linkArea (q '' B) =
      ((volume.restrict B).withDensity (columnJacobianAtENNReal q)).map q :=
    patchArea hm (by omega) ho hd hi hj hb hs
  refine ⟨him.symm ▸ hU.image_of_continuousOn_injOn (hdiff.continuousOn.mono hsub)
    (hinj.mono hsub),by rw [harea]; infer_instance,?_⟩
  unfold coneArea
  rw [him,patchArea (by omega) (by omega) hV hdiff hinj
    (fun z hz => (polarDeriv ho hd hj hu z hz).2.1) hU hsub,harea]
  exact chartMeasure ho hd hj hu hb hs

variable {m : ℕ} {S R : Set (E (m+1))}

theorem areaUnion (hS : AreaLaw S) (hR : AreaLaw R) (hm : MeasurableSet R)
    (hs : S ⊆ Metric.sphere 0 1) (hr : R ⊆ Metric.sphere 0 1)
    (hdis : Disjoint S R) : AreaLaw (S ∪ R) := by
  have he : regularCone (S ∪ R) = regularCone S ∪ regularCone R := by
    ext y
    constructor
    · rintro ⟨r,h,x,hx|hx,e⟩
      · exact Or.inl ⟨r,h,x,hx,e⟩
      · exact Or.inr ⟨r,h,x,hx,e⟩
    · rintro (⟨r,h,x,hx,e⟩|⟨r,h,x,hx,e⟩)
      · exact ⟨r,h,x,Or.inl hx,e⟩
      · exact ⟨r,h,x,Or.inr hx,e⟩
  have hd : Disjoint (regularCone S) (regularCone R) := by
    apply disjoint_left.mpr
    rintro _ ⟨r,h,x,hx,rfl⟩ ⟨t,k,y,hy,e⟩
    have eq := (uniqueRay (mem_sphere_zero_iff_norm.mp (hs hx))
      (mem_sphere_zero_iff_norm.mp (hr hy)) h k e).2
    exact disjoint_left.mp hdis hx (eq.symm ▸ hy)
  have ha : linkArea (S ∪ R) = linkArea S + linkArea R := Measure.restrict_union hdis hm
  have hc : coneArea (S ∪ R) = coneArea S + coneArea R := by
    unfold coneArea
    rw [he,Measure.restrict_union hd hR.1]
  have := hS.2.1
  have := hR.2.1
  have : SFinite (radialMeasure (m-1)) := by unfold radialMeasure; infer_instance
  refine ⟨by rw [he]; exact hS.1.union hR.1,by rw [ha]; infer_instance,?_⟩
  rw [hc,hS.2.2,hR.2.2,ha,Measure.prod_add,Measure.map_add (f := fun z : ℝ × E (m+1) => z.1 • z.2) _ _
    (measurable_fst.smul measurable_snd)]

theorem emptyArea : AreaLaw (∅ : Set (E (m+1))) := by
  have h : regularCone (∅ : Set (E (m+1))) = ∅ := by ext; simp [regularCone]
  refine ⟨by rw [h]; exact MeasurableSet.empty,?_,?_⟩
  · simp only [linkArea,Measure.restrict_empty]
    infer_instance
  · simp [coneArea,linkArea,h]

theorem areaLaw {T : E (m+1) → Submodule ℝ (E (m+1))} (hm : 2 ≤ m)
    (hc : IsCompact S) (hl : IsLink S T) : AreaLaw S := by
  cases m with
  | zero => omega
  | succ d =>
    let Good := fun K : Set (E (d+1+1)) => ∃ W, K ⊆ W ∧ MeasurableSet W ∧
      ∀ B ⊆ W, MeasurableSet B → B ⊆ S → AreaLaw B
    suffices Good S by
      obtain ⟨W,hW,_,h⟩ := this
      exact h S hW hc.measurableSet Subset.rfl
    apply hc.induction_on (p := Good)
    · refine ⟨∅,Subset.rfl,MeasurableSet.empty,?_⟩
      intro B hB _ _
      rw [subset_empty_iff.mp hB]
      exact emptyArea
    · rintro K L hk ⟨W,hw,hwm,h⟩
      exact ⟨W,hk.trans hw,hwm,h⟩
    · rintro K L ⟨U,hu,hmu,h₁⟩ ⟨V,hv,hmv,h₂⟩
      refine ⟨U ∪ V,union_subset_union hu hv,hmu.union hmv,?_⟩
      intro B hB hb hs
      have hsub : B \ (B ∩ U) ⊆ V := by
        intro y hy
        exact (hB hy.1).resolve_left (fun h => hy.2 ⟨hy.1,h⟩)
      have h := areaUnion (h₁ _ inter_subset_right (hb.inter hmu) (inter_subset_left.trans hs))
        (h₂ _ hsub (hb.diff (hb.inter hmu)) (sdiff_subset.trans hs)) (hb.diff (hb.inter hmu))
        (inter_subset_left.trans (hs.trans hl.2.1)) (sdiff_subset.trans (hs.trans hl.2.1))
        disjoint_sdiff_right
      rwa [union_sdiff_cancel inter_subset_left] at h
    · intro x hx
      obtain ⟨D,O,q,hD,hO,hxO,hi,he,hd,hj⟩ := hl.2.2 x hx
      refine ⟨O,mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hxO),O,Subset.rfl,hO.measurableSet,?_⟩
      intro B hb hmB hs
      have eq : q '' (q ⁻¹' B ∩ D) = B := by
        rw [image_preimage_inter,hi,inter_eq_left.mpr (subset_inter hs hb)]
      have hin : InjOn q D := by
        intro a ha b hb heq
        exact congrArg Subtype.val (he.injective (a₁ := ⟨a,ha⟩) (a₂ := ⟨b,hb⟩) heq)
      have hu (a) (ha : a ∈ D) : ‖q a‖ = 1 := by
        have h : q a ∈ S ∩ O := hi ▸ mem_image_of_mem q ha
        exact mem_sphere_zero_iff_norm.mp (hl.2.1 h.1)
      rw [← eq]
      exact chartLaw (by omega) hD hd hin (fun a ha => (hj a ha).1) hu
        (preimagePatch hd.continuousOn hD.measurableSet hmB) inter_subset_right
end A056.MinimalLink

namespace A056
open SmoothLink MinimalLink

set_option maxHeartbeats 800000 in
theorem minimalLink : minimalLinkSpec := by
  intro m s C hm _ hmin hb hne hc hsm
  obtain ⟨n,hn,hplanes,hred,hl,hp,hN,hu,hgeo⟩ :=
    polarGeometry smoothSupportSides hm hmin hb hc hsm
  let N := reducedNormal C.weight n
  let S := link C
  let P := conePlane N
  have hstat := PerimeterStationarity.stationary hmin hb
  have hz := fun y hy => traceOnCone smoothSupportSides hmin hstat hn hplanes hsm
    (GrassmannPush.weight_radon C).2.1 carrier_eq (punctured hc) hp hu (x := y) hy
  refine ⟨linkPlane N,P,N,nonempty_link hc hm hne,compact_link C,hl,punctured hc,hp,hN,hu,
    ⟨n,hn,fun y hy => ⟨hred y hy,rfl⟩⟩,(areaLaw hm (compact_link C) hl).2.2,?_⟩
  intro x hx
  have hx' : x ∈ regularCone S := ⟨1,one_pos,x,hx,(one_smul ℝ x).symm⟩
  constructor
  · apply linkTrace hl hN hu hx _ (hz x hx')
    simpa only [one_smul] using (hgeo x hx 1 one_pos).2.2.2.1
  intro r hr
  obtain ⟨hray,hsp,hmetric,hrad,hang⟩ := hgeo x hx r hr
  refine ⟨hray,hsp,hmetric,hrad,hang,?_⟩
  have h := hz (r • x) ⟨r,hr,x,hx,rfl⟩
  rw [tr_frame] at h
  rw [← (neg_zero : -(0 : ℝ) = 0),← h,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold coneShape shape project
  rw [Submodule.starProjection_eq_self_iff.mpr
    (show frame P (r • x) i ∈ P (r • x) from Submodule.coe_mem _),inner_neg_left]

end A056
