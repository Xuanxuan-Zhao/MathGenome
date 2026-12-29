import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.GraphStripTransfer

noncomputable section
open MeasureTheory Set Filter Metric
open scoped ContDiff Topology
namespace FourVolumes.AN05.GraphStripTransfer
open NormalSymbol Tangential GraphSmoothing

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] {n m l : ℕ}
  (e : E ≃L[ℂ] Fiber m) (f : F ≃L[ℂ] Fiber l)

def packing : (E →L[ℂ] F) →L[ℝ] Mat m l :=
  (ContinuousLinearMap.restrictScalarsL ℂ (Fiber m) (Fiber l) ℝ ℝ).comp
    ((((ContinuousLinearMap.compL ℂ (Fiber m) F (Fiber l)) f.toContinuousLinearMap).comp
      ((ContinuousLinearMap.compL ℂ (Fiber m) E F).flip e.symm.toContinuousLinearMap)).restrictScalars ℝ)

@[simp] lemma packed (T : E →L[ℂ] F) (x : E) : pack e f T (e x) = f (T x) := by
  change f (T (e.symm (e x))) = _
  rw [e.symm_apply_apply]

lemma testDeriv {θ : Flat n → ℝ} {b : Flat n → E →L[ℂ] F} {x : Flat n}
    (ht : DifferentiableAt ℝ θ x) (hb : DifferentiableAt ℝ b x)
    (j : Fin l) (d : Flat n) (z : E) :
    let r := (ContinuousLinearMap.proj j : Fiber l →L[ℂ] ℂ).comp f.toContinuousLinearMap
    fderiv ℝ (fun y => (θ y • r).comp (b y)) x d z =
      θ x • f (fderiv ℝ b x d z) j + fderiv ℝ θ x d • f (b x z) j := by
  intro r
  let T := ((ContinuousLinearMap.compL ℂ E F ℂ) r).restrictScalars ℝ
  have h : (fun y => (θ y • r).comp (b y)) = fun y => θ y • (T ∘ b) y := rfl
  rw [h, fderiv_fun_smul ht (T.differentiableAt.comp x hb),
    (T.hasFDerivAt.comp x hb.hasFDerivAt).fderiv]
  rfl

lemma db_pack {b : Flat n → E →L[ℂ] F} {x : Flat n}
    (hb : DifferentiableAt ℝ b x) (i : Tang n) (z : E) :
    db (fun y => pack e f (b y)) i x (e z) = f (fderiv ℝ b x (axis i,0) z) := by
  change fderiv ℝ (packing e f ∘ b) x (axis i,0) (e z) = _
  rw [((packing e f).hasFDerivAt.comp x hb.hasFDerivAt).fderiv]
  exact packed e f _ _

lemma liftIntegral {U : Set (Flat n)} {a : ℝ}
    (hu : MeasurableSet U) (hs : U ⊆ strip (n*2-1) a)
    (g h : Flat n → Fiber l)
    (hg : Integrable g (μ _ a))
    (hz : ∀ x ∉ U, g x = 0 ∧ h x = 0)
    (hi : ∀ j, IntegrableOn (fun x => (g x - h x) j) U ∧
      (∫ x in U, (g x - h x) j) = 0) :
    (∫ x, g x ∂μ _ a) = ∫ x, h x ∂μ _ a := by
  have eq : U.indicator (g - h) = g - h := by
    ext x j
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx]
    · simp [hx,(hz x hx).1,(hz x hx).2]
  have hd : Integrable (g - h) (μ _ a) := by
    rw [← eq, integrable_indicator_iff hu, IntegrableOn, μ,
      Measure.restrict_restrict_of_subset hs]
    exact integrable_pi_iff.mpr fun j => (hi j).1
  have zero : (∫ x, (g - h) x ∂μ _ a) = 0 := by
    rw [← eq, integral_indicator hu, μ, Measure.restrict_restrict_of_subset hs]
    ext j
    exact ((ContinuousLinearMap.proj j : Fiber l →L[ℂ] ℂ).integral_comp_comm
      (show Integrable (g - h) (volume.restrict U) from
        integrable_pi_iff.mpr fun k => (hi k).1)).symm.trans (hi j).2
  have hh : Integrable h (μ _ a) := by simpa using hg.sub hd
  simp only [Pi.sub_apply, integral_sub hg hh, sub_eq_zero] at zero
  exact zero

set_option maxHeartbeats 800000 in
lemma transfer (L : System n E F) (A : E →L[ℂ] F)
    {a : ℝ} {O K : Set (FaceSpace n)} (ho : IsOpen O)
    (χ : FaceSpace n → ℝ) (hc : ContDiff ℝ ∞ χ)
    (hb : ∀ x, ‖χ x‖ ≤ 1) (hs : tsupport χ ⊆ O)
    (hk : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, χ y = 1)
    (c : Coeff (n*2-1) m l) :
    let U := O ×ˢ Ioo (-a) 0
    (∀ x ∈ U, L.A x = A) →
    (∀ i, ∀ x ∈ U, DifferentiableAt ℝ (L.B i) x) →
    (∀ x ∈ U, x.1 ∈ K → c x = pack e f (L.C x)) →
    ∀ (v : Flat n → E) (w : Flat n → F), MemLp v 2 (volume.restrict U) →
      MemLp w 2 (volume.restrict U) →
      (∀ᵐ x ∂volume.restrict U, x.1 ∉ K → v x = 0) → L.Weak U v w →
      ∃ y, Graph a (pack e f A) (fun i x => pack e f (L.B i x)) c
        (U.indicator (e ∘ v)) y := by
  intro U ha hd he v w hv hw hz weak
  have hu : IsOpen U := ho.prod isOpen_Ioo
  have sub : U ⊆ strip (n*2-1) a := fun x hx => hx.2
  let r : Flat n → ℝ := χ ∘ Prod.fst
  have hr : ContDiff ℝ ∞ r := hc.comp contDiff_fst
  have hr' : MemLp r ⊤ (volume.restrict U) :=
    memLp_top_of_bound hr.continuous.aestronglyMeasurable 1 (Eventually.of_forall fun x => hb x.1)
  let y := U.indicator (r • (f ∘ w))
  have hy : MemLp y 2 (μ _ a) := by
    unfold y μ
    rw [memLp_indicator_iff_restrict hu.measurableSet.nullMeasurableSet,
      Measure.restrict_restrict_of_subset sub]
    exact hr'.smul (hw.continuousLinearMap_comp f.toContinuousLinearMap)
  refine ⟨y, ?_, hy, ?_⟩
  · rw [μ, memLp_indicator_iff_restrict hu.measurableSet.nullMeasurableSet,
      Measure.restrict_restrict_of_subset sub]
    exact hv.continuousLinearMap_comp e.toContinuousLinearMap
  intro φ hφ hcomp ht
  apply liftIntegral hu.measurableSet sub
  · have : IsFiniteMeasureOnCompacts (μ (n*2-1) a) := by unfold μ; infer_instance
    exact (memLp_one_iff_integrable.mp
      ((hφ.continuous.memLp_of_hasCompactSupport (p := 2) hcomp).smul hy))
  · intro x hx
    simp [y,hx]
  intro j
  let θ := fun x => φ x * r x
  let P := (ContinuousLinearMap.proj j : Fiber l →L[ℂ] ℂ).comp f.toContinuousLinearMap
  let ψ := fun x => θ x • P
  have hθ : ContDiff ℝ ∞ θ := hφ.mul hr
  have t : tsupport ψ ⊆ tsupport θ := tsupport_smul_subset_left θ (fun _ => P)
  have ts : tsupport ψ ⊆ tsupport φ := t.trans tsupport_mul_subset_left
  have tr : tsupport r ⊆ Prod.fst ⁻¹' tsupport χ :=
    closure_minimal (fun x hx => subset_closure (show x.1 ∈ Function.support χ from hx))
      ((isClosed_tsupport _).preimage continuous_fst)
  have tu : tsupport ψ ⊆ U := fun x hx =>
    ⟨hs (tr (tsupport_mul_subset_right (t hx))),ht (ts hx)⟩
  obtain ⟨h1,h2⟩ := weak ψ (hθ.smul contDiff_const).contDiffOn
    ((show IsCompact (tsupport φ) from hcomp).of_isClosed_subset (isClosed_tsupport _) ts) tu
  suffices heq : (fun x => ψ x (w x - L.C x (v x)) +
      fderiv ℝ (fun z => (ψ z).comp (L.A z)) x (0,1) (v x) +
      ∑ i, fderiv ℝ (fun z => (ψ z).comp (L.B i z)) x (axis i,0) (v x)) =ᵐ[volume.restrict U]
      (fun x => (φ x • y x - (φ x • c x (U.indicator (e ∘ v) x) -
      fderiv ℝ φ x (0,1) • pack e f A (U.indicator (e ∘ v) x) -
      ∑ i : Tang n, (fderiv ℝ φ x (axis i,0) • pack e f (L.B i x) (U.indicator (e ∘ v) x) +
        φ x • db (fun z => pack e f (L.B i z)) i x (U.indicator (e ∘ v) x)))) j) from
    ⟨Integrable.congr h1 heq, (integral_congr_ae heq.symm).trans h2⟩
  filter_upwards [hz, ae_restrict_mem hu.measurableSet] with x hx xu
  have hyx : y x = r x • f (w x) := indicator_of_mem xu (r • (f ∘ w))
  simp only [hyx,indicator_of_mem xu, Function.comp_apply]
  by_cases xk : x.1 ∈ K
  · have hloc : θ =ᶠ[𝓝 x] φ := by
      filter_upwards [(continuousAt_fst.eventually (hk x.1 xk))] with z hz'
      exact show φ z * χ z.1 = φ z by rw [hz', mul_one]
    have hrx : r x = 1 := (hk x.1 xk).self_of_nhds
    have heA : L.A =ᶠ[𝓝 x] fun _ => A := by filter_upwards [hu.mem_nhds xu] with z hz' using ha z hz'
    have hda : DifferentiableAt ℝ L.A x := differentiableAt_const _ |>.congr_of_eventuallyEq heA
    have hdt := hθ.differentiable (by simp) x
    unfold ψ
    simp only [testDeriv f hdt hda, testDeriv f hdt (hd _ x xu), heA.fderiv_eq,
      fderiv_fun_const, zero_apply, ha x xu, hloc.fderiv_eq, hloc.eq_of_nhds,
      he x xu xk, hrx, one_smul, packed, db_pack e f (hd _ x xu), P,
      smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, ContinuousLinearEquiv.coe_coe,
      map_sub, map_zero, Pi.sub_apply, Pi.add_apply, Pi.zero_apply, Pi.smul_apply,
      Finset.sum_apply, smul_zero, Finset.sum_add_distrib]
    abel
  · simp [hx xk,ψ,θ,P,mul_smul]

set_option maxHeartbeats 800000 in
theorem weak_to_strip : Expected.weak_to_strip := by
  intro E F _ _ _ _ n m l e f L A a ha O K V ho hob _ hkv hv hvo U W hA hB hC
  have hU : IsOpen U := ho.prod isOpen_Ioo
  have hcl : closure U = closure O ×ˢ Icc (-a) 0 := by
    unfold U
    rw [closure_prod_eq,closure_Ioo (neg_lt_zero.mpr ha).ne]
  have hcU : IsCompact (closure U) := hcl.symm ▸ hob.isCompact_closure.prod isCompact_Icc
  have hcV : IsCompact (closure V) := (hob.subset (subset_closure.trans hvo)).isCompact_closure
  obtain ⟨δ,hδ,hs⟩ := hcV.exists_cthickening_subset_open ho hvo
  obtain ⟨χ,hχ,hbound,hsupp,hχ1⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := (⊤ : ℕ∞)) (isOpen_thickening (δ := δ) (E := closure V)) isClosed_cthickening
    (cthickening_subset_thickening' hδ (half_lt_self hδ) (closure V))
  have ht : tsupport χ ⊆ O := by
    unfold tsupport
    rw [hsupp]
    exact (closure_minimal (thickening_subset_cthickening _ _) isClosed_cthickening).trans hs
  have hone (z : FaceSpace n) (hz : z ∈ V) : χ z = 1 :=
    (hχ1 z).mp (self_subset_cthickening _ (subset_closure hz))
  let c : Coeff (n*2-1) m l := fun p => χ p.1 • pack e f (L.C p)
  have ce (p : Flat n) (hp : p.1 ∈ V) : c p = pack e f (L.C p) := by
    simp [c,hone _ hp]
  have cc : ContinuousOn c (closure U) :=
    (hχ.continuous.comp continuous_fst).continuousOn.smul
      ((packing e f).continuous.comp_continuousOn hC)
  have cz (p : Flat n) (hp : p.1 ∉ tsupport χ) : c p = 0 := by
    ext z j
    simp [c,image_eq_zero_of_notMem_tsupport hp]
  refine ⟨fun i x => pack e f (L.B i x),c,?_,?_,?_,?_,?_⟩
  · intro i p hp
    have hx : p ∈ closure U := by
      rw [hcl]
      exact ⟨subset_closure (hvo (subset_closure (hkv hp.1))),hp.2⟩
    exact (packing e f).contDiff.contDiffAt.comp p (hB i p hx)
  · constructor
    · intro p hp
      by_cases h : p.1 ∈ tsupport χ
      · exact (cc.continuousAt (mem_of_superset (hU.mem_nhds
          (show p ∈ U from ⟨ht h,hp⟩)) subset_closure)).continuousWithinAt
      · apply ContinuousAt.continuousWithinAt
        apply (continuousAt_const (y := (0 : Mat m l))).congr_of_eventuallyEq
        filter_upwards [continuousAt_fst.eventually
          ((isClosed_tsupport χ).isOpen_compl.mem_nhds h)] with z hz
        exact cz z hz
    · obtain ⟨M,hM⟩ := hcU.exists_bound_of_continuousOn cc
      refine ⟨max M 0, fun p hp => ?_⟩
      by_cases h : p.1 ∈ tsupport χ
      · exact (hM p (subset_closure (show p ∈ U from ⟨ht h,hp⟩))).trans (le_max_left _ _)
      · rw [cz p h,norm_zero]
        exact le_max_right _ _
  · exact fun p hp => ⟨fun _ => rfl,ce p hp.1⟩
  · intro u p hp hu
    have hdu : fderiv ℝ (e ∘ u) p =
        (e.toContinuousLinearMap.restrictScalars ℝ).comp (fderiv ℝ u p) :=
      ((e.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp p hu.hasFDerivAt).fderiv
    rw [applySystem,ce p hp.1,hA p ⟨hvo (subset_closure hp.1),hp.2⟩,hdu]
    have er (z : E) : (e.toContinuousLinearMap.restrictScalars ℝ) z = e z := rfl
    simp only [ContinuousLinearMap.comp_apply,er,Function.comp_apply,packed,map_add,map_sum]
  · apply transfer e f L A ho χ hχ _ ht _ c hA
    · exact fun i x hx => (hB i x (subset_closure hx)).differentiableAt (by simp)
    · exact fun p _ hk => ce p (hkv hk)
    · intro x
      have h := hbound (mem_range_self x)
      rw [Real.norm_eq_abs,abs_of_nonneg h.1]
      exact h.2
    · intro x hx
      filter_upwards [hv.mem_nhds (hkv hx)] with z hz using hone z hz

end FourVolumes.AN05.GraphStripTransfer
