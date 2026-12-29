import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.AN18_D03_PERIMETER_SPLITTING
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.BVProduct
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.PerimeterStationarity
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.TranslationSpine
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.OffVertexTranslation
import Batteries.Tactic.OpenPrivate
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.AN18_D02_MINIMIZER_BLOWUP
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.ProductCompetitor
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace CompactlySupported ContDiff
namespace A056.PerimeterSplitting
open Varifold Varifold.SpineProof
open private A056.Varifold.fixed from MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.RadialHomogeneity

-- The radial part of the spine argument works even for the zero measure.
private lemma parallel {n m : ℕ} {s : Set (E n)} (hs : GloballyMinimizesPerimeter s)
    (C : Varifold (univ : Set (E n)) m) (hb : C.IsUnitBoundary s)
    (hm : 1 ≤ m) (hc : C.IsCone) (v : E n) (hv : C.TranslationInvariant v) :
    Smoothing.weak univ [v] (Smoothing.byFunction univ (characteristic s)) 0 := by
  have hstat := PerimeterStationarity.stationary hs hb
  obtain ⟨_,ν,T,hp,hT,hproj,hmap⟩ := hb
  have ha := C.val.support_mem_ae
  rw [hmap] at ha
  have ha' := (ae_map_iff (aemeasurable_id.prodMk hT)
    Measure.isClosed_support.measurableSet).mp ha
  intro f hf hk _
  let X := fun x => f x • v
  have hf' : ContDiff ℝ 1 f := hf.of_le (by simp)
  have hX : IsBVTest univ X :=
    ⟨hf'.smul contDiff_const,hk.smul_right (f' := fun _ => v),subset_univ _⟩
  have flux := (PerimeterScaling.outward_iff isOpen_univ hs.2.1
    (GrassmannPush.weight_radon C) hp.1 hp.2.1).mp hp X hX
  have hd (x : E n) : divergence X x = fderiv ℝ f x v := by
    have der := ((hf'.differentiable one_ne_zero x).hasFDerivAt).smul_const v
    rw [divergence, show fderiv ℝ X x = _ from der.fderiv]
    exact LinearMap.trace_smulRight _ _
  have hz : (∫ x, ⟪X x.val, ν x⟫ ∂C.weight) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ha',hproj,hp.2.1] with x hx ht hu
    have h (a : E n) (e : C.theta a = C.theta 0) :=
      A056.Varifold.fixed C a hm hstat (SpineProof.constant C hm hstat hc a e) (x,T x) (by rw [hmap]; exact hx)
    have eq := congrArg₂ (· - ·) (h 0 rfl) (h v (shift_theta C v hv))
    change (T x).val (x.val - 0) - (T x).val (x.val - v) = x.val - 0 - (x.val - v) at eq
    rw [← map_sub, sub_zero, sub_sub_cancel, ht, sub_eq_self, smul_eq_zero] at eq
    have hn := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
    unfold X
    rw [real_inner_smul_left,real_inner_comm,eq.resolve_right hn,mul_zero,Pi.zero_apply]
  rw [hz] at flux
  simp only [BV.action,hd] at flux
  simpa [Smoothing.byFunction,Smoothing.diff,smul_eq_mul,mul_comm,integral_neg] using
    congrArg Neg.neg flux.symm

theorem split_conditional (minimal : ProductCompetitor.spec) : PerimeterSplittingSpec.split := by
  intro m k hm s hs C hb hc L J hL
  obtain ⟨t,_,he,ht⟩ := BVProduct.split L J s ⟨subset_univ _,hs.2.1,hs.2.2.1⟩
    (fun v hv => parallel hs C hb hm hc v (hL v hv))
  exact ⟨t,minimal L J s t hs he,he,ht⟩

theorem translations_conditional : PerimeterSplittingSpec.translations := by
  intro N m C T y hc ht a
  exact offVertexTranslation C T y hc ht a

private lemma decreasing {r : ℕ → ℝ} (hr : ∀ i, 0 < r i) (hl : Tendsto r atTop (𝓝 0)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Antitone (r ∘ ψ) := by
  have step (i : ℕ) : ∃ j, i < j ∧ r j < r i :=
    ((eventually_gt_atTop i).and (hl.eventually (gt_mem_nhds (hr i)))).exists
  choose nextIndex hn hd using step
  let ψ : ℕ → ℕ := Nat.rec 0 (fun _ i => nextIndex i)
  exact ⟨ψ,strictMono_nat_of_lt_succ (fun i => hn (ψ i)),
    (strictAnti_nat_of_succ_lt (f := r ∘ ψ) (fun i => hd (ψ i))).antitone⟩

theorem tangent_conditional (blow : MinimizerBlowupSpec.statement) :
    PerimeterSplittingSpec.tangent := by
  intro m hm s hs C T hb y hy r hr hl ht
  obtain ⟨ψ,hψ,hdec⟩ := decreasing hr hl
  obtain ⟨φ,F,B,hφ,hF,hcone,hB,hn,hL,_,hlim⟩ :=
    blow hm hs C hb y hy (r ∘ ψ) (fun i => hr (ψ i)) hdec (hl.comp hψ.tendsto_atTop)
  have hmono := hψ.comp hφ
  have he : T = B := by
    let : LocallyCompactSpace (univ : Set (E (m+1))) := isOpen_univ.locallyCompactSpace
    let : CompactSpace (G (m+1) m) := plane_compact _ _
    let := T.property.2.2.2.2.1
    let := B.property.2.2.2.2.1
    apply Subtype.ext
    apply Measure.ext_of_integral_eq_on_compactlySupported
    intro f
    let e := Homeomorph.prodCongr (Homeomorph.Set.univ (E (m+1))).symm
      (Homeomorph.refl (G (m+1) m))
    let g : C_c(E (m+1) × G (m+1) m, ℝ) :=
      ⟨⟨f ∘ e, f.continuous.comp e.continuous⟩,f.hasCompactSupport.comp_homeomorph e⟩
    apply tendsto_nhds_unique ((ht.2 f).comp hmono.tendsto_atTop)
    refine (hlim g).congr' (Eventually.of_forall fun i => ?_)
    dsimp only [Function.comp_apply, Varifold.ambientRescale]
    symm
    refine integral_map (f := ⇑f) ?_ f.continuous.aestronglyMeasurable
    exact ((measurable_subtype_coe.comp measurable_fst).subtype_mk.prodMk measurable_snd).aemeasurable
  subst B
  exact ⟨ψ ∘ φ,F,hmono,hF,hcone,hB,hn,hL⟩

end A056.PerimeterSplitting

theorem _root_.«A056».«PerimeterSplitting».«split» : _root_.«A056».«PerimeterSplittingSpec».«split» :=
  @_root_.«A056».«PerimeterSplitting».«split_conditional» (@_root_.«A056».«ProductCompetitor».«minimizes»)
theorem _root_.«A056».«PerimeterSplitting».«tangent» : _root_.«A056».«PerimeterSplittingSpec».«tangent» :=
  @_root_.«A056».«PerimeterSplitting».«tangent_conditional» (@_root_.«A056».«minimizerBlowup»)
theorem _root_.«A056».«PerimeterSplitting».«translations» : _root_.«A056».«PerimeterSplittingSpec».«translations» :=
  @_root_.«A056».«PerimeterSplitting».«translations_conditional»
