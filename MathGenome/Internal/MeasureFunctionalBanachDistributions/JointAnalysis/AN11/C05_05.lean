import MathGenome.Internal.FourierSobolev.P102.Trace.ExactTrace
import MathGenome.Internal.FourierSobolev.P102.Fractional.Density
import MathGenome.Internal.FourierSobolev.P102.Fractional.Extension
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.C05_05
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.FlatFractionalLift
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.FlatTraceFailure
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.C04_10
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.BoundarySpaces
import Batteries.Tactic.OpenPrivate

/-!
AN11-C05-05. The first coordinate is normal in the fractional chart model.

For the forward maps we extend the bulk input before multiplying by the
partition and pulling back by a global graph shear. On the positive side
the support condition ensures that only values in the original domain
are sampled. This avoids introducing jumps at artificial chart edges.

The physical trace is first constructed on pairs of restrictions of one
continuous function. The chart comparison bounds the second projection
by the first. Extension by density then yields one trace for all atlases.

For a local lift we reflect, apply the inverse shear and multiply by a
second cutoff. Simultaneous approximation on both boundaries identifies
the returned trace even though the shear is only Lipschitz.
-/

noncomputable section
open MeasureTheory P102.Fractional Filter Set
open scoped ENNReal Topology
open Specs.JointAnalysis.AN11.SliceTrace Specs.FourierAN06.Scales
open Specs.JointAnalysis.AN11.C05_05
namespace JointAnalysis.AN11.C05_05
open Boundary

theorem sharp : Specs.JointAnalysis.AN11.C05_05.sharp := by
  intro n hn s p _ hp hfin hs hsp
  rintro ⟨T, hc, ht⟩
  obtain ⟨φ, f, u, hf, hu, hd⟩ := flatTraceFailure hn p hp hfin s hs hsp
  have h := ((hc φ).continuousAt.tendsto.comp hu).norm
  apply (not_tendsto_atTop_of_tendsto_nhds h)
  exact hd.congr fun j => congrArg norm (ht _ _ (hf j).1 (hf j).2.1 (hf j).2.2 φ).symm

open private proj from MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.FlatFractionalLift

variable {n : ℕ} {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

theorem slice_continuous {u : Half n s p} {v : Bulk n s p} {f : ℝ → FlatLp n p}
    (hv : Extends v u) (hf : Slices v f)
    {w : Domain (n+1) → ℂ} (hw : Continuous w)
    (he : ⇑(firstProjection u) =ᵐ[domainMeasure (upperHalfSpace n)] w) :
    ⇑(f 0) =ᵐ[volume] w ∘ flatFace := by
  have ha := (ae_restrict_iff' (show MeasurableSet (upperHalfSpace n) from
    measurableSet_lt measurable_const (show Measurable (fun y : Domain (n+1) => y 0) by
      fun_prop))).mp he
  have hb := Measure.ae_ae_of_ae_prod ((SliceTrace.point_preserving n).quasiMeasurePreserving.ae ha)
  let S := {t : ℝ | ⇑(f t) =ᵐ[volume] fun x => w (point t x)}
  have hall : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), t ∈ S := by
    filter_upwards [SliceTrace.positive_slices hv hf, ae_restrict_of_ae hb,
      ae_restrict_mem measurableSet_Ioi] with t ht ht' ht0
    apply ht.trans
    filter_upwards [ht'] with x hx
    exact hx (by simpa [upperHalfSpace, point] using ht0)
  have hc : (0 : ℝ) ∈ closure S := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨t,ht,ht'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      (μ := volume) (s := Ioo (0 : ℝ) ε) (isOpen_Ioo.measure_pos volume
        (nonempty_Ioo.mpr hε)).ne' (ae_mono (Measure.restrict_mono_set _
          Ioo_subset_Ioi_self) hall)
    exact ⟨t,ht',by simpa [Real.dist_eq, abs_of_pos ht.1] using ht.2⟩
  obtain ⟨t, ht, ht0⟩ := mem_closure_iff_seq_limit.mp hc
  obtain ⟨k, hk, hlim⟩ := (tendstoInMeasure_of_tendsto_Lp
    ((hf.1.tendsto 0).comp ht0)).exists_seq_tendsto_ae
  filter_upwards [hlim, ae_all_iff.mpr (show ∀ j, ∀ᵐ x ∂volume,
    f (t j) x = w (point (t j) x) from ht)] with x hx hx'
  have cp : Continuous (fun a : ℝ => point a x) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin (n+1) => ℝ)).comp (f := fun a : ℝ => Fin.cons (α := fun _ : Fin (n+1) => ℝ) a x.ofLp) ?_
    apply continuous_pi
    intro i
    cases i using Fin.cases <;> simp <;> fun_prop
  exact tendsto_nhds_unique hx (((hw.comp cp).tendsto 0 |>.comp
    (ht0.comp hk.tendsto_atTop)).congr fun i => (hx' (k i)).symm)

open Specs.AN06.Fourier

theorem flat : Specs.JointAnalysis.AN11.C05_05.flat := by
  intro n hn s p _ hp hfin hs hs' r
  obtain ⟨T,C,hC,hT⟩ := SliceTrace.half hn s p hp hfin hs hs' r
  obtain ⟨L,hL,K,hK,hb⟩ := FlatFractionalLift.lift hn s p hp hfin hs hs' r
  obtain ⟨P,hP,_,hi,_⟩ := proj (n := n) (s := s-1/p.toReal) (p := p)
  have hright (x) : T (L x) = P x := by
    obtain ⟨v,hv,f,hf,he⟩ := hL x
    rw [← (hT _).2.2 v hv f hf]
    apply Lp.ext
    rw [hP]
    exact he
  let e := LinearEquiv.ofInjective P hi
  have reach (g : FlatLp n p) (hg : flatBesovNorm r (s-1/p.toReal) g < ∞) :
      ∃ x, P x = g ∧ ‖L x‖ₑ ≤ K * flatBesovNorm r (s-1/p.toReal) g := by
    obtain ⟨x,u,hu,he,hx⟩ := hb (Tempered.regularLp g) hg
    have eq : u = g := AN06.Fourier.Tempered.regularLp_injective he
    subst u
    refine ⟨x, Lp.ext ?_,hx⟩
    rw [hP]
    exact hu.symm
  refine ⟨T,?_,?_,⟨C,hC,fun u => (hT u).1⟩,LinearMap.range P,?_,
    L.toLinearMap.comp e.symm.toLinearMap,?_,K,hK,?_⟩
  · intro u w hw he
    obtain ⟨v,hv,f,hf,heq⟩ := (hT u).2.1
    rw [← heq]
    exact slice_continuous hv hf hw he
  · intro D hD
    obtain ⟨x,u,hu,he,_⟩ := hb D hD
    have eq : P x = u := by
      apply Lp.ext
      rw [hP]
      exact hu.symm
    exact ⟨L x, by rw [hright,eq]; exact he⟩
  · intro g
    constructor
    · rintro ⟨x,rfl⟩
      rw [← hright]
      exact ((hT _).1).trans_lt (ENNReal.mul_lt_top hC enorm_lt_top)
    · intro hg
      obtain ⟨x,hx,_⟩ := reach g hg
      exact ⟨x,hx⟩
  · intro g
    exact (hright (e.symm g)).trans (congrArg Subtype.val (e.apply_symm_apply g))
  · intro g
    obtain ⟨x,hx⟩ := g.property
    obtain ⟨y,hy,hb'⟩ := reach g.val (by
      rw [← hx, ← hright]
      exact ((hT _).1).trans_lt (ENNReal.mul_lt_top hC enorm_lt_top))
    have eq : e.symm g = y := hi ((congrArg Subtype.val (e.apply_symm_apply g)).trans hy.symm)
    change ‖L (e.symm g)‖ₑ ≤ _
    rw [eq]
    exact hb'

open P102.Trace.Exact
variable {G : Set (Domain (n+1))} {t : ℝ}

theorem atlas (hG : IsBoundedLipschitzOpen G) (ht : 0 < t) (ht' : t < 1) :
    Nonempty (AdmissibleAtlas G t) := by
  obtain ⟨A⟩ := P102.Trace.BoundaryFractional.atlas_exists n _ hG
  exact ⟨A,ht,fun h => (ht'.not_ge h).elim⟩

def chartMap (hG : IsOpen G) (A : AdmissibleAtlas G t) (i : Fin A.val.count) :
    SurfaceLp G p →L[ℂ] FlatLp n p :=
  GraphInput.continuousLinear (Ω := ⟨G,hG⟩) (geometryCoordinates n) (A.val.chart i)
    (A.val.cutoff i) (A.val.smooth i) (A.val.compact i)

theorem chartMap_ae (hG : IsOpen G) (A : AdmissibleAtlas G t) (i : Fin A.val.count)
    (g : SurfaceLp G p) : ⇑(chartMap hG A i g) =ᵐ[volume] localPiece A i g := by
  refine (GraphInput.lp_ae (Ω := ⟨G,hG⟩) (geometryCoordinates n) (A.val.chart i)
    (A.val.cutoff i) (A.val.smooth i) (A.val.compact i) g).trans ?_
  exact P102.Trace.BoundaryFractional.localizedPullback_congr A.val i
    (boundaryPullback_ae (Ω := ⟨G,hG⟩) (geometryCoordinates n) g)

theorem surface_norm (hG : IsOpen G) (A : AdmissibleAtlas G t) (r : InhomogeneousResolution n)
    (g : SurfaceLp G p) :
    surfaceBesovNorm r A g = ∑ i, flatBesovNorm r t (chartMap hG A i g) := by
  classical
  unfold surfaceBesovNorm
  apply Finset.sum_congr rfl
  intro i _
  have h := (Lp.memLp _).ae_eq (chartMap_ae hG A i g)
  rw [dite_eq_left h, show h.toLp _ = chartMap hG A i g from
    Lp.ext (h.coeFn_toLp.trans (chartMap_ae hG A i g).symm)]

theorem assemble {X Y U V : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedAddCommGroup U] [NormedSpace ℂ U]
    [NormedAddCommGroup V] [NormedSpace ℂ V] {ι : Type} [Fintype ι]
    (T : X →L[ℂ] Y) (S : U →L[ℂ] V) (N : V → ℝ≥0∞) (hS : SplitRange S N)
    (J : ι → Y →L[ℂ] V) (F : ι → X →L[ℂ] U) (R : ι → U →L[ℂ] X)
    (hf : ∀ i u, J i (T u) = S (F i u))
    (hr : ∀ g : Y, ∀ v : ι → U, (∀ i, S (v i) = J i g) → ∑ i, T (R i (v i)) = g) :
    SplitRange T (fun g => ∑ i, N (J i g)) := by
  classical
  obtain ⟨⟨C,hC,hb⟩,B,hB,L,hL,K,hK,hk⟩ := hS
  let D : Submodule ℂ Y := ⨅ i, B.comap (J i).toLinearMap
  have mem (g : Y) : g ∈ D ↔ ∀ i, J i g ∈ B := Submodule.mem_iInf _
  let P (i : ι) : D →ₗ[ℂ] B := ((J i).toLinearMap.comp D.subtype).codRestrict B
    (fun g => (mem g.val).mp g.property i)
  let Q (i : ι) := (R i).toLinearMap.comp (L.comp (P i))
  refine ⟨⟨∑ i, C * ‖F i‖ₑ, ENNReal.sum_lt_top.mpr
    (fun _ _ => ENNReal.mul_lt_top hC enorm_lt_top), ?_⟩, D, ?_, ∑ i, Q i, ?_,
    ∑ i, ‖R i‖ₑ * K, ENNReal.sum_lt_top.mpr (fun _ _ => ENNReal.mul_lt_top enorm_lt_top hK), ?_⟩
  · intro u
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    rw [hf, mul_assoc]
    exact (hb _).trans (mul_le_mul_right ((F i).le_opENorm u) C)
  · intro g
    simp only [mem, hB, ENNReal.sum_lt_top, Finset.mem_univ, forall_const]
  · intro g
    rw [LinearMap.sum_apply, map_sum]
    exact hr g.val (fun i => L (P i g)) (fun i => hL _)
  · intro g
    rw [LinearMap.sum_apply, Finset.sum_mul]
    refine (enorm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [mul_assoc]
    refine ((R i).le_opENorm (L (P i g))).trans (mul_le_mul_right
      ((hk _).trans (mul_le_mul_right ?_ K)) _)
    exact Finset.single_le_sum (f := fun j => N (J j g.val)) (fun _ _ => bot_le)
      (Finset.mem_univ i)


theorem smooth_dense (hG : IsBoundedLipschitzOpen G) (hs : 0 < s) (hs' : s < 1)
    (hp : p ≠ ∞) :
    Dense {u : Space ℂ G s p | ∃ f : Domain (n+1) → ℂ,
      ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) f ∧ HasCompactSupport f ∧
      ⇑(firstProjection u) =ᵐ[domainMeasure G] f} := by
  obtain ⟨_,_,_,E,hE,_⟩ := C04_10.boundedDomains.1 n G hG s hs hs' p hp ℂ
  obtain ⟨R,hR⟩ := Extension.restriction (𝕜 := ℂ) (s := s) hp (subset_univ G)
  intro u
  have eq : R (E u) = u := firstProjection_injective (Lp.ext ((hR _).1.trans (hE _)))
  rw [← eq]
  apply closure_mono _ (image_closure_subset_closure_image R.continuous
    (mem_image_of_mem R (smoothCompact_dense _ (Nat.succ_pos n) ℂ s hs hs' p hp (E u))))
  rintro _ ⟨v,⟨f,hf,hc,he⟩,rfl⟩
  exact ⟨f,hf,hc,(hR v).1.trans (he.symm.filter_mono
    (Measure.absolutelyContinuous_of_le (Measure.restrict_mono (subset_univ G) le_rfl)).ae_le)⟩


open P102.Sobolev.Geometry P102.U4.GraphPieces
open scoped NNReal

theorem coordinates {K : Set (Ambient n)}
    (C : BoundaryChart (geometryCoordinates n ⁻¹' G)) (D : LiftCollar C K) :
    ∃ (F : Domain (n+1) ≃ₜ Domain (n+1)) (a b : ℝ≥0),
      LipschitzWith a F ∧ LipschitzWith b F.symm ∧
      (∀ x, F (flatFace x) = geometryCoordinates n (C.frame (graph D.graphExtension x))) ∧
      ∀ x ∈ upperHalfSpace n, D.cutoff ((geometryCoordinates n).symm (F x)) ≠ 0 → F x ∈ G := by
  let J := Extension.normalCoordinates n
  let S := shearHomeomorph D.graphExtension D.extension_lipschitz.continuous
  let e := geometryCoordinates n
  let F := J.toHomeomorph.trans (S.trans (C.frame.toHomeomorph.trans e.toHomeomorph))
  have hi : LipschitzWith (shearConstant C.constant) S.symm := by
    change LipschitzWith _ (unshear D.graphExtension)
    rw [unshear_eq_shear_neg]
    exact shear_lipschitzWith D.extension_lipschitz.neg
  refine ⟨F,_,_, e.lipschitzWith.comp (C.frame.isometry.lipschitzWith.comp
    ((shear_lipschitzWith D.extension_lipschitz).comp J.toContinuousLinearMap.lipschitzWith)),
    J.symm.toContinuousLinearMap.lipschitzWith.comp
      (hi.comp (C.frame.symm.isometry.lipschitzWith.comp e.symm.lipschitzWith)),?_,?_⟩
  · intro x
    change e (C.frame (shear D.graphExtension (J (flatFace x)))) = _
    have hh : (J (flatFace x)).ofLp = (x, (0 : ℝ)) := by
      simp [J,flatFace]
    simp [shear,hh,P102.U4.GraphPieces.graph,e]
  · intro x hx hne
    let z := C.frame (shear D.graphExtension (J x))
    change D.cutoff (e.symm (e z)) ≠ 0 at hne
    rw [e.symm_apply_apply] at hne
    apply (P102.Sobolev.Extension.globalGraphOpen_side e C D.extension_lipschitz
      D.extension_agrees (D.support_subset (subset_tsupport _ hne))).mp
    rw [P102.Sobolev.Extension.mem_globalGraphOpen, e.symm_apply_apply]
    unfold z
    rw [C.frame.symm_apply_apply, unshear_shear]
    exact hx

def Restricts (u : Space ℂ G s p) (f : Domain (n+1) → ℂ) : Prop :=
  ⇑(firstProjection u) =ᵐ[domainMeasure G] f

def Agrees (T : Half n s p →L[ℂ] FlatLp n p) : Prop :=
  ∀ u (f : Domain (n+1) → ℂ), Continuous f → Restricts u f →
    ⇑(T u) =ᵐ[volume] f ∘ flatFace

theorem multiply {K : Set (Ambient n)}
    (C : BoundaryChart (geometryCoordinates n ⁻¹' G)) (D : LiftCollar C K)
    (hs : 0 < s) (hs' : s < 1) (hp : p ≠ ∞) :
    ∃ M : Bulk n s p →L[ℂ] Bulk n s p, ∀ v, ⇑(firstProjection (M v)) =ᵐ[volume]
      fun x => D.cutoff ((geometryCoordinates n).symm x) • firstProjection v x := by
  obtain ⟨h,hc,_⟩ := Extension.cutoff_in_coordinates (𝕜 := ℂ) n _ D.smooth D.compact
  obtain ⟨M,hM,_⟩ := Extension.interior_piece (Nat.succ_pos n) hs hs' hp isOpen_univ
    _ h hc (subset_univ _)
  refine ⟨M,fun v => ?_⟩
  simpa only [domainMeasure,Measure.restrict_univ,Complex.real_smul] using! hM v

theorem pull (hs : 0 < s) (hs' : s < 1) (hp : p ≠ ∞)
    {a b : ℝ≥0} (F : Domain (n+1) ≃ₜ Domain (n+1))
    (ha : LipschitzWith a F) (hb : LipschitzWith b F.symm) :
    ∃ P : Bulk n s p →L[ℂ] Bulk n s p, ∀ v f,
      ⇑(firstProjection v) =ᵐ[volume] f → ⇑(firstProjection (P v)) =ᵐ[volume] f ∘ F := by
  obtain ⟨P,hP⟩ := Extension.coordinate_operator (𝕜 := ℂ) (Nat.succ_pos n) hs hs' hp
    F ha hb isOpen_univ (preimage_univ.symm)
  refine ⟨P, fun v f he => ?_⟩
  have he' : ⇑(firstProjection v) =ᵐ[domainMeasure univ] f := by
    simpa only [domainMeasure,Measure.restrict_univ]
  have h := Extension.coordinate_ae F hb isOpen_univ he'
  simpa only [domainMeasure, preimage_univ, Measure.restrict_univ] using! (hP v).trans h

theorem forward (hG : IsBoundedLipschitzOpen G) (ho : IsOpen G)
    (hs : 0 < s) (hs' : s < 1) (hp : p ≠ ∞)
    (S : Half n s p →L[ℂ] FlatLp n p) (hS : Agrees S)
    (A : AdmissibleAtlas G t) (i : Fin A.val.count) :
    ∃ U : Space ℂ G s p →L[ℂ] Half n s p,
      ∀ u f, Continuous f → Restricts u f → ∀ g : SurfaceLp G p,
        ⇑g =ᵐ[surfaceMeasure G] f → chartMap ho A i g = S (U u) := by
  let e := geometryCoordinates n
  let C := A.val.chart i
  let D := atlasFlattenCollar (Ω := ⟨G,ho⟩) e A.val i
  obtain ⟨F,a,b,ha,hb,hface,hside⟩ := coordinates (G := G) C D
  obtain ⟨_,_,_,E,hE,_⟩ := C04_10.boundedDomains.1 n G hG s hs hs' p hp ℂ
  obtain ⟨M,hM⟩ := multiply (G := G) C D hs hs' hp
  obtain ⟨P,hP⟩ := pull hs hs' hp F ha hb
  obtain ⟨R,hR⟩ := Extension.restriction (𝕜 := ℂ) (s := s) hp (subset_univ (upperHalfSpace n))
  refine ⟨R.comp (P.comp (M.comp E)),?_⟩
  intro u f hf hu g hg
  let w := fun x => D.cutoff (e.symm (F x)) • f (F x)
  have hw : Continuous w := (D.smooth.continuous.comp (e.symm.continuous.comp
    F.continuous)).smul (hf.comp F.continuous)
  have hw' : Restricts (R (P (M (E u)))) w := by
    apply (hR _).1.trans
    have he := (ae_restrict_iff' ho.measurableSet).mp ((hE u).trans hu)
    have he' : ∀ᵐ x ∂domainMeasure univ, x ∈ G → firstProjection (E u) x = f x := by
      simpa only [domainMeasure,Measure.restrict_univ] using he
    have h := Extension.coordinate_ae F hb isOpen_univ he'
    simp only [preimage_univ,domainMeasure,Measure.restrict_univ] at h
    have hm : MeasurableSet (upperHalfSpace n) :=
      measurableSet_lt measurable_const (show Measurable (fun y : Domain (n+1) => y 0) by fun_prop)
    filter_upwards [ae_restrict_of_ae (hP _ _ (hM (E u))), ae_restrict_of_ae h,
      ae_restrict_mem hm] with x hx hx' hpos
    rw [hx]
    change D.cutoff (e.symm (F x)) • firstProjection (E u) (F x) =
      D.cutoff (e.symm (F x)) • f (F x)
    by_cases hz : D.cutoff (e.symm (F x)) = 0
    · rw [hz,zero_smul,zero_smul]
    exact congrArg (fun z : ℂ => D.cutoff (e.symm (F x)) • z) (hx' (hside x hpos hz))
  apply Lp.ext
  refine (chartMap_ae ho A i g).trans (?_ : localPiece A i g =ᵐ[volume] _)
  refine (P102.Trace.BoundaryFractional.localizedPullback_congr A.val i
    ((boundary_measurePreserving (Ω := ⟨G,ho⟩) e).quasiMeasurePreserving.ae_eq_comp hg)).trans ?_
  refine EventuallyEq.trans (Eventually.of_forall ?_) (hS _ _ hw hw').symm
  intro x
  change P102.Trace.BoundaryChartLocalization.localizedPullback C D.cutoff (f ∘ e) x =
    D.cutoff (e.symm (F (flatFace x))) • f (F (flatFace x))
  refine (LiftCollar.localized_boundary_formula (Ω := ⟨G,ho⟩) e C D f x).trans ?_
  rw [hface]
  simp [e]


theorem lower (hn : 0 < n) (hG : IsBoundedLipschitzOpen G) (ho : IsOpen G)
    (ht : 0 < t) (ht' : t < 1) (hp : p < ∞) (A : AdmissibleAtlas G t)
    (r : InhomogeneousResolution n) :
    ∃ B : ℝ≥0∞, B < ∞ ∧ ∀ g : SurfaceLp G p,
      ‖g‖ₑ ≤ B * ∑ i, flatBesovNorm r t (chartMap ho A i g) := by
  obtain ⟨_,D,_,_,hD⟩ := physical_norm_comparison (𝕜 := ℂ) (Ω := ⟨G,ho⟩)
    hn (geometryCoordinates n) hG A.val ht ht' hp.ne
  obtain ⟨⟨_,B,_,_,_,hb,hB⟩,_⟩ := BesovGagliardo.equivalence hn r t p hp ht ht'
  refine ⟨D * B, ENNReal.mul_lt_top ENNReal.coe_lt_top hb, fun g => ?_⟩
  rw [mul_assoc,Finset.mul_sum]
  refine le_trans ?_ ((hD g).2.trans (mul_le_mul_right ?_ (D : ℝ≥0∞)))
  · rw [Lp.enorm_def]
    exact le_add_right le_rfl
  unfold P102.Trace.BoundaryFractional.chartNorm
  apply Finset.sum_le_sum
  intro i _
  have he := (chartMap_ae ho A i g).trans
    (P102.Trace.BoundaryFractional.localizedPullback_congr A.val i
      (boundaryPullback_ae (Ω := ⟨G,ho⟩) (geometryCoordinates n) g)).symm
  refine le_trans ?_ (hB (chartMap ho A i g)).2
  rw [Lp.enorm_def, eLpNorm_congr_ae he, seminorm_congr (G := univ)
    (u := ⇑(chartMap ho A i g)) (by simpa only [domainMeasure,Measure.restrict_univ] using he)]
  exact le_rfl

def pairs (G : Set (Domain (n+1))) (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Submodule ℂ (Space ℂ G s p × SurfaceLp G p) where
  carrier := {z | ∃ f, Continuous f ∧ Restricts z.1 f ∧ ⇑z.2 =ᵐ[surfaceMeasure G] f}
  zero_mem' := by
    refine ⟨0,continuous_const,?_,Lp.coeFn_zero ..⟩
    change ⇑(firstProjection (0 : Space ℂ G s p)) =ᵐ[domainMeasure G] _
    rw [map_zero]
    exact Lp.coeFn_zero ..
  add_mem' := by
    rintro ⟨u,g⟩ ⟨v,h⟩ ⟨f,hf,hu,hg⟩ ⟨w,hw,hv,hh⟩
    refine ⟨f+w,hf.add hw,?_,(Lp.coeFn_add g h).trans (hg.add hh)⟩
    change ⇑(firstProjection (u+v)) =ᵐ[domainMeasure G] _
    rw [map_add]
    exact (Lp.coeFn_add _ _).trans (EventuallyEq.add hu hv)
  smul_mem' := by
    rintro c ⟨u,g⟩ ⟨f,hf,hu,hg⟩
    refine ⟨c • f,continuous_const.smul hf,?_,(Lp.coeFn_smul c g).trans (hg.const_smul c)⟩
    change ⇑(firstProjection (c • u)) =ᵐ[domainMeasure G] _
    rw [map_smul]
    exact (Lp.coeFn_smul _ _).trans (EventuallyEq.const_smul hu c)


def Realizes (T : Space ℂ G s p →L[ℂ] SurfaceLp G p) : Prop :=
  ∀ u f, Continuous f → Restricts u f → ⇑(T u) =ᵐ[surfaceMeasure G] f

set_option maxHeartbeats 700000 in
theorem make_trace (hn : 0 < n) (hG : IsBoundedLipschitzOpen G) (ho : IsOpen G)
    (hs : 0 < s) (hs' : s < 1) (ht : 0 < t) (ht' : t < 1) (hp : p < ∞)
    (A : AdmissibleAtlas G t) (r : InhomogeneousResolution n)
    (S : Half n s p →L[ℂ] FlatLp n p) (hS : Agrees S)
    (hb : SplitRange S (flatBesovNorm r t)) :
    ∃ T : Space ℂ G s p →L[ℂ] SurfaceLp G p, Realizes T := by
  choose U hU using forward hG ho hs hs' hp.ne S hS A
  obtain ⟨B,hB,hb'⟩ := lower hn hG ho ht ht' hp A r
  obtain ⟨C,hC,hc⟩ := hb.1
  let X := pairs G s p
  let P := (LinearMap.fst ℂ _ _).comp X.subtype
  let Q := (LinearMap.snd ℂ _ _).comp X.subtype
  have hd : DenseRange P := by
    apply (smooth_dense hG hs hs' hp.ne).mono
    rintro u ⟨f,hf,_,hu⟩
    have hm := P102.Trace.Ordinary.continuous_boundary_memLp (geometryCoordinates n)
      ⟨G,ho⟩ hG p f hf.continuous
    exact ⟨⟨(u,hm.toLp f), f,hf.continuous,hu,hm.coeFn_toLp⟩,rfl⟩
  let K := B * ∑ i, C * ‖U i‖ₑ
  have hk : K < ∞ := ENNReal.mul_lt_top hB (ENNReal.sum_lt_top.mpr fun _ _ =>
    ENNReal.mul_lt_top hC enorm_lt_top)
  have hnorm (z : X) : ‖Q z‖ ≤ K.toReal * ‖P z‖ := by
    have hh : ‖Q z‖ₑ ≤ K * ‖P z‖ₑ := by
      apply (hb' _).trans
      unfold K
      rw [mul_assoc,Finset.sum_mul]
      refine mul_le_mul_right (Finset.sum_le_sum ?_) B
      intro i _
      have hz : ∃ f, Continuous f ∧ Restricts (P z) f ∧ ⇑(Q z) =ᵐ[surfaceMeasure G] f := z.property
      obtain ⟨f,hf,hu,hg⟩ := hz
      rw [show chartMap ho A i (Q z) = S (U i (P z)) from hU i _ f hf hu _ hg,mul_assoc]
      exact (hc _).trans (mul_le_mul_right ((U i).le_opENorm _) C)
    simpa only [toReal_enorm, ENNReal.toReal_mul] using ENNReal.toReal_mono
      (ENNReal.mul_ne_top hk.ne enorm_ne_top) hh
  refine ⟨Q.extendOfNorm P, fun u f hf hu => ?_⟩
  have hm := P102.Trace.Ordinary.continuous_boundary_memLp (geometryCoordinates n)
    ⟨G,ho⟩ hG p f hf
  have he : (Q.extendOfNorm P) u = hm.toLp f :=
    LinearMap.extendOfNorm_eq hd ⟨_,hnorm⟩ ⟨(u,hm.toLp f),f,hf,hu,hm.coeFn_toLp⟩
  rw [he]
  exact hm.coeFn_toLp

theorem trace_graph (hG : IsBoundedLipschitzOpen G) (hs : 0 < s) (hs' : s < 1)
    (hp : p ≠ ∞) {T : Space ℂ G s p →L[ℂ] SurfaceLp G p} (hT : Realizes T) :
    IsContinuousTrace (surfaceFractionalTraceGraph G s p) T := by
  refine ⟨T.continuous,fun u g => ⟨?_,?_⟩⟩
  · intro h
    have hc : IsClosed {z : Space ℂ G s p × SurfaceLp G p | T z.1 = z.2} :=
      isClosed_eq (T.continuous.comp continuous_fst) continuous_snd
    refine closure_minimal ?_ hc h
    rintro ⟨v,y⟩ ⟨f,hf,hv,hy⟩
    exact Lp.ext ((hT v f hf.continuous hv).trans hy.symm)
  · rintro rfl
    have hc := continuous_id.prodMk T.continuous
    apply closure_mono _ (image_closure_subset_closure_image hc
      (mem_image_of_mem _ (smooth_dense hG hs hs' hp u)))
    rintro _ ⟨v,⟨f,hf,_,hv⟩,rfl⟩
    exact ⟨f,hf,hv,hT v f hf.continuous hv⟩

theorem reflect (hs : 0 < s) (hs' : s < 1) (hp : p ≠ ∞) (n : ℕ) :
    ∃ E : Half n s p →L[ℂ] Bulk n s p, ∀ u, Extends (E u) u := by
  obtain ⟨_,_,E,hE⟩ := even_reflection n s hs hs' p hp (𝕜 := ℂ)
  refine ⟨E, fun u => ?_⟩
  have h : ⇑(firstProjection (E u)) =ᵐ[volume] evenExtend (firstProjection u) := by
    simpa only [domainMeasure, Measure.restrict_univ] using (hE u).1
  have hm : MeasurableSet (upperHalfSpace n) :=
    measurableSet_lt measurable_const (show Measurable (fun y : Domain (n+1) => y 0) by fun_prop)
  filter_upwards [ae_restrict_of_ae h,ae_restrict_mem hm] with x hx hx'
  change 0 < x 0 at hx'
  simp [hx,evenExtend,hx',hx'.ne']


open P102.Trace.BoundaryFractional (graphMap localizedPullback)

theorem patch_limit {Ω : Set (Ambient n)} (A : P102.Trace.BoundaryFractional.Atlas Ω)
    (i : Fin A.count) (D : LiftCollar (A.chart i) (tsupport (A.cutoff i)))
    (g q : Ambient n → ℂ) (w : ℕ → Ambient n → ℂ)
    (hq : ∀ᵐ z ∂P102.Trace.BoundaryFractional.surfaceMeasure Ω,
      Tendsto (fun j => D.cutoff z • w j z) atTop (𝓝 (q z)))
    (hg : ∀ᵐ x ∂volume, x ∈ Metric.ball (A.chart i).center (A.chart i).radius →
      Tendsto (fun j => w j (graphMap (A.chart i) x)) atTop (𝓝 (localizedPullback A i g x))) :
    q =ᵐ[P102.Trace.BoundaryFractional.surfaceMeasure Ω] fun z => A.cutoff i z • g z := by
  classical
  let C := A.chart i
  apply supported_pullback_injective C D.support_subset
  · filter_upwards [hq] with z hz h
    simp only [image_eq_zero_of_notMem_tsupport h,zero_smul] at hz
    exact tendsto_nhds_unique hz tendsto_const_nhds
  · filter_upwards with z hz
    have hnot : z ∉ tsupport (A.cutoff i) := fun h => hz (LiftCollar.datum_subset_tsupport C D h)
    rw [image_eq_zero_of_notMem_tsupport hnot,zero_smul]
  · have hh := measure_eq_zero_iff_ae_notMem.mp
      (P102.Trace.BoundaryFractional.graphMap_preimage_null C (ae_iff.mp hq))
    filter_upwards [hh,hg] with x hx hx'
    by_cases hb : x ∈ Metric.ball C.center C.radius
    · let z := graphMap C x
      have hlim : Tendsto (fun j => D.cutoff z • w j z) atTop (𝓝 (q z)) := by
        by_contra hn
        exact hx ⟨hn,hb⟩
      have he := tendsto_nhds_unique hlim ((hx' hb).const_smul (D.cutoff z))
      simp only [P102.Trace.BoundaryPatchExtension.pullback,indicator_of_mem hb]
      change q z = A.cutoff i z • g z
      rw [he]
      have eq : localizedPullback A i g x = A.cutoff i z • g z := by
        unfold localizedPullback
        rw [ite_eq_left hb]
      rw [eq]
      by_cases hz : z ∈ tsupport (A.cutoff i)
      · rw [D.equal_one z hz,one_smul]
      · rw [image_eq_zero_of_notMem_tsupport hz,zero_smul,smul_zero]
    · simp only [P102.Trace.BoundaryPatchExtension.pullback,indicator_of_notMem hb]

theorem approximate (n : ℕ) (hs : 0 < s) (hs' : s < 1) (hp : p ≠ ∞)
    (S : Half n s p →L[ℂ] FlatLp n p) (hS : Agrees S)
    {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    (W : Bulk n s p →L[ℂ] Lp ℂ p μ) (φ : Z → ℝ) (y : Z → Domain (n+1))
    (hW : ∀ v f, Continuous f → ⇑(firstProjection v) =ᵐ[volume] f →
      ⇑(W v) =ᵐ[μ] fun z => φ z • f (y z))
    (u : Half n s p) (v : Bulk n s p) (he : Extends v u) :
    ∃ f : ℕ → Domain (n+1) → ℂ,
      (∀ᵐ x ∂volume, Tendsto (fun j => f j (flatFace x)) atTop (𝓝 (S u x))) ∧
      ∀ᵐ z ∂μ, Tendsto (fun j => φ z • f j (y z)) atTop (𝓝 (W v z)) := by
  obtain ⟨R,hR⟩ := Extension.restriction (𝕜 := ℂ) (s := s) hp (subset_univ (upperHalfSpace n))
  have eq : R v = u := firstProjection_injective (Lp.ext ((hR _).1.trans he))
  obtain ⟨a,ha,hl⟩ := mem_closure_iff_seq_limit.mp (smoothCompact_dense _ (Nat.succ_pos n)
    ℂ s hs hs' p hp v)
  choose f hf _ heq using ha
  have heq' (j) : ⇑(firstProjection (a j)) =ᵐ[volume] f j := by
    simpa only [domainMeasure,Measure.restrict_univ] using (heq j).symm
  have hsl : Tendsto (fun j => S (R (a j))) atTop (𝓝 (S u)) := by
    rw [← eq]
    exact ((S.continuous.comp R.continuous).tendsto v).comp hl
  obtain ⟨k,hk,hslice⟩ := (tendstoInMeasure_of_tendsto_Lp hsl).exists_seq_tendsto_ae
  obtain ⟨l,hl',hsurf⟩ := (tendstoInMeasure_of_tendsto_Lp
    ((W.continuous.tendsto v).comp (hl.comp hk.tendsto_atTop))).exists_seq_tendsto_ae
  refine ⟨fun j => f (k (l j)),?_,?_⟩
  · have h (j) := hS (R (a j)) (f j) (hf j).continuous
      ((hR _).1.trans (ae_restrict_of_ae (heq' j)))
    filter_upwards [hslice,ae_all_iff.mpr h] with x hx hx'
    exact (hx.comp hl'.tendsto_atTop).congr fun j => hx' _
  · filter_upwards [hsurf,ae_all_iff.mpr (fun j => hW (a j) (f j) (hf j).continuous (heq' j))]
      with z hz hz'
    exact hz.congr fun j => hz' _

abbrev geometricLp (G : Set (Domain (n+1))) (p : ℝ≥0∞) :=
  Lp ℂ p (P102.Trace.BoundaryFractional.surfaceMeasure (geometryCoordinates n ⁻¹' G))

def transport (ho : IsOpen G) : SurfaceLp G p →ₗᵢ[ℂ] geometricLp G p :=
  boundaryPullback (Ω := ⟨G,ho⟩) (geometryCoordinates n) p

set_option maxHeartbeats 650000 in
theorem return_piece (ho : IsOpen G) (hs : 0 < s) (hs' : s < 1) (hp : p ≠ ∞)
    (S : Half n s p →L[ℂ] FlatLp n p) (hS : Agrees S)
    (T : Space ℂ G s p →L[ℂ] SurfaceLp G p) (hT : Realizes T)
    (A : AdmissibleAtlas G t) (i : Fin A.val.count) :
    ∃ R : Half n s p →L[ℂ] Space ℂ G s p,
      ∀ g : SurfaceLp G p, ∀ u, S u = chartMap ho A i g →
        ⇑(transport ho (T (R u))) =ᵐ[P102.Trace.BoundaryFractional.surfaceMeasure
          (geometryCoordinates n ⁻¹' G)] fun z => A.val.cutoff i z • g (geometryCoordinates n z) := by
  let e := geometryCoordinates n
  let C := A.val.chart i
  obtain ⟨D⟩ := atlas_liftCollar_exists (Ω := ⟨G,ho⟩) e A.val i
  obtain ⟨F,a,b,ha,hb,hface,_⟩ := coordinates (G := G) C D
  obtain ⟨E,hE⟩ := reflect hs hs' hp n
  obtain ⟨P,hP⟩ := pull hs hs' hp F.symm hb ha
  obtain ⟨M,hM⟩ := multiply (G := G) C D hs hs' hp
  obtain ⟨R,hR⟩ := Extension.restriction (𝕜 := ℂ) (s := s) hp (subset_univ G)
  let V := R.comp (M.comp P)
  let W : Bulk n s p →L[ℂ] geometricLp G p :=
    (transport ho).toContinuousLinearMap.comp (T.comp V)
  let y := fun z => F.symm (e z)
  have hw (v : Bulk n s p) (f : Domain (n+1) → ℂ) (hf : Continuous f)
      (he : ⇑(firstProjection v) =ᵐ[volume] f) :
      ⇑(W v) =ᵐ[P102.Trace.BoundaryFractional.surfaceMeasure (e ⁻¹' G)]
        fun z => D.cutoff z • f (y z) := by
    let w := fun x => D.cutoff (e.symm x) • f (F.symm x)
    have hc : Continuous w := (D.smooth.continuous.comp e.symm.continuous).smul
      (hf.comp F.symm.continuous)
    have hv : Restricts (V v) w := by
      refine (hR (M (P v))).1.trans (ae_restrict_of_ae ?_)
      filter_upwards [hM (P v),hP v f he] with x hx hx'
      exact hx.trans (congrArg (fun c : ℂ => D.cutoff (e.symm x) • c) hx')
    have eq := (boundary_measurePreserving (Ω := ⟨G,ho⟩) e).quasiMeasurePreserving.ae_eq_comp
      (hT (V v) w hc hv)
    refine (boundaryPullback_ae (Ω := ⟨G,ho⟩) e (T (V v))).trans (eq.trans ?_)
    filter_upwards with z
    simp [w,y]
  refine ⟨V.comp E, fun g u hu => ?_⟩
  obtain ⟨f,hf,hw'⟩ := approximate n hs hs' hp S hS W D.cutoff y hw u (E u) (hE u)
  refine patch_limit A.val i D (fun z => g (e z)) (W (E u)) (fun j z => f j (y z)) hw' ?_
  rw [hu] at hf
  filter_upwards [hf,chartMap_ae ho A i g] with x hx he hxB
  have hy : y (graphMap C x) = flatFace x := by
    apply F.injective
    rw [hface]
    unfold y
    rw [F.apply_symm_apply]
    change e (C.frame (P102.U4.GraphPieces.graph C.graphFunction x)) = _
    simp only [P102.U4.GraphPieces.graph,D.extension_agrees hxB,e,C]
  rw [he] at hx
  simp only [C] at hy
  simp only [hy]
  exact hx


theorem domain_range (hG : IsBoundedLipschitzOpen G) (ho : IsOpen G)
    (hs : 0 < s) (hs' : s < 1) (hp : p ≠ ∞)
    (S : Half n s p →L[ℂ] FlatLp n p) (hS : Agrees S)
    (T : Space ℂ G s p →L[ℂ] SurfaceLp G p) (hT : Realizes T)
    (r : InhomogeneousResolution n) (hb : SplitRange S (flatBesovNorm r t))
    (A : AdmissibleAtlas G t) : SplitRange T (surfaceBesovNorm r A) := by
  choose U hU using forward hG ho hs hs' hp S hS A
  choose R hR using return_piece ho hs hs' hp S hS T hT A
  rw [show surfaceBesovNorm (p := p) r A =
    (fun g => ∑ i, flatBesovNorm r t (chartMap ho A i g)) from funext (surface_norm ho A r)]
  apply assemble T S (flatBesovNorm r t) hb (chartMap ho A) U R
  · intro i u
    have hc : IsClosed {v | chartMap ho A i (T v) = S (U i v)} :=
      isClosed_eq ((chartMap ho A i).continuous.comp T.continuous)
        (S.continuous.comp (U i).continuous)
    refine closure_minimal ?_ hc (smooth_dense hG hs hs' hp u)
    rintro v ⟨f,hf,_,hv⟩
    exact hU i v f hf.continuous hv _ (hT v f hf.continuous hv)
  · intro g v hv
    apply (transport ho).injective
    rw [map_sum]
    apply Lp.ext
    refine (Lp.coeFn_finsetSum _ _).trans ?_
    refine EventuallyEq.trans ?_ (boundaryPullback_ae (Ω := ⟨G,ho⟩) (geometryCoordinates n) g).symm
    filter_upwards [ae_all_iff.mpr (fun i => hR i g (v i) (hv i)),
      ae_restrict_mem (isClosed_frontier (s := geometryCoordinates n ⁻¹' G)).measurableSet]
      with z hz hz'
    rw [Finset.sum_apply]
    exact (Finset.sum_congr rfl (fun i _ => hz i)).trans
      (P102.Trace.BoundaryFractional.partition_reconstruction A.val
        (fun x => g (geometryCoordinates n x)) hz')

theorem bounded : Specs.JointAnalysis.AN11.C05_05.bounded := by
  intro n hn s p _ hp hfin hs hs' r G hG
  have ho : IsOpen G := (geometryCoordinates n).toHomeomorph.isOpen_preimage.mp hG.1
  have ht := sub_pos.mpr hs
  have hnneg : 0 ≤ 1 / p.toReal := by positivity
  have ht' : s - 1 / p.toReal < 1 := by linarith
  have hpos := hnneg.trans_lt hs
  obtain ⟨A⟩ := atlas hG ht ht'
  obtain ⟨S,hS,_,hb⟩ := flat hn s p hp hfin hs hs' r
  obtain ⟨T,hT⟩ := make_trace hn hG ho hpos hs' ht ht' hfin A r S hS hb
  exact ⟨⟨A⟩, T, trace_graph hG hpos hs' hfin.ne hT,
    domain_range hG ho hpos hs' hfin.ne S hS T hT r hb⟩

end JointAnalysis.AN11.C05_05
