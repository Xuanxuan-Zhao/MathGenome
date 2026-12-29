import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.CoordinateSobolev
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SobolevDensity
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.D03_05
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.C03_03
import MathGenome.Internal.FourierSobolev.P102.U4.SmoothDistributionPullback
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.ClosedDuality
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

noncomputable section
open MeasureTheory Filter Topology Set
open scoped ContDiff
namespace JointExpansions.AN19.ClosedDuality
open SobolevCore
variable {n r : ℕ} {A : SmoothAtlas n} [CompactSpace A.Base] {B : FrameBundle A r}
  {s : ℝ}

theorem norm_conditional : Expected.norm := by
  intro n r A hA B s L u
  rw [PiLp.norm_eq_of_L2, Fintype.sum_prod_type]
  unfold closedSobolevNorm
  congr 1
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => ?_
  have h := u.property (L.idx k) a (L.cut k)
  have pos : 0 < factor n := by unfold factor; positivity
  change ‖factor n • (h.toLp _ : Hilbert n)‖ ^ 2 = _
  rw [norm_smul, Real.norm_of_nonneg pos.le, Lp.norm_def]
  unfold localSobolevSeminorm sobolevFourierNorm lpNorm
  exact congrArg (fun t : ENNReal => (factor n * t.toReal)^2)
    (eLpNorm_congr_ae h.coeFn_toLp)

private structure Bump (A : SmoothAtlas n) where
  i : A.Index
  f : E n → ℝ
  smooth : ContDiff ℝ ∞ f
  supp : tsupport f ⊆ (A.chart i).target
  compact : HasCompactSupport f
  pos : ∀ t, 0 ≤ f t

namespace Bump
omit [CompactSpace A.Base]
variable (b : Bump A)
private def lift (x : A.Base) :=
  (A.chart b.i).source.indicator (fun y => b.f (A.chart b.i y)) x

private lemma lift_nonneg (x : A.Base) : 0 ≤ b.lift x :=
  indicator_nonneg (fun _ _ => b.pos _) _

private lemma vanishes {x : A.Base} (hx : x ∉ (A.chart b.i).source) :
    b.lift =ᶠ[𝓝 x] fun _ => 0 := by
  let e := A.chart b.i
  have hc := b.compact.image_of_continuousOn (e.continuousOn_symm.mono b.supp)
  have hn : x ∉ e.symm '' tsupport b.f := by
    rintro ⟨t,ht,rfl⟩
    exact hx (e.map_target (b.supp ht))
  filter_upwards [hc.isClosed.isOpen_compl.mem_nhds hn] with y hy
  by_cases h : y ∈ e.source
  · unfold lift
    rw [indicator_of_mem h]
    by_contra he
    exact hy ⟨e y, subset_tsupport b.f he, e.left_inv h⟩
  · exact indicator_of_notMem h _

private lemma cont : Continuous b.lift := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  by_cases h : x ∈ (A.chart b.i).source
  · apply (b.smooth.continuous.continuousAt.comp ((A.chart b.i).continuousAt h)).congr
    filter_upwards [(A.chart b.i).open_source.mem_nhds h] with y hy
    exact (indicator_of_mem hy _).symm
  · exact continuousAt_const.congr (b.vanishes h).symm

private lemma chart (j : A.Index) (t : E n) (ht : t ∈ (A.chart j).target) :
    ContDiffAt ℝ ∞ (fun y => b.lift ((A.chart j).symm y)) t := by
  have hc := (A.chart j).continuousAt_symm ht
  by_cases h : (A.chart j).symm t ∈ (A.chart b.i).source
  · have hs := hc.preimage_mem_nhds ((A.chart b.i).open_source.mem_nhds h)
    have hd := (A.smooth b.i j).contDiffAt
      (inter_mem ((A.chart j).open_target.mem_nhds ht) hs)
    apply (b.smooth.contDiffAt.comp t hd).congr_of_eventuallyEq
    filter_upwards [hs] with y hy
    change (A.chart j).symm y ∈ (A.chart b.i).source at hy
    exact indicator_of_mem hy (fun y => b.f (A.chart b.i y))
  · exact contDiffAt_const.congr_of_eventuallyEq ((b.vanishes h).comp_tendsto hc)

end Bump

private lemma bumps (A : SmoothAtlas n) [CompactSpace A.Base] :
    ∃ (m : ℕ) (b : Fin m → Bump A), ∀ x, 0 < ∑ k, (b k).lift x := by
  classical
  have cover : ∀ x : A.Base, ∃ b : Bump A, 0 < b.lift x := by
    intro x
    obtain ⟨i,hi⟩ := A.cover x
    obtain ⟨f,hs,hc,hd,hp,hf⟩ := exists_contDiff_tsupport_subset (n := ⊤)
      ((A.chart i).open_target.mem_nhds ((A.chart i).map_source hi))
    refine ⟨⟨i,f,hd,hs,hc,fun t => (hp (mem_range_self t)).1⟩, ?_⟩
    change 0 < (A.chart i).source.indicator (fun y => f (A.chart i y)) x
    rw [indicator_of_mem hi, hf]
    exact zero_lt_one
  obtain ⟨D,hD⟩ := isCompact_univ.elim_finite_subcover
    (fun b : Bump A => {x | 0 < b.lift x})
    (fun b => isOpen_lt continuous_const b.cont)
    (fun x _ => mem_iUnion.mpr (cover x))
  let e := (Fintype.equivFin ↥D).symm
  refine ⟨_,fun k => (e k).val,fun x => Finset.sum_pos' (fun k _ => Bump.lift_nonneg _ _) ?_⟩
  obtain ⟨b,hb⟩ := mem_iUnion.mp (hD (mem_univ x))
  obtain ⟨h,hx⟩ := mem_iUnion.mp hb
  refine ⟨e.symm ⟨b,h⟩,Finset.mem_univ _,?_⟩
  dsimp only
  rw [e.apply_symm_apply]
  exact hx

theorem localization_conditional : Expected.localization := by
  intro n A hA
  obtain ⟨m,b,hb⟩ := bumps A
  let d := fun x => ∑ k, (b k).lift x
  let f := fun k (t : E n) => ((b k).f t / d ((A.chart (b k).i).symm t) : ℝ)
  let g := fun k (t : E n) => (f k t : ℂ)
  have hs (k) : tsupport (g k) ⊆ tsupport (b k).f := by
    apply closure_mono
    intro t ht
    change g k t ≠ 0 at ht
    change (b k).f t ≠ 0
    intro he
    exact ht (by simp [g,f,he])
  have hd (k) : ContDiff ℝ ∞ (g k) := by
    rw [contDiff_iff_contDiffAt]
    intro t
    by_cases ht : t ∈ (A.chart (b k).i).target
    · have hsum : ContDiffAt ℝ ∞ (fun y => d ((A.chart (b k).i).symm y)) t :=
        ContDiffAt.sum (f := fun j y => (b j).lift ((A.chart (b k).i).symm y))
          (fun j _ => (b j).chart _ t ht)
      exact Complex.ofRealCLM.contDiff.contDiffAt.comp t
        ((b k).smooth.contDiffAt.div hsum (hb _).ne')
    · have hn : t ∉ tsupport (g k) := fun h => ht ((b k).supp (hs k h))
      apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hn] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
  let cut : (k : Fin m) → TestSpace (patch A (b k).i) := fun k =>
    ⟨g k,hd k,(b k).compact.of_isClosed_subset (isClosed_tsupport _) (hs k),
      (hs k).trans (b k).supp⟩
  refine ⟨⟨m,fun k => (b k).i, cut, ?_, ?_⟩⟩
  · intro k t
    exact ⟨rfl, show 0 ≤ f k t from div_nonneg ((b k).pos _) (hb _).le⟩
  intro x
  calc
    _ = ∑ k, (((b k).lift x / d x : ℝ) : ℂ) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      change (A.chart (b k).i).source.indicator (fun y => g k (A.chart (b k).i y)) x = _
      by_cases hx : x ∈ (A.chart (b k).i).source
      · simp [Bump.lift, hx, g, f, (A.chart (b k).i).left_inv hx]
      · simp [Bump.lift, hx]
    _ = 1 := by
      rw [← Complex.ofReal_sum, ← Finset.sum_div, div_self (hb x).ne', Complex.ofReal_one]

open P102.U4 (SmoothChart)
omit [CompactSpace A.Base] in
lemma transition_mem (i j : A.Index) {t : E n} (h : t ∈ overlap A i j) :
    transition A i j t ∈ overlap A j i := by
  refine ⟨(A.chart i).map_source h.2, ?_⟩
  change (A.chart i).symm (A.chart i ((A.chart j).symm t)) ∈ (A.chart j).source
  rw [(A.chart i).left_inv h.2]
  exact (A.chart j).map_target h.1

omit [CompactSpace A.Base] in
lemma transition_inv (i j : A.Index) (t : E n) (h : t ∈ overlap A i j) :
    transition A j i (transition A i j t) = t := by
  unfold transition
  rw [(A.chart i).left_inv h.2, (A.chart j).right_inv h.1]

def domain (A : SmoothAtlas n) (i j : A.Index) : TopologicalSpace.Opens (E n) :=
  ⟨overlap A i j, (A.chart j).continuousOn_symm.isOpen_inter_preimage
    (A.chart j).open_target (A.chart i).open_source⟩

def changeChart (A : SmoothAtlas n) (i j : A.Index) :
    SmoothChart (domain A j i) (domain A i j) :=
  ⟨transition A i j, transition A j i, fun _ => transition_mem i j,
    fun _ => transition_mem j i, transition_inv i j, transition_inv j i,
    A.smooth i j, A.smooth j i⟩

def moveTest (B : FrameBundle A r) (i j : A.Index) (a b : Fin r)
    (φ : TestSpace (patch A i)) (h : tsupport φ ⊆ overlap A j i) :
    TestSpace (patch A j) :=
  let ψ : TestSpace (domain A j i) := ⟨φ,φ.contDiff,φ.hasCompactSupport,h⟩
  let χ := P102.U4.coefficientTestProduct ⟨fun t => B.S i j t a b, B.smooth i j a b⟩
    ((changeChart A j i).transportTest ψ)
  ⟨χ,χ.contDiff,χ.hasCompactSupport,χ.tsupport_subset.trans (fun _ ht => ht.1)⟩

omit [CompactSpace A.Base] in
lemma moveTest_eq (B : FrameBundle A r) (i j : A.Index) (a b : Fin r)
    (φ : TestSpace (patch A i)) (h : tsupport φ ⊆ overlap A j i) :
    ⇑(moveTest B i j a b φ h) = (overlap A i j).indicator (fun t =>
      B.S i j t a b * φ (transition A i j t) * (absJacobian (transition A i j) t : ℂ)) := by
  funext t
  let ψ : TestSpace (domain A j i) := ⟨φ,φ.contDiff,φ.hasCompactSupport,h⟩
  change B.S i j t a b * (changeChart A j i).transportTest ψ t = _
  rw [SmoothChart.transportTest_apply, SmoothChart.transportFunction]
  change B.S i j t a b * (overlap A i j).indicator
    (fun y => absJacobian (transition A i j) y • φ (transition A i j y)) t = _
  by_cases ht : t ∈ overlap A i j
  · rw [indicator_of_mem ht, indicator_of_mem ht, Complex.real_smul]
    ring
  · rw [indicator_of_notMem ht, indicator_of_notMem ht, mul_zero]

def zeroSection (B : FrameBundle A r) (s : ℝ) : ClosedSobolev B s := by
  refine ⟨⟨fun _ _ => 0, ?_⟩, ?_⟩
  · intro i j a φ h
    exact ⟨fun b => moveTest B i j a b φ h, fun b => moveTest_eq B i j a b φ h, by simp⟩
  · intro i a χ
    change MemLp (fun ξ : E n => (rho ξ ^ s : ℝ) • (0 : ℂ)) 2 _
    simp only [smul_zero]
    exact MemLp.zero

omit [CompactSpace A.Base] in
lemma glue_move (u : DistributionSection B) (i j : A.Index) (a : Fin r)
    (φ : TestSpace (patch A i)) (h : tsupport φ ⊆ overlap A j i) :
    u.val i a φ = ∑ b, u.val j b (moveTest B i j a b φ h) := by
  obtain ⟨ψ,hψ,e⟩ := u.glue i j a φ h
  rw [e]
  refine Finset.sum_congr rfl fun b _ => congrArg (u.val j b) (TestFunction.ext fun t => ?_)
  rw [hψ,moveTest_eq]

lemma weighted_comb {U : TopologicalSpace.Opens (E n)} (s : ℝ) (a b : ℂ)
    (u v : DistributionSpace U) (χ : TestSpace U) :
    sobolevWeight s (localizedFourier (a • u + b • v) χ) =
      a • sobolevWeight s (localizedFourier u χ) + b • sobolevWeight s (localizedFourier v χ) := by
  funext ξ
  change (rho ξ ^ s : ℝ) • (a • localizedFourier u χ ξ + b • localizedFourier v χ ξ) =
    a • ((rho ξ ^ s : ℝ) • localizedFourier u χ ξ) + b • ((rho ξ ^ s : ℝ) • localizedFourier v χ ξ)
  rw [smul_add,smul_comm a,smul_comm b]

def combine (u v : ClosedSobolev B s) (a b : ℂ) : ClosedSobolev B s := by
  refine ⟨⟨fun i c => a • u.val.val i c + b • v.val.val i c, ?_⟩, ?_⟩
  · intro i j c φ h
    refine ⟨fun d => moveTest B i j c d φ h, fun d => moveTest_eq B i j c d φ h, ?_⟩
    simp only [add_apply, smul_apply,
      glue_move u.val i j c φ h, glue_move v.val i j c φ h, Finset.smul_sum, Finset.sum_add_distrib]
  · intro i c χ
    dsimp only
    rw [weighted_comb]
    exact ((u.property i c χ).const_smul a).add ((v.property i c χ).const_smul b)

lemma coords_combine (L : FiniteLocalization A) (u v : ClosedSobolev B s) (a b : ℂ) :
    coords L (combine u v a b) = a • coords L u + b • coords L v := by
  apply PiLp.ext
  rintro ⟨k,c⟩
  have hu := u.property (L.idx k) c (L.cut k)
  have hv := v.property (L.idx k) c (L.cut k)
  have he : ((combine u v a b).property (L.idx k) c (L.cut k)).toLp _ =
      a • hu.toLp _ + b • hv.toLp _ := by
    rw [← MemLp.toLp_const_smul, ← MemLp.toLp_const_smul, ← MemLp.toLp_add]
    exact Lp.ext ((MemLp.coeFn_toLp _).trans
      ((Filter.EventuallyEq.of_eq (weighted_comb s a b _ _ _)).trans (MemLp.coeFn_toLp _).symm))
  change factor n • _ = a • (factor n • hu.toLp _) + b • (factor n • hv.toLp _)
  rw [he,smul_add,smul_comm a,smul_comm b]

def coordinateRange (L : FiniteLocalization A) (B : FrameBundle A r) (s : ℝ) :
    Submodule ℂ (Ambient L r) :=
  Submodule.ofLinearComb (range (coords (B := B) (s := s) L))
    ⟨_,zeroSection B s,rfl⟩ (by
      rintro _ ⟨u,rfl⟩ _ ⟨v,rfl⟩ a b
      exact ⟨_,coords_combine L u v a b⟩)


open JointAnalysis.AN11 (localize localize_spec localizedFourier_spec compactFourierRepresentation)
open P102.Specs.U3.TemperedFourier (fourierStrong_value checkStrong_value)

lemma localize_eq {U : TopologicalSpace.Opens (E n)} (u v : DistributionSpace U)
    (χ : TestSpace U) (h : localizedFourier u χ =ᵐ[volume] localizedFourier v χ) :
    localize u χ = localize v χ := by
  obtain ⟨hu,eu⟩ := localizedFourier_spec u χ
  obtain ⟨hv,ev⟩ := localizedFourier_spec v χ
  obtain ⟨T,hT,_,iT,cT,_⟩ := compactFourierRepresentation (localize u χ) hu
  obtain ⟨S,hS,_,iS,cS,_⟩ := compactFourierRepresentation (localize v χ) hv
  unfold localizedFourier at h
  simp only [eu,ev] at h
  have he := Measure.eq_of_ae_eq h (cT.continuous.comp (frequencyScale n).continuous)
    (cS.continuous.comp (frequencyScale n).continuous)
  have ht : fourierStrong_value n T = fourierStrong_value n S := by
    apply ContinuousLinearMap.ext
    intro φ
    rw [(iT φ).2,(iS φ).2]
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    obtain ⟨y,rfl⟩ := (frequencyScale n).surjective x
    exact congrArg (fun z => z * φ (frequencyScale n y)) (congrFun he y)
  have hinv := (JointAnalysis.AN11.C03_01.dual.2.2.2.1 n).1
  have ts : T = S := by
    have e := congrArg (checkStrong_value n) ht
    change ((checkStrong_value n).comp (fourierStrong_value n)) T =
      ((checkStrong_value n).comp (fourierStrong_value n)) S at e
    rw [hinv] at e
    exact e
  apply ContinuousLinearMap.ext
  intro φ
  rw [← hT, ← hS, ts]

lemma coords_localize {L : FiniteLocalization A} {u v : ClosedSobolev B s}
    (h : coords L u = coords L v) (k : Fin L.count) (a : Fin r) :
    localize (u.val.val (L.idx k) a) (L.cut k) =
    localize (v.val.val (L.idx k) a) (L.cut k) := by
  have hu := u.property (L.idx k) a (L.cut k)
  have hv := v.property (L.idx k) a (L.cut k)
  have hp : 0 < factor n := by unfold factor; positivity
  have e : hu.toLp _ = hv.toLp _ :=
    smul_right_injective (Hilbert n) hp.ne' (congrArg (fun x : Ambient L r => x (k,a)) h)
  apply localize_eq
  have ha := hu.coeFn_toLp.symm.trans (e.symm ▸ hv.coeFn_toLp :
    ⇑(hu.toLp _) =ᵐ[euclideanVolume n] _)
  filter_upwards [ha] with ξ hξ
  have hρ : 0 < rho ξ := by unfold rho; positivity
  exact smul_right_injective ℂ (Real.rpow_pos_of_pos hρ s).ne' hξ

omit [CompactSpace A.Base] in
lemma agree_on_piece (u v : DistributionSection B) (i j : A.Index)
    (χ : TestSpace (patch A j)) (h : ∀ a, localize (u.val j a) χ = localize (v.val j a) χ)
    (a : Fin r) (φ : TestSpace (patch A i))
    (hφ : tsupport φ ⊆ overlap A j i ∩ {t | χ (transition A j i t) ≠ 0}) :
    u.val i a φ = v.val i a φ := by
  let W : TopologicalSpace.Opens (E n) :=
    ⟨overlap A j i ∩ {t | χ (transition A j i t) ≠ 0},
      (χ.contDiff.continuous.comp_continuousOn (A.smooth j i).continuousOn).isOpen_inter_preimage
        (domain A j i).isOpen (isOpen_ne (x := (0 : ℂ)))⟩
  have hw : tsupport φ ⊆ W := hφ
  have hd : ContDiffOn ℝ ∞ (fun t => (χ (transition A j i t))⁻¹) W := by
    intro t ht
    exact ((χ.contDiff.contDiffAt.comp t ((A.smooth j i).contDiffAt
      ((domain A j i).isOpen.mem_nhds ht.1))).inv ht.2).contDiffWithinAt
  let ψ := P102.U4.coefficientTestProduct ⟨_,hd⟩
    (⟨φ,φ.contDiff,φ.hasCompactSupport,hw⟩ : TestSpace W)
  have hs : tsupport ψ ⊆ overlap A j i := ψ.tsupport_subset.trans (fun _ ht => ht.1)
  let θ : TestSpace (patch A i) :=
    ⟨ψ,ψ.contDiff,ψ.hasCompactSupport,hs.trans (fun _ ht => ht.1)⟩
  have ho : tsupport φ ⊆ overlap A j i := hφ.trans inter_subset_left
  rw [glue_move u i j a φ ho, glue_move v i j a φ ho]
  refine Finset.sum_congr rfl fun b _ => ?_
  let η := P102.U4.zeroExtension ℂ le_top (moveTest B i j a b θ hs)
  have he : P102.U4.coefficientTestProduct ⟨η, η.contDiff.contDiffOn⟩ χ =
      moveTest B i j a b φ ho := by
    apply TestFunction.ext
    intro y
    change η y * χ y = _
    have hy : η y = moveTest B i j a b θ hs y := by
      simp [η,P102.U4.zeroExtension,TestFunction.monoCLM_apply]
    rw [hy,moveTest_eq,moveTest_eq]
    by_cases hm : y ∈ overlap A i j
    · rw [indicator_of_mem hm,indicator_of_mem hm]
      have ht (x : E n) : θ x = (χ (transition A j i x))⁻¹ * φ x := rfl
      rw [ht,transition_inv i j y hm]
      by_cases hz : χ y = 0
      · have hn : φ (transition A i j y) = 0 := by
          by_contra hne
          have hh := (hφ (subset_tsupport φ hne)).2
          exact hh (by rw [transition_inv i j y hm,hz])
        simp [hn]
      · field_simp
    · rw [indicator_of_notMem hm,indicator_of_notMem hm,zero_mul]
  rw [← he, ← (localize_spec (u.val j b) χ).2 η, ← (localize_spec (v.val j b) χ).2 η]
  exact DFunLike.congr_fun (h b) η


lemma coords_injective (L : FiniteLocalization A) :
    Function.Injective (coords (B := B) (s := s) L) := by
  intro u v h
  apply Subtype.ext
  suffices u.val.val = v.val.val by
    exact (DistributionSection.mk.injEq _ u.val.glue _ v.val.glue).mpr this
  funext i a
  let T := u.val.val i a - v.val.val i a
  have he : P102.U4.relativeSupport T ⊆ ∅ := by
    intro t ht
    let x := (A.chart i).symm t
    obtain ⟨k,hk⟩ : ∃ k, x ∈ (A.chart (L.idx k)).source ∧
        L.cut k (A.chart (L.idx k) x) ≠ 0 := by
      by_contra! hn
      have e := L.unity x
      rw [Finset.sum_eq_zero (fun k _ => ?_)] at e
      · exact zero_ne_one e
      by_cases hm : x ∈ (A.chart (L.idx k)).source
      · rw [indicator_of_mem hm,hn k hm]
      · rw [indicator_of_notMem hm]
    let j := L.idx k
    let χ := L.cut k
    let W := overlap A j i ∩ {y | χ (transition A j i y) ≠ 0}
    have ho : IsOpen W :=
      (χ.contDiff.continuous.comp_continuousOn (A.smooth j i).continuousOn).isOpen_inter_preimage
        (domain A j i).isOpen (isOpen_ne (x := (0 : ℂ)))
    refine False.elim (P102.U4.notMem_relativeSupport_of_vanishes T ho
      (fun _ hy => hy.1.1) ?_ ⟨⟨ht.1,hk.1⟩,hk.2⟩ ht)
    intro φ hφ
    exact sub_eq_zero.mpr (agree_on_piece u.val v.val i j χ (coords_localize h k) a φ hφ)
  apply sub_eq_zero.mp
  apply ContinuousLinearMap.ext
  intro φ
  exact (P102.U4.supportLocality n ℂ _ T φ 0 ∅ isOpen_empty he (Set.eqOn_empty _ _)).trans
    (map_zero T)

open P102.U4 (regularDistribution testToSchwartz WholeTests coefficientTestProduct)
open JointAnalysis.AN11.Pull (pairing)
open private integralFormula from MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.C03_04
open private wave from MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.CompactFrequency
open scoped FourierTransform

lemma smooth_local {U : TopologicalSpace.Opens (E n)} {f : E n → ℂ}
    (hf : ContDiffOn ℝ ∞ f U) (s : ℝ) :
    memLocalSobolev s (regularDistribution U f) := by
  intro χ
  let b := coefficientTestProduct ⟨f,hf⟩ χ
  let p := testToSchwartz n ℂ (⟨b,b.contDiff,b.hasCompactSupport,subset_univ _⟩ : WholeTests n ℂ)
  have eq : localizedFourier (regularDistribution U f) χ = ⇑(fourierSchwartz n p) := by
    funext ξ
    let η := frequencyScale n ξ
    change JointAnalysis.AN11.Expected.localizedFourierValue (regularDistribution U f) χ η =
      𝓕 p η
    unfold JointAnalysis.AN11.Expected.localizedFourierValue
    dsimp only
    rw [pairing hf.continuousOn, integralFormula]
    apply integral_congr_ae
    filter_upwards with y
    change f y * (wave η y * χ y) = wave η y * (f y * χ y)
    ring
  rw [eq]
  obtain ⟨_,_,h⟩ := SobolevDensity.inclusion n s p
  exact h.1

lemma test_integrable {U : TopologicalSpace.Opens (E n)} {f : E n → ℂ}
    (hf : ContDiffOn ℝ ∞ f U) (χ : TestSpace U) :
    Integrable (fun x => f x * χ x) volume := by
  let b := coefficientTestProduct ⟨f,hf⟩ χ
  exact b.contDiff.continuous.integrable_of_hasCompactSupport b.hasCompactSupport

omit [CompactSpace A.Base] in
lemma smooth_glue (w : BundleSection B) (f : A.Index → Fin r → E n → ℂ)
    (hd : ∀ i a, ContDiffOn ℝ ∞ (f i a) (patch A i : Set _))
    (he : ∀ i a (x : ↥(patch A i)), f i a x = w.val i x a)
    (i j : A.Index) (a : Fin r) (φ : TestSpace (patch A i))
    (h : tsupport φ ⊆ overlap A j i) :
    regularDistribution (patch A i) (f i a) φ =
      ∑ b, regularDistribution (patch A j) (f j b) (moveTest B i j a b φ h) := by
  let F := changeChart A j i
  have cov := integral_image_eq_integral_abs_det_fderiv_smul volume
    (domain A i j).isOpen.measurableSet (fun y hy => (F.inv_hasFDerivAt hy).hasFDerivWithinAt)
    F.symm.injOn (fun x => f i a x * φ x)
  rw [F.inv_image] at cov
  rw [pairing (hd i a).continuousOn,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (domain A j i : Set _)) (by
      intro x hx
      rw [image_eq_zero_of_notMem_tsupport (fun ht => hx (h ht)),mul_zero]),cov]
  simp_rw [pairing (hd j _).continuousOn]
  rw [← integral_finsetSum _ (fun b _ => test_integrable (hd j b) (moveTest B i j a b φ h))]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (domain A i j : Set _))
    (f := fun y => ∑ b, f j b y * moveTest B i j a b φ h y) (by
      intro y hy
      apply Finset.sum_eq_zero
      intro b _
      rw [moveTest_eq,indicator_of_notMem (show y ∉ overlap A i j from hy),mul_zero])]
  apply setIntegral_congr_fun (domain A i j).isOpen.measurableSet
  intro y hy
  let x : ↥(patch A i) := ⟨transition A i j y,(transition_mem i j hy).1⟩
  let t : ↥(patch A j) := ⟨y,hy.1⟩
  have hg := w.glue i j t x ((A.chart i).left_inv hy.2)
  change absJacobian (transition A i j) y • (f i a x * φ x) = _
  rw [he i a x,hg,Complex.real_smul, Matrix.mulVec,dotProduct, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [moveTest_eq,indicator_of_mem (show y ∈ overlap A i j from hy),show f j b y = w.val j t b from he j b t]
  dsimp only [t,x]
  ring

theorem smooth_inclusion (s : ℝ) (w : BundleSection B) (hw : SmoothSection w) :
    ∃ u : ClosedSobolev B s, RepresentsSection w u.val := by
  unfold SmoothSection at hw
  choose f hd he using hw
  refine ⟨⟨⟨fun i a => regularDistribution (patch A i) (f i a), ?_⟩,
    fun i a => smooth_local (hd i a) s⟩, ?_⟩
  · intro i j a φ h
    exact ⟨fun b => moveTest B i j a b φ h,fun b => moveTest_eq B i j a b φ h,
      smooth_glue w f hd he i j a φ h⟩
  · intro i a φ
    exact ⟨f i a,he i a,test_integrable (hd i a) φ,pairing (hd i a).continuousOn φ⟩

open private synth recover inj coord coord_eq pos member from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SobolevCore
open private scaled stretch from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.TemperedTransform
open private J from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SobolevDensity
open CoordinateSobolev
open private W W_apply w weight transform cancel R growth from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SobolevCore
open P102.Specs.U3.TemperedFourier (Induces)
variable {U : TopologicalSpace.Opens (E n)}

lemma localized_rep (u : DistributionSpace U) (χ : TestSpace U) :
    ∃ T : Tempered n, (∀ φ : WholeTests n ℂ, T (testToSchwartz n ℂ φ) = localize u χ φ) ∧
      Induces (fourierDual T) (localizedFourier u χ) ∧ Continuous (localizedFourier u χ) := by
  obtain ⟨h,e⟩ := localizedFourier_spec u χ
  obtain ⟨T,ht,_,hi,hc,_⟩ := compactFourierRepresentation (localize u χ) h
  refine ⟨T,ht,?_⟩
  have eq : localizedFourier u χ = fun x => JointAnalysis.AN11.Expected.compactFourierValue
      (localize u χ) h (frequencyScale n x) := funext fun x => congrFun e _
  rw [eq]
  refine ⟨?_,hc.continuous.comp (frequencyScale n).continuous⟩
  simpa only [one_mul] using scaled (v := fourierDual T) hi 1 (fun φ => by
    rw [one_mul,(TemperedTransform.scaling T φ (stretch φ) (fun _ => rfl)).1])

def Piece (s : ℝ) (u : DistributionSpace U) (χ : TestSpace U) (g : Hilbert n) : Prop :=
  ∀ φ : WholeTests n ℂ, synth s g (testToSchwartz n ℂ φ) = localize u χ φ

lemma piece_raw (u : DistributionSpace U) (χ : TestSpace U)
    (h : MemLp (sobolevWeight s (localizedFourier u χ)) 2 volume) :
    Piece s u χ (h.toLp _) := by
  obtain ⟨T,ht,hi,_⟩ := localized_rep u χ
  have hr : isSobolevRepresentative s T (localizedFourier u χ) := ⟨h,hi⟩
  unfold Piece
  erw [recover hr]
  exact ht

lemma Piece.raw {u : DistributionSpace U} {χ : TestSpace U} {g : Hilbert n}
    (h : Piece s u χ g) :
    ∃ hm : MemLp (sobolevWeight s (localizedFourier u χ)) 2 volume, hm.toLp _ = g := by
  obtain ⟨T,ht,hi,hc⟩ := localized_rep u χ
  have e : synth s g = T := DFunLike.coe_injective
    ((P102.U4.testToSchwartz_denseRange n ℂ).equalizer (synth s g).continuous T.continuous
      (funext fun φ => (h φ).trans (ht φ).symm))
  subst T
  have hcont : Continuous (sobolevWeight s (localizedFourier u χ)) := by
    have he : sobolevWeight s (localizedFourier u χ) = fun x => w s x * localizedFourier u χ x :=
      funext (weight _ _)
    rw [he]
    exact ((growth s).1.continuous).mul hc
  have ha : ⇑g =ᵐ[volume] sobolevWeight s (localizedFourier u χ) := by
    apply ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp g).locallyIntegrable (by norm_num))
      hcont.locallyIntegrable
    intro f hf hfc
    let φ : SchwartzTests n := SchwartzMap.postcompCLM Complex.ofRealCLM (hfc.toSchwartzMap hf)
    have he := (hi (W s φ)).2
    rw [transform, R, Lp.toTemperedDistributionCLM_apply, Lp.toTemperedDistribution_apply] at he
    have hw : W (-s) (W s φ) = φ := by
      ext x
      rw [W_apply,W_apply,← mul_assoc,cancel,one_mul]
    rw [hw] at he
    refine Eq.trans ?_ (he.trans ?_)
    · exact integral_congr_ae (Eventually.of_forall fun x => Complex.real_smul)
    apply integral_congr_ae
    filter_upwards with x
    rw [W_apply,weight,Complex.real_smul,show φ x = (f x : ℂ) from rfl]
    ring
  have hm := MemLp.ae_eq ha (Lp.memLp g)
  exact ⟨hm,Lp.ext (hm.coeFn_toLp.trans ha.symm)⟩


open JointAnalysis.AN11.Push (bump)
open P102.U4 (zeroExtension testToSchwartzCLM)

def raw (s : ℝ) (u : DistributionSpace U) (χ : TestSpace U) (h : memLocalSobolev s u) :
    Hilbert n := (h χ).toLp _

lemma localize_one (u : DistributionSpace U) (χ φ : TestSpace U)
    (h : ∀ x ∈ tsupport φ, χ x = 1) :
    localize u χ (zeroExtension ℂ le_top φ) = u φ := by
  erw [(localize_spec u χ).2]
  apply congrArg u
  apply TestFunction.ext
  intro x
  change zeroExtension ℂ le_top φ x * χ x = φ x
  have he : zeroExtension ℂ le_top φ x = φ x := by
    simp [zeroExtension,TestFunction.monoCLM_apply]
  rw [he]
  by_cases hx : x ∈ tsupport φ
  · rw [h x hx,mul_one]
  · rw [image_eq_zero_of_notMem_tsupport hx,zero_mul]

lemma local_limit (u : ℕ → DistributionSpace U) (hu : ∀ m, memLocalSobolev s (u m))
    (hg : ∀ χ : TestSpace U, ∃ g : Hilbert n,
      Tendsto (fun m => raw s (u m) χ (hu m)) atTop (𝓝 g)) :
    ∃ v : DistributionSpace U, ∃ hv : memLocalSobolev s v,
      (∀ φ, Tendsto (fun m => u m φ) atTop (𝓝 (v φ))) ∧
      ∀ χ, Tendsto (fun m => raw s (u m) χ (hu m)) atTop (𝓝 (raw s v χ hv)) := by
  choose g hg using hg
  have ht (χ : TestSpace U) (φ : WholeTests n ℂ) :
      Tendsto (fun m => localize (u m) χ φ) atTop (𝓝 (synth s (g χ) (testToSchwartz n ℂ φ))) := by
    have h := ((synth_cont s (testToSchwartz n ℂ φ)).tendsto _).comp (hg χ)
    exact h.congr' (Eventually.of_forall fun m => piece_raw (u m) χ (hu m χ) φ)
  let T (χ : TestSpace U) := (synth s (g χ)).comp
    ((testToSchwartzCLM n ℂ).comp (zeroExtension ℂ (show U ≤ ⊤ from le_top)))
  have ht' (χ φ : TestSpace U) (h : ∀ x ∈ tsupport φ, χ x = 1) :
      Tendsto (fun m => u m φ) atTop (𝓝 (T χ φ)) :=
    (ht χ (zeroExtension ℂ le_top φ)).congr'
      (Eventually.of_forall fun m => localize_one (u m) χ φ h)
  have ex (φ : TestSpace U) : ∃ c, Tendsto (fun m => u m φ) atTop (𝓝 c) := by
    obtain ⟨χ,hχ⟩ := bump (𝕜 := ℂ) φ.hasCompactSupport φ.tsupport_subset
    exact ⟨_,ht' χ φ (fun x hx => (hχ x hx).self_of_nhds)⟩
  choose v hv using ex
  have hc (K : TopologicalSpace.Compacts (E n)) (hK : (K : Set (E n)) ⊆ U) :
      Continuous (v ∘ TestFunction.ofSupportedIn hK) := by
    obtain ⟨χ,hχ⟩ := bump (𝕜 := ℂ) K.isCompact hK
    have he : v ∘ TestFunction.ofSupportedIn hK = T χ ∘ TestFunction.ofSupportedIn hK := by
      funext φ
      exact tendsto_nhds_unique (hv _) (ht' χ _ (fun x hx =>
        (hχ x (φ.tsupport_subset hx)).self_of_nhds))
    rw [he]
    exact (T χ).continuous.comp (TestFunction.continuous_ofSupportedIn _)
  let V : DistributionSpace U := TestFunction.mkCLM ℂ v
    (fun φ ψ => tendsto_nhds_unique (hv _) (((hv φ).add (hv ψ)).congr'
      (Eventually.of_forall fun m => (map_add (u m) φ ψ).symm)))
    (fun c φ => tendsto_nhds_unique (hv _) (((hv φ).const_smul c).congr'
      (Eventually.of_forall fun m => (map_smul (u m) c φ).symm))) hc
  have hp (χ : TestSpace U) : Piece s V χ (g χ) := by
    intro φ
    apply tendsto_nhds_unique (ht χ φ)
    unfold localize
    simp_rw [(localize_spec _ χ).2 φ]
    exact hv _
  have hm : memLocalSobolev s V := fun χ => (hp χ).raw.choose
  refine ⟨V,hm,hv,fun χ => ?_⟩
  have he : raw s V χ hm = g χ := (hp χ).raw.choose_spec
  rw [he]
  exact hg χ

lemma pull_operator {V : TopologicalSpace.Opens (E n)} (F : SmoothChart U V)
    (a : TestSpace V) (s : ℝ) :
    ∃ T : Hilbert n →L[ℝ] Hilbert n,
      (∀ f : SchwartzTests n, T (J s f) = J s (pull F a f)) ∧
      ∀ (g : Hilbert n) (φ : SchwartzTests n),
        synth s (T g) φ = synth s g (pull F.symm (F.transportTest a) φ) := by
  let e := (J (n := n) s).toLinearMap
  let L := e.comp ((pull F a).restrictScalars ℝ)
  let T := L.extendOfNorm e
  have hd : DenseRange e := denseJ s
  have ht (f : SchwartzTests n) : T (J s f) = J s (pull F a f) :=
    LinearMap.extendOfNorm_eq (f := L) hd (estimateReal F s a) f
  refine ⟨T,ht,fun g φ => ?_⟩
  let ψ := pull F.symm (F.transportTest a) φ
  apply congrFun (hd.equalizer ((synth_cont s φ).comp T.continuous) (synth_cont s ψ) ?_) g
  funext p
  change synth s (T (J s p)) φ = synth s (J s p) ψ
  rw [ht, synthJ, synthJ, transpose_pair]

section Charts
omit [CompactSpace A.Base]
variable {i j : A.Index}

def crossCut (χ : TestSpace (patch A i)) (η : TestSpace (patch A j)) :
    TestSpace (domain A j i) := by
  let f := (overlap A j i).indicator (fun x => χ x * η (transition A j i x))
  have hs : tsupport f ⊆ tsupport χ := by
    refine closure_mono fun x hx => ?_
    change f x ≠ 0 at hx
    change χ x ≠ 0
    exact fun h => hx (by simp [f,indicator,h])
  have ht : tsupport f ⊆ overlap A j i := by
    intro x hx
    have hi := χ.tsupport_subset (hs hx)
    refine ⟨hi,?_⟩
    let K := (A.chart j).symm '' tsupport η
    have hc : IsCompact K := η.hasCompactSupport.image_of_continuousOn
      ((A.chart j).continuousOn_symm.mono η.tsupport_subset)
    have hk : (A.chart i).symm x ∈ K := by
      by_contra hn
      have he := (A.chart i).continuousAt_symm hi
      obtain ⟨y,hy,hy'⟩ := (mem_closure_iff_nhds.mp hx) _
        (he.preimage_mem_nhds (hc.isClosed.isOpen_compl.mem_nhds hn))
      change f y ≠ 0 at hy'
      by_cases hm : y ∈ overlap A j i
      · rw [show f y = _ from indicator_of_mem hm (fun z => χ z * η (transition A j i z))] at hy'
        exact hy ⟨transition A j i y,subset_tsupport η (right_ne_zero_of_mul hy'),
          (A.chart j).left_inv hm.2⟩
      · exact hy' (indicator_of_notMem hm _)
    obtain ⟨y,hy,he⟩ := hk
    change (A.chart i).symm x ∈ (A.chart j).source
    rw [← he]
    exact (A.chart j).map_target (η.tsupport_subset hy)
  have hd : ContDiffOn ℝ ∞ f (domain A j i : Set _) :=
    (χ.contDiff.contDiffOn.mul (η.contDiff.comp_contDiffOn (A.smooth j i))).congr
      (fun _ hx => indicator_of_mem hx _)
  exact ⟨f, P102.U4.smoothZeroExtension n ℂ (domain A j i) f hd ht,
    χ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) hs,ht⟩

lemma cross_apply (χ : TestSpace (patch A i)) (η : TestSpace (patch A j)) (x : E n) :
    crossCut χ η x = (overlap A j i).indicator (fun t => χ t * η (transition A j i t)) x := rfl

def frameCut (B : FrameBundle A r) (a b : Fin r)
    (χ : TestSpace (patch A i)) (η : TestSpace (patch A j)) :
    TestSpace (domain A j i) :=
  localMul (crossCut χ η) (fun t => B.S i j (transition A j i t) a b)
    ((B.smooth i j a b).comp (A.smooth j i) (fun _ => transition_mem j i))

def partTest (χ : TestSpace (patch A i)) (η : TestSpace (patch A j))
    (φ : WholeTests n ℂ) : TestSpace (patch A i) :=
  let q := coefficientTestProduct ⟨φ,φ.contDiff.contDiffOn⟩ (crossCut χ η)
  ⟨q,q.contDiff,q.hasCompactSupport,q.tsupport_subset.trans (fun _ h => h.1)⟩

lemma part_supp (χ : TestSpace (patch A i)) (η : TestSpace (patch A j))
    (φ : WholeTests n ℂ) : tsupport (partTest χ η φ) ⊆ overlap A j i :=
  (coefficientTestProduct ⟨φ,φ.contDiff.contDiffOn⟩ (crossCut χ η)).tsupport_subset

lemma part_sum (L : FiniteLocalization A) (χ : TestSpace (patch A i))
    (φ : WholeTests n ℂ) :
    ∑ k, partTest χ (L.cut k) φ = coefficientTestProduct ⟨φ,φ.contDiff.contDiffOn⟩ χ := by
  apply TestFunction.ext
  intro x
  let ev : TestSpace (patch A i) →+ ℂ := ⟨⟨fun ψ => ψ x,rfl⟩,fun _ _ => rfl⟩
  exact (map_sum ev (fun k => partTest χ (L.cut k) φ) Finset.univ).trans (by
    change ∑ k, φ x * crossCut χ (L.cut k) x = φ x * χ x
    rw [← Finset.mul_sum]
    congr 1
    by_cases hx : x ∈ (A.chart i).target
    · conv_rhs => rw [← mul_one (χ x),← L.unity ((A.chart i).symm x),Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [cross_apply]
      by_cases hy : (A.chart i).symm x ∈ (A.chart (L.idx k)).source
      · rw [indicator_of_mem (show x ∈ overlap A (L.idx k) i from ⟨hx,hy⟩),indicator_of_mem hy]
        rfl
      · rw [indicator_of_notMem (show x ∉ overlap A (L.idx k) i from fun h => hy h.2),
          indicator_of_notMem hy,mul_zero]
    · have hz : χ x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (χ.tsupport_subset h))
      simp [cross_apply,indicator,hz]
  )

end Charts

lemma synth_sum {ι : Type} [Fintype ι] (g : ι → Hilbert n) (s : ℝ) (φ : SchwartzTests n) :
    synth s (∑ k, g k) φ = ∑ k, synth s (g k) φ := by
  change R n (∑ k, g k) (W (-s) (inverseFourierSchwartz n φ)) = _
  rw [map_sum,sum_apply]
  rfl

section Reconstruction
variable {i j : A.Index}
omit [CompactSpace A.Base] in
lemma piece_pull (B : FrameBundle A r) (a b : Fin r) (χ : TestSpace (patch A i))
    (η θ : TestSpace (patch A j)) (hη : ∀ y ∈ tsupport θ, η y = 1)
    (u : DistributionSpace (patch A j)) (hu : memLocalSobolev s u)
    (φ : WholeTests n ℂ) :
    let F := changeChart A j i
    let c := frameCut B a b χ η
    synth s (raw s u θ hu) (pull F.symm (F.transportTest c) (testToSchwartz n ℂ φ)) =
      u (moveTest B i j a b (partTest χ θ φ) (part_supp χ θ φ)) := by
  intro F c
  let q := localMul (F.transportTest c) (φ ∘ F.invFun)
    (φ.contDiff.comp_contDiffOn F.inv_smooth)
  let ψ : WholeTests n ℂ := ⟨q,q.contDiff,q.hasCompactSupport,subset_univ _⟩
  refine (piece_raw u θ (hu θ) ψ).trans ?_
  refine ((localize_spec u θ).2 ψ).trans ?_
  apply congrArg u
  apply TestFunction.ext
  intro y
  change F.transportTest c y * φ (transition A i j y) * θ y = _
  rw [moveTest_eq,SmoothChart.transportTest_apply,SmoothChart.transportFunction]
  change (overlap A i j).indicator (fun z =>
    absJacobian (transition A i j) z • c (transition A i j z)) y * _ * _ = _
  by_cases hy : y ∈ overlap A i j
  · rw [indicator_of_mem hy,indicator_of_mem hy,Complex.real_smul]
    let x := transition A i j y
    have hx : x ∈ overlap A j i := transition_mem i j hy
    have he : transition A j i x = y := transition_inv i j y hy
    have hc : c x = χ x * η y * B.S i j y a b := by
      change crossCut χ η x * B.S i j (transition A j i x) a b = _
      rw [cross_apply, indicator_of_mem hx,he]
    have hp : partTest χ θ φ x = φ x * (χ x * θ y) := by
      change φ x * crossCut χ θ x = _
      rw [cross_apply,indicator_of_mem hx,he]
    dsimp only [x] at hc hp
    rw [hc,hp]
    by_cases hm : y ∈ tsupport θ
    · rw [hη y hm]
      ring
    · simp [image_eq_zero_of_notMem_tsupport hm]
  · rw [indicator_of_notMem hy,indicator_of_notMem hy,zero_mul,zero_mul]

def larger (θ : TestSpace U) : TestSpace U :=
  (bump (𝕜 := ℂ) θ.hasCompactSupport θ.tsupport_subset).choose

lemma larger_eq (θ : TestSpace U) : ∀ y ∈ tsupport θ, larger θ y = 1 :=
  fun y hy => ((bump (𝕜 := ℂ) θ.hasCompactSupport θ.tsupport_subset).choose_spec y hy).self_of_nhds

def block (s : ℝ) (B : FrameBundle A r) (a b : Fin r) (χ : TestSpace (patch A i))
    (η : TestSpace (patch A j)) : Hilbert n →L[ℝ] Hilbert n :=
  (pull_operator (changeChart A j i) (frameCut B a b χ η) s).choose

def reconstruct (L : FiniteLocalization A) (s : ℝ) (B : FrameBundle A r)
    (a : Fin r) (χ : TestSpace (patch A i)) (z : Ambient L r) : Hilbert n :=
  ∑ k, ∑ b, block s B a b χ (larger (L.cut k)) ((factor n)⁻¹ • z (k,b))

omit [CompactSpace A.Base] in
lemma reconstruct_cont (L : FiniteLocalization A) (s : ℝ) (B : FrameBundle A r)
    (a : Fin r) (χ : TestSpace (patch A i)) : Continuous (reconstruct L s B a χ) :=
  continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun b _ =>
    (block s B a b χ (larger (L.cut k))).continuous.comp
      ((PiLp.continuous_apply 2 (fun _ : Fin L.count × Fin r => Hilbert n) (k,b)).const_smul (factor n)⁻¹)

lemma reconstruct_coords (L : FiniteLocalization A) (u : ClosedSobolev B s)
    (a : Fin r) (χ : TestSpace (patch A i)) :
    reconstruct L s B a χ (coords L u) = raw s (u.val.val i a) χ (u.property i a) := by
  suffices h : Piece s (u.val.val i a) χ (reconstruct L s B a χ (coords L u)) from
    h.raw.choose_spec.symm
  intro φ
  refine Eq.trans ?_ ((localize_spec (u.val.val i a) χ).2 φ).symm
  unfold reconstruct
  rw [synth_sum,← part_sum L χ φ,map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [synth_sum,glue_move u.val i (L.idx k) a _ (part_supp χ (L.cut k) φ)]
  refine Finset.sum_congr rfl fun b _ => ?_
  let g := raw s (u.val.val (L.idx k) b) (L.cut k) (u.property (L.idx k) b)
  change synth s (block s B a b χ (larger (L.cut k)) ((factor n)⁻¹ • factor n • g)) _ = _
  rw [inv_smul_smul₀ (pos n).ne']
  exact ((pull_operator _ _ _).choose_spec.2 g _).trans
    (piece_pull B a b χ _ (L.cut k) (larger_eq _) _ (u.property (L.idx k) b) φ)

end Reconstruction

theorem complete_conditional : Expected.complete := by
  intro n r A hA B s L
  refine ⟨coords_injective L,coordinateRange L B s,?_,rfl⟩
  apply isClosed_of_closure_subset
  intro z hz
  obtain ⟨x,hx,ht⟩ := mem_closure_iff_seq_limit.mp hz
  change ∀ m, ∃ u : ClosedSobolev B s, coords L u = x m at hx
  choose u hu using hx
  have hlimit (i : A.Index) (a : Fin r) (χ : TestSpace (patch A i)) :
      Tendsto (fun m => raw s ((u m).val.val i a) χ ((u m).property i a)) atTop
        (𝓝 (reconstruct L s B a χ z)) :=
    (((reconstruct_cont L s B a χ).tendsto z).comp ht).congr' (Eventually.of_forall fun m => by
      dsimp only [Function.comp_apply]
      rw [← hu m,reconstruct_coords])
  have hl (i : A.Index) (a : Fin r) := local_limit (fun m => (u m).val.val i a)
    (fun m => (u m).property i a) (fun χ => ⟨_,hlimit i a χ⟩)
  choose v hv h using hl
  have glue (i j : A.Index) (a : Fin r) (φ : TestSpace (patch A i))
      (hp : tsupport φ ⊆ overlap A j i) :
      v i a φ = ∑ b, v j b (moveTest B i j a b φ hp) := by
    apply tendsto_nhds_unique ((h i a).1 φ)
    exact (tendsto_finsetSum _ (fun b _ => (h j b).1 (moveTest B i j a b φ hp))).congr'
      (Eventually.of_forall fun m => (glue_move (u m).val i j a φ hp).symm)
  let w : ClosedSobolev B s := ⟨⟨v,fun i j a φ hp =>
    ⟨fun b => moveTest B i j a b φ hp,fun b => moveTest_eq B i j a b φ hp,glue i j a φ hp⟩⟩,hv⟩
  refine ⟨w,PiLp.ext ?_⟩
  rintro ⟨k,a⟩
  exact tendsto_nhds_unique (((h (L.idx k) a).2 (L.cut k)).const_smul (factor n))
    ((((PiLp.continuous_apply 2 _ (k,a)).tendsto z).comp ht).congr'
      (Eventually.of_forall fun m => congrArg (fun t : Ambient L r => t (k,a)) (hu m).symm))

section SmoothReconstruction
variable (L : FiniteLocalization A)
omit [CompactSpace A.Base]

def extendFrame (B : FrameBundle A r) (j : A.Index) (v : E n → Fin r → ℂ)
    (i : A.Index) (x : E n) : Fin r → ℂ :=
  (A.chart j).source.indicator
    (fun p => (B.S i j (A.chart j p)).mulVec (v (A.chart j p))) ((A.chart i).symm x)

lemma extendFrame_glue (B : FrameBundle A r) (k : A.Index) (v : E n → Fin r → ℂ)
    (i j : A.Index) (t : ↥(patch A j)) (x : ↥(patch A i))
    (h : (A.chart i).symm x = (A.chart j).symm t) :
    extendFrame B k v i x = (B.S i j t).mulVec (extendFrame B k v j t) := by
  unfold extendFrame
  rw [h]
  let p := (A.chart j).symm t
  by_cases hk : p ∈ (A.chart k).source
  · have hj : A.chart k p ∈ overlap A j k :=
      ⟨(A.chart k).map_source hk,by
        change (A.chart k).symm (A.chart k p) ∈ (A.chart j).source
        rw [(A.chart k).left_inv hk]
        exact (A.chart j).map_target t.property⟩
    have hi : A.chart k p ∈ overlap A i k :=
      ⟨(A.chart k).map_source hk,by
        change (A.chart k).symm (A.chart k p) ∈ (A.chart i).source
        rw [(A.chart k).left_inv hk,show p = _ from h.symm]
        exact (A.chart i).map_target x.property⟩
    have he : transition A j k (A.chart k p) = t := by
      unfold transition
      rw [(A.chart k).left_inv hk]
      exact (A.chart j).right_inv t.property
    have hc := B.cocycle i j k _ hj hi
    rw [he] at hc
    rw [indicator_of_mem hk,indicator_of_mem hk,Matrix.mulVec_mulVec,hc]
  · rw [indicator_of_notMem hk,indicator_of_notMem hk,Matrix.mulVec_zero]

def assemble (B : FrameBundle A r) (p : Fin L.count → Fin r → SchwartzTests n)
    (i : A.Index) (x : E n) : Fin r → ℂ :=
  ∑ k, extendFrame B (L.idx k) (fun y b => larger (L.cut k) y * p k b y) i x

def assembled (B : FrameBundle A r) (p : Fin L.count → Fin r → SchwartzTests n) :
    BundleSection B where
  val i x := assemble L B p i x
  glue i j t x h := by
    unfold assemble
    rw [Matrix.mulVec_sum]
    exact Finset.sum_congr rfl (fun _ _ => extendFrame_glue _ _ _ _ _ _ _ h)

def localAssembly (B : FrameBundle A r) (p : Fin L.count → Fin r → SchwartzTests n)
    {i : A.Index} (a : Fin r) (χ : TestSpace (patch A i)) : SchwartzTests n :=
  ∑ k, ∑ b, pull (changeChart A (L.idx k) i) (frameCut B a b χ (larger (L.cut k))) (p k b)

lemma localAssembly_apply (B : FrameBundle A r) (p : Fin L.count → Fin r → SchwartzTests n)
    {i : A.Index} (a : Fin r) (χ : TestSpace (patch A i)) (x : E n) :
    localAssembly L B p a χ x = χ x * assemble L B p i x a := by
  unfold assemble localAssembly
  let ev : SchwartzTests n →+ ℂ := ⟨⟨fun ψ => ψ x,rfl⟩,fun _ _ => rfl⟩
  rw [Finset.sum_apply,Finset.mul_sum]
  refine (map_sum ev _ _).trans ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_sum]
  let j := L.idx k
  let y := transition A j i x
  by_cases hx : x ∈ overlap A j i
  · unfold extendFrame
    rw [indicator_of_mem (show (A.chart i).symm x ∈ (A.chart j).source from hx.2),
      Matrix.mulVec,dotProduct,Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    change crossCut χ (larger (L.cut k)) x * B.S i j y a b * p k b y =
      χ x * (B.S i j y a b * (larger (L.cut k) y * p k b y))
    rw [cross_apply,indicator_of_mem hx]
    change χ x * larger (L.cut k) y * _ * _ = _
    ring
  · have hz : χ x * extendFrame B (L.idx k)
        (fun z b => larger (L.cut k) z * p k b z) i x a = 0 := by
      by_cases hi : x ∈ (A.chart i).target
      · unfold extendFrame
        rw [indicator_of_notMem (show (A.chart i).symm x ∉ (A.chart j).source from
          fun h => hx ⟨hi,h⟩),Pi.zero_apply,mul_zero]
      · rw [image_eq_zero_of_notMem_tsupport (show x ∉ tsupport χ from
          fun h => hi (χ.tsupport_subset h)),zero_mul]
    rw [hz]
    refine Finset.sum_eq_zero fun b _ => ?_
    change crossCut χ (larger (L.cut k)) x * B.S i j y a b * p k b y = 0
    rw [cross_apply,indicator_of_notMem hx,zero_mul,zero_mul]

lemma assembled_smooth (B : FrameBundle A r) (p : Fin L.count → Fin r → SchwartzTests n) :
    SmoothSection (assembled L B p) := by
  intro i a
  refine ⟨fun x => assemble L B p i x a,?_,fun _ => rfl⟩
  intro x hx
  obtain ⟨χ,hχ⟩ := bump (𝕜 := ℂ) (U := patch A i) (isCompact_singleton (x := x))
    (singleton_subset_iff.mpr hx)
  apply ContDiffAt.contDiffWithinAt
  apply (localAssembly L B p a χ).smooth'.contDiffAt.congr_of_eventuallyEq
  filter_upwards [hχ x rfl] with y hy
  exact (localAssembly_apply L B p a χ y).trans (by rw [hy,one_mul]) |>.symm

def smoothTuple (s : ℝ) (p : Fin L.count → Fin r → SchwartzTests n) : Ambient L r :=
  WithLp.toLp 2 fun kb => factor n • J s (p kb.1 kb.2)

lemma reconstruct_smooth (B : FrameBundle A r) (p : Fin L.count → Fin r → SchwartzTests n)
    {i : A.Index} (a : Fin r) (χ : TestSpace (patch A i)) :
    reconstruct L s B a χ (smoothTuple L s p) = J s (localAssembly L B p a χ) := by
  unfold reconstruct localAssembly
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  change block s B a b χ (larger (L.cut k)) ((factor n)⁻¹ • factor n • J s (p k b)) = _
  rw [inv_smul_smul₀ (pos n).ne']
  exact (pull_operator _ _ _).choose_spec.1 _

lemma smoothTuple_approx (z : Ambient L r) (s : ℝ) :
    ∃ p : ℕ → Fin L.count → Fin r → SchwartzTests n,
      Tendsto (fun m => smoothTuple L s (p m)) atTop (𝓝 z) := by
  have ex (k : Fin L.count) (b : Fin r) :
      ∃ p : ℕ → SchwartzTests n, Tendsto (fun m => factor n • J s (p m)) atTop (𝓝 (z (k,b))) := by
    obtain ⟨x,hx,ht⟩ := mem_closure_iff_seq_limit.mp (denseJ s ((factor n)⁻¹ • z (k,b)))
    choose p hp using hx
    refine ⟨p,?_⟩
    have h := ht.const_smul (factor n)
    rw [smul_inv_smul₀ (pos n).ne'] at h
    exact h.congr' (Eventually.of_forall fun m => congrArg (fun t => factor n • t) (hp m).symm)
  choose p hp using ex
  refine ⟨fun m k b => p k b m,?_⟩
  have ht : Tendsto (fun m (i : Fin L.count × Fin r) => factor n • J s (p i.1 i.2 m))
      atTop (𝓝 z.ofLp) := tendsto_pi_nhds.mpr (fun i => hp i.1 i.2)
  exact ((PiLp.continuous_toLp 2 _).tendsto _).comp ht

end SmoothReconstruction

lemma raw_regular {u : ClosedSobolev B s} {w : BundleSection B} (hw : RepresentsSection w u.val)
    {i : A.Index} (a : Fin r) (χ : TestSpace (patch A i)) (f : SchwartzTests n)
    (hf : ∀ x : ↥(patch A i), f x = χ x * w.val i x a)
    (hz : ∀ x ∉ patch A i, f x = 0) :
    raw s (u.val.val i a) χ (u.property i a) = J s f := by
  suffices h : Piece s (u.val.val i a) χ (J s f) from h.raw.choose_spec
  intro φ
  rw [synthJ]
  refine Eq.trans ?_ ((localize_spec (u.val.val i a) χ).2 φ).symm
  obtain ⟨g,hg,_,he⟩ := hw i a (coefficientTestProduct ⟨φ,φ.contDiff.contDiffOn⟩ χ)
  rw [he]
  apply integral_congr_ae
  filter_upwards with x
  change f x * φ x = g x * (φ x * χ x)
  by_cases hx : x ∈ patch A i
  · rw [show f x = _ from hf ⟨x,hx⟩,show g x = _ from hg ⟨x,hx⟩]
    dsimp only
    ring
  · rw [hz x hx,image_eq_zero_of_notMem_tsupport (fun h => hx (χ.tsupport_subset h))]
    ring

def project (L : FiniteLocalization A) (s : ℝ) (B : FrameBundle A r) (z : Ambient L r) :
    Ambient L r :=
  WithLp.toLp 2 fun i => factor n • reconstruct L s B i.2 (L.cut i.1) z

omit [CompactSpace A.Base] in
lemma project_cont (L : FiniteLocalization A) (s : ℝ) (B : FrameBundle A r) :
    Continuous (project L s B) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin L.count × Fin r => Hilbert n)).comp
    (continuous_pi fun i => (reconstruct_cont L s B i.2 (L.cut i.1)).const_smul (factor n))

lemma project_coords (L : FiniteLocalization A) (u : ClosedSobolev B s) :
    project L s B (coords L u) = coords L u := by
  apply PiLp.ext
  exact fun i => congrArg (fun x : Hilbert n => factor n • x) (reconstruct_coords L u i.2 (L.cut i.1))

lemma project_smooth (L : FiniteLocalization A) (s : ℝ) (B : FrameBundle A r)
    (p : Fin L.count → Fin r → SchwartzTests n) :
    ∃ u : ClosedSobolev B s, SmoothMember u ∧ coords L u = project L s B (smoothTuple L s p) := by
  obtain ⟨u,hu⟩ := smooth_inclusion s _ (assembled_smooth L B p)
  refine ⟨u,⟨_,assembled_smooth L B p,hu⟩,PiLp.ext ?_⟩
  rintro ⟨k,a⟩
  change factor n • raw s _ (L.cut k) (u.property (L.idx k) a) =
    factor n • reconstruct L s B a (L.cut k) (smoothTuple L s p)
  rw [reconstruct_smooth]
  refine congrArg (fun x : Hilbert n => factor n • x) (raw_regular hu a _ _ ?_ ?_)
  · exact fun x => localAssembly_apply L B p a (L.cut k) x
  · intro x hx
    rw [localAssembly_apply,image_eq_zero_of_notMem_tsupport
      (fun h => hx ((L.cut k).tsupport_subset h)),zero_mul]

theorem density_conditional : Expected.density := by
  intro n r A hA B s L
  refine ⟨fun _ => smooth_inclusion s _,fun u ε hε => ?_⟩
  obtain ⟨p,hp⟩ := smoothTuple_approx L (coords L u) s
  have ht := ((project_cont L s B).tendsto _).comp hp
  rw [project_coords] at ht
  obtain ⟨m,hm⟩ := (Metric.tendsto_nhds.mp ht ε hε).exists
  obtain ⟨v,hv,he⟩ := project_smooth L s B (p m)
  refine ⟨v,hv,?_⟩
  rw [he,← dist_eq_norm,dist_comm]
  exact hm

open scoped ComplexConjugate
section Pairing
variable (L : FiniteLocalization A) (G : HermitianMetric B) (μ : PositiveDensity A)

omit [CompactSpace A.Base] in
lemma chart_smooth {w : BundleSection B} (hw : SmoothSection w) (i : A.Index) (a : Fin r) :
    ContDiffOn ℝ ∞ (fun t => chartValue w i t a) (patch A i : Set _) := by
  obtain ⟨f,hf,he⟩ := hw i a
  apply hf.congr
  intro x hx
  change x ∈ patch A i at hx
  simp [chartValue,hx,he ⟨x,hx⟩]

omit [CompactSpace A.Base] in
lemma fiber_swap (i : A.Index) (t : E n) (ht : t ∈ patch A i) (u v : Fin r → ℂ) :
    fiberPair (G.gram i t) u v = conj (fiberPair (G.gram i t) v u) := by
  simp only [fiberPair,Matrix.mulVec,dotProduct,Finset.mul_sum,map_sum,map_mul,starRingEnd_self_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [G.hermitian i t ht b a]
  ring

def metricCut {i : A.Index} (η : TestSpace (patch A i)) (a b : Fin r) :
    TestSpace (patch A i) :=
  localMul η (fun x => (μ.weight i x : ℂ) * G.gram i x a b)
    ((Complex.ofRealCLM.contDiff.comp_contDiffOn (μ.smooth i)).mul (G.smooth i a b))

def metricTuple (s : ℝ) (z : Ambient L r) : Ambient L r :=
  WithLp.toLp 2 fun p =>
    ((2 * (Real.pi : ℂ)) ^ n)⁻¹ • ((factor n)⁻¹ •
      ∑ b, reconstruct L (-s) B b (metricCut G μ (larger (L.cut p.1)) p.2 b) z)

omit [CompactSpace A.Base] in
lemma metric_cont (s : ℝ) : Continuous (metricTuple L G μ s) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin L.count × Fin r => Hilbert n)).comp
  apply continuous_pi
  intro p
  exact ((continuous_finsetSum _ fun b _ => reconstruct_cont L (-s) B b
    (metricCut G μ (larger (L.cut p.1)) p.2 b)).const_smul (factor n)⁻¹).const_smul (((2 * (Real.pi : ℂ)) ^ n)⁻¹)

lemma smooth_raw {w : BundleSection B} (hw : SmoothSection w) {u : ClosedSobolev B s}
    (hu : RepresentsSection w u.val) {i : A.Index} (a : Fin r) (χ : TestSpace (patch A i)) :
    ∃ f : SchwartzTests n, (∀ x, f x = χ x * chartValue w i x a) ∧
      raw s (u.val.val i a) χ (u.property i a) = J s f := by
  let q := localMul χ _ (chart_smooth hw i a)
  refine ⟨q.hasCompactSupport.toSchwartzMap q.contDiff,fun _ => rfl,
    raw_regular hu a χ _ ?_ ?_⟩
  · intro x
    change χ x * chartValue w i x a = _
    simp [chartValue,x.property]
  · intro x hx
    change χ x * chartValue w i x a = _
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (χ.tsupport_subset h)),zero_mul]

lemma component_pair {w v : BundleSection B} (hw : SmoothSection w) (hv : SmoothSection v)
    {u : ClosedSobolev B s} {z : ClosedSobolev B (-s)} (hu : RepresentsSection w u.val)
    (hz : RepresentsSection v z.val) {i : A.Index} (a b : Fin r)
    (χ θ : TestSpace (patch A i)) :
    let f := fun x => χ x * chartValue w i x a * conj (θ x * chartValue v i x b)
    Integrable f volume ∧
    ((2 * (Real.pi : ℂ)) ^ n)⁻¹ * inner ℂ
      (raw (-s) (z.val.val i b) θ (z.property i b))
      (raw s (u.val.val i a) χ (u.property i a)) = ∫ x, f x := by
  obtain ⟨p,hp,ep⟩ := smooth_raw hw hu a χ
  obtain ⟨q,hq,eq⟩ := smooth_raw hv hz b θ
  intro f
  have h : f = ⇑p * ⇑(conjugate q) := by
    funext x
    change _ = p x * conj (q x)
    rw [hp,hq]
  rw [h,ep,eq]
  refine ⟨(p.memLp 2 volume).integrable_mul ((conjugate q).memLp 2 volume),?_⟩
  have e := dualPair (-s) p q
  rw [neg_neg] at e
  exact e.symm


lemma normalize_inner (g h : Hilbert n) :
    inner ℂ (((2 * (Real.pi : ℂ)) ^ n)⁻¹ • ((factor n)⁻¹ • g)) (factor n • h) =
      ((2 * (Real.pi : ℂ)) ^ n)⁻¹ * inner ℂ g h := by
  have hp : (factor n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pos n).ne'
  have hs (t : ℝ) (v : Hilbert n) : t • v = (t : ℂ) • v := (IsScalarTower.algebraMap_smul ℂ t v).symm
  rw [inner_smul_left,hs,hs,inner_smul_left,inner_smul_right]
  have h2 : conj (2 : ℂ) = 2 := by rw [show (2 : ℂ) = 1 + 1 by ring,map_add,map_one]
  simp [hp,h2]

lemma metric_pair {w v : BundleSection B} (hw : SmoothSection w) (hv : SmoothSection v)
    {u : ClosedSobolev B s} {z : ClosedSobolev B (-s)} (hu : RepresentsSection w u.val)
    (hz : RepresentsSection v z.val) :
    inner ℂ (metricTuple L G μ s (coords L z)) (coords L u) = hermitianPairing L G μ w v := by
  rw [PiLp.inner_apply,Fintype.sum_prod_type]
  unfold hermitianPairing
  refine Finset.sum_congr rfl fun k _ => ?_
  let i := L.idx k
  let χ := L.cut k
  let θ := fun a b => metricCut G μ (larger χ) a b
  let f := fun a b (x : E n) => χ x * chartValue w i x a * conj (θ a b x * chartValue v i x b)
  have hf (a b) : Integrable (f a b) volume :=
    (component_pair hw hv hu hz a b χ (θ a b)).1
  calc
    _ = ∑ a, ∑ b, ∫ x, f a b x := by
      refine Finset.sum_congr rfl fun a _ => ?_
      change inner ℂ (((2 * (Real.pi : ℂ)) ^ n)⁻¹ • ((factor n)⁻¹ •
        ∑ b, reconstruct L (-s) B b (θ a b) (coords L z))) (factor n •
          raw s _ χ (u.property i a)) = _
      rw [normalize_inner,sum_inner,Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [reconstruct_coords]
      exact (component_pair hw hv hu hz a b χ (θ a b)).2
    _ = ∫ x, ∑ a, ∑ b, f a b x := by
      rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ fun b _ => hf a b)]
      exact Finset.sum_congr rfl fun a _ => (integral_finsetSum _ (fun b _ => hf a b)).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with x
      by_cases hx : x ∈ tsupport χ
      · rw [fiber_swap G i x (χ.tsupport_subset hx)]
        simp only [fiberPair,Matrix.mulVec,dotProduct,Finset.mul_sum,map_sum,map_mul,
          starRingEnd_self_apply,Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        have he : θ a b x = (μ.weight i x : ℂ) * G.gram i x a b := by
          change larger χ x * _ = _
          rw [larger_eq χ x hx,one_mul]
        unfold f
        rw [he,map_mul,map_mul,Complex.conj_ofReal]
        dsimp only [i,χ]
        ring
      · change _ = χ x * _ * _
        simp [f,image_eq_zero_of_notMem_tsupport hx]

omit [CompactSpace A.Base] in
lemma gram_unit (i : A.Index) (x : E n) (hx : x ∈ patch A i) :
    IsUnit (G.gram i x).det := by
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro u v h
  by_contra hn
  have hp := G.positive i x hx (u-v) (sub_ne_zero.mpr hn)
  simp [fiberPair,Matrix.mulVec_sub,h] at hp

lemma smooth_det {M : E n → Matrix (Fin r) (Fin r) ℂ} {S : Set (E n)}
    (h : ∀ a b, ContDiffOn ℝ ∞ (fun t => M t a b) S) :
    ContDiffOn ℝ ∞ (fun t => (M t).det) S := by
  simp_rw [Matrix.det_apply']
  exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul
    (contDiffOn_prod fun i _ => h _ _)

omit [CompactSpace A.Base] in
lemma smooth_inverse (i : A.Index) (a b : Fin r) :
    ContDiffOn ℝ ∞ (fun t => (G.gram i t)⁻¹ a b) (patch A i : Set _) := by
  simp only [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul,Matrix.adjugate_apply]
  apply ((smooth_det (G.smooth i)).inv (fun t ht => (gram_unit G i t ht).ne_zero)).mul
  apply smooth_det
  intro c d
  by_cases h : c = b
  · simp only [Matrix.updateRow_apply,h,ite_true]
    exact contDiffOn_const
  · simp only [Matrix.updateRow_apply,ite_eq_right h]
    exact G.smooth _ _ _

omit [CompactSpace A.Base] in
lemma hermitian_symm (w v : BundleSection B) :
    hermitianPairing L G μ w v = conj (hermitianPairing L G μ v w) := by
  unfold hermitianPairing
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards with t
  by_cases ht : t ∈ tsupport (L.cut k)
  · have he : conj (L.cut k t) = L.cut k t := by
      apply Complex.ext <;> simp [(L.nonneg k t).1]
    rw [map_mul,map_mul,he,Complex.conj_ofReal,fiber_swap G _ _ ((L.cut k).tsupport_subset ht)]
  · simp [image_eq_zero_of_notMem_tsupport ht]

omit [CompactSpace A.Base] in
lemma inverse_smooth (i : A.Index) (a b : Fin r) :
    ContDiffOn ℝ ∞ (fun t => (μ.weight i t : ℂ)⁻¹ * (G.gram i t)⁻¹ a b) (patch A i : Set _) :=
  (((Complex.ofRealCLM.contDiff.comp_contDiffOn (μ.smooth i)).inv
    (fun t ht => Complex.ofReal_ne_zero.mpr (μ.positive i t ht).ne'))).mul
      (smooth_inverse G i a b)

def inverseCut (k : Fin L.count) (a b : Fin r) : TestSpace (patch A (L.idx k)) :=
  localMul (L.cut k) _ (inverse_smooth G μ (L.idx k) a b)

def inverseData (p : Fin L.count → Fin r → SchwartzTests n) (k : Fin L.count) (a : Fin r) :
    SchwartzTests n :=
  ∑ b, pull (SmoothChart.refl (patch A (L.idx k))) (inverseCut L G μ k a b) (p k b)

omit [CompactSpace A.Base] in
lemma inverseData_apply (p : Fin L.count → Fin r → SchwartzTests n) (k : Fin L.count) (x : E n) :
    (fun a => larger (L.cut k) x * inverseData L G μ p k a x) =
      (L.cut k x * (μ.weight (L.idx k) x : ℂ)⁻¹) •
        (((G.gram (L.idx k) x)⁻¹).mulVec (fun b => p k b x)) := by
  funext a
  let ev : SchwartzTests n →+ ℂ := ⟨⟨fun ψ => ψ x,rfl⟩,fun _ _ => rfl⟩
  unfold inverseData
  change larger (L.cut k) x * ev _ = _
  rw [map_sum,Pi.smul_apply,smul_eq_mul,Matrix.mulVec,dotProduct,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  change larger (L.cut k) x * (L.cut k x * ((μ.weight (L.idx k) x : ℂ)⁻¹ *
    (G.gram (L.idx k) x)⁻¹ a b) * p k b x) = _
  by_cases hx : x ∈ tsupport (L.cut k)
  · rw [larger_eq _ _ hx]
    ring
  · simp [image_eq_zero_of_notMem_tsupport hx]

def localDual (w : BundleSection B) (j : A.Index) (p : Fin r → SchwartzTests n) (y : E n) :=
  ∑ a, chartValue w j y a * conj (p a y)

omit [CompactSpace A.Base] in
lemma dual_integrable {w : BundleSection B} (hw : SmoothSection w)
    (j : A.Index) (p : Fin r → SchwartzTests n) (θ : TestSpace (patch A j)) :
    Integrable (fun y => θ y * localDual w j p y) volume := by
  simp_rw [mul_comm (θ _)]
  apply test_integrable
  exact ContDiffOn.sum fun a _ => (chart_smooth hw j a).mul
    (Complex.conjCLE.contDiff.comp_contDiffOn (p a).smooth'.contDiffOn)

def extensionTerm (w : BundleSection B) (p : Fin L.count → Fin r → SchwartzTests n)
    (k : Fin L.count) (i : A.Index) (χ : TestSpace (patch A i)) (x : E n) : ℂ :=
  χ x * fiberPair (G.gram i x) (chartValue w i x)
    (extendFrame B (L.idx k) (fun y b => larger (L.cut k) y * inverseData L G μ p k b y) i x)
      * (μ.weight i x : ℂ)

omit [CompactSpace A.Base] in
lemma extension_change (w : BundleSection B) (p : Fin L.count → Fin r → SchwartzTests n)
    (k : Fin L.count) (i : A.Index) (χ : TestSpace (patch A i)) (y : E n)
    (hy : y ∈ overlap A i (L.idx k)) :
    absJacobian (transition A i (L.idx k)) y •
        extensionTerm L G μ w p k i χ (transition A i (L.idx k) y) =
      crossCut (L.cut k) χ y * localDual w (L.idx k) (p k) y := by
  let j := L.idx k
  let x := transition A i j y
  have hx : x ∈ overlap A j i := transition_mem i j hy
  have he : (A.chart i).symm x = (A.chart j).symm y := (A.chart i).left_inv hy.2
  have hw : chartValue w i x = (B.S i j y).mulVec (chartValue w j y) := by
    unfold chartValue
    rw [dite_eq_left (show x ∈ patch A i from hx.1),dite_eq_left (show y ∈ patch A j from hy.1)]
    exact w.glue i j ⟨y,hy.1⟩ ⟨x,hx.1⟩ he
  let q := fun y b => larger (L.cut k) y * inverseData L G μ p k b y
  have hq : extendFrame B j q i x = (B.S i j y).mulVec (q y) := by
    unfold extendFrame
    rw [indicator_of_mem (show (A.chart i).symm x ∈ (A.chart j).source from hx.2),he,
      (A.chart j).right_inv hy.1]
  have heq : (G.gram j y).mulVec (q y) =
      (L.cut k y * (μ.weight j y : ℂ)⁻¹) • (fun b => p k b y) := by
    rw [show q y = _ from inverseData_apply L G μ p k y,Matrix.mulVec_smul,
      Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (gram_unit G j y hy.1),Matrix.one_mulVec]
  have hf : fiberPair (G.gram j y) (chartValue w j y) (q y) =
      L.cut k y * (μ.weight j y : ℂ)⁻¹ * localDual w j (p k) y := by
    rw [fiber_swap G j y hy.1]
    unfold fiberPair localDual
    rw [heq,map_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hc : conj (L.cut k y) = L.cut k y := by
      apply Complex.ext <;> simp [(L.nonneg k y).1]
    simp only [Pi.smul_apply,smul_eq_mul,map_mul,starRingEnd_self_apply,hc,map_inv₀,
      Complex.conj_ofReal]
    ring
  unfold extensionTerm
  rw [Complex.real_smul,hw,hq,← G.glue i j y hy,hf,cross_apply,indicator_of_mem hy]
  have hμ : (μ.weight j y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (μ.positive j y hy.1).ne'
  have hm : (μ.weight j y : ℂ) = (μ.weight i x : ℂ) * absJacobian (transition A i j) y := by
    exact_mod_cast μ.glue i j y hy
  dsimp only [j,x] at *
  field_simp
  rw [hm]
  ring

omit [CompactSpace A.Base] in
lemma extension_integral {w : BundleSection B} (hw : SmoothSection w)
    (p : Fin L.count → Fin r → SchwartzTests n) (k : Fin L.count)
    (i : A.Index) (χ : TestSpace (patch A i)) :
    Integrable (extensionTerm L G μ w p k i χ) volume ∧
    ∫ x, extensionTerm L G μ w p k i χ x =
      ∫ y, crossCut (L.cut k) χ y * localDual w (L.idx k) (p k) y := by
  let j := L.idx k
  let U := domain A i j
  let V := domain A j i
  let F := changeChart A j i
  let f := extensionTerm L G μ w p k i χ
  let g := fun y => crossCut (L.cut k) χ y * localDual w j (p k) y
  have hf (x : E n) (hx : x ∉ V) : f x = 0 := by
    by_cases hi : x ∈ (A.chart i).target
    · have hj : (A.chart i).symm x ∉ (A.chart j).source := fun h => hx ⟨hi,h⟩
      unfold f extensionTerm extendFrame
      rw [indicator_of_notMem hj]
      simp [fiberPair]
    · simp [f,extensionTerm,image_eq_zero_of_notMem_tsupport
        (show x ∉ tsupport χ from fun h => hi (χ.tsupport_subset h))]
  have hg (y : E n) (hy : y ∉ U) : g y = 0 := by
    unfold g
    rw [cross_apply,indicator_of_notMem (show y ∉ overlap A i j from hy),zero_mul]
  have hint : Integrable g volume :=
    dual_integrable hw j (p k) (⟨crossCut (L.cut k) χ,(crossCut (L.cut k) χ).contDiff,
      (crossCut (L.cut k) χ).hasCompactSupport,
      (crossCut (L.cut k) χ).tsupport_subset.trans (fun _ h => h.1)⟩ : TestSpace (patch A j))
  have hi := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    U.isOpen.measurableSet (fun y hy => (F.inv_hasFDerivAt hy).hasFDerivWithinAt)
    F.symm.injOn f
  have he := integral_image_eq_integral_abs_det_fderiv_smul volume
    U.isOpen.measurableSet (fun y hy => (F.inv_hasFDerivAt hy).hasFDerivWithinAt)
    F.symm.injOn f
  rw [F.inv_image] at hi he
  constructor
  · exact (hi.mpr (hint.integrableOn.congr_fun
      (fun y hy => (extension_change L G μ w p k i χ y hy).symm)
      U.isOpen.measurableSet)).integrable_of_forall_notMem_eq_zero hf
  · exact (setIntegral_eq_integral_of_forall_compl_eq_zero (s := (V : Set _)) hf).symm.trans
      (he.trans ((setIntegral_congr_fun U.isOpen.measurableSet
        (fun y hy => extension_change L G μ w p k i χ y hy)).trans
          (setIntegral_eq_integral_of_forall_compl_eq_zero (f := g) (μ := volume) (s := (U : Set (E n))) hg)))

omit [CompactSpace A.Base] in
lemma inverse_pair {w : BundleSection B} (hw : SmoothSection w)
    (p : Fin L.count → Fin r → SchwartzTests n) :
    hermitianPairing L G μ w (assembled L B (inverseData L G μ p)) =
      ∑ k, ∫ y, L.cut k y * localDual w (L.idx k) (p k) y := by
  let f := fun l k => extensionTerm L G μ w p k (L.idx l) (L.cut l)
  have he (l k) := extension_integral L G μ hw p k (L.idx l) (L.cut l)
  calc
    _ = ∑ l, ∑ k, ∫ x, f l k x := by
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← integral_finsetSum _ (fun k _ => (he l k).1)]
      apply integral_congr_ae
      filter_upwards with x
      by_cases hx : x ∈ patch A (L.idx l)
      · unfold chartValue
        rw [dite_eq_left hx,dite_eq_left hx]
        simp only [assembled,assemble,extensionTerm,chartValue,dite_eq_left hx,fiberPair,
          Finset.sum_apply,map_sum,Finset.sum_mul,Finset.mul_sum]
        rw [Finset.sum_comm]
      · have hz : L.cut l x = 0 := image_eq_zero_of_notMem_tsupport
          (fun h => hx ((L.cut l).tsupport_subset h))
        simp [extensionTerm,hz]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      let g := fun l y => crossCut (L.cut k) (L.cut l) y * localDual w (L.idx k) (p k) y
      have hg (l) : Integrable (g l) volume :=
        dual_integrable hw _ (p k) (⟨crossCut (L.cut k) (L.cut l),
          (crossCut (L.cut k) (L.cut l)).contDiff,(crossCut (L.cut k) (L.cut l)).hasCompactSupport,
          (crossCut (L.cut k) (L.cut l)).tsupport_subset.trans (fun _ h => h.1)⟩ :
            TestSpace (patch A (L.idx k)))
      refine (Finset.sum_congr rfl fun l _ => (he l k).2).trans ?_
      change ∑ l, ∫ y, g l y = _
      rw [← integral_finsetSum _ (fun l _ => hg l)]
      apply integral_congr_ae
      filter_upwards with y
      unfold g
      rw [← Finset.sum_mul]
      congr 1
      by_cases hy : y ∈ (A.chart (L.idx k)).target
      · conv_rhs => rw [← mul_one (L.cut k y),← L.unity ((A.chart (L.idx k)).symm y),Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [cross_apply]
        by_cases ht : (A.chart (L.idx k)).symm y ∈ (A.chart (L.idx l)).source
        · rw [indicator_of_mem (show y ∈ overlap A (L.idx l) (L.idx k) from ⟨hy,ht⟩),
            indicator_of_mem ht]
          rfl
        · rw [indicator_of_notMem (show y ∉ overlap A (L.idx l) (L.idx k) from fun h => ht h.2),
            indicator_of_notMem ht,mul_zero]
      · have hz : L.cut k y = 0 := image_eq_zero_of_notMem_tsupport
          (fun h => hy ((L.cut k).tsupport_subset h))
        simp [cross_apply,indicator,hz]

def testTuple (s : ℝ) (p : Fin L.count → Fin r → SchwartzTests n) : Ambient L r :=
  WithLp.toLp 2 fun i => ((2 * (Real.pi : ℂ)) ^ n)⁻¹ • ((factor n)⁻¹ • J s (p i.1 i.2))

lemma inverse_test {w : BundleSection B} (hw : SmoothSection w)
    {u : ClosedSobolev B s} (hu : RepresentsSection w u.val)
    (p : Fin L.count → Fin r → SchwartzTests n) :
    hermitianPairing L G μ w (assembled L B (inverseData L G μ p)) =
      inner ℂ (testTuple L (-s) p) (coords L u) := by
  rw [inverse_pair L G μ hw,PiLp.inner_apply,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold localDual
  simp_rw [Finset.mul_sum]
  have h (a : Fin r) : Integrable (fun y => L.cut k y *
      (chartValue w (L.idx k) y a * conj (p k a y))) volume := by
    simp_rw [mul_comm (L.cut k _)]
    exact test_integrable ((chart_smooth hw _ a).mul
      (Complex.conjCLE.contDiff.comp_contDiffOn (p k a).smooth'.contDiffOn)) _
  rw [integral_finsetSum _ (fun a _ => h a)]
  refine Finset.sum_congr rfl fun a _ => ?_
  obtain ⟨f,hf,he⟩ := smooth_raw hw hu a (L.cut k)
  change _ = inner ℂ (((2 * (Real.pi : ℂ)) ^ n)⁻¹ • ((factor n)⁻¹ • J (-s) (p k a)))
    (factor n • raw s _ (L.cut k) (u.property (L.idx k) a))
  rw [normalize_inner,he]
  have hp := dualPair (-s) f (p k a)
  rw [neg_neg] at hp
  refine Eq.trans ?_ hp
  apply integral_congr_ae
  filter_upwards with y
  rw [hf,mul_assoc]
  rfl

omit [CompactSpace A.Base] in
lemma testTuple_dense (s : ℝ) : DenseRange (testTuple L (r := r) s) := by
  intro z
  have ex (k : Fin L.count) (b : Fin r) :
      ∃ p : ℕ → SchwartzTests n,
        Tendsto (fun m => ((2 * (Real.pi : ℂ)) ^ n)⁻¹ • ((factor n)⁻¹ • J s (p m)))
          atTop (𝓝 (z (k,b))) := by
    let c := (2 * (Real.pi : ℂ)) ^ n
    have hc : c ≠ 0 := by unfold c; exact pow_ne_zero _ (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
    obtain ⟨x,hx,ht⟩ := mem_closure_iff_seq_limit.mp (denseJ s (factor n • c • z (k,b)))
    choose p hp using hx
    refine ⟨p,?_⟩
    have h := (ht.const_smul (factor n)⁻¹).const_smul c⁻¹
    rw [inv_smul_smul₀ (pos n).ne',inv_smul_smul₀ hc] at h
    exact h.congr' (Eventually.of_forall fun m => by rw [← hp m])
  choose p hp using ex
  let q := fun m k b => p k b m
  have ht : Tendsto (fun m => (testTuple L s (q m)).ofLp) atTop (𝓝 z.ofLp) :=
    tendsto_pi_nhds.mpr fun i => hp i.1 i.2
  exact mem_closure_iff_seq_limit.mpr ⟨fun m => testTuple L s (q m),fun m => ⟨_,rfl⟩,
    ((PiLp.continuous_toLp 2 _).tendsto _).comp ht⟩

def solve (s : ℝ) (z : Ambient L r) : Ambient L r :=
  project L s B (WithLp.toLp 2 fun i => factor n • ∑ b,
    (pull_operator (SmoothChart.refl _) (inverseCut L G μ i.1 i.2 b) s).choose
      (factor n • ((2 * (Real.pi : ℂ)) ^ n) • z (i.1,b)))

omit [CompactSpace A.Base] in
lemma solve_cont (s : ℝ) : Continuous (solve L G μ s) := by
  apply (project_cont L s B).comp
  apply (PiLp.continuous_toLp 2 (fun _ : Fin L.count × Fin r => Hilbert n)).comp
  apply continuous_pi
  intro i
  exact (continuous_finsetSum _ fun b _ =>
    (pull_operator (SmoothChart.refl _) (inverseCut L G μ i.1 i.2 b) s).choose.continuous.comp
      (((PiLp.continuous_apply 2 (fun _ : Fin L.count × Fin r => Hilbert n) (i.1,b)).const_smul
        ((2 * (Real.pi : ℂ)) ^ n)).const_smul (factor n))).const_smul (factor n)

omit [CompactSpace A.Base] in
lemma solve_test (s : ℝ) (p : Fin L.count → Fin r → SchwartzTests n) :
    solve L G μ s (testTuple L s p) =
      project L s B (smoothTuple L s (inverseData L G μ p)) := by
  have hc : (2 * (Real.pi : ℂ)) ^ n ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
  unfold solve
  apply congrArg (project L s B)
  apply PiLp.ext
  rintro ⟨k,a⟩
  apply congrArg (fun x : Hilbert n => factor n • x)
  change ∑ b, (pull_operator (SmoothChart.refl _) (inverseCut L G μ k a b) s).choose
    (factor n • ((2 * (Real.pi : ℂ)) ^ n) • (((2 * (Real.pi : ℂ)) ^ n)⁻¹ •
      ((factor n)⁻¹ • J s (p k b)))) = J s (inverseData L G μ p k a)
  unfold inverseData
  rw [map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [smul_inv_smul₀ hc,smul_inv_smul₀ (pos n).ne']
  exact (pull_operator _ _ _).choose_spec.1 _

lemma range_closed (B : FrameBundle A r) (s : ℝ) :
    IsClosed (coordinateRange L B s : Set (Ambient L r)) := by
  obtain ⟨V,hV,e⟩ := (complete_conditional B s L).2
  rw [e] at hV
  exact hV

lemma solve_mem (s : ℝ) (z : Ambient L r) :
    solve L G μ s z ∈ coordinateRange L B s := by
  obtain ⟨x,hx,ht⟩ := mem_closure_iff_seq_limit.mp (testTuple_dense L s z)
  apply (range_closed L B s).mem_of_tendsto (((solve_cont L G μ s).tendsto z).comp ht)
  refine Eventually.of_forall fun m => ?_
  obtain ⟨p,hp⟩ := hx m
  rw [Function.comp_apply,← hp,solve_test]
  obtain ⟨u,_,hu⟩ := project_smooth L s B (inverseData L G μ p)
  exact ⟨u,hu⟩

lemma smooth_ext (s : ℝ) (B : FrameBundle A r) (f g : Ambient L r → ℂ)
    (hf : Continuous f) (hg : Continuous g)
    (h : ∀ u : ClosedSobolev B s, SmoothMember u → f (coords L u) = g (coords L u))
    (z : Ambient L r) (hz : z ∈ coordinateRange L B s) : f z = g z := by
  obtain ⟨u,rfl⟩ := hz
  obtain ⟨p,hp⟩ := smoothTuple_approx L (coords L u) s
  have ht := ((project_cont L s B).tendsto _).comp hp
  rw [project_coords] at ht
  apply tendsto_nhds_unique ((hf.tendsto _).comp ht)
  refine ((hg.tendsto _).comp ht).congr' (Eventually.of_forall fun m => ?_)
  obtain ⟨v,hv,he⟩ := project_smooth L s B (p m)
  simp only [Function.comp_apply,← he,(h v hv)]

lemma metric_solve (s : ℝ) (z x : Ambient L r) (hx : x ∈ coordinateRange L B s) :
    inner ℂ (metricTuple L G μ s (solve L G μ (-s) z)) x = inner ℂ z x := by
  let f := fun y => inner ℂ (metricTuple L G μ s (solve L G μ (-s) y)) x
  let g := fun y : Ambient L r => inner ℂ y x
  have hf : Continuous f :=
    ((metric_cont L G μ s).comp (solve_cont L G μ (-s))).inner continuous_const
  have hg : Continuous g := continuous_id.inner continuous_const
  apply congrFun ((testTuple_dense L (-s)).equalizer hf hg ?_) z
  funext p
  refine smooth_ext L s B (fun y => inner ℂ (metricTuple L G μ s
    (solve L G μ (-s) (testTuple L (-s) p))) y)
    (fun y => inner ℂ (testTuple L (-s) p) y)
    (continuous_const.inner continuous_id) (continuous_const.inner continuous_id) ?_ x hx
  rintro u ⟨w,hw,hu⟩
  let q := inverseData L G μ p
  obtain ⟨v,hv⟩ := smooth_inclusion (-s) _ (assembled_smooth L B q)
  have he : coords L v = project L (-s) B (smoothTuple L (-s) q) := by
    apply PiLp.ext
    rintro ⟨k,a⟩
    change factor n • raw (-s) _ (L.cut k) (v.property (L.idx k) a) =
      factor n • reconstruct L (-s) B a (L.cut k) (smoothTuple L (-s) q)
    rw [reconstruct_smooth]
    refine congrArg (fun t : Hilbert n => factor n • t) (raw_regular hv a _ _ ?_ ?_)
    · exact fun y => localAssembly_apply L B q a (L.cut k) y
    · intro y hy
      rw [localAssembly_apply,image_eq_zero_of_notMem_tsupport
        (fun h => hy ((L.cut k).tsupport_subset h)),zero_mul]
  rw [solve_test,← he,metric_pair L G μ hw (assembled_smooth L B q) hu hv]
  exact inverse_test L G μ hw hu p

lemma metric_pair_neg {w v : BundleSection B} (hw : SmoothSection w) (hv : SmoothSection v)
    {u : ClosedSobolev B s} {z : ClosedSobolev B (-s)} (hu : RepresentsSection w u.val)
    (hz : RepresentsSection v z.val) :
    inner ℂ (metricTuple L G μ (-s) (coords L u)) (coords L z) = hermitianPairing L G μ v w := by
  have aux (t : ℝ) (e : s = -t) (z' : ClosedSobolev B t) (hz' : RepresentsSection v z'.val) :
      inner ℂ (metricTuple L G μ t (coords L u)) (coords L z') = hermitianPairing L G μ v w := by
    subst s
    exact metric_pair L G μ hv hw hz' hu
  exact aux (-s) (neg_neg s).symm z hz

lemma metric_swap (s : ℝ) (z x : Ambient L r)
    (hz : z ∈ coordinateRange L B (-s)) (hx : x ∈ coordinateRange L B s) :
    inner ℂ (metricTuple L G μ s z) x = inner ℂ z (metricTuple L G μ (-s) x) := by
  refine smooth_ext L s B (fun y => inner ℂ (metricTuple L G μ s z) y)
    (fun y => inner ℂ z (metricTuple L G μ (-s) y))
    (continuous_const.inner continuous_id) (continuous_const.inner (metric_cont L G μ (-s))) ?_ x hx
  rintro u ⟨w,hw,hu⟩
  refine smooth_ext L (-s) B (fun y => inner ℂ (metricTuple L G μ s y) (coords L u))
    (fun y => inner ℂ y (metricTuple L G μ (-s) (coords L u)))
    ((metric_cont L G μ s).inner continuous_const) (continuous_id.inner continuous_const) ?_ z hz
  rintro t ⟨v,hv,ht⟩
  rw [metric_pair L G μ hw hv hu ht,hermitian_symm L G μ w v,
    ← metric_pair_neg L G μ hw hv hu ht,inner_conj_symm]

end Pairing

/-- Riesz representative on the closed coordinate range. Surjectivity follows
by synthesis of the inverse metric tuple. The opposite-order synthesis and
Hermitian symmetry separate points. -/
lemma riesz (L : FiniteLocalization A) (G : HermitianMetric B) (μ : PositiveDensity A)
    (s : ℝ) :
    ∃ D : coordinateRange L B (-s) ≃L[ℂ] coordinateRange L B s,
      ∀ v x, inner ℂ (D v) x = inner ℂ (metricTuple L G μ s v.val) x.val := by
  let V := coordinateRange L B s
  let W := coordinateRange L B (-s)
  let : IsClosed (V : Set (Ambient L r)) := range_closed L B s
  let : IsClosed (W : Set (Ambient L r)) := range_closed L B (-s)
  let : CompleteSpace V := IsClosed.completeSpace_coe
  let : CompleteSpace W := IsClosed.completeSpace_coe
  let d := fun v : W => V.orthogonalProjectionOnto (metricTuple L G μ s v.val)
  have hd (v : W) (x : V) : inner ℂ (d v) x = inner ℂ (metricTuple L G μ s v.val) x.val :=
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right x _
  have he (v : W) (x : V) : inner ℂ (d v) x = inner ℂ v.val (metricTuple L G μ (-s) x.val) :=
    (hd v x).trans (metric_swap L G μ s _ _ v.property x.property)
  let T : W →L[ℂ] V :=
    { toFun := d
      map_add' := by
        intro v w
        apply ext_inner_right ℂ
        intro x
        rw [inner_add_left,he,he,he,Submodule.coe_add,inner_add_left]
      map_smul' := by
        intro c v
        apply ext_inner_right ℂ
        intro x
        rw [inner_smul_left,he,he,Submodule.coe_smul_of_tower,inner_smul_left]
        rfl
      cont := V.orthogonalProjectionOnto.continuous.comp
        ((metric_cont L G μ s).comp continuous_subtype_val) }
  have hi : Function.Injective T := by
    intro v w hvw
    apply ext_inner_right ℂ
    intro y
    have hm : solve L G μ s y.val ∈ V := solve_mem L G μ s y.val
    let x : V := ⟨_,hm⟩
    have ht (t : W) : inner ℂ (T t) x = inner ℂ t y := by
      have hh := metric_solve L G μ (-s) y.val t.val t.property
      rw [neg_neg] at hh
      exact (he t x).trans (by
        rw [← inner_conj_symm,← inner_conj_symm t y]
        exact congrArg (starRingEnd ℂ) hh)
    rw [← ht,← ht,hvw]
  have hs : Function.Surjective T := by
    intro y
    refine ⟨⟨_,solve_mem L G μ (-s) y.val⟩,ext_inner_right ℂ fun x => ?_⟩
    exact (hd _ x).trans (metric_solve L G μ s y.val x.val x.property)
  exact ⟨ContinuousLinearEquiv.ofBijective T (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr hs),hd⟩

theorem duality_conditional : Expected.duality := by
  intro n r A hA B G μ s L
  obtain ⟨D,hD⟩ := riesz L G μ s
  let e : ClosedSobolev B (-s) ≃ coordinateRange L B (-s) :=
    Equiv.ofInjective _ (coords_injective L)
  let E := e.trans D.toEquiv
  refine ⟨E,?_,?_,?_⟩
  · let a := ‖D.toContinuousLinearMap‖
    let b := ‖D.symm.toContinuousLinearMap‖
    have ha : 0 ≤ a := norm_nonneg D.toContinuousLinearMap
    have hb : 0 ≤ b := norm_nonneg D.symm.toContinuousLinearMap
    refine ⟨a+b+1,by positivity,fun v => ?_⟩
    rw [← norm_conditional L v]
    change ‖D (e v)‖ ≤ (a+b+1) * ‖e v‖ ∧ ‖e v‖ ≤ (a+b+1) * ‖D (e v)‖
    constructor
    · exact (D.toContinuousLinearMap.le_opNorm (e v)).trans
        (mul_le_mul_of_nonneg_right (show a ≤ a+b+1 by linarith) (norm_nonneg _))
    · have h : ‖D.symm (D (e v))‖ ≤ b * ‖D (e v)‖ :=
        D.symm.toContinuousLinearMap.le_opNorm _
      rw [D.symm_apply_apply] at h
      exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  · intro v w z c h
    have he : e z = e v + c • e w := Subtype.ext h
    change (D (e z)).val = (D (e v)).val + c • (D (e w)).val
    rw [he,map_add,map_smul]
    rfl
  · intro u v f g hf hg hu hv
    let x : coordinateRange L B s := ⟨coords L u,u,rfl⟩
    exact (hD (e v) x).trans (metric_pair L G μ hf hg hu hv)

end JointExpansions.AN19.ClosedDuality

theorem _root_.«JointExpansions».«AN19».«ClosedDuality».«complete» : _root_.«JointExpansions».«AN19».«ClosedDuality».«Expected».«complete» :=
  @_root_.«JointExpansions».«AN19».«ClosedDuality».«complete_conditional»
theorem _root_.«JointExpansions».«AN19».«ClosedDuality».«density» : _root_.«JointExpansions».«AN19».«ClosedDuality».«Expected».«density» :=
  @_root_.«JointExpansions».«AN19».«ClosedDuality».«density_conditional»
theorem _root_.«JointExpansions».«AN19».«ClosedDuality».«duality» : _root_.«JointExpansions».«AN19».«ClosedDuality».«Expected».«duality» :=
  @_root_.«JointExpansions».«AN19».«ClosedDuality».«duality_conditional»
theorem _root_.«JointExpansions».«AN19».«ClosedDuality».«localization» : _root_.«JointExpansions».«AN19».«ClosedDuality».«Expected».«localization» :=
  @_root_.«JointExpansions».«AN19».«ClosedDuality».«localization_conditional»
theorem _root_.«JointExpansions».«AN19».«ClosedDuality».«norm» : _root_.«JointExpansions».«AN19».«ClosedDuality».«Expected».«norm» :=
  @_root_.«JointExpansions».«AN19».«ClosedDuality».«norm_conditional»
