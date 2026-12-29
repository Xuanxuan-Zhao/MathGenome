import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.C05_06
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.BolkerDiagonalPsi
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.BolkerPrincipalDensity
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.BolkerFiberAtlas
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.FioLimits
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.MatchingPhase
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PrincipalStationary
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C03_01
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.BolkerDiagonalPsi
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.BolkerFiberAtlas
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.BolkerPrincipalDensity
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C05_05
/-!
# The localized Bolker normal operator

The adjoint phase has both the swap and the sign change. We sum the
kernels for all ordered pairs of phases before applying diagonal reduction.

For a supported match, the two critical sheets map locally onto the same
embedded relation. The fiber atlas gives object and fiber coordinates there.
We lift these coordinates back to both sheets and show that the resulting
matches exhaust the linearized equations. The open cone used in composition
contains every supported match.

`normal_conditional` takes the four pending results as explicit parameters.
-/

noncomputable section
open TopologicalSpace Filter Topology MeasureTheory
open scoped ContDiff Real
namespace JointExpansions.AN19.Bolker
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000
variable {l n r : ℕ} {X : Opens (E n)} {Y : Opens (E l)}
  {F : Family Y X r} {C : Set (Rel l n)} {z : E n × E n}

namespace Piece
variable {P : Piece l n} (h : Valid F P z C)
include h

lemma value_nonneg (t) (ht : t ∈ P.U) : 0 ≤ P.value t := by
  unfold value
  have := h.nonneg t
  have := h.positive t ht
  positivity

lemma value_continuous : Continuous P.value := by
  apply continuous_iff_continuousAt.mpr
  intro t
  by_cases ht : t ∈ tsupport P.weight
  · have ho := h.op.mem_nhds (h.inside ht)
    exact (h.smooth.continuous.continuousAt.mul
      (continuousAt_const.mul (h.density.continuousOn.continuousAt ho))).mul
        (((h.symbol.continuousOn.continuousAt ho).norm).pow 2)
  · apply (continuousAt_const (y := (0 : ℝ))).congr
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp ht] with u hu
    simp [value, show P.weight u = 0 from hu]

lemma contribution_pos (c : Rel l n) (hs : 0 < P.share z c)
    (a : ℂ) (A : SplitBase l n) (ha : Total F A c a) (hne : a ≠ 0) :
    0 < ∫ t in P.U, P.value t := by
  classical
  unfold share at hs
  split at hs
  case isFalse => exact False.elim (lt_irrefl _ hs)
  case isTrue ht =>
    have hne' := h.compatible _ ht.1 A a (ht.2.symm ▸ ha) hne
    have hp : 0 < P.value (P.inv c) := by
      have := h.positive _ ht.1
      unfold value
      positivity
    have hc := value_continuous h
    have hk : HasCompactSupport P.value := by
      refine IsCompact.of_isClosed_subset h.supp (isClosed_tsupport _) (closure_mono ?_)
      intro t ht
      simp only [Function.mem_support] at ht ⊢
      exact fun he => ht (by simp [value, he])
    apply (setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_mem h.op.measurableSet).mono fun t ht => value_nonneg h t ht)
      (hc.integrable_of_hasCompactSupport hk).integrableOn).2
    exact ((hc.isOpen_support).inter h.op).measure_pos volume
      ⟨_,hp.ne',ht.1⟩
end Piece

/-- Some chart has positive weight at the visible point. Positivity of
the integral on its open neighborhood also applies in dimension zero. -/
theorem fiber_pos {v : ℝ} (hv : FiberIntegral F C z v) (hz : Visible F z) : 0 < v := by
  obtain ⟨d,P,hP,hpart,rfl⟩ := hv
  obtain ⟨c,hc,he,A,a,ha,hne⟩ := hz
  have hsum := hpart c hc he
  have hex : ∃ j, 0 < (P j).share z c := by
    by_contra! h
    have := Finset.sum_nonpos (s := Finset.univ) (fun j _ => h j)
    linarith
  obtain ⟨j,hj⟩ := hex
  exact Finset.sum_pos' (fun i _ => setIntegral_nonneg (hP i).op.measurableSet
    (Piece.value_nonneg (hP i))) ⟨j, Finset.mem_univ _, Piece.contribution_pos (hP j) c hj a A ha hne⟩

theorem elliptic_of_positive
    {K : AN19.Kernel X} {μ v : ℝ} (hξ : z.2 ≠ 0)
    (hs : Change.PrincipalAt K μ z.1 z.2 v) (hv : 0 < v) :
    KernelEllipticAt μ K z := by
  obtain ⟨U,a,b,hx,ha,hb,he⟩ := hs
  refine ⟨U,a,ha,(Conic.scalarPrincipal hb z hx hξ).mpr ?_⟩
  exact he ▸ (Complex.ofReal_ne_zero.mpr hv.ne')

open FioLimits KernelPairing

def conjugate : TestSpace X →L[ℝ] TestSpace X :=
  TestFunction.postcompCLM Complex.conjCLE.toContinuousLinearMap

lemma conj_eval (v : TestSpace X) (x : E n) : conjugate v x = star (v x) := rfl

lemma conjugate_smul (v : TestSpace X) (a : ℂ) :
    conjugate (a • v) = star a • conjugate v := by
  apply TestFunction.ext
  intro x
  change star (a * v x) = star a * star (v x)
  rw [star_mul, mul_comm]

lemma conj_twice (v : TestSpace X) : conjugate (conjugate v) = v :=
  TestFunction.ext fun x => star_star (v x)

def conjugated (T : FioLimits.Op Y X) : FioLimits.Op Y X where
  toFun v := conjugate (T (conjugate v))
  map_add' := by intros; simp
  map_smul' := by intros; simp [conjugate_smul]

theorem family_action (F : Family Y X r) :
    ∃ T : FioLimits.Op Y X, ∀ f u, pair f (T u) = ∑ j, phaseAction (F.P j).K u f := by
  have h : ∀ j, ∃ T : FioLimits.Op Y X, ∀ f u, pair f (T u) = phaseAction (F.P j).K u f := by
    intro j
    obtain ⟨T,R,ht⟩ := limits.1 (F.P j)
    obtain ⟨χ,hχ⟩ := KernelLimit.exists_cutoff (F.N j)
    obtain ⟨S,D,hS⟩ := ht χ hχ
    exact ⟨T,hS.action⟩
  choose T hT using h
  refine ⟨∑ j, T j, fun f u => ?_⟩
  rw [LinearMap.sum_apply]
  have ev (x : E l) : (∑ j, T j u) x = ∑ j, T j u x := by
    let L : TestSpace Y →+ ℂ := ⟨⟨fun v => v x, rfl⟩,fun _ _ => rfl⟩
    exact map_sum L _ _
  simp_rw [← hT, pair, ev, Finset.mul_sum]
  exact integral_finsetSum _ fun j _ =>
    (f.contDiff.continuous.mul (T j u).contDiff.continuous).integrable_of_hasCompactSupport
      f.hasCompactSupport.mul_right

theorem normal_exists (F : Family Y X r) : ∃ K, Normal F K := by
  obtain ⟨T,hT⟩ := family_action F
  let L := ∑ j, (F.P j).K
  let B := (kernelForm L).comp (conjugated T)
  have act (w u : TestSpace X) : B w u = pair (conjugated T w) (T u) := by
    change L (productTest _ _) = _
    rw [hT]
    exact sum_apply _ _ _
  have symm (w u : TestSpace X) : B w u = star (B (conjugate u) (conjugate w)) := by
    rw [act,act]
    change (∫ y, star (T (conjugate w) y) * T u y) =
      star (∫ y, star (T (conjugate (conjugate u)) y) * T (conjugate w) y)
    rw [conj_twice]
    change _ = starRingEnd ℂ (∫ y, star (T u y) * T (conjugate w) y)
    rw [← integral_conj]
    simp [mul_comm]
  have sep : Separate B := by
    have h (v) : Continuous (B v) := (kernelSeparate L).2 _
    refine ⟨fun u => ?_,h⟩
    simp_rw [show (fun w => B w u) = (fun w => star (B (conjugate u) (conjugate w))) from
      funext (fun w => symm w u)]
    exact ((h _).comp conjugate.continuous).star
  obtain ⟨K,hK,_⟩ := (rectangleForms n n X X B).mp sep
  refine ⟨K,T,fun u => ⟨fun f => hT f u,fun v w hw => ?_⟩⟩
  have he : w = conjugate v := TestFunction.ext hw
  subst w
  change K (productTest _ _) = _
  rw [← hK,act]
  change (∫ y, star (T (conjugate (conjugate v)) y) * T u y) = _
  rw [conj_twice]

theorem normal_unique {K L : AN19.Kernel X} (hk : Normal F K) (hl : Normal F L) : K = L := by
  obtain ⟨T,ht⟩ := hk
  obtain ⟨R,hr⟩ := hl
  have e : T = R := LinearMap.ext fun u =>
    pair_ext fun f => ((ht u).1 f).trans ((hr u).1 f).symm
  subst R
  apply rectangle_ext K L
  intro w u
  have he : ∀ x, w x = star (conjugate w x) := fun x => (star_star (w x)).symm
  exact ((ht u).2 _ w he).trans ((hr u).2 _ w he).symm

theorem result_of_integral
    {K : AN19.Kernel X} {m : ℝ} (hn : Normal F K)
    (hpsi : IsClassicalPsi (2*m + ((l : ℝ)-n)/2) K)
    (hs : ∀ z : E n × E n, z.1 ∈ X → z.2 ≠ 0 →
      ∃ v : ℝ, FiberIntegral F C z v ∧
        Change.PrincipalAt K (2*m + ((l : ℝ)-n)/2) z.1 z.2 v) :
    Result F C m K := by
  refine ⟨hn,hpsi,fun z hx hξ => ?_⟩
  obtain ⟨v,hv,hp⟩ := hs z hx hξ
  refine ⟨v,hv,hp,fun hz => ?_⟩
  have ht := fiber_pos hv hz
  exact ⟨ht, elliptic_of_positive hξ hp ht⟩

open Conversion AN15 Module
variable {N : ℕ}

namespace Adjoint

abbrev flipBase (n l : ℕ) := ContinuousLinearEquiv.prodComm ℝ (E n) (E l)
abbrev flipPoint (n l N : ℕ) :=
  (flipBase n l).prodCongr (ContinuousLinearEquiv.refl ℝ (E N))

def amp (a : Space l n N → ℂ) := Complex.conjCLE ∘ (a ∘ flipPoint n l N)
def phase (φ : Space l n N → ℝ) := -(φ ∘ flipPoint n l N)

lemma partials_amp (a : Space l n N → ℂ) (ds : List (Space n l N)) :
    partials ds (amp a) = amp (partials (ds.map (flipPoint n l N)) a) := by
  induction ds with
  | nil => rfl
  | cons v ds ih =>
    funext x
    change fderiv ℝ (partials ds (amp a)) x v = _
    rw [ih]
    unfold amp
    rw [ContinuousLinearEquiv.comp_fderiv, ContinuousLinearEquiv.comp_right_fderiv]
    rfl

variable {a : Space l n N → ℂ} {Ω : Set (Space l n N)} {m : ℝ}

lemma bounds (h : phaseBounds Ω m a) : phaseBounds (flipPoint n l N ⁻¹' Ω) m (amp a) := by
  intro v w
  obtain ⟨C,hC,hb⟩ := h (v.map (flipBase n l)) w
  refine ⟨C,hC,fun q hq => ?_⟩
  rw [partials_amp, List.map_append, List.map_map, List.map_map]
  have hh := hb (flipPoint n l N q) hq
  rw [List.map_map] at hh
  change ‖star (_ : ℂ)‖ ≤ _
  rw [norm_star]
  exact hh

lemma cone (h : PhaseCone Ω) : PhaseCone (flipPoint n l N ⁻¹' Ω) :=
  ⟨h.1.preimage (flipPoint n l N).continuous, fun q hq => h.2 (flipPoint n l N q) hq⟩

lemma essential {q : Space n l N} (h : q ∈ phaseEssentialSupport (amp a)) :
    flipPoint n l N q ∈ phaseEssentialSupport a := by
  refine ⟨h.1,?_⟩
  rintro ⟨V,hV,hq,hb⟩
  exact h.2 ⟨_,cone hV,hq,fun s => bounds (hb s)⟩

lemma symbol {S : Set (E l × E n)} (h : phaseSymbol S m a) :
    phaseSymbol (flipBase n l ⁻¹' S) m (amp a) := by
  refine ⟨Complex.conjCLE.contDiff.comp_contDiffOn
    (h.1.comp (flipPoint n l N).contDiff.contDiffOn (fun _ h => h)),?_⟩
  intro K hK hk
  have b := bounds (h.2 (flipBase n l '' K) (Set.image_subset_iff.mpr hK)
    (hk.image (flipBase n l).continuous))
  intro v w
  obtain ⟨C,hC,hh⟩ := b v w
  exact ⟨C,hC,fun q hq => hh q ⟨⟨q.1,hq.1,rfl⟩,Set.mem_univ _⟩⟩

lemma classicalAmp {S : Set (E l × E n)} (h : classicalPhaseAmplitude S m a) :
    classicalPhaseAmplitude (flipBase n l ⁻¹' S) m (amp a) := by
  obtain ⟨ha,χ,b,hχ,hb,hr⟩ := h
  refine ⟨symbol ha,Complex.conjCLE ∘ χ,fun j => amp (b j),?_,?_,?_⟩
  · obtain ⟨h1,h2,R,hR⟩ := hχ
    refine ⟨Complex.conjCLE.contDiff.comp h1,?_,R,fun ξ hξ => ?_⟩
    · filter_upwards [h2] with ξ he
      simp [he]
    · simp [hR ξ hξ]
  · intro j
    refine ⟨Complex.conjCLE.contDiff.comp_contDiffOn
      ((hb j).1.comp (flipPoint n l N).contDiff.contDiffOn fun _ h => h),?_⟩
    intro x hx t ht R hR
    change Complex.conjCLE (b j (flipBase n l x,R • t)) = _
    rw [(hb j).2 _ hx _ ht _ hR, map_smul]
    rfl
  · intro k hk
    convert symbol (hr k hk) using 1
    funext q
    simp [amp, map_sum, flipPoint]

variable {φ : Space l n N → ℝ}

lemma phase_partial (j : Fin N) :
    phasePartial (phase φ) j = -(phasePartial φ j ∘ flipPoint n l N) := by
  funext q
  unfold phasePartial phase
  rw [fderiv_neg, ContinuousLinearEquiv.comp_right_fderiv]
  rfl

lemma critical {q : Space n l N}
    (hq : q ∈ criticalSet (flipPoint n l N ⁻¹' Ω) (phase φ)) :
    flipPoint n l N q ∈ criticalSet Ω φ := by
  refine ⟨hq.1,fun j => ?_⟩
  have he := hq.2 j
  rw [phase_partial, Pi.neg_apply, neg_eq_zero] at he
  exact he

lemma regular (h : NondegeneratePhase Ω φ) :
    NondegeneratePhase (flipPoint n l N ⁻¹' Ω) (phase φ) := by
  refine ⟨⟨cone h.1.1,(h.1.2.1.comp (flipPoint n l N).contDiff.contDiffOn
    (fun _ hx => hx)).neg,?_⟩,?_⟩
  · intro q hq R hR
    change -φ ((flipPoint n l N q).1,R • q.2) = R * -φ (flipPoint n l N q)
    rw [show φ ((flipPoint n l N q).1,R • q.2) = _ from h.1.2.2 _ hq R hR, mul_neg]
  intro q hq
  obtain ⟨hi,hn⟩ := h.2 _ (critical hq)
  constructor
  · apply Fintype.linearIndependent_iff.mpr
    intro c hc
    apply Fintype.linearIndependent_iff.mp hi c
    apply ContinuousLinearMap.ext
    intro z
    obtain ⟨u,rfl⟩ := (flipPoint n l N).surjective z
    have he := DFunLike.congr_fun hc u
    simp only [sum_apply, smul_apply, phase_partial, fderiv_neg,
      ContinuousLinearEquiv.comp_right_fderiv, neg_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, smul_neg,
      Finset.sum_neg_distrib, zero_apply, neg_eq_zero] at he
    rw [sum_apply]
    exact he
  · intro hz
    apply hn
    apply ContinuousLinearMap.ext
    intro z
    obtain ⟨u,rfl⟩ := (flipBase n l).surjective z
    change fderiv ℝ (-((fun z => φ (z,q.2)) ∘ flipBase n l)) q.1 = 0 at hz
    rw [fderiv_neg, ContinuousLinearEquiv.comp_right_fderiv, neg_eq_zero] at hz
    exact DFunLike.congr_fun hz u

lemma support : tsupport (amp a) ⊆ flipPoint n l N ⁻¹' tsupport a := by
  apply closure_minimal _ ((isClosed_tsupport a).preimage (flipPoint n l N).continuous)
  intro q hq
  apply subset_tsupport
  exact fun he => hq (by unfold amp; rw [Function.comp_apply,Function.comp_apply,he,map_zero])

lemma angular (h : angularLocalization Ω a) :
    angularLocalization (flipPoint n l N ⁻¹' Ω) (amp a) := by
  obtain ⟨K,hK,hs,hh⟩ := h
  exact ⟨flipPoint n l N ⁻¹' K, (flipPoint n l N).toHomeomorph.isCompact_preimage.mpr hK,
    Set.preimage_mono hs,fun q hq hn => hh _ (support hq) hn⟩

def swapTest : RectangleTest X Y →L[ℂ] RectangleTest Y X :=
  JointAnalysis.AN07.pullTest ℂ (flipBase l n) (fun _ h => ⟨h.2,h.1⟩)

def adjTest : RectangleTest X Y →L[ℝ] RectangleTest Y X :=
  (TestFunction.postcompCLM Complex.conjCLE.toContinuousLinearMap).comp
    (swapTest.restrictScalars ℝ)

def kernel (K : RectangleTest Y X →L[ℂ] ℂ) : RectangleTest X Y →L[ℂ] ℂ where
  toFun v := star (K (adjTest v))
  map_add' := by intros; simp
  map_smul' := by
    intro c v
    have he : adjTest (c • v) = star c • adjTest v := by
      apply TestFunction.ext
      intro z
      change star (c * v z.swap) = star c * star (v z.swap)
      rw [star_mul,mul_comm]
    rw [he,map_smul,RingHom.id_apply,smul_eq_mul,star_mul,star_star,mul_comm,smul_eq_mul]
  cont := (K.continuous.comp adjTest.continuous).star

lemma cut_conj {χ : E N → ℂ} (h : FrequencyCutoff χ) :
    FrequencyCutoff (Complex.conjCLE ∘ χ) := by
  refine ⟨Complex.conjCLE.contDiff.comp h.1,
    h.2.1.comp_left (map_zero Complex.conjCLE),?_⟩
  filter_upwards [h.2.2] with t he
  simp [he]

lemma cut_eq (χ : E N → ℂ) (ε : ℝ) (x : E n × E l) :
    phaseCutoffKernel (if N = 0 then fun _ => 0 else phase φ) (amp a) χ ε x =
      starRingEnd ℂ (phaseCutoffKernel (if N = 0 then fun _ => 0 else φ)
        a (Complex.conjCLE ∘ χ) ε x.swap) := by
  unfold phaseCutoffKernel phaseFactor
  rw [map_mul, ← integral_conj, Complex.conj_ofReal, finrank_prod, finrank_prod, add_comm (finrank ℝ (E l))]
  congr 1
  apply integral_congr_ae
  filter_upwards with t
  by_cases h : N = 0 <;> simp [h,amp,phase,flipPoint,flipBase,← Complex.exp_conj]

def patch (P : Patch Y X N) : Patch X Y N where
  Ω := flipPoint n l N ⁻¹' P.Ω
  φ := phase P.φ
  a := amp P.a
  order := P.order
  K := kernel P.K
  rep := by
    refine ⟨?_,regular P.rep.2.1,angular P.rep.2.2.1,?_,?_⟩
    · intro q hq
      have h := P.rep.1 hq
      exact ⟨⟨h.1.2,h.1.1⟩,Set.mem_univ _⟩
    · have h := classicalAmp P.rep.2.2.2.1
      rw [finrank_prod,add_comm] at h
      rw [finrank_prod]
      convert h using 1
      ext x
      exact and_comm
    · intro χ hχ v
      have h := (P.rep.2.2.2.2 _ (cut_conj hχ) (adjTest v)).star
      refine h.congr' (Eventually.of_forall fun ε => ?_)
      change starRingEnd ℂ (∫ z, cut P (Complex.conjCLE ∘ χ) ε z * adjTest v z) = _
      rw [← integral_conj, Measure.volume_eq_prod (E l) (E n), ← integral_prod_swap]
      apply integral_congr_ae
      filter_upwards with x
      rw [cut_eq,map_mul]
      change _ * star (star (v x)) = _
      rw [star_star]
      rfl
  properSupport := by
    obtain ⟨A,B,ha,hs,hb,ht,hk⟩ := P.properSupport
    refine ⟨B,A,hb,ht,ha,hs,fun q hq => ?_⟩
    have h := hk (support hq)
    exact ⟨⟨h.1.2,h.1.1⟩,Set.mem_univ _⟩
  legs := by
    intro q hq
    have h := P.legs _ ⟨critical hq.1,essential hq.2⟩
    change fderiv ℝ (fun x => -P.φ ((q.1.2,x),q.2)) q.1.1 ≠ 0 ∧
      fderiv ℝ (fun y => -P.φ ((y,q.1.1),q.2)) q.1.2 ≠ 0
    rw [fderiv_fun_neg,fderiv_fun_neg,neg_ne_zero,neg_ne_zero]
    exact ⟨h.2,h.1⟩

lemma lift_swap (P : Patch Y X N) (q : Space n l N) :
    lift (patch P) q = (lift P (flipPoint n l N q)).swap := by
  change ((q.1.1, fderiv ℝ (fun x => -P.φ ((q.1.2,x),q.2)) q.1.1),
    (q.1.2, -fderiv ℝ (fun y => -P.φ ((y,q.1.1),q.2)) q.1.2)) = _
  rw [fderiv_fun_neg, fderiv_fun_neg, neg_neg]
  rfl

end Adjoint

lemma adjoint_action (P : Patch Y X N) (t : TestSpace Y) (v : TestSpace X) :
    phaseAction (Adjoint.patch P).K t v =
      star (phaseAction P.K (conjugate v) (conjugate t)) := by
  have he : Adjoint.adjTest (productTest v t) = productTest (conjugate t) (conjugate v) := by
    apply TestFunction.ext
    intro z
    change star (v z.2 * t z.1) = star (t z.1) * star (v z.2)
    rw [star_mul]
  change star (P.K (Adjoint.adjTest (productTest v t))) = _
  rw [he]
  rfl

lemma pair_sum (v : TestSpace Y) (t : Fin r → TestSpace Y) :
    pair v (∑ j, t j) = ∑ j, pair v (t j) := by
  have ev (x : E l) : (∑ j, t j) x = ∑ j, t j x := by
    let L : TestSpace Y →+ ℂ := ⟨⟨fun w => w x, rfl⟩,fun _ _ => rfl⟩
    exact map_sum L _ _
  simp_rw [pair, ev, Finset.mul_sum]
  exact integral_finsetSum _ fun j _ =>
    (v.contDiff.continuous.mul (t j).contDiff.continuous).integrable_of_hasCompactSupport
      v.hasCompactSupport.mul_right

def CrossAction (F : Family Y X r) (i j : Fin r) (K : (RectangleTest X X →L[ℂ] ℂ)) : Prop :=
  ∀ v u, ∃ t : TestSpace Y, (∀ f, pair f t = phaseAction (F.P j).K u f) ∧
    K (productTest v u) = phaseAction (Adjoint.patch (F.P i)).K t v

/-- Assemble all ordered pairs, retaining interference between distinct
phase charts. The intermediate test supplied by composition is unique
under the bilinear distribution pairing. -/
theorem normal_of_cross {K : Fin r → Fin r → (RectangleTest X X →L[ℂ] ℂ)}
    (h : ∀ i j, CrossAction F i j (K i j)) :
    Normal F (∑ i, ∑ j, K i j) := by
  obtain ⟨T,hT⟩ := family_action F
  refine ⟨T,fun u => ⟨fun f => hT f u,fun v w hw => ?_⟩⟩
  have row (i : Fin r) :
      (∑ j, K i j) (productTest w u) =
      star (phaseAction (F.P i).K v (conjugate (T u))) := by
    choose t ht he using fun j => h i j w u
    have eq : ∑ j, t j = T u := by
      apply pair_ext
      intro f
      rw [pair_sum,hT]
      exact Finset.sum_congr rfl fun j _ => ht j f
    have ew : conjugate w = v := by
      rw [show w = conjugate v from TestFunction.ext hw,conj_twice]
    rw [sum_apply]
    simp_rw [he]
    change (∑ j, kernelForm (Adjoint.patch (F.P i)).K w (t j)) = _
    rw [← map_sum,eq]
    change phaseAction (Adjoint.patch (F.P i)).K (T u) w = _
    rw [adjoint_action,ew]
  change (∑ i, ∑ j, K i j) (productTest w u) = _
  rw [sum_apply]
  simp_rw [row]
  rw [← star_sum,← hT]
  change starRingEnd ℂ (∫ y, star (T u y) * T v y) = _
  rw [← integral_conj]
  simp [mul_comm]

open Matching in
/-- Clean composition at every ordered pair yields a decomposition of
the normal kernel itself, with a smooth remainder in each summand. -/
theorem split_normal (hc : Composition.Expected.compose)
    (F : Family Y X r) (K : (RectangleTest X X →L[ℂ] ℂ)) (hk : Normal F K)
    (L : ∀ i j, Coordinates (F.N i) (F.N j) l)
    (b : Fin r → Fin r → E l)
    (S : ∀ i j, Set (Point n n (F.N i) (F.N j) l))
    (Λ : Fin r → Fin r → Set (Mixed.Cot (E n × E n)))
    (hd : ∀ i j, Composition.Data (Adjoint.patch (F.P i)) (F.P j)
      (L i j) (b i j) (S i j) (l-n) (Λ i j)) :
    ∃ A : Fin r → Fin r → (RectangleTest X X →L[ℂ] ℂ), K = ∑ i, ∑ j, A i j ∧
      ∀ i j, Composition.Split (Adjoint.patch (F.P i)) (F.P j)
        (L i j) (b i j) (S i j) (l-n) (Λ i j) (A i j) := by
  choose A hA he using fun i j => hc _ _ _ _ _ _ _ (hd i j)
  exact ⟨A,normal_unique hk (normal_of_cross (K := A) he),hA⟩

variable {M : ℕ}
open Matching

namespace Sheet
open private baseEq from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PhaseGeometry

lemma lift_derivatives (P : Patch Y X N) {q} (hq : q ∈ P.Ω) :
    (∀ y, (lift P q).1.2 y = fderiv ℝ P.φ q ((y,0),0)) ∧
    (∀ x, (lift P q).2.2 x = -fderiv ℝ P.φ q ((0,x),0)) ∧
    ∀ z, (phaseLift P.φ q).2 z = fderiv ℝ P.φ q (z,0) := by
  have d := ((P.rep.2.1.1.2.1.contDiffAt
    (P.rep.2.1.1.1.1.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
  refine ⟨fun y => ?_,fun x => ?_,fun z => ?_⟩
  · exact DFunLike.congr_fun (d.comp q.1.1
      (((hasFDerivAt_id (𝕜 := ℝ) q.1.1).prodMk (hasFDerivAt_const q.1.2 q.1.1)).prodMk
        (hasFDerivAt_const q.2 q.1.1))).fderiv y
  · exact congrArg Neg.neg (DFunLike.congr_fun (d.comp q.1.2
      (((hasFDerivAt_const q.1.1 q.1.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) q.1.2)).prodMk
        (hasFDerivAt_const q.2 q.1.2))).fderiv x)
  · rw [baseEq P.rep.2.1.1 hq]
    rfl

/-- With the data base point fixed, the variations of the data covector
and of the frequency equations determine the variations of the object
point and frequency. Injectivity gives `n + N ≤ l + N`. -/
lemma dimension {φ : Space l n N → ℝ} {q} (hi : Immersion φ q) : n ≤ l := by
  let D : V n N →ₗ[ℝ] Dual ℝ (U l N) :=
    (ContinuousLinearMap.coeLM ℝ).comp ((hess φ q).bilinearComp Bolker.right Bolker.left).toLinearMap
  have inj : Function.Injective D := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    exact hi v (fun t => DFunLike.congr_fun hv (0,t)) (fun y => DFunLike.congr_fun hv (y,0))
  have h := LinearMap.finrank_le_finrank_of_injective inj
  rw [Subspace.dual_finrank_eq] at h
  simpa [U,V,E] using h

open ContinuousLinearMap in
def dataDir (l n N : ℕ) : E l →L[ℝ] Space l n N :=
  (inl ℝ (E l × E n) (E N)).comp (inl ℝ (E l) (E n))

open ContinuousLinearMap in
def objectDir (l n N : ℕ) : E n →L[ℝ] Space l n N :=
  (inl ℝ (E l × E n) (E N)).comp (inr ℝ (E l) (E n))

section
variable (P : Patch Y X N) {q : Space l n N}

def grad (v : Space l n N) : E N →L[ℝ] ℝ :=
  (fderiv ℝ P.φ v).comp (ContinuousLinearMap.inr ℝ (E l × E n) (E N))

def dataLift (v : Space l n N) : Axis l := (lift P v).1

lemma lift_formula (hq : q ∈ P.Ω) :
    lift P =ᶠ[𝓝 q] fun v =>
      ((v.1.1,(fderiv ℝ P.φ v).comp (dataDir l n N)),
        (v.1.2,-(fderiv ℝ P.φ v).comp (objectDir l n N))) := by
  filter_upwards [P.rep.2.1.1.1.1.mem_nhds hq] with v hv
  obtain ⟨a,b,_⟩ := lift_derivatives P hv
  exact Prod.ext (Prod.ext rfl (ContinuousLinearMap.ext a)) (Prod.ext rfl (ContinuousLinearMap.ext b))

lemma lift_smooth (hq : q ∈ P.Ω) : ContDiffAt ℝ ∞ (lift P) q := by
  have d := (P.rep.2.1.1.2.1.contDiffAt
    (P.rep.2.1.1.1.1.mem_nhds hq)).fderiv_right (m := ∞) (by simp)
  refine ContDiffAt.congr_of_eventuallyEq ?_ (lift_formula P hq)
  exact (contDiffAt_fst.fst.prodMk (d.clm_comp contDiffAt_const)).prodMk
    (contDiffAt_fst.snd.prodMk (d.clm_comp contDiffAt_const).neg)

lemma critical_eq : criticalSet P.Ω P.φ = {v ∈ P.Ω | grad P v = 0} :=
  (phaseGeometry P.rep.2.1).2.1

lemma grad_smooth (hq : q ∈ P.Ω) : ContDiffAt ℝ ∞ (grad P) q :=
  (phaseGeometry P.rep.2.1).1.contDiffAt (P.rep.2.1.1.1.1.mem_nhds hq)

lemma data_inj (hq : q ∈ P.Ω) (hi : Immersion P.φ q)
    (v : Space l n N) (hv : fderiv ℝ (grad P) q v = 0)
    (he : fderiv ℝ (dataLift P) q v = 0) : v = 0 := by
  let A := (ContinuousLinearMap.compL ℝ (E l) (Space l n N) ℝ).flip (dataDir l n N)
  let B := (ContinuousLinearMap.compL ℝ (E N) (Space l n N) ℝ).flip
    (ContinuousLinearMap.inr ℝ (E l × E n) (E N))
  have d := (((P.rep.2.1.1.2.1.contDiffAt (P.rep.2.1.1.1.1.mem_nhds hq)).fderiv_right
    (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have dg : fderiv ℝ (grad P) q = B.comp (hess P.φ q) :=
    (B.hasFDerivAt.comp q d).fderiv
  have dy : fderiv ℝ (dataLift P) q =
      ((ContinuousLinearMap.fst ℝ (E l) (E n)).comp
        (ContinuousLinearMap.fst ℝ (E l × E n) (E N))).prod (A.comp (hess P.φ q)) := by
    refine (((hasFDerivAt_id (𝕜 := ℝ) q).fst.fst.prodMk (A.hasFDerivAt.comp q d)).congr_of_eventuallyEq ?_).fderiv
    exact (lift_formula P hq).mono fun _ h => congrArg Prod.fst h
  rw [dg] at hv
  rw [dy] at he
  have ey : v.1.1 = 0 := congrArg Prod.fst he
  have ev : Bolker.right (l := l) (v.1.2,v.2) = v := Prod.ext (Prod.ext ey.symm rfl) rfl
  have hz := hi (v.1.2,v.2) (fun t => by rw [ev]; exact DFunLike.congr_fun hv t)
    (fun y => by rw [ev]; exact DFunLike.congr_fun (congrArg Prod.snd he) y)
  rw [hz,map_zero] at ev
  exact ev.symm

end

open private chart tangent retract from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.MixedCoordinates
open private localInverse from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.NormalQuadratic

section
variable {D Z : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {f : D → Z} {a : D} {g : Z → D}

lemma retract_inj (hf : ContDiffAt ℝ ∞ f a) (hg : ContDiffAt ℝ ∞ g (f a))
    (he : ∀ᶠ x in 𝓝 a, g (f x) = x) : Function.Injective (fderiv ℝ f a) :=
  Function.LeftInverse.injective (retract (hf.differentiableAt (by simp))
    (hg.differentiableAt (by simp)) he)

/-- A section of full dimension supplies coordinates on an embedded germ.
Use the differential of the retraction for the projection. This also gives
smoothness on an open set if the section was smooth only at its center. -/
lemma chart_of_section [FiniteDimensional ℝ D] [FiniteDimensional ℝ Z]
    {S : Set Z} {c : Z} {T : Submodule ℝ Z} {d : ℕ}
    (h : EmbeddedPatchAt S c d T) (dim : finrank ℝ D = d)
    (hf : ContDiffAt ℝ ∞ f a) (hc : f a = c) (hg : ContDiffAt ℝ ∞ g c)
    (he : ∀ᶠ x in 𝓝 a, f x ∈ S ∧ g (f x) = x) :
    let M := fderiv ℝ g c
    ∃ b : D → Z, (∀ᶠ x in 𝓝 (M c), ContDiffAt ℝ ∞ b x ∧ b x ∈ S ∧ M (b x) = x) ∧
      ∀ᶠ y in 𝓝 c, y ∈ S → b (M y) = y := by
  subst c
  have hi := retract_inj hf hg (he.mono fun _ h => h.2)
  have eq : LinearMap.range (fderiv ℝ f a).toLinearMap = T := by
    apply Submodule.eq_of_le_of_finrank_le
    · rintro _ ⟨v,rfl⟩
      exact tangent h (hf.differentiableAt (by simp)) rfl (he.mono fun _ h => h.1) v
    · rw [LinearMap.finrank_range_of_inj (f := (fderiv ℝ f a).toLinearMap) hi,dim]
      obtain ⟨_,_,b,r,_,_,_,_,_,_,_,_,ht⟩ := h
      rw [← ht]
      simpa [E] using (fderiv ℝ b (r (f a))).toLinearMap.finrank_range_le
  apply chart h _ dim
  rw [← eq]
  rintro _ ⟨v,rfl⟩ hv
  have u := retract (hf.differentiableAt (by simp)) (hg.differentiableAt (by simp))
    (he.mono fun _ h => h.2) v
  have vz : v = 0 := u.symm.trans hv
  rw [vz,map_zero]

end

/-- Complete the immersion of the critical tangent in the data space
to a square coordinate system by adjoining the frequency equations. -/
lemma data_coordinates (P : Patch Y X N) {q : Space l n N}
    (hq : q ∈ criticalSet P.Ω P.φ) (hi : Immersion P.φ q) :
    ∃ (L : Axis l →L[ℝ] E (l+n)) (a : E (l+n) → Space l n N),
      (∀ᶠ p in 𝓝 q, p ∈ criticalSet P.Ω P.φ → a (L (lift P p).1) = p) ∧
      ∀ᶠ x in 𝓝 (L (lift P q).1), ContDiffAt ℝ ∞ a x ∧
        a x ∈ criticalSet P.Ω P.φ ∧ L (lift P (a x)).1 = x := by
  let T := LinearMap.ker (fderiv ℝ (grad P) q).toLinearMap
  have dim : finrank ℝ T = l+n := by
    let B := (ContinuousLinearMap.coeLM ℝ).comp (fderiv ℝ (grad P) q).toLinearMap
    have hb : LinearMap.ker B = T := by
      ext v
      exact ⟨fun hv => ContinuousLinearMap.ext fun t => DFunLike.congr_fun
        (LinearMap.mem_ker.mp hv) t,fun hv => by
          change (ContinuousLinearMap.coeLM ℝ) (fderiv ℝ (grad P) q v) = 0
          rw [show fderiv ℝ (grad P) q v = 0 from hv,map_zero]⟩
    rw [← hb]
    have hd : finrank ℝ (LinearMap.ker B) = finrank ℝ (E l × E n) :=
      ((phaseGeometry P.rep.2.1).2.2.2 q hq).2.1
    simpa [E] using hd
  let J := (fderiv ℝ (dataLift P) q).toLinearMap.comp T.subtype
  have inj : Function.Injective J := by
    apply (injective_iff_map_eq_zero _).mpr
    exact fun v h => Subtype.ext (data_inj P hq.1 hi v v.property h)
  obtain ⟨B,hB⟩ := J.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  let e : T ≃ₗ[ℝ] E (l+n) := LinearEquiv.ofFinrankEq T (E (l+n)) (by simp [E,dim])
  let L := (e.toLinearMap.comp B).toContinuousLinearMap
  let H := fun p => (L (dataLift P p),grad P p)
  have dh : ∀ᶠ p in 𝓝 q, ContDiffAt ℝ ∞ H p := by
    filter_upwards [P.rep.2.1.1.1.1.mem_nhds hq.1] with p hp
    exact (L.contDiff.contDiffAt.comp p (lift_smooth P hp).fst).prodMk (grad_smooth P hp)
  have hd : ContDiffAt ℝ ∞ (dataLift P) q := (lift_smooth P hq.1).fst
  have df := (L.hasFDerivAt.comp q (hd.differentiableAt (by simp)).hasFDerivAt).prodMk
    ((grad_smooth P hq.1).differentiableAt (by simp)).hasFDerivAt
  have ih : ∀ v, fderiv ℝ H q v = 0 → v = 0 := by
    intro v hv
    rw [show fderiv ℝ H q = _ from df.fderiv] at hv
    let w : T := ⟨v,congrArg Prod.snd hv⟩
    have ew : e (B (J w)) = 0 := congrArg Prod.fst hv
    have eq : B (J w) = w := DFunLike.congr_fun hB w
    rw [eq] at ew
    exact congrArg Subtype.val (e.injective (ew.trans (map_zero e).symm))
  have dd : finrank ℝ (Space l n N) = finrank ℝ (E (l+n) × (E N →L[ℝ] ℝ)) := by
    rw [finrank_prod (M := E (l+n)) (M' := (E N →L[ℝ] ℝ)),
      ← (InnerProductSpace.toDual ℝ (E N)).toLinearEquiv.finrank_eq]
    simp [Space,E]
  obtain ⟨G,hl,hr⟩ := localInverse dh dd ih
  let a := fun x : E (l+n) => G (x,0)
  have eq (p) (hp : p ∈ criticalSet P.Ω P.φ) : H p = (L (lift P p).1,0) :=
    Prod.ext rfl (show p ∈ {v ∈ P.Ω | grad P v = 0} by rw [← critical_eq]; exact hp).2
  have inv : ∀ᶠ p in 𝓝 q, p ∈ criticalSet P.Ω P.φ → a (L (lift P p).1) = p := by
    filter_upwards [hl] with p hp hc
    unfold a
    rw [← eq p hc,hp]
  refine ⟨L,a,inv,?_⟩
  rw [eq q hq] at hr
  have t : Tendsto (fun x : E (l+n) => (x,(0 : E N →L[ℝ] ℝ))) (𝓝 (L (lift P q).1))
      (𝓝 (L (lift P q).1,0)) := tendsto_id.prodMk_nhds tendsto_const_nhds
  have ds : ∀ᶠ x in 𝓝 (L (lift P q).1), ContDiffAt ℝ ∞ a x := by
    filter_upwards [t.eventually hr] with x hx
    exact hx.1.comp x (contDiffAt_id.prodMk contDiffAt_const)
  have ta : Tendsto a (𝓝 (L (lift P q).1)) (𝓝 q) := by
    simpa only [inv.self_of_nhds hq] using ds.self_of_nhds.continuousAt.tendsto
  filter_upwards [ds,t.eventually hr,ta (P.rep.2.1.1.1.1.mem_nhds hq.1)] with x dx hx ox
  rw [critical_eq]
  exact ⟨dx,⟨ox,congrArg Prod.snd hx.2⟩,congrArg Prod.fst hx.2⟩

variable {m : ℝ} {c : Rel l n} {i : Fin r}

/-- Invert the data projection on one active critical sheet. Since this
sheet and the common embedded relation have the same dimension, the
inverse extends to all nearby relation points, even off support. -/
lemma inverse (h : Hyp F C m) {q} (hq : q ∈ branches F c i) :
    ∃ A : Axis l → Space l n (F.N i),
      A c.1 = q ∧ (∀ᶠ y in 𝓝 c.1, ContDiffAt ℝ ∞ A y) ∧
      (∀ᶠ p in 𝓝 q, p ∈ criticalSet (F.P i).Ω (F.P i).φ → A (lift (F.P i) p).1 = p) ∧
      ∀ᶠ v in 𝓝 c, v ∈ C →
        A v.1 ∈ criticalSet (F.P i).Ω (F.P i).φ ∧ lift (F.P i) (A v.1) = v := by
  let P := F.P i
  have hc : c ∈ relevant F := Set.mem_iUnion.mpr ⟨i,q,hq⟩
  obtain ⟨T,hT⟩ := h.embedded c hc
  obtain ⟨L,a,ha,hs⟩ := data_coordinates (F.P i) hq.1.1 (h.immersed i _ hq.1)
  have eq := ha.self_of_nhds hq.1.1
  rw [hq.2] at hs eq
  let D := L.comp (ContinuousLinearMap.fst ℝ (Axis l) (Axis n))
  let s := lift P ∘ a
  have se : s (L c.1) = c := by simp only [s,Function.comp_apply,eq,P,hq.2]
  have ts : Tendsto a (𝓝 (L c.1)) (𝓝 q) := eq ▸ hs.self_of_nhds.1.continuousAt.tendsto
  have ds : ContDiffAt ℝ ∞ s (L c.1) :=
    (lift_smooth P hs.self_of_nhds.2.1.1).comp _ hs.self_of_nhds.1
  have hsec : ∀ᶠ x in 𝓝 (L c.1), s x ∈ C ∧ D (s x) = x := by
    filter_upwards [hs,ts.eventually (eventually_nhdsWithin_iff.mp (h.germs i _ hq.1))]
      with x hx hy
    exact ⟨hy hx.2.1,hx.2.2⟩
  obtain ⟨b,_,hb⟩ := chart_of_section hT (by simp [E]) ds se D.contDiff.contDiffAt hsec
  rw [D.fderiv] at hb
  have eb : ∀ᶠ x in 𝓝 (L c.1), b x = s x := by
    have t : Tendsto s (𝓝 (L c.1)) (𝓝 c) := by
      simpa only [se] using ds.continuousAt.tendsto
    filter_upwards [hsec,t.eventually hb] with x hx hx'
    exact (congrArg b hx.2.symm).trans (hx' hx.1)
  refine ⟨a ∘ L,eq,?_,ha,?_⟩
  · filter_upwards [(L.continuous.tendsto c.1).eventually hs] with y hy
    exact hy.1.comp y L.contDiff.contDiffAt
  · have t : Tendsto D (𝓝 c) (𝓝 (L c.1)) := D.continuous.tendsto c
    filter_upwards [t.eventually hs,t.eventually eb,hb] with v hv he hv' hvc
    exact ⟨hv.2.1,he.symm.trans (hv' hvc)⟩

def unobject (n : ℕ) : Axis n →L[ℝ] (E n × E n) :=
  (ContinuousLinearMap.fst ℝ _ _).prod
    ((InnerProductSpace.toDual ℝ (E n)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (ContinuousLinearMap.snd ℝ _ _))

lemma unobject_object (z : E n × E n) : unobject n (object z) = z :=
  Prod.ext rfl ((InnerProductSpace.toDual ℝ (E n)).symm_apply_apply z.2)

lemma object_unobject (p : Axis n) : object (unobject n p) = p :=
  Prod.ext rfl ((InnerProductSpace.toDual ℝ (E n)).apply_symm_apply p.2)

/-- Extract a relation chart at a supported point from the fiber
partition, then linearize the transverse coordinates at its center.
The new inverse holds on a full neighborhood in C. -/
lemma object_coordinates (hatlas : FiberAtlas.Expected.exists_integral)
    (h : Hyp F C m) {q} (hq : q ∈ branches F c i) :
    let z := unobject n c.2
    ∃ (g : Param l n → Rel l n) (I : Rel l n →L[ℝ] E (l-n)),
      g (z,I c) = c ∧
      (∀ᶠ x in 𝓝 (z,I c), ContDiffAt ℝ ∞ g x ∧ g x ∈ C ∧
        (g x).2 = object x.1 ∧ I (g x) = x.2) ∧
      ∀ᶠ v in 𝓝 c, v ∈ C → g (unobject n v.2,I v) = v := by
  intro z
  have hc : c ∈ relevant F := Set.mem_iUnion.mpr ⟨i,q,hq⟩
  have hd := dimension (h.immersed i q hq.1)
  have hx : z.1 ∈ X := by
    change c.2.1 ∈ X
    rw [← hq.2]
    exact ((F.P i).rep.1 hq.1.1.1).1.2
  have hξ : z.2 ≠ 0 := by
    intro hz
    have h0 : c.2.2 = 0 := by
      have e : object z = c.2 := object_unobject _
      rw [← e]
      change InnerProductSpace.toDual ℝ (E n) z.2 = 0
      rw [hz,map_zero]
    rw [← hq.2] at h0
    exact ((F.P i).legs _ hq.1).2 (neg_eq_zero.mp h0)
  obtain ⟨_,d,A,hA,part,_⟩ := hatlas h z hx hξ
  have sum := part c hc (object_unobject _).symm
  obtain ⟨j,hj⟩ : ∃ j, (A j).share z c ≠ 0 := by
    by_contra! hn
    simp [hn] at sum
  have hj' : (A j).inv c ∈ (A j).U ∧ (A j).point z ((A j).inv c) = c := by
    by_contra e
    exact hj (ite_eq_right e)
  let P := A j
  obtain ⟨df,di,sec⟩ := (hA j).chart _ hj'.1
  rw [hj'.2] at di
  let O := (unobject n).comp (ContinuousLinearMap.snd ℝ (Axis l) (Axis n))
  let r := fun v => (O v,P.inv v)
  have dr : ContDiffAt ℝ ∞ r c := O.contDiff.contDiffAt.prodMk di
  have he : ∀ᶠ x in 𝓝 (z,P.inv c), P.g x ∈ C ∧ r (P.g x) = x := by
    filter_upwards [sec] with x hx
    refine ⟨hx.1,Prod.ext ?_ hx.2.2⟩
    change unobject n (P.g x).2 = x.1
    rw [hx.2.1,unobject_object]
  obtain ⟨T,hT⟩ := h.embedded c hc
  have dim : finrank ℝ (Param l n) = l+n := by simp [Param,E]; omega
  obtain ⟨g,hg,hb⟩ := chart_of_section hT dim df hj'.2 dr he
  let I := fderiv ℝ P.inv c
  have e : fderiv ℝ r c = O.prod I :=
    (O.hasFDerivAt.prodMk (di.differentiableAt (by simp)).hasFDerivAt).fderiv
  rw [e] at hg hb
  refine ⟨g,I,hb.self_of_nhds (show c ∈ C by rw [← hj'.2]; exact sec.self_of_nhds.1),?_,hb⟩
  filter_upwards [hg] with x hx
  have h1 : unobject n (g x).2 = x.1 := congrArg Prod.fst hx.2.2
  refine ⟨hx.1,hx.2.1,?_,congrArg Prod.snd hx.2.2⟩
  exact (object_unobject _).symm.trans (congrArg object h1)

end Sheet

theorem matching_legs (P : Patch X Y N) (Q : Patch Y X M)
    (L : Coordinates N M l) (b : E l) (u : Point n n N M l)
    (hp : Matching.left L b u ∈ P.Ω) (hq : Matching.right L b u ∈ Q.Ω)
    (he : ∀ h, equations L b P.φ Q.φ u h = 0) :
    Matching.left L b u ∈ criticalSet P.Ω P.φ ∧
    Matching.right L b u ∈ criticalSet Q.Ω Q.φ ∧
    (lift P (Matching.left L b u)).2 = (lift Q (Matching.right L b u)).1 ∧
    outer L b P.φ Q.φ u =
      (u.1,(lift P (Matching.left L b u)).1.2.coprod (-(lift Q (Matching.right L b u)).2.2)) := by
  obtain ⟨dp,ep,fp⟩ := Sheet.lift_derivatives P hp
  obtain ⟨dq,eq,fq⟩ := Sheet.lift_derivatives Q hq
  refine ⟨⟨hp,fun j => ?_⟩,⟨hq,fun j => ?_⟩,Prod.ext rfl ?_,Prod.ext rfl ?_⟩
  · have e := he (EuclideanSpace.single j 1,0,0)
    change fderiv ℝ P.φ _ (0,EuclideanSpace.single j 1) + fderiv ℝ Q.φ _ 0 = 0 at e
    rw [map_zero,add_zero] at e
    exact e
  · have e := he (0,EuclideanSpace.single j 1,0)
    change fderiv ℝ P.φ _ 0 + fderiv ℝ Q.φ _ (0,EuclideanSpace.single j 1) = 0 at e
    rw [map_zero,zero_add] at e
    exact e
  · apply ContinuousLinearMap.ext
    intro y
    rw [ep,dq]
    exact neg_eq_of_add_eq_zero_right (he (0,0,y))
  · have a : ((phaseLift P.φ (Matching.left L b u)).2.comp
        (ContinuousLinearMap.inl ℝ (E n) (E l))) =
        (lift P (Matching.left L b u)).1.2 := by
      apply ContinuousLinearMap.ext
      intro x
      exact (fp (x,0)).trans (dp x).symm
    have c : ((phaseLift Q.φ (Matching.right L b u)).2.comp
        (ContinuousLinearMap.inr ℝ (E l) (E n))) =
        -(lift Q (Matching.right L b u)).2.2 := by
      apply ContinuousLinearMap.ext
      intro x
      change (phaseLift Q.φ _).2 (0,x) = -(lift Q _).2.2 x
      rw [fq,eq,neg_neg]
    exact congrArg₂ (fun f g => ContinuousLinearMap.coprod f g) a c

/-- Untwisted diagonal in the outer cotangent coordinates. -/
def diagCov (p : Axis n) : Mixed.Cot (E n × E n) :=
  ((p.1,p.1),p.2.coprod (-p.2))

theorem relevant_diagonal {m : ℝ} (h : Hyp F C m) (i j : Fin r)
    (L : Coordinates (F.N i) (F.N j) l) (b : E l)
    (u : Point n n (F.N i) (F.N j) l)
    (hu : Composition.Relevant (Adjoint.patch (F.P i)) (F.P j) L b u) :
    ∃ c ∈ relevant F,
      Adjoint.flipPoint n l (F.N i) (Matching.left L b u) ∈ branches F c i ∧
      Matching.right L b u ∈ branches F c j ∧
      outer L b (Adjoint.patch (F.P i)).φ (F.P j).φ u = diagCov c.2 := by
  obtain ⟨hp,hq,he,ho⟩ := matching_legs _ _ L b u hu.1.1 hu.2.1.1 hu.2.2
  have hi : Adjoint.flipPoint n l (F.N i) (Matching.left L b u) ∈ active F i :=
    ⟨Adjoint.critical hp,Adjoint.essential hu.1.2⟩
  have hj : Matching.right L b u ∈ active F j := ⟨hq,hu.2.1.2⟩
  have ha : lift (F.P i) (Adjoint.flipPoint n l (F.N i) (Matching.left L b u)) ∈ relevant F :=
    Set.mem_iUnion.mpr ⟨i,_,hi,rfl⟩
  have hb : lift (F.P j) (Matching.right L b u) ∈ relevant F :=
    Set.mem_iUnion.mpr ⟨j,_,hj,rfl⟩
  rw [Adjoint.lift_swap] at he ho
  have e := h.inj ha hb he
  refine ⟨_,hb,⟨hi,e⟩,⟨hj,rfl⟩,?_⟩
  have ef : u.1.1 = u.1.2 := congrArg (fun c => c.2.1) e
  rw [ho,e]
  exact Prod.ext (Prod.ext ef rfl) rfl

variable {m : ℝ}

lemma empty_data (P : Patch X Y N) (Q : Patch Y X M)
    (L : Coordinates N M l) (b : E l) (hl : MeasurePreserving L)
    (hn : ∀ u, ¬Composition.Relevant P Q L b u) :
    Composition.Data P Q L b ∅ (l-n) ∅ := by
  refine ⟨hl,⟨isOpen_empty,by simp⟩,by simp,fun u hu => (hn u hu).elim,?_⟩
  simp [CleanMatching, matchingSet, ConicLagrangianPatch]
  omega

lemma smooth_sum {d : ℕ} (A : Fin d → RectangleTest X X →L[ℂ] ℂ)
    (h : ∀ i, ∃ g : E n × E n → ℂ, ContDiff ℝ ∞ g ∧
      ∀ v : RectangleTest X X, A i v = ∫ x, g x * v x) :
    ∃ g : E n × E n → ℂ, ContDiff ℝ ∞ g ∧
      ∀ v : RectangleTest X X, (∑ i, A i) v = ∫ x, g x * v x := by
  choose g hg he using h
  refine ⟨fun x => ∑ i, g i x, ContDiff.sum fun i _ => hg i,fun v => ?_⟩
  rw [sum_apply]
  simp_rw [he,Finset.sum_mul]
  exact (integral_finsetSum _ fun i _ =>
    ((hg i).continuous.mul v.contDiff.continuous).integrable_of_hasCompactSupport
      v.hasCompactSupport.mul_left).symm

/-- Split the frequency block into the two old frequencies and the
homogeneous middle variable without changing Lebesgue measure. -/
lemma frequency_coordinates (N M l : ℕ) : ∃ L : Coordinates N M l, MeasurePreserving L := by
  let A := (Principal.split N M).prodCongr (ContinuousLinearEquiv.refl ℝ (E l))
  let B := ContinuousLinearEquiv.prodAssoc ℝ (E N) (E M) (E l)
  refine ⟨((Principal.split (N+M) l).trans A).trans B,?_⟩
  have ha : MeasurePreserving A :=
    Principal.split_volume.prod (MeasurePreserving.id (volume : Measure (E l)))
  have hb : MeasurePreserving B := volume_preserving_prodAssoc
  exact hb.comp (ha.comp Principal.split_volume)

/-- On the empty cone each angular window vanishes away from zero.
The radial cutoff removes the remaining frequency, even in dimension zero. -/
lemma smooth_empty_split {P : Patch X Y N} {Q : Patch Y X M} {L : Coordinates N M l}
    {b : E l} {A : AN19.Kernel X} (h : Composition.Split P Q L b ∅ (l-n) ∅ A) :
    ∃ g : E n × E n → ℂ, ContDiff ℝ ∞ g ∧
      ∀ v : RectangleTest X X, A v = ∫ x, g x * v x := by
  obtain ⟨_,_,d,ψ,χ,g,hχ,hg,_,hw,ht⟩ := h
  have zero (i : Fin d) : Composition.product P Q L b χ (ψ i) = 0 := by
    funext p
    by_cases hp : p.2 = 0
    · simp [Composition.product,hp,hχ.2.1.self_of_nhds]
    have he : ψ i p = 0 := by
      obtain ⟨K,_,hs,hK⟩ := (hw i).1.1
      by_contra hn
      exact hs (hK p (subset_tsupport _ hn) hp)
    simp [Composition.product,he]
  obtain ⟨τ,hτ⟩ := KernelLimit.exists_cutoff (N+M+l)
  refine ⟨g,hg,fun v => ?_⟩
  have hl := ht τ hτ v
  simp only [zero,phaseCutoffKernel,Pi.zero_apply,zero_mul,mul_zero,integral_zero,
    Finset.sum_const_zero,add_zero] at hl
  exact tendsto_nhds_unique hl tendsto_const_nhds

theorem smooth_of_no_matches (hc : Composition.Expected.compose)
    {K : AN19.Kernel X} (hk : Normal F K) (h : Hyp F C m) (he : relevant F = ∅) :
    IsSmoothingKernel K := by
  choose L hL using fun i j : Fin r => frequency_coordinates (F.N i) (F.N j) l
  have hn (i j : Fin r) (u) :
      ¬Composition.Relevant (Adjoint.patch (F.P i)) (F.P j) (L i j) 0 u := by
    intro hu
    obtain ⟨c,hc',_⟩ := relevant_diagonal h i j _ _ _ hu
    rw [he] at hc'
    exact hc'
  choose A hsplit hA using fun i j => hc _ _ _ _ _ _ _
    (empty_data _ _ _ _ (hL i j) (hn i j))
  have eq := normal_unique hk (normal_of_cross (K := A) hA)
  obtain ⟨g,hg,hg'⟩ := smooth_sum (fun i => ∑ j, A i j) fun i =>
    smooth_sum (A i) (fun j => smooth_empty_split (hsplit i j))
  refine ⟨g,hg.contDiffOn,fun v => ?_⟩
  exact (DFunLike.congr_fun eq v).trans (hg' v)

lemma zero_symbol (X : Opens (E n)) (m : ℝ) : IsSymbol (X : Set (E n)) m 0 := by
  have hz (ds : List (E n × E n)) : partials ds (0 : Sym n) = 0 := by
    induction ds with
    | nil => rfl
    | cons v ds ih =>
      funext p
      change fderiv ℝ (partials ds (0 : Sym n)) p v = 0
      rw [ih]
      simp
  refine ⟨X.isOpen,contDiffOn_const,fun K _ _ α β => ⟨0,le_rfl,fun x _ ξ => ?_⟩⟩
  simp [JointExpansions.AN19.mixed,hz]

lemma zero_principal (X : Opens (E n)) (m : ℝ) : PrincipalHomogeneous (X : Set (E n)) m 0 0 := by
  obtain ⟨χ,hχ⟩ := KernelLimit.exists_cutoff n
  obtain ⟨R,hR⟩ := hχ.2.1.isCompact.exists_bound_of_continuousOn
    (continuous_id.continuousOn)
  have hc : SymbolCutoff (fun t => 1 - χ t) := by
    refine ⟨contDiff_const.sub hχ.1,?_,R,fun t ht => ?_⟩
    · filter_upwards [hχ.2.2] with t he
      simp [he]
    · change 1 - χ t = 1
      rw [image_eq_zero_of_notMem_tsupport (fun he => (ht.not_ge (hR t he))),sub_zero]
  refine ⟨_,fun _ => 0,⟨zero_symbol X _,hc,fun j => ⟨?_,contDiffOn_const⟩,?_⟩,
    fun _ _ _ _ => rfl⟩
  · intro x hx ξ hn s hs
    simp
  · intro d hd
    have eq : remainderSym (0 : Sym n) (fun t => 1 - χ t) (fun _ => 0) d = 0 := by
      funext p
      simp [remainderSym]
    rw [eq]
    exact zero_symbol _ _

lemma smooth_classical {K : AN19.Kernel X} (hk : IsSmoothingKernel K) (m : ℝ) :
    IsClassicalPsi m K ∧ ∀ z : E n × E n, z.1 ∈ X → Change.PrincipalAt K m z.1 z.2 0 := by
  have h0 : HasLocalLeftSymbol X m K 0 := by
    refine ⟨K,⟨le_rfl,fun _ => rfl⟩,zero_symbol X _,0,?_,by simpa using hk⟩
    intro χ _ v
    simp [kernelPairing,cutoffKernel,inverseFourier]
  have hp := zero_principal X m
  refine ⟨⟨ProperCalculus.psi_of_smooth hk m, fun x hx => ⟨X,hx,0,h0,?_⟩⟩,
    fun z hz => ⟨X,0,0,hz,h0,hp,rfl⟩⟩
  obtain ⟨χ,b,hb,_⟩ := hp
  exact ⟨χ,b,hb⟩

theorem normal_empty (hc : Composition.Expected.compose) (h : Hyp F C m)
    (he : relevant F = ∅) : ∃ K, Result F C m K := by
  obtain ⟨K,hk⟩ := normal_exists F
  obtain ⟨hp,hs⟩ := smooth_classical (smooth_of_no_matches hc hk h he)
    (2*m + ((l : ℝ)-n)/2)
  refine ⟨K,hk,hp,fun z hz _ => ⟨0,?_,by simpa using hs z hz,?_⟩⟩
  · refine ⟨0,Fin.elim0,fun i => Fin.elim0 i,?_,by simp⟩
    simp [he]
  · rintro ⟨c,hc',_⟩
    rw [he] at hc'
    exact hc'.elim

/-- If the data dimension is smaller, there are no active critical
points. The smoothing kernel still has the prescribed real order. -/
theorem normal_lower_dimension (hc : Composition.Expected.compose) (h : Hyp F C m)
    (hd : l < n) : ∃ K, Result F C m K := by
  apply normal_empty hc h
  apply Set.eq_empty_of_forall_notMem
  intro c hc'
  obtain ⟨j,q,hq,rfl⟩ := Set.mem_iUnion.mp hc'
  exact hd.not_ge (Sheet.dimension (h.immersed j q hq))

end JointExpansions.AN19.Bolker

namespace JointExpansions.AN19.Bolker.Clean
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000
open Module Conversion FioLimits Matching AN15
open private unpack unpackOnto unpackSmooth from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.MatchingPhase
variable {n l N M : ℕ} {X : Opens (E n)} {Y : Opens (E l)}
  {L : Coordinates N M l} {b : E l} {u : Point n n N M l}

def tangent (L : Coordinates N M l) (b : E l) (f : Leg n l N → ℝ)
    (g : Leg l n M → ℝ) (u : Point n n N M l) :=
  ⨅ h : Block N M l, LinearMap.ker
    (fderiv ℝ (fun v => equations L b f g v h) u).toLinearMap

lemma legs (b : E l) (hu : (L u.2).1 ≠ 0) :
    DifferentiableAt ℝ (Matching.left L b (x := n) (w := n)) u ∧
    DifferentiableAt ℝ (Matching.right L b (x := n) (w := n)) u ∧
    ∀ z, let a := fderiv ℝ (Matching.left L b) u z
         let c := fderiv ℝ (Matching.right L b) u z
         a.1.2 = c.1.1 ∧ (a = 0 → c = 0 → z = 0) := by
  have d := hasFDerivAt_id (𝕜 := ℝ) u
  have e := ((unpackSmooth L b hu).differentiableAt (by simp)).hasFDerivAt.comp u d.snd
  have a := (d.fst.fst.prodMk e.snd.snd).prodMk e.fst
  have c := (e.snd.snd.prodMk d.fst.snd).prodMk e.snd.fst
  refine ⟨a.differentiableAt,c.differentiableAt,fun z => ?_⟩
  have ha : fderiv ℝ (Matching.left L b) u z =
      ((z.1.1,(fderiv ℝ (unpack L b) u.2 z.2).2.2),(fderiv ℝ (unpack L b) u.2 z.2).1) :=
    DFunLike.congr_fun a.fderiv z
  have hc : fderiv ℝ (Matching.right L b) u z =
      (((fderiv ℝ (unpack L b) u.2 z.2).2.2,z.1.2),(fderiv ℝ (unpack L b) u.2 z.2).2.1) :=
    DFunLike.congr_fun c.fderiv z
  dsimp only
  rw [ha,hc]
  refine ⟨rfl,fun h k => ?_⟩
  have inj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (fderiv ℝ (unpack L b) u.2).toLinearMap) (by simp [Block,E,Nat.add_assoc])).mpr (unpackOnto L b hu)
  have x := congrArg (fun v => v.1.1) h
  have y := congrArg (fun v => v.1.2) k
  have w := congrArg (fun v => v.1.2) h
  have s := congrArg Prod.snd h
  have t := congrArg Prod.snd k
  refine Prod.ext (Prod.ext x y) (inj ?_)
  rw [Prod.snd_zero, map_zero]
  exact Prod.ext s (Prod.ext t w)

variable {f : Leg n l N → ℝ} {g : Leg l n M → ℝ}

lemma linearize (hu : (L u.2).1 ≠ 0)
    (hf : ContDiffAt ℝ ∞ f (Matching.left L b u))
    (hg : ContDiffAt ℝ ∞ g (Matching.right L b u))
    (h : Block N M l) :
    DifferentiableAt ℝ (fun v => equations L b f g v h) u ∧
    ∀ z, fderiv ℝ (fun v => equations L b f g v h) u z =
      hess f (Matching.left L b u) (fderiv ℝ (Matching.left L b) u z) ((0,h.2.2),h.1) +
      hess g (Matching.right L b u) (fderiv ℝ (Matching.right L b) u z) ((h.2.2,0),h.2.1) := by
  obtain ⟨a,c,_⟩ := legs b hu
  have d := ((hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have e := ((hg.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have r := ((d.comp u a.hasFDerivAt).clm_apply
    (hasFDerivAt_const (((0 : E n),h.2.2),h.1) u)).add
    ((e.comp u c.hasFDerivAt).clm_apply (hasFDerivAt_const ((h.2.2,(0 : E n)),h.2.1) u))
  refine ⟨r.differentiableAt,fun z => (DFunLike.congr_fun r.fderiv z).trans ?_⟩
  simp [hess]

lemma left_injective (hu : (L u.2).1 ≠ 0)
    (hf : ContDiffAt ℝ ∞ f (Matching.left L b u))
    (hg : ContDiffAt ℝ ∞ g (Matching.right L b u))
    (hi : Immersion g (Matching.right L b u)) (z : Point n n N M l)
    (hz : z ∈ tangent L b f g u)
    (ha : fderiv ℝ (Matching.left L b) u z = 0) : z = 0 := by
  simp only [tangent,Submodule.mem_iInf,LinearMap.mem_ker,ContinuousLinearMap.coe_coe] at hz
  let c := fderiv ℝ (Matching.right L b) u z
  obtain ⟨hy,hinj⟩ := (legs b hu).2.2 z
  rw [ha] at hy
  have hc : Bolker.right (l := l) (c.1.2,c.2) = c :=
    Prod.ext (Prod.ext hy rfl) rfl
  have van (h : Block N M l) : hess g (Matching.right L b u) c ((h.2.2,0),h.2.1) = 0 := by
    have H := hz h
    rw [(linearize hu hf hg h).2 z,ha,map_zero,zero_apply,zero_add] at H
    exact H
  have zero := hi (c.1.2,c.2) (fun t => by rw [hc]; exact van (0,t,0))
    (fun y => by rw [hc]; exact van (0,0,y))
  apply hinj ha
  rw [zero,map_zero] at hc
  exact hc.symm

theorem tangent_bound (P : Patch X Y N) (hu : (L u.2).1 ≠ 0)
    (hp : Matching.left L b u ∈ criticalSet P.Ω P.φ)
    (hg : ContDiffAt ℝ ∞ g (Matching.right L b u))
    (hi : Immersion g (Matching.right L b u)) :
    finrank ℝ (tangent L b P.φ g u) ≤ n+l := by
  let q := Matching.left L b u
  let A := (ContinuousLinearMap.compL ℝ (E N) (Leg n l N) ℝ).flip
    (ContinuousLinearMap.inr ℝ (E n × E l) (E N))
  let G := fun p => A (fderiv ℝ P.φ p)
  let B := (ContinuousLinearMap.coeLM ℝ).comp (fderiv ℝ G q).toLinearMap
  have dim : finrank ℝ (LinearMap.ker B) = finrank ℝ (E n × E l) :=
    ((phaseGeometry P.rep.2.1).2.2.2 q hp).2.1
  have hf : ContDiffAt ℝ ∞ P.φ q :=
    P.rep.2.1.1.2.1.contDiffAt (P.rep.2.1.1.1.1.mem_nhds hp.1)
  have d : HasFDerivAt G (A.comp (hess P.φ q)) q :=
    A.hasFDerivAt.comp q ((hf.fderiv_right (m := ∞) (by simp)).differentiableAt
      (by simp)).hasFDerivAt
  let T := tangent L b P.φ g u
  let D := (fderiv ℝ (Matching.left L b) u).toLinearMap.comp T.subtype
  have mem (z : T) : D z ∈ LinearMap.ker B := by
    apply LinearMap.mem_ker.mpr
    ext t
    change fderiv ℝ G q (D z) t = 0
    rw [d.fderiv]
    have H := z.property
    simp only [T,tangent,Submodule.mem_iInf,LinearMap.mem_ker,ContinuousLinearMap.coe_coe] at H
    have ht := H (t,0,0)
    rw [(linearize hu hf hg _).2] at ht
    simpa only [show ((0 : E l), (0 : E n)) = 0 from rfl,
      show ((0 : E l × E n),(0 : E M)) = 0 from rfl,map_zero,add_zero] using! ht
  have inj : Function.Injective (D.codRestrict _ mem) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    exact Subtype.ext (left_injective hu hf hg hi z z.property (congrArg Subtype.val hz))
  have h := LinearMap.finrank_le_finrank_of_injective inj
  rw [dim] at h
  simpa [E] using h

/-- Any immersed family of matches of the expected dimension already
accounts for every solution to the linearized equations. -/
theorem tangent_range {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [FiniteDimensional ℝ D] {k : D → Point n n N M l} {p : D}
    (P : Patch X Y N) (hu : (L (k p).2).1 ≠ 0)
    (hp : Matching.left L b (k p) ∈ criticalSet P.Ω P.φ)
    (hg : ContDiffAt ℝ ∞ g (Matching.right L b (k p)))
    (hi : Immersion g (Matching.right L b (k p)))
    (dim : finrank ℝ D = n+l) (dk : DifferentiableAt ℝ k p)
    (inj : Function.Injective (fderiv ℝ k p))
    (hk : ∀ᶠ x in 𝓝 p, ∀ h, equations L b P.φ g (k x) h = 0) :
    LinearMap.range (fderiv ℝ k p).toLinearMap = tangent L b P.φ g (k p) := by
  have hf := P.rep.2.1.1.2.1.contDiffAt (P.rep.2.1.1.1.1.mem_nhds hp.1)
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨z,rfl⟩
    simp only [tangent,Submodule.mem_iInf,LinearMap.mem_ker,ContinuousLinearMap.coe_coe]
    intro h
    have d := (linearize hu hf hg h).1.hasFDerivAt.comp p dk.hasFDerivAt
    have e : (fun _ : D => (0 : ℝ)) =ᶠ[𝓝 p]
        (fun v => equations L b P.φ g v h) ∘ k := hk.mono fun x hx => (hx h).symm
    exact DFunLike.congr_fun ((d.congr_of_eventuallyEq e).unique
      (hasFDerivAt_const (0 : ℝ) p)) z
  · rw [LinearMap.finrank_range_of_inj (f := (fderiv ℝ k p).toLinearMap) inj,dim]
    exact tangent_bound P hu hp hg hi

lemma from_legs (P : Patch X Y N) (Q : Patch Y X M)
    (hp : Matching.left L b u ∈ criticalSet P.Ω P.φ)
    (hq : Matching.right L b u ∈ criticalSet Q.Ω Q.φ)
    (he : (lift P (Matching.left L b u)).2 = (lift Q (Matching.right L b u)).1)
    (h : Block N M l) : equations L b P.φ Q.φ u h = 0 := by
  have a := (Sheet.lift_derivatives P hp.1).2.1 h.2.2
  rw [he,(Sheet.lift_derivatives Q hq.1).1] at a
  have p := hp
  have q := hq
  rw [(phaseGeometry P.rep.2.1).2.1] at p
  rw [(phaseGeometry Q.rep.2.1).2.1] at q
  have x : fderiv ℝ P.φ (Matching.left L b u) (0,h.1) = 0 := DFunLike.congr_fun p.2 h.1
  have y : fderiv ℝ Q.φ (Matching.right L b u) (0,h.2.1) = 0 := DFunLike.congr_fun q.2 h.2.1
  unfold equations
  rw [show (((0 : E n),h.2.2),h.1) = (((0 : E n),h.2.2),(0 : E N)) + (0,h.1) by simp,
      show ((h.2.2,(0 : E n)),h.2.1) = ((h.2.2,(0 : E n)),(0 : E M)) + (0,h.2.1) by simp,
      map_add,map_add,x,y,add_zero,add_zero,a,add_neg_cancel]

def joinLegs (L : Coordinates N M l) (b : E l) (p : Space l n N) (q : Space l n M) :
    Point n n N M l :=
  ((p.1.2,q.1.2),L.symm (encode b (p.2,q.2,p.1.1)))

lemma join_inverse (b : E l) (hu : (L u.2).1 ≠ 0) :
    joinLegs L b (Adjoint.flipPoint n l N (Matching.left L b u)) (Matching.right L b u) = u := by
  change (u.1,L.symm (encode b (decode b (L u.2)))) = u
  rw [(Matching.change b _ (by unfold radius; positivity)).2.1,L.symm_apply_apply]

lemma join_match (P : Patch Y X N) (Q : Patch Y X M)
    (L : Coordinates N M l) (b : E l) {p q}
    (hp : p ∈ criticalSet P.Ω P.φ) (hq : q ∈ criticalSet Q.Ω Q.φ)
    (he : lift P p = lift Q q) :
    Matching.right L b (joinLegs L b p q) = q ∧
    (∀ h, equations L b (Adjoint.patch P).φ Q.φ (joinLegs L b p q) h = 0) ∧
    outer L b (Adjoint.patch P).φ Q.φ (joinLegs L b p q) = diagCov (lift Q q).2 := by
  have hn := (P.rep.2.1.1.1.2 p hp.1).1
  have hy : p.1.1 = q.1.1 := congrArg (fun a => a.1.1) he
  have dec := (Matching.change b (p.2,q.2,p.1.1) (by unfold radius; dsimp; positivity)).1
  have ha : Matching.left L b (joinLegs L b p q) = ((p.1.2,p.1.1),p.2) := by
    simp only [Matching.left,joinLegs,L.apply_symm_apply,dec]
    rfl
  have hb : Matching.right L b (joinLegs L b p q) = q := by
    simp only [Matching.right,joinLegs,L.apply_symm_apply,dec]
    rw [hy]
    rfl
  have hp' : Matching.left L b (joinLegs L b p q) ∈
      criticalSet (Adjoint.patch P).Ω (Adjoint.patch P).φ := by
    rw [ha]
    refine ⟨hp.1,fun j => ?_⟩
    change phasePartial (Adjoint.phase P.φ) j _ = 0
    rw [Adjoint.phase_partial,Pi.neg_apply,neg_eq_zero]
    exact hp.2 j
  have hq' : Matching.right L b (joinLegs L b p q) ∈ criticalSet Q.Ω Q.φ := hb.symm ▸ hq
  have em := from_legs _ _ hp' hq' (by
    rw [ha,hb,Adjoint.lift_swap]
    exact congrArg Prod.fst he)
  refine ⟨hb,em,?_⟩
  have eo := (matching_legs _ _ L b _ hp'.1 hq'.1 em).2.2.2
  rw [eo,ha,hb,Adjoint.lift_swap]
  have ex : p.1.2 = q.1.2 := congrArg (fun a => a.2.1) he
  change ((p.1.2,q.1.2),(lift P p).2.2.coprod (-(lift Q q).2.2)) = _
  rw [he,ex]
  rfl

lemma join_smooth (L : Coordinates N M l) (b : E l) {p : Space l n N} {q : Space l n M}
    (hp : p.2 ≠ 0) :
    ContDiffAt ℝ ∞ (fun v => joinLegs L b v.1 v.2) (p,q) := by
  have hr : ContDiffAt ℝ ∞ (fun v : Space l n N × Space l n M =>
      radius (v.1.2,v.2.2,v.1.1.1)) (p,q) :=
    ((contDiffAt_fst.snd.norm_sq ℝ).add (contDiffAt_snd.snd.norm_sq ℝ)).sqrt
      (by dsimp; positivity)
  exact (contDiffAt_fst.fst.snd.prodMk contDiffAt_snd.fst.snd).prodMk
    (L.symm.contDiff.contDiffAt.comp _ (contDiffAt_fst.snd.prodMk
      (contDiffAt_snd.snd.prodMk (hr.smul (contDiffAt_fst.fst.fst.sub contDiffAt_const)))))

variable {r : ℕ} {F : Family Y X r} {C : Set (Rel l n)} {m : ℝ}

/-- The relation coordinates give actual matches of the original phases,
with an ambient retraction and the prescribed diagonal projection. -/
theorem parametrize (hatlas : FiberAtlas.Expected.exists_integral) (h : Hyp F C m) (i j : Fin r)
    (L : Coordinates (F.N i) (F.N j) l) (b : E l)
    (u : Point n n (F.N i) (F.N j) l)
    (hu : Composition.Relevant (Adjoint.patch (F.P i)) (F.P j) L b u) :
    let P := Adjoint.patch (F.P i)
    let Q := F.P j
    ∃ (k : Param l n → Point n n (F.N i) (F.N j) l)
      (R : Point n n (F.N i) (F.N j) l → Param l n) (p : Param l n),
      k p = u ∧ (∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ k x) ∧ (∀ᶠ v in 𝓝 u, ContDiffAt ℝ ∞ R v) ∧
      (∀ᶠ x in 𝓝 p, R (k x) = x ∧ (∀ w, equations L b P.φ Q.φ (k x) w = 0) ∧
        outer L b P.φ Q.φ (k x) = diagCov (object x.1)) ∧
      ∀ᶠ v in 𝓝 u, (∀ w, equations L b P.φ Q.φ v w = 0) → k (R v) = v := by
  obtain ⟨c,_,ha,hb,_⟩ := relevant_diagonal h i j L b u hu
  obtain ⟨g,I,eg,hg,hI⟩ := Sheet.object_coordinates hatlas h ha
  obtain ⟨A,eA,dA,rA,sA⟩ := Sheet.inverse h ha
  obtain ⟨B,eB,dB,rB,sB⟩ := Sheet.inverse h hb
  let p : Param l n := (Sheet.unobject n c.2,I c)
  let k := fun x : Param l n => joinLegs L b (A (g x).1) (B (g x).1)
  let J := fun v : Point n n (F.N i) (F.N j) l => lift (F.P j) (Matching.right L b v)
  let R := fun v => (Sheet.unobject n (J v).2,I (J v))
  have hn : (L u.2).1 ≠ 0 := hu.1.2.1
  have eu : k p = u := by
    unfold k p
    rw [eg,eA,eB,join_inverse b hn]
  have dg : ContDiffAt ℝ ∞ g p := hg.self_of_nhds.1
  have gt : Tendsto g (𝓝 p) (𝓝 c) := eg ▸ dg.continuousAt.tendsto
  have hl := (legs b hn).1.continuousAt
  have hr := (legs b hn).2.1.continuousAt
  have hJ : J u = c := hb.2
  have jt : Tendsto J (𝓝 u) (𝓝 c) := by
    rw [← hJ]
    exact (Sheet.lift_smooth (F.P j) hb.1.1.1).continuousAt.comp hr
  refine ⟨k,R,p,eu,?_,?_,?_,?_⟩
  · have tg := (continuous_fst.tendsto c).comp gt
    filter_upwards [hg,tg.eventually dA,tg.eventually dB,gt.eventually sA] with x hx da db ax
    have nz := ((F.P i).rep.2.1.1.1.2 _ (ax hx.2.1).1.1).1
    exact (join_smooth L b nz).comp x ((da.comp x hx.1.fst).prodMk (db.comp x hx.1.fst))
  · filter_upwards [hr ((F.P j).rep.2.1.1.1.1.mem_nhds hu.2.1.1),
      hl.snd.eventually_ne hn] with v hv vn
    have dr : ContDiffAt ℝ ∞ (Matching.right L b) v := by
      have d := (unpackSmooth L b (t := v.2) vn).comp v contDiffAt_snd
      exact (d.snd.snd.prodMk contDiffAt_fst.snd).prodMk d.snd.fst
    have dj : ContDiffAt ℝ ∞ J v := (Sheet.lift_smooth (F.P j) hv).comp v dr
    exact ((Sheet.unobject n).contDiff.contDiffAt.comp _ dj.snd).prodMk (I.contDiff.contDiffAt.comp _ dj)
  · filter_upwards [hg,gt.eventually sA,gt.eventually sB] with x hx a b'
    obtain ⟨a₁,a₂⟩ := a hx.2.1
    obtain ⟨b₁,b₂⟩ := b' hx.2.1
    obtain ⟨e,he,ho⟩ := join_match _ _ L b a₁ b₁ (a₂.trans b₂.symm)
    have ej : J (k x) = g x := (congrArg (lift (F.P j)) e).trans b₂
    refine ⟨?_,he,ho.trans (congrArg diagCov ((congrArg Prod.snd b₂).trans hx.2.2.1))⟩
    unfold R
    rw [ej,hx.2.2.1,Sheet.unobject_object,hx.2.2.2]
  · have ht := (Adjoint.flipPoint n l (F.N i)).continuous.continuousAt.comp hl
    filter_upwards [ht.eventually rA,hr.eventually rB,jt.eventually hI,
      hl ((Adjoint.patch (F.P i)).rep.2.1.1.1.1.mem_nhds hu.1.1),
      hr ((F.P j).rep.2.1.1.1.1.mem_nhds hu.2.1.1),
      hr.eventually (eventually_nhdsWithin_iff.mp (h.germs j _ hb.1)),
      hl.snd.eventually_ne hn] with v va vb vi vp vq vc vn he
    obtain ⟨v₁,v₂,ve,_⟩ := matching_legs _ _ L b v vp vq he
    rw [Adjoint.lift_swap] at ve
    have av := va (Adjoint.critical v₁)
    have bv := vb v₂
    have egv : g (R v) = J v := vi (vc v₂)
    have ea : A (J v).1 = _ := (congrArg A ve.symm).trans av
    unfold k
    rw [egv,ea,show B (J v).1 = _ from bv]
    exact join_inverse b vn

theorem embedded_of_chart {D H : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [FiniteDimensional ℝ D] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {S : Set H} {p : D} {k : D → H} {R : H → D} {d : ℕ}
    (dim : finrank ℝ D = d)
    (hk : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ k x ∧ k x ∈ S ∧ R (k x) = x)
    (hr : ∀ᶠ v in 𝓝 (k p), ContDiffAt ℝ ∞ R v ∧ (v ∈ S → k (R v) = v)) :
    EmbeddedPatchAt S (k p) d (LinearMap.range (fderiv ℝ k p).toLinearMap) := by
  let A : E d ≃L[ℝ] D := (LinearEquiv.ofFinrankEq (E d) D
    (by simp [E,dim])).toContinuousLinearEquiv
  let U := interior {x | ContDiffAt ℝ ∞ k x ∧ k x ∈ S ∧ R (k x) = x}
  have pu : p ∈ U := mem_interior_iff_mem_nhds.mpr hk
  let V := interior {v | ContDiffAt ℝ ∞ R v ∧ (v ∈ S → k (R v) = v) ∧ R v ∈ U}
  have hv : k p ∈ V := by
    apply mem_interior_iff_mem_nhds.mpr
    have h := hr.self_of_nhds.1.continuousAt
    have h' : R (k p) ∈ U := hk.self_of_nhds.2.2.symm ▸ pu
    filter_upwards [hr,h (isOpen_interior.mem_nhds h')] with v ha hb
    exact ⟨ha.1,ha.2,hb⟩
  let W := interior (U ∩ k ⁻¹' V)
  have hw (x) (hx : x ∈ W) : ContDiffAt ℝ ∞ k x ∧ k x ∈ S ∧ R (k x) = x :=
    by
      have h : x ∈ U := (show x ∈ U ∩ k ⁻¹' V from interior_subset hx).1
      exact (interior_subset h : x ∈ {x | ContDiffAt ℝ ∞ k x ∧ k x ∈ S ∧ R (k x) = x})
  refine ⟨A ⁻¹' W,V,k ∘ A,A.symm ∘ R,isOpen_interior.preimage A.continuous,
    isOpen_interior,hv,hk.self_of_nhds.2.1,?_,?_,?_,?_,?_⟩
  · exact fun x hx => ((hw _ hx).1.comp x A.contDiff.contDiffAt).contDiffWithinAt
  · intro v hv'
    have h : ContDiffAt ℝ ∞ R v := (interior_subset hv').1
    exact (A.symm.contDiff.contDiffAt.comp v h).contDiffWithinAt
  · ext v
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨(show A x ∈ U ∩ k ⁻¹' V from interior_subset hx).2,(hw _ hx).2.1⟩
    · rintro ⟨hv',hs⟩
      have e : k (R v) = v := (interior_subset hv').2.1 hs
      have h : R v ∈ U := (interior_subset hv').2.2
      refine ⟨A.symm (R v),?_,by simp [e]⟩
      change A (A.symm (R v)) ∈ W
      rw [A.apply_symm_apply]
      apply mem_interior_iff_mem_nhds.mpr
      have hc : ContDiffAt ℝ ∞ k (R v) := (interior_subset h).1
      exact inter_mem (isOpen_interior.mem_nhds h)
        (hc.continuousAt (isOpen_interior.mem_nhds (e.symm ▸ hv')))
  · intro x hx
    simp only [Function.comp_apply,(hw (A x) hx).2.2,A.symm_apply_apply]
  · simp only [Function.comp_apply,hk.self_of_nhds.2.2]
    rw [fderiv_comp _ (by
      rw [A.apply_symm_apply]
      exact hk.self_of_nhds.1.differentiableAt (by simp))
      A.differentiable.differentiableAt,A.apply_symm_apply,A.fderiv]
    ext v
    exact ⟨fun ⟨x,hx⟩ => ⟨A x,hx⟩,fun ⟨x,hx⟩ =>
      ⟨A.symm x,by change fderiv ℝ k p (A (A.symm x)) = v; rw [A.apply_symm_apply]; exact hx⟩⟩

def diagonal (n : ℕ) : (E n × E n) →L[ℝ] Mixed.Cot (E n × E n) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => diagCov (object x)
    map_add' := by
      intro x y
      apply Prod.ext
      · rfl
      · apply ContinuousLinearMap.ext
        intro w
        simp [diagCov,object]
        ring
    map_smul' := by
      intro a x
      apply Prod.ext
      · rfl
      · apply ContinuousLinearMap.ext
        intro w
        simp [diagCov,object,mul_add] }

lemma diagonal_injective (n : ℕ) : Function.Injective (diagonal n) := by
  intro x y he
  have h : (object x).2 = (object y).2 := by
    apply ContinuousLinearMap.ext
    intro w
    have e := congrArg (fun z => z.2 (w,0)) he
    change (diagCov (object x)).2 (w,0) = (diagCov (object y)).2 (w,0) at e
    simpa [diagCov] using e
  exact Prod.ext (congrArg (fun z => z.1.1) he) ((InnerProductSpace.toDual ℝ (E n)).injective h)

lemma outer_diff (P : Patch X Y N) (Q : Patch Y X M)
    (hp : Matching.left L b u ∈ P.Ω) (hq : Matching.right L b u ∈ Q.Ω) :
    DifferentiableAt ℝ (outer L b P.φ Q.φ) u := by
  have hn : (L u.2).1 ≠ 0 := (P.rep.2.1.1.1.2 _ hp).1
  have a := (((phaseGeometry P.rep.2.1).2.2.1.contDiffAt
    (P.rep.2.1.1.1.1.mem_nhds hp)).snd.differentiableAt (by simp)).comp u (legs b hn).1
  have c := (((phaseGeometry Q.rep.2.1).2.2.1.contDiffAt
    (Q.rep.2.1.1.1.1.mem_nhds hq)).snd.differentiableAt (by simp)).comp u (legs b hn).2.1
  let A := (ContinuousLinearMap.inl ℝ (E n) (E l)).comp (ContinuousLinearMap.fst ℝ (E n) (E n))
  let B := (ContinuousLinearMap.inr ℝ (E l) (E n)).comp (ContinuousLinearMap.snd ℝ (E n) (E n))
  have e : outer L b P.φ Q.φ = fun v => (v.1,
      (phaseLift P.φ (Matching.left L b v)).2.comp A +
      (phaseLift Q.φ (Matching.right L b v)).2.comp B) := by
    funext v
    exact Prod.ext rfl (ContinuousLinearMap.ext fun _ => rfl)
  rw [e]
  exact differentiableAt_fst.prodMk ((a.clm_comp (differentiableAt_const A)).add
    (c.clm_comp (differentiableAt_const B)))

lemma isotropic (v : Mixed.Cot (E n × E n))
    (hv : v ∈ LinearMap.range (diagonal n).toLinearMap)
    (w : Mixed.Cot (E n × E n))
    (hw : w ∈ LinearMap.range (diagonal n).toLinearMap) :
    v.2 w.1 - w.2 v.1 = 0 := by
  obtain ⟨x,rfl⟩ := hv
  obtain ⟨y,rfl⟩ := hw
  change (diagCov (object x)).2 (diagCov (object y)).1 -
    (diagCov (object y)).2 (diagCov (object x)).1 = 0
  simp [diagCov]

lemma diagonal_patch {Λ : Set (Mixed.Cot (E n × E n))} {z : E n × E n}
    (hs : Λ ⊆ Set.range (diagonal n)) (hz : ∀ᶠ x in 𝓝 z, diagonal n x ∈ Λ) :
    EmbeddedPatchAt Λ (diagonal n z) (finrank ℝ (E n × E n))
      (LinearMap.range (diagonal n).toLinearMap) := by
  obtain ⟨B,hB⟩ := (diagonal n).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (diagonal_injective n))
  let R := B.toContinuousLinearMap
  have e (x) : R (diagonal n x) = x := DFunLike.congr_fun hB x
  have d := embedded_of_chart (k := diagonal n) (R := R) (S := Λ) (p := z) rfl
    (hz.mono fun x hx => ⟨(diagonal n).contDiff.contDiffAt,hx,e x⟩)
    (Eventually.of_forall fun v => ⟨R.contDiff.contDiffAt,fun hv => by
      obtain ⟨x,rfl⟩ := hs hv
      rw [e]⟩)
  rw [ContinuousLinearMap.fderiv] at d
  exact d

end JointExpansions.AN19.Bolker.Clean

namespace JointExpansions.AN19.Bolker.Clean
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000
open Module Conversion FioLimits Matching AN15
open private decode_scale from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.MatchingPhase
open private scaleDiff from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PhaseGeometry
variable {n l r N M : ℕ} {X : Opens (E n)} {Y : Opens (E l)}
  {F : Family Y X r} {C : Set (Rel l n)} {m : ℝ}
  {P : Patch X Y N} {Q : Patch Y X M} {L : Coordinates N M l} {b : E l}
  {u : Point n n N M l} {s : ℝ}

lemma immersion_near {φ : Space l n M → ℝ} {q : Space l n M}
    (sm : ContDiffAt ℝ ∞ φ q) (hi : Immersion φ q) :
    ∀ᶠ v in 𝓝 q, Immersion φ v := by
  let A := (ContinuousLinearMap.compL ℝ (U l M) (Space l n M) ℝ).flip Bolker.left
  let D := fun v => A.comp ((hess φ v).comp Bolker.right)
  have inj : Function.Injective (D q) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    apply hi
    · intro w
      exact DFunLike.congr_fun hx (0,w)
    · intro y
      exact DFunLike.congr_fun hx (y,0)
  have hc : ContinuousAt D q := continuousAt_const.clm_comp
    (((sm.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞)
      (by simp)).continuousAt.clm_comp continuousAt_const)
  filter_upwards [hc (ContinuousLinearMap.isOpen_injective.mem_nhds inj)] with v hv x hx hy
  apply hv
  rw [map_zero]
  apply ContinuousLinearMap.ext
  rintro ⟨y,w⟩
  change hess φ v (Bolker.right x) ((y,0),w) = 0
  rw [show (((y,(0 : E n)),w) : Space l n M) = ((y,0),0) + (0,w) by simp,
    map_add,hx,hy,add_zero]

def dilate {A B : Type} [SMul ℝ B] (s : ℝ) (u : A × B) : A × B := (u.1,s • u.2)

lemma hess_scale {q : Space l n M} (hq : q ∈ Q.Ω) (hs : 0 < s)
    (v w : Space l n M) :
    hess Q.φ (dilate s q) (dilate s v) (dilate s w) = s * hess Q.φ q v w := by
  let S := (ContinuousLinearMap.fst ℝ (E l × E n) (E M)).prod
    (s • ContinuousLinearMap.snd ℝ (E l × E n) (E M))
  have d (x) (hx : x ∈ Q.Ω) :=
    (((Q.rep.2.1.1.2.1.contDiffAt (Q.rep.2.1.1.1.1.mem_nhds hx)).fderiv_right
      (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have a := ((d (S q) ((Q.rep.2.1.1.1.2 q hq).2 s hs)).comp q S.hasFDerivAt).clm_apply
    (hasFDerivAt_const (S w) q)
  have c := ((d q hq).clm_apply (hasFDerivAt_const w q)).const_smul s
  have e : (fun p => fderiv ℝ Q.φ (S p) (S w)) =ᶠ[𝓝 q]
      fun p => s • fderiv ℝ Q.φ p w := by
    filter_upwards [Q.rep.2.1.1.1.1.mem_nhds hq] with p hp
    exact scaleDiff Q.rep.2.1.1 hp hs w
  have H := DFunLike.congr_fun (a.unique (c.congr_of_eventuallyEq e)) v
  simpa [S,hess,dilate] using H

lemma immersion_scale {q : Space l n M} (hq : q ∈ Q.Ω) (hs : 0 < s)
    (hi : Immersion Q.φ q) : Immersion Q.φ (dilate s q) := by
  rintro ⟨x,t⟩ ht hy
  let v : V n M := (x,s⁻¹ • t)
  have e : dilate s (Bolker.right (l := l) v) = Bolker.right (x,t) := by
    simp [v,dilate,Bolker.right,smul_inv_smul₀ hs.ne']
  have h : v = 0 := by
    apply hi
    · intro w
      have a := hess_scale hq hs (Bolker.right v) (0,w)
      rw [e,show dilate s (0,w) = ((0,s • w) : Space l n M) from rfl,ht] at a
      exact (mul_eq_zero.mp a.symm).resolve_left hs.ne'
    · intro y
      have a := hess_scale hq hs (Bolker.right v) ((y,0),0)
      rw [e,show dilate s ((y,0),0) = (((y,0),0) : Space l n M) by simp [dilate],hy] at a
      exact (mul_eq_zero.mp a.symm).resolve_left hs.ne'
  simpa [v,dilate,smul_inv_smul₀ hs.ne'] using congrArg (dilate s) h

section Dilation
variable {A B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]

lemma dilate_smooth [NormedAddCommGroup A] [NormedSpace ℝ A] (s : ℝ) :
    ContDiff ℝ ∞ (dilate (A := A) (B := B) s) :=
  contDiff_fst.prodMk (contDiff_const.smul contDiff_snd)

lemma cancel_dilate (hs : 0 < s) (x : A × B) : dilate s⁻¹ (dilate s x) = x := by
  simp [dilate,inv_smul_smul₀ hs.ne']

lemma dilate_cancel (hs : 0 < s) (x : A × B) : dilate s (dilate s⁻¹ x) = x := by
  simp [dilate,smul_inv_smul₀ hs.ne']
end Dilation

lemma left_scale (L : Coordinates N M l) (b : E l) (hs : 0 < s) (u : Point n n N M l) :
    Matching.left L b (dilate s u) = dilate s (Matching.left L b u) := by
  simp only [Matching.left,dilate,map_smul,decode_scale b _ hs,Prod.smul_fst]

lemma right_scale (L : Coordinates N M l) (b : E l) (hs : 0 < s) (u : Point n n N M l) :
    Matching.right L b (dilate s u) = dilate s (Matching.right L b u) := by
  simp only [Matching.right,dilate,map_smul,decode_scale b _ hs,Prod.smul_fst,Prod.smul_snd]

def InDomain (P : Patch X Y N) (Q : Patch Y X M) (L : Coordinates N M l)
    (b : E l) (u : Point n n N M l) :=
  Matching.left L b u ∈ P.Ω ∧ Matching.right L b u ∈ Q.Ω

lemma InDomain.near (h : InDomain P Q L b u) :
    ∀ᶠ v in 𝓝 u, InDomain P Q L b v := by
  obtain ⟨a,c,_⟩ := legs b (L := L) (u := u) (P.rep.2.1.1.1.2 _ h.1).1
  exact Filter.inter_mem (a.continuousAt (P.rep.2.1.1.1.1.mem_nhds h.1))
    (c.continuousAt (Q.rep.2.1.1.1.1.mem_nhds h.2))

lemma InDomain.scale (h : InDomain P Q L b u) (hs : 0 < s) :
    InDomain P Q L b (dilate s u) := by
  unfold InDomain
  rw [left_scale L b hs,right_scale L b hs]
  exact ⟨(P.rep.2.1.1.1.2 _ h.1).2 _ hs,(Q.rep.2.1.1.1.2 _ h.2).2 _ hs⟩

lemma scale_equations (h : InDomain P Q L b u) (hs : 0 < s)
    (he : ∀ w, equations L b P.φ Q.φ u w = 0) :
    (∀ w, equations L b P.φ Q.φ (dilate s u) w = 0) ∧
    outer L b P.φ Q.φ (dilate s u) = dilate s (outer L b P.φ Q.φ u) := by
  constructor
  · rintro ⟨t,a,y⟩
    have e := he (s⁻¹ • t,s⁻¹ • a,y)
    have d := scaleDiff P.rep.2.1.1 h.1 hs ((0,y),s⁻¹ • t)
    have f := scaleDiff Q.rep.2.1.1 h.2 hs ((y,0),s⁻¹ • a)
    dsimp only at d f
    rw [smul_inv_smul₀ hs.ne'] at d f
    unfold equations
    rw [left_scale L b hs,right_scale L b hs]
    simp only [dilate,d,f,← mul_add]
    exact (congrArg (s * ·) e).trans (mul_zero s)
  · obtain ⟨hp,hq,_⟩ := matching_legs P Q L b u h.1 h.2 he
    have a := (((phaseGeometry P.rep.2.1).2.2.2 _ hp).2.2.2.1 s hs).2
    have c := (((phaseGeometry Q.rep.2.1).2.2.2 _ hq).2.2.2.1 s hs).2
    unfold outer
    rw [left_scale L b hs,right_scale L b hs]
    refine Prod.ext rfl (ContinuousLinearMap.ext fun w => ?_)
    simp [dilate,a,c,mul_add]

def Chart (P : Patch X Y N) (Q : Patch Y X M) (L : Coordinates N M l) (b : E l)
    (u : Point n n N M l) :=
  ∃ (k : Param l n → Point n n N M l) (R : Point n n N M l → Param l n) (p : Param l n),
    k p = u ∧ (∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ k x) ∧ (∀ᶠ v in 𝓝 u, ContDiffAt ℝ ∞ R v) ∧
    (∀ᶠ x in 𝓝 p, R (k x) = x ∧ (∀ w, equations L b P.φ Q.φ (k x) w = 0) ∧
      outer L b P.φ Q.φ (k x) = diagCov (object x.1)) ∧
    ∀ᶠ v in 𝓝 u, (∀ w, equations L b P.φ Q.φ v w = 0) → k (R v) = v

lemma Chart.near (h : Chart P Q L b u) :
    ∀ᶠ v in 𝓝 u, (∀ w, equations L b P.φ Q.φ v w = 0) → Chart P Q L b v := by
  obtain ⟨k,R,p,eq,hk,hr,hf,hb⟩ := h
  have e : R u = p := by rw [← eq]; exact hf.self_of_nhds.1
  have t : Tendsto R (𝓝 u) (𝓝 p) := e ▸ hr.self_of_nhds.continuousAt.tendsto
  filter_upwards [hb,t.eventually (eventually_eventually_nhds.mpr hk),
    eventually_eventually_nhds.mpr hr,t.eventually (eventually_eventually_nhds.mpr hf),
    eventually_eventually_nhds.mpr hb] with v hv a b' c d he
  exact ⟨k,R,R v,hv he,a,b',c,d⟩

def rescale (s : ℝ) (p : Param l n) : Param l n := (dilate s p.1,p.2)

lemma rescale_smooth (s : ℝ) : ContDiff ℝ ∞ (rescale (n := n) (l := l) s) :=
  ((dilate_smooth s).comp contDiff_fst).prodMk contDiff_snd

lemma rescale_cov (s : ℝ) (z : E n × E n) :
    dilate s (diagCov (object z)) = diagCov (object (dilate s z)) := by
  refine Prod.ext rfl (ContinuousLinearMap.ext fun w => ?_)
  simp [dilate,diagCov,object,mul_add]

lemma Chart.scale (h : Chart P Q L b u) (hd : InDomain P Q L b u) (hs : 0 < s) :
    Chart P Q L b (dilate s u) := by
  obtain ⟨k,R,p,eq,hk,hr,hf,hb⟩ := h
  have kt : Tendsto k (𝓝 p) (𝓝 u) := eq ▸ hk.self_of_nhds.continuousAt.tendsto
  have e : rescale s⁻¹ (rescale s p) = p := Prod.ext (cancel_dilate hs _) rfl
  have t : Tendsto (rescale s⁻¹) (𝓝 (rescale s p)) (𝓝 p) := by
    simpa only [e] using (rescale_smooth s⁻¹).continuous.tendsto (rescale s p)
  have a : Tendsto (dilate s⁻¹) (𝓝 (dilate s u)) (𝓝 u) := by
    simpa only [cancel_dilate hs] using (dilate_smooth s⁻¹).continuous.tendsto (dilate s u)
  refine ⟨dilate s ∘ k ∘ rescale s⁻¹,rescale s ∘ R ∘ dilate s⁻¹,rescale s p,
    by simp only [Function.comp_apply,e,eq],?_,?_,?_,?_⟩
  · filter_upwards [t.eventually hk] with x hx
    exact (dilate_smooth s).contDiffAt.comp x (hx.comp x (rescale_smooth s⁻¹).contDiffAt)
  · filter_upwards [a.eventually hr] with v hv
    exact (rescale_smooth s).contDiffAt.comp v (hv.comp v (dilate_smooth s⁻¹).contDiffAt)
  · filter_upwards [t.eventually hf,t.eventually (kt.eventually hd.near)] with x hx dx
    obtain ⟨he,ho⟩ := scale_equations dx hs hx.2.1
    simp only [Function.comp_apply,cancel_dilate hs,hx.1]
    refine ⟨Prod.ext (dilate_cancel hs _) rfl,he,?_⟩
    rw [ho,hx.2.2,rescale_cov]
    exact congrArg (fun z => diagCov (object z)) (dilate_cancel hs x.1)
  · filter_upwards [a.eventually hb,(hd.scale hs).near] with v hv dv he
    simp only [Function.comp_apply,show ∀ y : Param l n, rescale s⁻¹ (rescale s y) = y from
      fun y => Prod.ext (cancel_dilate hs _) rfl]
    rw [hv (scale_equations dv (inv_pos.mpr hs) he).1,dilate_cancel hs]

def Good (P : Patch X Y N) (Q : Patch Y X M) (L : Coordinates N M l) (b : E l)
    (u : Point n n N M l) : Prop :=
  InDomain P Q L b u ∧ ((∀ w, equations L b P.φ Q.φ u w = 0) →
    Chart P Q L b u ∧ Immersion Q.φ (Matching.right L b u) ∧ (outer L b P.φ Q.φ u).2 ≠ 0)

lemma Good.scale (h : Good P Q L b u) (hs : 0 < s) :
    Good P Q L b (dilate s u) := by
  refine ⟨h.1.scale hs,fun he => ?_⟩
  have e := (scale_equations (h.1.scale hs) (inv_pos.mpr hs) he).1
  rw [cancel_dilate hs] at e
  obtain ⟨c,i,z⟩ := h.2 e
  rw [right_scale L b hs,(scale_equations h.1 hs e).2]
  exact ⟨c.scale h.1 hs,immersion_scale h.1.2 hs i,smul_ne_zero hs.ne' z⟩

/-- The clean chart and immersion must hold at every solution of the
matching equations in the cone. Taking the interior permits nearby points
which are off support while keeping these conditions at all solutions. -/
def region (P : Patch X Y N) (Q : Patch Y X M) (L : Coordinates N M l) (b : E l) :=
  interior {u | Good P Q L b u}

lemma in_region (hu : u ∈ region P Q L b) : Good P Q L b u :=
  show u ∈ {v | Good P Q L b v} from interior_subset hu

lemma region_cone (P : Patch X Y N) (Q : Patch Y X M) (L : Coordinates N M l) (b : E l) :
    PhaseCone (region P Q L b) := by
  refine ⟨isOpen_interior,fun v hv => ⟨?_,fun a ha => ?_⟩⟩
  · have hn : (L v.2).1 ≠ 0 := (P.rep.2.1.1.1.2 _ (in_region hv).1.1).1
    intro e
    simp [e] at hn
  · change dilate a v ∈ interior _
    apply mem_interior_iff_mem_nhds.mpr
    have t : Tendsto (dilate a⁻¹) (𝓝 (dilate a v)) (𝓝 v) := by
      simpa only [cancel_dilate ha] using (dilate_smooth a⁻¹).continuous.tendsto (dilate a v)
    filter_upwards [t (isOpen_interior.mem_nhds hv)] with w hw
    have g := (in_region hw).scale ha
    rw [dilate_cancel ha] at g
    exact g

lemma covers (hatlas : FiberAtlas.Expected.exists_integral) (h : Hyp F C m) (i j : Fin r)
    (L : Coordinates (F.N i) (F.N j) l) (b : E l)
    (u : Point n n (F.N i) (F.N j) l)
    (hu : Composition.Relevant (Adjoint.patch (F.P i)) (F.P j) L b u) :
    u ∈ region (Adjoint.patch (F.P i)) (F.P j) L b := by
  let A := Adjoint.patch (F.P i)
  let B := F.P j
  have hd : InDomain A B L b u := ⟨hu.1.1,hu.2.1.1⟩
  have hc : Chart A B L b u := parametrize hatlas h i j L b u hu
  obtain ⟨_,hq,_,ho⟩ := matching_legs A B L b u hd.1 hd.2 hu.2.2
  have hi := h.immersed j _ ⟨hq,hu.2.1.2⟩
  have hg := B.rep.2.1.1.2.1.contDiffAt (B.rep.2.1.1.1.1.mem_nhds hq.1)
  have hr := (legs b (u := u) (L := L) hu.1.2.1).2.1.continuousAt
  have hn : (outer L b A.φ B.φ u).2 ≠ 0 := by
    rw [ho]
    intro e
    apply (B.legs _ ⟨hq,hu.2.1.2⟩).2
    apply ContinuousLinearMap.ext
    intro x
    have a := DFunLike.congr_fun e (0,x)
    simpa [lift] using a
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [hd.near,hc.near,hr.eventually (immersion_near hg hi),
    (outer_diff A B hd.1 hd.2).continuousAt.snd.eventually_ne hn] with v dv cv iv nv
  exact ⟨dv,fun he => ⟨cv he,iv,nv⟩⟩

def locus (P : Patch X Y N) (Q : Patch Y X M) (L : Coordinates N M l) (b : E l) :=
  matchingSet L b P.φ Q.φ (region P Q L b)

def outerImage (P : Patch X Y N) (Q : Patch Y X M) (L : Coordinates N M l) (b : E l) :=
  outer L b P.φ Q.φ '' locus P Q L b

/-- The chart law at its center places every match in the region on the
untwisted diagonal, including matches away from essential support. -/
lemma image_diagonal (P : Patch X Y N) (Q : Patch Y X M) (L : Coordinates N M l) (b : E l) :
    outerImage P Q L b ⊆ Set.range (diagonal n) := by
  rintro _ ⟨v,hv,rfl⟩
  obtain ⟨k,_,p,eq,_,_,hf,_⟩ := ((in_region hv.1).2 hv.2).1
  refine ⟨p.1,?_⟩
  rw [← eq]
  exact hf.self_of_nhds.2.2.symm

/-- The smooth chart parametrizes the full kernel of the linearized
matching equations at any match in the chosen open cone. -/
theorem matching_patch (hu : u ∈ locus P Q L b) :
    let T := tangent L b P.φ Q.φ u
    let d := finrank ℝ (E n × E n) + (l-n)
    finrank ℝ T = d ∧ EmbeddedPatchAt (locus P Q L b) u d T ∧
    ∃ (k : Param l n → Point n n N M l) (p : Param l n),
      k p = u ∧ ContDiffAt ℝ ∞ k p ∧ LinearMap.range (fderiv ℝ k p).toLinearMap = T ∧
      ∀ᶠ x in 𝓝 p, k x ∈ locus P Q L b ∧
        outer L b P.φ Q.φ (k x) = diagCov (object x.1) := by
  intro T d
  have hs := (region_cone P Q L b).1.mem_nhds hu.1
  have hd := (in_region hu.1).1
  obtain ⟨⟨k,R,p,eq,hk,hr,hf,hb⟩,hi,_⟩ := (in_region hu.1).2 hu.2
  have dk := hk.self_of_nhds
  have kt : Tendsto k (𝓝 p) (𝓝 u) := eq ▸ dk.continuousAt.tendsto
  have inj := Sheet.retract_inj dk (g := R) (by rw [eq]; exact hr.self_of_nhds)
    (hf.mono fun _ hx => hx.1)
  have hn : (L u.2).1 ≠ 0 := (P.rep.2.1.1.1.2 _ hd.1).1
  obtain ⟨hp,hq,_⟩ := matching_legs P Q L b u hd.1 hd.2 hu.2
  have hg := Q.rep.2.1.1.2.1.contDiffAt (Q.rep.2.1.1.1.1.mem_nhds hq.1)
  have le := Sheet.dimension hi
  have dim : finrank ℝ (Param l n) = n+l := by simp [Param,E]; omega
  have dim' : finrank ℝ (Param l n) = d := by simp [Param,d,E]
  have tr : LinearMap.range (fderiv ℝ k p).toLinearMap = T := by
    unfold T
    rw [← eq]
    exact tangent_range P (by rw [eq]; exact hn) (by rw [eq]; exact hp)
      (by rw [eq]; exact hg) (by rw [eq]; exact hi) dim (dk.differentiableAt (by simp))
      inj (hf.mono fun _ hx => hx.2.1)
  refine ⟨?_,?_,k,p,eq,dk,tr,?_⟩
  · rw [← tr,LinearMap.finrank_range_of_inj (f := (fderiv ℝ k p).toLinearMap) inj,dim']
  · rw [← tr,← eq]
    apply embedded_of_chart (R := R) dim'
    · filter_upwards [hk,hf,kt hs] with x hx ha hx'
      exact ⟨hx,⟨hx',ha.2.1⟩,ha.1⟩
    · rw [eq]
      filter_upwards [hr,hb] with v hv he
      exact ⟨hv,fun hv' => he hv'.2⟩
  · filter_upwards [hf,kt hs] with x hx hx'
    exact ⟨⟨hx',hx.2.1⟩,hx.2.2⟩

/-- In chart coordinates the outer projection forgets exactly the last
l − n variables. Its range on tangent vectors is the full diagonal. -/
theorem projection (hu : u ∈ locus P Q L b) :
    let T := tangent L b P.φ Q.φ u
    let D := (fderiv ℝ (outer L b P.φ Q.φ) u).toLinearMap.comp T.subtype
    LinearMap.range D = LinearMap.range (diagonal n).toLinearMap ∧
    finrank ℝ (LinearMap.ker D) = l-n := by
  intro T D
  obtain ⟨dim,_,k,p,eq,dk,tr,hk⟩ := matching_patch hu
  let O := outer L b P.φ Q.φ
  have e : O ∘ k =ᶠ[𝓝 p] (diagonal n) ∘ (ContinuousLinearMap.fst ℝ (E n × E n) (E (l-n))) :=
    hk.mono fun _ hx => hx.2
  have dO : DifferentiableAt ℝ O (k p) := by
    rw [eq]
    exact outer_diff P Q (in_region hu.1).1.1 (in_region hu.1).1.2
  have d := (dO.hasFDerivAt.comp p (dk.differentiableAt (by simp)).hasFDerivAt).unique
    ((((diagonal n).hasFDerivAt).comp p
      (ContinuousLinearMap.fst ℝ (E n × E n) (E (l-n))).hasFDerivAt).congr_of_eventuallyEq e)
  rw [eq] at d
  have hr : LinearMap.range D = LinearMap.range (diagonal n).toLinearMap := by
    ext v
    constructor
    · rintro ⟨x,rfl⟩
      obtain ⟨z,hz⟩ := (show x.val ∈ LinearMap.range (fderiv ℝ k p).toLinearMap by
        rw [tr]; exact x.property)
      refine ⟨z.1,?_⟩
      change diagonal n z.1 = fderiv ℝ O u x.val
      rw [← hz]
      exact DFunLike.congr_fun d.symm z
    · rintro ⟨x,rfl⟩
      refine ⟨⟨fderiv ℝ k p (x,0),?_⟩,DFunLike.congr_fun d (x,0)⟩
      unfold T
      rw [← tr]
      exact ⟨(x,0),rfl⟩
  refine ⟨hr,?_⟩
  have hd := D.finrank_range_add_finrank_ker
  rw [hr,LinearMap.finrank_range_of_inj (f := (diagonal n).toLinearMap)
    (diagonal_injective n),dim] at hd
  exact Nat.add_left_cancel hd

theorem image_patch (hu : u ∈ locus P Q L b) :
    let T := tangent L b P.φ Q.φ u
    let D := (fderiv ℝ (outer L b P.φ Q.φ) u).toLinearMap.comp T.subtype
    EmbeddedPatchAt (outerImage P Q L b)
      (outer L b P.φ Q.φ u) (finrank ℝ (E n × E n)) (LinearMap.range D) := by
  intro T D
  obtain ⟨_,_,k,p,eq,_,_,hk⟩ := matching_patch hu
  have e : outer L b P.φ Q.φ u = diagonal n p.1 := by
    rw [← eq]
    exact hk.self_of_nhds.2
  have hr : LinearMap.range D = LinearMap.range (diagonal n).toLinearMap :=
    (projection hu).1
  rw [hr,e]
  apply diagonal_patch (image_diagonal P Q L b)
  have t : Tendsto (fun z => (z,p.2)) (𝓝 p.1) (𝓝 p) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [t.eventually hk] with z hz
  exact ⟨_,hz.1,hz.2⟩

/-- The image is locally open in the diagonal. Homogeneity of the original
equations gives conicity without changing the matching chart. -/
theorem lagrangian (P : Patch X Y N) (Q : Patch Y X M) (L : Coordinates N M l) (b : E l) :
    ConicLagrangianPatch (outerImage P Q L b) := by
  rintro _ ⟨v,hv,rfl⟩
  have hg := in_region hv.1
  refine ⟨(hg.2 hv.2).2.2,?_,_,image_patch hv,?_⟩
  · intro a ha
    obtain ⟨he,ho⟩ := scale_equations hg.1 ha hv.2
    exact ⟨dilate a v,⟨((region_cone P Q L b).2 _ hv.1).2 a ha,he⟩,ho⟩
  · rw [(projection hv).1]
    exact isotropic

theorem clean_matching (P : Patch X Y N) (Q : Patch Y X M)
    (L : Coordinates N M l) (b : E l) :
    CleanMatching L b P.φ Q.φ (region P Q L b) (l-n) (outerImage P Q L b) := by
  refine ⟨rfl,lagrangian P Q L b,fun _ => by omega,?_⟩
  intro v hv
  change v ∈ locus P Q L b at hv
  obtain ⟨hd,hm,_⟩ := matching_patch hv
  refine ⟨tangent L b P.φ Q.φ v,?_,hd,hm,image_patch hv,(projection hv).2⟩
  intro w
  simp only [tangent,Submodule.mem_iInf,LinearMap.mem_ker,ContinuousLinearMap.coe_coe]

/-- Every ordered pair of the adjoint and original patches has a clean
composition on a cone containing all its supported matches. -/
theorem data (hatlas : FiberAtlas.Expected.exists_integral) (h : Hyp F C m) (i j : Fin r)
    (L : Coordinates (F.N i) (F.N j) l) (b : E l) (hL : MeasurePreserving L) :
    let P := Adjoint.patch (F.P i)
    let Q := F.P j
    Composition.Data P Q L b (region P Q L b) (l-n) (outerImage P Q L b) := by
  intro P Q
  exact ⟨hL,region_cone P Q L b,fun _ hv => (in_region hv).1,
    covers hatlas h i j L b,clean_matching P Q L b⟩

end JointExpansions.AN19.Bolker.Clean

namespace JointExpansions.AN19.Bolker
open Matching
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000

variable {n l r : ℕ} {X : Opens (E n)} {Y : Opens (E l)}
  {F : Family Y X r} {C : Set (Rel l n)} {m : ℝ}

/-- Apply the diagonal reduction to the full double sum, with the
measure-preserving frequency coordinates of each ordered pair. -/
theorem normal_classical (hψ : DiagonalPsi.Expected.of_splits)
    (hatlas : FiberAtlas.Expected.exists_integral) (hc : Composition.Expected.compose)
    (h : Hyp F C m) (hd : n ≤ l)
    {K : AN19.Kernel X} (hk : Normal F K) :
    IsClassicalPsi (2*m + ((l : ℝ)-n)/2) K := by
  let P := fun i => Adjoint.patch (F.P i)
  choose L hL using fun i j : Fin r => frequency_coordinates (F.N i) (F.N j) l
  let b := fun (_ _ : Fin r) => (0 : E l)
  let S := fun i j => Clean.region (P i) (F.P j) (L i j) (b i j)
  let Λ := fun i j => Clean.outerImage (P i) (F.P j) (L i j) (b i j)
  have hdata (i j) : Composition.Data (P i) (F.P j) (L i j) (b i j) (S i j)
      (l-n) (Λ i j) :=
    Clean.data hatlas h i j (L i j) (b i j) (hL i j)
  obtain ⟨A,he,hA⟩ := split_normal hc F K hk L b S Λ hdata
  rw [he]
  refine hψ (N := F.N) (M := F.N) P F.P m L b S Λ A hd h.order h.order hdata hA ?_
  intro i j q hq
  obtain ⟨z,rfl⟩ := Clean.image_diagonal (P i) (F.P j) (L i j) (b i j) hq
  exact ⟨z.1,(object z).2,rfl⟩

/-- Conditional Bolker assembly. The same fiber integral witness is used
for the principal coefficient and for positivity on the visible set. -/
theorem normal_conditional (hψ : DiagonalPsi.Expected.of_splits)
    (hatlas : FiberAtlas.Expected.exists_integral)
    (hsymbol : PrincipalDensity.Expected.identify)
    (hc : Composition.Expected.compose) : Bolker.Expected.normal := by
  intro l n r X Y F C m h
  rcases lt_or_ge l n with hd | hd
  · exact normal_lower_dimension hc h hd
  obtain ⟨K,hK⟩ := normal_exists F
  have hclass := normal_classical hψ hatlas hc h hd hK
  refine ⟨K,result_of_integral hK hclass ?_⟩
  intro z hx hξ
  obtain ⟨v,hv⟩ := hatlas h z hx hξ
  exact ⟨v,hv,hsymbol F C m h hd K hK hclass z hx hξ v hv⟩

end JointExpansions.AN19.Bolker

theorem _root_.«JointExpansions».«AN19».«Bolker».«normal» : _root_.«JointExpansions».«AN19».«Bolker».«Expected».«normal» :=
  @_root_.«JointExpansions».«AN19».«Bolker».«normal_conditional» (@_root_.«JointExpansions».«AN19».«Bolker».«DiagonalPsi».«of_splits») (@_root_.«JointExpansions».«AN19».«Bolker».«FiberAtlas».«exists_integral») (@_root_.«JointExpansions».«AN19».«Bolker».«PrincipalDensity».«identify») (@_root_.«JointExpansions».«AN19».«Composition».«compose»)
