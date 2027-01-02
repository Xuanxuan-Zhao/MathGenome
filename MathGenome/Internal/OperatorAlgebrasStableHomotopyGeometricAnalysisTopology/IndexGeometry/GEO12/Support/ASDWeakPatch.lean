import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ASDCoordinateResidual
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ASDSemilinearInterior
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ASDSectionSobolev
import MathGenome.Internal.FourierSobolev.P102.U4.PointSupport
import MathGenome.Internal.FourierSobolev.P102.U4.SobolevSpace
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ASDWeakPatch

noncomputable section
open scoped NNReal ENNReal ContDiff Topology Manifold
open MeasureTheory Set P201Specs P201Specs.Elliptic.LocalW2p
namespace IndexGeometry.GEO12.ASD.Obstruction.Bootstrap.Interior
set_option maxHeartbeats 1500000

section Projection
open P102.U4
variable {Ω : Domain 4} {p : ℝ≥0∞} [Fact (1 ≤ p)]

private theorem projectPair (f : ℂ →L[ℝ] ℝ) (v : DomainLp ℂ Ω p) (φ : TestSpace ℝ Ω) :
    lpTestPairing Ω p φ ((f.compLpL p (domainMeasure Ω)) v) =
      f (lpTestPairing Ω p (complexifyTest Ω φ) v) := by
  rw [lpTestPairing_eq_integral, lpTestPairing_eq_integral]
  have hi := (complexifyTest Ω φ).integrable_bilin (ContinuousLinearMap.mul ℂ ℂ)
    (domainLp_locallyIntegrable Ω p v)
  change Integrable (fun x => complexifyTest Ω φ x * v x) volume at hi
  simp_rw [mul_comm (complexifyTest Ω φ _) ] at hi
  rw [← f.integral_comp_comm hi.integrableOn]
  apply integral_congr_ae
  filter_upwards [f.coeFn_compLpL v] with x hx
  rw [hx]
  change f (v x) * φ x = f (v x * (φ x : ℂ))
  rw [mul_comm (v x), ← Complex.real_smul, map_smul, smul_eq_mul, mul_comm]

private def projectW (Ω : Domain 4) (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : ℂ →L[ℝ] ℝ) :
    Sobolev ℂ Ω 1 p →L[ℝ] Sobolev ℝ Ω 1 p := by
  let L := f.compLpL p (domainMeasure Ω)
  let A : Sobolev ℂ Ω 1 p →L[ℝ] SobolevTuple ℝ Ω 1 p :=
    { toFun := fun u => WithLp.toLp 1 (fun i => L (u.val i))
      map_add' := by intro x y; apply PiLp.ext; intro i; exact map_add L (x.val i) (y.val i)
      map_smul' := by intro a x; apply PiLp.ext; intro i; exact map_smul L a (x.val i)
      cont := (PiLp.continuous_toLp 1 _).comp (continuous_pi fun i =>
        L.continuous.comp ((PiLp.continuous_apply 1 _ i).comp continuous_subtype_val)) }
  refine A.codRestrict (sobolevSubmodule ℝ Ω 1 p) ?_
  intro u
  apply (mem_sobolevSubmodule_iff Ω 1 p _).mpr
  intro α φ
  have he := (mem_sobolevSubmodule_iff Ω 1 p _).mp u.property α (complexifyTest Ω φ)
  have ec (l : List (Fin 4)) :
      complexifyTest Ω (testPartialWord Ω l φ) = testPartialWord Ω l (complexifyTest Ω φ) := by
    ext x
    rw [testPartialWord_coe, complexifyTest_apply, testPartialWord_coe]
    exact (congrFun (partialWord_postcomp Complex.ofRealCLM φ.contDiff l) x).symm
  change lpTestPairing Ω p φ (L (u.val α)) = _ *
    lpTestPairing Ω p _ (L (u.val (zeroSobolevIndex 4 1)))
  unfold L
  rw [projectPair, projectPair, ec, he]
  rw [← smul_eq_mul ((-1 : ℝ) ^ α.val.card), ← map_smul f, Complex.real_smul, Complex.ofReal_pow,
    Complex.ofReal_neg, Complex.ofReal_one]
end Projection

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {Ω : Domain 4} {s : ℕ}

omit [NormedSpace ℝ Y] in
private theorem continuousRegular (v : Y → Space 4 → ℝ)
    (hv : ContinuousOn v.uncurry (univ ×ˢ (Ω : Set (Space 4)))) (φ : P201Specs.Test ℝ Ω) :
    Continuous fun y => regularDistribution Ω (v y) φ := by
  have h (y : Y) : ContinuousOn (v y) Ω :=
    hv.comp (continuousOn_const.prodMk continuousOn_id) (fun z hz => ⟨mem_univ y,hz⟩)
  simp_rw [fun y => P102.U4.regular_pairing 4 ℝ Ω (v y)
    ((h y).locallyIntegrableOn Ω.isOpen.measurableSet) φ]
  apply continuousOn_univ.mp
  apply continuousOn_integral_of_compact_support φ.hasCompactSupport
  · intro w _
    apply ContinuousAt.continuousWithinAt
    by_cases hw : w.2 ∈ tsupport φ
    · exact (hv.continuousAt ((isOpen_univ.prod Ω.isOpen).mem_nhds
        ⟨mem_univ w.1,φ.tsupport_subset hw⟩)).mul (φ.continuous.comp continuous_snd).continuousAt
    · apply (continuousAt_const (y := (0 : ℝ))).congr
      filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
        ((isClosed_tsupport φ).isOpen_compl.mem_nhds hw)] with z hz
      exact (mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport hz)).symm
  · exact fun _ _ _ hx => mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport hx)

omit [NormedSpace ℝ Y] in
private theorem continuousResidual (L : InteriorLp.System Ω s) (F : QuadraticSource Ω s)
    (v : Y → InteriorLp.Data 4 s)
    (hv : ∀ k, ContinuousOn (fun w : Y × Space 4 => v w.1 k w.2)
      (univ ×ˢ (Ω : Set (Space 4)))) (k : Fin s) (φ : P201Specs.Test ℝ Ω) :
    Continuous fun y => residual L F (v y) k φ := by
  have h1 (l : Fin s) := continuousRegular (fun y => v y l) (hv l)
  have h2 (l m : Fin s) := continuousRegular (fun y x => v y l x * v y m x)
    ((hv l).mul (hv m))
  have mul (a : SmoothCoefficient ℝ Ω) (T : Distribution ℝ Ω) (ψ : P201Specs.Test ℝ Ω) :
      distributionMultiply a T ψ = T (P102.U4.testMultiplier a ψ) := rfl
  open ContinuousLinearMap in
    simp only [residual, InteriorLp.System.apply, sub_apply, add_apply, neg_apply,
      sum_apply, mul, distributionDerivative, P102.U4.distributionPartial,
      smul_apply, comp_apply, smul_eq_mul]
  repeat' first
    | apply continuous_finsetSum; intro i _
    | apply Continuous.mul continuous_const
    | exact h1 _ _
    | exact h2 _ _ _
    | apply Continuous.sub
    | apply Continuous.add
    | apply Continuous.neg

private theorem residualEq (L : InteriorLp.System Ω s) (F : QuadraticSource Ω s)
    {u v : InteriorLp.Data 4 s} (hu : ∀ i, ContinuousOn (u i) Ω)
    (he : ∀ i, EqOn (u i) (v i) Ω) : residual L F u = residual L F v := by
  have reg {a b : Space 4 → ℝ} (ha : ContinuousOn a Ω) (h : EqOn a b Ω) :
      regularDistribution Ω a = regularDistribution Ω b :=
    (P102.U4.regular_injectivity 4 ℝ Ω a b
      (ha.locallyIntegrableOn Ω.isOpen.measurableSet)
      ((ha.congr h.symm).locallyIntegrableOn Ω.isOpen.measurableSet)).mpr
        (Filter.eventuallyEq_of_mem (ae_restrict_mem Ω.isOpen.measurableSet) h)
  have h1 (i) := reg (hu i) (he i)
  have h2 (i j) := reg (a := fun x => u i x * u j x) (b := fun x => v i x * v j x) ((hu i).mul (hu j))
    (fun x hx => congrArg₂ (· * ·) (he i hx) (he j hx))
  unfold residual
  simp only [h1, h2]


private theorem encodedW {E : Type} [Fintype E] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (L : E → Y →L[ℝ] W ℂ Ω 1 p) (u : E → Space 4 → Y →L[ℝ] ℂ)
    (rep : ∀ j v, (P102.U4.sobolevUnderlying (L j v) : Space 4 → ℂ) =ᵐ[domainMeasure Ω]
      fun z => u j z v) (f : (E → ℂ) →L[ℝ] ℝ) :
    ∃ A : Y →L[ℝ] W ℝ Ω 1 p, ∀ v,
      (P102.U4.sobolevUnderlying (A v) : Space 4 → ℝ) =ᵐ[domainMeasure Ω]
        fun z => f (fun j => u j z v) := by
  classical
  let g := fun j => f.comp (ContinuousLinearMap.single ℝ (fun _ : E => ℂ) j)
  let T := fun j => (projectW Ω p (g j)).comp (L j)
  refine ⟨∑ j, T j, fun v => ?_⟩
  change ⇑(P102.U4.sobolevUnderlyingCLM Ω 1 p ((∑ j, T j) v)) =ᵐ[domainMeasure Ω] _
  rw [sum_apply, map_sum]
  refine (Lp.coeFn_finsetSum _ _).trans ?_
  have h (j) : (P102.U4.sobolevUnderlying (T j v) : Space 4 → ℝ) =ᵐ[domainMeasure Ω]
      fun z => g j (u j z v) :=
    ((g j).coeFn_compLpL (P102.U4.sobolevUnderlying (L j v))).trans
      ((rep j v).fun_comp (g j))
  filter_upwards [Filter.eventually_all.mpr h] with z hz
  rw [Finset.sum_apply]
  refine (Finset.sum_congr rfl (fun j _ => hz j)).trans ?_
  change ∑ j, f (Pi.single j (u j z v)) = _
  rw [← map_sum, Finset.univ_sum_single (fun j => u j z v)]

open Geometry Gauge

theorem weakPatch : Spec.weakPatch := by
  intro M hc r G B g o dim A asd U V W D T S Q hU hV hW hD hT adj P q inst hq
    R a H op sub e frame onb J rad pos c center inside Ω ball Z diag n hn en I _ _ _
    O b ho hb eq E L u hu rep cu
  obtain ⟨s,enc,dec,sys,F,ell,inv,idTest⟩ :=
    coordinateResidual hc B g o dim A asd U V W D T S Q hU hV hW hD hT adj
      P a H op sub e frame onb J rad pos inside Ω ball Z diag
  let C (y : R.space.E) (z : Space 4) (j : E) := u j z y
  let v (y : R.space.E) (k : Fin s) (z : Space 4) := enc (C y z) k
  have cv (k : Fin s) : ContinuousOn (fun w : R.space.E × Space 4 => v w.1 k w.2)
      (univ ×ˢ (Ω : Set (Space 4))) := by
    apply (continuous_apply k).comp_continuousOn
    apply enc.continuous.comp_continuousOn
    apply continuousOn_pi.mpr
    intro j
    exact ((cu j).comp continuous_snd.continuousOn (fun _ h => h.2)).clm_apply
      continuous_fst.continuousOn
  have cv' (y k) : ContinuousOn (v y k) Ω :=
    (cv k).comp (continuousOn_const.prodMk continuousOn_id) (fun z hz => ⟨mem_univ y,hz⟩)
  let raw (x : V) (z : Space 4) (j : E) :=
    part (x.val a) (c.symm (J z)) (e (c.symm (J z)) j.1) j.2.1 j.2.2
  have extC (x : V) (z) (hz : z ∈ Ω) : C (R.inc x) z = raw x z :=
    funext fun j => hu j x z hz
  have decode (z) (hz : z ∈ Ω) (y : R.space.E) : dec (enc (C y z)) = C y z := by
    have cc : Continuous fun y => C y z := continuous_pi fun j => (u j z).continuous
    refine R.dense.induction_on y
      (isClosed_eq (dec.continuous.comp (enc.continuous.comp cc)) cc) ?_
    intro x
    rw [extC x z hz]
    exact inv x z hz
  have weak (h) (hh : h ∈ O) (k) : residual sys F (v (b h)) k = 0 := by
    ext φ
    obtain ⟨t,ht⟩ := idTest k φ
    have pass (y : R.space.E) : residual sys F (v y) k φ =
        R.test (D (S t) + (2:ℝ) • Q (T t)) y + 2 * n t y := by
      refine R.dense.induction_on y (isClosed_eq (continuousResidual sys F v cv k φ)
        ((R.test _).continuous.add (continuous_const.mul (hn t)))) ?_
      intro x
      have er : residual sys F (v (R.inc x)) =
          residual sys F (fun l z => enc (raw x z) l) :=
        residualEq sys F (cv' _) (fun i z hz => congrArg (fun w => enc w i) (extC x z hz))
      rw [er, R.eval, en]
      exact ht x
    exact (pass (b h)).trans (eq h hh t)
  choose w hw using fun k : Fin s =>
    encodedW L u rep ((ContinuousLinearMap.proj k).comp enc)
  have sm := smoothInterior sys F ⟨center,rad,ball⟩ ell q hq ho (fun h => v (b h))
    (fun h k => w k (b h)) (fun k => (w k).contDiff.comp_contDiffOn hb)
    (fun h _ k => cv' (b h) k) (fun h _ k => hw k (b h)) weak
  have all : ContDiffOn ℝ ∞ (fun w : I × Space 4 => C (b w.1) w.2)
      (O ×ˢ (Ω : Set (Space 4))) := by
    apply (dec.contDiff.comp_contDiffOn (contDiffOn_pi.mpr sm)).congr
    intro w hw'
    exact (decode _ hw'.2 _).symm
  exact contDiffOn_pi.mp all

open Localization

/-- Specialization to the canonical ASD operators and the actual localization patch. -/
theorem weakPatchCanonical :
  ∀ {M : Manifold}, Closed M → ∀ {r : ℕ} {G : StructureGroup r}
    (B : Principal M G) (g : RiemannianMetric M) (o : Orientation M)
    (dim : M.dim = 4) (A : Loc M r 1) (asd : AntiSelfDual B g o dim A)
    (P : ChartPartition M) (q : ℝ≥0) [Fact (1 ≤ (q : ℝ≥0∞))], 4 < q →
    ∀ (Z : forms B 1 → plusForms B g o dim),
    (∀ b i x, x ∈ B.patch i → ∃ f m, Split g o dim x f ((Z b).val i x) m ∧
      ∀ v, f v = wedge (b.val i) (b.val i) x v) →
    ∀ (R : Completion g P G (forms B 1) (wOne g A P q G))
      (n : forms B 1 → R.space.E → ℝ), (∀ v, Continuous (n v)) →
    (∀ u v, n v (R.inc u) = pair g G P
      (Z u).val (dPlus g o dim asd.1 v).val) →
    ∀ (J : Type) [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ J]
      (O : Set J) (b : J → R.space.E), IsOpen O → ContDiffOn ℝ ∞ b O →
    (∀ h ∈ O, ∀ v, R.test (grad asd.1 (codiff g asd.1 v) +
      (2:ℝ) • plusAdjoint g o dim asd.1 (dPlus g o dim asd.1 v)) (b h) +
        2 * n v (b h) = 0) →
    ∀ {a : M} (d : Patch B g a)
      (L : Entry M r → R.space.E →L[ℝ] P102.U4.Sobolev ℂ d.ball.domain 1 q)
      (u : Entry M r → GaugeSpaces.X → R.space.E →L[ℝ] ℂ),
      (∀ j v, ∀ z ∈ d.ball.domain, u j z (R.inc v) = d.component j v z) →
      (∀ j v, (P102.U4.sobolevUnderlying (L j v) : GaugeSpaces.X → ℂ) =ᵐ[d.ν]
        fun z => u j z v) →
      (∀ j, ContinuousOn (u j) d.ball.domain) →
      ∀ j, ContDiffOn ℝ ∞ (fun w : J × GaugeSpaces.X => u j w.2 (b w.1))
        (O ×ˢ d.ball.domain) := by
  intro M hc r G B g o dim A asd P q inst hq Z diag R n hn en J _ _ _ O b ho hb eq a d
  exact weakPatch hc B g o dim A asd _ _ _ (grad asd.1) (dPlus g o dim asd.1)
    (codiff g asd.1) (plusAdjoint g o dim asd.1)
    (sections_forms B 0) (sections_forms B 1) (sections_plus B g o dim)
    (grad_formula asd.1) (dPlus_formula g o dim asd.1)
    (fun p => ⟨grad_adjoint hc g asd.1 p, dPlus_adjoint g hc o dim asd.1 p⟩)
    P q hq R a d.U d.op d.sub d.frame d.smooth d.onb d.L d.R d.pos d.inside
    d.ball.domain rfl Z diag n hn en J O b ho hb eq

end IndexGeometry.GEO12.ASD.Obstruction.Bootstrap.Interior
