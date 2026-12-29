import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.HolderGradient
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.AN18_D02_CAMPANATO
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.SmoothConvolution
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

noncomputable section
open MeasureTheory Metric Set Filter Topology
open scoped NNReal MeasureTheory ContDiff
namespace A056.Gradient
open Disk Smoothing
variable {m q : ℕ}

def assemble : Jacobian m q →L[ℝ] (E m →L[ℝ] E q) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun A => ∑ i : Fin m, (PiLp.proj 2 (fun _ : Fin m => ℝ) i).smulRight (A i)
    map_add' := by intros; ext; simp [Finset.sum_add_distrib, smul_add]
    map_smul' := by intro c A; simp only [RingHom.id_apply, Finset.smul_sum]; apply Finset.sum_congr rfl; intro i _; ext1 x; simp [smul_comm (x i) c] }

lemma assemble_col (A : Jacobian m q) (i : Fin m) :
    assemble A (EuclideanSpace.single i 1) = A i := by
  change (∑ k : Fin m, (PiLp.proj 2 (fun _ : Fin m => ℝ) k).smulRight (A k) :
    E m →L[ℝ] E q) _ = _
  simp [ite_smul]

lemma testInt {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {D : Disk m} {f : E m → V} (hf : LocallyIntegrableOn f D.domain)
    {φ : E m → ℝ} (hφ : D.IsTest φ) :
    Integrable (fun x => φ x • f x) D.measure := by
  have hi := (hf.integrableOn_compact_subset hφ.2.2 hφ.2.1).continuousOn_smul
    hφ.1.continuous.continuousOn hφ.2.1
  apply Integrable.integrableOn
  refine (integrableOn_iff_integrable_of_support_subset ?_).mp hi
  intro x hx
  apply subset_tsupport
  exact fun h => hx (by simp [show φ x = 0 from h])

def col (i : Fin m) : Jacobian m q →L[ℝ] E q := PiLp.proj 2 _ i

lemma weakCol {D : Disk m} {f : E m → E q} {G : E m → Jacobian m q}
    (hf : LocallyIntegrableOn f D.domain) (hG : ContinuousOn G D.domain)
    (hw : ∀ (i : Fin m) (j : Fin q) (φ : E m → ℝ), D.IsTest φ →
      (∫ x, f x j * partialD φ i x ∂D.measure) = -(∫ x, G x i j * φ x ∂D.measure))
    (i : Fin m) :
    weak D.domain [EuclideanSpace.single i 1] (byFunction D.domain f)
      (fun φ => col i (byFunction D.domain G φ)) := by
  intro φ hp hc hs
  let v := EuclideanSpace.single i (1 : ℝ)
  have ht : D.IsTest (diff [v] φ) := ⟨diff_smooth _ hp,
    IsCompact.of_isClosed_subset hc (isClosed_tsupport _) (diff_support _ _),
    (diff_support _ _).trans hs⟩
  have hn : D.IsTest (fun x => -diff [v] φ x) :=
    ⟨ht.1.neg, ht.2.1.neg, by simpa using ht.2.2⟩
  simp only [List.length_cons, List.length_nil, zero_add, pow_one, neg_one_mul]
  ext j
  let P : E q →L[ℝ] ℝ := PiLp.proj 2 _ j
  change (P.comp (col i)) (∫ x, φ x • G x ∂D.measure) =
    P (∫ x, -diff [v] φ x • f x ∂D.measure)
  rw [← ContinuousLinearMap.integral_comp_comm (P.comp (col i))
    (testInt (hG.locallyIntegrableOn isOpen_ball.measurableSet) ⟨hp,hc,hs⟩),
    ← P.integral_comp_comm (testInt hf hn)]
  simp only [map_smul, smul_eq_mul, neg_mul, integral_neg]
  change (∫ x, φ x * G x i j ∂D.measure) = -(∫ x, partialD φ i x * f x j ∂D.measure)
  simpa only [mul_comm, neg_neg] using congrArg Neg.neg (hw i j φ ⟨hp,hc,hs⟩).symm

lemma derivative {D : Disk m} {f : E m → E q} {G : E m → Jacobian m q}
    (hf : LocallyIntegrableOn f D.domain) (hG : ContinuousOn G D.domain)
    (hw : ∀ (i : Fin m) (j : Fin q) (φ : E m → ℝ), D.IsTest φ →
      (∫ x, f x j * partialD φ i x ∂D.measure) = -(∫ x, G x i j * φ x ∂D.measure))
    (B : Disk m) (hB : closure B.domain ⊆ D.domain) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x ∈ B.domain, HasFDerivAt (smooth (byFunction D.domain f) t)
      (assemble (smooth (byFunction D.domain G) t x)) x := by
  obtain ⟨r,hr,hs⟩ := (Campanato.compactDisk B).exists_cthickening_subset_open isOpen_ball hB
  filter_upwards [Ioo_mem_nhdsGT hr] with t ht
  have hi : B.domain ⊆ inside D.domain t := fun x hx y hy =>
    hs (mem_cthickening_of_dist_le y x _ _ (subset_closure hx) ((mem_closedBall.mp hy).trans ht.2.le))
  have hreg := (functionSmooth D.domain f isOpen_ball hf).1
  intro x hx
  have hd := (((hreg t ht.1).1.mono hi).differentiableOn (by simp) x hx).differentiableAt
    (isOpen_ball.mem_nhds hx)
  convert hd.hasFDerivAt using 1
  apply ContinuousLinearMap.coe_injective
  apply (EuclideanSpace.basisFun (Fin m) ℝ).toBasis.ext
  intro i
  change assemble _ ((EuclideanSpace.basisFun (Fin m) ℝ) i) = fderiv ℝ _ x ((EuclideanSpace.basisFun (Fin m) ℝ) i)
  rw [EuclideanSpace.basisFun_apply, assemble_col]
  exact (commute D.domain _ _ _ isOpen_ball hreg (weakCol hf hG hw i) t ht.1 (hi hx)).symm


lemma localRep (B : Disk m) (f : E m → E q) (F : ℝ → E m → E q)
    (H : ℝ → E m → E m →L[ℝ] E q) (L : E m → E m →L[ℝ] E q)
    (ha : TendstoInMeasure (volume.restrict (closure B.domain)) F (𝓝[>] 0) f)
    (hu : TendstoUniformlyOn H L (𝓝[>] 0) B.domain)
    (hd : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x ∈ B.domain, HasFDerivAt (F t) (H t x) x) :
    ∃ u, u =ᵐ[B.measure] f ∧ ∀ x ∈ B.domain, HasFDerivAt u (L x) x := by
  obtain ⟨s,hs,he⟩ := ha.exists_seq_tendsto_ae'
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hs.eventually hd)
  let t := fun n => s (n + N)
  have ht := hs.comp (tendsto_add_atTop_nat N)
  have he' : ∀ᵐ x ∂B.measure, Tendsto (fun n => F (t n) x) atTop (𝓝 (f x)) := by
    apply ae_mono (Measure.restrict_mono subset_closure (le_refl volume))
    filter_upwards [he] with x hx using hx.comp (tendsto_add_atTop_nat N)
  haveI : (ae B.measure).NeBot := ae_neBot.mpr (Measure.restrict_eq_zero.not.mpr
    (measure_ball_pos volume B.center B.radius_pos).ne')
  have hm : ∀ᵐ x ∂B.measure, x ∈ B.domain := ae_restrict_mem measurableSet_ball
  obtain ⟨a,ha',hc⟩ := (hm.and he').exists
  have hh : TendstoUniformlyOn (fun n => H (t n)) L atTop B.domain :=
    fun U hU => ht.eventually (hu U hU)
  have hd' : ∀ n x, x ∈ B.domain → HasFDerivAt (F (t n)) (H (t n) x) x :=
    fun n => hN _ (Nat.le_add_left N n)
  let u := fun x => limUnder atTop (fun n => F (t n) x)
  have hp : ∀ x ∈ B.domain, Tendsto (fun n => F (t n) x) atTop (𝓝 (u x)) := by
    intro x hx
    apply tendsto_nhds_limUnder
    exact cauchySeq_tendsto_of_complete (cauchy_map_of_uniformCauchySeqOn_fderiv
      isOpen_ball (convex_ball B.center B.radius).isPreconnected hh.uniformCauchySeqOn
      (f := fun n => F (t n)) hd' ha' hx hc.cauchy_map)
  refine ⟨u, ?_, fun x hx => hasFDerivAt_of_tendstoUniformlyOn isOpen_ball hh
    (f := fun n => F (t n)) hd' hp hx⟩
  filter_upwards [hm, he'] with x hx h using tendsto_nhds_unique (hp x hx) h

lemma glue (D : Disk m) (f : E m → E q) (L : E m → E m →L[ℝ] E q)
    (h : ∀ B : Disk m, closure B.domain ⊆ D.domain →
      ∃ u, u =ᵐ[B.measure] f ∧ ∀ x ∈ B.domain, HasFDerivAt u (L x) x) :
    ∃ u, u =ᵐ[D.measure] f ∧ ∀ x ∈ D.domain, HasFDerivAt u (L x) x := by
  classical
  let I := {B : Disk m // closure B.domain ⊆ D.domain}
  let U := fun B : I => B.val.domain
  have ho : ∀ B, IsOpen (U B) := fun _ => isOpen_ball
  choose v hv hd using fun B : I => h B.val B.property
  have hc : ∀ B, ContinuousOn (v B) (U B) :=
    fun B x hx => (hd B x hx).continuousAt.continuousWithinAt
  have he : ∀ B C, EqOn (v B) (v C) (U B ∩ U C) := by
    intro B C
    have hb : v B =ᵐ[volume.restrict (U B ∩ U C)] f :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_left (hv B)
    have hc' : v C =ᵐ[volume.restrict (U B ∩ U C)] f :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_right (hv C)
    exact Measure.eqOn_of_ae_eq (hb.trans hc'.symm) ((hc B).mono inter_subset_left)
      ((hc C).mono inter_subset_right)
      (by rw [((ho B).inter (ho C)).interior_eq]; exact subset_closure)
  have cover : ∀ x ∈ D.domain, ∃ B, x ∈ U B := by
    intro x hx
    obtain ⟨B,hB,hxB⟩ := Campanato.innerDisk D hx
    exact ⟨⟨B,hB⟩,hxB⟩
  let u := fun x => if hx : x ∈ D.domain then v (cover x hx).choose x else 0
  have hu : ∀ B, EqOn u (v B) (U B) := by
    intro B x hx
    have hxD := B.property (subset_closure hx)
    simp only [u, dif_pos hxD]
    exact he _ B ⟨(cover x hxD).choose_spec,hx⟩
  refine ⟨u, ?_, ?_⟩
  · obtain ⟨T,ht,hT⟩ := TopologicalSpace.isOpen_iUnion_countable U ho
    have hs : D.domain ⊆ ⋃ i ∈ T, U i := by
      rw [hT]
      exact fun x hx => mem_iUnion.mpr (cover x hx)
    apply ae_mono (Measure.restrict_mono hs (le_refl volume))
    apply (ae_restrict_biUnion_iff U ht _).mpr
    intro B _
    filter_upwards [ae_restrict_mem (μ := volume) (ho B).measurableSet, hv B] with x hx heq
    exact (hu B hx).trans heq
  · intro x hx
    obtain ⟨B,hB⟩ := cover x hx
    exact (hd B x hB).congr_of_eventuallyEq
      (Filter.eventually_of_mem ((ho B).mem_nhds hB) fun _ hy => hu B hy)

lemma regular {D : Disk m} {α : ℝ≥0} {G : E m → Jacobian m q} {u : E m → E q}
    (hg : D.LocalHolder 0 α G)
    (hd : ∀ x ∈ D.domain, HasFDerivAt u (assemble (G x)) x) :
    D.LocalHolder 1 α u ∧ EqOn (jacobian u) G D.domain := by
  have he : EqOn (fderiv ℝ u) (assemble ∘ G) D.domain := fun x hx => (hd x hx).fderiv
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [Nat.cast_one, ← zero_add (1 : ℕ∞ω), contDiffOn_succ_iff_fderiv_of_isOpen (show IsOpen D.domain from isOpen_ball)]
    exact ⟨fun x hx => (hd x hx).differentiableAt.differentiableWithinAt,
      by simp, contDiffOn_zero.mpr ((assemble.continuous.comp_continuousOn
        hg.1.continuousOn).congr he)⟩
  · intro B hB
    obtain ⟨C,hC⟩ := hg.2 B hB
    let A := (assemble : Jacobian m q →L[ℝ] (E m →L[ℝ] E q))
    let e := (continuousMultilinearCurryFin1 ℝ (E m) (E q)).symm
    have hi : ∀ x ∈ B.domain, iteratedFDeriv ℝ 1 u x = e (A (G x)) := by
      intro x hx
      ext1 z
      rw [iteratedFDeriv_one_apply, (hd x (hB (subset_closure hx))).fderiv]
      rfl
    refine ⟨‖A‖₊ * C, ?_⟩
    intro x hx y hy
    have hh := hC x hx y hy
    rw [iteratedFDeriv_zero_eq_comp, Function.comp_apply, Function.comp_apply,
      (continuousMultilinearCurryFin0 ℝ (E m) (Jacobian m q)).symm.isometry.edist_eq] at hh
    rw [hi x hx, hi y hy, e.isometry.edist_eq, ENNReal.coe_mul, mul_assoc]
    exact (A.lipschitz (G x) (G y)).trans (mul_le_mul_right hh _)
  · intro x hx
    ext1 i
    exact (congrArg (fun L : E m →L[ℝ] E q => L (EuclideanSpace.single i 1))
      (hd x hx).fderiv).trans (assemble_col _ _)

end A056.Gradient

open A056 A056.Disk A056.Gradient A056.Smoothing

theorem A056.holderGradient : A056.HolderGradientSpec.holderGradient := by
  intro m q D f G α ha ha1 hf hG hw ho
  obtain ⟨g,he,hg,_,_⟩ := A056.campanato D G α ha ha1 hG ho
  have hop : IsOpen D.domain := isOpen_ball
  have hi : LocallyIntegrableOn f D.domain := by
    apply (locallyIntegrableOn_iff hop.isLocallyClosed).mpr
    intro K hs hk
    haveI : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hk.measure_lt_top.ne
    exact (hf K hk hs).integrable (by norm_num)
  have hw' : ∀ (i : Fin m) (j : Fin q) (φ : E m → ℝ), D.IsTest φ →
      (∫ x, f x j * partialD φ i x ∂D.measure) = -(∫ x, g x i j * φ x ∂D.measure) := by
    intro i j φ hφ
    rw [hw i j φ hφ]
    congr 1
    apply integral_congr_ae
    filter_upwards [he] with x hx using by rw [hx]
  let A := (assemble : Jacobian m q →L[ℝ] (E m →L[ℝ] E q))
  have hl : ∀ B : Disk m, closure B.domain ⊆ D.domain →
      ∃ u, u =ᵐ[B.measure] f ∧ ∀ x ∈ B.domain, HasFDerivAt u (A (g x)) x := by
    intro B hB
    have hk := Campanato.compactDisk B
    have hp := localLp D.domain f 2 hop (by norm_num) (by norm_num) hf _ hk hB
    have hu := Smoothing.uniform D.domain g hop hg.1.continuousOn _ hk hB
    exact localRep B f (smooth (byFunction D.domain f))
      (fun t => A ∘ smooth (byFunction D.domain g) t) (A ∘ g)
      (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ENNReal) ≠ 0) hp)
      (A.uniformContinuous.comp_tendstoUniformlyOn (hu.mono subset_closure))
      (derivative hi hg.1.continuousOn hw' B hB)
  obtain ⟨u,hu,hd⟩ := glue D f (A ∘ g) hl
  obtain ⟨hr,hj⟩ := regular hg hd
  refine ⟨u,hu,hr,?_,?_,?_⟩
  · apply Filter.EventuallyEq.trans _ he
    exact ae_restrict_of_forall_mem hop.measurableSet (fun _ hx => hj hx)
  · refine ⟨hg.1.congr hj, fun B hB => ?_⟩
    obtain ⟨C,hC⟩ := hg.2 B hB
    refine ⟨C, ?_⟩
    intro x hx y hy
    simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_apply,
      hj (hB (subset_closure hx)), hj (hB (subset_closure hy))] using hC x hx y hy
  · intro hc
    have eq : EqOn f u D.domain := Measure.eqOn_of_ae_eq (μ := volume) hu.symm hc
      hr.1.continuousOn (by rw [hop.interior_eq]; exact subset_closure)
    have hd' : ∀ x ∈ D.domain, HasFDerivAt f (assemble (g x)) x :=
      fun x hx => (hd x hx).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hop.mem_nhds hx) fun _ hy => eq hy)
    obtain ⟨hf',hj'⟩ := regular hg hd'
    exact ⟨eq,hf',hj'.trans hj.symm⟩
