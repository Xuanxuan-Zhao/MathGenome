import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.MinorContinuity
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.RademacherPart
import MathGenome.Internal.VariationalMethods.VariationalNotes.Sobolev.WeakMinors
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Geometry.Manifold.PartitionOfUnity

noncomputable section
open MeasureTheory Filter TopologicalSpace VariationalNotes.Sobolev Minors MinorDivergence
open scoped NNReal Topology ContDiff ENNReal
namespace A056.MinorContinuity
variable {d q k : ℕ} {U : Set (E d)} {L : ℝ≥0} {f : E d → E q}
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

lemma valueBound (hb : Bornology.IsBounded U) (hf : LipschitzOnWith L f U) :
    ∃ C, ∀ x ∈ U, ‖f x‖ ≤ C := by
  obtain ⟨C,hC⟩ := Metric.isBounded_iff.mp hb
  have h : Bornology.IsBounded (f '' U) := by
    refine Metric.isBounded_iff.mpr ⟨L * C, ?_⟩
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact (hf.dist_le_mul x hx y hy).trans (mul_le_mul_of_nonneg_left (hC hx hy) L.coe_nonneg)
  obtain ⟨D,hD⟩ := h.exists_norm_le
  exact ⟨D,fun x hx => hD _ ⟨x,hx,rfl⟩⟩

lemma jac_meas (f : E d → E q) : Measurable (jac f) := by
  let J : (E d →L[ℝ] E q) → Gradient q d := fun A =>
    WithLp.toLp 2 fun ij => A (EuclideanSpace.basisFun (Fin d) ℝ ij.2) ij.1
  have hJ : Continuous J := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin q × Fin d => ℝ)).comp
    apply continuous_pi
    intro ij
    exact (EuclideanSpace.proj ij.1 : E q →L[ℝ] ℝ).continuous.comp
      (ContinuousLinearMap.apply ℝ (E q) (EuclideanSpace.basisFun (Fin d) ℝ ij.2)).continuous
  exact hJ.measurable.comp (measurable_fderiv ℝ f)

def bound (d q : ℕ) (L : ℝ≥0) : ℝ := ∑ _ : Fin q × Fin d, (L : ℝ)

lemma jac_bound (ho : IsOpen U) (hf : LipschitzOnWith L f U) {x} (hx : x ∈ U) :
    ‖jac f x‖ ≤ bound d q L := by
  apply (WeakMinors.euclidean_norm_le_sum _).trans
  apply Finset.sum_le_sum
  intro ij _
  refine (PiLp.norm_apply_le (fderiv ℝ f x (EuclideanSpace.basisFun (Fin d) ℝ ij.2)) ij.1).trans ?_
  refine ((fderiv ℝ f x).le_opNorm _).trans ?_
  rw [OrthonormalBasis.norm_eq_one, mul_one]
  exact norm_fderiv_le_of_lipschitzOn ℝ (ho.mem_nhds hx) hf

open P102.U4 in
lemma sobolevRep (Ω : Opens (E d)) (hb : Bornology.IsBounded (Ω : Set (E d)))
    (hf : LipschitzOnWith L f Ω) (p : Exponent) :
    ∃ u : W1p Ω q p, ⇑(value Ω q p u) =ᵐ[domainMeasure Ω] f ∧
      ⇑(gradient Ω q p u) =ᵐ[domainMeasure Ω] jac f := by
  have : IsFiniteMeasure (domainMeasure Ω) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  obtain ⟨C,hC⟩ := valueBound hb hf
  have hv : MemLp f p.ennreal (domainMeasure Ω) :=
    MemLp.of_bound (hf.continuousOn.aestronglyMeasurable Ω.isOpen.measurableSet) C
      ((ae_restrict_mem Ω.isOpen.measurableSet).mono hC)
  have hg : MemLp (jac f) p.ennreal (domainMeasure Ω) :=
    MemLp.of_bound (jac_meas f).aestronglyMeasurable (bound d q L)
      ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun _ hx => jac_bound Ω.isOpen hf hx)
  let z : GraphAmbient Ω q p := WithLp.toLp _ (hv.toLp f, hg.toLp (jac f))
  suffices hz : z ∈ weakDerivativeGraph Ω q p from
    ⟨⟨z,hz⟩,hv.coeFn_toLp,hg.coeFn_toLp⟩
  apply (mem_weakDerivativeGraph_iff Ω p z).mpr
  intro i j
  apply (distributionPartial_eq_regularLp_iff Ω p.ennreal _ _ _).mpr
  intro φ
  rw [lpTestPairing_eq_integral,lpTestPairing_eq_integral]
  have hloc : LocallyLipschitzOn (Ω : Set (E d)) f :=
    fun _ _ => ⟨L,_,self_mem_nhdsWithin,hf⟩
  have h := ((rademacherPart Ω.isOpen hloc).2.1 i j).2.2 φ
  simp only [Multiset.card_singleton, pow_one, neg_one_mul, Multiset.sort_singleton,
    testPartialWord_coe]
  refine Eq.trans ?_ (h.trans ?_)
  · apply integral_congr_ae
    filter_upwards [coordinateLp_ae Ω p (i,j) (hg.toLp (jac f)), hg.coeFn_toLp] with x he ha
    exact congrArg (fun t => t * φ x) (he.trans (congrArg (fun A : Gradient q d => A (i,j)) ha))
  · apply congrArg Neg.neg
    apply integral_congr_ae
    filter_upwards [coordinateLp_ae Ω p i (hv.toLp f), hv.coeFn_toLp] with x he ha
    exact congrArg (fun t => t * fderiv ℝ φ x (coordinateVector d j))
      (he.trans (congrArg (fun A : E q => A i) ha)).symm

open P102.U4 in
lemma parts (Ω : Opens (E d)) (hb : Bornology.IsBounded (Ω : Set (E d)))
    (hf : LipschitzOnWith L f Ω) (a : Index q d (k+1)) (φ : TestSpace ℝ Ω) :
    (∫ x in Ω, φ x * minor a (jac f x)) =
      ∑ l : Fin (k+1), -(∫ x in Ω,
        ((testPartialWord Ω [a.2.val l] φ) x * (-1 : ℝ)^l.val) *
        (f x (a.1.val 0) * minor (WeakMinors.cofactorIndex a l) (jac f x))) := by
  let p : Exponent := ⟨(k : ℝ)+1,by simp⟩
  obtain ⟨u,hu,hg⟩ := sobolevRep Ω hb hf p
  obtain ⟨hm,hr,he⟩ := sobolev_minor_divergence Ω hb p (by simp [p]) a u
  have h := congrArg (fun T : DistributionSpace ℝ Ω => T φ) he
  simp only [sum_apply, distributionPartial_singleton_apply, regular_pairing d ℝ Ω _ hm] at h
  refine Eq.trans ?_ (h.trans ?_)
  · apply integral_congr_ae
    filter_upwards [hg] with x hx
    simp only [minorField,hx,mul_comm]
  apply Finset.sum_congr rfl
  intro l _
  rw [regular_pairing d ℝ Ω _ (hr l)]
  apply congrArg Neg.neg
  apply integral_congr_ae
  filter_upwards [hg,hu] with x hx hy
  simp only [fluxField,hx,hy,WeakMinors.cofactor_eq_signed_minor]
  ring

lemma denseTest (Ω : Opens (E d)) {w : E d → ℝ} (hw : Integrable w (domainMeasure Ω))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : P102.U4.TestSpace ℝ Ω, (∫ x in Ω, ‖w x - φ x‖) < ε := by
  have hhalf := half_pos hε
  obtain ⟨g,hc,hs,he⟩ := (memLp_one_iff_integrable.mpr hw).exist_eLpNorm_sub_le
    ENNReal.one_ne_top le_rfl hhalf
  have hg : Integrable g (domainMeasure Ω) := hs.continuous.integrable_of_hasCompactSupport hc
  rw [eLpNorm_one_eq_lintegral_enorm (hw.sub hg).aestronglyMeasurable, ← ofReal_integral_norm_eq_lintegral_enorm (hw.sub hg),
    ENNReal.ofReal_le_ofReal_iff hhalf.le] at he
  have : LocallyCompactSpace Ω := Ω.isOpen.locallyCompactSpace
  have cut (n : ℕ) : ∃ χ : E d → ℝ, ContDiff ℝ ∞ χ ∧ (∀ x, χ x ∈ Set.Icc (0 : ℝ) 1) ∧
      tsupport χ ⊆ (Ω : Set (E d)) ∧ ∀ x ∈ compactCovering Ω n, χ x = 1 := by
    have hK := (isCompact_compactCovering Ω n).image (continuous_subtype_val (p := fun x => x ∈ (Ω : Set (E d))))
    obtain ⟨D,hD,hKD,hDΩ⟩ := exists_compact_between hK Ω.isOpen (Set.image_subset_iff.mpr fun x _ => x.property)
    obtain ⟨χ,hχ,hr,ht,h1⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
      isOpen_interior hK.isClosed hKD
    refine ⟨χ,hχ,fun x => hr ⟨x,rfl⟩,?_,fun x hx => (h1 _).mp ⟨x,hx,rfl⟩⟩
    rw [tsupport, ht]
    exact (closure_minimal interior_subset hD.isClosed).trans hDΩ
  choose χ hχ hr ht h1 using cut
  have hlim : Tendsto (fun n => ∫ x in Ω, ‖w x - χ n x * g x‖) atTop
      (𝓝 (∫ x in Ω, ‖w x - g x‖)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => ‖w x‖ + ‖g x‖)
    · intro n
      exact (hw.aestronglyMeasurable.sub
        ((hχ n).continuous.aestronglyMeasurable.mul hg.aestronglyMeasurable)).norm
    · exact hw.norm.add hg.norm
    · intro n
      apply ae_of_all
      intro x
      rw [norm_norm]
      refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
      rw [norm_mul, Real.norm_of_nonneg (hr n x).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hr n x).2
    · filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
      obtain ⟨m,hm⟩ := Set.mem_iUnion.mp (show (⟨x,hx⟩ : Ω) ∈ ⋃ n, compactCovering Ω n by
        rw [iUnion_compactCovering]; trivial)
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop m] with n hn
      have e : χ n x = 1 := h1 n _ (compactCovering_subset Ω hn hm)
      simp [e]
  obtain ⟨n,hn⟩ := (hlim.eventually (gt_mem_nhds (he.trans_lt (half_lt_self hε)))).exists
  exact ⟨⟨fun x => χ n x * g x, (hχ n).mul hs, hc.mul_left,
    tsupport_mul_subset_left.trans (ht n)⟩,hn⟩

lemma pairing_dist {μ : Measure (E d)} {v w g : E d → ℝ} {C : ℝ}
    (hv : Integrable v μ) (hw : Integrable w μ)
    (hvg : Integrable (fun x => v x * g x) μ) (hwg : Integrable (fun x => w x * g x) μ)
    (hg : ∀ᵐ x ∂μ, ‖g x‖ ≤ C) :
    dist (∫ x, v x * g x ∂μ) (∫ x, w x * g x ∂μ) ≤ (∫ x, ‖v x - w x‖ ∂μ) * C := by
  rw [dist_eq_norm_sub, ← integral_sub hvg hwg, ← integral_mul_const]
  apply norm_integral_le_of_norm_le ((hv.sub hw).norm.mul_const C)
  filter_upwards [hg] with x hx
  rw [← sub_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)

lemma extendTests (Ω : Opens (E d)) {g : ℕ → E d → ℝ} {h : E d → ℝ} {C : ℝ}
    (mg : ∀ n, Measurable (g n)) (mh : Measurable h)
    (bg : ∀ n, ∀ x ∈ Ω, ‖g n x‖ ≤ C) (bh : ∀ x ∈ Ω, ‖h x‖ ≤ C)
    (ht : ∀ φ : P102.U4.TestSpace ℝ Ω,
      Tendsto (fun n => ∫ x in Ω, φ x * g n x) atTop (𝓝 (∫ x in Ω, φ x * h x))) :
    WeakStar Ω g h := by
  refine ⟨⟨C,bg,bh⟩,?_⟩
  intro w hw
  change Integrable w (domainMeasure Ω) at hw
  have ha : ∀ᵐ x ∂domainMeasure Ω, x ∈ Ω := ae_restrict_mem Ω.isOpen.measurableSet
  have ig (v : E d → ℝ) (hv : Integrable v (domainMeasure Ω)) (n : ℕ) :=
    hv.mul_bdd (mg n).aestronglyMeasurable (ha.mono (bg n))
  have ih (v : E d → ℝ) (hv : Integrable v (domainMeasure Ω)) :=
    hv.mul_bdd mh.aestronglyMeasurable (ha.mono bh)
  refine ⟨ig w hw,ih w hw,Metric.tendsto_nhds.mpr ?_⟩
  intro ε he
  let D := max C 1
  have hD : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨φ,hφ⟩ := denseTest Ω hw (show 0 < ε / 3 / D by positivity)
  have hp : Integrable φ (domainMeasure Ω) :=
    φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  have small : (∫ x in Ω, ‖w x - φ x‖) * C < ε/3 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_max_left C 1) (by positivity))
      ((lt_div_iff₀ hD).mp hφ)
  filter_upwards [Metric.tendsto_nhds.mp (ht φ) (ε/3) (by positivity)] with n hn
  have a := (pairing_dist hw hp (ig w hw n) (ig φ hp n) (ha.mono (bg n))).trans_lt small
  have b := (pairing_dist hw hp (ih w hw) (ih φ hp) (ha.mono bh)).trans_lt small
  rw [dist_comm] at b
  exact lt_of_le_of_lt (dist_triangle4 _ (∫ x in Ω, φ x * g n x) (∫ x in Ω, φ x * h x) _)
    ((add_lt_add (add_lt_add a hn) b).trans_le (by linarith))

lemma WeakStar.mul {g : ℕ → E d → ℝ} {h : E d → ℝ} {b : ℕ → E d → ℝ}
    {c : E d → ℝ} {B : ℝ} (hs : WeakStar U g h) (ho : IsOpen U)
    (mb : ∀ n, AEStronglyMeasurable (b n) (volume.restrict U))
    (bb : ∀ n, ∀ x ∈ U, ‖b n x‖ ≤ B)
    (ht : ∀ x ∈ U, Tendsto (fun n => b n x) atTop (𝓝 (c x))) :
    WeakStar U (fun n x => b n x * g n x) (fun x => c x * h x) := by
  obtain ⟨⟨C,bg,bh⟩,hwk⟩ := hs
  have bc (x) (hx : x ∈ U) := le_of_tendsto (ht x hx).norm
    (Eventually.of_forall fun n => bb n x hx)
  have ha := ae_restrict_mem (μ := volume) ho.measurableSet
  have mc := aestronglyMeasurable_of_tendsto_ae atTop mb (ha.mono ht)
  have prod {x y : ℝ} (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ C) : ‖x*y‖ ≤ B*C := by
    rw [norm_mul]
    exact mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx)
  refine ⟨⟨B*C,fun n x hx => prod (bb n x hx) (bg n x hx),
    fun x hx => prod (bc x hx) (bh x hx)⟩,?_⟩
  intro w hw
  change Integrable w (volume.restrict U) at hw
  have ib n := hw.mul_bdd (mb n) (ha.mono (bb n))
  have ic := hw.mul_bdd mc (ha.mono bc)
  obtain ⟨ig,ih,lim⟩ := hwk _ ic
  simp only [← mul_assoc]
  refine ⟨fun n => (hwk _ (ib n)).1 n,ih,lim.congr_dist ?_⟩
  have err : Tendsto (fun n => ∫ x in U, ‖w x * c x - w x * b n x‖) atTop (𝓝 0) := by
    rw [← integral_zero (α := E d) (G := ℝ) (μ := volume.restrict U)]
    apply tendsto_integral_of_dominated_convergence (fun x => ‖w x‖ * B + ‖w x‖ * B)
    · exact fun n => (ic.sub (ib n)).norm.aestronglyMeasurable
    · exact (hw.norm.mul_const B).add (hw.norm.mul_const B)
    · intro n
      filter_upwards [ha] with x hx
      rw [norm_norm]
      apply (norm_sub_le _ _).trans
      rw [norm_mul,norm_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (bc x hx) (norm_nonneg _))
        (mul_le_mul_of_nonneg_left (bb n x hx) (norm_nonneg _))
    · filter_upwards [ha] with x hx
      simpa using (tendsto_const_nhds (x := w x * c x) |>.sub
        ((ht x hx).const_mul (w x))).norm
  refine squeeze_zero (fun _ => dist_nonneg) (fun n =>
    pairing_dist ic (ib n) (ig n) ((hwk _ (ib n)).1 n) (ha.mono (bg n))) ?_
  simpa using err.mul_const C

lemma minor_meas (f : E d → E q) (a : Index q d k) :
    Measurable (fun x => minor a (jac f x)) := by
  have h : Continuous (submatrix a) := by
    apply continuous_matrix
    intro i j
    exact PiLp.continuous_apply _ _ _
  exact h.matrix_det.measurable.comp (jac_meas f)

lemma commonBound {F : ℕ → E d → E q} (hb : Bornology.IsBounded U)
    (hF : ∀ n, LipschitzOnWith L (F n) U) (ht : TendstoUniformlyOn F f atTop U) :
    ∃ B, ∀ n, ∀ x ∈ U, ‖F n x‖ ≤ B := by
  rcases U.eq_empty_or_nonempty with h | ⟨y,hy⟩
  · simp [h]
  obtain ⟨C,hC⟩ := Metric.isBounded_iff.mp hb
  obtain ⟨D,hD⟩ := (ht.tendsto_at hy).norm.bddAbove_range
  refine ⟨L*C + D,fun n x hx => ?_⟩
  refine (norm_le_norm_sub_add (F n x) (F n y)).trans (add_le_add ?_ (hD ⟨n,rfl⟩))
  rw [← dist_eq_norm_sub]
  exact ((hF n).dist_le_mul x hx y hy).trans (mul_le_mul_of_nonneg_left (hC hx hy) L.coe_nonneg)

theorem minorsWeakStar : Spec.minorsWeakStar := by
  intro d q k U ho hb L F f hF ht
  have hf : LipschitzOnWith L f U := by
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro x hx y hy
    exact le_of_tendsto ((ht.tendsto_at hx).dist (ht.tendsto_at hy))
      (Eventually.of_forall fun n => (hF n).dist_le_mul x hx y hy)
  let Ω : Opens (E d) := ⟨U,ho⟩
  obtain ⟨B,hB⟩ := commonBound hb hF ht
  induction k with
  | zero =>
    intro a
    simp only [minor,Matrix.det_isEmpty]
    refine ⟨⟨1,by simp,by simp⟩,?_⟩
    intro w hw
    simp only [mul_one]
    exact ⟨fun _ => hw,hw,tendsto_const_nhds⟩
  | succ k ih =>
    intro a
    have bm (v : E d → E q) (hv : LipschitzOnWith L v U) (x) (hx : x ∈ U) :=
      (WeakMinors.minor_norm_le a (jac v x)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
          (jac_bound ho hv hx) (k+1)) (Nat.cast_nonneg _))
    apply extendTests Ω (fun n => minor_meas (F n) a) (minor_meas f a)
      (fun n => bm _ (hF n)) (bm _ hf)
    intro φ
    simp_rw [fun n => parts Ω hb (hF n) a φ, parts Ω hb hf a φ]
    apply tendsto_finsetSum
    intro l _
    let i := a.1.val 0
    have hw := (ih (WeakMinors.cofactorIndex a l)).mul (b := fun n x => F n x i)
      (c := fun x => f x i) (B := B) ho
      (fun n => ((EuclideanSpace.proj i : E q →L[ℝ] ℝ).continuous.comp_continuousOn
        (hF n).continuousOn).aestronglyMeasurable ho.measurableSet)
      (fun n x hx => (PiLp.norm_apply_le _ _).trans (hB n x hx))
      (fun x hx => (EuclideanSpace.proj i : E q →L[ℝ] ℝ).continuous.continuousAt.tendsto.comp
        (ht.tendsto_at hx))
    let ψ := P102.U4.testPartialWord Ω [a.2.val l] φ
    have hp : Integrable ψ (volume.restrict U) :=
      ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport
    exact (hw.2 _ (hp.mul_const ((-1 : ℝ)^l.val))).2.2.neg

theorem weighted : Spec.weighted := by
  intro d q k U ho hb L F f hF ht a b c B mb bb tb
  exact (minorsWeakStar ho hb hF ht a).mul ho mb bb (fun _ hx => tb.tendsto_at hx)

theorem first : Spec.first := by
  intro d q U ho hb L F f hF ht i j
  have h := minorsWeakStar ho hb hF ht (entryIndex (i,j))
  simp only [minor_one_entry] at h
  exact h

end A056.MinorContinuity
