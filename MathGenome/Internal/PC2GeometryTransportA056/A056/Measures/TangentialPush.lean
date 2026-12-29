import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.TangentialPush
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.ChartDifferential
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.OrientedSuperposition
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.NormalPush
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.ExteriorBounds
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.MinorContinuity
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.LinearAlgebra.ExteriorPower.Basis

noncomputable section
open MeasureTheory Filter VariationalNotes.Sobolev Minors exteriorPower
open scoped NNReal ENNReal Topology
namespace A056.TangentialPush
open MinorContinuity
variable {d N q : ℕ}
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

abbrev Rows (q d : ℕ) := Set.powersetCard (Fin q) d

def rows (s : Rows q d) : Fin d ↪o Fin q := Set.powersetCard.ofFinEmbEquiv.symm s

def idx (s : Rows q d) : Index q d d :=
  (⟨rows s, (rows s).strictMono⟩, ⟨id,strictMono_id⟩)

def coeff (α : AmbientTest q d) (s : Rows q d) (y : E q) :=
  α y (EuclideanSpace.basisFun (Fin q) ℝ ∘ rows s)

lemma expand (α : AmbientTest q d) (F : E d → E q) (x : E d) :
    pull α F x = ∑ s : Rows q d, coeff α s (F x) * minor (idx s) (jac F x) := by
  let v := fun i => fderiv ℝ F x (EuclideanSpace.basisFun (Fin d) ℝ i)
  let b := (EuclideanSpace.basisFun (Fin q) ℝ).toBasis
  let l := alternatingMapLinearEquiv (α (F x)).toAlternatingMap
  have eq : l (ιMulti ℝ d v) = pull α F x := alternatingMapLinearEquiv_apply_ιMulti _ _
  rw [← eq]
  rw [← (b.exteriorPower d).sum_repr (ιMulti ℝ d v), map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm, basis_apply, basis_repr_apply,
    ιMultiDual_apply_ιMulti, ← Matrix.det_transpose]
  congr 1
  · exact alternatingMapLinearEquiv_apply_ιMulti _ _

lemma coeff_cont (α : AmbientTest q d) (s : Rows q d) : Continuous (coeff α s) :=
  (ContinuousAlternatingMap.apply ℝ (E q) ℝ
    (EuclideanSpace.basisFun (Fin q) ℝ ∘ rows s)).continuous.comp α.continuous

lemma coeff_le (α : AmbientTest q d) (s : Rows q d) (y : E q) :
    ‖coeff α s y‖ ≤ SmoothHomotopySpec.testNorm α := by
  refine ((α y).le_opNorm (EuclideanSpace.basisFun (Fin q) ℝ ∘ rows s)).trans ?_
  simp only [Function.comp_apply, (EuclideanSpace.basisFun (Fin q) ℝ).orthonormal.1,
    Finset.prod_const_one, mul_one]
  exact (TestFunction.toBoundedContinuousFunctionCLM ℝ α).norm_coe_le_norm y

lemma compact_test {K U : Set (E d)} (hk : MeasurableSet K) (hu : K ⊆ U)
    {g : ℕ → E d → ℝ} {h : E d → ℝ} (hs : WeakStar U g h)
    {w : E d → ℝ} (hw : IntegrableOn w K) :
    (∀ n, IntegrableOn (fun x => w x * g n x) K) ∧
    IntegrableOn (fun x => w x * h x) K ∧
    Tendsto (fun n => ∫ x in K, w x * g n x) atTop (𝓝 (∫ x in K, w x * h x)) := by
  have eq : (volume.restrict U).restrict K = volume.restrict K := by
    rw [Measure.restrict_restrict hk, Set.inter_eq_self_of_subset_left hu]
  have hi : IntegrableOn (K.indicator w) U := by
    rwa [IntegrableOn, integrable_indicator_iff hk, IntegrableOn, eq]
  have e (v : E d → ℝ) : (fun x => K.indicator w x * v x) =
      K.indicator (fun x => w x * v x) := by ext; rw [Set.indicator_mul_left]
  have ht := hs.2 _ hi
  simp only [e, IntegrableOn, integrable_indicator_iff hk, integral_indicator hk, eq] at ht
  exact ht

lemma Piece.converges (p : Piece d N) {L : ℝ≥0}
    {F : ℕ → E N → E q} {f : E N → E q}
    (hl : ∀ n, LipschitzWith L (F n))
    (ht : ∀ K, IsCompact K → TendstoUniformlyOn F f atTop K)
    (α : AmbientTest q d) :
    (∀ n, IntegrableOn (p.term (F n) α) p.domain) ∧
    IntegrableOn (p.term f α) p.domain ∧
    Tendsto (fun n => ∫ x in p.domain, p.term (F n) α x) atTop
      (𝓝 (∫ x in p.domain, p.term f α x)) := by
  obtain ⟨C,hC⟩ := p.lip
  obtain ⟨r,hr⟩ := (Metric.isBounded_iff_subset_ball 0).mp p.compact.isBounded
  let U := Metric.ball (0 : E d) r
  let ψ := p.parametrization
  have hu : TendstoUniformlyOn (fun n => F n ∘ ψ) (f ∘ ψ) atTop U :=
    ((ht _ ((isCompact_closedBall (0 : E d) r).image hC.continuous)).comp ψ).mono
      (fun x hx => Set.mem_image_of_mem ψ (Metric.ball_subset_closedBall hx))
  let a := fun (s : Rows q d) (g : E N → E q) (x : E d) =>
    p.weight x * (coeff α s (g (ψ x)) * minor (idx s) (jac (g ∘ ψ) x))
  have ha (s : Rows q d) :
      (∀ n, IntegrableOn (a s (F n)) p.domain) ∧ IntegrableOn (a s f) p.domain ∧
      Tendsto (fun n => ∫ x in p.domain, a s (F n) x) atTop
        (𝓝 (∫ x in p.domain, a s f x)) := by
    have hm := minorsWeakStar Metric.isOpen_ball Metric.isBounded_ball
      (fun n => ((hl n).comp hC).lipschitzOnWith) hu (idx s)
    exact compact_test p.compact.measurableSet hr (hm.mul
      (b := fun n x => coeff α s (F n (ψ x))) (c := fun x => coeff α s (f (ψ x)))
      Metric.isOpen_ball
      (fun n => ((coeff_cont α s).comp ((hl n).continuous.comp hC.continuous)).aestronglyMeasurable)
      (fun _ _ _ => coeff_le α s _)
      (fun x hx => ((coeff_cont α s).tendsto _).comp (hu.tendsto_at hx))) p.integrable
  have eq (g : E N → E q) : p.term g α = fun x => ∑ s, a s g x := by
    funext x
    rw [Piece.term, expand, Finset.mul_sum]
    rfl
  have aux (g : E N → E q) (hg : ∀ s, IntegrableOn (a s g) p.domain) :
      IntegrableOn (p.term g α) p.domain ∧
      (∫ x in p.domain, p.term g α x) = ∑ s, ∫ x in p.domain, a s g x := by
    rw [eq]
    exact ⟨integrable_finsetSum _ (fun s _ => hg s), integral_finsetSum _ (fun s _ => hg s)⟩
  have h₁ (n) := aux (F n) (fun s => (ha s).1 n)
  have h₂ := aux f (fun s => (ha s).2.1)
  refine ⟨fun n => (h₁ n).1, h₂.1, ?_⟩
  simp_rw [fun n => (h₁ n).2, h₂.2]
  exact tendsto_finsetSum _ fun s _ => (ha s).2.2

open scoped ContDiff
open SmoothHomotopySpec

private lemma smul_norm_real {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (s : ℝ) (v : V) : ‖s • v‖ = |s| * ‖v‖ := by rw [norm_smul, Real.norm_eq_abs]
private lemma zero_norm_real (V : Type) [NormedAddCommGroup V] : ‖(0 : V)‖ = 0 := norm_zero

lemma frame_norm_le (A : E d →L[ℝ] E N) :
    ‖frameVector (A ∘ EuclideanSpace.basisFun (Fin d) ℝ)‖ ≤ columnJacobian A := by
  let v := A ∘ EuclideanSpace.basisFun (Fin d) ℝ
  have he : exteriorLength (m := d) (frameVector v) = columnJacobian A := by
    have h := image_length A (LinearIsometry.id (R := ℝ) (E := E d)) 1 (abs_one)
    rw [one_smul] at h
    exact h
  rw [← he]
  by_cases hl : LinearIndependent ℝ v
  · obtain ⟨w,s,hw,hs,_⟩ := frame_decomp v hl
    change ‖frameVector v‖ ≤ _
    rw [hs, smul_norm_real s (frameVector w), frame_norm hw, length_smul,
      (orthonormal_unit hw).2]
  · have hz : frameVector v = 0 := image_rank_loss A _ hl
    change ‖frameVector v‖ ≤ _
    rw [hz, zero_norm_real (ExteriorVector N d)]
    exact norm_nonneg _

lemma smooth_bound (p : Piece d N) {L : ℝ≥0} {g : E N → E q}
    (hl : LipschitzWith L g) (hg : ContDiff ℝ ∞ g) (α : AmbientTest q d) :
    (∫⁻ x in p.domain, ‖p.term g α x‖ₑ) ≤
      ENNReal.ofReal (testNorm α * (L : ℝ)^d) * p.cost := by
  obtain ⟨C,hC⟩ := p.lip
  rw [Piece.cost, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_of_ae hC.ae_differentiableAt] with x hx
  let A := fderiv ℝ p.parametrization x
  let B := fderiv ℝ g (p.parametrization x)
  let a := α (g (p.parametrization x))
  have hb : ‖B‖ ≤ L := norm_fderiv_le_of_lipschitz ℝ hl
  have ha : ‖a‖ ≤ testNorm α :=
    (TestFunction.toBoundedContinuousFunctionCLM ℝ α).norm_coe_le_norm _
  have hv : ‖pull α (g ∘ p.parametrization) x‖ ≤
      columnJacobian A * ((L : ℝ)^d * testNorm α) := by
    rw [pull, fderiv_comp x (hg.differentiable (by simp) _) hx]
    refine ((frameVector (A ∘ EuclideanSpace.basisFun (Fin d) ℝ)).le_opNorm
      (exteriorPullback B d a)).trans ?_
    refine mul_le_mul (frame_norm_le A) ?_ (norm_nonneg _) (Real.sqrt_nonneg _)
    have t := pullback_bound (m := d) B a
    rw [comass_eq_norm, comass_eq_norm, Int.toNat_natCast] at t
    exact t.trans (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hb _) ha
      (norm_nonneg _) (by positivity))
  rw [Piece.term, ← ofReal_norm, norm_mul, Real.norm_eq_abs,
    columnJacobianAtENNReal, columnJacobianAt, ite_eq_left hx]
  refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hv (abs_nonneg _))).trans ?_
  rw [ENNReal.ofReal_mul (abs_nonneg _), ENNReal.ofReal_mul (show 0 ≤ columnJacobian A from
    Real.sqrt_nonneg _), mul_comm ((L : ℝ)^d)]
  exact le_of_eq (by change _ = _ * (_ * ENNReal.ofReal (columnJacobian A)); ac_rfl)

lemma Piece.estimate (p : Piece d N) {L : ℝ≥0} {f : E N → E q}
    (hl : LipschitzWith L f) (α : AmbientTest q d) :
    IntegrableOn (p.term f α) p.domain ∧
    (∫⁻ x in p.domain, ‖p.term f α x‖ₑ) ≤
      ENNReal.ofReal (testNorm α * (L : ℝ)^d) * p.cost := by
  classical
  obtain ⟨F,hF⟩ := NormalPush.regularize hl
  have hi := (p.converges hF.lip hF.conv α).2.1
  refine ⟨hi, ?_⟩
  let S := p.term f α ⁻¹' Set.Ici 0
  have hs : NullMeasurableSet S (volume.restrict p.domain) :=
    hi.aemeasurable.nullMeasurable measurableSet_Ici
  let r : Piece d N := { p with
    weight := S.piecewise p.weight (-p.weight)
    integrable := Integrable.piecewise hs (Integrable.integrableOn p.integrable)
      (Integrable.integrableOn (Integrable.neg p.integrable))
    integer := by
      filter_upwards [p.integer] with x hx
      obtain ⟨z,hz⟩ := hx
      by_cases h : x ∈ S
      · exact ⟨z, by simp [h,hz]⟩
      · exact ⟨-z, by simp [h,hz]⟩ }
  have hc : r.cost = p.cost := by
    unfold Piece.cost
    apply lintegral_congr_ae
    filter_upwards with x
    by_cases h : x ∈ S <;> simp [r,h]
  have he : r.term f α = fun x => ‖p.term f α x‖ := by
    funext x
    rw [Real.norm_eq_abs]
    by_cases h : x ∈ S
    · rw [abs_of_nonneg (show 0 ≤ p.term f α x from h)]
      simp [Piece.term,r,h]
    · rw [abs_of_neg (not_le.mp (show ¬ 0 ≤ p.term f α x from h))]
      simp [Piece.term,r,h]
  rw [← ofReal_integral_norm_eq_lintegral_enorm hi, ← he, ← hc]
  apply le_of_tendsto (ENNReal.tendsto_ofReal ((r.converges hF.lip hF.conv α).2.2))
  exact Eventually.of_forall fun n => (Real.ofReal_le_enorm _).trans
    ((enorm_integral_le_lintegral_enorm _).trans (smooth_bound r (hF.lip n) (hF.smooth n) α))

def Represents (T : AmbientCurrent N d) (p : ℕ → Piece d N) : Prop :=
  (∀ i, Set.MapsTo (p i).parametrization (p i).domain (currentSupport T)) ∧
  (∑' i, (p i).cost) ≤ currentMass T ∧
  ∀ β : AmbientTest N d,
    HasSum (fun i => ∫ x in (p i).domain,
      (p i).weight x * pull β (p i).parametrization x) (T β)

lemma Represents.smooth {T : AmbientCurrent N d} {p : ℕ → Piece d N}
    (hp : Represents T p) {f : E N → E q} {χ : E N → ℝ}
    (hc : IsPushCutoff T f χ) (α : AmbientTest q d) :
    HasSum (fun i => ∫ x in (p i).domain, (p i).term f α x)
      (smoothPushPairing T f χ α) := by
  convert hp.2.2 (cutoffPullback f χ α) using 1
  funext i
  apply setIntegral_congr_ae (p i).compact.measurableSet
  obtain ⟨C,hC⟩ := (p i).lip
  filter_upwards [hC.ae_differentiableAt] with x hx h
  have hc1 := hc.2.2.1 _ (hp.1 i h)
  have hχ : χ ((p i).parametrization x) = 1 := hc1.eq_of_nhds
  have hd := (hc.2.2.2 ((p i).parametrization x) (subset_tsupport χ (by simp [Function.mem_support,hχ]))).differentiableAt
    (by simp)
  rw [Piece.term, pull, pull, cutoffPullback_apply hc, hχ, one_smul, fderiv_comp x hd hx]
  rfl
  rfl

lemma Represents.limit {T : AmbientCurrent N d} {p : ℕ → Piece d N}
    (hp : Represents T p) (ht : CompactNormal T) {L : ℝ≥0} {f : E N → E q}
    {S : AmbientCurrent q d} (hl : LipschitzWith L f) (hs : IsPushLimit T f S)
    (α : AmbientTest q d) :
    HasSum (fun i => ∫ x in (p i).domain, (p i).term f α x) (S α) := by
  obtain ⟨F,hF⟩ := NormalPush.regularize hl
  obtain ⟨K,hk,hi,_⟩ := exists_compact_between ht.1 isOpen_univ (Set.subset_univ _)
  have ha : IsSmoothApproximation (currentSupport T) f F :=
    ⟨K,⟨hk,hi⟩,hF.conv K hk,L,L.coe_nonneg, fun n _ _ =>
      ⟨(hF.smooth n).contDiffAt, norm_fderiv_le_of_lipschitz ℝ (hF.lip n)⟩⟩
  obtain ⟨χ,hχ⟩ := NormalPush.witness ht ha
  let a := fun (g : E N → E q) (i : ℕ) => ∫ x in (p i).domain, (p i).term g α x
  let B := ENNReal.ofReal (testNorm α * (L : ℝ)^d)
  have hc : (∑' i, (p i).cost) ≠ ⊤ := (hp.2.1.trans_lt ht.2.1).ne
  have hb := (ENNReal.summable_toReal hc).mul_left B.toReal
  have bd (g : E N → E q) (hg : LipschitzWith L g) (i : ℕ) :
      ‖a g i‖ ≤ B.toReal * (p i).cost.toReal := by
    rw [← ENNReal.toReal_mul, ← toReal_enorm]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ne_top_of_le_ne_top hc (ENNReal.le_tsum (f := fun j => (p j).cost) i)))
      ((enorm_integral_le_lintegral_enorm _).trans ((p i).estimate hg α).2)
  have h₁ : Tendsto (fun n => ∑' i, a (F n) i) atTop (𝓝 (∑' i, a f i)) :=
    tendsto_tsum_of_dominated_convergence (f := fun n => a (F n)) hb
      (fun i => ((p i).converges hF.lip hF.conv α).2.2)
      (Eventually.of_forall fun n => bd _ (hF.lip n))
  have h₂ := (hs α).2 F χ hχ
  have he : (fun n => ∑' i, a (F n) i) =
      (fun n => smoothPushPairing T (F n) (χ n) α) :=
    funext fun n => (hp.smooth (hχ.2 n) α).tsum_eq
  rw [he] at h₁
  rw [← tendsto_nhds_unique h₁ h₂]
  exact (Summable.of_norm_bounded hb (bd _ hl)).hasSum

theorem pairing_of_representation
    (h : ∀ {d N : ℕ} {T : AmbientCurrent N d}, CompactNormal T → IsIntegerRectifiable T →
      ∃ p, Represents T p) : TangentialPush.Spec.pairing := by
  intro d N T ht hr
  obtain ⟨p,hp⟩ := h ht hr
  refine ⟨p,hp.1,hp.2.1,?_⟩
  intro q f L S hl hs α
  exact ⟨fun i => (p i).estimate hl α, hp.limit ht hl hs α⟩

def emptyPiece (d N : ℕ) : Piece d N where
  domain := ∅
  compact := isCompact_empty
  parametrization := fun _ => 0
  lip := ⟨0,LipschitzWith.of_dist_le_mul (by simp)⟩
  lower := ⟨0,by simp⟩
  weight := fun _ => 0
  integrable := by simp
  integer := by simp

lemma represents_zero : Represents (0 : AmbientCurrent N d) (fun _ => emptyPiece d N) := by
  refine ⟨fun i => Set.mapsTo_empty _ _, ?_, fun β => ?_⟩
  · simp [Piece.cost, emptyPiece]
  · simp [emptyPiece]

lemma product_zero {m : ℤ} {P : AmbientCurrent (N+1) (m+1)}
    (hp : IsIntervalProduct (0 : AmbientCurrent N m) P) : IsIntegerRectifiable P := by
  left
  apply ContinuousLinearMap.ext
  intro α
  simp [hp α, intervalPairing]

def cylinder (g : E d → E N) (z : E (d+1)) : E (N+1) :=
  timeSlice (z 0) (g (spaceProjection d z))

lemma project_slice (t : ℝ) (x : E d) : spaceProjection d (timeSlice t x) = x := by
  ext i
  change (timeSlice t x) i.succ = x i
  simp [timeSlice]

lemma cylinder_deriv {g : E d → E N} {x : E d} (hg : DifferentiableAt ℝ g x)
    (t : ℝ) :
    HasFDerivAt (cylinder g)
      ((EuclideanSpace.proj (0 : Fin (d+1)) : E (d+1) →L[ℝ] ℝ).smulRight
        (timeSlice 1 (0 : E N)) +
        (spaceInclusion N).comp ((fderiv ℝ g x).comp (spaceProjection d))) (timeSlice t x) := by
  let z := timeSlice t x
  have h : HasFDerivAt g (fderiv ℝ g x) (spaceProjection d z) := by
    rw [show spaceProjection d z = x from project_slice t x]
    exact hg.hasFDerivAt
  rw [show cylinder g = fun y : E (d+1) => y 0 • timeSlice 1 (0 : E N) +
      spaceInclusion N (g (spaceProjection d y)) from funext fun y => SmoothPush.affine _ _]
  exact (((EuclideanSpace.proj (0 : Fin (d+1)) : E (d+1) →L[ℝ] ℝ).hasFDerivAt).smul_const
    (timeSlice 1 (0 : E N))).add ((spaceInclusion N).hasFDerivAt.comp z
      (h.comp z (spaceProjection d).hasFDerivAt))

lemma basis_time :
    EuclideanSpace.basisFun (Fin (d+1)) ℝ 0 = timeSlice 1 (0 : E d) := by
  ext i
  cases i using Fin.cases <;> simp [timeSlice, EuclideanSpace.single]

lemma basis_space (i : Fin d) :
    EuclideanSpace.basisFun (Fin (d+1)) ℝ i.succ =
      timeSlice 0 (EuclideanSpace.basisFun (Fin d) ℝ i) := by
  ext j
  cases j using Fin.cases <;> simp [timeSlice, EuclideanSpace.single, PiLp.single_apply, Pi.single_apply]

lemma cylinder_pull {g : E d → E N} {x : E d} (hg : DifferentiableAt ℝ g x)
    (t : ℝ) (α : AmbientTest (N+1) (↑d+1)) :
    pull (d := d+1) α (cylinder g) (timeSlice t x) = pull (sliceTest d α t) g x := by
  have e : cylinder g (timeSlice t x) = timeSlice t (g x) := by
    simp [cylinder,project_slice, show timeSlice t x 0 = t by simp [timeSlice]]
  rw [pull, e, (cylinder_deriv hg t).fderiv]
  change α (timeSlice t (g x)) _ = α (timeSlice t (g x))
    (Matrix.vecCons (timeSlice 1 (0 : E N)) (fun i =>
      spaceInclusion N (fderiv ℝ g x (EuclideanSpace.basisFun (Fin d) ℝ i))))
  congr 1
  funext i
  cases i using Fin.cases
  · simp only [basis_time,add_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply,project_slice,map_zero,add_zero,Matrix.cons_val_zero]
    change timeSlice 1 (0 : E d) 0 • _ = _
    simp [timeSlice]
  · rename_i j
    simp only [basis_space,add_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply,project_slice,Matrix.cons_val_succ]
    change timeSlice 0 (EuclideanSpace.basisFun (Fin d) ℝ j) 0 • _ + _ = _
    simp [timeSlice]

lemma Represents.cylinder_pairing {T : AmbientCurrent N d} {p : ℕ → Piece d N}
    (hp : Represents T p) {P : AmbientCurrent (N+1) (↑d+1)}
    (hP : IsIntervalProduct T P) (α : AmbientTest (N+1) (↑d+1)) :
    P α = ∫ s in (0 : ℝ)..1, ∑' i, ∫ x in (p i).domain,
      (p i).weight x * pull (d := d+1) α (cylinder (p i).parametrization) (timeSlice s x) := by
  rw [hP, intervalPairing]
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only
  rw [← (hp.2.2 (sliceTest d α s)).tsum_eq]
  apply tsum_congr
  intro i
  obtain ⟨C,hC⟩ := (p i).lip
  apply setIntegral_congr_ae (p i).compact.measurableSet
  filter_upwards [hC.ae_differentiableAt] with x hx _
  rw [cylinder_pull hx]

lemma mass_support {m : ℤ} {T : AmbientCurrent N m} (ht : CompactNormal T)
    (h : HasLocallyFiniteMass T) {μ : Measure (E N)}
    (hm : (currentMeasure T h).map Subtype.val = μ) :
    μ Set.univ = currentMass T ∧ μ (currentSupport T)ᶜ = 0 := by
  rw [← hm]
  constructor
  · rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, currentMass,
      (CurrentMeasure.representation T h).2.2]
    rfl
  · rw [Measure.map_apply measurable_subtype_coe ht.1.measurableSet.compl,
      CurrentMeasure.support T h]
    exact measure_mono_null (fun x hx hmem => hx (Set.mem_image_of_mem _ hmem))
      Measure.measure_compl_support

lemma point_mass {T : AmbientCurrent N 0} (ht : CompactNormal T) {w : E N → ℝ}
    (hc : (Function.support w).Countable) (hi : ∀ x, ∃ z : ℤ, w x = z)
    (hf : ∀ K : Set (E N), IsCompact K → (K ∩ Function.support w).Finite)
    (ha : ∀ β : AmbientTest N 0, HasSum (fun x => w x * β x (fun _ => 0)) (T β)) :
    (∑' x, ENNReal.ofReal |w x|) = currentMass T ∧ Function.support w ⊆ currentSupport T := by
  classical
  let u := fun i : ℕ => if i = 0 then w else 0
  have hu (i) : Function.support (u i) ⊆ (⊤ : TopologicalSpace.Opens (E N)) ∧
      (Function.support (u i)).Countable := by
    refine ⟨Set.subset_univ _,?_⟩
    by_cases h : i = 0 <;> simp [u,h,hc]
  have hl (K : Set (E N)) (hk : IsCompact K) (_ : K ⊆ (⊤ : TopologicalSpace.Opens (E N))) :
      (∑' i, ∑' x : K, ENNReal.ofReal |u i x|) < ⊤ := by
    rw [tsum_eq_single 0 (fun i h => by simp [u,h])]
    let S : Set K := Subtype.val ⁻¹' Function.support w
    have hs : S.Finite := ((hf K hk).preimage Subtype.val_injective.injOn).subset
      fun x hx => ⟨x.property,hx⟩
    rw [tsum_eq_sum (s := hs.toFinset) (fun x hx => by
      have e : w x = 0 := not_not.mp (fun h => hx (hs.mem_toFinset.mpr h))
      simp [u,e])]
    exact ENNReal.sum_lt_top.mpr fun _ _ => ENNReal.ofReal_lt_top
  obtain ⟨v,R,hv,_,hr,h,hm⟩ := OrientedSuperposition.points (b := true) u hu (by
    intro _ i x
    by_cases h : i = 0
    · simpa [u,h] using hi x
    · exact ⟨0,by simp [u,h]⟩) hl
  have ev : v = w := by
    funext x
    rw [← (hv x).tsum_eq, tsum_eq_single 0 (fun i h => by simp [u,h])]
    simp [u]
  subst v
  have er : R = T := ContinuousLinearMap.ext fun β => (hr β).1.unique (ha β)
  subst R
  obtain ⟨hmass,hnull⟩ := mass_support ht h hm
  constructor
  · simpa [Measure.sum_apply] using hmass
  · intro x hx
    by_contra hn
    have e := (ENNReal.le_tsum (f := fun y => (ENNReal.ofReal |w y| •
      Measure.dirac y) (currentSupport T)ᶜ) x)
    rw [Measure.sum_apply _ ht.1.measurableSet.compl] at hnull
    rw [hnull] at e
    simp [Measure.smul_apply,hn] at e
    exact hx e

def atom (x : E N) (r : ℝ) (h : ∃ z : ℤ, r = z) : Piece 0 N where
  domain := Set.univ
  compact := isCompact_univ
  parametrization := fun _ => x
  lip := ⟨0,LipschitzWith.of_dist_le_mul (by simp)⟩
  lower := ⟨0, fun a _ b _ => by rw [Subsingleton.elim a b]; simp⟩
  weight := fun _ => r
  integrable := by
    rw [volume_euclideanSpace_eq_dirac]
    simp
  integer := Eventually.of_forall fun _ => h

lemma atom_cost (x : E N) (r : ℝ) (h : ∃ z : ℤ, r = z) :
    (atom x r h).cost = ENNReal.ofReal |r| := by
  have he : columnJacobianAt (fun _ : E 0 => x) 0 = 1 := by
    rw [columnJacobianAt, ite_eq_left (differentiableAt_const _),columnJacobian,
      ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 0) ℝ).toBasis,
      Matrix.det_isEmpty,Real.sqrt_one]
  simp [Piece.cost,atom,volume_euclideanSpace_eq_dirac,columnJacobianAtENNReal,he]

lemma atom_apply (x : E N) (r : ℝ) (h : ∃ z : ℤ, r = z) (β : AmbientTest N 0) :
    (∫ a in (atom x r h).domain,
      (atom x r h).weight a * pull β (atom x r h).parametrization a) = r * β x (fun _ => 0) := by
  simp [atom,volume_euclideanSpace_eq_dirac,pull]


lemma carrier_measure {M : Set (E N)} {θ : E N → ℝ} {ξ : E N → ExteriorVector N d}
    (hm : OrientedCarrier true ⊤ d M θ ξ)
    (ht : CompactNormal (orientedCurrent ⊤ d M θ ξ)) :
    IsFiniteMeasure ((H d).restrict M) ∧ IntegrableOn θ M (H d) ∧
    (∀ᵐ x ∂(H d).restrict M, x ∈ currentSupport (orientedCurrent ⊤ d M θ ξ)) ∧
    orientedMassMeasure d M θ Set.univ = currentMass (orientedCurrent ⊤ d M θ ξ) := by
  obtain ⟨h,hμ⟩ := OrientedSuperposition.mass hm
  obtain ⟨he,hz⟩ := mass_support ht h hμ
  have le : (H d).restrict M ≤ orientedMassMeasure d M θ := by
    have hh : (1 : E N → ℝ≥0∞) ≤ᵐ[(H d).restrict M] (fun x => ENNReal.ofReal |θ x|) := by
      filter_upwards [hm.2.2.2.2.2.2.2.1 rfl] with x hx
      obtain ⟨n,hn,hn'⟩ := hx
      change 1 ≤ ENNReal.ofReal |θ x|
      rw [hn',abs_of_nonneg (Nat.cast_nonneg n),← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by exact_mod_cast hn)
    simpa only [withDensity_one] using! withDensity_mono hh
  have hf : orientedMassMeasure d M θ Set.univ < ⊤ := he.trans_lt ht.2.1
  refine ⟨⟨(le Set.univ).trans_lt hf⟩,⟨?_,?_⟩,?_,he⟩
  · have ha := hm.2.2.2.2.2.1.aestronglyMeasurable
    simpa only [TopologicalSpace.Opens.coe_top,Measure.restrict_univ] using! ha
  · rw [orientedMassMeasure,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at hf
    simpa only [HasFiniteIntegral,Real.enorm_eq_ofReal_abs] using hf
  · exact measure_mono_null (Set.Subset.rfl) (le_zero_iff.mp ((le _).trans hz.le))

open private A056.OrientedSuperposition.unit_of_frame from MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.OrientedSuperposition

def blade (A : E d →L[ℝ] E N) := frameVector (A ∘ EuclideanSpace.basisFun (Fin d) ℝ)

lemma blade_norm (A : E d →L[ℝ] E N) (hi : Function.Injective A) :
    ‖blade A‖ = columnJacobian A := by
  let v := A ∘ EuclideanSpace.basisFun (Fin d) ℝ
  have hl : LinearIndependent ℝ v :=
    (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.linearIndependent.map'
      A.toLinearMap (LinearMap.ker_eq_bot.mpr hi)
  have he := image_length A (LinearIsometry.id (R := ℝ) (E := E d)) 1 abs_one
  rw [one_smul] at he
  have hh : exteriorLength (m := d) (frameVector v) = columnJacobian A := he
  obtain ⟨w,s,hw,hs,_⟩ := frame_decomp v hl
  change ‖frameVector v‖ = _
  rw [← hh,hs,smul_norm_real s (frameVector w),frame_norm hw,length_smul,
    (orthonormal_unit hw).2]

private lemma real_smul_neg {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (s : ℝ) (v : V) : s • -v = -(s • v) := smul_neg s v

lemma signed_frame (hd : 1 ≤ d) (A : E d →L[ℝ] E N) (hi : Function.Injective A)
    {P : G N d} (hp : A.range = planeSubspace P)
    {ξ : ExteriorVector N d} (hξ : OrientsPlane (m := d) ξ P) :
    columnJacobian A • ξ = blade A ∨ columnJacobian A • ξ = -blade A := by
  have h0 : columnJacobian A ≠ 0 := by
    rw [GramVolumes.column_eq]
    exact (A.toLinearMap.normDet_ne_zero_tfae.out 1 5).mpr hi
  have hn : blade A ≠ 0 := by
    intro h
    exact h0 ((blade_norm A hi).symm.trans ((congrArg Norm.norm h).trans
      (zero_norm_real (ExteriorVector N d))))
  have ho := A056.OrientedSuperposition.unit_of_frame hd (P := P) (A ∘ EuclideanSpace.basisFun (Fin d) ℝ)
    (fun i => by rw [← hp]; exact ⟨_,rfl⟩) hn
  change OrientsPlane (m := d) (‖blade A‖⁻¹ • blade A) P at ho
  rw [blade_norm A hi] at ho
  rcases OrientedSuperposition.orientation_sign hξ ho with e|e
  · left; rw [e,smul_inv_smul₀ h0]
  · right; rw [e,real_smul_neg (V := ExteriorVector N d) _ _,smul_inv_smul₀ h0]

open private A056.Chart.chartMap from MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.ChartBlowup
open private A056.Area.jac_meas from MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C02_AREA

lemma chart_integral (hd : 1 ≤ d) (hn : d ≤ N)
    {K : Set (E d)} {g : E d → E N} {L : ℝ≥0}
    (hk : NullMeasurableSet K volume) (hl : LipschitzWith L g) (hi : Set.InjOn g K)
    (hg : ∀ x ∈ K, DifferentiableAt ℝ g x ∧ Function.Injective (fderiv ℝ g x))
    {u : E N → ℝ} (hu : IntegrableOn u (g '' K) (H d)) :
    (∫ x in g '' K, u x ∂H d) = ∫ x in K, columnJacobianAt g x * u (g x) := by
  have he := A056.Chart.chartMap hd hn hl hg hi hk
  have hj := A056.Area.jac_meas isOpen_univ
    (show LocallyLipschitzOn Set.univ g from fun _ _ =>
      ⟨L,Set.univ,Filter.univ_mem,hl.lipschitzOnWith⟩)
  rw [Measure.restrict_univ] at hj
  have hm : AEMeasurable (columnJacobianAtENNReal g) (volume.restrict K) :=
    hj.ennreal_ofReal.restrict
  unfold IntegrableOn at hu
  rw [← he] at hu ⊢
  rw [integral_map hl.continuous.measurable.aemeasurable hu.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul₀ hm
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem₀ hk] with x hx
  simp [columnJacobianAtENNReal,columnJacobianAt,(hg x hx).1, columnJacobian_nonneg]

structure Patch (d N : ℕ) where
  K : Set (E d)
  compact : IsCompact K
  g : E d → E N
  lip : ∃ L, LipschitzWith L g
  lower : ∃ B : ℝ≥0, ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ B * dist (g x) (g y)
  deriv : ∀ x ∈ K, DifferentiableAt ℝ g x ∧ Function.Injective (fderiv ℝ g x)
  A : Set (E d)
  sub : A ⊆ K
  meas : NullMeasurableSet A volume
  z : ℤ

namespace Patch
variable (c : Patch d N)

def piece : Piece d N where
  domain := c.K
  compact := c.compact
  parametrization := c.g
  lip := c.lip
  lower := c.lower
  weight := c.A.indicator (fun _ => (c.z : ℝ))
  integrable := by
    apply Integrable.indicator₀ _ (c.meas.mono Measure.restrict_le_self)
    exact integrableOn_const c.compact.measure_lt_top.ne
  integer := by
    filter_upwards with x
    by_cases h : x ∈ c.A
    · exact ⟨c.z,by simp [h]⟩
    · exact ⟨0,by simp [h]⟩

lemma inj : Set.InjOn c.g c.K := by
  obtain ⟨B,hB⟩ := c.lower
  intro x hx y hy h
  exact dist_le_zero.mp (by simpa [h] using hB x hx y hy)

lemma cost (hd : 1 ≤ d) (hn : d ≤ N) :
    c.piece.cost = ENNReal.ofReal |(c.z : ℝ)| * H d (c.g '' c.A) := by
  obtain ⟨L,hl⟩ := c.lip
  have he := A056.Chart.chartMap hd hn hl (fun x hx => c.deriv x (c.sub hx))
    (c.inj.mono c.sub) c.meas
  have eq := congrArg (fun μ => μ Set.univ) he
  simp only [Measure.map_apply hl.continuous.measurable MeasurableSet.univ,Set.preimage_univ,
    withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,Measure.restrict_apply
    MeasurableSet.univ,Set.univ_inter] at eq
  rw [← eq,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hw (x) : ENNReal.ofReal |c.piece.weight x| * columnJacobianAtENNReal c.g x =
      c.A.indicator (fun a => ENNReal.ofReal |(c.z : ℝ)| * columnJacobianAtENNReal c.g a) x := by
    by_cases hx : x ∈ c.A <;> simp [piece,hx]
  unfold Piece.cost
  change (∫⁻ x in c.K, ENNReal.ofReal |c.piece.weight x| * columnJacobianAtENNReal c.g x) = _
  simp_rw [hw]
  rw [lintegral_indicator₀ (c.meas.mono Measure.restrict_le_self),
    Measure.restrict_restrict_of_subset c.sub]

lemma pairing (hd : 1 ≤ d) (hn : d ≤ N) {θ : E N → ℝ} {ξ : E N → ExteriorVector N d}
    (hs : ∀ x ∈ c.A, columnJacobianAt c.g x • (θ (c.g x) • ξ (c.g x)) =
      (c.z : ℝ) • blade (fderiv ℝ c.g x))
    (β : AmbientTest N d) (hu : IntegrableOn (fun y => θ y * ξ y (β y)) (c.g '' c.A) (H d)) :
    (∫ x in c.piece.domain, c.piece.weight x * pull β c.piece.parametrization x) =
      ∫ y in c.g '' c.A, θ y * ξ y (β y) ∂H d := by
  obtain ⟨L,hl⟩ := c.lip
  rw [chart_integral hd hn c.meas hl (c.inj.mono c.sub) (fun x hx => c.deriv x (c.sub hx)) hu]
  change (∫ x in c.K, c.A.indicator (fun _ => (c.z : ℝ)) x * pull β c.g x) = _
  simp_rw [← Set.indicator_mul_left]
  rw [integral_indicator₀ (c.meas.mono Measure.restrict_le_self),
    Measure.restrict_restrict_of_subset c.sub]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem₀ c.meas] with x hx
  exact congrArg (fun v : ExteriorVector N d => v (β (c.g x))) (hs x hx).symm

end Patch

open Function Set

namespace Patch
variable (c : Patch d N)

def image := c.g '' c.A

structure Valid (M : Set (E N)) (θ : E N → ℝ) (ξ : E N → ExteriorVector N d) : Prop where
  support : MapsTo c.g c.K (currentSupport (orientedCurrent ⊤ d M θ ξ))
  subset : c.image ⊆ M
  nullMeas : NullMeasurableSet c.image (H d)
  abs : ∀ y ∈ c.image, |θ y| = |(c.z : ℝ)|
  signed : ∀ x ∈ c.A, columnJacobianAt c.g x • (θ (c.g x) • ξ (c.g x)) =
    (c.z : ℝ) • blade (fderiv ℝ c.g x)

variable {c} {M : Set (E N)} {θ : E N → ℝ} {ξ : E N → ExteriorVector N d}

lemma Valid.mass (hc : c.Valid M θ ξ) (hd : 1 ≤ d) (hn : d ≤ N) :
    c.piece.cost = ∫⁻ y in c.image, ENNReal.ofReal |θ y| ∂H d := by
  rw [c.cost hd hn]
  have he : (fun y => ENNReal.ofReal |θ y|) =ᵐ[(H d).restrict c.image]
      fun _ => ENNReal.ofReal |(c.z : ℝ)| := by
    filter_upwards [ae_restrict_mem₀ hc.nullMeas] with y hy
    rw [hc.abs y hy]
  rw [lintegral_congr_ae he, setLIntegral_const]
  rfl

end Patch

lemma eval_integrable {M : Set (E N)} {θ : E N → ℝ} {ξ : E N → ExteriorVector N d}
    (hm : OrientedCarrier true ⊤ d M θ ξ)
    (hi : IntegrableOn θ M (H d)) (β : AmbientTest N d) :
    IntegrableOn (fun y => θ y * ξ y (β y)) M (H d) := by
  have he : AEStronglyMeasurable (fun y => ξ y (β y)) ((H d).restrict M) :=
    (show Continuous (fun p : ExteriorVector N d × Covector N d => p.1 p.2) from
      continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
        (hm.2.2.2.2.2.2.1.prodMk β.continuous.aestronglyMeasurable)
  obtain ⟨P,_,hp⟩ := hm.2.2.2.2.2.2.2.2
  refine (hi.norm.mul_const (testNorm β)).mono' (hi.aestronglyMeasurable.mul he) ?_
  filter_upwards [hp] with y hy
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have hu : ‖ξ y‖ = 1 := (massNorm_eq_norm (m := d) _).symm.trans (unit_mass (m := d) hy.1)
  exact ((ξ y).le_opNorm (β y)).trans (by
    rw [hu,one_mul]
    exact (TestFunction.toBoundedContinuousFunctionCLM ℝ β).norm_coe_le_norm _)


lemma glue {M : Set (E N)} {θ : E N → ℝ} {ξ : E N → ExteriorVector N d}
    (hm : OrientedCarrier true ⊤ d M θ ξ)
    (ht : CompactNormal (orientedCurrent ⊤ d M θ ξ))
    (c : ℕ → Patch d N) (hv : ∀ i, (c i).Valid M θ ξ)
    (hp : Pairwise (Disjoint on fun i => (c i).image))
    (he : (⋃ i, (c i).image) =ᵐ[H d] M) :
    Represents (orientedCurrent ⊤ d M θ ξ) (fun i => (c i).piece) := by
  have hd : 1 ≤ d := by exact_mod_cast hm.1
  have hn : d ≤ N := by exact_mod_cast hm.2.1
  have hnm := fun i => (hv i).nullMeas
  have ha : Pairwise (AEDisjoint (H d) on fun i => (c i).image) :=
    hp.mono (fun _ _ h => h.aedisjoint)
  obtain ⟨_,hi,_,hk⟩ := carrier_measure hm ht
  refine ⟨fun i => (hv i).support,?_,?_⟩
  · rw [← hk, orientedMassMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← Measure.restrict_congr_set he, Measure.restrict_iUnion_ae ha hnm,lintegral_sum_measure]
    exact ENNReal.tsum_le_tsum fun i => ((hv i).mass hd hn).le
  intro β
  have hj := eval_integrable hm hi β
  have hu := hasSum_integral_iUnion_ae hnm ha
    (show IntegrableOn (fun y => θ y * ξ y (β y)) (⋃ i, (c i).image) (H d) from
      by rw [IntegrableOn,Measure.restrict_congr_set he]; exact hj)
  rw [Measure.restrict_congr_set he] at hu
  rw [orientedCurrent_apply hm]
  convert hu using 1
  funext i
  exact (c i).pairing hd hn (hv i).signed β (hj.mono_set (hv i).subset)
  rfl

open private A056.Chart.param from MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.ChartBlowup

lemma Patch.trim {M : Set (E N)} {θ : E N → ℝ} {ξ : E N → ExteriorVector N d}
    {c : Patch d N} (hv : c.Valid M θ ξ) {S : Set (E N)} (hs : S ⊆ c.image)
    (hm : NullMeasurableSet S (H d)) : ∃ b : Patch d N, b.Valid M θ ξ ∧ b.image = S := by
  let A := c.g ⁻¹' S ∩ c.A
  have he : c.g '' A = S := (image_preimage_inter c.g c.A S).trans
    (inter_eq_self_of_subset_left hs)
  obtain ⟨L,hl⟩ := c.lip
  obtain ⟨B,hb⟩ := c.lower
  have hk : A ⊆ c.K := inter_subset_right.trans c.sub
  have ha := (A056.Chart.param c.compact hl hb hk (by rw [he];exact hm)).2
  let b := { c with A := A, sub := hk, meas := ha }
  refine ⟨b,⟨hv.support, he.subset.trans (hs.trans hv.subset), ?_, ?_, ?_⟩,he⟩
  · change NullMeasurableSet (c.g '' A) (H d)
    rwa [he]
  · intro y hy
    exact hv.abs _ (hs (he ▸ (show y ∈ c.g '' A from hy)))
  · exact fun x hx => hv.signed x hx.2

def Patched (T : AmbientCurrent N d) : Prop :=
  ∃ c : ℕ → Patch d N, Represents T (fun i => (c i).piece)

def blank (d N : ℕ) : Patch d N :=
  ⟨∅,isCompact_empty,fun _ => 0,(emptyPiece d N).lip,(emptyPiece d N).lower,
    by simp, ∅, subset_rfl, MeasurableSet.empty.nullMeasurableSet,0⟩

lemma blank_eq : (blank d N).piece = emptyPiece d N := by
  simp [blank,Patch.piece,emptyPiece]

lemma patched_zero : Patched (0 : AmbientCurrent N d) := by
  refine ⟨fun _ => blank d N, ?_⟩
  simp_rw [blank_eq]
  exact represents_zero

lemma atom_patch (x : E N) (r : ℝ) (h : ∃ z : ℤ, r = z) :
    ∃ c : Patch 0 N, c.piece = atom x r h := by
  obtain ⟨z,rfl⟩ := h
  let c : Patch 0 N := ⟨univ,isCompact_univ,fun _ => x,
    ⟨0,LipschitzWith.of_dist_le_mul (by simp)⟩,
    ⟨0,fun a _ b _ => by rw [Subsingleton.elim a b]; simp⟩,
    fun a _ => ⟨differentiableAt_const _,fun _ _ _ => Subsingleton.elim _ _⟩,
    univ,subset_rfl,MeasurableSet.univ.nullMeasurableSet,z⟩
  exact ⟨c, by simp [c,Patch.piece,atom]⟩

lemma glue_cover {M : Set (E N)} {θ : E N → ℝ} {ξ : E N → ExteriorVector N d}
    (hm : OrientedCarrier true ⊤ d M θ ξ)
    (ht : CompactNormal (orientedCurrent ⊤ d M θ ξ))
    (c : ℕ → Patch d N) (hv : ∀ i, (c i).Valid M θ ξ)
    (he : ∀ᵐ y ∂(H d).restrict M, ∃ i, y ∈ (c i).image) :
    Patched (orientedCurrent ⊤ d M θ ξ) := by
  let S := fun i => (c i).image
  have hn : ∀ i, NullMeasurableSet (S i) (H d) := fun i => (hv i).nullMeas
  choose b hb hb' using fun i => Patch.trim (hv i) (disjointed_subset S i)
    (NullMeasurableSet.disjointed hn i)
  refine ⟨b,glue hm ht b hb ?_ ?_⟩
  · simp_rw [hb']
    exact disjoint_disjointed _
  · simp_rw [hb',iUnion_disjointed]
    filter_upwards [(ae_restrict_iff'₀ hm.2.2.2.1).mp he] with y hy
    exact propext ⟨fun h => iUnion_subset (fun i => (hv i).subset) h,
      fun h => mem_iUnion.mpr (hy h)⟩

open private A056.OrientedSuperposition.frame_cont from MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.OrientedSuperposition

lemma blade_cont : Continuous (blade (d := d) (N := N)) := by
  apply A056.OrientedSuperposition.frame_cont.comp
  exact continuous_pi fun i => continuous_id.clm_apply continuous_const

def layer {θ : E N → ℝ} (ξ : E N → ExteriorVector N d)
    (B : E N → ExteriorVector N d) (z : ℤ) : Set (E N) :=
  {y | |θ y| = |(z : ℝ)|} ∩ {y | ‖B y‖ • (θ y • ξ y) = (z : ℝ) • B y}

lemma layer_nm {μ : Measure (E N)} {θ : E N → ℝ} {ξ B : E N → ExteriorVector N d}
    (ht : AEStronglyMeasurable θ μ) (hx : AEStronglyMeasurable ξ μ)
    (hb : AEStronglyMeasurable B μ) (z : ℤ) :
    NullMeasurableSet (layer (θ := θ) ξ B z) μ := by
  refine NullMeasurableSet.inter ?_ ?_
  · exact ht.norm.nullMeasurableSet_eq_fun aestronglyMeasurable_const
  · have aux {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
        (v w : E N → V) (hv : AEStronglyMeasurable v μ) (hw : AEStronglyMeasurable w μ) :
        NullMeasurableSet {y | ‖w y‖ • (θ y • v y) = (z : ℝ) • w y} μ :=
      (hw.norm.smul (ht.smul hv)).nullMeasurableSet_eq_fun
        ((aestronglyMeasurable_const (b := (z : ℝ))).smul hw)
    exact aux (V := ExteriorVector N d) ξ B hx hb

lemma layer_exists {θ : E N → ℝ} {ξ B : E N → ExteriorVector N d} {y : E N}
    (ht : ∃ n : ℕ, 0 < n ∧ θ y = n)
    (hs : ‖B y‖ • ξ y = B y ∨ ‖B y‖ • ξ y = -B y) :
    ∃ z : ℤ, y ∈ layer (θ := θ) ξ B z := by
  obtain ⟨n,_,hn⟩ := ht
  rcases hs with hs|hs
  · refine ⟨n, ?_, ?_⟩
    · simp [hn]
    · rw [mem_ofPred_eq,smul_comm,hs,hn,Int.cast_natCast]
  · refine ⟨-(n : ℤ), ?_, ?_⟩
    · simp [hn]
    · rw [mem_ofPred_eq,smul_comm,hs,hn,Int.cast_neg,Int.cast_natCast,real_smul_neg (V := ExteriorVector N d)]
      exact (neg_smul _ _).symm

lemma layers {M : Set (E N)} {θ : E N → ℝ} {ξ : E N → ExteriorVector N d}
    (hm : OrientedCarrier true ⊤ d M θ ξ)
    (ht : CompactNormal (orientedCurrent ⊤ d M θ ξ))
    {K : Set (E d)} {g : E d → E N} {L R : ℝ≥0}
    (hk : IsCompact K) (hl : LipschitzWith L g)
    (hg : ∀ x ∈ K, DifferentiableAt ℝ g x ∧ Injective (fderiv ℝ g x))
    (hb : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ R * dist (g x) (g y)) :
    ∃ c : ℤ → Patch d N, (∀ z, (c z).Valid M θ ξ) ∧
      ∀ᵐ y ∂(H d).restrict M, y ∈ g '' K → ∃ z, y ∈ (c z).image := by
  have hd : 1 ≤ d := by exact_mod_cast hm.1
  have hn : d ≤ N := by exact_mod_cast hm.2.1
  obtain ⟨hf,hi,hs,_⟩ := carrier_measure hm ht
  have hM : NullMeasurableSet M (H d) := hm.2.2.2.1
  obtain ⟨T,_,hT,_⟩ := flatBlowup hd hn hM hm.2.2.2.2.1 inferInstance
  obtain ⟨hiv,hlip⟩ := ChartDifferential.invLip hb
  obtain ⟨r,hr,he,_⟩ := LipschitzExtension.extendVector hlip
  have hr' : LeftInvOn r g K := fun x hx => (he (mem_image_of_mem g hx)).trans (hiv hx)
  have hplane := ChartDifferential.range_chart hd hn hM (T := T)
    (hT.mono fun _ h => h.1) hk hl hg hb hr'
  let B := fun y => blade (fderiv ℝ g (r y))
  have hmB : AEStronglyMeasurable B ((H d).restrict M) :=
    blade_cont.comp_aestronglyMeasurable
      (((measurable_fderiv ℝ g).comp hr.continuous.measurable).aestronglyMeasurable)
  let K' := K ∩ g ⁻¹' currentSupport (orientedCurrent ⊤ d M θ ξ)
  have hk' : IsCompact K' := hk.inter_right (ht.1.isClosed.preimage hl.continuous)
  let S := fun z => (layer (θ := θ) ξ B z ∩ M) ∩ (g '' K')
  have hnS (z) : NullMeasurableSet (S z) (H d) :=
    ((nullMeasurableSet_restrict hM).mp (layer_nm hi.aestronglyMeasurable
      hm.2.2.2.2.2.2.1 hmB z)).inter (hk'.image hl.continuous).measurableSet.nullMeasurableSet
  have ex (z : ℤ) : ∃ c : Patch d N, c.Valid M θ ξ ∧ c.image = S z := by
    let A := g ⁻¹' S z ∩ K'
    have eq : g '' A = S z := (image_preimage_inter g K' (S z)).trans
      (inter_eq_self_of_subset_left inter_subset_right)
    have ha := (A056.Chart.param hk hl hb (show A ⊆ K from fun _ h => h.2.1)
      (by rw [eq];exact hnS z)).2
    let c : Patch d N := ⟨K',hk',g,⟨L,hl⟩,⟨R,fun x hx y hy => hb x hx.1 y hy.1⟩,
      fun x hx => hg x hx.1,A,inter_subset_right,ha,z⟩
    refine ⟨c,⟨fun _ hx => hx.2,fun _ h => (eq.subset h).1.2, ?_,
      fun _ h => (eq.subset h).1.1.1, ?_⟩,eq⟩
    · change NullMeasurableSet (g '' A) (H d)
      rw [eq]; exact hnS z
    · intro x hx
      have h : g x ∈ S z := hx.1
      have es : ‖B (g x)‖ • (θ (g x) • ξ (g x)) = (z : ℝ) • B (g x) := h.1.1.2
      have hxK : x ∈ K := hx.2.1
      dsimp [B] at es
      rw [hr' hxK,blade_norm _ (hg x hxK).2] at es
      change columnJacobianAt g x • _ = (z : ℝ) • blade (fderiv ℝ g x)
      rw [columnJacobianAt,ite_eq_left (hg x hxK).1]
      exact es
  choose c hc ec using ex
  refine ⟨c,hc,?_⟩
  obtain ⟨P,hp,hξ⟩ := hm.2.2.2.2.2.2.2.2
  simp only [ite_true] at hp
  filter_upwards [hT,hplane,hs,hp,hξ,hm.2.2.2.2.2.2.2.1 rfl,ae_restrict_mem₀ hM]
    with y hy hpl hsy hpy hxy hty hmy
  intro hyK
  have e := (hpl hyK).symm
  rw [← hy.2.2.2.2 _ hpy] at e
  obtain ⟨x,hx,rfl⟩ := hyK
  rw [hr' hx] at e
  have hs' := signed_frame hd _ (hg x hx).2 e hxy
  have eb : B (g x) = blade (fderiv ℝ g x) := by simp [B,hr' hx]
  obtain ⟨z,hz⟩ := layer_exists (ξ := ξ) (B := B) hty (by
    rw [eb,blade_norm _ (hg x hx).2];exact hs')
  exact ⟨z,(ec z).symm.subset ⟨⟨hz,hmy⟩,x,⟨hx,hsy⟩,rfl⟩⟩

theorem represents_positive {M : Set (E N)} {θ : E N → ℝ} {ξ : E N → ExteriorVector N d}
    (hm : OrientedCarrier true ⊤ d M θ ξ)
    (ht : CompactNormal (orientedCurrent ⊤ d M θ ξ)) :
    Patched (orientedCurrent ⊤ d M θ ξ) := by
  have hd : 1 ≤ d := by exact_mod_cast hm.1
  have hn : d ≤ N := by exact_mod_cast hm.2.1
  have hM : NullMeasurableSet M (H d) := hm.2.2.2.1
  obtain ⟨C,hC,hcov,hcharts⟩ := RectifiableStructure.parametrizations hd hn
    (S := M) hm.2.2.2.2.1 1 one_pos
  by_cases ne : C.Nonempty
  · have : Countable C := hC
    have : Nonempty C := ne.to_subtype
    have all (i : C) : ∃ c : ℤ → Patch d N, (∀ z, (c z).Valid M θ ξ) ∧
        ∀ᵐ y ∂(H d).restrict M, y ∈ i.val → ∃ z, y ∈ (c z).image := by
      obtain ⟨K,g,L,B,hk,hl,he,hg,hb,_⟩ := hcharts _ i.property
      rw [he]
      exact layers hm ht hk hl hg hb
    choose c hc hc' using all
    obtain ⟨e,he⟩ := exists_surjective_nat (C × ℤ)
    apply glue_cover hm ht (fun n => c (e n).1 (e n).2) (fun n => hc _ _)
    have hcover : ∀ᵐ y ∂(H d).restrict M, y ∈ ⋃₀ C := by
      rw [ae_iff,Measure.restrict_apply₀' hM]
      apply measure_mono_null _ hcov
      exact fun _ h => ⟨h.2,h.1⟩
    filter_upwards [ae_all_iff.mpr hc',hcover] with y hy hy'
    obtain ⟨s,hs,hyS⟩ := hy'
    obtain ⟨z,hz⟩ := hy ⟨s,hs⟩ hyS
    obtain ⟨n,hn'⟩ := he (⟨s,hs⟩,z)
    exact ⟨n,by rw [hn'];exact hz⟩
  · rw [not_nonempty_iff_eq_empty.mp ne,sUnion_empty,sdiff_empty] at hcov
    have hz : orientedCurrent ⊤ d M θ ξ = 0 := by
      apply ContinuousLinearMap.ext
      intro β
      rw [orientedCurrent_apply hm]
      change (∫ y in M, θ y * ξ y (β y) ∂H d) = 0
      rw [Measure.restrict_eq_zero.mpr hcov,integral_zero_measure]
    rw [hz]
    exact patched_zero

lemma represents_points {T : AmbientCurrent N 0} (ht : CompactNormal T)
    (hp : IsPointSum true T) : Patched T := by
  classical
  obtain ⟨_,w,_,hc,hw,ha⟩ := hp
  simp only [ite_true] at hw
  obtain ⟨hi,hf⟩ := hw
  obtain ⟨hm,hs⟩ := point_mass ht hc hi (fun K hk => hf K hk (Set.subset_univ _)) ha
  let : Countable (Function.support w) := hc
  obtain ⟨e,he⟩ := Countable.exists_injective_nat (Function.support w)
  let a := fun x : Function.support w => atom x.val (w x.val) (hi x.val)
  let p := Function.extend e a (fun _ => emptyPiece 0 N)
  have eq (x) : p (e x) = a x := he.extend_apply _ _ _
  have ez (i) (h : i ∉ Set.range e) : p i = emptyPiece 0 N := Function.extend_apply' _ _ _ h
  have hz (x : E N) (h : x ∉ Set.range (Subtype.val : Function.support w → E N)) :
      w x = 0 := by
    by_contra hne
    exact h ⟨⟨x,hne⟩,rfl⟩
  have ex (i) : ∃ b : Patch 0 N, b.piece = p i := by
    by_cases h : i ∈ Set.range e
    · obtain ⟨x,rfl⟩ := h
      rw [eq]; exact atom_patch _ _ _
    · rw [ez i h]; exact ⟨_,blank_eq⟩
  choose b hb using ex
  refine ⟨b,?_⟩
  simp_rw [hb]
  change Represents T p
  refine ⟨?_,?_,?_⟩
  · intro i
    by_cases h : i ∈ Set.range e
    · obtain ⟨x,rfl⟩ := h
      rw [eq]
      exact fun _ _ => hs x.property
    · rw [ez i h]
      exact Set.mapsTo_empty _ _
  · have hu : HasSum (fun x => ENNReal.ofReal |w x|) (currentMass T) :=
      by rw [← hm]; exact ENNReal.summable.hasSum
    have hv := ((show Function.Injective (Subtype.val : Function.support w → E N) from Subtype.val_injective).hasSum_iff (fun x h => by simp [hz x h])).mpr hu
    suffices HasSum (fun i => (p i).cost) (currentMass T) from this.tsum_eq.le
    apply (he.hasSum_iff (f := fun i => (p i).cost) (fun i h => by simp [ez i h,Piece.cost,emptyPiece])).mp
    simpa only [Function.comp_def,eq,a,atom_cost] using hv
  · intro β
    have hv := ((show Function.Injective (Subtype.val : Function.support w → E N) from Subtype.val_injective).hasSum_iff (fun x h => by simp [hz x h])).mpr (ha β)
    refine (he.hasSum_iff ?_).mp ?_
    · intro i h; simp [ez i h,emptyPiece]
    simpa only [Function.comp_def,eq,a,atom_apply] using! hv


lemma patched {T : AmbientCurrent N d} (ht : CompactNormal T) (hr : IsIntegerRectifiable T) :
    Patched T := by
  rcases hr with rfl | hp | ⟨M,θ,ξ,hm,rfl⟩
  · exact patched_zero
  · have hd : d = 0 := by exact_mod_cast hp.1
    subst d
    exact represents_points ht hp
  · exact represents_positive hm ht

theorem pairing : TangentialPush.Spec.pairing := by
  apply pairing_of_representation
  intro d N T ht hr
  obtain ⟨c,hc⟩ := patched ht hr
  exact ⟨_,hc⟩

def join (d : ℕ) : ℝ × E d ≃ᵐ E (d+1) where
  toFun p := timeSlice p.1 p.2
  invFun z := (z 0,spaceProjection d z)
  left_inv p := by simp [project_slice,show timeSlice p.1 p.2 0 = p.1 by simp [timeSlice]]
  right_inv z := by
    ext i
    cases i using Fin.cases
    · simp [timeSlice]
    · rename_i j
      change timeSlice (z 0) (spaceProjection d z) j.succ = _
      rw [timeSlice,WithLp.ofLp_toLp,Fin.cons_succ]
      rfl
  measurable_toFun := SmoothPush.joint.measurable
  measurable_invFun := (EuclideanSpace.proj (0 : Fin (d+1)) : E (d+1) →L[ℝ] ℝ).continuous.measurable.prodMk
    (spaceProjection d).continuous.measurable

lemma join_mp (d : ℕ) : MeasurePreserving (join d) volume volume := by
  refine MeasurePreserving.symm (join d).symm ?_
  have h := ((MeasurePreserving.id (volume : Measure ℝ)).prod
    (PiLp.volume_preserving_toLp (Fin d))).comp
      ((volume_preserving_piFinSuccAbove (fun _ : Fin (d+1) => ℝ) 0).comp
        (PiLp.volume_preserving_ofLp (Fin (d+1))))
  convert h using 1
  ext z
  · rfl
  · simp [join,spaceProjection,MeasurableEquiv.piFinSuccAbove,Fin.tail]


namespace Patch
open private A056.OrientedSuperposition.flip_plane from MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.OrientedSuperposition

variable (c : Patch d N)

lemma image_nm : NullMeasurableSet c.image (H d) := by
  obtain ⟨L,hL⟩ := c.lip
  exact nullMeasurableSet_image_of_lipschitzOnWith hL.lipschitzOnWith c.sub c.meas

lemma image_finite : IsFiniteMeasure ((H d).restrict c.image) := by
  obtain ⟨L,hL⟩ := c.lip
  have h := H_image_le_lipschitz (hL.lipschitzOnWith (s := c.K)) (Nat.cast_nonneg d)
  rw [H_eq_euclideanVolume,ENNReal.rpow_natCast] at h
  refine ⟨?_⟩
  rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]
  exact ((measure_mono (image_mono c.sub)).trans h).trans_lt
    (ENNReal.mul_lt_top (by finiteness) c.compact.measure_lt_top)

lemma image_rect : CountablyRectifiable d c.image := by
  obtain ⟨L,hL⟩ := c.lip
  exact ⟨fun _ => c.A,fun _ => c.g,fun _ => ⟨L,hL.lipschitzOnWith⟩,by
    apply measure_mono_null _ (show H d ∅ = 0 from measure_empty)
    exact fun y h => False.elim (h.2 (mem_iUnion.mpr ⟨0,h.1⟩))⟩

def normalBlade (v : ExteriorVector N d) : ExteriorVector N d :=
  ‖v‖⁻¹ • v

private lemma normed_meas {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {μ : Measure (E N)} {B : E N → V} (h : AEStronglyMeasurable B μ) :
    AEStronglyMeasurable (fun x => ‖B x‖⁻¹ • B x) μ :=
  h.norm.aemeasurable.inv.aestronglyMeasurable.smul h

lemma orientation (hd : 1 ≤ d) (hn : d ≤ N) :
    ∃ η : E N → ExteriorVector N d,
      AEStronglyMeasurable η ((H d).restrict c.image) ∧
      (∃ P : E N → G N d, (∀ᵐ y ∂(H d).restrict c.image, HasApproxTangent c.image y (P y)) ∧
        ∀ᵐ y ∂(H d).restrict c.image, OrientsPlane (m := d) (η y) (P y)) ∧
      ∀ x ∈ c.A, columnJacobianAt c.g x • η (c.g x) = blade (fderiv ℝ c.g x) := by
  obtain ⟨L,hl⟩ := c.lip
  obtain ⟨R,hb⟩ := c.lower
  obtain ⟨hiv,hlip⟩ := ChartDifferential.invLip hb
  obtain ⟨r,hr,he,_⟩ := LipschitzExtension.extendVector hlip
  have hr' : LeftInvOn r c.g c.K := fun x hx => (he (mem_image_of_mem _ hx)).trans (hiv hx)
  have := c.image_finite
  obtain ⟨T,_,hT,_⟩ := flatBlowup hd hn c.image_nm c.image_rect inferInstance
  have hplane := ChartDifferential.range_chart hd hn c.image_nm (T := T)
    (hT.mono fun _ h => h.1) c.compact hl c.deriv hb hr'
  let B := fun y => blade (fderiv ℝ c.g (r y))
  have hmB : AEStronglyMeasurable B ((H d).restrict c.image) :=
    blade_cont.comp_aestronglyMeasurable
      (((measurable_fderiv ℝ c.g).comp hr.continuous.measurable).aestronglyMeasurable)
  have hnz (x) (hx : x ∈ c.A) : columnJacobian (fderiv ℝ c.g x) ≠ 0 := by
    rw [GramVolumes.column_eq]
    exact ((fderiv ℝ c.g x).toLinearMap.normDet_ne_zero_tfae.out 1 5).mpr
      (c.deriv x (c.sub hx)).2
  refine ⟨fun y => normalBlade (B y),normed_meas (V := ExteriorVector N d) hmB,
    ⟨T,hT.mono fun _ h => h.2.2.2.1,?_⟩,?_⟩
  · filter_upwards [hplane,ae_restrict_mem₀ c.image_nm] with y hy hy'
    obtain ⟨x,hx,rfl⟩ := hy'
    have e := hy (mem_image_of_mem _ (c.sub hx))
    rw [hr' (c.sub hx)] at e
    have nz : blade (fderiv ℝ c.g x) ≠ 0 := by
      intro h
      exact hnz x hx ((blade_norm _ (c.deriv x (c.sub hx)).2).symm.trans
        ((congrArg Norm.norm h).trans (zero_norm_real (ExteriorVector N d))))
    dsimp [B,normalBlade]
    rw [hr' (c.sub hx)]
    exact A056.OrientedSuperposition.unit_of_frame hd (P := T (c.g x))
      (fderiv ℝ c.g x ∘ EuclideanSpace.basisFun (Fin d) ℝ)
      (fun i => by rw [e]; exact ⟨_,rfl⟩) nz
  · intro x hx
    obtain ⟨ha,hi⟩ := c.deriv x (c.sub hx)
    dsimp [B,normalBlade]
    rw [hr' (c.sub hx),blade_norm _ hi,columnJacobianAt,ite_eq_left ha,smul_inv_smul₀ (hnz x hx)]

def value (β : AmbientTest N d) :=
  ∫ x in c.K, c.piece.weight x * pull β c.g x

def Realized : Prop :=
  ∃ M θ ξ, OrientedCarrier true ⊤ (d : ℤ) (N := N) M θ ξ ∧
    orientedMassMeasure d M θ univ = c.piece.cost ∧
    ∀ β : AmbientTest N d, orientedCurrent ⊤ d M θ ξ β = c.value β

lemma realize_nonzero (hd : 1 ≤ d) (hn : d ≤ N) (hz : c.z ≠ 0) : c.Realized := by
  obtain ⟨η,hη,⟨P,hP,hp⟩,he⟩ := c.orientation hd hn
  let θ := fun _ : E N => |(c.z : ℝ)|
  let ξ := if c.z < 0 then -η else η
  have := c.image_finite
  have hi : IntegrableOn θ c.image (H d) := integrable_const _
  have hc : OrientedCarrier true ⊤ d c.image θ ξ := by
    refine ⟨by omega,by omega,subset_univ _,c.image_nm,c.image_rect,
      (show Integrable θ ((H d).restrict c.image) from hi).locallyIntegrable.locallyIntegrableOn _,?_,fun _ => ?_,P,by simpa using! hP,?_⟩
    · unfold ξ
      split
      · have neg {V : Type} [NormedAddCommGroup V] {v : E N → V} {μ : Measure (E N)}
            (h : AEStronglyMeasurable v μ) : AEStronglyMeasurable (-v) μ := h.neg
        exact neg (V := ExteriorVector N d) hη
      · exact hη
    · exact Eventually.of_forall fun y => ⟨c.z.natAbs,Int.natAbs_pos.mpr hz,by simp [θ]⟩
    · filter_upwards [hp] with y hy
      unfold ξ
      split
      · exact A056.OrientedSuperposition.flip_plane hd hy
      · exact hy
  refine ⟨c.image,θ,ξ,hc,?_,?_⟩
  · rw [c.cost hd hn,orientedMassMeasure,withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ]
    simp [θ,image]
  intro β
  rw [orientedCurrent_apply hc]
  refine (c.pairing hd hn (θ := θ) (ξ := ξ) ?_ β (eval_integrable hc hi β)).symm
  intro x hx
  rw [smul_comm]
  unfold ξ θ
  split
  · rename_i h
    have h' : (c.z : ℝ) < 0 := by exact_mod_cast h
    rw [Pi.neg_apply, real_smul_neg (V := ExteriorVector N d),he x hx, abs_of_neg h']
    exact neg_smul_neg _ _
  · rename_i h
    rw [he x hx,abs_of_nonneg (by exact_mod_cast le_of_not_gt h)]

lemma realize (hd : 1 ≤ d) (hn : d ≤ N) : c.Realized := by
  by_cases hz : c.z = 0
  · let b := { c with A := ∅, sub := empty_subset _, meas := MeasurableSet.empty.nullMeasurableSet, z := 1 }
    obtain ⟨M,θ,ξ,hc,hm,he⟩ := b.realize_nonzero hd hn one_ne_zero
    refine ⟨M,θ,ξ,hc,hm.trans ?_, fun β => (he β).trans ?_⟩
    · simp [piece,Piece.cost,b,hz]
    · simp [value,piece,b,hz]
  exact c.realize_nonzero hd hn hz

end Patch

lemma cylinder_lip {g : E d → E N} {L : ℝ≥0} (hl : LipschitzWith L g) :
    ∃ B, LipschitzWith B (cylinder g) := by
  let A := (EuclideanSpace.proj (0 : Fin (d+1)) : E (d+1) →L[ℝ] ℝ).smulRight
    (timeSlice 1 (0 : E N))
  have h := A.lipschitzWith.add ((spaceInclusion N).lipschitzWith.comp
    (hl.comp (spaceProjection d).lipschitzWith))
  rw [show cylinder g = fun y : E (d+1) => y 0 • timeSlice 1 (0 : E N) +
      spaceInclusion N (g (spaceProjection d y)) from funext fun y => SmoothPush.affine _ _]
  exact ⟨_,h⟩

lemma split_join (z : E (d+1)) : timeSlice (z 0) (spaceProjection d z) = z :=
  (join d).apply_symm_apply z

lemma cylinder_slice (g : E d → E N) (s : ℝ) (x : E d) :
    cylinder g (timeSlice s x) = timeSlice s (g x) := by
  rw [cylinder,project_slice,show timeSlice s x 0 = s by simp [timeSlice]]

def liftMap (A : E d →L[ℝ] E N) :=
  (EuclideanSpace.proj (0 : Fin (d+1)) : E (d+1) →L[ℝ] ℝ).smulRight
    (timeSlice 1 (0 : E N)) + (spaceInclusion N).comp (A.comp (spaceProjection d))

lemma liftMap_apply (A : E d →L[ℝ] E N) (z : E (d+1)) :
    liftMap A z = timeSlice (z 0) (A (spaceProjection d z)) :=
  (SmoothPush.affine _ _).symm

lemma liftMap_inj (A : E d →L[ℝ] E N) (ha : Injective A) : Injective (liftMap A) := by
  intro x y h
  rw [liftMap_apply,liftMap_apply] at h
  have e := (join N).injective (a₁ := (x 0,A (spaceProjection d x)))
    (a₂ := (y 0,A (spaceProjection d y))) h
  exact (split_join x).symm.trans ((congrArg₂ timeSlice (congrArg Prod.fst e)
    (ha (congrArg Prod.snd e))).trans (split_join y))

lemma inner_slice (s t : ℝ) (x y : E N) :
    inner ℝ (timeSlice s x) (timeSlice t y) = t*s + inner ℝ x y := by
  simp [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_succ,timeSlice]

lemma liftMap_jac (A : E d →L[ℝ] E N) :
    columnJacobian (liftMap A) = columnJacobian A := by
  have gram {m n : ℕ} (B : E m →L[ℝ] E n) :
      columnJacobian B = frameLength (B ∘ EuclideanSpace.basisFun (Fin m) ℝ) := by
    have e := image_length B (LinearIsometry.id (R := ℝ) (E := E m)) 1 abs_one
    rw [one_smul] at e
    exact e.symm.trans (exteriorLength_frame _)
  rw [gram,gram A,frameLength,frameLength]
  congr 1
  rw [Matrix.det_succ_row_zero,Finset.sum_eq_single 0]
  · simp only [Fin.val_zero,pow_zero,one_mul, Matrix.gram_apply, Function.comp_apply,
      basis_time,liftMap_apply,project_slice,map_zero,inner_slice]
    have e : timeSlice 1 (0 : E d) 0 = 1 := by simp [timeSlice]
    rw [e,one_mul,inner_zero_right,add_zero,one_mul]
    congr 1
    ext i j
    simp only [Matrix.submatrix_apply,Fin.succAbove_zero,Matrix.gram_apply,
      Function.comp_apply,basis_space,liftMap_apply,project_slice,inner_slice]
    simp [timeSlice]
  · intro j _ hj
    obtain ⟨i,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hj
    simp only [Matrix.gram_apply,Function.comp_apply,basis_space,basis_time,liftMap_apply,
      project_slice,map_zero,inner_slice]
    simp [timeSlice]
  · simp

namespace Patch
variable (c : Patch d N)

def box (s : Set (E d)) := join d '' (Icc (0 : ℝ) 1 ×ˢ s)

lemma mem_box {x : E d} {t : ℝ} {s : Set (E d)} :
    timeSlice t x ∈ box s ↔ t ∈ Icc (0 : ℝ) 1 ∧ x ∈ s :=
  (join d).injective.mem_set_image (a := (t,x))

lemma box_nm {s : Set (E d)} (h : NullMeasurableSet s volume) :
    NullMeasurableSet (box s) volume := by
  have he : box s = (join d).symm ⁻¹' (Icc (0 : ℝ) 1 ×ˢ s) :=
    (join d).image_eq_preimage_symm _
  rw [he]
  have hm : NullMeasurableSet (Icc (0 : ℝ) 1 ×ˢ s) volume :=
    (measurableSet_Icc.nullMeasurableSet (μ := volume)).prod h
  exact hm.preimage (MeasurePreserving.symm _ (join_mp d)).quasiMeasurePreserving

lemma box_deriv {t : ℝ} {x : E d} (hx : x ∈ c.K) :
    fderiv ℝ (cylinder c.g) (timeSlice t x) = liftMap (fderiv ℝ c.g x) :=
  (cylinder_deriv (c.deriv x hx).1 t).fderiv

def lift : Patch (d+1) (N+1) where
  K := box c.K
  compact := (isCompact_Icc.prod c.compact).image SmoothPush.joint
  g := cylinder c.g
  lip := by obtain ⟨_,hl⟩ := c.lip; exact cylinder_lip hl
  lower := by
    obtain ⟨R,hb⟩ := c.lower
    obtain ⟨hi,hl⟩ := ChartDifferential.invLip hb
    obtain ⟨r,hr,he,_⟩ := LipschitzExtension.extendVector hl
    obtain ⟨B,hB⟩ := cylinder_lip hr
    have h : LeftInvOn (cylinder r) (cylinder c.g) (box c.K) := by
      rintro _ ⟨⟨t,x⟩,hx,rfl⟩
      change cylinder r (cylinder c.g (timeSlice t x)) = timeSlice t x
      rw [cylinder_slice,cylinder_slice,he (mem_image_of_mem _ hx.2),hi hx.2]
    refine ⟨B,?_⟩
    intro x hx y hy
    have hdist := hB.dist_le_mul (cylinder c.g x) (cylinder c.g y)
    rw [h hx,h hy] at hdist
    exact hdist
  deriv := by
    rintro _ ⟨⟨t,x⟩,hx,rfl⟩
    change DifferentiableAt ℝ (cylinder c.g) (timeSlice t x) ∧
      Injective (fderiv ℝ (cylinder c.g) (timeSlice t x))
    rw [c.box_deriv hx.2]
    exact ⟨(cylinder_deriv (c.deriv x hx.2).1 t).differentiableAt,
      liftMap_inj _ (c.deriv x hx.2).2⟩
  A := box c.A
  sub := image_mono (Set.prod_mono_right c.sub)
  meas := box_nm c.meas
  z := c.z

lemma weight_eq {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (x : E d) :
    c.lift.piece.weight (timeSlice t x) = c.piece.weight x := by
  change (box c.A).indicator (fun _ => (c.z : ℝ)) (timeSlice t x) = _
  by_cases hx : x ∈ c.A <;> simp [mem_box,ht,hx,piece]

lemma join_restrict : MeasurePreserving (join d)
    ((volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict c.K)) (volume.restrict c.lift.K) := by
  rw [Measure.prod_restrict]
  exact (join_mp d).restrict_image_emb (join d).measurableEmbedding _

lemma lift_cost : c.lift.piece.cost = c.piece.cost := by
  let f := fun x => ENNReal.ofReal |c.piece.weight x| * columnJacobianAtENNReal c.g x
  let v := fun z => ENNReal.ofReal |c.lift.piece.weight z| *
    columnJacobianAtENNReal (cylinder c.g) z
  change (∫⁻ z in c.lift.K, v z) = ∫⁻ x in c.K, f x
  rw [← c.join_restrict.lintegral_comp_emb (join d).measurableEmbedding]
  have he : (fun z => v (join d z)) =ᵐ[(volume.restrict (Icc (0 : ℝ) 1)).prod
      (volume.restrict c.K)] fun z => f z.2 := by
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod c.compact.measurableSet)]
      with z hz
    change v (timeSlice z.1 z.2) = _
    dsimp [v,f,columnJacobianAtENNReal,columnJacobianAt]
    rw [c.weight_eq hz.1,ite_eq_left (cylinder_deriv (c.deriv _ hz.2).1 _).differentiableAt,
      ite_eq_left (c.deriv _ hz.2).1,c.box_deriv hz.2,liftMap_jac]
  rw [lintegral_congr_ae he]
  obtain ⟨L,hl⟩ := c.lip
  have hj := A056.Area.jac_meas isOpen_univ
    (show LocallyLipschitzOn Set.univ c.g from fun _ _ =>
      ⟨L,Set.univ,Filter.univ_mem,hl.lipschitzOnWith⟩)
  rw [Measure.restrict_univ] at hj
  have hf : AEMeasurable f (volume.restrict c.K) :=
    c.piece.integrable.aemeasurable.norm.ennreal_ofReal.mul hj.ennreal_ofReal.restrict
  have hmap : Measure.map Prod.snd ((volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict c.K))
      = volume.restrict c.K := by simp
  have hfm := hf
  rw [← hmap] at hfm
  exact (lintegral_map' hfm measurable_snd.aemeasurable).symm.trans (by rw [hmap])

lemma value_estimate (β : AmbientTest N d) :
    IntegrableOn (fun x => c.piece.weight x * pull β c.g x) c.K ∧
    (∫⁻ x in c.K, ‖c.piece.weight x * pull β c.g x‖ₑ) ≤
      ENNReal.ofReal (testNorm β) * c.piece.cost := by
  have h := c.piece.estimate (L := 1) (f := id) LipschitzWith.id β
  simpa only [Piece.term,id_comp,NNReal.coe_one,one_pow,mul_one] using! h

def sectionValue (α : AmbientTest (N+1) (↑d+1)) (s : ℝ) :=
  c.value (sliceTest d α s)

lemma fubini (α : AmbientTest (N+1) (↑d+1)) :
    IntegrableOn (c.sectionValue α) (Icc (0 : ℝ) 1) ∧
    (∫ s in Icc (0 : ℝ) 1, c.sectionValue α s) = c.lift.value α ∧
    (∫⁻ s in Icc (0 : ℝ) 1, ‖c.sectionValue α s‖ₑ) ≤
      ENNReal.ofReal (testNorm α) * c.piece.cost := by
  let F := fun z => c.lift.piece.weight z * pull (d := d+1) α c.lift.g z
  let u := F ∘ join d
  let μ := volume.restrict (Icc (0 : ℝ) 1)
  let ν := volume.restrict c.K
  obtain ⟨hi,hb⟩ := c.lift.value_estimate α
  have hu : Integrable u (μ.prod ν) :=
    (c.join_restrict.integrable_comp_emb (join d).measurableEmbedding).mpr hi
  have he : c.sectionValue α =ᵐ[μ] fun s => ∫ x, u (s,x) ∂ν := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    apply setIntegral_congr_ae c.compact.measurableSet
    filter_upwards with x hx
    change c.piece.weight x * pull (sliceTest d α s) c.g x =
      c.lift.piece.weight (timeSlice s x) * pull (d := d+1) α (cylinder c.g) (timeSlice s x)
    rw [c.weight_eq hs,cylinder_pull (c.deriv x hx).1]
  refine ⟨hu.integral_prod_left.congr he.symm,?_,?_⟩
  · exact (integral_congr_ae he).trans ((integral_prod u hu).symm.trans
      (c.join_restrict.integral_comp (join d).measurableEmbedding F))
  · rw [← c.lift_cost]
    refine le_trans ?_ hb
    rw [← c.join_restrict.lintegral_comp_emb (join d).measurableEmbedding]
    change (∫⁻ s, ‖c.sectionValue α s‖ₑ ∂μ) ≤ ∫⁻ z, ‖u z‖ₑ ∂μ.prod ν
    rw [lintegral_prod _ hu.aestronglyMeasurable.enorm]
    apply lintegral_mono_ae
    filter_upwards [he] with s hs
    rw [hs]
    exact enorm_integral_le_lintegral_enorm _

end Patch

lemma product_sum {T : AmbientCurrent N d} (ht : CompactNormal T)
    {P : AmbientCurrent (N+1) (↑d+1)} (hp : IsIntervalProduct T P)
    {c : ℕ → Patch d N} (hc : Represents T (fun i => (c i).piece))
    (α : AmbientTest (N+1) (↑d+1)) :
    HasSum (fun i => (c i).lift.value α) (P α) := by
  let μ := volume.restrict (Icc (0 : ℝ) 1)
  let F := fun i => (c i).sectionValue α
  have hi (i) : Integrable (F i) μ := ((c i).fubini α).1
  have hn : (∑' i, (c i).piece.cost) ≠ ⊤ := (hc.2.1.trans_lt ht.2.1).ne
  let B := ENNReal.ofReal (testNorm α)
  have hsum : Summable (fun i => ∫ s, ‖F i s‖ ∂μ) := by
    refine Summable.of_norm_bounded ((ENNReal.summable_toReal hn).mul_left B.toReal) ?_
    intro i
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _)),
      integral_norm_eq_lintegral_enorm (hi i).aestronglyMeasurable,← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ne_top_of_le_ne_top hn (ENNReal.le_tsum (f := fun j => (c j).piece.cost) i)))
      ((c i).fubini α).2.2
  have hv : (fun i => (c i).lift.value α) = fun i => ∫ s, F i s ∂μ :=
    funext fun i => ((c i).fubini α).2.1.symm
  have he : (fun s => T (sliceTest d α s)) = fun s => ∑' i, F i s :=
    funext fun s => (hc.2.2 (sliceTest d α s)).tsum_eq.symm
  rw [hv,hp,intervalPairing,intervalIntegral.integral_of_le zero_le_one,
    ← integral_Icc_eq_integral_Ioc,he]
  exact hasSum_integral_of_summable_integral_norm hi hsum

lemma product_nat {T : AmbientCurrent N d} (ht : CompactNormal T)
    (hr : IsIntegerRectifiable T) {P : AmbientCurrent (N+1) (↑d+1)}
    (hp : IsIntervalProduct T P) : IsIntegerRectifiable P := by
  by_cases hd : d ≤ N
  · obtain ⟨c,hc⟩ := patched ht hr
    choose M θ ξ ho hm he using fun i =>
      (c i).lift.realize (Nat.succ_pos _) (Nat.succ_le_succ hd)
    have hl (K : Set (E (N+1))) :
        (∑' i, orientedMassMeasure (d+1) (M i) (θ i) K) < ⊤ := by
      apply lt_of_le_of_lt _ (hc.2.1.trans_lt ht.2.1)
      apply ENNReal.tsum_le_tsum
      intro i
      exact (measure_mono (subset_univ K)).trans ((hm i).trans (c i).lift_cost).le
    obtain ⟨A,w,η,hA,_,_,_,hs⟩ := OrientedSuperposition.superposition
      (m := ↑(d+1 : ℕ)) M θ ξ ho (fun K _ _ => hl K)
    right
    right
    refine ⟨A,w,η,hA,?_⟩
    apply ContinuousLinearMap.ext
    intro α
    have ha := hs α
    simp_rw [he] at ha
    exact (product_sum ht hp hc α).unique ha
  · have hz : T = 0 := by
      rcases hr with h | h | ⟨M,θ,ξ,hm,_⟩
      · exact h
      · have := h.1; omega
      · have := hm.2.1; omega
    subst T
    exact product_zero hp

theorem product : TangentialPush.Spec.product := by
  intro N m T P ht hr hp
  by_cases hm : 0 ≤ m
  · obtain ⟨d,rfl⟩ : ∃ d : ℕ, m = (d : ℤ) := ⟨m.toNat,by omega⟩
    exact product_nat ht hr hp
  · have hz : T = 0 := by
      rcases hr with h | h | ⟨M,θ,ξ,h,_⟩
      · exact h
      · have := h.1; omega
      · have := h.1; omega
    subst T
    exact product_zero hp

end A056.TangentialPush
