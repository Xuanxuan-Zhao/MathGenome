import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.FrozenInteriorBounds
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.HarmonicKernel
import Mathlib.Analysis.Matrix.Order

noncomputable section
open Set Metric MeasureTheory Filter
open scoped ContDiff Topology InnerProductSpace MatrixOrder
namespace A056.FrozenInteriorBounds
open Disk FrozenInteriorBoundsSpec HarmonicKernel
variable {m : ℕ}

abbrev Change (m : ℕ) := E m ≃L[ℝ] E m

lemma squareRoot {A : E m →L[ℝ] E m} {a : ℝ} (ha : 0 < a)
    (hs : ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ)
    (hl : ∀ x, a * ‖x‖ ^ 2 ≤ ⟪A x, x⟫_ℝ) :
    ∃ S : Change m, (∀ x y, ⟪S x, y⟫_ℝ = ⟪x, S y⟫_ℝ) ∧ ∀ x, S (S x) = A x := by
  let M : Matrix (Fin m) (Fin m) ℝ := Matrix.toEuclideanLin.symm A.toLinearMap
  have hm : M.PosSemidef := by
    rw [← Matrix.isPositive_toEuclideanLin_iff, LinearMap.isPositive_iff]
    unfold M
    rw [LinearEquiv.apply_symm_apply]
    exact ⟨hs, fun x => le_trans (by positivity) (hl x)⟩
  let T := Matrix.toEuclideanLin (CFC.sqrt M)
  have ht := (LinearMap.isPositive_iff T).mp
    (Matrix.isPositive_toEuclideanLin_iff.mpr (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)))
  have he : T.comp T = A.toLinearMap := by
    have e := congrArg Matrix.toEuclideanLin (CFC.sq_sqrt M hm.nonneg)
    rw [sq, show Matrix.toEuclideanLin M = A.toLinearMap from
      LinearEquiv.apply_symm_apply _ _, Matrix.toEuclideanLin_eq_toLin_orthonormal,
      Matrix.toLin_mul _ (EuclideanSpace.basisFun (Fin m) ℝ).toBasis] at e
    simpa only [T, Matrix.toEuclideanLin_eq_toLin_orthonormal] using e
  have hi : Function.Injective T := by
    apply (injective_iff_map_eq_zero T).2
    intro x hx
    have h : A x = 0 := by
      change A.toLinearMap x = 0
      rw [← he, LinearMap.comp_apply, hx, map_zero]
    have := hl x
    rw [h, inner_zero_left] at this
    by_contra hn
    exact (not_lt.mpr this) (by positivity)
  exact ⟨(LinearEquiv.ofInjectiveEndo T hi).toContinuousLinearEquiv, ht.1,
    fun x => DFunLike.congr_fun he x⟩

def factor (S : Change m) := |(LinearMap.det S.toLinearEquiv.toLinearMap)⁻¹|

lemma factor_pos (S : Change m) : 0 < factor S :=
  abs_pos.mpr (inv_ne_zero S.toLinearEquiv.isUnit_det'.ne_zero)

lemma map_change (S : Change m) {U : Set (E m)} (h : MeasurableSet U) :
    (volume.restrict (S ⁻¹' U)).map S = ENNReal.ofReal (factor S) • volume.restrict U := by
  rw [← Measure.restrict_map S.continuous.measurable h, ← Measure.restrict_smul]
  exact congrArg (fun μ : Measure (E m) => μ.restrict U)
    (Measure.map_linearMap_addHaar_eq_smul_addHaar volume S.toLinearEquiv.isUnit_det'.ne_zero)

lemma emb (S : Change m) : MeasurableEmbedding S := S.toHomeomorph.measurableEmbedding

lemma integral_change (S : Change m) (D : Disk m) (f : E m → ℝ) :
    (∫ z in S ⁻¹' D.domain, f (S z)) = factor S * ∫ x, f x ∂D.measure := by
  rw [← (emb S).integral_map f, map_change S (U := D.domain) isOpen_ball.measurableSet,
    integral_smul_measure, ENNReal.toReal_ofReal (factor_pos S).le]
  rfl

lemma inner_grad (f : E m → ℝ) (x u : E m) :
    ⟪u, grad f x⟫_ℝ = fderiv ℝ f x u := by
  have he : ∑ i, u i • EuclideanSpace.single i (1 : ℝ) = u :=
    by simpa using (EuclideanSpace.basisFun (Fin m) ℝ).sum_repr u
  exact calc
    _ = ∑ i, u i * partialD f i x := by simp [PiLp.inner_apply, grad, mul_comm]
    _ = _ := by
      simpa [map_sum, partialD] using congrArg (fderiv ℝ f x) he

local instance finite (D : Disk m) : IsFiniteMeasure D.measure :=
  isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne

variable {D : Disk m}
lemma rowLp (w : D.Pair 1) : MemLp (row w) 2 D.measure :=
  memLp_piLp_iff.mpr fun i => ((Lp.memLp w.snd).eval_piLp i).eval_piLp 0

lemma fstInt (w : D.Pair 1) : Integrable (fun x => w.fst x 0) D.measure :=
  ((Lp.memLp w.fst).eval_piLp 0).integrable (by norm_num)

lemma mulInt {f g : E m → ℝ} (hf : Integrable f D.measure) (hg : Continuous g) :
    Integrable (fun x => f x * g x) D.measure :=
  IntegrableOn.mul_continuousOn_of_subset (μ := volume) (A := D.domain) hf
    hg.continuousOn measurableSet_ball (isCompact_closedBall _ _) ball_subset_closedBall

lemma contPartial {φ : E m → ℝ} (hφ : ContDiff ℝ ∞ φ) (i : Fin m) :
    Continuous (partialD φ i) :=
  (hφ.continuous_fderiv (by simp)).clm_apply continuous_const

lemma weakDir {w : D.Pair 1} (hw : w ∈ D.W12 1) (u : E m)
    {φ : E m → ℝ} (hφ : D.IsTest φ) :
    (∫ x, w.fst x 0 * ⟪u, grad φ x⟫_ℝ ∂D.measure) =
    -(∫ x, ⟪u, row w x⟫_ℝ * φ x ∂D.measure) := by
  have e (v : E m) : ⟪u, v⟫_ℝ = ∑ i, u i * v i := by simp [PiLp.inner_apply, mul_comm]
  simp_rw [e, grad, row, Finset.mul_sum, Finset.sum_mul,
    mul_left_comm (w.fst _ 0) (u _), mul_assoc]
  rw [integral_finsetSum, integral_finsetSum, ← Finset.sum_neg_distrib]
  · apply Finset.sum_congr rfl
    intro i _
    rw [integral_const_mul, integral_const_mul, hw i 0 φ hφ, mul_neg]
  · exact fun i _ => (mulInt (((rowLp w).eval_piLp i).integrable (by norm_num))
      hφ.1.continuous).const_mul _
  · exact fun i _ => (mulInt (fstInt w) (contPartial hφ.1 i)).const_mul _

lemma pullInt (S : Change m) {f : E m → ℝ} (hf : Integrable f D.measure) :
    IntegrableOn (fun z => f (S z)) (S ⁻¹' D.domain) volume := by
  apply (emb S).integrable_map_iff.mp
  rw [map_change S (U := D.domain) isOpen_ball.measurableSet]
  exact hf.smul_measure ENNReal.ofReal_ne_top

lemma chain (S : Change m) (φ : E m → ℝ) {z : E m} (h : DifferentiableAt ℝ φ (S z))
    (u : E m) : ⟪u, grad (φ ∘ S) z⟫_ℝ = ⟪S u, grad φ (S z)⟫_ℝ := by
  rw [inner_grad, inner_grad, (h.hasFDerivAt.comp z S.hasFDerivAt).fderiv]
  rfl

abbrev ell (S : Change m) (D : Disk m) : P201Specs.Domain m :=
  ⟨S ⁻¹' D.domain, isOpen_ball.preimage S.continuous⟩

lemma testPull (S : Change m) (φ : P102.U4.TestSpace ℝ (ell S D)) :
    D.IsTest (φ ∘ S.symm) := by
  refine ⟨φ.contDiff.comp S.symm.contDiff, φ.hasCompactSupport.comp_homeomorph
    S.symm.toHomeomorph, ?_⟩
  intro x hx
  have h : S (S.symm x) ∈ D.domain :=
    φ.tsupport_subset (tsupport_comp_subset_preimage φ S.symm.continuous hx)
  simpa using h

lemma chainInv (S : Change m) {φ : E m → ℝ} (h : ContDiff ℝ ∞ φ)
    (z u : E m) :
    ⟪S u, grad (φ ∘ S.symm) (S z)⟫_ℝ = ⟪u, grad φ z⟫_ℝ := by
  rw [chain S.symm φ (h.differentiable (by simp) _), S.symm_apply_apply, S.symm_apply_apply]

lemma single (u : E m) (i : Fin m) :
    ⟪EuclideanSpace.single i (1 : ℝ), u⟫_ℝ = u i := by simp [EuclideanSpace.inner_single_left]

lemma pullDir (S : Change m) (hs : ∀ x y, ⟪S x,y⟫_ℝ = ⟪x,S y⟫_ℝ)
    {w : D.Pair 1} (hw : w ∈ D.W12 1) (i : Fin m)
    (φ : P102.U4.TestSpace ℝ (ell S D)) :
    (∫ z in S ⁻¹' D.domain, w.fst (S z) 0 * partialD φ i z) =
      -(∫ z in S ⁻¹' D.domain, S (row w (S z)) i * φ z) := by
  have h := congrArg (factor S * ·) (weakDir hw (S (EuclideanSpace.single i 1)) (testPull S φ))
  simp only [mul_neg, ← integral_change S D, chainInv S φ.contDiff,
    hs (EuclideanSpace.single i 1) (row w _), single, Function.comp_apply,
    ContinuousLinearEquiv.symm_apply_apply] at h
  exact h

lemma pullZero (S : Change m) (_hs : ∀ x y, ⟪S x,y⟫_ℝ = ⟪x,S y⟫_ℝ)
    {A : E m →L[ℝ] E m} (he : ∀ x, S (S x) = A x)
    {w : D.Pair 1} (hw : D.SolvesDiv (fun _ => A) (fun _ => 0) w)
    (φ : P102.U4.TestSpace ℝ (ell S D)) :
    ∑ i, (∫ z in S ⁻¹' D.domain, S (row w (S z)) i * partialD φ i z) = 0 := by
  have h : (∫ x, ⟪A (row w x), grad (φ ∘ S.symm) x⟫_ℝ ∂D.measure) = 0 :=
    (hw.2 _ (testPull S φ)).trans (by simp)
  have h' := integral_change S D (fun x => ⟪A (row w x), grad (φ ∘ S.symm) x⟫_ℝ)
  rw [h, mul_zero] at h'
  simp_rw [← he, chainInv S φ.contDiff] at h'
  rw [← integral_finsetSum]
  · simpa [PiLp.inner_apply, grad, mul_comm] using h'
  intro i _
  have hg : Integrable (fun x => S (row w x) i) D.measure :=
    (EuclideanSpace.proj i : E m →L[ℝ] ℝ).integrable_comp
      (S.toContinuousLinearMap.integrable_comp ((rowLp w).integrable (by norm_num)))
  have hi := pullInt S (mulInt hg ((contPartial φ.contDiff i).comp S.symm.continuous))
  simpa [Function.comp_def, IntegrableOn] using hi

open P102.U4 in
lemma transformed (S : Change m) (hs : ∀ x y, ⟪S x,y⟫_ℝ = ⟪x,S y⟫_ℝ)
    {A : E m →L[ℝ] E m} (he : ∀ x, S (S x) = A x)
    {w : D.Pair 1} (hw : D.SolvesDiv (fun _ => A) (fun _ => 0) w) :
    ∃ u : E m → ℝ, ContDiffOn ℝ ∞ u (S ⁻¹' D.domain) ∧
      (∀ z ∈ S ⁻¹' D.domain, P201Specs.laplacian u z = 0) ∧
      (fun z => w.fst (S z) 0) =ᵐ[volume.restrict (S ⁻¹' D.domain)] u ∧
      (fun z => S (row w (S z))) =ᵐ[volume.restrict (S ⁻¹' D.domain)] grad u := by
  let Ω := ell S D
  let f := fun z => w.fst (S z) 0
  let g := fun (i : Fin m) (z : E m) => S (row w (S z)) i
  have hf : LocallyIntegrableOn f Ω volume := (pullInt S (fstInt w)).locallyIntegrableOn
  have hg (i : Fin m) : LocallyIntegrableOn (g i) Ω volume :=
    (pullInt S (D := D) (f := fun x => S (row w x) i)
      ((EuclideanSpace.proj i : E m →L[ℝ] ℝ).integrable_comp
        (S.toContinuousLinearMap.integrable_comp ((rowLp w).integrable (by norm_num))))).locallyIntegrableOn
  have pair (b : E m → ℝ) (hb : LocallyIntegrableOn b Ω volume) (i : Fin m)
      (φ : TestSpace ℝ Ω) :
      distributionPartial {i} (regularDistribution Ω b) φ =
        -(∫ z in S ⁻¹' D.domain, b z * partialD φ i z) := by
    change (-1 : ℝ) ^ ({i} : Multiset _).card * regularDistribution Ω b
      (testPartialWord Ω (({i} : Multiset _).sort (· ≤ ·)) φ) = _
    rw [regular_pairing m ℝ Ω b hb]
    simp [testPartialWord_coe, partialWord, coordinateVector, partialD, Ω, ell]
    rfl
  let T := regularDistribution Ω f
  have hd (i : Fin m) : distributionPartial {i} T = regularDistribution Ω (g i) := by
    ext φ
    rw [pair f hf, show (∫ z in S ⁻¹' D.domain, f z * partialD φ i z) = _ from
      pullDir S hs hw.1 i φ, neg_neg, regular_pairing m ℝ Ω _ (hg i)]
    rfl
  have hz : P201Specs.distributionLaplacian T = 0 := by
    ext φ
    simp only [P201Specs.distributionLaplacian, P201Specs.distributionDerivative,
      sum_apply, zero_apply]
    have hzero := congrArg Neg.neg (pullZero S hs he hw φ)
    rw [neg_zero] at hzero
    refine Eq.trans ?_ hzero
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [show ({i,i} : Multiset (Fin m)) = {i} + {i} by rfl,
      derivative_add m ℝ Ω, hd i, pair _ (hg i)]
  obtain ⟨u, hu, hl, huT, _⟩ := P201.Weyl.weyl D.dim_pos Ω T hz
  have hc : ContDiffOn ℝ ∞ u Ω := hu
  refine ⟨u, hc, hl.2, (regular_injectivity m ℝ Ω f u hf
    (hc.continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet)).mp huT.symm, ?_⟩
  have h (i : Fin m) : g i =ᵐ[volume.restrict Ω] partialD u i := by
    have hp : ContDiffOn ℝ ∞ (partialD u i) Ω :=
      (hc.fderiv_of_isOpen Ω.isOpen (by simp)).clm_apply contDiffOn_const
    apply (regular_injectivity m ℝ Ω _ _ (hg i)
      (hp.continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet)).mp
    change regularDistribution Ω u = T at huT
    rw [← hd i, ← huT, derivative_classicalCompatibility m ℝ Ω _ _ (hc.of_le (by simp)),
      singlePartial]
  filter_upwards [ae_all_iff.mpr h] with z hz
  ext i
  exact hz i

lemma gradChain (S : Change m) (hs : ∀ x y, ⟪S x,y⟫_ℝ = ⟪x,S y⟫_ℝ)
    (v : E m → ℝ) {z : E m} (h : DifferentiableAt ℝ v (S z)) :
    grad (v ∘ S) z = S (grad v (S z)) := by
  ext i
  rw [← single, chain S v h, hs, single]

lemma descend (S : Change m) {p : E m → Prop}
    (h : ∀ᵐ z ∂volume.restrict (S ⁻¹' D.domain), p (S z)) :
    ∀ᵐ x ∂D.measure, p x := by
  have hh := (emb S).ae_map_iff.mpr h
  rw [map_change S (U := D.domain) isOpen_ball.measurableSet] at hh
  exact (Measure.ae_ennreal_smul_measure_iff (ENNReal.ofReal_pos.mpr (factor_pos S)).ne').mp hh

lemma smoothRep (S : Change m) (hs : ∀ x y, ⟪S x,y⟫_ℝ = ⟪x,S y⟫_ℝ)
    {A : E m →L[ℝ] E m} (he : ∀ x, S (S x) = A x)
    {w : D.Pair 1} (hw : D.SolvesDiv (fun _ => A) (fun _ => 0) w) :
    ∃ v : E m → ℝ, ContDiffOn ℝ ∞ v D.domain ∧
      (fun x => w.fst x 0) =ᵐ[D.measure] v ∧ row w =ᵐ[D.measure] grad v ∧
      ∀ z ∈ S ⁻¹' D.domain, P201Specs.laplacian (v ∘ S) z = 0 := by
  obtain ⟨u, hu, hl, hf, hg⟩ := transformed S hs he hw
  let v := u ∘ S.symm
  have hv : ContDiffOn ℝ ∞ v D.domain :=
    hu.comp S.symm.contDiff.contDiffOn (fun x hx => show S (S.symm x) ∈ D.domain by simpa)
  have eq : v ∘ S = u := by ext; simp [v]
  refine ⟨v, hv, descend S (p := fun x => w.fst x 0 = v x) ?_,
    descend S (p := fun x => row w x = grad v x) ?_, by rw [eq]; exact hl⟩
  · filter_upwards [hf] with z hz using by simpa [v] using hz
  · filter_upwards [hg, ae_restrict_mem (ell S D).isOpen.measurableSet] with z hz hmem
    apply S.injective
    rw [← gradChain S hs v ((hv.contDiffAt (isOpen_ball.mem_nhds hmem)).differentiableAt
      (by simp)), eq]
    exact hz


lemma linearPartial (L : E m →L[ℝ] ℝ) {G : E m → E m} {z : E m}
    (h : DifferentiableAt ℝ G z) (b : ℝ) (i : Fin m) :
    partialD (fun y => L (G y) - b) i z = L (partialD G i z) := by
  unfold partialD
  erw [((L.hasFDerivAt.comp z h.hasFDerivAt).sub_const b).fderiv]
  rfl

lemma linearLap (L : E m →L[ℝ] ℝ) {G : E m → E m}
    (h : ContDiffOn ℝ ∞ G D.domain) {z : E m} (hz : z ∈ D.domain) (b : ℝ) :
    P201Specs.laplacian (fun y => L (G y) - b) z =
      L (∑ i, partialD (partialD G i) i z) := by
  rw [lap, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have e : partialD (fun y => L (G y) - b) i =ᶠ[𝓝 z] fun y => L (partialD G i y) := by
    filter_upwards [isOpen_ball.mem_nhds hz] with y hy
    exact linearPartial L ((h.contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt (by simp)) b i
  have hd := ((smoothPartial h i).contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt
    (by simp)
  unfold partialD at *
  erw [e.fderiv_eq, (L.hasFDerivAt.comp z hd.hasFDerivAt).fderiv]
  rfl

lemma harmonicLinear {u : E m → ℝ} (h : ContDiffOn ℝ ∞ u D.domain)
    (hl : ∀ z ∈ D.domain, P201Specs.laplacian u z = 0)
    (L : E m →L[ℝ] ℝ) (b : ℝ) :
    P201Specs.MeanValues.IsHarmonic (region D) (fun y => L (grad u y) - b) := by
  have hg : ContDiffOn ℝ ∞ (grad u) D.domain :=
    contDiffOn_euclidean.mpr fun i => smoothPartial h i
  refine ⟨((L.contDiff.comp_contDiffOn hg).sub contDiffOn_const).of_le (by simp), ?_⟩
  intro z hz
  rw [linearLap L hg hz]
  suffices (∑ i, partialD (partialD (grad u) i) i z) = 0 by rw [this, map_zero]
  ext i
  have hh := linearLap (EuclideanSpace.proj i) hg hz 0
  simp only [sub_zero] at hh
  exact hh.symm.trans ((harmonicPartial h hl i).2 z hz)

lemma harmonicRow (S : Change m) (hs : ∀ x y, ⟪S x,y⟫_ℝ = ⟪x,S y⟫_ℝ)
    {v : E m → ℝ} (hv : ContDiffOn ℝ ∞ v D.domain)
    (hl : ∀ z ∈ S ⁻¹' D.domain, P201Specs.laplacian (v ∘ S) z = 0)
    {Q : Disk m} (hq : Q.domain ⊆ S ⁻¹' D.domain) (i : Fin m) (b : ℝ) :
    P201Specs.MeanValues.IsHarmonic (region Q) (fun y => partialD v i (S y) - b) := by
  let L := (EuclideanSpace.proj i : E m →L[ℝ] ℝ).comp S.symm.toContinuousLinearMap
  have hu : ContDiffOn ℝ ∞ (v ∘ S) Q.domain := hv.comp S.contDiff.contDiffOn hq
  have H := harmonicLinear hu (fun z hz => hl z (hq hz)) L b
  have e : EqOn (fun y => partialD v i (S y) - b)
      (fun y => L (grad (v ∘ S) y) - b) Q.domain := by
    intro y hy
    dsimp only
    rw [gradChain S hs v ((hv.contDiffAt (isOpen_ball.mem_nhds (hq hy))).differentiableAt
      (by simp))]
    change _ = S.symm (S (grad v (S y))) i - b
    rw [S.symm_apply_apply]
    rfl
  refine ⟨H.1.congr e, ?_⟩
  intro z hz
  rw [← H.2 z hz, lap, lap]
  apply Finset.sum_congr rfl
  intro j _
  have e' : partialD (fun y => partialD v i (S y) - b) j =ᶠ[𝓝 z]
      partialD (fun y => L (grad (v ∘ S) y) - b) j := by
    filter_upwards [isOpen_ball.mem_nhds hz] with y hy
    unfold partialD
    erw [(e.eventuallyEq_of_mem (isOpen_ball.mem_nhds hy)).fderiv_eq]
  exact congrArg (fun M : E m →L[ℝ] ℝ => M (EuclideanSpace.single j 1))
    (e'.fderiv_eq (𝕜 := ℝ))

def unitMass (m : ℕ) := (volume : Measure (E m)).real (ball 0 1)

lemma volumeFormula (_hm : 0 < m) (x : E m) {r : ℝ} (hr : 0 < r) :
    (volume : Measure (E m)).real (ball x r) = r ^ m * unitMass m := by
  rw [Measure.real_def, Measure.addHaar_ball_of_pos _ _ hr, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]
  simp [unitMass, E, Measure.real_def]

lemma unitMass_pos (m : ℕ) : 0 < unitMass m :=
  ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne

lemma factor_bound (hm : 0 < m) (S : Change m) {a : ℝ} (ha : 0 < a)
    (hl : ∀ x, a * ‖x‖ ^ 2 ≤ ‖S x‖ ^ 2) :
    factor S ≤ (1 / Real.sqrt a) ^ m := by
  let Q : Disk m := ⟨hm, 0, 1, one_pos⟩
  have hsub : S ⁻¹' Q.domain ⊆ ball 0 (1 / Real.sqrt a) := by
    intro x hx
    have hx' : ‖S x‖ < 1 := mem_ball_zero_iff.mp hx
    rw [mem_ball_zero_iff, lt_div_iff₀ (by positivity)]
    apply lt_of_pow_lt_pow_left₀ 2 (by norm_num)
    rw [mul_pow, Real.sq_sqrt ha.le, mul_comm]
    exact (hl x).trans_lt (pow_lt_pow_left₀ hx' (norm_nonneg _) (by decide))
  have h := integral_change S Q (fun _ => 1)
  simp only [integral_const, smul_eq_mul, mul_one] at h
  have hq : Q.measure.real univ = unitMass m := by
    simp [Disk.measure, domain, Q, unitMass, Measure.real_def, euclideanVolume]
  rw [hq] at h
  apply le_of_mul_le_mul_right _ (unitMass_pos m)
  rw [← h, ← volumeFormula hm 0 (by positivity : 0 < 1 / Real.sqrt a)]
  rw [Measure.real_def, Measure.restrict_apply MeasurableSet.univ, univ_inter]
  exact measureReal_mono (μ := volume) hsub measure_ball_lt_top.ne

lemma interior (S : Change m) {B : ℝ} (hb : 0 < B)
    (hu : ∀ x, ‖S x‖ ^ 2 ≤ B * ‖x‖ ^ 2)
    {x : E m} (hx : x ∈ ball D.center (D.radius / 2)) :
    ∃ Q : Disk m, Q.domain ⊆ S ⁻¹' D.domain ∧
      closedBall (S.symm x) ((1 / (4 * Real.sqrt B)) * D.radius) ⊆ Q.domain := by
  have hr := D.radius_pos
  refine ⟨⟨D.dim_pos, S.symm x, D.radius / (2 * Real.sqrt B), by positivity⟩, ?_, ?_⟩
  · intro z hz
    have hz' : ‖z - S.symm x‖ * Real.sqrt B < D.radius / 2 := by
      rw [← lt_div_iff₀ (by positivity), div_div, ← dist_eq_norm]
      exact mem_ball.mp hz
    have hh : dist (S z) x ≤ ‖z - S.symm x‖ * Real.sqrt B := by
      rw [dist_eq_norm]
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow, Real.sq_sqrt hb.le, mul_comm]
      simpa using hu (z - S.symm x)
    change S z ∈ ball D.center D.radius
    exact mem_ball.mpr ((dist_triangle (S z) x D.center).trans_lt (by
      linarith [mem_ball.mp hx]))
  · apply closedBall_subset_ball
    change _ < D.radius / (2 * Real.sqrt B)
    field_simp
    linarith

def energy (w : D.Pair 1) (b : E m) := ∫ x, ‖row w x - b‖ ^ 2 ∂D.measure

lemma energy_nn (w : D.Pair 1) (b : E m) : 0 ≤ energy w b :=
  integral_nonneg fun _ => sq_nonneg _

lemma rowIntegral (S : Change m) {w : D.Pair 1} {v : E m → ℝ}
    (hg : row w =ᵐ[D.measure] grad v) (i : Fin m) (b : E m)
    {s : Set (E m)} (hsub : s ⊆ S ⁻¹' D.domain) :
    (∫ z in s, ‖partialD v i (S z) - b i‖) ≤
      factor S * (massRoot m D.radius * Real.sqrt (energy w b)) := by
  have hG : MemLp (fun x => row w x - b) 2 D.measure :=
    (rowLp w).sub (memLp_const _)
  have hi := (hG.integrable (by norm_num)).norm
  have h := pullInt S (f := fun x => ‖row w x - b‖) hi
  have hae : ∀ᵐ z ∂volume.restrict (S ⁻¹' D.domain), row w (S z) = grad v (S z) := by
    apply ((emb S).ae_map_iff (p := fun x => row w x = grad v x)).mp
    rw [map_change S (U := D.domain) isOpen_ball.measurableSet]
    exact Measure.ae_smul_measure hg _
  have hh : ∀ᵐ z ∂volume.restrict s, ‖partialD v i (S z) - b i‖ ≤ ‖row w (S z) - b‖ := by
    filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl) hae] with z hz
    rw [hz]
    exact PiLp.norm_apply_le (grad v (S z) - b) i
  have he : (fun z => ‖partialD v i (S z) - b i‖) =ᵐ[volume.restrict s]
      (fun z => ‖row w (S z) i - b i‖) := by
    filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl) hae] with z hz
    rw [hz]
    rfl
  have hj := pullInt S (D := D) (f := fun x => ‖row w x i - b i‖)
    (((hG.eval_piLp i).integrable (by norm_num)).norm)
  refine (integral_mono_ae ((hj.mono_set hsub).congr he.symm) (h.mono_set hsub) hh).trans ?_
  refine (setIntegral_mono_set h (Eventually.of_forall fun _ => norm_nonneg _)
    (Eventually.of_forall fun _ hx => hsub hx)).trans ?_
  rw [integral_change S D (fun x => ‖row w x - b‖)]
  exact mul_le_mul_of_nonneg_left (l1Bound D hG) (factor_pos S).le

lemma scaleSquare (m n : ℕ) (K F : ℝ) {c r V e : ℝ}
    (hc : 0 < c) (hr : 0 < r) (hv : 0 < V) (he : 0 ≤ e) :
    (K / (c * r) ^ (m + n) * (F * (Real.sqrt (r ^ m * V) * Real.sqrt e))) ^ 2 =
      (K / c ^ (m + n) * F) ^ 2 * V / r ^ (m + 2 * n) * e := by
  rw [mul_pow, mul_pow F, mul_pow (Real.sqrt _), Real.sq_sqrt (by positivity), Real.sq_sqrt he,
    mul_pow c, pow_add r, pow_add r, mul_comm 2 n, pow_mul]
  field_simp

lemma scalarEstimate (hm : 0 < m) {a B : ℝ} (ha : 0 < a) (hb : 0 < B)
    (α : Multiset (Fin m)) :
    ∃ K : ℝ, 0 < K ∧ ∀ {D : Disk m} (w : D.Pair 1) (S : Change m),
      (∀ x y, ⟪S x,y⟫_ℝ = ⟪x,S y⟫_ℝ) →
      (∀ x, a * ‖x‖ ^ 2 ≤ ‖S x‖ ^ 2) →
      (∀ x, ‖S x‖ ^ 2 ≤ B * ‖x‖ ^ 2) →
      ∀ v : E m → ℝ, ContDiffOn ℝ ∞ v D.domain → row w =ᵐ[D.measure] grad v →
      (∀ z ∈ S ⁻¹' D.domain, P201Specs.laplacian (v ∘ S) z = 0) →
      ∀ x ∈ ball D.center (D.radius / 2), ∀ (i : Fin m) (b : E m),
      ‖P102.U4.multiPartial (fun y => partialD v i (S y) - b i) α (S.symm x)‖ ^ 2 ≤
        K / D.radius ^ (m + 2 * α.card) * energy w b := by
  obtain ⟨K, hk, h⟩ := P201.DerivativesLiouville.interior_derivative_estimate hm α
  let F := (1 / Real.sqrt a) ^ m
  let c := 1 / (4 * Real.sqrt B)
  have hc : 0 < c := by unfold c; positivity
  have hF : 0 < F := by unfold F; positivity
  have hV := unitMass_pos m
  refine ⟨(K / c ^ (m + α.card) * F) ^ 2 * unitMass m, by positivity, ?_⟩
  intro D w S hs hlo hup v hv hg hl x hx i b
  have hr := D.radius_pos
  obtain ⟨Q, hq, hball⟩ := interior S hb hup hx
  have hh := h (region Q) _ (harmonicRow S hs hv hl hq i (b i)) (S.symm x)
    (c * D.radius) (by positivity) hball
  rw [← scaleSquare m α.card K F hc hr hV (energy_nn w b)]
  apply pow_le_pow_left₀ (norm_nonneg _ ) _ 2
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine (rowIntegral S hg i b (ball_subset_closedBall.trans (hball.trans hq))).trans ?_
  unfold massRoot
  rw [volumeFormula hm 0 hr]
  exact mul_le_mul_of_nonneg_right (factor_bound hm S ha hlo) (by positivity)

lemma partialChange (S : Change m) (hs : ∀ x y, ⟪S x,y⟫_ℝ = ⟪x,S y⟫_ℝ)
    {f : E m → ℝ} {x : E m} (hf : DifferentiableAt ℝ f x) (b : ℝ) (j : Fin m) :
    partialD (fun y => f (S y) - b) j (S.symm x) = S (grad f x) j := by
  have h : DifferentiableAt ℝ f (S (S.symm x)) := by simpa
  have he := gradChain S hs f h
  rw [S.apply_symm_apply] at he
  rw [← he]
  change _ = partialD (f ∘ S) j (S.symm x)
  unfold partialD
  erw [((h.hasFDerivAt.comp (S.symm x) S.hasFDerivAt).sub_const b).fderiv,
    (h.hasFDerivAt.comp (S.symm x) S.hasFDerivAt).fderiv]

lemma sumBound {r e : ℝ} {n : ℕ} (K : Fin m → ℝ) (v : E m)
    (h : ∀ j, ‖v j‖ ^ 2 ≤ K j / r ^ n * e) :
    ‖v‖ ^ 2 ≤ (∑ j, K j) / r ^ n * e := by
  rw [PiLp.norm_sq_eq_of_L2, Finset.sum_div, Finset.sum_mul]
  exact Finset.sum_le_sum (fun i _ => h i)

theorem bounds : FrozenInteriorBoundsSpec.bounds := by
  intro m a B ha hb
  by_cases hm : 0 < m
  swap
  · exact ⟨1, one_pos, fun D => (hm D.dim_pos).elim⟩
  obtain ⟨K, hk, h0⟩ := scalarEstimate hm ha hb 0
  choose L hL h1 using fun j : Fin m => scalarEstimate hm ha hb {j}
  let M := ∑ j, L j
  have hM : 0 ≤ M := Finset.sum_nonneg fun j _ => (hL j).le
  let C := 1 + m * K + m * (M / a)
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C, hC, ?_⟩
  intro D A hsym hlo hup w hw
  obtain ⟨S, hs, he⟩ := squareRoot ha hsym hlo
  have sq (x : E m) : ‖S x‖ ^ 2 = ⟪A x,x⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, ← hs, he]
  have hl (x : E m) : a * ‖x‖ ^ 2 ≤ ‖S x‖ ^ 2 := by rw [sq]; exact hlo x
  have hu (x : E m) : ‖S x‖ ^ 2 ≤ B * ‖x‖ ^ 2 := by rw [sq]; exact hup x
  obtain ⟨v, hv, hf, hg, hz⟩ := smoothRep S hs he hw
  refine ⟨v, hv, hf, hg, ?_⟩
  intro x hx
  have hr := D.radius_pos
  have hx' : x ∈ D.domain := ball_subset_ball (half_le_self hr.le) hx
  constructor
  · have h (i : Fin m) : ‖grad v x i‖ ^ 2 ≤ K / D.radius ^ m * energy w 0 := by
      simpa [emptyPartial, grad] using h0 w S hs hl hu v hv hg hz x hx i 0
    have hh := sumBound (fun _ => K) (grad v x) h
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hh
    have hle : (m : ℝ) * K ≤ C := by
      unfold C
      exact le_add_of_le_of_nonneg (le_add_of_nonneg_left zero_le_one) (by positivity)
    have hfin := hh.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hle (pow_nonneg hr.le m)) (energy_nn w 0))
    simpa [energy] using hfin
  intro b
  have h (i j : Fin m) :
      ‖S (grad (partialD v i) x) j‖ ^ 2 ≤ L j / D.radius ^ (m + 2) * energy w b := by
    have hd := ((smoothPartial hv i).contDiffAt (isOpen_ball.mem_nhds hx')).differentiableAt
      (by simp)
    have hh := h1 j w S hs hl hu v hv hg hz x hx i b
    rw [singlePartial, partialChange S hs hd] at hh
    simpa using hh
  have hi (i : Fin m) : ‖grad (partialD v i) x‖ ^ 2 ≤
      M / a / D.radius ^ (m + 2) * energy w b := by
    have hh := (hl _).trans (sumBound L (S (grad (partialD v i) x)) (h i))
    calc
      _ ≤ (M / D.radius ^ (m + 2) * energy w b) / a :=
        (le_div_iff₀' ha).mpr hh
      _ = _ := by ring
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    ← mul_div_assoc] at hh
  have hle : (m : ℝ) * (M / a) ≤ C := le_add_of_nonneg_left (by positivity)
  exact hh.trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hle (pow_nonneg hr.le _)) (energy_nn w b))

end A056.FrozenInteriorBounds
