import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.IrrationalTransport
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.FlatLocalEuclidean
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.LoopSets
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.TransportLaws
import Mathlib.Analysis.Matrix.Normed
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible

set_option autoImplicit false

namespace Geo0702.Holonomy.IrrationalTransport

open Set Filter Matrix
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.BundleData
open SmoothManifolds.BundleMetricData
open P202.ConnectionData
open Specs.Geo0702.Holonomy.IrrationalTransport
open scoped Matrix Topology unitInterval
open scoped Specs.Geo0702.Holonomy.IrrationalTransport

noncomputable section

def generator : GeneratorType := generatorValue
def rotation : RotationType := rotationValue
def area : AreaType := @areaValue

private def complexBlocks : ℂ × ℂ →+* Matrix (Fin 4) (Fin 4) ℝ where
  toFun z :=
    !![z.1.re, -z.1.im, 0, 0;
       z.1.im, z.1.re, 0, 0;
       0, 0, z.2.re, -z.2.im;
       0, 0, z.2.im, z.2.re]
  map_one' := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.one_apply]
  map_zero' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_add' z w := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Complex.add_re, Complex.add_im] <;> ring
  map_mul' z w := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, Complex.mul_re, Complex.mul_im] <;> ring

private theorem continuous_complexBlocks : Continuous complexBlocks := by
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;>
    first
    | exact continuous_const
    | exact Complex.continuous_re.comp continuous_fst
    | exact Complex.continuous_re.comp continuous_snd
    | exact Complex.continuous_im.comp continuous_fst
    | exact Complex.continuous_im.comp continuous_snd
    | exact (Complex.continuous_im.comp continuous_fst).neg
    | exact (Complex.continuous_im.comp continuous_snd).neg

open scoped Matrix.Norms.Operator in
theorem exponential_eq_rotation : ExponentialType := by
  intro rate t
  have hgen : complexBlocks ((t : ℂ) * Complex.I, ((rate * t : ℝ) : ℂ) * Complex.I) =
      t • generatorValue rate := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [complexBlocks, generatorValue, Complex.mul_re, Complex.mul_im] <;> ring
  rw [← hgen]
  refine (NormedSpace.map_exp complexBlocks continuous_complexBlocks _).symm.trans ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [complexBlocks, rotationValue, Prod.fst_exp, Prod.snd_exp,
      ← Complex.exp_eq_exp_ℂ, Complex.exp_re, Complex.exp_im, Complex.mul_re, Complex.mul_im]

private def twoRotations (s t : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  complexBlocks ((Real.cos s : ℂ) + (Real.sin s : ℂ) * Complex.I,
    (Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I)

private theorem rotation_two (r t : ℝ) :
    rotationValue r t = twoRotations t (r * t) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [rotationValue, twoRotations, complexBlocks, RingHom.coe_mk, MonoidHom.coe_mk,
      OneHom.coe_mk] <;>
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, add_zero, zero_add, sub_zero]

private theorem continuous_twoRotations (s : ℝ) : Continuous (twoRotations s) := by
  apply continuous_complexBlocks.comp
  exact continuous_const.prodMk
    ((Complex.continuous_ofReal.comp Real.continuous_cos).add
      ((Complex.continuous_ofReal.comp Real.continuous_sin).mul continuous_const))

theorem rotations_not_closed : NonclosedType := by
  intro rate hirr hclosed
  let τ : ℝ := 2 * Real.pi
  have hτ : τ ≠ 0 := by dsimp [τ]; positivity
  have hd : Dense (↑(AddSubgroup.closure {rate * τ, τ}) : Set ℝ) :=
    dense_addSubgroupClosure_pair_iff.mpr (by rwa [mul_div_cancel_right₀ _ hτ])
  have he : twoRotations 0 Real.pi ∈ range (rotationValue rate) := by
    have hpre : IsClosed (twoRotations 0 ⁻¹' range (rotationValue rate)) :=
      hclosed.preimage (continuous_twoRotations 0)
    apply hpre.closure_subset_iff.mpr ?_ (hd Real.pi)
    intro x hx
    obtain ⟨m, n, h⟩ := AddSubgroup.mem_closure_pair.mp hx
    change twoRotations 0 x ∈ range (rotationValue rate)
    refine ⟨m * τ, ?_⟩
    rw [rotation_two]
    have hx' : x = rate * ((m : ℝ) * τ) + n * τ := by
      rw [← h, zsmul_eq_mul, zsmul_eq_mul]
      ring
    rw [hx']
    unfold twoRotations
    congr 2
    · rw [show (m : ℝ) * τ = 0 + (m : ℝ) * (2 * Real.pi) by simp [τ]]
      rw [Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
    · rw [show (n : ℝ) * τ = n * (2 * Real.pi) by rfl]
      rw [Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
  obtain ⟨t, ht⟩ := he
  have hcos : Real.cos t = 1 := by
    simpa [rotationValue, twoRotations, complexBlocks, Complex.mul_re]
      using congrArg (fun A : Matrix (Fin 4) (Fin 4) ℝ => A 0 0) ht
  have hsin : Real.sin (rate * t) = 0 := by
    simpa [rotationValue, twoRotations, complexBlocks, Complex.mul_im]
      using congrArg (fun A : Matrix (Fin 4) (Fin 4) ℝ => A 3 2) ht
  have hcos' : Real.cos (rate * t) = -1 := by
    simpa [rotationValue, twoRotations, complexBlocks, Complex.mul_re]
      using congrArg (fun A : Matrix (Fin 4) (Fin 4) ℝ => A 2 2) ht
  obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff t).mp hcos
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hsin
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp at hm
    norm_num [← hm] at hcos'
  apply hirr
  refine ⟨(n : ℚ) / (2 * m), ?_⟩
  push_cast
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm0
  apply (div_eq_iff (mul_ne_zero (by norm_num) hmR)).mpr
  apply mul_right_cancel₀ Real.pi_ne_zero
  rw [hn, ← hm]
  ring

open SmoothManifolds.FreeProperQuotient (euclideanIdentityChart euclideanManifold_identity)
open SmoothManifolds.PathIntegrationData SmoothManifolds.TangentData

private theorem smooth_euclidean_curve {f : ℝ → Euclidean 2}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) {a b : ℝ} (hab : a ≤ b) :
    SmoothOnInterval plane f a b := by
  refine ⟨hab, hf.continuous.continuousOn, ?_⟩
  intro t _ _
  let k : ℝ → Euclidean 2 := fun s => f (t + s)
  have hk : ContDiff ℝ (⊤ : ℕ∞) k := hf.comp (contDiff_const.add contDiff_id)
  refine ⟨by simp, hk.continuous.continuousWithinAt, ?_⟩
  intro e he hpe
  obtain ⟨c, hc, hcs, _, hcv⟩ := euclideanManifold_identity 2
  have hpc : f t ∈ c.source := hcs ▸ mem_univ _
  obtain ⟨U, hU, hpU, F, hF, heq⟩ :=
    (SmoothManifolds.manifoldContDiff_id ⊤ _ plane.smoothStructure.property.1 (f t)).2
      c hc e he hpc hpe
  refine ⟨k ⁻¹' U, hU.preimage hk.continuous, by simpa [k, hcv] using hpU,
    F ∘ k, hF.comp hk.contDiffOn (mapsTo_preimage _ _), ?_⟩
  have hcont : Tendsto k (𝓝[curveParameterSet (sideAt a b t)] 0) (𝓝 (f t)) := by
    simpa [k, ContinuousWithinAt] using hk.continuous.continuousWithinAt (x := (0 : ℝ))
      (s := curveParameterSet (sideAt a b t))
  simpa only [hcv, id_eq, Function.comp_def, k] using (heq.comp_tendsto hcont).symm

private def rectangleSide (p : Euclidean 2) (h : ℝ) (i : ℕ) (t : ℝ) : Euclidean 2 :=
  p + (if i = 0 then ![t, 0]
    else if i = 1 then ![1, h * (t - 1)]
    else if i = 2 then ![3 - t, h]
    else ![0, h * (4 - t)])

private theorem rectangleSide_smooth (p : Euclidean 2) (h : ℝ) {i : ℕ} (hi : i < 4) :
    ContDiff ℝ (⊤ : ℕ∞) (rectangleSide p h i) := by
  interval_cases i <;> apply contDiff_const.add <;> apply contDiff_pi.mpr <;>
    intro j <;> fin_cases j <;> simp <;> fun_prop

private theorem side_zero {t : ℝ} (ht : t ≤ 0) : sideParameter t = 0 :=
  max_eq_left (le_trans (min_le_right 1 t) ht)

private theorem side_between {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t ≤ 1) : sideParameter t = t := by
  rw [sideParameter, min_eq_right h₁, max_eq_right h₀]

private theorem side_one {t : ℝ} (ht : 1 ≤ t) : sideParameter t = 1 := by
  rw [sideParameter, min_eq_left ht, max_eq_right zero_le_one]

private theorem rectangle_agrees (p : Euclidean 2) (h : ℝ) {i : ℕ} (hi : i < 4) :
    EqOn (rectangleTrace p h) (rectangleSide p h i) (Icc (i : ℝ) (i + 1)) := by
  intro t ht
  interval_cases i
  · have ht₀ : 0 ≤ t := by exact_mod_cast ht.1
    have ht₁ : t ≤ 1 := by simpa using ht.2
    simp [rectangleTrace, rectangleSide, side_between ht₀ ht₁,
      side_zero (show t - 1 ≤ 0 by linarith),
      side_zero (show t - 2 ≤ 0 by linarith), side_zero (show t - 3 ≤ 0 by linarith)]
  · have ht₀ : 1 ≤ t := by exact_mod_cast ht.1
    have ht₁ : t ≤ 2 := by exact_mod_cast ht.2
    simp [rectangleTrace, rectangleSide, side_one ht₀,
      side_between (show 0 ≤ t - 1 by linarith) (show t - 1 ≤ 1 by linarith),
      side_zero (show t - 2 ≤ 0 by linarith), side_zero (show t - 3 ≤ 0 by linarith)]
  · have ht₀ : 2 ≤ t := by exact_mod_cast ht.1
    have ht₁ : t ≤ 3 := by exact_mod_cast ht.2
    funext j
    fin_cases j <;> simp [rectangleTrace, rectangleSide, side_one (show 1 ≤ t by linarith),
      side_one (show 1 ≤ t - 1 by linarith), side_zero (show t - 3 ≤ 0 by linarith),
      side_between (show 0 ≤ t - 2 by linarith) (show t - 2 ≤ 1 by linarith)]
    ring
  · have ht₀ : 3 ≤ t := by exact_mod_cast ht.1
    have ht₁ : t ≤ 4 := by exact_mod_cast ht.2
    have he : 1 - (t - 3) = 4 - t := by ring
    funext j
    fin_cases j <;> simp [rectangleTrace, rectangleSide, he, side_one (show 1 ≤ t by linarith),
      side_one (show 1 ≤ t - 1 by linarith), side_one (show 1 ≤ t - 2 by linarith),
      side_between (show 0 ≤ t - 3 by linarith) (show t - 3 ≤ 1 by linarith)]

private theorem rectangle_continuous (p : Euclidean 2) (h : ℝ) :
    Continuous (rectangleTrace p h) := by
  have hs : Continuous sideParameter := continuous_const.max (continuous_const.min continuous_id)
  apply continuous_const.add
  apply continuous_pi
  intro i
  fin_cases i
  · exact hs.sub (hs.comp (continuous_id.sub continuous_const))
  · exact continuous_const.mul ((hs.comp (continuous_id.sub continuous_const)).sub
      (hs.comp (continuous_id.sub continuous_const)))

private def rectanglePath (p : Euclidean 2) (h : ℝ) : BasedLoop plane 0 4 p := by
  let hab : (0 : ℝ) ≤ 4 := by norm_num
  let f := rectangleTrace p h
  have hpiece : PiecewiseSmoothOn plane f 0 4 := by
    refine ⟨hab, (rectangle_continuous p h).continuousOn, ?_⟩
    refine ⟨⟨4, Nat.cast, by norm_num, by norm_num, ?_⟩, ?_⟩
    · intro i _ j _ hij
      exact_mod_cast hij
    · intro i hi
      change SmoothOnInterval plane f (i : ℝ) ((i + 1 : ℕ) : ℝ)
      rw [Nat.cast_add, Nat.cast_one]
      exact SmoothManifolds.PathIntegration.smoothOnInterval_congr plane (rectangleSide p h i) f
        (smooth_euclidean_curve (rectangleSide_smooth p h hi) (by linarith))
        (rectangle_agrees p h hi)
  refine ⟨⟨hab, fun t => f t.val, ?_⟩, ?_, ?_⟩
  · exact piecewiseSmoothOn_congr hpiece (fun t ht => IccExtend_of_mem hab _ ht)
  · change f 0 = p
    funext j
    fin_cases j <;> simp [f, rectangleTrace, side_zero]
  · change f 4 = p
    funext j
    fin_cases j <;> simp [f, rectangleTrace, side_one, show (1 : ℝ) ≤ 4 by norm_num,
      show (1 : ℝ) ≤ 4 - 2 by norm_num, show (1 : ℝ) ≤ 4 - 1 by norm_num,
      show (1 : ℝ) ≤ 4 - 3 by norm_num]

private def rectangleCoefficient (p : Euclidean 2) (h : ℝ) (i : ℕ) : ℝ :=
  if i = 1 then (p 0 + 1) * h else if i = 3 then p 0 * -h else 0

private theorem rectangle_integrand (p : Euclidean 2) (h : ℝ) {i : ℕ} (hi : i < 4) :
    let c := IccExtend (rectanglePath p h).val.ordered (rectanglePath p h).val.toFun
    EqOn (fun t => c t 0 * deriv (fun s => c s 1) t)
      (fun _ => rectangleCoefficient p h i) (Ioo (i : ℝ) (i + 1)) := by
  intro c t ht
  have htrace : c =ᶠ[𝓝 t] rectangleSide p h i := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    have hs' : s ∈ Icc (0 : ℝ) 4 :=
      ⟨le_trans (Nat.cast_nonneg i) hs.1.le, hs.2.le.trans (by exact_mod_cast (Nat.succ_le_of_lt hi))⟩
    exact (IccExtend_of_mem (rectanglePath p h).val.ordered _ hs').trans
      (rectangle_agrees p h hi ⟨hs.1.le, hs.2.le⟩)
  have hy : (fun s => c s 1) =ᶠ[𝓝 t] (fun s => rectangleSide p h i s 1) :=
    htrace.fun_comp (fun x => x 1)
  dsimp only
  rw [htrace.eq_of_nhds, hy.deriv_eq]
  interval_cases i <;> simp [rectangleSide, rectangleCoefficient, Pi.add_apply]

theorem rectangle_realizes : RectangleType := by
  intro p h
  let γ := rectanglePath p h
  refine ⟨γ, fun _ => rfl, SimplyConnectedSpace.paths_homotopic _ _, ?_⟩
  let c := IccExtend γ.val.ordered γ.val.toFun
  let f : ℝ → ℝ := fun t => c t 0 * deriv (fun s => c s 1) t
  have hpiece (i : ℕ) (hi : i < 4) :
      IntervalIntegrable f MeasureTheory.volume (i : ℝ) (i + 1) ∧
      (∫ t in (i : ℝ)..(i + 1), f t) = rectangleCoefficient p h i := by
    have hle : (i : ℝ) ≤ i + 1 := by linarith
    have he := rectangle_integrand p h hi
    refine ⟨(intervalIntegrable_congr_uIoo
      (uIoo_of_le hle ▸ he)).mpr intervalIntegrable_const, ?_⟩
    rw [intervalIntegral.integral_congr_Ioo_of_le hle he, intervalIntegral.integral_const]
    simp
  obtain ⟨h₀, I₀⟩ := hpiece 0 (by decide)
  obtain ⟨h₁, I₁⟩ := hpiece 1 (by decide)
  obtain ⟨h₂, I₂⟩ := hpiece 2 (by decide)
  obtain ⟨h₃, I₃⟩ := hpiece 3 (by decide)
  norm_num [rectangleCoefficient] at h₀ h₁ h₂ h₃ I₀ I₁ I₂ I₃
  change (∫ t in (0 : ℝ)..4, f t) = h
  rw [← intervalIntegral.integral_add_adjacent_intervals ((h₀.trans h₁).trans h₂) h₃,
    ← intervalIntegral.integral_add_adjacent_intervals (h₀.trans h₁) h₂,
    ← intervalIntegral.integral_add_adjacent_intervals h₀ h₁, I₀, I₁, I₂, I₃]
  ring

open P202.Geometry.ConnectionForms (section_ext section_add_apply section_smul_apply
  mulSection_apply act_apply scalarDerivative_global pointDerivative_global
  section_evaluation_surjective)
open SmoothManifolds.FrameData (totalize totalize_of_mem)
open SmoothManifolds.SectionExtension (totalSection totalSection_of_mem)

private theorem trivialization_apply (i : Unit) (p : Euclidean 2) (x : Euclidean 4) :
    bundle.trivialization i ⟨p, x⟩ = (p, x) := rfl

private def standardFrame : LocalFrame bundle univ isOpen_univ :=
  SmoothManifolds.ConstantRankBundles.trivializationFrame bundle ()

private theorem standardFrame_coordinates : IsStandardFrame standardFrame := by
  intro p x
  change ((Pi.basisFun ℝ (Fin 4)).map (bundle.fiberCoordinates () p.val p.property).symm).equivFun x = x
  rw [Module.Basis.map_equivFun, LinearEquiv.trans_apply, LinearEquiv.symm_symm]
  change (Pi.basisFun ℝ (Fin 4)).equivFun (bundle.fiberCoordinates () p.val p.property x) = x
  rw [Pi.basisFun_equivFun, LinearEquiv.refl_apply]
  exact rfl

private theorem standardFrame_member (p : Euclidean 2) (j : Fin 4) :
    (frameMember standardFrame j).val p = Pi.single j 1 := by
  let q : (univ : Set (Euclidean 2)) := ⟨p, mem_univ p⟩
  change standardFrame.section_ j q = _
  rw [← standardFrame.basis_eq, ← standardFrame_coordinates q (standardFrame.basis q j)]
  funext i
  simp [Module.Basis.equivFun_self, Pi.single_apply, eq_comm]

private theorem standardFrame_coefficient (s : Section bundle) (i : Fin 4) (p : Euclidean 2) :
    (frameCoefficient standardFrame s i).val p = s.val p i := by
  exact congrFun (standardFrame_coordinates ⟨p, mem_univ p⟩ (s.val p)) i

private def coordinate (i : Fin 2) : GlobalSmooth plane := by
  refine ⟨fun p => p i, (SmoothManifolds.mem_globalSmoothAlgebra_iff plane _).mpr ?_⟩
  intro p
  obtain ⟨c, hc, hcs, _, hcv⟩ := euclideanManifold_identity 2
  apply SmoothManifolds.scalarContDiffAt_of_chart plane.smoothStructure.property.1 hc
    (hcs ▸ mem_univ p)
  exact ⟨univ, isOpen_univ, mem_univ _, fun x => x i,
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) i).contDiff.contDiffOn, Eventually.of_forall (fun q => congrFun (hcv q) i)⟩

private def constant (c : ℝ) : GlobalSmooth plane := algebraMap ℝ (GlobalSmooth plane) c

private def fromCoefficients (v : Fin 4 → GlobalSmooth plane) : Section bundle :=
  ∑ i, mulSection (v i) (frameMember standardFrame i)

private theorem fromCoefficients_apply (v : Fin 4 → GlobalSmooth plane) (p : Euclidean 2)
    (i : Fin 4) : (fromCoefficients v).val p i = (v i).val p := by
  classical
  simp only [fromCoefficients, Submodule.coe_sum, Finset.sum_apply, mulSection_apply,
    standardFrame_member, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  simp

private def covariant (rate : ℝ) (X : Field plane) (s : Section bundle) : Section bundle :=
  fromCoefficients (fun i =>
    act plane X (frameCoefficient standardFrame s i) +
    coordinate 0 * act plane X (coordinate 1) *
      ∑ j, constant (generatorValue rate i j) * frameCoefficient standardFrame s j)

private theorem covariant_apply (rate : ℝ) (X : Field plane)
    (s : Section bundle) (p : Euclidean 2) (i : Fin 4) :
    (covariant rate X s).val p i =
      (act plane X (frameCoefficient standardFrame s i)).val p +
      (p 0 * (act plane X (coordinate 1)).val p) *
        (generatorValue rate).mulVec (s.val p) i := by
  classical
  rw [covariant, fromCoefficients_apply]
  let ev : GlobalSmooth plane →+* ℝ :=
    (Pi.evalRingHom (fun _ : Euclidean 2 => ℝ) p).comp (globalSmoothAlgebra plane).val.toRingHom
  change ev (_ + _ * _ * ∑ j, _) = _
  simp only [map_add, map_mul, map_sum]
  change (_ : ℝ) + (p 0 * _) * (∑ j, generatorValue rate i j *
    (frameCoefficient standardFrame s j).val p) = _
  simp only [Matrix.mulVec, dotProduct, standardFrame_coefficient]
  rfl

private theorem coefficient_add (s t : Section bundle) (i : Fin 4) :
    frameCoefficient standardFrame (s + t) i =
      frameCoefficient standardFrame s i + frameCoefficient standardFrame t i := by
  apply Subtype.ext
  funext p
  simp only [Subalgebra.coe_add, Pi.add_apply, standardFrame_coefficient, section_add_apply]

private theorem coefficient_smul (a : ℝ) (s : Section bundle) (i : Fin 4) :
    frameCoefficient standardFrame (a • s) i =
      a • frameCoefficient standardFrame s i := by
  apply Subtype.ext
  funext p
  simp only [Subalgebra.coe_smul, Pi.smul_apply, standardFrame_coefficient, section_smul_apply]

private theorem coefficient_mul (f : GlobalSmooth plane) (s : Section bundle) (i : Fin 4) :
    frameCoefficient standardFrame (mulSection f s) i =
      f * frameCoefficient standardFrame s i := by
  apply Subtype.ext
  funext p
  simp only [Subalgebra.coe_mul, Pi.mul_apply, standardFrame_coefficient, mulSection_apply,
    Pi.smul_apply, smul_eq_mul]

private def modelConnection (rate : ℝ) : Connection bundle where
  cov :=
    { toFun := fun X =>
        { toFun := covariant rate X
          map_add' := by
            intro s t
            apply section_ext
            intro p
            funext i
            simp only [covariant_apply, coefficient_add, map_add,
              Pi.add_apply, Subalgebra.coe_add, section_add_apply, mulVec_add, mul_add]
            ring
          map_smul' := by
            intro a s
            apply section_ext
            intro p
            funext i
            simp only [RingHom.id_apply, covariant_apply, coefficient_smul, Derivation.map_smul, section_smul_apply, Pi.smul_apply, Subalgebra.coe_smul,
              mulVec_smul, smul_eq_mul]
            ring }
      map_add' := by
        intro X Y
        apply LinearMap.ext
        intro s
        apply section_ext
        intro p
        funext i
        simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, section_add_apply,
          covariant_apply, Pi.add_apply, act_apply]
        change (_ + _) + p 0 * (_ + _) * _ = _
        ring
      map_smul' := by
        intro a X
        apply LinearMap.ext
        intro s
        apply section_ext
        intro p
        funext i
        simp only [RingHom.id_apply, LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk,
          section_smul_apply, covariant_apply,
          Pi.smul_apply, act_apply]
        change a * _ + p 0 * (a * _) * _ = _
        ring }
  linear_field f X s := by
    apply section_ext
    intro p
    funext i
    simp only [LinearMap.coe_mk, AddHom.coe_mk, covariant_apply, mulSection_apply, Pi.smul_apply, act_apply]
    change f.val p * _ + p 0 * (f.val p * _) * _ = _
    ring
  leibniz X f s := by
    apply section_ext
    intro p
    funext i
    simp only [LinearMap.coe_mk, AddHom.coe_mk, covariant_apply, coefficient_mul, Derivation.leibniz,
      Subalgebra.coe_add, Pi.add_apply, Pi.smul_apply,
      Subalgebra.coe_mul, Pi.mul_apply, standardFrame_coefficient, mulSection_apply, section_add_apply, mulVec_smul,
      smul_eq_mul]
    ring

private theorem modelConnection_apply (rate : ℝ) (X : Field plane)
    (s : Section bundle) (p : Euclidean 2) (i : Fin 4) :
    ((modelConnection rate).cov X s).val p i =
      (act plane X (frameCoefficient standardFrame s i)).val p +
      (p 0 * (act plane X (coordinate 1)).val p) *
        (generatorValue rate).mulVec (s.val p) i :=
  covariant_apply rate X s p i

private theorem trivialization_symm (i : Unit) (p : Euclidean 2) (x : Euclidean 4) :
    (bundle.trivialization i).symm p x = x := by
  have h := (bundle.trivialization i).apply_mk_symm
    (show p ∈ (bundle.trivialization i).baseSet from mem_univ p) x
  exact congrArg Prod.snd ((trivialization_apply i p _).symm.trans h)

private def standardMetric : SmoothFiberMetric bundle where
  form _ := dotProductBilin ℝ ℝ
  symmetric _ := dotProduct_comm
  positive _ x hx := by
    change 0 < x ⬝ᵥ x
    have hn : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
    exact lt_of_le_of_ne hn (Ne.symm fun h => hx (dotProduct_self_eq_zero.mp h))
  smooth i j k := by
    simp only [trivialization_symm, dotProductBilin_apply_apply]
    intro p _
    exact ⟨continuousAt_const, fun c _ _ =>
      ⟨univ, isOpen_univ, mem_univ _, _, contDiffOn_const, Eventually.of_forall (fun _ => rfl)⟩⟩

private theorem modelConnection_form (rate : ℝ) :
    HasPrescribedForm rate (modelConnection rate) standardFrame := by
  intro p v
  obtain ⟨X, hX⟩ := section_evaluation_surjective (tangentBundle plane) p.val v
  rw [← hX]
  ext i j
  change (standardFrame.basis p).equivFun
      (pointDerivative (modelConnection rate) (totalSection (standardFrame.section_ j))
        p.val (X.val p.val)) i = _
  have he : totalSection (standardFrame.section_ j) = (frameMember standardFrame j).val := by
    funext q
    exact totalSection_of_mem _ q (mem_univ q)
  rw [standardFrame_coordinates, he, pointDerivative_global bundle, modelConnection_apply]
  have hcoeff : frameCoefficient standardFrame (frameMember standardFrame j) i =
      constant ((Pi.single j (1 : ℝ) : Euclidean 4) i) := by
    apply Subtype.ext
    funext q
    rw [standardFrame_coefficient, standardFrame_member]
    rfl
  rw [hcoeff, constant, Derivation.map_algebraMap, standardFrame_member]
  change 0 + (p.val 0 * (act plane X (coordinate 1)).val p.val) *
    (generatorValue rate *ᵥ Pi.single j 1) i =
    (p.val 0 * scalarDerivative plane (coordinate 1).val p.val (X.val p.val)) *
      generatorValue rate i j
  rw [scalarDerivative_global, Matrix.mulVec_single_one, zero_add]
  rfl

private theorem modelConnection_compatible (rate : ℝ) :
    IsMetricCompatible (modelConnection rate) standardMetric.form := by
  intro X s t p
  let f : GlobalSmooth plane :=
    ∑ i : Fin 4, frameCoefficient standardFrame s i * frameCoefficient standardFrame t i
  let ev : GlobalSmooth plane →+* ℝ :=
    (Pi.evalRingHom (fun _ : Euclidean 2 => ℝ) p).comp (globalSmoothAlgebra plane).val.toRingHom
  have he : f.val = (fun q => standardMetric.form q (s.val q) (t.val q)) := by
    funext q
    let evq : GlobalSmooth plane →+* ℝ :=
      (Pi.evalRingHom (fun _ : Euclidean 2 => ℝ) q).comp (globalSmoothAlgebra plane).val.toRingHom
    change evq (∑ i : Fin 4, frameCoefficient standardFrame s i *
      frameCoefficient standardFrame t i) = dotProduct (s.val q) (t.val q)
    simp only [map_sum, map_mul]
    change (∑ i, (frameCoefficient standardFrame s i).val q *
      (frameCoefficient standardFrame t i).val q) = _
    simp only [standardFrame_coefficient, dotProduct]
  rw [← he, scalarDerivative_global]
  change ev (act plane X f) =
    dotProduct (((modelConnection rate).cov X s).val p) (t.val p) +
    dotProduct (s.val p) (((modelConnection rate).cov X t).val p)
  simp only [f, map_sum, Derivation.leibniz, map_add]
  change (∑ i, ((frameCoefficient standardFrame s i).val p *
    (act plane X (frameCoefficient standardFrame t i)).val p +
      (frameCoefficient standardFrame t i).val p *
        (act plane X (frameCoefficient standardFrame s i)).val p)) = _
  simp only [standardFrame_coefficient]
  simp [dotProduct, modelConnection_apply, Fin.sum_univ_four, Matrix.mulVec, generatorValue]
  ring

theorem exists_connection : ConnectionType :=
  fun rate => ⟨standardFrame, modelConnection rate, standardMetric, standardFrame_coordinates,
    modelConnection_form rate, fun _ _ _ => rfl, modelConnection_compatible rate⟩

open P202.MetricData (tangentStructure tangentRealization)
open P202.CurveData P202.CurveConnectionData
open P202.Geometry.PiecewiseCurves (node_mem)
open SmoothManifolds.FreeProperQuotient (euclideanIdentityAtlas)
open SmoothManifolds.PathIntegration (sub_mapsTo_side)
open Specs.Geo0702.Core.TransportData (representative basedTransportValue)

private theorem smooth_piece_coordinates {c : ℝ → Euclidean 2} {a b : ℝ}
    (hc : SmoothOnInterval plane c a b) (hab : a < b) :
    ContDiffOn ℝ 1 c (Icc a b) := by
  intro t ht
  obtain ⟨e, he, hsource, _, hval⟩ := euclideanManifold_identity 2
  obtain ⟨U, hU, hzero, F, hF, hagree⟩ :=
    (hc.2.2 t ht hab).2.2 e he (hsource ▸ mem_univ _)
  let shift : ℝ → ℝ := fun s => s - t
  have hs : Tendsto shift (𝓝[Icc a b] t) (𝓝[curveParameterSet (sideAt a b t)] 0) := by
    have hcont : Tendsto shift (𝓝[Icc a b] t) (𝓝 (shift t)) :=
      (continuous_id.sub continuous_const).continuousWithinAt
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa [shift] using hcont, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact sub_mapsTo_side ht hs
  have heq : c =ᶠ[𝓝[Icc a b] t] (F ∘ shift) := by
    simpa only [Function.comp_def, hval, shift, add_sub_cancel] using hagree.comp_tendsto hs
  have hFt : ContDiffAt ℝ 1 F (shift t) := by
    simpa [shift] using (hF.contDiffAt (hU.mem_nhds hzero)).of_le (m := 1) (by simp)
  exact (hFt.comp t (contDiff_id.sub contDiff_const).contDiffAt).contDiffWithinAt
    |>.congr_of_eventuallyEq_of_mem heq ht

private theorem representative_piece_smooth {a b : ℝ} (γ : PiecewiseSmoothPath plane a b)
    (i : Fin (representative γ).pieces) :
    let c := representative γ
    c.node i.castSucc < c.node i.succ ∧
    ContDiffOn ℝ 1 c (Icc (c.node i.castSucc) (c.node i.succ)) := by
  let d := γ.piecewiseSmooth.2.2.choose
  have hlt := SmoothManifolds.PathIntegration.Subdivision.start_lt_end d i.isLt
  exact ⟨hlt, smooth_piece_coordinates (γ.piecewiseSmooth.2.2.choose_spec _ i.isLt) hlt⟩

private def integrand (c : ℝ → Euclidean 2) (t : ℝ) : ℝ :=
  c t 0 * deriv (fun s => c s 1) t

private def pieceIntegrand (c : ℝ → Euclidean 2) (J : Set ℝ) (t : ℝ) : ℝ :=
  c t 0 * derivWithin (fun s => c s 1) J t

private theorem pieceIntegrand_continuous {c : ℝ → Euclidean 2} {a b : ℝ}
    (hc : ContDiffOn ℝ 1 c (Icc a b)) (hab : a < b) :
    ContinuousOn (pieceIntegrand c (Icc a b)) (Icc a b) := by
  apply ((continuous_apply 0).comp_continuousOn hc.continuousOn).mul
  have hy : ContDiffOn ℝ 1 (fun t => c t 1) (Icc a b) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).contDiff.contDiffOn
      |>.comp hc (mapsTo_univ _ _)
  exact hy.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl

private theorem pieceIntegrand_eq {c : ℝ → Euclidean 2} {a b : ℝ} :
    EqOn (integrand c) (pieceIntegrand c (Icc a b)) (Ioo a b) := by
  intro t ht
  dsimp [integrand, pieceIntegrand]
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]

private theorem integrand_integrable {a b : ℝ} (γ : PiecewiseSmoothPath plane a b) :
    IntervalIntegrable (integrand (representative γ)) MeasureTheory.volume a b := by
  let c := representative γ
  have hp (i : Fin c.pieces) :
      IntervalIntegrable (integrand c) MeasureTheory.volume (c.node i.castSucc) (c.node i.succ) := by
    obtain ⟨hlt, hc⟩ := representative_piece_smooth γ i
    apply (intervalIntegrable_congr_uIoo ((uIoo_of_le hlt.le).symm ▸ pieceIntegrand_eq)).mpr
    exact (pieceIntegrand_continuous hc hlt).intervalIntegrable_of_Icc hlt.le
  have hpre (n : ℕ) (hn : n ≤ c.pieces) :
      IntervalIntegrable (integrand c) MeasureTheory.volume a (c.node ⟨n, by omega⟩) := by
    induction n with
    | zero =>
      change IntervalIntegrable (integrand c) MeasureTheory.volume a (c.node 0)
      rw [c.first_node]
    | succ n ih => exact (ih (by omega)).trans (hp ⟨n, by omega⟩)
  have hlast := hpre c.pieces le_rfl
  change IntervalIntegrable (integrand c) MeasureTheory.volume a (c.node (Fin.last c.pieces)) at hlast
  rwa [c.last_node] at hlast

private theorem coordinateDerivative_velocity {c : ℝ → Euclidean 2} {J : Set ℝ} {t : ℝ}
    {v : TangentSpace plane (c t)} (hv : HasVelocityWithinAt plane c J t v)
    (ht : t ∈ J) (hJ : UniqueDiffWithinAt ℝ J t) :
    scalarDerivative plane (coordinate 1).val (c t) v = derivWithin (fun s => c s 1) J t := by
  -- Compare the derivative of the scalar coordinate with the velocity in the identity chart.
  obtain ⟨e, he, hsource, _, hval⟩ := euclideanManifold_identity 2
  let i : SmoothManifolds.BundleOperationsData.TangentIndex plane := ⟨e, he⟩
  have hp : c t ∈ e.source := hsource ▸ mem_univ _
  have hp' : c t ∈ (tangentBundle plane).baseSet i := (tangentRealization plane).baseSet i ▸ hp
  have hv' := P202.Geometry.PiecewiseCurves.hasVelocityWithinAt_coordinates hv ht e he hp
  let L : Euclidean 2 →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  have hd := L.hasFDerivAt.comp_hasDerivWithinAt t hv'
  have hD := P202.Geometry.FlatLocalEuclidean.scalarDerivative_eq_fderiv
    i (c t) hp' (coordinate 1).val L univ isOpen_univ (mem_univ _) L.contDiff.contDiffOn
      (Eventually.of_forall (fun q => congrFun (hval q) 1)) v
  rw [L.fderiv] at hD
  have hcoord := (tangentRealization plane).coordinates i (c t) hp v
  change _ = L (((tangentRealization plane).space.bundle.trivialization i) ⟨c t, v⟩).2 at hD
  rw [hcoord] at hD
  rw [hD, ← hd.derivWithin hJ]
  congr 1
  exact funext fun s => congrFun (hval (c s)) 1

private theorem integral_extension {c : ℝ → Euclidean 2} {a b l u : ℝ}
    (hab : a ≤ b) (hl : a ≤ l) (hu : u ≤ b) (hlu : l < u)
    (hc : ContDiffOn ℝ 1 c (Icc l u))
    (hi : IntervalIntegrable (integrand c) MeasureTheory.volume a b) :
    ∃ F : ℝ → ℝ, ContDiff ℝ 1 F ∧
      EqOn F (fun t => -(∫ s in a..t, integrand c s)) (Icc l u) ∧
      ∀ t ∈ Icc l u, HasDerivAt F (-pieceIntegrand c (Icc l u) t) t := by
  let g := IccExtend hlu.le (fun t : Icc l u => pieceIntegrand c (Icc l u) t)
  have hg : Continuous g := continuous_IccExtend_iff.mpr
    (pieceIntegrand_continuous hc hlu).domRestrict
  let F : ℝ → ℝ := fun t => -(∫ s in a..l, integrand c s) - ∫ s in l..t, g s
  have hF (t : ℝ) : HasDerivAt F (-g t) t := by
    simpa [F] using (intervalIntegral.integral_hasDerivAt_right
      (hg.intervalIntegrable l t) hg.aestronglyMeasurable.stronglyMeasurableAtFilter
      hg.continuousAt).const_sub (∫ s in a..l, integrand c s |> Neg.neg)
  have hcont : ContDiff ℝ 1 F := by
    refine contDiff_one_iff_deriv.mpr ⟨fun t => (hF t).differentiableAt, ?_⟩
    have he : deriv F = fun t => -g t := funext fun t => (hF t).deriv
    rw [he]
    exact hg.neg
  refine ⟨F, hcont, ?_, ?_⟩
  · intro t ht
    have hal := hi.mono_set (by
      rw [uIcc_of_le hl, uIcc_of_le hab]
      exact Icc_subset_Icc le_rfl (ht.1.trans (ht.2.trans hu)))
    have hlt := hi.mono_set (by
      rw [uIcc_of_le ht.1, uIcc_of_le hab]
      exact Icc_subset_Icc hl (ht.2.trans hu))
    have he : (∫ s in l..t, g s) = ∫ s in l..t, integrand c s := by
      apply intervalIntegral.integral_congr_Ioo_of_le ht.1
      intro z hz
      exact (IccExtend_of_mem hlu.le _ ⟨hz.1.le, hz.2.le.trans ht.2⟩).trans
        (pieceIntegrand_eq (c := c) ⟨hz.1, hz.2.trans_le ht.2⟩).symm
    dsimp only [F]
    rw [he, ← intervalIntegral.integral_add_adjacent_intervals hal hlt]
    ring
  · intro t ht
    simpa only [g, IccExtend_of_mem _ _ ht] using hF t

private def rotateVector (rate : ℝ) (x : Euclidean 4) (t : ℝ) : Euclidean 4 :=
  (rotationValue rate t).mulVec x

private theorem rotateVector_smooth (rate : ℝ) (x : Euclidean 4) :
    ContDiff ℝ 1 (rotateVector rate x) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [rotateVector, rotationValue, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;>
    fun_prop

private theorem rotateVector_derivative (rate : ℝ) (x : Euclidean 4) (t : ℝ) :
    HasDerivAt (rotateVector rate x) ((generatorValue rate).mulVec (rotateVector rate x t)) t := by
  have hct := Real.hasDerivAt_cos t
  have hst := Real.hasDerivAt_sin t
  have hc := (Real.hasDerivAt_cos (rate * t)).scomp t ((hasDerivAt_id t).const_mul rate)
  have hs := (Real.hasDerivAt_sin (rate * t)).scomp t ((hasDerivAt_id t).const_mul rate)
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · simpa [rotateVector, generatorValue, rotationValue, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      add_comm, neg_add_rev, Pi.add_def] using (hct.mul_const (x 0)).add (hst.neg.mul_const (x 1))
  · simpa [rotateVector, generatorValue, rotationValue, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Pi.add_def]
      using (hst.mul_const (x 0)).add (hct.mul_const (x 1))
  · have hd := (hc.mul_const (x 2)).add (hs.neg.mul_const (x 3))
    convert hd using 1 <;>
      simp [rotateVector, generatorValue, rotationValue, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
        Function.comp_def, smul_eq_mul, Pi.add_def]
    all_goals ring
  · have hd := (hs.mul_const (x 2)).add (hc.mul_const (x 3))
    convert hd using 1 <;>
      simp [rotateVector, generatorValue, rotationValue, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
        smul_eq_mul, Pi.add_def]
    all_goals ring

private theorem rotation_zero (rate : ℝ) : rotationValue rate 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotationValue]

private theorem standardFrame_inverse {b : LocalFrame bundle univ isOpen_univ}
    (hb : IsStandardFrame b) (p : (univ : Set (Euclidean 2))) (z : Euclidean 4) :
    (b.basis p).equivFun.symm z = z := by
  rw [← hb p ((b.basis p).equivFun.symm z), LinearEquiv.apply_symm_apply]

private theorem trivial_total_continuous {c : ℝ → Euclidean 2} {v : ℝ → Euclidean 4}
    {J : Set ℝ} (hc : ContinuousOn c J) (hv : ContinuousOn v J) :
    ContinuousOn (fun t => (⟨c t, v t⟩ : Bundle.TotalSpace (Euclidean 4)
      (fun _ : Euclidean 2 => Euclidean 4))) J := by
  let e := bundle.trivialization ()
  have he := e.toOpenPartialHomeomorph.continuousOn_symm.comp (hc.prodMk hv)
    (show MapsTo (fun t => (c t, v t)) J e.target from fun t _ => ⟨mem_univ _, mem_univ _⟩)
  apply he.congr
  intro t _
  change _ = e.toOpenPartialHomeomorph.symm (c t, v t)
  rw [← e.mk_symm (show c t ∈ e.baseSet from mem_univ _) (v t), trivialization_symm]

private theorem constant_fiberCast {p q : Euclidean 2} (h : p = q) (x : Euclidean 4) :
    Specs.Geo0702.Core.TransportData.fiberCastValue
      (E := fun _ : Euclidean 2 => Euclidean 4) h x = x := by
  cases h
  rfl

theorem loop_transport : Specs.Geo0702.Holonomy.IrrationalTransport.TransportType := by
  intro rate b C hb hC a z p γ x
  let c := representative γ.val
  let primitive : ℝ → ℝ := fun t => -(∫ s in a..t, integrand c s)
  let v : ℝ → Euclidean 4 := rotateVector rate x ∘ primitive
  let s : Icc a z := ⟨a, left_mem_Icc.mpr γ.val.ordered⟩
  let t : Icc a z := ⟨z, right_mem_Icc.mpr γ.val.ordered⟩
  have hi := integrand_integrable γ.val
  have hp : ContinuousOn primitive (Icc a z) := by
    have hm : a ∈ uIcc a z := left_mem_uIcc
    change ContinuousOn (-(fun t => ∫ s in a..t, integrand c s)) (Icc a z)
    rw [← uIcc_of_le γ.val.ordered]
    exact (intervalIntegral.continuousOn_primitive_interval' hi hm).neg
  have he (i : Fin c.pieces) :
      ∃ F : ℝ → ℝ, ContDiff ℝ 1 F ∧
        EqOn F primitive (Icc (c.node i.castSucc) (c.node i.succ)) ∧
        ∀ t ∈ Icc (c.node i.castSucc) (c.node i.succ),
          HasDerivAt F (-pieceIntegrand c (Icc (c.node i.castSucc) (c.node i.succ)) t) t := by
    obtain ⟨hlt, hcd⟩ := representative_piece_smooth γ.val i
    exact integral_extension γ.val.ordered (node_mem c i.castSucc).1 (node_mem c i.succ).2 hlt hcd hi
  have hcoeff : coefficientsAlong b c v = v := by
    funext t
    rw [P202.Geometry.CurveCovariantDerivative.coefficientsAlong_of_mem _ _ _ _ (mem_univ _), hb]
  have hpfield : P202.ParallelData.ParallelField C c v := by
    refine ⟨trivial_total_continuous c.continuousOn
      ((rotateVector_smooth rate x).continuous.comp_continuousOn hp), ?_, ?_⟩
    · intro i t ht
      obtain ⟨F, hF, heq, _⟩ := he i
      have hf : EqOn (rotateVector rate x ∘ F) v _ :=
        fun q hq => congrArg (rotateVector rate x) (heq hq)
      refine ⟨univ, isOpen_univ, b, mem_univ _, rotateVector rate x ∘ F,
        ((rotateVector_smooth rate x).comp hF).contDiffAt, ?_, ?_⟩
      · rw [hcoeff, hf ht]
      · rw [hcoeff]
        exact hf.eventuallyEq_nhdsWithin.symm
    · intro i hlt t ht
      let J := Icc (c.node i.castSucc) (c.node i.succ)
      obtain ⟨F, _, heq, hd⟩ := he i
      have hf : EqOn (rotateVector rate x ∘ F) v J :=
        fun q hq => congrArg (rotateVector rate x) (heq hq)
      have hderiv := (rotateVector_derivative rate x (F t)).scomp_hasDerivWithinAt t
        (hd t ht).hasDerivWithinAt (s := J)
      rw [show rotateVector rate x (F t) = v t from hf ht] at hderiv
      have hvd := hderiv.congr_of_eventuallyEq_of_mem hf.eventuallyEq_nhdsWithin.symm ht
      have hsub : J ⊆ Icc a z := Icc_subset_Icc (node_mem c i.castSucc).1 (node_mem c i.succ).2
      obtain ⟨V, hV⟩ := P202.Geometry.PiecewiseCurves.CoordinateC1On.exists_withinVelocity
        (c.regular i) (c.continuousOn.mono hsub) ht
      refine ⟨V, hV, univ, isOpen_univ, b, mem_univ _, _, hcoeff.symm ▸ hvd, ?_⟩
      rw [frameDerivative, hcoeff, standardFrame_inverse hb, hC]
      change 0 = (-pieceIntegrand c J t) • (generatorValue rate *ᵥ v t) +
        ((c t 0 * scalarDerivative plane (coordinate 1).val (c t) V) •
          generatorValue rate) *ᵥ v t
      rw [coordinateDerivative_velocity hV ht (uniqueDiffOn_Icc hlt t ht), Matrix.smul_mulVec]
      change 0 = (-pieceIntegrand c J t) • _ + pieceIntegrand c J t • _
      rw [neg_smul, neg_add_cancel]
  have hv := (parallelField_iff_transport C γ.val s v).mp hpfield t
  have hs : v s = x := by
    change rotateVector rate x (-(∫ q in a..a, integrand c q)) = x
    simp [rotateVector, rotation_zero, intervalIntegral.integral_same]
  rw [hs] at hv
  unfold basedTransportValue Specs.Geo0702.Core.TransportData.transportValue
    Specs.Geo0702.Core.TransportData.transportAtValue
  simp only [constant_fiberCast]
  exact hv.symm

private theorem rotation_add (rate s t : ℝ) :
    rotationValue rate (s + t) = rotationValue rate s * rotationValue rate t := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotationValue, Matrix.mul_apply, Fin.sum_univ_four, mul_add, Real.cos_add, Real.sin_add] <;> ring

theorem rotations_one_parameter : OneParameterType := by
  intro rate
  refine ⟨rotation_zero rate, rotation_add rate, ?_⟩
  apply isConnected_range
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp [rotationValue] <;> fun_prop

private theorem rotation_transpose (rate t : ℝ) :
    (rotationValue rate t)ᵀ = rotationValue rate (-t) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotationValue, Matrix.transpose_apply]

private def rotationEquiv (rate t : ℝ) : Euclidean 4 ≃ₗ[ℝ] Euclidean 4 where
  __ := Matrix.toLin' (rotationValue rate t)
  invFun := (rotationValue rate (-t)).mulVec
  left_inv x := by
    change rotationValue rate (-t) *ᵥ (rotationValue rate t *ᵥ x) = x
    rw [Matrix.mulVec_mulVec, ← rotation_add, neg_add_cancel, rotation_zero, Matrix.one_mulVec]
  right_inv x := by
    change rotationValue rate t *ᵥ (rotationValue rate (-t) *ᵥ x) = x
    rw [Matrix.mulVec_mulVec, ← rotation_add, add_neg_cancel, rotation_zero, Matrix.one_mulVec]

private theorem rotation_isometry (rate s : ℝ) (x y : Euclidean 4) :
    dotProduct (rotationEquiv rate s x) (rotationEquiv rate s y) = dotProduct x y := by
  change (rotationValue rate s *ᵥ x) ⬝ᵥ (rotationValue rate s *ᵥ y) = x ⬝ᵥ y
  rw [dotProduct_comm (rotationValue rate s *ᵥ x),
    ← Matrix.dotProduct_transpose_mulVec, rotation_transpose, Matrix.mulVec_mulVec,
    ← rotation_add, neg_add_cancel, rotation_zero, Matrix.one_mulVec]

open Specs.Geo0702.Holonomy.LoopSets (fullHolonomyValue restrictedHolonomyValue fiberOrthogonalGroupValue)

theorem holonomy_eq_rotations : HolonomyType := by
  intro rate b C g hC hb hform hg p
  dsimp only
  have hforward (L : Euclidean 4 ≃ₗ[ℝ] Euclidean 4) {a z : ℝ} (γ : BasedLoop plane a z p)
      (hL : ∀ x : Euclidean 4, L x = basedTransportValue (B := bundle) C γ x) :
      matrixOf L = rotationValue rate (-areaValue γ.val) := by
    ext i j
    change L (Pi.single j 1) i = _
    rw [hL, loop_transport rate b C hb hform, Matrix.mulVec_single_one]
    rfl
  have hback (u : ℝ) :
      rotationValue rate u ∈
        (fun L : fiberOrthogonalGroupValue (g.form p) => matrixOf L.val) ''
          restrictedHolonomyValue (B := bundle) C g hC p := by
    obtain ⟨γ, _, hnull, harea⟩ := rectangle_realizes p (-u)
    let L : fiberOrthogonalGroupValue (g.form p) :=
      ⟨rotationEquiv rate u, by
        intro x y
        rw [hg, hg]
        exact rotation_isometry rate u x y⟩
    have hL (x : Euclidean 4) : L.val x = basedTransportValue (B := bundle) C γ x := by
      rw [loop_transport rate b C hb hform, harea, neg_neg]
      rfl
    refine ⟨L, ⟨0, 4, γ, hnull, hL⟩, ?_⟩
    simpa only [harea, neg_neg] using hforward L.val γ hL
  constructor
  · ext A
    constructor
    · rintro ⟨L, ⟨a, z, γ, hL⟩, rfl⟩
      exact ⟨-areaValue γ.val, (hforward L.val γ hL).symm⟩
    · rintro ⟨u, rfl⟩
      obtain ⟨L, ⟨a, z, γ, _, hL⟩, hA⟩ := hback u
      exact ⟨L, ⟨a, z, γ, hL⟩, hA⟩
  · ext A
    constructor
    · rintro ⟨L, ⟨a, z, γ, _, hL⟩, rfl⟩
      exact ⟨-areaValue γ.val, (hforward L.val γ hL).symm⟩
    · rintro ⟨u, rfl⟩
      exact hback u

end
end Geo0702.Holonomy.IrrationalTransport
