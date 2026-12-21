import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.HolonomyTangent
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.TransportedCurvatureSpan
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.ExpLocal
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.ExpNaturality
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.LinearExp
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.ComponentGeneration
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Deriv

open Set Filter
open scoped ContDiff Manifold Matrix Matrix.Norms.Operator Topology Interval

namespace GeoEleven.HolonomyTangent

open SmoothManifolds.ModelData (Euclidean)
open Specs.Geo0702.Core.OrthogonalGroup (O Mat dim)
open Specs.Geo0702.Holonomy.AmbroseSinger (matrixToFiber)
open Specs.GeoEleven.HolonomyTangent
open Specs.GeoEleven.HolonomyDefs
open Specs.GeoEleven.LieGroups (groupHomDifferentialValue)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option linter.style.haveILetI false
set_option linter.overlappingInstances false

/-- Integrating a continuous one-parameter family over a short interval
gives an invertible matrix. Translating that integral gives smoothness. -/
private theorem smooth_oneParameter {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    [CompleteSpace R] (f : ℝ → R) (hf : Continuous f) (hzero : f 0 = 1)
    (hmul : ∀ x y, f (x + y) = f x * f y) : ContDiff ℝ ∞ f := by
  have hn : ∀ᶠ t in 𝓝 (0 : ℝ), ‖f t - 1‖ < 1 / 2 := by
    exact (isOpen_lt (continuous_norm.comp (hf.sub continuous_const)) continuous_const).mem_nhds
      (by simp [hzero])
  obtain ⟨a, ha, hball⟩ := Metric.eventually_nhds_iff_ball.mp hn
  let b := a / 2
  have hb : 0 < b := by dsimp [b]; positivity
  let A := ∫ t in 0..b, f t
  have hnear : ‖b⁻¹ • A - 1‖ < 1 := by
    have he : b⁻¹ • A - 1 = b⁻¹ • (∫ t in 0..b, (f t - 1)) := by
      rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _), smul_sub, intervalIntegral.integral_const]
      simp [A, smul_smul, inv_mul_cancel₀ hb.ne']
    rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hb)]
    have hbound : ‖∫ t in 0..b, (f t - 1)‖ ≤ (1 / 2 : ℝ) * b := by
      have hh := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun t : ℝ => f t - 1) (a := 0) (b := b) (C := 1 / 2) (fun t ht => by
          rw [uIoc_of_le hb.le] at ht
          refine (hball t ?_).le
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]
          dsimp [b] at ht
          linarith [ht.2])
      simpa [abs_of_pos hb] using hh
    calc
      _ ≤ b⁻¹ * ((1 / 2 : ℝ) * b) := mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hb.le)
      _ = 1 / 2 := by field_simp
      _ < 1 := by norm_num
  have hu : IsUnit A := by
    have hunit : IsUnit (b⁻¹ • A) := by
      rw [← sub_sub_self (1 : R) (b⁻¹ • A)]
      exact (Units.oneSub _ (by rw [norm_sub_rev]; exact hnear)).isUnit
    have hscalar := (isUnit_iff_ne_zero.mpr hb.ne').map (algebraMap ℝ R)
    have h := hscalar.mul hunit
    rwa [← Algebra.smul_def, smul_smul, mul_inv_cancel₀ hb.ne', one_smul] at h
  obtain ⟨U, hU⟩ := hu
  let P := fun x : ℝ => ∫ t in 0..x, f t
  have hP (x : ℝ) : HasDerivAt P (f x) x :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have heq (x : ℝ) : f x = (P (x + b) - P x) * (↑U⁻¹ : R) := by
    have htrans : P (x + b) - P x = f x * A := by
      rw [sub_eq_iff_eq_add]
      calc
        P (x + b) = P x + ∫ t in x..x+b, f t := by
          exact (intervalIntegral.integral_add_adjacent_intervals
            (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)).symm
        _ = f x * A + P x := by
          have hshift : (∫ t in 0..b, f (x + t)) = ∫ t in x..x+b, f t := by
            simpa only [add_zero] using (intervalIntegral.integral_comp_add_left (a := 0) (b := b) f x)
          rw [← hshift]
          simp only [hmul]
          rw [add_comm]
          congr 1
          exact (ContinuousLinearMap.mul ℝ R (f x)).intervalIntegral_comp_comm
            (hf.intervalIntegrable _ _)
    rw [htrans, ← hU, mul_assoc, Units.mul_inv, mul_one]
  rw [contDiff_infty]
  intro n
  induction n with
  | zero => exact contDiff_zero.mpr hf
  | succ n ih =>
    have hPn : ContDiff ℝ (↑(n + 1) : WithTop ℕ∞) P := by
      rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
      refine ⟨fun x => (hP x).differentiableAt, by norm_num, ?_⟩
      have hD : deriv P = f := funext fun x => (hP x).deriv
      rwa [hD]
    rw [show f = _ from funext heq]
    have hshift : ContDiff ℝ (↑(n + 1) : WithTop ℕ∞) (fun x : ℝ => x + b) :=
      (contDiff_id : ContDiff ℝ _ (@id ℝ)).add contDiff_const
    exact ((hPn.comp hshift).sub hPn).mul contDiff_const

private theorem mfderiv_mul_at_one {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Group G] [TopologicalSpace G] [ChartedSpace F G] [LieGroup 𝓘(ℝ, F) ∞ G]
    {p q : E → G} (hp : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) p 0)
    (hq : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) q 0)
    (hp0 : p 0 = 1) (hq0 : q 0 = 1) (v : TangentSpace 𝓘(ℝ, E) (0 : E)) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) (fun x => p x * q x) 0 v =
      (show F from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) p 0 v) +
        (show F from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) q 0 v) := by
  let I := 𝓘(ℝ, F)
  let m := fun z : G × G => z.1 * z.2
  have hm : MDifferentiableAt (I.prod I) I m (1, 1) :=
    (contMDiff_mul I ∞).mdifferentiableAt (by simp)
  rw [show (fun x => p x * q x) = m ∘ (fun x => (p x, q x)) from rfl]
  erw [mfderiv_comp_apply_of_eq _ hm (hp.prodMk hq) (by simp [hp0, hq0]) v,
    mfderiv_prodMk hp hq]
  erw [mfderiv_prod_eq_add_apply hm]
  dsimp [m]
  rw [show (fun z : G => z * 1) = id from funext mul_one,
    show (fun z : G => 1 * z) = id from funext one_mul, mfderiv_id]
  rfl

/-- A continuous representation into the units of a finite-dimensional real
algebra is smooth. Products of the one-parameter curves of a basis provide
coordinates near the identity. -/
private theorem smooth_representation {E G R : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] [T2Space G] [SecondCountableTopology G]
    [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    (f : G →* Rˣ) (hf : Continuous fun g => (f g : R)) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, R) ∞ f := by
  classical
  let I := 𝓘(ℝ, E)
  let IR := 𝓘(ℝ, R)
  letI : ContMDiffMul IR ∞ R := ⟨by
    dsimp [IR]
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (contDiff_fst.mul contDiff_snd : ContDiff ℝ ∞ (fun z : R × R => z.1 * z.2)).contMDiff⟩
  let b := Module.finBasis ℝ E
  let L := Finset.univ.toList (α := Fin (Module.finrank ℝ E))
  let c (i : Fin (Module.finrank ℝ E)) : E →L[ℝ] ℝ := (b.coord i).toContinuousLinearMap
  let p (i : Fin (Module.finrank ℝ E)) (x : E) : G :=
    Exponential.gamma (G := G) (b i) (c i x)
  have hp (i) : ContMDiff I I ∞ (p i) :=
    (Exponential.gamma_hasInitialVelocity (G := G) (b i)).1.comp (c i).contDiff.contMDiff
  have hp0 (i) : p i 0 = 1 := by
    simp [p, (Exponential.gamma_hasInitialVelocity (G := G) (b i)).2.1]
  have hp' (i) (x : E) : mfderiv I I (p i) 0 x = c i x • b i := by
    rw [show p i = Exponential.gamma (G := G) (b i) ∘ c i from rfl]
    have hg := (Exponential.gamma_hasInitialVelocity (G := G) (b i))
    rw [mfderiv_comp_apply_of_eq _ (hg.1.mdifferentiableAt (by simp))
      ((c i).hasFDerivAt.hasMFDerivAt.mdifferentiableAt) (map_zero _) x,
      (c i).hasFDerivAt.hasMFDerivAt.mfderiv]
    let D := mfderiv 𝓘(ℝ, ℝ) I (Exponential.gamma (G := G) (b i)) 0
    change D (c i x) = _
    calc
      _ = D (c i x • (1 : ℝ)) := congrArg D (by simp)
      _ = c i x • D (1 : ℝ) := D.map_smul _ _
      _ = _ := congrArg (fun y : E => c i x • y) hg.2.2.2
  have hfp (i) : ContMDiff I IR ∞ (fun x => (f (p i x) : R)) := by
    let g := Exponential.gamma (G := G) (b i)
    have hg := Exponential.gamma_hasInitialVelocity (G := G) (b i)
    have hs := smooth_oneParameter (fun t => (f (g t) : R)) (hf.comp hg.1.continuous)
      (by simp [g, hg.2.1])
      (fun s t => by simp [g, hg.2.2.1])
    exact (hs.comp (c i).contDiff).contMDiff
  let P (l : List (Fin (Module.finrank ℝ E))) (x : E) := (l.map (fun i => p i x)).prod
  have hP (l) : ContMDiff I I ∞ (P l) ∧ P l 0 = 1 ∧
      ∀ v : E, mfderiv I I (P l) 0 v = (l.map fun i => c i v • b i).sum := by
    induction l with
    | nil =>
      refine ⟨contMDiff_const, rfl, ?_⟩
      intro v
      change mfderiv I I (fun _ : E => (1 : G)) 0 v = (0 : E)
      rw [mfderiv_const]
      rfl
    | cons i l ih =>
      refine ⟨(hp i).mul ih.1, by
        change p i 0 * P l 0 = 1
        rw [hp0, ih.2.1, mul_one], fun v => ?_⟩
      change mfderiv I I (fun x => p i x * P l x) 0 v = c i v • b i + (l.map fun j => c j v • b j).sum
      rw [mfderiv_mul_at_one ((hp i).mdifferentiableAt (by simp))
          (ih.1.mdifferentiableAt (by simp)) (hp0 i) ih.2.1, hp', ih.2.2]
  have hFP (l) : ContMDiff I IR ∞ (fun x => (f (P l x) : R)) := by
    induction l with
    | nil => simpa [P] using (contMDiff_const (c := (1 : R)) :
        ContMDiff I IR ∞ (fun _ : E => (1 : R)))
    | cons i l ih =>
      change ContMDiff I IR ∞ (fun x => (f (p i x * P l x) : R))
      simp only [map_mul, Units.val_mul]
      exact (hfp i).mul ih
  have hd : Function.Bijective (mfderiv I I (P L) 0) := by
    have he (v : E) : mfderiv I I (P L) 0 v = v := by
      rw [(hP L).2.2]
      have hh : (L.map fun i => c i v • b i).sum = ∑ i, c i v • b i := by
        simp [L, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.sum]
      exact hh.trans (b.sum_repr v)
    exact ⟨fun _ _ h => (he _).symm.trans (h.trans (he _)), fun x => ⟨x, he x⟩⟩
  obtain ⟨D, _⟩ := GeoEleven.localInverse (hP L).1 hd
  have hs : ContMDiffAt I IR ∞ (fun g => (f g : R)) 1 := by
    rw [← (hP L).2.1]
    refine ((hFP L).contMDiffAt.comp _ D.contMDiffAt_localInverse).congr_of_eventuallyEq ?_
    filter_upwards [D.localInverse_open_source.mem_nhds D.localInverse_mem_source] with y hy
    exact congrArg (fun z => (f z : R)) (D.localInverse_right_inv hy).symm
  apply ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val
  intro g
  have htrans : ContMDiffAt I I ∞ (fun y : G => g⁻¹ * y) g :=
    (contMDiff_const.mul contMDiff_id).contMDiffAt
  have hcomp := hs.comp_of_eq (x := g) htrans (inv_mul_cancel g)
  have hconst : ContMDiffAt I IR ∞ (fun _ : G => (f g : R)) g := contMDiffAt_const
  have hm : ContMDiffAt I IR ∞ (fun x => (f g : R) * (f (g⁻¹ * x) : R)) g :=
    hconst.mul hcomp
  change ContMDiffAt I IR ∞ (fun x => (f x : R)) g
  simpa only [← Units.val_mul, ← map_mul, mul_inv_cancel_left] using hm

private def orthogonalUnits (r : ℕ) : ULift.{u} (O r) →* (Mat r)ˣ where
  toFun A := Unitary.toUnits A.down
  map_one' := Unitary.toUnits.map_one
  map_mul' A B := Unitary.toUnits.map_mul A.down B.down

private theorem orthogonalUnits_smooth {r : ℕ}
    [ChartedSpace (Euclidean (dim r)) (ULift.{u} (O r))]
    [IsManifold 𝓘(ℝ, Euclidean (dim r)) ∞ (ULift.{u} (O r))]
    [LieGroup 𝓘(ℝ, Euclidean (dim r)) ∞ (ULift.{u} (O r))]
    [T2Space (ULift.{u} (O r))] [SecondCountableTopology (ULift.{u} (O r))] :
    ContMDiff 𝓘(ℝ, Euclidean (dim r)) 𝓘(ℝ, Mat r) ∞ (orthogonalUnits r) := by
  apply smooth_representation
  change Continuous (fun a : ULift.{u} (O r) => (a.down : Mat r))
  exact continuous_subtype_val.comp continuous_uliftDown

private theorem matrixToFiber_apply {r : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (e : Euclidean r ≃ₗ[ℝ] V) (A : Mat r) (x : V) :
    matrixToFiber e A x = e (A *ᵥ e.symm x) := by
  simp [matrixToFiber, LinearEquiv.arrowCongr_apply]

private theorem matrixToFiber_one {r : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (e : Euclidean r ≃ₗ[ℝ] V) (w : V) :
    matrixToFiber e 1 w = w := by rw [matrixToFiber_apply, Matrix.one_mulVec, e.apply_symm_apply]

private theorem matrixToFiber_mul {r : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (e : Euclidean r ≃ₗ[ℝ] V) (A B : Mat r) (w : V) :
    matrixToFiber e (A * B) w = matrixToFiber e A (matrixToFiber e B w) := by
  simp [matrixToFiber_apply, Matrix.mulVec_mulVec]

private def stabilizingMatrices {r : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (e : Euclidean r ≃ₗ[ℝ] V) (W : Submodule ℝ V) : Submodule ℝ (Mat r) where
  carrier := {A | ∀ w ∈ W, matrixToFiber e A w ∈ W}
  zero_mem' := by simp
  add_mem' ha hb w hw := by simpa using W.add_mem (ha w hw) (hb w hw)
  smul_mem' t A ha w hw := by simpa using W.smul_mem t (ha w hw)

private theorem stabilizingMatrices_exp {r : ℕ} {V : Type*}
    [AddCommGroup V] [Module ℝ V]
    (e : Euclidean r ≃ₗ[ℝ] V) (W : Submodule ℝ V) {A : Mat r}
    (hA : A ∈ stabilizingMatrices e W) :
    NormedSpace.exp A ∈ stabilizingMatrices e W := by
  let S := stabilizingMatrices e W
  have hpow (k : ℕ) : A ^ k ∈ S := by
    induction k with
    | zero => exact fun w hw => by simpa [matrixToFiber_one] using hw
    | succ k ih =>
      intro w hw
      rw [pow_succ', matrixToFiber_mul]
      exact hA _ (ih w hw)
  exact S.closed_of_finiteDimensional.mem_of_tendsto
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A)
    (Eventually.of_forall fun t : Finset ℕ =>
      S.sum_mem fun k _ => S.smul_mem ((k.factorial : ℝ)⁻¹) (hpow k))

private theorem connected_stabilizer {E G : Type*} {r : ℕ}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G] [ConnectedSpace G]
    (f : G →* (Mat r)ˣ) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Mat r) ∞ f)
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (e : Euclidean r ≃ₗ[ℝ] V) (W : Submodule ℝ V) :
    (∀ j, (f j : Mat r) ∈ stabilizingMatrices e W) ↔
    (∀ v : TangentSpace 𝓘(ℝ, E) (1 : G),
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Mat r) (fun j => (f j : Mat r)) 1 v ∈
        stabilizingMatrices e W) := by
  let : T2Space (Mat r)ˣ := Units.isOpenEmbedding_val.isEmbedding.t2Space
  let : SecondCountableTopology (Mat r)ˣ :=
    Units.isOpenEmbedding_val.isEmbedding.secondCountableTopology
  let S := stabilizingMatrices e W
  let d : E →L[ℝ] Mat r := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Mat r) (fun j => (f j : Mat r)) 1
  have hexp (v : TangentSpace 𝓘(ℝ, E) (1 : G)) :
      (f (Exponential.exp v) : Mat r) = NormedSpace.exp (d v) := by
    have hchain := mfderiv_comp_apply_of_eq (1 : G)
      (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, Mat r)) (I'' := 𝓘(ℝ, Mat r))
      ((Units.contMDiff_val (𝕜 := ℝ) (n := ∞)).mdifferentiableAt (by simp))
      (hf.mdifferentiableAt (by simp)) f.map_one v
    let D := mfderiv 𝓘(ℝ, Mat r) 𝓘(ℝ, Mat r) (Units.val : (Mat r)ˣ → Mat r) 1
    have he : d v = D (groupHomDifferentialValue (E := E) (F := Mat r) f v) :=
      hchain.trans (congrArg D ((groupHomDifferential_apply f v).trans rfl)).symm
    calc
      _ = ((Exponential.exp (groupHomDifferentialValue (E := E) (F := Mat r) f v) :
        (Mat r)ˣ) : Mat r) := congrArg Units.val (Exponential.map_exp f hf v)
      _ = NormedSpace.exp (d v) :=
        (LinearExp.unitsExp _).trans (congrArg (NormedSpace.exp : Mat r → Mat r) he.symm)
  constructor
  · intro h v
    have hp (t : ℝ) : NormedSpace.exp (t • d v) ∈ S := by
      rw [← map_smul, ← hexp]
      exact h _
    have hd : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • d v)) (d v) 0 := by
      simpa using hasDerivAt_exp_smul_const (d v) (0 : ℝ)
    refine S.closed_of_finiteDimensional.mem_of_tendsto hd.tendsto_slope ?_
    exact Eventually.of_forall fun t => S.smul_mem _ (S.sub_mem (hp t) (hp 0))
  · intro h j
    let K : Subgroup G :=
      { carrier := {j | (f j : Mat r) ∈ S ∧ (f j⁻¹ : Mat r) ∈ S}
        one_mem' := by
          change ((f 1 : Mat r) ∈ S ∧ (f (1 : G)⁻¹ : Mat r) ∈ S)
          simp only [inv_one, map_one, Units.val_one, and_self]
          exact fun w hw => by simpa [matrixToFiber_one] using hw
        mul_mem' := by
          intro x y hx hy
          constructor
          · intro w hw
            rw [map_mul, Units.val_mul, matrixToFiber_mul]
            exact hx.1 _ (hy.1 _ hw)
          · intro w hw
            rw [mul_inv_rev, map_mul, Units.val_mul, matrixToFiber_mul]
            exact hy.2 _ (hx.2 _ hw)
        inv_mem' := by
          intro x hx
          change (f x⁻¹ : Mat r) ∈ S ∧ (f (x⁻¹)⁻¹ : Mat r) ∈ S
          exact ⟨hx.2, by simpa only [inv_inv] using hx.1⟩ }
    obtain ⟨L, _, h1, _, _, hright, _⟩ :=
      ExpLocal.exists_localLog (E := E) (G := G)
    have hExpMem (v : TangentSpace 𝓘(ℝ, E) (1 : G)) :
        (f (Exponential.exp v) : Mat r) ∈ S :=
      (hexp v).symm ▸ stabilizingMatrices_exp e W (h v)
    have hsub : L.target ⊆ (K : Set G) := by
      intro x hx
      let v : TangentSpace 𝓘(ℝ, E) (1 : G) := L.symm x
      have hv : Exponential.exp v = x := hright hx
      change (f x : Mat r) ∈ S ∧ (f x⁻¹ : Mat r) ∈ S
      exact ⟨hv ▸ hExpMem v, (Exponential.exp_neg v).trans
        (congrArg Inv.inv hv) ▸ hExpMem (-v)⟩
    have hgen : Subgroup.closure L.target = ⊤ :=
      GeoEleven.closure_eq_top_of_connectedLieGroup
        (E := E) (L.open_target.mem_nhds h1)
    have htop : Subgroup.closure L.target ≤ K := (Subgroup.closure_le K).mpr hsub
    rw [hgen] at htop
    have hj : j ∈ K := htop (Subgroup.mem_top j)
    exact hj.1

theorem holonomyInvariant_iff_span_stable : holonomyInvariant_iff_span_stableType := by
  intro E M _ _ _ _ _ _ _ _ _ g C hC R hR p W
  obtain ⟨e, J, k, t, cJ, cO, tJ, sJ, tO, sO, mJ, mO, lJ, lO, conn, incl, B,
    _, hincl, hCoord, hEntry, hSpan⟩ :=
    TransportedCurvatureSpan.transportedCurvatureSpan g C hC R hR p
  letI := t
  letI := cJ
  letI := cO
  letI := tJ
  letI := sJ
  letI := tO
  letI := sO
  letI := mJ
  letI := mO
  letI := lJ
  letI := lO
  letI := conn
  let r := Module.finrank ℝ E
  let IJ := 𝓘(ℝ, Euclidean k)
  let IO := 𝓘(ℝ, Euclidean (dim r))
  let IM := 𝓘(ℝ, Mat r)
  let f := (orthogonalUnits r).comp incl.inclusion
  have hf : ContMDiff IJ IM ∞ f := orthogonalUnits_smooth.comp incl.smooth
  have hval (j : J) : (f j : Mat r) = (j.val.down : Mat r) := by
    change ((orthogonalUnits r (incl.inclusion j) : (Mat r)ˣ) : Mat r) = _
    rw [hincl]
    rfl
  let a := (Units.val : (Mat r)ˣ → Mat r) ∘ orthogonalUnits r
  have ha : ContMDiff IO IM ∞ a := Units.contMDiff_val.comp orthogonalUnits_smooth
  have hda (v : TangentSpace IO (1 : ULift (O r))) :
      mfderiv IO IM a 1 v = B v := by
    apply Matrix.ext
    intro i j
    let c : Mat r →L[ℝ] ℝ :=
      ((Matrix.entryLinearMap ℝ ℝ i j) : Mat r →ₗ[ℝ] ℝ).toContinuousLinearMap
    have hh := mfderiv_comp_apply_of_eq (1 : ULift (O r))
      (I := IO) (I' := IM) (I'' := 𝓘(ℝ, ℝ))
      (c.hasFDerivAt.hasMFDerivAt.mdifferentiableAt (x := a 1))
      (ha.mdifferentiableAt (by simp)) rfl v
    rw [c.hasFDerivAt.hasMFDerivAt.mfderiv] at hh
    exact hh.symm.trans (hEntry v i j).symm
  have hd (v : TangentSpace IJ (1 : J)) :
      mfderiv IJ IM (fun j => (f j : Mat r)) 1 v =
        B (mfderiv IJ IO (Subtype.val : J → ULift (O r)) 1 v) := by
    change mfderiv IJ IM (a ∘ incl.inclusion) 1 v = _
    rw [mfderiv_comp_apply_of_eq _ (ha.mdifferentiableAt (by simp))
      (incl.smooth.mdifferentiableAt (by simp)) incl.inclusion.map_one, hda, hincl]
    rfl
  have hGroup : HolonomyInvariantValue g C hC p W ↔
      ∀ j, (f j : Mat r) ∈ stabilizingMatrices e W := by
    have hact (A : TangentSpace 𝓘(ℝ, E) p ≃ₗ[ℝ] TangentSpace 𝓘(ℝ, E) p)
        (j : J) (hj : ∀ z : Euclidean r, A (e z) = e ((j.val.down : Mat r) *ᵥ z))
        (w : TangentSpace 𝓘(ℝ, E) p) : A w = matrixToFiber e (f j : Mat r) w := by
      rw [hval, matrixToFiber_apply]
      simpa using hj (e.symm w)
    -- Every group element acts by an invertible endomorphism of the fiber.
    let A (j : J) := (e.symm.trans (Matrix.GeneralLinearGroup.toLin (f j)).toLinearEquiv).trans e
    have hA (j : J) (z : Euclidean r) : A j (e z) = e ((j.val.down : Mat r) *ᵥ z) := by
      change e ((f j : Mat r) *ᵥ e.symm (e z)) = _
      rw [e.symm_apply_apply, hval]
    constructor
    · intro h j w hw
      rw [← hact _ j (hA j)]
      have hh := h (A j) ((hCoord (A j)).mpr ⟨j, hA j⟩)
      rw [← hh]
      exact ⟨w, hw, rfl⟩
    · intro h T hT
      obtain ⟨j, hj⟩ := (hCoord T).mp hT
      apply le_antisymm
      · rintro _ ⟨w, hw, rfl⟩
        exact (hact T j hj w).symm ▸ h j w hw
      · intro w hw
        have hw' := h j⁻¹ w hw
        refine ⟨_, hw', ?_⟩
        change T (matrixToFiber e (f j⁻¹ : Mat r) w) = w
        rw [hact T j hj, ← matrixToFiber_mul, ← Units.val_mul, ← map_mul, mul_inv_cancel,
          map_one, Units.val_one, matrixToFiber_one]
  rw [hGroup, connected_stabilizer f hf e W, ← hSpan]
  constructor
  · rintro h _ ⟨v, rfl⟩
    change B (mfderiv IJ IO (Subtype.val : J → ULift (O r)) 1 v) ∈
      stabilizingMatrices e W
    rw [← hd]
    exact h v
  · intro h v
    rw [hd]
    exact h _ ⟨v, rfl⟩

end
end GeoEleven.HolonomyTangent
