import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.WindowIndependence
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PhaseModel
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Polynomial
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.FourierTests
import MathGenome.Internal.ShiftLimits.ShiftLimits.Arithmetic.LiftProperties
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal MeasureTheory
open TopologicalSpace Finset

namespace ComplexShiftLimits.WindowIndependence

noncomputable section

open WindowIndependenceSpec
local notation "haar" => (ShiftLimits.ProcessSpec.circleHaar : Measure Circle)

private instance haarCircle : Measure.IsHaarMeasure haar := by
  change OrdinaryV89.AffineRecords.circleLaw.IsHaarMeasure
  unfold OrdinaryV89.AffineRecords.circleLaw
  infer_instance

private theorem angleExp_map :
    (uniformAngle : Measure ℝ).map Circle.exp = haar := by
  let T : ℝ := 2 * Real.pi
  have ht : 0 < T := by dsimp [T]; positivity
  let : Fact (0 < T) := ⟨ht⟩
  let : MeasurableSpace (Multiplicative (AddCircle T)) :=
    (inferInstance : MeasurableSpace (AddCircle T))
  let : BorelSpace (Multiplicative (AddCircle T)) :=
    (inferInstance : BorelSpace (AddCircle T))
  let f : Multiplicative (AddCircle T) →* Circle := {
    toFun x := AddCircle.toCircle x.toAdd
    map_one' := AddCircle.toCircle_zero
    map_mul' := AddCircle.toCircle_add }
  have hf : Continuous f := AddCircle.continuous_toCircle
  have he (x : ℝ) : f (Multiplicative.ofAdd (x : AddCircle T)) = Circle.exp x := by
    change AddCircle.toCircle (x : AddCircle T) = _
    rw [AddCircle.toCircle_apply_mk, show 2 * Real.pi / T = 1 by exact div_self ht.ne',
      one_mul]
  have hs : Function.Surjective f := by
    intro z
    exact ⟨Multiplicative.ofAdd ((Complex.arg (z : ℂ) : ℝ) : AddCircle T),
      (he _).trans (Circle.exp_arg z)⟩
  let vol : Measure (Multiplicative (AddCircle T)) := (volume : Measure (AddCircle T))
  have hv : vol.IsHaarMeasure := {
    toIsFiniteMeasureOnCompacts :=
      (inferInstance : IsFiniteMeasureOnCompacts (volume : Measure (AddCircle T)))
    toIsOpenPosMeasure :=
      (inferInstance : Measure.IsOpenPosMeasure (volume : Measure (AddCircle T)))
    map_mul_left_eq_self g := map_add_left_eq_self
      (volume : Measure (AddCircle T)) g.toAdd }
  let ν : Measure (Multiplicative (AddCircle T)) := (ENNReal.ofReal T)⁻¹ • vol
  let : ν.IsHaarMeasure := Measure.IsHaarMeasure.smul _
    (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
    (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr ht).ne')
  have hmass : ν Set.univ = haar Set.univ := by
    rw [show haar Set.univ = 1 from measure_univ]
    change ((ENNReal.ofReal T)⁻¹ • (volume : Measure (AddCircle T))) Set.univ = 1
    rw [Measure.smul_apply, AddCircle.measure_univ]
    exact ENNReal.inv_mul_cancel (by simp [ht]) ENNReal.ofReal_ne_top
  have hm := (f.measurePreserving (μ := ν) (ν := haar) hf hs hmass).map_eq
  have hq := AddCircle.measurePreserving_mk T 0
  change ((ENNReal.ofReal T)⁻¹ • volume.restrict (Set.Ico 0 T)).map Circle.exp = haar
  rw [restrict_Ico_eq_restrict_Ioc, Measure.map_smul _ Circle.exp.continuous.measurable.aemeasurable]
  rw [show Circle.exp = f ∘ (fun x : ℝ => Multiplicative.ofAdd (x : AddCircle T)) from
    funext fun x => (he x).symm]
  have hqmeas : Measurable (fun x : ℝ => Multiplicative.ofAdd (x : AddCircle T)) := hq.measurable
  rw [← Measure.map_map hf.measurable hqmeas]
  rw [show Measure.map (fun x : ℝ => Multiplicative.ofAdd (x : AddCircle T))
      (volume.restrict (Set.Ioc 0 T)) = vol from
    by
      have h := hq.map_eq
      rw [zero_add] at h
      exact h]
  rw [← Measure.map_smul _ hf.measurable.aemeasurable]
  exact hm

private def evaluationHom (d : Positive) (H : Finset ℤ) :
    (Fin (d : ℕ) → Circle) →* (H → Circle) where
  toFun z h := ∏ j : Fin (d : ℕ), z j ^ ((h : ℤ) ^ (j : ℕ))
  map_one' := by ext h; simp
  map_mul' x y := by ext h; simp [mul_zpow, Finset.prod_mul_distrib]

private theorem evaluation_exp (d : Positive) (H : Finset ℤ) (θ : Fin (d : ℕ) → ℝ) (h : H) :
    evaluationHom d H (fun j => Circle.exp (θ j)) h =
      Circle.exp (∑ j : Fin (d : ℕ), θ j * ((h : ℤ) : ℝ) ^ (j : ℕ)) := by
  change (∏ j : Fin (d : ℕ), _ ^ ((h : ℤ) ^ (j : ℕ))) = _
  change _ = Additive.toMul (Circle.expHom _)
  rw [map_sum]
  change _ = ∏ j : Fin (d : ℕ), Circle.exp (θ j * ((h : ℤ) : ℝ) ^ (j : ℕ))
  apply Finset.prod_congr rfl
  intro j _
  rw [mul_comm]
  simpa only [Int.cast_pow] using
    (Circle.exp_intCast_mul (θ j) ((h : ℤ) ^ (j : ℕ))).symm

private theorem evaluation_surjective (d : Positive) (H : Finset ℤ) (hd : H.card ≤ (d : ℕ)) :
    Function.Surjective (evaluationHom d H) := by
  classical
  -- The first `H.card` columns suffice to prescribe arbitrary real arguments.
  let e := H.equivFin
  let v : Fin H.card → ℝ := fun i => ((e.symm i : H) : ℤ)
  have hv : Function.Injective v := fun _ _ he =>
    e.symm.injective (Subtype.ext (Int.cast_injective he))
  have hu : IsUnit (Matrix.vandermonde v) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr
      (Matrix.det_vandermonde_ne_zero_iff.mpr hv))
  intro z
  obtain ⟨t, ht⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hu
    (fun i => Complex.arg (z (e.symm i) : ℂ))
  let θ : Fin (d : ℕ) → ℝ := fun i => if hi : (i : ℕ) < H.card then t ⟨i, hi⟩ else 0
  refine ⟨fun j => Circle.exp (θ j), funext fun h => ?_⟩
  rw [evaluation_exp, ← Circle.exp_arg (z h)]
  congr 1
  have hi := congrFun ht (e h)
  have hh : v (e h) = ((h : ℤ) : ℝ) := by simp [v]
  change (∑ j : Fin H.card, v (e h) ^ (j : ℕ) * t j) = _ at hi
  rw [hh] at hi
  have hp : (∑ j : Fin (d : ℕ), θ j * ((h : ℤ) : ℝ) ^ (j : ℕ)) =
      ∑ j : Fin H.card, t j * ((h : ℤ) : ℝ) ^ (j : ℕ) := by
    let emb : Fin H.card ↪ Fin (d : ℕ) := Fin.castLEEmb hd
    let g : Fin (d : ℕ) → ℝ := fun j => θ j * ((h : ℤ) : ℝ) ^ (j : ℕ)
    change ∑ i, g i = _
    have hemb (j : Fin H.card) : g (emb j) = t j * ((h : ℤ) : ℝ) ^ (j : ℕ) := by
      simp [g, emb, θ, j.isLt]
    simp_rw [← hemb]
    rw [← Finset.sum_map]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    have hn : ¬ (i : ℕ) < H.card := fun hn =>
      hi (Finset.mem_map.mpr ⟨⟨i, hn⟩, Finset.mem_univ _, rfl⟩)
    simp [g, θ, hn]
  rw [hp]
  simpa only [mul_comm (t _) _, Equiv.symm_apply_apply] using hi

theorem polynomialWindow : WindowIndependenceSpec.polynomialWindow := by
  intro d β u H hd
  have hc : Continuous (evaluationHom d H) := by
    apply continuous_pi
    intro h
    change Continuous (fun a : Fin (d : ℕ) → Circle =>
      ∏ j, a j ^ ((h : ℤ) ^ (j : ℕ)))
    exact continuous_finsetProd _ (fun j _ => (continuous_apply j).zpow _)
  have hm := (MonoidHom.measurePreserving (f := evaluationHom d H)
    (μ := Measure.pi (fun _ : Fin (d : ℕ) => haar)) (ν := haarWindow H)
    hc (evaluation_surjective d H hd) (by simp)).map_eq
  let c : H → Circle := fun h =>
    Circle.exp (leadingPhaseCoefficient d β u * ((h : ℤ) : ℝ) ^ (d : ℕ))
  have he : Measurable (fun θ : Fin (d : ℕ) → ℝ => fun j => Circle.exp (θ j)) :=
    Measurable.of_eval fun j => Circle.exp.continuous.measurable.comp (measurable_pi_apply j)
  have hf : (fun θ => H.restrict (polynomialPhasePath d β u θ)) =
      (fun z : H → Circle => c * z) ∘ evaluationHom d H ∘
        (fun θ j => Circle.exp (θ j)) := by
    funext θ h
    simp only [Function.comp_apply, Pi.mul_apply, evaluation_exp, c]
    change Circle.exp (_ + _) = _
    rw [Circle.exp_add, mul_comm]
  have hmul : Measurable (fun z : H → Circle => c * z) := measurable_const.mul measurable_id
  rw [hf, ← Measure.map_map hmul (hc.measurable.comp he),
    ← Measure.map_map hc.measurable he]
  change (((Measure.pi (fun _ : Fin (d : ℕ) => (uniformAngle : Measure ℝ))).map
    (fun θ j => Circle.exp (θ j))).map (evaluationHom d H)).map _ = _
  rw [Measure.pi_map_pi (fun _ => Circle.exp.continuous.measurable.aemeasurable)]
  simp only [angleExp_map, hm]
  exact (measurePreserving_mul_left (haarWindow H) c).map_eq

private theorem translatedPolynomialWindow (d : Positive) (β u : ℝ) (H : Finset ℤ)
    (hd : H.card ≤ (d : ℕ)) (c : H → Circle) :
    (lowerAngleLaw d : Measure _).map
      (fun θ => c * H.restrict (polynomialPhasePath d β u θ)) = haarWindow H := by
  have h := (measurable_polynomialPhasePath d β).comp
    (measurable_const.prodMk measurable_id : Measurable (fun θ : Fin (d : ℕ) → ℝ => (u, θ)))
  have hmul : Measurable (fun z : H → Circle => c * z) := measurable_const.mul measurable_id
  change Measure.map ((fun z => c * z) ∘
    (fun θ => H.restrict (polynomialPhasePath d β u θ))) _ = _
  have hr : Measurable (fun θ => H.restrict (polynomialPhasePath d β u θ)) :=
    (measurable_restrict H).comp h
  rw [← Measure.map_map hmul hr,
    polynomialWindow d β u H hd]
  exact (measurePreserving_mul_left (haarWindow H) c).map_eq

set_option maxHeartbeats 450000 in
theorem poweredWindow : WindowIndependenceSpec.poweredWindow := by
  intro χ w d β ρ H hd
  let Z := ResidueSpec.ProfiniteInt
  let A := Fin (d : ℕ) → ℝ
  let P := PhaseModelSpec.PhasePath
  let G : Measure P := ShiftLimits.ProcessSpec.iid ρ
  let pos : Measure ℝ := unitIntervalUniform
  let ang : Measure A := lowerAngleLaw d
  let poly : ℝ × A → ℝ × P := fun x => (x.1, polynomialPhasePath d β x.1 x.2)
  let out : Z × ((ℝ × P) × P) → Z × ℝ × (H → Circle) := fun x =>
    (x.1, x.2.1.1, H.restrict (poweredPhaseWord χ w x.1 x.2.1.2 x.2.2))
  have hpoly : Measurable poly := measurable_fst.prodMk (measurable_polynomialPhasePath d β)
  have hout : Measurable out :=
    (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
      ((measurable_restrict H).comp (measurable_snd.comp measurable_snd)))).comp
        (measurablePoweredPhaseSample χ w)
  change Measure.map _ (Measure.map _ (residueHaar.prod ((Measure.map poly (pos.prod ang)).prod G)))
    = _
  have hrestrict : Measurable (fun x : PhaseModelSpec.MarkedPhaseSample =>
      (x.1, x.2.1, H.restrict x.2.2)) :=
    measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
      ((measurable_restrict H).comp (measurable_snd.comp measurable_snd)))
  rw [Measure.map_map hrestrict (measurablePoweredPhaseSample χ w)]
  change Measure.map out (residueHaar.prod ((Measure.map poly (pos.prod ang)).prod G)) = _
  rw [← Measure.map_id (μ := G), Measure.map_prod_map _ _ hpoly measurable_id,
    ← Measure.map_id (μ := residueHaar), Measure.map_prod_map _ _
      measurable_id (hpoly.prodMap measurable_id)]
  rw [Measure.map_map hout (measurable_id.prodMap (hpoly.prodMap measurable_id))]
  let F := out ∘ Prod.map (id : Z → Z) (Prod.map poly (id : P → P))
  have hF : Measurable F := hout.comp (measurable_id.prodMap (hpoly.prodMap measurable_id))
  change Measure.map F (residueHaar.prod ((pos.prod ang).prod G)) = markedHaarWindow H
  ext s hs
  change Measure.map F _ s = (residueHaar.prod (pos.prod (haarWindow H))) s
  rw [Measure.map_apply hF hs, Measure.prod_apply (hF hs), Measure.prod_apply hs]
  apply lintegral_congr
  intro z
  have hz := measurable_prodMk_left (x := z) (hF hs)
  have hs' := measurable_prodMk_left (x := z) hs
  -- Integrate the angles with the residue, noise path and position held fixed.
  rw [Measure.prod_apply_symm hz, Measure.prod_apply hs']
  trans ∫⁻ g : P, (∫⁻ u : ℝ, (haarWindow H) ((fun a => (z, u, a)) ⁻¹' s) ∂pos) ∂G
  · apply lintegral_congr
    intro g
    have hg := measurable_prodMk_right (y := g) hz
    rw [Measure.prod_apply hg]
    apply lintegral_congr
    intro u
    let c : H → Circle := fun h => ResidueSpec.localFactorPath χ w z h * g h
    have he : Measurable (fun a : H → Circle => (z, u, a)) := by fun_prop
    have hsec := translatedPolynomialWindow d β u H hd c
    have hm : Measurable (fun θ => c * H.restrict (polynomialPhasePath d β u θ)) :=
      measurable_const.mul ((measurable_restrict H).comp
        ((measurable_polynomialPhasePath d β).comp (measurable_const.prodMk measurable_id)))
    rw [← hsec, Measure.map_apply hm (he hs)]
    apply congrArg ang
    ext θ
    change F (z, (u, θ), g) ∈ s ↔ (z, u, c * H.restrict (polynomialPhasePath d β u θ)) ∈ s
    have heq : F (z, (u, θ), g) = (z, u, c * H.restrict (polynomialPhasePath d β u θ)) := by
      refine Prod.ext rfl (Prod.ext rfl ?_)
      funext h
      change ResidueSpec.localFactorPath χ w z h * polynomialPhasePath d β u θ h * g h =
        (ResidueSpec.localFactorPath χ w z h * g h) * polynomialPhasePath d β u θ h
      ac_rfl
    rw [heq]
  · have hG : G Set.univ = 1 :=
      measure_univ (μ := (ShiftLimits.ProcessSpec.iid ρ : Measure P))
    rw [lintegral_const, hG, mul_one]
    rfl

open private uniformOn_fin_eq from MathGenome.Internal.ShiftLimits.ShiftLimits.Arithmetic.LiftProperties

private theorem rootKernel_at_power (r : Positive) (z : Circle) :
    ShiftLimits.rootKernel r (z ^ (r : ℕ)) =
      (ShiftLimits.uniformRoots r : Measure Circle).map (fun e => z * e) := by
  rw [ShiftLimits.rootKernel_uniform r _ z rfl]
  change _ = (Measure.map (ShiftLimits.rootOfUnity r)
    (uniformOn (Set.univ : Set (Fin (r : ℕ))))).map _
  have hm : Measurable (fun e : Circle => z * e) := measurable_const.mul measurable_id
  have hr : Measurable (ShiftLimits.rootOfUnity r) := Measurable.of_discrete
  rw [Measure.map_map hm hr, uniformOn_fin_eq, Measure.map_smul _ (hm.comp hr).aemeasurable,
    Measure.map_finset_sum (hm.comp hr).aemeasurable]
  simp only [Measure.map_dirac' (hm.comp hr), Function.comp_apply]

private def windowNoise (r : Positive) (H : Finset ℤ) : Measure (H → Circle) :=
  Measure.pi (fun _ : H => (ShiftLimits.uniformRoots r : Measure Circle))

private instance (r : Positive) (H : Finset ℤ) : IsProbabilityMeasure (windowNoise r H) := by
  unfold windowNoise
  infer_instance

private def windowRootKernel (r : Positive) (H : Finset ℤ) :
    Kernel (H → Circle) (H → Circle) :=
  (Kernel.id ×ₖ Kernel.const _ (windowNoise r H)).map
    (fun p h => ShiftLimits.rootSection r (p.1 h) * p.2 h)

private theorem windowRootKernel_apply (r : Positive) (H : Finset ℤ) (v : H → Circle) :
    windowRootKernel r H v = Measure.pi (fun h : H => ShiftLimits.rootKernel r (v h)) := by
  have hm : Measurable (fun p : (H → Circle) × (H → Circle) =>
      fun h => ShiftLimits.rootSection r (p.1 h) * p.2 h) :=
    Measurable.of_eval fun h =>
      ((ShiftLimits.measurable_rootSection r).comp ((measurable_pi_apply h).comp measurable_fst)).mul
        ((measurable_pi_apply h).comp measurable_snd)
  rw [windowRootKernel, Kernel.map_apply _ hm, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
    Measure.dirac_prod, Measure.map_map hm measurable_prodMk_left]
  simp only [ShiftLimits.rootKernel_apply, ShiftLimits.rotateLaw, ShiftLimits.ProcessSpec.rotateLaw,
    ProbabilityMeasure.toMeasure_map, windowNoise]
  exact Measure.pi_map_pi
    (f := fun h (e : Circle) => ShiftLimits.rootSection r (v h) * e)
    (fun _ => (measurable_const.mul measurable_id).aemeasurable)

private instance (r : Positive) (H : Finset ℤ) : IsMarkovKernel (windowRootKernel r H) :=
  ⟨fun v => by rw [windowRootKernel_apply]; infer_instance⟩

private theorem windowRootKernel_preserves (r : Positive) (H : Finset ℤ) :
    windowRootKernel r H ∘ₘ haarWindow H = haarWindow H := by
  let pow : (H → Circle) → (H → Circle) := fun v h => v h ^ (r : ℕ)
  have hp : Measurable pow := Measurable.of_eval fun h => (measurable_pi_apply h).pow_const _
  have hp₁ : MeasurePreserving (fun z : Circle => z ^ (r : ℕ)) haar haar := by
    let f : Circle →* Circle := powMonoidHom (r : ℕ)
    exact f.measurePreserving (continuous_id.pow _) (fun z =>
      ⟨ShiftLimits.rootSection r z, ShiftLimits.rootSection_pow r z⟩) rfl
  have heq : (haarWindow H).map pow = haarWindow H :=
    (measurePreserving_pi _ _ (fun _ : H => hp₁)).map_eq
  -- A Haar powered input can be generated by taking powers of Haar roots.
  conv_lhs => rw [← heq]
  rw [Measure.bind_map hp.aemeasurable (windowRootKernel r H).aemeasurable]
  ext s hs
  have hk : Measurable (fun v => windowRootKernel r H (pow v)) :=
    (windowRootKernel r H).measurable.comp hp
  rw [Measure.bind_apply hs hk.aemeasurable]
  have hm : Measurable (fun p : (H → Circle) × (H → Circle) => p.1 * p.2) :=
    measurable_fst.mul measurable_snd
  have hv (v : H → Circle) :
      windowRootKernel r H (pow v) = (windowNoise r H).map (fun e => v * e) := by
    rw [windowRootKernel_apply, windowNoise]
    change _ = Measure.map (fun (e : H → Circle) (h : H) => v h * e h) _
    rw [Measure.pi_map_pi (f := fun h (e : Circle) => v h * e)
      (fun _ => (measurable_const.mul measurable_id).aemeasurable)]
    congr 1
    funext h
    exact rootKernel_at_power r (v h)
  have hm' (v : H → Circle) : Measurable (fun e => v * e) :=
    measurable_const.mul measurable_id
  simp_rw [hv, Measure.map_apply (hm' _) hs]
  change (∫⁻ x, (windowNoise r H) (Prod.mk x ⁻¹' ((fun p : (H → Circle) × (H → Circle) =>
    p.1 * p.2) ⁻¹' s)) ∂haarWindow H) = _
  rw [← Measure.prod_apply (hm hs), Measure.prod_apply_symm (hm hs)]
  have hr (e : H → Circle) : (haarWindow H) ((fun v => v * e) ⁻¹' s) = (haarWindow H) s := by
    rw [← Measure.map_apply (measurable_mul_const e) hs,
      (measurePreserving_mul_right (haarWindow H) e).map_eq]
  change (∫⁻ e, (haarWindow H) ((fun v => v * e) ⁻¹' s) ∂windowNoise r H) = _
  simp_rw [hr]
  rw [lintegral_const, show windowNoise r H Set.univ = 1 from measure_univ, mul_one]

open private markedRootProduct measurableMarks measurableMarkReassoc from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PhaseModel

private def markedWindowMap (H : Finset ℤ) (x : PhaseModelSpec.MarkedPhaseSample) :
    ProfiniteInt × ℝ × (H → Circle) :=
  (x.1, x.2.1, H.restrict x.2.2)

private theorem measurable_markedWindowMap (H : Finset ℤ) : Measurable (markedWindowMap H) :=
  measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
    ((H.measurable_restrict).comp (measurable_snd.comp measurable_snd)))

private def markedWindowKernel (r : Positive) (H : Finset ℤ) :
    Kernel (ProfiniteInt × ℝ × (H → Circle)) (ProfiniteInt × ℝ × (H → Circle)) :=
  (Kernel.id ∥ₖ (Kernel.id ∥ₖ windowRootKernel r H))

private theorem markedWindowKernel_apply (r : Positive) (H : Finset ℤ)
    (x : ProfiniteInt × ℝ × (H → Circle)) :
    markedWindowKernel r H x =
      (Measure.dirac x.1).prod ((Measure.dirac x.2.1).prod (windowRootKernel r H x.2.2)) := by
  rw [markedWindowKernel, Kernel.parallelComp_apply, Kernel.parallelComp_apply, Kernel.id_apply,
    Kernel.id_apply]

private theorem restrict_lift (r : Positive) (H : Finset ℤ) (μ : ShiftSpec.MarkedLaw Circle) :
    (liftMarkedPhase r μ : Measure _).map (markedWindowMap H) =
      markedWindowKernel r H ∘ₘ ((μ : Measure _).map (markedWindowMap H)) := by
  let f : (ProfiniteInt × ℝ) × PhaseModelSpec.PhasePath → ProfiniteInt × ℝ × (H → Circle) :=
    fun x => (x.1.1, x.1.2, H.restrict x.2)
  have hf : Measurable f := (measurable_markedWindowMap H).comp measurableMarkReassoc
  change ((markedRootProduct r).map _ ∘ₘ (μ : Measure PhaseModelSpec.MarkedPhaseSample)).map _ = _
  rw [Measure.map_comp _ _ (measurable_markedWindowMap H),
    ← Kernel.map_comp_right _ measurableMarkReassoc (measurable_markedWindowMap H)]
  change (markedRootProduct r).map f ∘ₘ _ = _
  rw [← Measure.deterministic_comp_eq_map (measurable_markedWindowMap H), Measure.comp_assoc]
  congr 1
  ext x : 1
  rw [Kernel.comp_deterministic_eq_comap, Kernel.comap_apply, markedWindowKernel_apply,
    Kernel.map_apply _ hf, markedRootProduct, Kernel.prod_apply, Kernel.deterministic_apply,
    Kernel.comap_apply, Measure.dirac_prod, Measure.map_map hf measurable_prodMk_left]
  change (NoiseSpec.rootProcessKernel r x.2.2).map (fun z => (x.1, x.2.1, H.restrict z)) = _
  have hrest : (NoiseSpec.rootProcessKernel r x.2.2).map H.restrict =
      windowRootKernel r H (H.restrict x.2.2) := by
    rw [ShiftLimits.rootProcessKernel_eq_infinitePi, Measure.infinitePi_map_restrict,
      windowRootKernel_apply]
    rfl
  rw [Measure.dirac_prod, Measure.dirac_prod, Measure.map_map measurable_prodMk_left
    measurable_prodMk_left]
  change _ = Measure.map (Prod.mk x.1 ∘ Prod.mk x.2.1) (windowRootKernel r H (H.restrict x.2.2))
  have hmk : Measurable (Prod.mk x.1 ∘ (Prod.mk x.2.1 : (H → Circle) → _)) :=
    measurable_prodMk_left.comp measurable_prodMk_left
  rw [← hrest, Measure.map_map hmk H.measurable_restrict]
  rfl

private theorem markedWindowKernel_preserves (r : Positive) (H : Finset ℤ) :
    markedWindowKernel r H ∘ₘ markedHaarWindow H = markedHaarWindow H := by
  ext s hs
  change (markedHaarWindow H).bind (markedWindowKernel r H) s = markedHaarWindow H s
  rw [Measure.bind_apply hs (markedWindowKernel r H).aemeasurable]
  change (∫⁻ x, markedWindowKernel r H x s ∂(markedHaarWindow H)) = _
  rw [lintegral_prod _ ((markedWindowKernel r H).measurable_coe hs).aemeasurable,
    Measure.prod_apply hs]
  apply lintegral_congr
  intro z
  have hz := measurable_prodMk_left (x := z) hs
  have hk : Measurable (fun y : ℝ × (H → Circle) => markedWindowKernel r H (z, y) s) :=
    ((markedWindowKernel r H).measurable_coe hs).comp measurable_prodMk_left
  rw [lintegral_prod _ hk.aemeasurable, Measure.prod_apply hz]
  apply lintegral_congr
  intro u
  have hu := measurable_prodMk_left (x := u) hz
  simp_rw [markedWindowKernel_apply, Measure.dirac_prod, Measure.map_apply measurable_prodMk_left hs,
    Measure.map_apply measurable_prodMk_left hz]
  exact (Measure.bind_apply hu (windowRootKernel r H).aemeasurable).symm.trans
    (congrArg (fun m : Measure (H → Circle) => m _) (windowRootKernel_preserves r H))

theorem movingWindow : WindowIndependenceSpec.movingWindow := by
  intro r χ w d β ρ H hd
  change (liftMarkedPhase r (poweredPhaseMarkedLaw χ w (polynomialPhasePositionLaw d β) ρ) :
    Measure _).map (markedWindowMap H) = _
  rw [restrict_lift, show (_ : Measure _).map (markedWindowMap H) = markedHaarWindow H from
    poweredWindow χ w d β ρ H hd, markedWindowKernel_preserves]

theorem movingConvergence : WindowIndependenceSpec.movingConvergence := by
  intro r χ w d β ρ hd
  apply (FourierTests.processLaw_weakConverges_iff_moments _ _).mpr
  intro H a
  let f : (H → Circle) → ℂ := fun x => ∏ h : H, (x h : ℂ) ^ a h
  have hf : Continuous f := continuous_finsetProd _ fun h _ =>
    by
      simp only [← Circle.coe_zpow]
      exact continuous_subtype_val.comp ((continuous_apply h).zpow (a h))
  have htest (p : Path Circle) :
      ShiftLimits.MomentsSpec.circleMonomial H a p = f (H.restrict p) := by
    unfold ShiftLimits.MomentsSpec.circleMonomial f
    exact (Finset.prod_coe_sort H (fun h => (p h : ℂ) ^ a h)).symm
  have hm (m : PhaseModelData)
      (hw : (phaseModelMarkedLaw m : Measure _).map (markedWindowMap H) = markedHaarWindow H) :
      ShiftLimits.MomentsSpec.processMoment (phaseModelLaw m) H a =
        ∫ x, f x.2.2 ∂(markedHaarWindow H) := by
    have hp : Measurable (fun x : PhaseModelSpec.MarkedPhaseSample => x.2.2) :=
      measurable_snd.comp measurable_snd
    have ht : Continuous (ShiftLimits.MomentsSpec.circleMonomial H a) :=
      (FourierTestsSpec.cylinderMonomial H a).continuous
    have hft : Continuous (fun x : ProfiniteInt × ℝ × (H → Circle) => f x.2.2) :=
      hf.comp (continuous_snd.comp continuous_snd)
    unfold ShiftLimits.MomentsSpec.processMoment
    rw [show (phaseModelLaw m : Measure _) = Measure.map (fun x : PhaseModelSpec.MarkedPhaseSample =>
      x.2.2) (phaseModelMarkedLaw m : Measure _) from rfl,
      integral_map hp.aemeasurable ht.aestronglyMeasurable,
      ← hw, integral_map (measurable_markedWindowMap H).aemeasurable hft.aestronglyMeasurable]
    simp only [htest, markedWindowMap]
  have hhaar : (phaseModelMarkedLaw .haar : Measure _).map (markedWindowMap H) = markedHaarWindow H := by
    let g : ℝ × Path Circle → ℝ × (H → Circle) := Prod.map id H.restrict
    change Measure.map (Prod.map id g) (residueHaar.prod
      ((unitIntervalUniform : Measure ℝ).prod
        (ShiftLimits.ProcessSpec.iid ShiftLimits.ProcessSpec.circleHaar : Measure (Path Circle)))) = _
    rw [← Measure.map_prod_map _ _ measurable_id (measurable_id.prodMap H.measurable_restrict)]
    rw [← Measure.map_prod_map _ _ measurable_id H.measurable_restrict]
    simp only [Measure.map_id]
    change residueHaar.prod ((unitIntervalUniform : Measure ℝ).prod
      ((Measure.infinitePi (fun _ : ℤ => haar)).map H.restrict)) = _
    rw [Measure.infinitePi_map_restrict]
  -- Each fixed moment agrees exactly once the degree reaches its window size.
  rw [hm .haar hhaar]
  apply tendsto_const_nhds.congr'
  filter_upwards [hd.eventually_ge_atTop H.card] with j hj
  exact (hm _ (movingWindow (r j) (χ j) (w j) (d j) (β j) (ρ j) H hj)).symm

end
end ComplexShiftLimits.WindowIndependence
