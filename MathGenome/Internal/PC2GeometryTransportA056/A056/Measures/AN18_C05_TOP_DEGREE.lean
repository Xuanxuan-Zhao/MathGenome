import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C05_CURRENTS
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.BVFromMeasure
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.CurrentData
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.AN18_C05_TOP_DEGREE
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory TopologicalSpace Filter Set
open scoped ENNReal ContDiff Distributions CompactlySupported Topology
namespace A056.TopDegree
open Smoothing
variable {n : ℕ} {U : Opens (E n)} {m : ℤ}

def dx (n : ℕ) : Covector n n :=
  (forgetContinuityEquiv n n).symm (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det

lemma dx_eval : standardOrientation n (dx n) = 1 := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  change (forgetContinuityEquiv n n ((forgetContinuityEquiv n n).symm b.det)) b = 1
  rw [LinearEquiv.apply_symm_apply, Module.Basis.det_self]

lemma expand (a : Covector n n) : standardOrientation n a • dx n = a := by
  apply (forgetContinuityEquiv n n).injective
  erw [map_smul, dx, LinearEquiv.apply_symm_apply]
  exact (AlternatingMap.eq_smul_basis_det (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    a.toAlternatingMap).symm

def test (a : Covector n m) (f : 𝓓(U,ℝ)) : TestForm U m :=
  TestFunction.postcompCLM ((ContinuousLinearMap.id ℝ ℝ).smulRight a) f

lemma test_apply (a : Covector n m) (f : 𝓓(U,ℝ)) (x : E n) :
    test a f x = f x • a := rfl

lemma scalar {T : Current U n} {u} (h : Integrates T u) (f : 𝓓(U,ℝ)) :
    T (test (dx n) f) = byFunction U u f := by
  rw [h]
  simp only [test_apply, map_smul, dx_eval, smul_eq_mul, mul_one, byFunction]

private lemma loc {u : E n → ℝ} (h : L1Loc U u) : LocallyIntegrableOn u U volume :=
  (locallyIntegrableOn_iff U.isOpen.isLocallyClosed).mpr fun K hs hk => h K hk hs

private lemma prodInt {u : E n → ℝ} (h : L1Loc U u) (f : 𝓓(U,ℝ)) :
    Integrable (fun x => f x * u x) volume := by
  obtain ⟨C,hC⟩ := f.hasCompactSupport.exists_bound_of_continuous f.continuous
  apply (integrableOn_iff_integrable_of_support_subset (s := tsupport f) ?_).mp
  · exact (h _ f.hasCompactSupport f.tsupport_subset).bdd_mul
      f.continuous.aestronglyMeasurable (Eventually.of_forall hC)
  · intro x hx
    exact subset_tsupport _ (left_ne_zero_of_mul hx)

private lemma whole (f : 𝓓(U,ℝ)) (u : E n → ℝ) :
    byFunction U u f = ∫ x, f x * u x := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  rw [image_eq_zero_of_notMem_tsupport (fun h => hx (f.tsupport_subset h)), zero_smul]

private lemma intSum (z : ℕ → ℤ) (h : Summable (fun j => |(z j : ℝ)|)) :
    ∃ a : ℤ, ∑' j, (z j : ℝ) = (a : ℝ) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h.tendsto_atTop_zero.eventually (gt_mem_nhds zero_lt_one))
  refine ⟨∑ j ∈ Finset.range N, z j, ?_⟩
  rw [Int.cast_sum]
  apply tsum_eq_sum
  intro j hj
  have hl := hN j (le_of_not_gt (mt Finset.mem_range.mpr hj))
  by_contra hn
  have hz : z j ≠ 0 := by exact_mod_cast hn
  exact hl.not_ge (by exact_mod_cast Int.one_le_abs hz)

theorem integer : Spec.integer := by
  intro n U T u hu ht w hw
  let g := fun j x => (w j x : ℝ)
  let v := fun x => ∑' j, g j x
  have mass (K : Set (E n)) (hk : IsCompact K) (hs : K ⊆ U) :
      (∫⁻ x in K, ∑' j, ‖g j x‖ₑ) < ⊤ := by
    rw [lintegral_tsum (fun j => ((hw.1 j).mono_measure (Measure.restrict_mono_set _ hs)).enorm)]
    exact hw.2.1 K hk hs
  have hv : L1Loc U v := by
    intro K hk hs
    refine ⟨AEStronglyMeasurable.tsum (fun j => (hw.1 j).mono_measure
      (Measure.restrict_mono_set _ hs)), ?_⟩
    exact lt_of_le_of_lt (lintegral_mono fun x => enorm_tsum_le_tsum_enorm) (mass K hk hs)
  have ha : ∀ᵐ x ∂volume.restrict (U : Set (E n)), Summable (fun j => |g j x|) := by
    have := U.isOpen.locallyCompactSpace
    have hσ : IsSigmaCompact (U : Set (E n)) := by
      simpa using (isSigmaCompact_univ (X := ↥U)).image continuous_subtype_val
    obtain ⟨K,hk,hcov⟩ := hσ
    rw [← hcov, ae_restrict_iUnion_iff]
    intro i
    have hs : K i ⊆ U := hcov ▸ Set.subset_iUnion K i
    have hm : ∀ j, AEMeasurable (fun x => ‖g j x‖ₑ) (volume.restrict (K i)) :=
      fun j => ((hw.1 j).mono_measure (Measure.restrict_mono_set _ hs)).enorm
    filter_upwards [ae_lt_top' (AEMeasurable.tsum hm) (mass _ (hk i) hs).ne] with x hx
    simpa only [Real.norm_eq_abs] using
      (tsum_enorm_ne_top_iff_summable_norm (f := fun j => g j x)).mp hx.ne
  have he : ∀ᵐ x ∂volume, x ∈ U → (u - v) x = 0 := by
    apply U.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero ((loc hu).sub (loc hv))
    intro φ hd hc hs
    let f : 𝓓(U,ℝ) := ⟨φ,hd,hc,hs⟩
    change ∫ x, f x * (u x - v x) = 0
    simp_rw [mul_sub]
    rw [integral_sub (prodInt hu f) (prodInt hv f), sub_eq_zero, ← whole f u,
      ← scalar ht, hw.2.2]
    simp only [test_apply, map_smul, dx_eval, smul_eq_mul, mul_one]
    obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous hd.continuous
    have eq (j : ℕ) : (∫ x in (U : Set (E n)), f x * g j x) =
        ∫ x in tsupport φ, f x * g j x := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport (fun h => hx (f.tsupport_subset h)),zero_mul]),
        setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
          change φ x * _ = 0
          rw [image_eq_zero_of_notMem_tsupport hx,zero_mul])]
    change (∑' j, ∫ x in (U : Set (E n)), f x * g j x) = _
    simp_rw [eq]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := tsupport φ)
      (f := fun x => f x * v x) (fun x hx => by
        change φ x * _ = 0
        rw [image_eq_zero_of_notMem_tsupport hx,zero_mul])]
    simp_rw [v, ← tsum_mul_left]
    symm
    apply integral_tsum (fun j => f.continuous.aestronglyMeasurable.mul
      ((hw.1 j).mono_measure (Measure.restrict_mono_set _ hs)))
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (show ‖C‖ₑ ≠ ⊤ from enorm_ne_top) (hw.2.1 _ hc hs).ne) ?_
    rw [← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro j
    rw [← lintegral_const_mul' _ _ (show ‖C‖ₑ ≠ ⊤ from enorm_ne_top)]
    apply lintegral_mono
    intro x
    change ‖φ x * g j x‖ₑ ≤ ‖C‖ₑ * ‖g j x‖ₑ
    rw [enorm_mul]
    exact mul_le_mul_left (by simpa [Real.enorm_eq_ofReal_abs] using
      ENNReal.ofReal_le_ofReal ((hC x).trans (le_abs_self C))) _
  filter_upwards [ha, ae_restrict_of_ae he, ae_restrict_mem U.isOpen.measurableSet] with x hx h hxU
  have e : u x = v x := sub_eq_zero.mp (h hxU)
  exact ⟨hx,e,e ▸ intSum (fun j => w j x) hx⟩

private def negDiff (v : E n) (f : 𝓓(U,ℝ)) : 𝓓(U,ℝ) :=
  ⟨fun y => (-1 : ℝ) ^ [v].length * diff [v] f y,
    contDiff_const.mul (diff_smooth _ f.contDiff),
    f.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _)
      (tsupport_mul_subset_right.trans (diff_support _ _)),
    tsupport_mul_subset_right.trans ((diff_support _ _).trans f.tsupport_subset)⟩

private lemma shiftDegree (U : Opens (E n)) (m : ℤ) (b : Covector n m) :
    ∃ a : Covector n (m+1-1), ∀ f : 𝓓(U,ℝ),
      boundaryD U (m+1) (test a f) = formD U m (test b f) := by
  unfold boundaryD
  suffices ∀ r : ℤ, ∀ h : r+1 = m+1, ∃ a : Covector n r, ∀ f : 𝓓(U,ℝ),
      (Eq.mp (congrArg (fun t => TestForm U r →L[ℝ] TestForm U t) h) (formD U r))
        (test a f) = formD U m (test b f) from this _ (sub_add_cancel _ _)
  intro r h
  have e : r = m := by omega
  subst r
  exact ⟨b,fun _ => rfl⟩

private lemma direction (U : Opens (E n)) (v : E n) :
    ∃ a : Covector n ((n : ℤ)-1), ∀ f : 𝓓(U,ℝ),
      boundaryD U n (test a f) = test (dx n) (negDiff v f) := by
  cases n with
  | zero =>
    refine ⟨0, fun f => ?_⟩
    have hv : v = 0 := Subsingleton.elim _ _
    have hz : test (0 : Covector 0 ((0:ℤ)-1)) f = 0 := by
      ext x
      simp [test_apply]
    rw [hz,map_zero]
    apply TestFunction.ext
    intro x
    rw [test_apply]
    change 0 = ((-1 : ℝ) ^ [v].length * fderiv ℝ (⇑f) x v) • _
    simp [hv]
  | succ k =>
    let d : Covector (k+1) (↑k+1) := dx (k+1)
    let b : Covector (k+1) k := d.curryLeft (-v)
    obtain ⟨a,ha⟩ := shiftDegree U k b
    refine ⟨a, fun f => ?_⟩
    erw [ha f]
    apply TestFunction.ext
    intro x
    erw [formD_apply (k := k), test_apply]
    have hf := f.contDiff.differentiable (by simp) x
    have he : ⇑(test b f) = fun y => d.curryLeft (f y • (-v)) := by
      funext y
      rw [test_apply,map_smul]; rfl
    rw [he]
    erw [contraction_divergence (k := k) d (hf.smul_const (-v)), fderiv_smul_const hf]
    congr 1
    let e := (EuclideanSpace.basisFun (Fin (k+1)) ℝ).toBasis
    have eq := congrArg (fderiv ℝ (⇑f) x) (e.sum_repr (-v))
    rw [map_sum] at eq
    simp only [map_smul,smul_eq_mul] at eq
    change (∑ i, (fderiv ℝ (⇑f) x (e i)) * (-v) i) =
      (-1 : ℝ) ^ 1 * fderiv ℝ (⇑f) x v
    rw [pow_one, neg_one_mul, ← map_neg, ← eq]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _

open private ev coordPair from MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.RadonRepresentation
open private compactPre from MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.CurrentMeasure

private lemma component (T : Current U m) (h : HasLocallyFiniteMass T) (a : Covector n m) :
    ∃ μ : LocalVectorMeasure (U : Set (E n)) ℝ, ∀ f : 𝓓(U,ℝ),
      byVector μ f = T (test a f) := by
  obtain ⟨ν,⟨hr,τ,hm,hu,hp,he⟩,_⟩ := (Currents.representation T h).1
  have := hr.2.1
  have := U.isOpen.locallyCompactSpace
  let μ : LocalVectorMeasure (U : Set (E n)) ℝ :=
    ⟨fun W => ν.coordinate W (ev a),fun W => LocalSigned.finite _,ν.coordinate_restrict (ev a)⟩
  refine ⟨μ,fun f => ?_⟩
  let g : C_c(↥U,ℝ) :=
    ⟨⟨_,f.continuous.comp (continuous_subtype_val (p := (· ∈ (U : Set (E n)))))⟩,
      (compactPre f.hasCompactSupport f.tsupport_subset).of_isClosed_subset
        (isClosed_tsupport _) (tsupport_comp_subset_preimage f continuous_subtype_val)⟩
  obtain ⟨s,ho,hs,hc⟩ := exists_isOpen_superset_and_isCompact_closure g.hasCompactSupport.isCompact
  let W : RCOpen ↥U := ⟨s,ho,hc⟩
  have hn : ∀ᵐ x ∂ν.variation, ‖τ x‖ = 1 := by simpa only [massNorm_eq_norm] using! hu
  rw [(vectorSmooth _ μ U.isOpen).1 _ f.continuous W hs, he]
  exact coordPair ν hm hn hp a W g hs

theorem constancy : Spec.constancy := by
  intro n U T u hu ht hc hz
  apply constantFunction _ _ U.isOpen hc (loc hu)
  intro v φ hd hk hs
  let f : 𝓓(U,ℝ) := ⟨φ,hd,hk,hs⟩
  obtain ⟨a,ha⟩ := direction U v
  change 0 = byFunction U u (negDiff v f)
  rw [← scalar ht, ← ha]
  change 0 = currentBoundary T (test a f)
  rw [hz]
  rfl

theorem density : Spec.density := by
  intro n U T h
  obtain ⟨μ,hμ⟩ := component T h.1 (dx n)
  have grad (i : Fin n) : ∃ D : LocalVectorMeasure (U : Set (E n)) ℝ,
      weak U [EuclideanSpace.single i 1] (byVector μ) (byVector D) := by
    let v : E n := EuclideanSpace.single i 1
    obtain ⟨a,ha⟩ := direction U v
    obtain ⟨D,hD⟩ := component (currentBoundary T) h.2 a
    refine ⟨D,?_⟩
    intro φ hd hk hs
    let f : 𝓓(U,ℝ) := ⟨φ,hd,hk,hs⟩
    change byVector D f = byVector μ (negDiff v f)
    rw [hD,hμ,← ha]
    rfl
  choose D hD using grad
  obtain ⟨u,hu,he,_⟩ := bvFromMeasure U.isOpen μ D hD
  refine ⟨u,hu,fun α => ?_⟩
  let f : 𝓓(U,ℝ) := TestFunction.postcompCLM (standardOrientation n) α
  have eq : test (dx n) f = α := TestFunction.ext fun x => expand (α x)
  exact (congrArg T eq.symm).trans ((hμ f).symm.trans
    (he f f.continuous f.hasCompactSupport f.tsupport_subset))

end A056.TopDegree
