import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.IntegerBVLimit
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C05_TOP_DEGREE
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.LocalBVCompact
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory TopologicalSpace Filter Set Topology
open scoped ENNReal ContDiff Distributions
namespace A056.IntegerBVLimit
open TopDegree Smoothing
open private A056.TopDegree.direction A056.TopDegree.negDiff from MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C05_TOP_DEGREE
open private A056.Smoothing.test_limit from MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.BVFromMeasure
open private A056.BV.exhaustion from MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.LocalBVCompact

variable {n : ℕ} {U V : Opens (E n)} {m : ℤ} {u : E n → ℝ}

private lemma testBound (S : ℕ → Current U m) (a : Covector n m)
    (hm : (⨆ j, currentMassOn (S j) V) < ⊤) :
    ∃ C : ℝ, ∀ j (f : 𝓓(U,ℝ)), tsupport f ⊆ (V : Set (E n)) →
      (∀ x, ‖f x‖ ≤ 1) → S j (test a f) ≤ C := by
  let r := ‖a‖ + 1
  have hr : 0 < r := by unfold r; positivity
  refine ⟨r * (⨆ j, currentMassOn (S j) V).toReal, fun j f hs hb => ?_⟩
  rw [← inv_mul_le_iff₀ hr, ← smul_eq_mul, ← map_smul]
  apply (ENNReal.ofReal_le_iff_le_toReal hm.ne).mp
  refine le_iSup_of_le j (le_iSup_of_le (r⁻¹ • test a f)
    (le_iSup_of_le ?_ (le_iSup_of_le ?_ le_rfl)))
  · apply Subset.trans _ hs
    apply closure_mono
    intro x hx e
    exact hx (show r⁻¹ • (f x • a) = 0 by rw [e,zero_smul,smul_zero])
  · intro x
    rw [comass_eq_norm]
    change ‖r⁻¹ • (f x • a)‖ ≤ 1
    rw [norm_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),
      inv_mul_le_iff₀ hr,mul_one]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hb x)).trans (le_add_of_nonneg_right zero_le_one)

private lemma transfer {W : Set (E n)} (hk : IsCompact (closure W))
    (hi : IntegrableOn u W) {g : E n → ℝ} (hg : Continuous g) {C : ℝ}
    (approx : ∀ ε : ℝ, 0 < ε → ∃ f : E n → ℝ, Continuous f ∧
      (∀ x, ‖g x - f x‖ ≤ ε) ∧ (∫ x in W, u x * f x) ≤ C) :
    (∫ x in W, u x * g x) ≤ C := by
  have int {f : E n → ℝ} (hf : Continuous f) : IntegrableOn (fun x => u x * f x) W := by
    obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn hf.continuousOn
    exact hi.mul_bdd hf.aestronglyMeasurable
      ((ae_restrict_of_ae_restrict_of_subset (subset_closure (s := W)))
        ((ae_restrict_mem isClosed_closure.measurableSet).mono fun x hx => hB x hx))
  refine le_of_forall_pos_le_add fun δ hd => ?_
  obtain ⟨ε,he,be⟩ := exists_pos_mul_lt hd (∫ x in W, ‖u x‖)
  obtain ⟨f,hf,b,h⟩ := approx ε he
  have bb : ‖(∫ x in W, u x * g x) - (∫ x in W, u x * f x)‖ ≤
      (∫ x in W, ‖u x‖) * ε := by
    rw [← integral_sub (int hg) (int hf),← integral_mul_const]
    refine norm_integral_le_of_norm_le (hi.norm.mul_const ε) (Eventually.of_forall fun x => ?_)
    rw [← mul_sub,norm_mul]
    exact mul_le_mul_of_nonneg_left (b x) (norm_nonneg _)
  exact sub_le_iff_le_add'.mp (((le_abs_self _).trans bb).trans be.le) |>.trans
    (add_le_add_left h _)

private lemma localize {f : E n → ℝ} (hs : tsupport f ⊆ (V : Set (E n)))
    (sub : (V : Set (E n)) ⊆ U) :
    (∫ x in (V : Set (E n)), u x * f x) = byFunction U u f := by
  unfold byFunction
  simp only [smul_eq_mul, mul_comm (f _) (u _)]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport (mt (@hs x) hx),mul_zero]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport (fun hh => hx (sub (hs hh))),mul_zero])]

private lemma massControl (S : ℕ → Current U n) (v : ℕ → E n → ℝ)
    (h : ∀ j, L1Loc U (v j) ∧ Integrates (S j) (v j))
    (hk : IsCompact (closure (V : Set (E n)))) (hs : closure (V : Set (E n)) ⊆ U)
    (hm : (⨆ j, currentMassOn (S j) V) < ⊤)
    {W : Set (E n)} (hw : IsOpen W) (kw : IsCompact (closure W))
    (sw : closure W ⊆ V) :
    ∃ C : ℝ, ∀ j, (∫ x in W, ‖v j x‖) ≤ C := by
  obtain ⟨D,od,kd,sd,cd⟩ := exists_open_between_and_isCompact_closure kw V.isOpen sw
  obtain ⟨η,he,be,se,oe⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤) od kw.isClosed kd
  have et : tsupport η = closure D := congrArg closure se
  have ke : HasCompactSupport η := show IsCompact (tsupport η) from et.symm ▸ cd
  have es : tsupport η ⊆ (V : Set (E n)) := et.symm ▸ sd
  have bη (x) : ‖η x‖ ≤ 1 := by
    obtain ⟨h1,h2⟩ := be (mem_range_self x)
    rwa [Real.norm_of_nonneg h1]
  obtain ⟨C,hC⟩ := testBound S (dx n) hm
  refine ⟨C,fun j => ?_⟩
  have sub : (V : Set (E n)) ⊆ U := subset_closure.trans hs
  have hi := (BV.cutoff U.isOpen (h j).1 he ke (es.trans sub)).1
  calc
    _ = ∫ x in W, ‖(η * v j) x‖ := setIntegral_congr_fun hw.measurableSet fun x hx => by
      rw [Pi.mul_apply,(oe x).mp (subset_closure hx),one_mul]
    _ ≤ ∫ x, ‖(η * v j) x‖ := setIntegral_le_integral hi.norm
      (Eventually.of_forall fun _ => norm_nonneg _)
    _ ≤ C := by
      apply BV.integral_norm_le_of_tests hi
      intro φ hp _ bp
      let g := η * φ
      have hg : ContDiff ℝ 1 g := (he.of_le (by simp)).mul hp
      have sg : tsupport g ⊆ (V : Set (E n)) := tsupport_mul_subset_left.trans es
      have bg (x) : ‖g x‖ ≤ 1 := by
        rw [show g x = η x * φ x from rfl,norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (bη x)).trans (bp x)
      change (∫ x, η x * v j x * φ x) ≤ C
      have eq : (fun x => η x * v j x * φ x) = fun x => v j x * g x :=
        funext fun x => by change η x * v j x * φ x = v j x * (η x * φ x); ring
      rw [eq,← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (V : Set (E n)))
        (fun x hx => by rw [image_eq_zero_of_notMem_tsupport (mt (@sg x) hx),mul_zero])]
      apply transfer hk (((h j).1 _ hk hs).mono_set subset_closure) hg.continuous
      intro ε hε
      obtain ⟨f,hf,kf,sf,bf,af⟩ := TestApproximation.continuousApprox V.isOpen g hg.continuous
        (ke.mul_right) sg ε hε
      let t : 𝓓(U,ℝ) := ⟨f,hf,kf,sf.trans sub⟩
      refine ⟨f,hf.continuous,fun x => by rw [← dist_eq_norm,dist_comm]; exact (af x).le,?_⟩
      rw [localize sf sub]
      exact (scalar (h j).2 t).symm.le.trans (hC j t sf (bf bg))

private abbrev axis (i : Fin n) : E n := EuclideanSpace.single i 1

private lemma derivativeControl (S : ℕ → Current U n) (v : ℕ → E n → ℝ)
    (h : ∀ j, L1Loc U (v j) ∧ Integrates (S j) (v j))
    (hk : IsCompact (closure (V : Set (E n)))) (hs : closure (V : Set (E n)) ⊆ U)
    (hm : (⨆ j, currentMassOn (currentBoundary (S j)) V) < ⊤) (i : Fin n) :
    ∃ C : ℝ, ∀ j (g : E n → ℝ), ContDiff ℝ 1 g → HasCompactSupport g →
      tsupport g ⊆ (V : Set (E n)) → (∀ x, ‖g x‖ ≤ 1) →
      (∫ x in (V : Set (E n)), v j x * fderiv ℝ g x (axis i)) ≤ C := by
  obtain ⟨a,ha⟩ := A056.TopDegree.direction U (-(axis i))
  obtain ⟨C,hC⟩ := testBound (fun j => currentBoundary (S j)) a hm
  refine ⟨C,fun j g hg kg sg bg => ?_⟩
  have sub : (V : Set (E n)) ⊆ U := subset_closure.trans hs
  apply transfer hk (((h j).1 _ hk hs).mono_set subset_closure)
    ((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  intro ε hε
  obtain ⟨f,hf,kf,sf,bf,af⟩ := TestApproximation.c1Approx V.isOpen g hg kg sg ε hε
  let t : 𝓓(U,ℝ) := ⟨f,hf,kf,sf.trans sub⟩
  let d := A056.TopDegree.negDiff (-(axis i)) t
  have ed (x) : d x = fderiv ℝ f x (axis i) := by
    change (-1 : ℝ) ^ [-(axis i)].length * diff [-(axis i)] f x = _
    simp [diff]
  refine ⟨d,d.continuous,fun x => ?_,?_⟩
  · rw [ed,← sub_apply]
    refine ((fderiv ℝ g x - fderiv ℝ f x).le_opNorm _).trans ?_
    rw [show ‖axis i‖ = 1 by simp [axis],mul_one,← dist_eq_norm,dist_comm]
    exact (af x).2.le
  · have sd : tsupport d ⊆ (V : Set (E n)) :=
      tsupport_mul_subset_right.trans ((diff_support [-(axis i)] f).trans sf)
    rw [localize sd sub,← scalar (h j).2,← ha]
    exact hC j t sf (bf bg)

theorem bounds : IntegerBVLimitSpec.bounds := by
  intro n U S v h hm W hw kw sw
  obtain ⟨Y,oy,ky,sy,cy⟩ := exists_open_between_and_isCompact_closure kw U.isOpen sw
  obtain ⟨A,hA⟩ := massControl S v h cy sy (hm ⟨Y,oy⟩ cy sy).1 hw kw ky
  choose B hB using derivativeControl S v h kw sw (hm ⟨W,hw⟩ kw sw).2
  refine ⟨max A (∑ i, B i),fun j => ⟨(hA j).trans (le_max_left _ _),?_⟩⟩
  refine iSup_le fun X => iSup_le fun hx => iSup_le fun bx =>
    ENNReal.ofReal_le_ofReal (le_trans ?_ (le_max_right _ _))
  let g := fun (i : Fin n) => (EuclideanSpace.proj i : E n →L[ℝ] ℝ) ∘ X
  have hg (i) : ContDiff ℝ 1 (g i) := (EuclideanSpace.proj i).contDiff.comp hx.1
  have sg (i) : tsupport (g i) ⊆ tsupport X := by
    apply closure_mono
    intro x h' e
    exact h' (by simp [g,e])
  have eq (x) : divergence X x = ∑ i, fderiv ℝ (g i) x (axis i) := by
    rw [divergence,LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin n) ℝ).toBasis,
      Matrix.trace]
    apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.diag_apply,LinearMap.toMatrix_apply,OrthonormalBasis.coe_toBasis,
      EuclideanSpace.basisFun_apply]
    unfold g
    rw [fderiv_comp x (EuclideanSpace.proj i).differentiableAt (hx.1.differentiable one_ne_zero x),
      ContinuousLinearMap.fderiv]
    rfl
  have int (i) : IntegrableOn (fun x => v j x * fderiv ℝ (g i) x (axis i)) W := by
    have hc : Continuous (fun x => fderiv ℝ (g i) x (axis i)) :=
      ((hg i).continuous_fderiv one_ne_zero).clm_apply continuous_const
    obtain ⟨M,hM⟩ := kw.exists_bound_of_continuousOn hc.continuousOn
    refine IntegrableOn.mono_set ?_ (subset_closure (s := W))
    exact ((h j).1 _ kw sw).mul_bdd hc.aestronglyMeasurable
      ((ae_restrict_mem isClosed_closure.measurableSet).mono fun x hx' => hM x hx')
  simp_rw [eq,Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => int i)]
  exact Finset.sum_le_sum fun i _ => hB i j (g i) (hg i)
    (hx.2.1.of_isClosed_subset (isClosed_tsupport _) (sg i)) ((sg i).trans hx.2.2)
    (fun x => (PiLp.norm_apply_le (X x) i).trans (bx x))

private lemma integerClosed {Ω : Set (E n)} (ho : IsOpen Ω)
    {v : ℕ → E n → ℝ} (h : TendstoL1Loc Ω v u)
    (hv : ∀ j, ∀ᵐ x ∂volume.restrict Ω, ∃ z : ℤ, v j x = (z : ℝ)) :
    ∀ᵐ x ∂volume.restrict Ω, ∃ z : ℤ, u x = (z : ℝ) := by
  obtain ⟨K,_,hk,he,_⟩ := A056.BV.exhaustion ho
  have sub (i) : K i ⊆ Ω := he ▸ subset_iUnion K i
  rw [← he,ae_restrict_iUnion_iff]
  intro i
  have iv (j) : IntegrableOn (v j) (K i) := h.1 j _ (hk i) (sub i)
  have iu : IntegrableOn u (K i) := h.2.1 _ (hk i) (sub i)
  let F := fun j => (iv j).toL1 (v j)
  let a := iu.toL1 u
  have t : Tendsto F atTop (𝓝 a) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine (h.2.2 _ (hk i) (sub i)).congr' (Eventually.of_forall fun j => ?_)
    refine Eq.trans ?_ (L1.norm_eq_integral_norm (F j - a)).symm
    exact integral_congr_ae (((Lp.coeFn_sub (F j) a).trans
      ((iv j).coeFn_toL1.sub iu.coeFn_toL1)).symm.mono fun _ e => congrArg norm e)
  obtain ⟨φ,_,hφ⟩ := (tendstoInMeasure_of_tendsto_Lp t).exists_seq_tendsto_ae
  filter_upwards [hφ,ae_restrict_of_ae_restrict_of_subset (sub i) (ae_all_iff.mpr hv),
    iu.coeFn_toL1,ae_all_iff.mpr (show ∀ j, ∀ᵐ x ∂volume.restrict (K i), F j x = v j x from
      fun j => (iv j).coeFn_toL1)] with x hx bx ex fx
  have mem : a x ∈ range ((↑) : ℤ → ℝ) := by
    apply Int.isClosedEmbedding_coe_real.isClosed_range.mem_of_tendsto hx
    refine Eventually.of_forall fun j => ?_
    obtain ⟨z,hz⟩ := bx (φ j)
    exact ⟨z,hz.symm.trans (fx _).symm⟩
  obtain ⟨z,hz⟩ := mem
  exact ⟨z,ex.symm.trans hz.symm⟩

theorem limit : IntegerBVLimitSpec.limit := by
  intro n U S T ht hv hm
  choose v hl hr hz using hv
  have b := bounds S v (fun j => ⟨hl j,hr j⟩) hm
  obtain ⟨φ,u,hφ,hu⟩ := BV.compactness U.isOpen v hl b
  refine ⟨u,⟨hu.2.1,?_⟩,?_,integerClosed U.isOpen hu (fun j => hz (φ j))⟩
  · intro W hw kw sw
    obtain ⟨C,hC⟩ := b W hw kw sw
    apply (BV.lsc hu (subset_closure.trans sw)).trans_lt
    refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := C))
    exact liminf_le_of_le (h := fun _ hb => by
      obtain ⟨j,hj⟩ := hb.exists
      exact hj.trans (hC (φ j)).2)
  · intro α
    let f : 𝓓(U,ℝ) := TestFunction.postcompCLM (standardOrientation n) α
    have eq : test (dx n) f = α := TestFunction.ext fun x => expand (α x)
    change T α = byFunction U u f
    refine tendsto_nhds_unique ((ht α).comp hφ.tendsto_atTop) ?_
    apply (A056.Smoothing.test_limit hu f f.continuous f.hasCompactSupport f.tsupport_subset).congr'
    refine Eventually.of_forall fun j => ?_
    exact (scalar (hr (φ j)) f).symm.trans (congrArg (S (φ j)) eq)

end A056.IntegerBVLimit
