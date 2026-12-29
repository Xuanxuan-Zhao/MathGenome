import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.C06_02
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.Triple
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

noncomputable section
namespace FourVolumes.EQ01.C06_02
open MeasureTheory Triple Forms
open scoped InnerProductSpace
variable {𝕜 V H : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [CompleteSpace V] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  (i : HilbertTriple 𝕜 V H) (T : {t : ℝ // 0 < t})

open scoped ComplexConjugate
private def riesz (𝕜 V : Type*) [RCLike 𝕜] [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] [CompleteSpace V] : V ≃ₗᵢ[𝕜] Antidual 𝕜 V := by
  let L : V →ₗᵢ[𝕜] Antidual 𝕜 V :=
    { (innerSLFlip 𝕜 (E := V)).toLinearMap with
      norm_map' := by
        intro x
        change ‖innerSLFlip 𝕜 x‖ = ‖x‖
        refine le_antisymm ((innerSLFlip 𝕜 x).opNorm_le_bound (norm_nonneg _) fun y => ?_) ?_
        · rw [innerSLFlip_apply_apply, mul_comm]
          exact norm_inner_le_norm _ _
        rcases (norm_nonneg x).eq_or_lt' with h|h
        · simp [h]
        apply (mul_le_mul_iff_left₀ h).mp
        exact le_trans (by rw [innerSLFlip_apply_apply, ← sq, inner_self_eq_norm_sq_to_K,
          norm_pow, RCLike.norm_ofReal, abs_norm]) ((innerSLFlip 𝕜 x).le_opNorm x) }
  apply LinearIsometryEquiv.ofSurjective L
  intro f
  let g : StrongDual 𝕜 V :=
    { toFun := fun x => conj (f x)
      map_add' := by intros; simp
      map_smul' := by intros; simp
      cont := f.continuous.star }
  refine ⟨(InnerProductSpace.toDual 𝕜 V).symm g, ContinuousLinearMap.ext fun x => ?_⟩
  change ⟪x, (InnerProductSpace.toDual 𝕜 V).symm g⟫_𝕜 = f x
  rw [← inner_conj_symm, InnerProductSpace.toDual_symm_apply]
  exact star_star _

private abbrev antiIP (e : V ≃ₗᵢ[𝕜] Antidual 𝕜 V) : InnerProductSpace 𝕜 (Antidual 𝕜 V) where
  inner x y := ⟪e.symm x, e.symm y⟫_𝕜
  norm_sq_eq_re_inner x := by simp
  conj_inner_symm _ _ := inner_conj_symm _ _
  add_left _ _ _ := by simp [inner_add_left]
  smul_left _ _ _ := by simp [inner_smul_left]

private theorem pivot : Function.Injective (j i) ∧ DenseRange (j i) := by
  constructor
  · intro a b h
    have he : (fun x => ⟪x,a⟫_𝕜) = fun x => ⟪x,b⟫_𝕜 :=
      i.property.2.equalizer (by fun_prop) (by fun_prop)
        (funext fun x => DFunLike.congr_fun h x)
    exact (riesz 𝕜 H).injective (ContinuousLinearMap.ext (congrFun he))
  · have hd : DenseRange (ContinuousLinearMap.adjoint i.val) := by
      intro x
      change x ∈ (ContinuousLinearMap.adjoint i.val).range.topologicalClosure
      rw [← i.val.orthogonal_ker, LinearMap.ker_eq_bot.mpr i.property.1]
      simp
    have he : ⇑(j i) = (riesz 𝕜 V) ∘ (ContinuousLinearMap.adjoint i.val) := by
      funext h
      exact ContinuousLinearMap.ext fun v => (i.val.adjoint_inner_right v h).symm
    rw [he]
    exact (riesz 𝕜 V).surjective.denseRange.comp hd (riesz 𝕜 V).continuous

private instance finiteTime : IsFiniteMeasure (Time.timeMeasure T) := by
  unfold Time.timeMeasure Time.timeInterval
  infer_instance

private lemma localL2 {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (hf : MemLp f 2 (Time.timeMeasure T)) :
    LocallyIntegrableOn f (Time.timeInterval T) volume :=
  IntegrableOn.locallyIntegrableOn (hf.integrable (by norm_num))

private lemma testLp {η : ℝ → ℝ} (h : Time.IsTimeTest T η) :
    MemLp η 2 (Time.timeMeasure T) ∧ MemLp (deriv η) 2 (Time.timeMeasure T) :=
  ⟨h.1.continuous.memLp_of_hasCompactSupport h.2.1,
    (h.1.continuous_deriv (by simp)).memLp_of_hasCompactSupport h.2.1.deriv⟩

omit [CompleteSpace V] in
private lemma evalIntegral (v : V) {f : ℝ → Antidual 𝕜 V} {η : ℝ → ℝ}
    (hf : MemLp f 2 (Time.timeMeasure T)) (hη : MemLp η 2 (Time.timeMeasure T)) :
    (∫ t, η t • f t ∂Time.timeMeasure T) v =
      ∫ t, η t • f t v ∂Time.timeMeasure T := by
  let L : Antidual 𝕜 V →L[𝕜] 𝕜 := ContinuousLinearMap.apply' 𝕜 (starRingEnd 𝕜) v
  exact (L.integral_comp_comm (memLp_one_iff_integrable.mp (hη.smul hf))).symm

theorem fixedTests (x : ℝ → V) (d : ℝ → Antidual 𝕜 V)
    (hx : MemLp x 2 (Time.timeMeasure T)) (hd : MemLp d 2 (Time.timeMeasure T)) :
    HasEnergyDeriv i T x d ↔ ∀ (v : V) (η : ℝ → ℝ), Time.IsTimeTest T η →
      -(∫ t, deriv η t • paperInner 𝕜 (i.val (x t)) (i.val v) ∂Time.timeMeasure T) =
        ∫ t, η t • d t v ∂Time.timeMeasure T := by
  have hu := (J i).comp_memLp' hx
  constructor
  · intro h v η hη
    have he := DFunLike.congr_fun (h.2.2 η hη) v
    exact (congrArg Neg.neg (evalIntegral T v hu (testLp T hη).2)).symm.trans
      (he.trans (evalIntegral T v hd (testLp T hη).1))
  · intro h
    refine ⟨localL2 T hu, localL2 T hd, fun η hη => ContinuousLinearMap.ext fun v => ?_⟩
    exact (congrArg Neg.neg (evalIntegral T v hu (testLp T hη).2)).trans
      ((h v η hη).trans (evalIntegral T v hd (testLp T hη).1).symm)

private def moment {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (A : E →L[𝕜] Antidual 𝕜 V) {η : ℝ → ℝ} (hη : MemLp η 2 (Time.timeMeasure T)) :
    Lp E 2 (Time.timeMeasure T) →L[𝕜] Antidual 𝕜 V :=
  ((ContinuousLinearMap.id 𝕜 𝕜).smulRight A).lpPairing (Time.timeMeasure T) 2 2
    ((hη.ofReal (K := 𝕜)).toLp _)

omit [CompleteSpace V] in
private lemma moment_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (A : E →L[𝕜] Antidual 𝕜 V) {η : ℝ → ℝ} (hη : MemLp η 2 (Time.timeMeasure T))
    (x : Lp E 2 (Time.timeMeasure T)) :
    moment T A hη x = ∫ t, η t • A (x t) ∂Time.timeMeasure T := by
  unfold moment
  rw [ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [(hη.ofReal (K := 𝕜)).coeFn_toLp] with t ht
  rw [ht]
  exact (RCLike.real_smul_eq_coe_smul (K := 𝕜) (η t) (A (x t))).symm

private lemma testInt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : LocallyIntegrableOn f (Time.timeInterval T) volume)
    {η : ℝ → ℝ} (h : Time.IsTimeTest T η) :
    Integrable (fun t => η t • f t) volume := by
  refine (integrableOn_iff_integrable_of_support_subset (s := tsupport η) ?_).mp
    ((hf.integrableOn_compact_subset h.2.2 h.2.1).continuousOn_smul
      h.1.continuous.continuousOn h.2.1)
  intro t ht
  by_contra hn
  exact ht (by simp [image_eq_zero_of_notMem_tsupport hn])

theorem uniqueDeriv (x : ℝ → V) (d e : ℝ → Antidual 𝕜 V)
    (hd : HasEnergyDeriv i T x d) (he : HasEnergyDeriv i T x e) :
    d =ᵐ[Time.timeMeasure T] e := by
  have hopen : IsOpen (Time.timeInterval T) := isOpen_Ioo
  have hz : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Time.timeInterval T → (d - e) t = 0 := by
    apply hopen.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hd.2.1.sub he.2.1)
    intro η hη hc hs
    have h : Time.IsTimeTest T η := ⟨hη, hc, hs⟩
    simp only [Pi.sub_apply, smul_sub]
    rw [integral_sub (testInt T hd.2.1 h) (testInt T he.2.1 h), sub_eq_zero]
    have eqn := (hd.2.2 η h).symm.trans (he.2.2 η h)
    unfold Time.timeMeasure at eqn
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht => by
          simp [image_eq_zero_of_notMem_tsupport (mt (fun h => hs h) ht)]),
        setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht => by
          simp [image_eq_zero_of_notMem_tsupport (mt (fun h => hs h) ht)])] at eqn
    exact eqn
  exact (ae_restrict_iff' hopen.measurableSet).mpr
    (hz.mono fun t ht ht' => sub_eq_zero.mp (ht ht'))

theorem sobolev (x : Lp V 2 (Time.timeMeasure T)) :
    (∃ d : Lp (Antidual 𝕜 V) 2 (Time.timeMeasure T),
      WithLp.toLp 2 (x, d) ∈ energySpace i T) ↔
      Time.MemTimeH1 T (fun t => J i (x t)) := by
  constructor
  · rintro ⟨d, hd⟩
    exact ⟨(J i).comp_memLp x, d, Lp.memLp d, hd⟩
  · rintro ⟨_, d, hd, h⟩
    refine ⟨hd.toLp d, h.1, localL2 T (Lp.memLp _), fun η hη => (h.2.2 η hη).trans ?_⟩
    apply integral_congr_ae
    filter_upwards [hd.coeFn_toLp] with t ht
    exact congrArg (η t • ·) ht.symm

private def residual (η : {η // Time.IsTimeTest T η}) :
    EnergyPair 𝕜 V T →L[𝕜] Antidual 𝕜 V :=
  (moment T (J i) (testLp T η.property).2).comp (WithLp.fstL 2 𝕜 _ _) +
  (moment T (ContinuousLinearMap.id 𝕜 (Antidual 𝕜 V)) (testLp T η.property).1).comp
    (WithLp.sndL 2 𝕜 _ _)

def graph : Submodule 𝕜 (EnergyPair 𝕜 V T) := ⨅ η, (residual i T η).ker

theorem graph_eq : (graph i T : Set _) = energySpace i T := by
  ext p
  change p ∈ (⨅ η, (residual i T η).ker) ↔ HasEnergyDeriv i T p.ofLp.1 p.ofLp.2
  rw [Submodule.mem_iInf]
  have he (η : {η // Time.IsTimeTest T η}) :
      p ∈ (residual i T η).ker ↔
      -(∫ t, deriv η.val t • J i (p.ofLp.1 t) ∂Time.timeMeasure T) =
        ∫ t, η.val t • p.ofLp.2 t ∂Time.timeMeasure T := by
    change moment T (J i) (testLp T η.property).2 p.ofLp.1 +
      moment T (ContinuousLinearMap.id 𝕜 (Antidual 𝕜 V)) (testLp T η.property).1 p.ofLp.2 = 0 ↔ _
    rw [moment_apply, moment_apply]
    exact add_eq_zero_iff_neg_eq
  constructor
  · intro h
    exact ⟨localL2 T ((J i).comp_memLp p.ofLp.1), localL2 T (Lp.memLp p.ofLp.2),
      fun η hη => (he ⟨η,hη⟩).mp (h _)⟩
  · exact fun h η => (he η).mpr (h.2.2 η.val η.property)

theorem graph_closed : IsClosed (graph i T : Set (EnergyPair 𝕜 V T)) := by
  unfold graph
  rw [Submodule.coe_iInf]
  exact isClosed_iInter fun η => (residual i T η).isClosed_ker

theorem hilbertTriple : statement := by
  intro 𝕜 V H _ _ _ _ _ _ _ i T
  refine ⟨(pivot i).1, (j i).continuous, (pivot i).2, j_apply i, fixedTests i T,
    uniqueDeriv i T, sobolev i T, Eq.mp (congrArg IsClosed (graph_eq i T)) (graph_closed i T),
    ⟨graph i T, graph_eq i T, (graph_closed i T).completeSpace_coe, ?_⟩,
    fun p _ => WithLp.prod_norm_sq_eq_of_L2 p⟩
  let _ := antiIP (riesz 𝕜 V)
  exact ⟨inferInstance, rfl⟩

end FourVolumes.EQ01.C06_02
