import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.PeriodicEnergy
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.ZeroEndpoints
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.Equicoercive
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

noncomputable section
open MeasureTheory Set Filter
open scoped unitInterval ENNReal Topology
namespace FourVolumeAnalysis.AN17.PeriodicEnergy
open PrimitiveSpace IntervalH1 ZeroEndpoints
open private incl square from MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.ZeroEndpoints

def energy := Spec.energy
def harmonic := Spec.harmonic
def limit := Spec.limit
def clip := Spec.clip

theorem domain : Spec.domain := by
  intro u
  constructor
  · rintro ⟨v,h⟩
    obtain ⟨w,hw⟩ := fromVelocity v
    refine ⟨w,(matches_iff w).mpr ⟨v,hw⟩,?_⟩
    obtain ⟨f,hf,he,_⟩ := hw
    exact ⟨f,hf,h.trans (Eventually.of_forall fun t => (he t).symm)⟩
  · rintro ⟨w,hw,f,hf,he⟩
    obtain ⟨v,g,hg,hp,_⟩ := (matches_iff w).mp hw
    exact ⟨v,he.trans (Eventually.of_forall fun t =>
      (identification.2.2.1 w f g hf hg t.property).trans (hp t))⟩

theorem inclusion : QuasiMeasurePreserving ((↑) : I → ℝ) volume volume :=
  incl.quasiMeasurePreserving.mono (by rfl)
    (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)

theorem rescaling {ε : ℝ} (h : 0 < ε) :
    QuasiMeasurePreserving (fun x : I => x.val / ε) volume volume := by
  simpa only [Function.comp_def, smul_eq_mul, div_eq_mul_inv, mul_comm] using
    (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (inv_ne_zero h.ne')).comp inclusion

theorem clipping : Spec.clipping := by
  intro a α β ha
  obtain ⟨hm,hp,_,hb⟩ := ha
  have hab := hb.exists.choose_spec.1.trans hb.exists.choose_spec.2
  let b := Spec.clip α β a
  have he : b =ᵐ[volume] a := by
    filter_upwards [hb] with x hx
    simp [b,Spec.clip,min_eq_right hx.2,max_eq_right hx.1]
  refine ⟨hm.congr he.symm,fun x => ?_,fun x => ⟨le_max_left _ _,
    max_le hab (min_le_left _ _)⟩,he,?_,?_⟩
  · simp [Spec.clip,hp x]
  · apply integral_congr_ae
    filter_upwards [inclusion.ae_eq_comp he] with x hx
    exact congrArg Inv.inv hx
  · intro ε hε
    have hq : quadratic b ε = quadratic a ε := by
      funext v
      apply integral_congr_ae
      filter_upwards [(rescaling hε).ae_eq_comp he] with x hx
      exact congrArg (fun z : ℝ => z * (v.val x)^2) hx
    exact ⟨congrFun hq,congrArg extendEnergy hq⟩

theorem HasVelocity.unique {u : Velocity} {v w : X} (h : HasVelocity u v)
    (k : HasVelocity u w) : v = w := by
  apply primitive_injective
  funext t
  have hv := PrimitiveSpace.space.2.2.2 v
  have hw := PrimitiveSpace.space.2.2.2 w
  rcases (show (0 : I) ≤ t from t.property.1).eq_or_lt with ht|ht
  · rw [← ht,hv.2.1,hw.2.1]
  rcases (show t ≤ (1 : I) from t.property.2).eq_or_lt with ht'|ht'
  · rw [ht',hv.2.2,hw.2.2]
  by_contra hn
  have ho := isOpen_ne_fun (continuous_primitive v) (continuous_primitive w)
  obtain ⟨l,r,hlr,hs⟩ := (mem_nhds_iff_exists_Ioo_subset' ⟨0,ht⟩ ⟨1,ht'⟩).mp (ho.mem_nhds hn)
  have hz := measure_mono_null hs (ae_iff.mp (EventuallyEq.trans (EventuallyEq.symm h) k))
  rw [unitInterval.volume_Ioo] at hz
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr (show l.val < r.val from hlr.1.trans hlr.2))).ne' hz

theorem HasVelocity.eval {u : Velocity} {v : X} (h : HasVelocity u v) (G : X → ℝ) :
    extendEnergy G u = ENNReal.ofReal (G v) := by
  have e : ∃ w, HasVelocity u w := ⟨v,h⟩
  rw [extendEnergy,dite_eq_left e,h.unique e.choose_spec |>.symm]

theorem lower {a : ℝ → ℝ} {α β ε : ℝ} (ha : assumptions a α β) (he : 0 < ε)
    (v : X) : α * ‖v‖^2 ≤ quadratic a ε v := by
  have hi := (Lp.memLp v.val).integrable_sq
  have hb := (rescaling he).ae ha.2.2.2
  have hm := ha.1.comp_quasiMeasurePreserving (rescaling he)
  have hg : Integrable (fun x : I => a (x.val / ε) * (v.val x)^2) := by
    apply hi.bdd_mul (c := β) hm.aestronglyMeasurable
    filter_upwards [hb] with x hx
    rw [Function.comp_apply,Real.norm_eq_abs,abs_of_pos (ha.2.2.1.trans_le hx.1)]
    exact hx.2
  rw [show ‖v‖ = ‖v.val‖ from rfl,square v.val EventuallyEq.rfl, ← integral_const_mul]
  apply integral_mono_ae (hi.const_mul α) hg
  filter_upwards [hb] with x hx
  exact mul_le_mul_of_nonneg_right hx.1 (sq_nonneg _)

theorem sublevel {a : ℝ → ℝ} {α β ε t : ℝ} (ha : assumptions a α β) (he : 0 < ε)
    (u : Velocity) (hu : (energy a ε u : EReal) ≤ (t : EReal)) :
    ∃ v : X, HasVelocity u v ∧ ‖v‖ ≤ Real.sqrt (t / α) := by
  change (extendEnergy (quadratic a ε) u : EReal) ≤ (t : EReal) at hu
  by_cases h : ∃ v, HasVelocity u v
  · obtain ⟨v,hv⟩ := h
    rw [hv.eval,EReal.coe_ennreal_ofReal,EReal.coe_le_coe_iff] at hu
    refine ⟨v,hv,Real.le_sqrt_of_sq_le ?_⟩
    rw [le_div_iff₀ ha.2.2.1,mul_comm]
    exact (lower ha he v).trans (le_trans (le_max_left _ _) hu)
  · rw [extendEnergy,dite_eq_right h,EReal.coe_ennreal_top] at hu
    exact (not_le_of_gt (EReal.coe_lt_top t) hu).elim

def toL2 : C(I, ℝ) →L[ℝ] Velocity := ContinuousMap.toLp 2 volume ℝ

theorem HasVelocity.eq_toL2 {u : Velocity} {v : X} (h : HasVelocity u v) :
    u = toL2 (primitiveCLM v) :=
  Lp.ext (EventuallyEq.trans h (ContinuousMap.coeFn_toLp volume (primitiveCLM v)).symm)

open UniformSpace
/-- A separated sequence would contradict uniform subsequential compactness. -/
theorem compact_closure (S : Set Velocity) (R : ℝ)
    (hs : ∀ u ∈ S, ∃ v : X, HasVelocity u v ∧ ‖v‖ ≤ R) : IsCompact (closure S) := by
  suffices ht : TotallyBounded S from
    isCompact_iff_totallyBounded_isComplete.mpr ⟨ht.closure,isClosed_closure.isComplete⟩
  intro V hV
  by_contra h
  obtain ⟨u, hu, sep⟩ : ∃ u : ℕ → Velocity, (∀ n, u n ∈ S) ∧
      ∀ n m, m < n → u m ∉ ball (u n) V := by
    push Not at h
    simp only [not_subset, mem_iUnion₂, not_exists, exists_prop] at h
    simpa only [forall_and, forall_mem_image, not_and] using! seq_of_forall_finite_exists h
  choose v hv hR using fun n => hs (u n) (hu n)
  obtain ⟨g,φ,hφ,hg⟩ := PrimitiveSpace.compactness v R hR
  have hconv : Tendsto (fun n => primitiveCLM (v (φ n))) atTop (𝓝 g) :=
    ContinuousMap.tendsto_iff_tendstoUniformly.mpr hg
  have hlim : Tendsto (u ∘ φ) atTop (𝓝 (toL2 g)) :=
    ((toL2.continuous.tendsto g).comp hconv).congr'
      (Eventually.of_forall fun n => (hv (φ n)).eq_toL2.symm)
  obtain ⟨N,hN⟩ : ∃ N, ∀ p q, p ≥ N → q ≥ N → (u (φ p),u (φ q)) ∈ V :=
    hlim.cauchySeq.mem_entourage hV
  exact sep (φ (N+1)) (φ N) (hφ N.lt_succ_self) (hN (N+1) N N.le_succ le_rfl)

theorem coercivity (a : ℝ → ℝ) (α β : ℝ) (ha : assumptions a α β)
    (ε : ℕ → ℝ) (he : ∀ j, 0 < ε j) :
    Equicoercive (fun j => energy a (ε j)) := by
  intro t
  refine ⟨_,?_,subset_closure⟩
  apply compact_closure _ (Real.sqrt (t / α))
  intro u hu
  obtain ⟨j,hj⟩ := mem_iUnion.mp hu
  exact sublevel ha (he j) u hj

end FourVolumeAnalysis.AN17.PeriodicEnergy
