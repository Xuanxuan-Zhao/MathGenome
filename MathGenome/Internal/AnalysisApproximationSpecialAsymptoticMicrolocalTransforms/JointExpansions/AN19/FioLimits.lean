import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PhaseShells
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C05_01
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.FioLimits
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.KernelPairing

noncomputable section
open TopologicalSpace Filter Topology MeasureTheory
namespace JointExpansions.AN19.FioLimits
open KernelPairing
variable {n m l N M : ℕ} {U : Opens (E n)} {V : Opens (E m)} {W : Opens (E l)}
set_option maxHeartbeats 800000

def kernelForm (K : RectangleTest U V →L[ℂ] ℂ) : Form U V where
  toFun v :=
    { toFun := fun u => K (productTest v u)
      map_add' := by
        intro u w
        rw [← map_add]
        apply congrArg K
        exact TestFunction.ext fun z => mul_add (v z.1) (u z.2) (w z.2)
      map_smul' := by
        intro c u
        rw [RingHom.id_apply, ← map_smul]
        apply congrArg K
        exact TestFunction.ext fun z => mul_smul_comm c (v z.1) (u z.2) }
  map_add' := by
    intro v w
    apply LinearMap.ext
    intro u
    change K (productTest (v+w) u) = K (productTest v u) + K (productTest w u)
    rw [← map_add]
    apply congrArg K
    exact TestFunction.ext fun z => add_mul (v z.1) (w z.1) (u z.2)
  map_smul' := by
    intro c v
    apply LinearMap.ext
    intro u
    change K (productTest (c • v) u) = c • K (productTest v u)
    rw [← map_smul]
    apply congrArg K
    exact TestFunction.ext fun z => smul_mul_assoc c (v z.1) (u z.2)

lemma kernelSeparate (K : RectangleTest U V →L[ℂ] ℂ) : Separate (kernelForm K) :=
  (rectangleForms n m U V _).mpr ⟨K,fun _ _ => rfl,fun L h =>
    rectangle_ext L K fun v u => (h v u).symm⟩

lemma jointJets {T : Op U V} {S : ℝ → Op U V} {A : Op V W} {F : ℝ → Op V W}
    (h : SmoothLimit T S) (g : SmoothLimit A F) (u : TestSpace W) (j : ℕ)
    (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ r : ℝ × ℝ in (𝓝[>] 0) ×ˢ (𝓝[>] 0),
      Jets j δ (S r.1 (F r.2 u) - T (A u)) := by
  obtain ⟨k,C,hC,hb⟩ := h.bound j
  have ha := h.limit (A u) j (δ / 2) (by positivity)
  have hf := g.limit u k (δ / 2 / C) (by positivity)
  have hr : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε ≤ 1 :=
    Eventually.and self_mem_nhdsWithin ((ge_mem_nhds zero_lt_one : Set.Iic (1 : ℝ) ∈ 𝓝 0) |> mem_nhdsWithin_of_mem_nhds)
  filter_upwards [tendsto_fst.eventually (hr.and ha), tendsto_snd.eventually hf]
    with r h₁ h₂
  have he := hb _ _ (by positivity) h₂ _ h₁.1.1 h₁.1.2
  rw [map_sub, mul_div_cancel₀ _ hC.ne'] at he
  rw [show S r.1 (F r.2 u) - T (A u) =
    (S r.1 (F r.2 u) - S r.1 (A u)) + (S r.1 (A u) - T (A u)) by abel]
  intro i hi x
  have add (v w : TestSpace U) :
      ‖iteratedFDeriv ℝ i (⇑(v+w)) x‖ ≤
        ‖iteratedFDeriv ℝ i (⇑v) x‖ + ‖iteratedFDeriv ℝ i (⇑w) x‖ := by
    change ‖iteratedFDeriv ℝ i (⇑v + ⇑w) x‖ ≤ _
    rw [iteratedFDeriv_add (v.contDiff.of_le (by simp)) (w.contDiff.of_le (by simp))]
    exact norm_add_le _ _
  exact (add _ _).trans ((add_le_add (he i hi x) (h₁.2 i hi x)).trans (by linarith))

lemma pair_limit {ι : Type} {p : Filter ι} (v : TestSpace U)
    (f : ι → TestSpace U) (w : TestSpace U)
    (h : ∀ δ : ℝ, 0 < δ → ∀ᶠ r in p, Jets 0 δ (f r - w)) :
    Tendsto (fun r => pair v (f r)) p (𝓝 (pair v w)) := by
  have hv : Integrable (fun x => ‖v x‖) :=
    (v.contDiff.continuous.integrable_of_hasCompactSupport v.hasCompactSupport).norm
  have hint (u : TestSpace U) : Integrable (fun x => v x * u x) :=
    (v.contDiff.continuous.mul u.contDiff.continuous).integrable_of_hasCompactSupport
      v.hasCompactSupport.mul_right
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let b := ∫ x, ‖v x‖
  have hb : 0 ≤ b := integral_nonneg fun x => norm_nonneg _
  let δ := ε / (b + 1)
  have hd : 0 < δ := by unfold δ; positivity
  filter_upwards [h δ hd] with r hr
  rw [dist_eq_norm, pair, pair, ← integral_sub (hint _) (hint _)]
  apply lt_of_le_of_lt (b := ∫ x, ‖v x‖ * δ)
  · apply norm_integral_le_of_norm_le (hv.mul_const δ)
    filter_upwards with x
    rw [← mul_sub, norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have e := hr 0 le_rfl x
    rw [norm_iteratedFDeriv_zero] at e
    exact e
  rw [integral_mul_const]
  change b * δ < ε
  have eq : (b+1)*δ = ε := mul_div_cancel₀ _ (by positivity)
  nlinarith

theorem composite : CompositeSpec := by
  intro n m l N M U V W P Q χ ψ T R S D A B F G h g
  let H : Form U W := (kernelForm P.K).flip.comp A |>.flip
  have sep : Separate H := by
    refine ⟨fun u => (kernelSeparate P.K).1 (A u), fun v => ?_⟩
    have eq : ⇑(H v) = ⇑(kernelForm Q.K (R v)) := by
      funext u
      change phaseAction P.K (A u) v = phaseAction Q.K u (R v)
      rw [← h.transpose, ← g.action]
    rw [eq]
    exact (kernelSeparate Q.K).2 _
  obtain ⟨K,hK,_⟩ := (rectangleForms n l U W H).mp sep
  refine ⟨K,fun v u => ⟨(hK v u).symm,?_⟩,fun L hL =>
    rectangle_ext L K fun v u => (hL v u).1.trans (hK v u)⟩
  have e : K (productTest v u) = pair v (T (A u)) :=
    (hK v u).symm.trans (h.action v (A u)).symm
  rw [e]
  exact pair_limit v (fun r : ℝ × ℝ => S r.1 (F r.2 u)) _ (jointJets h.forward g.forward u 0)

open scoped ContDiff
open private smoothIntegral from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C05_01

variable (P : Patch U V N) {χ : E N → ℂ}

lemma cut_support {X : Set (E n)} {Y : Set (E m)} (hx : IsCompact X) (hy : IsCompact Y)
    (hs : tsupport P.a ⊆ (X ×ˢ Y) ×ˢ Set.univ) (χ : E N → ℂ) (ε : ℝ) :
    tsupport (cut P χ ε) ⊆ X ×ˢ Y := by
  apply closure_minimal _ (hx.prod hy).isClosed
  intro z hz
  by_contra h
  have he (t : E N) : P.a (z,t) = 0 :=
    image_eq_zero_of_notMem_tsupport fun ht => h (hs ht).1
  apply hz
  simp [cut,phaseCutoffKernel,he]

lemma cut_smooth (hc : FrequencyCutoff χ) {ε : ℝ} (he : 0 < ε) :
    ContDiff ℝ ∞ (cut P χ ε) := by
  let b := fun t : E N => χ (ε • t)
  have hb : HasCompactSupport b :=
    hc.2.1.comp_homeomorph (Homeomorph.smul (Units.mk0 ε he.ne'))
  have ht : SymbolCutoff (fun t => 1 - b t) := by
    refine ⟨contDiff_const.sub (hc.1.comp (show ContDiff ℝ ∞ (fun t : E N => ε • t) by fun_prop)),?_,?_⟩
    · have h : Tendsto (fun t : E N => ε • t) (𝓝 0) (𝓝 0) := by
        simpa using (show Continuous (fun t : E N => ε • t) by fun_prop).tendsto 0
      filter_upwards [h.eventually hc.2.2] with t h'
      exact sub_eq_zero.mpr h'.symm
    obtain ⟨R,hR⟩ := hb.isCompact.exists_bound_of_continuousOn continuous_id.continuousOn
    refine ⟨R, fun t h => ?_⟩
    change 1 - b t = 1
    rw [image_eq_zero_of_notMem_tsupport (fun ht => h.not_ge (hR t ht)),sub_zero]
  let φ := if N = 0 then fun _ => 0 else P.φ
  have hp : IsPhase P.Ω φ ∧ (N ≠ 0 ∨ ∀ z, φ (z,0) = 0) := by
    by_cases h : N = 0
    · simp only [φ, ite_eq_left h]
      exact ⟨⟨P.rep.2.1.1.1,contDiffOn_const,fun _ _ _ _ => (mul_zero _).symm⟩,Or.inr fun _ => trivial⟩
    · simp only [φ, ite_eq_right h]
      exact ⟨P.rep.2.1.1, Or.inl h⟩
  have hh := C05_01.first_cutoff_smooth (U := rectangle U V) hp.1 P.rep.2.2.1
    P.rep.2.2.2.1.1.1 ht hp.2
  have eq : cut P χ ε = boundedPhaseChange φ P.a (fun _ => 1) (fun t => 1 - b t) := by
    funext z
    simp [cut,phaseCutoffKernel,boundedPhaseChange,b,φ]
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases h : z ∈ rectangle U V
  · rw [eq]
    exact hh.contDiffAt ((rectangle U V).isOpen.mem_nhds h)
  obtain ⟨X,Y,hx,hU,hy,hV,hs⟩ := P.properSupport
  have hz : z ∉ tsupport (cut P χ ε) :=
    fun ht => h (Set.prod_mono hU hV (cut_support P hx hy hs χ ε ht))
  apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
  filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hz] with y hy
  exact image_eq_zero_of_notMem_tsupport hy

lemma smoothOp {X : Set (E n)} (hx : IsCompact X) (hU : X ⊆ U)
    (k : E n × E m → ℂ) (hk : ContDiff ℝ ∞ k)
    (hs : ∀ z ∈ tsupport k, z.1 ∈ X) :
    ∃ L : Op U V, ∀ u, tsupport (L u) ⊆ X ∧ ∀ x, L u x = ∫ y, k (x,y) * u y := by
  let f := fun (u : TestSpace V) x => ∫ y, k (x,y) * u y
  have supp (u : TestSpace V) : tsupport (f u) ⊆ X := by
    apply closure_minimal _ hx.isClosed
    intro x h
    by_contra hn
    have hz (y : E m) : k (x,y) = 0 :=
      image_eq_zero_of_notMem_tsupport fun t => hn (hs _ t)
    apply h
    simp [f,hz]
  have sm (u : TestSpace V) : ContDiff ℝ ∞ (f u) := by
    let H := fun z : E n × E m => k z * u z.2
    have eq : f u = fun x => ∫ y in tsupport u, H (x,y) := by
      funext x
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero
        fun y hy => by simp [image_eq_zero_of_notMem_tsupport hy]).symm
    rw [eq, ← contDiffOn_univ]
    exact contDiffOn_infty.mpr fun j =>
      smoothIntegral isOpen_univ u.hasCompactSupport.isCompact u.hasCompactSupport.isCompact
        id measurable_id (fun _ h => h) j H (hk.mul (u.contDiff.comp contDiff_snd)).contDiffOn
  have hi (u : TestSpace V) (x : E n) : Integrable fun y => k (x,y) * u y :=
    ((hk.continuous.comp (continuous_const.prodMk continuous_id)).mul
      u.contDiff.continuous).integrable_of_hasCompactSupport u.hasCompactSupport.mul_left
  let g := fun u : TestSpace V => (⟨f u,sm u,hx.of_isClosed_subset (isClosed_tsupport _) (supp u),
    (supp u).trans hU⟩ : TestSpace U)
  refine ⟨⟨⟨g,?_⟩,?_⟩,fun u => ⟨supp u,fun _ => rfl⟩⟩
  · intro u v
    apply TestFunction.ext
    intro x
    change (∫ y, k (x,y) * (u y + v y)) = f u x + f v x
    simp_rw [mul_add]
    exact integral_add (hi u x) (hi v x)
  · intro c u
    apply TestFunction.ext
    intro x
    change (∫ y, k (x,y) * (c * u y)) = c * f u x
    simp_rw [mul_left_comm _ c]
    exact integral_const_mul _ _

lemma cut_weak (hc : FrequencyCutoff χ) (v : TestSpace U) (u : TestSpace V) :
    Tendsto (fun ε => ∫ x, v x * (∫ y, cut P χ ε (x,y) * u y))
      (𝓝[>] 0) (𝓝 (phaseAction P.K u v)) ∧
    Tendsto (fun ε => ∫ y, (∫ x, v x * cut P χ ε (x,y)) * u y)
      (𝓝[>] 0) (𝓝 (phaseAction P.K u v)) := by
  have h := P.rep.2.2.2.2 χ hc (productTest v u)
  let f := fun ε z => cut P χ ε z * productTest v u z
  have hi {ε : ℝ} (he : 0 < ε) : Integrable (f ε) (volume.prod volume) :=
    ((cut_smooth P hc he).continuous.mul (productTest v u).contDiff.continuous
      ).integrable_of_hasCompactSupport (productTest v u).hasCompactSupport.mul_left
  constructor
  · apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with ε he
    change (∫ z, f ε z ∂volume.prod volume) = _
    rw [integral_prod _ (hi he)]
    apply integral_congr_ae
    filter_upwards with x
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    exact mul_left_comm _ _ _
  · apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with ε he
    change (∫ z, f ε z ∂volume.prod volume) = _
    rw [integral_prod_symm _ (hi he)]
    apply integral_congr_ae
    filter_upwards with y
    rw [← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with x
    change cut P χ ε (x,y) * (v x * u y) = _
    ring

lemma pair_ext {u w : TestSpace U} (h : ∀ v, pair v u = pair v w) : u = w := by
  let f : E n → ℂ := fun x => u x - w x
  have hf : Continuous f := u.contDiff.continuous.sub w.contDiff.continuous
  have ha : ∀ᵐ x ∂volume, x ∈ U → f x = 0 := by
    apply U.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hf.continuousOn.locallyIntegrableOn U.isOpen.measurableSet)
    intro g hg hk hs
    have ht : tsupport (Complex.ofRealCLM ∘ g) ⊆ tsupport g := by
      apply closure_mono
      intro x hx
      exact fun he => hx (by simp [he])
    let v : TestSpace U := ⟨_,Complex.ofRealCLM.contDiff.comp hg,
      hk.comp_left (map_zero Complex.ofRealCLM),ht.trans hs⟩
    have hi (a : TestSpace U) : Integrable (fun x => v x * a x) :=
      (v.contDiff.continuous.mul a.contDiff.continuous).integrable_of_hasCompactSupport
        v.hasCompactSupport.mul_right
    have he := sub_eq_zero.mpr (h v)
    rw [pair,pair,← integral_sub (hi u) (hi w)] at he
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun x => ?_)) he
    rw [← mul_sub]
    exact Complex.real_smul
  have he : f =ᵐ[volume] 0 := by
    filter_upwards [ha] with x hx
    by_cases h : x ∈ U
    · exact hx h
    · exact sub_eq_zero.mpr ((image_eq_zero_of_notMem_tsupport
        fun t => h (u.tsupport_subset t)).trans
          (image_eq_zero_of_notMem_tsupport fun t => h (w.tsupport_subset t)).symm)
  exact TestFunction.ext fun x => sub_eq_zero.mp (congrFun (Measure.eq_of_ae_eq he hf continuous_zero) x)

def StepBound (S : ℝ → Op U V) := ∀ j : ℕ, ∃ k, ∃ C : ℝ, 0 < C ∧
  ∀ u A, 0 ≤ A → Jets k A u →
    Jets j (C*A) (S 1 u) ∧ ∀ r : ℝ, 0 < r → r ≤ 1 →
      Jets j (C*A*r) (S (r/2) u - S r u)

lemma geo (b : ℝ) : HasSum (fun i : ℕ => b * (1/2 : ℝ)^i) (b*2) := by
  convert (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1:ℝ)/2 < 1)).mul_left b using 1; norm_num

open Shells
open private testBound existsCut from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PhaseShells

lemma dyadic {f : ℝ → TestSpace U} {X : Set (E n)} (hx : IsCompact X) (hU : X ⊆ U)
    (hs : ∀ r, 0 < r → tsupport (f r) ⊆ X)
    (hb : ∀ j, ∃ b : ℝ, ∀ r : ℝ, 0 < r → r ≤ 1 → Jets j (b*r) (f (r/2) - f r))
    {L : TestSpace U → ℂ}
    (hw : ∀ v, Tendsto (fun r => pair v (f r)) (𝓝[>] 0) (𝓝 (L v)))
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    ∃ t : TestSpace U, tsupport t ⊆ X ∧ (∀ v, pair v t = L v) ∧
      (∀ j (b : ℝ), (∀ s : ℝ, 0 < s → s ≤ 1 → Jets j (b*s) (f (s/2) - f s)) →
        Jets j (b*r*2) (t - f r)) ∧
      ∀ x, Tendsto (fun i : ℕ => f (r*(1/2)^i) x) atTop (𝓝 (t x)) := by
  choose B hB using hb
  let s := fun i : ℕ => r * (1/2)^i
  have sp (i : ℕ) : 0 < s i := by unfold s; positivity
  have sl (i : ℕ) : s i ≤ 1 := (mul_le_of_le_one_right hr.le
    (pow_le_one₀ (by norm_num) (by norm_num))).trans hr1
  have sn (i : ℕ) : s (i+1) = s i / 2 := by unfold s; rw [pow_succ]; ring
  let d := fun i : ℕ => f (s (i+1)) - f (s i)
  let g := fun x => ∑' i, d i x
  have hD (j i : ℕ) (x : E n) (_ : (j : ℕ∞) ≤ ⊤) :
      ‖iteratedFDeriv ℝ j (⇑(d i)) x‖ ≤ B j*r*(1/2)^i := by
    unfold d
    rw [sn,mul_assoc]
    exact hB j _ (sp i) (sl i) j le_rfl x
  have summ := fun (j : ℕ) (_ : (j : ℕ∞) ≤ ⊤) => (geo (B j*r)).summable
  have sm : ContDiff ℝ ∞ g :=
    contDiff_tsum (f := fun i => ⇑(d i)) (fun i => (d i).contDiff) summ hD
  have hd (i : ℕ) (x : E n) : ‖d i x‖ ≤ B 0*r*(1/2)^i := by
    simpa only [norm_iteratedFDeriv_zero] using hD 0 i x le_top
  have hu := tendstoUniformly_tsum_nat (f := fun i => ⇑(d i)) (summ 0 le_top) hd
  have eq (i : ℕ) (x : E n) : ∑ a ∈ Finset.range i, d a x = f (s i) x - f r x := by
    change ∑ a ∈ Finset.range i, (f (s (a+1)) x - f (s a) x) = _
    rw [Finset.sum_range_sub (fun a => f (s a) x)]
    simp [s]
  have ht : tsupport (fun x => g x + f r x) ⊆ X := by
    apply closure_minimal _ hx.isClosed
    intro x h
    by_contra hn
    have hz (a : ℝ) (ha : 0 < a) : f a x = 0 :=
      image_eq_zero_of_notMem_tsupport fun t => hn (hs a ha t)
    have dz (i : ℕ) : d i x = 0 := sub_eq_zero.mpr ((hz _ (sp _)).trans (hz _ (sp _)).symm)
    apply h
    simp [g,dz,hz r hr]
  let t : TestSpace U := ⟨_,sm.add (f r).contDiff,hx.of_isClosed_subset
    (isClosed_tsupport _) ht,ht.trans hU⟩
  have ev (δ : ℝ) (hδ : 0 < δ) :
      ∀ᶠ i in atTop, ∀ x, ‖f (s i) x - t x‖ < δ := by
    filter_upwards [Metric.tendstoUniformly_iff.mp hu δ hδ] with i hi x
    have e := hi x
    rw [dist_comm,dist_eq_norm,eq] at e
    change ‖f (s i) x - f r x - g x‖ < δ at e
    change ‖f (s i) x - (g x + f r x)‖ < δ
    rwa [add_comm,← sub_sub]
  refine ⟨t,ht,?_,?_,?_⟩
  · intro v
    have lim : Tendsto s atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall sp⟩
      simpa [s] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num : (1:ℝ)/2 < 1)).const_mul r
    refine tendsto_nhds_unique (pair_limit v (fun i => f (s i)) t ?_) ((hw v).comp lim)
    intro δ hδ
    filter_upwards [ev δ hδ] with i hi j hj x
    rw [Nat.eq_zero_of_le_zero hj,norm_iteratedFDeriv_zero]
    exact (hi x).le
  · intro j b h a ha x
    have e : ⇑(t - f r) = g := funext fun y => add_sub_cancel_right (g y) (f r y)
    rw [e]
    unfold g
    rw [iteratedFDeriv_tsum_apply (f := fun i => ⇑(d i))
      (fun i => (d i).contDiff) summ hD le_top]
    apply tsum_of_norm_bounded (geo (b*r))
    intro i
    unfold d
    rw [sn,mul_assoc]
    exact h _ (sp i) (sl i) a ha x
  · intro x
    apply Metric.tendsto_nhds.mpr
    intro δ hδ
    filter_upwards [ev δ hδ] with i hi
    rw [dist_eq_norm]
    exact hi x

lemma Jets.add {u w : TestSpace U} {i : ℕ} {a b : ℝ}
    (h : Jets i a u) (g : Jets i b w) : Jets i (a+b) (u+w) := by
  intro j hj x
  change ‖iteratedFDeriv ℝ j (⇑u + ⇑w) x‖ ≤ _
  rw [iteratedFDeriv_add (u.contDiff.of_le (by simp)) (w.contDiff.of_le (by simp))]
  exact (norm_add_le _ _).trans (add_le_add (h j hj x) (g j hj x))

lemma Jets.reverse {u w : TestSpace U} {i : ℕ} {a : ℝ}
    (h : Jets i a (u-w)) : Jets i a (w-u) := by
  intro j hj x
  have he := h j hj x
  rw [← neg_sub]
  change ‖iteratedFDeriv ℝ j (-⇑(u-w)) x‖ ≤ _
  rw [iteratedFDeriv_neg_apply,norm_neg]
  exact he

lemma Jets.raise {u : TestSpace U} {i : ℕ} {a b : ℝ}
    (h : Jets i a u) (e : a ≤ b) : Jets i b u :=
  fun j hj x => (h j hj x).trans e

lemma ofSteps {S : ℝ → Op U V} {X : Set (E n)} (hx : IsCompact X) (hU : X ⊆ U)
    (hs : ∀ r, 0 < r → ∀ u, tsupport (S r u) ⊆ X)
    (hb : StepBound S) {L : TestSpace U → TestSpace V → ℂ}
    (hw : ∀ v u, Tendsto (fun r => pair v (S r u)) (𝓝[>] 0) (𝓝 (L v u))) :
    ∃ T : Op U V, SmoothLimit T S ∧ ∀ v u, pair v (T u) = L v u := by
  have step (u : TestSpace V) (j : ℕ) :
      ∃ b : ℝ, ∀ r : ℝ, 0 < r → r ≤ 1 → Jets j (b*r) (S (r/2) u - S r u) := by
    obtain ⟨k,C,_,h⟩ := hb j
    obtain ⟨A,hA,hu⟩ := testBound u k
    exact ⟨C*A,(h u A hA hu).2⟩
  have d (u : TestSpace V) {r : ℝ} := dyadic (r := r) (f := fun r => S r u) hx hU
    (fun r hr => hs r hr u) (step u) (L := fun v => L v u) (fun v => hw v u)
  choose t ht hp ht1 hl using fun u => d u zero_lt_one le_rfl
  let T : Op U V := {
    toFun := t
    map_add' := by
      intro u w
      apply TestFunction.ext
      intro x
      apply tendsto_nhds_unique (hl (u+w) x)
      simp_rw [map_add]
      exact (hl u x).add (hl w x)
    map_smul' := by
      intro c u
      apply TestFunction.ext
      intro x
      apply tendsto_nhds_unique (hl (c • u) x)
      simp_rw [map_smul]
      exact (hl u x).const_smul c }
  have err (u : TestSpace V) (j : ℕ) (b : ℝ)
      (h : ∀ r : ℝ, 0 < r → r ≤ 1 → Jets j (b*r) (S (r/2) u - S r u))
      (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1) :
      Jets j (b*r*2) (S r u - T u) := by
    obtain ⟨w,_,hw',he,_⟩ := d u hr hr'
    have e : T u = w := pair_ext fun v => (hp u v).trans (hw' v).symm
    rw [e]
    exact (he j b h).reverse
  refine ⟨T,⟨⟨X,hx,hU,fun u => ⟨ht u,fun r hr => hs r hr u⟩⟩,?_,?_⟩,fun v u => hp u v⟩
  · intro j
    obtain ⟨k,C,hC,h⟩ := hb j
    refine ⟨k,5*C,by positivity,?_⟩
    intro u A hA hu r hr hr'
    obtain ⟨h1,h2⟩ := h u A hA hu
    have he := (err u j _ h2 r hr hr').add ((ht1 u j _ h2).add h1)
    change Jets _ _ (S r u - t u + (t u - S 1 u + S 1 u)) at he
    rw [sub_add_cancel,sub_add_cancel] at he
    apply he.raise
    nlinarith [mul_le_of_le_one_right (mul_nonneg hC.le hA) hr']
  · intro u j δ hδ
    obtain ⟨b,h⟩ := step u j
    have lim : Tendsto (fun r : ℝ => b*r*2) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((show Continuous (fun r : ℝ => b*r*2) by fun_prop :
        Continuous (fun r : ℝ => b*r*2)).tendsto 0).mono_left
          (nhdsWithin_le_nhds (s := Set.Ioi 0))
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (ge_mem_nhds zero_lt_one),lim.eventually (gt_mem_nhds hδ)] with r hr hr' hd
    exact (err u j b h r hr hr').raise (le_of_lt hd)

def Forward (χ : E N → ℂ) (S : ℝ → Op U V) : Prop :=
  ∀ r, 0 < r → ∀ (u : TestSpace V) x, S r u x = ∫ y, cut P χ r (x,y) * u y

def Backward (χ : E N → ℂ) (D : ℝ → Op V U) : Prop :=
  ∀ r, 0 < r → ∀ (v : TestSpace U) y, D r v y = ∫ x, v x * cut P χ r (x,y)

def PatchSteps : Prop := ∀ χ, FrequencyCutoff χ →
  (∀ S, Forward P χ S → StepBound S) ∧ (∀ D, Backward P χ D → StepBound D)

lemma realizeOfSteps (hb : PatchSteps P) (hc : FrequencyCutoff χ) :
    ∃ T R S D, Realizes P χ T R S D := by
  obtain ⟨X,Y,hx,hU,hy,hV,hs⟩ := P.properSupport
  have fw (r : ℝ) : ∃ L : Op U V, 0 < r → ∀ u, tsupport (L u) ⊆ X ∧
      ∀ x, L u x = ∫ y, cut P χ r (x,y) * u y := by
    by_cases hr : 0 < r
    · obtain ⟨L,hL⟩ := smoothOp (V := V) hx hU _ (cut_smooth P hc hr)
        (fun _ h => (cut_support P hx hy hs χ r h).1)
      exact ⟨L,fun _ => hL⟩
    exact ⟨0,fun h => (hr h).elim⟩
  have bw (r : ℝ) : ∃ L : Op V U, 0 < r → ∀ v, tsupport (L v) ⊆ Y ∧
      ∀ y, L v y = ∫ x, v x * cut P χ r (x,y) := by
    by_cases hr : 0 < r
    · have hk : ContDiff ℝ ∞ (cut P χ r ∘ Prod.swap) :=
        (cut_smooth P hc hr).comp (contDiff_snd.prodMk contDiff_fst)
      obtain ⟨L,hL⟩ := smoothOp (V := U) hy hV _ hk
        (fun z h => (cut_support P hx hy hs χ r
          (tsupport_comp_subset_preimage _ continuous_swap h)).2)
      refine ⟨L,fun _ v => ⟨(hL v).1, fun y => ?_⟩⟩
      rw [(hL v).2]
      exact integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
    exact ⟨0,fun h => (hr h).elim⟩
  choose S hS using fw
  choose D hD using bw
  have s : Forward P χ S := fun r hr u => (hS r hr u).2
  have d : Backward P χ D := fun r hr v => (hD r hr v).2
  obtain ⟨T,hT,ht⟩ := ofSteps hx hU (fun r hr u => (hS r hr u).1)
    ((hb χ hc).1 S s) (L := fun v u => phaseAction P.K u v) (by
      intro v u
      apply (cut_weak P hc v u).1.congr'
      filter_upwards [self_mem_nhdsWithin] with r hr
      unfold pair
      simp_rw [s r hr])
  obtain ⟨R,hR,hr⟩ := ofSteps hy hV (fun r hr v => (hD r hr v).1)
    ((hb χ hc).2 D d) (L := phaseAction P.K) (by
      intro u v
      apply (cut_weak P hc v u).2.congr'
      filter_upwards [self_mem_nhdsWithin] with r hr
      unfold pair
      simp_rw [d r hr]
      exact integral_congr_ae (Eventually.of_forall fun y => mul_comm _ _))
  refine ⟨T,R,S,D,hT,hR,ht,fun v u => ?_,s,d⟩
  rw [← hr]
  exact integral_congr_ae (Eventually.of_forall fun y => mul_comm _ _)

theorem limitsOfSteps
    (hb : ∀ {n m N : ℕ} {U : Opens (E n)} {V : Opens (E m)} (P : Patch U V N),
      PatchSteps P) : Expected.limits := by
  refine ⟨?_,composite⟩
  intro n m N U V P
  obtain ⟨χ,hχ⟩ := existsCut N
  obtain ⟨T,R,S,D,h⟩ := realizeOfSteps P (hb P) hχ
  refine ⟨T,R,?_⟩
  intro ψ hψ
  obtain ⟨A,B,F,G,g⟩ := realizeOfSteps P (hb P) hψ
  have e : T = A := LinearMap.ext fun u =>
    pair_ext fun v => (h.action v u).trans (g.action v u).symm
  have r : R = B := by
    apply LinearMap.ext
    intro v
    apply pair_ext
    intro u
    have comm (a b : TestSpace V) : pair a b = pair b a :=
      integral_congr_ae (Eventually.of_forall fun y => mul_comm _ _)
    rw [comm u,comm u,h.transpose,g.transpose]
  rw [e,r]
  exact ⟨F,G,g⟩

lemma fixedBound (j : ℕ) {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B] [CompleteSpace B]
    {k : E n × E m → B} (hk : ContDiff ℝ ∞ k) (hc : HasCompactSupport k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : TestSpace V) A, 0 ≤ A → Jets 0 A u →
      ∀ i ≤ j, ∀ x, ‖iteratedFDeriv ℝ i (fun z => ∫ y, u y • k (z,y)) x‖ ≤ C*A := by
  induction j generalizing B with
  | zero =>
    let Y := Prod.snd '' tsupport k
    have hy : IsCompact Y := hc.isCompact.image continuous_snd
    obtain ⟨C,hC⟩ := hk.continuous.bounded_above_of_compact_support hc
    have hn := (norm_nonneg _).trans (hC 0)
    refine ⟨C * volume.real Y + 1,by positivity,?_⟩
    intro u A hA hu i hi x
    rw [Nat.eq_zero_of_le_zero hi,norm_iteratedFDeriv_zero]
    have hz (y : E m) (h : y ∉ Y) : u y • k (x,y) = 0 := by
      rw [image_eq_zero_of_notMem_tsupport (fun t => h ⟨(x,y),t,rfl⟩),smul_zero]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
    apply (norm_setIntegral_le_of_norm_le_const (C := A*C) hy.measure_lt_top ?_).trans
    · nlinarith
    intro y _
    rw [norm_smul]
    have e := hu 0 le_rfl y
    rw [norm_iteratedFDeriv_zero] at e
    exact mul_le_mul e (hC _) (norm_nonneg _) hA
  | succ j ih =>
    let D := fun z => (fderiv ℝ k z).comp (ContinuousLinearMap.inl ℝ (E n) (E m))
    have hd : ContDiff ℝ ∞ D := (hk.fderiv_right (by simp)).clm_comp contDiff_const
    have hs : HasCompactSupport D := by
      apply (hc.fderiv ℝ).of_isClosed_subset (isClosed_tsupport D)
      apply closure_mono
      intro z hz e
      apply hz
      simp [D,show fderiv ℝ k z = 0 from e]
    obtain ⟨C,hC,h⟩ := ih hk hc
    obtain ⟨R,hR,g⟩ := ih hd hs
    refine ⟨max C R,lt_max_of_lt_left hC,?_⟩
    intro u A hA hu i hi x
    by_cases e : i ≤ j
    · exact (h _ _ hA hu i e x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hA)
    have der : fderiv ℝ (fun z => ∫ y, u y • k (z,y)) = fun z => ∫ y, u y • D (z,y) := by
      funext z
      obtain ⟨L,hL⟩ := hd.continuous.bounded_above_of_compact_support hs
      have h1 (z : E n) : Integrable (fun y => u y • k (z,y)) :=
        (u.contDiff.continuous.smul (hk.continuous.comp
          (continuous_const.prodMk continuous_id))).integrable_of_hasCompactSupport
            u.hasCompactSupport.smul_right
      refine HasFDerivAt.fderiv (hasFDerivAt_integral_of_dominated_of_fderiv_le
        (F := fun z y => u y • k (z,y)) (F' := fun z y => u y • D (z,y))
        (bound := fun y => ‖u y‖ * L) (s := Set.univ) univ_mem
        (Eventually.of_forall fun z => (h1 z).aestronglyMeasurable) (h1 z)
        (u.contDiff.continuous.smul (hd.continuous.comp
          (continuous_const.prodMk continuous_id))).aestronglyMeasurable ?_
        ((u.contDiff.continuous.integrable_of_hasCompactSupport
          u.hasCompactSupport).norm.mul_const _) ?_)
      · exact Eventually.of_forall fun y w _ => (norm_smul _ _).le.trans
          (mul_le_mul_of_nonneg_left (hL _) (norm_nonneg _))
      · refine Eventually.of_forall fun y w _ => ?_
        exact (((hk.differentiable (by simp) (w,y)).hasFDerivAt.comp w
          (hasFDerivAt_prodMk_left w y)).const_smul (u y))
    rw [show i = j+1 by omega,← norm_iteratedFDeriv_fderiv,der]
    exact (g _ _ hA hu j le_rfl x).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hA)


def Increment (S : ℝ → Op U V) : Prop := ∀ j : ℕ, ∃ k, ∃ C : ℝ, 0 < C ∧
  ∀ u A, 0 ≤ A → Jets k A u → ∀ r : ℝ, 0 < r → r ≤ 1 →
    Jets j (C*A*r) (S (r/2) u - S r u)

lemma stepsOfIncrement {S : ℝ → Op U V} {k : E n × E m → ℂ}
    (hk : ContDiff ℝ ∞ k) (hc : HasCompactSupport k)
    (he : ∀ (u : TestSpace V) x, S 1 u x = ∫ y, u y • k (x,y))
    (hi : Increment S) : StepBound S := by
  intro j
  obtain ⟨M,C,hC,h⟩ := hi j
  obtain ⟨D,hD,g⟩ := fixedBound (V := V) j hk hc
  refine ⟨M,max C D,lt_max_of_lt_left hC,?_⟩
  intro u A hA hu
  constructor
  · intro i hj x
    rw [show ⇑(S 1 u) = _ from funext (he u)]
    exact (g u A hA (fun l hl => hu l (hl.trans M.zero_le)) i hj x).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hA)
  · intro r hr hr'
    exact (h u A hA hu r hr hr').raise (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hA) hr.le)

lemma constantIncrement {S : ℝ → Op U V} (h : ∀ r, 0 < r → S (r/2) = S r) :
    Increment S := by
  intro j
  refine ⟨0,1,zero_lt_one,?_⟩
  intro u A hA hu r hr _ i _ x
  rw [h r hr,sub_self]
  change ‖iteratedFDeriv ℝ i (0 : E n → ℂ) x‖ ≤ _
  simp
  positivity

def AnnularGoal : Prop :=
  ∀ {n m N : ℕ} {U : Opens (E n)} {V : Opens (E m)} (P : Patch U V N),
    N ≠ 0 → ∀ χ, FrequencyCutoff χ →
    (∀ S, Forward P χ S → Increment S) ∧ (∀ D, Backward P χ D → Increment D)

theorem limitsOfAnnular (h : AnnularGoal) : Expected.limits := by
  apply limitsOfSteps
  intro n m N U V P χ hc
  obtain ⟨X,Y,hx,_,hy,_,hs⟩ := P.properSupport
  have hk : HasCompactSupport (cut P χ 1) :=
    (hx.prod hy).of_isClosed_subset (isClosed_tsupport _) (cut_support P hx hy hs χ _)
  have he (hz : N = 0) (r : ℝ) : cut P χ (r/2) = cut P χ r := by
    subst N
    have e (t : E 0) : (r/2) • t = r • t := Subsingleton.elim _ _
    funext z
    simp only [cut,phaseCutoffKernel,e]
  constructor
  · intro S hS
    apply stepsOfIncrement (cut_smooth P hc zero_lt_one) hk
    · intro u x
      rw [hS _ zero_lt_one]
      exact integral_congr_ae (Eventually.of_forall fun y => mul_comm _ _)
    by_cases hz : N = 0
    · apply constantIncrement
      intro r hr
      apply LinearMap.ext
      intro u
      apply TestFunction.ext
      intro x
      rw [hS _ (half_pos hr),hS _ hr,he hz]
    exact (h P hz χ hc).1 S hS
  · intro D hD
    have hk' : HasCompactSupport (cut P χ 1 ∘ Prod.swap) :=
      hk.comp_homeomorph (Homeomorph.prodComm _ _)
    apply stepsOfIncrement ((cut_smooth P hc zero_lt_one).comp
      (contDiff_snd.prodMk contDiff_fst)) hk' (hD _ zero_lt_one)
    by_cases hz : N = 0
    · apply constantIncrement
      intro r hr
      apply LinearMap.ext
      intro v
      apply TestFunction.ext
      intro y
      rw [hD _ (half_pos hr),hD _ hr,he hz]
    exact (h P hz χ hc).2 D hD

abbrev BaseFreq (n m N : ℕ) := (E n × E m) × E N

def leftIn (n m N : ℕ) : E n × E N →L[ℝ] BaseFreq n m N :=
  ((ContinuousLinearMap.fst ℝ (E n) (E N)).prod 0).prod (ContinuousLinearMap.snd ℝ _ _)

def rightIn (n m N : ℕ) : E m × E N →L[ℝ] BaseFreq n m N :=
  ((0 : E m × E N →L[ℝ] E n).prod (ContinuousLinearMap.fst ℝ _ _)).prod
    (ContinuousLinearMap.snd ℝ _ _)

def slope (q : BaseFreq n m N) :=
  min ‖(fderiv ℝ P.φ q).comp (leftIn n m N)‖ ‖(fderiv ℝ P.φ q).comp (rightIn n m N)‖

lemma slopeContinuous : ContinuousOn (slope P) P.Ω := by
  have hf := (P.rep.2.1.1.2.1.fderiv_of_isOpen P.rep.2.1.1.1.1 (m := ∞)
    (by simp)).continuousOn
  unfold slope
  exact ContinuousOn.inf (hf.clm_comp continuousOn_const).norm (hf.clm_comp continuousOn_const).norm

lemma slopePositive {q : BaseFreq n m N} (hq : q ∈ P.Ω ∩ phaseEssentialSupport P.a) :
    0 < slope P q := by
  have hd := ((P.rep.2.1.1.2.1.contDiffAt
    (P.rep.2.1.1.1.1.mem_nhds hq.1)).differentiableAt (by simp)).hasFDerivAt
  rw [slope,lt_min_iff,norm_pos_iff,norm_pos_iff]
  constructor
  · intro e
    have crit : q ∈ criticalSet P.Ω P.φ :=
      ⟨hq.1,fun j => DFunLike.congr_fun e (0,EuclideanSpace.single j 1)⟩
    apply (P.legs q ⟨crit,hq.2⟩).1
    have h := hd.comp q.1.1 ((hasFDerivAt_prodMk_left (𝕜 := ℝ) q.1.1 q.1.2).prodMk
      (hasFDerivAt_const (𝕜 := ℝ) q.2 q.1.1))
    refine h.fderiv.trans (ContinuousLinearMap.ext fun x => ?_)
    exact DFunLike.congr_fun e (x,0)
  · intro e
    have crit : q ∈ criticalSet P.Ω P.φ :=
      ⟨hq.1,fun j => DFunLike.congr_fun e (0,EuclideanSpace.single j 1)⟩
    apply (P.legs q ⟨crit,hq.2⟩).2
    have h := hd.comp q.1.2 ((hasFDerivAt_prodMk_right (𝕜 := ℝ) q.1.1 q.1.2).prodMk
      (hasFDerivAt_const (𝕜 := ℝ) q.2 q.1.2))
    refine h.fderiv.trans (ContinuousLinearMap.ext fun y => ?_)
    exact DFunLike.congr_fun e (y,0)

lemma separateShell {K : Set (BaseFreq n m N)} (hk : IsCompact K) (hs : K ⊆ P.Ω) :
    ∃ c : ℝ, 0 < c ∧ ∃ b : BaseFreq n m N → ℂ, ContDiff ℝ ∞ b ∧
      (∀ q ∈ K ∩ tsupport b, c ≤ slope P q) ∧
      ∀ q ∈ K ∩ tsupport (fun q => 1 - b q), q ∉ phaseEssentialSupport P.a := by
  let S := K ∩ closure (phaseEssentialSupport P.a)
  have hS : IsCompact S := hk.inter_right isClosed_closure
  have pos (q) (h : q ∈ S) : 0 < slope P q := by
    refine slopePositive P ⟨hs h.1,(P.rep.2.1.1.1.2 _ (hs h.1)).1,?_⟩
    rintro ⟨V,hV,hq,hb⟩
    obtain ⟨p,hp,hp'⟩ := mem_closure_iff.mp h.2 V hV.1 hq
    exact hp'.2 ⟨V,hV,hp,hb⟩
  obtain ⟨c,hc,hc'⟩ := hS.exists_forall_le'
    ((slopeContinuous P).mono (fun _ h => hs h.1)) pos
  have nh : {q | c/2 < slope P q} ∈ 𝓝ˢ S := by
    apply mem_nhdsSet_iff_forall.mpr
    intro q hq
    have h := (slopeContinuous P).continuousAt (P.rep.2.1.1.1.1.mem_nhds (hs hq.1))
    exact h (lt_mem_nhds ((half_lt_self hc).trans_le (hc' q hq)))
  obtain ⟨W,hW,hsW,hw⟩ := hS.exists_isOpen_closure_subset nh
  obtain ⟨V,hV,hsV,hv⟩ := hS.exists_isOpen_closure_subset
    (mem_nhdsSet_iff_forall.mpr fun p hp => hW.mem_nhds (hsW hp))
  obtain ⟨b,hb,_,he,hb'⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤) hW
    isClosed_closure hv
  refine ⟨c/2,half_pos hc,Complex.ofRealCLM ∘ b,Complex.ofRealCLM.contDiff.comp hb,?_,?_⟩
  · intro q h
    have sub : tsupport (Complex.ofRealCLM ∘ b) ⊆ closure W := by
      rw [← he]
      exact closure_mono fun z hz e => hz (by simp [show b z = 0 from e])
    exact le_of_lt (hw (sub h.2))
  · rintro q ⟨hq,ht⟩ ha
    apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) ht
    filter_upwards [hV.mem_nhds (hsV ⟨hq,subset_closure ha⟩)] with z hz
    simp [(hb' z).mp (subset_closure hz)]

lemma supportCone {z : E n × E m} {t : E N} (ht : t ≠ 0) (ha : P.a (z,t) ≠ 0) :
    (z,t) ∈ P.Ω := by
  obtain ⟨K,_,hs,hk⟩ := P.rep.2.2.1
  have he := (P.rep.2.1.1.1.2 _ (hs (hk (z,t) (subset_tsupport _ ha) ht))).2 ‖t‖
    (norm_pos_iff.mpr ht)
  simpa [smul_inv_smul₀ (norm_ne_zero_iff.mpr ht)] using he

lemma cutIntegrable (hn : N ≠ 0) (hc : FrequencyCutoff χ) (z : E n × E m)
    {r : ℝ} (hr : 0 < r) :
    Integrable (fun t => Complex.exp (Complex.I * (P.φ (z,t) : ℂ)) *
      (P.a (z,t) * χ (r • t))) := by
  classical
  have hm : Measurable (P.Ω.indicator P.φ) :=
    P.rep.2.1.1.2.1.continuousOn.measurable_piecewise continuous_zero.continuousOn
      P.rep.2.1.1.1.1.measurableSet
  let w := fun t => Complex.exp (Complex.I * ((P.Ω.indicator P.φ (z,t) : ℝ) : ℂ))
  have hw : Measurable w := by unfold w; fun_prop
  have ha : Continuous (fun t => P.a (z,t)) := by
    by_cases h : z ∈ rectangle U V
    · exact continuousOn_univ.mp (P.rep.2.2.2.1.1.1.continuousOn.comp
        (continuous_const.prodMk continuous_id).continuousOn (fun _ _ => ⟨h,trivial⟩))
    obtain ⟨X,Y,_,hU,_,hV,hs⟩ := P.properSupport
    have eq : (fun t => P.a (z,t)) = (fun _ => 0) :=
      funext fun t => image_eq_zero_of_notMem_tsupport
        fun ht => h (Set.prod_mono hU hV (hs ht).1)
    rw [eq]
    exact continuous_const
  have hb : HasCompactSupport (fun t => χ (r • t)) :=
    hc.2.1.comp_homeomorph (Homeomorph.smul (Units.mk0 r hr.ne'))
  have hi : Integrable (fun t => P.a (z,t) * χ (r • t)) :=
    (ha.mul (hc.1.continuous.comp (show Continuous (fun t : E N => r • t) by
      fun_prop))).integrable_of_hasCompactSupport hb.mul_left
  have h : Integrable (fun t => w t * (P.a (z,t) * χ (r • t))) :=
    hi.mono (hw.aestronglyMeasurable.mul hi.aestronglyMeasurable)
      (Eventually.of_forall fun t => by simp [w,Complex.norm_exp])
  have : NeZero N := ⟨hn⟩
  apply h.congr
  filter_upwards [show ∀ᵐ t : E N, t ≠ 0 by simp [ae_iff]] with t ht
  by_cases e : P.a (z,t) = 0
  · simp [e]
  simp [w,Set.indicator_of_mem (supportCone P ht e)]

def shellWeight (ψ : E N → ℂ) (R : ℝ) (q : BaseFreq n m N) :=
  P.a (q.1,R • q.2) * ψ q.2

lemma commonShell {ψ : E N → ℂ} (hp : annular ψ) :
    ∃ K ⊆ P.Ω, IsCompact K ∧ ∀ R : ℝ, 0 < R → tsupport (shellWeight P ψ R) ⊆ K := by
  obtain ⟨L,hl,hs,ha⟩ := P.rep.2.2.1
  let F : BaseFreq n m N × E N → BaseFreq n m N := fun p => (p.1.1,‖p.2‖ • p.1.2)
  have hn (u : E N) (hu : u ∈ tsupport ψ) : u ≠ 0 := by
    rintro rfl
    exact (notMem_tsupport_iff_eventuallyEq.mpr hp.2.2) hu
  have hk := (hl.prod hp.2.1.isCompact).image (show Continuous F by unfold F; fun_prop)
  refine ⟨_,?_,hk,?_⟩
  · rintro _ ⟨⟨q,u⟩,⟨hq,hu⟩,rfl⟩
    exact (P.rep.2.1.1.1.2 q (hs hq)).2 _ (norm_pos_iff.mpr (hn u hu))
  intro R hr
  apply closure_minimal _ hk.isClosed
  intro p hne
  change P.a (p.1,R • p.2) * ψ p.2 ≠ 0 at hne
  have hu : p.2 ∈ tsupport ψ := subset_tsupport ψ (right_ne_zero_of_mul hne)
  have hm : (p.1,R • p.2) ∈ tsupport P.a := subset_tsupport _ (left_ne_zero_of_mul hne)
  refine ⟨(_,p.2),⟨ha _ hm (smul_ne_zero hr.ne' (hn _ hu)),hu⟩,?_⟩
  simp only [F,norm_smul,Real.norm_of_nonneg hr.le,smul_smul]
  rw [mul_inv_rev, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hn _ hu)),
    one_mul, inv_mul_cancel₀ hr.ne',one_smul]

def band (ψ : E N → ℂ) (R : ℝ) (z : E n × E m) :=
  phaseFactor (Module.finrank ℝ (E n × E m)) N *
    ((R ^ N : ℝ) • ∫ u, Complex.exp (Complex.I * R * (P.φ (z,u) : ℂ)) *
      shellWeight P ψ R (z,u))

open private delta delta_annular from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PhaseShells

lemma band_eq (hn : N ≠ 0) (hc : FrequencyCutoff χ) {r : ℝ} (hr : 0 < r)
    (z : E n × E m) :
    cut P χ (r/2) z - cut P χ r z = band P (delta χ) r⁻¹ z := by
  let G := fun t : E N => Complex.exp (Complex.I * (P.φ (z,t) : ℂ)) *
    (P.a (z,t) * delta χ (r • t))
  have eq : (∫ t, G t) = ((r⁻¹)^N : ℝ) • ∫ u, G (r⁻¹ • u) := by
    simpa [inv_smul_smul₀ hr.ne', E] using
      Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (E N))
        (fun u => G (r⁻¹ • u)) (inv_pos.mpr hr).le
  simp only [cut,phaseCutoffKernel,ite_eq_right hn,euclideanVolume]
  rw [← mul_sub,← integral_sub (cutIntegrable P hn hc z (half_pos hr))
    (cutIntegrable P hn hc z hr)]
  have sub : (fun t => Complex.exp (Complex.I * (P.φ (z,t) : ℂ)) *
        (P.a (z,t) * χ ((r/2) • t)) - Complex.exp (Complex.I * (P.φ (z,t) : ℂ)) *
        (P.a (z,t) * χ (r • t))) = G := by
    funext t
    simp only [G,delta,smul_smul,div_eq_mul_inv,mul_comm (2:ℝ)⁻¹,mul_sub]
  rw [sub,eq,band]
  congr 2
  apply integral_congr_ae
  filter_upwards with u
  simp only [G,smul_inv_smul₀ hr.ne',shellWeight]
  by_cases e : P.a (z,r⁻¹ • u) * delta χ u = 0
  · simp [e]
  obtain ⟨K,hsub,_,hk⟩ := commonShell P (delta_annular hc)
  have hu : (z,u) ∈ P.Ω := hsub (hk _ (inv_pos.mpr hr) (subset_tsupport _ e))
  rw [P.rep.2.1.1.2.2 (z,u) hu _ (inv_pos.mpr hr),Complex.ofReal_mul,← mul_assoc Complex.I]


def BandBound (_U : Opens (E n)) (V : Opens (E m)) (k : ℝ → E n × E m → ℂ) :=
  ∀ j : ℕ, ∃ l : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ (u : TestSpace V) A, 0 ≤ A → Jets l A u →
    ∀ R : ℝ, 1 ≤ R → ∀ i ≤ j, ∀ x : E n,
      ‖iteratedFDeriv ℝ i (fun z => ∫ y, k R (z,y) * u y) x‖ ≤ C*A*R⁻¹

def BandGoal : Prop :=
  ∀ {n m N : ℕ} {U : Opens (E n)} {V : Opens (E m)} (P : Patch U V N),
    N ≠ 0 → ∀ ψ, annular ψ → BandBound U V (band P ψ) ∧
      BandBound V U (fun R z => band P ψ R z.swap)

lemma incrementOfBand {k b : ℝ → E n × E m → ℂ} {S : ℝ → Op U V}
    (he : ∀ r : ℝ, 0 < r → ∀ (u : TestSpace V) x, S r u x = ∫ y, k r (x,y) * u y)
    (hk : ∀ r, 0 < r → Continuous (k r))
    (hd : ∀ r, 0 < r → ∀ z, k (r/2) z - k r z = b r⁻¹ z)
    (hb : BandBound U V b) : Increment S := by
  intro j
  obtain ⟨l,C,hC,h⟩ := hb j
  refine ⟨l,C,hC,?_⟩
  intro u A hA hu r hr hr' i hi x
  have hint (s : ℝ) (hs : 0 < s) (z : E n) : Integrable fun y => k s (z,y) * u y :=
    (((hk s hs).comp (continuous_const.prodMk continuous_id)).mul
      u.contDiff.continuous).integrable_of_hasCompactSupport u.hasCompactSupport.mul_left
  have eq : ⇑(S (r/2) u - S r u) = fun z => ∫ y, b r⁻¹ (z,y) * u y := by
    funext z
    change S (r/2) u z - S r u z = _
    rw [he _ (half_pos hr), he _ hr,← integral_sub (hint _ (half_pos hr) _) (hint _ hr _)]
    simp_rw [← sub_mul,hd _ hr]
  rw [eq]
  simpa only [inv_inv] using h u A hA hu r⁻¹ (one_le_inv₀ hr |>.mpr hr') i hi x

theorem limitsOfBand (h : BandGoal) : Expected.limits := by
  apply limitsOfAnnular
  intro n m N U V P hn χ hc
  obtain ⟨f,g⟩ := h P hn _ (delta_annular hc)
  constructor
  · exact fun S hs => incrementOfBand (k := cut P χ) hs
      (fun _ hr => (cut_smooth P hc hr).continuous) (fun _ hr => band_eq P hn hc hr) f
  · intro D hd
    apply incrementOfBand (k := fun r z => cut P χ r z.swap) _
      (fun _ hr => (cut_smooth P hc hr).continuous.comp continuous_swap)
      (fun _ hr z => band_eq P hn hc hr z.swap) g
    intro r hr v y
    rw [hd r hr]
    exact integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)

end JointExpansions.AN19.FioLimits

namespace JointExpansions.AN19.FioLimits
open scoped ContDiff
open Shells
variable {n m l N M : ℕ} {U : Opens (E n)} {V : Opens (E m)} {W : Opens (E l)}
set_option maxHeartbeats 900000

open private jets jets.mul jets.common partialSmooth permPartial asPartial boundedJets weightRatio
  from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PhaseShells

section Rays
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {A : Opens Z} {a : Z × E N → ℂ} {μ : ℝ} {K : Set (Z × E N)}

def rays (K : Set (Z × E N)) : Set (Z × E N) :=
  {p | ∃ q ∈ K, ∃ R : ℝ, 1 ≤ R ∧ (q.1,R • q.2) = p}

lemma symbolRays (ha : phaseSymbol A μ a) (hk : IsCompact K)
    (hs : K ⊆ (A : Set Z) ×ˢ Set.univ) : phaseBounds (rays K) μ a := by
  intro v w
  obtain ⟨C,hC,h⟩ := ha.2 (Prod.fst '' K) (Set.image_subset_iff.mpr fun _ h => (hs h).1)
    (hk.image continuous_fst) v w
  refine ⟨C,hC,?_⟩
  rintro _ ⟨q,hq,_,_,rfl⟩
  exact h _ ⟨⟨q,hq,rfl⟩,trivial⟩

/-- On a compact patch disjoint from essential support, every symbol order works
    on the dilated patch. Use ordinary smoothness for frequencies of norm at most one. -/
lemma rapidRays (ha : phaseSymbol A μ a) (hk : IsCompact K)
    (hs : K ⊆ (A : Set Z) ×ˢ {t | t ≠ 0})
    (he : ∀ p ∈ K, p ∉ phaseEssentialSupport a) (s : ℝ) : phaseBounds (rays K) s a := by
  intro v w
  let l := v.map (fun x => (x,(0 : E N))) ++ w.map (fun t => ((0 : Z),t))
  let f := fun p => ‖partials l a p‖ / rho p.2 ^ (s - w.length)
  have hr (p : Z × E N) : 0 < rho p.2 ^ (s - w.length) :=
    Real.rpow_pos_of_pos (Real.sqrt_pos.mpr (by positivity)) _
  let B := (Prod.fst '' K) ×ˢ Metric.closedBall (0 : E N) 1
  have hb : IsCompact B := (hk.image continuous_fst).prod (isCompact_closedBall _ _)
  have hf : ContinuousOn f B := by
    have hsub : B ⊆ (A : Set Z) ×ˢ Set.univ := by
      rintro ⟨x,t⟩ ⟨⟨q,hq,rfl⟩,_⟩
      exact ⟨(hs hq).1,trivial⟩
    exact ((partialSmooth (A.isOpen.prod isOpen_univ) ha.1 l).continuousOn.mono hsub).norm.div
      ((show Continuous (fun p : Z × E N => rho p.2) by unfold rho; fun_prop
        ).continuousOn.rpow_const (fun p _ => Or.inl (Real.sqrt_pos.mpr (by positivity)).ne'))
      (fun p _ => (hr p).ne')
  obtain ⟨D,hD⟩ := hb.exists_bound_of_continuousOn hf
  have bound : ∃ C : ℝ, ∀ p ∈ rays K, f p ≤ C := by
    refine hk.induction_on (p := fun T => ∃ C : ℝ, ∀ p ∈ rays T, f p ≤ C) ?_ ?_ ?_ ?_
    · exact ⟨0,by simp [rays]⟩
    · rintro T L h ⟨C,hC⟩
      exact ⟨C,fun p ⟨q,hq,e⟩ => hC p ⟨q,h hq,e⟩⟩
    · rintro T L ⟨C,hC⟩ ⟨F,hF⟩
      refine ⟨max C F,?_⟩
      rintro p ⟨q,hq|hq,e⟩
      · exact (hC p ⟨q,hq,e⟩).trans (le_max_left _ _)
      · exact (hF p ⟨q,hq,e⟩).trans (le_max_right _ _)
    intro p hp
    obtain ⟨G,hG,hpG,hbG⟩ : ∃ G, PhaseCone G ∧ p ∈ G ∧
        ∀ r : ℝ, phaseBounds (G ∩ {q | 1 ≤ ‖q.2‖}) r a := by
      by_contra h
      exact he p hp ⟨(hs hp).2,h⟩
    obtain ⟨C,_,hC⟩ := hbG s v w
    refine ⟨K ∩ G,inter_mem_nhdsWithin _ (hG.1.mem_nhds hpG),max C D,?_⟩
    rintro _ ⟨q,⟨hq,hqG⟩,R,hR,rfl⟩
    by_cases e : 1 ≤ ‖R • q.2‖
    · exact ((div_le_iff₀ (hr _)).mpr
        (hC _ ⟨(hG.2 q hqG).2 R (zero_lt_one.trans_le hR),e⟩)).trans (le_max_left _ _)
    · exact (le_abs_self _).trans ((hD (q.1,R • q.2) ⟨⟨q,hq,rfl⟩,by simpa using (lt_of_not_ge e).le⟩).trans
        (le_max_right _ _))
  obtain ⟨C,hC⟩ := bound
  exact ⟨max C 0,le_max_right _ _,fun p hp =>
    (div_le_iff₀ (hr p)).mp ((hC p hp).trans (le_max_left _ _))⟩

def dil (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z] (N : ℕ) (R : ℝ) :
    Z × E N →L[ℝ] Z × E N :=
  (ContinuousLinearMap.fst ℝ _ _).prod (R • ContinuousLinearMap.snd ℝ _ _)

def renorm (a : Z × E N → ℂ) (s R : ℝ) := (R ^ (-s) : ℝ) • (a ∘ dil Z N R)

def dirs (v : List Z) (w : List (E N)) : List (Z × E N) :=
  v.map (fun z => (z,0)) ++ w.map (fun t => (0,t))

lemma renormDirs (ha : phaseSymbol A μ a) (s : ℝ) {R : ℝ} (hr : 0 < R)
    (v : List Z) (w : List (E N)) :
    Set.EqOn (partials (dirs v w) (renorm a s R))
      (fun q => (R ^ ((w.length : ℝ)-s) : ℝ) • partials (dirs v w) a (dil Z N R q))
      ((A : Set Z) ×ˢ Set.univ) := by
  have ho := A.isOpen.prod (isOpen_univ (X := E N))
  have prepend {l : List (Z × E N)} {c : ℝ}
      (e : Set.EqOn (partials l (renorm a s R))
        (fun q => c • partials l a (dil Z N R q)) ((A : Set Z) ×ˢ Set.univ))
      (p : Z × E N) {q} (hq : q ∈ (A : Set Z) ×ˢ Set.univ) :
      partials (p::l) (renorm a s R) q =
      c • fderiv ℝ (partials l a) (dil Z N R q) (dil Z N R p) := by
    have h := ((partialSmooth ho ha.1 l).contDiffAt (ho.mem_nhds
      (show dil Z N R q ∈ (A : Set Z) ×ˢ Set.univ from ⟨hq.1,trivial⟩))).differentiableAt (by simp)
    exact DFunLike.congr_fun (((h.hasFDerivAt.comp q (dil Z N R).hasFDerivAt).const_smul c
      ).congr_of_eventuallyEq ((ho.eventually_mem hq).mono fun _ h' => e h')).fderiv p
  induction v with
  | cons z v ih =>
    intro q hq
    have e := prepend ih (z,0) hq
    rw [show dil Z N R (z,0) = (z,0) by simp [dil]] at e
    exact e
  | nil =>
    induction w with
    | nil => intro q hq; simp [dirs,renorm,partials]
    | cons t w ih =>
      intro q hq
      have e := prepend ih (0,t) hq
      rw [show dil Z N R (0,t) = R • ((0 : Z),t) by simp [dil,Prod.smul_mk],
        map_smul,smul_smul,← Real.rpow_add_one hr.ne'] at e
      simp only [List.length_cons,Nat.cast_add,Nat.cast_one,add_sub_right_comm]
      exact e

/-- Rescaling on a product base, also for a symbol order valid only on the chosen rays. -/
lemma rescaledJets [CompleteSpace Z] (ha : phaseSymbol A μ a)
    (hk : IsCompact K) (hs : K ⊆ (A : Set Z) ×ˢ {t | t ≠ 0}) {s : ℝ}
    (hb : phaseBounds (rays K) s a) {ι : Type} {r : ι → ℝ} (hr : ∀ i, 1 ≤ r i)
    (d : ℕ) : jets K d (fun i => renorm a s (r i)) := by
  have ho := A.isOpen.prod (isOpen_univ (X := E N))
  let g := fun i => renorm a s (r i)
  have hg (i) : ContDiffOn ℝ ∞ (g i) ((A : Set Z) ×ˢ Set.univ) :=
    contDiffOn_const.smul (ha.1.comp (dil Z N (r i)).contDiff.contDiffOn
      (fun _ h => ⟨h.1,trivial⟩))
  let J := ι × K
  let p := fun i : J => i.2.val
  have hp (i : J) : p i ∈ (A : Set Z) ×ˢ Set.univ := ⟨(hs i.2.property).1,trivial⟩
  have mixed (v : List Z) (w : List (E N)) :
      ∃ C : ℝ, ∀ i : J, ‖partials (dirs v w) (g i.1) (p i)‖ ≤ C := by
    obtain ⟨B,hB,h⟩ := hb v w
    let F := fun q : Z × E N => ((0 : E 0),q.2)
    obtain ⟨C,hC⟩ := weightRatio (hk.image (show Continuous F by unfold F; fun_prop))
      (by rintro _ ⟨q,hq,rfl⟩; exact (hs hq).2) (s - w.length)
    refine ⟨B*C,fun i => ?_⟩
    have hR := zero_lt_one.trans_le (hr i.1)
    have e := hC _ (hr i.1) (F (p i)) ⟨p i,i.2.property,rfl⟩
    have h' := h (dil Z N (r i.1) (p i)) ⟨p i,i.2.property,_,hr i.1,rfl⟩
    unfold g
    rw [renormDirs ha s hR v w (hp i), norm_smul,Real.norm_of_nonneg (Real.rpow_nonneg hR.le _)]
    apply (mul_le_mul_of_nonneg_left h' (Real.rpow_nonneg hR.le _)).trans
    rw [Real.div_rpow (show 0 ≤ rho _ from Real.sqrt_nonneg _) hR.le] at e
    rw [← neg_sub,Real.rpow_neg hR.le,mul_comm,mul_assoc,← div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left e hB
  have allDirs (l : List (Z × E N)) (v : List Z) (w : List (E N)) :
      ∃ C : ℝ, ∀ i : J, ‖partials (l ++ dirs v w) (g i.1) (p i)‖ ≤ C := by
    induction l generalizing v w with
    | nil => exact mixed v w
    | cons z l ih =>
      obtain ⟨B,hB⟩ := ih (z.1::v) w
      obtain ⟨C,hC⟩ := ih v (z.2::w)
      refine ⟨B+C,fun i => ?_⟩
      have move (x : Z × E N) (b c : List (Z × E N)) :=
        permPartial ho (hg i.1) (List.perm_middle (a := x) (l₁ := b) (l₂ := c)).symm (hp i)
      change ‖fderiv ℝ (partials (l ++ dirs v w) (g i.1)) (p i) z‖ ≤ _
      rw [show z = (z.1,(0 : E N)) + ((0 : Z),z.2) by simp,map_add]
      apply (norm_add_le _ _).trans
      apply add_le_add
      · exact (congrArg norm (move (z.1,0) l (dirs v w))).trans_le (hB i)
      · have e := move (0,z.2) (l ++ v.map (fun x => (x,0))) (w.map (fun t => (0,t)))
        simp only [List.append_assoc] at e
        exact (congrArg norm e).trans_le (hC i)
  intro j _
  obtain ⟨C,hC⟩ := boundedJets (fun i : J => iteratedFDeriv ℝ j (g i.1) (p i)) (by
    intro v
    obtain ⟨C,hC⟩ := allDirs (List.ofFn v) [] []
    refine ⟨C,fun i => ?_⟩
    exact (congrArg norm (asPartial ho (hg i.1) v (hp i))).trans_le
      (by simpa [dirs] using hC i))
  exact ⟨max C 0,le_max_right _ _,fun i q hq =>
    (hC (i,⟨q,hq⟩)).trans (le_max_left _ _)⟩

end Rays

section Integrals
variable {X Y F : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  (ν : Measure Y) [IsLocallyFiniteMeasure ν]

def integrate (g : X × Y → F) (x : X) := ∫ y, g (x,y) ∂ν

def dx (g : X × Y → F) (z : X × Y) :=
  (fderiv ℝ g z).comp (ContinuousLinearMap.inl ℝ X Y)

omit [MeasurableSpace Y] [BorelSpace Y] [CompleteSpace F] in
lemma dxSmooth {g : X × Y → F} (h : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (dx g) :=
  (h.fderiv_right (by simp)).clm_comp contDiff_const

omit [MeasurableSpace Y] [BorelSpace Y] [CompleteSpace F] in
lemma dxSupp {g : X × Y → F} : tsupport (dx g) ⊆ tsupport g := by
  apply Set.Subset.trans _ (tsupport_fderiv_subset ℝ)
  apply closure_mono
  intro z hz e
  exact hz (by simp [dx,show fderiv ℝ g z = 0 from e])

omit [MeasurableSpace Y] [BorelSpace Y] [CompleteSpace F] [NormedSpace ℝ X] [NormedSpace ℝ Y] [NormedSpace ℝ F] in
lemma sliceSupport {g : X × Y → F} {K : Set (X × Y)} (hk : IsCompact K)
    (h : tsupport g ⊆ K) (x : X) : HasCompactSupport (fun y => g (x,y)) :=
  HasCompactSupport.of_support_subset_isCompact (hk.image continuous_snd)
    (fun y hy => ⟨(x,y),h (subset_tsupport _ hy),rfl⟩)

omit [NormedSpace ℝ X] [NormedSpace ℝ Y] [NormedSpace ℝ F] [CompleteSpace F] in
lemma sliceInt {g : X × Y → F} (hg : Continuous g) (hc : HasCompactSupport g) (x : X) :
    Integrable (fun y => g (x,y)) ν :=
  (hg.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
    (sliceSupport hc.isCompact Set.Subset.rfl x)

omit [CompleteSpace F] in
lemma integrateDeriv {g : X × Y → F} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (x : X) : HasFDerivAt (integrate ν g) (integrate ν (dx g) x) x := by
  have hd := dxSmooth hg
  have hk : HasCompactSupport (dx g) :=
    hc.of_isClosed_subset (isClosed_tsupport _) dxSupp
  obtain ⟨C,hC⟩ := hd.continuous.bounded_above_of_compact_support hk
  let S := Prod.snd '' tsupport (dx g)
  have hs : IsCompact S := hk.isCompact.image continuous_snd
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun x y => g (x,y)) (F' := fun x y => dx g (x,y))
    (s := Set.univ) (bound := S.indicator (fun _ => C)) univ_mem
    (Eventually.of_forall fun z => (sliceInt ν hg.continuous hc z).aestronglyMeasurable)
    (sliceInt ν hg.continuous hc x) (sliceInt ν hd.continuous hk x).aestronglyMeasurable
    ?_ ((integrableOn_const hs.measure_lt_top.ne).integrable_indicator hs.measurableSet) ?_
  · refine Eventually.of_forall fun y z _ => ?_
    by_cases h : y ∈ S
    · rw [Set.indicator_of_mem h]; exact hC _
    rw [Set.indicator_of_notMem h,image_eq_zero_of_notMem_tsupport
      (fun ht => h ⟨(z,y),ht,rfl⟩),norm_zero]
  · exact Eventually.of_forall fun y z _ =>
      (hg.differentiable (by simp) (z,y)).hasFDerivAt.comp z (hasFDerivAt_prodMk_left z y)

lemma integrateSmooth {g : X × Y → F} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    ContDiff ℝ ∞ (integrate ν g) := by
  apply contDiff_infty.mpr
  intro j
  induction j generalizing F with
  | zero =>
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr
      fun x => (integrateDeriv ν hg hc x).continuousAt)
  | succ j ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    refine ⟨fun x => (integrateDeriv ν hg hc x).differentiableAt,by simp,?_⟩
    rw [show fderiv ℝ (integrate ν g) = integrate ν (dx g) from
      funext fun x => (integrateDeriv ν hg hc x).fderiv]
    exact ih (dxSmooth hg) (hc.of_isClosed_subset (isClosed_tsupport _) dxSupp)

omit [MeasurableSpace Y] [BorelSpace Y] [CompleteSpace F] in
lemma pullLinear {g : X → F} (hg : ContDiff ℝ ∞ g) (L : Y →L[ℝ] X) (j : ℕ) (y : Y) :
    ‖iteratedFDeriv ℝ j (g ∘ L) y‖ ≤ ‖iteratedFDeriv ℝ j g (L y)‖ * ‖L‖ ^ j := by
  rw [L.iteratedFDeriv_comp_right hg y (by simp)]
  simpa using (iteratedFDeriv ℝ j g (L y)).norm_compContinuousLinearMap_le (fun _ => L)

omit [MeasurableSpace Y] [BorelSpace Y] [CompleteSpace F] in
lemma sliceJet {g : X × Y → F} (hg : ContDiff ℝ ∞ g) (x : X) (j : ℕ) (y : Y) :
    ‖iteratedFDeriv ℝ j (fun t => g (x,t)) y‖ ≤ ‖iteratedFDeriv ℝ j g (x,y)‖ := by
  let L := ContinuousLinearMap.inr ℝ X Y
  have hL : ‖L‖ ≤ 1 := by
    apply L.opNorm_le_bound zero_le_one
    intro u
    simp [L,Prod.norm_def]
  have eq : (fun t => g (x,t)) = (fun p => g ((x,0) + p)) ∘ L := by
    funext z; simp [L]
  rw [eq]
  have e := pullLinear (g := fun p => g ((x,0) + p)) (hg.comp (contDiff_const.add contDiff_id)) L j y
  rw [iteratedFDeriv_comp_add_left] at e
  apply e.trans
  rw [show (x, (0 : Y)) + L y = (x,y) by simp [L]]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hL)

end Integrals


section Family
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {K : Set Z}
  {ι : Type} {r : ι → ℝ} {f : ι → Z → ℂ} {φ : Z → ℝ} {j : ℕ}

lemma fixedJets (hk : IsCompact K) {b : Z → ℂ} (hb : ContDiff ℝ ∞ b) :
    jets K j (fun _ : ι => b) := by
  intro i _
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn
    (hb.continuous_iteratedFDeriv (m := i) (by simp)).continuousOn
  exact ⟨max C 0,le_max_right _ _,fun _ p hp => (hC p hp).trans (le_max_left _ _)⟩

lemma mulJets {g : ι → Z → ℂ}
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) (hg : ∀ i, ContDiff ℝ ∞ (g i))
    (h : jets K j f) (h' : jets K j g) : jets K j (fun i p => f i p * g i p) :=
  jets.mul h h' isOpen_univ (Set.subset_univ _) (fun i => (hf i).contDiffOn)
    (fun i => (hg i).contDiffOn)

def waveAmp (φ : Z → ℝ) (R : ℝ) (b : Z → ℂ) (p : Z) :=
  Complex.exp (Complex.I * R * (φ p : ℂ)) * b p

lemma waveSmooth (hp : ContDiff ℝ ∞ φ) (R : ℝ) {b : Z → ℂ} (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (waveAmp φ R b) :=
  (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hp)).cexp.mul hb

/-- Amplitude produced by a directional derivative after dividing by the frequency. -/
def transportAmp (φ : Z → ℝ) (v : Z) (R : ℝ) (b : Z → ℂ) :=
  R⁻¹ • (fun p => fderiv ℝ b p v) +
  fun p => (Complex.I * (fderiv ℝ φ p v : ℂ)) * b p

lemma transportSmooth (hp : ContDiff ℝ ∞ φ) (v : Z) (R : ℝ) {b : Z → ℂ}
    (hb : ContDiff ℝ ∞ b) : ContDiff ℝ ∞ (transportAmp φ v R b) :=
  (contDiff_const.smul ((hb.fderiv_right (by simp)).clm_apply contDiff_const)).add
    ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
      ((hp.fderiv_right (by simp)).clm_apply contDiff_const))).mul hb)

lemma transportSupp (φ : Z → ℝ) (v : Z) (R : ℝ) (b : Z → ℂ) :
    tsupport (transportAmp φ v R b) ⊆ tsupport b := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro p h
  by_contra hn
  have e := image_eq_zero_of_notMem_tsupport (fun h => hn (tsupport_fderiv_subset ℝ h))
  apply h
  simp [transportAmp,e,image_eq_zero_of_notMem_tsupport hn]

lemma waveDeriv (hp : ContDiff ℝ ∞ φ) {b : Z → ℂ} (hb : ContDiff ℝ ∞ b)
    (v p : Z) {R : ℝ} (hr : 0 < R) :
    fderiv ℝ (waveAmp φ R b) p v = R • waveAmp φ R (transportAmp φ v R b) p := by
  have h := (((Complex.ofRealCLM.hasFDerivAt.comp p
    (hp.differentiable (by simp) p).hasFDerivAt).const_mul (Complex.I * R)).cexp.mul
      (hb.differentiable (by simp) p).hasFDerivAt).fderiv
  change fderiv ℝ ((fun q => Complex.exp (Complex.I * R *
    (Complex.ofRealCLM ∘ φ) q)) * b) p v = _
  rw [h]
  simp only [add_apply,smul_apply,
    ContinuousLinearMap.comp_apply,Complex.ofRealCLM_apply,smul_eq_mul,
    Function.comp_apply,waveAmp,transportAmp,Pi.add_apply,Pi.smul_apply,Complex.real_smul,
    Complex.ofReal_inv]
  have : (R : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  field_simp

lemma transportJets (hp : ContDiff ℝ ∞ φ) (hk : IsCompact K)
    (hr : ∀ i, 1 ≤ r i) (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (h : jets K (j+1) f) (v : Z) :
    jets K j (fun i => transportAmp φ v (r i) (f i)) := by
  let b := fun p => Complex.I * (fderiv ℝ φ p v : ℂ)
  have hb : ContDiff ℝ ∞ b := contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
    ((hp.fderiv_right (by simp)).clm_apply contDiff_const))
  have h' := mulJets (fun _ : ι => hb) hf (fixedJets hk hb) h
  intro l hl
  obtain ⟨B,hB,hb'⟩ := h' l (by omega)
  obtain ⟨C,hC,hc⟩ := h (l+1) (by omega)
  refine ⟨‖v‖*C+B,by positivity,fun i p hq => ?_⟩
  have hd : ContDiff ℝ ∞ (fun p => fderiv ℝ (f i) p v) :=
    ((hf i).fderiv_right (by simp)).clm_apply contDiff_const
  have e := norm_iteratedFDeriv_clm_apply_const (c := v)
    (((hf i).fderiv_right (m := ∞) (by simp)).contDiffAt (x := p)) (n := l) (by simp)
  rw [norm_iteratedFDeriv_fderiv] at e
  change ‖iteratedFDeriv ℝ l ((fun p => (r i)⁻¹ • fderiv ℝ (f i) p v) + (fun p => b p * f i p)) p‖ ≤ _
  rw [iteratedFDeriv_add ((hd.const_smul (r i)⁻¹).of_le (by simp))
    ((hb.mul (hf i)).of_le (by simp)),Pi.add_apply,iteratedFDeriv_const_smul_apply'
    (hd.of_le (by simp)).contDiffAt]
  apply (norm_add_le _ _).trans
  apply add_le_add _ (hb' i p hq)
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (zero_le_one.trans (hr i)))]
  exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (hr i))).trans
    (e.trans (mul_le_mul_of_nonneg_left (hc i p hq) (norm_nonneg v)))

end Family


section Parametric
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
  [FiniteDimensional ℝ Y] (ν : Measure Y) [ν.IsAddHaarMeasure]
  {K : Set (X × Y)} {φ : X × Y → ℝ}
  {ι : Type} {r : ι → ℝ} {f : ι → X × Y → ℂ}

def Lower (K : Set (X × Y)) (φ : X × Y → ℝ) (M : ℕ) :=
  M = 0 ∨ ∃ c : ℝ, 0 < c ∧ ∀ p ∈ K,
    c ≤ ‖(fderiv ℝ φ p).comp (ContinuousLinearMap.inr ℝ X Y)‖

lemma sliceDecay (hp : ContDiff ℝ ∞ φ) (hk : IsCompact K) (hl : Lower K φ M)
    (hr : ∀ i, 1 ≤ r i) (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hs : ∀ i, tsupport (f i) ⊆ K) (hb : jets K M f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i x,
      ‖integrate ν (waveAmp φ (r i) (f i)) x‖ ≤ C * ((r i)^M)⁻¹ := by
  have hK := hk.image continuous_snd
  rcases hl with rfl|⟨c,hc,hc'⟩
  · obtain ⟨C,hC,h⟩ := hb 0 le_rfl
    refine ⟨C * ν.real (Prod.snd '' K),by positivity,fun i x => ?_⟩
    rw [pow_zero,inv_one,mul_one,integrate]
    have hz (y : Y) (hy : (x,y) ∉ K) : waveAmp φ (r i) (f i) (x,y) = 0 := by
      simp [waveAmp,image_eq_zero_of_notMem_tsupport (fun h => hy (hs i h))]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Prod.snd '' K)
      (fun y h => hz y (fun ht => h ⟨(x,y),ht,rfl⟩))]
    apply norm_setIntegral_le_of_norm_le_const hK.measure_lt_top
    intro y _
    by_cases e : (x,y) ∈ K
    · simpa [waveAmp,Complex.norm_exp] using h i _ e
    rwa [hz y e,norm_zero]
  obtain ⟨B,hB⟩ := jets.common hb
  have b (j : ℕ) := hk.exists_bound_of_continuousOn
    (hp.continuous_iteratedFDeriv (m := j) (by simp)).continuousOn
  choose D hD using b
  obtain ⟨A,hA⟩ := ((Set.finite_Iic (M+1)).image D).bddAbove
  obtain ⟨C,hC,h⟩ := uniformIBP ν hK M c (max A B) hc
  refine ⟨C,hC,fun i x => ?_⟩
  have inc : tsupport (fun y => f i (x,y)) ⊆ {y | (x,y) ∈ K} :=
    (tsupport_comp_subset_preimage (f i) (continuous_const.prodMk continuous_id)).trans
      (Set.preimage_mono (hs i))
  refine h (fun y => φ (x,y)) (fun y => f i (x,y)) Set.univ isOpen_univ
    (hp.comp (contDiff_const.prodMk contDiff_id)).contDiffOn
    ((hf i).comp (contDiff_const.prodMk contDiff_id))
    (fun y hy => ⟨(x,y),inc hy,rfl⟩) ?_ (r i) (hr i)
  intro y hy
  refine ⟨trivial,?_,?_,?_⟩
  · erw [((hp.differentiable (by simp) (x,y)).hasFDerivAt.comp y
      (hasFDerivAt_prodMk_right x y)).fderiv]
    exact hc' _ (inc hy)
  · intro j hj
    exact (sliceJet hp x j y).trans ((hD j _ (inc hy)).trans
      ((hA (Set.mem_image_of_mem D (show j ∈ Set.Iic (M+1)
        from hj))).trans (le_max_left _ _)))
  · intro j hj
    exact (sliceJet (hf i) x j y).trans ((hB i _ (inc hy) j hj).trans (le_max_right _ _))

omit [NormedSpace ℝ X] [NormedSpace ℝ Y] [MeasurableSpace Y] [BorelSpace Y] [FiniteDimensional ℝ Y] in
lemma waveCompact {g : X × Y → ℂ} (hk : IsCompact K) (hs : tsupport g ⊆ K) (φ : X × Y → ℝ)
    (R : ℝ) : HasCompactSupport (waveAmp φ R g) :=
  hk.of_isClosed_subset (isClosed_tsupport _) (tsupport_mul_subset_right.trans hs)

lemma integralTransport (hp : ContDiff ℝ ∞ φ) (hk : IsCompact K)
    {g : X × Y → ℂ} (hg : ContDiff ℝ ∞ g) (hs : tsupport g ⊆ K) {R : ℝ} (hr : 0 < R)
    (v : X) :
    (fun x => fderiv ℝ (integrate ν (waveAmp φ R g)) x v) =
    R • integrate ν (waveAmp φ R (transportAmp φ (v,0) R g)) := by
  have h := waveSmooth hp R hg
  have H := waveCompact hk hs φ R
  have hdx : HasCompactSupport (dx (waveAmp φ R g)) :=
    H.of_isClosed_subset (isClosed_tsupport _) dxSupp
  funext x
  rw [(integrateDeriv ν h H x).fderiv,Pi.smul_apply,integrate,integrate,
    ContinuousLinearMap.integral_apply (sliceInt ν (dxSmooth h).continuous hdx x),
    ← integral_smul]
  exact integral_congr_ae (Eventually.of_forall fun y => waveDeriv hp hg (v,0) (x,y) hr)

/-- Integration by parts in the second variable gains M powers. Each of the j
    derivatives in the first variable costs at most one power. -/
lemma parametricDecay [CompleteSpace X] (hp : ContDiff ℝ ∞ φ) (hk : IsCompact K)
    (hl : Lower K φ M) (hr : ∀ i, 1 ≤ r i)
    (j : ℕ) (hf : ∀ i, ContDiff ℝ ∞ (f i)) (hs : ∀ i, tsupport (f i) ⊆ K)
    (hb : jets K (M+j) f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i x,
      ‖iteratedFDeriv ℝ j (integrate ν (waveAmp φ (r i) (f i))) x‖ ≤
        C * (r i)^j * ((r i)^M)⁻¹ := by
  induction j generalizing f with
  | zero =>
    obtain ⟨C,hC,h⟩ := sliceDecay ν hp hk hl hr hf hs hb
    exact ⟨C,hC,fun i x => by simpa using h i x⟩
  | succ j ih =>
    let F := fun i => integrate ν (waveAmp φ (r i) (f i))
    have hF (i) : ContDiff ℝ ∞ (F i) :=
      integrateSmooth ν (waveSmooth hp _ (hf i)) (waveCompact hk (hs i) _ _)
    let D := fun i => (r i)^M / (r i)^(j+1)
    obtain ⟨B,hB⟩ := boundedJets (fun p : ι × X =>
      D p.1 • iteratedFDeriv ℝ (j+1) (F p.1) p.2) (by
      intro v
      let w := v (Fin.last j)
      let g := fun i => transportAmp φ (w,0) (r i) (f i)
      have hg (i) : ContDiff ℝ ∞ (g i) := transportSmooth hp _ _ (hf i)
      have ht (i) : tsupport (g i) ⊆ K := (transportSupp _ _ _ _).trans (hs i)
      obtain ⟨C,hC,h⟩ := ih hg ht (transportJets hp hk hr hf hb (w,0))
      refine ⟨C * ∏ a, ‖Fin.init v a‖,?_⟩
      rintro ⟨i,x⟩
      have hR := zero_lt_one.trans_le (hr i)
      let G := integrate ν (waveAmp φ (r i) (g i))
      have hG : ContDiff ℝ ∞ G :=
        integrateSmooth ν (waveSmooth hp _ (hg i)) (waveCompact hk (ht i) _ _)
      let L := ContinuousLinearMap.apply ℝ ℂ w
      have e : L ∘ fderiv ℝ (F i) = r i • G :=
        integralTransport ν hp hk (hf i) (hs i) hR w
      have e' := L.iteratedFDeriv_comp_left
        (((hF i).fderiv_right (m := ∞) (by simp)).contDiffAt (x := x)) (i := j) (by simp)
      rw [e,iteratedFDeriv_const_smul_apply (hG.of_le (by simp)).contDiffAt] at e'
      have he : iteratedFDeriv ℝ (j+1) (F i) x v =
          r i • iteratedFDeriv ℝ j G x (Fin.init v) := by
        rw [iteratedFDeriv_succ_apply_right]
        exact (DFunLike.congr_fun e' (Fin.init v)).symm
      change ‖(D i • iteratedFDeriv ℝ (j+1) (F i) x) v‖ ≤ _
      rw [smul_apply,he,norm_smul,norm_smul,
        Real.norm_of_nonneg hR.le,Real.norm_of_nonneg (show 0 ≤ D i by unfold D; positivity)]
      have le := (iteratedFDeriv ℝ j G x).le_opNorm (Fin.init v)
      have he' := le.trans (mul_le_mul_of_nonneg_right (h i x) (by positivity))
      apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he' hR.le)
        (show 0 ≤ D i by unfold D; positivity)).trans
      unfold D
      exact le_of_eq (by field_simp; ring))
    refine ⟨max B 0,le_max_right _ _,fun i x => ?_⟩
    have hR := zero_lt_one.trans_le (hr i)
    have e : ‖D i • iteratedFDeriv ℝ (j+1) (F i) x‖ ≤ max B 0 :=
      (hB (i,x)).trans (le_max_left _ _)
    rw [norm_smul,Real.norm_of_nonneg (show 0 ≤ D i by unfold D; positivity)] at e
    unfold D F at e
    field_simp at e ⊢
    exact e

end Parametric


section Packed
variable {d : ℕ} (P : Patch U V N) {ψ : E N → ℂ}
  {b : BaseFreq n m N → ℂ} {K : Set (BaseFreq n m N)}

lemma extendedPhase (hk : IsCompact K) (hs : K ⊆ P.Ω) :
    ∃ φ : BaseFreq n m N → ℝ, ContDiff ℝ ∞ φ ∧ ∀ q ∈ K, φ =ᶠ[𝓝 q] P.φ := by
  have ho := P.rep.2.1.1.1.1
  obtain ⟨T,hT,hkT,hcl⟩ := normal_exists_closure_subset hk.isClosed ho hs
  obtain ⟨W,hW,hkW,hw⟩ := normal_exists_closure_subset hk.isClosed hT hkT
  obtain ⟨g,hg,_,he,hg'⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    hT isClosed_closure hw
  refine ⟨fun p => g p * P.φ p,contDiff_iff_contDiffAt.mpr ?_,?_⟩
  · intro q
    by_cases h : q ∈ closure T
    · exact hg.contDiffAt.mul (P.rep.2.1.1.2.1.contDiffAt (ho.mem_nhds (hcl h)))
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds h] with p hp
    have hz : g p = 0 := image_eq_zero_of_notMem_tsupport (by rwa [tsupport,he])
    simp [hz]
  · intro q hq
    filter_upwards [hW.mem_nhds (hkW hq)] with p hp
    simp [(hg' p).mp (subset_closure hp)]

def normalizedWeight (ψ : E N → ℂ) (b : BaseFreq n m N → ℂ) (s R : ℝ)
    (q : BaseFreq n m N) := renorm P.a s R q * (ψ q.2 * b q)

lemma weightSupp (s R : ℝ) :
    tsupport (normalizedWeight P ψ b s R) ⊆ tsupport (shellWeight P ψ R) ∩ tsupport b := by
  apply closure_minimal _ ((isClosed_tsupport _).inter (isClosed_tsupport _))
  intro q h
  change (R ^ (-s) : ℝ) • P.a (q.1,R • q.2) * (ψ q.2 * b q) ≠ 0 at h
  refine ⟨subset_tsupport _ ?_,subset_tsupport _ (right_ne_zero_of_mul (right_ne_zero_of_mul h))⟩
  change P.a (q.1,R • q.2) * ψ q.2 ≠ 0
  intro e
  apply h
  rw [smul_mul_assoc,← mul_assoc,e,zero_mul,smul_zero]

lemma weightSmooth (hp : annular ψ) (hb : ContDiff ℝ ∞ b) (s : ℝ) {R : ℝ} (hr : 0 < R) :
    ContDiff ℝ ∞ (normalizedWeight P ψ b s R) := by
  obtain ⟨T,hs,_,ht⟩ := commonShell P hp
  rw [contDiff_iff_contDiffAt]
  intro q
  by_cases h : q ∈ tsupport (normalizedWeight P ψ b s R)
  · have hq := hs (ht R hr (weightSupp P s R h).1)
    have ha := P.rep.2.2.2.1.1.1.contDiffAt
      (((rectangle U V).isOpen.prod isOpen_univ).mem_nhds
        (show dil (E n × E m) N R q ∈ (rectangle U V : Set _) ×ˢ Set.univ
          from ⟨(P.rep.1 hq).1,trivial⟩))
    exact (contDiffAt_const.smul (ha.comp q (dil (E n × E m) N R).contDiff.contDiffAt)).mul
      ((hp.1.comp contDiff_snd).mul hb).contDiffAt
  exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    (notMem_tsupport_iff_eventuallyEq.mp h)

lemma weightJets (hp : annular ψ) (hb : ContDiff ℝ ∞ b) (hk : IsCompact K)
    (hs : K ⊆ P.Ω) {s : ℝ} (h : phaseBounds (rays K) s P.a)
    {ι : Type} {r : ι → ℝ} (hr : ∀ i, 1 ≤ r i) (j : ℕ) :
    jets K j (fun i => normalizedWeight P ψ b s (r i)) := by
  have sub : K ⊆ (rectangle U V : Set _) ×ˢ {t | t ≠ 0} :=
    fun p hp => ⟨(P.rep.1 (hs hp)).1,(P.rep.2.1.1.1.2 p (hs hp)).1⟩
  have h' := rescaledJets P.rep.2.2.2.1.1 hk sub h hr j
  have hd := (hp.1.comp (contDiff_snd (E := E n × E m))).mul hb
  exact jets.mul h' (fixedJets hk hd) ((rectangle U V).isOpen.prod isOpen_univ)
    (fun _ hx => ⟨(sub hx).1,trivial⟩)
    (fun i => contDiffOn_const.smul (P.rep.2.2.2.1.1.1.comp
      (dil (E n × E m) N (r i)).contDiff.contDiffOn (fun _ hx => ⟨hx.1,trivial⟩)))
    (fun _ => hd.contDiffOn)

abbrev Packed (l d N : ℕ) := E l × E d × E N

def pack (N : ℕ) (e : (E l × E d) ≃L[ℝ] (E n × E m)) :
    Packed l d N ≃L[ℝ] BaseFreq n m N :=
  (ContinuousLinearEquiv.prodAssoc ℝ _ _ _).symm.trans
    (e.prodCongr (ContinuousLinearEquiv.refl ℝ (E N)))

def inputMap (l d N : ℕ) : Packed l d N →L[ℝ] E d :=
  (ContinuousLinearMap.fst ℝ (E d) (E N)).comp (ContinuousLinearMap.snd ℝ _ _)

lemma pullJets {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {ι : Type} {f : ι → X → ℂ}
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) {j : ℕ} {T : Set X} {S : Set Y}
    (h : jets T j f) (L : Y →L[ℝ] X) (hL : Set.MapsTo L S T) :
    jets S j (fun i => f i ∘ L) := by
  intro a ha
  obtain ⟨C,hC,hb⟩ := h a ha
  exact ⟨C * ‖L‖ ^ a,by positivity,fun i y hy => (pullLinear (hf i) L a y).trans
    (mul_le_mul_of_nonneg_right (hb i _ (hL hy)) (by positivity))⟩

variable (e : (E l × E d) ≃L[ℝ] (E n × E m))

def packedAmp (ψ : E N → ℂ) (b : BaseFreq n m N → ℂ) (s R : ℝ) (u : E d → ℂ)
    (p : Packed l d N) := normalizedWeight P ψ b s R (pack N e p) * u p.2.1

lemma packedSmooth (hp : annular ψ) (hb : ContDiff ℝ ∞ b) (s : ℝ) {R : ℝ} (hr : 0 < R)
    {u : E d → ℂ} (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (packedAmp P e ψ b s R u) :=
  ((weightSmooth P hp hb s hr).comp (pack N e).contDiff).mul
    (hu.comp (inputMap l d N).contDiff)

lemma packedSupp (s R : ℝ) (u : E d → ℂ)
    (h : tsupport (shellWeight P ψ R) ∩ tsupport b ⊆ K) :
    tsupport (packedAmp P e ψ b s R u) ⊆ (pack N e) ⁻¹' K := by
  exact tsupport_mul_subset_left.trans ((tsupport_comp_subset_preimage
    (normalizedWeight P ψ b s R) (pack N e).continuous).trans
      (Set.preimage_mono ((weightSupp P s R).trans h)))

lemma packedJets (hp : annular ψ) (hb : ContDiff ℝ ∞ b) (hk : IsCompact K)
    (hs : K ⊆ P.Ω) {s : ℝ} (h : phaseBounds (rays K) s P.a)
    {ι : Type} {r : ι → ℝ} (hr : ∀ i, 1 ≤ r i) {j : ℕ}
    {u : ι → E d → ℂ} (hu : ∀ i, ContDiff ℝ ∞ (u i)) (hj : jets Set.univ j u) :
    jets ((pack N e) ⁻¹' K) j (fun i => packedAmp P e ψ b s (r i) (u i)) := by
  have hw := fun i => weightSmooth P hp hb s (zero_lt_one.trans_le (hr i))
  exact mulJets (fun i => (hw i).comp (pack N e).contDiff)
    (fun i => (hu i).comp (inputMap l d N).contDiff)
    (pullJets hw (weightJets P hp hb hk hs h hr j) (pack N e).toContinuousLinearMap
      (fun _ hx => hx)) (pullJets hu hj (inputMap l d N) (fun _ _ => trivial))

end Packed

section Pieces
variable {d : ℕ} {T : Opens (E d)} (P : Patch U V N)
  (e : (E l × E d) ≃L[ℝ] (E n × E m))
  {ψ : E N → ℂ} {φ : BaseFreq n m N → ℝ} {b : BaseFreq n m N → ℂ}
  {K : Set (BaseFreq n m N)}

def prefactor (_P : Patch U V N) := phaseFactor (Module.finrank ℝ (E n × E m)) N

def part (ψ : E N → ℂ) (φ : BaseFreq n m N → ℝ) (b : BaseFreq n m N → ℂ)
    (R : ℝ) (u : E d → ℂ) :=
  (prefactor P * (R : ℂ)^N) • integrate volume
    (waveAmp (φ ∘ pack N e) R (packedAmp P e ψ b 0 R u))

lemma partScale (ψ : E N → ℂ) (φ : BaseFreq n m N → ℝ) (b : BaseFreq n m N → ℂ)
    (s : ℝ) {A R : ℝ} (hA : 0 < A) (hR : 0 < R) (u : E d → ℂ) :
    part P e ψ φ b R u =
      (prefactor P * (R : ℂ)^N * (R ^ s : ℝ) * A) • integrate volume
        (waveAmp (φ ∘ pack N e) R (packedAmp P e ψ b s R (A⁻¹ • u))) := by
  funext x
  simp only [part,Pi.smul_apply,smul_eq_mul,integrate,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with p
  simp only [waveAmp,packedAmp,normalizedWeight,renorm,Pi.smul_apply,Complex.real_smul,
    neg_zero,Real.rpow_zero,Real.rpow_neg hR.le,Complex.ofReal_inv,Complex.ofReal_one]
  have ha : (A : ℂ) ≠ 0 := by exact_mod_cast hA.ne'
  have hr : ((R ^ s : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.rpow_pos_of_pos hR s).ne'
  field_simp

lemma partSmooth (hp : annular ψ) (hφ : ContDiff ℝ ∞ φ) (hb : ContDiff ℝ ∞ b)
    {R : ℝ} (hR : 0 < R) {u : E d → ℂ} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (part P e ψ φ b R u) := by
  obtain ⟨K,_,hk,h⟩ := commonShell P hp
  exact (integrateSmooth volume (waveSmooth (hφ.comp (pack N e).contDiff) R
    (packedSmooth P e hp hb _ hR hu)) (waveCompact
      ((pack N e).toHomeomorph.isCompact_preimage.mpr hk)
      (packedSupp P e _ _ _ (fun _ ht => h R hR ht.1)) _ _)).const_smul (prefactor P * (R : ℂ)^N)

lemma powers {R s : ℝ} (hR : 1 ≤ R) (i : ℕ) (h : (N : ℝ) + s + i + 1 ≤ M) :
    R ^ N * R ^ s * R ^ i * (R ^ M)⁻¹ ≤ R⁻¹ := by
  have hr := zero_lt_one.trans_le hR
  have he := Real.rpow_le_rpow_of_exponent_le hR h
  rw [Real.rpow_add hr,Real.rpow_add hr,Real.rpow_add hr,Real.rpow_one,
    Real.rpow_natCast,Real.rpow_natCast,Real.rpow_natCast] at he
  rw [← div_eq_mul_inv,div_le_iff₀ (by positivity),inv_mul_eq_div,le_div_iff₀ hr]
  exact he

def Controlled (T : Opens (E d)) (j : ℕ) (F : ℝ → (E d → ℂ) → E l → ℂ) :=
  ∃ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : TestSpace T) A, 0 < A → Jets k A u →
    ∀ R : ℝ, 1 ≤ R → ∀ x, ‖iteratedFDeriv ℝ j (F R u) x‖ ≤ C*A*R⁻¹

lemma partBound (hp : annular ψ) (hφ : ContDiff ℝ ∞ φ) (hb : ContDiff ℝ ∞ b)
    (hk : IsCompact K) (hs : K ⊆ P.Ω)
    (hw : ∀ R : ℝ, 0 < R → tsupport (shellWeight P ψ R) ∩ tsupport b ⊆ K)
    {s : ℝ} (ha : phaseBounds (rays K) s P.a)
    (hl : Lower (pack N e ⁻¹' K) (φ ∘ pack N e) M)
    (j : ℕ) (h : (N : ℝ) + s + j + 1 ≤ M) :
    Controlled T j (part P e ψ φ b) := by
  let I := {p : ℝ × ℝ × TestSpace T // 1 ≤ p.1 ∧ 0 < p.2.1 ∧ Jets (M+j) p.2.1 p.2.2}
  let r := fun i : I => i.val.1
  let u := fun i : I => (i.val.2.1)⁻¹ • (⇑i.val.2.2)
  have hr (i : I) : 1 ≤ r i := i.property.1
  have hu (i : I) : ContDiff ℝ ∞ (u i) := i.val.2.2.contDiff.const_smul i.val.2.1⁻¹
  have hjet : jets Set.univ (M+j) u := by
    intro a ha
    refine ⟨1,zero_le_one,fun i p _ => ?_⟩
    unfold u
    rw [iteratedFDeriv_const_smul_apply (i.val.2.2.contDiff.of_le (by simp)).contDiffAt,
      norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr i.property.2.1.le),
      inv_mul_le_iff₀ i.property.2.1,mul_one]
    exact i.property.2.2 a ha p
  have hK := (pack N e).toHomeomorph.isCompact_preimage.mpr hk
  let F := fun i : I => packedAmp P e ψ b s (r i) (u i)
  have hf (i : I) : ContDiff ℝ ∞ (F i) :=
    packedSmooth P e hp hb s (zero_lt_one.trans_le (hr i)) (hu i)
  have ht (i : I) : tsupport (F i) ⊆ pack N e ⁻¹' K :=
    packedSupp P e s _ _ (hw _ (zero_lt_one.trans_le (hr i)))
  obtain ⟨C,hC,hc⟩ := parametricDecay ((volume : Measure (E d)).prod (volume : Measure (E N))) (hφ.comp (pack N e).contDiff)
    hK hl hr j hf ht (packedJets P e hp hb hk hs ha hr hu hjet)
  refine ⟨M+j,‖prefactor P‖ * C,by positivity,?_⟩
  intro v A hA hv R hR x
  let i : I := ⟨(R,A,v),hR,hA,hv⟩
  have hr' := zero_lt_one.trans_le hR
  have hg := integrateSmooth volume (waveSmooth (hφ.comp (pack N e).contDiff) R
    (hf i)) (waveCompact hK (ht i) _ _)
  rw [partScale P e ψ φ b s hA hr' v,iteratedFDeriv_const_smul_apply
    (hg.of_le (by simp)).contDiffAt,norm_smul,norm_mul,norm_mul,norm_mul,norm_pow,
    Complex.norm_real,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg hA.le,
    Real.norm_of_nonneg hr'.le,Real.norm_of_nonneg (Real.rpow_nonneg hr'.le _)]
  apply (mul_le_mul_of_nonneg_left (hc i x) (by positivity)).trans
  change ‖prefactor P‖ * R^N * R^s * A * (C * R^j * (R^M)⁻¹) ≤ _
  convert mul_le_mul_of_nonneg_left (powers hR j h)
    (show 0 ≤ ‖prefactor P‖ * C * A by positivity) using 1
  ring

end Pieces

section Combine
variable {d : ℕ} {T : Opens (E d)} (P : Patch U V N)
  (e : (E l × E d) ≃L[ℝ] (E n × E m))
  {ψ : E N → ℂ} {φ : BaseFreq n m N → ℝ} {b : BaseFreq n m N → ℂ}
  {K : Set (BaseFreq n m N)}

lemma bandSplit (hp : annular ψ) (hφ : ContDiff ℝ ∞ φ) (hb : ContDiff ℝ ∞ b)
    (hk : IsCompact K) (hw : ∀ R : ℝ, 0 < R → tsupport (shellWeight P ψ R) ⊆ K)
    (he : ∀ p ∈ K, φ =ᶠ[𝓝 p] P.φ)
    {R : ℝ} (hR : 0 < R) (u : TestSpace T) :
    (fun x => ∫ y, band P ψ R (e (x,y)) * u y) =
      part P e ψ φ b R u + part P e ψ φ (fun q => 1 - b q) R u := by
  let G := fun b => waveAmp (φ ∘ pack N e) R (packedAmp P e ψ b 0 R u)
  funext x
  have hi (a : BaseFreq n m N → ℂ) (ha : ContDiff ℝ ∞ a) :
      Integrable (fun p => G a (x,p)) (volume.prod volume) :=
    sliceInt _ (waveSmooth (hφ.comp (pack N e).contDiff) R
      (packedSmooth P e hp ha 0 hR u.contDiff)).continuous
      (waveCompact ((pack N e).toHomeomorph.isCompact_preimage.mpr hk)
        (packedSupp P e _ _ _ (fun _ ht => hw R hR ht.1)) _ _) x
  let c := fun q => 1 - b q
  let A := prefactor P * (R : ℂ)^N
  change _ = A * (∫ p, G b (x,p) ∂volume.prod volume) +
    A * (∫ p, G c (x,p) ∂volume.prod volume)
  rw [← mul_add,← integral_add (hi b hb) (hi c (contDiff_const.sub hb)),
    integral_prod (fun p => G b (x,p) + G c (x,p)) ((hi b hb).add (hi c (contDiff_const.sub hb))),← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  simp only [band,Complex.real_smul,Complex.ofReal_pow,← integral_const_mul,
    ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with t
  let q := (e (x,y),t)
  change phaseFactor (Module.finrank ℝ (E n × E m)) N * ((R : ℂ)^N * (Complex.exp (Complex.I * R * (P.φ q : ℂ)) *
      shellWeight P ψ R q)) * u y =
    A * (G b (x,y,t) + G c (x,y,t))
  have heq : Complex.exp (Complex.I * R * (P.φ q : ℂ)) * shellWeight P ψ R q =
      Complex.exp (Complex.I * R * (φ q : ℂ)) * shellWeight P ψ R q := by
    by_cases h : shellWeight P ψ R q = 0
    · simp [h]
    rw [(he q (hw R hR (subset_tsupport _ h))).self_of_nhds]
  rw [heq]
  have eq : pack N e (x,y,t) = q := rfl
  simp only [A,prefactor,G,waveAmp,Function.comp_apply,packedAmp,normalizedWeight,
    renorm,Pi.smul_apply,eq,neg_zero,Real.rpow_zero,one_smul,shellWeight,c,
    show dil (E n × E m) N R q = (q.1,R • q.2) from rfl]
  ring

lemma controlledAdd {F G : ℝ → (E d → ℂ) → E l → ℂ} {j : ℕ}
    (hf : Controlled T j F) (hg : Controlled T j G)
    (sf : ∀ (u : TestSpace T) (R : ℝ), 0 < R → ContDiff ℝ ∞ (F R u))
    (sg : ∀ (u : TestSpace T) (R : ℝ), 0 < R → ContDiff ℝ ∞ (G R u)) :
    Controlled T j (fun R u => F R u + G R u) := by
  obtain ⟨k,C,hC,h⟩ := hf
  obtain ⟨l,D,hD,g⟩ := hg
  refine ⟨max k l,C+D,add_nonneg hC hD,?_⟩
  intro u A hA hu R hR x
  have hr := zero_lt_one.trans_le hR
  rw [iteratedFDeriv_add ((sf u R hr).of_le (by simp)) ((sg u R hr).of_le (by simp)),
    Pi.add_apply,add_mul,add_mul]
  exact (norm_add_le _ _).trans (add_le_add
    (h u _ hA (fun i hi => hu i (hi.trans (le_max_left _ _))) R hR x)
    (g u _ hA (fun i hi => hu i (hi.trans (le_max_right _ _))) R hR x))

lemma bandOfControlled {k : ℝ → E l × E d → ℂ}
    (h : ∀ j, Controlled T j (fun R u x => ∫ y, k R (x,y) * u y)) :
    BandBound W T k := by
  intro j
  choose l C hC h' using h
  let s := Finset.range (j+1)
  refine ⟨s.sup l, (∑ i ∈ s, C i) + 1,
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ => hC i) zero_lt_one,?_⟩
  intro u A hA hu R hR i hi x
  have him : i ∈ s := Finset.mem_range.mpr (by omega)
  rcases hA.eq_or_lt with he|ha
  · have hz (y) : u y = 0 := norm_le_zero_iff.mp (by
      simpa only [norm_iteratedFDeriv_zero,← he] using hu 0 (Nat.zero_le _) y)
    simp [hz,← he]
  apply (h' i u A ha (fun t ht => hu t (ht.trans (Finset.le_sup him))) R hR x).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ ha.le
  exact (Finset.single_le_sum (f := C) (fun i _ => hC i) him).trans
    (le_add_of_nonneg_right zero_le_one)

end Combine

/-- The same annular estimate applies to the forward and transposed kernels.
    On the rapid part one can set the number of integrations by parts to zero. -/
lemma orientedBand {d : ℕ} {T : Opens (E d)} (P : Patch U V N)
    (e : (E l × E d) ≃L[ℝ] (E n × E m))
    (he : ∀ p, slope P p ≤ ‖(fderiv ℝ P.φ p).comp
      ((pack N e).toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ (E l) (E d × E N)))‖)
    {ψ : E N → ℂ} (hp : annular ψ) :
    BandBound W T (fun R z => band P ψ R (e z)) := by
  obtain ⟨K,hs,hk,hw⟩ := commonShell P hp
  obtain ⟨c,hc,b,hb,hgood,hbad⟩ := separateShell P hk hs
  obtain ⟨φ,hφ,hmatch⟩ := extendedPhase P hk hs
  let a := fun p => 1 - b p
  have ha : ContDiff ℝ ∞ a := contDiff_const.sub hb
  let A := K ∩ tsupport b
  let B := K ∩ tsupport a
  have hkA : IsCompact A := hk.inter_right (isClosed_tsupport _)
  have hkB : IsCompact B := hk.inter_right (isClosed_tsupport _)
  have hsA : A ⊆ P.Ω := fun _ h => hs h.1
  have hsB : B ⊆ P.Ω := fun _ h => hs h.1
  have hlow (M : ℕ) : Lower (pack N e ⁻¹' A) (φ ∘ pack N e) M := by
    refine Or.inr ⟨c,hc,?_⟩
    intro p h
    have hq : pack N e p ∈ A := h
    have eq := (hmatch _ hq.1).fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp p (hφ.differentiable (by simp) _) ((pack N e).differentiableAt),
      eq,ContinuousLinearEquiv.fderiv]
    exact (hgood _ hq).trans (he _)
  apply bandOfControlled
  intro j
  let μ := phaseOrder (Module.finrank ℝ (E n × E m)) N P.order
  obtain ⟨M,hM⟩ := exists_nat_gt ((N : ℝ) + μ + j + 1)
  have hmain : Controlled T j (part P e ψ φ b) := by
    refine partBound P e hp hφ hb hkA hsA
      (fun R hr _ h => ⟨hw R hr h.1,h.2⟩) ?_ (hlow M) j hM.le
    exact symbolRays P.rep.2.2.2.1.1 hkA (hsA.trans P.rep.1)
  have hrapid : Controlled T j (part P e ψ φ a) := by
    refine partBound P e hp hφ ha hkB hsB
      (fun R hr _ h => ⟨hw R hr h.1,h.2⟩)
      (s := -((N : ℝ) + j + 1)) ?_ (M := 0) (Or.inl rfl) j (by push_cast; linarith)
    exact rapidRays P.rep.2.2.2.1.1 hkB (fun p h =>
      ⟨(P.rep.1 (hsB h)).1,(P.rep.2.1.1.1.2 p (hsB h)).1⟩) hbad _
  obtain ⟨k,C,hC,h⟩ := controlledAdd hmain hrapid
    (fun u _ hr => partSmooth P e hp hφ hb hr u.contDiff)
    (fun u _ hr => partSmooth P e hp hφ ha hr u.contDiff)
  refine ⟨k,C,hC,?_⟩
  intro u D hD hu R hR x
  change ‖iteratedFDeriv ℝ j (fun z => ∫ y, band P ψ R (e (z,y)) * u y) x‖ ≤ _
  rw [bandSplit P e hp hφ hb hk hw hmatch (zero_lt_one.trans_le hR) u]
  exact h u D hD hu R hR x

theorem bandEstimate : BandGoal := by
  intro n m N U V P _ ψ hp
  constructor
  · exact orientedBand P (ContinuousLinearEquiv.refl ℝ (E n × E m))
      (fun p => min_le_right _ ‖(fderiv ℝ P.φ p).comp (rightIn n m N)‖) hp
  · exact orientedBand P (ContinuousLinearEquiv.prodComm ℝ (E m) (E n))
      (fun p => min_le_left ‖(fderiv ℝ P.φ p).comp (leftIn n m N)‖ _) hp

theorem limits : Expected.limits := limitsOfBand bandEstimate

end JointExpansions.AN19.FioLimits
