import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.GraphExtension
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.GraphGluing
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.GraphDensity

noncomputable section
open Set TopologicalSpace MeasureTheory P102.U4 Filter
open ExpandedFA.Distributions (Domain)
open scoped ENNReal ContDiff Topology NNReal
namespace JointAnalysis.AN11.Exterior

variable {d n j m : ℕ} {𝕜 : Type} [RCLike 𝕜]

lemma cover_of_epigraph {G : Opens (Space (n+1))} (hg : IsGlobalEpigraph G) :
    ∃ (W : Cover n) (a : Domain n → ℝ) (L : ℝ≥0),
      G = W.G ∧ LipschitzWith L a ∧ fitsGraph W a := by
  obtain ⟨b,L,hb,hG⟩ := hg
  have ha := hb.comp (coords n).symm.toContinuousLinearMap.lipschitzWith
  obtain ⟨W,hw⟩ := epigraph_cover ha
  refine ⟨W,_,_,?_,ha,hw⟩
  apply SetLike.coe_injective
  rw [hw.1]
  exact Set.ext hG

variable {G : Opens (Space d)} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

lemma changeExponent (u : Sobolev 𝕜 G m p)
    (h : ∀ α, MemLp (sobolevDerivative u α) q (volume.restrict G)) :
    ∃ v : Sobolev 𝕜 G m q, ∀ α, sobolevDerivative v α =ᵐ[volume.restrict G]
      sobolevDerivative u α := by
  let t : SobolevTuple 𝕜 G m q := WithLp.toLp 1 fun α => (h α).toLp _
  have ht (α) : t α =ᵐ[volume.restrict G] sobolevDerivative u α := (h α).coeFn_toLp
  have hm : t ∈ Set.range (fun v : Sobolev 𝕜 G m q => v.val) := by
    rw [sobolev_tuple_image]
    intro α φ
    have hu := (Set.ext_iff.mp (sobolev_tuple_image (𝕜 := 𝕜) G m p) u.val).mp ⟨u,rfl⟩ α φ
    refine Eq.trans (integral_congr_ae ?_) (hu.trans (congrArg (_ * ·) (integral_congr_ae ?_)))
    · filter_upwards [ht α] with x hx using congrArg (· * φ x) hx
    · filter_upwards [ht (zeroSobolevIndex d m)] with x hx using
        congrArg (· * multiPartial φ α.val x) hx.symm
  obtain ⟨v,hv⟩ := hm
  change v.val = t at hv
  exact ⟨v, fun α => by unfold sobolevDerivative; rw [hv]; exact ht α⟩

lemma compactToOne (u : Sobolev 𝕜 G m ⊤) {K : Set (Space d)} (hK : IsCompact K)
    (hu : ∀ᵐ x ∂volume.restrict G, x ∉ K → sobolevUnderlying u x = 0) :
    ∃ v : Sobolev 𝕜 G m 1, ∀ α, sobolevDerivative v α =ᵐ[volume.restrict G]
      sobolevDerivative u α := by
  apply changeExponent
  intro α
  exact (memLp_indicator_iff_restrict G.isOpen.measurableSet.nullMeasurableSet).mp
    (Graph.compact_mem_one _ K hK (sobolevDerivative_zero_off_compact G m ⊤ u ⟨K,hK⟩ hu α))

lemma derivativeLimit {v : ℕ → Sobolev 𝕜 G m 1} {u : Sobolev 𝕜 G m 1}
    (hv : Tendsto v atTop (𝓝 u)) {B : ℝ}
    (hb : ∀ i α, eLpNorm (sobolevDerivative (v i) α) ⊤ (volume.restrict G) ≤ ENNReal.ofReal B) :
    ∃ w : Sobolev 𝕜 G m ⊤, (∀ α, sobolevDerivative u α =ᵐ[volume.restrict G]
      sobolevDerivative w α) ∧ ‖w‖ ≤ Fintype.card (SobolevIndex d m) * max B 0 := by
  have bound (α) : eLpNorm (sobolevDerivative u α) ⊤ (volume.restrict G) ≤ ENNReal.ofReal B := by
    have hc : Continuous (fun a : Sobolev 𝕜 G m 1 => sobolevDerivative a α) :=
      (PiLp.continuous_apply 1 _ α).comp continuous_subtype_val
    exact eLpNorm_le_of_tendstoInMeasure (Eventually.of_forall fun i => hb i α)
      (tendstoInMeasure_of_tendsto_Lp ((hc.tendsto u).comp hv))
      (fun i => (Lp.memLp _).aestronglyMeasurable)
  obtain ⟨w,hw⟩ := changeExponent (q := ⊤) u (fun α =>
    (bound α).trans_lt ENNReal.ofReal_lt_top)
  refine ⟨w,fun α => (hw α).symm,?_⟩
  rw [sobolev_norm]
  calc
    _ ≤ ∑ _α : SobolevIndex d m, max B 0 := by
      apply Finset.sum_le_sum
      intro α _
      rw [Lp.norm_def,eLpNorm_congr_ae (hw α)]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (bound α)).trans_eq
        (by simp [ENNReal.toReal_ofReal'])
    _ = _ := by simp

def supportedSpace (𝕜 : Type) [RCLike 𝕜] (G : Opens (Space d)) (m : ℕ)
    (K : Set (Space d)) : Submodule 𝕜 (Sobolev 𝕜 G m ⊤) where
  carrier := {u | ∀ᵐ x ∂volume.restrict G, x ∉ K → sobolevUnderlying u x = 0}
  zero_mem' := by
    change ∀ᵐ x ∂volume.restrict G, x ∉ K → (0 : DomainLp 𝕜 G ⊤) x = 0
    filter_upwards [Lp.coeFn_zero 𝕜 ⊤ (volume.restrict (G : Set (Space d)))] with x hx _ using hx
  add_mem' := by
    intro u v hu hv
    filter_upwards [hu,hv,Lp.coeFn_add (sobolevUnderlying u) (sobolevUnderlying v)] with x a b c h
    exact c.trans (by simp [a h,b h])
  smul_mem' := by
    intro k u hu
    filter_upwards [hu,Lp.coeFn_smul k (sobolevUnderlying u)] with x a c h
    exact c.trans (by simp [a h])

def Same (u : Sobolev 𝕜 G m p) (v : Sobolev 𝕜 G m q) :=
  sobolevUnderlying u =ᵐ[volume.restrict G] sobolevUnderlying v

lemma Same.unique {u : Sobolev 𝕜 G m p} {v w : Sobolev 𝕜 G m q}
    (hv : Same u v) (hw : Same u w) : v = w :=
  sobolevUnderlying_injective G m q (Lp.ext (hv.symm.trans hw))

lemma Same.add {u u' : Sobolev 𝕜 G m p} {v v' : Sobolev 𝕜 G m q}
    (h : Same u v) (h' : Same u' v') : Same (u+u') (v+v') := by
  unfold Same at *
  exact (Lp.coeFn_add _ _).trans ((h.add h').trans (Lp.coeFn_add _ _).symm)

lemma Same.smul {u : Sobolev 𝕜 G m p} {v : Sobolev 𝕜 G m q}
    (h : Same u v) (c : 𝕜) : Same (c • u) (c • v) := by
  unfold Same at *
  exact (Lp.coeFn_smul c _).trans ((EventuallyEq.rfl.smul h).trans (Lp.coeFn_smul c _).symm)

def Realizes (f : Space d → 𝕜) (u : Sobolev 𝕜 G m p) :=
  ∀ α, sobolevDerivative u α =ᵐ[volume.restrict G] multiPartial f α.val

lemma realizesTest (G : Opens (Space d)) (j : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (φ : WholeTests d 𝕜) : ∃ u : Sobolev 𝕜 G (j+1) p, Realizes φ u := by
  obtain ⟨v,hv⟩ := smoothTest_hasSobolevRepresentative (j+1) p φ
  obtain ⟨w,hw⟩ := restrict_jet (show G ≤ ⊤ from le_top) v
  exact ⟨w,fun α => (hw α).trans (ae_restrict_of_ae (hv α))⟩

lemma graphTendsto {u : Sobolev 𝕜 G m p} {v : Sobolev 𝕜 G m q}
    (h : ∀ α, sobolevDerivative v α =ᵐ[volume.restrict G] sobolevDerivative u α)
    {φ : ℕ → WholeTests d 𝕜} (ha : GraphApproximation u q φ)
    {w : ℕ → Sobolev 𝕜 G m q} (hw : ∀ i, Realizes (φ i) (w i)) :
    Tendsto w atTop (𝓝 v) := by
  apply tendsto_subtype_rng.mpr
  apply ((PiLp.homeomorph 1 _).isInducing.tendsto_nhds_iff).mpr
  apply tendsto_pi_nhds.mpr
  intro α
  change Tendsto (fun i => sobolevDerivative (w i) α) atTop (𝓝 (sobolevDerivative v α))
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mpr
  exact (ha α).congr' (Eventually.of_forall fun i =>
    (eLpNorm_congr_ae ((hw i α).sub (h α))).symm)

abbrev WholeW (d : ℕ) (𝕜 : Type) [RCLike 𝕜] (m : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :=
  Sobolev 𝕜 (⊤ : Opens (Space d)) m p

def SmoothTopBound (E : Sobolev 𝕜 G m 1 →L[𝕜] WholeW d 𝕜 m 1) (C : ℝ) :=
  ∀ (φ : WholeTests d 𝕜) (u : Sobolev 𝕜 G m 1), Realizes φ u →
  ∀ α, eLpNorm (sobolevDerivative (E u) α) ⊤ volume ≤ ENNReal.ofReal
    (C * ∑ β : SobolevIndex d m, (eLpNorm (multiPartial φ β.val) ⊤ (volume.restrict G)).toReal)

section Endpoint
variable {U : Opens (Space (n+1))} {K : Set (Space (n+1))}
  {E : Sobolev 𝕜 U (j+1) 1 →L[𝕜] WholeW (n+1) 𝕜 (j+1) 1} {C : ℝ}
local notation "S" => supportedSpace 𝕜 U (j+1) K
local notation "D" => SobolevIndex (n+1) (j+1)
local notation "Y" => WholeW (n+1) 𝕜 (j+1) ⊤

lemma endpointValue (hg : IsGlobalEpigraph U) (hk : IsCompact K)
    (hc : 0 ≤ C) (he : SmoothTopBound E C) (u : S) :
    ∃ v : Sobolev 𝕜 U (j+1) 1,
      (∀ α, sobolevDerivative v α =ᵐ[volume.restrict U] sobolevDerivative u.val α) ∧
      ∃ w : Y, (∀ α, sobolevDerivative (E v) α =ᵐ[volume] sobolevDerivative w α) ∧
        ‖w‖ ≤ (Fintype.card D * C) * ‖u‖ := by
  obtain ⟨v,hv⟩ := compactToOne u.val hk u.property
  obtain ⟨_,_,H⟩ := graphDensityTop (𝕜 := 𝕜) U hg (j+1) (by omega) K hk
  obtain ⟨φ,hφ,_,hb⟩ := H u.val u.property
  choose a ha using fun i => realizesTest U j 1 (φ i)
  have ht : Tendsto (fun i => E (a i)) atTop (𝓝 (E v)) :=
    (E.continuous.tendsto v).comp (graphTendsto hv hφ ha)
  have hb' (i) (α : D) : eLpNorm (sobolevDerivative (E (a i)) α) ⊤
      (volume.restrict ((⊤ : Opens (Space (n+1))) : Set _)) ≤ ENNReal.ofReal (C * ‖u‖) := by
    simp only [Opens.coe_top, Measure.restrict_univ]
    refine (he _ _ (ha i) α).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hc))
    change _ ≤ ‖u.val‖
    rw [sobolev_norm]
    apply Finset.sum_le_sum
    intro β _
    rw [Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.memLp _).eLpNorm_ne_top (hb i β)
  obtain ⟨w,hw,hn⟩ := derivativeLimit ht hb'
  refine ⟨v,hv,w,?_,?_⟩
  · simpa using hw
  · rwa [max_eq_left (mul_nonneg hc (norm_nonneg u)), ← mul_assoc] at hn

lemma endpointMap (hg : IsGlobalEpigraph U) (hk : IsCompact K)
    (hc : 0 ≤ C) (he : SmoothTopBound E C) {χ : Space (n+1) → 𝕜}
    (hχ : ∀ᶠ x in 𝓝ˢ K, χ x = 1) (hop : GraphOperator χ E) :
    ∃ F : S →L[𝕜] Y, ∀ u : S,
      (sobolevUnderlying (F u) =ᵐ[volume.restrict U] sobolevUnderlying u.val) ∧
      (∀ᵐ x ∂volume, x ∉ tsupport χ → sobolevUnderlying (F u) x = 0) ∧
      ∃ v : Sobolev 𝕜 U (j+1) 1,
        (∀ α, sobolevDerivative v α =ᵐ[volume.restrict U] sobolevDerivative u.val α) ∧
        ∀ α, sobolevDerivative (E v) α =ᵐ[volume] sobolevDerivative (F u) α := by
  choose v hv h using endpointValue hg hk hc he
  choose w hw hn using h
  have hin (u : S) : Same u.val (v u) := (hv u (zeroSobolevIndex _ _)).symm
  have hout (u : S) : Same (E (v u)) (w u) :=
    ae_restrict_of_ae (hw u (zeroSobolevIndex _ _))
  let L : S →ₗ[𝕜] Y := {
    toFun := w
    map_add' := by
      intro u t
      have eq : v (u+t) = v u + v t := (hin (u+t)).unique ((hin u).add (hin t))
      apply (hout (u+t)).unique
      rw [eq,map_add]
      exact (hout u).add (hout t)
    map_smul' := by
      intro c u
      have eq : v (c • u) = c • v u := (hin (c • u)).unique ((hin u).smul c)
      apply (hout (c • u)).unique
      rw [eq,map_smul]
      exact (hout u).smul c }
  refine ⟨L.mkContinuous _ hn,fun u => ⟨?_,?_,v u,hv u,hw u⟩⟩
  · have a : sobolevUnderlying (w u) =ᵐ[volume.restrict U] sobolevUnderlying (E (v u)) :=
      ae_restrict_of_ae (hw u (zeroSobolevIndex _ _)).symm
    refine a.trans ((hop _).1.trans ?_)
    have b : ∀ᵐ x ∂volume.restrict U, x ∉ K → sobolevUnderlying u.val x = 0 := u.property
    filter_upwards [b,hv u (zeroSobolevIndex _ _)] with x hx ex
    change sobolevUnderlying (v u) x = sobolevUnderlying u.val x at ex
    rw [ex]
    by_cases hxK : x ∈ K
    · rw [show χ x = 1 from subset_of_mem_nhdsSet hχ hxK,one_mul]
    · rw [hx hxK,mul_zero]
  · filter_upwards [(hop (v u)).2,hw u (zeroSobolevIndex _ _)] with x hx ex hnot
    exact ex.symm.trans (hx hnot)

end Endpoint

open scoped Pointwise in
lemma graphNull {a : Domain n → ℝ} (ha : Continuous a) : volume (graphSet a) = 0 := by
  have hc : IsClosed (graphSet a) := isClosed_eq
    (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last n)).continuous
    (ha.comp (continuous_pi fun i => (EuclideanSpace.proj (𝕜 := ℝ) i.castSucc).continuous))
  by_contra hn
  have hs := Measure.sub_mem_nhds_zero_of_addHaar_pos volume _ hc.measurableSet (pos_of_ne_zero hn)
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp hs
  let z : Space (n+1) := EuclideanSpace.single (Fin.last n) (r/2)
  have hz : z ∈ Metric.ball 0 r := by
    simp [z,Metric.mem_ball,Real.norm_eq_abs,abs_of_pos hr]; linarith
  obtain ⟨x,hx,y,hy,he⟩ := h hz
  have e (i : Fin n) : x i.castSucc = y i.castSucc := by
    have t := congrArg (fun v : Space (n+1) => v i.castSucc) he
    simpa [z,sub_eq_zero] using t
  change x (Fin.last n) = a (fun i => x i.castSucc) at hx
  change y (Fin.last n) = a (fun i => y i.castSucc) at hy
  have t := congrArg (fun v : Space (n+1) => v (Fin.last n)) he
  simp [z,hx,hy,e] at t
  linarith


variable (W : Cover n)

lemma extensionCongr {v w : Jet (n+1) j 𝕜}
    (h : ∀ α, v α =ᵐ[volume.restrict W.G] w α) : extension W v = extension W w := by
  have hm (T : W.S) : moments (starBox W T) v = moments (starBox W T) w := by
    funext α
    apply setAverage_congr_fun isOpen_interior.measurableSet
    filter_upwards [(ae_restrict_iff' W.G.isOpen.measurableSet).mp (h (BoxPoly.lowerIndex α))]
      with x hx ht using hx (rectangle_subset W T (raised_subset W T ht))
  funext x
  have eq (T : W.S) : project (starBox W T) v = project (starBox W T) w := by
    classical
    let V : Opens _ := ⟨interior (starBox W T),isOpen_interior⟩
    exact congrArg (fun b => if h : ∃ c : BoxPoly.Coeff (n+1) j 𝕜, BoxPoly.means V c = b then h.choose else 0) (hm T)
  unfold extension
  simp_rw [eq]

lemma compactSmooth (j : ℕ) (𝕜 : Type) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {K : Set (Space (n+1))} (hk : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : WholeTests (n+1) 𝕜, ∀ α : SobolevIndex (n+1) (j+1),
      lp p (K ∩ outsideSet W) (multiPartial (extension W (ambientJet j f)) α.val) ≤
      ENNReal.ofReal C * ∑ β, lp p W.G (ambientJet j f β) := by
  obtain ⟨C,hc,h⟩ := compactEstimate (j := j) (𝕜 := 𝕜) W p K hk
  refine ⟨C,hc,fun f α => ?_⟩
  by_cases hp : p = ⊤
  · exact h _ (.inr ⟨hp,f,f.contDiff,fun _ => rfl⟩) α
  obtain ⟨u,hu⟩ := realizesTest W.G j p f
  let v : Jet (n+1) j 𝕜 := fun β => sobolevDerivative u β
  have e (β) : v β =ᵐ[volume.restrict W.G] ambientJet j f β := hu β
  rw [← extensionCongr W e]
  refine (h v (.inl ⟨hp,u,fun _ _ => rfl⟩) α).trans_eq ?_
  exact congrArg (_ * ·) (Finset.sum_congr rfl fun β _ => eLpNorm_congr_ae (e β))

set_option maxHeartbeats 500000 in
lemma joinedCompact (j : ℕ) (𝕜 : Type) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {a : Domain n → ℝ} (ha : Continuous a) (hg : fitsGraph W a)
    {K : Set (Space (n+1))} (hk : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : WholeTests (n+1) 𝕜, ∀ α : SobolevIndex (n+1) (j+1),
      lp p K (joined W (ambientJet j f) α) ≤
      ENNReal.ofReal C * ∑ β, lp p W.G (ambientJet j f β) := by
  obtain ⟨C,hc,h⟩ := compactSmooth W j 𝕜 p hk
  refine ⟨C+1,by positivity,fun f α => ?_⟩
  let v := ambientJet j f
  let g := multiPartial (extension W v) α.val
  have ho : MeasurableSet (outsideSet W) := (W.U.isOpen.preimage (coords _).continuous).measurableSet
  have he : joined W v α =ᵐ[volume] (outsideSet W).indicator g +
      (W.G : Set _).indicator (v α) := by
    filter_upwards [show ∀ᵐ x ∂volume, x ∉ graphSet a from ae_iff.mpr (by simpa using graphNull ha)]
      with x hx
    change x (Fin.last n) ≠ a (fun i => x i.castSucc) at hx
    have e : x ∈ outsideSet W ↔ x (Fin.last n) < a (fun i => x i.castSucc) := by
      rw [outsideSet, hg.2]; rfl
    rcases lt_or_gt_of_ne hx with hl|hl
    · have hG : x ∉ (W.G : Set _) := by rw [hg.1]; exact not_lt.mpr hl.le
      simp [joined,e.mpr hl,hG,g]
    · have hG : x ∈ (W.G : Set _) := by rw [hg.1]; exact hl
      simp [joined,e,not_lt.mpr hl.le,hG]
  unfold lp
  rw [eLpNorm_congr_ae (ae_restrict_of_ae he), ENNReal.ofReal_add hc.le zero_le_one,
    ENNReal.ofReal_one,add_mul,one_mul]
  refine (eLpNorm_add_le Fact.out).trans (add_le_add ?_ ?_)
  · rw [eLpNorm_indicator_eq_eLpNorm_restrict ho.nullMeasurableSet,Measure.restrict_restrict ho,
      inter_comm]
    exact h f α
  · rw [eLpNorm_indicator_eq_eLpNorm_restrict W.G.isOpen.measurableSet.nullMeasurableSet,
      Measure.restrict_restrict W.G.isOpen.measurableSet]
    refine le_trans (b := eLpNorm (v α) p (volume.restrict (W.G : Set _))) ?_ ?_
    · exact eLpNorm_mono_measure _ (Measure.restrict_mono_set volume inter_subset_left)
    · apply Finset.single_le_sum (f := fun β => eLpNorm (ambientJet j f β) p
        (volume.restrict (W.G : Set _))) _ (Finset.mem_univ α)
      intro i _
      exact bot_le

section Cut
local notation "X" => Space (n+1)
local notation "Word" => List (Fin (n+1))
variable (j : ℕ) (f : WholeTests (n+1) 𝕜) (b : WholeTests (n+1) ℝ)
local notation "I" => SobolevIndex (n+1) (j+1)

def cutApprox (s : Finset W.S) := (⇑b) • approxGlue W j f s

lemma cutSmooth (s : Finset W.S) : ContDiff ℝ ∞ (cutApprox W j f b s) :=
  b.contDiff.smul (smoothApprox W j f f.contDiff s)

lemma cutStable (α : I) (x : X) :
    ∃ z : 𝕜, ∀ᶠ s in atTop, multiPartial (cutApprox W j f b s) α.val x = z := by
  let F := approxGlue W j (⇑f)
  suffices H : ∀ k u v : Word, v.length + k.length ≤ j+1 → ∃ z : 𝕜,
      ∀ᶠ s in atTop, partialWord (partialWord b u • partialWord (F s) v) k x = z by
    exact H (α.val.sort (· ≤ ·)) [] [] (by simpa using α.property)
  intro k
  induction k using List.reverseRecOn with
  | nil =>
    intro u v e
    let β : I := ⟨v,by simpa using e⟩
    refine ⟨partialWord b u x • joined W (ambientJet j f) β x,?_⟩
    filter_upwards [stabilize W j f f.contDiff β x] with s hs
    change partialWord b u x • partialWord (F s) v x = _
    rw [as_multi (smoothApprox W j f f.contDiff s)]
    exact congrArg (partialWord b u x • ·) hs
  | append_singleton k i ih =>
    intro u v e
    simp only [List.length_append,List.length_singleton] at e
    obtain ⟨z,hz⟩ := ih u (i::v) (by simp; omega)
    obtain ⟨y,hy⟩ := ih (i::u) v (by omega)
    refine ⟨z+y,?_⟩
    filter_upwards [hz,hy] with s hs ht
    have hu := partialWord_contDiff b.contDiff u
    have hf : ContDiff ℝ ∞ (F s) := smoothApprox W j f f.contDiff s
    have hv := partialWord_contDiff hf v
    rw [partialWord_append,word_smul hu hv,word_add
      (hu.smul (partialWord_contDiff hv [i])) ((partialWord_contDiff hu [i]).smul hv),Pi.add_apply]
    exact congrArg₂ (· + ·) hs ht

def cutJet (α : I) (x : X) := (cutStable W j f b α x).choose

lemma cutEventually (α : I) (x : X) :
    ∀ᶠ s in atTop, multiPartial (cutApprox W j f b s) α.val x = cutJet W j f b α x :=
  (cutStable W j f b α x).choose_spec

lemma cutMeas (α : I) : AEStronglyMeasurable (cutJet W j f b α) volume := by
  apply aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset W.S))
    (f := fun s => multiPartial (cutApprox W j f b s) α.val)
  · exact fun s => (partialWord_contDiff (cutSmooth W j f b s) _).continuous.aestronglyMeasurable
  · exact Eventually.of_forall fun x => tendsto_nhds_of_eventually_eq (cutEventually W j f b α x)

lemma cutZero (x : X) :
    cutJet W j f b (zeroSobolevIndex _ _) x =
    b x • joined W (ambientJet j f) (zeroSobolevIndex _ _) x := by
  obtain ⟨s,hs,ht⟩ := ((cutEventually W j f b (zeroSobolevIndex _ _) x).and
    (stabilize W j f f.contDiff (zeroSobolevIndex _ _) x)).exists
  rw [← hs,← ht]
  simp [zeroSobolevIndex,multiPartial,partialWord,cutApprox]

lemma cutPoint {M B : ℝ} (hb : ∀ β : MultiIndex (n+1), β.card ≤ j+1 → ∀ x,
    ‖multiPartial b β x‖ ≤ B) (hB : 0 ≤ B) (s : Finset W.S) (α : I) (x : X)
    (hM : 0 ≤ M) (h : ∀ β : I, ‖multiPartial (approxGlue W j f s) β.val x‖ ≤ M) :
    ‖multiPartial (cutApprox W j f b s) α.val x‖ ≤ 2^(j+1) * (B*M) := by
  let l := α.val.sort (· ≤ ·)
  have hl : l.length ≤ j+1 := by simpa [l] using α.property
  refine (pointProduct b.contDiff (smoothApprox W j f f.contDiff s) x l (B*M) ?_).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hl) (by positivity))
  intro u v huv
  rw [norm_smul,as_multi b.contDiff,as_multi (smoothApprox W j f f.contDiff s)]
  exact mul_le_mul (hb _ (by rw [Multiset.coe_card]; omega) x)
    (h ⟨v,by rw [Multiset.coe_card]; omega⟩) (norm_nonneg _) hB

lemma cutPairing (α : I) (φ : WholeTests (n+1) 𝕜) :
    Tendsto (fun s => ∫ x, multiPartial (cutApprox W j f b s) α.val x * φ x)
      atTop (𝓝 (∫ x, cutJet W j f b α x * φ x)) := by
  obtain ⟨M,hM,hm⟩ := approxBound W j f f.contDiff f.hasCompactSupport _ φ.hasCompactSupport
  obtain ⟨B,hB,hb⟩ := jetBound (j+1) b.contDiff b.hasCompactSupport
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => (2^(j+1) * (B*M)) * ‖φ x‖) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun s =>
      ((partialWord_contDiff (cutSmooth W j f b s) _).continuous.mul
        φ.continuous).aestronglyMeasurable
  · refine Eventually.of_forall fun s => Eventually.of_forall fun x => ?_
    by_cases h : φ x = 0
    · simp [h]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (cutPoint W j f b hb hB.le s α x hM
      (fun β => hm s β x (subset_tsupport _ h))) (norm_nonneg _)
  · exact (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).norm.const_mul _
  · refine Eventually.of_forall fun x => tendsto_nhds_of_eventually_eq ?_
    filter_upwards [cutEventually W j f b α x] with s hs
    rw [hs]

lemma cutWeak (α : I) (φ : WholeTests (n+1) 𝕜) :
    (∫ x, cutJet W j f b α x * φ x) = (-1 : 𝕜) ^ α.val.card *
        ∫ x, cutJet W j f b (zeroSobolevIndex _ _) x * multiPartial φ α.val x := by
  let l := α.val.sort (· ≤ ·)
  let ψ := testPartialWord ⊤ l φ
  have he : ⇑ψ = multiPartial φ α.val := testPartialWord_coe _ _ _
  rw [← he]
  have ht := (cutPairing W j f b (zeroSobolevIndex _ _) ψ).const_mul ((-1 : 𝕜) ^ α.val.card)
  refine tendsto_nhds_unique (cutPairing W j f b α φ) (ht.congr' (Eventually.of_forall fun s => ?_))
  have hi := integral_test_mul_partialWord ⊤ (f := cutApprox W j f b s) l
    ((cutSmooth W j f b s).of_le (by simp)).contDiffOn φ
  have hzero : multiPartial (cutApprox W j f b s) (zeroSobolevIndex _ (j+1)).val =
      cutApprox W j f b s := by simp [zeroSobolevIndex, multiPartial, partialWord]
  rw [hzero]
  rw [show l.length = α.val.card from Multiset.length_sort _] at hi
  simpa only [mul_comm (φ _) _, mul_comm (testPartialWord ⊤ l φ _) _] using! hi.symm

lemma cutSobolev (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (h : ∀ α, MemLp (cutJet W j f b α) p volume) :
    ∃ u : WholeW (n+1) 𝕜 (j+1) p, ∀ α, sobolevDerivative u α =ᵐ[volume] cutJet W j f b α := by
  let U : Opens X := ⊤
  have hm (α) : MemLp (cutJet W j f b α) p (volume.restrict U) := by simpa [U] using h α
  let t : SobolevTuple 𝕜 U (j+1) p := WithLp.toLp 1 fun α => (hm α).toLp _
  have ht (α) : t α =ᵐ[volume] cutJet W j f b α := by simpa [U,t] using (hm α).coeFn_toLp
  have hmem : t ∈ Set.range (fun u : Sobolev 𝕜 U (j+1) p => u.val) := by
    rw [sobolev_tuple_image]
    intro α φ
    simp only [U,Opens.coe_top,Measure.restrict_univ]
    refine Eq.trans (integral_congr_ae ?_) ((cutWeak W j f b α φ).trans
      (congrArg (_ * ·) (integral_congr_ae ?_)))
    · filter_upwards [ht α] with x hx using congrArg (· * φ x) hx
    · filter_upwards [ht (zeroSobolevIndex _ _)] with x hx using
        congrArg (· * multiPartial φ α.val x) hx.symm
  obtain ⟨u,hu⟩ := hmem
  change u.val = t at hu
  exact ⟨u, fun α => by unfold sobolevDerivative; rw [hu]; exact ht α⟩

lemma cutOff (α : I) (x : X) (hx : x ∉ tsupport b) : cutJet W j f b α x = 0 := by
  obtain ⟨s,hs⟩ := (cutEventually W j f b α x).exists
  have he : cutApprox W j f b s =ᶠ[𝓝 x] 0 := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
    simp [cutApprox,show b y = 0 from hy]
  have h (l : Word) : partialWord (0 : X → 𝕜) l = 0 := by
    induction l with
    | nil => rfl
    | cons i l ih => funext y; simp [partialWord, ih]
  exact hs.symm.trans ((word_congr he _).eq_of_nhds.trans (congrFun (h _) x))

lemma cutBound (p : ℝ≥0∞) [Fact (1 ≤ p)] {B : ℝ}
    (hb : ∀ β : MultiIndex (n+1), β.card ≤ j+1 → ∀ x, ‖multiPartial b β x‖ ≤ B)
    (hB : 0 ≤ B) (α : I) :
    eLpNorm (cutJet W j f b α) p volume ≤ ENNReal.ofReal (2^(j+1)*B) *
      ∑ β, lp p (tsupport b) (joined W (ambientJet j f) β) := by
  let g := joined W (ambientJet j f)
  let N : X → ℝ := ∑ β : I, fun x => ‖g β x‖
  have hn (x : X) : N x = ∑ β : I, ‖g β x‖ := by simp [N,Finset.sum_apply]
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := (tsupport b).indicator N)
    (c := 2^(j+1)*B) (cutMeas W j f b α) (Eventually.of_forall fun x => ?_) p).trans
    (mul_le_mul_right ?_ _)
  · by_cases hx : x ∈ tsupport b
    · rw [indicator_of_mem hx,mul_assoc]
      have hall : ∀ᶠ s in atTop, ∀ β : I,
          multiPartial (approxGlue W j f s) β.val x = g β x :=
        eventually_all.mpr fun β => stabilize W j f f.contDiff β x
      obtain ⟨s,hs,ht⟩ := ((cutEventually W j f b α x).and hall).exists
      rw [← hs]
      apply cutPoint W j f b hb hB s α x (norm_nonneg _)
      intro β
      rw [ht,hn]
      exact (Finset.single_le_sum (f := fun i => ‖g i x‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_univ β)).trans (le_abs_self _)
    · simp [cutOff W j f b α x hx,hx]
  · rw [eLpNorm_indicator_eq_eLpNorm_restrict (isClosed_tsupport _).measurableSet.nullMeasurableSet]
    unfold N
    refine (eLpNorm_sum_le Fact.out).trans (Finset.sum_le_sum fun β _ => ?_)
    have hm : AEStronglyMeasurable (g β) volume :=
      (joinedIntegrable W j f f.contDiff f.hasCompactSupport β).aestronglyMeasurable
    exact (eLpNorm_norm (g β) hm.restrict).le

def inputSize (p : ℝ≥0∞) := ∑ β : I, (lp p W.G (ambientJet j f β)).toReal

lemma smoothEstimate (p : ℝ≥0∞) [Fact (1 ≤ p)] {a : Domain n → ℝ}
    (ha : Continuous a) (hg : fitsGraph W a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ φ : WholeTests (n+1) 𝕜, ∀ α : I,
      eLpNorm (cutJet W j φ b α) p volume ≤ ENNReal.ofReal (C * inputSize W j φ p) := by
  obtain ⟨B,hB,hb⟩ := jetBound (j+1) b.contDiff b.hasCompactSupport
  obtain ⟨A,hA,h⟩ := joinedCompact W j 𝕜 p ha hg b.hasCompactSupport
  refine ⟨2^(j+1)*B * (Fintype.card I * A),by positivity,fun φ α => ?_⟩
  have hn (β : I) : lp p W.G (ambientJet j φ β) ≠ ⊤ :=
    ((test_multiPartial_memLp p φ β.val).mono_measure Measure.restrict_le_self).eLpNorm_ne_top
  have he : ENNReal.ofReal (inputSize W j φ p) = ∑ β, lp p W.G (ambientJet j φ β) := by
    unfold inputSize
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => ENNReal.toReal_nonneg)]
    exact Finset.sum_congr rfl fun i _ => ENNReal.ofReal_toReal (hn i)
  refine (cutBound W j φ b p hb hB.le α).trans ((mul_le_mul_right
    (Finset.sum_le_sum fun β _ => h φ β) _).trans_eq ?_)
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), he,
    ENNReal.ofReal_mul (by positivity)]
  simp [mul_assoc]
end Cut

section Linearity
open Geometry BoxPoly
variable (j : ℕ)
local notation "X" => Space (n+1)
local notation "T" => WholeTests (n+1) 𝕜
local notation "Z" => zeroSobolevIndex (n+1) (j+1)

lemma projectionLinear (Q : W.S) (f g : T) (c : 𝕜) :
    project (starBox W Q) (ambientJet j (⇑(c • f + g))) =
    c • project (starBox W Q) (ambientJet j f) + project (starBox W Q) (ambientJet j g) := by
  have hs := raised_scale W Q Q (self_adjacent W Q)
  have hb := Metric.isBounded_ball.subset hs.2.2
  have hn := (Metric.nonempty_ball.mpr (div_pos Q.val.side_pos
    (zero_lt_one.trans_le (scale_one W)))).mono hs.2.1
  obtain ⟨R,hr,hl⟩ := smoothProjection (𝕜 := 𝕜) (n := j) (raised W Q) hb hn
  have eq (t : T) : project (starBox W Q) (ambientJet j t) = R t :=
    (hr _ t.contDiff _).mp (project_means hb hn (ambientJet j t))
  rw [eq,eq,eq]
  exact hl _ _ f.contDiff g.contDiff c

lemma joinedLinear (f g : T) (c : 𝕜) (x : X) :
    joined W (ambientJet j (⇑(c • f + g))) Z x =
      c • joined W (ambientJet j f) Z x + joined W (ambientJet j g) Z x := by
  by_cases hx : x ∈ outsideSet W
  · obtain ⟨Q,hQ⟩ := cubeAt W hx
    have he (t : T) : joined W (ambientJet j t) Z x =
        ∑ R ∈ adjacent W Q, W.φ R (coords _ x) • P W (ambientJet j t) R x := by
      simp only [joined,ite_eq_left hx,zeroSobolevIndex,multiPartial,Multiset.sort_zero,partialWord]
      apply on_star W Q
      change dist (coords _ x) Q.val.center ≤ 1 * Q.val.side / 2 at hQ
      change dist (coords _ x) Q.val.center ≤ (9/8) * Q.val.side / 2
      linarith [Q.val.side_pos]
    rw [he,he,he,Finset.smul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro R _
    unfold P polynomial
    rw [projectionLinear]
    simp only [Pi.add_apply,Pi.smul_apply,smul_add,Finset.sum_add_distrib,Finset.smul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [smul_comm (basisFn _ _) c,smul_comm (W.φ _ _) c]
  · simp only [joined,ite_eq_right hx,ambientJet,zeroSobolevIndex,multiPartial,Multiset.sort_zero,partialWord]
    rfl

lemma asLinear {A B : Type} [AddCommGroup A] [Module 𝕜 A] [AddCommGroup B] [Module 𝕜 B]
    (F : A → B) (h : ∀ (x y : A) (c : 𝕜), F (c • x + y) = c • F x + F y) :
    ∃ L : A →ₗ[𝕜] B, ∀ x, L x = F x := by
  have hadd (x y : A) : F (x+y) = F x + F y := by simpa using h x y 1
  have hz : F 0 = 0 := add_left_cancel (a := F 0) (by rw [← hadd,add_zero,add_zero])
  exact ⟨⟨⟨F,hadd⟩,fun c x => by simpa [hz] using h x 0 c⟩,fun _ => rfl⟩

lemma underlyingLinear {G : Opens (Space d)} {A : Type} [AddCommGroup A] [Module 𝕜 A]
    (F : A → Sobolev 𝕜 G m p) (g : A → Space d → 𝕜)
    (h : ∀ u, sobolevUnderlying (F u) =ᵐ[volume.restrict G] g u)
    (hl : ∀ u v (c : 𝕜) x, g (c • u + v) x = c • g u x + g v x) :
    ∃ L : A →ₗ[𝕜] Sobolev 𝕜 G m p, ∀ x, L x = F x := by
  apply asLinear
  intro u v c
  apply sobolevUnderlying_injective G m p
  apply Lp.ext
  refine (h _).trans (EventuallyEq.trans ?_ (Lp.coeFn_add (c • sobolevUnderlying (F u))
    (sobolevUnderlying (F v))).symm)
  filter_upwards [h u,h v,Lp.coeFn_smul c (sobolevUnderlying (F u))] with x hu hv he
  simp only [hl,Pi.add_apply,he,Pi.smul_apply,hu,hv]

lemma Realizes.zero {u : Sobolev 𝕜 G m p} {f : Space d → 𝕜} (h : Realizes f u) :
    sobolevUnderlying u =ᵐ[volume.restrict G] f := by
  simpa [sobolevUnderlying,zeroSobolevIndex,multiPartial,partialWord] using h (zeroSobolevIndex d m)

lemma testMap (𝕜 : Type) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ L : WholeTests (n+1) 𝕜 →ₗ[𝕜] Sobolev 𝕜 W.G (j+1) p, ∀ f : WholeTests (n+1) 𝕜, Realizes f (L f) := by
  choose F hF using fun f : WholeTests (n+1) 𝕜 => realizesTest W.G j p f
  obtain ⟨L,hL⟩ := underlyingLinear F (fun f => ⇑f) (fun f => (hF f).zero)
    (fun _ _ _ _ => rfl)
  exact ⟨L,fun f => by rw [hL]; exact hF f⟩

lemma smoothMap (𝕜 : Type) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (b : WholeTests (n+1) ℝ) {a : Domain n → ℝ} (ha : Continuous a) (hg : fitsGraph W a) :
    ∃ L : WholeTests (n+1) 𝕜 →ₗ[𝕜] WholeW (n+1) 𝕜 (j+1) p,
      ∀ f α, sobolevDerivative (L f) α =ᵐ[volume] cutJet W j f b α := by
  obtain ⟨C,_,hc⟩ := smoothEstimate (𝕜 := 𝕜) W j b p ha hg
  choose F hF using fun f : WholeTests (n+1) 𝕜 => cutSobolev W j f b p
    (fun α => (hc f α).trans_lt ENNReal.ofReal_lt_top)
  have h (f) : sobolevUnderlying (F f) =ᵐ[volume.restrict ((⊤ : Opens X) : Set _)]
      cutJet W j f b Z := ae_restrict_of_ae (hF f Z)
  obtain ⟨L,hL⟩ := underlyingLinear F (fun f => cutJet W j f b Z) h (by
    intro u v c x
    rw [cutZero,cutZero,cutZero,joinedLinear,smul_add,smul_comm (b x) c])
  exact ⟨L,fun f α => by rw [hL]; exact hF f α⟩

lemma realizeNorm (f : T) {u : Sobolev 𝕜 W.G (j+1) p} (h : Realizes f u) :
    ‖u‖ = inputSize W j f p := by
  rw [sobolev_norm]
  exact Finset.sum_congr rfl fun α _ => (Lp.norm_def _).trans
    (congrArg ENNReal.toReal (eLpNorm_congr_ae (h α)))

lemma extendTests (𝕜 : Type) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (b : WholeTests (n+1) ℝ) {a : Domain n → ℝ} (ha : Continuous a) (hg : fitsGraph W a)
    (hG : IsGlobalEpigraph W.G) :
    ∃ E : Sobolev 𝕜 W.G (j+1) p →L[𝕜] WholeW (n+1) 𝕜 (j+1) p,
      ∀ (f : WholeTests (n+1) 𝕜) u, Realizes f u →
      ∀ α, sobolevDerivative (E u) α =ᵐ[volume] cutJet W j f b α := by
  obtain ⟨L,hL⟩ := testMap W j 𝕜 p
  obtain ⟨F,hF⟩ := smoothMap W j 𝕜 p b ha hg
  obtain ⟨C,hc,h⟩ := smoothEstimate (𝕜 := 𝕜) W j b p ha hg
  have hd : DenseRange L := by
    intro u
    obtain ⟨φ,hφ⟩ := graphDensity W.G hG (j+1) (by omega) p hp u
    have ht : Tendsto (fun i => L (φ i)) atTop (𝓝 u) :=
      graphTendsto (fun _ => EventuallyEq.rfl) hφ (fun i => hL (φ i))
    exact mem_closure_of_tendsto ht (Eventually.of_forall fun i => ⟨φ i,rfl⟩)
  have hn : ∃ D : ℝ, ∀ x, ‖F x‖ ≤ D * ‖L x‖ := by
    refine ⟨Fintype.card (SobolevIndex (n+1) (j+1)) * C,fun f => ?_⟩
    rw [mul_assoc,sobolev_norm]
    calc
      _ ≤ ∑ _α : SobolevIndex (n+1) (j+1), C * ‖L f‖ := by
        apply Finset.sum_le_sum
        intro α _
        have he : sobolevDerivative (F f) α =ᵐ[volume.restrict ((⊤ : Opens X) : Set _)] cutJet W j f b α := ae_restrict_of_ae (hF f α)
        rw [Lp.norm_def,eLpNorm_congr_ae he,Opens.coe_top,Measure.restrict_univ]
        have hh := h f α
        rw [← realizeNorm W j f (hL f)] at hh
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hh).trans_eq
          (ENNReal.toReal_ofReal (by positivity))
      _ = _ := by simp
  let complete := sobolev_complete (𝕜 := 𝕜) (⊤ : Opens X) (j+1) p
  refine ⟨F.extendOfNorm L,fun f u hu α => ?_⟩
  have e : u = L f := sobolevUnderlying_injective _ _ _
    (Lp.ext (hu.zero.trans (hL f).zero.symm))
  rw [e,LinearMap.extendOfNorm_eq hd hn]
  exact hF f α
end Linearity

lemma passOperator {E : Sobolev 𝕜 G m p →L[𝕜] WholeW d 𝕜 m p}
    {u : Sobolev 𝕜 G m p} {v : ℕ → Sobolev 𝕜 G m p} {χ : Space d → 𝕜}
    (ht : Tendsto v atTop (𝓝 u))
    (h : ∀ i, sobolevUnderlying (E (v i)) =ᵐ[volume.restrict G]
        fun x => χ x * sobolevUnderlying (v i) x)
    (hs : ∀ i, ∀ᵐ x ∂volume, x ∉ tsupport χ → sobolevUnderlying (E (v i)) x = 0) :
    (sobolevUnderlying (E u) =ᵐ[volume.restrict G] fun x => χ x * sobolevUnderlying u x) ∧
      ∀ᵐ x ∂volume, x ∉ tsupport χ → sobolevUnderlying (E u) x = 0 := by
  have ho : Tendsto (fun i => sobolevUnderlying (E (v i))) atTop (𝓝 (sobolevUnderlying (E u))) :=
    ((sobolevUnderlyingCLM (⊤ : Opens (Space d)) m p).continuous.tendsto _).comp
      ((E.continuous.tendsto u).comp ht)
  obtain ⟨r,hr,hr0⟩ := (tendstoInMeasure_of_tendsto_Lp ho).exists_seq_tendsto_ae
  have hr' : ∀ᵐ x ∂volume, Tendsto (fun i => sobolevUnderlying (E (v (r i))) x) atTop (𝓝 (sobolevUnderlying (E u) x)) := by simpa only [Opens.coe_top,Measure.restrict_univ] using hr0
  constructor
  · have hi : Tendsto (fun i => sobolevUnderlying (v (r i))) atTop (𝓝 (sobolevUnderlying u)) :=
      ((sobolevUnderlyingCLM G m p).continuous.tendsto u).comp (ht.comp hr.tendsto_atTop)
    obtain ⟨s,hs',hs''⟩ := (tendstoInMeasure_of_tendsto_Lp hi).exists_seq_tendsto_ae
    filter_upwards [ae_restrict_of_ae hr',hs'',ae_all_iff.mpr h] with x hx hy hz
    exact tendsto_nhds_unique (hx.comp hs'.tendsto_atTop)
      ((hy.const_mul (χ x)).congr' (Eventually.of_forall fun i => (hz (r (s i))).symm))
  · filter_upwards [hr',ae_all_iff.mpr hs] with x hx hy hnot
    exact tendsto_nhds_unique hx (tendsto_nhds_of_eventually_eq
      (Eventually.of_forall fun i => hy (r i) hnot))

def scalarCut (𝕜 : Type) [RCLike 𝕜] (b : WholeTests d ℝ) (x : Space d) : 𝕜 :=
  b x • (1 : 𝕜)

lemma scalarCut_support (𝕜 : Type) [RCLike 𝕜] (b : WholeTests d ℝ) :
    tsupport (scalarCut 𝕜 b) = tsupport b := by
  unfold tsupport
  congr 1
  ext x
  simp [Function.mem_support,scalarCut]

section Finite
variable (j : ℕ) (b : WholeTests (n+1) ℝ)
local notation "X" => Space (n+1)
local notation "Z" => zeroSobolevIndex (n+1) (j+1)

lemma finiteOperator (𝕜 : Type) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {a : Domain n → ℝ} (ha : Continuous a) (hg : fitsGraph W a)
    (hG : IsGlobalEpigraph W.G) :
    ∃ E : Sobolev 𝕜 W.G (j+1) p →L[𝕜] WholeW (n+1) 𝕜 (j+1) p,
      GraphOperator (scalarCut 𝕜 b) E ∧
      ∀ (f : WholeTests (n+1) 𝕜) u, Realizes f u →
      ∀ α, sobolevDerivative (E u) α =ᵐ[volume] cutJet W j f b α := by
  obtain ⟨E,hE⟩ := extendTests W j 𝕜 p hp b ha hg hG
  refine ⟨E,?_,hE⟩
  intro u
  obtain ⟨φ,hφ⟩ := graphDensity W.G hG (j+1) (by omega) p hp u
  choose v hv using fun i => realizesTest W.G j p (φ i)
  refine passOperator (graphTendsto (fun _ => EventuallyEq.rfl) hφ hv) ?_ ?_
  · intro i
    filter_upwards [ae_restrict_mem W.G.isOpen.measurableSet,
      ae_restrict_of_ae (hE _ _ (hv i) Z),(hv i).zero] with x hx he hu
    have ho : x ∉ outsideSet W := by
      change x ∈ (W.G : Set _) at hx
      rw [hg.1] at hx
      rw [outsideSet,hg.2]
      change a (fun i => x i.castSucc) < x (Fin.last n) at hx
      exact not_lt.mpr hx.le
    unfold sobolevUnderlying at hu ⊢
    rw [he,hu,cutZero]
    simp [joined,ho,ambientJet,zeroSobolevIndex,multiPartial,partialWord,scalarCut]
  · intro i
    rw [scalarCut_support]
    filter_upwards [hE _ _ (hv i) Z] with x hx hnot
    exact hx.trans (cutOff W j _ b Z x hnot)

end Finite

end JointAnalysis.AN11.Exterior

namespace JointAnalysis.AN11
open Exterior

set_option maxHeartbeats 800000 in
/-- Local extension across a globally Lipschitz graph. The endpoint operator
agrees in every derivative with the finite construction at exponent one. -/
theorem graphExtension : Expected.graphExtension := by
  intro n 𝕜 _ G hG m hm K hK
  obtain ⟨W,a,L,rfl,ha,hg⟩ := cover_of_epigraph hG
  cases m with
  | zero => omega
  | succ j =>
    obtain ⟨b,_,V,hV,_,hb⟩ := P102.U4.cutoff (n+1) (⊤ : Opens (Space (n+1))) (⟨K,hK⟩ : Compacts (Space (n+1))) (show K ⊆ Set.univ from subset_univ K)
    have he : ∀ᶠ x in 𝓝ˢ K, scalarCut 𝕜 b x = 1 := by
      filter_upwards [V.isOpen.mem_nhdsSet.mpr hV] with x hx
      simp [scalarCut,hb x hx]
    refine ⟨scalarCut 𝕜 b,b.contDiff.smul contDiff_const,?_,he,?_,?_⟩
    · unfold HasCompactSupport
      rw [scalarCut_support]
      exact b.hasCompactSupport
    · intro p _ hp
      obtain ⟨E,hE,_⟩ := finiteOperator W j b 𝕜 p hp ha.continuous hg hG
      exact ⟨E,hE⟩
    · obtain ⟨E,hE,hjet⟩ := finiteOperator W j b 𝕜 1 ENNReal.one_ne_top ha.continuous hg hG
      obtain ⟨C,hc,h⟩ := smoothEstimate (𝕜 := 𝕜) W j b ⊤ ha.continuous hg
      have hbound : SmoothTopBound E C := by
        intro f u hu α
        rw [eLpNorm_congr_ae (hjet f u hu α)]
        exact h f α
      exact ⟨E,hE,supportedSpace 𝕜 W.G (j+1) K,fun _ => Iff.rfl,
        endpointMap hG hK hc hbound he hE⟩

end JointAnalysis.AN11
