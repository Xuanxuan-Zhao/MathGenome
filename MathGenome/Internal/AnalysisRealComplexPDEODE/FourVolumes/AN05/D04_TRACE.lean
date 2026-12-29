import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.D04_TRACE
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.CoefficientMass
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
noncomputable section
open MeasureTheory TopologicalSpace Filter Finset
open scoped ENNReal Topology
namespace FourVolumes.AN05.D04_TRACE
open CoefficientMass StrongCone
variable {n p : ℕ} {Ω : Opens (Cn n)}

abbrev D (Ω : Opens (Cn n)) := SmoothTest Ω ℂ
abbrev L (Ω : Opens (Cn n)) := ScalarDistribution Ω ℂ

def LocalBound {A : Type} (F : ℕ → A → L Ω) : Prop :=
  ∀ K : Set (Cn n), IsCompact K → K ⊆ Ω →
    ∃ B : ℝ, 0 < B ∧ ∀ i a (f : D Ω) (r : ℝ), 0 ≤ r →
      tsupport f ⊆ K → (∀ x, ‖f x‖ ≤ r) → ‖F i a f‖ ≤ B * r

def words (p : ℕ) (T : ℕ → Current Ω) (i : ℕ) (a : Word n (n-p)) : L Ω :=
  (T i).comp (testMap (prodForm a))

lemma wordsBound (hn : 1 ≤ n) (T : ℕ → Current Ω) (τ : ℕ → Measure (Cn n))
    (ht : ∀ i, PositiveCurrent p (T i)) (hτ : ∀ i, IsTraceMeasure p (T i) (τ i))
    (hb : ∀ K, IsCompact K → K ⊆ (Ω : Set _) → ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ i, τ i K ≤ C) :
    LocalBound (words p T) := by
  intro K hk hs
  obtain ⟨χ,hχ,h1⟩ := PositiveMeasure.cutoff hk hs
  obtain ⟨C,hC,hb'⟩ := hb _ χ.hasCompactSupport χ.tsupport_subset
  have hsc := scalePos hn (n-p)
  refine ⟨scale n (n-p) * C.toReal + 1, by positivity, ?_⟩
  intro i a f r hr hf hfr
  have ht' : ‖traceAction p (T i) (liftReal χ)‖ ≤ C.toReal := by
    rw [(hτ i).2]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := tsupport χ) (fun x hx => by simp [liftReal,image_eq_zero_of_notMem_tsupport hx])]
    have hle := hb' i
    apply (norm_setIntegral_le_of_norm_le_const (hle.trans_lt hC) (C := 1) ?_).trans
    · rw [one_mul]
      exact ENNReal.toReal_mono hC.ne hle
    intro x _
    change ‖(χ x : ℂ)‖ ≤ 1
    simpa [Real.norm_eq_abs,abs_of_nonneg (hχ x).1] using (hχ x).2
  have ha : (pair (T i) (prodForm a) χ).re ≤ scale n (n-p) * C.toReal := by
    apply le_trans (single_le_sum (s := univ)
      (f := fun b : Word n (n-p) => (pair (T i) (prodForm b) χ).re)
      (fun b _ => (pairPos (ht i) b χ (fun x => (hχ x).1)).2) (mem_univ a))
    change ∑ b : Word n (n-p), (action (T i) (liftReal χ) (prodForm b)).re ≤ _
    rw [← Complex.re_sum,← map_sum,prodSum,map_smul]
    change ((8 * n : ℂ)^(n-p) • traceAction p (T i) (liftReal χ)).re ≤ _
    apply (Complex.re_le_norm _).trans
    rw [norm_smul, norm_pow, norm_mul]
    simpa [scale] using mul_le_mul_of_nonneg_left ht' hsc.le
  obtain ⟨μ,hm,he⟩ := wordMeasure (ht i) a
  have hi : Integrable χ μ := (testIntegrable hm (liftReal χ)).re
  change (action (T i) (liftReal χ) (prodForm a)).re ≤ _ at ha
  rw [he] at ha
  change (∫ x, (χ x : ℂ) ∂μ).re ≤ _ at ha
  rw [integral_complex_ofReal,Complex.ofReal_re] at ha
  change ‖action (T i) f (prodForm a)‖ ≤ _
  rw [he]
  apply (norm_integral_le_of_norm_le (hi.mul_const r) ?_).trans
  · rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right (ha.trans (le_add_of_nonneg_right zero_le_one)) hr
  refine Eventually.of_forall fun x => ?_
  by_cases hx : x ∈ K
  · rw [h1 x hx,one_mul]
    exact hfr x
  rw [image_eq_zero_of_notMem_tsupport (mt (@hf x) hx),norm_zero]
  exact mul_nonneg (hχ x).1 hr

lemma denseTests (Ω : Opens (Cn n)) (K : Compacts (Cn n)) :
    ∃ g : ℕ → D Ω, ∀ f : D Ω, tsupport f ⊆ (K : Set _) →
      ∀ ε : ℝ, 0 < ε → ∃ j, tsupport (f - g j) ⊆ (K : Set _) ∧
        ∀ x, ‖(f - g j) x‖ ≤ ε := by
  let X := {f : D Ω // tsupport f ⊆ (K : Set _)}
  let R : X → C(K, ℂ) := fun f => ⟨fun x => f.val x, f.val.continuous.comp continuous_subtype_val⟩
  have : Nonempty X := ⟨⟨0, by change tsupport (fun _ : Cn n => (0 : ℂ)) ⊆ _; simp⟩⟩
  letI : Nonempty (Set.range R) := Set.range_nonempty R |>.to_subtype
  obtain ⟨u,hu⟩ := exists_dense_seq (Set.range R)
  choose v hv using fun j => (u j).property
  refine ⟨fun j => (v j).val,fun f hf ε hε => ?_⟩
  obtain ⟨j,hj⟩ := Metric.denseRange_iff.mp hu ⟨R ⟨f,hf⟩,Set.mem_range_self _⟩ ε hε
  change dist (R ⟨f,hf⟩) (u j).val < ε at hj
  rw [← hv,dist_eq_norm] at hj
  have hs : tsupport (f - (v j).val) ⊆ (K : Set _) :=
    (tsupport_sub f (v j).val).trans (Set.union_subset hf (v j).property)
  refine ⟨j,hs,fun x => ?_⟩
  by_cases hx : x ∈ (K : Set _)
  · exact ((R ⟨f,hf⟩ - R (v j)).norm_coe_le_norm ⟨x,hx⟩).trans hj.le
  rw [image_eq_zero_of_notMem_tsupport (mt (@hs x) hx),norm_zero]
  exact hε.le

variable {A : Type} {F : ℕ → A → L Ω}

lemma diagonal [Countable A] (h : LocalBound F) (g : ℕ → ℕ → D Ω) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ a k j, CauchySeq (fun i => F (s i) a (g k j)) := by
  let X := A × ℕ × ℕ
  let u : ℕ → X → ℂ := fun i t => F i t.1 (g t.2.1 t.2.2)
  have bd (t : X) : ∃ r, ∀ i, u i t ∈ Metric.closedBall (0 : ℂ) r := by
    let f := g t.2.1 t.2.2
    obtain ⟨B,_,hb⟩ := h _ f.hasCompactSupport f.tsupport_subset
    obtain ⟨C,hC⟩ := f.hasCompactSupport.exists_bound_of_continuous f.continuous
    refine ⟨B * |C|,fun i => ?_⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    exact hb i t.1 f _ (abs_nonneg _) (Set.Subset.refl _) (fun x => (hC x).trans (le_abs_self _))
  choose r hr using bd
  obtain ⟨y,_,s,hs,hy⟩ :=
    (isCompact_univ_pi fun t => isCompact_closedBall (0 : ℂ) (r t)).tendsto_subseq
      (x := u) (fun i t _ => hr t i)
  exact ⟨s,hs,fun a k j => (tendsto_pi_nhds.mp hy (a,k,j)).cauchySeq⟩

lemma extract [Countable A] (h : LocalBound F) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ a (f : D Ω), ∃ z, Tendsto (fun i => F (s i) a f) atTop (𝓝 z) := by
  letI : LocallyCompactSpace Ω := Ω.isOpen.locallyCompactSpace
  let E := CompactExhaustion.choice Ω
  let K : ℕ → Compacts (Cn n) := fun k =>
    ⟨Subtype.val '' E k,(E.isCompact k).image continuous_subtype_val⟩
  choose g hg using fun k => denseTests Ω (K k)
  obtain ⟨s,hs,hd⟩ := diagonal h g
  refine ⟨s,hs,fun a f => cauchySeq_tendsto_of_complete ?_⟩
  have hc : IsCompact ((Subtype.val : Ω → Cn n) ⁻¹' tsupport f) := by
    rw [Subtype.isCompact_iff,Set.image_preimage_eq_of_subset]
    · exact f.hasCompactSupport
    · rw [Subtype.range_coe]; exact f.tsupport_subset
  obtain ⟨k,hk⟩ := E.exists_superset_of_isCompact hc
  have hf : tsupport f ⊆ (K k : Set _) := fun x hx =>
    ⟨⟨x,f.tsupport_subset hx⟩,hk hx,rfl⟩
  obtain ⟨B,hB,hb⟩ := h _ (K k).isCompact (by rintro _ ⟨x,_,rfl⟩; exact x.property)
  refine Metric.cauchySeq_iff.mpr fun ε he => ?_
  obtain ⟨j,hj,hj'⟩ := hg k f hf (ε / 3 / B) (by positivity)
  have near (i) : dist (F (s i) a f) (F (s i) a (g k j)) ≤ ε / 3 := by
    rw [dist_eq_norm,← map_sub]
    exact (hb _ _ _ _ (by positivity) hj hj').trans (by rw [mul_div_cancel₀ _ hB.ne'])
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp (hd a k j) (ε / 3) (by positivity)
  refine ⟨N,fun i hi l hl => ?_⟩
  apply lt_of_le_of_lt (dist_triangle4 _ (F (s i) a (g k j)) (F (s l) a (g k j)) _)
  rw [dist_comm (F (s l) a (g k j)) (F (s l) a f)]
  linarith [near i,near l,hN i hi l hl]

lemma extractCLM [Countable A] (h : LocalBound F) :
    ∃ (s : ℕ → ℕ) (G : A → L Ω), StrictMono s ∧
      ∀ a (f : D Ω), Tendsto (fun i => F (s i) a f) atTop (𝓝 (G a f)) := by
  obtain ⟨s,hs,hl⟩ := extract h
  choose g hg using hl
  let M (a : A) : D Ω →ₗ[ℂ] ℂ :=
    { toFun := g a
      map_add' := fun x y => tendsto_nhds_unique (hg a (x+y))
        (((hg a x).add (hg a y)).congr (fun i => (map_add (F (s i) a) x y).symm))
      map_smul' := fun c x => tendsto_nhds_unique (hg a (c • x))
        (((hg a x).const_smul c).congr (fun i => (map_smul (F (s i) a) c x).symm)) }
  have hc (a : A) : Continuous (M a) := by
    rw [TestFunction.continuous_iff_continuous_comp]
    intro K hK
    obtain ⟨B,_,hb⟩ := h _ K.isCompact hK
    let X := ContDiffMapSupportedIn (Cn n) ℂ ⊤ K
    let Q := (M a).comp (TestFunction.ofSupportedInCLM ℂ hK).toLinearMap
    let R : X →L[ℂ] BoundedContinuousFunction (Cn n) ℂ :=
      ContDiffMapSupportedIn.toBoundedContinuousFunctionCLM ℂ
    apply continuous_of_continuousAt_zero Q
    rw [ContinuousAt,map_zero]
    have ht : Tendsto (fun x => B * ‖R x‖) (𝓝 0) (𝓝 0) := by
      simpa [ContinuousAt] using (R.continuous.continuousAt (x := 0)).norm.const_mul B
    apply squeeze_zero_norm _ ht
    intro x
    exact le_of_tendsto (hg a (TestFunction.ofSupportedIn hK x)).norm
      (Eventually.of_forall fun i => hb (s i) a _ _ (norm_nonneg _) x.tsupport_subset
        (fun z => (R x).norm_coe_le_norm z))
  exact ⟨s,fun a => ⟨M a,hc a⟩,hs,hg⟩

lemma positiveLimit {T : ℕ → Current Ω} {S : Current Ω}
    (hT : ∀ i, PositiveCurrent p (T i)) (h : weakCurrentLimit T atTop S) :
    PositiveCurrent p S := by
  refine ⟨⟨(hT 0).1.1,(hT 0).1.2.1,fun φ => ?_⟩,fun φ hφ => ?_⟩
  · exact tendsto_nhds_unique (h φ) ((h (typePart (n-p) (n-p) φ)).congr
      (fun i => ((hT i).1.2.2 φ).symm))
  exact ⟨tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp (h φ))
    (tendsto_const_nhds.congr (fun i => ((hT i).2 φ hφ).1.symm)),
    ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp (h φ))
      (Eventually.of_forall fun i => ((hT i).2 φ hφ).2)⟩

theorem traceCompactness : Expected.traceCompactness := by
  intro n hn Ω p T τ hT hτ hb
  obtain ⟨s,G,hs,hG⟩ := extractCLM (wordsBound hn T τ hT hτ hb)
  let S : Current Ω := ∑ I : Idx n, ∑ J : Idx n, ∑ a : Word n (n-p),
    weight (n-p) I J a • (G a).comp (proj I J)
  have hw : weakCurrentLimit (T ∘ s) atTop S := by
    intro φ
    have eq (i : ℕ) : (T ∘ s) i φ = ∑ I : Idx n, ∑ J : Idx n, ∑ a : Word n (n-p),
        weight (n-p) I J a * words p T (s i) a (φ I J) := by
      choose ν _ h using wordMeasure (hT (s i))
      rw [Function.comp_apply,expansionTest (hT (s i)) h]
      unfold expansion
      refine sum_congr rfl fun I _ => sum_congr rfl fun J _ => sum_congr rfl fun a _ => ?_
      rw [← h]
      rfl
    simp only [eq,S,_root_.sum_apply,smul_apply,
      ContinuousLinearMap.comp_apply,smul_eq_mul]
    exact tendsto_finsetSum _ fun I _ => tendsto_finsetSum _ fun J _ =>
      tendsto_finsetSum _ fun a _ => tendsto_const_nhds.mul (hG a (φ I J))
  exact ⟨s,S,hs,positiveLimit (fun i => hT (s i)) hw,hw⟩

theorem traceControlsPositiveCurrent : Expected.traceControlsPositiveCurrent :=
  ⟨CoefficientMass.coefficientMass,CoefficientMass.zeroOfZeroTrace,traceCompactness⟩

end FourVolumes.AN05.D04_TRACE
