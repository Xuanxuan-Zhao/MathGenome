import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.D01_TREE_HAAR
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.D01_HAAR_BASIS
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.D01_ADAPTIVE_INTERFACE
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.TreeSpace
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.TermData
open MeasureTheory
open scoped Classical NNReal ENNReal
namespace JointExpansions.AN13.Grid
open private sum_ae in_omega from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.D01_HAAR_BASIS
open private graphMeasurable from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.D01_ADAPTIVE_INTERFACE

theorem treeSelection : Expected.treeSelection := by
  refine ⟨@treeBasis, ?_⟩
  intro d t
  constructor
  · rintro (_|⟨⟨q,hq⟩,e⟩) (_|⟨⟨r,hr⟩,f⟩) <;> simp [selectedIndex]
  intro K _ B hB i
  refine (hB _).trans ?_
  cases i with
  | none =>
    filter_upwards [in_omega d] with x hx
    simp [selectedIndex,haarValue,treeHaar,hx]
  | some i => exact Filter.EventuallyEq.rfl

variable {d : ℕ} {K : Type} [RCLike K]

theorem leafTerm (t : Tree d) (B : HaarSystem d K)
    (hB : ∀ i, ⇑(B i) =ᵐ[domainMeasure d] haarValue K i)
    (u : leafSpace K t) {n : ℕ} (ht : complexity t ≤ n) :
    ∃ g ∈ termSet B n, ⇑g =ᵐ[domainMeasure d] u.val := by
  obtain ⟨b,hb,_⟩ := (treeBasis t K).1
  let a := b.repr u
  let v := fun i => B (selectedIndex t i)
  refine ⟨∑ i, a i • v i, ⟨Finset.univ.image (selectedIndex t), ?_, ?_⟩, ?_⟩
  · exact Finset.card_image_le.trans (by rw [Finset.card_univ, treeIndexCard]; exact ht)
  · apply Submodule.sum_mem
    intro i hi
    exact Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨selectedIndex t i, Finset.mem_image_of_mem _ hi, rfl⟩)
  · have he := sum_ae Finset.univ (fun i => a i) v (fun i => (b i).val) (by
      intro i
      simpa only [funext (hb i)] using treeSelection.2 t |>.2 K B hB i)
    filter_upwards [he] with x hx
    rw [hx]
    simpa only [Submodule.coe_sum,Finset.sum_apply,Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,a] using
      congrArg (fun w : leafSpace K t => w.val x) (b.sum_repr u)

private lemma avgLeaf (t : Tree d) (f : Point d → ℝ) :
    (fun x => ((leafAverages t f x : ℝ) : K)) ∈ leafSpace K t := by
  constructor
  · intro x hx
    have h (q : Cube d) : x ∉ box q := fun h => hx (box_subset_omega q h)
    simp [leafAverages,cellAverages,h]
  intro q hq x hx y hy
  have e (z : Point d) (hz : z ∈ box q) : leafAverages t f z = cubeAverage q f := by
    unfold leafAverages cellAverages
    rw [Finset.sum_eq_single_of_mem q hq, Set.indicator_of_mem hz]
    intro r hr hn
    exact Set.indicator_of_notMem (fun h => Set.disjoint_left.mp
      ((leafPartition t).2.1 hr hq hn) h hz) _
  simp only [e x hx,e y hy]

private lemma transfer (B : HaarSystem d K)
    (hB : ∀ i, ⇑(B i) =ᵐ[domainMeasure d] haarValue K i)
    (f : Point d → ℝ) (F : Lp K 2 (domainMeasure d))
    (hf : ⇑F =ᵐ[domainMeasure d] fun x => (f x : K))
    (t : Tree d) {n : ℕ} (ht : complexity t ≤ n) {r : ℝ} (hr : 0 ≤ r)
    (he : eLpNorm (f - leafAverages t f) 2 (domainMeasure d) ≤ ENNReal.ofReal r) :
    termError B n F ≤ r := by
  obtain ⟨g,hg,hv⟩ := leafTerm t B hB ⟨_,avgLeaf t f⟩ ht
  refine (Metric.infDist_le_dist_of_mem hg).trans ?_
  rw [dist_eq_norm,Lp.norm_def]
  apply ENNReal.toReal_le_of_le_ofReal hr
  refine le_trans (eLpNorm_mono_ae (Lp.aestronglyMeasurable (F-g)) ?_) he
  filter_upwards [Lp.coeFn_sub F g,hf,hv] with x hx h1 h2
  change g x = ((leafAverages t f x : ℝ) : K) at h2
  rw [hx,Pi.sub_apply,h1,h2,← RCLike.ofReal_sub,RCLike.norm_ofReal,
    Pi.sub_apply,Real.norm_eq_abs]

private lemma liftIndicator (K : Type) [RCLike K] (f : Point d → ℝ)
    (hm : AEStronglyMeasurable f (domainMeasure d))
    (h : ∀ x, f x = 0 ∨ f x = 1) :
    ∃ F : Lp K 2 (domainMeasure d), ⇑F =ᵐ[domainMeasure d] fun x => (f x : K) := by
  have : IsFiniteMeasure (domainMeasure d) := by
    constructor
    have e : omega d = box (root d) := by ext; simp [omega,box,root]
    rw [domainMeasure,Measure.restrict_apply_univ,e,(boxGeometry _).2.1]
    exact ENNReal.ofReal_lt_top
  have H : MemLp (fun x => (f x : K)) 2 (domainMeasure d) := by
    apply MemLp.of_bound (RCLike.continuous_ofReal.comp_aestronglyMeasurable hm) 1
    filter_upwards with x
    rcases h x with hx|hx <;> simp [hx]
  exact ⟨H.toLp _,H.coeFn_toLp⟩

theorem treeGraphRate : Expected.treeGraphRate := by
  intro m hm L
  obtain ⟨C,hC,h⟩ := adaptiveGraph m hm 2 (by norm_num) L
  refine ⟨C,hC,?_⟩
  intro φ hφ hl K _ B hB
  obtain ⟨F,hF⟩ := liftIndicator K (graphStep φ) (graphMeasurable hl)
    (by intro x; unfold graphStep; split <;> simp)
  refine ⟨F,hF,?_⟩
  intro n hn
  obtain ⟨t,ht,he⟩ := h φ hφ hl n hn
  apply transfer B hB _ F hF t ht (by positivity)
  norm_num at he
  exact he

theorem treeStepRate : Expected.treeStepRate := by
  intro c hc K _ B hB
  let f := fun x : Point 1 => if c < x 0 then (1 : ℝ) else 0
  have hm : MeasurableSet {x : Point 1 | c < x 0} :=
    measurableSet_lt measurable_const (PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0).measurable
  have hf : AEStronglyMeasurable f (domainMeasure 1) :=
    aestronglyMeasurable_const.indicator hm
  obtain ⟨F,hF⟩ := liftIndicator K f hf (by intro x; unfold f; split <;> simp)
  refine ⟨F,?_,?_⟩
  · filter_upwards [hF] with x hx
    rw [hx]
    unfold f
    split <;> simp
  intro n hn
  obtain ⟨t,ht,he⟩ := adaptiveStep c hc n hn
  apply transfer B hB f F hF t ht (by positivity)
  simpa [f] using he 2 (by norm_num) (0 : ℝ) 1

end JointExpansions.AN13.Grid
