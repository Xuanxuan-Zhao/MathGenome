import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Geodesics
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.ConvexNormalNeighborhoods
import Mathlib.Analysis.Matrix.Order
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.GaugeOpen
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.GaugeClosed
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultD02_01
import MathGenome.Internal.FourierSobolev.P102.U4.ChainProduct
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

noncomputable section
open MeasureTheory P102.U4 Filter
open scoped ENNReal NNReal ContDiff Topology
namespace IndexGeometry.GEO12.Critical
open BoundaryHodge GaugeBounds GaugeClosed
open GaugeSpaces (value Coeff strength Connection GaugeMap Acts)
open Gauge (Mat StructureGroup)
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000
abbrev I := Set.Icc (0 : ℝ) 1
abbrev K := Metric.closedBall (0 : X) 1
variable {r : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

lemma map_bound (s : I) (hs : 0 < (s : ℝ)) :
    μ.map (fun x : X => (s : ℝ) • x) ≤ (ENNReal.ofReal ((s : ℝ)^4))⁻¹ • μ := by
  let f := fun x : X => (s : ℝ) • x
  have hf : Measurable f := by unfold f; fun_prop
  have hm : (volume : Measure X).map f = (ENNReal.ofReal ((s : ℝ)^4))⁻¹ • volume := by
    unfold f
    rw [Measure.map_addHaar_smul volume hs.ne']
    simp only [X, finrank_euclideanSpace, Fintype.card_fin,
      abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hs.le 4)),
      ENNReal.ofReal_inv_of_pos (pow_pos hs 4)]
  have h : (ball : Set X) ⊆ f ⁻¹' (ball : Set X) := by
    intro x hx
    change _ ∈ Metric.ball (0 : X) 1 at hx
    change (s : ℝ) • x ∈ Metric.ball (0 : X) 1
    rw [Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hs]
    rw [Metric.mem_ball,dist_zero_right] at hx
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) s.2.2) hx
  have H := Measure.map_mono (Measure.restrict_mono_set (volume : Measure X) h) hf
  rw [← Measure.restrict_map hf ball.isOpen.measurableSet,hm,Measure.restrict_smul] at H
  exact H

lemma pull_ae (s : I) (hs : 0 < (s : ℝ)) {P : X → Prop} (h : ∀ᵐ x ∂μ, P x) :
    ∀ᵐ x ∂μ, P ((s : ℝ) • x) :=
  ae_of_ae_map (by fun_prop : AEMeasurable (fun x : X => (s : ℝ) • x) μ)
    (ae_mono (map_bound s hs) (Measure.ae_smul_measure h _))

lemma scale (s : I) (f : X → ℂ) :
    eLpNorm (fun x => ((s : ℝ)^2) • f ((s : ℝ) • x)) 2 μ ≤ eLpNorm f 2 μ := by
  rcases s.2.1.eq_or_lt with hz|hs
  · simp [← hz]
  let d := fun x : X => (s : ℝ) • x
  have hd : MeasurableEmbedding d :=
    (Homeomorph.smulOfNeZero (s : ℝ) hs.ne' (α := X)).measurableEmbedding
  change eLpNorm (((s : ℝ)^2) • (f ∘ d)) 2 μ ≤ _
  rw [eLpNorm_const_smul,← hd.eLpNorm_map_measure]
  refine le_trans (mul_le_mul_right (eLpNorm_mono_measure f (map_bound s hs)) _) ?_
  rw [eLpNorm_smul_measure_of_ne_zero (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top),
    smul_eq_mul,← mul_assoc,Real.enorm_eq_ofReal (sq_nonneg _),ENNReal.inv_rpow,
    ENNReal.ofReal_pow hs.le, ENNReal.ofReal_pow hs.le,← ENNReal.rpow_natCast_mul]
  norm_num
  rw [ENNReal.mul_inv_cancel (by positivity) (by finiteness),one_mul]

local instance : IsFiniteMeasure μ :=
  isFiniteMeasure_restrict.mpr Metric.isBounded_ball.measure_lt_top.ne

lemma liftScalar (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : X → ℂ) (hf : ContDiffOn ℝ ∞ f K) :
    ∃ w : Sobolev ℂ ball 1 p, (sobolevUnderlying w : X → ℂ) =ᵐ[μ] f := by
  have hK : UniqueDiffOn ℝ K := uniqueDiffOn_convex (convex_closedBall (0 : X) 1)
    ⟨0,interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball
      (Metric.mem_ball_self one_pos)⟩
  have mem (g : X → ℂ) (hg : ContinuousOn g K) : MemLp g p μ := by
    obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : X) 1).exists_bound_of_continuousOn hg
    exact MemLp.of_bound ((hg.mono Metric.ball_subset_closedBall).aestronglyMeasurable
      ball.isOpen.measurableSet) C ((ae_restrict_mem ball.isOpen.measurableSet).mono
        fun x hx => hC x (Metric.ball_subset_closedBall hx))
  let d := fun (i : D) x => fderiv ℝ f x (coordinateVector 4 i)
  have hd (i : D) : MemLp (d i) p μ := by
    apply (mem _ (((contDiffOn_infty_iff_fderivWithin hK).mp hf).2.continuousOn.clm_apply
      (continuousOn_const (c := coordinateVector 4 i)))).ae_eq
    filter_upwards [ae_restrict_mem ball.isOpen.measurableSet] with x hx
    exact congrArg (fun L : X →L[ℝ] ℂ => L (coordinateVector 4 i))
      (fderivWithin_of_mem_nhds (mem_of_superset (ball.isOpen.mem_nhds hx) Metric.ball_subset_closedBall))
  have H := mem f hf.continuousOn
  have reg {g : X → ℂ} (h : MemLp g p μ) :
      regularDistribution ball (h.toLp g) = regularDistribution ball g :=
    (regular_injectivity 4 ℂ ball _ _ (domainLp_locallyIntegrable ball p _)
      (locallyIntegrableOn_of_locallyIntegrable_restrict (h.locallyIntegrable Fact.out))).mpr h.coeFn_toLp
  obtain ⟨w,hw,_⟩ := firstOrder_graph ball p (H.toLp f) (fun i => (hd i).toLp (d i)) (by
    intro i
    rw [reg,reg]
    simpa only [multiPartial, Multiset.sort_singleton, partialWord, d] using
      derivative_classicalCompatibility 4 ℂ ball {i} f
        ((hf.mono Metric.ball_subset_closedBall).of_le (by simp)))
  exact ⟨w,by rw [hw]; exact H.coeFn_toLp⟩

lemma liftForms (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : D → X → Mat r)
    (hf : ∀ i u v, ContDiffOn ℝ ∞ (fun x => f i x u v) K) :
    ∃ a : Forms r p, ∀ i, value (a i) =ᵐ[μ] f i := by
  choose a ha using fun i u v => liftScalar p _ (hf i u v)
  refine ⟨a,fun i => ?_⟩
  filter_upwards [ae_all_iff.mpr fun u => ae_all_iff.mpr (ha i u)] with x hx
  exact Matrix.ext (hx)

/-- Specialization data for the Euclidean ball. -/
def euclidean : Metrics Unit where
  inv _ _ := 1
  positive _ _ _ := Matrix.PosDef.one
  smooth _ _ _ := contDiffOn_const
  jets n i j := by
    have hK : UniqueDiffOn ℝ K := uniqueDiffOn_convex (convex_closedBall (0 : X) 1)
      ⟨0,interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball
        (Metric.mem_ball_self one_pos)⟩
    have h : ContDiffOn ℝ ∞ (fun _ : X => (1 : Matrix D D ℝ) i j) K := contDiffOn_const
    exact (h.continuousOn_iteratedFDerivWithin (m := n) (by simp) hK).comp
      continuous_snd.continuousOn (fun _ hz => hz.2)

/-- A classical smooth connection admits the Sobolev encoding at any
of the auxiliary exponents used below. -/
lemma liftConnection (G : StructureGroup r) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : D → X → Mat r) (hf : ∀ i u v, ContDiffOn ℝ ∞ (fun x => f i x u v) K)
    (hl : ∀ x ∈ K, ∀ i, f i x ∈ G.lie) :
    ∃ a : Forms r p, Connection G a ∧ (∀ i, SmoothRep (a i)) ∧
      ∀ i, value (a i) =ᵐ[μ] f i := by
  obtain ⟨a,ha⟩ := liftForms p f hf
  refine ⟨a,?_,fun i => ⟨_,ha i,hf i⟩,ha⟩
  filter_upwards [ae_all_iff.mpr ha,ae_restrict_mem ball.isOpen.measurableSet] with x h hx i
  rw [h i]
  exact hl x (Metric.ball_subset_closedBall hx) i

open Support.GaugeOpen (classicalDerivative dilate_derivative dilate_mem dilate_interior path_continuous)

lemma zero_value (p : ℝ≥0∞) [Fact (1 ≤ p)] (r : ℕ) :
    ∀ᵐ x ∂μ, value (0 : Coeff ball p r 1) x = 0 := by
  filter_upwards [Lp.coeFn_zero ℂ p μ] with x hx
  exact Matrix.ext fun _ _ => hx

lemma scaled_partial (s : I) (hs : 0 < (s : ℝ)) (a b : Coeff ball p r 1)
    (f : X → Mat r) (hf : ∀ u v, ContDiffOn ℝ ∞ (fun x => f x u v) K)
    (ha : value a =ᵐ[μ] f) (hb : value b =ᵐ[μ] fun x => (s : ℝ) • f ((s : ℝ) • x))
    (i : D) :
    ∀ᵐ x ∂μ, GaugeSpaces.partialAt b i x =
      ((s : ℝ)^2) • GaugeSpaces.partialAt a i ((s : ℝ) • x) := by
  suffices H : ∀ u v, ∀ᵐ x ∂μ, GaugeSpaces.partialAt b i x u v =
      ((s : ℝ)^2) • GaugeSpaces.partialAt a i ((s : ℝ) • x) u v from
    (ae_all_iff.mpr fun u => ae_all_iff.mpr (H u)).mono fun _ hx => Matrix.ext hx
  intro u v
  let F := fun x => f x u v
  have hF : ContDiffOn ℝ 1 F (ball : Set X) :=
    ((hf u v).mono Metric.ball_subset_closedBall).of_le (by simp)
  have hd : ContDiffOn ℝ 1 (fun x => (s : ℝ) • F ((s : ℝ) • x)) (ball : Set X) :=
    (contDiffOn_const (c := (s : ℝ))).smul (hF.comp ((contDiffOn_const (c := (s : ℝ))).smul contDiffOn_id) (fun _ => dilate_interior s))
  have h1 := classicalDerivative (a u v) F hF (ha.fun_comp (fun M => M u v)) i
  have h2 := classicalDerivative (b u v) _ hd (hb.fun_comp (fun M => M u v)) i
  filter_upwards [pull_ae s hs h1,h2,ae_restrict_mem ball.isOpen.measurableSet] with x hx hy h
  refine hy.trans ?_
  rw [dilate_derivative s F (hf u v) h, map_smul, fderivWithin_of_mem_nhds
    (mem_of_superset (ball.isOpen.mem_nhds (dilate_interior s h)) Metric.ball_subset_closedBall),
    smul_smul,← sq]
  exact congrArg (fun z : ℂ => ((s : ℝ)^2) • z) hx.symm

def Energy (A : Forms r p) (B : ℝ) : Prop :=
  ∀ i j u v, eLpNorm (fun x => strength A i j x u v) 2 μ ≤ ENNReal.ofReal B

lemma dilation {G : StructureGroup r} {A : Forms r p} (hc : Connection G A)
    (ha : ∀ i, SmoothRep (A i)) {B : ℝ} (hB : Energy A B) :
    ∃ P : I → Forms r p, Continuous P ∧ P 0 = 0 ∧ P 1 = A ∧
      (∀ s, Connection G (P s)) ∧ (∀ s i, SmoothRep (P s i)) ∧ ∀ s, Energy (P s) B := by
  choose f he hf using ha
  let F := fun (s : I) i (x : X) => (s : ℝ) • f i ((s : ℝ) • x)
  have H (s : I) (i : D) (u v : Fin r) : ContDiffOn ℝ ∞ (fun x => F s i x u v) K :=
    (contDiffOn_const (c := (s : ℝ))).smul ((hf i u v).comp ((contDiffOn_const (c := (s : ℝ))).smul contDiffOn_id)
      (fun _ => dilate_mem s))
  choose P hP using fun s => liftForms p (F s) (H s)
  have hv (s : I) (hs : 0 < (s : ℝ)) (i : D) :
      ∀ᵐ x ∂μ, value (P s i) x = (s : ℝ) • value (A i) ((s : ℝ) • x) := by
    filter_upwards [hP s i,pull_ae s hs (he i)] with x hx hy
    exact hx.trans (congrArg (fun z : Mat r => (s : ℝ) • z) hy.symm)
  have hz : P 0 = 0 := by
    funext i
    apply GaugeSpaces.coeff_ext
    filter_upwards [hP 0 i,zero_value p r] with x hx hy
    exact hx.trans (by simpa [F] using hy.symm)
  refine ⟨P,path_continuous ⟨f,hf,hP⟩,hz,?_,?_,fun s i => ⟨_,hP s i,H s i⟩,?_⟩
  · funext i
    apply GaugeSpaces.coeff_ext
    exact (hP 1 i).trans (by simpa [F] using (he i).symm)
  · intro s
    rcases s.2.1.eq_or_lt with h|h
    · have e : s = 0 := Subtype.ext h.symm
      rw [e,hz]
      filter_upwards [zero_value p r] with x hx i
      exact by change value (0 : Coeff ball p r 1) x ∈ G.lie; rw [hx]; exact G.lie.zero_mem
    filter_upwards [pull_ae s h hc,ae_all_iff.mpr (hv s h)] with x hx hy i
    rw [hy i]
    exact G.lie.smul_mem _ (hx i)
  intro s i j u v
  rcases s.2.1.eq_or_lt with h|h
  · have e : s = 0 := Subtype.ext h.symm
    rw [e,hz]
    have Z : (fun x => strength (0 : Forms r p) i j x u v) =ᵐ[μ] (0 : X → ℂ) := by
      filter_upwards [zero_value p r,Lp.coeFn_zero ℂ p μ] with x hx hy
      have hd (k : D) : GaugeSpaces.partialAt (0 : Coeff ball p r 1) k x = 0 :=
        Matrix.ext fun _ _ => hy
      simp [strength,hd,hx]
    rw [eLpNorm_congr_ae Z]
    simp
  have D' (l k : D) := scaled_partial s h _ _ _ (hf l) (he l) (hP s l) k
  refine le_trans ?_ ((scale s (fun x => strength A i j x u v)).trans (hB i j u v))
  apply le_of_eq
  apply eLpNorm_congr_ae
  filter_upwards [D' j i,D' i j,hv s h i,hv s h j] with x h1 h2 h3 h4
  have eq : strength (P s) i j x = ((s : ℝ)^2) • strength A i j ((s : ℝ) • x) := by
    simp only [strength,h1,h2,h3,h4,smul_mul_assoc,mul_smul_comm,smul_smul,sq,smul_add,smul_sub]
  exact congrArg (fun M : Mat r => M u v) eq

open GaugeOpen (dim Represents entry)
open Support.GaugeOpen (coordinates continuous_size unique_rep idx entry_idx)
open Support.GaugeClosed (complexNorm projection)

lemma matrix_bound {a : Forms r p} {b : Forms r 2} {d : Potential (dim r) 2}
    (hb : ∀ i, value (b i) =ᵐ[μ] value (a i)) (hd : Represents a d) :
    ‖b‖ ≤ size d + size d := by
  have hn : 0 ≤ size d + size d := by unfold size; positivity
  refine (pi_norm_le_iff_of_nonneg hn).mpr fun i =>
    (pi_norm_le_iff_of_nonneg hn).mpr fun u =>
      (pi_norm_le_iff_of_nonneg hn).mpr fun v => ?_
  choose w hw using projection (b i u v)
  have eq (c : Bool) : w c = d (idx u v c) i := by
    apply sobolevUnderlying_injective ball 1 2
    apply Lp.ext
    filter_upwards [hw c (zeroSobolevIndex 4 1),hb i,hd (idx u v c) i] with x hx hy hz
    refine hx.trans (Eq.trans ?_ hz.symm)
    change Support.GaugeBounds.part c (value (b i) x u v) = entry _ (value (a i) x)
    rw [hy,entry_idx]
    cases c <;> rfl
  refine (complexNorm _ w hw).trans ?_
  rw [eq,eq]
  exact add_le_add (Support.GaugeBounds.component _ _ _) (Support.GaugeBounds.component _ _ _)

lemma small_coordinates {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ b : Forms r 2, ‖b‖ < ε →
      ∃ d, Represents b d ∧ size d < δ := by
  obtain ⟨D',hc,hr⟩ := coordinates (r := r) (p := 2) le_rfl
  have hz : D' 0 = 0 := by
    apply unique_rep (hr 0)
    intro l i
    filter_upwards [zero_value 2 r,Lp.coeFn_zero ℝ 2 μ] with x hx hy
    refine hy.trans ?_
    change 0 = entry l (value (0 : Coeff ball 2 r 1) x)
    rw [hx]
    simp [entry]
  have H : size (D' 0) < δ := by rw [hz]; simpa [size] using hδ
  obtain ⟨ε,hε,h⟩ := Metric.eventually_nhds_iff.mp
    (((continuous_size _).comp hc).continuousAt.eventually (gt_mem_nhds H))
  exact ⟨ε,hε,fun b hb => ⟨_,hr b,h (by simpa using hb)⟩⟩

lemma lower {a : Forms r p} (ha : ∀ i, SmoothRep (a i)) :
    ∃ b : Forms r 2, ∀ i, value (b i) =ᵐ[μ] value (a i) := by
  choose f he hf using ha
  obtain ⟨b,hb⟩ := liftForms 2 f hf
  exact ⟨b,fun i => (hb i).trans (he i).symm⟩

variable {T : Type} [TopologicalSpace T] [CompactSpace T]
open private identityGauge from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.GaugeSpaces

omit [CompactSpace T] in
lemma start (m : Metrics T) (t : T) (G : StructureGroup r) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {η : ℝ} (hη : 0 < η) : Admissible m t G η (0 : Forms r p) := by
  obtain ⟨g,hg,he⟩ := identityGauge (Ω := ball) (p := p) (r := r)
  refine ⟨g,0,hg.mono fun x hx => hx.symm ▸ G.one,he _,?_,⟨0,?_,by simpa using hη⟩,
    ⟨fun _ => 1,hg,fun _ _ => contDiffOn_const⟩,
    fun _ => ⟨fun _ => 0,zero_value p r,fun _ _ => contDiffOn_const⟩⟩
  · intro u v φ _
    apply integral_eq_zero_of_ae
    filter_upwards [zero_value p r] with x hx
    simp [hx]
  · intro i
    filter_upwards [zero_value 2 r,zero_value p r] with x hx hy
    exact hx.trans hy.symm

open Support.GaugeClosed (Cap formBound closedPath)
open Support.GaugeOpen (nearby slice_of_neumann)

lemma bound (m : Metrics T) (G : StructureGroup r) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ e C : ℝ, 0 < e ∧ 0 < C ∧ ∀ (t : T) (A a : Forms r p) (g : Coeff ball p r 2)
      (b : Forms r 2) (B : ℝ), 0 ≤ B → Energy A B → GaugeMap G g → Acts A g a →
      Coulomb m t a → (∀ i, value (b i) =ᵐ[μ] value (a i)) → ‖b‖ < e → ‖b‖ ≤ C * B := by
  let : Fact (1 ≤ ((2 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩
  let Q (z : ℝ≥0∞) [Fact (1 ≤ z)] : Prop := ∃ e C : ℝ, 0 < e ∧ 0 < C ∧
    ∀ (t : T) (A a : Forms r p) (g : Coeff ball p r 2) (b : Forms r 2)
      (w : Forms r z) (B : ℝ), 0 ≤ B → GaugeMap G g → Acts A g a → Coulomb m t a →
      (∀ i, value (b i) =ᵐ[μ] value (a i)) → (∀ i, value (w i) =ᵐ[μ] value (a i)) →
      ‖b‖ < e → (∀ i j, Cap z (strength A i j) B) → ‖w‖ ≤ C * B
  have cast (z : ℝ≥0∞) [Fact (1 ≤ z)] (hz : z = 2) (h : Q z) : Q 2 := by subst z; exact h
  obtain ⟨e,C,he,hC,H⟩ := cast ((2 : ℝ≥0) : ℝ≥0∞) (by norm_num)
    (formBound (p := p) m G 2 le_rfl (by norm_num))
  refine ⟨e,C,he,hC,?_⟩
  intro t A a g b B hB hF hg ha hc hb h
  apply H t A a g b b B hB hg ha hc hb hb h
  intro i j u v
  have hm : MemLp (fun x => strength A i j x u v) 2 μ :=
    (hF i j u v).trans_lt ENNReal.ofReal_lt_top
  refine ⟨_,hm.coeFn_toLp,?_⟩
  rw [Lp.norm_toLp]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hF i j u v)).trans
    (ENNReal.toReal_ofReal hB).le

lemma continuation (m : Metrics T) (G : StructureGroup r) (q : ℝ≥0)
    [Fact (1 ≤ (q : ℝ≥0∞))] (hq : 2 < q) (h4 : q < 4) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
    ∀ (t : T) (A : Forms r q), Connection G A → (∀ i, SmoothRep (A i)) →
    ∀ B : ℝ, 0 ≤ B → B < ε → Energy A B →
    ∃ (g : Coeff ball q r 2) (a : Forms r q) (b : Forms r 2),
      GaugeMap G g ∧ SmoothRep g ∧ Acts A g a ∧ (∀ i, SmoothRep (a i)) ∧
      Coulomb m t a ∧ (∀ i, value (b i) =ᵐ[μ] value (a i)) ∧ ‖b‖ ≤ C * B := by
  obtain ⟨e,C,he,hC,hbound⟩ := bound m G q
  obtain ⟨d,hd,cl⟩ := closedPath T m q hq h4 r G
  let η := min d e
  have hη : 0 < η := lt_min hd he
  obtain ⟨ε,hε,hcl⟩ := cl η hη (min_le_left _ _)
  obtain ⟨δ,hδ,sl⟩ := slice_of_neumann Support.GaugeOpen.Variational.weak_neumann T m r G q hq h4
  obtain ⟨ρ,hρ,small⟩ := small_coordinates (r := r) (lt_min hδ (half_pos hη))
  refine ⟨min ε (ρ / C),C,lt_min hε (div_pos hρ hC),hC,?_⟩
  intro t A hc hs B hB hεB hF
  obtain ⟨P,hP,h0,h1,hcP,hsP,hFP⟩ := dilation hc hs hF
  let S := {s | Admissible m t G η (P s)}
  have hclosed : IsClosed S := hcl t P hP hcP hsP fun s i j u v =>
    (hFP s i j u v).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε).mpr
      (hεB.trans_le (min_le_left _ _)))
  have hopen : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    rintro s ⟨g,a,hg,ha,hco,⟨b,hb,hbs⟩,hsg,hsa⟩
    have hsize := hbound t (P s) a g b B hB (hFP s) hg ha hco hb
      (hbs.trans_le (min_le_right _ _))
    have hl : C * B < ρ := by
      rw [mul_comm]
      exact (lt_div_iff₀ hC).mp (hεB.trans_le (min_le_right _ _))
    obtain ⟨w,hw,hw'⟩ := small b (hsize.trans_lt hl)
    have hr : Represents a w := fun l i => (hw l i).trans ((hb i).fun_comp (entry l))
    have H := nearby (t := t) hq h4 sl (hcP s) (a := a) ⟨⟨g,hg,hsg,ha⟩,hsa,hco⟩ hr
      (hw'.trans_le (min_le_left _ _)) (hw'.trans_le (min_le_right _ _))
    change ∀ᶠ z in 𝓝 s, Admissible m t G η (P z)
    filter_upwards [(hP.tendsto s).eventually H] with z hz
    obtain ⟨c,w',⟨⟨k,hk,hsk,hact⟩,hsc,hcc⟩,hr',hl'⟩ := hz (hcP z) (hsP z)
    obtain ⟨b',hb'⟩ := lower hsc
    exact ⟨k,c,hk,hact,hcc,⟨b',hb',(matrix_bound hb' hr').trans_lt (by linarith)⟩,hsk,hsc⟩
  have hz : (0 : I) ∈ S := by
    change Admissible m t G η (P 0)
    rw [h0]
    exact start m t G q hη
  have hall := IsClopen.eq_univ ⟨hclosed,hopen⟩ ⟨0,hz⟩
  have hend : Admissible m t G η (P 1) := show (1 : I) ∈ S by rw [hall]; trivial
  rw [h1] at hend
  obtain ⟨g,a,hg,ha,hco,⟨b,hb,hbs⟩,hsg,hsa⟩ := hend
  exact ⟨g,a,b,hg,hsg,ha,hsa,hco,hb,hbound t A a g b B hB hF hg ha hco hb
    (hbs.trans_le (min_le_right _ _))⟩

end IndexGeometry.GEO12.Critical

theorem IndexGeometry.GEO12.criticalCoulomb : Specs.IndexGeometry.GEO12.criticalCoulomb := by
  intro T _ _ m r G
  let : Fact (1 ≤ ((3 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩
  exact IndexGeometry.GEO12.Critical.continuation m G 3 (by norm_num) (by norm_num)

namespace IndexGeometry.GEO12.NormalGauge
open BoundaryHodge GaugeClosed GaugeBounds
open GaugeSpaces (Connection Coeff strength GaugeMap Acts value)
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

/-- Transfer both constants at once, without choosing a new threshold for each chart. -/
lemma transfer
    {T : Type} [TopologicalSpace T] [CompactSpace T] (m : Metrics T)
    {r : ℕ} (G : Gauge.StructureGroup r) (D L : ℝ) (hD : 0 < D) (hL : 0 < L)
    (hF : let p : ℝ≥0 := 3
          letI : Fact (1 ≤ (p : ℝ≥0∞)) := ⟨by norm_num [p]⟩
          ∀ t (A : Forms r p), Connection G A → (∀ i, SmoothRep (A i)) →
          ∀ i j u v, eLpNorm (fun x => strength A i j x u v) 2 μ ≤
            ENNReal.ofReal D * energy m t G A)
    (hW : ∀ t (b : Forms r 2), scaledNorm m t G b ≤ ENNReal.ofReal (L * ‖b‖)) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ t : T,
    let p : ℝ≥0 := 3
    letI : Fact (1 ≤ (p : ℝ≥0∞)) := ⟨by norm_num [p]⟩
    ∀ A : Forms r p, Connection G A → (∀ i, SmoothRep (A i)) →
    energy m t G A < ENNReal.ofReal ε →
    ∃ (g : Coeff ball p r 2) (a : Forms r p) (b : Forms r 2),
      GaugeMap G g ∧ SmoothRep g ∧ Acts A g a ∧ (∀ i, SmoothRep (a i)) ∧
      Coulomb m t a ∧ (∀ i, value (b i) =ᵐ[μ] value (a i)) ∧
      scaledNorm m t G b ≤ ENNReal.ofReal C * energy m t G A := by
  obtain ⟨ε,C,hε,hC,H⟩ := criticalCoulomb T m r G
  refine ⟨ε / D,L * C * D,div_pos hε hD,by positivity,?_⟩
  intro t p A hc hs he
  let : Fact (1 ≤ (p : ℝ≥0∞)) := ⟨by norm_num [p]⟩
  let E := energy m t G A
  have hfin : E ≠ ⊤ := (he.trans ENNReal.ofReal_lt_top).ne
  have hsmall : E.toReal < ε / D := by
    exact (ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top he).trans_eq
      (ENNReal.toReal_ofReal (div_pos hε hD).le)
  have hb : D * E.toReal < ε := by rw [mul_comm]; exact (lt_div_iff₀ hD).mp hsmall
  obtain ⟨g,a,b,hg,hsg,ha,hsa,hco,hr,hn⟩ := H t A hc hs (D * E.toReal)
    (by positivity) hb (by
      rw [ENNReal.ofReal_mul hD.le, ENNReal.ofReal_toReal hfin]
      exact hF t A hc hs)
  refine ⟨g,a,b,hg,hsg,ha,hsa,hco,hr,(hW t b).trans ?_⟩
  calc
    _ ≤ ENNReal.ofReal (L * (C * (D * E.toReal))) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hn hL.le)
    _ = _ := by
      rw [← mul_assoc, ← mul_assoc, ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_toReal hfin]

variable {T : Type} [TopologicalSpace T]

open scoped MatrixOrder Matrix Kronecker Matrix.Norms.Elementwise
variable {r : ℕ}

lemma contraction_pos {ι : Type} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℝ} (hp : P.PosDef) (G : Gauge.StructureGroup r)
    (f : ι → G.lie) (hf : f ≠ 0) :
    0 < ∑ i, ∑ j, P i j * G.inner (f i) (f j) := by
  obtain ⟨A,ha,hA⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_mul_star_self.mp
    hp.isStrictlyPositive
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at hA
  let v := fun k => ∑ i, A i k • f i
  have hv : ∃ k, v k ≠ 0 := by
    by_contra! H
    apply hf
    funext i
    apply Subtype.ext
    ext u w
    let b := fun j => (f j).val u w
    have hb : (Aᵀ.map Complex.ofRealHom) *ᵥ b = 0 := by
      funext k
      have h := congrArg (fun z : G.lie => z.val u w) (H k)
      simpa [v, Submodule.coe_sum, Matrix.sum_apply, Complex.real_smul, Matrix.mulVec,
        dotProduct, b] using h
    have hu := (Matrix.isUnit_transpose A).mpr ha
    have hc := hu.map (Complex.ofRealHom.mapMatrix (m := ι))
    rw [← Matrix.mulVec_zero (Aᵀ.map Complex.ofRealHom)] at hb
    exact congrFun (Matrix.mulVec_injective_iff_isUnit.mpr hc hb) i
  have eq : (∑ i, ∑ j, P i j * G.inner (f i) (f j)) =
      ∑ k, G.inner (v k) (v k) := by
    rw [hA]
    simp only [v, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul,
      Submodule.coe_sum, Submodule.coe_smul_of_tower, map_sum, map_smul,
      LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, mul_assoc]
    simp_rw [show ∀ i, (∑ j, ∑ k, A i k * (A j k * G.inner (f i) (f j))) = ∑ k, ∑ j, A i k * (A j k * G.inner (f i) (f j)) from fun i => Finset.sum_comm]
    rw [Finset.sum_comm (f := fun i k => ∑ j, A i k * (A j k * G.inner (f i) (f j)))]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => by rw [G.symm _ (f i).property _ (f j).property]
  rw [eq]
  have pos (k) (hk : v k ≠ 0) := G.positive _ (v k).property
    (fun h => hk (Subtype.ext h))
  obtain ⟨k,hk⟩ := hv
  apply Finset.sum_pos' _ ⟨k, Finset.mem_univ k, pos k hk⟩
  intro i _
  by_cases hi : v i = 0
  · simp [hi]
  exact (pos i hi).le

abbrev LieTensor (G : Gauge.StructureGroup r) := D → D → G.lie
abbrev K := Metric.closedBall (0 : X) 1

def curvatureSizeAt (m : Metrics T) (G : Gauge.StructureGroup r)
    (z : T × X) (F : LieTensor G) :=
  Real.sqrt (m.density z.1 z.2 * tensorSq m z.1 G z.2 (fun i j => F i j) / 2)

lemma size_pos (m : Metrics T) (G : Gauge.StructureGroup r)
    (z : T × X) (hz : z.2 ∈ K) (F : LieTensor G) (hf : F ≠ 0) :
    0 < curvatureSizeAt m G z F := by
  have hp := m.positive z.1 z.2 hz
  have h := contraction_pos (hp.kronecker hp) G (fun p => F p.1 p.2)
    (fun he => hf (funext fun i => funext fun j => congrFun he (i,j)))
  simp only [Fintype.sum_prod_type, Matrix.kronecker_apply] at h
  exact Real.sqrt_pos.mpr (div_pos (mul_pos
    (inv_pos.mpr (Real.sqrt_pos.mpr hp.det_pos)) h) (by norm_num))

lemma pairing_continuous (G : Gauge.StructureGroup r) :
    Continuous (fun p : Gauge.Mat r × Gauge.Mat r => G.inner p.1 p.2) := by
  let L := (LinearMap.toContinuousLinearMap (𝕜 := ℝ)
    (E := Gauge.Mat r) (F' := ℝ)).toLinearMap.comp G.inner
  exact (L.continuous_of_finiteDimensional.comp continuous_fst).clm_apply continuous_snd

lemma size_cont (m : Metrics T) (G : Gauge.StructureGroup r) :
    ContinuousOn (fun p : (T × X) × LieTensor G => curvatureSizeAt m G p.1 p.2)
      ((Set.univ ×ˢ K) ×ˢ Metric.sphere 0 1) := by
  have hi (i j) := (BoundaryHodge.Localization.invContinuous m i j).comp continuous_fst.continuousOn
    (show Set.MapsTo Prod.fst ((Set.univ ×ˢ K) ×ˢ Metric.sphere (0 : LieTensor G) 1)
      (Set.univ ×ˢ K) from fun _ h => h.1)
  have hd := (BoundaryHodge.Localization.densityContinuous m).comp continuous_fst.continuousOn
    (show Set.MapsTo Prod.fst ((Set.univ ×ˢ K) ×ˢ Metric.sphere (0 : LieTensor G) 1)
      (Set.univ ×ˢ K) from fun _ h => h.1)
  unfold curvatureSizeAt tensorSq
  apply ContinuousOn.sqrt
  apply ContinuousOn.div_const
  apply hd.mul
  refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
    continuousOn_finsetSum _ fun k _ => continuousOn_finsetSum _ fun l _ => ?_
  apply ((hi i k).mul (hi j l)).mul
  exact ((pairing_continuous G).comp
    (show Continuous (fun p : (T × X) × LieTensor G =>
      ((p.2 i j).val, (p.2 k l).val)) by fun_prop)).continuousOn

lemma size_smul (m : Metrics T) (G : Gauge.StructureGroup r)
    (z : T × X) (F : LieTensor G) (a : ℝ) (ha : 0 ≤ a) :
    curvatureSizeAt m G z (a • F) = a * curvatureSizeAt m G z F := by
  unfold curvatureSizeAt tensorSq
  rw [← Real.sqrt_sq ha, ← Real.sqrt_mul (sq_nonneg _)]
  congr 1
  simp only [Real.sqrt_sq ha, Pi.smul_apply, Submodule.coe_smul_of_tower, map_smul,
    LinearMap.smul_apply, smul_eq_mul, ← mul_div_assoc, ← mul_assoc]
  simp only [mul_assoc, Finset.mul_sum]
  congr 1
  iterate 4 refine Finset.sum_congr rfl fun _ _ => ?_
  ring

lemma uniform_lower [CompactSpace T] (m : Metrics T) (G : Gauge.StructureGroup r) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : T × X, z.2 ∈ K → ∀ F : LieTensor G,
      ‖F‖ ≤ C * curvatureSizeAt m G z F := by
  have hc := size_cont m G
  have hn := hc.inv₀ (by
    intro p hp
    apply (size_pos m G p.1 hp.1.2 p.2 ?_).ne'
    have he := mem_sphere_zero_iff_norm.mp hp.2
    intro h
    simp [h] at he)
  obtain ⟨B,hB⟩ := ((isCompact_univ.prod (isCompact_closedBall _ _)).prod
    (isCompact_sphere _ _)).exists_bound_of_continuousOn hn
  let C := max 1 B
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C,hC,?_⟩
  intro z hz F
  by_cases hf : F = 0
  · rw [hf,norm_zero]
    exact mul_nonneg hC.le (Real.sqrt_nonneg _)
  have hf' := norm_pos_iff.mpr hf
  let V := ‖F‖⁻¹ • F
  have hv : ‖V‖ = 1 := by
    rw [show V = _ from rfl, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hf'.ne']
  have h := hB (z,V) ⟨⟨Set.mem_univ _,hz⟩,mem_sphere_zero_iff_norm.mpr hv⟩
  have hp := size_pos m G z hz V (fun h => by simp [h] at hv)
  have hi : (curvatureSizeAt m G z V)⁻¹ ≤ C :=
    (le_abs_self _).trans (h.trans (le_max_right _ _))
  have hi' := (inv_le_iff_one_le_mul₀ hp).mp hi
  unfold V at hi'
  rw [size_smul m G z F _ (by positivity)] at hi'
  calc
    ‖F‖ = ‖F‖ * 1 := (mul_one _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hi' hf'.le
    _ = _ := by field_simp

lemma uniform_energy [CompactSpace T] (m : Metrics T) (G : Gauge.StructureGroup r) :
    ∃ C : ℝ, 0 < C ∧ ∀ t {p : ℝ≥0∞} [Fact (1 ≤ p)] (A : Forms r p), Connection G A →
      ∀ i j u v, eLpNorm (fun x => strength A i j x u v) 2 μ ≤
        ENNReal.ofReal C * energy m t G A := by
  obtain ⟨C,hC,h⟩ := uniform_lower m G
  refine ⟨C,hC,?_⟩
  intro t p _ A hc i j u v
  apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul
  · simp only [strength, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, value,
      GaugeSpaces.partialAt, Matrix.of_apply]
    fun_prop
  have hs : ∀ᵐ x ∂μ, ∀ i j, strength A i j x ∈ G.lie :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => GaugeSpaces.strengthLie hc i j
  filter_upwards [hs,ae_restrict_mem ball.isOpen.measurableSet] with x hx hx'
  let F : LieTensor G := fun i j => ⟨strength A i j x,hx i j⟩
  have hb := h (t,x) (Metric.ball_subset_closedBall hx') F
  change ‖(F i j).val u v‖ ≤ C * ‖curvatureSizeAt m G (t,x) F‖
  rw [Real.norm_of_nonneg (show 0 ≤ curvatureSizeAt m G (t,x) F from Real.sqrt_nonneg _)]
  exact (Matrix.norm_entry_le_entrywise_sup_norm (F i j).val).trans
    ((norm_le_pi_norm (F i) j).trans ((norm_le_pi_norm F i).trans hb))

open scoped InnerProductSpace

private lemma frame_aux {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (g : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hs : ∀ v w, g v w = g w v)
    (hp : ∀ v, v ≠ 0 → 0 < g v v) (hd : Module.finrank ℝ V = 4) :
    ∃ E : X ≃ₗ[ℝ] V, ∀ v w, g (E v) (E w) = ⟪v,w⟫_ℝ := by
  let core : InnerProductSpace.Core ℝ V := {
    inner := fun x y => g x y
    conj_inner_symm := fun x y => hs y x
    re_inner_nonneg := fun x => by
      change 0 ≤ g x x
      by_cases hx : x = 0
      · simp [hx]
      exact (hp x hx).le
    add_left := by intros; simp
    smul_left := by intros; simp
    definite := fun x h => Classical.byContradiction fun hx => (hp x hx).ne' h }
  let := core.toNormedAddCommGroup
  let := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ V)
  let E := ((stdOrthonormalBasis ℝ V).reindex (finCongr hd)).repr.symm
  exact ⟨E.toLinearEquiv, fun v w => E.inner_map_map v w⟩

lemma frame_exists {M : Manifold} (hd : M.dim = 4) (h : RiemannianMetric M) (o : M) :
    ∃ E, orthonormal h o E := by
  apply frame_aux (h.g o) (h.symm o) (h.positive o)
  rw [Module.finrank_eq_card_basis (Geometry.basis o), Fintype.card_fin, hd]
abbrev Scale := Set.Icc (0 : ℝ) 1

lemma scale_maps (s : Scale) : Set.MapsTo (fun x : X => s.val • x) K K := by
  intro x hx
  simp only [K,Metric.mem_closedBall,dist_zero_right] at hx ⊢
  rw [norm_smul,Real.norm_of_nonneg s.property.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) s.property.2).trans hx

lemma jet_scale (f : X → ℝ) (hf : ContDiffOn ℝ ∞ f K) (s : Scale)
    (x : X) (hx : x ∈ K) (n : ℕ) :
    iteratedFDerivWithin ℝ n (fun y => f (s.val • y)) K x =
      s.val ^ n • iteratedFDerivWithin ℝ n f K (s.val • x) := by
  have hu : UniqueDiffOn ℝ K := uniqueDiffOn_convex (convex_closedBall (0 : X) 1)
    (by rw [interior_closedBall _ one_ne_zero]; exact Metric.nonempty_ball.mpr zero_lt_one)
  let L := s.val • ContinuousLinearMap.id ℝ X
  have H := (((hf.ftaylorSeriesWithin hu).compContinuousLinearMap L).mono
    (show K ⊆ L ⁻¹' K from scale_maps s)).eq_iteratedFDerivWithin_of_uniqueDiffOn
      (m := n) (by simp) hu hx
  refine H.symm.trans ?_
  ext v
  change (iteratedFDerivWithin ℝ n f K (s.val • x)) (fun i => s.val • v i) =
    s.val ^ n • (iteratedFDerivWithin ℝ n f K (s.val • x)) v
  rw [ContinuousMultilinearMap.map_smul_univ]
  simp

/-- Include the zero scale in the same compact parameter space.
The factor in the nth jet is s^n, also when n = 0. -/
def scaledFamily (m : Metrics T) : Metrics (T × Scale) where
  inv t x := m.inv t.1 (t.2.val • x)
  positive t x hx := m.positive t.1 _ (scale_maps t.2 hx)
  smooth t i j := (m.smooth t.1 i j).comp
    (f := fun x => t.2.val • x) (by fun_prop) (scale_maps t.2)
  jets n i j := by
    let P := fun z : (T × Scale) × X => (z.1.1, z.1.2.val • z.2)
    have H := (m.jets n i j).comp (f := P) (by unfold P; fun_prop)
      (show Set.MapsTo P (Set.univ ×ˢ K) (Set.univ ×ˢ K) from
        fun z hz => ⟨trivial,scale_maps z.1.2 hz.2⟩)
    apply ((show Continuous (fun z : (T × Scale) × X => z.1.2.val ^ n) by
      fun_prop).continuousOn.smul H).congr
    intro z hz
    exact jet_scale _ (m.smooth z.1.1 i j) z.1.2 z.2 hz.2 n
open scoped _root_.Manifold

lemma normal_scale {m : Metrics T} {t : T} {M : Manifold}
    {h : RiemannianMetric M} {o : M} {E : X ≃ₗ[ℝ] Tangent M o} {R : ℝ}
    (H : normal m t h o E R) (s : Scale) (hs : 0 < s.val) :
    normal (scaledFamily m) (t,s) h o E (R * s.val) := by
  obtain ⟨P,e,hK,h0,he,hi,hg,hm⟩ := H
  let d : X ≃ₜ X := Homeomorph.smulOfNeZero s.val hs.ne'
  let L := s.val • ContinuousLinearMap.id ℝ X
  have hd : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,X) ∞ d := contMDiff_iff_contDiff.mpr L.contDiff
  have hd' : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,X) ∞ d.symm :=
    contMDiff_iff_contDiff.mpr (s.val⁻¹ • ContinuousLinearMap.id ℝ X).contDiff
  refine ⟨P,d.transOpenPartialHomeomorph e, fun x hx => hK (scale_maps s hx), ?_,
    he.comp hd.contMDiffOn (fun _ hx => hx),
    hd'.contMDiffOn.comp hi (Set.subset_preimage_univ), ?_, ?_⟩
  · change e (s.val • (0 : X)) = o
    rwa [smul_zero]
  · intro x hx
    have H := hg (s.val • x) hx
    rw [map_smul] at H
    rw [mul_smul]
    exact H
  intro x hx i j
  have hx' := scale_maps s hx
  have hdv (v : X) :
      mfderiv 𝓘(ℝ,X) M.model (e ∘ d) x v =
        s.val • mfderiv 𝓘(ℝ,X) M.model e (d x) v := by
    have hde := (he.contMDiffAt (e.open_source.mem_nhds
      (show d x ∈ e.source from hK hx'))).mdifferentiableAt (by simp)
    rw [mfderiv_comp x hde ((hd x).mdifferentiableAt (by simp))]
    have hdL : mfderiv 𝓘(ℝ,X) 𝓘(ℝ,X) d x v = s.val • v := by
      change mfderiv 𝓘(ℝ,X) 𝓘(ℝ,X) L x v = _
      rw [mfderiv_eq_fderiv,ContinuousLinearMap.fderiv]
      rfl
    refine (congrArg (mfderiv 𝓘(ℝ,X) M.model e (d x)) hdL).trans ?_
    exact map_smul (mfderiv 𝓘(ℝ,X) M.model e (d x)) s.val v
  let b := fun k : D => EuclideanSpace.single k (1 : ℝ)
  change (m.inv t (d x))⁻¹ i j = ((R * s.val)^2)⁻¹ * h.g (e (d x))
    (mfderiv 𝓘(ℝ,X) M.model (e ∘ d) x (b i)) (mfderiv 𝓘(ℝ,X) M.model (e ∘ d) x (b j))
  rw [hm (d x) hx' i j,hdv,hdv,map_smul,map_smul,LinearMap.smul_apply,
    smul_eq_mul,smul_eq_mul,mul_pow,mul_inv]
  field_simp
  rfl


lemma metricDerivative (m : Metrics T) (i j : D) :
    ContinuousOn (fun z : T × X => fderivWithin ℝ (fun y => (m.inv z.1 y)⁻¹ i j) K z.2)
      (Set.univ ×ˢ K) := by
  have h : BoundaryHodge.Localization.EntryFamily K m.inv :=
    BoundaryHodge.Localization.invFamily m
  exact ((h.inv (fun t x hx => (m.positive t x hx).isUnit) i j).deriv).cont


open P102.Sobolev
abbrev Slot (n : ℕ) := Option D × D × Fin n × Fin n
abbrev JetData (n : ℕ) := Slot n → ℂ

def entry (b : Forms r 2) (s : Slot r) : DomainLp ℂ ball 2 :=
  sobolevDerivative (b s.2.1 s.2.2.1 s.2.2.2) (s.1.elim (zeroSobolevIndex 4 1) firstIndex)

def jet (b : Forms r 2) (x : X) : JetData r := fun s => entry b s x

lemma jet_meas (b : Forms r 2) : Measurable (jet b) :=
  Measurable.of_eval fun s => (Lp.stronglyMeasurable (entry b s)).measurable

lemma jet_bound (b : Forms r 2) :
    eLpNorm (jet b) 2 μ ≤ ENNReal.ofReal ((Fintype.card (Slot r) : ℝ) * ‖b‖) := by
  let f := fun s x => ‖entry b s x‖
  calc
    _ ≤ eLpNorm (∑ s, f s) 2 μ := by
      apply eLpNorm_mono_ae_real (jet_meas b).aestronglyMeasurable
      apply Eventually.of_forall
      intro x
      rw [Finset.sum_apply]
      apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun s _ => norm_nonneg _)).mpr
      intro s
      exact Finset.single_le_sum (f := fun s => f s x) (fun _ _ => norm_nonneg _)
        (Finset.mem_univ s)
    _ ≤ ∑ s, eLpNorm (f s) 2 μ := eLpNorm_sum_le (by norm_num)
    _ ≤ ∑ _ : Slot r, ENNReal.ofReal ‖b‖ := by
      apply Finset.sum_le_sum
      intro s _
      have h : ‖entry b s‖ ≤ ‖b‖ := by
        unfold entry
        refine (show ‖sobolevDerivative (b s.2.1 s.2.2.1 s.2.2.2) _‖ ≤
          ‖b s.2.1 s.2.2.1 s.2.2.2‖ from ?_).trans ((norm_le_pi_norm _ _).trans
          ((norm_le_pi_norm _ _).trans (norm_le_pi_norm _ _)))
        rw [sobolev_norm ball 1 2]
        exact Finset.single_le_sum (f := fun a => ‖sobolevDerivative (b s.2.1 s.2.2.1 s.2.2.2) a‖)
          (fun _ _ => norm_nonneg _) (Finset.mem_univ _)
      unfold f
      rw [eLpNorm_norm _ (Lp.aestronglyMeasurable _), ← Lp.enorm_def, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal h
    _ = _ := by rw [ENNReal.ofReal_mul (by positivity)]; simp

lemma jet_estimate [CompactSpace T] (Q : T × X → JetData r → ℝ)
    (hc : ContinuousOn (fun z : (T × X) × JetData r => Q z.1 z.2)
      ((Set.univ ×ˢ K) ×ˢ Set.univ))
    (hQ : ∀ z v (a : ℝ), 0 ≤ a → Q z (a • v) = a * Q z v) :
    ∃ L : ℝ, 0 < L ∧ ∀ t (b : Forms r 2),
      eLpNorm (fun x => Q (t,x) (jet b x)) 2 μ ≤ ENNReal.ofReal (L * ‖b‖) := by
  classical
  obtain ⟨B,hB⟩ := ((isCompact_univ.prod (isCompact_closedBall (0 : X) 1)).prod
    (isCompact_closedBall (0 : JetData r) 1)).exists_bound_of_continuousOn
      (hc.mono (Set.prod_mono (Set.Subset.refl _) (Set.subset_univ _)))
  let C := max 1 B
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C * (Fintype.card (Slot r) + 1 : ℝ), by positivity, ?_⟩
  intro t b
  have hm : AEStronglyMeasurable (fun x => Q (t,x) (jet b x)) μ := by
    have ht : ContinuousOn (fun z : X × JetData r => Q (t,z.1) z.2) (K ×ˢ Set.univ) :=
      hc.comp (f := fun z : X × JetData r => ((t,z.1),z.2)) (by fun_prop)
        (show Set.MapsTo (fun z : X × JetData r => ((t,z.1),z.2)) (K ×ˢ Set.univ) _ from fun _ hz => ⟨⟨trivial,hz.1⟩,trivial⟩)
    have H := ht.measurable_piecewise (g := fun _ => 0) continuousOn_const
      (Metric.isClosed_closedBall.measurableSet.prod MeasurableSet.univ)
    refine (H.comp (measurable_id.prodMk (jet_meas b))).aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem ball.isOpen.measurableSet] with x hx
    have h : x ∈ K := Metric.ball_subset_closedBall hx
    simp [Set.piecewise,h]
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := C) (g := jet b) hm ?_ 2).trans ?_
  · filter_upwards [ae_restrict_mem ball.isOpen.measurableSet] with x hx
    let v := jet b x
    change ‖Q (t,x) v‖ ≤ C * ‖v‖
    by_cases hv : v = 0
    · have e := hQ (t,x) v 0 le_rfl
      simp [hv] at e ⊢
      exact e
    have hp := norm_pos_iff.mpr hv
    have hu : ‖‖v‖⁻¹ • v‖ = 1 := by
      rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hp.ne']
    have H := hB ((t,x),‖v‖⁻¹ • v) ⟨⟨trivial,Metric.ball_subset_closedBall hx⟩,
      by rw [Metric.mem_closedBall,dist_zero_right,hu]⟩
    change ‖Q (t,x) (‖v‖⁻¹ • v)‖ ≤ B at H
    rw [hQ _ _ _ (by positivity),norm_mul,Real.norm_of_nonneg (by positivity),
      inv_mul_le_iff₀ hp] at H
    rw [mul_comm]
    exact H.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hp.le)
  · refine (mul_le_mul_right (jet_bound b) _).trans ?_
    rw [← ENNReal.ofReal_mul hC.le, mul_assoc]
    exact ENNReal.ofReal_le_ofReal (by gcongr; linarith)

def gammaK (m : Metrics T) (z : T × X) (i j k : D) :=
  let d := fun (a b c : D) =>
    fderivWithin ℝ (fun y => (m.inv z.1 y)⁻¹ b c) K z.2 (P201Specs.coordinate 4 a)
  ∑ l, m.inv z.1 z.2 k l * (d i j l + d j i l - d l i j) / 2

lemma gammaK_eq (m : Metrics T) (t : T) (x : X) (hx : x ∈ (ball : Set X)) :
    gammaK m (t,x) = gamma m t x := by
  have h : K ∈ 𝓝 x := Filter.mem_of_superset (ball.isOpen.mem_nhds hx)
    Metric.ball_subset_closedBall
  funext i j k
  simp [gammaK,gamma,partialAt,fderivWithin_of_mem_nhds h]

def component (v : JetData r) (a : Option D) (i : D) : Gauge.Mat r :=
  Matrix.of fun u w => v (a,i,u,w)

lemma component_smul (v : JetData r) (a : Option D) (i : D) (c : ℝ) :
    component (c • v) a i = c • component v a i := rfl

def covJet (m : Metrics T) (z : T × X) (v : JetData r) (i j : D) : Gauge.Mat r :=
  component v (some i) j - ∑ k, gammaK m z i j k • component v none k

lemma covJet_smul (m : Metrics T) (z : T × X) (v : JetData r) (i j : D) (c : ℝ) :
    covJet m z (c • v) i j = c • covJet m z v i j := by
  simp only [covJet,component_smul,smul_sub,Finset.smul_sum]
  congr 1
  exact Finset.sum_congr rfl fun k _ => smul_comm _ _ _

def formSize (m : Metrics T) (G : Gauge.StructureGroup r) (z : T × X) (v : JetData r) :=
  Real.sqrt (m.density z.1 z.2 * (∑ i, ∑ j, m.inv z.1 z.2 i j *
    G.inner (component v none i) (component v none j)))

def derivSize (m : Metrics T) (G : Gauge.StructureGroup r) (z : T × X) (v : JetData r) :=
  Real.sqrt (m.density z.1 z.2 * tensorSq m z.1 G z.2 (covJet m z v))

lemma formSize_smul (m : Metrics T) (G : Gauge.StructureGroup r)
    (z : T × X) (v : JetData r) (a : ℝ) (ha : 0 ≤ a) :
    formSize m G z (a • v) = a * formSize m G z v := by
  unfold formSize
  rw [← Real.sqrt_sq ha, ← Real.sqrt_mul (sq_nonneg _)]
  congr 1
  simp only [Real.sqrt_sq ha,component_smul,map_smul,LinearMap.smul_apply,smul_eq_mul,Finset.mul_sum]
  iterate 2 refine Finset.sum_congr rfl fun _ _ => ?_
  ring

lemma derivSize_smul (m : Metrics T) (G : Gauge.StructureGroup r)
    (z : T × X) (v : JetData r) (a : ℝ) (ha : 0 ≤ a) :
    derivSize m G z (a • v) = a * derivSize m G z v := by
  unfold derivSize tensorSq
  rw [← Real.sqrt_sq ha, ← Real.sqrt_mul (sq_nonneg _)]
  congr 1
  simp only [Real.sqrt_sq ha,covJet_smul,map_smul,LinearMap.smul_apply,smul_eq_mul,Finset.mul_sum]
  iterate 4 refine Finset.sum_congr rfl fun _ _ => ?_
  ring

lemma gammaK_cont (m : Metrics T) (i j k : D) :
    ContinuousOn (fun z => gammaK m z i j k) (Set.univ ×ˢ K) := by
  have hd (a b c : D) := (metricDerivative m b c).clm_apply
    (continuousOn_const (c := P201Specs.coordinate 4 a))
  exact continuousOn_finsetSum _ fun l _ =>
    ((BoundaryHodge.Localization.invContinuous m k l).mul (((hd i j l).add (hd j i l)).sub (hd l i j))).div_const _

abbrev jetSet (T : Type) (r : ℕ) : Set ((T × X) × JetData r) :=
  (Set.univ ×ˢ K) ×ˢ Set.univ

lemma comp_cont (a : Option D) (i : D) :
    ContinuousOn (fun z => component z.2 a i) (jetSet T r) := by
  apply Continuous.continuousOn
  exact continuous_matrix fun u v => (continuous_apply (a,i,u,v)).comp continuous_snd

set_option maxHeartbeats 400000
lemma upper_bound [CompactSpace T] (m : Metrics T) (G : Gauge.StructureGroup r) :
    ∃ L : ℝ, 0 < L ∧ ∀ t (b : Forms r 2), scaledNorm m t G b ≤ ENNReal.ofReal (L * ‖b‖) := by
  have hm : Set.MapsTo Prod.fst (jetSet T r) (Set.univ ×ˢ K) := fun _ h => h.1
  have hi (i j) := (BoundaryHodge.Localization.invContinuous m i j).comp continuous_fst.continuousOn hm
  have hd := (BoundaryHodge.Localization.densityContinuous m).comp continuous_fst.continuousOn hm
  have hc (i j) : ContinuousOn (fun z => covJet m z.1 z.2 i j) (jetSet T r) := by
    apply (comp_cont (some i) j).sub
    exact continuousOn_finsetSum _ fun k _ =>
      ((gammaK_cont m i j k).comp
        continuous_fst.continuousOn hm).smul (comp_cont none k)
  have hf : ContinuousOn (fun z => formSize m G z.1 z.2) (jetSet T r) := by
    apply ContinuousOn.sqrt
    apply hd.mul
    exact continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      (hi i j).mul ((pairing_continuous G).comp_continuousOn
        ((comp_cont none i).prodMk (comp_cont none j)))
  have hg : ContinuousOn (fun z => derivSize m G z.1 z.2) (jetSet T r) := by
    apply ContinuousOn.sqrt
    apply hd.mul
    exact continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      continuousOn_finsetSum _ fun k _ => continuousOn_finsetSum _ fun l _ =>
        ((hi i k).mul (hi j l)).mul ((pairing_continuous G).comp_continuousOn
          ((hc i j).prodMk (hc k l)))
  obtain ⟨L,hL,H⟩ := jet_estimate (formSize m G) hf (formSize_smul m G)
  obtain ⟨B,hB,J⟩ := jet_estimate (derivSize m G) hg (derivSize_smul m G)
  refine ⟨L+B,by positivity,?_⟩
  intro t b
  rw [add_mul,ENNReal.ofReal_add (by positivity) (by positivity)]
  apply add_le_add (H t b)
  refine le_trans (le_of_eq (eLpNorm_congr_ae ?_)) (J t b)
  filter_upwards [ae_restrict_mem ball.isOpen.measurableSet] with x hx
  unfold derivSize covJet
  rw [gammaK_eq m t x hx]
  rfl

set_option maxHeartbeats 800000

/-- Geometric estimates uniform on any compact family, in particular on
the constant family Critical.euclidean. -/
lemma family_estimate [CompactSpace T] (m : Metrics T) (G : Gauge.StructureGroup r) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ t : T,
    let p : ℝ≥0 := 3
    letI : Fact (1 ≤ (p : ℝ≥0∞)) := ⟨by norm_num [p]⟩
    ∀ A : Forms r p, Connection G A → (∀ i, SmoothRep (A i)) →
    energy m t G A < ENNReal.ofReal ε →
    ∃ (g : Coeff ball p r 2) (a : Forms r p) (b : Forms r 2),
      GaugeMap G g ∧ SmoothRep g ∧ Acts A g a ∧ (∀ i, SmoothRep (a i)) ∧
      Coulomb m t a ∧ (∀ i, value (b i) =ᵐ[μ] value (a i)) ∧
      scaledNorm m t G b ≤ ENNReal.ofReal C * energy m t G A := by
  obtain ⟨C,hC,hF⟩ := uniform_energy m G
  obtain ⟨L,hL,hW⟩ := upper_bound m G
  let : Fact (1 ≤ ((3 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩
  exact transfer m G C L hC hL
    (fun t A hc _ => hF t A hc) hW

/-- The Euclidean unit ball with the invariant Lie algebra norm on curvature
and the sum of the L² norms of the form and its first derivative. -/
lemma euclidean_estimate (G : Gauge.StructureGroup r) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
    let p : ℝ≥0 := 3
    letI : Fact (1 ≤ (p : ℝ≥0∞)) := ⟨by norm_num [p]⟩
    ∀ A : Forms r p, Connection G A → (∀ i, SmoothRep (A i)) →
    energy Critical.euclidean () G A < ENNReal.ofReal ε →
    ∃ (g : Coeff ball p r 2) (a : Forms r p) (b : Forms r 2),
      GaugeMap G g ∧ SmoothRep g ∧ Acts A g a ∧ (∀ i, SmoothRep (a i)) ∧
      Coulomb Critical.euclidean () a ∧ (∀ i, value (b i) =ᵐ[μ] value (a i)) ∧
      scaledNorm Critical.euclidean () G b ≤
        ENNReal.ofReal C * energy Critical.euclidean () G A := by
  obtain ⟨ε,C,hε,hC,H⟩ := family_estimate Critical.euclidean G
  exact ⟨ε,C,hε,hC,H ()⟩

lemma of_fixed_radius
    (charts : ∀ (M : Manifold), Closed M → M.dim = 4 → ∀ h : RiemannianMetric M,
      ∃ R : ℝ, 0 < R ∧ ∃ (U : Type) (_ : TopologicalSpace U) (_ : CompactSpace U)
        (m : Metrics U), ∀ o : M, ∀ E, orthonormal h o E → ∃ t, normal m t h o E R) :
    Specs.IndexGeometry.GEO12.normalCriticalCoulomb := by
  intro M hc hd h
  obtain ⟨R,hR,U,top,compact,m,H⟩ := charts M hc hd h
  refine ⟨R,hR,U × Scale,inferInstance,inferInstance,scaledFamily m,?_,?_⟩
  · intro o
    refine ⟨frame_exists hd h o,?_⟩
    intro E hE s hs hsR
    obtain ⟨t,ht⟩ := H o E hE
    let q : Scale := ⟨s / R, (div_pos hs hR).le, (div_le_one hR).mpr hsR⟩
    refine ⟨(t,q),?_⟩
    have he : R * q.val = s := mul_div_cancel₀ s hR.ne'
    exact he ▸ normal_scale ht q (div_pos hs hR)
  exact fun _ G => family_estimate (scaledFamily m) G

end IndexGeometry.GEO12.NormalGauge
namespace IndexGeometry.GEO12.NormalGauge.Coordinates
open SmoothManifolds.ModelData SmoothManifolds.AtlasData
  SmoothManifolds.MapData SmoothManifolds.TangentData
  SmoothManifolds.TangentBundleData SmoothManifolds.MaximalFlowData
  SmoothManifolds.BundleOperationsData
  P202.MetricData P202.ConnectionData P202.GeodesicData
  P202.LeviCivitaData P202.ExponentialData P202.ConvexNormalData
  P202.Geometry Set Filter
open scoped Topology ContDiff InnerProductSpace
set_option maxHeartbeats 800000
variable {n : ℕ} {M : Type} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
abbrev V := EuclideanSpace ℝ (Fin 4)

open LocalCurveTrapping
abbrev fibre (i : TangentIndex S) (p : M) (hp : p ∈ i.val.source) :=
  (tangentStructure S).fiberCoordinates.equiv i.val i.property p hp

structure Patch (g : P202.MetricData.RiemannianMetric S) where
  chart : TangentIndex S
  base : Set M
  compact : IsCompact base
  sub : base ⊆ chart.val.source
  bound : ℝ
  pos : 0 < bound
  estimate : ∀ p (hp : p ∈ base) v, ‖fibre chart p (sub hp) v‖ ≤ bound * tangentNorm g p v

variable {g : P202.MetricData.RiemannianMetric S}

lemma patches [CompactSpace M] (g : P202.MetricData.RiemannianMetric S) :
    ∃ P : Finset (Patch g), ∀ p : M, ∃ a ∈ P, p ∈ a.base := by
  let : T2Space M := S.topologicalManifold.hausdorff
  have H (p : M) : ∃ a : Patch g, p ∈ interior a.base := by
    obtain ⟨e,he,hp⟩ := S.smoothStructure.property.1.1 p
    obtain ⟨C,hC,U,ho,hpu,hs,hh⟩ := local_coordinate_bound g ⟨e,he⟩ p hp
    obtain ⟨K,hK,hpK,hKU⟩ := exists_compact_subset ho hpu
    exact ⟨⟨⟨e,he⟩,K,hK,hKU.trans hs,C,hC,fun q hq v =>
      hh q _ v (hKU hq)⟩,hpK⟩
  obtain ⟨P,hP⟩ := isCompact_univ.elim_finite_subcover
    (fun a : Patch g => interior a.base) (fun _ => isOpen_interior)
    (fun p _ => mem_iUnion.mpr (H p))
  refine ⟨P,fun p => ?_⟩
  obtain ⟨a,ha,hpa⟩ := mem_iUnion₂.mp (hP (mem_univ p))
  exact ⟨a,ha,interior_subset hpa⟩

namespace Patch
variable (a : Patch g)
abbrev Params := ↥a.base × (V →L[ℝ] Euclidean n)
def frames : Set a.Params :=
  {z | ∀ v, chartNorm g a.chart z.1.val (z.2 v) = ‖v‖}

lemma closed : IsClosed a.frames := by
  rw [frames, ofPred_forall]
  apply isClosed_iInter
  intro v
  apply isClosed_eq _ continuous_const
  apply continuous_iff_continuousAt.mpr
  intro z
  exact (chartNorm_continuousAt g a.chart _ (a.sub z.1.property) (z.2 v)).comp
    (f := fun z : a.Params => (z.1.val,z.2 v)) (by fun_prop)

abbrev FrameParam := ↥a.frames
def center (z : a.FrameParam) : M := z.val.1.val
def vectors (z : a.FrameParam) : V →ₗ[ℝ] SmoothManifolds.TangentData.TangentSpace S (a.center z) :=
  (fibre a.chart _ (a.sub z.val.1.property)).symm.toLinearMap.comp z.val.2.toLinearMap

lemma norm_eq (z : a.FrameParam) (v : V) :
    tangentNorm g (a.center z) (a.vectors z v) = ‖v‖ := by
  erw [← chartNorm_coordinates g a.chart _ (a.sub z.val.1.property)]
  change chartNorm g a.chart _ (fibre a.chart _ _ ((fibre a.chart _ _).symm (z.val.2 v))) = _
  rw [LinearEquiv.apply_symm_apply]
  exact z.property v

instance : CompactSpace a.FrameParam := by
  let : CompactSpace ↥a.base := isCompact_iff_compactSpace.mp a.compact
  apply isCompact_iff_compactSpace.mp
  apply (isCompact_univ.prod (isCompact_closedBall (0 : V →L[ℝ] Euclidean n) a.bound)).of_isClosed_subset a.closed
  intro z hz
  refine ⟨trivial,?_⟩
  rw [Metric.mem_closedBall,dist_zero_right]
  apply ContinuousLinearMap.opNorm_le_bound _ a.pos.le
  intro v
  let w : a.FrameParam := ⟨z,hz⟩
  have H := a.estimate z.1.val z.1.property (a.vectors w v)
  erw [a.norm_eq w v] at H
  let L := fibre a.chart z.1.val (a.sub z.1.property)
  change ‖L (L.symm (z.2 v))‖ ≤ _ at H
  rwa [LinearEquiv.apply_symm_apply] at H

def frame (hd : n = 4) (z : a.FrameParam) :
    V ≃ₗ[ℝ] SmoothManifolds.TangentData.TangentSpace S (a.center z) := by
  let L := fibre a.chart _ (a.sub z.val.1.property)
  refine (LinearEquiv.ofInjectiveOfFinrankEq z.val.2.toLinearMap ?_ ?_).trans L.symm
  · apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    have H := a.norm_eq z v
    change tangentNorm g _ (L.symm (z.val.2 v)) = ‖v‖ at H
    change z.val.2 v = 0 at hv
    rw [hv,map_zero,SmoothMetrics.tangentNorm_zero] at H
    exact norm_eq_zero.mp H.symm
  · simp [V,Euclidean,hd]

lemma pairing_frame (hd : n = 4) (z : a.FrameParam) (u v : V) :
    P202.MetricData.pairing g (a.center z) (a.frame hd z u) (a.frame hd z v) = ⟪u,v⟫_ℝ := by
  have H (w : V) : P202.MetricData.pairing g (a.center z) (a.frame hd z w) (a.frame hd z w) = ⟪w,w⟫_ℝ := by
    rw [← SmoothMetrics.tangentNorm_sq,real_inner_self_eq_norm_sq]
    exact congrArg (· ^ 2) (a.norm_eq z w)
  have h := H (u+v)
  simp only [map_add,LinearMap.add_apply,inner_add_left,inner_add_right] at h
  rw [H u,H v,real_inner_comm u v] at h
  have hs : P202.MetricData.pairing g (a.center z) (a.frame hd z v) (a.frame hd z u) =
      P202.MetricData.pairing g (a.center z) (a.frame hd z u) (a.frame hd z v) := g.symmetric _ _ _
  linarith

def param (p : M) (hp : p ∈ a.base)
    (E : V ≃ₗ[ℝ] SmoothManifolds.TangentData.TangentSpace S p)
    (hE : ∀ u v, P202.MetricData.pairing g p (E u) (E v) = ⟪u,v⟫_ℝ) : a.FrameParam := by
  refine ⟨(⟨p,hp⟩,(E.trans (fibre a.chart p (a.sub hp))).toContinuousLinearEquiv.toContinuousLinearMap),?_⟩
  intro v
  refine (chartNorm_coordinates g a.chart p (a.sub hp) (E v)).trans ?_
  rw [tangentNorm,hE,real_inner_self_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)]

lemma frame_param (hd : n = 4) (p : M) (hp : p ∈ a.base)
    (E : V ≃ₗ[ℝ] SmoothManifolds.TangentData.TangentSpace S p)
    (hE : ∀ u v, P202.MetricData.pairing g p (E u) (E v) = ⟪u,v⟫_ℝ) :
    a.frame hd (a.param p hp E hE) = E := by
  apply LinearEquiv.ext
  intro v
  exact (fibre a.chart p (a.sub hp)).symm_apply_apply (E v)


end Patch

def modelEquiv {n : ℕ} (hd : n = 4) : V ≃ₗ[ℝ] Euclidean n := by
  subst n
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).toLinearEquiv

lemma model_inner {n : ℕ} (hd : n = 4) (i j : Fin n) :
    ⟪(modelEquiv hd).symm (Pi.single i 1), (modelEquiv hd).symm (Pi.single j 1)⟫_ℝ =
      if i = j then 1 else 0 := by
  subst n
  change ⟪EuclideanSpace.single i (1 : ℝ),EuclideanSpace.single j 1⟫_ℝ = _
  simp [EuclideanSpace.inner_single_left]

def basisCoord (hd : n = 4) (p : M)
    (E : V ≃ₗ[ℝ] SmoothManifolds.TangentData.TangentSpace S p) :=
  E.symm.trans (modelEquiv hd)

lemma basis_orthonormal (hd : n = 4) (p : M)
    (E : V ≃ₗ[ℝ] SmoothManifolds.TangentData.TangentSpace S p)
    (hE : ∀ u v, P202.MetricData.pairing g p (E u) (E v) = ⟪u,v⟫_ℝ) :
    IsOrthonormalCoordinates g p (basisCoord hd p E) := by
  intro i j
  exact (hE ((modelEquiv hd).symm (Pi.single i 1))
    ((modelEquiv hd).symm (Pi.single j 1))).trans (model_inner hd i j)

def ChartRange (g : P202.MetricData.RiemannianMetric S) (F : CurveFamily (Phase S))
    (hd : n = 4) (R : ℝ) : Prop :=
  ∀ (p : M) (E : V ≃ₗ[ℝ] SmoothManifolds.TangentData.TangentSpace S p),
    (∀ u v, P202.MetricData.pairing g p (E u) (E v) = ⟪u,v⟫_ℝ) →
    ∃ c, IsNormalChart g F p (basisCoord hd p E) R c

lemma chart_point {F : CurveFamily (Phase S)} {hd : n = 4} {R : ℝ} {p : M}
    {E : V ≃ₗ[ℝ] SmoothManifolds.TangentData.TangentSpace S p}
    (hE : ∀ u v, P202.MetricData.pairing g p (E u) (E v) = ⟪u,v⟫_ℝ)
    {c : ModelChart n .euclidean M} (hc : IsNormalChart g F p (basisCoord hd p E) R c)
    (v : V) (hv : ‖v‖ < R) :
    (⟨p,E v⟩ : Phase S) ∈ exponentialDomain F ∧
    fiberExponential F p (E v) = c.symm ⟨modelEquiv hd v, mem_univ _⟩ ∧
    fiberExponential F p (E v) ∈ c.source := by
  let w : ModelSpace n .euclidean := ⟨modelEquiv hd v,mem_univ _⟩
  have hw : (basisCoord hd p E).symm w.val = E v :=
    congrArg E ((modelEquiv hd).symm_apply_apply v)
  have hnorm : tangentNorm g p ((basisCoord hd p E).symm w.val) < R := by
    rw [hw,tangentNorm,hE,real_inner_self_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)]
    exact hv
  have H := hc.2.2.2.2.2 w hnorm
  rw [hw] at H
  exact ⟨H.1,H.2,H.2.symm ▸ c.map_target (show w ∈ c.target by
    rw [hc.2.2.2.2.1]; exact hnorm)⟩

section Jets
variable {T A B : Type} [TopologicalSpace T] [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B]

lemma spatial_jet {f : A × V → B} {z : A × V} (hf : ContDiffAt ℝ ∞ f z) (k : ℕ) :
    ContDiffAt ℝ ∞ (fun p : A × V => iteratedFDeriv ℝ k (fun x => f (p.1,x)) p.2) z := by
  induction k with
  | zero => exact (continuousMultilinearCurryFin0 ℝ V B).symm.contDiff.contDiffAt.comp z hf
  | succ k ih =>
    have h : ContDiffAt ℝ ∞ (Function.uncurry (fun p : A × V => fun x =>
        iteratedFDeriv ℝ k (fun y => f (p.1,y)) x)) (z,z.2) :=
      ih.comp (f := fun q : (A × V) × V => (q.1.1,q.2)) (z,z.2) (by fun_prop)
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) => V) B).symm.contDiff.contDiffAt.comp
      z (h.fderiv (m := ∞) (g := Prod.snd) (by fun_prop) (by simp))

def GermFamily (c : T → A) (f : T → V → B) (z : T × V) : Prop :=
  ContinuousAt c z.1 ∧ ∃ H : A × V → B, ContDiffAt ℝ ∞ H (c z.1,z.2) ∧
    (fun p : T × V => H (c p.1,p.2)) =ᶠ[𝓝 z] Function.uncurry f

variable {c : T → A} {f : T → V → B} {z : T × V}

lemma GermFamily.smooth (h : GermFamily c f z) : ContDiffAt ℝ ∞ (f z.1) z.2 := by
  obtain ⟨_,H,hH,he⟩ := h
  exact (hH.comp (f := fun x => (c z.1,x)) z.2 (by fun_prop)).congr_of_eventuallyEq
    (he.symm.comp_tendsto (show Tendsto (fun x => (z.1,x)) (𝓝 z.2) (𝓝 z) from
      continuousAt_const.prodMk_nhds continuousAt_id))

lemma GermFamily.continuous_jet (h : GermFamily c f z) (k : ℕ) :
    ContinuousAt (fun p : T × V => iteratedFDeriv ℝ k (f p.1) p.2) z := by
  obtain ⟨hc,H,hH,he⟩ := h
  have ht : ContinuousAt (fun p : T × V => (c p.1,p.2)) z :=
    (hc.comp continuousAt_fst).prodMk continuousAt_snd
  apply ((spatial_jet hH k).continuousAt.comp (f := fun p : T × V => (c p.1,p.2)) ht).congr
  filter_upwards [eventually_eventually_nhds.mpr he] with p hp
  have hh : (fun x => H (c p.1,x)) =ᶠ[𝓝 p.2] f p.1 :=
    (show (fun q : T × V => H (c q.1,q.2)) =ᶠ[𝓝 p] Function.uncurry f from hp).comp_tendsto (show Tendsto (fun x => (p.1,x)) (𝓝 p.2) (𝓝 p) from
      continuousAt_const.prodMk_nhds continuousAt_id)
  exact (hh.iteratedFDeriv ℝ k).eq_of_nhds
end Jets

namespace Patch
variable (a : Patch g)
abbrev Ambient (n : ℕ) := Euclidean n × (V →L[ℝ] Euclidean n)
def embed (z : a.FrameParam) : Ambient n := ((a.chart.val (a.center z)).val, z.val.2)
lemma embed_cont : Continuous a.embed := by
  apply Continuous.prodMk
  · exact continuous_subtype_val.comp (a.chart.val.continuousOn.comp_continuous
      (f := a.center) (by unfold center; fun_prop) (fun z => a.sub z.val.1.property))
  · exact continuous_snd.comp continuous_subtype_val

def initial (R : ℝ) (z : a.FrameParam × V) : Phase S :=
  ⟨a.center z.1, a.vectors z.1 (R • z.2)⟩
abbrev sourceChart := (tangentStructure S).chart a.chart.val a.chart.property

lemma initial_mem (R : ℝ) (z : a.FrameParam × V) : a.initial R z ∈ a.sourceChart.source := by
  unfold sourceChart
  rw [(tangentStructure S).chart_source]
  exact a.sub z.1.val.1.property

def phaseCoords (S : SmoothManifold n .euclidean M) (R : ℝ) (w : Ambient n × V) :=
  (tangentStructure S).productCoordinates.linearEquiv (w.1.1,w.1.2 (R • w.2))

lemma phaseCoords_smooth (R : ℝ) : ContDiff ℝ ∞ (phaseCoords S R) := by
  apply (tangentStructure S).productCoordinates.linearEquiv.toContinuousLinearEquiv.contDiff.comp
    (f := fun w : Ambient n × V => (w.1.1,w.1.2 (R • w.2)))
  fun_prop

lemma initial_coords (R : ℝ) (z : a.FrameParam × V) :
    (a.sourceChart (a.initial R z)).val = phaseCoords S R (a.embed z.1,z.2) :=
  ExponentialNormalCoordinates.fiberInclusion_chart (a.center z.1) a.chart.val
    a.chart.property (a.sub z.1.val.1.property) (z.1.val.2 (R • z.2))

lemma initial_cont (R : ℝ) : Continuous (a.initial R) := by
  have H : Continuous (fun z => a.sourceChart (a.initial R z)) := by
    apply continuous_induced_rng.mpr
    change Continuous (fun z => (a.sourceChart (a.initial R z)).val)
    simp_rw [initial_coords]
    exact (phaseCoords_smooth R).continuous.comp
      ((a.embed_cont.comp continuous_fst).prodMk continuous_snd)
  exact (a.sourceChart.symm.continuousOn.comp_continuous H
    (fun z => a.sourceChart.map_source (a.initial_mem R z))).congr
      (fun z => a.sourceChart.left_inv (a.initial_mem R z))

def endpoint (F : CurveFamily (Phase S)) (R : ℝ) (z : a.FrameParam) (x : V) :=
  exponential F (a.initial R (z,x))

lemma endpoint_germ (C : Connection (tangentBundle S)) (F : CurveFamily (Phase S))
    (hF : P202.GeodesicData.IsMaximalFamily S C F) (R : ℝ) (z : a.FrameParam × V)
    (hz : a.initial R z ∈ exponentialDomain F)
    (e : ModelChart n .euclidean M) (he : e ∈ S.smoothStructure.val)
    (hy : a.endpoint F R z.1 z.2 ∈ e.source) :
    GermFamily a.embed (fun t x => (e (a.endpoint F R t x)).val) z := by
  obtain ⟨U,ho,hu,H,hh,heq⟩ := (ExponentialNormalCoordinates.exponential_smooth C F hF
    (a.initial R z) hz).2 a.sourceChart
    (SmoothManifolds.TangentBundle.chart_mem S (tangentStructure S) a.chart.val a.chart.property)
    e he (a.initial_mem R z) hy
  change (a.sourceChart (a.initial R z)).val ∈ U at hu
  rw [initial_coords] at hu
  refine ⟨a.embed_cont.continuousAt,H ∘ phaseCoords S R,
    (hh.contDiffAt (ho.mem_nhds hu)).comp _ (phaseCoords_smooth R).contDiffAt,?_⟩
  filter_upwards [heq.comp_tendsto ((a.initial_cont R).tendsto z)] with w hw
  change H (phaseCoords S R (a.embed w.1,w.2)) = _
  rw [← initial_coords]
  exact hw
end Patch

namespace GermFamily
variable {T A B D : Type} [TopologicalSpace T] [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup D] [NormedSpace ℝ D]
  {c : T → A} {f : T → V → B} {z : T × V}

lemma post (h : GermFamily c f z) {G : B → D} (hG : ContDiffAt ℝ ∞ G (f z.1 z.2)) :
    GermFamily c (fun t x => G (f t x)) z := by
  obtain ⟨hc,H,hH,he⟩ := h
  refine ⟨hc,G ∘ H,?_,?_⟩
  · have H0 : H (c z.1,z.2) = f z.1 z.2 := he.eq_of_nhds
    rw [← H0] at hG
    exact hG.comp _ hH
  · exact he.mono fun _ e => congrArg G e

lemma prod (h : GermFamily c f z) {k : T → V → D} (hk : GermFamily c k z) :
    GermFamily c (fun t x => (f t x,k t x)) z := by
  obtain ⟨hc,H,hH,he⟩ := h
  obtain ⟨_,K,hK,he'⟩ := hk
  refine ⟨hc,fun y => (H y,K y),hH.prodMk hK,?_⟩
  filter_upwards [he,he'] with y hy hy' using Prod.ext hy hy'

lemma deriv (h : GermFamily c f z) :
    GermFamily c (fun t => fderiv ℝ (f t)) z := by
  obtain ⟨hc,H,hH,he⟩ := h
  have hs : ContDiffAt ℝ ∞ (Function.uncurry (fun p : A × V => fun x =>
        H (p.1,x))) ((c z.1,z.2),z.2) :=
    hH.comp (f := fun q : (A × V) × V => (q.1.1,q.2)) _ (by fun_prop)
  refine ⟨hc,fun p => fderiv ℝ (fun y => H (p.1,y)) p.2,
    hs.fderiv (g := Prod.snd) (m := ∞) (by fun_prop) (by simp),?_⟩
  filter_upwards [eventually_eventually_nhds.mpr he] with p hp
  have hh : (fun x => H (c p.1,x)) =ᶠ[𝓝 p.2] f p.1 :=
    (show (fun q : T × V => H (c q.1,q.2)) =ᶠ[𝓝 p] Function.uncurry f from hp).comp_tendsto
      (show Tendsto (fun x => (p.1,x)) (𝓝 p.2) (𝓝 p) from continuousAt_const.prodMk_nhds continuousAt_id)
  exact hh.fderiv_eq

lemma within (s : Set V) (hs : UniqueDiffOn ℝ s)
    (h : ∀ p : T × V, p.2 ∈ s → GermFamily c f p) (k : ℕ) :
    ContinuousOn (fun p : T × V => iteratedFDerivWithin ℝ k (f p.1) s p.2)
      (univ ×ˢ s) := by
  apply (show ContinuousOn (fun p : T × V => iteratedFDeriv ℝ k (f p.1) p.2)
    (univ ×ˢ s) from fun p hp => ((h p hp.2).continuous_jet k).continuousWithinAt).congr
  intro p hp
  exact iteratedFDerivWithin_eq_iteratedFDeriv hs ((h p hp.2).smooth.of_le (by simp)) hp.2
end GermFamily
end IndexGeometry.GEO12.NormalGauge.Coordinates
namespace IndexGeometry.GEO12.NormalGauge.Coordinates
open Set Filter _root_.IndexGeometry.GEO12.Geometry
open scoped Topology ContDiff _root_.Manifold
set_option maxHeartbeats 800000

section NativeJets
variable {N : Manifold} {T A : Type} [TopologicalSpace T] [NormedAddCommGroup A] [NormedSpace ℝ A]
  {c : T → A} {f : T → V → N} {z : T × V}

lemma GermFamily.congr {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {u w : T → V → B} (h : GermFamily c u z)
    (e : Function.uncurry u =ᶠ[𝓝 z] Function.uncurry w) : GermFamily c w z := by
  obtain ⟨hc,H,hH,he⟩ := h
  exact ⟨hc,H,hH,he.trans e⟩

def NativeGerm (c : T → A) (f : T → V → N) (z : T × V) :=
  ContinuousAt (Function.uncurry f) z ∧
  GermFamily c (fun t => extChartAt N.model (f z.1 z.2) ∘ f t) z

lemma NativeGerm.smooth (h : NativeGerm c f z) :
    ContMDiffAt 𝓘(ℝ,V) N.model ∞ (f z.1) z.2 := by
  apply contMDiffAt_iff_target.mpr
  exact ⟨h.1.comp (f := fun x => (z.1,x)) (by fun_prop), contMDiffAt_iff_contDiffAt.mpr h.2.smooth⟩

lemma NativeGerm.scalar (hc : N.model.boundary N = ∅) (h : NativeGerm c f z)
    {b : N → ℝ} (hb : ContMDiffAt N.model 𝓘(ℝ,ℝ) ∞ b (f z.1 z.2)) :
    GermFamily c (fun t => b ∘ f t) z := by
  let y := f z.1 z.2
  let e := extChartAt N.model y
  have hi : e y ∈ interior (range N.model) :=
    (N.model.isInteriorPoint_iff_not_isBoundaryPoint y).mpr
      (show y ∉ N.model.boundary N by simp [hc])
  have H : ContDiffAt ℝ ∞ (b ∘ e.symm) (e y) := by
    have H := (contMDiffAt_iff.mp hb).2
    apply ContDiffWithinAt.contDiffAt _ (mem_interior_iff_mem_nhds.mp hi)
    simpa only [writtenInExtChartAt,extChartAt_model_space_eq_id,PartialEquiv.refl_coe,
      Function.id_comp] using! H
  apply (h.2.post H).congr
  filter_upwards [h.1.preimage_mem_nhds (extChartAt_source_mem_nhds (I := N.model) y)] with q hq
  exact congrArg b (e.left_inv hq)


lemma GermFamily.mul {u w : T → V → ℝ} (hu : GermFamily c u z) (hw : GermFamily c w z) :
    GermFamily c (fun t x => u t x * w t x) z :=
  (hu.prod hw).post (G := fun q => q.1 * q.2) (by fun_prop)

lemma GermFamily.sum {ι : Type} (hc : ContinuousAt c z.1) (s : Finset ι)
    {u : ι → T → V → ℝ} (h : ∀ i, GermFamily c (u i) z) :
    GermFamily c (fun t x => ∑ i ∈ s, u i t x) z := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨hc,fun _ => 0,contDiffAt_const,Eventually.of_forall fun _ => by simp [Function.uncurry]⟩
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact ((h i).prod ih).post (G := fun q => q.1 + q.2) (by fun_prop)

lemma decompose (y p : N) (hp : p ∈ (extChartAt N.model y).source) (v : Tangent N p) :
    ∑ i, components y p v i • coordField y i p = v := by
  let L := mfderiv N.model 𝓘(ℝ, Model N) (extChartAt N.model y) p
  let D : Model N →L[ℝ] Tangent N p := L.inverse
  have hc (i : Fin N.dim) : components y y (basis y i) = Pi.single i 1 := by
    unfold components
    rw [mfderiv_extChartAt_self]
    exact Pi.basisFun_apply _ _ _
  have h (i : Fin N.dim) : coordField y i p =
      D ((Pi.basisFun ℝ (Fin N.dim)) i) := by
    unfold coordField Geometry.extend
    rw [hc,Pi.basisFun_apply]
    rfl
  simp_rw [h, ← map_smul D]
  rw [← map_sum]
  apply (isInvertible_mfderiv_extChartAt hp).inverse_apply_eq.mpr
  change (∑ i, components y p v i • Pi.basisFun ℝ (Fin N.dim) i) = components y p v
  exact (Pi.basisFun ℝ (Fin N.dim)).sum_repr _

lemma df_coord (b : V → N) (x : V) (hb : MDifferentiableAt 𝓘(ℝ,V) N.model b x)
    (y : N) (hy : b x ∈ (extChartAt N.model y).source) (v : V) :
    fderiv ℝ (extChartAt N.model y ∘ b) x v =
      components y (b x) (mfderiv 𝓘(ℝ,V) N.model b x v) := by
  have H := mfderiv_comp_apply x (mdifferentiableAt_extChartAt (x := y) (by simpa using hy)) hb v
  rw [mfderiv_eq_fderiv] at H
  exact H

def pullPair (g : RiemannianMetric N) (b : V → N) (x u v : V) :=
  g.g (b x) (mfderiv 𝓘(ℝ,V) N.model b x u) (mfderiv 𝓘(ℝ,V) N.model b x v)

lemma df_expand (g : RiemannianMetric N) (b : V → N) (x : V)
    (hb : MDifferentiableAt 𝓘(ℝ,V) N.model b x)
    (y : N) (hy : b x ∈ (extChartAt N.model y).source) (u v : V) :
    (∑ i, ∑ j, fderiv ℝ (extChartAt N.model y ∘ b) x u i *
      (fderiv ℝ (extChartAt N.model y ∘ b) x v j *
        g.g (b x) (coordField y i (b x)) (coordField y j (b x)))) = pullPair g b x u v := by
  rw [df_coord b x hb y hy,df_coord b x hb y hy]
  let J := mfderiv 𝓘(ℝ,V) N.model b x
  calc
    _ = g.g (b x) (∑ i, components y (b x) (J u) i • coordField y i (b x))
        (∑ j, components y (b x) (J v) j • coordField y j (b x)) := by
      simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
        dsimp [J]; ring
    _ = _ := by rw [decompose y _ hy,decompose y _ hy]; rfl

lemma pullPair_germ
    (hs : ∀ (y : N) (i : Fin N.dim),
      VectorFieldOn N (extChartAt N.model y).source (coordField y i))
    (hc : N.model.boundary N = ∅) (g : RiemannianMetric N)
    (hf : ∀ᶠ p in 𝓝 z, NativeGerm c f p) (u v : V) :
    GermFamily c (fun t x => pullPair g (f t) x u v) z := by
  let y := f z.1 z.2
  have h := hf.self_of_nhds
  have hy : y ∈ (extChartAt N.model y).source := mem_extChartAt_source y
  have d (w : V) (i : Fin N.dim) : GermFamily c
      (fun t x => fderiv ℝ (extChartAt N.model y ∘ f t) x w i) z :=
    h.2.deriv.post (G := fun L => L w i) (by fun_prop)
  have b (i j : Fin N.dim) : GermFamily c
      (fun t x => g.g (f t x) (coordField y i (f t x)) (coordField y j (f t x))) z := by
    have ho := isOpen_extChartAt_source (I := N.model) y
    exact h.scalar hc ((g.smooth _ ho _ _ (hs y i) (hs y j)).contMDiffAt (ho.mem_nhds hy))
  have H := GermFamily.sum h.2.1 Finset.univ fun i =>
    GermFamily.sum h.2.1 Finset.univ fun j => (d u i).mul ((d v j).mul (b i j))
  apply H.congr
  filter_upwards [hf,h.1.preimage_mem_nhds (extChartAt_source_mem_nhds (I := N.model) y)]
    with p hp hpy
  exact df_expand g _ _ (hp.smooth.mdifferentiableAt (by simp)) y hpy u v
end NativeJets
open SmoothManifolds.ModelData SmoothManifolds.AtlasData
  SmoothManifolds.MapData SmoothManifolds.TangentData
  SmoothManifolds.TangentBundleData SmoothManifolds.MaximalFlowData
  SmoothManifolds.BundleOperationsData
  P202.MetricData P202.ConnectionData P202.GeodesicData
  P202.LeviCivitaData P202.ExponentialData P202.ConvexNormalData
  P202.Geometry Set Filter
open scoped Topology ContDiff InnerProductSpace

namespace Presentation
variable {N : Manifold} {h : IndexGeometry.GEO12.RiemannianMetric N}

variable (P : Presentation N h)

lemma native_germ (a : Patch P.metric) (r : ℝ) (z : a.FrameParam × V)
    (hz : a.initial r z ∈ exponentialDomain P.flow) :
    NativeGerm a.embed (a.endpoint P.flow r) z := by
  let y := a.endpoint P.flow r z.1 z.2
  have hc : ContinuousAt (Function.uncurry (a.endpoint P.flow r)) z :=
    (ExponentialNormalCoordinates.exponential_smooth P.conn P.flow P.maximal _ hz).1.comp
      (f := a.initial r) (a.initial_cont r).continuousAt
  refine ⟨hc,?_⟩
  obtain ⟨e,he,hy⟩ := P.S.smoothStructure.property.1.1 y
  obtain ⟨U,ho,hu,H,hH,heq⟩ :=
    (P.fromSmooth y).2 e he (Atlas.chart N y) (N.compatible (chart_mem_atlas _ y))
      hy (mem_chart_source _ y)
  have hg := a.endpoint_germ P.conn P.flow P.maximal r z hz e he hy
  apply (hg.post (G := H) (hH.contDiffAt (ho.mem_nhds hu))).congr
  filter_upwards [heq.comp_tendsto hc] with w hw
  exact hw.trans (N.inclusion _).symm

lemma chart_smooth (e : ModelChart N.dim .euclidean N) (he : e ∈ P.S.smoothStructure.val)
    (y : N) (hy : y ∈ e.source) :
    ContMDiffAt N.model 𝓘(ℝ,Euclidean N.dim) ∞ (fun q => (e q).val) y := by
  obtain ⟨U,ho,hu,H,hH,heq⟩ :=
    (P.toSmooth y).2 (Atlas.chart N y) (N.compatible (chart_mem_atlas _ y))
      e he (mem_chart_source _ y) hy
  have hx : extChartAt N.model y y ∈ U := by
    rw [show extChartAt N.model y y = (Atlas.chart N y y).val from N.inclusion _]
    exact hu
  have hf := (contMDiffAt_iff_contDiffAt.mpr (hH.contDiffAt (ho.mem_nhds hx))).comp y
    (contMDiffAt_extChartAt (I := N.model) (x := y))
  apply hf.congr_of_eventuallyEq
  filter_upwards [heq] with q hq
  change (e q).val = H (extChartAt N.model y q)
  rw [show extChartAt N.model y q = (Atlas.chart N y q).val from N.inclusion _]
  exact hq.symm

lemma parametrization (hd : N.dim = 4) (a : Patch P.metric) (t : a.FrameParam)
    {R : ℝ} (H : ChartRange P.metric P.flow hd R) {r : ℝ} (hr : 0 < r) (hrR : r < R) :
    ∃ e : OpenPartialHomeomorph V N,
    Metric.closedBall (0 : V) 1 ⊆ e.source ∧ e 0 = a.center t ∧
    ContMDiffOn 𝓘(ℝ,V) N.model ∞ e e.source ∧
    ContMDiffOn N.model 𝓘(ℝ,V) ∞ e.symm e.target ∧
    EqOn e (a.endpoint P.flow r t) e.source ∧
    ∀ x ∈ e.source, a.initial r (t,x) ∈ exponentialDomain P.flow := by
  let E := a.frame hd t
  obtain ⟨d,hdn⟩ := H (a.center t) E (a.pairing_frame hd t)
  let L := (modelEquiv hd).toContinuousLinearEquiv
  let b : V ≃ₜ ModelSpace N.dim .euclidean :=
    ((Homeomorph.smulOfNeZero r hr.ne').trans L.toHomeomorph).trans
      (Homeomorph.Set.univ _).symm
  let e := b.transOpenPartialHomeomorph d.symm
  have source (x : V) : x ∈ e.source ↔ ‖r • x‖ < R := by
    change b x ∈ d.target ↔ _
    rw [hdn.2.2.2.2.1]
    change tangentNorm P.metric _ ((basisCoord hd (a.center t) E).symm
      (modelEquiv hd (r • x))) < R ↔ _
    rw [show (basisCoord hd (a.center t) E).symm (modelEquiv hd (r • x)) = E (r • x) from
      congrArg E ((modelEquiv hd).symm_apply_apply _)]
    exact iff_of_eq (congrArg (· < R) (a.norm_eq t (r • x)))
  have K (x : V) (hx : x ∈ Metric.closedBall (0 : V) 1) : x ∈ e.source := by
    rw [source,norm_smul,Real.norm_of_nonneg hr.le]
    rw [Metric.mem_closedBall,dist_zero_right] at hx
    exact (mul_le_of_le_one_right hr.le hx).trans_lt hrR
  have Hx (x : V) (hx : x ∈ e.source) := chart_point (a.pairing_frame hd t) hdn
    (r • x) ((source x).mp hx)
  have he : EqOn e (a.endpoint P.flow r t) e.source := fun x hx => (Hx x hx).2.1.symm
  refine ⟨e,fun x hx => K x hx,?_,?_,?_,he,fun x hx => (Hx x hx).1⟩
  · change d.symm (b 0) = _
    have h0 : b 0 = d (a.center t) := by
      apply Subtype.ext
      rw [hdn.2.2.2.1]
      change modelEquiv hd (r • (0 : V)) = _
      rw [smul_zero,map_zero]
    rw [h0,d.left_inv hdn.2.2.1]
  · intro x hx
    apply ContMDiffAt.contMDiffWithinAt
    exact (P.native_germ a r (t,x) (Hx x hx).1).smooth.congr_of_eventuallyEq
      (he.eventuallyEq_of_mem (e.open_source.mem_nhds hx))
  · intro y hy
    have hs := P.chart_smooth d hdn.2.1 y hy
    let B := r⁻¹ • L.symm.toContinuousLinearMap
    exact (B.contMDiff.contMDiffAt.comp y hs).contMDiffWithinAt


end Presentation

section Gram
variable {N : Manifold} (h : RiemannianMetric N)
def pullGram (r : ℝ) (f : V → N) (x : V) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => (r^2)⁻¹ *
    pullPair h f x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

lemma pair_cast {p q : N} (hp : p = q) (v w : Tangent N p) :
    h.g q (tangentSpaceCast N.model p q v) (tangentSpaceCast N.model p q w) = h.g p v w := by
  subst q
  rfl

lemma gram_congr {f b : V → N} {x : V} (he : f =ᶠ[𝓝 x] b) (r : ℝ) :
    pullGram h r f x = pullGram h r b x := by
  ext i j
  simp only [pullGram,Matrix.of_apply,pullPair,he.mfderiv_eq]
  exact congrArg ((r ^ 2)⁻¹ * ·) (pair_cast h he.eq_of_nhds.symm _ _)

private lemma gram_pos_aux {W : Type} [AddCommGroup W] [Module ℝ W]
    (B : Module.Basis (Fin 4) ℝ V) (J : V →ₗ[ℝ] W) (hj : Function.Injective J)
    (g : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (gs : ∀ v w, g v w = g w v)
    (gp : ∀ v, v ≠ 0 → 0 < g v v) (c : ℝ) (hc : 0 < c) :
    (Matrix.of fun i j => c * g (J (B i)) (J (B j))).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · ext i j
    simp only [Matrix.conjTranspose_apply,star_trivial,Matrix.of_apply]
    rw [gs]
  intro v hv
  have hn : B.equivFun.symm v ≠ 0 := (map_ne_zero_iff _ B.equivFun.symm.injective).mpr hv
  have hp := mul_pos hc (gp _ ((map_ne_zero_iff J hj).mpr hn))
  rw [B.equivFun_symm_apply] at hp
  simpa only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,
    smul_eq_mul,star_trivial,dotProduct,Matrix.mulVec,Matrix.of_apply,
    Finset.mul_sum,gs,mul_comm,mul_left_comm,mul_assoc] using hp

lemma gram_positive (r : ℝ) (hr : 0 < r) (e : OpenPartialHomeomorph V N)
    (he : ContMDiffOn 𝓘(ℝ,V) N.model ∞ e e.source)
    (hi : ContMDiffOn N.model 𝓘(ℝ,V) ∞ e.symm e.target)
    {x : V} (hx : x ∈ e.source) : (pullGram h r e x).PosDef := by
  have hd : e.MDifferentiable 𝓘(ℝ,V) N.model :=
    ⟨he.mdifferentiableOn (by simp),hi.mdifferentiableOn (by simp)⟩
  let J : V →L[ℝ] Tangent N (e x) := mfderiv 𝓘(ℝ,V) N.model e x
  let B := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  have hj : Function.Injective J := hd.mfderiv_injective hx
  have H := gram_pos_aux B J.toLinearMap hj (h.g (e x)) (h.symm _) (h.positive _)
    ((r^2)⁻¹) (by positivity)
  have hb (i) : B i = EuclideanSpace.single i 1 := EuclideanSpace.basisFun_apply _ _ i
  simp_rw [hb] at H
  exact H
end Gram

lemma sigma_continuous {I : Type} {U : I → Type} [∀ i, TopologicalSpace (U i)]
    {B : Type} [TopologicalSpace B] (s : Set V) (f : (Σ i, U i) × V → B)
    (h : ∀ i, ContinuousOn (fun z : U i × V => f (⟨i,z.1⟩,z.2)) (univ ×ˢ s)) :
    ContinuousOn f (univ ×ˢ s) := by
  rintro ⟨⟨i,t⟩,x⟩ hx
  let j : U i × V → (Σ i, U i) × V := Prod.map (Sigma.mk i) id
  have ho : Topology.IsOpenEmbedding j :=
    Topology.IsOpenEmbedding.sigmaMk.prodMap Topology.IsOpenEmbedding.id
  have H := ho.map_nhdsWithin_preimage_eq (x := (t,x)) (s := univ ×ˢ s)
  change Tendsto f (𝓝[univ ×ˢ s] (j (t,x))) _
  rw [← H, tendsto_map'_iff]
  exact h i (t,x) ⟨trivial,hx.2⟩
namespace Presentation
variable {N : Manifold} {h : IndexGeometry.GEO12.RiemannianMetric N}

lemma exists_of_closed (hc : Closed N) (h : IndexGeometry.GEO12.RiemannianMetric N) :
    Nonempty (Presentation N h) := by
  obtain ⟨S,m,C,_,F,e,ht,hf,he,hm,hC,_,hF⟩ :=
    Support.Geodesics.boundaryless N h hc.2
  exact ⟨⟨S,m,C,F,e,ht,hf,he,hm,hC,hF⟩⟩

variable (P : Presentation N h)

lemma common_range [CompactSpace N] (hd : N.dim = 4) :
    ∃ R : ℝ, 0 < R ∧ ChartRange P.metric P.flow hd R := by
  obtain ⟨R,hR,H⟩ := Support.Geodesics.uniformRadius P.S P.metric P.conn P.flow P.levi P.maximal
  refine ⟨R,hR,?_⟩
  intro p E hE
  obtain ⟨d,hs,he,_,hi,hb⟩ := H p
  exact ConvexNormalNeighborhoods.normal_chart_of_fiber_ball P.conn P.flow P.maximal
    P.metric d hs he hi p _ (basis_orthonormal hd p E hE) R hR hb


lemma covers (hd : N.dim = 4) (p : N) (E : V ≃ₗ[ℝ] Tangent N p)
    (hE : orthonormal h p E) (a : Patch P.metric) (hp : p ∈ a.base) :
    ∃ z : a.FrameParam, ∃ he : a.center z = p,
      he ▸ ((a.frame hd z).trans (P.native (a.center z))) = E := by
  let L := E.trans (P.native p).symm
  have H (u v : V) : P202.MetricData.pairing P.metric p (L u) (L v) = ⟪u,v⟫_ℝ := by
    rw [P.isometry]
    change h.g p (P.native p ((P.native p).symm (E u))) (P.native p ((P.native p).symm (E v))) = _
    rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,hE]
  refine ⟨a.param p hp L H,rfl,?_⟩
  change (a.frame hd (a.param p hp L H)).trans (P.native p) = E
  rw [a.frame_param hd p hp L H]
  exact LinearEquiv.ext fun v => (P.native p).apply_symm_apply (E v)

end Presentation

open BoundaryHodge

def unionMetrics {I : Type} {U : I → Type} [∀ i, TopologicalSpace (U i)]
    (m : ∀ i, Metrics (U i)) : Metrics (Σ i, U i) where
  inv t := (m t.1).inv t.2
  positive t := (m t.1).positive t.2
  smooth t := (m t.1).smooth t.2
  jets k i j := sigma_continuous _ _ (fun l => (m l).jets k i j)

namespace Presentation
variable {N : Manifold} {h : IndexGeometry.GEO12.RiemannianMetric N} (P : Presentation N h)

lemma patch_metrics (hc : Closed N) (hd : N.dim = 4) (a : Patch P.metric)
    {R : ℝ} (H : ChartRange P.metric P.flow hd R) {r : ℝ} (hr : 0 < r) (hrR : r < R) :
    ∃ m : Metrics a.FrameParam, ∀ t, normal m t h (a.center t)
      ((a.frame hd t).trans (P.native (a.center t))) r := by
  let b := a.endpoint P.flow r
  let G := fun t => pullGram h r (b t)
  have hp (t) (x : V) (hx : x ∈ K) : (G t x).PosDef := by
    obtain ⟨e,hK,_,he,hi,heq,_⟩ := P.parametrization hd a t H hr hrR
    change (pullGram h r (a.endpoint P.flow r t) x).PosDef
    rw [← gram_congr h (heq.eventuallyEq_of_mem (e.open_source.mem_nhds (hK hx)))]
    exact gram_positive h r hr e he hi (hK hx)
  have hu : UniqueDiffOn ℝ K := uniqueDiffOn_convex (convex_closedBall (0 : V) 1)
    (by rw [interior_closedBall _ one_ne_zero]; exact Metric.nonempty_ball.mpr zero_lt_one)
  have hdF (z : a.FrameParam × V) (hz : z.2 ∈ K) :
      ∀ᶠ w in 𝓝 z, NativeGerm a.embed b w := by
    obtain ⟨e,hK,_,_,_,_,hD⟩ := P.parametrization hd a z.1 H hr hrR
    have hmem := hD z.2 (hK hz)
    have ho := ExponentialNormalCoordinates.domain_isOpen P.conn P.flow P.maximal
    filter_upwards [(ho.preimage (a.initial_cont r)).mem_nhds
      (show z ∈ a.initial r ⁻¹' exponentialDomain P.flow from hmem)] with w hw
    exact P.native_germ a r w hw
  have hj (i j : Fin 4) (z : a.FrameParam × V) (hz : z.2 ∈ K) :
      GermFamily a.embed (fun t x => G t x i j) z := by
    have hq := pullPair_germ (N := N)
      (fun y k => Transport.Native.extend_smooth y (Geometry.basis y k))
      hc.2 h (hdF z hz) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    exact hq.post (G := fun u => (r^2)⁻¹ * u) (by fun_prop)
  have hG : BoundaryHodge.Localization.EntryFamily K G := by
    intro i j
    exact ⟨hu,fun t x hx => (hj i j (t,x) hx).smooth.contDiffWithinAt,
      GermFamily.within K hu (hj i j)⟩
  have hInv := hG.inv fun t x hx => (hp t x hx).isUnit
  let m : Metrics a.FrameParam := {
    inv := fun t x => (G t x)⁻¹
    positive := fun t x hx => (hp t x hx).inv
    smooth := fun t i j => (hInv i j).smooth t
    jets := fun k i j => (hInv i j).jets k }
  refine ⟨m,fun t => ?_⟩
  obtain ⟨e,hK,h0,he,hi,heq,hD⟩ := P.parametrization hd a t H hr hrR
  refine ⟨P,e,hK,h0,he,hi,?_,?_⟩
  · intro x hx
    unfold reaches
    have hv : (P.native (a.center t)).symm
        (r • ((a.frame hd t).trans (P.native (a.center t))) x) = a.vectors t (r • x) := by
      rw [map_smul,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,map_smul]
      rfl
    rw [hv]
    exact ⟨hD x hx,(heq hx).symm⟩
  intro x hx i j
  change ((G t x)⁻¹)⁻¹ i j = pullGram h r e x i j
  let : Invertible (G t x) := (hp t x hx).isUnit.invertible
  rw [Matrix.inv_inv_of_invertible,gram_congr h
    (heq.eventuallyEq_of_mem (e.open_source.mem_nhds (hK hx)))]

lemma fixed_radius (N : Manifold) (hc : Closed N) (hd : N.dim = 4)
    (h : IndexGeometry.GEO12.RiemannianMetric N) :
    ∃ R : ℝ, 0 < R ∧ ∃ (U : Type) (_ : TopologicalSpace U) (_ : CompactSpace U)
      (m : Metrics U), ∀ o : N, ∀ E, orthonormal h o E → ∃ t, normal m t h o E R := by
  let : CompactSpace N := hc.1
  obtain ⟨P⟩ := exists_of_closed hc h
  obtain ⟨R,hR,H⟩ := P.common_range hd
  obtain ⟨s,hs⟩ := patches P.metric
  choose m hm using fun i : ↥s =>
    P.patch_metrics hc hd i.val H (half_pos hR) (half_lt_self hR)
  refine ⟨R/2,half_pos hR,(Σ i : ↥s, i.val.FrameParam),inferInstance,inferInstance,
    unionMetrics m,?_⟩
  intro o E hE
  obtain ⟨a,ha,ho⟩ := hs o
  obtain ⟨z,hz,he⟩ := P.covers hd o E hE a ho
  subst o
  subst E
  exact ⟨⟨⟨a,ha⟩,z⟩,hm ⟨a,ha⟩ z⟩

end Presentation
end IndexGeometry.GEO12.NormalGauge.Coordinates

theorem IndexGeometry.GEO12.normalCriticalCoulomb :
    Specs.IndexGeometry.GEO12.normalCriticalCoulomb :=
  IndexGeometry.GEO12.NormalGauge.of_fixed_radius
    IndexGeometry.GEO12.NormalGauge.Coordinates.Presentation.fixed_radius
