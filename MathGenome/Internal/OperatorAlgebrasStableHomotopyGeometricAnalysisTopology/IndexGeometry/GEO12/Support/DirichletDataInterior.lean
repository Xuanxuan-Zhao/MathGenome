import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.WeakHeatRegularity
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.DirichletDataEnergy
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.WeakHeatRegularity
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.NormNum
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Instances.Matrix
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.DirichletDataInterior
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Measure.OpenPos

open MeasureTheory Filter Set Topology
noncomputable section
open scoped Manifold ContDiff
namespace IndexGeometry.GEO12.DirichletKernels.SmoothData.Interior
open RicciFlow Geometry
attribute [local instance] energyMeasurableSpace
attribute [local instance] energyBorelSpace

variable {M : Manifold} {μ : Measure M} {I : Set ℝ} {D O : Set M}
  {W : ℝ → Lp ℝ 2 (μ.restrict D)} {v : ℝ → M → ℝ}

/-- Upgrade local identification in almost every time slice through the closed face. -/
lemma every_slice (hi : I ⊆ closure (interior I)) (ho : O ⊆ D) (hmO : MeasurableSet O)
    (hw : ContinuousOn W I) (hv : ∀ x ∈ O, ContinuousOn (fun t => v t x) I)
    (he : ∀ᵐ t ∂volume.restrict I, ⇑(W t) =ᵐ[μ.restrict O] v t)
    (t : ℝ) (ht : t ∈ I) : ⇑(W t) =ᵐ[μ.restrict O] v t := by
  have hd := Measure.dense_of_ae (ae_imp_of_ae_restrict he)
  have hc := closure_minimal (hd.open_subset_closure_inter isOpen_interior)
    isClosed_closure (hi ht)
  obtain ⟨s,hs,hl⟩ := mem_closure_iff_seq_limit.mp hc
  have hm (n : ℕ) : s n ∈ I := interior_subset (hs n).1
  have hlim : Tendsto s atTop (𝓝[I] t) :=
    tendsto_nhdsWithin_iff.mpr ⟨hl,Eventually.of_forall hm⟩
  obtain ⟨σ,hσ,hx⟩ := (tendstoInMeasure_of_tendsto_Lp
    ((hw t ht).tendsto.comp hlim)).exists_seq_tendsto_ae
  have eq (n : ℕ) : ⇑(W (s (σ n))) =ᵐ[μ.restrict O] v (s (σ n)) :=
    (hs (σ n)).2 (hm _)
  have hO : ∀ᵐ x ∂μ.restrict O, x ∈ O := by
    exact ae_restrict_mem hmO
  filter_upwards [ae_restrict_of_ae_restrict_of_subset ho hx, ae_all_iff.mpr eq, hO]
    with x h e hox
  exact tendsto_nhds_unique h (((hv x hox t ht).tendsto.comp
    (hlim.comp hσ.tendsto_atTop)).congr' (Eventually.of_forall fun n => (e n).symm))

variable {ρ : ℝ → M → ℝ} {R : ℝ → (M → ℝ) → M → ℝ}

def ClassicalOn (I : Set ℝ) (O : Set M) (R : ℝ → (M → ℝ) → M → ℝ)
    (v : ℝ → M → ℝ) : Prop :=
  SmoothOnCylinder I O v ∧ ∀ t ∈ I, ∀ x ∈ O,
    HasDerivWithinAt (fun r => v r x) (R t (v t) x) I t

lemma ClassicalOn.space (hv : ClassicalOn I O R v) {t : ℝ} (ht : t ∈ I) :
    ContinuousOn (v t) O :=
  hv.1.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun _ hx => ⟨ht,hx⟩)

lemma glue [μ.IsOpenPosMeasure] (hi : I ⊆ closure (interior I))
    (hw : ContinuousOn W I)
    (hp : ∀ t ∈ I, ∀ x ∈ D, ρ t x ≠ 0)
    (hc : ∀ x ∈ D, ContinuousOn (fun t => ρ t x) I)
    (hr : ∀ t ∈ I, ∀ x ∈ D, ∀ f g : M → ℝ, f =ᶠ[𝓝 x] g → R t f x = R t g x)
    (hl : ∀ x ∈ D, ∃ O : Set M, IsOpen O ∧ x ∈ O ∧ O ⊆ D ∧
      ∃ v, ClassicalOn I O R v ∧
        ∀ᵐ t ∂volume.restrict I, ⇑(W t) =ᵐ[μ.restrict O] fun y => ρ t y * v t y) :
    ∃ u, ClassicalOn I D R u ∧
      ∀ t ∈ I, ⇑(W t) =ᵐ[μ.restrict D] fun y => ρ t y * u t y := by
  classical
  choose O op mem sub v sol rep using fun x : D => hl x x.property
  have slices (i : D) (t : ℝ) (ht : t ∈ I) :
      ⇑(W t) =ᵐ[μ.restrict (O i)] fun y => ρ t y * v i t y :=
    every_slice (v := fun r y => ρ r y * v i r y) hi (sub i) (op i).measurableSet hw
      (fun y hy => (hc y (sub i hy)).mul fun r hr' =>
        ((sol i).2 r hr' y hy).continuousWithinAt) (rep i) t ht
  have agree (i j : D) (t : ℝ) (ht : t ∈ I) :
      EqOn (v i t) (v j t) (O i ∩ O j) := by
    apply Measure.eqOn_open_of_ae_eq (μ := μ) _ ((op i).inter (op j))
      (((sol i).space ht).mono inter_subset_left)
      (((sol j).space ht).mono inter_subset_right)
    filter_upwards [ae_restrict_mem ((op i).inter (op j)).measurableSet,
      ae_restrict_of_ae_restrict_of_subset inter_subset_left (slices i t ht),
      ae_restrict_of_ae_restrict_of_subset inter_subset_right (slices j t ht)]
      with x hx ei ej
    exact mul_left_cancel₀ (hp t ht x (sub i hx.1)) (ei.symm.trans ej)
  let u (t : ℝ) (x : M) := if h : x ∈ D then v ⟨x,h⟩ t x else 0
  have eq (i : D) (t : ℝ) (ht : t ∈ I) : EqOn (u t) (v i t) (O i) := by
    intro x hx
    dsimp [u]
    rw [dite_eq_left (sub i hx)]
    exact agree _ i t ht ⟨mem _,hx⟩
  refine ⟨u,⟨?_,?_⟩,?_⟩
  · apply contMDiffOn_of_locally_contMDiffOn
    rintro ⟨t,x⟩ ⟨ht,hx⟩
    let i : D := ⟨x,hx⟩
    refine ⟨univ ×ˢ O i,isOpen_univ.prod (op i),⟨trivial,mem i⟩,?_⟩
    exact ((sol i).1.mono (fun p h => ⟨h.1.1,h.2.2⟩)).congr
      (fun p h => eq i p.1 h.1.1 h.2.2)
  · intro t ht x hx
    let i : D := ⟨x,hx⟩
    rw [hr t ht x hx (u t) (v i t) ((eq i t ht).eventuallyEq_of_mem ((op i).mem_nhds (mem i)))]
    exact ((sol i).2 t ht x (mem i)).congr (fun r hr' => eq i r hr' (mem i)) (eq i t ht (mem i))
  · intro t ht
    obtain ⟨T,hT,hcov⟩ := TopologicalSpace.isOpen_iUnion_countable O op
    have hsub : D ⊆ ⋃ i ∈ T, O i := by
      rw [hcov]
      exact fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,mem _⟩
    apply ae_restrict_of_ae_restrict_of_subset hsub
    apply (ae_eq_restrict_biUnion_iff O hT _ _).mpr
    intro i _
    filter_upwards [slices i t ht,ae_restrict_mem (op i).measurableSet] with x he hx
    exact he.trans (congrArg (ρ t x * ·) (eq i t ht hx).symm)

lemma laplacian_germ (G : RiemannianMetric M) {x : M}
    {f k : M → ℝ} (e : f =ᶠ[𝓝 x] k) : laplacian G f x = laplacian G k x := by
  have h : gradient G f =ᶠ[𝓝 x] gradient G k := by
    filter_upwards [eventually_eventually_nhds.mpr e] with y hy
    have h' : f =ᶠ[𝓝 y] k := hy
    refine congrArg (sharp G y) ?_
    funext z
    simp only [Geometry.d, h'.mfderiv_eq]
    rfl
  unfold laplacian divergence
  refine congrArg (traceMetric G x) ?_
  funext u v
  suffices koszul G (gradient G f) x u = koszul G (gradient G k) x u by
    unfold leviCivita
    rw [this]
  funext w
  have e₁ : (fun y => G.g y (gradient G f y) (extend x w y)) =ᶠ[𝓝 x]
      (fun y => G.g y (gradient G k y) (extend x w y)) :=
    h.mono fun y hy => by simp [hy]
  have e₂ : (fun y => G.g y (extend x u y) (gradient G f y)) =ᶠ[𝓝 x]
      (fun y => G.g y (extend x u y) (gradient G k y)) :=
    h.mono fun y hy => by simp [hy]
  simp only [koszul, Geometry.d, bracket, h.self_of_nhds, e₁.mfderiv_eq, e₂.mfderiv_eq,
    h.mlieBracket_vectorField_eq (EventuallyEq.rfl (f := extend x w)),
    EventuallyEq.rfl.mlieBracket_vectorField_eq h]
  rfl

variable {g : ℝ → RiemannianMetric M} {a b : ℝ}

lemma weight_time (hg : IsFlow g I) (b : ℝ) (x : M) :
    ContinuousOn (fun t => weight (g t) (g b) x) I := by
  let e := Pi.basisFun ℝ (Fin M.dim)
  have H : ContinuousOn (fun t => gram (g t) x e) I :=
    continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j =>
      fun t ht => (hg.2 t ht x (e i) (e j)).continuousWithinAt
  exact ((continuous_id.matrix_det.comp_continuousOn H).sqrt).div_const _

lemma weight_ne (V : ∀ t, Volume (g t)) (t b : ℝ) (x : M) :
    weight (g t) (g b) x ≠ 0 := by
  unfold weight
  rw [← (V t).metric, ← (V b).metric]
  exact (div_pos ((V t).density.positive _ _) ((V b).density.positive _ _)).ne'

lemma reflect_ae {p : ℝ → Prop} (h : ∀ᵐ r ∂volume.restrict (Ioc (-b) (-a)), p r) :
    ∀ᵐ t ∂volume.restrict (Ico a b), p (-t) := by
  have mp : MeasurePreserving Neg.neg (volume.restrict (Ico a b))
      (volume.restrict (Ioc (-b) (-a))) := by
    have eq : Neg.neg ⁻¹' Ioc (-b) (-a) = Ico a b := by ext; simp
    rw [← eq]
    exact (Measure.measurePreserving_neg _).restrict_preimage measurableSet_Ioc
  exact mp.quasiMeasurePreserving.tendsto_ae.eventually h

lemma reflect_solution (h : ClassicalOn (Ioc (-b) (-a)) O
    (fun r f x => laplacian (g (-r)) f x - scalar (g (-r)) x * f x) v) :
    ClassicalOn (Ico a b) O
      (fun t f x => -laplacian (g t) f x + scalar (g t) x * f x)
      (fun t => v (-t)) := by
  have hm : MapsTo Neg.neg (Ico a b) (Ioc (-b) (-a)) :=
    fun _ ht => ⟨neg_lt_neg ht.2,neg_le_neg ht.1⟩
  constructor
  · have hc : ContMDiff (𝓘(ℝ, ℝ).prod M.model) (𝓘(ℝ, ℝ).prod M.model) ∞
        (fun z : ℝ × M => (-z.1,z.2)) :=
      ((contDiff_id.neg : ContDiff ℝ ∞ (fun t : ℝ => -t)).contMDiff.comp
        contMDiff_fst).prodMk contMDiff_snd
    exact h.1.comp hc.contMDiffOn (fun _ hz => ⟨hm hz.1,hz.2⟩)
  · intro t ht x hx
    have H := (h.2 _ (hm ht) x hx).comp t (hasDerivAt_id' t).neg.hasDerivWithinAt hm
    simp only [Function.comp_def, neg_neg, mul_neg, mul_one, neg_add_rev, sub_eq_neg_add] at H
    exact H

lemma glue_forward [μ.IsOpenPosMeasure] (hw : ContinuousOn W (Icc a b))
    (hl : ∀ x ∈ D, ∃ O : Set M, IsOpen O ∧ x ∈ O ∧ O ⊆ D ∧
      ∃ v, ClassicalOn (Ioc a b) O (fun t => laplacian (g t)) v ∧
        ∀ᵐ t ∂volume.restrict (Ioc a b), ⇑(W t) =ᵐ[μ.restrict O] v t) :
    ∃ u, SmoothOnCylinder (Ioc a b) D u ∧
      (∀ t ∈ Ioc a b, ∀ x ∈ D, HasDerivWithinAt (fun r => u r x)
        (laplacian (g t) (u t) x) (Ioc a b) t) ∧
      ∀ t ∈ Ioc a b, ⇑(W t) =ᵐ[μ.restrict D] u t := by
  obtain ⟨u,hu,he⟩ := glue (ρ := fun _ _ => 1) (R := fun t => laplacian (g t))
    (Ioc_subset_closure_interior a b) (hw.mono Ioc_subset_Icc_self)
    (fun _ _ _ _ => one_ne_zero) (fun _ _ => continuousOn_const)
    (fun t _ _ _ _ _ e => laplacian_germ (g t) e) (by simpa using hl)
  exact ⟨u,hu.1,hu.2,by simpa using he⟩

lemma glue_backward [μ.IsOpenPosMeasure] (V : ∀ t, Volume (g t))
    (hg : IsFlow g (Icc a b)) (hw : ContinuousOn W (Icc a b))
    (hl : ∀ x ∈ D, ∃ O : Set M, IsOpen O ∧ x ∈ O ∧ O ⊆ D ∧
      ∃ v, ClassicalOn (Ioc (-b) (-a)) O
        (fun r f x => laplacian (g (-r)) f x - scalar (g (-r)) x * f x) v ∧
        ∀ᵐ r ∂volume.restrict (Ioc (-b) (-a)),
          ⇑(W (-r)) =ᵐ[μ.restrict O] fun y => weight (g (-r)) (g b) y * v r y) :
    ∃ u, SmoothOnCylinder (Ico a b) D u ∧
      (∀ t ∈ Ico a b, ∀ x ∈ D, HasDerivWithinAt (fun r => u r x)
        (-laplacian (g t) (u t) x + scalar (g t) x * u t x) (Ico a b) t) ∧
      ∀ t ∈ Ico a b, ⇑(W t) =ᵐ[μ.restrict D]
        fun y => weight (g t) (g b) y * u t y := by
  obtain ⟨u,hu,he⟩ := glue (ρ := fun t => weight (g t) (g b))
    (R := fun t f x => -laplacian (g t) f x + scalar (g t) x * f x)
    (Ico_subset_closure_interior b a) (hw.mono Ico_subset_Icc_self)
    (fun t _ x _ => weight_ne V t b x)
    (fun x _ => (weight_time hg b x).mono Ico_subset_Icc_self)
    (fun t _ x _ f k e => by rw [laplacian_germ (g t) e, e.eq_of_nhds]) (by
      intro x hx
      obtain ⟨O,op,mem,sub,v,hv,ev⟩ := hl x hx
      refine ⟨O,op,mem,sub,_,reflect_solution hv,?_⟩
      simpa only [neg_neg] using reflect_ae ev)
  exact ⟨u,hu.1,hu.2,he⟩

open Sobolev
variable {G : RiemannianMetric M} {o : M} {S : Set (X M)}

lemma chart_ae (V : Volume G) (ho : IsOpen O) (hs : O ⊆ (chart o).source)
    (hm : MapsTo (chart o) O S) {p : X M → Prop}
    (hp : ∀ᵐ y ∂volume.restrict S, p y) :
    ∀ᵐ x ∂V.measure.μ.restrict O, p (chart o x) := by
  have hc := (continuousOn_extChartAt (I := M.model) o).aemeasurable (μ := V.measure.μ)
    (isOpen_extChartAt_source o).measurableSet
  have h : ∀ᵐ y ∂Measure.map (chart o) (V.measure.μ.restrict (chart o).source), y ∈ S → p y := by
    rw [V.measure.formula]
    exact (withDensity_absolutelyContinuous _ _).ae_le
      (ae_restrict_of_ae (ae_imp_of_ae_restrict hp))
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hs (ae_of_ae_map hc h),
    ae_restrict_mem ho.measurableSet] with x hx hxO using hx (hm hxO)

lemma chart_slices (V : Volume G) (ho : IsOpen O) (hs : O ⊆ (chart o).source)
    (hm : MapsTo (chart o) O S) {u v : X M × ℝ → ℝ}
    (he : u =ᵐ[volume.restrict (S ×ˢ I)] v) :
    ∀ᵐ t ∂volume.restrict I, ∀ᵐ x ∂V.measure.μ.restrict O,
      u (chart o x,t) = v (chart o x,t) := by
  rw [Measure.volume_eq_prod (X M) ℝ] at he
  rw [← Measure.prod_restrict] at he
  have mp := Measure.measurePreserving_swap (μ := volume.restrict I)
    (ν := volume.restrict S)
  have h := Measure.ae_ae_of_ae_prod (mp.quasiMeasurePreserving.tendsto_ae.eventually he)
  exact h.mono fun t ht => chart_ae V ho hs hm (p := fun y => u (y,t) = v (y,t)) ht

lemma chart_smooth (hs : O ⊆ (chart o).source)
    (hm : MapsTo (chart o) O S) {v : X M × ℝ → ℝ}
    (hv : ContDiffOn ℝ ∞ v (S ×ˢ I)) :
    SmoothOnCylinder I O (fun t x => v (chart o x,t)) := by
  have hc : ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, X M) ∞
      (fun z : ℝ × M => chart o z.2) (I ×ˢ O) :=
    (contMDiffOn_extChartAt.mono (by simpa only [chart, extChartAt_source] using hs)).comp contMDiff_snd.contMDiffOn (fun _ h => h.2)
  exact hv.contMDiffOn.comp (hc.prodMk_space contMDiff_fst.contMDiffOn)
    (fun _ h => ⟨hm h.2,h.1⟩)

section Realization
open scoped ENNReal
variable {Y T : Type} [MeasurableSpace Y] [MeasurableSpace T] {ν : Measure Y}
  {τ : Measure T} {F : T → Lp ℝ 2 ν}

private lemma fast_ae {f : ℕ → Lp ℝ 2 ν} {l : Lp ℝ 2 ν}
    (h : ∀ n, dist (f n) l < (2⁻¹ : ℝ)^n) :
    ∀ᵐ x ∂ν, limsup (fun n => f n x) atTop = l x := by
  have hl : Tendsto f atTop (𝓝 l) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => (h n).le)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  obtain ⟨σ,hσ,hs⟩ := (tendstoInMeasure_of_tendsto_Lp hl).exists_seq_tendsto_ae
  let B (n : ℕ) := (2⁻¹ : ℝ≥0∞)^n
  have hb : ∑' n, (B n + B n) ≠ ⊤ := by
    rw [ENNReal.tsum_add]
    simp [B]
  have hd (N n : ℕ) (hn : N ≤ n) : edist (f n) l < B N := by
    rw [edist_dist]
    have h' := (h n).trans_le (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn)
    have H := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr h'
    simpa only [B, ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 2⁻¹),
      ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ) < 2), ENNReal.ofReal_ofNat] using H
  have hc := Lp.ae_tendsto_of_cauchy_eLpNorm (fun n => Lp.aestronglyMeasurable (f n))
    (by norm_num : (1 : ℝ≥0∞) ≤ 2) hb (by
      intro N n m hn hm
      rw [← Lp.edist_def]
      exact (edist_triangle_right _ _ l).trans_lt (ENNReal.add_lt_add (hd N n hn) (hd N m hm)))
  filter_upwards [hc,hs] with x hx hsx
  obtain ⟨r,hr⟩ := hx
  exact hr.limsup_eq.trans (tendsto_nhds_unique (hr.comp hσ.tendsto_atTop) hsx)

/-- A strongly measurable L²-valued family has jointly measurable representatives
on every slice. Choose simple approximants to summable accuracy separately at each time. -/
lemma joint (h : StronglyMeasurable F) :
    ∃ u : Y × T → ℝ, Measurable u ∧ ∀ t, (fun x => u (x,t)) =ᵐ[ν] ⇑(F t) := by
  classical
  let P (n k : ℕ) (t : T) := dist (h.approx k t) (F t) < (2⁻¹ : ℝ)^n
  have hex (n : ℕ) (t : T) : ∃ k, P n k t :=
    ((h.tendsto_approx t).eventually (Metric.ball_mem_nhds _ (by positivity :
      0 < (2⁻¹ : ℝ)^n))).exists
  let A (n : ℕ) (t : T) := h.approx (Nat.find (hex n t)) t
  have hm (n : ℕ) : Measurable (fun p : Y × T => A n p.2 p.1) := by
    have m (k : ℕ) : Measurable (fun p : Y × T => h.approx k p.2 p.1) :=
      ((h.approx k).comp Prod.snd measurable_snd).measurable_bind
        (fun a p => a p.1) fun a => (Lp.stronglyMeasurable a).measurable.comp measurable_fst
    have mp (k : ℕ) : MeasurableSet {p : Y × T | P n k p.2} :=
      (((h.approx k).stronglyMeasurable.dist h).measurableSet_lt
        stronglyMeasurable_const).preimage measurable_snd
    exact Measurable.find m mp (fun p => hex n p.2)
  refine ⟨_,Measurable.limsup hm,fun t => ?_⟩
  exact fast_ae (f := fun n => A n t) (l := F t) (fun n => Nat.find_spec (hex n t))

lemma spacetime [SFinite ν] [SFinite τ] (h : MemLp F 2 τ) :
    ∃ u : Y × T → ℝ, Measurable u ∧ MemLp u 2 (ν.prod τ) ∧
      ∀ᵐ t ∂τ, (fun x => u (x,t)) =ᵐ[ν] ⇑(F t) := by
  obtain ⟨u,hm,he⟩ := joint h.aestronglyMeasurable.stronglyMeasurable_mk
  have eq : ∀ᵐ t ∂τ, (fun x => u (x,t)) =ᵐ[ν] ⇑(F t) := by
    filter_upwards [h.aestronglyMeasurable.ae_eq_mk] with t ht
    simpa only [ht] using he t
  refine ⟨u,hm,?_,eq⟩
  rw [memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable,
    integrable_prod_iff' (hm.norm.pow_const 2).aestronglyMeasurable]
  constructor
  · filter_upwards [eq] with t ht
    exact (memLp_two_iff_integrable_sq_norm (hm.comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable).mp
        ((Lp.memLp (F t)).ae_eq ht.symm)
  · apply ((memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h).congr
    filter_upwards [eq] with t ht
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ht] with x hx
    simp only [hx,real_inner_self_eq_norm_sq,Real.norm_of_nonneg (sq_nonneg _)]

end Realization
section Spatial
open Specs.IndexGeometry.GEO12.WeakHeat
variable {n : ℕ} {Q : Cylinder n} {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {z : ℝ → H} {u : Scalar n}

abbrev SpaceLp (Q : Cylinder n) := Lp ℝ 2 (volume.restrict Q.space)

structure Represents (Q : Cylinder n) (z : ℝ → H) (L : H →L[ℝ] SpaceLp Q)
    (u : Scalar n) : Prop where
  mem : MemLp u 2 (volume.restrict Q.region)
  slices : ∀ᵐ t ∂volume.restrict (Ioc Q.a Q.b),
    (fun x => u (x,t)) =ᵐ[volume.restrict Q.space] ⇑(L (z t))

lemma Represents.energy {L : H →L[ℝ] SpaceLp Q} (h : Represents Q z L u) :
    Energy Q u := fun _ _ hs => h.mem.mono_measure (Measure.restrict_mono hs le_rfl)

lemma realize (hz : MemLp z 2 (volume.restrict (Ioc Q.a Q.b)))
    (L : H →L[ℝ] SpaceLp Q) : ∃ u, Measurable u ∧ Represents Q z L u := by
  obtain ⟨u,hm,hu,he⟩ := spacetime (L.comp_memLp' hz)
  rw [Measure.prod_restrict] at hu
  exact ⟨u,hm,hu,he⟩

lemma pair_continuous (L : H →L[ℝ] SpaceLp Q) {f : (Fin n → ℝ) → ℝ}
    (hf : MemLp f 2 (volume.restrict Q.space)) :
    Continuous (fun y => ∫ x in Q.space, L y x * f x) := by
  have eq (y : H) : (∫ x in Q.space, L y x * f x) = inner ℝ (hf.toLp f) (L y) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [Real.inner_apply,hx,mul_comm]
  simp_rw [eq]
  exact continuous_const.inner L.continuous

lemma slice_mem {φ : Scalar n} (h : MemLp φ 2 (volume.restrict Q.region)) :
    ∀ᵐ t ∂volume.restrict (Ioc Q.a Q.b),
      MemLp (fun x => φ (x,t)) 2 (volume.restrict Q.space) := by
  unfold Cylinder.region at h
  rw [Measure.volume_eq_prod (Fin n → ℝ) ℝ, ← Measure.prod_restrict] at h
  filter_upwards [h.aestronglyMeasurable.prodMk_right,
    ((memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h).prod_left_ae] with t ht hi
  exact (memLp_two_iff_integrable_sq_norm ht).mpr hi

/-- Slice integration by parts on a dense subspace suffices for arbitrary joint tests. -/
lemma spatial_ibp {C : Type} {lift : C → H} (hd : DenseRange lift)
    {L K : H →L[ℝ] SpaceLp Q} {w : Scalar n}
    (hu : Represents Q z L u) (hw : Represents Q z K w)
    (i : Fin n) (φ : Scalar n) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hibp : ∀ t ∈ Ioc Q.a Q.b, ∀ y : C,
      (∫ x in Q.space, L (lift y) x * dx i φ (x,t) + K (lift y) x * φ (x,t)) = 0) :
    (∫ p in Q.region, u p * dx i φ p + w p * φ p) = 0 := by
  have h₁ : MemLp φ 2 (volume.restrict Q.region) :=
    hφ.continuous.memLp_of_hasCompactSupport hc
  have h₂ : MemLp (dx i φ) 2 (volume.restrict Q.region) :=
    ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hc.fderiv_apply ℝ _)
  have hint := (hu.mem.integrable_mul h₂).add (hw.mem.integrable_mul h₁)
  unfold Cylinder.region at hint ⊢
  rw [Measure.volume_eq_prod (Fin n → ℝ) ℝ, ← Measure.prod_restrict] at hint ⊢
  refine (integral_prod_symm (fun p => u p * dx i φ p + w p * φ p) hint).trans ?_
  apply integral_eq_zero_of_ae
  filter_upwards [hu.slices,hw.slices,slice_mem h₁,slice_mem h₂,
    ae_restrict_mem measurableSet_Ioc] with t eu ew hp hq ht
  have all (y : H) : (∫ x in Q.space, L y x * dx i φ (x,t) + K y x * φ (x,t)) = 0 := by
    have c : Continuous (fun y => ∫ x in Q.space, L y x * dx i φ (x,t) + K y x * φ (x,t)) := by
      simp_rw [show ∀ y : H, (∫ x in Q.space, L y x * dx i φ (x,t) + K y x * φ (x,t)) =
        (∫ x in Q.space, L y x * dx i φ (x,t)) + ∫ x in Q.space, K y x * φ (x,t) from
        fun y => integral_add ((Lp.memLp (L y)).integrable_mul hq) ((Lp.memLp (K y)).integrable_mul hp)]
      exact (pair_continuous L hq).add (pair_continuous K hp)
    exact hd.induction_on y (isClosed_eq c continuous_const) (hibp t ht)
  refine Eq.trans (integral_congr_ae ?_) (all (z t))
  filter_upwards [eu,ew] with x ex ey
  simp only [ex,ey]

end Spatial

section Localization
open Specs.IndexGeometry.GEO12.WeakHeat Galerkin
variable {V : Volume G} {A : EnergySpace V D} {Q : Cylinder M.dim}

/-- Patch estimates on the energy unit ball give operators on the completion. -/
lemma extend_patch (A : EnergySpace V D) (inj : Function.Injective A.lift)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (T : core D →ₗ[ℝ] E) {C : ℝ} (hb : ∀ u, form V u u ≤ 1 → ‖T u‖ ≤ C) :
    ∃ L : A.E →L[ℝ] E, ∀ u, L (A.lift u) = T u := by
  refine ⟨T.extendOfNorm A.lift,LinearMap.extendOfNorm_eq A.dense ⟨C,?_⟩⟩
  intro u
  by_cases hu : u = 0
  · simp [hu]
  have h := norm_pos_iff.mpr ((map_ne_zero_iff _ inj).mpr hu)
  have eq (v) : form V v v = ‖A.lift v‖ ^ 2 := by rw [← A.metric,real_inner_self_eq_norm_sq]
  have he := hb (‖A.lift u‖⁻¹ • u) (by
    rw [eq,map_smul,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr h.le),
      inv_mul_cancel₀ h.ne',one_pow])
  rw [map_smul,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr h.le),inv_mul_le_iff₀ h] at he
  exact he.trans_eq (mul_comm _ _)

/-- Identification on the core persists under completion, since coordinate
null sets pull back to volume-null sets. -/
lemma chart_completion (ho : IsOpen O) (hd : O ⊆ D) (hs : O ⊆ (chart o).source)
    (hm : MapsTo (chart o) O Q.space) {L : A.E →L[ℝ] SpaceLp Q}
    (he : ∀ f : core D, (fun x => L (A.lift f) (chart o x)) =ᵐ[V.measure.μ.restrict O] f.val)
    (y : A.E) : ⇑(A.J y) =ᵐ[V.measure.μ.restrict O] fun x => L y (chart o x) := by
  obtain ⟨s,hs',hl⟩ := mem_closure_iff_seq_limit.mp (A.dense y)
  have eq (n : ℕ) : ⇑(A.J (s n)) =ᵐ[V.measure.μ.restrict O] fun x => L (s n) (chart o x) := by
    obtain ⟨f,hf⟩ := hs' n
    rw [← hf]
    exact EventuallyEq.trans (ae_restrict_of_ae_restrict_of_subset hd (A.incl_ae f)) (he f).symm
  obtain ⟨σ,hσ,hj⟩ := (tendstoInMeasure_of_tendsto_Lp
    ((A.J.continuous.tendsto y).comp hl)).exists_seq_tendsto_ae
  obtain ⟨τ,hτ,hk⟩ := (tendstoInMeasure_of_tendsto_Lp
    ((L.continuous.tendsto y).comp (hl.comp hσ.tendsto_atTop))).exists_seq_tendsto_ae
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hd hj,
    chart_ae V ho hs hm hk,ae_all_iff.mpr eq] with x hx hy e
  exact tendsto_nhds_unique (hx.comp hτ.tendsto_atTop)
    (hy.congr' (Eventually.of_forall fun n => (e (σ (τ n))).symm))

lemma trajectory_chart (ho : IsOpen O) (hd : O ⊆ D) (hs : O ⊆ (chart o).source)
    (hm : MapsTo (chart o) O Q.space) {L : A.E →L[ℝ] SpaceLp Q}
    (he : ∀ f : core D, (fun x => L (A.lift f) (chart o x)) =ᵐ[V.measure.μ.restrict O] f.val)
    {z : ℝ → A.E} {F : ℝ → A.E →L[ℝ] ℝ}
    {U : ℝ → Lp ℝ 2 (V.measure.μ.restrict D)}
    (h : Trajectory A.J Q.a Q.b z F U) :
    ∃ u, Measurable u ∧ Represents Q z L u ∧
      ∀ᵐ t ∂volume.restrict (Ioc Q.a Q.b), ⇑(U t) =ᵐ[V.measure.μ.restrict O]
        fun x => u (chart o x,t) := by
  obtain ⟨u,hm',hu⟩ := realize (h.state.mono_measure
    (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)) L
  refine ⟨u,hm',hu,?_⟩
  filter_upwards [hu.slices,ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self h.repr]
    with t ht et
  rw [et]
  exact (chart_completion (A := A) ho hd hs hm he (z t)).trans (chart_ae V ho hs hm ht.symm)

end Localization

section Gradients
open Specs.IndexGeometry.GEO12.WeakHeat
variable {n : ℕ} {Q : Cylinder n}

lemma core_ibp (i : Fin n) (φ : Scalar n) (hφ : ContDiff ℝ ∞ φ)
    (hs : tsupport φ ⊆ interior Q.region) (t : ℝ)
    {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    (∫ x in Q.space, f x * dx i φ (x,t) +
      fderiv ℝ f x (Pi.single i 1) * φ (x,t)) = 0 := by
  let v : Fin n → ℝ := Pi.single i 1
  let p := fun x : Fin n → ℝ => φ (x,t)
  have hp : ContDiff ℝ ∞ p := hφ.comp (contDiff_id.prodMk contDiff_const)
  have ed (x : Fin n → ℝ) : dx i φ (x,t) = fderiv ℝ p x v := by
    have h := ((hφ.differentiable (by simp) (x,t)).hasFDerivAt.comp x
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) x t)).fderiv
    change _ = fderiv ℝ (φ ∘ fun y => (y,t)) x v
    rw [h]
    rfl
  have i₁ : Integrable (fun x => fderiv ℝ f x v * p x) volume :=
    (((hf.continuous_fderiv (by simp)).clm_apply continuous_const).mul hp.continuous
      ).integrable_of_hasCompactSupport ((hc.fderiv_apply ℝ v).mul_right)
  have i₂ : Integrable (fun x => f x * fderiv ℝ p x v) volume :=
    (hf.continuous.mul ((hp.continuous_fderiv (by simp)).clm_apply continuous_const)
      ).integrable_of_hasCompactSupport hc.mul_right
  have ib := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable i₁ i₂
    ((hf.continuous.mul hp.continuous).integrable_of_hasCompactSupport hc.mul_right)
    (fun x _ => hf.differentiable (by simp) x) (fun x _ => hp.differentiable (by simp) x)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero _]
  · simp_rw [ed]
    rw [integral_add i₂ i₁,ib,neg_add_cancel]
  · intro x hx
    have hn : (x,t) ∉ tsupport φ := fun h => hx (show (x,t) ∈ Q.region from interior_subset (hs h)).1
    rw [dx, fderiv_of_notMem_tsupport ℝ hn, image_eq_zero_of_notMem_tsupport hn]
    simp

lemma gradient_identity {H C : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {z : ℝ → H} {L K : H →L[ℝ] SpaceLp Q} {u w : Scalar n}
    {lift : C → H} (hd : DenseRange lift)
    (hu : Represents Q z L u) (hw : Represents Q z K w) (i : Fin n)
    (he : ∀ y, ∃ f : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      ⇑(L (lift y)) =ᵐ[volume.restrict Q.space] f ∧
      ⇑(K (lift y)) =ᵐ[volume.restrict Q.space] fun x => fderiv ℝ f x (Pi.single i 1))
    (φ : Scalar n) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ interior Q.region) :
    (∫ p in Q.region, u p * dx i φ p + w p * φ p) = 0 := by
  apply spatial_ibp hd hu hw i φ hφ hc
  intro t _ y
  obtain ⟨f,hf,hfc,e₁,e₂⟩ := he y
  refine Eq.trans (integral_congr_ae ?_) (core_ibp i φ hφ hs t hf hfc)
  filter_upwards [e₁,e₂] with x h₁ h₂
  simp only [h₁,h₂]

end Gradients

section PatchMaps
open Specs.IndexGeometry.GEO12.WeakHeat
open ExpandedFA.Distributions ExpandedFA.Sobolev TopologicalSpace
variable {V : Volume G} {q : M} (P : Patch M) (d : Domain D q)
  (A : EnergySpace V D) (Q : Cylinder M.dim)

def localTest : core D →ₗ[ℝ] Tests ℝ (⊤ : Opens (X M)) where
  toFun := P.test d
  map_add' f k := by
    ext y
    change Dirichlet.localize P.o (P.piece (f+k)).val y =
      Dirichlet.localize P.o (P.piece f).val y + Dirichlet.localize P.o (P.piece k).val y
    by_cases hy : y ∈ (chart P.o).target <;>
      simp only [Dirichlet.localize,indicator,hy,↓reduceIte] <;> simp [Patch.piece,mul_add]
  map_smul' c f := by
    ext y
    change Dirichlet.localize P.o (P.piece (c • f)).val y =
      c * Dirichlet.localize P.o (P.piece f).val y
    by_cases hy : y ∈ (chart P.o).target <;>
      simp only [Dirichlet.localize,indicator,hy,↓reduceIte] <;> simp [Patch.piece,mul_left_comm]

def testLp : Tests ℝ (⊤ : Opens (X M)) →ₗ[ℝ] SpaceLp Q where
  toFun f := (f.continuous.memLp_of_hasCompactSupport f.hasCompactSupport).toLp f
  map_add' f k := by
    apply Lp.ext
    refine EventuallyEq.trans (MemLp.coeFn_toLp _) ?_
    refine EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm
    exact EventuallyEq.symm ((MemLp.coeFn_toLp _).add (MemLp.coeFn_toLp _))
  map_smul' c f := by
    apply Lp.ext
    refine EventuallyEq.trans (MemLp.coeFn_toLp _) ?_
    refine EventuallyEq.trans ?_ (Lp.coeFn_smul _ _).symm
    filter_upwards [MemLp.coeFn_toLp (f.continuous.memLp_of_hasCompactSupport
      (μ := volume.restrict Q.space) (p := 2) f.hasCompactSupport)] with x hx
    exact congrArg (c • ·) hx.symm

lemma testLp_ae (f : Tests ℝ (⊤ : Opens (X M))) :
    ⇑(testLp Q f) =ᵐ[volume.restrict Q.space] ⇑f :=
  MemLp.coeFn_toLp (f.continuous.memLp_of_hasCompactSupport f.hasCompactSupport)

lemma testLp_bound (f : Tests ℝ (⊤ : Opens (X M))) :
    ‖testLp Q f‖ ≤ ‖testToDomainLp (p := 2) f‖ := by
  change ‖MemLp.toLp (⇑f) (f.continuous.memLp_of_hasCompactSupport (p := 2) (μ := volume.restrict Q.space) f.hasCompactSupport)‖ ≤ _
  unfold testToDomainLp
  rw [Lp.norm_toLp,Lp.norm_toLp,Opens.coe_top,Measure.restrict_univ]
  exact ENNReal.toReal_mono (f.continuous.memLp_of_hasCompactSupport
    f.hasCompactSupport).eLpNorm_ne_top (eLpNorm_mono_measure _ Measure.restrict_le_self)

include d in
lemma patch_operators :
    ∃ L : A.E →L[ℝ] SpaceLp Q, ∃ K : Fin M.dim → A.E →L[ℝ] SpaceLp Q,
      (∀ f, ⇑(L (A.lift f)) =ᵐ[volume.restrict Q.space] ⇑(P.test d f)) ∧
      ∀ i f, ⇑(K i (A.lift f)) =ᵐ[volume.restrict Q.space]
        fun x => fderiv ℝ (P.test d f) x (Pi.single i 1) := by
  obtain ⟨C,_,hc⟩ := P.test_estimate V d (P.test d) P.loc_support (fun x => P.χ x ^ 2)
    ((KernelDuality.cont P.smooth).continuousOn.pow 2) (by
      intro u x hx
      rw [P.test_val d u (P.sub hx),mul_pow]
      exact mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (Dirichlet.metric_nonneg G x _)) (sq_nonneg _))
  obtain ⟨L,hl⟩ := extend_patch A (A.lift_injective d)
    ((testLp Q).comp (localTest P d)) (C := C)
    (fun f hf => (testLp_bound Q (P.test d f)).trans (hc f hf))
  have grad (i : Fin M.dim) : ∃ K : A.E →L[ℝ] SpaceLp Q,
      ∀ f, ⇑(K (A.lift f)) =ᵐ[volume.restrict Q.space]
        fun x => fderiv ℝ (P.test d f) x (Pi.single i 1) := by
    obtain ⟨B,_,hb⟩ := P.derivative_estimate V d i
    obtain ⟨K,hk⟩ := extend_patch A (A.lift_injective d)
      ((testLp Q).comp ((testPartialCLM [i]).toLinearMap.comp (localTest P d))) (C := B)
      (fun f hf => (testLp_bound Q (testPartialCLM [i] (P.test d f))).trans (hb f hf))
    refine ⟨K,fun f => ?_⟩
    rw [hk]
    have eq : ⇑(testPartialCLM [i] (P.test d f)) =
        fun x => fderiv ℝ (P.test d f) x (Pi.single i 1) :=
      funext fun x => by simpa only [coordinateVector] using testPartial_single_apply i (P.test d f) x
    rw [← eq]
    exact testLp_ae Q (testPartialCLM [i] (P.test d f))
  choose K hK using grad
  refine ⟨L,K,fun f => ?_,hK⟩
  rw [hl]
  exact testLp_ae Q (P.test d f)

open Galerkin

include d in
/-- The fixed-volume pivot, localized on a patch where the cutoff is one.
This applies to the forward trajectory and to the reflected dual trajectory.
In the latter case the represented function still includes the volume ratio. -/
lemma patch_energy (ho : IsOpen O) (hd : O ⊆ D) (hs : O ⊆ (chart P.o).source)
    (hm : MapsTo (chart P.o) O Q.space) (hχ : ∀ x ∈ O, P.χ x = 1)
    {z : ℝ → A.E} {F : ℝ → A.E →L[ℝ] ℝ}
    {U : ℝ → Lp ℝ 2 (V.measure.μ.restrict D)}
    (h : Trajectory A.J Q.a Q.b z F U) :
    ∃ u : Scalar M.dim, ∃ w : Fin M.dim → Scalar M.dim,
      Measurable u ∧ (∀ i, Measurable (w i)) ∧
      MemLp u 2 (volume.restrict Q.region) ∧
      (∀ i, MemLp (w i) 2 (volume.restrict Q.region)) ∧
      (∀ᵐ t ∂volume.restrict (Ioc Q.a Q.b), ⇑(U t) =ᵐ[V.measure.μ.restrict O]
        fun x => u (chart P.o x,t)) ∧
      ∀ φ : Scalar M.dim, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ interior Q.region → ∀ i,
        (∫ p in Q.region, u p * dx i φ p + w i p * φ p) = 0 := by
  obtain ⟨L,K,hl,hk⟩ := patch_operators P d A Q
  have eq (f : core D) : (fun x => L (A.lift f) (chart P.o x)) =ᵐ[V.measure.μ.restrict O] f.val := by
    filter_upwards [chart_ae V ho hs hm (hl f),ae_restrict_mem ho.measurableSet] with x hx hxO
    exact hx.trans ((P.test_val d f (hs hxO)).trans (by rw [hχ x hxO,one_mul]))
  obtain ⟨u,mu,hu,eu⟩ := trajectory_chart (A := A) (L := L) ho hd hs hm eq h
  choose w mw hw using fun i => realize (h.state.mono_measure
    (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)) (K i)
  refine ⟨u,w,mu,mw,hu.mem,fun i => (hw i).mem,eu,?_⟩
  intro φ hφ hc ht i
  exact gradient_identity A.dense hu (hw i) i
    (fun f => ⟨P.test d f,(P.test d f).contDiff,(P.test d f).hasCompactSupport,hl f,hk i f⟩)
    φ hφ hc ht

end PatchMaps

lemma patch_at {q x : M} (d : Domain D q) (hx : x ∈ D) :
    ∃ P : Patch M, P.o = x ∧ tsupport P.χ ⊆ D ∧ ∃ S : Set (X M), IsOpen S ∧ IsCompact (closure S) ∧
      chart P.o x ∈ S ∧ closure S ⊆ (chart P.o).target ∧
      (∀ y ∈ closure S, (chart P.o).symm y ∈ D ∧ P.χ ((chart P.o).symm y) = 1) ∧
      ∃ O : Set M, IsOpen O ∧ x ∈ O ∧ O ⊆ D ∧ O ⊆ (chart P.o).source ∧
        MapsTo (chart P.o) O S ∧ MapsTo (chart P.o).symm S O ∧ ∀ z ∈ O, P.χ z = 1 := by
  obtain ⟨χ,_,hχ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := M.model) x).mem_iff.mp
    (d.opened.mem_nhds hx)
  let P : Patch M := ⟨x,χ,χ.contMDiff.contMDiffOn,χ.hasCompactSupport,
    χ.tsupport_subset_extChartAt_source⟩
  let e := chart x
  have hx' : x ∈ e.source := mem_extChartAt_source x
  have hy := e.map_source hx'
  have ht := (chart_target_open d.ambient x).mem_nhds hy
  have hi : ContinuousAt e.symm (e x) :=
    (continuousOn_extChartAt_symm x).continuousAt ht
  have hn : {z | z ∈ D ∧ χ z = 1} ∈ 𝓝 (e.symm (e x)) := by
    rw [e.left_inv hx']
    exact inter_mem (d.opened.mem_nhds hx) χ.eventuallyEq_one
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem ht (hi hn))
  let S := Metric.ball (e x) (r/2)
  have hcl : closure S ⊆ Metric.closedBall (e x) (r/2) :=
    closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall
  have hs := hcl.trans ((Metric.closedBall_subset_ball (half_lt_self hr)).trans hsub)
  have hmem : e x ∈ S := Metric.mem_ball_self (half_pos hr)
  let O := e.source ∩ e ⁻¹' S
  have hop : IsOpen O := (continuousOn_extChartAt (I := M.model) x).isOpen_inter_preimage
    (isOpen_extChartAt_source x) Metric.isOpen_ball
  have val (z : M) (hz : z ∈ O) : z ∈ D ∧ χ z = 1 := by
    have H : e.symm (e z) ∈ D ∧ χ (e.symm (e z)) = 1 := (hs (subset_closure hz.2)).2
    rwa [e.left_inv hz.1] at H
  refine ⟨P,rfl,hχ,S,Metric.isOpen_ball,
    (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hcl,hmem,
    fun _ hy' => (hs hy').1,fun _ hy' => (hs hy').2,
    O,hop,⟨hx',hmem⟩,fun z hz => (val z hz).1,inter_subset_left,
    fun _ hz => hz.2,?_,fun z hz => (val z hz).2⟩
  intro y hy
  have ht' := (hs (subset_closure hy)).1
  exact ⟨e.map_target ht',show e (e.symm y) ∈ S by rwa [e.right_inv ht']⟩

section Moving
open Galerkin
variable {V : Volume G} {q : M} {A : EnergySpace V D} {z : ℝ → A.E}
  {U : ℝ → Lp ℝ 2 (V.measure.μ.restrict D)}
  {B : ℝ → A.E →L[ℝ] A.E →L[ℝ] ℝ} {ψ δ : ℝ → core D}

structure Moving (A : EnergySpace V D) (a b : ℝ) (ψ δ : ℝ → core D) : Prop where
  left : ψ a = 0
  right : ψ b = 0
  cont : ContinuousOn (fun t => A.lift (ψ t)) (Icc a b)
  speed : ContinuousOn (fun t => A.J (A.lift (δ t))) (Icc a b)
  deriv : ∀ t ∈ Ioo a b, HasDerivAt (fun r => A.J (A.lift (ψ r))) (A.J (A.lift (δ t))) t

lemma Moving.identity {F : ℝ → A.E →L[ℝ] ℝ}
    (m : Moving A a b ψ δ) (hs : Dirichlet.Expansion A.J 1) (hab : a ≤ b)
    (h : Trajectory A.J a b z F U) (p : ℝ → M → ℝ)
    (e : ∀ t ∈ Icc a b, F t (A.lift (ψ t)) = -testValue V (p t) (A.J (z t))) :
    (∫ t in Ioc a b, testValue V (δ t).val (U t) + testValue V (p t) (U t)) = 0 := by
  have he := h.moving_test hs hab m.cont m.speed m.deriv
  rw [m.left,m.right,map_zero,map_zero,inner_zero_right,inner_zero_right,zero_sub,
    intervalIntegral.integral_of_le hab,eq_neg_iff_add_eq_zero,zero_add] at he
  apply neg_eq_zero.mp
  rw [← integral_neg]
  refine (integral_congr_ae ?_).trans he
  filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self h.repr,
    ae_restrict_mem measurableSet_Ioc] with t ht ht'
  rw [ht,e t (Ioc_subset_Icc_self ht'),testValue_lift,neg_add_rev,sub_eq_add_neg]

lemma Moving.heat (m : Moving A a b ψ δ) (hs : Dirichlet.Expansion A.J 1)
    (hab : a ≤ b) (d : Domain D q) (vol : ∀ t, Volume (g t))
    (he : ∀ t ∈ Icc a b, ∀ u v, B t (A.lift u) (A.lift v) = forward (g t) V u v)
    (h : Trajectory A.J a b z (fun t => B t (z t)) U) :
    (∫ t in Ioc a b, testValue V (δ t).val (U t) +
      testValue V (transposedLap (vol t) V (ψ t)) (U t)) = 0 :=
  m.identity hs hab h _ fun t ht => test_transpose (vol t) d (he t ht) (ψ t) (z t)

/-- With time already reflected, the dual trajectory has the flipped form. -/
lemma Moving.dual (m : Moving A a b ψ δ) (hs : Dirichlet.Expansion A.J 1)
    (hab : a ≤ b) (d : Domain D q)
    (he : ∀ t ∈ Icc a b, ∀ u v, B t (A.lift u) (A.lift v) = forward (g t) V u v)
    (h : Trajectory A.J a b z (fun t => (B t).flip (z t)) U) :
    (∫ t in Ioc a b, testValue V (δ t).val (U t) +
      testValue V (laplacian (g t) (ψ t).val) (U t)) = 0 :=
  m.identity hs hab h _ fun t ht => test_laplacian d (he t ht) (ψ t) (z t)

end Moving

namespace Regularity
open Specs.IndexGeometry.GEO12.WeakHeat IndexGeometry.GEO12.Support.WeakHeat
variable {n : ℕ} {Q : Cylinder n} {P : Operator n} {lam : ℝ}
  {u v f w y : Scalar n} {K : Set (Point n)} {e : Point n}

lemma partial_unique (hk : IsCompact K) (hu : HasPartial K e u w)
    (hv : HasPartial K e v y) (he : u =ᵐ[volume.restrict K] v) :
    w =ᵐ[volume.restrict (interior K)] y := by
  let : IsFiniteMeasure (volume.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hk.measure_lt_top⟩
  have hi := (hu.der.integrable (by norm_num)).sub (hv.der.integrable (by norm_num))
  have hzero : ∀ᵐ x ∂volume.restrict K, x ∈ interior K → (w - y) x = 0 := by
    apply isOpen_interior.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hi.locallyIntegrable.locallyIntegrableOn _)
    intro φ hc hp hs
    have hφ := compact_mem (p := 2) hk hc.continuous.continuousOn
    simp only [smul_eq_mul,Pi.sub_apply,mul_sub]
    erw [integral_sub (hφ.integrable_mul hu.der) (hφ.integrable_mul hv.der),
      hu.weak φ hc hp hs,hv.weak φ hc hp hs,sub_eq_zero]
    congr 1
    apply integral_congr_ae
    filter_upwards [he] with x hx using congrArg (directional e φ x * ·) hx
  filter_upwards [ae_restrict_of_ae_restrict_of_subset interior_subset hzero,
    ae_restrict_mem isOpen_interior.measurableSet] with x hx hm
  exact sub_eq_zero.mp (hx hm)

lemma smooth_der (hv : ContDiffOn ℝ ∞ v Q.region) (e : Point n) :
    ContDiffOn ℝ ∞ (coeffDer Q e v) Q.region := by
  have hd : UniqueDiffOn ℝ Q.region := Q.isOpen.uniqueDiffOn.prod (uniqueDiffOn_Ioc _ _)
  have hf : ContDiffOn ℝ ∞ (fderivWithin ℝ v Q.region) Q.region :=
    hv.fderivWithin hd (by simp)
  exact hf.clm_apply contDiffOn_const

def rhs (Q : Cylinder n) (P : Operator n) (f v : Scalar n) :=
  timeRhs Q P f v (fun i => coeffDer Q (axis i) v)
    (fun i j => coeffDer Q (axis i) (coeffDer Q (axis j) v))

lemma rhs_cont (hp : Parabolic Q P lam) (hf : ContDiffOn ℝ ∞ f Q.region)
    (hv : ContDiffOn ℝ ∞ v Q.region) : ContinuousOn (rhs Q P f v) Q.region := by
  have hd (i : Fin n) := smooth_der hv (axis i)
  unfold rhs timeRhs
  simp only [heatLaw]
  refine ContinuousOn.add (continuousOn_finsetSum _ fun i _ =>
    continuousOn_finsetSum _ fun j _ => ?_) ?_
  · exact ((hp.2.1 i j).continuousOn.mul (smooth_der (hd j) _).continuousOn).add
      ((smooth_der (hp.2.1 i j) _).continuousOn.mul (hd j).continuousOn)
  · exact ((continuousOn_finsetSum _ fun i _ =>
      (hp.2.2.1 i).continuousOn.mul (hd i).continuousOn).add
        (hp.2.2.2.1.continuousOn.mul hv.continuousOn)).add hf.continuousOn

lemma equation_on (hp : Parabolic Q P lam) (hu : Weak Q P f u)
    (hv : ContDiffOn ℝ ∞ v Q.region) (he : u =ᵐ[volume.restrict Q.region] v)
    {x : Point n} (hx : x ∈ interior Q.region) :
    coeffDer Q (0,1) v x = rhs Q P f v x := by
  obtain ⟨g,hg,hgrad,hsol⟩ := weak_laws hp hu
  obtain ⟨L,hl,hxl,hlq⟩ := exists_compact_subset isOpen_interior hx
  obtain ⟨K,hk,hxk,hkl⟩ := exists_compact_subset isOpen_interior hxl
  have hl' := hlq.trans interior_subset
  have hk' := hkl.trans (interior_subset.trans hl')
  have eg (i : Fin n) : g i =ᵐ[volume.restrict K] coeffDer Q (axis i) v :=
    ae_restrict_of_ae_restrict_of_subset hkl (partial_unique hl
      (gradient_partial hl hl' hu.2.1 hg i (hgrad i)) (smooth_partial hl hl' hv)
      (ae_restrict_of_ae_restrict_of_subset hl' he))
  have hG (i j : Fin n) : HasPartial K (axis i) (g j)
      (coeffDer Q (axis i) (coeffDer Q (axis j) v)) := by
    have H := smooth_partial (a := axis i) hk hk' (smooth_der hv (axis j))
    refine ⟨hg j K hk hk',H.der,?_⟩
    intro φ hc hφ hs
    rw [H.weak φ hc hφ hs]
    congr 1
    apply integral_congr_ae
    filter_upwards [eg j] with z hz using congrArg (directional (axis i) φ z * ·) hz.symm
  have ek := ae_restrict_of_ae_restrict_of_subset hk' he
  have et := partial_unique hk (smooth_partial hk hk' hv)
    (heat_time hk hk' hp hu.1 hu.2.1 hg hsol hG) (EventuallyEq.symm ek)
  refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ isOpen_interior
    ((smooth_der hv (0,1)).continuousOn.mono (interior_subset.trans hk'))
    ((rhs_cont hp hu.1 hv).mono (interior_subset.trans hk')) hxk
  filter_upwards [et,ae_restrict_of_ae_restrict_of_subset interior_subset ek,
    ae_restrict_of_ae_restrict_of_subset interior_subset (ae_all_iff.mpr eg)] with z ht ez egs
  rw [ht]
  simp only [rhs,timeRhs,heatLaw,ez,egs]

lemma equation (hp : Parabolic Q P lam) (hu : Weak Q P f u)
    (hv : ContDiffOn ℝ ∞ v Q.region) (he : u =ᵐ[volume.restrict Q.region] v) :
    EqOn (coeffDer Q (0,1) v) (rhs Q P f v) Q.region :=
  Set.EqOn.of_subset_closure (s := interior Q.region) (fun _ hx => equation_on hp hu hv he hx)
    (smooth_der hv _).continuousOn (rhs_cont hp hu.1 hv) interior_subset (dense_interior Q)

lemma classical (hp : Parabolic Q P lam) (hu : Weak Q P f u) :
    ∃ v : Scalar n, ContDiffOn ℝ ∞ v Q.region ∧ u =ᵐ[volume.restrict Q.region] v ∧
      ∀ t ∈ Ioc Q.a Q.b, ∀ x ∈ Q.space, HasDerivWithinAt (fun r => v (x,r))
        (rhs Q P f v (x,t)) (Ioc Q.a Q.b) t := by
  obtain ⟨v,hv,he⟩ := IndexGeometry.GEO12.Support.WeakHeat.smoothRepresentative n Q P lam hp f u hu
  refine ⟨v,hv,he,?_⟩
  intro t ht x hx
  have hz : (x,t) ∈ Q.region := ⟨hx,ht⟩
  rw [← equation hp hu hv he hz]
  exact (((hv.differentiableOn (by simp) _ hz).hasFDerivWithinAt.comp t
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) x t).hasFDerivWithinAt
      (fun _ hr => ⟨hx,hr⟩))).hasDerivWithinAt

end Regularity

section CoreCurves
open KernelDuality
variable {V : Volume G} {q : M} {ψ δ : ℝ → core D}

private lemma norm_sq_limit {E : Type} [NormedAddCommGroup E] {l : Filter ℝ}
    [l.IsCountablyGenerated] {F : ℝ → E} {y : E} (d : Domain D q) (V : Volume G)
    {p : ℝ → M → ℝ} {C : ℝ}
    (hmeas : ∀ t, Continuous (p t))
    (hb : ∀ᶠ t in l, ∀ x ∈ D, ‖p t x‖ ≤ C)
    (hl : ∀ x ∈ D, Tendsto (fun t => p t x) l (𝓝 0))
    (he : ∀ t, ‖F t - y‖ ^ 2 = ∫ x in D, p t x ∂V.measure.μ) :
    Tendsto F l (𝓝 y) := by
  let := finite_domain V d
  have h : Tendsto (fun t => ∫ x in D, p t x ∂V.measure.μ) l (𝓝 (∫ _x in D, (0:ℝ) ∂V.measure.μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => C)
      (Eventually.of_forall fun t => (hmeas t).aestronglyMeasurable) ?_ (integrable_const _) ?_
    · exact hb.mono fun t ht => (ae_restrict_mem d.opened.measurableSet).mono (ht · ·)
    · exact (ae_restrict_mem d.opened.measurableSet).mono (hl · ·)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [← he,integral_zero, Real.sqrt_zero,Function.comp_def,Real.sqrt_sq (norm_nonneg _)]
    using h.sqrt

lemma form_lap (V : Volume G) (d : Domain D q) (u : core D) :
    form V u u = ∫ x in D, (u.val x - laplacian G u.val x) * u.val x ∂V.measure.μ := by
  have hi := green_integrable V u.property.1 u.property.1 u.property.2.1
  have hz : (∫ x in D, greenTerm G u.val u.val x ∂V.measure.μ) = 0 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (Function.support_subset_iff'.mp ((green_support G u.val u.val).trans u.property.2.2))]
    exact green_zero d.ambient V u.property.1 u.property.1 u.property.2.1
  have hm := mem_pivot V d ((core_cont u).sub (cont (lapSmooth G u.property.1)))
  have hj : IntegrableOn (fun x => (u.val x - laplacian G u.val x) * u.val x) D V.measure.μ :=
    hm.integrable_mul (core_mem V u)
  rw [← zero_add (∫ x in D, (u.val x - laplacian G u.val x) * u.val x ∂V.measure.μ),
    ← hz,← integral_add hi.integrableOn hj]
  unfold form
  apply integral_congr_ae
  filter_upwards with x
  rw [Dirichlet.gradient_pair]
  unfold greenTerm
  ring

lemma lift_cont (d : Domain D q) (A : EnergySpace V D)
    (hp : Joint univ (fun t => (ψ t).val)) :
    ContinuousOn (fun t => A.lift (ψ t)) (Icc a b) := by
  intro t ht
  let k (s : ℝ) := ψ s - ψ t
  have hk : Joint univ (fun s => (k s).val) := hp.sub (fixed (ψ t).property.1)
  have hG : SmoothMetrics (fun _ => G) univ := fun U ho X Y hx hy =>
    (G.smooth U ho X Y hx hy).comp contMDiffOn_snd (fun _ h => h.2)
  have hl := lapJoint convex_univ hG hk
  let p (s : ℝ) (x : M) := ((k s).val x - laplacian G (k s).val x) * (k s).val x
  have hc : Continuous (Function.uncurry p) := by
    apply continuousOn_univ.mp
    rw [← univ_prod_univ]
    exact (hk.sub hl).continuousOn.mul hk.continuousOn
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod d.compact).exists_bound_of_continuousOn
    (hc.continuousOn (s := Icc a b ×ˢ closure D))
  refine norm_sq_limit (F := fun s => A.lift (ψ s)) (y := A.lift (ψ t))
    (l := 𝓝[Icc a b] t) d V (p := p) (C := C)
    (fun s => hc.comp (continuous_const.prodMk continuous_id)) ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact fun x hx => hC (s,x) ⟨hs,subset_closure hx⟩
  · intro x _
    have cx : Continuous (fun s => p s x) := hc.comp (continuous_id.prodMk continuous_const)
    have h0 : p t x = 0 := by simp [p,k]
    exact h0 ▸ cx.continuousWithinAt.tendsto
  · intro s
    rw [← map_sub,A.lift_norm,form_lap V d]

lemma moving_of_joint (d : Domain D q) (A : EnergySpace V D)
    (hp : Joint univ (fun t => (ψ t).val))
    (hs : Joint univ (fun t => (δ t).val))
    (ha : ψ a = 0) (hb : ψ b = 0)
    (hd : ∀ t x, HasDerivAt (fun r => (ψ r).val x) ((δ t).val x) t) :
    Moving A a b ψ δ := by
  refine ⟨ha,hb,lift_cont d A hp,A.J.continuous.comp_continuousOn (lift_cont d A hs),?_⟩
  intro t ht
  let I := Icc a b
  have ht' : t ∈ I := Ioo_subset_Icc_self ht
  have hI : I ∈ 𝓝[≠] t := mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod d.compact).exists_bound_of_continuousOn
    (hs.continuousOn.mono (prod_mono (subset_univ I) (subset_univ (closure D))))
  let k (s : ℝ) : core D := (s-t)⁻¹ • (ψ s - ψ t) - δ t
  have ek (s : ℝ) (x : M) :
      (k s).val x = slope (fun r => (ψ r).val x) t s - (δ t).val x := by
    rw [slope_def_module]
    rfl
  rw [hasDerivAt_iff_tendsto_slope]
  refine norm_sq_limit d V (p := fun s x => ((k s).val x)^2) (C := (C+C)^2)
    (fun s => (core_cont _).pow 2) ?_ ?_ ?_
  · filter_upwards [hI,self_mem_nhdsWithin] with s hs' hne
    intro x hx
    have hc (r) (hr : r ∈ I) : ‖(δ r).val x‖ ≤ C := hC (r,x) ⟨hr,subset_closure hx⟩
    have hl : ‖slope (fun r => (ψ r).val x) t s‖ ≤ C := by
      rw [slope_def_field,norm_div,div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hne))]
      exact (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f' := fun r => (δ r).val x) (fun r _ => (hd r x).hasDerivWithinAt) hc ht' hs'
    rw [norm_pow,ek]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add hl (hc t ht'))) 2
  · intro x _
    simp_rw [ek]
    simpa using (((hd t x).tendsto_slope.sub_const ((δ t).val x)).pow 2)
  · intro s
    rw [slope_def_module,show (s-t)⁻¹ • (A.J (A.lift (ψ s)) - A.J (A.lift (ψ t))) -
        A.J (A.lift (δ t)) = A.J (A.lift (k s)) from by simp [k],
      ← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [A.incl_ae (k s)] with x hx
    rw [Real.inner_apply,hx,sq]

end CoreCurves

section Probes
open Specs.IndexGeometry.GEO12.WeakHeat KernelDuality
variable {q : M} {V : Volume G} {P : Patch M} {Q : Cylinder M.dim}
  {φ : Scalar M.dim}

def probe (V : Volume G) (P : Patch M) (φ : Scalar M.dim) (t : ℝ) (x : M) :=
  P.χ x * φ (chart P.o x,t) / Sobolev.rho V.density P.o x

lemma probe_joint (V : Volume G) (P : Patch M) (hc : ContDiff ℝ ∞ φ) :
    Joint univ (probe V P φ) := by
  let S := (chart P.o).source
  let U := (univ : Set ℝ) ×ˢ S
  have ho : IsOpen S := isOpen_extChartAt_source P.o
  have he : ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, X M) ∞
      (fun z : ℝ × M => chart P.o z.2) U :=
    (contMDiffOn_extChartAt.mono (show S ⊆ _ from by simp only [S,extChartAt_source,Subset.refl])).comp contMDiffOn_snd (fun _ h => h.2)
  have hρ : ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × M => Sobolev.rho V.density P.o z.2) U :=
    (Sobolev.Scale.rho_smooth V.density P.o).comp contMDiffOn_snd (fun _ h => h.2)
  have hm : SmoothOnCylinder univ S (probe V P φ) :=
    ((P.smooth.comp contMDiffOn_snd (fun _ _ => trivial)).mul
      (hc.contMDiff.comp_contMDiffOn (he.prodMk_space contMDiffOn_fst))).div₀ hρ
        (fun z hz => (Sobolev.Scale.rho_pos V.density P.o hz.2).ne')
  rintro ⟨t,x⟩ _
  by_cases hx : x ∈ S
  · exact (hm.contMDiffAt ((isOpen_univ.prod ho).mem_nhds ⟨trivial,hx⟩)).contMDiffWithinAt
  · apply ContMDiffAt.contMDiffWithinAt
    apply (contMDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    have hn : P.χ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (P.sub h))
    filter_upwards [(continuous_snd.tendsto (t,x)).eventually hn] with z hz
    simp only [probe,hz,Pi.zero_apply,zero_mul,zero_div]

def coreProbe (V : Volume G) (P : Patch M) (hd : tsupport P.χ ⊆ D)
    (φ : Scalar M.dim) (hc : ContDiff ℝ ∞ φ) (t : ℝ) : core D := by
  have h : tsupport (probe V P φ t) ⊆ tsupport P.χ := by
    apply closure_mono
    intro x hx he
    exact hx (by simp [probe,he])
  exact ⟨probe V P φ t,slice (probe_joint V P hc) (mem_univ _),
    P.compact.of_isClosed_subset isClosed_closure h,h.trans hd⟩

lemma probe_value (V : Volume G) (hχ : ∀ y ∈ Q.space, P.χ ((chart P.o).symm y) = 1)
    (hs : tsupport φ ⊆ interior Q.region) {x : M} (hx : x ∈ (chart P.o).source) (t : ℝ) :
    probe V P φ t x = φ (chart P.o x,t) / Sobolev.rho V.density P.o x := by
  by_cases h : (chart P.o x,t) ∈ tsupport φ
  · have he := hχ _ (show (chart P.o x,t) ∈ Q.region from interior_subset (hs h)).1
    rw [(chart P.o).left_inv hx] at he
    simp only [probe,he,one_mul]
  · simp only [probe,image_eq_zero_of_notMem_tsupport h,mul_zero]

lemma probe_moving (d : Domain D q) (A : EnergySpace V D) (hd : tsupport P.χ ⊆ D)
    (hc : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ interior Q.region) :
    Moving A Q.a Q.b (coreProbe V P hd φ hc)
      (coreProbe V P hd (dt φ) (Support.WeakHeat.directional_smooth hc (0,1))) := by
  have hz (t : ℝ) (ht : t ∉ Ioo Q.a Q.b) : coreProbe V P hd φ hc t = 0 := by
    apply Subtype.ext
    funext x
    have hn : (chart P.o x,t) ∉ tsupport φ := by
      intro h
      have H := hs h
      rw [Cylinder.region,interior_prod_eq,interior_Ioc] at H
      exact ht H.2
    change probe V P φ t x = 0
    simp only [probe,image_eq_zero_of_notMem_tsupport hn,mul_zero,zero_div]
  refine moving_of_joint d A (probe_joint V P hc)
    (probe_joint V P (Support.WeakHeat.directional_smooth hc (0,1)))
    (hz _ (by simp)) (hz _ (by simp)) ?_
  intro t x
  have h : HasDerivAt (fun r => φ (chart P.o x,r)) (dt φ (chart P.o x,t)) t :=
    (((hc.differentiable (by simp) (chart P.o x,t)).hasFDerivAt.comp t
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) (chart P.o x) t))).hasDerivAt
  exact (h.const_mul (P.χ x)).div_const _

end Probes

section TransportTests
open Specs.IndexGeometry.GEO12.WeakHeat
variable {P : Patch M} {Q : Cylinder M.dim} {φ : Scalar M.dim}

lemma probe_support (V : Volume G) (hm : MapsTo (chart P.o).symm Q.space O)
    (hs : tsupport φ ⊆ interior Q.region) (t : ℝ) :
    tsupport (probe V P φ t) ⊆ O := by
  intro x hx
  have hχ : x ∈ tsupport P.χ := by
    refine closure_mono (s := Function.support (probe V P φ t)) ?_ hx
    intro z hz he
    exact hz (by simp only [probe,he,zero_mul,zero_div])
  have he := P.sub hχ
  have hy : (chart P.o x,t) ∈ tsupport φ := by
    by_contra hn
    have hc := ((continuousOn_extChartAt (I := M.model) P.o).continuousAt
      ((isOpen_extChartAt_source P.o).mem_nhds he)).prodMk (continuousAt_const (y := t))
    have hz : probe V P φ t =ᶠ[𝓝 x] 0 := by
      filter_upwards [hc.tendsto.eventually (notMem_tsupport_iff_eventuallyEq.mp hn)] with z h
      exact show P.χ z * φ (chart P.o z,t) / _ = 0 by rw [show φ (chart P.o z,t) = 0 from h, mul_zero,zero_div]
    exact notMem_tsupport_iff_eventuallyEq.mpr hz hx
  have h := hm (show (chart P.o x,t) ∈ Q.region from interior_subset (hs hy)).1
  rwa [(chart P.o).left_inv he] at h

lemma lap_support (G : RiemannianMetric M) (k : M → ℝ) :
    Function.support (laplacian G k) ⊆ tsupport k := by
  apply Function.support_subset_iff'.mpr
  intro x hx
  rw [laplacian_germ G (notMem_tsupport_iff_eventuallyEq.mp hx)]
  have h0 (y : M) (v : Tangent M y) : Geometry.d (fun _ : M => (0:ℝ)) y v = 0 := by
    rw [Geometry.d,mfderiv_const]
    rfl
  have he : Geometry.gradient G (0 : M → ℝ) = 0 := by
    funext y
    change Geometry.gradient G (fun _ => 0) y = 0
    simp only [Geometry.gradient,sharp,h0,mul_zero,zero_smul,Finset.sum_const_zero]
  have hk (u v : Tangent M x) : koszul G 0 x u v = 0 := by
    have hz₁ : (fun y => G.g y ((0 : TangentField M) y) (Geometry.extend x v y)) =
        (fun _ => (0:ℝ)) := by funext y; simp
    have hz₂ : (fun y => G.g y (Geometry.extend x u y) ((0 : TangentField M) y)) =
        (fun _ => (0:ℝ)) := by funext y; simp
    unfold koszul
    dsimp only
    rw [hz₁,hz₂,h0,h0]
    have hz₃ (f : M → ℝ) : Geometry.d f x 0 = 0 := map_zero (mfderiv M.model 𝓘(ℝ, ℝ) f x)
    simp [bracket,VectorField.mlieBracket_zero_left,VectorField.mlieBracket_zero_right,hz₃]
  rw [laplacian,he]
  simp [divergence,traceMetric,leviCivita,sharp,hk]

open scoped ENNReal in
lemma testValue_chart {V : Volume G} (ho : IsOpen O) (hd : O ⊆ D)
    (he : O ⊆ (chart o).source) (hm : MapsTo (chart o) O S)
    (ht : S ⊆ (chart o).target) {p : M → ℝ} (hp : Continuous p)
    (hpo : Function.support p ⊆ O) {u : X M → ℝ} (hu : Measurable u)
    {U : Lp ℝ 2 (V.measure.μ.restrict D)} (hU : ⇑U =ᵐ[V.measure.μ.restrict O] u ∘ chart o) :
    testValue V p U = ∫ y in S,
      rho V.density o ((chart o).symm y) * (p ((chart o).symm y) * u y) := by
  let e := chart o
  let m := V.measure.μ
  let F (y : X M) := p (e.symm y) * u y
  have ec : MeasurableSet e.source := (isOpen_extChartAt_source o).measurableSet
  have et := Dirichlet.chart_meas o
  have hF : AEStronglyMeasurable F (Measure.map e (m.restrict e.source)) := by
    rw [V.measure.formula]
    exact (((hp.comp_continuousOn (continuousOn_extChartAt_symm o)).aestronglyMeasurable et).mul
      hu.aestronglyMeasurable).mono_ac (withDensity_absolutelyContinuous _ _)
  have hz (x : M) (hx : x ∉ O) : p x = 0 := Function.support_subset_iff'.mp hpo x hx
  have h1 : testValue V p U = ∫ x in e.source, F (e x) ∂m := by
    unfold testValue
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx =>
      mul_eq_zero_of_left (hz x (fun H => hx (hd H))) _),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := O) (fun x hx =>
      mul_eq_zero_of_left (hz x hx) _),
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero ec he (fun x hx => by
        simp only [F,e.left_inv hx.1,hz x hx.2,zero_mul])]
    apply integral_congr_ae
    filter_upwards [hU,ae_restrict_mem ho.measurableSet] with x hx hxo
    rw [hx]
    simp only [F,e.left_inv (he hxo),Function.comp_apply,e]
  have ha : AEMeasurable e (m.restrict e.source) := (continuousOn_extChartAt o).aemeasurable ec
  have hr : AEMeasurable (fun y => ENNReal.ofReal (rho V.density o (e.symm y)))
      (volume.restrict e.target) :=
    (ENNReal.continuous_ofReal.comp_continuousOn
      ((KernelInterior.rho_cont V o).comp (continuousOn_extChartAt_symm o) e.mapsTo_symm)).aemeasurable et
  refine h1.trans ((integral_map ha hF).symm.trans ?_)
  rw [V.measure.formula]
  refine (integral_withDensity_eq_integral_toReal_smul₀ hr
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) F).trans ?_
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero et ht]
  · apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae_restrict_of_subset ht (ae_restrict_mem et)] with y hy
    rw [ENNReal.toReal_ofReal (Sobolev.Scale.rho_pos V.density o (e.map_target hy)).le]
    rfl
  · rintro y ⟨hy,hny⟩
    have hn : e.symm y ∉ O := fun h => hny (by simpa only [e,e.right_inv hy] using hm h)
    simp only [F,hz _ hn,zero_mul,smul_zero]

end TransportTests

namespace AdjointOperator
open Specs.IndexGeometry.GEO12.WeakHeat IndexGeometry.GEO12.Support.WeakHeat
variable {n : ℕ} {Q : Cylinder n} {P : Operator n} {lam : ℝ} {u φ : Scalar n}

def flux (P : Operator n) (φ : Scalar n) (j : Fin n) (z : Point n) :=
  (∑ i, dx i φ z * P.A i j z) - φ z * P.B j z

def adj (P : Operator n) (φ : Scalar n) (z : Point n) :=
  (∑ j, dx j (flux P φ j) z) + φ z * P.c z

lemma flux_support (P : Operator n) (φ : Scalar n) (j : Fin n) :
    tsupport (flux P φ j) ⊆ tsupport φ := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro z hz
  by_contra hn
  have he (i) : dx i φ z = 0 := directional_zero (axis i) hn
  exact hz (by simp only [flux,he,image_eq_zero_of_notMem_tsupport hn,zero_mul,
    Finset.sum_const_zero,sub_zero])

lemma flux_smooth (hp : Parabolic Q P lam) (hc : ContDiff ℝ ∞ φ)
    (hs : tsupport φ ⊆ interior Q.region) (j : Fin n) :
    ContDiff ℝ ∞ (flux P φ j) := by
  refine (ContDiff.sum fun i _ => ?_).sub
    (test_product (a := axis j) hs hc (hp.2.2.1 j) (Subset.refl _)).1
  exact (test_product (a := axis j) ((directional_support (axis i)).trans hs)
    (directional_smooth hc (axis i)) (hp.2.1 i j) (Subset.refl _)).1

lemma adj_smooth (hp : Parabolic Q P lam) (hc : ContDiff ℝ ∞ φ)
    (hs : tsupport φ ⊆ interior Q.region) : ContDiff ℝ ∞ (adj P φ) :=
  (ContDiff.sum fun j _ => directional_smooth (flux_smooth hp hc hs j) (axis j)).add
    (test_product (a := (0,1)) hs hc hp.2.2.2.1 (Subset.refl _)).1

lemma adj_support (P : Operator n) (φ : Scalar n) :
    tsupport (adj P φ) ⊆ tsupport φ := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro z hz
  by_contra hn
  have he (j) : dx j (flux P φ j) z = 0 :=
    directional_zero (axis j) (fun h => hn (flux_support P φ j h))
  exact hz (by simp only [adj,he,image_eq_zero_of_notMem_tsupport hn,zero_mul,
    Finset.sum_const_zero,add_zero])

lemma adj_mem (hp : Parabolic Q P lam) (hc : ContDiff ℝ ∞ φ)
    (hk : HasCompactSupport φ) (hs : tsupport φ ⊆ interior Q.region) :
    MemLp (adj P φ) 2 (volume.restrict Q.region) :=
  (adj_smooth hp hc hs).continuous.memLp_of_hasCompactSupport
    (hk.of_isClosed_subset isClosed_closure (adj_support P φ))

lemma convert_weak (hp : Parabolic Q P lam) (hu : MemLp u 2 (volume.restrict Q.region))
    {w : Fin n → Scalar n} (hw : ∀ i, MemLp (w i) 2 (volume.restrict Q.region))
    (hgrad : ∀ ψ : Scalar n, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ interior Q.region → ∀ i, (∫ z in Q.region,
        u z * dx i ψ z + w i z * ψ z) = 0)
    (hb : ∀ ψ : Scalar n, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ interior Q.region → (∫ z in Q.region,
        dt ψ z * u z + adj P ψ z * u z) = 0) :
    Weak Q P 0 u := by
  refine ⟨contDiffOn_const,fun _ _ h => hu.mono_measure (Measure.restrict_mono h le_rfl),
    w,fun i _ _ h => (hw i).mono_measure (Measure.restrict_mono h le_rfl),?_⟩
  intro ψ hc hk hs
  refine ⟨hgrad ψ hc hk hs,?_⟩
  let F := flux P ψ
  let R := fun (j : Fin n) (z : Point n) => u z * dx j (F j) z + w j z * F j z
  have sc (j) : ContDiff ℝ ∞ (F j) := flux_smooth hp hc hs j
  have kc (j) : HasCompactSupport (F j) :=
    hk.of_isClosed_subset isClosed_closure (flux_support P ψ j)
  have ic (j) (_ : j ∈ Finset.univ) : IntegrableOn (R j) Q.region := by
    have md : MemLp (dx j (F j)) 2 (volume.restrict Q.region) :=
      (directional_smooth (sc j) (axis j)).continuous.memLp_of_hasCompactSupport
        ((kc j).fderiv_apply ℝ (axis j))
    exact (hu.integrable_mul md).add ((hw j).integrable_mul
      ((sc j).continuous.memLp_of_hasCompactSupport (p := 2) (kc j)))
  have ir : IntegrableOn (fun z => dt ψ z * u z + adj P ψ z * u z) Q.region := by
    have md : MemLp (dt ψ) 2 (volume.restrict Q.region) :=
      (directional_smooth hc (0,1)).continuous.memLp_of_hasCompactSupport
        (hk.fderiv_apply ℝ (0,1))
    exact (md.integrable_mul hu).add ((adj_mem hp hc hk hs).integrable_mul hu)
  have iz (j) : (∫ z in Q.region, R j z) = 0 :=
    hgrad (F j) (sc j) (kc j) ((flux_support P ψ j).trans hs) j
  have sub : (∫ z in Q.region, (dt ψ z * u z + adj P ψ z * u z) - ∑ j, R j z) = 0 := by
    rw [integral_sub ir (integrable_finsetSum _ ic),integral_finsetSum _ ic,hb ψ hc hk hs]
    simp only [iz,Finset.sum_const_zero,sub_zero]
  refine (integral_congr_ae ?_).trans sub
  filter_upwards with z
  have eq : (∑ i, ∑ j, P.A i j z * w j z * dx i ψ z) =
      ∑ j, w j z * (∑ i, dx i ψ z * P.A i j z) := by
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  rw [eq]
  simp only [R,F,adj,flux,Pi.zero_apply,add_zero,Finset.sum_add_distrib,mul_sub,
    Finset.sum_sub_distrib,← Finset.mul_sum]
  have hB : (∑ j, w j z * (ψ z * P.B j z)) = (∑ j, P.B j z * w j z) * ψ z := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hB]
  ring

end AdjointOperator

section LocalEquation
open Specs.IndexGeometry.GEO12.WeakHeat Galerkin KernelDuality AdjointOperator
variable {V : Volume G} {q : M} {A : EnergySpace V D} {z : ℝ → A.E}
  {F : ℝ → A.E →L[ℝ] ℝ} {U : ℝ → Lp ℝ 2 (V.measure.μ.restrict D)}
  {k : ℝ → RiemannianMetric M} {Q : Cylinder M.dim} {P : Patch M}

structure Window (D : Set M) (P : Patch M) (Q : Cylinder M.dim) (O : Set M) : Prop where
  cutoff : tsupport P.χ ⊆ D
  compact : IsCompact (closure Q.space)
  target : closure Q.space ⊆ (chart P.o).target
  one : ∀ y ∈ Q.space, P.χ ((chart P.o).symm y) = 1
  op : IsOpen O
  sub : O ⊆ D
  source : O ⊆ (chart P.o).source
  into : MapsTo (chart P.o) O Q.space
  back : MapsTo (chart P.o).symm Q.space O

lemma window_at (d : Domain D q) (hab : a < b) {x : M} (hx : x ∈ D) :
    ∃ (P : Patch M) (Q : Cylinder M.dim) (O : Set M), Q.a = a ∧ Q.b = b ∧
      x ∈ O ∧ Window D P Q O := by
  obtain ⟨P,_,hd,S,hs,hc,_,ht,hχ,O,ho,hxo,hD,he,hm,hb,_⟩ := patch_at d hx
  exact ⟨P,⟨S,hs,a,b,hab⟩,O,rfl,rfl,hxo,hd,hc,ht,
    fun y hy => (hχ y (subset_closure hy)).2,ho,hD,he,hm,hb⟩

def testLap (H : RiemannianMetric M) {B : RiemannianMetric M} (Z : Volume B)
    (V : Volume G) (u : core D) (x : M) :=
  ratio B G x * laplacian H (adjust Z V u).val x

lemma testLap_self (H : RiemannianMetric M) (V : Volume G) (u : core D) :
    testLap H V V u = laplacian H u.val := by
  have he : ratio G G = fun _ => 1 := funext fun x => div_self (metric_density_pos V x).ne'
  have ha : (adjust V V u).val = u.val := by funext x; simp [adjust,he]
  funext x
  rw [testLap,ha,he,one_mul]

lemma testLap_support (H : RiemannianMetric M) {B : RiemannianMetric M}
    (Z : Volume B) (V : Volume G) (u : core D) :
    Function.support (testLap H Z V u) ⊆ tsupport u.val :=
  (Function.support_mul_subset_right _ _).trans ((lap_support H (adjust Z V u).val).trans
    (closure_mono (Function.support_mul_subset_right _ _)))

def Tested (g : ℝ → RiemannianMetric M) (Z : ∀ t, Volume (k t))
    (V : Volume G) (D : Set M) (A : EnergySpace V D) (a b : ℝ)
    (U : ℝ → Lp ℝ 2 (V.measure.μ.restrict D)) :=
  ∀ ψ δ, Moving A a b ψ δ → (∫ t in Ioc a b, testValue V (δ t).val (U t) +
    testValue V (testLap (g t) (Z t) V (ψ t)) (U t)) = 0

def CoordinateAdjoint (g : ℝ → RiemannianMetric M) (Z : ∀ t, Volume (k t))
    (V : Volume G) (D : Set M) (P : Patch M) (Q : Cylinder M.dim) (L : Operator M.dim) :=
  ∀ φ : Scalar M.dim, ∀ hc : ContDiff ℝ ∞ φ, tsupport φ ⊆ interior Q.region →
    ∀ hd : tsupport P.χ ⊆ D, ∀ t ∈ Ioc Q.a Q.b, ∀ y ∈ Q.space,
      let x := (chart P.o).symm y
      rho V.density P.o x * testLap (g t) (Z t) V (coreProbe V P hd φ hc t) x =
        adj L φ (y,t)

lemma Window.pair (h : Window D P Q O) {p : M → ℝ} (hp : Continuous p)
    (hs : Function.support p ⊆ O) {u : X M → ℝ} (hu : Measurable u)
    {Y : Lp ℝ 2 (V.measure.μ.restrict D)} (he : ⇑Y =ᵐ[V.measure.μ.restrict O] u ∘ chart P.o)
    (w : X M → ℝ) (hw : ∀ y ∈ Q.space,
      rho V.density P.o ((chart P.o).symm y) * p ((chart P.o).symm y) = w y) :
    testValue V p Y = ∫ y in Q.space, w y * u y := by
  rw [testValue_chart h.op h.sub h.source h.into (subset_closure.trans h.target) hp hs hu he]
  apply setIntegral_congr_fun Q.isOpen.measurableSet
  intro y hy
  dsimp only
  rw [← mul_assoc,hw y hy]

lemma Window.test_equation (h : Window D P Q O) (d : Domain D q)
    {Z : ∀ t, Volume (k t)} (ht : Tested g Z V D A Q.a Q.b U)
    {L : Operator M.dim} {lam : ℝ} (hp : Parabolic Q L lam)
    (had : CoordinateAdjoint g Z V D P Q L)
    {u : Scalar M.dim} (hu : Measurable u) (hm : MemLp u 2 (volume.restrict Q.region))
    (he : ∀ᵐ t ∂volume.restrict (Ioc Q.a Q.b), ⇑(U t) =ᵐ[V.measure.μ.restrict O]
        fun x => u (chart P.o x,t))
    (φ : Scalar M.dim) (hc : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ)
    (hs : tsupport φ ⊆ interior Q.region) :
    (∫ z in Q.region, dt φ z * u z + adj L φ z * u z) = 0 := by
  have md : MemLp (dt φ) 2 (volume.restrict Q.region) :=
    (Support.WeakHeat.directional_smooth hc (0,1)).continuous.memLp_of_hasCompactSupport
      (hk.fderiv_apply ℝ (0,1))
  have hi := md.integrable_mul hm
  have hj := (adj_mem hp hc hk hs).integrable_mul hm
  unfold Cylinder.region at hi hj ⊢
  rw [Measure.volume_eq_prod (X M) ℝ,← Measure.prod_restrict] at hi hj ⊢
  refine (integral_prod_symm (fun z => dt φ z * u z + adj L φ z * u z)
    (hi.add hj)).trans ?_
  have em := probe_moving d A h.cutoff hc hs
  refine (integral_congr_ae ?_).trans (ht _ _ em)
  filter_upwards [he,hi.prod_left_ae,hj.prod_left_ae,ae_restrict_mem measurableSet_Ioc]
    with t et it jt hti
  have mu : Measurable (fun y => u (y,t)) := hu.comp (measurable_id.prodMk measurable_const)
  have ht' : tsupport (dt φ) ⊆ interior Q.region :=
    (Support.WeakHeat.directional_support (0,1)).trans hs
  let ψ := coreProbe V P h.cutoff φ hc t
  let δ := coreProbe V P h.cutoff (dt φ) (Support.WeakHeat.directional_smooth hc (0,1)) t
  have ed := h.pair (V := V) (core_cont δ)
    ((subset_tsupport _).trans (probe_support V h.back ht' t)) mu et (fun y => dt φ (y,t))
    (by
      intro y hy
      have hyt := h.target (subset_closure hy)
      change _ * probe V P (dt φ) t _ = _
      rw [probe_value V h.one ht' ((chart P.o).map_target hyt),
        (chart P.o).right_inv hyt,mul_div_cancel₀ _ (Sobolev.Scale.rho_pos V.density P.o
          ((chart P.o).map_target hyt)).ne'])
  have cp : Continuous (testLap (g t) (Z t) V ψ) :=
    (cont (ratio_smooth (Z t) V)).mul (cont (lapSmooth _ (adjust (Z t) V ψ).property.1))
  have ep := h.pair (V := V) cp ((testLap_support _ _ _ ψ).trans
    (probe_support V h.back hs t)) mu et (fun y => adj L φ (y,t)) (had φ hc hs h.cutoff t hti)
  exact (integral_add it jt).trans (congrArg₂ (· + ·) ed.symm ep.symm)

lemma Window.regular (h : Window D P Q O) (d : Domain D q)
    {Z : ∀ t, Volume (k t)} (ht : Tested g Z V D A Q.a Q.b U)
    (tr : Trajectory A.J Q.a Q.b z F U)
    {L : Operator M.dim} {lam : ℝ} (hp : Parabolic Q L lam)
    (had : CoordinateAdjoint g Z V D P Q L) :
    ∃ v : Scalar M.dim, ContDiffOn ℝ ∞ v Q.region ∧
      (∀ᵐ t ∂volume.restrict (Ioc Q.a Q.b), ⇑(U t) =ᵐ[V.measure.μ.restrict O]
        fun x => v (chart P.o x,t)) ∧
      ∀ t ∈ Ioc Q.a Q.b, ∀ x ∈ Q.space, HasDerivWithinAt (fun r => v (x,r))
        (Regularity.rhs Q L 0 v (x,t)) (Ioc Q.a Q.b) t := by
  obtain ⟨u,w,mu,_,hu,hw,he,hg⟩ := patch_energy P d A Q h.op h.sub h.source h.into
    (fun x hx => by simpa only [(chart P.o).left_inv (h.source hx)] using h.one _ (h.into hx)) tr
  have weak := convert_weak hp hu hw hg (h.test_equation d ht hp had mu hu he)
  obtain ⟨v,hv,ev,eq⟩ := Regularity.classical hp weak
  refine ⟨v,hv,?_,eq⟩
  filter_upwards [he,chart_slices V h.op h.source h.into ev] with t ht' et using
    EventuallyEq.trans ht' et

end LocalEquation

namespace Coordinates
open Specs.IndexGeometry.GEO12.WeakHeat IndexGeometry.GEO12.Support.WeakHeat
open KernelInterior Transport.Native
variable {Q : Cylinder M.dim} {P : Patch M} {k : ℝ → RiemannianMetric M}

def mat (o : M) (g : ℝ → RiemannianMetric M) (z : Point M.dim) : Sq M :=
  Matrix.of fun i j => Pointed.coefficient (g z.2) o i j z.1

def dens (o : M) (g : ℝ → RiemannianMetric M) (z : Point M.dim) :=
  Real.sqrt (mat o g z).det

def diffusion (o : M) (g : ℝ → RiemannianMetric M) (i j : Fin M.dim) (z : Point M.dim) :=
  (mat o g z)⁻¹ i j

def logD (Q : Cylinder M.dim) (o : M) (g : ℝ → RiemannianMetric M) (i : Fin M.dim) :=
  coeffDer Q (axis i) (Real.log ∘ dens o g)

def drift (Q : Cylinder M.dim) (o : M) (g k : ℝ → RiemannianMetric M)
    (i : Fin M.dim) (z : Point M.dim) :=
  ∑ j, diffusion o g i j z * logD Q o k j z

def extra (Q : Cylinder M.dim) (o : M) (g k : ℝ → RiemannianMetric M)
    (i : Fin M.dim) := drift Q o g g i - drift Q o g k i

/-- Operator on a density relative to a reference volume. For ordinary heat
the reference in this formula is the evolving volume itself. -/
def op (Q : Cylinder M.dim) (o : M) (g k : ℝ → RiemannianMetric M) : Operator M.dim where
  A := diffusion o g
  B i := drift Q o g k i - extra Q o g k i
  c z := - ∑ i, (coeffDer Q (axis i) (extra Q o g k i) z +
    logD Q o k i z * extra Q o g k i z)

lemma mat_pos (g : ℝ → RiemannianMetric M) {z : Point M.dim}
    (hz : z.1 ∈ (chart o).target) : (mat o g z).PosDef := chartPositive (g z.2) hz

lemma dens_eq (V : ∀ t, Volume (g t)) {z : Point M.dim}
    (hz : z.1 ∈ (chart o).target) :
    dens o g z = rho (V z.2).density o ((chart o).symm z.1) :=
  (rho_chart (V z.2) ((chart o).map_target hz)).symm

lemma mat_smooth (hg : SmoothMetrics g I) (hs : S ⊆ (chart o).target) (i j : Fin M.dim) :
    ContDiffOn ℝ ∞ (fun z => mat o g z i j) (S ×ˢ I) := by
  have hF : ContMDiffOn 𝓘(ℝ, Point M.dim) (𝓘(ℝ, ℝ).prod M.model) ∞
      (fun z => (z.2,(chart o).symm z.1)) (S ×ˢ I) :=
    contDiff_snd.contMDiff.contMDiffOn.prodMk ((contMDiffOn_extChartAt_symm (I := M.model) o).comp
      contDiff_fst.contMDiff.contMDiffOn (fun _ h => hs h.1))
  exact contMDiffOn_iff_contDiffOn.mp ((hg _ (isOpen_extChartAt_source o)
    (Geometry.extend o (basis o i)) (Geometry.extend o (basis o j))
    (extend_smooth _ _) (extend_smooth _ _)).comp hF
      (fun _ h => ⟨h.2,(chart o).map_target (hs h.1)⟩))

lemma det_smooth {n : ℕ} {T : Set (Point n)} {A : Point n → Matrix (Fin n) (Fin n) ℝ}
    (h : ∀ i j, ContDiffOn ℝ ∞ (fun z => A z i j) T) :
    ContDiffOn ℝ ∞ (fun z => (A z).det) T := by
  simp only [Matrix.det_apply,Units.smul_def,zsmul_eq_mul]
  exact ContDiffOn.sum fun _ _ => contDiffOn_const.mul (contDiffOn_prod fun _ _ => h _ _)

lemma diffusion_smooth (hg : SmoothMetrics g (Icc Q.a Q.b))
    (hs : Q.space ⊆ (chart o).target) (i j : Fin M.dim) :
    ContDiffOn ℝ ∞ (diffusion o g i j) Q.region := by
  have ha (i j) := mat_smooth (g := g) (I := Ioc Q.a Q.b)
    (fun U ho X Y hX hY => (hg U ho X Y hX hY).mono
      (prod_mono Ioc_subset_Icc_self (Subset.refl _))) hs i j
  unfold diffusion
  simp only [Matrix.inv_def,Matrix.smul_apply,smul_eq_mul,
    Ring.inverse_eq_inv,Matrix.adjugate_apply]
  refine ((det_smooth (A := mat o g) ha).inv (fun z hz =>
    (mat_pos (z := z) g (hs hz.1)).det_pos.ne')).mul ?_
  apply det_smooth
  intro a b
  simp only [Matrix.updateRow_apply]
  split <;> first | exact ha _ _ | exact contDiffOn_const

lemma dens_smooth (hg : SmoothMetrics g (Icc Q.a Q.b))
    (hs : Q.space ⊆ (chart o).target) :
    ContDiffOn ℝ ∞ (dens o g) Q.region := by
  have h := det_smooth (A := mat o g) (mat_smooth hg hs)
  exact (h.sqrt fun z hz => (mat_pos (z := z) g (hs hz.1)).det_pos.ne').mono
    (prod_mono (Subset.refl _) Ioc_subset_Icc_self)

lemma logD_smooth (hg : SmoothMetrics g (Icc Q.a Q.b))
    (hs : Q.space ⊆ (chart o).target) (i : Fin M.dim) :
    ContDiffOn ℝ ∞ (logD Q o g i) Q.region :=
  Regularity.smooth_der ((dens_smooth hg hs).log fun z hz =>
    (Real.sqrt_pos.mpr (mat_pos (z := z) g (hs hz.1)).det_pos).ne') _

lemma drift_smooth (hg : SmoothMetrics g (Icc Q.a Q.b)) (hk : SmoothMetrics k (Icc Q.a Q.b))
    (hs : Q.space ⊆ (chart o).target) (i : Fin M.dim) :
    ContDiffOn ℝ ∞ (drift Q o g k i) Q.region :=
  ContDiffOn.sum fun j _ => (diffusion_smooth hg hs i j).mul (logD_smooth hk hs j)

lemma parabolic (h : Window D P Q O) (hg : SmoothMetrics g (Icc Q.a Q.b))
    (hk : SmoothMetrics k (Icc Q.a Q.b)) :
    ∃ lam, Parabolic Q (op Q P.o g k) lam := by
  have hs := subset_closure.trans h.target
  have hm := mat_smooth hg h.target
  obtain ⟨lam,hl,_,hlam⟩ := uniform_inverse_elliptic (M := M) (h.compact.prod isCompact_Icc)
    (fun _ => mat P.o g) (mat P.o g) (fun z hz => mat_pos (z := z) g (h.target hz.1))
    (fun _ z hz => (mat_pos (z := z) g (h.target hz.1)).isHermitian)
    (fun i j => (hm i j).continuousOn)
    (fun _ _ _ hu => Eventually.of_forall fun _ _ _ => refl_mem_uniformity hu)
  have he (i) : ContDiffOn ℝ ∞ (extra Q P.o g k i) Q.region :=
    (drift_smooth hg hg hs i).sub (drift_smooth hg hk hs i)
  refine ⟨lam,hl,diffusion_smooth hg hs,fun i => (drift_smooth hg hk hs i).sub (he i),
    (ContDiffOn.sum fun i _ => (Regularity.smooth_der (he i) (axis i)).add
      ((logD_smooth hk hs i).mul (he i))).neg,?_⟩
  intro z hz ξ
  obtain ⟨_,ha⟩ := hlam.exists
  refine ((ha z ⟨subset_closure hz.1,Ioc_subset_Icc_self hz.2⟩).2 ξ).1.trans_eq ?_
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_right_comm _ _ _

end Coordinates

namespace Coordinates
open Specs.IndexGeometry.GEO12.WeakHeat IndexGeometry.GEO12.Support.WeakHeat
open KernelInterior
variable {Q : Cylinder M.dim} {P : Patch M} {k : ℝ → RiemannianMetric M}
  {n : ℕ} {R : Cylinder n} {v w : Scalar n} {z : Point n}

abbrev spatialD (R : Cylinder n) (i : Fin n) := coeffDer R (axis i)

lemma unique (R : Cylinder n) : UniqueDiffOn ℝ R.region :=
  R.isOpen.uniqueDiffOn.prod (uniqueDiffOn_Ioc _ _)

lemma slice_diff (hv : ContDiffOn ℝ ∞ v R.region) (hz : z ∈ R.region) :
    DifferentiableAt ℝ (fun y => v (y,z.2)) z.1 :=
  (((hv.comp (contDiffOn_id.prodMk contDiffOn_const)
    (show MapsTo (fun y => (y,z.2)) R.space R.region from fun _ hy => ⟨hy,hz.2⟩)
    ).contDiffAt (R.isOpen.mem_nhds hz.1))).differentiableAt (by simp)

lemma slice_rate (hv : ContDiffOn ℝ ∞ v R.region) (hz : z ∈ R.region) (i : Fin n) :
    fderiv ℝ (fun y => v (y,z.2)) z.1 (Pi.single i 1) = spatialD R i v z := by
  have he := ((hv.differentiableOn (by simp) z hz).hasFDerivWithinAt.comp
    z.1 (hasFDerivAt_prodMk_left (𝕜 := ℝ) z.1 z.2).hasFDerivWithinAt
    (show MapsTo (fun y => (y,z.2)) R.space R.region from fun _ hy => ⟨hy,hz.2⟩))
  exact DFunLike.congr_fun (he.hasFDerivAt (R.isOpen.mem_nhds hz.1)).fderiv (Pi.single i 1)

lemma der_mul (hv : ContDiffOn ℝ ∞ v R.region) (hw : ContDiffOn ℝ ∞ w R.region)
    (hz : z ∈ R.region) (i : Fin n) :
    spatialD R i (v*w) z = v z * spatialD R i w z + w z * spatialD R i v z := by
  unfold spatialD coeffDer
  rw [fderivWithin_mul (unique R z hz) (hv.differentiableOn (by simp) z hz)
    (hw.differentiableOn (by simp) z hz)]
  rfl

lemma der_div (hv : ContDiffOn ℝ ∞ v R.region) (hw : ContDiffOn ℝ ∞ w R.region)
    (hn : ∀ z ∈ R.region, w z ≠ 0) (hz : z ∈ R.region) (i : Fin n) :
    w z * spatialD R i (v/w) z = spatialD R i v z - v z * spatialD R i (Real.log ∘ w) z := by
  have eq : EqOn (w * (v/w)) v R.region := fun y hy => mul_div_cancel₀ _ (hn y hy)
  have h := der_mul hw (hv.div hw hn) hz i
  have ed : spatialD R i (w * (v/w)) z = spatialD R i v z :=
    DFunLike.congr_fun (fderivWithin_congr' eq hz (𝕜 := ℝ)) _
  have el : spatialD R i (Real.log ∘ w) z = (w z)⁻¹ * spatialD R i w z := by
    unfold spatialD coeffDer
    rw [Function.comp_def,fderivWithin.log (hw.differentiableOn (by simp) z hz)
      (hn z hz) (unique R z hz)]
    rfl
  rw [ed,Pi.div_apply] at h
  rw [el,h]
  ring

def flow (Q : Cylinder M.dim) (o : M) (g : ℝ → RiemannianMetric M) (v : Scalar M.dim)
    (i : Fin M.dim) (z : Point M.dim) := ∑ j, diffusion o g i j z * spatialD Q j v z

lemma flow_smooth (hg : SmoothMetrics g (Icc Q.a Q.b)) (hs : Q.space ⊆ (chart o).target)
    {v : Scalar M.dim} (hv : ContDiffOn ℝ ∞ v Q.region) (i : Fin M.dim) :
    ContDiffOn ℝ ∞ (flow Q o g v i) Q.region :=
  ContDiffOn.sum fun j _ => (diffusion_smooth hg hs i j).mul (Regularity.smooth_der hv _)

lemma lap_coord (h : Window D P Q O) (hg : SmoothMetrics g (Icc Q.a Q.b))
    {v : Scalar M.dim} (hv : ContDiffOn ℝ ∞ v Q.region)
    {z : Point M.dim} (hz : z ∈ Q.region) {f : M → ℝ} (hf : ScalarOn M univ f)
    (he : (f ∘ (chart P.o).symm) =ᶠ[𝓝 z.1] fun y => v (y,z.2)) :
    laplacian (g z.2) f ((chart P.o).symm z.1) =
      ∑ i, (spatialD Q i (flow Q P.o g v i) z + logD Q P.o g i z * flow Q P.o g v i z) := by
  let e := chart P.o
  let W (y : X M) (i : Fin M.dim) := flow Q P.o g v i (y,z.2)
  have hs := subset_closure.trans h.target
  have hw (i) := flow_smooth hg hs hv i
  have hd : DifferentiableAt ℝ W z.1 := differentiableAt_pi.mpr fun i => slice_diff (hw i) hz
  have H := scaled_lap (N := M) (F := e.symm) (x := z.1) rfl (g z.2) hf 1 zero_lt_one
    (fun y => mat P.o g (y,z.2)) W hd (by
      filter_upwards [Q.isOpen.mem_nhds hz.1,eventually_eventually_nhds.mpr he] with y hy hey
      have hyt := mem_interior_iff_mem_nhds.mpr
        (mem_of_superset (Q.isOpen.mem_nhds hy) hs)
      have he' : f ∘ e.symm =ᶠ[𝓝 y] fun r => v (r,z.2) := hey
      refine ⟨(contMDiffWithinAt_extChartAt_symm_target P.o (hs hy)).contMDiffAt
        (mem_interior_iff_mem_nhds.mp hyt),(mat_pos (z := (y,z.2)) g (hs hy)).det_pos,?_,?_⟩
      · rw [one_smul]
        ext i j
        rw [Matrix.of_apply]
        erw [inverse_frame hyt i,inverse_frame hyt j]
        rfl
      · intro i
        rw [he'.fderiv_eq]
        exact Finset.sum_congr rfl fun j _ => congrArg ((mat P.o g (y,z.2))⁻¹ i j * ·)
          (slice_rate hv (z := (y,z.2)) ⟨hy,hz.2⟩ j).symm)
  rw [one_mul] at H
  refine H.trans ?_
  rw [Finset.sum_add_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => slice_rate (hw i) hz i
  · let L := fderiv ℝ (fun y => Real.log (dens P.o g (y,z.2))) z.1
    have eq := congrArg L ((Pi.basisFun ℝ (Fin M.dim)).sum_repr (W z.1))
    simp only [Pi.basisFun_repr,Pi.basisFun_apply,map_sum,map_smul,smul_eq_mul] at eq
    refine eq.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
    have hl := (dens_smooth hg hs).log (fun p hp =>
      (Real.sqrt_pos.mpr (mat_pos (z := p) g (hs hp.1)).det_pos).ne')
    exact (congrArg (W z.1 i * ·) (slice_rate hl hz i)).trans (mul_comm _ _)


lemma symmetry {z : Point M.dim} (hz : z.1 ∈ (chart o).target) (i j : Fin M.dim) :
    diffusion o g i j z = diffusion o g j i z := by
  simpa [diffusion] using (mat_pos (z := z) g hz).inv.isHermitian.apply j i

lemma weighted (h : Window D P Q O) (hg : SmoothMetrics g (Icc Q.a Q.b))
    {v m : Scalar M.dim} (hv : ContDiffOn ℝ ∞ v Q.region)
    (hm : ContDiffOn ℝ ∞ m Q.region) (hn : ∀ z ∈ Q.region, m z ≠ 0)
    (d e H K : Fin M.dim → Scalar M.dim)
    (hd : ∀ i z, z ∈ Q.region → spatialD Q i (Real.log ∘ m) z = d i z)
    (he : ∀ i z, z ∈ Q.region → logD Q P.o g i z - d i z = e i z)
    (hH : ∀ i z, H i z = ∑ j, diffusion P.o g i j z * d j z)
    (hK : ∀ i z, K i z = ∑ j, diffusion P.o g i j z * e j z)
    {z : Point M.dim} (hz : z ∈ Q.region) {f : M → ℝ} (hf : ScalarOn M univ f)
    (ha : (f ∘ (chart P.o).symm) =ᶠ[𝓝 z.1] fun y => (v/m) (y,z.2)) :
    m z * laplacian (g z.2) f ((chart P.o).symm z.1) =
      ∑ i, (spatialD Q i (flow Q P.o g v i - v * H i) z +
        K i z * (spatialD Q i v z - v z * d i z)) := by
  have hs := subset_closure.trans h.target
  let F := fun i => flow Q P.o g v i - v * H i
  let W := flow Q P.o g (v/m)
  have form (i) (p : Point M.dim) : F i p =
      ∑ j, diffusion P.o g i j p * (spatialD Q j v p - v p * d j p) := by
    simp only [F,flow,Pi.sub_apply,Pi.mul_apply,hH,Finset.mul_sum,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have eq (i) : EqOn (m * W i) (F i) Q.region := by
    intro p hp
    rw [form,Pi.mul_apply]
    unfold W flow
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_left_comm,der_div hv hm hn hp,hd j p hp]
  rw [lap_coord h hg (hv.div hm hn) hz hf ha, Finset.mul_sum, Finset.sum_add_distrib]
  trans ∑ i, (spatialD Q i (F i) z + e i z * F i z)
  · refine Finset.sum_congr rfl fun i _ => ?_
    have ed : spatialD Q i (m * W i) z = spatialD Q i (F i) z :=
      DFunLike.congr_fun (fderivWithin_congr' (eq i) hz (𝕜 := ℝ)) _
    have hw : ContDiffOn ℝ ∞ (W i) Q.region := flow_smooth hg hs (hv.div hm hn) i
    have hl : d i z = (m z)⁻¹ * spatialD Q i m z := by
      rw [← hd i z hz]
      unfold spatialD coeffDer
      rw [Function.comp_def,fderivWithin.log (hm.differentiableOn (by simp) z hz)
        (hn z hz) (unique Q z hz)]
      rfl
    rw [← ed,der_mul hm hw hz,← eq i hz,Pi.mul_apply,← he i z hz,hl]
    change m z * (spatialD Q i (W i) z + logD Q P.o g i z * W i z) = _
    have h0 := hn z hz
    field_simp
    ring
  rw [Finset.sum_add_distrib]
  congr 1
  simp only [form,hK,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [symmetry (g := g) (z := z) (hs hz.1) i j]
  ring


lemma der_sub (hv : ContDiffOn ℝ ∞ v R.region) (hw : ContDiffOn ℝ ∞ w R.region)
    (hz : z ∈ R.region) (i : Fin n) :
    spatialD R i (v-w) z = spatialD R i v z - spatialD R i w z := by
  unfold spatialD coeffDer
  rw [fderivWithin_sub (unique R z hz) (hv.differentiableOn (by simp) z hz)
    (hw.differentiableOn (by simp) z hz)]
  rfl

lemma der_dx (hv : ContDiff ℝ ∞ v) (hz : z ∈ R.region) (i : Fin n) :
    dx i v z = spatialD R i v z :=
  (DFunLike.congr_fun ((hv.differentiable (by simp) z).hasFDerivAt.hasFDerivWithinAt.fderivWithin
    (unique R z hz)) _).symm

lemma extra_eq (i : Fin M.dim) (p : Point M.dim) :
    extra Q o g k i p = ∑ j, diffusion o g i j p * (logD Q o g j p - logD Q o k j p) := by
  simp only [extra,Pi.sub_apply,drift,mul_sub,Finset.sum_sub_distrib]

lemma nonzero (h : Window D P Q O) (k : ℝ → RiemannianMetric M) :
    ∀ z ∈ Q.region, dens P.o k z ≠ 0 :=
  fun z hz => (Real.sqrt_pos.mpr (mat_pos (z := z) k (h.target (subset_closure hz.1))).det_pos).ne'

open KernelDuality AdjointOperator
lemma adjoint (h : Window D P Q O) (hg : SmoothMetrics g (Icc Q.a Q.b))
    (hk : SmoothMetrics k (Icc Q.a Q.b)) (Z : ∀ t, Volume (k t)) (V : Volume G) :
    CoordinateAdjoint g Z V D P Q (op Q P.o g k) := by
  intro φ hc hs hd t ht y hy
  let p : Point M.dim := (y,t)
  have hp : p ∈ Q.region := ⟨hy,ht⟩
  have htgt := subset_closure.trans h.target
  let u := adjust (Z t) V (coreProbe V P hd φ hc t)
  have hu : (u.val ∘ (chart P.o).symm) =ᶠ[𝓝 p.1] fun r => (φ / dens P.o k) (r,p.2) := by
    filter_upwards [Q.isOpen.mem_nhds hy] with r hr
    have hx := (chart P.o).map_target (htgt hr)
    change ratio G (k t) ((chart P.o).symm r) * probe V P φ t ((chart P.o).symm r) = φ (r,t) / dens P.o k (r,t)
    rw [probe_value V h.one hs hx,(chart P.o).right_inv (htgt hr),← rhoRatio V (Z t) P.o hx,
      dens_eq Z (z := (r,t)) (htgt hr)]
    dsimp
    have hr0 := (Sobolev.Scale.rho_pos V.density P.o hx).ne'
    field_simp
  have hw := weighted h hg hc.contDiffOn (dens_smooth hk htgt) (nonzero h k)
    (logD Q P.o k) (fun i => logD Q P.o g i - logD Q P.o k i)
    (drift Q P.o g k) (extra Q P.o g k) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ => rfl) (fun i z => extra_eq i z) hp u.property.1 hu
  have hx := (chart P.o).map_target (htgt hy)
  have he : rho V.density P.o ((chart P.o).symm y) * ratio (k t) G ((chart P.o).symm y) =
      dens P.o k p := by
    rw [← rhoRatio (Z t) V P.o hx,dens_eq Z (z := p) (htgt hy)]
    exact mul_div_cancel₀ _ (Sobolev.Scale.rho_pos V.density P.o hx).ne'
  dsimp only
  rw [testLap,← mul_assoc,he]
  refine hw.trans ?_
  let L := op Q P.o g k
  obtain ⟨_,hl⟩ := parabolic h hg hk
  change _ = (∑ i, dx i (AdjointOperator.flux L φ i) p) + φ p * -∑ i,
    (spatialD Q i (extra Q P.o g k i) p + logD Q P.o k i p * extra Q P.o g k i p)
  rw [mul_neg,← sub_eq_add_neg,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hf := flux_smooth hl hc hs i
  have hm : ContDiffOn ℝ ∞ (extra Q P.o g k i) Q.region :=
    (drift_smooth hg hg htgt i).sub (drift_smooth hg hk htgt i)
  have eq : EqOn (flow Q P.o g φ i - φ * drift Q P.o g k i)
      (AdjointOperator.flux L φ i - φ * extra Q P.o g k i) Q.region := by
    intro r hr
    have es : flow Q P.o g φ i r = ∑ j, dx j φ r * L.A j i r := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [der_dx hc hr,symmetry (g := g) (z := r) (htgt hr.1) i j,mul_comm]
      rfl
    simp only [Pi.sub_apply,Pi.mul_apply,es,AdjointOperator.flux,L,op]
    ring
  have ed : spatialD Q i (flow Q P.o g φ i - φ * drift Q P.o g k i) p =
      spatialD Q i (AdjointOperator.flux L φ i - φ * extra Q P.o g k i) p :=
    DFunLike.congr_fun (fderivWithin_congr' eq hp (𝕜 := ℝ)) _
  erw [ed,der_sub hf.contDiffOn (hc.contDiffOn.mul hm) hp,der_mul hc.contDiffOn hm hp,der_dx hf hp]
  ring


lemma der_flow (hg : SmoothMetrics g (Icc Q.a Q.b)) (hs : Q.space ⊆ (chart o).target)
    {v : Scalar M.dim} (hv : ContDiffOn ℝ ∞ v Q.region) {p : Point M.dim}
    (hp : p ∈ Q.region) (i : Fin M.dim) :
    spatialD Q i (flow Q o g v i) p =
    ∑ j, (diffusion o g i j p * spatialD Q i (spatialD Q j v) p +
      spatialD Q i (diffusion o g i j) p * spatialD Q j v p) := by
  let U := fun j => diffusion o g i j * spatialD Q j v
  have hu (j) : ContDiffOn ℝ ∞ (U j) Q.region :=
    (diffusion_smooth hg hs i j).mul (Regularity.smooth_der hv _)
  change fderivWithin ℝ (fun y => ∑ j, U j y) Q.region p (axis i) = _
  rw [fderivWithin_fun_sum (A := U) (unique Q p hp)
    (fun j _ => (hu j).differentiableOn (by simp) p hp),sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact (der_mul (diffusion_smooth hg hs i j) (Regularity.smooth_der hv (axis j)) hp i).trans
    (congrArg (_ + ·) (mul_comm _ _))

lemma primal (h : Window D P Q O) (hg : SmoothMetrics g (Icc Q.a Q.b))
    (hk : SmoothMetrics k (Icc Q.a Q.b)) {v : Scalar M.dim}
    (hv : ContDiffOn ℝ ∞ v Q.region) {p : Point M.dim} (hp : p ∈ Q.region)
    {f : M → ℝ} (hf : ScalarOn M univ f)
    (ha : (f ∘ (chart P.o).symm) =ᶠ[𝓝 p.1] fun y =>
      (v/(dens P.o g / dens P.o k)) (y,p.2)) :
    (dens P.o g / dens P.o k) p * laplacian (g p.2) f ((chart P.o).symm p.1) =
      Regularity.rhs Q (op Q P.o g k) 0 v p := by
  have hs := subset_closure.trans h.target
  have hm := (dens_smooth hg hs).div (dens_smooth hk hs) (nonzero h k)
  let d := fun i => logD Q P.o g i - logD Q P.o k i
  have hd (i) (z : Point M.dim) (hz : z ∈ Q.region) :
      spatialD Q i (Real.log ∘ (dens P.o g / dens P.o k)) z = d i z := by
    have eq : EqOn (Real.log ∘ (dens P.o g / dens P.o k))
        ((Real.log ∘ dens P.o g) - (Real.log ∘ dens P.o k)) Q.region :=
      fun y hy => Real.log_div (nonzero h g y hy) (nonzero h k y hy)
    exact (DFunLike.congr_fun (fderivWithin_congr' eq hz (𝕜 := ℝ)) (axis i)).trans
      (der_sub ((dens_smooth hg hs).log (nonzero h g)) ((dens_smooth hk hs).log (nonzero h k)) hz i)
  refine (weighted h hg hv hm (fun z hz => div_ne_zero (nonzero h g z hz) (nonzero h k z hz))
    d (logD Q P.o k) (extra Q P.o g k) (drift Q P.o g k) hd
    (fun i z _ => sub_sub_cancel _ _) (fun i z => extra_eq i z) (fun _ _ => rfl) hp hf ha).trans ?_
  trans ∑ i, (spatialD Q i (flow Q P.o g v i - v * extra Q P.o g k i) p +
    (drift Q P.o g k i p * spatialD Q i v p - v p * logD Q P.o k i p * extra Q P.o g k i p))
  · simp only [mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib]
    congr 2
    have ex (i) : extra Q P.o g k i p = ∑ j, diffusion P.o g i j p * d j p := extra_eq i p
    simp only [ex,drift,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [symmetry (g := g) (z := p) (hs hp.1) i j]
    ring
  simp only [Regularity.rhs,timeRhs,heatLaw,op,Pi.zero_apply,add_zero,neg_mul,
    Finset.sum_mul,← Finset.sum_sub_distrib,← sub_eq_add_neg,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : ContDiffOn ℝ ∞ (extra Q P.o g k i) Q.region :=
    (drift_smooth hg hg hs i).sub (drift_smooth hg hk hs i)
  erw [der_sub (flow_smooth hg hs hv i) (hv.mul he) hp,der_mul hv he hp,der_flow hg hs hv hp]
  simp only [Pi.sub_apply,spatialD]
  ring


lemma extend_germ (ho : IsOpen O) {x : M} (hx : x ∈ O)
    {f : M → ℝ} (hf : ScalarOn M O f) :
    ∃ F, ScalarOn M univ F ∧ F =ᶠ[𝓝 x] f := by
  obtain ⟨χ,_,hχ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := M.model) x).mem_iff.mp
    (ho.mem_nhds hx)
  refine ⟨(fun y => χ y * f y),?_,?_⟩
  · intro y _
    apply ContMDiffAt.contMDiffWithinAt
    by_cases hy : y ∈ O
    · exact χ.contMDiff.contMDiffAt.mul ((hf y hy).contMDiffAt (ho.mem_nhds hy))
    apply (contMDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    have hn : ⇑χ =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp (fun h => hy (hχ h))
    filter_upwards [hn] with r hr
    simp [hr]
  · filter_upwards [χ.eventuallyEq_one] with y hy
    simp [hy]

lemma chart_ratio (V : ∀ t, Volume (g t)) (Z : ∀ t, Volume (k t))
    {x : M} (hx : x ∈ (chart o).source) (t : ℝ) :
    (dens o g / dens o k) (chart o x,t) = weight (g t) (k t) x := by
  have ht := (chart o).map_source hx
  rw [Pi.div_apply,dens_eq V (z := (chart o x,t)) ht,dens_eq Z (z := (chart o x,t)) ht]
  dsimp only
  rw [(chart o).left_inv hx]
  exact rhoRatio (V t) (Z t) o hx

lemma pullback (h : Window D P Q O) (hg : SmoothMetrics g (Icc Q.a Q.b))
    (hk : SmoothMetrics k (Icc Q.a Q.b)) (V : ∀ t, Volume (g t)) (Z : ∀ t, Volume (k t))
    {v : Scalar M.dim} (hv : ContDiffOn ℝ ∞ v Q.region) :
    let u := fun t x => v (chart P.o x,t) / weight (g t) (k t) x
    SmoothOnCylinder (Ioc Q.a Q.b) O u ∧
      ∀ t ∈ Ioc Q.a Q.b, ∀ x ∈ O,
        weight (g t) (k t) x * laplacian (g t) (u t) x =
          Regularity.rhs Q (op Q P.o g k) 0 v (chart P.o x,t) := by
  intro u
  have hs := subset_closure.trans h.target
  have hm := (dens_smooth hg hs).div (dens_smooth hk hs) (nonzero h k)
  let w := v / (dens P.o g / dens P.o k)
  have hw : ContDiffOn ℝ ∞ w Q.region := hv.div hm
    (fun z hz => div_ne_zero (nonzero h g z hz) (nonzero h k z hz))
  have he (t) (x) (hx : x ∈ O) : u t x = w (chart P.o x,t) := by
    simp only [u,w,Pi.div_apply]
    exact congrArg (_ / ·) (chart_ratio V Z (h.source hx) t).symm
  have hu : SmoothOnCylinder (Ioc Q.a Q.b) O u :=
    (chart_smooth h.source h.into hw).congr (fun p hp => he _ _ hp.2)
  refine ⟨hu,?_⟩
  intro t ht x hx
  have hu' : ScalarOn M O (u t) := hu.comp (contMDiffOn_const.prodMk contMDiffOn_id)
    (fun _ hy => ⟨ht,hy⟩)
  obtain ⟨f,hf,hef⟩ := extend_germ h.op hx hu'
  let p : Point M.dim := (chart P.o x,t)
  have hp : p ∈ Q.region := ⟨h.into hx,ht⟩
  have hinv : (chart P.o).symm p.1 = x := (chart P.o).left_inv (h.source hx)
  have hcont : ContinuousAt (chart P.o).symm p.1 :=
    (continuousOn_extChartAt_symm P.o).continuousAt
      (mem_of_superset (Q.isOpen.mem_nhds hp.1) hs)
  have e : (f ∘ (chart P.o).symm) =ᶠ[𝓝 p.1] fun y => w (y,p.2) := by
    have htend : Tendsto (chart P.o).symm (𝓝 p.1) (𝓝 x) := hinv ▸ hcont.tendsto
    filter_upwards [htend.eventually hef,Q.isOpen.mem_nhds hp.1] with y hy hys
    rw [Function.comp_apply,hy,he t _ (h.back hys),(chart P.o).right_inv (hs hys)]
  have hpr := primal h hg hk hv hp hf e
  rw [hinv,laplacian_germ (g p.2) hef] at hpr
  rw [← chart_ratio V Z (h.source hx) t]
  exact hpr


open Galerkin
variable {V : Volume G} {q : M} {A : EnergySpace V D}
  {U : ℝ → Lp ℝ 2 (V.measure.μ.restrict D)} {w₀ : ℝ → A.E}
  {F : ℝ → A.E →L[ℝ] ℝ}

lemma local_solution (d : Domain D q) (hab : a < b) (hg : SmoothMetrics g (Icc a b))
    (hk : SmoothMetrics k (Icc a b)) (T : ∀ t, Volume (g t)) (Z : ∀ t, Volume (k t))
    (ht : Tested g Z V D A a b U) (tr : Trajectory A.J a b w₀ F U)
    (c : ℝ → M → ℝ) (hr : ∀ t ∈ Ioc a b, ∀ x, HasDerivWithinAt
      (fun r => weight (g r) (k r) x) (c t x * weight (g t) (k t) x) (Ioc a b) t)
    (x : M) (hx : x ∈ D) :
    ∃ O : Set M, IsOpen O ∧ x ∈ O ∧ O ⊆ D ∧
      ∃ u, ClassicalOn (Ioc a b) O (fun t f y => laplacian (g t) f y - c t y * f y) u ∧
        ∀ᵐ t ∂volume.restrict (Ioc a b),
          ⇑(U t) =ᵐ[V.measure.μ.restrict O] fun y => weight (g t) (k t) y * u t y := by
  obtain ⟨P,Q,O,ha,hb,hxO,h⟩ := window_at d hab hx
  subst a b
  obtain ⟨_,hl⟩ := parabolic h hg hk
  obtain ⟨v,hv,ev,dv⟩ := h.regular d ht tr hl (adjoint h hg hk Z V)
  let u := fun t y => v (chart P.o y,t) / weight (g t) (k t) y
  obtain ⟨hu,eq⟩ := pullback h hg hk T Z hv
  have hn (t) (y : M) : weight (g t) (k t) y ≠ 0 := by
    unfold weight
    rw [← (T t).metric,← (Z t).metric]
    exact (div_pos ((T t).density.positive _ _) ((Z t).density.positive _ _)).ne'
  refine ⟨O,h.op,hxO,h.sub,u,⟨hu,?_⟩,?_⟩
  · intro t ht' y hy
    have H := dv t ht' _ (h.into hy)
    rw [← eq t ht' y hy] at H
    convert H.div (hr t ht' y) (hn t y) using 1
    dsimp only [u]
    have hn' := hn t y
    field_simp
  · filter_upwards [ev] with t et
    exact et.trans (Filter.Eventually.of_forall fun y => (mul_div_cancel₀ _ (hn t y)).symm)

end Coordinates
end IndexGeometry.GEO12.DirichletKernels.SmoothData.Interior

namespace IndexGeometry.GEO12.DirichletKernels.SmoothData
open RicciFlow Geometry Galerkin Interior
attribute [local instance] energyMeasurableSpace

theorem forward_interior : forwardInteriorType := by
  intro M g a b hab hg V D q d A hA B hB s hs w W tr _ _
  let := Dirichlet.volume_positive (V b).measure
  refine glue_forward (g := g) tr.cont ?_
  have hm : SmoothMetrics g (Icc s b) := fun S ho X Y hX hY =>
    (hg.1 S ho X Y hX hY).mono (prod_mono (Icc_subset_Icc_left hs.1) (Subset.refl _))
  have ht : Tested g V (V b) D A s b W :=
    fun _ _ m => m.heat hA hs.2.le d V (fun t h => hB.2 t ⟨hs.1.trans h.1,h.2⟩) tr
  have hw (t : ℝ) (x : M) : weight (g t) (g t) x = 1 := by
    unfold weight
    rw [← (V t).metric]
    exact div_self ((V t).density.positive _ _).ne'
  have hr : ∀ t ∈ Ioc s b, ∀ x, HasDerivWithinAt (fun r => weight (g r) (g r) x)
      (0 * weight (g t) (g t) x) (Ioc s b) t := by
    intro t _ x
    simp only [hw,zero_mul]
    exact hasDerivWithinAt_const _ _ _
  simpa only [hw,zero_mul,sub_zero,one_mul] using
    Coordinates.local_solution d hs.2 hm hm V V ht tr (fun _ _ => 0) hr

theorem backward_interior : backwardInteriorType := by
  intro M g a b hab hg V D q d A hA B hB z U tr _ _
  let := Dirichlet.volume_positive (V b).measure
  refine glue_backward V hg tr.cont ?_
  let G := fun r : ℝ => g (-r)
  let K := fun _ : ℝ => g b
  have hm : MapsTo Neg.neg (Icc (-b) (-a)) (Icc a b) := by
    intro r hr
    simpa only [mem_Icc,neg_neg] using And.intro (neg_le_neg hr.2) (neg_le_neg hr.1)
  have hG : SmoothMetrics G (Icc (-b) (-a)) := by
    intro S ho X Y hX hY
    have hc : ContMDiff (𝓘(ℝ, ℝ).prod M.model) (𝓘(ℝ, ℝ).prod M.model) ∞
        (fun z : ℝ × M => (-z.1,z.2)) :=
      ((contDiff_id.neg : ContDiff ℝ ∞ (fun t : ℝ => -t)).contMDiff.comp
        contMDiff_fst).prodMk contMDiff_snd
    exact (hg.1 S ho X Y hX hY).comp hc.contMDiffOn (fun _ h => ⟨hm h.1,h.2⟩)
  have hK : SmoothMetrics K (Icc (-b) (-a)) := by
    intro S ho X Y hX hY
    exact (hg.1 S ho X Y hX hY).comp (contMDiffOn_const.prodMk contMDiffOn_snd)
      (fun _ h => ⟨⟨hab.le,le_rfl⟩,h.2⟩)
  have neg := neg_lt_neg hab
  have tr' : Trajectory A.J (-b) (-a) (fun r => z (-r))
      (fun r => (B (-r)).flip (z (-r))) (fun r => U (-r)) := by
    have H := reflect_trace (z := z) (F := fun t => -(B t).flip (z t)) (U := U)
      neg.le (by simpa only [neg_neg] using tr)
    simpa only [neg_neg] using H
  have ht : Tested G (k := K) (fun _ => V b) (V b) D A (-b) (-a) (fun r => U (-r)) := by
    intro ψ δ m
    simp only [K,testLap_self]
    exact m.dual (g := G) (B := fun t => B (-t)) hA neg.le d (fun t h => hB.2 _ (hm h)) tr'
  refine Coordinates.local_solution d neg hG hK (fun t => V (-t)) (fun _ => V b) ht tr'
    (fun t x => scalar (G t) x) ?_
  intro t ht' x
  have hmap := hm.mono_left Ioc_subset_Icc_self
  have H := (MetricVariation.volumeFlow (x := x) hg (hmap ht') (Pi.basisFun ℝ (Fin M.dim))).div_const
    (volumeDensity (g b) x (Pi.basisFun ℝ (Fin M.dim)))
  convert H.comp t (hasDerivAt_id' t).neg.hasDerivWithinAt hmap using 1
  · rfl
  simp only [weight,G,K]
  ring

end IndexGeometry.GEO12.DirichletKernels.SmoothData
