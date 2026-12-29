import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GBalancedApprox
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

noncomputable section
open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace
namespace A056.Geometry
namespace Approx
variable {X V : Type} [TopologicalSpace X] [CompactSpace X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Carathéodory bounds the size of the simplices needed to cover the hull. -/
lemma compactHull {F : X → V} (hc : Continuous F) :
    IsCompact (convexHull ℝ (range F)) := by
  let N := Module.finrank ℝ V + 2
  let G (m : Fin N) (p : stdSimplex ℝ (Fin m.val) × (Fin m.val → X)) :=
    ∑ i, p.1.val i • F (p.2 i)
  have h : convexHull ℝ (range F) = ⋃ m, range (G m) := by
    ext y
    constructor
    · intro hy
      obtain ⟨ι, fi, z, w, hz, ha, hw, hs, he⟩ := eq_pos_convex_span_of_mem_convexHull hy
      choose u hu using fun i => hz (mem_range_self i)
      have hb := ha.card_le_finrank_succ.trans
        (Nat.add_le_add_right (Submodule.finrank_le _) 1)
      let m : Fin N := ⟨Fintype.card ι, Nat.lt_succ_of_le hb⟩
      let e := (Fintype.equivFin ι).symm
      refine mem_iUnion.mpr ⟨m, ⟨(⟨w ∘ e, fun i => (hw _).le, (e.sum_comp w).trans hs⟩,
        u ∘ e), ?_⟩⟩
      change ∑ i, w (e i) • F (u (e i)) = y
      simp_rw [hu]
      exact (e.sum_comp (fun i => w i • z i)).trans he
    · intro hy
      obtain ⟨m, ⟨w,u⟩, rfl⟩ := mem_iUnion.mp hy
      exact mem_convexHull_of_exists_fintype w.val (F ∘ u) w.property.1 w.property.2
        (fun i => mem_range_self _) rfl
  rw [h]
  apply isCompact_iUnion
  intro m
  apply isCompact_range
  unfold G
  exact continuous_finsetSum _ fun i _ => ((continuous_apply i).comp
    (continuous_subtype_val.comp continuous_fst)).smul (hc.comp ((continuous_apply i).comp continuous_snd))

variable [MeasurableSpace X] [OpensMeasurableSpace X] [T2Space X]
  {μ : Measure X} [IsFiniteMeasure μ]

omit [T2Space X] in
lemma intC {W : Type} [NormedAddCommGroup W] {f : X → W} (h : Continuous f) :
    Integrable f μ := h.integrable_of_hasCompactSupport (.of_compactSpace _)

def atoms (s : Finset X) (w : X → ℝ) : Measure X :=
  ∑ u ∈ s, ENNReal.ofReal (w u) • Measure.dirac u

local instance finiteAtom (a : ℝ) (x : X) : IsFiniteMeasure (ENNReal.ofReal a • Measure.dirac x) :=
  ⟨by simp⟩

instance (s : Finset X) (w : X → ℝ) : IsFiniteMeasure (atoms s w) := by
  unfold atoms
  infer_instance

lemma atomInt {s : Finset X} {w : X → ℝ} (hw : ∀ u ∈ s, 0 < w u)
    {F : X → V} (hc : Continuous F) :
    (∫ u, F u ∂atoms s w) = ∑ u ∈ s, w u • F u := by
  unfold atoms
  rw [integral_finsetSum_measure (fun i _ => intC hc)]
  exact Finset.sum_congr rfl fun i hi => by
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw i hi).le]

/-- The vector average has a positive representation with distinct preimages. -/
lemma quadrature [NeZero μ] {F : X → V} (hc : Continuous F) :
    ∃ (s : Finset X) (w : X → ℝ), (∀ u ∈ s, 0 < w u) ∧
      (∫ u, F u ∂atoms s w) = ∫ u, F u ∂μ := by
  classical
  have h := (convex_convexHull ℝ (range F)).average_mem (compactHull hc).isClosed
    (Eventually.of_forall fun x => subset_convexHull ℝ _ (mem_range_self x)) (intC (μ := μ) hc)
  obtain ⟨ι, fi, z, w, hz, ha, hw, _, he⟩ := eq_pos_convex_span_of_mem_convexHull h
  choose u hu using fun i => hz (mem_range_self i)
  have hi : Function.Injective u := fun i j hij =>
    ha.injective (by rw [← hu, ← hu, hij])
  let a := Function.extend u (fun i => μ.real univ * w i) (fun _ => 0)
  have ha' (i) : a (u i) = μ.real univ * w i := hi.extend_apply _ _ _
  have hp : ∀ x ∈ Finset.univ.image u, 0 < a x := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    rw [ha']
    exact mul_pos measureReal_univ_pos (hw i)
  refine ⟨_, _, hp, ?_⟩
  rw [atomInt hp hc, Finset.sum_image hi.injOn]
  simp_rw [ha', hu, mul_smul]
  rw [← Finset.smul_sum, he, average_eq, smul_inv_smul₀ measureReal_univ_pos.ne']

lemma matchTests [NeZero μ] (g : X → V) (hg : Continuous g) (d : ℕ → C(X,ℝ)) (k : ℕ) :
    ∃ (s : Finset X) (w : X → ℝ), (∀ u ∈ s, 0 < w u) ∧
      (∫ u, g u ∂atoms s w) = (∫ u, g u ∂μ) ∧
      (atoms s w).real univ = μ.real univ ∧
      ∀ i < k, (∫ u, d i u ∂atoms s w) = ∫ u, d i u ∂μ := by
  let F : X → V × ℝ × (Fin k → ℝ) := fun x => (g x, 1, fun i => d i x)
  have hc : Continuous F := by unfold F; fun_prop
  obtain ⟨s,w,hw,he⟩ := quadrature (μ := μ) hc
  have proj {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
      (L : (V × ℝ × (Fin k → ℝ)) →L[ℝ] Y) :
      (∫ x, L (F x) ∂atoms s w) = ∫ x, L (F x) ∂μ := by
    rw [L.integral_comp_comm (intC hc), L.integral_comp_comm (intC hc), he]
  open ContinuousLinearMap in
    refine ⟨s,w,hw,proj (fst ℝ _ _), ?_, fun i hi =>
      proj ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) ⟨i,hi⟩).comp
        ((snd ℝ _ _).comp (snd ℝ _ _)))⟩
  have h1 : (∫ _ : X, (1 : ℝ) ∂atoms s w) = ∫ _ : X, (1 : ℝ) ∂μ :=
    proj ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
  simpa using h1

lemma bound (μ : Measure X) [IsFiniteMeasure μ] (f g : C(X,ℝ)) :
    dist (∫ x, f x ∂μ) (∫ x, g x ∂μ) ≤ dist f g * μ.real univ := by
  rw [dist_eq_norm, dist_eq_norm, ← integral_sub (intC f.continuous) (intC g.continuous)]
  exact norm_integral_le_of_norm_le_const (Eventually.of_forall (f-g).norm_coe_le_norm)

/-- Equal masses and exactness on growing prefixes give uniform accuracy on compact families. -/
lemma uniformTests [NeZero μ] (ν : ℕ → Measure X) [∀ k, IsFiniteMeasure (ν k)]
    (hm : ∀ k, (ν k).real univ = μ.real univ)
    (d : ℕ → C(X,ℝ)) (hd : DenseRange d)
    (he : ∀ k i, i < k → (∫ u, d i u ∂ν k) = ∫ u, d i u ∂μ)
    (K : Set C(X,ℝ)) (hK : IsCompact K) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ f ∈ K, dist (∫ u, f u ∂ν k) (∫ u, f u ∂μ) < ε := by
  have hp : 0 < μ.real univ := measureReal_univ_pos
  let r := ε / 2 / μ.real univ
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover (fun i => Metric.ball (d i) r)
    (fun _ => Metric.isOpen_ball) (fun f _ => mem_iUnion.mpr (Metric.denseRange_iff.mp hd f r hr))
  filter_upwards [s.eventually_all.mpr (fun i _ => eventually_gt_atTop i)] with k hk
  intro f hf
  obtain ⟨i,hi,hfi⟩ := mem_iUnion₂.mp (hs hf)
  have hl := (lt_div_iff₀ hp).mp (Metric.mem_ball.mp hfi)
  have h₁ := bound (ν k) f (d i)
  rw [hm, he k i (hk i hi)] at h₁
  exact (dist_triangle_right _ _ (∫ u, d i u ∂μ)).trans_lt
    (by linarith [bound μ f (d i)])

variable {n : ℕ}
abbrev S (n : ℕ) := Metric.sphere (0 : E n) 1

def test (e : S n) : C(S n, ℝ) :=
  ⟨fun u => max ⟪(u : E n), (e : E n)⟫ 0, by fun_prop⟩

lemma continuous_test : Continuous (test (n := n)) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : S n × S n => max ⟪(p.2 : E n), (p.1 : E n)⟫ 0)
  fun_prop

lemma positive {ρ : Measure (S n)} [IsFiniteMeasure ρ]
    (hz : (∫ u, (u : E n) ∂ρ) = 0) (e : S n)
    (hp : 0 < ρ {u | ⟪(u : E n), (e : E n)⟫ ≠ 0}) :
    0 < ∫ u, test e u ∂ρ := by
  let g : S n → ℝ := fun u => ⟪(u : E n), (e : E n)⟫
  have hg : Continuous g := by unfold g; fun_prop
  have hg0 : (∫ u, g u ∂ρ) = 0 := by
    have h := (innerSL ℝ (e : E n)).integral_comp_comm
      (intC (μ := ρ) (continuous_subtype_val (p := fun x => x ∈ S n)))
    rw [hz, map_zero] at h
    refine Eq.trans (integral_congr_ae ?_) h
    exact Eventually.of_forall fun u => real_inner_comm _ _
  have ha : 0 < ∫ u, |g u| ∂ρ := by
    apply (integral_pos_iff_support_of_nonneg (fun x => abs_nonneg _) (intC hg.abs)).mpr
    simpa [Function.support, g] using hp
  have hid : (fun u => |g u|) = fun u => test e u + test e u - g u := by
    ext u
    change |g u| = max (g u) 0 + max (g u) 0 - g u
    rcases le_total (g u) 0 with h|h
    · rw [max_eq_right h, abs_of_nonpos h]; ring
    · rw [max_eq_left h, abs_of_nonneg h]; ring
  have ht := intC (μ := ρ) (test e).continuous
  rw [hid, integral_sub (f := fun u => test e u + test e u) (ht.add ht) (intC hg),
    integral_add ht ht, hg0] at ha
  linarith


lemma spans {s : Finset (S n)} {w : S n → ℝ} (hw : ∀ u ∈ s, 0 < w u)
    (hp : ∀ e : S n, 0 < ∫ u, test e u ∂atoms s w) :
    Submodule.span ℝ (Subtype.val '' (s : Set (S n))) = ⊤ := by
  let L := Submodule.span ℝ (Subtype.val '' (s : Set (S n)))
  change L = ⊤
  apply Submodule.orthogonal_eq_bot_iff.mp
  by_contra hn
  obtain ⟨v,hv,hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  let e : S n := ⟨‖v‖⁻¹ • v, by
    rw [Metric.mem_sphere, dist_zero_right]
    exact norm_smul_inv_norm (𝕜 := ℝ) hv0⟩
  have h := hp e
  rw [atomInt hw (test e).continuous, Finset.sum_eq_zero] at h
  · exact lt_irrefl _ h
  intro u hu
  have h0 := (L.mem_orthogonal v).mp hv (u : E n)
    (Submodule.subset_span (mem_image_of_mem _ hu))
  change w u • max ⟪(u : E n), ‖v‖⁻¹ • v⟫ 0 = 0
  simp [inner_smul_right, h0]

lemma contInt (ρ : Measure (S n)) [IsFiniteMeasure ρ] :
    Continuous (fun e : S n => ∫ u, test e u ∂ρ) := by
  have h : LipschitzWith (ρ univ).toNNReal (fun f : C(S n, ℝ) => ∫ u, f u ∂ρ) := by
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro f g
    rw [mul_comm]
    exact bound ρ f g
  exact h.continuous.comp continuous_test

end Approx
open Approx

/-- Match the centroid and a growing family of tests, then discard a finite prefix. -/
theorem balancedApprox : GBalancedApproxSpec.balancedApprox := by
  intro n _ μ hfin hne hz hgreat
  let : NeZero μ := ⟨hne⟩
  let := Measure.nonempty_of_neZero μ
  let d := TopologicalSpace.denseSeq C(S n,ℝ)
  choose s w hw hg hm he using matchTests (μ := μ) (fun u => (u : E n))
    continuous_subtype_val d
  let ν := fun k => atoms (s k) (w k)
  have htest := uniformTests ν hm d (TopologicalSpace.denseRange_denseSeq _) he
  obtain ⟨e₀,_,hmin⟩ := isCompact_univ.exists_isMinOn univ_nonempty (contInt μ).continuousOn
  let c := (∫ u, test e₀ u ∂μ) / 2
  have hc : 0 < c := half_pos (positive hz e₀ (hgreat e₀))
  have hlow (e : S n) : c + c ≤ ∫ u, test e u ∂μ := by
    unfold c
    rw [add_halves]
    exact hmin (mem_univ e)
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (htest (range test) (isCompact_range continuous_test) c hc)
  have hn (k : ℕ) (e : S n) : c ≤ ∫ u, test e u ∂ν (k+N) := by
    have h := hN (k+N) (Nat.le_add_left _ _) _ (mem_range_self e)
    rw [Real.dist_eq] at h
    linarith [(abs_lt.mp h).1, hlow e]
  refine ⟨fun k => ν (k+N), c, hc, ?_, ?_, ?_⟩
  · intro k
    exact ⟨inferInstance, (hg _).trans hz, s _, w _, hw _, rfl,
      spans (hw _) (fun e => hc.trans_le (hn k e))⟩
  · exact fun e => ⟨(le_add_of_nonneg_right hc.le).trans (hlow e), fun k => hn k e⟩
  · intro f hf
    let F : C(S n,ℝ) := ⟨f,hf⟩
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    exact (tendsto_add_atTop_nat N).eventually
      ((htest {F} isCompact_singleton ε hε).mono fun k hk => hk F rfl)

end A056.Geometry
