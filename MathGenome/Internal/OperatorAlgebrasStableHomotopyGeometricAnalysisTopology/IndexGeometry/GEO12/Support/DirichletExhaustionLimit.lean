import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.DirichletExhaustionLimit
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.DirichletKernels

noncomputable section
open MeasureTheory Set Filter Topology
open scoped Manifold ContDiff
namespace IndexGeometry.GEO12.DirichletExhaustionLimit
open RicciFlow Geometry DirichletKernels PointedKernel
local instance (M : Manifold) : MeasurableSpace M := borel M
local instance (M : Manifold) : BorelSpace M := ⟨rfl⟩
variable {M : Manifold} {g : ℝ → RiemannianMetric M} {q : M} {a b : ℝ}
  {V : ∀ t, Volume (g t)} {D : ℕ → Set M} {u : ℕ → ℝ → M → ℝ}
  {k : ℝ → M → ℝ}
set_option maxHeartbeats 800000

private lemma increasing (d : Exhaustion q D) (hg : IsFlow g (Icc a b))
    (hu : ∀ j, Kernel V (D j) a b q (u j)) {t : ℝ} (ht : t ∈ Ico a b)
    (x : M) : Monotone (fun j => (D j).indicator (u j t) x) := by
  intro i j hij
  dsimp only
  by_cases hx : x ∈ D i
  · rw [indicator_of_mem hx, indicator_of_mem (d.nested hij hx)]
    exact nested hg (d.domain i) (d.domain j) (d.nested hij) (hu i) (hu j) ht x hx
  rw [indicator_of_notMem hx]
  exact indicator_nonneg ((hu j).fundamental.2.2.1 t ht) x

private lemma local_limit (hab : a < b) (hg : IsFlow g (Icc a b))
    (d : Exhaustion q D) (hu : ∀ j, Kernel V (D j) a b q (u j)) (i : ℕ) :
    ∃ v, SmoothOnCylinder (Ico a b) (D i) v ∧
      (∀ t ∈ Ico a b, ∀ x ∈ D i, HasDerivWithinAt (fun r => v r x)
        (-laplacian (g t) (v t) x + scalar (g t) x * v t x) (Ico a b) t) ∧
      ∀ t ∈ Ico a b,
        (∀ x ∈ D i, Tendsto (fun j => (D j).indicator (u j t) x) atTop (𝓝 (v t x))) ∧
        Integrable (v t) ((V t).measure.μ.restrict (D i)) ∧
        (∫ x in D i, v t x ∂(V t).measure.μ) ≤ 1 := by
  have sub (n : ℕ) := d.nested (Nat.le_add_right i n)
  have hf (n) := fundamental_restrict (sub n) (hu (i+n)).fundamental
  have hi (n t) (ht : t ∈ Ico a b) : Integrable (u (i+n) t)
      ((V t).measure.μ.restrict (D i)) :=
    ((hu (i+n)).integrable t ht).mono_measure (Measure.restrict_mono (sub n) le_rfl)
  have hm (n t) (ht : t ∈ Ico a b) :
      (∫ x in D i, u (i+n) t x ∂(V t).measure.μ) ≤ 1 :=
    (setIntegral_mono_set ((hu (i+n)).integrable t ht)
      ((ae_restrict_mem (d.domain (i+n)).opened.measurableSet).mono
        ((hu (i+n)).fundamental.2.2.1 t ht)) (Eventually.of_forall (sub n))).trans
      (mass_le_one (d.domain (i+n)) hg (hu (i+n)) ht)
  obtain ⟨σ,v,hs,hv,he,hl⟩ := fixed_interior_limit g a b hab hg V _ q (d.domain i)
    (fun n => u (i+n)) (fun n => (hf n).1) (fun n => (hf n).2.1)
    (fun n => (hf n).2.2.1) hi hm
  refine ⟨v,hv,he,fun t ht => ⟨?_,?_⟩⟩
  · intro x hx
    have hσ : StrictMono (fun n => i + σ n) := fun _ _ h => Nat.add_lt_add_left (hs h) _
    apply (tendsto_iff_tendsto_subseq_of_monotone (increasing d hg hu ht x)
      hσ.tendsto_atTop).mpr
    exact ((hl t ht).1 x hx).congr' (Eventually.of_forall fun n =>
      (indicator_of_mem (sub (σ n) hx) _).symm)
  · exact (mass_of_limit (d.domain i) (V t) (u := fun n => u (i+σ n) t)
      (fun n => hi (σ n) t ht) (fun n => (hf (σ n)).2.2.1 t ht)
      (fun n => hm (σ n) t ht) (hl t ht).1).2

private lemma terminal {S : Set M} {w v : ℝ → M → ℝ}
    (hab : a < b) (d : Domain S q) (hw : Kernel V S a b q w)
    (hv : SmoothOnCylinder (Ico a b) S v)
    (hle : ∀ t ∈ Ico a b, ∀ x ∈ S, w t x ≤ v t x)
    (hm : ∀ t ∈ Ico a b, Integrable (v t) ((V t).measure.μ.restrict S) ∧
      (∫ x in S, v t x ∂(V t).measure.μ) ≤ 1)
    {φ : M → ℝ} (hφ : Test S φ) :
    Tendsto (fun t => ∫ x in S, φ x * v t x ∂(V t).measure.μ) (𝓝[<] b) (𝓝 (φ q)) := by
  obtain ⟨ψ,hψ,hb,hq⟩ := cutoff d isCompact_singleton (singleton_subset_iff.mpr d.pole)
  obtain ⟨C,hC⟩ := hφ.2.1.exists_bound_of_continuous (continuousOn_univ.mp hφ.1.continuousOn)
  have hc := (norm_nonneg _).trans (hC q)
  let F (f : M → ℝ) (r : ℝ → M → ℝ) (t : ℝ) := ∫ x in S, f x * r t x ∂(V t).measure.μ
  have hp : Tendsto (F ψ w) (𝓝[<] b) (𝓝 1) := by
    rw [← hq q rfl]
    exact hw.fundamental.2.2.2 ψ hψ
  have hg : Tendsto (fun t => C * (1 - F ψ w t)) (𝓝[<] b) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := C)).mul ((tendsto_const_nhds (x := (1:ℝ))).sub hp)
  have hd : Tendsto (fun t => F φ v t - F φ w t) (𝓝[<] b) (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hg
    filter_upwards [Ico_mem_nhdsLT hab] with t ht
    have cw := (Boundary.spatial_slice hw.fundamental.1 ht).continuousOn
    have iw := hw.integrable t ht
    obtain ⟨iv,mv⟩ := hm t ht
    have hψw : F ψ w t ≤ ∫ x in S, w t x ∂(V t).measure.μ := by
      apply integral_mono_ae (test_integrable (V t) hψ cw) iw
      exact (ae_restrict_mem d.opened.measurableSet).mono fun x hx =>
        mul_le_of_le_one_left (hw.fundamental.2.2.1 t ht x hx) (hb x).2
    rw [sub_zero]
    unfold F
    rw [← integral_sub (test_integrable (V t) hφ (Boundary.spatial_slice hv ht).continuousOn)
      (test_integrable (V t) hφ cw)]
    refine (norm_integral_le_of_norm_le ((iv.sub iw).const_mul C) ?_).trans ?_
    · filter_upwards [ae_restrict_mem d.opened.measurableSet] with x hx
      rw [← mul_sub,norm_mul,Real.norm_of_nonneg (sub_nonneg.mpr (hle t ht x hx))]
      exact mul_le_mul_of_nonneg_right (hC x) (sub_nonneg.mpr (hle t ht x hx))
    · simp only [integral_const_mul, Pi.sub_apply, integral_sub iv iw]
      exact mul_le_mul_of_nonneg_left (sub_le_sub mv hψw) hc
  simpa only [sub_add_cancel,zero_add,F] using hd.add (hw.fundamental.2.2.2 φ hφ)

theorem exists_limit : result := by
  intro M g q a b hab hg V D u d hu
  choose v hv he hl using local_limit hab hg d hu
  let k (t : ℝ) (x : M) := limUnder atTop (fun j => (D j).indicator (u j t) x)
  have eq (i t) (ht : t ∈ Ico a b) (x) (hx : x ∈ D i) : k t x = v i t x :=
    ((hl i t ht).1 x hx).limUnder_eq
  have cover (x : M) : ∃ i, x ∈ D i := by
    obtain ⟨i,hi⟩ := (d.covers {x} isCompact_singleton).exists
    exact ⟨i,hi (mem_singleton x)⟩
  have lim (t) (ht : t ∈ Ico a b) (x : M) :
      Tendsto (fun j => (D j).indicator (u j t) x) atTop (𝓝 (k t x)) := by
    obtain ⟨i,hx⟩ := cover x
    rw [eq i t ht x hx]
    exact (hl i t ht).1 x hx
  have lower (i t) (ht : t ∈ Ico a b) (x) (hx : x ∈ D i) : u i t x ≤ v i t x := by
    apply ge_of_tendsto ((hl i t ht).1 x hx)
    filter_upwards [eventually_ge_atTop i] with j hj
    exact (indicator_of_mem hx (u i t)).symm.le.trans (increasing d hg hu ht x hj)
  refine ⟨k,⟨?_,?_,?_,?_⟩,lim⟩
  · rintro ⟨t,x⟩ ⟨ht,_⟩
    obtain ⟨i,hx⟩ := cover x
    have hs : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, ℝ) ∞
        (Function.uncurry k) (Ico a b ×ˢ D i) (t,x) :=
      (hv i (t,x) ⟨ht,hx⟩).congr (fun z hz => eq i z.1 hz.1 z.2 hz.2) (eq i t ht x hx)
    apply hs.mono_of_mem_nhdsWithin
    have h : ∀ᶠ z : ℝ × M in 𝓝 (t,x), z.2 ∈ D i :=
      (continuous_snd.tendsto (t,x)).eventually ((d.domain i).opened.eventually_mem hx)
    filter_upwards [self_mem_nhdsWithin, h.filter_mono nhdsWithin_le_nhds] with z hz hz'
    exact ⟨hz.1,hz'⟩
  · intro t ht x _
    obtain ⟨i,hx⟩ := cover x
    have germ : k t =ᶠ[𝓝 x] v i t :=
      ((d.domain i).opened.eventually_mem hx).mono (eq i t ht)
    rw [SmoothData.Interior.laplacian_germ (g t) germ, eq i t ht x hx]
    exact (he i t ht x hx).congr (fun r hr => eq i r hr x hx) (eq i t ht x hx)
  · intro t ht x _
    exact ge_of_tendsto (lim t ht x) (Eventually.of_forall fun j =>
      indicator_nonneg ((hu j).fundamental.2.2.1 t ht) x)
  · intro φ hφ
    obtain ⟨i,hsub⟩ := (d.covers (tsupport φ) hφ.2.1).exists
    have htest : Test (D i) φ := ⟨hφ.1,hφ.2.1,hsub⟩
    apply (terminal hab (d.domain i) (hu i) (hv i) (lower i)
      (fun t ht => (hl i t ht).2) htest).congr'
    filter_upwards [Ico_mem_nhdsLT hab] with t ht
    rw [← test_integral (subset_univ _) htest]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (d.domain i).opened.measurableSet] with x hx
    rw [eq i t ht x hx]

end IndexGeometry.GEO12.DirichletExhaustionLimit
