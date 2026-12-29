import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTWeakControls
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.WeakDual

open MeasureTheory Filter Set
open scoped Topology RealInnerProductSpace
namespace A056.Transport
noncomputable section

variable {μ : Measure ℝ} {u : ℕ → ℝ → ℝ} {a : ℝ → ℝ}

private def Tests (μ : Measure ℝ) (u : ℕ → ℝ → ℝ) (a : ℝ → ℝ) : Prop :=
  ∀ v : ℝ → ℝ, MemLp v 2 μ →
    Tendsto (fun n => ∫ t, u n t * v t ∂μ) atTop (𝓝 (∫ t, a t * v t ∂μ))

private lemma pairing {v : ℝ → ℝ} (ha : MemLp a 2 μ) (hv : MemLp v 2 μ) :
    ⟪ha.toLp a, hv.toLp v⟫ = ∫ t, a t * v t ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ha.coeFn_toLp, hv.coeFn_toLp] with t h k
  rw [Real.inner_apply, h, k]

private lemma extractTests [SigmaFinite μ] (hu : ∀ n, MemLp (u n) 2 μ)
    (hb : ∃ C : ℝ, ∀ n, (∫ t, u n t ^ 2 ∂μ) ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ a, MemLp a 2 μ ∧ Tests μ (u ∘ φ) a := by
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  obtain ⟨C, hC⟩ := hb
  let D := InnerProductSpace.toDual ℝ (Lp ℝ 2 μ)
  let x := fun n => (hu n).toLp (u n)
  let y := fun n => StrongDual.toWeakDual (D (x n))
  have hy : ∀ n, y n ∈ WeakDual.toStrongDual ⁻¹'
      Metric.closedBall (0 : StrongDual ℝ (Lp ℝ 2 μ)) (Real.sqrt C) := by
    intro n
    change D (x n) ∈ Metric.closedBall 0 _
    rw [Metric.mem_closedBall, dist_zero_right, D.norm_map]
    apply Real.le_sqrt_of_sq_le
    rw [← real_inner_self_eq_norm_sq, pairing (hu n) (hu n)]
    simpa only [sq] using hC n
  obtain ⟨z, _, φ, hφ, hz⟩ :=
    WeakDual.isSeqCompact_closedBall ℝ (Lp ℝ 2 μ) 0 (Real.sqrt C) hy
  obtain ⟨b, hb⟩ := D.surjective (WeakDual.toStrongDual z)
  refine ⟨φ, hφ, b, (Lp.memLp b), ?_⟩
  intro v hv
  have h := ((WeakDual.eval_continuous (𝕜 := ℝ) (hv.toLp v)).tendsto z).comp hz
  change Tendsto (fun n => ⟪x (φ n), hv.toLp v⟫) atTop
    (𝓝 (WeakDual.toStrongDual z (hv.toLp v))) at h
  rw [← hb] at h
  change Tendsto _ _ (𝓝 ⟪b, hv.toLp v⟫) at h
  have e := pairing (Lp.memLp b) hv
  rw [Lp.toLp_coeFn] at e
  simp only [x, pairing, e, Function.comp_apply] at h ⊢
  exact h

private lemma testOn {s : Set ℝ} (hs : MeasurableSet s) (h : Tests μ u a)
    (v : ℝ → ℝ) (hv : MemLp v 2 (μ.restrict s)) :
    Tendsto (fun n => ∫ t in s, u n t * v t ∂μ) atTop (𝓝 (∫ t in s, a t * v t ∂μ)) := by
  have e (f : ℝ → ℝ) : (∫ t, f t * s.indicator v t ∂μ) = ∫ t in s, f t * v t ∂μ := by
    rw [← integral_indicator hs]
    simp only [indicator_mul_right]
  simpa only [e] using h _ ((memLp_indicator_iff_restrict hs.nullMeasurableSet).mpr hv)

private lemma sets (h : Tests μ u a) (s : Set ℝ) (hs : MeasurableSet s) (hf : μ s < ⊤) :
    Tendsto (fun n => ∫ t in s, u n t ∂μ) atTop (𝓝 (∫ t in s, a t ∂μ)) := by
  have : IsFiniteMeasure (μ.restrict s) := ⟨by simpa using hf⟩
  simpa using testOn hs h (fun _ => 1) (memLp_const 1)

private lemma finiteInt (ha : MemLp a 2 μ) (s : Set ℝ) (_ : MeasurableSet s)
    (hf : μ s < ⊤) : IntegrableOn a s μ := by
  have : IsFiniteMeasure (μ.restrict s) := ⟨by simpa using hf⟩
  exact (ha.restrict s).integrable (by norm_num)

private lemma finishLimit [SigmaFinite μ] (hu : ∀ n, MemLp (u n) 2 μ)
    (hp : ∀ n, ∀ᵐ t ∂μ, 0 ≤ u n t)
    (hb : ∃ C : ℝ, ∀ n, (∫ t, u n t ^ 2 ∂μ) ≤ C)
    (ha : MemLp a 2 μ) (h : Tests μ u a) : WeakControlLimit μ u a := by
  refine ⟨ha, ?_, h, sets h, ?_⟩
  · apply ae_nonneg_of_forall_setIntegral_nonneg_of_sigmaFinite (finiteInt ha)
    intro s hs hf
    exact ge_of_tendsto (sets h s hs hf) (Eventually.of_forall fun n =>
      integral_nonneg_of_ae (ae_restrict_of_ae (hp n)))
  intro s hs
  obtain ⟨C, hC⟩ := hb
  have bound : IsBoundedUnder (· ≤ ·) atTop (fun n => ∫ t in s, u n t ^ 2 ∂μ) :=
    ⟨C, eventually_map.mpr <| Eventually.of_forall fun n => (integral_mono_measure (Measure.restrict_le_self)
      (Eventually.of_forall fun t => sq_nonneg (u n t)) (hu n).integrable_sq).trans (hC n)⟩
  by_contra! bad
  obtain ⟨r, hlow, hr⟩ := exists_between bad
  apply hlow.not_ge
  apply le_liminf_of_le bound.isCoboundedUnder_ge
  have ht := testOn hs h a (ha.restrict s)
  simp only [← sq] at ht
  filter_upwards [ht.eventually (Ioi_mem_nhds (show
    (r + (∫ t in s, a t ^ 2 ∂μ)) / 2 < ∫ t in s, a t ^ 2 ∂μ by linarith))] with n hn
  have i : Integrable (fun t => u n t * a t) (μ.restrict s) :=
    ((hu n).integrable_mul ha).restrict
  have k := integral_mono (i.const_mul 2)
    (((hu n).integrable_sq.restrict (s := s)).add ha.integrable_sq.restrict)
    (show (fun t => 2 * (u n t * a t)) ≤ _ from fun t => by
      simp only [Pi.add_apply]
      nlinarith [sq_nonneg (u n t - a t)])
  simp only [Pi.add_apply] at k
  rw [integral_const_mul, integral_add (hu n).integrable_sq.restrict ha.integrable_sq.restrict] at k
  linarith


theorem weakControls : Specs.weakControls := by
  intro S u hu hp hb
  obtain ⟨φ, hφ, a, ha, h⟩ := extractTests hu hb
  obtain ⟨C, hc⟩ := hb
  exact ⟨φ, hφ, a, finishLimit (fun n => hu (φ n)) (fun n => hp (φ n))
    ⟨C, fun n => hc (φ n)⟩ ha h⟩



/-- Diagonalize successive extractions. Each tail lies arbitrarily far
along the corresponding extracted sequence. -/
private lemma diagonal (P : ℕ → (ℕ → ℕ) → Prop)
    (step : ∀ k ψ, ∃ θ : ℕ → ℕ, StrictMono θ ∧ P k (ψ ∘ θ)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, ∃ ψ, P k ψ ∧
      ∀ N : ℕ, ∀ᶠ n in atTop, ∃ j ≥ N, φ n = ψ j := by
  choose θ inc good using step
  let seq : ℕ → ℕ → ℕ := Nat.rec id (fun k ψ => ψ ∘ θ k ψ)
  have succ (k j : ℕ) : seq (k+1) j = seq k (θ k (seq k) j) := rfl
  have mono (k : ℕ) : StrictMono (seq k) := by
    induction k with
    | zero => exact strictMono_id
    | succ k ih => exact ih.comp (inc k _)
  refine ⟨fun n => seq n n, strictMono_nat_of_lt_succ ?_, ?_⟩
  · intro n
    rw [succ]
    exact mono n ((Nat.lt_succ_self n).trans_le ((inc n _).id_le _))
  intro k
  refine ⟨seq (k+1), good k _, ?_⟩
  have tail (n : ℕ) (hn : k+1 ≤ n) : ∀ i, ∃ j ≥ i, seq n i = seq (k+1) j := by
    induction n, hn using Nat.le_induction with
    | base => exact fun i => ⟨i, le_rfl, rfl⟩
    | succ n _ ih =>
      intro i
      obtain ⟨j, hj, e⟩ := ih (θ n (seq n) i)
      exact ⟨j, ((inc n _).id_le i).trans hj, e⟩
  intro N
  filter_upwards [eventually_ge_atTop (k+1), eventually_ge_atTop N] with n h h'
  obtain ⟨j, hj, e⟩ := tail n h n
  exact ⟨j, h'.trans hj, e⟩


private abbrev horizon (T : ℝ) := volume.restrict (Icc 0 T)

private lemma shorter {T R : ℝ} (le : T ≤ R)
    (h : MemLp a 2 (horizon R) ∧ Tests (horizon R) u a) :
    MemLp a 2 (horizon T) ∧ Tests (horizon T) u a := by
  have e : horizon T = (horizon R).restrict (Icc 0 T) :=
    (Measure.restrict_restrict_of_subset (Icc_subset_Icc_right le)).symm
  rw [e]
  exact ⟨h.1.restrict _, testOn measurableSet_Icc h.2⟩

private lemma glue (b : ℕ → ℝ → ℝ)
    (h : ∀ k, MemLp (b k) 2 (horizon k) ∧ Tests (horizon k) u (b k)) :
    ∃ a, ∀ T : ℝ, MemLp a 2 (horizon T) ∧ Tests (horizon T) u a := by
  have agree (k m : ℕ) (hm : m ≤ k) : b m =ᵐ[horizon m] b k := by
    have hk := shorter (T := (m : ℝ)) (by exact_mod_cast hm) (h k)
    exact ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (finiteInt (h m).1)
      (finiteInt hk.1) fun s hs hf =>
        tendsto_nhds_unique (sets (h m).2 s hs hf) (sets hk.2 s hs hf)
  let a := fun t : ℝ => b ⌈t⌉₊ t
  have ha (k : ℕ) : b k =ᵐ[horizon k] a := by
    have allm : ∀ᵐ t : ℝ, ∀ m : ℕ, m ≤ k → t ∈ Icc (0 : ℝ) m → b m t = b k t := by
      refine ae_all_iff.mpr fun m => ae_all_iff.mpr fun hm => ?_
      exact (ae_restrict_iff' measurableSet_Icc).mp (agree k m hm)
    apply (ae_restrict_iff' measurableSet_Icc).mpr
    filter_upwards [allm] with t ht htk
    exact (ht ⌈t⌉₊ (Nat.ceil_le.mpr htk.2) ⟨htk.1, Nat.le_ceil t⟩).symm
  refine ⟨a, fun T => shorter (Nat.le_ceil T) ?_⟩
  let k := ⌈T⌉₊
  refine ⟨MemLp.ae_eq (ha k) (h k).1, ?_⟩
  intro v hv
  have e : (∫ t, b k t * v t ∂horizon k) = ∫ t, a t * v t ∂horizon k := by
    apply integral_congr_ae
    filter_upwards [ha k] with t ht
    rw [ht]
  exact e ▸ (h k).2 v hv

theorem localWeakControls : Specs.localWeakControls := by
  intro u hu hp hb
  let P := fun (k : ℕ) (ψ : ℕ → ℕ) =>
    ∃ a, MemLp a 2 (horizon k) ∧ Tests (horizon k) (u ∘ ψ) a
  have step (k : ℕ) (ψ : ℕ → ℕ) : ∃ θ : ℕ → ℕ, StrictMono θ ∧ P k (ψ ∘ θ) := by
    obtain ⟨C, hC⟩ := hb k (Nat.cast_nonneg k)
    exact extractTests (u := u ∘ ψ) (fun n => hu k (Nat.cast_nonneg k) (ψ n))
      ⟨C, fun n => hC (ψ n)⟩
  obtain ⟨φ, hφ, tail⟩ := diagonal P step
  have limits (k : ℕ) : P k φ := by
    obtain ⟨ψ, ⟨a, ha, test⟩, sub⟩ := tail k
    refine ⟨a, ha, ?_⟩
    intro v hv
    apply tendsto_def.mpr
    intro s hs
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((test v hv).eventually hs)
    filter_upwards [sub N] with n hn
    obtain ⟨j, hj, e⟩ := hn
    simp only [mem_preimage, Function.comp_apply, e]
    exact hN j hj
  unfold P at limits
  choose b h using limits
  obtain ⟨a, h⟩ := glue b h
  refine ⟨φ, hφ, a, fun T hT => ?_⟩
  obtain ⟨C, hC⟩ := hb T hT
  exact finishLimit (fun n => hu T hT (φ n)) (fun n => hp T hT (φ n))
    ⟨C, fun n => hC (φ n)⟩ (h T).1 (h T).2

end
end A056.Transport
