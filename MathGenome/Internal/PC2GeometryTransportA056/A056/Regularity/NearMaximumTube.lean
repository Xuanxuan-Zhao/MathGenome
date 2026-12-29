import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.NearMaximumTube
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.AN18_D03_TANGENT_CONE
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.TranslationSpine
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

open MeasureTheory Filter Topology Metric
open scoped ENNReal
namespace A056.Varifold

private lemma extendPlane {N k : ℕ} (L : Submodule ℝ (E N))
    (h : Module.finrank ℝ L ≤ k) (hk : k ≤ N) :
    ∃ P : Submodule ℝ (E N), Module.finrank ℝ P = k ∧ L ≤ P := by
  induction k, h using Nat.le_induction with
  | base => exact ⟨L, rfl, le_rfl⟩
  | succ k _ ih =>
    obtain ⟨P, hp, hl⟩ := ih (Nat.le_of_succ_le hk)
    have hv : ∃ v, v ∉ P := by
      by_contra! hall
      have he : P = ⊤ := top_unique (fun x _ => hall x)
      have hNk : N = k := by
        calc
          N = Module.finrank ℝ (E N) := finrank_euclideanSpace_fin.symm
          _ = Module.finrank ℝ P := by rw [he, finrank_top]
          _ = k := hp
      exact (Nat.lt_irrefl k) (hk.trans_eq hNk)
    obtain ⟨v, hv⟩ := hv
    exact ⟨_, (Submodule.finrank_sup_span_singleton hv).trans (congrArg Nat.succ hp),
      hl.trans le_sup_left⟩

theorem nearMaximumTube : NearMaximumTubeSpec.statement := by
  intro N m U V hm hi H hH p hp hloc k hk a ha δ hδ
  obtain ⟨⟨a, ha, rfl⟩, hstr⟩ := ha
  by_contra! bad
  obtain ⟨e, _, he, ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose r hr hre hbad using fun i => bad (e i) (he i)
  have hr0 : Tendsto r atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun i => (hr i).le) hre
  have tc := tangentCone V hm hi H hH p hp hloc a ha
  obtain ⟨φ, C, hφ, hc, hn, hs, hint, hcone, hmass⟩ := (tc r hr hr0).1
  have htang : V.IsTangentCone a.val C :=
    ⟨⟨a.property, r ∘ φ, fun i => hr (φ i), hr0.comp hφ.tendsto_atTop, hc⟩, hcone⟩
  obtain ⟨P, hP, hL⟩ := extendPlane _ (hstr C htang) (hk.trans V.property.2.1)
  choose x hx hd hout using fun i => hbad (φ i) P hP
  let y := fun i => η a.val (r (φ i)) (x i)
  have hy : ∀ i, y i ∈ closedBall (0 : E N) 1 := by
    intro i
    rw [mem_closedBall, dist_zero_right]
    unfold y η
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hr _).le),
      inv_mul_le_iff₀ (hr _), mul_one, ← dist_eq_norm]
    exact (mem_ball.mp (hx i)).le
  obtain ⟨b, _, ψ, hψ, hb⟩ := (isCompact_closedBall (0 : E N) 1).tendsto_subseq hy
  have hj := hφ.tendsto_atTop.comp hψ.tendsto_atTop
  have hsub : V.RescalesTo a.val (r ∘ φ ∘ ψ) (fun i => hr (φ (ψ i))) C :=
    ⟨fun f => hψ.tendsto_atTop.eventually (hc.1 f),
     fun f => (hc.2 f).comp hψ.tendsto_atTop⟩
  have upper := (tc _ _ (hr0.comp hj)).2 C hsub _ _ hb
  have he0 : Tendsto (fun i => ENNReal.ofReal (e (φ (ψ i)))) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal (ht.comp hj)
  have lower : Tendsto (fun i => V.theta a.val - ENNReal.ofReal (e (φ (ψ i))))
      atTop (𝓝 (V.theta a.val)) := by
    simpa only [tsub_zero] using ENNReal.Tendsto.sub
      (tendsto_const_nhds (x := V.theta a.val)) he0 (Or.inr ENNReal.zero_ne_top)
  have hle : V.theta a.val ≤ C.theta b := by
    refine lower.limsup_eq.symm.le.trans ((limsup_le_limsup ?_).trans upper)
    filter_upwards with i
    simp only [Function.comp_apply, y, η, smul_inv_smul₀ (hr _).ne', add_sub_cancel]
    exact hd (ψ i)
  have hzero : C.theta 0 = V.theta a.val := by
    apply Tendsto.limUnder_eq
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with t (ht' : 0 < t)
    rw [C.densityRatio_massRatio _ _ ht', massRatio, hmass t ht',
      ENNReal.mul_div_cancel_right (pow_ne_zero _ (ENNReal.ofReal_pos.mpr ht').ne')
        (ENNReal.pow_ne_top ENNReal.ofReal_ne_top),
      ENNReal.mul_div_cancel_right (ω_pos m).ne' (ω_lt_top m).ne]
  have sp := (translation_spine C hm hn hs hint hcone).1
  have hmem : b ∈ C.spine :=
    ⟨⟨_, (sp 0).1⟩, ⟨_, (sp b).1⟩, le_antisymm (sp b).2.2.1 (hzero.le.trans hle)⟩
  have hbP : b ∈ P := hL (Submodule.subset_span hmem)
  obtain ⟨i, hi⟩ := (hb.eventually (ball_mem_nhds b hδ)).exists
  exact (hout (ψ i) b hbP).not_gt (mem_ball.mp hi)

end A056.Varifold
