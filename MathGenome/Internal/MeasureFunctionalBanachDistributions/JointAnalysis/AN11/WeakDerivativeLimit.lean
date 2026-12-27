import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.WeakDerivativeLimit
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.VectorSobolev
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.C06_03
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.C06_04
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.PartIV.VectorLpReflexive
import Mathlib.Analysis.Normed.Module.HahnBanach

noncomputable section
open TopologicalSpace MeasureTheory P102.U4 Filter
open scoped ENNReal Topology
open ExpandedFA.P1 C12DualPairSpec C04CanonicalMap.Spec
namespace JointAnalysis.AN11

private abbrev wt (𝕜 E : Type) [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] :=
  DualPairTopologyValue 𝕜 E (E →L[𝕜] 𝕜) (topDualPairing 𝕜 E)

private theorem properReflexive (𝕜 E : Type) [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [ProperSpace E] : IsReflexiveValue 𝕜 E := by
  apply (AN07.C06_03.reflexive_iff_weakCompact_unitBall 𝕜 E).mpr
  have ht : (inferInstance : TopologicalSpace E) ≤ (wt 𝕜 E) :=
    (dualPairTopology_coarsest 𝕜 E _ (topDualPairing 𝕜 E) _).mp fun g => g.continuous
  have hi : @Continuous E E _ (wt 𝕜 E) id := continuous_id_iff_le.mpr ht
  have hc : IsCompact {x : E | ‖x‖ ≤ 1} := by
    simpa only [Metric.closedBall, dist_zero_right] using isCompact_closedBall (0 : E) 1
  simpa only [Set.image_id] using @IsCompact.image E E _ (wt 𝕜 E) _ _ hc hi

private theorem weakLimit (𝕜 : Type) {E : Type} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [CompleteSpace E] (hr : IsReflexiveValue 𝕜 E)
    (l : Ultrafilter ℕ) (x : ℕ → E) (C : ℝ) (h : ∀ n, ‖x n‖ ≤ C) :
    ∃ y : E, ∀ g : E →L[𝕜] 𝕜, Tendsto (fun n => g (x n)) l (𝓝 (g y)) := by
  have hc : @IsCompact E (wt 𝕜 E) {z : E | ‖z‖ ≤ C} := by
    apply AN07.C06_03.weakCompact_of_bounded_closed 𝕜 E hr
    · simpa only [Metric.closedBall, dist_zero_right] using Metric.isBounded_closedBall (x := (0 : E)) (r := C)
    · simpa only [sub_zero] using C12NormLsc.weak_closed_balls 𝕜 E 0 C
  obtain ⟨y, _, hy⟩ := @IsCompact.ultrafilter_le_nhds E (wt 𝕜 E) _ hc (l.map x)
    (le_principal_iff.mpr (show ∀ᶠ n in (l : Filter ℕ), ‖x n‖ ≤ C from Eventually.of_forall h))
  refine ⟨y, fun g => ?_⟩
  have hg : @Continuous E 𝕜 (wt 𝕜 E) _ g :=
    (dualPairTopology_coarsest 𝕜 E _ (topDualPairing 𝕜 E) (wt 𝕜 E)).mpr le_rfl g
  exact (@Continuous.tendsto E 𝕜 (wt 𝕜 E) _ _ hg y).comp (show Tendsto x l (@nhds E (wt 𝕜 E) y) from hy)

/-- A common ultrafilter along a sequence realizing the liminf gives simultaneous
weak limits. Norming functionals recover the sum bound without losing a factor. -/
private theorem familyLimit (𝕜 : Type) {E I : Type} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [CompleteSpace E] [Fintype I] (hr : IsReflexiveValue 𝕜 E)
    (x : ℕ → I → E) (i₀ : I) (f : E) (hf : Tendsto (fun n => x n i₀) atTop (𝓝 f))
    (hb : ∃ C : ℝ, ∀ n, ∑ i, ‖x n i‖ ≤ C) :
    ∃ (y : I → E) (l : Filter ℕ), l.NeBot ∧ y i₀ = f ∧
      (∀ i (g : E →L[𝕜] 𝕜), Tendsto (fun n => g (x n i)) l (𝓝 (g (y i)))) ∧
      ∑ i, ‖y i‖ ≤ liminf (fun n => ∑ i, ‖x n i‖) atTop := by
  obtain ⟨C, hC⟩ := hb
  let a := fun n => ∑ i, ‖x n i‖
  have hu : IsBoundedUnder (· ≤ ·) atTop a := ⟨C, eventually_map.mpr (Eventually.of_forall hC)⟩
  have hd : IsBoundedUnder (· ≥ ·) atTop a :=
    ⟨0, eventually_map.mpr (Eventually.of_forall fun n => Finset.sum_nonneg fun _ _ => norm_nonneg _)⟩
  obtain ⟨s, hs, ht⟩ := exists_seq_tendsto_liminf hu.isCoboundedUnder_ge hd
  let l := Ultrafilter.of (map s atTop)
  have hl : (l : Filter ℕ) ≤ map s atTop := Ultrafilter.of_le _
  have ha : Tendsto a l (𝓝 (liminf a atTop)) :=
    (tendsto_map'_iff.mpr hs).mono_left hl
  choose y hy using fun i => weakLimit 𝕜 hr l (fun n => x n i) C fun n =>
    le_trans (Finset.single_le_sum (f := fun j => ‖x n j‖)
      (fun j _ => norm_nonneg _) (Finset.mem_univ i)) (hC n)
  refine ⟨y, l, inferInstance, ?_, hy, ?_⟩
  · obtain ⟨g, _, hg⟩ := exists_dual_vector'' 𝕜 (y i₀ - f)
    have he := tendsto_nhds_unique (hy i₀ g)
      ((g.continuous.tendsto f).comp (hf.mono_left (hl.trans ht)))
    rw [map_sub, he, sub_self] at hg
    exact sub_eq_zero.mp (norm_eq_zero.mp (RCLike.ofReal_eq_zero.mp hg.symm))
  · choose g hg hval using fun i => exists_dual_vector'' 𝕜 (y i)
    have hlim : Tendsto (fun n => ∑ i, ‖g i (x n i)‖) l (𝓝 (∑ i, ‖y i‖)) := by
      apply tendsto_finsetSum
      intro i _
      simpa only [hval, RCLike.norm_ofReal, abs_norm] using (hy i (g i)).norm
    apply le_of_tendsto_of_tendsto hlim ha
    exact Eventually.of_forall fun n => Finset.sum_le_sum fun i _ =>
      ((g i).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (hg i))

variable {d m k : ℕ} {Ω : Opens (Space d)} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The two sides of every test equation converge along the same filter. -/
private theorem graphLimit {𝕜 : Type} [RCLike 𝕜] (u : ℕ → Sobolev 𝕜 Ω m p)
    (y : SobolevIndex d m → DomainLp 𝕜 Ω p) (l : Filter ℕ) [l.NeBot]
    (hy : ∀ α (g : DomainLp 𝕜 Ω p →L[𝕜] 𝕜),
      Tendsto (fun n => g (sobolevDerivative (u n) α)) l (𝓝 (g (y α)))) :
    ∃ v : Sobolev 𝕜 Ω m p, ∀ α, sobolevDerivative v α = y α := by
  refine ⟨⟨WithLp.toLp 1 y, ?_⟩, fun _ => rfl⟩
  apply (mem_sobolevSubmodule_iff Ω m p _).mpr
  intro α φ
  apply tendsto_nhds_unique (hy α (lpTestPairing Ω p φ))
  have h := (hy (zeroSobolevIndex d m)
    (lpTestPairing Ω p (testPartialWord Ω (α.val.sort (· ≤ ·)) φ))).const_mul
      ((-1 : 𝕜) ^ α.val.card)
  exact h.congr' (Eventually.of_forall fun n =>
    ((mem_sobolevSubmodule_iff Ω m p _).mp (u n).property α φ).symm)

theorem scalarDerivativeLimit : Expected.scalarDerivativeLimit := by
  intro d m 𝕜 _ Ω p _ hp hfin u f hf hb
  let : ProperSpace 𝕜 := FiniteDimensional.proper_rclike 𝕜 𝕜
  have hr := ExpandedFA.PartIV.VectorLpReflexive.lp_reflexive 𝕜 (properReflexive 𝕜 𝕜)
    (volume.restrict (Ω : Set (Space d))) p hp hfin
  simp only [sobolev_norm Ω m p] at hb ⊢
  obtain ⟨y, l, hl, h0, hy, hb'⟩ := familyLimit 𝕜 hr (fun n => sobolevDerivative (u n))
    (zeroSobolevIndex d m) f hf hb
  obtain ⟨v, hv⟩ := graphLimit u y l hy
  refine ⟨v, (hv _).trans h0, ?_⟩
  simpa only [hv] using hb'


private abbrev VClass {d : ℕ} (k : ℕ) (Ω : Opens (Space d)) (p : ℝ≥0∞) :=
  Lp (Space k) p (volume.restrict (Ω : Set (Space d)))

/-- Bundle before extracting limits to retain the Euclidean norm inside Lᵖ. -/
private def bundle (u : VectorSobolev k Ω m p) (α : SobolevIndex d m) : VClass k Ω p :=
  (vectorDerivative_memLp u α).toLp (vectorDerivative u α)

private theorem bundle_ae (u : VectorSobolev k Ω m p) (α : SobolevIndex d m) :
    ⇑(bundle u α) =ᵐ[volume.restrict (Ω : Set (Space d))] vectorDerivative u α :=
  (vectorDerivative_memLp u α).coeFn_toLp

private theorem norm_bundle (u : VectorSobolev k Ω m p) :
    vectorSobolevNorm u = ∑ α, ‖bundle u α‖ := by
  simp only [bundle, Lp.norm_toLp]

private def coord (Ω : Opens (Space d)) (p : ℝ≥0∞) [Fact (1 ≤ p)] (i : Fin k) :
    VClass k Ω p →L[ℝ] DomainLp ℝ Ω p :=
  (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin k => ℝ) i).compLpL p _

private theorem coord_ae (v : VClass k Ω p) (i : Fin k) :
    ⇑(coord Ω p i v) =ᵐ[volume.restrict (Ω : Set (Space d))] fun x => v x i :=
  (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin k => ℝ) i).coeFn_compLp v

private theorem coord_bundle (u : VectorSobolev k Ω m p) (α : SobolevIndex d m) (i : Fin k) :
    coord Ω p i (bundle u α) = sobolevDerivative (u i) α := by
  apply Lp.ext
  exact (coord_ae _ i).trans ((bundle_ae u α).mono fun x hx =>
    congrArg (fun z : Space k => z i) hx)

private theorem coord_ext {v w : VClass k Ω p}
    (h : ∀ i, coord Ω p i v = coord Ω p i w) : v = w := by
  apply Lp.ext
  have ha : ∀ i, ∀ᵐ x ∂volume.restrict (Ω : Set (Space d)), v x i = w x i := by
    intro i
    have hv := coord_ae v i
    rw [h i] at hv
    exact hv.symm.trans (coord_ae w i)
  filter_upwards [ae_all_iff.mpr ha] with x hx
  exact PiLp.ext hx

theorem vectorDerivativeLimit : Expected.vectorDerivativeLimit := by
  intro d k m Ω p _ hp hfin u f hf hb
  let μ := volume.restrict (Ω : Set (Space d))
  let z := zeroSobolevIndex d m
  have hr := ExpandedFA.PartIV.VectorLpReflexive.lp_reflexive ℝ
    (properReflexive ℝ (Space k)) μ p hp hfin
  have ht : Tendsto (fun n => bundle (u n) z) atTop (𝓝 f) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mpr
    exact hf.congr fun n => eLpNorm_congr_ae ((bundle_ae (u n) z).symm.sub
      (Filter.EventuallyEq.rfl : ⇑f =ᵐ[μ] ⇑f))
  change ∃ C : ℝ, ∀ n, vectorSobolevNorm (u n) ≤ C at hb
  simp only [norm_bundle] at hb
  obtain ⟨y, l, hl, h0, hy, hle⟩ := familyLimit ℝ hr (fun n => bundle (u n)) z f ht hb
  have hs (i : Fin k) : ∃ v : Sobolev ℝ Ω m p,
      ∀ α, sobolevDerivative v α = coord Ω p i (y α) := by
    apply graphLimit (fun n => u n i) _ l
    intro α g
    have h := hy α (g.comp (coord Ω p i))
    exact h.congr fun n => congrArg g (coord_bundle (u n) α i)
  choose v hv using hs
  have he (α) : bundle v α = y α := by
    apply coord_ext
    intro i
    rw [coord_bundle, hv]
  refine ⟨v, ?_, ?_⟩
  · have h := bundle_ae v z
    rw [he, h0] at h
    exact h.symm
  · change vectorSobolevNorm v ≤ liminf (fun n => vectorSobolevNorm (u n)) atTop
    simpa only [norm_bundle, he] using hle

end JointAnalysis.AN11
