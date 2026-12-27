import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.FlatTrace
import MathGenome.Internal.HarmonicAnalysis01.AN06.Interpolation.RealLebesgueInterpolation
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.PositiveJetLift
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.FlatJets
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.BandBounds
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.C06_01

noncomputable section
open P102.U4 P102.Trace MeasureTheory Filter
open Specs.AN06.Fourier Specs.FourierAN06.Scales
open scoped ENNReal Topology
namespace JointAnalysis.AN11
open Expected

variable {n m : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

def normalDerivativeCLM (j : Fin m) :
    Sobolev ℂ (halfSpace n) m p →L[ℂ] HalfSobolev n ℂ p where
  toFun := normalDerivative j
  map_add' u v := by
    apply P102.U4.sobolevUnderlying_injective
    change sobolevUnderlying _ = sobolevUnderlying (normalDerivative j u) +
      sobolevUnderlying (normalDerivative j v)
    rw [normalDerivative_underlying, normalDerivative_underlying, normalDerivative_underlying]
    rfl
  map_smul' c u := by
    apply P102.U4.sobolevUnderlying_injective
    change sobolevUnderlying _ = c • sobolevUnderlying (normalDerivative j u)
    rw [normalDerivative_underlying, normalDerivative_underlying]
    rfl
  cont := by
    apply continuous_induced_rng.mpr
    refine (PiLp.continuous_toLp 1 (fun _ : SobolevIndex (n+1) 1 => DomainLp ℂ (halfSpace n) p)).comp (f := fun u : Sobolev ℂ (halfSpace n) m p => (normalDerivative j u).val.ofLp) ?_
    apply continuous_pi
    intro α
    have h : (α.val + (normalIndex n j).val).card ≤ m := by
      have ha := α.property
      simp only [Multiset.card_add, normalIndex, normalIndexValue, Multiset.card_replicate]
      omega
    let β : SobolevIndex (n+1) m := ⟨_, h⟩
    have he (u : Sobolev ℂ (halfSpace n) m p) :
        sobolevDerivative (normalDerivative j u) α = sobolevDerivative u β := by
      symm
      apply P102.U4.sobolev_derivative_unique
      rw [normalDerivative_underlying, ← P102.U4.sobolev_derivative_distribution,
        ← derivative_add]
      exact P102.U4.sobolev_derivative_distribution _ _ _ u β
    change Continuous fun u : Sobolev ℂ (halfSpace n) m p =>
      sobolevDerivative (normalDerivative j u) α
    simp_rw [he]
    exact ((PiLp.proj (𝕜 := ℂ) 1 _ β).comp
      (sobolevSubmodule ℂ (halfSpace n) m p).subtypeL).continuous

open ExpandedFA.PartIV.SharpTraceBound

def jetCoordinates (n : ℕ) : Space n ≃ᵐ Boundary n :=
  (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm.trans (ExpandedFA.PartIV.SharpTraceBound.boundaryCoordinates (Fin.last n))

theorem jetCoordinates_volume (n : ℕ) :
    MeasurePreserving (jetCoordinates n) volume volume :=
  (ExpandedFA.PartIV.SharpTraceBound.boundaryCoordinates_measurePreserving (Fin.last n)).comp
    ((PiLp.volume_preserving_toLp (Fin n)).symm (MeasurableEquiv.toLp 2 (Fin n → ℝ)))

theorem jetCoordinates_symm (z : Boundary n) :
    (jetCoordinates n).symm z = jetHorizontal (point n z 0) := by
  ext i
  simp [jetCoordinates, ExpandedFA.PartIV.SharpTraceBound.boundaryCoordinates, jetHorizontal, point, ACL.line,
    ExpandedFA.Sobolev.Lines.coordinateLine, MeasurableEquiv.piCongrLeft,
    finSuccAboveEquiv]

def jetReindex (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    BoundaryLp n ℂ p →L[ℂ] Lp ℂ p (volume : Measure (Space n)) :=
  (Lp.compMeasurePreservingₗᵢ ℂ (jetCoordinates n) (jetCoordinates_volume n)).toContinuousLinearMap

theorem jetReindex_ae (v : BoundaryLp n ℂ p) :
    (fun z => v z) =ᵐ[volume] fun z => jetReindex n p v (jetHorizontal (point n z 0)) := by
  have h : (fun x => jetReindex n p v x) =ᵐ[volume] v ∘ jetCoordinates n :=
    Lp.coeFn_compMeasurePreserving v (jetCoordinates_volume n)
  filter_upwards [((jetCoordinates_volume n).symm (jetCoordinates n)).quasiMeasurePreserving.ae h]
    with z hz
  rw [← jetCoordinates_symm]
  simpa only [Function.comp_apply, MeasurableEquiv.apply_symm_apply] using hz.symm

theorem jetReindex_block (r : InhomogeneousResolution n) (g : Tempered.Distribution n)
    (l : ℕ) (v : BoundaryLp n ℂ p)
    (hv : (fun z => v z) =ᵐ[volume] fun z =>
      inhomogeneousBlockFun r l g (jetHorizontal (point n z 0))) :
    Tempered.regularLp (jetReindex n p v) = inhomogeneousBlock r l g := by
  have h : (fun x => jetReindex n p v x) =ᵐ[volume] v ∘ jetCoordinates n :=
    Lp.coeFn_compMeasurePreserving v (jetCoordinates_volume n)
  have he : (fun x => jetReindex n p v x) =ᵐ[volume] blockFun (r.symbol l) g := by
    filter_upwards [h, (jetCoordinates_volume n).quasiMeasurePreserving.ae hv] with x hx hy
    rw [hx, Function.comp_apply, hy, ← jetCoordinates_symm, MeasurableEquiv.symm_apply_apply]
    rfl
  unfold inhomogeneousBlock
  rw [← FourierAN06.Scales.regularFunction_blockFun _ _
    (FourierAN06.Scales.blockFun_temperate _ _)]
  ext φ
  rw [AN06.Fourier.Tempered.regularLp_apply, AN06.Fourier.Tempered.regularFunction_apply]
  exact integral_congr_ae (he.mono fun x hx => congrArg (φ x * ·) hx)

theorem flatJet_hasSum (hp : p ≠ ∞)
    (T : HalfSobolev n ℂ p →L[ℂ] BoundaryLp n ℂ p) (hT : IsFlatTrace T)
    (j : Fin m) {u : ℕ → Sobolev ℂ (halfSpace n) m p} {v}
    (hu : HasSum u v) :
    HasSum (fun l => flatJet hp T hT j (u l)) (flatJet hp T hT j v) :=
  (T.comp (normalDerivativeCLM j)).hasSum hu

theorem positiveJet_reconstruct (hp : p ≠ ∞)
    (T : HalfSobolev n ℂ p →L[ℂ] BoundaryLp n ℂ p) (hT : IsFlatTrace T)
    (r : InhomogeneousResolution n) (g : Tempered.Distribution n)
    (j : Fin m) {u : ℕ → Sobolev ℂ (halfSpace n) m p} {v}
    (hu : HasSum u v)
    (hj : ∀ l, (fun z => flatJet hp T hT j (u l) z) =ᵐ[volume] fun z =>
      inhomogeneousBlockFun r l g (jetHorizontal (point n z 0))) :
    Tempered.regularLp (jetReindex n p (flatJet hp T hT j v)) = g := by
  have h := (Tempered.regularLp.comp (jetReindex n p)).hasSum (flatJet_hasSum hp T hT j hu)
  exact h.unique ((C06_01.inhomogeneousReconstruction r g).congr_fun
    (fun l => jetReindex_block r g l _ (hj l)))

def RepresentsJetTerm (r : InhomogeneousResolution n) (j : Fin m) (χ : ℝ → ℝ)
    (g : Tempered.Distribution n) (l : ℕ) (u : Sobolev ℂ (halfSpace n) m p) : Prop :=
  sobolevUnderlying u =ᵐ[volume.restrict (halfSpace n : Set (Space (n+1)))]
    jetSummand r j χ g l

theorem jetSeries_linear (r : InhomogeneousResolution n) (j : Fin m) (χ : ℝ → ℝ)
    (B : Submodule ℂ (Tempered.Distribution n))
    (u : B → ℕ → Sobolev ℂ (halfSpace n) m p)
    (hu : ∀ g l, RepresentsJetTerm r j χ g.val l (u g l))
    (hs : ∀ g, Summable (u g)) :
    ∃ L : B →ₗ[ℂ] Sobolev ℂ (halfSpace n) m p, ∀ g, HasSum (u g) (L g) := by
  refine ⟨{ toFun := fun g => ∑' l, u g l
            map_add' := ?_
            map_smul' := ?_ }, fun g => (hs g).hasSum⟩
  · intro a b
    apply (hs (a+b)).hasSum.unique
    apply ((hs a).hasSum.add (hs b).hasSum).congr_fun
    intro l
    apply P102.U4.sobolevUnderlying_injective
    apply Lp.ext
    change _ =ᵐ[_] ⇑(sobolevUnderlying (u a l) + sobolevUnderlying (u b l))
    refine (Filter.EventuallyEq.trans (hu (a+b) l) ?_).trans (Lp.coeFn_add _ _).symm
    filter_upwards [hu a l, hu b l] with x ha hb
    simp [ha, hb, jetSummand, inhomogeneousBlockFun, blockFun, mul_add]
  · intro c a
    apply (hs (c • a)).hasSum.unique
    apply ((hs a).hasSum.const_smul c).congr_fun
    intro l
    apply P102.U4.sobolevUnderlying_injective
    apply Lp.ext
    change _ =ᵐ[_] ⇑(c • sobolevUnderlying (u a l))
    refine (Filter.EventuallyEq.trans (hu (c • a) l) ?_).trans (Lp.coeFn_smul _ _).symm
    filter_upwards [hu a l] with x ha
    simp [ha, jetSummand, inhomogeneousBlockFun, blockFun, mul_left_comm]

def jetWeight (r : InhomogeneousResolution n) (s : ℝ) (p : ℝ≥0∞)
    (g : Tempered.Distribution n) (l : ℕ) : ℝ≥0∞ :=
  dyadicWeight s l * eLpNorm (inhomogeneousBlockFun r l g) p volume

theorem jetSeries_bound {E : Type} [NormedAddCommGroup E] [CompleteSpace E]
    (hp : p ≠ ∞) (w : ℕ → ℝ≥0∞) (hw : eLpNorm w p Measure.count < ∞)
    (u : ℕ → E) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ F : Finset ℕ, ‖∑ l ∈ F, u l‖ ≤
      C * ((∑ l ∈ F, w l ^ p.toReal) ^ (1 / p.toReal)).toReal) :
    Summable u ∧ ‖∑' l, u l‖ ≤ C * (eLpNorm w p Measure.count).toReal := by
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p))
  have hq : 0 < 1 / p.toReal := one_div_pos.mpr (ENNReal.toReal_pos hp0 hp)
  let a := fun l => w l ^ p.toReal
  have he : eLpNorm w p Measure.count = (∑' l, a l) ^ (1 / p.toReal) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp
      (aestronglyMeasurable_of_eLpNorm_ne_top hw.ne), lintegral_count]
    simp [a]
  rw [he] at hw ⊢
  have ha : ∑' l, a l ≠ ∞ := fun e =>
    hw.ne (ENNReal.rpow_eq_top_iff.mpr (Or.inr ⟨e, hq⟩))
  have bound (F : Finset ℕ) (b : ℝ≥0∞) (hb : b ≠ ∞) (hf : ∑ l ∈ F, a l ≤ b) :
      ‖∑ l ∈ F, u l‖ ≤ C * (b ^ (1 / p.toReal)).toReal :=
    (h F).trans (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono
      (ENNReal.rpow_ne_top_of_nonneg hq.le hb) (ENNReal.rpow_le_rpow hf hq.le)) hC)
  have hs : Summable u := by
    apply summable_iff_vanishing_norm.mpr
    intro ε hε
    have ht := (ENNReal.continuous_rpow_const (y := 1 / p.toReal)).continuousAt.tendsto.comp
      (ENNReal.tendsto_tsum_compl_atTop_zero ha)
    simp only [Function.comp_def, ENNReal.zero_rpow_of_pos hq] at ht
    have ht' := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht).const_mul C
    simp only [Function.comp_def, ENNReal.toReal_zero, mul_zero] at ht'
    obtain ⟨S, hS⟩ := (ht'.eventually (gt_mem_nhds hε)).exists
    refine ⟨S, ?_⟩
    intro F hF
    refine lt_of_le_of_lt (bound F _ ?_ ?_) hS
    · exact ne_top_of_le_ne_top ha (ENNReal.tsum_comp_le_tsum_of_injective
        (Subtype.val_injective) a)
    · change _ ≤ ∑' b : ↥(S : Set ℕ)ᶜ, a b
      rw [tsum_subtype]
      refine le_trans ?_ (ENNReal.sum_le_tsum F)
      exact Finset.sum_le_sum fun l hl => le_of_eq (Set.indicator_of_mem
        (show l ∈ {x | x ∉ S} from Finset.disjoint_left.mp hF hl) a).symm
  exact ⟨hs, le_of_tendsto hs.hasSum.norm (Eventually.of_forall fun F =>
    bound F _ ha (ENNReal.sum_le_tsum F))⟩

def jetCutoff : ContDiffBump (0 : ℝ) := ⟨1/2, 1, by norm_num, by norm_num⟩

/-- Finite synthesis estimate, before passing to the Sobolev limit. -/
def FiniteJetSynthesis : Prop :=
  ∀ {n m : ℕ}, 1 ≤ n → ∀ (r : InhomogeneousResolution n)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (j : Fin m), 0 < jetSmoothness p j →
  ∃ C : ℝ, 0 ≤ C ∧ ∀ g ∈ InhomogeneousBesov r (jetSmoothness p j) p p,
  ∃ u : ℕ → Sobolev ℂ (halfSpace n) m p,
    (∀ l, RepresentsJetTerm r j jetCutoff g l (u l)) ∧
    (∀ F : Finset ℕ, ‖∑ l ∈ F, u l‖ ≤ C *
      ((∑ l ∈ F, jetWeight r (jetSmoothness p j) p g l ^ p.toReal) ^ (1 / p.toReal)).toReal) ∧
    ∀ (T : HalfSobolev n ℂ p →L[ℂ] BoundaryLp n ℂ p) (hT : IsFlatTrace T) (l : ℕ),
      ((fun z => flatJet hp T hT j (u l) z) =ᵐ[volume] fun z =>
        inhomogeneousBlockFun r l g (jetHorizontal (point n z 0))) ∧
      ∀ i : Fin m, i ≠ j → flatJet hp T hT i (u l) = 0

theorem positiveJetLift_of_finite (h : FiniteJetSynthesis) : Expected.PositiveJetLift := by
  intro n m hn r p inst hp j hj
  refine ⟨jetCutoff, jetCutoff.contDiff, ?_, ?_, ?_⟩
  · filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) jetCutoff.rIn_pos] with t ht
    exact jetCutoff.one_of_mem_closedBall ht
  · intro t ht
    apply jetCutoff.zero_of_le_dist
    rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith : 0 < t)]
    exact ht.le
  obtain ⟨B,hB,_⟩ := (C06_01.inhomogeneousBesovBanach r (jetSmoothness p j) p p
    inst.out inst.out).1
  refine ⟨B,hB,?_⟩
  have hg (g : B) : g.val ∈ InhomogeneousBesov r (jetSmoothness p j) p p := by
    rw [show InhomogeneousBesov r (jetSmoothness p j) p p = (B : Set _) from hB.symm]
    exact g.property
  obtain ⟨C,hC,hterm⟩ := h hn r p hp j hj
  choose u hu hb ht using fun g : B => hterm g.val (hg g)
  have := P102.U4.sobolev_complete (𝕜 := ℂ) (halfSpace n) m p
  have hs (g : B) := jetSeries_bound hp (jetWeight r (jetSmoothness p j) p g.val)
    (hg g) (u g) C hC (hb g)
  obtain ⟨L,hL⟩ := jetSeries_linear r j jetCutoff B u hu (fun g => (hs g).1)
  refine ⟨L,C,hC,fun g => ⟨?_, ⟨u g,hu g,hL g⟩,?_⟩⟩
  · rw [← (hL g).tsum_eq]
    exact (hs g).2
  intro T hT
  refine ⟨⟨_,positiveJet_reconstruct hp T hT r g.val j (hL g)
    (fun l => (ht g T hT l).1),jetReindex_ae _⟩,?_⟩
  intro i hi
  exact (flatJet_hasSum hp T hT i (hL g)).unique
    (hasSum_zero.congr_fun fun l => (ht g T hT l).2 i hi)
open private eLpNorm_tsum_le_ennreal from MathGenome.Internal.HarmonicAnalysis01.AN06.Interpolation.RealLebesgueInterpolation

/-- One-sided discrete Young inequality for strip norms. At the lower end
of strip k the cutoff is zero for every scale strictly larger than k. -/
theorem jetStripYoung (hp : p ≠ ∞) (F : Finset ℕ) (w b : ℕ → ℝ≥0∞)
    (C ρ : ℝ≥0∞)
    (hb : ∀ k, b k ≤ ∑ l ∈ F.filter (· ≤ k), C * ρ ^ (k-l) * w l) :
    eLpNorm b p Measure.count ≤ C * (1 - ρ)⁻¹ *
      (∑ l ∈ F, w l ^ p.toReal) ^ (1 / p.toReal) := by
  have hp0 := lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p)
  have hpr := ENNReal.toReal_pos hp0.ne' hp
  let v (d k : ℕ) := if k ∈ F.image (· + d) then w (k-d) else 0
  have hv (d : ℕ) : eLpNorm (v d) p Measure.count =
      (∑ l ∈ F, w l ^ p.toReal) ^ (1 / p.toReal) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0.ne' hp
      (measurable_of_countable _).aestronglyMeasurable, lintegral_count,
      tsum_eq_sum (s := F.image (· + d)) (by
        intro k hk
        simp only [v,ite_eq_right hk,enorm_eq_self,ENNReal.zero_rpow_of_pos hpr]),
      Finset.sum_image (by intro a _ b _ h; exact Nat.add_right_cancel h)]
    congr 1
    exact Finset.sum_congr rfl fun l hl => by simp [v,hl]
  let A (d k : ℕ) := C * ρ ^ d * v d k
  have h (k : ℕ) : b k ≤ ∑' d, A d k := by
    apply (hb k).trans
    refine le_trans ?_ (ENNReal.sum_le_tsum ((F.filter (· ≤ k)).image (k - ·)))
    rw [Finset.sum_image (by
      intro a ha b hb he
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      change k - a = k - b at he
      omega)]
    refine Finset.sum_le_sum fun l hl => ?_
    obtain ⟨hl,hle⟩ := Finset.mem_filter.mp hl
    have hmem : k ∈ F.image (· + (k-l)) :=
      Finset.mem_image.mpr ⟨l,hl,Nat.add_sub_of_le hle⟩
    simp only [A,v,ite_eq_left hmem,Nat.sub_sub_self hle,le_refl]
  refine (eLpNorm_mono_enorm (measurable_of_countable b).aestronglyMeasurable
    (g := fun k => ∑' d, A d k) (by simpa using h)).trans ?_
  refine (eLpNorm_tsum_le_ennreal (Fact.out : 1 ≤ p)
    (fun d => measurable_of_countable (A d))).trans_eq ?_
  unfold A
  simp_rw [eLpNorm_const_mul_ennreal_of_pos hp0, hv]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]

section Strips
variable {X : Type} [MeasurableSpace X] {μ : Measure X}

theorem jetStripCover (hp : p ≠ ∞) (D : ℕ → Set X) (hd : ⋃ k, D k = Set.univ)
    (f : X → ℂ) (hf : AEStronglyMeasurable f μ) :
    eLpNorm f p μ ≤ eLpNorm (fun k => eLpNorm f p (μ.restrict (D k))) p Measure.count := by
  have hp0 := (lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p)).ne'
  have hpr := ENNReal.toReal_pos hp0 hp
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp hf,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp
      (measurable_of_countable _).aestronglyMeasurable, lintegral_count]
  apply ENNReal.rpow_le_rpow _ (by positivity)
  have h := lintegral_iUnion_le (μ := μ) D (fun x => ‖f x‖ₑ ^ p.toReal)
  rw [hd, Measure.restrict_univ] at h
  refine h.trans_eq (tsum_congr fun k => ?_)
  rw [enorm_eq_self, eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp hf.restrict,
    one_div, ENNReal.rpow_inv_rpow hpr.ne']

theorem jetStripBound (hp : p ≠ ∞) (D : ℕ → Set X) (hd : ⋃ k, D k = Set.univ)
    (u : ℕ → Lp ℂ p μ) (w : ℕ → ℝ≥0∞) (C ρ : ℝ≥0∞)
    (h : ∀ l k, eLpNorm (u l) p (μ.restrict (D k)) ≤
      if l ≤ k then C * ρ ^ (k-l) * w l else 0)
    (F : Finset ℕ) :
    eLpNorm (∑ l ∈ F, u l : Lp ℂ p μ) p μ ≤ C * (1 - ρ)⁻¹ *
      (∑ l ∈ F, w l ^ p.toReal) ^ (1 / p.toReal) := by
  refine (jetStripCover hp D hd _ (Lp.memLp _).aestronglyMeasurable).trans (jetStripYoung hp F w _ C ρ ?_)
  intro k
  rw [eLpNorm_congr_ae (ae_restrict_of_ae (Lp.coeFn_finsetSum F u)), Finset.sum_filter]
  exact (eLpNorm_sum_le (Fact.out : 1 ≤ p)).trans (Finset.sum_le_sum fun l _ => h l k)

end Strips

theorem jetWeight_finite (hp : p ≠ ∞) {r : InhomogeneousResolution n} {s : ℝ}
    {g : Tempered.Distribution n} (hg : g ∈ InhomogeneousBesov r s p p) (l : ℕ) :
    jetWeight r s p g l ≠ ∞ := by
  have hp0 := (lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p)).ne'
  have hpr := ENNReal.toReal_pos hp0 hp
  change eLpNorm (jetWeight r s p g) p Measure.count < ∞ at hg
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp
    (measurable_of_countable _).aestronglyMeasurable, lintegral_count] at hg
  simp only [enorm_eq_self] at hg
  intro h
  apply hg.ne
  exact ENNReal.rpow_eq_top_iff.mpr (Or.inr ⟨top_unique
    ((ENNReal.rpow_eq_top_iff.mpr (Or.inr ⟨h,hpr⟩)).symm.le.trans
      (ENNReal.le_tsum (f := fun k => jetWeight r s p g k ^ p.toReal) l)), by positivity⟩)

abbrev jetMeasure (n : ℕ) :=
  volume.restrict (halfSpace n : Set (Space (n+1)))

theorem jetSobolevSumBound (hp : p ≠ ∞)
    (D : ℕ → Set (Space (n+1))) (hd : ⋃ k, D k = Set.univ)
    (u : ℕ → Sobolev ℂ (halfSpace n) m p)
    (w : ℕ → ℝ≥0∞) (hw : ∀ l, w l ≠ ∞)
    (C ρ : ℝ≥0∞) (hC : C ≠ ∞) (hρ : ρ < 1)
    (h : ∀ α : SobolevIndex (n+1) m, ∀ l k,
      eLpNorm (sobolevDerivative (u l) α) p ((jetMeasure n).restrict (D k)) ≤
        if l ≤ k then C * ρ ^ (k-l) * w l else 0)
    (F : Finset ℕ) :
    ‖∑ l ∈ F, u l‖ ≤
      (Fintype.card (SobolevIndex (n+1) m) * (C * (1 - ρ)⁻¹).toReal) *
      ((∑ l ∈ F, w l ^ p.toReal) ^ (1 / p.toReal)).toReal := by
  rw [P102.U4.sobolev_norm, mul_assoc, ← Finset.card_univ, ← nsmul_eq_mul]
  apply Finset.sum_le_card_nsmul
  intro α _
  let P := (PiLp.proj (𝕜 := ℂ) 1 _ α).comp (sobolevSubmodule ℂ (halfSpace n) m p).subtypeL
  change ‖P (∑ l ∈ F, u l)‖ ≤ _
  rw [map_sum, Lp.norm_def, ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono ?_ (jetStripBound hp D hd (fun l => P (u l)) w C ρ (h α) F)
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top hC
    (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hρ).ne'))
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) (ENNReal.sum_ne_top.mpr
      fun l _ => ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg (hw l)))

theorem jetHorizontal_smooth :
    ContDiff ℝ (⊤ : ℕ∞) (jetHorizontal (n := n)) := by
  let L : Space (n+1) →ₗ[ℝ] Space n :=
    { toFun := jetHorizontal
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact L.toContinuousLinearMap.contDiff

theorem jetSummand_smooth (r : InhomogeneousResolution n) (j : Fin m)
    (g : Tempered.Distribution n) (l : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (jetSummand r j jetCutoff g l) := by
  have hf : ContDiff ℝ (⊤ : ℕ∞) (inhomogeneousBlockFun r l g) :=
    (FourierAN06.Scales.blockFun_temperate (r.symbol l) g).1
  have ht : ContDiff ℝ (⊤ : ℕ∞) (fun x : Space (n+1) => x (Fin.last n)) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (n+1) => ℝ) (Fin.last n)).contDiff
  exact (Complex.ofRealCLM.contDiff.comp (((ht.pow j.val).div_const _).mul
    (jetCutoff.contDiff.comp (contDiff_const.mul ht)))).mul (hf.comp jetHorizontal_smooth)

theorem jetClassicalDerivative {u : Sobolev ℂ (halfSpace n) m p}
    {f : Space (n+1) → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hu : sobolevUnderlying u =ᵐ[jetMeasure n] f) (α : SobolevIndex (n+1) m) :
    sobolevDerivative u α =ᵐ[jetMeasure n] multiPartial f α.val := by
  have he := (regular_injectivity _ ℂ (halfSpace n) _ _
    (domainLp_locallyIntegrable _ _ (sobolevUnderlying u))
    (hf.continuous.locallyIntegrable.locallyIntegrableOn _)).mpr hu
  apply (regular_injectivity _ ℂ (halfSpace n) _ _
    (domainLp_locallyIntegrable _ _ (sobolevDerivative u α))
    ((partialWord_contDiff hf (α.val.sort (· ≤ ·))).continuous.locallyIntegrable.locallyIntegrableOn _)).mp
  rw [← P102.U4.sobolev_derivative_distribution, he]
  exact derivative_classicalCompatibility _ _ _ _ f (hf.of_le (by simp)).contDiffOn

theorem jetNormalLine {f : Space (n+1) → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (i : Fin m) (z : Boundary n) (t : ℝ) :
    multiPartial f (normalIndex n i).val (point n z t) =
      iteratedDeriv i.val (fun a => f (point n z a)) t := by
  have he : (normalIndex n i).val = (List.replicate i.val (Fin.last n) : Multiset _) := by
    rfl
  have hp : ((List.replicate i.val (Fin.last n) : Multiset _).sort (· ≤ ·)).Perm (List.replicate i.val (Fin.last n)) := Multiset.coe_eq_coe.mp (Multiset.sort_eq _ _)
  rw [he, multiPartial, partialWord_perm hf hp]
  generalize i.val = k
  induction k generalizing t with
  | zero => simp [partialWord]
  | succ k ih =>
    rw [List.replicate_succ, partialWord, iteratedDeriv_succ, ← funext ih]
    exact (((partialWord_contDiff hf _).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      (ACL.line_hasDerivAt _ z t)).deriv.symm

theorem jetSummand_at_zero (r : InhomogeneousResolution n) (j i : Fin m)
    (g : Tempered.Distribution n) (l : ℕ) (z : Boundary n) :
    multiPartial (jetSummand r j jetCutoff g l) (normalIndex n i).val (point n z 0) =
      if i = j then inhomogeneousBlockFun r l g (jetHorizontal (point n z 0)) else 0 := by
  rw [jetNormalLine (jetSummand_smooth r j g l)]
  let b := inhomogeneousBlockFun r l g (jetHorizontal (point n z 0))
  have he : (fun t => jetSummand r j jetCutoff g l (point n z t)) =ᶠ[𝓝 0]
      fun t : ℝ => t ^ j.val • (b / (j.val.factorial : ℂ)) := by
    have ht : Tendsto (fun t : ℝ => 2 ^ l * t) (𝓝 0) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (2:ℝ)^l)).mul (tendsto_id : Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0))
    filter_upwards [ht.eventually (Metric.closedBall_mem_nhds _ jetCutoff.rIn_pos)] with t h
    have hz : jetHorizontal (point n z t) = jetHorizontal (point n z 0) := by
      ext a
      simp [jetHorizontal,point,ACL.line,ExpandedFA.Sobolev.Lines.coordinateLine]
    have hlast : point n z t (Fin.last n) = t := by
      simp [point,ACL.line,ExpandedFA.Sobolev.Lines.coordinateLine]
    simp only [jetSummand,hlast,hz,jetCutoff.one_of_mem_closedBall h,mul_one,
      Complex.ofReal_div, Complex.ofReal_natCast, Complex.real_smul, b]
    ring
  rw [he.iteratedDeriv_eq, iteratedDeriv_smul_const
    (show ContDiffAt ℝ (i.val : ℕ) (fun t : ℝ => t ^ j.val) 0 by fun_prop),
    iteratedDeriv_fun_pow_zero]
  by_cases hij : i = j
  · subst i
    simp [Complex.real_smul, b, mul_div_cancel₀, Nat.factorial_ne_zero]
  · simp [hij, show i.val ≠ j.val from fun h => hij (Fin.ext h)]

theorem jetSummand_trace (hp : p ≠ ∞)
    (T : HalfSobolev n ℂ p →L[ℂ] BoundaryLp n ℂ p) (hT : IsFlatTrace T)
    {r : InhomogeneousResolution n} {j : Fin m} {g : Tempered.Distribution n} {l : ℕ}
    {u : Sobolev ℂ (halfSpace n) m p} (hu : RepresentsJetTerm r j jetCutoff g l u)
    (i : Fin m) :
    (fun z => flatJet hp T hT i u z) =ᵐ[volume] fun z =>
      if i = j then inhomogeneousBlockFun r l g (jetHorizontal (point n z 0)) else 0 := by
  have hf := jetSummand_smooth r j g l
  have he := jetClassicalDerivative hf hu (normalIndex n i)
  rw [← normalDerivative_underlying] at he
  refine (flatTrace_restriction n ℂ p hp T hT (normalDerivative i u) _
    (partialWord_contDiff hf _).continuous.continuousOn he).trans ?_
  exact Eventually.of_forall (jetSummand_at_zero r j i g l)

theorem jetSobolev_mem {f : Space (n+1) → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (h : ∀ α : SobolevIndex (n+1) m, MemLp (multiPartial f α.val) p (jetMeasure n)) :
    ∃ u : Sobolev ℂ (halfSpace n) m p, sobolevUnderlying u =ᵐ[jetMeasure n] f := by
  have h0 : MemLp f p (jetMeasure n) := by
    simpa [multiPartial,zeroSobolevIndex,partialWord] using h (zeroSobolevIndex (n+1) m)
  have hr : h0.toLp f ∈ Set.range (@sobolevUnderlying (n+1) ℂ _ (halfSpace n) m p _) := by
    rw [P102.U4.sobolev_range]
    intro α hα
    have ha := h ⟨α,hα⟩
    refine ⟨ha.toLp _, ?_⟩
    have eq (v : Space (n+1) → ℂ) (hv : MemLp v p (jetMeasure n)) :
        regularDistribution (halfSpace n) (hv.toLp v) = regularDistribution (halfSpace n) v :=
      (regular_injectivity _ ℂ _ _ _ (domainLp_locallyIntegrable _ _ _)
        (locallyIntegrableOn_of_locallyIntegrable_restrict (hv.locallyIntegrable Fact.out))).mpr
        hv.coeFn_toLp
    rw [eq _ h0,eq _ ha]
    exact derivative_classicalCompatibility _ _ _ _ f (hf.of_le (by simp)).contDiffOn
  obtain ⟨u,hu⟩ := hr
  exact ⟨u,hu.symm ▸ h0.coeFn_toLp⟩

/-- A single-scale estimate for the explicit smooth functions suffices. -/
def JetStripEstimate : Prop :=
  ∀ {n m : ℕ}, 1 ≤ n → ∀ (r : InhomogeneousResolution n)
    (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ ∞ →
    ∀ (j : Fin m), 0 < jetSmoothness p j →
    ∃ D : ℕ → Set (Space (n+1)), (⋃ k, D k) = Set.univ ∧
    ∃ C ρ : ℝ≥0∞, C ≠ ∞ ∧ ρ < 1 ∧
    ∀ g ∈ InhomogeneousBesov r (jetSmoothness p j) p p,
    ∀ α : SobolevIndex (n+1) m, ∀ l k,
      eLpNorm (multiPartial (jetSummand r j jetCutoff g l) α.val) p
        ((jetMeasure n).restrict (D k)) ≤
        if l ≤ k then C * ρ ^ (k-l) * jetWeight r (jetSmoothness p j) p g l else 0

theorem jetMemLp_of_strips {X : Type} [MeasurableSpace X] {μ : Measure X}
    (hp : p ≠ ∞) (D : ℕ → Set X) (hd : ⋃ k, D k = Set.univ)
    (f : X → ℂ) (hf : AEStronglyMeasurable f μ)
    (l : ℕ) (w : ℕ → ℝ≥0∞) (hw : w l ≠ ∞)
    (C ρ : ℝ≥0∞) (hC : C ≠ ∞) (hρ : ρ < 1)
    (h : ∀ k, eLpNorm f p (μ.restrict (D k)) ≤
      if l ≤ k then C * ρ ^ (k-l) * w l else 0) : MemLp f p μ := by
  refine lt_of_le_of_lt ((jetStripCover hp D hd f hf).trans
    (jetStripYoung hp {l} w _ C ρ ?_)) ?_
  · intro k
    simpa [Finset.sum_filter] using h k
  · rw [Finset.sum_singleton]
    exact lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top hC (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hρ).ne'))
      (ENNReal.rpow_ne_top_of_nonneg (by positivity)
        (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg hw)))

theorem finiteJetSynthesis_of_strips (h : JetStripEstimate) : FiniteJetSynthesis := by
  intro n m hn r p inst hp j hj
  obtain ⟨D,hd,C,ρ,hC,hρ,he⟩ := h hn r p hp j hj
  refine ⟨(Fintype.card (SobolevIndex (n+1) m) * (C * (1-ρ)⁻¹).toReal),
    by positivity, fun g hg => ?_⟩
  let w := jetWeight r (jetSmoothness p j) p g
  have hw : ∀ l, w l ≠ ∞ := jetWeight_finite hp hg
  have hf := jetSummand_smooth r j g
  have hm (l : ℕ) (α : SobolevIndex (n+1) m) :
      MemLp (multiPartial (jetSummand r j jetCutoff g l) α.val) p (jetMeasure n) :=
    jetMemLp_of_strips hp D hd _
      (partialWord_contDiff (hf l) _).continuous.aestronglyMeasurable l w (hw l)
      C ρ hC hρ (he g hg α l)
  choose u hu using fun l => jetSobolev_mem (hf l) (hm l)
  refine ⟨u,hu,jetSobolevSumBound hp D hd u w hw C ρ hC hρ ?_,?_⟩
  · intro α l k
    rw [eLpNorm_congr_ae (ae_restrict_of_ae (jetClassicalDerivative (hf l) (hu l) α))]
    exact he g hg α l k
  intro T hT l
  have ht := jetSummand_trace hp T hT (r := r) (j := j) (g := g) (l := l) (u := u l) (hu l)
  refine ⟨by simpa using ht j, fun i hi => ?_⟩
  apply Lp.ext
  refine (ht i).trans (EventuallyEq.trans ?_ (Lp.coeFn_zero _ _ _).symm)
  exact Eventually.of_forall fun z => ite_eq_right hi

theorem positiveJetLift_of_strips (h : JetStripEstimate) : Expected.PositiveJetLift :=
  positiveJetLift_of_finite (finiteJetSynthesis_of_strips h)


open Specs.JointAnalysis.AN11.BandBounds (partialD)

def jetTest (φ : TestSpace (d := n) ℂ ⊤) : Schwartz n :=
  φ.hasCompactSupport.toSchwartzMap φ.contDiff

theorem jetPartial_pairing {f : Space n → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    {T : Tempered.Distribution n}
    (hT : ∀ φ, T (jetTest φ) = ∫ x, φ x * f x)
    {a : ℕ} (w : Fin a → Fin n) (φ : TestSpace (d := n) ℂ ⊤) :
    partialD w T (jetTest φ) = ∫ x, φ x * partialWord f (List.ofFn w) x := by
  induction a generalizing φ with
  | zero => simpa [BandBounds.partial_zero, partialWord] using hT φ
  | succ a ih =>
    let ψ := testPartialWord ⊤ [w 0] φ
    have he : LineDeriv.lineDerivOp (EuclideanSpace.single (w 0) (1:ℝ)) (jetTest φ) =
        jetTest ψ := by
      ext x
      rw [SchwartzMap.lineDerivOp_apply, show ⇑(jetTest φ) = ⇑φ from rfl,
        ((φ.contDiff.differentiable (by simp)) x).lineDeriv_eq_fderiv]
      change _ = testPartialWord ⊤ [w 0] φ x
      rw [testPartialWord_coe,partialWord,partialWord,coordinateVector,
        EuclideanSpace.basisFun_apply]
    rw [BandBounds.partial_succ,TemperedDistribution.lineDerivOp_apply_apply,he,map_neg,
      ih _ ψ, List.ofFn_succ,partialWord]
    exact (integral_test_mul_partial ⊤
      ((partialWord_contDiff hf _).of_le (by simp)).contDiffOn (w 0) φ).symm

theorem jetPartial_ae {f : Space n → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (u v : Lp ℂ p (volume : Measure (Space n))) (hu : ⇑u =ᵐ[volume] f)
    {a : ℕ} (w : Fin a → Fin n) (hv : Tempered.regularLp v = partialD w (Tempered.regularLp u)) :
    ⇑v =ᵐ[volume] partialWord f (List.ofFn w) := by
  have h1 := ((Lp.memLp v).locallyIntegrable Fact.out).locallyIntegrableOn Set.univ
  have h2 := ((partialWord_contDiff hf (List.ofFn w)).continuous.locallyIntegrable
    (μ := volume)).locallyIntegrableOn Set.univ
  have h := regular_injectivity n ℂ ⊤ v _ h1 h2
  change _ ↔ _ =ᵐ[volume.restrict Set.univ] _ at h
  rw [Measure.restrict_univ] at h
  apply h.mp
  ext φ
  rw [regular_pairing _ _ _ _ h1,regular_pairing _ _ _ _ h2]
  simp only [TopologicalSpace.Opens.coe_top,Measure.restrict_univ]
  have ht (ψ : TestSpace (d := n) ℂ ⊤) :
      Tempered.regularLp u (jetTest ψ) = ∫ x, ψ x * f x := by
    rw [AN06.Fourier.Tempered.regularLp_apply]
    exact integral_congr_ae (hu.mono fun x hx => congrArg (ψ x * ·) hx)
  have e := jetPartial_pairing hf ht w φ
  rw [← hv,AN06.Fourier.Tempered.regularLp_apply] at e
  simpa only [mul_comm (φ _) _, show ⇑(jetTest φ) = ⇑φ from rfl] using e

open private dilate_support from MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Scales.DyadicReconstruction

theorem jetFrequencyRadius (r : InhomogeneousResolution n) :
    ∃ R : ℝ, 0 < R ∧ ∀ l : ℕ, ∀ g : Tempered.Distribution n,
      FrequencySupported (inhomogeneousBlock r l g) {ξ | ‖ξ‖ ≤ R * 2^l} := by
  obtain ⟨A,hA⟩ := r.low.compactSupport.isCompact.isBounded.exists_norm_le
  refine ⟨max A r.annular.outerRadius,
    (r.annular.innerRadius_pos.trans_le r.annular.innerRadius_le_outerRadius).trans_le
      (le_max_right _ _),fun l g v hv => ?_⟩
  apply FourierAN06.Scales.block_frequencySupported (r.symbol l) g v
  apply hv.mono_right
  intro x hx
  cases l with
  | zero => simpa using (hA x hx).trans (le_max_left A r.annular.outerRadius)
  | succ l =>
    have hh := (dilate_support r.annular ((l : ℤ) + 1) hx).2
    rw [← Nat.cast_succ, zpow_natCast] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

theorem jetBlock_memLp (hp : p ≠ ∞) {r : InhomogeneousResolution n} {s : ℝ}
    {g : Tempered.Distribution n} (hg : g ∈ InhomogeneousBesov r s p p) (l : ℕ) :
    MemLp (inhomogeneousBlockFun r l g) p volume := by
  have hw := jetWeight_finite hp hg l
  by_contra h
  apply hw
  unfold jetWeight
  rw [top_unique (not_lt.mp h), ENNReal.mul_top (show dyadicWeight s l ≠ 0 by
    unfold dyadicWeight; positivity)]

theorem jetTangentialBound (r : InhomogeneousResolution n) (a : ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ ∞ →
      ∀ (s : ℝ) (g : Tempered.Distribution n), g ∈ InhomogeneousBesov r s p p →
      ∀ (l : ℕ) (w : Fin a → Fin n),
      eLpNorm (partialWord (inhomogeneousBlockFun r l g) (List.ofFn w)) p volume ≤
        C * ENNReal.ofReal (((2:ℝ)^l) ^ a) * eLpNorm (inhomogeneousBlockFun r l g) p volume := by
  obtain ⟨R,hR,hfreq⟩ := jetFrequencyRadius r
  obtain ⟨C,hC,hb⟩ := @BandBounds.bernstein n a R hR
  refine ⟨C,hC,?_⟩
  intro p inst hp s g hg l w
  have hm := jetBlock_memLp hp hg l
  let u := hm.toLp _
  have hu : Tempered.regularLp u = inhomogeneousBlock r l g := by
    unfold inhomogeneousBlock
    rw [← FourierAN06.Scales.regularFunction_blockFun _ _
      (FourierAN06.Scales.blockFun_temperate _ _)]
    ext φ
    rw [AN06.Fourier.Tempered.regularLp_apply, AN06.Fourier.Tempered.regularFunction_apply]
    exact integral_congr_ae (hm.coeFn_toLp.mono fun x hx => congrArg (φ x * ·) hx)
  obtain ⟨v,hv,hb'⟩ := hb l w p u (hu.symm ▸ hfreq l g)
  have hd := jetPartial_ae (FourierAN06.Scales.blockFun_temperate (r.symbol l) g).1
    u v hm.coeFn_toLp w hv
  rw [eLpNorm_congr_ae hd, eLpNorm_congr_ae hm.coeFn_toLp] at hb'
  exact hb'

def jetProfile (j l : ℕ) (t : ℝ) := t^j / j.factorial * jetCutoff (2^l*t)

theorem jetProfile_smooth (j l : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (jetProfile j l) :=
  ((contDiff_id.pow j).div_const _).mul
    (jetCutoff.contDiff.comp (contDiff_const.mul contDiff_id))

theorem jetProfile_off {t : ℝ} (j l b : ℕ) (ht : 1 < 2^l*t) :
    iteratedDeriv b (jetProfile j l) t = 0 := by
  have he : jetProfile j l =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [(isOpen_lt continuous_const
      (continuous_const.mul continuous_id')).mem_nhds ht] with y hy
    have hy' : 1 < 2^l*y := hy
    have hz : jetCutoff (2^l*y) = 0 := jetCutoff.zero_of_le_dist (by
      rw [Real.dist_eq, sub_zero,abs_of_pos (by linarith : 0 < 2^l*y)]
      exact hy'.le)
    simp [jetProfile,hz]
  rw [he.iteratedDeriv_eq,iteratedDeriv_const]
  simp

theorem jetProfile_bound (j b : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ l : ℕ, ∀ t : ℝ, 0 < t →
    ‖iteratedDeriv b (jetProfile j l) t‖ ≤
      (((2:ℝ)^l)^j)⁻¹ * (((2:ℝ)^l)^b * M) := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := iteratedDeriv b (jetProfile j 0)) (s := Set.Icc (0:ℝ) 1)
    ((jetProfile_smooth j 0).continuous_iteratedDeriv b (by simp)).continuousOn
  refine ⟨max M 0,le_max_right _ _,fun l t ht => ?_⟩
  by_cases h : 1 < 2^l*t
  · rw [jetProfile_off j l b h,norm_zero]
    positivity
  have he : jetProfile j l = fun t => (((2:ℝ)^l)^j)⁻¹ * jetProfile j 0 (2^l*t) := by
    funext y
    simp only [jetProfile,pow_zero,one_mul,mul_pow]
    field_simp
  have hs : ContDiff ℝ b (jetProfile j 0) := (jetProfile_smooth _ _).of_le (by simp)
  have hcomp : ContDiffAt ℝ b (fun y => jetProfile j 0 (2^l*y)) t := (hs.comp (contDiff_const.mul contDiff_id)).contDiffAt
  rw [he, iteratedDeriv_const_mul _ hcomp,
    iteratedDeriv_comp_const_mul hs, norm_mul, norm_mul,
    Real.norm_of_nonneg (by positivity : 0 ≤ (((2:ℝ)^l)^j)⁻¹),
    Real.norm_of_nonneg (by positivity : 0 ≤ ((2:ℝ)^l)^b)]
  gcongr
  exact (hM _ ⟨by positivity,le_of_not_gt h⟩).trans (le_max_left _ _)

def jetTensor (φ : ℝ → ℝ) (f : Space n → ℂ) (x : Space (n+1)) : ℂ :=
  φ (x (Fin.last n)) • f (jetHorizontal x)

def jetProjection (n : ℕ) : Space (n+1) →L[ℝ] Space n :=
  LinearMap.toContinuousLinearMap
    { toFun := jetHorizontal
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

theorem jetTensor_deriv {φ : ℝ → ℝ} {f : Space n → ℂ}
    (hφ : Differentiable ℝ φ) (hf : Differentiable ℝ f)
    (x v : Space (n+1)) :
    fderiv ℝ (jetTensor φ f) x v =
      (v (Fin.last n) * deriv φ (x (Fin.last n))) • f (jetHorizontal x) +
      φ (x (Fin.last n)) • fderiv ℝ f (jetHorizontal x) (jetHorizontal v) := by
  let P := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (n+1) => ℝ) (Fin.last n)
  have h := (((hφ (P x)).hasDerivAt.comp_hasFDerivAt x P.hasFDerivAt).smul
    ((hf _).hasFDerivAt.comp x (jetProjection n).hasFDerivAt))
  rw [add_comm (_ • _ : ℂ), mul_comm (v (Fin.last n))]
  exact congrArg (fun A : Space (n+1) →L[ℝ] ℂ => A v) h.fderiv

theorem jetTensor_word (w : List (Fin (n+1))) :
    ∃ b : ℕ, ∃ a : List (Fin n), a.length + b = w.length ∧
      ∀ (φ : ℝ → ℝ) (f : Space n → ℂ), ContDiff ℝ (⊤ : ℕ∞) φ →
      ContDiff ℝ (⊤ : ℕ∞) f →
      partialWord (jetTensor φ f) w = jetTensor (iteratedDeriv b φ) (partialWord f a) := by
  induction w with
  | nil => exact ⟨0,[],rfl,fun φ f _ _ => by simp [partialWord]⟩
  | cons i w ih =>
    obtain ⟨b,a,h,ih⟩ := ih
    have hd (φ : ℝ → ℝ) (f : Space n → ℂ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
        (hf : ContDiff ℝ (⊤ : ℕ∞) f) :=
      jetTensor_deriv (ContDiff.differentiable_iteratedDeriv' b (hφ.of_le (by simp)))
        ((partialWord_contDiff hf a).differentiable (by simp))
    cases i using Fin.lastCases with
    | last =>
      refine ⟨b+1,a,by simp [← add_assoc,h],?_⟩
      intro φ f hφ hf
      funext x
      have hz : jetHorizontal (coordinateVector (n+1) (Fin.last n)) = 0 := by
        ext i
        simp [jetHorizontal,coordinateVector]
      simp only [partialWord,ih φ f hφ hf,hd φ f hφ hf,hz,iteratedDeriv_succ]
      simp [coordinateVector,jetTensor]
    | cast i =>
      refine ⟨b,i::a,by simp; omega,?_⟩
      intro φ f hφ hf
      funext x
      have hz : jetHorizontal (coordinateVector (n+1) i.castSucc) = coordinateVector n i := by
        ext k
        simp [jetHorizontal,coordinateVector]
      simp only [partialWord,ih φ f hφ hf,hd φ f hφ hf,hz]
      simp [coordinateVector,jetTensor]

def jetStrip (n k : ℕ) : Set (Space (n+1)) :=
  {x | x (Fin.last n) ≤ 0 ∨
    (1 < 2^(k+1)*x (Fin.last n) ∧ (2^k*x (Fin.last n) ≤ 1 ∨ k = 0))}

theorem jetStrip_union (n : ℕ) : (⋃ k, jetStrip n k) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  apply Set.mem_iUnion.mpr
  let t := x (Fin.last n)
  rcases le_or_gt t 0 with h|h
  · exact ⟨0,Or.inl h⟩
  rcases le_or_gt t 1 with h'|h'
  · obtain ⟨k,hk,hk'⟩ := exists_nat_pow_near ((one_le_inv₀ h).mpr h') (by norm_num : (1:ℝ) < 2)
    exact ⟨k,Or.inr ⟨(inv_lt_iff_one_lt_mul₀ h).mp hk',
      Or.inl (by rw [← one_div] at hk; exact (le_div_iff₀ h).mp hk)⟩⟩
  · exact ⟨0,Or.inr ⟨by change 1 < (2:ℝ)^(0+1)*t; norm_num; linarith,Or.inr rfl⟩⟩

theorem jetTensor_norm (hp : p ≠ ∞) {φ : ℝ → ℝ} {f : Space n → ℂ}
    (hφ : Measurable φ) (hf : Continuous f) :
    eLpNorm (jetTensor φ f) p volume = eLpNorm f p volume * eLpNorm φ p volume := by
  have hp0 := (lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p)).ne'
  have ht : Measurable (jetTensor φ f) :=
    (hφ.comp (PiLp.continuous_apply 2 (fun _ : Fin (n+1) => ℝ) (Fin.last n)).measurable).smul
      (hf.comp jetHorizontal_smooth.continuous).measurable
  have hmp := (point_measurePreserving n).comp
    ((jetCoordinates_volume n).prod (MeasurePreserving.id (volume : Measure ℝ)))
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp ht.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp hf.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp hφ.aestronglyMeasurable,
    ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ← lintegral_prod_mul (hf.measurable.enorm.pow_const _).aemeasurable
      (hφ.enorm.pow_const _).aemeasurable,
    ← hmp.lintegral_comp (ht.enorm.pow_const _)]
  congr 1
  apply lintegral_congr
  rintro ⟨x,t⟩
  have hh : jetHorizontal (point n (jetCoordinates n x) t) = x := by
    have e : jetHorizontal (point n (jetCoordinates n x) t) =
        jetHorizontal (point n (jetCoordinates n x) 0) := by
      ext i
      simp [jetHorizontal,point,ACL.line,ExpandedFA.Sobolev.Lines.coordinateLine]
    rw [e,← jetCoordinates_symm,MeasurableEquiv.symm_apply_apply]
  have he : point n (jetCoordinates n x) t (Fin.last n) = t := by
    simp [point,ACL.line,ExpandedFA.Sobolev.Lines.coordinateLine]
  simp only [Function.comp_apply,Prod.map_apply,id_eq,jetTensor,he,hh,enorm_smul,
    ENNReal.mul_rpow_of_nonneg _ _ ENNReal.toReal_nonneg,mul_comm]

theorem jetStrip_ae (n k : ℕ) :
    ∀ᵐ x ∂(jetMeasure n).restrict (jetStrip n k),
      0 < x (Fin.last n) ∧ 1 < 2^(k+1)*x (Fin.last n) ∧
      (2^k*x (Fin.last n) ≤ 1 ∨ k = 0) := by
  have hs : MeasurableSet (jetStrip n k) := by
    unfold jetStrip
    have ht : Measurable (fun x : Space (n+1) => x (Fin.last n)) :=
      (PiLp.continuous_apply 2 _ _).measurable
    exact (measurableSet_le ht measurable_const).union
      ((measurableSet_lt measurable_const (measurable_const.mul ht)).inter
        ((measurableSet_le (measurable_const.mul ht) measurable_const).union
          (measurableSet_setOfPred.mpr (by exact measurable_const))))
  filter_upwards [ae_restrict_mem (μ := jetMeasure n) hs,
    ae_restrict_of_ae (ae_restrict_mem (μ := volume) (halfSpace n).isOpen.measurableSet)]
    with x hx ht
  exact ⟨ht,hx.resolve_left (not_le.mpr ht)⟩

theorem jetTensor_strip (hp : p ≠ ∞) {f : Space n → ℂ} (hf : Continuous f)
    (j b l k : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ t : ℝ, 0 < t → ‖iteratedDeriv b (jetProfile j l) t‖ ≤ B) :
    eLpNorm (jetTensor (iteratedDeriv b (jetProfile j l)) f) p
      ((jetMeasure n).restrict (jetStrip n k)) ≤
    if l ≤ k then eLpNorm f p volume * (ENNReal.ofReal B *
      ENNReal.ofReal ((((2:ℝ)^k)⁻¹) ^ (1 / p.toReal))) else 0 := by
  let I := Set.Ioc (0 : ℝ) (((2:ℝ)^k)⁻¹)
  let ψ := I.indicator (fun _ => B)
  have hp0 := (lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p)).ne'
  have ht : Continuous (jetTensor (iteratedDeriv b (jetProfile j l)) f) :=
    (((jetProfile_smooth j l).continuous_iteratedDeriv b (by simp)).comp
      (PiLp.continuous_apply 2 (fun _ : Fin (n+1) => ℝ) (Fin.last n))).smul
      (hf.comp jetHorizontal_smooth.continuous)
  split_ifs with hl
  · refine (eLpNorm_mono_ae ht.aestronglyMeasurable (g := jetTensor ψ f) ?_).trans ?_
    · filter_upwards [jetStrip_ae n k] with x hx
      simp only [jetTensor,norm_smul]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      by_cases hlt : 1 < 2^l*x (Fin.last n)
      · rw [jetProfile_off _ _ _ hlt,norm_zero]
        exact norm_nonneg _
      have hi : x (Fin.last n) ∈ I := by
        refine ⟨hx.1,?_⟩
        rw [← one_div,le_div_iff₀ (by positivity),mul_comm]
        rcases hx.2.2 with h'|hk
        · exact h'
        · have he : l = k := by omega
          subst l
          exact le_of_not_gt hlt
      rw [show ψ _ = B from Set.indicator_of_mem hi _,Real.norm_of_nonneg hB]
      exact h _ hx.1
    · refine (eLpNorm_restrict_le _ _ _ _).trans ((eLpNorm_restrict_le _ _ _ _).trans ?_)
      rw [jetTensor_norm hp (measurable_const.indicator measurableSet_Ioc) hf]
      rw [eLpNorm_indicator_const measurableSet_Ioc.nullMeasurableSet hp0 hp,
        Real.volume_Ioc,sub_zero,← ofReal_norm,Real.norm_of_nonneg hB,
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
  · have hz : jetTensor (iteratedDeriv b (jetProfile j l)) f
        =ᵐ[(jetMeasure n).restrict (jetStrip n k)] 0 := by
      filter_upwards [jetStrip_ae n k] with x hx
      have hlt : 1 < 2^l*x (Fin.last n) := hx.2.1.trans_le
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.lt_of_not_ge hl)) hx.1.le)
      simp [jetTensor,jetProfile_off j l b hlt]
    rw [eLpNorm_congr_ae hz,eLpNorm_zero]

theorem jetScale_real {a b l k : ℕ} (j : Fin m) (hab : a + b ≤ m) (hl : l ≤ k)
    (q : ℝ) :
    ((2:ℝ)^l)^a * ((((2:ℝ)^l)^j.val)⁻¹ * (((2:ℝ)^l)^b)) *
      ((((2:ℝ)^k)⁻¹) ^ q) ≤
    ((2:ℝ)^(-q))^(k-l) * 2^((l:ℝ) * (m - (j.val:ℝ) - q)) := by
  have ht : (0:ℝ) < 2 := by norm_num
  have eq (i : ℕ) : ((2:ℝ)^l)^i = 2^((l:ℝ)*(i:ℝ)) := by
    rw [Real.rpow_mul_natCast ht.le,Real.rpow_natCast]
  rw [eq,eq,eq,← Real.rpow_neg ht.le,← Real.rpow_neg_eq_inv_rpow,
    ← Real.rpow_natCast_mul ht.le,← Real.rpow_mul_natCast ht.le,Nat.cast_sub hl]
  simp only [← Real.rpow_add ht]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have h : (a:ℝ) + b ≤ m := by exact_mod_cast hab
  linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) l)]

def jetRatio (p : ℝ≥0∞) := ENNReal.ofReal ((2:ℝ)^(-(1/p.toReal)))

theorem jetRatio_lt (hp : p ≠ ∞) : jetRatio p < 1 := by
  have hpr := ENNReal.toReal_pos (lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p)).ne' hp
  rw [jetRatio,← ENNReal.ofReal_one]
  apply (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr
  exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos (by positivity))

theorem jetScale_bound {a b l k : ℕ} (j : Fin m) (hab : a + b ≤ m) (hl : l ≤ k)
    (p : ℝ≥0∞) (C V : ℝ≥0∞) (M : ℝ)  :
    C * ENNReal.ofReal (((2:ℝ)^l)^a) * V *
      (ENNReal.ofReal ((((2:ℝ)^l)^j.val)⁻¹ * (((2:ℝ)^l)^b * M)) *
       ENNReal.ofReal ((((2:ℝ)^k)⁻¹) ^ (1 / p.toReal))) ≤
    C * ENNReal.ofReal M * jetRatio p ^ (k-l) *
      (dyadicWeight (jetSmoothness p j) l * V) := by
  let q := 1/p.toReal
  have h := ENNReal.ofReal_le_ofReal (jetScale_real j hab hl q)
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow (by positivity : 0 ≤ (2:ℝ)^(-q))] at h
  rw [← mul_assoc (((2:ℝ)^l)^j.val)⁻¹, ENNReal.ofReal_mul (by positivity :
    0 ≤ (((2:ℝ)^l)^j.val)⁻¹ * ((2:ℝ)^l)^b), ENNReal.ofReal_mul (by positivity :
    0 ≤ (((2:ℝ)^l)^j.val)⁻¹)]
  unfold jetRatio dyadicWeight jetSmoothness jetSmoothnessValue
  rw [Int.cast_natCast]
  convert mul_le_mul_right (mul_le_mul_right h (C * V)) (ENNReal.ofReal M) using 1 <;>
    unfold q <;> ring

theorem jetStrip_partial (hp : p ≠ ∞) (r : InhomogeneousResolution n)
    (j : Fin m) (α : SobolevIndex (n+1) m) :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧
    ∀ g ∈ InhomogeneousBesov r (jetSmoothness p j) p p, ∀ l k,
      eLpNorm (multiPartial (jetSummand r j jetCutoff g l) α.val) p
        ((jetMeasure n).restrict (jetStrip n k)) ≤
        if l ≤ k then K * jetRatio p ^ (k-l) * jetWeight r (jetSmoothness p j) p g l else 0 := by
  obtain ⟨b,a,hab,hw⟩ := jetTensor_word (α.val.sort (· ≤ ·))
  have ham : a.length + b ≤ m := by
    rw [hab,Multiset.length_sort]
    exact α.property
  obtain ⟨M,hM,hm⟩ := jetProfile_bound j.val b
  obtain ⟨C,hC,hc⟩ := jetTangentialBound r a.length
  refine ⟨C * ENNReal.ofReal M, ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top,?_⟩
  intro g hg l k
  let f := inhomogeneousBlockFun r l g
  have hf : ContDiff ℝ (⊤ : ℕ∞) f := (FourierAN06.Scales.blockFun_temperate _ _).1
  have he : jetSummand r j jetCutoff g l = jetTensor (jetProfile j.val l) f := by
    funext x
    simp [jetSummand,jetProfile,jetTensor,Complex.real_smul,f]
  rw [multiPartial,he,hw _ _ (jetProfile_smooth _ _) hf]
  refine (jetTensor_strip hp (partialWord_contDiff hf a).continuous j.val b l k _
    (by positivity) (hm l)).trans ?_
  split_ifs with hl
  · have ht := hc p hp (jetSmoothness p j) g hg l a.get
    rw [List.ofFn_get] at ht
    exact (mul_le_mul_left ht _).trans (jetScale_bound j ham hl p C _ M)
  · exact le_rfl

theorem jetStripEstimate : JetStripEstimate := by
  intro n m _ r p inst hp j _
  choose K hK h using jetStrip_partial hp r j
  refine ⟨jetStrip n, jetStrip_union n, ∑ α, K α,jetRatio p,
    ENNReal.sum_ne_top.mpr (fun α _ => hK α),jetRatio_lt hp,?_⟩
  intro g hg α l k
  refine (h α g hg l k).trans ?_
  split_ifs
  · exact mul_le_mul_left (mul_le_mul_left (Finset.single_le_sum
      (f := K) (fun _ _ => bot_le) (Finset.mem_univ α)) _) _
  · exact le_rfl

/-- The positive-smoothness summands of the simultaneous jet lift, including
the lower jets at p = 1 (AN11-C05-06). -/
theorem positiveJetLift : Expected.PositiveJetLift :=
  positiveJetLift_of_strips jetStripEstimate

end JointAnalysis.AN11
