import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.D01_QC_NECESSARY
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.CellGrid
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.SobolevWeak
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.D01_QC_DEF
import MathGenome.Internal.VariationalMethods.VariationalNotes.Sobolev.QuasiconvexTest
import MathGenome.Internal.VariationalMethods.VariationalNotes.Sobolev.CaratheodoryIntegrands
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

noncomputable section
open MeasureTheory Filter Set VariationalNotes.Sobolev
open VariationalNotes.Sobolev.MinorDivergence (classicalGradient)
open VariationalNotes.Sobolev.QuasiconvexTest
open scoped Topology ENNReal ContDiff
namespace FourVolumeAnalysis.AN17
open CellGrid QCSpecs
variable {m n : ℕ}

lemma unitCube_volume (n : ℕ) : volume (unitCube n : Set (Domain n)) = 1 := by
  rw [← (PiLp.volume_preserving_toLp (Fin n)).measure_preimage
    (unitCube n).isOpen.measurableSet.nullMeasurableSet]
  have he : WithLp.toLp 2 ⁻¹' (unitCube n : Set (Domain n)) =
      Set.pi univ (fun _ : Fin n => Ioo (0 : ℝ) 1) := by
    ext x
    simp [unitCube, Set.mem_pi]
  rw [he, Real.volume_pi_Ioo (a := fun _ => 0) (b := fun _ => 1)]
  simp

lemma unitCube_bounded (n : ℕ) : Bornology.IsBounded (unitCube n : Set (Domain n)) := by
  have hc := (isCompact_Icc (a := (0 : Fin n → ℝ)) (b := 1)).image
    (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ))
  apply hc.isBounded.subset
  intro x hx
  change x ∈ ⋂ j : Fin n, (fun y : Domain n => y j) ⁻¹' Ioo (0 : ℝ) 1 at hx
  have h : ∀ j, 0 < x j ∧ x j < 1 := mem_iInter.mp hx
  exact ⟨WithLp.ofLp x, ⟨fun j => (h j).1.le, fun j => (h j).2.le⟩, rfl⟩

private lemma mass (n : ℕ) : domainMeasure (unitCube n) univ = 1 := by
  rw [Measure.restrict_apply_univ, unitCube_volume]

local instance finiteCube (n : ℕ) : IsFiniteMeasure (domainMeasure (unitCube n)) :=
  ⟨by rw [mass]; simp⟩

private lemma sumCells {k : ℕ} [NeZero k] {g : Domain n → ℝ}
    (hg : Integrable g (domainMeasure (unitCube n))) (c : ℝ)
    (he : ∀ i : Index n k, (∫ x in cell i, g x) = side k ^ n * c) :
    (∫ x in ⋃ i : Index n k, cell i, g x) = c := by
  rw [integral_iUnion_fintype (fun i => (cell_open i).measurableSet)
    (fun i j hij => disjoint_left.mpr fun _ hi hj => hij (cell_unique hi hj))
    (fun i => IntegrableOn.mono_set hg (cell_subset i))]
  simp only [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Index,
    Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, side, inv_pow, ← mul_assoc]
  rw [mul_inv_cancel₀ (pow_ne_zero _ (by exact_mod_cast NeZero.ne k)), one_mul]

private lemma cells_ae (n k : ℕ) [NeZero k] :
    (⋃ i : Index n k, cell i) =ᵐ[volume] (unitCube n : Set (Domain n)) := by
  apply ae_eq_of_subset_of_measure_ge (iUnion_subset cell_subset) _
    (MeasurableSet.iUnion fun i => (cell_open i).measurableSet).nullMeasurableSet
    (by rw [unitCube_volume]; simp)
  have h := sumCells (n := n) (k := k) (integrable_const (1 : ℝ)) 1 (by
    intro i
    simpa [setIntegral_const, Measure.real, unitCube_volume] using
      integral_cell i (fun _ => (1 : ℝ)))
  simp [Measure.real] at h
  rw [unitCube_volume]
  exact (ENNReal.ofReal_le_of_le_toReal (by simpa using h.ge : (1 : ℝ) ≤
    (volume (⋃ i : Index n k, cell i)).toReal)) |>.trans' (by simp)

private lemma gradCont (φ : Test m n) :
    Continuous (classicalGradient (φ : Domain n → State m)) := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro ij
  exact (((contDiff_piLp 2).mp φ.contDiff ij.1).continuous_fderiv (by simp)).clm_apply continuous_const

private lemma testInt (φ : Test m n) (A : Gradient m n) {f : Gradient m n → ℝ}
    (hf : Continuous f) : Integrable (fun x => f (A + classicalGradient (φ : Domain n → State m) x))
      (domainMeasure (unitCube n)) :=
  memLp_one_iff_integrable.mp (continuous_memLp_on_bounded _ (unitCube_bounded n)
    (hf.comp (continuous_const.add (gradCont φ))) 1)

private lemma gradSupport (φ : Test m n) :
    HasCompactSupport (classicalGradient (φ : Domain n → State m)) := by
  apply φ.hasCompactSupport.mono'
  intro x hx
  by_contra hn
  apply hx
  ext ij
  have hz : (fun y => φ y ij.1) =ᶠ[𝓝 x] Function.const (Domain n) (0 : ℝ) := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hn] with y hy
    rw [hy]
    rfl
  simp [classicalGradient, hz.fderiv_eq (𝕜 := ℝ)]

private lemma cubeNorm {E : Type} [NormedAddCommGroup E] {q : ℝ≥0∞}
    {v : Lp E q (domainMeasure (unitCube n))} {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ᵐ x ∂domainMeasure (unitCube n), ‖v x‖ ≤ C) : ‖v‖ ≤ C := by
  simpa [measureUnivNNReal, unitCube_volume] using Lp.norm_le_of_ae_bound hc h

private lemma repeatTest (p : Exponent) (φ : Test m n) (A : Gradient m n)
    {f : Gradient m n → ℝ} (hf : Continuous f)
    (u : W1p (unitCube n) m p)
    (hu : (gradient (unitCube n) m p u : Domain n → Gradient m n) =ᵐ[domainMeasure (unitCube n)]
      fun _ => A)
    {C D : ℝ} (hc : ∀ x, ‖φ x‖ ≤ C)
    (hd : ∀ x, ‖classicalGradient (φ : Domain n → State m) x‖ ≤ D)
    (k : ℕ) [NeZero k] :
    ∃ w : W1p (unitCube n) m p, w ∈ zeroSubmodule (unitCube n) m p ∧
      ‖value (unitCube n) m p w‖ ≤ side k * C ∧
      ‖gradient (unitCube n) m p w‖ ≤ D ∧
      cubeEnergy f (u + w) =
        ↑(∫ x, f (A + classicalGradient (φ : Domain n → State m) x) ∂domainMeasure (unitCube n)) := by
  let ψ : Index n k → Test m n := fun _ => φ
  obtain ⟨v,hv⟩ := CellGrid.smooth ψ
  obtain ⟨w,hw,hg⟩ := smooth_sobolev_class _ (unitCube_bounded n) p v v.contDiff
  have hC := (norm_nonneg _).trans (hc 0)
  have hD := (norm_nonneg _).trans (hd 0)
  refine ⟨w, ?_, ?_, ?_, ?_⟩
  · change w ∈ (zeroSubmodule (unitCube n) m p : Set _)
    rw [Sobolev.zero_closure]
    refine subset_closure ⟨v, Lp.ext ?_⟩
    exact hw.trans (v.continuous.memLp_of_hasCompactSupport (p := p.ennreal)
      (μ := domainMeasure (unitCube n)) v.hasCompactSupport).coeFn_toLp.symm
  · apply cubeNorm (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) hC)
    filter_upwards [hw] with x hx
    rw [hx, hv]
    exact (bounds ψ x).1 C hC (fun _ => hc)
  · apply cubeNorm hD
    filter_upwards [hg] with x hx
    rw [hx, hv]
    exact (bounds ψ x).2 D hD (fun _ => hd)
  · unfold cubeEnergy
    congr 1
    refine Eq.trans (integral_congr_ae (g := fun x => f (A +
      classicalGradient (v : Domain n → State m) x)) ?_) ?_
    · rw [map_add]
      filter_upwards [Lp.coeFn_add (gradient (unitCube n) m p u)
        (gradient (unitCube n) m p w), hu, hg] with x hx hy hz
      simp only [hx, Pi.add_apply, hy, hz]
    refine (setIntegral_congr_set (cells_ae n k).symm).trans
      (sumCells (k := k) (testInt v A hf) _ ?_)
    intro i
    rw [hv]
    exact CellGrid.energy ψ i A f hf

private lemma weakRepeat (p : Exponent) (hp : 1 < p.real)
    (w : ℕ → W1p (unitCube n) m p) {C D : ℝ} (hc : 0 ≤ C)
    (hv : ∀ k, ‖value (unitCube n) m p (w k)‖ ≤ side (k+1) * C)
    (hg : ∀ k, ‖gradient (unitCube n) m p (w k)‖ ≤ D) :
    WeaklyConverges w 0 := by
  apply Sobolev.weak_of_value _ _ hp
  · refine isBounded_iff_forall_norm_le.mpr
      ⟨(C ^ p.real + D ^ p.real) ^ (1 / p.real), ?_⟩
    rintro _ ⟨k,rfl⟩
    rw [Sobolev.norm_eq]
    have h : 0 ≤ p.real := zero_le_one.trans hp.le
    have hs : side (k+1) ≤ 1 := by
      simp only [side, Nat.cast_add, Nat.cast_one]
      exact inv_le_one_of_one_le₀ (by simp)
    exact Real.rpow_le_rpow (by positivity)
      (add_le_add (Real.rpow_le_rpow (norm_nonneg _)
        ((hv k).trans (mul_le_of_le_one_left hc hs)) h)
        (Real.rpow_le_rpow (norm_nonneg _) (hg k) h)) (by positivity)
  · rw [map_zero, tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero (fun _ => norm_nonneg _) hv
    simpa [side, one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const C

private lemma affineRealization (p : Exponent) (A : Gradient m n) :
    ∃ u : W1p (unitCube n) m p,
      (value (unitCube n) m p u : Domain n → State m) =ᵐ[domainMeasure (unitCube n)]
        (fun x => WithLp.toLp 2 fun i => ∑ j, A (i,j) * x j) ∧
      (gradient (unitCube n) m p u : Domain n → Gradient m n) =ᵐ[domainMeasure (unitCube n)]
        fun _ => A := by
  obtain ⟨u,hu,hgu⟩ := smooth_sobolev_class _ (unitCube_bounded n) p
    (matrixMap A) (matrixMap A).contDiff
  have ha : (gradient (unitCube n) m p u : Domain n → Gradient m n) =ᵐ[domainMeasure (unitCube n)]
      fun _ => A := hgu.trans (Eventually.of_forall (classicalGradient_matrixMap A))
  refine ⟨u, hu.trans (Eventually.of_forall ?_), ha⟩
  intro x
  ext i
  simp [matrixMap]

private lemma affineEnergy {p : Exponent} (A : Gradient m n) (f : Gradient m n → ℝ)
    (u : W1p (unitCube n) m p)
    (ha : (gradient (unitCube n) m p u : Domain n → Gradient m n) =ᵐ[domainMeasure (unitCube n)]
        fun _ => A) : cubeEnergy f u = ↑(f A) := by
    unfold cubeEnergy
    congr 1
    refine (integral_congr_ae (g := fun _ => f A) ?_).trans ?_
    · filter_upwards [ha] with x hx
      rw [hx]
    rw [integral_const, Measure.real, mass]
    simp

private lemma translateWeak {p : Exponent} (u : W1p (unitCube n) m p)
    (w : ℕ → W1p (unitCube n) m p) (hwk : WeaklyConverges w 0) :
    WeaklyConverges (fun k => u + w k) u := by
  intro l
  simp only [map_add]
  have hz := hwk l
  rw [map_zero] at hz
  simpa only [add_zero] using (tendsto_const_nhds (x := l u)).add hz

private lemma constBound (a b : EReal) (g : ℕ → EReal)
    (he : ∀ k, g k = b) (h : a ≤ liminf g atTop) : a ≤ b := by
  rw [funext he, liminf_const] at h
  exact h

private lemma add_mem_translate {X : Type} [AddCommGroup X] (S : Set X) (u w : X)
    (hw : w ∈ S) : u + w ∈ {x | x - u ∈ S} := by
  simp only [Set.mem_ofPred_eq, add_sub_cancel_left, hw]

private lemma memAffine {p : Exponent} (u w : W1p (unitCube n) m p)
    (hw : w ∈ zeroSubmodule (unitCube n) m p) :
    u + w ∈ affineClass (unitCube n) m p u := by
  exact add_mem_translate (zeroSubmodule (unitCube n) m p : Set _) u w hw

private lemma costBound {p : Exponent} (hp : 1 < p.real) (A : Gradient m n)
    {f : Gradient m n → ℝ} (hl : affineLSC p f)
    (u : W1p (unitCube n) m p)
    (hu : (value (unitCube n) m p u : Domain n → State m) =ᵐ[domainMeasure (unitCube n)]
        (fun x => WithLp.toLp 2 fun i => ∑ j, A (i,j) * x j))
    (w : ℕ → W1p (unitCube n) m p) {C D : ℝ} (hc : 0 ≤ C) {B : EReal}
    (hw : ∀ k, w k ∈ zeroSubmodule (unitCube n) m p)
    (hv : ∀ k, ‖value (unitCube n) m p (w k)‖ ≤ side (k+1) * C)
    (hg : ∀ k, ‖gradient (unitCube n) m p (w k)‖ ≤ D)
    (he : ∀ k, cubeEnergy f (u + w k) = B) : cubeEnergy f u ≤ B := by
  exact constBound _ B (fun k => cubeEnergy f (u + w k)) he
    (hl A u hu (fun k => u + w k) (fun k => memAffine u (w k) (hw k))
      (translateWeak u w (weakRepeat p hp w hc hv hg)))

theorem quasiconvex_of_affine_lsc {m n : ℕ} [NeZero m] [NeZero n]
    (p : Exponent) (hp : 1 < p.real) (f : Gradient m n → ℝ) (hf : Continuous f)
    (_growth : ∃ C : ℝ, ∀ A, |f A| ≤ C * (1 + ‖A‖ ^ p.real))
    (hl : affineLSC p f) : IsQuasiconvex f := by
  refine ⟨hf.measurable, ?_⟩
  intro A φ
  have hi := testInt φ A hf
  refine ⟨Or.inr ((negativePartIntegrable_iff hi.aestronglyMeasurable.aemeasurable).mp
    hi.neg_part), ?_⟩
  refine le_trans ?_ (extendedIntegral_eq_integral hi).symm.le
  obtain ⟨u,hu,ha⟩ := affineRealization p A
  obtain ⟨C,hc⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.continuous
  obtain ⟨D,hd⟩ := (gradSupport φ).exists_bound_of_continuous (gradCont φ)
  choose w hw hv hg he using fun k : ℕ => repeatTest p φ A hf u ha hc hd (k+1)
  rw [← affineEnergy A f u ha]
  exact costBound hp A hl u hu w ((norm_nonneg _).trans (hc 0)) hw hv hg he
end FourVolumeAnalysis.AN17
