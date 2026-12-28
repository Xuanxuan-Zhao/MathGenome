import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.AffineRecovery
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.SmoothRecovery
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.D01_CELL_ENVELOPE
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.SobolevWeak
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.StrongIntegral
import Batteries.Tactic.OpenPrivate

noncomputable section
open Filter MeasureTheory VariationalNotes.Sobolev
open VariationalNotes.Sobolev.MinorDivergence VariationalNotes.Sobolev.QuasiconvexTest
open scoped Topology
namespace FourVolumeAnalysis.AN17
open private growth_integral from MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.StrongIntegral
namespace Affine
variable {m n : ℕ} [NeZero m] [NeZero n] {p : Exponent} {α C : ℝ}
  {f : Gradient m n → ℝ}
local notation "Q" => unitCube n
local notation "μQ" => domainMeasure Q
local notation "D" => gradient Q m p
local notation "V" => value Q m p
local notation "W" => W1p Q m p

local instance cubeProb : IsProbabilityMeasure μQ :=
  ⟨by rw [Measure.restrict_apply_univ, volume_unitCube]⟩

omit [NeZero m] [NeZero n] in
lemma testGradient {w : W} {ψ : CellGrid.Test m n}
    (hw : V w = testToValueLp Q m p ψ) :
    (D w : Domain n → Gradient m n) =ᵐ[μQ] classicalGradient ψ := by
  obtain ⟨z, hz, hgz⟩ := smooth_sobolev_class Q (unitCube_isBounded n) p ψ ψ.contDiff
  have he : z = w := by
    apply Sobolev.value_injective Q p
    rw [hw]
    apply Lp.ext
    exact hz.trans (ψ.continuous.memLp_of_hasCompactSupport (p := p.ennreal)
      (μ := μQ) ψ.hasCompactSupport).coeFn_toLp.symm
  exact he ▸ hgz

omit [NeZero m] [NeZero n] in
lemma testZero {w : W} {ψ : CellGrid.Test m n}
    (hw : V w = testToValueLp Q m p ψ) : w ∈ zeroSubmodule Q m p := by
  change w ∈ (zeroSubmodule Q m p : Set W)
  rw [Sobolev.zero_closure Q p]
  exact subset_closure ⟨ψ, hw⟩

omit [NeZero m] [NeZero n] in
lemma testNorm {w : W} {ψ : CellGrid.Test m n}
    (hw : V w = testToValueLp Q m p ψ) {ε : ℝ} (he : 0 < ε)
    (hψ : ∀ x, ‖ψ x‖ ≤ ε) : ‖V w‖ ≤ ε := by
  have hw' : (V w : Domain n → State m) =ᵐ[μQ] ψ := by
    rw [hw]
    exact (ψ.continuous.memLp_of_hasCompactSupport (p := p.ennreal)
      (μ := μQ) ψ.hasCompactSupport).coeFn_toLp
  have hz' := Lp.norm_le_of_ae_bound (f := V w) he.le
    (hw'.mono fun x hx => by rw [hx]; exact hψ x)
  simpa [measureUnivNNReal] using hz'

omit [NeZero m] [NeZero n] in
lemma testAdd {b w : W} {Z : Domain n → Gradient m n} {ψ : CellGrid.Test m n}
    (hb : (D b : Domain n → Gradient m n) =ᵐ[μQ] Z)
    (hw : V w = testToValueLp Q m p ψ) :
    (D (b+w) : Domain n → Gradient m n) =ᵐ[μQ]
      fun x => Z x + classicalGradient ψ x := by
  rw [map_add]
  filter_upwards [Lp.coeFn_add (D b) (D w), hb, testGradient hw] with x hx hy ht
  simp only [hx, Pi.add_apply, hy, ht]

omit [NeZero m] [NeZero n] in
lemma traceAdd (b w z : W) (hw : w ∈ zeroSubmodule Q m p)
    (hz : z ∈ zeroSubmodule Q m p) : b+w+z ∈ affineClass Q m p b := by
  apply Set.mem_ofPred.mpr
  exact (show b+w+z-b = w+z by abel) ▸ (zeroSubmodule Q m p).add_mem hw hz

omit [NeZero m] [NeZero n] in
lemma normAdd (u z : W) {ε : ℝ} (hz : ‖V z‖ ≤ ε) : ‖V (u+z) - V u‖ ≤ ε := by
  rw [map_add, add_sub_cancel_left]
  exact hz

lemma step (h : CellGrowth f p.real α C) (A : Gradient m n) (b w : W)
    (hb : (D b : Domain n → Gradient m n) =ᵐ[μQ] fun _ => A)
    (hw : ∃ ψ, V w = testToValueLp Q m p ψ) {ε : ℝ} (he : 0 < ε) :
    ∃ v : W, v ∈ affineClass Q m p b ∧ ‖V v - V (b+w)‖ ≤ ε ∧
      Integrable (fun x => f (D v x)) μQ ∧
      (∫ x, f (D v x) ∂μQ) ≤ (∫ x, CellSpecs.value f (D (b+w) x) ∂μQ) + ε := by
  obtain ⟨ψ, hψ⟩ := hw
  obtain ⟨ξ, ⟨r, hr, hξ⟩, hi, _, hle⟩ := smoothRecovery h A ψ ε he
  obtain ⟨z, htest⟩ := Sobolev.smooth_inclusion Q p ξ
  have hw' := testAdd hb hψ
  have hv : (fun x => f (D (b+w+z) x)) =ᵐ[μQ]
      fun x => f (A + classicalGradient ψ x + classicalGradient ξ x) :=
    (testAdd hw' htest).mono fun x hx => congrArg f hx
  refine ⟨b+w+z, ?_, ?_, hi.congr hv.symm, ?_⟩
  · exact traceAdd b w z (testZero hψ) (testZero htest)
  · exact normAdd (b+w) z (testNorm htest he fun x => (hξ x).trans hr.le)
  · rw [integral_congr_ae hv, integral_congr_ae (show
        (fun x => CellSpecs.value f (D (b+w) x)) =ᵐ[μQ]
        fun x => CellSpecs.value f (A + classicalGradient ψ x) from
          hw'.mono fun x hx => congrArg _ hx)]
    exact hle

lemma coercive (h : CellGrowth f p.real α C) (w : W)
    (hi : Integrable (fun x => f (D w x)) μQ) :
    α * ‖D w‖ ^ p.real - C ≤ ∫ x, f (D w x) ∂μQ := by
  obtain ⟨hg, he⟩ := growth_integral (μ := μQ) h.1 α (D w)
  have hh := integral_mono hg (hi.add (integrable_const (α+C))) fun x => by
    change α * (1 + ‖D w x‖ ^ p.real) ≤ f (D w x) + (α+C)
    linarith [(h.2.2.2 (D w x)).1]
  rw [he, integral_add' hi (integrable_const _)] at hh
  simp only [integral_const, probReal_univ, one_smul] at hh
  change α * (1 + ‖D w‖ ^ p.real) ≤ (∫ x, f (D w x) ∂μQ) + (α+C) at hh
  linarith only [hh]

lemma bounded (h : CellGrowth f p.real α C) (v : ℕ → W) (u : W)
    (ht : Tendsto (fun j => V (v j)) atTop (𝓝 (V u)))
    (hi : ∀ j, Integrable (fun x => f (D (v j) x)) μQ)
    (M : ℝ) (hM : ∀ j, (∫ x, f (D (v j) x) ∂μQ) ≤ M) :
    Bornology.IsBounded (Set.range v) := by
  obtain ⟨B, hB⟩ := (ht.norm.rpow_const (Or.inr p.pos.le)).bddAbove_range
  refine isBounded_iff_forall_norm_le.mpr
    ⟨(B + (M+C)/α) ^ (1/p.real), Set.forall_mem_range.mpr fun j => ?_⟩
  rw [Sobolev.norm_eq Q p]
  apply Real.rpow_le_rpow (by positivity) _ (div_nonneg zero_le_one p.pos.le)
  refine add_le_add (hB (Set.mem_range_self j)) ((le_div_iff₀ h.2.1).mpr ?_)
  linarith [coercive h (v j) (hi j), hM j]

end Affine

/-- Every prescribed matrix and translation give an admissible base for affineRecovery. -/
lemma affineBase {m n : ℕ} (p : Exponent) (A : Gradient m n) (c : State m) :
    ∃ b : W1p (unitCube n) m p,
      (value (unitCube n) m p b : Domain n → State m) =ᵐ[domainMeasure (unitCube n)]
        (fun x => matrixMap A x + c) ∧
      (gradient (unitCube n) m p b : Domain n → Gradient m n) =ᵐ[domainMeasure (unitCube n)]
        (fun _ => A) := by
  obtain ⟨b, hb, hg⟩ := smooth_sobolev_class (unitCube n) (unitCube_isBounded n) p
    (fun x => matrixMap A x + c) ((matrixMap A).contDiff.add contDiff_const)
  refine ⟨b, hb, hg.trans (ae_of_all _ fun x => ?_)⟩
  change classicalGradient (fun y => matrixMap A y + c) x = A
  exact Eq.trans (b := classicalGradient (matrixMap A) x)
    (by simp only [classicalGradient, PiLp.add_apply, fderiv_add_const])
    (classicalGradient_matrixMap A x)

theorem affineRecovery : AffineRecoverySpecs.affineRecovery := by
  intro m n _ _ p α C f h Q μ D A b u hb hu
  let V := value Q m p
  let : IsProbabilityMeasure μ := Affine.cubeProb
  replace hu := Set.mem_ofPred.mp hu
  change u - b ∈ (zeroSubmodule Q m p : Set (W1p Q m p)) at hu
  rw [Sobolev.zero_closure Q p] at hu
  obtain ⟨w, hw, ht⟩ := mem_closure_iff_seq_limit.mp hu
  have tw : Tendsto (fun j => b + w j) atTop (𝓝 u) := by
    simpa using ht.const_add b
  let ε := fun j : ℕ => 1 / ((j : ℝ) + 1)
  have te : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have he (j : ℕ) : 0 < ε j := by unfold ε; positivity
  choose v hv hd hi hc using fun j => Affine.step h A b (w j) hb (hw j) (he j)
  have tv : Tendsto (fun j => V (v j)) atTop (𝓝 (V u)) := by
    have ts : Tendsto (fun j => V (v j) - V (b + w j)) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr
        (squeeze_zero (fun _ => norm_nonneg _) hd te)
    simpa [Function.comp_def] using ts.add ((V.continuous.tendsto u).comp tw)
  obtain ⟨hq, _, _, _, ⟨K, hK⟩, _⟩ := cellEnvelope h
  change Continuous (CellSpecs.value f) at hq
  change ∀ A, |CellSpecs.value f A| ≤ K * (1 + ‖A‖ ^ p.real) at hK
  have tg : Tendsto (fun j => D (b + w j)) atTop (𝓝 (D u)) :=
    (D.continuous.tendsto u).comp tw
  obtain ⟨hqint, tq⟩ := integral_tendsto_of_strong (μ := μ) (p := p.real)
    (Zs := fun j => D (b+w j)) (Z := D u) h.1 hq hK
    (tendsto_iff_norm_sub_tendsto_zero.mp tg)
  have tb := tq.add te
  rw [add_zero] at tb
  obtain ⟨M, hM⟩ := tb.bddAbove_range
  have hbd := Affine.bounded h v u tv hi M fun j =>
    (hc j).trans (hM (Set.mem_range_self j))
  refine ⟨v, hv, Sobolev.weak_of_value Q p h.1 v u hbd tv, hi, hqint (D u), ?_, ?_⟩
  · have hl : IsBoundedUnder (· ≥ ·) atTop (fun j => ∫ x, f (D (v j) x) ∂μ) := by
      refine ⟨-C, ?_⟩
      change ∀ᶠ j in atTop, -C ≤ ∫ x, f (D (v j) x) ∂μ
      refine Eventually.of_forall fun j => le_trans ?_ (Affine.coercive h (v j) (hi j))
      have hn := mul_nonneg h.2.1.le (Real.rpow_nonneg (norm_nonneg (D (v j))) p.real)
      linarith
    refine le_of_forall_gt fun r hr => ?_
    obtain ⟨a, ha, har⟩ := exists_between hr
    exact lt_of_le_of_lt (limsup_le_of_le hl.isCoboundedUnder_le
      ((tb.eventually (gt_mem_nhds ha)).mono fun j hj => (hc j).trans (le_of_lt hj))) har
  · intro r hr
    exact (tb.eventually (gt_mem_nhds hr)).mono fun j hj => lt_of_le_of_lt (hc j) hj

end FourVolumeAnalysis.AN17
