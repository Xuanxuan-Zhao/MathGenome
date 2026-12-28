import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.SmoothRecovery
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.FiniteTests
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.CellGrid

noncomputable section
open MeasureTheory Filter Set VariationalNotes.Sobolev
open VariationalNotes.Sobolev.MinorDivergence VariationalNotes.Sobolev.QuasiconvexTest
open scoped Topology
namespace FourVolumeAnalysis.AN17
open CellGrid
namespace Recovery
variable {m n k : ℕ}

local notation "Q" => (unitCube n : Set (Domain n))

lemma cell_const (i : Index n k) (a : ℝ) :
    (∫ _ in cell i, a) = side k ^ n * a := by
  simpa [setIntegral_const, Measure.real, volume_unitCube] using
    integral_cell i (fun _ => a)

lemma sample [NeZero k] (i : Index n k) : (cell i).Nonempty := by
  by_contra h
  have hk : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  have hp : 0 < side k ^ n := pow_pos (inv_pos.mpr hk) _
  have he := cell_const i 1
  rw [Set.not_nonempty_iff_eq_empty.mp h, setIntegral_empty, mul_one] at he
  exact hp.ne' he.symm

lemma grid_sum (k : ℕ) [NeZero k] {u : Domain n → ℝ} (hu : IntegrableOn u Q) :
    (∫ x in Q, u x) = ∑ i : Index n k, ∫ x in cell i, u x := by
  have hm (i : Index n k) := (cell_open i).measurableSet
  have hd : Pairwise (Function.onFun Disjoint (cell (n := n) (k := k))) :=
    fun _ _ h => Set.disjoint_left.mpr fun _ hx hy => h (cell_unique hx hy)
  have hf : volume Q ≠ ⊤ := by rw [volume_unitCube]; exact ENNReal.one_ne_top
  have hs : (⋃ i : Index n k, cell i) ⊆ Q := iUnion_subset cell_subset
  have hc : IntegrableOn (fun _ : Domain n => (1 : ℝ)) Q := integrableOn_const hf
  have he := integral_iUnion_fintype hm hd (fun i => hc.mono_set (cell_subset i))
  simp only [cell_const, Finset.sum_const, Finset.card_univ, Index, Fintype.card_fun,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, mul_one, side, ← mul_pow,
    mul_inv_cancel₀ (show (k : ℝ) ≠ 0 by exact_mod_cast NeZero.ne k), one_pow] at he
  rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real] at he
  have hv := congrArg ENNReal.ofReal he
  rw [ENNReal.ofReal_toReal ((measure_mono hs).trans_lt (lt_top_iff_ne_top.mpr hf)).ne,
    ENNReal.ofReal_one] at hv
  have ha := ae_eq_of_subset_of_measure_ge hs (by rw [hv, volume_unitCube])
    (MeasurableSet.iUnion hm).nullMeasurableSet hf
  rw [setIntegral_congr_set ha.symm]
  exact integral_iUnion_fintype hm hd (fun i => hu.mono_set (cell_subset i))

lemma small_side (B : ℝ) {e : ℝ} (he : 0 < e) :
    ∀ᶠ k : ℕ in atTop, side k * B < e := by
  have ht : Tendsto side atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  exact (ht.mul_const B).eventually (gt_mem_nhds (by simpa using he))

def Stable (H : Domain n × Domain n → ℝ) (e : ℝ) (k : ℕ) : Prop :=
  ∀ (i : Index n k) (x z : Domain n), x ∈ cell i → z ∈ cell i →
    ∀ y ∈ Q, H (x,y) ≤ H (z,y) + e

lemma stable {H : Domain n × Domain n → ℝ} (hH : Continuous H) {e : ℝ} (he : 0 < e) :
    ∀ᶠ k : ℕ in atTop, Stable H e k := by
  have hc := (unitCube_isBounded n).isCompact_closure
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp
    ((hc.prod hc).uniformContinuousOn_of_continuous hH.continuousOn) e he
  obtain ⟨B,hB⟩ := Metric.isBounded_iff.mp (unitCube_isBounded n)
  filter_upwards [small_side B hδ, eventually_gt_atTop 0] with k hk hk0
  let : NeZero k := ⟨hk0.ne'⟩
  intro i x z hx hz y hy
  have hb := hB (x := localCoord i x) hx (y := localCoord i z) hz
  have hp : (0 : ℝ) < k := by exact_mod_cast hk0
  rw [localCoord, localCoord, dist_smul₀, Real.norm_eq_abs, abs_of_pos hp,
    dist_sub_right] at hb
  have hxz : dist x z < δ := (le_inv_mul_iff₀ hp |>.mpr hb).trans_lt hk
  have h := hd (x,y) ⟨subset_closure (cell_subset i hx), subset_closure hy⟩
    (z,y) ⟨subset_closure (cell_subset i hz), subset_closure hy⟩
    (by rw [Prod.dist_eq]; exact max_lt hxz (by simpa using hδ))
  rw [Real.dist_eq] at h
  linarith [(le_abs_self _).trans h.le]

lemma cube_int {u : Domain n → ℝ} (hu : Continuous u) : IntegrableOn u Q :=
  memLp_one_iff_integrable.mp (continuous_memLp_on_bounded _ (unitCube_isBounded n) hu 1)

lemma compare_cell [NeZero k] (i : Index n k) {u v g : Domain n → ℝ} {a e : ℝ}
    (hu : Continuous u) (hv : Continuous v) (hg : Continuous g)
    (h1 : ∀ x ∈ cell i, u x ≤ v x + e)
    (h2 : ∀ x ∈ cell i, a ≤ g x + e)
    (h3 : (∫ x in cell i, v x) = side k ^ n * a) :
    (∫ x in cell i, u x) ≤ ∫ x in cell i, g x + 2 * e := by
  have hi {w : Domain n → ℝ} (hw : Continuous w) : IntegrableOn w (cell i) :=
    (cube_int hw).mono_set (cell_subset i)
  have he := hi (continuous_const (y := e))
  have h := setIntegral_mono_on (hi hu) ((hi hv).add he) (cell_open i).measurableSet h1
  have h' := setIntegral_mono_on (hi (continuous_const (y := a))) ((hi hg).add he)
    (cell_open i).measurableSet h2
  simp only [Pi.add_apply] at h h'
  rw [integral_add (hi hv) he, h3, cell_const] at h
  rw [integral_add (hi hg) he, cell_const, cell_const] at h'
  rw [integral_add (hi hg) (hi (continuous_const (y := 2 * e))), cell_const]
  linarith

variable [NeZero m] [NeZero n] {f : Gradient m n → ℝ} {Z : Domain n → Gradient m n}

def density (f : Gradient m n → ℝ) (Z : Domain n → Gradient m n)
    (φ : Test m n) (z : Domain n × Domain n) : ℝ :=
  f (Z z.1 + classicalGradient φ z.2)

lemma insert_estimate [NeZero k] (hf : Continuous f) (hZ : Continuous Z)
    {g : Domain n → ℝ} (hg : Continuous g) {e : ℝ}
    (hmin : Stable (fun z : Domain n × Domain n => g z.1) e k)
    (z : Index n k → Domain n) (hz : ∀ i, z i ∈ cell i)
    (φ : Index n k → Test m n) (hφ : ∀ i, g (z i) = cellCost f (Z (z i)) (φ i))
    (hd : ∀ i, Stable (density f Z (φ i)) e k)
    (ξ : Test m n) (hξ : (ξ : Domain n → State m) = CellGrid.insert φ) :
    (∫ x in Q, f (Z x + classicalGradient ξ x)) ≤ ∫ x in Q, g x + 2 * e := by
  have hc := continuous_classicalGradient ξ.contDiff
  have hu : Continuous (fun x => f (Z x + classicalGradient ξ x)) := hf.comp (hZ.add hc)
  have hg' : Continuous (fun x => g x + 2 * e) := hg.add continuous_const
  rw [grid_sum k (cube_int hu), grid_sum k (cube_int hg')]
  apply Finset.sum_le_sum
  intro i _
  apply compare_cell (v := fun x => f (Z (z i) + classicalGradient ξ x))
    (a := g (z i)) (e := e) i hu (hf.comp (continuous_const.add hc)) hg
  · intro x hx
    rw [hξ, gradientOn φ i x hx]
    exact hd i i x (z i) hx (hz i) (localCoord i x) hx
  · intro x hx
    exact hmin i (z i) x (hz i) hx x (cell_subset i hx)
  · rw [hξ, energy φ i _ f hf, hφ i]
    rfl

omit [NeZero m] [NeZero n] in
lemma small_tests (s : Finset (Test m n)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∃ B : ℝ, 0 ≤ B ∧ side k * B < ε ∧
      ∀ φ ∈ s, ∀ x, ‖φ x‖ ≤ B := by
  choose b hb using fun φ : Test m n =>
    φ.hasCompactSupport.exists_bound_of_continuous φ.contDiff.continuous
  obtain ⟨B,hB⟩ := (s.finite_toSet.image b).bddAbove
  filter_upwards [small_side (max 0 B) hε] with k hk
  refine ⟨_, le_max_left _ _, hk, fun φ hφ x => ?_⟩
  exact (hb φ x).trans ((hB (mem_image_of_mem b hφ)).trans (le_max_right _ _))

lemma recover {p α C : ℝ} (h : CellGrowth f p α C) (hZ : Continuous Z)
    {ε : ℝ} (hε : 0 < ε) :
    let μ := domainMeasure (unitCube n)
    ∃ ξ : Test m n,
      (∃ r : ℝ, r < ε ∧ ∀ x, ‖ξ x‖ ≤ r) ∧
      Integrable (fun x => f (Z x + classicalGradient ξ x)) μ ∧
      Integrable (fun x => cellValue f (Z x)) μ ∧
      (∫ x, f (Z x + classicalGradient ξ x) ∂μ) ≤
        (∫ x, cellValue f (Z x) ∂μ) + ε := by
  classical
  let e := ε / 3
  have he : 0 < e := by unfold e; positivity
  have hf : Continuous f := h.2.2.1
  obtain ⟨s,hs,_,hgi,hqi,hcost⟩ := finiteTests h Z hZ.continuousOn e he
  let g := fun x => s.inf' hs (cellCost f (Z x))
  have hg : Continuous g := Continuous.finset_inf'_apply
    (f := fun φ x => cellCost f (Z x) φ) hs fun φ _ => (cellCost_continuous hf φ).comp hZ
  have hd : ∀ᶠ k : ℕ in atTop, ∀ φ ∈ s, Stable (density f Z φ) e k := by
    apply (eventually_all_finset s).mpr
    intro φ _
    exact stable (hf.comp ((hZ.comp continuous_fst).add
      ((continuous_classicalGradient φ.contDiff).comp continuous_snd))) he
  obtain ⟨k,hk,hmin,hstable,B,hB,hsmall,hb⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    ((stable (hg.comp continuous_fst) he).and (hd.and (small_tests s hε)))).exists
  let : NeZero k := ⟨hk.ne'⟩
  choose z hz using fun i : Index n k => sample i
  choose φ hmem hφ using fun i => Finset.exists_mem_eq_inf' hs (cellCost f (Z (z i)))
  obtain ⟨ξ,hξ⟩ := smooth φ
  have hu : Continuous (fun x => f (Z x + classicalGradient ξ x)) :=
    hf.comp (hZ.add (continuous_classicalGradient ξ.contDiff))
  refine ⟨ξ, ⟨side k * B, hsmall, ?_⟩, cube_int hu, hqi, ?_⟩
  · intro x
    rw [hξ]
    exact (bounds φ x).1 B hB fun i => hb _ (hmem i)
  · refine (insert_estimate hf hZ hg hmin z hz φ hφ
      (fun i => hstable _ (hmem i)) ξ hξ).trans ?_
    rw [integral_add (cube_int hg) (cube_int (continuous_const (y := 2 * e))),
      setIntegral_const, Measure.real, volume_unitCube, ENNReal.toReal_one, one_smul]
    change (∫ x in Q, g x) ≤ (∫ x in Q, cellValue f (Z x)) + e at hcost
    change _ ≤ (∫ x in Q, cellValue f (Z x)) + ε
    unfold e at *
    linarith

end Recovery

theorem smoothRecovery : SmoothRecoverySpecs.smoothRecovery := by
  intro m n _ _ f p α C h A ψ ε hε
  exact Recovery.recover (Z := fun x => A + classicalGradient ψ x) h
    (continuous_const.add (continuous_classicalGradient ψ.contDiff)) hε

end FourVolumeAnalysis.AN17
