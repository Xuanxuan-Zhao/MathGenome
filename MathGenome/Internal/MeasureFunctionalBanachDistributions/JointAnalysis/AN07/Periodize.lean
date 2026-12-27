import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.Periodize
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.TestComparison
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.ProductTests
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.TorusProduct
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.PartIV.PeriodicDistributionInterface

noncomputable section
open TopologicalSpace ExpandedFA.Distributions ExpandedFA.PartIV.Periodic
open scoped ContDiff
namespace JointAnalysis.AN07.PeriodBox
variable {d a b : ℕ} (Q : PeriodBox d)

def diagonal : Domain d →L[ℝ] Domain d :=
  ContinuousLinearMap.pi fun i => Q.side i •
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i

lemma point_mem (x : Domain d) :
    Q.point x ∈ Q.region ↔ ∀ i, 0 < x i ∧ x i < 1 := by
  change (∀ i, Q.base i < Q.base i + Q.side i * x i ∧
    Q.base i + Q.side i * x i < Q.base i + Q.side i) ↔ _
  simp only [lt_add_iff_pos_right, add_lt_add_iff_left]
  apply forall_congr'
  intro i
  rw [mul_pos_iff_of_pos_left (Q.pos i), mul_lt_iff_lt_one_right (Q.pos i)]

lemma point_contDiff : ContDiff ℝ ∞ Q.point :=
  (coordinates d).symm.contDiff.comp (contDiff_const.add Q.diagonal.contDiff)

def rescale : TestSpace ℂ Q.region →ₗ[ℂ] EuclideanTests ℂ d where
  toFun f := ⟨f ∘ Q.point, f.contDiff.comp Q.point_contDiff, by
    apply (isCompact_Icc : IsCompact (cube d)).of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ isClosed_Icc
    intro x hx
    have h := (Q.point_mem x).mp (f.tsupport_subset (subset_tsupport f hx))
    exact ⟨fun i => (h i).1.le, fun i => (h i).2.le⟩, Set.subset_univ _⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def periodize : TestSpace ℂ Q.region →ₗ[ℂ] Smooth ℂ d :=
  periodizationLM.comp Q.rescale

lemma no_translate (f : TestSpace ℂ Q.region) {x : Domain d} (hx : x ∈ cube d)
    (n : Lattice d) (hn : n ≠ 0) : x + integerVector n ∉ tsupport (Q.rescale f) := by
  intro ht
  have ht' : Q.point (x + integerVector n) ∈ tsupport f :=
    tsupport_comp_subset_preimage f Q.point_contDiff.continuous ht
  have h := (Q.point_mem _).mp (f.tsupport_subset ht')
  apply hn
  funext i
  have hi : 0 < x i + (n i : ℝ) ∧ x i + (n i : ℝ) < 1 := h i
  have lo : 0 ≤ x i := hx.1 i
  have up : x i ≤ 1 := hx.2 i
  have h1 : (-1 : ℤ) < n i := by exact_mod_cast (show (-1 : ℝ) < n i by linarith)
  have h2 : n i < (1 : ℤ) := by exact_mod_cast (show (n i : ℝ) < 1 by linarith)
  change n i = 0
  omega

lemma lift_cube (f : TestSpace ℂ Q.region) (x : Domain d) (hx : x ∈ cube d) :
    lift (Q.periodize f) x = f (Q.point x) := by
  change lift (periodizationLM (Q.rescale f)) x = _
  rw [lift_periodizationLM, periodizeRaw, finsum_eq_single _ 0]
  · rw [integerVector_zero, add_zero]
    rfl
  · intro n hn
    exact image_eq_zero_of_notMem_tsupport (Q.no_translate f hx n hn)

lemma derivative_cube (f : TestSpace ℂ Q.region) (k : ℕ) (x : Domain d) (hx : x ∈ cube d) :
    iteratedFDeriv ℝ k (lift (Q.periodize f)) x = iteratedFDeriv ℝ k (Q.rescale f) x := by
  have he : lift (Q.periodize f) = periodizeRaw (Q.rescale f) :=
    funext fun y => lift_periodizationLM _ y
  rw [he, iteratedFDeriv_periodizeRaw, finsum_eq_single _ 0]
  · rw [integerVector_zero, add_zero]
  · intro n hn
    by_contra h
    exact Q.no_translate f hx n hn (support_iteratedFDeriv_subset k h)

lemma diagonal_vec (i : Fin d) :
    Q.diagonal (coordinateVector i) = Q.side i • coordinateVector i := by
  funext j
  change Q.side j * coordinateVector i j = Q.side i * coordinateVector i j
  by_cases h : j = i
  · rw [h]
  · simp [coordinateVector, Pi.single_eq_of_ne h]

lemma pullback (f : TestSpace ℂ Q.region) (x : Space d) (hx : x ∈ Q.region) :
    lift (Q.periodize f) (Q.unitCoord x) = f x := by
  have he : Q.point (Q.unitCoord x) = x := by
    ext i
    change Q.base i + Q.side i * ((x i - Q.base i) / Q.side i) = x i
    rw [mul_div_cancel₀ _ (Q.pos i).ne', add_sub_cancel]
  have hi := (Q.point_mem (Q.unitCoord x)).mp (he.symm ▸ hx)
  rw [Q.lift_cube f _ ⟨fun i => (hi i).1.le, fun i => (hi i).2.le⟩, he]

lemma bound (m : ℕ) (K : Compacts (Space d)) (h : (K : Set (Space d)) ⊆ Q.region)
    (f : FixedSupport d ℂ K) :
    smoothPartialSeminorm ℂ d m (Q.periodize (stageInclusion ℂ h f)) ≤
      (1 + ‖Q.side‖)^m * coordinateSupSeminorm ℂ K m f := by
  rw [seminormComparison]
  let g := stepEquiv ℂ K f
  let B := stepSeminorm ℂ (coordCompact K) m g
  have hb : 0 ≤ B := apply_nonneg _ _
  apply (smooth_partial_formula ℂ d m _ _ (mul_nonneg (by positivity) hb)).mpr
  intro k hk w x hx
  rw [Q.derivative_cube _ _ _ hx]
  let G : Domain d → ℂ := fun y => g (Q.base + y)
  have hg : ContDiff ℝ ∞ G := g.contDiff.comp (contDiff_const.add contDiff_id)
  change ‖iteratedFDeriv ℝ k (G ∘ Q.diagonal) x (fun j => coordinateVector (w j))‖ ≤ _
  rw [Q.diagonal.iteratedFDeriv_comp_right hg x (by simp),
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  simp only [diagonal_vec]
  rw [ContinuousMultilinearMap.map_smul_univ, norm_smul]
  refine mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity)
  · rw [norm_prod]
    calc
      _ ≤ ∏ _j : Fin k, (1 + ‖Q.side‖) :=
        Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ =>
          (norm_le_pi_norm Q.side (w j)).trans (le_add_of_nonneg_left zero_le_one)
      _ = (1 + ‖Q.side‖)^k := by simp
      _ ≤ _ := pow_le_pow_right₀ (by simp) hk
  · unfold G
    rw [iteratedFDeriv_comp_add_left]
    exact (step_seminorm_formula ℂ d (coordCompact K) m g B hb).mp le_rfl k hk w _

variable (A : PeriodBox a) (B : PeriodBox b)

lemma region_prod : (A.prod B).region = productOpen A.region B.region := by
  ext z
  change (∀ i, (A.prod B).base i < z i ∧ z i < (A.prod B).base i + (A.prod B).side i) ↔
    (∀ i : Fin a, A.base i < z (i.castAdd b) ∧ z (i.castAdd b) < A.base i + A.side i) ∧
    (∀ j : Fin b, B.base j < z (Fin.natAdd a j) ∧ z (Fin.natAdd a j) < B.base j + B.side j)
  constructor
  · intro h
    exact ⟨fun i => by simpa [prod] using h (i.castAdd b),
      fun j => by simpa [prod] using h (Fin.natAdd a j)⟩
  · rintro ⟨hl, hr⟩ i
    refine Fin.addCases ?_ ?_ i
    · intro j
      simpa [prod] using hl j
    · intro j
      simpa [prod] using hr j

open TorusProductSpec in
lemma product (f : TestSpace ℂ A.region) (g : TestSpace ℂ B.region)
    (h : TestSpace ℂ (A.prod B).region)
    (hh : ∀ z, h z = f (splitCoords a b z).1 * g (splitCoords a b z).2) :
    (A.prod B).periodize h = tensor (A.periodize f) (B.periodize g) := by
  apply Subtype.ext
  funext q
  let x := representative q
  have hx : x ∈ cube (a+b) := representative_mem_cube _
  let y := (blocks a b ℝ x).1
  let z := (blocks a b ℝ x).2
  have hy : y ∈ cube a := ⟨fun i => hx.1 (i.castAdd b), fun i => hx.2 (i.castAdd b)⟩
  have hz : z ∈ cube b := ⟨fun j => hx.1 (Fin.natAdd a j), fun j => hx.2 (Fin.natAdd a j)⟩
  have hl : (splitCoords a b ((A.prod B).point x)).1 = A.point y := by
    ext i
    change (A.prod B).base (i.castAdd b) + (A.prod B).side (i.castAdd b) * y i =
      A.base i + A.side i * y i
    simp [prod]
  have hr : (splitCoords a b ((A.prod B).point x)).2 = B.point z := by
    ext j
    change (A.prod B).base (Fin.natAdd a j) + (A.prod B).side (Fin.natAdd a j) * z j =
      B.base j + B.side j * z j
    simp [prod]
  rw [← quotient_representative q]
  change lift ((A.prod B).periodize h) x = lift (A.periodize f) y * lift (B.periodize g) z
  rw [lift_cube _ _ _ hx, lift_cube _ _ _ hy, lift_cube _ _ _ hz, hh, hl, hr]

theorem periodization : continuation := by
  refine ⟨fun {_} Q => Q.periodize, fun _ Q => Q.pullback, ?_,
    fun _ _ A B => ⟨A.region_prod B, A.product B⟩⟩
  intro d Q m
  exact ⟨(1 + ‖Q.side‖)^m, by positivity, Q.bound m⟩

end JointAnalysis.AN07.PeriodBox
