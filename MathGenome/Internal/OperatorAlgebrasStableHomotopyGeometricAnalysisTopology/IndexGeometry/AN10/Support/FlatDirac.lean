import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Unbounded.SpectralProductAndSumDomains
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.C05_05
import Mathlib.Analysis.Real.Pi.Bounds
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.C04_06
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.FlatDirac
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.TorusFourier

noncomputable section
open MeasureTheory UnitAddTorus FourVolumeAnalysis.AN09 ExpandedFA.Unbounded Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace IndexGeometry.AN10.FlatDirac
open Torus
variable {d : ℕ} {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S]

section
variable (B : Freq d → S →L[ℂ] S)

def blockGraph : Submodule ℂ (H d S × H d S) where
  carrier := {p | ∀ k, p.2 k = B k (p.1 k)}
  zero_mem' := by intro k; exact (map_zero _).symm
  add_mem' := by
    intro x y hx hy k
    change x.2 k + y.2 k = B k (x.1 k + y.1 k)
    rw [hx k, hy k, map_add]
  smul_mem' := by
    intro a x hx k
    change a • x.2 k = B k (a • x.1 k)
    rw [hx k, map_smul]

def diagonal := (blockGraph B).toLinearPMap

lemma diagonal_acts : FlatDirac.Acts (diagonal B) B := by
  intro x y
  unfold diagonal
  rw [Submodule.toLinearPMap_graph_eq]
  · rfl
  intro p hp h
  apply lp.ext
  funext k
  rw [hp k, h]
  exact map_zero _

lemma diag_eval (x : (diagonal B).domain) (k : Freq d) :
    diagonal B x k = B k ((x : H d S) k) :=
  (diagonal_acts B _ _).mp ((diagonal B).mem_graph x) k

lemma diag_single (k : Freq d) (v : S) :
    (lp.single 2 k v, lp.single 2 k (B k v)) ∈ (diagonal B).graph := by
  apply (diagonal_acts B _ _).mpr
  intro j
  by_cases h : j = k <;> simp [lp.single_apply, h]

lemma diag_dense : Dense ((diagonal B).domain : Set (H d S)) := by
  intro x
  apply mem_closure_of_tendsto (lp.hasSum_single (by simp) x)
  exact Eventually.of_forall fun s => (diagonal B).domain.sum_mem fun k _ =>
    LinearPMap.mem_domain_iff.mpr ⟨_, diag_single B k (x k)⟩

lemma diag_sa [CompleteSpace S] (h : ∀ k, star (B k) = B k) :
    SymmetricSpec.selfAdjoint (diagonal B) := by
  have sym (k) (x y : S) : inner ℂ (B k x) y = inner ℂ x (B k y) := by
    simpa only [← ContinuousLinearMap.star_eq_adjoint, h] using
      ContinuousLinearMap.adjoint_inner_left (B k) y x
  refine ⟨diag_dense B, le_antisymm ?_ (LinearPMap.le_of_le_graph ?_)⟩
  · apply LinearPMap.IsFormalAdjoint.le_adjoint (diag_dense B)
    intro x y
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    exact tsum_congr fun k => by rw [diag_eval, diag_eval, sym]
  · change (diagonal B).adjoint.graph ≤ _
    rintro p hp
    obtain ⟨x,rfl⟩ := ((diagonal B).adjoint.mem_graph_iff').mp hp
    apply (diagonal_acts B _ _).mpr
    intro k
    apply ext_inner_right ℂ
    intro v
    obtain ⟨y,hy,hy'⟩ := ((diagonal B).mem_graph_iff).mp (diag_single B k v)
    have he := LinearPMap.adjoint_isFormalAdjoint (diag_dense B) x y
    rw [hy, hy', lp.inner_single_right, lp.inner_single_right, ← sym] at he
    exact he

lemma diag_mem (x : H d S) : x ∈ (diagonal B).domain ↔
    Summable (fun k => ‖B k (x k)‖ ^ 2) := by
  rw [LinearPMap.mem_domain_iff]
  constructor
  · rintro ⟨y,hy⟩
    simp_rw [← (diagonal_acts B x y).mp hy]
    simpa using (memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)).mp y.property
  · intro h
    exact ⟨⟨_, (memℓp_gen_iff (by norm_num)).mpr (by simpa using h :
      Summable (fun k => ‖B k (x k)‖ ^ (2 : ENNReal).toReal))⟩,
      (diagonal_acts B _ _).mpr fun _ => rfl⟩
end

lemma character_derivative (k : Freq d) (j : Fin d) (x : T d) :
    HasDerivAt (fun t : ℝ => mFourier k (x + project (Pi.single j t)))
      (2 * Real.pi * Complex.I * (k j : ℂ) * mFourier k x) 0 := by
  have e : (fun t : ℝ => mFourier k (x + project (Pi.single j t))) =
      fun t : ℝ => mFourier k x * fourier (k j) (t : UnitAddCircle) := by
    funext t
    simp only [mFourier, ContinuousMap.coe_mk, Pi.add_apply, project, fourier_apply,
      smul_add, AddCircle.toCircle_add, Circle.coe_mul, Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_eq_single j]
    · simp
    · intro i _ h; simp [Pi.single_eq_of_ne h]
    · simp
  rw [e]
  simpa [mul_comm] using ((hasDerivAt_fourier 1 (k j) 0).const_mul (mFourier k x))

lemma partial_formula (k : Freq d) (j : Fin d) (x : T d) :
    partialMode k j x = 2 * Real.pi * Complex.I * (k j : ℂ) * mFourier k x := by
  exact (character_derivative k j x).deriv

lemma block_star [CompleteSpace S] {c : Fin d → S →L[ℂ] S} (hc : Clifford c)
    (k : Freq d) : star (block c k) = block c k := by
  simp [block, star_sum, hc.1]

lemma block_sq [CompleteSpace S] {c : Fin d → S →L[ℂ] S} (hc : Clifford c)
    (k : Freq d) (v : S) : block c k (block c k v) = weight k ^ 2 • v := by
  let A := ∑ j, (k j : ℝ) • c j
  have anti (j) : c j * A + A * c j = (2 * (k j : ℝ)) • (1 : S →L[ℂ] S) := by
    simp only [A, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib,
      mul_smul_comm, smul_mul_assoc, ← smul_add, hc.2]
    simp [smul_ite, two_smul, two_mul, add_smul]
  have hh : A * A + A * A = (2 * ∑ j, (k j : ℝ)^2) • (1 : S →L[ℂ] S) := by
    conv => lhs; lhs; lhs; unfold A
    conv => lhs; rhs; rhs; unfold A
    simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
      mul_smul_comm, smul_mul_assoc, ← smul_add, anti, smul_smul,
      Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro j _
    ring_nf
  have h : A * A = (∑ j, (k j : ℝ)^2) • (1 : S →L[ℂ] S) := by
    rw [two_mul, add_smul] at hh
    rw [← two_smul ℝ, ← two_smul ℝ] at hh
    exact smul_right_injective _ (two_ne_zero : (2 : ℝ) ≠ 0) hh
  change ((2 * Real.pi : ℝ) • A) (((2 * Real.pi : ℝ) • A) v) = _
  rw [smul_apply, smul_apply, A.map_smul_of_tower,
    ← mul_apply_eq_comp, h]
  rw [weight, mul_pow, lengthK, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp [smul_smul, pow_two, mul_assoc]

section
variable [CompleteSpace S] {c : Fin d → S →L[ℂ] S}

lemma block_norm (hc : Clifford c) (k : Freq d) (v : S) :
    ‖block c k v‖ ^ 2 = weight k ^ 2 * ‖v‖ ^ 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← ContinuousLinearMap.adjoint_inner_left,
    ← ContinuousLinearMap.star_eq_adjoint, block_star hc, block_sq hc,
    ← Complex.coe_smul, inner_smul_left]
  simp [pow_two]

omit [CompleteSpace S] in
lemma block_mode (c : Fin d → S →L[ℂ] S) (k : Freq d) (v : S) :
    -Complex.I • ∑ j, c j (partialMode k j 0 • v) = block c k v := by
  have h0 : mFourier k 0 = 1 := by simp [mFourier]
  simp only [partial_formula, h0, mul_one, map_smul, Finset.smul_sum, block,
    smul_apply, sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Complex.coe_smul, ← Complex.coe_smul (k j : ℝ), smul_smul, smul_smul]
  congr 1
  push_cast
  linear_combination -2 * Real.pi * (k j : ℂ) * Complex.I_sq

omit [CompleteSpace S] in
/-- The differential expression on arbitrary finite sums of spinor modes. -/
lemma differential_polynomial (c : Fin d → S →L[ℂ] S) (s : Finset (Freq d))
    (v : Freq d → S) (x : T d) :
    -Complex.I • (∑ j, c j (deriv (fun t : ℝ =>
      ∑ k ∈ s, mode k (v k) (x + project (Pi.single j t))) 0)) =
      ∑ k ∈ s, mode k (block c k (v k)) x := by
  have hd (j : Fin d) :
      deriv (fun t : ℝ => ∑ k ∈ s, mode k (v k) (x + project (Pi.single j t))) 0 =
        ∑ k ∈ s, partialMode k j x • v k := by
    apply HasDerivAt.deriv
    apply HasDerivAt.fun_sum
    intro k _
    rw [partial_formula]
    exact (character_derivative k j x).smul_const (v k)
  simp_rw [hd, map_sum]
  rw [Finset.sum_comm, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k _
  change _ = mFourier k x • block c k (v k)
  rw [← block_mode, smul_comm (mFourier k x)]
  conv => rhs; arg 2; rw [Finset.smul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [← map_smul, partial_formula, partial_formula, smul_smul,
    show mFourier k 0 = 1 by simp [mFourier], mul_one, mul_comm (mFourier k x)]

lemma core (hc : Clifford c) :
    closure (PolyGraph c) = ((diagonal (block c)).graph : Set _) := by
  have sa : diagonal (block c) = (diagonal (block c)).adjoint :=
    (diag_sa _ (block_star hc)).2
  have cl : (diagonal (block c)).IsClosed := by
    rw [sa]; exact LinearPMap.adjoint_isClosed (diag_dense _)
  apply Set.Subset.antisymm
  · apply closure_minimal _ cl
    apply Submodule.span_le.mpr
    rintro _ ⟨k,v,rfl⟩
    rw [block_mode]
    exact diag_single _ _ _
  · rintro ⟨x,y⟩ h
    have e := (diagonal_acts _ x y).mp h
    apply mem_closure_of_tendsto ((lp.hasSum_single (by simp) x).prodMk
      (lp.hasSum_single (by simp) y))
    refine Eventually.of_forall fun s => ?_
    apply Submodule.sum_mem
    intro k _
    apply Submodule.subset_span
    exact ⟨k,x k, by rw [block_mode, e k]⟩

lemma weighted (hc : Clifford c) (x : H d S) :
    x ∈ (diagonal (block c)).domain ↔ Summable (fun k => lengthK k ^ 2 * ‖x k‖ ^ 2) := by
  rw [diag_mem]
  simp_rw [block_norm hc, weight, mul_pow (2 * Real.pi), mul_assoc ((2 * Real.pi) ^ 2)]
  exact summable_mul_left_iff (by positivity : (2 * Real.pi) ^ 2 ≠ 0)
end

def radial (S : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S] (k : Freq d) :
    S →L[ℂ] S := weight k • (1 : S →L[ℂ] S)

lemma weight_pos (k : Freq d) : 0 ≤ weight k := by unfold weight lengthK; positivity

lemma radial_positive (x : (diagonal (radial (d := d) S)).domain) :
    0 ≤ (inner ℂ (x : H d S) (diagonal (radial S) x)).re := by
  rw [lp.inner_eq_tsum, Complex.re_tsum (lp.summable_inner _ _)]
  apply tsum_nonneg
  intro k
  rw [diag_eval, radial, smul_apply, one_apply_eq_self, ← Complex.coe_smul,
    inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_nonneg (weight_pos _) (inner_self_nonneg (𝕜 := ℂ))

lemma radial_sq [CompleteSpace S] {c : Fin d → S →L[ℂ] S} (hc : Clifford c)
    (x z : H d S) :
    SquareGraph (diagonal (radial S)) x z ↔ SquareGraph (diagonal (block c)) x z := by
  have mem : x ∈ (diagonal (radial S)).domain ↔ x ∈ (diagonal (block c)).domain := by
    rw [diag_mem, diag_mem]
    simp only [block_norm hc, radial, smul_apply, one_apply_eq_self, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]
  constructor
  · rintro ⟨y,h,g⟩
    let v : (diagonal (block c)).domain := ⟨x,mem.mp (LinearPMap.mem_domain_iff.mpr ⟨y,h⟩)⟩
    refine ⟨_, (diagonal _).mem_graph v, (diagonal_acts _ _ _).mpr fun k => ?_⟩
    rw [(diagonal_acts _ _ _).mp g, (diagonal_acts _ _ _).mp h, diag_eval, block_sq hc]
    simp [radial, smul_smul, pow_two,v]
  · rintro ⟨y,h,g⟩
    let v : (diagonal (radial S)).domain := ⟨x,mem.mpr (LinearPMap.mem_domain_iff.mpr ⟨y,h⟩)⟩
    refine ⟨_, (diagonal _).mem_graph v, (diagonal_acts _ _ _).mpr fun k => ?_⟩
    rw [(diagonal_acts _ _ _).mp g, (diagonal_acts _ _ _).mp h, diag_eval, block_sq hc]
    simp [radial, smul_smul, pow_two,v]

lemma length_ge (k : Freq d) : ‖k‖ ≤ weight k := by
  have h : ‖k‖ ≤ lengthK k := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro i
    rw [Int.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun j => (k j : ℝ)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  exact h.trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) (by linarith [Real.pi_gt_three]))

def cutoff (s : Finset (Freq d)) : H d S →L[ℂ] H d S :=
  ∑ k ∈ s, (lp.singleContinuousLinearMap ℂ (fun _ : Freq d => S) 2 k).comp
    (lp.evalCLM ℂ _ 2 k)

lemma cutoff_eval (s : Finset (Freq d)) (x : H d S) (k : Freq d) :
    cutoff s x k = if k ∈ s then x k else 0 := by
  rw [cutoff, sum_apply]
  change (∑ j ∈ s, lp.single (E := fun _ : Freq d => S) 2 j (x j)) k = _
  rw [lp.coeFn_sum, Finset.sum_apply]
  exact Finset.sum_pi_single k (⇑x) s

lemma cutoff_compact [FiniteDimensional ℂ S] (s : Finset (Freq d)) :
    IsCompactOperator (cutoff (S := S) s) := by
  classical
  let : ProperSpace S := FiniteDimensional.proper ℂ S
  induction s using Finset.induction_on with
  | empty => simp only [cutoff, Finset.sum_empty]; exact isCompactOperator_zero
  | @insert k s hk ih =>
    rw [cutoff, Finset.sum_insert hk]
    let A : S →L[ℂ] H d S := lp.singleContinuousLinearMap ℂ (fun _ : Freq d => S) 2 k
    let B : H d S →L[ℂ] S := lp.evalCLM ℂ (fun _ : Freq d => S) 2 k
    have ha := isCompactOperator_of_locallyCompactSpace_rng A
    have hb : IsCompactOperator (A.comp B) := ha.comp_clm B
    exact hb.add ih

omit [InnerProductSpace ℂ S] in
lemma norm_bound (x y : H d S) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ k, ‖x k‖ ≤ r * ‖y k‖) : ‖x‖ ≤ r * ‖y‖ := by
  have hn (v : H d S) : HasSum (fun i => ‖v i‖^2) (‖v‖^2) := by
    simpa using lp.hasSum_norm (by norm_num) v
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow]
  refine hasSum_le ?_ (hn x) ((hn y).mul_left _)
  intro i
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h i) 2

lemma compact [FiniteDimensional ℂ S] [CompleteSpace S]
    {c : Fin d → S →L[ℂ] S} (hc : Clifford c) :
    Triple.Spec.CompactResolvent (diagonal (block c)) := by
  obtain ⟨R,hl,hr,hR⟩ := nonreal_inverse _ (diag_sa _ (block_star hc)) Complex.I (by simp)
  simp only [Complex.I_im, abs_one, inv_one] at hR
  refine ⟨R, ?_, fun y => ?_, hl⟩
  · apply isCompactOperator_of_tendsto (F := fun s : Finset (Freq d) =>
      (cutoff s).comp R) (l := atTop) _ (Eventually.of_forall fun s => (cutoff_compact s).comp_clm R)
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    have fin : (Metric.closedBall (0 : Freq d) (4 / ε)).Finite :=
      (isCompact_closedBall _ _).finite ⟨inferInstance⟩
    filter_upwards [eventually_ge_atTop fin.toFinset] with s hs
    rw [dist_eq_norm, norm_sub_rev]
    apply lt_of_le_of_lt _ (half_lt_self he)
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro y
    obtain ⟨x,hx,hy⟩ := hr y
    have hb : ‖diagonal (block c) x‖ ≤ 2 * ‖y‖ := by
      rw [sub_eq_iff_eq_add.mp hy, hx]
      apply (norm_add_le _ _).trans
      rw [norm_smul, Complex.norm_I, one_mul, two_mul]
      exact add_le_add le_rfl ((R.le_opNorm y).trans (mul_le_of_le_one_left (norm_nonneg _) hR))
    apply le_trans (b := ε / 4 * ‖diagonal (block c) x‖)
    · apply norm_bound _ _ (by positivity)
      intro k
      change ‖R y k - cutoff s (R y) k‖ ≤ _
      rw [cutoff_eval]
      split
      · rw [sub_self, norm_zero]; positivity
      next hk =>
        have hk' : 4 / ε < ‖k‖ := by
          by_contra! hn
          exact hk (hs (fin.mem_toFinset.mpr (by simpa [Metric.mem_closedBall] using hn)))
        rw [sub_zero, ← hx, diag_eval]
        have heq : ‖block c k ((x : H d S) k)‖ = weight k * ‖(x : H d S) k‖ := by
          apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (weight_pos _) (norm_nonneg _))).mp
          rw [block_norm hc, mul_pow]
        rw [heq, ← mul_assoc]
        apply le_mul_of_one_le_left (norm_nonneg _)
        linarith [(div_lt_iff₀ he).mp (hk'.trans_le (length_ge k))]
    · nlinarith [mul_le_mul_of_nonneg_left hb he.le]
  · obtain ⟨x,hx,hy⟩ := hr y
    rw [← hx]
    exact ⟨x.property,hy⟩

theorem dirac : Specs.dirac := by
  intro d _ S _ _ _ _ c hc
  let : CompleteSpace S := FiniteDimensional.complete ℂ S
  exact ⟨partial_formula, block_sq hc, diagonal (block c), diagonal (radial S),
    diagonal_acts _, core hc, weighted hc, diag_sa _ (block_star hc), compact hc,
    diagonal_acts _, diag_sa _ (by intro k; simp [radial]), radial_positive, radial_sq hc⟩

section
abbrev Space (d : ℕ) (S : Type) [NormedAddCommGroup S] := Lp S 2 (haar d)

def multiply (f : C(T d,ℂ)) (x : Space d S) : Space d S :=
  ((Lp.memLp x).of_le_mul (f := fun t => f t • x t) (c := ‖f‖)
    (f.continuous.aestronglyMeasurable.smul (Lp.aestronglyMeasurable x))
    (Eventually.of_forall fun t => by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm t) (norm_nonneg _))).toLp _

lemma multiply_ae (f : C(T d,ℂ)) (x : Space d S) :
    ∀ᵐ t ∂haar d, multiply f x t = f t • x t := MemLp.coeFn_toLp _

def multOp (f : C(T d,ℂ)) : Space d S →L[ℂ] Space d S :=
  LinearMap.mkContinuous
    { toFun := multiply f
      map_add' := by
        intro x y
        apply Lp.ext
        filter_upwards [multiply_ae f (x+y), Lp.coeFn_add x y, multiply_ae f x,
          multiply_ae f y, Lp.coeFn_add (multiply f x) (multiply f y)] with t h h' hx hy ht
        rw [ht, Pi.add_apply, hx, hy, h, h', Pi.add_apply, smul_add]
      map_smul' := by
        intro a x
        change multiply f (a • x) = a • multiply f x
        apply Lp.ext
        filter_upwards [multiply_ae f (a • x), Lp.coeFn_smul a x, multiply_ae f x,
          Lp.coeFn_smul a (multiply f x)] with t h h' hx ht
        rw [ht, Pi.smul_apply, hx, h, h', Pi.smul_apply, smul_comm] }
    ‖f‖ (by
      intro x
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [multiply_ae f x] with t h
      change ‖multiply f x t‖ ≤ _
      rw [h,norm_smul]
      exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm t) (norm_nonneg _))

variable [CompleteSpace S]
def multRep : C(T d,ℂ) →⋆ₐ[ℂ] (Space d S →L[ℂ] Space d S) where
  toFun := multOp
  map_add' f g := by
    apply ContinuousLinearMap.ext; intro x
    change multiply (f+g) x = multiply f x + multiply g x
    apply Lp.ext
    filter_upwards [multiply_ae (f+g) x, multiply_ae f x, multiply_ae g x,
      Lp.coeFn_add (multiply f x) (multiply g x)] with t h hf hg ht
    rw [ht, Pi.add_apply, hf, hg, h, ContinuousMap.add_apply, add_smul]
  map_mul' f g := by
    apply ContinuousLinearMap.ext; intro x
    change multiply (f*g) x = multiply f (multiply g x)
    apply Lp.ext
    filter_upwards [multiply_ae (f*g) x, multiply_ae f (multiply g x),
      multiply_ae g x] with t h hf hg
    rw [hf,hg,h,ContinuousMap.mul_apply,mul_smul]
  map_one' := by
    apply ContinuousLinearMap.ext; intro x
    change multiply (1 : C(T d,ℂ)) x = x
    apply Lp.ext
    filter_upwards [multiply_ae 1 x] with t h
    rw [h,ContinuousMap.one_apply,one_smul]
  map_zero' := by
    apply ContinuousLinearMap.ext; intro x
    change multiply (0 : C(T d,ℂ)) x = 0
    apply Lp.ext
    filter_upwards [multiply_ae 0 x, Lp.coeFn_zero S 2 (haar d)] with t h hz
    rw [h,ContinuousMap.zero_apply,zero_smul,hz]; rfl
  commutes' a := by
    apply ContinuousLinearMap.ext; intro x
    change multiply (algebraMap ℂ C(T d,ℂ) a) x = a • x
    apply Lp.ext
    filter_upwards [multiply_ae (algebraMap ℂ C(T d,ℂ) a) x, Lp.coeFn_smul a x] with t h ht
    rw [h, ht]; rfl
  map_star' f := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.eq_adjoint_iff]
    intro x y
    change inner ℂ (multiply (star f) x) y = inner ℂ x (multiply f y)
    rw [L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [multiply_ae (star f) x, multiply_ae f y] with t h ht
    simp [h,ht,inner_smul_left,inner_smul_right]

lemma faithful [Nontrivial S] : Function.Injective (multRep (d := d) (S := S)) := by
  intro f g h
  obtain ⟨v,hv⟩ := exists_ne (0 : S)
  let x := Lp.const 2 (haar d) v
  have e : multiply f x = multiply g x := DFunLike.congr_fun h x
  apply DFunLike.coe_injective
  apply MeasureTheory.Measure.eq_of_ae_eq (μ := haar d) _ f.continuous g.continuous
  filter_upwards [multiply_ae f x, multiply_ae g x, Lp.coeFn_const 2 (haar d) v] with t hf hg ht
  rw [e,hg] at hf
  change x t = v at ht
  rw [ht] at hf
  exact smul_left_injective ℂ hv hf.symm
end

theorem action : Specs.action := by
  intro d _ S _ _ _ _
  let : CompleteSpace S := FiniteDimensional.complete ℂ S
  obtain ⟨U,hu⟩ := Torus.unitary d S
  refine ⟨U, U.conjStarAlgEquiv.toStarAlgHom.comp multRep, hu, ?_,
    U.conjStarAlgEquiv.injective.comp faithful, ?_⟩
  · intro k v
    apply lp.ext
    funext j
    rw [hu]
    have h : mFourierCoeff ((mode k v).toLp 2 (haar d) ℂ) j =
        mFourierCoeff (mFourier k) j • v := by
      unfold mFourierCoeff
      rw [← integral_smul_const]
      apply integral_congr_ae
      filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (haar d) (mode k v)] with t ht
      rw [ht]
      exact (smul_assoc _ _ _).symm
    obtain ⟨b,hb,hb'⟩ := Torus.scalar d
    have he := b.repr_self k
    rw [hb] at he
    rw [h, ← mFourierCoeff_toLp, ← hb']
    change b.repr (mFourierLp 2 k) j • v = _
    rw [he, lp.single_apply, lp.single_apply]
    by_cases hj : j = k <;> simp [hj]
  · intro f x
    change ∀ᵐ t ∂haar d, U.symm (U (multiply f (U.symm (U x)))) t = _
    simp only [U.symm_apply_apply]
    exact multiply_ae f x

namespace Exterior
abbrev Face (d : ℕ) := Finset (Fin d)
abbrev e (s : Face d) : Wedge d := EuclideanSpace.single s 1

def toggle (j : Fin d) (s : Face d) := if j ∈ s then s.erase j else insert j s
def sign (j : Fin d) (s : Face d) : ℂ := (-1) ^ (s.filter (· < j)).card

lemma toggle_mem (i j : Fin d) (s : Face d) :
    i ∈ toggle j s ↔ if i = j then j ∉ s else i ∈ s := by
  unfold toggle
  split_ifs <;> simp_all

@[simp] lemma twice (j : Fin d) (s : Face d) : toggle j (toggle j s) = s := by
  ext i
  by_cases h : i = j <;> simp [toggle_mem,h]

lemma commute (i j : Fin d) (s : Face d) : toggle i (toggle j s) = toggle j (toggle i s) := by
  ext k
  simp only [toggle_mem]
  split_ifs <;> grind

lemma sign_insert (i j : Fin d) (s : Face d) (hj : j ∉ s) :
    sign i (insert j s) = if j < i then -sign i s else sign i s := by
  by_cases h : j < i <;> simp [sign, Finset.filter_insert, h, hj, pow_succ]

lemma sign_toggle (i j : Fin d) (s : Face d) :
    sign i (toggle j s) = if j < i then -sign i s else sign i s := by
  unfold toggle
  split
  next h =>
    have t := sign_insert i j (s.erase j) (Finset.notMem_erase _ _)
    rw [Finset.insert_erase h] at t
    by_cases hij : j < i <;> simp [hij] at t ⊢ <;> simp [t]
  next h => exact sign_insert i j s h

def creation (j : Fin d) : Wedge d →L[ℂ] Wedge d :=
  ((EuclideanSpace.basisFun (Face d) ℂ).toBasis.constr ℂ
    (fun s => if j ∈ s then 0 else sign j s • e (toggle j s))).toContinuousLinearMap

lemma creation_e (j : Fin d) (s : Face d) :
    creation j (e s) = if j ∈ s then 0 else sign j s • e (toggle j s) := by
  let b := (EuclideanSpace.basisFun (Face d) ℂ).toBasis
  have eb : e s = b s := by simp [b,e]
  rw [eb]
  exact b.constr_basis ℂ _ s

lemma contraction_e (j : Fin d) (s : Face d) :
    star (creation j) (e s) = if j ∈ s then sign j s • e (toggle j s) else 0 := by
  ext t
  have he (x : Wedge d) : inner ℂ (e t) x = x t := by
    simp [e, EuclideanSpace.inner_single_left]
  rw [← he, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    creation_e]
  by_cases ht : t = toggle j s
  · subst t
    have hs : conj (sign j s) = sign j s := by simp [sign]
    by_cases h : j ∈ s <;> simp [toggle_mem, h, inner_smul_left, e,
      sign_toggle, hs]
  · have hn : toggle j t ≠ s := fun h => ht (by rw [← h, twice])
    split_ifs <;> simp [e, inner_smul_left, EuclideanSpace.inner_single_left,
      ht, hn]

def gamma (j : Fin d) := creation j + star (creation j)

lemma gamma_e (j : Fin d) (s : Face d) : gamma j (e s) = sign j s • e (toggle j s) := by
  rw [gamma, _root_.add_apply, creation_e, contraction_e]
  split <;> simp

lemma relations (i j : Fin d) :
    gamma i * gamma j + gamma j * gamma i =
      if i = j then 2 • (1 : Wedge d →L[ℂ] Wedge d) else 0 := by
  apply ContinuousLinearMap.coe_injective
  apply (EuclideanSpace.basisFun (Face d) ℂ).toBasis.ext
  intro s
  have eb : (EuclideanSpace.basisFun (Face d) ℂ).toBasis s = e s := by simp [e]
  rw [eb]
  change (_ : Wedge d →L[ℂ] Wedge d) (e s) = (_ : Wedge d →L[ℂ] Wedge d) (e s)
  simp only [_root_.add_apply, mul_apply_eq_comp, gamma_e, map_smul,
    smul_smul, sign_toggle, commute i j s]
  rcases lt_trichotomy i j with h|h|h
  · simp [h,h.ne,not_lt_of_ge h.le,mul_comm]
  · subst j
    have hs : sign i s * sign i s = 1 := by
      rw [sign, ← mul_pow]; simp
    simp [hs, two_smul]
  · simp [h,h.ne',not_lt_of_ge h.le,mul_comm]

end Exterior

theorem exterior : Specs.exterior := by
  intro d _
  refine ⟨Exterior.creation, ?_, fun j => by simp [add_comm], Exterior.relations⟩
  intro j s
  rw [Exterior.creation_e]
  by_cases h : j ∈ s <;> simp [Exterior.toggle,h,Exterior.e,Exterior.sign]

open ExpandedFA.SpectralMeasure ExpandedFA.Unbounded.MeasurableSpectralCalculus
open ExpandedFA.Unbounded.SpectralProductAndSumDomains
open ExpandedFA.Unbounded.UnboundedNormalSpectralTheorem

section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    {E : ProjectionValuedMeasure ℝ V}

def absSymbol (t : ℝ) : ℂ := Complex.ofReal |t|

lemma abs_eigen (C : BoundedRealization E) (x : V) (a : ℝ)
    (hx : (x, (a : ℂ) • x) ∈ (measurableIntegral C Complex.ofReal).graph) :
    (x, (↑|a| : ℂ) • x) ∈ (measurableIntegral C absSymbol).graph := by
  let g : ℝ → ℂ := fun t => ↑((|t| - |a|) / (t - a))
  have hg : ExpandedFA.SpectralMeasure.Spec.IsBoundedMeasurable g := by
    refine ⟨by unfold g; fun_prop, 1, fun t => ?_⟩
    simp only [g, Complex.norm_real, Real.norm_eq_abs, abs_div]
    exact div_le_one_of_le₀ (abs_abs_sub_abs_le_abs_sub _ _) (abs_nonneg _)
  have hi : Measurable Complex.ofReal := by fun_prop
  have ha : Measurable absSymbol := by unfold absSymbol; fun_prop
  have hb (t : ℝ) : ‖absSymbol t‖ ≤ ‖(t : ℂ)‖ := by simp [absSymbol]
  apply (mem_graph_iff_piece C hi ha hb _ _).mpr
  intro n
  let P := cutoffIndicator Complex.ofReal n
  let T := piece Complex.ofReal Complex.ofReal n
  let B := piece Complex.ofReal absSymbol n
  have hp := boundedMeasurable_cutoffIndicator hi n
  have ht := bounded_piece hi hi (fun _ => le_rfl) n
  have hB := bounded_piece hi ha hb n
  have eq : B + (a : ℂ) • (g * P) = (↑|a| : ℂ) • P + g * T := by
    funext t
    by_cases h : |t| ≤ (n : ℝ)
    · simp [B,P,T,piece,cutoffIndicator,h,absSymbol,g]
      by_cases he : t = a
      · simp [he]
      have hn : (t : ℂ) - a ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast he)
      field_simp
      ring
    · simp [B,P,T,piece,cutoffIndicator,h]
  have e := congrArg (fun f => C.integral f x) eq
  have et : C.integral T x = C.integral P ((a : ℂ) • x) :=
    (mem_graph_iff_piece C hi hi (fun _ => le_rfl) _ _).mp hx n
  change ExpandedFA.SpectralMeasure.Spec.IsBoundedMeasurable P at hp
  change ExpandedFA.SpectralMeasure.Spec.IsBoundedMeasurable T at ht
  change ExpandedFA.SpectralMeasure.Spec.IsBoundedMeasurable B at hB
  simp only [C.add _ _ hB ((hg.mul hp).smul _), C.add _ _ (hp.smul _) (hg.mul ht),
    C.smul _ _ (hg.mul hp), C.smul _ _ hp, C.mul _ _ hg hp, C.mul _ _ hg ht,
    _root_.add_apply, smul_apply, mul_apply_eq_comp, et, map_smul] at e
  rw [map_smul]
  exact add_right_cancel e
end

section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    {E : ProjectionValuedMeasure ℝ V}

lemma abs_pair (C : BoundedRealization E) (x y : V) (a : ℝ) (ha : 0 ≤ a)
    (hx : (x,y) ∈ (measurableIntegral C Complex.ofReal).graph)
    (hy : (y,(a : ℂ)^2 • x) ∈ (measurableIntegral C Complex.ofReal).graph)
    (hz : a = 0 → y = 0) :
    (x, (a : ℂ) • x) ∈ (measurableIntegral C absSymbol).graph := by
  by_cases he : a = 0
  · have e : y = (a : ℂ) • x := by simp [he,hz he]
    rw [e] at hx
    simpa only [abs_of_nonneg ha] using abs_eigen C x a hx
  let D := (measurableIntegral C Complex.ofReal).graph
  have h₁ : ((a : ℂ) • x + y, (a : ℂ) • ((a : ℂ) • x + y)) ∈ D := by
    rw [smul_add, smul_smul, ← pow_two, add_comm ((a : ℂ)^2 • x)]
    exact D.add_mem (D.smul_mem (a : ℂ) hx) hy
  have h₂ : ((a : ℂ) • x - y, ((-a : ℝ) : ℂ) • ((a : ℂ) • x - y)) ∈ D := by
    rw [Complex.ofReal_neg, neg_smul, smul_sub, smul_smul, ← pow_two, neg_sub]
    exact D.sub_mem (D.smul_mem (a : ℂ) hx) hy
  let L := (measurableIntegral C absSymbol).graph
  have h := L.add_mem (abs_eigen C _ a h₁) (abs_eigen C _ (-a) h₂)
  simp only [abs_neg, abs_of_nonneg ha, Prod.mk_add_mk, ← smul_add,
    add_add_sub_cancel, ← two_smul ℂ] at h
  have hn : (2 : ℂ) * a ≠ 0 := by exact mul_ne_zero two_ne_zero (by exact_mod_cast he)
  have e : (2 * (a : ℂ)) • (x, (a : ℂ) • x) ∈ L := by
    rw [Prod.smul_mk, smul_comm _ (a : ℂ), mul_smul]
    exact h
  simpa only [inv_smul_smul₀ hn] using L.smul_mem (2 * (a : ℂ))⁻¹ e
end

/-- The same PVM implements the Dirac operator and the radial modulus in
the sense used in Triple.Spec.Regular. -/
theorem spectral_blocks [CompleteSpace S] {c : Fin d → S →L[ℂ] S} (hc : Clifford c) :
    ∃ E : ProjectionValuedMeasure ℝ (H d S),
      PVMSpec.pvmIntegralValue E Complex.ofReal = diagonal (block c) ∧
      PVMSpec.pvmIntegralValue E (fun t => Complex.ofReal |t|) = diagonal (radial S) := by
  let D := diagonal (block c)
  have hd := diag_sa _ (block_star hc)
  have he : D.adjoint = D := hd.2.symm
  have hcl : D.IsClosed := he ▸ LinearPMap.adjoint_isClosed hd.1
  obtain ⟨E,C,hC,_⟩ := (selfadjoint_spectral (H d S) D hd.1 hcl he).1
  have law := ((realizationLaws E).2 C).2.2
  have hi : Measurable Complex.ofReal := by fun_prop
  have ha : Measurable absSymbol := by unfold absSymbol; fun_prop
  refine ⟨E, (law _ hi).symm.trans hC, (law _ ha).symm.trans ?_⟩
  let L := measurableIntegral C absSymbol
  have hs (k : Freq d) (v : S) :
      (lp.single 2 k v, lp.single 2 k (radial S k v)) ∈ L.graph := by
    rw [radial, smul_apply, one_apply_eq_self, ← Complex.coe_smul, lp.single_smul]
    apply abs_pair C _ (lp.single 2 k (block c k v)) _ (weight_pos k)
    · rw [hC]; exact diag_single _ _ _
    · rw [hC, ← lp.single_smul, ← Complex.ofReal_pow, Complex.coe_smul, ← block_sq hc]
      exact diag_single _ _ _
    · intro hz
      have hn := block_norm hc k v
      rw [hz,zero_pow (by decide : 2 ≠ 0),zero_mul] at hn
      rw [norm_eq_zero.mp (sq_eq_zero_iff.mp hn), lp.single_zero]
  apply LinearPMap.ext
  · apply Submodule.ext
    intro x
    have hdom : x ∈ (measurableIntegral C absSymbol).domain ↔ x ∈ D.domain := by
      rw [← hC, measurableIntegral_domain C ha, measurableIntegral_domain C hi]
      simp [SquareIntegrable, absSymbol]
    rw [hdom, diag_mem, diag_mem]
    simp only [block_norm hc, radial, smul_apply, one_apply_eq_self, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]
  intro x hx hy
  let y := diagonal (radial S) ⟨x,hy⟩
  apply L.mem_graph_snd_inj (L.mem_graph ⟨x,hx⟩) _ rfl
  have cl : _root_.IsClosed (L.graph : Set (H d S × H d S)) := (measurable_spectral_calculus C _ ha).2.2.1
  apply cl.mem_of_tendsto ((lp.hasSum_single (by simp) x).prodMk (lp.hasSum_single (by simp) y))
  refine Eventually.of_forall fun s => L.graph.sum_mem fun k _ => ?_
  change (lp.single 2 k (x k), lp.single 2 k (y k)) ∈ L.graph
  unfold y
  rw [diag_eval]
  exact hs k (x k)

end IndexGeometry.AN10.FlatDirac
