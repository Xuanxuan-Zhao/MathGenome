import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.DyadicAmplifiedTrace
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C05.Monotone

noncomputable section
namespace IndexGeometry.AN10.DyadicAmplification
open Star.Spec C05.Spec TraceData.Spec Filter Topology
open scoped InnerProductSpace ENNReal NNReal ComplexOrder
open ExpandedFA.Hilbert.MonotoneOperatorLimits
universe v
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
set_option maxHeartbeats 800000

def diag (a : Operator H) : Operator (Vectors H) :=
  LinearMap.mkContinuous
    { toFun := diagonal H a
      map_add' := fun x y => lp.ext (funext fun i => map_add a (x i) (y i))
      map_smul' := fun c x => lp.ext (funext fun i => map_smul a c (x i)) }
    ‖a‖ (fun x => by
      have b : ‖diagonal H a x‖ ≤ ‖(‖a‖ : ℝ) • x‖ := by
        apply lp.norm_mono (by norm_num)
        intro i
        change ‖a (x i)‖ ≤ ‖‖a‖ • x i‖
        simpa [norm_smul] using a.le_opNorm (x i)
      simpa [norm_smul] using b)

theorem diag_star (a : Operator H) : diag (star a) = star (diag a) := by
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).2
  intro x y
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  exact tsum_congr fun i => ContinuousLinearMap.adjoint_inner_left a (y i) (x i)

abbrev inc (i : ℕ) (x : H) : Vectors H := lp.single 2 i x

theorem diag_inc (a : Operator H) (i : ℕ) (x : H) :
    diag a (inc i x) = inc i (a x) := by
  apply lp.ext
  funext j
  change a (inc i x j) = _
  by_cases h : j = i
  · subst j; simp [inc]
  · simp [inc, lp.single_apply, h]

theorem entries_ext {X Y : Operator (Vectors H)}
    (h : ∀ i j, entry X i j = entry Y i j) : X = Y := by
  apply lp.ext_continuousLinearMap (by norm_num)
  intro j
  apply ContinuousLinearMap.ext
  intro x
  exact lp.ext (funext fun i => DFunLike.congr_fun (h i j) x)

theorem entry_star (X : Operator (Vectors H)) (i j : ℕ) :
    entry (star X) i j = star (entry X j i) := by
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).2
  intro y x
  change ⟪star X (inc j y) i, x⟫_ℂ = ⟪y, X (inc i x) j⟫_ℂ
  exact (lp.inner_single_right (𝕜 := ℂ) i x (star X (inc j y))).symm.trans
    ((ContinuousLinearMap.adjoint_inner_left X (inc i x) (inc j y)).trans
      (lp.inner_single_left (𝕜 := ℂ) j y (X (inc i x))))

variable {R : StarSubalgebra ℂ (Operator H)}
theorem algebra (hR : isVonNeumann H R) :
    ∃ N : StarSubalgebra ℂ (Operator (Vectors H)),
      (N : Set (Operator (Vectors H))) = Set.centralizer (diag '' Set.centralizer (R : Set (Operator H))) ∧
      isVonNeumann (Vectors H) N ∧ (∀ X, X ∈ N ↔ ∀ i j, entry X i j ∈ R) := by
  obtain ⟨N, e, hn⟩ := C05.commutant_vonNeumann (Vectors H)
    (diag '' Set.centralizer (R : Set (Operator H))) (by
      rintro _ ⟨a, ha, rfl⟩
      refine ⟨star a, ?_, diag_star a⟩
      intro b hb
      simpa using (congrArg star (ha (star b) (star_mem hb))).symm)
  refine ⟨N, e, hn, fun X => ?_⟩
  change X ∈ (N : Set (Operator (Vectors H))) ↔ ∀ i j, entry X i j ∈ (R : Set (Operator H))
  rw [e]
  conv_rhs => enter [i,j]; rw [(C05.isVonNeumann_iff_bicommutant H R).mp hR]
  constructor
  · intro hx i j a ha
    apply ContinuousLinearMap.ext
    intro x
    have m := DFunLike.congr_fun (hx (diag a) ⟨a,ha,rfl⟩) (inc j x)
    change diag a (X (inc j x)) = X (diag a (inc j x)) at m
    rw [diag_inc] at m
    exact congrArg (fun z : Vectors H => z i) m
  · rintro hx _ ⟨a, ha, rfl⟩
    apply entries_ext
    intro i j
    apply ContinuousLinearMap.ext
    intro x
    change a (X (inc j x) i) = X (diag a (inc j x)) i
    rw [diag_inc]
    exact DFunLike.congr_fun (hx i j a ha) x

def weight (Ω : H) (X : Operator (Vectors H)) : ℝ≥0∞ :=
  ∑' j : ℕ, ENNReal.ofReal (⟪inc j Ω, X (inc j Ω)⟫_ℂ).re

theorem weight_mono (Ω : H) {X Y : Operator (Vectors H)} (h : X ≤ Y) :
    weight Ω X ≤ weight Ω Y :=
  ENNReal.tsum_le_tsum fun j => ENNReal.ofReal_le_ofReal (quadratic_mono h (inc j Ω))

theorem column (Ω : H) (X : Operator (Vectors H)) :
    weight Ω (star X * X) = ∑' j, ∑' i, ENNReal.ofReal (‖entry X i j Ω‖ ^ 2) := by
  apply tsum_congr
  intro j
  let z := X (inc j Ω)
  change ENNReal.ofReal (⟪inc j Ω, ContinuousLinearMap.adjoint X z⟫_ℂ).re = _
  rw [ContinuousLinearMap.adjoint_inner_right, show X (inc j Ω) = z from rfl,
    show (⟪z,z⟫_ℂ).re = ‖z‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ) z]
  have e : ‖z‖ ^ 2 = ∑' i, ‖z i‖ ^ 2 := by
    simpa using lp.norm_rpow_eq_tsum (p := 2) (by norm_num) z
  rw [e, ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) (by
    simpa using (lp.memℓp z).summable (by norm_num))]
  rfl

variable {N : StarSubalgebra ℂ (Operator (Vectors H))}
  {Ω : H} {t : R →L[ℂ] ℂ}

theorem state_square (hv : ∀ x : R, t x = ⟪Ω,x.val Ω⟫_ℂ) (a : R) :
    t (star a * a) = (‖a.val Ω‖ ^ 2 : ℝ) := by
  rw [hv, Complex.ofReal_pow]
  exact (ContinuousLinearMap.adjoint_inner_right a.val Ω (a.val Ω)).trans
    (inner_self_eq_norm_sq_to_K _)

theorem square (he : ∀ X, X ∈ N ↔ ∀ i j, entry X i j ∈ R)
    (hv : ∀ x : R, t x = ⟪Ω,x.val Ω⟫_ℂ) (ht : C06.Spec.tracial t)
    (X : Operator (Vectors H)) (hx : X ∈ N) :
    weight Ω (star X * X) = weight Ω (X * star X) := by
  have e := column Ω (star X)
  rw [star_star] at e
  rw [column, e, ENNReal.tsum_comm]
  refine tsum_congr fun i => tsum_congr fun j => ?_
  rw [entry_star]
  let a : R := ⟨entry X i j, (he X).mp hx i j⟩
  have eq := state_square hv (star a)
  rw [star_star, ht.2.2, state_square hv] at eq
  exact congrArg ENNReal.ofReal (Complex.ofReal_injective eq)

theorem root {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {N : StarSubalgebra ℂ (Operator K)} (hn : isVonNeumann K N) (x : Cone N) :
    ∃ a : Operator K, a ∈ N ∧ star a * a = x.val.val := by
  refine ⟨CFC.sqrt x.val.val, ?_, ?_⟩
  · change _ ∈ (N : Set (Operator K))
    rw [(C05.isVonNeumann_iff_bicommutant _ N).mp hn, CFC.sqrt_eq_cfc]
    intro b hb
    exact ((show Commute x.val.val b from (Set.mem_centralizer_iff.mp hb _ x.val.property)).cfc_nnreal NNReal.sqrt).symm.eq
  · rw [(CFC.sqrt_nonneg _).isSelfAdjoint.star_eq, CFC.sqrt_mul_sqrt_self _ x.property]

theorem faithful (hn : isVonNeumann (Vectors H) N)
    (he : ∀ X, X ∈ N ↔ ∀ i j, entry X i j ∈ R)
    (hv : ∀ x : R, t x = ⟪Ω,x.val Ω⟫_ℂ)
    (hf : ∀ x : R, t (star x * x) = 0 → x = 0) :
    IsFaithful N (fun x => weight Ω x.val.val) := by
  intro x h
  obtain ⟨a,ha,e⟩ := root hn x
  change weight Ω x.val.val = 0 at h
  rw [← e, column, ENNReal.tsum_eq_zero] at h
  have az : a = 0 := by
    apply entries_ext
    intro i j
    have hz := ENNReal.ofReal_eq_zero.mp (ENNReal.tsum_eq_zero.mp (h j) i)
    have z := hf ⟨entry a i j, (he a).mp ha i j⟩ (by
      rw [state_square hv]
      exact (congrArg Complex.ofReal (le_antisymm hz (sq_nonneg _))).trans Complex.ofReal_zero)
    exact congrArg Subtype.val z
  apply Subtype.ext
  change x.val.val = 0
  rw [← e, az, mul_zero]

theorem normal (hn : isVonNeumann (Vectors H) N) (Ω : H) :
    IsNormal.{0,v} N (fun x => weight Ω x.val.val) := by
  intro ι _ _ _ a hm hb x hx
  obtain ⟨L,hL,_,lub,lim⟩ := C05.orderLimitsAndSpectralProjections.1 _ N hn ι
    (fun i => (a i).val.val) (fun i => (a i).val.property) (fun i => (a i).property) hm hb
  have eq : L = x.val.val := by
    apply le_antisymm
    · apply lub.2
      rintro _ ⟨i,rfl⟩
      exact hx.1 (Set.mem_range_self i)
    · change x.val ≤ (⟨L,hL⟩ : N)
      apply hx.2
      rintro _ ⟨i,rfl⟩
      exact lub.1 (Set.mem_range_self i)
  subst L
  unfold sot at lim
  rw [nhds_induced, tendsto_comap_iff, tendsto_pi_nhds] at lim
  change weight Ω x.val.val = ⨆ i, weight Ω (a i).val.val
  apply le_antisymm
  · unfold weight
    rw [ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun s => ?_
    let f := fun (j : ℕ) (i : ι) => ENNReal.ofReal (⟪inc j Ω,(a i).val.val (inc j Ω)⟫_ℂ).re
    apply le_of_tendsto (tendsto_finsetSum (f := f) (x := atTop) s ?_)
    · exact Eventually.of_forall fun i => le_iSup_of_le i
        (ENNReal.sum_le_tsum s)
    · intro j _
      apply ENNReal.tendsto_ofReal
      exact Complex.continuous_re.continuousAt.tendsto.comp
        (tendsto_const_nhds.inner (lim (inc j Ω)))
  · exact iSup_le fun i => weight_mono Ω (hx.1 (Set.mem_range_self i))

theorem trace_laws (he : ∀ X, X ∈ N ↔ ∀ i j, entry X i j ∈ R)
    (hv : ∀ x : R, t x = ⟪Ω,x.val Ω⟫_ℂ) (ht : C06.Spec.tracial t) :
    IsTrace N (fun x => weight Ω x.val.val) := by
  refine ⟨?_, ?_, ?_, fun x => square he hv ht x.val x.property⟩
  · change weight Ω 0 = 0
    simp [weight]
  · intro x y
    change weight Ω (x.val.val + y.val.val) = weight Ω x.val.val + weight Ω y.val.val
    unfold weight
    rw [← ENNReal.tsum_add]
    apply tsum_congr
    intro j
    rw [add_apply, inner_add_right, Complex.add_re]
    exact ENNReal.ofReal_add
      ((ContinuousLinearMap.nonneg_iff_isPositive.mp x.property).re_inner_nonneg_right _)
      ((ContinuousLinearMap.nonneg_iff_isPositive.mp y.property).re_inner_nonneg_right _)
  · intro r x
    change weight Ω ((r.val : ℂ) • x.val.val) = (r : ℝ≥0∞) * weight Ω x.val.val
    unfold weight
    rw [← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro i
    rw [smul_apply, inner_smul_right]
    simp

def cut (s : Finset ℕ) : Operator (Vectors H) :=
  ∑ i ∈ s, (lp.singleContinuousLinearMap ℂ (fun _ : ℕ => H) 2 i).comp
    (lp.evalCLM ℂ (fun _ : ℕ => H) 2 i)

theorem cut_inc (s : Finset ℕ) (j : ℕ) (x : H) :
    cut s (inc j x) = if j ∈ s then inc j x else 0 := by
  unfold cut
  rw [sum_apply]
  change (∑ i ∈ s, inc i (inc j x i)) = _
  have hz (i : ℕ) (hij : i ≠ j) : inc i (inc j x i) = 0 := by
    simp [inc, lp.single_apply, hij]
  by_cases h : j ∈ s
  · rw [ite_eq_left h, Finset.sum_eq_single_of_mem j h (fun i _ hi => hz i hi)]
    change inc j (inc j x j) = _
    simp [inc]
  · rw [ite_eq_right h]
    exact Finset.sum_eq_zero fun i hi => hz i (by rintro rfl; contradiction)

theorem entry_cut (s : Finset ℕ) (i j : ℕ) :
    entry (cut s : Operator (Vectors H)) i j =
      if j ∈ s ∧ i = j then 1 else 0 := by
  apply ContinuousLinearMap.ext
  intro x
  change cut s (inc j x) i = _
  rw [cut_inc]
  by_cases h : j ∈ s <;> by_cases e : i = j <;> simp [h,e,inc,lp.single_apply]

theorem cut_proj (s : Finset ℕ) : IsStarProjection (cut s : Operator (Vectors H)) := by
  constructor
  · apply entries_ext
    intro i j
    apply ContinuousLinearMap.ext
    intro x
    change cut s (cut s (inc j x)) i = cut s (inc j x) i
    by_cases h : j ∈ s <;> simp [cut_inc,h]
  · apply entries_ext
    intro i j
    rw [entry_star,entry_cut,entry_cut]
    by_cases h : i = j
    · subst i
      split <;> simp
    · simp [h,Ne.symm h]

theorem compression (s : Finset ℕ) (Ω : H) (X : Operator (Vectors H)) :
    weight Ω (cut s * X * cut s) =
      ∑ j ∈ s, ENNReal.ofReal (⟪inc j Ω,X (inc j Ω)⟫_ℂ).re := by
  have e (j : ℕ) :
      ⟪inc j Ω,cut s (X (cut s (inc j Ω)))⟫_ℂ =
      ⟪cut s (inc j Ω),X (cut s (inc j Ω))⟫_ℂ := by
    have h := ContinuousLinearMap.adjoint_inner_right (cut s) (inc j Ω) (X (cut s (inc j Ω)))
    rw [← ContinuousLinearMap.star_eq_adjoint, (cut_proj s).2.star_eq] at h
    exact h
  unfold weight
  rw [tsum_eq_sum (s := s) (fun j hj => by simp [cut_inc,hj])]
  refine Finset.sum_congr rfl fun j hj => ?_
  change ENNReal.ofReal (⟪inc j Ω,cut s (X (cut s (inc j Ω)))⟫_ℂ).re = _
  rw [e, cut_inc, ite_eq_left hj]

theorem semifinite (hn : isVonNeumann (Vectors H) N)
    (he : ∀ X, X ∈ N ↔ ∀ i j, entry X i j ∈ R)
    (hv : ∀ x : R, t x = ⟪Ω,x.val Ω⟫_ℂ) (ht : C06.Spec.tracial t) :
    IsSemifinite N (fun x => weight Ω x.val.val) := by
  intro x
  apply le_antisymm
  · obtain ⟨a,ha,e⟩ := root hn x
    change weight Ω x.val.val ≤ _
    conv_lhs => rw [← e, square he hv ht a ha, weight, ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun s => ?_
    have hc : (cut s : Operator (Vectors H)) ∈ N := by
      apply (he _).mpr
      intro i j
      rw [entry_cut]
      split
      · exact R.one_mem
      · exact R.zero_mem
    let b : Operator (Vectors H) := cut s * a
    have hb : b ∈ N := N.mul_mem hc ha
    have hsb : star b ∈ N := star_mem hb
    let y : Cone N := ⟨⟨star b * b, N.mul_mem hsb hb⟩, star_mul_self_nonneg b⟩
    have proj : IsStarProjection (cut s : Operator (Vectors H)) := cut_proj s
    have hle : y.val.val ≤ x.val.val := by
      change star (cut s * a) * (cut s * a) ≤ _
      rw [← e, star_mul, proj.2.star_eq, mul_assoc, ← mul_assoc (cut s) (cut s), proj.1.eq]
      simpa [mul_assoc] using star_left_conjugate_le_conjugate proj.le_one a
    have hy : weight Ω y.val.val =
        ∑ j ∈ s, ENNReal.ofReal (⟪inc j Ω,(a * star a : Operator (Vectors H)) (inc j Ω)⟫_ℂ).re := by
      change weight Ω (star b * b) = _
      rw [square he hv ht b hb, ← compression]
      unfold b
      rw [star_mul, proj.2.star_eq]
      simp only [mul_assoc]
    have fin : weight Ω y.val.val < ⊤ := by
      rw [hy]
      exact lt_top_iff_ne_top.mpr (ENNReal.sum_ne_top.mpr (fun _ _ => ENNReal.ofReal_ne_top))
    exact le_iSup_of_le y (le_iSup_of_le hle (le_iSup_of_le fin hy.ge))
  · exact iSup_le fun y => iSup_le fun h => iSup_le fun _ => weight_mono Ω h

theorem amplifiedTrace : Spec.amplifiedTrace.{v} := by
  intro H _ _ _ R hR Ω t hv ht hf
  obtain ⟨N,e,hn,he⟩ := algebra hR
  refine ⟨diag,N,(fun x => weight Ω x.val.val),fun _ _ _ => rfl,e,hn,he,?_,
    trace_laws he hv ht, faithful hn he hv hf, normal hn Ω, semifinite hn he hv ht⟩
  intro x
  refine ⟨fun j => (he _).mp x.val.property j j, ?_⟩
  apply tsum_congr
  intro j
  rw [hv]
  exact congrArg (fun z : ℂ => ENNReal.ofReal z.re)
    (lp.inner_single_left (𝕜 := ℂ) j Ω (x.val.val (inc j Ω)))

end IndexGeometry.AN10.DyadicAmplification
