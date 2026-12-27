import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.SummingIdeal
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.D03_01
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.D03_05
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section
namespace JointAnalysis.AN08.Summing
universe x y u v
variable {𝕜 : Type} [RCLike 𝕜] {X : Type x} {Y : Type y}
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  {p : ℝ} {m : ℕ}

private theorem singleton (hp : 1 ≤ p) (z : X) :
    listNorm p (fun _ : Fin 1 => z) = ‖z‖ := by
  simp [listNorm, one_div, Real.rpow_rpow_inv (norm_nonneg z) (zero_lt_one.trans_le hp).ne']

theorem norm_le_piNorm (hp : 1 ≤ p) (T : X →L[𝕜] Y) (h : AbsolutelySumming p T) :
    ‖T‖ ≤ piNorm p T := by
  have hc := (isLeast_piNorm p T h).1
  apply T.opNorm_le_bound hc.1
  intro z
  let a := fun _ : Fin 1 => z
  exact (singleton hp (T z)).ge.trans ((hc.2 1 a).trans
    (mul_le_mul_of_nonneg_left ((weakNorm_bounds 𝕜 hp a).2.2.2.2.trans
      (singleton hp z).le) hc.1))

private theorem scale (hp : 1 ≤ p) {c : ℝ} (hc : 0 ≤ c)
    (a : Fin m → X) (b : Fin m → Y) (h : ∀ i, ‖b i‖ ≤ c * ‖a i‖) :
    listNorm p b ≤ c * listNorm p a := by
  have hp' := zero_lt_one.trans_le hp
  unfold listNorm
  rw [one_div]
  calc
    _ ≤ (∑ i, (c * ‖a i‖) ^ p) ^ p⁻¹ :=
      Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) (Finset.sum_le_sum fun i _ =>
        Real.rpow_le_rpow (norm_nonneg _) (h i) hp'.le) (by positivity)
    _ = _ := by
      simp_rw [Real.mul_rpow hc (norm_nonneg _)]
      rw [← Finset.mul_sum, Real.mul_rpow (by positivity) (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _),
        Real.rpow_rpow_inv hc hp'.ne']

private theorem zero_bound (hp : 1 ≤ p) :
    0 ∈ constants p (0 : X →L[𝕜] Y) := by
  refine ⟨le_rfl, fun m a => ?_⟩
  have hp' := zero_lt_one.trans_le hp
  simp [listNorm, Real.zero_rpow hp'.ne',
    Real.zero_rpow (inv_ne_zero hp'.ne')]

private theorem add_bound (hp : 1 ≤ p) {S T : X →L[𝕜] Y}
    (hs : AbsolutelySumming p S) (ht : AbsolutelySumming p T) :
    piNorm p S + piNorm p T ∈ constants p (S + T) := by
  have h := (isLeast_piNorm p S hs).1
  have k := (isLeast_piNorm p T ht).1
  refine ⟨add_nonneg h.1 k.1, fun m a => ?_⟩
  rw [add_mul]
  refine le_trans ?_ (add_le_add (h.2 m a) (k.2 m a))
  refine le_trans ?_ (Real.Lp_add_le_of_nonneg Finset.univ
    (f := fun i => ‖S (a i)‖) (g := fun i => ‖T (a i)‖)
    hp (fun _ _ => norm_nonneg _) (fun _ _ => norm_nonneg _))
  exact Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
    (Finset.sum_le_sum fun i _ => Real.rpow_le_rpow (norm_nonneg _)
      (norm_add_le (S (a i)) (T (a i))) (zero_le_one.trans hp))
    (one_div_nonneg.mpr (zero_le_one.trans hp))

private theorem smul_bound (hp : 1 ≤ p) (c : 𝕜) {T : X →L[𝕜] Y}
    (ht : AbsolutelySumming p T) : ‖c‖ * piNorm p T ∈ constants p (c • T) := by
  have h := (isLeast_piNorm p T ht).1
  refine ⟨mul_nonneg (norm_nonneg _) h.1, fun m a => ?_⟩
  rw [mul_assoc]
  exact (scale hp (norm_nonneg c) (T ∘ a) ((c • T) ∘ a)
    (fun i => (norm_smul c (T (a i))).le)).trans
    (mul_le_mul_of_nonneg_left (h.2 m a) (norm_nonneg _))

def space (𝕜 : Type) [RCLike 𝕜] (X : Type x) (Y : Type y)
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] (hp : 1 ≤ p) :
    Submodule 𝕜 (X →L[𝕜] Y) where
  carrier := operators p
  zero_mem' := ⟨_, zero_bound hp⟩
  add_mem' := fun hs ht => ⟨_, add_bound hp hs ht⟩
  smul_mem' := fun c _ ht => ⟨_, smul_bound hp c ht⟩

theorem test_le (hp : 1 ≤ p) (f : X →L[𝕜] 𝕜) (a : Fin m → X) :
    listNorm p (f ∘ a) ≤ ‖f‖ * weakNorm 𝕜 p a := by
  by_cases hf : f = 0
  · subst f
    rw [norm_zero]
    exact (zero_bound hp (𝕜 := 𝕜) (Y := 𝕜)).2 m a
  have hn := norm_pos_iff.mpr hf
  let g := (↑‖f‖ : 𝕜)⁻¹ • f
  have hg : ‖g‖ ≤ 1 := by
    unfold g
    rw [norm_smul, norm_inv,
      RCLike.norm_ofReal, abs_of_pos hn, inv_mul_cancel₀ hn.ne']
  have ht : listNorm p (g ∘ a) ≤ weakNorm 𝕜 p a :=
    (weakNorm_bounds 𝕜 hp a).2.2.1.1 ⟨g, hg, rfl⟩
  refine (scale hp hn.le (g ∘ a) (f ∘ a) ?_).trans (mul_le_mul_of_nonneg_left ht hn.le)
  intro i
  simp only [Function.comp_apply, g, smul_apply, norm_smul,
    norm_inv, RCLike.norm_ofReal, abs_of_pos hn, ← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul]
  exact le_rfl

private theorem rank_bound (hp : 1 ≤ p) (f : X →L[𝕜] 𝕜) (z : Y) :
    ‖f‖ * ‖z‖ ∈ constants p (f.smulRight z) := by
  refine ⟨mul_nonneg (norm_nonneg _) (norm_nonneg _), fun m a => ?_⟩
  rw [mul_comm ‖f‖, mul_assoc]
  refine (scale hp (norm_nonneg z) (f ∘ a) (f.smulRight z ∘ a) ?_).trans
    (mul_le_mul_of_nonneg_left (test_le hp f a) (norm_nonneg _))
  intro i
  change ‖f (a i) • z‖ ≤ ‖z‖ * ‖f (a i)‖
  rw [norm_smul, mul_comm]

theorem finite_le_space (hp : 1 ≤ p) : finiteRank 𝕜 X Y ≤ space 𝕜 X Y hp := by
  intro T hT
  let R := LinearMap.range T.toLinearMap
  let : FiniteDimensional 𝕜 R := (mem_finiteRank_iff T).mp hT
  let b := Module.finBasis 𝕜 R
  let D := T.codRestrict R (fun z => ⟨z, rfl⟩)
  let f := fun i => (LinearMap.toContinuousLinearMap (b.coord i)).comp D
  have he : T = ∑ i, (f i).smulRight (b i : Y) := by
    ext z
    rw [sum_apply]
    have hh := congrArg R.subtype (b.sum_repr (D z))
    rw [map_sum] at hh
    exact hh.symm
  rw [he]
  exact (space 𝕜 X Y hp).sum_mem fun i _ => ⟨_, rank_bound hp (f i) (b i : Y)⟩

theorem piNorm_smul (hp : 1 ≤ p) (c : 𝕜) (T : X →L[𝕜] Y)
    (h : AbsolutelySumming p T) : piNorm p (c • T) = ‖c‖ * piNorm p T := by
  have h' : AbsolutelySumming p (c • T) := ⟨_, smul_bound hp c h⟩
  refine le_antisymm ((isLeast_piNorm _ _ h').2 (smul_bound hp c h)) ?_
  by_cases hc : c = 0
  · rw [hc, norm_zero, zero_mul]
    subst c
    exact (isLeast_piNorm _ _ h').1.1
  have hi := smul_bound hp c⁻¹ h'
  rw [inv_smul_smul₀ hc, norm_inv] at hi
  have hi' := (isLeast_piNorm _ _ h).2 hi
  simpa only [← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hc), one_mul] using
    mul_le_mul_of_nonneg_left hi' (norm_nonneg c)

def family (𝕜 : Type) [RCLike 𝕜] (hp : 1 ≤ p) : IdealFamily.{0,x,y} 𝕜 :=
  fun X Y _ _ _ _ _ _ => ⟨space 𝕜 X Y hp, fun T => piNorm p T.val⟩

variable {U : Type u} {V : Type v}
  [NormedAddCommGroup U] [NormedSpace 𝕜 U]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V]

theorem weakNorm_comp (hp : 1 ≤ p) (A : U →L[𝕜] X) (a : Fin m → U) :
    weakNorm 𝕜 p (A ∘ a) ≤ ‖A‖ * weakNorm 𝕜 p a := by
  apply (weakNorm_bounds 𝕜 hp (A ∘ a)).2.2.1.2
  rintro _ ⟨f, hf, rfl⟩
  exact (test_le hp (f.comp A) a).trans (mul_le_mul_of_nonneg_right
    ((f.opNorm_comp_le A).trans (mul_le_of_le_one_left (norm_nonneg _) hf))
    (weakNorm_bounds 𝕜 hp a).2.2.2.1)

theorem comp_bound (hp : 1 ≤ p) {T : X →L[𝕜] Y} (h : AbsolutelySumming p T)
    (A : U →L[𝕜] X) (B : Y →L[𝕜] V) :
    ‖B‖ * piNorm p T * ‖A‖ ∈ constants p (B.comp (T.comp A)) := by
  have k := (isLeast_piNorm p T h).1
  refine ⟨mul_nonneg (mul_nonneg (norm_nonneg _) k.1) (norm_nonneg _), fun m a => ?_⟩
  simp only [mul_assoc]
  exact (scale hp (norm_nonneg B) (T ∘ (A ∘ a)) (B.comp (T.comp A) ∘ a)
    (fun i => B.le_opNorm (T (A (a i))))).trans
    (mul_le_mul_of_nonneg_left ((k.2 m (A ∘ a)).trans
      (mul_le_mul_of_nonneg_left (weakNorm_comp hp A a) k.1)) (norm_nonneg _))

variable [CompleteSpace X] [CompleteSpace Y] [CompleteSpace U] [CompleteSpace V]

theorem component (hp : 1 ≤ p) : IsIdealComponent (family 𝕜 hp X Y) := by
  refine ⟨finite_le_space hp, fun T => (isLeast_piNorm p T.val T.property).1.1,
    ?_, ?_, fun c T => piNorm_smul hp c T.val T.property, ?_⟩
  · intro T
    constructor
    · intro hz
      apply Subtype.ext
      exact norm_le_zero_iff.mp ((norm_le_piNorm hp T.val T.property).trans (le_of_eq hz))
    · rintro rfl
      have h := isLeast_piNorm p (0 : X →L[𝕜] Y) ⟨_, zero_bound hp⟩
      exact le_antisymm (h.2 (zero_bound hp)) h.1.1
  · intro S T
    exact (isLeast_piNorm p (S.val + T.val) (S + T).property).2
      (add_bound hp S.property T.property)
  · intro f z
    have h : AbsolutelySumming p (f.smulRight z) := ⟨_, rank_bound hp f z⟩
    exact ⟨h, le_antisymm ((isLeast_piNorm p _ h).2 (rank_bound hp f z))
      ((ContinuousLinearMap.norm_smulRight_apply f z).ge.trans (norm_le_piNorm hp _ h))⟩

theorem composition (hp : 1 ≤ p) :
    IdealComposition (family 𝕜 hp X Y) (family 𝕜 hp U V) := by
  intro T A B
  have h := comp_bound hp (T := T.val) T.property A B
  exact ⟨⟨_, h⟩, (isLeast_piNorm p _ ⟨_, h⟩).2 h⟩

theorem normed (𝕜 : Type) [RCLike 𝕜] (hp : 1 ≤ p) :
    IsNormedOperatorIdeal (family.{x,y} 𝕜 hp) := by
  constructor
  · intros
    exact component hp
  · intros
    exact composition hp

theorem summingIdeal (𝕜 : Type) [RCLike 𝕜] {p : ℝ} (hp : 1 ≤ p) :
    ∃ I : IdealFamily.{0,x,y} 𝕜, IsNormedOperatorIdeal I ∧
      ∀ (X : Type x) (Y : Type y)
        [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
        [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y],
        ((I X Y).space : Set (X →L[𝕜] Y)) = operators p ∧
        ∀ T : (I X Y).space, (I X Y).α T = piNorm p T.val :=
  ⟨family 𝕜 hp, normed 𝕜 hp, fun _ _ _ _ _ _ _ _ => ⟨rfl, fun _ => rfl⟩⟩

end JointAnalysis.AN08.Summing
