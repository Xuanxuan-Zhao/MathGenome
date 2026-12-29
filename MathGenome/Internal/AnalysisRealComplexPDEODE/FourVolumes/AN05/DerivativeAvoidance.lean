import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.DerivativeAvoidance
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.PowerCalculus
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.MeasureTheory.Measure.Haar.Unique

noncomputable section
open MeasureTheory MeasureTheory.Measure Module
open scoped MeasureTheory
namespace FourVolumes.AN05
namespace Avoidance
variable {n d : ℕ}

lemma nullImage (h : d ≤ n) {K : Set (Cn d)} {g : Cn d → Cn (n+1)}
    (hg : DifferentiableOn ℂ g K) : volume (g '' K) = 0 := by
  have hd : (finrank ℝ (Cn d) : ℝ) < finrank ℝ (Cn (n+1)) := by
    exact_mod_cast (show finrank ℝ (Cn d) < finrank ℝ (Cn (n+1)) by
      simp only [Cn, finrank_pi_fintype, Complex.finrank_real_complex, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      omega)
  apply Measure.absolutelyContinuous_isAddHaarMeasure volume
    (hausdorffMeasure (finrank ℝ (Cn (n+1))))
  apply hg.hausdorffMeasure_image_eq_zero (by positivity)
  simp [Real.hausdorffMeasure_of_finrank_lt hd]

def matrixJet (n : ℕ) (x : ℂ) : Cn (n+1) →ₗ[ℂ] Cn (n+1) where
  toFun c i := ∑ j : Fin (n+1), c j *
    (((j.val+1).descFactorial (i.val+1) : ℂ) * x ^ (j.val+1-(i.val+1)))
  map_add' c e := by ext i; simp [add_mul, Finset.sum_add_distrib]
  map_smul' r c := by ext i; simp [Finset.mul_sum, mul_assoc]

lemma injective (x : ℂ) : Function.Injective (matrixJet n x) := by
  intro u v huv
  let c := u - v
  have hc : matrixJet n x c = 0 := by simp [c, huv]
  suffices c = 0 from sub_eq_zero.mp this
  by_contra hn
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hn
  let S := Finset.univ.filter (fun i => c i ≠ 0)
  have hs : S.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  let i := S.max' hs
  have hi := (Finset.mem_filter.mp (S.max'_mem hs)).2
  have he := congrFun hc i
  simp only [matrixJet, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at he
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)] at he
  · simp at he
    exact hi he
  · intro k _ hki
    by_cases hk : c k = 0
    · simp [hk]
    have hlt : k < i := lt_of_le_of_ne (Finset.le_max' S k
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩)) hki
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.succ_lt_succ (Fin.lt_def.mp hlt))]; simp

def changeBasis (n : ℕ) (x : ℂ) : Cn (n+1) ≃L[ℂ] Cn (n+1) :=
  (LinearEquiv.ofInjectiveEndo (matrixJet n x) (injective x)).toContinuousLinearEquiv

lemma shifted (c : Cn (n+1)) (a b : ℂ) (i : Fin (n+1)) :
    iteratedDeriv (i.val+1) (fun t : ℂ =>
      ∑ j : Fin (n+1), c j * (t-b) ^ (j.val+1)) a = changeBasis n (a-b) c i := by
  rw [iteratedDeriv_fun_sum (f := fun j t => c j * (t-b) ^ (j.val+1)) (by
    intro j _; fun_prop)]
  change _ = matrixJet n (a-b) c i
  apply Finset.sum_congr rfl
  intro j _
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_comp_sub_const _ (· ^ (j.val+1)) b]
  simp only [iteratedDeriv_pow]

variable {U : Set (Cn (d+1))} {f : Cn (d+1) → ℂ}

lemma holoIter (hf : HolomorphicOn f U) (k : ℕ) :
    HolomorphicOn ((coordinateDeriv 0)^[k] f) U := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    intro x hx
    obtain ⟨r, hr, c, hc⟩ := ih x hx
    obtain ⟨s, hs, e, he⟩ := ((Power.base hc).step 0).holo x
      (fun j => by simpa using r.property j)
    exact ⟨s, hs.trans hr, e, he⟩

lemma diffPoint (hf : HolomorphicOn f U) {x} (hx : x ∈ U) :
    DifferentiableAt ℂ f x := by
  obtain ⟨r, _, c, hc⟩ := hf x hx
  exact ((Power.base hc).df (z := x) (fun j => by simpa using r.property j)).1.differentiableAt

lemma evalIter (f : Cn (d+1) → ℂ) (z : Cn d) (k : ℕ) :
    iteratedDeriv k (fun t : ℂ => f (Fin.cons t z)) =
      fun t => (coordinateDeriv 0)^[k] f (Fin.cons t z) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    simp only [Function.iterate_succ_apply', coordinateDeriv, Fin.update_cons_zero, Fin.cons_zero]

lemma sliceSmooth (hf : HolomorphicOn f U) {a : ℂ} {z : Cn d}
    (hz : Fin.cons a z ∈ U) (k : ℕ) :
    ContDiffAt ℂ k (fun t : ℂ => f (Fin.cons t z)) a := by
  have ho : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    obtain ⟨r, hr, _⟩ := hf x hx
    have hp : IsOpen (polydisc x r) := by
      unfold polydisc
      rw [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun j => isOpen_lt (by fun_prop) continuous_const
    exact Filter.mem_of_superset (hp.mem_nhds (show x ∈ polydisc x r from
      fun j => by simpa using r.property j)) hr
  let p : ℂ → Cn (d+1) := fun t => Fin.cons t z
  have dp : Differentiable ℂ p := by
    intro t
    apply differentiableAt_pi.mpr
    intro i
    cases i using Fin.cases <;> simp [p]
  have ds := (powerDifferentiable hf).comp dp.differentiableOn
    (Set.mapsTo_preimage p U)
  have op := ho.preimage dp.continuous
  exact (ds.contDiffOn op).contDiffAt (op.mem_nhds hz)

end Avoidance
open Avoidance

theorem derivativeAvoidance :
  ∀ {n d : ℕ}, d ≤ n → ∀ {U : Set (Cn (d+1))} {f : Cn (d+1) → ℂ},
    HolomorphicOn f U → ∀ (a b : ℂ) {K : Set (Cn d)}, IsCompact K →
    (∀ z ∈ K, Fin.cons a z ∈ U) →
    let bad : Set (Cn (n+1)) := {c | ∃ z ∈ K, ∀ i : Fin (n+1),
      iteratedDeriv (i.val+1) (fun t : ℂ => f (Fin.cons t z) +
        ∑ j : Fin (n+1), c j * (t - b) ^ (j.val+1)) a = 0}
    IsCompact bad ∧ volume bad = 0 := by
  intro n d hd U f hf a b K hK hU bad
  let e := changeBasis n (a-b)
  let J : Cn d → Cn (n+1) := fun z i =>
    (coordinateDeriv 0)^[i.val+1] f (Fin.cons a z)
  let g : Cn d → Cn (n+1) := fun z => e.symm (-J z)
  have dg : DifferentiableOn ℂ g K := by
    intro z hz
    have dp : DifferentiableAt ℂ (fun w : Cn d => (Fin.cons a w : Cn (d+1))) z := by
      apply differentiableAt_pi.mpr
      intro i
      cases i using Fin.cases <;> simp <;> fun_prop
    have dj : DifferentiableAt ℂ J z := differentiableAt_pi.mpr fun i =>
      (diffPoint (holoIter hf (i.val+1)) (hU z hz)).comp z dp
    exact (e.symm.differentiableAt.comp z dj.neg).differentiableWithinAt
  have eq : bad = g '' K := by
    ext c
    apply exists_congr
    intro z
    apply and_congr_right
    intro hz
    change (∀ i : Fin (n+1), _) ↔ e.symm (-J z) = c
    rw [e.symm_apply_eq, funext_iff]
    apply forall_congr'
    intro i
    rw [iteratedDeriv_fun_add (sliceSmooth hf (hU z hz) (i.val+1)) (by fun_prop),
      shifted, evalIter]
    change J z i + e c i = 0 ↔ -J z i = e c i
    exact neg_eq_iff_add_eq_zero.symm
  rw [eq]
  exact ⟨hK.image_of_continuousOn dg.continuousOn, nullImage hd dg⟩

end FourVolumes.AN05
