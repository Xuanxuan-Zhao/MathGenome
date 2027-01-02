import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Prod
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ActionMomentumSmooth
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ActionWeakVariation
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
open MeasureTheory Set Filter Topology
open scoped ContDiff Matrix
noncomputable section
namespace IndexGeometry.GEO12.ActionVariation
open private force_eq dg partialQ from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ActionWeakVariation
variable {n : ℕ} {l r : ℝ}
local notation "J" => Icc l r
local notation "E" => Fin n → ℝ
local notation "Mat" => Matrix (Fin n) (Fin n) ℝ

private lemma detRegular {k : ℕ} {A : ℝ → Mat}
    (h : ∀ i j, ContDiffOn ℝ k (fun s => A s i j) J) :
    ContDiffOn ℝ k (fun s => (A s).det) J := by
  simp only [Matrix.det_apply']
  apply ContDiffOn.sum
  intro σ _
  apply ContDiffOn.mul contDiffOn_const
  apply contDiffOn_prod
  exact fun i _ => h _ _

private def solveMetric (A : Mat) (p : E) : E := A.det⁻¹ • A.cramer p

private lemma solveRegular {k : ℕ} {A : ℝ → Mat} {p : ℝ → (E)}
    (h : ∀ i j, ContDiffOn ℝ k (fun s => A s i j) J)
    (hd : ∀ s ∈ J, (A s).det ≠ 0) (hp : ContDiffOn ℝ k p J) :
    ContDiffOn ℝ k (fun s => solveMetric (A s) (p s)) J := by
  apply contDiffOn_pi.mpr
  intro i
  simp only [solveMetric, Pi.smul_apply, smul_eq_mul, Matrix.cramer_apply]
  apply ((detRegular h).inv hd).mul
  apply detRegular
  intro a b
  by_cases hb : b = i
  · simpa only [Matrix.updateCol_apply, ite_eq_left hb] using
      (show ContDiffOn ℝ k (fun s => p s a) J from contDiffOn_pi.mp hp a)
  · simp only [Matrix.updateCol_apply, ite_eq_right hb]
    exact h a b

private lemma detNonzero {A : Mat}
    (h : ∀ w : E, w ≠ 0 → 0 < ∑ i, ∑ j, A i j * w i * w j) : A.det ≠ 0 := by
  intro e
  obtain ⟨w,hw,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr e
  have H : 0 < ∑ i, w i * (A *ᵥ w) i := by
    simpa only [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_left_comm, mul_assoc, mul_comm]
      using h w hw
  simp [he] at H

private lemma primitiveDeriv {f g a : ℝ → ℝ} {c : ℝ} (hl : l < r)
    (hg : ContinuousOn g J) (he : f =ᵐ[volume.restrict J] g)
    (ha : ∀ t ∈ J, a t = c + ∫ u in l..t, f u)
    (s : ℝ) (hs : s ∈ J) : HasDerivWithinAt a (g s) J s := by
  have eq : ∀ t ∈ J, a t = c + ∫ u in l..t, g u := by
    intro t ht
    rw [ha t ht]
    congr 1
    apply intervalIntegral.integral_congr_ae
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp he] with u hu hut
    rw [uIoc_of_le ht.1] at hut
    exact hu ⟨hut.1.le, hut.2.trans ht.2⟩
  have : Fact (s ∈ J) := ⟨hs⟩
  have hi : IntervalIntegrable g volume l s :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
      ((hg.mono (Icc_subset_Icc_right hs.2)).integrableOn_Icc)
  exact ((intervalIntegral.integral_hasDerivWithinAt_right (s := J) hi
    (hg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc s) (hg s hs)).const_add c).congr
      eq (eq s hs)

private lemma upgrade {k : ℕ} {a g : ℝ → (E)} (hl : l < r)
    (h : ∀ s ∈ J, HasDerivWithinAt a (g s) J s) (hg : ContDiffOn ℝ k g J) :
    ContDiffOn ℝ (k+1 : ℕ) a J := by
  rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hl)]
  exact ⟨fun s hs => (h s hs).differentiableWithinAt, by simp,
    hg.congr fun s hs => (h s hs).derivWithin (uniqueDiffOn_Icc hl s hs)⟩

private lemma recoverDerivative {q V : ℝ → (E)} (hl : l < r)
    (hq : AbsolutelyContinuousOnInterval q l r) (hv : ContinuousOn V J)
    (he : deriv q =ᵐ[volume.restrict J] V) :
    ∀ s ∈ J, HasDerivWithinAt q (V s) J s := by
  have hc (i : Fin n) : AbsolutelyContinuousOnInterval (fun t => q t i) l r :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).lipschitzWith.comp_absolutelyContinuousOnInterval hq
  have hd : ∀ᵐ t : ℝ, ∀ i, t ∈ uIcc l r → DifferentiableAt ℝ (fun u => q u i) t :=
    ae_all_iff.mpr fun i => (hc i).ae_differentiableAt
  intro s hs
  apply hasDerivWithinAt_pi.mpr
  intro i
  apply primitiveDeriv (f := deriv (fun t => q t i)) (g := fun t => V t i)
    (c := q l i) hl (continuousOn_pi.mp hv i) _ _ s hs
  · filter_upwards [he, ae_restrict_of_ae hd, ae_restrict_mem measurableSet_Icc] with t ht hdt htJ
    have ht' : t ∈ uIcc l r := by rwa [uIcc_of_le hl.le]
    rw [← ht, deriv_pi (φ := q) (fun j => hdt j ht')]
  · intro t ht
    have sub : uIcc l t ⊆ uIcc l r := by
      rw [uIcc_of_le ht.1, uIcc_of_le hl.le]
      exact Icc_subset_Icc_right ht.2
    rw [((hc i).mono sub).integral_deriv_eq_sub, add_sub_cancel]

variable {O : Set (Fin n → ℝ)} {G : ℝ × (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {U : ℝ × (Fin n → ℝ) → ℝ}
private lemma forceRegular {q V : ℝ → (E)} {k : ℕ} (hl : l < r) (ho : IsOpen O)
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) (J ×ˢ O))
    (hu : ContDiffOn ℝ ∞ U (J ×ˢ O)) (hm : MapsTo q J O)
    (hq : ContDiffOn ℝ k q J) (hv : ContDiffOn ℝ k V J) :
    ContDiffOn ℝ k (fun s => force G U s (q s) (V s)) J := by
  apply contDiffOn_pi.mpr
  intro i
  have part (u : ℝ × (E) → ℝ) (h : ContDiffOn ℝ ∞ u (J ×ˢ O)) :
      ContDiffOn ℝ k (fun s => partialQ (J ×ˢ O) i u (s,q s)) J := by
    have H : ContDiffOn ℝ ∞ (partialQ (J ×ˢ O) i u) (J ×ˢ O) :=
      (h.fderivWithin ((uniqueDiffOn_Icc hl).prod ho.uniqueDiffOn) (by simp)).clm_apply contDiffOn_const
    exact (contDiffOn_infty.mp H k).comp (contDiffOn_id.prodMk hq) (fun s hs => ⟨hs,hm hs⟩)
  refine ContDiffOn.congr ?_ (fun s hs => force_eq ho hg hu hs (hm hs) (V s) i)
  unfold lagrangian
  apply ContDiffOn.add _ (part U hu)
  apply ContDiffOn.div _ contDiffOn_const (by simp)
  apply ContDiffOn.sum
  intro j _
  apply ContDiffOn.sum
  intro a _
  exact ((part _ (hg j a)).mul (contDiffOn_pi.mp hv j)).mul (contDiffOn_pi.mp hv a)

theorem momentumSmooth : MomentumSmooth := by
  intro n l r O G U q hl ho _hsym hpos hg hu hq hm _hlp h
  let A := fun s => G (s,q s)
  let F := fun s => force G U s (q s) (deriv q s)
  choose C hC using fun i => (h i).2
  let p := fun s i => C i + ∫ u in l..s, F u i
  let V := fun s => solveMetric (A s) (p s)
  have hd : ∀ s ∈ Icc l r, (A s).det ≠ 0 := fun s hs => detNonzero (hpos _ ⟨hs,hm hs⟩)
  have hsolve (s) (hs : s ∈ Icc l r) : A s *ᵥ V s = p s := by
    unfold V solveMetric
    rw [Matrix.mulVec_smul, Matrix.mulVec_cramer, inv_smul_smul₀ (hd s hs)]
  have he : deriv q =ᵐ[volume.restrict (Icc l r)] V := by
    filter_upwards [ae_all_iff.mpr hC, ae_restrict_mem measurableSet_Icc] with s hs hsJ
    apply Matrix.mulVec_injective_of_det_ne_zero (hd s hsJ)
    rw [hsolve s hsJ]
    exact funext hs
  have reg (k : ℕ) (hqk : ContDiffOn ℝ k q (Icc l r)) (hpk : ContDiffOn ℝ k p (Icc l r)) :
      ContDiffOn ℝ k V (Icc l r) :=
    solveRegular (A := A) (fun i j => (contDiffOn_infty.mp (hg i j) k).comp
      (contDiffOn_id.prodMk hqk) (fun s hs => ⟨hs,hm hs⟩)) hd hpk
  have q0 : ContDiffOn ℝ (0 : ℕ) q (Icc l r) := by
    simpa only [Nat.cast_zero, contDiffOn_zero, uIcc_of_le hl.le] using hq.continuousOn
  have p0 : ContDiffOn ℝ (0 : ℕ) p (Icc l r) := by
    apply contDiffOn_pi.mpr
    intro i
    rw [Nat.cast_zero, contDiffOn_zero]
    apply continuousOn_const.add
    have hi := intervalIntegral.continuousOn_primitive_interval
      ((intervalIntegrable_iff').mp (h i).1)
    rwa [uIcc_of_le hl.le] at hi
  have v0 := reg 0 q0 p0
  have dq := recoverDerivative hl hq v0.continuousOn he
  let B := fun s => force G U s (q s) (V s)
  have b0 : ContinuousOn B (Icc l r) := (forceRegular hl ho hg hu hm q0 v0).continuousOn
  have dp : ∀ s ∈ Icc l r, HasDerivWithinAt p (B s) (Icc l r) s := by
    intro s hs
    apply hasDerivWithinAt_pi.mpr
    intro i
    refine primitiveDeriv (f := fun t => F t i) (g := fun t => B t i) (c := C i)
      hl (continuousOn_pi.mp b0 i) ?_ (fun _ _ => rfl) s hs
    filter_upwards [he] with t ht
    simp only [F,B,ht]
  have H (k : ℕ) : ContDiffOn ℝ k q (Icc l r) ∧ ContDiffOn ℝ k p (Icc l r) := by
    induction k with
    | zero => exact ⟨q0,p0⟩
    | succ k ih =>
      have vk := reg k ih.1 ih.2
      exact ⟨upgrade hl dq vk, upgrade hl dp (forceRegular hl ho hg hu hm ih.1 vk)⟩
  refine ⟨contDiffOn_infty.mpr (fun k => (H k).1), V,
    contDiffOn_infty.mpr (fun k => reg k (H k).1 (H k).2), fun s hs => ⟨dq s hs, fun i => ?_⟩⟩
  exact (hasDerivWithinAt_pi.mp (dp s hs) i).congr
    (fun t ht => congrFun (hsolve t ht) i) (congrFun (hsolve s hs) i)
end IndexGeometry.GEO12.ActionVariation
