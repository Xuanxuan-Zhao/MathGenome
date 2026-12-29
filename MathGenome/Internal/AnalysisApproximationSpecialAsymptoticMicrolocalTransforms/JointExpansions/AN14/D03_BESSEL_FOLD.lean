import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.D03_BESSEL_FOLD
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.BesselLocalization
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.BesselCoefficients
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.BesselAction
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.D01_UNIFORM_REAL

open Complex Filter Set
open JointExpansions.AN15.Airy
open scoped Real Topology
noncomputable section
namespace JointExpansions.AN14
open _root_.Specs.JointExpansions.AN14 _root_.Specs.JointExpansions.AN15
open Division Transfer

private lemma combineBounds {N : ℕ} {L C D : ℝ} {J U S k : ℂ}
    (hL : 1 ≤ L) (hC : 0 ≤ C)
    (hJ : ‖J - k * U‖ ≤ C / L^(N+1))
    (hU : ‖U - S‖ ≤ D / L^N * L ^ (-1 / 3 : ℝ)) :
    ‖J - k * S‖ ≤ (C + ‖k‖ * D) / L^N * L ^ (-1 / 3 : ℝ) := by
  have hi : L⁻¹ ≤ L ^ (-1 / 3 : ℝ) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  have hpos : 0 < L := by linarith
  calc
    _ = ‖(J - k * U) + k * (U - S)‖ := by congr 1; ring
    _ ≤ ‖J - k * U‖ + ‖k * (U - S)‖ := norm_add_le _ _
    _ ≤ C / L^(N+1) + ‖k‖ * (D / L^N * L ^ (-1 / 3 : ℝ)) := by
      rw [norm_mul]
      exact add_le_add hJ (mul_le_mul_of_nonneg_left hU (norm_nonneg _))
    _ ≤ C / L^N * L ^ (-1 / 3 : ℝ) + ‖k‖ * (D / L^N * L ^ (-1 / 3 : ℝ)) := by
      rw [pow_succ, ← div_div, div_eq_mul_inv (C / L^N) L]
      exact add_le_add (mul_le_mul_of_nonneg_left hi (by positivity)) le_rfl
    _ = _ := by ring

private lemma normalizedPair (a b : ℂ) (z L : ℝ) :
    (2 * (π : ℂ))⁻¹ * airyPair a b z L =
      a * ↑(L ^ (-(1/3 : ℝ)) : ℝ) * Ai ↑(-(L ^ (2/3 : ℝ) * z) : ℝ) -
      I * b * ↑(L ^ (-(2/3 : ℝ)) : ℝ) * deriv Ai ↑(-(L ^ (2/3 : ℝ) * z) : ℝ) := by
  have hp : (2 * (π : ℂ)) ≠ 0 := by exact_mod_cast (by positivity : (2:ℝ)*π ≠ 0)
  rw [inv_mul_eq_iff_eq_mul₀ hp]
  unfold airyPair
  simp only [ofReal_neg]
  ring

set_option maxHeartbeats 1600000 in
theorem besselFold : besselFoldType := by
  obtain ⟨A,ζ,g,t,X,χ,R,η,r,Z,δ,chart,az,dz,rz,odd,realX,j0,inv,_,hr,hrR,
    hZ,hη,hs,hδ,hχ,supp,one,range,ha,_,even,ext⟩ := besselLocalization
  let a : Hol := fun p => inverseJacobian X (p.1,g p.2)
  have ot := odd.mono fun _ h => h.1
  obtain ⟨zero,slope,u,hu,action⟩ := besselAction A ζ t X chart az dz rz ot
  obtain ⟨d,hZd,hd,hdR,f,α,β,H,hf,steps,est,_⟩ :=
    AN15.uniformReal R η r Z a χ hr hrR hZ.le hη (hη.trans hs) ha hχ supp one
  have sub : domain R d ⊆ domain R η :=
    Set.prod_mono Set.Subset.rfl (Metric.ball_subset_ball hd.le)
  have coeff := besselCoefficients A ζ g t X R d chart az dz rz ot
    (realX.mono fun _ h h₁ h₂ => (h h₁ h₂).2) j0 inv (hr.trans hrR)
    (hZ.trans hZd) hdR (fun p hp => ha p (sub hp)) (fun p hp => (even p (sub hp)).1)
  obtain ⟨lead,v,hv,data⟩ := coeff.2 f α β H ⟨hf,steps⟩
  let w := fun z : ℝ => ζ ↑(z-1)
  let c := fun j z => (α j (w z)).re
  let b := fun j z => (β j (w z)).re
  let ρ := min δ (min u v)
  have pos : 0 < ρ := lt_min hδ (lt_min hu hv)
  have ru : ρ ≤ u := (min_le_right _ _).trans (min_le_left _ _)
  have rv : ρ ≤ v := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ρ,fun z => (w z).re,c,b,pos,zero,slope,lead,?_,?_⟩
  · intro z hz
    obtain ⟨an,_,plus,minus⟩ := action z (by linarith)
    obtain ⟨reg,lead'⟩ := data z (by linarith)
    exact ⟨an,fun h => ⟨(plus h).1,(plus h).2.2⟩,
      fun h => ⟨(minus h).1,(minus h).2.2⟩,fun j => ⟨(reg j).1,(reg j).2.1⟩,lead'⟩
  intro N hN
  obtain ⟨C,hC,hout⟩ := ext (N+1)
  obtain ⟨D,hD,hin⟩ := est N hN
  let k := (2 * (π : ℂ))⁻¹
  refine ⟨C + ‖k‖ * D,by positivity,?_⟩
  intro n z hn hz L x
  have small := hz.trans (show ρ ≤ δ from min_le_left _ _)
  have hL : 1 ≤ L := by unfold L; exact_mod_cast (show 1 ≤ n from hn)
  obtain ⟨realw,bound,_⟩ := range (z-1) small
  have outer := (hout n (z-1) hn small).1
  have arg : 1 + (↑(z-1) : ℂ) = ↑z := by push_cast; ring
  rw [arg,realw,ofReal_re] at outer
  have inner := hin (w z).re L bound hL
  have total := combineBounds hL hC outer inner
  obtain ⟨reg,_⟩ := data z (by linarith)
  have pairs :
      k * (∑ j ∈ Finset.range N, (I / (L : ℂ))^j *
        airyPair (α j (w z).re) (β j (w z).re) (w z).re L) =
      ∑ j ∈ Finset.range N, (I / (L : ℂ))^j *
        (↑(c j z) * ↑(L ^ (-(1/3 : ℝ)) : ℝ) * Ai x -
         I * ↑(b j z) * ↑(L ^ (-(2/3 : ℝ)) : ℝ) * deriv Ai x) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have ea : α j ↑(w z).re = ↑(c j z) := by
      rw [← show w z = ↑(w z).re from realw]
      exact (reg j).2.2.1
    have eb : β j ↑(w z).re = ↑(b j z) := by
      rw [← show w z = ↑(w z).re from realw]
      exact (reg j).2.2.2
    rw [ea,eb,mul_left_comm]
    exact congrArg ((I / (L : ℂ))^j * ·) (normalizedPair _ _ _ _)
  rw [← pairs]
  exact total

end JointExpansions.AN14
