import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D04.U174.Main
import MathGenome.Internal.NotesSupplements057.NotesR057.D04.U173.Directed
import MathGenome.Internal.NotesSupplements057.NotesR057.D04.U174.Volume
import MathGenome.Internal.MultivariableAnalysis.D04.C12.GreenCirculationAndFlux

/-! R057-D04-174. Green formulas for a single mixed boundary display. -/
noncomputable section
open Set
open scoped Classical
open Specs.D04.C01.EuclideanInterfaces.Model
open Specs.D04.C02.DerivativeInterfaces.Model
open Specs.D04.C02.DerivativeBridge.Model
open Specs.D04.C06.JordanRegions.Model
open Specs.D04.C12.GreenCirculationAndFlux.Model
open Specs.D04.C13.NormalizedFormsAndWedge.Model
open Specs.D04.C13.ExteriorDerivative.Model
open Specs.D04.C13.OrientedEuclideanDictionary.Model
open Specs.D04.C15.FiniteGeometricPatchIntegrals.Model
open Specs.FourVolumeAnalysis.AN02.PieceFaces.Model (Piece)
open Specs.FourVolumeAnalysis.AN02.WeightedStokes (HasBulkIntegral)
open Specs.NotesR057.D04.U173.Chains.Model
open Specs.NotesR057.D04.U173.Matching.Model
open NotesR057.D04.U173
open Specs.NotesR057.D04.U174.Main

namespace NotesR057.D04.U174.Main

private lemma bulk {O : Set (E 2)} (B : Piece 1 O) (ω : FormField 2 1)
    (v : ℝ) (h : HasBulkIntegral B ω v) :
    MixedPiece.HasIntegral B.body (exteriorDerivative ω) v := by
  unfold HasBulkIntegral at h
  cases e : B.body with
  | inl c => rw [e] at h; exact h.2
  | inr M =>
    rw [e] at h
    exact fun A => (h.2.2.2 A).2

theorem mixed_green : mixed_greenType := by
  intro m r O B a outer hm P Q hO hP hQ
  obtain ⟨I, hi, hI⟩ := Directed.directed B a outer hm _
    (D04.Green.circulation_regular O P Q hO hP hQ)
  obtain ⟨J, hj, hJ⟩ := Directed.directed B a outer hm _
    (D04.Green.flux_regular O P Q hO hP hQ)
  refine ⟨I, J, fun j => ⟨hi j, hj j, ?_, ?_⟩, hI, hJ⟩
  · rw [← D04.Green.exterior_circulation_all P Q]
    exact bulk _ _ _ (hi j)
  · rw [← D04.Green.exterior_flux_all P Q]
    exact bulk _ _ _ (hj j)

theorem riemann_green : riemann_greenType := by
  intro m r O B outer hm ha hs hover P Q hO hP hQ
  obtain ⟨I, J, h, hI, hJ⟩ := mixed_green B _ outer hm P Q hO hP hQ
  obtain ⟨D, e, _, _, vol⟩ := mixed_volume (d := 1) hO (fun i => (B i).body) ha hs hover
  have hp (i : Fin 2) : ContinuousOn (fun x => scalarPartialDerivative P x i) O :=
    D04.crOn_scalarPartialDerivative 0 O P hO hP i
  have hq (i : Fin 2) : ContinuousOn (fun x => scalarPartialDerivative Q x i) O :=
    D04.crOn_scalarPartialDerivative 0 O Q hO hQ i
  obtain ⟨hk, hc, ec, _, sc⟩ := vol (circulationDensity P Q) ((hq 0).sub (hp 1))
  obtain ⟨_, hd, ed, _, sd⟩ := vol (divergenceDensity P Q) ((hp 0).add (hq 1))
  simp only [Int.cast_one, one_mul] at hI hJ
  exact ⟨hk, hc, hd, ec.trans ((sc I fun j => (h j).2.2.1).trans hI),
    ed.trans ((sd J fun j => (h j).2.2.2).trans hJ)⟩

theorem outer_lines : outer_linesType := by
  intro m r O B outer P Q hO hP hQ
  refine ⟨D04.Green.circulation_regular O P Q hO hP hQ,
    D04.Green.flux_regular O P Q hO hP hQ, ?_, ?_⟩
  · intro ω hω
    constructor
    · simp only [chain, map_sum, D04.GeometricPatches.chain_integral_single,
        zsmul_eq_mul, Int.cast_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Chains.signInt_cast (outer i).orientation]
    · intro i
      have hc : IsCrForm (some 0) O ω :=
        ⟨hO, fun i => ((D04.crOn_iff_contDiffOn 1 O _ hO).mp (hω.2 i)).continuousOn⟩
      exact D04.GeometricPatches.weighted_integrable _ ω hc _ (outer i).weighted.continuous
  · intro i u
    let t := outer i
    let p := t.weighted
    let x := p.patch.map u
    let v := fderiv ℝ p.patch.map u (standardBasis 1 0)
    let s := t.orientation.val
    let a := (t.multiplicity : ℝ)
    obtain ⟨hw, hf⟩ := D04.Green.patch_line_coefficients p.patch P Q u
    have work : a * s * weightedCoefficient p.patch p.weight (circulationForm P Q) u =
        a * p.weight x * (P x * (s • v) 0 + Q x * (s • v) 1) := by
      rw [weightedCoefficient, hw]
      change a * s * (p.weight x * (P x * v 0 + Q x * v 1)) =
        a * p.weight x * (P x * (s * v 0) + Q x * (s * v 1))
      ring
    have flux : a * s * weightedCoefficient p.patch p.weight (planarFluxForm P Q) u =
        a * p.weight x * ((P x * rightUnitNormal (s • v) 0 +
          Q x * rightUnitNormal (s • v) 1) * ‖s • v‖) := by
      rw [weightedCoefficient, hf, ← D04.Green.flux_speed P Q x (s • v),
        ← D04.Green.flux_speed P Q x v, D04.Green.flux_apply, D04.Green.flux_apply]
      change a * s * (p.weight x * (P x * v 1 - Q x * v 0)) =
        a * p.weight x * (P x * (s * v 1) - Q x * (s * v 0))
      ring
    refine ⟨work, flux, ?_⟩
    intro hz
    change s • v = 0 at hz
    rw [hz] at work flux
    refine ⟨work.trans (by simp), flux.trans (by simp), ?_⟩
    change rightUnitNormal (s • v) = 0
    simp [hz, rightUnitNormal]

set_option backward.isDefEq.respectTransparency false in
theorem positive_frame : positive_frameType := by
  intro v hv
  let τ := ‖v‖⁻¹ • v
  let n := rightUnitNormal v
  have ht : ‖τ‖ = 1 := by
    rw [show τ = ‖v‖⁻¹ • v from rfl, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have h0 : n 0 = τ 1 := rfl
  have h1 : n 1 = -τ 0 := by
    change ‖v‖⁻¹ * -(v 0) = -(‖v‖⁻¹ * v 0)
    rw [mul_neg]
  have hi (a b : E 2) : inner ℝ a b = a 0 * b 0 + a 1 * b 1 := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]
  refine ⟨ht, D04.Green.rightUnitNormal_unit v hv, ?_, ?_, ?_⟩
  · change inner ℝ n τ = 0
    rw [hi, h0, h1]
    ring
  · change 0 < Matrix.det (fun i j : Fin 2 => (![n,τ] j) i)
    rw [Matrix.det_fin_two]
    change 0 < n 0 * τ 1 - τ 0 * n 1
    rw [h0, h1]
    have he := real_inner_self_eq_norm_sq τ
    rw [hi, ht] at he
    linarith
  · intro ν hn ho hp
    obtain ⟨he, hf⟩ := D04.Green.unit_normal_rotation ν τ hn ht ho hp
    change ν = n
    ext i
    fin_cases i
    · exact hf.symm.trans h0.symm
    · change ν 1 = n 1
      rw [h1, he, neg_neg]

end NotesR057.D04.U174.Main
