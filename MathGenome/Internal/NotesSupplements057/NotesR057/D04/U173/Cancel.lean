import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D04.U173.Cancel
import MathGenome.Internal.NotesSupplements057.NotesR057.D04.U173.Matching

/-! R057-D04-173. Cancellation before collection of repeated patches. -/
open Specs.D04.C01.EuclideanInterfaces.Model
open Specs.D04.C13.NormalizedFormsAndWedge.Model
open Specs.D04.C15.FiniteGeometricPatchIntegrals.Model
open Specs.FourVolumeAnalysis.AN02.PieceFaces.Model (Piece)
open Specs.NotesR057.D04.U173.Chains.Model
open Specs.NotesR057.D04.U173.Matching.Model
open Specs.NotesR057.D04.U173.Cancel
open D04.GeometricPatches (matching_reparametrization chain_integral_single)

namespace NotesR057.D04.U173.Cancel

private theorem transported {d n : ℕ} {O : Set (E n)}
    (ω : FormField n d) (hω : IsCrForm (some 0) O ω)
    {p q : WeightedPatch d O} {δ : ℤ} (h : Transport p q δ) :
    patchIntegral p.patch p.weight ω = δ • patchIntegral q.patch q.weight ω := by
  obtain ⟨hs, ⟨e, he, hw⟩, _⟩ := h
  have hs' : (δ : ℝ) = 1 ∨ (δ : ℝ) = -1 := by
    rcases hs with rfl | rfl <;> norm_num
  rw [zsmul_eq_mul]
  exact matching_reparametrization p.patch q.patch δ hs' e he ω hω
    p.weight q.weight p.continuous q.continuous hw

theorem paired_zero : paired_zeroType := by
  intro d n m O P ω hω x y h
  obtain ⟨δ, ht, hz, _⟩ := h
  rw [transported ω hω ht, ← mul_smul, ← add_smul, hz, zero_smul]

theorem carried_integral : carried_integralType := by
  intro d n m O P ω hω x y h
  obtain ⟨_, hm, δ, ht, hs⟩ := h
  rw [transported ω hω ht, ← mul_smul, hm, hs, mul_assoc]

theorem cancel : cancelType := by
  intro d n m O P ι inst r L outer A ω hω
  let term := fun x : Occurrence P => (x.multiplicity * signInt x.orientation) •
    patchIntegral x.weighted.patch x.weighted.weight ω
  simp only [chain, map_sum, chain_integral_single]
  change (∑ i, term (L i)) = ∑ i, term (outer i)
  rw [← Equiv.sum_comp A.enumerate (fun i => term (L i)), Fintype.sum_sum_type,
    Fintype.sum_prod_type]
  have hp : ∀ j : Fin A.pairCount,
      (∑ b : Bool, term (L (A.enumerate (.inr (j, b))))) = 0 := by
    intro j
    rw [Fintype.sum_bool, add_comm]
    exact paired_zero ω hω _ _ (A.inside j)
  simp only [hp, Finset.sum_const_zero, add_zero]
  exact Finset.sum_congr rfl fun i _ => carried_integral ω hω _ _ (A.outside i)

end NotesR057.D04.U173.Cancel
