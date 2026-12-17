import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.GFourier
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.CommonColumns
import Batteries.Tactic.OpenPrivate

noncomputable section

open Set
open scoped ContDiff Topology
open Specs.ComplexShiftLimits.Companion.BoxCoefficients

namespace ArithmeticShiftLaws.GFourier

open Specs.ArithmeticShiftLaws.GFourier
open ComplexShiftLimits.Companion

open private interior_of_support weight_growth from
  MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.CommonColumns
open private summable_weight_product from
  MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.BoxCoefficients

private lemma contDiff_of_interiorSupport {a b : ℝ} {m : ℕ} {K : Kernel}
    (hK : ContDiffOn ℝ (m : WithTop ℕ∞) K (Icc a b ×ˢ Icc a b))
    (hS : interiorSupport a b K) : ContDiff ℝ (m : WithTop ℕ∞) K := by
  obtain ⟨δ, hδ, hS⟩ := hS
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ Ioo a b ×ˢ Ioo a b
  · exact hK.contDiffAt (Filter.mem_of_superset ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hz)
      (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))
  · have hsub : Icc (a + δ) (b - δ) ×ˢ Icc (a + δ) (b - δ) ⊆ Ioo a b ×ˢ Ioo a b :=
      Set.prod_mono (Icc_subset_Ioo (by linarith) (by linarith))
        (Icc_subset_Ioo (by linarith) (by linarith))
    have hopen : IsOpen (Icc (a + δ) (b - δ) ×ˢ Icc (a + δ) (b - δ))ᶜ :=
      (isClosed_Icc.prod isClosed_Icc).isOpen_compl
    have hzero : K =ᶠ[𝓝 z] (fun _ => (0 : ℂ)) :=
      (hopen.eventually_mem (fun h => hz (hsub h))).mono
        (fun w hw => Function.notMem_support.mp (fun h => hw (hS h)))
    exact contDiffAt_const.congr_of_eventuallyEq hzero

theorem coefficient_bound : CoefficientBound := by
  intro a b hab j
  obtain ⟨C, hC, hbound⟩ := BoxCoefficients.coefficient_bound a b hab j
  refine ⟨C, hC, fun K B hB hK hS hD => ?_⟩
  exact hbound K B hB (contDiff_of_interiorSupport hK hS) hS hD

theorem fourier_expansion : FourierExpansion := by
  intro a b hab j K B hB hK hS hD
  exact BoxCoefficients.fourier_expansion a b hab j K B hB
    (contDiff_of_interiorSupport hK hS) hS hD

theorem common_tests : CommonTests := by
  intro a b c d hac hcd hdb j
  obtain ⟨χ, D, hD, hχ, hs, h1, htests, hseries⟩ :=
    CommonColumns.common_tests a b c d hac hcd hdb j
  refine ⟨χ, D, hD, hχ, hs, h1, htests, fun K B hB hK hS hbound => ?_⟩
  exact hseries K B hB (contDiff_of_interiorSupport hK (interior_of_support hac hdb hS))
    hS hbound

theorem weighted_decay_summable : WeightedDecaySummable := by
  intro j
  simpa only [weight_growth] using summable_weight_product 0

theorem bilinear_bound : BilinearBound := by
  intro a b c d hac hcd hdb j
  obtain ⟨C, hC, hbound⟩ := CommonColumns.bilinear a b c d hac hcd hdb j
  refine ⟨C, hC, ?_⟩
  intro ι β γ rows cols₁ cols₂ A E x y K B L R hB hK hL hR
  refine hbound rows cols₁ cols₂ A E x y K B L R hB (fun h hh => ?_) hL hR
  obtain ⟨hreg, hS, hD⟩ := hK h hh
  exact ⟨contDiff_of_interiorSupport hreg (interior_of_support hac hdb hS), hS, hD⟩

end ArithmeticShiftLaws.GFourier
