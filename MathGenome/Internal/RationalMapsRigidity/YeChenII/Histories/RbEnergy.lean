import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.RbEnergy
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiEnergyLower
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiEnergyContacts
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiEnergyBlocks
import Batteries.Tactic.OpenPrivate

open Set
open scoped BigOperators

noncomputable section

namespace YeChenII

open HiEnergyBlocksSpec (positiveEnergyGaps)
open private green_nonnegative from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Potential
open private boundaryDistance_nonneg from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.EnGreen
open private finiteEnergy_sum pairing_sum_left from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiEnergyBlocks

private theorem marked_difference_eq (d : HiEnergySpec.MarkedEnergyData) (α : ℝ) (i : ℤ) :
    d.hD α i - d.hY α i = d.p i := by
  classical
  funext x
  change HiGreenSpec.greenDifference (d.D i) (d.A α i) (d.z i) x -
      HiGreenSpec.greenDifference (d.Y i) (d.A α i) (d.z i) x =
      HiGreenSpec.greenDifference (d.D i) (d.Y i) (d.z i) x
  by_cases hx : x = d.z i
  · simp only [HiGreenSpec.greenDifference, ite_eq_left hx]
    ring
  · simp only [HiGreenSpec.greenDifference, ite_eq_right hx]
    ring

theorem rbEnergy : RbEnergySpec.rbEnergy_type := by
  classical
  intro 𝒰 hthick
  obtain ⟨β, hβ, hlower⟩ := lowerGreenPairing hthick
  refine ⟨β, hβ, ?_⟩
  intro b α hb hα
  obtain ⟨H, hH, hinner⟩ := markedInnerBall_energy_contacts 𝒰 hthick b α hb hα
  refine ⟨384 * H + 1, by positivity, ?_⟩
  intro d b₀ q c γ hmarked hdomains hrat hb₀ hballs hcut hc hγ hγ₁ hambient
  obtain ⟨hinnerEnergy, hcontacts⟩ := hinner d b₀ hmarked hdomains hrat hballs
  have hYsub (i : ℤ) : d.Y i ⊆ d.D i := fun _ hx =>
    (connectedComponentIn_subset _ _ hx).1
  have hz (i : ℤ) (hi : i ∈ d.indices) : d.z i ∈ d.Y i :=
    mem_connectedComponentIn (hmarked.2 i hi).2.2.2
  have hv (i : ℤ) (_ : i ∈ d.indices) : 0 ≤ d.v c i :=
    green_nonnegative (d.D i) (d.z i) c
  have hpFinite (i : ℤ) (hi : i ∈ d.indices) : HasFiniteDirichletEnergy (d.p i) :=
    (greenDifference_pair hthick (hdomains.2.2 i hi).1 (hdomains.2.2 i hi).2
      (hYsub i) (hz i hi)).2.2.2.1
  have hradius (i : ℤ) (hi : i ∈ d.indices) : 0 ≤ d.r i := by
    obtain ⟨l, k, hl, hk, hcmp⟩ := hthick.2
    have hδ := (hcmp (d.D i) (hdomains.2.2 i hi).1).2 (d.z i) (hYsub i (hz i hi))
    exact nonneg_of_mul_nonneg_right ((boundaryDistance_nonneg _ _).trans hδ.2) hk
  have htest (i : ℤ) (hi : i ∈ d.indices) :
      d.v c i / 2 ≤ dirichletPairing (d.p i) (d.g c γ) :=
    hlower hdomains.2.1 (hdomains.2.2 i hi).1 (hdomains.2.2 i hi).2
      (hYsub i) (hmarked.2 i hi).2.1 (hz i hi) hc hγ hγ₁ (hambient i hi)
      ((hrat.2.2 i hi).2.trans (mul_le_mul_of_nonneg_right hb₀ (hradius i hi)))
  have hgap : (positiveEnergyGaps d.first d.last q (d.hD α) (d.hY α)).card ≤ d.P α q := by
    apply Finset.card_le_card
    intro k hk
    change k ∈ (Finset.Ioo 0 q).filter _ at hk
    change k ∈ (Finset.Ioo 0 q).filter _
    obtain ⟨hk, i, hi, j, hj, hji, hpos⟩ := Finset.mem_filter.mp hk
    exact Finset.mem_filter.mpr ⟨hk, i, hi, j, hj, hji, hcontacts i hi j hj hpos⟩
  have hlong (i : ℤ) (hi : i ∈ d.indices) (j : ℤ) (hj : j ∈ d.indices)
      (hij : q ≤ j - i) :
      dirichletPairing (d.hD α i - d.hY α i) (d.hD α j - d.hY α j) ≤ 0 := by
    rw [marked_difference_eq, marked_difference_eq]
    exact markedGreenDifference_pair_nonpos d 𝒰 hmarked hdomains i hi j hj (hcut.2 i hi j hj hij)
  let w := ∑ i ∈ d.indices, d.v c i • d.p i
  have hwEnergy :
      dirichletPairing w w ≤ 12 * H * (1 + 2 * (d.P α q : ℝ)) * d.energySum c := by
    have h := historyEnergyBlocks d.first d.last q (d.P α q) H (d.v c) (d.hD α)
      (d.hY α) hcut.1 hv (fun i hi => ⟨(hinnerEnergy i hi).1, (hinnerEnergy i hi).2.1⟩)
      (fun i hi => (hinnerEnergy i hi).2.2) hgap hlong
    simp only [marked_difference_eq] at h
    exact h
  obtain ⟨_, hgFinite, _, hgEnergy, _⟩ :=
    truncatedGreen_pair hthick hdomains.2.1 hc (show 0 < 4 * γ by positivity)
  change dirichletPairing (d.g c γ) (d.g c γ) = 4 * γ at hgEnergy
  have hwTerms (i : ℤ) (hi : i ∈ d.indices) :
      HasFiniteDirichletEnergy (d.v c i • d.p i) :=
    finiteEnergy_smul (d.v c i) (hpFinite i hi)
  have hwFinite : HasFiniteDirichletEnergy w := finiteEnergy_sum hwTerms
  have hsum (i : ℤ) (hi : i ∈ d.indices) :
      (d.v c i) ^ 2 / 2 ≤ dirichletPairing (d.v c i • d.p i) (d.g c γ) := calc
    (d.v c i) ^ 2 / 2 = d.v c i * (d.v c i / 2) := by ring
    _ ≤ d.v c i * dirichletPairing (d.p i) (d.g c γ) :=
      mul_le_mul_of_nonneg_left (htest i hi) (hv i hi)
    _ = _ := (dirichletPairing_smul_left (d.v c i) (hpFinite i hi) hgFinite).symm
  have htestSum : d.energySum c / 2 ≤ dirichletPairing w (d.g c γ) := by
    change (∑ i ∈ d.indices, (d.v c i) ^ 2) / 2 ≤ dirichletPairing _ _
    rw [Finset.sum_div]
    exact (Finset.sum_le_sum hsum).trans_eq (pairing_sum_left hwTerms hgFinite).symm
  let σ := d.energySum c
  have hσ : 0 ≤ σ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  change σ ≤ (384 * H + 1) * γ * (1 + (d.P α q : ℝ))
  rcases hσ.eq_or_lt with hzero | hpos
  · rw [← hzero]
    positivity
  have hsquared :
      (σ / 2) ^ 2 ≤ (12 * H * (1 + 2 * (d.P α q : ℝ)) * σ) * (4 * γ) := by
    calc
      (σ / 2) ^ 2 ≤ dirichletPairing w (d.g c γ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) htestSum 2
      _ ≤ dirichletPairing w w * dirichletPairing (d.g c γ) (d.g c γ) :=
        dirichletPairing_sq_le hwFinite hgFinite
      _ ≤ _ := by
        rw [hgEnergy]
        exact mul_le_mul_of_nonneg_right hwEnergy (by positivity)
  have hcancel : σ ≤ 192 * H * γ * (1 + 2 * (d.P α q : ℝ)) := by
    apply le_of_mul_le_mul_right _ hpos
    calc
      σ * σ = 4 * (σ / 2) ^ 2 := by ring
      _ ≤ 4 * ((12 * H * (1 + 2 * (d.P α q : ℝ)) * σ) * (4 * γ)) :=
        mul_le_mul_of_nonneg_left hsquared (by norm_num)
      _ = (192 * H * γ * (1 + 2 * (d.P α q : ℝ))) * σ := by ring
  refine hcancel.trans ?_
  calc
    192 * H * γ * (1 + 2 * (d.P α q : ℝ))
        ≤ (192 * H * γ) * (2 * (1 + (d.P α q : ℝ))) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = (384 * H) * γ * (1 + (d.P α q : ℝ)) := by ring
    _ ≤ (384 * H + 1) * γ * (1 + (d.P α q : ℝ)) := by
      gcongr
      linarith

end YeChenII
