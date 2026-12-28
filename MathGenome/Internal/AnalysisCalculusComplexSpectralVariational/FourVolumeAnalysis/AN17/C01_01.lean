import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.C01_01
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.Weak
import MathGenome.Internal.VariationalMethods.VariationalNotes.Existence.ReflexiveDirectMethod

open Filter VariationalNotes.Existence.Specs
open scoped Topology
universe u

namespace FourVolumeAnalysis.AN17

theorem weakDirectMethod : Specs.weakDirectMethod.{u} := by
  intro X _ _ _ hX J K hclosed hp hb hc hl
  have hne : K.Nonempty := by
    obtain ⟨z, _⟩ := hp
    exact ⟨z, z.property⟩
  obtain ⟨z, hz, m, hj, hg⟩ :=
    VariationalNotes.Existence.reflexive_direct_method hX J K hne hclosed hp hb hc hl
  have lower : ∀ x ∈ K, (m : WithTop ℝ) ≤ J x :=
    fun x hx => hg.1 ⟨x, hx, rfl⟩
  have hi : (⨅ x ∈ K, toEReal (J x)) = (m : EReal) := by
    apply le_antisymm
    · exact iInf₂_le_of_le z hz (by rw [hj]; exact le_rfl)
    · exact le_iInf₂ fun x hx => WithBot.coe_le_coe.mpr (lower x hx)
  refine ⟨m, hi, ⟨z, hz, hj⟩, ?_, ?_⟩
  · intro a ha ht
    rw [hi] at ht
    obtain ⟨r, hr⟩ := exists_gt m
    obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds (EReal.coe_lt_coe hr)))
    have bounded : Bornology.IsBounded (Set.range (fun n : ℕ => a (n + N))) := by
      apply (hc r).subset
      rintro _ ⟨n, rfl⟩
      exact ⟨ha _, WithBot.coe_le_coe.mp (hN (n + N) (Nat.le_add_left N n)).le⟩
    obtain ⟨k, hk, x, hx⟩ := weakSubsequence hX _ bounded
    let j := fun n => k n + N
    have hjs : StrictMono j := fun _ _ h => Nat.add_lt_add_right (hk h) N
    have hK : ∀ n, a (j n) ∈ K := fun n => ha _
    have hmem := hclosed (fun n => a (j n)) x hK hx
    refine ⟨j, hjs, x, hmem, hx, le_antisymm ?_ (lower x hmem)⟩
    have hlim : Tendsto (fun n => toEReal (J (a (j n)))) atTop (𝓝 (m : EReal)) :=
      ht.comp hjs.tendsto_atTop
    have hle := hl (fun n => a (j n)) x hK hmem hx
    rw [hlim.liminf_eq] at hle
    exact WithBot.coe_le_coe.mp hle
  · intro hconv hs
    refine ⟨z, ⟨hz, hj⟩, ?_⟩
    rintro y ⟨hy, he⟩
    by_contra hne'
    have hpos : (0 : ℝ) < 1 / 2 := by norm_num
    have hsum : (1 : ℝ) / 2 + 1 / 2 = 1 := by norm_num
    have hlt := hs y hy z hz m m he hj hne' _ _ hpos hpos hsum
    rw [← add_mul, hsum, one_mul] at hlt
    exact hlt.not_ge (lower _ (hconv hy hz hpos.le hpos.le hsum))

end FourVolumeAnalysis.AN17
