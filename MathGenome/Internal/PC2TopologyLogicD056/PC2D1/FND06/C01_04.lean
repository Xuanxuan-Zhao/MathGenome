import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C01_04
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.BorelUniversal
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C03_01

namespace PC2D1.FND06.C01_04
open Ordinal BorelLevels PC2D1.FND05.SequenceTrees
universe u

theorem exhaustion : Expected.exhaustion.{u} := by
  intro X _ _ s
  exact BorelLevels.exhaustion s

theorem universal : Expected.universal.{u} := BorelUniversal.universal

private theorem diagonal (ξ : Ordinal.{0}) (hp : 1 ≤ ξ) (hc : ξ < ω₁) :
    ∃ s : Set Cantor, Additive ξ s ∧ ¬ Multiplicative ξ s := by
  obtain ⟨U, hU, sections⟩ := (BorelUniversal.universal Cantor ξ hp hc).1
  let d : Cantor → Cantor × Cantor := fun x => (x, x)
  refine ⟨d ⁻¹' U, additive_preimage (show Continuous d from
    continuous_id.prodMk continuous_id) hU, ?_⟩
  intro hm
  obtain ⟨c, he⟩ := (sections (d ⁻¹' U)ᶜ).mp hm
  have h : (c, c) ∈ U ↔ (c, c) ∉ U := Set.ext_iff.mp he c
  exact iff_not_self h

theorem strict : Expected.strict.{u} := by
  intro X _ _ _ ξ hp hc
  obtain ⟨K, hK, hcount, _⟩ := C03_01.perfect_kernel X
  have hn : K.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, Set.compl_empty] at hcount
    exact Set.not_countable_univ hcount
  obtain ⟨f, hf, _⟩ := CantorInOpen.exists_embedding_inter hK isOpen_univ
    (by simpa using hn)
  let e := hf.toHomeomorph
  obtain ⟨s, hs, hns⟩ := diagonal ξ hp hc
  obtain ⟨t, ht, he⟩ := additive_extend (D := Set.range f)
    (additive_preimage e.symm.continuous hs)
  have hnt : ¬ Multiplicative ξ t := by
    intro hm
    have h := additive_preimage e.continuous
      (additive_preimage continuous_subtype_val (show Additive ξ tᶜ from hm)
        (X := ↥(Set.range f)))
    rw [Set.preimage_compl, he] at h
    apply hns
    change Additive ξ sᶜ
    simp only [Set.preimage_compl, Set.preimage_preimage,
      Homeomorph.symm_apply_apply] at h
    exact h
  exact ⟨⟨tᶜ, by simpa [BorelLevels.Multiplicative] using ht, hnt⟩, t, ht, hnt⟩

end PC2D1.FND06.C01_04
