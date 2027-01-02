import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.BorelUniversal
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.BorelLevels

namespace PC2D1.FND06.BorelUniversal
open Ordinal TopologicalSpace Spaces PC2D1.FND05.SequenceTrees Set BorelLevels
universe u
variable {X : Type u} [TopologicalSpace X]

private def Codes (ξ : Ordinal.{0}) (U : Set (Cantor × X)) : Prop :=
  Additive ξ U ∧ ∀ s : Set X, Additive ξ s → ∃ c, sectionAt U c = s

private theorem codes_compl {ξ : Ordinal.{0}} {U : Set (Cantor × X)}
    (h : Codes ξ U) : Multiplicative ξ Uᶜ ∧
      ∀ s : Set X, Multiplicative ξ s → ∃ c, sectionAt Uᶜ c = s := by
  refine ⟨by simpa [BorelLevels.Multiplicative] using h.1, ?_⟩
  intro s hs
  obtain ⟨c, hc⟩ := h.2 sᶜ hs
  exact ⟨c, show (sectionAt U c)ᶜ = s by rw [hc, compl_compl]⟩

variable [SecondCountableTopology X]

private theorem open_codes : ∃ U : Set (Cantor × X), Codes 1 U := by
  classical
  obtain ⟨B, hc, _, hb⟩ := exists_countable_basis X
  let : Countable B := hc.to_subtype
  obtain ⟨i, hi⟩ := Countable.exists_injective_nat B
  let A (b : B) : Set Cantor := {c | c (i b) = true}
  refine ⟨⋃ b : B, A b ×ˢ b.val, additive_one.mpr (isOpen_iUnion fun b => ?_), ?_⟩
  · exact ((isOpen_discrete ({true} : Set Bool)).preimage
      (continuous_apply (i b) : Continuous (fun c : Cantor => c (i b)))).prod (hb.isOpen b.property)
  intro s hs
  let c := Function.extend i (fun b : B => decide (b.val ⊆ s)) (fun _ => false)
  have bit (b : B) : c ∈ A b ↔ b.val ⊆ s := by
    change c (i b) = true ↔ _
    simp [c, hi.extend_apply]
  refine ⟨c, ?_⟩
  ext x
  change (c,x) ∈ (⋃ b : B, A b ×ˢ b.val) ↔ x ∈ s
  simp only [mem_iUnion, mem_prod, bit]
  constructor
  · rintro ⟨b, h, hx⟩
    exact h hx
  · intro hx
    obtain ⟨b,hb',hx',h⟩ := hb.isOpen_iff.mp (additive_one.mp hs) x hx
    exact ⟨⟨b,hb'⟩,h,hx'⟩

private def block (k : ℕ) (c : Cantor) : Cantor := fun j => c (Nat.pair k j)

private theorem continuous_block (k : ℕ) : Continuous (block k) :=
  continuous_pi fun j => continuous_apply (Nat.pair k j)

variable [MetrizableSpace X]

private theorem all_codes (ξ : Ordinal.{0}) (hp : 1 ≤ ξ) (hc : ξ < ω₁) :
    ∃ U : Set (Cantor × X), Codes ξ U := by
  classical
  induction ξ using WellFoundedLT.induction with
  | ind ξ ih =>
    rcases hp.eq_or_lt with rfl | h
    · exact open_codes
    let R := Ico (1 : Ordinal.{0}) ξ
    have hr : R.Countable :=
      (Cardinal.countable_Iio_of_lt_omega_one hc).mono fun _ hx => hx.2
    let : Countable R := hr.to_subtype
    let : Nonempty R := ⟨⟨1,le_rfl,h⟩⟩
    obtain ⟨e, he⟩ := exists_surjective_nat (R × ℕ)
    let r (k : ℕ) := (e k).1.val
    have lo (k : ℕ) : 1 ≤ r k := (e k).1.property.1
    have lt (k : ℕ) : r k < ξ := (e k).1.property.2
    choose U hU using fun k => ih (r k) (lt k) (lo k) ((lt k).trans hc)
    let f (k : ℕ) (p : Cantor × X) := (block k p.1, p.2)
    have hf (k : ℕ) : Continuous (f k) :=
      ((continuous_block k).comp continuous_fst).prodMk continuous_snd
    refine ⟨⋃ k, f k ⁻¹' (U k)ᶜ, (additive_iff h).mpr ⟨_, fun k =>
      ⟨r k, lo k, lt k, additive_preimage (hf k) (codes_compl (hU k)).1⟩, rfl⟩, ?_⟩
    intro s hs
    obtain ⟨a, ha, rfl⟩ := (additive_iff h).mp hs
    choose η hη hlt hm using ha
    let b (k : ℕ) := if η (e k).2 = r k then a (e k).2 else ∅
    have hb (k : ℕ) : Multiplicative (r k) (b k) := by
      unfold b
      split
      · next eq => rw [← eq]; exact hm _
      · exact (BorelLevels.closure (X := X) (lo k)).2.2.2.2.1
    choose d hd using fun k => (codes_compl (hU k)).2 _ (hb k)
    let c : Cantor := fun j => d j.unpair.1 j.unpair.2
    have dec (k : ℕ) : block k c = d k := by
      funext j
      simp [block, c]
    refine ⟨c, ?_⟩
    ext x
    change (c,x) ∈ (⋃ k, f k ⁻¹' (U k)ᶜ) ↔ _
    have mem (k : ℕ) : (c,x) ∈ f k ⁻¹' (U k)ᶜ ↔ x ∈ b k := by
      change (block k c,x) ∈ (U k)ᶜ ↔ _
      rw [dec, ← hd k]
      rfl
    simp only [mem_iUnion, mem]
    constructor
    · rintro ⟨k,hx⟩
      refine ⟨(e k).2, ?_⟩
      unfold b at hx
      split at hx
      · exact hx
      · exact False.elim hx
    · rintro ⟨n,hx⟩
      obtain ⟨k,hk⟩ := he (⟨η n,hη n,hlt n⟩,n)
      exact ⟨k, by simpa [b,r,hk] using hx⟩

theorem universal : Expected.universal.{u} := by
  intro Y _ _ _ ξ hp hc
  obtain ⟨U,hU⟩ := all_codes (X := Y) ξ hp hc
  have hV := codes_compl hU
  refine ⟨⟨U,hU.1,fun s => ⟨hU.2 s, ?_⟩⟩,⟨Uᶜ,hV.1,fun s => ⟨hV.2 s, ?_⟩⟩⟩
  · rintro ⟨c,rfl⟩
    exact additive_preimage (continuous_const.prodMk continuous_id : Continuous
      (fun x : Y => (c,x))) hU.1
  · rintro ⟨c,rfl⟩
    exact additive_preimage (continuous_const.prodMk continuous_id : Continuous
      (fun x : Y => (c,x))) hV.1

end PC2D1.FND06.BorelUniversal
