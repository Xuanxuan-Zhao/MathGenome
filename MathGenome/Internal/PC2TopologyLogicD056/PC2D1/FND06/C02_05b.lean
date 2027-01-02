import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C02_05b
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.DisjointReduction
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C02_04

namespace PC2D1.FND06.C02_05b
open PC2D1.FND05.SequenceTrees PC2D1.FND06.Analytic C02_01 Set
open scoped PC2D1.FND06.TreeOrder
universe u

theorem reduction : Expected.reduction.{u} := by
  intro X m s P hP
  obtain ⟨Q, hQ, sub, dis, cover, keep, _⟩ := DisjointReduction.reduce P hP
  exact ⟨Q, hQ, sub, dis, cover, keep⟩

private def bits (i : ℕ) (x : Cantor) : Cantor := fun n => x (2*n+i)

private theorem interleave (a b : Cantor) :
    ∃ x, bits 0 x = a ∧ bits 1 x = b := by
  refine ⟨fun k => if k % 2 = 0 then a (k/2) else b (k/2), ?_, ?_⟩
  · funext n
    dsimp only [bits]
    rw [ite_eq_left (by omega), show (2*n+0)/2 = n by omega]
  · funext n
    dsimp only [bits]
    rw [ite_eq_right (by omega), show (2*n+1)/2 = n by omega]

theorem inseparable : Expected.inseparable := by
  have : Uncountable Cantor := by
    apply uncountable_iff_forall_not_surjective.mpr
    intro f hf
    obtain ⟨n, hn⟩ := hf (fun k => !(f k k))
    have h : f n n = !(f n n) := congrFun hn n
    cases e : f n n <;> simp [e] at h
  borelize Cantor
  obtain ⟨U, hU, code⟩ := C02_04.universal_analytic Cantor Cantor
  -- Pull back along the two diagonal maps before reducing.
  let D : ℕ → Set Cantor := fun i => {x | (bits i x, x) ∉ U}
  have hd (i : ℕ) : standardCoanalytic (D i) := by
    apply (standardCoanalytic_iff _).mpr
    apply (coanalytic_iff _).mpr
    have he : (D i)ᶜ = (fun x => (bits i x, x)) ⁻¹' U := by
      ext x
      exact not_not
    rw [he]
    have hc : Continuous (bits i) := continuous_pi fun n => continuous_apply (2*n+i)
    exact analytic_preimage (hc.measurable.prodMk measurable_id) hU
  let P : ℕ → Set Cantor
    | 0 => D 0
    | 1 => D 1
    | _ + 2 => ∅
  have hp : ∀ i, standardCoanalytic (P i)
    | 0 => hd 0
    | 1 => hd 1
    | _ + 2 => (standardCoanalytic_iff _).mpr
        (analytic_of_borel MeasurableSet.empty.compl)
  obtain ⟨Q, hQ, _, dis, _, keep⟩ := reduction P hp
  refine ⟨Q 0, Q 1, (standardCoanalytic_iff _).mp (hQ 0),
    (standardCoanalytic_iff _).mp (hQ 1), dis (by decide), ?_⟩
  rintro ⟨B, hB, sub, miss⟩
  obtain ⟨a, ha⟩ := (code B).mp (analytic_of_borel hB)
  obtain ⟨b, hb⟩ := (code Bᶜ).mp (analytic_of_borel hB.compl)
  obtain ⟨x, hx, hy⟩ := interleave a b
  have h0 : x ∈ P 0 ↔ x ∉ B := by
    change (bits 0 x, x) ∉ U ↔ _
    rw [hx, ha]
    rfl
  have h1 : x ∈ P 1 ↔ x ∈ B := by
    change (bits 1 x, x) ∉ U ↔ _
    rw [hy]
    exact (not_congr (Set.ext_iff.mp hb x).symm).trans not_not
  by_cases h : x ∈ B
  · apply Set.disjoint_left.mp miss h
    apply keep 1 x (h1.mpr h)
    rintro (_ | _ | j) hj
    · exact (h0.mp hj h).elim
    · rfl
    · exact False.elim hj
  · apply h
    apply sub
    apply keep 0 x (h0.mpr h)
    rintro (_ | _ | j) hj
    · rfl
    · exact (h (h1.mp hj)).elim
    · exact False.elim hj

end PC2D1.FND06.C02_05b
