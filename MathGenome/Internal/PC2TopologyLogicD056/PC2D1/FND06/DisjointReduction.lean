import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.DisjointReduction
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C02_08

namespace PC2D1.FND06.DisjointReduction
open Analytic RankBound C02_01 Set
universe u
variable {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]

private lemma tagged (P : ℕ → Set X) (hp : ∀ i, standardCoanalytic (P i)) :
    standardCoanalytic {p : X × ℕ | p.1 ∈ P p.2} := by
  let := upgradeStandardBorel X
  change standardAnalytic _ᶜ
  rw [show {p : X × ℕ | p.1 ∈ P p.2}ᶜ =
      ⋃ i, (fun x : X => (x,i)) '' (P i)ᶜ by
    ext ⟨x,i⟩
    simp]
  apply (standardAnalytic_iff _).mpr
  apply analytic_iUnion
  intro i
  exact analytic_image (measurable_id.prodMk measurable_const)
    ((standardAnalytic_iff (P i)ᶜ).mp (hp i))

private def winners (P : ℕ → Set X) (r : X × ℕ → Ordinal.{0}) (i : ℕ) : Set X :=
  {x | x ∈ P i ∧ ∀ j, x ∈ P j →
    if j < i then r (x,i) < r (x,j) else r (x,i) ≤ r (x,j)}

private lemma survivors (P : ℕ → Set X) (hp : ∀ i, standardCoanalytic (P i))
    (r : X × ℕ → Ordinal.{0}) (hc : Comparisons {p | p.1 ∈ P p.2} r) (i : ℕ) :
    standardCoanalytic (winners P r i) := by
  classical
  let := upgradeStandardBorel X
  obtain ⟨W,C,S,D,hw,_,hs,_,test⟩ := hc
  let f := fun (j : ℕ) (x : X) => ((x,j),(x,i))
  let bad : Option ℕ → Set X
    | none => (P i)ᶜ
    | some j => f j ⁻¹' (if j < i then W else S)
  have better (x : X) (hx : x ∈ P i) (j : ℕ) :
      x ∈ bad (some j) ↔ x ∈ P j ∧
        ¬ (if j < i then r (x,i) < r (x,j) else r (x,i) ≤ r (x,j)) := by
    have t := test (x,i) hx (x,j)
    by_cases h : j < i
    · simpa [bad,f,h] using t.1
    · simpa [bad,f,h] using t.2.2.1
  have eq : (winners P r i)ᶜ = ⋃ k, bad k := by
    ext x
    rw [mem_iUnion]
    constructor
    · intro hn
      by_cases hx : x ∈ P i
      · by_contra he
        apply hn
        refine ⟨hx, fun j hj => ?_⟩
        by_contra h
        exact he ⟨some j, (better x hx j).mpr ⟨hj,h⟩⟩
      · exact ⟨none,hx⟩
    · rintro ⟨(_ | j),h⟩ hx
      · exact h hx.1
      · obtain ⟨hj,hn⟩ := (better x hx.1 j).mp h
        exact hn (hx.2 j hj)
  change standardAnalytic (winners P r i)ᶜ
  rw [eq]
  apply (standardAnalytic_iff _).mpr
  apply analytic_iUnion
  rintro (_ | j)
  · exact (standardAnalytic_iff (P i)ᶜ).mp (hp i)
  · have hm : Measurable (f j) :=
      (measurable_id.prodMk measurable_const).prodMk (measurable_id.prodMk measurable_const)
    have ha : standardAnalytic (if j < i then W else S) := by
      split
      · exact hw
      · exact hs
    exact analytic_preimage hm ((standardAnalytic_iff _).mp ha)

theorem reduce : Expected.reduce.{u} := by
  intro X m s P hp
  obtain ⟨T,_,_,hc,hcount,_⟩ := C02_08.ranks _ (tagged P hp)
  let r := fun p => RankMaps.rootRank (T p)
  refine ⟨winners P r, survivors P hp r hc, fun _ _ h => h.1, ?_, ?_, ?_,
    r, hc, fun i x hx => hcount (x,i) hx, fun _ _ => Iff.rfl⟩
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro x hi hj
    have a := hi.2 j hj.1
    have b := hj.2 i hi.1
    rcases lt_or_gt_of_ne hij with h | h
    · rw [ite_eq_right h.not_gt] at a
      rw [ite_eq_left h] at b
      exact b.not_ge a
    · rw [ite_eq_left h] at a
      rw [ite_eq_right h.not_gt] at b
      exact a.not_ge b
  · apply le_antisymm
    · exact iUnion_mono fun _ _ h => h.1
    · intro x hx
      obtain ⟨k,hk⟩ := mem_iUnion.mp hx
      obtain ⟨a,⟨l,hl,he⟩,ha⟩ := wellFounded_lt.has_min
        ((fun j => r (x,j)) '' {j | x ∈ P j}) ⟨_,k,hk,rfl⟩
      obtain ⟨i,⟨hi,ei⟩,least⟩ := wellFounded_lt.has_min
        {j | x ∈ P j ∧ r (x,j) = a} ⟨l,hl,he⟩
      refine mem_iUnion.mpr ⟨i,hi,fun j hj => ?_⟩
      have le : a ≤ r (x,j) := le_of_not_gt (ha _ ⟨j,hj,rfl⟩)
      rw [ei]
      split
      · rename_i h
        exact lt_of_le_of_ne le fun e => least j ⟨hj,e.symm⟩ h
      · exact le
  · intro i x hx unique
    refine ⟨hx,fun j hj => ?_⟩
    rw [unique j hj, ite_eq_right (lt_irrefl i)]

end PC2D1.FND06.DisjointReduction
