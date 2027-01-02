import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C02_08
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.SimpleConstruction
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C02_07
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C02_01

namespace PC2D1.FND05.C02_08
open Enumeration Register FND04 FND04.PairData Encodable

private theorem listIndices :
    ∃ t : List ℕ → ℕ, Computable t ∧ ∀ L x, x ∈ W (t L) ↔ x ∈ L := by
  let readList := fun u => (decode (α := List ℕ) (fstT u)).getD []
  have cr : Primrec readList :=
    Primrec.option_getD.comp (Primrec.decode.comp Pair.fstT_pr) (.const [])
  have hm : PrimrecPred (fun u => sndT u ∈ readList u) :=
    (Primrec.eq.exists_mem_list.comp cr Pair.sndT_pr).of_eq (by simp)
  let test := fun u => if sndT u ∈ readList u then some 0 else (none : Option ℕ)
  have ct : Computable test :=
    (Primrec.ite hm (.const (some 0)) (.const none)).to_comp
  obtain ⟨e, he⟩ := C01_06.acceptable.1 _ ct.ofOption
  obtain ⟨s, cs, hs⟩ := C01_06.acceptable.2.2
  refine ⟨fun L => s e (encode L), cs.comp (.const e) Computable.encode, ?_⟩
  intro L x
  change (phi _ _).Dom ↔ _
  rw [hs, he]
  simp only [test, readList, (Pair.projections _ _).1, (Pair.projections _ _).2,
    encodek, Option.getD_some]
  by_cases h : x ∈ L <;> simp [h]

theorem productiveInfiniteSubset {P : Set ℕ} (h : Productive P) :
    ∃ A : Set ℕ, CE A ∧ A.Infinite ∧ A ⊆ P := by
  obtain ⟨p, cp, hp⟩ := h
  obtain ⟨t, ct, ht⟩ := listIndices
  let Good := fun L : List ℕ => ∀ x ∈ L, x ∈ P
  have fresh (L : List ℕ) : ∃ x, Good L → x ∈ p (t L) ∧ x ∈ P ∧ x ∉ L := by
    by_cases g : Good L
    · obtain ⟨x, hx, hP, hn⟩ := hp (t L) (fun y hy => g y ((ht L y).mp hy))
      exact ⟨x, fun _ => ⟨hx, hP, fun hL => hn ((ht L x).mpr hL)⟩⟩
    · exact ⟨0, fun hL => (g hL).elim⟩
  choose nextVal hn using fresh
  let L : ℕ → List ℕ := fun n => Nat.rec [] (fun _ l => nextVal l :: l) n
  let f := fun n => nextVal (L n)
  have succ (n) : L (n+1) = f n :: L n := rfl
  have good (n) : Good (L n) := by
    induction n with
    | zero => simp [Good, L]
    | succ n ih =>
      intro x hx
      rw [succ, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact (hn _ ih).2.1
      · exact ih x hx
  have prior (i j : ℕ) (hij : i < j) : f i ∈ L j := by
    induction j with
    | zero => omega
    | succ j ih =>
      rw [succ, List.mem_cons]
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hij) with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr (ih hlt)
  have ne (i j) (hij : i < j) : f i ≠ f j := by
    intro heq
    exact (hn _ (good j)).2.2 (heq ▸ prior i j hij : f j ∈ L j)
  have inj : Function.Injective f := by
    intro i j he
    exact le_antisymm (le_of_not_gt (fun h => ne j i h he.symm))
      (le_of_not_gt (fun h => ne i j h he))
  -- Iterate only on the lists where productivity guarantees convergence.
  let step := fun l => (p (t l)).map (fun x => x :: l)
  have cstep : Partrec step :=
    (cp.comp ct).map (g := fun l x => x :: l) (Computable.list_cons.comp .snd .fst)
  have cL : Computable L := by
    have c := Partrec.nat_rec (Computable.id (α := ℕ))
      (Computable.const ([] : List ℕ)).partrec
      (h := fun _ q => step q.2) (cstep.comp (Computable.snd.comp .snd))
    apply c.of_eq_tot
    intro n
    change L n ∈ Nat.rec (motive := fun _ => Part (List ℕ)) (Part.some []) (fun _ ih => ih.bind step) n
    induction n with
    | zero => exact Part.mem_some _
    | succ n ih =>
      apply Part.mem_bind ih
      unfold step
      rw [Part.eq_some_iff.mpr (hn _ (good n)).1]
      simp [succ, f]
  have cf : Computable f := (cp.comp (ct.comp cL)).of_eq_tot fun n => (hn _ (good n)).1
  refine ⟨Set.range f, ((C02_01.totalRanges.2 _).mpr ⟨f, cf, rfl⟩).1,
    Set.infinite_range_of_injective inj, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact (hn _ (good n)).2.1

theorem simpleSet : Spec.simpleSet := by
  obtain ⟨S, hS, _⟩ := SimpleConstruction.existsSimple
  refine ⟨⟨S, hS⟩, ?_⟩
  intro A ha
  have immune (B : Set ℕ) (hb : CE B) (hi : B.Infinite) (hs : B ⊆ Aᶜ) : False := by
    obtain ⟨e, rfl⟩ := hb
    obtain ⟨x, hx, hw⟩ := ha.2.2 e hi
    exact hs hw hx
  constructor
  · intro hd
    exact immune _ ((C02_01.decisions.2.2 A).mp hd).2 ha.2.1 (Set.Subset.refl _)
  · intro hc
    obtain ⟨B, hb, hi, hs⟩ :=
      productiveInfiniteSubset (((C02_07.creativeIffComplete A ha.1).mpr hc).2)
    exact immune B hb hi hs

end PC2D1.FND05.C02_08
