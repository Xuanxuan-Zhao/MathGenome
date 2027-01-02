import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.D01_06
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.OmniLogic
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.D01_05

namespace PC2D1.FND04.D01_06
open BinaryTheory Omniscience BinaryLanguage Kleene Programs PairData

theorem comparison : HA_bin ∅
    (.conj (.imp LPO (.conj WLPO MP)) (.imp (.conj WLPO MP) LPO)) :=
  OmniLogic.comparison

theorem lesser : HA_bin ∅ (.imp WLPO LLPO) := OmniLogic.lesser

private def test (i n : Nat) : Part Bool :=
  (app i n).map (fun b => b == 1)

private def search (i : Nat) : Part Nat :=
  (Nat.rfind (test i)).map (fun n => pairT n 0)

private theorem search_partrec : Partrec search := by
  have hu : Partrec (fun p : Nat × Nat => app p.1 p.2) := Kleene.universal
  have ht : Partrec₂ test :=
    hu.map (g := fun _ b => b == 1)
      (Primrec.beq.comp Primrec.snd (Primrec.const 1)).to_comp
  exact (Partrec.rfind ht).map (g := fun _ n => pairT n 0)
    (Pair.pairT_pr.comp Primrec.snd (Primrec.const 0)).to_comp

private theorem search_success (i : Nat) (a : Nat → Nat) (ha : Names .seq i a)
    (m : Nat) (hm : a m = 1) :
    ∃ n, pairT n 0 ∈ search i ∧ a n = 1 := by
  have bit (n : Nat) : (a n == 1) ∈ test i n :=
    Part.mem_map (fun b => b == 1) (ha n).1
  have dom : (Nat.rfind (test i)).Dom := by
    apply Nat.rfind_dom'.mpr
    exact ⟨m, by simpa [hm] using bit m, fun {k} _ => (bit k).1⟩
  obtain ⟨n,hn⟩ := Part.dom_iff_mem.mp dom
  refine ⟨n,Part.mem_map (fun k => pairT k 0) hn,?_⟩
  exact eq_of_beq (Part.mem_unique (bit n) (Nat.rfind_spec hn))

private theorem witness_of_double_negation (ρ : Env) (A : Form) (d : Nat)
    (hd : realizes ρ d A.neg.neg) : ∃ r, realizes ρ r A := by
  by_contra h
  simp only [Form.neg, realizes] at hd
  obtain ⟨_,_,bad⟩ := hd 0 (fun r hr => False.elim (h ⟨r,hr⟩))
  exact bad

theorem uniformMP : ∃ e : Nat, ∀ ρ : Env, realizes ρ e MP := by
  -- Specialization returns a program even when the search itself diverges.
  have body : Partrec₂ (fun i (_ : Nat) => search i) :=
    search_partrec.comp Computable.fst
  obtain ⟨c,hc,ec⟩ := compileBody body
  obtain ⟨e,he⟩ := totalCode hc
  refine ⟨e,fun ρ => ?_⟩
  unfold MP
  rw [realizes]
  intro i a ha
  refine ⟨c i,by rw [he]; exact Part.mem_some _,?_⟩
  rw [realizes]
  intro d hd
  obtain ⟨r,hr⟩ := witness_of_double_negation _ _ d hd
  unfold N at hr
  rw [realizes] at hr
  obtain ⟨m,_,hm⟩ := hr
  rw [realizes] at hm
  obtain ⟨n,hn,hval⟩ := search_success i a ha m hm
  refine ⟨pairT n 0,by rw [ec]; exact hn,?_⟩
  unfold N
  rw [realizes]
  exact ⟨n,(Pair.projections n 0).1,by rw [realizes]; exact hval⟩

end PC2D1.FND04.D01_06
