import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C02_06
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C02_01
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND05.C02_06
open Enumeration Register FND04 PairData EnumConversions
open private selectIndex from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C02_01

private theorem diagonalCE (i : ℕ) : CE {e | i ∈ phi e e} := by
  let f := fun e => phi e e
  have hf : Partrec f := C01_06.universal.comp .id .id
  have hg := (C02_01.graphs.2.2 f).mp hf
  have hc : Computable (fun e => pairT e i) := Pair.pairT_pr.to_comp.comp .id (.const i)
  have eq : {e | i ∈ phi e e} = (fun e => pairT e i) ⁻¹' C02_01.graph f :=
    Set.ext fun e => (C02_01.memGraph f e i).symm
  rw [eq]
  exact C02_01.operations.2.1 _ hc _ hg

theorem diagonal : Spec.diagonal := by
  refine ⟨diagonalCE 0, diagonalCE 1, Set.disjoint_left.mpr ?_⟩
  intro e h₀ h₁
  exact Nat.zero_ne_one (Part.mem_unique (show 0 ∈ phi e e from h₀) h₁)

-- The program tests its input. Only its behavior on the diagonal is needed.
theorem escape : Spec.escape := by
  let test := fun (proj : ℕ → ℕ) (q : (ℕ × ℕ) × ℕ) =>
    BoundedRun.H (proj q.1.1) q.1.2 q.2
  have prim (proj) (hp : Primrec proj) : Primrec (test proj) :=
    BoundedRun.H_pr.comp
      (.pair (hp.comp (.comp .fst .fst)) (.pair (.comp .snd .fst) .snd))
  have first := Primrec.eq.comp (prim fstT Pair.fstT_pr) (.const 1)
  -- A simultaneous success gives priority to the first index.
  obtain ⟨t, ht, run⟩ := selectIndex
    (Primrec.ite first (.const 1) (prim sndT Pair.sndT_pr))
    (Primrec.ite first (.const 1) (.const 0))
  refine ⟨fun u v => t (pairT u v), ht.comp Pair.pairT_pr.to_comp, ?_⟩
  intro u v hu hv hd h
  let d := t (pairT u v)
  have spec := run (pairT u v) d
  simp only [test, (Pair.projections u v).1, (Pair.projections u v).2] at spec
  have dom : (phi d d).Dom := by
    apply spec.1.mpr
    rcases h with h | h
    · obtain ⟨s, hs⟩ := (memW u d).mp h
      exact ⟨s, by simp [hs]⟩
    · obtain ⟨s, hs⟩ := (memW v d).mp h
      exact ⟨s, by simp [hs]⟩
  have out := Part.get_mem dom
  obtain ⟨s, hs, he⟩ := spec.2 _ out
  rw [← he] at out
  split at out
  · next hl => exact Set.disjoint_left.mp hd ((memW u d).mpr ⟨s, hl⟩) (hv out)
  · next hl =>
      rw [ite_eq_right hl] at hs
      exact Set.disjoint_left.mp hd (hu out) ((memW v d).mpr ⟨s, hs⟩)

theorem inseparable : Spec.inseparable := by
  intro C sep dec
  obtain ⟨⟨u, eu⟩, ⟨v, ev⟩⟩ := (C02_01.decisions.2.2 C).mp dec
  obtain ⟨p, _, hp⟩ := escape
  have h := hp u v
  rw [eu, ev] at h
  have sub : A₁ ⊆ Cᶜ := fun _ ha hc => Set.disjoint_left.mp sep.2 hc ha
  apply h sep.1 sub disjoint_compl_right
  exact Classical.em (p u v ∈ C)

end PC2D1.FND05.C02_06
