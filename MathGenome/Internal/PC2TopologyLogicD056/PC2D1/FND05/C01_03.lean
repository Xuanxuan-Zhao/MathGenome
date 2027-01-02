import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C01_03
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C01_02
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND05.C01_03
open Register BoundedRun FND04.PairData
open private universal two roundtrip from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RegisterToExpr

theorem bounded : Spec.bounded := ⟨schemes, correct, stable⟩

theorem least : Spec.least := by
  intro e x s
  have test (i : ℕ) : 1 - H e x i = 0 ↔ haltsAt (decodeProgram e) (initial x) i := by
    rw [(correct e x i).1, haltsAt]
    split <;> simp_all
  refine Nat.mem_rfind.trans ?_
  simp [Part.mem_some_iff, test]

theorem normal : Spec.normal := by
  classical
  intro e x
  by_cases h : ∃ s, haltsAt (decodeProgram e) (initial x) s
  · have ht : tau e x = Part.some (Nat.find h) :=
      Part.eq_some_iff.mpr ((least e x _).mpr ⟨Nat.find_spec h, fun _ => Nat.find_min h⟩)
    rw [ht, Part.map_some, (correct e x _).2, ite_eq_left (show (run _ _ _).tag = .halted from Nat.find_spec h)]
    exact Part.eq_some_iff.mpr ⟨h, rfl⟩
  · have ht : tau e x = Part.none :=
      Part.eq_none_iff.mpr fun s hs => h ⟨s, ((least e x s).mp hs).1⟩
    rw [ht, Part.map_none]
    exact Part.eq_none_iff'.mpr h

theorem divergence : Spec.divergence := by
  intro e x
  constructor
  · intro hall
    have hn : tau e x = Part.none := by
      apply Part.eq_none_iff.mpr
      intro s hs
      have h := hall s
      rw [(correct e x s).1, ite_eq_left (show (run _ _ _).tag = .halted from ((least e x s).mp hs).1)] at h
      contradiction
    exact ⟨hn, by rw [normal, hn, Part.map_none]⟩
  · intro h s
    have hn : ¬ haltsAt (decodeProgram e) (initial x) s :=
      fun hs => Part.eq_none_iff'.mp h.2 ⟨s, hs⟩
    unfold haltsAt at hn
    rw [(correct e x s).1, ite_eq_right hn]

theorem universalIndex : Spec.universalIndex := by
  obtain ⟨f,hf⟩ := universal
  obtain ⟨compile,_,_,ht,_⟩ := C01_02.forward
  refine ⟨compile f.code, fun e x => ?_⟩
  have h := ht f (two e x)
  rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero, hf] at h
  exact h

theorem exampleRuns : Spec.exampleRuns := by
  intro tag
  let e := encodeProgram exampleProgram tag
  have de : decodeProgram e = exampleProgram := roundtrip _ _
  have z (s : ℕ) : run (decodeProgram e) (initial 0) s = initial 0 := by
    induction s with
    | zero => rfl
    | succ s ih =>
      rw [run, ih, de]
      simp [step, exampleProgram, initial, start]
  have one : run (decodeProgram e) (initial 1) 1 = start 1 0 := by
    rw [de]
    simp [run, step, exampleProgram, initial, start]
    ext i
    by_cases h : i = 0 <;> simp [Finsupp.update_apply, h]
  have twoSteps : run (decodeProgram e) (initial 1) 2 = ⟨1, 0, .halted⟩ := by
    rw [run, one, de]
    rfl
  have zeroBit (s : ℕ) : H e 0 s = 0 := by
    rw [(correct e 0 s).1, z]
    rfl
  have bit : H e 1 2 = 1 := by rw [(correct e 1 2).1, twoSteps]; rfl
  have val : V e 1 2 = 0 := by rw [(correct e 1 2).2, twoSteps]; rfl
  have ht : tau e 1 = Part.some 2 := by
    apply Part.eq_some_iff.mpr
    rw [least]
    unfold haltsAt
    refine ⟨by rw [twoSteps], ?_⟩
    intro i hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · exact Tag.noConfusion
    · rw [one]
      exact Tag.noConfusion
  refine ⟨z, one, ((divergence e 0).mp zeroBit).2, ht, ?_, ?_⟩
  · change phi e 1 = _
    rw [normal, ht, Part.map_some, val]
  · intro s hs
    obtain ⟨hb,hv⟩ := stable e 1 2 s hs bit
    refine ⟨?_, hv.trans val, zeroBit s, hb⟩
    change V e 0 s = _
    rw [(correct e 0 s).2, z]
    rfl

end PC2D1.FND05.C01_03
