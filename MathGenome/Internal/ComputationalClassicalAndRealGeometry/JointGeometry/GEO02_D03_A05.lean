import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_A05_Tagged
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_A05
import Batteries.Tactic.OpenPrivate

namespace JointGeometry.Amplifier

open Specs.JointGeometry.Amplifier
open private length_add length_letter length_lift from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_A05_Tagged

open private step_append from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_A05_Compress

noncomputable section

theorem taggedAmplifier : TaggedAmplifier :=
  ⟨taggedSizeBounds, allTaggedEndpoints, taggedPassiveEndpoints⟩

private theorem final_rule_side_lengths (r : ℕ) (p : Word (FinalAlphabet (r + 1)) ×
    Word (FinalAlphabet (r + 1))) (hp : p ∈ finalRules r) :
    Word.length p.1 ≤ 5 ∧ Word.length p.2 ≤ 5 := by
  change p ∈ liftRules (finalLower r) (taggedRules r) ++ finalTopRules r at hp
  rcases List.mem_append.mp hp with hlower | htop
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hlower
    simpa only [length_lift] using (taggedSizeBounds r).2.2 q hq
  · change p ∈ linkRules _ _ _ ++ [_] at htop
    rcases List.mem_append.mp htop with hlink | htrade
    · simp only [Specs.JointGeometry.Amplifier.linkRules, List.mem_cons,
        List.not_mem_nil, or_false] at hlink
      rcases hlink with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [length_add, length_letter]
    · obtain rfl := List.mem_singleton.mp htrade
      simp [length_add, length_letter]

/-- The two compressed rule lists differ by the placement of the shortcut rules. -/
private theorem final_compressed_path (r : ℕ) {u v : Word (FinalAlphabet (r + 1))}
    {vertices : List (Word (FinalAlphabet (r + 1)))} :
    Word.Path (finalCompressedRules r) u v vertices ↔
      Word.Path (Specs.JointGeometry.Amplifier.Passages.finalCompressedRules r) u v vertices := by
  have hmacro : liftRules (finalLower r) (shortcutRules r) =
      Specs.JointGeometry.Amplifier.Passages.macroRules (exponent r)
        (fun a => finalLower r (taggedTop r a)) := by
    simp [Specs.JointGeometry.Amplifier.liftRules, shortcutRules,
      Specs.JointGeometry.Amplifier.Passages.macroRules, endpoint,
      Finsupp.embDomain_add, Finsupp.embDomain_single]
    exact ⟨rfl, rfl⟩
  have hstep (x y : Word (FinalAlphabet (r + 1))) :
      Word.Step (finalCompressedRules r) x y ↔
        Word.Step (Specs.JointGeometry.Amplifier.Passages.finalCompressedRules r) x y := by
    unfold finalCompressedRules Specs.JointGeometry.Amplifier.Passages.finalCompressedRules
    change Word.Step (liftRules (finalLower r) (shortcutRules r) ++ finalTopRules r) x y ↔ _
    rw [hmacro, step_append, step_append, or_comm]
  constructor
  · rintro ⟨hhead, hlast, hchain⟩
    exact ⟨hhead, hlast, hchain.imp (fun x y h => (hstep x y).mp h)⟩
  · rintro ⟨hhead, hlast, hchain⟩
    exact ⟨hhead, hlast, hchain.imp (fun x y h => (hstep x y).mpr h)⟩

theorem finalAmplifier : FinalAmplifier := by
  intro r
  dsimp only
  refine ⟨finalAlphabet_card _, finalRules_length _, final_rule_side_lengths r, ?_, ?_, ?_⟩
  · intro h
    have he := congrArg (fun w : Word (FinalAlphabet (r + 1)) => w (finalS (r + 1))) h
    simp [Specs.JointGeometry.Amplifier.finalS, Specs.JointGeometry.Amplifier.finalF] at he
  · obtain ⟨kept, hkept⟩ := (Passages.finalWordPassages r).1
    obtain ⟨vertices, hfull, _⟩ := (finalCompression_base (allTaggedEndpoints r)).2 _ _ _
      ((final_compressed_path r).mpr hkept)
    exact ⟨vertices, hfull⟩
  · intro vertices hfull
    have hstate : HasUpper (finalStates (r + 1)) (letter (finalF (r + 1))) :=
      ⟨1, by simp [finalStates, Specs.JointGeometry.Amplifier.finalF]⟩
    have hstart : Word.Path (finalRules r)
        (letter (finalStates (r + 1) 0) + 0) (letter (finalF (r + 1))) vertices := by
      change Word.Path (finalRules r)
        (letter (finalS (r + 1)) + 0) (letter (finalF (r + 1))) vertices
      simpa only [add_zero] using hfull
    obtain ⟨kept, hkept, hsub, _, _⟩ := (finalCompression_base (allTaggedEndpoints r)).1
      0 0 (letter (finalF (r + 1))) vertices (fun _ h => (h rfl).elim) hstate hstart
    have hkept' : Word.Path (finalCompressedRules r)
        (letter (finalS (r + 1))) (letter (finalF (r + 1))) kept := by
      change Word.Path (finalCompressedRules r)
        (letter (finalS (r + 1)) + 0) (letter (finalF (r + 1))) kept at hkept
      simpa only [add_zero] using hkept
    have hentry := (Passages.finalWordPassages r).2 kept ((final_compressed_path r).mp hkept')
    refine ⟨_, hsub.subset hentry, ?_⟩
    simp only [length_add, length_letter]
    omega

end

end JointGeometry.Amplifier
