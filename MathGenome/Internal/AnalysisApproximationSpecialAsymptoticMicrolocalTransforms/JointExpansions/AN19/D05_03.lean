import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.D05_03
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.FilteredResolution
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.RelativePoincare

noncomputable section
universe u
namespace JointExpansions.AN19
open Filtered OperatorSpec Relative

private theorem finiteTerms {D : Type u} [Ring D] (B : Order D) (s : Ops D) :
    (∀ n, Module.Finite D ((chain B s).pos n).M) ∧
    (∀ n, s.length ≤ n → Subsingleton ((chain B s).pos n).M) := by
  induction s using List.reverseRecOn with
  | nil =>
    constructor
    · intro n
      exact inferInstanceAs (Module.Finite D (Fin 0 → D))
    · intro n _
      exact inferInstanceAs (Subsingleton (Fin 0 → D))
  | append_singleton s p ih =>
    rw [show chain B (s ++ [p]) = extend (chain B s) p by simp [chain]]
    let C := chain B s
    constructor
    · haveI : ∀ n, Module.Finite D (C.pos n).M := ih.1
      rintro (_ | n)
      · exact inferInstanceAs (Module.Finite D ((C.pos 0).M × D))
      · exact inferInstanceAs (Module.Finite D ((C.pos (n+1)).M × (C.pos n).M))
    · intro n hn
      simp only [List.length_append, List.length_singleton] at hn
      cases n with
      | zero => omega
      | succ n =>
        haveI : Subsingleton (C.pos n).M := ih.2 n (by omega)
        haveI : Subsingleton (C.pos (n+1)).M := ih.2 (n+1) (by omega)
        exact inferInstanceAs (Subsingleton ((C.pos (n+1)).M × (C.pos n).M))

theorem filteredKoszulResolution : SpencerSpec.koszulType.{u} := by
  refine ⟨Symbols.gradedSymbols, ?_⟩
  intro X A O x
  obtain ⟨B, hB, solve⟩ := filteredResolution O x
  refine ⟨B, hB, ?_⟩
  intro U h s hp hc t hr
  have res : resolution B t := by
    apply solve t _ _ hr
    · intro a ha
      obtain ⟨p,hp',rfl⟩ := List.mem_map.mp ha
      exact (hB _ _).mpr ⟨U,h,p.2,hp p hp',rfl⟩
    · intro a ha b hb
      obtain ⟨p,hp',rfl⟩ := List.mem_map.mp ha
      obtain ⟨q,hq',rfl⟩ := List.mem_map.mp hb
      exact (hc p hp' q hq').map (atPoint O x h)
  exact ⟨res, (leftIdeal t).mkQ_surjective,
    (Submodule.ker_mkQ _).trans res.2.2.2.2.1.symm, finiteTerms B t⟩

theorem holomorphicPoincare : SpencerSpec.poincareType := by
  intro p m P hP r U
  obtain ⟨hu,hr⟩ := productPolydisc hP r
  obtain ⟨complex,positive,degreeZero⟩ := relativePoincare hu hr
  refine ⟨@complex, ?_, fun a ha => (degreeZero a ha).2⟩
  intro k a ha hc
  exact ⟨H a, (positive a ha).1, (positive a ha).2.2 hc⟩

end JointExpansions.AN19
