import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.C01_05
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.Trace
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.EqualityAxioms
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.C01_02
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.C01_03

namespace PC2D1.FND04.C01_05
open FirstOrder FOL Sequents Trace EqualityAxioms Deductions
universe u v

theorem analyticK : Expected.analyticK.{u,v} := by
  intro L inst Γ Δ d
  exact Trace.lk d

theorem analyticJ : Expected.analyticJ.{u,v} := by
  intro L inst Γ C d
  exact Trace.lj d

private theorem impossibleK {L : Language.{u,v}} [DecidableEq (Pure L)]
    {Γ Δ : Finset (Pure L)} (p : LKFree Γ Δ)
    (g : Γ = ∅) (d : Δ = {.bot}) : False := by
  cases p <;> simp_all [closes]

private theorem impossibleJ {L : Language.{u,v}} [DecidableEq (Pure L)]
    {Γ : Finset (Pure L)} {C : Pure L} (p : LJFree Γ C)
    (g : Γ = ∅) (d : C = .bot) : False := by
  cases p <;> simp_all [closes]

theorem consistent : Expected.consistent.{u,v} := by
  intro L inst
  have hk : ¬ Nonempty (LK (L := L) true ∅ {.bot}) := by
    rintro ⟨p⟩
    obtain ⟨q, _⟩ := CutElim.eliminateK p
    exact impossibleK q rfl rfl
  have hj : ¬ Nonempty (LJ (L := L) true ∅ .bot) := by
    rintro ⟨p⟩
    obtain ⟨q, _⟩ := CutElim.eliminateJ p
    exact impossibleJ q rfl rfl
  refine ⟨hk, hj, ?_⟩
  intro k h
  cases k
  · apply hj
    apply (C01_02.lj _ _).mpr
    simpa using h
  · apply hk
    apply (C01_02.lk _ _ [.bot] (by simp)).mpr
    simpa [ReadSequent.disjunction] using h

theorem retain : Expected.retain.{u,v} := by
  intro L inst k Γ A h
  cases k
  · obtain ⟨p⟩ := (C01_02.lj Γ A).mpr h
    obtain ⟨q, _⟩ := CutElim.eliminateJ p
    exact ⟨q, Trace.lj q⟩
  · obtain ⟨p⟩ := (C01_02.lk Γ {A} [A] (by simp)).mpr h
    obtain ⟨q, _⟩ := CutElim.eliminateK p
    exact ⟨q, Trace.lk q⟩

theorem support {L : Language.{u,v}} [DecidableEq (Pure L)] {k : Bool}
    {S : Set (Pure L)} {A} (h : Derives k S A) : Supported k S A := by
  obtain ⟨G, hg, p⟩ := h
  refine ⟨(G.map Prod.snd).toFinset, ?_, ?_⟩
  · intro B hb
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hb)
    exact hg z hz
  · intro Γ sub
    apply retain
    exact ⟨G, fun z hz => sub (List.mem_toFinset.mpr (List.mem_map.mpr ⟨z,hz,rfl⟩)), p⟩

theorem theory : Expected.theory.{u,v} := by
  intro L inst k S T A h
  exact support (EqualityAxioms.theory h)

theorem equality : Expected.equality.{u,v} := by
  intro L inst k S T A h
  exact support (EqualityAxioms.translate (EqualityAxioms.theory h))

theorem extension : Expected.extension.{u,v} := by
  intro L inst k
  have h : Derives (L := L) (e := false) k {.bot} .bot :=
    ⟨[(0,.bot)], by simp, ⟨⟨.hyp 0, by simp [Typed, Distinct, Checks.hyp]⟩⟩⟩
  refine ⟨h, retain ?_⟩
  simpa using h

end PC2D1.FND04.C01_05
