import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.OmegaComputable
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.OmegaIdeal
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C02_06
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.D03_03

namespace PC2D1.FND05.OmegaComputable
open FND04 TwoSort RM RMTrees Enumeration OmegaIdeal Oracle RMOracleBounded
open RMSeparation Function
local instance : (Arithmetic.lang []).Structure Nat := Arithmetic.standard
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

private theorem ceEmpty (A : Set ℕ) : CE A ↔ enumerable A ∅ := by
  rw [(RelativeEnumeration.presentations A ∅).1]
  constructor
  · rintro ⟨e,rfl⟩
    obtain ⟨k,_,h⟩ := OraclePrograms.ordinary
    refine ⟨k e,Set.ext fun i => ?_⟩
    change (eval (k e) (full ∅) i).Dom ↔ (Register.phi e i).Dom
    rw [(h e).2]
  · rintro ⟨e,rfl⟩
    obtain ⟨k,hk,h⟩ := RelativeEnumeration.diagonal.2.1
    apply (EnumConversions.ceBridgeProof _).mpr
    have p := (C01_06.universal.comp (hk.comp (.const e) .id) (.const 0)).dom_re
    simp only [h] at p
    exact p

theorem memREC (A : Set ℕ) : A ∈ REC ↔ turingLE A ∅ := by
  change DecidableSet A ↔ _
  rw [C02_01.decisions.2.2 A, ceEmpty, ceEmpty, RelativeEnumeration.decisions.2.2]

theorem ideal : Expected.ideal := by
  refine ⟨⟨∅,(memREC _).mpr (turingLE.refl _)⟩,?_,?_⟩
  · exact fun X hx Y hy => (memREC Y).mpr (hy.trans ((memREC X).mp hx))
  · exact fun X hx Y hy => (memREC _).mpr (joinLE ((memREC X).mp hx) ((memREC Y).mp hy))


open RMRecords (v fresh)

private theorem test [Nonempty REC] (ρ : ℕ → ℕ) (j : ℕ) (hz : j ≠ 0) (hj : j ≠ 1) (e : ℕ)
    (he : ∀ X i, Oracle.phi (ρ j) X i = Register.phi e i) :
    ∃ p, Defines ρ p (W e) := by
  let a := Formula.ex 0 (.conj (.equal (v 0) (v j)) (halts 0))
  obtain ⟨p,hp,d⟩ := RMGraphs.normal a
    (.ex 0 (.both (.basic (.equal ..)) (.ex 2 (transcripts 0).1)))
  refine ⟨p,hp,?_⟩
  intro η i
  have g := RMLogic.sound REC (idealModel ideal) d (update ρ 1 i) η
  rw [Formula.iff,Std.conj,Formula.Realize,Formula.Realize] at g
  refine (Iff.intro g.2 g.1).trans ?_
  have hh (r) := (standard REC r η 0).2.1
  change _ ↔ (Register.phi e i).Dom
  simp [a,Std.ex,Std.conj,Std.eq,hh,hz,hj,he]

private theorem tests [Nonempty REC] : ∃ ρ p q, Defines ρ p A₀ ∧ Defines ρ q A₁ := by
  obtain ⟨⟨e,ee⟩,⟨f,ef⟩,_⟩ := C02_06.diagonal
  obtain ⟨k,_,hk⟩ := OraclePrograms.ordinary
  let ρ := fun j : ℕ => if j = 3 then k e else k f
  obtain ⟨p,hp⟩ := test ρ 3 (by decide) (by decide) e (fun X i => (hk e).2 (full X) i)
  obtain ⟨q,hq⟩ := test ρ 4 (by decide) (by decide) f (fun X i => (hk f).2 (full X) i)
  rw [ee] at hp
  rw [ef] at hq
  exact ⟨ρ,p,q,hp,hq⟩

theorem gap : Expected.gap := by
  intro inst
  refine ⟨idealModel ideal,?_⟩
  intro h
  obtain ⟨ρ,p,q,hp,hq⟩ := tests
  let u := fresh (p.fs ∪ q.fs)
  have hu : u ∉ p.fs ∪ q.fs := fun e => lt_irrefl _ (RMGraphs.freshGt _ _ e)
  simp only [Finset.mem_union,not_or] at hu
  have d := D03_03.equivalence.1 (separationInstance 1 u p q)
    ⟨1,u,p,q,hp.1,hq.1,hu.1,hu.2,rfl⟩
  let η : ℕ → REC := fun _ => Classical.choice inst
  have g := RMLogic.sound REC h (RMLogic.specializeClosure d) ρ η
  rw [Formula.Realize] at g
  have dis : (disjointTests 1 p q).Realize REC ρ η := by
    simp only [disjointTests,Formula.Realize,hp.2,hq.2]
    exact fun _ ha => Set.disjoint_left.mp C02_06.diagonal.2.2 ha
  have s := g dis
  simp only [Formula.exSet,Formula.Realize,not_forall,not_not] at s
  obtain ⟨C,hC⟩ := s
  simp only [separates,Formula.Realize,Std.conj,hp.2,hq.2,Std.rv,update_self] at hC
  exact C02_06.inseparable C.val
    ⟨fun i hi => (hC i).1 hi,Set.disjoint_left.mpr fun i hi h1 => (hC i).2 h1 hi⟩ C.property

private theorem rows (k : ℕ) : ∃ T ∈ REC, ∀ i < k, i ∈ T ↔ i ∈ A₀ := by
  classical
  have aux (n : ℕ) : ∃ b : ℕ → Bool, Primrec b ∧ ∀ i < n, b i = true ↔ i ∈ A₀ := by
    induction n with
    | zero => exact ⟨_,.const false,fun _ h => (Nat.not_lt_zero _ h).elim⟩
    | succ n ih =>
      obtain ⟨b,hb,h⟩ := ih
      refine ⟨fun i => if i = n then decide (n ∈ A₀) else b i,
        Primrec.ite (Primrec.eq.comp .id (.const n)) (.const _) hb,?_⟩
      intro i hi
      by_cases e : i = n
      · simp [e]
      · simpa [e] using h i (by omega)
  obtain ⟨b,hb,h⟩ := aux k
  exact ⟨{i | b i = true},(EnumConversions.decisionBridgeProof _).mpr
    (ComputablePred.computable_iff.mpr ⟨b,hb.to_comp,rfl⟩),h⟩

theorem tables : Expected.tables := by
  intro inst
  refine ⟨?_,rows,?_⟩
  · obtain ⟨ρ,p,q,hp,hq⟩ := tests
    obtain ⟨xs,a,ha,e⟩ := hp.1
    let n := fresh (insert 1 (xs.toFinset ∪ a.fv))
    have hn : RMTables.Fresh n 1 xs a := by
      refine ⟨RMGraphs.freshGt _ _ (by simp),fun i hi => RMGraphs.freshGt _ _ (by simp [hi]),
        fun i hi => RMGraphs.freshGt _ _ (by simp [hi])⟩
    exact ⟨ρ,p,q,hp,hq,n,xs,a,e,ha,hn,
      RMLogic.sound REC (idealModel ideal) (RMTables.tables n 1 xs a hn ha)⟩
  · rintro ⟨S,hS,h⟩
    obtain ⟨b,hb,d⟩ := (show DecidableSet S from hS)
    apply C02_06.inseparable A₀ ⟨Set.Subset.rfl,C02_06.diagonal.2.2⟩
    refine ⟨_,hb.comp (pair_pr.comp Primrec.succ Primrec.id).to_comp,?_⟩
    intro i
    have hi := h (i+1) i (Nat.lt_succ_self i)
    exact ⟨fun a => (d _).1 (hi.mpr a),fun a => (d _).2 (mt hi.mp a)⟩

end PC2D1.FND05.OmegaComputable
