import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C02_02
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C02_01
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C01_06
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C01_03
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.Oracle

namespace PC2D1.FND05.C02_02
open Enumeration FND04 PairData
noncomputable section

open Oracle in
private theorem shift (a : Answers) (z : State) (s : ℕ) :
    run negateProgram a z (s+1) = run negateProgram a (step negateProgram a z) s := by
  induction s with
  | zero => rfl
  | succ s ih => exact congrArg (step negateProgram a) ih

open Oracle in
private theorem clearLoop (a : Answers) (b : Bool) (l : Log) (n : ℕ)
    (r : Register.Registers) (hr : r 0 = n) :
    let z := run negateProgram a ⟨Register.start (if b then 1 else 2) r, l⟩
      (n + (if b then 2 else 3))
    z.cfg.tag = .halted ∧ z.log = l ∧ z.cfg.regs 0 = (!b).toNat := by
  induction n generalizing r with
  | zero =>
    cases b <;> simp [run, step, negateProgram, eraseQueries, Register.step,
      Register.start, hr, Finsupp.update_apply]
  | succ n ih =>
    rw [Nat.succ_add, shift]
    have next : step negateProgram a ⟨Register.start (if b then 1 else 2) r, l⟩ =
        ⟨Register.start (if b then 1 else 2) (r.update 0 n), l⟩ := by
      cases b <;> simp [step, negateProgram, eraseQueries, Register.step, Register.start, hr]
    rw [next]
    exact ih _ (by simp)

theorem singleQuery (A : Set ℕ) : SingleQueryComplement A := by
  classical
  intro x
  let b := Oracle.bit A x
  refine ⟨(x + (if b then 2 else 3)) + 1, ?_⟩
  have first : Oracle.step negateProgram (Oracle.full A) (Oracle.initial x) =
      ⟨Register.start (if b then 1 else 2) (Finsupp.single 0 x), [(x,b)]⟩ := by
    simp [Oracle.step, Oracle.full, Oracle.initial, Register.initial, Register.start,
      negateProgram, b]
  have neg : Oracle.characteristic Aᶜ x = (!b).toNat := by
    by_cases h : x ∈ A <;> simp [Oracle.characteristic, Oracle.bit, b, h]
  rw [shift, first, neg]
  exact clearLoop _ b _ x _ (by simp)

theorem ceK : CE K :=
  ((C02_01.presentations K).1).mpr
    ⟨_, C01_06.universal.comp .id .id, fun _ => Iff.rfl⟩

theorem ceZero : CE K₀ :=
  ((C02_01.presentations K₀).1).mpr
    ⟨_, C01_06.universal.comp .id (.const 0), fun _ => Iff.rfl⟩

theorem memH (u : ℕ) : u ∈ H ↔ (Register.phi (fstT u) (sndT u)).Dom := by
  constructor
  · rintro ⟨e,x,rfl,h⟩
    rwa [(Pair.projections e x).1, (Pair.projections e x).2]
  · exact fun h => ⟨_,_,(Pair.reconstruction u).1,h⟩

theorem ceH : CE H :=
  ((C02_01.presentations H).1).mpr
    ⟨_, C01_06.universal.comp Pair.fstT_pr.to_comp Pair.sndT_pr.to_comp,
      fun u => (memH u).symm⟩

theorem paddedReduction (a : ℕ) :
    ∃ p : ℕ → ℕ, Computable p ∧ Function.Injective p ∧
      ∀ x y, Register.phi (p x) y = Register.phi a x := by
  obtain ⟨d,hd⟩ := C01_06.acceptable.1 _
    (C01_06.universal.comp (.const a) Pair.fstT_pr.to_comp)
  obtain ⟨s,_,cs,_,hs⟩ := C01_06.specialization
  obtain ⟨_,cp,inj,hp⟩ := C01_06.paddingProperties
  refine ⟨fun x => C01_06.padding (s d x) x, cp.comp (cs.comp (.const d) .id) .id, ?_, ?_⟩
  · intro x y h
    exact congrArg Prod.snd (inj (a₁ := (s d x,x)) (a₂ := (s d y,y)) h)
  · intro x y
    rw [hp,hs,hd]
    simp only [(Pair.projections x y).1]

theorem completeBoth : OneOneComplete K ∧ OneOneComplete K₀ := by
  refine ⟨⟨ceK,?_⟩,⟨ceZero,?_⟩⟩
  all_goals
    rintro _ ⟨a,rfl⟩
    obtain ⟨p,cp,inj,hp⟩ := paddedReduction a
    refine ⟨p,⟨cp,fun x => ?_⟩,inj⟩
    simp only [W, K, K₀, Set.mem_ofPred_eq, hp]

theorem completeH : OneOneComplete H := by
  refine ⟨ceH,?_⟩
  rintro _ ⟨a,rfl⟩
  refine ⟨pairT a, ⟨Pair.pairT_pr.to_comp.comp (.const a) .id,fun x => ?_⟩,
    Function.LeftInverse.injective (g := sndT) (fun x => (Pair.projections a x).2)⟩
  rw [memH,(Pair.projections a x).1,(Pair.projections a x).2]
  rfl

theorem notCEComplK : ¬ CE Kᶜ := by
  rintro ⟨b,hb⟩
  have h : b ∈ K ↔ b ∉ K := calc
    b ∈ K ↔ b ∈ W b := Iff.rfl
    _ ↔ b ∉ K := by rw [hb]; rfl
  exact iff_not_self h

theorem claimsOfComplete {A : Set ℕ} (h : OneOneComplete A) : Claims A := by
  have pre := C02_01.operations.2.1
  have bad : ¬ CE Aᶜ := by
    intro hc
    obtain ⟨f,⟨cf,hf⟩,_⟩ := h.2 K ceK
    have eq : Kᶜ = f ⁻¹' Aᶜ := Set.ext fun x => not_congr (hf x)
    exact notCEComplK (eq.symm ▸ pre f cf _ hc)
  refine ⟨h, fun d => bad ((C02_01.decisions.2.2 A).mp d).2, singleQuery A, ?_⟩
  rintro ⟨f,cf,hf⟩
  have eq : Aᶜ = f ⁻¹' A := Set.ext hf
  exact bad (eq.symm ▸ pre f cf _ h.1)

theorem diagonal : Spec.diagonal := claimsOfComplete completeBoth.1
theorem zeroInput : Spec.zeroInput := claimsOfComplete completeBoth.2
theorem paired : Spec.paired := claimsOfComplete completeH

end
end PC2D1.FND05.C02_02
