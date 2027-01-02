import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.ResidualCodes
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.PartialNames
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C05_05a
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND06.ResidualCodes
open FND05 Lightface SequenceTrees Oracle C05_01 C05_02 FastCodes PartialNames C05_05a
open private evenBit oddBit from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.TreeNormalForm
noncomputable section
universe u
set_option maxHeartbeats 900000
variable {z w : Base} {m r : ℕ}

private theorem transportSigma
    (read : ∀ m r, Reads z (fun _ : Args m r => oracle w))
    {P : Lightface.Relation m r} (hp : Sigma11 w P) : Sigma11 z P := by
  obtain ⟨Q,hq,e⟩ := hp
  refine ⟨Q,?_,e⟩
  clear e P
  induction hq with
  | @atom n R h =>
    obtain ⟨d,hd⟩ := h
    let E := ctx z n (r+1)
    have g : Reads z (fun a : Args n (r+1) => graph (real a.2)) := by
      apply ((C.last E).map Primrec.nat_double_succ).query.eq
      intro a
      simp [E,ctx,Env.more,inputOracle,characteristic,oddBit,real]
    have t := (C.const E d).simulate (Y := fun a => inputOracle w a.2) (C.input E) (joinRC (read n (r+1)) g)
      (fun a => hd a.1 a.2)
    obtain ⟨k,hk⟩ := t.program
    exact Arith.atom ⟨k,fun a x => hk (a,x)⟩
  | neg _ ih => exact Arith.neg ih
  | conj _ _ ih jh => exact Arith.conj ih jh
  | ex _ ih => exact Arith.ex ih

private theorem fixed (z : Base) (c : Baire) : hyp z (fun _ => 0) c ↔ Hyper z c := by
  have a (n t : ℕ) : Reads z (fun _ : Args n t => oracle (base z (fun _ => 0))) :=
    joinRead (E := ctx z n t) (y := fun _ _ => 0) (Z := fun _ => oracle z)
      (w := fun a => real a.2) (fun _ => rfl) (C.const _ 0)
  have b (n t : ℕ) : Reads (base z (fun _ => 0)) (fun _ : Args n t => oracle z) := by
    let E := ctx (base z (fun _ => 0)) n t
    apply (((C.last E).map Primrec.nat_double).map Primrec.nat_double).query.eq
    intro x
    simp [E,ctx,Env.more,inputOracle,characteristic,evenBit,base,oracle]
  exact ⟨fun h => ⟨transportSigma a h.1,transportSigma a h.2⟩,
    fun h => ⟨transportSigma b h.1,transportSigma b h.2⟩⟩

theorem escape : Expected.escape.{u} := by
  rintro Y t z ⟨M,rfl,H,d,hd⟩ h B hb Q hq ⟨y,hy⟩ sub L hl lb ql
  let _ := M
  have cl := closure_minimal ql hl.isClosed
  obtain ⟨c,hc,qc,cb⟩ := hull z _ h Q B hq hb
    (hl.of_isClosed_subset isClosed_closure cl) (cl.trans lb)
  exact (sub hy).2 ⟨c,hc,qc hy,cb⟩

variable {Y : Type u} [TopologicalSpace Y] {D : Presented.Data Y} {B : Set Y}

private theorem inside (h : Available z D) (hb : Presented.Delta11 z D B) :
    Pi11 (m := 0) (r := 3) z (fun _ x => K D (x 0) ⊆ B) := by
  obtain ⟨P,hp,p⟩ := membership z D h
  have bad := mapSigma (m := 0) (r := 4) ((sigmaImage h .canon Bᶜ).mp hb.2)
    (fun _ _ => Fin.elim0) (fun _ x _ => x 0) (C.const _ _)
    (combine (fun _ => parts z 0 4 0))
  have mem := arithSub (m := 0) (r := 4) hp (fun _ => Fin.elim0)
    (fun a => ![a.2 1,a.2 0]) (C.const _ _) (by
      apply combine
      intro i
      fin_cases i
      · exact parts z 0 4 1
      · exact parts z 0 4 0)
  apply FastCodes.sigmaEq (projection z _ (finite z _ _ bad (sigmaArith mem)).1)
  intro a x
  constructor
  · rintro ⟨q,⟨y,hy,hq⟩,t⟩ sub
    change Presented.canonical D y = q at hq
    subst q
    exact hy (sub ((p _ y).mpr t))
  · intro ns
    obtain ⟨y,hy,ny⟩ := Set.not_subset.mp ns
    exact ⟨_,⟨y,ny,rfl⟩,(p _ y).mp hy⟩

theorem analytic : Expected.analytic.{u} := by
  intro Y t z D h B hb
  obtain ⟨P,hp,p⟩ := membership z D h
  have mem := arithSub (m := 0) (r := 3) hp (fun _ => Fin.elim0)
    (fun a => ![a.2 0,a.2 1]) (C.const _ _) (by
      apply combine
      intro i
      fin_cases i
      · exact parts z 0 3 0
      · exact parts z 0 3 1)
  have test := restricted (m := 0) (r := 2) z 1 _ (piAnd (piAr mem) (inside h hb))
  have uncovered := mapSigma (m := 0) (r := 1) test
    (fun _ _ => Fin.elim0) (fun _ x => ![x 0,fun _ => 0]) (C.const _ _) (by
      apply combine
      intro i
      fin_cases i
      · exact parts z 0 1 0
      · exact C.const _ 0)
  obtain ⟨S,hs,s⟩ := hb.1
  refine ⟨_,(finite z _ _ hs uncovered).1,?_⟩
  intro y
  apply and_congr (s y)
  apply not_congr
  apply exists_congr
  intro c
  exact and_congr (fixed z c).symm (and_congr (p c y) Iff.rfl)
end
end PC2D1.FND06.ResidualCodes
