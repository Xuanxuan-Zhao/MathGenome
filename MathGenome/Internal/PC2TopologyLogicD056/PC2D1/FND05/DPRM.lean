import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.DPRM
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C01_02
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C02_01
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.PolyCodes
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C02_11
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND05.DPRM
open Register Register.Macros Blocks Enumeration FND04 PairData PartialTree
open private unpack_pr from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.PartBridge
open private eval_subst from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.PolyCodes
noncomputable section

private theorem close_dom {p : Program} {s : Registers} {a : Part ℕ} {f : ℕ → Registers}
    (h : Real p s a f) :
    (∃ t, haltsAt (seq p [.halt]) (start 0 s) t) ↔ a.Dom := by
  rcases h with ⟨v,hv,n,tr⟩ | ⟨hn,hi⟩
  · refine iff_of_true ⟨n+1,?_⟩ hv.1
    have z : shift 0 = id := by funext i; cases i <;> simp [shift]
    have emb := embedding tr [] [.halt]
    simp [relocate,z] at emb
    have er : run (seq p [.halt]) (start 0 s) n = start p.length (f v) := sound emb
    rw [haltsAt,run,er]
    simp [seq,step,start,relocate,shift]
  · refine iff_of_false ?_ hn
    rintro ⟨n,h⟩
    obtain ⟨j,t,tr⟩ := leftInf [.halt] hi n
    unfold haltsAt at h
    rw [sound tr] at h
    cases h

theorem of_ce {n} {R : (Fin n → ℕ) → Prop} (h : CERelation R) :
    FiniteDioph {x | R x} := by
  obtain ⟨e,he⟩ := h
  obtain ⟨tr,_,ht,_⟩ := C01_02.reverse
  let g := tr n e
  let w := fun j => n+1+j
  let p := Blocks.compile g Fin.val n w
  let I := Finset.range n
  let i : ↥I → Fin n := fun r => ⟨r.val,Finset.mem_range.mp r.property⟩
  have d := C02_11.Impl.halting (seq p [.halt]) 0 I
  apply finiteDioph_iff.mpr
  refine Dioph.ext (Dioph.reindex_dioph (Fin n) i (finiteDioph_iff.mp d)) ?_
  intro x
  let s := C02_11.load I (x ∘ i)
  have read : (fun j : Fin n => s j.val) = x := by
    funext j
    simp [s,C02_11.load,I,i,j.isLt]
  have fit : Fits (Fin.val : Fin n → ℕ) n w (width g.code) := by
    unfold Fits w
    refine ⟨fun j => by omega,fun k _ => ⟨by omega,fun j => by omega⟩,
      fun j _ k _ _ => by omega⟩
  have hz (j : ℕ) (_ : j < width g.code) : s (w j) = 0 := by
    simp [s,C02_11.load,I,w,show ¬ n+1+j < n by omega]
  have b := close_dom (Blocks.good g Fin.val n w s fit hz)
  rw [read,show g.eval x = _ from ht n e x] at b
  refine b.trans ?_
  change tupleT (List.ofFn x) ∈ W e ↔ R x
  rw [he]
  constructor
  · rintro ⟨y,hy,ey⟩
    have eq := congrArg (unpackTuple n) ey
    rw [unpack_ofFn,unpack_ofFn] at eq
    exact eq ▸ hy
  · exact fun hx => ⟨x,hx,rfl⟩

private theorem ce_exists (P : ℕ × ℕ → Prop) (hp : PrimrecPred P) :
    CE {u | ∃ k, P (u,k)} := by
  classical
  let f := fun u : ℕ => Nat.rfind fun k => Part.some (decide (P (u,k)))
  refine (C02_01.presentations _).1.mpr ⟨f,?_,?_⟩
  · apply Partrec.rfind
    exact hp.decide.to_comp.partrec.to₂
  · intro u
    unfold f
    refine Iff.trans (Nat.rfind_dom (p := fun k => Part.some (decide (P (u,k))))) ?_
    simp [Part.mem_some_iff]

open PolyCodes

private theorem pr_zero {α : Type} (p : ZExpr α) {k : ℕ} (e : α ≃ Fin k)
    (v : ℕ × ℕ → α → ℕ) (hv : ∀ i, Primrec fun a => v a i) :
    PrimrecPred (fun a => p.eval (fun i => Int.ofNat (v a i)) = 0) := by
  let q := subst (fun i => ZExpr.var (e i)) p
  let x := fun a => v a ∘ e.symm
  let z := fun a => evalN (pack q) (List.ofFn (x a))
  have hz : Primrec z := prEvalN.comp (.const _) (Primrec.list_ofFn fun i => hv (e.symm i))
  have he (a) : val (z a) = p.eval (fun i => Int.ofNat (v a i)) := by
    unfold z
    rw [(evaluation q).2.1]
    unfold q
    rw [eval_subst]
    simp [ZExpr.eval,x]
  apply (Primrec.eq.comp (Primrec.fst.comp hz) (Primrec.snd.comp hz)).of_eq
  intro a
  rw [← he]
  simp [val,sub_eq_zero]

theorem to_ce {n} {R : (Fin n → ℕ) → Prop} (h : FiniteDioph {x | R x}) :
    CERelation R := by
  obtain ⟨m,p,hp⟩ := h
  let x := unpackTuple n
  let y := unpackTuple m
  let v := fun a : ℕ × ℕ => Sum.elim (x a.1) (y a.2)
  have hv : ∀ i, Primrec fun a => v a i := by
    rintro (i|j)
    · exact Primrec.fin_app.comp ((unpack_pr n).comp .fst) (.const i)
    · exact Primrec.fin_app.comp ((unpack_pr m).comp .snd) (.const j)
  let code := fun u => tupleT (List.ofFn (x u))
  have hc : Primrec code := Pair.primitive.2.2.2.2.2.1.comp
    (Primrec.list_ofFn fun i => Primrec.fin_app.comp (unpack_pr n) (.const i))
  have ce := ce_exists _ ((Primrec.eq.comp (hc.comp Primrec.fst) Primrec.fst).and
    (pr_zero p finSumFinEquiv v hv))
  suffices relationCode R = {u | ∃ k, code u = u ∧
      p.eval (fun i => Int.ofNat (v (u,k) i)) = 0} by
    unfold CERelation
    rwa [this]
  ext u
  constructor
  · rintro ⟨a,ha,rfl⟩
    obtain ⟨b,hb⟩ := (hp a).mp ha
    exact ⟨tupleT (List.ofFn b),by simp [code,x,unpack_ofFn],
      by simpa only [v,x,y,unpack_ofFn] using hb⟩
  · rintro ⟨k,hc',hz⟩
    exact ⟨x u,(hp _).mpr ⟨y k,hz⟩,hc'⟩

theorem iff_dioph : representation := fun _ => ⟨of_ce,to_ce⟩

end
end PC2D1.FND05.DPRM
