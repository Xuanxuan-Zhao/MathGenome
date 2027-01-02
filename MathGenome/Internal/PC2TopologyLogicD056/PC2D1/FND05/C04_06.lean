import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C04_06

open FirstOrder FirstOrder.Language
namespace PC2D1.FND05.C04_06
open Presentation C04_01

private theorem tupleMap {α : Type} [Primcodable α] {n : ℕ} {f : α → Fin n → ℕ}
    (h : ∀ i, Computable (fun a => f a i)) : Computable f := by
  apply (Primrec.vector_get'.to_comp.comp
    (Computable.vector_ofFn (f := fun i a => f a i) h)).of_eq
  intro a
  funext i
  simp

private theorem searchGraph (g : ℕ → ℕ) (p : ℕ × ℕ → Bool) (hp : Computable p)
    (spec : ∀ x y, p (x,y) = true ↔ y = g x) : Computable g := by
  apply (Partrec.rfind hp.partrec.to₂).of_eq_tot
  intro x
  apply Nat.mem_rfind.mpr
  constructor
  · simp [(spec x (g x)).mpr rfl]
  · intro m hm
    have hn : p (x,m) ≠ true := fun h => hm.ne ((spec x m).mp h)
    simp [Bool.eq_false_iff.mpr hn]

private theorem recover (e : ℕ ≃ ℕ) (S : (Fin 2 → ℕ) → Bool) (hS : Computable S)
    (h : ∀ x, S x = ((e (x 0)).succ == e (x 1))) : Computable (fun x => e x) := by
  let pair (a : ℕ × ℕ) (i : Fin 2) := if i = 0 then a.1 else a.2
  have hp : Computable pair := by
    apply tupleMap
    intro i
    by_cases hi : i = 0
    · simpa [pair, hi] using (Computable.fst : Computable (@Prod.fst ℕ ℕ))
    · simpa [pair, hi] using (Computable.snd : Computable (@Prod.snd ℕ ℕ))
  let step (x : ℕ) := e.symm (e x).succ
  have hs : Computable step := by
    apply searchGraph step _ (hS.comp hp)
    intro x y
    rw [h, beq_iff_eq, ← e.injective.eq_iff (a := y) (b := step x)]
    simp [pair, step, eq_comm]
  have inv : Computable (fun n => e.symm n) := by
    have hc : Computable₂ (fun (_ : ℕ) (p : ℕ × ℕ) => step p.2) :=
      (hs.comp (Computable.snd.comp Computable.snd)).to₂
    apply (Computable.nat_rec Computable.id (.const (e.symm 0)) hc).of_eq
    intro n
    induction n with
    | zero => rfl
    | succ n ih => exact (congrArg step ih).trans (by simp [step])
  apply searchGraph _ _ (Primrec.beq.to_comp.comp Computable.fst (inv.comp .snd))
  intro x y
  change (x == e.symm y) = true ↔ y = e x
  rw [beq_iff_eq, e.eq_symm_apply, eq_comm]

theorem transport : Expected.transport := by
  intro L D A hA
  constructor
  · intro cat n R hR B hB hc
    obtain ⟨f,hf⟩ := cat.2 B hB hc
    refine ⟨fun x => R (isoFn f ∘ x), hR.comp ?_, f, fun _ => rfl⟩
    apply tupleMap
    intro i
    exact hf.comp (Computable.fin_app.comp .id (.const i))
  · intro tr
    refine ⟨hA, ?_⟩
    intro B hB hc
    let R (x : Fin 2 → ℕ) := (x 0).succ == x 1
    have hr : Computable R := by
      have proj (i : Fin 2) : Primrec (fun x : Fin 2 → ℕ => x i) :=
        Primrec.fin_app.comp .id (.const i)
      exact (Primrec.beq.comp (Primrec.succ.comp (proj 0)) (proj 1)).to_comp
    obtain ⟨S,hS,f,h⟩ := tr 2 R hr B hB hc
    exact ⟨f, recover (@Language.Equiv.toEquiv L ℕ ℕ B A f) S hS h⟩

end PC2D1.FND05.C04_06
