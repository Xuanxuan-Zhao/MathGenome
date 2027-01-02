import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Undecidable
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.Diagonal
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.ProofCheck
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND04.Undecidable
open Arithmetic HilbertSyntax SyntaxCodes Function Diagonal C03_02
open private Sat instSat conjSat evalEmbed reductModels numRed freeEmbed numClosed from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.Diagonal
open private N en injN laws from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.QFinite
open private substAt from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.LeastGraph

variable {P : List ℕ} {T : Theory (lang P)}

private theorem absurdProof (hc : ¬ Derives T Formula.falsum)
    (h : ∀ (M : Type) [(lang P).Structure M] [Nonempty M], Hilbert.Models T M →
      ∀ _ : ℕ → M, False) : False := by
  apply hc
  apply (Hilbert.complete T ⟨Formula.falsum, by
    simp [Formula.falsum,Formula.fv,Formula.toFOL,FOL.Formula.neg,FOL.Formula.fv]⟩).mpr
  exact fun M _ _ H ρ => (h M H ρ).elim

private def denial (P : List ℕ) (g : Fm []) : Fm P :=
  ((embed P g).inst 0 (numeral 1)).neg

private theorem support {g : Fm []} (hg : ∀ i ∈ g.fv, i ≤ 1) :
    ∀ i ∈ (denial P g).fv, i = 1 := by
  intro i hi
  simp only [denial, Formula.fv, Formula.toFOL, FOL.Formula.neg, FOL.Formula.fv, Finset.union_empty] at hi
  unfold Formula.inst at hi
  rw [Hilbert.toSub,FOL.SubProof.free] at hi
  obtain ⟨x,hx,h⟩ := hi
  have h' := hg x (freeEmbed (P := P) g ▸ (show x ∈ (embed P g).fv from hx))
  rcases (show x = 0 ∨ x = 1 by omega) with rfl|rfl
  · simp [FOL.single,numClosed] at h
  · simpa [FOL.single] using h

private theorem meaning {M : Type} [(lang P).Structure M] [Nonempty M]
    (H : Hilbert.Models (Q P) M) (ρ : ℕ → M) {g : Fm []}
    {r : (Fin 1 → ℕ) → ℕ → Prop} (hg : Represents 1 r g)
    (n c : ℕ) (hr : r (args 1 (fun _ => n)) c) :
    Sat ρ ((denial P g).inst 1 (numeral n)) ↔ ¬ 1 = c := by
  let _ := reduct P M
  let a := fun _ : ℕ => n
  let η := update ρ 1 ((numeral (P := P) n).realize ρ)
  let p := g.subst (update (numeral ∘ a) 0 (.var 0))
  let q : Fm [] := .equal (.var 0) (numeral c)
  have H' := reductModels H
  have h := Hilbert.sound (hg.2.2.2 a c hr) M H' ρ
  change ∀ z, Sat (update ρ 0 z) ((p.imp q).conj (q.imp p)) at h
  obtain ⟨h₁,h₂⟩ := (conjSat _ _ _).mp (h (N M 1))
  have e : Sat (update ρ 0 (N M 1)) p ↔ Sat (update ρ 0 (N M 1)) q := ⟨h₁,h₂⟩
  rw [instSat]
  change (¬ Sat η ((embed P g).inst 0 (numeral 1))) ↔ _
  apply not_congr
  rw [instSat,evalEmbed,← numRed (P := P),en]
  refine Iff.trans ?_ (e.trans ?_)
  · have hs := substAt g (update ρ 0 (N M 1)) a 0
    rw [update_self] at hs
    refine Iff.trans ?_ hs.symm
    apply FOL.SubProof.dep
    intro i hi
    have := hg.2.1 i hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · simp
    · simp [η,a,← numRed (P := P),en]
  · change (update ρ 0 (N M 1) 0 = (numeral (P := []) c).realize _) ↔ _
    rw [update_self,en]
    exact (injN (laws H')).eq_iff

private theorem impossible (he : ∀ s ∈ Q P, Proves T s) (hc : ¬ Derives T Formula.falsum)
    (R : ℕ → ℕ → ℕ → Prop)
    (hp : PrimrecPred fun v : List.Vector ℕ 3 => R (v.get 0) (v.get 1) (v.get 2))
    (hu : ∀ n y z k l, R n y k → R n z l → y = z)
    (ht : ∀ s : Sentence (lang P), ∃ c k, R (form s.val) c k ∧ (Proves T s ↔ 1 = c)) :
    False := by
  classical
  obtain ⟨s,hs⟩ := (PRScheme.equivalence (n := 3)
    (fun v => if R (v 0) (v 1) (v 2) then 1 else 0)).mpr
      (Primrec.ite hp (.const 1) (.const 0))
  have eq (x : Fin 1 → ℕ) (y : ℕ) :
      search (n := 1) (k := 1) s x y ↔ ∃ k, R (x 0) y k := by
    unfold search
    rw [hs]
    constructor
    · rintro ⟨w,h⟩
      have hh : (if R (x 0) y (w 0) then 1 else 0) = 1 := h
      exact ⟨w 0, by simpa using hh⟩
    · rintro ⟨k,h⟩
      exact ⟨fun _ => k, ite_eq_left h⟩
  obtain ⟨g,hg⟩ := C03_02.certificates 1 1 s (by
    intro x y z hy hz
    obtain ⟨k,hk⟩ := (eq x y).mp hy
    obtain ⟨l,hl⟩ := (eq x z).mp hz
    exact hu _ _ _ _ _ hk hl)
  obtain ⟨L,hL⟩ := fixedPoint P 1 (denial P g) (support hg.2.1)
  obtain ⟨c,k,hk,ec⟩ := ht L
  have claim (M : Type) [(lang P).Structure M] [Nonempty M]
      (H : Hilbert.Models T M) (ρ : ℕ → M) : Sat ρ L.val ↔ ¬ 1 = c := by
    have Hq : Hilbert.Models (Q P) M := fun a ha => Hilbert.sound (he a ha) M H
    obtain ⟨u,v⟩ := (conjSat _ _ _).mp (Hilbert.sound hL M Hq ρ)
    exact Iff.trans ⟨u,v⟩ (meaning Hq ρ hg (form L.val) c ((eq _ _).mpr ⟨k,hk⟩))
  by_cases h : 1 = c
  · exact absurdProof hc fun M _ _ H ρ =>
      (claim M H ρ).mp (Hilbert.sound (ec.mpr h) M H ρ) h
  · exact h (ec.mp ((Hilbert.complete T L).mpr fun M _ _ H ρ => (claim M H ρ).mpr h))

private theorem getPR (i : Fin 3) : Primrec (fun v : List.Vector ℕ 3 => v.get i) :=
  Primrec.vector_get.comp .id (.const i)

open Nat.Partrec.Code in
theorem essential : Expected.essential := by
  classical
  intro P T he hc hd
  let D := fun n => ∃ a : Fm P, form a = n ∧ Derives T a
  let f : ℕ → ℕ := fun n => if D n then 1 else 0
  have hf : Computable f := ComputablePred.ite (.const 1) (.const 0) hd
  obtain ⟨b,hb⟩ := exists_code.mp (Partrec.nat_iff.mp hf)
  have eq (n y : ℕ) : (∃ k, evaln k b n = some y) ↔ y = f n := by
    change (∃ k, y ∈ evaln k b n) ↔ _
    rw [← evaln_complete,hb]
    exact Part.mem_some_iff
  apply impossible he hc (fun n y k => evaln k b n = some y)
  · exact Primrec.eq.comp (primrec_evaln.comp (((getPR 2).pair (.const b)).pair (getPR 0)))
      (Primrec.option_some.comp (getPR 1))
  · intro n y z k l hy hz
    exact ((eq n y).mp ⟨k,hy⟩).trans ((eq n z).mp ⟨l,hz⟩).symm
  · intro s
    obtain ⟨k,hk⟩ := (eq (form s.val) _).mpr rfl
    refine ⟨_,k,hk,?_⟩
    have iffD : D (form s.val) ↔ Proves T s := by
      constructor
      · rintro ⟨a,ha,h⟩
        rwa [form_injective ha] at h
      · exact fun h => ⟨_,rfl,h⟩
    simp [f,iffD]

open ProofCheck Pack
open Machine in
/-- Even a register program required to halt correctly only on sentence
codes is impossible. A halt is absorbing, so all witnessed outputs agree. -/
theorem noRegisterDecision (he : ∀ s ∈ Q P, Proves T s)
    (hc : ¬ Derives T Formula.falsum) (b : Program) :
    ¬ ∀ s : Sentence (lang P), ∃ y, Seen b (single (form s.val)) true y ∧
      (Proves T s ↔ 1 = y) := by
  intro h
  apply impossible he hc (fun n y k => event b (single n) k = some (true,y))
  · have hs : Primrec single :=
      Primrec.fin_curry.mpr (Primrec.fin_curry₁.mpr (fun _ => Primrec.id)).swap
    exact Primrec.eq.comp ((stages b 1).1.comp (hs.comp (getPR 0)) (getPR 2))
      (Primrec.option_some.comp ((Primrec.const true).pair (getPR 1)))
  · intro n y z k l hk hl
    have stable (t u v : ℕ) (ht : event b (single n) t = some (true,v)) :
        event b (single n) (u+t) = some (true,v) := by
      unfold event at *
      rw [iterate_add_apply,iterate_fixed (absorbing b _ v ht)]
      exact ht
    have e := stable k l y hk
    rw [Nat.add_comm,stable l k z hl] at e
    exact (Prod.mk.inj (Option.some.inj e)).2.symm
  · intro s
    obtain ⟨y,⟨k,hk⟩,hy⟩ := h s
    exact ⟨y,k,hk,hy⟩


/-- The search may be partial on open or malformed inputs. On sentences
completeness supplies a witness, and consistency prevents conflicting bits. -/
theorem incomplete : Expected.incomplete := by
  classical
  intro P S T he hc
  by_contra h
  obtain ⟨parts,hparts⟩ := components P S.toFlags
  let Vt := tester (V parts S.E)
  obtain ⟨hpr,hcheck⟩ := checking P S parts hparts
  have certifies (a : Fm P) : (∃ k, Vt k (form a) = 1) ↔ Derives T a := by
    rw [show Derives T a ↔ _ from (decoration P S.toFlags (tester S.E) a).symm]
    constructor
    · rintro ⟨k,hk⟩
      obtain ⟨b,hb,ht⟩ := (hcheck k _).2.mp hk
      exact ⟨k,form_injective hb ▸ ht⟩
    · rintro ⟨k,hk⟩
      exact ⟨k,(hcheck k _).2.mpr ⟨a,rfl,hk⟩⟩
  let negCode := fun n => pack 6 (pack n 0)
  have exclusive (n k l : ℕ) (hk : Vt k n = 1) (hl : Vt l (negCode n) = 1) : False := by
    obtain ⟨a,rfl,_⟩ := (hcheck k n).2.mp hk
    have ha := (certifies a).mp ⟨k,hk⟩
    have hn := (certifies a.neg).mp ⟨l,hl⟩
    exact absurdProof hc fun M _ _ H ρ =>
      Hilbert.sound hn M H ρ (Hilbert.sound ha M H ρ)
  apply impossible he hc (fun n y k =>
    (y = 1 ∧ Vt k n = 1) ∨ (y = 0 ∧ Vt k (negCode n) = 1))
  · have hneg : Primrec negCode := packPR.comp (.const 6) (packPR.comp .id (.const 0))
    exact ((Primrec.eq.comp (getPR 1) (.const 1)).and
      (Primrec.eq.comp (hpr.comp (getPR 2) (getPR 0)) (.const 1))).or
      ((Primrec.eq.comp (getPR 1) (.const 0)).and
      (Primrec.eq.comp (hpr.comp (getPR 2) (hneg.comp (getPR 0))) (.const 1)))
  · intro n y z k l hy hz
    rcases hy with ⟨rfl,hk⟩|⟨rfl,hk⟩ <;> rcases hz with ⟨rfl,hl⟩|⟨rfl,hl⟩
    · rfl
    · exact (exclusive n k l hk hl).elim
    · exact (exclusive n l k hl hk).elim
    · rfl
  · intro a
    by_cases ha : Proves T a
    · obtain ⟨k,hk⟩ := (certifies a.val).mpr ha
      exact ⟨1,k,.inl ⟨rfl,hk⟩,iff_of_true ha rfl⟩
    · have hn : Derives T a.val.neg := by
        by_contra hn
        exact h ⟨a,ha,hn⟩
      obtain ⟨k,hk⟩ := (certifies a.val.neg).mpr hn
      exact ⟨0,k,.inr ⟨rfl,hk⟩,iff_of_false ha (by decide)⟩

end PC2D1.FND04.Undecidable
