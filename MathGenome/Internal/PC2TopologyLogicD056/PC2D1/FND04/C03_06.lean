import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.C03_06
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.Diagonal
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.ProofRep
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND04.C03_06
open Arithmetic HilbertSyntax SyntaxCodes ProofCheck Diagonal Function FirstOrder.Language
open private Sat freeEmbed evalEmbed reductModels instSat conjSat exSat numRed from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.Diagonal
open private N en laws bounded splitAtN addN sle LEq from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.QFinite
set_option maxHeartbeats 1200000
variable {P : List ℕ}

def negCode (P : List ℕ) (n : ℕ) :=
  if validF P n ∧ (parse P n).2.fv = ∅ then Pack.pack 6 (Pack.payload [n]) else 0

theorem negGraph (P : List ℕ) :
    ∃ g, C03_02.Represents 1 (fun v c => c = negCode P (v 0)) g := by
  have pr : Primrec (negCode P) :=
    Primrec.ite (((recognition P).2.1).and (sentencePR P)) negPR (.const 0)
  obtain ⟨s,hs⟩ := (PRScheme.equivalence (n := 1) (fun v => negCode P (v 0))).mpr
    (pr.comp (Primrec.vector_get.comp .id (.const 0)))
  obtain ⟨_,_,_,h⟩ := C03_02.primitive
  obtain ⟨_,_,g,_,hg,_⟩ := h s
  rw [hs] at hg
  exact ⟨g,hg⟩

private def atVars (r : Fm []) (x y : ℕ) :=
  r.subst (fun i => .var (if i = 1 then x else y))

private def body (r g : Fm []) : Fm [] :=
  .all 3 ((atVars r 3 1).imp (.ex 0 (g.conj
    (.ex 4 ((le (.var 4) (.var 3)).conj (atVars r 4 0))))))

private theorem vars (r g : Fm []) (hg : ∀ i ∈ g.fv, i ≤ 1) :
    ∀ i ∈ (embed P (body r g)).fv, i = 1 := by
  intro i hi
  have av (x y : ℕ) (h : i ∈ (atVars r x y).fv) : i = x ∨ i = y := by
    unfold atVars Formula.fv at h
    rw [Hilbert.toSub,FOL.SubProof.free] at h
    obtain ⟨j,_,h⟩ := h
    by_cases e : j = 1 <;> simp [e] at h <;> simp [h]
  rw [freeEmbed] at hi
  change i ∈ (((atVars r 3 1).fv ∪
    (Formula.ex 0 (g.conj (.ex 4 ((le (.var 4) (.var 3)).conj (atVars r 4 0))))).fv).erase 3) at hi
  simp only [Finset.mem_erase,Finset.mem_union,PACollect.fvEx,PACollect.fvConj] at hi
  rcases hi with ⟨h,a|⟨b,c|⟨d,e|f⟩⟩⟩
  · exact (av _ _ a).resolve_left h
  · have := hg i c
    omega
  · have := PACollect.fvLe i 4 3 e
    omega
  · have := av _ _ f
    omega

variable {S : Presentation}
private abbrev Checked (P : List ℕ) (S : Presentation) (r : Fm []) :=
  C03_02.Decides 2 (fun x => ∃ a, form a = x 1 ∧ Tree P S.toFlags (tester S.E) (x 0) a) r

private theorem checked (P : List ℕ) (S : Presentation) :
    Checked P S (ProofRep.proof ProofRep.fixed P S) := by
  have d := (ProofRep.fixed_good.2.2.2.2 P S).2.2.1
  have e : (fun x => (ProofRep.checker ProofRep.fixed P S).eval x = 1) =
      (fun x : Fin 2 → ℕ => ∃ a, form a = x 1 ∧ Tree P S.toFlags (tester S.E) (x 0) a) := by
    funext x
    apply propext
    have eq : pairArgs (x 0) (x 1) = x := by funext i; fin_cases i <;> rfl
    have t := ((checking P S _ (ProofRep.fixed_good.2.2.2.1 P S.toFlags)).2 (x 0) (x 1)).2
    unfold tester at t
    rw [eq] at t
    exact t
  rw [e] at d
  exact d

section
variable {M : Type} [(lang []).Structure M] [Nonempty M] {g r : Fm []}
private def test (r : Fm []) (p a : M) :=
  Sat (fun i => if i = 1 then p else a) r

private theorem evalVars (ρ : ℕ → M) (x y : ℕ) :
    Sat ρ (atVars r x y) ↔ test r (ρ x) (ρ y) := by
  unfold atVars test Sat
  rw [Hilbert.toSub,FOL.SubProof.sat]
  apply FOL.SubProof.dep
  intro i _
  simp [apply_ite ρ]

private theorem evalTest (H : Hilbert.Models (Q []) M) (ρ : ℕ → M)
    (hr : Checked P S r) (p : ℕ) (a : Fm P) :
    test r (N M p) (N M (form a)) ↔ Tree P S.toFlags (tester S.E) p a := by
  let u := fun i : ℕ => if i = 1 then p else form a
  have eq : Sat ρ (r.subst (numeral ∘ u)) ↔ test r (N M p) (N M (form a)) := by
    unfold test Sat
    rw [Hilbert.toSub,FOL.SubProof.sat]
    apply FOL.SubProof.dep
    intro i _
    simp [u,en,apply_ite (N M)]
  rw [← eq]
  obtain ⟨yes,no⟩ := hr.2.2.2 u
  constructor
  · intro h
    by_contra hn
    apply Hilbert.sound (no ?_) M H ρ h
    rintro ⟨b,hb,t⟩
    change form b = form a at hb
    exact hn (form_injective hb ▸ t)
  · intro h
    exact Hilbert.sound (yes ⟨a,rfl,h⟩) M H ρ

private theorem evalGraph (H : Hilbert.Models (Q []) M) (ρ : ℕ → M)
    (hg : C03_02.Represents 1 (fun v c => c = negCode P (v 0)) g)
    (m : ℕ) (hm : ρ 1 = N M m) (y : M) :
    Sat (update ρ 0 y) g ↔ y = N M (negCode P m) := by
  let a := fun _ : ℕ => m
  let c := negCode P m
  let p := g.subst (update (numeral ∘ a) 0 (.var 0))
  let q : Fm [] := .equal (.var 0) (numeral c)
  have h := Hilbert.sound (hg.2.2.2 a c rfl) M H ρ
  change ∀ z, Sat (update ρ 0 z) ((p.imp q).conj (q.imp p)) at h
  obtain ⟨h₁,h₂⟩ := (conjSat _ _ _).mp (h y)
  have eq : Sat (update ρ 0 y) p ↔ Sat (update ρ 0 y) q := ⟨h₁,h₂⟩
  refine Iff.trans ?_ (eq.trans ?_)
  · unfold Sat p
    rw [Hilbert.toSub,FOL.SubProof.sat]
    apply FOL.SubProof.dep
    intro i hi
    have hi' := hg.2.1 i hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · simp
    · simp [a,en,hm]
  · change (update ρ 0 y 0 = (numeral (P := []) c).realize (update ρ 0 y)) ↔ _
    rw [update_self,en]

private theorem evalBody (H : Hilbert.Models (Q []) M) (ρ : ℕ → M)
    (hg : C03_02.Represents 1 (fun v c => c = negCode P (v 0)) g)
    (R : HilbertSyntax.Sentence (lang P)) (hm : ρ 1 = N M (form R.val)) :
    Sat ρ (body r g) ↔ ∀ p : M, test r p (N M (form R.val)) →
      ∃ q : M, LEq q p ∧ test r q (N M (form R.val.neg)) := by
  have e : negCode P (form R.val) = form R.val.neg := by
    simp [negCode,validF,parseF,R.property,form]
  unfold body
  apply forall_congr'
  intro p
  change (Sat (update ρ 3 p) (atVars r 3 1) →
    Sat (update ρ 3 p) (.ex 0 (g.conj (.ex 4
      ((le (.var 4) (.var 3)).conj (atVars r 4 0)))))) ↔ _
  have h : update ρ 3 p 1 = N M (form R.val) := by simp [hm]
  rw [evalVars,h,update_self,exSat]
  apply imp_congr_right
  intro _
  simp only [conjSat,evalGraph H _ hg _ h,e,exists_eq_left,exSat,evalVars]
  apply exists_congr
  intro q
  have l := sle (update (update (update ρ 3 p) 0 (N M (form R.val.neg))) 4 q)
    (.var 4) (.var 3)
  simp [Term.realize_var] at l
  simp only [conjSat,update_self,update_of_ne (by decide : (0 : ℕ) ≠ 4)]
  exact and_congr l Iff.rfl

private theorem finite (H : Hilbert.Models (Q []) M) (ρ : ℕ → M)
    (hr : Checked P S r)
    (hg : C03_02.Represents 1 (fun v c => c = negCode P (v 0)) g)
    (R : HilbertSyntax.Sentence (lang P)) (hm : ρ 1 = N M (form R.val))
    (no : ∀ a : HilbertSyntax.Sentence (lang P), Proves (certified P S.toFlags (tester S.E)) a →
      ¬ Derives (certified P S.toFlags (tester S.E)) a.val.neg) :
    let T := certified P S.toFlags (tester S.E)
    (Proves T R → ¬ Sat ρ (body r g)) ∧ (Derives T R.val.neg → Sat ρ (body r g)) := by
  let T := certified P S.toFlags (tester S.E)
  have check := evalTest H ρ hr
  have dec := decoration P S.toFlags (tester S.E)
  have eq := evalBody (r := r) H ρ hg R hm
  constructor
  · intro pos b
    obtain ⟨p,hp⟩ := (dec R.val).mpr pos
    obtain ⟨q,leq,t⟩ := eq.mp b _ ((check p R.val).mpr hp)
    obtain ⟨i,_,rfl⟩ := (bounded (laws H) q p).mp leq
    exact no R pos ((dec _).mp ⟨i,(check i _).mp t⟩)
  · intro neg
    obtain ⟨q,hq⟩ := (dec R.val.neg).mpr neg
    apply eq.mpr
    intro p t
    rcases splitAtN (laws H) p q with ⟨i,_,rfl⟩ | ⟨z,hz⟩
    · exact (no R ((dec _).mp ⟨i,(check i _).mp t⟩) neg).elim
    · exact ⟨N M q,⟨z,(addN (laws H) z q).trans hz.symm⟩,(check q _).mpr hq⟩
end

theorem rosser : Expected.rosser := by
  intro P S T ext no
  obtain ⟨g,hg⟩ := negGraph P
  let r := ProofRep.proof ProofRep.fixed P S
  let B := embed P (body r g)
  obtain ⟨R,hR⟩ := fixedPoint P 1 B (vars r g hg.2.1)
  let C := B.inst 1 (numeral (form R.val))
  have signs (M : Type) [(lang P).Structure M] [Nonempty M]
      (H : Hilbert.Models (Q P) M) (ρ : ℕ → M) :
      (Proves T R → ¬ Sat ρ R.val) ∧ (Derives T R.val.neg → Sat ρ R.val) := by
    obtain ⟨f,b⟩ := (conjSat ρ (R.val.imp C) (C.imp R.val)).mp (Hilbert.sound hR M H ρ)
    have eq : Sat ρ R.val ↔ Sat ρ C := ⟨f,b⟩
    let _ := reduct P M
    unfold C B at eq
    rw [instSat,evalEmbed,← numRed (P := P),en] at eq
    have h := finite (reductModels H) (update ρ 1 (N M (form R.val))) (checked P S)
      hg R (update_self ..) no
    exact ⟨fun pos t => h.1 pos (eq.mp t),fun neg => eq.mpr (h.2 neg)⟩
  have liftQ (a : HilbertSyntax.Sentence (lang P)) (d : Proves (Q P) a) : Proves T a := by
    apply (Hilbert.complete T a).mpr
    intro M _ _ H
    exact Hilbert.sound d M (fun s hs => Hilbert.sound (ext s hs) M H)
  have closed : R.val.neg.fv = ∅ := by
    simpa [Formula.fv,Formula.toFOL,FOL.Formula.neg,FOL.Formula.fv] using R.property
  let negR : HilbertSyntax.Sentence (lang P) := ⟨R.val.neg,closed⟩
  refine ⟨R,?_,?_⟩
  · intro pos
    apply no R pos
    apply liftQ negR
    apply (Hilbert.complete _ negR).mpr
    intro M _ _ H ρ
    exact (signs M H ρ).1 pos
  · intro neg
    apply no R _ neg
    apply liftQ R
    apply (Hilbert.complete _ R).mpr
    intro M _ _ H ρ
    exact (signs M H ρ).2 neg

end PC2D1.FND04.C03_06
