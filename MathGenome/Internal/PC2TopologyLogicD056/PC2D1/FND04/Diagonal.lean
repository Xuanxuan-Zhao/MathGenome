import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Diagonal
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.ArithCodes
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.C03_02

namespace PC2D1.FND04.Diagonal
open Arithmetic SyntaxCodes HilbertSyntax Function FirstOrder.Language
variable {P : List ℕ}

def code := diagonalCode

private theorem numClosed (n : ℕ) : (numeral (P := P) n).varFinset = ∅ := by
  induction n with
  | zero => ext i; simp [numeral,zero]
  | succ n ih => ext i; simp [numeral,succ,ih]

theorem computation : Expected.computation := by
  intro P x
  refine ⟨?_, fun n hn => ite_eq_right hn, ?_⟩
  · have hs := (operations P).2.2.2.2.2.2
    exact Primrec.ite (recognition P).2.1
      (hs.comp ((Primrec.const x).pair (numeralPR P)) .id) (.const 0)
  · intro A
    have h : validF P (form A) := by simp [validF,parseF]
    rw [diagonalCode,ite_eq_left h]
    exact ((agreement P x _ (numClosed _)).2 A).2

private theorem graph (P : List ℕ) :
    ∃ g, C03_02.Represents 1 (fun v c => c = diagonalCode P 1 (v 0)) g := by
  obtain ⟨s,hs⟩ := (PRScheme.equivalence (n := 1) (fun v => diagonalCode P 1 (v 0))).mpr
    ((computation P 1).1.comp (Primrec.vector_get.comp .id (.const 0)))
  obtain ⟨_,_,_,h⟩ := C03_02.primitive
  obtain ⟨_,_,g,_,hg,_⟩ := h s
  rw [hs] at hg
  exact ⟨g,hg⟩

def embedTerm (P : List ℕ) : Tm [] → Tm P
  | .var x => .var x
  | .func f ts => .func f fun i => embedTerm P (ts i)

def embed (P : List ℕ) : Fm [] → Fm P
  | .atom r _ => Fin.elim0 r.val
  | .equal s t => .equal (embedTerm P s) (embedTerm P t)
  | .neg a => (embed P a).neg
  | .imp a b => (embed P a).imp (embed P b)
  | .all i a => .all i (embed P a)

private theorem vars (t : Tm []) : (embedTerm P t).varFinset = t.varFinset := by
  induction t with
  | var => rfl
  | func f ts ih => ext i; simp [embedTerm,ih]

private theorem freeEmbed (a : Fm []) : (embed P a).fv = a.fv := by
  induction a with
  | atom r => exact Fin.elim0 r.val
  | equal => simp [embed,Formula.fv,Formula.toFOL,FOL.Formula.fv,vars]
  | _ => simp_all [embed,Formula.fv,Formula.toFOL,FOL.Formula.neg,FOL.Formula.fv]

private theorem bodies : (qBodies []).map (embed P) = qBodies P := by
  have z : embedTerm P zero = zero := by
    rw [zero,embedTerm]
    congr 1
    funext i
    exact Fin.elim0 i
  have a (s t : Tm []) : embedTerm P (add s t) = add (embedTerm P s) (embedTerm P t) := by
    simp only [add,embedTerm,apply_ite (embedTerm P)]
  have b (s t : Tm []) : embedTerm P (mul s t) = mul (embedTerm P s) (embedTerm P t) := by
    simp only [mul,embedTerm,apply_ite (embedTerm P)]
  simp only [qBodies,List.map_cons,List.map_nil,Formula.ex,embed,a,b,z,succ,embedTerm]

section
variable {M : Type} [(lang P).Structure M] [Nonempty M]

private def Sat (ρ : ℕ → M) (a : Fm P) := a.toFOL.Realize ρ

@[instance_reducible] def reduct (P : List ℕ) (M : Type) [(lang P).Structure M] :
    (lang []).Structure M where
  funMap := Structure.funMap (L := lang P)
  RelMap := fun r => Fin.elim0 r.val

omit [Nonempty M] in
private theorem evalTerm (ρ : ℕ → M) (t : Tm []) :
    letI := reduct P M
    (embedTerm P t).realize ρ = t.realize ρ := by
  let _ := reduct P M
  induction t with
  | var => rfl
  | func f ts ih => simp only [embedTerm,Term.realize_func,ih]; rfl

private theorem evalEmbed (ρ : ℕ → M) (a : Fm []) :
    letI := reduct P M
    Sat ρ (embed P a) ↔ Sat ρ a := by
  let _ := reduct P M
  induction a generalizing ρ with
  | atom r => exact Fin.elim0 r.val
  | equal s t => exact iff_of_eq (congrArg₂ Eq (evalTerm (P := P) ρ s) (evalTerm (P := P) ρ t))
  | neg a ih => exact not_congr (ih ρ)
  | imp a b ia ib => exact imp_congr (ia ρ) (ib ρ)
  | all i a ih => exact forall_congr' fun x => ih (update ρ i x)

private theorem reductModels (h : Hilbert.Models (Q P) M) :
    letI := reduct P M
    Hilbert.Models (Q []) M := by
  let _ := reduct P M
  intro s hs ρ
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hs
  have hm : embed P a ∈ qBodies P := by
    rw [← bodies]
    exact List.mem_map_of_mem ha
  apply (evalEmbed (P := P) ρ (close a).val).mp
  have e (xs : List ℕ) : embed P (allBlock xs a) = allBlock xs (embed P a) := by
    induction xs with
    | nil => rfl
    | cons x xs ih => exact congrArg (Formula.all x) ih
  have hc : embed P (close a).val = (close (embed P a)).val := by
    simp only [close,e,freeEmbed]
  rw [hc]
  exact h _ (List.mem_map.mpr ⟨_,hm,rfl⟩) ρ

private theorem instSat (ρ : ℕ → M) (a : Fm P) (x : ℕ) (t : Tm P) :
    Sat ρ (a.inst x t) ↔ Sat (update ρ x (t.realize ρ)) a := by
  unfold Sat Formula.inst
  rw [Hilbert.toSub]
  exact FOL.SubProof.satInst _ _ _ _

private theorem conjSat (ρ : ℕ → M) (a b : Fm P) :
    Sat ρ (a.conj b) ↔ Sat ρ a ∧ Sat ρ b := by
  change (¬ (Sat ρ a → ¬ Sat ρ b)) ↔ _
  simp

private theorem exSat (ρ : ℕ → M) (a : Fm P) (x : ℕ) :
    Sat ρ (.ex x a) ↔ ∃ y, Sat (update ρ x y) a := by
  change (¬ ∀ y, ¬ Sat (update ρ x y) a) ↔ _
  simp

private theorem numDep (ρ η : ℕ → M) (n : ℕ) :
    (numeral (P := P) n).realize ρ = (numeral (P := P) n).realize η :=
  FOL.SubProof.termDep _ _ _ (by simp [numClosed])

omit [Nonempty M] in
private theorem numRed (ρ : ℕ → M) (n : ℕ) :
    letI := reduct P M
    (numeral (P := []) n).realize ρ = (numeral (P := P) n).realize ρ := by
  let _ := reduct P M
  induction n with
  | zero =>
    simp only [numeral,zero,Term.realize_func]
    change Structure.funMap (L := lang P) Op.zero _ = _
    congr 1
    funext i
    exact Fin.elim0 i
  | succ n ih => simp only [numeral,succ,Term.realize_func,ih]; rfl

private theorem graphSat (H : Hilbert.Models (Q P) M) (ρ : ℕ → M)
    (g : Fm []) (hg : C03_02.Represents 1 (fun v c => c = diagonalCode P 1 (v 0)) g)
    (m : ℕ) (y : M) :
    Sat (update (update ρ 1 ((numeral (P := P) m).realize ρ)) 0 y) (embed P g) ↔
      y = (numeral (P := P) (diagonalCode P 1 m)).realize ρ := by
  let _ := reduct P M
  let a := fun _ : ℕ => m
  let c := diagonalCode P 1 m
  let p := g.subst (update (numeral ∘ a) 0 (.var 0))
  let q : Fm [] := .equal (.var 0) (numeral c)
  have h := Hilbert.sound (hg.2.2.2 a c rfl) M (reductModels H) ρ
  change ∀ z, Sat (update ρ 0 z) ((p.imp q).conj (q.imp p)) at h
  obtain ⟨h₁,h₂⟩ := (conjSat _ _ _).mp (h y)
  have eq : Sat (update ρ 0 y) p ↔ Sat (update ρ 0 y) q := ⟨h₁,h₂⟩
  rw [evalEmbed]
  refine Iff.trans ?_ (eq.trans ?_)
  · unfold Sat p
    rw [Hilbert.toSub,FOL.SubProof.sat]
    apply FOL.SubProof.dep
    intro i hi
    have hi' := hg.2.1 i hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · simp
    · simp [a,numRed (P := P),numDep (P := P) (update ρ 0 y) ρ]
  · change (update ρ 0 y 0 = (numeral (P := []) c).realize (update ρ 0 y)) ↔ _
    rw [update_self,numRed (P := P),numDep (P := P) _ ρ]
end

private def template (g : Fm []) (v : ℕ) (B : Fm P) : Fm P :=
  .ex 0 ((embed P g).conj (B.inst v (.var 0)))

private theorem instVars (B : Fm P) (v : ℕ) (hb : ∀ i ∈ B.fv, i = v) (t : Tm P) :
    (B.inst v t).fv ⊆ t.varFinset := by
  intro i hi
  unfold Formula.fv Formula.inst at hi
  rw [Hilbert.toSub,FOL.SubProof.free] at hi
  obtain ⟨x,hx,h⟩ := hi
  simpa [FOL.single,hb x hx] using h

private theorem templateVars (g : Fm []) (hg : ∀ i ∈ g.fv, i ≤ 1)
    (v : ℕ) (B : Fm P) (hb : ∀ i ∈ B.fv, i = v) :
    ∀ i ∈ (template g v B).fv, i = 1 := by
  intro i hi
  have e : (template g v B).fv = ((embed P g).fv ∪ (B.inst v (.var 0)).fv).erase 0 := by
    simp [template,Formula.fv,Formula.ex,Formula.conj,Formula.toFOL,FOL.Formula.neg,FOL.Formula.fv]
  rw [e,freeEmbed,Finset.mem_erase,Finset.mem_union] at hi
  rcases hi with ⟨hn,h|h⟩
  · have := hg i h
    omega
  · have := instVars B v hb (.var 0) h
    simp [hn] at this

private theorem templateSat {M : Type} [(lang P).Structure M] [Nonempty M]
    (H : Hilbert.Models (Q P) M) (ρ : ℕ → M)
    (g : Fm []) (hg : C03_02.Represents 1 (fun v c => c = diagonalCode P 1 (v 0)) g)
    (v : ℕ) (B : Fm P) (hb : ∀ i ∈ B.fv, i = v) (m : ℕ) :
    Sat ρ ((template g v B).inst 1 (numeral m)) ↔
      Sat ρ (B.inst v (numeral (diagonalCode P 1 m))) := by
  unfold template
  rw [instSat,exSat,instSat]
  simp only [conjSat,graphSat H ρ g hg m,exists_eq_left,instSat,Term.realize_var,update_self]
  apply FOL.SubProof.dep
  intro i hi
  rw [hb i hi,update_self,update_self]

private theorem closedInstance (B : Fm P) (v : ℕ) (hb : ∀ i ∈ B.fv, i = v) (m : ℕ) :
    (B.inst v (numeral m)).fv = ∅ := by
  have h := instVars B v hb (numeral m)
  rw [numClosed] at h
  exact Finset.Subset.antisymm h (Finset.empty_subset _)

/-- The representative uses coordinates 1 and 0. Capture-avoiding instantiation
moves the sole possible free coordinate of B to 0 before binding it. -/
theorem fixedPoint : Expected.fixedPoint := by
  intro P v B hb
  obtain ⟨g,hg⟩ := graph P
  let A := template g v B
  let m := form A
  let L := A.inst 1 (numeral m)
  have hl : L.fv = ∅ := closedInstance A 1 (templateVars g hg.2.1 v B hb) m
  refine ⟨⟨L,hl⟩,?_⟩
  let C := B.inst v (numeral (form L))
  have hc : C.fv = ∅ := closedInstance B v hb _
  have he : ((L.imp C).conj (C.imp L)).fv = ∅ := by
    unfold Formula.fv at *
    simp only [Formula.conj,Formula.toFOL,FOL.Formula.neg,FOL.Formula.fv,hl,hc,Finset.union_empty]
  apply (Hilbert.complete (Q P) ⟨_,he⟩).mpr
  intro M _ _ H ρ
  have eq : Sat ρ L ↔ Sat ρ C := by
    have e := templateSat H ρ g hg v B hb (form A)
    rw [(computation P 1).2.2 A] at e
    exact e
  exact (conjSat ρ (L.imp C) (C.imp L)).mpr ⟨eq.mp,eq.mpr⟩

end PC2D1.FND04.Diagonal
