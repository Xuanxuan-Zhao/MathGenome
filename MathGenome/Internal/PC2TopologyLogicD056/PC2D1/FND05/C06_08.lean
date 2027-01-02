import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C06_08
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.C03_01
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.C03_04
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C02_01
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.FullSecondOrder

namespace PC2D1.FND05.C06_08
open FND04 Arithmetic HilbertSyntax SyntaxCodes FullSecondOrder Enumeration Function
universe u

private theorem normalize {A : Set ℕ} (h : Arithmetical A) :
    ∃ b : Fm [], (∀ i ∈ b.fv, i = 0) ∧ ∀ ρ, TrueInNat b ρ ↔ ρ 0 ∈ A := by
  let _ := standard
  obtain ⟨a,x,η,ha⟩ := h
  let σ : ℕ → Tm [] := fun i => if i = x then .var 0 else numeral (η i)
  refine ⟨a.subst σ, ?_, ?_⟩
  · intro i hi
    unfold Formula.fv at hi
    rw [Hilbert.toSub, FOL.SubProof.free] at hi
    obtain ⟨j,_,hj⟩ := hi
    have closed (n : ℕ) : (numeral (P := []) n).varFinset = ∅ := by
      induction n with
      | zero => ext k; simp [numeral,zero]
      | succ n ih => ext k; simp [numeral,succ,ih]
    by_cases e : j = x
    · simpa [σ,e] using hj
    · simp [σ,e,closed] at hj
  · intro ρ
    change (a.subst σ).toFOL.Realize ρ ↔ _
    have eq : (fun i => (σ i).realize ρ) = update η x (ρ 0) := by
      funext i
      by_cases e : i = x
      · subst i
        simp [σ]
      · simp [σ,e,numeral_realize]
    rw [Hilbert.toSub,FOL.SubProof.sat,eq]
    exact ha _

private theorem truthSentence (L : Sentence (lang [])) (ρ : ℕ → ℕ) :
    Truth (form L.val) ↔ TrueInNat L.val ρ := by
  let _ := standard
  constructor
  · rintro ⟨a,ha,_,h⟩
    rw [form_injective ha] at h
    exact h ρ
  · intro h
    refine ⟨L.val,rfl,L.property,fun η => ?_⟩
    apply (FOL.SubProof.dep L.val.toFOL ρ η ?_).mp h
    intro i hi
    change i ∈ L.val.fv at hi
    simp [L.property] at hi

private theorem notArithmetic : ¬ Arithmetical {n | Valid.{u} n} := by
  let _ := standard
  intro h
  obtain ⟨b,hb,sem⟩ := normalize h
  obtain ⟨s,hs⟩ := (PRScheme.equivalence (n := 1) (fun v => reduceCode (v 0))).mpr
    ((show Primrec reduceCode from primitive).comp (Primrec.vector_get.comp .id (.const 0)))
  obtain ⟨G,hG,_⟩ := Graph.representation
  obtain ⟨_,free,graph,_⟩ := hG s
  rw [hs] at graph
  let c := Formula.ex 0 ((G s).conj b)
  have hc : ∀ i ∈ c.fv, i = 1 := by
    intro i hi
    unfold c at hi
    rw [PACollect.fvEx, PACollect.fvConj] at hi
    rcases hi with ⟨ne,hi|hi⟩
    · have := free i hi
      omega
    · exact (ne (hb i hi)).elim
  apply C03_04.undefinable 1 c hc (fun _ => 0)
  intro L
  rw [← truthSentence, ← reduction.{u}]
  let ρ := update (fun _ : ℕ => 0) 1 (form L.val)
  change PABase.sat ρ (Formula.ex 0 ((G s).conj b)) ↔ _
  rw [PABase.exn]
  have aux (m : ℕ) : PABase.sat (update ρ 0 m) ((G s).conj b) ↔
      m = reduceCode (form L.val) ∧ Valid.{u} m := by
    rw [PABase.conjn]
    exact (graph _).and (sem _)
  simp only [aux,exists_eq_left]

theorem arithmetic_of_ce {A : Set ℕ} (h : CE A) : Arithmetical A := by
  let _ := standard
  obtain ⟨r,_,eq⟩ := (C02_01.presentations A).2.2.2.mp h
  obtain ⟨G,hG,_⟩ := Graph.representation
  have graph := (hG r).2.2.1
  -- Slot zero is the fixed acceptance value. Slot two is the witness.
  refine ⟨Formula.ex 2 (G r),1,fun _ => 1,fun n => ?_⟩
  let ρ := update (fun _ : ℕ => 1) 1 n
  rw [← eq]
  change PABase.sat ρ (Formula.ex 2 (G r)) ↔ ∃ m, r.eval ![n,m] = 1
  rw [PABase.exn]
  apply exists_congr
  intro m
  have args : (fun i : Fin 2 => update ρ 2 m (i.val+1)) = ![n,m] := by
    funext i
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl <;> rfl
  change TrueInNat (G r) (update ρ 2 m) ↔ _
  rw [graph,args]
  exact eq_comm

theorem validity : Spec.validity.{u} :=
  ⟨notArithmetic, fun h => notArithmetic (arithmetic_of_ce h)⟩

end PC2D1.FND05.C06_08
