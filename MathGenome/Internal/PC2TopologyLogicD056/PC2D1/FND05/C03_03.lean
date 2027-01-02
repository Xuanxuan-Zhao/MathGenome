import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C03_03
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.PostInduction
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.BoundedMatrix
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND05.C03_03
open Oracle Hierarchy PostInduction FND04.PairData
open private level pull negate unaryLevel allArities post coLevel decidedByJump from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.PostInduction
open private complement from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.BlockClosure

theorem identifications : Expected.identifications := by
  refine ⟨sigmaEnumeration, deltaDecision, BoundedMatrix.agreement, ?_, BoundedMatrix.finiteLevels⟩
  intro n X k A
  exact and_congr (BoundedMatrix.agreement true n X A) (BoundedMatrix.agreement false n X A)

private theorem unaryCode (A : Set ℕ) :
    Enumeration.relationCode (fun x => x ∈ unary A) = A := by
  ext z
  constructor
  · rintro ⟨x,h,rfl⟩
    simpa [List.ofFn_succ, tupleT] using (show x 0 ∈ A from h)
  · intro h
    exact ⟨fun _ => z,h,by simp [List.ofFn_succ,tupleT]⟩

theorem completeness : Expected.completeness := by
  rintro X (_|m) hn
  · exact (Nat.lt_irrefl _ hn).elim
  let Y := iterJump X m
  have e (A : Set ℕ) : sigma (m+1) X (unary A) ↔ enumerable A Y := by
    rw [sigmaEnumeration X _ hn, unaryCode]
    rfl
  have s := (e _).mpr (C03_02.jumpEnumerable Y)
  have red := (C03_02.jumpResults.1 Y).2.1
  refine ⟨s, ?_, fun A h => red A ((e A).mp h), ?_⟩
  · intro p
    have h := (deltaDecision X _ hn _).mp ⟨s,p⟩
    rw [unaryCode] at h
    exact C03_02.jumpNotBelow Y h
  · intro k A h
    exact red _ ((sigmaEnumeration X _ hn A).mp h)

private theorem higher (X : Set ℕ) (n : ℕ) (hn : 0 < n) {k : ℕ}
    (A : Set (Fin k → ℕ)) (h : sigma n X A ∨ pi n X A) : delta (n+1) X A := by
  apply (deltaDecision X _ (Nat.succ_pos n) A).mpr
  cases n with
  | zero => exact (Nat.lt_irrefl _ hn).elim
  | succ m =>
    rcases h with s | p
    · exact decidedByJump ((sigmaEnumeration X _ hn A).mp s)
    · have c := coLevel.mp ((allArities A hn).mp p)
      have d := complement (decidedByJump ((post X m _).mp c))
      rw [compl_compl] at d
      exact d

private theorem evenPart (A B : Set ℕ) : {x | 2*x ∈ join A B} = A := by
  ext x
  simp only [Set.mem_ofPred_eq, join, Set.mem_union, Set.mem_image]
  constructor
  · rintro (⟨y,h,e⟩ | ⟨y,h,e⟩)
    · rwa [show x = y by omega]
    · omega
  · exact fun h => Or.inl ⟨x,h,rfl⟩

private theorem oddPart (A B : Set ℕ) : {x | 2*x+1 ∈ join A B} = B := by
  ext x
  simp only [Set.mem_ofPred_eq, join, Set.mem_union, Set.mem_image]
  constructor
  · rintro (⟨y,h,e⟩ | ⟨y,h,e⟩)
    · omega
    · rwa [show x = y by omega]
  · exact fun h => Or.inr ⟨x,h,rfl⟩

theorem strictHierarchy : Expected.strictHierarchy := by
  intro X n hn
  let H := iterJump X n
  have s : sigma n X (unary H) := (completeness X n hn).1
  have np : ¬ pi n X (unary H) := (completeness X n hn).2.1
  have c : pi n X (unary Hᶜ) :=
    (unaryLevel hn).mpr (negate ((unaryLevel hn).mp s))
  have ns : ¬ sigma n X (unary Hᶜ) := fun h =>
    np ((unaryLevel hn).mpr (coLevel.mpr ((unaryLevel hn).mp h)))
  refine ⟨fun A => higher X n hn A, fun sub => np (sub s), fun sub => ns (sub c),
    ⟨fun _ h => h.1, fun sub => np (sub s).2⟩,
    ⟨fun _ h => h.2, fun sub => ns (sub c).1⟩,
    ⟨fun A h => higher X n hn (unary A) h, ?_⟩⟩
  intro sub
  have d : delta (n+1) X (unary (join H Hᶜ)) := by
    rw [deltaDecision X _ (Nat.succ_pos n), unaryCode]
    exact joinLE (turingLE.refl H) (complement (turingLE.refl H))
  rcases sub d with a | b
  · have q := pull (Primrec.succ.comp (Primrec.nat_mul.comp (.const 2) .id))
      ((unaryLevel hn).mp (show sigma n X (unary (join H Hᶜ)) from a))
    change level X n true {x | 2*x+1 ∈ join H Hᶜ} at q
    rw [oddPart] at q
    exact ns ((unaryLevel hn).mpr q)
  · have q := pull (Primrec.nat_mul.comp (.const 2) .id)
      ((unaryLevel hn).mp (show pi n X (unary (join H Hᶜ)) from b))
    change level X n false {x | 2*x ∈ join H Hᶜ} at q
    rw [evenPart] at q
    exact np ((unaryLevel hn).mpr q)

end PC2D1.FND05.C03_03
