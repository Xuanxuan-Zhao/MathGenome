import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Sorted

namespace JointFoundations.FND03.Sorted
open Filter
universe u v w z i k

def interpret (_L : Signature.{u,v}) (M : Model.{u,v,w} _L) (V : Type z) (τ : V → _L.S)
    (φ : Formula _L τ) (ρ : Assignment M τ) : Prop := Holds M φ ρ

noncomputable def filterProduct (L : Signature.{u,v}) (I : Type i) (F : Filter I)
    (M : I → Model.{u,v,w} L) := reducedProduct F M

def constantClass (I : Type i) (U : Ultrafilter I) (S : Type w) (s : S) : Star U S :=
  starClass U (fun _ => s)

def internalSet (I : Type i) (U : Ultrafilter I) (S : Type w) (B : Set (Star U S)) : Prop :=
  ∃ A, represented U A = B

def powersetSort (S : Type w) [Nonempty S] : PowerSort (powerModel S) false :=
  standardPowerSort S

def isSaturated (L : Signature.{u,v}) (M : Model.{u,v,w} L) (κ : Cardinal.{k}) : Prop :=
  ∀ A : Set (Element M), HasCardinalLT A κ → ∀ (s : L.S) (p : Set (OneFormula M A s)),
    CompleteType M A s p → ∃ b, Realizes M A s p b

theorem class_eq (I : Type i) (F : Filter I) (D : I → Type w) (x y : ∀ i, D i) :
    classOf F x = classOf F y ↔ ∀ᶠ i in F, x i = y i :=
  @Quotient.eq _ (productSetoid F D) x y

theorem rep_class {I : Type i} (F : Filter I) {D : I → Type w} (x : ∀ i, D i) :
    ∀ᶠ i in F, rep F (classOf F x) i = x i :=
  (class_eq I F D _ _).mp (@Quotient.out_eq _ (productSetoid F D) (classOf F x))

theorem rep_tuple {I : Type i} (F : Filter I) {n : ℕ} {D : Fin n → I → Type w}
    (x : (j : Fin n) → (i : I) → D j i) :
    ∀ᶠ i in F, (fun j => rep F (classOf F (x j)) i) = (fun j => x j i) :=
  (eventually_all.mpr (fun j => rep_class F (x j))).mono fun _ h => funext h

theorem func_class (L : Signature.{u,v}) (I : Type i) (F : Filter I) (M : I → Model.{u,v,w} L)
    (n : ℕ) (a : Fin n → L.S) (s : L.S) (f : L.Func n a s)
    (x : (j : Fin n) → (i : I) → (M i).D (a j)) :
    (reducedProduct F M).func f (fun j => classOf F (x j)) =
      classOf F (D := fun i => (M i).D s) (fun i => (M i).func f (fun j => x j i)) := by
  apply (class_eq I F (fun i => (M i).D s) _ _).mpr
  exact (rep_tuple F x).mono fun i h => congrArg ((M i).func f) h

theorem rel_class (L : Signature.{u,v}) (I : Type i) (F : Filter I) (M : I → Model.{u,v,w} L)
    (n : ℕ) (a : Fin n → L.S) (R : L.Rel n a)
    (x : (j : Fin n) → (i : I) → (M i).D (a j)) :
    (reducedProduct F M).rel R (fun j => classOf F (x j)) ↔
      ∀ᶠ i in F, (M i).rel R (fun j => x j i) := by
  apply eventually_congr
  exact (rep_tuple F x).mono fun i h => iff_of_eq (congrArg ((M i).rel R) h)

theorem mem_represented (I : Type i) (U : Ultrafilter I) (S : Type w) (x : I → S)
    (A : I → Set S) :
    starClass U x ∈ represented U (starClass U A) ↔ ∀ᶠ i in U.toFilter, x i ∈ A i := by
  change (∀ᶠ i in U.toFilter, rep U.toFilter (starClass U x) i ∈
    rep U.toFilter (starClass U A) i) ↔ _
  apply eventually_congr
  exact ((rep_class U.toFilter (D := fun _ => S) x).and
    (rep_class U.toFilter (D := fun _ => Set S) A)).mono fun i h =>
      iff_of_eq (congrArg₂ (fun (y : S) (B : Set S) => y ∈ B) h.1 h.2)

/-- Membership in a designated powerset sort of the ultrapower agrees
with membership in the subset represented by the coordinate sets. -/
theorem PowerSort.ultrapower_mem {L : Signature.{u,v}} {M : Model.{u,v,w} L} {s : L.S}
    (P : PowerSort M s) {I : Type i} (U : Ultrafilter I) (x : I → M.D s)
    (A : I → M.D P.power) :
    (ultrapower U M).rel P.mem
      (pair (ultrapower U M) (s := s) (t := P.power) (starClass U x) (starClass U A)) ↔
    starClass U x ∈ represented U (starClass U (fun i => P.sets (A i))) := by
  rw [mem_represented]
  let y : (j : Fin 2) → I → M.D (pairSort s P.power j) := fun j i => pair M (x i) (A i) j
  have h : pair (ultrapower U M) (s := s) (t := P.power) (starClass U x) (starClass U A) =
      (fun j => classOf U.toFilter (D := fun _ => M.D (pairSort s P.power j)) (y j)) := by
    funext j
    refine Fin.cases ?_ (Fin.cases ?_ (fun k => Fin.elim0 k)) j <;> rfl
  rw [h]
  exact (rel_class L I U.toFilter (fun _ => M) 2 _ P.mem y).trans
    (eventually_congr (Eventually.of_forall fun i => P.correct (x i) (A i)))

end JointFoundations.FND03.Sorted
