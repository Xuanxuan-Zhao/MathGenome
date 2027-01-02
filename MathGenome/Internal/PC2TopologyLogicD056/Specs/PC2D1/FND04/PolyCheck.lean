import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Poly

namespace PC2D1.FND04.PolyCheck
open Poly
universe u
variable {O : Type u}

@[instance_reducible] def formation (s : Fragment) (d : Delta) {n : Nat} (A : TypeTree O n) :
    Decidable (A.Formed s d) := by
  match A with
  | .atom _ => simp only [TypeTree.Formed]; infer_instance
  | .var (.free _) => simp only [TypeTree.Formed]; infer_instance
  | .var (.bound _) => simp only [TypeTree.Formed]; infer_instance
  | .arr A B =>
    have := formation s d A
    have := formation s d B
    rw [TypeTree.Formed]
    infer_instance
  | .all A =>
    have := formation s d A
    rw [TypeTree.Formed]
    infer_instance

attribute [local instance] formation

@[instance_reducible] def valid (s : Fragment) (d : Delta) (g : Gamma O) : Decidable (Context s d g) := by
  unfold Context
  infer_instance

attribute [local instance] valid

def fresh (d : Delta) := d.sum + 1

def unbind (x : Nat) : Name 1 → Name 0
  | .free y => .free y
  | .bound _ => .free x

def height {n m : Nat} : TermTree O n m → Nat
  | .var _ => 1
  | .lam _ M | .tabs M | .tapp M _ => height M + 1
  | .app M N => max (height M) (height N) + 1

variable [DecidableEq O]

def applyArrow : Option (Ty O) → Option (Ty O) → Option (Ty O)
  | some (.arr A B), some C => if A = C then some B else none
  | _, _ => none

def instantiate (d : Delta) (B : Ty O) : Option (Ty O) → Option (Ty O)
  | some (.all A) =>
    let X := fresh d
    let C := A.rename (unbind X)
    if C.rename (Name.close X) = A then some (C.subst (tyOne X B)) else none
  | _ => none

def run (s : Fragment) : Nat → Delta → Gamma O → Tm O → Option (Ty O)
  | 0, _, _, _ => none
  | k+1, d, g, t =>
    if Context s d g then
      match t with
      | .var (.free x) => g.lookup x
      | .var (.bound i) => Fin.elim0 i
      | .lam A M =>
        let x := fresh (g.map Prod.fst)
        let N := M.rename id (unbind x)
        if A.Formed s d ∧ N.rename id (Name.close x) = M then
          (run s k d ((x,A)::g) N).map (TypeTree.arr A)
        else none
      | .app M N => applyArrow (run s k d g M) (run s k d g N)
      | .tabs M =>
        let X := fresh d
        let N := M.rename (unbind X) id
        if s = .poly ∧ N.rename (Name.close X) id = M then
          (run s k (X::d) g N).map (Ty.forallTy X)
        else none
      | .tapp M B =>
        if s = .poly ∧ B.Formed s d then instantiate d B (run s k d g M) else none
    else none

def synth (s : Fragment) (d : Delta) (g : Gamma O) (M : Tm O) :=
  run s (height M) d g M

namespace Expected
def correct : Prop := ∀ {O : Type u} [DecidableEq O] (s : Fragment) (d : Delta)
    (g : Gamma O) (M : Tm O) (A : Ty O), synth s d g M = some A ↔ HasType s d g M A

def unique : Prop := ∀ {O : Type u} {s : Fragment} {d : Delta}
    {g : Gamma O} {M : Tm O} {A B : Ty O}, HasType s d g M A → HasType s d g M B → A = B

def checking : Prop := ∀ {O : Type u} [DecidableEq O] (s : Fragment) (d : Delta)
    (g : Gamma O) (M : Tm O) (A : Ty O), decide (synth s d g M = some A) = true ↔ HasType s d g M A
def synthType := ∀ {O : Type u} [DecidableEq O], Fragment → Delta → Gamma O → Tm O → Option (Ty O)
def synthValue := @synth
end Expected
end PC2D1.FND04.PolyCheck
