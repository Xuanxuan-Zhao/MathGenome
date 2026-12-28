import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND01.C05_02
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND01.IntegerPairs
import Mathlib.Tactic.Abel

open JointFoundations.FND01.IntegerPairs

namespace JointFoundations.FND01.C05_02

universe u

theorem pair_sub (a b : ℕ) : pair a b = j a - j b := by
  apply ringEquivInt.injective
  rw [equiv_pair, map_sub, equiv_j, equiv_j]

private theorem exists_pair (x : Z) : ∃ a b, x = pair a b := by
  refine Quotient.inductionOn (s := balance) x ?_
  exact fun p => ⟨p.1, p.2, rfl⟩

theorem additive_extension {G : Type u} [AddCommGroup G] (h : ℕ →+ G) :
    ∃! f : Z →+ G, ∀ n : ℕ, f (j n) = h n := by
  let F : Z → G := Quotient.lift (s := balance) (fun p => h p.1 - h p.2) (by
    intro p q e
    change p.1 + q.2 = q.1 + p.2 at e
    have he := congrArg h e
    rw [map_add, map_add] at he
    calc
      h p.1 - h p.2 = (h p.1 + h q.2) - h p.2 - h q.2 := by abel
      _ = h q.1 - h q.2 := by rw [he]; abel)
  have hp (a b : ℕ) : F (pair a b) = h a - h b := rfl
  have hj (n : ℕ) : F (j n) = h n := by
    rw [j_pair, hp, map_zero, sub_zero]
  let f : Z →+ G := {
    toFun := F
    map_zero' := by rw [← pair_zero, hp, sub_self]
    map_add' := by
      intro x y
      obtain ⟨a,b,rfl⟩ := exists_pair x
      obtain ⟨c,d,rfl⟩ := exists_pair y
      rw [pair_add, hp, hp, hp, map_add, map_add]
      abel }
  refine ⟨f, hj, ?_⟩
  intro g hg
  apply AddMonoidHom.ext
  intro x
  obtain ⟨a,b,rfl⟩ := exists_pair x
  change g (pair a b) = F (pair a b)
  rw [hp, pair_sub, map_sub, hg, hg]

theorem ring_extension {R : Type u} [CommRing R] (h : ℕ →+* R) :
    ∃! f : Z →+* R, ∀ n : ℕ, f (j n) = h n := by
  obtain ⟨F, hj, _⟩ := additive_extension h.toAddMonoidHom
  change ∀ n : ℕ, F (j n) = h n at hj
  have hp (a b : ℕ) : F (pair a b) = h a - h b := by
    rw [pair_sub, map_sub, hj, hj]
  let f : Z →+* R := {
    F with
    map_one' := by change F 1 = 1; rw [← map_one j, hj, map_one]
    map_mul' := by
      intro x y
      change F (x * y) = F x * F y
      obtain ⟨a,b,rfl⟩ := exists_pair x
      obtain ⟨c,d,rfl⟩ := exists_pair y
      simp only [pair_mul, hp, map_add, map_mul]
      ring }
  refine ⟨f, hj, ?_⟩
  intro g hg
  apply RingHom.ext
  intro x
  obtain ⟨a,b,rfl⟩ := exists_pair x
  change g (pair a b) = F (pair a b)
  rw [hp, pair_sub, map_sub, hg, hg]

end JointFoundations.FND01.C05_02
