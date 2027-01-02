import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.QSeparation
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.C03_02
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.EnumConversions
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND05.QSeparation
open FND04 Arithmetic HilbertSyntax Enumeration EnumConversions
open BoundedRun (H H_pr)
open PABase PACollect Function FirstOrder.Language
set_option maxHeartbeats 1000000

private theorem first_iff {e d : ℕ} (hd : Disjoint (W e) (W d)) (x : Fin 1 → ℕ) (b : ℕ) :
    first e d x b ↔ (x 0 ∈ W e ∧ b = 0) ∨ (x 0 ∈ W d ∧ b = 1) := by
  classical
  constructor
  · rintro ⟨s, (⟨h,rfl⟩ | ⟨h,rfl⟩), _⟩
    · exact .inl ⟨(memW _ _).mpr ⟨s,h⟩,rfl⟩
    · exact .inr ⟨(memW _ _).mpr ⟨s,h⟩,rfl⟩
  · rintro (⟨h,rfl⟩ | ⟨h,rfl⟩)
    · have p := (memW _ _).mp h
      exact ⟨Nat.find p, .inl ⟨Nat.find_spec p,rfl⟩, fun i hi =>
        ⟨Nat.find_min p hi,fun u => Set.disjoint_left.mp hd h ((memW _ _).mpr ⟨i,u⟩)⟩⟩
    · have p := (memW _ _).mp h
      exact ⟨Nat.find p, .inr ⟨Nat.find_spec p,rfl⟩, fun i hi =>
        ⟨fun u => Set.disjoint_left.mp hd ((memW _ _).mpr ⟨i,u⟩) h,Nat.find_min p hi⟩⟩

-- Disjointness lets any successful simulation certify the first output.
private theorem scheme (e d : ℕ) :
    ∃ r : PRScheme 3, ∀ a, r.eval a = 1 ↔
      (H e (a 0) (a 2) = 1 ∧ a 1 = 0) ∨ (H d (a 0) (a 2) = 1 ∧ a 1 = 1) := by
  have coord (i : Fin 3) : Primrec (fun a : Fin 3 → ℕ => a i) :=
    Primrec.fin_app.comp .id (.const i)
  have test (u b : ℕ) : PrimrecPred (fun a : Fin 3 → ℕ => H u (a 0) (a 2) = 1 ∧ a 1 = b) :=
    (Primrec.eq.comp (H_pr.comp (.pair (.const u) ((coord 0).pair (coord 2)))) (.const 1)).and
      (Primrec.eq.comp (coord 1) (.const b))
  obtain ⟨r,hr⟩ := (PRScheme.tuple_iff _).mpr
    (Primrec.ite ((test e 0).or (test d 1)) (.const 1) (.const (0 : ℕ)))
  exact ⟨r,fun a => by rw [hr]; dsimp only; split <;> simp_all⟩

theorem graph : Spec.graph := by
  intro e d hd
  refine ⟨first_iff hd, ?_⟩
  obtain ⟨r,hr⟩ := scheme e d
  have eq : first e d = C03_02.search (n := 1) (k := 1) r := by
    funext x b
    apply propext
    rw [first_iff hd,memW,memW]
    unfold C03_02.search
    simp only [hr]
    change _ ↔ ∃ w : Fin 1 → ℕ, (H e (x 0) (w 0) = 1 ∧ b = 0) ∨
      (H d (x 0) (w 0) = 1 ∧ b = 1)
    constructor
    · rintro (⟨⟨s,h⟩,hb⟩ | ⟨⟨s,h⟩,hb⟩)
      · exact ⟨fun _ => s,.inl ⟨h,hb⟩⟩
      · exact ⟨fun _ => s,.inr ⟨h,hb⟩⟩
    · rintro ⟨w, (⟨h,hb⟩ | ⟨h,hb⟩)⟩
      · exact .inl ⟨⟨w 0,h⟩,hb⟩
      · exact .inr ⟨⟨w 0,h⟩,hb⟩
  rw [eq]
  apply C03_02.certificates 1 1 r
  intro x y z
  rw [← eq,first_iff hd,first_iff hd]
  have hn : x 0 ∈ W e → x 0 ∈ W d → False := fun he => Set.disjoint_left.mp hd he
  grind

open private N laws injN en prove from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.QFinite
open private substAt from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.LeastGraph

private def zeroOutput (g : F) : F :=
  .ex 0 (g.conj (.equal (v 0) (numeral 0)))

private theorem closed {g : F} {n b : ℕ} (hf : ∀ i ∈ g.fv, i ≤ 1)
    (h : Derives (Q []) (LeastGraph.instanceAt g 0 (fun _ => n) b))
    {M : Type} [(lang []).Structure M] [Nonempty M]
    (hm : Hilbert.Models (Q []) M) (ρ : ℕ → M) :
    sat ρ ((zeroOutput g).inst 1 (numeral n)) ↔ 0 = b := by
  let a := fun _ : ℕ => n
  have u := Hilbert.sound h M hm ρ
  change ∀ x, sat (update ρ 0 x) (equivalent (g.subst (update (numeral ∘ a) 0 (v 0)))
    (.equal (v 0) (numeral b))) at u
  have z := (equivSat _ _ _).mp (u (N M 0))
  rw [eqn, ev, update_self, en] at z
  have sub := substAt g (update ρ 0 (N M 0)) a 0
  rw [update_self] at sub
  have agree : sat (update (update ρ 1 (N M n)) 0 (N M 0)) g ↔
      sat (update (N M ∘ a) 0 (N M 0)) g := by
    apply FOL.SubProof.dep
    intro i hi
    have := hf i hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simp [a]
  simp only [instn,en,zeroOutput,exn,conjn,eqn,ev,update_self]
  constructor
  · rintro ⟨m,hg,rfl⟩
    exact injN (laws hm) (z.mp (sub.mpr (agree.mp hg)))
  · intro hb
    exact ⟨_, agree.mpr (sub.mp (z.mpr (congrArg (N M) hb))),rfl⟩

theorem separation : Spec.separation := by
  rintro _ _ ⟨e,rfl⟩ ⟨d,rfl⟩ hd
  obtain ⟨eq,g,_,hf,_,hp⟩ := graph e d hd
  refine ⟨zeroOutput g,?_,?_⟩
  · intro i hi
    rw [zeroOutput,fvEx,fvConj] at hi
    have h := hf i (hi.2.resolve_right (by
      simp [Formula.fv,Formula.toFOL,FOL.Formula.fv,v,numeral,zero,hi.1]))
    exact Nat.le_antisymm h (Nat.pos_of_ne_zero hi.1)
  · intro n
    constructor
    · intro h
      have p := hp (fun _ => n) 0 ((eq _ _).mpr (.inl ⟨h,rfl⟩))
      exact prove fun _ _ _ hm ρ => (closed hf p hm ρ).mpr rfl
    · intro h
      have p := hp (fun _ => n) 1 ((eq _ _).mpr (.inr ⟨h,rfl⟩))
      exact prove fun _ _ _ hm ρ u => Nat.zero_ne_one ((closed hf p hm ρ).mp u)

end PC2D1.FND05.QSeparation
