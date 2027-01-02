import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.D04_13
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.CTLOps
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.MuDual
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.MuIteration
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.MuLimit

namespace PC2D1.FND04.CTL
open Paths Mu CTLOps
universe u

theorem closed (a : State) (x : Var) : (translate a x).Closed := by
  unfold Formula.Closed
  induction a generalizing x <;> simp [translate, eu, eg, fv_dual, Formula.fv, *]

section
variable (M : Modal.Model.{u}) (hs : Serial M.toFrame)
include hs

private theorem denEU (x : Var) (a b : Formula) (P Q : Set M.W)
    (ha : ∀ τ, den M a τ = P) (hb : ∀ τ, den M b τ = Q) (ρ : Env M) :
    den M (eu x a b) ρ = SomePath M.toFrame (UntilOn P Q) := by
  rw [exUntil _ hs]
  have e : bodyOp M (.disj b (.conj a (.dia (.var x)))) ρ x =
      untilOp M.toFrame P Q := by
    apply OrderHom.ext
    funext S
    change den M b (update M ρ x S) ∪
      (den M a (update M ρ x S) ∩ dia M (update M ρ x S x)) = Q ∪ (P ∩ dia M S)
    rw [ha, hb, show update M ρ x S x = S by simp [update]]
  rw [← e]
  rfl

private theorem denEG (x : Var) (a : Formula) (P : Set M.W)
    (ha : ∀ τ, den M a τ = P) (ρ : Env M) :
    den M (eg x a) ρ = SomePath M.toFrame (AlwaysOn P) := by
  rw [exAlways _ hs]
  have e : bodyOp M (.conj a (.dia (.var x))) ρ x =
      alwaysOp M.toFrame P := by
    apply OrderHom.ext
    funext S
    change den M a (update M ρ x S) ∩ dia M (update M ρ x S x) = P ∩ dia M S
    rw [ha, show update M ρ x S x = S by simp [update]]
  rw [← e]
  rfl

omit hs in
private theorem complement {a : Formula} (h : a.dual.Closed) (ρ : Env M) :
    den M a.dual ρ = (den M a ρ)ᶜ := by
  unfold Formula.Closed at h
  rw [fv_dual] at h
  exact den_dual M a ρ ρ (by simp [h])

omit hs in
private theorem negated (a : State) (x : Var)
    (ha : ∀ τ, den M (translate a x) τ = truth M a) (ρ : Env M) :
    den M (translate a x).dual ρ = (truth M a)ᶜ := by
  rw [complement M (closed (.neg a) x), ha]

theorem correct (a : State) (x : Var) (ρ : Env M) :
    den M (translate a x) ρ = truth M a := by
  induction a generalizing x ρ with
  | atom | bot | top => rfl
  | neg a ih => exact negated M a x (ih x) ρ
  | conj a b ha hb | disj a b ha hb => simp only [translate, den, ha, hb, truth]
  | exX a ih => rw [translate, den, ih, truth, exNext _ hs]; rfl
  | allX a ih => rw [translate, den, ih, truth, allNext _ hs]; rfl
  | exU a b ha hb => exact denEU M hs x _ _ _ _ (ha (x+1)) (hb (x+1)) ρ
  | exG a ha => exact denEG M hs x _ _ (ha (x+1)) ρ
  | allG a ha =>
    have h := closed (.allG a) x
    rw [translate] at h ⊢
    rw [complement M h, denEU M hs x _ _ Set.univ _ (fun _ => rfl)
      (negated M a _ (ha (x+1))), truth, ← complAllAlways _ hs, compl_compl]
  | allU a b ha hb =>
    have h := closed (.allU a b) x
    have p := negated M a _ (ha (x+1))
    have q := negated M b _ (hb (x+1))
    rw [translate] at h ⊢
    rw [complement M h, den, denEG M hs x _ _ q,
      denEU M hs x _ _ _ ((truth M a)ᶜ ∩ (truth M b)ᶜ) q
        (by intro τ; rw [den, p, q]), truth, ← complAllUntil _ hs, compl_compl]
end

theorem branchingTime : Expected.branchingTime.{u} :=
  ⟨fun a x => ⟨closed a x, fun M hs => correct M hs a x⟩,
    binder_iteration, mu_union, MuLimit.limitExample⟩

end PC2D1.FND04.CTL
