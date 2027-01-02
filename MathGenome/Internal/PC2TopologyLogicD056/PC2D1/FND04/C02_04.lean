import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.C02_04
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.C02_03
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.C02_01

namespace PC2D1.FND04.Beta
open PC2D1.FND04.Binding Residual

private theorem closeApp (x d : Nat) (p q : T) :
    close x d (B p q) = B (close x d p) (close x d q) := by
  simp only [B, close]
  congr 1
  funext i
  split <;> simp [visible]

private theorem instApp (u : T) (d : Nat) (p q : T) :
    inst u d (B p q) = B (inst u d p) (inst u d q) := by
  simp only [B, inst]
  congr 1
  funext i
  split <;> simp [visible]

private theorem closeFresh (p : T) (x d : Nat) (h : ¬ p.FV ((),x)) :
    close x d p = p := by
  induction p generalizing d with
  | free y =>
    obtain ⟨⟨⟩,y⟩ := y
    simp [Ptr.FV, Ptr.freeLeaves] at h
    simp [close, Ne.symm h]
  | bound => rfl
  | node _ _ _ _ _ ih =>
    simp only [close]
    congr 1
    funext i
    exact ih i _ (fun e => h (child_mem e))

private theorem contract (x : Nat) (m a n : Lam)
    (h : inst (P a) 0 (close x 0 (P m)) = P n) :
    Step (.app (.abs x m) a) n :=
  .alpha (Eq.refl _) (.root x m a) ((single m x a).symm.trans h)

private def diagonal (f : Lam) (x : Nat) :=
  Lam.abs x (.app f (.app (.var x) (.var x)))

private def body := Lam.app (diagonal (.var 0) 1) (diagonal (.var 0) 1)

theorem uniformFixedPoint : FixedPointExpected.uniform := by
  refine ⟨.abs 0 body, rfl, ?_⟩
  intro f
  obtain ⟨x,hx,_⟩ := fresh (P f) (P f)
  refine ⟨x,hx,?_⟩
  let D := diagonal f x
  have s : Step (.app (.abs 0 body) f) (.app D D) := by
    apply contract
    rw [show inst (P f) 0 (close 0 0 (P body)) = (P body).graft (env (upd Lam.var 0 f)) from
      singleAux _ [] (AlphaProof.wellScoped body.raw) 0 f]
    simp only [body,D,diagonal,pb,pa,pv,closeApp,ga,gb,closeFresh _ _ _ hx]
    simp [v,close,Ptr.graft,env,upd]
  have t : Step (.app D D) (.app f (.app D D)) := by
    apply contract x (.app f (.app (.var x) (.var x))) D
    simp only [pb,pv,closeApp,closeFresh _ _ _ hx,instApp,
      stable (P f) [] (AlphaProof.wellScoped f.raw) 0 (Nat.le_refl _) (P D)]
    simp [v,close,inst]
  exact ⟨s,t,churchRosser.mpr ⟨_,Star.tail (Star.tail (Star.refl (Eq.refl _)) s) t,
    Star.tail (Star.refl (Eq.refl _)) (.right s)⟩⟩

private theorem noFreeStep {m n : Lam} (s : Step m n) (y : Nat) (h : P m = v y) :
    False := by
  induction s with
  | alpha e _ _ ih => exact ih ((show P _ = P _ from e).symm.trans h)
  | _ => simp only [pb,pa] at h; cases h

theorem normalFormAndDivergence : FixedPointExpected.divergence := by
  intro x y h
  let d := Lam.abs x (.app (.var x) (.var x))
  let Ω := Lam.app d d
  let k := Lam.abs x (.var y)
  have loop : Step Ω Ω := by
    apply contract x (.app (.var x) (.var x)) d
    change _ = P (.app d d)
    simp only [pb,pv,closeApp,instApp]
    simp [v,close,inst]
  have root : Step (.app k Ω) (.var y) := by
    apply contract x (.var y) Ω
    simp [v,close,inst,Ne.symm h]
  have ny : Normal (.var y) := fun _ s => noFreeStep s y rfl
  refine ⟨loop,root,ny,?_,fun _ => Ω,rfl,fun _ => ⟨loop,.right loop⟩⟩
  intro n hn nn
  exact normalUnique (churchRosser.mpr (confluence hn (Star.tail (Star.refl (Eq.refl _)) root))) nn ny

end PC2D1.FND04.Beta
