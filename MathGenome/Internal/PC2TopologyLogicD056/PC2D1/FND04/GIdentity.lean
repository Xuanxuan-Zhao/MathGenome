import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.GIdentity

open CategoryTheory PC2D1.FND04.GContext
universe u
namespace PC2D1.FND04.GIdentity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000
variable {G H : Context.{u}} {A : Family G}

theorem action : Expected.action.{u} := by
  intro G A a b
  exact ⟨act_id a b, fun f g p => act_comp a b f g p⟩

theorem step_refl (a : Section A) (x : G) :
    step a ((incl a).obj x) = 𝟙 ((incl a).obj x) := by
  apply pathExt a
  change (Grothendieck.ι (cats A) x).map (𝟙 (a.obj x)) =
    𝟙 ((Grothendieck.ι (cats A) x).obj (a.obj x))
  exact (Grothendieck.ι (cats A) x).map_id _

theorem natural : Expected.natural.{u} := by
  intro G A a
  exact ⟨rfl, step_refl a, fun w => (comparison a).naturality w⟩

theorem transport : Expected.transport.{u} := by
  intro G A a D d
  exact ⟨fun _ => rfl, fun _ => rfl⟩

theorem push_id (d : Section A) : push (B := A) (C := A) (𝟙 (cats A)) d = d := by
  have e : graph (push (B := A) (C := A) (𝟙 (cats A)) d) = graph d := by
    change graph d ⋙ Grothendieck.map (𝟙 (cats A)) = graph d
    rw [Grothendieck.map_id_eq]
    rfl
  exact eq_of_heq (Sigma.mk.inj (congrArg (split (H := G) A) e)).2

theorem push_restrict {B : Family G} (τ : cats A ⟶ cats B) (d : Section A) (s : H ⥤ G) :
    restrict (push (B := A) (C := B) τ d) s =
      push (B := reindex A s) (C := reindex B s) (Functor.whiskerLeft s τ) (restrict d s) := rfl

theorem computation : Expected.computation.{u} := by
  intro G A a D d
  unfold J elim
  rw [push_restrict]
  have e : Functor.whiskerLeft (atPath a a (reflTerm a))
      (Functor.whiskerRight (comparison a) (cats D)) =
      (𝟙 (cats (reindex D (incl a)))) := by
    apply NatTrans.ext
    funext x
    change (cats D).map (step a ((incl a).obj x)) = 𝟙 _
    rw [step_refl]
    exact (cats D).map_id ((incl a).obj x)
  rw [e]
  exact push_id d

theorem step_sub (a : Section A) (s : H ⥤ G) (z : Based (restrict a s)) :
    (baseLift a s).map (step (restrict a s) z) = step a ((baseLift a s).obj z) := by
  apply pathExt a
  apply Grothendieck.ext _ _ (s.map_id z.base.base)
  dsimp only [step, baseLift, lift, Grothendieck.pre, Grothendieck.ι]
  simp

theorem elim_sub (a : Section A) (s : H ⥤ G)
    (D : Family (Based a)) (d : Section (reindex D (incl a))) :
    restrict (elim a D d) (baseLift a s) =
      elim (restrict a s) (reindex D (baseLift a s)) (restrict d s) := by
  unfold elim
  rw [push_restrict]
  have e : Functor.whiskerLeft (baseLift a s) (Functor.whiskerRight (comparison a) (cats D)) =
      Functor.whiskerRight (comparison (restrict a s)) (cats (reindex D (baseLift a s))) := by
    apply NatTrans.ext
    funext z
    change (cats D).map (step a ((baseLift a s).obj z)) =
      (cats D).map ((baseLift a s).map (step (restrict a s) z))
    rw [step_sub]
  rw [e]
  rfl

theorem substitution : Expected.substitution.{u} := by
  intro G H A s a b
  refine ⟨rfl, rfl, rfl, step_sub a s, ?_⟩
  intro D d
  refine ⟨elim_sub a s D d, ?_⟩
  intro p
  exact congrArg (fun t : Section (reindex D (baseLift a s)) =>
    restrict t (atPath (restrict a s) (restrict b s) (restrict p s))) (elim_sub a s D d)

end
end PC2D1.FND04.GIdentity
