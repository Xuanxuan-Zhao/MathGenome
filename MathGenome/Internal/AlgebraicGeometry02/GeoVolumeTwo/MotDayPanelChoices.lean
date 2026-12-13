import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotDayPanelChoices
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotDayPanelInvariant

/-!
# Simultaneous choices on the skeleta of the arity nerve

A section of the space of choices gives a single diagram. Its restrictions to
the old skeleton and the new simplices determine its restriction to the next
skeleton, including on all degeneracies of the attaching simplices.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial
noncomputable section
universe u v

namespace GeoVolumeTwo.MotDay.Restriction
open SSet

namespace PanelChoices
variable {X Y A H : SSet.{v}} {d : ℕ}

/-- Any simplex of the new skeleton, including a degeneracy, is
either old or obtained by pulling back a new cell. -/
lemma casesOnLayer {m : SimplexCategoryᵒᵖ} (z : (X.skeleton (d+1)).toSSet.obj m) :
    (∃ y, (Subcomplex.homOfLE (X.skeleton.monotone (Nat.le_succ d))).app m y = z) ∨
    ∃ (c : X.nonDegenerate d) (y : Δ[d].obj m), (attach c).app m y = z := by
  obtain ⟨z,h⟩ := z
  rw [X.skeleton_succ] at h
  rcases h with h|h
  · exact Or.inl ⟨⟨_,h⟩,rfl⟩
  right
  simp only [Subfunctor.iSup_obj,Set.mem_iUnion] at h
  obtain ⟨c,hc⟩ := h
  obtain ⟨α,e⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).mp hc
  exact ⟨c,stdSimplex.objEquiv.symm α,Subtype.ext e⟩

/-- Propagate a simplex test across *any* gluing of the prescribed family.
The test may inspect a whole simplex of the chosen map in any degree. -/
lemma propagate {m : SimplexCategoryᵒᵖ} (P : A.obj m → X.obj m → Y.obj m → Prop)
    (s : A ⊗ (X.skeleton d).toSSet ⟶ Y) (t : X.nonDegenerate d → (A ⊗ Δ[d] ⟶ Y))
    (hs : ∀ a y, P a y.val (s.app m (a,y)))
    (ht : ∀ c a y, P a ((SSet.yonedaEquiv.symm c.val).app m y) ((t c).app m (a,y)))
    (z : A ⊗ (X.skeleton (d+1)).toSSet ⟶ Y)
    (old : (A ◁ Subcomplex.homOfLE (X.skeleton.monotone (Nat.le_succ d))) ≫ z = s)
    (new : ∀ c, (A ◁ attach c) ≫ z = t c) :
    ∀ a y, P a y.val (z.app m (a,y)) := by
  intro a y
  rcases casesOnLayer y with ⟨u,rfl⟩|⟨c,u,rfl⟩
  · rw [← old] at hs
    exact hs a u
  · have e := ht c a u
    rw [← new c] at e
    exact e

lemma propagateHorn (i : H ⟶ A) (k : H ⊗ X ⟶ Y)
    (s : A ⊗ (X.skeleton d).toSSet ⟶ Y) (t : X.nonDegenerate d → (A ⊗ Δ[d] ⟶ Y))
    (hs : (i ▷ (X.skeleton d).toSSet) ≫ s = (H ◁ (X.skeleton d).ι) ≫ k)
    (ht : ∀ c, (i ▷ Δ[d]) ≫ t c = (H ◁ SSet.yonedaEquiv.symm c.val) ≫ k)
    (z : A ⊗ (X.skeleton (d+1)).toSSet ⟶ Y)
    (old : (A ◁ Subcomplex.homOfLE (X.skeleton.monotone (Nat.le_succ d))) ≫ z = s)
    (new : ∀ c, (A ◁ attach c) ≫ z = t c) :
    (i ▷ (X.skeleton (d+1)).toSSet) ≫ z = (H ◁ (X.skeleton (d+1)).ι) ≫ k := by
  ext m w
  obtain ⟨h,y⟩ := w
  rcases casesOnLayer y with ⟨u,rfl⟩|⟨c,u,rfl⟩
  · rw [← old] at hs
    exact congrArg (fun g => g.app m (show (H ⊗ (X.skeleton d).toSSet).obj m from (h,u))) hs
  · have e := ht c
    rw [← new c] at e
    exact congrArg (fun g => g.app m (show (H ⊗ Δ[d]).obj m from (h,u))) e

lemma propagateLabels (P : (A ⊗ X).obj (Opposite.op ⦋1⦌) → Y _⦋1⦌ → Prop)
    (s : A ⊗ (X.skeleton d).toSSet ⟶ Y) (t : X.nonDegenerate d → (A ⊗ Δ[d] ⟶ Y))
    (hs : ∀ w, P ((A ◁ (X.skeleton d).ι).app _ w) (s.app _ w))
    (ht : ∀ c w, P ((A ◁ SSet.yonedaEquiv.symm c.val).app _ w) ((t c).app _ w))
    (z : A ⊗ (X.skeleton (d+1)).toSSet ⟶ Y)
    (old : (A ◁ Subcomplex.homOfLE (X.skeleton.monotone (Nat.le_succ d))) ≫ z = s)
    (new : ∀ c, (A ◁ attach c) ≫ z = t c) :
    ∀ w, P ((A ◁ (X.skeleton (d+1)).ι).app _ w) (z.app _ w) :=
  fun w => propagate (m := Opposite.op ⦋1⦌) (fun a x => P (a,x)) s t
    (fun a y => hs (a,y)) (fun c a y => ht c (a,y)) z old new w.1 w.2

/-- A map agreeing with a global diagram on both parts of the attachment is
its restriction to the whole next skeleton. -/
lemma gluing_eq (H : A ⊗ X ⟶ Y) {n : ℕ}
    (z : A ⊗ (X.skeleton (n+1)).toSSet ⟶ Y)
    (old : (A ◁ Subcomplex.homOfLE (X.skeleton.monotone (Nat.le_succ n))) ≫ z =
      (A ◁ (X.skeleton n).ι) ≫ H)
    (new : ∀ c : X.nonDegenerate n, (A ◁ attach c) ≫ z =
      (A ◁ SSet.yonedaEquiv.symm c.val) ≫ H) :
    z = (A ◁ (X.skeleton (n+1)).ι) ≫ H := by
  ext m w
  exact propagate (m := m) (fun a x y => y = H.app m (a,x))
    ((A ◁ (X.skeleton n).ι) ≫ H) (fun c => (A ◁ SSet.yonedaEquiv.symm c.val) ≫ H)
    (fun _ _ => rfl) (fun _ _ _ => rfl) z old new w.1 w.2

end PanelChoices

open Mot Mot.Day Transitions

/-- Pull the diagram of the invariant back along a simplicial section.
Using just this diagram for all the choices fixes their common faces. -/
theorem panelChoices : Expected.panelChoices.{u,v} := by
  intro X hX hs F e he y hr hf hd G q j f hq hj hw hc hg hfree hmulti
    E hp hE x p hmodel k kj kx B L
  obtain ⟨Z, π, h, hornEq, unary, fill⟩ :=
    panelInvariant.{u,v} X hs F e he y hr hf hd G q j f hq hj hw hc hg hfree hmulti
      E hp hE x p hmodel k kj kx
  obtain ⟨σ, hσ⟩ := MotMappingCore.Pointwise.skeletalLift π (𝟙 B) (by
    intro n c a ha
    rw [Category.comp_id] at ha ⊢
    exact fill n c a ha)
  let H := (Δ[2] ◁ σ) ≫ h
  have Hhorn : (Λ[2,0].ι ▷ B) ≫ H = k := by
    unfold H
    rw [← whisker_exchange_assoc, hornEq, ← whiskerLeft_comp_assoc, hσ,
      whiskerLeft_id, Category.id_comp]
  -- Fix all stages and cells by restricting the same diagram, so the choices
  -- agree on every shared face regardless of which inputs a map discards.
  refine ⟨fun d s => s = (Δ[2] ◁ (L d).ι) ≫ H, ⟨_, rfl⟩, ?_, ?_, ?_⟩
  · rintro d s rfl
    rw [← whisker_exchange_assoc, Hhorn]
  · rintro s rfl
    let a : Vertex B := nerveEquiv.symm ⟨1⟩
    have ha : π.app _ (σ.app _ a) = a :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hσ _) a
    dsimp only [H]
    rw [lift_whiskerLeft_assoc, SSet.const_comp, lift_whiskerLeft_assoc, SSet.const_comp]
    exact unary (σ.app _ a) ha
  · rintro d s rfl
    refine ⟨fun c => (Δ[2] ◁ SSet.yonedaEquiv.symm c.val) ≫ H, ?_, ?_, ?_⟩
    · intro c
      rfl
    · intro c
      rw [← whisker_exchange_assoc, Hhorn]
    · intro z old new
      exact PanelChoices.gluing_eq H z old new

end GeoVolumeTwo.MotDay.Restriction
