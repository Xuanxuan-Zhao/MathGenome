import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.DerivedHom
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.D03_01
import MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.Model.DerivedAdjunction

open CategoryTheory HomotopicalAlgebra DerivedFormalization.Model
open Specs.JointFoundations.FND08.DerivedHom

namespace JointFoundations.FND08.DerivedHom
universe v₁ v₂ u₁ u₂

theorem quillen_iff_right :
    Specs.JointFoundations.FND08.DerivedHom.quillen_iff_right.{v₁,v₂,u₁,u₂} := by
  intro C D _ _ _ _ L U adj
  exact isQuillen_iff_right adj

/-- Two surjections with identical fibers induce a unique matching of their values. -/
private theorem descend {A B E : Type*} (p : A → B) (q : A → E)
    (hp : Function.Surjective p) (hq : Function.Surjective q)
    (he : ∀ x y, p x = p y ↔ q x = q y) :
    ∃ H : B ≃ E, ∀ x, H (p x) = q x := by
  choose s hs using hp
  have eq (x : A) : q (s (p x)) = q x := (he _ _).mp (hs _)
  refine ⟨Equiv.ofBijective (fun b => q (s b)) ⟨?_, ?_⟩, eq⟩
  · intro b b' h
    exact (hs b).symm.trans (((he _ _).mpr h).trans (hs b'))
  · intro e
    obtain ⟨x, rfl⟩ := hq e
    exact ⟨p x, eq x⟩

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [ModelCategory C] [ModelCategory D]

private theorem representatives (r : Replacement C) {A B : C}
    [IsCofibrant A] [IsFibrant B] {S T : BifibrantObject.HoCat C}
    (a : S ≅ r.localization.obj A) (b : T ≅ r.localization.obj B) :
    Function.Surjective (fun f : A ⟶ B => a.hom ≫ r.localization.map f ≫ b.inv) ∧
    ∀ f g : A ⟶ B, a.hom ≫ r.localization.map f ≫ b.inv =
      a.hom ≫ r.localization.map g ≫ b.inv ↔ LeftHomotopic f g := by
  obtain ⟨φ, hφ⟩ := D03_01.naturalHom r
  obtain ⟨hb, hm, _⟩ := hφ A B
  let e := (Equiv.ofBijective _ hb).trans (a.symm.homCongr b.symm)
  have he (f : A ⟶ B) : e (LeftHomotopyClass.mk f) =
      a.hom ≫ r.localization.map f ≫ b.inv :=
    congrArg (fun k => a.hom ≫ k ≫ b.inv) (hm f)
  constructor
  · intro k
    obtain ⟨x, rfl⟩ := e.surjective k
    obtain ⟨f, rfl⟩ := x.mk_surjective
    exact ⟨f, (he f).symm⟩
  · intro f g
    rw [← he, ← he, e.injective.eq_iff, leftHomotopyClass_mk_eq_iff]

variable {L : C ⥤ D} {U : D ⥤ C} {adj : L ⊣ U}
  {c : Replacement C} {d : Replacement D}
  {F : BifibrantObject.HoCat C ⥤ BifibrantObject.HoCat D}
  {G : BifibrantObject.HoCat D ⥤ BifibrantObject.HoCat C}

private theorem assemble (h : IsQuillen adj)
    (a : c.localization ⋙ F ≅ (c.Q ⋙ L) ⋙ d.localization)
    (b : d.localization ⋙ G ≅ (d.R ⋙ U) ⋙ c.localization)
    (P : c.Q ⋙ c.localization ≅ c.localization)
    (I : d.localization ≅ d.R ⋙ d.localization)
    (hp : ∀ X, P.hom.app X = c.localization.map (c.p.app X))
    (hi : ∀ Y, I.hom.app Y = d.localization.map (d.i.app Y)) :
    Nonempty (Data adj c d) := by
  let l (X : C) (Y : D) (f : L.obj (c.Q.obj X) ⟶ d.R.obj Y) :
      F.obj (c.localization.obj X) ⟶ d.localization.obj Y :=
    a.hom.app X ≫ d.localization.map f ≫ I.inv.app Y
  let r (X : C) (Y : D) (g : c.Q.obj X ⟶ U.obj (d.R.obj Y)) :
      c.localization.obj X ⟶ G.obj (d.localization.obj Y) :=
    P.inv.app X ≫ c.localization.map g ≫ b.inv.app Y
  have hl (X : C) (Y : D) : Function.Surjective (l X Y) ∧
      ∀ f g, l X Y f = l X Y g ↔ LeftHomotopic f g := by
    have := h.isCofibrant_obj (c.cofibrant X)
    have := d.fibrant Y
    exact representatives d (A := L.obj (c.Q.obj X)) (B := d.R.obj Y) (a.app X) (I.app Y)
  have matchHom (X : C) (Y : D) :
      ∃ H : (F.obj (c.localization.obj X) ⟶ d.localization.obj Y) ≃
        (c.localization.obj X ⟶ G.obj (d.localization.obj Y)),
        ∀ f, H (l X Y f) = r X Y (adj.homEquiv _ _ f) := by
    have := c.cofibrant X
    have := d.fibrant Y
    have := h.isFibrant_obj (d.fibrant Y)
    have hr := representatives c (A := c.Q.obj X) (B := U.obj (d.R.obj Y))
      (P.app X).symm (b.app Y)
    refine descend _ _ (hl X Y).1 (hr.1.comp (adj.homEquiv _ _).surjective) ?_
    intro f g
    exact ((hl X Y).2 f g).trans ((h.homEquiv_leftHomotopic_iff f g).trans (hr.2 _ _).symm)
  choose H formula using matchHom
  refine ⟨⟨F, G, a, b, P, I, hp, hi, H, ?_, formula,
    fun X Y => (hl X Y).1, fun X Y => (hl X Y).2⟩⟩
  intro X' X Y Y' u v k
  obtain ⟨f, rfl⟩ := (hl X Y).1 k
  have left : F.map (c.localization.map u) ≫ l X Y f ≫ d.localization.map v =
      l X' Y' (L.map (c.Q.map u) ≫ f ≫ d.R.map v) := by
    simp only [l, Functor.map_comp, Category.assoc]
    have ha := a.hom.naturality_assoc u (d.localization.map f ≫ I.inv.app Y ≫ d.localization.map v)
    have hv := I.inv.naturality v
    simp only [Functor.comp_map] at ha hv ⊢
    rw [ha, ← hv]
  change H X' Y' (_ ≫ l X Y f ≫ _) = _ ≫ H X Y (l X Y f) ≫ _
  rw [left, formula, formula, adj.homEquiv_naturality_left, adj.homEquiv_naturality_right]
  have right (g : c.Q.obj X ⟶ U.obj (d.R.obj Y)) :
      r X' Y' (c.Q.map u ≫ g ≫ U.map (d.R.map v)) =
        c.localization.map u ≫ r X Y g ≫ G.map (d.localization.map v) := by
    simp only [r, Functor.map_comp, Category.assoc]
    have hu := P.inv.naturality_assoc u (c.localization.map g ≫ b.inv.app Y ≫ G.map (d.localization.map v))
    have hb := b.inv.naturality v
    simp only [Functor.comp_map] at hu hb ⊢
    rw [hu, ← hb]
  exact right _

theorem derivedHom : Specs.JointFoundations.FND08.DerivedHom.derivedHom.{v₁,v₂,u₁,u₂} := by
  intro C D _ _ _ _ L U adj h c d
  have hc := (D03_01.localization c).1
  have hd := (D03_01.localization d).1
  have hl : (weakEquivalences C).IsInvertedBy ((c.Q ⋙ L) ⋙ d.localization) :=
    fun _ _ f hf => (D03_01.localization d).2 _ |>.mpr
      (h.map_cofibrantReplacement_weakEquivalence c f hf)
  have hr : (weakEquivalences D).IsInvertedBy ((d.R ⋙ U) ⋙ c.localization) :=
    fun _ _ f hf => (D03_01.localization c).2 _ |>.mpr
      (h.map_fibrantReplacement_weakEquivalence d f hf)
  let P : c.Q ⋙ c.localization ≅ c.localization :=
    NatIso.ofComponents (fun X => Localization.isoOfHom c.localization (weakEquivalences C)
      (c.p.app X) (c.trivialFibration X).2) (by
        intro X X' u
        change c.localization.map (c.Q.map u) ≫ c.localization.map (c.p.app X') =
          c.localization.map (c.p.app X) ≫ c.localization.map u
        rw [← Functor.map_comp, ← Functor.map_comp, c.p.naturality, Functor.id_map])
  let I : d.localization ≅ d.R ⋙ d.localization :=
    NatIso.ofComponents (fun Y => Localization.isoOfHom d.localization (weakEquivalences D)
      (d.i.app Y) (d.trivialCofibration Y).2) (by
        intro Y Y' v
        change d.localization.map v ≫ d.localization.map (d.i.app Y') =
          d.localization.map (d.i.app Y) ≫ d.localization.map (d.R.map v)
        rw [← Functor.map_comp, ← Functor.map_comp, ← d.i.naturality, Functor.id_map])
  exact assemble h (Localization.fac _ hl c.localization) (Localization.fac _ hr d.localization)
    P I (fun _ => rfl) (fun _ => rfl)

end JointFoundations.FND08.DerivedHom
