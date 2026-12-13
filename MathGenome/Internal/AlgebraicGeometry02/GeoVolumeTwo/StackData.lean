import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.StackData

universe u v w
noncomputable section
namespace GeoVolumeTwo.StackData

abbrev System := @GeoVolumeTwo.Stacks.System.{u,v,w}
abbrev product := @GeoVolumeTwo.Stacks.System.product.{u,v,w}
abbrev StackFor := @GeoVolumeTwo.Stacks.System.StackFor.{u,v,w}
abbrev Fppf := @GeoVolumeTwo.Stacks.System.Fppf.{u,v,w}
abbrev Fpqc := @GeoVolumeTwo.Stacks.System.Fpqc.{u,v,w}
abbrev Space := @GeoVolumeTwo.Stacks.Space.{u,w}
abbrev SpaceDiagonal := @GeoVolumeTwo.Stacks.System.SpaceDiagonal.{u,v,w}
abbrev Atlas := @GeoVolumeTwo.Stacks.System.Atlas.{u,v,w}
abbrev Algebraic := @GeoVolumeTwo.Stacks.System.Algebraic.{u,v,w}
abbrev DM := @GeoVolumeTwo.Stacks.System.DM.{u,v,w}
abbrev Bundle := @GeoVolumeTwo.Stacks.Bundle.{u}
abbrev Principal := @GeoVolumeTwo.Stacks.Bundle.Principal.{u}
abbrev Pair := @GeoVolumeTwo.Stacks.Pair.{u}
abbrev Object := @GeoVolumeTwo.Stacks.Object.{u}
abbrev Arrow := @GeoVolumeTwo.Stacks.Object.Arrow.{u}
abbrev scheme := @GeoVolumeTwo.Stacks.Object.scheme.{u}
abbrev quotientSystem := @GeoVolumeTwo.Stacks.quotientSystem.{u}
abbrev trivialPair := @GeoVolumeTwo.Stacks.trivialPair.{u}
abbrev trivialAtlas := @GeoVolumeTwo.Stacks.trivialAtlas.{u}

end GeoVolumeTwo.StackData

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.Obj
namespace GeoVolumeTwo.Stacks.Object
variable {S : Scheme.{u}} {G X : Over S} [GrpObj G] [ModObj G X]
  {T V : Over S} (x : Object G X T)

abbrev base := pullback.fst x.along x.data.π
abbrev proj := pullback.snd x.along x.data.π

lemma square : x.proj ≫ x.data.π = x.base ≫ x.along := pullback.condition.symm

lemma squareAt (p : V ⟶ pullback x.along x.data.π) :
    (p ≫ x.proj) ≫ x.data.π = (p ≫ x.base) ≫ x.along := by
  simp only [Category.assoc, square]

/-- Realize a formal restriction on the scheme fibre product. -/
abbrev realizedBundle : Bundle G where
  T := T
  P := pullback x.along x.data.π
  π := x.base
  act p g := pullback.lift (p ≫ x.base) (x.data.act (p ≫ x.proj) g)
    ((x.data.over _ _).trans (x.squareAt p)).symm
  over p g := pullback.lift_fst _ _ _
  unit p := by apply pullback.hom_ext <;> simp [x.data.unit, base, proj]
  mul p g h := by apply pullback.hom_ext <;> simp [x.data.mul, base, proj]
  natural k p g := by apply pullback.hom_ext <;> simp [x.data.natural, base, proj]

lemma realizedPrincipal : x.realizedBundle.Principal := by
  let J := Descent.fppfTopologyOver S
  apply J.superset_covering _ (J.pullback_stable x.along x.data.principal)
  intro U f hf
  obtain ⟨W, k, j, ⟨s, hs, orbit⟩, eq⟩ := hf
  apply Sieve.le_generate
  change k ≫ j = f ≫ x.along at eq
  refine ⟨pullback.lift f (k ≫ s) (by rw [Category.assoc, hs, eq]), pullback.lift_fst _ _ _, ?_⟩
  intro V l p hp
  change p ≫ x.base = l ≫ f at hp
  obtain ⟨g,hg,uniq⟩ := orbit V (l ≫ k) (p ≫ x.proj) (by
    rw [x.squareAt p, hp, Category.assoc, Category.assoc, eq])
  refine ⟨g, ?_, ?_⟩
  · apply pullback.hom_ext
    · simpa [realizedBundle, base] using hp.symm
    · simpa [realizedBundle, proj] using hg
  · intro a ha
    apply uniq
    simpa [realizedBundle, proj] using congrArg (fun z => z ≫ x.proj) ha

def realized : Pair G X where
  toBundle := x.realizedBundle
  principal := x.realizedPrincipal
  uMap := x.proj ≫ x.data.uMap
  equiv p g := by
    simp [realizedBundle, proj, x.data.equiv, ← Category.assoc]


variable {x} {y z : Object G X T}
def Map.total (a : Map x y) :
    pullback x.along x.data.π ⟶ pullback y.along y.data.π :=
  pullback.lift x.base (a.app x.base x.proj x.square) (a.over _ _ _).symm

@[reassoc (attr := simp)] lemma Map.total_base (a : Map x y) :
    a.total ≫ y.base = x.base := pullback.lift_fst _ _ _

lemma Map.total_proj (a : Map x y) :
    a.total ≫ y.proj = a.app x.base x.proj x.square := pullback.lift_snd _ _ _

lemma Map.total_points (a : Map x y) (p : V ⟶ pullback x.along x.data.π) :
    (p ≫ a.total) ≫ y.proj = a.app (p ≫ x.base) (p ≫ x.proj) (x.squareAt p) := by
  rw [Category.assoc, a.total_proj, a.natural]

lemma Map.total_preserve (a : Map x y) :
    a.total ≫ y.proj ≫ y.data.uMap = x.proj ≫ x.data.uMap := by
  rw [← Category.assoc, a.total_proj, a.preserve]

lemma Map.total_action (a : Map x y) (p : V ⟶ pullback x.along x.data.π) (g : V ⟶ G) :
    x.realizedBundle.act p g ≫ a.total = y.realizedBundle.act (p ≫ a.total) g := by
  apply pullback.hom_ext
  · change _ ≫ y.base = _ ≫ y.base
    rw [Category.assoc, a.total_base, x.realizedBundle.over, y.realizedBundle.over,
      Category.assoc, a.total_base]
  · change _ ≫ y.proj = _ ≫ y.proj
    rw [a.total_points]
    simp only [realizedBundle, proj, base, pullback.lift_fst, pullback.lift_snd]
    refine (a.action (p ≫ x.base) (p ≫ x.proj) (x.squareAt p) g).trans ?_
    exact congrArg (fun q => y.data.act q g) (a.total_points p).symm

lemma Map.total_cancel (a : Map x y) (b : Map y x) (h : a.thenMap b = .refl x) :
    a.total ≫ b.total = 𝟙 _ := by
  apply pullback.hom_ext
  · change _ ≫ x.base = _ ≫ x.base
    simp
  · change _ ≫ x.proj = _ ≫ x.proj
    rw [b.total_points, Category.id_comp]
    have e := congrArg (fun c : Map x x => c.app x.base x.proj x.square) h
    simpa only [a.total_base, a.total_proj] using
      (show b.app x.base (a.app x.base x.proj x.square) (a.over _ _ _) = x.proj from e)

/-- The natural equivariant bijection is a scheme isomorphism over T. -/
def Arrow.schemeIso (a : Arrow x y) : x.scheme ≅ y.scheme where
  hom := Over.homMk a.hom.total a.hom.total_base
  inv := Over.homMk a.inv.total a.inv.total_base
  hom_inv_id := Over.OverMorphism.ext (a.hom.total_cancel a.inv a.left)
  inv_hom_id := Over.OverMorphism.ext (a.inv.total_cancel a.hom a.right)

lemma Map.total_injective : Function.Injective (Map.total (x := x) (y := y)) := by
  intro a b hab
  apply Map.ext
  intro W h p e
  have q := (a.total_points (pullback.lift h p e.symm)).symm.trans
    ((congrArg (fun c => (pullback.lift h p e.symm ≫ c) ≫ y.proj) hab).trans
      (b.total_points (pullback.lift h p e.symm)))
  simpa only [base, proj, pullback.lift_fst, pullback.lift_snd] using q

variable (m : pullback x.along x.data.π ⟶ pullback y.along y.data.π)
  (hm : m ≫ y.base = x.base)
  (ha : ∀ {W : Over S} (p : W ⟶ pullback x.along x.data.π) (g : W ⟶ G),
    x.realizedBundle.act p g ≫ m = y.realizedBundle.act (p ≫ m) g)
  (hu : m ≫ y.proj ≫ y.data.uMap = x.proj ≫ x.data.uMap)
include hm ha hu in
lemma Map.exists_total : ∃ a : Map x y, a.total = m := by
  let a : Map x y := {
    app := fun h p e => pullback.lift h p e.symm ≫ m ≫ y.proj
    over := by
      intro W h p e
      simp only [Category.assoc, y.square, ← Category.assoc m y.base, hm]
      simp [base]
    natural := by
      intro W Z k h p e
      rw [← Category.assoc]
      congr 1
      apply pullback.hom_ext <;> simp
    action := by
      intro W h p e g
      have q := congrArg (fun r => r ≫ y.proj) (ha (pullback.lift h p e.symm) g)
      simpa [realizedBundle, base, proj] using q
    preserve := by
      intro W h p e
      simp only [Category.assoc, hu]
      simp [proj] }
  refine ⟨a, ?_⟩
  apply pullback.hom_ext
  · exact a.total_base.trans hm.symm
  · rw [show pullback.snd y.along y.data.π = y.proj from rfl, a.total_proj]
    have e : pullback.lift x.base x.proj x.square.symm = 𝟙 _ := by
      apply pullback.hom_ext <;> simp [base, proj]
    simp only [a, e, Category.id_comp]


lemma Map.total_comp (a : Map x y) (b : Map y z) :
    (a.thenMap b).total = a.total ≫ b.total := by
  apply pullback.hom_ext
  · change _ ≫ z.base = _ ≫ z.base
    simp
  · change _ ≫ z.proj = _ ≫ z.proj
    rw [Map.total_proj, b.total_points]
    simp only [a.total_base, a.total_proj]
    rfl

lemma Map.total_id (t : Object G X T) : (Map.refl t).total = 𝟙 _ := by
  apply pullback.hom_ext
  · exact (Map.refl t).total_base.trans (Category.id_comp _).symm
  · exact (Map.refl t).total_proj.trans (Category.id_comp _).symm

def Arrow.ofMaps (a : Map x y) (b : Map y x)
    (l : a.total ≫ b.total = 𝟙 _) (r : b.total ≫ a.total = 𝟙 _) : Arrow x y :=
  ⟨a, b, Map.total_injective ((a.total_comp b).trans (l.trans (Map.total_id x).symm)),
    Map.total_injective ((b.total_comp a).trans (r.trans (Map.total_id y).symm))⟩

end GeoVolumeTwo.Stacks.Object
