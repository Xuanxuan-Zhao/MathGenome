import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.Models

/-! The compactly generated mapping-path model for a pullback of spaces. -/

noncomputable section

open CategoryTheory
open scoped unitInterval Topology
open P202Specs.Topology (UnitCube CubeBoundary)

universe u

namespace KTheoryFoundations.PathPullbackSpec

open TopologyModelSpec (kification compactlyGeneratedProduct IsWeakEquivalence)

abbrev subspace {A B Z : TopCat.{u}} (f : A ⟶ Z) (g : B ⟶ Z) : TopCat.{u} :=
  TopCat.of {p : A × B × C(I, Z) // p.2.2 0 = f p.1 ∧ p.2.2 1 = g p.2.1}

abbrev space {A B Z : TopCat.{u}} (f : A ⟶ Z) (g : B ⟶ Z) : TopCat.{u} :=
  kification (subspace f g)

private theorem compactTest (Y : TopCat.{u}) (S : CompHaus.{u}) (g : C(S, Y)) :
    Continuous[S.toTop.str, (kification Y).str] g := by
  let eval : (Σ i : (T : CompHaus.{u}) × C(T, Y), i.1) → Y :=
    fun ⟨⟨_, f⟩, x⟩ ↦ f x
  change Continuous[_, TopologicalSpace.coinduced eval inferInstance]
    (eval ∘ Sigma.mk ⟨S, g⟩)
  have h : Continuous[_, TopologicalSpace.coinduced eval inferInstance] eval :=
    continuous_coinduced_rng
  exact @Continuous.comp _ _ _ _ _ (TopologicalSpace.coinduced eval inferInstance) _ _
    h continuous_sigmaMk

private theorem coarsen (X : TopCat.{u}) :
    Continuous[(kification X).str, X.str] (id : X → X) :=
  (@continuous_from_compactlyGenerated.{u} X X X.str X.str id) fun _ g ↦ g.continuous

private theorem kify (X Y : TopCat.{u}) (f : X → Y) (hf : Continuous f) :
    Continuous[(kification X).str, (kification Y).str] f :=
  @continuous_from_compactlyGenerated.{u} X Y X.str (kification Y).str f
    fun S g ↦ compactTest Y S ⟨f ∘ g, hf.comp g.continuous⟩

def map {A B Z A' B' Z' : TopCat.{u}}
    {f : A ⟶ Z} {g : B ⟶ Z} {f' : A' ⟶ Z'} {g' : B' ⟶ Z'}
    (a : A ⟶ A') (b : B ⟶ B') (z : Z ⟶ Z')
    (hf : f ≫ z = a ≫ f') (hg : g ≫ z = b ≫ g') : space f g ⟶ space f' g' :=
  @TopCat.ofHom _ _ (space f g).str (space f' g').str ⟨fun p ↦ ⟨(a p.val.1, b p.val.2.1, z.hom.comp p.val.2.2),
    (congrArg z p.property.1).trans (congrArg (fun h : A ⟶ Z' ↦ h p.val.1) hf),
    (congrArg z p.property.2).trans (congrArg (fun h : B ⟶ Z' ↦ h p.val.2.1) hg)⟩, by
    apply kify (subspace f g) (subspace f' g')
    exact ((a.hom.continuous.comp continuous_fst).prodMk
      ((b.hom.continuous.comp (continuous_fst.comp continuous_snd)).prodMk
        (z.hom.continuous_postcomp.comp (continuous_snd.comp continuous_snd)))).comp
        continuous_subtype_val |>.subtype_mk _⟩

def fst (Z R : TopCat.{u}) : compactlyGeneratedProduct Z R ⟶ Z :=
  @TopCat.ofHom _ _ (compactlyGeneratedProduct Z R).str Z.str
    ⟨Prod.fst, (@continuous_fst Z R Z.str R.str).comp (coarsen (TopCat.of (Z × R)))⟩

def projectedProduct (Z R L : TopCat.{u}) :
    space (fst Z R) (fst Z L) ⟶ compactlyGeneratedProduct R (compactlyGeneratedProduct Z L) :=
  @TopCat.ofHom _ _ (space (fst Z R) (fst Z L)).str
    (compactlyGeneratedProduct R (compactlyGeneratedProduct Z L)).str
    ⟨fun p ↦ (p.val.1.2, p.val.1.1, p.val.2.1.2), by
    let X := subspace (fst Z R) (fst Z L)
    have ha : Continuous (fun p : X ↦ p.val.1) :=
      continuous_fst.comp continuous_subtype_val
    have hb : Continuous (fun p : X ↦ p.val.2.1) :=
      (continuous_fst.comp continuous_snd).comp continuous_subtype_val
    have ha' := (coarsen (TopCat.of (Z × R))).comp ha
    have hb' := (coarsen (TopCat.of (Z × L))).comp hb
    have hr := (continuous_snd.comp ha').comp (coarsen X)
    have hmid := kify X (TopCat.of (Z × L)) _
      ((continuous_fst.comp ha').prodMk (continuous_snd.comp hb'))
    refine @continuous_from_compactlyGenerated.{u} X _ X.str
      (compactlyGeneratedProduct R (compactlyGeneratedProduct Z L)).str _ (fun S k ↦ ?_)
    let k' : C(S, kification X) := ⟨k, compactTest X S k⟩
    exact compactTest (TopCat.of (R × compactlyGeneratedProduct Z L)) S
      ⟨_, (hr.prodMk hmid).comp k'.continuous⟩⟩

def mapCoordinates : Prop :=
  ∀ {A B Z A' B' Z' : TopCat.{u}}
    {f : A ⟶ Z} {g : B ⟶ Z} {f' : A' ⟶ Z'} {g' : B' ⟶ Z'}
    (a : A ⟶ A') (b : B ⟶ B') (z : Z ⟶ Z')
    (hf : f ≫ z = a ≫ f') (hg : g ≫ z = b ≫ g') (p : space f g),
    (map a b z hf hg p).val = (a p.val.1, b p.val.2.1, z.hom.comp p.val.2.2)

def mapIdentity : Prop :=
  ∀ {A B Z : TopCat.{u}} (f : A ⟶ Z) (g : B ⟶ Z),
    map (f := f) (g := g) (f' := f) (g' := g) (𝟙 A) (𝟙 B) (𝟙 Z)
      (by simp) (by simp) = 𝟙 (space f g)

def mapComposition : Prop :=
  ∀ {A B Z A' B' Z' A'' B'' Z'' : TopCat.{u}}
    {f : A ⟶ Z} {g : B ⟶ Z} {f' : A' ⟶ Z'} {g' : B' ⟶ Z'}
    {f'' : A'' ⟶ Z''} {g'' : B'' ⟶ Z''}
    (a : A ⟶ A') (b : B ⟶ B') (z : Z ⟶ Z')
    (a' : A' ⟶ A'') (b' : B' ⟶ B'') (z' : Z' ⟶ Z'')
    (hf : f ≫ z = a ≫ f') (hg : g ≫ z = b ≫ g')
    (hf' : f' ≫ z' = a' ≫ f'') (hg' : g' ≫ z' = b' ≫ g''),
    map a b z hf hg ≫ map a' b' z' hf' hg' =
      map (a ≫ a') (b ≫ b') (z ≫ z')
        (by rw [← Category.assoc, hf, Category.assoc, hf', Category.assoc])
        (by rw [← Category.assoc, hg, Category.assoc, hg', Category.assoc])

def projectedProductCoordinates : Prop :=
  ∀ (Z R L : TopCat.{u}) (p : space (fst Z R) (fst Z L)),
    projectedProduct Z R L p = (p.val.1.2, p.val.1.1, p.val.2.1.2)

def projectedProductWeakEquivalence : Prop :=
  ∀ Z R L : TopCat.{u}, IsWeakEquivalence (projectedProduct Z R L).hom

def mapHasRelativeCubeLifting : Prop :=
  ∀ {A B Z A' B' Z' : TopCat.{u}}
    {f : A ⟶ Z} {g : B ⟶ Z} {f' : A' ⟶ Z'} {g' : B' ⟶ Z'}
    (a : A ⟶ A') (b : B ⟶ B') (z : Z ⟶ Z')
    (hf : f ≫ z = a ≫ f') (hg : g ≫ z = b ≫ g'),
    (∀ (n : ℕ) (u : C(↥(CubeBoundary n), A)) (v : C(UnitCube n, A')),
      (∀ x : CubeBoundary n, a (u x) = v x) →
      ∃ w : C(UnitCube n, A), (∀ x : CubeBoundary n, w x = u x) ∧
        Nonempty (v.HomotopyRel (a.hom.comp w) (CubeBoundary n))) →
    (∀ (n : ℕ) (u : C(↥(CubeBoundary n), B)) (v : C(UnitCube n, B')),
      (∀ x : CubeBoundary n, b (u x) = v x) →
      ∃ w : C(UnitCube n, B), (∀ x : CubeBoundary n, w x = u x) ∧
        Nonempty (v.HomotopyRel (b.hom.comp w) (CubeBoundary n))) →
    (∀ (n : ℕ) (u : C(↥(CubeBoundary n), Z)) (v : C(UnitCube n, Z')),
      (∀ x : CubeBoundary n, z (u x) = v x) →
      ∃ w : C(UnitCube n, Z), (∀ x : CubeBoundary n, w x = u x) ∧
        Nonempty (v.HomotopyRel (z.hom.comp w) (CubeBoundary n))) →
    ∀ (n : ℕ) (u : C(↥(CubeBoundary n), space f g))
        (v : C(UnitCube n, space f' g')),
      (∀ x : CubeBoundary n, map a b z hf hg (u x) = v x) →
      ∃ w : C(UnitCube n, space f g), (∀ x : CubeBoundary n, w x = u x) ∧
        Nonempty (v.HomotopyRel ((map a b z hf hg).hom.comp w) (CubeBoundary n))

open Lean in
def spaceType := type_of% (@space)
open Lean in
def mapType := type_of% (@map)
open Lean in
def fstType := type_of% (@fst)
open Lean in
def projectedProductType := type_of% (@projectedProduct)

end KTheoryFoundations.PathPullbackSpec
