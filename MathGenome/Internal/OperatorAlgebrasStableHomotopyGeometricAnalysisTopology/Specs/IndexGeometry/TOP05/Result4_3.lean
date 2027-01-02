import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result2_1
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomRing
import Mathlib.CategoryTheory.Monoidal.Mon

noncomputable section
open CategoryTheory MonoidalCategory HomotopicalAlgebra JointGeometry.Spectra.Specs
open scoped OnePoint unitInterval
open JointTopology.Bundles.Grass JointTopology.Bundles.Frames
namespace IndexGeometry.TOP05.ThomSpectra
open OrthogonalSpec OrthogonalComparison ConvolutionSpec ThomLevels ThomRingSpec
open IndexGeometry.TOP05.Sequential
set_option maxHeartbeats 1000000
abbrev H := orthWeak.{0}.Localization
abbrev C := Sp.{0}
abbrev Q := orthQ.{0}
abbrev U := SequentialSpectrum.{0}
abbrev L := localizeSpectrum.{0}

section
variable [MonoidalCategory H] [SymmetricCategory H]

/-- Represent the actual stable groups by graded spheres. The degree
addition maps use ordered sphere coordinates. -/
structure Grading where
  S : ℤ → H
  zero : S 0 ≅ 𝟙_ H
  add : ∀ i j, S (i+j) ≅ S i ⊗ S j
  pi : ℤ → H ⥤ AddCommGrpCat.{0}
  computes : ∀ i, Q ⋙ pi i ≅ restriction ⋙ stableGroupFunctor i
  rep : ∀ i X, ((pi i).obj X) ≃ (S i ⟶ X)
  natural : ∀ i {X Y} (f : X ⟶ Y) x, rep i Y ((pi i).map f x) = rep i X x ≫ f
  assoc : ∀ i j k, (add (i+j) k).hom ≫ (add i j).hom ▷ S k ≫ (α_ _ _ _).hom =
    eqToHom (congrArg S (add_assoc i j k)) ≫ (add i (j+k)).hom ≫ S i ◁ (add j k).hom
  left : ∀ i, (add 0 i).hom ≫ zero.hom ▷ S i ≫ (λ_ _).hom = eqToHom (congrArg S (zero_add i))
  right : ∀ i, (add i 0).hom ≫ S i ◁ zero.hom ≫ (ρ_ _).hom = eqToHom (congrArg S (add_zero i))

/-- Stable external products for arbitrary spectrum labels, including
suspension spectra. The middle interchange puts the normal factors first.
The laws use the representing spheres to compare different orders and
parenthesizations of degrees. The twist of the two spheres accounts for
the graded symmetry. -/
structure HomologyProducts (G : Grading) (M : H) (m : MonObj M) where
  pair : ∀ (i j : ℤ) (X Y : H), (G.pi i).obj (M ⊗ X) →+
    ((G.pi j).obj (M ⊗ Y) →+ (G.pi (i+j)).obj (M ⊗ (X ⊗ Y)))
  one : (G.pi 0).obj (M ⊗ 𝟙_ H)
  formula : ∀ i j X Y x y,
    G.rep (i+j) _ (pair i j X Y x y) = (G.add i j).hom ≫
      (G.rep i _ x ⊗ₘ G.rep j _ y) ≫ tensorμ M X M Y ≫ m.mul ▷ (X ⊗ Y)
  unit : G.rep 0 _ one ≫ (ρ_ M).hom = G.zero.hom ≫ m.one
  natural : ∀ i j {X X' Y Y' : H} (f : X ⟶ X') (g : Y ⟶ Y') x y,
    (G.pi (i+j)).map (M ◁ (f ⊗ₘ g)) (pair i j X Y x y) =
      pair i j X' Y' ((G.pi i).map (M ◁ f) x) ((G.pi j).map (M ◁ g) y)
  assoc : ∀ i j k X Y Z x y z,
    G.rep (i+j+k) _ (pair (i+j) k (X ⊗ Y) Z (pair i j X Y x y) z) ≫
      M ◁ (α_ X Y Z).hom =
    eqToHom (congrArg G.S (add_assoc i j k)) ≫
      G.rep (i+(j+k)) _ (pair i (j+k) X (Y ⊗ Z) x (pair j k Y Z y z))
  left : ∀ i X x, G.rep (0+i) _ (pair 0 i (𝟙_ H) X one x) ≫ M ◁ (λ_ X).hom =
    eqToHom (congrArg G.S (zero_add i)) ≫ G.rep i _ x
  right : ∀ i X x, G.rep (i+0) _ (pair i 0 X (𝟙_ H) x one) ≫ M ◁ (ρ_ X).hom =
    eqToHom (congrArg G.S (add_zero i)) ≫ G.rep i _ x
  symmetry : ∀ i j X Y x y,
    G.rep (i+j) _ (pair i j X Y x y) ≫ M ◁ (β_ X Y).hom =
    (G.add i j).hom ≫ (β_ (G.S i) (G.S j)).hom ≫ (G.add j i).inv ≫
      G.rep (j+i) _ (pair j i Y X y x)

def products (G : Grading) (M : H) (m : MonObj M) : Prop :=
  Nonempty (HomologyProducts G M m)
end

/-- The generator of a free spectrum in degree n, in both presentations.
The map between the two presentations is the stable comparison on generators. -/
structure Generator [ModelCategory C] (E : U) (n : ℕ) where
  F : CofibrantObject C
  P : U
  gen : BasedMap (E.obj.stage n) (P.obj.stage n)
  universal : ∀ (Z : U) (f : BasedMap (E.obj.stage n) (Z.obj.stage n)),
    ∃! g : P ⟶ Z, ∀ x, g.hom.level n (gen x) = f x
  includeLevel : P ⟶ E
  eval : ∀ x, includeLevel.hom.level n (gen x) = x
  compare : P ⟶ restrict F.obj
  weak : stableEquivalences compare
  orthFree : ∀ (Z : C) (f : BasedMap (E.obj.stage n) (Z.val.level n)),
    ∃! g : F.obj ⟶ Z, ∀ x, (show OrthogonalSpec.Map _ _ from g).level n
      (compare.hom.level n (gen x)) = f x

section
variable [ModelCategory C] [MonoidalCategory C] [SymmetricCategory C]
  [(cofibrantObjects C).IsMonoidal] [MonoidalCategory H] [SymmetricCategory H]
  [(CofibrantObject.ι ⋙ Q).Braided]
abbrev D := CofibrantObject.ι ⋙ Q

structure Presentation where
  day : ∀ X Y : C, Day X Y (X ⊗ Y)
  sphere : ∀ n, homSpace.{0} 0 n ≃ₜ (𝟙_ C).val.level n
  base : ∀ n, sphere n ⟨∞⟩ = ((𝟙_ C).val.level n).point
  action : ∀ m n (j : J m n) k, (𝟙_ C).val.act j (sphere m ⟨k⟩) = sphere n ⟨compose j k⟩
  induced : ∀ {A B X Y : C} (i : A ⟶ B) (j : X ⟶ Y),
    PushoutProductSpec.induced (day A X) (day B Y) i j (i ⊗ₘ j)
  weak : weakEquivalences C = orthWeak
  cof : cofibrations C = LevelSpec.cof LevelSpec.orth
  res : H ≌ StableHomotopyCategory.{0}
  iso : Q ⋙ res.functor ≅ restriction ⋙ L

/-- Identify the structural isomorphisms of the chosen smash product in
the same coordinates used to evaluate the Thom block maps. -/
def Presentation.coherent (B : Presentation) : Prop :=
  (∀ a b c, ∃ j : J (a+(b+c)) (a+b+c),
    (∀ (x : V a) (y : V b) (z : V c), realizes j (joinV x (joinV y z)) (joinV (joinV x y) z)) ∧
    ∀ (X Y Z : C) x y z,
      (show OrthogonalSpec.Map _ _ from (α_ X Y Z).hom).level _
        ((B.day (X ⊗ Y) Z).p _ c ((B.day X Y).p a b x y) z) =
      (X ⊗ Y ⊗ Z).val.act j ((B.day X (Y ⊗ Z)).p a _ x ((B.day Y Z).p b c y z))) ∧
  (∀ a b, ∃ j : J (b+a) (a+b),
    (∀ (x : V b) (y : V a), realizes j (joinV x y) (joinV y x)) ∧
    ∀ (X Y : C) x y,
      (show OrthogonalSpec.Map _ _ from (β_ X Y).hom).level _
        ((B.day X Y).p a b x y) = (Y ⊗ X).val.act j ((B.day Y X).p b a y x)) ∧
  ∀ a, ∃ (l : J a (0+a)) (r : J a (a+0)),
    (∀ x, realizes l x (joinV (0 : V 0) x) ∧ realizes r x (joinV x (0 : V 0))) ∧
    ∀ (X : C) x,
      (show OrthogonalSpec.Map _ _ from (λ_ X).hom).level _
        ((B.day _ X).p 0 a (B.sphere 0 ⟨unit 0⟩) x) = X.val.act l x ∧
      (show OrthogonalSpec.Map _ _ from (ρ_ X).hom).level _
        ((B.day X _).p a 0 x (B.sphere 0 ⟨unit 0⟩)) = X.val.act r x

def point {E : U} {n : ℕ} (g : Generator E n) (x : E.obj.stage n) : g.F.obj.val.level n :=
  g.compare.hom.level n (g.gen x)

variable {K : Type} [RCLike K] {T : ℕ → ℕ → Type} [∀ r N, TopologicalSpace (T r N)]
  {ev : ∀ r N, Frame K r N × Std K r → T r N}

/-- Restrict the derived multiplication to every pair of desuspended
Thom levels. The comparison equation in the sequential localization fixes
the stage maps into M, so they cannot be chosen to be zero. -/
def realization (B : Presentation) (G : Grading)
    {A : Tower K T ev} (R : ThomRingSpec.Ring A) (E : U) (n : ℕ → ℕ)
    (levels : ∀ r, E.obj.stage (n r) = A.level r) : Prop :=
  ∃ (M : H) (e : B.res.functor.obj M ≅ L.obj E) (m : MonObj M)
    (g : ∀ r, Generator E (n r)) (a : ∀ r, Q.obj (g r).F.obj ⟶ M),
    (∀ r, L.map (g r).compare ≫ (B.iso.app (g r).F.obj).inv ≫
      B.res.functor.map (a r) ≫ e.hom = L.map (g r).includeLevel) ∧
    (β_ M M).hom ≫ m.mul = m.mul ∧ products G M m ∧
    (∃ u : 𝟙_ C ⟶ (g 0).F.obj,
      HEq ((show OrthogonalSpec.Map _ _ from u).level 0 (B.sphere 0 ⟨unit 0⟩))
        (point (g 0) (cast (congrArg (fun X : BasedSpace.{0} => ↥X) (levels 0).symm)
          (R.η 0 (OnePoint.some 0)))) ∧
      m.one = Functor.LaxMonoidal.ε D ≫ Q.map u ≫ a 0) ∧
    ∀ r s, ∃ b : (g r).F.obj ⊗ (g s).F.obj ⟶ (g (r+s)).F.obj,
      (∀ x y, HEq ((show OrthogonalSpec.Map _ _ from b).level (n r+n s)
        ((B.day _ _).p _ _ (point (g r) x) (point (g s) y)))
        (point (g (r+s)) (cast (congrArg (fun X : BasedSpace.{0} => ↥X) (levels (r+s)).symm)
          (R.mul r s (cast (congrArg (fun X : BasedSpace.{0} => ↥X) (levels r)) x)
            (cast (congrArg (fun X : BasedSpace.{0} => ↥X) (levels s)) y))))) ∧
      (a r ⊗ₘ a s) ≫ m.mul = Functor.LaxMonoidal.μ D (g r).F (g s).F ≫ Q.map b ≫ a (r+s)

def realCase (B : Presentation) (G : Grading)
    (T : ℕ → ℕ → Type) [∀ r N, TopologicalSpace (T r N)]
    (ev : ∀ r N, Frame ℝ r N × Std ℝ r → T r N) : Prop :=
  ∃ (w : Tower ℝ T ev) (R : ThomRingSpec.Ring w)
    (d : ∀ r, BasedMap (suspension (w.level r)) (w.level (r+1))),
    w.finiteReduction ∧ w.blocks ∧ ThomRingSpec.comparison R ∧
    (∀ r (t : I), t ≠ 0 → t ≠ 1 → ∀ x,
      d r (suspMk _ t x) = shift R r (chart t) x) ∧
    realization B G R ⟨⟨w.level,d⟩,w.cg⟩ id (fun _ => rfl)

def complexCase (B : Presentation) (G : Grading) : Prop :=
  ∃ (A : Utower) (R : ThomRingSpec.Ring A)
    (d : ∀ r, BasedMap (suspension (suspension (A.level r))) (A.level (r+1)))
    (E : U), A.finiteReduction ∧ A.blocks ∧ ThomRingSpec.comparison R ∧ swapHomotopy R ∧
    (∀ r (t u : I), t ≠ 0 → t ≠ 1 → u ≠ 0 → u ≠ 1 → ∀ x,
      d r (suspMk _ t (suspMk _ u x)) = shift R r ⟨chart t, chart u⟩ x) ∧
    ∃ h : interleaves A.level d E,
      realization B G R E (fun r => 2*r) (fun r => (h r).1)
end

def result : Prop :=
  evenComparison.{0} ∧ evenSigns ∧
  ∃ (_ : ModelCategory C) (_ : MonoidalCategory C) (_ : SymmetricCategory C)
    (_ : (cofibrantObjects C).IsMonoidal) (_ : MonoidalCategory H) (_ : SymmetricCategory H)
    (_ : (CofibrantObject.ι ⋙ Q).Braided) (B : Presentation) (G : Grading),
    B.coherent ∧ realCase B G Ototal (fun _ _ => evaluate) ∧
    realCase B G SOtotal (fun _ _ => evaluateOriented) ∧ complexCase B G
end IndexGeometry.TOP05.ThomSpectra
