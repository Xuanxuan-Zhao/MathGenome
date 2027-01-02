import Mathlib.Topology.Constructions.SumProd
import Mathlib.AlgebraicTopology.ModelCategory.FundamentalLemma
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_EM_StablePreadditivity
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableExact_Biproducts
import Mathlib.CategoryTheory.Preadditive.Transfer
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCubeSphere
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.CellStructures
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result4_3
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result1_8
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomRing
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.RealThomActions
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ComplexThomModel
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result2_1
import Mathlib.CategoryTheory.Monoidal.Preadditive

noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory HomotopicalAlgebra
open JointGeometry.Spectra.Specs JointTopology.Bundles.Grass JointTopology.Bundles.Frames
open scoped OnePoint unitInterval
namespace IndexGeometry.TOP05.ThomSpectra
open OrthogonalSpec OrthogonalComparison ConvolutionSpec ThomLevels ThomRingSpec
open IndexGeometry.TOP05.Sequential
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

section
variable {V : Type*} [Category* V] [MonoidalCategory V] [SymmetricCategory V]

lemma interchange_swap (M X Y : V) :
    tensorμ M X M Y ≫ ((β_ M M).hom ⊗ₘ (β_ X Y).hom) =
      (β_ (M ⊗ X) (M ⊗ Y)).hom ≫ tensorμ M Y M X := by
  simp [tensorμ, SymmetricCategory.braiding_swap_eq_inv_braiding M Y,
    MonoidalCategory.tensorHom_def]

/-- Smashing with a commutative monoid has a lax symmetric monoidal
structure. The tensorator first exchanges the middle factors. -/
@[instance_reducible] def smashLax (M : V) (m : MonObj M) (comm : (β_ M M).hom ≫ m.mul = m.mul) :
    (tensorLeft M).LaxBraided where
  ε := (λ_ (𝟙_ V)).inv ≫ (m.one ⊗ₘ 𝟙 (𝟙_ V))
  μ X Y := tensorμ M X M Y ≫ (m.mul ⊗ₘ 𝟙 (X ⊗ Y))
  μ_natural_left := by
    intro X Y f Z
    change ((M ◁ f) ▷ (M ⊗ Z)) ≫ _ = _ ≫ M ◁ (f ▷ Z)
    rw [← id_tensorHom, tensorμ_natural_left_assoc, tensorHom_comp_tensorHom,
      Category.assoc, ← id_tensorHom M, tensorHom_comp_tensorHom]
    simp
  μ_natural_right := by
    intro X Y Z f
    change (M ⊗ Z) ◁ (M ◁ f) ≫ _ = _ ≫ M ◁ (Z ◁ f)
    rw [← id_tensorHom M, tensorμ_natural_right_assoc, tensorHom_comp_tensorHom,
      Category.assoc, ← id_tensorHom M (Z ◁ f), tensorHom_comp_tensorHom]
    simp
  associativity := by
    intro X Y Z
    change (_ ▷ (M ⊗ Z)) ≫ _ ≫ M ◁ (α_ X Y Z).hom =
      (α_ (M ⊗ X) (M ⊗ Y) (M ⊗ Z)).hom ≫ (M ⊗ X) ◁ _ ≫ _
    rw [comp_whiskerRight_assoc,whiskerLeft_comp_assoc,Category.assoc,tensorμ_natural_left_assoc,
      tensorμ_natural_right_assoc,← id_tensorHom M,
      tensorHom_comp_tensorHom,tensorHom_comp_tensorHom,tensorHom_comp_tensorHom]
    simp only [id_whiskerRight,whiskerLeft_id,Category.comp_id,Category.id_comp,m.mul_assoc]
    rw [← Category.comp_id (α_ X Y Z).hom,← tensorHom_comp_tensorHom (α_ M M M).hom (α_ X Y Z).hom
      ((M ◁ m.mul) ≫ m.mul) (𝟙 _),tensor_associativity_assoc]
  left_unitality := by
    intro X
    change (λ_ (M ⊗ X)).hom = _ ▷ (M ⊗ X) ≫ _ ≫ M ◁ (λ_ X).hom
    rw [comp_whiskerRight_assoc,Category.assoc,tensorμ_natural_left_assoc,
      ← id_tensorHom M,tensorHom_comp_tensorHom,tensorHom_comp_tensorHom]
    simpa only [m.one_mul,id_whiskerRight,Category.id_comp,Category.comp_id] using
      tensor_left_unitality M X
  right_unitality := by
    intro X
    change (ρ_ (M ⊗ X)).hom = (M ⊗ X) ◁ _ ≫ _ ≫ M ◁ (ρ_ X).hom
    rw [whiskerLeft_comp_assoc,Category.assoc,tensorμ_natural_right_assoc,
      ← id_tensorHom M (ρ_ X).hom,tensorHom_comp_tensorHom,tensorHom_comp_tensorHom]
    simpa only [m.mul_one,whiskerLeft_id,Category.id_comp,Category.comp_id] using
      tensor_right_unitality M X
  braided := by
    intro X Y
    change (_ ≫ _) ≫ M ◁ (β_ X Y).hom = (β_ (M ⊗ X) (M ⊗ Y)).hom ≫ _ ≫ _
    rw [Category.assoc, ← Category.assoc (β_ _ _).hom,← interchange_swap,
      Category.assoc, ← id_tensorHom M,tensorHom_comp_tensorHom,tensorHom_comp_tensorHom,
      comm,Category.comp_id,Category.comp_id,Category.id_comp]
end

namespace Grading
open Functor.LaxMonoidal
variable [MonoidalCategory H] [SymmetricCategory H] (G : Grading)
  (F : H ⥤ H) [F.LaxBraided]

def cross (i j : ℤ) (X Y : H) (x : G.S i ⟶ F.obj X) (y : G.S j ⟶ F.obj Y) :
    G.S (i+j) ⟶ F.obj (X ⊗ Y) :=
  (G.add i j).hom ≫ (x ⊗ₘ y) ≫ μ F X Y

variable {i j k : ℤ} {X X' Y Y' Z : H}

lemma cross_natural (f : X ⟶ X') (g : Y ⟶ Y') (x : G.S i ⟶ F.obj X) (y : G.S j ⟶ F.obj Y) :
    G.cross F i j X Y x y ≫ F.map (f ⊗ₘ g) =
    G.cross F i j X' Y' (x ≫ F.map f) (y ≫ F.map g) := by
  simp only [cross,Category.assoc,← tensorHom_comp_tensorHom,μ_natural]

lemma cross_assoc (x : G.S i ⟶ F.obj X) (y : G.S j ⟶ F.obj Y) (z : G.S k ⟶ F.obj Z) :
    G.cross F (i+j) k (X ⊗ Y) Z (G.cross F i j X Y x y) z ≫ F.map (α_ X Y Z).hom =
    eqToHom (congrArg G.S (add_assoc i j k)) ≫
      G.cross F i (j+k) X (Y ⊗ Z) x (G.cross F j k Y Z y z) := by
  unfold cross
  rw [← whiskerRight_comp_tensorHom_assoc,← tensorHom_comp_whiskerRight_assoc,
      ← whiskerLeft_comp_tensorHom_assoc,← tensorHom_comp_whiskerLeft_assoc]
  simp only [Category.assoc,associativity,associator_naturality_assoc]
  slice_lhs 1 3 => rw [G.assoc]
  simp only [Category.assoc]

lemma cross_left (x : G.S i ⟶ F.obj X) :
    G.cross F 0 i (𝟙_ H) X (G.zero.hom ≫ ε F) x ≫ F.map (λ_ X).hom =
    eqToHom (congrArg G.S (zero_add i)) ≫ x := by
  unfold cross
  rw [← whiskerRight_comp_tensorHom_assoc]
  simp only [Category.assoc,← tensorUnit_whiskerLeft_comp_leftUnitor_hom,
    leftUnitor_naturality,← G.left]

lemma cross_right (x : G.S i ⟶ F.obj X) :
    G.cross F i 0 X (𝟙_ H) x (G.zero.hom ≫ ε F) ≫ F.map (ρ_ X).hom =
    eqToHom (congrArg G.S (add_zero i)) ≫ x := by
  unfold cross
  rw [← whiskerLeft_comp_tensorHom_assoc]
  simp only [Category.assoc,← whiskerRight_tensorUnit_comp_rightUnitor_hom,
    rightUnitor_naturality,← G.right]

lemma cross_symmetry (x : G.S i ⟶ F.obj X) (y : G.S j ⟶ F.obj Y) :
    G.cross F i j X Y x y ≫ F.map (β_ X Y).hom =
    (G.add i j).hom ≫ (β_ (G.S i) (G.S j)).hom ≫ (G.add j i).inv ≫
      G.cross F j i Y X y x := by
  simp only [cross,Category.assoc,Functor.LaxBraided.braided,
    BraidedCategory.braiding_naturality_assoc,Iso.inv_hom_id_assoc]

end Grading

theorem stableGroups (i : ℤ) :
    ∃ F : H ⥤ AddCommGrpCat.{0}, Nonempty (Q ⋙ F ≅ restriction ⋙ stableGroupFunctor i) := by
  have h : orthWeak.{0}.IsInvertedBy (restriction ⋙ stableGroupFunctor i) :=
    fun _ _ _ w => w i
  exact ⟨Localization.lift _ h Q, ⟨Localization.fac _ h Q⟩⟩

section
variable [MonoidalCategory H] [SymmetricCategory H] (G : Grading)
  [Preadditive H] [HasBinaryBiproducts H]

omit [SymmetricCategory H] [HasBinaryBiproducts H] in
lemma rep_zero (i : ℤ) (X : H) : G.rep i X 0 = 0 := by
  simpa using G.natural i (0 : X ⟶ X) 0

omit [SymmetricCategory H] in
/-- Addition in a represented functor to abelian groups is determined by
the two projections of the biproduct and its fold map. -/
lemma rep_add (i : ℤ) (X : H) (x y : (G.pi i).obj X) :
    G.rep i X (x + y) = G.rep i X x + G.rep i X y := by
  let P := X ⊞ X
  let a : P ⟶ X := biprod.fst
  let b : P ⟶ X := biprod.snd
  let c : P ⟶ X := biprod.desc (𝟙 X) (𝟙 X)
  let z := (G.pi i).map (biprod.inl : X ⟶ P) x + (G.pi i).map (biprod.inr : X ⟶ P) y
  have h (f : P ⟶ X) : G.rep i P z ≫ f =
      G.rep i X ((G.pi i).map (biprod.inl ≫ f) x + (G.pi i).map (biprod.inr ≫ f) y) := by
    rw [← G.natural]
    simp only [z,map_add,Functor.map_comp]
    rfl
  have hz (t : (G.pi i).obj X) : (G.pi i).map (0 : X ⟶ X) t = 0 := by
    apply (G.rep i X).injective
    rw [G.natural,comp_zero,rep_zero]
  have ha : G.rep i P z ≫ a = G.rep i X x := by
    simpa [a,hz] using h a
  have hb : G.rep i P z ≫ b = G.rep i X y := by
    simpa [b,hz] using h b
  have hc : G.rep i P z ≫ c = G.rep i X (x+y) := by
    simpa [c] using h c
  rw [← hc, ← ha, ← hb, ← Preadditive.comp_add]
  simp [c,a,b,biprod.desc_eq]

variable [MonoidalPreadditive H]

theorem bilinearProducts (M : H) (m : MonObj M) :
    ∀ (i j : ℤ) (X Y : H), ∃ p : (G.pi i).obj (M ⊗ X) →+
      ((G.pi j).obj (M ⊗ Y) →+ (G.pi (i+j)).obj (M ⊗ (X ⊗ Y))), ∀ x y,
      G.rep (i+j) _ (p x y) = (G.add i j).hom ≫
        (G.rep i _ x ⊗ₘ G.rep j _ y) ≫ tensorμ M X M Y ≫ m.mul ▷ (X ⊗ Y) := by
  intro i j X Y
  let p := fun (x : (G.pi i).obj (M ⊗ X)) (y : (G.pi j).obj (M ⊗ Y)) =>
    (G.rep (i+j) (M ⊗ X ⊗ Y)).symm ((G.add i j).hom ≫
      (G.rep i _ x ⊗ₘ G.rep j _ y) ≫ tensorμ M X M Y ≫ m.mul ▷ (X ⊗ Y))
  have hp (x y) : G.rep (i+j) _ (p x y) = (G.add i j).hom ≫
      (G.rep i _ x ⊗ₘ G.rep j _ y) ≫ tensorμ M X M Y ≫ m.mul ▷ (X ⊗ Y) :=
    Equiv.apply_symm_apply _ _
  refine ⟨{ toFun := fun x => { toFun := p x, map_zero' := ?_, map_add' := ?_ }
            map_zero' := ?_
            map_add' := ?_ },hp⟩
  · apply (G.rep (i+j) _).injective
    simp [hp,rep_zero]
  · intro y z
    apply (G.rep (i+j) _).injective
    simp only [rep_add,hp,MonoidalPreadditive.tensor_add,Preadditive.add_comp,Preadditive.comp_add]
  · ext y
    change p 0 y = 0
    apply (G.rep (i+j) _).injective
    simp [hp,rep_zero]
  · intro x z
    ext y
    change p (x+z) y = p x y + p z y
    apply (G.rep (i+j) _).injective
    simp only [rep_add,hp,MonoidalPreadditive.add_tensor,Preadditive.add_comp,Preadditive.comp_add]

open Functor.LaxMonoidal in
theorem externalProducts (M : H) (m : MonObj M) (comm : (β_ M M).hom ≫ m.mul = m.mul) :
    products G M m := by
  let : (tensorLeft M).LaxBraided := smashLax M m comm
  choose p hp using bilinearProducts G M m
  have eq (i j : ℤ) (X Y : H) (x y) :
      G.rep (i+j) _ (p i j X Y x y) =
      G.cross (tensorLeft M) i j X Y (G.rep i (M ⊗ X) x) (G.rep j (M ⊗ Y) y) := by
    rw [hp, Grading.cross]
    change _ = _ ≫ _ ≫ tensorμ M X M Y ≫ (m.mul ⊗ₘ 𝟙 (X ⊗ Y))
    rw [tensorHom_id]
  let u := (G.rep 0 (M ⊗ 𝟙_ H)).symm (G.zero.hom ≫ ε (tensorLeft M))
  have hu : G.rep 0 _ u = G.zero.hom ≫ ε (tensorLeft M) := Equiv.apply_symm_apply _ _
  refine ⟨⟨p,u,hp,?_,?_,?_,?_,?_,?_⟩⟩
  · rw [hu,Category.assoc]
    exact congrArg (G.zero.hom ≫ ·) (MonObj.one_rightUnitor (M := M))
  · intro i j X X' Y Y' f g x y
    apply (G.rep (i+j) _).injective
    rw [G.natural,eq,eq,G.natural,G.natural]
    exact G.cross_natural (tensorLeft M) f g _ _
  · intro i j k X Y Z x y z
    rw [eq,eq,eq,eq]
    exact G.cross_assoc (tensorLeft M) _ _ _
  · intro i X x
    rw [eq,hu]
    exact G.cross_left (tensorLeft M) _
  · intro i X x
    rw [eq,hu]
    exact G.cross_right (tensorLeft M) _
  · intro i j X Y x y
    rw [eq,eq]
    exact G.cross_symmetry (tensorLeft M) _ _

end

section
variable [ModelCategory C] [MonoidalCategory C] [SymmetricCategory C]
  [(cofibrantObjects C).IsMonoidal] [MonoidalCategory H] [SymmetricCategory H]
  [(CofibrantObject.ι ⋙ Q).Braided]
open Functor.LaxMonoidal

/-- Extend the point-set product to the derived tensor, with its value
specified on every pair of maps from cofibrant objects. -/
theorem descendProduct (B : Presentation) (M : C) (m : M ⊗ M ⟶ M) :
    ∃ t : Q.obj M ⊗ Q.obj M ⟶ Q.obj M,
    ∀ (X Y : CofibrantObject C) (f : X.obj ⟶ M) (g : Y.obj ⟶ M),
      (Q.map f ⊗ₘ Q.map g) ≫ t = μ D X Y ≫ Q.map ((f ⊗ₘ g) ≫ m) := by
  let A : CofibrantObject C := .mk (CofibrantObject.HoCat.resolutionObj M)
  let p : A.obj ⟶ M := CofibrantObject.HoCat.pResolutionObj M
  have w : orthWeak p := by
    rw [← B.weak]
    exact mem_weakEquivalences (CofibrantObject.HoCat.pResolutionObj M)
  have : IsIso (Q.map p) := Localization.inverts Q orthWeak p w
  have lift (X : CofibrantObject C) (f : X.obj ⟶ M) :
      ∃ l : X ⟶ A, l.hom ≫ p = f := by
    have sq : CommSq (initial.to _) (initial.to _) p f := ⟨by simp⟩
    exact ⟨CofibrantObject.homMk sq.lift,sq.fac_right⟩
  refine ⟨inv (Q.map p ⊗ₘ Q.map p) ≫ μ D A A ≫ Q.map ((p ⊗ₘ p) ≫ m),?_⟩
  intro X Y f g
  obtain ⟨l,rfl⟩ := lift X f
  obtain ⟨r,rfl⟩ := lift Y g
  rw [Q.map_comp,Q.map_comp,← tensorHom_comp_tensorHom, Category.assoc,IsIso.hom_inv_id_assoc]
  change (D.map l ⊗ₘ D.map r) ≫ _ = _
  rw [μ_natural_assoc]
  change _ ≫ Q.map (l.hom ⊗ₘ r.hom) ≫ _ = _
  rw [← Q.map_comp,← Category.assoc _ _ m,tensorHom_comp_tensorHom]

theorem descendRing (B : Presentation) (M : C) (m : MonObj M)
    (comm : (β_ M M).hom ≫ m.mul = m.mul) :
    ∃ t : MonObj (Q.obj M), t.one = ε D ≫ Q.map m.one ∧
      (β_ _ _).hom ≫ t.mul = t.mul ∧
      ∀ (X Y : CofibrantObject C) (f : X.obj ⟶ M) (g : Y.obj ⟶ M),
        (Q.map f ⊗ₘ Q.map g) ≫ t.mul = μ D X Y ≫ Q.map ((f ⊗ₘ g) ≫ m.mul) := by
  obtain ⟨t,ht⟩ := descendProduct B M m.mul
  let A : CofibrantObject C := .mk (CofibrantObject.HoCat.resolutionObj M)
  let p : A.obj ⟶ M := CofibrantObject.HoCat.pResolutionObj M
  have w : orthWeak p := by
    rw [← B.weak]
    exact mem_weakEquivalences (CofibrantObject.HoCat.pResolutionObj M)
  have : IsIso (Q.map p) := Localization.inverts Q orthWeak p w
  refine ⟨⟨ε D ≫ Q.map m.one,t,?_,?_,?_⟩,rfl,?_,ht⟩
  · apply (cancel_epi (𝟙_ H ◁ Q.map p)).mp
    rw [leftUnitor_naturality,← tensorHom_def'_assoc,← whiskerRight_comp_tensorHom_assoc,
      ht (𝟙_ _) A m.one p,tensorHom_def', Category.assoc,m.one_mul]
    change _ ≫ _ ≫ Q.map (𝟙_ C ◁ p ≫ (λ_ M).hom) = _
    rw [leftUnitor_naturality]
    change _ = (λ_ (D.obj A)).hom ≫ _
    rw [left_unitality_assoc D A,Q.map_comp]
    rfl
  · apply (cancel_epi (Q.map p ▷ 𝟙_ H)).mp
    rw [rightUnitor_naturality,← tensorHom_def_assoc,← whiskerLeft_comp_tensorHom_assoc,
      ht A (𝟙_ _) p m.one,MonoidalCategory.tensorHom_def,Category.assoc,m.mul_one]
    change _ ≫ _ ≫ Q.map (p ▷ 𝟙_ C ≫ (ρ_ M).hom) = _
    rw [rightUnitor_naturality]
    change _ = (ρ_ (D.obj A)).hom ≫ _
    rw [right_unitality_assoc D A,Q.map_comp]
    rfl
  · apply (cancel_epi ((Q.map p ⊗ₘ Q.map p) ⊗ₘ Q.map p)).mp
    rw [tensorHom_comp_whiskerRight_assoc,associator_naturality_assoc,
      tensorHom_comp_whiskerLeft_assoc,ht A A p p,← whiskerRight_comp_tensorHom_assoc,
      ← whiskerLeft_comp_tensorHom_assoc,ht (A ⊗ A) A _ p,ht A (A ⊗ A) p _]
    have eq : (((p ⊗ₘ p) ≫ m.mul) ⊗ₘ p) ≫ m.mul =
        (α_ A.obj A.obj A.obj).hom ≫ (p ⊗ₘ ((p ⊗ₘ p) ≫ m.mul)) ≫ m.mul := by
      rw [← tensorHom_comp_whiskerRight_assoc,m.mul_assoc,associator_naturality_assoc,
        tensorHom_comp_whiskerLeft_assoc]
    rw [eq,Q.map_comp (α_ _ _ _).hom]
    exact associativity_assoc D A A A _
  · change (β_ _ _).hom ≫ t = t
    apply (cancel_epi (Q.map p ⊗ₘ Q.map p)).mp
    rw [BraidedCategory.braiding_naturality_assoc,ht A A p p]
    change (β_ (D.obj A) (D.obj A)).hom ≫ _ = _
    rw [← Functor.LaxBraided.braided_assoc]
    change _ ≫ Q.map (β_ A.obj A.obj).hom ≫ _ = _
    rw [← Q.map_comp,← BraidedCategory.braiding_naturality_assoc,comm]
end

section
open P202.Cellular Set
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

lemma liftDisk (p : C(Y,Z)) (h : ∀ n, LevelSpec.lifts (LevelSpec.bd n) p)
    (n : ℕ) (a : C(Sphere n,Y)) (b : C(Disk n,Z))
    (eq : ∀ x, p (a x) = b (boundaryInclusion n x)) :
    ∃ g : C(Disk n,Y), (∀ x, g (boundaryInclusion n x) = a x) ∧ ∀ x, p (g x) = b x := by
  obtain ⟨d,hd⟩ := JointTopology.Homotopy.HCubeSphere.disk n
  let k : C((LevelSpec.bd n).src,Sphere n) :=
    ⟨fun x => ⟨(d x.val).val,(hd _).mpr x.property⟩,
      (continuous_subtype_val.comp (d.continuous.comp continuous_subtype_val)).subtype_mk _⟩
  obtain ⟨l,hl,hp⟩ := h n (a.comp k) (b.comp ⟨d,d.continuous⟩)
    (ContinuousMap.ext fun x => eq (k x))
  refine ⟨l.comp ⟨d.symm,d.symm.continuous⟩,?_,fun x => ?_⟩
  · intro x
    let t := d.symm (boundaryInclusion n x)
    have ht : d t = boundaryInclusion n x := d.apply_symm_apply _
    let z : (LevelSpec.bd n).src := ⟨t,(hd t).mp (by rw [ht]; exact x.property)⟩
    exact (DFunLike.congr_fun hl z).trans (congrArg a (Subtype.ext (congrArg (fun u : Disk n => u.val) ht)))
  · exact (DFunLike.congr_fun hp (d.symm x)).trans (congrArg b (d.apply_symm_apply _))

variable [CWStructure X]

lemma liftCW (x₀ : X) (v : Cell X 0) (hv : openCell X 0 v = {x₀})
    (p : C(Y,Z)) (h : ∀ n, LevelSpec.lifts (LevelSpec.bd n) p)
    (f : C(X,Z)) (y₀ : Y) (hy : p y₀ = f x₀) :
    ∃ g : C(X,Y), g x₀ = y₀ ∧ ∀ x, p (g x) = f x := by
  classical
  let Stage (n : ℕ) := {g : C(skeletonLT X n,Y) // ∀ x, p (g x) = f x.val}
  have step (n : ℕ) (a : Stage n) : ∃ b : Stage (n+1),
      (∀ x, b.val (oldSkeletonInclusion X n x) = a.val x) ∧
      (n = 0 → ∀ x, x.val = x₀ → b.val x = y₀) := by
    have fill (c : Cell X n) : ∃ g : C(Disk n,Y),
        (∀ z, g (boundaryInclusion n z) = a.val (attachingMap n c z)) ∧
        (∀ x, p (g x) = f (characteristic X n c x)) ∧
        (n = 0 → ∀ x, characteristic X n c x = x₀ → g x = y₀) := by
      by_cases hc : n = 0 ∧ ∃ x, characteristic X n c x = x₀
      · obtain ⟨rfl,x,hx⟩ := hc
        refine ⟨ContinuousMap.const _ y₀,fun z => ?_,fun t => ?_,fun _ _ _ => rfl⟩
        · have e : (z.val : EuclideanSpace ℝ (Fin 0)) = 0 := Subsingleton.elim _ _
          have := z.property
          simp [e] at this
        · rw [Subsingleton.elim t x,hx]; exact hy
      obtain ⟨g,hg,he⟩ := liftDisk p h n (a.val.comp (attachingMap n c))
        (f.comp (characteristic X n c)) (fun z => a.property _)
      exact ⟨g,hg,he,fun hn x hx => (hc ⟨hn,x,hx⟩).elim⟩
    choose g hg hp hz using fill
    obtain ⟨b,⟨hb,hd⟩,_⟩ := P202.Topology.attachmentPushout n a.val g hg
    have hh (x : skeletonLT X (n+1)) : p (b x) = f x.val := by
      obtain ⟨u,rfl⟩ := (CWStructure.attachment_quotient n).surjective x
      rcases u with x|⟨c,x⟩
      · exact (congrArg p (hb x)).trans (a.property _)
      · exact (congrArg p (hd c x)).trans (hp _ _)
    refine ⟨⟨b,hh⟩,hb,?_⟩
    rintro rfl x hx
    obtain ⟨z,hz'⟩ := (show x₀ ∈ openCell X 0 v by rw [hv]; exact rfl)
    have he : x = diskToSkeleton X CWStructure.boundary_lands 0 v (interiorInclusion _ z) :=
      Subtype.ext (hx.trans hz'.symm)
    exact (congrArg b he).trans ((hd _ _).trans (hz v rfl _ hz'))
  let first : Stage 0 := ⟨ContinuousMap.const _ y₀, fun x => by
    have := x.property
    simp [skeletonLT] at this⟩
  let stages : ∀ n, Stage n := Nat.rec first (fun n a => (step n a).choose)
  have agree (i j : ℕ) (hij : i ≤ j) (x : skeletonLT X i) (y : skeletonLT X j)
      (he : x.val = y.val) : (stages i).val x = (stages j).val y := by
    induction hij with
    | refl => rw [show x = y from Subtype.ext he]
    | @step j hij ih =>
      have hx : x.val ∈ skeletonLT X j := by
        obtain ⟨m,hm,hx⟩ := mem_iUnion₂.mp x.property
        exact mem_iUnion₂.mpr ⟨m,lt_of_lt_of_le hm hij,hx⟩
      let z : skeletonLT X j := ⟨_,hx⟩
      rw [show y = oldSkeletonInclusion X j z from Subtype.ext he.symm]
      exact (ih z rfl).trans ((step j (stages j)).choose_spec.1 z).symm
  have cover (x : X) : ∃ n, x ∈ skeletonLT X n := by
    obtain ⟨n,hn⟩ := mem_iUnion.mp (show x ∈ ⋃ n, ⋃ c : Cell X n, openCell X n c by
      rw [CWStructure.cover]; trivial)
    exact ⟨n+1,mem_iUnion₂.mpr ⟨n,Nat.lt_succ_self _,hn⟩⟩
  choose n hn using cover
  let g := fun x => (stages (n x)).val ⟨x,hn x⟩
  have rest (i) (x : skeletonLT X i) : g x.val = (stages i).val x := by
    rcases le_total (n x.val) i with hi|hi
    · exact agree _ _ hi ⟨_,hn _⟩ x rfl
    · exact (agree _ _ hi x ⟨_,hn _⟩ rfl).symm
  have cg : Continuous g := by
    apply (P202.Topology.continuityTest g).mpr
    intro i c
    exact ((stages (i+1)).val.continuous.comp
      ((characteristic X i c).continuous.subtype_mk
        (fun x => (diskToSkeleton X CWStructure.boundary_lands i c x).property))).congr
          (fun x => (rest _ (diskToSkeleton X CWStructure.boundary_lands i c x)).symm)
  have h₀ : x₀ ∈ skeletonLT X 1 :=
    mem_iUnion₂.mpr ⟨0,by decide,mem_iUnion.mpr ⟨v,by rw [hv]; exact rfl⟩⟩
  exact ⟨⟨g,cg⟩,(rest 1 ⟨_,h₀⟩).trans ((step 0 first).choose_spec.2 rfl _ rfl),
    fun x => (stages (n x)).property _⟩
end

section
open P202.Cellular Enriched EnrichedSpec LevelSpec LevelModel
local instance : HasColimitsOfSize.{0,0} U := seqColimits

def HasVertex (K : BasedSpace.{0}) : Prop :=
  ∃ _ : CWStructure K, ∃ c : Cell K 0, openCell K 0 c = {K.point}

lemma freeCofibrant {K : Spaces.Objects.{0}} {n : ℕ} {P : U}
    {i : BasedMap K.val (P.obj.stage n)} (hi : SeqFree P n K i)
    (hv : HasVertex K.val) : QuillenSpec.cofibrant P := by
  obtain ⟨cw,v,hv⟩ := hv
  refine ⟨_,⟨initialIsInitial⟩,initial.to P,?_⟩
  intro X Y p hp
  constructor
  intro a b sq
  have := (X.property n).1
  have := (Y.property n).1
  let u := p.hom.level n
  let f := (b.hom.level n).comp i
  have h : ∀ j, lifts (bd j) u.hom := boundaryTest.mpr ⟨hp.1 n,hp.2 n⟩
  obtain ⟨g,hg,he⟩ := liftCW K.val.point v hv u.hom h f.hom (X.obj.stage n).point
    (u.point_eq.trans f.point_eq.symm)
  obtain ⟨l,hl⟩ := (hi X).surjective ⟨g,hg⟩
  refine ⟨⟨⟨l,initialIsInitial.hom_ext _ _,?_⟩⟩⟩
  apply (hi Y).injective
  change u.comp ((l.hom.level n).comp i) = f
  exact (congrArg u.comp hl).trans (BasedMap.ext he)

lemma uniqueEval {V : Type*} {X Y : BasedSpace.{0}} (d : V → BasedMap X Y)
    (h : Function.Bijective d) (f : BasedMap X Y) : ∃! v, ∀ x, d v x = f x := by
  obtain ⟨v,hv⟩ := h.surjective f
  exact ⟨v,fun x => congrArg (fun b : BasedMap X Y => b x) hv,
    fun w hw => h.injective ((BasedMap.ext hw).trans hv.symm)⟩

theorem generatorExists [ModelCategory C]
    {E : U} {n : ℕ} (hv : HasVertex (E.obj.stage n))
    (hc : cofibrations C = cof orth) : Nonempty (Generator E n) := by
  let K : Spaces.Objects.{0} := ⟨E.obj.stage n,E.property n⟩
  obtain ⟨P,i,hi⟩ := seqExists n K
  have hP := freeCofibrant hi hv
  obtain ⟨Z,⟨hz⟩,j,hj⟩ := models.1 P hP
  have co : IsCofibrant (prolongFunctor.obj P) := by
    rw [isCofibrant_iff,cofibration_iff,hc]
    have iso := initialIsInitial.uniqueUpToIso hz
    rw [show initial.to (prolongFunctor.obj P) = iso.hom ≫ j from initialIsInitial.hom_ext _ _]
    rw [← hc] at hj ⊢
    exact (cofibrations C).comp_mem _ _ ((cofibrations C).of_isIso _) hj
  obtain ⟨k,hk⟩ := (hi E).surjective (BasedMap.id _)
  refine ⟨⟨⟨_,co⟩,P,i,fun X => uniqueEval _ (hi X),k,
    fun x => congrArg (fun f : BasedMap K.val (E.obj.stage n) => f x) hk,
    kanUnit P,Quillen.unitStable P hP,?_⟩⟩
  intro X f
  exact uniqueEval _ ((hi (restrict X)).comp (kanEquiv (E := P) (X := X)).bijective) f

lemma towerVertex {K : Type} [RCLike K] {T : ℕ → ℕ → Type} [∀ r N, TopologicalSpace (T r N)]
    {ev : ∀ r N, Frame K r N × Std K r → T r N} (A : Tower K T ev) (r : ℕ) :
    HasVertex (A.level r) := ⟨(A.U r).cw,A.vertex r⟩
end

section
variable [ModelCategory C]
open Enriched IndexGeometry.TOP05.Convolution
variable {E : U} {a b : ℕ}

def genMap (g : Generator E a) : BasedMap (E.obj.stage a) (g.F.obj.val.level a) :=
  (g.compare.hom.level a).comp g.gen

/-- A level pairing extends along the generators by Day convolution. -/
theorem extendPair (g : Generator E a) (h : Generator E b)
    {W Z : C} (d : Day g.F.obj h.F.obj W)
    (k : BasedMap (smash (E.obj.stage a) (E.obj.stage b)) (Z.val.level (a+b))) :
    ∃ f : W ⟶ Z, ∀ x y,
      (show OrthogonalSpec.Map _ _ from f).level (a+b) (d.p a b (point g x) (point h y)) =
        k (pairClass (X := E.obj.stage a) (Y := E.obj.stage b) x y) := by
  let X : Spaces.Objects.{0} := ⟨E.obj.stage a,E.property a⟩
  let Y : Spaces.Objects.{0} := ⟨E.obj.stage b,E.property b⟩
  obtain ⟨i,hi,_⟩ := g.orthFree (F X a) (generator X a)
  obtain ⟨j,hj,_⟩ := h.orthFree (F Y b) (generator Y b)
  let p := Convolution.pre (freePair X Y a b) i j
  let l := freeLift (K := spaceSmash X Y) (X := Z) (a := a+b) k
  refine ⟨liftPair d (postPair p l),?_⟩
  intro x y
  refine (liftP d (postPair p l) _ _ _ _).trans ?_
  change l.level _ (freePairFn X Y a b a b
    ((show OrthogonalSpec.Map _ _ from i).level a (g.compare.hom.level a (g.gen x)))
    ((show OrthogonalSpec.Map _ _ from j).level b (h.compare.hom.level b (h.gen y)))) = _
  rw [hi,hj]
  change Z.val.act (directSum (unit a) (unit b)) (k _) = _
  rw [dsUnit,Z.property.identity]
  rfl

def transport {X Y : BasedSpace.{0}} (h : X = Y) : BasedMap X Y :=
  h ▸ BasedMap.id X

omit [ModelCategory C] in
lemma transport_eval {X Y : BasedSpace.{0}} (h : X = Y) (x : X) :
    transport h x = cast (congrArg (fun A : BasedSpace.{0} => ↥A) h) x := by
  subst Y; rfl

variable {K : Type} [RCLike K] {T : ℕ → ℕ → Type} [∀ r N, TopologicalSpace (T r N)]
  {ev : ∀ r N, Frame K r N × Std K r → T r N}
  {A : Tower K T ev}

theorem blockMap (R : ThomRingSpec.Ring A) (n : ℕ → ℕ)
    (hn : ∀ r s, n (r+s) = n r + n s)
    (levels : ∀ r, E.obj.stage (n r) = A.level r)
    (g : ∀ r, Generator E (n r)) (r s : ℕ) {W : C}
    (d : Day (g r).F.obj (g s).F.obj W) :
    ∃ b : W ⟶ (g (r+s)).F.obj,
      ∀ x y, HEq ((show OrthogonalSpec.Map _ _ from b).level (n r+n s)
        (d.p _ _ (point (g r) x) (point (g s) y)))
        (point (g (r+s)) (cast (congrArg (fun X : BasedSpace.{0} => ↥X) (levels (r+s)).symm)
          (R.mul r s (cast (congrArg (fun X : BasedSpace.{0} => ↥X) (levels r)) x)
            (cast (congrArg (fun X : BasedSpace.{0} => ↥X) (levels s)) y)))) := by
  let Z := (g (r+s)).F.obj
  let k : BasedMap (smash (A.level r) (A.level s)) (A.level (r+s)) :=
    smashDesc (R.mul r s) (R.cont r s) (R.left r s) (R.right r s)
  let q := transport (congrArg Z.val.level (hn r s))
  let t := transport (congrArg₂ smash (levels r) (levels s))
  let k' := q.comp ((genMap (g (r+s))).comp ((transport (levels (r+s)).symm).comp (k.comp t)))
  obtain ⟨b,hb⟩ := extendPair (g r) (g s) (Z := Z) d k'
  refine ⟨b,fun x y => ?_⟩
  rw [hb]
  have pair {U V X Y : BasedSpace.{0}} (e : U = X) (f : V = Y) (x : U) (y : V) :
      transport (congrArg₂ smash e f) (pairClass (X := U) (Y := V) x y) =
        pairClass (X := X) (Y := Y) (transport e x) (transport f y) := by
    subst X Y; rfl
  change HEq (q (genMap _ (transport _ (k (transport _ _))))) _
  rw [pair (levels r) (levels s),transport_eval (levels r),transport_eval (levels s),transport_eval (levels (r+s)).symm]
  unfold q
  rw [transport_eval]
  exact cast_heq _ _
end

section
variable [ModelCategory C] [MonoidalCategory C]
open Enriched
variable (B : Presentation)

theorem sphereMap (X : C) (x : X.val.level 0) :
    ∃ u : 𝟙_ C ⟶ X, (show OrthogonalSpec.Map _ _ from u).level 0 (B.sphere 0 ⟨unit 0⟩) = x := by
  let f : OrthogonalSpec.Map (𝟙_ C) X := {
    level n := ⟨⟨fun z => X.val.act ((B.sphere n).symm z).down x,
      (X.property.continuous 0 n).comp
        ((Homeomorph.ulift.continuous.comp (B.sphere n).symm.continuous).prodMk continuous_const)⟩,by
          change X.val.act ((B.sphere n).symm _).down x = _
          rw [← B.base,Homeomorph.symm_apply_apply]
          exact X.property.infinity _ _ _⟩
    natural := by
      intro m n j z
      obtain ⟨⟨k⟩,rfl⟩ := (B.sphere m).surjective z
      change X.val.act ((B.sphere n).symm _).down x =
        X.val.act j (X.val.act ((B.sphere m).symm _).down x)
      rw [B.action,Homeomorph.symm_apply_apply,Homeomorph.symm_apply_apply]
      exact X.property.composition j k x }
  refine ⟨f,?_⟩
  change X.val.act ((B.sphere 0).symm _).down x = _
  rw [Homeomorph.symm_apply_apply]
  exact X.property.identity _ _

/-- Fixing the identification with the sequential spectrum determines
the maps out of all free levels uniquely. -/
theorem stageArrow {E : U} {n : ℕ} (g : Generator E n)
    {M : H} (e : B.res.functor.obj M ≅ L.obj E) :
    ∃! a : Q.obj g.F.obj ⟶ M,
      L.map g.compare ≫ (B.iso.app g.F.obj).inv ≫ B.res.functor.map a ≫ e.hom =
        L.map g.includeLevel := by
  let : L.IsLocalization stableEquivalences :=
    inferInstanceAs (stableEquivalences.{0}.Q.IsLocalization stableEquivalences)
  have : IsIso (L.map g.compare) := Localization.inverts L stableEquivalences _ g.weak
  let t := (B.iso.app g.F.obj).hom ≫ inv (L.map g.compare) ≫ L.map g.includeLevel ≫ e.inv
  refine ⟨B.res.functor.preimage t,?_,?_⟩
  · dsimp only
    rw [B.res.functor.map_preimage]
    simp [t]
  intro a ha
  apply B.res.functor.map_injective
  rw [B.res.functor.map_preimage]
  simp [t,← ha]
end

open JointGeometry.EM JointGeometry.StableExact.Biproducts

theorem additiveCategory : ∃ _ : Preadditive H, HasBinaryBiproducts H ∧ HasZeroObject H := by
  let e := stableComparison.{0}.symm
  let _ := StablePreadditivity.existsPreadditive.{0}.some
  let _ := SpectrumProducts.stableHasBinaryProducts.{0}
  have : HasBinaryProducts H :=
    hasLimitsOfShape_of_hasLimitsOfShape_createsLimitsOfShape e.functor
  have z := localizedPointIsZero.{0}
  have h := IsZero.of_full_of_faithful_of_isZero e.functor _
    (z.of_iso (e.counitIso.app _))
  let pre : Preadditive H := Preadditive.ofFullyFaithful e.fullyFaithfulFunctor
  exact ⟨pre,HasBinaryBiproducts.of_hasBinaryProducts,h.hasZeroObject⟩

section
variable [MonoidalCategory H] [SymmetricCategory H] [Preadditive H]
  [HasBinaryBiproducts H] [HasZeroObject H]
attribute [local instance] preservesBinaryBiproducts_of_preservesBinaryCoproducts

omit [MonoidalCategory H] [SymmetricCategory H] in
theorem additiveLeft (F : H ⥤ H) [F.IsLeftAdjoint] : F.Additive :=
  Functor.additive_of_preservesBinaryBiproducts F

theorem additiveSmash (h : ∀ X : H, (tensorLeft X).IsLeftAdjoint) : MonoidalPreadditive H := by
  have hl (X : H) : (tensorLeft X).Additive := additiveLeft _
  have hr (X : H) : (tensorRight X).Additive := by
    have : (tensorRight X).IsLeftAdjoint :=
      Functor.isLeftAdjoint_of_iso (BraidedCategory.tensorLeftIsoTensorRight X)
    exact additiveLeft _
  exact ⟨fun {X Y Z} => (tensorLeft X).map_zero Y Z,
    fun {X Y Z} => (tensorRight X).map_zero Y Z,
    fun {X Y Z} f g => (tensorLeft X).map_add (f := f) (g := g),
    fun {X Y Z} f g => (tensorRight X).map_add (f := f) (g := g)⟩
end


section
variable [ModelCategory C] [MonoidalCategory C] [SymmetricCategory C]
  [(cofibrantObjects C).IsMonoidal] [MonoidalCategory H] [SymmetricCategory H]
  [(CofibrantObject.ι ⋙ Q).Braided]
variable {K : Type} [RCLike K] {T : ℕ → ℕ → Type} [∀ r N, TopologicalSpace (T r N)]
  {ev : ∀ r N, Frame K r N × Std K r → T r N} {A : Tower K T ev}

omit [SymmetricCategory C] [(cofibrantObjects C).IsMonoidal] [MonoidalCategory H]
  [SymmetricCategory H] [(CofibrantObject.ι ⋙ Q).Braided] in
theorem freeLevels (B : Presentation) (E : U) (n : ℕ → ℕ)
    (levels : ∀ r, E.obj.stage (n r) = A.level r) :
    Nonempty (∀ r, Generator E (n r)) := by
  refine ⟨fun r => (generatorExists (E := E) (n := n r) ?_ B.cof).some⟩
  rw [levels]
  exact towerVertex A r

/-- A point-set ring can be compared with the Thom sequence in the
sequential localization. The two compatibility tests involve only maps
between ordinary orthogonal spectra, after applying Q. In particular the
Thom spectrum itself need not be cofibrant. -/
theorem realizeOrthogonal (B : Presentation) (G : Grading)
    (prod : ∀ (M : H) (m : MonObj M), (β_ M M).hom ≫ m.mul = m.mul → products G M m)
    (R : ThomRingSpec.Ring A) (E : U) (n : ℕ → ℕ)
    (levels : ∀ r, E.obj.stage (n r) = A.level r)
    (hn : ∀ r s, n (r+s) = n r + n s) (hz : n 0 = 0)
    (g : ∀ r, Generator E (n r))
    (M : C) (m : MonObj M) (sym : (β_ M M).hom ≫ m.mul = m.mul)
    (e : L.obj (restrict M) ≅ L.obj E)
    (f : ∀ r, (g r).F.obj ⟶ M)
    (hf : ∀ r, L.map ((g r).compare ≫ restriction.map (f r)) ≫ e.hom =
      L.map (g r).includeLevel)
    (hu : ∀ u : 𝟙_ C ⟶ (g 0).F.obj,
      HEq ((show OrthogonalSpec.Map _ _ from u).level 0 (B.sphere 0 ⟨unit 0⟩))
        (point (g 0) (cast (congrArg (fun X : BasedSpace.{0} => ↥X) (levels 0).symm)
          (R.η 0 (OnePoint.some 0)))) → Q.map m.one = Q.map (u ≫ f 0))
    (hm : ∀ r s (b : (g r).F.obj ⊗ (g s).F.obj ⟶ (g (r+s)).F.obj),
      (∀ x y, HEq ((show OrthogonalSpec.Map _ _ from b).level (n r+n s)
        ((B.day _ _).p _ _ (point (g r) x) (point (g s) y)))
        (point (g (r+s)) (cast (congrArg (fun X : BasedSpace.{0} => ↥X) (levels (r+s)).symm)
          (R.mul r s (cast (congrArg (fun X : BasedSpace.{0} => ↥X) (levels r)) x)
            (cast (congrArg (fun X : BasedSpace.{0} => ↥X) (levels s)) y))))) →
      Q.map ((f r ⊗ₘ f s) ≫ m.mul) = Q.map (b ≫ f (r+s))) :
    realization B G R E n levels := by
  obtain ⟨t,ht,ct,mt⟩ := descendRing B M m sym
  refine ⟨Q.obj M,B.iso.app M ≪≫ e,t,g,fun r => Q.map (f r),?_,ct,prod _ t ct,?_,?_⟩
  · intro r
    have nat := B.iso.hom.naturality (f r)
    change B.res.functor.map (Q.map (f r)) ≫ (B.iso.app M).hom =
      (B.iso.app (g r).F.obj).hom ≫ L.map (restriction.map (f r)) at nat
    change _ ≫ _ ≫ _ ≫ (B.iso.app M).hom ≫ e.hom = _
    rw [← Category.assoc _ (B.iso.app M).hom, nat,Category.assoc,
      Iso.inv_hom_id_assoc,← Category.assoc,← L.map_comp,hf]
  · let z := point (g 0) (cast (congrArg (fun X : BasedSpace.{0} => ↥X) (levels 0).symm)
      (R.η 0 (OnePoint.some 0)))
    let h := congrArg (fun i => ↥((g 0).F.obj.val.level i)) hz
    obtain ⟨u,eu⟩ := sphereMap B (g 0).F.obj (cast h z)
    have he := (heq_of_eq eu).trans (cast_heq h z)
    exact ⟨u,he,by rw [ht,hu u he,Q.map_comp]⟩
  · intro r s
    obtain ⟨b,hb⟩ := blockMap R n hn levels g r s (B.day _ _)
    refine ⟨b,hb,?_⟩
    rw [mt (g r).F (g s).F,hm r s b hb,Q.map_comp]
end

section
open IndexGeometry.TOP05.Convolution
local instance : MonoidalCategory C := mon
local instance : SymmetricCategory C := sym

/-- It suffices to check the ring identities on the ordered coordinate
blocks of an orthogonal pairing. -/
theorem ringOfPairing (M : C) (q : Pairing M M M) (u : sphere.{0} ⟶ M)
    (right : ∀ a x, q.pair a 0 x ((show OrthogonalSpec.Map _ _ from u).level 0 tip) = x)
    (symmetry : ∀ a b x y, M.val.act (sw b a) (q.pair b a y x) = q.pair a b x y)
    (assoc : ∀ a b c x y z, q.pair (a+b) c (q.pair a b x y) z =
      M.val.act (re a b c) (q.pair a (b+c) x (q.pair b c y z))) :
    ∃ m : MonObj M, m.one = u ∧ (β_ M M).hom ≫ m.mul = m.mul ∧
      ∀ a b x y, (show OrthogonalSpec.Map _ _ from m.mul).level (a+b)
        (p M M a b x y) = q.pair a b x y := by
  let t := liftPair (canonical M M) q
  have ht (a b : ℕ) (x : M.val.level a) (y : M.val.level b) :
      t.level (a+b) (p M M a b x y) = q.pair a b x y :=
    liftP (canonical M M) q a b x y
  have hr : thenMap (mul (one M) u) t = rho M := by
    apply extUnit
    intro a x
    erw [thenP,mulP,oneP,ht,rhoP]
    exact right _ _
  have hs : thenMap (braid M M) t = t := by
    apply extDay
    intro a b x y
    rw [thenP,braidP,t.natural,ht,ht,symmetry]
  refine ⟨⟨u,t,?_,hr,?_⟩,rfl,hs,ht⟩
  · change thenMap (mul u (one M)) t = thenMap (braid sphere M) (rho M)
    rw [← hr]
    apply extDay
    intro a b x y
    rw [thenP,mulP,oneP,ht,thenP,braidP,OrthogonalSpec.Map.natural,thenP,mulP,
      oneP,ht,symmetry]
  · change thenMap (mul t (one M)) t =
      thenMap (assocF M M M) (thenMap (mul (one M) t) t)
    apply extL
    intro a b c x y z
    rw [thenP,mulP,oneP,ht,ht,thenP,assocP,OrthogonalSpec.Map.natural,thenP,mulP,
      oneP,ht,ht,assoc]

end

section
open Enriched IndexGeometry.TOP05.Convolution
variable {X Y : C} {a b : ℕ} {K : Spaces.Objects.{0}}

lemma orthogonalHomotopy (l : I → (X ⟶ Y))
    (hl : ∀ n, Continuous (fun z : I × X.val.level n =>
      (show OrthogonalSpec.Map _ _ from l z.1).level n z.2)) :
    Q.map (l 0) = Q.map (l 1) := by
  let e := stableComparison.{0}.inverse
  let d : Q ⋙ e ≅ restriction ⋙ L := Localization.fac _ invertRestriction Q
  apply e.map_injective
  apply (cancel_mono (d.hom.app Y)).mp
  change (Q ⋙ e).map _ ≫ _ = (Q ⋙ e).map _ ≫ _
  rw [d.hom.naturality,d.hom.naturality]
  apply congrArg (d.hom.app X ≫ ·)
  apply JointGeometry.StableModels.localized_maps_eq_of_homotopy
  exact {
    level n := {
      toFun := fun z => (show OrthogonalSpec.Map _ _ from l z.1).level n z.2
      continuous_toFun := hl n
      map_zero_left := fun _ => rfl
      map_one_left := fun _ => rfl
      prop' := by
        intro t x hx
        change x = (X.val.level n).point at hx
        subst x
        exact ((show OrthogonalSpec.Map _ _ from l t).level n).point_eq.trans
          ((show OrthogonalSpec.Map _ _ from l 0).level n).point_eq.symm }
    commute := fun n s t x => (restriction.map (l s)).hom.commute n t x }

lemma freeHomotopy (f g : F K a ⟶ Y)
    (h : (freeEquiv (K := K) (a := a) (X := Y) f).hom.HomotopicRel
      (freeEquiv (K := K) (a := a) (X := Y) g).hom {K.val.point}) :
    Q.map f = Q.map g := by
  obtain ⟨H⟩ := h
  let u := freeEquiv (K := K) (a := a) (X := Y)
  let k : I → BasedMap K.val (Y.val.level a) := fun t =>
    ⟨⟨fun x => H (t,x),H.continuous.comp (continuous_const.prodMk continuous_id)⟩,
      (H.eq_fst t rfl).trans (u f).point_eq⟩
  let l : I → (F K a ⟶ Y) := fun t => u.symm (k t)
  have h0 : l 0 = f := u.injective ((u.apply_symm_apply (k 0)).trans
    (BasedMap.ext fun x => H.apply_zero x))
  have h1 : l 1 = g := u.injective ((u.apply_symm_apply (k 1)).trans
    (BasedMap.ext fun x => H.apply_one x))
  have he : Q.map (l 0) = Q.map (l 1) := by
    apply orthogonalHomotopy
    intro n
    apply (cellQ K).continuous_lift_prod_right
    exact (Y.property.continuous a n).comp
      (continuous_snd.fst.prodMk (H.continuous.comp (continuous_fst.prodMk continuous_snd.snd)))
  rwa [h0,h1] at he

variable [ModelCategory C] {E : U}

def stageSpace (E : U) (a : ℕ) : Spaces.Objects.{0} := ⟨E.obj.stage a,E.property a⟩

def freeIsoStage (g : Generator E a) : F (stageSpace E a) a ≅ g.F.obj := by
  let A := stageSpace E a
  let f := freeLift (K := A) (X := g.F.obj) (a := a) (genMap g)
  have hf (x : A.val) : f.level a (generator A a x) = point g x :=
    g.F.obj.property.identity _ _
  let h := g.orthFree (F A a) (generator A a)
  let i : g.F.obj ⟶ F A a := h.choose
  have hi (x : A.val) : (show OrthogonalSpec.Map _ _ from i).level a (point g x) =
      generator A a x := h.choose_spec.1 x
  refine ⟨f,i,?_,?_⟩
  · apply (freeEquiv (K := A) (a := a) (X := F A a)).injective
    apply BasedMap.ext
    intro x
    exact (congrArg ((show OrthogonalSpec.Map _ _ from i).level a) (hf x)).trans (hi x)
  · apply (g.orthFree g.F.obj (genMap g)).unique
    · intro x
      exact (congrArg (f.level a) (hi x)).trans (hf x)
    · intro x; rfl
end

section
open Enriched IndexGeometry.TOP05.Convolution
local instance : MonoidalCategory C := mon
variable [ModelCategory C] {a b : ℕ} {E : U} {Y : C}

def blockIso (g : Generator E a) (h : Generator E b) :
    F (spaceSmash (stageSpace E a) (stageSpace E b)) (a+b) ≅ g.F.obj ⊗ h.F.obj :=
  (freeIso (canonical _ _)).symm ≪≫ (freeIsoStage g ⊗ᵢ freeIsoStage h)

theorem blockIso_eval (g : Generator E a) (h : Generator E b)
    (x : E.obj.stage a) (y : E.obj.stage b) :
    (show OrthogonalSpec.Map _ _ from (blockIso g h).hom).level (a+b)
      (generator (spaceSmash (stageSpace E a) (stageSpace E b)) (a+b)
        (pairClass (X := E.obj.stage a) (Y := E.obj.stage b) x y)) =
      p g.F.obj h.F.obj a b (point g x) (point h y) := by
  let A := stageSpace E a
  let B := stageSpace E b
  let i : OrthogonalSpec.Map (F A a) g.F.obj := (freeIsoStage g).hom
  let j : OrthogonalSpec.Map (F B b) h.F.obj := (freeIsoStage h).hom
  have hi : i.level a (generator A a x) = point g x := g.F.obj.property.identity _ _
  have hj : j.level b (generator B b y) = point h y := h.F.obj.property.identity _ _
  have eq := freeBackCell (canonical (F A a) (F B b)) (unit (a+b)) x y
  rw [(day (F A a) (F B b)).property.identity] at eq
  exact (congrArg ((mul i j).level (a+b)) eq).trans
    ((mulP i j a b _ _).trans (by rw [hi,hj]))

def onBlocks (g : Generator E a) (h : Generator E b) (f : g.F.obj ⊗ h.F.obj ⟶ Y) :
    BasedMap (smash (E.obj.stage a) (E.obj.stage b)) (Y.val.level (a+b)) :=
  freeEquiv (K := spaceSmash (stageSpace E a) (stageSpace E b)) (X := Y) (a := a+b)
    ((blockIso g h).hom ≫ f)

theorem onBlocks_eval (g : Generator E a) (h : Generator E b) (f : g.F.obj ⊗ h.F.obj ⟶ Y)
    (x : E.obj.stage a) (y : E.obj.stage b) :
    onBlocks g h f (pairClass (X := E.obj.stage a) (Y := E.obj.stage b) x y) =
      (show OrthogonalSpec.Map _ _ from f).level _ (p _ _ a b (point g x) (point h y)) :=
  congrArg ((show OrthogonalSpec.Map _ _ from f).level _) (blockIso_eval g h x y)

/-- A single based homotopy on the smash of the two generating levels
suffices for equality after localization. -/
theorem blockHomotopy (g : Generator E a) (h : Generator E b)
    (f k : g.F.obj ⊗ h.F.obj ⟶ Y)
    (H : (onBlocks g h f).hom.HomotopicRel (onBlocks g h k).hom
      {(smash (E.obj.stage a) (E.obj.stage b)).point}) :
    Q.map f = Q.map k := by
  apply (cancel_epi (Q.map (blockIso g h).hom)).mp
  rw [← Q.map_comp,← Q.map_comp]
  exact freeHomotopy _ _ H
end

section
variable [ModelCategory C] [MonoidalCategory C] [SymmetricCategory C]
  [(cofibrantObjects C).IsMonoidal] [MonoidalCategory H] [SymmetricCategory H]
  [(CofibrantObject.ι ⋙ Q).Braided]
variable {K : Type} [RCLike K] {T : ℕ → ℕ → Type} [∀ r N, TopologicalSpace (T r N)]
  {ev : ∀ r N, Frame K r N × Std K r → T r N} {A : Tower K T ev}

/-- These are maps *from pairs of stages*. The problem of factoring them
through a single multiplication on the spectrum is separate. -/
def stageProducts (B : Presentation) (R : ThomRingSpec.Ring A) (E : U) (n : ℕ → ℕ)
    (levels : ∀ r, E.obj.stage (n r) = A.level r) : Prop :=
  ∃ (M : H) (e : B.res.functor.obj M ≅ L.obj E)
    (g : ∀ r, Generator E (n r)) (a : ∀ r, Q.obj (g r).F.obj ⟶ M),
    (∀ r, L.map (g r).compare ≫ (B.iso.app (g r).F.obj).inv ≫
      B.res.functor.map (a r) ≫ e.hom = L.map (g r).includeLevel) ∧
    (∃ (η : 𝟙_ H ⟶ M) (u : 𝟙_ C ⟶ (g 0).F.obj),
      HEq ((show OrthogonalSpec.Map _ _ from u).level 0 (B.sphere 0 ⟨unit 0⟩))
        (point (g 0) (transport (levels 0).symm (R.η 0 (OnePoint.some 0)))) ∧
      η = Functor.LaxMonoidal.ε D ≫ Q.map u ≫ a 0) ∧
    ∀ r s, ∃ (t : Q.obj (g r).F.obj ⊗ Q.obj (g s).F.obj ⟶ M)
      (b : (g r).F.obj ⊗ (g s).F.obj ⟶ (g (r+s)).F.obj),
      (∀ x y, HEq ((show OrthogonalSpec.Map _ _ from b).level (n r+n s)
        ((B.day _ _).p _ _ (point (g r) x) (point (g s) y)))
        (point (g (r+s)) (transport (levels (r+s)).symm
          (R.mul r s (transport (levels r) x) (transport (levels s) y))))) ∧
      t = Functor.LaxMonoidal.μ D (g r).F (g s).F ≫ Q.map b ≫ a (r+s)

theorem productsOnStages (B : Presentation) (R : ThomRingSpec.Ring A) (E : U) (n : ℕ → ℕ)
    (levels : ∀ r, E.obj.stage (n r) = A.level r)
    (hn : ∀ r s, n (r+s) = n r + n s) (hz : n 0 = 0) :
    stageProducts B R E n levels := by
  obtain ⟨g⟩ := freeLevels B E n levels
  let e := B.res.counitIso.app (L.obj E)
  choose a ha using fun r => (stageArrow B (g r) e).exists
  refine ⟨_,e,g,a,ha,?_,?_⟩
  · let z := point (g 0) (transport (levels 0).symm (R.η 0 (OnePoint.some 0)))
    let h := congrArg (fun i => ↥((g 0).F.obj.val.level i)) hz
    obtain ⟨u,eu⟩ := sphereMap B (g 0).F.obj (cast h z)
    exact ⟨_,u,(heq_of_eq eu).trans (cast_heq h z),rfl⟩
  · intro r s
    obtain ⟨b,hb⟩ := blockMap R n hn levels g r s (B.day _ _)
    refine ⟨_,b,?_,rfl⟩
    simpa only [transport_eval] using hb

def realStages (B : Presentation)
    (T : ℕ → ℕ → Type) [∀ r N, TopologicalSpace (T r N)]
    (ev : ∀ r N, Frame ℝ r N × Std ℝ r → T r N) : Prop :=
  ∃ (w : Tower ℝ T ev) (R : ThomRingSpec.Ring w)
    (d : ∀ r, BasedMap (suspension (w.level r)) (w.level (r+1))),
    w.finiteReduction ∧ w.blocks ∧ ThomRingSpec.comparison R ∧
    (∀ r (t : I), t ≠ 0 → t ≠ 1 → ∀ x,
      d r (suspMk _ t x) = shift R r (chart t) x) ∧
    stageProducts B R ⟨⟨w.level,d⟩,w.cg⟩ id (fun _ => rfl)

theorem thomStages (B : Presentation) :
    evenComparison.{0} ∧ evenSigns ∧
    realStages B Ototal (fun _ _ => evaluate) ∧
    realStages B SOtotal (fun _ _ => evaluateOriented) ∧
    ∃ (w : Utower) (R : ThomRingSpec.Ring w)
      (d : ∀ r, BasedMap (suspension (suspension (w.level r))) (w.level (r+1)))
      (E : U), w.finiteReduction ∧ w.blocks ∧ ThomRingSpec.comparison R ∧ swapHomotopy R ∧
      (∀ r (t u : I), t ≠ 0 → t ≠ 1 → u ≠ 0 → u ≠ 1 → ∀ x,
        d r (suspMk _ t (suspMk _ u x)) = shift R r ⟨chart t, chart u⟩ x) ∧
      ∃ h : interleaves w.level d E,
        stageProducts B R E (fun r => 2*r) (fun r => (h r).1) := by
  obtain ⟨_,o,so,mu,ec,es⟩ := ThomRing.result
  refine ⟨ec,es,?_,?_,?_⟩
  · obtain ⟨w,R,d,f,b,c,l⟩ := o
    exact ⟨w,R,d,f,b,c,l,productsOnStages B R _ _ _ (fun _ _ => rfl) rfl⟩
  · obtain ⟨w,R,d,f,b,c,l⟩ := so
    exact ⟨w,R,d,f,b,c,l,productsOnStages B R _ _ _ (fun _ _ => rfl) rfl⟩
  · obtain ⟨w,R,d,E,f,b,c,s,h,l⟩ := mu
    exact ⟨w,R,d,E,f,b,c,s,l,h,productsOnStages B R _ _ _ (fun _ _ => Nat.mul_add ..) rfl⟩
end
namespace Spheres

open Enriched LevelSpec SequentialResult Topology
open scoped Topology.Homotopy
open private chartQ chartBase chartEq bd from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result1_6
open private omegaWindow_ι_isIso piWindow from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableModels

def two : Spaces.Objects.{0} :=
  ⟨based Bool false,inferInstanceAs (UCompactlyGeneratedSpace.{0} Bool),
    weakHausdorff_of_t2 (A := Bool)⟩

local instance : DiscreteTopology two.val := inferInstanceAs (DiscreteTopology Bool)
def K (d : ℕ) : Spaces.Objects.{0} := ⟨level two d,(suspensionSpectrumOf two).property d⟩

def q (d : ℕ) : C(Disk d,(K d).val) :=
  ⟨fun x => cell two d x true,(chartQ two d).continuous.comp
    (continuous_id.prodMk (continuous_const (y := (show two.val from true))))⟩

lemma q_boundary {d : ℕ} (x : Disk d) (hx : x ∈ Cube.boundary (Fin d)) :
    q d x = (K d).val.point :=
  (chartBase two d x true).mpr (.inl hx)

lemma q_cases {d : ℕ} (z : (K d).val) :
    z = (K d).val.point ∨ ∃ x, q d x = z := by
  obtain ⟨⟨x,b⟩,rfl⟩ := (chartQ two d).surjective z
  change Bool at b
  cases b
  · exact .inl ((chartBase two _ _ _).mpr (.inr rfl))
  · exact .inr ⟨x,rfl⟩

variable {d m : ℕ} {Z : BasedSpace.{0}}

def read (f : BasedMap (K d).val Z) : CubicalLoop d Z :=
  ⟨f.hom.comp (q d), fun x hx => (congrArg f (q_boundary x hx)).trans f.point_eq⟩

lemma read_bijective (d : ℕ) (Z : BasedSpace.{0}) :
    Function.Bijective (read (d := d) (Z := Z)) := by
  constructor
  · intro f g e
    apply BasedMap.ext
    intro z
    rcases q_cases z with rfl|⟨x,rfl⟩
    · exact f.point_eq.trans g.point_eq.symm
    · exact congrArg (fun a : CubicalLoop d Z => a x) e
  intro l
  let F : Disk d × two.val → Z := fun p => if (show Bool from p.2) then l p.1 else Z.point
  have cf : Continuous F := by
    apply continuous_prod_of_discrete_right.mpr
    intro b
    change Bool at b
    cases b
    · exact continuous_const
    · exact l.val.continuous
  have base (x : Disk d) (b : two.val) (h : bd x ∨ b = two.val.point) :
      F (x,b) = Z.point := by
    change Bool at b
    cases b
    · rfl
    · exact GenLoop.boundary l x (h.resolve_right (by decide : true ≠ false))
  let f := F ∘ Function.surjInv (chartQ two d).surjective
  have hf (p : Disk d × two.val) : f (cell two d p.1 p.2) = F p := by
    obtain ⟨x,b⟩ := p
    let a := Function.surjInv (chartQ two d).surjective (cell two d x b)
    have he : cell two d a.1 a.2 = cell two d x b := Function.surjInv_eq (chartQ two d).surjective (cell two d x b)
    change F a = F (x,b)
    rcases chartEq two d _ _ _ _ he with ⟨h,k⟩|⟨h,k⟩
    · exact congrArg F (Prod.ext h k)
    · exact (base _ _ h).trans (base _ _ k).symm
  have c : Continuous f := (chartQ two d).continuous_iff.mpr (cf.congr fun p => (hf p).symm)
  have h : f (K d).val.point = Z.point := by
    let x : Disk d := fun _ => 0
    exact (congrArg f ((chartBase two d x two.val.point).mpr (.inr rfl)).symm).trans
      (hf (x,two.val.point))
  exact ⟨⟨⟨f,c⟩,h⟩,GenLoop.ext _ _ fun x => hf (x,true)⟩

lemma read_homotopy {f g : BasedMap (K d).val Z}
    (h : GenLoop.Homotopic (read f) (read g)) :
    f.hom.HomotopicRel g.hom {(K d).val.point} := by
  obtain ⟨l⟩ := h
  let a (t : I) : CubicalLoop d Z :=
    ⟨⟨fun x => l (t,x),l.continuous.comp (continuous_const.prodMk continuous_id)⟩,
      fun x hx => (l.eq_fst t hx).trans (GenLoop.boundary (read f) x hx)⟩
  let u := Equiv.ofBijective _ (read_bijective d Z)
  let k (t : I) := u.symm (a t)
  have hk (t : I) (x : Disk d) : k t (q d x) = l (t,x) :=
    congrArg (fun b : CubicalLoop d Z => b x) (u.apply_symm_apply (a t))
  have hk0 : k 0 = f := u.injective ((u.apply_symm_apply (a 0)).trans
    (GenLoop.ext _ _ fun x => l.apply_zero x))
  have hk1 : k 1 = g := u.injective ((u.apply_symm_apply (a 1)).trans
    (GenLoop.ext _ _ fun x => l.apply_one x))
  refine ⟨{ toFun := fun p => k p.1 p.2
            continuous_toFun := ?_
            map_zero_left := fun x => congrArg (fun b : BasedMap _ Z => b x) hk0
            map_one_left := fun x => congrArg (fun b : BasedMap _ Z => b x) hk1
            prop' := ?_ }⟩
  · apply (chartQ two d).continuous_lift_prod_right
    let e := Homeomorph.prodAssoc I (Disk d) (↥two.val)
    apply e.isQuotientMap.continuous_iff.mpr
    apply continuous_prod_of_discrete_right.mpr
    intro b
    change Bool at b
    cases b
    · apply (continuous_const (y := Z.point)).congr
      intro p
      exact ((congrArg (k p.1) ((chartBase two d p.2 two.val.point).mpr (.inr rfl))).trans
        (k p.1).point_eq).symm
    · exact l.continuous.congr (fun p => (hk p.1 p.2).symm)
  · rintro t x (rfl : x = _)
    exact (k t).point_eq.trans f.point_eq.symm

def test (m d : ℕ) := F (K d) m
def testEquiv (m d : ℕ) (Y : C) :
    (test m d ⟶ Y) ≃ CubicalLoop d (Y.val.level m) :=
  (freeEquiv (K := K d) (X := Y) (a := m)).trans (Equiv.ofBijective _ (read_bijective d _))

lemma test_natural {X Y : C} (f : test m d ⟶ X) (g : X ⟶ Y) :
    testEquiv m d Y (f ≫ g) =
      mapLoop ((show OrthogonalSpec.Map _ _ from g).level m) (testEquiv m d X f) := rfl

section
variable [ModelCategory C]
lemma test_cof (hc : cofibrations C = cof orth) (m d : ℕ) :
    IsCofibrant (test m d) := by
  rw [isCofibrant_iff,cofibration_iff,hc]
  intro X Y p hp
  constructor
  intro a b sq
  have := (X.property.convenient m).1
  have := (Y.property.convenient m).1
  let u := (show OrthogonalSpec.Map _ _ from p).level m
  let l := testEquiv m d Y b
  have h : lifts (bd d) u.hom := (LevelModel.boundaryTest (p := u.hom)).mpr ⟨hp.1 m,hp.2 m⟩ d
  obtain ⟨w,hw,hp'⟩ := h (ContinuousMap.const _ (X.val.level m).point) l.val
    (ContinuousMap.ext fun x => u.point_eq.trans (GenLoop.boundary l x.val x.property).symm)
  let v : CubicalLoop d (X.val.level m) := ⟨w,fun x hx => DFunLike.congr_fun hw ⟨x,hx⟩⟩
  let f := (testEquiv m d X).symm v
  refine ⟨⟨⟨f,initialIsInitial.hom_ext _ _,?_⟩⟩⟩
  apply (testEquiv m d Y).injective
  rw [test_natural,show testEquiv m d X f = v from Equiv.apply_symm_apply _ _]
  exact GenLoop.ext _ _ (fun x => DFunLike.congr_fun hp' x)
end

abbrev A (j : ℤ) (r : ℕ) := test (tailStart j + r) (excessDegree j + r + 2)
variable {j : ℤ} {P : H ⥤ AddCommGrpCat.{0}}
  (e : Q ⋙ P ≅ restriction ⋙ stableGroupFunctor j) (r : ℕ)

def cls {Y : C} (f : A j r ⟶ Y) :
    (stablePiDiagram (restrict Y).obj j).obj r :=
  Quotient.mk' (testEquiv _ _ Y f)

lemma cls_surj (Y : C) (j : ℤ) (r : ℕ) :
    Function.Surjective (cls (j := j) (Y := Y) r) := by
  rintro ⟨l⟩
  obtain ⟨f,rfl⟩ := (testEquiv (tailStart j + r) (excessDegree j + r + 2) Y).surjective l
  exact ⟨f,rfl⟩

def generator : P.obj (Q.obj (A j r)) :=
  e.inv.app _ (colimit.ι (stablePiDiagram (restrict (A j r)).obj j) r (cls r (𝟙 (A j r))))

lemma evaluate {Y : C} (f : A j r ⟶ Y) :
    e.hom.app Y (P.map (Q.map f) (generator e r)) =
      colimit.ι (stablePiDiagram (restrict Y).obj j) r (cls r f) := by
  let x := colimit.ι (stablePiDiagram (restrict (A j r)).obj j) r (cls r (𝟙 (A j r)))
  have he : e.inv.app (A j r) ≫ (Q ⋙ P).map f ≫ e.hom.app Y =
      (restriction ⋙ stableGroupFunctor j).map f := by
    rw [e.hom.naturality, Iso.inv_hom_id_app_assoc]
  refine (congrArg (fun g : (restriction ⋙ stableGroupFunctor j).obj (A j r) ⟶
    (restriction ⋙ stableGroupFunctor j).obj Y => g x) he).trans ?_
  exact congrArg (fun g : (stablePiDiagram (restrict (A j r)).obj j).obj r ⟶
    stablePi (restrict Y).obj j => g (cls r (𝟙 (A j r))))
    (ι_colimMap (stablePiNatTrans (restriction.map f).hom j) r)

lemma cls_inj {Y : C} (f g : A j r ⟶ Y) (h : cls r f = cls r g) :
    Q.map f = Q.map g := by
  apply freeHomotopy (K := K _) f g
  apply read_homotopy
  exact Quotient.exact' h

section
variable [ModelCategory C] [Q.IsLocalization (weakEquivalences C)]
  (hc : cofibrations C = cof orth)
  (ho : ∀ Y : C, IsFibrant Y → isOmegaSpectrum (restrict Y))
include hc ho

lemma eval_bijective_fibrant (Y : C) [hy : IsFibrant Y] :
    Function.Bijective (fun f : Q.obj (A j r) ⟶ Q.obj Y => P.map f (generator e r)) := by
  have : IsCofibrant (A j r) := test_cof hc _ _
  have : IsIso (colimit.ι (stablePiDiagram (restrict Y).obj j) r) :=
    omegaWindow_ι_isIso _ (ho Y hy) (tailStart j) (excessDegree j) r
  have b := ConcreteCategory.bijective_of_isIso (colimit.ι (stablePiDiagram (restrict Y).obj j) r)
  constructor
  · intro f g
    obtain ⟨f,rfl⟩ := map_surjective_of_isLocalization Q (A j r) Y f
    obtain ⟨g,rfl⟩ := map_surjective_of_isLocalization Q (A j r) Y g
    intro h
    apply cls_inj r f g
    exact b.1 (((evaluate e r f).symm.trans (congrArg (e.hom.app Y) h)).trans (evaluate e r g))
  · intro x
    obtain ⟨l,hl⟩ := b.2 (e.hom.app Y x)
    obtain ⟨f,rfl⟩ := cls_surj Y j r l
    exact ⟨Q.map f,(ConcreteCategory.bijective_of_isIso (e.hom.app Y)).1
      ((evaluate e r f).trans hl)⟩

lemma eval_bijective (X : H) :
    Function.Bijective (fun f : Q.obj (A j r) ⟶ X => P.map f (generator e r)) := by
  have := Localization.essSurj Q (weakEquivalences C)
  let Z := Q.objPreimage X
  let Y := FibrantObject.HoCat.resolutionObj Z
  let w : Z ⟶ Y := FibrantObject.HoCat.iResolutionObj Z
  have : IsIso (Q.map w) := Localization.inverts Q (weakEquivalences C) w
    ((weakEquivalence_iff w).mp inferInstance)
  let i : Q.obj Y ≅ X := (asIso (Q.map w)).symm ≪≫ Q.objObjPreimageIso X
  let a := Iso.homCongr (Iso.refl (Q.obj (A j r))) i.symm
  have b := (ConcreteCategory.bijective_of_isIso (P.map i.hom)).comp
    ((eval_bijective_fibrant e r hc ho Y).comp a.bijective)
  convert b using 1
  funext f
  change P.map f _ = P.map i.hom (P.map (𝟙 _ ≫ f ≫ i.inv) _)
  rw [Category.id_comp, ← ConcreteCategory.comp_apply, ← P.map_comp]
  simp

def corep : (P ⋙ forget AddCommGrpCat).CorepresentableBy (Q.obj (A j r)) where
  homEquiv := Equiv.ofBijective _ (eval_bijective e r hc ho _)
  homEquiv_comp := by
    intro Y Y' g f
    change P.map (f ≫ g) _ = P.map g (P.map f _)
    rw [P.map_comp]
    rfl

def corepOfDegree (m d : ℕ) (h : j + m = d) (hd : 2 ≤ d) :
    (P ⋙ forget AddCommGrpCat).CorepresentableBy (Q.obj (test m d)) := by
  have : ∃ r, m = tailStart j + r ∧ d = excessDegree j + r + 2 := by
    unfold tailStart excessDegree
    exact ⟨m - (2-j).toNat,by omega,by omega⟩
  rw [show test m d = A j this.choose from congrArg₂ test this.choose_spec.1 this.choose_spec.2]
  exact corep e this.choose hc ho
end

open private quotientTest compareQ from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result1_6
open IndexGeometry.TOP05.Convolution

def circleSpace : Spaces.Objects.{0} := by
  let : CompactSpace (sphereUp.{0} 1) :=
    inferInstanceAs (CompactSpace (ULift.{0} (P202.Cellular.Sphere 2)))
  let : T2Space (sphereUp.{0} 1) :=
    inferInstanceAs (T2Space (ULift.{0} (P202.Cellular.Sphere 2)))
  exact ⟨sphereUp 1,inferInstance,weakHausdorff_of_t2⟩

lemma circle_equiv : ∃ e : (K 1).val ≃ₜ circleSpace.val,
    e (K 1).val.point = circleSpace.val.point := by
  obtain ⟨a,hb,hf,hc,_⟩ := suspensionSpectrumLevels.{0} 1
  let z : Disk 1 := fun _ => 0
  have hz : bd z := ⟨0,.inl rfl⟩
  have hq : IsQuotientMap (q 1) := by
    apply quotientTest (q 1).continuous
    · intro y
      rcases q_cases y with rfl|h
      · exact ⟨z,q_boundary z hz⟩
      exact h
    intro D _ f c
    apply (chartQ two 1).continuous_iff.mpr
    apply continuous_prod_of_discrete_right.mpr
    intro b
    change Bool at b
    cases b
    · exact (continuous_const (y := f (K 1).val.point)).congr fun x =>
        congrArg f ((chartBase two 1 x two.val.point).mpr (.inr rfl)).symm
    · exact c
  have : T2Space (sphereUp.{0} 1) :=
    inferInstanceAs (T2Space (ULift.{0} (P202.Cellular.Sphere 2)))
  have ha : IsQuotientMap a := by
    apply a.continuous.isClosedMap.isQuotientMap a.continuous
    intro y
    rcases hc y with rfl|h
    · exact ⟨z,(hb z).mpr hz⟩
    exact h
  have same (x y : Disk 1) : q 1 x = q 1 y ↔ a x = a y := by
    constructor
    · intro h
      rcases chartEq two 1 x y true true h with ⟨rfl,_⟩|⟨l,r⟩
      · rfl
      have hn : (true : Bool) ≠ false := by decide
      exact ((hb x).mpr (l.resolve_right hn)).trans ((hb y).mpr (r.resolve_right hn)).symm
    · intro h
      rcases hf x y h with rfl|k
      · rfl
      exact (q_boundary x ((hb x).mp k)).trans (q_boundary y ((hb y).mp (h.symm.trans k))).symm
  obtain ⟨e,he⟩ := compareQ hq ha same
  exact ⟨e,(congrArg e (q_boundary z hz).symm).trans ((he z).trans ((hb z).mpr hz))⟩

def spaceIso {X Y : Spaces.Objects.{0}} (e : X.val ≃ₜ Y.val)
    (h : e X.val.point = Y.val.point) : X ≅ Y where
  hom := (show BasedMap X.val Y.val from ⟨⟨e,e.continuous⟩,h⟩)
  inv := (show BasedMap Y.val X.val from ⟨⟨e.symm,e.symm.continuous⟩,e.symm_apply_eq.mpr h.symm⟩)
  hom_inv_id := BasedMap.ext e.symm_apply_apply
  inv_hom_id := BasedMap.ext e.apply_symm_apply

local instance : MonoidalCategory C := mon
lemma tensor_test (a m d : ℕ) :
    Nonempty (test a 1 ⊗ test m d ≅ test (a+m) (d+1)) := by
  obtain ⟨e,h⟩ := circle_equiv
  obtain ⟨_,_,_,_,g⟩ := suspensionSpectrumLevels.{0} 1
  obtain ⟨u,v,_⟩ := g (K d)
  let i := spaceIso (X := K 1) (Y := circleSpace) e h
  let k := spaceIso (X := K (d+1)) (Y := spaceSmash circleSpace (K d)) u v
  exact ⟨((freeFunctor a).mapIso i ⊗ᵢ Iso.refl (test m d)) ≪≫
    freeIso (canonical (F circleSpace a) (test m d)) ≪≫ (freeFunctor (a+m)).mapIso k.symm⟩

open JointGeometry.CWReplacement.Specs StableModelSpec
def paths (Z : BasedSpace.{0}) : CubicalLoop 1 Z ≃ loops Z where
  toFun l := (show Path Z.point Z.point from {
    toFun := fun t => l (fun _ => t)
    continuous_toFun := l.val.continuous.comp (continuous_pi fun _ => continuous_id)
    source' := GenLoop.boundary l _ ⟨0,.inl rfl⟩
    target' := GenLoop.boundary l _ ⟨0,.inr rfl⟩ })
  invFun p := ⟨⟨fun x => asPath p (x 0),(asPath p).continuous.comp (continuous_apply 0)⟩, by
    rintro x ⟨i,h⟩
    rw [Subsingleton.elim i 0] at h
    change asPath p (x 0) = _
    rcases h with h|h
    · rw [h]; exact (asPath p).source
    · rw [h]; exact (asPath p).target⟩
  left_inv l := GenLoop.ext _ _ fun x =>
    congrArg l.val (show (fun _ : Fin 1 => x 0) = x by funext i; rw [Subsingleton.elim i 0])
  right_inv p := loop_ext fun _ => rfl

def stabilizeLeft (L : Stabilizer restriction.{0} 0) : L.A ≅ test 1 1 := by
  let k (X : C) := (testEquiv 1 1 X).trans (paths _)
  let u (X : C) := (k X).trans (L.loop X).symm
  refine Coyoneda.ext _ _ (fun {X} => (u X).symm) (fun {X} => u X)
    (fun {_} => Equiv.apply_symm_apply _) (fun {_} => Equiv.symm_apply_apply _) ?_
  intro X Y f g
  have h (X : C) (f : test 1 1 ⟶ X) : L.loop X (u X f) = k X f :=
    (L.loop X).apply_symm_apply _
  apply (L.loop Y).injective
  apply loop_ext
  intro t
  rw [h,L.naturalLoop,h]
  rfl

local instance : SymmetricCategory C := sym
section
variable [ModelCategory C] [(cofibrantObjects C).IsMonoidal]
  [MonoidalCategory H] [SymmetricCategory H] [D.Braided] (B : Presentation)

def atUnit (X : C) (f : 𝟙_ C ⟶ X) : X.val.level 0 :=
  (show OrthogonalSpec.Map _ _ from f).level 0 (B.sphere 0 ⟨unit 0⟩)

omit [(cofibrantObjects C).IsMonoidal] [MonoidalCategory H] [SymmetricCategory H] [D.Braided] in
lemma atUnit_bijective (X : C) : Function.Bijective (atUnit B X) := by
  refine ⟨?_,sphereMap B X⟩
  intro f g h
  apply OrthogonalSpec.Map.ext
  funext n
  apply BasedMap.ext
  intro z
  obtain ⟨⟨i⟩,rfl⟩ := (B.sphere n).surjective z
  have eq : B.sphere n ⟨i⟩ = (𝟙_ C).val.act i (B.sphere 0 ⟨unit 0⟩) := by
    rw [B.action,compose_unit]
  rw [eq,OrthogonalSpec.Map.natural,OrthogonalSpec.Map.natural]
  exact congrArg (X.val.act i) h

def stabilizeRight (L : Stabilizer restriction.{0} 0) : L.B ≅ 𝟙_ C := by
  let u (X : C) := (Equiv.ofBijective _ (atUnit_bijective B X)).trans (L.point X).symm
  refine Coyoneda.ext _ _ (fun {X} => (u X).symm) (fun {X} => u X)
    (fun {_} => Equiv.apply_symm_apply _) (fun {_} => Equiv.symm_apply_apply _) ?_
  intro X Y f g
  have h (X : C) (f : 𝟙_ C ⟶ X) : L.point X (u X f) = atUnit B X f :=
    (L.point X).apply_symm_apply _
  apply (L.point Y).injective
  rw [h,L.naturalPoint,h]
  rfl

def testUnit (L : Stabilizer restriction.{0} 0) (w : orthWeak L.map) :
    Q.obj (test 1 1) ≅ 𝟙_ H := by
  have : IsIso (Q.map L.map) := Localization.inverts Q orthWeak _ w
  exact Q.mapIso (stabilizeLeft L).symm ≪≫ asIso (Q.map L.map) ≪≫
    Q.mapIso (stabilizeRight B L) ≪≫ (Functor.Monoidal.εIso D).symm

include B in
lemma tensorSphere (a m d : ℕ) : Nonempty
    (Q.obj (test a 1) ⊗ Q.obj (test m d) ≅ Q.obj (test (a+m) (d+1))) := by
  obtain ⟨e⟩ := tensor_test a m d
  exact ⟨Functor.Monoidal.μIso D ⟨_,test_cof B.cof a 1⟩ ⟨_,test_cof B.cof m d⟩ ≪≫ Q.mapIso e⟩
end
end Spheres
namespace Coherence
section
variable {P : ℤ → Type*} (f : ∀ i, P i ≃ P (i+1)) (a : P 0)
def down (i k : ℤ) (h : i+1 = k) : P k → P i :=
  fun x => (f i).symm (h.symm ▸ x)
def extend (i : ℤ) : P i :=
  Int.inductionOn' i 0 a (fun k _ => f k) (fun k _ => down f (k-1) k (by omega))

lemma start : extend f a 0 = a := Int.inductionOn'_self
lemma next (i : ℤ) : extend f a (i+1) = f i (extend f a i) := by
  by_cases h : 0 ≤ i
  · exact Int.inductionOn'_add_one h
  have prev (k : ℤ) (hk : k ≤ 0) : extend f a (k-1) =
      down f (k-1) k (by omega) (extend f a k) := Int.inductionOn'_sub_one hk
  have hh (k l : ℤ) (hk : k ≤ 0) (hl : k-1 = l) :
      extend f a l = down f l k (by omega) (extend f a k) := by
    subst l
    exact prev k hk
  rw [hh (i+1) i (by omega) (by omega)]
  exact (Equiv.apply_symm_apply _ _).symm
end

lemma allInt (P : ℤ → Prop) (h : P 0) (s : ∀ i, P (i+1) ↔ P i) (i : ℤ) : P i := by
  induction i using Int.inductionOn' (b := 0) with
  | zero => exact h
  | succ i _ ih => exact (s i).mpr ih
  | pred i _ ih => exact (s (i-1)).mp (by simpa)

variable {V : Type*} [Category* V] [MonoidalCategory V] {T : V} {S : ℤ → V}
  (z : S 0 ≅ 𝟙_ V) (u : ∀ i, S (i+1) ≅ T ⊗ S i)
  [(tensorLeft T).Full] [(tensorLeft T).Faithful]

def step (j i : ℤ) : (S (i+j) ≅ S i ⊗ S j) ≃ (S (i+1+j) ≅ S (i+1) ⊗ S j) :=
  (Functor.FullyFaithful.ofFullyFaithful (tensorLeft T)).isoEquiv.trans
    (Iso.isoCongr ((u (i+j)).symm ≪≫ eqToIso (congrArg S (by omega)))
      ((α_ T (S i) (S j)).symm ≪≫ whiskerRightIso (u i).symm (S j)))

def base (j : ℤ) : S (0+j) ≅ S 0 ⊗ S j :=
  eqToIso (congrArg S (zero_add j)) ≪≫ (λ_ _).symm ≪≫ whiskerRightIso z.symm (S j)

def add (i j : ℤ) : S (i+j) ≅ S i ⊗ S j :=
  extend (P := fun i => S (i+j) ≅ S i ⊗ S j) (step u j) (base z j) i

def cut (i j k : ℤ) (h : k = i+j) : S k ⟶ S i ⊗ S j :=
  eqToHom (congrArg S h) ≫ (add z u i j).hom

lemma cut_zero (j : ℤ) :
    cut z u 0 j j (by omega) = (λ_ _).inv ≫ z.inv ▷ S j := by
  simp [cut,add,start,base]

lemma cut_step (i j k : ℤ) (h : k = i+j) :
    cut z u (i+1) j (k+1) (by omega) = (u k).hom ≫ T ◁ cut z u i j k h ≫
      (α_ T (S i) (S j)).inv ≫ (u i).inv ▷ S j := by
  subst k
  simp [cut,add,next,step]
  rfl

lemma left (i : ℤ) :
    (add z u 0 i).hom ≫ z.hom ▷ S i ≫ (λ_ _).hom = eqToHom (congrArg S (zero_add i)) := by
  simp [add,start,base]

lemma right (i : ℤ) :
    cut z u i 0 i (by omega) ≫ S i ◁ z.hom ≫ (ρ_ _).hom = 𝟙 _ := by
  revert i
  apply allInt
  · rw [cut_zero]
    rw [Category.assoc,← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc]
    rw [rightUnitor_naturality,show (ρ_ (𝟙_ V)).hom = (λ_ (𝟙_ V)).hom by monoidal]
    simp
  intro i
  rw [cut_step z u i 0 i (by omega)]
  have h : (u i).hom ≫ T ◁ cut z u i 0 i (by omega) ≫
        (α_ T (S i) (S 0)).inv ≫ (u i).inv ▷ S 0 ≫ S (i+1) ◁ z.hom ≫ (ρ_ _).hom =
      (u i).hom ≫ T ◁ (cut z u i 0 i (by omega) ≫ S i ◁ z.hom ≫ (ρ_ _).hom) ≫ (u i).inv := by
    rw [← whisker_exchange_assoc]
    monoidal
  simp only [Category.assoc]
  rw [h,← cancel_epi (u i).inv,← cancel_mono (u i).hom]
  simp only [Iso.inv_hom_id_assoc,Category.comp_id,Iso.inv_hom_id,Category.assoc]
  constructor
  · intro he; apply (tensorLeft T).map_injective; simpa using he
  · intro he; rw [he]; simp

lemma assoc (j k i : ℤ) :
    ∀ l n : ℤ, ∀ h : l = i+j, ∀ g : n = l+k,
    cut z u l k n g ≫ cut z u i j l h ▷ S k ≫ (α_ _ _ _).hom =
      cut z u i (j+k) n (by omega) ≫ S i ◁ (add z u j k).hom := by
  revert i
  apply allInt
  · intro l n h g
    have hl : l = j := by omega
    subst hl; subst g
    rw [cut_zero,cut_zero]
    simp only [cut,eqToHom_refl,Category.id_comp,comp_whiskerRight,Category.assoc]
    rw [← whisker_exchange]
    monoidal
  intro i
  let R (i l n : ℤ) (h : l = i+j) (g : n = l+k) :=
    cut z u l k n g ≫ cut z u i j l h ▷ S k ≫ (α_ _ _ _).hom =
      cut z u i (j+k) n (by omega) ≫ S i ◁ (add z u j k).hom
  have hs (l n : ℤ) (h : l = i+j) (g : n = l+k) :
      R (i+1) (l+1) (n+1) (by omega) (by omega) ↔ R i l n h g := by
    let e := (u i).inv ▷ (S j ⊗ S k)
    let a := (α_ T (S i) (S j ⊗ S k)).inv
    have cancel (x y : S n ⟶ S i ⊗ S j ⊗ S k) :
        (u n).hom ≫ T ◁ x ≫ a ≫ e = (u n).hom ≫ T ◁ y ≫ a ≫ e ↔ x = y := by
      rw [cancel_epi,← Category.assoc,← Category.assoc (T ◁ y),cancel_mono,cancel_mono]
      exact (tensorLeft T).map_injective.eq_iff
    unfold R
    rw [← cancel,cut_step z u l k n g,cut_step z u i j l h,
      cut_step z u i (j+k) n (by omega)]
    unfold a e
    apply iff_of_eq
    congr 1
    · simp only [comp_whiskerRight,Category.assoc, inv_hom_whiskerRight_assoc]
      monoidal
    · simp only [Category.assoc]
      rw [← whisker_exchange]
      monoidal
  constructor
  · intro p l n h g
    exact (hs l n h g).mp (p _ _ _ _)
  · intro p l n h g
    have ht := (hs (l-1) (n-1) (by omega) (by omega)).mpr (p _ _ _ _)
    rw! [sub_add_cancel, sub_add_cancel] at ht
    unfold R at ht
    simpa using ht

end Coherence

section
variable [MonoidalCategory H] [SymmetricCategory H]

def tensorCancel {T U : H} (w : T ⊗ U ≅ 𝟙_ H) :
    tensorLeft U ⋙ tensorLeft T ≅ 𝟭 H :=
  NatIso.ofComponents (fun X => (α_ T U X).symm ≪≫ (w ▷ᵢ X) ≪≫ λ_ X) (by
    intro X Y f
    change T ◁ U ◁ f ≫ _ = _ ≫ f
    simp only [Iso.trans_hom,Iso.symm_hom,whiskerRightIso_hom]
    rw [associator_inv_naturality_right_assoc,whisker_exchange_assoc]
    simp)

lemma tensorEquivalence {T U : H} (w : T ⊗ U ≅ 𝟙_ H) : (tensorLeft T).IsEquivalence := by
  let e := CategoryTheory.Equivalence.mk (tensorLeft T) (tensorLeft U)
    (tensorCancel ((β_ _ _) ≪≫ w)).symm (tensorCancel w)
  exact e.isEquivalence_functor

omit [SymmetricCategory H] in
lemma gradingOfStep (S : ℤ → H) (z : S 0 ≅ 𝟙_ H) (T : H)
    [(tensorLeft T).IsEquivalence] (u : ∀ i, S (i+1) ≅ T ⊗ S i)
    (P : ℤ → H ⥤ AddCommGrpCat.{0})
    (e : ∀ j, Q ⋙ P j ≅ restriction ⋙ stableGroupFunctor j)
    (b : ∀ j, (P j ⋙ forget AddCommGrpCat).CorepresentableBy (S j)) :
    Nonempty Grading := by
  refine ⟨⟨S,z,Coherence.add z u,P,e,fun i _ => (b i).homEquiv.symm,
    fun i _ _ f x => ((b i).homEquiv_symm_comp x f).symm,?_,Coherence.left z u,?_⟩⟩
  · intro i j k
    simpa only [Coherence.cut,eqToHom_refl,Category.id_comp,Category.assoc] using
      Coherence.assoc z u j k i (i+j) (i+j+k) rfl rfl
  · intro i
    have h := Coherence.right z u i
    unfold Coherence.cut at h
    rw [Category.assoc] at h
    rw [← cancel_epi (eqToHom (congrArg S (add_zero i).symm)),h]
    simp
end

section
open IndexGeometry.TOP05.Convolution Spheres StableModelSpec
local instance : MonoidalCategory C := mon
local instance : SymmetricCategory C := sym

theorem sphereGrading [ModelCategory C] [(cofibrantObjects C).IsMonoidal]
    [MonoidalCategory H] [SymmetricCategory H] [D.Braided] (B : Presentation)
    (ho : ∀ Y : C, IsFibrant Y → isOmegaSpectrum (restrict Y))
    (L : Stabilizer restriction.{0} 0) (w : orthWeak L.map) :
    Nonempty Grading := by
  have : Q.IsLocalization (weakEquivalences C) := by rw [B.weak]; infer_instance
  choose P e using stableGroups
  let c := fun j => (e j).some
  let S (j : ℤ) := Q.obj (Spheres.A j 0)
  let T := Q.obj (test 0 1)
  let one := testUnit B L w
  obtain ⟨t⟩ := tensorSphere B 0 1 0
  have : (tensorLeft T).IsEquivalence := tensorEquivalence (t ≪≫ one)
  obtain ⟨a⟩ := tensorSphere B 1 1 1
  let z : S 0 ≅ 𝟙_ H := a.symm ≪≫ (one ⊗ᵢ one) ≪≫ λ_ _
  have step (i : ℤ) : Nonempty (S (i+1) ≅ T ⊗ S i) := by
    obtain ⟨v⟩ := tensorSphere B 0 (tailStart i + 0) (excessDegree i + 0 + 2)
    have h := tail_degree i 0
    exact ⟨(corep (c (i+1)) 0 B.cof ho).uniqueUpToIso
      (corepOfDegree (c (i+1)) B.cof ho (0 + (tailStart i + 0)) (excessDegree i + 0 + 2 + 1)
        (by omega) (by omega)) ≪≫ v.symm⟩
  exact gradingOfStep S z T (fun i => (step i).some) P c (fun i => corep (c i) 0 B.cof ho)
end

section
open IndexGeometry.TOP05.Convolution
local instance : MonoidalCategory C := mon
local instance : SymmetricCategory C := sym
open DerivedSmash

/-- Keep the actual convolution, its coordinate maps and the sphere
identification fixed when choosing the derived monoidal structure. -/
theorem canonicalPresentation :
    ∃ (_ : ModelCategory C) (_ : (cofibrantObjects C).IsMonoidal)
      (_ : MonoidalCategory H) (_ : SymmetricCategory H)
      (_ : (CofibrantObject.ι ⋙ Q).Braided) (B : Presentation),
      B.day = canonical ∧ B.sphere = (fun _ => Homeomorph.refl _) ∧
      ∃ (G : Grading), ∀ (M : H) (m : MonObj M), (β_ M M).hom ≫ m.mul = m.mul → products G M m := by
  obtain ⟨gen,stab,_,_,_,_,fib,_,mc,hw,hf,hc,loc⟩ := StableModel.both.{0}.2
  let cl : MonoidalClosed C :=
    ⟨fun X => ⟨rightF X,(adj X).ofNatIsoLeft (BraidedCategory.tensorLeftIsoTensorRight X).symm⟩⟩
  have maps : ∀ {A B X Y : C} (f : A ⟶ B) (g : X ⟶ Y),
      PushoutProductSpec.induced (canonical A X) (canonical B Y) f g (f ⊗ₘ g) :=
    fun {_ _ _ _} f g => mulP f g
  have box : BoxLaw C := boxOfDay hw hc canonical maps
  have sphereCo : IsCofibrant (𝟙_ C) := by
    rw [isCofibrant_iff,cofibration_iff,hc]
    exact PushoutProduct.sphereCofibrant sphere (fun _ => Homeomorph.refl _)
      (fun _ => rfl) (fun _ _ _ _ => rfl) _ initialIsInitial _
  let cm : (cofibrantObjects C).IsMonoidal :=
    { prop_unit := sphereCo
      prop_tensor X Y hX hY := leftObj _ (leftTensor box X hX) Y hY }
  obtain ⟨ht,hs,br,R,a,_,_,_,ess,_⟩ := descend Q box
  let B : Presentation := ⟨canonical,fun _ => Homeomorph.refl _,fun _ => rfl,
    fun _ _ _ _ => rfl,maps,hw,hc,stableComparison.symm,
    Localization.fac _ invertRestriction orthQ⟩
  have ho (Y : C) (hy : IsFibrant Y) : isOmegaSpectrum (restrict Y) := by
    apply (fib _ terminalIsTerminal Y (terminal.from Y)).mp
    rw [← hf,← fibration_iff,← isFibrant_iff]
    exact hy
  obtain ⟨G⟩ := sphereGrading B ho (gen.lambda 0) (stab 0)
  refine ⟨mc,cm,ht,hs,br,B,rfl,rfl,G,?_⟩
  obtain ⟨p,b,z⟩ := additiveCategory
  have mp : MonoidalPreadditive H := by
    apply additiveSmash
    intro X
    obtain ⟨Y,⟨e⟩⟩ := ess X
    have := (a Y).isLeftAdjoint
    exact Functor.isLeftAdjoint_of_iso ((tensoringLeft H).mapIso e)
  exact externalProducts G
end
namespace Interpolation
open JointGeometry.StableModels
open private cylinder cylinderMk continuous_cylinderMk cylinderMk_point cylinder_isCGWH
  cylinderEndpoint cylinderProjection cylinder_projection_homotopy piMap_eq_of_basedHomotopy
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableModels

variable (X : ℕ → BasedSpace.{0}) (cg : ∀ n, IsCGWH (X n))
  (d : ∀ n, I → BasedMap (suspension (X n)) (X (n+1)))
  (hc : ∀ n, Continuous (fun p : I × I × X n => d n p.1 (suspMk _ p.2.1 p.2.2)))

def fiber (t : I) : U := ⟨⟨X,fun n => d n t⟩,cg⟩

def action (n : ℕ) : C(I × cylinder (X n),cylinder (X (n+1))) :=
  liftInterval (r := collapseRel fun p : I × X n => p.2 = (X n).point)
    ⟨fun p => cylinderMk _ p.2.1 (d n p.2.1 (suspMk _ p.1 p.2.2)),
     (continuous_cylinderMk _).comp (continuous_snd.fst.prodMk
       ((hc n).comp (continuous_snd.fst.prodMk (continuous_fst.prodMk continuous_snd.snd))))⟩
    (by
      rintro t ⟨s,x⟩ ⟨u,y⟩ ⟨a,b⟩
      change x = (X n).point at a
      change y = (X n).point at b
      subst x y
      change cylinderMk _ s (d n s (suspMk _ t (X n).point)) =
        cylinderMk _ u (d n u (suspMk _ t (X n).point))
      rw [suspMk_eq_point (.inr (.inr rfl)),BasedMap.point_eq,BasedMap.point_eq,
        cylinderMk_point,cylinderMk_point])

def total : U where
  obj := {
    stage := fun n => cylinder (X n)
    structureMap := fun n => suspDesc (action X d hc n) (by
      rintro ⟨t,y⟩ h
      change t = 0 ∨ t = 1 ∨ y = (cylinder (X n)).point at h
      rcases h with h|h|rfl
      · refine Quot.inductionOn y fun p => ?_
        change cylinderMk _ p.1 (d n p.1 (suspMk _ t p.2)) = _
        rw [suspMk_eq_point (.inl h),BasedMap.point_eq,cylinderMk_point]
      · refine Quot.inductionOn y fun p => ?_
        change cylinderMk _ p.1 (d n p.1 (suspMk _ t p.2)) = _
        rw [suspMk_eq_point (.inr (.inl h)),BasedMap.point_eq,cylinderMk_point]
      · change cylinderMk _ 0 (d n 0 (suspMk _ t (X n).point)) = _
        rw [suspMk_eq_point (.inr (.inr rfl)),BasedMap.point_eq,cylinderMk_point]) }
  property n := cylinder_isCGWH _ (cg n)

def incl (t : I) : fiber X cg d t ⟶ total X cg d hc :=
  ObjectProperty.homMk ⟨fun n => (cylinderEndpoint (fiber X cg d t) t).hom.level n,
    fun _ _ _ => rfl⟩

lemma stable (t : I) : stableEquivalences (incl X cg d hc t) := by
  intro j
  let E := fiber X cg d t
  let f := stablePiNatTrans (incl X cg d hc t).hom j
  have h (r : ℕ) : IsIso (f.app r) := by
    let n := tailStart j + r
    let k := excessDegree j + r
    let v := (cylinderProjection E).hom.level n
    let i := (cylinderEndpoint E t).hom.level n
    let i₀ := (cylinderEndpoint E 0).hom.level n
    have a : i₀.hom.HomotopicRel i.hom {(X n).point} := by
      refine ⟨{ toFun := fun p => cylinderMk _ (p.1 * t) p.2
                continuous_toFun := (continuous_cylinderMk _).comp
                  ((continuous_fst.mul continuous_const).prodMk continuous_snd)
                map_zero_left := ?_
                map_one_left := ?_
                prop' := ?_ }⟩
      · intro x; rw [zero_mul]; rfl
      · intro x; rw [one_mul]; rfl
      · rintro s x (rfl : x = _)
        exact (cylinderMk_point _ _).trans (cylinderMk_point _ _).symm
    obtain ⟨a⟩ := a
    have eq : piMap (i.comp v) k = piMap (BasedMap.id (cylinder (X n))) k := by
      refine Eq.trans (b := piMap (i₀.comp v) k) ?_ (piMap_eq_of_basedHomotopy ((cylinder_projection_homotopy E).level n) k)
      apply MonoidHom.ext; rintro ⟨l⟩
      exact DFunLike.congr_fun (piMap_eq_of_basedHomotopy a k).symm (piMap v k (Quotient.mk' l))
    refine ⟨⟨AddCommGrpCat.ofHom (piMap v k).toAdditive,?_,?_⟩⟩
    · apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; rintro ⟨l⟩; rfl
    · apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; rintro ⟨l⟩
      exact DFunLike.congr_fun eq (Quotient.mk' l)
  have : IsIso f := NatIso.isIso_of_isIso_app _
  change IsIso (colimMap f)
  infer_instance

open LevelModel Spaces
def param : Spaces.Objects.{0} :=
  ⟨plus (TopCat.of I),inferInstanceAs (UCompactlyGeneratedSpace.{0} (I ⊕ PUnit.{1})),
    weakHausdorff_of_t2 (A := I ⊕ PUnit.{1})⟩

def atT (t : I) : param.val := Sum.inl t

def pathMap (Y : BasedSpace.{0}) (hy : IsCGWH Y) :
    BasedMap Y (mappingSpace param.val (cylinder Y)) := by
  let g (x : Y) : BasedMap param.val (cylinder Y) :=
    ⟨⟨Sum.elim (fun t : I => cylinderMk Y t x) (fun _ => (cylinder Y).point),
      continuous_sum_dom.mpr ⟨(continuous_cylinderMk Y).comp (continuous_id.prodMk continuous_const),
        continuous_const⟩⟩,rfl⟩
  have := hy.1
  refine ⟨⟨g,(mapTest param.property g).mpr ?_⟩,?_⟩
  · have h : Continuous (fun p : (I ⊕ PUnit.{1}) × Y => g p.2 p.1) := by
      apply Homeomorph.sumProdDistrib.symm.isQuotientMap.continuous_iff.mpr
      exact continuous_sum_dom.mpr ⟨continuous_cylinderMk Y,continuous_const⟩
    exact fun T a s => h.comp (a.continuous.prodMk s.continuous)
  · apply BasedMap.ext
    rintro (t|_)
    · exact cylinderMk_point _ t
    · rfl

lemma readSame (Y : U) :
    L.map (seqRead param Y (atT 0)) = L.map (seqRead param Y (atT 1)) := by
  apply localized_maps_eq_of_homotopy
  refine {
    level := fun n => {
      toFun := fun p => (show BasedMap param.val (Y.obj.stage n) from p.2) (atT p.1)
      continuous_toFun := ?_
      map_zero_left := fun _ => rfl
      map_one_left := fun _ => rfl
      prop' := by
        rintro t x (rfl : x = _)
        rfl }
    commute := fun n s t x => (seqRead param Y (atT s)).hom.commute n t x }
  have := ((seqCotensor param Y).property n).1
  have := compactLeft I ((seqCotensor param Y).obj.stage n)
  apply continuous_from_uCompactlyGeneratedSpace.{0}
  intro T a
  exact readCont param _ T ⟨_,continuous_inl.comp a.continuous.fst⟩ ⟨_,a.continuous.snd⟩

def iso : L.obj (fiber X cg d 0) ≅ L.obj (fiber X cg d 1) := by
  let : L.IsLocalization stableEquivalences :=
    inferInstanceAs (stableEquivalences.{0}.Q.IsLocalization stableEquivalences)
  have hi (t : I) : IsIso (L.map (incl X cg d hc t)) :=
    Localization.inverts L stableEquivalences _ (stable X cg d hc t)
  exact asIso (L.map (incl X cg d hc 0)) ≪≫ (asIso (L.map (incl X cg d hc 1))).symm

lemma onStage [ModelCategory C] {n : ℕ} (g : Generator (fiber X cg d 1) n)
    (f : g.P ⟶ fiber X cg d 0) (h : ∀ x, f.hom.level n (g.gen x) = x) :
    L.map f ≫ (iso X cg d hc).hom = L.map g.includeLevel := by
  let Y := total X cg d hc
  let l := pathMap (X n) (cg n)
  obtain ⟨u,hu,_⟩ := g.universal (seqCotensor param Y) l
  have p (t : I) (a : g.P ⟶ fiber X cg d t) (ha : ∀ x, a.hom.level n (g.gen x) = x) :
      a ≫ incl X cg d hc t = u ≫ seqRead param Y (atT t) := by
    let b : BasedMap (X n) (Y.obj.stage n) := (incl X cg d hc t).hom.level n
    apply (g.universal Y b).unique
    · intro x; exact congrArg b (ha x)
    · intro x; exact congrArg ((seqRead param Y (atT t)).hom.level n) (hu x)
  have eq : L.map (f ≫ incl X cg d hc 0) = L.map (g.includeLevel ≫ incl X cg d hc 1) := by
    rw [p 0 f h,p 1 g.includeLevel g.eval,L.map_comp,L.map_comp,readSame]
  let : L.IsLocalization stableEquivalences :=
    inferInstanceAs (stableEquivalences.{0}.Q.IsLocalization stableEquivalences)
  have hi (t : I) : IsIso (L.map (incl X cg d hc t)) :=
    Localization.inverts L stableEquivalences _ (stable X cg d hc t)
  change L.map f ≫ L.map (incl X cg d hc 0) ≫ inv (L.map (incl X cg d hc 1)) = _
  rw [← Category.assoc,← L.map_comp,eq,L.map_comp,Category.assoc,IsIso.hom_inv_id,Category.comp_id]
end Interpolation

namespace Reparametrize
open private lineCoord lineCoord_mono lineCoord_surj from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomLevels
def interior (r : ℝ) : I :=
  let x := orderIsoIooNegOneOne ℝ r
  ⟨(x.val+1)/2,by constructor <;> linarith [x.property.1,x.property.2]⟩

lemma bounds (r : ℝ) : 0 < interior r ∧ interior r < 1 := by
  let x := orderIsoIooNegOneOne ℝ r
  change 0 < (x.val + 1)/2 ∧ (x.val + 1)/2 < 1
  constructor <;> linarith [x.property.1,x.property.2]

def coord (t : I) : I :=
  if t = 0 then 0 else if t = 1 then 1 else interior (chart t)

@[simp] lemma atZero : coord 0 = 0 := by simp [coord]
@[simp] lemma atOne : coord 1 = 1 := by simp [coord]

lemma coord_cont : Continuous coord := by
  have mono : StrictMono coord := by
    intro a b h
    have hb : b ≠ 0 := (lt_of_le_of_lt bot_le h).ne'
    have ha : a ≠ 1 := (lt_of_lt_of_le h le_top).ne
    by_cases he : a = 0
    · rw [he,atZero]
      by_cases k : b = 1
      · rw [k,atOne]; exact zero_lt_one
      simpa [coord,hb,k] using (bounds (chart b)).1
    by_cases k : b = 1
    · rw [k,atOne]
      simpa [coord,ha,he] using (bounds (chart a)).2
    have hc : chart a < chart b := lineCoord_mono
      (a := ⟨a,lt_of_le_of_ne bot_le (Ne.symm he),lt_of_le_of_ne le_top ha⟩)
      (b := ⟨b,lt_of_le_of_ne bot_le hb.symm,lt_of_le_of_ne le_top k⟩) h
    have hl := (orderIsoIooNegOneOne ℝ).strictMono hc
    simp only [coord,ite_eq_right he,ite_eq_right hb,ite_eq_right ha,ite_eq_right k,interior]
    exact div_lt_div_of_pos_right (add_lt_add_left (show ((orderIsoIooNegOneOne ℝ (chart a)).val) < _ from hl) 1) (by norm_num)
  have sur : Function.Surjective coord := by
    intro y
    by_cases a : y = 0
    · exact ⟨0,atZero.trans a.symm⟩
    by_cases b : y = 1
    · exact ⟨1,atOne.trans b.symm⟩
    have l : 0 < (y : ℝ) := (show (0 : I) < y from lt_of_le_of_ne bot_le (Ne.symm a))
    have u : (y : ℝ) < 1 := (show y < (1 : I) from lt_of_le_of_ne le_top b)
    let z : Set.Ioo (-1 : ℝ) 1 := ⟨2*y.val-1,by constructor <;> linarith⟩
    obtain ⟨t,ht⟩ := lineCoord_surj ((orderIsoIooNegOneOne ℝ).symm z)
    refine ⟨t.val,?_⟩
    rw [coord,ite_eq_right t.property.1.ne',ite_eq_right t.property.2.ne]
    change interior (lineCoord t) = y
    rw [ht]
    apply Subtype.ext
    simp [interior,z]
  exact (mono.orderIsoOfSurjective coord sur).continuous

lemma reindex (n : ℕ) (t : I) (ht : t ≠ 0) (ht' : t ≠ 1) :
    OrthogonalSpec.circle n (coord t) = OnePoint.some (standard n (chart t)) := by
  let z := orderIsoIooNegOneOne ℝ (chart t)
  have he : 2 * (coord t).val - 1 = z.val := by
    rw [coord,ite_eq_right ht,ite_eq_right ht']
    change 2 * ((z.val + 1)/2) - 1 = _
    ring
  unfold OrthogonalSpec.circle
  rw [dite_eq_left (he.symm ▸ z.property)]
  have eq : (⟨_,he.symm ▸ z.property⟩ : Set.Ioo (-1 : ℝ) 1) = z := Subtype.ext he
  rw [eq]
  simp [z]

open Interpolation
def mix (t s : I) := Set.Icc.convexComb t (coord t) s
lemma cont : Continuous (fun p : I × I => mix p.1 p.2) :=
  Set.Icc.continuous_convexComb_prod.comp
    (continuous_fst.prodMk ((coord_cont.comp continuous_fst).prodMk continuous_snd))

variable (M : C)
def family (n : ℕ) (s : I) : BasedMap (suspension (M.val.level n)) (M.val.level (n+1)) :=
  suspDesc ⟨fun p => M.val.act (OrthogonalSpec.circle n (mix p.1 s)) p.2,
    (M.property.continuous _ _).comp (((continuous_circle n).comp
      (cont.comp (continuous_fst.prodMk continuous_const))).prodMk continuous_snd)⟩
    (by
      rintro ⟨t,x⟩ h
      change M.val.act (OrthogonalSpec.circle n (mix t s)) x = _
      rcases (show t = 0 ∨ t = 1 ∨ x = _ from h) with rfl|rfl|rfl
      · rw [show OrthogonalSpec.circle n (mix 0 s) = ∞ by simp [mix,OrthogonalSpec.circle]]
        exact M.property.infinity _ _ _
      · rw [show OrthogonalSpec.circle n (mix 1 s) = ∞ by norm_num [mix,OrthogonalSpec.circle]]
        exact M.property.infinity _ _ _
      · exact M.property.based _)

lemma family_cont (n : ℕ) :
    Continuous (fun p : I × I × M.val.level n => family M n p.1 (suspMk _ p.2.1 p.2.2)) :=
  (M.property.continuous _ _).comp (((continuous_circle n).comp
    (cont.comp (continuous_snd.fst.prodMk continuous_fst))).prodMk continuous_snd.snd)

lemma family_zero : (fun n => family M n 0) = (restrict M).obj.structureMap := by
  funext n
  apply BasedMap.ext
  intro z
  refine Quot.inductionOn z fun p => ?_
  change M.val.act (OrthogonalSpec.circle n (mix p.1 0)) p.2 =
    M.val.act (OrthogonalSpec.circle n p.1) p.2
  simp [mix]

abbrev shifted := fiber M.val.level (restrict M).property (family M) 1

lemma shift_eq (n : ℕ) (t : I) (ht : t ≠ 0) (ht' : t ≠ 1) (x : M.val.level n) :
    (shifted M).obj.structureMap n (suspMk _ t x) =
      M.val.act (OnePoint.some (standard n (chart t))) x := by
  change M.val.act (OrthogonalSpec.circle n (mix t 1)) x = _
  rw [mix,Set.Icc.convexComb_one,reindex n t ht ht']

lemma comparison [ModelCategory C] :
    ∃ e : L.obj (restrict M) ≅ L.obj (shifted M),
    ∀ (n : ℕ) (g : Generator (shifted M) n) (f : g.P ⟶ restrict M),
    (∀ x, f.hom.level n (g.gen x) = x) → L.map f ≫ e.hom = L.map g.includeLevel := by
  suffices ∀ (a : ∀ n, BasedMap (suspension (M.val.level n)) (M.val.level (n+1))),
      (fun n => family M n 0) = a →
      let Y : U := ⟨⟨M.val.level,a⟩,(restrict M).property⟩
      ∃ e : L.obj Y ≅ L.obj (shifted M),
      ∀ (n : ℕ) (g : Generator (shifted M) n) (f : g.P ⟶ Y),
      (∀ x, f.hom.level n (g.gen x) = x) → L.map f ≫ e.hom = L.map g.includeLevel from
    this _ (family_zero M)
  rintro a rfl
  exact ⟨iso _ (restrict M).property (family M) (family_cont M),
    fun _ g f => onStage _ _ _ (family_cont M) g f⟩
end Reparametrize
section
open IndexGeometry.TOP05.Convolution Reparametrize
open private smashQ from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SpaceBridge

local instance : MonoidalCategory C := mon
local instance : SymmetricCategory C := sym

lemma block_ext [ModelCategory C] {E : U} {a b : ℕ}
    (g : Generator E a) (h : Generator E b) {Y : C} (f k : g.F.obj ⊗ h.F.obj ⟶ Y)
    (he : ∀ x y, (show OrthogonalSpec.Map _ _ from f).level (a+b)
      (p _ _ a b (point g x) (point h y)) = (show OrthogonalSpec.Map _ _ from k).level (a+b)
      (p _ _ a b (point g x) (point h y))) : f = k := by
  apply (cancel_epi (blockIso g h).hom).mp
  apply (Enriched.freeEquiv (K := spaceSmash (stageSpace E a) (stageSpace E b))
    (X := Y) (a := a+b)).injective
  change onBlocks g h f = onBlocks g h k
  apply BasedMap.ext
  intro z
  obtain ⟨⟨x,y⟩,rfl⟩ := (smashQ (E.obj.stage a) (E.obj.stage b)).surjective z
  exact (onBlocks_eval g h f x y).trans ((he x y).trans (onBlocks_eval g h k x y).symm)

variable {T : ℕ → ℕ → Type} [∀ r N, TopologicalSpace (T r N)]
    {ev : ∀ r N, Frame ℝ r N × Std ℝ r → T r N} {A : Tower ℝ T ev}

lemma rightUnit (R : ThomRingSpec.Ring A) (a : ℕ) (x : A.level a) :
    R.mul a 0 x (R.η 0 (OnePoint.some 0)) = x := by
  have h : (finAddFlip : Fin (0+a) ≃ Fin (a+0)) = finCongr (Nat.zero_add a) := by
    ext i
    obtain ⟨k,hk⟩ := i
    rw [finAddFlip_apply_mk_right (Nat.zero_le _) hk]
    rfl
  rw [← R.symm,h]
  exact R.one a x

theorem realOfAction [ModelCategory C] [(cofibrantObjects C).IsMonoidal]
    [MonoidalCategory H] [SymmetricCategory H] [D.Braided]
    (B : Presentation) (dayEq : B.day = canonical)
    (unitEq : B.sphere = fun _ => Homeomorph.refl _)
    (G : Grading) (prod : ∀ (M : H) (m : MonObj M), (β_ M M).hom ≫ m.mul = m.mul → products G M m)
    (R : ThomRingSpec.Ring A) (red : A.finiteReduction) (blocks : A.blocks)
    (cmp : ThomRingSpec.comparison R) (w : RealThomActions.Action R) :
    realCase B G T ev := by
  let M : C := ⟨⟨A.level,w.act⟩,w.valid⟩
  let q : Pairing M M M := ⟨R.mul,R.cont,R.left,R.right,w.natural⟩
  let η := R.η 0 (OnePoint.some 0)
  obtain ⟨u,hu⟩ := sphereMap B M η
  have h₁ (a : ℕ) (x : M.val.level a) :
      q.pair a 0 x ((show OrthogonalSpec.Map _ _ from u).level 0 tip) = x := by
    rw [unitEq] at hu
    exact (congrArg (q.pair a 0 x) hu).trans (rightUnit R a x)
  have h₂ (a b : ℕ) (x : M.val.level a) (y : M.val.level b) :
      M.val.act (sw b a) (q.pair b a y x) = q.pair a b x y :=
    (w.flip b a _).trans (R.symm b a y x)
  have h₃ (a b c : ℕ) (x : M.val.level a) (y : M.val.level b) (z : M.val.level c) :
      q.pair (a+b) c (q.pair a b x y) z =
        M.val.act (re a b c) (q.pair a (b+c) x (q.pair b c y z)) := by
    change R.mul _ _ (R.mul _ _ x y) z = w.act _ (R.mul _ _ x (R.mul _ _ y z))
    rw [show re a b c = RealThomActions.associateBlocks a b c from rfl,
      w.reassoc, ← R.assoc, ← R.comp]
    exact (R.id _ _).symm
  obtain ⟨m,hm,hs,hp⟩ := ringOfPairing M q u h₁ h₂ h₃
  let E := shifted M
  refine ⟨A,R,E.obj.structureMap,red,blocks,cmp,?_,?_⟩
  · intro n t h k x
    exact (shift_eq M n t h k x).trans (w.insert n _ x)
  obtain ⟨g⟩ := freeLevels (A := A) B E id (fun _ => rfl)
  obtain ⟨e,he⟩ := Reparametrize.comparison M
  choose f hf _ using fun r => (g r).orthFree M (BasedMap.id (A.level r))
  refine realizeOrthogonal B G prod R E id (fun _ => rfl) (fun _ _ => rfl) rfl g M m hs e f
    (fun r => he _ (g r) _ (hf r)) ?_ ?_
  · intro v hv
    apply congrArg Q.map
    rw [hm]
    apply (Spheres.atUnit_bijective B M).1
    exact hu.trans ((congrArg ((show OrthogonalSpec.Map _ _ from f 0).level 0)
      (eq_of_heq hv)).trans (hf 0 η)).symm
  · intro r s b hb
    apply congrArg Q.map
    apply block_ext (g r) (g s)
    intro x y
    rw [dayEq] at hb
    have eb : (show OrthogonalSpec.Map _ _ from b).level (r+s)
        (p _ _ r s (point (g r) x) (point (g s) y)) =
        point (g (r+s)) (R.mul r s x y) := eq_of_heq (hb x y)
    refine Eq.trans ?_ ((congrArg ((show OrthogonalSpec.Map _ _ from f (r+s)).level (r+s))
      eb).trans (hf (r+s) _)).symm
    change (show OrthogonalSpec.Map _ _ from m.mul).level (r+s)
      ((mul (f r) (f s)).level _ _) = _
    erw [mulP (f r) (f s) r s (point (g r) x) (point (g s) y),hf r x,hf s y,hp]
    rfl

/-- A spectrum map respects a change between equal level indices, in
particular between the two expressions for the real dimension of a
complex block sum. -/
lemma level_heq {X Y : C} (f : X ⟶ Y) {i j : ℕ} (e : i = j)
    {x : X.val.level i} {y : X.val.level j} (h : HEq x y) :
    HEq ((show OrthogonalSpec.Map _ _ from f).level i x)
      ((show OrthogonalSpec.Map _ _ from f).level j y) := by
  subst j
  rw [eq_of_heq h]

lemma onBlocks_eq [ModelCategory C] {E : U} {a b : ℕ}
    (g : Generator E a) (h : Generator E b) {Y : C} (f : g.F.obj ⊗ h.F.obj ⟶ Y)
    (v : BasedMap (smash (E.obj.stage a) (E.obj.stage b)) (Y.val.level (a+b)))
    (hv : ∀ x y, (show OrthogonalSpec.Map _ _ from f).level (a+b)
      (p _ _ a b (point g x) (point h y)) =
      v (pairClass (X := E.obj.stage a) (Y := E.obj.stage b) x y)) :
    onBlocks g h f = v := by
  apply BasedMap.ext
  intro z
  obtain ⟨⟨x,y⟩,rfl⟩ := (smashQ (E.obj.stage a) (E.obj.stage b)).surjective z
  exact (onBlocks_eval g h f x y).trans (hv x y)

/-- The stable comparison on the even generators identifies the unit
and the localized product with the zero plane and the complex block sum. -/
theorem complexOfModel [ModelCategory C] [(cofibrantObjects C).IsMonoidal]
    [MonoidalCategory H] [SymmetricCategory H] [D.Braided]
    (B : Presentation) (dayEq : B.day = canonical)
    (unitEq : B.sphere = fun _ => Homeomorph.refl _)
    (G : Grading) (prod : ∀ (M : H) (m : MonObj M), (β_ M M).hom ≫ m.mul = m.mul → products G M m) :
    complexCase B G := by
  obtain ⟨A,R,d,E,red,blocks,cmp,swap,hd,h,M,q,z,e,k,laws,test,hz,hmul⟩ :=
    ComplexThomModel.result
  refine ⟨A,R,d,E,red,blocks,cmp,swap,hd,h,?_⟩
  obtain ⟨u,hu⟩ := sphereMap B M z
  have right (a : ℕ) (x : M.val.level a) :
      q.pair a 0 x ((show OrthogonalSpec.Map _ _ from u).level 0 tip) = x := by
    rw [unitEq] at hu
    exact (congrArg (q.pair a 0 x) hu).trans (laws.1 a x)
  obtain ⟨m,hm,hs,hp⟩ := ringOfPairing M q u right
    (fun a b => laws.2.1 a b (sw b a) swReal)
    (fun a b c => laws.2.2 a b c (re a b c) reReal)
  obtain ⟨g⟩ := freeLevels (A := A) B E (fun r => 2*r) (fun r => (h r).1)
  choose f hf _ using fun r => (g r).orthFree M (k r)
  refine realizeOrthogonal B G prod R E (fun r => 2*r) (fun r => (h r).1)
    (Nat.mul_add 2) rfl g M m hs e f ?_ ?_ ?_
  · intro r
    exact test r (g r).P (g r).gen (g r).universal _ _ (hf r) (g r).eval
  · intro v hv
    apply congrArg Q.map
    rw [hm]
    apply (Spheres.atUnit_bijective B M).1
    exact hu.trans ((congrArg ((show OrthogonalSpec.Map _ _ from f 0).level 0)
      (eq_of_heq hv)).trans ((hf 0 _).trans hz)).symm
  · intro r s b hb
    rw [dayEq] at hb
    obtain ⟨v,w,Hvw,ev⟩ := hmul r s
    apply blockHomotopy (g r) (g s)
    have left : onBlocks (g r) (g s) ((f r ⊗ₘ f s) ≫ m.mul) = v := by
      apply onBlocks_eq
      intro x y
      refine Eq.trans ?_ (ev x y).1.symm
      change (show OrthogonalSpec.Map _ _ from m.mul).level (2*r+2*s)
        ((mul (f r) (f s)).level _ _) = _
      erw [mulP (f r) (f s) _ _ (point (g r) x) (point (g s) y),hf r x,hf s y,hp]
    have right' : onBlocks (g r) (g s) (b ≫ f (r+s)) = w := by
      apply onBlocks_eq
      intro x y
      have eb := level_heq (f (r+s)) (Nat.mul_add 2 r s).symm (hb x y)
      exact eq_of_heq (eb.trans ((heq_of_eq (hf (r+s) _)).trans (ev x y).2.symm))
    rw [left,right']
    exact Hvw

/-- Thom spectra of stable normal bundles (TOP-05, Theorem 4.3). -/
theorem thomSpectra : result := by
  obtain ⟨even,signs⟩ := ThomRing.result.2.2.2.2
  obtain ⟨mc,cm,ht,hs,br,B,dayEq,unitEq,G,prod⟩ := canonicalPresentation
  obtain ⟨⟨A,R,red,blocks,cmp,⟨w⟩⟩,⟨A',R',red',blocks',cmp',⟨w'⟩⟩⟩ :=
    RealThomActions.result
  have coherent : B.coherent := by
    unfold Presentation.coherent
    rw [dayEq,unitEq]
    exact ⟨fun a b c => ⟨re a b c,reReal,fun X Y Z => assocP X Y Z a b c⟩,
      fun a b => ⟨sw b a,swReal,fun X Y => braidP X Y a b⟩,
      fun a => ⟨sw a 0,unit a,unitReal,fun X x =>
        ⟨lambdaP X a x,(rhoP X a x).trans (X.property.identity a x).symm⟩⟩⟩
  exact ⟨even,signs,mc,mon,sym,cm,ht,hs,br,B,G,coherent,
    realOfAction B dayEq unitEq G prod R red blocks cmp w,
    realOfAction B dayEq unitEq G prod R' red' blocks' cmp' w',
    complexOfModel B dayEq unitEq G prod⟩
end
end IndexGeometry.TOP05.ThomSpectra
