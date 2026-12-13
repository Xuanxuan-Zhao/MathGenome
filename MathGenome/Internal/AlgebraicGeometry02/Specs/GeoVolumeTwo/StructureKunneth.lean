import Mathlib.Algebra.DirectSum.Module
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ZFlat
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ProperConstants

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open SchemeFoundations.LineBundleSpecs (unit)
open Specs.SchemeFoundations.AffineCoverCohomology
open LinearAlgebraicGroups.Specs.OrderedCechComparison
universe u
noncomputable section
namespace GeoVolumeTwo.StructureKunneth
variable {k : Type u} [Field k]

abbrev H (X : GeoVolumeTwo.SchemeOverRing k) (i : ℕ) : ModuleCat.{u} k :=
  (baseCohomology X.hom ⊤ i).obj (unit X.left)

variable (X Y : GeoVolumeTwo.SchemeOverRing k)

abbrev pair := Over.mk (pullback.fst X.hom Y.hom ≫ X.hom)
def left : pair X Y ⟶ X := Over.homMk (pullback.fst _ _) rfl
def right : pair X Y ⟶ Y := Over.homMk (pullback.snd _ _) pullback.condition.symm

abbrev point (k : Type u) [Field k] : GeoVolumeTwo.SchemeOverRing k :=
  Over.mk (𝟙 _)

def faceL (y : point k ⟶ Y) : X ⟶ pair X Y :=
  Over.homMk (pullback.lift (𝟙 _) (X.hom ≫ y.left) (by rw [Category.assoc, Over.w y, Category.id_comp]; exact (Category.comp_id _).symm))
    (by simp [pair])
def faceR (x : point k ⟶ X) : Y ⟶ pair X Y :=
  Over.homMk (pullback.lift (Y.hom ≫ x.left) (𝟙 _) (by rw [Category.assoc, Over.w x, Category.id_comp]; exact Category.comp_id _))
    (by simp [pair, point])

def projFn {i j : ℕ} {J : Type u} [LinearOrder J] (U : J → X.left.Opens)
    (e : Fin (j+1) ↪o J) (f : Fin (i+1) ↪o Fin (j+1))
    (a : ((SheafCech (X := X) U (unit X.left)).X i)) : Γ(X.left, tupleOpen U e) :=
  X.left.presheaf.map (homOfLE (tupleOpen_le U e f)).op
    ((show term U (coefficientPresheaf (X := X) (unit X.left)) i from a) (f.trans e))

def front (p q : ℕ) : Fin (p+1) ↪o Fin (p+q+1) :=
  OrderEmbedding.ofStrictMono (fun i => ⟨i.val, by omega⟩) (by intro i j h; exact h)
def back (p q : ℕ) : Fin (q+1) ↪o Fin (p+q+1) :=
  OrderEmbedding.ofStrictMono (fun i => ⟨p+i.val, by omega⟩)
    (by intro i j h; exact Nat.add_lt_add_left h p)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

abbrev C {J : Type u} [LinearOrder J] (U : J → X.left.Opens) :=
  SheafCech (X := X) U (unit X.left)

structure Cover where
  J : Type u
  ord : LinearOrder J
  fin : Fintype J
  U : J → X.left.Opens
  covers : (⨆ i, U i) = ⊤
  affine : AffineIntersections U
  e : ∀ q, H X q ≅ (C X U).homology q
  canonical : ∀ I : InjectiveResolution (unit X.left), IsResolutionComparison X.hom U I e

attribute [instance] Cover.ord Cover.fin
variable {X Y}

def Rep (A : Cover X) {i : ℕ} (a : H X i) (v : (C X A.U).X i) : Prop :=
  ∃ z : (C X A.U).cycles i, (C X A.U).iCycles i z = v ∧
    (C X A.U).homologyπ i z = (A.e i).hom a

def entry (A : Cover X) {i : ℕ} (v : (C X A.U).X i)
    (e : Fin (i+1) ↪o A.J) : Γ(X.left, tupleOpen A.U e) :=
  (show term A.U (coefficientPresheaf (X := X) (unit X.left)) i from v) e

def CupFormula (A : Cover X) (p q : ℕ)
    (m : H X p →ₗ[k] H X q →ₗ[k] H X (p+q)) : Prop :=
  ∀ a b v w, Rep A a v → Rep A b w →
    ∃ z, Rep A (m a b) z ∧ ∀ e, entry A z e =
      projFn X A.U e (front p q) v * projFn X A.U e (back p q) w

def PullFormula (f : X ⟶ Y) (A : Cover X) (B : Cover Y)
    (n : ℕ) (m : H Y n →ₗ[k] H X n) : Prop :=
  ∃ r : A.J →o B.J, (∀ i, A.U i ≤ f.left ⁻¹ᵁ B.U (r i)) ∧
    ∀ b w, Rep B b w →
      ∃ v, Rep A (m b) v ∧ ∀ e,
        (entry A v e = 0 ∧ ¬ StrictMono (fun i => r (e i))) ∨
        ∃ (d : Fin (n+1) ↪o B.J) (_ : ∀ i, d i = r (e i))
          (h : tupleOpen A.U e ≤ f.left ⁻¹ᵁ tupleOpen B.U d),
          entry A v e = f.left.appLE _ _ h (entry B w d)

inductive Good : GeoVolumeTwo.SchemeOverRing k → Prop
  | factor (X : GeoVolumeTwo.SchemeOverRing k) [IsProper X.hom] [GeometricallyIntegral X.hom] : Good X
  | base : Good (point k)
  | prod {X Y : GeoVolumeTwo.SchemeOverRing k} : Good X → Good Y → Good (pair X Y)

abbrev Gr (k : Type u) [Field k] := ℕ → ModuleCat.{u} k
abbrev Split (n : ℕ) := { ij : ℕ × ℕ // ij.1 + ij.2 = n }
abbrev block (M N : Gr k) {n} (s : Split n) :=
  TensorProduct k (M s.val.1) (N s.val.2)
def tensor (M N : Gr k) : Gr k :=
  fun n => ModuleCat.of k (DirectSum (Split n) (block M N))
def pureTensor (M N : Gr k) (i j : ℕ) (a : M i) (b : N j) : tensor M N (i+j) :=
  DirectSum.lof k _ (block M N) ⟨(i,j), rfl⟩ (TensorProduct.tmul k a b)

structure Operations (k : Type u) [Field k] where
  pull : ∀ {X Y : GeoVolumeTwo.SchemeOverRing k}, (X ⟶ Y) → ∀ n, H Y n →ₗ[k] H X n
  cup : ∀ (X : GeoVolumeTwo.SchemeOverRing k) (i j : ℕ),
    H X i →ₗ[k] H X j →ₗ[k] H X (i+j)

variable (D : Operations k)

def cross (X Y : GeoVolumeTwo.SchemeOverRing k) (i j : ℕ) (a : H X i) (b : H Y j) :=
  D.cup (pair X Y) i j (D.pull (left X Y) i a) (D.pull (right X Y) j b)

def Canonical : Prop :=
  (∀ X, Good (k := k) X → ∃ A : Cover X, ∀ p q, CupFormula A p q (D.cup X p q)) ∧
  (∀ {X Y}, Good (k := k) X → Good Y → ∀ (f : X ⟶ Y) n, ∃ A B, PullFormula f A B n (D.pull f n))

def Functorial : Prop :=
  (∀ X, Good (k := k) X → ∀ n, D.pull (𝟙 X) n = LinearMap.id) ∧
  (∀ {X Y Z}, Good (k := k) X → Good Y → Good Z → ∀ (f : X ⟶ Y) (g : Y ⟶ Z) n,
    D.pull (f ≫ g) n = (D.pull f n).comp (D.pull g n)) ∧
  (∀ {X Y}, Good (k := k) X → Good Y → ∀ (f : X ⟶ Y) i j a b,
    D.pull f (i+j) (D.cup Y i j a b) = D.cup X i j (D.pull f i a) (D.pull f j b))

def Natural : Prop :=
  ∀ {X Y Z W : GeoVolumeTwo.SchemeOverRing k}, Good X → Good Y → Good Z → Good W →
    ∀ (f : X ⟶ Z) (g : Y ⟶ W) (h : pair X Y ⟶ pair Z W),
      h ≫ left Z W = left X Y ≫ f → h ≫ right Z W = right X Y ≫ g →
      ∀ i j a b, D.pull h (i+j) (cross D Z W i j a b) =
        cross D X Y i j (D.pull f i a) (D.pull g j b)

def RingLaws : Prop :=
  ∀ X, Good (k := k) X →
    (∀ i j l a b c, HEq (D.cup X (i+j) l (D.cup X i j a b) c)
      (D.cup X i (j+l) a (D.cup X j l b c))) ∧
    (∀ i j a b, HEq (D.cup X i j a b) (((-1 : k)^(i*j)) • D.cup X j i b a)) ∧
    ∃ e : H X 0, (∀ a : H X 0, ∃ r : k, a = r • e) ∧
      (∀ i a, D.cup X i 0 a e = a) ∧ (∀ i a, HEq (D.cup X 0 i e a) a)

def Binary : Prop :=
  ∀ X Y, Good (k := k) X → Good Y →
    ∃ E : ∀ n, tensor (H X) (H Y) n ≃ₗ[k] H (pair X Y) n,
      ∀ i j a b, E (i+j) (pureTensor (H X) (H Y) i j a b) = cross D X Y i j a b

def Signed : Prop :=
  ∀ X Y, Good (k := k) X → Good Y → ∀ i j p q a b c d,
    HEq (D.cup (pair X Y) (i+j) (p+q) (cross D X Y i j a b) (cross D X Y p q c d))
      (((-1 : k)^(j*p)) • cross D X Y (i+p) (j+q) (D.cup X i p a c) (D.cup Y j q b d))

def product : List (GeoVolumeTwo.SchemeOverRing k) → GeoVolumeTwo.SchemeOverRing k
  | [] => point k
  | X :: L => pair X (product L)

def powers : List (GeoVolumeTwo.SchemeOverRing k) → Gr k
  | [] => H (point k)
  | X :: L => tensor (H X) (powers L)

def Iterated : Prop :=
  (Nonempty (k ≃ₗ[k] H (point k) 0) ∧ ∀ i, Subsingleton (H (point k) (i+1))) ∧
  ∃ E : ∀ (L : List (GeoVolumeTwo.SchemeOverRing k)), (∀ X ∈ L, Good X) →
      ∀ n, powers L n ≃ₗ[k] H (product L) n,
    (∀ h n a, E [] h n a = a) ∧
    ∀ X L h i j a b, E (X :: L) h (i+j) (pureTensor (H X) (powers L) i j a b) =
      cross D X (product L) i j a (E L (fun Z hZ => h Z (List.mem_cons_of_mem _ hZ)) j b)

def Faces : Prop :=
  ∀ X Y, Good (k := k) X → Good Y → ∀ (x : point k ⟶ X) (y : point k ⟶ Y),
    ∃ E : H (pair X Y) 1 ≃ₗ[k] (H X 1 × H Y 1),
      (∀ a, E a = (D.pull (faceL X Y y) 1 a, D.pull (faceR X Y x) 1 a)) ∧
      ∀ a b, E.symm (a,b) = D.pull (left X Y) 1 a + D.pull (right X Y) 1 b

end GeoVolumeTwo.StructureKunneth

namespace Specs.GeoVolumeTwo.StructureKunneth
open _root_.GeoVolumeTwo.StructureKunneth

def formula : Prop :=
  ∀ (k : Type u) [Field k], ∃ D : Operations k,
    Canonical D ∧ Functorial D ∧ RingLaws D ∧ Natural D ∧ Binary D ∧ Signed D ∧ Iterated D ∧ Faces D

end Specs.GeoVolumeTwo.StructureKunneth
