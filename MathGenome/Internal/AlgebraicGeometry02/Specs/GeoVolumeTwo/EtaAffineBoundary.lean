import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.CurveModel
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.PicJac
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MOD03
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Divisors

open AlgebraicGeometry CategoryTheory GeoVolumeTwo GeoVolumeTwo.Rigid
open SchemeFoundations.LineBundles (pullbackPic pullbackLineBundle)
open SchemeFoundations.DivisorSpecs (WeilDiv weilCoefficient HasEquation functionFieldPullback principalCartierHom)
open MonoidalCategory MonObj GrpObj
open scoped CategoryTheory.Obj
universe u
noncomputable section
namespace Specs.GeoVolumeTwo.EtaAffineBoundary
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {k : Type u} [Field k] {U C : SchemeOverRing k} {D : Type u}

abbrev Pt (X : SchemeOverRing k) := Over.mk (𝟙 _) ⟶ X
abbrev Divs (D : Type u) := Multiplicative (D → ℤ)
abbrev Reg (X : Scheme.{u}) := Γ(X, ⊤)ˣ

def delta (i : D) : Divs D := by
  classical
  exact Multiplicative.ofAdd (fun j => if j = i then 1 else 0)

def Boundary (j : U ⟶ C) (p : D → Pt C) : Prop :=
  IsIntegral U.left ∧ IsIntegral C.left ∧ PicOpen.Hyp C ∧ IsOpenImmersion j.left ∧
  ∃ x : D → C.left, Function.Injective x ∧ Set.range x = (Set.range j.left)ᶜ ∧
    ∀ i, Set.range (p i).left = {x i} ∧ IsClosed ({x i} : Set C.left)

def completion : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] (U : SchemeOverRing k)
    [IsAffine U.left] [ConnectedSpace U.left], IsSmoothCurve U.hom →
    ∃ (C : SchemeOverRing k) (j : U ⟶ C) (D : Type u) (_ : Finite D) (_ : Nonempty D)
      (p : D → Pt C), Boundary j p

def Powers {A B : Type*} [CommGroup A] [CommGroup B] (d : ℕ) (f : A →* B) : Prop :=
  (∀ a, (∃ b, b ^ d = f a) ↔ ∃ x, x ^ d = a) ∧
  ∀ b, ∃ a y, b = f a * y ^ d

def Torsion {A B : Type*} [CommGroup A] [CommGroup B] (d : ℕ) (f : A →* B) : Prop :=
  ∀ b, b ^ d = 1 → ∃! a, a ^ d = 1 ∧ f a = b

/-- The boundary divisors, their classes and the divisor of a unit, with
the lattice written multiplicatively like the Picard group. -/
def Sequence (j : U ⟶ C) (p : D → Pt C) (d : ℕ)
    (c : Divs D →* Pic C.left) (v : Reg U.left →* Divs D) : Prop :=
  ∃ (_ : IsIntegral U.left) (_ : IsIntegral C.left) (_ : IsDominant j.left) (_ : IsLocallyNoetherian C.left) (_ : Nonempty (⊤ : U.left.Opens)),
  (∃ w : CartierDiv C.left →+ WeilDiv C.left, Function.Bijective w ∧
    (∀ A V f, HasEquation A V f → ∀ x : V,
      weilCoefficient (w A) x.val = Scheme.ord f.val x.val) ∧
    ∃ t : Divs D →* Multiplicative (CartierDiv C.left),
      (∀ a x, (∀ i, x ∉ Set.range (p i).left) →
        weilCoefficient (w (t a).toAdd) x = 0) ∧
      (∀ a i x, x ∈ Set.range (p i).left →
        weilCoefficient (w (t a).toAdd) x = a.toAdd i) ∧
      (∀ a, ∃ h, c a = picClass ⟨associatedModule (t a).toAdd, h⟩) ∧
      (∀ z, ∃ f : C.left.functionFieldˣ,
        functionFieldPullback j.left f.val = U.left.germToFunctionField ⊤ z.val ∧
        (t (v z)).toAdd = principalCartierHom C.left (Additive.ofMul f))) ∧
  Function.Surjective (pullbackPic j.left) ∧ (pullbackPic j.left).ker = c.range ∧
  v.ker = (Units.map U.hom.appTop.hom.toMonoidHom).range ∧ v.range = c.ker ∧
  ∃ l : Reg U.left →* c.ker, (∀ z, (l z).val = v z) ∧ Powers d l

def Presentation {J : SchemeOverRing k} [GrpObj J] (j : U ⟶ C)
    (c : Divs D →* Pic C.left) (i : D) (a : Pt J →* Pic C.left) : Prop :=
  Function.Injective a ∧
  (∀ L : LineBundle C.left, picClass L ∈ a.range ↔ lineBundleDegree C.hom L = 0) ∧
  Function.Surjective ((pullbackPic j.left).comp a) ∧
  ∃ h : D → Pt J, (∀ r, a (h r) = c (delta r) / c (delta i)) ∧
    ((pullbackPic j.left).comp a).ker = Subgroup.closure (Set.range h)

def comparison : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] (U : SchemeOverRing k)
    [IsAffine U.left] [ConnectedSpace U.left], IsSmoothCurve U.hom →
    ∀ {C : SchemeOverRing k} (j : U ⟶ C) {D : Type u} [Finite D] (p : D → Pt C),
    Boundary j p → ∀ (i : D) (d : ℕ), 1 ≤ d → IsUnit (d : k) →
    ∃ (c : Divs D →* Pic C.left) (v : Reg U.left →* Divs D),
    Sequence j p d c v ∧ (∀ y : Pic U.left, ∃ x, x ^ d = y) ∧
    ∃ (P J : SchemeOverRing k) (_ : GrpObj P) (_ : GrpObj J) (R : Representation (p i) P)
      (m : J ⟶ P) (a : Pt J →* Pic C.left),
    (∀ (T : SchemeOverRing k) (f g : T ⟶ P),
      R.classify T (f * g) = product (R.classify T f) (R.classify T g)) ∧
    IsMonHom m ∧ IsAbelianVariety J ∧ PicJac.Stratum R 0 m ∧ Presentation j c i a ∧
    (∀ (x : Pt J) (L : LineBundle C.left), a x = picClass L →
      R.classify _ (x ≫ m) = lineClass (p i) (Over.mk (𝟙 _)) (pullbackLineBundle (Limits.pullback.fst C.hom (𝟙 _)) L)) ∧
    ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra k K],
    let b := Spec.map (CommRingCat.ofHom (algebraMap k K))
    let F := baseChange b
    letI := changeGroup J b
    let r := pullbackPic (projection C b)
    let s := Units.map (projection U b).appTop.hom.toMonoidHom
    PicJac.Extension R m K ∧ Function.Injective r ∧
    Torsion d (pullbackPic (projection U b)) ∧ Powers d s ∧
    ∃ (q : D → Pt (F.obj C)) (w : Reg (F.obj U).left →* Divs D)
      (a' : Pt (F.obj J) →* Pic (F.obj C).left),
      (∀ t, (q t).left ≫ projection C b = b ≫ (p t).left) ∧
      Boundary (F.map j) q ∧ Sequence (F.map j) q d (r.comp c) w ∧
      (r.comp c).ker = c.ker ∧ w.comp s = v ∧ Presentation (F.map j) (r.comp c) i a' ∧
      (∀ (x : Pt (F.obj J)) (L : LineBundle (F.obj C).left), a' x = picClass L →
        R.classify (Over.mk b) (Over.homMk (x.left ≫ projection J b)
          (by rw [Category.assoc, show projection J b ≫ J.hom = (F.obj J).hom ≫ b from Limits.pullback.condition, ← Category.assoc, Over.w]; exact Category.id_comp b) ≫ m) =
          lineClass (p i) (Over.mk b) L) ∧
      ∀ y : Pt (F.obj J), ∀ z : Pt J, a' (y ^ d) = r (a z) →
        ∃ x : Pt J, a' y = r (a x)
end Specs.GeoVolumeTwo.EtaAffineBoundary
