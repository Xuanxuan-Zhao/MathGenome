import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MOD07Diagram
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MOD07Effective
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MOD07Arrows
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.QCoh
import Mathlib.Algebra.Module.FinitePresentation
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ZCoh
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MOD07
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ArtinLift
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Batteries.Tactic.OpenPrivate

/-!
# Small extensions of smooth proper schemes

The affine comparisons act on coordinate rings. The defect on a triple is
the translation taking the direct comparison to the composite.
`Cech.Presentation` relates the resulting complex to a groupoid, and
`classifyAtFromDescent` computes the obstruction, torsor and automorphisms
from such a presentation.

`Reduction.Piece.presents` constructs that presentation for marked scheme
lifts. Each affine subopen is tagged by its ambient chart. Transport between
tags uses the overlap isomorphisms, and the checked descent theorems apply
to this diagram of open immersions.

`Compare.independent_obstruction` compares two covers through their ordered
disjoint union. Projection to either subcover respects both augmentations
in the resolution comparison. The last section verifies the formula on
functions for the common class used in `smallExtensions`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u
noncomputable section
namespace GeoVolumeTwo.MOD07
open Deformations ArtinLift Scheme.IdealSheafData

set_option backward.isDefEq.respectTransparency.types false in
lemma properOfClosedCover {X Y S : Scheme.{u}} (i : X ⟶ Y) (f : Y ⟶ S)
    [IsClosedImmersion i] [Surjective i] [IsProper (i ≫ f)] [LocallyOfFiniteType f] :
    IsProper f := by
  have h : IsClosedImmersion (i ≫ pullback.diagonal f) := by
    rw [pullback.comp_diagonal]
    have := MorphismProperty.pullbackMap (C := Scheme.{u}) (P := @IsClosedImmersion) (f' := f) (g' := f)
      (show IsClosedImmersion i from inferInstance) (show IsClosedImmersion i from inferInstance) rfl rfl
    infer_instance
  have hc := (i ≫ pullback.diagonal f).isClosedEmbedding.isClosed_range
  change IsClosed (Set.range ((pullback.diagonal f) ∘ i)) at hc
  rw [Set.range_comp, i.surjective.range_eq, Set.image_univ] at hc
  have : IsClosedImmersion (pullback.diagonal f) :=
    { isClosedEmbedding := ⟨(pullback.diagonal f).isEmbedding, hc⟩ }
  have : IsSeparated f := ⟨inferInstance⟩
  have := UniversallyClosed.of_comp_surjective i f
  exact {}

open private GeoVolumeTwo.NilAffine.surj from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.NilAffine

theorem proper : Specs.GeoVolumeTwo.MOD07.proper.{u} := by
  intro k _ B X _ _ D
  have : Smooth D.space.hom := D.smooth
  have : IsClosedImmersion (closedPoint B) :=
    IsClosedImmersion.spec_of_surjective _ fun x => ⟨algebraMap k _ x, B.residue.commutes x⟩
  let i := projection D.space (closedPoint B)
  have : IsClosedImmersion i := by unfold i projection; infer_instance
  have : Surjective i := ⟨GeoVolumeTwo.NilAffine.surj i (by
    unfold i projection
    rw [ker_fst_of_isClosedImmersion]
    exact nilPull _ _ (pointNil B))⟩
  have : IsProper (i ≫ D.space.hom) := by
    unfold i projection
    rw [pullback.condition]
    change IsProper (((baseChange (closedPoint B)).obj D.space).hom ≫ closedPoint B)
    rw [← Over.w D.marking.hom]
    infer_instance
  exact properOfClosedCover i _

end GeoVolumeTwo.MOD07

namespace GeoVolumeTwo.MOD07.Cech
variable {L : Type u} [SemilatticeInf L] {J : Type*} [LinearOrder J]

/-- Restriction system, used below with tangent sections in a basis of I. -/
structure Sections (L : Type u) [SemilatticeInf L] where
  F : L → Type u
  [group : ∀ W, AddCommGroup (F W)]
  res : ∀ {V W}, W ≤ V → F V →+ F W
  trans : ∀ {U V W} (h : V ≤ U) (g : W ≤ V) (x : F U),
    res g (res h x) = res (g.trans h) x
  ident : ∀ {V} (x : F V), res le_rfl x = x

attribute [instance] Sections.group
attribute [local simp] Sections.trans Sections.ident

def tangent {k : Type u} [Field k] (X : SchemeOverRing k) (n : ℕ) :
    Sections X.left.Opens where
  F V := Fin n → Deformations.tangentSections X V
  res h := { toFun := fun d i => Deformations.restrictTangent X h (d i)
             map_zero' := rfl
             map_add' := fun _ _ => rfl }
  trans _ _ _ := rfl
  ident _ := rfl

variable (T : Sections L) (U : J → L)
abbrev C0 := ∀ i, T.F (U i)
abbrev C1 := ∀ i j : J, PLift (i < j) → T.F (U i ⊓ U j)
abbrev C2 := ∀ i j k : J, PLift (i < j) → PLift (j < k) → T.F (U i ⊓ U j ⊓ U k)
abbrev C3 := ∀ i j k l : J, PLift (i < j) → PLift (j < k) → PLift (k < l) → T.F (U i ⊓ U j ⊓ U k ⊓ U l)

private lemma downL {a b c : L} (h : a ≤ c) : a ⊓ b ≤ c := inf_le_left.trans h
private lemma downR {a b c : L} (h : b ≤ c) : a ⊓ b ≤ c := inf_le_right.trans h
local macro "incl" : tactic => `(tactic| solve_by_elim (maxDepth := 15) only [le_rfl, le_inf, downL, downR])

def d0 (x : C0 T U) : C1 T U := fun i j _ =>
  T.res inf_le_right (x j) - T.res inf_le_left (x i)

def d1 (x : C1 T U) : C2 T U := fun i j k a b =>
  T.res (by incl) (x j k b) - T.res (by incl) (x i k ⟨a.down.trans b.down⟩) +
    T.res inf_le_left (x i j a)

def d2 (x : C2 T U) : C3 T U := fun i j k l a b c =>
  T.res (by incl) (x j k l b c) - T.res (by incl) (x i k l ⟨a.down.trans b.down⟩ c) +
    T.res (by incl) (x i j l a ⟨b.down.trans c.down⟩) - T.res inf_le_left (x i j k a b)

lemma d10 (x : C0 T U) : d1 T U (d0 T U x) = 0 := by
  funext i j k a b
  simp only [d1,d0,map_sub,Sections.trans,Pi.zero_apply]
  abel

lemma d21 (x : C1 T U) : d2 T U (d1 T U x) = 0 := by
  funext i j k l a b c
  simp only [d2,d1,map_add,map_sub,Sections.trans,Pi.zero_apply]
  abel

/-- Composition of chart comparisons written in coordinates relative to a
chosen comparison on each pair. Only composition, its compatibility with
translations and restrictions, and associativity enter the calculation. -/
structure Composition where
  mul : ∀ {i j k : J}, PLift (i < j) → PLift (j < k) →
    ∀ {W : L}, W ≤ U i ⊓ U j ⊓ U k → T.F W → T.F W → T.F W
  shift : ∀ {i j k : J} (a : PLift (i < j)) (b : PLift (j < k))
    {W} (h : W ≤ U i ⊓ U j ⊓ U k) (x y s t : T.F W),
    mul a b h (x+s) (y+t) = mul a b h x y + s + t
  restrict : ∀ {i j k : J} (a : PLift (i < j)) (b : PLift (j < k))
    {V W} (h : V ≤ U i ⊓ U j ⊓ U k) (g : W ≤ V) (x y : T.F V),
    T.res g (mul a b h x y) = mul a b (g.trans h) (T.res g x) (T.res g y)
  assoc : ∀ {i j k l : J} (a : PLift (i < j)) (b : PLift (j < k)) (c : PLift (k < l))
    (x y z : T.F (U i ⊓ U j ⊓ U k ⊓ U l)),
    mul (i := i) (j := k) ⟨a.down.trans b.down⟩ c (by incl)
      (mul a b inf_le_left x y) z =
    mul a (k := l) ⟨b.down.trans c.down⟩ (by incl) x (mul b c (by incl) y z)

variable {T U} (M : Composition T U)

def defect (x : C1 T U) : C2 T U := fun i j k a b =>
  M.mul a b le_rfl (T.res inf_le_left (x i j a)) (T.res (by incl) (x j k b)) -
    T.res (by incl) (x i k ⟨a.down.trans b.down⟩)

lemma defect_change (x y : C1 T U) :
    defect M (x+y) = defect M x + d1 T U y := by
  funext i j k a b
  simp only [defect,d1,Pi.add_apply,map_add,M.shift]
  abel

lemma defect_zero_cocycle : d2 T U (defect M 0) = 0 := by
  funext i j k l a b c
  have h := M.assoc a b c 0 0 0
  simp only [d2,defect,Pi.zero_apply,map_zero,sub_zero,M.restrict]
  have form {p q r : J} (s : PLift (p < q)) (t : PLift (q < r))
      {W} (g : W ≤ U p ⊓ U q ⊓ U r) (x y : T.F W) :
      M.mul s t g x y = M.mul s t g 0 0 + x + y := by
    simpa using M.shift s t g 0 0 x y
  rw [form,form a ⟨b.down.trans c.down⟩] at h
  simp only [add_zero] at h
  have cancel {A B C D : T.F (U i ⊓ U j ⊓ U k ⊓ U l)}
      (e : B + D = C + A) : A - B + C - D = 0 := by
    calc
      _ = (C + A) - (B + D) := by abel
      _ = 0 := by rw [e, sub_self]
  exact cancel h

variable (T U)

def δ₀ : C0 T U →+ C1 T U where
  toFun := d0 T U
  map_zero' := by funext i j a; simp [d0]
  map_add' := by intros; funext i j a; simp [d0]; abel

def δ₁ : C1 T U →+ C2 T U where
  toFun := d1 T U
  map_zero' := by funext i j k a b; simp [d1]
  map_add' := by intros; funext i j k a b; simp [d1]; abel

def δ₂ : C2 T U →+ C3 T U where
  toFun := d2 T U
  map_zero' := by funext i j k l a b c; simp [d2]
  map_add' := by intros; funext i j k l a b c; simp [d2]; abel

abbrev Z1 := (δ₁ T U).ker
abbrev Z2 := (δ₂ T U).ker
def boundary1 := (δ₀ T U).codRestrict (Z1 T U) (d10 T U)
def boundary2 := (δ₁ T U).codRestrict (Z2 T U) (d21 T U)
abbrev H1 := (Z1 T U) ⧸ (boundary1 T U).range
abbrev H2 := (Z2 T U) ⧸ (boundary2 T U).range
variable {T U}

def obstructionCycle (x : C1 T U) : Z2 T U :=
  ⟨defect M x, by
    change δ₂ T U (defect M x) = 0
    rw [← zero_add x, defect_change, map_add]
    exact (congrArg₂ (· + ·) (show δ₂ T U (defect M 0) = 0 from defect_zero_cocycle M)
      (show δ₂ T U (d1 T U x) = 0 from d21 T U x)).trans (zero_add _)⟩

def obstruction (x : C1 T U) : H2 T U := QuotientAddGroup.mk (obstructionCycle M x)

lemma independent (x y : C1 T U) : obstruction M x = obstruction M y := by
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  refine ⟨x-y, Subtype.ext ?_⟩
  change δ₁ T U (x-y) = defect M x - defect M y
  have h := defect_change M y (x-y)
  rw [add_sub_cancel] at h
  change d1 T U (x-y) = _
  rw [h,add_sub_cancel_left]

lemma correctable (x : C1 T U) :
    obstruction M x = 0 ↔ ∃ y : C1 T U, defect M y = 0 := by
  constructor
  · intro h
    obtain ⟨z,hz⟩ := (QuotientAddGroup.eq_zero_iff _).mp h
    have he : δ₁ T U z = defect M x := congrArg Subtype.val hz
    refine ⟨x + -z, ?_⟩
    rw [defect_change]
    change defect M x + δ₁ T U (-z) = 0
    rw [map_neg,he,add_neg_cancel]
  · rintro ⟨y,hy⟩
    rw [independent M x y]
    exact (QuotientAddGroup.eq_zero_iff _).mpr
      (by rw [show obstructionCycle M y = 0 from Subtype.ext hy]; exact zero_mem _)

abbrev Strict := {x : C1 T U // defect M x = 0}
variable {M}

def translate (x : Strict M) (z : Z1 T U) : Strict M :=
  ⟨x.val + z.val, by
    rw [defect_change,x.property,zero_add]
    exact z.property⟩

def difference (x y : Strict M) : Z1 T U :=
  ⟨y.val - x.val, by
    have h := defect_change M x.val (y.val - x.val)
    rw [add_sub_cancel,y.property,x.property,zero_add] at h
    exact h.symm⟩

def trivialization (x : Strict M) : Strict M ≃ Z1 T U where
  toFun := difference x
  invFun := translate x
  left_inv _ := Subtype.ext (add_sub_cancel _ _)
  right_inv _ := Subtype.ext (add_sub_cancel_left _ _)

/-- A gauge is a family of chart automorphisms intertwining the overlap maps. -/
def Gauge (x y : Strict M) (g : C0 T U) : Prop :=
  ∀ i j a, x.val i j a + T.res inf_le_right (g j) =
    T.res inf_le_left (g i) + y.val i j a

lemma gauge_iff (x y : Strict M) (g : C0 T U) :
    Gauge x y g ↔ δ₀ T U g = y.val - x.val := by
  constructor
  · intro h
    funext i j a
    have he := h i j a
    simp only [δ₀,AddMonoidHom.coe_mk,ZeroHom.coe_mk,d0,Pi.sub_apply]
    rw [← sub_eq_iff_eq_add'.mpr he]
    abel
  · intro h i j a
    have he := congrFun (congrFun (congrFun h i) j) a
    change T.res inf_le_right (g j) - T.res inf_le_left (g i) =
      y.val i j a - x.val i j a at he
    rw [← sub_add_cancel (y.val i j a) (x.val i j a), ← he]
    abel

def relativeClass (x y : Strict M) : H1 T U := QuotientAddGroup.mk (difference x y)

lemma relative_surjective (x : Strict M) : Function.Surjective (relativeClass x) := by
  intro h
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk_surjective h
  obtain ⟨y,hy⟩ := (trivialization x).surjective z
  exact ⟨y,congrArg QuotientAddGroup.mk hy⟩

lemma same_class (o x y : Strict M) :
    relativeClass o x = relativeClass o y ↔ ∃ g, Gauge x y g := by
  rw [eq_comm]
  unfold relativeClass
  rw [QuotientAddGroup.eq_iff_sub_mem]
  change (∃ g, boundary1 T U g = difference o y - difference o x) ↔ _
  apply exists_congr
  intro g
  rw [gauge_iff,Subtype.ext_iff]
  change δ₀ T U g = (y.val - o.val) - (x.val - o.val) ↔ _
  rw [sub_sub_sub_cancel_right]

lemma automorphisms (x : Strict M) (g : C0 T U) :
    Gauge x x g ↔ g ∈ (δ₀ T U).ker := by
  rw [gauge_iff, sub_self]
  rfl

end GeoVolumeTwo.MOD07.Cech

namespace GeoVolumeTwo.MOD07
open Deformations ArtinLift
attribute [local instance] sectionAlgebra
variable {k : Type u} [Field k] (X : SchemeOverRing k)
  {J : Type u} (U : J → X.left.Opens)

private abbrev Pieces (V : X.left.Opens) :=
  Σ i : J, {W : X.left.Opens // W ≤ V ⊓ U i}

private lemma piecesCover {V : X.left.Opens} (h : V ≤ iSup U) :
    V ≤ ⨆ p : Pieces X U V, p.2.val := by
  intro x hx
  obtain ⟨i,hi⟩ := TopologicalSpace.Opens.mem_iSup.mp (h hx)
  exact TopologicalSpace.Opens.mem_iSup.mpr
    ⟨⟨i, V ⊓ U i, le_rfl⟩, hx, hi⟩

private lemma piecesExt {V : X.left.Opens} (h : V ≤ iSup U) {s t : Γ(X.left,V)}
    (e : ∀ (i : J) (W : X.left.Opens) (a : W ≤ V) (_ : W ≤ U i),
      restrictSection X a s = restrictSection X a t) : s = t :=
  X.left.sheaf.eq_of_locally_eq' _ _
    (fun p : Pieces X U V => homOfLE (p.2.property.trans inf_le_left))
    (piecesCover X U h) s t (fun p => e p.1 _ _ (p.2.property.trans inf_le_right))

variable (d : ∀ i, tangentSections X (U i))
  (hd : ∀ i j, restrictTangent X (inf_le_left (b := U j)) (d i) =
    restrictTangent X inf_le_right (d j))

include hd in
private lemma glueValue (V : X.left.Opens) (h : V ≤ iSup U) (s : Γ(X.left,V)) :
    ∃ t : Γ(X.left,V), ∀ i W (a : W ≤ V) (b : W ≤ U i),
      restrictSection X a t = (d i).val ⟨W,b⟩ (restrictSection X a s) := by
  obtain ⟨t,ht⟩ := (X.left.sheaf.existsUnique_gluing'
    (fun p : Pieces X U V => p.2.val) V
    (fun p => homOfLE (p.2.property.trans inf_le_left)) (piecesCover X U h)
    (fun p => (d p.1).val ⟨p.2.val,show p.2.val ≤ U p.1 from p.2.property.trans inf_le_right⟩
      (restrictSection X (p.2.property.trans inf_le_left) s)) (by
        intro p q
        let W := p.2.val ⊓ q.2.val
        have hw : W ≤ U p.1 ⊓ U q.1 :=
          inf_le_inf (p.2.property.trans inf_le_right) (q.2.property.trans inf_le_right)
        change restrictSection X inf_le_left ((d p.1).val ⟨p.2.val,_⟩ _) =
          restrictSection X inf_le_right ((d q.1).val ⟨q.2.val,_⟩ _)
        erw [(d p.1).property,(d q.1).property,resComp,resComp]
        exact DFunLike.congr_fun (congrFun (congrArg Subtype.val (hd p.1 q.1)) ⟨W,hw⟩) _)).exists
  exact ⟨t,fun i W a b => ht ⟨i,W,le_inf a b⟩⟩

include hd in
lemma glueTangent :
    ∃! t : tangentSections X (iSup U), ∀ i, restrictTangent X (le_iSup U i) t = d i := by
  choose v hv using glueValue X U d hd
  let D : ∀ V : Set.Iic (iSup U), Derivation k Γ(X.left,V.val) Γ(X.left,V.val) := fun V =>
    { toFun := v V.val V.property
      map_add' := by
        intro x y
        apply piecesExt X U V.property
        intro i W a b
        erw [hv _ _ _ i W a b,map_add,map_add,map_add,hv _ _ _ i W a b,hv _ _ _ i W a b]
      map_smul' := by
        intro r x
        apply piecesExt X U V.property
        intro i W a b
        change restrictSection X a (v _ _ (r • x)) = restrictSection X a (r • v _ _ x)
        erw [hv _ _ _ i W a b,restrict_smul,restrict_smul,hv _ _ _ i W a b]
        exact ((d i).val ⟨W,b⟩).toLinearMap.map_smul r _
      map_one_eq_zero' := by
        apply piecesExt X U V.property
        intro i W a b
        change restrictSection X a (v _ _ 1) = _
        erw [hv _ _ _ i W a b,map_one,Derivation.map_one_eq_zero,map_zero]
      leibniz' := by
        intro x y
        apply piecesExt X U V.property
        intro i W a b
        change restrictSection X a (v _ _ (x*y)) =
          restrictSection X a (x * v _ _ y + y * v _ _ x)
        erw [hv _ _ _ i W a b,map_mul,Derivation.leibniz,map_add,map_mul,map_mul,
          hv _ _ _ i W a b,hv _ _ _ i W a b,smul_eq_mul,smul_eq_mul] }
  have hm : D ∈ tangentSections X (iSup U) := by
    intro V W h j x
    apply piecesExt X U (j.trans h)
    intro i Z a b
    change restrictSection X a (restrictSection X j (v V h x)) =
      restrictSection X a (v W _ (restrictSection X j x))
    erw [resComp,hv V h x i Z (a.trans j) b,hv _ _ _ i Z a b,resComp]
  refine ⟨⟨D,hm⟩,?_,?_⟩
  · intro i
    apply Subtype.ext
    funext V
    ext x
    have h := hv V.val (V.property.trans (le_iSup U i)) x i V.val le_rfl V.property
    have rid (s : Γ(X.left,V.val)) : restrictSection X le_rfl s = s := by
      change (X.left.presheaf.map (𝟙 _)).hom s = _
      exact congrArg (fun f : Γ(X.left,V.val) ⟶ Γ(X.left,V.val) => f.hom s)
        (X.left.presheaf.map_id (Opposite.op V.val))
    erw [rid,rid] at h
    exact h
  · intro t ht
    apply Subtype.ext
    funext V
    ext x
    apply piecesExt X U V.property
    intro i W a b
    change restrictSection X a (t.val V x) = restrictSection X a (v V.val V.property x)
    erw [hv _ _ _ i W a b,t.property _ _ V.property a]
    exact DFunLike.congr_fun (congrFun (congrArg Subtype.val (ht i)) ⟨W,b⟩) _

theorem tangent_isSheaf : (tangentPresheaf X).IsSheaf := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro I V f hf
  exact glueTangent X V f hf

end GeoVolumeTwo.MOD07

namespace GeoVolumeTwo.MOD07
open Deformations Cech
theorem tangent : Specs.GeoVolumeTwo.MOD07.tangent.{u} := by
  intro k _ X
  exact tangent_isSheaf X

variable {k : Type u} [Field k] (X : SchemeOverRing k)
    {J : Type*} [LinearOrder J] (U : J → X.left.Opens) (n : ℕ)

abbrev Global := Fin n → tangentSections X ⊤
abbrev Compatible := (δ₀ (Cech.tangent X n) U).ker

def globalRestriction : Global X n →+ Compatible X U n where
  toFun t := ⟨fun i r => restrictTangent X (show U i ≤ ⊤ from le_top) (t r), by
    apply AddMonoidHom.mem_ker.mpr
    funext i j a
    exact sub_eq_zero.mpr rfl⟩
  map_zero' := rfl
  map_add' _ _ := rfl

lemma matchSections (z : Compatible X U n) (i j : J) (W : X.left.Opens)
    (a : W ≤ U i) (b : W ≤ U j) (r : Fin n) :
    restrictTangent X a (z.val i r) = restrictTangent X b (z.val j r) := by
  have aux (p q : J) (hp : W ≤ U p) (hq : W ≤ U q) (h : p < q) :
      restrictTangent X hp (z.val p r) = restrictTangent X hq (z.val q r) := by
    have he := congrFun (congrFun (congrFun (AddMonoidHom.mem_ker.mp z.property) p) q) ⟨h⟩
    change (Cech.tangent X n).res inf_le_right (z.val q) -
      (Cech.tangent X n).res inf_le_left (z.val p) = (0 : (Cech.tangent X n).F (U p ⊓ U q)) at he
    exact congrArg (restrictTangent X (le_inf hp hq)) (congrFun (sub_eq_zero.mp he).symm r)
  rcases lt_trichotomy i j with h|rfl|h
  · exact aux i j a b h
  · rfl
  · exact (aux j i b a h).symm

set_option backward.isDefEq.respectTransparency false in
lemma global_unique (hc : iSup U = ⊤) (z : Compatible X U n) (r : Fin n) :
    ∃! d : tangentSections X ⊤, ∀ i, restrictTangent X le_top d = z.val i r := by
  let F : TopCat.Sheaf (ModuleCat.{u} k) X.left := ⟨tangentPresheaf X,tangent_isSheaf X⟩
  exact F.existsUnique_gluing' U ⊤ (fun i => homOfLE le_top) hc.ge
    (fun i => show tangentSections X (U i) from z.val i r) (by
      intro i j
      exact matchSections X U n z i j _ inf_le_left inf_le_right r)

def globalEquiv (hc : iSup U = ⊤) : Global X n ≃+ Compatible X U n :=
  AddEquiv.ofBijective (globalRestriction X U n) (by
    constructor
    · intro x y h
      funext r
      apply (global_unique X U n hc (globalRestriction X U n x) r).unique
      · intro i; rfl
      · rw [h]; intro i; rfl
    · intro z
      choose t ht using fun r => (global_unique X U n hc z r).exists
      exact ⟨t,Subtype.ext (funext fun i => funext fun r => ht r i)⟩)

end GeoVolumeTwo.MOD07

namespace GeoVolumeTwo.MOD07
open ArtinLift Deformations
variable {k : Type u} [Field k] {X : SchemeOverRing k}
    {J : Type*} [LinearOrder J] (U : J → X.left.Opens) (hc : iSup U = ⊤)
    {A B : ArtinBase k} {e : SmallExtension A B} {n : ℕ}

include hc in
theorem degreeZeroComparison (F : X.left.Modules) (hf : RepresentsTangent X F)
    (b : Module.Basis (Fin n) k (coeff e)) :
    Nonempty (tangentH X F e 0 ≃+ Compatible X U n) := by
  obtain ⟨E,_⟩ := hf
  obtain ⟨α,_⟩ := ZCoh.degreeZero.2 X.hom ⊤
  let L := (α.app F).toLinearEquiv ≪≫ₗ E ⊤
  let G := TensorProduct.equivFinsuppOfBasisRight (M := (baseCohomology X.hom ⊤ 0).obj F) b ≪≫ₗ
    Finsupp.linearEquivFunOnFinite k _ (Fin n) ≪≫ₗ
    LinearEquiv.piCongrRight (fun _ => L)
  exact ⟨G.toAddEquiv.trans (globalEquiv X U n hc)⟩

end GeoVolumeTwo.MOD07

namespace GeoVolumeTwo.MOD07.Cech
variable {L : Type u} [SemilatticeInf L] {J : Type*} [LinearOrder J]
  {T : Sections L} {U : J → L} {M : Composition T U}

lemma relative_add (x y z : Strict M) :
    relativeClass x z = relativeClass x y + relativeClass y z := by
  have h : difference x z = difference x y + difference y z := by
    apply Subtype.ext
    change z.val - x.val = (y.val - x.val) + (z.val - y.val)
    abel
  unfold relativeClass
  rw [h]
  rfl

lemma relative_self (x : Strict M) : relativeClass x x = 0 :=
  (add_left_cancel ((relative_add x x x).symm.trans (add_zero _).symm))

/-- When changing the chosen charts, the comparisons of old and new charts
transport pair arrows by translations. Compatibility with composition on
triples suffices for equality of the obstruction classes. -/
lemma changeCharts (N : Composition T U) (s : C1 T U)
    (transport : ∀ (i j k : J) (a : PLift (i < j)) (b : PLift (j < k)),
      N.mul a b le_rfl (T.res inf_le_left (s i j a))
          (T.res (le_inf (inf_le_left.trans inf_le_right) inf_le_right) (s j k b)) =
        M.mul a b le_rfl 0 0 +
          T.res (le_inf (inf_le_left.trans inf_le_left) inf_le_right)
            (s i k ⟨a.down.trans b.down⟩))
    (x y : C1 T U) : obstruction M x = obstruction N y := by
  rw [independent M x 0,independent N y s]
  apply congrArg QuotientAddGroup.mk
  apply Subtype.ext
  change defect M 0 = defect N s
  funext i j k a b
  simp only [defect,Pi.zero_apply,map_zero,sub_zero,transport,add_sub_cancel_right]

/-- A choice of trivializations of the objects of a groupoid on the charts.
Changing trivializations gives gauge arrows. Essential surjectivity here
is effective gluing of strict data, and full faithfulness is descent of maps. -/
structure Presentation (M : Composition T U) (G : Type*) [Groupoid G] where
  data : G → Strict M
  effective : ∀ x : Strict M, ∃ l g, Gauge x (data l) g
  arrows : ∀ l m, (l ⟶ m) ≃ {g // Gauge (data l) (data m) g}
  comp : ∀ {l m n} (f : l ⟶ m) (g : m ⟶ n),
    (arrows l n (f ≫ g)).val = (arrows l m f).val + (arrows m n g).val

namespace Presentation
variable {G : Type*} [Groupoid G] (P : Presentation M G)
include P

theorem existence (x : C1 T U) : obstruction M x = 0 ↔ Nonempty G := by
  rw [correctable]
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨l,_⟩ := P.effective ⟨y,hy⟩
    exact ⟨l⟩
  · rintro ⟨l⟩
    exact ⟨_,(P.data l).property⟩

theorem classification (l : G) :
    Function.Surjective (fun m => relativeClass (P.data l) (P.data m)) ∧
    ∀ m, relativeClass (P.data l) (P.data m) = 0 ↔ Nonempty (l ⟶ m) := by
  constructor
  · intro c
    obtain ⟨x,rfl⟩ := relative_surjective (P.data l) c
    obtain ⟨m,g,hg⟩ := P.effective x
    exact ⟨m,((same_class _ _ _).mpr ⟨g,hg⟩).symm⟩
  · intro m
    rw [← relative_self (P.data l),eq_comm,same_class]
    constructor
    · rintro ⟨g,hg⟩
      exact ⟨(P.arrows l m).symm ⟨g,hg⟩⟩
    · rintro ⟨f⟩
      exact ⟨_,(P.arrows l m f).property⟩

theorem symmetries (l : G) :
    ∃ a : (l ⟶ l) ≃ (δ₀ T U).ker, ∀ f g, a (f ≫ g) = a f + a g := by
  refine ⟨(P.arrows l l).trans (Equiv.subtypeEquivRight (automorphisms (P.data l))),?_⟩
  intro f g
  exact Subtype.ext (P.comp f g)

end Presentation
end GeoVolumeTwo.MOD07.Cech

namespace GeoVolumeTwo.MOD07

/-- The difference function descends to the quotient of the marked
groupoid. Transport translation along its bijection based at one object. -/
theorem torsorOfDifference {G H : Type*} [Groupoid G] [AddCommGroup H] (d : G → G → H)
    (hs : ∀ l, Function.Surjective (d l))
    (hz : ∀ l m, d l m = 0 ↔ Nonempty (l ⟶ m))
    (ha : ∀ l m n, d l n = d l m + d m n) (l : G) :
    ∃ t : AddTorsor H (Quotient (isIsomorphicSetoid G)),
      ∀ p q, t.vsub (Quotient.mk _ q) (Quotient.mk _ p) = d p q := by
  let S := isIsomorphicSetoid G
  have he (p q) : d l p = d l q ↔ S.r p q := by
    rw [ha l p q, eq_comm, add_eq_left]
    exact (hz p q).trans Groupoid.isIsomorphic_iff_nonempty_hom.symm
  let f : Quotient S → H := Quotient.lift (d l) fun p q => (he p q).mpr
  have hf : Function.Bijective f := by
    constructor
    · intro x y
      induction x using Quotient.inductionOn with | _ p =>
        induction y using Quotient.inductionOn with | _ q =>
          exact fun h => Quotient.sound ((he p q).mp h)
    · intro x
      obtain ⟨y,hy⟩ := hs l x
      exact ⟨Quotient.mk S y,hy⟩
  let E := Equiv.ofBijective f hf
  let t : AddTorsor H (Quotient S) :=
    { vadd := fun a p => E.symm (a + E p)
      vsub := fun p q => E p - E q
      nonempty := ⟨Quotient.mk S l⟩
      add_vadd := fun a b p => by
        change E.symm (a+b+E p) = E.symm (a+E (E.symm (b+E p)))
        rw [E.apply_symm_apply, add_assoc]
      zero_vadd := fun p => by
        change E.symm (0 + E p) = p
        rw [zero_add, E.symm_apply_apply]
      vsub_vadd' := fun p q => by
        change E.symm (E p - E q + E q) = p
        rw [sub_add_cancel, E.symm_apply_apply]
      vadd_vsub' := fun a p => by
        change E (E.symm (a + E p)) - E p = a
        rw [E.apply_symm_apply,add_sub_cancel_right] }
  refine ⟨t,fun p q => ?_⟩
  change d l q - d l p = d p q
  rw [ha l p q,add_sub_cancel_left]

end GeoVolumeTwo.MOD07

namespace GeoVolumeTwo.MOD07
open Cech ArtinLift Deformations

/-- Reduction to geometric descent on a chosen cover and the positive-degree
comparison maps. The obstruction used here is the class of the actual
composition defect in the chosen coordinates. -/
theorem classifyAtFromDescent {k : Type u} [Field k] {X : SchemeOverRing k}
    [Smooth X.hom] [IsProper X.hom] {F : X.left.Modules} (hf : RepresentsTangent X F)
    {A B : ArtinBase k} (e : SmallExtension A B) (D : Deformation X B)
    {J : Type*} [LinearOrder J] (U : J → X.left.Opens) (hc : iSup U = ⊤)
    {n : ℕ} (b : Module.Basis (Fin n) k (coeff e))
    (M : Composition (Cech.tangent X n) U) (P : Presentation M (Lift e D))
    (h₁ : H1 (Cech.tangent X n) U ≃+ tangentH X F e 1)
    (h₂ : H2 (Cech.tangent X n) U ≃+ tangentH X F e 2) :
    Specs.GeoVolumeTwo.MOD07.classificationAt F e D (h₂ (obstruction M 0)) := by
  have hz : h₂ (obstruction M 0) = 0 ↔ Nonempty (Lift e D) := by
    rw [map_eq_zero_iff _ h₂.injective]
    exact P.existence 0
  refine ⟨hz,fun l => proper l.family,?_,?_⟩
  · let d (l m : Lift e D) := h₁ (relativeClass (P.data l) (P.data m))
    have hs (l) : Function.Surjective (d l) := h₁.surjective.comp (P.classification l).1
    have he (l m) : d l m = 0 ↔ Nonempty (l ⟶ m) := by
      unfold d
      rw [map_eq_zero_iff _ h₁.injective]
      exact (P.classification l).2 m
    have ha (l m r) : d l r = d l m + d m r :=
      (congrArg h₁ (relative_add (P.data l) (P.data m) (P.data r))).trans (map_add h₁ _ _)
    refine ⟨d,hs,he,ha,fun h => ?_⟩
    obtain ⟨l⟩ := hz.mp h
    exact torsorOfDifference d hs he ha l
  · intro l
    obtain ⟨h₀⟩ := degreeZeroComparison U hc F hf b
    obtain ⟨a,ha⟩ := P.symmetries l
    exact ⟨a.trans h₀.symm.toEquiv,fun f g =>
      (congrArg h₀.symm (ha f g)).trans (map_add h₀.symm _ _)⟩

end GeoVolumeTwo.MOD07

namespace GeoVolumeTwo.MOD07.Tangent
open Deformations ArtinLift SchemeFoundations.DerivedSchemeSections
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
variable {k : Type u} [Field k] (X : SchemeOverRing k)
variable {U V : X.left.Opens}

def scale (f : Γ(X.left,U)) (d : tangentSections X U) : tangentSections X U :=
  ⟨fun W => restrictSection X W.property f • d.val W, by
    intro V W a b x
    change restrictSection X b (restrictSection X a f * d.val ⟨V,a⟩ x) =
      restrictSection X (b.trans a) f * d.val ⟨W,b.trans a⟩ (restrictSection X b x)
    rw [map_mul,resComp,d.property]⟩

local instance action (U : X.left.Opens) : SMul Γ(X.left,U) (tangentSections X U) := ⟨scale X⟩

lemma scale_apply (f : Γ(X.left,U)) (d : tangentSections X U)
    (W : Set.Iic U) (x : Γ(X.left,W.val)) :
    (f • d).val W x = restrictSection X W.property f * d.val W x := rfl

local instance modT (U : X.left.Opens) : Module Γ(X.left,U) (tangentSections X U) where
  one_smul d := by ext W x; simp [scale_apply]
  mul_smul a b d := by ext W x; simp [scale_apply,mul_assoc]
  smul_zero a := by ext W x; simp [scale_apply]
  smul_add a d e := by ext W x; simp [scale_apply,mul_add]
  add_smul a b d := by ext W x; simp [scale_apply,add_mul]
  zero_smul d := by ext W x; simp [scale_apply]

lemma scale_res (h : V ≤ U) (f : Γ(X.left,U)) (d : tangentSections X U) :
    restrictTangent X h (f • d) = restrictSection X h f • restrictTangent X h d := by
  ext W x
  change restrictSection X (W.property.trans h) f * _ =
    restrictSection X W.property (restrictSection X h f) * _
  rw [resComp]
  rfl

def tangentModule : X.left.Modules :=
  let P := tangentPresheaf X ⋙ forget₂ (ModuleCat.{u} k) AddCommGrpCat
  letI (W : X.left.Opensᵒᵖ) : Module (X.left.ringCatSheaf.obj.obj W) (P.obj W) :=
    modT X W.unop
  { val := PresheafOfModules.ofPresheaf P (by
      intro W Z i f d
      exact scale_res X i.unop.le f d)
    isSheaf := Presheaf.isSheaf_comp_of_isSheaf _ _ (forget₂ (ModuleCat.{u} k) AddCommGrpCat) (tangent_isSheaf X) }

def sectionsEquiv (U : X.left.Opens) :
    ((sections U ⋙ baseScalars X.hom U).obj (tangentModule X)) ≃ₗ[k] tangentSections X U :=
    { AddEquiv.refl (tangentSections X U) with
      map_smul' := by
        intro r d
        change scalars X U r • (show tangentSections X U from d) = r • _
        ext W x
        rw [scale_apply]
        have h := restrict_smul X W.property r 1
        rw [map_one,Algebra.smul_def,Algebra.smul_def,mul_one,mul_one] at h
        exact congrArg (· * (show tangentSections X U from d).val W x) h }

lemma identifies : IdentifiesTangent X (tangentModule X) (sectionsEquiv X) :=
  ⟨fun _ _ _ _ => rfl,fun _ _ _ _ _ => rfl⟩

lemma represents : RepresentsTangent X (tangentModule X) :=
  ⟨_,identifies X⟩

open KaehlerDifferential
section
variable {R T : Type u} [CommRing R] [CommRing T] [Algebra k R] [Algebra k T]
  [Algebra R T] [IsScalarTower k R T] [Algebra.Smooth k R]
  (f : R) [IsLocalization.Away f T]

include f in
lemma clearDerivation (d : Derivation k T T) :
    ∃ (n : ℕ) (e : Derivation k R R), ∀ x,
      algebraMap R T (e x) = algebraMap R T (f^n) * d (algebraMap R T x) := by
  obtain ⟨g,⟨s,m,rfl⟩,h⟩ := Module.FinitePresentation.exists_lift_of_isLocalizedModule
    (.powers f) (Algebra.linearMap R T) (d.compAlgebraMap R).liftKaehlerDifferential
  refine ⟨m,g.compDer (D k R),fun x => ?_⟩
  have he := LinearMap.congr_fun h (D k R x)
  change algebraMap R T (g (D k R x)) =
    f^m • (d.compAlgebraMap R).liftKaehlerDifferential (D k R x) at he
  rw [Derivation.liftKaehlerDifferential_comp_D,Algebra.smul_def] at he
  exact he

include f in
lemma killDerivation (d : Derivation k R R)
    (hd : ∀ x, algebraMap R T (d x) = 0) : ∃ n : ℕ, ∀ x, f^n * d x = 0 := by
  have h : (Algebra.linearMap R T).comp d.liftKaehlerDifferential =
      (Algebra.linearMap R T).comp (0 : Ω[R⁄k] →ₗ[R] R) := by
    apply Derivation.liftKaehlerDifferential_unique
    ext x
    change algebraMap R T (d.liftKaehlerDifferential (D k R x)) = algebraMap R T 0
    rw [Derivation.liftKaehlerDifferential_comp_D,hd,map_zero]
  obtain ⟨⟨s,m,rfl⟩,he⟩ := Module.Finite.exists_smul_of_comp_eq_of_isLocalizedModule
    (.powers f) (Algebra.linearMap R T) _ _ h
  refine ⟨m,fun x => ?_⟩
  have hh := LinearMap.congr_fun he (D k R x)
  change f^m * d.liftKaehlerDifferential (D k R x) = f^m * 0 at hh
  rwa [Derivation.liftKaehlerDifferential_comp_D,mul_zero] at hh
end

lemma affineSmooth [Smooth X.hom] (hu : IsAffineOpen U) :
    Algebra.Smooth k Γ(X.left,U) := by
  have h := X.hom.smooth_appLE (isAffineOpen_top _) hu (by simp)
  exact (RingHom.Smooth.of_bijective (f := (Scheme.ΓSpecIso (.of k)).inv.hom)
    (ConcreteCategory.bijective_of_isIso _)).comp h

lemma eval_scale (f : Γ(X.left,U)) (d : tangentSections X U) (x : Γ(X.left,U)) :
    evalTangent X U (f • d) x = f * evalTangent X U d x := by
  change restrictSection X (show U ≤ U from le_rfl) f * _ = _
  have h : restrictSection X (show U ≤ U from le_rfl) f = f :=
    congrArg (fun g : Γ(X.left,U) ⟶ Γ(X.left,U) => g.hom f)
      (X.left.presheaf.map_id (Opposite.op U))
  rw [h]
  rfl

lemma eval_res (a : V ≤ U) (d : tangentSections X U) (x : Γ(X.left,U)) :
    evalTangent X V (restrictTangent X a d) (restrictSection X a x) =
      restrictSection X a (evalTangent X U d x) :=
  (d.property U V le_rfl a x).symm

lemma principal_surj [Smooth X.hom] (hu : IsAffineOpen U)
    (f : Γ(X.left,U)) (a : V ≤ U) (hv : V = X.left.basicOpen f)
    (d : tangentSections X V) :
    ∃ (n : ℕ) (e : tangentSections X U),
      restrictTangent X a e = restrictSection X a (f^n) • d := by
  subst V
  have := hu.isLocalization_basicOpen f
  have := affineSmooth X hu
  have : IsScalarTower k Γ(X.left,U) Γ(X.left,X.left.basicOpen f) := by
    apply IsScalarTower.of_algebraMap_eq
    intro r
    exact (resComp X le_top a (((Scheme.ΓSpecIso (.of k)).inv ≫ X.hom.appTop).hom r)).symm
  obtain ⟨n,l,hl⟩ := clearDerivation f (evalTangent X _ d)
  obtain ⟨e,rfl⟩ := evalSurj X hu l
  refine ⟨n,e,evalInj X (hu.basicOpen f) ?_⟩
  ext y
  apply derivUnique (.powers f) _ _ (RingHom.id Γ(X.left,X.left.basicOpen f))
  intro x
  change evalTangent X _ (restrictTangent X a e) (restrictSection X a x) =
    evalTangent X _ (restrictSection X a (f^n) • d) (restrictSection X a x)
  rw [eval_res,eval_scale]
  exact hl x

lemma principal_zero [Smooth X.hom] (hu : IsAffineOpen U)
    (f : Γ(X.left,U)) (a : V ≤ U) (hv : V = X.left.basicOpen f)
    (d : tangentSections X U) (hd : restrictTangent X a d = 0) :
    ∃ n : ℕ, f^n • d = 0 := by
  subst V
  have := hu.isLocalization_basicOpen f
  have := affineSmooth X hu
  have : IsScalarTower k Γ(X.left,U) Γ(X.left,X.left.basicOpen f) := by
    apply IsScalarTower.of_algebraMap_eq
    intro r
    exact (resComp X le_top a (((Scheme.ΓSpecIso (.of k)).inv ≫ X.hom.appTop).hom r)).symm
  obtain ⟨n,hn⟩ := killDerivation (T := Γ(X.left,X.left.basicOpen f)) f
    (evalTangent X U d) (by
      intro x
      change restrictSection X a (evalTangent X U d x) = 0
      rw [← eval_res,hd,map_zero]
      rfl)
  refine ⟨n,evalInj X hu ?_⟩
  ext x
  rw [eval_scale,hn,map_zero]
  rfl

variable {R : CommRingCat.{u}} (i : Spec R ⟶ X.left) [IsOpenImmersion i]
def coord (f : R) : Γ(X.left,i ''ᵁ ⊤) := (i.appIso ⊤).inv ((Scheme.ΓSpecIso R).inv f)

lemma coord_basic (f : R) :
    i ''ᵁ PrimeSpectrum.basicOpen f = X.left.basicOpen (coord X i f) := by
  rw [← basicOpen_eq_of_affine,Scheme.image_basicOpen]
  rfl

lemma coord_scale (V : (Spec R).Opens) (f : R) (n : ℕ)
    (d : Γ((tangentModule X).restrict i,V)) :
    (show tangentSections X (i ''ᵁ V) from f^n • d) =
      restrictSection X (i.image_mono (show V ≤ ⊤ from le_top)) ((coord X i f)^n) •
        (show tangentSections X (i ''ᵁ V) from d) := by
  have h := i.appIso_inv_naturality V.leTop.op
  have he := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h) ((Scheme.ΓSpecIso R).inv (f^n))
  change (i.appIso V).inv ((Spec R).presheaf.map V.leTop.op ((Scheme.ΓSpecIso R).inv (f^n))) =
    restrictSection X (i.image_mono (show V ≤ ⊤ from le_top)) (coord X i (f^n)) at he
  have hp : coord X i (f^n) = (coord X i f)^n := by
    unfold coord
    rw [map_pow,map_pow]
  rw [← hp,← he]
  rfl

set_option maxHeartbeats 600000 in
lemma localizing [Smooth X.hom] :
    IsIso ((tangentModule X).restrict i).fromTildeΓ := by
  apply (isIso_fromTildeΓ_iff_isLocalizing _).mpr
  intro f
  let V := PrimeSpectrum.basicOpen f
  let W := i ''ᵁ ⊤
  have hw : IsAffineOpen W := (isAffineOpen_top _).image_of_isOpenImmersion i
  have a : i ''ᵁ V ≤ W := i.image_mono (show V ≤ ⊤ from le_top)
  refine IsLocalizedModule.Away.mk_of_addCommGroup ?_ ?_ ?_
  · exact Scheme.Modules.isUnit_algebraMap_end_of_le_basicOpen f le_rfl
  · intro d
    obtain ⟨n,e,he⟩ := principal_surj X hw (coord X i f) a (coord_basic X i f) d
    exact ⟨n,e,(coord_scale X i V f n d).trans he.symm⟩
  · intro d hd
    obtain ⟨n,hn⟩ := principal_zero X hw (coord X i f) a (coord_basic X i f) d hd
    refine ⟨n,?_⟩
    have he := coord_scale X i ⊤ f n d
    have hr (x : Γ(X.left,W)) : restrictSection X (show W ≤ W from le_rfl) x = x :=
      congrArg (fun g : Γ(X.left,W) ⟶ Γ(X.left,W) => g.hom x)
        (X.left.presheaf.map_id (Opposite.op W))
    exact he.trans ((congrArg (fun x : Γ(X.left,W) =>
      x • (show tangentSections X W from d)) (hr _)).trans hn)

theorem quasiCoherent [Smooth X.hom] : (tangentModule X).IsQuasicoherent := by
  apply (QCoh.coordinates.2.2 X.left (tangentModule X)).2.mpr
  intro U hu
  exact localizing X hu.fromSpec

end GeoVolumeTwo.MOD07.Tangent
namespace GeoVolumeTwo.MOD07

theorem tangent_exists : Specs.GeoVolumeTwo.MOD07.tangent_exists.{u} := by
  intro k _ X _
  exact ⟨Tangent.tangentModule X,Tangent.represents X,Tangent.quasiCoherent X⟩

end GeoVolumeTwo.MOD07

namespace GeoVolumeTwo.MOD07.Compare
open Cech
variable {k : Type u} [Field k]

section
variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    {n : ℕ}

theorem compareHomology_explicit (f : A →+ B) (g : B →+ C) (h : ∀ a, g (f a) = 0)
    (S : ShortComplex (ModuleCat.{u} k))
    (e₀ : A ≃+ (Fin n → S.X₁)) (e₁ : B ≃+ (Fin n → S.X₂))
    (e₂ : C ≃+ (Fin n → S.X₃))
    (hf : ∀ a i, e₁ (f a) i = S.f (e₀ a i))
    (hg : ∀ b i, e₂ (g b) i = S.g (e₁ b i)) :
    ∃ E : (g.ker ⧸ (f.codRestrict g.ker h).range) ≃+ (Fin n → S.homology),
      ∀ (z : g.ker) i, S.homologyι (E (QuotientAddGroup.mk z) i) =
        S.pOpcycles (e₁ z.val i) := by
  let z : g.ker →+ (Fin n → S.g.hom.ker) :=
    { toFun b i := ⟨e₁ b.val i,by
        change S.g (e₁ b.val i) = 0
        rw [← hg,AddMonoidHom.mem_ker.mp b.property,map_zero,Pi.zero_apply]⟩
      map_zero' := by funext i; apply Subtype.ext; exact congrFun (map_zero e₁) i
      map_add' a b := by funext i; apply Subtype.ext; exact congrFun (map_add e₁ a.val b.val) i }
  have surj : Function.Surjective z := by
    intro y
    obtain ⟨b,hb⟩ := e₁.surjective (fun i => (y i).val)
    have hz : g b = 0 := by
      apply e₂.injective
      rw [map_zero]
      funext i
      rw [hg,hb]
      exact (y i).property
    exact ⟨⟨b,hz⟩,funext fun i => Subtype.ext (congrFun hb i)⟩
  let Q := S.moduleCatToCycles.range
  let p : g.ker →+ (Fin n → (S.g.hom.ker ⧸ Q)) :=
    { toFun b i := Q.mkQ (z b i)
      map_zero' := by funext i; simp
      map_add' a b := by funext i; simp }
  have hp : Function.Surjective p := by
    intro y
    choose t ht using fun i => Q.mkQ_surjective (y i)
    obtain ⟨a,ha⟩ := surj t
    exact ⟨a,funext fun i => (congrArg Q.mkQ (congrFun ha i)).trans (ht i)⟩
  have ker : (f.codRestrict g.ker h).range = p.ker := by
    ext b
    rw [AddMonoidHom.mem_ker,funext_iff]
    change (∃ a, f.codRestrict g.ker h a = b) ↔ ∀ i, Q.mkQ (z b i) = 0
    simp only [← LinearMap.mem_ker,Submodule.ker_mkQ]
    constructor
    · rintro ⟨a,rfl⟩ i
      exact ⟨e₀ a i,Subtype.ext (hf a i).symm⟩
    · intro hb
      choose x hx using fun i => (show ∃ t, S.moduleCatToCycles t = z b i from hb i)
      obtain ⟨a,ha⟩ := e₀.surjective x
      refine ⟨a,Subtype.ext (e₁.injective ?_)⟩
      funext i
      change e₁ (f a) i = e₁ b.val i
      rw [hf,ha]
      exact congrArg Subtype.val (hx i)
  refine ⟨(QuotientAddGroup.quotientAddEquivOfEq ker).trans
    ((QuotientAddGroup.quotientKerEquivOfSurjective p hp).trans
      (AddEquiv.piCongrRight fun _ => S.moduleCatHomologyIso.symm.toLinearEquiv.toAddEquiv)),?_⟩
  intro x i
  have hπ : S.moduleCatLeftHomologyData.π ≫ S.moduleCatHomologyIso.inv ≫ S.homologyι =
      S.moduleCatLeftHomologyData.i ≫ S.pOpcycles := by
    rw [← Category.assoc,← S.moduleCatCyclesIso_inv_π,Category.assoc,S.homology_π_ι,
      ← Category.assoc,S.moduleCatCyclesIso_inv_iCycles]
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hπ) (z x i)

theorem compareHomology (f : A →+ B) (g : B →+ C) (h : ∀ a, g (f a) = 0)
    (S : ShortComplex (ModuleCat.{u} k))
    (e₀ : A ≃+ (Fin n → S.X₁)) (e₁ : B ≃+ (Fin n → S.X₂))
    (e₂ : C ≃+ (Fin n → S.X₃))
    (hf : ∀ a i, e₁ (f a) i = S.f (e₀ a i))
    (hg : ∀ b i, e₂ (g b) i = S.g (e₁ b i)) :
    Nonempty ((g.ker ⧸ (f.codRestrict g.ker h).range) ≃+ (Fin n → S.homology)) := by
  exact ⟨(compareHomology_explicit f g h S e₀ e₁ e₂ hf hg).choose⟩

end
open LinearAlgebraicGroups.Specs.OrderedCechComparison
open Deformations
variable {J : Type u} [LinearOrder J] (X : GeoVolumeTwo.SchemeOverRing k)
  (U : J → X.left.Opens) (n : ℕ)

abbrev P := coefficientPresheaf (X := X) (Tangent.tangentModule X)
abbrev K := cechComplex U (P X)

private lemma recover {m : ℕ} (x : term U (P X) m) (e e' : Fin (m+1) ↪o J)
    {V : X.left.Opens} (a : V ≤ tupleOpen U e') (b : tupleOpen U e ≤ V) (he : e' = e) :
    restrictTangent X b (restrictTangent X a (x e')) = x e := by
  subst e'
  rfl

set_option backward.isDefEq.respectTransparency false

def tuple0 (i : J)  : Fin 1 ↪o J :=
  OrderEmbedding.ofStrictMono ![i] (by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro r
    exact Fin.elim0 r)

lemma open0 (e : Fin 1 ↪o J) :
    tupleOpen U e = U (e 0) := by
  apply le_antisymm
  · exact iInf_le (fun j => U (e j)) 0
  · apply le_iInf; intro r; fin_cases r
    · exact le_rfl

def E0 : C0 (Cech.tangent X n) U ≃+ (Fin n → term U (P X) 0) where
  toFun x r e := restrictTangent X (open0 X U e).le (x (e 0) r)
  invFun y i r :=
    restrictTangent X (open0 X U (tuple0 i)).ge (y r (tuple0 i))
  left_inv _ := rfl
  right_inv y := by
    funext r e
    apply recover X U (y r) e (tuple0 (e 0))
    ext i; fin_cases i; rfl
  map_add' _ _ := rfl

def tuple1 (i j : J) (a : PLift (i < j)) : Fin 2 ↪o J :=
  OrderEmbedding.ofStrictMono ![i,j] (by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro r
    fin_cases r
    · exact a.down)

lemma open1 (e : Fin 2 ↪o J) :
    tupleOpen U e = U (e 0) ⊓ U (e 1) := by
  apply le_antisymm
  · exact le_inf (iInf_le (fun j => U (e j)) 0) (iInf_le (fun j => U (e j)) 1)
  · apply le_iInf; intro r; fin_cases r
    · exact inf_le_left.trans (le_rfl)
    · exact inf_le_right

def E1 : C1 (Cech.tangent X n) U ≃+ (Fin n → term U (P X) 1) where
  toFun x r e := restrictTangent X (open1 X U e).le (x (e 0) (e 1) ⟨e.strictMono (show (0 : Fin 2) < 1 by decide)⟩ r)
  invFun y i j a r :=
    restrictTangent X (open1 X U (tuple1 i j a)).ge (y r (tuple1 i j a))
  left_inv _ := rfl
  right_inv y := by
    funext r e
    apply recover X U (y r) e (tuple1 (e 0) (e 1) ⟨e.strictMono (show (0 : Fin 2) < 1 by decide)⟩)
    ext i; fin_cases i <;> rfl
  map_add' _ _ := rfl

def tuple2 (i j p : J) (a : PLift (i < j)) (b : PLift (j < p)) : Fin 3 ↪o J :=
  OrderEmbedding.ofStrictMono ![i,j,p] (by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro r
    fin_cases r
    · exact a.down
    · exact b.down)

lemma open2 (e : Fin 3 ↪o J) :
    tupleOpen U e = U (e 0) ⊓ U (e 1) ⊓ U (e 2) := by
  apply le_antisymm
  · exact le_inf (le_inf (iInf_le (fun j => U (e j)) 0) (iInf_le (fun j => U (e j)) 1)) (iInf_le (fun j => U (e j)) 2)
  · apply le_iInf; intro r; fin_cases r
    · exact inf_le_left.trans (inf_le_left.trans (le_rfl))
    · exact inf_le_left.trans (inf_le_right)
    · exact inf_le_right

def E2 : C2 (Cech.tangent X n) U ≃+ (Fin n → term U (P X) 2) where
  toFun x r e := restrictTangent X (open2 X U e).le (x (e 0) (e 1) (e 2) ⟨e.strictMono (show (0 : Fin 3) < 1 by decide)⟩ ⟨e.strictMono (show (1 : Fin 3) < 2 by decide)⟩ r)
  invFun y i j p a b r :=
    restrictTangent X (open2 X U (tuple2 i j p a b)).ge (y r (tuple2 i j p a b))
  left_inv _ := rfl
  right_inv y := by
    funext r e
    apply recover X U (y r) e (tuple2 (e 0) (e 1) (e 2) ⟨e.strictMono (show (0 : Fin 3) < 1 by decide)⟩ ⟨e.strictMono (show (1 : Fin 3) < 2 by decide)⟩)
    ext i; fin_cases i <;> rfl
  map_add' _ _ := rfl

def tuple3 (i j p q : J) (a : PLift (i < j)) (b : PLift (j < p)) (c : PLift (p < q)) : Fin 4 ↪o J :=
  OrderEmbedding.ofStrictMono ![i,j,p,q] (by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro r
    fin_cases r
    · exact a.down
    · exact b.down
    · exact c.down)

lemma open3 (e : Fin 4 ↪o J) :
    tupleOpen U e = U (e 0) ⊓ U (e 1) ⊓ U (e 2) ⊓ U (e 3) := by
  apply le_antisymm
  · exact le_inf (le_inf (le_inf (iInf_le (fun j => U (e j)) 0) (iInf_le (fun j => U (e j)) 1)) (iInf_le (fun j => U (e j)) 2)) (iInf_le (fun j => U (e j)) 3)
  · apply le_iInf; intro r; fin_cases r
    · exact inf_le_left.trans (inf_le_left.trans (inf_le_left.trans (le_rfl)))
    · exact inf_le_left.trans (inf_le_left.trans (inf_le_right))
    · exact inf_le_left.trans (inf_le_right)
    · exact inf_le_right

def E3 : C3 (Cech.tangent X n) U ≃+ (Fin n → term U (P X) 3) where
  toFun x r e := restrictTangent X (open3 X U e).le (x (e 0) (e 1) (e 2) (e 3) ⟨e.strictMono (show (0 : Fin 4) < 1 by decide)⟩ ⟨e.strictMono (show (1 : Fin 4) < 2 by decide)⟩ ⟨e.strictMono (show (2 : Fin 4) < 3 by decide)⟩ r)
  invFun y i j p q a b c r :=
    restrictTangent X (open3 X U (tuple3 i j p q a b c)).ge (y r (tuple3 i j p q a b c))
  left_inv _ := rfl
  right_inv y := by
    funext r e
    apply recover X U (y r) e (tuple3 (e 0) (e 1) (e 2) (e 3) ⟨e.strictMono (show (0 : Fin 4) < 1 by decide)⟩ ⟨e.strictMono (show (1 : Fin 4) < 2 by decide)⟩ ⟨e.strictMono (show (2 : Fin 4) < 3 by decide)⟩)
    ext i; fin_cases i <;> rfl
  map_add' _ _ := rfl

lemma step (j : ℕ) :
    (K X U).d j (j+1) = differential U (P X) j :=
  CochainComplex.of_d (K X U).X (differential U (P X)) j

set_option maxHeartbeats 800000

lemma step0 (x : C0 (Cech.tangent X n) U) (r : Fin n) :
    E1 X U n (δ₀ (Cech.tangent X n) U x) r =
      (K X U).d 0 (0+1) (E0 X U n x r) := by
  rw [step,differential,Fin.sum_univ_two]
  norm_num [← sub_eq_add_neg]
  rfl

lemma step1 (x : C1 (Cech.tangent X n) U) (r : Fin n) :
    E2 X U n (δ₁ (Cech.tangent X n) U x) r =
      (K X U).d 1 (1+1) (E1 X U n x r) := by
  rw [step,differential,Fin.sum_univ_three]
  norm_num [← sub_eq_add_neg]
  rfl

lemma step2 (x : C2 (Cech.tangent X n) U) (r : Fin n) :
    E3 X U n (δ₂ (Cech.tangent X n) U x) r =
      (K X U).d 2 (2+1) (E2 X U n x r) := by
  rw [step,differential,Fin.sum_univ_four]
  norm_num [← sub_eq_add_neg]
  rfl

theorem cohomology1 :
    Nonempty (H1 (Cech.tangent X n) U ≃+ (Fin n → (K X U).homology 1)) := by
  obtain ⟨E⟩ := compareHomology (δ₀ (Cech.tangent X n) U) (δ₁ (Cech.tangent X n) U)
    (d10 _ _) ((K X U).sc' 0 1 2)
    (E0 X U n) (E1 X U n) (E2 X U n) (step0 X U n) (step1 X U n)
  exact ⟨E.trans (AddEquiv.piCongrRight fun _ =>
    ((K X U).homologyIsoSc' 0 1 2 (by apply ComplexShape.prev_eq'; rfl) (by apply ComplexShape.next_eq'; rfl)).symm.toLinearEquiv.toAddEquiv)⟩

theorem cohomology2 :
    Nonempty (H2 (Cech.tangent X n) U ≃+ (Fin n → (K X U).homology 2)) := by
  obtain ⟨E⟩ := compareHomology (δ₁ (Cech.tangent X n) U) (δ₂ (Cech.tangent X n) U)
    (d21 _ _) ((K X U).sc' 1 2 3)
    (E1 X U n) (E2 X U n) (E3 X U n) (step1 X U n) (step2 X U n)
  exact ⟨E.trans (AddEquiv.piCongrRight fun _ =>
    ((K X U).homologyIsoSc' 1 2 3 (by apply ComplexShape.prev_eq'; rfl) (by apply ComplexShape.next_eq'; rfl)).symm.toLinearEquiv.toAddEquiv)⟩

open ArtinLift
variable [Smooth X.hom] [IsProper X.hom] [Fintype J]
  (hc : iSup U = ⊤) (ha : ∀ j, IsAffineOpen (U j))
  {A B : ArtinBase k} {e : SmallExtension A B} {n : ℕ}
  (b : Module.Basis (Fin n) k (coeff e))

include hc ha in
theorem positive (b : Module.Basis (Fin n) k (coeff e)) (q : ℕ) :
    Nonempty ((Fin n → (K X U).homology q) ≃+
      tangentH X (Tangent.tangentModule X) e q) := by
  obtain ⟨α,_⟩ := ZCoh.cech.2.2 X.hom U hc (ZCoh.cech.1 X.hom U ha)
  let L := (α (Tangent.tangentModule X) (Tangent.quasiCoherent X) q).toLinearEquiv
  let G := TensorProduct.equivFinsuppOfBasisRight
      (M := (baseCohomology X.hom ⊤ q).obj (Tangent.tangentModule X)) b ≪≫ₗ
    Finsupp.linearEquivFunOnFinite k _ (Fin n) ≪≫ₗ
    LinearEquiv.piCongrRight (fun _ => L)
  exact ⟨G.symm.toAddEquiv⟩

end GeoVolumeTwo.MOD07.Compare
namespace GeoVolumeTwo.MOD07.Affine
open Deformations ArtinLift
attribute [local instance] sectionAlgebra
variable {k : Type u} [Field k] {A B : ArtinBase k} {e : SmallExtension A B}
  {X : SchemeOverRing k} {U V : X.left.Opens}
  {S : Type u} [CommRing S] [Algebra A.ring S] {ρ : S →+* Γ(X.left,U)}

/-- Coordinate rings of affine charts over A, with the specified old
reduction S and its special fibre over U. -/
structure Chart (e : SmallExtension A B) (X : SchemeOverRing k) (U : X.left.Opens)
    {S : Type u} [CommRing S] [Algebra A.ring S] (ρ : S →+* Γ(X.left,U)) where
  R : Type u
  [ring : CommRing R]
  [alg : Algebra A.ring R]
  [ground : Algebra k R]
  [tower : IsScalarTower k A.ring R]
  [smooth : Algebra.Smooth A.ring R]
  red : R →ₐ[A.ring] S
  onto : Function.Surjective red
  ker : RingHom.ker red.toRingHom = (kernel e).map (algebraMap A.ring R)
  special : R →ₐ[k] Γ(X.left,U)
  fibre : Fibre A special
  agree : ∀ x, special x = ρ (red x)
  affine : IsAffineOpen U

attribute [instance] Chart.ring Chart.alg Chart.ground Chart.tower Chart.smooth
variable (C D E F : Chart e X U ρ)

def Chart.modI (C : Chart e X U ρ) :
    (C.R ⧸ (kernel e).map (algebraMap A.ring C.R)) ≃ₐ[A.ring] S :=
  (Ideal.quotientEquivAlgOfEq A.ring C.ker.symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective C.onto)

abbrev Arrow := {f : C.R ≃ₐ[A.ring] D.R // ∀ x, D.red (f x) = C.red x}

lemma comparison : Nonempty (Arrow C D) := by
  obtain ⟨f,hf⟩ := ArtinLift.compare e (C.modI.trans D.modI.symm)
  refine ⟨f,fun x => ?_⟩
  have h := congrArg D.modI (hf x)
  rw [AlgEquiv.trans_apply,AlgEquiv.apply_symm_apply] at h
  exact h

def refl : Arrow C C := ⟨AlgEquiv.refl,fun _ => rfl⟩

variable {C D E F}

def thenMap (f : Arrow C D) (g : Arrow D E) : Arrow C E :=
  ⟨f.val.trans g.val,fun x => (g.property _).trans (f.property x)⟩

def reverseMap (f : Arrow C D) : Arrow D C :=
  ⟨f.val.symm,fun x => by rw [← f.property,AlgEquiv.apply_symm_apply]⟩

lemma arrow_ext {f g : Arrow C D} (h : ∀ x, f.val x = g.val x) : f = g :=
  Subtype.ext (AlgEquiv.ext h)

lemma special_map (f : Arrow C D) (x) : D.special (f.val x) = C.special x := by
  rw [D.agree,C.agree,f.property]

def asAut (C : Chart e X U ρ) : Arrow C C ≃ markedAut e C.R where
  toFun f := ⟨f.val,fun x => by
    rw [← C.ker,RingHom.mem_ker]
    change C.red (f.val x - x) = 0
    rw [map_sub,f.property,sub_self]⟩
  invFun f := ⟨f.val,fun x => by
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact RingHom.mem_ker.mp (show f.val x - x ∈ RingHom.ker C.red.toRingHom by
      rw [C.ker]; exact f.property x)⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable {n : ℕ} (b : Module.Basis (Fin n) k (coeff e))

abbrev Band (X : SchemeOverRing k) (U : X.left.Opens) (n : ℕ) :=
  Fin n → tangentSections X U

def logAut (C : Chart e X U ρ) (b : Module.Basis (Fin n) k (coeff e)) :
    Arrow C C ≃ Band X U n :=
  (asAut C).trans ((ArtinLift.automorphisms e b C.special C.fibre).choose.trans
    (Equiv.piCongrRight fun _ =>
      (Equiv.ofBijective (evalTangent X U) ⟨evalInj X C.affine,evalSurj X C.affine⟩).symm))

lemma log_expansion (f : Arrow C C) :
    Expansion b C.special (asAut C f)
      (fun r => evalTangent X U (logAut C b f r)) := by
  have he : (fun r => evalTangent X U (logAut C b f r)) =
      (ArtinLift.automorphisms e b C.special C.fibre).choose (asAut C f) := by
    funext r
    exact (Equiv.ofBijective (evalTangent X U) ⟨evalInj X C.affine,
      evalSurj X C.affine⟩).apply_symm_apply _
  rw [he]
  exact (ArtinLift.automorphisms e b C.special C.fibre).choose_spec.1 _

lemma log_then (f g : Arrow C C) :
    logAut C b (thenMap f g) = logAut C b f + logAut C b g := by
  have h := (ArtinLift.automorphisms e b C.special C.fibre).choose_spec.2
    (asAut C f) (asAut C g) (asAut C (thenMap f g)) rfl
  funext r
  apply evalInj X C.affine
  rw [Pi.add_apply,map_add]
  let L := Equiv.ofBijective (evalTangent X U) ⟨evalInj X C.affine,evalSurj X C.affine⟩
  have he (a : Arrow C C) : evalTangent X U (logAut C b a r) =
      (ArtinLift.automorphisms e b C.special C.fibre).choose (asAut C a) r :=
    L.apply_symm_apply _
  rw [he,he,he,h]
  rfl

def expAut (C : Chart e X U ρ) (b : Module.Basis (Fin n) k (coeff e))
    (d : Band X U n) : Arrow C C := (logAut C b).symm d

lemma exp_add (d l : Band X U n) :
    expAut C b (d+l) = thenMap (expAut C b d) (expAut C b l) := by
  apply (logAut C b).injective
  rw [log_then]
  simp [expAut]

lemma exp_zero : expAut C b 0 = refl C := by
  have h : logAut C b (refl C) = 0 :=
    add_left_cancel ((log_then b (refl C) (refl C)).symm.trans (add_zero _).symm)
  exact (logAut C b).symm_apply_eq.mpr h.symm

lemma exp_expansion (d : Band X U n) :
    Expansion b C.special (asAut C (expAut C b d))
      (fun r => evalTangent X U (d r)) := by
  simpa only [expAut,Equiv.apply_symm_apply] using log_expansion b (expAut C b d)

lemma central (f : Arrow C D) (d : Band X U n) :
    thenMap (expAut C b d) f = thenMap f (expAut D b d) := by
  apply arrow_ext
  exact (ArtinLift.natural e b C.special D.special C.fibre D.fibre
    f.val.toAlgHom (AlgHom.id k _) (special_map f) _ _ _ _
    (exp_expansion (C := C) b d) (exp_expansion (C := D) b d)).mpr (fun _ _ => rfl)

def translate (f : Arrow C D) (d : Band X U n) := thenMap f (expAut D b d)

lemma translate_add (f : Arrow C D) (d l : Band X U n) :
    translate b (translate b f d) l = translate b f (d+l) := by
  unfold translate
  rw [exp_add]
  rfl

lemma translate_comp (f : Arrow C D) (g : Arrow D E) (d l : Band X U n) :
    thenMap (translate b f d) (translate b g l) = translate b (thenMap f g) (d+l) := by
  rw [← translate_add]
  exact congrArg (fun t => thenMap f (thenMap t (expAut E b l))) (central b g d)

def coordinates (f : Arrow C D) (b : Module.Basis (Fin n) k (coeff e)) :
    Band X U n ≃ Arrow C D where
  toFun := translate b f
  invFun g := logAut D b (thenMap (reverseMap f) g)
  left_inv d := by
    have h : thenMap (reverseMap f) (translate b f d) = expAut D b d := by
      apply arrow_ext
      intro x
      change (expAut D b d).val (f.val (f.val.symm x)) = _
      rw [AlgEquiv.apply_symm_apply]
    dsimp only
    rw [h]
    exact (logAut D b).apply_symm_apply _
  right_inv g := by
    unfold translate expAut
    rw [Equiv.symm_apply_apply]
    apply arrow_ext
    intro x
    change g.val (f.val.symm (f.val x)) = _
    rw [AlgEquiv.symm_apply_apply]

lemma translate_origin (f : Arrow C D) : translate b f 0 = f := by
  unfold translate
  rw [exp_zero]
  rfl

lemma translate_inj (f : Arrow C D) : Function.Injective (translate b f) :=
  (coordinates f b).injective

variable {S' : Type u} [CommRing S'] [Algebra A.ring S'] {σ : S' →+* Γ(X.left,V)}
    {C' D' : Chart e X V σ}

lemma exp_res (a : V ≤ U) (r : C.R →ₐ[A.ring] C'.R)
    (hr : ∀ x, C'.special (r x) = restrictSection X a (C.special x))
    (d : Band X U n) (x : C.R) :
    r ((expAut C b d).val x) =
      (expAut C' b (fun j => restrictTangent X a (d j))).val (r x) := by
  let c : Γ(X.left,U) →ₐ[k] Γ(X.left,V) :=
    { restrictSection X a with
      commutes' := by
        intro s
        change restrictSection X a (algebraMap k _ s) = algebraMap k _ s
        simpa! only [Algebra.smul_def,mul_one,map_one] using restrict_smul X a s 1 }
  exact (ArtinLift.natural e b C.special C'.special C.fibre C'.fibre r c hr _ _ _ _
    (exp_expansion (C := C) b d)
    (exp_expansion (C := C') b (fun j => restrictTangent X a (d j)))).mpr
      (fun j y => (d j).property U V le_rfl a y) x

lemma translate_res (a : V ≤ U) (r : C.R →ₐ[A.ring] C'.R) (s : D.R →ₐ[A.ring] D'.R)
    (hs : ∀ x, D'.special (s x) = restrictSection X a (D.special x))
    (f : Arrow C D) (g : Arrow C' D') (h : ∀ x, s (f.val x) = g.val (r x))
    (d : Band X U n) (x : C.R) :
    s ((translate b f d).val x) =
      (translate b g (fun j => restrictTangent X a (d j))).val (r x) := by
  change s ((expAut D b d).val (f.val x)) = _
  rw [exp_res b a s hs d,h]
  rfl

/-- The defect measured at the target ring of the comparison. -/
def triangle (f : Arrow C D) (g : Arrow D E) (h : Arrow C E) : Band X U n :=
  (coordinates h b).symm (thenMap f g)

lemma triangle_eq (f : Arrow C D) (g : Arrow D E) (h : Arrow C E) :
    translate b h (triangle b f g h) = thenMap f g :=
  (coordinates h b).apply_symm_apply _

lemma triangle_change (f : Arrow C D) (g : Arrow D E) (h : Arrow C E)
    (x y z : Band X U n) :
    triangle b (translate b f x) (translate b g y) (translate b h z) =
      triangle b f g h + x + y - z := by
  apply translate_inj b (translate b h z)
  rw [triangle_eq,translate_comp,← triangle_eq b f g h,translate_add,translate_add]
  congr 1
  abel

lemma quadruple (f : Arrow C D) (g : Arrow D E) (h : Arrow E F)
    (fg : Arrow C E) (gh : Arrow D F) (fgh : Arrow C F) :
    triangle b g h gh - triangle b fg h fgh +
      triangle b f gh fgh - triangle b f g fg = 0 := by
  have left : translate b fgh (triangle b fg h fgh + triangle b f g fg) =
      thenMap (thenMap f g) h := by
    rw [← translate_add,triangle_eq]
    have hl := translate_comp b fg h (triangle b f g fg) 0
    rw [triangle_eq,translate_origin,add_zero] at hl
    exact hl.symm
  have right : translate b fgh (triangle b f gh fgh + triangle b g h gh) =
      thenMap f (thenMap g h) := by
    rw [← translate_add,triangle_eq]
    have hr := translate_comp b f gh 0 (triangle b g h gh)
    rw [triangle_eq,translate_origin,zero_add] at hr
    exact hr.symm
  have he := translate_inj b fgh (left.trans right.symm)
  calc
    _ = (triangle b f gh fgh + triangle b g h gh) -
      (triangle b fg h fgh + triangle b f g fg) := by abel
    _ = 0 := sub_eq_zero.mpr he.symm

variable {E' : Chart e X V σ}

lemma triangle_res (a : V ≤ U)
    (r : C.R →ₐ[A.ring] C'.R) (s : D.R →ₐ[A.ring] D'.R) (t : E.R →ₐ[A.ring] E'.R)
    (ht : ∀ x, E'.special (t x) = restrictSection X a (E.special x))
    (cancel : ∀ p q : Arrow C' E', (∀ x, p.val (r x) = q.val (r x)) → p = q)
    (f : Arrow C D) (g : Arrow D E) (h : Arrow C E)
    (f' : Arrow C' D') (g' : Arrow D' E') (h' : Arrow C' E')
    (hf : ∀ x, s (f.val x) = f'.val (r x))
    (hg : ∀ x, t (g.val x) = g'.val (s x))
    (hh : ∀ x, t (h.val x) = h'.val (r x)) :
    (fun j => restrictTangent X a (triangle b f g h j)) = triangle b f' g' h' := by
  apply translate_inj b h'
  rw [triangle_eq]
  apply cancel
  intro x
  rw [← translate_res b a r t ht h h' hh,triangle_eq]
  change t (g.val (f.val x)) = g'.val (f'.val (r x))
  rw [hg,hf]

end GeoVolumeTwo.MOD07.Affine

namespace GeoVolumeTwo.MOD07.Cech
variable {L : Type u} [SemilatticeInf L] {J : Type*} [LinearOrder J]
  {T : Sections L} {U : J → L}

/-- Once the defect of the chosen pair comparisons is known, compositions
in their coordinates are defined even on non-affine subopens by restriction. -/
def compositionOfCycle (z : Z2 T U) : Composition T U where
  mul {_ _ _} a b {_} h x y := T.res h (z.val _ _ _ a b) + x + y
  shift := by intros; abel
  restrict := by intros; simp only [map_add,Sections.trans]
  assoc := by
    intro i j k l a b c x y w
    have h := congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun
      (AddMonoidHom.mem_ker.mp z.property) i) j) k) l) a) b) c
    simp only [δ₂,AddMonoidHom.coe_mk,ZeroHom.coe_mk,d2,Pi.zero_apply] at h
    have aux {G : Type u} [AddCommGroup G] {A B C D : G} (x y w : G)
        (h : A - B + C - D = 0) : B + (D + x + y) + w = C + x + (A + y + w) := by
      rw [← sub_eq_zero]
      calc
        _ = -(A - B + C - D) := by abel
        _ = 0 := by rw [h,neg_zero]
    exact aux x y w h

lemma origin_defect (z : Z2 T U) : defect (compositionOfCycle z) 0 = z.val := by
  funext i j k a b
  simp only [defect,compositionOfCycle,Pi.zero_apply,map_zero,add_zero,sub_zero,Sections.ident]

end GeoVolumeTwo.MOD07.Cech

namespace GeoVolumeTwo.MOD07.Affine
open Cech Deformations ArtinLift
variable {k : Type u} [Field k] {A B : ArtinBase k} {e : SmallExtension A B}
  {X : SchemeOverRing k} {J : Type u} [LinearOrder J] {U : J → X.left.Opens}

/-- Restrictions of affine lift charts to affine opens of the special fibre.
The epimorphism condition expresses that further restriction between affines
comes from an open immersion. -/
structure Atlas (e : SmallExtension A B) (X : SchemeOverRing k) (U : J → X.left.Opens) where
  affine : ∀ i, IsAffineOpen (U i)
  S : X.left.affineOpens → Type u
  [ring : ∀ V, CommRing (S V)]
  [alg : ∀ V, Algebra A.ring (S V)]
  ρ : ∀ V, S V →+* Γ(X.left,V.val)
  chart : ∀ (V : X.left.affineOpens) (i : J), V.val ≤ U i → Chart e X V.val (ρ V)
  res : ∀ {V W : X.left.affineOpens} (a : W.val ≤ V.val) {i : J} (h : V.val ≤ U i),
    (chart V i h).R →ₐ[A.ring] (chart W i (a.trans h)).R
  special : ∀ {V W : X.left.affineOpens} (a : W.val ≤ V.val) {i : J} (h : V.val ≤ U i) x,
    (chart W i (a.trans h)).special (res (V := V) (W := W) a h x) =
      restrictSection X a ((chart V i h).special x)
  epi : ∀ {V W : X.left.affineOpens} (a : W.val ≤ V.val) {i : J} (h : V.val ≤ U i)
      {j : J} (hj : W.val ≤ U j) (p q : Arrow (chart W i (a.trans h)) (chart W j hj)),
    (∀ x, p.val (res (V := V) (W := W) a h x) = q.val (res (V := V) (W := W) a h x)) → p = q

attribute [instance] Atlas.ring Atlas.alg

structure Choices (T : Atlas e X U) where
  pair : ∀ {i j : J}, PLift (i < j) → ∀ (V : X.left.affineOpens)
    (hi : V.val ≤ U i) (hj : V.val ≤ U j), Arrow (T.chart V i hi) (T.chart V j hj)
  compatible : ∀ {i j : J} (a : PLift (i < j)) {V W : X.left.affineOpens}
    (h : W.val ≤ V.val) (hi : V.val ≤ U i) (hj : V.val ≤ U j) x,
    T.res (V := V) (W := W) h hj ((pair a V hi hj).val x) =
      (pair a W (h.trans hi) (h.trans hj)).val (T.res (V := V) (W := W) h hi x)

variable {T : Atlas e X U} (P : Choices T) {n : ℕ} (b : Module.Basis (Fin n) k (coeff e))

def face {i j l : J} (a : PLift (i < j)) (c : PLift (j < l))
    (V : X.left.affineOpens) (h : V.val ≤ U i ⊓ U j ⊓ U l) : Band X V.val n :=
  triangle b (P.pair a V (h.trans (inf_le_left.trans inf_le_left))
    (h.trans (inf_le_left.trans inf_le_right)))
    (P.pair c V _ (h.trans inf_le_right))
    (P.pair ⟨a.down.trans c.down⟩ V _ _)

lemma face_res {i j l : J} (a : PLift (i < j)) (c : PLift (j < l))
    {V W : X.left.affineOpens} (h : V.val ≤ U i ⊓ U j ⊓ U l) (g : W.val ≤ V.val) :
    (Cech.tangent X n).res g (face P b a c V h) = face P b a c W (g.trans h) := by
  let hi := h.trans (inf_le_left.trans inf_le_left)
  let hj := h.trans (inf_le_left.trans inf_le_right)
  let hl := h.trans inf_le_right
  exact triangle_res b g (T.res (V := V) (W := W) g hi) (T.res (V := V) (W := W) g hj)
    (T.res (V := V) (W := W) g hl) (T.special (V := V) (W := W) g hl)
    (T.epi (V := V) (W := W) g hi (g.trans hl)) _ _ _ _ _ _
    (P.compatible a (V := V) (W := W) g hi hj)
    (P.compatible c (V := V) (W := W) g hj hl)
    (P.compatible ⟨a.down.trans c.down⟩ (V := V) (W := W) g hi hl)

variable [X.left.IsSeparated]

def defects : C2 (Cech.tangent X n) U := fun i j l a c =>
  face P b a c ⟨_,((T.affine i).inf (T.affine j)).inf (T.affine l)⟩ le_rfl

lemma defects_res {i j l : J} (a : PLift (i < j)) (c : PLift (j < l))
    {W : X.left.Opens} (hw : IsAffineOpen W) (h : W ≤ U i ⊓ U j ⊓ U l) :
    (Cech.tangent X n).res h (defects P b i j l a c) = face P b a c ⟨W,hw⟩ h :=
  face_res P b a c (V := ⟨_,((T.affine i).inf (T.affine j)).inf (T.affine l)⟩)
    (W := ⟨W,hw⟩) le_rfl h

def cycle : Z2 (Cech.tangent X n) U := by
  refine ⟨defects P b,?_⟩
  apply AddMonoidHom.mem_ker.mpr
  funext i j l m a c d
  have hw := (((T.affine i).inf (T.affine j)).inf (T.affine l)).inf (T.affine m)
  let W : X.left.affineOpens := ⟨_,hw⟩
  have hi : W.val ≤ U i := inf_le_left.trans (inf_le_left.trans inf_le_left)
  have hj : W.val ≤ U j := inf_le_left.trans (inf_le_left.trans inf_le_right)
  have hl : W.val ≤ U l := inf_le_left.trans inf_le_right
  have hm : W.val ≤ U m := inf_le_right
  simp only [δ₂,AddMonoidHom.coe_mk,ZeroHom.coe_mk,d2,Pi.zero_apply]
  rw [defects_res P b c d hw,defects_res P b ⟨a.down.trans c.down⟩ d hw,
    defects_res P b a ⟨c.down.trans d.down⟩ hw,defects_res P b a c hw]
  exact quadruple b (P.pair a W hi hj) (P.pair c W hj hl) (P.pair d W hl hm)
    (P.pair ⟨a.down.trans c.down⟩ W hi hl) (P.pair ⟨c.down.trans d.down⟩ W hj hm)
    (P.pair ⟨(a.down.trans c.down).trans d.down⟩ W hi hm)

abbrev composition := compositionOfCycle (cycle P b)

def adjusted (x : C1 (Cech.tangent X n) U) {i j : J} (a : PLift (i < j))
    (W : X.left.affineOpens) (hi : W.val ≤ U i) (hj : W.val ≤ U j) :
    Arrow (T.chart W i hi) (T.chart W j hj) :=
  translate b (P.pair a W hi hj) ((Cech.tangent X n).res (le_inf hi hj) (x i j a))

lemma adjusted_defect (x : C1 (Cech.tangent X n) U)
    {i j l : J} (a : PLift (i < j)) (c : PLift (j < l))
    (W : X.left.affineOpens) (hi : W.val ≤ U i) (hj : W.val ≤ U j) (hl : W.val ≤ U l) :
    triangle b (adjusted P b x a W hi hj) (adjusted P b x c W hj hl)
      (adjusted P b x ⟨a.down.trans c.down⟩ W hi hl) =
    (Cech.tangent X n).res (le_inf (le_inf hi hj) hl) (defect (composition P b) x i j l a c) := by
  unfold adjusted
  erw [triangle_change]
  simp only [defect,composition,compositionOfCycle,map_sub,map_add,Sections.trans]
  rw [show (cycle P b).val = defects P b from rfl,defects_res P b a c W.property]
  rfl

lemma strict_glues (x : Strict (composition P b))
    {i j l : J} (a : PLift (i < j)) (c : PLift (j < l))
    (W : X.left.affineOpens) (hi : W.val ≤ U i) (hj : W.val ≤ U j) (hl : W.val ≤ U l) :
    thenMap (adjusted P b x.val a W hi hj) (adjusted P b x.val c W hj hl) =
      adjusted P b x.val ⟨a.down.trans c.down⟩ W hi hl := by
  rw [← triangle_eq b _ _ (adjusted P b x.val ⟨a.down.trans c.down⟩ W hi hl),
    adjusted_defect,x.property,Pi.zero_apply,Pi.zero_apply,Pi.zero_apply,Pi.zero_apply,
    Pi.zero_apply,map_zero]
  exact translate_origin b _

lemma strict_of_glues (x : C1 (Cech.tangent X n) U)
    (h : ∀ {i j l : J} (a : PLift (i < j)) (c : PLift (j < l))
      (W : X.left.affineOpens) (hi : W.val ≤ U i) (hj : W.val ≤ U j) (hl : W.val ≤ U l),
      thenMap (adjusted P b x a W hi hj) (adjusted P b x c W hj hl) =
        adjusted P b x ⟨a.down.trans c.down⟩ W hi hl) :
    defect (composition P b) x = 0 := by
  funext i j l a c
  let W : X.left.affineOpens := ⟨_,((T.affine i).inf (T.affine j)).inf (T.affine l)⟩
  have hi : W.val ≤ U i := inf_le_left.trans inf_le_left
  have hj : W.val ≤ U j := inf_le_left.trans inf_le_right
  have hl : W.val ≤ U l := inf_le_right
  have ht := triangle_eq b (adjusted P b x a W hi hj) (adjusted P b x c W hj hl)
    (adjusted P b x ⟨a.down.trans c.down⟩ W hi hl)
  rw [adjusted_defect,h] at ht
  exact translate_inj b _ (ht.trans (translate_origin b _).symm)

variable (Q : Choices T)

def shift : C1 (Cech.tangent X n) U := fun i j a =>
  let W : X.left.affineOpens := ⟨_,(T.affine i).inf (T.affine j)⟩
  (coordinates (P.pair a W inf_le_left inf_le_right) b).symm
    (Q.pair a W inf_le_left inf_le_right)

lemma adjusted_shift {i j : J} (a : PLift (i < j))
    (W : X.left.affineOpens) (hi : W.val ≤ U i) (hj : W.val ≤ U j) :
    adjusted P b (shift P b Q) a W hi hj = Q.pair a W hi hj := by
  let V : X.left.affineOpens := ⟨_,(T.affine i).inf (T.affine j)⟩
  have g : W.val ≤ V.val := le_inf hi hj
  have h : translate b (P.pair a V inf_le_left inf_le_right) (shift P b Q i j a) =
      Q.pair a V inf_le_left inf_le_right :=
    (coordinates _ b).apply_symm_apply _
  apply T.epi (V := V) (W := W) g inf_le_left hj
  intro x
  have he := translate_res b g (T.res (V := V) (W := W) g (i := i) inf_le_left)
    (T.res (V := V) (W := W) g (i := j) inf_le_right)
    (T.special (V := V) (W := W) g (i := j) inf_le_right)
    _ _ (P.compatible a (V := V) (W := W) g inf_le_left inf_le_right)
    (shift P b Q i j a) x
  rw [h] at he
  exact he.symm.trans (Q.compatible a (V := V) (W := W) g inf_le_left inf_le_right x)

lemma independent_pairs (x y : C1 (Cech.tangent X n) U) :
    obstruction (composition P b) x = obstruction (composition Q b) y := by
  rw [independent _ x (shift P b Q),independent _ y 0]
  apply congrArg QuotientAddGroup.mk
  apply Subtype.ext
  change defect (composition P b) (shift P b Q) = defect (compositionOfCycle (cycle Q b)) 0
  rw [origin_defect]
  funext i j l a c
  let W : X.left.affineOpens := ⟨_,((T.affine i).inf (T.affine j)).inf (T.affine l)⟩
  have h := adjusted_defect P b (shift P b Q) a c W
    (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right) inf_le_right
  rw [adjusted_shift,adjusted_shift,adjusted_shift] at h
  exact h.symm

end GeoVolumeTwo.MOD07.Affine

namespace GeoVolumeTwo.MOD07.Reduction
open Scheme.IdealSheafData Deformations ArtinLift
set_option backward.isDefEq.respectTransparency false
variable {Y Z W : Scheme.{u}}

lemma comap_top [IsAffine Y] [IsAffine Z] (f : Y ⟶ Z) (I : Z.IdealSheafData) :
    (I.comap f).ideal ⟨⊤,isAffineOpen_top Y⟩ =
      (I.ideal ⟨⊤,isAffineOpen_top Z⟩).map f.appTop.hom := by
  let J := (I.ideal ⟨⊤,isAffineOpen_top Z⟩).map f.appTop.hom
  have h : I.comap f ≤ ofIdealTop J := by
    apply le_map_iff_comap_le.mp
    apply le_of_isAffine
    rw [ideal_map_of_isAffineHom]
    change _ ≤ Ideal.comap f.appTop.hom ((ofIdealTop J).ideal ⟨⊤,isAffineOpen_top Y⟩)
    simp only [ofIdealTop_ideal]
    simpa [J] using (Ideal.le_comap_map (f := f.appTop.hom)
      (I := I.ideal ⟨⊤,isAffineOpen_top Z⟩))
  refine le_antisymm ?_ (Ideal.map_le_iff_le_comap.mpr ?_)
  · exact (h _).trans (by simp [J])
  · have hl := I.le_map_comap f ⟨⊤,isAffineOpen_top Z⟩
    rw [ideal_map_of_isAffineHom] at hl
    exact hl

lemma comap_open [IsAffine Z] (f : Y ⟶ Z) (I : Z.IdealSheafData) (U : Y.affineOpens) :
    (I.comap f).ideal U =
      (I.ideal ⟨⊤,isAffineOpen_top Z⟩).map (f.appTop ≫ Y.presheaf.map U.val.leTop.op).hom := by
  have : IsAffine U.val.toScheme := U.property
  have h := comap_top (U.val.ι ≫ f) I
  rw [comap_comp,ideal_comap_of_isOpenImmersion,Scheme.Hom.comp_appTop,
    Scheme.Opens.ι_appTop,Scheme.Opens.ι_appIso] at h
  let P (V : Y.affineOpens) := (I.comap f).ideal V =
    (I.ideal ⟨⊤,isAffineOpen_top Z⟩).map (f.appTop ≫ Y.presheaf.map V.val.leTop.op).hom
  let V : Y.affineOpens := ⟨U.val.ι ''ᵁ ⊤,(isAffineOpen_top _).image_of_isOpenImmersion U.val.ι⟩
  have hv : V = U := Subtype.ext U.val.ι_image_top
  exact Eq.mp (congrArg P hv) (show P V from h)

lemma red_ker [IsAffine Z] (i : W ⟶ Y) [IsClosedImmersion i] (f : Y ⟶ Z)
    (I : Z.IdealSheafData) (h : i.ker = I.comap f) (U : Y.affineOpens) :
    RingHom.ker (i.app U.val).hom =
      (I.ideal ⟨⊤,isAffineOpen_top Z⟩).map (f.appTop ≫ Y.presheaf.map U.val.leTop.op).hom := by
  rw [← comap_open,← h,← map_bot,ideal_map_of_isAffineHom]
  rfl

lemma spec_ker {R S : CommRingCat.{u}} (φ : R ⟶ S) :
    (Spec.map φ).ker.ideal ⟨⊤,isAffineOpen_top _⟩ =
      (RingHom.ker φ.hom).map (Scheme.ΓSpecIso R).inv.hom := by
  rw [Scheme.ker_of_isAffine,ofIdealTop_ideal]
  have he : RingHom.ker (Spec.map φ).appTop.hom =
      (RingHom.ker φ.hom).comap (Scheme.ΓSpecIso R).hom.hom := by
    rw [RingHom.comap_ker]
    change _ = RingHom.ker ((Scheme.ΓSpecIso R).hom ≫ φ).hom
    rw [← Scheme.ΓSpecIso_naturality, CommRingCat.hom_comp]
    exact (RingHom.ker_comp_of_injective _ (ConcreteCategory.bijective_of_isIso _).1).symm
  rw [he]
  simp only [homOfLE_leOfHom,homOfLE_refl,op_id,(Spec R).presheaf.map_id,CommRingCat.hom_id,Ideal.map_id]
  ext x
  rw [Ideal.mem_comap,Ideal.mem_map_iff_of_surjective _ (ConcreteCategory.bijective_of_isIso _).2]
  constructor
  · intro hx; exact ⟨_,hx,(Scheme.ΓSpecIso R).hom_inv_id_apply x⟩
  · rintro ⟨y,hy,rfl⟩
    exact ((Scheme.ΓSpecIso R).inv_hom_id_apply y).symm ▸ hy

lemma quotient_on_open {R S : CommRingCat.{u}} (φ : R ⟶ S)
    (i : W ⟶ Y) [IsClosedImmersion i] (f : Y ⟶ Spec R)
    (h : i.ker = (Spec.map φ).ker.comap f) (U : Y.affineOpens) :
    RingHom.ker (i.app U.val).hom =
      (RingHom.ker φ.hom).map
        ((Scheme.ΓSpecIso R).inv ≫ f.appTop ≫ Y.presheaf.map U.val.leTop.op).hom := by
  rw [red_ker i f _ h U,spec_ker,Ideal.map_map]
  rfl

variable {k : Type u} [Field k] {X : SchemeOverRing k} {A B : ArtinBase k}
  (e : SmallExtension A B)

lemma max_map : (IsLocalRing.maximalIdeal A.ring).map e.π.toRingHom =
    IsLocalRing.maximalIdeal B.ring := by
  rw [← resKer,← resKer,← e.compatible]
  change Ideal.map _ (RingHom.ker (B.residue.toRingHom.comp e.π.toRingHom)) = _
  rw [← RingHom.comap_ker,Ideal.map_comap_of_surjective e.π.toRingHom e.onto]

lemma special_ker {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    (a : A.ring →+* R) (b : B.ring →+* S) (q : R →+* S) (p : S →+* T)
    (hq : Function.Surjective q) (h : q.comp a = b.comp e.π.toRingHom)
    (eq : RingHom.ker q = (kernel e).map a)
    (ep : RingHom.ker p = (IsLocalRing.maximalIdeal B.ring).map b) :
    RingHom.ker (p.comp q) = (IsLocalRing.maximalIdeal A.ring).map a := by
  rw [← RingHom.comap_ker,ep,← max_map e,Ideal.map_map,← h,← Ideal.map_map,
    Ideal.comap_map_of_surjective _ hq,← RingHom.ker_eq_comap_bot,eq]
  exact sup_of_le_left (Ideal.map_mono (kerLe e))

attribute [local instance] sectionAlgebra

lemma chart_of_lift {S : Type u} [CommRing S] (b : B.ring →+* S)
    {U : X.left.Opens} (hu : IsAffineOpen U) (p : S →+* Γ(X.left,U))
    (hp : Function.Surjective p)
    (ep : RingHom.ker p = (IsLocalRing.maximalIdeal B.ring).map b)
    (comm : ∀ r, p (b r) = algebraMap k _ (B.residue r))
    (hl : HasLift e b) :
    letI := (b.comp e.π.toRingHom).toAlgebra
    Nonempty (Affine.Chart e X U p) := by
  let := (b.comp e.π.toRingHom).toAlgebra
  obtain ⟨R,inst,a,q,ha,hq,h,eq⟩ := hl
  let := a.toAlgebra
  let := (a.comp (algebraMap k A.ring)).toAlgebra
  let : IsScalarTower k A.ring R := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let red : R →ₐ[A.ring] S :=
    { q with commutes' := fun r => DFunLike.congr_fun h r }
  let sp : R →ₐ[k] Γ(X.left,U) :=
    { p.comp q with
      commutes' := by
        intro r
        change p ((q.comp a) (algebraMap k A.ring r)) = _
        rw [h]
        change p (b (e.π (algebraMap k A.ring r))) = _
        rw [comm,e.π.commutes,B.residue.commutes,Algebra.algebraMap_self_apply] }
  exact ⟨{ R := R
           smooth := ha
           red := red
           onto := hq
           ker := eq
           special := sp
           fibre := ⟨hp.comp hq,special_ker e a b q p hq h eq ep⟩
           agree := fun _ => rfl
           affine := hu }⟩

variable [Smooth X.hom] [IsProper X.hom] (D : Deformation X B)

lemma point_ker : (point D).ker = (closedPoint B).ker.comap D.space.hom := by
  unfold point
  rw [Scheme.Hom.ker_comp_of_isIso]
  exact ker_fst_of_isClosedImmersion _ _

lemma point_over : point D ≫ D.space.hom = X.hom ≫ closedPoint B := by
  unfold point projection
  rw [Category.assoc,pullback.condition,← Category.assoc]
  exact congrArg (fun f => f ≫ closedPoint B) (Over.w D.marking.inv)

lemma point_comm (V : D.space.left.Opens) (r : B.ring) :
    (point D).app V (chartMap (B := B) D.space V r) =
      algebraMap k Γ(X.left,point D ⁻¹ᵁ V) (B.residue r) := by
  have hs : (Scheme.ΓSpecIso (.of B.ring)).inv ≫ D.space.hom.appTop ≫
      D.space.left.presheaf.map V.leTop.op ≫ (point D).app V =
      CommRingCat.ofHom B.residue.toRingHom ≫ (Scheme.ΓSpecIso (.of k)).inv ≫
      X.hom.appTop ≫ X.left.presheaf.map (point D ⁻¹ᵁ V).leTop.op := by
    rw [(point D).naturality V.leTop.op,← Category.assoc D.space.hom.appTop]
    change (Scheme.ΓSpecIso _).inv ≫ (D.space.hom.appTop ≫ (point D).appTop) ≫ _ = _
    rw [← Scheme.Hom.comp_appTop,point_over,Scheme.Hom.comp_appTop]
    unfold closedPoint
    rw [Category.assoc,← Scheme.ΓSpecIso_inv_naturality_assoc]
    rfl
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hs) r

lemma chart (V : D.space.left.Opens) (hv : IsAffineOpen V) :
    letI := ((chartMap (B := B) D.space V).comp e.π.toRingHom).toAlgebra
    Nonempty (Affine.Chart e X (point D ⁻¹ᵁ V) ((point D).app V).hom) := by
  have : Smooth D.space.hom := D.smooth
  refine chart_of_lift e (chartMap (B := B) D.space V) (hv.preimage (point D))
    ((point D).app V).hom ((point D).app_surjective V hv) ?_ (point_comm D V)
    (liftAffine e _ (chartSmooth (B := B) D.space hv))
  rw [← resKer]
  exact quotient_on_open (CommRingCat.ofHom B.residue.toRingHom)
    (point D) D.space.hom (point_ker D) ⟨V,hv⟩

lemma chart_cover :
    ∃ (m : ℕ) (V : ULift.{u} (Fin m) → D.space.left.Opens),
      (⨆ i, point D ⁻¹ᵁ V i) = ⊤ ∧
      ∀ i, IsAffineOpen (V i) ∧ IsAffineOpen (point D ⁻¹ᵁ V i) ∧
        letI := ((chartMap (B := B) D.space (V i)).comp e.π.toRingHom).toAlgebra
        Nonempty (Affine.Chart e X (point D ⁻¹ᵁ V i) ((point D).app (V i)).hom) := by
  obtain ⟨m,V,hV,ha⟩ := (ArtinLift.cover e D).1
  refine ⟨m,fun i => V i.down,top_unique ?_,fun i =>
    ⟨(ha _).1,(ha _).1.preimage _,chart e D _ (ha _).1⟩⟩
  intro x _
  obtain ⟨j,hj⟩ := TopologicalSpace.Opens.mem_iSup.mp
    (show point D x ∈ iSup V from hV.symm ▸ (show point D x ∈ (⊤ : D.space.left.Opens) from trivial))
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨j⟩,hj⟩

end GeoVolumeTwo.MOD07.Reduction

namespace GeoVolumeTwo.MOD07.Affine
open Cech Deformations ArtinLift
variable {k : Type u} [Field k] {A B : ArtinBase k} {e : SmallExtension A B}
  {X : SchemeOverRing k} {J : Type u} [LinearOrder J] {U : J → X.left.Opens}
  {T : Atlas e X U} (P : Choices T) {n : ℕ} (b : Module.Basis (Fin n) k (coeff e))

def corrected (x : C1 (Cech.tangent X n) U) : Choices T where
  pair a := adjusted P b x a
  compatible := by
    intro i j a V W h hi hj t
    exact translate_res b h (T.res (V := V) (W := W) h hi) (T.res (V := V) (W := W) h hj)
      (T.special (V := V) (W := W) h hj) _ _
      (P.compatible a (V := V) (W := W) h hi hj)
      ((Cech.tangent X n).res (le_inf hi hj) (x i j a)) t

def Consistent (Q : Choices T) : Prop :=
  ∀ {i j l : J} (a : PLift (i < j)) (c : PLift (j < l))
    (W : X.left.affineOpens) (hi : W.val ≤ U i) (hj : W.val ≤ U j) (hl : W.val ≤ U l),
    thenMap (Q.pair a W hi hj) (Q.pair c W hj hl) =
      Q.pair ⟨a.down.trans c.down⟩ W hi hl

variable [X.left.IsSeparated]

lemma strict_iff (x : C1 (Cech.tangent X n) U) :
    defect (composition P b) x = 0 ↔ Consistent (corrected P b x) :=
  ⟨fun h => fun a c W hi hj hl => strict_glues P b ⟨x,h⟩ a c W hi hj hl,
    fun h => strict_of_glues P b x h⟩

def strictData (Q : Choices T) (hq : Consistent Q) : Strict (composition P b) :=
  ⟨shift P b Q,strict_of_glues P b _ (by
    intro i j l a c W hi hj hl
    rw [adjusted_shift,adjusted_shift,adjusted_shift]
    exact hq a c W hi hj hl)⟩

lemma obstruction_vanishes (x : C1 (Cech.tangent X n) U) :
    obstruction (composition P b) x = 0 ↔ ∃ Q : Choices T, Consistent Q := by
  rw [correctable]
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨_,(strict_iff P b y).mp hy⟩
  · rintro ⟨Q,hq⟩
    exact ⟨_,(strictData P b Q hq).property⟩

def localAut (g : C0 (Cech.tangent X n) U) (i : J)
    (W : X.left.affineOpens) (hi : W.val ≤ U i) :
    Arrow (T.chart W i hi) (T.chart W i hi) :=
  expAut _ b ((Cech.tangent X n).res hi (g i))

def Intertwines (Q R : Choices T) (g : C0 (Cech.tangent X n) U) : Prop :=
  ∀ {i j : J} (a : PLift (i < j)) (W : X.left.affineOpens)
    (hi : W.val ≤ U i) (hj : W.val ≤ U j),
    thenMap (Q.pair a W hi hj) (localAut (T := T) b g j W hj) =
      thenMap (localAut (T := T) b g i W hi) (R.pair a W hi hj)

omit [LinearOrder J] [X.left.IsSeparated] in
lemma gauge_equation {W : X.left.affineOpens} {i j : J}
    {hi : W.val ≤ U i} {hj : W.val ≤ U j}
    (f : Arrow (T.chart W i hi) (T.chart W j hj)) (x y g h : Band X W.val n) :
    thenMap (translate b f x) (expAut _ b h) =
      thenMap (expAut _ b g) (translate b f y) ↔ x + h = g + y := by
  rw [central,add_comm g]
  change translate b (translate b f x) h = translate b (translate b f y) g ↔ _
  rw [translate_add,translate_add,(translate_inj b f).eq_iff]

lemma gauge_local (x y : Strict (composition P b)) (g : C0 (Cech.tangent X n) U)
    {i j : J} (a : PLift (i < j)) (W : X.left.affineOpens) (hi : W.val ≤ U i) (hj : W.val ≤ U j) :
    thenMap (adjusted P b x.val a W hi hj) (localAut (T := T) b g j W hj) =
      thenMap (localAut (T := T) b g i W hi) (adjusted P b y.val a W hi hj) ↔
    (Cech.tangent X n).res (le_inf hi hj)
      (x.val i j a + (Cech.tangent X n).res inf_le_right (g j)) =
    (Cech.tangent X n).res (le_inf hi hj)
      ((Cech.tangent X n).res inf_le_left (g i) + y.val i j a) := by
  simp only [map_add,Sections.trans]
  exact gauge_equation b (P.pair a W hi hj)
    ((Cech.tangent X n).res (le_inf hi hj) (x.val i j a))
    ((Cech.tangent X n).res (le_inf hi hj) (y.val i j a))
    ((Cech.tangent X n).res hi (g i)) ((Cech.tangent X n).res hj (g j))

lemma gauge_corrected (x y : Strict (composition P b)) (g : C0 (Cech.tangent X n) U) :
    Gauge x y g ↔ Intertwines b (corrected P b x.val) (corrected P b y.val) g := by
  constructor
  · intro h i j a W hi hj
    exact (gauge_local P b x y g a W hi hj).mpr
      (congrArg ((Cech.tangent X n).res (le_inf hi hj)) (h i j a))
  · intro h i j a
    let W : X.left.affineOpens := ⟨_,(T.affine i).inf (T.affine j)⟩
    exact (gauge_local P b x y g a W inf_le_left inf_le_right).mp
      (h a W inf_le_left inf_le_right)

lemma gauge_data (Q R : Choices T) (hq : Consistent Q) (hr : Consistent R)
    (g : C0 (Cech.tangent X n) U) :
    Gauge (strictData P b Q hq) (strictData P b R hr) g ↔ Intertwines b Q R g := by
  rw [gauge_corrected]
  simp only [Intertwines,corrected,strictData,adjusted_shift]

variable [Smooth X.hom] [IsProper X.hom] [Fintype J]

theorem derived_obstruction (hc : iSup U = ⊤) (P : Choices T) :
    ∃ (α : H2 (Cech.tangent X n) U ≃+ tangentH X (Tangent.tangentModule X) e 2)
      (o : tangentH X (Tangent.tangentModule X) e 2),
      (∀ (Q : Choices T) x, α (obstruction (composition Q b) x) = o) ∧
      (o = 0 ↔ ∃ Q : Choices T, Consistent Q) := by
  obtain ⟨h⟩ := Compare.cohomology2 X U n
  obtain ⟨β⟩ := Compare.positive X U hc T.affine b 2
  let α := h.trans β
  refine ⟨α,α (obstruction (composition P b) 0),fun Q x =>
    congrArg α (independent_pairs Q b P x 0),?_⟩
  rw [map_eq_zero_iff _ α.injective,obstruction_vanishes]

abbrev Gluing (T : Atlas e X U) := {Q : Choices T // Consistent Q}

omit [Smooth X.hom] [IsProper X.hom] [Fintype J] in
lemma shift_corrected (x : C1 (Cech.tangent X n) U) :
    shift P b (corrected P b x) = x := by
  funext i j a
  let W : X.left.affineOpens := ⟨_,(T.affine i).inf (T.affine j)⟩
  exact (coordinates (P.pair a W inf_le_left inf_le_right) b).symm_apply_apply (x i j a)

def toStrict (Q : Gluing T) : Strict (composition P b) :=
  strictData P b Q.val Q.property

def toGluing (x : Strict (composition P b)) : Gluing T :=
  ⟨corrected P b x.val,(strict_iff P b x.val).mp x.property⟩

omit [Smooth X.hom] [IsProper X.hom] [Fintype J] in
lemma toStrict_toGluing (x : Strict (composition P b)) :
    toStrict P b (toGluing P b x) = x := Subtype.ext (shift_corrected P b x.val)

theorem derived_classes (hc : iSup U = ⊤) (P : Choices T) :
    ∃ d : Gluing T → Gluing T → tangentH X (Tangent.tangentModule X) e 1,
      (∀ Q, Function.Surjective (d Q)) ∧
      (∀ Q R, d Q R = 0 ↔ ∃ g, Intertwines b Q.val R.val g) ∧
      (∀ Q R S, d Q S = d Q R + d R S) := by
  obtain ⟨h⟩ := Compare.cohomology1 X U n
  obtain ⟨β⟩ := Compare.positive X U hc T.affine b 1
  let α := h.trans β
  refine ⟨fun Q R => α (relativeClass (toStrict P b Q) (toStrict P b R)),?_,?_,?_⟩
  · intro Q y
    obtain ⟨z,rfl⟩ := α.surjective y
    obtain ⟨x,rfl⟩ := relative_surjective (toStrict P b Q) z
    exact ⟨toGluing P b x,congrArg (fun t => α (relativeClass (toStrict P b Q) t))
      (toStrict_toGluing P b x)⟩
  · intro Q R
    dsimp only
    rw [map_eq_zero_iff _ α.injective,← relative_self (toStrict P b Q),eq_comm,same_class]
    exact exists_congr fun g => gauge_data P b Q.val R.val Q.property R.property g
  · intro Q R S
    exact (congrArg α (relative_add (toStrict P b Q) (toStrict P b R)
      (toStrict P b S))).trans (map_add α _ _)

omit [IsProper X.hom] [Fintype J] [Smooth X.hom] in
theorem derived_symmetries (hc : iSup U = ⊤) (Q : Gluing T) :
    ∃ a : {g // Intertwines b Q.val Q.val g} ≃ tangentH X (Tangent.tangentModule X) e 0,
      ∀ g h l, l.val = g.val + h.val → a l = a g + a h := by
  obtain ⟨α⟩ := degreeZeroComparison U hc _ (Tangent.represents X) b
  let t := strictData Q.val b Q.val Q.property
  have h (g) : Intertwines b Q.val Q.val g ↔ g ∈ Compatible X U n :=
    (gauge_data Q.val b Q.val Q.val Q.property Q.property g).symm.trans
      (Cech.automorphisms t g)
  let a : {g // Intertwines b Q.val Q.val g} ≃ Compatible X U n := Equiv.subtypeEquivRight h
  refine ⟨a.trans α.symm.toEquiv,?_⟩
  intro g h l hl
  exact (congrArg α.symm (show a l = a g + a h from Subtype.ext hl)).trans
    (map_add α.symm _ _)

end GeoVolumeTwo.MOD07.Affine
namespace GeoVolumeTwo.MOD07.Reduction
open Scheme.IdealSheafData Deformations ArtinLift Topology
open private GeoVolumeTwo.NilAffine.surj from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.NilAffine
set_option backward.isDefEq.respectTransparency false
variable {k : Type u} [Field k] {A B : ArtinBase k} {X : SchemeOverRing k}
  [Smooth X.hom] [IsProper X.hom] (e : SmallExtension A B) (D : Deformation X B)

lemma thick_affine (W : X.left.affineOpens) : IsAffineOpen (thickOpen D W.val) :=
  affineThick (point D) _ _ (point_ker D) (pointNil B) _
    (by rw [thick_preimage]; exact W.property)

abbrev oldAlgebra (W : X.left.affineOpens) : Algebra A.ring (oldRing D W) :=
  ((chartMap (B := B) D.space (thickOpen D W.val)).comp e.π.toRingHom).toAlgebra

lemma exists_chart (W : X.left.affineOpens) :
    letI := oldAlgebra e D W
    Nonempty (Affine.Chart e X W.val (oldReduction D W)) := by
  suffices ∀ (V : D.space.left.Opens) (U : X.left.Opens) (h : point D ⁻¹ᵁ V = U),
      IsAffineOpen V →
      letI := ((chartMap (B := B) D.space V).comp e.π.toRingHom).toAlgebra
      Nonempty (Affine.Chart e X U ((point D).appLE V U h.ge).hom) from
    this _ _ (thick_preimage D W.val) (thick_affine D W)
  rintro V _ rfl h
  rw [Scheme.Hom.appLE_eq_app]
  exact chart e D V h

instance inclusion_closed : IsClosedImmersion (inclusion e) :=
  IsClosedImmersion.spec_of_surjective _ e.onto

variable {e D}
def reductionMap (L : Lift e D) : D.space.left ⟶ L.family.space.left :=
  L.reduction.inv.left ≫ projection L.family.space (inclusion e)

lemma reduction_cartesian (L : Lift e D) :
    IsPullback (reductionMap L) D.space.hom L.family.space.hom (inclusion e) := by
  have h : L.reduction.inv.left ≫ pullback.snd L.family.space.hom (inclusion e) = D.space.hom :=
    Over.w L.reduction.inv
  have w : reductionMap L ≫ L.family.space.hom = D.space.hom ≫ inclusion e := by
    unfold reductionMap projection
    rw [Category.assoc,pullback.condition,← Category.assoc,h]
  exact IsPullback.of_iso_pullback ⟨w⟩ (asIso L.reduction.inv.left) rfl h

lemma inclusion_nil (e : SmallExtension A B) : IsNilpotent (inclusion e).ker := by
  obtain ⟨n,hn⟩ := kerNil e
  refine ⟨n,Scheme.IdealSheafData.ext_of_isAffine ?_⟩
  change ((inclusion e).ker.ideal ⟨⊤,isAffineOpen_top _⟩) ^ n = ⊥
  unfold Deformations.inclusion
  rw [spec_ker,← Ideal.map_pow]
  exact (congrArg (Ideal.map (Scheme.ΓSpecIso (.of A.ring)).inv.hom) hn).trans Ideal.map_bot

lemma old_props (W : X.left.affineOpens) :
    Function.Surjective (oldReduction D W) ∧
    RingHom.ker (oldReduction D W) =
      (IsLocalRing.maximalIdeal B.ring).map (chartMap (B := B) D.space (thickOpen D W.val)) ∧
    ∀ r, oldReduction D W (chartMap (B := B) D.space (thickOpen D W.val) r) =
      scalars X W.val (B.residue r) := by
  suffices ∀ (V : D.space.left.Opens) (U : X.left.Opens) (h : point D ⁻¹ᵁ V = U),
      IsAffineOpen V →
      let p := ((point D).appLE V U h.ge).hom
      Function.Surjective p ∧ RingHom.ker p =
        (IsLocalRing.maximalIdeal B.ring).map (chartMap (B := B) D.space V) ∧
      ∀ r, p (chartMap (B := B) D.space V r) = scalars X U (B.residue r) from
    this _ _ (thick_preimage D W.val) (thick_affine D W)
  rintro V _ rfl h
  rw [Scheme.Hom.appLE_eq_app,← resKer]
  exact ⟨(point D).app_surjective V h,quotient_on_open (CommRingCat.ofHom B.residue.toRingHom)
    (point D) D.space.hom (point_ker D) ⟨V,h⟩,point_comm D V⟩

end GeoVolumeTwo.MOD07.Reduction
namespace GeoVolumeTwo.MOD07.Reduction
open private GeoVolumeTwo.NilAffine.surj from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.NilAffine
open Scheme.IdealSheafData Deformations ArtinLift Topology
set_option backward.isDefEq.respectTransparency false
variable {k : Type u} [Field k] {A B : ArtinBase k} {X : SchemeOverRing k}
  [Smooth X.hom] [IsProper X.hom] {e : SmallExtension A B} {D : Deformation X B}

namespace Piece
variable {U : X.left.Opens} (P : Piece e D U) {V W : X.left.affineOpens}

lemma aff (h : W.val ≤ U) : IsAffineOpen (P.region W) :=
  affineThick P.i _ _ P.ker (inclusion_nil e) _
    (by rw [P.pre]; exact (thick_affine D W).preimage_of_isOpenImmersion P.j (P.leRange h))

lemma reduce_app (h : W.val ≤ U) :
    P.reduce h ≫ P.j.app (thickOpen D W.val) = P.i.appLE _ _ (P.pre W).ge := by
  have := P.j.isIso_app _ (P.leRange h)
  unfold reduce
  rw [Category.assoc,IsIso.inv_hom_id,Category.comp_id]

lemma restrict_reduce (a : W.val ≤ V.val) (h : V.val ≤ U) :
    P.Y.left.presheaf.map (homOfLE (P.mono a)).op ≫ P.reduce (a.trans h) =
      P.reduce h ≫ D.space.left.presheaf.map (homOfLE ((thickOpen D).monotone a)).op := by
  have := P.j.isIso_app _ (P.leRange (a.trans h))
  apply (cancel_mono (P.j.app (thickOpen D W.val))).mp
  rw [Category.assoc,P.reduce_app,Category.assoc,P.j.naturality,
    ← Category.assoc,P.reduce_app,Scheme.Hom.map_appLE,Scheme.Hom.appLE_map]

lemma spec_chart (Y : SchemeOverRing A.ring) {T : Y.left.Opens} (ht : IsAffineOpen T) :
    Spec.map (CommRingCat.ofHom (chartMap (B := A) Y T)) = ht.fromSpec ≫ Y.hom := by
  change Spec.map ((Scheme.ΓSpecIso _).inv ≫ Y.hom.appTop ≫
    Y.left.presheaf.map (homOfLE (show T ≤ ⊤ from le_top)).op) = _
  rw [Spec.map_comp,Spec.map_comp,← ht.fromSpec_toSpecΓ,Category.assoc,Category.assoc,
    ← Scheme.toSpecΓ_naturality_assoc,← Scheme.isoSpec_Spec_inv]
  change ht.fromSpec ≫ Y.hom ≫ (Spec _).isoSpec.hom ≫ _ = _
  simp only [Iso.hom_inv_id,Category.comp_id]

lemma spec_kernel {R S : CommRingCat.{u}} (a : CommRingCat.of A.ring ⟶ R) (q : R ⟶ S)
    (h : RingHom.ker q.hom = (kernel e).map a.hom) :
    (Spec.map q).ker = (inclusion e).ker.comap (Spec.map a) := by
  apply Scheme.IdealSheafData.ext_of_isAffine
  unfold Deformations.inclusion
  rw [spec_ker,comap_top,spec_ker,h,Ideal.map_map,Ideal.map_map]
  change Ideal.map (a ≫ (Scheme.ΓSpecIso R).inv).hom _ =
    Ideal.map ((Scheme.ΓSpecIso _).inv ≫ (Spec.map a).appTop).hom _
  rw [Scheme.ΓSpecIso_inv_naturality]
  rfl

/-- A marked cartesian chart always furnishes a piece, including the
topological identification and the scheme-theoretic kernel formula. -/
def ofPullback (Y : SchemeOverRing A.ring) (sm : Smooth Y.hom)
    {Z : Scheme.{u}} (j : Z ⟶ D.space.left) [IsOpenImmersion j]
    (hr : j.opensRange = thickOpen D U) (i : Z ⟶ Y.left)
    (h : IsPullback i (j ≫ D.space.hom) Y.hom (inclusion e)) : Piece e D U where
  Y := Y
  smooth := sm
  Z := Z
  j := j
  range := hr
  i := i
  closed := MorphismProperty.of_isPullback (P := @IsClosedImmersion) h.flip (inclusion_closed e)
  w := h.w.trans (Category.assoc _ _ _)
  ker := by
    rw [← h.isoPullback_hom_fst,Scheme.Hom.ker_comp_of_isIso]
    exact ker_fst_of_isClosedImmersion _ _
  homeo := MOD07Descent.reductionHomeomorph e _ _ _ h

lemma cartesian (P : Piece e D U) :
    IsPullback P.i (P.j ≫ D.space.hom) P.Y.hom (inclusion e) :=
  isPullback_of_isClosedImmersion _ _ _ _ (P.w.trans (Category.assoc _ _ _).symm) P.ker.symm

def ofChart (W : X.left.affineOpens)
    (C : @Affine.Chart k _ A B e X W.val (oldRing D W) _ (oldAlgebra e D W) (oldReduction D W)) :
    Piece e D W.val := by
  letI := oldAlgebra e D W
  let a := CommRingCat.ofHom (algebraMap A.ring C.R)
  let q := CommRingCat.ofHom C.red.toRingHom
  have := IsClosedImmersion.spec_of_surjective q C.onto
  refine ofPullback (Over.mk (Spec.map a)) ?_ (thick_affine D W).fromSpec
    (thick_affine D W).opensRange_fromSpec (Spec.map q) ?_
  · exact (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
      (RingHom.smooth_algebraMap.mpr C.smooth)
  · apply isPullback_of_isClosedImmersion
    · change Spec.map q ≫ Spec.map a = _
      rw [← spec_chart (A := B),Deformations.inclusion,← Spec.map_comp,← Spec.map_comp]
      exact congrArg Spec.map (ConcreteCategory.hom_ext _ _ C.red.commutes)
    · exact (spec_kernel a q C.ker).symm

lemma reduce_props (h : W.val ≤ U) :
    Function.Surjective (P.reduce h).hom ∧ RingHom.ker (P.reduce h).hom =
      (kernel e).map (chartMap (B := A) P.Y (P.region W)) := by
  have := P.j.isIso_app _ (P.leRange h)
  have aux : ∀ (T : P.Z.Opens) (z : P.i ⁻¹ᵁ P.region W = T),
      Function.Surjective (P.i.appLE _ _ z.ge).hom ∧
      RingHom.ker (P.i.appLE _ _ z.ge).hom =
        (kernel e).map (chartMap (B := A) P.Y (P.region W)) := by
    rintro _ rfl
    rw [Scheme.Hom.appLE_eq_app]
    exact ⟨P.i.app_surjective _ (P.aff h), quotient_on_open (CommRingCat.ofHom e.π.toRingHom)
      P.i P.Y.hom P.ker ⟨_,P.aff h⟩⟩
  unfold reduce
  rw [CommRingCat.hom_comp,RingHom.ker_comp_of_injective _
    (ConcreteCategory.bijective_of_isIso (inv (P.j.app (thickOpen D W.val)))).1]
  exact ⟨(ConcreteCategory.bijective_of_isIso (inv (P.j.app (thickOpen D W.val)))).2.comp (aux _ (P.pre W)).1,
    (aux _ (P.pre W)).2⟩

lemma reduce_comm (h : W.val ≤ U) :
    (P.reduce h).hom.comp (chartMap (B := A) P.Y (P.region W)) =
      (chartMap (B := B) D.space (thickOpen D W.val)).comp e.π.toRingHom := by
  have := P.j.isIso_app _ (P.leRange h)
  have hv := (thick_affine D W).preimage_of_isOpenImmersion P.j (P.leRange h)
  have hj := IsAffineOpen.SpecMap_appLE_fromSpec P.j (thick_affine D W) hv le_rfl
  rw [Scheme.Hom.appLE_eq_app] at hj
  suffices CommRingCat.ofHom (chartMap (B := A) P.Y (P.region W)) ≫ P.reduce h =
      CommRingCat.ofHom e.π.toRingHom ≫ CommRingCat.ofHom
        (chartMap (B := B) D.space (thickOpen D W.val)) from congrArg CommRingCat.Hom.hom this
  apply (cancel_mono (P.j.app (thickOpen D W.val))).mp
  apply Spec.map_injective
  rw [Category.assoc,P.reduce_app,Spec.map_comp,spec_chart P.Y (P.aff h),
    IsAffineOpen.SpecMap_appLE_fromSpec_assoc P.i (P.aff h) hv,P.w,Spec.map_comp,Spec.map_comp,
    spec_chart D.space (thick_affine D W),Category.assoc,← Category.assoc (Spec.map (P.j.app _)),hj]
  simp only [Category.assoc,Deformations.inclusion]

attribute [local instance] sectionAlgebra
def coord (hw : W.val ≤ U) :
    @Affine.Chart k _ A B e X W.val (oldRing D W) _ (oldAlgebra e D W) (oldReduction D W) := by
  letI := oldAlgebra e D W
  let R := Γ(P.Y.left,P.region W)
  let a := chartMap (B := A) P.Y (P.region W)
  letI := a.toAlgebra
  letI := (a.comp (algebraMap k A.ring)).toAlgebra
  letI : IsScalarTower k A.ring R := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let q := (P.reduce hw).hom
  let p := oldReduction D W
  have h := P.reduce_comm hw
  let red : R →ₐ[A.ring] oldRing D W :=
    { q with commutes' := fun r => DFunLike.congr_fun h r }
  let sp : R →ₐ[k] Γ(X.left,W.val) :=
    { p.comp q with
      commutes' := by
        intro r
        change p ((q.comp a) (algebraMap k A.ring r)) = _
        erw [h]
        change oldReduction D W (chartMap (B := B) D.space _ (e.π (algebraMap k A.ring r))) = _
        rw [(old_props (D := D) W).2.2,e.π.commutes,B.residue.commutes,Algebra.algebraMap_self_apply]
        rfl }
  exact { R := R
          smooth := chartSmooth (B := A) P.Y (P.aff hw)
          red := red
          onto := (P.reduce_props hw).1
          ker := (P.reduce_props hw).2
          special := sp
          fibre := ⟨(old_props (D := D) W).1.comp (P.reduce_props hw).1,
            special_ker e a _ q p (P.reduce_props hw).1 h (P.reduce_props hw).2 (old_props (D := D) W).2.1⟩
          agree := fun _ => rfl
          affine := W.property }

def restriction (a : W.val ≤ V.val) (h : V.val ≤ U) :
    letI := oldAlgebra e D W
    letI := oldAlgebra e D V
    (P.coord h).R →ₐ[A.ring] (P.coord (a.trans h)).R :=
  { (P.Y.left.presheaf.map (homOfLE (P.mono a)).op).hom with
    commutes' := by
      intro r
      change ((Scheme.ΓSpecIso (.of A.ring)).inv ≫ P.Y.hom.appTop ≫
        P.Y.left.presheaf.map (P.region V).leTop.op ≫
        P.Y.left.presheaf.map (homOfLE (P.mono a)).op).hom r = _
      rw [← Functor.map_comp]
      rfl }

lemma special (a : W.val ≤ V.val) (h : V.val ≤ U) :
    letI := oldAlgebra e D W
    letI := oldAlgebra e D V
    ∀ x : (P.coord h).R,
    (P.coord (a.trans h)).special (P.restriction a h x) =
      restrictSection X a ((P.coord h).special x) := by
  intro x
  let p (Z : X.left.affineOpens) :=
    (point D).appLE _ _ (thick_preimage D Z.val).ge
  have he : P.Y.left.presheaf.map (homOfLE (P.mono a)).op ≫ P.reduce (a.trans h) ≫ p W =
      P.reduce h ≫ p V ≫ X.left.presheaf.map (homOfLE a).op := by
    unfold p
    rw [← Category.assoc,P.restrict_reduce a h,Category.assoc,Scheme.Hom.appLE_map,
      Scheme.Hom.map_appLE]
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom he) x

lemma openSpec {Y : Scheme.{u}} {T S : Y.Opens} (t : IsAffineOpen T) (s : IsAffineOpen S)
    (a : S ≤ T) : IsOpenImmersion (Spec.map (Y.presheaf.map (homOfLE a).op)) := by
  have : IsOpenImmersion (Spec.map (Y.presheaf.map (homOfLE a).op) ≫ t.fromSpec) := by
    rw [t.map_fromSpec s]
    infer_instance
  exact IsOpenImmersion.of_comp _ t.fromSpec

lemma surjSpec (h : W.val ≤ U) : Function.Surjective (Spec.map (P.reduce h)) := by
  have := IsClosedImmersion.spec_of_surjective (P.reduce h) (P.reduce_props h).1
  apply GeoVolumeTwo.NilAffine.surj
  rw [spec_kernel (e := e) (CommRingCat.ofHom (chartMap (B := A) P.Y (P.region W)))
    _ (P.reduce_props h).2]
  exact nilPull _ _ (inclusion_nil e)

lemma factor {R S T O : CommRingCat.{u}} (r : R ⟶ S) (f : R ⟶ T) (p : S ⟶ O) (q : T ⟶ O)
    [IsOpenImmersion (Spec.map r)] (hq : Function.Surjective (Spec.map q))
    (he : r ≫ p = f ≫ q) : ∃ g : S ⟶ T, r ≫ g = f ∧ g ≫ q = p := by
  have ht : Spec.map p ≫ Spec.map r = Spec.map q ≫ Spec.map f := by
    rw [← Spec.map_comp,← Spec.map_comp,he]
  have hr : Set.range (Spec.map f) ⊆ Set.range (Spec.map r) := by
    rintro _ ⟨x,rfl⟩
    obtain ⟨y,rfl⟩ := hq x
    exact ⟨Spec.map p y,congrArg (fun z : Spec O ⟶ Spec R => z y) ht⟩
  let g := IsOpenImmersion.lift (Spec.map r) (Spec.map f) hr
  have hg : g ≫ Spec.map r = Spec.map f := IsOpenImmersion.lift_fac _ _ _
  refine ⟨Spec.preimage g,Spec.map_injective ?_,Spec.map_injective ?_⟩
  · rw [Spec.map_comp,Spec.map_preimage,hg]
  · apply (cancel_mono (Spec.map r)).mp
    rw [Spec.map_comp,Spec.map_preimage,Category.assoc,hg,ht]

variable {U' : X.left.Opens} (Q : Piece e D U')
abbrev Map (h : V.val ≤ U) (l : V.val ≤ U') :=
  letI := oldAlgebra e D V
  Affine.Arrow (P.coord h) (Q.coord l)

def ringMap {h : V.val ≤ U} {l : V.val ≤ U'} (f : P.Map Q h l) :
    Γ(P.Y.left,P.region V) ⟶ Γ(Q.Y.left,Q.region V) :=
  letI := oldAlgebra e D V
  CommRingCat.ofHom f.val.toAlgHom.toRingHom

lemma open_res (a : W.val ≤ V.val) (h : V.val ≤ U) :
    IsOpenImmersion (Spec.map (P.res a)) :=
  openSpec (P.aff h) (P.aff (a.trans h)) _

lemma extend {h : V.val ≤ U} {l : V.val ≤ U'} (f : P.Map Q h l) (a : W.val ≤ V.val) :
    ∃ g : Γ(P.Y.left,P.region W) ⟶ Γ(Q.Y.left,Q.region W),
    P.res a ≫ g = P.ringMap Q f ≫ Q.res a ∧
    g ≫ Q.reduce (a.trans l) = P.reduce (a.trans h) := by
  let := oldAlgebra e D V
  have := P.open_res a h
  have hf : P.ringMap Q f ≫ Q.reduce l = P.reduce h :=
    ConcreteCategory.hom_ext _ _ f.property
  apply factor _ _ _ _ (Q.surjSpec (a.trans l))
  unfold res
  rw [Category.assoc,P.restrict_reduce a h,Q.restrict_reduce a l,← Category.assoc,hf]

lemma cancel_res (a : W.val ≤ V.val) (h : V.val ≤ U) {S : CommRingCat.{u}}
    {f g : Γ(P.Y.left,P.region W) ⟶ S} (he : P.res a ≫ f = P.res a ≫ g) : f = g := by
  have := P.open_res a h
  apply Spec.map_injective
  apply (cancel_mono (Spec.map (P.res a))).mp
  rw [← Spec.map_comp,← Spec.map_comp,he]

lemma res_res {T : X.left.affineOpens} (a : W.val ≤ V.val) (b : T.val ≤ W.val) :
    P.res a ≫ P.res b = P.res (b.trans a) := by
  unfold res
  rw [← Functor.map_comp]
  rfl

lemma exists_restriction {h : V.val ≤ U} {l : V.val ≤ U'} (f : P.Map Q h l)
    (a : W.val ≤ V.val) :
    ∃ g : P.Map Q (a.trans h) (a.trans l),
      P.res a ≫ P.ringMap Q g = P.ringMap Q f ≫ Q.res a := by
  let := oldAlgebra e D V
  let := oldAlgebra e D W
  obtain ⟨g,hg,gr⟩ := P.extend Q f a
  let t : Q.Map P l h := Affine.reverseMap f
  obtain ⟨s,hs,_⟩ := Q.extend P t a
  have gs : g ≫ s = 𝟙 _ := by
    apply P.cancel_res a h
    rw [← Category.assoc,hg,Category.assoc,hs,← Category.assoc,Category.comp_id]
    have : P.ringMap Q f ≫ Q.ringMap P t = 𝟙 _ :=
      ConcreteCategory.hom_ext _ _ f.val.symm_apply_apply
    rw [this,Category.id_comp]
  have sg : s ≫ g = 𝟙 _ := by
    apply Q.cancel_res a l
    rw [← Category.assoc,hs,Category.assoc,hg,← Category.assoc,Category.comp_id]
    have : Q.ringMap P t ≫ P.ringMap Q f = 𝟙 _ :=
      ConcreteCategory.hom_ext _ _ f.val.apply_symm_apply
    rw [this,Category.id_comp]
  let u : (P.coord (a.trans h)).R →ₐ[A.ring] (Q.coord (a.trans l)).R :=
    { g.hom with
      commutes' := by
        intro r
        have hx := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hg)
          (algebraMap A.ring (P.coord h).R r)
        change g.hom (P.restriction a h (algebraMap A.ring (P.coord h).R r)) =
          Q.restriction a l (f.val (algebraMap A.ring (P.coord h).R r)) at hx
        rw [AlgHom.commutes,AlgEquiv.commutes,AlgHom.commutes] at hx
        exact hx }
  let v := AlgEquiv.ofBijective u (Function.bijective_iff_has_inverse.mpr
    ⟨s.hom,fun x => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom gs) x,
      fun x => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom sg) x⟩)
  exact ⟨⟨v,fun x => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom gr) x⟩,hg⟩

variable {P Q}
def cut {h : V.val ≤ U} {l : V.val ≤ U'} (f : P.Map Q h l) (a : W.val ≤ V.val) :
    P.Map Q (a.trans h) (a.trans l) := (P.exists_restriction Q f a).choose

lemma cut_comm {h : V.val ≤ U} {l : V.val ≤ U'} (f : P.Map Q h l) (a : W.val ≤ V.val) :
    P.res a ≫ P.ringMap Q (cut f a) = P.ringMap Q f ≫ Q.res a :=
  (P.exists_restriction Q f a).choose_spec

lemma cut_nat {h : V.val ≤ U} {l : V.val ≤ U'} (f : P.Map Q h l)
    {T : X.left.affineOpens} (a : W.val ≤ V.val) (b : T.val ≤ W.val) :
    P.res b ≫ P.ringMap Q (cut f (b.trans a)) = P.ringMap Q (cut f a) ≫ Q.res b := by
  apply P.cancel_res a h
  rw [← Category.assoc,P.res_res,cut_comm,← Category.assoc,cut_comm,Category.assoc,Q.res_res]

lemma chooseMap (P : Piece e D U) (Q : Piece e D U') (h : V.val ≤ U) (l : V.val ≤ U') :
    Nonempty (P.Map Q h l) :=
  letI := oldAlgebra e D V
  Affine.comparison _ _

def globalPiece (L : Lift e D) : Piece e D ⊤ :=
  ofPullback L.family.space L.family.smooth (𝟙 D.space.left)
    (by simp [Scheme.Hom.opensRange]) (reductionMap L)
    (by rw [Category.id_comp]; exact reduction_cartesian L)

lemma exists_piece (e : SmallExtension A B) (D : Deformation X B)
    (hu : IsAffineOpen U) : Nonempty (Piece e D U) := by
  obtain ⟨C⟩ := exists_chart e D ⟨U,hu⟩
  exact ⟨ofChart (D := D) ⟨U,hu⟩ C⟩

variable {J : Type u} {O : J → X.left.Opens}
  (ha : ∀ i, IsAffineOpen (O i)) (F : ∀ i, Piece e D (O i))

def atlas : Affine.Atlas e X O where
  affine := ha
  S := fun W => ↥(oldRing D W)
  ring := fun _ => inferInstance
  alg := oldAlgebra e D
  ρ := oldReduction D
  chart := fun _ i h => (F i).coord h
  res := fun {V W} a {i} h => (F i).restriction a h
  special := fun {V W} a {i} h => (F i).special a h
  epi := by
    intro V W a i hi j hj p q h
    let := oldAlgebra e D W
    have eq := (F i).cancel_res a hi (f := (F i).ringMap (F j) p) (g := (F i).ringMap (F j) q)
      (ConcreteCategory.hom_ext _ _ h)
    exact Subtype.ext (AlgEquiv.ext fun x =>
      DFunLike.congr_fun (congrArg CommRingCat.Hom.hom eq) x)

variable [LinearOrder J] [X.left.IsSeparated]
def pairs : Affine.Choices (atlas ha F) :=
  let M (i j : J) : X.left.affineOpens := ⟨_,(ha i).inf (ha j)⟩
  let f (i j : J) := Classical.choice
    ((F i).chooseMap (F j) (V := M i j) inf_le_left inf_le_right)
  { pair := fun {i j} _ W hi hj => cut (f i j) (W := W) (le_inf hi hj)
    compatible := by
      intro i j _ V W a hi hj x
      exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
        (cut_nat (f i j) (W := V) (le_inf hi hj) a).symm) x }

open Affine
omit [LinearOrder J] [X.left.IsSeparated] in
lemma separated (X : SchemeOverRing k) [IsProper X.hom] : X.left.IsSeparated := by
  rw [Scheme.isSeparated_iff,← terminal.comp_from X.hom]
  infer_instance

variable {F} {O' : J → X.left.Opens} {G : ∀ i, Piece e D (O' i)}
structure Frame (F : ∀ i, Piece e D (O i)) (G : ∀ i, Piece e D (O' i)) where
  le : ∀ i, O i ≤ O' i
  atOpen : ∀ i (W : X.left.affineOpens) (h : W.val ≤ O i),
    (F i).Map (G i) h (h.trans (le i))
  nat : ∀ i {V W : X.left.affineOpens} (a : W.val ≤ V.val) (h : V.val ≤ O i),
    (F i).res a ≫ (F i).ringMap (G i) (atOpen i W (a.trans h)) =
      (F i).ringMap (G i) (atOpen i V h) ≫ (G i).res a

def frame (F : ∀ i, Piece e D (O i)) (G : ∀ i, Piece e D (O' i))
    (le : ∀ i, O i ≤ O' i) : Frame F G :=
  let f (i : J) := Classical.choice ((F i).chooseMap (G i) (V := ⟨_,ha i⟩) le_rfl (le i))
  { le := le
    atOpen := fun i W h => cut (f i) (W := W) h
    nat := fun i {V _W} a h => cut_nat (f i) (W := V) h a }

namespace Frame
variable (t : Frame F G)
omit [LinearOrder J] [X.left.IsSeparated] in
lemma forward (i : J) (a : W.val ≤ V.val) (h : V.val ≤ O i) :
    letI := oldAlgebra e D V
    letI := oldAlgebra e D W
    ∀ x, (G i).restriction a (h.trans (t.le i)) ((t.atOpen i V h).val x) =
      (t.atOpen i W (a.trans h)).val ((F i).restriction a h x) :=
  fun x => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (t.nat i a h).symm) x

omit [LinearOrder J] [X.left.IsSeparated] in
lemma back (i : J) (a : W.val ≤ V.val) (h : V.val ≤ O i) :
    letI := oldAlgebra e D V
    letI := oldAlgebra e D W
    ∀ x, (F i).restriction a h ((t.atOpen i V h).val.symm x) =
      (t.atOpen i W (a.trans h)).val.symm ((G i).restriction a (h.trans (t.le i)) x) := by
  let := oldAlgebra e D V
  let := oldAlgebra e D W
  intro x
  apply (t.atOpen i W (a.trans h)).val.injective
  rw [← t.forward,AlgEquiv.apply_symm_apply,AlgEquiv.apply_symm_apply]

variable {ha} {ha' : ∀ i, IsAffineOpen (O' i)}
def pull (t : Frame F G) (ha : ∀ i, IsAffineOpen (O i))
    (R : Choices (atlas ha' G)) : Choices (atlas ha F) where
  pair := fun {i j} a W hi hj =>
    letI := oldAlgebra e D W
    thenMap (t.atOpen i W hi) (thenMap
      (R.pair a W (hi.trans (t.le i)) (hj.trans (t.le j))) (reverseMap (t.atOpen j W hj)))
  compatible := by
    intro i j a V W b hi hj x
    let := oldAlgebra e D V
    let := oldAlgebra e D W
    have he := R.compatible a (V := V) (W := W) b (hi.trans (t.le i)) (hj.trans (t.le j))
      ((t.atOpen i V hi).val x)
    exact (t.back j b hj _).trans (congrArg (t.atOpen j W (b.trans hj)).val.symm
      (he.trans (congrArg (R.pair a W _ _).val (t.forward i b hi x))))

def fromLift (ha : ∀ i, IsAffineOpen (O i)) (F : ∀ i, Piece e D (O i))
    (L : Lift e D) : Frame F (fun _ => globalPiece L) :=
  frame ha F _ (fun _ => le_top)

def liftPairs (ha : ∀ i, IsAffineOpen (O i)) (F : ∀ i, Piece e D (O i))
    (L : Lift e D) : Choices (atlas ha F) :=
  let t := fromLift ha F L
  { pair := fun {i j} _ W hi hj =>
      letI := oldAlgebra e D W
      thenMap (t.atOpen i W hi) (reverseMap (t.atOpen j W hj))
    compatible := by
      intro i j _ V W b hi hj x
      let := oldAlgebra e D V
      let := oldAlgebra e D W
      exact (t.back j b hj _).trans (congrArg (t.atOpen j W (b.trans hj)).val.symm
        (t.forward i b hi x)) }

omit [X.left.IsSeparated] in
lemma lift_consistent (L : Lift e D) : Consistent (liftPairs ha F L) := by
  intro i j l a c W hi hj hl
  let := oldAlgebra e D W
  let t := fromLift ha F L
  apply arrow_ext
  intro x
  exact congrArg (t.atOpen l W hl).val.symm
    ((t.atOpen j W hj).val.apply_symm_apply ((t.atOpen i W hi).val x))

end Frame

variable {n : ℕ} (b : Module.Basis (Fin n) k (coeff e))
omit [Smooth X.hom] [IsProper X.hom] [X.left.IsSeparated] in
lemma triangle_conjugate {S : Type u} [CommRing S] [Algebra A.ring S] {ρ : S →+* Γ(X.left,U)}
    {C C' E E' H H' : Chart e X U ρ}
    (p : Affine.Arrow C C') (q : Affine.Arrow E E') (r : Affine.Arrow H H')
    (f : Affine.Arrow C' E') (g : Affine.Arrow E' H') (h : Affine.Arrow C' H') :
    triangle b (thenMap p (thenMap f (reverseMap q)))
      (thenMap q (thenMap g (reverseMap r))) (thenMap p (thenMap h (reverseMap r))) =
      triangle b f g h := by
  apply translate_inj b (thenMap p (thenMap h (reverseMap r)))
  rw [triangle_eq]
  have he := central b (reverseMap r) (triangle b f g h)
  change _ = thenMap p (thenMap h (thenMap (reverseMap r) (expAut H b (triangle b f g h))))
  rw [← he]
  change _ = thenMap p (thenMap (translate b h (triangle b f g h)) (reverseMap r))
  rw [triangle_eq]
  apply arrow_ext
  intro x
  exact congrArg (fun y => r.val.symm (g.val y)) (q.val.apply_symm_apply (f.val (p.val x)))

open Cech
variable {ha} {G' : ∀ i, Piece e D (O i)}

lemma cycle_pull (t : Frame F G') (R : Choices (atlas ha G')) :
    cycle (t.pull ha R) b = cycle R b := by
  apply Subtype.ext
  funext i j l a c
  let W : X.left.affineOpens := ⟨_,((ha i).inf (ha j)).inf (ha l)⟩
  let := oldAlgebra e D W
  have hi : W.val ≤ O i := inf_le_left.trans inf_le_left
  have hj : W.val ≤ O j := inf_le_left.trans inf_le_right
  have hl : W.val ≤ O l := inf_le_right
  exact triangle_conjugate b (t.atOpen i W hi) (t.atOpen j W hj) (t.atOpen l W hl)
    (R.pair a W hi hj) (R.pair c W hj hl) (R.pair ⟨a.down.trans c.down⟩ W hi hl)

lemma independent_charts (P : Choices (atlas ha F)) (R : Choices (atlas ha G'))
    (x y : C1 (Cech.tangent X n) O) :
    obstruction (composition P b) x = obstruction (composition R b) y := by
  let t := frame ha F G' (fun _ => le_rfl)
  rw [independent_pairs P b (t.pull ha R) x y]
  unfold composition
  rw [cycle_pull]

open GeoVolumeTwo.MOD07
variable [Fintype J]
theorem obstruction_on_cover (ha : ∀ i, IsAffineOpen (O i)) (hc : iSup O = ⊤)
    (D : Deformation X B) :
    ∃ (α : H2 (Cech.tangent X n) O ≃+ tangentH X (Tangent.tangentModule X) e 2)
      (o : tangentH X (Tangent.tangentModule X) e 2),
      (∀ (F : ∀ i, Piece e D (O i)) (R : Choices (atlas ha F)) x,
        α (obstruction (composition R b) x) = o) ∧
      (o = 0 ↔ ∃ (F : ∀ i, Piece e D (O i)), Nonempty (Gluing (atlas ha F))) ∧
      (Nonempty (Lift e D) → o = 0) := by
  let F := fun i => Classical.choice (exists_piece e D (ha i))
  obtain ⟨α,o,ho,hz⟩ := derived_obstruction b hc (pairs ha F)
  have h (G : ∀ i, Piece e D (O i)) (R : Choices (atlas ha G)) x :
      α (obstruction (composition R b) x) = o :=
    (congrArg α (independent_charts b R (pairs ha F) x 0)).trans (ho _ _)
  refine ⟨α,o,h,⟨fun z => ?_,?_⟩,?_⟩
  · obtain ⟨Q,hq⟩ := hz.mp z
    exact ⟨F,⟨Q,hq⟩⟩
  · rintro ⟨G,⟨Q,hq⟩⟩
    rw [← h G Q 0,map_eq_zero_iff _ α.injective,obstruction_vanishes]
    exact ⟨Q,hq⟩
  · rintro ⟨L⟩
    exact hz.mpr ⟨Frame.liftPairs ha F L,Frame.lift_consistent L⟩

end Piece
end GeoVolumeTwo.MOD07.Reduction

namespace GeoVolumeTwo.MOD07.Affine
open Cech Deformations ArtinLift
variable {k : Type u} [Field k] {A B : ArtinBase k} {e : SmallExtension A B}
  {X : SchemeOverRing k} {J : Type u} [LinearOrder J] {U : J → X.left.Opens}
  {T : Atlas e X U} (P : Choices T)

namespace Choices

/-- Extend the ordered overlap maps using the identity and inverses. -/
def move (i j : J) (V : X.left.affineOpens) (hi : V.val ≤ U i) (hj : V.val ≤ U j) :
    Arrow (T.chart V i hi) (T.chart V j hj) :=
  if a : i < j then P.pair ⟨a⟩ V hi hj
  else if c : j < i then reverseMap (P.pair ⟨c⟩ V hj hi)
  else by
    obtain rfl := le_antisymm (le_of_not_gt c) (le_of_not_gt a)
    exact refl _

lemma move_lt {i j : J} (a : PLift (i < j)) (V : X.left.affineOpens)
    (hi : V.val ≤ U i) (hj : V.val ≤ U j) :
    P.move i j V hi hj = P.pair a V hi hj := by
  unfold move
  rw [dite_eq_left a.down]

lemma move_gt {i j : J} (a : PLift (j < i)) (V : X.left.affineOpens)
    (hi : V.val ≤ U i) (hj : V.val ≤ U j) :
    P.move i j V hi hj = reverseMap (P.pair a V hj hi) := by
  unfold move
  rw [dite_eq_right (not_lt_of_ge a.down.le),dite_eq_left a.down]

lemma move_self (i : J) (V : X.left.affineOpens) (hi : V.val ≤ U i) :
    P.move i i V hi hi = refl _ := by
  unfold move
  rw [dite_eq_right (lt_irrefl i),dite_eq_right (lt_irrefl i)]

lemma move_reverse (i j : J) (V : X.left.affineOpens) (hi : V.val ≤ U i) (hj : V.val ≤ U j) :
    reverseMap (P.move i j V hi hj) = P.move j i V hj hi := by
  rcases lt_trichotomy i j with a|rfl|a
  · rw [P.move_lt ⟨a⟩,P.move_gt ⟨a⟩]
  · rw [P.move_self]
    rfl
  · rw [P.move_gt ⟨a⟩,P.move_lt ⟨a⟩]
    rfl

lemma move_res (i j : J) {V W : X.left.affineOpens} (a : W.val ≤ V.val)
    (hi : V.val ≤ U i) (hj : V.val ≤ U j) (x : (T.chart V i hi).R) :
    T.res (V := V) (W := W) a hj ((P.move i j V hi hj).val x) =
      (P.move i j W (a.trans hi) (a.trans hj)).val (T.res (V := V) (W := W) a hi x) := by
  rcases lt_trichotomy i j with c|rfl|c
  · rw [P.move_lt ⟨c⟩,P.move_lt ⟨c⟩]
    exact P.compatible ⟨c⟩ (V := V) (W := W) a hi hj x
  · rw [P.move_self,P.move_self]
    rfl
  · rw [P.move_gt ⟨c⟩,P.move_gt ⟨c⟩]
    apply (P.pair ⟨c⟩ W (a.trans hj) (a.trans hi)).val.injective
    simp only [reverseMap,AlgEquiv.apply_symm_apply]
    rw [← P.compatible ⟨c⟩ (V := V) (W := W) a hj hi,AlgEquiv.apply_symm_apply]

private lemma move_sorted (hp : Consistent P) {i j l : J} (a : i ≤ j) (c : j ≤ l)
    (V : X.left.affineOpens) (hi : V.val ≤ U i) (hj : V.val ≤ U j) (hl : V.val ≤ U l) :
    thenMap (P.move i j V hi hj) (P.move j l V hj hl) = P.move i l V hi hl := by
  rcases a.eq_or_lt with rfl|a
  · rw [P.move_self]
    exact arrow_ext fun _ => rfl
  rcases c.eq_or_lt with rfl|c
  · rw [P.move_self]
    exact arrow_ext fun _ => rfl
  rw [P.move_lt ⟨a⟩,P.move_lt ⟨c⟩,P.move_lt ⟨a.trans c⟩]
  exact hp ⟨a⟩ ⟨c⟩ V hi hj hl

private lemma move_swap_first {i j l : J} {V : X.left.affineOpens}
    {hi : V.val ≤ U i} {hj : V.val ≤ U j} {hl : V.val ≤ U l}
    (h : thenMap (P.move i j V hi hj) (P.move j l V hj hl) = P.move i l V hi hl) :
    thenMap (P.move j i V hj hi) (P.move i l V hi hl) = P.move j l V hj hl := by
  rw [← P.move_reverse i j,← h]
  apply arrow_ext
  intro x
  exact congrArg (P.move j l V hj hl).val ((P.move i j V hi hj).val.apply_symm_apply x)

private lemma move_swap_last {i j l : J} {V : X.left.affineOpens}
    {hi : V.val ≤ U i} {hj : V.val ≤ U j} {hl : V.val ≤ U l}
    (h : thenMap (P.move i j V hi hj) (P.move j l V hj hl) = P.move i l V hi hl) :
    thenMap (P.move i l V hi hl) (P.move l j V hl hj) = P.move i j V hi hj := by
  rw [← P.move_reverse j l,← h]
  exact arrow_ext fun x => (P.move j l V hj hl).val.symm_apply_apply ((P.move i j V hi hj).val x)

private lemma move_least (hp : Consistent P) {i j l : J} (a : i ≤ j) (c : i ≤ l)
    (V : X.left.affineOpens) (hi : V.val ≤ U i) (hj : V.val ≤ U j) (hl : V.val ≤ U l) :
    thenMap (P.move i j V hi hj) (P.move j l V hj hl) = P.move i l V hi hl := by
  rcases le_total j l with d|d
  · exact P.move_sorted hp a d V hi hj hl
  · exact P.move_swap_last (P.move_sorted hp c d V hi hl hj)

lemma move_trans (hp : Consistent P) (i j l : J) (V : X.left.affineOpens)
    (hi : V.val ≤ U i) (hj : V.val ≤ U j) (hl : V.val ≤ U l) :
    thenMap (P.move i j V hi hj) (P.move j l V hj hl) = P.move i l V hi hl := by
  rcases le_total i j with a|a
  · rcases le_total i l with c|c
    · exact P.move_least hp a c V hi hj hl
    · exact P.move_swap_last (P.move_swap_first (P.move_sorted hp c a V hl hi hj))
  · rcases le_total j l with c|c
    · exact P.move_swap_first (P.move_least hp a c V hj hi hl)
    · exact P.move_swap_last (P.move_swap_first (P.move_least hp (c.trans a) c V hl hi hj))

end Choices

lemma Intertwines.move {n : ℕ} {b : Module.Basis (Fin n) k (coeff e)} {Q R : Choices T}
    {g : C0 (Cech.tangent X n) U} (h : Intertwines b Q R g)
    (i j : J) (V : X.left.affineOpens) (hi : V.val ≤ U i) (hj : V.val ≤ U j) :
    thenMap (Q.move i j V hi hj) (localAut (T := T) b g j V hj) =
      thenMap (localAut (T := T) b g i V hi) (R.move i j V hi hj) := by
  rcases lt_trichotomy i j with a|rfl|a
  · rw [Q.move_lt ⟨a⟩,R.move_lt ⟨a⟩]
    exact h ⟨a⟩ V hi hj
  · rw [Q.move_self,R.move_self]
    exact arrow_ext fun _ => rfl
  · rw [Q.move_gt ⟨a⟩,R.move_gt ⟨a⟩]
    apply arrow_ext
    intro x
    have he := congrArg (fun f : Arrow (T.chart V j hj) (T.chart V i hi) =>
      f.val ((Q.pair ⟨a⟩ V hj hi).val.symm x)) (h ⟨a⟩ V hj hi)
    apply (R.pair ⟨a⟩ V hj hi).val.injective
    simp only [thenMap,reverseMap,AlgEquiv.trans_apply,AlgEquiv.apply_symm_apply] at he ⊢
    exact he.symm

end GeoVolumeTwo.MOD07.Affine

namespace GeoVolumeTwo.MOD07.Affine
open Cech Deformations ArtinLift
variable {k : Type u} [Field k] {A B : ArtinBase k} {e : SmallExtension A B}
  {X : SchemeOverRing k} {J : Type u} {U : J → X.left.Opens}
  (T : Atlas e X U) {n : ℕ} (b : Module.Basis (Fin n) k (coeff e))

lemma localAut_res (g : C0 (Cech.tangent X n) U) (i : J) {V W : X.left.affineOpens}
    (a : W.val ≤ V.val) (hi : V.val ≤ U i) x :
    T.res (V := V) (W := W) a hi ((localAut (T := T) b g i V hi).val x) =
      (localAut (T := T) b g i W (a.trans hi)).val (T.res (V := V) (W := W) a hi x) :=
  exp_res b a (T.res (V := V) (W := W) a hi) (T.special (V := V) (W := W) a hi)
    ((Cech.tangent X n).res hi (g i)) x

lemma localAut_add (g h : C0 (Cech.tangent X n) U) (i : J)
    (W : X.left.affineOpens) (hi : W.val ≤ U i) :
    localAut (T := T) b (g + h) i W hi =
      thenMap (localAut (T := T) b g i W hi) (localAut (T := T) b h i W hi) := by
  unfold localAut
  rw [Pi.add_apply,map_add]
  exact exp_add b _ _

lemma localAut_inj {g h : C0 (Cech.tangent X n) U}
    (he : ∀ i W hi, localAut (T := T) b g i W hi = localAut (T := T) b h i W hi) :
    g = h := by
  funext i
  let V : X.left.affineOpens := ⟨_,T.affine i⟩
  exact (logAut (T.chart V i le_rfl) b).symm.injective (he i V le_rfl)

/-- A compatible family is determined by its value on the largest
affine in each chart. Its logarithm there gives the required cochain. -/
lemma localAut_surj (f : ∀ i (W : X.left.affineOpens) (hi : W.val ≤ U i),
    Arrow (T.chart W i hi) (T.chart W i hi))
    (hf : ∀ i {V W : X.left.affineOpens} (a : W.val ≤ V.val) (hi : V.val ≤ U i) x,
      T.res (V := V) (W := W) a hi ((f i V hi).val x) =
        (f i W (a.trans hi)).val (T.res (V := V) (W := W) a hi x)) :
    ∃ g, ∀ i W hi, localAut (T := T) b g i W hi = f i W hi := by
  let V (i : J) : X.left.affineOpens := ⟨_,T.affine i⟩
  let g : C0 (Cech.tangent X n) U := fun i =>
    logAut (T.chart (V i) i le_rfl) b (f i (V i) le_rfl)
  have hg (i : J) : localAut (T := T) b g i (V i) le_rfl = f i (V i) le_rfl :=
    (logAut (T.chart (V i) i le_rfl) b).symm_apply_apply _
  refine ⟨g,?_⟩
  intro i W hi
  apply T.epi (V := V i) (W := W) (i := i) (j := i) hi le_rfl hi
  intro x
  have H := localAut_res T b g i (V := V i) (W := W) hi le_rfl x
  rw [hg] at H
  exact H.symm.trans (hf i (V := V i) (W := W) hi le_rfl x)

end GeoVolumeTwo.MOD07.Affine

namespace GeoVolumeTwo.MOD07.Affine
open Deformations ArtinLift
variable {k : Type u} [Field k] {A B : ArtinBase k} {e : SmallExtension A B}
  {X : SchemeOverRing k} {U : X.left.Opens}
  {S : Type u} [CommRing S] [Algebra A.ring S] {ρ : S →+* Γ(X.left,U)}
  {C D E : Chart e X U ρ}

def specArrow (f : Arrow C D) : Spec (.of D.R) ⟶ Spec (.of C.R) :=
  Spec.map (CommRingCat.ofHom f.val.toAlgHom.toRingHom)

lemma specArrow_inj (C D : Chart e X U ρ) :
    Function.Injective (specArrow (C := C) (D := D)) := by
  intro f g h
  exact arrow_ext fun x =>
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective h)) x

lemma specArrow_comp (f : Arrow C D) (g : Arrow D E) :
    specArrow (thenMap f g) = specArrow g ≫ specArrow f :=
  Spec.map_comp (CommRingCat.ofHom f.val.toAlgHom.toRingHom)
    (CommRingCat.ofHom g.val.toAlgHom.toRingHom)

lemma specArrow_refl (C : Chart e X U ρ) : specArrow (refl C) = 𝟙 _ :=
  Spec.map_id (.of C.R)

instance specArrow_iso (f : Arrow C D) : IsIso (specArrow f) := by
  refine ⟨specArrow (reverseMap f),?_,?_⟩
  · rw [← specArrow_comp, show thenMap (reverseMap f) f = refl D from
      arrow_ext f.val.apply_symm_apply, specArrow_refl]
  · rw [← specArrow_comp, show thenMap f (reverseMap f) = refl C from
      arrow_ext f.val.symm_apply_apply, specArrow_refl]

lemma specArrow_over (f : Arrow C D) :
    specArrow f ≫ Spec.map (CommRingCat.ofHom (algebraMap A.ring C.R)) =
      Spec.map (CommRingCat.ofHom (algebraMap A.ring D.R)) := by
  unfold specArrow
  rw [← Spec.map_comp]
  exact congrArg Spec.map (ConcreteCategory.hom_ext _ _ f.val.commutes)

lemma specArrow_mark (f : Arrow C D) :
    Spec.map (CommRingCat.ofHom D.red.toRingHom) ≫ specArrow f =
      Spec.map (CommRingCat.ofHom C.red.toRingHom) := by
  unfold specArrow
  rw [← Spec.map_comp]
  exact congrArg Spec.map (ConcreteCategory.hom_ext _ _ f.property)

lemma specArrow_surj (C D : Chart e X U ρ)
    (f : Spec (.of D.R) ⟶ Spec (.of C.R)) [IsIso f]
    (ho : f ≫ Spec.map (CommRingCat.ofHom (algebraMap A.ring C.R)) =
      Spec.map (CommRingCat.ofHom (algebraMap A.ring D.R)))
    (hm : Spec.map (CommRingCat.ofHom D.red.toRingHom) ≫ f =
      Spec.map (CommRingCat.ofHom C.red.toRingHom)) :
    ∃ g : Arrow C D, specArrow g = f := by
  have he : CommRingCat.ofHom (algebraMap A.ring C.R) ≫ Spec.preimage f =
      CommRingCat.ofHom (algebraMap A.ring D.R) := by
    apply Spec.map_injective
    rw [Spec.map_comp,Spec.map_preimage,ho]
  have hr : Spec.preimage f ≫ CommRingCat.ofHom D.red.toRingHom =
      CommRingCat.ofHom C.red.toRingHom := by
    apply Spec.map_injective
    rw [Spec.map_comp,Spec.map_preimage,hm]
  let a : C.R →ₐ[A.ring] D.R :=
    { (Spec.preimage f).hom with
      commutes' := fun r => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom he) r }
  have fg : Spec.preimage f ≫ Spec.preimage (inv f) = 𝟙 _ := by
    apply Spec.map_injective
    rw [Spec.map_comp,Spec.map_preimage,Spec.map_preimage,IsIso.inv_hom_id,Spec.map_id]
  have gf : Spec.preimage (inv f) ≫ Spec.preimage f = 𝟙 _ := by
    apply Spec.map_injective
    rw [Spec.map_comp,Spec.map_preimage,Spec.map_preimage,IsIso.hom_inv_id,Spec.map_id]
  let g := AlgEquiv.ofBijective a (Function.bijective_iff_has_inverse.mpr
    ⟨(Spec.preimage (inv f)).hom, fun x => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom fg) x,
      fun x => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom gf) x⟩)
  exact ⟨⟨g,fun x => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hr) x⟩,
    Spec.map_preimage f⟩

end GeoVolumeTwo.MOD07.Affine

namespace GeoVolumeTwo.MOD07.Reduction.Piece
open Deformations ArtinLift
set_option backward.isDefEq.respectTransparency false
variable {k : Type u} [Field k] {A B : ArtinBase k} {X : SchemeOverRing k}
  [Smooth X.hom] [IsProper X.hom] {e : SmallExtension A B} {D : Deformation X B}
  {U : X.left.Opens}

/-- The extended ideal of the small extension cuts out exactly the given
old affine open. -/
lemma reduce_cartesian (P : Piece e D U) {W : X.left.affineOpens} (h : W.val ≤ U) :
    IsPullback (Spec.map (P.reduce h)) ((thick_affine D W).fromSpec ≫ D.space.hom)
      (Spec.map (CommRingCat.ofHom (chartMap (B := A) P.Y (P.region W)))) (inclusion e) := by
  have := IsClosedImmersion.spec_of_surjective (P.reduce h) (P.reduce_props h).1
  apply isPullback_of_isClosedImmersion
  · rw [← spec_chart (A := B) D.space (thick_affine D W), Deformations.inclusion,
      ← Spec.map_comp, ← Spec.map_comp]
    exact congrArg Spec.map (ConcreteCategory.hom_ext _ _ (DFunLike.congr_fun (P.reduce_comm h)))
  · exact (spec_kernel _ _ (P.reduce_props h).2).symm

lemma global_marked (L : Lift e D) (W : X.left.affineOpens) :
    Spec.map ((globalPiece L).reduce (W := W) le_top) ≫
      ((globalPiece L).aff (W := W) le_top).fromSpec =
    (thick_affine D W).fromSpec ≫ reductionMap L := by
  have h : (globalPiece L).reduce (W := W) le_top ≫ 𝟙 _ =
      (reductionMap L).appLE _ (thickOpen D W.val) ((globalPiece L).pre W).ge :=
    (globalPiece L).reduce_app (W := W) le_top
  rw [Category.comp_id] at h
  rw [h]
  exact IsAffineOpen.SpecMap_appLE_fromSpec (reductionMap L) ((globalPiece L).aff le_top)
    (thick_affine D W) _

end GeoVolumeTwo.MOD07.Reduction.Piece

namespace GeoVolumeTwo.MOD07.Reduction.Piece
open Deformations ArtinLift Affine MOD07Descent Cech
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {k : Type u} [Field k] {A B : ArtinBase k} {X : SchemeOverRing k}
  [Smooth X.hom] [IsProper X.hom] {e : SmallExtension A B} {D : Deformation X B}
  {J : Type u} {O : J → X.left.Opens}

/-- Every affine open contained in a member of the given cover, tagged
by the member. The order forgets the tag, so equal opens with different
tags give arrows in both directions. -/
structure Patch (O : J → X.left.Opens) where
  i : J
  W : X.left.affineOpens
  h : W.val ≤ O i

instance : Preorder (Patch O) := Preorder.lift (fun p => p.W.val)

omit [Smooth X.hom] [IsProper X.hom] in
lemma Patch.le {p q : Patch O} (f : p ⟶ q) : p.W.val ≤ q.W.val := leOfHom f

variable (D)

def oldMap {p q : Patch O} (f : p ⟶ q) : oldRing D q.W ⟶ oldRing D p.W :=
  D.space.left.presheaf.map (homOfLE ((thickOpen D).monotone (Patch.le f))).op

lemma oldMap_fac {p q : Patch O} (f : p ⟶ q) :
    Spec.map (oldMap D f) ≫ (thick_affine D q.W).fromSpec = (thick_affine D p.W).fromSpec :=
  (thick_affine D q.W).map_fromSpec (thick_affine D p.W) _

def oldDiagram (O : J → X.left.Opens) : Patch O ⥤ Scheme.{u} where
  obj p := Spec (oldRing D p.W)
  map f := Spec.map (oldMap D f)
  map_id p := by
    apply (cancel_mono (thick_affine D p.W).fromSpec).mp
    rw [oldMap_fac, Category.id_comp]
  map_comp {p q s} f g := by
    apply (cancel_mono (thick_affine D s.W).fromSpec).mp
    rw [oldMap_fac, Category.assoc, oldMap_fac, oldMap_fac]

lemma old_mem (W : X.left.affineOpens) (x : D.space.left) :
    x ∈ thickOpen D W.val ↔ ∃ y, (thick_affine D W).fromSpec y = x := by
  change x ∈ thickOpen D W.val ↔ x ∈ (thick_affine D W).fromSpec.opensRange
  rw [IsAffineOpen.opensRange_fromSpec]

variable [X.left.IsSeparated]
def cover (ha : ∀ i, IsAffineOpen (O i)) (hc : iSup O = ⊤) :
    CoverDiagram D (Patch O) where
  Z := oldDiagram D O
  j := { app := fun p => (thick_affine D p.W).fromSpec
         naturality := fun _ _ f => (oldMap_fac D f).trans (Category.comp_id _).symm }
  immersions p := inferInstanceAs (IsOpenImmersion (thick_affine D p.W).fromSpec)
  covers x := by
    have hx : x ∈ ⨆ i, thickOpen D (O i) := by
      rw [← OrderIso.map_iSup, hc, OrderIso.map_top]
      trivial
    obtain ⟨i,hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    exact ⟨⟨i,⟨_,ha i⟩,le_rfl⟩, (old_mem D ⟨_,ha i⟩ x).mp hi⟩
  refine := by
    intro p q x y h
    let W : X.left.affineOpens := ⟨_,p.W.property.inf q.W.property⟩
    let r : Patch O := ⟨p.i,W,inf_le_left.trans p.h⟩
    let f : r ⟶ p := homOfLE (show W.val ≤ p.W.val from inf_le_left)
    let g : r ⟶ q := homOfLE (show W.val ≤ q.W.val from inf_le_right)
    change (thick_affine D p.W).fromSpec x = (thick_affine D q.W).fromSpec y at h
    have hx : (thick_affine D p.W).fromSpec x ∈ thickOpen D W.val := by
      change _ ∈ thickOpen D (p.W.val ⊓ q.W.val)
      rw [map_inf]
      exact ⟨(old_mem D p.W _).mpr ⟨x,rfl⟩,(old_mem D q.W _).mpr ⟨y,h.symm⟩⟩
    obtain ⟨z,hz⟩ := (old_mem D W _).mp hx
    refine ⟨r,f,g,z,(thick_affine D p.W).fromSpec.isOpenEmbedding.injective ?_,
      (thick_affine D q.W).fromSpec.isOpenEmbedding.injective ?_⟩
    · change (thick_affine D p.W).fromSpec (Spec.map (oldMap D f) z) = _
      rw [← Scheme.Hom.comp_apply,oldMap_fac]
      exact hz
    · change (thick_affine D q.W).fromSpec (Spec.map (oldMap D g) z) = _
      rw [← Scheme.Hom.comp_apply,oldMap_fac]
      exact hz.trans h

end GeoVolumeTwo.MOD07.Reduction.Piece

namespace GeoVolumeTwo.MOD07.Reduction.Piece
open Deformations ArtinLift Affine MOD07Descent Cech
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {k : Type u} [Field k] {A B : ArtinBase k} {X : SchemeOverRing k}
  [Smooth X.hom] [IsProper X.hom] {e : SmallExtension A B} {D : Deformation X B}
  {J : Type u} {O : J → X.left.Opens}
variable [LinearOrder J] {ha : ∀ i, IsAffineOpen (O i)} {F : ∀ i, Piece e D (O i)}
  (Q : Gluing (atlas ha F))

/-- The ring map for an inclusion first restricts within the target
chart, then transports to the source chart on the smaller open. -/
abbrev ringAt (F : ∀ i, Piece e D (O i)) (p : Patch O) :=
  Γ((F p.i).Y.left, (F p.i).region p.W)

def along {p q : Patch O} (f : p ⟶ q) : ringAt F q ⟶ ringAt F p :=
  (F q.i).res (Patch.le f) ≫ (F q.i).ringMap (F p.i)
    (Q.val.move q.i p.i p.W ((Patch.le f).trans q.h) p.h)

lemma along_id (p : Patch O) : along Q (𝟙 p) = 𝟙 _ := by
  unfold along
  rw [Choices.move_self]
  have h : (F p.i).res (V := p.W) (W := p.W) le_rfl = 𝟙 _ :=
    (F p.i).Y.left.presheaf.map_id _
  rw [h,Category.id_comp]
  rfl

lemma along_comp {p q s : Patch O} (f : p ⟶ q) (g : q ⟶ s) :
    along Q (f ≫ g) = along Q g ≫ along Q f := by
  let a := Patch.le f
  let c := Patch.le g
  let hi := c.trans s.h
  let t := Q.val.move s.i q.i q.W hi q.h
  let t' := Q.val.move s.i q.i p.W (a.trans hi) (a.trans q.h)
  have h : (F s.i).ringMap (F q.i) t ≫ (F q.i).res a =
      (F s.i).res a ≫ (F s.i).ringMap (F q.i) t' :=
    ConcreteCategory.hom_ext _ _ (Q.val.move_res s.i q.i (V := q.W) (W := p.W) a hi q.h)
  unfold along
  rw [Category.assoc,← Category.assoc ((F s.i).ringMap (F q.i) t),h,
    ← Category.assoc,← Category.assoc,(F s.i).res_res,Category.assoc,
    ← Q.val.move_trans Q.property s.i q.i p.i p.W (a.trans hi) (a.trans q.h) p.h]
  rfl

def schemeDiagram : Patch O ⥤ Scheme.{u} where
  obj p := Spec (ringAt F p)
  map f := Spec.map (along Q f)
  map_id p := by rw [along_id,Spec.map_id]
  map_comp f g := by rw [along_comp,Spec.map_comp]

lemma along_same (i : J) {V W : X.left.affineOpens} (a : W.val ≤ V.val) (h : V.val ≤ O i) :
    along Q (homOfLE (show (⟨i,W,a.trans h⟩ : Patch O) ≤ ⟨i,V,h⟩ from a)) = (F i).res a := by
  unfold along
  dsimp only
  rw [Choices.move_self]
  exact Category.comp_id _

lemma along_move (i j : J) (W : X.left.affineOpens) (hi : W.val ≤ O i) (hj : W.val ≤ O j) :
    along Q (homOfLE (show (⟨j,W,hj⟩ : Patch O) ≤ ⟨i,W,hi⟩ from (le_refl W.val))) =
      (F i).ringMap (F j) (Q.val.move i j W hi hj) := by
  unfold along
  dsimp only
  have h : (F i).res (V := W) (W := W) le_rfl = 𝟙 _ := (F i).Y.left.presheaf.map_id _
  rw [h,Category.id_comp]

def structureRing (F : ∀ i, Piece e D (O i)) (p : Patch O) : CommRingCat.of A.ring ⟶ ringAt F p :=
  CommRingCat.ofHom (chartMap (B := A) (F p.i).Y ((F p.i).region p.W))

lemma along_over {p q : Patch O} (f : p ⟶ q) :
    structureRing F q ≫ along Q f = structureRing F p := by
  let g := Q.val.move q.i p.i p.W ((Patch.le f).trans q.h) p.h
  apply ConcreteCategory.hom_ext
  intro r
  exact (congrArg g.val (((atlas ha F).res (V := q.W) (W := p.W) (Patch.le f) q.h).commutes r)).trans
    (g.val.commutes r)

lemma along_mark {p q : Patch O} (f : p ⟶ q) :
    along Q f ≫ (F p.i).reduce p.h = (F q.i).reduce q.h ≫ oldMap D f := by
  let g := Q.val.move q.i p.i p.W ((Patch.le f).trans q.h) p.h
  have h : (F q.i).ringMap (F p.i) g ≫ (F p.i).reduce p.h =
      (F q.i).reduce ((Patch.le f).trans q.h) := ConcreteCategory.hom_ext _ _ g.property
  unfold along
  rw [Category.assoc,h]
  exact (F q.i).restrict_reduce (Patch.le f) q.h

lemma open_along {p q : Patch O} (f : p ⟶ q) : IsOpenImmersion (Spec.map (along Q f)) := by
  unfold along
  rw [Spec.map_comp]
  have := (F q.i).open_res (Patch.le f) q.h
  let g := Q.val.move q.i p.i p.W ((Patch.le f).trans q.h) p.h
  change IsOpenImmersion (specArrow g ≫ Spec.map ((F q.i).res (Patch.le f)))
  infer_instance

variable [X.left.IsSeparated] (hc : iSup O = ⊤)

def diagram (hc : iSup O = ⊤) (Q : Gluing (atlas ha F)) :
    LocalDiagram e (cover D ha hc) where
  Y := schemeDiagram Q
  immersions f := open_along Q f
  a := { app := fun p => Spec.map (structureRing F p)
         naturality := by
           intro p q f
           change Spec.map (along Q f) ≫ Spec.map (structureRing F q) =
             Spec.map (structureRing F p) ≫ 𝟙 _
           rw [← Spec.map_comp, along_over, Category.comp_id] }
  smooth p := (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
    (RingHom.smooth_algebraMap.mpr ((atlas ha F).chart p.W p.i p.h).smooth)
  r := { app := fun p => Spec.map ((F p.i).reduce p.h)
         naturality := by
           intro p q f
           change Spec.map (oldMap D f) ≫ Spec.map ((F q.i).reduce q.h) =
             Spec.map ((F p.i).reduce p.h) ≫ Spec.map (along Q f)
           rw [← Spec.map_comp, ← Spec.map_comp, along_mark] }
  cartesian p := (F p.i).reduce_cartesian p.h

variable (ha F) (L : Lift e D)

def globalData : Gluing (atlas ha F) :=
  ⟨Frame.liftPairs ha F L, Frame.lift_consistent L⟩

def trivialization (p : Patch O) :=
  (Frame.fromLift ha F L).atOpen p.i p.W p.h

omit [X.left.IsSeparated] in
lemma global_move (i j : J) (W : X.left.affineOpens) (hi : W.val ≤ O i) (hj : W.val ≤ O j) :
    letI := oldAlgebra e D W
    (globalData ha F L).val.move i j W hi hj =
      thenMap (trivialization ha F L ⟨i,W,hi⟩) (reverseMap (trivialization ha F L ⟨j,W,hj⟩)) := by
  rcases lt_trichotomy i j with h|rfl|h
  · rw [Choices.move_lt _ ⟨h⟩]; rfl
  · rw [Choices.move_self]
    exact arrow_ext fun x => ((trivialization ha F L ⟨i,W,hi⟩).val.symm_apply_apply x).symm
  · rw [Choices.move_gt _ ⟨h⟩]; rfl

def trivialRing (p : Patch O) : Γ(L.family.space.left,(globalPiece L).region p.W) ⟶ ringAt F p :=
  letI := oldAlgebra e D p.W
  (globalPiece L).ringMap (F p.i) (reverseMap (trivialization ha F L p))

omit [X.left.IsSeparated] in
lemma trivial_nat {p q : Patch O} (f : p ⟶ q) :
    trivialRing ha F L q ≫ along (globalData ha F L) f =
      (globalPiece L).res (Patch.le f) ≫ trivialRing ha F L p := by
  unfold along
  rw [global_move]
  let w : Patch O := ⟨q.i,p.W,(Patch.le f).trans q.h⟩
  have h : trivialRing ha F L q ≫ (F q.i).res (Patch.le f) =
      (globalPiece L).res (Patch.le f) ≫ trivialRing ha F L w :=
    ConcreteCategory.hom_ext _ _ ((Frame.fromLift ha F L).back q.i (Patch.le f) q.h)
  rw [← Category.assoc,h, Category.assoc]
  apply congrArg ((globalPiece L).res (Patch.le f) ≫ ·)
  apply ConcreteCategory.hom_ext
  intro x
  exact congrArg (trivialization ha F L p).val.symm
    ((trivialization ha F L w).val.apply_symm_apply x)

def toGlobal (p : Patch O) : Spec (ringAt F p) ⟶ L.family.space.left :=
  Spec.map (trivialRing ha F L p) ≫ ((globalPiece L).aff (W := p.W) le_top).fromSpec

omit [LinearOrder J] [X.left.IsSeparated] in
lemma toGlobal_marked (p : Patch O) :
    Spec.map ((F p.i).reduce p.h) ≫ toGlobal ha F L p =
      (thick_affine D p.W).fromSpec ≫ reductionMap L := by
  let := oldAlgebra e D p.W
  unfold toGlobal
  rw [← Category.assoc, ← Spec.map_comp, ← global_marked]
  have h : trivialRing ha F L p ≫ (F p.i).reduce p.h = (globalPiece L).reduce (W := p.W) le_top :=
    ConcreteCategory.hom_ext _ _ (reverseMap (trivialization ha F L p)).property
  rw [h]

def realize (hc : iSup O = ⊤) (L : Lift e D) :
    Realization (diagram hc (globalData ha F L)) L where
  u := { app := toGlobal ha F L
         naturality := by
           intro p q f
           change Spec.map (along (globalData ha F L) f) ≫ toGlobal ha F L q =
             toGlobal ha F L p ≫ 𝟙 _
           unfold toGlobal
           rw [Category.comp_id,← Category.assoc,← Spec.map_comp,trivial_nat,Spec.map_comp,
             Category.assoc]
           exact congrArg (Spec.map (trivialRing ha F L p) ≫ ·)
             (((globalPiece L).aff (W := q.W) le_top).map_fromSpec
               ((globalPiece L).aff (W := p.W) le_top) _) }
  immersions p := by
    let := oldAlgebra e D p.W
    change IsOpenImmersion (specArrow (reverseMap (trivialization ha F L p)) ≫
      ((globalPiece L).aff (W := p.W) le_top).fromSpec)
    infer_instance
  covers x := by
    obtain ⟨y,hy⟩ := (globalPiece L).homeo.surjective x
    obtain ⟨p,z,hz⟩ := (cover D ha hc).covers y
    refine ⟨p,Spec.map ((F p.i).reduce p.h) z,?_⟩
    change toGlobal ha F L p (Spec.map ((F p.i).reduce p.h) z) = x
    rw [← Scheme.Hom.comp_apply,toGlobal_marked,Scheme.Hom.comp_apply]
    change (thick_affine D p.W).fromSpec z = y at hz
    rw [hz]
    exact hy
  over p := by
    let := oldAlgebra e D p.W
    change toGlobal ha F L p ≫ (globalPiece L).Y.hom = Spec.map (structureRing F p)
    unfold toGlobal
    rw [Category.assoc, ← spec_chart (A := A)]
    exact specArrow_over (reverseMap (trivialization ha F L p))
  marked p := toGlobal_marked ha F L p

end GeoVolumeTwo.MOD07.Reduction.Piece

namespace GeoVolumeTwo.MOD07.Reduction.Piece
open Deformations ArtinLift Affine MOD07Descent Cech
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {k : Type u} [Field k] {A B : ArtinBase k} {X : SchemeOverRing k}
  [Smooth X.hom] [IsProper X.hom] {e : SmallExtension A B} {D : Deformation X B}
  {J : Type u} {O : J → X.left.Opens}
variable [LinearOrder J] {ha : ∀ i, IsAffineOpen (O i)} {F : ∀ i, Piece e D (O i)}
  (Q : Gluing (atlas ha F))
  (R : Gluing (atlas ha F)) {n : ℕ} (b : Module.Basis (Fin n) k (coeff e))

abbrev Automorphisms (ha : ∀ i, IsAffineOpen (O i)) (F : ∀ i, Piece e D (O i)) :=
  ∀ i (W : X.left.affineOpens) (h : W.val ≤ O i),
    Affine.Arrow ((atlas ha F).chart W i h) ((atlas ha F).chart W i h)

def onRings (g : Automorphisms ha F) (p : Patch O) : ringAt F p ⟶ ringAt F p :=
  (F p.i).ringMap (F p.i) (g p.i p.W p.h)

def Commutes (Q R : Gluing (atlas ha F)) (g : Automorphisms ha F) : Prop :=
  ∀ {p q : Patch O} (f : p ⟶ q), along Q f ≫ onRings g p = onRings g q ≫ along R f

lemma commutes_of_intertwines {g : C0 (Cech.tangent X n) O} (h : Intertwines b Q.val R.val g) :
    Commutes Q R (localAut (T := atlas ha F) b g) := by
  intro p q f
  let a := Patch.le f
  let t := localAut (T := atlas ha F) b g
  let u := Q.val.move q.i p.i p.W (a.trans q.h) p.h
  let v := R.val.move q.i p.i p.W (a.trans q.h) p.h
  have hw := h.move q.i p.i p.W (a.trans q.h) p.h
  have hr := localAut_res (atlas ha F) b g q.i (V := q.W) (W := p.W) a q.h
  apply ConcreteCategory.hom_ext
  intro x
  let y := (atlas ha F).res (V := q.W) (W := p.W) a q.h x
  exact (congrArg (fun z => z.val y) hw).trans (congrArg v.val (hr x).symm)

lemma intertwines_of_commutes (t : Automorphisms ha F) (ht : Commutes Q R t) :
    ∃ g, Intertwines b Q.val R.val g ∧ localAut (T := atlas ha F) b g = t := by
  obtain ⟨g,hg⟩ := localAut_surj (atlas ha F) b t (by
    intro i V W a h x
    have he := ht (homOfLE (show (⟨i,W,a.trans h⟩ : Patch O) ≤ ⟨i,V,h⟩ from a))
    rw [along_same Q i a h,along_same R i a h] at he
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom he.symm) x)
  refine ⟨g,?_,funext fun i => funext fun W => funext (hg i W)⟩
  intro i j a W hi hj
  rw [hg,hg]
  have he := ht (homOfLE (show (⟨j,W,hj⟩ : Patch O) ≤ ⟨i,W,hi⟩ from le_refl W.val))
  rw [along_move,along_move,Q.val.move_lt a,R.val.move_lt a] at he
  exact arrow_ext fun x => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom he) x

variable [X.left.IsSeparated] (hc : iSup O = ⊤)

def gaugeIso (g : {g // Intertwines b Q.val R.val g}) :
    LocalIso (diagram hc Q) (diagram hc R) := by
  let t := localAut (T := atlas ha F) b g.val
  let φ : (diagram hc R).Y ≅ (diagram hc Q).Y :=
    NatIso.ofComponents (fun p => asIso (specArrow (t p.i p.W p.h))) (by
      intro p q f
      change Spec.map (along R f) ≫ Spec.map (onRings t q) =
        Spec.map (onRings t p) ≫ Spec.map (along Q f)
      rw [← Spec.map_comp,← Spec.map_comp,commutes_of_intertwines Q R b g.property])
  refine ⟨φ.symm,?_,?_⟩
  · intro p
    apply (cancel_epi (φ.hom.app p)).mp
    rw [← Category.assoc,Iso.symm_hom,Iso.hom_inv_id_app,Category.id_comp]
    exact (specArrow_over (t p.i p.W p.h)).symm
  · intro p
    apply (cancel_mono (φ.hom.app p)).mp
    rw [Category.assoc,Iso.symm_hom,Iso.inv_hom_id_app,Category.comp_id]
    exact (specArrow_mark (t p.i p.W p.h)).symm

lemma gaugeIso_inv (g : {g // Intertwines b Q.val R.val g}) (p : Patch O) :
    (gaugeIso Q R b hc g).val.inv.app p = specArrow (localAut (T := atlas ha F) b g.val p.i p.W p.h) :=
  rfl

lemma gaugeIso_injective : Function.Injective (gaugeIso Q R b hc) := by
  intro g h he
  apply Subtype.ext
  apply localAut_inj (atlas ha F) b
  intro i W hi
  apply specArrow_inj
  exact congrArg (fun z : LocalIso (diagram hc Q) (diagram hc R) =>
    z.val.inv.app ⟨i,W,hi⟩) he

lemma gaugeIso_surjective : Function.Surjective (gaugeIso Q R b hc) := by
  intro φ
  have exists_map (p : Patch O) : ∃ f : Affine.Arrow ((atlas ha F).chart p.W p.i p.h)
      ((atlas ha F).chart p.W p.i p.h), specArrow f = φ.val.inv.app p := by
    apply specArrow_surj
    · change φ.val.inv.app p ≫ (diagram hc Q).a.app p = (diagram hc R).a.app p
      rw [← φ.property.1, ← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]
    · change (diagram hc R).r.app p ≫ φ.val.inv.app p = (diagram hc Q).r.app p
      rw [← φ.property.2, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
  choose t ht using exists_map
  let u : Automorphisms ha F := fun i W h => t ⟨i,W,h⟩
  have hu : Commutes Q R u := by
    intro p q f
    apply Spec.map_injective
    rw [Spec.map_comp,Spec.map_comp]
    have eq (l : Patch O) : Spec.map (onRings u l) = φ.val.inv.app l := ht l
    rw [eq,eq]
    exact (φ.val.inv.naturality f).symm
  obtain ⟨g,hg,he⟩ := intertwines_of_commutes Q R b u hu
  refine ⟨⟨g,hg⟩,Subtype.ext ?_⟩
  apply Iso.symm_bijective.injective
  apply Iso.ext
  apply NatTrans.ext
  funext p
  rw [Iso.symm_hom, Iso.symm_hom, gaugeIso_inv]
  dsimp only
  rw [he]
  exact ht p

/-- On functions the inverse of a local isomorphism has the direction
of the Čech gauge. This makes composition correspond to addition. -/
def isoToGauge : LocalIso (diagram hc Q) (diagram hc R) ≃ {g // Intertwines b Q.val R.val g} :=
  (Equiv.ofBijective (gaugeIso Q R b hc)
    ⟨gaugeIso_injective Q R b hc,gaugeIso_surjective Q R b hc⟩).symm

lemma isoToGauge_spec (φ : LocalIso (diagram hc Q) (diagram hc R)) (p : Patch O) :
    specArrow (localAut (T := atlas ha F) b (isoToGauge Q R b hc φ).val p.i p.W p.h) =
      φ.val.inv.app p := by
  rw [← gaugeIso_inv]
  exact congrArg (fun z : LocalIso (diagram hc Q) (diagram hc R) => z.val.inv.app p)
    ((isoToGauge Q R b hc).symm_apply_apply φ)

lemma isoToGauge_comp (S : Gluing (atlas ha F))
    (φ : LocalIso (diagram hc Q) (diagram hc R))
    (ψ : LocalIso (diagram hc R) (diagram hc S))
    (χ : LocalIso (diagram hc Q) (diagram hc S))
    (h : χ.val = φ.val ≪≫ ψ.val) :
    (isoToGauge Q S b hc χ).val =
      (isoToGauge Q R b hc φ).val + (isoToGauge R S b hc ψ).val := by
  apply localAut_inj (atlas ha F) b
  intro i W hi
  let p : Patch O := ⟨i,W,hi⟩
  apply specArrow_inj
  rw [localAut_add, specArrow_comp]
  exact (isoToGauge_spec Q S b hc χ p).trans (by
    rw [h, Iso.trans_inv, NatTrans.comp_app, ← isoToGauge_spec R S b hc ψ p,
      ← isoToGauge_spec Q R b hc φ p])

end GeoVolumeTwo.MOD07.Reduction.Piece

namespace GeoVolumeTwo.MOD07.Reduction.Piece
open Deformations ArtinLift Affine MOD07Descent Cech
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {k : Type u} [Field k] {A B : ArtinBase k} {X : SchemeOverRing k}
  [Smooth X.hom] [IsProper X.hom] {e : SmallExtension A B} {D : Deformation X B}
  {J : Type u} {O : J → X.left.Opens}
variable [LinearOrder J] {ha : ∀ i, IsAffineOpen (O i)} {F : ∀ i, Piece e D (O i)}
  (Q : Gluing (atlas ha F))
  [X.left.IsSeparated] {n : ℕ} (b : Module.Basis (Fin n) k (coeff e))
  (hc : iSup O = ⊤) (P : Choices (atlas ha F))

include hc in
/-- Consistent data glue, and arrows between realizations are exactly
changes of trivialization. This is a presentation of the whole marked
groupoid, including the case in which it is empty. -/
theorem presents : Nonempty (Presentation (composition P b) (Lift e D)) := by
  let A₀ := globalData ha F
  let M := fun L => diagram hc (A₀ L)
  let u : ∀ L, Realization (M L) L := realize ha F hc
  obtain ⟨E,_,comp⟩ := MOD07Descent.arrows (e := e) (C := cover D ha hc)
  let t (L N : Lift e D) :=
    (E (M L) (M N) L N (u L) (u N)).trans (isoToGauge (A₀ L) (A₀ N) b hc)
  refine ⟨⟨fun L => toStrict P b (A₀ L), ?_,
    fun L N => (t L N).trans (Equiv.subtypeEquivRight fun g =>
      (gauge_data P b (A₀ L).val (A₀ N).val (A₀ L).property (A₀ N).property g).symm),
    ?_⟩⟩
  · intro x
    let B₀ := toGluing P b x
    obtain ⟨L,⟨v⟩⟩ := MOD07Descent.effective (diagram hc B₀)
    let g := isoToGauge B₀ (A₀ L) b hc (E _ _ L L v (u L) (𝟙 L))
    refine ⟨L,g.val,?_⟩
    have eq := (gauge_data P b B₀.val (A₀ L).val B₀.property (A₀ L).property g.val).mpr g.property
    change Gauge (toStrict P b (toGluing P b x)) (toStrict P b (A₀ L)) g.val at eq
    rw [toStrict_toGluing] at eq
    exact eq
  · intro L N R f g
    exact isoToGauge_comp (A₀ L) (A₀ N) b hc (A₀ R)
      (E _ _ _ _ (u L) (u N) f) (E _ _ _ _ (u N) (u R) g)
      (E _ _ _ _ (u L) (u R) (f ≫ g))
      (comp _ _ _ _ _ _ (u L) (u N) (u R) f g)

end GeoVolumeTwo.MOD07.Reduction.Piece

namespace GeoVolumeTwo.MOD07.Cech
variable {L : Type u} [SemilatticeInf L] {J I : Type u} [LinearOrder J] [LinearOrder I]
  (T : Sections L) (U : J → L) (s : I ↪o J)

/-- Forget all components outside the chosen ordered subfamily. -/
def restrictZ2 : Z2 T U →+ Z2 T (U ∘ s) where
  toFun z := ⟨fun i j l a c => z.val (s i) (s j) (s l)
    ⟨s.strictMono a.down⟩ ⟨s.strictMono c.down⟩,by
      apply AddMonoidHom.mem_ker.mpr
      funext i j l m a c d
      exact congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun
        (AddMonoidHom.mem_ker.mp z.property) (s i)) (s j)) (s l)) (s m))
          ⟨s.strictMono a.down⟩) ⟨s.strictMono c.down⟩) ⟨s.strictMono d.down⟩⟩
  map_zero' := rfl
  map_add' _ _ := rfl

def restrictH2 : H2 T U →+ H2 T (U ∘ s) :=
  QuotientAddGroup.map _ _ (restrictZ2 T U s) (by
    rintro _ ⟨x,rfl⟩
    exact ⟨fun i j a => x (s i) (s j) ⟨s.strictMono a.down⟩,rfl⟩)

lemma restrictH2_mk (z : Z2 T U) :
    restrictH2 T U s (QuotientAddGroup.mk z) = QuotientAddGroup.mk (restrictZ2 T U s z) := rfl

def unionCover (U : J → L) (V : I → L) (i : J ⊕ₗ I) : L := Sum.elim U V (ofLex i)

def inLeft (J I : Type u) [LinearOrder J] [LinearOrder I] : J ↪o J ⊕ₗ I :=
  OrderEmbedding.ofStrictMono (fun i => toLex (Sum.inl i)) (fun _ _ a => Sum.Lex.inl_lt_inl_iff.mpr a)

def inRight (J I : Type u) [LinearOrder J] [LinearOrder I] : I ↪o J ⊕ₗ I :=
  OrderEmbedding.ofStrictMono (fun i => toLex (Sum.inr i)) (fun _ _ a => Sum.Lex.inr_lt_inr_iff.mpr a)

lemma restrictH2_trans {K : Type u} [LinearOrder K] (t : K ↪o I) (z : H2 T U) :
    restrictH2 T (U ∘ s) t (restrictH2 T U s z) = restrictH2 T U (t.trans s) z := by
  obtain ⟨a,rfl⟩ := QuotientAddGroup.mk_surjective z
  rfl

lemma restrictH2_refl (z : H2 T U) :
    restrictH2 T U (OrderIso.refl J).toOrderEmbedding z = z := by
  obtain ⟨a,rfl⟩ := QuotientAddGroup.mk_surjective z
  rfl

lemma union_cover {M : Type u} [CompleteLattice M] {O : J → M} (ho : iSup O = ⊤) (V : I → M) :
    iSup (unionCover O V) = ⊤ := by
  apply top_unique
  rw [← ho]
  exact iSup_le fun i => le_iSup (unionCover O V) (inLeft J I i)

end GeoVolumeTwo.MOD07.Cech

namespace GeoVolumeTwo.MOD07.Affine
open Cech Deformations ArtinLift
variable {k : Type u} [Field k] {A B : ArtinBase k} {e : SmallExtension A B}
  {X : SchemeOverRing k} {J I : Type u} [LinearOrder J] [LinearOrder I] {U : J → X.left.Opens}

def Atlas.subfamily (T : Atlas e X U) (s : I ↪o J) : Atlas e X (U ∘ s) where
  affine i := T.affine (s i)
  S := T.S
  ring := T.ring
  alg := T.alg
  ρ := T.ρ
  chart W i h := T.chart W (s i) h
  res {V W} a {i} h := T.res (V := V) (W := W) (i := s i) a h
  special {V W} a {i} h := T.special (V := V) (W := W) (i := s i) a h
  epi {V W} a {i} h {j} hj := T.epi (V := V) (W := W) (i := s i) (j := s j) a h hj

variable {T : Atlas e X U} (P : Choices T)

def Choices.subfamily (s : I ↪o J) : Choices (T.subfamily s) where
  pair a := P.pair ⟨s.strictMono a.down⟩
  compatible {_i _j} a {V W} := P.compatible ⟨s.strictMono a.down⟩ (V := V) (W := W)

variable [X.left.IsSeparated] {n : ℕ} (b : Module.Basis (Fin n) k (coeff e))

lemma restrict_obstruction (s : I ↪o J) (x : C1 (Cech.tangent X n) U) :
    restrictH2 (Cech.tangent X n) U s (obstruction (composition P b) x) =
      obstruction (composition (P.subfamily s) b) 0 := by
  rw [independent _ x 0]
  apply congrArg QuotientAddGroup.mk
  apply Subtype.ext
  funext i j l a c
  rfl

end GeoVolumeTwo.MOD07.Affine

namespace GeoVolumeTwo.MOD07.Reduction.Piece
open Cech Deformations ArtinLift Affine
variable {k : Type u} [Field k] {A B : ArtinBase k} {e : SmallExtension A B}
  {X : SchemeOverRing k} [Smooth X.hom] [IsProper X.hom] [X.left.IsSeparated]
  {D : Deformation X B} {J I : Type u} [LinearOrder J] [LinearOrder I]
  {U : J → X.left.Opens} {V : I → X.left.Opens}
  {ha : ∀ i, IsAffineOpen (U i)} {hv : ∀ i, IsAffineOpen (V i)}
  {F : ∀ i, Piece e D (U i)} {n : ℕ} (b : Module.Basis (Fin n) k (coeff e))

lemma project_obstruction (s : I ↪o J) (P : Choices (atlas ha F))
    {G : ∀ i, Piece e D (U (s i))}
    (R : Choices (atlas (O := U ∘ s) (fun i => ha (s i)) G))
    (x : C1 (Cech.tangent X n) U) (y : C1 (Cech.tangent X n) (U ∘ s)) :
    restrictH2 (Cech.tangent X n) U s (obstruction (composition P b) x) =
      obstruction (composition R b) y := by
  rw [restrict_obstruction P b s x]
  exact independent_charts (O := U ∘ s) (ha := fun i => ha (s i)) (F := fun i => F (s i))
    (G' := G) b (P.subfamily s) R 0 y

omit [Smooth X.hom] [IsProper X.hom] [X.left.IsSeparated] [LinearOrder J] [LinearOrder I] in
lemma union_affine (ha : ∀ i, IsAffineOpen (U i)) (hv : ∀ i, IsAffineOpen (V i)) :
    ∀ i, IsAffineOpen (unionCover U V i) := by
  rintro (i|i)
  · exact ha i
  · exact hv i

theorem common_obstruction (P : Choices (atlas ha F)) {G : ∀ i, Piece e D (V i)}
    (R : Choices (atlas hv G)) (x : C1 (Cech.tangent X n) U) (y : C1 (Cech.tangent X n) V) :
    ∃ z : H2 (Cech.tangent X n) (unionCover U V),
      restrictH2 (Cech.tangent X n) (unionCover U V) (inLeft J I) z =
        obstruction (composition P b) x ∧
      restrictH2 (Cech.tangent X n) (unionCover U V) (inRight J I) z =
        obstruction (composition R b) y := by
  let W := unionCover U V
  let K : ∀ i, Piece e D (W i) := fun i => Classical.choice (exists_piece e D (union_affine ha hv i))
  let S := pairs (union_affine ha hv) K
  exact ⟨obstruction (composition S b) 0,
    project_obstruction b (inLeft J I) S (G := F) P 0 x,
    project_obstruction b (inRight J I) S (G := G) R 0 y⟩

end GeoVolumeTwo.MOD07.Reduction.Piece

namespace GeoVolumeTwo.MOD07.Compare
open HomologicalComplex
open LinearAlgebraicGroups.Specs.OrderedCechComparison
open Specs.SchemeFoundations.AffineCoverCohomology
open Preadditive
open scoped Simplicial
set_option backward.isDefEq.respectTransparency false
variable {k : Type u} [Field k] {J I : Type u} [LinearOrder J] [LinearOrder I]
  (X : GeoVolumeTwo.SchemeOverRing k) (U : J → X.left.Opens) (s : I ↪o J)

private def projTerms (F : X.left.Modules) :
    orderedCochains U (coefficientPresheaf (X := X) F) ⟶
    orderedCochains (U ∘ s) (coefficientPresheaf (X := X) F) where
  app n := ModuleCat.ofHom <| LinearMap.pi fun t => LinearMap.proj (t.trans s)
  naturality := by
    intro a b f
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl

private def projFunctor :
    sheafCechFunctor (X := X) U ⟶ sheafCechFunctor (X := X) (U ∘ s) where
  app F := CochainComplex.ofHom (fun n => (projTerms X U s F).app ⦋n⦌ₛ) fun n => by
    simp only [sheafCechFunctor, SheafCech, cechComplex, CochainComplex.of_d, differential,
      comp_sum, sum_comp, comp_zsmul, zsmul_comp]
    exact Finset.sum_congr rfl fun i _ => congrArg ((-1 : ℤ) ^ (i : ℕ) • ·)
      ((projTerms X U s F).naturality (coface i)).symm
  naturality := by
    intro F G f
    apply HomologicalComplex.hom_ext
    intro n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl

/-- Restrict cochains to a subcover, preserving the order on the indices. -/
def projection : K X U ⟶ K X (U ∘ s) :=
  (projFunctor X U s).app (Tangent.tangentModule X)

lemma projection_apply (q : ℕ) (x : term U (P X) q) (t : Fin (q+1) ↪o I) :
    (projection X U s).f q x t = x (t.trans s) := rfl

private def projDouble (R : CochainComplex X.left.Modules ℕ) :
    resolutionDouble (X := X) U R ⟶ resolutionDouble (X := X) (U ∘ s) R :=
  (HomologicalComplex₂.flipFunctor (ModuleCat.{u} k) (.up ℕ) (.up ℕ)).map
    (((projFunctor X U s).mapHomologicalComplex (.up ℕ)).app R)

private def extendBoth {C D : HomologicalComplex₂ (ModuleCat.{u} k) (.up ℕ) (.up ℕ)}
    (φ : C ⟶ D) : extendDouble C ⟶ extendDouble D :=
  extendMap (((intEmbedding.extendFunctor (ModuleCat.{u} k)).mapHomologicalComplex (.up ℕ)).map φ)
    intEmbedding

private lemma extendBoth_f {C D : HomologicalComplex₂ (ModuleCat.{u} k) (.up ℕ) (.up ℕ)}
    (φ : C ⟶ D) (p q : ℕ) :
    (doubleComponentIso C p q).inv ≫ ((extendBoth φ).f p).f q =
      (φ.f p).f q ≫ (doubleComponentIso D p q).inv := by
  unfold extendBoth doubleComponentIso
  rw [extendMap_f _ _ (by simp [intEmbedding] : intEmbedding.f p = (p : ℤ))]
  dsimp
  simp only [Category.assoc, ComplexShape.Embedding.extendFunctor_map]
  rw [← Category.assoc _ _ ((extendMap _ _).f _ ≫ _), ← comp_f, Iso.inv_hom_id,
    id_f, Category.id_comp, extendMap_f _ _ (by simp [intEmbedding] : intEmbedding.f q = (q : ℤ))]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

private lemma ext_nonneg {C : CochainComplex (ModuleCat.{u} k) ℕ}
    {D : CochainComplex (ModuleCat.{u} k) ℤ} {f g : C.extend intEmbedding ⟶ D}
    (h : ∀ n : ℕ, f.f n = g.f n) : f = g := by
  apply HomologicalComplex.hom_ext
  intro n
  by_cases hn : 0 ≤ n
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    exact h m
  · exact (C.isZero_extend_X intEmbedding n
      ((ComplexShape.notMem_range_embeddingUpIntGE_iff 0 n).mpr (lt_of_not_ge hn))).eq_of_src _ _

@[reassoc]
private lemma projAug (F : X.left.Modules) :
    sectionAugmentation (X := X) U F ≫ ((projFunctor X U s).app F).f 0 =
      sectionAugmentation (X := X) (U ∘ s) F := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

@[reassoc]
private lemma projMap {F G : X.left.Modules} (f : F ⟶ G) (n : ℕ) :
    ((sheafCechFunctor (X := X) U).map f).f n ≫ ((projFunctor X U s).app G).f n =
      ((projFunctor X U s).app F).f n ≫ ((sheafCechFunctor (X := X) (U ∘ s)).map f).f n := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

private lemma projDouble_f (R : CochainComplex X.left.Modules ℕ) (p q : ℕ) :
    ((projDouble X U s R).f p).f q = ((projFunctor X U s).app (R.X q)).f p := rfl

@[reassoc]
private lemma extendInv {C D : CochainComplex (ModuleCat.{u} k) ℕ} (φ : C ⟶ D) (q : ℕ) :
    homologyMap φ q ≫ (D.extendHomologyIso intEmbedding
      (by simp [intEmbedding] : intEmbedding.f q = (q : ℤ))).inv =
    (C.extendHomologyIso intEmbedding (by simp [intEmbedding] : intEmbedding.f q = (q : ℤ))).inv ≫
      homologyMap (extendMap φ intEmbedding) (q : ℤ) := by
  rw [Iso.comp_inv_eq, Category.assoc, extendHomologyIso_hom_naturality, Iso.inv_hom_id_assoc]

set_option maxHeartbeats 400000 in
private lemma resolution_projection (F : X.left.Modules) (R : InjectiveResolution F)
    (α : ∀ q : ℕ, (baseCohomology X.hom ⊤ q).obj F ≅ (SheafCech (X := X) U F).homology q)
    (β : ∀ q : ℕ, (baseCohomology X.hom ⊤ q).obj F ≅ (SheafCech (X := X) (U ∘ s) F).homology q)
    (hα : IsResolutionComparison X.hom U R α)
    (hβ : IsResolutionComparison X.hom (U ∘ s) R β) (q : ℕ) :
    (α q).hom ≫ homologyMap ((projFunctor X U s).app F) q = (β q).hom := by
  obtain ⟨a,b,_,_,ha,hb,h,_⟩ := hα
  obtain ⟨a',b',_,hbi',ha',hb',h',_⟩ := hβ
  let π : (orderedCechValue X.hom U).obj F ⟶ (orderedCechValue X.hom (U ∘ s)).obj F := (projFunctor X U s).app F
  let t := HomologicalComplex₂.total.map (extendBoth (projDouble X U s R.cocomplex)) (.up ℤ)
  have hs : a ≫ t = a' := by
    apply ext_nonneg
    intro n
    rw [comp_f, ha, ha']
    unfold t
    rw [Category.assoc, Category.assoc, Category.assoc, HomologicalComplex₂.ιTotal_map,
      ← Category.assoc _ _ (HomologicalComplex₂.ιTotal _ _ _ _ _ _)]
    erw [extendBoth_f (projDouble X U s R.cocomplex) 0 n]
    rw [projDouble_f X U s R.cocomplex 0 n]
    simp only [Category.assoc]
    erw [projAug_assoc X U s (R.cocomplex.X n)]
  have hc : b ≫ t = extendMap π intEmbedding ≫ b' := by
    apply ext_nonneg
    intro n
    rw [comp_f, comp_f, hb, hb']
    unfold t
    rw [Category.assoc, Category.assoc, Category.assoc, HomologicalComplex₂.ιTotal_map,
      ← Category.assoc _ _ (HomologicalComplex₂.ιTotal _ _ _ _ _ _)]
    erw [extendBoth_f (projDouble X U s R.cocomplex) n 0]
    rw [projDouble_f X U s R.cocomplex n 0]
    rw [extendMap_f π _ (by simp [intEmbedding] : intEmbedding.f n = (n : ℤ))]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    erw [projMap_assoc X U s (R.ι.f 0) n]
  have hs' := congrArg (fun m => homologyMap m (q : ℤ)) hs
  have hc' := congrArg (fun m => homologyMap m (q : ℤ)) hc
  simp only [homologyMap_comp] at hs' hc'
  have he := h q
  have he' := h' q
  let C' := (orderedCechValue X.hom (U ∘ s)).obj F
  apply (cancel_mono ((C'.extendHomologyIso intEmbedding
    (by simp [intEmbedding] : intEmbedding.f q = (q : ℤ))).inv ≫ homologyMap b' (q : ℤ))).mp
  rw [Category.assoc]
  erw [he', extendInv_assoc π q, ← hc', ← hs']
  simpa only [Category.assoc] using congrArg (fun m => m ≫ homologyMap t (q : ℤ)) he

variable [Smooth X.hom] [IsProper X.hom] [Fintype J] [Fintype I]

/-- Comparison induced by the two augmentations into the total complex. -/
def canonical (ha : ∀ j, IsAffineOpen (U j)) (hc : iSup U = ⊤) (q : ℕ) :
    (baseCohomology X.hom ⊤ q).obj (Tangent.tangentModule X) ≅ (K X U).homology q :=
  (ZCoh.cech.2.2 X.hom U hc (ZCoh.cech.1 X.hom U ha)).choose
    (Tangent.tangentModule X) (Tangent.quasiCoherent X) q

theorem canonical_projection (ha : ∀ j, IsAffineOpen (U j)) (hc : iSup U = ⊤)
    (hs : iSup (U ∘ s) = ⊤) (q : ℕ) :
    (canonical X U ha hc q).hom ≫ homologyMap (projection X U s) q =
      (canonical X (U ∘ s) (fun i => ha (s i)) hs q).hom := by
  let R := injectiveResolution (Tangent.tangentModule X)
  exact resolution_projection X U s _ R _ _
    ((ZCoh.cech.2.2 X.hom U hc (ZCoh.cech.1 X.hom U ha)).choose_spec.2
      _ (Tangent.quasiCoherent X) R)
    ((ZCoh.cech.2.2 X.hom (U ∘ s) hs (ZCoh.cech.1 X.hom (U ∘ s) (fun i => ha (s i)))).choose_spec.2
      _ (Tangent.quasiCoherent X) R) q

theorem projection_iso (ha : ∀ j, IsAffineOpen (U j)) (hc : iSup U = ⊤)
    (hs : iSup (U ∘ s) = ⊤) (q : ℕ) :
    IsIso (homologyMap (projection X U s) q) := by
  have h := canonical_projection X U s ha hc hs q
  rw [← Iso.eq_inv_comp] at h
  rw [h]
  infer_instance

end GeoVolumeTwo.MOD07.Compare

namespace GeoVolumeTwo.MOD07.Compare
open Cech
variable {k : Type u} [Field k]

variable {J : Type u} [LinearOrder J] (X : GeoVolumeTwo.SchemeOverRing k)
  (U : J → X.left.Opens) (n : ℕ)

open HomologicalComplex
set_option backward.isDefEq.respectTransparency false

theorem cohomology2_natural :
    ∃ E : H2 (Cech.tangent X n) U ≃+ (Fin n → (K X U).homology 2),
      ∀ (z : Z2 (Cech.tangent X n) U) r,
        (K X U).homologyι 2 (E (QuotientAddGroup.mk z) r) =
          (K X U).pOpcycles 2 (E2 X U n z.val r) := by
  obtain ⟨E,hE⟩ := compareHomology_explicit (δ₁ (Cech.tangent X n) U) (δ₂ (Cech.tangent X n) U)
    (d21 _ _) ((K X U).sc' 1 2 3)
    (E1 X U n) (E2 X U n) (E3 X U n) (step1 X U n) (step2 X U n)
  have hp : (ComplexShape.up ℕ).prev 2 = 1 := by apply ComplexShape.prev_eq'; rfl
  have hn : (ComplexShape.up ℕ).next 2 = 3 := by apply ComplexShape.next_eq'; rfl
  let L := K X U
  refine ⟨E.trans (AddEquiv.piCongrRight fun _ =>
    (L.homologyIsoSc' 1 2 3 hp hn).symm.toLinearEquiv.toAddEquiv),?_⟩
  intro z r
  let x := E (QuotientAddGroup.mk z) r
  let p := (L.opcyclesIsoSc' 1 2 3 hp hn).inv
  have h₁ : L.homologyι 2 ((L.homologyIsoSc' 1 2 3 hp hn).inv x) =
      p ((L.sc' 1 2 3).homologyι x) :=
    DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (L.homologyIsoSc'_inv_ι 1 2 3 hp hn)) x
  have h₂ : p ((L.sc' 1 2 3).pOpcycles (E2 X U n z.val r)) =
      L.pOpcycles 2 (E2 X U n z.val r) :=
    DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (L.pOpcycles_opcyclesIsoSc'_inv 1 2 3 hp hn))
      (E2 X U n z.val r)
  exact h₁.trans ((congrArg p (hE z r)).trans h₂)

def toHomology2 : H2 (Cech.tangent X n) U ≃+ (Fin n → (K X U).homology 2) :=
  (cohomology2_natural X U n).choose

lemma toHomology2_mk (z : Z2 (Cech.tangent X n) U) (r : Fin n) :
    (K X U).homologyι 2 (toHomology2 X U n (QuotientAddGroup.mk z) r) =
      (K X U).pOpcycles 2 (E2 X U n z.val r) :=
  (cohomology2_natural X U n).choose_spec z r

lemma class_natural {C D : CochainComplex (ModuleCat.{u} k) ℕ} (f : C ⟶ D) (q : ℕ)
    {x : C.X q} {y : D.X q} {c : C.homology q} {d : D.homology q}
    (hx : C.homologyι q c = C.pOpcycles q x) (hy : D.homologyι q d = D.pOpcycles q y)
    (h : f.f q x = y) : d = homologyMap f q c := by
  have h₁ : D.homologyι q (homologyMap f q c) = opcyclesMap f q (C.homologyι q c) :=
    DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (homologyι_naturality f q)) c
  have h₂ : opcyclesMap f q (C.pOpcycles q x) = D.pOpcycles q (f.f q x) :=
    DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (p_opcyclesMap f q)) x
  apply (ModuleCat.mono_iff_injective (D.homologyι q)).mp inferInstance
  rw [h₁,hx,h₂,h,hy]

end GeoVolumeTwo.MOD07.Compare

namespace GeoVolumeTwo.MOD07.Compare
open Cech HomologicalComplex
variable {k : Type u} [Field k] {J I : Type u} [LinearOrder J] [LinearOrder I]
  (X : GeoVolumeTwo.SchemeOverRing k) (U : J → X.left.Opens) (n : ℕ)

lemma toHomology2_projection (s : I ↪o J) (z : H2 (Cech.tangent X n) U) (r : Fin n) :
    toHomology2 X (U ∘ s) n (restrictH2 (Cech.tangent X n) U s z) r =
      homologyMap (projection X U s) 2 (toHomology2 X U n z r) := by
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk_surjective z
  rw [restrictH2_mk]
  exact class_natural (projection X U s) 2 (toHomology2_mk X U n z r)
    (toHomology2_mk X (U ∘ s) n (restrictZ2 (Cech.tangent X n) U s z) r) rfl

end GeoVolumeTwo.MOD07.Compare

namespace GeoVolumeTwo.MOD07.Affine
open Deformations ArtinLift
attribute [local instance] sectionAlgebra
variable {k : Type u} [Field k] {A B : ArtinBase k} {e : SmallExtension A B}
  {X : SchemeOverRing k} {U : X.left.Opens}
  {S : Type u} [CommRing S] [Algebra A.ring S] {ρ : S →+* Γ(X.left,U)}
  {C D E : Chart e X U ρ} {n m : ℕ}
  (b : Module.Basis (Fin n) k (coeff e)) (c : Module.Basis (Fin m) k (coeff e))

private lemma sum_smul_basis {R : Type u} [CommRing R] [Algebra A.ring R] [Algebra k R]
    [IsScalarTower k A.ring R] (y : Fin n → R) :
    ∑ i, (b i).val • y i = ∑ r, (c r).val • ∑ i, c.repr (b i) r • y i := by
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm (f := fun r i => (c r).val • (c.repr (b i) r • y i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : ∑ r, c.repr (b i) r • (c r).val = (b i).val := by
    simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using
      congrArg Subtype.val (c.sum_repr (b i))
  calc
    _ = (∑ r, c.repr (b i) r • (c r).val) • y i := by rw [h]
    _ = _ := by simp only [Finset.sum_smul,smul_assoc,smul_comm (M := k) (N := A.ring)]

/-- The derivation of a marked automorphism transforms by the matrix
expressing the old basis of the kernel in the new one. -/
lemma logAut_basis (f : Arrow C C) (r : Fin m) :
    logAut C c f r = ∑ i, c.repr (b i) r • logAut C b f i := by
  let d : Band X U m := fun j => ∑ i, c.repr (b i) j • logAut C b f i
  have h : f = expAut C c d := by
    apply arrow_ext
    intro x
    let L : tangentSections X U →ₗ[k] Γ(X.left,U) :=
      { toFun t := evalTangent X U t (C.special x)
        map_add' _ _ := rfl
        map_smul' _ _ := rfl }
    choose y hy using fun i => C.fibre.1 (L (logAut C b f i))
    let z : Fin m → C.R := fun j => ∑ i, c.repr (b i) j • y i
    have hz (j : Fin m) : C.special (z j) = L (d j) := by
      simp only [d,z,map_sum,map_smul,hy]
    exact (log_expansion b f x y hy).trans ((congrArg (x + ·) (sum_smul_basis b c y)).trans
      (exp_expansion (C := C) c d x z hz).symm)
  exact congrFun ((logAut C c).eq_symm_apply.mp h) r

lemma triangle_basis (f : Arrow C D) (g : Arrow D E) (h : Arrow C E) (r : Fin m) :
    triangle c f g h r = ∑ i, c.repr (b i) r • triangle b f g h i :=
  logAut_basis b c (thenMap (reverseMap h) (thenMap f g)) r

variable {J : Type u} [LinearOrder J] [X.left.IsSeparated] {O : J → X.left.Opens}
  {T : Atlas e X O}

lemma defects_basis (P : Choices T)
    (b : Module.Basis (Fin n) k (coeff e)) (c : Module.Basis (Fin m) k (coeff e))
    (i j l : J) (a : PLift (i < j)) (d : PLift (j < l)) (r : Fin m) :
    defects P c i j l a d r = ∑ t, c.repr (b t) r • defects P b i j l a d t := by
  unfold defects face
  exact triangle_basis b c _ _ _ r

lemma cycle_basis (P : Choices T)
    (b : Module.Basis (Fin n) k (coeff e)) (c : Module.Basis (Fin m) k (coeff e))
    (i j l : J) (a : PLift (i < j)) (d : PLift (j < l)) (r : Fin m) :
    (cycle P c).val i j l a d r = ∑ t, c.repr (b t) r • (cycle P b).val i j l a d t :=
  defects_basis P b c i j l a d r

end GeoVolumeTwo.MOD07.Affine

namespace GeoVolumeTwo.MOD07.Compare
open Cech Deformations ArtinLift Affine
open LinearAlgebraicGroups.Specs.OrderedCechComparison
set_option backward.isDefEq.respectTransparency false
variable {k : Type u} [Field k] {X : GeoVolumeTwo.SchemeOverRing k}

attribute [local instance] sectionAlgebra Tangent.action Tangent.modT

private def sectionCoords (X : GeoVolumeTwo.SchemeOverRing k) (V : X.left.Opens) :
    (P X).obj (Opposite.op V) ≃ₗ[k] tangentSections X V :=
  { AddEquiv.refl (tangentSections X V) with
    map_smul' := by
      intro r d
      change scalars X V r • (show tangentSections X V from d) = r • _
      ext W x
      rw [Tangent.scale_apply]
      have h := restrict_smul X W.property r 1
      rw [map_one,Algebra.smul_def,Algebra.smul_def,mul_one,mul_one] at h
      exact congrArg (· * (show tangentSections X V from d).val W x) h }

variable {A B : ArtinBase k} {e : SmallExtension A B}
  {J : Type u} [LinearOrder J] [X.left.IsSeparated] {U : J → X.left.Opens}
  {T : Atlas e X U} {n m : ℕ}

lemma E2_basis (F : Choices T)
    (b : Module.Basis (Fin n) k (coeff e)) (c : Module.Basis (Fin m) k (coeff e)) (r : Fin m) :
    E2 X U m (cycle F c).val r = ∑ j, c.repr (b j) r • E2 X U n (cycle F b).val j := by
  funext t
  rw [Finset.sum_apply]
  apply (sectionCoords X (tupleOpen U t)).injective
  simp only [map_sum, Pi.smul_apply, map_smul]
  exact (congrArg (restrictTangent X (open2 X U t).le)
    (cycle_basis F b c (t 0) (t 1) (t 2)
      ⟨t.strictMono (show (0 : Fin 3) < 1 by decide)⟩
      ⟨t.strictMono (show (1 : Fin 3) < 2 by decide)⟩ r)).trans (by
        rw [map_sum]
        exact Finset.sum_congr rfl fun j _ => map_smul _ _ _)

lemma toHomology2_basis (F : Choices T)
    (b : Module.Basis (Fin n) k (coeff e)) (c : Module.Basis (Fin m) k (coeff e)) (r : Fin m) :
    toHomology2 X U m (QuotientAddGroup.mk (cycle F c)) r =
      ∑ j, c.repr (b j) r • toHomology2 X U n (QuotientAddGroup.mk (cycle F b)) j := by
  apply (ModuleCat.mono_iff_injective ((K X U).homologyι 2)).mp inferInstance
  rw [toHomology2_mk,E2_basis F b c]
  simp only [map_sum,map_smul,toHomology2_mk]

end GeoVolumeTwo.MOD07.Compare

namespace GeoVolumeTwo.MOD07.Compare
open scoped TensorProduct
variable {k : Type u} [Field k] {M N : Type u} [AddCommGroup M] [Module k M]
  [AddCommGroup N] [Module k N] {n m : ℕ}

lemma tensorCoords_tmul (b : Module.Basis (Fin n) k N) (x : M) (y : N) (i : Fin n) :
    tensorCoords M b (x ⊗ₜ[k] y) i = b.repr y i • x :=
  TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply b x y i

lemma tensorCoords_change (b : Module.Basis (Fin n) k N) (c : Module.Basis (Fin m) k N)
    (x : M ⊗[k] N) (r : Fin m) :
    tensorCoords M c x r = ∑ j, c.repr (b j) r • tensorCoords M b x j := by
  induction x using TensorProduct.inductionOn with
  | tmul x y =>
    simp only [tensorCoords_tmul,smul_smul,← Finset.sum_smul,c.sum_repr_mul_repr b]
  | add x y hx hy =>
    simp only [map_add,Pi.add_apply,smul_add,Finset.sum_add_distrib,hx,hy]

end GeoVolumeTwo.MOD07.Compare

namespace GeoVolumeTwo.MOD07.Compare
open Cech Deformations ArtinLift Affine HomologicalComplex
set_option backward.isDefEq.respectTransparency false
variable {k : Type u} [Field k] {A B : ArtinBase k} {X : SchemeOverRing k}
  [Smooth X.hom] [IsProper X.hom] {e : SmallExtension A B}
  {J I : Type u} [LinearOrder J] [LinearOrder I] [Fintype J] [Fintype I]
  {U : J → X.left.Opens} {V : I → X.left.Opens}
  (ha : ∀ i, IsAffineOpen (U i)) (hc : iSup U = ⊤)
  {n m : ℕ} (b : Module.Basis (Fin n) k (coeff e)) (c : Module.Basis (Fin m) k (coeff e))

abbrev tangentCohomology (X : SchemeOverRing k) (q : ℕ) :=
  (baseCohomology X.hom ⊤ q).obj (Tangent.tangentModule X)

/-- The comparison on the quotient by boundaries uses the actual class
map on cycles and the two resolution augmentations. -/
def compare2 (ha : ∀ i, IsAffineOpen (U i)) (hc : iSup U = ⊤)
    (b : Module.Basis (Fin n) k (coeff e)) :
    H2 (Cech.tangent X n) U ≃+ tangentH X (Tangent.tangentModule X) e 2 :=
  (toHomology2 X U n).trans
    ((AddEquiv.piCongrRight fun _ => (canonical X U ha hc 2).symm.toLinearEquiv.toAddEquiv).trans
      (tensorCoords (tangentCohomology X 2) b).symm.toAddEquiv)

lemma compare2_coords (z : H2 (Cech.tangent X n) U) (r : Fin n) :
    tensorCoords (tangentCohomology X 2) b (compare2 ha hc b z) r =
      (canonical X U ha hc 2).inv (toHomology2 X U n z r) := by
  let w : Fin n → tangentCohomology X 2 := fun i =>
    (canonical X U ha hc 2).inv (toHomology2 X U n z i)
  exact congrFun ((tensorCoords (tangentCohomology X 2) b).apply_symm_apply w) r

lemma compare2_project (s : I ↪o J) (hs : iSup (U ∘ s) = ⊤) (z : H2 (Cech.tangent X n) U) :
    compare2 (fun i => ha (s i)) hs b (restrictH2 (Cech.tangent X n) U s z) =
      compare2 ha hc b z := by
  apply (tensorCoords (tangentCohomology X 2) b).injective
  funext r
  rw [compare2_coords,compare2_coords]
  erw [toHomology2_projection X U n s z r]
  have he := canonical_projection X U s ha hc hs 2
  rw [← Iso.eq_inv_comp] at he
  have hw := congrArg (fun m => m ≫ (canonical X (U ∘ s) (fun i => ha (s i)) hs 2).inv) he
  simp only [Category.assoc,Iso.hom_inv_id,Category.comp_id] at hw
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hw) (toHomology2 X U n z r)

variable [X.left.IsSeparated]
lemma compare2_basis {T : Atlas e X U} (P : Choices T) :
    compare2 ha hc c (QuotientAddGroup.mk (cycle P c)) =
      compare2 ha hc b (QuotientAddGroup.mk (cycle P b)) := by
  apply (tensorCoords (tangentCohomology X 2) c).injective
  funext r
  rw [compare2_coords, toHomology2_basis P b c, tensorCoords_change b c]
  simp only [map_sum, map_smul, compare2_coords]

lemma compare2_cycle {T : Atlas e X U} (P : Choices T) (x : C1 (Cech.tangent X n) U) :
    compare2 ha hc b (obstruction (composition P b) x) =
      compare2 ha hc b (QuotientAddGroup.mk (cycle P b)) := by
  rw [independent _ x 0]
  apply congrArg (compare2 ha hc b)
  apply congrArg QuotientAddGroup.mk
  exact Subtype.ext (origin_defect _)

open Reduction Reduction.Piece
variable {ha} {hv : ∀ i, IsAffineOpen (V i)}
  (hd : iSup V = ⊤) {D : Deformation X B}
  {F : ∀ i, Piece e D (U i)} {G : ∀ i, Piece e D (V i)}

/-- Two covers embed into their ordered disjoint union. Restricting
from the union projects the obstruction to each given obstruction and
commutes with the comparison to derived cohomology. -/
theorem independent_obstruction (P : Choices (atlas ha F)) (R : Choices (atlas hv G))
    (x : C1 (Cech.tangent X n) U) (y : C1 (Cech.tangent X m) V) :
    compare2 ha hc b (obstruction (composition P b) x) =
      compare2 hv hd c (obstruction (composition R c) y) := by
  obtain ⟨z,hz,hw⟩ := common_obstruction b P R x 0
  have hp := compare2_project (union_affine ha hv) (union_cover hc V) b (inLeft J I) hc z
  have hr := compare2_project (union_affine ha hv) (union_cover hc V) b (inRight J I) hd z
  rw [hz] at hp
  rw [hw] at hr
  refine (hp.trans hr.symm).trans ?_
  rw [compare2_cycle,compare2_cycle,compare2_basis hv hd b c]
  rfl

end GeoVolumeTwo.MOD07.Compare

namespace GeoVolumeTwo.MOD07

open Deformations ArtinLift Affine Cech Reduction Reduction.Piece Compare
set_option backward.isDefEq.respectTransparency false
variable {k : Type u} [Field k] {X : SchemeOverRing k}
  [Smooth X.hom] [IsProper X.hom] {A B : ArtinBase k}
  (e : SmallExtension A B) (D : Deformation X B)

/-- A single class in derived cohomology represents the triple defects
on every finite ordered affine cover, with every choice of kernel basis,
local lifts and overlap maps. It vanishes exactly when a marked lift exists. -/
theorem obstruction_class [X.left.IsSeparated] :
    ∃ o : tangentH X (Tangent.tangentModule X) e 2,
      Specs.GeoVolumeTwo.MOD07.classificationAt (Tangent.tangentModule X) e D o ∧
      ∀ {J : Type u} [LinearOrder J] [Fintype J] {U : J → X.left.Opens}
        (ha : ∀ i, IsAffineOpen (U i)) (hc : iSup U = ⊤)
        {n : ℕ} (b : Module.Basis (Fin n) k (coeff e))
        (F : ∀ i, Piece e D (U i)) (P : Choices (atlas ha F)) (x : C1 (Cech.tangent X n) U),
        compare2 ha hc b (obstruction (composition P b) x) = o := by
  have := finiteKernel e
  let b := Module.finBasis k (coeff e)
  obtain ⟨m,V,hc,hv⟩ := chart_cover e D
  let U := fun i => point D ⁻¹ᵁ V i
  let ha : ∀ i, IsAffineOpen (U i) := fun i => (hv i).2.1
  let F := fun i => Classical.choice (exists_piece e D (ha i))
  let P := pairs ha F
  obtain ⟨p⟩ := presents b hc P
  obtain ⟨h₁⟩ := cohomology1 X U (Module.finrank k (coeff e))
  obtain ⟨α⟩ := positive X U hc ha b 1
  refine ⟨_, classifyAtFromDescent (Tangent.represents X) e D U hc b _ p
    (h₁.trans α) (compare2 ha hc b), ?_⟩
  intro J _ _ W hw hd n c G R x
  exact independent_obstruction hd c b hc R P x 0

end GeoVolumeTwo.MOD07

namespace GeoVolumeTwo.MOD07
open Deformations ArtinLift Affine Cech Reduction Reduction.Piece Compare
open LinearAlgebraicGroups.Specs.OrderedCechComparison
open Specs.SchemeFoundations.AffineCoverCohomology
set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k] {X : SchemeOverRing k} {A B : ArtinBase k}
  {e : SmallExtension A B} {n : ℕ} (b : Module.Basis (Fin n) k (coeff e))

attribute [local instance] sectionAlgebra

lemma triangle_expansion {W : X.left.Opens} {S : Type u} [CommRing S] [Algebra A.ring S]
    {ρ : S →+* Γ(X.left,W)} {C C' C'' : Chart e X W ρ}
    (f : Affine.Arrow C C') (g : Affine.Arrow C' C'') (h : Affine.Arrow C C'')
    (x : C.R) (y : Fin n → C''.R)
    (hy : ∀ r, C''.special (y r) = evalTangent X W (triangle b f g h r) (C.special x)) :
    g.val (f.val x) = h.val x + ∑ r, algebraMap A.ring C''.R (b r).val * y r := by
  have hw := exp_expansion (C := C'') b (triangle b f g h) (h.val x) y (by
    intro r
    rw [special_map]
    exact hy r)
  have he := congrArg (fun a : Affine.Arrow C C'' => a.val x) (triangle_eq b f g h)
  rw [← show (Affine.translate b h (triangle b f g h)).val x = g.val (f.val x) from he]
  simp only [← Algebra.smul_def]
  exact hw

variable [Smooth X.hom] [IsProper X.hom] {D : Deformation X B}
  {J : Type u} [LinearOrder J] {U : J → X.left.Opens}
  (ha : ∀ i, IsAffineOpen (U i)) (F : ∀ i, Piece e D (U i))

def Overlaps.choices (p : Overlaps F) : Choices (atlas ha F) where
  pair a W hi hj :=
    ⟨{ (p.pair a.down W hi hj) with
       commutes' := p.over a.down W hi hj }, p.marked a.down W hi hj⟩
  compatible {_ _} a {V W} h hi hj := p.restrict a.down (V := V) (W := W) h hi hj

def asOverlaps (P : Choices (atlas ha F)) : Overlaps F where
  pair a W hi hj := (P.pair ⟨a⟩ W hi hj).val.toRingEquiv
  over a W hi hj := (P.pair ⟨a⟩ W hi hj).val.commutes
  marked a W hi hj := (P.pair ⟨a⟩ W hi hj).property
  restrict {_ _} a {V W} h hi hj := P.compatible ⟨a⟩ (V := V) (W := W) h hi hj

variable [X.left.IsSeparated]
set_option maxHeartbeats 700000 in
lemma triple_representative (p : Overlaps F) :
    TripleDefects (Tangent.sectionsEquiv X) b ha F p
      (E2 X U n (cycle (p.choices ha F) b).val) := by
  intro t
  let a := t.strictMono (show (0 : Fin 3) < 1 by decide)
  let c := t.strictMono (show (1 : Fin 3) < 2 by decide)
  let W : X.left.affineOpens := ⟨_,((ha (t 0)).inf (ha (t 1))).inf (ha (t 2))⟩
  have hi : W.val ≤ U (t 0) := inf_le_left.trans inf_le_left
  have hj : W.val ≤ U (t 1) := inf_le_left.trans inf_le_right
  have hl : W.val ≤ U (t 2) := inf_le_right
  let P := p.choices ha F
  dsimp only
  intro x y hy
  exact triangle_expansion b (P.pair ⟨a⟩ W hi hj) (P.pair ⟨c⟩ W hj hl)
    (P.pair ⟨a.trans c⟩ W hi hl) x y hy

lemma cycle_closed (P : Choices (atlas ha F)) (r : Fin n) :
    (K X U).d 2 3 (E2 X U n (cycle P b).val r) = 0 := by
  rw [← step2, AddMonoidHom.mem_ker.mp (cycle P b).property, map_zero, Pi.zero_apply]

variable [Fintype J] (hc : iSup U = ⊤)

lemma cycle_class (P : Choices (atlas ha F))
    (o : tangentH X (Tangent.tangentModule X) e 2)
    (ho : compare2 ha hc b (obstruction (composition P b) 0) = o) (r : Fin n) :
    (K X U).homologyι 2 ((canonical X U ha hc 2).hom (tensorCoords _ b o r)) =
      (K X U).pOpcycles 2 (E2 X U n (cycle P b).val r) := by
  rw [← ho,compare2_cycle,compare2_coords,Iso.inv_hom_id_apply,toHomology2_mk]

/-- The class of the actual triple-overlap defects classifies smooth
marked lifts over the given Artin extension. -/
theorem smallExtensions : Specs.GeoVolumeTwo.MOD07.smallExtensions.{u} := by
  intro k _ X _ _
  refine ⟨Tangent.tangentModule X,Tangent.represents X,Tangent.quasiCoherent X,?_⟩
  intro A B e D
  have hs := Piece.separated X
  obtain ⟨o,ho,hu⟩ := obstruction_class e D
  refine ⟨o,?_,ho⟩
  refine ⟨hs,Tangent.sectionsEquiv X,Tangent.identifies X,?_⟩
  intro J _ _ U ha hc
  refine ⟨canonical X U ha hc,?_,⟨fun i => Classical.choice (exists_piece e D (ha i))⟩,?_⟩
  · exact (ZCoh.cech.2.2 X.hom U hc (ZCoh.cech.1 X.hom U ha)).choose_spec.2
      _ (Tangent.quasiCoherent X)
  intro F
  refine ⟨⟨asOverlaps ha F (pairs ha F)⟩,?_⟩
  intro p n b
  let P := p.choices ha F
  exact ⟨E2 X U n (cycle P b).val, triple_representative b ha F p,
    fun r => ⟨cycle_closed b ha F P r,cycle_class b ha F hc P o (hu ha hc b F P 0) r⟩⟩

end GeoVolumeTwo.MOD07
