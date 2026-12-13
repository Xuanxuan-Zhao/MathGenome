import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotFilteredTransfer
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotMapping
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotMappingExistenceCore

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open scoped Simplicial SSet.modelCategoryQuillen
noncomputable section
universe u
namespace GeoVolumeTwo.MotFilteredTransfer
open GeoVolumeTwo.Mot Mot.Kan MotMappingCore MotKan MotMappingEnriched
open MotMappingExistence Crossing SSet MotMappingCopowers
open Pointwise Comparison MappingUniversal Mot.FilteredTransfer

variable {K : SSet.{u+1}} {F : K ⟶ Spaces.{u}} {X Y Z : Space.{u}}
abbrev LegData (F : K ⟶ Spaces.{u}) (X : Space.{u}) := Bridge F (fixed K X) Coend.pt

def push (D : LegData F X) (Y : Space.{u}) (p : X.val ⟶ Y.val) : LegData F Y :=
  D.post (X := X) (Y := Y) (snd _ _ ≫ SSet.uliftFunctor.map p)

lemma pointComparisonEq (D : LegData F X) (Y : Space.{u}) (p : X.val ⟶ Y.val) :
    point X Y p ≫ comparison D Y = maps _ _ _ (push D Y p) := by
  change point X Y p ≫ maps _ _ _ (postcompose D Y) = _
  rw [← maps_change]
  apply congrArg (maps _ _ _)
  have aux (f : Coend.pt ⟶ lifted X Y) :
      (postcompose D Y).change f =
        D.post (X := X) (Y := Y) (MotMappingColimits.evaluate f) := by
    apply Bridge.ext
    intro n z a b m s h i j x
    have e : stamp (baseChange f z) h i = f.app _ (stamp z h i) :=
      (NatTrans.naturality_apply f (lastLower (label z) h i).op z.2.2).symm
    dsimp only [Bridge.change,postcompose,Bridge.post]
    rw [e]; rfl
  rw [aux,point,MotMappingColimits.evaluate_transpose]
  rfl

lemma legEq (c : Vertex (cocones F)) (H : MappingCore.Prism Coend.pt F (fixed K X))
    (e : H.val = reordered F c) :
    Crossing.leg (decode H) = SSet.const c.val.2 := by
  rw [Crossing.leg,encode_decode,e,reordered,legs,uncurry_curry,uncurry_natural_left]
  change curry (curry (uncurry (uncurry (SSet.const c.val.2 : Coend.pt ⟶ _)))) = _
  rw [curry_uncurry,curry_uncurry]

lemma rows (H : MappingCore.Prism Coend.pt F (fixed K X))
    (G : MappingCore.Prism Coend.pt F (fixed K Y)) (p : X.val ⟶ Y.val)
    (w : FilteredTriangle.Post (X := vertex X) (Y := vertex Y) H p G) :
    push (decode H) Y p = decode G := by
  apply Bridge.ext
  intro n z a b m s h i j x
  obtain ⟨f,g,hf,hg,t⟩ := w z h i j
  have ef : f = (decode H).send z h i j := eq_of_heq (hf.trans (readCross_heq z H h i j).symm)
  have eg : g = (decode G).send z h i j := eq_of_heq (hg.trans (readCross_heq z G h i j).symm)
  rw [ef,eg] at t
  exact t x

lemma targetKan (F : K ⟶ Spaces.{u}) (Y : Space.{u}) :
    (mappingSpace (Named F) (Named (fixed K Y))).KanComplex := by
  have : Spaces.{u}.Quasicategory := spaces.1
  have : (Mapping K Spaces.{u}).Quasicategory := exponentials.2 _ _
  exact mappingKan _ _

/-- The two triangles have the same spine, hence homotopic diagonals. -/
lemma comparisonIso (c : Vertex (cocones F)) (hc : IsColimit F c)
    (a : apex F c = vertex X) (D : LegData F X)
    (b : Crossing.leg D = SSet.const c.val.2) (Y : Space.{u}) :
    Mot.WeakEquivalence (comparison D Y) := by
  have : Spaces.{u}.Quasicategory := spaces.1
  have : (Mapping K Spaces.{u}).Quasicategory := exponentials.2 _ _
  have w := (universalMaps F (vertex Y)).1 c hc
  rw [a,diagonalNamed] at w
  obtain ⟨e,u,he,l,r,d⟩ := w
  let v : lifted X Y ⟶ mappingSpace (vertex X) (vertex Y) := reverse (vertex X) (vertex Y)
  have := liftedKan X Y
  have := kan (vertex X) (vertex Y)
  have := targetKan F Y
  have h₁ : SphereIso v := (weakIso _).mp (reverseWeak X Y)
  have h₂ : SphereIso (show mappingSpace (vertex X) (vertex Y) ⟶
      mappingSpace (Named F) (Named (fixed K Y)) from e) := (weakIso _).mp he
  have eq : (v ≫ u) ≫ edgeRestriction _ 2 = toUnit _ ≫ Crossing.leg D := by
    erw [Category.assoc,l,b,comp_const]
  apply (weakIso _).mpr
  refine (moveIso (a := v ≫ e) ?_).mp (h₁.comp h₂)
  refine compareTriangles (v ≫ u) (triangle D Y) (by rw [Category.assoc,d,Category.assoc])
    (triangle_diag D Y) (by rw [Category.assoc,r,triangle_right]; rfl)
    (fst _ _ ≫ toUnit _ ≫ Crossing.leg D) (by rw [ι₀_fst_assoc,eq])
    (by rw [ι₁_fst_assoc,triangle_bottom]) ?_ ?_
  · have h : Crossing.leg D ≫ src _ = SSet.const (Named F) := (MappingUniversal.mem (maps _ _ _ D)).1
    rw [Category.assoc,Category.assoc,h,comp_const,comp_const]
  · rw [← eq,Category.assoc,(faceEnds (v ≫ u)).2.2,Category.assoc]

lemma pointRel {p q : X.val ⟶ Y.val} (w : Rel p q) :
    Rel (point X Y p) (point X Y q) := by
  let A := 𝟙_ SSet.{u}
  let t : Coend.pt ⟶ up A := SSet.const (ULift.up PUnit.unit)
  have h := preRel t (param_rel (A := A) (X := X) (Y := Y) (preRel (snd A _) w))
  have eq (p : X.val ⟶ Y.val) : t ≫ param A X Y (snd A _ ≫ p) = point X Y p := by
    apply MotMappingColimits.evaluate_inj
    change (t ▷ _) ≫ MotMappingColimits.evaluate (param A X Y _) = _
    rw [param,point,MotMappingColimits.evaluate_transpose,MotMappingColimits.evaluate_transpose]
    rfl
  rwa [eq,eq] at h

lemma pushComp (D : LegData F X) (Y Z : Space.{u}) (p : X.val ⟶ Y.val)
    (q : Y.val ⟶ Z.val) : push (push D Y p) Z q = push D Z (p ≫ q) := by
  apply Bridge.ext
  intros
  rfl

lemma pushId (D : LegData F X) : push D X (𝟙 _) = D := by
  apply Bridge.ext
  intros
  rfl

def Universal (D : LegData F X) := ∀ Y : Space.{u}, Mot.WeakEquivalence (comparison D Y)

lemma cancel (D : LegData F X) (h : Universal D) (Y : Space.{u})
    (p q : X.val ⟶ Y.val)
    (w : Rel (maps _ _ _ (push D Y p)) (maps _ _ _ (push D Y q))) : Rel p q := by
  have := liftedKan X Y
  have := targetKan F Y
  rw [← pointComparisonEq,← pointComparisonEq] at w
  exact point_detect (detect _ (h Y) w)

lemma transferData (D : LegData F X) (Y : Space.{u}) (p : X.val ⟶ Y.val)
    (h : Universal D) (k : Universal (push D Y p)) : Mot.WeakEquivalence p := by
  have := liftedKan Y X
  have := targetKan F X
  have : X.val.KanComplex := X.property
  have : Y.val.KanComplex := Y.property
  obtain ⟨t,ht⟩ := onto _ (k X) (maps _ _ _ D)
  obtain ⟨q,rfl⟩ := point_surj t
  rw [pointComparisonEq,pushComp] at ht
  have l : Rel (p ≫ q) (𝟙 _) := by
    apply cancel D h X
    rw [pushId]
    exact .symm _ _ (.rel _ _ ht)
  refine isoOfInverse p q l (cancel _ k Y _ _ ?_)
  rw [pushId,pushComp,← Category.assoc,← pointComparisonEq,← pointComparisonEq]
  have m := post l p
  rw [Category.id_comp] at m
  exact post (pointRel m) _

lemma normalized (c d : Vertex (cocones F)) (hc : IsColimit F c) (hd : IsColimit F d)
    (a : apex F c = vertex X) (b : apex F d = vertex Y)
    (H : MappingCore.Prism Coend.pt F (fixed K X))
    (G : MappingCore.Prism Coend.pt F (fixed K Y))
    (r : H.val = reordered F c) (s : G.val = reordered F d)
    (p : X.val ⟶ Y.val)
    (w : FilteredTriangle.Post (X := vertex X) (Y := vertex Y) H p G)
    (n : ℕ) (x : Vertex X.val) : Function.Bijective (onGroup p (n+1) x) := by
  have : X.val.KanComplex := X.property
  have : Y.val.KanComplex := Y.property
  have k : Universal (push (decode H) Y p) := by
    rw [rows H G p w]
    exact comparisonIso d hd b _ (legEq d G s)
  exact ((weakIso p).mp (transferData _ Y p (comparisonIso c hc a _ (legEq c H r)) k)).2 n x

theorem transfer_conditional : FilteredTransfer.Expected.transfer.{u} := by
  intro K _ F c d hc hd
  generalize a : apex F c = x
  generalize b : apex F d = y
  rw [vertex_eq x,vertex_eq y]
  exact normalized (X := x.ob 0) (Y := y.ob 0) c d hc hd (a.trans (vertex_eq x))
    (b.trans (vertex_eq y))

end GeoVolumeTwo.MotFilteredTransfer

universe v8_closure_0a4fd8265e157a1a_u0
theorem _root_.«GeoVolumeTwo».«MotFilteredTransfer».«transfer» : _root_.«GeoVolumeTwo».«Mot».«FilteredTransfer».«Expected».«transfer».{v8_closure_0a4fd8265e157a1a_u0} :=
  @_root_.«GeoVolumeTwo».«MotFilteredTransfer».«transfer_conditional».{v8_closure_0a4fd8265e157a1a_u0}
