import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.CobarBox
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.TowerRealization
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.TowerSpheres

noncomputable section
open CategoryTheory MonoidalCategory JointGeometry.StableExact.Specs JointGeometry.Spectra.Specs
open JointGeometry.StableModels.SuspensionGeometry.Specs
namespace IndexGeometry.TOP05.CobarBox
open CobarBoxSpec TowerRealization.FilteredSmash
open TheoriesSpec AdamsSpec TowerSpec TowerRealizationSpec OrthogonalSpec IndexGeometry.TOP05.Sequential
open ConvolutionSpec OrthogonalComparison
universe u
set_option maxHeartbeats 1600000

lemma natural (P : Presentation.{u}) {A B C A' B' C' : Sp.{u}} {f : A ⟶ B} {g : B ⟶ C}
    {f' : A' ⟶ B'} {g' : B' ⟶ C'} (a : Collapse f g) (a' : Collapse f' g')
    {x : A ⟶ A'} {y : B ⟶ B'} {z : C ⟶ C'}
    (s : f ≫ y = x ≫ f') (r : g ≫ z = y ≫ g') :
    (Q P).map z ≫ boundary P a' = boundary P a ≫ (suspQ P).map x := by
  let L := seq P
  have : IsIso (L.map a.c) := seqInverts P (f := a.c) a.iso
  have : IsIso (L.map a'.c) := seqInverts P (f := a'.c) a'.iso
  change L.map (restriction.map z) ≫ inv (L.map a'.c) ≫
      L.map (convenientBoundary (restriction.map f')) =
    (inv (L.map a.c) ≫ L.map (convenientBoundary (restriction.map f))) ≫
      L.map (convenientSuspendedMap (restriction.map x))
  apply (cancel_epi (L.map a.c)).mp
  rw [← Category.assoc, ← L.map_comp, ← cm_collapse s a a' z r, L.map_comp,
    Category.assoc, IsIso.hom_inv_id_assoc, Category.assoc, IsIso.hom_inv_id_assoc,
    ← L.map_comp, RealizationFiber.cm_boundary s, L.map_comp]

open Limits HomotopicalAlgebra DerivedSmash
attribute [local instance] RealizationFiber.strictZeros

section Splitting
variable {P : Presentation.{u}} [Preadditive Ho.{u}]

/-- Suspension preserves an additive relation between localized strict maps.
The comparison here requires no orientation of the tower. -/
lemma suspendSum {X Y : Sp.{u}} (P : Presentation.{u}) (f g h : X ⟶ Y)
    (e : orthQ.map h = orthQ.map f + orthQ.map g) :
    (suspQ P).map h = (suspQ P).map f + (suspQ P).map g := by
  let := P.derived
  obtain ⟨T,⟨K⟩⟩ := TowerSpheres.calibratedCircle P
  let := TowerSpheres.tensorEquivalence K
  obtain ⟨p,_⟩ := Triangles.additive.{u}
  let := p
  let : HasFiniteBiproducts stableCategory.{u} :=
    JointGeometry.StableExact.Biproducts.stableHasFiniteBiproducts _
  let : HasBinaryBiproducts stableCategory.{u} := hasBinaryBiproducts_of_finite_biproducts _
  let : HasBinaryProducts Ho.{u} := Adjunction.hasLimitsOfShape_of_equivalence P.comparison.inverse
  let := Functor.additive_of_preserves_binary_products (tensorLeft T)
  let α : orthQ ⋙ tensorLeft T ≅ suspQ P :=
    Functor.isoWhiskerRight (restrictIso P) (tensorLeft T) ≪≫
      Functor.isoWhiskerLeft restriction K.compare
  apply (cancel_epi (α.hom.app X)).mp
  rw [Preadditive.comp_add, ← α.hom.naturality, ← α.hom.naturality, ← α.hom.naturality,
    Functor.comp_map, e, Functor.map_add, Preadditive.add_comp]
  rfl

/-- For a split cofiber sequence the inclusions detect equality of maps
out of the middle term. This tests arbitrary targets in Ho. -/
lemma joint {A B C : Sp.{u}} {l : A ⟶ B} {q : B ⟶ C}
    (co : letI := P.model; SmashSpec.cofiber l q)
    (r : C ⟶ B) (hr : r ≫ q = 𝟙 C)
    {Y : Ho.{u}} {f g : orthQ.obj B ⟶ Y}
    (hl : orthQ.map l ≫ f = orthQ.map l ≫ g)
    (hk : orthQ.map r ≫ f = orthQ.map r ≫ g) : f = g := by
  obtain ⟨v,hv⟩ := TowerRealization.extendTriangle (RealizationFiber.coTriangle P co)
    (f - g) (by rw [Preadditive.comp_sub,hl,sub_self])
  have he : v = 0 := by
    have e : orthQ.map r ≫ (orthQ.map q ≫ v) = 0 := by
      rw [hv,Preadditive.comp_sub,hk,sub_self]
    rwa [← Category.assoc,← Functor.map_comp,hr,CategoryTheory.Functor.map_id,Category.id_comp] at e
  exact sub_eq_zero.mp (hv.symm.trans (by rw [he,comp_zero]))

lemma faceSum {A X D E F : Sp.{u}} (ha : cofObj P A)
    {i : D ⟶ E} {j : D ⟶ F} {u : E ⟶ X} {v : F ⟶ X}
    (H : IsPushout i j u v) (f g h : X ⟶ A)
    (fu : u ≫ f = u ≫ h) (fv : v ≫ f = 0)
    (gu : u ≫ g = 0) (gv : v ≫ g = v ≫ h) :
    (suspQ P).map h = (suspQ P).map f + (suspQ P).map g := by
  let := P.model
  have : IsCofibrant A := ha
  let m := initial.to A
  have co : SmashSpec.cofiber m (𝟙 A) :=
    ⟨(isCofibrant_iff_of_isInitial (𝟙 _) initialIsInitial).mpr (by infer_instance),
      by unfold m; infer_instance,_,initialIsInitial,𝟙 _,m,IsPushout.id_vert m⟩
  let J := IsPushout.of_hasPushout m m
  obtain ⟨p,_,lp,rp⟩ := relative J ha co
  obtain ⟨q,hq,rq,lq⟩ := relative J.flip ha co
  let k := J.desc (𝟙 A) (𝟙 A) rfl
  have split : orthQ.map k = orthQ.map p + orthQ.map q := by
    apply joint (P := P) hq _ rq
    · rw [Preadditive.comp_add, ← Functor.map_comp, ← Functor.map_comp,
        ← Functor.map_comp,lp,lq,orthZero P,add_zero]
      exact congrArg orthQ.map (J.inl_desc ..)
    · rw [Preadditive.comp_add, ← Functor.map_comp, ← Functor.map_comp,
        ← Functor.map_comp,rp,rq,orthZero P,zero_add]
      exact congrArg orthQ.map (J.inr_desc ..)
  have a0 : i ≫ u ≫ f = 0 := by rw [← Category.assoc,H.w,Category.assoc,fv,comp_zero]
  have b0 : j ≫ v ≫ g = 0 := by rw [← Category.assoc,← H.w,Category.assoc,gu,comp_zero]
  let d := H.desc ((u ≫ f) ≫ pushout.inl m m) ((v ≫ g) ≫ pushout.inr m m)
    (by rw [← Category.assoc,a0,← Category.assoc j,b0,zero_comp,zero_comp])
  have dk : d ≫ k = h := by
    apply H.hom_ext <;> unfold d k
    · rw [← Category.assoc,H.inl_desc,Category.assoc,J.inl_desc,Category.comp_id,fu]
    · rw [← Category.assoc,H.inr_desc,Category.assoc,J.inr_desc,Category.comp_id,gv]
  have dp : d ≫ p = f := by
    apply H.hom_ext <;> unfold d
    · rw [← Category.assoc,H.inl_desc,Category.assoc,lp,Category.comp_id]
    · rw [← Category.assoc,H.inr_desc,Category.assoc,rp,comp_zero,fv]
  have dq : d ≫ q = g := by
    apply H.hom_ext <;> unfold d
    · rw [← Category.assoc,H.inl_desc,Category.assoc,lq,comp_zero,gu]
    · rw [← Category.assoc,H.inr_desc,Category.assoc,rq,Category.comp_id]
  apply suspendSum
  rw [← dk,← dp,← dq,Functor.map_comp,split,Preadditive.comp_add,
    Functor.map_comp,Functor.map_comp]

end Splitting

/-- Project a pushout onto a quotient of one face. The second face
is killed, so a square on the first face extends over the union. -/
lemma project {I U V H M N R : Sp.{u}} {i : I ⟶ U} {j : I ⟶ V}
    {u : U ⟶ H} {v : V ⟶ H} (po : IsPushout i j u v)
    (m : H ⟶ M) (n : M ⟶ N) (b : R ⟶ N) (a : U ⟶ R)
    (z : i ≫ a = 0) (e : (u ≫ m) ≫ n = a ≫ b) (k : (v ≫ m) ≫ n = 0) :
    ∃ t : H ⟶ R, m ≫ n = t ≫ b ∧ u ≫ t = a ∧ v ≫ t = 0 := by
  let t := po.desc a 0 (by rw [z,comp_zero])
  have l : u ≫ t = a := po.inl_desc ..
  have r : v ≫ t = 0 := po.inr_desc ..
  refine ⟨t,?_,l,r⟩
  apply po.hom_ext
  · rw [← Category.assoc,e,← Category.assoc,l]
  · rw [← Category.assoc,k,← Category.assoc,r,zero_comp]

lemma box (P : Presentation.{u}) [Preadditive Ho.{u}]
    {A B C X Y Z D E F W : Sp.{u}} {i : A ⟶ B} {q : B ⟶ C} {j : X ⟶ Y} {p : Y ⟶ Z}
    {k : D ⟶ E} {r : E ⟶ F} (o : Collapse k r) (w : D ⟶ W)
    (ha : letI := P.model; SmashSpec.cofiber i q)
    (hb : letI := P.model; SmashSpec.cofiber j p) (hw : cofObj P W) :
    letI := P.strict
    ∀ (f : B ⊗ Y ⟶ E) (g : C ⊗ Z ⟶ F) (a : A ⊗ Y ⟶ D) (b : B ⊗ X ⟶ D)
      (l : A ⊗ Z ⟶ W) (s : C ⊗ X ⟶ W),
      i ▷ Y ≫ f = a ≫ k → B ◁ j ≫ f = b ≫ k →
      (q ⊗ₘ p) ≫ g = f ≫ r → i ▷ X ≫ b = A ◁ j ≫ a →
      A ◁ p ≫ l = a ≫ w → q ▷ X ≫ s = b ≫ w →
      ∃ (c : Collapse (i ▷ Z) (q ▷ Z)) (c' : Collapse (C ◁ j) (C ◁ p)),
        (Q P).map g ≫ boundary P o ≫ (suspQ P).map w =
          (boundary P c ≫ (suspQ P).map l) + (boundary P c' ≫ (suspQ P).map s) := by
  let := P.model
  let := P.strict
  let := P.sym
  let := closedSmash P
  intro f g a b l s left right bottom glue aw bw
  have law : BoxLaw Sp.{u} := boxOfDay P.weak_eq P.cof_eq P.d P.maps
  let H : (curriedTensor Sp.{u}).PushoutObjObj i j := .ofHasPushout ..
  have exactTensor := (DerivedSmash.exactness law).1
  have := ha.2.1
  have := hb.2.1
  have coB := isCofibrant_of_cofibration i (hX := ha.1)
  have coY := isCofibrant_of_cofibration j (hX := hb.1)
  obtain ⟨d⟩ := collapseExists P (coBox law ha hb H)
  obtain ⟨c⟩ := collapseExists P (exactTensor Z (RealizationFiber.coCof hb) _ _ ha).2
  obtain ⟨c'⟩ := collapseExists P (exactTensor C (RealizationFiber.coCof ha) _ _ hb).1
  refine ⟨c,c',?_⟩
  obtain ⟨x,hx,xr,xl⟩ := project H.isPushout H.ι (q ▷ Y) (C ◁ j) (q ▷ X)
    (RealizationFiber.coZero (exactTensor X hb.1 _ _ ha).2)
    (by rw [H.inl_ι]; exact whisker_exchange q j)
    (by rw [H.inr_ι]; exact RealizationFiber.coZero (exactTensor Y coY _ _ ha).2)
  obtain ⟨y,hy,yl,yr⟩ := project H.isPushout.flip H.ι (B ◁ p) (i ▷ Z) (A ◁ p)
    (RealizationFiber.coZero (exactTensor A ha.1 _ _ hb).1)
    (by rw [H.inr_ι]; exact (whisker_exchange i p).symm)
    (by rw [H.inl_ι]; exact RealizationFiber.coZero (exactTensor B coB _ _ hb).1)
  let t := H.isPushout.desc b a glue
  have tr : H.inl ≫ t = b := H.isPushout.inl_desc ..
  have tl : H.inr ≫ t = a := H.isPushout.inr_desc ..
  have ht : H.ι ≫ f = t ≫ k := by
    apply H.hom_ext
    · rw [← Category.assoc,H.inl_ι,← Category.assoc,tr]
      exact right
    · rw [← Category.assoc,H.inr_ι,← Category.assoc,tl]
      exact left
  have sum := faceSum hw H.isPushout.flip (y ≫ l) (x ≫ s) (t ≫ w)
    (by rw [← Category.assoc,yl,aw,← Category.assoc,tl])
    (by rw [← Category.assoc,yr,zero_comp])
    (by rw [← Category.assoc,xl,zero_comp])
    (by rw [← Category.assoc,xr,bw,← Category.assoc,tr])
  have dx := natural P d c' (z := 𝟙 _) hx
    (by rw [Category.comp_id,MonoidalCategory.tensorHom_def])
  have dy := natural P d c (z := 𝟙 _) hy (by rw [Category.comp_id,tensorHom_def'])
  rw [CategoryTheory.Functor.map_id,Category.id_comp] at dx dy
  rw [← Category.assoc,natural P d o ht bottom,Category.assoc,← Functor.map_comp,sum,
    Preadditive.comp_add,Functor.map_comp,Functor.map_comp,← Category.assoc,← dy,
    ← Category.assoc,← dx]

end IndexGeometry.TOP05.CobarBox
