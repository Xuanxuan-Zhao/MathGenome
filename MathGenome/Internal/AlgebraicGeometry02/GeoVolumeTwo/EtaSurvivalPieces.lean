import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaObstruction
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaLowEdge
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaSurvivalPieces
open CategoryTheory Limits AlgebraicGeometry GeoVolumeTwo.Etale
open GeoVolumeTwo.Etale.Derived DerivedCategory.Plus GeoVolumeTwo.Etale.Obstruction
open GeoVolumeTwo.Etale.Pieces GeoVolumeTwo.Etale.Coefficients
open GeoVolumeTwo.Etale.Derived.Low Pretriangulated
universe u
noncomputable section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] HasDerivedCategory.standard
namespace GeoVolumeTwo.EtaSurvivalPieces
section
variable {C D : Type (u+1)} [Category.{u+1} C] [Category.{u+1} D] [Abelian C] [Abelian D]

/-- The cone has no cohomology below q, so the pushforward is monic in degree q. -/
lemma lowMono (G : DerivedCategory.Plus C ⥤ DerivedCategory.Plus D)
    [G.CommShift ℤ] [G.IsTriangulated]
    (hg : ∀ (X : DerivedCategory.Plus C) (n : ℤ), X.IsGE n → (G.obj X).IsGE n)
    {X Y : DerivedCategory.Plus C} [X.IsGE 0] [X.IsLE 0] [Y.IsGE 0]
    (f : X ⟶ Y) (q : ℕ) (hq : 0 < q)
    (hf : ∀ i : ℕ, i < q → IsIso ((homologyFunctor C i).map f)) :
    Mono ((homologyFunctor D q).map (G.map f)) := by
  obtain ⟨Z, g, h, ht⟩ := distinguished_cocone_triangle f
  let H := homologyFunctor C 0
  have hi (i : ℤ) (il : i < q) : IsIso ((H.shift i).map f) := by
    by_cases hn : i < 0
    · exact (isZero_homology_of_isGE X 0 i hn).isIso
        (isZero_homology_of_isGE Y 0 i hn) _
    obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ i by omega)
    exact hf j (by omega)
  have hz : Z.IsGE q := by
    rw [← isGE_ι_obj_iff, DerivedCategory.isGE_iff]
    intro i il
    apply (H.homologySequence_exact₃ _ ht i _ rfl).isZero_X₂_iff.mpr
    refine ⟨(H.homologySequence_epi_shift_map_mor₁_iff _ ht i).mp (by have := hi i il; exact inferInstanceAs (Epi ((H.shift i).map f))),
      (H.homologySequence_mono_shift_map_mor₁_iff _ ht i _ rfl).mp ?_⟩
    change Mono ((H.shift (i+1)).map f)
    by_cases he : i+1 < q
    · have := hi _ he; infer_instance
    exact (isZero_homology_of_isLE X 0 (i+1) (by omega)).mono _
  have ht' := G.map_distinguished _ ht
  exact ((homologyFunctor D 0).homologySequence_mono_shift_map_mor₁_iff _ ht'
    (q-1) q (by omega)).mpr (by
      have := hg Z q hz
      exact (isZero_homology_of_isGE (G.obj Z) q (q-1) (by omega)).eq_of_src _ _)
end

section
variable {C D : Type (u+1)} [Category.{u+1} C] [Category.{u+1} D] [Abelian C] [Abelian D]
    {A B : C ⥤ D} [B.Additive] (τ : A ⟶ B) (L : D ⥤ AddCommGrpCat.{u})
    [L.Additive] [PreservesFiniteLimits L]

/-- If both components vanish, the map to the direct sum kills the representative. -/
lemma detect {X Y Z : C} (f : X ⟶ Y) (g : X ⟶ Z)
    (h : Mono (cokernel.map (τ.app X) (τ.app (Y ⊞ Z)) _ _ (τ.naturality (biprod.lift f g)).symm))
    (x : L.obj (B.obj X)) (hx : L.map (cokernel.π (τ.app X)) x ≠ 0) :
    L.map (B.map f) x ≠ 0 ∨ L.map (B.map g) x ≠ 0 := by
  by_contra! hn
  let u := biprod.lift f g
  have e : u = f ≫ biprod.inl + g ≫ biprod.inr := by
    ext <;> simp [u, Preadditive.add_comp]
  have hu : L.map (B.map u) x = 0 := by
    rw [e, Functor.map_add, Functor.map_add, Functor.map_comp, Functor.map_comp,
      Functor.map_comp, Functor.map_comp]
    simp [hn.1, hn.2]
  let m := cokernel.map (τ.app X) (τ.app (Y ⊞ Z)) _ _ (τ.naturality u).symm
  have : Mono m := h
  apply hx
  apply (AddCommGrpCat.mono_iff_injective (L.map m)).mp (by infer_instance)
  rw [map_zero, ← AddCommGrpCat.comp_apply, ← L.map_comp]
  unfold m cokernel.map
  rw [cokernel.π_desc, L.map_comp, AddCommGrpCat.comp_apply, hu, map_zero]

lemma killedSum {X Y : C} (n : ℤ) (hx : n • 𝟙 X = 0) (hy : n • 𝟙 Y = 0) :
    n • 𝟙 (X ⊞ Y) = 0 := by
  apply biprod.hom_ext
  · rw [Preadditive.zsmul_comp, Category.id_comp, ← Category.comp_id (biprod.fst : X ⊞ Y ⟶ X),
      ← Preadditive.comp_zsmul, hx, comp_zero, zero_comp]
  · rw [Preadditive.zsmul_comp, Category.id_comp, ← Category.comp_id (biprod.snd : X ⊞ Y ⟶ Y),
      ← Preadditive.comp_zsmul, hy, comp_zero, zero_comp]
end

section
variable {C : Type (u+1)} [Category.{u+1} C] [Abelian C]
  (L : C ⥤ AddCommGrpCat.{u}) [PreservesFiniteLimits L]

lemma nonzero {X Y Z A B : C} {f : X ⟶ Y} {r : X ⟶ Z} {b : Y ⟶ B} [Mono b]
    {a : Z ⟶ B} {w : A ⟶ Z} (hw : w ≫ a = 0) (he : r ≫ a = f ≫ b)
    (x : L.obj X) (hx : L.map f x ≠ 0) :
    L.map (r ≫ cokernel.π w) x ≠ 0 := by
  intro hz
  apply hx
  apply (AddCommGrpCat.mono_iff_injective (L.map b)).mp (by infer_instance)
  rw [map_zero, ← AddCommGrpCat.comp_apply, ← L.map_comp, ← he,
    ← cokernel.π_desc w a hw, ← Category.assoc, L.map_comp, AddCommGrpCat.comp_apply,
    hz, map_zero]
end

variable {c : continuousChange.{u}} (s : System AddCommGrpCat.{u} c)
  {V S U T O Z : Scheme.{u}} (p : V ⟶ S) (b : U ⟶ S) (g : T ⟶ U) (j : O ⟶ T)

open EtaImages (Geom)

/-- A geometric point above j x detects monicity there by the inverse image formula. -/
lemma pointMono {F G : AbSheaf T} (f : F ⟶ G)
    (h : Mono ((inverseImage AddCommGrpCat.{u} j).map f)) (x : O) :
    ∃ v : Geom T, j x ∈ Set.range v.pt ∧ Mono ((stalkAb v.pt).map f) := by
  let K := AlgebraicClosure (O.residueField x)
  let t : Point O K := Spec.map (CommRingCat.ofHom (algebraMap (O.residueField x) K)) ≫
    O.fromSpecResidueField x
  refine ⟨⟨K, t ≫ j⟩, ⟨default, ?_⟩, ?_⟩
  · rw [Scheme.Hom.comp_apply]
    exact congrArg j (O.fromSpecResidueField_apply x _)
  let a := EtaImages.inverseFiber AddCommGrpCat.{u} j t
  change Mono ((stalkAb (t ≫ j)).map f)
  have : Mono (a.inv.app F ≫ (inverseImage AddCommGrpCat.{u} j ⋙ stalkAb t).map f) :=
    inferInstanceAs (Mono (a.inv.app F ≫ (stalkAb t).map ((inverseImage AddCommGrpCat.{u} j).map f)))
  exact mono_of_mono_fac (a.inv.naturality f)

lemma pairMono (i : Z ⟶ T) (hc : Set.range i = (Set.range j)ᶜ)
    {F G H : AbSheaf T} (f : F ⟶ G) (r : F ⟶ H)
    (hf : Mono ((inverseImage AddCommGrpCat.{u} j).map f))
    (hr : Mono ((inverseImage AddCommGrpCat.{u} i).map r)) :
    Mono (biprod.lift f r) := by
  let u := biprod.lift f r
  have pt (x : T) : ∃ v : Geom T, x ∈ Set.range v.pt ∧ Mono ((stalkAb v.pt).map u) := by
    by_cases hx : x ∈ Set.range j
    · obtain ⟨y,rfl⟩ := hx
      apply pointMono j u _ y
      exact mono_of_mono_fac ((Functor.map_comp (inverseImage AddCommGrpCat.{u} j) u biprod.fst).symm.trans
        (congrArg (inverseImage AddCommGrpCat.{u} j).map (biprod.lift_fst f r)))
    have hy : x ∈ Set.range i := by rw [hc]; exact hx
    obtain ⟨y,rfl⟩ := hy
    apply pointMono i u _ y
    exact mono_of_mono_fac ((Functor.map_comp (inverseImage AddCommGrpCat.{u} i) u biprod.snd).symm.trans
        (congrArg (inverseImage AddCommGrpCat.{u} i).map (biprod.lift_snd f r)))
  choose v hv hm using pt
  have hcov : (⋃ x, Set.range (v x).pt) = Set.univ :=
    Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ⟨x, hv x⟩
  have h : JointlyReflectIsomorphisms (fun x => stalkAb (v x).pt) :=
    ⟨fun a ha => (EtaStalk.isoAbFamily T (fun x => (v x).K) (fun x => (v x).pt) hcov a).mpr ha⟩
  exact h.mono u

lemma adjMono {F : AbSheaf T} {M : AbSheaf O}
    (u : (inverseImage AddCommGrpCat.{u} j).obj F ⟶ M) [Mono u] :
    Mono ((inverseImage AddCommGrpCat.{u} j).map ((s.adj j).homEquiv _ _ u)) := by
  exact mono_of_mono_fac (show (inverseImage AddCommGrpCat.{u} j).map
    ((s.adj j).homEquiv _ _ u) ≫ (s.adj j).counit.app M = u from
      ((s.adj j).homEquiv F M).symm_apply_apply u)
lemma middle {C : Type*} [Category* C] {A B D E F : C}
    {a : A ⟶ B} {b : B ⟶ F} {i : A ⟶ D} {f : D ⟶ E} {j : E ⟶ F}
    (h : a ≫ b = (i ≫ f) ≫ j) [IsIso a] [IsIso b] [IsIso i] [IsIso j] : IsIso f := by
  have he : f = inv i ≫ (a ≫ b) ≫ inv j := by rw [h]; simp
  rw [he]
  infer_instance

lemma viaNatIso {C D : Type*} [Category* C] [Category* D] {A B : C ⥤ D}
    (a : A ≅ B) {X Y : C} (f : X ⟶ Y) [IsIso (B.map f)] : IsIso (A.map f) := by
  rw [(Iso.eq_comp_inv (a.app Y)).mpr (a.hom.naturality f)]
  infer_instance
section
variable {W X Y R : Scheme.{u}}
lemma pasteIso {a : W ⟶ O} {r : W ⟶ X} {m : X ⟶ T}
    {t : Y ⟶ W} {z : Y ⟶ R} {i : R ⟶ X}
    (h : a ≫ j = r ≫ m) (h' : t ≫ r = z ≫ i)
    (w : (t ≫ a) ≫ j = z ≫ i ≫ m)
    (M : AbSheaf O) (n : ℕ) [IsIso (s.bc h')]
    (hl : IsIso ((homologyFunctor _ (n : ℤ)).map
      ((s.pull i).map ((s.bc h).app (one M))))) :
    IsIso ((homologyFunctor _ (n : ℤ)).map ((s.bc w).app (one M))) := by
  have he := NatTrans.congr_app ((EtaDerived.rectangles s h'.symm h.symm w.symm).2) (one M)
  simp only [TwoSquare.vComp, TwoSquare.whiskerLeft, TwoSquare.whiskerRight,
    NatTrans.comp_app, Functor.associator_hom_app, Functor.associator_inv_app,
    Category.id_comp, Category.comp_id, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.comp_obj] at he
  have he' := congrArg (homologyFunctor _ (n : ℤ)).map he
  simp only [Functor.map_comp] at he'
  exact middle he'

lemma acyclicRow (M : AbSheaf O)
    (hz : ∀ i : ℕ, 0 < i → IsZero ((Rq (A := AddCommGrpCat.{u}) c j i).obj M)) :
    IsIso (row s j M) := by
  let Y := (push AddCommGrpCat.{u} c j).obj (one M)
  have hY : Y.IsGE 0 := EtaLowEdge.pushGE s j (one M) 0 inferInstance
  have hY' : Y.IsLE 0 := by
    rw [← isLE_ι_obj_iff, DerivedCategory.isLE_iff]
    intro i hi
    obtain ⟨k,rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ i by omega)
    exact hz k (by omega)
  have := EtaLowEdge.truncIso (row s j M) (EtaLowEdge.rowBij s j M)
  rw [← TStructure.t.liftTruncLE_ι (row s j M) 0]
  infer_instance
end

lemma transport {W X R : Scheme.{u}} {a : W ⟶ O} {r : W ⟶ X} {m : X ⟶ T}
    {z : W ⟶ R} {i : R ⟶ X} {e' : R ⟶ T}
    (h : a ≫ j = r ≫ m) (h' : 𝟙 W ≫ r = z ≫ i)
    (w : a ≫ j = z ≫ e') (he : i ≫ m = e')
    (M : AbSheaf O) (n : ℕ) [IsIso (s.bc h')]
    (hl : IsIso ((homologyFunctor _ (n : ℤ)).map
      ((s.pull i).map ((s.bc h).app (one M))))) :
    IsIso ((homologyFunctor _ (n : ℤ)).map ((s.bc w).app (one M))) := by
  subst e'
  have u : (𝟙 W ≫ a) ≫ j = z ≫ i ≫ m := by rw [Category.id_comp, w]
  have H := pasteIso s j h h' u M n hl
  have carry (a' : W ⟶ O) (eq : a' = a) (w' : a' ≫ j = z ≫ i ≫ m)
      (t : IsIso ((homologyFunctor _ (n : ℤ)).map ((s.bc w').app (one M)))) :
      IsIso ((homologyFunctor _ (n : ℤ)).map ((s.bc w).app (one M))) := by
    subst a'; exact t
  exact carry _ (Category.id_comp _) u H

/-- Transport lower comparison across the canonical identification of the two base changes. -/
lemma topLower [QuasiCompact j] [QuasiSeparated j] (n : ℤ) (q : ℕ)
    (low : lower s p n q) (M : AbSheaf O) (hm : n • 𝟙 M = 0) (t : ℕ) (ht : t < q) :
    IsIso ((homologyFunctor _ (t : ℤ)).map ((s.bc (top p b g j)).app (one M))) := by
  let i := (align p b g).hom
  let r := pullback.snd j (vertical p (g ≫ b))
  have he : i ≫ vertical p (g ≫ b) = e p b g := IsPullback.isoPullback_hom_snd _
  have h' : 𝟙 _ ≫ r = d p b g j ≫ i := by simp [d, i, r]
  have hp : IsPullback (𝟙 _) (d p b g j) r i := IsPullback.of_horiz_isIso ⟨h'⟩
  have hs : IsIso (s.bc h') := EtaSlice.derivedSquare hp _ c s EtaImages.groups.2
  have h : l p b g j ≫ j = r ≫ vertical p (g ≫ b) := pullback.condition
  have hl : IsIso ((homologyFunctor _ (t : ℤ)).map ((s.bc h).app (one M))) :=
    low (g ≫ b) j M hm t ht
  refine transport s j h h' (top p b g j) he M t ?_
  have hi : IsIso (((homologyFunctor _ (t : ℤ)) ⋙ inverseImage AddCommGrpCat.{u} i).map
      ((s.bc h).app (one M))) := by
    rw [Functor.comp_map]
    infer_instance
  exact viaNatIso (EtaSlice.pullIso _ c s i t) _

def bridge (M : AbSheaf O) :=
  (push AddCommGrpCat.{u} c (k p b g)).map
    ((s.pull (e p b g)).map (row s j M) ≫ (s.bc (top p b g j)).app (one M)) ≫
    (s.comp (d p b g j) (k p b g) _ rfl).hom.app _

lemma factor {F : AbSheaf T} {M : AbSheaf O}
    (f : F ⟶ (direct AddCommGrpCat.{u} c j).obj M) (q : ℕ) :
    (homologyFunctor _ (q : ℤ)).map (restrictD s p b g j f) =
      (GeoVolumeTwo.Etale.Pieces.target (comparisonAt s p b g q)).map f ≫
      (homologyFunctor _ (q : ℤ)).map (bridge s p b g j M) := by
  unfold restrictD bridge
  simp only [GeoVolumeTwo.Etale.Pieces.target, comparisonAt, Functor.comp_map, Functor.map_comp, Category.assoc]

lemma naturalD {F : AbSheaf T} {M N : AbSheaf O}
    (f : F ⟶ (direct AddCommGrpCat.{u} c j).obj M) (u : M ⟶ N) :
    restrictD s p b g j (f ≫ (direct AddCommGrpCat.{u} c j).map u) =
    restrictD s p b g j f ≫
      (push AddCommGrpCat.{u} c (d p b g j ≫ k p b g)).map
        ((s.pull (l p b g j)).map ((singleFunctor _ 0).map u)) := by
  have h := (s.bc (top p b g j)).naturality ((singleFunctor _ 0).map u)
  have h' := (s.comp (d p b g j) (k p b g) _ rfl).hom.naturality
    ((s.pull (l p b g j)).map ((singleFunctor _ 0).map u))
  dsimp only [Functor.comp_map, Functor.comp_obj] at h h'
  unfold restrictD
  simp only [Functor.map_comp (singleFunctor _ 0), Category.assoc, EtaLowEdge.rowNat,
    Functor.map_comp (s.pull (e p b g)), h]
  simp only [Functor.map_comp, Category.assoc, h']

/-- For acyclic coefficients, the upper comparison gives a monic degree-q edge after pushforward. -/
lemma monoBridge [QuasiCompact j] [QuasiSeparated j] (n : ℤ) (q : ℕ)
    (hq : 0 < q) (low : lower s p n q) (M : AbSheaf O) (hm : n • 𝟙 M = 0)
    (hz : ∀ i : ℕ, 0 < i → IsZero ((Rq (A := AddCommGrpCat.{u}) c j i).obj M)) :
    Mono ((homologyFunctor _ (q : ℤ)).map (bridge s p b g j M)) := by
  have hr := acyclicRow s j M hz
  let D := (direct AddCommGrpCat.{u} c j).obj M
  let X := (s.pull (e p b g)).obj (one D)
  have hX : X.IsGE 0 := TStructure.t.isGE_of_iso (pullOne s (e p b g) D).symm 0
  have hX' : X.IsLE 0 := TStructure.t.isLE_of_iso (pullOne s (e p b g) D).symm 0
  have hM : ((s.pull (l p b g j)).obj (one M)).IsGE 0 :=
    TStructure.t.isGE_of_iso (pullOne s (l p b g j) M).symm 0
  have hY : ((s.pull (l p b g j) ⋙ push AddCommGrpCat.{u} c (d p b g j)).obj (one M)).IsGE 0 :=
    EtaLowEdge.pushGE s (d p b g j) _ 0 hM
  let r := (s.pull (e p b g)).map (row s j M) ≫ (s.bc (top p b g j)).app (one M)
  have hl (i : ℕ) (hi : i < q) : IsIso ((homologyFunctor _ (i : ℤ)).map r) := by
    have := topLower s p b g j n q low M hm i hi
    unfold r
    rw [Functor.map_comp]
    infer_instance
  have := lowMono (push AddCommGrpCat.{u} c (k p b g)) (EtaLowEdge.pushGE s (k p b g))
    r q hq hl
  unfold bridge
  rw [Functor.map_comp]
  infer_instance

/-- The restriction of representatives descends to the comparison cokernel. -/
lemma descends {F : AbSheaf T} {M : AbSheaf O}
    (f : F ⟶ (direct AddCommGrpCat.{u} c j).obj M) (q : ℕ) :
    mate s p b g q F ≫ (homologyFunctor _ (q : ℤ)).map (restrictD s p b g j f) ≫
      cokernel.π (onPiece s p b g j q M) = 0 := by
  let v : e p b g ≫ g = k p b g ≫ vertical p b := pullback.condition
  let t := (singleFunctor _ 0).map f ≫ row s j M
  have hp := NatTrans.congr_app ((EtaDerived.rectangles s (top p b g j) v
    (outer p b g j)).1) (one M)
  simp only [TwoSquare.hComp, TwoSquare.whiskerTop, TwoSquare.whiskerBottom,
    NatTrans.comp_app, Functor.associator_hom_app, Functor.associator_inv_app,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, Category.id_comp, Category.comp_id,
    Functor.comp_obj] at hp
  have hn := (s.bc v).naturality t
  dsimp only [Functor.comp_map, Functor.comp_obj] at hn
  have he : (s.bc v).app (one F) ≫ restrictD s p b g j f =
      (s.pull (vertical p b)).map ((push AddCommGrpCat.{u} c g).map t) ≫
      (s.pull (vertical p b)).map ((s.comp j g _ rfl).hom.app (one M)) ≫
      (s.bc (outer p b g j)).app (one M) := by
    unfold restrictD
    simp only [Functor.map_comp (push _ _ (k p b g)), Category.assoc]
    rw [← Category.assoc
      ((s.bc v).app (one F)), ← hn]
    simp only [Category.assoc]
    rw [← Category.assoc ((s.bc v).app _), hp]
    simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  let H := homologyFunctor (AbSheaf (pullback p b)) (q : ℤ)
  change H.map ((s.bc v).app (one F)) ≫ H.map _ ≫ _ = _
  rw [← Category.assoc, ← H.map_comp, he, H.map_comp, H.map_comp]
  simp only [Category.assoc]
  unfold onPiece
  rw [cokernel.condition, comp_zero, comp_zero]
lemma killedMap {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
    (G : C ⥤ D) [G.Additive] (X : C) (n : ℤ) (h : n • 𝟙 X = 0) :
    n • 𝟙 (G.obj X) = 0 := by
  rw [← G.map_id, ← G.map_zsmul, h, G.map_zero]

def acyclic (c : continuousChange.{u}) (M : AbSheaf O) : Prop :=
  ∀ {X : Scheme.{u}} (f : O ⟶ X) (i : ℕ), 0 < i →
    IsZero ((Rq (A := AddCommGrpCat.{u}) c f i).obj M)

lemma enough (c : continuousChange.{u}) (n : ℤ) (X : AbSheaf O) (h : n • 𝟙 X = 0) :
    ∃ (M : AbSheaf O) (u : X ⟶ M), Mono u ∧ n • 𝟙 M = 0 ∧ acyclic c M := by
  obtain ⟨P, rfl⟩ := EtaObstruction.liftCoefficients X n h
  let I := Injective.under P
  let R := cyclicCoefficients O n.natAbs
  exact ⟨(drop R O).obj I, (drop R O).map (Injective.ι P),
    inferInstanceAs (Mono ((drop R O).map (Injective.ι P))), EtaObstruction.dropKilled n I,
    fun {_} f i hi => EtaForget.pushAcyclic R I c f i hi⟩

lemma outZero (M : AbSheaf O) (ha : acyclic c M) (q : ℕ) (hq : 0 < q) :
    IsZero ((homologyFunctor _ (q : ℤ)).obj
      ((s.pull (vertical p b)).obj ((push AddCommGrpCat.{u} c (j ≫ g)).obj (one M)))) := by
  have := s.add (vertical p b)
  exact ((inverseImage AddCommGrpCat.{u} (vertical p b)).map_isZero
    (ha (j ≫ g) q hq)).of_iso ((EtaObstruction.sourceIso s p b (j ≫ g) q).app M)

/-- Every stalk class used in the statement admits a representative. -/
lemma representative {Ω : Type u} [Field Ω] [IsSepClosed Ω] (v : Point T Ω)
    {X Y : AbSheaf T} (f : X ⟶ Y) (y : (stalkAb v).obj (cokernel f)) :
    ∃ x, (stalkAb v).map (cokernel.π f) x = y :=
  (AddCommGrpCat.epi_iff_surjective _).mp (by infer_instance) y

/-- Survival with enlarged coefficients implies survival with the original inverse image. -/
lemma toPiece [QuasiCompact j] [QuasiSeparated j] (n : ℤ) (q : ℕ)
    (hq : 0 < q) (low : lower s p n q) (F : AbSheaf T)
    (M : AbSheaf O) (hm : n • 𝟙 M = 0) (ha : acyclic c M)
    (u : (inverseImage AddCommGrpCat.{u} j).obj F ⟶ M)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (v : Point (pullback p b) Ω)
    (x : (stalkAb v).obj ((GeoVolumeTwo.Etale.Pieces.target (comparisonAt s p b g q)).obj F))
    (hx : (stalkAb v).map ((GeoVolumeTwo.Etale.Pieces.target (comparisonAt s p b g q)).map
      ((s.adj j).homEquiv _ _ u)) x ≠ 0) :
    survives s p b g j q F v x := by
  let H := homologyFunctor (AbSheaf (pullback p b)) (q : ℤ)
  let P := (inverseImage AddCommGrpCat.{u} j).obj F
  let t := (singleFunctor (AbSheaf O) 0).map u
  let A := push AddCommGrpCat.{u} c (j ≫ g) ⋙ s.pull (vertical p b)
  let B := s.pull (l p b g j) ⋙ push AddCommGrpCat.{u} c (d p b g j ≫ k p b g)
  have hz : onPiece s p b g j q P ≫ H.map (B.map t) = 0 := by
    unfold onPiece
    rw [← H.map_comp, ← (s.bc (outer p b g j)).naturality t, H.map_comp]
    have h0 : H.map (A.map t) = 0 := (outZero s p b g j M ha q hq).eq_of_tgt _ _
    rw [h0, zero_comp]
  have he : H.map (restrictD s p b g j ((s.adj j).unit.app F)) ≫ H.map (B.map t) =
      (GeoVolumeTwo.Etale.Pieces.target (comparisonAt s p b g q)).map
        ((s.adj j).homEquiv _ _ u) ≫ H.map (bridge s p b g j M) := by
    rw [← H.map_comp, ← factor]
    exact congrArg H.map (naturalD s p b g j ((s.adj j).unit.app F) u).symm
  have := monoBridge s p b g j n q hq low M hm (ha j)
  exact nonzero (stalkAb v) hz he x hx

theorem result : Specs.GeoVolumeTwo.EtaSurvivalPieces.result.{u} := by
  intro c s V S p n q hq low U T O Z b g _ _ j _ _ i _ hc F hF Ω _ _ v x hx
  have := s.add j
  have := s.add i
  obtain ⟨M,u,hu,hm,am⟩ := enough c n _ (killedMap (inverseImage AddCommGrpCat.{u} j) F n hF)
  obtain ⟨N,w,hw,hn,an⟩ := enough c n _ (killedMap (inverseImage AddCommGrpCat.{u} i) F n hF)
  let f := (s.adj j).homEquiv _ _ u
  let r := (s.adj i).homEquiv _ _ w
  have hmono := pairMono j i hc f r (adjMono s j u) (adjMono s i w)
  have hsum := killedSum n (killedMap (direct AddCommGrpCat.{u} c j) M n hm)
    (killedMap (direct AddCommGrpCat.{u} c i) N n hn)
  have hd := (EtaObstruction.result s p n q hq low b g).2 F _ (biprod.lift f r) hF hsum
  have := EtaDerived.additiveLex (stalkAb v)
  rcases detect (comparisonAt s p b g q) (stalkAb v) f r hd x hx with hy | hy
  · exact Or.inl (toPiece s p b g j n q hq low F M hm am u v x hy)
  · exact Or.inr (toPiece s p b g i n q hq low F N hn an w v x hy)

end GeoVolumeTwo.EtaSurvivalPieces
