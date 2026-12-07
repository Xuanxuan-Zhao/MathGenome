import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.DerivedSheafHomCochainConeTriangles

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Pretriangulated CategoryTheory.Pretriangulated.Opposite
open CategoryTheory.Preadditive CochainComplex.HomComplex CochainComplex.mappingCone
open Specs.SchemeFoundations.DerivedSheafHomCochains
open _root_.SchemeFoundations.LineBundleSpecs (internalHom)

universe u

namespace SchemeFoundations.DerivedSheafHom.CochainConeTriangles

open Specs.SchemeFoundations.DerivedSheafHomCochainConeTriangles (MapLaws ConeTriangles)

abbrev firstConeImage :=
  @Specs.SchemeFoundations.DerivedSheafHomCochainConeTriangles.firstConeImage

abbrev secondConeImage :=
  @Specs.SchemeFoundations.DerivedSheafHomCochainConeTriangles.secondConeImage

variable {X : Scheme.{u}}

private theorem signedDegree_ext {H : InternalMaps.{u}} (S : SignedModel H)
    (A B : Complex X) {r : ℤ} {P : X.Modules}
    {f g : P ⟶ (totalObj S A B).X r}
    (h : ∀ t : Triplet r, f ≫ S.π A B t = g ≫ S.π A B t) : f = g := by
  rw [← cancel_mono (S.degreeIso A B r).hom]
  apply Pi.hom_ext
  intro t
  simpa only [Category.assoc] using h t

private theorem signedMap_π {H : InternalMaps.{u}} (S : SignedModel H)
    {A B A' B' : Complex X} (f : A' ⟶ A) (g : B ⟶ B') (r : ℤ) (t : Triplet r) :
    (totalMap S f g).f r ≫ S.π A' B' t = S.π A B t ≫ H.map (f.f t.p) (g.f t.q) :=
  S.map_degree f g r t

private theorem rightShift_π {H : InternalMaps.{u}} {S : SignedModel H}
    (sh : ShiftComparisons S) (A B : Complex X) (a r : ℤ) (t : Triplet r) :
    (sh.right A B a).hom.f r ≫ S.π A (B⟦a⟧) t =
      S.π A B (r := r + a) ⟨t.p, t.q + a, by have := t.hpq; omega⟩ ≫ H.map (𝟙 _) (𝟙 _) := by
  exact (sh.right_component A B a r t).trans (by
    rw [show ((totalObj S A B).shiftFunctorObjXIso a r (r + a) rfl).hom = 𝟙 _ from rfl,
      show (B.shiftFunctorObjXIso a t.q (t.q + a) rfl).inv = 𝟙 _ from rfl, Category.id_comp])

private theorem triangleMor₃_f {B C : Complex X} (f : B ⟶ C) (r : ℤ) :
    (triangle f).mor₃.f r = -(fst f).1.v r (r + 1) rfl := by
  change ((Cocycle.homOf ((-fst f).rightShift 1 0 (zero_add 1))).f r) = _
  rw [← Cochain.ofHom_v (Cocycle.homOf ((-fst f).rightShift 1 0 (zero_add 1))) r]
  rw [Cocycle.cochain_ofHom_homOf_eq_coe]
  simp [Cocycle.rightShift, Cochain.rightShift_v _ 1 0 (zero_add 1) r r (add_zero r) (r + 1) rfl]

private theorem internalCone_post_ext {H : InternalMaps.{u}} (laws : MapLaws H) {A P : X.Modules}
    {B C : Complex X} (f : B ⟶ C) (i : ℤ)
    {m n : P ⟶ internalHom A ((CochainComplex.mappingCone f).X i)}
    (h₁ : m ≫ H.map (𝟙 A) ((fst f).1.v i (i + 1) rfl) =
      n ≫ H.map (𝟙 A) ((fst f).1.v i (i + 1) rfl))
    (h₂ : m ≫ H.map (𝟙 A) ((snd f).v i i (add_zero i)) =
      n ≫ H.map (𝟙 A) ((snd f).v i i (add_zero i))) : m = n := by
  let pr₁ := (fst f).1.v i (i + 1) rfl
  let pr₂ := (snd f).v i i (add_zero i)
  let ι₁ := (inl f).v (i + 1) i (by omega)
  let ι₂ := (inr f).f i
  have he : pr₁ ≫ ι₁ + pr₂ ≫ ι₂ = 𝟙 _ := by
    apply ext_to f i (i + 1) rfl
    · simp [pr₁, pr₂, ι₁, ι₂, Preadditive.add_comp, Category.assoc]
    · simp [pr₁, pr₂, ι₁, ι₂, Preadditive.add_comp, Category.assoc]
  have he' : H.map (𝟙 A) pr₁ ≫ H.map (𝟙 A) ι₁ +
      H.map (𝟙 A) pr₂ ≫ H.map (𝟙 A) ι₂ = 𝟙 _ := by
    rw [laws.map_comp, laws.map_comp, Category.comp_id, ← laws.map_add_right, he, laws.map_id]
  rw [← Category.comp_id m, ← Category.comp_id n, ← he', Preadditive.comp_add,
    Preadditive.comp_add, ← Category.assoc m, ← Category.assoc m, h₁, h₂,
    Category.assoc, Category.assoc]

/-- Signed internal Hom in the coefficient variable sends the cone triangle
to the triangle with the chosen right-shift boundary. -/
def secondCochainConeTriangle {H : InternalMaps.{u}} {S : SignedModel H}
    (laws : MapLaws H) (sh : ShiftComparisons S) (cone : ConeComparisons S)
    (A : Complex X) {B C : Complex X} (f : B ⟶ C) :
    triangle (totalMap S (𝟙 A) f) ≅ secondConeImage sh A f := by
  let g := totalMap S (𝟙 A) f
  refine Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (cone.right A f) ?_ ?_ ?_
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · change inr g ≫ (cone.right A f).hom = 𝟙 _ ≫ totalMap S (𝟙 A) (inr f)
    rw [Category.id_comp]
    apply HomologicalComplex.Hom.ext
    funext r
    apply signedDegree_ext S A (CochainComplex.mappingCone f)
    intro t
    apply internalCone_post_ext laws f t.q
    · change (((inr g).f r ≫ (cone.right A f).hom.f r) ≫ S.π A _ t) ≫
        H.map (𝟙 _) ((fst f).1.v t.q (t.q + 1) rfl) =
        ((totalMap S (𝟙 A) (inr f)).f r ≫ S.π A _ t) ≫
          H.map (𝟙 _) ((fst f).1.v t.q (t.q + 1) rfl)
      rw [Category.assoc, Category.assoc, cone.right_fst A f r t, ← Category.assoc,
        inr_f_fst_v, zero_comp, signedMap_π S (𝟙 A) (inr f) r t,
        Category.assoc, laws.map_comp, inr_f_fst_v, laws.map_zero_right, comp_zero]
    · change (((inr g).f r ≫ (cone.right A f).hom.f r) ≫ S.π A _ t) ≫
        H.map (𝟙 _) ((snd f).v t.q t.q (add_zero _)) =
        ((totalMap S (𝟙 A) (inr f)).f r ≫ S.π A _ t) ≫
          H.map (𝟙 _) ((snd f).v t.q t.q (add_zero _))
      rw [Category.assoc, Category.assoc, cone.right_snd A f r t, ← Category.assoc,
        inr_f_snd_v, Category.id_comp, signedMap_π S (𝟙 A) (inr f) r t,
        Category.assoc, laws.map_comp, inr_f_snd_v, HomologicalComplex.id_f,
        Category.comp_id, laws.map_id, Category.comp_id]
  · change (triangle g).mor₃ ≫ (shiftFunctor (Complex X) 1).map (𝟙 _) =
      (cone.right A f).hom ≫ totalMap S (𝟙 A) (triangle f).mor₃ ≫ (sh.right A B 1).inv
    rw [CategoryTheory.Functor.map_id, Category.comp_id, ← cancel_mono (sh.right A B 1).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    apply HomologicalComplex.Hom.ext
    funext r
    apply signedDegree_ext S A (B⟦(1 : ℤ)⟧)
    intro t
    let δf : CochainComplex.mappingCone f ⟶ B⟦(1 : ℤ)⟧ := (triangle f).mor₃
    let δg : CochainComplex.mappingCone g ⟶ (totalObj S A B)⟦(1 : ℤ)⟧ := (triangle g).mor₃
    change (δg.f r ≫ (sh.right A B 1).hom.f r) ≫ S.π A (B⟦(1 : ℤ)⟧) t =
      ((cone.right A f).hom.f r ≫ (totalMap S (𝟙 A) δf).f r) ≫ S.π A (B⟦(1 : ℤ)⟧) t
    have hδf : δf.f t.q = -(fst f).1.v t.q (t.q + 1) rfl := triangleMor₃_f f t.q
    have hδg : δg.f r = -(fst g).1.v r (r + 1) rfl := triangleMor₃_f g r
    rw [Category.assoc, Category.assoc, rightShift_π sh A B 1 r t,
      signedMap_π S (𝟙 A) δf r t, HomologicalComplex.id_f, hδf, hδg,
      laws.map_id, Category.comp_id, laws.map_neg_right, comp_neg, comp_neg,
      neg_comp, cone.right_fst A f r t]

/-- At a fixed degree, the cancellation of two opposite shifts is the
canonical transport of the degree along the sum of the indices. -/
private theorem shiftCancel_hom_f (K : Complex X) (a b : ℤ) (hab : a + b = 0)
    (r : ℤ) :
    ((shiftFunctorCompIsoId (Complex X) a b hab).hom.app K).f r =
      (K.XIsoOfEq (show r + b + a = r by omega)).hom := by
  simp only [shiftFunctorCompIsoId, Iso.trans_hom, Iso.symm_hom,
    NatTrans.comp_app, HomologicalComplex.comp_f, CochainComplex.shiftFunctorAdd'_inv_app_f',
    CochainComplex.shiftFunctorZero_hom_app_f, HomologicalComplex.XIsoOfEq_hom_comp_XIsoOfEq_hom]

private theorem triangleBoundary_shift_f {A B : Complex X} (f : A ⟶ B) (r : ℤ) :
    (((triangle f).mor₃⟦(-1 : ℤ)⟧') ≫
        (shiftFunctorCompIsoId (Complex X) (1 : ℤ) (-1) (by decide)).hom.app A).f r =
      -(fst f).1.v (r + -1) r (by omega) := by
  rw [HomologicalComplex.comp_f, CochainComplex.shiftFunctor_map_f',
    shiftCancel_hom_f, triangleMor₃_f, neg_comp, Cochain.v_comp_XIsoOfEq_hom]

private theorem invRotate_first_f {A B : Complex X} (f : A ⟶ B) (r : ℤ) :
    (triangle f).invRotate.mor₁.f r = (fst f).1.v (r + -1) r (by omega) := by
  let d := (triangle f).mor₃⟦(-1 : ℤ)⟧'
  let c := (shiftFunctorCompIsoId (Complex X) (1 : ℤ) (-1) (by decide)).hom.app A
  have h : (-(d ≫ c)).f r = (fst f).1.v (r + -1) r (by omega) := by
    rw [HomologicalComplex.neg_f_apply]
    exact (congrArg Neg.neg (triangleBoundary_shift_f f r)).trans (neg_neg _)
  simpa only [Triangle.invRotate_mor₁, triangle_obj₁, triangle_obj₃,
    Triangle.invRotate_obj₁, Triangle.invRotate_obj₂, d, c] using h

/-- The third arrow of the opposite triangle, viewed before taking the opposite. -/
private abbrev oppositeBoundary {A B : Complex X} (f : A ⟶ B) :
    (CochainComplex.mappingCone f)⟦(-1 : ℤ)⟧ ⟶ A :=
  ((triangleOpEquivalence (Complex X)).functor.obj (op (triangle f))).mor₃.unop

set_option maxHeartbeats 650000 in
private theorem oppositeBoundary_eq {A B : Complex X} (f : A ⟶ B) :
    oppositeBoundary f = (triangle f).mor₃⟦(-1 : ℤ)⟧' ≫
        (shiftFunctorCompIsoId (Complex X) (1 : ℤ) (-1) (by decide)).hom.app A := by
  let δ := (triangle f).mor₃
  have hshift : (shiftFunctor (Complex X)ᵒᵖ (1 : ℤ)).map δ.op =
      (δ⟦(-1 : ℤ)⟧').op := rfl
  have hcounit : (opShiftFunctorEquivalence (Complex X) 1).counitIso.inv.app (op A) =
      ((shiftFunctorCompIsoId (Complex X) (1 : ℤ) (-1) (by decide)).hom.app A).op := by
    rw [opShiftFunctorEquivalence_counitIso_inv_app (op A) 1 (-1) (by decide)]
    exact Category.comp_id _
  change (((opShiftFunctorEquivalence (Complex X) 1).counitIso.inv.app (op A)) ≫
    (shiftFunctor (Complex X)ᵒᵖ (1 : ℤ)).map δ.op).unop = _
  rw [hshift, hcounit]
  rfl

private theorem oppositeBoundary_f {A B : Complex X} (f : A ⟶ B) (r : ℤ) :
    (oppositeBoundary f).f r = -(fst f).1.v (r + -1) r (by omega) := by
  rw [oppositeBoundary_eq, triangleBoundary_shift_f]

@[reassoc]
private theorem cochain_v_transport {A B : Complex X} {n i i' j : ℤ}
    (z : Cochain A B n) (hi : i = i') (h : i' + n = j) :
    (A.XIsoOfEq hi).hom ≫ z.v i' j h = z.v i j (by rw [hi, h]) := by
  subst i'
  exact Category.id_comp _

private theorem leftCone_first_square {H : InternalMaps.{u}} {S : SignedModel H}
    (cone : ConeComparisons S) {A B : Complex X} (f : A ⟶ B) (C : Complex X) :
    totalMap S (inr f) (𝟙 C) =
      (cone.left f C).hom ≫ (triangle (totalMap S f (𝟙 C))).invRotate.mor₁ := by
  let g := totalMap S f (𝟙 C)
  apply HomologicalComplex.Hom.ext
  funext r
  apply signedDegree_ext S B C
  intro t
  rw [signedMap_π, HomologicalComplex.id_f, HomologicalComplex.comp_f, Category.assoc,
    invRotate_first_f g]
  have hc := cone.left_snd f C r t
  dsimp only at hc
  rw [CochainComplex.shiftFunctorObjXIso, cochain_v_transport_assoc] at hc
  simpa only [Category.assoc, g] using hc.symm


private theorem leftShiftInv_π {H : InternalMaps.{u}} {S : SignedModel H}
    (laws : MapLaws H) (sh : ShiftComparisons S) (A B : Complex X)
    (r : ℤ) (t : Triplet (r + 1)) (p : ℤ) (hp : t.p + 1 = p) :
    (sh.left A B (-1)).inv.f r ≫ S.π A B t =
      (r + 1).negOnePow •
        (S.π (A⟦(-1 : ℤ)⟧) B ⟨p, t.q, by have := t.hpq; omega⟩ ≫
          H.map (A.shiftFunctorObjXIso (-1) p t.p (by omega)).inv (𝟙 _)) := by
  let t' : Triplet r := ⟨p, t.q, by have := t.hpq; omega⟩
  let e := sh.left A B (-1)
  let x := A.shiftFunctorObjXIso (-1) p t.p (by omega)
  have he : ((-1 : ℤ) * r + ((-1 : ℤ) * (-1 - 1)) / 2).negOnePow =
      (r + 1).negOnePow := by
    rw [show (-1 : ℤ) * r + (-1 * (-1 - 1)) / 2 = 1 - r by omega,
      Int.negOnePow_sub, Int.negOnePow_succ, Int.negOnePow_one, neg_mul, one_mul]
  have transport {p₀ p₁ q : ℤ} (h : p₀ = p₁) (h₀ : p₀ + (r + 1) = q)
      (h₁ : p₁ + (r + 1) = q) :
      S.π A B ⟨p₀, q, h₀⟩ ≫ H.map (A.XIsoOfEq h).inv (𝟙 _) =
        S.π A B ⟨p₁, q, h₁⟩ := by
    subst p₁
    rw [HomologicalComplex.XIsoOfEq_rfl, Iso.refl_inv, laws.map_id, Category.comp_id]
  have hπ :
      e.hom.f r ≫ S.π (A⟦(-1 : ℤ)⟧) B t' ≫ H.map x.inv (𝟙 _) =
        (r + 1).negOnePow • S.π A B t := by
    rw [← Category.assoc, sh.left_component, he, Linear.units_smul_comp]
    simp only [Category.assoc, laws.map_comp, Category.comp_id]
    change (r + 1).negOnePow • ((𝟙 _) ≫ S.π A B
      ⟨p + (-1), t.q, by have := t.hpq; omega⟩ ≫
        H.map (x.inv ≫ 𝟙 _) (𝟙 _)) = _
    rw [Category.id_comp, Category.comp_id]
    exact congrArg ((r + 1).negOnePow • ·) (transport (by omega) _ t.hpq)
  change e.inv.f r ≫ S.π A B t =
    (r + 1).negOnePow • (S.π (A⟦(-1 : ℤ)⟧) B t' ≫ H.map x.inv (𝟙 _))
  rw [← cancel_epi (e.hom.f r), ← Category.assoc (e.hom.f r) (e.inv.f r),
    ← HomologicalComplex.comp_f, Iso.hom_inv_id, HomologicalComplex.id_f, Category.id_comp,
    Linear.comp_units_smul, hπ, smul_smul, Int.units_mul_self, one_smul]

private theorem oppositeBoundary_at {A B : Complex X} (f : A ⟶ B) (p q : ℤ)
    (h : p + 1 = q) :
    ((CochainComplex.mappingCone f).shiftFunctorObjXIso (-1) q p (by omega)).inv ≫
      (oppositeBoundary f).f q = -(fst f).1.v p q h := by
  rw [oppositeBoundary_f, comp_neg]
  exact congrArg Neg.neg (cochain_v_transport (fst f).1 (by omega) (by omega))

private theorem oppositeBoundary_shift_π {H : InternalMaps.{u}} {S : SignedModel H}
    (laws : MapLaws H) (sh : ShiftComparisons S) {A B : Complex X} (f : A ⟶ B)
    (C : Complex X) (r : ℤ) (t : Triplet (r + 1)) (p : ℤ) (hp : t.p + 1 = p)
    {D : X.Modules} (l : D ⟶ (CochainComplex.mappingCone f).X t.p) :
    (totalMap S (oppositeBoundary f) (𝟙 C)).f r ≫
        (sh.left (CochainComplex.mappingCone f) C (-1)).inv.f r ≫
          S.π (CochainComplex.mappingCone f) C t ≫ H.map l (𝟙 _) =
      (r + 1).negOnePow • (S.π A C ⟨p, t.q, by have := t.hpq; omega⟩ ≫
        H.map (l ≫ (-(fst f).1.v t.p p hp)) (𝟙 _)) := by
  rw [← Category.assoc ((sh.left (CochainComplex.mappingCone f) C (-1)).inv.f r)
      (S.π (CochainComplex.mappingCone f) C t), leftShiftInv_π laws sh _ _ r t p hp,
    Linear.units_smul_comp, Linear.comp_units_smul]
  let t' : Triplet r := ⟨p, t.q, by have := t.hpq; omega⟩
  rw [Category.assoc (S.π ((CochainComplex.mappingCone f)⟦(-1 : ℤ)⟧) C t')]
  rw [← Category.assoc ((totalMap S (oppositeBoundary f) (𝟙 C)).f r)
      (S.π ((CochainComplex.mappingCone f)⟦(-1 : ℤ)⟧) C t'),
    signedMap_π, HomologicalComplex.id_f]
  rw [Category.assoc _ (H.map ((oppositeBoundary f).f p) (𝟙 (C.X t.q))),
    ← Category.assoc (H.map ((oppositeBoundary f).f p) (𝟙 (C.X t.q))),
    laws.map_comp, Category.comp_id, laws.map_comp, Category.comp_id,
    Category.assoc, oppositeBoundary_at f _ _ hp]
  cases t
  rfl

private theorem signed_snd_transport {H : InternalMaps.{u}} {S : SignedModel H}
    {A B C : Complex X} (g : totalObj S B C ⟶ totalObj S A C) {i j p q : ℤ} (h : i = j)
    (hi : p + i = q) (hj : p + j = q) :
    ((CochainComplex.mappingCone g).XIsoOfEq h).hom ≫ (snd g).v j j (add_zero _) ≫
        S.π A C ⟨p, q, hj⟩ =
      (snd g).v i i (add_zero _) ≫ S.π A C ⟨p, q, hi⟩ := by
  subst j
  exact Category.id_comp _

private theorem leftCone_last_square {H : InternalMaps.{u}} {S : SignedModel H}
    (laws : MapLaws H) (sh : ShiftComparisons S) (cone : ConeComparisons S)
    {A B : Complex X} (f : A ⟶ B) (C : Complex X) :
    (firstConeImage sh f C).mor₃ ≫ (cone.left f C).hom⟦(1 : ℤ)⟧' =
      (triangle (totalMap S f (𝟙 C))).invRotate.mor₃ := by
  let g := totalMap S f (𝟙 C)
  let K := CochainComplex.mappingCone g
  let e := (shiftEquiv (Complex X) (1 : ℤ)).counitIso.app K
  change (totalMap S (oppositeBoundary f) (𝟙 C) ≫
      (sh.left (CochainComplex.mappingCone f) C (-1)).inv ≫ 𝟙 _ ) ≫
      (cone.left f C).hom⟦(1 : ℤ)⟧' = inr g ≫ e.inv
  rw [Category.comp_id, ← cancel_mono e.hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  apply HomologicalComplex.Hom.ext
  funext r
  change (totalMap S (oppositeBoundary f) (𝟙 C)).f r ≫
        (sh.left (CochainComplex.mappingCone f) C (-1)).inv.f r ≫
          (cone.left f C).hom.f (r + 1) ≫
            ((shiftFunctorCompIsoId (Complex X) (-1 : ℤ) 1 (by decide)).hom.app K).f r =
      (inr g).f r
  rw [shiftCancel_hom_f]
  apply ext_to g r (r + 1) rfl
  · rw [inr_f_fst_v]
    apply signedDegree_ext S B C
    intro t
    simp only [Category.assoc, zero_comp]
    have h := cone.left_snd f C (r + 1) t
    dsimp only at h
    rw [CochainComplex.shiftFunctorObjXIso, cochain_v_transport_assoc] at h
    rw [cochain_v_transport_assoc, h]
    rw [oppositeBoundary_shift_π laws sh f C r t (t.p + 1) rfl ((inr f).f t.p),
      comp_neg, inr_f_fst_v, neg_zero, laws.map_zero_left, comp_zero, smul_zero]
  · rw [inr_f_snd_v]
    apply signedDegree_ext S A C
    intro t
    simp only [Category.assoc, Category.id_comp]
    have htransport :
        (K.XIsoOfEq (show (r + 1) + (-1) = r by omega)).hom ≫
            (snd g).v r r (add_zero _) ≫ S.π A C t =
          (K.XIsoOfEq (show (r + 1) + (-1) = (r + 1) - 1 by omega)).hom ≫
            (snd g).v ((r + 1) - 1) ((r + 1) - 1) (add_zero _) ≫
              S.π A C ⟨t.p, t.q, by have := t.hpq; omega⟩ := by
      rw [signed_snd_transport g _ (by have := t.hpq; omega) t.hpq,
        signed_snd_transport g _ (by have := t.hpq; omega) (by have := t.hpq; omega)]
    rw [htransport]
    have h := cone.left_fst f C (r + 1)
      ⟨t.p, t.q, by have := t.hpq; omega⟩
    dsimp only at h
    rw [CochainComplex.shiftFunctorObjXIso] at h
    rw [h]
    simp only [Linear.comp_units_smul]
    rw [oppositeBoundary_shift_π laws sh f C r _ t.p (by dsimp; omega)]
    -- The two powers have odd sum, and cancel the sign in the boundary.
    rw [comp_neg, inl_v_fst_v, laws.map_neg_left, laws.map_id, comp_neg, Category.comp_id, smul_smul, ← Int.negOnePow_add,
      show r + 1 + 1 + (r + 1) = 2 * (r + 1) + 1 by omega,
      Int.negOnePow_two_mul_add_one, Units.neg_smul, one_smul, neg_neg]

/-- Signed internal Hom takes the opposite source cone triangle to the
inverse rotation of the cone triangle of the reversed map. -/
def firstCochainConeTriangle {H : InternalMaps.{u}} {S : SignedModel H}
    (laws : MapLaws H) (sh : ShiftComparisons S) (cone : ConeComparisons S)
    {A B : Complex X} (f : A ⟶ B) (C : Complex X) :
    firstConeImage sh f C ≅ (triangle (totalMap S f (𝟙 C))).invRotate := by
  refine Triangle.isoMk _ _ (cone.left f C) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_
  · rw [Iso.refl_hom, Category.comp_id]
    exact leftCone_first_square cone f C
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · rw [Iso.refl_hom, Category.id_comp]
    exact leftCone_last_square laws sh cone f C

theorem firstCochainConeTriangle_components {H : InternalMaps.{u}} {S : SignedModel H}
    (laws : MapLaws H) (sh : ShiftComparisons S) (cone : ConeComparisons S)
    {A B : Complex X} (f : A ⟶ B) (C : Complex X) :
    (firstCochainConeTriangle laws sh cone f C).hom.hom₁ = (cone.left f C).hom ∧
      (firstCochainConeTriangle laws sh cone f C).hom.hom₂ = 𝟙 _ ∧
      (firstCochainConeTriangle laws sh cone f C).hom.hom₃ = 𝟙 _ :=
  ⟨rfl, rfl, rfl⟩

theorem secondCochainConeTriangle_components {H : InternalMaps.{u}} {S : SignedModel H}
    (laws : MapLaws H) (sh : ShiftComparisons S) (cone : ConeComparisons S)
    (A : Complex X) {B C : Complex X} (f : B ⟶ C) :
    (secondCochainConeTriangle laws sh cone A f).hom.hom₁ = 𝟙 _ ∧
      (secondCochainConeTriangle laws sh cone A f).hom.hom₂ = 𝟙 _ ∧
      (secondCochainConeTriangle laws sh cone A f).hom.hom₃ = (cone.right A f).hom :=
  ⟨rfl, rfl, rfl⟩

/-- The two cone triangle comparisons on the same signed model. -/
def coneTriangles {H : InternalMaps.{u}} {S : SignedModel H}
    (laws : MapLaws H) (sh : ShiftComparisons S) (cone : ConeComparisons S) :
    ConeTriangles sh cone where
  first := firstCochainConeTriangle laws sh cone
  first_component := firstCochainConeTriangle_components laws sh cone
  second := secondCochainConeTriangle laws sh cone
  second_component := secondCochainConeTriangle_components laws sh cone


theorem construction :
    Specs.SchemeFoundations.DerivedSheafHomCochainConeTriangles.constructionType.{u} :=
  fun laws sh cone => ⟨coneTriangles laws sh cone⟩

end SchemeFoundations.DerivedSheafHom.CochainConeTriangles
