import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.FiniteSupportOpens
import Mathlib.RingTheory.Artinian.Module
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.HilbCharts
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.HilbClosed
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.HilbAffineAtlas
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.HilbGlueAtlas

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GeoVolumeTwo.Hilb
universe u
noncomputable section
namespace GeoVolumeTwo.HilbCharts

theorem supportOpen : Specs.GeoVolumeTwo.HilbCharts.supportOpen.{u} := by
  intro B X T d I U
  let p := I.val.subschemeι ≫ proj X T
  let a := I.val.subschemeι ≫ pullback.fst X.hom T.hom
  have : IsFinite p := I.property.1
  let Z := (a ⁻¹ᵁ U : I.val.subscheme.Opens)
  refine ⟨⟨(p '' (Z : Set _)ᶜ)ᶜ, (p.isClosedMap _ Z.isOpen.isClosed_compl).isOpen_compl⟩, ?_⟩
  intro S f
  obtain ⟨b, sq⟩ := HilbFunctor.kerSquare I.val.subschemeι (change X f)
  have big := sq.paste_vert (HilbFunctor.changeSquare X f)
  have e : (inverseIdeal X f I.val).subschemeι ≫ pullback.fst X.hom S.hom = b ≫ a := by
    unfold a
    rw [← Category.assoc, sq.w, Category.assoc]
    simp [change, inverseIdeal]
  rw [e]
  constructor
  · rintro H _ ⟨s,rfl⟩ ⟨x,hx,he⟩
    obtain ⟨z,hz,_⟩ := Scheme.exists_preimage_of_isPullback big x s he
    apply hx
    change b z = x at hz
    rw [← hz]
    exact H ⟨z,rfl⟩
  · rintro H _ ⟨z,rfl⟩
    by_contra hn
    exact H ⟨((inverseIdeal X f I.val).subschemeι ≫ proj X S) z,rfl⟩ ⟨b z,hn,congrArg (fun g : _ ⟶ T.left => g z) big.w⟩

theorem extendClosed : Specs.GeoVolumeTwo.HilbCharts.extendClosed.{u} := by
  intro B X T h W D j hj i hi hf
  have : IsSeparated (proj X T) := by unfold proj; infer_instance
  have : IsProper (i ≫ j) := IsProper.of_comp _ (proj X T)
  exact IsClosedImmersion.of_isPreimmersion _ (i ≫ j).isClosedMap.isClosed_range

variable {B : Scheme.{u}} {X T H : Over B}

lemma emptyDegree {D Y : Scheme.{u}} [IsEmpty D] (p : D ⟶ Y) : Degree p 0 := by
  refine ⟨inferInstance, inferInstance, inferInstance, ?_⟩
  intro y
  by_contra hy
  let g := Y.fromSpecResidueField y
  have sur : Surjective (pullback.snd p g) := by
    apply (Scheme.Hom.one_le_finrank_iff_surjective _).mp
    intro s
    rw [Scheme.Hom.finrank_pullback_snd, show g s = y from Y.fromSpecResidueField_apply y s]
    exact Nat.one_le_iff_ne_zero.mpr hy
  obtain ⟨s⟩ := (inferInstance : Nonempty (PrimeSpectrum (Y.residueField y)))
  obtain ⟨z,_⟩ := (pullback.snd p g).surjective s
  exact isEmptyElim (pullback.fst p g z)

lemma zeroUnique (I : Family X 0 T) : I.val = ⊤ := by
  obtain ⟨hf,ht,hp,hd⟩ := I.property
  rw [← I.val.ker_subschemeι, Scheme.Hom.ker_eq_top_iff_isEmpty]
  constructor
  intro x
  have e := (I.val.subschemeι ≫ proj X T).one_le_finrank_map x
  rw [hd] at e
  exact Nat.not_succ_le_zero 0 e

lemma zeroSubsingleton (X T : Over B) : Subsingleton (Family X 0 T) :=
  ⟨fun I J => Subtype.ext ((zeroUnique I).trans (zeroUnique J).symm)⟩

def zeroRep (X : Over B) (h : Laws X 0) :
    (presheaf X 0 h).RepresentableBy (Over.mk (𝟙 B)) where
  homEquiv := {
    toFun := fun _ => (⟨⊤, emptyDegree _⟩ : Family X 0 _)
    invFun := fun _ => Over.homMk (Over.hom _) (Category.comp_id _)
    left_inv := by
      intro f
      apply Over.OverMorphism.ext
      simpa using (Over.w f).symm
    right_inv := fun _ => (zeroSubsingleton X _).elim _ _ }
  homEquiv_comp _ _ := (zeroSubsingleton X _).elim _ _

lemma diagonalClosed {Y : Scheme.{u}} (p : Y ⟶ B)
    (L : (pullback p p).IdealSheafData)
    (test : ∀ {Z : Scheme.{u}} (g : Z ⟶ pullback p p),
      (∃ b : Z ⟶ L.subscheme, b ≫ L.subschemeι = g) ↔
        g ≫ pullback.fst p p = g ≫ pullback.snd p p) :
    IsSeparated p := by
  constructor
  apply IsClosedImmersion.of_isPreimmersion
  suffices e : Set.range (pullback.diagonal p) = Set.range L.subschemeι by
    rw [e]
    exact L.subschemeι.isClosedEmbedding.isClosed_range
  apply Set.Subset.antisymm
  · obtain ⟨b,hb⟩ := (test (pullback.diagonal p)).mpr (by simp)
    rintro _ ⟨x,rfl⟩
    exact ⟨b x, by rw [← Scheme.Hom.comp_apply, hb]⟩
  · have e := (test L.subschemeι).mp ⟨𝟙 _, Category.id_comp _⟩
    have ee : (L.subschemeι ≫ pullback.fst p p) ≫ pullback.diagonal p = L.subschemeι := by
      apply pullback.hom_ext <;> simp [e]
    rintro _ ⟨x,rfl⟩
    exact ⟨_, congrArg (fun g : _ ⟶ pullback p p => g x) ee⟩

lemma separated {d : ℕ} {h : Laws X d} (r : (presheaf X d h).RepresentableBy H) :
    IsSeparated H.hom := by
  let P : Over B := Over.mk (pullback.fst H.hom H.hom ≫ H.hom)
  let a : P ⟶ H := Over.homMk (pullback.fst _ _) rfl
  let b : P ⟶ H := Over.homMk (pullback.snd _ _) pullback.condition.symm
  let I : Family X d P := r.homEquiv a
  let J : Family X d P := r.homEquiv b
  obtain ⟨L, hL⟩ := HilbClosed.equality X P I.val J.val I.property.1 I.property.2.1
    I.property.2.2.1 J.property.1 J.property.2.1 J.property.2.2.1
  apply diagonalClosed H.hom L
  intro Z g
  let f : Over.mk (g ≫ P.hom) ⟶ P := Over.homMk g rfl
  refine (hL f).trans ?_
  have e : inverseIdeal X f I.val = inverseIdeal X f J.val ↔ f ≫ a = f ≫ b := by
    rw [← r.homEquiv.injective.eq_iff, r.homEquiv_comp, r.homEquiv_comp]
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  exact e.trans ⟨fun h => congrArg (fun t => t.left) h, fun h => Over.OverMorphism.ext h⟩

section Open
variable {Y S : Over B} {d : ℕ} (j : Y ⟶ X)

def incl (T : Over B) : space Y T ⟶ space X T :=
  pullback.lift (pullback.fst _ _ ≫ j.left) (proj Y T)
    (by rw [Category.assoc, Over.w]; exact pullback.condition)

lemma inclSq (T : Over B) :
    IsPullback (pullback.fst Y.hom T.hom) (incl j T) j.left (pullback.fst X.hom T.hom) := by
  have big : IsPullback (pullback.fst Y.hom T.hom) (incl j T ≫ proj X T)
      (j.left ≫ X.hom) T.hom := by
    rw [Over.w, incl, pullback.lift_snd]
    exact .of_hasPullback _ _
  exact big.of_bot (by simp [incl]) (IsPullback.of_hasPullback _ _)

lemma inclChange (f : S ⟶ T) :
    IsPullback (change Y f) (incl j S) (incl j T) (change X f) := by
  have big : IsPullback (change Y f) (incl j S ≫ proj X S)
      (incl j T ≫ proj X T) f.left := by
    simp only [incl, pullback.lift_snd]
    exact HilbFunctor.changeSquare Y f
  apply big.of_bot _ (HilbFunctor.changeSquare X f)
  apply pullback.hom_ext <;> simp [incl, change, proj]

instance [IsOpenImmersion j.left] : IsOpenImmersion (incl j T) :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion) (inclSq j T) inferInstance

lemma degreeImage {D W V : Scheme.{u}} (i : D ⟶ W) [IsClosedImmersion i] (p : W ⟶ V)
    (h : Degree (i ≫ p) d) : Degree (i.ker.subschemeι ≫ p) d := by
  have e : i.ker.subschemeι ≫ p = inv i.toImage ≫ i ≫ p := by
    rw [← cancel_epi i.toImage, IsIso.hom_inv_id_assoc, ← Category.assoc]
    exact congrArg (· ≫ p) i.toImage_imageι
  rw [e]
  obtain ⟨_,_,_,hd⟩ := h
  exact ⟨inferInstance, inferInstance, inferInstance, by
    rw [Scheme.Hom.finrank_comp_left_of_isIso]; exact hd⟩

variable [IsOpenImmersion j.left] [IsSeparated X.hom]

lemma inclClosed (I : Family Y d T) : IsClosedImmersion (I.val.subschemeι ≫ incl j T) := by
  have : IsFinite ((I.val.subschemeι ≫ incl j T) ≫ proj X T) := by
    rw [Category.assoc, incl, pullback.lift_snd]
    exact I.property.1
  exact extendClosed X T _ _

def push (I : Family Y d T) : Family X d T :=
  ⟨(I.val.subschemeι ≫ incl j T).ker, by
    have := inclClosed j I
    apply degreeImage
    rw [Category.assoc, incl, pullback.lift_snd]
    exact I.property⟩

lemma push_injective : Function.Injective (push (T := T) (d := d) j) := by
  have e (I : Family Y d T) : (push j I).val.comap (incl j T) = I.val := by
    have := inclClosed j I
    have sq : IsPullback I.val.subschemeι (𝟙 _) (incl j T) (I.val.subschemeι ≫ incl j T) :=
      .of_vert_isIso_mono ⟨by simp⟩
    rw [push, ← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion,
      ← sq.isoPullback_inv_fst, Scheme.Hom.ker_comp_of_isIso, I.val.ker_subschemeι]
  intro I J h
  exact Subtype.ext (by rw [← e I, h, e J])

lemma push_change (f : S ⟶ T) (I : Family Y d T) :
    inverseIdeal X f (push j I).val = (inverseIdeal Y f I.val).map (incl j S) := by
  obtain ⟨a,sq⟩ := HilbFunctor.kerSquare I.val.subschemeι (change Y f)
  have := inclClosed j I
  rw [HilbClosed.inverseComap, push, ← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion]
  have big := (sq.paste_vert (inclChange j f)).flip
  rw [← big.isoPullback_inv_fst, Scheme.Hom.ker_comp_of_isIso]
  rfl

lemma push_range (I : Family X d T) :
    I ∈ Set.range (push (T := T) (d := d) j) ↔
      Set.range (I.val.subschemeι ≫ pullback.fst X.hom T.hom) ⊆ Set.range j.left := by
  constructor
  · rintro ⟨J,rfl⟩
    have := inclClosed j J
    let i := J.val.subschemeι ≫ incl j T
    have e : (push j J).val.subschemeι = inv i.toImage ≫ i := by
      erw [← cancel_epi i.toImage, IsIso.hom_inv_id_assoc]
      exact i.toImage_imageι
    erw [e, Category.assoc, show i ≫ pullback.fst X.hom T.hom =
      J.val.subschemeι ≫ pullback.fst Y.hom T.hom ≫ j.left by
        unfold i; rw [Category.assoc, ← (inclSq j T).w]]
    rintro _ ⟨z,rfl⟩
    exact ⟨_,rfl⟩
  · intro h
    have sub : Set.range I.val.subschemeι ⊆ Set.range (incl j T) := by
      rintro _ ⟨z,rfl⟩
      obtain ⟨y,hy⟩ := h ⟨z,rfl⟩
      obtain ⟨w,_,hw⟩ := Scheme.exists_preimage_of_isPullback (inclSq j T)
        y (I.val.subschemeι z) hy
      exact ⟨w,hw⟩
    let i := IsOpenImmersion.lift (incl j T) I.val.subschemeι sub
    have e : i ≫ incl j T = I.val.subschemeι := IsOpenImmersion.lift_fac _ _ _
    have : IsClosedImmersion (i ≫ incl j T) := by rw [e]; infer_instance
    have : IsClosedImmersion i := IsClosedImmersion.of_comp i (incl j T)
    have hd : Degree (i ≫ proj Y T) d := by
      have eq : incl j T ≫ proj X T = proj Y T := pullback.lift_snd _ _ _
      rw [← eq, ← Category.assoc, e]
      exact I.property
    refine ⟨⟨i.ker, degreeImage i _ hd⟩, Subtype.ext ?_⟩
    change i.ker.map (incl j T) = I.val
    rw [Scheme.IdealSheafData.map_ker, e, I.val.ker_subschemeι]

end Open

theorem represents_of_positive
    (positive : ∀ {k : Type u} [Field k] (X : SchemeOverRing k), ClassicallyProjective X.hom →
      ∀ (d : ℕ), 0 < d → ∀ (h : Laws X d), ∃ H : SchemeOverRing k,
        LocallyOfFiniteType H.hom ∧ QuasiCompact H.hom ∧
        Nonempty ((presheaf X d h).RepresentableBy H)) :
    Specs.GeoVolumeTwo.HilbCharts.represents.{u} := by
  intro k hk X hp d h
  cases d with
  | zero =>
    exact ⟨Over.mk (𝟙 _), fun _ => rfl, separated (zeroRep X h),
      inferInstanceAs (LocallyOfFiniteType (𝟙 (Spec (.of k)))),
      inferInstanceAs (QuasiCompact (𝟙 (Spec (.of k)))),
      zeroRep X h, HilbFunctor.classifies X 0 h _ _⟩
  | succ n =>
    obtain ⟨H, hft, hqc, ⟨r⟩⟩ := positive X hp _ (Nat.succ_pos n) h
    exact ⟨H, by simp, separated r, hft, hqc, r, HilbFunctor.classifies X _ h H r⟩

lemma primesBound (K A : Type u) [Field K] [CommRing A] [Algebra K A] [Module.Finite K A] :
    Nonempty (PrimeSpectrum A ↪ Fin (Module.finrank K A)) := by
  classical
  have : IsArtinianRing A := isArtinian_of_tower K inferInstance
  let := Fintype.ofFinite (PrimeSpectrum A)
  have hm (p : PrimeSpectrum A) : p.asIdeal.IsMaximal :=
    (IsArtinianRing.isPrime_iff_isMaximal _).mp p.isPrime
  have hc : Pairwise (fun p q : PrimeSpectrum A => IsCoprime p.asIdeal q.asIdeal) := by
    intro p q hpq
    rw [Ideal.isCoprime_iff_sup_eq]
    exact (hm p).coprime_of_ne (hm q) (fun e => hpq (PrimeSpectrum.ext e))
  let f : A →ₗ[K] ∀ p : PrimeSpectrum A, A ⧸ p.asIdeal :=
    LinearMap.pi fun p => (Ideal.Quotient.mkₐ K p.asIdeal).toLinearMap
  have hs : Function.Surjective f := by
    intro g
    obtain ⟨x,hx⟩ := Ideal.quotientInfToPiQuotient_surj (I := PrimeSpectrum.asIdeal) hc g
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨a,hx⟩
  apply Function.Embedding.nonempty_of_card_le
  rw [Fintype.card_fin]
  refine le_trans ?_ (LinearMap.finrank_le_finrank_of_surjective hs)
  rw [Module.finrank_pi_fintype]
  simpa using (Finset.sum_le_sum (s := Finset.univ) (fun (p : PrimeSpectrum A) _ =>
    show 1 ≤ Module.finrank K (A ⧸ p.asIdeal) from Module.finrank_pos))

lemma fieldBound {K : Type u} [Field K] {D : Scheme.{u}}
    (p : D ⟶ Spec (.of K)) {d : ℕ} (h : Degree p d) :
    Nonempty (D ↪ Fin d) := by
  obtain ⟨hf,ht,_,hd⟩ := h
  have : IsAffine D := isAffine_of_isAffineHom p
  obtain ⟨φ,e⟩ := Spec.map_surjective (D.isoSpec.inv ≫ p)
  have hφ : φ.hom.Finite := (IsFinite.SpecMap_iff φ).mp (by rw [e]; infer_instance)
  let := φ.hom.toAlgebra
  have : Module.Finite K Γ(D, ⊤) := hφ
  have eq : Module.finrank K Γ(D, ⊤) = d := by
    have er := hd (default : PrimeSpectrum K)
    rw [← Scheme.Hom.finrank_comp_left_of_isIso D.isoSpec.inv, ← e] at er
    change (Spec.map (CommRingCat.ofHom (algebraMap K Γ(D, ⊤)))).finrank _ = d at er
    rwa [Scheme.Hom.finrank_SpecMap_algebraMap, Module.rankAtStalk_eq_finrank_of_free] at er
  rw [← eq]
  obtain ⟨i⟩ := primesBound K Γ(D, ⊤)
  exact ⟨Function.Embedding.trans ⟨D.isoSpec.hom, D.isoSpec.hom.isOpenEmbedding.injective⟩ i⟩

open private GeoVolumeTwo.FiniteSupportOpens.tupleCover
  GeoVolumeTwo.FiniteSupportOpens.compact from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.FiniteSupportOpens

lemma supportList {k : Type u} [Field k] (X : SchemeOverRing k)
    (hp : ClassicallyProjective X.hom) (d : ℕ) :
    ∃ L : Finset X.left.affineOpens, ∀ (K : Type u) [Field K]
      (p : Spec (.of K) ⟶ Spec (.of k)) (I : Family X d (Over.mk p)),
      ∃ U ∈ L, Supported I U.1 := by
  classical
  have := GeoVolumeTwo.FiniteSupportOpens.compact X hp
  obtain ⟨L,hL⟩ := GeoVolumeTwo.FiniteSupportOpens.tupleCover (FiniteSupportOpens.finiteSubset X hp) d
  obtain ⟨W,_⟩ := FiniteSupportOpens.finiteSubset X hp ∅ Set.finite_empty
  refine ⟨insert W L, ?_⟩
  intro K hK p I
  let b := I.val.subschemeι ≫ pullback.fst X.hom p
  obtain ⟨e⟩ := fieldBound (K := K) (I.val.subschemeι ≫ proj X (Over.mk p)) I.property
  cases isEmpty_or_nonempty I.val.subscheme with
  | inl h =>
    refine ⟨W, by simp, ?_⟩
    rintro _ ⟨x,rfl⟩
    exact isEmptyElim x
  | inr h =>
    obtain ⟨z⟩ := h
    obtain ⟨U, hu, ha⟩ := hL (Function.extend e b (fun _ => b z))
    refine ⟨U, Finset.mem_insert_of_mem hu, ?_⟩
    rintro _ ⟨x,rfl⟩
    have hb := ha (e x)
    rw [e.injective.extend_apply] at hb
    exact hb

variable {k : Type u} [Field k]

open Specs.GeoVolumeTwo.HilbGlueAtlas (HasModel InChart Atlas)

section
variable {X Y H T : SchemeOverRing k} {d : ℕ} (j : Y ⟶ X)
    [IsOpenImmersion j.left] [IsSeparated X.hom]
    {h : Laws Y d} (r : (presheaf Y d h).RepresentableBy H)

lemma pushUniversal (f : T ⟶ H) :
    inverseIdeal X f (push j (universal Y d h H r)).val =
      (push j (r.homEquiv f : Family Y d T)).val := by
  rw [push_change, ← HilbFunctor.classifies Y d h H r T f]
  rfl

lemma chartInj (T : SchemeOverRing k) :
    Function.Injective (fun f : T ⟶ H =>
      inverseIdeal X f (push j (universal Y d h H r)).val) := by
  intro f g e
  simp only [pushUniversal] at e
  exact r.homEquiv.injective (push_injective j (Subtype.ext e))

lemma inChart_iff (I : Family X d T) :
    InChart (push j (universal Y d h H r)) I ↔
      Set.range (I.val.subschemeι ≫ pullback.fst X.hom T.hom) ⊆ Set.range j.left := by
  rw [← push_range j I]
  constructor
  · rintro ⟨f,hf⟩
    rw [pushUniversal] at hf
    exact ⟨_,Subtype.ext hf⟩
  · rintro ⟨J,rfl⟩
    exact ⟨r.homEquiv.symm J, by erw [pushUniversal, Equiv.apply_symm_apply]⟩

end

/-- Extend the universal families of the affine models to X. The image of
each chart is detected precisely by the corresponding open support condition. -/
lemma projectiveAtlas (X : SchemeOverRing k)
    (hp : ClassicallyProjective X.hom) (d : ℕ) (hd : 0 < d) : Atlas X d := by
  have : IsProper X.hom := by
    obtain ⟨n, i, hi, he⟩ := hp
    have := SchemeFoundations.ProperProjectiveSpace.isProper (Spec (.of k)) n
    rw [← he]
    infer_instance
  obtain ⟨L,hL⟩ := supportList X hp d
  let Y (i : L) : SchemeOverRing k := Over.mk (i.val.1.ι ≫ X.hom)
  let j (i : L) : Y i ⟶ X := Over.homMk i.val.1.ι rfl
  have hj (i : L) : IsOpenImmersion (j i).left := inferInstanceAs (IsOpenImmersion i.val.1.ι)
  have models (i : L) : HasModel (Y i) d (HilbFunctor.laws _ _) := by
    have : IsAffine (Y i).left := i.val.2
    have : LocallyOfFiniteType (Y i).hom :=
      inferInstanceAs (LocallyOfFiniteType (i.val.1.ι ≫ X.hom))
    exact HilbGlueAtlas.glueAtlas (Y i) d (HilbAffineAtlas.affineAtlas (Y i) d hd) _
  unfold HasModel at models
  choose H hH using models
  let r (i : L) := Classical.choice (hH i).2.2
  let J (i : L) := push (j i) (universal (Y i) d _ (H i) (r i))
  have eq (i : L) {T : SchemeOverRing k} (I : Family X d T) :
      InChart (J i) I ↔ Supported I i.val.1 := by
    unfold J; rw [inChart_iff]
    rw [show Set.range (j i).left = (i.val.1 : Set _) from i.val.1.range_ι]; rfl
  refine ⟨L, inferInstance, H, J, fun i => ⟨(hH i).1,(hH i).2.1⟩,
    fun i T _ => chartInj (j i) (r i) T, ?_, ?_⟩
  · intro i T _ I
    obtain ⟨V,hV⟩ := supportOpen X T d I i.val.1
    refine ⟨V, fun S _ f => ?_⟩
    exact (eq i ⟨_,(HilbFunctor.laws X d).stable f I⟩).trans (hV S f)
  · intro K _ p I
    obtain ⟨U,hU,hI⟩ := hL K p I
    exact ⟨⟨U,hU⟩, (eq _ I).mpr hI⟩

/-- The Hilbert scheme of points on a projective scheme over any field. -/
theorem represents : Specs.GeoVolumeTwo.HilbCharts.represents.{u} := by
  apply represents_of_positive
  intro k _ X hp d hd h
  exact HilbGlueAtlas.glueAtlas X d (projectiveAtlas X hp d hd) h

end GeoVolumeTwo.HilbCharts
