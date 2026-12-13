import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaFiniteField
import Mathlib.RingTheory.Etale.Field
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.FieldTheory.Galois.Infinite

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
universe u
noncomputable section
namespace GeoVolumeTwo.EtaFiniteField
variable (K : Type u) [Field K]

set_option backward.isDefEq.respectTransparency false

abbrev sp (A : Type u) [CommRing A] [Algebra K A] : SchemeOverRing K :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K A)))

lemma present (X : SchemeOverRing K) [IsAffine X.left] [Etale X.hom] :
    ∃ (A : Type u) (_ : CommRing A) (_ : Algebra K A) (_ : Algebra.Etale K A),
      Nonempty (sp K A ≅ X) := by
  let f := Spec.preimage (X.left.isoSpec.inv ≫ X.hom)
  let := f.hom.toAlgebra
  have h : Spec.map (CommRingCat.ofHom (algebraMap K Γ(X.left, ⊤))) =
      X.left.isoSpec.inv ≫ X.hom := Spec.map_preimage _
  refine ⟨_, _, this, RingHom.etale_algebraMap.mp ?_, ⟨Over.isoMk X.left.isoSpec.symm h.symm⟩⟩
  apply (HasRingHomProperty.Spec_iff (P := @Etale) (φ := CommRingCat.ofHom (algebraMap K Γ(X.left, ⊤)))).mp
  rw [h]
  infer_instance

lemma pieces {A : Type u} [CommRing A] [Algebra K A] {I : Type u} [Finite I]
    (L : I → Type u) [∀ i, Field (L i)] [∀ i, Algebra K (L i)]
    (e : A ≃ₐ[K] Π i, L i) (X : SchemeOverRing K) (a : sp K A ≅ X) :
    ∃ b : (∐ fun i => Spec (CommRingCat.of (L i))) ≅ X.left,
      ∀ i, Sigma.ι _ i ≫ b.hom ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap K (L i))) := by
  let c := Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.op
  refine ⟨asIso (sigmaSpec (fun i => CommRingCat.of (L i))) ≪≫ c ≪≫
    (Over.forget _).mapIso a, fun i => ?_⟩
  simp only [Iso.trans_hom, asIso_hom, Functor.mapIso_hom, Over.forget_map,
    Category.assoc, Over.w, ι_sigmaSpec_assoc]
  change Spec.map _ ≫ Spec.map (CommRingCat.ofHom e.toAlgHom.toRingHom) ≫
    Spec.map (CommRingCat.ofHom (algebraMap K A)) = _
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  congr 2
  ext x
  exact congrFun (e.commutes x) i

lemma splitAlg [IsSepClosed K] (A : Type u) [CommRing A] [Algebra K A] [Algebra.Etale K A] :
    ∃ (I : Type u) (_ : Finite I), Nonempty (A ≃ₐ[K] (I → K)) := by
  have := Algebra.FormallyUnramified.finite_of_free K A
  have : IsArtinianRing A := isArtinian_of_tower K inferInstance
  exact ⟨_, inferInstance, ⟨Algebra.FormallyEtale.equivPiOfIsSepClosed K A⟩⟩

theorem split : Specs.GeoVolumeTwo.EtaFiniteField.split.{u} := by
  intro K instK hK
  refine ⟨splitAlg K, ?_⟩
  intro X hf he
  have := isAffine_of_isAffineHom X.hom
  obtain ⟨A, _, _, _, ⟨a⟩⟩ := present K X
  obtain ⟨I, _, ⟨e⟩⟩ := splitAlg K A
  obtain ⟨b, hb⟩ := pieces K (fun _ : I => K) e X a
  exact ⟨I, inferInstance, b, fun i => (hb i).trans (Spec.map_id _)⟩

lemma atPoint (X : SchemeOverRing K) [Etale X.hom] (x : X.left) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K L)
      (_ : Module.Finite K L ∧ Algebra.IsSeparable K L)
      (f : Spec (CommRingCat.of L) ⟶ X.left), IsOpenImmersion f ∧
        (∀ y, f y = x) ∧ f ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap K L)) := by
  obtain ⟨j, y, rfl⟩ := X.left.affineCover.exists_eq x
  let U : SchemeOverRing K := Over.mk (X.left.affineCover.f j ≫ X.hom)
  have : IsAffine U.left := by dsimp [U]; infer_instance
  have : Etale U.hom := by dsimp [U]; infer_instance
  obtain ⟨A, _, _, h, ⟨a⟩⟩ := present K U
  obtain ⟨I, _, L, _, _, e, he⟩ := (Algebra.Etale.iff_exists_algEquiv_prod K A).mp h
  obtain ⟨b, hb⟩ := pieces K L e U a
  obtain ⟨⟨i,z⟩, hz⟩ := (sigmaMk (fun i => Spec (CommRingCat.of (L i)))).surjective (b.inv y)
  rw [sigmaMk_mk] at hz
  refine ⟨L i, inferInstance, inferInstance, he i,
    Sigma.ι (fun i => Spec (CommRingCat.of (L i))) i ≫ b.hom ≫ X.left.affineCover.f j,
    by infer_instance, fun w => ?_, ?_⟩
  · rw [Subsingleton.elim w z, Scheme.Hom.comp_apply, hz, Scheme.Hom.comp_apply,
      ← Scheme.Hom.comp_apply b.inv b.hom, b.inv_hom_id]
    rfl
  · simp only [Category.assoc]
    exact hb i

theorem decomposition : Specs.GeoVolumeTwo.EtaFiniteField.decomposition.{u} := by
  intro K instK X he
  choose L hL aL h f hf using atPoint K X
  have hi (i) := (hf i).1
  have ho : IsOpenImmersion (Sigma.desc f) := by
    apply isOpenImmersion_sigmaDesc
    intro i j hij
    apply Set.disjoint_left.mpr
    rintro _ ⟨y, rfl⟩ ⟨z, hz⟩
    exact hij (((hf i).2.1 y).symm.trans (hz.symm.trans ((hf j).2.1 z)))
  have hiso : IsIso (Sigma.desc f) := by
    apply isIso_of_isOpenImmersion_of_opensRange_eq_top
    rw [eq_top_iff]
    intro x _
    refine ⟨Sigma.ι (fun i => Spec (CommRingCat.of (L i))) x (IsLocalRing.closedPoint (L x)), ?_⟩
    rw [← Scheme.Hom.comp_apply, Sigma.ι_comp_desc]
    exact (hf x).2.1 _
  refine ⟨_, L, hL, aL, h, asIso (Sigma.desc f), fun i => ?_⟩
  rw [asIso_hom, Sigma.ι_comp_desc_assoc]
  exact (hf i).2.2


variable {K} {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
  [Algebra K A] [Algebra K B] [Algebra K C]

def arr (f : A →ₐ[K] B) : sp K B ⟶ sp K A :=
  (algSpec (CommRingCat.of K)).map (CommAlgCat.ofHom f).op

lemma arr_comp (f : A →ₐ[K] B) (g : B →ₐ[K] C) :
    arr (g.comp f) = arr g ≫ arr f :=
  (algSpec (CommRingCat.of K)).map_comp (CommAlgCat.ofHom g).op (CommAlgCat.ofHom f).op

lemma arr_bij : Function.Bijective (arr (K := K) (A := A) (B := B)) := by
  have h := (algSpec.fullyFaithful (R := CommRingCat.of K)).map_bijective
    (X := Opposite.op (CommAlgCat.of K B)) (Y := Opposite.op (CommAlgCat.of K A))
  constructor
  · intro f g he
    have eq := h.1 (a₁ := (CommAlgCat.ofHom f).op) (a₂ := (CommAlgCat.ofHom g).op) he
    exact congrArg (fun t => t.unop.hom) eq
  · intro f
    obtain ⟨t, ht⟩ := h.2 f
    exact ⟨t.unop.hom, ht⟩

def arrIso (e : A ≃ₐ[K] B) : sp K B ≅ sp K A :=
  (algSpec (CommRingCat.of K)).mapIso (CommAlgCat.isoMk e).op

abbrev Sub (K : Type u) [Field K] := IntermediateField K (SeparableClosure K)
abbrev ProdAlg {I : Type u} (L : I → Sub K) := ∀ i, L i

lemma model (K : Type u) [Field K] (X : SchemeOverRing K) [IsFinite X.hom] [Etale X.hom] :
    ∃ (I : Type u) (_ : Finite I) (L : I → Sub K) (_ : ∀ i, Module.Finite K (L i)),
      Nonempty (sp K (ProdAlg L) ≅ X) := by
  have := isAffine_of_isAffineHom X.hom
  obtain ⟨A, _, _, h, ⟨a⟩⟩ := present K X
  obtain ⟨I, _, L, _, _, e, he⟩ := (Algebra.Etale.iff_exists_algEquiv_prod K A).mp h
  have hf (i) := (he i).1
  have hs (i) := (he i).2
  let j (i : I) : L i →ₐ[K] SeparableClosure K := IsSepClosed.lift
  exact ⟨I, inferInstance, fun i => (j i).fieldRange, fun i =>
    Module.Finite.of_surjective (j i).equivFieldRange.toLinearMap (j i).equivFieldRange.surjective,
    ⟨arrIso (e.trans (AlgEquiv.piCongrRight fun i => (j i).equivFieldRange)) ≪≫ a⟩⟩

variable {I : Type u} (L : I → Sub K)
def ev (i : I) : ProdAlg L →ₐ[K] SeparableClosure K :=
  (L i).val.comp (Pi.evalAlgHom K (fun i => ↥(L i)) i)


lemma orbit [Finite I] (f : ProdAlg L →ₐ[K] SeparableClosure K) :
    ∃ (i : I) (g : G K), f = g.toAlgHom.comp (ev L i) := by
  classical
  let _ := Fintype.ofFinite I
  have hex : ∃ i, f (Pi.single i 1) ≠ 0 := by
    by_contra! h
    have h1 := congrArg f (Finset.univ_sum_single (1 : ProdAlg L))
    simp only [map_sum, Pi.one_apply, h, Finset.sum_const_zero, map_one] at h1
    exact zero_ne_one h1
  obtain ⟨i, hi⟩ := hex
  let p := Pi.evalAlgHom K (fun i => ↥(L i)) i
  have hp : Function.Surjective p := Function.surjective_eval i
  have hk : RingHom.ker p.toRingHom ≤ RingHom.ker f.toRingHom := by
    intro x hx
    change x i = 0 at hx
    change f x = 0
    have hz : Pi.single i (1 : L i) * x = (0 : ProdAlg L) := by
      funext j
      by_cases hj : j = i
      · subst j; simp [hx]
      · simp [Pi.single_eq_of_ne hj]
    exact (mul_eq_zero.mp (by rw [← map_mul, hz, map_zero] : f (Pi.single i 1) * f x = 0)).resolve_left hi
  let t := p.liftOfSurjective hp f hk
  let g : G K := AlgEquiv.ofBijective (t.liftNormal (SeparableClosure K))
    (AlgHom.normal_bijective K _ _ _)
  refine ⟨i, g, ?_⟩
  apply AlgHom.ext; intro x
  exact (p.liftOfSurjective_apply hp f hk x).symm.trans
    (t.liftNormal_commutes (SeparableClosure K) (p x)).symm


lemma ev_fixed (i : I) (g : G K) :
    g.toAlgHom.comp (ev L i) = ev L i ↔ g ∈ (L i).fixingSubgroup := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro h x hx
    obtain ⟨a, ha⟩ := Function.surjective_eval (β := fun i => ↥(L i)) i ⟨x,hx⟩
    have eq : g (a i) = (a i : SeparableClosure K) := DFunLike.congr_fun h a
    change a i = _ at ha
    rw [ha] at eq
    exact eq
  · intro h
    exact AlgHom.ext fun a => h _ (a i).property

def points {X : SchemeOverRing K} (a : sp K A ≅ X) :
    (A →ₐ[K] SeparableClosure K) ≃ Fiber K X :=
  (Equiv.ofBijective arr arr_bij).trans (Iso.homCongr (Iso.refl _) a)

lemma points_apply {X : SchemeOverRing K} (a : sp K A ≅ X) (f : A →ₐ[K] SeparableClosure K) :
    points a f = arr f ≫ a.hom := by simp [points]

lemma points_act {X : SchemeOverRing K} (a : sp K A ≅ X) (f : A →ₐ[K] SeparableClosure K)
    (g : G K) : points a (g.toAlgHom.comp f) = act K g (points a f) := by
  rw [points_apply, points_apply, arr_comp, Category.assoc]
  rfl

lemma act_mul {X : SchemeOverRing K} (g h : G K) (x : Fiber K X) :
    act K (g * h) x = act K g (act K h x) := by
  change arr (g.toAlgHom.comp h.toAlgHom) ≫ x = arr g.toAlgHom ≫ arr h.toAlgHom ≫ x
  rw [arr_comp, Category.assoc]

lemma act_one {X : SchemeOverRing K} (x : Fiber K X) : act K 1 x = x := by
  change (algSpec (CommRingCat.of K)).map (𝟙 (Opposite.op (CommAlgCat.of K (SeparableClosure K)))) ≫ x = x
  rw [CategoryTheory.Functor.map_id, Category.id_comp]

lemma finiteHom [Finite I] [∀ i, Module.Finite K (L i)] :
    Finite (ProdAlg L →ₐ[K] SeparableClosure K) := by
  let t : (Σ i, L i →ₐ[K] SeparableClosure K) → (ProdAlg L →ₐ[K] SeparableClosure K) :=
    fun s => s.2.comp (Pi.evalAlgHom K (fun i => ↥(L i)) s.1)
  apply Finite.of_surjective t
  intro f
  obtain ⟨i, g, rfl⟩ := orbit L f
  exact ⟨⟨i, g.toAlgHom.comp (L i).val⟩, rfl⟩

theorem finiteContinuous :
    Specs.GeoVolumeTwo.EtaFiniteField.finiteContinuous.{u} := by
  intro K instK X hf he
  obtain ⟨I, _, L, _, ⟨a⟩⟩ := model K X
  have := finiteHom L
  refine ⟨Finite.of_equiv _ (points a), act_one, act_mul, fun x => ?_⟩
  obtain ⟨f, rfl⟩ := (points a).surjective x
  obtain ⟨i, h, rfl⟩ := orbit L f
  rw [points_act]
  have eq : {g : G K | act K g (act K h (points a (ev L i))) = act K h (points a (ev L i))} =
      (fun g : G K => h⁻¹ * g * h) ⁻¹' (↑(L i).fixingSubgroup : Set (G K)) := by
    ext g
    rw [Set.mem_ofPred_eq, Set.mem_preimage, SetLike.mem_coe, ← ev_fixed,
      ← (points a).injective.eq_iff, points_act, act_mul, act_mul]
    constructor
    · intro e
      rw [e, ← act_mul, inv_mul_cancel, act_one]
    · intro e
      have ee := congrArg (act K h) e
      rw [← act_mul h h⁻¹, mul_inv_cancel, act_one] at ee
      exact ee
  rw [eq]
  exact (IntermediateField.fixingSubgroup_isOpen _).preimage (by fun_prop)

lemma descend [Finite I] {X Y : SchemeOverRing K}
    (a : sp K (ProdAlg L) ≅ X) (b : sp K B ≅ Y)
    (F : Fiber K X → Fiber K Y) (hF : ∀ g x, F (act K g x) = act K g (F x)) :
    ∃! f : X ⟶ Y, ∀ x, x ≫ f = F x := by
  let t (i : I) := (points b).symm (F (points a (ev L i)))
  have ht (i) : points b (t i) = F (points a (ev L i)) :=
    (points b).apply_symm_apply _
  have hm (i) (y : B) : t i y ∈ L i := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup (L i), IntermediateField.mem_fixedField_iff]
    intro g hg
    have e : g.toAlgHom.comp (t i) = t i := by
      apply (points b).injective
      rw [points_act, ht, ← hF, ← points_act, (ev_fixed L i g).mpr hg]
    exact DFunLike.congr_fun e y
  let r : B →ₐ[K] ProdAlg L :=
    AlgHom.pi fun i => (t i).codRestrict (L i).toSubalgebra (hm i)
  have hr (i) : (ev L i).comp r = t i := rfl
  refine ⟨a.inv ≫ arr r ≫ b.hom, ?_, ?_⟩
  · intro x
    obtain ⟨f, rfl⟩ := (points a).surjective x
    obtain ⟨i, g, rfl⟩ := orbit L f
    rw [points_act, hF, ← ht, ← hr]
    simp only [act, points_apply, arr_comp, Category.assoc, Iso.hom_inv_id_assoc]
  · intro f hf
    obtain ⟨s, hs⟩ := arr_bij.2 (a.hom ≫ f ≫ b.inv)
    have he : s = r := by
      apply AlgHom.ext
      intro y
      funext i
      apply Subtype.ext
      have eq : (ev L i).comp s = (ev L i).comp r := by
        apply (points b).injective
        rw [hr, ht, ← hf, points_apply, points_apply, arr_comp, hs]
        simp
      exact DFunLike.congr_fun eq y
    rw [← he, hs]
    simp

theorem fullyFaithful :
    Specs.GeoVolumeTwo.EtaFiniteField.fullyFaithful.{u} := by
  intro K instK X Y hx ex hy ey
  obtain ⟨I, _, L, _, ⟨a⟩⟩ := model K X
  obtain ⟨J, _, M, _, ⟨b⟩⟩ := model K Y
  exact ⟨fun f g x => Category.assoc _ _ _, descend L a b⟩

lemma distinctIndex (i j : I) (g h : G K)
    (e : g.toAlgHom.comp (ev L i) = h.toAlgHom.comp (ev L j)) : i = j := by
  classical
  by_contra hij
  have eq := DFunLike.congr_fun e (Pi.single i 1)
  change g ((Pi.single i (1 : L i) : ProdAlg L) i) =
    h ((Pi.single i (1 : L i) : ProdAlg L) j) at eq
  simp [Pi.single_eq_of_ne (Ne.symm hij)] at eq

lemma sameIndex (i : I) (g h : G K) :
    g.toAlgHom.comp (ev L i) = h.toAlgHom.comp (ev L i) ↔
      h⁻¹ * g ∈ (L i).fixingSubgroup := by
  rw [← ev_fixed]
  constructor
  · intro e
    exact congrArg (fun t => h⁻¹.toAlgHom.comp t) e |>.trans
      (show (h⁻¹).toAlgHom.comp (h.toAlgHom.comp (ev L i)) = ev L i from
        AlgHom.ext fun x => h.symm_apply_apply _)
  · intro e
    apply AlgHom.ext
    intro x
    exact h.symm_apply_eq.mp (DFunLike.congr_fun e x)

lemma realize [Finite I] {S : Type u} [MulAction (G K) S] (s : I → S)
    (hc : ∀ x, ∃ i, ∃ g : G K, g • s i = x)
    (hd : ∀ i j, ∀ g : G K, g • s i = s j → i = j)
    (hs : ∀ i, (L i).fixingSubgroup = MulAction.stabilizer (G K) (s i)) :
    ∃ e : S ≃ (ProdAlg L →ₐ[K] SeparableClosure K),
      ∀ (g : G K) x, e (g • x) = g.toAlgHom.comp (e x) := by
  have cover := hc
  choose idx t ht using cover
  let f (x : S) := (t x).toAlgHom.comp (ev L (idx x))
  have eq (i : I) (g : G K) : f (g • s i) = g.toAlgHom.comp (ev L i) := by
    have hi := hd (idx (g • s i)) i (g⁻¹ * t (g • s i)) (by rw [mul_smul, ht, inv_smul_smul])
    unfold f
    rw [hi, sameIndex, hs, MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff]
    simpa only [hi] using ht (g • s i)
  have bij : Function.Bijective f := by
    constructor
    · intro x y
      obtain ⟨i, g, rfl⟩ := hc x
      obtain ⟨j, h, rfl⟩ := hc y
      rw [eq, eq]
      intro he
      obtain rfl := distinctIndex L i j g h he
      rwa [sameIndex, hs, MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff] at he
    · intro p
      obtain ⟨i,g,rfl⟩ := orbit L p
      exact ⟨_, eq i g⟩
  refine ⟨Equiv.ofBijective f bij, fun g x => ?_⟩
  obtain ⟨i,h,rfl⟩ := hc x
  change f _ = g.toAlgHom.comp (f _)
  rw [← mul_smul, eq, eq]
  rfl

lemma finiteSp [Finite I] [∀ i, Module.Finite K (L i)] :
    IsFinite (sp K (ProdAlg L)).hom ∧ Etale (sp K (ProdAlg L)).hom := by
  have he : Algebra.Etale K (ProdAlg L) := by
    apply (Algebra.Etale.iff_exists_algEquiv_prod K _).mpr
    exact ⟨I, inferInstance, fun i => ↥(L i), inferInstance, inferInstance, AlgEquiv.refl,
      fun i => ⟨inferInstance, inferInstance⟩⟩
  exact ⟨(IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr
    (Algebra.FormallyUnramified.finite_of_free K (ProdAlg L))),
    (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr he)⟩

theorem essentiallySurjective :
    Specs.GeoVolumeTwo.EtaFiniteField.essentiallySurjective.{u} := by
  intro K instK S hfin hact ho
  let I := Quotient (MulAction.orbitRel (G K) S)
  let s (i : I) := i.out
  let H (i : I) : ClosedSubgroup (G K) :=
    ⟨MulAction.stabilizer (G K) (s i), Subgroup.isClosed_of_isOpen _ (ho (s i))⟩
  let L (i : I) := IntermediateField.fixedField (H i).toSubgroup
  have hs (i : I) : (L i).fixingSubgroup = MulAction.stabilizer (G K) (s i) :=
    InfiniteGalois.fixingSubgroup_fixedField (H i)
  have hf (i : I) : Module.Finite K (L i) := by
    apply (InfiniteGalois.isOpen_iff_finite (L i)).mp
    rw [hs]
    exact ho _
  have hc (x : S) : ∃ i, ∃ g : G K, g • s i = x := by
    let i : I := Quotient.mk _ x
    exact ⟨i, MulAction.orbitRel_apply.mp (Quotient.exact (Quotient.out_eq i).symm)⟩
  have hd (i j : I) (g : G K) (h : g • s i = s j) : i = j := by
    exact (Quotient.out_eq i).symm.trans ((Quotient.sound
      (MulAction.orbitRel_apply.mpr (show s i ∈ MulAction.orbit (G K) (s j) from
        ⟨g⁻¹, by dsimp; rw [← h, inv_smul_smul]⟩))).trans (Quotient.out_eq j))
  obtain ⟨e, he⟩ := realize L s hc hd hs
  let a := Iso.refl (sp K (ProdAlg L))
  exact ⟨_, (finiteSp L).1, (finiteSp L).2, e.trans (points a), fun g x => by
    simp only [Equiv.trans_apply, he, points_act]⟩
end GeoVolumeTwo.EtaFiniteField
