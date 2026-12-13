import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MOD03
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.Local
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MOD01
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MultRank
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory MonObj GrpObj
open SchemeFoundations.SmoothEtaleLoci
open Specs.SchemeFoundations.FibreTangentVectors (constant reduction)
open private affineAround thickSurj
  tangentConverse from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.Local
open private squareZeroThickening_spec from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothJacobianCharts
universe u
noncomputable section
namespace GeoVolumeTwo.MOD03
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
variable (k K) (M : Type u) [AddCommGroup M] [Module K M] [Module Kᵐᵒᵖ M] [IsCentralScalar K M]

/-- The spectrum of the split square-zero extension of K by M, viewed over k. -/
abbrev infinitesimalSpec : SchemeOverRing k :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K) ≫
    CommRingCat.ofHom (TrivSqZeroExt.inlHom K M)))

variable {K M} {N P : Type u} [AddCommGroup N] [Module K N] [Module Kᵐᵒᵖ N]
  [IsCentralScalar K N] [AddCommGroup P] [Module K P] [Module Kᵐᵒᵖ P] [IsCentralScalar K P]

def linearSpecMap (f : M →ₗ[K] N) : infinitesimalSpec k K N ⟶ infinitesimalSpec k K M :=
  Over.homMk (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.map f).toRingHom)) (by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext; apply RingHom.ext; intro x
    exact TrivSqZeroExt.map_inl f (algebraMap k K x))

@[reassoc] lemma linearSpecMap_comp (f : M →ₗ[K] N) (g : N →ₗ[K] P) :
    linearSpecMap k g ≫ linearSpecMap k f = linearSpecMap k (g.comp f) := by
  apply Over.OverMorphism.ext
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  rw [TrivSqZeroExt.map_comp_map]; rfl

/-- The two axes jointly determine a map out of the two-direction thickening.
Its unique point lets us check this on one affine chart of the target. -/
lemma twoDirections_ext {X : SchemeOverRing k} (a b : infinitesimalSpec k K (K × K) ⟶ X)
    (h₁ : linearSpecMap k (LinearMap.fst K K K) ≫ a = linearSpecMap k (LinearMap.fst K K K) ≫ b)
    (h₂ : linearSpecMap k (LinearMap.snd K K K) ≫ a = linearSpecMap k (LinearMap.snd K K K) ≫ b) : a = b := by
  let r := CommRingCat.ofHom (TrivSqZeroExt.fstHom K K (K × K)).toRingHom
  have ht := squareZeroThickening_spec r (fun x => ⟨TrivSqZeroExt.inl x, rfl⟩)
    (TrivSqZeroExt.kerIdeal_sq K (K × K))
  have : IsClosedImmersion (Spec.map r) := ht.1
  have hs : Subsingleton (infinitesimalSpec k K (K × K)).left :=
    (thickSurj (Spec.map r) ⟨2, ht.2⟩).subsingleton
  let d := linearSpecMap k (LinearMap.fst K K K)
  let z := d.left (Spec.map (reduction (K := .of K)) (IsLocalRing.closedPoint K))
  have he : a.left z = b.left z :=
    congrArg (fun f : infinitesimalSpec k K K ⟶ X => f.left (Spec.map (reduction (K := .of K))
      (IsLocalRing.closedPoint K))) h₁
  obtain ⟨B, i, hi, hx, -⟩ := affineAround X.left ⊤ (a.left z) trivial
  obtain ⟨p, hp⟩ := Spec.map_surjective (IsOpenImmersion.lift i a.left (by
    rintro _ ⟨x, rfl⟩; rw [hs.elim x z]; exact hx))
  obtain ⟨q, hq⟩ := Spec.map_surjective (IsOpenImmersion.lift i b.left (by
    rintro _ ⟨x, rfl⟩; rw [hs.elim x z, ← he]; exact hx))
  have hp' : Spec.map p ≫ i = a.left := by rw [hp, IsOpenImmersion.lift_fac]
  have hq' : Spec.map q ≫ i = b.left := by rw [hq, IsOpenImmersion.lift_fac]
  have aux (f : K × K →ₗ[K] K) (h : linearSpecMap k f ≫ a = linearSpecMap k f ≫ b) :
      p ≫ CommRingCat.ofHom (TrivSqZeroExt.map f).toRingHom =
      q ≫ CommRingCat.ofHom (TrivSqZeroExt.map f).toRingHom := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_comp]
    apply (cancel_mono i).mp
    rw [Category.assoc, Category.assoc, hp', hq']
    exact congrArg (fun m => m.left) h
  have e : p = q := by
    apply CommRingCat.hom_ext; apply RingHom.ext; intro x
    have e₁ := ConcreteCategory.congr_hom (aux _ h₁) x
    have e₂ := ConcreteCategory.congr_hom (aux _ h₂) x
    change TrivSqZeroExt.map _ (p x) = TrivSqZeroExt.map _ (q x) at e₁ e₂
    apply TrivSqZeroExt.ext
    · simpa using congrArg TrivSqZeroExt.fst e₁
    · exact Prod.ext (by simpa using congrArg TrivSqZeroExt.snd e₁)
        (by simpa using congrArg TrivSqZeroExt.snd e₂)
  apply Over.OverMorphism.ext
  rw [← hp', ← hq', e]

abbrev fieldSpec (K : Type u) [Field K] [Algebra k K] : SchemeOverRing k :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K)))

def zeroSection : fieldSpec k K ⟶ infinitesimalSpec k K K :=
  Over.homMk (Spec.map (reduction (K := .of K))) (by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]; rfl)

def projectionToField : infinitesimalSpec k K K ⟶ fieldSpec k K :=
  Over.homMk (Spec.map (constant (K := .of K))) (by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp])

@[simp] lemma zeroSection_projection : zeroSection k (K := K) ≫ projectionToField k = 𝟙 _ := by
  apply Over.OverMorphism.ext
  change Spec.map _ ≫ Spec.map _ = 𝟙 _
  rw [← Spec.map_comp]
  exact Spec.map_id (.of K)

@[simp] lemma linearSpecMap_id : linearSpecMap k (LinearMap.id : K →ₗ[K] K) = 𝟙 _ := by
  apply Over.OverMorphism.ext
  change Spec.map _ = 𝟙 _
  rw [TrivSqZeroExt.map_id]
  exact Spec.map_id _

lemma linearSpecMap_zero : linearSpecMap k (0 : K →ₗ[K] K) = projectionToField k ≫ zeroSection k := by
  apply Over.OverMorphism.ext
  change Spec.map _ = Spec.map _ ≫ Spec.map _
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext; apply RingHom.ext; intro x
  change TrivSqZeroExt.map _ x = TrivSqZeroExt.inl x.fst
  ext <;> simp

@[simp, reassoc] lemma zeroSection_linearSpecMap (f : K →ₗ[K] K) :
    zeroSection k ≫ linearSpecMap k f = zeroSection k := by
  apply Over.OverMorphism.ext
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext; apply RingHom.ext; intro x
  exact TrivSqZeroExt.fst_map f x

variable {k} {A : SchemeOverRing k} [GrpObj A]
/-- On lifts of the identity the group product adds tangent vectors.
First check the two coordinate inclusions by restriction to the axes,
then pull back along the linear map with components f and g. -/
lemma tangent_add (t : infinitesimalSpec k K K ⟶ A) (ht : zeroSection k ≫ t = 1) (f g : K →ₗ[K] K) :
    linearSpecMap k (f + g) ≫ t = (linearSpecMap k f ≫ t) * (linearSpecMap k g ≫ t) := by
  let i := LinearMap.inl K K K
  let j := LinearMap.inr K K K
  have h : linearSpecMap k (i + j) ≫ t = (linearSpecMap k i ≫ t) * (linearSpecMap k j ≫ t) := by
    apply twoDirections_ext
    · simp only [comp_mul, linearSpecMap_comp_assoc, i, j, LinearMap.comp_add,
        LinearMap.fst_comp_inl, LinearMap.fst_comp_inr, add_zero, linearSpecMap_zero,
        Category.assoc, ht, comp_one, _root_.mul_one]
    · simp only [comp_mul, linearSpecMap_comp_assoc, i, j, LinearMap.comp_add,
        LinearMap.snd_comp_inl, LinearMap.snd_comp_inr, zero_add, linearSpecMap_zero,
        Category.assoc, ht, comp_one, _root_.one_mul]
  have e := congrArg (fun a => linearSpecMap k (f.coprod g) ≫ a) h
  rw [comp_mul, ← Category.assoc, ← Category.assoc, ← Category.assoc,
    linearSpecMap_comp, linearSpecMap_comp, linearSpecMap_comp,
    LinearMap.comp_add] at e
  simpa [i, j] using e

abbrev scale (a : K) := a • (LinearMap.id : K →ₗ[K] K)

lemma tangent_pow (t : infinitesimalSpec k K K ⟶ A) (ht : zeroSection k ≫ t = 1) (n : ℕ) :
    t ^ n = linearSpecMap k (scale (n : K)) ≫ t := by
  induction n with
  | zero => simp [scale, linearSpecMap_zero, ht]
  | succ n ih =>
    rw [pow_succ, ih, Nat.cast_succ, scale, scale, add_smul, tangent_add t ht,
      one_smul, linearSpecMap_id, Category.id_comp]

abbrev IdentityTangent (A : SchemeOverRing k) [GrpObj A] (K : Type u) [Field K] [Algebra k K] :=
  { t : infinitesimalSpec k K K ⟶ A // zeroSection k ≫ t = 1 }

/-- Divide a lift by the constant lift of its reduction. -/
def translateTangent (p : FieldPoint A K) : Tangent p ≃ IdentityTangent A K where
  toFun t := by
    let a : infinitesimalSpec k K K ⟶ A := Over.homMk t.val t.property.2
    have e : zeroSection k ≫ a = p := Over.OverMorphism.ext t.property.1
    exact ⟨a / (projectionToField k ≫ p),
      by rw [comp_div, e, ← Category.assoc, zeroSection_projection, Category.id_comp, div_self']⟩
  invFun t := by
    let a := t.val * (projectionToField k ≫ p)
    have h : zeroSection k ≫ a = p := by
      unfold a
      rw [comp_mul, t.property, ← Category.assoc, zeroSection_projection, Category.id_comp, _root_.one_mul]
    exact ⟨a.left, congrArg (fun f => f.left) h, Over.w a⟩
  left_inv t := by
    apply Subtype.ext
    change ((Over.homMk (U := infinitesimalSpec k K K) (V := A) t.val t.property.2 /
      (projectionToField k ≫ p)) * (projectionToField k ≫ p)).left = _
    rw [div_mul_cancel]
    rfl
  right_inv t := by
    apply Subtype.ext
    change (t.val * (projectionToField k ≫ p)) / (projectionToField k ≫ p) = t.val
    rw [mul_div_cancel_right]

lemma translateTangent_multiplication [IsCommMonObj A] (p : FieldPoint A K) (t : Tangent p) (n : ℕ) :
    (translateTangent _ (tangentMap (intMultiplication A n) p t)).val =
      linearSpecMap k (scale (n : K)) ≫ (translateTangent p t).val := by
  rw [← tangent_pow _ (translateTangent p t).property]
  let a : infinitesimalSpec k K K ⟶ A := Over.homMk t.val t.property.2
  change (a ≫ intMultiplication A n) / (projectionToField k ≫ p ≫ intMultiplication A n) =
    (a / (projectionToField k ≫ p)) ^ n
  rw [← Category.assoc, intMultiplication, comp_zpow, comp_zpow, Category.comp_id, Category.comp_id,
    zpow_natCast, zpow_natCast, div_pow]

lemma scale_cancel (a : K) (ha : a ≠ 0) :
    linearSpecMap k (scale a⁻¹) ≫ linearSpecMap k (scale a) = 𝟙 _ := by
  rw [linearSpecMap_comp, show (scale a⁻¹).comp (scale a) = LinearMap.id by
    ext; simp [scale, ha], linearSpecMap_id]

lemma tangent_unit [IsCommMonObj A] (p : FieldPoint A K) (n : ℕ) (hn : (n : K) ≠ 0) :
    Function.Bijective (tangentMap (intMultiplication A n) p) := by
  constructor
  · intro t u h
    have e := congrArg (fun v => (translateTangent (p ≫ intMultiplication A n) v).val) h
    rw [translateTangent_multiplication, translateTangent_multiplication] at e
    apply (translateTangent p).injective
    apply Subtype.ext
    simpa only [← Category.assoc, scale_cancel _ hn, Category.id_comp] using
      congrArg (fun a => linearSpecMap k (scale (n : K)⁻¹) ≫ a) e
  · intro t
    let v := translateTangent (p ≫ intMultiplication A n) t
    let w : IdentityTangent A K := ⟨linearSpecMap k (scale (n : K)⁻¹) ≫ v.val,
      by rw [zeroSection_linearSpecMap_assoc, v.property]⟩
    refine ⟨(translateTangent p).symm w, (translateTangent _).injective (Subtype.ext ?_)⟩
    rw [translateTangent_multiplication, Equiv.apply_symm_apply]
    change linearSpecMap k _ ≫ linearSpecMap k _ ≫ v.val = v.val
    have e := scale_cancel (k := k) (n : K)⁻¹ (inv_ne_zero hn)
    rw [_root_.inv_inv] at e
    rw [← Category.assoc, e, Category.id_comp]

/-- Test at the canonical residue field point of each point of the source. -/
lemma etale_of_tangent_bijective {X Y : SchemeOverRing k} [Smooth X.hom] [Smooth Y.hom] (f : X ⟶ Y)
    (h : ∀ (K : Type u) [Field K] [Algebra k K] (p : FieldPoint X K),
      Function.Bijective (tangentMap f p)) : Etale f.left := by
  have he : etaleLocus f.left = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨r, hr⟩ := Spec.map_surjective (X.left.fromSpecResidueField x ≫ X.hom)
    let := r.hom.toAlgebra
    let p : FieldPoint X (X.left.residueField x) :=
      Over.homMk (X.left.fromSpecResidueField x) hr.symm
    have e := (tangentConverse f p (h _ p).2).2 (h _ p).1
    change X.left.fromSpecResidueField x _ ∈ etaleLocus f.left at e
    simpa using e
  have e := etaleOnEtaleLocus f.left
  rw [he, ← Scheme.topIso_hom, MorphismProperty.cancel_left_of_respectsIso @Etale] at e
  exact e

open TopologicalSpace
/-- The identity section of an étale group over a field has clopen image. -/
lemma zeroDimension [IsIntegral A.left] [Etale A.hom] : schemeDimension A.left = 0 := by
  let e : Spec (.of k) ⟶ A.left := (groupUnit A).left
  have he : e ≫ A.hom = 𝟙 _ := Over.w (groupUnit A)
  have : IsClosedImmersion e := isClosedImmersion_of_comp_eq_id _ _ he
  have : Etale (e ≫ A.hom) := by rw [he]; infer_instance
  have := Etale.of_comp e A.hom
  have hc : IsClopen (Set.range e) :=
    ⟨e.isClosedMap.isClosed_range, e.isOpenMap.isOpen_range⟩
  have hs := Set.range_eq_univ.mp ((isClopen_iff.mp hc).resolve_left (Set.range_nonempty e).ne_empty)
  have : Subsingleton A.left := hs.subsingleton
  unfold schemeDimension topologicalKrullDim
  rw [Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := A.left))]
  exact Order.krullDim_eq_zero

lemma etaleZero [IsIntegral A.left] (h : schemeDimension A.left = 0) : Etale A.hom := by
  unfold schemeDimension topologicalKrullDim at h
  rw [Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := A.left))] at h
  have hs (x : A.left) : x = genericPoint A.left :=
    ((show x ⤳ genericPoint A.left from
      Order.krullDim_nonpos_iff_forall_isMax.mp h.le x (genericPoint_specializes x)).antisymm
        (genericPoint_specializes x)).eq
  let e : Spec (.of k) ⟶ A.left := (groupUnit A).left
  have he : e ≫ A.hom = 𝟙 _ := Over.w (groupUnit A)
  have : IsClosedImmersion e := isClosedImmersion_of_comp_eq_id _ _ he
  have : Surjective e := ⟨fun x => ⟨IsLocalRing.closedPoint k, (hs _).trans (hs x).symm⟩⟩
  have := isIso_of_isClosedImmersion_of_surjective e
  have := isIso_of_hom_comp_eq_id e he
  infer_instance

/-- When n vanishes, injectivity forces every tangent space to be trivial.
Thus the structure morphism itself is étale. -/
lemma etaleBase_of_etale_multiplication [Smooth A.hom] [IsCommMonObj A] (n : ℕ) (hn : (n : k) = 0)
    [Etale (intMultiplication A n).left] : Etale A.hom := by
  let B : SchemeOverRing k := Over.mk (𝟙 _)
  have : Smooth B.hom := inferInstanceAs (Smooth (𝟙 (Spec (.of k))))
  let f : A ⟶ B := Over.homMk A.hom (Category.comp_id _)
  change Etale f.left
  apply etale_of_tangent_bijective
  intro K _ _ p
  have hz : (n : K) = 0 := by simpa using congrArg (algebraMap k K) hn
  let m := intMultiplication A n
  have hi := (Local.tangentBijectiveOfEtaleAt m p
    ((memEtaleLocus _ _).mpr ⟨⊤, trivial, inferInstance⟩)).1
  have hs : Subsingleton (Tangent p) := by
    constructor
    intro t u
    apply hi
    apply (translateTangent _).injective
    apply Subtype.ext
    unfold m
    rw [translateTangent_multiplication, translateTangent_multiplication, hz]
    simp [scale, linearSpecMap_zero, (translateTangent p t).property, (translateTangent p u).property]
  constructor
  · exact Function.injective_of_subsingleton _
  · intro t
    let v : Tangent p := (translateTangent p).symm ⟨1, comp_one _⟩
    refine ⟨v, Subtype.ext ?_⟩
    have e := t.property.2
    change t.val ≫ 𝟙 _ = _ at e
    rw [Category.comp_id] at e
    exact v.property.2.trans e.symm

lemma etaleIff (h : IsAbelianVariety A) (g : ℕ) (hg : schemeDimension A.left = g) (n : ℕ) :
    Etale (intMultiplication A n).left ↔ g = 0 ∨ IsUnit (n : k) := by
  obtain ⟨hs, hc, -⟩ := MOD01.structureTheorem A h
  have : GeometricallyIntegral A.hom := h.2
  have : IsIntegral A.left := GeometricallyIntegral.isIntegral_of_subsingleton A.hom
  constructor
  · intro he
    by_cases hn : (n : k) = 0
    · have := etaleBase_of_etale_multiplication (A := A) n hn
      left
      exact Nat.cast_injective (R := WithBot ℕ∞)
        (hg.symm.trans ((zeroDimension (A := A)).trans Nat.cast_zero.symm))
    · exact .inr (isUnit_iff_ne_zero.mpr hn)
  · rintro (rfl|hn)
    · have := etaleZero (A := A) (by simpa using hg)
      have : Etale ((intMultiplication A n).left ≫ A.hom) := by rw [Over.w]; infer_instance
      exact Etale.of_comp _ A.hom
    · apply etale_of_tangent_bijective
      intro K _ _ p
      apply tangent_unit
      simpa using (hn.map (algebraMap k K)).ne_zero

theorem multiplication : Specs.GeoVolumeTwo.MOD03.multiplication.{u} := by
  intro k _ A _ h g hg n hn
  obtain ⟨hf,hs,hr,-⟩ := MultRank.multiplication A h g hg n hn
  exact ⟨hf,hs,hr,etaleIff h g hg n⟩

end GeoVolumeTwo.MOD03
