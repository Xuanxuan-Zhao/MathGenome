import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DualSmooth
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.AbelianHOne
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.PicTangent
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MOD01
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.Dimension
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GeoVolumeTwo GeoVolumeTwo.PicDeformation
open GeoVolumeTwo.Rigid GeoVolumeTwo.TranslationKernel
open scoped MonObj GrpObj TensorProduct
universe u
noncomputable section
namespace GeoVolumeTwo.DualSmooth
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- Flat surjections have faithfully flat local maps, so reducedness descends. -/
lemma reduced {X Y : Scheme.{u}} (f : X ⟶ Y) [Flat f] [Surjective f] [IsReduced X] :
    IsReduced Y := by
  apply +allowSynthFailures isReduced_of_isReduced_stalk
  intro y
  obtain ⟨x,rfl⟩ := (inferInstance : Surjective f).surj y
  algebraize [(f.stalkMap x).hom]
  have h : Module.FaithfullyFlat (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) :=
    @Module.FaithfullyFlat.of_flat_of_isLocalHom _ _ _ _ _ _ _
      (Flat.stalkMap f x) (f.toLRSHom.prop x)
  exact isReduced_of_injective (f.stalkMap x).hom (RingHom.FaithfullyFlat.injective h)

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

lemma integral {A D : SchemeOverRing k} [GeometricallyIntegral A.hom]
    (q : A ⟶ D) [Flat q.left] [Surjective q.left] [GeometricallyIrreducible D.hom] :
    GeometricallyIntegral D.hom := by
  have : GeometricallyReduced D.hom := by
    constructor
    intro K _ y Z f g h
    have sq := (IsPullback.of_hasPullback q.left f).paste_vert h
    rw [Over.w] at sq
    have := GeometricallyIntegral.geometrically_isIntegral y _ _ sq
    exact reduced (pullback.snd q.left f)
  exact GeometricallyIntegral.of_geometricallyReduced_of_geometricallyIrreducible _

open TrivSqZeroExt
section
variable (k F) (M : Type u) [AddCommGroup M] [Module F M] [Module Fᵐᵒᵖ M]
  [IsCentralScalar F M] [SMulCommClass F Fᵐᵒᵖ M] [Module.Finite F M]
  [Module k M] [IsScalarTower k F M]

/-- The split Artin test ring with square-zero ideal M. -/
def split : Layer k F where
  B := TrivSqZeroExt F M
  R := F
  art := by
    apply isArtinian_of_tower F
    apply isArtinian_of_injective ((fstHom F F M).toLinearMap.prod (sndHom F M))
    intro x y h
    exact TrivSqZeroExt.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  localB := by
    apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
    intro x
    simp only [isUnit_iff_isUnit_fst, fst_sub, fst_one]
    exact IsLocalRing.isUnit_or_isUnit_one_sub_self _
  q := (fstHom F F M).restrictScalars k
  res := AlgHom.id k F
  onto := fun x => ⟨inl x,rfl⟩
  residue := Function.surjective_id
  I := M
  inc := (inrHom F M).toAddMonoidHom
  inj := fun _ _ h => congrArg TrivSqZeroExt.snd h
  ker := by
    intro b
    constructor
    · intro h
      exact ⟨b.snd, TrivSqZeroExt.ext h.symm rfl⟩
    · rintro ⟨i,rfl⟩
      rfl
  action := by
    intro b i
    change b * inr i = inr (b.fst • i)
    ext <;> simp
end

abbrev V (F : Type u) (n : ℕ) := Fin n → F
variable {n : ℕ}
def push (k : Type u) [Field k] [Algebra k F] (l : V F n →ₗ[F] F) :
    TrivSqZeroExt F (V F n) →ₐ[k] TrivSqZeroExt F F :=
  (TrivSqZeroExt.map l).restrictScalars k

def change (l : V F n →ₗ[F] F) :
    Change (split k F (V F n)) (split k F F) where
  top := push k l
  bot := AlgHom.id k F
  lin := l
  square := TrivSqZeroExt.fst_map l
  closed := fun _ => rfl
  kernel := TrivSqZeroExt.map_inr l

def contract {W : Type u} [AddCommGroup W] [Module F W] (t : W ⊗[F] V F n) :
    (V F n →ₗ[F] F) →ₗ[F] W ⊗[F] F where
  toFun l := TensorProduct.map LinearMap.id l t
  map_add' l m := by rw [TensorProduct.map_add_right]; rfl
  map_smul' a l := by rw [TensorProduct.map_smul_right]; rfl

lemma full {W : Type u} [AddCommGroup W] [Module F W] (t : W ⊗[F] V F n)
    (h : Module.rank F W ≤ (n : Cardinal)) (hi : Function.Injective (contract t)) :
    Function.Surjective (contract t) := by
  have : Module.Finite F W := by
    let b := Module.Free.chooseBasis F W
    let := (b.nonempty_fintype_index_of_rank_lt_aleph0
      (h.trans_lt Cardinal.natCast_lt_aleph0)).some
    exact Module.Finite.of_basis b
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (le_antisymm (LinearMap.finrank_le_finrank_of_injective hi) ?_)).mp hi
  rw [(TensorProduct.rid F W).finrank_eq, Module.finrank_linearMap_self]
  simpa [V] using Module.finrank_le_of_rank_le h


/-- Apply j to a single point with n independent infinitesimal directions.
Naturality identifies its evaluations along all linear forms with contraction
of one tensor. The monomorphism makes this contraction injective. -/
lemma tangent {A D : SchemeOverRing k} [GrpObj A] [GrpObj D]
    (j : ∀ T : SchemeOverRing k, (T ⟶ D) → P A T)
    (hi : ∀ T, Function.Injective (j T))
    (hn : ∀ (T U : SchemeOverRing k) (f : U ⟶ T) b, j U (f ≫ b) = pull f (j T b))
    {X : SchemeOverRing F} (d : Delta A X) (hp : Principal A X d) (hd : Natural A X d)
    (h : Module.rank F (H X) ≤ (n : Cardinal))
    (v : test k (TrivSqZeroExt F (V F n)) ⟶ D)
    (hv : arrow (split k F (V F n)).q ≫ v = 1)
    (hm : Function.Injective (fun l : V F n →ₗ[F] F => arrow (push k l) ≫ v))
    (z : P A (test k (TrivSqZeroExt F F)))
    (hz : pull (arrow (split k F F).q) z = j _ 1) :
    ∃! w : test k (TrivSqZeroExt F F) ⟶ D, arrow (split k F F).q ≫ w = 1 ∧ j _ w = z := by
  let B := split k F (V F n)
  let E := split k F F
  let a := j (test k F) 1
  let x : Fiber B A a := ⟨j _ 1, by rw [← hn, MonObj.comp_one]; rfl⟩
  let y : Fiber B A a := ⟨j _ v, by rw [← hn, hv]; rfl⟩
  let u : Fiber E A a := ⟨j _ 1, by rw [← hn, MonObj.comp_one]; rfl⟩
  let w (l : V F n →ₗ[F] F) := arrow (push k l) ≫ v
  have red (l : V F n →ₗ[F] F) : arrow E.q ≫ w l = 1 := by
    have e : arrow E.q ≫ arrow (push k l) = arrow B.q := by
      ext1
      change Spec.map _ ≫ Spec.map _ = Spec.map _
      rw [← Spec.map_comp]
      congr 1
      ext b
      exact TrivSqZeroExt.fst_map l b
    unfold w
    rw [← Category.assoc, e]
    exact hv
  let b (l : V F n →ₗ[F] F) : Fiber E A a := ⟨j _ (w l), by rw [← hn, red]; rfl⟩
  let t : H X ⊗[F] V F n := d B a x y
  have eq (l : V F n →ₗ[F] F) : contract t l = d E a u (b l) := by
    symm
    apply hd B E (change l) a a x y u (b l)
    · change pull _ (j _ 1) = j _ 1
      rw [← hn, MonObj.comp_one]
    · exact (hn _ _ _ _).symm
  have inj := (hp E a u).1.1
  have hc : Function.Injective (contract t) := by
    intro l m e
    rw [eq,eq] at e
    exact hm (hi _ (congrArg Subtype.val (inj e)))
  obtain ⟨l,hl⟩ := full t h hc (d E a u ⟨z,hz⟩)
  rw [eq] at hl
  exact ⟨w l, ⟨red l, congrArg Subtype.val (inj hl)⟩,
    fun w' hw' => hi _ (hw'.2.trans (congrArg Subtype.val (inj hl)).symm)⟩

open IsLocalRing
section
variable {R : Type u} [CommRing R] [IsLocalRing R] [Algebra F R] (p : R →ₐ[F] F)

lemma ker (x : R) : p x = 0 ↔ x ∈ maximalIdeal R := by
  rw [← ker_eq_maximalIdeal p.toRingHom (fun y => ⟨algebraMap F R y,p.commutes y⟩)]
  rfl

include p in
lemma resSurj : Function.Surjective (algebraMap F (ResidueField R)) := by
  intro y
  obtain ⟨x,rfl⟩ := residue_surjective y
  refine ⟨p x, ?_⟩
  change residue R (algebraMap F R (p x)) = residue R x
  rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, ← ker p, map_sub, p.commutes, Algebra.algebraMap_self_apply, sub_self]

def diff (x : R) : maximalIdeal R :=
  ⟨x - algebraMap F R (p x), (ker p _).mp (by rw [map_sub,p.commutes, Algebra.algebraMap_self_apply, sub_self])⟩

lemma prodDiff (x y : R) :
    diff p (x*y) = x • diff p y + algebraMap F R (p y) • diff p x := by
  ext
  simp [diff, Algebra.smul_def]
  ring

variable [IsNoetherianRing R]
abbrev edim (R : Type u) [CommRing R] [IsLocalRing R] :=
  Module.finrank (ResidueField R) (CotangentSpace R)

def coords : maximalIdeal R →+ V F (edim R) :=
  let e := RingEquiv.ofBijective (algebraMap F (ResidueField R))
    ⟨(algebraMap F (ResidueField R)).injective, resSurj p⟩
  let b := (Module.finBasis (ResidueField R) (CotangentSpace R)).equivFun
  { toFun := fun x i => e.symm (b (toCotangentSpace R x) i)
    map_zero' := by ext; simp
    map_add' := by intros; ext; simp }

lemma coords_surj : Function.Surjective (coords p) := by
  intro y
  let b := (Module.finBasis (ResidueField R) (CotangentSpace R)).equivFun
  obtain ⟨x,hx⟩ := (maximalIdeal R).toCotangent_surjective
    (b.symm (fun i => algebraMap F (ResidueField R) (y i)))
  refine ⟨x, ?_⟩
  funext i
  simp only [coords, AddMonoidHom.coe_mk, ZeroHom.coe_mk, toCotangentSpace_apply, hx, b, LinearEquiv.apply_symm_apply]
  exact RingEquiv.symm_apply_apply _ _

lemma coords_smul (r : R) (x : maximalIdeal R) :
    coords p (r • x) = p r • coords p x := by
  have he : residue R r = algebraMap F (ResidueField R) (p r) := by
    change residue R r = residue R (algebraMap F R (p r))
    rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, ← ker p, map_sub,p.commutes, Algebra.algebraMap_self_apply, sub_self]
  funext i
  unfold coords
  simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_smulₛₗ, he, Pi.smul_apply,
    smul_eq_mul, map_mul]
  simp [RingEquiv.symm_apply_eq]

/-- The universal first-order expansion at an augmented local algebra,
with the linear term written in coordinates on the cotangent space. -/
def jet : R →ₐ[F] TrivSqZeroExt F (V F (edim R)) where
  toFun x := (p x, coords p (diff p x))
  map_zero' := by
    have h : diff p 0 = 0 := by ext; simp [diff]
    apply TrivSqZeroExt.ext <;> simp [h]
  map_one' := by
    have h : diff p 1 = 0 := by ext; simp [diff]
    apply TrivSqZeroExt.ext <;> simp [h]
  map_add' x y := by
    have h : diff p (x+y) = diff p x + diff p y := by ext; simp [diff]; ring
    apply TrivSqZeroExt.ext <;> simp [h]
  map_mul' x y := by
    apply TrivSqZeroExt.ext
    · exact map_mul p x y
    · rw [snd_mul, snd_mk, prodDiff, map_add, coords_smul, coords_smul, p.commutes]
      simp
  commutes' x := by
    have h : diff p (algebraMap F R x) = 0 := by ext; simp [diff]
    apply TrivSqZeroExt.ext <;> simp [h,algebraMap_eq_inl]

lemma jet_surj : Function.Surjective (fun x => (jet p x).snd) := by
  intro z
  obtain ⟨x,hx⟩ := coords_surj p z
  have h : diff p x.val = x := by
    ext
    simp [diff,(ker p _).mpr x.property]
  exact ⟨x.val, by change coords p (diff p x.val) = z; rw [h,hx]⟩
end

open SchemeFoundations.Specs.IntegralSchemeDimension
/-- At a rational point the residue field has transcendence degree zero.
The dimension formula and the height theorem therefore give at least
dim X independent directions. Only this lower bound is needed. -/
lemma localJets (dim : stalkDimensionType.{u}) (X : Scheme.{u}) [IsIntegral X]
    (f : X ⟶ Spec (.of F)) [LocallyOfFiniteType f] [QuasiCompact f]
    (a : Spec (.of F) ⟶ X) (ha : a ≫ f = 𝟙 _) :
    ∃ (n : ℕ) (v : Spec (.of (TrivSqZeroExt F (V F n))) ⟶ X),
      topologicalKrullDim X ≤ (n : WithBot ℕ∞) ∧
      v ≫ f = Spec.map (CommRingCat.ofHom (algebraMap F (TrivSqZeroExt F (V F n)))) ∧
      Spec.map (CommRingCat.ofHom (fstHom F F (V F n)).toRingHom) ≫ v = a ∧
      Function.Injective (fun l : V F n →ₗ[F] F =>
        Spec.map (CommRingCat.ofHom (TrivSqZeroExt.map l).toRingHom) ≫ v) := by
  let x := a (closedPoint F)
  let R := X.presheaf.stalk x
  let i : CommRingCat.of F ⟶ R :=
    (Scheme.ΓSpecIso _).inv ≫ f.appTop ≫ X.presheaf.germ ⊤ x trivial
  let : Algebra F R := i.hom.toAlgebra
  have hf : X.fromSpecStalk x ≫ f = Spec.map i := by
    unfold i
    rw [Spec.map_comp, Spec.map_comp, ← Scheme.fromSpecStalk_toSpecΓ_assoc,
      ← Scheme.toSpecΓ_naturality, Category.assoc, Category.assoc f, toSpecΓ_SpecMap_ΓSpecIso_inv,
      Category.comp_id]
  let r : R ⟶ CommRingCat.of F := Scheme.stalkClosedPointTo a
  have hr : Spec.map r ≫ X.fromSpecStalk x = a := Scheme.Spec_stalkClosedPointTo_fromSpecStalk a
  have hir : i ≫ r = 𝟙 _ := by
    apply Spec.map_injective
    rw [Spec.map_comp, ← hf, ← Category.assoc, hr, ha, Spec.map_id]
  let p : R →ₐ[F] F := { r.hom with commutes' := fun y => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hir) y }
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  let n := edim R
  let j : R ⟶ CommRingCat.of (TrivSqZeroExt F (V F n)) :=
    CommRingCat.ofHom (jet p).toRingHom
  refine ⟨n, Spec.map j ≫ X.fromSpecStalk x, ?_, ?_, ?_, ?_⟩
  · let := residueFieldAlgebra f x
    have hs : Function.Surjective (algebraMap F (X.residueField x)) := resSurj p
    have : Module.Finite F (X.residueField x) :=
      Module.Finite.of_surjective (Algebra.linearMap F (X.residueField x)) hs
    obtain ⟨d,b,c,hd,hb,hc,he⟩ := dim F X f x
    rw [trdeg_eq_zero] at hc
    have : c = 0 := by exact_mod_cast hc.symm
    subst c
    rw [Nat.add_zero] at he
    subst d
    rw [hd, ← hb]
    have ht := ringKrullDim_le_spanFinrank_maximalIdeal R
    rw [spanFinrank_maximalIdeal_eq_finrank_cotangentSpace] at ht
    exact ht
  · rw [Category.assoc, hf, ← Spec.map_comp]
    congr 1
    ext1; apply RingHom.ext; intro z
    exact (jet p).commutes z
  · rw [← Category.assoc, ← Spec.map_comp]
    exact hr
  · intro l m h
    dsimp only at h
    rw [← Category.assoc, ← Category.assoc, cancel_mono, ← Spec.map_comp, ← Spec.map_comp] at h
    have eq := Spec.map_injective h
    apply LinearMap.ext; intro y
    obtain ⟨z,hz⟩ := jet_surj p y
    have e : TrivSqZeroExt.map l (jet p z) = TrivSqZeroExt.map m (jet p z) :=
      DFunLike.congr_fun (congrArg CommRingCat.Hom.hom eq) z
    simpa only [snd_map, hz] using congrArg TrivSqZeroExt.snd e

/-- Descend the test point from the field extension by projection.
The second projection is fixed, so distinct evaluations remain distinct. -/
lemma relativeJets (dim : stalkDimensionType.{u}) (D : SchemeOverRing k) [GrpObj D]
    [IsProper D.hom] [GeometricallyIntegral D.hom] (F : Type u) [Field F] [Algebra k F] :
    ∃ (n : ℕ) (v : test k (TrivSqZeroExt F (V F n)) ⟶ D),
      topologicalKrullDim ↑(pullback D.hom (test k F).hom) ≤ (n : WithBot ℕ∞) ∧
      arrow (split k F (V F n)).q ≫ v = 1 ∧
      Function.Injective (fun l : V F n →ₗ[F] F => arrow (push k l) ≫ v) := by
  let b := (test k F).hom
  let X := pullback D.hom b
  let f := pullback.snd D.hom b
  let r := pullback.fst D.hom b
  let a : (test k F).left ⟶ X :=
    pullback.lift (1 : test k F ⟶ D).left (𝟙 _) (by rw [Over.w, Category.id_comp])
  have ha : a ≫ f = 𝟙 _ := pullback.lift_snd _ _ _
  have : IsIntegral X := GeometricallyIntegral.geometrically_isIntegral b r f
    (IsPullback.of_hasPullback _ _)
  obtain ⟨n,v,hv,hf,hr,hi⟩ := localJets dim X f a ha
  let w : test k (TrivSqZeroExt F (V F n)) ⟶ D :=
    Over.homMk (v ≫ r) (by
      rw [Category.assoc, show r ≫ D.hom = f ≫ b from pullback.condition,
        ← Category.assoc,hf]
      unfold b
      simp only [test, Over.mk_hom, ← Spec.map_comp]
      rfl)
  refine ⟨n,w,hv,?_,?_⟩
  · ext1
    change Spec.map (CommRingCat.ofHom (fstHom F F (V F n)).toRingHom) ≫ v ≫ r = _
    rw [← Category.assoc,hr]
    exact pullback.lift_fst _ _ _
  · intro l m e
    apply hi
    apply pullback.hom_ext
    · rw [Category.assoc,Category.assoc]
      exact congrArg Over.Hom.left e
    · rw [Category.assoc,Category.assoc,hf,← Spec.map_comp, ← Spec.map_comp]
      congr 1
      ext1
      apply RingHom.ext
      intro z
      exact ((TrivSqZeroExt.map l).commutes z).trans ((TrivSqZeroExt.map m).commutes z).symm

lemma conclude (dim : stalkDimensionType.{u}) (idim : dimensionType.{u})
    (bc : Specs.SchemeFoundations.FieldExtensionDimension.dimensionBaseChangeType.{u})
    (bound : Specs.GeoVolumeTwo.AbelianHOne.dimensionBound.{u})
    (defm : Specs.GeoVolumeTwo.PicTangent.deformation.{u})
    (structureThm : Specs.GeoVolumeTwo.MOD01.structureTheorem.{u}) :
    Specs.GeoVolumeTwo.DualSmooth.result.{u} := by
  intro k _ A D _ _ hA q hq hs hp hg hdim j hi ho hn
  have : GeometricallyIntegral A.hom := hA.2
  have : IsProper A.hom := hA.1
  have hd := integral q
  have hD : IsAbelianVariety D := ⟨hp,hd⟩
  obtain ⟨sm,_,pr⟩ := structureThm D hD
  refine ⟨sm,hD,pr,?_⟩
  intro F _ _
  let b := (test k F).hom
  let X : SchemeOverRing F := (baseChange b).obj A
  let : GrpObj X := changeGroup A b
  have hx : IsAbelianVariety X :=
    ⟨inferInstanceAs (IsProper (pullback.snd A.hom b)),
      inferInstanceAs (GeometricallyIntegral (pullback.snd A.hom b))⟩
  obtain ⟨d,hpr,hna,_⟩ := defm A hA X (pullback.fst A.hom b) (IsPullback.of_hasPullback _ _)
  obtain ⟨n,v,hdn,hv,hm⟩ := relativeJets dim D F
  have : IsIntegral A.left := GeometricallyIntegral.isIntegral_of_subsingleton A.hom
  obtain ⟨g,hg',_⟩ := idim k A.left A.hom
  have hb := bound X hx g ((bc k F A.hom).trans hg')
  have hgn : g ≤ n := by
    have hh := calc
      (g : WithBot ℕ∞) = schemeDimension D.left := hg'.symm.trans hdim.symm
      _ = topologicalKrullDim ↑(pullback D.hom b) := (bc k F D.hom).symm
      _ ≤ (n : WithBot ℕ∞) := hdn
    exact_mod_cast hh
  intro r z hz
  exact tangent j hi hn d hpr hna (hb.trans (Nat.cast_le.mpr hgn)) v hv hm z
    (hz.trans (ho _).symm)

theorem result : Specs.GeoVolumeTwo.DualSmooth.result.{u} :=
  conclude Dimension.stalkDimension Dimension.integralDimension Dimension.dimensionBaseChange
    AbelianHOne.dimensionBound PicTangent.deformation (@MOD01.structureTheorem)

end GeoVolumeTwo.DualSmooth
