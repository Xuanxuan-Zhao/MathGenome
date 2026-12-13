import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaLocSys
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaSheetFieldNorm
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Unramified.Field
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

open AlgebraicGeometry CategoryTheory Limits Opposite
open SchemeFoundations.Specs.IntegralCurves (genericStalkMap map_genericPoint)
open GeoVolumeTwo.Etale
universe u
noncomputable section
namespace GeoVolumeTwo.EtaSheetFieldNorm
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]

variable (f : Y ⟶ X) [IsDominant f] [IsFinite f] [AlgebraicGeometry.Etale f]

omit [AlgebraicGeometry.Etale f] in
lemma fieldFinite :
    letI := (genericStalkMap f).hom.toAlgebra
    Module.Finite X.functionField Y.functionField := by
  let := (genericStalkMap f).hom.toAlgebra
  have h : (genericStalkMap f).hom.QuasiFinite := by
    unfold genericStalkMap
    rw [CommRingCat.hom_comp]
    apply RingHom.QuasiFinite.comp (f.quasiFiniteAt _)
    exact RingHom.QuasiFinite.of_finite (RingHom.Finite.of_surjective _
      (X.presheaf.stalkCongr (Inseparable.of_eq
        (map_genericPoint f).symm)).commRingCatIsoToRingEquiv.surjective)
  have : Algebra.QuasiFinite X.functionField Y.functionField := h
  exact Module.Finite.of_quasiFinite

lemma fieldSeparable :
    letI := (genericStalkMap f).hom.toAlgebra
    Algebra.IsSeparable X.functionField Y.functionField := by
  let := (genericStalkMap f).hom.toAlgebra
  have := fieldFinite f
  have h : (genericStalkMap f).hom.FormallyUnramified := by
    unfold genericStalkMap
    rw [CommRingCat.hom_comp]
    exact RingHom.FormallyUnramified.comp (.of_surjective
      (X.presheaf.stalkCongr (Inseparable.of_eq
        (map_genericPoint f).symm)).commRingCatIsoToRingEquiv.surjective)
      (FormallyUnramified.stalkMap f _)
  have : Algebra.FormallyUnramified X.functionField Y.functionField := h
  exact Algebra.FormallyUnramified.isSeparable _ _

omit [IsFinite f] [AlgebraicGeometry.Etale f] in
lemma generic_comp :
    Spec.map (genericStalkMap f) ≫ X.fromSpecStalk (genericPoint X) =
      Y.fromSpecStalk (genericPoint Y) ≫ f := by
  unfold genericStalkMap
  rw [Spec.map_comp, Category.assoc, TopCat.Presheaf.stalkCongr_hom,
    Scheme.SpecMap_stalkSpecializes_fromSpecStalk, Scheme.SpecMap_stalkMap_fromSpecStalk]

omit [AlgebraicGeometry.Etale f] in
lemma over_generic (y : Y) (hy : f y = genericPoint X) : y = genericPoint Y := by
  let S := f ⁻¹' {genericPoint X}
  have : DiscreteTopology S := isDiscrete_iff_discreteTopology.mp (f.isDiscrete_preimage_singleton _)
  let a : S := ⟨genericPoint Y, map_genericPoint f⟩
  let b : S := ⟨y,hy⟩
  have h : a ⤳ b := Topology.IsInducing.subtypeVal.specializes_iff.mp (genericPoint_specializes _)
  exact congrArg Subtype.val h.eq.symm

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω]

def atGeneric (φ : X.functionField ⟶ CommRingCat.of Ω) : Point X Ω :=
  Spec.map φ ≫ X.fromSpecStalk (genericPoint X)

lemma atGeneric_apply (φ : X.functionField ⟶ CommRingCat.of Ω)
    (x : Spec (CommRingCat.of Ω)) : atGeneric φ x = genericPoint X := by
  unfold atGeneric
  rw [Scheme.Hom.comp_apply]
  apply Inseparable.eq (Specializes.antisymm _ (genericPoint_specializes _))
  change _ ∈ {y : X | y ⤳ genericPoint X}
  rw [← Scheme.range_fromSpecStalk]
  exact ⟨_,rfl⟩

lemma atGeneric_inj : Function.Injective (atGeneric (X := X) (Ω := Ω)) := by
  intro a b h
  exact Spec.map_injective ((cancel_mono (X.fromSpecStalk (genericPoint X))).mp h)

lemma atGeneric_exists (t : Point X Ω)
    (ht : t (IsLocalRing.closedPoint Ω) = genericPoint X) :
    ∃ φ : X.functionField ⟶ CommRingCat.of Ω, atGeneric φ = t := by
  suffices ∀ x : X, t (IsLocalRing.closedPoint Ω) = x →
      ∃ φ : X.presheaf.stalk x ⟶ CommRingCat.of Ω, Spec.map φ ≫ X.fromSpecStalk x = t from
    this _ ht
  rintro _ rfl
  exact ⟨Scheme.stalkClosedPointTo t, Scheme.Spec_stalkClosedPointTo_fromSpecStalk t⟩

omit [IsFinite f] [AlgebraicGeometry.Etale f] in
lemma atGeneric_comp (φ : Y.functionField ⟶ CommRingCat.of Ω) :
    atGeneric (X := Y) φ ≫ f = atGeneric (X := X) (genericStalkMap f ≫ φ) := by
  unfold atGeneric
  rw [Spec.map_comp, Category.assoc, Category.assoc, generic_comp]

section Embed
variable (Ω) [Algebra X.functionField Ω]

abbrev geom : Point X Ω :=
  atGeneric (X := X) (CommRingCat.ofHom (algebraMap X.functionField Ω))

/-- Send a function-field embedding to its geometric point over the generic point. -/
def embeddingLift :
    letI := (genericStalkMap f).hom.toAlgebra
    (Y.functionField →ₐ[X.functionField] Ω) → Lifts f (geom (X := X) Ω) := by
  let := (genericStalkMap f).hom.toAlgebra
  intro σ
  refine ⟨atGeneric (X := Y) (CommRingCat.ofHom σ.toRingHom), ?_⟩
  rw [atGeneric_comp]
  apply congrArg (atGeneric (X := X))
  exact CommRingCat.hom_ext (RingHom.ext fun x => σ.commutes x)

omit [AlgebraicGeometry.Etale f] in
lemma embeddingLift_bijective : Function.Bijective (embeddingLift f Ω) := by
  let := (genericStalkMap f).hom.toAlgebra
  constructor
  · intro a b h
    have e := atGeneric_inj (X := Y) (Ω := Ω) (a₁ := CommRingCat.ofHom a.toRingHom)
      (a₂ := CommRingCat.ofHom b.toRingHom) (congrArg Subtype.val h)
    exact AlgHom.ext fun x => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom e) x
  · intro t
    have ht : t.val (IsLocalRing.closedPoint Ω) = genericPoint Y := by
      apply over_generic f
      rw [← Scheme.Hom.comp_apply, t.property]
      exact atGeneric_apply _ _
    obtain ⟨φ,e⟩ := atGeneric_exists t.val ht
    have h := t.property
    rw [← e, atGeneric_comp] at h
    have k : genericStalkMap f ≫ φ = CommRingCat.ofHom (algebraMap X.functionField Ω) :=
      atGeneric_inj (X := X) h
    let σ : Y.functionField →ₐ[X.functionField] Ω :=
      { φ.hom with commutes' := fun x => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom k) x }
    exact ⟨σ, Subtype.ext e⟩

end Embed
section Eval
variable {T Z : Scheme.{u}}

def evaluate (t : Point T Ω) : Roots 0 T →+ Additive Ω :=
  { toFun := fun x => Additive.ofMul
      ((Scheme.ΓSpecIso (.of Ω)).hom (t.appTop x.toMul.val.val))
    map_zero' := by
      change Additive.ofMul ((Scheme.ΓSpecIso (.of Ω)).hom (t.appTop 1)) = Additive.ofMul 1
      rw [map_one, map_one]
    map_add' := by
      intro x y
      apply Additive.toMul.injective
      change (Scheme.ΓSpecIso (.of Ω)).hom (t.appTop (x.toMul.val.val * y.toMul.val.val)) =
        (Scheme.ΓSpecIso (.of Ω)).hom (t.appTop x.toMul.val.val) *
        (Scheme.ΓSpecIso (.of Ω)).hom (t.appTop y.toMul.val.val)
      rw [map_mul,map_mul] }

lemma eval_res (t : Point T Ω) (g : T ⟶ Z) (x : Roots 0 Z) :
    evaluate t (resRoot 0 g x) = evaluate (t ≫ g) x := by
  change _ = Additive.ofMul ((Scheme.ΓSpecIso (.of Ω)).hom ((t ≫ g).appTop x.toMul.val.val))
  rw [Scheme.Hom.comp_appTop]
  rfl

lemma generic_appLE (φ : X.functionField ⟶ CommRingCat.of Ω) (O : X.Opens) [Nonempty O]
    (h : ⊤ ≤ atGeneric (X := X) φ ⁻¹ᵁ O) :
    (atGeneric (X := X) φ).appLE O ⊤ h ≫ (Scheme.ΓSpecIso (.of Ω)).hom =
      X.germToFunctionField O ≫ φ := by
  have mem : genericPoint X ∈ O := (genericPoint_specializes _).mem_open O.2 (Classical.arbitrary O).property
  unfold atGeneric
  rw [Scheme.Hom.comp_appLE, Scheme.fromSpecStalk_app mem,
    Category.assoc,Category.assoc,Category.assoc, Scheme.Hom.map_appLE_assoc,
    show (Spec.map φ).appLE ⊤ ⊤ (by exact le_rfl) = (Spec.map φ).appTop from
      Scheme.Hom.appLE_eq_app _ (U := ⊤), Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]

lemma eval_open (t : Point T Ω) (g : T ⟶ X) (O : X.Opens) [Nonempty O]
    (h : ⊤ ≤ g ⁻¹ᵁ O) (s : Γ(X,O)ˣ) (φ : X.functionField ⟶ CommRingCat.of Ω)
    (e : t ≫ g = atGeneric (X := X) φ) :
    evaluate t (openUnitRoot g O h s) = Additive.ofMul (φ (X.germToFunctionField O s.val)) := by
  change Additive.ofMul ((g.appLE O ⊤ h ≫ t.appTop ≫ (Scheme.ΓSpecIso (.of Ω)).hom) s.val) = _
  have eq : g.appLE O ⊤ h ≫ t.appTop ≫ (Scheme.ΓSpecIso (.of Ω)).hom =
      X.germToFunctionField O ≫ φ := by
    rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE t, Scheme.Hom.appLE_comp_appLE_assoc]
    generalize_proofs hh
    revert hh
    rw [e]
    exact generic_appLE φ O
  rw [eq]
  rfl
end Eval


lemma eval_inj (O : X.Opens) [Nonempty O] (u : Point O.toScheme Ω)
    (φ : X.functionField ⟶ CommRingCat.of Ω) (e : u ≫ O.ι = atGeneric (X := X) φ) :
    Function.Injective (evaluate u) := by
  have eq : O.ι.appLE O ⊤ O.ι_preimage_self.ge ≫ u.appTop ≫ (Scheme.ΓSpecIso (.of Ω)).hom =
      X.germToFunctionField O ≫ φ := by
    rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE u, Scheme.Hom.appLE_comp_appLE_assoc]
    generalize_proofs hh
    revert hh
    rw [e]
    exact generic_appLE φ O
  have inj : Function.Injective (u.appTop ≫ (Scheme.ΓSpecIso (.of Ω)).hom) := by
    rw [← IsIso.eq_inv_comp] at eq
    rw [eq]
    exact φ.hom.injective.comp ((X.germToFunctionField_injective O).comp
      (ConcreteCategory.bijective_of_isIso _).1)
  intro x y h
  exact Additive.toMul.injective (Subtype.ext (Units.ext (inj (congrArg Additive.toMul h))))

/-- A pointed splitting chart over the open, with labels preserving the chosen lifts. -/
def SplitOver {X Y : Scheme.{u}} (f : Y ⟶ X) (s : Point X Ω) (O : X.Opens) : Prop :=
  ∃ (U : X.Etale) (_v : U ⟶ Scheme.Etale.mk O.ι) (t : Point U.left Ω),
    t ≫ U.hom = s ∧
    ∃ (i : Lifts f s → (U.left ⟶ pullback U.hom f)),
      (∀ j, i j ≫ pullback.fst U.hom f = 𝟙 _) ∧
      (∀ x : U.left, Function.Injective (fun j => i j x)) ∧
      (∀ z : (pullback U.hom f : Scheme.{u}), ∃ j, i j (pullback.fst U.hom f z) = z) ∧
      (∀ j, t ≫ i j ≫ pullback.snd U.hom f = j.val)

/-- Evaluate the sheaf formula on the pointed chart and take the product over embeddings. -/
lemma split_comparison
    (d : rootsDescent.{u}) (c : continuousChange.{u})
    (a : (direct AddCommGrpCat.{u} c f).obj (Gm d Y) ⟶ Gm d X)
    (ha : ∀ (U : X.Etale) (I : Type u) [Fintype I] (i : I → (U.left ⟶ pullback U.hom f)),
      (∀ j, i j ≫ pullback.fst U.hom f = 𝟙 _) →
      (∀ x : U.left, Function.Injective (fun j => i j x)) →
      (∀ z : (pullback U.hom f : Scheme.{u}), ∃ j, i j (pullback.fst U.hom f z) = z) →
      ∀ x : Roots 0 (pullback U.hom f),
        (show Roots 0 U.left from a.hom.app (op U) x) = ∑ j, resRoot 0 (i j) x)
    (E : Type u) [Field E] [IsAlgClosed E] [Algebra X.functionField E]
    (split : ∀ O : X.Opens, Nonempty O → SplitOver f (geom (X := X) E) O) :
    RespectsFieldNorm d c f a := by
  classical
  let := (genericStalkMap f).hom.toAlgebra
  have := fieldFinite f
  have := fieldSeparable f
  intro O hO hO' r s hn
  obtain ⟨U,v,t,ht,i,w,inj,sur,lab⟩ := split O hO
  let e := Equiv.ofBijective _ (embeddingLift_bijective f E)
  let := Fintype.ofEquiv _ e
  let V := Scheme.Etale.mk O.ι
  let b : pullback U.hom f ⟶ pullback O.ι f := ((change f).map v).left
  have hb : b ≫ pullback.snd O.ι f = pullback.snd U.hom f :=
    MorphismProperty.Over.w _
  have hv : (t ≫ v.left) ≫ O.ι = geom (X := X) E := by
    rw [Category.assoc, show v.left ≫ O.ι = U.hom from MorphismProperty.Over.w v, ht]
  let x := openUnitRoot (pullback.snd O.ι f) _ (sndOpenLE f O) r
  have nat : resRoot 0 v.left (a.hom.app (op V) x) =
      a.hom.app (op U) (resRoot 0 b x) :=
    (ConcreteCategory.congr_hom (a.hom.naturality v.op) x).symm
  apply eval_inj O (t ≫ v.left) (CommRingCat.ofHom (algebraMap X.functionField E)) hv
  refine Eq.trans ?_ (eval_open (t ≫ v.left) O.ι O O.ι_preimage_self.ge s _ hv).symm
  refine Eq.trans (eval_res t v.left (a.hom.app (op V) x)).symm ?_
  refine Eq.trans (congrArg (evaluate t) (nat.trans (ha U _ i w inj sur _))) ?_
  rw [map_sum]
  apply Additive.toMul.injective
  rw [toMul_sum]
  change _ = algebraMap X.functionField E (X.germToFunctionField O s.val)
  rw [hn, Algebra.norm_eq_prod_embeddings]
  symm
  apply Fintype.prod_equiv e
  intro σ
  rw [eval_res,eval_res,eval_open _ _ _ _ _ (CommRingCat.ofHom σ.toRingHom) (by
    rw [Category.assoc, Category.assoc, hb, lab]
    rfl)]
  rfl

omit [IsIntegral X] [IsIntegral Y] [IsDominant f] in
lemma splitting (s : Point X Ω) (O : X.Opens) (hs : s default ∈ O) :
    SplitOver f s O := by
  classical
  let V := Scheme.Etale.mk f
  have : Finite (Lifts f s) := EtaLocSys.finiteLifts V (show IsFinite f by infer_instance) s
  obtain ⟨U,t,ht,g,hg⟩ := EtaLocSys.commonNeighbourhood V (show IsFinite f by infer_instance) s
  let p := pullback.fst U.hom f
  let q := pullback.snd U.hom f
  let i (a : Lifts f s) : U.left ⟶ pullback U.hom f :=
    pullback.lift (𝟙 _) (g a).left ((Category.id_comp _).trans (MorphismProperty.Over.w (g a)).symm)
  have w (a) : i a ≫ p = 𝟙 _ := pullback.lift_fst ..
  have label (a) : t ≫ i a ≫ q = a.val := by
    rw [show i a ≫ q = (g a).left from pullback.lift_snd ..]
    exact hg a
  have inj : Function.Injective (fun a => i a (t default)) := by
    intro a b e
    have eq := EtaLocSys.sectionThrough p (i b) (w b) (t ≫ i a) (by
      rintro _ ⟨z,rfl⟩
      obtain rfl := Subsingleton.elim z default
      exact ⟨_,e.symm⟩)
    rw [← Category.assoc,Category.assoc t (i a) p,w,Category.comp_id] at eq
    apply Subtype.ext
    rw [← label a, ← label b, ← Category.assoc, ← Category.assoc, eq]
  have sur : ∀ z, p z = t default → ∃ a, i a (t default) = z := by
    intro z hz
    obtain ⟨l,hl,el⟩ := Scheme.exists_fac_of_etale_of_isSepClosed p t z hz
    let a : Lifts f s := ⟨l ≫ q, by
      rw [Category.assoc,show q ≫ f = p ≫ U.hom from pullback.condition.symm,
        ← Category.assoc,hl,ht]⟩
    have e : t ≫ i a = l := by
      apply pullback.hom_ext
      · rw [Category.assoc,w,Category.comp_id,hl]
      · rw [Category.assoc]; exact label a
    exact ⟨a,by rw [← Scheme.Hom.comp_apply,e,el]⟩
  obtain ⟨W,hw,cover,dist⟩ := EtaLocSys.shrinkSheets p (t default) i w inj sur
  let D := W ⊓ U.hom ⁻¹ᵁ O
  have mem : t default ∈ D :=
    ⟨hw,show (t ≫ U.hom) default ∈ O by rw [ht]; exact hs⟩
  let u := IsOpenImmersion.lift D.ι t (by
    rw [D.range_ι]
    rintro _ ⟨z,rfl⟩
    obtain rfl := Subsingleton.elim z default
    exact mem)
  have hu : u ≫ D.ι = t := IsOpenImmersion.lift_fac ..
  let b := D.ι ≫ U.hom
  let v := IsOpenImmersion.lift O.ι b (by
    rw [O.range_ι]
    rintro _ ⟨z,rfl⟩
    exact z.property.2)
  let r := pullback.map b f U.hom f D.ι (𝟙 _) (𝟙 _) (by simp [b]) (by simp)
  let m := pullback.fst b f
  have hr : r ≫ p = m ≫ D.ι := by simp [r,p,m]
  have hq : r ≫ q = pullback.snd b f := by simp [r,q]
  have ir : Function.Injective r := r.isOpenEmbedding.injective
  let j (a : Lifts f s) : D.toScheme ⟶ pullback b f :=
    pullback.lift (𝟙 _) (D.ι ≫ i a ≫ q) (by
      rw [Category.id_comp,Category.assoc,Category.assoc,
        show q ≫ f = p ≫ U.hom from pullback.condition.symm,
        ← Category.assoc (i a),w,Category.id_comp])
  have jr (a) : j a ≫ r = D.ι ≫ i a := by
    apply pullback.hom_ext
    · rw [Category.assoc,hr,← Category.assoc,Category.assoc D.ι,w]
      simp [m,j]
    · rw [Category.assoc,hq,Category.assoc]
      exact pullback.lift_snd ..
  have jr' (a) (x : D.toScheme) : r (j a x) = i a (D.ι x) := by
    rw [← Scheme.Hom.comp_apply,jr]; rfl
  refine ⟨Scheme.Etale.mk b, MorphismProperty.Over.homMk v (IsOpenImmersion.lift_fac ..),
    u,?_,j,fun _ => pullback.lift_fst ..,?_,?_,?_⟩
  · change u ≫ D.ι ≫ U.hom = s
    rw [← Category.assoc,hu,ht]
  · intro x a b e
    have h := congrArg r e
    change r (j a x) = r (j b x) at h
    rw [jr',jr'] at h
    exact dist (D.ι x) x.property.1 h
  · intro z
    have h : p (r z) = D.ι (m z) := by rw [← Scheme.Hom.comp_apply,hr]; rfl
    obtain ⟨a,ha⟩ := cover (r z) (by rw [h]; exact (m z).property.1)
    refine ⟨a,ir ?_⟩
    change r (j a (m z)) = r z
    rw [jr',← h]
    exact ha
  · intro a
    change u ≫ j a ≫ pullback.snd b f = a.val
    rw [← hq,← Category.assoc (j a),jr,Category.assoc,← Category.assoc,hu,label]

theorem comparison : Specs.GeoVolumeTwo.EtaSheetFieldNorm.comparison.{u} := by
  intro d c k _ _ X Y _ _ _ _ p _ _ hx f _ _ _ hy a ha
  apply split_comparison f d c a ha (AlgebraicClosure X.functionField)
  intro O hO
  apply splitting
  rw [geom, atGeneric_apply]
  exact (genericPoint_specializes _).mem_open O.2 (Classical.arbitrary O).property

end GeoVolumeTwo.EtaSheetFieldNorm
