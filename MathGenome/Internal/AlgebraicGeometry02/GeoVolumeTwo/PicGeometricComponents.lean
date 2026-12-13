import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.PicGeometricComponents
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.PolarOpen
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.RigidPic
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MODA02
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.PicFunctor
import Mathlib.RingTheory.Jacobson.Ring

/-!
The component argument of MOD09 (paper.tex 2902–2913).
For the gluing step compare Stacks Project, Lemma 26.15.4. Here the open
subfunctors are disjoint after identification, so their scheme is a coproduct.
The index is small by encoding line bundles using changes of frames.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory
open GeoVolumeTwo.PicDeformation GeoVolumeTwo.Rigid GeoVolumeTwo.TranslationKernel
open scoped MonObj GrpObj
universe u
noncomputable section
namespace GeoVolumeTwo.PicComponents
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {k : Type u} [Field k] {A D T U V X : SchemeOverRing k} [GrpObj A]
variable {I : Type u}

lemma rational [IsAlgClosed k] (B : Type u) [CommRing B] [Nontrivial B]
    [Algebra k B] [Algebra.FiniteType k B] : Nonempty (𝟙_ (SchemeOverRing k) ⟶ test k B) := by
  obtain ⟨m,hm⟩ := Ideal.exists_maximal B
  let := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing k (B ⧸ m)
  let p : B →ₐ[k] k := (IsAlgClosed.lift : (B ⧸ m) →ₐ[k] k).comp (Ideal.Quotient.mkₐ k m)
  refine ⟨Over.homMk (Spec.map (CommRingCat.ofHom p.toRingHom)) ?_⟩
  change Spec.map _ ≫ Spec.map _ = 𝟙 _
  rw [← Spec.map_comp, ← Spec.map_id]
  congr 1
  ext x
  exact p.commutes x

lemma clopenAll [PreconnectedSpace T.left] (r : U ⟶ T)
    [IsOpenImmersion r.left] [IsClosedImmersion r.left]
    (x : U.left) : ∃ s : T ⟶ U, s ≫ r = 𝟙 T := by
  have hc : IsClopen (Set.range r.left) :=
    ⟨r.left.isClosedMap.isClosed_range, r.left.isOpenMap.isOpen_range⟩
  have hs : Surjective r.left := ⟨Set.range_eq_univ.mp ((isClopen_iff.mp hc).resolve_left
    (show (Set.range r.left).Nonempty from ⟨_,x,rfl⟩).ne_empty)⟩
  have : IsIso r.left := (isIso_iff_isOpenImmersion_and_surjective _).mpr ⟨inferInstance,hs⟩
  exact ⟨Over.homMk (inv r.left) (by rw [← Over.w r,IsIso.inv_hom_id_assoc]),
    Over.OverMorphism.ext (IsIso.inv_hom_id _)⟩

lemma locallyFactor (i : I → (D ⟶ X)) (op : ∀ c, IsOpenImmersion (i c).left)
    (cov : ∀ x : X.left, ∃ c, x ∈ Set.range (i c).left)
    (f : T ⟶ X) (g h : T ⟶ X)
    (H : ∀ (V : SchemeOverRing k) (r : V ⟶ T) c (b : V ⟶ D),
      r ≫ f = b ≫ i c → r ≫ g = r ≫ h) : g = h := by
  let C : X.left.OpenCover := .mkOfCovers I (fun _ => D.left) (fun c => (i c).left) cov op
  apply Over.OverMorphism.ext
  apply Scheme.Cover.hom_ext (C.pullback₁ f.left)
  intro c
  let p := (C.pullback₁ f.left).f c
  let q := C.pullbackHom f.left c
  let W : SchemeOverRing k := Over.mk (p ≫ T.hom)
  let r : W ⟶ T := Over.homMk p
  have eq : q ≫ (i c).left = p ≫ f.left := C.pullbackHom_map _ _
  let b : W ⟶ D := Over.homMk q (by
    change q ≫ D.hom = p ≫ T.hom
    rw [← Over.w (i c),← Category.assoc,eq,Category.assoc,Over.w])
  exact congrArg Over.Hom.left (H W r c b (Over.OverMorphism.ext eq.symm))

lemma glueOver {Z : I → SchemeOverRing k} (r : ∀ c, Z c ⟶ T)
    (op : ∀ c, IsOpenImmersion (r c).left)
    (cov : ∀ x : T.left, ∃ c, x ∈ Set.range (r c).left)
    (g : ∀ c, Z c ⟶ X)
    (H : ∀ c d (V : SchemeOverRing k) (p : V ⟶ Z c) (q : V ⟶ Z d),
      p ≫ r c = q ≫ r d → p ≫ g c = q ≫ g d) :
    ∃ f : T ⟶ X, ∀ c, r c ≫ f = g c := by
  let C : T.left.OpenCover := .mkOfCovers I (fun c => (Z c).left) (fun c => (r c).left) cov op
  let l : ∀ c, C.X c ⟶ X.left := fun c => (g c).left
  have compat (c d : C.I₀) : pullback.fst (C.f c) (C.f d) ≫ l c =
      pullback.snd (C.f c) (C.f d) ≫ l d := by
    let a := pullback.fst (C.f c) (C.f d)
    let b := pullback.snd (C.f c) (C.f d)
    let V : SchemeOverRing k := Over.mk (a ≫ (Z c).hom)
    let p : V ⟶ Z c := Over.homMk a
    have eq : a ≫ (r c).left = b ≫ (r d).left := pullback.condition
    let q : V ⟶ Z d := Over.homMk b (by
      change b ≫ (Z d).hom = a ≫ (Z c).hom
      rw [← Over.w (r c),← Category.assoc,eq,Category.assoc,Over.w])
    exact congrArg Over.Hom.left (H c d V p q (Over.OverMorphism.ext eq))
  refine ⟨Over.homMk (C.glueMorphisms l compat) (C.hom_ext _ _ fun c => ?_), fun c =>
    Over.OverMorphism.ext (C.ι_glueMorphisms l compat c)⟩
  rw [← Category.assoc,C.ι_glueMorphisms]
  exact (Over.w (g c)).trans (Over.w (r c)).symm

lemma unionScheme (D : SchemeOverRing k) (I : Type u) :
    ∃ (X : SchemeOverRing k) (i : I → (D ⟶ X)),
      (∀ c, IsOpenImmersion (i c).left ∧ IsClosedImmersion (i c).left) ∧
      (∀ c d, c ≠ d → Disjoint (Set.range (i c).left) (Set.range (i d).left)) ∧
      (∀ x : X.left, ∃ c, x ∈ Set.range (i c).left) := by
  let F := fun _ : I => D.left
  let X : SchemeOverRing k := Over.mk (Sigma.desc (f := F) (fun _ => D.hom))
  let i (c : I) : D ⟶ X := Over.homMk (Sigma.ι F c) (Sigma.ι_comp_desc _ _)
  have op (c : I) : IsOpenImmersion (i c).left := inferInstanceAs (IsOpenImmersion (Sigma.ι F c))
  have dis (c d : I) (h : c ≠ d) : Disjoint (Set.range (i c).left) (Set.range (i d).left) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,rfl⟩ ⟨y,hy⟩
    exact h (congrArg Sigma.fst ((sigmaι_eq_iff F d c y x).mp hy).symm)
  have cov (x : X.left) : ∃ c, x ∈ Set.range (i c).left :=
    ⟨(sigmaOpenCover F).idx x,(sigmaOpenCover F).covers x⟩
  refine ⟨X,i,fun c => ⟨op c, .of_isPreimmersion _ ?_⟩,dis,cov⟩
  rw [← isOpen_compl_iff]
  have eq : (Set.range (i c).left)ᶜ = ⋃ d, ⋃ (_ : c ≠ d), Set.range (i d).left := by
    ext x
    simp only [Set.mem_compl_iff,Set.mem_iUnion]
    constructor
    · intro hx
      obtain ⟨d,hd⟩ := cov x
      exact ⟨d,fun e => hx (e.symm ▸ hd),hd⟩
    · rintro ⟨d,h,hd⟩ hc
      exact Set.disjoint_left.mp (dis c d h) hc hd
  rw [eq]
  exact isOpen_iUnion fun d => isOpen_iUnion fun _ => (i d).left.isOpenMap.isOpen_range

section
variable (law : Specs.GeoVolumeTwo.PicFunctor.functorial.{u})
  (desc : Specs.GeoVolumeTwo.RigidPic.descent.{u,u})
  (hA : IsAbelianVariety A)
  (i : I → (D ⟶ X))
  (op : ∀ c, IsOpenImmersion (i c).left)
  (cov : ∀ x : X.left, ∃ c, x ∈ Set.range (i c).left)
  (dis : ∀ c d, c ≠ d → Disjoint (Set.range (i c).left) (Set.range (i d).left))
  (t : I → ∀ T : SchemeOverRing k, (T ⟶ D) → P A T)
  (nat : ∀ c T U (f : U ⟶ T) b, t c U (f ≫ b) = pull f (t c T b))
  (inj : ∀ c T, Function.Injective (t c T))
  (apart : ∀ c d T [Nonempty T.left] (b b' : T ⟶ D), t c T b = t d T b' → c = d)

include law desc hA in
lemma separate {Z : I → SchemeOverRing k} (r : ∀ c, Z c ⟶ T)
    (ho : ∀ c, IsOpenImmersion (r c).left)
    (hc : ∀ x : T.left, ∃ c, x ∈ Set.range (r c).left)
    (a b : P A T) (h : ∀ c, pull (r c) a = pull (r c) b) : a = b := by
  have := hA.1
  have := hA.2
  let C : T.left.OpenCover := .mkOfCovers I (fun c => (Z c).left) (fun c => (r c).left) hc ho
  apply (desc (groupUnit A) r (Scheme.zariskiPrecoverage_le_fpqcPrecoverage _ C.mem₀)
    (fun c => pull (r c) b) ?_).unique h (fun _ => rfl)
  intro c d V p q eq
  rw [← (law _ _ _).2,← (law _ _ _).2,eq]

include law desc hA op cov dis nat in
/-- Descend chart sections to the coproduct. On empty overlaps use separatedness for the empty cover. -/
lemma universal :
    ∃ a : P A X, ∀ c T (b : T ⟶ D), pull (b ≫ i c) a = t c T b := by
  have := hA.1
  have := hA.2
  let C : X.left.OpenCover := .mkOfCovers I (fun _ => D.left) (fun c => (i c).left) cov op
  obtain ⟨a,ha,_⟩ := desc (groupUnit A) (U := fun _ => D) i
    (Scheme.zariskiPrecoverage_le_fpqcPrecoverage _ C.mem₀) (fun c => t c D (𝟙 D)) (by
      intro c d V p q eq
      cases isEmpty_or_nonempty V.left with
      | inl he =>
        exact separate law desc hA (I := PEmpty.{u+1}) (Z := fun _ => V)
          (fun _ => 𝟙 V) (fun z => nomatch z) (fun x => isEmptyElim x) _ _ (fun z => nomatch z)
      | inr hn =>
        obtain ⟨x⟩ := hn
        have cd : c = d := by
          by_contra ne
          apply Set.disjoint_left.mp (dis c d ne) (show (i c).left (p.left x) ∈ Set.range (i c).left from ⟨_,rfl⟩)
          exact ⟨q.left x,congrArg (fun z : V ⟶ X => z.left x) eq.symm⟩
        subst d
        have : Mono (i c).left := by have := op c; infer_instance
        have pq : p = q := Over.OverMorphism.ext ((cancel_mono (i c).left).mp
          (congrArg Over.Hom.left eq))
        rw [pq])
  refine ⟨a,fun c T b => ?_⟩
  rw [(law _ _ _).2,ha,← nat,Category.comp_id]

include inj apart in
lemma matchChart (c d : I) (b b' : T ⟶ D) (h : t c T b = t d T b') :
    b ≫ i c = b' ≫ i d := by
  cases isEmpty_or_nonempty T.left with
  | inl => exact Over.OverMorphism.ext (isInitialOfIsEmpty.hom_ext _ _)
  | inr =>
    obtain rfl := apart c d T b b' h
    rw [inj c T h]

include law desc hA op cov dis nat inj apart in
/-- Injectivity can be checked after pulling back the cover along each of two maps.
For surjectivity glue the classifying maps of the local restrictions. -/
lemma represent
    (localize : ∀ T (N : P A T), ∃ (Z : I → SchemeOverRing k) (r : ∀ c, Z c ⟶ T),
      (∀ c, IsOpenImmersion (r c).left) ∧ (∀ x : T.left, ∃ c, x ∈ Set.range (r c).left) ∧
      ∀ c, ∃ b, pull (r c) N = t c (Z c) b) :
    ∃ R : Representation (groupUnit A) X, ∀ c T (b : T ⟶ D),
      R.classify T (b ≫ i c) = t c T b := by
  obtain ⟨a,ha⟩ := universal law desc hA i op cov dis t nat
  have bij (T : SchemeOverRing k) : Function.Bijective (fun f : T ⟶ X => pull f a) := by
    constructor
    · intro f g eq
      change pull f a = pull g a at eq
      apply locallyFactor i op cov f
      intro V r c b hb
      apply locallyFactor i op cov (r ≫ g)
      intro W s d b' hb'
      rw [hb,← Category.assoc,hb']
      apply matchChart i t inj apart
      rw [← ha,← ha,Category.assoc,← hb,← hb',(law _ _ _).2,(law _ s a).2,(law f r a).2,(law g r a).2,eq]
    · intro N
      obtain ⟨Z,r,ho,hc,ht⟩ := localize T N
      choose b hb using ht
      obtain ⟨f,hf⟩ := glueOver r ho hc (fun c => b c ≫ i c) (by
        intro c d V p q eq
        rw [← Category.assoc,← Category.assoc]
        apply matchChart i t inj apart
        rw [nat,nat,← hb,← hb,← (law _ _ _).2,← (law _ _ _).2,eq])
      refine ⟨f,separate law desc hA r ho hc _ _ fun c => ?_⟩
      change pull (r c) (pull f a) = _
      rw [← (law _ _ _).2,hf,ha,hb]
  refine ⟨⟨Quotient.out (s := relation _ _) a,fun T => Equiv.ofBijective _ (bij T),
    fun f g => (law g f a).2,?_⟩,ha⟩
  exact (law (𝟙 X) (𝟙 X) a).1.trans (Quotient.out_eq _).symm
end

abbrev Chart (A D : SchemeOverRing k) [GrpObj A] :=
  ∀ T : SchemeOverRing k, (T ⟶ D) → P A T

def Natural (t : Chart A D) : Prop :=
  ∀ T U (f : U ⟶ T) b, t U (f ≫ b) = pull f (t T b)

def OpenClosed (t : Chart A D) : Prop :=
  ∀ T (N : P A T), ∃ (Z : SchemeOverRing k) (r : Z ⟶ T),
    IsOpenImmersion r.left ∧ IsClosedImmersion r.left ∧
    ∀ U (f : U ⟶ T), (∃ s, s ≫ r = f) ↔ ∃ b, pull f N = t U b

section
variable (law : Specs.GeoVolumeTwo.PicFunctor.functorial.{u})

include law in
lemma allOfOne (t : Chart A D) (ht : OpenClosed t)
    [PreconnectedSpace T.left] [Nonempty U.left] (N : P A T)
    (f : U ⟶ T) (b : U ⟶ D) (h : pull f N = t U b) :
    ∃ d, N = t T d := by
  obtain ⟨Z,r,ho,hc,hr⟩ := ht T N
  obtain ⟨l,hl⟩ := (hr U f).mpr ⟨b,h⟩
  obtain ⟨s,hs⟩ := clopenAll r (l.left (Classical.arbitrary U.left))
  have eq := (hr T (𝟙 T)).mp ⟨s,hs⟩
  rwa [(law (𝟙 T) (𝟙 T) N).1] at eq

include law in
/-- A common section on a nonempty test makes the clopen incidence locus on D nonempty.
It therefore contains the universal section of the first chart. -/
lemma contained [PreconnectedSpace D.left] [Nonempty U.left]
    (t t' : Chart A D) (ht : Natural t) (ht' : Natural t') (ho : OpenClosed t')
    (b b' : U ⟶ D) (h : t U b = t' U b') (T : SchemeOverRing k) :
    Set.range (t T) ⊆ Set.range (t' T) := by
  obtain ⟨d,hd⟩ := allOfOne law t' ho (t D (𝟙 D)) b b' (by rw [← ht,Category.comp_id,h])
  rintro _ ⟨f,rfl⟩
  exact ⟨f ≫ d,by rw [ht',← hd,← ht,Category.comp_id]⟩

lemma localCover (t : I → Chart A D) (ho : ∀ c, OpenClosed (t c))
    (geo : ∀ T (x : T.left), ∃ (U : SchemeOverRing k) (f : U ⟶ T),
      x ∈ Set.range f.left ∧ ∀ N : P A U, ∃ c b, N = t c U b)
    (T : SchemeOverRing k) (N : P A T) :
    ∃ (Z : I → SchemeOverRing k) (r : ∀ c, Z c ⟶ T),
      (∀ c, IsOpenImmersion (r c).left) ∧ (∀ x : T.left, ∃ c, x ∈ Set.range (r c).left) ∧
      ∀ c, ∃ b, pull (r c) N = t c (Z c) b := by
  choose Z r op cl loc using fun c => ho c T N
  refine ⟨Z,r,op,?_,fun c => (loc c _ _).mp ⟨𝟙 _,Category.id_comp _⟩⟩
  intro x
  obtain ⟨U,f,⟨y,hy⟩,H⟩ := geo T x
  obtain ⟨c,b,hb⟩ := H (pull f N)
  obtain ⟨l,hl⟩ := (loc c U f).mpr ⟨b,hb⟩
  exact ⟨c,l.left y,by rw [← Scheme.Hom.comp_apply,← Over.comp_left,hl,hy]⟩
end

/-- Choose representatives of the images while preserving the specified basepoint. -/
lemma representatives {B : Type (u+1)} [Small.{u} B] {Y : Type (u+1)}
    (F : B → Y) (z : B) :
    ∃ (J : Type u) (a : J → B), Function.Injective (fun c => F (a c)) ∧
      (∀ b, ∃ c, F b = F (a c)) ∧ ∃ c, a c = z := by
  classical
  let R := Set.range F
  have : Small.{u} R := small_of_surjective (f := Set.rangeFactorization F) Set.rangeFactorization_surjective
  let e := equivShrink.{u} R
  let a (c : Shrink.{u} R) := if (e.symm c).val = F z then z else (e.symm c).property.choose
  have ha (c) : F (a c) = (e.symm c).val := by
    unfold a
    split
    · exact (by assumption : (e.symm c).val = F z).symm
    · exact (e.symm c).property.choose_spec
  refine ⟨_,a,fun c d h => e.symm.injective (Subtype.ext ((ha c).symm.trans (h.trans (ha d)))),
    fun b => ⟨e ⟨F b,b,rfl⟩,by rw [ha,Equiv.symm_apply_apply]⟩,
    e ⟨F z,z,rfl⟩,by simp [a]⟩

abbrev Base (k : Type u) [Field k] := 𝟙_ (SchemeOverRing k)

lemma translationLaws [GrpObj D] (law : Specs.GeoVolumeTwo.PicFunctor.functorial.{u})
    (groups : Specs.GeoVolumeTwo.RigidPic.groups.{u})
    (j : Chart A D) (hinj : ∀ T, Function.Injective (j T)) (hn : Natural j)
    (hm : ∀ T b c, j T (b*c) = product (j T b) (j T c)) (ho : OpenClosed j) :
    translate j (j (Base k) 1) = j ∧
    ∀ a, Natural (translate j a) ∧ (∀ T, Function.Injective (translate j a T)) ∧
      OpenClosed (translate j a) ∧ translate j a (Base k) 1 = a := by
  obtain ⟨G,_,mul,_,_,_,_,nat,_⟩ := groups (groupUnit A)
  let := G
  have one (T) : j T 1 = 1 := by
    apply mul_left_cancel (a := j T 1)
    rw [mul,← hm,one_mul,mul_one]
  have tr (a T b) : translate j a T b = pull (toUnit T) a * j T b := (mul ..).symm
  constructor
  · funext T b
    rw [tr,one,(nat _).1,one_mul]
  intro a
  have base (T U : SchemeOverRing k) (f : U ⟶ T) :
      pull f (pull (toUnit T) a) = pull (toUnit U) a := by
    rw [← (law _ _ _).2,toUnit_unique (f ≫ toUnit T) (toUnit U)]
  refine ⟨?_,?_,?_,?_⟩
  · intro T U f b
    rw [tr,tr,(nat f).2,base,hn]
  · intro T b c h
    rw [tr,tr] at h
    exact hinj T (mul_left_cancel h)
  · intro T N
    obtain ⟨Z,r,hop,hcl,loc⟩ := ho T (N / pull (toUnit T) a)
    refine ⟨Z,r,hop,hcl,fun U f => ?_⟩
    let p : P A T →* P A U := ⟨⟨pull f,(nat f).1⟩,(nat f).2⟩
    rw [loc]
    apply exists_congr
    intro b
    change p _ = _ ↔ _
    rw [map_div,div_eq_iff_eq_mul,tr,mul_comm (j U b)]
    change pull f N = pull f (pull (toUnit T) a) * j U b ↔ _
    rw [base]
  · rw [tr,one,mul_one,toUnit_unique (toUnit (Base k)) (𝟙 (Base k)),(law (𝟙 (Base k)) (𝟙 (Base k)) a).1]

/-- Specialize the descended family at a rational point and propagate membership
in that translate across the integral model. -/
lemma coversField [IsAlgClosed k] [GrpObj D]
    (law : Specs.GeoVolumeTwo.PicFunctor.functorial.{u}) (j : Chart A D)
    (H : ∀ a, OpenClosed (translate j a) ∧ translate j a (Base k) 1 = a)
    (F : Type u) [Field F] [Algebra k F] (N : P A (test k F))
    (spread : ∃ (B : Type u) (_ : CommRing B) (_ : IsDomain B) (_ : Algebra k B)
      (_ : Algebra.FiniteType k B) (g : test k F ⟶ test k B) (M : P A (test k B)), pull g M = N)
    (hn : ∀ a, Natural (translate j a)) :
    ∃ a b, N = translate j a (test k F) b := by
  obtain ⟨B,_,_,_,_,g,M,rfl⟩ := spread
  obtain ⟨p⟩ := rational (k := k) B
  let a := pull p M
  have : PreconnectedSpace (test k B).left := inferInstanceAs (PreconnectedSpace (PrimeSpectrum B))
  have : Nonempty (Base k).left := ⟨IsLocalRing.closedPoint k⟩
  obtain ⟨b,hb⟩ := allOfOne law _ (H a).1 M p 1 (H a).2.symm
  exact ⟨a,g ≫ b,by rw [hb,hn]⟩

lemma component [ConnectedSpace D.left] (e : D ⟶ X) (ho : IsOpenImmersion e.left)
    (hc : IsClosedImmersion e.left) (x : D.left) :
    Set.range e.left = connectedComponent (e.left x) := by
  have h : IsClopen (Set.range e.left) :=
    ⟨e.left.isClosedMap.isClosed_range,e.left.isOpenMap.isOpen_range⟩
  exact Set.Subset.antisymm ((isConnected_range e.left.continuous).subset_connectedComponent
    ⟨x,rfl⟩) (h.connectedComponent_subset ⟨x,rfl⟩)

lemma assemble (law : Specs.GeoVolumeTwo.PicFunctor.functorial.{u})
    (desc : Specs.GeoVolumeTwo.RigidPic.descent.{u,u})
    (groups : Specs.GeoVolumeTwo.RigidPic.groups.{u})
    (polar : Specs.GeoVolumeTwo.PolarOpen.result.{u})
    (size : ∀ {k : Type u} [Field k] (A : SchemeOverRing k) [GrpObj A],
      Small.{u} (P A (Base k)))
    (points : ∀ {k : Type u} [Field k] (T : SchemeOverRing k) (x : T.left),
      ∃ (F : Type u) (_ : Field F) (_ : Algebra k F) (_ : IsAlgClosed F)
        (f : test k F ⟶ T), x ∈ Set.range f.left)
    (spread : ∀ {k : Type u} [Field k] (A : SchemeOverRing k) [GrpObj A],
      IsAbelianVariety A → ∀ (F : Type u) [Field F] [Algebra k F] (N : P A (test k F)),
      ∃ (B : Type u) (_ : CommRing B) (_ : IsDomain B) (_ : Algebra k B)
        (_ : Algebra.FiniteType k B) (g : test k F ⟶ test k B) (M : P A (test k B)), pull g M = N) :
    Specs.GeoVolumeTwo.PicGeometricComponents.result.{u} := by
  intro k _ _ A D _ _ hA q hq hs hp hg hdim j hi h1 hn hm
  have : IrreducibleSpace D.left := GeometricallyIrreducible.irreducibleSpace_of_subsingleton D.hom
  have ho : OpenClosed j := by
    intro T N
    obtain ⟨Z,r,d,hc,hop,H⟩ := (polar A D hA q hq hs hp hg hdim j hi h1 hn hm T N).1
    refine ⟨Z,r,hop,hc,fun U f => ⟨?_,?_⟩⟩
    · rintro ⟨l,rfl⟩
      exact ⟨l ≫ d,(H ..).mp ⟨l,rfl,rfl⟩⟩
    · rintro ⟨b,hb⟩
      obtain ⟨l,hl,_⟩ := (H ..).mpr hb
      exact ⟨l,hl⟩
  obtain ⟨idChart,H⟩ := translationLaws law groups j hi hn hm ho
  let F := fun a T => Set.range (translate j a T)
  have := size A
  obtain ⟨J,a,unique,cover,c₀,h₀⟩ := representatives F (j (Base k) 1)
  let t := fun c => translate j (a c)
  have apart : ∀ c d T [Nonempty T.left] (b b' : T ⟶ D), t c T b = t d T b' → c = d := by
    intro c d T _ b b' h
    apply unique
    funext U
    exact Set.Subset.antisymm
      (contained law _ _ (H _).1 (H _).1 (H _).2.2.1 b b' h U)
      (contained law _ _ (H _).1 (H _).1 (H _).2.2.1 b' b h.symm U)
  have geo : ∀ T (x : T.left), ∃ (U : SchemeOverRing k) (f : U ⟶ T),
      x ∈ Set.range f.left ∧ ∀ N : P A U, ∃ c b, N = t c U b := by
    intro T x
    obtain ⟨K,_,_,_,f,hf⟩ := points T x
    refine ⟨_,f,hf,fun N => ?_⟩
    obtain ⟨z,b,hb⟩ := coversField law j (fun a => (H a).2.2) K N
      (spread A hA K N) (fun a => (H a).1)
    obtain ⟨c,hc⟩ := cover z
    have mem : N ∈ F z (test k K) := ⟨b,hb.symm⟩
    rw [hc] at mem
    obtain ⟨b',hb'⟩ := mem
    exact ⟨c,b',hb'.symm⟩
  obtain ⟨X,i,imm,dis,cov⟩ := unionScheme D J
  obtain ⟨R,hr⟩ := represent law desc hA i (fun c => (imm c).1) cov dis t
    (fun c => (H (a c)).1) (fun c => (H (a c)).2.1) apart
    (localCover t (fun c => (H (a c)).2.2.1) geo)
  refine ⟨X,R,J,a,i,imm,dis,cov,hr,?_,i c₀,(imm c₀).1,(imm c₀).2,?_,
    component _ (imm c₀).1 (imm c₀).2 _⟩
  · intro z
    obtain ⟨c,hc⟩ := cover z
    exact ⟨c,congrFun hc⟩
  · intro T b
    rw [hr]
    unfold t
    rw [h₀,idChart]

open Specs.GeoVolumeTwo.MODA02 in
/-- Descend a line bundle lifting the class and use naturality of the rigidified quotient.
The finite type subalgebra is a domain because the ambient algebra is a field. -/
lemma spreadField (groups : Specs.GeoVolumeTwo.RigidPic.groups.{u}) (A : SchemeOverRing k) [GrpObj A] (hA : IsAbelianVariety A)
    (F : Type u) [Field F] [Algebra k F] (N : P A (test k F)) :
    ∃ (B : Type u) (_ : CommRing B) (_ : IsDomain B) (_ : Algebra k B)
      (_ : Algebra.FiniteType k B) (g : test k F ⟶ test k B) (M : P A (test k B)), pull g M = N := by
  have := hA.1
  obtain ⟨G,q,_,_,surj,_,nat,_⟩ := groups (groupUnit A)
  obtain ⟨l,hl⟩ := surj _ N
  obtain ⟨L,hL⟩ := Quotient.exists_rep (s := SchemeFoundations.LineBundleSpecs.lineBundleIso _) l
  obtain ⟨B,hB,M,⟨e⟩⟩ := MODA02.descent k F A L
  let g := arrow B.val
  refine ⟨B,inferInstance,inferInstance,inferInstance,B.fg_iff_finiteType.mp hB,g,
    q (test k B) (picClass M),?_⟩
  rw [nat,← hl,← hL]
  apply congrArg (q (test k F))
  have eq : testMap A g = change A B := by
    apply pullback.hom_ext <;> simp [testMap,change,proj,g,arrow,inclusion]
  exact Quotient.sound ⟨(Scheme.Modules.pullbackCongr eq).app M.val ≪≫ e⟩

/-- A trivializing open about each point and the change-of-frame coefficients
are data in the scheme universe, even though modules live one universe up. -/
abbrev Code (Y : Scheme.{u}) :=
  Σ U : Y → Y.Opens, ∀ i j, Γ(Y,U i ⊓ U j)

def Records {Y : Scheme.{u}} (L : LineBundle Y) (c : Code Y) : Prop :=
  (⨆ i, c.1 i) = ⊤ ∧ ∃ a : MODA02.Frames L.val c.1, a.coef = c.2

lemma hasCode {Y : Scheme.{u}} (L : LineBundle Y) : ∃ c, Records L c := by
  choose U hU _ h using MODA02.affineFrames L
  let a : MODA02.Frames L.val U := .ofTrivial h
  refine ⟨⟨U,a.coef⟩,top_unique ?_,a,rfl⟩
  intro x _
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨x,hU x⟩

lemma size (A : SchemeOverRing k) [GrpObj A] : Small.{u} (P A (Base k)) := by
  let L (a : P A (Base k)) := Quotient.out (s := relation (groupUnit A) (Base k)) a
  choose c hc using fun a => hasCode (L a).line
  apply small_of_injective (f := c)
  intro a b h
  have ha := hc a
  rw [h] at ha
  obtain ⟨cov,v,hv⟩ := ha
  obtain ⟨_,w,hw⟩ := hc b
  obtain ⟨e⟩ := v.iso w cov (hv.trans hw.symm)
  have ea : classOfPair (L a) = a := Quotient.out_eq _
  have eb : classOfPair (L b) = b := Quotient.out_eq _
  exact ea.symm.trans ((PicFunctor.sameClass e).trans eb)

end GeoVolumeTwo.PicComponents

namespace GeoVolumeTwo.PicGeometricComponents
open PicComponents

theorem result : Specs.GeoVolumeTwo.PicGeometricComponents.result.{u} :=
  assemble PicFunctor.functorial RigidPic.descent RigidPic.groups PolarOpen.result
    PicComponents.size PolarOpen.geometricCover (spreadField RigidPic.groups)

end GeoVolumeTwo.PicGeometricComponents
