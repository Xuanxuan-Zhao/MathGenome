import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ETAA08
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaLimitAcyclic

open CategoryTheory Limits AlgebraicGeometry Opposite DerivedCategory.Plus
open GeoVolumeTwo.Etale GeoVolumeTwo.Etale.Slice GeoVolumeTwo.FiniteSite
open GeoVolumeTwo.Continuity
universe u
noncomputable section
namespace GeoVolumeTwo.ETAA08
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] HasDerivedCategory.standard

section
variable {A : Type (u+1)} [Category.{u} A] [Abelian A]
  {J : Type u} [Category.{u} J]

structure Family (J : Type u) [Category.{u} J] (A : Type (u+1)) [Category.{u} A] where
  V : J → A
  L : A
  f : ∀ {j k : J}, (k ⟶ j) → (V j ⟶ V k)
  l : ∀ j, V j ⟶ L

namespace Family
variable (X Y Z : Family J A)
abbrev Good := Universal X.V (@X.f) X.l

lemma ext (h : X.Good) {B : A} {a b : X.L ⟶ B} (w : ∀ j, X.l j ≫ a = X.l j ≫ b) :
    a = b :=
  (h.2.2.2 B (fun j => X.l j ≫ b) (fun t => by rw [← Category.assoc, h.2.2.1 t])).unique
    w (fun _ => rfl)

lemma transfer (h : Y.Good)
    (p : ∀ j, Y.V j ⟶ Z.V j) (q : Y.L ⟶ Z.L) [∀ j, Epi (p j)] [Epi q]
    (step : ∀ {j k : J} (a : k ⟶ j), Y.f a ≫ p k = p j ≫ Z.f a)
    (leg : ∀ j, Y.l j ≫ q = p j ≫ Z.l j)
    (desc : ∀ (B : A) (m : ∀ j, Z.V j ⟶ B) (b : Y.L ⟶ B),
      (∀ j, Y.l j ≫ b = p j ≫ m j) → ∃ c, q ≫ c = b) :
    Z.Good := by
  refine ⟨fun j => ?_, fun a b => ?_, fun a => ?_, ?_⟩
  · rw [← cancel_epi (p j), ← step, h.1, Category.id_comp, Category.comp_id]
  · rw [← cancel_epi (p _), ← step, h.2.1, Category.assoc, step, ← Category.assoc, step,
      Category.assoc]
  · rw [← cancel_epi (p _), ← Category.assoc, ← step, Category.assoc, ← leg,
      ← Category.assoc, h.2.2.1, leg]
  intro B m hm
  obtain ⟨b,hb,_⟩ := h.2.2.2 B (fun j => p j ≫ m j) (fun a => by
    rw [← Category.assoc, step, Category.assoc, hm])
  obtain ⟨c,rfl⟩ := desc B m b hb
  have hc (j : J) : Z.l j ≫ c = m j := by
    rw [← cancel_epi (p j), ← Category.assoc, ← leg, Category.assoc, hb]
  refine ⟨c,hc,fun d hd => ?_⟩
  rw [← cancel_epi q]
  apply Y.ext h
  intro j
  rw [← Category.assoc, leg, Category.assoc, hd, hb]

lemma quotient (hx : X.Good) (hy : Y.Good)
    (g : ∀ j, X.V j ⟶ Y.V j) (r : X.L ⟶ Y.L)
    (p : ∀ j, Y.V j ⟶ Z.V j) (q : Y.L ⟶ Z.L) [∀ j, Epi (p j)] [Epi q]
    (step : ∀ {j k : J} (a : k ⟶ j), Y.f a ≫ p k = p j ≫ Z.f a)
    (leg : ∀ j, Y.l j ≫ q = p j ≫ Z.l j)
    (nat : ∀ j, X.l j ≫ r = g j ≫ Y.l j)
    (w : ∀ j, g j ≫ p j = 0) (ex : ∃ h, (ShortComplex.mk r q h).Exact) :
    Z.Good := by
  apply Y.transfer Z hy p q step leg
  intro B m b hb
  obtain ⟨e,he⟩ := ex
  apply he.desc'
  apply X.ext hx
  intro j
  rw [← Category.assoc, nat, Category.assoc, hb, ← Category.assoc, w, zero_comp, comp_zero]

end Family
end

variable {A : Type (u+1)} [Category.{u} A] [Abelian A]
  [∀ X : Scheme.{u}, HasSheafify X.smallEtaleTopology A]
  [∀ X : Scheme.{u}, EnoughInjectives (Sh X A)]
  {X Y : Scheme.{u}} {d : continuousChange.{u}}

section
variable {S T : ShortComplex (Sh X A)} (s : S.ShortExact) (t : T.ShortExact)
  (n : ℕ)

lemma boundary_exact :
    ∃ w, (ShortComplex.mk ((classes A X n).map S.g) (boundary s n) w).Exact :=
  ((EtaDerived.exactness.{u,u+1} (Sh X A)).2.2 _ (Derived.derive (inclusion A X))
    _ ((EtaDerived.exactness.{u,u+1} (Sh X A)).1 s) n).2.1

lemma boundary_epi (h : IsZero ((classes A X (n+1)).obj S.X₂)) : Epi (boundary s n) := by
  obtain ⟨w,e⟩ := ((EtaDerived.exactness.{u,u+1} (Sh X A)).2.2 _
    (Derived.derive (inclusion A X)) _ ((EtaDerived.exactness.{u,u+1} (Sh X A)).1 s) n).2.2
  exact e.epi_f (h.eq_of_tgt _ _)

lemma boundary_natural (f : S ⟶ T) :
    (classes A X n).map f.τ₃ ≫ boundary t n =
      boundary s n ≫ (classes A X (n+1)).map f.τ₁ := by
  obtain ⟨φ,h₁,_,h₃⟩ := (EtaDerived.exactness.{u,u+1} (Sh X A)).2.1 s t f
  have e := (homologyFunctor _ 0).homologySequenceδ_naturality
    ((Derived.derive (inclusion A X)).mapTriangle.map φ) (n : ℤ) _ rfl
  simp only [Functor.mapTriangle_map_hom₃, Functor.mapTriangle_map_hom₁, h₁,h₃] at e
  exact e
end

section
variable {C : Type*} [Category* C] [Abelian C] [EnoughInjectives C]
abbrev resolution (F : C) := ShortComplex.mk _ _ (cokernel.condition (Injective.ι F))
lemma ses (F : C) : (resolution F).ShortExact := { exact := ShortComplex.exact_cokernel _ }

lemma extendMap {S T : ShortComplex C} (s : S.ShortExact) [Injective T.X₂]
    (f : S.X₁ ⟶ T.X₁) : ∃ a : S ⟶ T, a.τ₁ = f := by
  have := s.mono_f
  have := s.epi_g
  let b := Injective.factorThru (f ≫ T.f) S.f
  have e : S.f ≫ b = f ≫ T.f := Injective.comp_factorThru _ _
  obtain ⟨c,h⟩ := s.exact.desc' (b ≫ T.g) (by rw [← Category.assoc,e,Category.assoc,T.zero,comp_zero])
  exact ⟨⟨f,b,c,e.symm,h.symm⟩,rfl⟩

lemma difference {S T : ShortComplex C} (s : S.ShortExact) (a b : S ⟶ T)
    (h : a.τ₁ = b.τ₁) : ∃ k, a.τ₃ = b.τ₃ + k ≫ T.g := by
  have := s.epi_g
  obtain ⟨k,hk⟩ := s.exact.desc' (a.τ₂ - b.τ₂) (by
    rw [Preadditive.comp_sub, ← a.comm₁₂, ← b.comm₁₂,h,sub_self])
  refine ⟨k,?_⟩
  rw [← sub_eq_iff_eq_add', ← cancel_epi S.g, Preadditive.comp_sub, ← Category.assoc,
    hk, Preadditive.sub_comp, a.comm₂₃,b.comm₂₃]
end

section
variable {p : Y ⟶ X} {n : ℕ}
open Functor
abbrev pre (A : Type (u+1)) [Category.{u} A] (p : Y ⟶ X) :=
  (whiskeringLeft _ _ A).obj (change p).op
abbrev Maps (A : Type (u+1)) [Category.{u} A] [Abelian A]
    [∀ X : Scheme.{u}, HasSheafify X.smallEtaleTopology A]
    [∀ X : Scheme.{u}, EnoughInjectives (Sh X A)] (d : continuousChange.{u}) (n : ℕ) :=
  ∀ {X Y : Scheme.{u}} {p : Y ⟶ X} {F : Sh X A} {G : Sh Y A}
    (_ : F ⟶ (direct A d p).obj G),
    (classes A X n).obj F ⟶ (pre A p).obj ((classes A Y n).obj G)

def Natural (m : Maps A d n) : Prop :=
  ∀ {X Y : Scheme.{u}} {p : Y ⟶ X} {F F' : Sh X A} {G G' : Sh Y A}
    (a : F ⟶ (direct A d p).obj G) (b : F' ⟶ (direct A d p).obj G')
    (f : F ⟶ F') (g : G ⟶ G'), f ≫ b = a ≫ (direct A d p).map g →
    (classes A X n).map f ≫ m b = m a ≫ (pre A p).map ((classes A Y n).map g)

variable {m : Maps A d n} (hm : Natural (d := d) (@m))
include hm in
lemma add_map {F : Sh X A} {G : Sh Y A} (a b : F ⟶ (direct A d p).obj G) :
    m (a+b) = m a + m b := by
  have aux (t : F ⟶ (direct A d p).obj G) :
      m t = (classes A X n).map t ≫ m (p := p) (G := G) (𝟙 _) := by
    simpa using (hm t (p := p) (G' := G) (𝟙 _) t (𝟙 G) (by simp)).symm
  rw [aux (a+b), aux a, aux b, Functor.map_add, Preadditive.add_comp]

include hm in
lemma kill {S : ShortComplex (Sh X A)} {T : ShortComplex (Sh Y A)}
    (s : S.ShortExact) (t : T.ShortExact) (a b : S ⟶ T.map (direct A d p))
    (e : a.τ₁ = b.τ₁) :
    m a.τ₃ ≫ (pre A p).map (boundary t n) = m b.τ₃ ≫ (pre A p).map (boundary t n) := by
  obtain ⟨k,hk⟩ := difference s a b e
  have eq := hm k (k ≫ (direct A d p).map T.g) (𝟙 _) T.g (Category.id_comp _)
  rw [(classes A X n).map_id, Category.id_comp] at eq
  obtain ⟨w,_⟩ := boundary_exact t n
  erw [hk,add_map hm, Preadditive.add_comp, eq, Category.assoc, ← Functor.map_comp,w,
    Functor.map_zero, comp_zero, add_zero]

variable (inj : ∀ {X Y : Scheme.{u}} (p : Y ⟶ X), (direct A d p).PreservesInjectiveObjects)
  (van : ∀ (X : Scheme.{u}) (F : Sh X A) [Injective F] (n : ℕ),
    IsZero ((classes A X (n+1)).obj F))

def Delta (m : Maps A d n) (r : Maps A d (n+1)) : Prop :=
  ∀ {X Y : Scheme.{u}} {p : Y ⟶ X} {S : ShortComplex (Sh X A)}
    {T : ShortComplex (Sh Y A)} (s : S.ShortExact) (t : T.ShortExact)
    (f : S ⟶ T.map (direct A d p)),
    boundary s n ≫ r f.τ₁ = m f.τ₃ ≫ (pre A p).map (boundary t n)

include hm inj van in
lemma successor {F : Sh X A} {G : Sh Y A} (a : F ⟶ (direct A d p).obj G) :
    ∃ r : (classes A X (n+1)).obj F ⟶ (pre A p).obj ((classes A Y (n+1)).obj G),
    ∀ b : resolution F ⟶ (resolution G).map (direct A d p), b.τ₁ = a →
      boundary (ses F) n ≫ r = m b.τ₃ ≫ (pre A p).map (boundary (ses G) n) := by
  have := inj p
  have : Injective ((resolution G).map (direct A d p)).X₂ :=
    inferInstanceAs (Injective ((direct A d p).obj (Injective.under G)))
  obtain ⟨b,hb⟩ := extendMap (T := (resolution G).map (direct A d p)) (ses F) a
  have := boundary_epi (ses F) n (van X (Injective.under F) n)
  obtain ⟨w,e⟩ := boundary_exact (ses F) n
  obtain ⟨z,_⟩ := boundary_exact (ses G) n
  have eq := hm b.τ₂ b.τ₃ (resolution F).g (resolution G).g b.comm₂₃.symm
  obtain ⟨r,hr⟩ := e.desc' (m b.τ₃ ≫ (pre A p).map (boundary (ses G) n)) (by
    rw [← Category.assoc, eq, Category.assoc, ← Functor.map_comp,z,Functor.map_zero,comp_zero])
  exact ⟨r,fun c hc => hr.trans (kill hm (ses F) (ses G) b c (hb.trans hc.symm))⟩

include inj in
lemma liftTransition {F : Sh X A} {G : Sh Y A} (a : F ⟶ (direct A d p).obj G) :
    ∃ b : resolution F ⟶ (resolution G).map (direct A d p), b.τ₁ = a := by
  have := inj p
  have : Injective ((resolution G).map (direct A d p)).X₂ :=
    inferInstanceAs (Injective ((direct A d p).obj (Injective.under G)))
  exact extendMap (T := (resolution G).map (direct A d p)) (ses F) a

lemma liftOrdinary {S : ShortComplex (Sh X A)} (s : S.ShortExact) {F : Sh X A}
    (a : S.X₁ ⟶ F) : ∃ b : S ⟶ resolution F, b.τ₁ = a := by
  have : Injective (resolution F).X₂ := inferInstanceAs (Injective (Injective.under F))
  exact extendMap (T := resolution F) s a

include hm inj van in
lemma next : ∃ r : Maps A d (n+1), Delta (@m) (@r) ∧ Natural (@r) := by
  let r : Maps A d (n+1) := fun a => (successor hm inj van a).choose
  have law : Delta (@m) (@r) := by
    intro X Y p S T s t a
    obtain ⟨b,hb⟩ := liftTransition inj a.τ₁
    obtain ⟨u,hu⟩ := liftOrdinary s (𝟙 S.X₁)
    obtain ⟨v,hv⟩ := liftOrdinary t (𝟙 T.X₁)
    have e := kill hm s (ses T.X₁) (u ≫ b) (a ≫ (direct A d p).mapShortComplex.map v)
      (by change u.τ₁ ≫ b.τ₁ = a.τ₁ ≫ (direct A d p).map v.τ₁
          erw [hu,hv,hb,Category.id_comp,(direct A d p).map_id, Category.comp_id])
    have eu := boundary_natural s (ses S.X₁) n u
    have ev := boundary_natural t (ses T.X₁) n v
    rw [hu, (classes A X (n+1)).map_id,Category.comp_id] at eu
    rw [hv, (classes A Y (n+1)).map_id,Category.comp_id] at ev
    have e₁ := hm (u ≫ b).τ₃ b.τ₃ u.τ₃ (𝟙 _) (by simp)
    have e₂ := hm a.τ₃ (a ≫ (direct A d p).mapShortComplex.map v).τ₃ (𝟙 _) v.τ₃
      (by rw [Category.id_comp]; rfl)
    rw [(classes A Y n).map_id, (pre A p).map_id, Category.comp_id] at e₁
    rw [(classes A X n).map_id, Category.id_comp] at e₂
    rw [← eu, Category.assoc, (successor hm inj van a.τ₁).choose_spec b hb,
      ← Category.assoc, e₁, e, e₂, Category.assoc, ← Functor.map_comp, ev]
  refine ⟨@r,law,?_⟩
  intro X Y p F F' G G' a b f g w
  obtain ⟨u,hu⟩ := liftOrdinary (ses F) f
  obtain ⟨v,hv⟩ := liftOrdinary (ses G) g
  obtain ⟨x,hx⟩ := liftTransition inj a
  obtain ⟨y,hy⟩ := liftTransition inj b
  have := boundary_epi (ses F) n (van X (Injective.under F) n)
  have eu := boundary_natural (ses F) (ses F') n u
  have ev := boundary_natural (ses G) (ses G') n v
  rw [hu] at eu
  rw [hv] at ev
  have ex := law (ses F) (ses G) x
  have ey := law (ses F') (ses G') y
  rw [hx] at ex
  rw [hy] at ey

  have e := kill hm (ses F) (ses G') (u ≫ y) (x ≫ (direct A d p).mapShortComplex.map v)
    (by change u.τ₁ ≫ y.τ₁ = x.τ₁ ≫ (direct A d p).map v.τ₁
        rw [hu,hv,hx,hy,w])
  have e₃ := hm (u ≫ y).τ₃ y.τ₃ u.τ₃ (𝟙 _) (by simp)
  have e₄ := hm x.τ₃ (x ≫ (direct A d p).mapShortComplex.map v).τ₃ (𝟙 _) v.τ₃
    (by rw [Category.id_comp]; rfl)
  rw [(classes A Y n).map_id, (pre A p).map_id, Category.comp_id] at e₃
  rw [(classes A X n).map_id, Category.id_comp] at e₄
  rw [← cancel_epi (boundary (ses F) n), ← Category.assoc, ← eu, Category.assoc, ey,
    ← Category.assoc, e₃, e, e₄, Category.assoc, ← Functor.map_comp, ev,
    Functor.map_comp, ← Category.assoc, ← ex, Category.assoc]
end

section
open Functor Derived
variable {C B : Type (u+1)} [Category.{u+1} C] [Category.{u+1} B] [Abelian C] [Abelian B]
  [EnoughInjectives C] (F : C ⥤ B) [F.Additive]

def singleMap : F ⋙ singleFunctor B 0 ⟶ singleFunctor C 0 ⋙ derive F :=
  let t : EtaSlice.singleC C ⋙ F.mapCochainComplexPlus ≅ F ⋙ EtaSlice.singleC B :=
    ((whiskeringRight _ _ _).obj (CochainComplex.Plus.ι B)).preimageIso
      (HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0)
  (isoWhiskerLeft F (EtaSlice.singleIso B)).hom ≫
    (isoWhiskerRight t Q).inv ≫
    whiskerLeft (EtaSlice.singleC C) F.rightDerivedFunctorPlusUnit ≫
    (isoWhiskerRight (EtaSlice.singleIso C) _).inv

lemma singleMap_iso (M : C) [Injective M] : IsIso ((singleMap F).app M) := by
  have : ∀ i, Injective (((EtaSlice.singleC C).obj M).obj.X i) :=
    fun i => inferInstanceAs (Injective (((CochainComplex.singleFunctor C 0).obj M).X i))
  have := EtaDerived.unitIso F ((EtaSlice.singleC C).obj M)
  unfold singleMap
  simp only [NatTrans.comp_app, whiskerLeft_app]
  infer_instance

def initialMap : F ⟶ higher F 0 :=
  let e : singleFunctor B 0 ⋙ homologyFunctor B 0 ≅ 𝟭 B :=
    DerivedCategory.singleFunctorCompHomologyFunctorIso B 0
  (isoWhiskerLeft F e).inv ≫ whiskerRight (singleMap F) (homologyFunctor B 0)

lemma initial_iso (M : C) [Injective M] : IsIso ((initialMap F).app M) := by
  have := singleMap_iso F M
  unfold initialMap
  simp only [NatTrans.comp_app,whiskerRight_app]
  infer_instance

lemma positive (M : C) [Injective M] (n : ℕ) : IsZero ((higher F (n+1)).obj M) := by
  have := singleMap_iso F M
  exact IsZero.of_iso (isZero_homology_of_isLE ((singleFunctor B 0).obj (F.obj M)) 0
    ((n+1 : ℕ) : ℤ) (by omega)) ((homologyFunctor B ((n+1 : ℕ) : ℤ)).mapIso (asIso ((singleMap F).app M)).symm)

lemma negative (M : C) :
    IsZero ((homologyFunctor B (-1)).obj ((derive F).obj ((singleFunctor C 0).obj M))) := by
  let I := injectiveResolution M
  let K : CochainComplex.Plus C := ⟨I.cochainComplex, 0, inferInstance⟩
  let a : (EtaSlice.singleC C).obj M ⟶ K := ObjectProperty.homMk I.ι'
  have ha : IsIso (Q.map a) := by
    apply Localization.inverts Q (CochainComplex.Plus.quasiIso C)
    rw [CochainComplex.Plus.quasiIso_iff]
    exact inferInstanceAs (QuasiIso I.ι')
  have hi : ∀ i, Injective (K.obj.X i) := fun i =>
    inferInstanceAs (Injective (I.cochainComplex.X i))
  have := EtaDerived.unitIso F K
  let e := (derive F).mapIso ((EtaSlice.singleIso C).app M ≪≫ asIso (Q.map a)) ≪≫
    (asIso (F.rightDerivedFunctorPlusUnit.app K)).symm
  have : IsGE (Q.obj (F.mapCochainComplexPlus.obj K)) 0 := by
    rw [← isGE_ι_obj_iff]
    change (DerivedCategory.Q.obj ((F.mapHomologicalComplex _).obj I.cochainComplex)).IsGE 0
    infer_instance
  exact IsZero.of_iso (isZero_homology_of_isGE (Q.obj (F.mapCochainComplexPlus.obj K)) 0 (-1) (by decide))
    ((homologyFunctor B (-1)).mapIso e)

lemma first_mono {S : ShortComplex C} (s : S.ShortExact) : Mono ((higher F 0).map S.f) := by
  have h := (derive F).map_distinguished _ ((EtaDerived.exactness.{u,u+1} C).1 s)
  have e := (homologyFunctor B 0).homologySequence_exact₁ _ h (-1 : ℤ) 0 (by decide)
  exact e.mono_g ((negative F S.X₃).eq_of_src _ _)

variable [PreservesFiniteLimits F]
lemma initial_mono (M : C) : Mono ((initialMap F).app M) := by
  have := initial_iso F (Injective.under M)
  exact mono_of_mono_fac ((initialMap F).naturality (Injective.ι M)).symm

lemma initial_all (M : C) : IsIso ((initialMap F).app M) := by
  let S := resolution M
  have s : S.ShortExact := ses M
  have := s.mono_f
  have := initial_mono F M
  have := initial_mono F S.X₃
  have := initial_iso F (Injective.under M)
  have : IsIso ((initialMap F).app S.X₂) := inferInstanceAs (IsIso ((initialMap F).app (Injective.under M)))
  have := first_mono F s
  let k := (higher F 0).map S.f ≫ inv ((initialMap F).app S.X₂)
  have hk : k ≫ F.map S.g = 0 := by
    rw [← cancel_mono ((initialMap F).app S.X₃), Category.assoc, (initialMap F).naturality,
      zero_comp]
    simp only [k, Category.assoc, IsIso.inv_hom_id_assoc, ← Functor.map_comp,S.zero,Functor.map_zero]
  have e := s.exact.map_of_mono_of_preservesKernel F s.mono_f inferInstance
  have : Mono (S.map F).f := inferInstanceAs (Mono (F.map S.f))
  obtain ⟨l,hl⟩ := e.lift' k hk
  have w : l ≫ (initialMap F).app M = 𝟙 _ := by
    change l ≫ F.map S.f = k at hl
    rw [← cancel_mono ((higher F 0).map S.f),Category.assoc,← (initialMap F).naturality,
      ← Category.assoc,hl]
    simp [k]
  have : IsSplitEpi ((initialMap F).app M) := ⟨⟨l,w⟩⟩
  exact isIso_of_mono_of_isSplitEpi _
end

def normalize (A : Type (u+1)) [Category.{u} A] [Abelian A]
    [∀ X : Scheme.{u}, HasSheafify X.smallEtaleTopology A]
    [∀ X : Scheme.{u}, EnoughInjectives (Sh X A)] (X : Scheme.{u}) :
    classes A X 0 ≅ inclusion A X := by
  have : ∀ M, IsIso ((initialMap (inclusion A X)).app M) := fun M => initial_all _ M
  have : IsIso (initialMap (inclusion A X)) :=
    NatIso.isIso_of_isIso_app _
  exact (asIso (initialMap (inclusion A X))).symm

def makePull (d : continuousChange.{u})
    (inj : ∀ {X Y : Scheme.{u}} (p : Y ⟶ X), (direct A d p).PreservesInjectiveObjects) :
    Pull A d := by
  let m : Maps A d 0 := fun {X Y p F G} a =>
    (normalize A X).hom.app F ≫ a.hom ≫ (pre A p).map ((normalize A Y).inv.app G)
  have hm : Natural (@m) := by
    intro X Y p F F' G G' a b f g w
    have h : f.hom ≫ b.hom = a.hom ≫ (pre A p).map g.hom := congrArg (fun t => t.hom) w
    simp only [m, ← Category.assoc]
    rw [(normalize A X).hom.naturality, Category.assoc _ _ b.hom]
    change (_ ≫ (f.hom ≫ b.hom)) ≫ _ = _
    rw [h]
    simp only [Category.assoc, ← Functor.map_comp, ← (normalize A Y).inv.naturality]
    rfl
  let R (n : ℕ) := {m : Maps A d n // Natural (@m)}
  let up (n : ℕ) (x : R n) := next x.property inj (fun _ F _ n => positive _ F n)
  let recMaps : ∀ n, R n := Nat.rec (motive := R) ⟨@m,hm⟩ fun n x =>
    ⟨@(up n x).choose, (up n x).choose_spec.2⟩
  refine { zero := normalize A
           map := fun a n => (recMaps n).val a
           natural := fun a b f g w n => (recMaps n).property a b f g w
           delta := fun s t f n => (up n (recMaps n)).choose_spec.1 s t f
           base := ?_ }
  intro X Y p F G a
  change m a ≫ (pre A p).map _ = _
  simp only [m, Category.assoc, ← Functor.map_comp, Iso.inv_hom_id_app,
    CategoryTheory.Functor.map_id]
  erw [Category.comp_id]

open EtaFiniteSite EtaLimitAcyclic
variable {I : Type u} [Category.{u} I] {D : I ⥤ Scheme.{u}}
  {S T : System D A d} {c : Cone D} {G H : Sh c.pt A}

structure ArrowSys (S T : System D A d) where
  f : ∀ i, S.F i ⟶ T.F i
  w : ∀ {i j : I} (a : j ⟶ i), f i ≫ T.tr a = S.tr a ≫ (direct A d (D.map a)).map (f j)

lemma push_square {Z : Scheme.{u}} {p : X ⟶ Y} (q : Y ⟶ Z) (r : X ⟶ Z) (e : r = p ≫ q)
    {F F' : Sh Y A} {K K' : Sh X A} (a : F ⟶ (direct A d p).obj K)
    (b : F' ⟶ (direct A d p).obj K') (f : F ⟶ F') (g : K ⟶ K')
    (w : f ≫ b = a ≫ (direct A d p).map g) :
    (direct A d q).map f ≫ push b q r e = push a q r e ≫ (direct A d r).map g := by
  unfold push
  rw [← Category.assoc, ← Functor.map_comp,w,Functor.map_comp,Category.assoc,Category.assoc,
    ← NatTrans.naturality]
  rfl

namespace ArrowSys
variable (m : ArrowSys S T)
abbrev π (i : I) := cokernel.π (m.f i)
def tr {i j : I} (a : j ⟶ i) :
    cokernel (m.f i) ⟶ (direct A d (D.map a)).obj (cokernel (m.f j)) :=
  cokernel.desc _ (T.tr a ≫ (direct A d (D.map a)).map (m.π j)) (by
    rw [← Category.assoc,m.w, Category.assoc,← Functor.map_comp,cokernel.condition,
      Functor.map_zero, comp_zero])

lemma fac {i j : I} (a : j ⟶ i) :
    m.π i ≫ m.tr a = T.tr a ≫ (direct A d (D.map a)).map (m.π j) :=
  cokernel.π_desc _ _ _

def quotient : System D A d where
  F i := cokernel (m.f i)
  tr := m.tr
  unit i U := by
    have h : m.tr (𝟙 i) = idLeg d _ (D.map_id i) _ := by
      rw [← cancel_epi (m.π i),m.fac]
      ext V
      cases V with | op V =>
        simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
          idLeg_app, T.unit]
        exact ((m.π i).hom.naturality _)
    rw [h,idLeg_app]
  comp {i j k} a b := by
    change m.tr (b ≫ a) = m.tr a ≫ push (m.tr b) _ _ (D.map_comp b a)
    rw [← cancel_epi (m.π i), m.fac,T.comp, ← Category.assoc (m.π i),m.fac]
    exact (by
      change (T.tr a ≫ push (T.tr b) _ _ (D.map_comp b a)) ≫ _ = _
      rw [Category.assoc,Category.assoc,push_square _ _ _ _ _ _ _ (m.fac b)])

def proj : ArrowSys T m.quotient := ⟨m.π,fun a => m.fac a⟩

def agrees (l : Legs S c G) (t : Legs T c H) (f : G ⟶ H) : Prop :=
  ∀ i, l i ≫ (direct A d (c.π.app i)).map f = m.f i ≫ t i

lemma existsMap {l : Legs S c G} {t : Legs T c H} (hl : ColimitSheaf S c l)
    (ht : Compatible T c t) : ∃ f, m.agrees l t f := by
  refine (hl.2 H (fun i => m.f i ≫ t i) ?_).exists
  intro i j a
  dsimp only
  rw [ht a, ← Category.assoc,m.w, Category.assoc, Functor.map_comp,Category.assoc]

lemma compatible_of_epi [∀ i, Epi (m.f i)] {l : Legs S c G} {t : Legs T c H}
    (hl : Compatible S c l) {f : G ⟶ H} (h : m.agrees l t f) : Compatible T c t := by
  intro i j a
  change t i = T.tr a ≫ push (t j) _ _ (c.w a).symm
  rw [← cancel_epi (m.f i),← h i,hl a,← Category.assoc (m.f i),m.w]
  change (S.tr a ≫ push (l j) _ _ (c.w a).symm) ≫ _ = _
  rw [Category.assoc,Category.assoc,push_square _ _ _ _ _ _ _ (h j).symm]
  rfl
end ArrowSys

lemma legs_ext {l : Legs S c G} (hl : ColimitSheaf S c l)
    {K : Sh c.pt A} {a b : G ⟶ K}
    (h : ∀ i, l i ≫ (direct A d (c.π.app i)).map a =
      l i ≫ (direct A d (c.π.app i)).map b) : a = b := by
  refine (hl.2 K (fun i => l i ≫ (direct A d (c.π.app i)).map b) ?_).unique h (fun _ => rfl)
  intro i j t
  dsimp only
  rw [hl.1 t,Category.assoc,Category.assoc,Functor.map_comp,Category.assoc,← NatTrans.naturality]
  rfl

namespace ArrowSys
variable (m : ArrowSys S T) {l : Legs S c G} {t : Legs T c H} {f : G ⟶ H}

lemma quotient_limit (hl : ColimitSheaf S c l) (ht : ColimitSheaf T c t) (h : m.agrees l t f) :
    ∃ u : Legs m.quotient c (cokernel f), ColimitSheaf m.quotient c u ∧
      m.proj.agrees t u (cokernel.π f) := by
  let u : Legs m.quotient c (cokernel f) := fun i =>
    cokernel.desc (m.f i) (t i ≫ (direct A d (c.π.app i)).map (cokernel.π f)) (by
      rw [← Category.assoc,← h i,Category.assoc,← Functor.map_comp,cokernel.condition,
        Functor.map_zero,comp_zero])
  have hu : m.proj.agrees t u (cokernel.π f) := fun i => (cokernel.π_desc _ _ _).symm
  have ep (i : I) : Epi (m.proj.f i) := inferInstanceAs (Epi (m.π i))
  have hc : Compatible m.quotient c u := m.proj.compatible_of_epi ht.1 hu
  refine ⟨u,⟨hc,?_⟩,hu⟩
  intro K v hv
  obtain ⟨b,hb⟩ := m.proj.existsMap ht hv
  have e : f ≫ b = 0 := by
    apply legs_ext hl
    intro i
    rw [Functor.map_comp, ← Category.assoc,h i, Category.assoc,hb i,Functor.map_zero,comp_zero,
      ← Category.assoc]
    change (m.f i ≫ cokernel.π (m.f i)) ≫ _ = _
    rw [cokernel.condition,zero_comp]
  refine ⟨cokernel.desc f b e,fun i => ?_,fun a ha => ?_⟩
  · rw [← cancel_epi (m.proj.f i), ← Category.assoc, ← hu i, Category.assoc,
      ← Functor.map_comp, cokernel.π_desc,hb i]
  · rw [← cancel_epi (cokernel.π f),cokernel.π_desc]
    apply legs_ext ht
    intro i
    rw [Functor.map_comp,← Category.assoc,hu i,Category.assoc,ha,hb i]
end ArrowSys

section
variable [HasColimitsOfSize.{u,u} A] [HasLimitsOfSize.{u,u} A] [AB5.{u} A]
  [IsCofiltered I] [∀ {i j} (a : i ⟶ j), IsAffineHom (D.map a)]
  [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)]

lemma app_mono {K L : Sh X A} (f : K ⟶ L) [Mono f] (U : X.Etale) :
    Mono (f.hom.app (op U)) :=
  inferInstanceAs (Mono ((inclusion A X ⋙ atObject A U).map f))

lemma limit_mono (hc : IsLimit c) (formula : Formula D c A)
    (m : ArrowSys S T) (mono : ∀ i, Mono (m.f i))
    {l : Legs S c G} {t : Legs T c H} {f : G ⟶ H}
    (hl : ColimitSheaf S c l) (ht : ColimitSheaf T c t) (h : m.agrees l t f) : Mono f := by
  have := Scheme.compactSpace_of_isLimit D c hc
  obtain ⟨k⟩ := IsCofiltered.nonempty (C := I)
  have := isAffineHom_π_app D c hc k
  have : QuasiSeparatedSpace c.pt := quasiSeparatedSpace_of_quasiSeparated (c.π.app k)
  obtain ⟨hd,he⟩ := EtaBasis.qcComparison.{u+1,u} c.pt
  have := he A
  constructor
  intro K a b e
  apply ((qcqs c.pt).ι.sheafPushforwardContinuous A (qcTopology c.pt) c.pt.smallEtaleTopology).map_injective
  ext V
  obtain ⟨⟨V,hV⟩⟩ := V
  change a.hom.app (op V) = b.hom.app (op V)
  obtain ⟨i,U,hu,⟨v⟩⟩ := descendObject D c hc V hV
  let E := inclusion A (D.obj i) ⋙ atObject A U
  let α : diagram S i ⟶ diagram T i :=
    { app := fun j => (direct A d (D.map j.unop.hom)).map (m.f j.unop.left)
      naturality := fun j k a => (push_square _ _ _ _ _ _ _ (m.w a.unop.left)).symm }
  let β := Functor.whiskerRight α E
  have hβ (j) : Mono (β.app j) := app_mono (m.f j.unop.left) _
  have := NatTrans.mono_of_mono_app β
  have e' : Mono (f.hom.app (op ((change (c.π.app i)).obj U))) :=
    colim.map_mono' β (stageColimit S c l formula hl U hu) (stageColimit T c t formula ht U hu)
      _ (fun j => congrArg E.map (push_square _ _ _ _ _ _ _ (h j.unop.left).symm).symm)
  rw [← cancel_mono (G.obj.map v.hom.op), ← a.hom.naturality, ← b.hom.naturality]
  have ee := congrArg (fun z => z.hom.app (op ((change (c.π.app i)).obj U))) e
  exact congrArg (fun z => K.obj.map v.hom.op ≫ z) ((cancel_mono (f.hom.app _)).mp ee)
end

section
variable {J : Type u} [Category.{u} J]

structure Test (c : Cone D) (J : Type u) [Category.{u} J] where
  index : J ⥤ I
  U : ∀ j, (D.obj (index.obj j)).Etale
  V : c.pt.Etale
  step : ∀ {j k : J} (a : k ⟶ j), U k ⟶ (change (D.map (index.map a))).obj (U j)
  leg : ∀ j, V ⟶ (change (c.π.app (index.obj j))).obj (U j)

namespace Test
variable (B : Test c J) (P : Pull A d) (S : System D A d) (l : Legs S c G)

def sections : Family J A where
  V j := (S.F (B.index.obj j)).obj.obj (op (B.U j))
  L := G.obj.obj (op B.V)
  f {j k} a := (S.tr (B.index.map a)).hom.app (op (B.U j)) ≫
    (S.F (B.index.obj k)).obj.map (B.step a).op
  l j := (l (B.index.obj j)).hom.app (op (B.U j)) ≫ G.obj.map (B.leg j).op

def groups (n : ℕ) : Family J A where
  V j := groupAt (S.F (B.index.obj j)) (B.U j) n
  L := groupAt G B.V n
  f a := along P (S.tr (B.index.map a)) _ (B.step a) n
  l j := along P (l (B.index.obj j)) _ (B.leg j) n

def obj (c : Cone D) (i : I) (U : (D.obj i).Etale) : Test c (Over i) where
  index := Over.forget i
  U j := (change (D.map j.hom)).obj U
  V := (change (c.π.app i)).obj U
  step {j k} a := (cmp (show D.map k.hom = D.map a.left ≫ D.map j.hom by
    rw [← D.map_comp, Over.w])).app U
  leg j := (cmp (c.w j.hom).symm).app U

def whole (c : Cone D) : Test c I where
  index := 𝟭 I
  U _ := identityObject _
  V := identityObject _
  step a := (overIdentity (D.map a)).inv
  leg j := (overIdentity (c.π.app j)).inv

abbrev norm (F : Sh X A) (U : X.Etale) := ((P.zero X).app F).app (op U)

lemma normalized {p : Y ⟶ X} {F : Sh X A} {K : Sh Y A}
    (a : F ⟶ (direct A d p).obj K) (U : X.Etale) {V : Y.Etale} (e : V ⟶ (change p).obj U) :
    (a.hom.app (op U) ≫ K.obj.map e.op) ≫ (norm P K V).inv =
      (norm P F U).inv ≫ along P a U e 0 := by
  have h := NatTrans.congr_app (P.base a) (op U)
  change (P.map a 0).app (op U) ≫ ((P.zero Y).hom.app K).app (op ((change p).obj U)) =
    ((P.zero X).hom.app F).app (op U) ≫ a.hom.app (op U) at h
  rw [← cancel_mono (norm P K V).hom, Category.assoc, Iso.inv_hom_id,Category.comp_id,
    Category.assoc]
  unfold along
  simp only [norm, Iso.app_hom,Iso.app_inv,Category.assoc]
  erw [((P.zero Y).hom.app K).naturality, ← Category.assoc ((P.map a 0).app _),h,
    Category.assoc, ← Category.assoc, (norm P F U).inv_hom_id, Category.id_comp]
  rfl

lemma zero (h : (B.sections S l).Good) : (B.groups P S l 0).Good := by
  apply Family.transfer _ (B.groups P S l 0) h
    (fun j => (norm P (S.F (B.index.obj j)) (B.U j)).inv) (norm P G B.V).inv
  · exact fun a => normalized P (S.tr (B.index.map a)) _ (B.step a)
  · exact fun j => normalized P (l _) _ (B.leg j)
  · exact fun _ _ b _ => ⟨(norm P G B.V).hom ≫ b, Iso.inv_hom_id_assoc _ _⟩
end Test
end

def Family.restrict (R : Family I A) (i : I) : Family (Over i) A where
  V j := R.V j.left
  L := R.L
  f a := R.f a.left
  l j := R.l j.left

lemma Family.of_over [IsCofiltered I] (R : Family I A)
    (h : ∀ i, (R.restrict i).Good) : R.Good := by
  have leg {j k : I} (a : k ⟶ j) : R.f a ≫ R.l k = R.l j :=
    (h j).2.2.1 (Over.homMk (U := Over.mk a) (V := Over.mk (𝟙 j)) a (Category.comp_id _))
  refine ⟨fun j => (h j).1 (Over.mk (𝟙 j)),?_,fun a => leg a,?_⟩
  · intro j k r a b
    exact (h j).2.1 (Over.homMk (U := Over.mk a) (V := Over.mk (𝟙 j)) a (Category.comp_id _))
      (Over.homMk (U := Over.mk (b ≫ a)) b rfl)
  intro B m hm
  obtain ⟨i⟩ := IsCofiltered.nonempty (C := I)
  obtain ⟨g,hg,hu⟩ := (h i).2.2.2 B (fun j => m j.left) (fun a => hm a.left)
  refine ⟨g,fun j => ?_,fun f hf => hu f (fun k => hf k.left)⟩
  let a := IsCofiltered.minToLeft i j
  let b := IsCofiltered.minToRight i j
  have e : R.l _ ≫ g = m _ := hg (Over.mk a)
  erw [← leg b,Category.assoc,e,hm]

lemma id_ext {U : X.Etale} (a b : U ⟶ identityObject X) : a = b := by
  apply MorphismProperty.Over.Hom.ext
  have ha : a.left ≫ 𝟙 X = U.hom := a.w
  have hb : b.left ≫ 𝟙 X = U.hom := b.w
  simpa using ha.trans hb.symm

abbrev idIso (p : Y ⟶ X) (F : Sh Y A) := F.obj.mapIso (overIdentity p).symm.op

lemma id_square {Z : Scheme.{u}} {p : Y ⟶ X} (q : X ⟶ Z) (r : Y ⟶ Z)
    (e : r = p ≫ q) {F : Sh X A} {K : Sh Y A} (a : F ⟶ (direct A d p).obj K) :
    (a.hom.app (op ((change q).obj (identityObject Z))) ≫
      K.obj.map ((cmp e).app (identityObject Z)).op) ≫ (idIso r K).hom =
    (idIso q F).hom ≫ a.hom.app (op (identityObject X)) ≫ (idIso p K).hom := by
  have w : (overIdentity r).inv ≫ (cmp e).app (identityObject Z) =
      (overIdentity p).inv ≫ (change p).map (overIdentity q).inv := by
    rw [← cancel_mono ((change p).map (overIdentity q).hom),Category.assoc, Category.assoc,
      ← Functor.map_comp,Iso.inv_hom_id,(change p).map_id,Category.comp_id,
      ← cancel_mono (overIdentity p).hom]
    exact id_ext _ _
  change (_ ≫ _) ≫ K.obj.map (overIdentity r).inv.op =
    F.obj.map (overIdentity q).inv.op ≫ _ ≫ K.obj.map (overIdentity p).inv.op
  rw [Category.assoc,← Functor.map_comp,← op_comp,w,op_comp,Functor.map_comp,← Category.assoc,
    ← Category.assoc, a.hom.naturality]
  rfl

lemma whole_sections [IsCofiltered I] [∀ i, CompactSpace (D.obj i)]
    [∀ i, QuasiSeparatedSpace (D.obj i)] (formula : Formula D c A)
    {l : Legs S c G} (hl : ColimitSheaf S c l) : ((Test.whole c).sections S l).Good := by
  apply Family.of_over
  intro i
  let U := identityObject (D.obj i)
  have hu : qcqs _ U := ⟨inferInstanceAs (CompactSpace (D.obj i)),
    inferInstanceAs (QuasiSeparatedSpace (D.obj i))⟩
  have hs : ((Test.obj c i U).sections S l).Good := (formula d S).2 G l hl i U hu
  apply Family.transfer _ (((Test.whole c).sections S l).restrict i) hs
    (fun j => (idIso (D.map j.hom) (S.F j.left)).hom) (idIso (c.π.app i) G).hom
  · intro j k a
    exact id_square (D.map j.hom) (D.map k.hom) (by rw [← D.map_comp, Over.w]) (S.tr a.left)
  · intro j
    exact id_square _ _ (c.w j.hom).symm (l j.left)
  · exact fun _ _ b _ => ⟨(idIso (c.π.app i) G).inv ≫ b, Iso.hom_inv_id_assoc _ _⟩

section
variable (P : Pull A d) {K L : Sh X A} {K' L' : Sh Y A}
  {p : Y ⟶ X} (f : K ⟶ L) (g : K' ⟶ L') (U : X.Etale) {V : Y.Etale}
  (e : V ⟶ (change p).obj U) (n : ℕ)

abbrev coeff : groupAt K U n ⟶ groupAt L U n :=
  ((classes A X n).map f).app (op U)

lemma coeff_nat (a : K ⟶ (direct A d p).obj K') (b : L ⟶ (direct A d p).obj L')
    (w : f ≫ b = a ≫ (direct A d p).map g) :
    along P a U e n ≫ coeff g V n = coeff f U n ≫ along P b U e n := by
  have h := NatTrans.congr_app (P.natural a b f g w n) (op U)
  unfold along coeff
  rw [Category.assoc,((classes A Y n).map g).naturality,← Category.assoc,← Category.assoc]
  exact congrArg (fun r => r ≫ ((classes A Y n).obj L').map e.op) h.symm

abbrev seq (f : K ⟶ L) := ShortComplex.mk _ _ (cokernel.condition f)
lemma exactSeq (f : K ⟶ L) [Mono f] : (seq f).ShortExact :=
  { exact := ShortComplex.exact_cokernel f }

variable [Mono f] [Mono g]
abbrev conn : groupAt (cokernel f) U n ⟶ groupAt K U (n+1) :=
  (boundary (exactSeq f) n).app (op U)

lemma conn_nat (a : K ⟶ (direct A d p).obj K') (b : L ⟶ (direct A d p).obj L')
    (z : cokernel f ⟶ (direct A d p).obj (cokernel g))
    (w : f ≫ b = a ≫ (direct A d p).map g)
    (v : cokernel.π f ≫ z = b ≫ (direct A d p).map (cokernel.π g)) :
    along P z U e n ≫ conn g V n = conn f U n ≫ along P a U e (n+1) := by
  let φ : seq f ⟶ (seq g).map (direct A d p) := ⟨a,b,z,w.symm,v.symm⟩
  have h := NatTrans.congr_app (P.delta (exactSeq f) (exactSeq g) φ n) (op U)
  unfold along conn
  rw [Category.assoc,(boundary (exactSeq g) n).naturality,← Category.assoc,← Category.assoc]
  exact congrArg (fun r => r ≫ ((classes A Y (n+1)).obj K').map e.op) h.symm

lemma conn_exact :
    ∃ w, (ShortComplex.mk (coeff (cokernel.π f) U n) (conn f U n) w).Exact := by
  obtain ⟨w,h⟩ := boundary_exact (exactSeq f) n
  exact ⟨_, h.map (atObject A U)⟩

lemma conn_epi (h : IsZero (groupAt L U (n+1))) : Epi (conn f U n) := by
  obtain ⟨w,ex⟩ := ((EtaDerived.exactness.{u,u+1} (Sh X A)).2.2 _
    (Derived.derive (inclusion A X)) _
    ((EtaDerived.exactness.{u,u+1} (Sh X A)).1 (exactSeq f)) n).2.2
  exact (ex.map (atObject A U)).epi_f (h.eq_of_tgt _ _)
end

section
variable {J : Type u} [Category.{u} J] (B : Test c J) (P : Pull A d)
  {l : Legs S c G} {t : Legs T c H} {f : G ⟶ H}

lemma shift (m : ArrowSys S T) [∀ i, Mono (m.f i)] [Mono f]
    {u : Legs m.quotient c (cokernel f)} (h : m.agrees l t f) (hu : m.proj.agrees t u (cokernel.π f))
    (n : ℕ) (van : ∀ j, IsZero (groupAt (T.F (B.index.obj j)) (B.U j) (n+1)))
    (van' : IsZero (groupAt H B.V (n+1)))
    (ih : (B.groups P T t n).Good) (iq : (B.groups P m.quotient u n).Good) :
    (B.groups P S l (n+1)).Good := by
  have ep (j : J) := conn_epi (m.f (B.index.obj j)) (B.U j) n (van j)
  have := conn_epi f B.V n van'
  refine Family.quotient _ _ (B.groups P S l (n+1)) ih iq
    (fun j => coeff (m.π (B.index.obj j)) (B.U j) n) (coeff (cokernel.π f) B.V n)
    (fun j => conn (m.f (B.index.obj j)) (B.U j) n) (conn f B.V n) ?_ ?_ ?_ ?_ (conn_exact f B.V n)
  · intro j k a
    exact conn_nat P _ _ _ (B.step a) n (S.tr _) (T.tr _) (m.tr _) (m.w _) (m.fac _)
  · intro j
    exact conn_nat P _ _ _ (B.leg j) n (l _) (t _) (u _) (h _).symm (hu _).symm
  · intro j
    exact coeff_nat P _ _ _ (B.leg j) n (t _) (u _) (hu _).symm
  · intro j
    exact (conn_exact (m.f (B.index.obj j)) (B.U j) n).choose
end

section
variable [HasColimitsOfSize.{u,u} A] [HasLimitsOfSize.{u,u} A] [AB5.{u} A]
open Specs.GeoVolumeTwo.EtaLimitAcyclic

lemma induction_step [IsCofiltered I] [∀ {i j} (a : i ⟶ j), IsAffineHom (D.map a)]
    [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)]
    (hc : IsLimit c) (formula : Formula D c A) (emb : embeddings A) (acy : vanishing A)
    (P : Pull A d) {J : Type u} [Category.{u} J] (B : Test c J) (hv : qcqs _ B.V)
    (base : ∀ (S : System D A d) (G : Sh c.pt A) (l : Legs S c G),
      ColimitSheaf S c l → (B.sections S l).Good) (n : ℕ)
    (S : System D A d) (G : Sh c.pt A) (l : Legs S c G) (hl : ColimitSheaf S c l) :
    (B.groups P S l n).Good := by
  induction n generalizing S G with
  | zero => exact B.zero P S l (base S G l hl)
  | succ n ih =>
    obtain ⟨T,a,hinj,hmono,hw⟩ := emb D d S
    let m : ArrowSys S T := ⟨a,hw⟩
    have hm (i : I) : Mono (m.f i) := hmono i
    obtain ⟨H,t,ht⟩ := (formula d T).1
    obtain ⟨f,hf⟩ := m.existsMap hl ht.1
    have := limit_mono hc formula m hm hl ht hf
    obtain ⟨u,hu,he⟩ := m.quotient_limit hl ht hf
    apply shift B P m hf he n _ _ (ih T H t ht) (ih m.quotient _ u hu)
    · intro j
      have := hinj (B.index.obj j)
      exact (atObject A (B.U j)).map_isZero (positive (inclusion A _) (T.F _) n)
    · exact acy D c hc d T hinj H t ht B.V hv _ (Nat.succ_pos _)

lemma continuity (emb : embeddings A) (acy : vanishing A)
    (sys : ∀ d : continuousChange.{u}, Nonempty (Derived.System A d))
    (sectionFormula : ∀ {I : Type u} [Category.{u} I] [IsCofiltered I] (D : I ⥤ Scheme.{u})
      [∀ {i j} (a : i ⟶ j), IsAffineHom (D.map a)]
      [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)]
      (c : Cone D), IsLimit c → Formula D c A) : statement A := by
  intro d
  obtain ⟨s⟩ := sys d
  let P : Pull A d := makePull d s.inj
  refine ⟨P,?_⟩
  intro I _ _ D _ _ _ c hc S
  have formula := sectionFormula D c hc
  refine ⟨(formula d S).1,?_⟩
  intro G l hl n
  have := Scheme.compactSpace_of_isLimit D c hc
  obtain ⟨k⟩ := IsCofiltered.nonempty (C := I)
  have := isAffineHom_π_app D c hc k
  have : QuasiSeparatedSpace c.pt := quasiSeparatedSpace_of_quasiSeparated (c.π.app k)
  constructor
  · have hv : qcqs c.pt (identityObject c.pt) :=
      ⟨inferInstanceAs (CompactSpace c.pt),inferInstanceAs (QuasiSeparatedSpace c.pt)⟩
    exact induction_step hc formula emb acy P (Test.whole c) hv
      (fun _ _ _ h => whole_sections formula h) n S G l hl
  intro i U hu
  exact induction_step hc formula emb acy P (Test.obj c i U) (qcqs_change (R := c.pt) (c.π.app i) hu)
    (fun T H t ht => (formula d T).2 H t ht i U hu) n S G l hl
end

theorem groups : Specs.GeoVolumeTwo.ETAA08.groups.{u} :=
  continuity EtaLimitAcyclic.embedAb EtaLimitAcyclic.acyclicAb
    (fun d => (EtaDerived.systems.2.2.2 d).1)
    (fun D _ _ _ c hc => (EtaFiniteSite.sections D c hc).1)

theorem modules : Specs.GeoVolumeTwo.ETAA08.modules.{u} :=
  fun R _ => continuity (EtaLimitAcyclic.embedMod R) (EtaLimitAcyclic.acyclicMod R)
    (fun d => (EtaDerived.systems.2.2.2 d).2 R)
    (fun D _ _ _ c hc => (EtaFiniteSite.sections D c hc).2 R)

end GeoVolumeTwo.ETAA08
