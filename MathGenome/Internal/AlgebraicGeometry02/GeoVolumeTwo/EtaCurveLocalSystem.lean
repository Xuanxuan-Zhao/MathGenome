import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.CurveModel
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperQuasiFiniteIsFinite
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.IntegralCurves
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.NormalCurveExtension
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothDimensionStrata
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.CategoryTheory.Adjunction.Triple
import Mathlib.CategoryTheory.Monad.Adjunction
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaSlice
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ETA03
import Mathlib.Algebra.Module.ZMod
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.CategoryTheory.MorphismProperty.Retract
import Mathlib.RingTheory.Coprime.Lemmas
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaCurveLocalSystem
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaCurveConstant
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaNonzeroLineCover
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaPrimeLineQuotient
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaFiniteEtaleSheetTrace

/-!
# Field extension for local systems on a curve

We induct on the size of a geometric stalk. At each step a connected
finite étale cover of degree prime to the coefficient prime makes a
constant line available. On the completed cover, extension by zero of
that line is handled by the finite boundary and constant comparison.
The quotient has smaller stalks. Exactness, finite pushforward and the
trace retraction then give the original restriction isomorphism.
-/
namespace GeoVolumeTwo.EtaCurveLocalSystem

universe u v
noncomputable section
open AlgebraicGeometry CategoryTheory Limits GeoVolumeTwo.Etale
open GeoVolumeTwo.Etale.Derived DerivedCategory.Plus
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 380000

/-- Divide the trace by the degree on coefficients killed by l. -/
lemma traceRetract {C : Type*} [Category* C] [Preadditive C] {L B : C}
    {l d : ℕ} (hl : l.Prime) (hd : ¬ l ∣ d) (hL : l • 𝟙 L = 0)
    (i : L ⟶ B) (t : B ⟶ L) (ht : i ≫ t = d • 𝟙 L) : Nonempty (Retract L B) := by
  obtain ⟨a,b,h⟩ := (hl.coprime_iff_not_dvd.mpr hd).isCoprime
  refine ⟨⟨i, b • t, ?_⟩⟩
  have e := congrArg (fun z : ℤ => z • 𝟙 L) h
  simp only [add_smul, mul_smul, natCast_zsmul, hL, smul_zero, zero_add, one_smul] at e
  rw [Preadditive.comp_zsmul, ht]
  exact e

variable {X Y : Scheme.{u}} {c : continuousChange.{u}} (s : Derived.System AddCommGrpCat.{u} c)
    (f : X ⟶ Y) (hf : IsIso (comparison (Slice.sectionsIso AddCommGrpCat.{u} c f)))

def restrictionNat (n : ℕ) :
    H AddCommGrpCat.{u} Y n ⟶ inverseImage AddCommGrpCat.{u} f ⋙ H AddCommGrpCat.{u} X n where
  app M := Slice.pullCohomology s f hf (M := M) (𝟙 _) n
  naturality M N a := by
    have := s.add f
    let i := comparison (Slice.sectionsIso AddCommGrpCat.{u} c f)
    have h := (inv i).naturality ((singleFunctor _ 0).map ((inverseImage AddCommGrpCat.{u} f).map a))
    simp only [NatIso.isIso_inv_app, Functor.comp_map] at h
    unfold Slice.pullCohomology H higher Low.pullOne
    simp only [Functor.comp_map, ← Functor.map_comp, Category.assoc]
    rw [← h, ← Category.assoc, ← Functor.map_comp, ← Functor.map_comp_assoc,
      ← Adjunction.homEquiv_naturality_left, ← Adjunction.homEquiv_naturality_right,
      ← Category.assoc, EtaLowEdge.oneNat, Category.assoc, ← Functor.map_comp,
      Category.assoc, ← Functor.map_comp, Category.comp_id, Category.id_comp]

lemma comparisonOfRetract {M N : AbSheaf Y} (r : Retract M N) (n : ℕ)
    (h : IsIso (Slice.pullCohomology s f hf (M := N) (𝟙 _) n)) :
    IsIso (Slice.pullCohomology s f hf (M := M) (𝟙 _) n) :=
  MorphismProperty.of_retract (P := MorphismProperty.isomorphisms AddCommGrpCat.{u})
    ((restrictionNat s f hf n).retractArrowApp r) h

lemma comparisonOfTrace {U : Scheme.{u}} (j : U ⟶ Y) [IsOpenImmersion j]
    {L B : AbSheaf U} {l d : ℕ} (hl : l.Prime) (hd : ¬ l ∣ d) (hL : l • 𝟙 L = 0)
    (i : L ⟶ B) (t : B ⟶ L) (ht : i ≫ t = d • 𝟙 L) (n : ℕ)
    (h : IsIso (Slice.pullCohomology s f hf (M := (shriek AddCommGrpCat.{u} j).obj B) (𝟙 _) n)) :
    IsIso (Slice.pullCohomology s f hf (M := (shriek AddCommGrpCat.{u} j).obj L) (𝟙 _) n) := by
  obtain ⟨r⟩ := traceRetract hl hd hL i t ht
  exact comparisonOfRetract s f hf (M := (shriek AddCommGrpCat.{u} j).obj L)
    (N := (shriek AddCommGrpCat.{u} j).obj B) (r.map (shriek AddCommGrpCat.{u} j)) n h

end
end GeoVolumeTwo.EtaCurveLocalSystem

namespace GeoVolumeTwo.EtaCurveLocalSystem
open AlgebraicGeometry CategoryTheory Limits GeoVolumeTwo.Etale
universe u
noncomputable section
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

lemma forgetPreserves (Y : Scheme.{u}) :
    Y.smallEtaleTopology.PreservesSheafification (forget AddCommGrpCat.{u}) := by
  let Ω := fun y : Y => AlgebraicClosure (Y.residueField y)
  let pt : ∀ y : Y, Point Y (Ω y) := fun y =>
    Spec.map (CommRingCat.ofHom (algebraMap (Y.residueField y) (Ω y))) ≫ Y.fromSpecResidueField y
  have cover : (⋃ y, Set.range (pt y)) = Set.univ := by
    ext y
    exact iff_of_true (Set.mem_iUnion.mpr ⟨y, default, by
      unfold pt; rw [Scheme.Hom.comp_apply]; exact Y.fromSpecResidueField_apply y _⟩) (Set.mem_univ y)
  have hc := Scheme.isConservative_pointSmallEtale pt cover
  constructor
  intro F G a ha
  change Y.smallEtaleTopology.W (Functor.whiskerRight a (forget AddCommGrpCat.{u}))
  apply (hc.W_iff _).mpr
  intro P
  have := (hc.W_iff _).mp ha P
  let e := P.obj.presheafFiberCompIso (forget AddCommGrpCat.{u})
  exact ((MorphismProperty.isomorphisms (Type u)).arrow_mk_iso_iff
    (((Functor.mapArrowFunctor _ _).mapIso e).app (Arrow.mk a))).mpr
      (inferInstanceAs (IsIso ((forget AddCommGrpCat.{u}).map (P.obj.presheafFiber.map a))))

lemma forgetLocal {Y : Scheme.{u}} {L : AbSheaf Y} (h : finiteLocallyConstantAb L) :
    finiteLocallyConstantSet ((sheafCompose Y.smallEtaleTopology (forget AddCommGrpCat.{u})).obj L) := by
  have := forgetPreserves Y
  intro y
  obtain ⟨U,z,hz,A,hA,⟨e⟩⟩ := h y
  refine ⟨U,z,hz,A,hA,⟨?_⟩⟩
  let a := (constantCommuteCompose Y.smallEtaleTopology (forget AddCommGrpCat.{u})).app A
  exact Functor.isoWhiskerRight e (forget AddCommGrpCat.{u}) ≪≫
    Functor.isoWhiskerLeft (Over.forget U).op
      ((sheafToPresheaf _ _).mapIso a)

abbrev stalkModule {Y : Scheme.{u}} {L : AbSheaf Y} {l : ℕ} (hL : l • 𝟙 L = 0)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (p : Point Y Ω) :
    Module (ZMod l) ((stalkAb p).obj L) := by
  have := (stalkAb p).additive_of_preserves_binary_products
  apply AddCommGroup.zmodModule
  intro x
  have h := congrArg (stalkAb p).map hL
  rw [Functor.map_nsmul, CategoryTheory.Functor.map_id, Functor.map_zero] at h
  have e := congrArg AddCommGrpCat.Hom.hom h
  rw [AddCommGrpCat.hom_nsmul] at e
  exact DFunLike.congr_fun e x

open Opposite

lemma finiteSetStalk {Y : Scheme.{u}} {F : SetSheaf Y} (h : finiteLocallyConstantSet F)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (p : Point Y Ω) :
    Finite ((stalkSet p).obj F) := by
  obtain ⟨U,y,hy,A,hA,⟨e⟩⟩ := h (p default)
  obtain ⟨t,ht,_⟩ := Scheme.exists_fac_of_etale_of_isSepClosed U.hom p y hy
  let P := Scheme.pointSmallEtale p
  let u : P.fiber.obj U := Over.homMk t ht
  let a := toSheafify Y.smallEtaleTopology ((Functor.const Y.Etaleᵒᵖ).obj A)
  let s : A → F.obj.obj (op U) := fun x =>
    e.inv.app (op (Over.mk (𝟙 U))) (a.app (op U) x)
  refine Finite.of_surjective (fun x => P.toPresheafFiber U u F.obj (s x)) ?_
  intro z
  obtain ⟨W,w,b,rfl⟩ := P.toPresheafFiber_jointly_surjective (P := F.obj) z
  obtain ⟨R,I,J,_⟩ := IsCofilteredOrEmpty.cone_objs
    (P.fiber.elementsMk U u) (P.fiber.elementsMk W w)
  let T := R.obj
  let r := R.val
  obtain ⟨i,hi⟩ := I
  obtain ⟨j,hj⟩ := J
  change P.fiber.map i r = u at hi
  change P.fiber.map j r = w at hj
  let c := F.obj.map j.op b
  let d := e.hom.app (op (Over.mk i)) c
  obtain ⟨D,g,⟨x,hx⟩,v,hv⟩ := P.jointly_surjective _
    (Presheaf.imageSieve_mem Y.smallEtaleTopology a (U := op T) d) r
  refine ⟨x, ?_⟩
  have H : F.obj.map (g ≫ i).op (s x) = F.obj.map g.op c := by
    let k : Over.mk (g ≫ i) ⟶ Over.mk i := Over.homMk g rfl
    let m : Over.mk (g ≫ i) ⟶ Over.mk (𝟙 U) := Over.homMk (g ≫ i) (Category.comp_id _)
    have h₁ := e.inv.naturality_apply m.op (a.app (op U) x)
    have h₂ := e.inv.naturality_apply k.op d
    have h₃ : a.app (op D) x = ((constantSet Y).obj A).obj.map (g ≫ i).op
        (a.app (op U) x) := a.naturality_apply (g ≫ i).op x
    have h₄ : e.inv.app (op (Over.mk i)) d = c := ConcreteCategory.congr_hom
      (e.hom_inv_id_app (op (Over.mk i))) c
    rw [h₄] at h₂
    exact h₁.symm.trans ((congrArg (e.inv.app (op (Over.mk (g ≫ i))))
      (h₃.symm.trans hx)).trans h₂)
  have eq := congrArg (P.toPresheafFiber D v F.obj) H
  dsimp only [c] at eq
  rw [P.toPresheafFiber_w_apply, P.toPresheafFiber_w_apply, P.toPresheafFiber_w_apply,
    CategoryTheory.Functor.map_comp, types_comp_apply, hv, hi, hj] at eq
  exact eq

lemma stalkFinite {Y : Scheme.{u}} {L : AbSheaf Y} (h : finiteLocallyConstantAb L)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (p : Point Y Ω) :
    Finite ((stalkAb p).obj L) := by
  have := finiteSetStalk (forgetLocal h) p
  exact Finite.of_equiv ((stalkSet p).obj ((sheafCompose Y.smallEtaleTopology (forget AddCommGrpCat.{u})).obj L))
    (((Scheme.pointSmallEtale p).sheafFiberCompIso
    (forget AddCommGrpCat.{u})).app L).toEquiv

open GeoVolumeTwo.Etale.Derived

attribute [local instance] HasDerivedCategory.standard

lemma zeroRestriction {X Y U : Scheme.{u}} {c : continuousChange.{u}}
    (s : Derived.System AddCommGrpCat.{u} c) (f : X ⟶ Y)
    (hf : IsIso (comparison (Slice.sectionsIso AddCommGrpCat.{u} c f)))
    (j : U ⟶ Y) [IsOpenImmersion j] {L : AbSheaf U} (h : IsZero L) (n : ℕ) :
    IsIso (Slice.pullCohomology s f hf (M := (shriek AddCommGrpCat.{u} j).obj L) (𝟙 _) n) := by
  have := (EtaImages.groups.2 j).1
  have := s.add f
  have h₁ := (shriek AddCommGrpCat.{u} j).map_isZero h
  have h₂ := (inverseImage AddCommGrpCat.{u} f).map_isZero h₁
  exact ((H AddCommGrpCat.{u} Y n).map_isZero h₁).isIso
    ((H AddCommGrpCat.{u} X n).map_isZero h₂) _
end
end GeoVolumeTwo.EtaCurveLocalSystem

namespace GeoVolumeTwo.EtaCurveLocalSystem
open CategoryTheory Limits AlgebraicGeometry GeoVolumeTwo.Etale
open GeoVolumeTwo.Etale.Derived DerivedCategory.Plus Pretriangulated
universe u v w
noncomputable section
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 650000

section
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]

lemma deriveGE [EnoughInjectives C] (F : C ⥤ D) [F.Additive]
    (K : DerivedCategory.Plus C) (n : ℤ) [K.IsGE n] : ((derive F).obj K).IsGE n := by
  obtain ⟨L, hL, ⟨i⟩⟩ := exists_injective_nonempty_iso K n
  let T := (InjectiveObject.ι C).mapCochainComplexPlus.obj L
  have (m : ℤ) : Injective (T.obj.X m) := (L.obj.X m).property
  have := EtaDerived.unitIso F T
  have h : IsGE ((F.mapCochainComplexPlus ⋙ Q).obj T) n := by
    rw [← isGE_ι_obj_iff]
    change (DerivedCategory.Q.obj ((F.mapHomologicalComplex _).obj
      (((InjectiveObject.ι C).mapHomologicalComplex _).obj L.obj))).IsGE n
    rw [DerivedCategory.isGE_Q_obj_iff]
    infer_instance
  exact TStructure.t.isGE_of_iso (asIso (F.rightDerivedFunctorPlusUnit.app T) ≪≫
    (derive F).mapIso i) n

lemma detectNat {K L : DerivedCategory.Plus C} [K.IsGE 0] [L.IsGE 0] (a : K ⟶ L) :
    IsIso a ↔ ∀ n : ℕ, IsIso ((homologyFunctor C n).map a) := by
  refine ⟨fun _ _ => by infer_instance, fun h => (DerivedCategory.Plus.isIso_iff a).mpr ?_⟩
  intro n
  by_cases hn : n < 0
  · exact (isZero_homology_of_isGE K 0 n hn).isIso (isZero_homology_of_isGE L 0 n hn) _
  · obtain ⟨m,rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt hn)
    exact h m

lemma isoTriangle {F G : DerivedCategory.Plus C ⥤ DerivedCategory.Plus D}
    [F.CommShift ℤ] [G.CommShift ℤ] [F.IsTriangulated] [G.IsTriangulated]
    (a : F ⟶ G) [NatTrans.CommShift a ℤ] {T : Triangle (DerivedCategory.Plus C)}
    (ht : T ∈ distTriang _) :
    (IsIso (a.app T.obj₂) → IsIso (a.app T.obj₃) → IsIso (a.app T.obj₁)) ∧
    (IsIso (a.app T.obj₁) → IsIso (a.app T.obj₃) → IsIso (a.app T.obj₂)) ∧
    (IsIso (a.app T.obj₁) → IsIso (a.app T.obj₂) → IsIso (a.app T.obj₃)) := by
  let r : F.mapTriangle.obj T ⟶ G.mapTriangle.obj T :=
    { hom₁ := a.app T.obj₁
      hom₂ := a.app T.obj₂
      hom₃ := a.app T.obj₃
      comm₁ := a.naturality T.mor₁
      comm₂ := a.naturality T.mor₂
      comm₃ := by
        dsimp
        rw [Category.assoc, NatTrans.shift_app_comm, ← Category.assoc, a.naturality,
          Category.assoc] }
  have hF := F.map_distinguished T ht
  have hG := G.map_distinguished T ht
  exact ⟨isIso₁_of_isIso₂₃ r hF hG, isIso₂_of_isIso₁₃ r hF hG, isIso₃_of_isIso₁₂ r hF hG⟩
end

variable {X Y : Scheme.{u}} {c : continuousChange.{u}}
  (s : Derived.System AddCommGrpCat.{u} c) (f : X ⟶ Y)
  (hf : IsIso (comparison (Slice.sectionsIso AddCommGrpCat.{u} c f)))

def compares (M : AbSheaf Y) : Prop :=
  ∀ n : ℕ, IsIso (Slice.pullCohomology s f hf (M := M) (𝟙 _) n)

/-- Detect the comparison using only the unit on the derived category.
The two changes of model in the definition of pullCohomology are invertible. -/
lemma compares_iff (M : AbSheaf Y) :
    compares s f hf M ↔ IsIso ((RGamma AddCommGrpCat.{u} Y).map
      ((s.derivedAdj f).unit.app (Low.one M))) := by
  have := s.add f
  let N := (inverseImage AddCommGrpCat.{u} f).obj M
  have : ((RGamma AddCommGrpCat.{u} Y).obj (Low.one M)).IsGE 0 :=
    deriveGE _ _ _
  have : ((RGamma AddCommGrpCat.{u} X).obj (Low.one N)).IsGE 0 :=
    deriveGE _ _ _
  let b : (RGamma AddCommGrpCat.{u} Y).obj (Low.one M) ⟶
      (RGamma AddCommGrpCat.{u} X).obj (Low.one N) :=
    (RGamma AddCommGrpCat.{u} Y).map ((s.derivedAdj f).homEquiv _ _
      ((Low.pullOne s f M).hom ≫ (singleFunctor _ 0).map (𝟙 N))) ≫
        inv ((comparison (Slice.sectionsIso AddCommGrpCat.{u} c f)).app (Low.one N))
  refine (detectNat b).symm.trans ?_
  unfold b
  rw [isIso_comp_right_iff, Adjunction.homEquiv_unit, Functor.map_comp, isIso_comp_right_iff]

lemma compares_shortExact {S : ShortComplex (AbSheaf Y)} (hS : S.ShortExact) :
    (compares s f hf S.X₂ → compares s f hf S.X₃ → compares s f hf S.X₁) ∧
    (compares s f hf S.X₁ → compares s f hf S.X₃ → compares s f hf S.X₂) ∧
    (compares s f hf S.X₁ → compares s f hf S.X₂ → compares s f hf S.X₃) := by
  simp only [compares_iff]
  have := s.add f
  have := (s.law f).2.1
  exact isoTriangle (Functor.whiskerRight (s.derivedAdj f).unit (RGamma AddCommGrpCat.{u} Y))
    ((EtaDerived.exactness.{u,u} _).1 hS)

section Transfer
variable {B C D E A : Type*} [Category* B] [Category* C] [Category* D] [Category* E]
  [Category* A] {L : B ⥤ C} {M : D ⥤ E} {R : C ⥤ B} {S : E ⥤ D}
  {G : B ⥤ D} {J : C ⥤ E} {P : B ⥤ A} {T : D ⥤ A}

/-- An invertible mate transports the unit comparison through a pushforward. -/
lemma transferUnit (a : L ⊣ R) (b : M ⊣ S) (α : R ⋙ G ⟶ J ⋙ S) [IsIso α]
    (e : P ≅ G ⋙ T) (N : B) {N' : D} (i : G.obj N ≅ N')
    (hi : IsIso (((mateEquiv a b).symm α).app N))
    (h : IsIso (P.map (a.unit.app N))) : IsIso (T.map (b.unit.app N')) := by
  have h' := (NatIso.isIso_map_iff e _).mp h
  change IsIso (T.map (G.map (a.unit.app N))) at h'
  have hα := congrArg T.map (unit_mateEquiv_symm a b α N)
  rw [Functor.map_comp, Functor.map_comp] at hα
  simp only [Functor.id_obj] at hα
  have hh : IsIso (T.map (b.unit.app (G.obj N))) := IsIso.of_isIso_fac_right hα.symm
  exact (NatTrans.isIso_app_iff_of_iso (Functor.whiskerRight b.unit T) i).mp hh
end Transfer

section
variable {W X Y Z : Scheme.{u}} {c : continuousChange.{u}}
    (s : Derived.System AddCommGrpCat.{u} c)
    {p : W ⟶ X} {q : W ⟶ Y} {a : X ⟶ Z} {g : Y ⟶ Z}
    (w : p ≫ a = q ≫ g)
    (hp : IsIso (comparison (Slice.sectionsIso AddCommGrpCat.{u} c p)))
    (hg : IsIso (comparison (Slice.sectionsIso AddCommGrpCat.{u} c g)))

lemma compares_push_of_bc
    [PreservesFiniteLimits (direct AddCommGrpCat.{u} c a)]
    [PreservesFiniteColimits (direct AddCommGrpCat.{u} c a)]
    (N : AbSheaf X) (hbc : IsIso ((s.bc w).app (Low.one N)))
    (h : compares s p hp N) :
    compares s g hg ((direct AddCommGrpCat.{u} c a).obj N) := by
  have := s.add p
  have := s.add g
  have := s.inj a
  have hΓ := (EtaDerived.compIso (Slice.sectionsIso AddCommGrpCat.{u} c a)).1
  let e := asIso (comparison (Slice.sectionsIso AddCommGrpCat.{u} c a))
  let i := Low.onSingle (direct AddCommGrpCat.{u} c a) (EtaDerived.exactUnit _) N
  rw [compares_iff] at h ⊢
  exact transferUnit (s.derivedAdj p) (s.derivedAdj g)
    ((s.comp p a _ rfl).hom ≫ (s.comp q g _ w).inv) e (Low.one N) i hbc h
end
section Mate
variable {B C D E : Type*} [Category* B] [Category* C] [Category* D] [Category* E]
    [Abelian B] [Abelian C] [Abelian D] [Abelian E]
    [EnoughInjectives B] [EnoughInjectives C] [EnoughInjectives D] [EnoughInjectives E]
    {L : B ⥤ C} {M : D ⥤ E} {R : C ⥤ B} {S : E ⥤ D}
    {G : B ⥤ D} {J : C ⥤ E}
    [L.Additive] [M.Additive] [R.Additive] [S.Additive] [G.Additive] [J.Additive]

lemma mateIsoOnSingle
    (a : L ⊣ R) (b : M ⊣ S) (a' : derive L ⊣ derive R) (b' : derive M ⊣ derive S)
    (ha : compatible a a') (hb : compatible b b')
    (α : R ⋙ G ⟶ J ⋙ S) (α' : derive R ⋙ derive G ⟶ derive J ⋙ derive S)
    (hs : ∀ K : CochainComplex.Plus C,
      G.rightDerivedFunctorPlusUnit.app (R.mapCochainComplexPlus.obj K) ≫
      (derive G).map (R.rightDerivedFunctorPlusUnit.app K) ≫ α'.app (Q.obj K) =
      Q.map (α.mapCochainComplexPlus.app K) ≫
        S.rightDerivedFunctorPlusUnit.app (J.mapCochainComplexPlus.obj K) ≫
        (derive S).map (J.rightDerivedFunctorPlusUnit.app K))
    [IsIso G.rightDerivedFunctorPlusUnit] [IsIso J.rightDerivedFunctorPlusUnit]
    (hi : IsIso ((mateEquiv a b).symm α)) (K : CochainComplex.Plus B) :
    IsIso (((mateEquiv a' b').symm α').app (Q.obj K)) := by
  have := ha.1
  have := hb.1
  have eq := EtaSlice.derivedMate_unit a b a' b' ha hb α α' hs K
  have hi' : IsIso (((mateEquiv a b).symm α).mapCochainComplexPlus.app K) := by
    let e := asIso ((mateEquiv a b).symm α)
    refine ⟨⟨e.inv.mapCochainComplexPlus.app K, ?_, ?_⟩⟩
    · change e.hom.mapCochainComplexPlus.app K ≫ _ = _
      rw [← NatTrans.comp_app, ← NatTrans.mapCochainComplexPlus_comp, e.hom_inv_id,
        NatTrans.mapCochainComplexPlus_id, NatTrans.id_app]
    · change _ ≫ e.hom.mapCochainComplexPlus.app K = _
      rw [← NatTrans.comp_app, ← NatTrans.mapCochainComplexPlus_comp, e.inv_hom_id,
        NatTrans.mapCochainComplexPlus_id, NatTrans.id_app]
  exact IsIso.of_isIso_fac_left eq
end Mate

section Push
variable {W X Y Z : Scheme.{u}} {c : continuousChange.{u}}
    (s : Derived.System AddCommGrpCat.{u} c)
    {p : W ⟶ X} {q : W ⟶ Y} {a : X ⟶ Z} {g : Y ⟶ Z}
    (w : p ≫ a = q ≫ g)
    (hp : IsIso (comparison (Slice.sectionsIso AddCommGrpCat.{u} c p)))
    (hg : IsIso (comparison (Slice.sectionsIso AddCommGrpCat.{u} c g)))

/-- Exact vertical pushforwards let us test derived base change on the ordinary mate. -/
lemma bcOfExact
    [PreservesFiniteLimits (direct AddCommGrpCat.{u} c a)]
    [PreservesFiniteColimits (direct AddCommGrpCat.{u} c a)]
    [PreservesFiniteLimits (direct AddCommGrpCat.{u} c q)]
    [PreservesFiniteColimits (direct AddCommGrpCat.{u} c q)]
    (hb : IsIso (Etale.baseChange (c := c) s.adj w)) (N : AbSheaf X) :
    IsIso ((s.bc w).app (Low.one N)) := by
  have := s.add p
  have := s.add g
  have := s.compIso p a _ rfl
  have := EtaDerived.exactUnit (direct AddCommGrpCat.{u} c a)
  have := EtaDerived.exactUnit (direct AddCommGrpCat.{u} c q)
  exact mateIsoOnSingle (s.adj p) (s.adj g) (s.derivedAdj p) (s.derivedAdj g)
    (s.law p) (s.law g)
    ((directComp AddCommGrpCat.{u} c p a _ rfl).hom ≫ (directComp AddCommGrpCat.{u} c q g _ w).inv)
    ((s.comp p a _ rfl).hom ≫ (s.comp q g _ w).inv)
    (EtaSlice.squareLaw (directComp AddCommGrpCat.{u} c p a _ rfl)
      (directComp AddCommGrpCat.{u} c q g _ w)) hb (Low.stalkComplex N)

lemma compares_push (finite : Specs.GeoVolumeTwo.ETA03.groups.{u})
    [IsFinite a] (h : IsPullback p q a g)
    (N : AbSheaf X) (hn : compares s p hp N) :
    compares s g hg ((direct AddCommGrpCat.{u} c a).obj N) := by
  have : IsFinite q := MorphismProperty.of_isPullback h (inferInstanceAs (IsFinite a))
  obtain ⟨ha,h'a,_,hb⟩ := finite c a
  obtain ⟨hq,h'q,_⟩ := finite c q
  exact compares_push_of_bc s h.w hp hg N (bcOfExact s h.w (hb s.adj h) N) hn
end Push

section Point
open Opposite
variable {K : Type u} [Field K] [IsSepClosed K] {Y : Scheme.{u}}
  (x : Spec (.of K) ⟶ Y) [IsIso x]

def markPoint : (Scheme.pointSmallEtale x).fiber.obj (Slice.identityObject Y) :=
  Over.homMk x (Category.comp_id x)

def initialPoint : IsInitial ((Scheme.pointSmallEtale x).fiber.elementsMk
    (Slice.identityObject Y) (markPoint x)) := by
  let P := Scheme.pointSmallEtale x
  let I := P.fiber.elementsMk (Slice.identityObject Y) (markPoint x)
  let lift (D : P.fiber.Elements) : I ⟶ D :=
    Functor.Elements.homMk
      (MorphismProperty.Over.homMk (inv x ≫ D.val.left) (by
        erw [Category.assoc, Over.w D.val]
        exact IsIso.inv_hom_id x))
      (Over.OverMorphism.ext (by
        change x ≫ inv x ≫ D.val.left = D.val.left
        rw [IsIso.hom_inv_id_assoc]))
  let (D : P.fiber.Elements) : Unique (I ⟶ D) :=
    { default := lift D
      uniq := fun f => by
        apply Functor.Elements.hom_ext
        apply (Scheme.Etale.forget Y).map_injective
        apply Over.OverMorphism.ext
        have h := congrArg Over.Hom.left f.map_val
        change x ≫ f.hom.left = D.val.left at h
        exact (IsIso.eq_inv_comp x).mpr h }
  exact IsInitial.ofUnique I

lemma fiberAtPoint (F : Y.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}) :
    IsIso ((Scheme.pointSmallEtale x).toPresheafFiber _ (markPoint x) F) :=
  isIso_ι_of_isTerminal (IsInitial.op _ (initialPoint x)) _

include x in
lemma pointReflect {F G : AbSheaf Y} (a : F ⟶ G)
    (ha : IsIso ((sections AddCommGrpCat.{u} Y).map a)) : IsIso a := by
  have h : (⋃ _ : Unit, Set.range x) = Set.univ := by
    rw [Set.iUnion_const, Set.range_eq_univ.mpr (show Function.Surjective x from x.surjective)]
  apply (EtaStalk.isoAbFamily Y (fun _ : Unit => K) (fun _ => x) h a).mpr
  intro _
  have := fiberAtPoint x F.obj
  have := fiberAtPoint x G.obj
  have e := (Scheme.pointSmallEtale x).toPresheafFiber_naturality a.hom _ (markPoint x)
  change IsIso (a.hom.app (op (Slice.identityObject Y))) at ha
  exact IsIso.of_isIso_fac_left e

include x in
lemma pointEvaluation (F : Y.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}) :
    IsIso ((toSheafify Y.smallEtaleTopology F).app (op (Slice.identityObject Y))) := by
  let a := toSheafify Y.smallEtaleTopology F
  let P := Scheme.pointSmallEtale x
  have := fiberAtPoint x F
  have := fiberAtPoint x (sheafify Y.smallEtaleTopology F)
  have : IsIso (P.presheafFiber.map a) :=
    P.W_isInvertedBy_presheafFiber _ (Y.smallEtaleTopology.W_toSheafify F)
  exact IsIso.of_isIso_fac_right (P.toPresheafFiber_naturality a _ (markPoint x)).symm

include x in
lemma pointSections : (sections AddCommGrpCat.{u} Y).IsEquivalence := by
  let a : constantAb Y ⊣ sections AddCommGrpCat.{u} Y :=
    constantSheafAdj Y.smallEtaleTopology AddCommGrpCat.{u}
      (MorphismProperty.Over.mkIdTerminal (@AlgebraicGeometry.Etale.{u}) Y)
  have hu (A : AddCommGrpCat.{u}) : IsIso (a.unit.app A) := by
    change IsIso (𝟙 A ≫ (toSheafify Y.smallEtaleTopology
      ((Functor.const Y.Etaleᵒᵖ).obj A)).app (op (Slice.identityObject Y)))
    rw [Category.id_comp]
    exact pointEvaluation x _
  have ht (F : AbSheaf Y) : IsIso (a.counit.app F) :=
    pointReflect x _ (IsIso.of_isIso_fac_left (a.right_triangle_components F))
  exact a.toEquivalence.isEquivalence_inverse
end Point

section
variable {X Y : Scheme.{u}} {c : continuousChange.{u}}
  (s : Derived.System AddCommGrpCat.{u} c) (f : X ⟶ Y)
  (hf : IsIso (comparison (Slice.sectionsIso AddCommGrpCat.{u} c f)))

lemma compares_of_sections_equiv [(sections AddCommGrpCat.{u} X).IsEquivalence]
    [(sections AddCommGrpCat.{u} Y).IsEquivalence] (L : AbSheaf Y) : compares s f hf L := by
  have := s.add f
  have := Functor.isEquivalence_of_iso (Slice.sectionsIso AddCommGrpCat.{u} c f).symm
  have := Functor.isEquivalence_of_comp_right (direct AddCommGrpCat.{u} c f)
    (sections AddCommGrpCat.{u} Y)
  have := EtaDerived.exactUnit (direct AddCommGrpCat.{u} c f)
  have := (s.law f).1
  let a := (s.adj f).unit
  let K := Low.stalkComplex L
  have ha : IsIso (a.mapCochainComplexPlus.app K) := by
    have : IsIso a := inferInstanceAs (IsIso (s.adj f).unit)
    refine ⟨⟨(inv a).mapCochainComplexPlus.app K, ?_, ?_⟩⟩ <;>
      rw [← NatTrans.comp_app, ← NatTrans.mapCochainComplexPlus_comp] <;>
      simp only [IsIso.hom_inv_id, IsIso.inv_hom_id, NatTrans.mapCochainComplexPlus_id,
        NatTrans.id_app]
  rw [compares_iff]
  have hi : IsIso ((s.derivedAdj f).unit.app (Low.one L)) := by
    change IsIso ((s.derivedAdj f).unit.app (Q.obj K))
    rw [← EtaSlice.unitLaw (s.adj f) (s.derivedAdj f) (s.law f)]
    infer_instance
  infer_instance

lemma compares_point {k K : Type u} [Field k] [Field K] [IsSepClosed k] [IsSepClosed K]
    (x : Spec (.of K) ⟶ X) [IsIso x] (y : Spec (.of k) ⟶ Y) [IsIso y]
    (L : AbSheaf Y) : compares s f hf L := by
  have := pointSections x
  have := pointSections y
  exact compares_of_sections_equiv s f hf L
end
section Filtration

variable {X Y U : Scheme.{u}} {c : continuousChange.{u}}
    (s : Derived.System AddCommGrpCat.{u} c) (f : X ⟶ Y)
    (hf : IsIso (comparison (Slice.sectionsIso AddCommGrpCat.{u} c f)))

lemma compares_of_iso {M N : AbSheaf Y} (i : M ≅ N) (h : compares s f hf N) :
    compares s f hf M :=
  fun n => comparisonOfRetract s f hf i.retract n (h n)

lemma compares_zero {N : AbSheaf Y} (hN : IsZero N) : compares s f hf N := by
  have := s.add f
  exact fun n => ((H AddCommGrpCat.{u} Y n).map_isZero hN).isIso
    ((H AddCommGrpCat.{u} X n).map_isZero ((inverseImage AddCommGrpCat.{u} f).map_isZero hN)) _

abbrev primeSheaf (U : Scheme.{u}) (l : ℕ) :=
  (constantAb U).obj (AddCommGrpCat.of (cyclicCoefficients U l))

/-- A finite filtration by prime-field constant sheaves, built from the bottom. -/
inductive FilteredByPrime (l : ℕ) : AbSheaf U → Prop
  | zero {M} (h : IsZero M) : FilteredByPrime l M
  | extend (S : ShortComplex (AbSheaf U)) (hs : S.ShortExact)
      (prev : FilteredByPrime l S.X₁) (factor : S.X₃ ≅ primeSheaf U l) :
      FilteredByPrime l S.X₂

lemma compares_filtration (F : AbSheaf U ⥤ AbSheaf Y)
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] {l : ℕ}
    (h : compares s f hf (F.obj (primeSheaf U l))) {L : AbSheaf U} (hL : FilteredByPrime l L) :
    compares s f hf (F.obj L) := by
  induction hL with
  | zero h₀ => exact compares_zero s f hf (F.map_isZero h₀)
  | extend S hs _ e ih =>
    exact (compares_shortExact s f hf (hs.map_of_exact F)).2.1 ih
      (compares_of_iso s f hf (F.mapIso e) h)

lemma compares_shriek_filtration (j : U ⟶ Y) [IsOpenImmersion j] {l : ℕ}
    (h : compares s f hf ((shriek AddCommGrpCat.{u} j).obj (primeSheaf U l)))
    {L : AbSheaf U} (hL : FilteredByPrime l L) :
    compares s f hf ((shriek AddCommGrpCat.{u} j).obj L) := by
  obtain ⟨h₁,h₂,_⟩ := EtaImages.groups.2 j
  exact compares_filtration s f hf (shriek AddCommGrpCat.{u} j) h hL

end Filtration
section Boundary
variable {X Y S T : Scheme.{u}} {c : continuousChange.{u}}
  (s : Derived.System AddCommGrpCat.{u} c)
  (π : X ⟶ S) (t : T ⟶ S)
  (hf : IsIso (comparison (Slice.sectionsIso AddCommGrpCat.{u} c (pullback.fst π t))))

lemma compares_finite_over (finite : Specs.GeoVolumeTwo.ETA03.groups.{u})
    (a : Y ⟶ X) [IsFinite a] (M : AbSheaf Y)
    (h : ∀ h', compares s (pullback.fst (a ≫ π) t) h' M) :
    compares s (pullback.fst π t) hf ((direct AddCommGrpCat.{u} c a).obj M) := by
  have sq := IsPullback.of_bot' (IsPullback.of_hasPullback (a ≫ π) t)
    (IsPullback.of_hasPullback π t)
  have hx := EtaSlice.globalComp AddCommGrpCat.{u} c s (pullback.fst (a ≫ π) t)
  exact compares_push s hx hf finite sq M (h hx)

lemma compares_point_push (finite : Specs.GeoVolumeTwo.ETA03.groups.{u})
    {k K : Type u} [Field k] [Field K] [IsSepClosed k] [IsSepClosed K]
    (x : Spec (.of k) ⟶ X) [IsFinite x] [IsIso (x ≫ π)]
    (y : Spec (.of K) ⟶ T) [IsIso y] (M : AbSheaf (Spec (.of k))) :
    compares s (pullback.fst π t) hf ((direct AddCommGrpCat.{u} c x).obj M) := by
  apply compares_finite_over s π t hf finite
  intro h'
  exact compares_point s _ h' (y ≫ inv (pullback.snd (x ≫ π) t)) (𝟙 _) M

end Boundary
end
end GeoVolumeTwo.EtaCurveLocalSystem

namespace GeoVolumeTwo.EtaCurveLocalSystem
open CategoryTheory Limits AlgebraicGeometry GeoVolumeTwo.Etale
open GeoVolumeTwo.Etale.Derived DerivedCategory.Plus Pretriangulated
universe u v w
noncomputable section
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 650000
section Full
variable {U X : Scheme.{u}} {c : continuousChange.{u}}
    (s : Derived.System AddCommGrpCat.{u} c) (j : U ⟶ X)

lemma selfSquare [Mono j] : IsPullback (𝟙 U) (𝟙 U) j j :=
  IsPullback.of_horiz_isIso_mono ⟨rfl⟩

def directFull [Mono j] (h : IsIso (Etale.baseChange (c := c) s.adj (selfSquare j).w)) :
    (direct AddCommGrpCat.{u} c j).FullyFaithful :=
  (s.adj j).fullyFaithfulROfCompIsoId
    (asIso (Etale.baseChange (c := c) s.adj (selfSquare j).w) ≪≫
      Functor.isoWhiskerRight (EtaImages.inverseId AddCommGrpCat.{u} (c := c) s.adj U).symm _ ≪≫
      Functor.leftUnitor _ ≪≫ EtaImages.directId AddCommGrpCat.{u} c U)

include s in
def shriekFull [IsOpenImmersion j] :
    (shriek AddCommGrpCat.{u} j).FullyFaithful :=
  (Adjunction.Triple.mk (EtaImages.shriekAdj AddCommGrpCat.{u} j) (s.adj j)).fullyFaithfulEquiv.symm
    (directFull s j (EtaSlice.ordinary (selfSquare j) AddCommGrpCat.{u} c s))

include s in
lemma restrictCounit [IsOpenImmersion j] (L : AbSheaf X) :
    IsIso ((inverseImage AddCommGrpCat.{u} j).map
      ((EtaImages.shriekAdj AddCommGrpCat.{u} j).counit.app L)) := by
  have := (shriekFull s j).full
  have := (shriekFull s j).faithful
  exact IsIso.of_isIso_fac_left
    ((EtaImages.shriekAdj AddCommGrpCat.{u} j).right_triangle_components L)

lemma restrictUnit (finite : Specs.GeoVolumeTwo.ETA03.groups.{u}) [IsFinite j] [Mono j]
    (L : AbSheaf X) :
    IsIso ((inverseImage AddCommGrpCat.{u} j).map ((s.adj j).unit.app L)) := by
  let d := directFull s j ((finite c j).2.2.2 s.adj (selfSquare j))
  have := d.full
  have := d.faithful
  have : IsIso (𝟙 ((inverseImage AddCommGrpCat.{u} j).obj L)) := IsIso.id _
  exact IsIso.of_isIso_fac_right ((s.adj j).left_triangle_components L)
end Full

section Support
variable {U X : Scheme.{u}} {c : continuousChange.{u}}
    (s : Derived.System AddCommGrpCat.{u} c)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω]

lemma zeroOfStalks (F : AbSheaf X)
    (h : ∀ (K : Type u) [Field K] [IsSepClosed K] (p : Point X K),
      IsZero ((stalkAb p).obj F)) : IsZero F := by
  let d := (Scheme.isConservativeFamilyOfPoints_pointSmallEtale' X).jointlyReflectIsomorphisms
    AddCommGrpCat.{u}
  apply d.isZero_iff.mpr
  rintro ⟨_,⟨i⟩⟩
  exact h _ _

lemma epiOfStalks {F G : AbSheaf X} (a : F ⟶ G)
    (h : ∀ (K : Type u) [Field K] [IsSepClosed K] (p : Point X K),
      Epi ((stalkAb p).map a)) : Epi a := by
  let d := (Scheme.isConservativeFamilyOfPoints_pointSmallEtale' X).jointlyReflectIsomorphisms
    AddCommGrpCat.{u}
  apply (d.jointlyReflectEpimorphisms.epi_iff a).mpr
  rintro ⟨_,⟨i⟩⟩
  exact h _ _

lemma monoOfStalks {F G : AbSheaf X} (a : F ⟶ G)
    (h : ∀ (K : Type u) [Field K] [IsSepClosed K] (p : Point X K),
      Mono ((stalkAb p).map a)) : Mono a := by
  let d := (Scheme.isConservativeFamilyOfPoints_pointSmallEtale' X).jointlyReflectIsomorphisms
    AddCommGrpCat.{u}
  apply (d.jointlyReflectMonomorphisms.mono_iff a).mpr
  rintro ⟨_,⟨i⟩⟩
  exact h _ _

lemma isoAtLift {F G : AbSheaf X} (a : F ⟶ G) (j : U ⟶ X)
    (h : IsIso ((inverseImage AddCommGrpCat.{u} j).map a))
    (p : Point X Ω) (t : Point U Ω) (ht : t ≫ j = p) : IsIso ((stalkAb p).map a) := by
  subst p
  obtain ⟨e⟩ := EtaImages.groups.1.2.1 j |>.2.2 Ω t
  apply (NatIso.isIso_map_iff e a).mp
  exact (stalkAb t).map_isIso _

lemma zeroAtLift (F : AbSheaf X) (j : U ⟶ X)
    (h : IsZero ((inverseImage AddCommGrpCat.{u} j).obj F))
    (p : Point X Ω) (t : Point U Ω) (ht : t ≫ j = p) : IsZero ((stalkAb p).obj F) := by
  subst p
  obtain ⟨e⟩ := EtaImages.groups.1.2.1 j |>.2.2 Ω t
  exact ((stalkAb t).map_isZero h).of_iso (e.symm.app F)

include s in
lemma directAway (finite : Specs.GeoVolumeTwo.ETA03.groups.{u}) (i : U ⟶ X) [IsFinite i]
    (M : AbSheaf U) (p : Point X Ω) (h : p default ∉ Set.range i) :
    IsZero ((stalkAb p).obj ((direct AddCommGrpCat.{u} c i).obj M)) := by
  let q := pullback.snd i p
  let r := pullback.fst i p
  have emp (y : ↥(pullback i p)) : False := by
    apply h
    refine ⟨r y, ?_⟩
    rw [← Scheme.Hom.comp_apply, show r ≫ i = q ≫ p from pullback.condition,
      Scheme.Hom.comp_apply, Subsingleton.elim (q y) default]
  have hz : IsZero ((inverseImage AddCommGrpCat.{u} r).obj M) := by
    apply zeroOfStalks
    intro K _ _ t
    exact (emp (t default)).elim
  have hb := (finite c i).2.2.2 s.adj (IsPullback.of_hasPullback i p)
  let e := asIso (Etale.baseChange (c := c) s.adj (IsPullback.of_hasPullback i p).w)
  exact zeroAtLift _ p (((direct AddCommGrpCat.{u} c q).map_isZero hz).of_iso
    (e.app M)) p (𝟙 _) (Category.id_comp _)
end Support

section BoundarySupport
variable {X : Scheme.{u}} {c : continuousChange.{u}}
    (s : Derived.System AddCommGrpCat.{u} c)
    (finite : Specs.GeoVolumeTwo.ETA03.groups.{u})

def SupportedOn (L : AbSheaf X) (D : Set X) : Prop :=
  ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (p : Point X Ω),
    p default ∉ D → IsZero ((stalkAb p).obj L)

include finite in
lemma unitAtClosed (x : X) (hx : IsClosed ({x} : Set X)) (L : AbSheaf X)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (p : Point X Ω) (h : p default = x) :
    IsIso ((stalkAb p).map ((s.adj (X.fromSpecResidueField x)).unit.app L)) := by
  have : IsClosedImmersion (X.fromSpecResidueField x) :=
    isClosed_singleton_iff_isClosedImmersion.mp hx
  obtain ⟨⟨y,a⟩,rfl⟩ := (Scheme.SpecToEquivOfField Ω X).symm.surjective p
  have e : y = x := by simpa [Scheme.SpecToEquivOfField] using h
  subst y
  exact isoAtLift _ _ (restrictUnit s (X.fromSpecResidueField x) finite L) _ (Spec.map a) rfl

include finite in
lemma removePoint (x : X) (hx : IsClosed ({x} : Set X)) (L : AbSheaf X)
    (D : Set X) (hL : SupportedOn L (insert x D)) :
    let a := (s.adj (X.fromSpecResidueField x)).unit.app L
    (ShortComplex.kernelSequence a).ShortExact ∧ SupportedOn (kernel a) D := by
  intro a
  have : IsClosedImmersion (X.fromSpecResidueField x) :=
    isClosed_singleton_iff_isClosedImmersion.mp hx
  have : Epi a := by
    apply epiOfStalks
    intro Ω _ _ p
    by_cases h : p default = x
    · have : IsIso ((stalkAb p).map a) := unitAtClosed s finite x hx L p h
      infer_instance
    · have hz := directAway s finite (X.fromSpecResidueField x)
        ((inverseImage AddCommGrpCat.{u} (X.fromSpecResidueField x)).obj L) p
        (by rintro ⟨y,hy⟩; exact h (hy.symm.trans (X.fromSpecResidueField_apply x y)))
      exact epi_of_target_iso_zero _ hz.isoZero
  refine ⟨{ exact := ShortComplex.kernelSequence_exact a, epi_g := this }, ?_⟩
  intro Ω _ _ p hp
  by_cases h : p default = x
  · have : IsIso ((stalkAb p).map a) := unitAtClosed s finite x hx L p h
    exact (isZero_kernel_of_mono ((stalkAb p).map a)).of_iso (PreservesKernel.iso (stalkAb p) a)
  · exact IsZero.of_mono ((stalkAb p).map (kernel.ι a))
      (hL Ω p (by simp [h,hp]))

variable {k K : Type u} [Field k] [IsAlgClosed k] [Field K] [IsAlgClosed K] [Algebra k K]
    (π : X ⟶ Spec (.of k)) [LocallyOfFiniteType π]
    (hf : IsIso (comparison (Slice.sectionsIso AddCommGrpCat.{u} c
      (pullback.fst π (QC.specMap (k := k) K)))))

include finite in
lemma compares_finite_support (D : Set X) (hd : D.Finite)
    (hc : ∀ x ∈ D, IsClosed ({x} : Set X)) (L : AbSheaf X) (h : SupportedOn L D) :
    compares s (pullback.fst π (QC.specMap (k := k) K)) hf L := by
  induction D, hd using Set.Finite.induction_on generalizing L with
  | empty =>
    exact compares_zero s _ hf (zeroOfStalks L (fun Ω _ _ p => h Ω p (Set.notMem_empty _)))
  | @insert x D _ _ ih =>
    have hx := hc x (Set.mem_insert x D)
    obtain ⟨hs,hk⟩ := removePoint s finite x hx L D h
    have hk' := ih (fun y hy => hc y (Set.mem_insert_of_mem x hy)) _ hk
    have : IsClosedImmersion (X.fromSpecResidueField x) :=
      isClosed_singleton_iff_isClosedImmersion.mp hx
    have : IsAlgClosed (X.residueField x) :=
      IsAlgClosed.of_ringEquiv k _ (residueFieldIsoBase π x hx).symm.commRingCatIsoToRingEquiv
    have : IsIso (X.fromSpecResidueField x ≫ π) := by
      rw [← SpecMap_residueFieldIsoBase_inv π x hx]
      infer_instance
    exact (compares_shortExact s _ hf hs).2.1 hk'
      (compares_point_push (k := X.residueField x) s π _ hf finite (X.fromSpecResidueField x)
        (𝟙 (Spec (.of K))) ((inverseImage AddCommGrpCat.{u} (X.fromSpecResidueField x)).obj L))
end BoundarySupport

section Open
variable {U X : Scheme.{u}} {c : continuousChange.{u}}
    (s : Derived.System AddCommGrpCat.{u} c)
    (j : U ⟶ X) [IsOpenImmersion j]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω]

lemma shriekAway (L : AbSheaf U) (p : Point X Ω) (h : p default ∉ Set.range j) :
    IsZero ((stalkAb p).obj ((shriek AddCommGrpCat.{u} j).obj L)) := by
  obtain ⟨e⟩ := (EtaImages.groups.1.2.2 j).2.2 Ω p
  have no (t : Lifts j p) : False := h ⟨t.val default, by
    rw [← Scheme.Hom.comp_apply, t.property]⟩
  let D := fun t : Lifts j p => stalkAb t.val
  have hz : IsZero (∐ D) := by
    rw [IsZero.iff_id_eq_zero]
    apply Sigma.hom_ext
    intro t
    exact (no t).elim
  exact (IsZero.of_iso ((evaluation _ AddCommGrpCat.{u}).obj L |>.map_isZero hz) (e.app L))

include s in
lemma counitAtOpen (F : AbSheaf X) (p : Point X Ω) (h : p default ∈ Set.range j) :
    IsIso ((stalkAb p).map ((EtaImages.shriekAdj AddCommGrpCat.{u} j).counit.app F)) := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨t,ht,_⟩ := Scheme.exists_fac_of_etale_of_isSepClosed j p u hu
  exact isoAtLift _ j (restrictCounit s j F) p t ht

include s in
lemma shriekSequence (F : AbSheaf X) :
    let a := (EtaImages.shriekAdj AddCommGrpCat.{u} j).counit.app F
    (ShortComplex.cokernelSequence a).ShortExact ∧
      SupportedOn (cokernel a) (Set.range j)ᶜ := by
  intro a
  have : Mono a := by
    apply monoOfStalks
    intro K _ _ p
    by_cases h : p default ∈ Set.range j
    · have : IsIso ((stalkAb p).map a) := counitAtOpen s j F p h
      infer_instance
    · exact mono_of_source_iso_zero _
        (shriekAway j ((inverseImage AddCommGrpCat.{u} j).obj F) p h).isoZero
  refine ⟨{ exact := ShortComplex.cokernelSequence_exact a, mono_f := this }, ?_⟩
  intro K _ _ p h
  have : IsIso ((stalkAb p).map a) := counitAtOpen s j F p (not_not.mp h)
  exact (isZero_cokernel_of_epi ((stalkAb p).map a)).of_iso
    (PreservesCokernel.iso (stalkAb p) a)

end Open

section Glue
variable {V C U X : Scheme.{u}} {c : continuousChange.{u}}
    (s : Derived.System AddCommGrpCat.{u} c)
    (finite : Specs.GeoVolumeTwo.ETA03.groups.{u})
    {j : U ⟶ X} [IsOpenImmersion j] {i : V ⟶ C} [IsOpenImmersion i]
    {a : C ⟶ X} [IsFinite a] {r : V ⟶ U}

include s in
lemma shriekCounitIso (M : AbSheaf X) (h : SupportedOn M (Set.range j)) :
    IsIso ((EtaImages.shriekAdj AddCommGrpCat.{u} j).counit.app M) := by
  apply (EtaStalk.isoAb X _).mpr
  intro Ω _ _ p
  by_cases hp : p default ∈ Set.range j
  · exact counitAtOpen s j M p hp
  · exact (shriekAway j ((inverseImage AddCommGrpCat.{u} j).obj M) p hp).isIso (h Ω p hp) _

omit [IsOpenImmersion j] in
include s finite in
lemma pushSupport (w : i ≫ a = r ≫ j) (L : AbSheaf V) :
    SupportedOn ((direct AddCommGrpCat.{u} c a).obj ((shriek AddCommGrpCat.{u} i).obj L))
      (Set.range j) := by
  intro Ω _ _ p hp
  let b := pullback.fst a p
  let d := pullback.snd a p
  let M := (shriek AddCommGrpCat.{u} i).obj L
  have h : IsZero ((inverseImage AddCommGrpCat.{u} b).obj M) := by
    apply zeroOfStalks
    intro K _ _ t
    obtain ⟨e⟩ := (EtaImages.groups.1.2.1 b).2.2 K t
    have hn : (t ≫ b) default ∉ Set.range i := by
      rintro ⟨y,hy⟩
      apply hp
      refine ⟨r y, ?_⟩
      rw [← Scheme.Hom.comp_apply, ← w, Scheme.Hom.comp_apply, hy,
        Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply b a,
        show b ≫ a = d ≫ p from pullback.condition, Scheme.Hom.comp_apply,
        Subsingleton.elim (d (t default)) default]
    exact (shriekAway i L (t ≫ b) hn).of_iso (e.app M)
  have := (finite c a).2.2.2 s.adj (IsPullback.of_hasPullback a p)
  let e := asIso (Etale.baseChange (c := c) s.adj (IsPullback.of_hasPullback a p).w)
  exact zeroAtLift _ p (((direct AddCommGrpCat.{u} c d).map_isZero h).of_iso (e.app M)) p
    (𝟙 _) (Category.id_comp _)

/-- Finite direct image and extension by zero for a cartesian square of opens. -/
def shriekPushIso (h : IsPullback i r a j) (L : AbSheaf V) :
    (shriek AddCommGrpCat.{u} j).obj ((direct AddCommGrpCat.{u} c r).obj L) ≅
    (direct AddCommGrpCat.{u} c a).obj ((shriek AddCommGrpCat.{u} i).obj L) := by
  let N := (shriek AddCommGrpCat.{u} i).obj L
  let M := (direct AddCommGrpCat.{u} c a).obj N
  have := (shriekFull s i).full
  have := (shriekFull s i).faithful
  let u := asIso ((EtaImages.shriekAdj AddCommGrpCat.{u} i).unit.app L)
  have := EtaSlice.ordinary h AddCommGrpCat.{u} c s
  let e := asIso (Etale.baseChange (c := c) s.adj h.w)
  have := shriekCounitIso s M (pushSupport s finite h.w L)
  exact (shriek AddCommGrpCat.{u} j).mapIso
    ((direct AddCommGrpCat.{u} c r).mapIso u ≪≫ (e.app N).symm) ≪≫
    asIso ((EtaImages.shriekAdj AddCommGrpCat.{u} j).counit.app M)
end Glue

section Reduction
variable {X U C V : Scheme.{u}} {c : continuousChange.{u}}
    (s : Derived.System AddCommGrpCat.{u} c)
    (finite : Specs.GeoVolumeTwo.ETA03.groups.{u})
    (constantResult : Specs.GeoVolumeTwo.EtaCurveConstant.restriction.{u})
    {k K : Type u} [Field k] [IsAlgClosed k] [Field K] [IsAlgClosed K] [Algebra k K]

include finite in
lemma compares_open (π : C ⟶ Spec (.of k)) [LocallyOfFiniteType π]
    (i : V ⟶ C) [IsOpenImmersion i] (hd : Set.Finite (Set.range i)ᶜ)
    (hc : ∀ x ∈ (Set.range i)ᶜ, IsClosed ({x} : Set C))
    (hf : IsIso (comparison (Slice.sectionsIso AddCommGrpCat.{u} c
      (pullback.fst π (QC.specMap (k := k) K)))))
    (F : AbSheaf C) (h : compares s (pullback.fst π (QC.specMap (k := k) K)) hf F) :
    compares s (pullback.fst π (QC.specMap (k := k) K)) hf
      ((shriek AddCommGrpCat.{u} i).obj ((inverseImage AddCommGrpCat.{u} i).obj F)) := by
  obtain ⟨he,hs⟩ := shriekSequence s i F
  exact (compares_shortExact s _ hf he).1 h
    (compares_finite_support s finite π hf _ hd hc _ hs)

include finite constantResult in
lemma compares_unipotent (π : C ⟶ Spec (.of k)) [ConnectedSpace C]
    (hπ : IsSmoothProjectiveCurve π) (i : V ⟶ C) [IsOpenImmersion i]
    (hd : Set.Finite (Set.range i)ᶜ) (hc : ∀ x ∈ (Set.range i)ᶜ, IsClosed ({x} : Set C))
    {l : ℕ} (hl : l.Prime) {M : AbSheaf V} (hM : FilteredByPrime l M)
    (hf : IsIso (comparison (Slice.sectionsIso AddCommGrpCat.{u} c
      (pullback.fst π (QC.specMap (k := k) K))))) :
    compares s (pullback.fst π (QC.specMap (k := k) K)) hf ((shriek AddCommGrpCat.{u} i).obj M) := by
  have := hπ.1.1.1
  refine compares_shriek_filtration s _ hf i ?_ hM
  let e := (EtaPrimeLineQuotient.pullConst i).app (AddCommGrpCat.of (cyclicCoefficients C l))
  exact compares_of_iso s _ hf ((shriek AddCommGrpCat.{u} i).mapIso e.symm)
    (compares_open s finite π i hd hc hf (primeSheaf C l)
      (fun n => constantResult π hπ K l hl n s hf))

include finite constantResult in
/-- Reduction to geometric and monodromy data. The trace need only be specified
on the original open, since restriction on cohomology is natural in coefficients. -/
lemma compares_of_cover (π : X ⟶ Spec (.of k)) (j : U ⟶ X) [IsOpenImmersion j]
    {l d : ℕ} (hl : l.Prime) (hd : ¬ l ∣ d) (L : AbSheaf U) (hL : l • 𝟙 L = 0)
    (r : V ⟶ U) (i : V ⟶ C) [IsOpenImmersion i] (a : C ⟶ X) [IsFinite a]
    (h : IsPullback i r a j) [ConnectedSpace C] (ha : IsSmoothProjectiveCurve (a ≫ π))
    (hb : Set.Finite (Set.range i)ᶜ) (hc : ∀ x ∈ (Set.range i)ᶜ, IsClosed ({x} : Set C))
    (hM : FilteredByPrime l ((inverseImage AddCommGrpCat.{u} r).obj L))
    (tr : (direct AddCommGrpCat.{u} c r).obj ((inverseImage AddCommGrpCat.{u} r).obj L) ⟶ L)
    (ht : (s.adj r).unit.app L ≫ tr = d • 𝟙 L)
    (hf : IsIso (comparison (Slice.sectionsIso AddCommGrpCat.{u} c
      (pullback.fst π (QC.specMap (k := k) K))))) :
    compares s (pullback.fst π (QC.specMap (k := k) K)) hf ((shriek AddCommGrpCat.{u} j).obj L) := by
  let M := (inverseImage AddCommGrpCat.{u} r).obj L
  have h₁ := compares_finite_over s π (QC.specMap (k := k) K) hf finite a
    ((shriek AddCommGrpCat.{u} i).obj M)
    (fun h' => compares_unipotent s finite constantResult (a ≫ π) ha i hb hc hl hM h')
  have h₂ := compares_of_iso s _ hf (shriekPushIso s finite h M) h₁
  exact fun n => comparisonOfTrace s _ hf j hl hd hL ((s.adj r).unit.app L) tr ht n (h₂ n)
end Reduction
end
end GeoVolumeTwo.EtaCurveLocalSystem

namespace GeoVolumeTwo.EtaCurveLocalSystem
open AlgebraicGeometry CategoryTheory Limits
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 650000

section Completion
open Specs.SchemeFoundations.IntegralSchemeNormalization
open SchemeFoundations.Specs.IntegralCurves
open private fromSpecFunctionField_dominant from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.NormalCurveExtension
variable {k : Type u} [Field k] {X U V C : Scheme.{u}}
    (π : X ⟶ Spec (.of k)) [IsProper π] (j : U ⟶ X) [IsOpenImmersion j]
    (r : V ⟶ U) [IsFinite r] (i : V ⟶ C) [IsOpenImmersion i] (a : C ⟶ X)

omit [IsOpenImmersion i] in
/-- The complement of V is finite. The other points of any fibre come from
a single fibre of the given finite map to U. -/
lemma finiteExtension [IsProper a] (w : i ≫ a = r ≫ j) (hb : Set.Finite (Set.range i)ᶜ) :
    IsFinite a := by
  refine @SchemeFoundations.isFinite_of_isProper_of_locallyQuasiFinite _ _ a _ ?_
  apply LocallyQuasiFinite.of_finite_preimage_singleton
  intro x
  by_cases hx : x ∈ Set.range j
  · obtain ⟨u,rfl⟩ := hx
    apply (hb.union ((r.finite_preimage_singleton u).image i)).subset
    intro y hy
    by_cases e : y ∈ Set.range i
    · obtain ⟨v,rfl⟩ := e
      refine Or.inr ⟨v, j.isOpenEmbedding.injective ?_, rfl⟩
      rw [← Scheme.Hom.comp_apply, ← w, Scheme.Hom.comp_apply]
      exact hy
    · exact Or.inl e
  · apply hb.subset
    rintro y hy ⟨v,rfl⟩
    apply hx
    refine ⟨r v, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← w, Scheme.Hom.comp_apply]
    exact hy

/-- Properness over U makes the open immersion into the pullback closed as well. -/
lemma completionSquare [Nonempty V] [IrreducibleSpace C] [IsSeparated a]
    (w : i ≫ a = r ≫ j) : IsPullback i r a j := by
  let b := pullback.lift i r w
  have h₁ : b ≫ pullback.fst a j = i := pullback.lift_fst _ _ _
  have h₂ : b ≫ pullback.snd a j = r := pullback.lift_snd _ _ _
  have : IsOpenImmersion (b ≫ pullback.fst a j) := h₁.symm ▸ inferInstanceAs (IsOpenImmersion i)
  have := IsOpenImmersion.of_comp b (pullback.fst a j)
  have : IsProper (b ≫ pullback.snd a j) := h₂.symm ▸ inferInstanceAs (IsProper r)
  have := IsProper.of_comp b (pullback.snd a j)
  have := (pullback.fst a j).isOpenEmbedding.preirreducibleSpace
  have hr : IsClopen (Set.range b) := ⟨b.isClosedMap.isClosed_range, IsOpenImmersion.isOpen_range b⟩
  have : IsIso b := isIso_of_isOpenImmersion_of_opensRange_eq_top b
    (by ext x; exact Set.ext_iff.mp (hr.eq_univ (Set.range_nonempty b)) x)
  exact IsPullback.of_iso_pullback ⟨w⟩ (asIso b) h₁ h₂

open TopologicalSpace

lemma completion (complete : Specs.GeoVolumeTwo.CurveModel.normalOpen.{u})
    (extend : Specs.GeoVolumeTwo.CurveModel.extend.{u})
    (hv : isCurve (r ≫ j ≫ π)) (hn : Specs.SchemeFoundations.NormalSchemes.isNormal V) :
    ∃ (D : NormalProperCurve k) (i : V ⟶ D.scheme) (a : D.scheme ⟶ X),
      a ≫ π = D.structureMap ∧ IsFinite a ∧ IsOpenImmersion i ∧ IsPullback i r a j ∧
      Set.Finite (Set.range i)ᶜ ∧ ∀ x ∈ (Set.range i)ᶜ, IsClosed ({x} : Set D.scheme) := by
  have := hv.1
  obtain ⟨D,i,hi,hio,hb⟩ := complete (r ≫ j ≫ π) hv hn
  obtain ⟨v⟩ := (inferInstance : Nonempty V)
  have hm : genericPoint D.scheme ∈ Set.range i :=
    (genericPoint_specializes (i v)).mem_open (IsOpenImmersion.isOpen_range i) (Set.mem_range_self v)
  let g := genericPointMorphism D.scheme
  have hg : Set.range g ⊆ Set.range i := by
    rintro _ ⟨p,rfl⟩
    apply ((IsLocalRing.specializes_closedPoint (R := D.scheme.functionField) p).map g.continuous).mem_open (IsOpenImmersion.isOpen_range i)
    change (D.scheme.fromSpecStalk (genericPoint D.scheme)) (IsLocalRing.closedPoint _) ∈ Set.range i
    rwa [Scheme.fromSpecStalk_closedPoint]
  let t := IsOpenImmersion.lift i g hg
  have ht : t ≫ i = g := IsOpenImmersion.lift_fac _ _ _
  have : IsDominant (t ≫ i) := ht.symm ▸ fromSpecFunctionField_dominant D.scheme
  have := IsDominant.of_comp_of_isOpenImmersion t i
  obtain ⟨a,⟨ha,hag⟩,_⟩ := extend D.structureMap π D.isCurve D.normal (t ≫ r ≫ j)
    (by rw [Category.assoc, Category.assoc, ← hi, ← Category.assoc, ht])
  have w : i ≫ a = r ≫ j := ext_of_isDominant_of_isSeparated π
    (by rw [Category.assoc,ha,hi,Category.assoc]) t (by rw [← Category.assoc,ht]; exact hag)
  have : IsProper (a ≫ π) := ha.symm ▸ D.proper
  have := IsProper.of_comp a π
  have hf := finiteExtension j r i a w hb
  refine ⟨D,i,a,ha,hf,hio,completionSquare j r i a w,hb,fun x hx => ?_⟩
  exact SchemeFoundations.IntegralCurves.isClosed_singleton_of_ne_genericPoint D.isCurve.2.2.2
    (fun e => hx (e.symm ▸ hm))

open SchemeFoundations.SmoothDimensionStrata
open private smoothOfConstantRank dimensionAtIntegral from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothDimensionStrata

lemma modelCurve [IsAlgClosed k] (smooth : Specs.GeoVolumeTwo.CurveModel.smooth.{u})
    (proj : Specs.GeoVolumeTwo.CurveModel.projective.{u}) (D : NormalProperCurve k) :
    IsSmoothProjectiveCurve D.structureMap := by
  have := smooth D.structureMap D.isCurve D.normal
  obtain ⟨n,e,he⟩ := proj k D
  refine ⟨⟨⟨inferInstance, inferInstance, ?_⟩, smoothOfConstantRank _ _ ?_⟩,
    n,e.left,he,Over.w e⟩
  · intro C hC
    rw [irreducibleComponents_eq_singleton, Set.mem_singleton_iff] at hC
    subst C
    exact (IsHomeomorph.topologicalKrullDim_eq _ (Homeomorph.Set.univ D.scheme).isHomeomorph).trans
      D.isCurve.2.2.2
  · intro x
    have hx := (neighbourhoodDimension D.structureMap x).symm.trans
      ((dimensionAtIntegral D.structureMap x).trans D.isCurve.2.2.2)
    exact_mod_cast hx

lemma coverDimension [IsAlgClosed k] [ConnectedSpace V] (f : V ⟶ Spec (.of k))
    [SmoothOfRelativeDimension 1 f] [IsSeparated f] [QuasiCompact f] :
    topologicalKrullDim V = 1 := by
  have := SmoothOfRelativeDimension.smooth 1 f
  obtain ⟨x⟩ := (inferInstance : Nonempty V)
  obtain ⟨W,hw,hc,_,hd⟩ := (integralComponents f).2 _
    (irreducibleComponent_mem_irreducibleComponents x)
  have he := hc.eq_univ ⟨x,mem_irreducibleComponent⟩
  have h := hd x mem_irreducibleComponent
  rw [rankOfRelativeDimension f 1 x] at h
  let e := (Homeomorph.setCongr (hw.trans he)).trans (Homeomorph.Set.univ V)
  rw [← IsHomeomorph.topologicalKrullDim_eq _ e.isHomeomorph]
  exact_mod_cast h
end Completion
end
end GeoVolumeTwo.EtaCurveLocalSystem

namespace GeoVolumeTwo.EtaCurveLocalSystem
open AlgebraicGeometry CategoryTheory Limits GeoVolumeTwo.Etale GeoVolumeTwo.Etale.Derived
open SchemeFoundations.Specs.IntegralCurves
universe u
noncomputable section
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 850000

/-- All geometric and cohomological reductions given a connected finite étale
cover with a filtration and a trace. The geometric inputs are the statements of
CurveModel.normalOpen, extend, smooth, projective and smoothIntegral. -/
lemma of_etale_cover
    (finite : Specs.GeoVolumeTwo.ETA03.groups.{u})
    (constantResult : Specs.GeoVolumeTwo.EtaCurveConstant.restriction.{u})
    (complete : Specs.GeoVolumeTwo.CurveModel.normalOpen.{u})
    (extend : Specs.GeoVolumeTwo.CurveModel.extend.{u})
    (smooth : Specs.GeoVolumeTwo.CurveModel.smooth.{u})
    (proj : Specs.GeoVolumeTwo.CurveModel.projective.{u})
    {k K : Type u} [Field k] [IsAlgClosed k] [Field K] [IsAlgClosed K] [Algebra k K]
    {X U V : Scheme.{u}} (π : X ⟶ Spec (.of k)) [IsProper π]
    (j : U ⟶ X) [IsOpenImmersion j] (hj : IsSmoothCurve (j ≫ π))
    {l d : ℕ} (hl : l.Prime) (hd : ¬ l ∣ d) (L : AbSheaf U) (hL : l • 𝟙 L = 0)
    {c : continuousChange.{u}} (s : Derived.System AddCommGrpCat.{u} c)
    (r : V ⟶ U) [IsFinite r] [AlgebraicGeometry.Etale r] [ConnectedSpace V]
    (integral : ∀ (p : V ⟶ Spec (.of k)) [Smooth p], topologicalKrullDim V = 1 →
      IsIntegral V ∧ Specs.SchemeFoundations.NormalSchemes.isNormal V)
    (hM : FilteredByPrime l ((inverseImage AddCommGrpCat.{u} r).obj L))
    (tr : (direct AddCommGrpCat.{u} c r).obj ((inverseImage AddCommGrpCat.{u} r).obj L) ⟶ L)
    (ht : (s.adj r).unit.app L ≫ tr = d • 𝟙 L)
    (hf : IsIso (comparison (Slice.sectionsIso AddCommGrpCat.{u} c
      (pullback.fst π (QC.specMap (k := k) K))))) :
    compares s (pullback.fst π (QC.specMap (k := k) K)) hf ((shriek AddCommGrpCat.{u} j).obj L) := by
  have := hj.1.2.1
  have : SmoothOfRelativeDimension 1 (j ≫ π) := hj.2
  have : SmoothOfRelativeDimension 1 (r ≫ j ≫ π) :=
    smoothOfRelativeDimension_comp 0 1 r (j ≫ π)
  have := SmoothOfRelativeDimension.smooth 1 (r ≫ j ≫ π)
  have hdim := coverDimension (r ≫ j ≫ π)
  obtain ⟨hi,hn⟩ := integral (r ≫ j ≫ π) hdim
  obtain ⟨D,i,a,ha,ha',hi',hp,hb,hc⟩ := completion π j r complete extend
    ⟨hi,inferInstance,inferInstance,hdim⟩ hn
  exact compares_of_cover s finite constantResult π j hl hd L hL r i a hp
    (ha.symm ▸ modelCurve smooth proj D) hb hc hM tr ht hf
end
end GeoVolumeTwo.EtaCurveLocalSystem

namespace GeoVolumeTwo.EtaCurveLocalSystem
open AlgebraicGeometry CategoryTheory Limits GeoVolumeTwo.Etale GeoVolumeTwo.Etale.Derived
open SchemeFoundations.Specs.IntegralCurves
universe u
noncomputable section
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 850000

open CategoryTheory.Limits

/-- A stalk of the given cardinality, used to measure the induction. -/
def atSize {U : Scheme.{u}} (L : AbSheaf U) (n : ℕ) : Prop :=
  ∃ (Ω : Type u) (_ : Field Ω) (_ : IsSepClosed Ω) (p : Point U Ω),
    Nat.card ((stalkAb p).obj L) = n

/-- Data sought from the complement of the zero section of the finite
étale scheme representing the underlying set. -/
def lineStepData {k : Type u} [Field k] {c : continuousChange.{u}}
    (s : Derived.System AddCommGrpCat.{u} c) (l : ℕ) : Prop :=
  ∀ {U : Scheme.{u}} (p : U ⟶ Spec (.of k)) [IsSeparated p] [ConnectedSpace U],
    IsSmoothCurve p → ∀ (L : AbSheaf U), finiteLocallyConstantAb L → l • 𝟙 L = 0 →
    ∀ n, atSize L n → IsZero L ∨
      ∃ (V : Scheme.{u}) (r : V ⟶ U) (_ : IsFinite r) (_ : AlgebraicGeometry.Etale r)
        (_ : ConnectedSpace V) (d : ℕ), ¬ l ∣ d ∧
      ∃ (tr : (direct AddCommGrpCat.{u} c r).obj ((inverseImage AddCommGrpCat.{u} r).obj L) ⟶ L),
        (s.adj r).unit.app L ≫ tr = d • 𝟙 L ∧
      ∃ a : primeSheaf V l ⟶ (inverseImage AddCommGrpCat.{u} r).obj L,
        Mono a ∧ finiteLocallyConstantAb (cokernel a) ∧ l • 𝟙 (cokernel a) = 0 ∧
        ∃ m < n, atSize (cokernel a) m

/-- A connected component of the nonzero-vector cover gives the constant
line and the trace. Use its chosen lift of the original geometric point
to measure the drop in the cardinality of the quotient stalk. -/
lemma lineStep_of_cover {k : Type u} [Field k] [IsAlgClosed k] {c : continuousChange.{u}}
    (s : Derived.System AddCommGrpCat.{u} c) (l : ℕ) (hl : l.Prime) :
    lineStepData (k := k) s l := by
  intro U p hp hu hcurve L hL hkill n hn
  obtain ⟨Ω, hΩ, hsep, x, rfl⟩ := hn
  have hfin := stalkFinite hL x
  let := stalkModule hkill x
  rcases EtaNonzeroLineCover.line p hcurve l hl L hL hkill x (forgetLocal hL) hfin with
    hz | ⟨V, r, hr, het, hv, y, hy, hd, a, ha⟩
  · exact Or.inl hz
  obtain ⟨tr, ht⟩ := EtaFiniteEtaleSheetTrace.trace p hcurve l hl L hL hkill Ω x r s
  obtain ⟨hq, heq, hlt⟩ :=
    EtaPrimeLineQuotient.quotient p hcurve l hl L hL hkill Ω x r y hy a ha hfin
  exact Or.inr ⟨V, r, hr, het, hv, Nat.card (Lifts r x), hd, tr, ht, a, ha, hq, heq,
    _, hlt, Ω, hΩ, hsep, y, rfl⟩

/-- Induct on one geometric stalk, allowing both the ambient proper
scheme and its smooth open to change at the recursive step. -/
lemma restriction_of_lineStep
    (finite : Specs.GeoVolumeTwo.ETA03.groups.{u})
    (constantResult : Specs.GeoVolumeTwo.EtaCurveConstant.restriction.{u})
    (complete : Specs.GeoVolumeTwo.CurveModel.normalOpen.{u})
    (extend : Specs.GeoVolumeTwo.CurveModel.extend.{u})
    (smooth : Specs.GeoVolumeTwo.CurveModel.smooth.{u})
    (proj : Specs.GeoVolumeTwo.CurveModel.projective.{u})
    (integral : ∀ {k : Type u} [Field k] {V : Scheme.{u}} [ConnectedSpace V]
      (p : V ⟶ Spec (.of k)) [Smooth p], topologicalKrullDim V = 1 →
      IsIntegral V ∧ Specs.SchemeFoundations.NormalSchemes.isNormal V)
    (step : ∀ {k : Type u} [Field k] [IsAlgClosed k] {c : continuousChange.{u}}
      (s : Derived.System AddCommGrpCat.{u} c) (l : ℕ), l.Prime → lineStepData (k := k) s l) :
    Specs.GeoVolumeTwo.EtaCurveLocalSystem.restriction.{u} := by
  intro k _ _ X π hπ hx U j hjo hu hj K _ _ _ l hl L hL he n f0 M0 c s hf
  dsimp only [f0] at hf
  clear hx
  let y := Classical.arbitrary U
  let Ω := AlgebraicClosure (U.residueField y)
  let pt : Point U Ω :=
    Spec.map (CommRingCat.ofHom (algebraMap (U.residueField y) Ω)) ≫ U.fromSpecResidueField y
  suffices ∀ b, atSize L b → compares s (pullback.fst π (QC.specMap (k := k) K)) hf
      ((shriek AddCommGrpCat.{u} j).obj L) from this _ ⟨Ω, inferInstance, inferInstance, pt, rfl⟩ n
  clear pt Ω y
  intro b
  induction b using Nat.strong_induction_on generalizing X U with
  | h b ih =>
    intro hb
    rcases step (k := k) s l hl (j ≫ π) hj L hL he b hb with hz |
      ⟨V,r,hr,het,hv,d,hd,tr,ht,a,ha,hq,heq,m,hm,hsize⟩
    · exact zeroRestriction s _ hf j hz
    have := hj.1.2.1
    have : SmoothOfRelativeDimension 1 (j ≫ π) := hj.2
    have : SmoothOfRelativeDimension 1 (r ≫ j ≫ π) :=
      smoothOfRelativeDimension_comp 0 1 r (j ≫ π)
    have := SmoothOfRelativeDimension.smooth 1 (r ≫ j ≫ π)
    have hdim := coverDimension (r ≫ j ≫ π)
    obtain ⟨hi,hn⟩ := integral (r ≫ j ≫ π) hdim
    obtain ⟨D,i,f,hfπ,hfin,hi',hp,hb',hc⟩ := completion π j r complete extend
      ⟨hi,inferInstance,inferInstance,hdim⟩ hn
    have hD : IsSmoothProjectiveCurve (f ≫ π) := hfπ.symm ▸ modelCurve smooth proj D
    let M := (inverseImage AddCommGrpCat.{u} r).obj L
    have h₁ : compares s (pullback.fst π (QC.specMap (k := k) K)) hf
        ((direct AddCommGrpCat.{u} c f).obj ((shriek AddCommGrpCat.{u} i).obj M)) := by
      apply compares_finite_over s π _ hf finite f
      intro hf'
      obtain ⟨hlm,hcm,_⟩ := EtaImages.groups.2 i
      have hs : (ShortComplex.cokernelSequence a).ShortExact :=
        { exact := ShortComplex.cokernelSequence_exact a, mono_f := ha }
      apply (compares_shortExact s _ hf' (hs.map_of_exact (shriek AddCommGrpCat.{u} i))).2.1
      · let e := (EtaPrimeLineQuotient.pullConst i).app (AddCommGrpCat.of (cyclicCoefficients D.scheme l))
        exact compares_of_iso s _ hf' ((shriek AddCommGrpCat.{u} i).mapIso e.symm)
          (compares_open s finite (f ≫ π) i hb' hc hf' (primeSheaf D.scheme l)
            (fun t => constantResult (f ≫ π) hD K l hl t s hf'))
      · have hiV : IsSmoothCurve (i ≫ f ≫ π) := by
          rw [← Category.assoc, hp.w, Category.assoc]
          refine ⟨⟨inferInstance,inferInstance,?_⟩,inferInstance⟩
          intro C hC
          rw [irreducibleComponents_eq_singleton, Set.mem_singleton_iff] at hC
          subst C
          exact (IsHomeomorph.topologicalKrullDim_eq _ (Homeomorph.Set.univ V).isHomeomorph).trans hdim
        exact ih m hm (f ≫ π) i hiV (cokernel a) hq heq hf' hsize
    have h₂ := compares_of_iso s _ hf (shriekPushIso s finite hp M) h₁
    exact fun t => comparisonOfTrace s _ hf j hl hd he ((s.adj r).unit.app L) tr ht t (h₂ t)

/-- The algebraically closed case of ETA-A02 for a finite local system
extended by zero from a smooth connected curve. -/
theorem restriction : Specs.GeoVolumeTwo.EtaCurveLocalSystem.restriction.{u} := by
  refine restriction_of_lineStep ETA03.groups EtaCurveConstant.restriction
    CurveModel.normalOpen CurveModel.extend CurveModel.smooth CurveModel.projective ?_ ?_
  · intro k _ V _ p _ hd
    exact CurveModel.smoothIntegral p hd
  · intro k _ _ c s l hl
    exact lineStep_of_cover (k := k) s l hl
end
end GeoVolumeTwo.EtaCurveLocalSystem
