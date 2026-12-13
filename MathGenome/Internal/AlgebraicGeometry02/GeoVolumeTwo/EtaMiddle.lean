import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaMiddleNerve
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaMiddleHOne
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaMiddleRoof
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaMiddleSheetLift
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaCyclicBoundary
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaCechCup
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaForget
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaMiddle

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory DerivedCategory.Plus Opposite
open GeoVolumeTwo GeoVolumeTwo.Etale GeoVolumeTwo.Etale.Derived
open GeoVolumeTwo.Etale.Torsors GeoVolumeTwo.Etale.Cyclic GeoVolumeTwo.Etale.Coefficients
open GeoVolumeTwo.Etale.Cup GeoVolumeTwo.Etale.CechCup GeoVolumeTwo.Etale.Middle
universe u
noncomputable section
attribute [local instance] HasDerivedCategory.standard GeoVolumeTwo.Etale.tensorW
  Sheaf.monoidalCategory Sheaf.symmetricCategory Cech.coproducts
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000
set_option Elab.async false
namespace GeoVolumeTwo.EtaMiddle
section
variable (X : Scheme.{u}) (l : ℕ) [Fact l.Prime]
local notation "𝕂ₗ" => cyclicCoefficients X l
local notation "D" => ModSheaf X 𝕂ₗ
local notation "U" => Coefficients.drop 𝕂ₗ X

def linearize {A B : ModuleCat.{u} 𝕂ₗ}
    (f : (underlying 𝕂ₗ).obj A ⟶ (underlying 𝕂ₗ).obj B) : A ⟶ B :=
  ModuleCat.ofHom {
    toFun := f.hom
    map_add' := f.hom.map_add
    map_smul' := by
      intro r x
      have hr : (r.down.val : 𝕂ₗ) = r := ULift.down_injective (ZMod.natCast_zmod_val r.down)
      change f.hom (r • x) = r • (show B from f.hom x)
      rw [← hr, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
      exact map_nsmul f.hom _ _ }

instance fullDrop : (U).Full where
  map_surjective {A B} f := by
    let v : A.obj ⟶ B.obj := {
      app := fun W => linearize X l (A := A.obj.obj W) (B := B.obj.obj W) (f.hom.app W)
      naturality := by
        intro Y Z g
        apply (underlying 𝕂ₗ).map_injective
        exact f.hom.naturality g }
    exact ⟨⟨v⟩, rfl⟩

def enrich (A : AbSheaf X) (ha : ∀ W, ∀ x : A.obj.obj W, l • x = 0) : D := by
  letI mod (W : X.Etaleᵒᵖ) : Module 𝕂ₗ (A.obj.obj W) :=
    letI := AddCommGroup.zmodModule (ha W)
    Module.compHom _ ULift.ringEquiv.toRingHom
  let B (W : X.Etaleᵒᵖ) := ModuleCat.of 𝕂ₗ (A.obj.obj W)
  let F : X.Etaleᵒᵖ ⥤ ModuleCat.{u} 𝕂ₗ := {
    obj := B
    map := fun {Y Z} g => linearize X l (A := B Y) (B := B Z) (A.obj.map g)
    map_id := by
      intro Y
      apply (underlying 𝕂ₗ).map_injective
      exact A.obj.map_id Y
    map_comp := by
      intro Y Z W f g
      apply (underlying 𝕂ₗ).map_injective
      exact A.obj.map_comp f g }
  exact ⟨F, Presheaf.isSheaf_of_isSheaf_comp _ F (underlying 𝕂ₗ) A.property⟩

def enrichedIso (A : AbSheaf X) (ha : ∀ W, ∀ x : A.obj.obj W, l • x = 0) :
    (U).obj (enrich X l A ha) ≅ A := Iso.refl _

omit [Fact l.Prime] in
lemma killedRoots (Y : Scheme.{u}) (x : Roots l Y) : l • x = 0 := by
  change x.toMul ^ l = 1
  exact Subtype.ext ((mem_rootsOfUnity _ _).mp x.toMul.property)

end
section
variable (X : Scheme.{u}) (l : ℕ) [Fact l.Prime]
local notation "𝕂ₗ" => cyclicCoefficients X l
local notation "D" => ModSheaf X 𝕂ₗ
local notation "U" => Coefficients.drop 𝕂ₗ X

lemma liftExtension {B N : AbSheaf X} {A : D} (j : (U).obj A ≅ B)
    (hn : ∀ W, ∀ x : N.obj.obj W, l • x = 0)
    {v : B ⟶ N} {w : N ⟶ B} {hw : v ≫ w = 0}
    (h : (ShortComplex.mk v w hw).ShortExact) :
    ∃ (L : D) (f : A ⟶ L) (g : L ⟶ A) (e : f ≫ g = 0) (k : (U).obj L ≅ N),
      (ShortComplex.mk f g e).ShortExact ∧
      (U).map f ≫ k.hom = j.hom ≫ v ∧ (U).map g ≫ j.hom = k.hom ≫ w := by
  let L := enrich X l N hn
  let k := enrichedIso X l N hn
  let f : A ⟶ L := (U).preimage (j.hom ≫ v ≫ k.inv)
  let g : L ⟶ A := (U).preimage (k.hom ≫ w ≫ j.inv)
  have hf : (U).map f ≫ k.hom = j.hom ≫ v := by simp [f]
  have hg : (U).map g ≫ j.hom = k.hom ≫ w := by simp [g]
  have e : f ≫ g = 0 := by
    apply (U).map_injective
    rw [CategoryTheory.Functor.map_comp, Functor.map_zero, ← cancel_mono j.hom,
      Category.assoc, hg, ← Category.assoc, hf, Category.assoc, hw, comp_zero, zero_comp]
  let S := ShortComplex.mk f g e
  let i : S.map U ≅ ShortComplex.mk v w hw := ShortComplex.isoMk j k j hf.symm hg.symm
  have hs := (ShortComplex.shortExact_iff_of_iso i).mpr h
  exact ⟨L, f, g, e, k, ShortComplex.ShortExact.mk' ((S.exact_map_iff_of_faithful U).mp hs.exact)
    ((U).mono_of_mono_map hs.mono_f) ((U).epi_of_epi_map hs.epi_g), hf, hg⟩

end

section
variable {X : Scheme.{u}} {M A : AbSheaf X} {l : ℕ}

/-- Identify the first two filtered pieces with a quotient by the square
of the shift difference. The injection is normalized by t, even for l = 2. -/
lemma quotientOfFlag (hl : l.Prime) {t : M ⟶ M} {b : M ⟶ A}
    {F : ℕ → AbSheaf X} {i : ∀ n, F n ⟶ M} {q : ∀ n, M ⟶ F n} {g : ∀ n, F n ⟶ A}
    (hf : Filtration l t b F i q g) (he : Extension b (i 1) (i 2) (g 1)) :
    ∃ (N : AbSheaf X) (π : M ⟶ N) (v : A ⟶ N) (w : N ⟶ A) (hw : v ≫ w = 0)
      (h : (ShortComplex.mk v w hw).ShortExact),
      Epi π ∧ (∃ e, (ShortComplex.mk (power t 2) π e).Exact) ∧
      t ≫ π = b ≫ v ∧ π ≫ w = b ∧ Function.Surjective (Cyclic.delta h) := by
  obtain ⟨N,π,v,w,hπ,hw,h,hp,hv,hb,hs⟩ := he
  have ht : q 1 ≫ i 1 = t := by simpa [power] using (hf.1 1).2.2
  have ht₂ := (hf.1 2).2.2
  have eq : power t 2 ≫ π = 0 := by rw [← ht₂, Category.assoc, hπ, comp_zero]
  refine ⟨N, π, v, w, hw, h, hp.epi_g, ⟨eq, ?_⟩, ?_, hb, hs⟩
  · let φ : ShortComplex.mk _ _ eq ⟶ ShortComplex.mk _ _ hπ :=
      ShortComplex.homMk (q 2) (𝟙 _) (𝟙 _) (by simp [ht₂]) (by simp)
    have : Epi φ.τ₁ := (hf.1 2).2.1
    have : IsIso φ.τ₂ := inferInstanceAs (IsIso (𝟙 M))
    have : Mono φ.τ₃ := inferInstanceAs (Mono (𝟙 N))
    exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mpr hp.exact
  · rw [← ht, Category.assoc, hv, ← Category.assoc, (hf.2.2 1 hl.one_lt).1]

end

section
variable {X : Scheme.{u}} {M N : AbSheaf X} {l : ℕ}

def atSection (X : Scheme.{u}) (W : X.Etaleᵒᵖ) : AbSheaf X ⥤ AddCommGrpCat.{u} :=
  sheafToPresheaf X.smallEtaleTopology _ ⋙ (CategoryTheory.evaluation _ _).obj W

instance (W : X.Etaleᵒᵖ) : (atSection X W).Additive where
  map_add := by intros; rfl

lemma quotientKilled (π : M ⟶ N) [Epi π] (hm : ∀ W, ∀ x : M.obj.obj W, l • x = 0) :
    ∀ W, ∀ x : N.obj.obj W, l • x = 0 := by
  have z : l • 𝟙 M = 0 := by
    apply Sheaf.hom_ext
    ext W x
    change ((atSection X W).map (l • 𝟙 M)).hom x = 0
    rw [Functor.map_nsmul, CategoryTheory.Functor.map_id, AddCommGrpCat.hom_nsmul,
      AddMonoidHom.nsmul_apply]
    exact hm W x
  have z' : l • 𝟙 N = 0 := by
    rw [← cancel_epi π, Preadditive.comp_nsmul, Category.comp_id, comp_zero]
    simpa [Preadditive.nsmul_comp] using congrArg (fun f => f ≫ π) z
  intro W x
  have t := congrArg (atSection X W).map z'
  rw [Functor.map_nsmul, CategoryTheory.Functor.map_id, Functor.map_zero] at t
  have v := congrArg (fun f => AddCommGrpCat.Hom.hom f x) t
  rw [AddCommGrpCat.hom_nsmul, AddMonoidHom.nsmul_apply] at v
  exact v
end

section
variable (X : Scheme.{u}) (l : ℕ) [Fact l.Prime]
local notation "𝕂ₗ" => cyclicCoefficients X l
local notation "D" => ModSheaf X 𝕂ₗ
local notation "U" => Coefficients.drop 𝕂ₗ X
variable [∀ Y : Scheme.{u}, EnoughInjectives (ModSheaf Y (cyclicCoefficients X l))]

lemma scalar (c : Comparison X l) (A : D) (n : ℕ) (r : 𝕂ₗ)
    (x : (Derived.H (ModuleCat.{u} 𝕂ₗ) X n).obj A) :
    (c n).hom.app A (r • x) =
      (Derived.H AddCommGrpCat.{u} X n).map ((U).map (r.down.val • 𝟙 A)) ((c n).hom.app A x) := by
  have hr : (r.down.val : 𝕂ₗ) = r := ULift.down_injective (ZMod.natCast_zmod_val r.down)
  have hs : r • x = r.down.val • x := by
    conv_lhs => rw [← hr]
    exact Nat.cast_smul_eq_nsmul _ _ _
  rw [Functor.map_nsmul, CategoryTheory.Functor.map_id, Functor.map_nsmul, CategoryTheory.Functor.map_id, hs]
  change ((c n).hom.app A).hom (r.down.val • x) = AddCommGrpCat.Hom.hom _ _
  rw [map_nsmul, AddCommGrpCat.hom_nsmul, AddMonoidHom.nsmul_apply]
  rfl

section
open CategoryTheory.Functor
variable {C E : Type*} [Category* C] [Category* E] [Abelian C] [Abelian E]
  [EnoughInjectives C] (G : C ⥤ E) [G.Additive] [PreservesFiniteLimits G]

def zeroIso : G ≅ higher G 0 := by
  let t : EtaSlice.singleC C ⋙ G.mapCochainComplexPlus ≅ G ⋙ EtaSlice.singleC E :=
    NatIso.ofComponents (fun A => ObjectProperty.isoMk _
      ((HomologicalComplex.singleMapHomologicalComplex G (.up ℤ) 0).app A))
      (by intro Y Z f; apply (CochainComplex.Plus.ι E).map_injective; exact ((HomologicalComplex.singleMapHomologicalComplex G (.up ℤ) 0).hom.naturality f))
  let u := whiskerRight (whiskerLeft (EtaSlice.singleC C) G.rightDerivedFunctorPlusUnit)
    (homologyFunctor E 0)
  have : IsIso u := (NatTrans.isIso_iff_isIso_app _).mpr (EtaForget.unitAtZero G)
  exact isoWhiskerLeft G (DerivedCategory.singleFunctorCompHomologyFunctorIso E 0).symm ≪≫
    isoWhiskerRight t.symm (Q ⋙ homologyFunctor E 0) ≪≫ asIso u

lemma zeroIso_app (A : C) : (zeroIso G).hom.app A = sectionMap G A := by
  dsimp only [sectionMap]
  erw [CategoryTheory.Functor.map_comp]
  rfl

end

open CategoryTheory.Functor
def canonical : Comparison X l := by
  intro n
  cases n with
  | zero =>
    exact isoWhiskerRight (zeroIso (sections (ModuleCat.{u} 𝕂ₗ) X)).symm (underlying 𝕂ₗ) ≪≫
      isoWhiskerLeft U (zeroIso (sections AddCommGrpCat.{u} X))
  | succ n =>
    haveI := (EtaForget.global 𝕂ₗ X).2
    exact (EtaSlice.higherPost (sections (ModuleCat.{u} 𝕂ₗ) X) (underlying 𝕂ₗ) (n+1)).symm ≪≫
      isoWhiskerLeft (singleFunctor D 0) (isoWhiskerRight
        (asIso (beforeSections 𝕂ₗ X)) (homologyFunctor AddCommGrpCat.{u} (↑(n+1 : ℕ)))) ≪≫
      isoWhiskerRight (EtaSlice.singleExact U)
        (RGamma AddCommGrpCat.{u} X ⋙ homologyFunctor AddCommGrpCat.{u} (↑(n+1 : ℕ)))

lemma canonical_standard : Standard X l (canonical X l) := by
  refine ⟨fun A => ?_, scalar X l _⟩
  rw [← zeroIso_app, ← zeroIso_app]
  let e := zeroIso (sections (ModuleCat.{u} 𝕂ₗ) X)
  let f := zeroIso (sections AddCommGrpCat.{u} X)
  change (underlying 𝕂ₗ).map (e.hom.app A) ≫ (underlying 𝕂ₗ).map (e.inv.app A) ≫
    f.hom.app ((U).obj A) = _
  rw [← CategoryTheory.Functor.map_comp_assoc, Iso.hom_inv_id_app,
    CategoryTheory.Functor.map_id, Category.id_comp]

end
section
variable (X : Scheme.{u}) (l : ℕ) [Fact l.Prime]
local notation "𝕂ₗ" => cyclicCoefficients X l
local notation "D" => ModSheaf X 𝕂ₗ
local notation "U" => Coefficients.drop 𝕂ₗ X

lemma unitExists : ∃ i : (U).obj (𝟙_ D) ≅ Λ X l, UnitIdentification X l i := by
  let P := (Functor.const X.Etaleᵒᵖ).obj (𝟙_ (ModuleCat.{u} 𝕂ₗ))
  let e := sheafifyComposeIso X.smallEtaleTopology (underlying 𝕂ₗ) P
  refine ⟨ObjectProperty.isoMk _ e.symm, ?_⟩
  intro W r
  exact ConcreteCategory.congr_hom (NatTrans.congr_app
    (sheafComposeIso_inv_fac X.smallEtaleTopology (underlying 𝕂ₗ) P) (op W)) r
end
section
variable (X : Scheme.{u}) (l : ℕ) [Fact l.Prime]
local notation "𝕂ₗ" => cyclicCoefficients X l
local notation "D" => ModSheaf X 𝕂ₗ
local notation "U" => Coefficients.drop 𝕂ₗ X
variable [∀ Y : Scheme.{u}, EnoughInjectives (ModSheaf Y (cyclicCoefficients X l))]

variable [EnoughInjectives (ModuleCat.{u} (cyclicCoefficients X l))]
  [m₀ : MonoidalPreadditive (ModSheaf X (cyclicCoefficients X l))]
  [h₀ : HasCoproducts.{0} (ModSheaf X (cyclicCoefficients X l))]

def evaluation (ev : Specs.GeoVolumeTwo.EtaCup.vectorEvaluation.{u})
    (c : Comparison X l) {A : D} {B : AbSheaf X} (i : (U).obj A ≅ B) (n : ℕ) :
    (generator 𝕂ₗ n ⟶ (RGamma (ModuleCat.{u} 𝕂ₗ) X).obj ((singleFunctor D 0).obj A)) ≃ HA B n :=
  (Equiv.ofBijective _ (ev 𝕂ₗ n ((RGamma (ModuleCat.{u} 𝕂ₗ) X).obj ((singleFunctor D 0).obj A)))).trans (Equiv.ofBijective (fun x => (transport X l c i n).hom x)
    (ConcreteCategory.bijective_of_isIso (transport X l c i n).hom))
end

section
variable (X : Scheme.{u}) (l : ℕ) [Fact l.Prime]
local notation "𝕂ₗ" => cyclicCoefficients X l
local notation "D" => ModSheaf X 𝕂ₗ
local notation "U" => Coefficients.drop 𝕂ₗ X

lemma twistExists (d : rootsDescent.{u}) :
    ∃ A : D, Nonempty ((U).obj A ≅ rootsSheaf d X l) :=
  ⟨_, ⟨enrichedIso X l (rootsSheaf d X l) (fun W x => killedRoots l W.unop.left x)⟩⟩

lemma cyclicExtension (d : rootsDescent.{u}) (c : continuousChange.{u})
    (A : D) (j : (U).obj A ≅ rootsSheaf d X l) (Y : X.Etale) (r : GroupOf X l → (Y ⟶ Y))
    (hy : Cyclic.Conclusion d c Y r) :
    let M := (Transfer.F c Y.hom).obj (rootsSheaf d Y.left l)
    let B := rootsSheaf d X l
    ∃ (σ : M ⟶ M) (b : M ⟶ B) (N : AbSheaf X) (π : M ⟶ N)
      (v : B ⟶ N) (w : N ⟶ B) (hw : v ≫ w = 0)
      (h : (ShortComplex.mk v w hw).ShortExact),
      (∀ (W : X.Etale) (x : Roots l (pullback W.hom Y.hom)),
        (show Roots l (pullback W.hom Y.hom) from σ.hom.app (op W) x) =
          resRoot l (pullback.map W.hom Y.hom W.hom Y.hom (𝟙 _) (r (Multiplicative.ofAdd (-1))).left
            (𝟙 _) (by simp) (by simp)) x) ∧
      Transfer.SheetSum d c Y.hom l b ∧
      Epi π ∧ (∃ e, (ShortComplex.mk (power (σ - 𝟙 M) 2) π e).Exact) ∧
      (σ - 𝟙 M) ≫ π = b ≫ v ∧ π ≫ w = b ∧
      (∃ (L : D) (f : A ⟶ L) (g : L ⟶ A) (e : f ≫ g = 0) (k : (U).obj L ≅ N),
        (ShortComplex.mk f g e).ShortExact ∧
        (U).map f ≫ k.hom = j.hom ≫ v ∧ (U).map g ≫ j.hom = k.hom ≫ w) ∧
      Function.Surjective (Cyclic.delta h) := by
  obtain ⟨_,σ,b,F,i,q,g,hσ,hs,_,hf,_,he⟩ := hy
  obtain ⟨N,π,v,w,hw,h,ep,ex,ht,hp,onto⟩ :=
    quotientOfFlag (Fact.out : l.Prime) hf he
  refine ⟨σ,b,N,π,v,w,hw,h,hσ,hs,ep,ex,ht,hp,?_,onto⟩
  apply liftExtension X l j _ h
  exact quotientKilled π (fun W x => killedRoots l (pullback W.unop.hom Y.hom) x)
end
section

private lemma pairAlong {A B C E F G J : Type*} (a : A ≃ B) (b : C ≃ E)
    (h : F → G) (hh : Function.Surjective h) (p : A → C → G) (k : F → J) :
    ∃ m : B → E → J, ∀ x y, ∃ z, h z = p x y ∧ m (a x) (b y) = k z := by
  choose f hf using hh
  refine ⟨fun x y => k (f (p (a.symm x) (b.symm y))), fun x y => ⟨_, hf _, ?_⟩⟩
  simp only [Equiv.symm_apply_apply]

variable (X : Scheme.{u}) (l : ℕ) [Fact l.Prime]
local notation "𝕂ₗ" => cyclicCoefficients X l
local notation "D" => ModSheaf X 𝕂ₗ
local notation "U" => Coefficients.drop 𝕂ₗ X
variable [∀ Y : Scheme.{u}, EnoughInjectives (ModSheaf Y (cyclicCoefficients X l))]
  [EnoughInjectives (ModuleCat.{u} (cyclicCoefficients X l))]
  [m₀ : MonoidalPreadditive (ModSheaf X (cyclicCoefficients X l))]
  [h₀ : HasCoproducts.{0} (ModSheaf X (cyclicCoefficients X l))]

theorem existsPairing (ev : Specs.GeoVolumeTwo.EtaCup.vectorEvaluation.{u})
    (dc : Specs.GeoVolumeTwo.EtaCechCup.derivedComparison X 𝕂ₗ)
    (d : rootsDescent.{u}) (c : Comparison X l) (t : Data X l)
    (i : (U).obj (𝟙_ D) ≅ Λ X l) (A : D) (j : (U).obj A ≅ rootsSheaf d X l) :
    ∃ m, IsCup X l d c t i A j m := by
  letI := t.add
  let φ := targetMap t.T (𝟙_ D) A 0 0 0 rfl
  haveI hφ : IsIso φ :=
    ((dc t.S t.T t.adj t.e t.s t.w t.laws.1 t.laws.2.1 t.laws.2.2).2.2 (𝟙_ D) A).1
  let Z := t.T.derived.obj (gen D 0, (singleFunctor D 0).obj A)
  have aux (p q : ℕ) := pairAlong (evaluation X l ev c i p) (evaluation X l ev c j q)
    (((Cup.H 𝕂ₗ (↑(p+q) : ℤ)).map ((RGamma (ModuleCat.{u} 𝕂ₗ) X).map φ)).hom)
    (ConcreteCategory.bijective_of_isIso
      ((Cup.H 𝕂ₗ (↑(p+q) : ℤ)).map ((RGamma (ModuleCat.{u} 𝕂ₗ) X).map φ))).2
    (fun f g => Classes.recast 𝕂ₗ (Nat.cast_add (R := ℤ) p q)
      (K := (RGamma (ModuleCat.{u} 𝕂ₗ) X).obj Z)
      (evalPlus 𝕂ₗ (p+q : ℤ) (cupHom 𝕂ₗ t.S (pair t.adj t.e t.adj.counit t.adj.counit) p q f g)))
    (fun z => (transport X l c j (p+q)).hom
      (((Derived.H (ModuleCat.{u} 𝕂ₗ) X (p+q)).map (λ_ A).hom).hom z))
  choose m hm using aux
  exact ⟨m, hφ, hm⟩
end
section
variable {C E : Type*} [Category* C] [Category* E] [Abelian C] [Abelian E]

/-- A consecutive pair in a cohomological delta functor, effaceable
in the higher degree by embedding into an injective. -/
structure Step (F G : C ⥤ E) where
  δ : ∀ {S : ShortComplex C}, S.ShortExact → (F.obj S.X₃ ⟶ G.obj S.X₁)
  natural : ∀ {S T : ShortComplex C} (s : S.ShortExact) (t : T.ShortExact) (p : S ⟶ T),
    F.map p.τ₃ ≫ δ t = δ s ≫ G.map p.τ₁
  cok : ∀ {S : ShortComplex C} (s : S.ShortExact) [Injective S.X₂],
    (∃ w, (ShortComplex.mk (F.map S.g) (δ s) w).Exact) ∧ Epi (δ s)

namespace Step
variable [EnoughInjectives C]

abbrev row (A : C) := ShortComplex.mk (Injective.ι A) (cokernel.π (Injective.ι A))
  (cokernel.condition _)

lemma ses (A : C) : (row A).ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.exact_of_g_is_cokernel _
    (cokernelIsCokernel (Injective.ι A))) (inferInstanceAs (Mono (Injective.ι A)))
    (inferInstanceAs (Epi (cokernel.π (Injective.ι A))))

instance middle (A : C) : Injective (row A).X₂ :=
  inferInstanceAs (Injective (Injective.under A))

lemma extend {S : ShortComplex C} (s : S.ShortExact) {A : C} (f : S.X₁ ⟶ A) :
    ∃ p : S ⟶ row A, p.τ₁ = f := by
  have := s.mono_f
  have := s.epi_g
  let g := Injective.factorThru (f ≫ Injective.ι A) S.f
  have h : S.f ≫ g = f ≫ (row A).f := Injective.comp_factorThru _ _
  obtain ⟨k,hk⟩ := s.exact.desc' (g ≫ (row A).g) (by
    rw [← Category.assoc, h, Category.assoc, ShortComplex.zero, comp_zero])
  exact ⟨ShortComplex.homMk f g k h.symm hk.symm, rfl⟩

variable {F G F' G' : C ⥤ E} (d : Step F G) (d' : Step F' G')

lemma descend (a : F ⟶ F') (A : C) :
    ∃ b : G.obj A ⟶ G'.obj A,
      d.δ (ses A) ≫ b = a.app (row A).X₃ ≫ d'.δ (ses A) := by
  obtain ⟨⟨w,h⟩,he⟩ := d.cok (ses A)
  obtain ⟨⟨w',_⟩,_⟩ := d'.cok (ses A)
  exact h.desc' _ (by
    change F.map (row A).g ≫ a.app (row A).X₃ ≫ d'.δ (ses A) = 0
    rw [← Category.assoc, a.naturality, Category.assoc, w', comp_zero])

lemma transfer (a : F ≅ F') :
    ∃ b : G ≅ G', ∀ {S : ShortComplex C} (s : S.ShortExact),
      d.δ s ≫ b.hom.app S.X₁ = a.hom.app S.X₃ ≫ d'.δ s := by
  choose b hb using descend d d' a.hom
  choose c hc using descend d' d a.inv
  have comm {S : ShortComplex C} (s : S.ShortExact) {A : C} (f : S.X₁ ⟶ A) :
      d.δ s ≫ G.map f ≫ b A = a.hom.app S.X₃ ≫ d'.δ s ≫ G'.map f := by
    obtain ⟨p,rfl⟩ := extend s f
    rw [← Category.assoc, ← d.natural s (ses A) p, Category.assoc, hb,
      ← Category.assoc, a.hom.naturality, Category.assoc, d'.natural s (ses A) p]
  let e (A : C) : G.obj A ≅ G'.obj A := {
    hom := b A
    inv := c A
    hom_inv_id := by
      have := (d.cok (ses A)).2
      erw [← cancel_epi (d.δ (ses A)), ← Category.assoc, hb, Category.assoc,
        hc, Iso.hom_inv_id_app_assoc, Category.comp_id]
    inv_hom_id := by
      have := (d'.cok (ses A)).2
      erw [← cancel_epi (d'.δ (ses A)), ← Category.assoc, hc, Category.assoc,
        hb, Iso.inv_hom_id_app_assoc, Category.comp_id] }
  have nat {A B : C} (f : A ⟶ B) : G.map f ≫ (e B).hom = (e A).hom ≫ G'.map f := by
    have := (d.cok (ses A)).2
    change G.map f ≫ b B = b A ≫ G'.map f
    erw [← cancel_epi (d.δ (ses A)), comm (ses A) f, ← Category.assoc (d.δ (ses A)), hb, Category.assoc]
  refine ⟨NatIso.ofComponents e nat, ?_⟩
  intro S s
  change d.δ s ≫ b S.X₁ = _
  simpa only [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id] using
    comm s (𝟙 S.X₁)
end Step
end

section
variable {B C D E : Type*} [Category* B] [Category* C] [Category* D] [Category* E]
  [Abelian B] [Abelian C] [Abelian D] [Abelian E]
  {F G : C ⥤ D}

def Step.post (d : Step F G) (V : D ⥤ E) [V.Additive]
    [PreservesFiniteLimits V] [PreservesFiniteColimits V] :
    Step (F ⋙ V) (G ⋙ V) where
  δ s := V.map (d.δ s)
  natural s t p := by
    dsimp
    rw [← CategoryTheory.Functor.map_comp, d.natural s t p, CategoryTheory.Functor.map_comp]
  cok s _ := by
    obtain ⟨⟨w,h⟩,he⟩ := d.cok s
    exact ⟨⟨(ShortComplex.map (ShortComplex.mk _ _ w) V).zero, h.map V⟩,
      inferInstanceAs (Epi (V.map (d.δ s)))⟩
end

section
variable {B : Type*} [Category* B] [Abelian B]
  {C D : Type (u+1)} [Category.{u+1} C] [Category.{u} D] [Abelian C] [Abelian D]
  [EnoughInjectives C] (F : C ⥤ D) [F.Additive]

abbrev nextMap {S : ShortComplex C} (s : S.ShortExact) (n : ℕ) :
    (higher F n).obj S.X₃ ⟶ (higher F (n+1)).obj S.X₁ :=
  (homologyFunctor D 0).homologySequenceδ ((derive F).mapTriangle.obj (triangle s))
    n (n+1 : ℤ) rfl

lemma nextMap_nat {S T : ShortComplex C} (s : S.ShortExact) (t : T.ShortExact) (p : S ⟶ T)
    (n : ℕ) :
    (higher F n).map p.τ₃ ≫ nextMap F t n =
      nextMap F s n ≫ (higher F (n+1)).map p.τ₁ := by
  obtain ⟨φ,h₁,_,h₃⟩ := (EtaDerived.exactness.{u,u} C).2.1 s t p
  have h := (homologyFunctor D 0).homologySequenceδ_naturality
    ((derive F).mapTriangle.map φ) n (n+1) rfl
  simp only [CategoryTheory.Functor.mapTriangle_map_hom₃,
    CategoryTheory.Functor.mapTriangle_map_hom₁, h₁, h₃] at h
  exact h

lemma nextMap_cok {S : ShortComplex C} (s : S.ShortExact) (n : ℕ)
    (h : IsZero ((higher F (n+1)).obj S.X₂)) :
    (∃ w, (ShortComplex.mk ((higher F n).map S.g) (nextMap F s n) w).Exact) ∧
      Epi (nextMap F s n) := by
  have tr := (derive F).map_distinguished _ ((EtaDerived.exactness.{u,u} C).1 s)
  let L := homologyFunctor D 0
  exact ⟨⟨_, L.homologySequence_exact₃ _ tr n (n+1) rfl⟩,
    (L.homologySequence_exact₁ _ tr n (n+1) rfl).epi_f_iff.mpr (h.eq_of_tgt _ _)⟩

def derivedStep (n : ℕ) : Step (higher F n) (higher F (n+1)) where
  δ s := nextMap F s n
  natural s t p := nextMap_nat F s t p n
  cok {S} s _ := nextMap_cok F s n (EtaForget.vanishInj F S.X₂ _ (Nat.succ_pos n))

def restrictedStep (U : B ⥤ C) [U.Additive] [PreservesFiniteLimits U] [PreservesFiniteColimits U]
    (n : ℕ) (h : ∀ A : B, Injective A → IsZero ((higher F (n+1)).obj (U.obj A))) :
    Step (U ⋙ higher F n) (U ⋙ higher F (n+1)) where
  δ s := nextMap F (s.map_of_exact U) n
  natural s t p := nextMap_nat F (s.map_of_exact U) (t.map_of_exact U) (U.mapShortComplex.map p) n
  cok {S} s i := nextMap_cok F (s.map_of_exact U) n (h S.X₂ i)
end

open GeoVolumeTwo.Etale.Coefficients
section
variable (R : Type u) [CommRing R] (X : Scheme.{u})

abbrev comparisonAt (n : ℕ) :=
  Derived.H (ModuleCat.{u} R) X n ⋙ underlying R ≅
    Coefficients.drop R X ⋙ Derived.H AddCommGrpCat.{u} X n
end

section
variable (X : Scheme.{u}) (l : ℕ) [Fact l.Prime]
local notation "𝕂ₗ" => cyclicCoefficients X l
local notation "D" => ModSheaf X 𝕂ₗ
local notation "U" => Coefficients.drop 𝕂ₗ X
variable [∀ Y : Scheme.{u}, EnoughInjectives (ModSheaf Y (cyclicCoefficients X l))]

/-- Once the degree-one identification has been fixed, dimension shifting
determines the comparison in degree two compatibly with every boundary. -/
lemma withDegreeOne (base : Comparison X l) (hbase : Standard X l base) (i : comparisonAt 𝕂ₗ X 1) :
    ∃ a : Comparison X l, Standard X l a ∧ Connects X l a ∧ a 1 = i := by
  let F := sections (ModuleCat.{u} 𝕂ₗ) X
  let G := sections AddCommGrpCat.{u} X
  let d := (derivedStep F 1).post (underlying 𝕂ₗ)
  let e := restrictedStep G U 1 (fun A _ => EtaForget.sectionsAcyclic 𝕂ₗ A 2 (by decide))
  obtain ⟨b,hb⟩ := d.transfer e i
  let a : Comparison X l
    | 1 => i
    | 2 => b
    | n => base n
  refine ⟨a, ⟨hbase.1, scalar X l a⟩, ?_, rfl⟩
  intro S s
  exact ⟨s.map_of_exact U,hb s⟩
end

section
variable (X : Scheme.{u}) (l : ℕ) [Fact l.Prime]
local notation "𝕂ₗ" => cyclicCoefficients X l
local notation "D" => ModSheaf X 𝕂ₗ
local notation "U" => Coefficients.drop 𝕂ₗ X
variable [∀ Y : Scheme.{u}, EnoughInjectives (ModSheaf Y (cyclicCoefficients X l))]

lemma transportBoundary (c : Comparison X l) (hc : Connects X l c)
    {A L : D} {B N : AbSheaf X} (j : (U).obj A ≅ B) (k : (U).obj L ≅ N)
    {f : A ⟶ L} {g : L ⟶ A} {e : f ≫ g = 0} (h : (ShortComplex.mk f g e).ShortExact)
    {v : B ⟶ N} {w : N ⟶ B} {hw : v ≫ w = 0} (h' : (ShortComplex.mk v w hw).ShortExact)
    (hf : (U).map f ≫ k.hom = j.hom ≫ v) (hg : (U).map g ≫ j.hom = k.hom ≫ w) :
    (underlying 𝕂ₗ).map (nextMap (sections (ModuleCat.{u} 𝕂ₗ) X) h 1) ≫
        (transport X l c j 2).hom =
      (transport X l c j 1).hom ≫ Cyclic.delta h' := by
  obtain ⟨hu,eq⟩ := hc _ h
  let p : (ShortComplex.mk f g e).map U ⟶ ShortComplex.mk v w hw :=
    ShortComplex.homMk j.hom k.hom j.hom hf.symm hg.symm
  let F := sections AddCommGrpCat.{u} X
  have hnat : (higher F 1).map j.hom ≫ Cyclic.delta h' =
      nextMap F hu 1 ≫ (higher F 2).map j.hom := nextMap_nat F hu h' p 1
  change (underlying 𝕂ₗ).map (nextMap (sections (ModuleCat.{u} 𝕂ₗ) X) h 1) ≫
    (c 2).hom.app A = (c 1).hom.app A ≫ nextMap F hu 1 at eq
  change _ ≫ (c 2).hom.app A ≫ (higher F 2).map j.hom =
    ((c 1).hom.app A ≫ (higher F 1).map j.hom) ≫ _
  rw [← Category.assoc, eq, Category.assoc, ← hnat, Category.assoc]
end

section
variable (X : Scheme.{u}) (l : ℕ) [Fact l.Prime]
local notation "𝕂ₗ" => cyclicCoefficients X l
local notation "D" => ModSheaf X 𝕂ₗ
local notation "U" => Coefficients.drop 𝕂ₗ X
variable [∀ Y : Scheme.{u}, EnoughInjectives (ModSheaf Y (cyclicCoefficients X l))]
  [EnoughInjectives (ModuleCat.{u} (cyclicCoefficients X l))]
  [m₀ : MonoidalPreadditive (ModSheaf X (cyclicCoefficients X l))]
  [h₀ : HasCoproducts.{0} (ModSheaf X (cyclicCoefficients X l))]

/-- Use the torsor normalization in degree one and extend it across
the connecting maps in degree two, before choosing any torsor. -/
lemma comparisonExists (t : Data X l) :
    ∃ c : Comparison X l, Standard X l c ∧ Connects X l c ∧
      ∀ (A : D) {B : AbSheaf X} (j : (U).obj A ≅ B), Matches X l c t A j := by
  letI := t.add
  obtain ⟨i,hi⟩ := MiddleHOne.result X 𝕂ₗ t.S t.T t.adj t.e t.s t.w
    t.laws.1 t.laws.2.1 t.laws.2.2
  obtain ⟨c,hc,hδ,he⟩ := withDegreeOne X l (canonical X l) (canonical_standard X l) i
  subst i
  refine ⟨c,hc,hδ,?_⟩
  intro A B j T ι V hv s
  obtain ⟨x,hx,a,hd,ha⟩ := MiddleNerve.represent 𝕂ₗ V hv j T s
  exact ⟨x,hx,a,ha,hd,hi A B j T V hv s x hx a hd ha⟩

/-- The comparison equation for a tensor-valued cup before applying
the left unitor. Keep the two input morphisms and the degrees explicit. -/
def tensorValue (t : Data X l) (A : D) (p q : ℕ)
    (f : generator 𝕂ₗ p ⟶ (RGamma (ModuleCat.{u} 𝕂ₗ) X).obj (gen D 0))
    (g : generator 𝕂ₗ q ⟶ (RGamma (ModuleCat.{u} 𝕂ₗ) X).obj ((singleFunctor D 0).obj A))
    (z : (Derived.H (ModuleCat.{u} 𝕂ₗ) X (p+q)).obj ((𝟙_ D) ⊗ A)) : Prop :=
  letI := t.add
  let Z := t.T.derived.obj (gen D 0, (singleFunctor D 0).obj A)
  ((Cup.H 𝕂ₗ (↑(p+q) : ℤ)).map
    ((RGamma (ModuleCat.{u} 𝕂ₗ) X).map (targetMap t.T (𝟙_ D) A 0 0 0 rfl))).hom z =
  Classes.recast 𝕂ₗ (Nat.cast_add (R := ℤ) p q)
    (K := (RGamma (ModuleCat.{u} 𝕂ₗ) X).obj Z)
    (evalPlus 𝕂ₗ (p+q : ℤ) (K := (RGamma (ModuleCat.{u} 𝕂ₗ) X).obj Z)
      (cupHom 𝕂ₗ t.S (pair t.adj t.e t.adj.counit t.adj.counit) p q f g))

/-- Specialize the pairing to the two global representatives. -/
lemma cupClasses
    (d : rootsDescent.{u}) (c : Comparison X l)
    (t : Data X l) (i : (U).obj (𝟙_ D) ≅ Λ X l)
    (A : D) (j : (U).obj A ≅ rootsSheaf d X l) (m : Pairing X l d)
    (hm : IsCup X l d c t i A j m)
    (a : Class 𝕂ₗ (𝟙_ D) 1) (a' : Class 𝕂ₗ A 1) :
    letI := t.add
    ∃ z, tensorValue X l t A 1 1 (globalHom 𝕂ₗ t.adj t.s a) (globalHom 𝕂ₗ t.adj t.s a') z ∧
    m 1 1 ((transport X l c i 1).hom (globalClass 𝕂ₗ t.adj t.s a))
      ((transport X l c j 1).hom (globalClass 𝕂ₗ t.adj t.s a')) =
      (transport X l c j 2).hom (((Derived.H (ModuleCat.{u} 𝕂ₗ) X 2).map (λ_ A).hom).hom z) := by
  letI := t.add
  exact hm.2 1 1 (globalHom 𝕂ₗ t.adj t.s a) (globalHom 𝕂ₗ t.adj t.s a')

/-- Compute the image of this tensor value from the lift on the nerve. -/
lemma liftValue
    (t : Data X l) (A : D)
    {L : D}
    {f : A ⟶ L} {g : L ⟶ A} {e : f ≫ g = 0} (h : (ShortComplex.mk f g e).ShortExact)
    {ι : Type u} (V : ι → Over (topObj X)) (hv : Cech.Covers V)
    (x : (P 𝕂ₗ V).X 1 ⟶ 𝟙_ D) (y : (P 𝕂ₗ V).X 1 ⟶ A)
    (hx : Closed (P 𝕂ₗ V) 1 x) (hy : Closed (P 𝕂ₗ V) 1 y)
    (a : Class 𝕂ₗ (𝟙_ D) 1) (a' : Class 𝕂ₗ A 1)
    (ha : CechCup.Represents 𝕂ₗ V 1 x hx a) (ha' : CechCup.Represents 𝕂ₗ V 1 y hy a')
    (u : (P 𝕂ₗ V).X 1 ⟶ L) (hu : u ≫ g = y)
    (hd : (P 𝕂ₗ V).d 2 1 ≫ u = (aw 𝕂ₗ V 1 1 2 rfl x y ≫ (λ_ A).hom) ≫ f)
    (z : (Derived.H (ModuleCat.{u} 𝕂ₗ) X (1+1)).obj ((𝟙_ D) ⊗ A)) :
    letI := t.add
    tensorValue X l t A 1 1 (globalHom 𝕂ₗ t.adj t.s a) (globalHom 𝕂ₗ t.adj t.s a') z →
      ((Derived.H (ModuleCat.{u} 𝕂ₗ) X 2).map (λ_ A).hom).hom z =
        (nextMap (sections (ModuleCat.{u} 𝕂ₗ) X) h 1).hom (globalClass 𝕂ₗ t.adj t.s a') := by
  letI := t.add
  exact EtaMiddleRoof.result X 𝕂ₗ t.S t.T t.adj t.e t.s t.w
    t.laws.1 t.laws.2.1 t.laws.2.2 (MiddleHOne.terminal X) V hv
    A L f g e h x y hx hy a a' ha ha' u hu hd z

/-- Evaluate the cup on a pair of cochains whose Alexander–Whitney
product is the differential of a lift through the module extension. -/
lemma cupOfLift (d : rootsDescent.{u}) (c : Comparison X l) (hc : Connects X l c)
    (t : Data X l) (i : (U).obj (𝟙_ D) ≅ Λ X l)
    (A : D) (j : (U).obj A ≅ rootsSheaf d X l) (m : Pairing X l d)
    (hm : IsCup X l d c t i A j m)
    {L : D} {N : AbSheaf X} (k : (U).obj L ≅ N)
    {f : A ⟶ L} {g : L ⟶ A} {e : f ≫ g = 0} (h : (ShortComplex.mk f g e).ShortExact)
    {v : rootsSheaf d X l ⟶ N} {w : N ⟶ rootsSheaf d X l} {hw : v ≫ w = 0}
    (h' : (ShortComplex.mk v w hw).ShortExact)
    (hf : (U).map f ≫ k.hom = j.hom ≫ v) (hg : (U).map g ≫ j.hom = k.hom ≫ w)
    {ι : Type u} (V : ι → Over (topObj X)) (hv : Cech.Covers V)
    (x : (P 𝕂ₗ V).X 1 ⟶ 𝟙_ D) (y : (P 𝕂ₗ V).X 1 ⟶ A)
    (hx : Closed (P 𝕂ₗ V) 1 x) (hy : Closed (P 𝕂ₗ V) 1 y)
    (a : Class 𝕂ₗ (𝟙_ D) 1) (a' : Class 𝕂ₗ A 1)
    (ha : CechCup.Represents 𝕂ₗ V 1 x hx a) (ha' : CechCup.Represents 𝕂ₗ V 1 y hy a')
    (u : (P 𝕂ₗ V).X 1 ⟶ L) (hu : u ≫ g = y)
    (hd : (P 𝕂ₗ V).d 2 1 ≫ u = (aw 𝕂ₗ V 1 1 2 rfl x y ≫ (λ_ A).hom) ≫ f) :
    letI := t.add
    m 1 1 ((transport X l c i 1).hom (globalClass 𝕂ₗ t.adj t.s a))
      ((transport X l c j 1).hom (globalClass 𝕂ₗ t.adj t.s a')) =
      Cyclic.delta h' ((transport X l c j 1).hom (globalClass 𝕂ₗ t.adj t.s a')) := by
  letI := t.add
  obtain ⟨z,hz,hmz⟩ := cupClasses X l d c t i A j m hm a a'
  have he := liftValue X l t A h V hv x y hx hy a a' ha ha' u hu hd z hz
  exact hmz.trans ((congrArg (fun z => (transport X l c j 2).hom z) he).trans
    (ConcreteCategory.congr_hom (transportBoundary X l c hc j k h h' hf hg)
      (globalClass 𝕂ₗ t.adj t.s a')))

/-- The extension is fixed before choosing the second input. On a common
trivializing cover both classes have the oriented section differences. -/
lemma onRealization (d : rootsDescent.{u}) (c : continuousChange.{u})
    {K : Type u} [Field K] [IsAlgClosed K] (p : X ⟶ Spec (.of K))
    [IsProper p] [Smooth p] [ConnectedSpace X] (hdim : topologicalKrullDim X = 1)
    (hl : IsUnit (l : K)) (α : Comparison X l) (hc : Connects X l α)
    (t : Data X l) (i : (U).obj (𝟙_ D) ≅ Λ X l) (hi : UnitIdentification X l i)
    (A : D) (j : (U).obj A ≅ rootsSheaf d X l) (m : Pairing X l d)
    (h₁ : Matches X l α t _ i) (h₂ : Matches X l α t A j) (hm : IsCup X l d α t i A j m)
    (a : H1 (Λ X l)) (T : Torsor (Λ X l)) (hT : HasClass T a)
    (Y : X.Etale) (r : GroupOf X l → (Y ⟶ Y)) (hr : Cyclic.Realizes T Y r)
    (hy : Cyclic.Conclusion d c Y r) :
    Function.Surjective (m 1 1 a) ∧
    let M := (Transfer.F c Y.hom).obj (rootsSheaf d Y.left l)
    let B := rootsSheaf d X l
    ∃ (σ : M ⟶ M) (b : M ⟶ B) (N : AbSheaf X) (π : M ⟶ N)
      (v : B ⟶ N) (w : N ⟶ B) (hw : v ≫ w = 0)
      (h : (ShortComplex.mk v w hw).ShortExact),
      (∀ (W : X.Etale) (x : Roots l (pullback W.hom Y.hom)),
        (show Roots l (pullback W.hom Y.hom) from σ.hom.app (op W) x) =
          resRoot l (pullback.map W.hom Y.hom W.hom Y.hom (𝟙 _) (r (Multiplicative.ofAdd (-1))).left
            (𝟙 _) (by simp) (by simp)) x) ∧
      Transfer.SheetSum d c Y.hom l b ∧
      Epi π ∧ (∃ e, (ShortComplex.mk (power (σ - 𝟙 M) 2) π e).Exact) ∧
      (σ - 𝟙 M) ≫ π = b ≫ v ∧ π ≫ w = b ∧
      (∃ (L : D) (f : A ⟶ L) (g : L ⟶ A) (e : f ≫ g = 0) (k : (U).obj L ≅ N),
        (ShortComplex.mk f g e).ShortExact ∧
        (U).map f ≫ k.hom = j.hom ≫ v ∧ (U).map g ≫ j.hom = k.hom ≫ w) ∧
      ∀ y : H1 B, m 1 1 a y = Cyclic.delta h y := by
  letI := t.add
  obtain ⟨σ,b,N,π,v,w,hw,h',hσ,hs,ep,ex,ht,hp,⟨L,f,g,e,k,h,hf,hg⟩,onto⟩ :=
    cyclicExtension X l d c A j Y r hy
  have eq : ∀ y : H1 (rootsSheaf d X l), m 1 1 a y = Cyclic.delta h' y := by
    intro y
    obtain ⟨cl,sur,_,_,_,_,he⟩ := EtaTorsorCoh.classification X
    obtain ⟨Q,rfl⟩ := sur _ y
    obtain ⟨ι,V,hv,⟨s⟩,⟨s'⟩⟩ := MiddleNerve.commonCover T Q
    obtain ⟨x,hx,a₁,ha₁,dx,cx⟩ := h₁ T V hv s
    obtain ⟨z,hz,a₂,ha₂,dz,cz⟩ := h₂ Q V hv s'
    have ex₁ := ((he _ T V hv s _).mp cx).trans ((he _ T V hv s _).mp (hT V hv s)).symm
    have ex₂ := (he _ Q V hv s' _).mp cz
    obtain ⟨u,hu,hd⟩ := EtaMiddleSheetLift.result d c p hdim l hl T Y r hr
      σ b N π v w hw h' hσ hs ep ex ht hp A L i j k hi f g e h hf hg
      Q V hv s s' x z hx hz dx dz
    have hcup := cupOfLift X l d α hc t i A j m hm k h h' hf hg
      V hv x z hx hz a₁ a₂ ha₁ ha₂ u hu hd
    exact (congrArg₂ (m 1 1) ex₁.symm ex₂.symm).trans
      (hcup.trans (congrArg (fun z => Cyclic.delta h' z) ex₂))
  refine ⟨?_,σ,b,N,π,v,w,hw,h',hσ,hs,ep,ex,ht,hp,⟨L,f,g,e,k,h,hf,hg⟩,eq⟩
  intro z
  obtain ⟨y,hy⟩ := onto z
  exact ⟨y,(eq y).trans hy⟩
end

/-- Transport the full cup and identify its middle map with the
surjective boundary of the cyclic quotient by the square of the shift
difference. The argument includes the prime two. -/
theorem result : Specs.GeoVolumeTwo.EtaMiddle.result.{u} := by
  intro d c K _ _ X p _ _ _ hdim l _ hl
  obtain ⟨r₀,r₁,m₀,h₀,S,T,ad,adj,e,s,w,laws⟩ :=
    EtaCup.cupExists X (cyclicCoefficients X l)
  let t : Data X l := ⟨S,T,ad,adj,e,s,w,laws⟩
  obtain ⟨α,hα,hc,hmatch⟩ := comparisonExists X l t
  obtain ⟨i,hi⟩ := unitExists X l
  obtain ⟨A,⟨j⟩⟩ := twistExists X l d
  obtain ⟨m,hm⟩ := existsPairing X l EtaCup.vectorEvaluation
    (EtaCechCup.cechCup.2 X (cyclicCoefficients X l)) d α t i A j
  have h₁ := hmatch _ i
  have h₂ := hmatch A j
  have hb := EtaCyclicBoundary.result d c p hdim l (Fact.out : l.Prime) hl
  have aux := onRealization X l d c p hdim hl α hc t i hi A j m h₁ h₂ hm
  refine ⟨r₀,r₁,m₀,h₀,α,t,i,A,j,m,hα,hc,hi,h₁,h₂,hm,?_,?_⟩
  · intro a ha P hP Y r hr
    exact (aux a P hP Y r hr (((hb a ha).2 P hP).2 Y r hr)).2
  · intro a ha
    obtain ⟨P,hP⟩ := (hb a ha).1
    obtain ⟨Y,r,hr⟩ := ((hb a ha).2 P hP).1
    exact (aux a P hP Y r hr (((hb a ha).2 P hP).2 Y r hr)).1

end GeoVolumeTwo.EtaMiddle
