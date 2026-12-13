import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.Category.ModuleCat.Projective
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ModuleShiftGeneration
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.CategoryTheory.Abelian.DiagramLemmas.Four
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Homology.HomologicalComplexLimits

/-!
# Generation of the unbounded derived category of modules

We follow the construction of Stacks, Tag 09SM, Lemma 13.37.3.
Using K-projective models for the stages lets us index the cells by actual
chain maps and construct just the coproducts needed for the telescope.
-/

open CategoryTheory Category Limits Pretriangulated ComposableArrows DerivedCategory
universe u v
noncomputable section
namespace GeoVolumeTwo.ModuleShiftGeneration
set_option linter.unusedSectionVars false
attribute [local instance] HasDerivedCategory.standard

section
variable {C D : Type*} [Category* C] [Category* D] {F G : C ⥤ D} (η : F ⟶ G)

lemma transfer {X Y : C} (e : X ≅ Y) (h : IsIso (η.app X)) : IsIso (η.app Y) := by
  rw [← show F.map e.inv ≫ η.app X ≫ G.map e.hom = η.app Y by
    rw [η.naturality_assoc, ← G.map_comp, e.inv_hom_id, G.map_id, comp_id]]
  infer_instance

variable [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

def Good (X : C) : Prop := ∀ n : ℤ, IsIso (η.app (X⟦n⟧))

lemma good_app {X : C} (h : Good η X) : IsIso (η.app X) :=
  transfer η ((shiftFunctorZero C ℤ).app X) (h 0)

lemma good_shift {X : C} (h : Good η X) (n : ℤ) : Good η (X⟦n⟧) :=
  fun m => transfer η ((shiftFunctorAdd C n m).app X) (h _)

variable [Abelian D]

/-- The last arrow comes from rotating twice. All four arrows lie in the source
category, so ordinary naturality applies even to the connecting map. -/
def row (L : C ⥤ D) (T : Triangle C) : ComposableArrows D 4 :=
  mk₄ (L.map T.mor₁) (L.map T.mor₂) (L.map T.mor₃) (L.map T.rotate.rotate.mor₂)

lemma row_exact (L : C ⥤ D) [L.IsHomological] (T : Triangle C) (ht : T ∈ distTriang C) :
    (row L T).Exact :=
  exact_of_δ₀ (L.map_distinguished_exact T ht).exact_toComposableArrows
    (exact_of_δ₀ (L.map_distinguished_exact T.rotate
      (rot_of_distTriang _ ht)).exact_toComposableArrows
      (L.map_distinguished_exact T.rotate.rotate
        (rot_of_distTriang _ (rot_of_distTriang _ ht))).exact_toComposableArrows)

lemma five [F.IsHomological] [G.IsHomological] (T : Triangle C) (ht : T ∈ distTriang C)
    (a : IsIso (η.app T.obj₁)) (b : IsIso (η.app T.obj₂))
    (a' : IsIso (η.app (T.obj₁⟦(1 : ℤ)⟧))) (b' : IsIso (η.app (T.obj₂⟦(1 : ℤ)⟧))) :
    IsIso (η.app T.obj₃) := by
  let φ : row F T ⟶ row G T := homMk₄ (η.app _) (η.app _) (η.app _) (η.app _) (η.app _)
    (η.naturality T.mor₁) (η.naturality T.mor₂) (η.naturality T.mor₃)
    (η.naturality T.rotate.rotate.mor₂)
  exact Abelian.isIso_of_epi_of_isIso_of_isIso_of_mono (row_exact F T ht)
    (row_exact G T ht) φ (show Epi (η.app T.obj₁) from inferInstance) b a'
      (show Mono (η.app (T.obj₂⟦(1 : ℤ)⟧)) from inferInstance)
end

section
variable {C D : Type*} [Category* C] [Category* D] {F G : C ⥤ D} (η : F ⟶ G)
open Functor

lemma onColimit {J : Type*} [Category* J] {K : J ⥤ C} {c : Cocone K}
    [PreservesColimit K F] [PreservesColimit K G] (hc : IsColimit c)
    (h : ∀ j, IsIso (η.app (K.obj j))) : IsIso (η.app c.pt) := by
  let e : K ⋙ F ≅ K ⋙ G := NatIso.ofComponents (fun j => asIso (η.app (K.obj j)))
    (fun f => η.naturality (K.map f))
  let a := isColimitOfPreserves F hc
  let b := isColimitOfPreserves G hc
  have eq : η.app c.pt = (a.coconePointsIsoOfNatIso b e).hom := by
    apply a.hom_ext
    intro j
    rw [IsColimit.comp_coconePointsIsoOfNatIso_hom]
    exact η.naturality _
  rw [eq]
  infer_instance

variable [HasShift C ℤ]

lemma good_sum {J : Type*} [PreservesColimitsOfShape (Discrete J) F]
    [PreservesColimitsOfShape (Discrete J) G] {X : J → C} {c : Cofan X}
    (hc : IsColimit c) (h : ∀ j, Good η (X j)) : Good η c.pt :=
  fun n => onColimit η (isColimitOfPreserves (shiftFunctor C n) hc) (fun j => h j.as n)
end

variable {A B : Type u} [CommRing A] [CommRing B]
abbrev Ch (A : Type u) [CommRing A] := CochainComplex (ModuleCat.{u} A) ℤ
abbrev DA (A : Type u) [CommRing A] := DerivedCategory (ModuleCat.{u} A)
abbrev S (A : Type u) [CommRing A] (n : ℤ) : Ch A :=
  (HomologicalComplex.single (ModuleCat.{u} A) (.up ℤ) n).obj (ModuleCat.of A A)

section
variable {F G : DA A ⥤ DA B} (η : F ⟶ G)
    [F.CommShift ℤ] [G.CommShift ℤ] [F.Additive] [G.Additive]
    [F.IsTriangulated] [G.IsTriangulated]

lemma good_single (h : ∀ j, IsIso (η.app (Q.obj (S A j)))) (j : ℤ) :
    Good η (Q.obj (S A j)) := fun n =>
  transfer η (((singleFunctors (ModuleCat.{u} A)).shiftIso n (j-n) j
    (by omega)).symm.app (ModuleCat.of A A)) (h _)

lemma good_cone (T : Triangle (DA A)) (ht : T ∈ distTriang _)
    (a : Good η T.obj₁) (b : Good η T.obj₂) : Good η T.obj₃ := by
  intro n
  rw [DerivedCategory.isIso_iff]
  intro i
  let H := homologyFunctor (ModuleCat.{u} B) i
  exact five (Functor.whiskerRight η H) _ (Triangle.shift_distinguished _ ht n)
    (@Functor.map_isIso _ _ _ _ _ _ H _ (a n)) (@Functor.map_isIso _ _ _ _ _ _ H _ (b n))
    (@Functor.map_isIso _ _ _ _ _ _ H _ (good_shift η a n 1))
    (@Functor.map_isIso _ _ _ _ _ _ H _ (good_shift η b n 1))
end

open HomologicalComplex (eval comp_f)
section
variable {J : Type v} [HasColimitsOfShape (Discrete J) (ModuleCat.{u} A)] (X : J → Ch A)
abbrev inc (j : J) := Sigma.ι X j

abbrev componentSum (i : ℤ) : Cofan (fun j => (X j).X i) :=
  Cofan.mk ((∐ X).X i) (fun j => (inc X j).f i)

def componentColimit (i : ℤ) : IsColimit (componentSum X i) :=
  Cofan.isColimitMapCoconeEquiv (eval _ _ i) X _ (isColimitOfPreserves (eval _ _ i) (colimit.isColimit (Discrete.functor X)))

/-- Assemble homotopies on the summands using the coproduct in each degree. -/
def sumHomotopy {Y : Ch A} (f g : ∐ X ⟶ Y)
    (h : ∀ j, Homotopy (inc X j ≫ f) (inc X j ≫ g)) : Homotopy f g where
  hom i k := Cofan.IsColimit.desc (componentColimit X i) (fun j => (h j).hom i k)
  zero i k w := by
    apply Cofan.IsColimit.hom_ext (componentColimit X i)
    intro j
    rw [Cofan.IsColimit.fac, (h j).zero _ _ w, comp_zero]
  comm i := by
    apply Cofan.IsColimit.hom_ext (componentColimit X i)
    intro j
    have he (l k : ℤ) : (inc X j).f l ≫ Cofan.IsColimit.desc (componentColimit X l)
        (fun a => (h a).hom l k) = (h j).hom l k :=
      Cofan.IsColimit.fac (componentColimit X l) (fun a => (h a).hom l k) j
    change (inc X j).f i ≫ _ = (inc X j).f i ≫ _
    rw [Preadditive.comp_add, Preadditive.comp_add, ← dNext_comp_left,
      ← prevD_comp_left]
    simp only [he, ← comp_f, (h j).comm i]

lemma kpSum [∀ j, (X j).IsKProjective] : (∐ X).IsKProjective where
  nonempty_homotopy_zero f h := ⟨sumHomotopy X f 0 fun j => by
    rw [comp_zero]
    exact CochainComplex.IsKProjective.homotopyZero _ h⟩
end

lemma represent {X Y : Ch A} [X.IsKProjective] (f : Q.obj X ⟶ Q.obj Y) :
    ∃ g : X ⟶ Y, Q.map g = f := by
  let e := quotientCompQhIso (ModuleCat.{u} A)
  obtain ⟨a, ha⟩ := (CochainComplex.IsKProjective.Qh_map_bijective X _).surjective
    (e.hom.app X ≫ f ≫ e.inv.app Y)
  obtain ⟨g, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective a
  exact ⟨g, by rw [← cancel_epi (e.hom.app X), ← e.hom.naturality]
               simp [ha]⟩

def homotopy {X Y : Ch A} [X.IsKProjective] (f g : X ⟶ Y) (h : Q.map f = Q.map g) :
    Homotopy f g := by
  apply HomotopyCategory.homotopyOfEq
  apply (CochainComplex.IsKProjective.Qh_map_bijective X _).injective
  rw [← cancel_mono ((quotientCompQhIso _).hom.app Y), quotientCompQhIso_hom_naturality,
    quotientCompQhIso_hom_naturality, h]

instance kpSingle (n : ℤ) : (S A n).IsKProjective :=
  CochainComplex.isKProjective_of_projective _ n

section
variable {J : Type v} [HasColimitsOfShape (Discrete J) (ModuleCat.{u} A)] (X : J → Ch A) [∀ j, (X j).IsKProjective]

abbrev qSum := Cofan.mk (Q.obj (∐ X)) (fun j => Q.map (inc X j))

lemma qExt {Y : DA A} (f g : Q.obj (∐ X) ⟶ Y)
    (h : ∀ j, Q.map (inc X j) ≫ f = Q.map (inc X j) ≫ g) : f = g := by
  let e := Q.objObjPreimageIso Y
  let := kpSum X
  obtain ⟨a, ha⟩ := represent (f ≫ e.inv)
  obtain ⟨b, hb⟩ := represent (g ≫ e.inv)
  rw [← cancel_mono e.inv, ← ha, ← hb]
  exact Q_map_eq_of_homotopy _ (sumHomotopy X a b fun j => homotopy _ _ (by
    rw [Functor.map_comp, Functor.map_comp, ha, hb, ← assoc, h, assoc]))

/-- The degreewise sum of K-projectives is still a coproduct after localization. -/
def qColimit : IsColimit (qSum X) := by
  have lift (s : Cofan (fun j => Q.obj (X j))) :
      ∃ f : Q.obj (∐ X) ⟶ s.pt, ∀ j, Q.map (inc X j) ≫ f = s.inj j := by
    let e := Q.objObjPreimageIso s.pt
    choose a ha using fun j => represent (s.inj j ≫ e.inv)
    refine ⟨Q.map (Sigma.desc a) ≫ e.hom, fun j => ?_⟩
    rw [← assoc, ← Functor.map_comp, Sigma.ι_comp_desc, ha, assoc, e.inv_hom_id, comp_id]
  exact Cofan.IsColimit.mk _ (fun s => (lift s).choose) (fun s => (lift s).choose_spec)
    (fun s f hf => qExt X _ _ fun j => (hf j).trans ((lift s).choose_spec j).symm)
end


lemma kpCone {X Y : Ch A} [X.IsKProjective] [Y.IsKProjective] (f : X ⟶ Y) :
    (CochainComplex.mappingCone f).IsKProjective :=
  (CochainComplex.isKProjective_iff_leftOrthogonal _).mpr
    (ObjectProperty.ext_of_isTriangulatedClosed₃ _ _
      (HomotopyCategory.mappingCone_triangleh_distinguished f)
      (CochainComplex.IsKProjective.leftOrthogonal X)
      (CochainComplex.IsKProjective.leftOrthogonal Y))

lemma eventually_fixed {M : ℕ → ModuleCat.{u} A} {c : Cofan M} (hc : IsColimit c)
    (p : ℕ → (c.pt ⟶ c.pt)) (hp : ∀ i n, i < n → c.inj i ≫ p n = c.inj i)
    (x : c.pt) : ∃ k, ∀ n ≥ k, p n x = x := by
  let t := ModuleCat.coproductCoconeIsColimit M
  let e := t.coconePointUniqueUpToIso hc
  obtain ⟨y, rfl⟩ := (ModuleCat.epi_iff_surjective e.hom).mp inferInstance x
  change DirectSum ℕ (fun i => M i) at y
  let l : (DirectSum ℕ (fun i => M i)) →ₗ[A] c.pt := e.hom.hom
  change ∃ k, ∀ n ≥ k, (p n).hom (l y) = l y
  induction y using DirectSum.induction_on with
  | zero => exact ⟨0, fun n _ => by simp⟩
  | of i y =>
    refine ⟨i+1, fun n hn => ?_⟩
    have h : (ModuleCat.coproductCocone M).inj i ≫ e.hom = c.inj i :=
      t.comp_coconePointUniqueUpToIso_hom hc ⟨i⟩
    have eq := hp i n hn
    rw [← h, assoc] at eq
    exact ConcreteCategory.congr_hom eq y
  | add x y hx hy =>
    obtain ⟨i, hi⟩ := hx
    obtain ⟨j, hj⟩ := hy
    exact ⟨max i j, fun n hn => by
      rw [map_add, map_add, hi n (le_of_max_le_left hn), hj n (le_of_max_le_right hn)]⟩

def cut (X : ℕ → Ch A) (n : ℕ) : ∐ X ⟶ ∐ X :=
  Sigma.desc fun i => if i < n then inc X i else 0

@[simp] lemma inc_cut (X : ℕ → Ch A) (i n : ℕ) :
    inc X i ≫ cut X n = if i < n then inc X i else 0 :=
  Sigma.ι_comp_desc _ i

/-- A map from a single free module has a representative supported in a finite
initial segment, since it is determined by the image of one element. -/
lemma compact (X : ℕ → Ch A) {j : ℤ} (a : Q.obj (S A j) ⟶ Q.obj (∐ X)) :
    ∃ n, a ≫ Q.map (cut X n) = a := by
  obtain ⟨f, rfl⟩ := represent a
  let e := HomologicalComplex.singleObjXSelf (.up ℤ) j (ModuleCat.of A A)
  have hp (i n : ℕ) (h : i < n) :
      (componentSum X j).inj i ≫ (cut X n).f j = (componentSum X j).inj i := by
    change (inc X i).f j ≫ _ = (inc X i).f j
    rw [← comp_f, inc_cut, ite_eq_left h]
  obtain ⟨n,hn⟩ := eventually_fixed (componentColimit X j) _ hp ((e.inv ≫ f.f j) (1 : A))
  refine ⟨n, ?_⟩
  rw [← Functor.map_comp]
  congr 1
  apply HomologicalComplex.from_single_hom_ext
  rw [← cancel_epi e.inv, comp_f, ← assoc]
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  exact hn n le_rfl

abbrev U (A : Type u) [CommRing A] (j : ℤ) := Q.obj (S A j)
def Detect {X Y : DA A} (f : X ⟶ Y) : Prop :=
  ∀ (j : ℤ) (a : U A j ⟶ X), a ≫ f = 0 → a = 0

lemma detect_shift {X Y : DA A} {f : X ⟶ Y} (h : Detect f) :
    Detect (f⟦(1 : ℤ)⟧') := by
  intro j a ha
  let e : (U A (1+j))⟦(1 : ℤ)⟧ ≅ U A j :=
    ((singleFunctors (ModuleCat.{u} A)).shiftIso 1 j (1+j) rfl).app _
  obtain ⟨b,hb⟩ := (shiftFunctor (DA A) (1 : ℤ)).map_surjective (e.hom ≫ a)
  have hz : b ≫ f = 0 := by
    apply (shiftFunctor (DA A) (1 : ℤ)).map_injective
    rw [Functor.map_comp, hb, assoc, ha, comp_zero, Functor.map_zero]
  rw [← cancel_epi e.hom, ← hb, h _ b hz, Functor.map_zero, comp_zero]

section
variable (X : ℕ → Ch A) [∀ n, (X n).IsKProjective]
abbrev Iq (n : ℕ) := Q.map (inc X n)
abbrev Pc (n : ℕ) := Q.map (cut X n)
@[reassoc] lemma iq_pc (i n : ℕ) :
    Iq X i ≫ Pc X n = if i < n then Iq X i else 0 := by
  unfold Iq Pc
  rw [← Functor.map_comp, inc_cut]
  split <;> simp

variable (d : ∀ n, Q.obj (X n) ⟶ Q.obj (X (n+1)))
def stepMap : Q.obj (∐ X) ⟶ Q.obj (∐ X) :=
  Cofan.IsColimit.desc (qColimit X) (fun n => d n ≫ Iq X (n+1))

@[reassoc] lemma iq_step (n : ℕ) : Iq X n ≫ stepMap X d = d n ≫ Iq X (n+1) :=
  Cofan.IsColimit.fac (qColimit X) (fun n => d n ≫ Iq X (n+1)) n

/-- An element fixed by the forward shift vanishes after every finite cutoff. -/
lemma telescope_detect : Detect (𝟙 _ - stepMap X d) := by
  intro j a ha
  rw [Preadditive.comp_sub, comp_id, sub_eq_zero] at ha
  obtain ⟨n, hn⟩ := compact X a
  suffices ∀ m, a ≫ Pc X m = 0 from hn.symm.trans (this n)
  intro m
  induction m with
  | zero =>
    have eq : Pc X 0 = 0 := qExt X _ _ (fun i => by
      change Iq X i ≫ _ = _
      rw [iq_pc, ite_eq_right (Nat.not_lt_zero _), comp_zero])
    rw [eq, comp_zero]
  | succ m ih =>
    have eq : stepMap X d ≫ Pc X (m+1) = Pc X m ≫ stepMap X d := by
      apply qExt X
      intro i
      change Iq X i ≫ _ = Iq X i ≫ _
      rw [iq_step_assoc, iq_pc, iq_pc_assoc]
      simp only [Nat.succ_lt_succ_iff]
      split
      · rw [iq_step]
      · rw [comp_zero, zero_comp]
    calc
      _ = (a ≫ stepMap X d) ≫ Pc X (m+1) := congrArg (· ≫ _) ha
      _ = 0 := by rw [assoc, eq, ← assoc, ih, zero_comp]

lemma factor_cut {Y : DA A} (b : Q.obj (∐ X) ⟶ Y)
    (hb : ∀ i, Iq X i ≫ b = d i ≫ Iq X (i+1) ≫ b) (n : ℕ) :
    ∃ t : Q.obj (∐ X) ⟶ Q.obj (X n), Pc X n ≫ b = t ≫ Iq X n ≫ b := by
  induction n with
  | zero =>
    refine ⟨0, qExt X _ _ fun i => ?_⟩
    change Iq X i ≫ _ = _
    rw [iq_pc_assoc, ite_eq_right (Nat.not_lt_zero _), zero_comp, zero_comp, comp_zero]
  | succ n ih =>
    obtain ⟨t, ht⟩ := ih
    let r (i : ℕ) : Q.obj (X i) ⟶ Q.obj (X (n+1)) :=
      if h : i = n then eqToHom (congrArg (fun j => Q.obj (X j)) h) ≫ d n
      else Iq X i ≫ t ≫ d n
    refine ⟨Cofan.IsColimit.desc (qColimit X) r, qExt X _ _ fun i => ?_⟩
    have hr : Iq X i ≫ Cofan.IsColimit.desc (qColimit X) r = r i :=
      Cofan.IsColimit.fac (qColimit X) r i
    change Iq X i ≫ _ = Iq X i ≫ _
    rw [iq_pc_assoc, reassoc_of% hr]
    by_cases h : i = n
    · subst i
      simpa [r] using hb n
    · have hi : i < n+1 ↔ i < n := by omega
      simp only [r, dite_eq_right h, assoc, ← hb n, ← ht, iq_pc_assoc, hi]

lemma factor_stage {Y : DA A} {b : Q.obj (∐ X) ⟶ Y}
    {c : Y ⟶ (Q.obj (∐ X))⟦(1 : ℤ)⟧}
    (ht : Triangle.mk (𝟙 _ - stepMap X d) b c ∈ distTriang _)
    (j : ℤ) (a : U A j ⟶ Y) : ∃ n, ∃ g : U A j ⟶ Q.obj (X n), a = g ≫ Iq X n ≫ b := by
  have h : (𝟙 _ - stepMap X d) ≫ b = 0 := comp_distTriang_mor_zero₁₂ _ ht
  rw [Preadditive.sub_comp, id_comp, sub_eq_zero] at h
  have hb (i : ℕ) : Iq X i ≫ b = d i ≫ Iq X (i+1) ≫ b := by
    exact (congrArg (Iq X i ≫ ·) h).trans (iq_step_assoc X d i b)
  have hz : a ≫ c = 0 := detect_shift (telescope_detect X d) _ _ (by
    rw [assoc, show c ≫ (𝟙 _ - stepMap X d)⟦(1 : ℤ)⟧' = 0 from
      comp_distTriang_mor_zero₃₁ _ ht, comp_zero])
  obtain ⟨f,hf⟩ := Triangle.coyoneda_exact₃ _ ht a hz
  change a = f ≫ b at hf
  obtain ⟨n,hn⟩ := compact X f
  obtain ⟨t,ht'⟩ := factor_cut X d b hb n
  refine ⟨n, f ≫ t, ?_⟩
  rw [hf, assoc, ← ht', ← assoc]
  exact congrArg (· ≫ b) hn.symm
end


/-- Every cycle defines a map from a single free module. A null homotopy
provides a preimage under the preceding differential. -/
lemma single_exact (K : Ch A) (j : ℤ) (h : ∀ a : U A j ⟶ Q.obj K, a = 0) :
    K.ExactAt j := by
  apply (ShortComplex.moduleCat_exact_iff (K.sc j)).mpr
  intro x hx
  change K.dFrom j x = 0 at hx
  let l : ModuleCat.of A A ⟶ K.X j :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton A (K.X j) x)
  have hl : l (1 : A) = x := one_smul A x
  have hl' (k : ℤ) (hk : (ComplexShape.up ℤ).Rel j k) : l ≫ K.d j k = 0 := by
    obtain rfl := (ComplexShape.up ℤ).next_eq' hk
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    exact (congrArg (fun z => K.dFrom j z) hl).trans hx
  let f : S A j ⟶ K := HomologicalComplex.mkHomFromSingle l hl'
  let H := homotopy f 0 (by rw [h (Q.map f), Functor.map_zero])
  let e := HomologicalComplex.singleObjXSelf (.up ℤ) j (ModuleCat.of A A)
  have he : e.hom ≫ l = H.hom j ((ComplexShape.up ℤ).prev j) ≫ K.dTo j := by
    have eq := H.comm j
    change f.f j = (S A j).d j _ ≫ _ + _ ≫ K.dTo j + (0 : S A j ⟶ K).f j at eq
    rw [show (S A j).d j ((ComplexShape.up ℤ).next j) = 0 from rfl, zero_comp,
      zero_add, HomologicalComplex.zero_f, add_zero] at eq
    exact (HomologicalComplex.mkHomFromSingle_f l hl').symm.trans eq
  have eq := congrArg (e.inv ≫ ·) he
  rw [Iso.inv_hom_id_assoc, ← assoc] at eq
  refine ⟨(e.inv ≫ H.hom j ((ComplexShape.up ℤ).prev j)) (1 : A), ?_⟩
  exact (ConcreteCategory.congr_hom eq.symm (1 : A)).trans hl

open ZeroObject
lemma single_zero (Y : DA A) (h : ∀ j (a : U A j ⟶ Y), a = 0) : IsZero Y := by
  let K := Q.objPreimage Y
  let e : Q.obj K ≅ Y := Q.objObjPreimageIso Y
  have hz (j : ℤ) : IsZero (K.homology j) :=
    (K.exactAt_iff_isZero_homology j).mp (single_exact K j fun a => by
      rw [← cancel_mono e.hom, h j (a ≫ e.hom), zero_comp])
  have : IsIso (0 : Q.obj K ⟶ (0 : DA A)) := by
    rw [DerivedCategory.isIso_iff]
    intro j
    exact ((hz j).of_iso ((homologyFunctorFactors _ j).app K)).isIso
      ((homologyFunctor _ j).map_isZero (isZero_zero _)) _
  exact (isZero_zero _).of_iso (e.symm ≪≫ asIso (0 : Q.obj K ⟶ (0 : DA A)))

lemma single_iso {X Y : DA A} (f : X ⟶ Y) (hi : Detect f)
    (hs : ∀ j (a : U A j ⟶ Y), ∃ b, a = b ≫ f) : IsIso f := by
  obtain ⟨Z,g,k,ht⟩ := distinguished_cocone_triangle f
  apply (Triangle.isZero₃_iff_isIso₁ _ ht).mp
  apply single_zero
  intro j a
  have ha : a ≫ k = 0 := detect_shift hi j _ (by
    rw [assoc, show k ≫ f⟦(1 : ℤ)⟧' = 0 from comp_distTriang_mor_zero₃₁ _ ht, comp_zero])
  obtain ⟨b,hb⟩ := Triangle.coyoneda_exact₃ _ ht a ha
  obtain ⟨c,hc⟩ := hs j b
  change a = b ≫ g at hb
  rw [hb, hc, assoc, show f ≫ g = 0 from comp_distTriang_mor_zero₁₂ _ ht, comp_zero]

section
variable {F G : DA A ⥤ DA B} (η : F ⟶ G)
    [F.CommShift ℤ] [G.CommShift ℤ] [F.Additive] [G.Additive]
    [F.IsTriangulated] [G.IsTriangulated]
    [∀ J : Type u, PreservesColimitsOfShape (Discrete J) F]
    [∀ J : Type u, PreservesColimitsOfShape (Discrete J) G]

/-- The first stage hits every class and each transition kills the kernel
on classes. Hence the comparison from the telescope is an isomorphism. -/
lemma telescope (X : ℕ → Ch A) [∀ n, (X n).IsKProjective]
    (hx : ∀ n, Good η (Q.obj (X n))) (Y : DA A)
    (p : ∀ n, Q.obj (X n) ⟶ Y) (d : ∀ n, Q.obj (X n) ⟶ Q.obj (X (n+1)))
    (hd : ∀ n, p n = d n ≫ p (n+1))
    (hs : ∀ j (a : U A j ⟶ Y), ∃ b, a = b ≫ p 0)
    (hk : ∀ n j (a : U A j ⟶ Q.obj (X n)), a ≫ p n = 0 → a ≫ d n = 0) :
    IsIso (η.app Y) := by
  let eqv := Discrete.equivalence (Equiv.ulift.{u,0} (α := ℕ))
  have : PreservesColimitsOfShape (Discrete ℕ) F := preservesColimitsOfShape_of_equiv eqv F
  have : PreservesColimitsOfShape (Discrete ℕ) G := preservesColimitsOfShape_of_equiv eqv G
  have hsum : Good η (Q.obj (∐ X)) := good_sum η (qColimit X) hx
  let r := Cofan.IsColimit.desc (qColimit X) p
  have hr (n : ℕ) : Iq X n ≫ r = p n := Cofan.IsColimit.fac (qColimit X) p n
  have hz : (𝟙 _ - stepMap X d) ≫ r = 0 := by
    rw [Preadditive.sub_comp, id_comp, sub_eq_zero]
    apply qExt X
    intro n
    change Iq X n ≫ _ = Iq X n ≫ _
    rw [iq_step_assoc, hr, hr, ← hd]
  obtain ⟨Z,b,c,ht⟩ := distinguished_cocone_triangle (𝟙 _ - stepMap X d)
  obtain ⟨f,hf⟩ := Triangle.yoneda_exact₂ _ ht r hz
  change r = b ≫ f at hf
  have fac (n : ℕ) : Iq X n ≫ b ≫ f = p n := by rw [← hf, hr]
  have hi : Detect f := by
    intro j a ha
    obtain ⟨n,g,hg⟩ := factor_stage X d ht j a
    rw [hg, assoc, assoc, fac] at ha
    have hb : (𝟙 _ - stepMap X d) ≫ b = 0 := comp_distTriang_mor_zero₁₂ _ ht
    rw [Preadditive.sub_comp, id_comp, sub_eq_zero] at hb
    rw [hg, hb, iq_step_assoc, ← assoc, hk n j g ha, zero_comp]
  have : IsIso f := single_iso f hi fun j a => by
    obtain ⟨g,hg⟩ := hs j a
    exact ⟨g ≫ Iq X 0 ≫ b, by rw [assoc, assoc, fac, hg]⟩
  exact transfer η (asIso f) (good_app η (good_cone η _ ht hsum hsum))

/-- A K-projective approximation to Y on which the comparison works in every shift. -/
structure Stage (Y : DA A) where
  X : Ch A
  kp : X.IsKProjective
  good : Good η (Q.obj X)
  p : Q.obj X ⟶ Y

variable (unitIso : ∀ j, IsIso (η.app (U A j)))

include unitIso in
lemma cover (K : Ch A) (P : ∀ j, (U A j ⟶ Q.obj K) → Prop) :
    ∃ s : Stage η (Q.obj K),
      (∀ j (a : U A j ⟶ Q.obj K), P j a → ∃ b, a = b ≫ s.p) ∧
      (∀ (Y : DA A) (f : Q.obj K ⟶ Y), (∀ j a, P j a → a ≫ f = 0) → s.p ≫ f = 0) := by
  let J := Σ j : ℤ, {g : S A j ⟶ K // P j (Q.map g)}
  let X (i : J) := S A i.1
  let g (i : J) : Q.obj (X i) ⟶ Q.obj K := Q.map i.2.val
  let p := Cofan.IsColimit.desc (qColimit X) g
  have hp (i : J) : Q.map (inc X i) ≫ p = g i := Cofan.IsColimit.fac (qColimit X) g i
  have good : Good η (Q.obj (∐ X)) :=
    good_sum η (qColimit X) fun i => good_single η unitIso i.1
  refine ⟨⟨∐ X, kpSum X, good, p⟩, ?_, ?_⟩
  · intro j a ha
    obtain ⟨u, rfl⟩ := represent a
    exact ⟨_, (hp ⟨j,u,ha⟩).symm⟩
  · intro Y f hf
    apply qExt X
    intro i
    change Q.map (inc X i) ≫ p ≫ f = _
    rw [← assoc, hp, comp_zero]
    exact hf _ _ i.2.property

include unitIso in
lemma advance {Y : DA A} (s : Stage η Y) :
    ∃ (t : Stage η Y) (d : Q.obj s.X ⟶ Q.obj t.X), s.p = d ≫ t.p ∧
      ∀ j (a : U A j ⟶ Q.obj s.X), a ≫ s.p = 0 → a ≫ d = 0 := by
  obtain ⟨r,hr,hr'⟩ := cover η unitIso s.X (fun _ a => a ≫ s.p = 0)
  have := r.kp
  have := s.kp
  obtain ⟨u,hu⟩ := represent r.p
  have ht := mappingCone_triangle_distinguished u
  have hz : Q.map u ≫ s.p = 0 := by
    rw [hu]
    exact hr' Y s.p (fun _ _ h => h)
  obtain ⟨p,hp⟩ := Triangle.yoneda_exact₂ _ ht s.p hz
  refine ⟨⟨_, kpCone u, good_cone η _ ht r.good s.good, p⟩, _, hp, ?_⟩
  intro j a ha
  obtain ⟨b,hb⟩ := hr j a ha
  rw [hb, ← hu]
  exact (assoc b (Q.map u) _).trans
    ((congrArg (b ≫ ·) (comp_distTriang_mor_zero₁₂ _ ht)).trans comp_zero)

include unitIso in
lemma all_complexes (K : Ch A) : IsIso (η.app (Q.obj K)) := by
  obtain ⟨s,hs,_⟩ := cover η unitIso K (fun _ _ => True)
  let next (t : Stage η (Q.obj K)) := (advance η unitIso t).choose
  let seq : ℕ → Stage η (Q.obj K) := Nat.rec s (fun _ t => next t)
  let d (n : ℕ) : Q.obj (seq n).X ⟶ Q.obj (seq (n+1)).X :=
    (advance η unitIso (seq n)).choose_spec.choose
  have : ∀ n, (seq n).X.IsKProjective := fun n => (seq n).kp
  exact telescope η (fun n => (seq n).X) (fun n => (seq n).good) _
    (fun n => (seq n).p) d
    (fun n => (advance η unitIso (seq n)).choose_spec.choose_spec.1)
    (fun j a => hs j a trivial)
    (fun n => (advance η unitIso (seq n)).choose_spec.choose_spec.2)
end

theorem generatorTest : Specs.GeoVolumeTwo.ModuleShiftGeneration.generatorTest.{u} := by
  intro A B _ _ F G _ _ _ _ _ _ _ _ η h
  rw [NatTrans.isIso_iff_isIso_app]
  intro Y
  exact transfer η (Q.objObjPreimageIso Y) (all_complexes η h _)

end GeoVolumeTwo.ModuleShiftGeneration
