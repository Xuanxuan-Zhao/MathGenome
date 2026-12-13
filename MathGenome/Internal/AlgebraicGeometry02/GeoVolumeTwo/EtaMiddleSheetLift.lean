import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaMiddleSheetLift
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaMiddleNerve
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaCyclicBoundary

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory DerivedCategory.Plus Opposite
open GeoVolumeTwo GeoVolumeTwo.Etale GeoVolumeTwo.Etale.Derived
open GeoVolumeTwo.Etale.Torsors GeoVolumeTwo.Etale.Cyclic GeoVolumeTwo.Etale.Coefficients
open GeoVolumeTwo.Etale.Cup GeoVolumeTwo.Etale.CechCup
universe u
noncomputable section
attribute [local instance] HasDerivedCategory.standard GeoVolumeTwo.Etale.tensorW
  Sheaf.monoidalCategory Sheaf.symmetricCategory Cech.coproducts
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open GeoVolumeTwo.Etale.MiddleNerve
namespace GeoVolumeTwo.EtaMiddleSheetLift
open EtaCyclicBoundary Transfer EtaTorsor
section
variable {X : Scheme.{u}} {M N A : AbSheaf X}

lemma shiftPower {σ : M ⟶ M} {π : M ⟶ N} {b : M ⟶ A}
    {v : A ⟶ N} {w : N ⟶ A} (hw : v ≫ w = 0) (hp : π ≫ w = b)
    (ht : (σ - 𝟙 M) ≫ π = b ≫ v) (n : ℕ) :
    power σ n ≫ π = π + n • (b ≫ v) := by
  rw [Preadditive.sub_comp, Category.id_comp, sub_eq_iff_eq_add'] at ht
  have hb : σ ≫ b = b := by
    calc
      σ ≫ b = (σ ≫ π) ≫ w := by rw [Category.assoc, hp]
      _ = b := by rw [ht, Preadditive.add_comp, hp, Category.assoc, hw, comp_zero, add_zero]
  induction n with
  | zero => simp [power]
  | succ n ih =>
    rw [power, Category.assoc, ih, Preadditive.comp_add, ht,
      Preadditive.comp_nsmul, ← Category.assoc, hb, succ_nsmul]
    abel

lemma liftCoboundary {B E : Type*} [AddCommGroup B] [AddCommGroup E]
    (i j : B →+ E) (v : B →+ E) (n : ℕ)
    (shift : ∀ x, j x - i x = v (n • x))
    (x y z : B) (hc : z - y + x = 0) :
    j z - i y + i x = v (n • z) := by
  have h := congrArg i hc
  rw [map_add, map_sub, map_zero] at h
  rw [← shift, ← sub_eq_zero]
  calc
    _ = i z - i y + i x := by abel
    _ = 0 := h
end

lemma eval_add_mul {X : Scheme.{u}} {A E : AbSheaf X} {U : X.Etale}
    (a b : A ⟶ E) (n : ℕ) (x : Sec A U) :
    (a + n • b).hom.app (op U) x = a.hom.app (op U) x + n • b.hom.app (op U) x := by
  let F := sheafToPresheaf X.smallEtaleTopology AddCommGrpCat.{u} ⋙
    (evaluation _ AddCommGrpCat.{u}).obj (op U)
  change F.map (a + n • b) x = _
  rw [Functor.map_add, Functor.map_nsmul, AddCommGrpCat.hom_add_apply]
  change _ + (n • F.map b).hom x = _
  rw [AddCommGrpCat.hom_nsmul, AddMonoidHom.nsmul_apply]
  rfl

section
variable {X : Scheme.{u}} {l : ℕ} [Fact l.Prime] {Y U V : X.Etale}
    {r : GroupOf X l → (Y ⟶ Y)} (d : rootsDescent.{u}) (c : continuousChange.{u})
    (hr : SchemeTorsor Y r)
abbrev push (Y : X.Etale) (l : ℕ) := (Transfer.F c Y.hom).obj (rootsSheaf d Y.left l)
local notation "M" => push d c Y l
local notation "B" => rootsSheaf d X l

/-- The additive section supported at the sheet singled out by s. -/
def spike (s : U ⟶ Y) : Roots l U.left →+ Roots l (pullback U.hom Y.hom) :=
  (AddEquiv.ofBijective (evalSheets r s) (bijectiveSheets d hr s)).symm.toAddMonoidHom.comp
    (AddMonoidHom.mk' (fun x j => if j = 0 then x else 0) (by
      intro a b
      funext j
      by_cases h : j = 0 <;> simp [h]))

lemma spike_eval (s : U ⟶ Y) (x : Roots l U.left) (j : ZMod l) :
    evalSheets r s (spike d hr s x) j = if j = 0 then x else 0 := by
  let e := AddEquiv.ofBijective (evalSheets r s) (bijectiveSheets d hr s)
  exact congrFun (e.apply_symm_apply (fun j => if j = 0 then x else 0)) j

lemma spike_sum (s : U ⟶ Y) {b : NormMap d c Y.hom l} (hs : SheetSum d c Y.hom l b)
    (x : Sec B U) : b.hom.app (op U) (spike d hr s x) = x := by
  refine (evalSum hr s hs _).trans ?_
  simp [spike_eval]

lemma spike_res (s : U ⟶ Y) (p : V ⟶ U) (x : Sec B U) :
    (M).obj.map p.op (spike d hr s x) = spike d hr (p ≫ s) ((B).obj.map p.op x) := by
  apply (bijectiveSheets d hr (p ≫ s)).injective
  funext j
  let a := ((change Y.hom).map p).left
  have h : sheet r (p ≫ s) j ≫ a = p.left ≫ sheet r s j := by
    apply pullback.hom_ext <;> simp [sheet,a,change]; rfl
  change resRoot l (sheet r (p ≫ s) j) (resRoot l a (spike d hr s x)) = _
  erw [← resRoot_comp,h,resRoot_comp,spike_eval]
  change resRoot l p.left (evalSheets r s (spike d hr s x) j) = _
  rw [spike_eval]
  split
  · rfl
  · exact map_zero _

/-- Pullback by translation by −1 moves the support forward by one sheet. -/
lemma spike_shift (s : U ⟶ Y) (x : Sec B U) (n : ℕ) :
    spike d hr (s ≫ r (elt X (n : ZMod l))) x =
      (power (shift d c r) n).hom.app (op U) (spike d hr s x) := by
  have H (m : ℕ) (y : Roots l (pullback U.hom Y.hom)) (j : ZMod l) :
      evalSheets r s ((power (shift d c r) m).hom.app (op U) y) j =
        evalSheets r s y (j-m) := by
    induction m generalizing y with
    | zero => simp [power]
    | succ m ih =>
      rw [power]
      refine (ih ((shift d c r).hom.app (op U) y)).trans ?_
      rw [evalShift d c hr,Nat.cast_succ, ← sub_add_eq_sub_sub]
  apply (bijectiveSheets d hr (s ≫ r (elt X (n : ZMod l)))).injective
  funext j
  have e : sheet r (s ≫ r (elt X (n : ZMod l))) j = sheet r s (n+j) := by
    have h : (s ≫ r (elt X (n : ZMod l))) ≫ r (elt X j) = s ≫ r (elt X (n+j)) := by
      rw [Category.assoc, ← hr.2.2.1.2]
      rfl
    simp [sheet,h]
  rw [spike_eval]
  change _ = resRoot l (sheet r (s ≫ r (elt X (n : ZMod l))) j) ((power (shift d c r) n).hom.app (op U) (spike d hr s x))
  rw [e]
  refine Eq.trans ?_ (H n (spike d hr s x) (n+j)).symm
  rw [spike_eval,add_sub_cancel_left]

variable {E : AbSheaf X} (π : push d c Y l ⟶ E)
def splitAt (s : U ⟶ Y) : Sec B U →+ Sec E U :=
  AddMonoidHom.mk' (fun x => π.hom.app (op U) (spike d hr s x)) (by
    intro x y
    rw [map_add,map_add])

variable {π} {b : NormMap d c Y.hom l} {v : rootsSheaf d X l ⟶ E} {w : E ⟶ rootsSheaf d X l}

lemma split_res (s : U ⟶ Y) (p : V ⟶ U) (x : Sec B U) :
    E.obj.map p.op (splitAt d c hr π s x) =
      splitAt d c hr π (p ≫ s) ((B).obj.map p.op x) := by
  change E.obj.map p.op (π.hom.app (op U) (spike d hr s x)) = _
  rw [← ConcreteCategory.comp_apply, ← π.hom.naturality, ConcreteCategory.comp_apply]
  erw [spike_res d c hr]
  rfl

lemma split_sum (hs : SheetSum d c Y.hom l b) (hp : π ≫ w = b)
    (s : U ⟶ Y) (x : Sec B U) :
    w.hom.app (op U) (splitAt d c hr π s x) = x := by
  change (π ≫ w).hom.app (op U) (spike d hr s x) = x
  erw [hp,spike_sum d c hr s hs]

lemma split_shift (hs : SheetSum d c Y.hom l b) (hw : v ≫ w = 0) (hp : π ≫ w = b)
    (ht : (shift d c r - 𝟙 _) ≫ π = b ≫ v)
    (s : U ⟶ Y) (n : ℕ) (x : Sec B U) :
    splitAt d c hr π (s ≫ r (elt X (n : ZMod l))) x - splitAt d c hr π s x =
      v.hom.app (op U) (n • x) := by
  change π.hom.app (op U) (spike d hr (s ≫ r (elt X (n : ZMod l))) x) - _ = _
  rw [spike_shift d c hr]
  change (power (shift d c r) n ≫ π).hom.app (op U) (spike d hr s x) - _ = _
  rw [shiftPower hw hp ht]
  erw [eval_add_mul, add_sub_cancel_left]
  change n • v.hom.app (op U) (b.hom.app (op U) (spike d hr s x)) = _
  erw [spike_sum d c hr s hs,map_nsmul]
end
section
variable {X : Scheme.{u}} {l : ℕ} [Fact l.Prime]
local notation "R" => cyclicCoefficients X l
local notation "D" => ModSheaf X R
local notation "U" => Coefficients.drop R X

abbrev constAt (W : X.Etale) (r : R) : Sec (Λ X l) W :=
  (toSheafify X.smallEtaleTopology (cyclicPre X l)).app (op W) r

structure Splitting (T : Torsor (Λ X l)) {A L : D} (f : A ⟶ L) (g : L ⟶ A) where
  lift : ∀ {W : X.Etale}, Pts T W → (A.obj.obj (op W) →+ L.obj.obj (op W))
  proj : ∀ {W : X.Etale} (s : Pts T W) a, g.hom.app (op W) (lift s a) = a
  restrict : ∀ {W Z : X.Etale} (p : Z ⟶ W) (s : Pts T W) a,
    L.obj.map p.op (lift s a) = lift (res T p s) (A.obj.map p.op a)
  translate : ∀ {W : X.Etale} (s : Pts T W) (n : ℕ) a,
    lift (T.act (constAt W (n : R)) s) a - lift s a = f.hom.app (op W) (n • a)

lemma getSplit (d : rootsDescent.{u}) (c : continuousChange.{u})
    {T : Torsor (Λ X l)} {Y : X.Etale} {r : GroupOf X l → (Y ⟶ Y)}
    (hT : Cyclic.Realizes T Y r) {b : NormMap d c Y.hom l}
    {E : AbSheaf X} {π : push d c Y l ⟶ E}
    {v : rootsSheaf d X l ⟶ E} {w : E ⟶ rootsSheaf d X l}
    (hs : SheetSum d c Y.hom l b) (hw : v ≫ w = 0) (hp : π ≫ w = b)
    (ht : (shift d c r - 𝟙 _) ≫ π = b ≫ v)
    {A L : D} (j : (U).obj A ≅ rootsSheaf d X l) (k : (U).obj L ≅ E)
    {f : A ⟶ L} {g : L ⟶ A}
    (hf : (U).map f ≫ k.hom = j.hom ≫ v) (hg : (U).map g ≫ j.hom = k.hom ≫ w) :
    Nonempty (Splitting T f g) := by
  obtain ⟨hr,e,en,ea⟩ := hT
  let S {W : X.Etale} (s : Pts T W) : A.obj.obj (op W) →+ L.obj.obj (op W) :=
    (k.inv.hom.app (op W)).hom.comp ((splitAt d c hr π ((e W).symm s)).comp
      (j.hom.hom.app (op W)).hom)
  have eq {W : X.Etale} (s : Pts T W) (a : A.obj.obj (op W)) :
      k.hom.hom.app (op W) (S s a) =
        splitAt d c hr π ((e W).symm s) (j.hom.hom.app (op W) a) := by
    let i := sectionIso R k W
    let x := splitAt d c hr π ((e W).symm s) (j.hom.hom.app (op W) a)
    change i.hom (i.inv x) = x
    rw [← ConcreteCategory.comp_apply,Iso.inv_hom_id]
    rfl
  refine ⟨⟨S,?_,?_,?_⟩⟩
  · intro W s a
    apply (AddCommGrpCat.mono_iff_injective (sectionIso R j W).hom).mp inferInstance
    change ((U).map g ≫ j.hom).hom.app (op W) (S s a) = _
    rw [hg]
    change w.hom.app (op W) (k.hom.hom.app (op W) (S s a)) = _
    erw [eq, split_sum d c hr hs hp]
    rfl
  · intro W Z p s a
    have he : (e Z).symm (res T p s) = p ≫ (e W).symm s := by
      apply (e Z).injective
      rw [Equiv.apply_symm_apply,en,Equiv.apply_symm_apply]
    apply (AddCommGrpCat.mono_iff_injective (sectionIso R k Z).hom).mp inferInstance
    change k.hom.hom.app (op Z) (((U).obj L).obj.map p.op (S s a)) =
      k.hom.hom.app (op Z) (S (res T p s) (((U).obj A).obj.map p.op a))
    rw [← ConcreteCategory.comp_apply,k.hom.hom.naturality,ConcreteCategory.comp_apply]
    erw [eq,eq,he,split_res d c hr]
    rw [← ConcreteCategory.comp_apply,← j.hom.hom.naturality,ConcreteCategory.comp_apply]
  · intro W s n a
    have he : (e W).symm (T.act (constAt W (n : R)) s) =
        (e W).symm s ≫ r (elt X (n : ZMod l)) := by
      apply (e W).injective
      rw [Equiv.apply_symm_apply,ea,Equiv.apply_symm_apply]
      rfl
    apply (AddCommGrpCat.mono_iff_injective (sectionIso R k W).hom).mp inferInstance
    change k.hom.hom.app (op W) (_ - _) = ((U).map f ≫ k.hom).hom.app (op W) (n • a)
    rw [hf,map_sub]
    erw [eq,eq,he,split_shift d c hr hs hw hp ht]
    change _ = v.hom.app (op W) (j.hom.hom.app (op W) (n • a))
    exact congrArg (fun t => v.hom.app (op W) t) (map_nsmul (j.hom.hom.app (op W)).hom n a).symm
end
open Category Preadditive
section
open CartesianMonoidalCategory Functor.OplaxMonoidal
variable {C D : Type*} [Category* C] [CartesianMonoidalCategory C] [Category* D]
  [MonoidalCategory D] (F : C ⥤ D) [F.OplaxMonoidal]

/-- Evaluating the first component at the counit leaves the second component unchanged. -/
lemma discardLeft (Y : C) {A : D} (y : F.obj Y ⟶ A) :
    duplicate F Y ≫ ((F.map (toUnit Y) ≫ η F) ⊗ₘ y) ≫ (λ_ A).hom = y := by
  have h : lift (𝟙 Y) (𝟙 Y) ≫ (toUnit Y ⊗ₘ 𝟙 Y) = (λ_ Y).inv := by ext; simp
  have e : (F.map (toUnit Y) ≫ η F) ⊗ₘ y =
      (F.map (toUnit Y) ⊗ₘ F.map (𝟙 Y)) ≫ η F ▷ F.obj Y ≫ (𝟙_ D) ◁ y := by
    rw [← tensorHom_def, tensorHom_comp_tensorHom, F.map_id, id_comp]
  rw [e, assoc, assoc, leftUnitor_naturality, duplicate, assoc, δ_natural_assoc,
    ← F.map_comp_assoc, h, left_unitality_hom_assoc, ← F.map_comp_assoc, Iso.inv_hom_id,
    F.map_id,id_comp]

lemma discardMul [Preadditive D] [MonoidalPreadditive D] (Y : C) {A : D}
    (y : F.obj Y ⟶ A) (n : ℕ) :
    duplicate F Y ≫ ((n • (F.map (toUnit Y) ≫ η F)) ⊗ₘ y) ≫ (λ_ A).hom = n • y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul, MonoidalPreadditive.add_tensor, add_comp, comp_add, ih, discardLeft,succ_nsmul]
end

section
variable {X : Scheme.{u}} (R : Type u) [Field R] {U W : X.Etale}
local notation "D" => ModSheaf X R
abbrev scalar (W : X.Etale) (r : R) : (𝟙_ D).obj.obj (op W) :=
  (toSheafify X.smallEtaleTopology
    ((Functor.const X.Etaleᵒᵖ).obj (𝟙_ (ModuleCat.{u} R)))).app (op W) r

open CartesianMonoidalCategory Functor.OplaxMonoidal in
lemma counit_value (W : X.Etale) :
    onGenerator R W (𝟙_ D) ((lin R X).map (toUnit (yoneda.obj W)) ≫ η (lin R X)) =
      scalar R W 1 := by
  let F := (Functor.whiskeringRight X.Etaleᵒᵖ _ _).obj (ModuleCat.free R)
  let G := presheafToSheaf X.smallEtaleTopology (ModuleCat.{u} R)
  let a := F.map (toUnit (yoneda.obj W)) ≫ η F
  have e : (lin R X).map (toUnit (yoneda.obj W)) ≫ η (lin R X) = G.map a := by
    unfold a
    rw [G.map_comp]
    change G.map _ ≫ (G.map (η F) ≫ 𝟙 _) = _
    rw [comp_id]
  rw [e,onGenerator_apply]
  have h := NatTrans.congr_app (toSheafify_naturality X.smallEtaleTopology a) (op W)
  simp only [NatTrans.comp_app] at h
  erw [← ConcreteCategory.comp_apply, ← h, ConcreteCategory.comp_apply]
  change scalar R W (η (ModuleCat.free R) ((ModuleCat.free R).map ((toUnit (yoneda.obj W)).app (op W)) (ModuleCat.freeMk (X := W ⟶ W) (𝟙 W)))) = _
  rw [ModuleCat.free_map_apply, ModuleCat.free_η_freeMk]

lemma gen_mul {A : D} (x : (lin R X).obj (yoneda.obj W) ⟶ A) (n : ℕ) :
    onGenerator R W A (n • x) = n • onGenerator R W A x := by
  induction n with
  | zero => simp only [zero_smul,onGenerator_apply]; rfl
  | succ n ih =>
    rw [succ_nsmul,succ_nsmul,← ih]
    simp only [onGenerator_apply]
    rfl

lemma localProduct [MonoidalPreadditive (ModSheaf X R)]
    {A : D} (x : (lin R X).obj (yoneda.obj U) ⟶ 𝟙_ D)
    (y : (lin R X).obj (yoneda.obj U) ⟶ A) (p : W ⟶ U) (n : ℕ)
    (hx : (𝟙_ D).obj.map p.op (onGenerator R U _ x) = scalar R W (n : R)) :
    A.obj.map p.op (onGenerator R U A
      (duplicate (lin R X) (yoneda.obj U) ≫ (x ⊗ₘ y) ≫ (λ_ A).hom)) =
      n • A.obj.map p.op (onGenerator R U A y) := by
  let F := lin R X
  let a := F.map (yoneda.map p)
  have h : a ≫ x = n • (F.map (CartesianMonoidalCategory.toUnit (yoneda.obj W)) ≫
      Functor.OplaxMonoidal.η F) := by
    apply (onGenerator R W _).injective
    unfold a F
    rw [onGenerator_map,hx,gen_mul,counit_value]
    unfold scalar
    let b := (toSheafify X.smallEtaleTopology ((Functor.const X.Etaleᵒᵖ).obj (𝟙_ (ModuleCat.{u} R)))).app (op W)
    exact (congrArg (fun r : R => b r) (nsmul_one n).symm).trans (map_nsmul b.hom n (1 : R))
  rw [← onGenerator_map, ← onGenerator_map, duplicate_natural_assoc, tensorHom_comp_tensorHom_assoc,
    h, discardMul, gen_mul]
end
open AlgebraicTopology SimplexCategory
open scoped Simplicial
section
variable {X : Scheme.{u}} (R : Type u) [Field R] {ι : Type u}
  (V : ι → Over (topObj X)) {A : ModSheaf X R}

abbrev edge (x : (P R V).X 1 ⟶ A) (z : Fin 3 → ι) (a : Fin 3) :=
  values R V (n := 2) ((N R V).left.map (δ a).op ≫ x) z

/-- On a refinement where the front edge is n, the product is n times the back edge. -/
lemma aw_local [MonoidalPreadditive (ModSheaf X R)]
    (x : (P R V).X 1 ⟶ 𝟙_ (ModSheaf X R)) (y : (P R V).X 1 ⟶ A)
    (z : Fin 3 → ι) {W : X.Etale} (p : W ⟶ Cech.intersection V 2 z) (n : ℕ)
    (hx : (𝟙_ (ModSheaf X R)).obj.map p.op (edge R V x z 2) = scalar R W (n : R)) :
    A.obj.map p.op (values R V (n := 2) (aw R V 1 1 2 rfl x y ≫ (λ_ A).hom) z) =
      n • A.obj.map p.op (edge R V y z 0) := by
  have hf : front 1 1 2 rfl = δ (2 : Fin 3) := by ext j; fin_cases j <;> rfl
  have hb : back 1 1 2 rfl = δ (0 : Fin 3) := by ext j; fin_cases j <;> rfl
  have h : incl R V 2 z ≫ copySimplex R V 2 =
      duplicate (lin R X) (yoneda.obj (Cech.intersection V 2 z)) ≫
        (incl R V 2 z ⊗ₘ incl R V 2 z) := by
    unfold copySimplex duplicate incl
    erw [Sigma.ι_comp_desc,assoc]
  rw [values_eq,aw,hf,hb,assoc,← assoc,h,assoc,tensorHom_comp_tensorHom_assoc]
  exact localProduct R _ _ p n hx

lemma edge_cycle {y : (P R V).X 1 ⟶ A} (hy : Closed (P R V) 1 y)
    (z : Fin 3 → ι) :
    edge R V y z 0 - edge R V y z 1 + edge R V y z 2 = 0 := by
  have h := values_d R V (x := y) z
  rw [hy] at h
  exact h.symm.trans (edgeValues R V (A := A) (n := 2) z).map_zero
end

section
variable {X : Scheme.{u}} {l : ℕ} [Fact l.Prime]
local notation "R" => cyclicCoefficients X l
local notation "D" => ModSheaf X R
/-- The image sieve of the constant presheaf lets us test equality at constant labels. -/
lemma checkLocal {W : X.Etale} {A : D} (x : (𝟙_ D).obj.obj (op W))
    {a b : A.obj.obj (op W)}
    (h : ∀ (Z : X.Etale) (p : Z ⟶ W) (n : ℕ), (𝟙_ D).obj.map p.op x = scalar R Z (n : R) →
      A.obj.map p.op a = A.obj.map p.op b) : a = b := by
  let J := X.smallEtaleTopology
  have sh : Presieve.IsSheaf J (A.obj ⋙ forget (ModuleCat.{u} R)) :=
    (isSheaf_iff_isSheaf_of_type _ _).mp ((sheafCompose J (forget (ModuleCat.{u} R))).obj A).property
  have hc := Presheaf.imageSieve_mem J (toSheafify J
    ((Functor.const X.Etaleᵒᵖ).obj (𝟙_ (ModuleCat.{u} R)))) (U := op W) x
  apply (sh _ hc).isSeparatedFor.ext
  rintro Z p ⟨r,hr⟩
  let a' : R := r
  have ha : (a'.down.val : R) = a' := by
    apply ULift.ext
    exact ZMod.natCast_zmod_val a'.down
  apply h Z p a'.down.val
  rw [ha]
  exact hr.symm
end
section
variable {X : Scheme.{u}} {l : ℕ} [Fact l.Prime]
local notation "R" => cyclicCoefficients X l
local notation "D" => ModSheaf X R
variable {A L : ModSheaf X (cyclicCoefficients X l)} {f : A ⟶ L} {g : L ⟶ A}
  {T : Torsor (Λ X l)} {ι : Type u} (V : ι → Over (topObj X))
  (s : ∀ a, Pts T (V a).left)

abbrev vertex {n : ℕ} (z : Fin (n+1) → ι) (i : Fin (n+1)) :=
  res T (Pi.π (V ∘ z) i).left (s (z i))

lemma lift_edge (S : Splitting T f g) {y : (P R V).X 1 ⟶ A} {u : (P R V).X 1 ⟶ L}
    (hu : ∀ z, values R V u z = S.lift (vertex V s z 0) (values R V y z))
    (z : Fin 3 → ι) (a : Fin 3) :
    edge R V u z a = S.lift (vertex V s z ((δ a).toOrderHom 0)) (edge R V y z a) := by
  unfold edge
  erw [values_face,values_face,hu,S.restrict]
  unfold vertex res
  erw [← ConcreteCategory.comp_apply,← Functor.map_comp,← op_comp,faceProj]
  rfl

lemma act_edge (i : (Coefficients.drop R X).obj (𝟙_ D) ≅ Λ X l)
    (hi : ∀ W (a : R), i.hom.hom.app (op W) (scalar R W a) = constAt W a)
    {x : (P R V).X 1 ⟶ 𝟙_ D} (hx : Differences R V i T s x)
    (z : Fin 3 → ι) {Z : X.Etale} (p : Z ⟶ Cech.intersection V 2 z) (n : ℕ)
    (hn : (𝟙_ D).obj.map p.op (edge R V x z 2) = scalar R Z (n : R)) :
    res T p (vertex V s z 1) =
      T.act (constAt Z (n : R)) (res T p (vertex V s z 0)) := by
  have he : T.act (i.hom.hom.app _ (edge R V x z 2)) (vertex V s z 0) = vertex V s z 1 := by
    unfold edge
    rw [differences_face R V i T s hx]
    exact EtaTorsorCoh.difference_act T s (z 0) (z 1) _ _ _
  have e : (Λ X l).obj.map p.op (i.hom.hom.app _ (edge R V x z 2)) = constAt Z (n : R) := by
    rw [← ConcreteCategory.comp_apply,← i.hom.hom.naturality,ConcreteCategory.comp_apply]
    erw [hn,hi]
  rw [← he]
  unfold res
  rw [T.restrict,e]

/-- Lift each edge using its first vertex. Only the face opposite vertex zero changes splitting. -/
lemma cochainLift [MonoidalPreadditive (ModSheaf X (cyclicCoefficients X l))]
    (S : Splitting T f g) (i : (Coefficients.drop R X).obj (𝟙_ D) ≅ Λ X l)
    (hi : ∀ W (a : R), i.hom.hom.app (op W) (scalar R W a) = constAt W a)
    {x : (P R V).X 1 ⟶ 𝟙_ D} {y : (P R V).X 1 ⟶ A}
    (hx : Differences R V i T s x) (hy : Closed (P R V) 1 y) :
    ∃ u : (P R V).X 1 ⟶ L, u ≫ g = y ∧
      (P R V).d 2 1 ≫ u = (aw R V 1 1 2 rfl x y ≫ (λ_ A).hom) ≫ f := by
  obtain ⟨u,hu⟩ := cochain_of_values R V (A := L) 1
    (fun z => S.lift (vertex V s z 0) (values R V y z))
  refine ⟨u,cochain_ext R V (fun z => ?_),cochain_ext R V (fun z => ?_)⟩
  · rw [values_map,hu,S.proj]
  · rw [values_d,values_map]
    let W := Cech.intersection V 2 z
    change edge R V u z 0 - edge R V u z 1 + edge R V u z 2 = _
    apply checkLocal (A := L) (W := W) (l := l) (edge R V x z 2)
    intro Z p n hn
    have ht := act_edge V s i hi hx z p n hn
    have hd (a : Fin 3) := lift_edge V s S (y := y) hu z a
    rw [map_add,map_sub,hd,hd,hd,S.restrict,S.restrict,S.restrict]
    let a := res T p (vertex V s z 0)
    let b := res T p (vertex V s z 1)
    let t := fun m => A.obj.map p.op (edge R V y z m)
    have hc : t 0 - t 1 + t 2 = 0 := by
      unfold t
      rw [← map_sub,← map_add,edge_cycle R V hy,map_zero]
    have he := liftCoboundary (S.lift a) (S.lift b) (f.hom.app (op Z)).hom n
      (by unfold b a; rw [ht]; exact S.translate _ n) (t 2) (t 1) (t 0) hc
    refine he.trans ?_
    rw [← ConcreteCategory.comp_apply, ← f.hom.naturality,ConcreteCategory.comp_apply]
    erw [aw_local R V x y z p n hn]
    rfl
end

theorem result : Specs.GeoVolumeTwo.EtaMiddleSheetLift.result.{u} := by
  intro d c K _ _ X p _ _ _ _ l _ _ T Y r hr R D U M B σ b E π v w hw _ hσ hs _ _ ht hp
    A L i j k hi f g _ _ hf hg Q ι V _ s t x y _ hy hx _
  have e : σ = shift d c r := by
    ext W a
    exact hσ W.unop a
  rw [e] at ht
  obtain ⟨S⟩ := getSplit d c hr hs hw hp ht j k hf hg
  obtain ⟨_,_,m,_⟩ := EtaCup.cupExists X (cyclicCoefficients X l)
  exact cochainLift V s S i hi hx hy

end GeoVolumeTwo.EtaMiddleSheetLift
