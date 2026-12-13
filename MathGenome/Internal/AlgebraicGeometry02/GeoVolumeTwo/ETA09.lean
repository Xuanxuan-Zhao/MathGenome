import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaMiddle
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaTrace
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ETA04
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ETA09
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.FieldTheory.Finiteness
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Batteries.Tactic.OpenPrivate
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
namespace GeoVolumeTwo.ETA09
open Preadditive Category
section
open private GeoVolumeTwo.EtaCup.Classes.liftMap GeoVolumeTwo.EtaCup.ι_tensorAll from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaCupFoundation
open HomologicalComplex
set_option maxHeartbeats 900000
section
variable {R : Type u} [Field R]
set_option synthInstance.maxHeartbeats 40000

/-- Lift two maps from the projective generator into one chain model. -/
lemma present {i : ℤ} {A : DerivedCategory.Plus (ModuleCat.{u} R)}
    (f g : generator R i ⟶ A) :
    ∃ (K : (CochainComplex.Plus (ModuleCat.{u} R))) (e : Q.obj K ≅ A) (a b : singlePlus (𝟙_ (ModuleCat.{u} R)) i ⟶ K),
      f = Q.map a ≫ e.hom ∧ g = Q.map b ≫ e.hom := by
  have := Localization.essSurj Q (CochainComplex.Plus.quasiIso (ModuleCat.{u} R))
  let K := Q.objPreimage A
  let e := Q.objObjPreimageIso A
  have : Projective (𝟙_ (ModuleCat.{u} R)) := ModuleCat.projective_of_categoryTheory_projective (ModuleCat.of R R)
  have h (k : generator R i ⟶ A) : ∃ a : singlePlus (𝟙_ (ModuleCat.{u} R)) i ⟶ K, k = Q.map a ≫ e.hom := by
    obtain ⟨a,ha⟩ := GeoVolumeTwo.EtaCup.Classes.liftMap (𝟙_ (ModuleCat.{u} R)) i (K := K.obj) (k ≫ e.inv).hom
    refine ⟨ObjectProperty.homMk a, ?_⟩
    rw [← Iso.comp_inv_eq]
    exact ObjectProperty.hom_ext _ ha.symm
  obtain ⟨a,ha⟩ := h f
  obtain ⟨b,hb⟩ := h g
  exact ⟨K,e,a,b,ha,hb⟩

end
section
variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C]
    [MonoidalPreadditive C] [HasCoproducts.{0} C]
lemma boundedAdd (S : Descent C) {I J K L : CochainComplex.Plus C}
    (a b : I ⟶ K) (c r : J ⟶ L) :
    let N := fun (x : I ⟶ K) (y : J ⟶ L) => S.bounded.map (X := (I,J)) (Y := (K,L)) (x,y)
    N (a+b) c = N a c + N b c ∧ N a (c+r) = N a c + N a r := by
    dsimp only
    constructor <;> apply (CochainComplex.Plus.ι C).map_injective <;>
      apply (cancel_mono (S.total.hom.app (K,L))).mp <;>
      simp only [Functor.map_add,add_comp] <;>
      change (S.bounded ⋙ CochainComplex.Plus.ι C).map _ ≫ _ =
        (S.bounded ⋙ CochainComplex.Plus.ι C).map _ ≫ _ +
        (S.bounded ⋙ CochainComplex.Plus.ι C).map _ ≫ _
    all_goals
      rw [S.total.hom.naturality, S.total.hom.naturality, S.total.hom.naturality, ← comp_add]
      congr 1
      ext n : 1
      apply mapBifunctor.hom_ext
      intro p q h
      change p+q=n at h
      have af {M N : CochainComplex C ℤ} (x y : M ⟶ N) (n : ℤ) : (x+y).f n = x.f n + y.f n := rfl
      rw [af,comp_add]
      have eq (x : I ⟶ K) (y : J ⟶ L) := GeoVolumeTwo.EtaCup.ι_tensorAll x.hom y.hom p q n h
    · refine (eq (a+b) c).trans (Eq.trans ?_ (congrArg₂ (· + ·) (eq a c) (eq b c)).symm)
      change ((a.hom.f p + b.hom.f p) ⊗ₘ c.hom.f q) ≫ _ = _
      rw [MonoidalPreadditive.add_tensor,add_comp]
    · refine (eq a (c+r)).trans (Eq.trans ?_ (congrArg₂ (· + ·) (eq a c) (eq a r)).symm)
      change (a.hom.f p ⊗ₘ (c.hom.f q + r.hom.f q)) ≫ _ = _
      rw [MonoidalPreadditive.tensor_add,add_comp]
end
section
variable {R : Type u} [Field R]
/-- Descend additivity in each argument through the tensor comparison. -/
lemma tensorAdd (S : Descent (ModuleCat.{u} R)) {i j : ℤ} {A B : DerivedCategory.Plus (ModuleCat.{u} R)}
    (f f' : generator R i ⟶ A) (g g' : generator R j ⟶ B) :
    let M := fun (a : generator R i ⟶ A) (b : generator R j ⟶ B) =>
      S.derived.map (X := (generator R i,generator R j)) (Y := (A,B)) (a,b)
    M (f+f') g = M f g + M f' g ∧ M f (g+g') = M f g + M f g' := by
  obtain ⟨K,e,a,b,rfl,rfl⟩ := present f f'
  obtain ⟨L,d,c,r,rfl,rfl⟩ := present g g'
  let I := singlePlus (𝟙_ (ModuleCat.{u} R)) i
  let J := singlePlus (𝟙_ (ModuleCat.{u} R)) j
  let N := fun (x : I ⟶ K) (y : J ⟶ L) => S.bounded.map (X := (I,J)) (Y := (K,L)) (x,y)
  have eq (x : I ⟶ K) (y : J ⟶ L) :
      S.derived.map (X := (generator R i,generator R j)) (Y := (A,B))
        (Q.map x ≫ e.hom,Q.map y ≫ d.hom) =
      S.comparison.hom.app (I,J) ≫ Q.map (N x y) ≫ S.comparison.inv.app (K,L) ≫
        S.derived.map (X := (Q.obj K,Q.obj L)) (Y := (A,B)) (e.hom,d.hom) := by
    have h := S.comparison.hom.naturality (X := (I,J)) (Y := (K,L)) (x,y)
    erw [← assoc, ← h, assoc, Iso.hom_inv_id_app_assoc]
    exact S.derived.map_comp (X := (Q.obj I,Q.obj J)) (Y := (Q.obj K,Q.obj L))
      (Z := (A,B)) (Q.map x,Q.map y) (e.hom,d.hom)
  have hn : N (a+b) c = N a c + N b c ∧ N a (c+r) = N a c + N a r := boundedAdd S a b c r
  dsimp only
  rw [← add_comp,← add_comp,← Q.map_add,← Q.map_add,eq,eq,eq,eq,eq,hn.1,hn.2]
  simp only [Functor.map_add,add_comp,comp_add,and_self]
end
section
variable (R : Type u) [Field R]
lemma evalAdd {i : ℤ} {K : DerivedCategory.Plus (ModuleCat.{u} R)}
    (f g : generator R i ⟶ K) :
    evalPlus R i (f+g) = evalPlus R i f + evalPlus R i g := by
  have eq : (f+g).hom = f.hom + g.hom := rfl
  unfold evalPlus evaluate
  rw [eq,Functor.map_add,comp_add,comp_add]
  rfl

variable {A B : Type*} [Category* A] [Category* B]
    (S : Descent (ModuleCat.{u} R))
    {U : A ⥤ DerivedCategory.Plus (ModuleCat.{u} R)}
    {W : B ⥤ DerivedCategory.Plus (ModuleCat.{u} R)}
    {Z : A × B ⥤ DerivedCategory.Plus (ModuleCat.{u} R)}
    (t : U.prod W ⋙ S.derived ⟶ Z) (i j : ℤ)

lemma cupAdd {X : A} {Y : B} (f f' : generator R i ⟶ U.obj X)
    (g g' : generator R j ⟶ W.obj Y) :
    cupHom R S t i j (f+f') g = cupHom R S t i j f g + cupHom R S t i j f' g ∧
    cupHom R S t i j f (g+g') = cupHom R S t i j f g + cupHom R S t i j f g' := by
  obtain ⟨h,k⟩ := tensorAdd S f f' g g'
  unfold cupHom
  dsimp only at h k
  rw [h,k,add_comp,add_comp,comp_add,comp_add]
  exact ⟨rfl,rfl⟩
end

end
set_option maxHeartbeats 1800000
lemma uniqueTrace {d : rootsDescent.{u}} {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (.of k)} {l : ℕ} {e : ∀ X : Scheme.{u}, Pic X ≃ H1 (Gm d X)}
    {t t' : Trace.Eqv d X l} (h : Trace.Normalized d X l e p t)
    (h' : Trace.Normalized d X l e p t') : t' = t := by
  obtain ⟨w,H,onto,_,ht⟩ := h
  obtain ⟨_,_,_,_,ht'⟩ := h'
  ext x
  obtain ⟨y,rfl⟩ := onto x
  obtain ⟨z,rfl⟩ := (e X).surjective y
  obtain ⟨L,rfl⟩ := Quotient.exists_rep (s := SchemeFoundations.LineBundleSpecs.lineBundleIso _) z
  exact (ht' L).trans (ht L).symm

lemma killed {X : Scheme.{u}} {l : ℕ} [Fact l.Prime] {A : ModuleCat.{u} (cyclicCoefficients X l)}
    {B : AddCommGrpCat.{u}} (e : (underlying (cyclicCoefficients X l)).obj A ≅ B) :
    ∀ b : B, l • b = 0 := by
  let g := e.addCommGroupIsoToAddEquiv
  intro b
  obtain ⟨x,rfl⟩ := g.surjective b
  have h : (l : cyclicCoefficients X l) = 0 := ULift.down_injective (ZMod.natCast_self l)
  have z : l • (show A from x) = 0 := by rw [← Nat.cast_smul_eq_nsmul (cyclicCoefficients X l), h, zero_smul]
  rw [← map_nsmul]
  exact (congrArg g z).trans (map_zero g)
section
variable (R : Type u) [Field R]
def evalE (i : ℤ) (K : DerivedCategory.Plus (ModuleCat.{u} R)) :
    (generator R i ⟶ K) ≃+ (Cup.H R i).obj K :=
  AddEquiv.ofBijective (AddMonoidHom.mk' (evalPlus R i (K := K)) (evalAdd R))
    (EtaCup.vectorEvaluation R i K)
def recE {m n : ℤ} (h : m = n) (K : DerivedCategory.Plus (ModuleCat.{u} R)) :
    (Cup.H R n).obj K ≃+ (Cup.H R m).obj K := by subst n; exact AddEquiv.refl _
lemma recE_apply {m n : ℤ} (h : m = n) (K : DerivedCategory.Plus (ModuleCat.{u} R))
    (x : (Cup.H R n).obj K) : recE R h K x = Classes.recast R h (K := K) x := by
  subst n; rfl
def modE {A B : ModuleCat.{u} R} (i : A ≅ B) : A ≃+ B :=
  ((underlying R).mapIso i).addCommGroupIsoToAddEquiv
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
abbrev globalFunctor := RGamma (ModuleCat.{u} 𝕂ₗ) X
local notation "G" => globalFunctor X l
set_option quotPrecheck false
local notation "K" => (G).obj (gen D 0)
variable (d : rootsDescent.{u}) (a : Comparison X l) (t : Data X l)
def input {B : AbSheaf X} (b : (U).obj (𝟙_ D) ≅ B) (p : ℕ) :
    (generator 𝕂ₗ p ⟶ K) ≃+ HA B p :=
  (evalE 𝕂ₗ p K).trans (transport X l a b p).addCommGroupIsoToAddEquiv
local notation "Z" => (G).obj (t.T.derived.obj (gen D 0, gen D 0))
/-- Under the comparison isomorphisms the actual cup is the derived cup.
The output equivalence uses the inverse tensor comparison and the left unitor. -/
lemma recover (i : (U).obj (𝟙_ D) ≅ Λ X l) (j : (U).obj (𝟙_ D) ≅ rootsSheaf d X l)
    (m : Pairing X l d) (hm : IsCup X l d a t i (𝟙_ D) j m) (p q : ℕ) :
    letI := t.add
    ∃ o : (generator 𝕂ₗ (↑p+↑q) ⟶ Z) ≃+ HA (rootsSheaf d X l) (p+q),
      ∀ (f : generator 𝕂ₗ p ⟶ K) (g : generator 𝕂ₗ q ⟶ K),
        m p q (input X l a i p f) (input X l a j q g) =
          o (cupHom 𝕂ₗ t.S (pair t.adj t.e t.adj.counit t.adj.counit) p q f g) := by
  letI := t.add
  let φ := targetMap t.T (𝟙_ D) (𝟙_ D) 0 0 0 rfl
  haveI : IsIso φ := hm.1
  let F := Derived.H (ModuleCat.{u} 𝕂ₗ) X (p+q)
  let r := modE 𝕂ₗ ((Cup.H 𝕂ₗ (↑(p+q) : ℤ)).mapIso ((G).mapIso (asIso φ)))
  let s := modE 𝕂ₗ (F.mapIso (λ_ (𝟙_ D)))
  let v := (transport X l a j (p+q)).addCommGroupIsoToAddEquiv
  refine ⟨((((evalE 𝕂ₗ (↑p+↑q) Z).trans (recE 𝕂ₗ (Nat.cast_add p q) Z)).trans r.symm).trans s).trans v,?_⟩
  intro f g
  obtain ⟨z,hz,he⟩ := hm.2 p q f g
  let w := cupHom 𝕂ₗ t.S (pair t.adj t.e t.adj.counit t.adj.counit) p q f g
  have eq : r z = recE 𝕂ₗ (Nat.cast_add p q) Z (evalE 𝕂ₗ _ Z w) := by
    rw [recE_apply]
    exact hz
  change _ = v (s (r.symm (recE 𝕂ₗ (Nat.cast_add p q) Z (evalE 𝕂ₗ _ Z w))))
  rw [← eq,AddEquiv.symm_apply_apply]
  exact he
end

open GeoVolumeTwo.Etale.Duality
section
variable {l : ℕ} [Fact l.Prime] {V W : Type*} [AddCommGroup V] [AddCommGroup W]
lemma dimension {n : ℕ} [Module (ZMod l) V] (h : Nat.card V = l ^ n) :
    FiniteDimensional (ZMod l) V ∧ Module.finrank (ZMod l) V = n := by
  have hl := (Fact.out : l.Prime)
  haveI : Finite V := (Nat.card_pos_iff.mp (h.symm ▸ (pow_pos hl.pos n) : 0 < Nat.card V)).2
  refine ⟨inferInstance, Nat.pow_right_injective hl.two_le ?_⟩
  rw [Module.natCard_eq_pow_finrank (K := ZMod l),Nat.card_zmod] at h
  exact h

/-- In equal finite dimensions, left nondegeneracy suffices. In dimension one
a single nonzero value gives left nondegeneracy. -/
lemma perfectLinear [mv : Module (ZMod l) V] [mw : Module (ZMod l) W] {n : ℕ} (b : V → W → ZMod l)
    (cv : Nat.card V = l ^ n) (cw : Nat.card W = l ^ n)
    (hl : ∀ x y z, b (x+y) z = b x z + b y z)
    (hr : ∀ x y z, b x (y+z) = b x y + b x z)
    (nd : (∀ x, x ≠ 0 → Function.Surjective (b x)) ∨
      (n = 1 ∧ ∃ x y, b x y ≠ 0)) : Perfect l n b := by
  obtain ⟨fv,dv⟩ := dimension cv
  obtain ⟨fw,dw⟩ := dimension cw
  let F : V → W →ₗ[ZMod l] ZMod l := by exact fun x => (AddMonoidHom.mk' (b x) (hr x)).toZModLinearMap l
  have hF : ∀ x y : V, F (x+y) = F x + F y := fun x y => LinearMap.ext (fun z => by rw [LinearMap.add_apply]; exact hl x y z)
  let B := (AddMonoidHom.mk' F hF).toZModLinearMap l
  refine ⟨mv,mw,fv,fw,dv,dw,B,?_,fun _ _ => rfl⟩
  apply LinearMap.IsPerfPair.of_bijective
  have hi : Function.Injective B := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    by_contra h
    rcases nd with H|⟨rfl,a,c,hac⟩
    · obtain ⟨y,hy⟩ := H x h 1
      change B x y = 1 at hy
      rw [hx,LinearMap.zero_apply] at hy
      exact zero_ne_one hy
    · obtain ⟨r,rfl⟩ := (finrank_eq_one_iff_of_nonzero' x h).mp dv a
      apply hac
      change B (r • x) c = 0
      rw [map_smul,hx,smul_zero,LinearMap.zero_apply]
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [dv,Module.finrank_linearMap_self,dw])).mp hi⟩
lemma perfect {n : ℕ} (b : V → W → ZMod l)
    (hv : ∀ x : V, l • x = 0) (hw : ∀ y : W, l • y = 0)
    (cv : Nat.card V = l ^ n) (cw : Nat.card W = l ^ n)
    (hl : ∀ x y z, b (x+y) z = b x z + b y z)
    (hr : ∀ x y z, b x (y+z) = b x y + b x z)
    (nd : (∀ x, x ≠ 0 → Function.Surjective (b x)) ∨
      (n = 1 ∧ ∃ x y, b x y ≠ 0)) : Perfect l n b := by
  letI := AddCommGroup.zmodModule hv
  letI := AddCommGroup.zmodModule hw
  exact perfectLinear b cv cw hl hr nd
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
local notation "G" => globalFunctor X l
set_option quotPrecheck false
local notation "ObjK" => (G).obj (gen D 0)
variable (d : rootsDescent.{u}) (a : Comparison X l) (t : Data X l)
local notation "Z" => (G).obj (t.T.derived.obj (gen D 0, gen D 0))
lemma perfectCup (i : (U).obj (𝟙_ D) ≅ Λ X l) (j : (U).obj (𝟙_ D) ≅ rootsSheaf d X l)
    (m : Pairing X l d) (hm : IsCup X l d a t i (𝟙_ D) j m)
    (p q n : ℕ) (tr : HA (rootsSheaf d X l) (p+q) ≃+ ZMod l)
    (cv : Nat.card (HA (Λ X l) p) = l ^ n)
    (cw : Nat.card (HA (rootsSheaf d X l) q) = l ^ n)
    (nd : (∀ x, x ≠ 0 → Function.Surjective (m p q x)) ∨
      (n = 1 ∧ ∃ x y, m p q x y ≠ 0)) :
    Perfect l n (fun x y => tr (m p q x y)) := by
  letI := t.add
  obtain ⟨o,ho⟩ := recover X l d a t i j m hm p q
  let P := pair t.adj t.e t.adj.counit t.adj.counit
  refine perfect _ (killed (transport X l a i p)) (killed (transport X l a j q)) cv cw ?_ ?_ ?_
  · intro x y z
    obtain ⟨f,rfl⟩ := (input X l a i p).surjective x
    obtain ⟨f',rfl⟩ := (input X l a i p).surjective y
    obtain ⟨g,rfl⟩ := (input X l a j q).surjective z
    rw [← map_add,ho,ho,ho,(cupAdd 𝕂ₗ t.S P p q f f' g g).1,map_add,map_add]
  · intro x y z
    obtain ⟨f,rfl⟩ := (input X l a i p).surjective x
    obtain ⟨g,rfl⟩ := (input X l a j q).surjective y
    obtain ⟨g',rfl⟩ := (input X l a j q).surjective z
    rw [← map_add,ho,ho,ho,(cupAdd 𝕂ₗ t.S P p q f f g g').2,map_add,map_add]
  · rcases nd with h|⟨hn,x,y,h⟩
    · exact Or.inl (fun x hx => tr.surjective.comp (h x hx))
    · exact Or.inr ⟨hn,x,y,(map_ne_zero_iff tr tr.injective).mpr h⟩

/-- A nonzero top class survives multiplication by the unit on either side. -/
lemma ends (i : (U).obj (𝟙_ D) ≅ Λ X l) (j : (U).obj (𝟙_ D) ≅ rootsSheaf d X l)
    (m : Pairing X l d) (hm : IsCup X l d a t i (𝟙_ D) j m) (tr : Trace.Eqv d X l) :
    (∃ x y, m 0 2 x y ≠ 0) ∧ (∃ x y, m 2 0 x y ≠ 0) := by
  letI := t.add
  let e := (input X l a j 2).trans tr
  let f := e.symm 1
  have hf : f ≠ 0 := (map_ne_zero_iff e.symm e.symm.injective).mpr one_ne_zero
  have hv : evalPlus 𝕂ₗ 2 (K := ObjK) f ≠ 0 :=
    (map_ne_zero_iff (evalE 𝕂ₗ 2 ObjK) (evalE 𝕂ₗ 2 ObjK).injective).mpr hf
  obtain ⟨_,_,L,R,_,_,h⟩ := t.laws.2.2.2.2.2.1
  obtain ⟨hL,hR⟩ := h 2 (gen D 0) f
  have ev0 (n : ℤ) : evalPlus 𝕂ₗ n (K := Z) 0 = 0 := map_zero (evalE 𝕂ₗ n Z)
  constructor
  · obtain ⟨o,ho⟩ := recover X l d a t i j m hm 0 2
    refine ⟨input X l a i 0 t.w,input X l a j 2 f,?_⟩
    rw [ho t.w f,map_ne_zero_iff o o.injective]
    intro hz
    change cupHom 𝕂ₗ t.S (pair t.adj t.e t.adj.counit t.adj.counit) 0 2 t.w f = 0 at hz
    rw [hz,ev0,map_zero] at hL
    exact hv hL.symm
  · obtain ⟨o,ho⟩ := recover X l d a t i j m hm 2 0
    refine ⟨input X l a i 2 f,input X l a j 0 t.w,?_⟩
    rw [ho f t.w,map_ne_zero_iff o o.injective]
    intro hz
    change cupHom 𝕂ₗ t.S (pair t.adj t.e t.adj.counit t.adj.counit) 2 0 f t.w = 0 at hz
    rw [hz,ev0,map_zero] at hR
    exact hv hR.symm
end

lemma zeroCount (d : rootsDescent.{u}) {k : Type u} [Field k] [IsAlgClosed k]
    {X : Scheme.{u}} (p : X ⟶ Spec (.of k)) [IsIntegral X] [IsIso p.appTop]
    (l : ℕ) [Fact l.Prime] (hu : IsUnit (l : k))
    (z : sections AddCommGrpCat.{u} X ≅ Derived.H AddCommGrpCat.{u} X 0) :
    Nat.card (HA (rootsSheaf d X l) 0) = l := by
  have : NeZero (l : k) := ⟨hu.ne_zero⟩
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot k l
  let b := ((Scheme.ΓSpecIso (.of k)).symm ≪≫ asIso p.appTop).commRingCatIsoToRingEquiv
  let e := (z.app (rootsSheaf d X l)).addCommGroupIsoToAddEquiv
  refine (Nat.card_congr e.symm.toEquiv).trans ?_
  change Nat.card (Additive (rootsOfUnity l Γ(X, ⊤))) = l
  exact (Nat.card_congr Additive.toMul).trans (hζ.map_of_injective b.injective).card_rootsOfUnity

/-- All three products use the same comparison, and the degree trace is fixed
before the choice of a primitive root used to identify the coefficients. -/
theorem result : Specs.GeoVolumeTwo.ETA09.result.{u} := by
  intro d
  obtain ⟨E,cl,sur,bases,cech,_,top⟩ := EtaTrace.result d
  refine ⟨E,cl,sur,bases,cech,?_⟩
  intro k _ _ X p _ _ _ hd l _ hu
  have hl := (Fact.out : l.Prime)
  obtain ⟨hi,_,ht⟩ := top p hd
  obtain ⟨hz,tr,hn,_⟩ := ht l hl hu
  refine ⟨hz,tr,hn,fun _ h => uniqueTrace hn h,?_⟩
  have hyp := (EtaTrace.geometry p hd).2
  have : GeometricallyIntegral p := hyp.2.2.2
  have : IsIso p.appTop := ProperConstants.constants p
  have c₀ : Nat.card (HA (rootsSheaf d X l) 0) = l ^ 1 := by
    rw [pow_one]
    exact zeroCount d p l hu (EtaMiddle.zeroIso (sections AddCommGrpCat.{u} X))
  have c₁ : Nat.card (HA (rootsSheaf d X l) 1) = l ^ (2 * genus p) :=
    (ETA04.curve d (Over.mk p) hyp l hl.pos hu).2
  have c₂ : Nat.card (HA (rootsSheaf d X l) 2) = l ^ 1 := by
    rw [pow_one]
    exact (Nat.card_congr tr.toEquiv).trans (Nat.card_zmod l)
  have : NeZero (l : k) := ⟨hu.ne_zero⟩
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot k l
  obtain ⟨β,_⟩ := EtaKummer.trivialization d k l hl.pos hu ζ hζ X
    ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop).hom
  have ec (q : ℕ) : Nat.card (HA (Λ X l) q) = Nat.card (HA (rootsSheaf d X l) q) :=
    Nat.card_congr ((Derived.H AddCommGrpCat.{u} X q).mapIso β).addCommGroupIsoToAddEquiv.toEquiv
  obtain ⟨r₀,r₁,m₀,h₀,S,T,ad,adj,e,s,w,laws⟩ :=
    EtaCup.cupExists X (cyclicCoefficients X l)
  let t : Data X l := ⟨S,T,ad,adj,e,s,w,laws⟩
  obtain ⟨a,ha,hc,hmatch⟩ := EtaMiddle.comparisonExists X l t
  obtain ⟨i,hi'⟩ := EtaMiddle.unitExists X l
  let j := i ≪≫ β
  obtain ⟨m,hm⟩ := EtaMiddle.existsPairing X l EtaCup.vectorEvaluation
    (EtaCechCup.cechCup.2 X (cyclicCoefficients X l)) d a t i _ j
  have h₁ := hmatch _ i
  have h₂ := hmatch _ j
  refine ⟨r₀,r₁,m₀,h₀,a,t,i,j,m,ha,hc,hi',h₁,h₂,hm,?_⟩
  have he := ends X l d a t i j m hm tr
  have perf := perfectCup X l d a t i j m hm
  refine ⟨perf 0 2 1 tr ((ec 0).trans c₀) c₂ (.inr ⟨rfl,he.1⟩),
    perf 1 1 _ tr ((ec 1).trans c₁) c₁ (.inl ?_),
    perf 2 0 1 tr ((ec 2).trans c₂) c₀ (.inr ⟨rfl,he.2⟩)⟩
  intro x hx
  let c : continuousChange.{u} := EtaDerived.systems.{u}.1
  have hb := EtaCyclicBoundary.result d c p hd l hl hu x hx
  obtain ⟨P,hP⟩ := hb.1
  obtain ⟨Y,r,hr⟩ := (hb.2 P hP).1
  exact (EtaMiddle.onRealization X l d c p hd hu a hc t i hi' _ j m h₁ h₂ hm
    x P hP Y r hr ((hb.2 P hP).2 Y r hr)).1
end GeoVolumeTwo.ETA09
