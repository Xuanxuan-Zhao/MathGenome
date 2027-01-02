import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.CobarWindow
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.CobarBox
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.TowerBoundary
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.CobarCore

noncomputable section
open CategoryTheory MonoidalCategory BraidedCategory Preadditive
universe u
namespace IndexGeometry.TOP05.CobarWindow
open TheoriesSpec AdamsSpec TowerSpec CobarSpec Multiplication Products CobarWindowSpec
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

section
variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
  {X Y Z X' Y' Z' T U V W U' V' W' : C}

def slide (X T Y : C) : (X ⊗ T) ⊗ Y ⟶ (X ⊗ Y) ⊗ T :=
  (α_ X T Y).hom ≫ X ◁ (β_ T Y).hom ≫ (α_ X Y T).inv

@[reassoc] lemma slideLeft (X T U Y V : C) :
    (α_ X T U).hom ▷ (Y ⊗ V) ≫ tensorμ X (T ⊗ U) Y V ≫
      (X ⊗ Y) ◁ (α_ T U V).hom =
    tensorμ (X ⊗ T) U Y V ≫ slide X T Y ▷ (U ⊗ V) ≫
      (α_ (X ⊗ Y) T (U ⊗ V)).hom := by
  simp only [tensorμ, slide, braiding_tensor_left_hom]
  monoidal

def crossShift (U T V : C) : U ⊗ T ⊗ V ⟶ T ⊗ U ⊗ V :=
  (α_ U T V).inv ≫ (β_ U T).hom ▷ V ≫ (α_ T U V).hom

@[reassoc] lemma slideRight (X T U Y V : C) :
    (X ⊗ U) ◁ (α_ Y T V).hom ≫ tensorμ X U Y (T ⊗ V) ≫
      (X ⊗ Y) ◁ crossShift U T V =
    tensorμ X U (Y ⊗ T) V ≫ (α_ X Y T).inv ▷ (U ⊗ V) ≫
      (α_ (X ⊗ Y) T (U ⊗ V)).hom := by
  simp only [tensorμ,crossShift,braiding_tensor_right_hom]
  monoidal

def lift (f : X ⟶ X' ⊗ T) (i : T ⊗ U ⟶ U') :=
  f ▷ U ≫ (α_ X' T U).hom ≫ X' ◁ i

def mix (v : X ⊗ Y ⟶ Z) (m : U ⊗ V ⟶ W) :=
  tensorμ X U Y V ≫ (v ⊗ₘ m)

lemma liftLeft (f : X ⟶ X' ⊗ T) (v : X' ⊗ Y ⟶ Z)
    (i : T ⊗ U ⟶ U') (m : U' ⊗ V ⟶ W') (k : T ⊗ U ⊗ V ⟶ W')
    (h : i ▷ V ≫ m = (α_ T U V).hom ≫ k) :
    lift f i ▷ (Y ⊗ V) ≫ mix v m =
      tensorμ X U Y V ≫ lift (f ▷ Y ≫ slide X' T Y ≫ v ▷ T) k := by
  simp only [lift,mix,comp_whiskerRight,Category.assoc]
  rw [← id_tensorHom X' i,tensorμ_natural_left_assoc,tensorHom_comp_tensorHom,
    id_whiskerRight,Category.id_comp,h]
  rw [show v ⊗ₘ ((α_ T U V).hom ≫ k) =
      (X' ⊗ Y) ◁ (α_ T U V).hom ≫ (v ⊗ₘ k) by
        rw [← id_tensorHom,tensorHom_comp_tensorHom,Category.id_comp],
    slideLeft_assoc,← tensorHom_id f,tensorμ_natural_left_assoc,id_whiskerRight,
    tensorHom_id,associator_naturality_left_assoc]
  simp only [MonoidalCategory.tensorHom_def]

lemma liftRight (f : Y ⟶ Y' ⊗ T) (v : X ⊗ Y' ⟶ Z)
    (i : T ⊗ V ⟶ V') (m : U ⊗ V' ⟶ W') (k : T ⊗ U ⊗ V ⟶ W')
    (h : U ◁ i ≫ m = crossShift U T V ≫ k) :
    (X ⊗ U) ◁ lift f i ≫ mix v m =
      tensorμ X U Y V ≫ lift (X ◁ f ≫ (α_ X Y' T).inv ≫ v ▷ T) k := by
  simp only [lift,mix,whiskerLeft_comp,comp_whiskerRight,Category.assoc]
  rw [← id_tensorHom Y' i,tensorμ_natural_right_assoc,tensorHom_comp_tensorHom,
    whiskerLeft_id,Category.id_comp,h]
  rw [show v ⊗ₘ (crossShift U T V ≫ k) =
      (X ⊗ Y') ◁ crossShift U T V ≫ (v ⊗ₘ k) by
        rw [← id_tensorHom,tensorHom_comp_tensorHom,Category.id_comp],
    slideRight_assoc,← tensorHom_id f,tensorμ_natural_right_assoc,whiskerLeft_id,
    tensorHom_id,associator_naturality_left_assoc]
  simp only [MonoidalCategory.tensorHom_def]

lemma liftPair (v : X ⊗ Y ⟶ Z) (m : U ⊗ V ⟶ W) (f : Z ⟶ Z' ⊗ T)
    (i : T ⊗ W ⟶ W') :
    mix v m ≫ lift f i = tensorμ X U Y V ≫ lift (v ≫ f) (T ◁ m ≫ i) := by
  simp only [mix,lift,MonoidalCategory.tensorHom_def,comp_whiskerRight,whiskerLeft_comp,Category.assoc]
  rw [whisker_exchange_assoc,associator_naturality_right_assoc]
end
section
variable {P : Presentation.{u}} (S : SphereSystem P)

def join (p r n : ℕ) (h : p+r=n) :=
  (S.split p r n (by omega)).inv

def turn (p : ℕ) := (S.split 1 p (p+1:ℕ) (by omega)).inv

lemma joinAssoc (i j k m t d : ℤ) (hm : m = i+j) (ht : t = j+k)
    (hd : d = i+j+k) :
    letI := P.derived
    (S.split i j m hm).inv ▷ S.S k ≫ (S.split m k d (by omega)).inv =
      (α_ (S.S i) (S.S j) (S.S k)).hom ≫ S.S i ◁ (S.split j k t ht).inv ≫
        (S.split i t d (by omega)).inv := by
  let := P.derived
  subst m t d
  rw [← cancel_mono (S.split i (j+k) (i+j+k) (by omega)).hom,
    Category.assoc,← cancel_mono (S.S i ◁ (S.split j k (j+k) rfl).hom)]
  simp only [Category.assoc,← whiskerLeft_comp,
    Iso.inv_hom_id,whiskerLeft_id,Category.comp_id]
  rw [← S.assoc, Iso.inv_hom_id_assoc,← comp_whiskerRight_assoc,Iso.inv_hom_id,
    id_whiskerRight,Category.id_comp]

variable [Preadditive Ho.{u}] [∀ j : ℤ, (homotopy.{u} j).Additive]

lemma turnSwap (p : ℕ) : letI := P.derived
    letI := P.braiding
    (β_ (S.S p) (S.S 1)).hom ≫ turn S p =
      (-1:ℤ)^p • (S.split p 1 (p+1:ℕ) (by omega)).inv := by
  let := P.derived
  let := P.braiding
  have gen (j : ℤ) (h : j = (p:ℤ)+1) :
      (S.split 1 p j (by omega)).hom ≫ (β_ (S.S 1) (S.S p)).hom =
        (-1:ℤ)^p • (S.split p 1 j h).hom := by
    subst j
    apply (S.universal _ _).1
    have e := S.interchange p
    rw [S.suspend] at e
    change (homotopy _).map _ (S.a _) = (homotopy _).map _ (S.a _)
    rw [Functor.map_comp, ConcreteCategory.comp_apply, e, Functor.map_zsmul]
    unfold sign
    simp only [Int.even_coe_nat]
    split
    · rename_i h
      rw [h.neg_one_pow,one_smul]
    · rename_i h
      rw [(Nat.not_even_iff_odd.mp h).neg_one_pow,neg_smul,one_smul]
      rfl
  unfold turn
  rw [← cancel_epi (β_ (S.S 1) (S.S p)).hom,SymmetricCategory.symmetry_assoc,
    ← cancel_epi (S.split 1 p (p+1:ℕ) (by omega)).hom,
    ← Category.assoc,gen, zsmul_comp,comp_zsmul,smul_smul,← mul_pow,
    neg_mul_neg,one_mul,one_pow,one_smul,Iso.hom_inv_id,Iso.hom_inv_id]
  omega

variable (ar : letI := P.derived; ∀ Y : Ho.{u}, (tensorRight Y).Additive)
include ar in
lemma turnRight (p r : ℕ) : letI := P.derived
    letI := P.braiding
    S.S p ◁ turn S r ≫ join S p (r+1) (p+r+1) rfl =
      crossShift (S.S p) (S.S 1) (S.S r) ≫
        ((-1:ℤ)^p • (S.S 1 ◁ join S p r (p+r) rfl ≫ turn S (p+r))) := by
  let := P.derived
  let := P.braiding
  have z {X Y : Ho.{u}} (f : X ⟶ Y) :
      ((-1:ℤ)^p • f) ▷ S.S r = (-1:ℤ)^p • (f ▷ S.S r) :=
    (tensorRight (S.S r)).map_zsmul
  have hh := turnSwap S p
  unfold turn at hh
  unfold join turn crossShift
  rw [comp_zsmul,Category.assoc,Category.assoc,
    ← joinAssoc S 1 p r (p+1:ℕ) (p+r:ℕ) (p+r+1:ℕ) (by omega) (by omega) (by omega),
    ← comp_whiskerRight_assoc,hh,z,zsmul_comp,comp_zsmul,smul_smul,
    ← mul_pow,neg_mul_neg,one_mul,one_pow,one_smul,
    joinAssoc S p 1 r (p+1:ℕ) (r+1:ℕ) (p+r+1:ℕ) (by omega) (by omega) (by omega),
    Iso.inv_hom_id_assoc]
end

section
variable {P : Presentation.{u}} {E : Ho.{u}} {R : StableRing P E}
  {F : Fiber P R} (S : SphereSystem P) (a : Edges S F)
  (v : ∀ p r, smash P (layer F F.U p) (layer F F.U r) ⟶ layer F F.U (p+r))

def edgeD (p : ℕ) := a p ≫ right P (insert P R (stage F F.U (p+1))) (S.S 1)

lemma differential_eq (p : ℕ) :
    letI := P.derived
    CobarWindowSpec.differential S a p = lift (edgeD S a p) (turn S p) := by
  let := P.derived
  unfold CobarWindowSpec.differential lift edgeD turn right
  rw [comp_whiskerRight,Category.assoc,Category.assoc,whisker_exchange,
    Category.assoc,associator_naturality_left_assoc]

def atSum (n p r : ℕ) (e : p+r=n) :
    smash P (layer F F.U p) (layer F F.U r) ⟶ layer F F.U n :=
  v p r ≫ eqToHom (by rw [e])

def Leibniz [Preadditive Ho.{u}] : Prop := letI := P.derived
  letI := P.braiding
  ∀ p r, v p r ≫ edgeD S a (p+r) =
    (edgeD S a p ▷ layer F F.U r ≫ slide _ _ _ ≫
      atSum v (p+r+1) (p+1) r (by omega) ▷ S.S 1) +
    (layer F F.U p ◁ edgeD S a r ≫ (α_ _ _ _).inv ≫
      atSum v (p+r+1) p (r+1) rfl ▷ S.S 1)

variable [Preadditive Ho.{u}] [∀ j : ℤ, (homotopy.{u} j).Additive]
  (ar : letI := P.derived; ∀ Y : Ho.{u}, (tensorRight Y).Additive)
  (al : letI := P.derived; ∀ Y : Ho.{u}, (tensorLeft Y).Additive)

def op (n p r : ℕ) : smash P (A S F p) (A S F r) ⟶ A S F n :=
  letI := P.derived
  letI := P.braiding
  if e : p+r=n then (-1:ℤ)^(p*r) • mix (atSum v n p r e) (join S p r n e) else 0

omit [∀ j : ℤ, (homotopy.{u} j).Additive] in
lemma op_diag (p r : ℕ) : letI := P.derived
    letI := P.braiding
    op S v (p+r) p r = (-1:ℤ)^(p*r) • mix (v p r) (join S p r (p+r) rfl) := by
  rw [op,dite_eq_left rfl,atSum,eqToHom_refl,Category.comp_id]

include ar al in
theorem signed (h : Leibniz S a v) : ChainPair S a v := by
  let := P.derived
  let := P.braiding
  refine ⟨op S v,?_,?_⟩
  · intro n p r e
    subst n
    have j := joinAssoc S 1 p r (p+1:ℕ) (p+r:ℕ) (p+r+1:ℕ)
      (by omega) (by omega) (by omega)
    have l := liftLeft (edgeD S a p) (atSum v (p+r+1) (p+1) r (by omega))
      (turn S p) (join S (p+1) r (p+r+1) (by omega))
      (S.S 1 ◁ join S p r (p+r) rfl ≫ turn S (p+r)) j
    have k := liftRight (edgeD S a r) (atSum v (p+r+1) p (r+1) rfl)
      (turn S r) (join S p (r+1) (p+r+1) rfl)
      ((-1:ℤ)^p • (S.S 1 ◁ join S p r (p+r) rfl ≫ turn S (p+r))) (turnRight S ar p r)
    erw [differential_eq,differential_eq,differential_eq,op_diag S v p r,
      op,dite_eq_left (show p+1+r=p+r+1 by omega),op,dite_eq_left rfl,
      zsmul_comp,comp_zsmul,comp_zsmul,zsmul_comp,l,k,liftPair,h]
    have z {X Y Z : Ho.{u}} (f : X ⟶ Y) (c : ℤ) : Z ◁ (c • f) = c • (Z ◁ f) :=
      (tensorLeft Z).map_zsmul
    have b {X Y Z : Ho.{u}} (f g : X ⟶ Y) : (f+g) ▷ Z = f ▷ Z + g ▷ Z :=
      (tensorRight Z).map_add
    have s (i j : ℕ) : (-1:ℤ)^i * (-1:ℤ)^(j+i) = (-1:ℤ)^j := by
      rw [pow_add,mul_left_comm,← mul_pow,neg_mul_neg,one_mul,one_pow,mul_one]
    simp only [lift,z,b,comp_zsmul,add_comp,comp_add,smul_add,smul_smul,
      Nat.add_mul,Nat.mul_add,one_mul,mul_one,s]
    rw [mul_comm ((-1:ℤ)^(p*r+p)),s]
    rfl
  · intro p r
    rw [op_diag]
    unfold mix
    rw [MonoidalCategory.tensorHom_def',← Category.assoc]
    rfl
end

open TowerRealizationSpec CobarBoxSpec OrthogonalSpec ConvolutionSpec OrthogonalComparison
section
variable {P : Presentation.{u}} {E : Ho.{u}} {R : StableRing P E}
  {F : Fiber P R} {D : Resolution F F.U} {M : Models D}
  {m : smash P F.U F.U ⟶ F.U} {T : Pair D D D m}
  {N : ℕ} {U V O : Window M N} (B : Strict T N U V O)

lemma castSquare {C : Type*} [Category* C] (A H : ℕ → C) (f : ∀ i, A i ⟶ H i)
    {i j : ℕ} (e : i = j) :
    f i ≫ eqToHom (congrArg H e) = eqToHom (congrArg A e) ≫ f j := by
  subst j
  simp

/-- Project the strict product boundary to the next layer in a window. -/
lemma projectBox [Preadditive Ho.{u}] (box : boxType.{u})
    (p r : ℕ) (h : p+r+1 < N) : letI := P.strict
    ∃ (c : Collapse (U.i p ▷ V.B r) (U.p p ▷ V.B r))
      (e : Collapse (U.B p ◁ V.i r) (U.B p ◁ V.p r)),
      (Q P).map (B.g p r) ≫ boundary P (O.collapse (p+r) (by omega)) ≫
        (suspQ P).map (O.p (p+r+1)) =
      (boundary P c ≫ (suspQ P).map (U.p (p+1) ▷ V.B r ≫
        B.g (p+1) r ≫ eqToHom (congrArg O.B (Nat.succ_add p r)))) +
      (boundary P e ≫ (suspQ P).map (U.B p ◁ V.p (r+1) ≫ B.g p (r+1))) := by
  let := P.strict
  refine box P _ _ (U.quotient p (by omega)) (V.quotient r (by omega))
    (O.cofB (p+r+1)) (B.f p r) (B.g p r)
    (B.f (p+1) r ≫ eqToHom (congrArg O.A (Nat.succ_add p r))) (B.f p (r+1))
    _ _ ?_ (B.snd p r (by omega)) (B.quot p r (by omega)) ?_ ?_ ?_
  · rw [Category.assoc,B.fst p r (by omega)]
  · rw [B.fst p (r+1) h,← Category.assoc (_ ◁ V.i r),B.snd (p+1) r (by omega),Category.assoc,
      castSquare (fun i => O.A (i+1)) O.A O.i (Nat.succ_add p r)]
    rfl
  · rw [← Category.assoc,← MonoidalCategory.tensorHom_def',← Category.assoc,B.quot (p+1) r (by omega),
      Category.assoc,castSquare O.A O.B O.p (Nat.succ_add p r),Category.assoc]
  · rw [← Category.assoc,← MonoidalCategory.tensorHom_def,B.quot p (r+1) h]
    rfl
end

open JointGeometry.StableExact.Specs JointGeometry.Spectra.Specs
open TowerRealization.FilteredSmash TowerBoundary HomotopicalAlgebra
open IndexGeometry.TOP05.Sequential
section
variable {P : Presentation.{u}} {A B C Z : Sp.{u}} {i : A ⟶ B} {q : B ⟶ C}

/-- The strict boundary seen from the orthogonal localization. -/
def raw (P : Presentation.{u}) (c : Collapse i q) :=
  (restrictIso P).hom.app C ≫ boundary P c

@[reassoc] lemma rawNat {A' B' C' : Sp.{u}} {i' : A' ⟶ B'} {q' : B' ⟶ C'}
    (c : Collapse i q) (c' : Collapse i' q')
    {x : A ⟶ A'} {y : B ⟶ B'} {z : C ⟶ C'}
    (s : i ≫ y = x ≫ i') (r : q ≫ z = y ≫ q') :
    orthQ.map z ≫ raw P c' = raw P c ≫ (suspQ P).map x := by
  unfold raw
  rw [← Category.assoc,(restrictIso P).hom.naturality,Category.assoc,
    CobarBox.natural P c c' s r,Category.assoc]

lemma coneInvert (S : SphereSystem P) (R : ConeOver P A) : IsIso (raw P R.o) := by
  have w : stableEquivalences (convenientBoundary (restriction.map R.i)) := by
    intro n
    obtain ⟨j,rfl⟩ : ∃ j : ℤ, n = j+1 := ⟨n-1,by omega⟩
    let hs := S.cal.hs
    let g := hs.choose (restriction.obj A).obj j
    let u := coneIso R.o (j+1)
    have hd : IsIso (δ R.o hs (j+1) j rfl) :=
      (ConcreteCategory.isIso_iff_bijective _).mpr (δ_bijective _ R.null _ _ _ _)
    change IsIso ((stableGroupFunctor (j+1)).map (convenientBoundary (restriction.map R.i)))
    have e : (stableGroupFunctor (j+1)).map (convenientBoundary (restriction.map R.i)) =
        u.hom ≫ δ R.o hs (j+1) j rfl ≫ g.hom := by
      change _ = u.hom ≫ (u.inv ≫ _ ≫ g.inv) ≫ g.hom
      erw [Category.assoc,Category.assoc,u.hom_inv_id_assoc,g.inv_hom_id,Category.comp_id]
      rfl
    rw [e]
    infer_instance
  have := seqInverts P w
  have := seqInverts P (f := R.o.c) R.o.iso
  unfold raw CobarBoxSpec.boundary
  infer_instance

variable {S : SphereSystem P} {R : UnitCone P} (J : Aligned R S)

def unitIso (a : cofObj P A) : orthQ.obj (suspended R a).Q ≅ smash P (S.S 1) (orthQ.obj A) :=
  productIso P R.toConeOver.cofQ a J.t (Iso.refl _)

def tipIso (a : cofObj P A) : smash P (S.S 1) (orthQ.obj A) ≅ (suspQ P).obj A :=
  letI := coneInvert S (suspended R a)
  (unitIso J a).symm ≪≫ asIso (raw P (suspended R a).o)

def normal (a : cofObj P A) (c : Collapse i q) :=
  raw P c ≫ (tipIso J a).inv

lemma unitNormal (a : cofObj P A) :
    normal J a (suspended R a).o = (unitIso J a).hom := by
  let := coneInvert S (suspended R a)
  simp only [normal,tipIso,Iso.trans_inv,asIso_inv,Iso.symm_inv,IsIso.hom_inv_id_assoc]

lemma tipNat (a : cofObj P A) (b : cofObj P B) (f : A ⟶ B) :
    letI := P.derived
    S.S 1 ◁ orthQ.map f ≫ (tipIso J b).hom =
      (tipIso J a).hom ≫ (suspQ P).map f := by
  let := P.strict
  let := P.derived
  have m := productNat P R.toConeOver.cofQ a R.toConeOver.cofQ b
    (a := J.t) (b := Iso.refl _) (c := J.t) (d := Iso.refl _)
    (f := 𝟙 _) (g := f) (i := 𝟙 _) (j := orthQ.map f)
    (by simp) (by simp)
  rw [id_tensorHom,id_tensorHom] at m
  have e := rawNat (P := P) (suspended R a).o (suspended R b).o
    (x := f) (y := R.B ◁ f) (z := R.Q ◁ f) (by
      change coneIn R A ≫ R.B ◁ f = f ≫ coneIn R B
      unfold coneIn
      erw [Category.assoc,← whisker_exchange,← Category.assoc,
        ← leftUnitor_inv_naturality,Category.assoc]) (by exact (whisker_exchange R.p f).symm)
  apply (cancel_epi (unitIso J a).hom).mp
  change _ ≫ _ ≫ (unitIso J b).inv ≫ _ = _ ≫ ((unitIso J a).inv ≫ _) ≫ _
  erw [← Category.assoc,← m,Category.assoc,Iso.hom_inv_id_assoc,
    Category.assoc (unitIso J a).inv,Iso.hom_inv_id_assoc]
  exact e

lemma underRaw {D : ConeOver P A} (t : Under P i q D) (o : Collapse i q) :
    orthQ.map t.u ≫ raw P D.o = raw P o := by
  rw [rawNat o D.o (x := 𝟙 _) (t.left.trans (Category.id_comp _).symm) t.right,
    CategoryTheory.Functor.map_id,Category.comp_id]

lemma underRight {D : ConeOver P A} (t : Under P i q D) :
    letI := P.strict
    ∀ (o : Collapse (i ▷ Z) (q ▷ Z)) (s : Collapse (D.i ▷ Z) (D.p ▷ Z)),
      orthQ.map (t.u ▷ Z) ≫ raw P s = raw P o := by
  let := P.strict
  intro o s
  rw [rawNat o s (x := 𝟙 _) (y := t.v ▷ Z)
    (by rw [← comp_whiskerRight,t.left,Category.id_comp])
    (by rw [← comp_whiskerRight,t.right,comp_whiskerRight]),CategoryTheory.Functor.map_id,Category.comp_id]

lemma underLeft {D : ConeOver P A} (t : Under P i q D) :
    letI := P.strict
    ∀ (o : Collapse (Z ◁ i) (Z ◁ q)) (s : Collapse (Z ◁ D.i) (Z ◁ D.p)),
      orthQ.map (Z ◁ t.u) ≫ raw P s = raw P o := by
  let := P.strict
  intro o s
  rw [rawNat o s (x := 𝟙 _) (y := Z ◁ t.v)
    (by rw [← MonoidalCategory.whiskerLeft_comp,t.left,Category.id_comp])
    (by rw [← MonoidalCategory.whiskerLeft_comp,t.right,MonoidalCategory.whiskerLeft_comp]),
    CategoryTheory.Functor.map_id,Category.comp_id]

lemma underInvert (S : SphereSystem P) {D G : ConeOver P A} (t : Under P D.i D.p G) :
    IsIso (orthQ.map t.u) := by
  have := coneInvert S D
  have := coneInvert S G
  have h := underRaw t D.o
  exact IsIso.of_isIso_fac_right (show orthQ.map t.u ≫ raw P G.o = raw P D.o from h)

lemma unitFirst (a : cofObj P A) (z : cofObj P Z) :
    letI := P.strict
    letI := P.derived
    ∀ (c : Collapse ((suspended R a).i ▷ Z) ((suspended R a).p ▷ Z)),
      (tensorComparison P (suspended R a).cofQ z).hom ≫ normal J (tc a z) c =
        normal J a (suspended R a).o ▷ orthQ.obj Z ≫ (α_ _ _ _).hom ≫
          S.S 1 ◁ (tensorComparison P a z).hom := by
  let := P.strict
  let := P.derived
  intro c
  have h := rawNat (P := P) c (suspended R (tc a z)).o (x := 𝟙 _) (y := (α_ R.B A Z).hom)
    (z := (α_ R.Q A Z).hom) (by
      change coneIn R A ▷ Z ≫ _ = 𝟙 _ ≫ coneIn R (A ⊗ Z)
      unfold coneIn
      erw [Category.id_comp,comp_whiskerRight,Category.assoc,
        associator_naturality_left,← Category.assoc]
      congr 1
      monoidal) (associator_naturality_left R.p A Z)
  rw [CategoryTheory.Functor.map_id,Category.comp_id] at h
  have e : normal J (tc a z) c = orthQ.map (α_ R.Q A Z).hom ≫ (unitIso J (tc a z)).hom := by
    rw [← unitNormal,normal,normal,← h,Category.assoc]
  rw [unitNormal,e,← cancel_epi ((unitIso J a).inv ▷ orthQ.obj Z),
    ← comp_whiskerRight_assoc,Iso.inv_hom_id,id_whiskerRight,Category.id_comp]
  have w := packQ_assoc R.toConeOver.cofQ a z J.t.inv (𝟙 _) (𝟙 _)
  simp only [packQ,tensorHom_id,id_whiskerRight,Category.id_comp,comp_whiskerRight,Category.assoc] at w
  rw [MonoidalCategory.tensorHom_def,Category.assoc (J.t.inv ▷ _)] at w
  apply (cancel_mono (unitIso J (tc a z)).inv).mp
  simp only [Category.assoc,Iso.hom_inv_id,Category.comp_id]
  unfold unitIso productIso
  simp only [Iso.trans_inv,Iso.symm_inv,tensorIso_inv,Iso.refl_inv,tensorHom_id,
    comp_whiskerRight,Category.assoc]
  rw [← Category.assoc _ _ (tensorComparison P _ _).hom,whisker_exchange,Category.assoc]
  exact w

lemma unitSecond (a : cofObj P A) (z : cofObj P Z) :
    letI := P.strict
    letI := P.derived
    letI := P.braiding
    ∀ (c : Collapse (Z ◁ (suspended R a).i) (Z ◁ (suspended R a).p)),
      (tensorComparison P z (suspended R a).cofQ).hom ≫ normal J (tc z a) c =
        orthQ.obj Z ◁ normal J a (suspended R a).o ≫ swapIn _ _ _ ≫
          S.S 1 ◁ (tensorComparison P z a).hom := by
  let := P.strict
  let := P.sym
  let := P.derived
  let := P.braiding
  intro c
  have nat {X Y : Sp.{u}} (g : X ⟶ Y) :
      Z ◁ (g ▷ A) ≫ swapIn Z Y A = swapIn Z X A ≫ g ▷ (Z ⊗ A) := by
    simpa only [id_tensorHom,tensorHom_id,id_whiskerRight,MonoidalCategory.whiskerLeft_id] using
      swapIn_nat (𝟙 Z) g (𝟙 A)
  have h := rawNat (P := P) c (suspended R (tc z a)).o (x := 𝟙 _) (y := swapIn Z R.B A)
    (z := swapIn Z R.Q A) (by
      change Z ◁ coneIn R A ≫ _ = 𝟙 _ ≫ coneIn R (Z ⊗ A)
      unfold coneIn
      erw [Category.id_comp,MonoidalCategory.whiskerLeft_comp,Category.assoc,
        nat,← Category.assoc,swapIn_unit]
      ) (nat R.p)
  rw [CategoryTheory.Functor.map_id,Category.comp_id] at h
  have e : normal J (tc z a) c = orthQ.map (swapIn Z R.Q A) ≫ (unitIso J (tc z a)).hom := by
    rw [← unitNormal,normal,normal,← h,Category.assoc]
  rw [unitNormal,e,← cancel_epi (orthQ.obj Z ◁ (unitIso J a).inv),
    ← whiskerLeft_comp_assoc,Iso.inv_hom_id,whiskerLeft_id,Category.id_comp]
  have w := packQ_swap z R.toConeOver.cofQ a (𝟙 _) J.t.inv (𝟙 _)
  simp only [packQ,tensorHom_id,id_whiskerRight,id_tensorHom,Category.id_comp,Category.assoc] at w
  rw [MonoidalCategory.tensorHom_def,Category.assoc (J.t.inv ▷ _)] at w
  apply (cancel_mono (unitIso J (tc z a)).inv).mp
  simp only [Category.assoc,Iso.hom_inv_id,Category.comp_id]
  unfold unitIso productIso
  simp only [Iso.trans_inv,Iso.symm_inv,tensorIso_inv,Iso.refl_inv,tensorHom_id
    ]
  rw [← Category.assoc _ _ (tensorComparison P _ _).hom,whisker_exchange,Category.assoc]
  exact w

lemma throughFirst (a : cofObj P A) (d : cofObj P C) (z : cofObj P Z)
    {G : ConeOver P A} (t : Under P i q G) (o : Collapse i q) :
    letI := P.strict
    letI := P.derived
    ∀ (c : Collapse (i ▷ Z) (q ▷ Z)) (s : Collapse (G.i ▷ Z) (G.p ▷ Z)),
      (tensorComparison P d z).hom ≫ normal J (tc a z) c =
        (orthQ.map t.u ▷ orthQ.obj Z) ≫ (tensorComparison P G.cofQ z).hom ≫ normal J (tc a z) s ∧
      normal J a o ▷ orthQ.obj Z =
        orthQ.map t.u ▷ orthQ.obj Z ≫ normal J a G.o ▷ orthQ.obj Z := by
  let := P.strict
  let := P.derived
  intro c s
  have w := tensorNat P d z G.cofQ z t.u (𝟙 Z)
  rw [tensorHom_id,CategoryTheory.Functor.map_id,tensorHom_id] at w
  unfold normal
  rw [← Category.assoc _ (tensorComparison P G.cofQ z).hom,w,Category.assoc,
    ← Category.assoc (orthQ.map _),underRight t c s,← comp_whiskerRight,
    ← Category.assoc (orthQ.map t.u),underRaw t o]
  exact ⟨rfl,rfl⟩

lemma normalFirst (a : cofObj P A) (d : cofObj P C) (z : cofObj P Z)
    (co : letI := P.model; SmashSpec.cofiber i q) (o : Collapse i q) :
    letI := P.strict
    letI := P.derived
    ∀ (c : Collapse (i ▷ Z) (q ▷ Z)),
      (tensorComparison P d z).hom ≫ normal J (tc a z) c =
        normal J a o ▷ orthQ.obj Z ≫ (α_ _ _ _).hom ≫
          S.S 1 ◁ (tensorComparison P a z).hom := by
  let := P.strict
  let := P.derived
  intro c
  let D := suspended R a
  obtain ⟨G,g⟩ := commonCone P A a
  obtain ⟨t⟩ := g co
  obtain ⟨u⟩ := g D.cof
  obtain ⟨s⟩ := (coneTensors G z).1
  obtain ⟨v⟩ := (coneTensors D z).1
  have := underInvert S (D := D) u
  obtain ⟨l,r⟩ := throughFirst J a d z t o c s
  obtain ⟨x,y⟩ := throughFirst J a D.cofQ z u D.o v s
  have w := unitFirst J a z v
  erw [x,y,Category.assoc] at w
  rw [l,r,Category.assoc,(cancel_epi (orthQ.map u.u ▷ orthQ.obj Z)).mp w]
lemma throughSecond (a : cofObj P A) (d : cofObj P C) (z : cofObj P Z)
    {G : ConeOver P A} (t : Under P i q G) (o : Collapse i q) :
    letI := P.strict
    letI := P.derived
    letI := P.braiding
    ∀ (c : Collapse (Z ◁ i) (Z ◁ q)) (s : Collapse (Z ◁ G.i) (Z ◁ G.p)),
      (tensorComparison P z d).hom ≫ normal J (tc z a) c =
        (orthQ.obj Z ◁ orthQ.map t.u) ≫ (tensorComparison P z G.cofQ).hom ≫ normal J (tc z a) s ∧
      orthQ.obj Z ◁ normal J a o =
        orthQ.obj Z ◁ orthQ.map t.u ≫ orthQ.obj Z ◁ normal J a G.o := by
  let := P.strict
  let := P.derived
  let := P.braiding
  intro c s
  have w := tensorNat P z d z G.cofQ (𝟙 Z) t.u
  rw [id_tensorHom,CategoryTheory.Functor.map_id,id_tensorHom] at w
  unfold normal
  rw [← Category.assoc _ (tensorComparison P z G.cofQ).hom,w,Category.assoc,
    ← Category.assoc (orthQ.map _),underLeft t c s,← whiskerLeft_comp,
    ← Category.assoc (orthQ.map t.u),underRaw t o]
  exact ⟨rfl,rfl⟩

lemma normalSecond (a : cofObj P A) (d : cofObj P C) (z : cofObj P Z)
    (co : letI := P.model; SmashSpec.cofiber i q) (o : Collapse i q) :
    letI := P.strict
    letI := P.derived
    letI := P.braiding
    ∀ (c : Collapse (Z ◁ i) (Z ◁ q)),
      (tensorComparison P z d).hom ≫ normal J (tc z a) c =
        orthQ.obj Z ◁ normal J a o ≫ swapIn _ _ _ ≫
          S.S 1 ◁ (tensorComparison P z a).hom := by
  let := P.strict
  let := P.derived
  let := P.braiding
  intro c
  let D := suspended R a
  obtain ⟨G,g⟩ := commonCone P A a
  obtain ⟨t⟩ := g co
  obtain ⟨u⟩ := g D.cof
  obtain ⟨s⟩ := (coneTensors G z).2
  obtain ⟨v⟩ := (coneTensors D z).2
  have := underInvert S (D := D) u
  obtain ⟨l,r⟩ := throughSecond J a d z t o c s
  obtain ⟨x,y⟩ := throughSecond J a D.cofQ z u D.o v s
  have w := unitSecond J a z v
  erw [x,y,Category.assoc] at w
  rw [l,r,Category.assoc,(cancel_epi (orthQ.obj Z ◁ orthQ.map u.u)).mp w]
end

section
variable {P : Presentation.{u}} {S : SphereSystem P} {R : UnitCone P} (J : Aligned R S)
  {A B : Sp.{u}}

def oldTip (S : SphereSystem P) (A : Sp.{u}) : smash P (S.S 1) (orthQ.obj A) ≅ (suspQ P).obj A :=
  letI := P.derived
  (tensorLeft (S.S 1)).mapIso ((restrictIso P).app A) ≪≫ S.cal.compare.app _

lemma oldNat (S : SphereSystem P) (f : A ⟶ B) : letI := P.derived
    S.S 1 ◁ orthQ.map f ≫ (oldTip S B).hom =
      (oldTip S A).hom ≫ (suspQ P).map f := by
  let := P.derived
  change (tensorLeft _).map _ ≫ (tensorLeft _).map _ ≫ _ = (_ ≫ _) ≫ _
  erw [← Functor.map_comp_assoc,(restrictIso P).hom.naturality,
    Functor.map_comp,Category.assoc,Category.assoc,S.cal.compare.hom.naturality (restriction.map f)]
  rfl

lemma adjustment : letI := P.derived
    ∃ γ : tensorLeft (S.S 1) ≅ tensorLeft (S.S 1),
      ∀ {A : Sp.{u}} (a : cofObj P A),
        γ.hom.app (orthQ.obj A) = (oldTip S A).hom ≫ (tipIso J a).inv := by
  let := P.model
  let := P.derived
  have : orthQ.{u}.IsLocalization (weakEquivalences Sp.{u}) := by
    rw [P.weak_eq]
    exact inferInstanceAs (orthWeak.Q.IsLocalization orthWeak)
  let L := CofibrantObject.ι ⋙ orthQ.{u}
  let W := weakEquivalences (CofibrantObject Sp.{u})
  let G := tensorLeft (S.S 1)
  let β : L ⋙ G ≅ L ⋙ G := NatIso.ofComponents
    (fun A => oldTip S A.obj ≪≫ (tipIso J A.property).symm) (by
      intro A B f
      apply (cancel_mono (tipIso J B.property).hom).mp
      simp only [Iso.trans_hom,Iso.symm_hom,Category.assoc,Iso.inv_hom_id,Category.comp_id]
      erw [tipNat J A.property B.property f.hom,Iso.inv_hom_id_assoc,oldNat S f.hom])
  refine ⟨Localization.liftNatIso L W (L ⋙ G) (L ⋙ G) G G β,?_⟩
  intro A ha
  change (Localization.liftNatIso L W (L ⋙ G) (L ⋙ G) G G β).hom.app (L.obj ⟨A,ha⟩) = _
  rw [Localization.liftNatIso_hom,Localization.liftNatTrans_app]
  change 𝟙 _ ≫ _ ≫ 𝟙 _ = _
  rw [Category.id_comp,Category.comp_id]
  rfl

variable {E : Ho.{u}} {H : StableRing P E} {F : Fiber P H} {D : Resolution F F.U}
  (K : TowerRealization.FilteredSmash.Calibration D)
  (γ : letI := P.derived; tensorLeft (S.S 1) ≅ tensorLeft (S.S 1))

def alignedEdge (p : ℕ) :=
  TowerSpheres.connecting S.cal (K.cone p) ≫ γ.hom.app (stage F F.U (p+1))

lemma chartEdge {N : ℕ} (U : Chart K N) (p : ℕ) (h : p < N) :
    letI := P.derived
    (U.b p).hom ≫ TowerSpheres.connecting S.cal (K.cone p) =
      raw P (U.c p h) ≫ (oldTip S _).inv ≫ S.S 1 ◁ (U.idAt.a (p+1)).hom := by
  let := P.model
  let := P.derived
  let o := U.c p h
  have := seqInverts P (f := o.c) o.iso
  apply (cancel_epi ((seq P).map o.c ≫ (restrictIso P).inv.app _)).mp
  have r : (U.idAt.a (p+1)).hom = orthQ.map (U.r.π (p+1)) ≫ (K.v.a (p+1)).hom := rfl
  rw [← Category.assoc _ (U.b p).hom,Category.assoc _ _ (U.b p).hom,U.eqn p h]
  unfold TowerSpheres.connecting raw CobarBoxSpec.boundary
  simp only [TowerRealization.FilteredSmash.Calibration.cone,Iso.trans_inv,Iso.symm_inv,Iso.symm_hom,
    Iso.app_inv,Category.assoc,Iso.hom_inv_id_assoc,Iso.inv_hom_id_app_assoc,r]
  erw [IsIso.hom_inv_id_assoc,← Functor.map_comp_assoc,RealizationFiber.cm_boundary,
    Functor.map_comp,Category.assoc,S.cal.compare.inv.naturality_assoc (restriction.map (U.r.π (p+1)))]
  unfold oldTip
  simp only [Iso.trans_inv,Iso.app_inv,Functor.mapIso_inv,Category.assoc]
  simp only [Functor.comp_map,Functor.map_comp]
  have m := congrArg (tensorLeft (S.S 1)).map ((restrictIso P).inv.naturality (U.r.π (p+1)))
  simp only [Functor.map_comp,Functor.comp_map] at m
  erw [← Category.assoc _ _ ((tensorLeft _).map (K.v.a (p+1)).hom),m,Category.assoc]
  rw [whiskerLeft_comp]
  rfl

variable (adj : ∀ {A : Sp.{u}} (a : cofObj P A),
    γ.hom.app (orthQ.obj A) = (oldTip S A).hom ≫ (tipIso J a).inv)

include adj in
lemma chartNormal {N : ℕ} (U : Chart K N) (p : ℕ) (h : p < N) :
    letI := P.derived
    (U.b p).hom ≫ alignedEdge K γ p =
      normal J (U.window le_rfl |>.cof (p+1)) (U.c p h) ≫ S.S 1 ◁ (U.idAt.a (p+1)).hom := by
  let := P.model
  let := P.derived
  rw [alignedEdge,← Category.assoc,chartEdge K U p h,Category.assoc,Category.assoc]
  erw [γ.hom.naturality (U.idAt.a (p+1)).hom, adj (U.S.cof (p+1))]
  simp only [normal,Category.assoc,Iso.inv_hom_id_assoc]
  rfl
end

section
variable {P : Presentation.{u}} {S : SphereSystem P} {R : UnitCone P} (J : Aligned R S)
  {A B C : Sp.{u}} {i : A ⟶ B} {q : B ⟶ C}

def read (a : cofObj P A) (o : Collapse i q) (j : ℤ) :=
  ((piIso (j+1)).app C).inv ≫ (homotopy (j+1)).map (normal J a o) ≫
    (S.cal.shift j).inv.app (orthQ.obj A)

lemma unitRead (a : cofObj P A) (j : ℤ) :
    read J a (suspended R a).o j =
      δ (suspended R a).o S.cal.hs (j+1) j rfl ≫ ((piIso j).app A).inv := by
  have e : (S.cal.shift j).inv.app (orthQ.obj A) = (unitDesuspend R J.t a S.cal.hs j).hom := by
    rw [← cancel_epi ((S.cal.shift j).hom.app (orthQ.obj A)),Iso.hom_inv_id_app,J.shift a,
      Iso.inv_hom_id]
  rw [read,unitNormal,e,← Category.assoc]
  change (unitComparison R J.t a (j+1)).hom ≫
    (unitComparison R J.t a (j+1)).inv ≫ _ = _
  rw [Iso.hom_inv_id_assoc]
  rfl

lemma underRead (a : cofObj P A) {G : ConeOver P A} (t : Under P i q G)
    (o : Collapse i q) (j : ℤ) :
    (π (j+1)).map t.u ≫ read J a G.o j = read J a o j := by
  unfold read normal
  erw [← Category.assoc,(piIso (j+1)).inv.naturality t.u,Category.assoc,Functor.comp_map,
    ← Functor.map_comp_assoc,← Category.assoc (orthQ.map t.u),underRaw t o]
  rfl

lemma readNormal (a : cofObj P A) (co : letI := P.model; SmashSpec.cofiber i q)
    (o : Collapse i q) (hs : HS.{u}) (j : ℤ) :
    read J a o j = δ o hs (j+1) j rfl ≫ ((piIso j).app A).inv := by
  have e : hs = S.cal.hs := Subsingleton.elim _ _
  subst hs
  let D := suspended R a
  obtain ⟨G,g⟩ := commonCone P A a
  obtain ⟨t⟩ := g co
  obtain ⟨u⟩ := g D.cof
  have epi : Epi ((π (j+1)).map u.u) := by
    have := underInvert S (D := D) u
    have h := (piIso (j+1)).hom.naturality u.u
    have m : (π (j+1)).map u.u = ((piIso (j+1)).app D.Q).inv ≫ (homotopy (j+1)).map (orthQ.map u.u) ≫ ((piIso (j+1)).app G.Q).hom := by
      erw [h,Iso.inv_hom_id_assoc]
    rw [m]
    infer_instance
  rw [← underRead J a t o,← t.boundary o,Category.assoc]
  congr 1
  rw [← cancel_epi ((π (j+1)).map u.u),underRead J a u D.o,
    ← Category.assoc,u.boundary D.o]
  exact unitRead J a j
end

open Tower.Completed
section
variable {P : Presentation.{u}} {S : SphereSystem P} {R : UnitCone P} (J : Aligned R S)
  {E : Ho.{u}} {H : StableRing P E} {F : Fiber P H} {D : Resolution F F.U}
  {K : TowerRealization.FilteredSmash.Calibration D} (A : System K)
  (γ : letI := P.derived; tensorLeft (S.S 1) ≅ tensorLeft (S.S 1))
  (adj : ∀ {X : Sp.{u}} (a : cofObj P X),
    γ.hom.app (orthQ.obj X) = (oldTip S X).hom ≫ (tipIso J a).inv)

def rotated (K : TowerRealization.FilteredSmash.Calibration D) : Edges S F :=
  letI := P.derived
  letI := P.braiding
  fun p => alignedEdge K γ p ≫ (β_ _ _).inv

include adj in
lemma readsEdge (p : ℕ) (j : ℤ) :
    (homotopy (j+1)).map (alignedEdge K γ p) ≫ (S.cal.shift j).inv.app _ =
      delta ((data A).model.cone p) (data A).model.hs (data A).model.e (j+1) j rfl := by
  let := P.derived
  let U := (A.win p).window le_rfl
  have h : p < p+1 := Nat.lt_succ_self _
  have he : (U.b p).hom ≫ alignedEdge K γ p =
      normal J (U.cof (p+1)) (U.collapse p h) ≫ S.S 1 ◁ (U.a (p+1)).hom :=
    chartNormal J K γ adj (A.win p) p h
  apply (cancel_epi (TowerBoundary.layerIso U p (j+1)).hom).mp
  refine Eq.trans ?_ (δ_window U p h (j+1) j rfl).symm
  have r := readNormal J (U.cof (p+1)) (U.quotient p h) (U.collapse p h) K.model.hs j
  unfold read at r
  simp only [TowerBoundary.layerIso,stageIso,Iso.trans_hom,Iso.symm_hom,
    Functor.mapIso_hom,Category.assoc]
  erw [← Functor.map_comp_assoc,he,Functor.map_comp,Category.assoc,
    (S.cal.shift j).inv.naturality (U.a (p+1)).hom,
    ← Category.assoc _ _ ((homotopy j).map _),← Category.assoc _ _ ((homotopy j).map _),
    r,Category.assoc]

def twist (S : SphereSystem P)
    (γ : letI := P.derived; tensorLeft (S.S 1) ≅ tensorLeft (S.S 1)) (X : Ho.{u}) :
    smash P X (S.S 1) ≅ smash P X (S.S 1) :=
  letI := P.derived
  letI := P.braiding
  β_ X (S.S 1) ≪≫ γ.app X ≪≫ (β_ X (S.S 1)).symm

lemma rotated_eq (p : ℕ) :
    rotated γ K p = Cobar.edge S.cal (K.cone p) ≫ (twist S γ _).hom := by
  let := P.derived
  let := P.braiding
  simp only [rotated,alignedEdge,TowerSpheres.connecting,Cobar.edge,Cobar.tip,twist,
    Iso.trans_inv,Iso.trans_hom,Iso.symm_hom,Iso.app_inv,Functor.mapIso_inv,
    Category.assoc,Iso.inv_hom_id_assoc]
  rfl

lemma twistNat {X Y : Ho.{u}} (f : X ⟶ Y) :
    (twist S γ X).hom ≫ right P f (S.S 1) =
      right P f (S.S 1) ≫ (twist S γ Y).hom := by
  let := P.derived
  let := P.braiding
  simp only [twist,Iso.trans_hom,Iso.symm_hom,Iso.app_hom,right,Category.assoc]
  erw [braiding_naturality_left_assoc,← braiding_inv_naturality_right,
    γ.hom.naturality_assoc]
  rfl

variable [Preadditive Ho.{u}]

include adj in
lemma oriented :
    Compatible S (data A) (rotated γ K) ∧
    (∀ p, step F F.U p (D.localStage p) ≫ insert P H (stage F F.U p) = 0) ∧
    (∀ p, insert P H (stage F F.U p) ≫ rotated γ K p = 0) ∧
    (∀ p, rotated γ K p ≫ right P (step F F.U p (D.localStage p)) (S.S 1) = 0) := by
  let := P.derived
  let := P.braiding
  let : MonObj E := H
  obtain ⟨pr,_⟩ := Triangles.additive.{u}
  let adj' := RightBasis.leftAdjoints P
  have left (Y : Ho.{u}) : (tensorLeft Y).IsLeftAdjoint :=
    Functor.isLeftAdjoint_of_iso (tensorLeftIsoTensorRight Y).symm
  have tr (p : ℕ) := Cobar.outTriangle Triangles.exactness pr S.cal (K.cone p)
  refine ⟨⟨?_,?_⟩,fun p => (tr p).1.zero,?_,?_⟩
  · intro p
    obtain ⟨w⟩ := Cobar.edgeSplit H S.cal (K.cone p) Triangles.exactness pr left adj'
    let u := (α_ E (stage F F.U (p+1)) (S.S 1)) ≪≫
      (tensorLeft E).mapIso (twist S γ (stage F F.U (p+1))) ≪≫
      (α_ E (stage F F.U (p+1)) (S.S 1)).symm
    have e : Cobar.peel (P := P) (E := E) (Y := stage F F.U p)
        (Cobar.edge S.cal (K.cone p)) 1 ≫ u.hom =
        E ◁ rotated γ K p ≫ (α_ E (stage F F.U (p+1)) (S.S 1)).inv := by
      rw [rotated_eq,whiskerLeft_comp]
      change (_ ≫ (α_ _ _ _).inv) ≫ (α_ _ _ _).hom ≫ _ ≫ _ = _
      rw [Category.assoc,Iso.inv_hom_id_assoc,Category.assoc]
      rfl
    have w' := w.move u
    rw [e] at w'
    exact ⟨w'.s,w'.ir,w'.ib,w'.sr,w'.sb,w'.sum⟩
  · intro p j x
    have e := readsEdge J A γ adj p j
    unfold rotated
    erw [← ConcreteCategory.comp_apply,← ConcreteCategory.comp_apply,← Category.assoc,← Functor.map_comp,Category.assoc,
      Iso.inv_hom_id,Category.comp_id,e]
    rfl
  · intro p
    rw [rotated_eq,← Category.assoc,(tr p).2.1.zero,Limits.zero_comp]
  · intro p
    erw [rotated_eq,Category.assoc,twistNat,← Category.assoc,(tr p).2.2.zero,Limits.zero_comp]
end

section
variable {P : Presentation.{u}} {S : SphereSystem P} {R : UnitCone P} (J : Aligned R S)
  {A B C W : Sp.{u}} {i : A ⟶ B} {q : B ⟶ C}

lemma normalizePost (o : Collapse i q) (a : cofObj P A) (z : cofObj P W) (f : A ⟶ W) :
    letI := P.derived
    (restrictIso P).hom.app C ≫ (CobarBoxSpec.boundary P o ≫ (suspQ P).map f) ≫
      (tipIso J z).inv = normal J a o ≫ S.S 1 ◁ orthQ.map f := by
  let := P.derived
  rw [← cancel_mono (tipIso J z).hom,normal,raw]
  simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id,tipNat J a z f,
    Iso.inv_hom_id_assoc]

lemma normalizeBox [Preadditive Ho.{u}]
    {X Y D G L : Sp.{u}} {j : X ⟶ Y} {p : Y ⟶ C} {k : D ⟶ G} {r : G ⟶ L}
    (a : cofObj P A) (x : cofObj P X) (d : cofObj P D) (w : cofObj P W)
    (o : Collapse i q) (s : Collapse j p) (t : Collapse k r)
    (g : C ⟶ L) (l : A ⟶ W) (m : X ⟶ W) (f : D ⟶ W)
    (h : (Q P).map g ≫ CobarBoxSpec.boundary P t ≫ (suspQ P).map f =
      (CobarBoxSpec.boundary P o ≫ (suspQ P).map l) +
      (CobarBoxSpec.boundary P s ≫ (suspQ P).map m)) :
    letI := P.derived
    orthQ.map g ≫ normal J d t ≫ S.S 1 ◁ orthQ.map f =
      (normal J a o ≫ S.S 1 ◁ orthQ.map l) +
      (normal J x s ≫ S.S 1 ◁ orthQ.map m) := by
  let := P.derived
  rw [← normalizePost J t d w,← normalizePost J o a w,← normalizePost J s x w,
    ← Category.assoc,(restrictIso P).hom.naturality,Category.assoc,
    ← Category.assoc _ _ (tipIso J w).inv,h,add_comp,comp_add]
end

section
variable {C : Type*} [Category* C] [MonoidalCategory C] [SymmetricCategory C]
  {T X X' Y Y' A B D G H Z : C}

omit [SymmetricCategory C] in
lemma firstFace (x : X ⟶ T ⊗ A) (a : A ⟶ B) (u : X ⟶ X') (v : Y ⟶ Y')
    (d : X' ⟶ T ⊗ B) (q : B ⊗ Y' ⟶ Z) (c : A ⊗ Y ⟶ D) (g : D ⟶ Z)
    (e : x ≫ T ◁ a = u ≫ d) (h : c ≫ g = (a ⊗ₘ v) ≫ q) :
    x ▷ Y ≫ (α_ T A Y).hom ≫ T ◁ c ≫ T ◁ g =
      (u ⊗ₘ v) ≫ d ▷ Y' ≫ (α_ T B Y').hom ≫ T ◁ q := by
  have s := associator_naturality (𝟙 T) a v
  rw [id_tensorHom,id_tensorHom] at s
  rw [← whiskerLeft_comp,h,whiskerLeft_comp,← Category.assoc (α_ _ _ _).hom,← s,
    Category.assoc _ (α_ _ _ _).hom,← Category.assoc,← tensorHom_id,tensorHom_comp_tensorHom,
    Category.id_comp,e,← tensorHom_id d,← Category.assoc (u ⊗ₘ v),tensorHom_comp_tensorHom,Category.comp_id]

lemma secondFace (x : Y ⟶ T ⊗ A) (a : A ⟶ B) (u : X ⟶ X') (v : Y ⟶ Y')
    (d : Y' ⟶ T ⊗ B) (q : X' ⊗ B ⟶ Z) (c : X ⊗ A ⟶ D) (g : D ⟶ Z)
    (e : x ≫ T ◁ a = v ≫ d) (h : c ≫ g = (u ⊗ₘ a) ≫ q) :
    X ◁ x ≫ swapIn X T A ≫ T ◁ c ≫ T ◁ g =
      (u ⊗ₘ v) ≫ X' ◁ d ≫ swapIn X' T B ≫ T ◁ q := by
  have s := swapIn_nat u (𝟙 T) a
  rw [id_tensorHom,id_tensorHom] at s
  rw [← whiskerLeft_comp,h,whiskerLeft_comp,← Category.assoc (swapIn _ _ _),← s,
    Category.assoc _ (swapIn _ _ _),← Category.assoc,← id_tensorHom,tensorHom_comp_tensorHom,Category.id_comp,e,
    ← id_tensorHom X' d,← Category.assoc (u ⊗ₘ v),tensorHom_comp_tensorHom,Category.comp_id]

lemma turnFirst (T A Y : C) :
    (α_ T A Y).hom ≫ (β_ (A ⊗ Y) T).inv = (β_ A T).inv ▷ Y ≫ slide A T Y := by
  simp only [slide,← SymmetricCategory.braiding_swap_eq_inv_braiding,braiding_tensor_right_hom]
  monoidal

lemma turnSecond (T X A : C) :
    swapIn X T A ≫ (β_ (X ⊗ A) T).inv =
      X ◁ (β_ A T).inv ≫ (α_ X A T).inv := by
  unfold swapIn
  simp only [← SymmetricCategory.braiding_swap_eq_inv_braiding,braiding_tensor_right_hom,
    Category.assoc,Iso.hom_inv_id_assoc,← comp_whiskerRight_assoc,SymmetricCategory.symmetry,id_whiskerRight,Category.id_comp,Iso.inv_hom_id_assoc]
end

section
variable {P : Presentation.{u}} {S : SphereSystem P} {R : UnitCone P} (J : Aligned R S)
  {E : Ho.{u}} {H : StableRing P E} {F : Fiber P H} {D : Resolution F F.U}
  {K : TowerRealization.FilteredSmash.Calibration D}
  (γ : letI := P.derived; tensorLeft (S.S 1) ≅ tensorLeft (S.S 1))
  (adj : ∀ {X : Sp.{u}} (a : cofObj P X),
    γ.hom.app (orthQ.obj X) = (oldTip S X).hom ≫ (tipIso J a).inv)
  {N : ℕ} {U V O : Window K.model N} {m : smash P F.U F.U ⟶ F.U}
  {T : Pair D D D m} (B : Strict T N U V O)

def leftD (K : TowerRealization.FilteredSmash.Calibration D) (p : ℕ) :
    layer F F.U p ⟶ smash P (S.S 1) (layer F F.U (p+1)) :=
  letI := P.derived
  alignedEdge K γ p ≫ S.S 1 ◁ insert P H (stage F F.U (p+1))

lemma rotateD (p : ℕ) : letI := P.derived
    letI := P.braiding
    edgeD S (rotated γ K) p = leftD γ K p ≫ (β_ _ _).inv := by
  let := P.derived
  let := P.braiding
  unfold edgeD rotated leftD right
  rw [Category.assoc,Category.assoc,braiding_inv_naturality_right]

def Matches (U : Window K.model N) : Prop :=
  letI := P.derived
  ∀ p (h : p < N), normal J (U.cof (p+1)) (U.collapse p h) ≫
    S.S 1 ◁ ((U.a (p+1)).hom ≫ insert P H (stage F F.U (p+1))) =
      (U.b p).hom ≫ leftD γ K p

include adj in
lemma matchChart (A : System K) : Matches J γ ((A.win N).window (Nat.le_succ N)) := by
  let := P.derived
  intro p hp
  let U := (A.win N).window (Nat.le_succ N)
  have e : (U.b p).hom ≫ alignedEdge K γ p =
      normal J (U.cof (p+1)) (U.collapse p hp) ≫ S.S 1 ◁ (U.a (p+1)).hom :=
    chartNormal J K γ adj (A.win N) p (by omega)
  erw [leftD,← Category.assoc (U.b p).hom,e,whiskerLeft_comp]
  simp only [Category.assoc]
  rfl

lemma layerAt (p r n : ℕ) (e : p+r=n) (h : n < N) :
    letI := P.derived
    (tensorComparison P (U.cofB p) (V.cofB r)).hom ≫
      orthQ.map (B.g p r ≫ eqToHom (congrArg O.B e)) ≫ (O.b n).hom =
      ((U.b p).hom ⊗ₘ (V.b r).hom) ≫ atSum T.q n p r e := by
  subst n
  let := P.derived
  rw [eqToHom_refl,Category.comp_id,atSum,eqToHom_refl,Category.comp_id]
  exact B.layers p r h

lemma branchOne (p r : ℕ) (h : p+r+1 < N) : letI := P.strict
    letI := P.derived
    (tensorComparison P (U.cof (p+1)) (V.cofB r)).hom ≫
      orthQ.map (U.p (p+1) ▷ V.B r ≫ B.g (p+1) r ≫
        eqToHom (congrArg O.B (Nat.succ_add p r))) ≫ (O.b (p+r+1)).hom =
    (((U.a (p+1)).hom ≫ insert P H (stage F F.U (p+1))) ⊗ₘ (V.b r).hom) ≫
      atSum T.q (p+r+1) (p+1) r (Nat.succ_add p r) := by
  let := P.strict
  let := P.derived
  have t := tensorNat P (U.cof (p+1)) (V.cofB r) (U.cofB (p+1)) (V.cofB r)
    (U.p (p+1)) (𝟙 (V.B r))
  rw [tensorHom_id,CategoryTheory.Functor.map_id,tensorHom_id] at t
  rw [Functor.map_comp,Category.assoc,← Category.assoc,← t,Category.assoc,
    layerAt B (p+1) r _ (Nat.succ_add _ _) h,← Category.assoc,
    ← tensorHom_id,tensorHom_comp_tensorHom,Category.id_comp,U.proj (p+1) (by omega)]

lemma branchTwo (p r : ℕ) (h : p+r+1 < N) : letI := P.strict
    letI := P.derived
    (tensorComparison P (U.cofB p) (V.cof (r+1))).hom ≫
      orthQ.map (U.B p ◁ V.p (r+1) ≫ B.g p (r+1)) ≫ (O.b (p+r+1)).hom =
    ((U.b p).hom ⊗ₘ ((V.a (r+1)).hom ≫ insert P H (stage F F.U (r+1)))) ≫
      atSum T.q (p+r+1) p (r+1) rfl := by
  let := P.strict
  let := P.derived
  have t := tensorNat P (U.cofB p) (V.cof (r+1)) (U.cofB p) (V.cofB (r+1))
    (𝟙 (U.B p)) (V.p (r+1))
  rw [id_tensorHom,CategoryTheory.Functor.map_id,id_tensorHom] at t
  have e := layerAt B p (r+1) (p+r+1) rfl h
  rw [eqToHom_refl,Category.comp_id] at e
  rw [Functor.map_comp,Category.assoc,← Category.assoc,← t,Category.assoc,
    e,← Category.assoc,← id_tensorHom,tensorHom_comp_tensorHom,Category.id_comp,
    V.proj (r+1) (by omega)]

variable [Preadditive Ho.{u}]

include B in
lemma windowLaw (hu : Matches J γ U) (hv : Matches J γ V) (ho : Matches J γ O)
    (p r : ℕ) (h : p+r+1 < N) : letI := P.derived
    letI := P.braiding
    T.q p r ≫ leftD γ K (p+r) =
      (leftD γ K p ▷ layer F F.U r ≫ (α_ _ _ _).hom ≫
        S.S 1 ◁ atSum T.q (p+r+1) (p+1) r (by omega)) +
      (layer F F.U p ◁ leftD γ K r ≫ swapIn _ _ _ ≫
        S.S 1 ◁ atSum T.q (p+r+1) p (r+1) rfl) := by
  let := P.derived
  let := P.braiding
  let := P.strict
  have hp : p < N := by omega
  have hr : r < N := by omega
  have hn : p+r < N := by omega
  obtain ⟨c,e,hb⟩ := projectBox B CobarBox.box p r h
  have k := normalizeBox J (tc (U.cof (p+1)) (V.cofB r)) (tc (U.cofB p) (V.cof (r+1)))
    (O.cof (p+r+1)) (O.cofB (p+r+1)) c e (O.collapse (p+r) hn)
    (B.g p r) _ _ _ hb
  have f := normalFirst J (U.cof (p+1)) (U.cofB p) (V.cofB r) (U.quotient p hp)
    (U.collapse p hp) c
  have g := normalSecond J (V.cof (r+1)) (V.cofB r) (U.cofB p) (V.quotient r hr)
    (V.collapse r hr) e
  have l := firstFace _ _ _ _ _ _ _ _ (hu p hp) (branchOne B p r h)
  have t := secondFace _ _ _ _ _ _ _ _ (hv r hr) (branchTwo B p r h)
  let a := (tensorComparison P (U.cofB p) (V.cofB r)).hom
  let b := S.S 1 ◁ (O.b (p+r+1)).hom
  have w := congrArg (fun z => a ≫ z ≫ b) k
  dsimp only [a,b] at w
  simp only [Category.assoc,add_comp,comp_add,← whiskerLeft_comp] at w
  erw [O.proj (p+r+1) h,ho (p+r) hn,← Category.assoc _ (O.b (p+r)).hom,
    ← Category.assoc _ _ (leftD γ K (p+r)),B.layers p r hn,Category.assoc] at w
  apply (cancel_epi ((U.b p).hom ⊗ₘ (V.b r).hom)).mp
  rw [comp_add,w]
  congr 1
  · rw [← Category.assoc,f]
    simp only [Category.assoc,← whiskerLeft_comp] at l ⊢
    exact l
  · rw [← Category.assoc,g]
    simp only [Category.assoc,← whiskerLeft_comp] at t ⊢
    exact t

include B in
lemma windowRight (hu : Matches J γ U) (hv : Matches J γ V) (ho : Matches J γ O)
    (p r : ℕ) (h : p+r+1 < N) : letI := P.derived
    letI := P.braiding
    T.q p r ≫ edgeD S (rotated γ K) (p+r) =
    (edgeD S (rotated γ K) p ▷ layer F F.U r ≫ slide _ _ _ ≫
      atSum T.q (p+r+1) (p+1) r (by omega) ▷ S.S 1) +
    (layer F F.U p ◁ edgeD S (rotated γ K) r ≫ (α_ _ _ _).inv ≫
      atSum T.q (p+r+1) p (r+1) rfl ▷ S.S 1) := by
  let := P.derived
  let := P.braiding
  rw [rotateD,← Category.assoc,windowLaw J γ B hu hv ho p r h,add_comp,
    rotateD,rotateD,comp_whiskerRight,whiskerLeft_comp]
  simp only [Category.assoc,braiding_inv_naturality_right]
  rw [← Category.assoc (α_ _ _ _).hom,turnFirst,← Category.assoc (swapIn _ _ _),turnSecond]
  simp only [Category.assoc]
  rfl
end

section
variable {P : Presentation.{u}} {S : SphereSystem P} {R : UnitCone P}
  {E : Ho.{u}} {H : StableRing P E} {F : Fiber P H} {D : Resolution F F.U}
  {K : Prepared D} {A : System K.K}
  {L : Prescribed A A K (Cobar.localMul F)} (V : Windows L A)

/-- Retain the layer component when assembling the pairing. The existential
in Completed.assemble hides this equality. -/
lemma pairingLayers (law : TensorBoundary S) :
    ∃ B : Pairing (data A) (data A) (data A) (degrees S) (Cobar.localMul F)
      (views A) (views A) (views A), B.layerMap = V.pair.q := by
  let := P.derived
  let U := data A
  obtain ⟨μ,hμ⟩ := represents S V.realized U.laws U.laws U.laws Tower.smashPairings
  choose pages deriv using Tower.productDescent U.pages U.pages U.pages μ (lifts law hμ)
  obtain ⟨g,hg⟩ := completed U U U (quotientMap V) (transition V)
  choose f hf using fun n l => Tower.smashPairings P (S.universal (-n)) (S.universal (-l))
    g (TowerBoundarySpec.generator S n l)
  have det := detection V S μ hμ g hg f hf
  choose ν hν using graded det
  exact ⟨⟨V.pair.w,V.pair.q,V.pair.over,V.pair.left,V.pair.right,V.pair.square,
    V.pair.initial,μ,hμ.raw,pages,deriv,quotientMap V,under V,transition V,g,hg,
    f,hf,closed det,ν,hν,fun p r n l t h =>
      agreement det (views A) (views A) (views A) p r n l (ν p r n l) (hν p r n l)
        t h (pages t)⟩,rfl⟩

lemma strictLaw [Preadditive Ho.{u}] (J : Aligned R S)
    (γ : letI := P.derived; tensorLeft (S.S 1) ≅ tensorLeft (S.S 1))
    (adj : ∀ {X : Sp.{u}} (a : cofObj P X),
      γ.hom.app (orthQ.obj X) = (oldTip S X).hom ≫ (tipIso J a).inv) :
    Leibniz S (rotated γ K.K) V.pair.q := by
  intro p r
  let N := p+r+2
  have h := matchChart J γ adj (N := N) A
  exact windowRight J γ (V.strict N) h h h p r (by omega)
end

theorem windows : windowsType.{u} := by
  intro P E H _ F
  let := P.derived
  let := P.braiding
  obtain ⟨pre,S₀,e,he,ar,al,_⟩ := Cobar.algebraCore P
  let := pre
  let pi := Cobar.piAdd S₀ e he
  obtain ⟨R⟩ := unitConeExists P
  obtain ⟨S,⟨J⟩⟩ := alignedSystems R S₀
  have law := ofSuspensionTests S (fun _ a => ⟨_,suspensionTest Tower.smashPairings R J a⟩)
  obtain ⟨γ,adj⟩ := adjustment J
  obtain ⟨D⟩ := Tower.resolution F F.U F.idempotent
  obtain ⟨K⟩ := preparedExists D
  obtain ⟨A⟩ := systemExists K.K
  obtain ⟨L⟩ := prescribedExists A A K (Cobar.localMul F) Tower.leadingPairing
  obtain ⟨V⟩ := windowsExist L A
  obtain ⟨B,hB⟩ := pairingLayers V law
  obtain ⟨h,z,i,k⟩ := oriented J A γ adj
  refine ⟨pre,pi,al,ar,D,data A,S,rotated γ K.K,views A,B,h,z,i,k,?_⟩
  rw [hB]
  exact signed S _ _ ar al (strictLaw V J γ adj)

/-- Recover the implementation's full boundary structure from the independent
statement. The maps, including the layer maps of the pairing, are unchanged. -/
theorem withBoundaries {P : Presentation.{u}} {E : Ho.{u}} {H : StableRing P E}
    (comm : StableComm P E H) (F : Fiber P H) : letI := P.derived
    ∃ (_ : Preadditive Ho.{u}) (_ : ∀ j : ℤ, (homotopy.{u} j).Additive)
      (_ : ∀ X : Ho.{u}, (tensorLeft X).Additive)
      (_ : ∀ X : Ho.{u}, (tensorRight X).Additive)
      (D : Resolution F F.U) (V : Data D) (S : SphereSystem P)
      (W : Cobar.Boundaries V (S.S 1)) (U : Symbols V)
      (B : Pairing V V V (degrees S) (Cobar.localMul F) U U U),
      W.down = Cobar.lowerShift S.cal ∧
      (∀ p, step F F.U p (D.localStage p) ≫ insert P H (stage F F.U p) = 0) ∧
      (∀ p, insert P H (stage F F.U p) ≫ W.a p = 0) ∧
      (∀ p, W.a p ≫ right P (step F F.U p (D.localStage p)) (S.S 1) = 0) ∧
      ChainPair S W.a B.layerMap := by
  let := P.derived
  obtain ⟨pre,pi,al,ar,D,V,S,a,U,B,⟨split,readout⟩,hz,hi,hk,hc⟩ := windows comm F
  let := pre
  let W : Cobar.Boundaries V (S.S 1) := {
    a := a
    split := fun p => ⟨(split p).choose,(split p).choose_spec.1,(split p).choose_spec.2.1,
      (split p).choose_spec.2.2.1,(split p).choose_spec.2.2.2.1,(split p).choose_spec.2.2.2.2⟩
    down := Cobar.lowerShift S.cal
    realizes := by
      intro p l j h x
      subst l
      exact readout p j x }
  exact ⟨pre,pi,al,ar,D,V,S,W,U,B,rfl,hz,hi,hk,hc⟩

end IndexGeometry.TOP05.CobarWindow
