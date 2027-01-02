import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.CobarCore

noncomputable section
open CategoryTheory MonoidalCategory BraidedCategory
universe u
namespace IndexGeometry.TOP05.Cobar
open TheoriesSpec AdamsSpec TowerSpec CobarSpec
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
namespace WordProduct
open Preadditive
section
variable {C : Type (u+1)} [Category.{u+1} C] [MonoidalCategory C] (E : C) [MonObj E]
lemma frontJoin {A B Z : C} (f : A ⊗ B ⟶ Z) :
    f ≫ front E Z = front E A ▷ B ≫ (α_ E A B).hom ≫ E ◁ f := by
  rw [← frontNat,front,front,leftUnitor_tensor_inv,comp_whiskerRight,Category.assoc,
    Category.assoc,Category.assoc,associator_naturality_left_assoc]
@[reassoc] lemma seam (B : C) :
    RightBasisSpec.etaL E ▷ B ≫ (α_ E E B).hom = E ◁ front E B := by
  rw [← mid,Category.assoc,Iso.inv_hom_id,Category.comp_id,middle]
lemma lastLinear :
    MonObj.mul (X := E) ≫ RightBasisSpec.etaL E =
      E ◁ RightBasisSpec.etaL E ≫ contract E E := by
  rw [RightBasisSpec.etaL,whiskerLeft_comp,Category.assoc,← contractNat,
    contract,Category.assoc,← rightUnitor_tensor_inv_assoc,rightUnitor_inv_naturality_assoc]
end

section
variable (P : Presentation.{u}) (E : Ho.{u}) (R : StableRing P E)
  [Preadditive Ho.{u}]

def delta : (p : ℕ) → (vertices P E p ⟶ vertices P E (p+1))
  | 0 => by
    let := P.derived
    let : MonObj E := R
    exact front E E - RightBasisSpec.etaL E
  | p+1 => by
    let := P.derived
    let : MonObj E := R
    exact Sub.sub (front E (vertices P E (p+1))) (E ◁ delta p)

def tailFace : (p : ℕ) → (vertices P E p ⟶ vertices P E (p+1))
  | 0 => by
    let := P.derived
    let : MonObj E := R
    exact RightBasisSpec.etaL E
  | p+1 => by
    let := P.derived
    exact E ◁ delta P E R p

lemma delta_eq (p : ℕ) : letI := P.derived
    letI : MonObj E := R
    delta P E R p = Sub.sub (front E (vertices P E p)) (tailFace P E R p) := by
  cases p <;> rfl

lemma tailLinear (p : ℕ) : letI := P.derived
    action P E R p ≫ tailFace P E R p =
    E ◁ tailFace P E R p ≫ action P E R (p+1) := by
  let := P.derived
  let : MonObj E := R
  cases p with
  | zero => exact lastLinear E
  | succ p => exact contractNat E (delta P E R p)

variable (ar : letI := P.derived; ∀ Y : Ho.{u}, (tensorRight Y).Additive)
  (al : letI := P.derived; ∀ Y : Ho.{u}, (tensorLeft Y).Additive)

include ar al in
lemma derivation (p q s : ℕ) (h : p+q = s) : letI := P.derived
    joinAt P E R p q s h ≫ delta P E R s =
    delta P E R p ▷ vertices P E q ≫ joinAt P E R (p+1) q (s+1) (by omega) +
    (-1:ℤ)^p • (vertices P E p ◁ delta P E R q ≫ joinAt P E R p (q+1) (s+1) (by omega)) := by
  let := P.derived
  let : MonObj E := R
  have subR {A B : Ho.{u}} (Y : Ho.{u}) (f g : A ⟶ B) :
      (f-g) ▷ Y = f ▷ Y - g ▷ Y := (tensorRight Y).map_sub
  have subL {A B : Ho.{u}} (f g : A ⟶ B) :
      E ◁ (f-g) = E ◁ f - E ◁ g := (tensorLeft E).map_sub
  have addL {A B : Ho.{u}} (f g : A ⟶ B) :
      E ◁ (f+g) = E ◁ f + E ◁ g := (tensorLeft E).map_add
  have smulL {A B : Ho.{u}} (k : ℤ) (f : A ⟶ B) :
      E ◁ (k • f) = k • E ◁ f := (tensorLeft E).map_zsmul
  induction p generalizing s with
  | zero =>
    have hh : s = q := by omega
    cases hh.symm
    erw [joinSucc P E R 0 q q (zero_add q),joinZero,joinZero,delta_eq,delta_eq P E R 0,
        comp_sub,tailLinear,subR,sub_comp,pow_zero,one_smul]
    erw [frontJoin E (action P E R q),seam_assoc E,subL,sub_comp]
    have unit : front E (vertices P E q) ≫ action P E R q = 𝟙 _ := by
      cases q with
      | zero =>
        change ((λ_ E).inv ≫ MonObj.one ▷ E) ≫ MonObj.mul = 𝟙 E
        rw [Category.assoc, MonObj.one_mul,Iso.inv_hom_id]
      | succ q => exact previousFace P E R (vertices P E q) 0
    erw [← whiskerLeft_comp E (front E (vertices P E q)) (action P E R q), unit,
      whiskerLeft_id, (coactionLaws E (vertices P E q)).counital]
    exact (sub_add_sub_cancel _ _ _).symm
  | succ p ih =>
    have hh : s = p+q+1 := by omega
    cases hh.symm
    erw [joinSucc P E R p q (p+q) rfl, joinSucc P E R (p+1) q (p+q+1) (by omega),
        joinSucc P E R p (q+1) (p+q+1) (by omega),delta_eq,delta_eq P E R (p+1),tailFace,tailFace,
        comp_sub,subR,sub_comp]
    erw [← frontJoin,joinSucc P E R p q (p+q) rfl,Category.assoc,Category.assoc,← whiskerLeft_comp,ih _ rfl,
      addL,smulL,comp_add,comp_zsmul,whiskerLeft_comp E (delta P E R p ▷ vertices P E q),whiskerLeft_comp E (vertices P E p ◁ delta P E R q),
      ← associator_naturality_middle_assoc,← associator_naturality_right_assoc,
      pow_succ,mul_neg_one,neg_smul]
    have alg {G : Type (u+1)} [AddCommGroup G] (a b c : G) : a - (b+c) = a-b + -c := by abel
    erw [alg,joinSucc P E R p q (p+q) rfl]
    rfl
end

open Multiplication Products Couples
section
variable {P : Presentation.{u}} {E : Ho.{u}} {R : StableRing P E}
  (F : Fiber P R) [Preadditive Ho.{u}]

def alt (p : ℕ) := ∑ i : Fin (p+2), (-1:ℤ)^i.val • ins P E R F.U p i

lemma altMap [∀ j : ℤ, (homotopy.{u} j).Additive] (p : ℕ) (t : ℤ) :
    ((homotopy t).map (alt F p)).hom = differential P E R F.U p t := by
  unfold alt
  rw [Functor.map_sum]
  change AddCommGrpCat.homAddEquiv (∑ i : Fin (p+2), (homotopy t).map ((-1:ℤ)^i.val • ins P E R F.U p i)) = _
  rw [map_sum]
  simp only [Functor.map_zsmul, map_zsmul]
  rfl

lemma altSucc (al : letI := P.derived; ∀ Y : Ho.{u}, (tensorLeft Y).Additive)
    (p : ℕ) : letI := P.derived
    letI : MonObj E := R
    alt F (p+1) = Sub.sub (front E (cobarObject P E F.U (p+1))) (E ◁ alt F p) := by
  let := P.derived
  let : MonObj E := R
  have next (k : ℕ) : (identify P E F.U (k+1)).inv = E ◁ (identify P E F.U k).inv := by
    unfold identify
    simp only [eqToIso.inv]
    erw [whiskerLeft_eqToHom]
  have first : ins P E R F.U (p+1) 0 = front E (cobarObject P E F.U (p+1)) := by
    rw [ins,next (p+1)]
    erw [frontNat E (identify P E F.U (p+1)).inv,Iso.hom_inv_id_assoc]
  have rest (i : Fin (p+2)) : ins P E R F.U (p+1) i.succ = E ◁ ins P E R F.U p i := by
    have hh : (identify P E F.U (p+1)).hom = E ◁ (identify P E F.U p).hom := by
      unfold identify
      simp only [eqToIso.hom]
      erw [whiskerLeft_eqToHom]
    erw [ins,hh,next (p+1),ins,whiskerLeft_comp,whiskerLeft_comp]
    rfl
  unfold alt
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero,pow_zero,one_smul,first,Fin.val_succ,pow_succ,mul_neg_one,
    neg_smul,Finset.sum_neg_distrib,rest,← sub_eq_add_neg]
  exact congrArg (fun z => front E (cobarObject P E F.U (p+1)) - z)
    (by
      have e := (tensorLeft E).map_sum (fun i : Fin (p+2) =>
        (-1:ℤ)^i.val • ins P E R F.U p i) Finset.univ
      simp only [Functor.map_zsmul] at e
      exact e.symm)

lemma altAttach (al : letI := P.derived; ∀ Y : Ho.{u}, (tensorLeft Y).Additive)
    (p : ℕ) : attach F p ≫ alt F p = delta P E R p ≫ attach F (p+1) := by
  let := P.derived
  let : MonObj E := R
  induction p with
  | zero =>
    have b : (ρ_ E).inv ≫ E ◁ front E (AdamsSpec.sphere P) =
        RightBasisSpec.etaL E ≫ E ◁ (ρ_ E).inv := by
      simp only [RightBasisSpec.etaL,front,Category.assoc,← whiskerLeft_comp]
      change (ρ_ E).inv ≫ E ◁ ((λ_ (𝟙_ Ho.{u})).inv ≫ (MonObj.one (X := E)) ▷ (𝟙_ Ho.{u})) = _
      erw [unitors_inv_equal, rightUnitor_inv_naturality]
    unfold alt
    erw [Fin.sum_univ_two]
    simp only [Fin.val_zero,Fin.val_one,pow_zero,pow_one,one_smul,neg_smul,← sub_eq_add_neg,
      ins,identify,eqToIso.hom,eqToIso.inv,eqToHom_refl,Category.id_comp,Category.comp_id]
    change attach F 0 ≫ (front E (E ⊗ F.U) - E ◁ front E F.U) =
      (front E E - RightBasisSpec.etaL E) ≫ E ◁ attach F 0
    erw [comp_sub,sub_comp,frontNat]
    congr 1
    erw [attach,Category.assoc,← whiskerLeft_comp,← frontNat,whiskerLeft_comp,
      ← Category.assoc,b,Category.assoc,whiskerLeft_comp]
  | succ p ih =>
    have step (k : ℕ) : attach F (k+1) = E ◁ attach F k := rfl
    erw [altSucc F al,delta_eq,tailFace,comp_sub,sub_comp,step (p+1),frontNat]
    congr 1
    erw [step p,← whiskerLeft_comp,ih,whiskerLeft_comp]
    rfl
end

section
variable {P : Presentation.{u}} {E : Ho.{u}} {R : StableRing P E}
  {F : Fiber P R} {D : Resolution F F.U} {V : Data D}
  (I : Identification V) (J : Degrees P)

def readAt (p : ℕ) (n t : ℤ) (h : t = p-n) :=
  (castDegree (cobarObject P E F.U p) h.symm).toAddMonoidHom.comp (coord I p n)

lemma readInj (p : ℕ) (n t : ℤ) (h : t = p-n) :
    Function.Injective (readAt I p n t h) := by
  subst t
  exact coord_inj I p n

lemma readChain (p : ℕ) (n t : ℤ) (h : t = p-n) (x : V.cpl.E p n) :
    readAt I (p+1) (n+1) t (by omega)
      (j V.cpl (p+1:ℕ) (n+1) (k V.cpl p n x)) =
    differential P E R F.U p t (readAt I p n t h x) := by
  subst t
  refine Eq.trans ?_ (I.chain p n x)
  generalize j V.cpl (p+1:ℕ) (n+1) (k V.cpl p n x) = z
  have aux (a : ℤ) (ha : a = ((p+1:ℕ):ℤ)-(n+1)) :
      readAt I (p+1) (n+1) a ha z =
      (homotopy a).map (𝟙 (cobarObject P E F.U (p+1)))
        (by rw [ha]; exact (I.iso (p+1) (n+1) z).val) := by
    subst a
    erw [CategoryTheory.Functor.map_id,ConcreteCategory.id_apply]
    rfl
  exact aux _ (by omega)

lemma readMul (M : Layers V.cpl V.cpl V.cpl) (H : Realizes I J M)
    (p q s : ℕ) (hs : p+q = s) (n l b : ℤ) (hb : b = n+l)
    (t u' v : ℤ) (ht : t = p-n) (hu : u' = q-l) (hv : v = s-b)
    (x : V.cpl.E p n) (y : V.cpl.E q l)
    (f : J.S t ⟶ vertices P E p) (g : J.S u' ⟶ vertices P E q)
    (hx : readAt I p n t ht x = (homotopy t).map (f ≫ attach F p) (J.a t))
    (hy : readAt I q l u' hu y = (homotopy u').map (g ≫ attach F q) (J.a u')) :
    letI := P.derived
    readAt I s b v hv (M p q n l s b (by omega) hb x y) =
      sign (t*q) ((homotopy v).map
        ((J.split t u' v (by omega)).hom ≫ (f ⊗ₘ g) ≫ joinAt P E R p q s hs ≫ attach F s)
          (J.a v)) := by
  let := P.derived
  subst s b t u' v
  rw [joinAt,eqToHom_refl,Category.comp_id]
  exact H p q n l x y f g hx hy

lemma signComp {G : Type u} [AddCommGroup G] (a b : ℤ) (x : G) :
    sign a (sign b x) = sign (a+b) x := by
  simp only [sign,Int.even_add]
  split_ifs <;> first | rfl | exact (neg_neg _ ) | tauto

lemma signRule {G : Type u} [AddCommGroup G] (p q : ℕ) (t n : ℤ) (h : t = p-n)
    (x y : G) :
    sign (t*q) (x + (-1:ℤ)^p • y) =
    sign (t*q) x + sign n (sign (t*((q+1:ℕ):ℤ)) y) := by
  have hp : (-1:ℤ)^p • y = sign (p:ℤ) y := by
    by_cases he : Even p
    · simp [he.neg_one_pow,sign,he]
    · simp [(Nat.not_even_iff_odd.mp he).neg_one_pow,sign,he]
  rw [hp,signAdd,signComp,signComp]
  congr 2
  push_cast
  rw [mul_add,mul_one]
  omega

lemma mapSign {A B : Type u} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (a : ℤ) (x : A) : f (sign a x) = sign a (f x) := by
  unfold sign
  split <;> simp

variable [Preadditive Ho.{u}] [∀ j : ℤ, (homotopy.{u} j).Additive]
  (al : letI := P.derived; ∀ Y : Ho.{u}, (tensorLeft Y).Additive)

include al in
lemma readD (p : ℕ) (n t : ℤ) (h : t = p-n) (x : V.cpl.E p n)
    (f : J.S t ⟶ vertices P E p)
    (hx : readAt I p n t h x = (homotopy t).map (f ≫ attach F p) (J.a t)) :
    readAt I (p+1) (n+1) t (by omega) (j V.cpl (p+1:ℕ) (n+1) (k V.cpl p n x)) =
      (homotopy t).map ((f ≫ delta P E R p) ≫ attach F (p+1)) (J.a t) := by
  rw [readChain I p n t h,hx,← altMap]
  erw [← ConcreteCategory.comp_apply,← Functor.map_comp,Category.assoc,altAttach F al,
    Category.assoc]

variable (ar : letI := P.derived; ∀ Y : Ho.{u}, (tensorRight Y).Additive)

include al ar in
lemma rawNat (M : Layers V.cpl V.cpl V.cpl) (H : Realizes I J M)
    (p q : ℕ) (n l : ℤ) (x : V.cpl.E p n) (y : V.cpl.E q l) :
    j V.cpl (p+q+1:ℕ) (n+l+1)
      (k V.cpl (p+q:ℕ) (n+l) (M p q n l (p+q:ℕ) (n+l) (by omega) rfl x y)) =
    M (p+1:ℕ) q (n+1) l (p+q+1:ℕ) (n+l+1) (by omega) (by omega)
      (j V.cpl (p+1:ℕ) (n+1) (k V.cpl p n x)) y +
    sign n (M p (q+1:ℕ) n (l+1) (p+q+1:ℕ) (n+l+1) (by omega) (by omega)
      x (j V.cpl (q+1:ℕ) (l+1) (k V.cpl q l y))) := by
  let := P.derived
  obtain ⟨f,hf,_⟩ := wordRepresentative F I J p n x
  obtain ⟨g,hg,_⟩ := wordRepresentative F I J q l y
  let v := ((p+q:ℕ):ℤ)-(n+l)
  have dx := readD I J al p n _ rfl x f hf
  have dy := readD I J al q l _ rfl y g hg
  have left := readMul I J M H (p+1) q (p+q+1) (by omega) (n+1) l (n+l+1)
    (by omega) (p-n) (q-l) v (by omega) rfl (by unfold v; omega) _ y _ g dx hg
  have right := readMul I J M H p (q+1) (p+q+1) (by omega) n (l+1) (n+l+1)
    (by omega) (p-n) (q-l) v rfl (by omega) (by unfold v; omega) x _ f _ hf dy
  have both := readMul I J M H p q (p+q) rfl n l (n+l) rfl (p-n) (q-l) v
    rfl rfl rfl x y f g hf hg
  apply readInj I (p+q+1) (n+l+1) v (by unfold v; omega)
  rw [map_add,mapSign,left,right,readChain I (p+q) (n+l) v rfl,both,mapSign,← altMap]
  erw [← ConcreteCategory.comp_apply,← Functor.map_comp]
  simp only [Category.assoc,altAttach F al]
  erw [← Category.assoc (joinAt P E R p q _ _) (delta P E R _),
    derivation P E R ar al,add_comp,zsmul_comp]
  simp only [Category.assoc,comp_add,comp_zsmul,Functor.map_add,Functor.map_zsmul,
    AddCommGrpCat.hom_add,AddCommGrpCat.hom_zsmul,AddMonoidHom.add_apply,
    AddMonoidHom.smul_apply]
  erw [tensorHom_comp_whiskerRight_assoc,tensorHom_comp_whiskerLeft_assoc]
  apply signRule p q (p-n) n rfl
end

section
variable {C : Couple.{u}} (S : Sequence C)

def firstClass (p n : ℤ) : C.E p n →+ (S.page 0 p n).G :=
  AddMonoidHom.mk' (fun x => (S.page 0 p n).cls x (S.initial p n x).1)
    (fun x y => ((S.page 0 p n).plus x y (S.initial p n x).1 (S.initial p n y).1).choose_spec)

lemma firstD (p n : ℤ) (h : p+1 = p+1+(0:ℕ)) (x : C.E p n) :
    S.d 0 p (p+1) n h (firstClass S p n x) =
      firstClass S (p+1) (n+1) (j C (p+1) (n+1) (k C p n x)) :=
  S.formula _ _ _ _ h x (S.initial _ _ _).1 _ (S.initial _ _ _).1
    ⟨_, Down.refl _ _,rfl⟩

lemma firstMul {M : Layers C C C} (page : Product S S S M 0)
    (p q n l a b : ℤ) (ha : a = p+q) (hb : b = n+l) (x : C.E p n) (y : C.E q l) :
    page.mul p q n l a b ha hb (firstClass S p n x) (firstClass S q l y) =
      firstClass S a b (M p q n l a b ha hb x y) :=
  (page.reps _ _ _ _ _ _ ha hb x y (S.initial _ _ _).1 (S.initial _ _ _).1).choose_spec

lemma transfer (M : Layers C C C) (page : Product S S S M 0)
    (law : ∀ (p q n l : ℤ) (x : C.E p n) (y : C.E q l),
      j C (p+q+1) (n+l+1) (k C (p+q) (n+l) (M p q n l _ _ rfl rfl x y)) =
      M (p+1) q (n+1) l (p+q+1) (n+l+1) (by omega) (by omega)
        (j C (p+1) (n+1) (k C p n x)) y +
      sign n (M p (q+1) n (l+1) (p+q+1) (n+l+1) (by omega) (by omega)
        x (j C (q+1) (l+1) (k C q l y)))) : Leibniz page := by
  intro p q n l a b i₁ i₂ c ha hb hi hj hc x y
  have hi₁ : i₁ = p+1 := by omega
  have hi₂ : i₂ = q+1 := by omega
  have hc₁ : c = a+1 := by omega

  subst hi₁ hi₂ hc₁ ha hb
  obtain ⟨x,rfl⟩ : ∃ z, firstClass S p n z = x := by
    obtain ⟨z,_,e⟩ := (S.page 0 p n).onto x
    exact ⟨z,e⟩
  obtain ⟨y,rfl⟩ : ∃ z, firstClass S q l z = y := by
    obtain ⟨z,_,e⟩ := (S.page 0 q l).onto y
    exact ⟨z,e⟩
  rw [firstMul,firstD,firstD,firstD,firstMul,firstMul,law,map_add,mapSign]
end

theorem leibniz {P : Presentation.{u}} {E : Ho.{u}} {R : StableRing P E}
    {F : Fiber P R} {D : Resolution F F.U} {V : Data D}
    (I : Identification V) (J : Degrees P) (M : Layers V.cpl V.cpl V.cpl)
    (H : Realizes I J M) (page : Product V.pages V.pages V.pages M 0) : Leibniz page := by
  let := P.derived
  let := P.braiding
  obtain ⟨pre,S,e,he,ar,al,_⟩ := algebraCore.{u} P
  let := pre
  let := piAdd S e he
  apply transfer V.pages M page
  intro p q n l x y
  by_cases hy : y = 0
  · rw [hy]
    simp [sign]
  cases p with
  | negSucc p =>
    have h : x = 0 := @Subsingleton.elim (ULift.{u} (Fin 1)) _ x 0
    rw [h]
    simp [sign]
  | ofNat p =>
    cases q with
    | negSucc q =>
      have h : y = 0 := @Subsingleton.elim (ULift.{u} (Fin 1)) _ y 0
      exact (hy h).elim
    | ofNat q => exact rawNat I J al ar M H p q n l x y

end WordProduct
end IndexGeometry.TOP05.Cobar
