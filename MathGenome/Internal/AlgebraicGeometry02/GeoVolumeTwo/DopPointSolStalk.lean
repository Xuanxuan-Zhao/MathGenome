import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DopPointSolStalk
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.DopPointFreeResolution

noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Classical
namespace GeoVolumeTwo.DopPointSolStalk
open AnalyticD Spencer Spencer.Hol Spencer.Coordinates DopPointFreeResolution
open SpencerInjectives

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000

variable {T : TopCat.{0}} {H : Functions T} {U V W : Opens T} {n q : ℕ}

local instance closed (H : Functions T) : ClosedOps H where
  add := diffAdd
  mul := diffMul
  res := Internal.cutDiff
  fn := timesD

/-- Free operator tuples on subopens of U, extended by zero as a presheaf. -/
def supported (H : Functions T) (n q : ℕ) (U V : Opens T) :
    Submodule ℂ (Tuple H n V q) where
  carrier := {s | IsFreeSection s ∧ (¬ V ≤ U → s = 0)}
  zero_mem' := ⟨goodZero, fun _ => rfl⟩
  add_mem' := fun a b => ⟨goodAdd a.1 b.1, fun h => by rw [a.2 h,b.2 h,add_zero]⟩
  smul_mem' := fun c _ a => ⟨fun i => dopScalar c (a.1 i), fun h => by rw [a.2 h,smul_zero]⟩

def shrink (k : W ≤ V) : supported H n q U V →ₗ[ℂ] supported H n q U W where
  toFun s := ⟨res k s.val,goodRes k s.property.1,fun h => by
    rw [s.property.2 (fun l => h (k.trans l))]
    rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def freePre (H : Functions T) (n q : ℕ) (U : Opens T) : T.Presheaf Vec where
  obj V := ModuleCat.of ℂ (supported H n q U V.unop)
  map i := ModuleCat.ofHom (shrink (leOfHom i.unop))
  map_id _ := rfl
  map_comp _ _ := rfl

abbrev coordRes (k : V ≤ U) (y : Fin n → Sec H.F U) := DopPointLocalKoszul.cut H k y

lemma twice (k : V ≤ U) (l : W ≤ V) (y : Fin n → Sec H.F U) :
    coordRes l (coordRes k y) = coordRes (l.trans k) y :=
  funext fun _ => rr H.F k l _

def bmap (y : Fin n → Sec H.F U) (q : ℕ) (k : V ≤ U) :
    supported H n (q+1) U V →ₗ[ℂ] supported H n q U V where
  toFun s := ⟨boundary (coordRes k y) s.val,goodB _ s.property.1,fun h => (h k).elim⟩
  map_add' s t := Subtype.ext (badd _ _ _)
  map_smul' c s := by
    apply Subtype.ext
    have e := bleft (coordRes k y) (c • (1 : Operator H V)) s.val
    have a {r} (t : Tuple H n V r) : left (c • (1 : Operator H V)) t = c • t := by
      funext i
      simp [left]
    rw [a,a] at e
    exact e

def diffPre (y : Fin n → Sec H.F U) (q : ℕ) :
    freePre H n (q+1) U ⟶ freePre H n q U where
  app V := ModuleCat.ofHom (if k : V.unop ≤ U then bmap y q k else 0)
  naturality := by
    intro V W i
    let l := leOfHom i.unop
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    change (if k : W.unop ≤ U then bmap y q k else 0) (shrink l s) =
      shrink l ((if k : V.unop ≤ U then bmap y q k else 0) s)
    by_cases h : V.unop ≤ U
    · rw [dite_eq_left h,dite_eq_left (l.trans h)]
      apply Subtype.ext
      change boundary (coordRes (l.trans h) y) (res l s.val) = res l (boundary (coordRes h y) s.val)
      rw [← twice h l y]
      exact bres _ _ _
    · have e : s = 0 := Subtype.ext (s.property.2 h)
      rw [e,map_zero,map_zero,map_zero,map_zero]

/-- Sheafification preserves monomorphisms, so the underlying presheaf of an
injective sheaf is injective. Factor through the image of the differential. -/
lemma extendPre {A B : T.Presheaf Vec} (d : A ⟶ B) (J : Sh T) [Injective J]
    (f : A ⟶ J.obj) (hf : ∀ V (s : A.obj V), d.app V s = 0 → f.app V s = 0) :
    ∃ g : B ⟶ J.obj, d ≫ g = f := by
  have : Injective J.obj :=
    (sheafificationAdjunction (Opens.grothendieckTopology T) Vec).map_injective J inferInstance
  have z : kernel.ι d ≫ f = 0 := by
    ext V s
    apply hf
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (kernel.condition d) (op V)) s
  have ex := ShortComplex.kernelSequence_exact d
  exact ⟨ex.descToInjective f z,ex.comp_descToInjective f z⟩

variable {J : Sh T} {M : DModule H}

def operated (s : supported H n q U V) (k : W ≤ V) :
    ops H W →ₗ[ℂ] supported H n q U W where
  toFun P := ⟨left P.val (res k s.val),goodLeft P.property (goodRes k s.property.1),
    fun h => by
      rw [s.property.2 (fun l => h (k.trans l))]
      funext i
      exact mul_zero P.val⟩
  map_add' P Q := Subtype.ext (funext fun i => add_mul P.val Q.val _)
  map_smul' c P := Subtype.ext (funext fun i => smul_mul_assoc c P.val _)

def adj (g : freePre H n q U ⟶ J.obj) (s : supported H n q U V) : families H J V :=
  ⟨fun W => (g.app (op W.val)).hom.comp (operated s W.property), by
    intro W k P Z l
    exact ConcreteCategory.congr_hom (g.naturality (homOfLE l).op).symm (operated s k P)⟩

lemma adjAdd (g : freePre H n q U ⟶ J.obj) (s t : supported H n q U V) :
    adj g (s+t) = adj g s + adj g t := by
  apply famExt
  intro W k P
  change g.app (op W) (operated (s+t) k P) =
    g.app (op W) (operated s k P) + g.app (op W) (operated t k P)
  rw [← map_add]
  exact congrArg (g.app (op W)) (Subtype.ext (funext fun i => mul_add P.val _ _))

lemma adjAct (g : freePre H n q U ⟶ J.obj) (s : supported H n q U V)
    (P : ops H V) :
    adj g (operated s le_rfl P) = (coind H J).act P.val (adj g s) := by
  rw [coact P]
  apply famExt
  intro W k Q
  change g.app (op W) (operated (operated s le_rfl P) k Q) =
    g.app (op W) (operated s k (right (rest k P) Q))
  apply congrArg (g.app (op W))
  exact Subtype.ext (funext fun i => (mul_assoc Q.val (cut k P.val) _).symm)

def dAt (y : Fin n → Sec H.F U) (s : supported H n (q+1) U V) :
    supported H n q U V := (diffPre y q).app (op V) s

lemma dAt_val (y : Fin n → Sec H.F U) (s : supported H n (q+1) U V) (h : V ≤ U) :
    (dAt y s).val = boundary (coordRes h y) s.val := by
  change ((if k : V ≤ U then bmap y q k else 0) s).val = _
  rw [dite_eq_left h]
  rfl

lemma adjDiff (y : Fin n → Sec H.F U) (g : freePre H n q U ⟶ J.obj)
    (s : supported H n (q+1) U V) (h : V ≤ U) :
    adj g (dAt y s) = adj (diffPre y q ≫ g) s := by
  apply famExt
  intro W k P
  change g.app (op W) (operated (dAt y s) k P) =
    g.app (op W) (dAt y (operated s k P))
  apply congrArg (g.app (op W))
  apply Subtype.ext
  rw [dAt_val y _ (k.trans h)]
  change left P.val (res k (dAt y s).val) =
    boundary (coordRes (k.trans h) y) (left P.val (res k s.val))
  rw [dAt_val y _ h,← twice h k,bleft,bres]

structure FreeMap (M : DModule H) (n q : ℕ) (U : Opens T) where
  f : freePre H n q U ⟶ M.F.obj
  linear : ∀ V (s : supported H n q U V) (P : ops H V),
    f.app (op V) (operated s le_rfl P) = M.act P.val (f.app (op V) s)

/-- Embed M into the coinduction of an injective sheaf and split this embedding
by D-injectivity. The extension in the underlying presheaf category becomes
D-linear by evaluating it on all left multiples on every smaller open. -/
theorem extendLocal (y : Fin n → Sec H.F U) (injM : DInjective M)
    (F : FreeMap M n (q+1) U)
    (kills : ∀ V (h : V ≤ U) (s : supported H n (q+1) U V),
      boundary (coordRes h y) s.val = 0 → F.f.app (op V) s = 0) :
    ∃ g : supported H n q U U →+ Sec M.F U,
      (∀ s P, g (operated s le_rfl P) = M.act P.val (g s)) ∧
      ∀ s : supported H n (q+1) U U, g (dAt y s) = F.f.app (op U) s := by
  let J := Injective.under M.F
  let i : M.F ⟶ J := Injective.ι M.F
  have : Mono i := by unfold i; infer_instance
  have mono : Mono (lift M i) := mono_of_mono_fac (lift_ev M i)
  obtain ⟨r,hr,er⟩ := injM M (coind H J) (lift M i) mono (liftD M i)
    (𝟙 M.F) (fun _ _ _ => rfl)
  obtain ⟨b,hb⟩ := extendPre (diffPre y q) J (F.f ≫ i.hom) (by
    intro V s hs
    change i.hom.app V (F.f.app V s) = 0
    by_cases h : V.unop ≤ U
    · have eq : dAt y s = 0 := hs
      have z := congrArg Subtype.val eq
      rw [dAt_val y _ h] at z
      rw [kills V.unop h s z,map_zero]
    · have z : s = 0 := Subtype.ext (s.property.2 h)
      rw [z,map_zero,map_zero])
  refine ⟨AddMonoidHom.mk' (fun s => r.hom.app (op U) (adj b s))
    (fun s t => by rw [adjAdd,map_add]),?_,?_⟩
  · intro s P
    change r.hom.app (op U) (adj b (operated s le_rfl P)) = _
    rw [adjAct,hr _ P.property]
    rfl
  · intro s
    change r.hom.app (op U) (adj b (dAt y s)) = _
    rw [adjDiff y b s le_rfl,hb]
    have e : adj (F.f ≫ i.hom) s = liftSec M i (F.f.app (op U) s) := by
      apply famExt
      intro W k P
      change i.hom.app (op W) (F.f.app (op W) (operated s k P)) =
        i.hom.app (op W) (M.act P.val (restrict M.F k (F.f.app (op U) s)))
      have a : restrict M.F k (F.f.app (op U) s) = F.f.app (op W) (shrink k s) :=
        ConcreteCategory.congr_hom (F.f.naturality (homOfLE k).op).symm s
      rw [a,← F.linear]
      rfl
    rw [e]
    exact ConcreteCategory.congr_hom
      (congrArg (fun u : M.F ⟶ M.F => u.hom.app (op U)) er) (F.f.app (op U) s)

abbrev Coeff (M : DModule H) (n q : ℕ) (U : Opens T) := Index n q → Sec M.F U

def cob (M : DModule H) (y : Fin n → Sec H.F U) (x : Coeff M n q U) :
    Coeff M n (q+1) U := fun I =>
  ∑ j, (-1 : ℤ)^j.val • M.mul (y (I j)) (x (DopPointLocalKoszul.delete I j))

def pairing (x : Coeff M n q U) (h : V ≤ U) :
    supported H n q U V →ₗ[ℂ] Sec M.F V where
  toFun s := ∑ I, M.act (s.val I) (restrict M.F h (x I))
  map_add' s t := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro I _
    change M.act (s.val I + t.val I) _ = _
    rw [M.add _ _ (s.property.1 I) (t.property.1 I)]
    rfl
  map_smul' c s := by
    change _ = c • ∑ I, M.act (s.val I) (restrict M.F h (x I))
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro I _
    change M.act (c • s.val I) _ = _
    rw [asmul M c (⟨s.val I,s.property.1 I⟩ : ops H V)]
    rfl

def fromCoeff (x : Coeff M n q U) : FreeMap M n q U where
  f := {
    app := fun V => ModuleCat.ofHom (if h : V.unop ≤ U then pairing x h else 0)
    naturality := by
      intro V W i
      let k := leOfHom i.unop
      apply ConcreteCategory.hom_ext
      intro s
      change (if h : W.unop ≤ U then pairing x h else 0) (shrink k s) =
        restrict M.F k ((if h : V.unop ≤ U then pairing x h else 0) s)
      by_cases h : V.unop ≤ U
      · rw [dite_eq_left h,dite_eq_left (k.trans h)]
        change _ = restrict M.F k (∑ I, M.act (s.val I) (restrict M.F h (x I)))
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro I _
        rw [M.localAction k _ (s.property.1 I),rr]
        rfl
      · have e : s = 0 := Subtype.ext (s.property.2 h)
        rw [e,map_zero,map_zero,map_zero,map_zero] }
  linear := by
    intro V s P
    change (if h : V ≤ U then pairing x h else 0) (operated s le_rfl P) =
      M.act P.val ((if h : V ≤ U then pairing x h else 0) s)
    split
    next h =>
      change _ = M.act P.val (∑ I, M.act (s.val I) (restrict M.F h (x I)))
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro I _
      change M.act (P.val * s.val I) _ = _
      rw [M.comp _ _ P.property (s.property.1 I)]
      rfl
    next => simp

def gen (H : Functions T) (h : V ≤ U) (I : Index n q) : supported H n q U V :=
  ⟨basis H V I,free I,fun l => (l h).elim⟩

lemma onGen (x : Coeff M n q U) (h : V ≤ U) (I : Index n q) :
    (fromCoeff x).f.app (op V) (gen H h I) = restrict M.F h (x I) := by
  change (if k : V ≤ U then pairing x k else 0) _ = _
  rw [dite_eq_left h]
  change ∑ J, M.act (basis H V I J) (restrict M.F h (x J)) = _
  rw [Finset.sum_eq_single I]
  · simp [basis,aone]
  · intro J _ hj
    simp [basis,hj,actZero]
  · simp

lemma onBoundary (y : Fin n → Sec H.F U) (h : V ≤ U)
    (g : supported H n q U V →+ Sec M.F V)
    (hg : ∀ s P, g (operated s le_rfl P) = M.act P.val (g s))
    (I : Index n (q+1)) :
    g (dAt y (gen H h I)) = cob M (coordRes h y) (fun J => g (gen H h J)) I := by
  let P (j : Fin (q+1)) : ops H V := ⟨times H (coordRes h y (I j)),timesD _⟩
  have e : dAt y (gen H h I) = ∑ j : Fin (q+1), (-1 : ℤ)^j.val •
      operated (gen H h (DopPointLocalKoszul.delete I j)) le_rfl (P j) := by
    apply Subtype.ext
    rw [dAt_val y _ h,Submodule.coe_sum]
    unfold boundary
    rw [Finset.sum_eq_single I]
    · apply Finset.sum_congr rfl
      intro j _
      rw [Submodule.coe_smul_of_tower]
      apply congrArg (fun a : Tuple H n V q => (-1 : ℤ)^j.val • a)
      funext J
      change (Pi.single (DopPointLocalKoszul.delete I j) (basis H V I I * times H (coordRes h y (I j))) : Tuple H n V q) J =
        times H (coordRes h y (I j)) * basis H V (DopPointLocalKoszul.delete I j) J
      simp [basis,Pi.single_apply,mul_ite]
    · intro J _ hj
      simp [gen,basis,hj,Pi.single_zero]
    · simp
  rw [e,map_sum]
  unfold cob
  apply Finset.sum_congr rfl
  intro j _
  rw [map_zsmul,hg]
  simp only [P,M.functions]

lemma fromCycle (y : Fin n → Sec H.F U) (x : Coeff M n q U) (hx : cob M y x = 0)
    (h : V ≤ U) (s : supported H n (q+1) U V) :
    (fromCoeff x).f.app (op V) (dAt y s) = 0 := by
  let F := fromCoeff x
  have z (I : Index n (q+1)) : F.f.app (op V) (dAt y (gen H h I)) = 0 := by
    refine (onBoundary (M := M) y h (F.f.app (op V)).hom.toAddMonoidHom (F.linear V) I).trans ?_
    change cob M (coordRes h y) (fun J => (fromCoeff x).f.app (op V) (gen H h J)) I = 0
    have e := congrFun hx I
    apply_fun restrict M.F h at e
    unfold cob at *
    simp only [onGen,
      map_sum,map_zsmul,M.natural,Pi.zero_apply,map_zero] at *
    exact e
  let P (I : Index n (q+1)) : ops H V := ⟨s.val I,s.property.1 I⟩
  have e : s = ∑ I, operated (gen H h I) le_rfl (P I) := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    exact (expansion s.val).symm
  rw [e]
  change F.f.app (op V) ((diffPre y q).app (op V) _) = _
  rw [map_sum,map_sum]
  apply Finset.sum_eq_zero
  intro I _
  have l : dAt y (operated (gen H h I) le_rfl (P I)) =
      operated (dAt y (gen H h I)) le_rfl (P I) := by
    apply Subtype.ext
    rw [dAt_val y _ h]
    change boundary _ (left (P I).val (gen H h I).val) =
      left (P I).val (dAt y (gen H h I)).val
    rw [bleft,dAt_val y _ h]
  change F.f.app (op V) (dAt y _) = _
  rw [l,F.linear,z,map_zero]

variable {E : DModule H} {v : Sec E.F ⊤} {y : Fin n → Sec H.F U}

def Resolves (y : Fin n → Sec H.F U) (E : DModule H) (v : Sec E.F ⊤) :=
  ∀ V (k : V ≤ U), PointResolution (coordRes k y) E v

lemma Resolves.sub (a : Resolves y E v) (h : V ≤ U) : Resolves (coordRes h y) E v := by
  intro W k
  rw [twice]
  exact a _ _

lemma killsImage (x : Coeff M n q U) (hx : cob M y x = 0)
    (h : V ≤ U) (s : supported H n q U V)
    (hs : ∀ z, LocalImage (coordRes h y) s.val z) :
    (fromCoeff x).f.app (op V) s = 0 := by
  apply SpencerHomComparison.local_ext
  intro z hz
  obtain ⟨W,k,hw,t,ht,eq⟩ := hs ⟨z,hz⟩
  let a : supported H n (q+1) U W := ⟨t,ht,fun l => (l (k.trans h)).elim⟩
  have e : shrink k s = dAt y a := by
    apply Subtype.ext
    rw [dAt_val y _ (k.trans h),← twice h k]
    exact eq.symm
  refine ⟨W,k,hw,?_⟩
  have r : restrict M.F k ((fromCoeff x).f.app (op V) s) =
      (fromCoeff x).f.app (op W) (shrink k s) :=
    ConcreteCategory.congr_hom ((fromCoeff x).f.naturality (homOfLE k).op).symm s
  rw [r,e,fromCycle y x hx (k.trans h),map_zero]

lemma coordSelf (y : Fin n → Sec H.F U) : coordRes (le_refl U) y = y :=
  funext fun _ => rid _ _

/-- Local horizontal exactness in all positive degrees. -/
theorem rowExact (a : Resolves y E v) (injM : DInjective M)
    (x : Coeff M n (q+1) U) (hx : cob M y x = 0) :
    ∃ t : Coeff M n q U, cob M y t = x := by
  obtain ⟨g,hg,e⟩ := extendLocal y injM (fromCoeff x)
    (fun V h s hs => killsImage x hx h s ((a V h).positive q _ s.property.1 hs))
  refine ⟨fun I => g (gen H le_rfl I),?_⟩
  funext I
  have b := onBoundary (M := M) y (le_refl U) g hg I
  rw [e,onGen,rid,coordSelf] at b
  exact b.symm

def augMap (E : DModule H) (v : Sec E.F ⊤) (_h : V ≤ U) (n : ℕ) :
    supported H n 0 U V →ₗ[ℂ] Sec E.F V where
  toFun s := aug E v s.val
  map_add' s t := augAdd E v s.property.1 t.property.1
  map_smul' c s := by
    let P : ops H V := ⟨s.val (empty n),s.property.1 _⟩
    change E.act (c • P.val) _ = c • E.act P.val _
    rw [asmul E c P]
    rfl

lemma ontoAug (a : Resolves y E v) (h : V ≤ U) :
    Function.Surjective (augMap E v h n) := by
  intro w
  obtain ⟨s,hs,e⟩ := (a V h).onto w
  exact ⟨⟨s,hs,fun l => (l h).elim⟩,e⟩

/-- A closed degree-zero tuple descends along the augmentation on every
subopen. Surjectivity there forces the resulting maps to be compatible. -/
theorem rowZero (a : Resolves y E v) (x : Coeff M n 0 U) (hx : cob M y x = 0) :
    ∃ f : Family E M U, LocalHom E M f ∧
      ∀ I, f ⟨U,le_refl U⟩ (restrict E.F le_top v) = x I := by
  let F := fromCoeff x
  have fac (V) (h : V ≤ U) : ∃ f : Sec E.F V →ₗ[ℂ] Sec M.F V,
      ∀ s : supported H n 0 U V, f (aug E v s.val) = F.f.app (op V) s := by
    let A := augMap E v h n
    let B : supported H n 0 U V →ₗ[ℂ] Sec M.F V := (F.f.app (op V)).hom
    obtain ⟨g,hg⟩ := LinearMap.exists_rightInverse_of_surjective A (LinearMap.range_eq_top.mpr (ontoAug a h))
    refine ⟨B.comp g,fun s => ?_⟩
    change B (g (A s)) = B s
    rw [← sub_eq_zero,← map_sub]
    apply killsImage x hx h
    apply (a V h).zero _ ((g (A s) - s).property.1)
    change A (g (A s) - s) = 0
    rw [map_sub,← LinearMap.comp_apply,hg,LinearMap.id_apply,sub_self]
  choose f hf using fac
  refine ⟨fun W => f W.val W.property,?_,?_⟩
  · intro V h w
    obtain ⟨s,rfl⟩ := ontoAug a h w
    change (∀ W (k : W ≤ V), restrict M.F k (f V h (aug E v s.val)) =
      f W (k.trans h) (restrict E.F k (aug E v s.val))) ∧
      ∀ P : Operator H V, DifferentialOperator P →
        f V h (E.act P (aug E v s.val)) = M.act P (f V h (aug E v s.val))
    constructor
    · intro W k
      rw [hf,← augRes E v k s.property.1]
      exact (ConcreteCategory.congr_hom (F.f.naturality (homOfLE k).op).symm s).trans
        (hf W (k.trans h) (shrink k s)).symm
    · intro P hp
      rw [hf,← augLeft E v hp s.property.1]
      exact (hf V h (operated s le_rfl ⟨P,hp⟩)).trans (F.linear V s ⟨P,hp⟩)
  · intro I
    have b := hf U le_rfl (gen H le_rfl I)
    have eq : I = empty n := by ext i; exact Fin.elim0 i
    subst I
    unfold F at b
    rw [onGen,rid] at b
    simpa [gen,DopPointFreeResolution.aug,basis,aone] using b

end GeoVolumeTwo.DopPointSolStalk

attribute [local instance] GeoVolumeTwo.DopPointSolStalk.closed
namespace GeoVolumeTwo.DopPointSolStalk
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Classical
open AnalyticD Spencer Spencer.Hol Spencer.Coordinates DopPointFreeResolution
open SpencerHomComparison SpencerHomComparison.Total
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
variable {T : TopCat.{0}} {H : Functions T} {U V W : Opens T} {n q : ℕ}
  {p : T} {F G : Sh T} {M N E : DModule H} {v : Sec E.F ⊤} {y : Fin n → Sec H.F U}

abbrev S (p : T) (F : Sh T) := (stalk p).obj F
abbrev gm (F : Sh T) (h : p ∈ U) : F.obj.obj (op U) ⟶ S p F :=
  TopCat.Presheaf.germ F.obj U p h

lemma gres (h : p ∈ V) (k : V ≤ U) (s : Sec F U) :
    gm F h (restrict F k s) = gm F (k h) s :=
  TopCat.Presheaf.germ_res_apply F.obj (homOfLE k) p h s

lemma reprG (h : p ∈ U) (s : S p F) :
    ∃ V, ∃ _k : V ≤ U, ∃ hv : p ∈ V, ∃ t : Sec F V, gm F hv t = s :=
  by obtain ⟨V,k,hv,t,e⟩ := TopCat.Presheaf.exists_le_germ_eq F.obj s h; exact ⟨V,k,hv,t,e⟩

lemma zeroG (h : p ∈ U) (s : Sec F U) (e : gm F h s = 0) :
    ∃ V, ∃ k : V ≤ U, p ∈ V ∧ restrict F k s = 0 := by
  obtain ⟨V,hv,i,j,r⟩ := TopCat.Presheaf.germ_eq F.obj p h h s 0
    (e.trans (map_zero _).symm)
  rw [map_zero] at r
  exact ⟨V,leOfHom i,hv,r⟩

lemma mapG (f : F ⟶ G) (h : p ∈ U) (s : Sec F U) :
    (stalk p).map f (gm F h s) = gm G h (f.hom.app (op U) s) :=
  TopCat.Presheaf.stalkFunctor_map_germ_apply _ _ _ _ _

lemma descend {B : Type} [AddCommGroup B] [Module ℂ B] (h : p ∈ U)
    (f : ∀ V, V ≤ U → p ∈ V → Sec F V →ₗ[ℂ] B)
    (res : ∀ V (k : V ≤ U) W (l : W ≤ V) (hw : p ∈ W) s,
      f W (l.trans k) hw (restrict F l s) = f V k (l hw) s) :
    ∃ a : S p F →ₗ[ℂ] B, ∀ V (k : V ≤ U) (hv : p ∈ V) s, a (gm F hv s) = f V k hv s := by
  choose V k hv t ht using fun s : S p F => reprG h s
  let a := fun s => f (V s) (k s) (hv s) (t s)
  have e (W) (l : W ≤ U) (hw : p ∈ W) s : a (gm F hw s) = f W l hw s := by
    let x := gm F hw s
    obtain ⟨Z,hz,i,j,r⟩ := TopCat.Presheaf.germ_eq F.obj p (hv x) hw _ _ (ht x)
    change f (V x) (k x) (hv x) (t x) = _
    rw [← res _ (k x) _ (leOfHom i) hz,← res _ l _ (leOfHom j) hz]
    exact congrArg (f Z _ hz) r
  refine ⟨{ toFun := a, map_add' := ?_, map_smul' := ?_ },e⟩
  · intro s t
    obtain ⟨A,i,ha,u,rfl⟩ := reprG h s
    obtain ⟨B,j,hb,w,rfl⟩ := reprG ha t
    rw [← gres hb j u,← map_add,e B (j.trans i),e B (j.trans i),e B (j.trans i),map_add]
  · intro c s
    obtain ⟨A,i,ha,u,rfl⟩ := reprG h s
    rw [← map_smul,e A i,e A i,map_smul]
    rfl

abbrev St (p : T) (F : Sh T) (n q : ℕ) := ModuleCat.of ℂ (Index n q → S p F)
abbrev gs (F : Sh T) (h : p ∈ U) (x : Index n q → Sec F U) : St p F n q :=
  fun I => gm F h (x I)
abbrev rs (F : Sh T) (k : V ≤ U) (x : Index n q → Sec F U) :=
  fun I => restrict F k (x I)

lemma reprS (h : p ∈ U) (x : St p F n q) :
    ∃ V, ∃ _k : V ≤ U, ∃ hv : p ∈ V, ∃ t : Index n q → Sec F V, gs F hv t = x := by
  let R := fun (I : Index n q) (V : Opens T) (_ : V ≤ U) =>
    ∀ hv : p ∈ V, ∃ t : Sec F V, gm F hv t = x I
  obtain ⟨V,k,hv,r⟩ := common p h R (by
    intro I V k a W l hw
    obtain ⟨s,hs⟩ := a (l hw)
    exact ⟨restrict F l s,(gres hw l s).trans hs⟩) (by
    intro I
    obtain ⟨V,k,hv,s,hs⟩ := reprG h (x I)
    exact ⟨V,k,hv,fun _ => ⟨s,hs⟩⟩)
  choose t ht using fun I => r I hv
  exact ⟨V,k,hv,t,funext ht⟩

lemma zeroS (h : p ∈ U) (x : Index n q → Sec F U) (e : gs F h x = 0) :
    ∃ V, ∃ k : V ≤ U, p ∈ V ∧ rs F k x = 0 := by
  obtain ⟨V,k,hv,r⟩ := common p h (fun I V k => restrict F k (x I) = 0) (by
    intro I V k a W l
    rw [← restrict_twice F k l,a,map_zero]) (fun I => zeroG h (x I) (congrFun e I))
  exact ⟨V,k,hv,funext r⟩

lemma mulExists (M : DModule H) (h : p ∈ U) (y : Sec H.F U) :
    ∃ a : Module.End ℂ (S p M.F), ∀ V (k : V ≤ U) (hv : p ∈ V) s,
      a (gm M.F hv s) = gm M.F hv (M.mul (restrict H.F k y) s) := by
  apply descend (F := M.F) h (fun V k hv =>
    (gm M.F hv).hom.comp (M.mul (restrict H.F k y)))
  intro V k W l hw s
  change gm M.F hw (M.mul _ _) = gm M.F (l hw) (M.mul _ _)
  rw [← gres hw l (M.mul _ _),M.natural,restrict_twice]

def hor (M : DModule H) (h : p ∈ U) (y : Fin n → Sec H.F U) (q : ℕ) :
    St p M.F n q ⟶ St p M.F n (q+1) :=
  ModuleCat.ofHom (LinearMap.pi fun I => ∑ j : Fin (q+1), (-1 : ℤ)^j.val •
    (mulExists M h (y (I j))).choose.comp (LinearMap.proj (DopPointLocalKoszul.delete I j)))

lemma horGs (h : p ∈ U) (k : V ≤ U) (hv : p ∈ V) (x : Coeff M n q V) :
    hor M h y q (gs M.F hv x) = gs M.F hv (cob M (coordRes k y) x) := by
  funext I
  change (∑ j : Fin (q+1), (-1 : ℤ)^j.val • (mulExists M h (y (I j))).choose.comp
    (LinearMap.proj (DopPointLocalKoszul.delete I j))) (fun J => gm M.F hv (x J)) =
      gm M.F hv (cob M (coordRes k y) x I)
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.comp_apply,LinearMap.proj_apply,cob,map_sum,map_zsmul]
  apply Finset.sum_congr rfl
  intro j _
  rw [(mulExists M h _).choose_spec V k hv]
  rfl

lemma cobRes (k : V ≤ U) (x : Coeff M n q U) :
    rs M.F k (cob M y x) = cob M (coordRes k y) (rs M.F k x) := by
  funext I
  simp only [rs,cob,map_sum,map_zsmul,M.natural]
  rfl

lemma horCycle (h : p ∈ U) (x : St p M.F n q) (hx : hor M h y q x = 0) :
    ∃ V, ∃ k : V ≤ U, ∃ hv : p ∈ V, ∃ t : Coeff M n q V,
      gs M.F hv t = x ∧ cob M (coordRes k y) t = 0 := by
  obtain ⟨V,k,hv,t,rfl⟩ := reprS h x
  rw [horGs h k hv] at hx
  obtain ⟨W,l,hw,e⟩ := zeroS hv _ hx
  refine ⟨W,l.trans k,hw,rs M.F l t,funext fun I => gres hw l (t I),?_⟩
  rw [cobRes,twice] at e
  exact e

lemma rowGerm (a : Resolves y E v) (injM : DInjective M) (h : p ∈ U)
    (x : St p M.F n (q+1)) (hx : hor M h y (q+1) x = 0) :
    ∃ t, hor M h y q t = x := by
  obtain ⟨V,k,hv,s,rfl,e⟩ := horCycle h x hx
  obtain ⟨t,rfl⟩ := rowExact (a.sub k) injM s e
  exact ⟨gs M.F hv t,horGs h k hv t⟩

def vert (p : T) (n q : ℕ) (f : F ⟶ G) : St p F n q ⟶ St p G n q :=
  ModuleCat.ofHom (LinearMap.pi fun I => ((stalk p).map f).hom.comp (LinearMap.proj I))

lemma vg (f : F ⟶ G) (h : p ∈ U) (x : Index n q → Sec F U) :
    vert p n q f (gs F h x) = gs G h (fun I => f.hom.app (op U) (x I)) :=
  funext fun _ => mapG f h _

lemma vv {A : Sh T} (f : F ⟶ G) (g : G ⟶ A) (z : f ≫ g = 0) :
    vert p n q f ≫ vert p n q g = 0 := by
  apply ConcreteCategory.hom_ext
  intro x
  funext I
  exact ConcreteCategory.congr_hom (show (stalk p).map f ≫ (stalk p).map g = 0 by
    rw [← Functor.map_comp,z,Functor.map_zero]) (x I)

lemma vh (h : p ∈ U) (f : M.F ⟶ N.F) (hf : LinearOverD (L := M) (N := N) f) :
    hor M h y q ≫ vert p n (q+1) f = vert p n q f ≫ hor N h y q := by
  apply ConcreteCategory.hom_ext
  intro x
  obtain ⟨V,k,hv,t,rfl⟩ := reprS h x
  rw [ModuleCat.comp_apply,ModuleCat.comp_apply,horGs h k hv,vg,vg,horGs h k hv]
  apply congrArg (gs N.F hv)
  funext I
  have m (u : Sec H.F V) (s : Sec M.F V) :
      f.hom.app (op V) (M.mul u s) = N.mul u (f.hom.app (op V) s) := by
    simpa only [M.functions,N.functions] using hf _ (timesD u) s
  simp only [cob,map_sum,map_zsmul,m]

lemma ve {A : Sh T} (f : F ⟶ G) (g : G ⟶ A) (z : f ≫ g = 0)
    (ex : LocallyExact f g) : ExactPair (vert p n q f) (vert p n q g) := by
  have e := (exact_iff_local (ShortComplex.mk f g z)).mpr ex
  have t := (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact _).mp e p
  rw [ShortComplex.moduleCat_exact_iff] at t
  have a : (ShortComplex.mk _ _ (vv (p := p) (n := n) (q := q) f g z)).Exact := by
    rw [ShortComplex.moduleCat_exact_iff]
    intro x hx
    choose u hu using fun I => t (x I) (congrFun hx I)
    exact ⟨u,funext hu⟩
  exact fun _ x hx => a.exact_up_to_refinements x hx

lemma cobSq (a : Resolves y E v) (x : Coeff M n q U) :
    cob M y (cob M y x) = 0 := by
  let F := fromCoeff x
  let g := (F.f.app (op U)).hom.toAddMonoidHom
  let d := ((diffPre y q).app (op U)).hom.toAddMonoidHom
  have val (I : Index n (q+1)) : (g.comp d) (gen H le_rfl I) = cob M y x I := by
    refine (onBoundary (M := M) y (le_refl U) g (F.linear U) I).trans ?_
    change cob M _ (fun J => (fromCoeff x).f.app (op U) (gen H le_rfl J)) I = _
    simp only [coordSelf,onGen,SpencerInjectives.rid]
  have lin (s) (P : SpencerInjectives.ops H U) :
      (g.comp d) (operated s le_rfl P) = M.act P.val ((g.comp d) s) := by
    have e : d (operated s le_rfl P) = operated (d s) le_rfl P := by
      change dAt y (operated s le_rfl P) = operated (dAt y s) le_rfl P
      apply Subtype.ext
      rw [dAt_val y _ le_rfl]
      change boundary _ (left P.val s.val) = left P.val (dAt y s).val
      rw [bleft,dAt_val y _ le_rfl]
    rw [AddMonoidHom.comp_apply,e]
    exact F.linear _ _ _
  funext I
  have b := onBoundary (M := M) y (le_refl U) (g.comp d) lin I
  rw [coordSelf] at b
  have bb := b.trans (congrArg (fun u : Coeff M n (q+1) U => cob M y u I) (funext val))
  have z : dAt y (dAt y (gen H (le_refl U) I)) = 0 := by
    apply Subtype.ext
    rw [dAt_val y _ le_rfl,dAt_val y _ le_rfl]
    exact (a _ le_rfl).square q _ (free I)
  rw [← bb]
  change g (dAt y (dAt y _)) = 0
  rw [z,map_zero]

lemma hh (a : Resolves y E v) (h : p ∈ U) (M : DModule H) (q : ℕ) :
    hor M h y q ≫ hor M h y (q+1) = 0 := by
  apply ConcreteCategory.hom_ext
  intro x
  obtain ⟨V,k,hv,t,rfl⟩ := reprS h x
  rw [ModuleCat.comp_apply,horGs h k hv,horGs h k hv,cobSq (a.sub k)]
  exact funext fun _ => map_zero _

lemma vmono (f : F ⟶ G) [Mono f] : Mono (vert p n q f) := by
  have m : Mono ((stalk p).map f) := by unfold stalk; infer_instance
  apply (ModuleCat.mono_iff_injective _).mpr
  intro x z e
  exact funext fun I => (ModuleCat.mono_iff_injective _).mp m (congrFun e I)

variable {L : DModule H} (R : Resolution L)

def sign {A B : Vec} (i : ℕ) (f : A ⟶ B) := if Even i then f else -f

/-- The stalk double complex. The horizontal differential uses the coordinates,
and the vertical differential in column i has sign (-1)^i. -/
def grid (a : Resolves y E v) (h : p ∈ U) : Grid Vec where
  X i j := St p (R.term j).F n i
  h i j := hor (R.term j) h y i
  v i j := sign i (vert p n i (delta R j (↑(j+1 : ℕ))))
  hh i j := hh a h _ _
  vv i j := by
    have z := vv (p := p) (n := n) (q := i) _ _ (delta_sq R j (↑(j+1 : ℕ)) (↑(j+1+1 : ℕ)))
    unfold sign
    split
    · exact z
    · rw [Preadditive.neg_comp,Preadditive.comp_neg,neg_neg,z]
  hv i j := by
    have eq := vh (y := y) (q := i) h _ (R.linear j (↑(j+1 : ℕ)))
    by_cases b : Even i <;> simp only [sign,Nat.even_add_one,b,not_true_eq_false,not_false_eq_true,ite_true,ite_false,Preadditive.comp_neg,Preadditive.neg_comp,delta,eq,add_neg_cancel,neg_add_cancel]

open scoped ZeroObject
def terms (p : T) (F : Sh T) (n : ℕ) : ℤ → Vec
  | .ofNat q => St p F n q
  | .negSucc _ => 0

def differential (h : p ∈ U) (y : Fin n → Sec H.F U) (L : DModule H) :
    ∀ i : ℤ, terms p L.F n i ⟶ terms p L.F n (i+1)
  | .ofNat q => hor L h y q
  | .negSucc _ => 0

def kos (a : Resolves y E v) (h : p ∈ U) (L : DModule H) : CochainComplex Vec ℤ :=
  CochainComplex.of (terms p L.F n) (differential h y L) (by
    intro i
    cases i with
    | ofNat q => exact hh a h L q
    | negSucc _ => exact zero_comp)

lemma kosD (a : Resolves y E v) (h : p ∈ U) (L : DModule H) (i : ℤ) :
    (kos a h L).d i (i+1) = differential h y L i :=
  CochainComplex.of_d _ _ _

lemma kosNeg (a : Resolves y E v) (h : p ∈ U) (L : DModule H) (i : ℤ) (hi : i < 0) :
    IsZero ((kos a h L).X i) := by
  cases i with
  | ofNat i => exact False.elim ((Int.natCast_nonneg i).not_gt hi)
  | negSucc _ => exact isZero_zero _

lemma signExact {A B C : Vec} (i : ℕ) {f : A ⟶ B} {g : B ⟶ C}
    (a : ExactPair f g) : ExactPair (sign i f) (sign i g) ∧ ExactPair f (sign i g) := by
  unfold sign
  split
  · exact ⟨a,a⟩
  constructor
  · intro Z x hx
    rw [Preadditive.comp_neg,neg_eq_zero] at hx
    obtain ⟨Z',π,hπ,t,e⟩ := a x hx
    exact ⟨Z',π,hπ,-t,by rw [Preadditive.neg_comp,Preadditive.comp_neg,neg_neg,e]⟩
  · intro Z x hx
    rw [Preadditive.comp_neg,neg_eq_zero] at hx
    exact a x hx

def bottom (a : Resolves y E v) (h : p ∈ U) :
    Edge (grid R a h).flip (kos a h L) where
  neg := kosNeg a h L
  a i := vert p n i (eta R)
  mono i := by
    have := (zero_exact R).2
    exact vmono _
  cycle i := by
    change vert p n i (eta R) ≫ sign i (vert p n i (delta R 0 1)) = 0
    unfold sign
    split
    · exact vv _ _ (eta_sq R)
    · rw [Preadditive.comp_neg,vv _ _ (eta_sq R),neg_zero]
  comm i := by
    have d : (kos a h L).d i (↑(i+1 : ℕ)) = hor L h y i := kosD a h L i
    rw [d]
    exact (vh (y := y) (q := i) h _ R.augLinear).symm
  exact₀ i := (signExact i (ve _ _ (eta_sq R) (zero_exact R).1)).2
  exact i j := by
    have e := positive_exact R i (Int.natCast_nonneg _)
    rw [show (i : ℤ)+2 = ↑(i+1+1 : ℕ) by omega,show (i : ℤ)+1 = ↑(i+1 : ℕ) by omega] at e
    exact (signExact j (ve _ _ (delta_sq R _ _ _) e)).1

def atVac (v : Sec E.F ⊤) (D : Represents E M) (V : Opens T) :
    Sec D.F V →ₗ[ℂ] Sec M.F V where
  toFun s := D.e V s ⟨V,le_refl V⟩ (restrict E.F le_top v)
  map_add' s t := by rw [map_add]; rfl
  map_smul' c s := by rw [map_smul]; rfl

lemma atRes (D : Represents E M) (s : Sec D.F V) (k : W ≤ V) :
    atVac v D W (restrict D.F k s) = restrict M.F k (atVac v D V s) := by
  change D.e W (restrict D.F k s) ⟨W,le_refl W⟩ (restrict E.F le_top v) = restrict M.F k (D.e V s ⟨V,le_refl V⟩ (restrict E.F le_top v))
  rw [D.res,(D.valid V s V le_rfl _).1 W k,restrict_twice]

lemma vacuumMap (v : Sec E.F ⊤) (D : Represents E M) (p : T) :
    ∃ f : S p D.F →ₗ[ℂ] S p M.F, ∀ V (hv : p ∈ V) s,
      f (gm D.F hv s) = gm M.F hv (atVac v D V s) := by
  obtain ⟨f,hf⟩ := descend (F := D.F) (show p ∈ (⊤ : Opens T) from trivial)
    (fun V _ hv => (gm M.F hv).hom.comp (atVac v D V)) (by
      intro V k W l hw s
      change gm M.F hw (atVac v D W _) = gm M.F (l hw) (atVac v D V s)
      rw [atRes,gres])
  exact ⟨f,fun V => hf V le_top⟩

def edgeMap (n : ℕ) (v : Sec E.F ⊤) (D : Represents E M) (p : T) :
    S p D.F ⟶ St p M.F n 0 :=
  ModuleCat.ofHom (LinearMap.pi fun _ => (vacuumMap v D p).choose)

lemma edgeG (D : Represents E M) (hv : p ∈ V) (s : Sec D.F V) :
    edgeMap n v D p (gm D.F hv s) = gs M.F hv (fun _ => atVac v D V s) :=
  funext fun _ => (vacuumMap v D p).choose_spec V hv s

lemma edgeMono (D : Represents E M) (a : Resolves y E v) (h : p ∈ U) :
    Mono (edgeMap n v D p) := by
  apply (ModuleCat.mono_iff_injective _).mpr
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨V,k,hv,s,rfl⟩ := reprG h x
  rw [edgeG] at hx
  obtain ⟨W,l,hw,e⟩ := zeroG hv (atVac v D V s) (congrFun hx (empty n))
  rw [← gres hw l s]
  suffices r : restrict D.F l s = 0 by rw [r,map_zero]
  apply D.inj
  rw [map_zero]
  funext Z
  apply LinearMap.ext
  intro w
  obtain ⟨t,ht,rfl⟩ := (a Z.val (Z.property.trans (l.trans k))).onto w
  rw [D.res]
  change D.e V s _ (E.act _ _) = 0
  rw [(D.valid V s _ _ _).2 _ (ht _)]
  have b := (D.valid V s V (le_refl V) (restrict E.F le_top v)).1 Z.val (Z.property.trans l)
  rw [restrict_twice] at b
  rw [← b,← restrict_twice M.F l Z.property]
  change M.act _ (restrict M.F Z.property (restrict M.F l (atVac v D V s))) = 0
  rw [e,map_zero,map_zero]

def Ann (y : Fin n → Sec H.F U) (E : DModule H) (v : Sec E.F ⊤) :=
  ∀ V (k : V ≤ U) i, E.mul (coordRes k y i) (restrict E.F le_top v) = 0

lemma edgeCycle (D : Represents E M) (ann : Ann y E v) (h : p ∈ U) :
    edgeMap n v D p ≫ hor M h y 0 = 0 := by
  apply ConcreteCategory.hom_ext
  intro x
  obtain ⟨V,k,hv,s,rfl⟩ := reprG h x
  rw [ModuleCat.comp_apply,edgeG,horGs h k hv]
  funext I
  change gm M.F hv (cob M _ _ I) = 0
  have z (i) : M.mul (coordRes k y i) (atVac v D V s) = 0 := by
    have e := (D.valid V s V le_rfl (restrict E.F le_top v)).2 _ (timesD (coordRes k y i))
    rw [E.functions,M.functions,ann V k i,map_zero] at e
    exact e.symm
  simp [cob,z]

lemma edgeExact (D : Represents E M) (a : Resolves y E v) (h : p ∈ U)
    (x : St p M.F n 0) (hx : hor M h y 0 x = 0) :
    ∃ t, edgeMap n v D p t = x := by
  obtain ⟨V,k,hv,t,rfl,e⟩ := horCycle h x hx
  obtain ⟨f,hf,r⟩ := rowZero (a.sub k) t e
  obtain ⟨s,rfl⟩ := (D.range V f).mpr hf
  refine ⟨gm D.F hv s,?_⟩
  rw [edgeG]
  exact congrArg (gs M.F hv) (funext r)

lemma edgeComm {D : Represents E M} {B : Represents E N} {u : M.F ⟶ N.F}
    {f : D.F ⟶ B.F} (hf : Post D B u f) :
    edgeMap n v D p ≫ vert p n 0 u = (stalk p).map f ≫ edgeMap n v B p := by
  apply ConcreteCategory.hom_ext
  intro x
  obtain ⟨V,k,hv,s,rfl⟩ := reprG (show p ∈ (⊤ : Opens T) from trivial) x
  rw [ModuleCat.comp_apply,ModuleCat.comp_apply,edgeG,vg,mapG,edgeG]
  exact congrArg (gs N.F hv) (funext fun _ => (hf V s ⟨V,le_refl V⟩ _).symm)

lemma pair {A B C : Vec} {f : A ⟶ B} {g : B ⟶ C} (z : f ≫ g = 0)
    (e : ∀ x, g x = 0 → ∃ t, f t = x) : ExactPair f g :=
  fun _ x hx => ((ShortComplex.moduleCat_exact_iff (ShortComplex.mk _ _ z)).mpr e).exact_up_to_refinements x hx

variable {R} {K : CochainComplex (Sh T) ℤ}
abbrev stalkK (p : T) (K : CochainComplex (Sh T) ℤ) :=
  ((stalk p).mapHomologicalComplex (ComplexShape.up ℤ)).obj K

lemma leftEdge (a : Resolves y E v) (ann : Ann y E v) (h : p ∈ U)
    (hk : HomComplex E R K) : Nonempty (Edge (grid R a h) (stalkK p K)) := by
  obtain ⟨e,inj,range,res,comm⟩ := hk
  let D (j : ℤ) : Represents E (R.term j) := ⟨K.X j,e j,inj j,range j,res j⟩
  have post (j k : ℤ) : Post (D j) (D k) (delta R j k) (K.d j k) := comm j k
  refine ⟨⟨?_,fun j => edgeMap n v (D j) p,fun j => edgeMono (D j) a h,
    fun j => edgeCycle (D j) ann h,?_,?_,?_⟩⟩
  · intro j hj
    exact (stalk p).map_isZero ((D j).zero ((R.nonneg j hj).of_iso (R.iso j).symm))
  · intro j
    change edgeMap n v (D j) p ≫ sign 0 (vert p n 0 (delta R j (↑(j+1 : ℕ)))) = _
    rw [sign,ite_eq_left (by decide : Even (0 : ℕ))]
    exact edgeComm (post j (↑(j+1 : ℕ)))
  · intro j
    exact pair (edgeCycle (D j) ann h) (edgeExact (D j) a h)
  · intro i j
    exact pair (hh a h (R.term j) i) (rowGerm a (R.inj j) h)

/-- Both edges map quasi-isomorphically to the same total complex. -/
theorem comparison (a : Resolves y E v) (ann : Ann y E v) (h : p ∈ U)
    (hk : HomComplex E R K) (i : ℤ) :
    Nonempty (S p (K.homology i) ≅ (kos a h L).homology i) := by
  obtain ⟨l⟩ := leftEdge a ann h hk
  let b := bottom R a h
  let _ : HasFiniteBiproducts Vec := HasFiniteBiproducts.of_hasFiniteProducts
  let d := (grid R a h).diagonal
  have := l.quasi d
  have := b.quasi d.flip
  have m : (stalkK p K).homology i ≅ S p (K.homology i) :=
    (K.sc i).mapHomologyIso (TopCat.Sheaf.forget Vec T ⋙ TopCat.Presheaf.stalkFunctor Vec p)
  exact ⟨m.symm ≪≫ isoOfQuasiIsoAt (l.map d) i ≪≫
    (isoOfQuasiIsoAt (b.map d.flip) i).symm⟩

open DopPointLocalKoszul
variable {z : U}

structure Triv (L : DModule H) where
  i : L.F ≅ H.F
  mul : ∀ {V} (f : Sec H.F V) (s : Sec L.F V),
    i.hom.hom.app (op V) (L.mul f s) = H.mul f (i.hom.hom.app (op V) s)

lemma trivialize (hl : StructureModule L) : Nonempty (Triv L) := by
  obtain ⟨i,e⟩ := hl
  refine ⟨i,?_⟩
  intro V f s
  have a := e _ (timesD f) s
  rw [L.functions] at a
  change _ = H.mul (restrict H.F (le_refl V) f) _ at a
  rw [SpencerInjectives.rid] at a
  exact a

variable (d : Triv L)
def push (x : Coeff L n q V) : Term H n V q := fun I => d.i.hom.hom.app (op V) (x I)
def back (x : Term H n V q) : Coeff L n q V := fun I => d.i.inv.hom.app (op V) (x I)

lemma pushBack (x : Term H n V q) : push d (back d x) = x := by
  funext I
  exact ConcreteCategory.congr_hom
    (congrArg (fun u : H.F ⟶ H.F => u.hom.app (op V)) d.i.inv_hom_id) (x I)

lemma pushInj : Function.Injective (push (V := V) (n := n) (q := q) d) :=
  fun _ _ e => funext fun I =>
    (ModuleCat.mono_iff_injective (d.i.hom.hom.app (op V))).mp (by infer_instance) (congrFun e I)

lemma pushCob (x : Coeff L n q U) :
    push d (cob L y x) = cochainBoundary H y (push d x) := by
  funext I
  simp only [push,cob,cochainBoundary,map_sum,map_zsmul,d.mul]

lemma pushRes (k : V ≤ U) (x : Coeff L n q U) :
    push d (rs L.F k x) = DopPointLocalKoszul.cut H k (push d x) :=
  funext fun I => (natural d.i.hom k (x I)).symm

lemma evalExists (p : T) (d : Triv L) :
    ∃ f : S p L.F →ₗ[ℂ] ℂ, ∀ V (hv : p ∈ V) s,
      f (gm L.F hv s) = H.ev V (d.i.hom.hom.app (op V) s) ⟨p,hv⟩ := by
  obtain ⟨f,hf⟩ := descend (F := L.F) (show p ∈ (⊤ : Opens T) from trivial)
    (fun V _ hv => (LinearMap.proj (⟨p,hv⟩ : V)).comp
      ((H.ev V).comp (d.i.hom.hom.app (op V)).hom)) (by
      intro V k W l hw s
      change H.ev W (d.i.hom.hom.app (op W) (restrict L.F l s)) _ = _
      rw [← natural,H.natural]
      rfl)
  exact ⟨f,fun V => hf V le_top⟩

def topIndex (n : ℕ) : Index n n := OrderEmbedding.ofStrictMono id strictMono_id

def value (d : Triv L) (p : T) (n : ℕ) : St p L.F n n ⟶ ModuleCat.of ℂ ℂ :=
  ModuleCat.ofHom ((evalExists p d).choose.comp (LinearMap.proj (topIndex n)))

lemma valueGs (hv : p ∈ V) (x : Coeff L n n V) :
    value d p n (gs L.F hv x) = H.ev V (push d x (topIndex n)) ⟨p,hv⟩ :=
  (evalExists p d).choose_spec V hv _

lemma valueOnto (a : ExactChart H z y) : Function.Surjective (value d z.val n) := by
  intro c
  obtain ⟨s,hs⟩ := (a U le_rfl).2.2.2.2.2 z c
  refine ⟨gs L.F z.property (back d (fun _ => s)),?_⟩
  rw [valueGs,pushBack]
  exact hs

abbrev prev (a : Resolves y E v) (h : p ∈ U) (L : DModule H) (q : ℕ) :=
  (kos a h L).d ((q : ℤ)-1) q

lemma localBoundary (a : Resolves y E v) (h : p ∈ U) (k : V ≤ U) (hv : p ∈ V)
    (x : Coeff L n q V) (e : Coboundary H (coordRes k y) q (push d x)) :
    ∃ t, prev a h L q t = gs L.F hv x := by
  cases q with
  | zero =>
    rw [Coboundary] at e
    have eq : x = 0 := pushInj d (e.trans (funext fun _ => (map_zero _).symm))
    subst x
    exact ⟨0,by rw [map_zero]; exact funext fun _ => (map_zero _).symm⟩
  | succ q =>
    rw [Coboundary] at e
    obtain ⟨t,ht⟩ := e
    have eq : cob L (coordRes k y) (back d t) = x := by
      apply pushInj d
      rw [pushCob,pushBack,ht]
    unfold prev
    rw [show (↑(q+1 : ℕ) : ℤ)-1 = q by omega]
    have r : (kos a h L).d q (↑(q+1 : ℕ)) = hor L h y q := kosD a h L q
    rw [r]
    exact ⟨gs L.F hv (back d t),(horGs (y := y) h k hv (back d t)).trans (congrArg (gs L.F hv) eq)⟩

include d in
lemma boundaryCriterion (a : Resolves y E v) (ex : ExactChart H z y)
    (x : St z.val L.F n q) (hx : hor L z.property y q x = 0)
    (hz : ∀ e : q = n, value d z.val n (e ▸ x) = 0) :
    ∃ t, prev a z.property L q t = x := by
  obtain ⟨V,k,hv,s,rfl,hs⟩ := horCycle z.property x hx
  have cy : cochainBoundary H (coordRes k y) (push d s) = 0 := by
    rw [← pushCob,hs]
    exact funext fun _ => map_zero _
  obtain ⟨W,l,hw,hb⟩ := ((ex V k).2.2.2.2.1 q _ cy ⟨z.val,hv⟩).mp (by
    intro _ eq I
    subst q
    have a := hz rfl
    change value d z.val n (gs L.F hv s) = 0 at a
    rw [valueGs] at a
    rw [show I = topIndex n by ext i; exact congrArg Fin.val (congrFun I.strictMono.eq_id i)]
    exact a)
  have b := localBoundary d a z.property (l.trans k) hw (rs L.F l s) (by
    rw [pushRes,← twice k l y]
    exact hb)
  have g : gs L.F hw (rs L.F l s) = gs L.F hv s := funext fun I => gres hw l (s I)
  rwa [g] at b

lemma topClosed (h : p ∈ U) (y : Fin n → Sec H.F U) (L : DModule H) :
    hor L h y n = 0 := by
  apply ConcreteCategory.hom_ext
  intro x
  funext I
  have a := Fintype.card_le_of_injective I I.injective
  simp at a

lemma valuePrev (a : Resolves y E v)
    (hy : ∀ i, H.ev U (y i) z = 0) :
    prev a z.property L n ≫ value d z.val n = 0 := by
  cases n with
  | zero =>
    have neg := kosNeg a z.property L ((↑(0 : ℕ) : ℤ)-1) (by decide)
    exact neg.eq_of_src _ _
  | succ q =>
    unfold prev
    rw [show (↑(q+1 : ℕ) : ℤ)-1 = q by omega]
    have e : (kos a z.property L).d q (↑(q+1 : ℕ)) = hor L z.property y q :=
      kosD a z.property L q
    rw [e]
    change hor L z.property y q ≫ value d z.val (q+1) = 0
    apply ConcreteCategory.hom_ext
    intro x
    obtain ⟨V,k,hv,t,rfl⟩ := reprS z.property x
    rw [ModuleCat.comp_apply,horGs z.property k hv,valueGs,pushCob]
    change H.ev V _ ⟨z.val,hv⟩ = 0
    have yz (i) : H.ev V (coordRes k y i) ⟨z.val,hv⟩ = 0 :=
      (H.natural k _ _).trans (hy i)
    simp only [cochainBoundary,map_sum,map_zsmul,Finset.sum_apply,Pi.smul_apply,
      H.product,Pi.mul_apply,yz,zero_mul,smul_zero,Finset.sum_const_zero]

lemma quotientIso (B : ShortComplex Vec) (hg : B.g = 0)
    (u : B.X₂ ⟶ ModuleCat.of ℂ ℂ) (surj : Function.Surjective u) (hu : B.f ≫ u = 0)
    (ex : ∀ x, u x = 0 → ∃ t, B.f t = x) :
    Nonempty (B.homology ≅ ModuleCat.of ℂ ℂ) := by
  let C := ShortComplex.mk _ _ hu
  have he : C.Exact := (ShortComplex.moduleCat_exact_iff _).mpr ex
  have : Epi C.g := (ModuleCat.epi_iff_surjective u).mpr surj
  exact ⟨B.asIsoHomologyι hg ≪≫ (B.isoOpcyclesOfIsColimit he.gIsCokernel).symm⟩

include d in
lemma topHomology (a : Resolves y E v) (ex : ExactChart H z y)
    (hy : ∀ i, H.ev U (y i) z = 0) :
    Nonempty ((kos a z.property L).homology (n : ℤ) ≅ ModuleCat.of ℂ ℂ) := by
  let C := kos a z.property L
  have g : C.d n ((n : ℤ)+1) = 0 := (kosD a z.property L n).trans (topClosed z.property y L)
  have e (x : St z.val L.F n n) (hx : value d z.val n x = 0) :
      ∃ t, prev a z.property L n t = x :=
    boundaryCriterion d a ex x (by rw [topClosed]; rfl) (by intro eq; exact hx)
  obtain ⟨i⟩ := quotientIso (C.sc' ((n : ℤ)-1) n ((n : ℤ)+1)) g
    (value d z.val n) (valueOnto d ex) (valuePrev d a hy) e
  exact ⟨C.homologyIsoSc' ((n : ℤ)-1) n ((n : ℤ)+1) (by simp) (by simp) ≪≫ i⟩

include d in
lemma otherHomology (a : Resolves y E v) (ex : ExactChart H z y)
    (i : ℤ) (hi : i ≠ n) : IsZero ((kos a z.property L).homology i) := by
  apply HomologicalComplex.ExactAt.isZero_homology
  cases i with
  | negSucc i =>
    exact HomologicalComplex.ExactAt.of_isZero (kosNeg a z.property L _ (by omega))
  | ofNat q =>
    let C := kos a z.property L
    change C.ExactAt q
    rw [C.exactAt_iff' ((q : ℤ)-1) q ((q : ℤ)+1) (by simp) (by simp),
      ShortComplex.moduleCat_exact_iff]
    intro x hx
    change C.d q ((q : ℤ)+1) x = 0 at hx
    have e : C.d q ((q : ℤ)+1) = hor L z.property y q := kosD a z.property L q
    rw [e] at hx
    exact boundaryCriterion d a ex x hx (fun eq => (hi (congrArg Nat.cast eq)).elim)

/-- Unshifted solution stalk, including the zero-dimensional case. -/
theorem solution : Statement := by
  intro T H n e a p E v hb L hl R K hk
  let y := centered H (coordinate a) p
  have r : Resolves y E v := coordinateResolution a p E v hb
  have ex : ExactChart H p y := coordinateCalculation a p
  have hy (i) : H.ev (domain e) (y i) p = 0 := by
    simp [y,centered,H.unit]
  have ann : Ann y E v := by
    intro V k i
    by_cases hp : p.val ∈ V
    · exact hb.2.1 V hp _ ((H.natural k _ ⟨p.val,hp⟩).trans (hy i))
    · have := hb.1 V hp
      exact Subsingleton.elim _ _
  obtain ⟨d⟩ := trivialize hl
  constructor
  · intro i hi
    obtain ⟨u⟩ := comparison r ann p.property hk i
    exact (otherHomology d r ex i hi).of_iso u
  · obtain ⟨u⟩ := comparison r ann p.property hk n
    obtain ⟨w⟩ := topHomology d r ex hy
    exact ⟨u ≪≫ w⟩

end GeoVolumeTwo.DopPointSolStalk
