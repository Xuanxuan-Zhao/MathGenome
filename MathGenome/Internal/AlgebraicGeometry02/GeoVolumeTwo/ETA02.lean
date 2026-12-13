import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ETA02
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaGalSheaf
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaContinuous
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaDerived

open CategoryTheory CategoryTheory.Limits GeoVolumeTwo.EtaGalSheaf GeoVolumeTwo.EtaFiniteField
open GaloisFormalization GaloisFormalization.GH.Model
universe u
noncomputable section
namespace GeoVolumeTwo.ETA02
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (K : Type u) [Field K]
local instance law : Fact (Law K) := ⟨actionLawAb K⟩

open EtaContinuous
def asAction (B : Coeff.{u,u} (G K)) : Action AddCommGrpCat.{u} (G K) where
  V := AddCommGrpCat.of B.obj
  ρ := {
    toFun := fun g => .of (AddCommGrpCat.ofHom ({
      toFun := fun x : B.obj => g • x,
      map_zero' := smul_zero g, map_add' := smul_add g } : B.obj →+ B.obj))
    map_one' := CategoryTheory.End.ext (AddCommGrpCat.ext fun x => one_smul (G K) x)
    map_mul' := fun g h => CategoryTheory.End.ext (AddCommGrpCat.ext fun x => mul_smul g h x) }

lemma faithful {F H : C K} {a b : F ⟶ H} (hab : (T K).map a = (T K).map b) : a = b :=
  (fullFaithAb K F H ((T K).map b) (shift_nat K b)).unique hab rfl

/-- Transport an embedding of the fibre to sheaves, split it there, and take the fibre again. -/
lemma acyclic (F : C K) [Injective F] (n : ℕ) :
    Subsingleton (contH K (n+1) F) := by
  let J : Coeff.{u,u} (G K) := {obj := M K F}
  apply injectiveAcyclic J
  intro B i hi he
  obtain ⟨H,e,heq⟩ := essentialAb K (asAction K B)
    (fun m => continuousSMul_iff_stabilizer_isOpen.mp
      (inferInstance : ContinuousSMul (G K) B.obj) m)
  let j : (T K).obj F ⟶ (T K).obj H := AddCommGrpCat.ofHom i ≫ e.inv
  have hj (g : G K) : shift K F g ≫ j = j ≫ shift K H g := by
    apply (cancel_mono e.hom).mp
    simp only [j, Category.assoc, heq, Iso.inv_hom_id, Iso.inv_hom_id_assoc, Category.comp_id]
    exact AddCommGrpCat.ext (he g)
  obtain ⟨a,ha,_⟩ := fullFaithAb K F H j hj
  have : Mono (AddCommGrpCat.ofHom i) := (AddCommGrpCat.mono_iff_injective _).mpr hi
  have : Mono j := by unfold j; infer_instance
  have : Mono a := ⟨by
    intro X b c bc
    apply faithful K
    apply (cancel_mono j).mp
    rw [← ha, ← Functor.map_comp, ← Functor.map_comp, bc]⟩
  let r := Injective.factorThru (𝟙 F) a
  refine ⟨(e.inv ≫ (T K).map r).hom, ?_, ?_⟩
  · intro g y
    have w : ((asAction K B).ρ g).asHom ≫ e.inv = e.inv ≫ shift K H g := by
      rw [← cancel_mono e.hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
        Category.assoc, heq, Iso.inv_hom_id_assoc]
    exact ConcreteCategory.congr_hom (show ((asAction K B).ρ g).asHom ≫ e.inv ≫ (T K).map r =
      (e.inv ≫ (T K).map r) ≫ shift K F g by
        rw [← Category.assoc, w, Category.assoc, shift_nat, Category.assoc]) y
  · intro x
    exact ConcreteCategory.congr_hom (show j ≫ (T K).map r = 𝟙 _ by
      rw [← ha, ← Functor.map_comp, show a ≫ r = 𝟙 F from Injective.comp_factorThru _ _,
        CategoryTheory.Functor.map_id]) x

def seq {S : ShortComplex (C K)} (s : S.ShortExact) :
    ShortExactCoefficients (G K) (M K S.X₁) (M K S.X₂) (M K S.X₃) where
  i := fmap K S.f
  p := fmap K S.g
  i_equivariant := equivariant K S.f
  p_equivariant := equivariant K S.g
  i_injective := have := s.mono_f; (AddCommGrpCat.mono_iff_injective _).mp ((T K).map_mono S.f)
  p_surjective := have := s.epi_g; (AddCommGrpCat.epi_iff_surjective _).mp ((T K).map_epi S.g)
  exact := fun x => ⟨(ShortComplex.ab_exact_iff _).mp ((exactnessAb K S).mp s.exact) x, by
    rintro ⟨y,rfl⟩
    exact ConcreteCategory.congr_hom (S.map (T K)).zero y⟩

variable {K}
section
variable {S U : ShortComplex (C K)} (s : S.ShortExact) (t : U.ShortExact)
abbrev δ := (GH.continuousCohomology_longExact (seq K s)).choose
lemma les : (seq K s).IsLongExact (δ s) :=
  (GH.continuousCohomology_longExact (seq K s)).choose_spec

lemma comm_apply {A B D E : C K} {a : A ⟶ B} {b : D ⟶ E} {f : A ⟶ D} {g : B ⟶ E}
    (w : a ≫ g = f ≫ b) (x : M K A) :
    fmap K g (fmap K a x) = fmap K b (fmap K f x) :=
  ConcreteCategory.congr_hom (show (T K).map a ≫ (T K).map g = (T K).map f ≫ (T K).map b by
    rw [← CategoryTheory.Functor.map_comp, w, CategoryTheory.Functor.map_comp]) x

/-- Map a lifted cochain and use uniqueness of the cocycle over its differential. -/
lemma δ_nat (f : S ⟶ U) (n : ℕ) (x : contH K n S.X₃) :
    δ t n (contMap K n f.τ₃ x) = contMap K (n+1) f.τ₁ (δ s n x) := by
  obtain ⟨c,rfl⟩ := GH.continuousClass_surjective n x
  obtain ⟨b,hb⟩ := (les s).cochain_lift n c.val
  obtain ⟨a,ha,ea,_⟩ := (les s).connecting_formula n c b hb
  let c' := continuousCocycleMap (MonoidHom.id (G K)) continuous_id (fmap K f.τ₃)
    (equivariant K f.τ₃) n c
  let b' := continuousCochainMap (MonoidHom.id (G K)) continuous_id (fmap K f.τ₂) n b
  have hb' : (seq K t).cochainP n b' = c'.val := by
    change _ = continuousCochainMap (MonoidHom.id (G K)) continuous_id (fmap K f.τ₃) n c.val
    rw [← hb]
    exact Subtype.ext (funext fun y => comm_apply f.comm₂₃ (b.val y))
  obtain ⟨a',_,ea',hu⟩ := (les t).connecting_formula n c' b' hb'
  rw [ea]
  unfold contMap
  rw [continuousCohomologyMap_class]
  refine ea'.trans (congrArg (⇑(continuousClass (G K) (M K U.X₁) (n+1))) (Subtype.ext (hu _ ?_).symm))
  unfold b'
  rw [← continuousCochainMap_d (MonoidHom.id (G K)) continuous_id (fmap K f.τ₂) (equivariant K f.τ₂), ← ha]
  exact Subtype.ext (funext fun y => comm_apply f.comm₁₂ (a.val.val y))

lemma surδ [Injective S.X₂] (n : ℕ) : Function.Surjective (δ s n) :=
  fun x => ((les s).exact_left n x).mp ((acyclic K S.X₂ n).elim _ _)

lemma injδ [Injective S.X₂] (n : ℕ) : Function.Injective (δ s (n+1)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨y,rfl⟩ := ((les s).exact_right (n+1) x).mp hx
  rw [(acyclic K S.X₂ n).elim y 0, map_zero]
end

def fixed (F : C K) : (ΓK K).obj F →+ fixedCoefficients (G K) (M K F) ⊤ where
  toFun x := ⟨germ K F _ (topPt K) x, (mem_fixedCoefficients _ _ _ _).mpr fun g _ => by
    have h := ConcreteCategory.congr_hom (germ_shift K F _ (topPt K) g) x
    rw [show move K g (topPt K) = topPt K by
      apply Over.OverMorphism.ext
      have w : (move K g (topPt K)).left ≫ 𝟙 (base K) = geo K := Over.w _
      erw [Category.comp_id] at w
      exact w
      ] at h
    exact h⟩
  map_zero' := Subtype.ext (map_zero (germ K F _ (topPt K)).hom)
  map_add' x y := Subtype.ext (map_add (germ K F _ (topPt K)).hom x y)

def zeroIso (F : C K) : (ΓK K).obj F ≃+ contH K 0 F := by
  have h (x : fixedCoefficients (G K) (M K F) ⊤) : ∃! a, fixed F a = x := by
    obtain ⟨a,ha,hu⟩ := (globalsAb K F x.val).mp (fun g =>
      (mem_fixedCoefficients _ _ _ _).mp x.property g trivial)
    exact ⟨a,Subtype.ext ha,fun b hb => hu b (congrArg Subtype.val hb)⟩
  exact (AddEquiv.ofBijective (fixed F) ⟨fun a b w => (h _).unique w rfl, fun x => (h x).exists⟩).trans
    (GH.continuousHZeroEquiv (G K) (M K F)).symm.toAddEquiv

lemma zero_nat {F H : C K} (f : F ⟶ H) (x : (ΓK K).obj F) :
    zeroIso H ((ΓK K).map f x) = contMap K 0 f (zeroIso F x) := by
  have w (y : contH K 0 F) :
      (GH.continuousHZeroEquiv (G K) (M K H) (contMap K 0 f y)).val =
      fmap K f (GH.continuousHZeroEquiv (G K) (M K F) y).val := by
    obtain ⟨c,rfl⟩ := GH.continuousClass_surjective 0 y
    rfl
  apply (GH.continuousHZeroEquiv (G K) (M K H)).injective
  apply Subtype.ext
  rw [w]
  change (GH.continuousHZeroEquiv (G K) (M K H) ((GH.continuousHZeroEquiv (G K) (M K H)).symm
    (fixed H ((ΓK K).map f x)))).val = fmap K f
      (GH.continuousHZeroEquiv (G K) (M K F) ((GH.continuousHZeroEquiv (G K) (M K F)).symm (fixed F x))).val
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  exact ConcreteCategory.congr_hom (germ_nat K f _ (topPt K)).symm x

section Rows
open HomologicalComplex
variable {A : Type*} [Category* A] [Abelian A] {F H : A}
  (I : InjectiveResolution F) (L : InjectiveResolution H)

/-- Cycles of the resolution, using the resolved object itself in degree zero. -/
def Z : ℕ → A
  | 0 => F
  | n+1 => I.cocomplex.cycles (n+1)
def inc : ∀ n, Z I n ⟶ I.cocomplex.X n
  | 0 => I.ι.f 0
  | n+1 => I.cocomplex.iCycles (n+1)
instance (n : ℕ) : Mono (inc I n) := by
  cases n with
  | zero => exact inferInstanceAs (Mono (I.ι.f 0))
  | succ n => exact inferInstanceAs (Mono (I.cocomplex.iCycles (n+1)))

lemma inc_d (n : ℕ) : inc I n ≫ I.cocomplex.d n (n+1) = 0 := by
  cases n with
  | zero => exact I.ι_f_zero_comp_complex_d
  | succ n => exact I.cocomplex.iCycles_d _ _

def row (n : ℕ) : ShortComplex A :=
  ShortComplex.mk (inc I n) (I.cocomplex.toCycles n (n+1)) (by
    rw [← cancel_mono (I.cocomplex.iCycles (n+1)), Category.assoc, toCycles_i,
      inc_d, zero_comp])

lemma rowExact (n : ℕ) : (row I n).ShortExact := by
  let D := I.cocomplex
  let S := ShortComplex.mk (inc I n) (D.d n (n+1)) (inc_d I n)
  have h : S.Exact := by
    cases n with
    | zero => exact I.exact₀
    | succ n => exact ShortComplex.exact_of_f_is_kernel _ (I.cocomplex.cyclesIsKernel (n+1) (n+2) (by simp))
  let a : row I n ⟶ S := {
    τ₁ := 𝟙 _
    τ₂ := 𝟙 _
    τ₃ := D.iCycles (n+1)
    comm₁₂ := by simp [S,row]
    comm₂₃ := by simp [S,row,D] }
  have : Epi a.τ₁ := by dsimp [a]; infer_instance
  have : IsIso a.τ₂ := by dsimp [a]; infer_instance
  have : Mono a.τ₃ := by dsimp [a]; infer_instance
  refine {exact := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono a).mpr h, mono_f := ?_, epi_g := ?_}
  · exact inferInstanceAs (Mono (inc I n))
  · have ep (i j : ℕ) (w : (ComplexShape.up ℕ).prev j = i) (hh : D.ExactAt j) :
        Epi (D.toCycles i j) := by
      subst i
      exact ShortComplex.Exact.epi_toCycles hh
    apply ep n (n+1) (by simp)
    rw [D.exactAt_iff' n (n+1) (n+2) (by simp) (by simp)]
    exact I.exact_succ n

variable (f : F ⟶ H) (φ : I.cocomplex ⟶ L.cocomplex)
def zmap : ∀ n, Z I n ⟶ Z L n
  | 0 => f
  | n+1 => cyclesMap φ (n+1)

lemma proj_nat (n : ℕ) :
    φ.f n ≫ L.cocomplex.toCycles n (n+1) =
      I.cocomplex.toCycles n (n+1) ≫ cyclesMap φ (n+1) := by
  rw [← cancel_mono (L.cocomplex.iCycles (n+1)), Category.assoc, toCycles_i, Category.assoc,
    cyclesMap_i, ← Category.assoc, toCycles_i, φ.comm]

def rowMap (w : I.ι.f 0 ≫ φ.f 0 = f ≫ L.ι.f 0) (n : ℕ) : row I n ⟶ row L n where
  τ₁ := zmap I L f φ n
  τ₂ := φ.f n
  τ₃ := cyclesMap φ (n+1)
  comm₁₂ := by
    cases n with
    | zero => exact w.symm
    | succ n => exact cyclesMap_i φ _
  comm₂₃ := proj_nat I L φ n
end Rows

section Mapped
open HomologicalComplex
variable {A : Type*} [Category* A] [Abelian A] (P : A ⥤ AddCommGrpCat.{u})
    [P.Additive] [PreservesFiniteLimits P] (D E : CochainComplex A ℕ)
abbrev mapped := (P.mapHomologicalComplex (ComplexShape.up ℕ)).obj D

/-- Left exactness identifies sections of cycles with cycles of sections. -/
def cycleIso (n : ℕ) : P.obj (D.cycles n) ≅ (mapped P D).cycles n :=
  IsLimit.conePointUniqueUpToIso
    (isLimitForkMapOfIsLimit' P (D.iCycles_d n (n+1)) (D.cyclesIsKernel n (n+1) (by simp)))
    ((mapped P D).cyclesIsKernel n (n+1) (by simp))

lemma cycleIso_i (n : ℕ) :
    (cycleIso P D n).hom ≫ (mapped P D).iCycles n = P.map (D.iCycles n) := by
  unfold cycleIso
  simp [IsLimit.conePointUniqueUpToIso]
  exact ((mapped P D).cyclesIsKernel n (n+1) (by simp)).fac
    (KernelFork.ofι (P.map (D.iCycles n)) (by
      change P.map (D.iCycles n) ≫ P.map (D.d n (n+1)) = 0
      rw [← CategoryTheory.Functor.map_comp, iCycles_d, CategoryTheory.Functor.map_zero])) WalkingParallelPair.zero

def cls (n : ℕ) : P.obj (D.cycles (n+1)) ⟶ (mapped P D).homology (n+1) :=
  (cycleIso P D (n+1)).hom ≫ (mapped P D).homologyπ _
instance (n : ℕ) : Epi (cls P D n) := by unfold cls; infer_instance

lemma cls_nat (φ : D ⟶ E) (n : ℕ) :
    cls P D n ≫ homologyMap ((P.mapHomologicalComplex _).map φ) (n+1) =
      P.map (cyclesMap φ (n+1)) ≫ cls P E n := by
  unfold cls
  rw [Category.assoc, homologyπ_naturality, ← Category.assoc, ← Category.assoc]
  congr 1
  rw [← cancel_mono ((mapped P E).iCycles (n+1)), Category.assoc, cyclesMap_i,
    ← Category.assoc, cycleIso_i, Category.assoc, cycleIso_i,
    ← CategoryTheory.Functor.map_comp, cyclesMap_i, CategoryTheory.Functor.map_comp]
  rfl

lemma cls_exact (n : ℕ) :
    Function.Exact (P.map (D.toCycles n (n+1))).hom (cls P D n).hom := by
  let B := mapped P D
  let e := cycleIso P D (n+1)
  have w : P.map (D.toCycles n (n+1)) ≫ e.hom = B.toCycles n (n+1) := by
    rw [← cancel_mono (B.iCycles (n+1)), Category.assoc, cycleIso_i,
      ← CategoryTheory.Functor.map_comp, toCycles_i, toCycles_i]
    rfl
  have ex := ShortComplex.exact_of_g_is_cokernel
    (ShortComplex.mk _ _ (B.toCycles_comp_homologyπ n (n+1))) (B.homologyIsCokernel n (n+1) (by simp))
  intro x
  constructor
  · intro hx
    obtain ⟨a,ha⟩ := (ShortComplex.ab_exact_iff _).mp ex (e.hom x) hx
    exact ⟨a, (AddCommGrpCat.mono_iff_injective e.hom).mp inferInstance
      ((ConcreteCategory.congr_hom w a).trans ha)⟩
  · rintro ⟨a,rfl⟩
    exact ConcreteCategory.congr_hom (show P.map (D.toCycles n (n+1)) ≫ cls P D n = 0 by
      unfold cls
      rw [← Category.assoc, w, toCycles_comp_homologyπ]) a
end Mapped

lemma commonQuotient {A B D : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup D]
    (p : A →+ B) (q : A →+ D) (hp : Function.Surjective p) (hq : Function.Surjective q)
    (h : ∀ a, p a = 0 ↔ q a = 0) : ∃ e : B ≃+ D, ∀ a, e (p a) = q a := by
  have he (x y : A) : p x = p y ↔ q x = q y := by
    simpa only [map_sub, sub_eq_zero] using h (x-y)
  let f := fun b => q (hp b).choose
  have hf (a) : f (p a) = q a := (he _ _).mp (hp _).choose_spec
  have hb : Function.Bijective f := by
    constructor
    · intro b c
      obtain ⟨x,rfl⟩ := hp b
      obtain ⟨y,rfl⟩ := hp c
      rw [hf,hf]
      exact (he _ _).mpr
    · intro d
      obtain ⟨a,rfl⟩ := hq d
      exact ⟨_, hf a⟩
  refine ⟨{ Equiv.ofBijective f hb with map_add' := ?_ }, hf⟩
  intro b c
  obtain ⟨x,rfl⟩ := hp b
  obtain ⟨y,rfl⟩ := hp c
  change f _ = f _ + f _
  rw [← map_add,hf,hf,hf,map_add]

abbrev res (F : C K) := injectiveResolution F
abbrev lift {F H : C K} (f : F ⟶ H) := InjectiveResolution.desc f (res H) (res F)
abbrev z {F H : C K} (f : F ⟶ H) (n : ℕ) := zmap (res F) (res H) f (lift f) n
abbrev step (F : C K) (n : ℕ) := rowExact (res F) n
instance rowInj (F : C K) (n : ℕ) : Injective (row (res F) n).X₂ :=
  inferInstanceAs (Injective ((res F).cocomplex.X n))

lemma naturalStep {F H : C K} (f : F ⟶ H) (n q : ℕ) (x : contH K q (Z (res F) (n+1))) :
    δ (step H n) q (contMap K q (z f (n+1)) x) =
      contMap K (q+1) (z f n) (δ (step F n) q x) :=
  δ_nat (step F n) (step H n) (rowMap _ _ f (lift f)
    (InjectiveResolution.desc_commutes_zero f _ _) n) q x

variable (K)
/-- Iterate the connecting isomorphisms in strictly positive degrees. -/
lemma shifting (n q : ℕ) :
    ∃ e : ∀ F : C K, contH K (q+1) (Z (res F) n) ≃+ contH K (q+n+1) F,
      ∀ {F H : C K} (f : F ⟶ H) x,
        e H (contMap K (q+1) (z f n) x) = contMap K (q+n+1) f (e F x) := by
  induction n generalizing q with
  | zero => exact ⟨fun F => AddEquiv.refl _, fun _ _ => rfl⟩
  | succ n ih =>
    have ih' := ih (q+1)
    rw [show q+1+n = q+n.succ by omega] at ih'
    obtain ⟨e,w⟩ := ih'
    refine ⟨fun F => (LinearEquiv.ofBijective (δ (step F n) (q+1))
      ⟨injδ (step F n) q, surδ (step F n) (q+1)⟩).toAddEquiv.trans (e F), ?_⟩
    intro F H f x
    exact (congrArg (e H) (naturalStep f n (q+1) x)).trans (w f _)

variable {K}
abbrev cl (F : C K) (n : ℕ) := cls (ΓK K) (res F).cocomplex n
abbrev target (F : C K) (n : ℕ) := (mapped (ΓK K) (res F).cocomplex).homology (n+1)

/-- Both class maps are surjective with kernel the image of sections in degree n. -/
lemma firstStep (F : C K) (n : ℕ) :
    ∃ e : target F n ≃+ contH K 1 (Z (res F) n),
      ∀ x, e (cl F n x) = δ (step F n) 0 (zeroIso (Z (res F) (n+1)) x) := by
  let S := row (res F) n
  let q := (δ (step F n) 0).toAddMonoidHom.comp (zeroIso S.X₃).toAddMonoidHom
  apply commonQuotient (cl F n).hom q
    ((AddCommGrpCat.epi_iff_surjective _).mp inferInstance)
    ((surδ (step F n) 0).comp (zeroIso S.X₃).surjective)
  intro x
  change (cl F n).hom x = 0 ↔ δ (step F n) 0 (zeroIso S.X₃ x) = 0
  rw [(les (step F n)).exact_right 0]
  refine (cls_exact (ΓK K) (res F).cocomplex n x).trans ?_
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨zeroIso S.X₂ a, (zero_nat S.g a).symm⟩
  · rintro ⟨b,hb⟩
    obtain ⟨a,rfl⟩ := (zeroIso S.X₂).surjective b
    exact ⟨a, (zeroIso S.X₃).injective ((zero_nat S.g a).trans hb)⟩

abbrev firstIso (F : C K) (n : ℕ) := (firstStep F n).choose
abbrev targetMap {F H : C K} (f : F ⟶ H) (n : ℕ) : target F n ⟶ target H n :=
  HomologicalComplex.homologyMap (((ΓK K).mapHomologicalComplex _).map (lift f)) (n+1)

lemma first_nat {F H : C K} (f : F ⟶ H) (n : ℕ) (x : target F n) :
    firstIso H n (targetMap f n x) = contMap K 1 (z f n) (firstIso F n x) := by
  obtain ⟨a,rfl⟩ := (AddCommGrpCat.epi_iff_surjective (cl F n)).mp inferInstance x
  have w : targetMap f n (cl F n a) = cl H n ((ΓK K).map (z f (n+1)) a) :=
    ConcreteCategory.congr_hom (cls_nat (ΓK K) _ _ (lift f) n) a
  unfold firstIso
  rw [w, (firstStep H n).choose_spec, (firstStep F n).choose_spec, zero_nat]
  exact naturalStep f n 0 _

abbrev resolve (F : C K) (n : ℕ) :
    ((ΓK K).rightDerived (n+1)).obj F ≃+ target F n :=
  ((res F).isoRightDerivedObj (ΓK K) (n+1)).addCommGroupIsoToAddEquiv

lemma resolve_nat {F H : C K} (f : F ⟶ H) (n : ℕ) (x : ((ΓK K).rightDerived (n+1)).obj F) :
    resolve H n (((ΓK K).rightDerived (n+1)).map f x) = targetMap f n (resolve F n x) :=
  ConcreteCategory.congr_hom (InjectiveResolution.isoRightDerivedObj_hom_naturality
    f (res F) (res H) (lift f) (InjectiveResolution.desc_commutes_zero f _ _) (ΓK K) (n+1)) x

lemma compareAll (K : Type u) [Field K] : comparison K := by
  intro q
  cases q with
  | zero =>
    let i := (ΓK K).rightDerivedZeroIsoSelf
    refine ⟨fun F => (i.app F).addCommGroupIsoToAddEquiv.trans (zeroIso F), ?_⟩
    intro F H f x
    exact (congrArg (zeroIso H) (ConcreteCategory.congr_hom (i.hom.naturality f) x)).trans
      (zero_nat f (i.hom.app F x))
  | succ n =>
    have h := shifting K n 0
    rw [Nat.zero_add n] at h
    obtain ⟨e,w⟩ := h
    refine ⟨fun F => ((resolve F n).trans (firstIso F n)).trans (e F), ?_⟩
    intro F H f x
    simp only [AddEquiv.trans_apply, resolve_nat, first_nat]
    exact w f _

theorem field : Specs.GeoVolumeTwo.ETA02.field.{u} :=
  ⟨EtaFiniteField.finiteContinuous, EtaFiniteField.fullyFaithful,
    EtaFiniteField.essentiallySurjective, actionLawAb, fullFaithAb, essentialAb,
    exactnessAb, globalsAb, fun K _ => ⟨inferInstance, law K, compareAll K⟩⟩
end GeoVolumeTwo.ETA02
