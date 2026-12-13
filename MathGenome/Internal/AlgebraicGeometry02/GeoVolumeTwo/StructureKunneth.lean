import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.KunnethAW
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.KunnethAWQuasi
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.KunnethRectSections
import Mathlib.LinearAlgebra.DirectSum.TensorProduct
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CechEvaluationComposition
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.StructureKunneth
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ZCoh
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ProperConstants

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open SchemeFoundations.LineBundleSpecs (unit)
universe u
noncomputable section
namespace GeoVolumeTwo.StructureKunneth
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {k : Type u} [Field k] {D : Operations k}
variable {X Y : SchemeOverRing k}

theorem natural (F : Functorial D) : Natural D := by
  intro X Y Z W hx hy hz hw f g h hl hr i j a b
  have L := F.2.1 (.prod hx hy) (.prod hz hw) hz h (left Z W) i
  have R := F.2.1 (.prod hx hy) (.prod hz hw) hw h (right Z W) j
  rw [hl, F.2.1 (.prod hx hy) hx hz] at L
  rw [hr, F.2.1 (.prod hx hy) hy hw] at R
  unfold cross
  rw [F.2.2 (.prod hx hy) (.prod hz hw)]
  exact congrArg₂ (fun x y => D.cup _ i j x y)
    (DFunLike.congr_fun L.symm a) (DFunLike.congr_fun R.symm b)

def tensorRight (M : Gr k) {N P : Gr k} (e : ∀ j, N j ≃ₗ[k] P j) (n : ℕ) :
    tensor M N n ≃ₗ[k] tensor M P n :=
  DirectSum.congrLinearEquiv (N := fun s : Split n => block M N s)
    (P := fun s : Split n => block M P s)
    (fun s => TensorProduct.congr (LinearEquiv.refl k (M s.val.1)) (e s.val.2))

lemma tensorRight_pure (M : Gr k) {N P : Gr k} (e : ∀ j, N j ≃ₗ[k] P j)
    (i j : ℕ) (a : M i) (b : N j) :
    tensorRight M e (i+j) (pureTensor M N i j a b) = pureTensor M P i j a (e j b) := by
  unfold tensorRight pureTensor
  erw [DirectSum.coe_congrLinearEquiv, DirectSum.lmap_lof]
  rfl

lemma product_good (L : List (SchemeOverRing k)) (h : ∀ X ∈ L, Good X) : Good (product L) := by
  induction L with
  | nil => exact .base
  | cons X L ih =>
    exact .prod (h X (by simp)) (ih (fun Z hZ => h Z (List.mem_cons_of_mem _ hZ)))

def iterate (B : Binary D) : ∀ (L : List (SchemeOverRing k)), (∀ X ∈ L, Good X) →
    ∀ n, powers L n ≃ₗ[k] H (product L) n
  | [], _, n => LinearEquiv.refl _ _
  | X :: L, h, n =>
    let t := fun Z (hZ : Z ∈ L) => h Z (List.mem_cons_of_mem X hZ)
    (tensorRight (H X) (iterate B L t) n).trans
      ((B X (product L) (h X (by simp)) (product_good L t)).choose n)

lemma iterated (B : Binary D) (zero : Nonempty (k ≃ₗ[k] H (point k) 0))
    (pos : ∀ i, Subsingleton (H (point k) (i+1))) : Iterated D := by
  refine ⟨⟨zero, pos⟩, iterate B, ?_, ?_⟩
  · intro h n a
    rw [iterate]
    rfl
  · intro X L h i j a b
    erw [iterate, LinearEquiv.trans_apply, tensorRight_pure]
    exact (B X _ (h X (by simp)) (product_good L (fun Z hZ => h Z (List.mem_cons_of_mem X hZ)))).choose_spec i j a _

open LinearAlgebraicGroups.Specs.OrderedCechComparison (groundRingHom sectionsFunctor cohomologyZero)
open Specs.SchemeFoundations.AffineCoverCohomology (sectionCohomologyIso)

lemma zeroEquiv (X : SchemeOverRing k) [IsIso X.hom.appTop] :
    Nonempty (k ≃ₗ[k] H X 0) := by
  let f : k →ₗ[k] (sectionsFunctor X).obj (unit X.left) :=
    { toFun := groundRingHom X
      map_add' := map_add (groundRingHom X)
      map_smul' := fun a b => map_mul (groundRingHom X) a b }
  have hf : Function.Bijective f := by
    exact (ConcreteCategory.isIso_iff_bijective
      ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ X.hom.appTop)).mp inferInstance
  let e := ((cohomologyZero X).symm ≪≫ sectionCohomologyIso X.hom 0).app (unit X.left)
  exact ⟨(LinearEquiv.ofBijective f hf).trans e.toLinearEquiv⟩

lemma unitQC (S : Scheme.{u}) : (unit S).IsQuasicoherent := by
  apply (SchemeFoundations.QuasiCoherentAffineTest.module_affine_test S _).2.mpr
  intro U hU
  let e := tildeSelf (R := Γ(S, U)) ≪≫ (Scheme.Modules.restrictUnitIso hU.fromSpec).symm
  exact isIso_fromTildeΓ_iff.mpr ⟨_, ⟨e⟩⟩

lemma pointPos (k : Type u) [Field k] (n : ℕ) : Subsingleton (H (point k) (n+1)) := by
  let S := Spec (CommRingCat.of k)
  let := unitQC S
  have h := ModuleCat.isZero_iff_subsingleton.mp (ZCoh.acyclicity.1 S (unit S) _ (Nat.succ_pos n))
  exact h

lemma pointZero (k : Type u) [Field k] : Nonempty (k ≃ₗ[k] H (point k) 0) := by
  refine @zeroEquiv k _ (point k) ?_
  change IsIso (Scheme.Hom.appTop (𝟙 (Spec (CommRingCat.of k))))
  simp
  infer_instance


lemma tensorOne_induction (M N : Gr k) (P : tensor M N 1 → Prop)
    (zero : P 0) (add : ∀ a b, P a → P b → P (a+b))
    (L : ∀ a b, P (pureTensor M N 1 0 a b)) (R : ∀ a b, P (pureTensor M N 0 1 a b))
    (z : tensor M N 1) : P z := by
  refine DirectSum.induction_on (β := fun s : Split 1 => block M N s) (motive := P) z zero ?_ add
  rintro ⟨⟨i,j⟩, h⟩ t
  change i+j = 1 at h
  change P (DirectSum.lof k _ (block M N) (⟨(i,j), h⟩ : Split 1) t)
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add]; exact add _ _ hx hy
  | tmul a b =>
    rcases (show i = 1 ∧ j = 0 ∨ i = 0 ∧ j = 1 by omega) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact L a b
    · exact R a b

def assemble (D : Operations k) (X Y : SchemeOverRing k) :
    (H X 1 × H Y 1) →ₗ[k] H (pair X Y) 1 :=
  (D.pull (left X Y) 1).coprod (D.pull (right X Y) 1)

def terminal (X : SchemeOverRing k) : X ⟶ point k :=
  Over.homMk X.hom (Category.comp_id _)

lemma pull_section {Z : SchemeOverRing k} (F : Functorial D) (hx : Good X) (hz : Good Z)
    (s : X ⟶ Z) (p : Z ⟶ X) (h : s ≫ p = 𝟙 X) (a : H X 1) :
    D.pull s 1 (D.pull p 1 a) = a := by
  change ((D.pull s 1).comp (D.pull p 1)) a = a
  rw [← F.2.1 hx hz hx, h, F.1 X hx]
  rfl

lemma pull_constant {Z : SchemeOverRing k} (F : Functorial D)
    (hx : Good X) (hy : Good Y) (hz : Good Z)
    (s : X ⟶ Z) (p : Z ⟶ Y) (y : point k ⟶ Y) (h : s ≫ p = terminal X ≫ y)
    (b : H Y 1) : D.pull s 1 (D.pull p 1 b) = 0 := by
  have := pointPos k 0
  change ((D.pull s 1).comp (D.pull p 1)) b = 0
  rw [← F.2.1 hx hz hy, h, F.2.1 hx .base hy, LinearMap.comp_apply,
    Subsingleton.elim (D.pull y 1 b) 0, map_zero]

private lemma cup_congr {i j p q : ℕ} {a : H X i} {a' : H X p} {b : H X j} {b' : H X q}
    (D : Operations k) (h : i = p) (l : j = q) (u : HEq a a') (v : HEq b b') :
    HEq (D.cup X i j a b) (D.cup X p q a' b') := by
  subst p q
  rw [eq_of_heq u, eq_of_heq v]

private lemma smul_congr {i j : ℕ} {a : H X i} {b : H X j}
    (r : k) (h : i = j) (e : HEq a b) : HEq (r • a) (r • b) := by
  subst j
  rw [eq_of_heq e]

lemma interchange (R : RingLaws D) (hx : Good X)
    {i j p q : ℕ} (a : H X i) (b : H X j) (c : H X p) (d : H X q) :
    HEq (D.cup X (i+j) (p+q) (D.cup X i j a b) (D.cup X p q c d))
      (((-1 : k)^(j*p)) • D.cup X (i+p) (j+q) (D.cup X i p a c) (D.cup X j q b d)) := by
  obtain ⟨A,C,_⟩ := R X hx
  let r : k := (-1)^(j*p)
  have mid : HEq (D.cup X j (p+q) b (D.cup X p q c d))
      (r • D.cup X p (j+q) c (D.cup X j q b d)) := by
    refine (A j p q b c d).symm.trans ?_
    refine (cup_congr D (Nat.add_comm j p) rfl (C j p b c) (HEq.refl d)).trans ?_
    rw [map_smul, LinearMap.smul_apply]
    exact smul_congr r (Nat.add_assoc p j q) (A p j q c b d)
  refine (A i j (p+q) a b _).trans ?_
  refine (cup_congr D rfl (by omega) (HEq.refl a) mid).trans ?_
  rw [map_smul]
  exact smul_congr r (Nat.add_assoc i p (j+q)).symm (A i p _ a c _).symm

theorem signed (F : Functorial D) (R : RingLaws D) : Signed D := by
  intro X Y hx hy i j p q a b c d
  unfold cross
  rw [F.2.2 (.prod hx hy) hx, F.2.2 (.prod hx hy) hy]
  exact interchange R (.prod hx hy) _ _ _ _

section Cup
open SchemeFoundations.LineBundleSpecs (internalHom HomOn)
open Specs.SchemeFoundations.OrderedCechRoofComparison
open Specs.SchemeFoundations.CechEvaluationComposition (EvaluationPairing evaluateOnTuple Front Back)
open Specs.SchemeFoundations.AffineCoverCohomology
open LinearAlgebraicGroups.Specs.OrderedCechComparison (tupleOpen tupleOpen_le)
open HomologicalComplex
attribute [local instance] HasDerivedCategory.standard
open scoped AlgebraicGeometry

lemma unitFree (S : Scheme.{u}) : IsFiniteLocallyFree (unit S) := by
  intro x
  refine ⟨⊤, by simp, 1, ⟨Scheme.Modules.restrictUnitIso _ ≪≫ ?_⟩⟩
  exact (coproductUniqueIso (fun _ : ULift.{u} (Fin 1) => unit (⊤ : S.Opens).toScheme)).symm

variable {S : Scheme.{u}} {J : Type u} [LinearOrder J] {U : J → S.Opens}
    {p : S ⟶ Spec (CommRingCat.of k)} {e : CoverComparison p U}
    (P : EvaluationPairing p U e (unit S) (unit S) (unitQC S))

def toEnd : unit S ⟶ internalHom (unit S) (unit S) :=
  ⟨{ app := fun V => ModuleCat.ofHom (X := (unit S).val.obj V) (Y := (internalHom (unit S) (unit S)).val.obj V)
        (((P.localSource.toLocal V.unop).trans (P.localHom.toLocal V.unop).symm).toLinearMap)
     naturality := by
       intro V W i
       apply ModuleCat.hom_ext
       apply LinearMap.ext
       intro x
       apply (P.localHom.toLocal W.unop).injective
       change (P.localHom.toLocal W.unop)
         ((P.localHom.toLocal W.unop).symm ((P.localSource.toLocal W.unop)
           ((unit S).presheaf.map i x))) =
         P.localHom.toLocal W.unop ((internalHom (unit S) (unit S)).presheaf.map i
           ((P.localHom.toLocal V.unop).symm ((P.localSource.toLocal V.unop) x)))
       erw [LinearEquiv.apply_symm_apply, P.localHom.naturality i.unop,
         P.localSource.naturality i.unop, LinearEquiv.apply_symm_apply] }⟩

lemma apply_toEnd (V : S.Opens) (x y : Γ(S,V)) :
    (P.localHom.toLocal V ((toEnd P).app V x)).val.apply (Over.mk (𝟙 V)) y = x * y := by
  have h : P.localHom.toLocal V ((toEnd P).app V x) = P.localSource.toLocal V x :=
    LinearEquiv.apply_symm_apply _ _
  rw [h]
  have u := (P.localSource.toLocal V x).map_smul (Over.mk (𝟙 V)) y (1 : Γ(S,V))
  change (P.localSource.toLocal V x).val.apply (Over.mk (𝟙 V)) ((y * 1) : Γ(S,V)) =
    (y * (show Γ(S,V) from (P.localSource.toLocal V x).val.apply (Over.mk (𝟙 V)) (1 : Γ(S,V))) : Γ(S,V)) at u
  erw [mul_one, P.localSource_eq, mul_comm] at u
  exact u


lemma tuple_eval (i j : ℕ)
    (v : (Cech p U (unit S)).X j) (w : (Cech p U (unit S)).X i)
    (t : Fin (i+j+1) ↪o J) :
    evaluateOnTuple p U P.localHom i j w (((orderedCechValue p U).map (toEnd P)).f j v) t =
      projFn (Over.mk p) U t (Front i j) v * projFn (Over.mk p) U t (Back i j) w := by
  let l := homOfLE (tupleOpen_le U t (Front i j))
  let r := homOfLE (tupleOpen_le U t (Back i j))
  let x : Γ(S, tupleOpen U ((Front i j).trans t)) := v ((Front i j).trans t)
  let y : Γ(S, tupleOpen U t) := S.presheaf.map r.op (w ((Back i j).trans t))
  change ((P.localHom.toLocal _ ((toEnd P).app _ x)).restrict l).val.apply
    (Over.mk (𝟙 _)) y = S.presheaf.map l.op x * y
  rw [← P.localHom.naturality]
  have hn := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    (PresheafOfModules.Hom.naturality (toEnd P).val l.op)) x
  change (toEnd P).app _ (S.presheaf.map l.op x) =
    (internalHom (unit S) (unit S)).presheaf.map l.op ((toEnd P).app _ x) at hn
  rw [← hn]
  exact apply_toEnd _ _ _ _

def CupAt (A : Cover X) (i j n : ℕ) (f : Fin (i+1) ↪o Fin (n+1))
    (g : Fin (j+1) ↪o Fin (n+1)) : Prop :=
  ∃ m : H X i →ₗ[k] H X j →ₗ[k] H X n,
    ∀ a b v w, Rep A a v → Rep A b w →
      ∃ z, Rep A (m a b) z ∧ ∀ t, entry A z t =
        projFn X A.U t f v * projFn X A.U t g w

lemma cupAt_iff (A : Cover X) (i j : ℕ) :
    CupAt A i j (j+i) (Front j i) (Back j i) ↔ ∃ m, CupFormula A i j m := by
  suffices ∀ n (h : n = i+j) (f : Fin (i+1) ↪o Fin (n+1))
      (g : Fin (j+1) ↪o Fin (n+1)), (∀ a, (f a).val = a.val) →
      (∀ b, (g b).val = i+b.val) → (CupAt A i j n f g ↔ ∃ m, CupFormula A i j m) from
    this _ (Nat.add_comm _ _) _ _ (fun _ => rfl) (fun _ => rfl)
  intro n h f g hf hg
  subst n
  have e₁ : f = front i j := by ext a; exact hf a
  have e₂ : g = back i j := by ext b; exact hg b
  subst f g
  rfl

set_option maxHeartbeats 1800000 in
lemma coverWithCup (X : SchemeOverRing k) [IsSeparated X.hom]
    {I : Type u} [LinearOrder I] [Fintype I] (V : I → X.left.Opens)
    (hc : (⨆ i, V i) = ⊤) (ha : ∀ i, IsAffineOpen (V i)) :
    ∃ (e : ∀ q, H X q ≅ (C X V).homology q)
      (he : ∀ I : InjectiveResolution (unit X.left), IsResolutionComparison X.hom V I e),
      let A : Cover X := ⟨I,inferInstance,inferInstance,V,hc,ZCoh.cech.1 X.hom V ha,e,he⟩
      ∀ i j, ∃ m, CupFormula A i j m := by
  obtain ⟨d,Q,_,_,hn,hr,_⟩ :=
    SchemeFoundations.CechEvaluationComposition.evaluationComposition X.hom V hc ha
  let O := unit X.left
  let T := Q O O (unitFree X.left) (unitQC X.left)
  let A : Cover X :=
    ⟨I, inferInstance, inferInstance, V, hc, ZCoh.cech.1 X.hom V ha,
      d O (unitQC X.left), hr O (unitQC X.left)⟩
  refine ⟨A.e, A.canonical, fun i j => (cupAt_iff A i j).mp ?_⟩
  let g := toEnd T
  let B := internalHom O O
  let G := (orderedCechValue X.hom V).map g
  let f := (baseCohomology X.hom ⊤ i).map g
  refine ⟨(T.cup j i).flip.comp f.hom, ?_⟩
  rintro a b v w ⟨x,rfl,hx⟩ ⟨y,rfl,hy⟩
  let x' := cyclesMap G i x
  obtain ⟨z,hz,hm⟩ := T.onCocycles j i y x'
  refine ⟨_, ⟨z,rfl,?_⟩, ?_⟩
  · change (Cech X.hom V O).homologyπ i x = (d O T.hE i).hom a at hx
    change (Cech X.hom V O).homologyπ j y = (d O T.hE j).hom b at hy
    have hg : (Cech X.hom V B).homologyπ i x' = (d B T.hD i).hom (f a) := by
      have hh : homologyMap G i ((Cech X.hom V O).homologyπ i x) =
          (Cech X.hom V B).homologyπ i x' :=
        DFunLike.congr_fun (congrArg (fun v => v.hom) (homologyπ_naturality G i)) x
      rw [← hh, hx]
      exact DFunLike.congr_fun (congrArg (fun v => v.hom) (hn T.hE T.hD g i).symm) a
    erw [hy, hg, Iso.hom_inv_id_apply, Iso.hom_inv_id_apply] at hm
    change (Cech X.hom V O).homologyπ (j+i) z = (d O T.hE (j+i)).hom (T.cup j i b (f a))
    erw [hm, Iso.inv_hom_id_apply]
  · intro t
    have hi : (Cech X.hom V B).iCycles i x' = G.f i ((Cech X.hom V O).iCycles i x) :=
      DFunLike.congr_fun (congrArg (fun v => v.hom) (cyclesMap_i G i)) x
    refine (hz t).trans ?_
    erw [hi]
    exact tuple_eval T j i _ _ _
end Cup

lemma proper (h : Good X) : IsProper X.hom := by
  induction h with
  | factor => assumption
  | base => change IsProper (𝟙 _); infer_instance
  | @prod X Y _ _ hX hY =>
    change IsProper (pullback.fst X.hom Y.hom ≫ X.hom)
    infer_instance

lemma existsCupCover (h : Good X) :
    ∃ A : Cover X, ∀ i j, ∃ m, CupFormula A i j m := by
  classical
  have := proper h
  have := QuasiCompact.compactSpace_of_compactSpace X.hom
  let W := X.left.affineCover.finiteSubcover
  let : LinearOrder W.I₀ := LinearOrder.lift' (Fintype.equivFin W.I₀)
    (Fintype.equivFin W.I₀).injective
  obtain ⟨e,he,hc⟩ := coverWithCup X (fun i => (W.f i).opensRange) W.iSup_opensRange
    (fun i => isAffineOpen_opensRange (W.f i))
  exact ⟨_,hc⟩

lemma rep_exists (A : Cover X) {i : ℕ} (x : H X i) : ∃ v, Rep A x v := by
  obtain ⟨z,hz⟩ := (ModuleCat.epi_iff_surjective ((C X A.U).homologyπ i)).mp
    inferInstance ((A.e i).hom x)
  exact ⟨_, z, rfl, hz⟩

lemma rep_unique (A : Cover X) {i : ℕ} {a b : H X i} {v w : (C X A.U).X i}
    (ha : Rep A a v) (hb : Rep A b w) (h : ∀ t, entry A v t = entry A w t) : a = b := by
  obtain ⟨x,rfl,hx⟩ := ha
  obtain ⟨y,rfl,hy⟩ := hb
  have eq : x = y := (ModuleCat.mono_iff_injective ((C X A.U).iCycles i)).mp
    inferInstance (funext h)
  subst y
  exact (A.e i).toLinearEquiv.injective (hx.symm.trans hy)

lemma cup_unique {A : Cover X} {i j : ℕ} {m n}
    (h : CupFormula A i j m) (g : CupFormula A i j n) : m = n := by
  ext a b
  obtain ⟨v,hv⟩ := rep_exists A a
  obtain ⟨w,hw⟩ := rep_exists A b
  obtain ⟨_,hz,he⟩ := h a b v w hv hw
  obtain ⟨_,hz',he'⟩ := g a b v w hv hw
  exact rep_unique A hz hz' fun t => (he t).trans (he' t).symm

section Associativity
open LinearAlgebraicGroups.Specs.OrderedCechComparison (tupleOpen tupleOpen_le)

lemma rep_cast (A : Cover X) {i j : ℕ} {a : H X i} {b : H X j}
    {v : (C X A.U).X i} {w : (C X A.U).X j} (ha : Rep A a v) (hb : Rep A b w)
    (h : i = j) (f : Fin (j+1) ↪o Fin (i+1)) (hf : ∀ l, (f l).val = l.val)
    (e : ∀ t, entry A v t = projFn X A.U t f w) : HEq a b := by
  subst j
  apply heq_of_eq
  apply rep_unique A ha hb
  intro t
  rw [e]
  have he : f = (OrderIso.refl _).toOrderEmbedding := by ext l; exact hf l
  subst f
  change X.left.presheaf.map (𝟙 _) (entry A w t) = entry A w t
  rw [X.left.presheaf.map_id]
  rfl

lemma proj_cup (A : Cover X) {i j n : ℕ} {v : (C X A.U).X i} {w : (C X A.U).X j}
    {z : (C X A.U).X (i+j)}
    (h : ∀ t, entry A z t = projFn X A.U t (front i j) v * projFn X A.U t (back i j) w)
    (t : Fin (n+1) ↪o A.J) (f : Fin (i+j+1) ↪o Fin (n+1)) :
    projFn X A.U t f z =
      projFn X A.U t ((front i j).trans f) v * projFn X A.U t ((back i j).trans f) w := by
  change X.left.presheaf.map (homOfLE (tupleOpen_le A.U t f)).op (entry A z (f.trans t)) = _
  rw [h, map_mul]
  unfold projFn
  rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, ← Functor.map_comp, ← Functor.map_comp]
  rfl

theorem associative (c : Canonical D) (hx : Good X) (i j l : ℕ)
    (a : H X i) (b : H X j) (d : H X l) :
    HEq (D.cup X (i+j) l (D.cup X i j a b) d)
      (D.cup X i (j+l) a (D.cup X j l b d)) := by
  obtain ⟨A,h⟩ := c.1 X hx
  obtain ⟨v,hv⟩ := rep_exists A a
  obtain ⟨w,hw⟩ := rep_exists A b
  obtain ⟨u,hu⟩ := rep_exists A d
  obtain ⟨x,hx',ex⟩ := h i j _ _ v w hv hw
  obtain ⟨y,hy,ey⟩ := h j l _ _ w u hw hu
  obtain ⟨z,hz,ez⟩ := h (i+j) l _ _ x u hx' hu
  obtain ⟨r,hr,er⟩ := h i (j+l) _ _ v y hv hy
  let f : Fin (i+(j+l)+1) ↪o Fin (i+j+l+1) := (Fin.castOrderIso (by omega)).toOrderEmbedding
  apply rep_cast A hz hr (Nat.add_assoc i j l) f (fun _ => rfl)
  intro t
  rw [ez, proj_cup A ex, proj_cup A er, proj_cup A ey, mul_assoc]
  have e₁ : (front i j).trans (front (i+j) l) = (front i (j+l)).trans f := by ext; rfl
  have e₂ : (back i j).trans (front (i+j) l) =
      (front j l).trans ((back i (j+l)).trans f) := by ext; rfl
  have e₃ : back (i+j) l = (back j l).trans ((back i (j+l)).trans f) := by
    ext a
    exact Nat.add_assoc i j a.val
  rw [e₁,e₂,e₃]
end Associativity

section Unit
open LinearAlgebraicGroups.Specs.OrderedCechComparison (sectionAugmentation tupleOpen)
open LinearAlgebraicGroups.OrderedCechComparison (cechZeroAugmentation_closed)

lemma oneRep (A : Cover X) :
    ∃ (e : H X 0) (v : (C X A.U).X 0), Rep A e v ∧ ∀ t, entry A v t = 1 := by
  let K := C X A.U
  let u := sectionAugmentation (X := X) A.U (unit X.left)
  have hu := cechZeroAugmentation_closed X A.U (unit X.left)
  let one : (sectionsFunctor X).obj (unit X.left) := (1 : Γ(X.left, ⊤))
  let z := K.liftCycles u 1 ((ComplexShape.up ℕ).next_eq' (by decide)) hu one
  refine ⟨(A.e 0).inv (K.homologyπ 0 z), u one, ⟨z, ?_, ?_⟩, ?_⟩
  · exact DFunLike.congr_fun (congrArg (fun v => v.hom) (K.liftCycles_i u 1 ((ComplexShape.up ℕ).next_eq' (by decide)) hu)) one
  · exact (Iso.inv_hom_id_apply (A.e 0) _).symm
  · intro t
    exact map_one (X.left.presheaf.map (tupleOpen A.U t).leTop.op).hom

lemma proj_one (A : Cover X) {v : (C X A.U).X 0} (h : ∀ t, entry A v t = 1)
    {n : ℕ} (t : Fin (n+1) ↪o A.J) (f : Fin 1 ↪o Fin (n+1)) :
    projFn X A.U t f v = 1 := by
  change X.left.presheaf.map _ (entry A v (f.trans t)) = 1
  rw [h,map_one]

lemma hasUnit (c : Canonical D) (hx : Good X) :
    ∃ e : H X 0, (∀ i a, D.cup X i 0 a e = a) ∧ (∀ i a, HEq (D.cup X 0 i e a) a) := by
  obtain ⟨A,h⟩ := c.1 X hx
  obtain ⟨e,v,hv,he⟩ := oneRep A
  refine ⟨e,?_,?_⟩
  · intro i a
    obtain ⟨w,hw⟩ := rep_exists A a
    obtain ⟨z,hz,ez⟩ := h i 0 a e w v hw hv
    apply eq_of_heq
    apply rep_cast A hz hw rfl (front i 0) (fun _ => rfl)
    intro t
    rw [ez,proj_one A he,mul_one]
  · intro i a
    obtain ⟨w,hw⟩ := rep_exists A a
    obtain ⟨z,hz,ez⟩ := h 0 i e a v w hv hw
    apply rep_cast A hz hw (Nat.zero_add i) (back 0 i) (fun b => Nat.zero_add b.val)
    intro t
    rw [ez,proj_one A he,one_mul]
end Unit

private lemma appTop_iso {S T : Scheme.{u}} (f : S ⟶ T) [IsIso f] : IsIso f.appTop :=
  Scheme.Γ.map_isIso f.op

lemma constantsUniversal (hx : Good X) {T : Scheme.{u}} (g : T ⟶ Spec (CommRingCat.of k)) :
    IsIso (pullback.snd X.hom g).appTop := by
  induction hx generalizing T with
  | factor X =>
    have := ProperConstants.universal X.hom g
    exact NatIso.isIso_app_of_isIso (pullback.snd X.hom g).c (.op ⊤)
  | base =>
    change IsIso (pullback.snd (𝟙 _) g).appTop
    exact appTop_iso _
  | @prod X Y _ _ ihx ihy =>
    change IsIso (pullback.snd (pullback.fst X.hom Y.hom ≫ X.hom) g).appTop
    rw [pullback.condition, ← pullbackAssoc_hom_snd_snd X.hom Y.hom Y.hom g,
      Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop]
    have := appTop_iso (pullbackAssoc X.hom Y.hom Y.hom g).hom
    have := ihy g
    have := ihx (pullback.fst Y.hom g ≫ Y.hom)
    infer_instance

lemma constants (hx : Good X) : IsIso X.hom.appTop := by
  induction hx with
  | factor X => exact ProperConstants.constants X.hom
  | base => exact appTop_iso (𝟙 (Spec (CommRingCat.of k)))
  | @prod X Y hx hy _ ihy =>
    change IsIso (pullback.fst X.hom Y.hom ≫ X.hom).appTop
    rw [pullback.condition, Scheme.Hom.comp_appTop]
    have := constantsUniversal hx Y.hom
    infer_instance

lemma span_unit (c : Canonical D) (hx : Good X) :
    ∃ e : H X 0, (∀ a : H X 0, ∃ r : k, a = r • e) ∧
      (∀ i a, D.cup X i 0 a e = a) ∧ (∀ i a, HEq (D.cup X 0 i e a) a) := by
  obtain ⟨e,r,l⟩ := hasUnit c hx
  refine ⟨e,?_,r,l⟩
  have := constants hx
  obtain ⟨f⟩ := zeroEquiv X
  have ne : e ≠ 0 := by
    intro h
    have hr := r 0 (f 1)
    rw [h,map_zero] at hr
    exact one_ne_zero (f.injective (hr.symm.trans f.map_zero.symm))
  intro a
  refine ⟨f.symm a / f.symm e, f.symm.injective ?_⟩
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ (fun h => ne (f.symm.injective (h.trans f.symm.map_zero.symm)))]

def externalBlock (D : Operations k) (X Y : SchemeOverRing k) {n : ℕ} (s : Split n) :
    block (H X) (H Y) s →ₗ[k] H (pair X Y) n := by
  rcases s with ⟨⟨i,j⟩,h⟩
  change i+j = n at h
  subst n
  exact TensorProduct.lift
    (((D.cup (pair X Y) i j).comp (D.pull (left X Y) i)).compl₂ (D.pull (right X Y) j))

def external (D : Operations k) (X Y : SchemeOverRing k) (n : ℕ) :
    tensor (H X) (H Y) n →ₗ[k] H (pair X Y) n :=
  DirectSum.toModule k _ _ (externalBlock D X Y)

lemma external_pure (D : Operations k) (X Y : SchemeOverRing k) (i j : ℕ) (a : H X i) (b : H Y j) :
    external D X Y (i+j) (pureTensor (H X) (H Y) i j a b) = cross D X Y i j a b := by
  unfold external pureTensor
  erw [DirectSum.toModule_lof]
  rfl

def BijectiveExternal (D : Operations k) : Prop :=
  ∀ X Y, Good X → Good Y → ∀ n, Function.Bijective (external D X Y n)

lemma binary (h : BijectiveExternal D) : Binary D := by
  intro X Y hx hy
  exact ⟨fun n => LinearEquiv.ofBijective _ (h X Y hx hy n), external_pure D X Y⟩

section Pull
open LinearAlgebraicGroups.Specs.OrderedCechComparison
  (tupleOpen tupleOpen_le groundRingHomOpen groundRingHomOpen_over coefficientPresheaf
   term cechComplex differential orderedCochains coface mapTerm)
open CategoryTheory.Preadditive
open HomologicalComplex
open scoped Simplicial

variable (f : X ⟶ Y) {J : Type u} [LinearOrder J] (U : J → X.left.Opens)
  (V : J → Y.left.Opens) (h : ∀ a, U a ≤ f.left ⁻¹ᵁ V a)

include h in
lemma tuple_le {i} (t : Fin (i+1) ↪o J) : tupleOpen U t ≤ f.left ⁻¹ᵁ tupleOpen V t := by
  rw [← LinearAlgebraicGroups.Specs.OrderedCechComparison.tupleOpen_pullback f.left V t]
  exact iInf_mono fun a => h (t a)

lemma ground_appLE {W : X.left.Opens} {Z : Y.left.Opens} (l : W ≤ f.left ⁻¹ᵁ Z) (r : k) :
    f.left.appLE Z W l (groundRingHomOpen Y Z r) = groundRingHomOpen X W r := by
  have w : f.left ≫ Y.hom = X.hom ≫ Spec.map (CommRingCat.ofHom (RingHom.id k)) := by
    change f.left ≫ Y.hom = X.hom ≫ Spec.map (𝟙 _)
    rw [Over.w, Spec.map_id, Category.comp_id]
  have e : f.left.app Z (groundRingHomOpen Y Z r) =
      groundRingHomOpen X (f.left ⁻¹ᵁ Z) r :=
    DFunLike.congr_fun (groundRingHomOpen_over (X := Y) (Y := X) (RingHom.id k) f.left w Z) r
  change X.left.presheaf.map (homOfLE l).op (f.left.app Z _) = _
  rw [e]
  exact (DFunLike.congr_fun
    (LinearAlgebraicGroups.Specs.OrderedCechComparison.localScalars_comp
      (X := X) (homOfLE l)) r).symm

def pullTerm (h : ∀ a, U a ≤ f.left ⁻¹ᵁ V a) (i : ℕ) :
    (C Y V).X i ⟶ (C X U).X i :=
  ModuleCat.ofHom (X := (C Y V).X i) (Y := (C X U).X i) {
    toFun := fun v t => f.left.appLE _ _ (tuple_le f U V h t) (v t)
    map_add' := by
      intro v w
      funext t
      exact map_add (f.left.appLE _ _ (tuple_le f U V h t)).hom (v t) (w t)
    map_smul' := by
      intro r v
      funext t
      let a := f.left.appLE _ _ (tuple_le f U V h t)
      change a (groundRingHomOpen Y (tupleOpen V t) r * (show Γ(Y.left,tupleOpen V t) from v t)) =
        groundRingHomOpen X (tupleOpen U t) r * (a (v t))
      rw [map_mul]
      exact congrArg (fun z => z * a (v t)) (ground_appLE f _ r) }

include h in
lemma pullTerm_map {n m : SemiSimplexCategory} (a : n ⟶ m) :
    pullTerm f U V h n.len ≫ (orderedCochains U (coefficientPresheaf
        (X := X) (unit X.left))).map a =
      (orderedCochains V (coefficientPresheaf (X := Y) (unit Y.left))).map a ≫
        pullTerm f U V h m.len := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  funext t
  let b := SemiSimplexCategory.homEquiv a
  let x : Γ(Y.left,tupleOpen V (b.trans t)) := v (b.trans t)
  change X.left.presheaf.map (homOfLE (tupleOpen_le U t b)).op
    (f.left.appLE _ _ (tuple_le f U V h (b.trans t)) x) =
    f.left.appLE _ _ (tuple_le f U V h t)
      (Y.left.presheaf.map (homOfLE (tupleOpen_le V t b)).op x)
  rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, Scheme.Hom.appLE_map,
    Scheme.Hom.map_appLE]

def pullComplex (h : ∀ a, U a ≤ f.left ⁻¹ᵁ V a) : C Y V ⟶ C X U :=
  HomologicalComplex.Hom.mk (pullTerm f U V h) (by
    intro i j hij
    change i+1 = j at hij
    subst j
    simp only [C, LinearAlgebraicGroups.Specs.OrderedCechComparison.SheafCech, cechComplex,
      CochainComplex.of_d, differential, comp_sum, sum_comp, comp_zsmul, zsmul_comp]
    exact Finset.sum_congr rfl fun a _ =>
      congrArg ((-1 : ℤ) ^ (a : ℕ) • ·) (pullTerm_map f U V h (coface a)))

open TopologicalSpace
lemma refineCover (f : X ⟶ Y) (hx : Good X) {L : Type u} [Fintype L]
    (Z : L → Y.left.Opens) (hz : (⨆ j, Z j) = ⊤) :
    ∃ (I : Type u) (_ : Fintype I) (U : I → X.left.Opens) (q : I → L),
      Function.Surjective q ∧ (⨆ i, U i) = ⊤ ∧ (∀ i, IsAffineOpen (U i)) ∧
      ∀ i, U i ≤ f.left ⁻¹ᵁ Z (q i) := by
  classical
  have := proper hx
  have := QuasiCompact.compactSpace_of_compactSpace X.hom
  have ht (x : X.left) : ∃ (j : L) (A : X.left.Opens), IsAffineOpen A ∧
      x ∈ A ∧ A ≤ f.left ⁻¹ᵁ Z j := by
    have hm : f.left x ∈ ⨆ j, Z j := by rw [hz]; trivial
    obtain ⟨j,hj⟩ := Opens.mem_iSup.mp hm
    have h' : x ∈ f.left ⁻¹ᵁ Z j := hj
    obtain ⟨_, ⟨A,hA,rfl⟩,hxA,hle⟩ :=
      X.left.isBasis_affineOpens.exists_subset_of_mem_open h' (f.left ⁻¹ᵁ Z j).2
    exact ⟨j,A,hA,hxA,hle⟩
  choose r A ha hm hl using ht
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover (fun x => (A x : Set X.left))
    (fun x => (A x).2) (fun x _ => Set.mem_iUnion.mpr ⟨x,hm x⟩)
  refine ⟨(↥s ⊕ L), inferInstance, Sum.elim (fun i : ↥s => A i) (fun _ => ⊥),
    Sum.elim (fun i : ↥s => r i) id, fun j => ⟨Sum.inr j,rfl⟩, ?_, ?_, ?_⟩
  · apply top_unique
    intro x _
    obtain ⟨y,hy,he⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
    exact Opens.mem_iSup.mpr ⟨Sum.inl ⟨y,hy⟩,he⟩
  · rintro (i|j)
    · exact ha i
    · exact isAffineOpen_bot _
  · rintro (i|j)
    · exact hl i
    · exact bot_le


lemma sup_reindex {I L : Type u} {Z : L → Y.left.Opens} {q : I → L}
    (hz : (⨆ j, Z j) = ⊤) (hq : Function.Surjective q) : (⨆ i, Z (q i)) = ⊤ := by
  apply top_unique
  rw [← hz]
  apply iSup_le
  intro j
  obtain ⟨i,rfl⟩ := hq j
  exact le_iSup (fun i => Z (q i)) i

lemma Cover.affineOpen (A : Cover X) (i : A.J) : IsAffineOpen (A.U i) := by
  let t : Fin 1 ↪o A.J := OrderEmbedding.ofStrictMono (fun _ => i)
    (fun x y h => (not_lt_of_ge (Subsingleton.elim x y).ge h).elim)
  have h := A.affine 0 t
  simpa [LinearAlgebraicGroups.Specs.OrderedCechComparison.tupleOpen, t] using h

lemma compatibleCovers (f : X ⟶ Y) (hx : Good X) (hy : Good Y) :
    ∃ (I : Type u) (_ : Fintype I) (U : I → X.left.Opens) (V : I → Y.left.Opens),
      (⨆ i, U i) = ⊤ ∧ (⨆ i, V i) = ⊤ ∧ (∀ i, IsAffineOpen (U i)) ∧
      (∀ i, IsAffineOpen (V i)) ∧ ∀ i, U i ≤ f.left ⁻¹ᵁ V i := by
  obtain ⟨A,_⟩ := existsCupCover hy
  obtain ⟨I,fin,U,q,hq,hU,aU,l⟩ := refineCover f hx A.U A.covers
  exact ⟨I,fin,U,fun i => A.U (q i),hU,sup_reindex A.covers hq,aU,
    fun i => A.affineOpen _,l⟩

open Specs.SchemeFoundations.AffineCoverCohomology
structure Atlas (X : SchemeOverRing k) (I : Type u) where
  opens : I → X.left.Opens
  top : (⨆ i, opens i) = ⊤
  aff : ∀ i, IsAffineOpen (opens i)

variable {I : Type u} [LinearOrder I] [Fintype I]

def Atlas.cover (A : Atlas X I) (hx : Good X) : Cover X :=
  have := proper hx
  let u := ZCoh.cech.1 X.hom A.opens A.aff
  let e := ZCoh.cech.2.2 X.hom A.opens A.top u
  ⟨I, inferInstance, inferInstance, A.opens, A.top, u,
    e.choose _ (unitQC X.left), e.choose_spec.2 _ (unitQC X.left)⟩

def Matches (hx : Good X) (hy : Good Y) (f : X ⟶ Y) (S : Atlas X I) (T : Atlas Y I)
    (l : ∀ i, S.opens i ≤ f.left ⁻¹ᵁ T.opens i) (n : ℕ) (m : H Y n →ₗ[k] H X n) : Prop :=
  ∀ b w, Rep (T.cover hy) b w →
    ∃ v, Rep (S.cover hx) (m b) v ∧ ∀ t, entry (S.cover hx) v t =
      f.left.appLE _ _ (tuple_le f S.opens T.opens l t) (entry (T.cover hy) w t)

lemma matches_exists (hx : Good X) (hy : Good Y) (f : X ⟶ Y) (S : Atlas X I) (T : Atlas Y I)
    (l : ∀ i, S.opens i ≤ f.left ⁻¹ᵁ T.opens i) (n : ℕ) :
    ∃ m, Matches hx hy f S T l n m := by
  let A := S.cover hx
  let B := T.cover hy
  let U := S.opens
  let V := T.opens
  let F := pullComplex f U V l
  refine ⟨((B.e n).hom ≫ homologyMap F n ≫ (A.e n).inv).hom,
    ?_⟩
  rintro b w ⟨z,rfl,hz⟩
  refine ⟨_, ⟨cyclesMap F n z,rfl,?_⟩, ?_⟩
  · change (C X U).homologyπ n (cyclesMap F n z) =
      (A.e n).hom ((A.e n).inv (homologyMap F n ((B.e n).hom b)))
    erw [Iso.inv_hom_id_apply, ← hz]
    exact (DFunLike.congr_fun (congrArg (fun m => m.hom) (homologyπ_naturality F n)) z).symm
  · intro t
    have heq : (C X U).iCycles n (cyclesMap F n z) = F.f n ((C Y V).iCycles n z) :=
      DFunLike.congr_fun (congrArg (fun m => m.hom) (cyclesMap_i F n)) z
    erw [heq]
    rfl

def OnAtlas (hx : Good X) (hy : Good Y) (f : X ⟶ Y) (n : ℕ) (m : H Y n →ₗ[k] H X n) :=
  ∃ (I : Type u) (_ : LinearOrder I) (_ : Fintype I) (S : Atlas X I) (T : Atlas Y I)
    (l : ∀ i, S.opens i ≤ f.left ⁻¹ᵁ T.opens i), Matches hx hy f S T l n m

lemma compatiblePull (hx : Good X) (hy : Good Y) (f : X ⟶ Y) (n : ℕ) :
    ∃ m, OnAtlas hx hy f n m := by
  obtain ⟨I,fin,U,V,hU,hV,aU,aV,l⟩ := compatibleCovers f hx hy
  let : LinearOrder I := LinearOrder.lift' (Fintype.equivFin I) (Fintype.equivFin I).injective
  let S : Atlas X I := ⟨U,hU,aU⟩
  let T : Atlas Y I := ⟨V,hV,aV⟩
  obtain ⟨m,hm⟩ := matches_exists hx hy f S T l n
  exact ⟨m,I,inferInstance,fin,S,T,l,hm⟩
end Pull

def cupOp (X : SchemeOverRing k) (i j : ℕ) : H X i →ₗ[k] H X j →ₗ[k] H X (i+j) := by
  classical
  exact if h : Good X then ((existsCupCover h).choose_spec i j).choose else 0

def pullOp {X Y : SchemeOverRing k} (f : X ⟶ Y) (n : ℕ) : H Y n →ₗ[k] H X n := by
  classical
  exact if h : Good X ∧ Good Y then
    (compatiblePull h.1 h.2 f n).choose else 0

def operations (k : Type u) [Field k] : Operations k :=
  ⟨pullOp, cupOp⟩

theorem canonical (k : Type u) [Field k] : Canonical (operations k) := by
  classical
  constructor
  · intro X hx
    refine ⟨(existsCupCover hx).choose, fun i j => ?_⟩
    dsimp only [operations,cupOp]
    rw [dite_eq_left hx]
    exact ((existsCupCover hx).choose_spec i j).choose_spec
  · intro X Y hx hy f n
    obtain h : Good X ∧ Good Y := ⟨hx,hy⟩
    dsimp only [operations,pullOp]
    rw [dite_eq_left h]
    obtain ⟨I,o,fin,S,T,l,hm⟩ := (compatiblePull hx hy f n).choose_spec
    refine ⟨S.cover hx,T.cover hy,OrderHom.id,l,?_⟩
    intro b w hw
    obtain ⟨v,hv,he⟩ := hm b w hw
    exact ⟨v,hv,fun t => Or.inr ⟨t,fun _ => rfl,tuple_le f S.opens T.opens l t,he t⟩⟩

def GradedComm (D : Operations k) : Prop :=
  ∀ X, Good X → ∀ i j a b, HEq (D.cup X i j a b)
    (((-1 : k)^(i*j)) • D.cup X j i b a)

theorem ringLaws (C : Canonical D) (g : GradedComm D) : RingLaws D :=
  fun X hx => ⟨associative C hx, g X hx, span_unit C hx⟩

section Refinement
open LinearAlgebraicGroups.Specs.OrderedCechComparison
  (tupleOpen tupleOpen_le coefficientPresheaf sheafCechFunctor SheafCech orderedCochains
   coface sectionAugmentation cechComplex differential resolutionDouble extendDouble
   doubleComponentIso intEmbedding)
open Specs.SchemeFoundations.AffineCoverCohomology
open CategoryTheory.Preadditive HomologicalComplex

structure Subcover (A B : Cover X) where
  index : A.J ↪o B.J
  le (i : A.J) : A.U i ≤ B.U (index i)

namespace Subcover
variable {A B : Cover X} (r : Subcover A B)
lemma le_tuple {n} (t : Fin (n+1) ↪o A.J) :
    tupleOpen A.U t ≤ tupleOpen B.U (t.trans r.index) :=
  iInf_mono fun a => r.le (t a)

def termMap (F : X.left.Modules) (n : ℕ) :
    (SheafCech (X := X) B.U F).X n ⟶ (SheafCech (X := X) A.U F).X n :=
  ModuleCat.ofHom (X := (SheafCech (X := X) B.U F).X n)
    (Y := (SheafCech (X := X) A.U F).X n)
    (LinearMap.pi fun t => ((coefficientPresheaf (X := X) F).map
      (homOfLE (r.le_tuple t)).op).hom ∘ₗ LinearMap.proj (t.trans r.index))

lemma termMap_comm (F : X.left.Modules) {n m : SemiSimplexCategory} (a : n ⟶ m) :
    r.termMap F n.len ≫ (orderedCochains A.U (coefficientPresheaf (X := X) F)).map a =
      (orderedCochains B.U (coefficientPresheaf (X := X) F)).map a ≫ r.termMap F m.len := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  funext t
  let b := SemiSimplexCategory.homEquiv a
  let P := coefficientPresheaf (X := X) F
  change (P.map (homOfLE (r.le_tuple (b.trans t))).op ≫
    P.map (homOfLE (tupleOpen_le A.U t b)).op) (v _) =
    (P.map (homOfLE (tupleOpen_le B.U (t.trans r.index) b)).op ≫
      P.map (homOfLE (r.le_tuple t)).op) (v _)
  rw [← P.map_comp, ← P.map_comp]
  rfl

def restrict (F : X.left.Modules) :
    SheafCech (X := X) B.U F ⟶ SheafCech (X := X) A.U F :=
  HomologicalComplex.Hom.mk (r.termMap F) (by
    intro i j hij
    change i+1 = j at hij
    subst j
    simp only [SheafCech, cechComplex, CochainComplex.of_d, differential, comp_sum,
      sum_comp, comp_zsmul, zsmul_comp]
    exact Finset.sum_congr rfl fun a _ =>
      congrArg ((-1 : ℤ) ^ (a : ℕ) • ·) (r.termMap_comm F (coface a)))

lemma restrict_nat {F G : X.left.Modules} (v : F ⟶ G) (n : ℕ) :
    ((sheafCechFunctor (X := X) B.U).map v).f n ≫ (r.restrict G).f n =
    (r.restrict F).f n ≫ ((sheafCechFunctor (X := X) A.U).map v).f n := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  funext t
  exact (PresheafOfModules.naturality_apply v.val (homOfLE (r.le_tuple t)).op
    (z (t.trans r.index))).symm

lemma restrict_aug (F : X.left.Modules) :
    sectionAugmentation (X := X) B.U F ≫ (r.restrict F).f 0 =
    sectionAugmentation (X := X) A.U F := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  funext t
  change (F.presheaf.map (tupleOpen B.U (t.trans r.index)).leTop.op ≫
    F.presheaf.map (homOfLE (r.le_tuple t)).op) z =
      F.presheaf.map (tupleOpen A.U t).leTop.op z
  rw [← F.presheaf.map_comp]
  rfl

end Subcover

structure AugMap (A B : Cover X) where
  restrict (F : X.left.Modules) : SheafCech (X := X) B.U F ⟶ SheafCech (X := X) A.U F
  restrict_nat {F G : X.left.Modules} (v : F ⟶ G) (n : ℕ) :
    ((sheafCechFunctor (X := X) B.U).map v).f n ≫ (restrict G).f n =
    (restrict F).f n ≫ ((sheafCechFunctor (X := X) A.U).map v).f n
  restrict_aug (F : X.left.Modules) :
    sectionAugmentation (X := X) B.U F ≫ (restrict F).f 0 =
    sectionAugmentation (X := X) A.U F

namespace AugMap
variable {A B : Cover X} (r : AugMap A B)

def doubleMap (I : CochainComplex X.left.Modules ℕ) :
    resolutionDouble (X := X) B.U I ⟶ resolutionDouble (X := X) A.U I :=
  HomologicalComplex.Hom.mk (fun i =>
    HomologicalComplex.Hom.mk (fun j => (r.restrict (I.X j)).f i)
      (fun j l _ => (r.restrict_nat (I.d j l) i).symm)) (by
        intro i j _
        apply HomologicalComplex.hom_ext
        intro l
        exact (r.restrict (I.X l)).comm i j)

open LinearAlgebraicGroups.OrderedCechComparison
open private extendDoubleMap extendDoubleMap_f from
  MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Cohomology.OrderedCechComparison

private abbrev double (A : Cover X) (I : CochainComplex X.left.Modules ℕ) :=
  resolutionDouble (X := X) A.U I

def extMap (I : CochainComplex X.left.Modules ℕ) :
    extendDouble (double B I) ⟶ extendDouble (double A I) :=
  extendDoubleMap (𝟭 (ModuleCat.{u} k)) (L := double A I) (r.doubleMap I)

def totMap (I : InjectiveResolution (unit X.left)) :
    totalModel X.hom B.U I ⟶ totalModel X.hom A.U I :=
  HomologicalComplex₂.total.map (r.extMap I.cocomplex) (.up ℤ)

@[reassoc]
lemma extMap_inv (I : CochainComplex X.left.Modules ℕ) (p q : ℕ) :
    (doubleComponentIso (double B I) p q).inv ≫ ((r.extMap I).f (p : ℤ)).f (q : ℤ) =
    (r.restrict (I.X q)).f p ≫ (doubleComponentIso (double A I) p q).inv := by
  have h : ((r.extMap I).f (p : ℤ)).f (q : ℤ) ≫ (doubleComponentIso (double A I) p q).hom =
      (doubleComponentIso (double B I) p q).hom ≫ (r.restrict (I.X q)).f p :=
    extendDoubleMap_f (𝟭 (ModuleCat.{u} k)) (L := double A I) (r.doubleMap I) p q
  exact (Iso.inv_comp_eq _).mpr (by rw [← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id,
    Category.comp_id])

private lemma ext_nonnegative {K : CochainComplex (ModuleCat.{u} k) ℕ}
    {L : CochainComplex (ModuleCat.{u} k) ℤ} {a b : K.extend intEmbedding ⟶ L}
    (h : ∀ n : ℕ, a.f (n : ℤ) = b.f (n : ℤ)) : a = b := by
  apply HomologicalComplex.hom_ext
  intro i
  by_cases hi : i < 0
  · exact (K.isZero_extend_X intEmbedding i (fun n => by simp [intEmbedding]; omega)).eq_of_src _ _
  obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ i)
  exact h n

set_option maxHeartbeats 2000000 in
lemma restrict_comparison (n : ℕ) :
    (B.e n).hom ≫ homologyMap (r.restrict (unit X.left)) n = (A.e n).hom := by
  let I := injectiveResolution (unit X.left)
  obtain ⟨a,b,_,hb,ha₁,hb₁,he,_⟩ := B.canonical I
  obtain ⟨a',b',_,hb',ha₂,hb₂,he',_⟩ := A.canonical I
  let F := r.restrict (unit X.left)
  have row : a ≫ r.totMap I = a' := by
    apply ext_nonnegative
    intro j
    rw [comp_f, ha₁, ha₂]
    unfold totMap
    simp only [Category.assoc]
    erw [HomologicalComplex₂.ιTotal_map, r.extMap_inv_assoc I.cocomplex 0 j,
      ← Category.assoc (sectionAugmentation _ _), r.restrict_aug]
  have col : b ≫ r.totMap I = extendMap F intEmbedding ≫ b' := by
    apply ext_nonnegative
    intro j
    rw [comp_f, comp_f, hb₁, hb₂, extendMap_f F intEmbedding
      (show intEmbedding.f j = (j : ℤ) by simp [intEmbedding])]
    unfold totMap
    simp only [Category.assoc]
    erw [HomologicalComplex₂.ιTotal_map, r.extMap_inv_assoc I.cocomplex j 0,
      ← Category.assoc _ ((r.restrict _).f j), r.restrict_nat]
    simp only [Category.assoc]
    erw [Iso.inv_hom_id_assoc]
    rfl
  let j := (n : ℤ)
  let iA := (C X A.U).extendHomologyIso intEmbedding
    (show intEmbedding.f n = j by simp [j,intEmbedding])
  let iB := (C X B.U).extendHomologyIso intEmbedding
    (show intEmbedding.f n = j by simp [j,intEmbedding])
  have nat : homologyMap F n ≫ iA.inv = iB.inv ≫ homologyMap (extendMap F intEmbedding) j := by
    apply (cancel_mono iA.hom).mp
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc]
    erw [extendHomologyIso_hom_naturality F intEmbedding
      (show intEmbedding.f n = j by simp [j,intEmbedding]), Iso.inv_hom_id_assoc]
  have hbmap : homologyMap (extendMap F intEmbedding) j ≫ homologyMap b' j =
      homologyMap b j ≫ homologyMap (r.totMap I) j := by
    rw [← homologyMap_comp, ← homologyMap_comp, col]
  apply (cancel_mono (iA.inv ≫ homologyMap b' j)).mp
  rw [Category.assoc, ← Category.assoc (homologyMap _ _), nat, Category.assoc, hbmap]
  erw [← Category.assoc iB.inv, ← Category.assoc, he n, he' n]
  simp only [Category.assoc]
  erw [← homologyMap_comp, row]

include r in
lemma rep {i : ℕ} {a : H X i} {v : (C X B.U).X i} (h : Rep B a v) :
    Rep A a ((r.restrict (unit X.left)).f i v) := by
  obtain ⟨z,rfl,hz⟩ := h
  let F := r.restrict (unit X.left)
  refine ⟨cyclesMap F i z, ?_, ?_⟩
  · exact DFunLike.congr_fun (congrArg (fun m => m.hom) (cyclesMap_i F i)) z
  · have eq : homologyMap F i ((C X B.U).homologyπ i z) =
        (C X A.U).homologyπ i (cyclesMap F i z) :=
      DFunLike.congr_fun (congrArg (fun m => m.hom) (homologyπ_naturality F i)) z
    rw [← eq,hz]
    exact DFunLike.congr_fun (congrArg (fun m => m.hom) (r.restrict_comparison i)) a

end AugMap

namespace Subcover
variable {A B : Cover X} (r : Subcover A B)

def aug : AugMap A B := ⟨r.restrict, r.restrict_nat, r.restrict_aug⟩

include r in
lemma rep {i : ℕ} {a : H X i} {v : (C X B.U).X i} (h : Rep B a v) :
    Rep A a ((r.restrict (unit X.left)).f i v) := r.aug.rep h

lemma proj {i j : ℕ} (t : Fin (j+1) ↪o A.J) (g : Fin (i+1) ↪o Fin (j+1)) (v : (C X B.U).X i) :
    projFn X A.U t g ((r.restrict (unit X.left)).f i v) =
      X.left.presheaf.map (homOfLE (r.le_tuple t)).op
        (projFn X B.U (t.trans r.index) g v) := by
  change X.left.presheaf.map (homOfLE (tupleOpen_le A.U t g)).op
      (X.left.presheaf.map (homOfLE (r.le_tuple (g.trans t))).op
        (entry B v ((g.trans t).trans r.index))) = _
  unfold projFn
  rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, ← X.left.presheaf.map_comp,
    ← X.left.presheaf.map_comp]
  rfl

include r in
lemma cup_eq {i j : ℕ} {m n} (h : CupFormula A i j m) (g : CupFormula B i j n) : m = n := by
  ext a b
  obtain ⟨v,hv⟩ := rep_exists B a
  obtain ⟨w,hw⟩ := rep_exists B b
  obtain ⟨z,hz,ez⟩ := g a b _ _ hv hw
  obtain ⟨y,hy,ey⟩ := h a b _ _ (r.rep hv) (r.rep hw)
  apply rep_unique A hy (r.rep hz)
  intro t
  rw [ey,r.proj,r.proj]
  change _ = X.left.presheaf.map (homOfLE (r.le_tuple t)).op (entry B z (t.trans r.index))
  rw [ez,map_mul]
end Subcover
end Refinement

namespace Cover

def mergedOpens (A B : Cover X) : A.J ⊕ₗ B.J → X.left.Opens :=
  fun i => Sum.elim A.U B.U (ofLex i)

lemma merged_top (A B : Cover X) : (⨆ i, mergedOpens A B i) = ⊤ := by
  apply top_unique
  rw [← A.covers]
  exact iSup_le fun i => le_iSup (mergedOpens A B) (toLex (Sum.inl i))

lemma merged_affine (A B : Cover X) (i : A.J ⊕ₗ B.J) : IsAffineOpen (mergedOpens A B i) := by
  unfold mergedOpens
  cases ofLex i with
  | inl a => exact A.affineOpen a
  | inr b => exact B.affineOpen b

def inL (A B : Cover X) : A.J ↪o A.J ⊕ₗ B.J :=
  OrderEmbedding.ofStrictMono (fun i => toLex (Sum.inl i)) fun _ _ h =>
    Sum.Lex.inl_lt_inl_iff.mpr h
def inR (A B : Cover X) : B.J ↪o A.J ⊕ₗ B.J :=
  OrderEmbedding.ofStrictMono (fun i => toLex (Sum.inr i)) fun _ _ h =>
    Sum.Lex.inr_lt_inr_iff.mpr h

lemma common (A B : Cover X) (hx : Good X) :
    ∃ W : Cover X, Nonempty (Subcover A W) ∧ Nonempty (Subcover B W) ∧
      ∀ i j, ∃ m, CupFormula W i j m := by
  have := proper hx
  obtain ⟨e,he,hc⟩ := coverWithCup X (mergedOpens A B) (merged_top A B) (merged_affine A B)
  refine ⟨_,?_,?_,hc⟩
  · exact ⟨⟨inL A B,fun _ => le_rfl⟩⟩
  · exact ⟨⟨inR A B,fun _ => le_rfl⟩⟩
end Cover

lemma cup_independent (hx : Good X) {A B : Cover X} {i j : ℕ} {m n}
    (h : CupFormula A i j m) (g : CupFormula B i j n) : m = n := by
  obtain ⟨W,⟨r⟩,⟨s⟩,w⟩ := A.common B hx
  obtain ⟨_,ht⟩ := w i j
  exact (r.cup_eq h ht).trans (s.cup_eq g ht).symm

section ChangeAtlas
open LinearAlgebraicGroups.Specs.OrderedCechComparison (tupleOpen tupleOpen_le)
variable {I J : Type u} [LinearOrder I] [Fintype I] [LinearOrder J] [Fintype J]
    {hx : Good X} {hy : Good Y} {f : X ⟶ Y} {n : ℕ} {m m' : H Y n →ₗ[k] H X n}

lemma appLE_square {A B : X.left.Opens} {P Q : Y.left.Opens} (f : X ⟶ Y)
    (i : A ≤ B) (j : P ≤ Q) (h : A ≤ f.left ⁻¹ᵁ P) (l : B ≤ f.left ⁻¹ᵁ Q) (x : Γ(Y.left,Q)) :
    f.left.appLE P A h (Y.left.presheaf.map (homOfLE j).op x) =
      X.left.presheaf.map (homOfLE i).op (f.left.appLE Q B l x) := by
  rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, Scheme.Hom.map_appLE,
    Scheme.Hom.appLE_map]

lemma matches_restrict {S : Atlas X I} {T : Atlas Y I} {P : Atlas X J} {Q : Atlas Y J}
    {l : ∀ i, S.opens i ≤ f.left ⁻¹ᵁ T.opens i} {l' : ∀ i, P.opens i ≤ f.left ⁻¹ᵁ Q.opens i}
    (hm : Matches hx hy f S T l n m) (hm' : Matches hx hy f P Q l' n m')
    (e : I ↪o J) (u : ∀ i, S.opens i ≤ P.opens (e i)) (v : ∀ i, T.opens i ≤ Q.opens (e i)) :
    m = m' := by
  let r : Subcover (S.cover hx) (P.cover hx) := ⟨e,u⟩
  let s : Subcover (T.cover hy) (Q.cover hy) := ⟨e,v⟩
  ext b
  obtain ⟨w,hw⟩ := rep_exists (Q.cover hy) b
  obtain ⟨z,hz,ez⟩ := hm' b w hw
  obtain ⟨a,ha,ea⟩ := hm b _ (s.rep hw)
  apply rep_unique _ ha (r.rep hz)
  intro t
  rw [ea]
  change f.left.appLE _ _ (tuple_le f S.opens T.opens l t)
    (Y.left.presheaf.map (homOfLE (s.le_tuple t)).op (entry (Q.cover hy) w (t.trans e))) =
    X.left.presheaf.map (homOfLE (r.le_tuple t)).op (entry (P.cover hx) z (t.trans e))
  rw [ez]
  exact appLE_square f (r.le_tuple t) (s.le_tuple t) _ _ _

def Atlas.merge (hx : Good X) (S : Atlas X I) (P : Atlas X J) : Atlas X (I ⊕ₗ J) :=
  ⟨Cover.mergedOpens (S.cover hx) (P.cover hx), Cover.merged_top (S.cover hx) (P.cover hx), Cover.merged_affine (S.cover hx) (P.cover hx)⟩

lemma onAtlas_unique (h : OnAtlas hx hy f n m) (h' : OnAtlas hx hy f n m') : m = m' := by
  obtain ⟨I,o,fin,S,T,l,hm⟩ := h
  obtain ⟨J,o',fin',P,Q,l',hm'⟩ := h'
  have w : ∀ i, (S.merge hx P).opens i ≤ f.left ⁻¹ᵁ (T.merge hy Q).opens i := by
    intro i
    change Sum.elim S.opens P.opens (ofLex i) ≤
      f.left ⁻¹ᵁ Sum.elim T.opens Q.opens (ofLex i)
    cases ofLex i with
    | inl i => exact l i
    | inr j => exact l' j
  obtain ⟨z,hz⟩ := matches_exists hx hy f (S.merge hx P) (T.merge hy Q) w n
  exact (matches_restrict hm hz (Cover.inL (S.cover hx) (P.cover hx))
    (fun _ => le_rfl) (fun _ => le_rfl)).trans
    (matches_restrict hm' hz (Cover.inR (S.cover hx) (P.cover hx))
      (fun _ => le_rfl) (fun _ => le_rfl)).symm

lemma pull_matches (hx : Good X) (hy : Good Y) (f : X ⟶ Y) (S : Atlas X I) (T : Atlas Y I)
    (l : ∀ i, S.opens i ≤ f.left ⁻¹ᵁ T.opens i) (n : ℕ) :
    Matches hx hy f S T l n ((operations k).pull f n) := by
  classical
  obtain ⟨m,hm⟩ := matches_exists hx hy f S T l n
  have e := onAtlas_unique (compatiblePull hx hy f n).choose_spec
    (m' := m) ⟨I,inferInstance,inferInstance,S,T,l,hm⟩
  dsimp only [operations,pullOp]
  rw [dite_eq_left (show Good X ∧ Good Y from ⟨hx,hy⟩),e]
  exact hm

lemma cup_atlas (hx : Good X) (A : Atlas X I) (i j : ℕ) :
    CupFormula (A.cover hx) i j ((operations k).cup X i j) := by
  have := proper hx
  obtain ⟨e,he,h⟩ := coverWithCup X A.opens A.top A.aff
  obtain ⟨m,hm⟩ := h i j
  obtain ⟨B,hB⟩ := (canonical k).1 X hx
  rw [cup_independent hx (hB i j) hm]
  have ee : (A.cover hx).e = e := by
    let W : Cover X := ⟨I,inferInstance,inferInstance,A.opens,A.top,ZCoh.cech.1 X.hom A.opens A.aff,e,he⟩
    let r : Subcover (A.cover hx) W := ⟨(OrderIso.refl I).toOrderEmbedding, fun _ => le_rfl⟩
    have hr : r.restrict (unit X.left) = 𝟙 (C X A.opens) := by
      apply HomologicalComplex.hom_ext
      intro p
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      funext t
      change X.left.presheaf.map (𝟙 _) (entry W x t) = entry W x t
      rw [X.left.presheaf.map_id]
      rfl
    funext p
    apply Iso.ext
    have hh := r.aug.restrict_comparison p
    change (W.e p).hom ≫ HomologicalComplex.homologyMap (r.restrict (unit X.left)) p = _ at hh
    erw [hr, HomologicalComplex.homologyMap_id, Category.comp_id] at hh
    exact hh.symm
  revert hm
  unfold CupFormula Rep
  simp only [ee]
  exact id

lemma pull_id (hx : Good X) (n : ℕ) : (operations k).pull (𝟙 X) n = LinearMap.id := by
  obtain ⟨A,_⟩ := existsCupCover hx
  let S : Atlas X A.J := ⟨A.U,A.covers,A.affineOpen⟩
  ext a
  obtain ⟨v,hv⟩ := rep_exists (S.cover hx) a
  obtain ⟨z,hz,ez⟩ := pull_matches hx hx (𝟙 X) S S (fun _ => le_rfl) n a v hv
  apply rep_unique _ hz hv
  intro t
  rw [ez]
  change Scheme.Hom.appLE (𝟙 X.left) (tupleOpen S.opens t) (tupleOpen S.opens t) le_rfl _ = _
  erw [Scheme.Hom.appLE_eq_app, Scheme.Hom.id_app]
  rfl

lemma pull_comp {Z : SchemeOverRing k} (hx : Good X) (hy : Good Y) (hz : Good Z)
    (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) :
    (operations k).pull (f ≫ g) n =
      ((operations k).pull f n).comp ((operations k).pull g n) := by
  obtain ⟨L,fin,V,W,hV,hW,aV,aW,l⟩ := compatibleCovers g hy hz
  obtain ⟨K,fin',U,q,hq,hU,aU,h⟩ := refineCover f hx V hV
  let : LinearOrder K := LinearOrder.lift' (Fintype.equivFin K) (Fintype.equivFin K).injective
  let S : Atlas X K := ⟨U,hU,aU⟩
  let T : Atlas Y K := ⟨fun i => V (q i),sup_reindex hV hq, fun i => aV _⟩
  let R : Atlas Z K := ⟨fun i => W (q i),sup_reindex hW hq, fun i => aW _⟩
  have hl : ∀ i, U i ≤ (f ≫ g).left ⁻¹ᵁ R.opens i := fun i _ ha => l (q i) (h i ha)
  ext a
  obtain ⟨w,hw⟩ := rep_exists (R.cover hz) a
  obtain ⟨v,hv,ev⟩ := pull_matches hy hz g T R (fun i => l (q i)) n a w hw
  obtain ⟨u,hu,eu⟩ := pull_matches hx hy f S T h n _ v hv
  obtain ⟨z,he,ez⟩ := pull_matches hx hz (f ≫ g) S R hl n _ w hw
  apply rep_unique _ he hu
  intro t
  rw [ez,eu,ev]
  exact (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
    (Scheme.Hom.appLE_comp_appLE f.left g.left _ _ _
      (tuple_le g T.opens R.opens (fun i => l (q i)) t)
      (tuple_le f S.opens T.opens h t))) (entry (R.cover hz) w t)).symm

lemma proj_pull {S : Atlas X I} {T : Atlas Y I} {l : ∀ i, S.opens i ≤ f.left ⁻¹ᵁ T.opens i}
    {v : (C X S.opens).X n} {w : (C Y T.opens).X n}
    (h : ∀ t, entry (S.cover hx) v t =
      f.left.appLE _ _ (tuple_le f S.opens T.opens l t) (entry (T.cover hy) w t))
    {d} (t : Fin (d+1) ↪o I) (r : Fin (n+1) ↪o Fin (d+1)) :
    projFn X S.opens t r v =
      f.left.appLE _ _ (tuple_le f S.opens T.opens l t) (projFn Y T.opens t r w) := by
  change X.left.presheaf.map (homOfLE (tupleOpen_le S.opens t r)).op
    (entry (S.cover hx) v (r.trans t)) = _
  rw [h]
  unfold projFn
  exact (appLE_square f (tupleOpen_le S.opens t r) (tupleOpen_le T.opens t r)
    (tuple_le f S.opens T.opens l t) (tuple_le f S.opens T.opens l (r.trans t))
    (entry (T.cover hy) w (r.trans t))).symm

lemma pull_cup (hx : Good X) (hy : Good Y) (f : X ⟶ Y)
    (i j : ℕ) (a : H Y i) (b : H Y j) :
    (operations k).pull f (i+j) ((operations k).cup Y i j a b) =
      (operations k).cup X i j ((operations k).pull f i a) ((operations k).pull f j b) := by
  obtain ⟨K,fin,U,V,hU,hV,aU,aV,l⟩ := compatibleCovers f hx hy
  let : LinearOrder K := LinearOrder.lift' (Fintype.equivFin K) (Fintype.equivFin K).injective
  let S : Atlas X K := ⟨U,hU,aU⟩
  let T : Atlas Y K := ⟨V,hV,aV⟩
  obtain ⟨v,hv⟩ := rep_exists (T.cover hy) a
  obtain ⟨w,hw⟩ := rep_exists (T.cover hy) b
  obtain ⟨z,hz,ez⟩ := cup_atlas hy T i j a b v w hv hw
  obtain ⟨x,hx',ex⟩ := pull_matches hx hy f S T l i _ v hv
  obtain ⟨y,hy',ey⟩ := pull_matches hx hy f S T l j _ w hw
  obtain ⟨u,hu,eu⟩ := pull_matches hx hy f S T l (i+j) _ z hz
  obtain ⟨r,hr,er⟩ := cup_atlas hx S i j _ _ x y hx' hy'
  apply rep_unique _ hu hr
  intro t
  rw [eu,ez,er]
  exact (map_mul (f.left.appLE _ _ (tuple_le f S.opens T.opens l t)).hom _ _).trans
    (congrArg₂ (· * ·) (proj_pull (l := l) ex t (front i j)).symm
      (proj_pull (l := l) ey t (back i j)).symm)
end ChangeAtlas

theorem functorial (k : Type u) [Field k] : Functorial (operations k) :=
  ⟨fun _ => pull_id, pull_comp, pull_cup⟩

lemma assemble_surj (c : Canonical D) (hx : Good X) (hy : Good Y)
    (B : Function.Surjective (external D X Y 1)) :
    Function.Surjective (assemble D X Y) := by
  let E := external D X Y
  have hE := external_pure D X Y
  obtain ⟨e, span, mulR, mulL⟩ := span_unit c (.prod hx hy)
  intro z
  obtain ⟨t,rfl⟩ := B z
  let S := LinearMap.range (assemble D X Y)
  change E 1 t ∈ S
  refine tensorOne_induction (H X) (H Y) (fun w => E 1 w ∈ S) ?_ ?_ ?_ ?_ t
  · rw [map_zero]; exact S.zero_mem
  · intro a b ha hb
    rw [map_add]
    exact S.add_mem ha hb
  · intro a b
    erw [hE 1 0]
    obtain ⟨r,hr⟩ := span (D.pull (right X Y) 0 b)
    unfold cross
    rw [hr, map_smul, mulR]
    exact S.smul_mem r ⟨(a,0), by simp [assemble]⟩
  · intro a b
    erw [hE 0 1]
    obtain ⟨r,hr⟩ := span (D.pull (left X Y) 0 a)
    unfold cross
    rw [hr, map_smul, LinearMap.smul_apply, eq_of_heq (mulL 1 _)]
    exact S.smul_mem r ⟨(0,b), by simp [assemble]⟩

lemma assemble_leftInverse (F : Functorial D) (hx : Good X) (hy : Good Y)
    (x : point k ⟶ X) (y : point k ⟶ Y) :
    Function.LeftInverse ((D.pull (faceL X Y y) 1).prod (D.pull (faceR X Y x) 1))
      (assemble D X Y) := by
  let p := D.pull (faceL X Y y) 1
  let q := D.pull (faceR X Y x) 1
  have h : Function.LeftInverse (p.prod q) (assemble D X Y) := by
    rintro ⟨a,b⟩
    change (p (D.pull (left X Y) 1 a + D.pull (right X Y) 1 b),
      q (D.pull (left X Y) 1 a + D.pull (right X Y) 1 b)) = (a,b)
    dsimp [p,q]
    rw [map_add, map_add,
        pull_section F hx (.prod hx hy) _ (left X Y) ?_,
        pull_constant F hx hy (.prod hx hy) _ (right X Y) y ?_,
        pull_constant F hy hx (.prod hx hy) _ (left X Y) x ?_,
        pull_section F hy (.prod hx hy) _ (right X Y) ?_, add_zero, zero_add]
    all_goals apply Over.OverMorphism.ext
    all_goals simp [faceL, faceR, left, right, terminal]
  exact h

lemma faces (c : Canonical D) (F : Functorial D)
    (B : ∀ X Y : SchemeOverRing k, Good X → Good Y → Function.Surjective (external D X Y 1)) :
    Faces D := by
  intro X Y hx hy x y
  let p := D.pull (faceL X Y y) 1
  let q := D.pull (faceR X Y x) 1
  have h := assemble_leftInverse F hx hy x y
  have s := assemble_surj c hx hy (B X Y hx hy)
  let e := LinearEquiv.ofBijective (assemble D X Y) ⟨h.injective,s⟩
  refine ⟨e.symm, ?_, fun _ _ => rfl⟩
  intro z
  obtain ⟨a,rfl⟩ := e.surjective z
  exact (e.symm_apply_apply a).trans (h a).symm

theorem reduction (C : Canonical D) (F : Functorial D) (R : RingLaws D) (b : BijectiveExternal D) :
    Canonical D ∧ Functorial D ∧ RingLaws D ∧ Natural D ∧ Binary D ∧ Signed D ∧
      Iterated D ∧ Faces D :=
  let B := binary b
  ⟨C, F, R, natural F, B, signed F R, iterated B (pointZero k) (pointPos k), faces C F (fun X Y x y => (b X Y x y 1).2)⟩



section Reverse
open LinearAlgebraicGroups.Specs.OrderedCechComparison
  (tupleOpen tupleOpen_le coefficientPresheaf sheafCechFunctor SheafCech orderedCochains
   coface sectionAugmentation cechComplex differential)
open CategoryTheory.Preadditive HomologicalComplex
open scoped Simplicial

structure Reversal (A B : Cover X) where
  index : A.J ↪o B.Jᵒᵈ
  le (i : A.J) : A.U i ≤ B.U (OrderDual.ofDual (index i))

namespace Reversal
variable {A B : Cover X} (r : Reversal A B)

def rev {n : ℕ} (t : Fin (n+1) ↪o A.J) : Fin (n+1) ↪o B.J :=
  OrderEmbedding.ofStrictMono (fun a => OrderDual.ofDual (r.index (t a.rev)))
    fun _ _ h => r.index.strictMono (t.strictMono (Fin.rev_lt_rev.mpr h))

lemma le_tuple {n} (t : Fin (n+1) ↪o A.J) :
    tupleOpen A.U t ≤ tupleOpen B.U (r.rev t) := by
  apply le_iInf
  intro a
  exact (iInf_le (fun i => A.U (t i)) a.rev).trans (r.le _)

def term (F : X.left.Modules) (n : ℕ) :
    (SheafCech (X := X) B.U F).X n ⟶ (SheafCech (X := X) A.U F).X n :=
  ModuleCat.ofHom (X := (SheafCech (X := X) B.U F).X n)
    (Y := (SheafCech (X := X) A.U F).X n)
    (LinearMap.pi fun t => ((coefficientPresheaf (X := X) F).map
      (homOfLE (r.le_tuple t)).op).hom ∘ₗ LinearMap.proj (r.rev t))

lemma face_eq {n} (t : Fin (n+2) ↪o A.J) (i : Fin (n+2)) :
    r.rev (i.succAboveOrderEmb.trans t) = i.rev.succAboveOrderEmb.trans (r.rev t) := by
  ext a
  change OrderDual.ofDual (r.index (t (i.succAbove a.rev))) =
    OrderDual.ofDual (r.index (t (i.rev.succAbove a).rev))
  rw [Fin.rev_succAbove, Fin.rev_rev]

lemma term_comm (F : X.left.Modules) {n} (i : Fin (n+2)) :
    r.term F n ≫ (orderedCochains A.U (coefficientPresheaf (X := X) F)).map (coface i) =
      (orderedCochains B.U (coefficientPresheaf (X := X) F)).map (coface i.rev) ≫
        r.term F (n+1) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  funext t
  let P := coefficientPresheaf (X := X) F
  change (P.map (homOfLE (r.le_tuple (i.succAboveOrderEmb.trans t))).op ≫
    P.map (homOfLE (tupleOpen_le A.U t i.succAboveOrderEmb)).op)
    (v (r.rev (i.succAboveOrderEmb.trans t))) =
    (P.map (homOfLE (tupleOpen_le B.U (r.rev t) i.rev.succAboveOrderEmb)).op ≫
      P.map (homOfLE (r.le_tuple t)).op) (v (i.rev.succAboveOrderEmb.trans (r.rev t)))
  rw [← P.map_comp, ← P.map_comp]
  have aux (a b : Fin (n+1) ↪o B.J) (eq : a = b) (l : tupleOpen A.U t ≤ tupleOpen B.U a)
      (l' : tupleOpen A.U t ≤ tupleOpen B.U b) :
      P.map (homOfLE l).op (v a) = P.map (homOfLE l').op (v b) := by subst b; rfl
  exact aux _ _ (r.face_eq t i) _ _

def sign (n : ℕ) : ℤ := (-1)^(n*(n+1)/2)

lemma sign_succ (n : ℕ) : sign (n+1) = (-1)^(n+1) * sign n := by
  unfold sign
  rw [← pow_add]
  congr 1
  rw [show (n+1)*(n+1+1) = n*(n+1)+2*(n+1) by ring]
  omega

lemma sign_face {n} (i : Fin (n+2)) :
    sign n * (-1)^i.val = sign (n+1) * (-1)^i.rev.val := by
  rw [sign_succ, mul_comm _ (sign n), mul_assoc, ← pow_add]
  have h : n+1+i.rev.val = i.val + 2*i.rev.val := by simp [Fin.val_rev]; omega
  rw [h,pow_add,pow_mul]
  simp

def restrict (F : X.left.Modules) :
    SheafCech (X := X) B.U F ⟶ SheafCech (X := X) A.U F :=
  HomologicalComplex.Hom.mk (fun n => sign n • r.term F n) (by
    intro i j hij
    change i+1 = j at hij
    subst j
    simp only [SheafCech, cechComplex, CochainComplex.of_d, differential, comp_sum,
      sum_comp, comp_zsmul, zsmul_comp, smul_smul]
    simp only [Finset.smul_sum,smul_smul]
    refine Fintype.sum_equiv Fin.revPerm _ _ ?_
    intro a
    rw [r.term_comm]
    simp only [Fin.revPerm_apply]
    rw [mul_comm _ (sign i), sign_face])

def aug : AugMap A B where
  restrict := r.restrict
  restrict_nat := by
    intro F G v n
    change _ ≫ (sign n • r.term G n) = (sign n • r.term F n) ≫ _
    rw [comp_zsmul, zsmul_comp]
    congr 1
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    funext t
    exact (PresheafOfModules.naturality_apply v.val (homOfLE (r.le_tuple t)).op
      (z (r.rev t))).symm
  restrict_aug := by
    intro F
    change _ ≫ ((1 : ℤ) • r.term F 0) = _
    rw [one_smul]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    funext t
    change (F.presheaf.map (tupleOpen B.U (r.rev t)).leTop.op ≫
      F.presheaf.map (homOfLE (r.le_tuple t)).op) z =
        F.presheaf.map (tupleOpen A.U t).leTop.op z
    rw [← F.presheaf.map_comp]
    rfl

lemma entry_rev {n} (v : (C X B.U).X n) (t : Fin (n+1) ↪o A.J) :
    entry A ((r.aug.restrict (unit X.left)).f n v) t =
      sign n • X.left.presheaf.map (homOfLE (r.le_tuple t)).op (entry B v (r.rev t)) :=
  rfl

lemma sign_add (i j : ℕ) : sign (i+j) = (-1)^(i*j) * (sign j * sign i) := by
  induction j with
  | zero => simp [sign]
  | succ j ih =>
    rw [← Nat.add_assoc, sign_succ, ih, sign_succ j, Nat.mul_succ, pow_add, pow_add,
      pow_add]
    ring

lemma proj_rev {i n} (t : Fin (n+1) ↪o A.J) (f g : Fin (i+1) ↪o Fin (n+1))
    (he : r.rev (f.trans t) = g.trans (r.rev t)) (v : (C X B.U).X i) :
    projFn X A.U t f ((r.aug.restrict (unit X.left)).f i v) =
    sign i • X.left.presheaf.map (homOfLE (r.le_tuple t)).op (projFn X B.U (r.rev t) g v) := by
  change X.left.presheaf.map (homOfLE (tupleOpen_le A.U t f)).op
    (entry A _ (f.trans t)) = _
  rw [r.entry_rev, map_zsmul]
  unfold projFn
  rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply,
    ← X.left.presheaf.map_comp, ← X.left.presheaf.map_comp]
  have aux (a b : Fin (i+1) ↪o B.J) (eq : a = b)
      (l : tupleOpen A.U t ≤ tupleOpen B.U a) (l' : tupleOpen A.U t ≤ tupleOpen B.U b) :
      X.left.presheaf.map (homOfLE l).op (entry B v a) =
        X.left.presheaf.map (homOfLE l').op (entry B v b) := by subst b; rfl
  exact congrArg (fun x : Γ(X.left,tupleOpen A.U t) => sign i • x) (aux _ _ he _ _)

def shift (i j : ℕ) : Fin (j+i+1) ↪o Fin (i+j+1) :=
  (Fin.castOrderIso (by omega)).toOrderEmbedding

lemma rev_front (i j : ℕ) (t : Fin (i+j+1) ↪o A.J) :
    r.rev (((front j i).trans (shift i j)).trans t) = (back i j).trans (r.rev t) := by
  ext a
  suffices h : shift i j (front j i a.rev) = (back i j a).rev by
    exact congrArg (fun z => OrderDual.ofDual (r.index (t z))) h
  ext
  change a.rev.val = (back i j a).rev.val
  simp only [Fin.val_rev]
  change _ = i+j+1 - (i+a.val+1)
  omega

lemma rev_back (i j : ℕ) (t : Fin (i+j+1) ↪o A.J) :
    r.rev (((back j i).trans (shift i j)).trans t) = (front i j).trans (r.rev t) := by
  ext a
  suffices h : shift i j (back j i a.rev) = (front i j a).rev by
    exact congrArg (fun z => OrderDual.ofDual (r.index (t z))) h
  ext
  change j+a.rev.val = (front i j a).rev.val
  simp only [Fin.val_rev]
  change _ = i+j+1 - (a.val+1)
  omega

lemma rep_smul {i} (a : H X i) (v : (C X A.U).X i) (h : Rep A a v) (m : ℕ) :
    Rep A (((-1 : k)^m) • a) (((-1 : ℤ)^m) • v) := by
  obtain ⟨z,rfl,hz⟩ := h
  have eq : ((-1 : k)^m) • a = ((-1 : ℤ)^m) • a := by
    rw [← Int.cast_smul_eq_zsmul k]
    simp
  rw [eq]
  refine ⟨((-1 : ℤ)^m) • z, ?_, ?_⟩
  · exact map_zsmul ((C X A.U).iCycles i).hom _ _
  · change ((C X A.U).homologyπ i).hom _ = (A.e i).hom.hom _
    rw [map_zsmul, map_zsmul]
    exact congrArg (fun t : (C X A.U).homology i => ((-1 : ℤ)^m) • t) hz

lemma proj_smul {i n} (t : Fin (n+1) ↪o A.J) (f : Fin (i+1) ↪o Fin (n+1))
    (v : (C X A.U).X i) (c : ℤ) :
    projFn X A.U t f (c • v) = c • projFn X A.U t f v :=
  map_zsmul (X.left.presheaf.map (homOfLE (tupleOpen_le A.U t f)).op).hom
    c (entry A v (f.trans t))

lemma sign_mul {R : Type u} [CommRing R] (i j : ℕ) (x y : R) :
    sign (i+j) • (x*y) = ((-1 : ℤ)^(i*j)) • ((sign j • y) * (sign i • x)) := by
  rw [sign_add, mul_smul, mul_smul, mul_comm x y, smul_mul_assoc, mul_smul_comm]

include r in
lemma commutes (i j : ℕ) (a : H X i) (b : H X j)
    (h : CupFormula B i j (D.cup X i j)) (g : CupFormula A j i (D.cup X j i)) :
    HEq (D.cup X i j a b) (((-1 : k)^(i*j)) • D.cup X j i b a) := by
  obtain ⟨v,hv⟩ := rep_exists B a
  obtain ⟨w,hw⟩ := rep_exists B b
  obtain ⟨x,hx,ex⟩ := h a b v w hv hw
  obtain ⟨y,hy,ey⟩ := g b a _ _ (r.aug.rep hw) (r.aug.rep hv)
  apply rep_cast A (r.aug.rep hx) (rep_smul _ _ hy (i*j)) (Nat.add_comm i j)
    (shift i j) (fun _ => rfl)
  intro t
  rw [r.entry_rev,ex,map_mul,proj_smul,proj_cup A ey,
    r.proj_rev _ _ _ (r.rev_front i j t),r.proj_rev _ _ _ (r.rev_back i j t)]
  exact sign_mul _ _ _ _
end Reversal

theorem gradedComm (k : Type u) [Field k] : GradedComm (operations k) := by
  intro X hx i j a b
  obtain ⟨W,hW⟩ := (canonical k).1 X hx
  let S : Atlas X W.Jᵒᵈ := ⟨fun t => W.U (OrderDual.ofDual t),by
    apply top_unique
    rw [← W.covers]
    exact iSup_le fun t => le_iSup (fun t : W.Jᵒᵈ => W.U (OrderDual.ofDual t)) (OrderDual.toDual t),
    fun t => W.affineOpen _⟩
  let r : Reversal (S.cover hx) W := ⟨(OrderIso.refl W.Jᵒᵈ).toOrderEmbedding,fun _ => le_rfl⟩
  exact r.commutes (D := operations k) i j a b (hW i j) (cup_atlas hx S j i)
end Reverse

theorem laws (k : Type u) [Field k] : RingLaws (operations k) :=
  ringLaws (canonical k) (gradedComm k)

theorem signedProduct (k : Type u) [Field k] : Signed (operations k) :=
  signed (functorial k) (laws k)

theorem naturalProduct (k : Type u) [Field k] : Natural (operations k) :=
  natural (functorial k)

theorem formula_of_bijective
    (B : ∀ (k : Type u) [Field k], BijectiveExternal (operations k)) :
    Specs.GeoVolumeTwo.StructureKunneth.formula.{u} := by
  intro k _
  exact ⟨operations k, reduction (canonical k) (functorial k) (laws k) (B k)⟩

section Constants
def one (hx : Good X) : H X 0 := (span_unit (canonical k) hx).choose

lemma one_span (hx : Good X) (a : H X 0) : ∃ r : k, a = r • one hx :=
  (span_unit (canonical k) hx).choose_spec.1 a

lemma one_ne (hx : Good X) : one hx ≠ 0 := by
  have := constants hx
  obtain ⟨e⟩ := zeroEquiv X
  obtain ⟨r,h⟩ := one_span hx (e 1)
  intro hz
  rw [hz,smul_zero] at h
  exact one_ne_zero (e.injective (h.trans e.map_zero.symm))

lemma cup_one (hx : Good X) {i : ℕ} (a : H X i) :
    (operations k).cup X i 0 a (one hx) = a :=
  (span_unit (canonical k) hx).choose_spec.2.1 i a

lemma one_cup (hx : Good X) {i : ℕ} (a : H X i) :
    HEq ((operations k).cup X 0 i (one hx) a) a :=
  (span_unit (canonical k) hx).choose_spec.2.2 i a

lemma one_rep_iff {A : Cover X} (hx : Good X)
    (hc : CupFormula A 0 0 ((operations k).cup X 0 0))
    {a : H X 0} {v : (C X A.U).X 0} (h : Rep A a v) (e : ∀ t, entry A v t = 1) :
    a = one hx := by
  obtain ⟨w,hw⟩ := rep_exists A (one hx)
  obtain ⟨z,hz,ez⟩ := hc _ _ w v hw h
  have h1 : (operations k).cup X 0 0 (one hx) a = one hx := by
    apply eq_of_heq
    apply rep_cast A hz hw rfl (front 0 0) (fun _ => rfl)
    intro t
    rw [ez,proj_one A e,mul_one]
  exact (eq_of_heq (one_cup hx a)).symm.trans h1

lemma pull_one (hx : Good X) (hy : Good Y) (f : X ⟶ Y) :
    (operations k).pull f 0 (one hy) = one hx := by
  obtain ⟨I,fin,U,V,hU,hV,aU,aV,l⟩ := compatibleCovers f hx hy
  let : LinearOrder I := LinearOrder.lift' (Fintype.equivFin I) (Fintype.equivFin I).injective
  let S : Atlas X I := ⟨U,hU,aU⟩
  let T : Atlas Y I := ⟨V,hV,aV⟩
  obtain ⟨a,v,hv,ev⟩ := oneRep (T.cover hy)
  have ha := one_rep_iff hy (cup_atlas hy T 0 0) hv ev
  subst a
  obtain ⟨z,hz,ez⟩ := pull_matches hx hy f S T l 0 _ v hv
  apply one_rep_iff hx (cup_atlas hx S 0 0) hz
  intro t
  rw [ez,ev]
  exact map_one (f.left.appLE _ _ (tuple_le f U V l t)).hom

lemma external_one (hx : Good X) (hy : Good Y) :
    external (operations k) X Y 0 (pureTensor (H X) (H Y) 0 0 (one hx) (one hy)) =
      one (.prod hx hy) := by
  erw [external_pure]
  unfold cross
  rw [pull_one (.prod hx hy) hx, pull_one (.prod hx hy) hy, cup_one (.prod hx hy)]

lemma pure_zero_span (hx : Good X) (hy : Good Y) (z : tensor (H X) (H Y) 0) :
    ∃ r : k, z = r • pureTensor (H X) (H Y) 0 0 (one hx) (one hy) := by
  let w := pureTensor (H X) (H Y) 0 0 (one hx) (one hy)
  refine DirectSum.induction_on (β := fun s : Split 0 => block (H X) (H Y) s)
    (motive := fun z => ∃ r : k, z = r • w) z ⟨0,(zero_smul k w).symm⟩ ?_ ?_
  · rintro ⟨⟨i,j⟩,h⟩ t
    change i+j = 0 at h
    obtain ⟨rfl,rfl⟩ := Nat.add_eq_zero_iff.mp h
    let F := DirectSum.lof k (Split 0) (block (H X) (H Y)) ⟨(0,0),rfl⟩
    change ∃ r : k, F t = r • w
    induction t using TensorProduct.inductionOn with
    | tmul a b =>
      obtain ⟨r,rfl⟩ := one_span hx a
      obtain ⟨s,rfl⟩ := one_span hy b
      refine ⟨r*s,?_⟩
      rw [TensorProduct.smul_tmul_smul, map_smul]
      rfl
    | add a b ha hb =>
      obtain ⟨r,hr⟩ := ha
      obtain ⟨s,hs⟩ := hb
      exact ⟨r+s,by rw [map_add,hr,hs,add_smul]⟩
  · rintro a b ⟨r,rfl⟩ ⟨s,rfl⟩
    exact ⟨r+s,(add_smul _ _ _).symm⟩

theorem external_zero (hx : Good X) (hy : Good Y) :
    Function.Bijective (external (operations k) X Y 0) := by
  constructor
  · intro x y he
    obtain ⟨r,rfl⟩ := pure_zero_span hx hy x
    obtain ⟨s,rfl⟩ := pure_zero_span hx hy y
    rw [map_smul,map_smul,external_one hx hy] at he
    rw [smul_left_injective k (one_ne (.prod hx hy)) he]
  · intro z
    obtain ⟨r,rfl⟩ := one_span (.prod hx hy) z
    exact ⟨r • pureTensor (H X) (H Y) 0 0 (one hx) (one hy),
      by rw [map_smul,external_one hx hy]⟩
end Constants

section DegreeOne
def components (hx : Good X) (hy : Good Y) :
    (H X 1 × H Y 1) →ₗ[k] tensor (H X) (H Y) 1 :=
  let l := (DirectSum.lof k (Split 1) (block (H X) (H Y)) ⟨(1,0),rfl⟩).comp
    (TensorProduct.mk k (H X 1) (H Y 0) |>.flip <| one hy)
  let r := (DirectSum.lof k (Split 1) (block (H X) (H Y)) ⟨(0,1),rfl⟩).comp
    (TensorProduct.mk k (H X 0) (H Y 1) (one hx))
  l.coprod r

lemma components_apply (hx : Good X) (hy : Good Y) (a : H X 1) (b : H Y 1) :
    components hx hy (a,b) = pureTensor (H X) (H Y) 1 0 a (one hy) +
      pureTensor (H X) (H Y) 0 1 (one hx) b := rfl

lemma external_components (hx : Good X) (hy : Good Y) (a : H X 1) (b : H Y 1) :
    external (operations k) X Y 1 (components hx hy (a,b)) =
      assemble (operations k) X Y (a,b) := by
  rw [components_apply,map_add]
  erw [external_pure,external_pure]
  unfold cross
  rw [pull_one (.prod hx hy) hy,pull_one (.prod hx hy) hx,cup_one (.prod hx hy),
    eq_of_heq (one_cup (.prod hx hy) (i := 1) ((operations k).pull (right X Y) 1 b))]
  rfl

lemma components_surj (hx : Good X) (hy : Good Y) : Function.Surjective (components hx hy) := by
  let S := LinearMap.range (components hx hy)
  intro z
  change z ∈ S
  refine tensorOne_induction (H X) (H Y) (fun w => w ∈ S)
    S.zero_mem (fun _ _ => S.add_mem) ?_ ?_ z
  · intro a b
    obtain ⟨r,rfl⟩ := one_span hy b
    have hm : pureTensor (H X) (H Y) 1 0 a (one hy) ∈ S :=
      ⟨(a,0),by simp [components_apply,pureTensor]; exact map_zero _⟩
    unfold pureTensor
    rw [TensorProduct.tmul_smul, map_smul]
    exact S.smul_mem r hm
  · intro a b
    obtain ⟨r,rfl⟩ := one_span hx a
    have hm : pureTensor (H X) (H Y) 0 1 (one hx) b ∈ S :=
      ⟨(0,b),by simp [components_apply,pureTensor]; exact map_zero _⟩
    unfold pureTensor
    rw [← TensorProduct.smul_tmul',map_smul]
    exact S.smul_mem r hm
lemma external_one_injective (hx : Good X) (hy : Good Y)
    (x : point k ⟶ X) (y : point k ⟶ Y) :
    Function.Injective (external (operations k) X Y 1) := by
  intro a b h
  obtain ⟨⟨u,v⟩,rfl⟩ := components_surj hx hy a
  obtain ⟨⟨s,t⟩,rfl⟩ := components_surj hx hy b
  rw [external_components,external_components] at h
  exact congrArg _ ((assemble_leftInverse (functorial k) hx hy x y).injective h)
end DegreeOne

theorem formula_of_positive
    (h : ∀ (k : Type u) [Field k] (X Y : SchemeOverRing k), Good X → Good Y →
      ∀ n, Function.Bijective (external (operations k) X Y (n+1))) :
    Specs.GeoVolumeTwo.StructureKunneth.formula.{u} := by
  apply formula_of_bijective
  intro k _ X Y hx hy n
  cases n with
  | zero => exact external_zero hx hy
  | succ n => exact h k X Y hx hy n

end GeoVolumeTwo.StructureKunneth

namespace GeoVolumeTwo.StructureKunneth.Grid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {k : Type u} [Field k]
open scoped DirectSum TensorProduct

section Differential
-- Folding a nonnegatively graded complex into one differential module.
structure Diff (k : Type u) [Field k] where
  V : ModuleCat.{u} k
  d : V →ₗ[k] V
  sq (x : V) : d (d x) = 0

structure SignedDiff (k : Type u) [Field k] extends Diff k where
  s : V →ₗ[k] V
  inv (x : V) : s (s x) = x
  anti (x : V) : d (s x) = -s (d x)

variable {A B : Diff k}

structure Map (A B : Diff k) where
  f : A.V →ₗ[k] B.V
  comm (x : A.V) : B.d (f x) = f (A.d x)

namespace Map

def onto (f : Map A B) : Prop :=
  ∀ y, B.d y = 0 → ∃ x z, A.d x = 0 ∧ y = f.f x + B.d z
def faithful (f : Map A B) : Prop :=
  ∀ x, A.d x = 0 → ∀ z, f.f x = B.d z → ∃ w, A.d w = x
def Quasi (f : Map A B) : Prop := f.onto ∧ f.faithful

end Map

variable {R S T : ModuleCat.{u} k}

/-- Representatives of a cohomology basis, in a basis-independent form. -/
structure Model (R : ModuleCat.{u} k) (A : Diff k) where
  i : R →ₗ[k] A.V
  closed (a) : A.d (i a) = 0
  spans (x) : A.d x = 0 → ∃ a y, x = i a + A.d y
  independent (a y) : i a = A.d y → a = 0

structure Decomp {R : ModuleCat.{u} k} {A : Diff k} (m : Model R A) where
  p : A.V →ₗ[k] R
  h : A.V →ₗ[k] A.V
  pi (a) : p (m.i a) = a
  pd (x) : p (A.d x) = 0
  homotopy (x) : A.d (h x) + h (A.d x) = x - m.i (p x)

lemma Model.decomp (m : Model R A) : Nonempty (Decomp m) := by
  let K := LinearMap.ker A.d
  let q : (R × A.V) →ₗ[k] K := (m.i.coprod A.d).codRestrict K (by
    rintro ⟨a,x⟩
    change A.d (m.i a + A.d x) = 0
    rw [map_add,m.closed,A.sq,add_zero])
  have hq : Function.Surjective q := by
    intro x
    obtain ⟨a,y,h⟩ := m.spans x x.property
    exact ⟨(a,y),Subtype.ext h.symm⟩
  obtain ⟨g,hg⟩ := q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hq)
  obtain ⟨u,hu⟩ := g.exists_extend
  let p := (LinearMap.fst k R A.V).comp u
  let h := (LinearMap.snd k R A.V).comp u
  have eq (x) (hx : A.d x = 0) : m.i (p x) + A.d (h x) = x := by
    let z : K := ⟨x,hx⟩
    have e : q (u x) = z := by
      change q ((u.comp K.subtype) z) = z
      rw [hu]; exact DFunLike.congr_fun hg z
    exact congrArg Subtype.val e
  have pd (x) : p (A.d x) = 0 := by
    apply m.independent _ (x - h (A.d x))
    rw [map_sub,eq_sub_iff_add_eq,eq _ (A.sq _)]
  have pi (a) : p (m.i a) = a := by
    apply sub_eq_zero.mp
    apply m.independent _ (-h (m.i a))
    rw [map_sub,map_neg,sub_eq_iff_eq_add, add_comm]
    exact eq_sub_of_add_eq (eq _ (m.closed _)) |>.trans (by rw [sub_eq_add_neg])
  let P : A.V →ₗ[k] A.V := LinearMap.id - h.comp A.d
  refine ⟨⟨p.comp P,h.comp P,?_,?_,?_⟩⟩
  · intro a
    simp [P, m.closed,pi]
  · intro x
    simp [P,A.sq,pd]
  · intro x
    have hc : A.d (P x) = 0 := by
      have e := eq _ (A.sq x)
      rw [pd,map_zero,zero_add] at e
      change A.d (x - h (A.d x)) = 0
      rw [map_sub,e,sub_self]
    simp only [LinearMap.comp_apply]
    have hp : P (A.d x) = A.d x := by simp [P,A.sq]
    rw [hp,eq_sub_iff_add_eq,add_right_comm,add_comm (A.d _),eq _ hc]
    exact sub_add_cancel _ _

abbrev prodDiff (A : SignedDiff k) (B : Diff k) : Diff k where
  V := ModuleCat.of k (A.V ⊗[k] B.V)
  d := TensorProduct.map A.d LinearMap.id + TensorProduct.map A.s B.d
  sq := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul a b =>
      simp only [LinearMap.add_apply, TensorProduct.map_tmul, LinearMap.id_apply,
        map_add,A.sq,B.sq,A.anti,TensorProduct.zero_tmul,TensorProduct.tmul_zero,
        TensorProduct.neg_tmul]
      abel
    | add x y hx hy => rw [map_add,map_add,hx,hy,add_zero]

lemma prod_d (A : SignedDiff k) (B : Diff k) (a : A.V) (b : B.V) :
    (prodDiff A B).d (a ⊗ₜ[k] b) = A.d a ⊗ₜ[k] b + A.s a ⊗ₜ[k] B.d b := rfl

variable {E : SignedDiff k}
def Model.prod (m : Model R E.toDiff) (n : Model S B) :
    Model (ModuleCat.of k (R ⊗[k] S)) (prodDiff E B) := by
  let a := m.decomp.some
  let b := n.decomp.some
  let i := TensorProduct.map m.i n.i
  let p := TensorProduct.map a.p b.p
  let h := TensorProduct.map E.s b.h + TensorProduct.map a.h (n.i.comp b.p)
  have hp (x : E.V ⊗[k] B.V) : p ((prodDiff E B).d x) = 0 := by
    induction x using TensorProduct.inductionOn with
    | tmul x y => simp [p,a.pd,b.pd]
    | add x y hx hy => rw [map_add,map_add,hx,hy,add_zero]
  have ht (x : E.V ⊗[k] B.V) : (prodDiff E B).d (h x) + h ((prodDiff E B).d x) =
      x - i (p x) := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy =>
      simp only [map_add] at *
      rw [add_add_add_comm,hx,hy]
      abel
    | tmul x y =>
      have ax := a.homotopy x
      have by' := b.homotopy y
      have ax := eq_sub_of_add_eq ax
      have by' := eq_sub_of_add_eq by'
      simp only [h,i,p,LinearMap.add_apply,TensorProduct.map_tmul,LinearMap.comp_apply,
        map_add,LinearMap.id_apply,E.anti,E.inv,n.closed,b.pd,map_zero, TensorProduct.tmul_zero,
        TensorProduct.neg_tmul,ax,by', TensorProduct.sub_tmul, TensorProduct.tmul_sub]
      abel
  refine ⟨i,?_,?_,?_⟩
  · intro x
    induction x using TensorProduct.inductionOn with
    | tmul x y => rw [show i (x ⊗ₜ[k] y) = m.i x ⊗ₜ[k] n.i y from rfl,prod_d,m.closed,n.closed]; simp
    | add x y hx hy => rw [map_add,map_add,hx,hy,add_zero]
  · intro x hx
    have hh := ht x
    rw [hx,map_zero,add_zero] at hh
    exact ⟨p x,h x,by rw [hh, add_comm,sub_add_cancel]⟩
  · intro x y he
    have hi : p (i x) = x := by
      clear he
      induction x using TensorProduct.inductionOn with
      | tmul x y => simp [p,i,a.pi,b.pi]
      | add x y hx hy => rw [map_add,map_add,hx,hy]
    exact hi.symm.trans ((congrArg p he).trans (hp y))

lemma Model.quasi_iff (m : Model R A) (n : Model S B) (f : Map A B)
    (F : R →ₗ[k] S) (hf : ∀ a, ∃ z, f.f (m.i a) = n.i (F a) + B.d z) :
    f.Quasi ↔ Function.Bijective F := by
  constructor
  · rintro ⟨s,i⟩
    constructor
    · apply (injective_iff_map_eq_zero F).mpr
      intro a ha
      obtain ⟨z,hz⟩ := hf a
      rw [ha,map_zero,zero_add] at hz
      obtain ⟨y,hy⟩ := i _ (m.closed a) _ hz
      exact m.independent _ _ hy.symm
    · intro b
      obtain ⟨x,y,hx,hy⟩ := s _ (n.closed b)
      obtain ⟨a,w,rfl⟩ := m.spans _ hx
      obtain ⟨z,hz⟩ := hf a
      refine ⟨a,sub_eq_zero.mp (n.independent _ (-(z + f.f w + y)) ?_)⟩
      rw [map_sub,hy,map_add,hz,← f.comm,map_neg,map_add,map_add]
      abel
  · rintro ⟨i,s⟩
    constructor
    · intro y hy
      obtain ⟨b,w,rfl⟩ := n.spans y hy
      obtain ⟨a,rfl⟩ := s b
      obtain ⟨z,hz⟩ := hf a
      exact ⟨_,w-z,m.closed a,by rw [hz,map_sub]; abel⟩
    · intro x hx y hy
      obtain ⟨a,w,rfl⟩ := m.spans x hx
      obtain ⟨z,hz⟩ := hf a
      rw [map_add,hz,← f.comm] at hy
      have ha : a = 0 := by
        apply i
        rw [map_zero]
        apply n.independent _ (y - f.f w - z)
        rw [map_sub,map_sub,← hy]; abel
      exact ⟨w,by rw [ha,map_zero,zero_add]⟩

end Differential
section Folding
abbrev SumV (R : ℕ → ModuleCat.{u} k) := ⨁ i, R i
abbrev inc (R : ℕ → ModuleCat.{u} k) (i : ℕ) : R i →ₗ[k] SumV R :=
  DirectSum.lof k ℕ (fun j => R j) i
abbrev pr (R : ℕ → ModuleCat.{u} k) (i : ℕ) : SumV R →ₗ[k] R i :=
  DirectSum.component k ℕ (fun j => R j) i

variable (K : CochainComplex (ModuleCat.{u} k) ℕ)

abbrev delta := KunnethAW.δ K

lemma delta_inc (i : ℕ) (a : K.X i) :
    delta K (inc K.X i a) = inc K.X (i+1) (K.d i (i+1) a) :=
  KunnethAW.δ_inc K i a

lemma delta_pr (x : SumV K.X) (i : ℕ) :
    pr K.X (i+1) (delta K x) = K.d i (i+1) (pr K.X i x) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | of j a =>
    change pr K.X (i+1) (delta K (inc K.X j a)) = K.d i (i+1) (pr K.X i (inc K.X j a))
    rw [delta_inc]
    by_cases h : j = i
    · subst j; simp [pr,inc,DirectSum.component.lof_self]
    · simp [pr,inc,DirectSum.component.of,h]

lemma delta_zero (x : SumV K.X) : pr K.X 0 (delta K x) = 0 := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy,add_zero]
  | of j a =>
    change pr K.X 0 (delta K (inc K.X j a)) = 0
    rw [delta_inc]; simp [pr,inc,DirectSum.component.of]

abbrev parity := KunnethAW.ε K

lemma parity_inc (i : ℕ) (a : K.X i) :
    parity K (inc K.X i a) = (-1 : k)^i • inc K.X i a :=
  KunnethAW.ε_inc K i a

abbrev fold : SignedDiff k where
  V := ModuleCat.of k (SumV K.X)
  d := delta K
  s := parity K
  sq := KunnethAWQuasi.square K
  inv := by
    intro x
    induction x using DirectSum.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add,map_add,hx,hy]
    | of i a =>
      change parity K (parity K (inc K.X i a)) = inc K.X i a
      rw [parity_inc,map_smul,parity_inc,smul_smul,← mul_pow,neg_mul_neg,one_mul,one_pow,one_smul]
  anti := KunnethAWQuasi.anti K

lemma lift_closed (i : ℕ) (x : K.X i) (hx : K.d i (i+1) x = 0) :
    ∃ z, K.iCycles i z = x := by
  have h : (K.sc i).g.hom x = 0 := by
    change K.d i ((ComplexShape.up ℕ).next i) x = 0
    rwa [(ComplexShape.up ℕ).next_eq' (show (ComplexShape.up ℕ).Rel i (i+1) from rfl)]
  let y : LinearMap.ker (K.sc i).g.hom := ⟨x,h⟩
  exact ⟨(K.sc i).moduleCatCyclesIso.inv y, DFunLike.congr_fun
    (congrArg (fun f => f.hom) (K.sc i).moduleCatCyclesIso_inv_iCycles) y⟩

lemma boundary_inc (i : ℕ) (z : K.cycles i) :
    K.homologyπ i z = 0 ↔ ∃ w, delta K w = inc K.X i (K.iCycles i z) := by
  have e : K.homologyι i (K.homologyπ i z) = K.pOpcycles i (K.iCycles i z) :=
    DFunLike.congr_fun (congrArg (fun f => f.hom) (K.homology_π_ι i)) z
  constructor
  · intro h
    rw [h,map_zero] at e
    obtain ⟨w,hw⟩ := ((K.sc i).moduleCat_pOpcycles_eq_zero_iff _).mp e.symm
    suffices ∀ j (a : K.X j), K.d j i a = K.iCycles i z →
        ∃ w, delta K w = inc K.X i (K.iCycles i z) from this _ w hw
    intro j a ha
    by_cases hji : j+1 = i
    · subst i; exact ⟨inc K.X j a,by rw [delta_inc,ha]⟩
    · rw [K.shape j i hji] at ha
      exact ⟨0,by rw [← ha]; simp⟩
  · rintro ⟨w,hw⟩
    apply (ModuleCat.mono_iff_injective (K.homologyι i)).mp inferInstance
    rw [map_zero,e]
    have hh := congrArg (pr K.X i) hw
    rw [show pr K.X i (inc K.X i (K.iCycles i z)) = K.iCycles i z from
      DirectSum.component.lof_self ..] at hh
    rw [← hh]
    cases i with
    | zero => rw [delta_zero,map_zero]
    | succ i =>
      rw [delta_pr]
      exact DFunLike.congr_fun (congrArg (fun f => f.hom) (K.d_pOpcycles i (i+1))) _

variable {R : Gr k} (e : ∀ i, R i ≅ K.homology i)
local instance moduleProj (B : ModuleCat.{u} k) : Module.Projective k B :=
  @Module.Projective.of_free _ _ _ _ _ (Module.Free.of_divisionRing k B)
def splitEpi {A B : ModuleCat.{u} k} (f : A ⟶ B) [Epi f] : B →ₗ[k] A :=
  (f.hom.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr ((ModuleCat.epi_iff_surjective f).mp inferInstance))).choose
lemma splitEpi_apply {A B : ModuleCat.{u} k} (f : A ⟶ B) [Epi f] (x : B) :
    f (splitEpi f x) = x :=
  DFunLike.congr_fun (f.hom.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr ((ModuleCat.epi_iff_surjective f).mp inferInstance))).choose_spec x

def rep (i : ℕ) : R i →ₗ[k] K.cycles i := (splitEpi (K.homologyπ i)).comp (e i).hom.hom
lemma rep_class (i : ℕ) (a : R i) : K.homologyπ i (rep K e i a) = (e i).hom a :=
  splitEpi_apply _ _

def reps : SumV R →ₗ[k] SumV K.X :=
  DirectSum.lmap fun i => (K.iCycles i).hom.comp (rep K e i)

lemma reps_inc (i : ℕ) (a : R i) :
    reps K e (inc R i a) = inc K.X i (K.iCycles i (rep K e i a)) := by
  rw [reps,inc,DirectSum.lmap_lof]; rfl

lemma reps_match (i : ℕ) (a : R i) (z : K.cycles i) (hz : K.homologyπ i z = (e i).hom a) :
    ∃ w, inc K.X i (K.iCycles i z) = reps K e (inc R i a) + delta K w := by
  obtain ⟨w,hw⟩ := (boundary_inc K i (z - rep K e i a)).mp
    (by rw [map_sub,hz,rep_class,sub_self])
  exact ⟨w,by rw [reps_inc,hw,map_sub,map_sub,add_comm,sub_add_cancel]⟩

def foldModel : Model (ModuleCat.of k (SumV R)) (fold K).toDiff where
  i := reps K e
  closed := by
    intro x
    induction x using DirectSum.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add,map_add,hx,hy,add_zero]
    | of i a =>
      change delta K (reps K e (inc R i a)) = 0
      rw [reps_inc,delta_inc]
      have h (z) : K.d i (i+1) (K.iCycles i z) = 0 :=
        DFunLike.congr_fun (congrArg (fun f => f.hom) (K.iCycles_d i (i+1))) z
      rw [h,map_zero]
  spans := by
    classical
    intro x hx
    change delta K x = 0 at hx
    let W := (reps K e).range ⊔ (delta K).range
    suffices x ∈ W from Submodule.mem_sup.mp this |>.elim fun _ h =>
      by obtain ⟨⟨a,rfl⟩,_,⟨w,rfl⟩,hw⟩ := h; exact ⟨a,w,hw.symm⟩
    rw [← DirectSum.sum_support_of x]
    apply W.sum_mem
    intro i _
    obtain ⟨z,hz⟩ := lift_closed K i (x i) (show K.d i (i+1) (pr K.X i x) = 0 by
      rw [← delta_pr,hx,map_zero])
    obtain ⟨w,hw⟩ := reps_match K e i ((e i).inv (K.homologyπ i z)) z (by simp)
    change inc K.X i (x i) ∈ W
    rw [← hz,hw]
    exact Submodule.add_mem_sup ⟨_,rfl⟩ ⟨_,rfl⟩
  independent := by
    intro a w hw
    change reps K e a = delta K w at hw
    apply DirectSum.ext_component k
    intro i
    have h : K.iCycles i (rep K e i (a i)) = pr K.X i (delta K w) :=
      congrArg (pr K.X i) hw
    have hz : K.homologyπ i (rep K e i (a i)) = 0 := by
      apply (boundary_inc K i _).mpr
      rw [h]
      cases i with
      | zero => exact ⟨0,by rw [delta_zero,map_zero,map_zero]⟩
      | succ i => exact ⟨inc K.X i (w i),by rw [delta_inc,delta_pr]; rfl⟩
    rw [rep_class] at hz
    exact (ModuleCat.mono_iff_injective (e i).hom).mp inferInstance
      (by rw [map_zero,map_zero]; exact hz)

def splitIndex : (ℕ × ℕ) ≃ (Σ n, Split n) where
  toFun p := ⟨p.1 + p.2, p, rfl⟩
  invFun p := p.2.val
  left_inv _ := rfl
  right_inv := by rintro ⟨_,p,rfl⟩; rfl

def group (M N : Gr k) : (SumV M ⊗[k] SumV N) ≃ₗ[k] SumV (tensor M N) :=
  TensorProduct.directSum k k (fun i => M i) (fun i => N i) ≪≫ₗ
  DirectSum.lequivCongrLeft k splitIndex ≪≫ₗ
  DirectSum.sigmaLcurryEquiv (δ := fun n s => block M N (n := n) s) k

lemma group_pure (M N : Gr k) (i j : ℕ) (a : M i) (b : N j) :
    group M N (inc M i a ⊗ₜ[k] inc N j b) =
      inc (tensor M N) (i+j) (pureTensor M N i j a b) := by
  unfold group inc
  erw [LinearEquiv.trans_apply,LinearEquiv.trans_apply,TensorProduct.directSum_lof_tmul_lof,
    DirectSum.lequivCongrLeft_lof k (e := splitIndex) (i := (i,j)) (M := fun t => M t.1 ⊗[k] N t.2) (k := splitIndex (i,j)) rfl (a ⊗ₜ[k] b) (a ⊗ₜ[k] b) rfl]
  exact DirectSum.sigmaCurry_of (δ := fun n s => block M N (n := n) s)
    (splitIndex (i,j)) (a ⊗ₜ[k] b)

lemma prod_induction (M N : Gr k) (P : SumV M ⊗[k] SumV N → Prop)
    (hz : P 0) (ha : ∀ x y, P x → P y → P (x+y))
    (ht : ∀ i j a b, P (inc M i a ⊗ₜ[k] inc N j b)) :
    ∀ x, P x := by
  intro x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => exact ha _ _ hx hy
  | tmul a b =>
    induction a using DirectSum.induction_on with
    | zero => rw [TensorProduct.zero_tmul]; exact hz
    | add x y hx hy => rw [TensorProduct.add_tmul]; exact ha _ _ hx hy
    | of i x =>
      induction b using DirectSum.induction_on with
      | zero => rw [TensorProduct.tmul_zero]; exact hz
      | add x y hx hy => rw [TensorProduct.tmul_add]; exact ha _ _ hx hy
      | of j y => exact ht i j x y

variable (L J : CochainComplex (ModuleCat.{u} k) ℕ)
    {S T : Gr k} (eL : ∀ i, S i ≅ L.homology i) (eJ : ∀ i, T i ≅ J.homology i)

include e eL eJ in
lemma folded_bijective
    (f : Map (prodDiff (fold K) (fold L).toDiff) (fold J).toDiff)
    (F : ∀ n, tensor R S n →ₗ[k] T n)
    (hf : ∀ i j a b, ∃ z : J.cycles (i+j),
      J.homologyπ (i+j) z = (eJ (i+j)).hom (F (i+j) (pureTensor R S i j a b)) ∧
      f.f (inc K.X i (K.iCycles i (rep K e i a)) ⊗ₜ[k] inc L.X j (L.iCycles j (rep L eL j b))) =
        inc J.X (i+j) (J.iCycles (i+j) z))
    (hq : f.Quasi) : ∀ n, Function.Bijective (F n) := by
  let m := Model.prod (E := fold K) (foldModel K e) (foldModel L eL)
  let G := (DirectSum.lmap F).comp (group R S).toLinearMap
  have hg : Function.Bijective G := by
    apply (m.quasi_iff (foldModel J eJ) f G _).mp hq
    change ∀ x : SumV R ⊗[k] SumV S, ∃ w, f.f (m.i x) = reps J eJ (G x) + delta J w
    apply prod_induction
    · exact ⟨0,by simp⟩
    · rintro x y ⟨a,ha⟩ ⟨b,hb⟩
      exact ⟨a+b,by rw [map_add,map_add,ha,hb,map_add,map_add,map_add,add_add_add_comm]⟩
    · intro i j a b
      obtain ⟨z,hz,hf⟩ := hf i j a b
      change ∃ w, f.f (reps K e (inc R i a) ⊗ₜ[k] reps L eL (inc S j b)) =
        reps J eJ (DirectSum.lmap F (group R S (inc R i a ⊗ₜ[k] inc S j b))) + delta J w
      rw [reps_inc,reps_inc,hf,group_pure,inc,DirectSum.lmap_lof]
      exact reps_match J eJ _ _ z hz
  have h : Function.Bijective (DirectSum.lmap F) :=
    (Function.Bijective.of_comp_iff _ (group R S).bijective).mp hg
  exact fun n => ⟨(DirectSum.lmap_injective F).mp h.1 n,(DirectSum.lmap_surjective F).mp h.2 n⟩

end Folding

variable {X Y : SchemeOverRing k} {I : Type u} [LinearOrder I] [Fintype I]
    (hx : Good X) (hy : Good Y) (A : Atlas X I) (B : Atlas Y I) (W : Atlas (pair X Y) I)
    (l : ∀ i, W.opens i ≤ (left X Y).left ⁻¹ᵁ A.opens i)
    (r : ∀ i, W.opens i ≤ (right X Y).left ⁻¹ᵁ B.opens i)

def awEntry (i j : ℕ) (v : (C X A.opens).X i) (w : (C Y B.opens).X j)
    (t : Fin (i+j+1) ↪o I) :=
  (left X Y).left.appLE _ _ (tuple_le (left X Y) W.opens A.opens l t)
      (projFn X A.opens t (front i j) v) *
    (right X Y).left.appLE _ _ (tuple_le (right X Y) W.opens B.opens r t)
      (projFn Y B.opens t (back i j) w)

lemma external_grid
    (f : Map (prodDiff (fold (C X A.opens)) (fold (C Y B.opens)).toDiff)
      (fold (C (pair X Y) W.opens)).toDiff)
    (h : ∀ i j v w, ∃ z, f.f (inc (C X A.opens).X i v ⊗ₜ[k] inc (C Y B.opens).X j w) =
        inc (C (pair X Y) W.opens).X (i+j) z ∧
      ∀ t, entry (W.cover (.prod hx hy)) z t = awEntry A B W l r i j v w t)
    (hq : f.Quasi) : ∀ n, Function.Bijective (external (operations k) X Y n) := by
  apply folded_bijective (C X A.opens) (A.cover hx).e (C Y B.opens) (C (pair X Y) W.opens)
    (B.cover hy).e (W.cover (.prod hx hy)).e f _ _ hq
  intro i j a b
  let v := (C X A.opens).iCycles i (rep (C X A.opens) (A.cover hx).e i a)
  let w := (C Y B.opens).iCycles j (rep (C Y B.opens) (B.cover hy).e j b)
  have hv : Rep (A.cover hx) a v := ⟨_,rfl,rep_class _ _ _ _⟩
  have hw : Rep (B.cover hy) b w := ⟨_,rfl,rep_class _ _ _ _⟩
  obtain ⟨x,hx',ex⟩ := pull_matches (.prod hx hy) hx (left X Y) W A l i a v hv
  obtain ⟨y,hy',ey⟩ := pull_matches (.prod hx hy) hy (right X Y) W B r j b w hw
  obtain ⟨u,⟨z,hz,hπ⟩,eu⟩ := cup_atlas (.prod hx hy) W i j _ _ x y hx' hy'
  refine ⟨z,by rw [external_pure]; exact hπ,?_⟩
  obtain ⟨c,hc,ec⟩ := h i j v w
  refine hc.trans (congrArg _ ?_)
  change c = (C (pair X Y) (W.cover (.prod hx hy)).U).iCycles (i+j) z
  rw [hz]
  funext t
  exact (ec t).trans ((eu t).trans
    (congrArg₂ (· * ·) (proj_pull (l := l) ex t (front i j))
      (proj_pull (l := r) ey t (back i j)))).symm

open CategoryTheory.Limits TopologicalSpace

abbrev rect (U : X.left.Opens) (V : Y.left.Opens) : (pair X Y).left.Opens :=
  (left X Y).left ⁻¹ᵁ U ⊓ (right X Y).left ⁻¹ᵁ V

lemma affine_rect {U : X.left.Opens} {V : Y.left.Opens}
    (hu : IsAffineOpen U) (hv : IsAffineOpen V) : IsAffineOpen (rect (X := X) (Y := Y) U V) := by
  have : IsAffine (⊤ : (Spec (.of k)).Opens) := isAffineOpen_top _
  have : IsAffine U := hu
  have : IsAffine V := hv
  exact .of_isIso (Scheme.Hom.isPullback_resLE (IsPullback.of_hasPullback X.hom Y.hom)
    (show V ≤ Y.hom ⁻¹ᵁ ⊤ by simp) (show U ≤ X.hom ⁻¹ᵁ ⊤ by simp) rfl).isoPullback.hom

def Rectangular : Prop := ∀ i j, ∃ t, A.opens i ≤ A.opens t ∧ B.opens j ≤ B.opens t

lemma exists_rectangular (hx : Good X) (hy : Good Y) :
    ∃ (I : Type u) (_ : LinearOrder I) (_ : Fintype I) (A : Atlas X I) (B : Atlas Y I),
      Rectangular A B := by
  classical
  obtain ⟨U,_⟩ := existsCupCover hx
  obtain ⟨V,_⟩ := existsCupCover hy
  let J := Option U.J × Option V.J
  let : LinearOrder J := LinearOrder.lift' (Fintype.equivFin J) (Fintype.equivFin J).injective
  let a : J → X.left.Opens := fun p => p.1.elim ⊥ U.U
  let b : J → Y.left.Opens := fun p => p.2.elim ⊥ V.U
  refine ⟨J,inferInstance,inferInstance,⟨a,?_,?_⟩,⟨b,?_,?_⟩,fun i j =>
    ⟨(i.1,j.2),le_rfl,le_rfl⟩⟩
  · apply top_unique
    rw [← U.covers]
    exact iSup_le fun i => le_iSup a (some i,none)
  · rintro ⟨_|i,j⟩
    · exact isAffineOpen_bot _
    · exact U.affineOpen i
  · apply top_unique
    rw [← V.covers]
    exact iSup_le fun i => le_iSup b (none,some i)
  · rintro ⟨i,_|j⟩
    · exact isAffineOpen_bot _
    · exact V.affineOpen j

def rectangles (h : Rectangular A B) : Atlas (pair X Y) I where
  opens i := rect (X := X) (Y := Y) (A.opens i) (B.opens i)
  aff i := affine_rect (X := X) (Y := Y) (A.aff i) (B.aff i)
  top := by
    apply top_unique
    intro x _
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp
      (show (left X Y).left x ∈ ⨆ i, A.opens i by rw [A.top]; trivial)
    obtain ⟨j,hj⟩ := Opens.mem_iSup.mp
      (show (right X Y).left x ∈ ⨆ j, B.opens j by rw [B.top]; trivial)
    obtain ⟨t,ht,ht'⟩ := h i j
    exact Opens.mem_iSup.mpr ⟨t,ht hi,ht' hj⟩

def GridComparison (h : Rectangular A B) (hx : Good X) (hy : Good Y) : Prop :=
  let Z := rectangles A B h
  ∃ f : Map (prodDiff (fold (C X A.opens)) (fold (C Y B.opens)).toDiff)
      (fold (C (pair X Y) Z.opens)).toDiff,
    f.Quasi ∧ ∀ i j v w, ∃ z,
      f.f (inc (C X A.opens).X i v ⊗ₜ[k] inc (C Y B.opens).X j w) =
        inc (C (pair X Y) Z.opens).X (i+j) z ∧
      ∀ t, entry (Z.cover (.prod hx hy)) z t =
        awEntry A B Z (fun _ => inf_le_left) (fun _ => inf_le_right) i j v w t

theorem formula_of_grids
    (h : ∀ (k : Type u) [Field k] (X Y : SchemeOverRing k)
      (I : Type u) [LinearOrder I] [Fintype I] (A : Atlas X I) (B : Atlas Y I)
      (p : Rectangular A B) (hx : Good X) (hy : Good Y), GridComparison A B p hx hy) :
    Specs.GeoVolumeTwo.StructureKunneth.formula.{u} := by
  apply formula_of_bijective
  intro k _ X Y hx hy
  obtain ⟨I,o,fin,A,B,p⟩ := exists_rectangular hx hy
  obtain ⟨f,hf,he⟩ := h k X Y I A B p hx hy
  exact external_grid hx hy A B (rectangles A B p) (fun _ => inf_le_left)
    (fun _ => inf_le_right) f he hf

end GeoVolumeTwo.StructureKunneth.Grid

namespace GeoVolumeTwo.StructureKunneth.Grid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {k : Type u} [Field k]

open Opposite LinearAlgebraicGroups.Specs.OrderedCechComparison
open Specs.GeoVolumeTwo.KunnethRectSections (coeff Family Pure)
open scoped TensorProduct DirectSum

section Transport
variable {K L : CochainComplex (ModuleCat.{u} k) ℕ}
  (e : ∀ n, K.X n ≃ₗ[k] L.X n)
  (comm : ∀ n x, L.d n (n+1) (e n x) = e (n+1) (K.d n (n+1) x))

def liftEquiv : KunnethAW.total K ≃ₗ[k] KunnethAW.total L :=
  DirectSum.congrLinearEquiv (N := fun i => K.X i) (P := fun i => L.X i) e

lemma liftEquiv_inc (n : ℕ) (x : K.X n) :
    liftEquiv e (inc K.X n x) = inc L.X n (e n x) := by
  unfold liftEquiv inc
  rw [DirectSum.coe_congrLinearEquiv, DirectSum.lmap_lof]
  rfl

include comm in
lemma liftEquiv_comm (x : KunnethAW.total K) :
    delta L (liftEquiv e x) = liftEquiv e (delta K x) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | of i a =>
    change delta L (liftEquiv e (inc K.X i a)) = liftEquiv e (delta K (inc K.X i a))
    rw [liftEquiv_inc,delta_inc,comm,delta_inc,liftEquiv_inc]

variable {A : Diff k} (f : Map A (fold K).toDiff)
def transport : Map A (fold L).toDiff where
  f := (liftEquiv e).toLinearMap.comp f.f
  comm x := (liftEquiv_comm e comm (f.f x)).trans (congrArg (liftEquiv e) (f.comm x))

lemma transport_quasi (h : f.Quasi) : (transport e comm f).Quasi := by
  constructor
  · intro y hy
    obtain ⟨v,rfl⟩ := (liftEquiv e).surjective y
    have hv : delta K v = 0 := (liftEquiv e).injective
      (by rw [← liftEquiv_comm e comm,map_zero]; exact hy)
    obtain ⟨x,z,hx,hz⟩ := h.1 v hv
    refine ⟨x,liftEquiv e z,hx,?_⟩
    change liftEquiv e v = liftEquiv e (f.f x) + delta L (liftEquiv e z)
    rw [hz,map_add,liftEquiv_comm e comm]
  · intro x hx w hw
    obtain ⟨z,rfl⟩ := (liftEquiv e).surjective w
    exact h.2 x hx z ((liftEquiv e).injective
      (by rw [← liftEquiv_comm e comm]; exact hw))

end Transport

section Rectangle
variable {X Y : SchemeOverRing k} {I : Type u} [LinearOrder I] [Fintype I]
    (A : Atlas X I) (B : Atlas Y I) (h : Rectangular A B)
    (hx : Good X) (hy : Good Y)
    (e : Family X Y)

abbrev axes (A : Atlas X I) (B : Atlas Y I) := KunnethAW.pair A.opens B.opens

omit [Fintype I] in
lemma tuple_rect {n} (t : Fin (n+1) ↪o I) :
    tupleOpen (rectangles A B h).opens t =
    Specs.GeoVolumeTwo.KunnethRectSections.rect X Y
      (tupleOpen (axes A B) t).1 (tupleOpen (axes A B) t).2 := by
  rw [axes,KunnethAW.tuple_pair]
  change (⨅ i, (left X Y).left ⁻¹ᵁ A.opens (t i) ⊓ (right X Y).left ⁻¹ᵁ B.opens (t i)) =
    (left X Y).left ⁻¹ᵁ tupleOpen A.opens t ⊓ (right X Y).left ⁻¹ᵁ tupleOpen B.opens t
  rw [iInf_inf_eq, ← tupleOpen_pullback, ← tupleOpen_pullback]; rfl

include hx in
lemma affine_fst {n} (t : Fin (n+1) ↪o I) : IsAffineOpen (tupleOpen (axes A B) t).1 := by
  rw [axes,KunnethAW.tuple_pair]
  exact (A.cover hx).affine n t

include hy in
lemma affine_snd {n} (t : Fin (n+1) ↪o I) : IsAffineOpen (tupleOpen (axes A B) t).2 := by
  rw [axes,KunnethAW.tuple_pair]
  exact (B.cover hy).affine n t

abbrev boxComplex := KunnethAW.joint A.opens B.opens (coeff X) (coeff Y)
abbrev rectComplex := C (pair X Y) (rectangles A B h).opens

/-- On each tuple, the sections of its affine rectangle are the tensor of the
sections on the two intersections. -/
def termEquiv (n : ℕ) : (boxComplex A B).X n ≃ₗ[k] (rectComplex A B h).X n :=
  LinearEquiv.piCongrRight fun t : Fin (n+1) ↪o I =>
    e _ _ _ (affine_fst A B hx t) (affine_snd A B hy t) (tuple_rect A B h t)

lemma termEquiv_comm (he : Specs.GeoVolumeTwo.KunnethRectSections.Natural X Y e)
    (n : ℕ) (x : (boxComplex A B).X n) :
    (rectComplex A B h).d n (n+1) (termEquiv A B h hx hy e n x) =
      termEquiv A B h hx hy e (n+1) ((boxComplex A B).d n (n+1) x) := by
  change KunnethAW.d (rectangles A B h).opens (coeff (pair X Y)) n
      (termEquiv A B h hx hy e n x) =
    termEquiv A B h hx hy e (n+1)
      (KunnethAW.d (axes A B) (KunnethAW.box (coeff X) (coeff Y)) n x)
  rw [KunnethAW.d_eq,KunnethAW.d_eq]
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul]
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg ((-1 : k)^i.val • ·)
  funext t
  let a := i.succAboveOrderEmb
  let s := a.trans t
  exact he _ _ _ (affine_fst A B hx s) (affine_snd A B hy s) (tuple_rect A B h s)
    _ _ _ (affine_fst A B hx t) (affine_snd A B hy t) (tuple_rect A B h t)
    (tupleOpen_le (axes A B) t a).1 (tupleOpen_le (axes A B) t a).2
    (tupleOpen_le (rectangles A B h).opens t a)
    ((show term (axes A B) (KunnethAW.box (coeff X) (coeff Y)) n from x) s)

omit [Fintype I] in
lemma ev_appLE {Z : SchemeOverRing k} (f : Z ⟶ X) {i n : ℕ} (t : Fin (n+1) ↪o I)
    (a : Fin (i+1) ↪o Fin (n+1)) (x : (C X A.opens).X i)
    {U : X.left.Opens} (hu : U = tupleOpen A.opens t)
    {W : Z.left.Opens} (hw : W ≤ f.left ⁻¹ᵁ U) (hw' : W ≤ f.left ⁻¹ᵁ tupleOpen A.opens t) :
    f.left.appLE U W hw (KunnethAW.ev A.opens (coeff X) t a hu.le x) =
      f.left.appLE _ W hw' (projFn X A.opens t a x) := by
  subst U
  rfl

def awMap : Map (prodDiff (fold (C X A.opens)) (fold (C Y B.opens)).toDiff)
    (fold (boxComplex A B)).toDiff where
  f := KunnethAW.aw A.opens B.opens (coeff X) (coeff Y)
  comm x := DFunLike.congr_fun (KunnethAW.aw_comm A.opens B.opens (coeff X) (coeff Y)) x

lemma compare_pure (he : Pure X Y e) (i j : ℕ)
    (v : (C X A.opens).X i) (w : (C Y B.opens).X j) (t : Fin (i+j+1) ↪o I) :
    entry ((rectangles A B h).cover (.prod hx hy))
        (termEquiv A B h hx hy e (i+j)
          (KunnethAW.cup A.opens B.opens (coeff X) (coeff Y) (front i j) (back i j) v w)) t =
      awEntry A B (rectangles A B h) (fun _ => inf_le_left) (fun _ => inf_le_right) i j v w t := by
  let a := KunnethAW.ev A.opens (coeff X) t (front i j)
    (KunnethAW.pair_le A.opens B.opens t).1 v
  let b := KunnethAW.ev B.opens (coeff Y) t (back i j)
    (KunnethAW.pair_le A.opens B.opens t).2 w
  refine (he _ _ _ (affine_fst A B hx t) (affine_snd A B hy t) (tuple_rect A B h t) a b).trans ?_
  have l := congrArg Prod.fst (KunnethAW.tuple_pair A.opens B.opens (i+j) t)
  have r := congrArg Prod.snd (KunnethAW.tuple_pair A.opens B.opens (i+j) t)
  exact congrArg₂ (· * ·)
    (ev_appLE A (left X Y) t (front i j) v l ((tuple_rect A B h t).le.trans inf_le_left)
      (tuple_le (left X Y) (rectangles A B h).opens A.opens (fun _ => inf_le_left) t))
    (ev_appLE B (right X Y) t (back i j) w r ((tuple_rect A B h t).le.trans inf_le_right)
      (tuple_le (right X Y) (rectangles A B h).opens B.opens (fun _ => inf_le_right) t))

/-- Transport the ordered Alexander–Whitney quasi-isomorphism through the
affine section equivalences, retaining its formula on pure cochains. -/
theorem comparison : GridComparison A B h hx hy := by
  obtain ⟨e,he,hn⟩ := KunnethRectSections.comparison X Y
  let E := termEquiv A B h hx hy e
  have hc := termEquiv_comm A B h hx hy e hn
  refine ⟨transport E hc (awMap A B),transport_quasi E hc (awMap A B) ?_,?_⟩
  · exact KunnethAWQuasi.quasi A.opens B.opens (coeff X) (coeff Y) h
  · intro i j v w
    let z := KunnethAW.cup A.opens B.opens (coeff X) (coeff Y) (front i j) (back i j) v w
    refine ⟨E (i+j) z,?_,compare_pure A B h hx hy e he i j v w⟩
    have ha := KunnethAW.aw_degree A.opens B.opens (coeff X) (coeff Y)
      (p := i) (q := j) v w rfl (front i j) (back i j) (fun _ => rfl) (fun _ => rfl)
    exact (congrArg (liftEquiv E) ha).trans (liftEquiv_inc E (i+j) z)

end Rectangle
end GeoVolumeTwo.StructureKunneth.Grid

namespace GeoVolumeTwo.StructureKunneth

theorem formula : Specs.GeoVolumeTwo.StructureKunneth.formula.{u} := by
  apply Grid.formula_of_grids
  intro k _ X Y I _ _ A B h hx hy
  exact Grid.comparison A B h hx hy

end GeoVolumeTwo.StructureKunneth
