import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaAffineTests
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaPullHom
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaCechTransport
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeFlatLocus
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FiniteLocallyFreeDualTensor
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CoherentModules
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperProjectiveSpace
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.AlgebraicGeometry.Sites.Representability
import Batteries.Tactic.OpenPrivate
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.AlgebraicGeometry.AffineSpace
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaHomParam
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.CohBase
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.LineMaps

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Specs.GeoVolumeTwo.EtaHomParam
universe u
noncomputable section
namespace GeoVolumeTwo.EtaHomParam

variable {S : Scheme.{u}} {E F : (line S).left.Modules}

theorem universal (R : Representation E F) :
    ∃ a : Maps E F R.H, ∀ (T : Over S) (g : T ⟶ R.H),
      R.classify T g = specialize g a := by
  refine ⟨R.classify R.H (𝟙 _), fun T g => ?_⟩
  simpa only [Category.comp_id] using R.natural g (𝟙 _)

theorem equalizerClosed {Y H : Over S} [IsSeparated H.hom] (a b : Y ⟶ H) :
    ∃ (Z : Scheme.{u}) (j : Z ⟶ Y.left), IsClosedImmersion j ∧
      ∀ {T : Over S} (f : T ⟶ Y), f ≫ a = f ≫ b ↔ ∃ l : T.left ⟶ Z, l ≫ j = f.left := by
  let d := pullback.diagonal H.hom
  let g := pullback.lift a.left b.left ((Over.w a).trans (Over.w b).symm)
  refine ⟨pullback g d, pullback.fst g d, ?_, ?_⟩
  · unfold d
    infer_instance
  intro T f
  constructor
  · intro h
    have he : f.left ≫ a.left = f.left ≫ b.left :=
      congrArg (fun k : T ⟶ H => k.left) h
    have w : f.left ≫ g = (f.left ≫ a.left) ≫ d := by
      apply pullback.hom_ext
      · simp [g, d]
      · simp [g, d, he]
    exact ⟨pullback.lift _ _ w, pullback.lift_fst _ _ _⟩
  · rintro ⟨l, hl⟩
    have w : f.left ≫ g = (l ≫ pullback.snd g d) ≫ d := by
      rw [← hl, Category.assoc, pullback.condition, Category.assoc]
    have w₁ := congrArg (fun k => k ≫ pullback.fst H.hom H.hom) w
    have w₂ := congrArg (fun k => k ≫ pullback.snd H.hom H.hom) w
    simp only [g, d, Category.assoc, pullback.lift_fst, pullback.lift_snd,
      pullback.diagonal_fst, pullback.diagonal_snd, Category.comp_id] at w₁ w₂
    exact Over.OverMorphism.ext (w₁.trans w₂.symm)

theorem equality (R : Representation E F) : closedEquality E F := by
  intro Y a b
  have := R.affine
  obtain ⟨Z, j, hj, h⟩ := equalizerClosed ((R.classify Y).symm a) ((R.classify Y).symm b)
  refine ⟨Z, j, hj, fun {T} f => ?_⟩
  rw [← h f, ← (R.classify T).injective.eq_iff, R.natural, R.natural,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]

theorem assemble (L : localEquations E F) (R : Representation E F) :
    localEquations E F ∧ (∃ R : Representation E F, ∃ a : Maps E F R.H,
      ∀ (T : Over S) (g : T ⟶ R.H), R.classify T g = specialize g a) ∧ closedEquality E F :=
  ⟨L, ⟨R, universal R⟩, equality R⟩


open scoped AlgebraicGeometry
open AffineSpace

abbrev space (S : Scheme.{u}) (m : ℕ) : Over S :=
  Over.mk (𝔸(ULift.{u} (Fin m); S) ↘ S)

def vector {m : ℕ} (T : Over S) (x : Fin m → Γ(T.left, ⊤)) : T ⟶ space S m :=
  Over.homMk (homOfVector T.hom (fun k : ULift.{u} (Fin m) => x k.down))
    (homOfVector_over _ _)

def points (m : ℕ) (T : Over S) : (T ⟶ space S m) ≃ (Fin m → Γ(T.left, ⊤)) where
  toFun f k := f.left.appTop (coord S (ULift.up k : ULift.{u} (Fin m)))
  invFun := vector T
  left_inv f := by
    apply Over.OverMorphism.ext
    apply AffineSpace.hom_ext
    · exact (Over.w _).trans (Over.w f).symm
    · rintro ⟨k⟩
      exact homOfVector_appTop_coord _ _ _
  right_inv x := by
    funext k
    exact homOfVector_appTop_coord T.hom (fun k : ULift.{u} (Fin m) => x k.down) ⟨k⟩

lemma points_comp {m : ℕ} {T Y : Over S} (f : T ⟶ Y) (g : Y ⟶ space S m) (k : Fin m) :
    points m T (f ≫ g) k = f.left.appTop (points m Y g k) := rfl

lemma vanishing {n : ℕ} (Y : Over S) (v : Fin n → Γ(Y.left, ⊤)) :
    ∃ (Z : Over S) (j : Z ⟶ Y), IsClosedImmersion j.left ∧
      ∀ {T : Over S} (f : T ⟶ Y), (∀ k, f.left.appTop (v k) = 0) ↔
        ∃ l : T ⟶ Z, l ≫ j = f := by
  have : IsAffineHom (space S n).hom :=
    inferInstanceAs (IsAffineHom (𝔸(ULift.{u} (Fin n); S) ↘ S))
  obtain ⟨Z,j,hj,h⟩ := equalizerClosed ((points n Y).symm v) ((points n Y).symm 0)
  refine ⟨Over.mk (j ≫ Y.hom), Over.homMk j rfl, hj, fun {T} f => ?_⟩
  have he := h f
  rw [← (points n T).injective.eq_iff, funext_iff] at he
  simp only [points_comp, Equiv.apply_symm_apply, Pi.zero_apply, map_zero] at he
  rw [he]
  constructor
  · rintro ⟨l, hl⟩
    exact ⟨Over.homMk l (by change l ≫ j ≫ Y.hom = T.hom; rw [← Category.assoc, hl, Over.w]),
      Over.OverMorphism.ext hl⟩
  · rintro ⟨l, rfl⟩
    exact ⟨l.left, rfl⟩


variable {m n : ℕ}

def rows (d : Fin n → Fin m → Γ(S, ⊤)) (T : Over S)
    (x : Fin m → Γ(T.left, ⊤)) (j : Fin n) :=
  ∑ k, T.hom.appTop (d j k) * x k

lemma rows_comp (d : Fin n → Fin m → Γ(S, ⊤)) {A B : Over S} (f : A ⟶ B)
    (g : B ⟶ space S m) (j : Fin n) :
    f.left.appTop (rows d B (points m B g) j) = rows d A (points m A (f ≫ g)) j := by
  simp only [rows, map_sum, map_mul, points_comp]
  apply Finset.sum_congr rfl
  intro k _
  have e : f.left.appTop (B.hom.appTop (d j k)) = A.hom.appTop (d j k) := by
    change (f.left ≫ B.hom).appTop (d j k) = _
    rw [Over.w]
  rw [e]

abbrev Solution (d : Fin n → Fin m → Γ(S, ⊤)) (T : Over S) :=
  {x : Fin m → Γ(T.left, ⊤) // ∀ j, rows d T x j = 0}

theorem matrixScheme (d : Fin n → Fin m → Γ(S, ⊤)) :
    ∃ H : Over S, IsAffineHom H.hom ∧
      ∃ e : ∀ T : Over S, (T ⟶ H) ≃ Solution d T,
        ∀ {A B : Over S} (f : A ⟶ B) (g : B ⟶ H) k,
          (e A (f ≫ g)).val k = f.left.appTop ((e B g).val k) := by
  let Y := space S m
  obtain ⟨H,j,hj,h⟩ := vanishing Y (rows d Y (points m Y (𝟙 Y)))
  have factor {T : Over S} (f : T ⟶ Y) :
      (∀ k, rows d T (points m T f) k = 0) ↔ ∃ l : T ⟶ H, l ≫ j = f := by
    simpa only [rows_comp, Category.comp_id] using h f
  let ev (T : Over S) (l : T ⟶ H) : Solution d T :=
    ⟨points m T (l ≫ j), (factor _).mpr ⟨l, rfl⟩⟩
  have bij (T : Over S) : Function.Bijective (ev T) := by
    constructor
    · intro a b hab
      have e : a ≫ j = b ≫ j := (points m T).injective (congrArg Subtype.val hab)
      apply Over.OverMorphism.ext
      apply (cancel_mono j.left).mp
      exact congrArg (fun f : T ⟶ Y => f.left) e
    · rintro ⟨x,hx⟩
      obtain ⟨l,hl⟩ := (factor ((points m T).symm x)).mp (by
        rw [Equiv.apply_symm_apply]
        exact hx)
      refine ⟨l, Subtype.ext ?_⟩
      change points m T (l ≫ j) = x
      rw [hl, Equiv.apply_symm_apply]
  refine ⟨H, ?_, fun T => Equiv.ofBijective _ (bij T), ?_⟩
  · have : IsAffineHom Y.hom :=
      inferInstanceAs (IsAffineHom (𝔸(ULift.{u} (Fin m); S) ↘ S))
    rw [← Over.w j]
    infer_instance
  · intro A B f g k
    change points m A ((f ≫ g) ≫ j) k = _
    rw [Category.assoc]
    rfl

theorem chart {U : Scheme.{u}} {i : U ⟶ S} (D : Equations E F i) :
    ∃ H : Over U, IsAffineHom H.hom ∧
      ∃ e : ∀ T : Over U, (T ⟶ H) ≃ Maps E F ((Over.map i).obj T),
        ∀ {A B : Over U} (f : A ⟶ B) (g : B ⟶ H),
          e A (f ≫ g) = specialize ((Over.map i).map f) (e B g) := by
  obtain ⟨H,hH,e,he⟩ := matrixScheme D.d
  refine ⟨H,hH, fun T => (e T).trans (D.coords T).symm, ?_⟩
  intro A B f g
  apply (D.coords A).injective
  apply Subtype.ext
  funext k
  rw [D.natural]
  refine (congrArg (fun x => x.val k) ((D.coords A).apply_symm_apply (e A (f ≫ g)))).trans ?_
  refine (he f g k).trans ?_
  exact congrArg (fun x => f.left.appTop (x.val k)) ((D.coords B).apply_symm_apply (e B g)).symm

open SchemeFoundations.PerfectComplex
open Specs.SchemeFoundations.ProperPerfectCohomologyModel
open Specs.SchemeFoundations.CoherentBaseChange
open LinearAlgebraicGroups.Specs.OrderedCechComparison

set_option backward.isDefEq.respectTransparency false in
def kernelAtZero {R : Type u} [CommRing R] (L : Cochain R) (h : IsZero (L.X (-1))) :
    L.homology 0 ≅ ModuleCat.of R (LinearMap.ker (L.d 0 1).hom) := by
  have hf : (L.sc' (-1) 0 1).f = 0 := h.eq_of_src _ _
  exact L.homologyIsoSc' (-1) 0 1
    ((ComplexShape.up ℤ).prev_eq' (show (-1 : ℤ) + 1 = 0 by decide))
    ((ComplexShape.up ℤ).next_eq' (show (0 : ℤ) + 1 = 1 by decide)) ≪≫
    (ShortComplex.LeftHomologyData.ofIsLimitKernelFork (L.sc' (-1) 0 1) hf _
      (ModuleCat.kernelIsLimit _)).homologyIso

variable {A : CommRingCat.{u}} {X : Scheme.{u}}

set_option backward.isDefEq.respectTransparency false in
theorem negativeExact {p : X ⟶ Spec A} {M : X.Modules} {K : Cochain (↑A)}
    (hm : HasPerfectModel p M K) {B : CommRingCat.{u}} (φ : A ⟶ B) (j : ℤ) (hj : j < 0) :
    (SchemeFoundations.PerfectComplex.baseChange φ.hom K).ExactAt j := by
  obtain ⟨k,U,_,_,f,_,hf,_⟩ := hm
  have := hf φ
  apply (exactAt_iff_of_quasiIsoAt ((extendComplex φ).map f) j).mpr
  apply ShortComplex.exact_of_isZero_X₂
  apply (extension φ).map_isZero
  exact (cechNat p U M).isZero_extend_X
    intEmbedding j ((ComplexShape.notMem_range_embeddingUpIntGE_iff 0 j).2 hj)

set_option backward.isDefEq.respectTransparency false in
theorem localKernel [IsNoetherianRing A] (p : X ⟶ Spec A) [IsProper p] (M : X.Modules)
    (hM : IsCoherent M) (hflat : RelativelyFlat p M) (s : PrimeSpectrum A) :
    ∃ c : A, c ∉ s.asIdeal ∧
      ∀ {B : CommRingCat.{u}} (φ : A ⟶ B), IsUnit (φ c) →
        ∃ L : Cochain (↑B), BoundedFiniteProjective L ∧
          ∀ {D : CommRingCat.{u}} (ψ : B ⟶ D) (T : BaseExtension p (φ ≫ ψ)),
            Nonempty (ModuleCat.of D (LinearMap.ker (((extendComplex ψ).obj L).d 0 1).hom) ≅
              (baseCohomology T.structureMap ⊤ 0).obj (T.coefficient M)) := by
  obtain ⟨K,hK,hm,ht⟩ := CohBase.tower p M hM hflat
  obtain ⟨c,hc,h⟩ := CohBase.restrictDegrees K hK s
  refine ⟨c,hc,?_⟩
  intro B φ hu
  obtain ⟨L,hL,hz,i,r,hir,⟨hr⟩⟩ := h φ.hom hu
  have z : IsZero (L.X (-1)) := hz _ (negativeExact hm
    (CommRingCat.ofHom (algebraMap A s.asIdeal.ResidueField)) _ (by decide))
  let e : HomotopyEquiv L ((extendComplex φ).obj K) :=
    ⟨i,r,Homotopy.ofEq hir,hr⟩
  refine ⟨L,hL,?_⟩
  intro D ψ T
  obtain ⟨a⟩ := (ht φ).2 ψ T 0
  exact ⟨(kernelAtZero ((extendComplex ψ).obj L) ((extension ψ).map_isZero z)).symm ≪≫
    ((extension ψ).mapHomotopyEquiv e).toHomologyIso 0 ≪≫ a⟩


open HomologicalComplex

/- One map over the neighbourhood works on all further affine tests.
Keeping the Čech comparisons makes the geometric pullback maps accessible. -/
set_option backward.isDefEq.respectTransparency false in
theorem localCechModel [IsNoetherianRing A] (p : X ⟶ Spec A) [IsProper p] (M : X.Modules)
    (hM : IsCoherent M) (hflat : RelativelyFlat p M) (s : PrimeSpectrum A) :
    ∃ c : A, c ∉ s.asIdeal ∧
      ∀ {B : CommRingCat.{u}} (φ : A ⟶ B), IsUnit (φ c) →
        ∃ (L : Cochain (↑B)) (k : ℕ) (U : ULift.{u} (Fin k) → X.Opens),
          BoundedFiniteProjective L ∧ IsZero (L.X (-1)) ∧
          (⨆ j, U j) = ⊤ ∧ (∀ j, IsAffineOpen (U j)) ∧
          ∃ (t : TensorComparisons p M U)
            (a : L ⟶ (extendComplex φ).obj (groundCech p U M).obj),
            TensorComparisonsNatural p M U t ∧
            ∀ {D : CommRingCat.{u}} (ψ : B ⟶ D) (T : BaseExtension p (φ ≫ ψ)),
              QuasiIso ((extendComplex ψ).map a ≫
                (extendComplexComp φ ψ).inv.app _ ≫ (t T).hom) := by
  obtain ⟨K,hK,hm,_⟩ := CohBase.tower p M hM hflat
  obtain ⟨c,hc,h⟩ := CohBase.restrictDegrees K hK s
  refine ⟨c,hc,?_⟩
  intro B φ hu
  obtain ⟨L,hL,hz,i,r,hir,⟨hr⟩⟩ := h φ.hom hu
  have z : IsZero (L.X (-1)) := hz _ (negativeExact hm
    (CommRingCat.ofHom (algebraMap A s.asIdeal.ResidueField)) _ (by decide))
  let e : HomotopyEquiv L ((extendComplex φ).obj K) :=
    ⟨i,r,Homotopy.ofEq hir,hr⟩
  obtain ⟨k,U,hU,hA,f,_,hf,_,_,t,_,ht⟩ := hm
  refine ⟨L,k,U,hL,z,hU,hA,t,e.hom ≫ (extendComplex φ).map f,ht,?_⟩
  intro D ψ T
  have hi : QuasiIso ((extendComplex ψ).map e.hom) :=
    ((extension ψ).mapHomotopyEquiv e).quasiIso_hom
  have hq := hf (φ ≫ ψ)
  rw [Functor.map_comp, Category.assoc, ← Category.assoc _ _ (t T).hom]
  have hn := (extendComplexComp φ ψ).inv.naturality f
  simp only [Functor.comp_map] at hn
  rw [hn]
  infer_instance

section
variable {R : Type u} [CommRing R] {L K : Cochain R}

def onKernel (a : L ⟶ K) :
    (L.d 0 1).hom.ker →ₗ[R] (K.d 0 1).hom.ker :=
  ((a.f 0).hom.comp (L.d 0 1).hom.ker.subtype).codRestrict _ (by
    intro x
    change K.d 0 1 (a.f 0 x.val) = 0
    have e := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (a.comm 0 1)) x.val
    exact e.trans ((congrArg (fun z => a.f 1 z) x.property).trans (map_zero _)))

set_option backward.isDefEq.respectTransparency false in
theorem bijective_onKernel (a : L ⟶ K) (ha : QuasiIso a)
    (hL : IsZero (L.X (-1))) (hK : IsZero (K.X (-1))) :
    Function.Bijective (onKernel a) := by
  let b := (shortComplexFunctor' (ModuleCat.{u} R) (.up ℤ) (-1) 0 1).map a
  have h : ShortComplex.QuasiIso b :=
    (quasiIsoAt_iff' a (-1) 0 1
      ((ComplexShape.up ℤ).prev_eq' (show (-1 : ℤ) + 1 = 0 by decide))
      ((ComplexShape.up ℤ).next_eq' (show (0 : ℤ) + 1 = 1 by decide))).mp inferInstance
  have hf : (L.sc' (-1) 0 1).f = 0 := hL.eq_of_src _ _
  have hg : (K.sc' (-1) 0 1).f = 0 := hK.eq_of_src _ _
  let γ := ShortComplex.LeftHomologyMapData.ofIsLimitKernelFork b
    hf _ (ModuleCat.kernelIsLimit _) hg _ (ModuleCat.kernelIsLimit _)
    (ModuleCat.ofHom (onKernel a)) (by ext x; rfl)
  have hi : IsIso (ModuleCat.ofHom (onKernel a)) := γ.quasiIso_iff.mp h
  exact (ConcreteCategory.isIso_iff_bijective _).mp hi

end

section
open TensorProduct
variable {R M N : Type u} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

structure Frame (R M : Type u) [CommRing R] [AddCommGroup M] [Module R M] where
  rank : ℕ
  inc : M →ₗ[R] (Fin rank → R)
  proj : (Fin rank → R) →ₗ[R] M
  split : proj ∘ₗ inc = LinearMap.id

theorem frame_exists [Module.Finite R M] [Module.Projective R M] : Nonempty (Frame R M) := by
  obtain ⟨r,p,hp⟩ := Module.Finite.exists_fin' R M
  obtain ⟨i,hi⟩ := (Module.Projective.iff_split_of_projective p hp).mp inferInstance
  exact ⟨⟨r,i,p,hi⟩⟩

variable (B : Type u) [CommRing B] [Algebra R B]
abbrev vectors (R B : Type u) [CommRing R] [CommRing B] [Algebra R B] (m : ℕ) :=
  piScalarRight R B B (Fin m)

def coefficients (d : (Fin m → R) →ₗ[R] (Fin n → R)) (j : Fin n) (k : Fin m) :=
  d (Pi.single k 1) j

lemma matrix_eval (d : (Fin m → R) →ₗ[R] (Fin n → R)) (x : Fin m → B) (j : Fin n) :
    vectors R B n (d.baseChange B ((vectors R B m).symm x)) j =
      ∑ k, algebraMap R B (coefficients d j k) * x k := by
  have hx : (∑ k, Pi.single k (x k)) = x := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  conv => lhs; rw [← hx]
  simp only [map_sum, Finset.sum_apply, vectors, piScalarRight_symm_single,
    LinearMap.baseChange_tmul, piScalarRight_apply, piScalarRightHom_tmul,
    Algebra.smul_def, coefficients]

variable (P : Frame R M) (Q : Frame R N) (d : M →ₗ[R] N)

def equationsMatrix : Fin (P.rank + Q.rank) → Fin P.rank → R :=
  Fin.addCases (coefficients (LinearMap.id - P.inc ∘ₗ P.proj))
    (coefficients (Q.inc ∘ₗ d ∘ₗ P.proj))

lemma Frame.retract (x : B ⊗[R] M) : P.proj.baseChange B (P.inc.baseChange B x) = x := by
  rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, P.split, LinearMap.baseChange_id]
  rfl

def Frame.read (x : B ⊗[R] M) := vectors R B P.rank (P.inc.baseChange B x)
def Frame.write (x : Fin P.rank → B) := P.proj.baseChange B ((vectors R B P.rank).symm x)

lemma Frame.write_read (x : B ⊗[R] M) : P.write B (P.read B x) = x := by
  unfold Frame.read Frame.write
  rw [LinearEquiv.symm_apply_apply, Frame.retract B P]

lemma matrix_zero (a : (Fin m → R) →ₗ[R] (Fin n → R)) (x : Fin m → B) :
    (∀ j, ∑ k, algebraMap R B (coefficients a j k) * x k = 0) ↔
    a.baseChange B ((vectors R B m).symm x) = 0 := by
  simp_rw [← matrix_eval]
  exact (funext_iff (f := vectors R B n (a.baseChange B ((vectors R B m).symm x)))
    (g := 0)).symm.trans (map_eq_zero_iff _ (vectors R B n).injective)

lemma Frame.inc_injective : Function.Injective (P.inc.baseChange B) :=
  Function.LeftInverse.injective (g := P.proj.baseChange B) (Frame.retract B P)

lemma equations_iff (x : Fin P.rank → B) :
    (∀ j, ∑ k, algebraMap R B (equationsMatrix P Q d j k) * x k = 0) ↔
      P.read B (P.write B x) = x ∧ d.baseChange B (P.write B x) = 0 := by
  let a := (LinearMap.id - P.inc ∘ₗ P.proj)
  let b := Q.inc ∘ₗ d ∘ₗ P.proj
  have h : (∀ j, ∑ k, algebraMap R B (equationsMatrix P Q d j k) * x k = 0) ↔
      (∀ j, ∑ k, algebraMap R B (coefficients a j k) * x k = 0) ∧
      (∀ j, ∑ k, algebraMap R B (coefficients b j k) * x k = 0) := by
    constructor
    · intro he
      exact ⟨fun j => by simpa [equationsMatrix, a] using he (Fin.castAdd Q.rank j),
        fun j => by simpa [equationsMatrix, b] using he (Fin.natAdd P.rank j)⟩
    · rintro ⟨ha,hb⟩ j
      cases j using Fin.addCases with
      | left j => simpa [equationsMatrix,a] using ha j
      | right j => simpa [equationsMatrix,b] using hb j
  rw [h, matrix_zero, matrix_zero]
  simp only [a, b, LinearMap.baseChange_sub, LinearMap.baseChange_id,
    LinearMap.baseChange_comp, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
    sub_eq_zero, map_eq_zero_iff _ (Frame.inc_injective B Q)]
  exact and_congr (eq_comm.trans (LinearEquiv.eq_symm_apply _)) Iff.rfl

def kernelCoordinates :
    (d.baseChange B).ker ≃
      {x : Fin P.rank → B // ∀ j, ∑ k, algebraMap R B (equationsMatrix P Q d j k) * x k = 0} where
  toFun y := ⟨P.read B y.val, (equations_iff B P Q d _).mpr (by
    rw [Frame.write_read B P]
    exact ⟨rfl, y.property⟩)⟩
  invFun x := ⟨P.write B x.val, ((equations_iff B P Q d _).mp x.property).2⟩
  left_inv y := Subtype.ext (Frame.write_read B P _)
  right_inv x := Subtype.ext ((equations_iff B P Q d _).mp x.property).1

lemma kernelCoordinates_add (x y : (d.baseChange B).ker) :
    (kernelCoordinates B P Q d (x + y)).val =
      (kernelCoordinates B P Q d x).val + (kernelCoordinates B P Q d y).val := by
  change P.read B (x.val + y.val) = P.read B x.val + P.read B y.val
  unfold Frame.read
  rw [map_add, map_add]

lemma kernelCoordinates_scale (r : B) (x : (d.baseChange B).ker) :
    (kernelCoordinates B P Q d (r • x)).val = r • (kernelCoordinates B P Q d x).val := by
  change P.read B (r • x.val) = r • P.read B x.val
  unfold Frame.read
  rw [map_smul, map_smul]

variable {B} {D : Type u} [CommRing D] [Algebra R D]

lemma Frame.read_map (f : B →ₐ[R] D) (x : B ⊗[R] M) (k : Fin P.rank) :
    P.read D (TensorProduct.map f.toLinearMap LinearMap.id x) k = f (P.read B x k) := by
  induction x using TensorProduct.inductionOn with
  | tmul b y => simp [Frame.read, vectors]
  | add x y hx hy =>
    unfold Frame.read at *
    simp only [map_add, Pi.add_apply, hx, hy]

end

/-- On an affine neighbourhood the same matrix describes H⁰ on every
affine test. The equivalences here are pointwise. -/
theorem localCohomologyMatrix [IsNoetherianRing A] (p : X ⟶ Spec A) [IsProper p] (M : X.Modules)
    (hM : IsCoherent M) (hflat : RelativelyFlat p M) (s : PrimeSpectrum A) :
    ∃ c : A, c ∉ s.asIdeal ∧
      ∀ {B : CommRingCat.{u}} (φ : A ⟶ B), IsUnit (φ c) →
        ∃ (m n : ℕ) (d : Fin n → Fin m → B),
          ∀ {D : CommRingCat.{u}} (ψ : B ⟶ D) (T : BaseExtension p (φ ≫ ψ)),
            Nonempty (↥((baseCohomology T.structureMap ⊤ 0).obj (T.coefficient M)) ≃
              {x : Fin m → D // ∀ j, ∑ k, ψ (d j k) * x k = 0}) := by
  obtain ⟨c,hc,h⟩ := localKernel p M hM hflat s
  refine ⟨c,hc,?_⟩
  intro B φ hu
  obtain ⟨L,hL,hK⟩ := h φ hu
  have := (hL.2 0).1
  have := (hL.2 0).2
  have := (hL.2 1).1
  have := (hL.2 1).2
  obtain ⟨P⟩ := frame_exists (R := ↑B) (M := ↑(L.X 0))
  obtain ⟨Q⟩ := frame_exists (R := ↑B) (M := ↑(L.X 1))
  refine ⟨P.rank, P.rank + Q.rank, equationsMatrix P Q (L.d 0 1).hom, ?_⟩
  intro D ψ T
  let := ψ.hom.toAlgebra
  obtain ⟨e⟩ := hK ψ T
  exact ⟨e.symm.toLinearEquiv.toEquiv.trans (kernelCoordinates (↑D) P Q (L.d 0 1).hom)⟩

section Pull
open Scheme.Modules hiding pullback
set_option backward.isDefEq.respectTransparency false
variable {W Y Z : Scheme.{u}} {P Q : X.Modules}

def transfer {p : Y ⟶ X} {q : Z ⟶ X} (f : Y ⟶ Z) (h : f ≫ q = p)
    (a : (modulePullback q).obj P ⟶ (modulePullback q).obj Q) :
    (modulePullback p).obj P ⟶ (modulePullback p).obj Q :=
  let e := pullbackComp f q ≪≫ pullbackCongr h
  e.inv.app P ≫ (modulePullback f).map a ≫ e.hom.app Q

lemma compComparison (f : W ⟶ Y) (g : Y ⟶ Z) (q : Z ⟶ X) (P : X.Modules) :
    (modulePullback f).map ((pullbackComp g q).hom.app P) ≫
      (pullbackComp f (g ≫ q)).hom.app P =
    (pullbackComp f g).hom.app ((modulePullback q).obj P) ≫
      (pullbackComp (f ≫ g) q).hom.app P ≫
      (pullbackCongr (Category.assoc f g q)).hom.app P := by
  have h := congrArg (fun e => NatTrans.app e P) (pseudofunctor_associativity f g q)
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.associator_hom_app,
    Functor.whiskerLeft_app, Category.id_comp] at h
  apply (cancel_mono ((pullbackCongr (Category.assoc f g q)).inv.app P)).mp
  simp only [Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
  change _ ≫ (pullbackComp f (g ≫ q)).hom.app P ≫
    (pullbackCongr (Category.assoc f g q)).inv.app P = _
  rw [show (pullbackCongr (Category.assoc f g q)).inv.app P = _ from h.symm]
  simp only [Iso.hom_inv_id_app_assoc, ← Functor.map_comp_assoc, Iso.hom_inv_id_app]
  rw [(modulePullback f).map_id, Category.id_comp]

abbrev cmp {p : Y ⟶ X} {q : Z ⟶ X} (f : Y ⟶ Z) (h : f ≫ q = p) :=
  pullbackComp f q ≪≫ pullbackCongr h

lemma transfer_square {p : Y ⟶ X} {q : Z ⟶ X} (f : Y ⟶ Z) (h : f ≫ q = p)
    (a : (modulePullback q).obj P ⟶ (modulePullback q).obj Q) :
    (cmp f h).hom.app P ≫ transfer f h a =
      (modulePullback f).map a ≫ (cmp f h).hom.app Q := by
  change _ ≫ (cmp f h).inv.app P ≫ _ = _
  rw [Iso.hom_inv_id_app_assoc]

lemma cmp_comp {p : W ⟶ X} {q : Y ⟶ X} {r : Z ⟶ X}
    (f : W ⟶ Y) (g : Y ⟶ Z) (h : f ≫ q = p) (k : g ≫ r = q) (P : X.Modules) :
    (modulePullback f).map ((cmp g k).hom.app P) ≫ (cmp f h).hom.app P =
      (pullbackComp f g).hom.app ((modulePullback r).obj P) ≫
        (cmp (f ≫ g) (show (f ≫ g) ≫ r = p by rw [Category.assoc, k, h])).hom.app P := by
  subst p q
  simpa only [cmp, pullbackCongr, eqToIso_refl, Iso.trans_refl, Iso.trans_hom,
    NatTrans.comp_app, Iso.refl_hom, NatTrans.id_app, Category.comp_id] using compComparison f g r P

lemma transfer_comp {p : W ⟶ X} {q : Y ⟶ X} {r : Z ⟶ X}
    (f : W ⟶ Y) (g : Y ⟶ Z) (h : f ≫ q = p) (k : g ≫ r = q)
    (a : (modulePullback r).obj P ⟶ (modulePullback r).obj Q) :
    transfer f h (transfer g k a) =
      transfer (f ≫ g) (by rw [Category.assoc, k, h]) a := by
  apply (cancel_epi ((cmp f h).hom.app P)).mp
  rw [transfer_square]
  apply (cancel_epi ((modulePullback f).map ((cmp g k).hom.app P))).mp
  rw [← Functor.map_comp_assoc, transfer_square, Functor.map_comp, Category.assoc,
    cmp_comp f g h k, ← Category.assoc _ ((cmp f h).hom.app P), cmp_comp f g h k,
    Category.assoc ((pullbackComp f g).hom.app _), transfer_square]
  exact (pullbackComp f g).hom.naturality_assoc a _

lemma transfer_id {p : Y ⟶ X}
    (a : (modulePullback p).obj P ⟶ (modulePullback p).obj Q) :
    transfer (𝟙 Y) (Category.id_comp p) a = a := by
  have hh (M : X.Modules) :
      (cmp (𝟙 Y) (Category.id_comp p)).hom.app M =
        (pullbackId Y).hom.app ((modulePullback p).obj M) := by
    have h := congrArg (fun e => NatTrans.app e M) (pseudofunctor_right_unitality p)
    simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.rightUnitor_hom_app] at h
    change (pullbackComp (𝟙 Y) p).hom.app M ≫ (pullbackCongr (Category.id_comp p)).hom.app M = _
    rw [show (pullbackCongr (Category.id_comp p)).hom.app M = _ from h.symm]
    rw [Iso.hom_inv_id_app_assoc]
    exact Category.comp_id _
  apply (cancel_epi ((cmp (𝟙 Y) (Category.id_comp p)).hom.app P)).mp
  rw [transfer_square, hh, hh]
  exact (pullbackId Y).hom.naturality a

lemma transfer_congr {p : Y ⟶ X} {q : Z ⟶ X} {f g : Y ⟶ Z} (e : f = g)
    {h : f ≫ q = p} {k : g ≫ q = p}
    (a : (modulePullback q).obj P ⟶ (modulePullback q).obj Q) :
    transfer f h a = transfer g k a := by subst g; rfl
end Pull

section
variable {T U V : Over S}

lemma onLine_comp (f : T ⟶ U) (g : U ⟶ V) :
    onLine (f ≫ g) = onLine f ≫ onLine g := by
  apply pullback.hom_ext
  · simp [onLine, projection]
  · simp [onLine, structureMap, baseChange]

lemma onLine_id (T : Over S) : onLine (𝟙 T) = 𝟙 _ := by
  apply pullback.hom_ext <;> simp [onLine, projection, structureMap, baseChange]

lemma specializes (f : T ⟶ U) (a : Maps E F U) :
    specialize f a = transfer (onLine f)
      (show onLine f ≫ projection (line S) U.hom = projection (line S) T.hom from
        pullback.lift_fst _ _ _) a := rfl

lemma specialize_comp (f : T ⟶ U) (g : U ⟶ V) (a : Maps E F V) :
    specialize (f ≫ g) a = specialize f (specialize g a) := by
  rw [specializes, specializes f, specializes g, transfer_comp]
  exact transfer_congr (onLine_comp f g) _

lemma specialize_id (a : Maps E F T) : specialize (𝟙 T) a = a := by
  rw [specializes]
  exact (transfer_congr (onLine_id T) (k := Category.id_comp _) a).trans (transfer_id a)
end

end GeoVolumeTwo.EtaHomParam
namespace GeoVolumeTwo.EtaHomParam
section Descent
open Opposite SchemeFoundations.LineBundles
open SchemeFoundations.LineBundleSpecs (homAddPresheaf)
open Scheme.Modules hiding pullback
open private restrictHomOn
  restrictHomOn_bijective
  restrictPullbackSection_hom
  restrictPullbackSection
  pullbackSection_map
  pullbackSection_comp
  homAddPresheaf_isSheaf
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
open private globalHomEquiv
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineRegularImmersionKoszulModel

set_option backward.isDefEq.respectTransparency false
variable {X Y Z : Scheme.{u}} {P Q : X.Modules}
abbrev area (f : Y ⟶ X) [IsOpenImmersion f] := f ''ᵁ ⊤

def readOpen (f : Y ⟶ X) [IsOpenImmersion f] (P Q : X.Modules) :
    HomOn P Q (area f) ≃ ((modulePullback f).obj P ⟶ (modulePullback f).obj Q) :=
  (Equiv.ofBijective _ (restrictHomOn_bijective f P Q ⊤)).trans
    ((globalHomEquiv _ _).symm.trans
      (Iso.homCongr ((restrictFunctorIsoPullback f).app P) ((restrictFunctorIsoPullback f).app Q)))

lemma pull_inj (f : Y ⟶ X) [IsOpenImmersion f] {U : X.Opens} (hu : U ≤ area f) :
    Function.Injective (pullbackSection f (M := P) (U := U)) := by
  intro a b hab
  have h := congrArg (fun s => ((restrictFunctorIsoPullback f).inv.app P).app (f ⁻¹ᵁ U) s) hab
  dsimp only at h
  rw [restrictPullbackSection, restrictPullbackSection] at h
  have eq : f ''ᵁ f ⁻¹ᵁ U = U := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, inf_eq_right.mpr]
    exact hu.trans (f.image_le_opensRange _)
  have : IsIso (homOfLE (f.image_preimage_le U)) :=
    (show IsIso (eqToHom eq) from inferInstance)
  exact (ConcreteCategory.bijective_of_isIso (P.presheaf.map (homOfLE (f.image_preimage_le U)).op)).1 h

lemma readOpen_apply (f : Y ⟶ X) [IsOpenImmersion f] (s : HomOn P Q (area f))
    (U : X.Opens) (h : U ≤ area f) (x : Γ(P,U)) :
    (readOpen f P Q s).app (f ⁻¹ᵁ U) (pullbackSection f x) =
      pullbackSection f (s.val.apply (Over.mk (homOfLE h)) x) := by
  let i := homOfLE (f.image_preimage_le U)
  let j := homOfLE h
  let k := f.opensFunctor.map (homOfLE (show f ⁻¹ᵁ U ≤ ⊤ from le_top))
  let l : Over.mk k ⟶ Over.mk j := Over.homMk i
  have hn := ConcreteCategory.congr_hom (s.val.naturality l.op) x
  change ((restrictFunctorIsoPullback f).hom.app Q).app (f ⁻¹ᵁ U)
    (s.val.apply (Over.mk k) (((restrictFunctorIsoPullback f).inv.app P).app (f ⁻¹ᵁ U)
      (pullbackSection f x))) = _
  rw [restrictPullbackSection]
  exact (congrArg (fun t => ((restrictFunctorIsoPullback f).hom.app Q).app (f ⁻¹ᵁ U) t)
    hn).trans (restrictPullbackSection_hom f Q U _)

lemma readOpen_ext (f : Y ⟶ X) [IsOpenImmersion f]
    {a b : (modulePullback f).obj P ⟶ (modulePullback f).obj Q}
    (h : ∀ U : X.Opens, U ≤ area f → ∀ x : Γ(P,U),
      a.app (f ⁻¹ᵁ U) (pullbackSection f x) = b.app (f ⁻¹ᵁ U) (pullbackSection f x)) :
    a = b := by
  obtain ⟨s,rfl⟩ := (readOpen f P Q).surjective a
  obtain ⟨t,rfl⟩ := (readOpen f P Q).surjective b
  apply congrArg (readOpen f P Q)
  apply Subtype.ext
  ext U x
  let hu := leOfHom U.unop.hom
  have e := h U.unop.left hu x
  rw [readOpen_apply f s _ hu, readOpen_apply f t _ hu] at e
  exact pull_inj f hu e

lemma readOpen_global (f : Y ⟶ X) [IsOpenImmersion f] (a : P ⟶ Q) :
    readOpen f P Q ((homAddPresheaf P Q).map
      (homOfLE (show area f ≤ ⊤ from le_top)).op (globalHomEquiv P Q a)) =
      (modulePullback f).map a := by
  apply readOpen_ext
  intro U h x
  rw [readOpen_apply f _ _ h, pullbackSection_map]
  rfl

lemma readOpen_comp (f : Y ⟶ Z) (g : Z ⟶ X) (p : Y ⟶ X)
    [IsOpenImmersion f] [IsOpenImmersion g] [IsOpenImmersion p] (e : f ≫ g = p)
    (h : area p ≤ area g) (s : HomOn P Q (area g)) :
    readOpen p P Q ((homAddPresheaf P Q).map (homOfLE h).op s) =
      transfer f e (readOpen g P Q s) := by
  subst p
  apply readOpen_ext
  intro U hu x
  rw [readOpen_apply _ _ U hu]
  let t := s.val.apply (Over.mk (homOfLE (hu.trans h))) x
  apply_fun ((pullbackComp f g).inv.app Q).app ((f ≫ g) ⁻¹ᵁ U) using
    (ConcreteCategory.bijective_of_isIso _).1
  change ((pullbackComp f g).inv.app Q).app ((f ≫ g) ⁻¹ᵁ U) (pullbackSection (f ≫ g) t) = _
  rw [pullbackSection_comp]
  have hh : transfer f (rfl : f ≫ g = _) (readOpen g P Q s) ≫
      (pullbackComp f g).inv.app Q =
      (pullbackComp f g).inv.app P ≫ (modulePullback f).map (readOpen g P Q s) := by
    simp [transfer, pullbackCongr]
  rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, hh,
    Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, pullbackSection_comp]
  exact ((pullbackSection_map f _ _ _).trans
    (congrArg (pullbackSection f) (readOpen_apply g s U (hu.trans h) x))).symm

variable {W : Scheme.{u}}
abbrev along (p : Y ⟶ X) (P Q : X.Modules) :=
  (modulePullback p).obj P ⟶ (modulePullback p).obj Q

def localRead (p : Y ⟶ X) (f : Z ⟶ Y) [IsOpenImmersion f] {q : Z ⟶ X} (h : f ≫ p = q)
    (P Q : X.Modules) :
    HomOn ((modulePullback p).obj P) ((modulePullback p).obj Q) (area f) ≃ along q P Q :=
  (readOpen f _ _).trans (Iso.homCongr ((cmp f h).app P) ((cmp f h).app Q))

lemma localRead_global (p : Y ⟶ X) (f : Z ⟶ Y) [IsOpenImmersion f] {q : Z ⟶ X}
    (h : f ≫ p = q) (a : along p P Q) :
    localRead p f h P Q ((homAddPresheaf _ _).map
      (homOfLE (show area f ≤ ⊤ from le_top)).op (globalHomEquiv _ _ a)) =
      transfer f h a := by
  unfold localRead
  rw [Equiv.trans_apply, readOpen_global]
  rfl

lemma localRead_comp (p : Y ⟶ X) (f : Z ⟶ Y) (g : W ⟶ Z) (l : W ⟶ Y)
    [IsOpenImmersion f] [IsOpenImmersion g] [IsOpenImmersion l]
    {q : Z ⟶ X} {r : W ⟶ X} (hf : f ≫ p = q) (hg : g ≫ q = r) (hl : l ≫ p = r)
    (e : g ≫ f = l) (h : area l ≤ area f)
    (s : HomOn ((modulePullback p).obj P) ((modulePullback p).obj Q) (area f)) :
    localRead p l hl P Q ((homAddPresheaf _ _).map (homOfLE h).op s) =
      transfer g hg (localRead p f hf P Q s) := by
  unfold localRead
  rw [Equiv.trans_apply, readOpen_comp g f l e h]
  subst l
  let a := readOpen f _ _ s
  let b := localRead p f hf P Q s
  have he : (cmp f hf).hom.app P ≫ b = a ≫ (cmp f hf).hom.app Q := by
    change _ ≫ (cmp f hf).inv.app P ≫ _ = _
    rw [Iso.hom_inv_id_app_assoc]
    rfl
  change (cmp (g ≫ f) hl).inv.app P ≫ transfer g rfl a ≫ (cmp (g ≫ f) hl).hom.app Q =
    transfer g hg b
  apply (cancel_epi ((cmp (g ≫ f) hl).hom.app P)).mp
  rw [Iso.hom_inv_id_app_assoc]
  apply (cancel_epi ((pullbackComp g f).hom.app ((modulePullback p).obj P))).mp
  have h₁ : (pullbackComp g f).hom.app ((modulePullback p).obj P) ≫ transfer g rfl a =
      (modulePullback g).map a ≫ (pullbackComp g f).hom.app ((modulePullback p).obj Q) := by
    simpa only [cmp, pullbackCongr, eqToIso_refl, Iso.trans_refl] using transfer_square g rfl a
  rw [← Category.assoc _ (transfer g rfl a), h₁, Category.assoc _ ((pullbackComp g f).hom.app _),
    ← cmp_comp g f hg hf, ← Category.assoc _ ((cmp (g ≫ f) hl).hom.app P),
    ← cmp_comp g f hg hf, Category.assoc _ ((cmp g hg).hom.app P), transfer_square,
    ← Functor.map_comp_assoc, ← he, Functor.map_comp, Category.assoc]

theorem glueAlong {ι : Type*} (p : Y ⟶ X) {Z : ι → Scheme.{u}}
    (f : ∀ i, Z i ⟶ Y) [∀ i, IsOpenImmersion (f i)] (q : ∀ i, Z i ⟶ X)
    (hf : ∀ i, f i ≫ p = q i) (hc : ⊤ ≤ ⨆ i, area (f i))
    (a : ∀ i, along (q i) P Q)
    (ha : ∀ i j, ∃ (W : Scheme.{u}) (g : W ⟶ Z i) (k : W ⟶ Z j)
      (_ : IsOpenImmersion g) (_ : IsOpenImmersion k) (_e : g ≫ f i = k ≫ f j)
      (r : W ⟶ X) (hg : g ≫ q i = r) (hk : k ≫ q j = r),
      area (g ≫ f i) = area (f i) ⊓ area (f j) ∧ transfer g hg (a i) = transfer k hk (a j)) :
    ∃! b : along p P Q, ∀ i, transfer (f i) (hf i) b = a i := by
  let M := (modulePullback p).obj P
  let N := (modulePullback p).obj Q
  let H := homAddPresheaf M N
  let s (i : ι) := (localRead p (f i) (hf i) P Q).symm (a i)
  have compat : TopCat.Presheaf.IsCompatible H (fun i => area (f i)) s := by
    intro i j
    obtain ⟨W,g,k,ig,ik,e,r,hg,hk,hr,he⟩ := ha i j
    let l := g ≫ f i
    have hl : l ≫ p = r := by rw [show l = g ≫ f i from rfl, Category.assoc, hf, hg]
    have hi : area l ≤ area (f i) := hr.le.trans inf_le_left
    have hj : area l ≤ area (f j) := hr.le.trans inf_le_right
    have hh : H.map (homOfLE hi).op (s i) = H.map (homOfLE hj).op (s j) := by
      apply (localRead p l hl P Q).injective
      unfold H
      rw [localRead_comp p (f i) g l (hf i) hg hl rfl hi,
        localRead_comp p (f j) k l (hf j) hk hl e.symm hj]
      simpa only [s, Equiv.apply_symm_apply] using he
    exact (ConcreteCategory.bijective_of_isIso (H.map (eqToHom hr).op)).1 (by
      rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← H.map_comp, ← H.map_comp]
      exact hh)
  obtain ⟨b,hb,hunique⟩ := TopCat.Sheaf.existsUnique_gluing'
    ⟨H,homAddPresheaf_isSheaf M N⟩ (fun i => area (f i)) ⊤ (fun _ => homOfLE le_top) hc s compat
  refine ⟨(globalHomEquiv M N).symm b, fun i => ?_, fun t ht => ?_⟩
  · rw [← localRead_global, Equiv.apply_symm_apply]
    exact (localRead p (f i) (hf i) P Q).eq_symm_apply.mp (hb i)
  · apply (globalHomEquiv M N).injective
    rw [Equiv.apply_symm_apply]
    apply hunique
    intro i
    apply (localRead p (f i) (hf i) P Q).injective
    exact (localRead_global p (f i) (hf i) t).trans
      ((ht i).trans ((localRead p (f i) (hf i) P Q).apply_symm_apply _).symm)
end Descent

section LineDescent
variable {S : Scheme.{u}} {T U V : Over S} {E F : (line S).left.Modules}

lemma onLineProj (f : T ⟶ U) :
    onLine f ≫ projection (line S) U.hom = projection (line S) T.hom :=
  pullback.lift_fst _ _ _

lemma onLinePB (f : T ⟶ U) :
    IsPullback (onLine f) (structureMap (line S) T.hom)
      (structureMap (line S) U.hom) f.left := by
  apply IsPullback.of_right (h₁₂ := projection (line S) U.hom) (h₂₂ := U.hom)
    (v₁₃ := (line S).hom) _ (pullback.lift_snd _ _ _)
    (IsPullback.of_hasPullback _ _)
  change IsPullback (onLine f ≫ projection (line S) U.hom) _ _ _
  rw [onLineProj, Over.w]
  exact IsPullback.of_hasPullback _ _

instance onLineOpen (f : T ⟶ U) [IsOpenImmersion f.left] : IsOpenImmersion (onLine f) :=
  MorphismProperty.of_isPullback (onLinePB f).flip ‹IsOpenImmersion f.left›

lemma area_onLine (f : T ⟶ U) [IsOpenImmersion f.left] :
    area (onLine f) = structureMap (line S) U.hom ⁻¹ᵁ area f.left :=
  IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback (onLinePB f).flip ⊤

lemma area_overlap {Y Z X : Scheme.{u}} (f : Y ⟶ X) (g : Z ⟶ X)
    [IsOpenImmersion f] [IsOpenImmersion g] :
    area (pullback.fst f g ≫ f) = area f ⊓ area g := by
  simp only [area, Scheme.Hom.image_top_eq_opensRange, Scheme.Hom.opensRange_comp,
    Scheme.Hom.opensRange_pullbackFst, Scheme.Hom.image_preimage_eq_opensRange_inf]

lemma overOverlap (u : U ⟶ T) (v : V ⟶ T)
    [IsOpenImmersion u.left] [IsOpenImmersion v.left] :
    ∃ (W : Over S) (g : W ⟶ U) (k : W ⟶ V)
      (_ : IsOpenImmersion g.left) (_ : IsOpenImmersion k.left)
      (_ : IsOpenImmersion (g ≫ u).left),
      g ≫ u = k ≫ v ∧ area (g ≫ u).left = area u.left ⊓ area v.left := by
  let W : Over S := Over.mk (pullback.fst u.left v.left ≫ U.hom)
  let g : W ⟶ U := Over.homMk (pullback.fst u.left v.left) rfl
  let k : W ⟶ V := Over.homMk (pullback.snd u.left v.left) (by
    change pullback.snd u.left v.left ≫ V.hom = pullback.fst u.left v.left ≫ U.hom
    rw [← Over.w v, ← Over.w u, ← Category.assoc, ← Category.assoc]
    exact congrArg (fun b => b ≫ T.hom) pullback.condition.symm)
  exact ⟨W,g,k,inferInstanceAs (IsOpenImmersion (pullback.fst u.left v.left)),
    inferInstanceAs (IsOpenImmersion (pullback.snd u.left v.left)),
    inferInstanceAs (IsOpenImmersion (pullback.fst u.left v.left ≫ u.left)),
    Over.OverMorphism.ext (pullback.condition (f := u.left) (g := v.left)),area_overlap _ _⟩

lemma onLine_area_comp (g : V ⟶ U) (u : U ⟶ T) [IsOpenImmersion g.left]
    [IsOpenImmersion u.left] [IsOpenImmersion (g ≫ u).left] :
    area (onLine g ≫ onLine u) = area (onLine (g ≫ u)) := by
  unfold area
  simp only [onLine_comp]
set_option maxHeartbeats 800000 in
theorem glueMaps {ι : Type*} {Y : ι → Over S}
    (f : ∀ i, Y i ⟶ T) [∀ i, IsOpenImmersion (f i).left]
    (hc : ⨆ i, area (f i).left = ⊤) (a : ∀ i, Maps E F (Y i))
    (ha : ∀ i j (V : Over S) (g : V ⟶ Y i) (k : V ⟶ Y j),
      g ≫ f i = k ≫ f j → specialize g (a i) = specialize k (a j)) :
    ∃! b : Maps E F T, ∀ i, specialize (f i) b = a i := by
  refine glueAlong (Z := fun i => ((baseChange (Y i).hom).obj (line S)).left) (P := E) (Q := F) (ι := ι) (projection (line S) T.hom) (fun i => onLine (f i))
    (fun i => projection (line S) (Y i).hom) (fun i => onLineProj (f i)) ?_ a ?_
  · simp_rw [area_onLine, ← Scheme.Hom.preimage_iSup, hc]
    exact le_rfl
  intro i j
  obtain ⟨W,g,k,ig,ik,iu,e,eh⟩ := overOverlap (f i) (f j)
  refine ⟨_,onLine g,onLine k,onLineOpen g,onLineOpen k,?_,
    _,onLineProj g,onLineProj k,?_,ha i j W g k e⟩
  · rw [← onLine_comp, e, onLine_comp]
  · rw [onLine_area_comp, area_onLine, area_onLine, area_onLine, eh, Scheme.Hom.preimage_inf]
end LineDescent
end GeoVolumeTwo.EtaHomParam
namespace GeoVolumeTwo.EtaHomParam
open Opposite

structure Family (S : Scheme.{u}) where
  obj : Over S → Type u
  act : ∀ {T U : Over S}, (T ⟶ U) → obj U → obj T
  act_id : ∀ {T} (a : obj T), act (𝟙 T) a = a
  act_comp : ∀ {T U V} (f : T ⟶ U) (g : U ⟶ V) (a : obj V),
    act (f ≫ g) a = act f (act g a)
  glue : ∀ {T : Over S} {ι : Type (u+1)} {Y : ι → Over S}
    (f : ∀ i, Y i ⟶ T) [∀ i, IsOpenImmersion (f i).left]
    (_ : ⨆ i, area (f i).left = ⊤) (a : ∀ i, obj (Y i)),
    (∀ i j (V : Over S) (g : V ⟶ Y i) (k : V ⟶ Y j),
      g ≫ f i = k ≫ f j → act g (a i) = act k (a j)) →
    ∃! b : obj T, ∀ i, act (f i) b = a i

namespace Family
variable {S : Scheme.{u}} {R : Family S}
abbrev Total (R : Family S) (X : Scheme.{u}) :=
  Σ p : X ⟶ S, R.obj (Over.mk p)

def pack {T : Over S} (a : R.obj T) : Total R T.left := ⟨T.hom, a⟩

lemma pack_inj {T : Over S} : Function.Injective (pack (T := T) (R := R)) :=
  fun _ _ h => eq_of_heq (Sigma.mk.inj h).2

def move {X Y : Scheme.{u}} (f : X ⟶ Y) (a : Total R Y) : Total R X :=
  ⟨f ≫ a.1, R.act (Over.homMk f rfl : Over.mk (f ≫ a.1) ⟶ Over.mk a.1) a.2⟩

lemma move_pack_aux {X Y : Scheme.{u}} {p : X ⟶ S} {q : Y ⟶ S}
    (f : X ⟶ Y) (h : f ≫ q = p) (a : R.obj (Over.mk q)) :
    move f (pack a) = pack (R.act (Over.homMk f h : Over.mk p ⟶ Over.mk q) a) := by
  subst p
  rfl

lemma move_pack {T U : Over S} (f : T ⟶ U) (a : R.obj U) :
    move f.left (pack a) = pack (R.act f a) :=
  move_pack_aux f.left (Over.w f) a

lemma unpack {X : Scheme.{u}} (x : Total R X) {p : X ⟶ S} (h : x.1 = p) :
    ∃ a : R.obj (Over.mk p), pack a = x := by
  subst p
  exact ⟨x.2, rfl⟩

def totalPresheaf (R : Family S) : Scheme.{u}ᵒᵖ ⥤ Type u where
  obj X := Total R X.unop
  map f := ↾(move f.unop)
  map_id X := by
    apply ConcreteCategory.hom_ext
    intro a
    exact (move_pack (𝟙 (Over.mk a.1)) a.2).trans (congrArg pack (R.act_id _))
  map_comp {X Y Z} f g := by
    apply ConcreteCategory.hom_ext
    intro a
    let u : Over.mk (f.unop ≫ a.1) ⟶ Over.mk a.1 := Over.homMk f.unop rfl
    let v : Over.mk (g.unop ≫ f.unop ≫ a.1) ⟶ Over.mk (f.unop ≫ a.1) := Over.homMk g.unop rfl
    exact (move_pack (v ≫ u) a.2).trans (congrArg pack (R.act_comp v u a.2))

def toBase (R : Family S) : totalPresheaf R ⟶ yoneda.obj S where
  app _ := ↾(fun a => a.1)
  naturality _ _ _ := rfl


set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
theorem totalSheaf (R : Family S) :
    Presheaf.IsSheaf Scheme.zariskiTopology (totalPresheaf R) := by
  rw [isSheaf_iff_isSheaf_of_type, Precoverage.isSheaf_toGrothendieck_iff_of_isStableUnderBaseChange]
  rintro X R₁ hR x hx
  obtain ⟨(C : Scheme.OpenCover X), rfl⟩ := Scheme.exists_cover_of_mem_pretopology hR
  let b (i : C.I₀) : Total R (C.X i) := x (C.f i) (.mk i)
  have hc (i j : C.I₀) {Z : Scheme.{u}} (u : Z ⟶ C.X i) (v : Z ⟶ C.X j)
      (h : u ≫ C.f i = v ≫ C.f j) : move u (b i) = move v (b j) :=
    hx u v (.mk i) (.mk j) h
  let p : X ⟶ S := C.glueMorphisms (fun i => (b i).1)
    (fun i j => congrArg Sigma.fst (hc i j _ _ pullback.condition))
  have hp (i) : C.f i ≫ p = (b i).1 := C.ι_glueMorphisms _ _ _
  let T := Over.mk p
  let Y (i) := Over.mk (b i).1
  let f (i) : Y i ⟶ T := Over.homMk (C.f i) (hp i)
  have hf : ∀ i, IsOpenImmersion (f i).left := fun i => inferInstanceAs (IsOpenImmersion (C.f i))
  have ht : ⨆ i, area (f i).left = ⊤ := by
    simp only [area, Scheme.Hom.image_top_eq_opensRange]
    exact C.iSup_opensRange
  let a (i) : R.obj (Y i) := (b i).2
  have ha (i j) (V : Over S) (g : V ⟶ Y i) (k : V ⟶ Y j)
      (e : g ≫ f i = k ≫ f j) : R.act g (a i) = R.act k (a j) := by
    apply pack_inj
    rw [← move_pack, ← move_pack]
    exact hc i j _ _ (congrArg (fun z : V ⟶ T => z.left) e)
  obtain ⟨m,hm,uniq⟩ := R.glue (T := T) (ι := C.I₀) (Y := Y) f ht a ha
  refine ⟨pack m, ?_, ?_⟩
  · rintro Z z ⟨i⟩
    exact (move_pack (f i) m).trans (congrArg pack (hm i))
  · intro t h
    have ht' (i) : move (C.f i) t = b i := h (C.f i) (.mk i)
    have he : t.1 = p := C.hom_ext _ _ (fun i => (congrArg Sigma.fst (ht' i)).trans (hp i).symm)
    obtain ⟨m',rfl⟩ := unpack t he
    apply congrArg pack
    apply uniq
    intro i
    apply pack_inj
    exact (move_pack (f i) m').symm.trans (ht' i)

structure Chart (R : Family S) {U : Scheme.{u}} (i : U ⟶ S) where
  H : Over U
  affine : IsAffineHom H.hom
  e : ∀ T : Over U, (T ⟶ H) ≃ R.obj ((Over.map i).obj T)
  nat : ∀ {A B : Over U} (f : A ⟶ B) (g : B ⟶ H),
    e A (f ≫ g) = R.act ((Over.map i).map f) (e B g)

variable {U : Scheme.{u}} {i : U ⟶ S}

def Chart.incl (C : Chart R i) : yoneda.obj C.H.left ⟶ totalPresheaf R :=
  yonedaEquiv.symm (pack (C.e C.H (𝟙 _)))

lemma Chart.incl_apply (C : Chart R i) {T : Over U} (f : T ⟶ C.H) :
    C.incl.app (op T.left) f.left = pack (C.e T f) := by
  have h := move_pack ((Over.map i).map f) (C.e C.H (𝟙 _))
  rw [← C.nat, Category.comp_id] at h
  exact h

lemma Chart.comm (C : Chart R i) :
    C.incl ≫ R.toBase = yoneda.map C.H.hom ≫ yoneda.map i := by
  apply NatTrans.ext
  funext T
  apply ConcreteCategory.hom_ext
  intro g
  exact (Category.assoc g C.H.hom i).symm

lemma Chart.square (C : Chart R i) :
    IsPullback C.incl (yoneda.map C.H.hom) R.toBase (yoneda.map i) := by
  refine ⟨⟨C.comm⟩, ⟨evaluationJointlyReflectsLimits _ ?_⟩⟩
  rintro ⟨X⟩
  apply (PullbackCone.isLimitMapConeEquiv _ _).2
  suffices h : IsPullback (C.incl.app (op X)) ((yoneda.map C.H.hom).app (op X))
      (R.toBase.app (op X)) ((yoneda.map i).app (op X)) from h.isLimit
  rw [Types.isPullback_iff]
  refine ⟨congrArg (fun e => NatTrans.app e (op X)) C.comm, ?_, ?_⟩
  · rintro (a b : X ⟶ C.H.left) ⟨hab, h⟩
    let T := Over.mk (a ≫ C.H.hom)
    let f : T ⟶ C.H := Over.homMk a rfl
    let g : T ⟶ C.H := Over.homMk b h.symm
    have eq : C.e T f = C.e T g := by
      apply pack_inj
      rw [← C.incl_apply f, ← C.incl_apply g]
      exact hab
    exact congrArg (fun z : T ⟶ C.H => z.left) ((C.e T).injective eq)
  · intro x p h
    obtain ⟨a,ha⟩ := unpack (R := R) x (p := p ≫ i) h
    let T := Over.mk p
    let f := (C.e T).symm a
    refine ⟨f.left,?_,Over.w f⟩
    exact (C.incl_apply f).trans ((congrArg pack ((C.e T).apply_symm_apply a)).trans ha)

lemma Chart.open_map [IsOpenImmersion i] (C : Chart R i) :
    IsOpenImmersion.presheaf C.incl := by
  have := MorphismProperty.relative_isStableUnderBaseChange (F := yoneda) @IsOpenImmersion
  exact MorphismProperty.of_isPullback C.square.flip
    (MorphismProperty.relative_map (P := @IsOpenImmersion) ‹IsOpenImmersion i›)

lemma Chart.lift (C : Chart R i) {X : Scheme.{u}} (x : Total R X)
    (p : X ⟶ U) (h : x.1 = p ≫ i) : ∃ g : X ⟶ C.H.left, C.incl.app (op X) g = x := by
  have hpb := C.square.map ((evaluation _ _).obj (op X))
  obtain ⟨g,hg,_⟩ := Types.exists_of_isPullback hpb (x₂ := x) (x₃ := p) h
  exact ⟨g,hg⟩

lemma chartCover {ι : Type u} (V : ι → S.Opens) (hv : ⨆ j, V j = ⊤)
    (C : ∀ j, Chart R (V j).ι) :
    Presheaf.IsLocallySurjective Scheme.zariskiTopology
      (Sigma.desc (fun j => (C j).incl)) := by
  constructor
  intro X x
  let p : X ⟶ S := x.1
  let O := S.openCoverOfIsOpenCover V hv
  refine GrothendieckTopology.superset_covering _ ?_
    (Scheme.zariskiTopology.pullback_stable p O.mem_grothendieckTopology)
  rintro Y f ⟨Z,g,_,⟨j⟩,h⟩
  obtain ⟨l,hl⟩ := (C j).lift (move f x) g h.symm
  let A := fun j => yoneda.obj (C j).H.left
  refine ⟨(Sigma.ι A j).app _ l, ?_⟩
  erw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, Sigma.ι_comp_desc]
  exact hl

lemma glueCharts {ι : Type u} (V : ι → S.Opens) (hv : ⨆ j, V j = ⊤)
    (C : ∀ j, Chart R (V j).ι) :
    ∃ H : Scheme.{u}, Nonempty (yoneda.obj H ≅ R.totalPresheaf) := by
  let A : Sheaf Scheme.zariskiTopology (Type u) := ⟨_,R.totalSheaf⟩
  let f : ∀ j, yoneda.obj (C j).H.left ⟶ A.1 := fun j => (C j).incl
  have hf : ∀ j, IsOpenImmersion.presheaf (f j) := fun j => (C j).open_map
  have : Presheaf.IsLocallySurjective Scheme.zariskiTopology (Sigma.desc f) := chartCover V hv C
  exact ⟨_,⟨(Scheme.LocalRepresentability.representableBy (F := A) hf).toIso⟩⟩

variable {H : Scheme.{u}} (e : yoneda.obj H ≅ R.totalPresheaf) {p : H ⟶ S}
    (hp : yoneda.map p = e.hom ≫ R.toBase)

include hp in
lemma chartPullback (C : Chart R i) :
    ∃ j : C.H.left ⟶ H, IsPullback j C.H.hom p i := by
  obtain ⟨j,hj⟩ := yoneda.map_surjective (C.incl ≫ e.inv)
  refine ⟨j, IsPullback.of_map_of_faithful yoneda ?_⟩
  exact C.square.of_iso (Iso.refl _) e.symm (Iso.refl _) (Iso.refl _)
    (by simp [hj]) (by simp) (by simp [hp]) (by simp)

include hp in
lemma affineOfCharts (h : ∀ s : S, ∃ V : S.affineOpens, s ∈ V.1 ∧ Nonempty (Chart R V.1.ι)) :
    IsAffineHom p := by
  apply isAffineHom_of_forall_exists_isAffineOpen
  intro s
  obtain ⟨V,hs,⟨C⟩⟩ := h s
  obtain ⟨j,hj⟩ := chartPullback e hp C
  have : IsAffine V.1.toScheme := V.2
  have := C.affine
  have := isAffine_of_isAffineHom C.H.hom
  have : IsOpenImmersion j := MorphismProperty.of_isPullback hj.flip (inferInstance : IsOpenImmersion V.1.ι)
  refine ⟨V.1,hs,V.2,?_⟩
  have hr := IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback hj.flip ⊤
  simp only [Scheme.Hom.preimage_top, Scheme.Hom.image_top_eq_opensRange, Scheme.Opens.opensRange_ι] at hr
  rw [← hr]
  exact isAffineOpen_opensRange j

include hp in
lemma classifyOver :
    ∃ c : ∀ T : Over S, (T ⟶ Over.mk p) ≃ R.obj T,
      ∀ {T Y : Over S} (f : T ⟶ Y) (g : Y ⟶ Over.mk p),
        c T (f ≫ g) = R.act f (c Y g) := by
  have h (T : Over S) (g : T ⟶ Over.mk p) :
      ∃ a : R.obj T, pack a = e.hom.app (op T.left) g.left := by
    apply unpack
    have h' := congrArg (fun m => NatTrans.app m (op T.left)) hp
    exact (ConcreteCategory.congr_hom h' g.left).symm.trans (Over.w g)
  choose c hc using h
  have bij (T : Over S) : Function.Bijective (c T) := by
    constructor
    · intro a b hab
      apply Over.OverMorphism.ext
      apply (ConcreteCategory.bijective_of_isIso (e.hom.app (op T.left))).1
      rw [← hc T a, ← hc T b, hab]
    · intro a
      obtain ⟨g,hg⟩ := (ConcreteCategory.bijective_of_isIso
        (e.hom.app (op T.left))).2 (pack a)
      have w : g ≫ p = T.hom := by
        have h' := congrArg (fun m => NatTrans.app m (op T.left)) hp
        exact (ConcreteCategory.congr_hom h' g).trans (congrArg Sigma.fst hg)
      let f : T ⟶ Over.mk p := Over.homMk g w
      exact ⟨f, pack_inj ((hc T f).trans hg)⟩
  refine ⟨fun T => Equiv.ofBijective _ (bij T), ?_⟩
  intro T Y f g
  change c T (f ≫ g) = R.act f (c Y g)
  apply pack_inj
  rw [hc, ← move_pack, hc]
  exact ConcreteCategory.congr_hom (e.hom.naturality f.left.op) g.left

theorem represent (h : ∀ s : S, ∃ V : S.affineOpens, s ∈ V.1 ∧ Nonempty (Chart R V.1.ι)) :
    ∃ H : Over S, IsAffineHom H.hom ∧
      ∃ c : ∀ T : Over S, (T ⟶ H) ≃ R.obj T,
        ∀ {T Y : Over S} (f : T ⟶ Y) (g : Y ⟶ H), c T (f ≫ g) = R.act f (c Y g) := by
  have h₁ := h
  choose V hv hC using h₁
  have htop : (⨆ j, (V j).1) = ⊤ :=
    top_le_iff.mp fun x _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨x,hv x⟩
  obtain ⟨H,⟨e⟩⟩ := glueCharts (fun j => (V j).1) htop (fun j => (hC j).some)
  obtain ⟨p,hp⟩ := yoneda.map_surjective (e.hom ≫ R.toBase)
  exact ⟨Over.mk p, affineOfCharts e hp h, classifyOver e hp⟩
end Family

variable {S : Scheme.{u}} {E F : (line S).left.Modules}

def homFamily (E F : (line S).left.Modules) : Family S where
  obj := Maps E F
  act := specialize
  act_id := specialize_id
  act_comp := specialize_comp
  glue := fun f _ hc a ha => glueMaps f hc a ha

theorem representationOfLocal (h : localEquations E F) : Nonempty (Representation E F) := by
  have hl : ∀ s : S, ∃ V : S.affineOpens,
      s ∈ V.1 ∧ Nonempty (Family.Chart (homFamily E F) V.1.ι) := by
    intro s
    obtain ⟨V,hs,⟨D⟩⟩ := h s
    obtain ⟨H,hH,e,he⟩ := chart D
    exact ⟨V,hs,⟨⟨H,hH,e,he⟩⟩⟩
  obtain ⟨H,hH,c,hc⟩ := Family.represent hl
  exact ⟨⟨H,hH,c,hc⟩⟩

theorem ofLocalEquations (h : localEquations E F) :
    localEquations E F ∧ (∃ R : Representation E F, ∃ a : Maps E F R.H,
      ∀ (T : Over S) (g : T ⟶ R.H), R.classify T g = specialize g a) ∧ closedEquality E F :=
  (representationOfLocal h).elim (assemble h)

end GeoVolumeTwo.EtaHomParam
namespace GeoVolumeTwo.EtaHomParam
variable {S U : Scheme.{u}}

abbrev cover (T : Over U) := T.left.affineOpenCover.openCover
abbrev piece (T : Over U) (j : (cover T).I₀) := Over.mk ((cover T).f j ≫ T.hom)
def inc (T : Over U) (j : (cover T).I₀) : piece T j ⟶ T := Over.homMk ((cover T).f j) rfl
instance (T : Over U) (j : (cover T).I₀) : IsAffine (piece T j).left :=
  inferInstanceAs (IsAffine (Spec (T.left.affineOpenCover.X j)))

section
variable {R : Family S} {i : U ⟶ S}

lemma cover_ext {T : Over U} {a b : R.obj ((Over.map i).obj T)}
    (h : ∀ j, R.act ((Over.map i).map (inc T j)) a = R.act ((Over.map i).map (inc T j)) b) :
    a = b := by
  let J := ULift.{u+1} (cover T).I₀
  let Y (j : J) := (Over.map i).obj (piece T j.down)
  let f (j : J) : Y j ⟶ (Over.map i).obj T := (Over.map i).map (inc T j.down)
  have : ∀ j, IsOpenImmersion (f j).left := fun j =>
    inferInstanceAs (IsOpenImmersion ((cover T).f j.down))
  have top : (⨆ j, area (f j).left) = ⊤ := by
    apply top_le_iff.mp
    rw [← (cover T).iSup_opensRange]
    apply iSup_le
    intro j
    refine le_iSup_of_le (ULift.up j) ?_
    rw [area, Scheme.Hom.image_top_eq_opensRange]
    exact le_rfl
  have ha := R.glue f top (fun j => R.act (f j) a) (by
    intro j k V g l e
    rw [← R.act_comp, ← R.act_comp, e])
  exact ha.unique (fun _ => rfl) (fun j => (h j.down).symm)

variable {H : Over U} (c : ∀ T : Over U, (T ⟶ H) → R.obj ((Over.map i).obj T))
  (nat : ∀ {T Y : Over U} (f : T ⟶ Y) (g : Y ⟶ H),
    c T (f ≫ g) = R.act ((Over.map i).map f) (c Y g))
  (bij : ∀ T : Over U, IsAffine T.left → Function.Bijective (c T))

include nat bij in
theorem injective_from_affines (T : Over U) : Function.Injective (c T) := by
  intro a b h
  apply Over.OverMorphism.ext
  apply (cover T).hom_ext
  intro j
  have he : inc T j ≫ a = inc T j ≫ b := by
    apply (bij _ inferInstance).1
    rw [nat, nat, h]
  exact congrArg (fun z : piece T j ⟶ H => z.left) he

include nat bij in
theorem bijective_from_affines (T : Over U) : Function.Bijective (c T) := by
  refine ⟨injective_from_affines c nat bij T, ?_⟩
  intro a
  choose g hg using fun j => (bij (piece T j) inferInstance).2
    (R.act ((Over.map i).map (inc T j)) a)
  have compat (j k : (cover T).I₀) :
      pullback.fst ((cover T).f j) ((cover T).f k) ≫ (g j).left =
        pullback.snd _ _ ≫ (g k).left := by
    let u := (cover T).f j
    let v := (cover T).f k
    let W := Over.mk (pullback.fst u v ≫ (piece T j).hom)
    let x : W ⟶ piece T j := Over.homMk (pullback.fst u v) rfl
    let y : W ⟶ piece T k := Over.homMk (pullback.snd u v) (by
      change pullback.snd u v ≫ v ≫ T.hom = pullback.fst u v ≫ u ≫ T.hom
      rw [pullback.condition_assoc])
    have he : x ≫ inc T j = y ≫ inc T k := Over.OverMorphism.ext
      (pullback.condition (f := u) (g := v))
    have he' : x ≫ g j = y ≫ g k := by
      apply injective_from_affines c nat bij W
      rw [nat, nat, hg, hg, ← R.act_comp, ← R.act_comp, ← Functor.map_comp,
        ← Functor.map_comp, he]
    exact congrArg (fun z : W ⟶ H => z.left) he'
  let l := (cover T).glueMorphisms (fun j => (g j).left) compat
  have fac j : (cover T).f j ≫ l = (g j).left := (cover T).ι_glueMorphisms _ _ _
  have h : l ≫ H.hom = T.hom := by
    apply (cover T).hom_ext
    intro j
    rw [← Category.assoc, fac, Over.w]
    rfl
  let b : T ⟶ H := Over.homMk l h
  refine ⟨b,cover_ext (R := R) (i := i) (T := T) ?_⟩
  intro j
  have hb : inc T j ≫ b = g j := Over.OverMorphism.ext (fac j)
  rw [← nat, hb, hg]
end

structure AffineChart (R : Family S) (i : U ⟶ S) where
  H : Over U
  aff : IsAffine H.left
  e : ∀ (T : Over U) [IsAffine T.left], (T ⟶ H) ≃ R.obj ((Over.map i).obj T)
  nat : ∀ {T Y : Over U} [IsAffine T.left] [IsAffine Y.left] (f : T ⟶ Y) (g : Y ⟶ H),
    e T (f ≫ g) = R.act ((Over.map i).map f) (e Y g)

theorem affine_extension {R : Family S} {i : U ⟶ S} (C : AffineChart R i) :
    ∃ e : ∀ T : Over U, (T ⟶ C.H) ≃ R.obj ((Over.map i).obj T),
      (∀ {T Y : Over U} (f : T ⟶ Y) (g : Y ⟶ C.H),
        e T (f ≫ g) = R.act ((Over.map i).map f) (e Y g)) ∧
      ∀ (T : Over U) [IsAffine T.left], e T = C.e T := by
  have := C.aff
  let c (T : Over U) (f : T ⟶ C.H) := R.act ((Over.map i).map f) (C.e C.H (𝟙 _))
  have nat {T Y : Over U} (f : T ⟶ Y) (g : Y ⟶ C.H) :
      c T (f ≫ g) = R.act ((Over.map i).map f) (c Y g) := by
    unfold c
    rw [Functor.map_comp, R.act_comp]
  have he (T : Over U) [IsAffine T.left] (f : T ⟶ C.H) : c T f = C.e T f := by
    simpa only [Category.comp_id] using (C.nat f (𝟙 _)).symm
  have bij (T : Over U) (h : IsAffine T.left) : Function.Bijective (c T) := by
    rw [funext (he T)]
    exact (C.e T).bijective
  exact ⟨fun T => Equiv.ofBijective _ (bijective_from_affines c nat bij T),
    fun _ _ => nat _ _, fun T _ => Equiv.ext (he T)⟩

lemma vector_ext {T : Over U} {m : ℕ} {x y : Fin m → Γ(T.left, ⊤)}
    (h : ∀ j k, (inc T j).left.appTop (x k) = (inc T j).left.appTop (y k)) : x = y := by
  apply (points m T).symm.injective
  apply Over.OverMorphism.ext
  apply (cover T).hom_ext
  intro j
  have he : inc T j ≫ (points m T).symm x = inc T j ≫ (points m T).symm y := by
    apply (points m _).injective
    funext k
    rw [points_comp, points_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact h j k
  exact congrArg (fun z : piece T j ⟶ space U m => z.left) he

section
variable {R : Family S} {i : U ⟶ S} {m n : ℕ} (d : Fin n → Fin m → Γ(U, ⊤))

theorem extendCoordinates [IsAffine U]
    (c : ∀ (T : Over U) [IsAffine T.left], R.obj ((Over.map i).obj T) ≃ Solution d T)
    (nat : ∀ {T Y : Over U} [IsAffine T.left] [IsAffine Y.left] (f : T ⟶ Y)
      (a : R.obj ((Over.map i).obj Y)) k,
        (c T (R.act ((Over.map i).map f) a)).val k = f.left.appTop ((c Y a).val k)) :
    ∃ e : ∀ T : Over U, R.obj ((Over.map i).obj T) ≃ Solution d T,
      (∀ {T Y : Over U} (f : T ⟶ Y) (a : R.obj ((Over.map i).obj Y)) k,
        (e T (R.act ((Over.map i).map f) a)).val k = f.left.appTop ((e Y a).val k)) ∧
      ∀ (T : Over U) [IsAffine T.left], e T = c T := by
  obtain ⟨H,hH,b,hb⟩ := matrixScheme d
  let e (T : Over U) [IsAffine T.left] := (b T).trans (c T).symm
  have he {T Y : Over U} [IsAffine T.left] [IsAffine Y.left] (f : T ⟶ Y) (g : Y ⟶ H) :
      e T (f ≫ g) = R.act ((Over.map i).map f) (e Y g) := by
    apply (c T).injective
    apply Subtype.ext
    funext k
    simp only [e, Equiv.trans_apply, Equiv.apply_symm_apply, nat, hb]
  let C : AffineChart R i := ⟨H, isAffine_of_isAffineHom H.hom,e,he⟩
  obtain ⟨t,ht,heq⟩ := affine_extension C
  change ∀ (T : Over U) [IsAffine T.left], t T = e T at heq
  refine ⟨fun T => (t T).symm.trans (b T), ?_, ?_⟩
  · intro T Y f a k
    obtain ⟨g,rfl⟩ := (t Y).surjective a
    rw [← ht]
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    exact hb f g k
  · intro T hT
    dsimp only
    erw [heq T]
    apply Equiv.ext
    intro a
    simp [e]
end
section Scalars
open SchemeFoundations.LineBundles
open private globalHomEquiv from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineRegularImmersionKoszulModel
open private pullbackSection_map from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
variable {X Y : Scheme.{u}} {P Q : X.Modules}

def times (r : Γ(X, ⊤)) (a : P ⟶ Q) : P ⟶ Q :=
  (globalHomEquiv P Q).symm (r • globalHomEquiv P Q a)

lemma times_apply (r : Γ(X, ⊤)) (a : P ⟶ Q) (V : X.Opens) (x : Γ(P,V)) :
    (times r a).app V x = X.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op r • a.app V x := rfl

lemma times_comp {N M : X.Modules} (r : Γ(X, ⊤)) (u : N ⟶ P) (a : P ⟶ Q) (v : Q ⟶ M) :
    u ≫ times r a ≫ v = times r (u ≫ a ≫ v) := by
  ext V x
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, times_apply,
    Scheme.Modules.Hom.app_smul]

set_option backward.isDefEq.respectTransparency false in
lemma times_pull (f : Y ⟶ X) (r : Γ(X, ⊤)) (a : P ⟶ Q) :
    (modulePullback f).map (times r a) = times (f.appTop r) ((modulePullback f).map a) := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _).injective
  ext V x
  change ((Scheme.Modules.pullback f).map (times r a)).app (f ⁻¹ᵁ V) (pullbackSection f x) =
    (times (f.appTop r) ((Scheme.Modules.pullback f).map a)).app (f ⁻¹ᵁ V) (pullbackSection f x)
  rw [pullbackSection_map, times_apply, times_apply, pullbackSection_map]
  let j := homOfLE (show V ≤ ⊤ from le_top)
  have hs := ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app Q).app_smul
    (X.presheaf.map j.op r) (a.app V x)
  exact hs.trans (congrArg (fun z : Γ(Y,f ⁻¹ᵁ V) => z • pullbackSection f (a.app V x))
    (ConcreteCategory.congr_hom (f.naturality j.op) r))
end Scalars

section
variable {S : Scheme.{u}} {E F : (line S).left.Modules} {T Y : Over S}

def scale (r : Γ(T.left, ⊤)) (a : Maps E F T) : Maps E F T :=
  times ((structureMap (line S) T.hom).appTop r) a

lemma specialize_scale (f : T ⟶ Y) (r : Γ(Y.left, ⊤)) (a : Maps E F Y) :
    specialize f (scale r a) = scale (f.left.appTop r) (specialize f a) := by
  unfold specialize scale
  rw [times_pull, times_comp]
  have w : onLine f ≫ structureMap (line S) Y.hom = structureMap (line S) T.hom ≫ f.left :=
    pullback.lift_snd _ _ _
  exact congrArg (fun z => times z (specialize f a)) (congrArg (fun g => g.appTop r) w)

lemma specialize_add (f : T ⟶ Y) (a b : Maps E F Y) :
    specialize f (a + b) = specialize f a + specialize f b := by
  unfold specialize
  rw [Functor.map_add, Preadditive.add_comp, Preadditive.comp_add]
end

variable {E F : (line S).left.Modules} {i : U ⟶ S}

structure AffineEquations (E F : (line S).left.Modules) (i : U ⟶ S) where
  m : ℕ
  n : ℕ
  d : Fin n → Fin m → Γ(U, ⊤)
  c : ∀ (T : Over U) [IsAffine T.left], Maps E F ((Over.map i).obj T) ≃ Solution d T
  nat : ∀ {T Y : Over U} [IsAffine T.left] [IsAffine Y.left] (f : T ⟶ Y)
    (a : Maps E F ((Over.map i).obj Y)) k,
      (c T (specialize ((Over.map i).map f) a)).val k = f.left.appTop ((c Y a).val k)
  add : ∀ (T : Over U) [IsAffine T.left] (a b : Maps E F ((Over.map i).obj T)),
    (c T (a + b)).val = (c T a).val + (c T b).val
  smul : ∀ (T : Over U) [IsAffine T.left] (r : Γ(T.left, ⊤))
    (a : Maps E F ((Over.map i).obj T)) k, (c T (scale r a)).val k = r * (c T a).val k

theorem allEquations [IsAffine U] (D : AffineEquations E F i) :
    Nonempty (Equations E F i) := by
  obtain ⟨e,he,heq⟩ := extendCoordinates (R := homFamily E F) (i := i) D.d D.c D.nat
  change ∀ (T : Over U), Maps E F ((Over.map i).obj T) ≃ Solution D.d T at e
  change ∀ {T Y : Over U} (f : T ⟶ Y) (a : Maps E F ((Over.map i).obj Y)) k,
    (e T (specialize ((Over.map i).map f) a)).val k = f.left.appTop ((e Y a).val k) at he
  refine ⟨⟨D.m,D.n,D.d,e,he,?_,?_⟩⟩
  · intro T a b
    apply vector_ext (T := T)
    intro j k
    change (inc T j).left.appTop ((e T (a+b)).val k) =
      (inc T j).left.appTop ((e T a).val k + (e T b).val k)
    rw [← he, map_add, ← he, ← he, specialize_add, heq, D.add]
    rfl
  · intro T r a
    refine ⟨scale r a, ?_, fun V x => rfl⟩
    suffices h : (e T (scale r a)).val = fun k => r * (e T a).val k from congrFun h
    apply vector_ext (T := T)
    intro j k
    dsimp only
    rw [map_mul, ← he, ← he, specialize_scale, heq, D.smul]
    rfl

theorem ofAffineEquations
    (h : ∀ s : S, ∃ V : S.affineOpens, s ∈ V.1 ∧ Nonempty (AffineEquations E F V.1.ι)) :
    localEquations E F ∧ (∃ R : Representation E F, ∃ a : Maps E F R.H,
      ∀ (T : Over S) (g : T ⟶ R.H), R.classify T g = specialize g a) ∧ closedEquality E F := by
  apply ofLocalEquations
  intro s
  obtain ⟨V,hV,⟨D⟩⟩ := h s
  have : IsAffine V.1.toScheme := V.2
  exact ⟨V,hV,allEquations D⟩


section Kernel
open TensorProduct

variable {B : CommRingCat.{u}} (β : B ⟶ Γ(U, ⊤))
variable {M N : Type u} [AddCommGroup M] [Module B M] [AddCommGroup N] [Module B N]
  (d : M →ₗ[B] N)

abbrev testRing (_β : B ⟶ Γ(U, ⊤)) (T : Over U) := ↥Γ(T.left, ⊤)

local instance alg (T : Over U) : Algebra B (testRing β T) :=
  (β ≫ T.hom.appTop).hom.toAlgebra

def testMap {T Y : Over U} (f : T ⟶ Y) : testRing β Y →ₐ[B] testRing β T where
  __ := f.left.appTop.hom
  commutes' x := by
    change (β ≫ (f.left ≫ Y.hom).appTop) x = (β ≫ T.hom.appTop) x
    rw [Over.w]

abbrev testKernel (T : Over U) := (d.baseChange (testRing β T)).ker

structure KernelModel (E F : (line S).left.Modules) (i : U ⟶ S) where
  e : ∀ (T : Over U) [IsAffine T.left],
    Maps E F ((Over.map i).obj T) ≃ ↥(testKernel β d T)
  nat : ∀ {T Y : Over U} [IsAffine T.left] [IsAffine Y.left] (f : T ⟶ Y)
    (a : Maps E F ((Over.map i).obj Y)),
      (e T (specialize ((Over.map i).map f) a)).val =
        TensorProduct.map (testMap β f).toLinearMap LinearMap.id (e Y a).val
  add : ∀ (T : Over U) [IsAffine T.left] (a b : Maps E F ((Over.map i).obj T)),
    e T (a + b) = e T a + e T b
  smul : ∀ (T : Over U) [IsAffine T.left] (r : testRing β T)
    (a : Maps E F ((Over.map i).obj T)), e T (scale r a) = r • e T a

theorem equationsOfKernel [Module.Finite B M] [Module.Finite B N]
    [Module.Projective B M] [Module.Projective B N] (K : KernelModel β d E F i) :
    Nonempty (AffineEquations E F i) := by
  obtain ⟨P⟩ := frame_exists (R := ↑B) (M := M)
  obtain ⟨Q⟩ := frame_exists (R := ↑B) (M := N)
  let A := fun j k => β (equationsMatrix P Q d j k)
  refine ⟨⟨P.rank,P.rank+Q.rank,A, fun T _ =>
    (K.e T).trans (kernelCoordinates (testRing β T) P Q d), ?_, ?_, ?_⟩⟩
  · intro T Y hT hY f a k
    change P.read (testRing β T) (K.e T (specialize ((Over.map i).map f) a)).val k = _
    rw [K.nat]
    exact Frame.read_map P (testMap β f) (K.e Y a).val k
  · intro T hT a b
    exact (congrArg (fun z => (kernelCoordinates (testRing β T) P Q d z).val)
      (K.add T a b)).trans (kernelCoordinates_add (testRing β T) P Q d _ _)
  · intro T hT r a k
    exact (congrArg (fun z => (kernelCoordinates (testRing β T) P Q d z).val k)
      (K.smul T r a)).trans (congrFun (kernelCoordinates_scale (testRing β T) P Q d r _) k)
end Kernel
end GeoVolumeTwo.EtaHomParam

namespace GeoVolumeTwo.EtaHomParam

open scoped AlgebraicGeometry


theorem lineFlat (S : Scheme.{u}) : Flat (line S).hom := by
  obtain ⟨C⟩ := LineMaps.projective.1 S 1
  have : IsZariskiLocalAtSource @Flat.{u} := HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Flat)
  refine (IsZariskiLocalAtSource.iff_of_openCover (P := @Flat)
    ((line S).left.openCoverOfIsOpenCover C.opens C.cover)).mpr ?_
  intro i
  change Flat ((C.opens i).ι ≫ (line S).hom)
  obtain ⟨e,h,_⟩ := C.affineCoordinates i
  rw [← C.over i, ← h]
  infer_instance

theorem lineProper (S : Scheme.{u}) : IsProper (line S).hom :=
  SchemeFoundations.ProperProjectiveSpace.isProper S 1

theorem pullProperFlat {S T : Scheme.{u}} (f : T ⟶ S) :
    IsProper (structureMap (line S) f) ∧ Flat (structureMap (line S) f) := by
  have := lineProper S
  have := lineFlat S
  change IsProper (pullback.snd (line S).hom f) ∧ Flat (pullback.snd (line S).hom f)
  constructor <;> infer_instance

open private coherent_of_iso coherent_of_locally_coherent finite_free_coherent from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CoherentModules
open SchemeFoundations.LineBundleSpecs (internalHom)

variable {X Y : Scheme.{u}}

theorem coherent_bundle [IsLocallyNoetherian X] {M : X.Modules} (h : IsFiniteLocallyFree M) :
    IsCoherent M := by
  apply coherent_of_locally_coherent
  intro x
  obtain ⟨V,hx,n,⟨e⟩⟩ := h x
  have : IsLocallyNoetherian V.toScheme := isLocallyNoetherian_of_isOpenImmersion V.ι
  exact ⟨V,hx,coherent_of_iso e.symm (finite_free_coherent _)⟩

abbrev trivialBundle (X : Scheme.{u}) (I : Type u) : X.Modules :=
  SheafOfModules.free (R := X.ringCatSheaf) I

def shrinkFrame {M : X.Modules} {V W : X.Opens} (h : W ≤ V)
    {I : Type u} (e : M.restrict V.ι ≅ trivialBundle V.toScheme I) :
    M.restrict W.ι ≅ trivialBundle W.toScheme I := by
  let j := X.homOfLE h
  let G := Scheme.Modules.restrictFunctor j
  let pp : PreservesColimitsOfSize.{u,u} G := inferInstanceAs
    (PreservesColimitsOfSize.{u,u} (Scheme.Modules.restrictFunctor j))
  exact (Scheme.Modules.restrictFunctorCongr (show W.ι = j ≫ V.ι by simp [j]) ≪≫
    Scheme.Modules.restrictFunctorComp j V.ι).app M ≪≫ G.mapIso e ≪≫
    (@SheafOfModules.mapFreeIso _ _ _ _ _ _ _ _ _ _ _ _ G I pp.preservesColimitsOfShape (Scheme.Modules.restrictUnitIso j).symm).symm


set_option backward.isDefEq.respectTransparency false in
theorem freeHomBundle (X : Scheme.{u}) (m n : ℕ) :
    ∃ k : ℕ, Nonempty (internalHom (trivialBundle X (ULift.{u} (Fin m)))
      (trivialBundle X (ULift.{u} (Fin n))) ≅ trivialBundle X (ULift.{u} (Fin k))) := by
  let I := ULift.{u} (Fin m)
  let J := ULift.{u} (Fin n)
  let K := Σ _ : I, J
  obtain ⟨η,_,_⟩ := SchemeFoundations.FiniteLocallyFreeDualTensor.freeFrameComparison X m
  let W := trivialBundle X J
  let : HasFiniteBiproducts X.Modules := HasFiniteBiproducts.of_hasFiniteProducts
  have : HasCoproduct (fun _ : J => (SheafOfModules.unit X.ringCatSheaf : X.Modules)) :=
    ⟨⟨_,SheafOfModules.isColimitFreeCofan J⟩⟩
  let e : K ≃ ULift.{u} (Fin (Fintype.card K)) := (Fintype.equivFin K).trans Equiv.ulift.symm
  refine ⟨_, ⟨η W ≪≫ (biproduct.isoProduct (fun _ : I => W)).symm ≪≫
    biproduct.isoCoproduct (fun _ : I => W) ≪≫
    sigmaSigmaIso (fun _ : I => J) (fun _ _ => (SheafOfModules.unit X.ringCatSheaf : X.Modules)) ≪≫
    (SheafOfModules.freeFunctor (R := X.ringCatSheaf)).mapIso e.toIso⟩⟩

theorem homBundle {E F : X.Modules} (hE : IsFiniteLocallyFree E)
    (hF : IsFiniteLocallyFree F) : IsFiniteLocallyFree (internalHom E F) := by
  intro x
  obtain ⟨V,hV,m,⟨e⟩⟩ := hE x
  obtain ⟨W,hW,n,⟨f⟩⟩ := hF x
  let U := V ⊓ W
  obtain ⟨k,⟨a⟩⟩ := freeHomBundle U.toScheme m n
  exact ⟨U,⟨hV,hW⟩,k,⟨SchemeFoundations.LineBundles.homRestrictIso U.ι E F ≪≫
    SchemeFoundations.LineBundles.internalHomIso (shrinkFrame inf_le_left e)
      (shrinkFrame inf_le_right f) ≪≫ a⟩⟩

theorem pullBundle (f : Y ⟶ X) {M : X.Modules} (hM : IsFiniteLocallyFree M) :
    IsFiniteLocallyFree ((modulePullback f).obj M) := by
  intro y
  obtain ⟨V,hV,n,⟨e⟩⟩ := hM (f y)
  let G := Scheme.Modules.pullback (f ∣_ V)
  let pp : PreservesColimitsOfSize.{u,u} G := inferInstanceAs
    (PreservesColimitsOfSize.{u,u} (Scheme.Modules.pullback (f ∣_ V)))
  exact ⟨f ⁻¹ᵁ V,hV,n,⟨SchemeFoundations.LineBundles.restrictPullbackIso f V M ≪≫
    G.mapIso e ≪≫ (@SheafOfModules.mapFreeIso _ _ _ _ _ _ _ _ _ _ _ _ G (ULift.{u} (Fin n))
      pp.preservesColimitsOfShape (SchemeFoundations.LineBundles.pullbackUnitIso _).symm).symm⟩⟩

open private flatAt_on_chart from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeFlatLocus
open private relativeFlatAt_iff_base from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineRelativeFlatLocus

def freeOnChart {M : X.Modules} {V : X.Opens} (hV : IsAffineOpen V)
    {I : Type u} (e : M.restrict V.ι ≅ trivialBundle V.toScheme I) :
    tilde (ModuleCat.of Γ(X,V) (I →₀ Γ(X,V))) ≅ M.restrict hV.fromSpec := by
  let j := hV.isoSpec.inv
  let G := Scheme.Modules.restrictFunctor j
  let pp : PreservesColimitsOfSize.{u,u} G := inferInstanceAs
    (PreservesColimitsOfSize.{u,u} (Scheme.Modules.restrictFunctor j))
  exact tildeFinsupp I ≪≫
    @SheafOfModules.mapFreeIso _ _ _ _ _ _ _ _ _ _ _ _ G I pp.preservesColimitsOfShape
      (Scheme.Modules.restrictUnitIso j).symm ≪≫
    G.mapIso e.symm ≪≫ ((Scheme.Modules.restrictFunctorComp j V.ι).app M).symm

open Specs.SchemeFoundations.ProperPerfectCohomologyModel
set_option backward.isDefEq.respectTransparency false in
theorem flatBundle {A : CommRingCat.{u}} (f : X ⟶ Spec A) [Flat f] {M : X.Modules}
    (hM : IsFiniteLocallyFree M) : RelativelyFlat f M := by
  intro x
  obtain ⟨W,hx,n,⟨e⟩⟩ := hM x
  obtain ⟨V,hV,hxV,le⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens hx
  let N := ModuleCat.of Γ(X,V) (ULift.{u} (Fin n) →₀ Γ(X,V))
  let U := (⊤ : (Spec A).Opens)
  let w : V ≤ f ⁻¹ᵁ U := le_top
  let : Algebra Γ(Spec A,U) Γ(X,V) := (f.appLE U V w).hom.toAlgebra
  let : Module Γ(Spec A,U) N := Module.restrictScalars _ Γ(X,V) N
  let : IsScalarTower Γ(Spec A,U) Γ(X,V) N := IsScalarTower.restrictScalars _ _ _
  have hf : Module.Flat Γ(Spec A,U) Γ(X,V) := f.flat_appLE (isAffineOpen_top _) hV w
  obtain ⟨q,rfl⟩ : x ∈ Set.range hV.fromSpec := hV.range_fromSpec.symm ▸ hxV
  apply (flatAt_on_chart f (isAffineOpen_top _) hV w M N
    (freeOnChart hV (shrinkFrame le e)) q).mpr
  rw [relativeFlatAt_iff_base]
  have : Module.Flat Γ(X,V) N := inferInstanceAs (Module.Flat Γ(X,V) (ULift.{u} (Fin n) →₀ Γ(X,V)))
  have : Module.Flat Γ(X,V) (LocalizedModule q.asIdeal.primeCompl N) :=
    Module.Flat.trans _ (Localization q.asIdeal.primeCompl) _
  exact Module.Flat.trans _ Γ(X,V) _

theorem projectiveHomHypotheses {S : Scheme.{u}} {A : CommRingCat.{u}} [IsNoetherianRing A]
    (g : Spec A ⟶ S) (E F : (line S).left.Modules) (hE : IsFiniteLocallyFree E)
    (hF : IsFiniteLocallyFree F) :
    let p := structureMap (line S) g
    let M := internalHom ((moduleBaseChange (line S) g).obj E) ((moduleBaseChange (line S) g).obj F)
    IsProper p ∧ IsCoherent M ∧ RelativelyFlat p M := by
  intro p M
  obtain ⟨hp,hf⟩ := pullProperFlat g
  have : IsLocallyNoetherian ((baseChange g).obj (line S)).left :=
    LocallyOfFiniteType.isLocallyNoetherian p
  have hM : IsFiniteLocallyFree M := homBundle (pullBundle _ hE) (pullBundle _ hF)
  exact ⟨hp,coherent_bundle hM,flatBundle p hM⟩

end GeoVolumeTwo.EtaHomParam

namespace GeoVolumeTwo.EtaHomParam
open HomologicalComplex
open LinearAlgebraicGroups.Specs.OrderedCechComparison
open LinearAlgebraicGroups.OrderedCechComparison
open Specs.SchemeFoundations.ProperPerfectCohomologyModel
open SchemeFoundations.PerfectComplex (Cochain)


open private cechZeroCycleAugmentation from MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Cohomology.OrderedCechComparison

set_option backward.isDefEq.respectTransparency false
variable {A : CommRingCat.{u}} {X : Scheme.{u}} {J : Type u} [LinearOrder J]
  (p : X ⟶ Spec A) (U : J → X.Opens) (hU : (⨆ j, U j) = ⊤) (M : X.Modules)

def cyclesKernel (K : Cochain (↑A)) : K.cycles 0 ≅ ModuleCat.of A (K.d 0 1).hom.ker :=
  K.cyclesIsoSc' (-1) 0 1 ((ComplexShape.up ℤ).prev_eq' (show (-1 : ℤ) + 1 = 0 by decide))
    ((ComplexShape.up ℤ).next_eq' (show (0 : ℤ) + 1 = 1 by decide)) ≪≫
  (K.sc' (-1) 0 1).moduleCatCyclesIso

lemma cyclesKernel_apply (K : Cochain (↑A)) (x : K.cycles 0) :
    ((cyclesKernel K).hom x).val = K.iCycles 0 x := by
  have e := (K.sc' (-1) 0 1).moduleCatCyclesIso_hom_i
  unfold cyclesKernel
  rw [Iso.trans_hom, ModuleCat.comp_apply]
  exact (ConcreteCategory.congr_hom e _).trans
    (ConcreteCategory.congr_hom (K.cyclesIsoSc'_hom_iCycles _ _ _ _ _) x)

abbrev cechInt := (cechNat p U M).extend intEmbedding
abbrev zeroIndex : intEmbedding.f 0 = (0 : ℤ) := by simp [intEmbedding]

def augmentedKernel :
    (sectionsFunctor (Over.mk p)).obj M ≅ ModuleCat.of A ((cechInt p U M).d 0 1).hom.ker := by
  have := cechZeroCycleAugmentation_isIso (Over.mk p) U hU M
  exact asIso (cechZeroCycleAugmentation (Over.mk p) U M) ≪≫
    ((cechNat p U M).extendCyclesIso intEmbedding zeroIndex).symm ≪≫ cyclesKernel _

lemma augmentedKernel_apply (x : (sectionsFunctor (Over.mk p)).obj M) :
    ((cechNat p U M).extendXIso intEmbedding zeroIndex).hom
      (((augmentedKernel p U hU M).hom x).val) = sectionAugmentation (X := Over.mk p) U M x := by
  unfold augmentedKernel
  rw [Iso.trans_hom, Iso.trans_hom, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, cyclesKernel_apply, Iso.symm_hom, asIso_hom]
  have h := (cechNat p U M).extendCyclesIso_hom_iCycles intEmbedding zeroIndex
  rw [← ConcreteCategory.comp_apply, ← h, ModuleCat.comp_apply]
  let e := (cechNat p U M).extendCyclesIso intEmbedding zeroIndex
  refine (congrArg (fun y => (cechNat p U M).iCycles 0 y) (ConcreteCategory.congr_hom e.inv_hom_id (cechZeroCycleAugmentation (Over.mk p) U M x))).trans ?_
  exact ConcreteCategory.congr_hom ((cechNat p U M).liftCycles_i _ 1
    ((ComplexShape.up ℕ).next_eq' (show (ComplexShape.up ℕ).Rel 0 1 by decide))
    (cechZeroAugmentation_closed (Over.mk p) U M)) x

include hU in
def toSections (K : Cochain (↑A)) (a : K ⟶ cechInt p U M) (h : QuasiIso a)
    (hneg : IsZero (K.X (-1))) :
    (K.d 0 1).hom.ker ≃ₗ[A] (sectionsFunctor (Over.mk p)).obj M :=
  (LinearEquiv.ofBijective (onKernel a) (bijective_onKernel a h hneg
    ((cechNat p U M).isZero_extend_X intEmbedding (-1)
      ((ComplexShape.notMem_range_embeddingUpIntGE_iff 0 (-1)).2 (by decide))))).trans
    (augmentedKernel p U hU M).symm.toLinearEquiv

lemma toSections_apply (K : Cochain (↑A)) (a : K ⟶ cechInt p U M) (h : QuasiIso a)
    (hneg : IsZero (K.X (-1))) (x : (K.d 0 1).hom.ker) :
    sectionAugmentation (X := Over.mk p) U M (toSections p U hU M K a h hneg x) =
      ((cechNat p U M).extendXIso intEmbedding zeroIndex).hom (a.f 0 x.val) := by
  rw [← augmentedKernel_apply p U hU M]
  let e := augmentedKernel p U hU M
  have he : e.hom (e.inv (onKernel a x)) = onKernel a x := by
    rw [← ModuleCat.comp_apply, Iso.inv_hom_id, ModuleCat.id_apply]
  have he2 : e.hom (toSections p U hU M K a h hneg x) = onKernel a x := he
  rw [show (augmentedKernel p U hU M).hom (toSections p U hU M K a h hneg x) = onKernel a x from he2]
  rfl
end GeoVolumeTwo.EtaHomParam

namespace GeoVolumeTwo.EtaHomParam
open Specs.SchemeFoundations.ProperPerfectCohomologyModel
open SchemeFoundations.PerfectComplex (Cochain)
variable {A B D : CommRingCat.{u}} {X : Scheme.{u}} {J : Type u} [LinearOrder J]
  {p : X ⟶ Spec A} {U : J → X.Opens} {M : X.Modules}
  {φ : A ⟶ B} {L : Cochain (↑B)}

set_option backward.isDefEq.respectTransparency false in
def sectionsAfterExtension (hU : (⨆ j, U j) = ⊤) (hz : IsZero (L.X (-1)))
    (t : TensorComparisons p M U)
    (a : L ⟶ (extendComplex φ).obj (groundCech p U M).obj)
    (ψ : B ⟶ D) (T : BaseExtension p (φ ≫ ψ))
    (ha : QuasiIso ((extendComplex ψ).map a ≫
        (extendComplexComp φ ψ).inv.app _ ≫ (t T).hom)) :
    letI := ψ.hom.toAlgebra
    ((L.d 0 1).hom.baseChange (↑D)).ker ≃ₗ[D]
      (LinearAlgebraicGroups.Specs.OrderedCechComparison.sectionsFunctor
        (Over.mk T.structureMap)).obj (T.coefficient M) := by
  letI := ψ.hom.toAlgebra
  have hV : (⨆ j, T.cover U j) = ⊤ := by
    change (⨆ j, T.projection ⁻¹ᵁ U j) = ⊤
    exact T.projection.iSup_preimage_eq_top hU
  exact toSections T.structureMap (T.cover U) hV (T.coefficient M)
    ((extendComplex ψ).obj L) _ ha ((extension ψ).map_isZero hz)

open LinearAlgebraicGroups.Specs.OrderedCechComparison

set_option backward.isDefEq.respectTransparency false in
lemma sectionsAfterExtension_apply (hU : (⨆ j, U j) = ⊤) (hz : IsZero (L.X (-1)))
    (t : TensorComparisons p M U)
    (a : L ⟶ (extendComplex φ).obj (groundCech p U M).obj)
    (ψ : B ⟶ D) (T : BaseExtension p (φ ≫ ψ))
    (ha : QuasiIso ((extendComplex ψ).map a ≫
        (extendComplexComp φ ψ).inv.app _ ≫ (t T).hom)) :
    letI := ψ.hom.toAlgebra
    ∀ x : ((L.d 0 1).hom.baseChange (↑D)).ker,
      sectionAugmentation (X := Over.mk T.structureMap) (T.cover U) (T.coefficient M)
        (sectionsAfterExtension hU hz t a ψ T ha x) =
      ((cechNat T.structureMap (T.cover U) (T.coefficient M)).extendXIso
        intEmbedding zeroIndex).hom
        (((extendComplex ψ).map a ≫ (extendComplexComp φ ψ).inv.app _ ≫
          (t T).hom).f 0 x.val) := by
  let := ψ.hom.toAlgebra
  intro x
  exact toSections_apply T.structureMap (T.cover U) (T.projection.iSup_preimage_eq_top hU)
    (T.coefficient M) ((extendComplex ψ).obj L) _ ha ((extension ψ).map_isZero hz) x

lemma augmentation_injective (hU : (⨆ j, U j) = ⊤) :
    Function.Injective (sectionAugmentation (X := Over.mk p) U M) := by
  intro x y h
  rw [← augmentedKernel_apply p U hU M, ← augmentedKernel_apply p U hU M] at h
  apply ((ConcreteCategory.isIso_iff_bijective (augmentedKernel p U hU M).hom).mp
    inferInstance).1
  apply Subtype.ext
  exact ((ConcreteCategory.isIso_iff_bijective
    ((cechNat p U M).extendXIso intEmbedding zeroIndex).hom).mp inferInstance).1 h

end GeoVolumeTwo.EtaHomParam

namespace GeoVolumeTwo.EtaHomParam

open Specs.SchemeFoundations.ProperPerfectCohomologyModel
open SchemeFoundations.PerfectComplex (Cochain BoundedFiniteProjective)
open LinearAlgebraicGroups.Specs.OrderedCechComparison
open TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

section
variable {A B D D' : CommRingCat.{u}} {X : Scheme.{u}} {J : Type u} [LinearOrder J]
  {p : X ⟶ Spec A} {U : J → X.Opens} {M : X.Modules}
  {φ : A ⟶ B} {L : Cochain (↑B)}

/-- Use the same comparison over the neighbourhood on both tests. -/
lemma sectionsAfterExtension_natural (hU : (⨆ j, U j) = ⊤) (hz : IsZero (L.X (-1)))
    (t : TensorComparisons p M U) (ht : TensorComparisonsNatural p M U t)
    (a : L ⟶ (extendComplex φ).obj (groundCech p U M).obj)
    (ψ : B ⟶ D) (ψ' : B ⟶ D') (ρ : D ⟶ D') (h : ψ ≫ ρ = ψ')
    (T : BaseExtension p (φ ≫ ψ)) (T' : BaseExtension p (φ ≫ ψ'))
    (g : T'.scheme ⟶ T.scheme) (hg : g ≫ T.projection = T'.projection)
    (w : g ≫ T.structureMap = T'.structureMap ≫ Spec.map ρ)
    (ha : QuasiIso ((extendComplex ψ).map a ≫
        (extendComplexComp φ ψ).inv.app _ ≫ (t T).hom))
    (ha' : QuasiIso ((extendComplex ψ').map a ≫
        (extendComplexComp φ ψ').inv.app _ ≫ (t T').hom)) :
    letI := ψ.hom.toAlgebra
    letI := ψ'.hom.toAlgebra
    let r : D →ₐ[B] D' :=
      { ρ.hom with commutes' := fun b => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h) b }
    let β := (Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _
      ((Scheme.Modules.pullbackComp g T.projection ≪≫ Scheme.Modules.pullbackCongr hg).hom.app M)
    ∀ (x : ((L.d 0 1).hom.baseChange (↑D)).ker)
      (y : ((L.d 0 1).hom.baseChange (↑D')).ker),
      y.val = TensorProduct.map r.toLinearMap LinearMap.id x.val →
      sectionsAfterExtension hU hz t a ψ' T' ha' y =
        β.app ⊤ (sectionsAfterExtension hU hz t a ψ T ha x) := by
  intro r β x y hy
  apply augmentation_injective (p := T'.structureMap) (M := T'.coefficient M)
    (U := T'.cover U) (T'.projection.iSup_preimage_eq_top hU)
  exact EtaCechTransport.transport hU t ht a ψ ψ' ρ h T T' g hg w x.val y.val hy _ _
    (sectionsAfterExtension_apply hU hz t a ψ T ha x)
    (sectionsAfterExtension_apply hU hz t a ψ' T' ha' y)
end

lemma kernel_map_mem {B D D' M N : Type*} [CommRing B] [CommRing D] [CommRing D']
    [Algebra B D] [Algebra B D'] [AddCommGroup M] [Module B M] [AddCommGroup N] [Module B N]
    (d : M →ₗ[B] N) (f : D →ₐ[B] D') (x : (d.baseChange D).ker) :
    TensorProduct.map f.toLinearMap (LinearMap.id (R := B) (M := M)) x.val ∈
      (d.baseChange D').ker := by
  have h (v : D ⊗[B] M) :
      d.baseChange D' (TensorProduct.map f.toLinearMap LinearMap.id v) =
        TensorProduct.map f.toLinearMap LinearMap.id (d.baseChange D v) := by
    induction v using TensorProduct.inductionOn with
    | tmul r m => simp
    | add u v hu hv => rw [map_add, map_add, hu, hv, map_add, map_add]
  rw [LinearMap.mem_ker, h, LinearMap.mem_ker.mp x.property, map_zero]

attribute [local instance] alg

section
variable {S V : Scheme.{u}} {B : CommRingCat.{u}} (β : B ⟶ Γ(V,⊤))
  {M N : Type u} [AddCommGroup M] [Module B M] [AddCommGroup N] [Module B N]
  (d : M →ₗ[B] N) {E F : (line S).left.Modules} {i : V ⟶ S}

/-- We construct the equivalences in the direction from kernels to maps. -/
def kernelModelOfEquiv
    (e : ∀ (T : Over V) [IsAffine T.left], ↥(testKernel β d T) ≃ Maps E F ((Over.map i).obj T))
    (hn : ∀ {T Y : Over V} [IsAffine T.left] [IsAffine Y.left] (f : T ⟶ Y)
      (x : testKernel β d Y) (y : testKernel β d T),
      y.val = TensorProduct.map (testMap β f).toLinearMap LinearMap.id x.val →
      e T y = specialize ((Over.map i).map f) (e Y x))
    (ha : ∀ (T : Over V) [IsAffine T.left] (x y : testKernel β d T),
      e T (x+y) = e T x + e T y)
    (hs : ∀ (T : Over V) [IsAffine T.left] (r : testRing β T) (x : testKernel β d T),
      e T (r • x) = scale (T := (Over.map i).obj T) r (e T x)) :
    KernelModel β d E F i where
  e T _ := (e T).symm
  nat := by
    intro T Y _ _ f a
    let x := (e Y).symm a
    let y : testKernel β d T := ⟨_, kernel_map_mem d (testMap β f) x⟩
    have h : (e T).symm (specialize ((Over.map i).map f) a) = y := by
      rw [Equiv.symm_apply_eq, hn f x y rfl, Equiv.apply_symm_apply]
    exact congrArg Subtype.val h
  add := by
    intro T _ a b
    rw [Equiv.symm_apply_eq, ha, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  smul := by
    intro T _ r a
    rw [Equiv.symm_apply_eq, hs, Equiv.apply_symm_apply]
end

section
variable {S V : Scheme.{u}} {A : CommRingCat.{u}} {J : Type u} [LinearOrder J]
  (g : Spec A ⟶ S) [IsOpenImmersion g] (i : V ⟶ S) (φ : A ⟶ Γ(V,⊤))
  (E F : (line S).left.Modules)

local notation "j₀" => projection (line S) g
local notation "p₀" => structureMap (line S) g
local notation "H₀" => Specs.GeoVolumeTwo.EtaPullHom.H j₀ E F

/-- Specialize the fixed model on the affine neighbourhood and identify its
sections with the Hom sets on the actual fibre products from the statement. -/
theorem affineEquationsOfCech
    (hi : i = V.toSpecΓ ≫ Spec.map φ ≫ g)
    (hE : IsFiniteLocallyFree E) (hF : IsFiniteLocallyFree F)
    (L : Cochain (↑Γ(V,⊤))) (hL : BoundedFiniteProjective L) (hz : IsZero (L.X (-1)))
    (U : J → ((baseChange g).obj (line S)).left.Opens) (hU : (⨆ j, U j) = ⊤)
    (t : TensorComparisons p₀ H₀ U) (ht : TensorComparisonsNatural p₀ H₀ U t)
    (a : L ⟶ (extendComplex φ).obj (groundCech p₀ U H₀).obj)
    (ha : ∀ {D : CommRingCat.{u}} (ψ : Γ(V,⊤) ⟶ D) (T : BaseExtension p₀ (φ ≫ ψ)),
      QuasiIso ((extendComplex ψ).map a ≫ (extendComplexComp φ ψ).inv.app _ ≫ (t T).hom)) :
    Nonempty (AffineEquations E F i) := by
  obtain ⟨q,hq,hn⟩ := EtaAffineTests.testSquares (line S) g i φ hi
  obtain ⟨C⟩ := EtaPullHom.comparison j₀ E F hE hF
  let r := fun T : Over V => projection (line S) (T.hom ≫ i)
  let l := fun T : Over V => structureMap (line S) (T.hom ≫ i)
  let D (T : Over V) [IsAffine T.left] : BaseExtension p₀ (φ ≫ T.hom.appTop) :=
    ⟨_, q T, l T ≫ T.left.toSpecΓ, (hq T).2.1 inferInstance⟩
  let β := 𝟙 Γ(V,⊤)
  let d := (L.d 0 1).hom
  let σ (T : Over V) [IsAffine T.left] :
      ↥(testKernel β d T) ≃ₗ[Γ(T.left,⊤)]
        (sectionsFunctor (Over.mk (D T).structureMap)).obj ((D T).coefficient H₀) :=
    sectionsAfterExtension hU hz t a T.hom.appTop (D T) (ha _ _)
  let e (T : Over V) [IsAffine T.left] :
      ↥(testKernel β d T) ≃ Maps E F ((Over.map i).obj T) :=
    (σ T).toEquiv.trans (C.image (q T) (r T) (hq T).1)
  have := (hL.2 0).1
  have := (hL.2 0).2
  have := (hL.2 1).1
  have := (hL.2 1).2
  refine equationsOfKernel β d (kernelModelOfEquiv β d e ?_ ?_ ?_)
  · intro T Y hT hY f x y hy
    let b := (Over.map i).map f
    let u := onLine b
    have hr : u ≫ r Y = r T := onLineProj b
    have hl : u ≫ l Y = l T ≫ f.left := pullback.lift_snd _ _ _
    obtain ⟨hg,w⟩ := hn f u hr hl
    have he : Y.hom.appTop ≫ f.left.appTop = T.hom.appTop := by
      rw [← Scheme.Hom.comp_appTop, Over.w]
    have hs := sectionsAfterExtension_natural hU hz t ht a Y.hom.appTop T.hom.appTop
      f.left.appTop he (D Y) (D T) u hg w (ha _ _) (ha _ _) x y hy
    change C.image (q T) (r T) (hq T).1 (σ T y) = _
    refine (congrArg (C.image (q T) (r T) (hq T).1) hs).trans ?_
    exact C.natural (q Y) (r Y) (hq Y).1 u (q T) (r T) (hq T).1 hg hr (σ Y x)
  · intro T hT x y
    change C.image (q T) (r T) (hq T).1 (σ T (x + y)) = _
    rw [map_add]
    exact C.add (q T) (r T) (hq T).1 (σ T x) (σ T y)
  · intro T hT c x
    change C.image (q T) (r T) (hq T).1 (σ T (c • x)) = _
    have hs : σ T (c • x) = (l T).appTop c •
        (show Γ(((D T).coefficient H₀),⊤) from σ T x) := by
      rw [map_smul]
      change (((Scheme.ΓSpecIso Γ(T.left,⊤)).inv ≫ (D T).structureMap.appTop) c) •
        (show Γ(((D T).coefficient H₀),⊤) from σ T x) = _
      exact congrArg (fun v : Γ(T.left,⊤) ⟶ Γ((D T).scheme,⊤) =>
        v c • (show Γ(((D T).coefficient H₀),⊤) from σ T x)) (hq T).2.2
    rw [hs]
    ext W v
    exact C.scale (q T) (r T) (hq T).1 ((l T).appTop c) (σ T x) W v
end

theorem representable : Specs.GeoVolumeTwo.EtaHomParam.statement.{u} := by
  intro S _ E F hE hF
  apply ofAffineEquations
  intro s
  obtain ⟨A,hA,g,hg,z,_,shrink⟩ := EtaAffineTests.neighbourhood s
  obtain ⟨hp,hM,hflat⟩ := projectiveHomHypotheses g E F hE hF
  obtain ⟨c,hc,model⟩ := localCechModel (structureMap (line S) g)
    (Specs.GeoVolumeTwo.EtaPullHom.H (projection (line S) g) E F) hM hflat z
  obtain ⟨W,hs,φ,hu,hi⟩ := shrink c hc
  obtain ⟨L,k,U,hL,hz,hU,_,t,a,ht,ha⟩ := model φ hu
  exact ⟨W,hs,affineEquationsOfCech g W.1.ι φ E F hi hE hF L hL hz U hU t ht a ha⟩

end GeoVolumeTwo.EtaHomParam
