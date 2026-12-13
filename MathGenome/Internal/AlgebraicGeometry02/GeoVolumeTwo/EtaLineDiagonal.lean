import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaLineDiagonal
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SectionDenominators
import Mathlib.RingTheory.Flat.TorsionFree
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FiniteTypeModuleExtension
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaLineSections
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RepresentableProjectivePoints
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open Specs.SchemeFoundations.RepresentableProjectivePoints
open Specs.SchemeFoundations.RelativeProjectiveSpace (StandardCharts)
open Specs.SchemeFoundations.ProjTwistingLine (restrictModule restrictRing)
open SchemeFoundations.LineBundleSpecs (restrictSection tensorSection nonvanishing)
open Specs.GeoVolumeTwo.EtaLineSections
universe u
noncomputable section
namespace GeoVolumeTwo.EtaLineDiagonal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open private coefficient_bijective coefficient_spec coefficient coefficient_self
  coefficient_basicOpen cover_of_generates from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RepresentableProjectivePoints
open private moduleHom_naturality restrictModule_smul from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjTwistingLine
open private tensorSection_smul from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles

variable {A : CommRingCat.{u}} {X : Scheme.{u}} {r s : ℕ}

theorem chartAffine (q : Tuple (line A).left 1) (C : StandardCharts (Spec A) 1)
    (h : HasChartCoordinates C q (𝟙 (line A))) (i : Fin 2) :
    IsAffineOpen (nonvanishing (q.sectionAt i)) := by
  obtain ⟨hU, _⟩ := h i
  change nonvanishing (q.sectionAt i) = C.opens i at hU
  rw [hU]
  obtain ⟨e, _⟩ := C.affineCoordinates i
  exact IsAffine.of_isIso ((C.affineIso i) ≪≫ e).hom

private def scalar (p : X ⟶ Spec A) (U : X.Opens) : A →+* Γ(X, U) :=
  ((Scheme.ΓSpecIso A).inv ≫ p.appLE ⊤ U le_top).hom

private theorem res_scalar (p : X ⟶ Spec A) (U : X.Opens) (a : A) :
    restrictRing (le_top : U ≤ ⊤) (scalar p ⊤ a) = scalar p U a := by
  change (((Scheme.ΓSpecIso A).inv ≫ p.appLE ⊤ ⊤ le_top) ≫
    X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom a = _
  rw [Category.assoc, Scheme.Hom.appLE_map]
  rfl

private theorem res_sum (p : X ⟶ Spec A) (U : X.Opens) {G : X.Modules}
    (v : Fin r → Γ(G, ⊤)) (a : Fin r → A) :
    restrictModule (le_top : U ≤ ⊤) (∑ j, scalar p ⊤ (a j) • v j) =
      ∑ j, scalar p U (a j) • restrictModule le_top (v j) := by
  have h : ∀ t : Fin r → Γ(G, ⊤),
      restrictModule (le_top : U ≤ ⊤) (∑ j, t j) =
      ∑ j, restrictModule (le_top : U ≤ ⊤) (t j) :=
    fun t => map_sum (G.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom t _
  simp only [h, restrictModule_smul, res_scalar]

private theorem res_product {H L G : X.Modules} (e : tensor H L ≅ G)
    (U : X.Opens) (w : Γ(H, ⊤)) (x : Γ(L, ⊤))
    (t : Γ(L, U)) (a : Γ(X, U)) (ha : a • t = restrictModule le_top x) :
    restrictModule (le_top : U ≤ ⊤) (e.hom.app ⊤ (tensorSection H L ⊤ w x)) =
      a • e.hom.app U (tensorSection H L U (restrictModule le_top w) t) := by
  rw [moduleHom_naturality]
  have ht := SchemeFoundations.LineBundles.restrictSection_tensorSection
    (homOfLE (le_top : U ≤ ⊤)) w x
  change restrictModule _ _ = tensorSection H L U (restrictModule le_top w)
    (restrictModule le_top x) at ht
  have hs := tensorSection_smul U 1 a (restrictModule le_top w) t
  rw [one_smul, one_mul] at hs
  rw [ht, ← ha]
  exact (congrArg (e.hom.app U) hs).trans (e.hom.app_smul _ _)

section
variable {R E : Type u} [CommRing R] [AddCommGroup E] [Module R E]

def evaluate (v : Fin r → E) : (Fin r → R) →ₗ[R] E where
  toFun a := ∑ j, a j • v j
  map_add' a b := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c a := by simp [Finset.smul_sum, mul_smul]

def columns (M : Fin r → Fin s → R) : (Fin s → R) →ₗ[R] (Fin r → R) where
  toFun b j := ∑ l, M j l * b l
  map_add' a b := by ext; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c a := by ext; simp [Finset.mul_sum, mul_left_comm]

theorem evaluate_columns (v : Fin r → E) (M : Fin r → Fin s → R)
    (h : ∀ l, (∑ j, M j l • v j) = 0) (b : Fin s → R) :
    evaluate v (columns M b) = 0 := by
  change (∑ j, (∑ l, M j l * b l) • v j) = 0
  simp only [Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun l _ => ?_
  simp only [mul_comm _ (b l), mul_smul, ← Finset.smul_sum, h, smul_zero]

theorem split_of_exact [Module.Projective R E]
    (m : (Fin s → R) →ₗ[R] (Fin r → R)) (ev : (Fin r → R) →ₗ[R] E)
    (hi : Function.Injective m) (hs : Function.Surjective ev)
    (he : ∀ a, ev a = 0 ↔ ∃ b, m b = a) :
    ∃ d : (Fin r → R) →ₗ[R] (Fin s → R), ∀ b, d (m b) = b := by
  obtain ⟨g, hg⟩ := ev.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs)
  let f := LinearMap.id - g.comp ev
  have hf : ∀ a, f a ∈ LinearMap.range m := by
    intro a
    apply (he _).mp
    change ev (a - g (ev a)) = 0
    rw [map_sub, show ev (g (ev a)) = ev a from DFunLike.congr_fun hg (ev a), sub_self]
  let e := LinearEquiv.ofInjective m hi
  refine ⟨e.symm.toLinearMap.comp (f.codRestrict _ hf), fun b => ?_⟩
  apply e.injective
  change e (e.symm _) = e b
  rw [e.apply_symm_apply]
  apply Subtype.ext
  change m b - g (ev (m b)) = m b
  rw [(he _).mpr ⟨b, rfl⟩, map_zero, sub_zero]
end

theorem diagonal_zero (p : X ⟶ Spec A) (q : Tuple X 1) {H G : X.Modules}
    (e : tensor H q.line.val ≅ G) (v : Fin r → Γ(G, ⊤)) (w : Fin s → Γ(H, ⊤))
    (M : Fin r → Fin s → Fin 2 → A)
    (hm : ∀ j, (∑ i, scalar p ⊤ (M i j 0) • v i) =
        e.hom.app ⊤ (tensorSection H q.line.val ⊤ (w j) (q.sectionAt 1)) ∧
      (∑ i, scalar p ⊤ (M i j 1) • v i) =
        -e.hom.app ⊤ (tensorSection H q.line.val ⊤ (w j) (q.sectionAt 0)))
    (U : X.Opens) (t : Γ(q.line.val, U)) (z : Fin 2 → Γ(X, U))
    (hz : ∀ k, z k • t = restrictModule le_top (q.sectionAt k)) (b : Fin s → Γ(X, U)) :
    evaluate (fun j => restrictModule (le_top : U ≤ ⊤) (v j))
      (columns (fun j l => ∑ k, scalar p U (M j l k) * z k) b) = 0 := by
  apply evaluate_columns
  intro l
  have h0 := res_sum p U v (fun j => M j l 0)
  have h1 := res_sum p U v (fun j => M j l 1)
  have hn : ∀ a : Γ(G, ⊤), restrictModule (le_top : U ≤ ⊤) (-a) =
      -restrictModule (le_top : U ≤ ⊤) a :=
    fun a => map_neg (G.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom a
  rw [(hm l).1, res_product e U _ _ t _ (hz 1)] at h0
  rw [(hm l).2, hn, res_product e U _ _ t _ (hz 0)] at h1
  simp only [Fin.sum_univ_two, add_smul, Finset.sum_add_distrib,
    mul_comm _ (z 0), mul_comm _ (z 1), mul_smul, ← Finset.smul_sum]
  rw [← h0, ← h1, smul_neg, smul_comm (z 0) (z 1), add_neg_cancel]

open private affine_sections_linearEquiv from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FiniteTypeModuleExtension
open private shrink from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.QCoh

theorem locallyFreeOfRestrictIso {Y : Scheme.{u}} (f : Y ⟶ X) [IsOpenImmersion f]
    {G : X.Modules} (hG : IsFiniteLocallyFree G) {D : Y.Modules}
    (e : D ≅ G.restrict f) : IsFiniteLocallyFree D := by
  intro y
  obtain ⟨V, hy, n, hv⟩ := hG (f y)
  let W := f ⁻¹ᵁ V
  have h : Set.range (W.ι ≫ f) ⊆ Set.range V.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨a, rfl⟩
    exact a.property
  obtain ⟨g⟩ := shrink h hv
  exact ⟨W, hy, n, ⟨(Scheme.Modules.restrictFunctor W.ι).mapIso e ≪≫
    ((Scheme.Modules.restrictFunctorComp W.ι f).app G).symm ≪≫ g⟩⟩

theorem projectiveSections {G : X.Modules} (hG : IsFiniteLocallyFree G)
    {U : X.Opens} (hU : IsAffineOpen U) : Module.Projective Γ(X, U) Γ(G, U) := by
  have hq := SchemeFoundations.FiniteLocallyFreeDualTensor.finiteLocallyFree_isQuasicoherent G hG
  let M := (moduleSpecΓFunctor (R := Γ(X,U))).obj (G.restrict hU.fromSpec)
  let e : tilde M ≅ G.restrict hU.fromSpec := asIso (G.restrict hU.fromSpec).fromTildeΓ
  have hp := ((QCoh.finiteFree Γ(X,U) M).mp (locallyFreeOfRestrictIso _ hG e)).2
  exact Module.Projective.of_equiv' (affine_sections_linearEquiv G hU).symm

open Specs.SchemeFoundations.RelativeProjectiveSpace (CoordinateIndices)

private theorem polynomialCoordinates {I : Type u} [Unique I] (k : I)
    (U : X.Opens) (p : X ⟶ Spec A) (e : U.toScheme ≅ AffineSpace I (Spec A))
    (he : e.hom ≫ AffineSpace I (Spec A) ↘ Spec A = U.ι ≫ p) :
    ∃ F : Polynomial A ≃+* Γ(X, U),
      (∀ a, F (Polynomial.C a) = scalar p U a) ∧
      F Polynomial.X = U.topIso.hom (e.hom.appTop (AffineSpace.coord (Spec A) k)) := by
  let Y := AffineSpace I (Spec A)
  let c := (Scheme.ΓSpecIso A).inv ≫ (Y ↘ Spec A).appTop
  let g := CommRingCat.ofHom (MvPolynomial.eval₂Hom c.hom (AffineSpace.coord (Spec A) (n := I)))
  have hg : IsIso g := by
    have hi : IsIso ((Scheme.ΓSpecIso _).hom ≫ g) := by
      rw [show (Scheme.ΓSpecIso _).hom ≫ g = (AffineSpace.SpecIso I A).hom.appTop from
        (AffineSpace.SpecIso_hom_appTop (n := I) A).symm]
      infer_instance
    exact IsIso.of_isIso_comp_left (Scheme.ΓSpecIso _).hom g
  let f := g ≫ e.hom.appTop ≫ U.topIso.hom
  let D := MvPolynomial.uniqueAlgEquiv (↑A) I
  refine ⟨D.symm.toRingEquiv.trans (asIso f).commRingCatIsoToRingEquiv, fun a => ?_, ?_⟩
  · change f (D.symm (Polynomial.C a)) = _
    have hd : D.symm (Polynomial.C a) = MvPolynomial.C a :=
      D.symm_apply_eq.mpr (MvPolynomial.eval₂_C _ _ _).symm
    rw [hd]
    have hc : g (MvPolynomial.C a) = c a := MvPolynomial.eval₂_C _ _ _
    change U.topIso.hom (e.hom.appTop (g (MvPolynomial.C a))) = _
    rw [hc]
    change ((Scheme.ΓSpecIso A).inv ≫ (Y ↘ Spec A).appTop ≫ e.hom.appTop ≫ U.topIso.hom) a = _
    rw [← Scheme.Hom.comp_appTop_assoc, he, Scheme.Hom.comp_appTop, Category.assoc,
      Scheme.Opens.ι_appTop, Scheme.Opens.topIso_hom, ← Functor.map_comp]
    rfl
  · change f (D.symm Polynomial.X) = _
    have hd : D.symm Polynomial.X = MvPolynomial.X k :=
      D.symm_apply_eq.mpr (MvPolynomial.eval₂_X (Polynomial.C : A →+* Polynomial A) (fun _ : I => Polynomial.X) k).symm
    rw [hd]
    exact congrArg (fun x => U.topIso.hom (e.hom.appTop x))
      (show g (MvPolynomial.X k) = _ from MvPolynomial.eval₂_X _ _ _)

open private restrict_coefficient_eq_coordinate from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RepresentableProjectivePoints

private theorem chartPolynomial (q : Tuple (line A).left 1) (C : StandardCharts (Spec A) 1)
    (h : HasChartCoordinates C q (𝟙 (line A))) (i j : Fin 2) (hij : j ≠ i) :
    let U := nonvanishing (q.sectionAt i)
    ∃ F : Polynomial A ≃+* Γ((line A).left, U),
      (∀ a, F (Polynomial.C a) = scalar (line A).hom U a) ∧
      F Polynomial.X = coefficient q i j := by
  let k : ULift.{u} (CoordinateIndices i) := ⟨⟨j,hij⟩⟩
  let : Unique (ULift.{u} (CoordinateIndices i)) :=
    { default := k
      uniq := by
        rintro ⟨⟨a, ha⟩⟩
        apply ULift.ext
        apply Subtype.ext
        change a = j
        omega }
  obtain ⟨e, he, hc⟩ := C.affineCoordinates i
  obtain ⟨F, hf, hx⟩ := polynomialCoordinates k (C.opens i) (line A).hom
    (C.affineIso i ≪≫ e) (by rw [Iso.trans_hom, Category.assoc, he, C.over])
  have hx' : F Polynomial.X = C.coord i j := hx.trans (hc k.down)
  have heq : nonvanishing (q.sectionAt i) = C.opens i := (h i).choose
  have ht : restrictRing heq.ge (coefficient q i j) = C.coord i j :=
    restrict_coefficient_eq_coordinate h i j
  have transfer (U : (line A).left.Opens) (hU : U = C.opens i)
      (z : Γ((line A).left, U)) (hz : restrictRing hU.ge z = C.coord i j) :
      ∃ D : Polynomial A ≃+* Γ((line A).left, U),
        (∀ a, D (Polynomial.C a) = scalar (line A).hom U a) ∧ D Polynomial.X = z := by
    subst U
    change (line A).left.presheaf.map (𝟙 _) z = _ at hz
    rw [CategoryTheory.Functor.map_id] at hz
    exact ⟨F,hf,hx'.trans hz.symm⟩
  exact transfer _ heq _ ht

open private multiply_frame sections_ext from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SectionDenominators
open private nonvanishing_frame from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RepresentableProjectivePoints

private theorem chartRegular (q : Tuple (line A).left 1) (C : StandardCharts (Spec A) 1)
    (h : HasChartCoordinates C q (𝟙 (line A))) (i j : Fin 2) :
    IsRegular (coefficient q i j) := by
  by_cases he : j = i
  · rw [he, coefficient_self]
    exact isRegular_one
  obtain ⟨F, _, hx⟩ := chartPolynomial q C h i j he
  rw [← hx]
  apply (Commute.isRegular_iff (fun b => mul_comm _ b)).mpr
  intro a b hab
  apply F.symm.injective
  apply Polynomial.isRegular_X.left
  change F Polynomial.X * a = F Polynomial.X * b at hab
  simpa only [map_mul, RingEquiv.symm_apply_apply] using congrArg F.symm hab

private theorem productBijective (q : Tuple X 1) {H G : X.Modules}
    (e : tensor H q.line.val ≅ G) (i : Fin 2) :
    let U := nonvanishing (q.sectionAt i)
    Function.Bijective (fun w : Γ(H, U) =>
      e.hom.app U (tensorSection H q.line.val U w (restrictModule le_top (q.sectionAt i)))) :=
  (ConcreteCategory.bijective_of_isIso (e.hom.app _)).comp
    (multiply_frame H _ (nonvanishing_frame (q.sectionAt i)))

theorem productInjective (q : Tuple (line A).left 1) (C : StandardCharts (Spec A) 1)
    (h : HasChartCoordinates C q (𝟙 (line A))) {H G : (line A).left.Modules}
    (hG : IsFiniteLocallyFree G) (e : tensor H q.line.val ≅ G) (j : Fin 2) :
    Function.Injective (fun w : Γ(H, ⊤) =>
      e.hom.app ⊤ (tensorSection H q.line.val ⊤ w (q.sectionAt j))) := by
  intro w w' hw
  let D := fun i : ULift.{u} (Fin 2) => nonvanishing (q.sectionAt i.down)
  have hd : iSup D = ⊤ := top_unique ((cover_of_generates q).ge.trans
    (iSup_le fun i => le_iSup D (ULift.up i)))
  refine sections_ext D hd w w' ?_
  rintro ⟨i⟩
  let U := nonvanishing (q.sectionAt i)
  have hp : Module.Projective Γ((line A).left, U) Γ(G, U) :=
    projectiveSections hG (chartAffine q C h i)
  have hi : IsSMulRegular Γ(G, U) (coefficient q i j) :=
    Module.Flat.isSMulRegular_of_isRegular (chartRegular q C h i j)
  apply (productBijective q e i).injective
  apply hi
  exact (res_product e U w _ _ _ (coefficient_spec q i j)).symm.trans
    ((congrArg (restrictModule (M := G) (le_top : U ≤ ⊤)) hw).trans
      (res_product e U w' _ _ _ (coefficient_spec q i j)))

section Polynomial
open Polynomial
variable {R S : Type u} [CommRing R] [CommRing S]

theorem pencilInjective (F : Polynomial R ≃+* S) (B D : Fin r → Fin s → R)
    (h : Function.Injective (columns B)) :
    Function.Injective (columns (fun j l => F (C (B j l) + C (D j l) * Polynomial.X))) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro b hb
  have he (j : Fin r) : (∑ l, (C (B j l) * F.symm (b l) +
      C (D j l) * (Polynomial.X * F.symm (b l)))) = 0 := by
    have hj := congrArg F.symm (congrFun hb j)
    change F.symm (∑ l, F (C (B j l) + C (D j l) * Polynomial.X) * b l) = F.symm 0 at hj
    simpa only [map_sum, map_mul, RingEquiv.symm_apply_apply, map_zero, add_mul,
      mul_assoc] using hj
  have hz (n : ℕ) : ∀ l, (F.symm (b l)).coeff n = 0 := by
    induction n with
    | zero =>
      suffices (fun l => (F.symm (b l)).coeff 0) = 0 from fun l => congrFun this l
      apply h
      rw [map_zero]
      funext j
      change (∑ l, B j l * (F.symm (b l)).coeff 0) = 0
      simpa only [finsetSum_coeff, coeff_add, coeff_C_mul, coeff_X_mul_zero, mul_zero,
        add_zero, coeff_zero] using congrArg (fun p : Polynomial R => p.coeff 0) (he j)
    | succ n ih =>
      suffices (fun l => (F.symm (b l)).coeff (n+1)) = 0 from fun l => congrFun this l
      apply h
      rw [map_zero]
      funext j
      change (∑ l, B j l * (F.symm (b l)).coeff (n+1)) = 0
      simpa only [finsetSum_coeff, coeff_add, coeff_C_mul, coeff_X_mul, ih, mul_zero,
        add_zero, coeff_zero] using congrArg (fun p : Polynomial R => p.coeff (n+1)) (he j)
  funext l
  apply F.symm.injective
  rw [Pi.zero_apply, map_zero]
  exact Polynomial.ext fun n => (hz n l).trans (coeff_zero n).symm

theorem expandColumns {E : Type u} [AddCommGroup E] [Module S E] (f : R →+* S)
    (v : Fin r → E) (M : Fin r → Fin s → R) (b : Fin s → R) :
    (∑ j, f (columns M b j) • v j) =
      ∑ l, f (b l) • ∑ j, f (M j l) • v j := by
  change (∑ j, f (∑ l, M j l * b l) • v j) = _
  simp only [map_sum, map_mul, Finset.sum_smul, Finset.smul_sum, mul_comm _ (f (b _)), mul_smul]
  rw [Finset.sum_comm]
end Polynomial

open Specs.SchemeFoundations.SectionDenominators (multiply)

private def productMap {H L G : X.Modules} (e : tensor H L ≅ G) (U : X.Opens)
    (t : Γ(L, U)) : Γ(H, U) →ₗ[Γ(X, U)] Γ(G, U) :=
  LinearMap.comp (show Γ(tensor H L,U) →ₗ[Γ(X,U)] Γ(G,U) from
    { toFun := e.hom.app U, map_add' := map_add (e.hom.app U).hom,
      map_smul' := fun a x => e.hom.app_smul a x }) (multiply t)

private theorem constantInjective (p : X ⟶ Spec A) {H G : X.Modules}
    (v : Fin r → Γ(G, ⊤)) (w : Fin s → Γ(H, ⊤)) (hw : basis p w)
    (T : Γ(H, ⊤) →ₗ[Γ(X, ⊤)] Γ(G, ⊤)) (ht : Function.Injective T)
    (B : Fin r → Fin s → A)
    (hb : ∀ l, (∑ j, scalar p ⊤ (B j l) • v j) = T (w l)) :
    Function.Injective (columns B) := by
  intro a b hab
  have h := congrArg (fun c : Fin r → A => ∑ j, scalar p ⊤ (c j) • v j) hab
  simp only [expandColumns, hb, ← map_smul, ← map_sum] at h
  exact hw.1 (ht h)

private theorem diagonalInjective (q : Tuple (line A).left 1) (C : StandardCharts (Spec A) 1)
    (h : HasChartCoordinates C q (𝟙 (line A))) {H G : (line A).left.Modules}
    (hG : IsFiniteLocallyFree G) (e : tensor H q.line.val ≅ G)
    (v : Fin r → Γ(G, ⊤)) (w : Fin s → Γ(H, ⊤)) (hw : basis (line A).hom w)
    (M : Fin r → Fin s → Fin 2 → A)
    (hm : ∀ j, (∑ i, scalar (line A).hom ⊤ (M i j 0) • v i) =
        e.hom.app ⊤ (tensorSection H q.line.val ⊤ (w j) (q.sectionAt 1)) ∧
      (∑ i, scalar (line A).hom ⊤ (M i j 1) • v i) =
        -e.hom.app ⊤ (tensorSection H q.line.val ⊤ (w j) (q.sectionAt 0)))
    (i : Fin 2) :
    let U := nonvanishing (q.sectionAt i)
    Function.Injective (columns (fun j l =>
      ∑ k, scalar (line A).hom U (M j l k) * coefficient q i k)) := by
  let T := fun k => productMap e ⊤ (q.sectionAt k)
  have ht : ∀ k, Function.Injective (T k) := fun k => productInjective q C h hG e k
  let B := fun k j l => M j l k
  have hb : ∀ k, Function.Injective (columns (B k)) := by
    intro k
    fin_cases k
    · exact constantInjective _ v w hw (T 1) (ht 1) _ (fun l => (hm l).1)
    · exact constantInjective _ v w hw (-T 0)
        (fun _ _ he => ht 0 (neg_injective he)) _ (fun l => (hm l).2)
  let d : Fin 2 := if i = 0 then 1 else 0
  have hd : d ≠ i := by unfold d; fin_cases i <;> decide
  obtain ⟨F,hf,hx⟩ := chartPolynomial q C h i d hd
  have hs := pencilInjective F (B i) (B d) (hb i)
  simp only [map_add, map_mul, hf, hx] at hs
  have sum (f : Fin 2 → Γ((line A).left, nonvanishing (q.sectionAt i))) :
      ∑ k, f k = f i + f d := by
    rw [Fin.sum_univ_two]
    rcases show (i = 0 ∧ d = 1) ∨ (i = 1 ∧ d = 0) by omega with ⟨h1,h2⟩|⟨h1,h2⟩
    · rw [congrArg f h1,congrArg f h2]
    · rw [congrArg f h1,congrArg f h2,add_comm]
  dsimp only
  simp only [sum, coefficient_self, mul_one]
  exact hs

private theorem gluePair {U V : X.Opens} (h : ⊤ ≤ U ⊔ V) {G : X.Modules}
    (a : Γ(G,U)) (b : Γ(G,V))
    (hab : restrictModule (inf_le_left : U ⊓ V ≤ U) a = restrictModule inf_le_right b) :
    ∃ g : Γ(G,⊤), restrictModule le_top g = a ∧ restrictModule le_top g = b := by
  let D : Bool → X.Opens := fun t => if t then U else V
  let s : ∀ t, Γ(G,D t) := fun t => match t with
    | true => a
    | false => b
  have hd : ⊤ ≤ iSup D := h.trans (sup_le (le_iSup D true) (le_iSup D false))
  let F : TopCat.Sheaf Ab X := (SheafOfModules.toSheaf X.ringCatSheaf).obj G
  obtain ⟨g,hg,_⟩ := F.existsUnique_gluing' D ⊤ (fun _ => homOfLE le_top) hd s (by
    intro i j
    cases i <;> cases j
    · rfl
    · have swap (W : X.Opens) (hw : W = U ⊓ V) (ha : W ≤ U) (hb : W ≤ V) :
          restrictModule hb b = restrictModule ha a := by subst W; exact hab.symm
      exact swap _ (inf_comm V U) inf_le_right inf_le_left
    · exact hab
    · rfl)
  exact ⟨g,hg true,hg false⟩

private theorem eqPair {U V : X.Opens} (h : ⊤ ≤ U ⊔ V) {G : X.Modules}
    (a b : Γ(G,⊤))
    (hu : restrictModule (le_top : U ≤ ⊤) a = restrictModule le_top b)
    (hv : restrictModule (le_top : V ≤ ⊤) a = restrictModule le_top b) : a = b :=
  (show TopCat.Sheaf Ab X from (SheafOfModules.toSheaf X.ringCatSheaf).obj G).eq_of_locally_eq₂
    (homOfLE le_top) (homOfLE le_top) h a b hu hv

open private affine_denominators frame_restrict from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SectionDenominators
open private restrictModule_comp from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjTwistingLine

private abbrev chart (q : Tuple X 1) (i : Fin 2) := nonvanishing (q.sectionAt i)

private lemma covers (q : Tuple X 1) {i j : Fin 2} (hij : j ≠ i) :
    ⊤ ≤ chart q i ⊔ chart q j := by
  apply (cover_of_generates q).ge.trans
  apply iSup_le
  intro k
  rcases show k = i ∨ k = j by omega with rfl|rfl
  · exact le_sup_left
  · exact le_sup_right

private lemma restrictZero (q : Tuple (line A).left 1) (C : StandardCharts (Spec A) 1)
    (h : HasChartCoordinates C q (𝟙 (line A))) {G : (line A).left.Modules}
    (hG : IsFiniteLocallyFree G) {i j : Fin 2} (hij : j ≠ i) (g : Γ(G,⊤))
    (hg : restrictModule (le_top : chart q i ≤ ⊤) g = 0) : g = 0 := by
  have rz {U V : (line A).left.Opens} (l : V ≤ U) :
      restrictModule (M := G) l 0 = 0 := map_zero (G.presheaf.map (homOfLE l).op).hom
  apply eqPair (covers q hij)
  · rw [hg, rz]
  rw [rz]
  have hq := SchemeFoundations.FiniteLocallyFreeDualTensor.finiteLocallyFree_isQuasicoherent G hG
  have hp := projectiveSections hG (chartAffine q C h j)
  obtain ⟨k,hk⟩ := (affine_denominators hq (chartAffine q C h j) _
    (coefficient_basicOpen q j i).symm inf_le_left).2 (restrictModule le_top g) (by
      change restrictModule inf_le_left (restrictModule (le_top : chart q j ≤ ⊤) g) = _
      rw [restrictModule_comp]
      simpa only [restrictModule_comp, rz] using
        congrArg (restrictModule (M := G) (inf_le_right : chart q j ⊓ chart q i ≤ chart q i)) hg)
  have hr : IsSMulRegular Γ(G, chart q j) (coefficient q j i ^ k) :=
    Module.Flat.isSMulRegular_of_isRegular ((chartRegular q C h j i).pow k)
  exact hr (hk.trans (smul_zero _).symm)

private lemma resMap {H L G : X.Modules} (e : tensor H L ≅ G)
    {U V : X.Opens} (h : V ≤ U) (x : Γ(L, U)) (a : Γ(H,U)) :
    restrictModule h (productMap e U x a) =
      productMap e V (restrictModule h x) (restrictModule h a) := by
  change restrictModule h (e.hom.app U (tensorSection H L U a x)) = _
  rw [moduleHom_naturality]
  exact congrArg (e.hom.app V) (SchemeFoundations.LineBundles.restrictSection_tensorSection
    (homOfLE h) a x)

private theorem divideGlobal (q : Tuple X 1) {H G : X.Modules}
    (e : tensor H q.line.val ≅ G) {i j : Fin 2} (hij : j ≠ i)
    (g : Γ(G,⊤)) (y : Γ(G,chart q i))
    (hy : restrictModule le_top g = coefficient q i j • y) :
    ∃ w : Γ(H,⊤), productMap e ⊤ (q.sectionAt j) w = g := by
  let U := chart q i
  let V := chart q j
  let x := q.sectionAt j
  obtain ⟨a,ha⟩ := (productBijective q e i).2 y
  obtain ⟨b,hb⟩ := (productBijective q e j).2 (restrictModule le_top g)
  have hu : productMap e U (restrictModule le_top x) a = restrictModule le_top g := by
    rw [hy, ← ha]
    have hs := tensorSection_smul U 1 (coefficient q i j) a
      (restrictModule le_top (q.sectionAt i))
    rw [one_smul, one_mul, coefficient_spec] at hs
    exact (congrArg (e.hom.app U) hs).trans (e.hom.app_smul _ _)
  change productMap e V (restrictModule le_top x) b = restrictModule le_top g at hb
  have hframe := frame_restrict (homOfLE (inf_le_right : U ⊓ V ≤ V)) _
    (nonvanishing_frame x)
  obtain ⟨w,hw,hw'⟩ := gluePair (covers q hij) a b (by
    have he := (ConcreteCategory.bijective_of_isIso (e.hom.app (U ⊓ V))).comp
      (multiply_frame H _ hframe)
    apply he.1
    have hl := congrArg (restrictModule (M := G) (inf_le_left : U ⊓ V ≤ U)) hu
    have hr := congrArg (restrictModule (M := G) (inf_le_right : U ⊓ V ≤ V)) hb
    rw [resMap, restrictModule_comp, restrictModule_comp] at hl hr
    change productMap e _ (restrictModule inf_le_right (restrictModule (le_top : V ≤ ⊤) x)) _ =
      productMap e _ (restrictModule inf_le_right (restrictModule (le_top : V ≤ ⊤) x)) _
    rw [restrictModule_comp]
    exact hl.trans hr.symm)
  refine ⟨w,eqPair (covers q hij) _ _ ?_ ?_⟩
  · rw [resMap, hw]; exact hu
  · rw [resMap, hw']; exact hb

section Horner
open Polynomial
variable {R S E : Type u} [CommRing R] [CommRing S] [AddCommGroup E] [Module S E]

private theorem kernelByDivision (F : Polynomial R ≃+* S) (f : R →+* S)
    (hf : ∀ c, F (C c) = f c) (z : S) (hz : F Polynomial.X = z)
    (ev : (Fin r → S) →ₗ[S] E) (K : Submodule S (Fin r → S))
    (hr : IsSMulRegular E z) (hk : ∀ a ∈ K, ev a = 0)
    (hc : ∀ c : Fin r → R, ev (fun j => f (c j)) = 0 → c = 0)
    (hd : ∀ (c : Fin r → R) (y : E), ev (fun j => f (c j)) = z • y →
      ∃ d : Fin r → R, (fun j => f (c j)) + z • (fun j => f (d j)) ∈ K)
    (a : Fin r → S) (ha : ev a = 0) : a ∈ K := by
  suffices ∀ n : ℕ, ∀ b : Fin r → S, (∀ j, (F.symm (b j)).natDegree ≤ n) →
      ev b = 0 → b ∈ K from this _ a (fun j => Finset.le_sup
        (f := fun j => (F.symm (a j)).natDegree) (Finset.mem_univ j)) ha
  intro n
  induction n with
  | zero =>
    intro b h hb
    let c := fun j => (F.symm (b j)).coeff 0
    have he : b = fun j => f (c j) := by
      funext j
      rw [← hf, show C (c j) = F.symm (b j) from eq_C_of_natDegree_eq_zero
        (Nat.eq_zero_of_le_zero (h j)) |>.symm, RingEquiv.apply_symm_apply]
    rw [he] at hb ⊢
    rw [hc c hb]
    simp only [Pi.zero_apply,map_zero]
    exact K.zero_mem
  | succ n ih =>
    intro b h hb
    let c := fun j => (F.symm (b j)).coeff 0
    let t := fun j => F (F.symm (b j)).divX
    have he : b = (fun j => f (c j)) + z • t := by
      funext j
      simpa only [map_add, map_mul, hz, hf, RingEquiv.apply_symm_apply, add_comm,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, t, c] using
        (congrArg F (X_mul_divX_add (F.symm (b j)))).symm
    rw [he, map_add, map_smul] at hb
    obtain ⟨d,hd'⟩ := hd c (-ev t) (by rw [smul_neg]; exact eq_neg_of_add_eq_zero_left hb)
    let u := t - (fun j => f (d j))
    have hu : b = ((fun j => f (c j)) + z • (fun j => f (d j))) + z • u := by
      rw [he]
      unfold u
      rw [smul_sub]
      abel
    rw [hu]
    refine K.add_mem hd' (K.smul_mem _ (ih u ?_ ?_))
    · intro j
      change (F.symm (F (F.symm (b j)).divX - f (d j))).natDegree ≤ n
      rw [← hf, map_sub, RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply]
      apply (natDegree_sub_le _ _).trans
      apply max_le
      · rw [natDegree_divX_eq_natDegree_tsub_one]
        exact Nat.sub_le_iff_le_add.mpr (h j)
      · simp
    · have h0 := congrArg ev hu
      rw [map_add, hk _ hd', zero_add, map_smul, he, map_add, map_smul, hb] at h0
      exact hr (h0.symm.trans (smul_zero _).symm)
end Horner

private theorem columnLift {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
    (M : Fin r → Fin s → Fin 2 → R) (z : Fin 2 → S)
    {i j : Fin 2} (hij : j ≠ i) (hi : z i = 1) (b : Fin s → R) :
    let c := fun k => columns (fun a l => M a l k) b
    (fun a => f (c i a)) + z j • (fun a => f (c j a)) ∈
      LinearMap.range (columns (fun a l => ∑ k, f (M a l k) * z k)) := by
  refine ⟨fun l => f (b l), ?_⟩
  funext a
  have hs (t : Fin 2 → S) : ∑ k, t k = t i + t j := by
    rw [Fin.sum_univ_two]
    rcases show (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) by omega with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rfl
    · exact add_comm _ _
  change (∑ l, (∑ k, f (M a l k) * z k) * f (b l)) =
    f (∑ l, M a l i * b l) + z j * f (∑ l, M a l j * b l)
  simp only [hs, hi, mul_one, add_mul, Finset.sum_add_distrib, map_sum, map_mul,
    Finset.mul_sum, mul_comm _ (z j), mul_assoc]

private theorem diagonalRange (q : Tuple (line A).left 1) (C : StandardCharts (Spec A) 1)
    (h : HasChartCoordinates C q (𝟙 (line A))) {H G : (line A).left.Modules}
    (hG : IsFiniteLocallyFree G) (e : tensor H q.line.val ≅ G)
    (v : Fin r → Γ(G, ⊤)) (w : Fin s → Γ(H, ⊤))
    (hv : basis (line A).hom v) (hw : basis (line A).hom w)
    (M : Fin r → Fin s → Fin 2 → A)
    (hm : ∀ j, (∑ i, scalar (line A).hom ⊤ (M i j 0) • v i) =
        e.hom.app ⊤ (tensorSection H q.line.val ⊤ (w j) (q.sectionAt 1)) ∧
      (∑ i, scalar (line A).hom ⊤ (M i j 1) • v i) =
        -e.hom.app ⊤ (tensorSection H q.line.val ⊤ (w j) (q.sectionAt 0)))
    (i : Fin 2) :
    let U := chart q i
    let m := columns (fun a l => ∑ k, scalar (line A).hom U (M a l k) * coefficient q i k)
    let ev := evaluate (R := Γ((line A).left,U)) (fun a => restrictModule (le_top : U ≤ ⊤) (v a))
    ∀ a, ev a = 0 ↔ ∃ b, m b = a := by
  intro U m ev
  let p := (line A).hom
  let j : Fin 2 := if i = 0 then 1 else 0
  have hij : j ≠ i := by unfold j; fin_cases i <;> decide
  have hp := projectiveSections hG (chartAffine q C h i)
  have hr : IsSMulRegular Γ(G,U) (coefficient q i j) :=
    Module.Flat.isSMulRegular_of_isRegular (chartRegular q C h i j)
  obtain ⟨F,hf,hx⟩ := chartPolynomial q C h i j hij
  have hk : ∀ a ∈ LinearMap.range m, ev a = 0 := by
    rintro _ ⟨b,rfl⟩
    exact diagonal_zero p q e v w M hm U _ _ (coefficient_spec q i) b
  intro a
  refine ⟨?_, hk a⟩
  apply kernelByDivision F (scalar p U) hf _ hx ev (LinearMap.range m) hr hk
  · intro c hc
    have hg := restrictZero q C h hG hij _ ((res_sum p U v c).trans hc)
    apply hv.1
    simpa only [scalar, p, Pi.zero_apply, map_zero, zero_smul, Finset.sum_const_zero] using hg
  · intro c y hy
    obtain ⟨t,ht⟩ := divideGlobal q e hij _ y ((res_sum p U v c).trans hy)
    let T := if i = 0 then productMap e ⊤ (q.sectionAt j) else -productMap e ⊤ (q.sectionAt j)
    have ht' : ∃ u, T u = ∑ l, scalar p ⊤ (c l) • v l := by
      unfold T
      split
      · exact ⟨t,ht⟩
      · exact ⟨-t,by rw [LinearMap.neg_apply, map_neg, neg_neg,ht]⟩
    obtain ⟨u,hu⟩ := ht'
    obtain ⟨b,hb⟩ := hw.2 u
    have hT : ∀ l, (∑ a, scalar p ⊤ (M a l i) • v a) = T (w l) := by
      intro l
      unfold T j
      fin_cases i
      · exact (hm l).1
      · exact (hm l).2
    have hc : columns (fun a l => M a l i) b = c := by
      apply hv.1
      change (∑ a, scalar p ⊤ (columns (fun a l => M a l i) b a) • v a) = _
      change (∑ l, scalar p ⊤ (b l) • w l) = u at hb
      rw [expandColumns]
      simp only [hT, ← map_smul, ← map_sum, hb, hu]
      rfl
    have hl := columnLift (scalar p U) M (coefficient q i) hij (coefficient_self q i) b
    dsimp only at hl
    rw [hc] at hl
    exact ⟨_,hl⟩

open Specs.SchemeFoundations.ProperPerfectCohomologyModel
open LinearAlgebraicGroups.Specs.OrderedCechComparison
open LinearAlgebraicGroups.OrderedCechComparison
open private cochainFamily_diff cochainFamily tupleOpen_pair from
  MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Cohomology.OrderedCechComparison

private theorem vanishing [IsArtinianRing A] [IsLocalRing A] (H : (line A).left.Modules)
    (hh : IsFiniteLocallyFree H) (hz : special H) :
    IsZero ((baseCohomology (line A).hom ⊤ 1).obj H) := by
  let p := (line A).hom
  let T : BaseExtension p (𝟙 A) := ⟨_,𝟙 _,p,by rw [Spec.map_id]; exact IsPullback.id_horiz p⟩
  have h := ((EtaLineSections.sections A H hh hz).2 T).1
  let e : T.coefficient H ≅ H := (Scheme.Modules.pullbackId _).app H
  have h' := h.of_iso ((cohomology ⊤ 1).mapIso e.symm)
  have hs := ModuleCat.isZero_iff_subsingleton.mp h'
  exact ModuleCat.isZero_iff_subsingleton.mpr hs

private theorem overlapDifference (p : X ⟶ Spec A) [IsSeparated p]
    {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hc : ⊤ ≤ U ⊔ V)
    (H : X.Modules) (hh : H.IsQuasicoherent) (hz : IsZero ((baseCohomology p ⊤ 1).obj H))
    (y : Γ(H,U ⊓ V)) :
    ∃ (a : Γ(H,U)) (b : Γ(H,V)),
      restrictModule (inf_le_right : U ⊓ V ≤ V) b - restrictModule inf_le_left a = y := by
  classical
  let I := ULift.{u} (Fin 2)
  let D : I → X.Opens := fun i => if i.down = 0 then U else V
  let e : Fin 2 ↪o I := OrderEmbedding.ofStrictMono ULift.up (fun _ _ h => h)
  have hd : iSup D = ⊤ := top_unique (hc.trans (sup_le (le_iSup D (e 0)) (le_iSup D (e 1))))
  have ha : ∀ i, IsAffineOpen (D i) := by intro i; unfold D; split <;> assumption
  obtain ⟨cmp,_⟩ := SchemeFoundations.AffineCoverCohomology.separatedCoverComparison p D hd ha
  let K := SheafCech (X := Over.mk p) D H
  have h1 : IsZero (K.homology 1) := hz.of_iso (cmp H hh 1).symm
  have hex : (K.sc' 0 1 2).Exact :=
    (K.exactAt_iff' 0 1 2 ((ComplexShape.up ℕ).prev_eq' (by decide)) ((ComplexShape.up ℕ).next_eq' (by decide))).mp ((K.exactAt_iff_isZero_homology 1).mpr h1)
  have h2 : IsZero (K.X 2) := isZero_sheafCech_X_of_card_le (X := Over.mk p) D H 2
    (by simp [I])
  have he : tupleOpen D e = U ⊓ V := tupleOpen_pair (Over.mk p) D e
  let t : Γ(H,tupleOpen D e) := restrictModule he.le y
  let z : K.X 1 := fun d => if h : d = e then h.symm ▸ t else 0
  have hze : z e = t := by simp [z]
  obtain ⟨x,hx⟩ := (ShortComplex.moduleCat_exact_iff _).mp hex z
    ((ModuleCat.isZero_iff_subsingleton.mp h2).elim _ _)
  change K.d 0 1 x = z at hx
  have hy := congrFun hx e
  rw [cochainFamily_diff, hze] at hy
  let a := cochainFamily (Over.mk p) D H x (e 0)
  let b := cochainFamily (Over.mk p) D H x (e 1)
  refine ⟨a,b,?_⟩
  have aux (W : X.Opens) (hw : W = U ⊓ V)
      (h : restrictModule (hw.le.trans inf_le_right) b -
        restrictModule (hw.le.trans inf_le_left) a = restrictModule hw.le y) :
      restrictModule (inf_le_right : U ⊓ V ≤ V) b - restrictModule inf_le_left a = y := by
    subst W
    exact h.trans (SchemeFoundations.LineBundles.restrictSection_self _)
  exact aux _ he hy

private lemma resAdd {G : X.Modules} {U V : X.Opens} (h : V ≤ U) (a b : Γ(G,U)) :
    restrictModule h (a + b) = restrictModule h a + restrictModule h b :=
  map_add (G.presheaf.map (homOfLE h).op).hom a b

private lemma resSub {G : X.Modules} {U V : X.Opens} (h : V ≤ U) (a b : Γ(G,U)) :
    restrictModule h (a - b) = restrictModule h a - restrictModule h b :=
  map_sub (G.presheaf.map (homOfLE h).op).hom a b

/-- A section on the chart is a global section modulo a multiple
of the chart parameter, with control on the complementary open. -/
private theorem removePole (p : X ⟶ Spec A) [IsSeparated p] (q : Tuple X 1)
    {H G : X.Modules} (hh : H.IsQuasicoherent) (hz : IsZero ((baseCohomology p ⊤ 1).obj H))
    (e : tensor H q.line.val ≅ G) {i j : Fin 2} (hij : j ≠ i)
    (hi : IsAffineOpen (chart q i)) (hj : IsAffineOpen (chart q j))
    (y : Γ(G,chart q i)) :
    ∃ (g : Γ(G,⊤)) (t : Γ(G,chart q i)), y = restrictModule le_top g + coefficient q i j • t := by
  let U := chart q i
  let V := chart q j
  let W := U ⊓ V
  let x := q.sectionAt j
  let B := fun (Z : X.Opens) => productMap e Z (restrictModule le_top x)
  have hr (Z : X.Opens) (h : W ≤ Z) (a : Γ(H,Z)) :
      restrictModule h (B Z a) = B W (restrictModule h a) := by
    unfold B
    rw [resMap, restrictModule_comp]
  have hframe := frame_restrict (homOfLE (inf_le_right : W ≤ V)) _
    (nonvanishing_frame x)
  have hw : Function.Bijective (B W) := by
    have he := (ConcreteCategory.bijective_of_isIso (e.hom.app W)).comp
      (multiply_frame H _ hframe)
    change Function.Bijective (productMap e W
      (restrictModule inf_le_right (restrictModule (le_top : V ≤ ⊤) x))) at he
    rw [restrictModule_comp] at he
    exact he
  obtain ⟨w,hw'⟩ := hw.2 (restrictModule inf_le_left y)
  obtain ⟨a,b,hab⟩ := overlapDifference p hi hj (covers q hij) H hh hz w
  obtain ⟨g,hg,_⟩ := gluePair (covers q hij) (y + B U a) (B V b) (by
    rw [resAdd, hr, hr, ← hw', ← hab, map_sub, sub_add_cancel])
  let t := productMap e U (restrictModule le_top (q.sectionAt i)) a
  have ht : B U a = coefficient q i j • t := by
    have hs := tensorSection_smul U 1 (coefficient q i j) a
      (restrictModule le_top (q.sectionAt i))
    rw [one_smul, one_mul, coefficient_spec] at hs
    exact (congrArg (e.hom.app U) hs).trans (e.hom.app_smul _ _)
  exact ⟨g,-t,by rw [hg, ht, smul_neg, add_neg_cancel_right]⟩

open private coefficient_mul from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RepresentableProjectivePoints

private theorem generateChart (q : Tuple X 1) {G : X.Modules} (hq : G.IsQuasicoherent)
    {i j : Fin 2} (hij : j ≠ i) (hj : IsAffineOpen (chart q j))
    (K : Submodule Γ(X,chart q i) Γ(G,chart q i))
    (glob : ∀ g : Γ(G,⊤), restrictModule le_top g ∈ K)
    (step : ∀ y : Γ(G,chart q i), ∃ (g : Γ(G,⊤)) (t : Γ(G,chart q i)),
      y = restrictModule le_top g + coefficient q i j • t)
    (y : Γ(G,chart q i)) : y ∈ K := by
  let U := chart q i
  let V := chart q j
  let W := U ⊓ V
  let l : W ≤ U := inf_le_left
  let r : W ≤ V := inf_le_right
  let z := coefficient q i j
  let d := coefficient q j i
  let c := restrictRing r d
  have hcz : c * restrictRing l z = 1 := by
    have h := coefficient_mul q i j i l r
    rw [coefficient_self] at h
    exact h.trans (map_one (X.presheaf.map (homOfLE l).op).hom)
  have hW : W = X.basicOpen d := (inf_comm U V).trans (coefficient_basicOpen q j i).symm
  obtain ⟨n,b,hb⟩ := (affine_denominators hq hj d hW r).1 (restrictModule l y)
  change restrictModule r b = c ^ n • restrictModule l y at hb
  induction n generalizing y b with
  | zero =>
    rw [pow_zero, one_smul] at hb
    obtain ⟨g,hg,_⟩ := gluePair (covers q hij) y b hb.symm
    exact hg ▸ glob g
  | succ n ih =>
    obtain ⟨g,t,ht⟩ := step y
    rw [ht]
    refine K.add_mem (glob g) (K.smul_mem _ (ih t (b - d ^ (n+1) • restrictModule le_top g) ?_))
    have hc : restrictRing r (d ^ (n+1)) = c ^ (n+1) :=
      map_pow (X.presheaf.map (homOfLE r).op).hom d _
    rw [resSub, restrictModule_smul, hc, restrictModule_comp, hb, ht, resAdd,
      restrictModule_comp, restrictModule_smul, smul_add, add_sub_cancel_left,
      smul_smul, pow_succ, mul_assoc, hcz, mul_one]

private theorem surjectiveEval [IsArtinianRing A] [IsLocalRing A]
    (q : Tuple (line A).left 1) (C : StandardCharts (Spec A) 1)
    (h : HasChartCoordinates C q (𝟙 (line A))) {H G : (line A).left.Modules}
    (hH : IsFiniteLocallyFree H) (hG : IsFiniteLocallyFree G) (hz : special H)
    (e : tensor H q.line.val ≅ G) (v : Fin r → Γ(G, ⊤)) (hv : basis (line A).hom v)
    (i : Fin 2) :
    let U := chart q i
    Function.Surjective (evaluate (R := Γ((line A).left,U))
      (fun a => restrictModule (le_top : U ≤ ⊤) (v a))) := by
  intro U y
  have hp : IsProper (line A).hom := SchemeFoundations.ProperProjectiveSpace.isProper (Spec A) 1
  have hh := SchemeFoundations.FiniteLocallyFreeDualTensor.finiteLocallyFree_isQuasicoherent H hH
  have hg := SchemeFoundations.FiniteLocallyFreeDualTensor.finiteLocallyFree_isQuasicoherent G hG
  let j : Fin 2 := if i = 0 then 1 else 0
  have hij : j ≠ i := by unfold j; fin_cases i <;> decide
  let ev := evaluate (R := Γ((line A).left,U)) (fun a => restrictModule (le_top : U ≤ ⊤) (v a))
  refine generateChart q hg hij (chartAffine q C h j) (LinearMap.range ev) ?_
    (removePole (line A).hom q hh (vanishing H hH hz) e hij (chartAffine q C h i)
      (chartAffine q C h j)) y
  intro g
  obtain ⟨c,rfl⟩ := hv.2 g
  exact ⟨_, (res_sum (line A).hom U v c).symm⟩

/-- Exactness on each chart of the signed diagonal presentation.
The two-chart Čech argument needs only the vanishing for H on the original
line. Polynomial division replaces pushing forward on the product. -/
theorem chartExact : Specs.GeoVolumeTwo.EtaLineDiagonal.chartExact.{u} := by
  intro A _ _ q hq H G hH hG hz _ e r s v w M p f hv hw hm i U x
  obtain ⟨C,_,h⟩ := hq
  have hu := chartAffine q C h i
  refine ⟨hu, coefficient_bijective q i le_rfl, coefficient q i, coefficient_spec q i, ?_⟩
  let m := columns (fun a l => ∑ k, scalar p U (M a l k) * coefficient q i k)
  let ev := evaluate (R := Γ((line A).left,U)) (fun a => restrictModule (le_top : U ≤ ⊤) (v a))
  have hp := projectiveSections hG hu
  have hi := diagonalInjective q C h hG e v w hw.1 M hm i
  have hs := surjectiveEval q C h hH hG hz e v hv.1 i
  have he := diagonalRange q C h hG e v w hv.1 hw.1 M hm i
  exact ⟨split_of_exact m ev hi hs he, hs, he⟩

end GeoVolumeTwo.EtaLineDiagonal
