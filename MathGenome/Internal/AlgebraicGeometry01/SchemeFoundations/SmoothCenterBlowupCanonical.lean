import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.SmoothCenterBlowupCanonical
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ConormalDifferentialSequence
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeDifferentialSheaf
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothCenterBlowupCharts
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import Mathlib.RingTheory.LocalProperties.Submodule
import Mathlib.RingTheory.Localization.BaseChange

/-! The canonical forms of the blowup of a smooth center. -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Specs.SchemeFoundations.BlowupOfIdeal (imageIdeal)
open SchemeFoundations.LineBundles
open scoped Pointwise TensorProduct
open Specs.SchemeFoundations.SmoothCenterBlowupCanonical
open Specs.SchemeFoundations.SmoothCenterBlowupCharts
open Specs.SchemeFoundations.ConormalDifferentialSequence (pullSection kernelPower)
open Specs.SchemeFoundations.RelativeDifferentialSheaf
  (exteriorPowerMap exteriorPowerMap_apply_mk)

namespace SchemeFoundations.SmoothCenterBlowupCanonical

universe u

variable {X Y S : Scheme.{u}}

open private exists_pullbackDifferential adjoint_app from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ConormalDifferentialSequence

set_option backward.isDefEq.respectTransparency false in
private def exteriorPowerPushforward {M : X.Modules} {N : Y.Modules} (f : Y ⟶ X)
    (g : M ⟶ (Scheme.Modules.pushforward f).obj N) (n : ℕ) :
    exteriorPowerPresheaf (R := X.presheaf) M.val n ⟶
      ((Scheme.Modules.pushforward f).obj (exteriorPower N n)).val := by
  let P := exteriorPowerPresheaf (R := Y.presheaf) N.val n
  let unit : P ⟶ (exteriorPower N n).val :=
    PresheafOfModules.sheafificationHomEquiv (𝟙 Y.ringCatSheaf.obj) (𝟙 _)
  let a (U : X.Opensᵒᵖ) :
      M.val.obj U ⟶ (ModuleCat.restrictScalars (f.app U.unop).hom).obj
        (N.val.obj (op (f ⁻¹ᵁ U.unop))) := g.val.app U
  refine PresheafOfModules.homMk
    { app := fun U ↦ AddCommGrpCat.ofHom
        ((exteriorPowerMap (f.app U.unop) n (a U) ≫
          (ModuleCat.restrictScalars (f.app U.unop).hom).map
            (unit.app (op (f ⁻¹ᵁ U.unop)))).hom.toAddMonoidHom)
      naturality := ?_ } ?_
  · intro U V i
    ext m
    let E := exteriorPowerPresheaf (R := X.presheaf) M.val n
    let H := ((Scheme.Modules.pushforward f).obj (exteriorPower N n)).val
    let F := ModuleCat.restrictScalars (X.presheaf.map i).hom
    let b (W : X.Opensᵒᵖ) : E.obj W ⟶ H.obj W :=
      exteriorPowerMap (f.app W.unop) n (a W) ≫
        (ModuleCat.restrictScalars (f.app W.unop).hom).map
          (unit.app (op (f ⁻¹ᵁ W.unop)))
    change (F.map (b V)) (E.map i m) = H.map i (b U m)
    suffices hh : E.map i ≫ F.map (b V) = b U ≫ H.map i from congr($(hh) m)
    apply ModuleCat.exteriorPower.hom_ext
    apply ModuleCat.AlternatingMap.ext
    intro v
    let j := ((Opens.map f.base).map i.unop).op
    change unit.app _ (exteriorPowerMap (f.app V.unop) n (a V)
      (exteriorPowerMap (X.presheaf.map i) n (M.val.map i)
        (ModuleCat.exteriorPower.mk v))) =
      (exteriorPower N n).val.map j (unit.app _ (exteriorPowerMap (f.app U.unop) n (a U)
        (ModuleCat.exteriorPower.mk v)))
    rw [exteriorPowerMap_apply_mk, exteriorPowerMap_apply_mk, exteriorPowerMap_apply_mk]
    refine Eq.trans ?_ (PresheafOfModules.naturality_apply unit j
      (ModuleCat.exteriorPower.mk (M := PresheafOfModulesOfCommRing.obj
        (R := Y.presheaf) N.val (op (f ⁻¹ᵁ U.unop))) (a U ∘ v)))
    let Q (W : X.Opensᵒᵖ) : ModuleCat Γ(Y, f ⁻¹ᵁ W.unop) :=
      PresheafOfModulesOfCommRing.obj (R := Y.presheaf) N.val (op (f ⁻¹ᵁ W.unop))
    change unit.app _ (ModuleCat.exteriorPower.mk (M := Q V) (a V ∘ (M.val.map i ∘ v))) =
      unit.app _ (exteriorPowerMap (Y.presheaf.map j) n
        (M := Q U) (N := Q V) (N.val.map j)
        (ModuleCat.exteriorPower.mk (M := Q U) (a U ∘ v)))
    rw [exteriorPowerMap_apply_mk]
    apply congrArg (fun w ↦ unit.app _ (ModuleCat.exteriorPower.mk (M := Q V) w))
    funext k
    exact PresheafOfModules.naturality_apply g.val i (v k)
  · intro U r m
    exact (exteriorPowerMap (f.app U.unop) n (a U) ≫
      (ModuleCat.restrictScalars (f.app U.unop).hom).map
        (unit.app (op (f ⁻¹ᵁ U.unop)))).hom.map_smul r m

set_option backward.isDefEq.respectTransparency false in
/-- Take the exterior power of a map out of a pulled-back module. -/
private def exteriorPowerPullback {M : X.Modules} {N : Y.Modules} (f : Y ⟶ X)
    (g : (Scheme.Modules.pullback f).obj M ⟶ N) (n : ℕ) :
    (Scheme.Modules.pullback f).obj (exteriorPower M n) ⟶ exteriorPower N n :=
  let a := Scheme.Modules.pullbackPushforwardAdjunction f
  (a.homEquiv _ _).symm
    ((PresheafOfModules.sheafificationHomEquiv (𝟙 X.ringCatSheaf.obj)).symm
      (exteriorPowerPushforward f (a.homEquiv _ _ g) n))

set_option backward.isDefEq.respectTransparency false in
private lemma exteriorPowerPullback_wedge {M : X.Modules} {N : Y.Modules} (f : Y ⟶ X)
    (g : (Scheme.Modules.pullback f).obj M ⟶ N) (n : ℕ)
    (U : X.Opens) (v : Fin n → Γ(M, U)) :
    (exteriorPowerPullback f g n).app (f ⁻¹ᵁ U)
      (pullSection f (exteriorPower M n) U (exteriorProduct M n U v)) =
    exteriorProduct N n (f ⁻¹ᵁ U)
      (fun j ↦ g.app (f ⁻¹ᵁ U) (pullSection f M U (v j))) := by
  rw [← adjoint_app, exteriorPowerPullback, Equiv.apply_symm_apply]
  let a := Scheme.Modules.pullbackPushforwardAdjunction f
  let P := exteriorPowerPresheaf (R := X.presheaf) M.val n
  let A := PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)
  let k := exteriorPowerPushforward f (a.homEquiv _ _ g) n
  let Z := (Scheme.Modules.pushforward f).obj (exteriorPower N n)
  let e : (exteriorPower M n ⟶ Z) ≃ (P ⟶ Z.val) :=
    PresheafOfModules.sheafificationHomEquiv (𝟙 X.ringCatSheaf.obj)
  let t := e.symm k
  have ht : A.unit.app P ≫ t.val = k := by
    have he : e t = A.unit.app P ≫ t.val :=
      A.homEquiv_unit P Z t
    exact he.symm.trans (e.apply_symm_apply k)
  have hw := congrArg (fun h : P ⟶ _ => h.app (op U) (ModuleCat.exteriorPower.mk
    (M := PresheafOfModulesOfCommRing.obj (R := X.presheaf) M.val (op U)) v)) ht
  rw [PresheafOfModules.comp_app, ModuleCat.comp_apply] at hw
  change t.app U (exteriorProduct M n U v) = _ at hw
  change t.app U (exteriorProduct M n U v) = _
  rw [hw]
  unfold k exteriorPowerPushforward
  change (PresheafOfModules.sheafificationHomEquiv (𝟙 Y.ringCatSheaf.obj) (𝟙 _ : exteriorPower N n ⟶ _)).app _
      (exteriorPowerMap (f.app U) n ((a.homEquiv _ _ g).val.app (op U))
        (ModuleCat.exteriorPower.mk v)) = _
  rw [exteriorPowerMap_apply_mk]
  change exteriorProduct N n (f ⁻¹ᵁ U)
    (fun j ↦ (a.homEquiv _ _ g).app U (v j)) = _
  apply congrArg (exteriorProduct N n (f ⁻¹ᵁ U))
  funext j
  exact adjoint_app f g U (v j)

/-- Pullback on differential forms, with its formula on wedges of local differentials. -/
theorem exists_determinantPullback (s : X ⟶ S) (f : Y ⟶ X) (n : ℕ) :
    ∃ δ : (Scheme.Modules.pullback f).obj (relativeDifferentialForms s n) ⟶
      relativeDifferentialForms (f ≫ s) n, IsDeterminantPullback s f n δ := by
  obtain ⟨g, hg⟩ := exists_pullbackDifferential
    SchemeFoundations.QuasiCoherentDifferentials.affine_sections f s
  refine ⟨exteriorPowerPullback f g n, fun U v ↦ ?_⟩
  let z : Fin n → Γ(Specs.SchemeFoundations.RelativeDifferentialSheaf.relativeDifferentials s, U) :=
    fun j ↦ (Specs.SchemeFoundations.RelativeDifferentialSheaf.relativeDifferential s).d (v j)
  refine (exteriorPowerPullback_wedge f g n U z).trans ?_
  apply congrArg (exteriorProduct _ n (f ⁻¹ᵁ U))
  funext j
  exact hg U (v j)

section EtaleCoordinates

open scoped TensorProduct

variable {k : Type u} [Field k] {d : ℕ}
variable (A : Type u) [CommRing A]
variable [Algebra k A] [Algebra (MvPolynomial (Fin d) k) A]
  [IsScalarTower k (MvPolynomial (Fin d) k) A]

/-- In an étale algebra over the polynomial coordinate ring, the derivatives of
the images of its variables form a basis. -/
private noncomputable def etaleCoordinateBasis
    [Algebra.FormallyEtale (MvPolynomial (Fin d) k) A] :
    Module.Basis (Fin d) A Ω[A⁄k] :=
  ((KaehlerDifferential.mvPolynomialBasis k (Fin d)).baseChange A).map
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k (MvPolynomial (Fin d) k) A)

private lemma etaleCoordinateBasis_apply
    [Algebra.FormallyEtale (MvPolynomial (Fin d) k) A] (i : Fin d) :
    etaleCoordinateBasis (k := k) (d := d) A i =
      KaehlerDifferential.D k A (algebraMap (MvPolynomial (Fin d) k) A (MvPolynomial.X i)) := by
  rw [etaleCoordinateBasis, Module.Basis.map_apply, Module.Basis.baseChange_apply,
    KaehlerDifferential.mvPolynomialBasis_apply,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
    KaehlerDifferential.mapBaseChange_tmul, one_smul, KaehlerDifferential.map_D]

/-- The polynomial chart Jacobian identity commutes with extension of scalars
to the ring of an étale chart. -/
private lemma etaleChart_topWedge (T : Finset (Fin d)) (i : Fin d) (hi : i ∈ T) :
    (_root_.exteriorPower.ιMulti A d)
        (fun j ↦ KaehlerDifferential.D k A
          (algebraMap (MvPolynomial (Fin d) k) A (chartSubstitution k T i (MvPolynomial.X j)))) =
      (algebraMap (MvPolynomial (Fin d) k) A (MvPolynomial.X i)) ^ (T.card - 1) •
        (_root_.exteriorPower.ιMulti A d)
          (fun j ↦ KaehlerDifferential.D k A
            (algebraMap (MvPolynomial (Fin d) k) A (MvPolynomial.X j))) := by
  let P := MvPolynomial (Fin d) k
  let r : CommRingCat.of P ⟶ CommRingCat.of A := CommRingCat.ofHom (algebraMap P A)
  let M := ModuleCat.of P Ω[P⁄k]
  let N := ModuleCat.of A Ω[A⁄k]
  let F := ModuleCat.restrictScalars r.hom
  let l : M →ₗ[P] F.obj N :=
    { toFun := fun x ↦ KaehlerDifferential.map k k P A x
      map_add' := (KaehlerDifferential.map k k P A).map_add
      map_smul' := fun c x ↦ by
        change KaehlerDifferential.map k k P A (c • x) =
          algebraMap P A c • KaehlerDifferential.map k k P A x
        rw [LinearMap.map_smul, IsScalarTower.algebraMap_smul A] }
  let m : M ⟶ F.obj N := @ModuleCat.ofHom P _ M (F.obj N) _ _ _ _ l
  let w := exteriorPowerMap r d m
  let x : Fin d → M := fun j ↦
    KaehlerDifferential.D k P (chartSubstitution k T i (MvPolynomial.X j))
  let y : Fin d → M := fun j ↦ KaehlerDifferential.D k P (MvPolynomial.X j)
  let c : P := MvPolynomial.X i ^ (T.card - 1)
  have h : ModuleCat.exteriorPower.mk x = c • ModuleCat.exteriorPower.mk y :=
    SmoothCenterBlowupCharts.polynomialChart_topWedge (k := k) T i hi
  have hw := (congrArg w.hom h).trans (w.hom.map_smul c (ModuleCat.exteriorPower.mk y))
  change w (ModuleCat.exteriorPower.mk x) =
    (algebraMap P A c) • w (ModuleCat.exteriorPower.mk y) at hw
  have hx := exteriorPowerMap_apply_mk r d m x
  have hy := exteriorPowerMap_apply_mk r d m y
  have hh : ModuleCat.exteriorPower.mk (M := N) (m ∘ x) =
      (algebraMap P A c) • ModuleCat.exteriorPower.mk (M := N) (m ∘ y) :=
    hx.symm.trans (hw.trans (congrArg (fun v : N.exteriorPower d ↦ (algebraMap P A c) • v) hy))
  have hm (z : P) : (m (KaehlerDifferential.D k P z) : Ω[A⁄k]) =
      KaehlerDifferential.D k A (algebraMap P A z) := KaehlerDifferential.map_D ..
  have h₁ : (m ∘ x : Fin d → N) = fun j ↦ KaehlerDifferential.D k A
      (algebraMap P A (chartSubstitution k T i (MvPolynomial.X j))) :=
    funext fun j ↦ hm _
  have h₂ : (m ∘ y : Fin d → N) = fun j ↦ KaehlerDifferential.D k A
      (algebraMap P A (MvPolynomial.X j)) :=
    funext fun j ↦ hm _
  rw [h₁, h₂] at hh
  change _root_.exteriorPower.ιMulti A d _ = algebraMap P A c •
    _root_.exteriorPower.ιMulti A d _ at hh
  rw [show algebraMap P A c = algebraMap P A (MvPolynomial.X i) ^ (T.card - 1) from map_pow _ _ _] at hh
  exact hh

end EtaleCoordinates

open private fromSpec_appLE_top from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothCenterBlowupCharts

set_option backward.isDefEq.respectTransparency false in
private lemma appLE_of_fromSpec {X Y : Scheme.{u}} {f : X ⟶ Y}
    (U : Y.affineOpens) (V : X.affineOpens) (h : V.1 ≤ f ⁻¹ᵁ U.1)
    (a : Γ(Y, U.1) ⟶ Γ(X, V.1))
    (ha : Spec.map a ≫ U.2.fromSpec = V.2.fromSpec ≫ f) :
    f.appLE U.1 V.1 h = a := by
  have hU := U.2.fromSpec_preimage_self.ge
  have hV := V.2.fromSpec_preimage_self.ge
  let A := Γ(Y, U.1)
  let D := Γ(X, V.1)
  have hc {g g' : Spec D ⟶ Y} (e : g = g')
      (hg : (⊤ : (Spec D).Opens) ≤ g ⁻¹ᵁ U.1)
      (hg' : (⊤ : (Spec D).Opens) ≤ g' ⁻¹ᵁ U.1) :
      g.appLE U.1 ⊤ hg = g'.appLE U.1 ⊤ hg' := by
    subst g'
    rfl
  have hw := hc ha
    (by rw [Scheme.Hom.comp_preimage, U.2.fromSpec_preimage_self]; simp)
    (by rw [← ha, Scheme.Hom.comp_preimage, U.2.fromSpec_preimage_self]; simp)
  rw [← Scheme.Hom.appLE_comp_appLE (Spec.map a) U.2.fromSpec U.1 ⊤ ⊤ hU le_top,
    ← Scheme.Hom.appLE_comp_appLE V.2.fromSpec f U.1 V.1 ⊤ h hV,
    fromSpec_appLE_top, fromSpec_appLE_top] at hw
  change (Scheme.ΓSpecIso A).inv ≫ (Spec.map a).appTop = _ at hw
  rw [← Scheme.ΓSpecIso_inv_naturality] at hw
  exact (cancel_mono (Scheme.ΓSpecIso D).inv).mp hw.symm

set_option backward.isDefEq.respectTransparency false in
/-- A refinement of an adapted neighborhood at a point on the blowup, with the
ring map from the corresponding polynomial chart and the substitution law. -/
private lemma exists_adaptedAffineChart {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) {d : ℕ}
    (U : X.affineOpens) (x : Fin d → Γ(X, U.1)) (T : Finset (Fin d))
    (hI : I.ideal U = Ideal.span (x '' (T : Set (Fin d))))
    (W : (B I).Opens) (y : B I) (hyW : y ∈ W) (hy : π I y ∈ U.1) :
    letI : Algebra k Γ(X, U.1) :=
      ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ s.appLE ⊤ U.1 le_top).hom.toAlgebra
    (MvPolynomial.aeval (R := k) x).toRingHom.Etale →
    ∃ (V : (B I).affineOpens) (_ : y ∈ V.1) (_ : V.1 ≤ W)
      (hV : V.1 ≤ π I ⁻¹ᵁ U.1) (j : T) (r : MvPolynomial (Fin d) k →+* Γ(B I, V.1)),
      r.Etale ∧
      (∀ p, (π I).appLE U.1 V.1 hV (MvPolynomial.aeval (R := k) x p) =
        r (chartSubstitution k T j.1 p)) := by
  intro he
  classical
  let A := Γ(X, U.1)
  let : Algebra k A :=
    ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ s.appLE ⊤ U.1 le_top).hom.toAlgebra
  let P := CommRingCat.of (MvPolynomial (Fin d) k)
  let f := U.2.fromSpec
  let t : P ⟶ A := CommRingCat.ofHom (MvPolynomial.aeval (R := k) x).toRingHom
  let g := Spec.map t
  let J := imageIdeal I f
  let J₀ := coordinateIdealSheaf k T
  obtain ⟨_, _, b, a, hb, ha, hbo, hbr, hae, _⟩ :=
    SmoothCenterBlowupCharts.smoothOverAdaptedOpen s I U x T hI he
  have hb' : IsPullback b (π J) (π I) f := hb
  have ha' : IsPullback a (π J) (π J₀) g := ha
  let : IsOpenImmersion b := hbo
  let : Etale a := hae
  obtain ⟨z, hz⟩ : y ∈ Set.range b := by rw [hbr]; exact hy
  obtain ⟨l, hl, hcover⟩ := SmoothCenterBlowupCharts.coordinateBlowupCharts k T
  obtain ⟨j, hj⟩ := hcover (a z)
  obtain ⟨hlo, hlπ, _⟩ := hl j
  let : IsOpenImmersion (l j) := hlo
  let H : (B J).Opens := a ⁻¹ᵁ (l j).opensRange
  let W' : (B I).Opens := (b ''ᵁ H) ⊓ W
  have hy' : y ∈ W' := ⟨⟨z, by exact hj, hz⟩, hyW⟩
  obtain ⟨V₀, hVa, hyV, hVle⟩ := Opens.isBasis_iff_nbhd.mp (B I).isBasis_affineOpens hy'
  let V : (B I).affineOpens := ⟨V₀, hVa⟩
  have hV : V.1 ≤ π I ⁻¹ᵁ U.1 := by
    intro v hv
    have hmem : v ∈ Set.range b := by
      obtain ⟨u, _, hu⟩ := (hVle hv).1
      exact ⟨u, hu⟩
    rwa [hbr] at hmem
  let D := Γ(B I, V.1)
  let v := V.2.fromSpec
  have hvb : Set.range v ⊆ Set.range b := by
    rw [V.2.range_fromSpec, hbr]
    exact hV
  let v' := IsOpenImmersion.lift b v hvb
  have hv' : v' ≫ b = v := IsOpenImmersion.lift_fac b v hvb
  let : IsOpenImmersion (v' ≫ b) := hv'.symm ▸ (inferInstance : IsOpenImmersion v)
  let : IsOpenImmersion v' := IsOpenImmersion.of_comp v' b
  have hvl : Set.range (v' ≫ a) ⊆ Set.range (l j) := by
    rintro p ⟨q, rfl⟩
    have hq : v q ∈ V.1 :=
      SetLike.mem_coe.mp (V.2.range_fromSpec ▸ (show v q ∈ Set.range v from ⟨q, rfl⟩))
    obtain ⟨q', hq', heq⟩ := (hVle hq).1
    have heqb : b q' = b (v' q) := heq.trans (congrArg (fun m : Spec D ⟶ B I ↦ m q) hv').symm
    change a (v' q) ∈ Set.range (l j)
    have h' : a q' ∈ Set.range (l j) := hq'
    rwa [b.isOpenEmbedding.injective heqb] at h'
  let a' := IsOpenImmersion.lift (l j) (v' ≫ a) hvl
  have ha'l : a' ≫ l j = v' ≫ a := IsOpenImmersion.lift_fac (l j) (v' ≫ a) hvl
  let : Etale (a' ≫ l j) := ha'l.symm ▸ (inferInstance : Etale (v' ≫ a))
  have ha'e : Etale a' := Etale.of_comp a' (l j)
  obtain ⟨r, hr⟩ := Spec.map_surjective a'
  have hre : r.hom.Etale := (HasRingHomProperty.Spec_iff (P := @Etale)).mp (hr ▸ ha'e)
  obtain ⟨q, hq⟩ := Spec.map_surjective (v' ≫ π J)
  have hq' : Spec.map q ≫ f = v ≫ π I := by
    rw [hq, Category.assoc, ← hb'.w, ← Category.assoc, hv']
  have hqLE : (π I).appLE U.1 V.1 hV = q := appLE_of_fromSpec U V hV q hq'
  have hc := calc
    Spec.map q ≫ g = (v' ≫ π J) ≫ g := congrArg (· ≫ g) hq
    _ = (v' ≫ a) ≫ π J₀ := by rw [Category.assoc, Category.assoc, ha'.w]
    _ = a' ≫ coordinateChartMap k T j.1 := by rw [← ha'l, Category.assoc, hlπ]
    _ = Spec.map r ≫ coordinateChartMap k T j.1 := by rw [hr]
  have hrq : t ≫ q = CommRingCat.ofHom (chartSubstitution k T j.1).toRingHom ≫ r :=
    Spec.map_injective (by simpa only [Spec.map_comp] using hc)
  refine ⟨V, hyV, hVle.trans inf_le_right, hV, j, r.hom, hre, fun p ↦ ?_⟩
  rw [hqLE]
  change q (t p) = r (chartSubstitution k T j.1 p)
  exact congrArg (fun m : P ⟶ D ↦ m p) hrq

section LineAlgebra

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

private lemma coeff_smul_basis (b : Module.Basis (Fin 1) R M) (m : M) :
    (b.repr m 0) • b 0 = m := by
  simpa using b.sum_repr m

private lemma principal_image_of_frames {q : M →ₗ[R] N}
    (b : Module.Basis (Fin 1) R M) (a : Module.Basis (Fin 1) R N)
    (r : R) (hr : r ∈ nonZeroDivisors R) (n : ℕ)
    (hq : q (b 0) = r ^ n • a 0) :
    Function.Injective q ∧
      LinearMap.range q = (Ideal.span {r} ^ n : Ideal R) • (⊤ : Submodule R N) := by
  have h (m : M) : q m = (b.repr m 0 * r ^ n) • a 0 := by
    conv_lhs => rw [← coeff_smul_basis b m]
    rw [map_smul, hq, mul_smul]
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro m hm
    rw [h] at hm
    have hz := congrArg (a.coord 0) hm
    rw [LinearMap.map_smul, (a.coord 0).map_zero] at hz
    have h₁ : a.coord 0 (a 0) = 1 := by simp [Module.Basis.coord_apply]
    rw [h₁, smul_eq_mul, mul_one] at hz
    have hc := (mem_nonZeroDivisors_iff_right.mp (pow_mem hr n)) _ hz
    rw [← coeff_smul_basis b m, hc, zero_smul]
  · rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul]
    ext y
    constructor
    · rintro ⟨m, rfl⟩
      refine ⟨(b.repr m 0) • a 0, Submodule.mem_top, ?_⟩
      change r ^ n • ((b.repr m 0) • a 0) = q m
      rw [h, ← mul_smul, mul_comm]
    · rintro ⟨z, _, rfl⟩
      refine ⟨(a.repr z 0) • b 0, ?_⟩
      change q ((a.repr z 0) • b 0) = r ^ n • z
      rw [map_smul, hq, ← mul_smul, mul_comm (a.repr z 0), mul_smul, coeff_smul_basis]

end LineAlgebra

variable {X : Scheme.{u}}

/-- Cancellation of equal powers of an invertible sheaf and its dual. -/
private def cancelDualPower (J : X.Modules) (hJ : IsLineBundle J) (n : ℕ) :
    tensor (tensorPower J n) (tensorPower (dual J) n) ≅ unit X := by
  let h := dualEvaluation X J hJ
  let ev := h.choose
  have he : IsIso ev := h.choose_spec.2
  induction n with
  | zero => exact tensorUnitLeft (unit X)
  | succ n e =>
    let P := tensorPower J n
    let Q := tensorPower (dual J) n
    let D := dual J
    change tensor (tensor P J) (tensor Q D) ≅ unit X
    exact tensorAssociator P J (tensor Q D) ≪≫
      tensorIso (Iso.refl P) ((tensorAssociator J Q D).symm ≪≫
        tensorIso (tensorSymmetry J Q) (Iso.refl D) ≪≫ tensorAssociator Q J D) ≪≫
      (tensorAssociator P Q (tensor J D)).symm ≪≫
      tensorIso e (tensorSymmetry J D ≪≫ asIso ev) ≪≫ tensorUnitLeft (unit X)

/-- Twist the identification with the image by the dual of the ideal power. -/
private def twistOfImage {W K J : X.Modules} (hJ : IsLineBundle J) (n : ℕ)
    (e : W ≅ tensor (tensorPower J n) K) :
    K ≅ tensor W (tensorPower (dual J) n) :=
  (tensorUnitLeft K).symm ≪≫
    tensorIso (cancelDualPower J hJ n).symm (Iso.refl K) ≪≫
    tensorAssociator _ _ _ ≪≫ tensorIso (Iso.refl _) (tensorSymmetry _ _) ≪≫
    (tensorAssociator _ _ _).symm ≪≫ tensorIso e.symm (Iso.refl _)

section Gluing

variable {M N L : X.Modules}

set_option backward.isDefEq.respectTransparency false in
private lemma locallyInjective {f : M ⟶ L}
    (h : ∀ (U : X.Opens) (x : X), x ∈ U →
      ∃ V : X.Opens, ∃ (_ : V ≤ U), x ∈ V ∧ Function.Injective (f.app V)) :
    ∀ U : X.Opens, Function.Injective (f.app U) := by
  intro U a b e
  apply M.isSheaf.section_ext
  intro x hx
  obtain ⟨V, hVU, hxV, hV⟩ := h U x hx
  refine ⟨V, hVU, hxV, hV ?_⟩
  let i : V ⟶ U := homOfLE hVU
  have nat (m : Γ(M, U)) : f.app V (M.presheaf.map i.op m) =
    L.presheaf.map i.op (f.app U m) :=
    congrArg (fun k : Γ(M, U) ⟶ Γ(L, V) ↦ k m) (f.mapPresheaf.naturality i.op)
  exact (nat a).trans ((congrArg (fun t ↦ L.presheaf.map i.op t) e).trans (nat b).symm)

set_option backward.isDefEq.respectTransparency false in
private lemma range_le_of_locally {f : M ⟶ L} {g : N ⟶ L}
    (h : ∀ (U : X.Opens) (x : X), x ∈ U →
      ∃ V : X.Opens, ∃ (_ : V ≤ U), x ∈ V ∧
        LinearMap.range (onSections f V) ≤ LinearMap.range (onSections g V))
    (hg : ∀ U : X.Opens, Function.Injective (g.app U)) (U : X.Opens) :
    LinearMap.range (onSections f U) ≤ LinearMap.range (onSections g U) := by
  rintro z ⟨m, rfl⟩
  classical
  choose V hV hxV hlocal using fun x : U ↦ h U x x.2
  let i (x : U) : V x ⟶ U := homOfLE (hV x)
  let t : Γ(L, U) := f.app U m
  have ht (x : U) : L.presheaf.map (i x).op t ∈ LinearMap.range (onSections g (V x)) := by
    apply hlocal x
    refine ⟨M.presheaf.map (i x).op m, ?_⟩
    exact congrArg (fun k : Γ(M, U) ⟶ Γ(L, V x) ↦ k m) (f.mapPresheaf.naturality (i x).op)
  choose b hb using ht
  have hb' (x : U) : g.app (V x) (b x) = L.presheaf.map (i x).op t := hb x
  have Hcover : U ≤ iSup V := fun x hx ↦ Opens.mem_iSup.mpr ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩
  let F : TopCat.Sheaf AddCommGrpCat.{u} X := ⟨N.presheaf, N.isSheaf⟩
  obtain ⟨n, hn, _⟩ := F.existsUnique_gluing' V U i Hcover b (by
    intro x y
    let l : V x ⊓ V y ⟶ V x := homOfLE inf_le_left
    let r : V x ⊓ V y ⟶ V y := homOfLE inf_le_right
    apply hg (V x ⊓ V y)
    have natural {T T' : X.Opens} (j : T ⟶ T') (a : Γ(N, T')) :
        g.app T (N.presheaf.map j.op a) = L.presheaf.map j.op (g.app T' a) :=
      congrArg (fun k : Γ(N, T') ⟶ Γ(L, T) ↦ k a) (g.mapPresheaf.naturality j.op)
    change g.app _ (N.presheaf.map l.op (b x)) = g.app _ (N.presheaf.map r.op (b y))
    rw [natural, natural, hb', hb']
    have he : (i x).op ≫ l.op = (i y).op ≫ r.op := Subsingleton.elim _ _
    have hh := (L.presheaf.map_comp (i x).op l.op).symm.trans
      ((congrArg L.presheaf.map he).trans (L.presheaf.map_comp (i y).op r.op))
    exact congrArg (fun u ↦ u t) hh)
  refine ⟨n, ?_⟩
  change g.app U n = t
  apply L.isSheaf.section_ext
  intro x hx
  let y : U := ⟨x, hx⟩
  refine ⟨V y, hV y, hxV y, ?_⟩
  have e := congrArg (fun k : Γ(N, U) ⟶ Γ(L, V y) ↦ k n) (g.mapPresheaf.naturality (i y).op)
  change L.presheaf.map (i y).op (g.app U n) = L.presheaf.map (i y).op t
  exact e.symm.trans ((congrArg (g.app (V y)) (hn y)).trans (hb' y))

set_option backward.isDefEq.respectTransparency false in
private def isoOfSameImage (f : M ⟶ L) (g : N ⟶ L)
    (hf : ∀ U : X.Opens, Function.Injective (f.app U))
    (hg : ∀ U : X.Opens, Function.Injective (g.app U))
    (h : ∀ U : X.Opens, LinearMap.range (onSections f U) = LinearMap.range (onSections g U)) :
    M ≅ N := by
  let e (U : X.Opens) : Γ(M, U) ≃ₗ[Γ(X, U)] Γ(N, U) :=
    (LinearEquiv.ofInjective (onSections f U) (hf U)).trans
      ((LinearEquiv.ofEq _ _ (h U)).trans (LinearEquiv.ofInjective (onSections g U) (hg U)).symm)
  have he (U : X.Opens) (m : Γ(M, U)) : g.app U (e U m) = f.app U m := by
    let t := (LinearEquiv.ofEq _ _ (h U)) (LinearEquiv.ofInjective (onSections f U) (hf U) m)
    exact congrArg Subtype.val ((LinearEquiv.ofInjective (onSections g U) (hg U)).apply_symm_apply t)
  let a : M ⟶ N :=
    ⟨PresheafOfModules.homMk
      { app := fun U ↦ AddCommGrpCat.ofHom (e U.unop).toLinearMap.toAddMonoidHom
        naturality := by
          intro U V i
          ext m
          apply hg V.unop
          change g.app V.unop (e V.unop (M.presheaf.map i m)) =
            g.app V.unop (N.presheaf.map i (e U.unop m))
          have h₁ := congrArg (fun k : Γ(M, U.unop) ⟶ Γ(L, V.unop) ↦ k m)
            (f.mapPresheaf.naturality i)
          have h₂ := congrArg (fun k : Γ(N, U.unop) ⟶ Γ(L, V.unop) ↦ k (e U.unop m))
            (g.mapPresheaf.naturality i)
          exact (he _ _).trans (h₁.trans ((congrArg (fun t ↦ L.presheaf.map i t)
            (he _ _)).symm.trans h₂.symm)) }
      (fun U r m ↦ (e U.unop).map_smul r m)⟩
  have ha : IsIso a := by
    apply Scheme.Modules.Hom.isIso_iff_isIso_app.mpr
    intro U
    exact (ConcreteCategory.isIso_iff_bijective _).mpr (e U).bijective
  exact asIso a

end Gluing

set_option maxHeartbeats 500000 in
set_option backward.isDefEq.respectTransparency false in
private lemma exists_tildeBasis {R : CommRingCat.{u}} {M : ModuleCat.{u} R}
    {n : ℕ} (b : Module.Basis (Fin n) R M) (U : (Spec R).Opens) :
    ∃ c : Module.Basis (Fin n) Γ(Spec R, U) Γ(tilde M, U),
      ∀ j, c j = tilde.toOpen M U (b j) := by
  classical
  let R₀ := ModuleCat.of R R
  let A : ModuleCat R ⥤ ModuleCat Γ(Spec R, U) :=
    tilde.functor R ⋙ SheafOfModules.evaluation (R := (Spec R).ringCatSheaf) (op U)
  let : A.Additive := by
    change (tilde.functor R ⋙ SheafOfModules.evaluation (R := (Spec R).ringCatSheaf)
      (op U)).Additive
    constructor
    intro M N f g
    change (tilde.map (f + g)).val.app (op U) =
      (tilde.map f).val.app (op U) + (tilde.map g).val.app (op U)
    rw [tilde.map_add]
    rfl
  let η (j : Fin n) : R₀ ⟶ M := ModuleCat.ofHom (LinearMap.toSpanSingleton R M (b j))
  let π (j : Fin n) : M ⟶ R₀ := ModuleCat.ofHom (b.coord j)
  have hh (i j : Fin n) : η i ≫ π j = if i = j then 𝟙 R₀ else 0 := by
    by_cases h : i = j
    · subst j
      rw [ite_eq_left rfl]
      apply ModuleCat.hom_ext
      ext
      rw [ModuleCat.hom_comp, ModuleCat.hom_id, LinearMap.comp_apply, LinearMap.id_apply]
      simp only [η, π, ModuleCat.hom_ofHom, LinearMap.toSpanSingleton_apply_one]
      exact (show b.coord i (b i) = 1 by simp)
    · rw [ite_eq_right h]
      apply ModuleCat.hom_ext
      ext
      rw [ModuleCat.hom_comp, ModuleCat.hom_zero, LinearMap.comp_apply, LinearMap.zero_apply]
      simp only [η, π, ModuleCat.hom_ofHom, LinearMap.toSpanSingleton_apply_one]
      exact (show b.coord j (b i) = 0 by simp [Module.Basis.coord_apply, h])
  have hsum : ∑ i, π i ≫ η i = 𝟙 M := by
    apply ModuleCat.hom_ext
    ext m
    simp only [ModuleCat.hom_sum, LinearMap.sum_apply, ModuleCat.hom_id, LinearMap.id_apply]
    exact b.sum_repr m
  have hsum' : ∑ i, A.map (π i) ≫ A.map (η i) = 𝟙 (A.obj M) := by
    calc
      _ = ∑ i, A.map (π i ≫ η i) :=
        Finset.sum_congr rfl (fun i _ ↦ (A.map_comp (π i) (η i)).symm)
      _ = A.map (∑ i, π i ≫ η i) := (A.map_sum _ _).symm
      _ = _ := (congrArg A.map hsum).trans (A.map_id M)
  let pr (j : Fin n) : Γ(tilde M, U) →ₗ[Γ(Spec R, U)] Γ(Spec R, U) :=
    (A.map (π j)).hom
  let inl (j : Fin n) : Γ(Spec R, U) →ₗ[Γ(Spec R, U)] Γ(tilde M, U) :=
    (A.map (η j)).hom
  have hc (i j : Fin n) (r : Γ(Spec R, U)) :
      pr j (inl i r) = if i = j then r else 0 := by
    have h := congrArg A.map (hh i j)
    by_cases e : i = j
    · rw [ite_eq_left e]
      rw [ite_eq_left e, A.map_id] at h
      rw [A.map_comp] at h
      exact congrArg (fun g : A.obj R₀ ⟶ A.obj R₀ ↦ g.hom r) h
    · rw [ite_eq_right e]
      rw [show (if i = j then 𝟙 R₀ else 0) = 0 from ite_eq_right e, Functor.map_zero,
        A.map_comp] at h
      exact congrArg (fun g : A.obj R₀ ⟶ A.obj R₀ ↦ g.hom r) h
  let p : Γ(tilde M, U) →ₗ[Γ(Spec R, U)] (Fin n → Γ(Spec R, U)) :=
    LinearMap.pi pr
  let e : Γ(tilde M, U) ≃ₗ[Γ(Spec R, U)] (Fin n → Γ(Spec R, U)) :=
    { __ := p
      invFun := fun r ↦ ∑ j, inl j (r j)
      left_inv := by
        intro x
        change ∑ j, inl j (pr j x) = x
        have h := congrArg (fun g : A.obj M ⟶ A.obj M ↦
          (g.hom x : Γ(tilde M, U))) hsum'
        simp only [ModuleCat.hom_sum, LinearMap.sum_apply, ModuleCat.hom_id,
          LinearMap.id_apply, ModuleCat.hom_comp, LinearMap.comp_apply] at h
        exact h
      right_inv := by
        intro r
        funext j
        change pr j (∑ i, inl i (r i)) = r j
        simp [map_sum, hc] }
  refine ⟨Module.Basis.ofEquivFun e, fun j ↦ ?_⟩
  rw [Module.Basis.coe_ofEquivFun]
  change ∑ i, inl i ((Pi.single j (1 : Γ(Spec R, U)) : Fin n → Γ(Spec R, U)) i) = tilde.toOpen M U (b j)
  rw [Finset.sum_eq_single j]
  · have ht := congrArg (fun g => g (1 : R)) (tilde.toOpen_map_app (η j) U)
    change (A.map (η j)).hom (tilde.toOpen R₀ U 1) =
      tilde.toOpen M U ((η j).hom 1) at ht
    have h1 : (tilde.toOpen R₀ U 1 : Γ(Spec R, U)) = (1 : Γ(Spec R, U)) :=
      (algebraMap R Γ(Spec R, U)).map_one
    have hη : (η j).hom 1 = b j := LinearMap.toSpanSingleton_apply_one _ _ _
    have hh' := (congrArg (inl j) h1).symm.trans (ht.trans (congrArg (tilde.toOpen M U) hη))
    simpa only [Pi.single_eq_same] using hh' 
  · intro i _ hi
    rw [Pi.single_eq_of_ne hi, map_zero]
  · simp


set_option backward.isDefEq.respectTransparency false in
private lemma exists_basis_of_restrict {M : X.Modules} (f : Y ⟶ X) [IsOpenImmersion f]
    (U : Y.Opens) {n : ℕ} (b : Module.Basis (Fin n) Γ(Y, U) Γ(M.restrict f, U)) :
    ∃ c : Module.Basis (Fin n) Γ(X, f ''ᵁ U) Γ(M, f ''ᵁ U),
      ∀ j, c j = (M.restrictAppIso f U).hom (b j) := by
  let e := M.restrictAppIso f U
  let F := (f.appIso U).symm.commRingCatIsoToRingEquiv
  let T := Γ(M, f ''ᵁ U)
  let : Module Γ(Y, U) T := Module.compHom T F.toRingHom
  have he (r : Γ(Y, U)) (x : Γ(M.restrict f, U)) :
      e.hom (r • x) = r • (e.hom x : T) :=
    M.smul_restrictAppIso_hom_apply f U r x
  let E : Γ(M.restrict f, U) ≃ₗ[Γ(Y, U)] T :=
    { __ := ((forget AddCommGrpCat).mapIso e).toEquiv
      map_add' := e.hom.hom.map_add
      map_smul' := he }
  have hF (r : Γ(Y, U)) (x : T) : F r • x = r • x := rfl
  exact ⟨(b.map E).mapCoeffs F hF, fun j ↦ by
    rw [Module.Basis.mapCoeffs_apply, Module.Basis.map_apply]
    rfl⟩

set_option backward.isDefEq.respectTransparency false in
private lemma affineDifferentialFrame (f : X ⟶ S) (U : X.Opens) (V : S.Opens)
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (h : U ≤ f ⁻¹ᵁ V) {n : ℕ}
    (b : Module.Basis (Fin n) Γ(X, U) (CommRingCat.KaehlerDifferential (f.appLE V U h))) :
    ∃ c : LocalFrame (relativeDifferentials f) U n,
      ∀ (x : Fin n → Γ(X, U)), (∀ j, b j = CommRingCat.KaehlerDifferential.d (f := f.appLE V U h) (x j)) →
        ∀ (W : Over U) (j : Fin n), c.basis W j =
          (relativeDifferential f).d (X.presheaf.map W.hom.op (x j)) := by
  classical
  let M := relativeDifferentials f
  let g := hU.fromSpec
  let K := CommRingCat.KaehlerDifferential (f.appLE V U h)
  obtain ⟨e, he⟩ := SchemeFoundations.QuasiCoherentDifferentials.affine_restriction f U V hU hV h
  have hB (W : (Spec Γ(X, U)).Opens) :
      ∃ c : Module.Basis (Fin n) Γ(X, g ''ᵁ W) Γ(M, g ''ᵁ W),
        ∀ j, c j = (M.restrictAppIso g W).hom ((e.hom.app W) (tilde.toOpen K W (b j))) := by
    obtain ⟨a, ha⟩ := exists_tildeBasis b W
    let E : Γ(tilde K, W) ≃ₗ[Γ(Spec Γ(X, U), W)] Γ(M.restrict g, W) :=
      LinearEquiv.ofBijective (e.hom.val.app (op W)).hom
        (ConcreteCategory.bijective_of_isIso (e.hom.app W))
    obtain ⟨c, hc⟩ := exists_basis_of_restrict g W (a.map E)
    refine ⟨c, fun j ↦ ?_⟩
    rw [hc, Module.Basis.map_apply, ha]
    rfl
  have hi (W : Over U) : g ''ᵁ g ⁻¹ᵁ W.left = W.left := by
    rw [g.image_preimage_eq_opensRange_inf, hU.opensRange_fromSpec, inf_eq_right.mpr W.hom.le]
  let a (W : Over U) : Module.Basis (Fin n) Γ(X, W.left) Γ(M, W.left) :=
    (hi W) ▸ (hB (g ⁻¹ᵁ W.left)).choose
  have ha (W : Over U) (j : Fin n) :
      a W j = M.presheaf.map (eqToHom (hi W).symm).op
        ((M.restrictAppIso g (g ⁻¹ᵁ W.left)).hom
          (e.hom.app (g ⁻¹ᵁ W.left) (tilde.toOpen K (g ⁻¹ᵁ W.left) (b j)))) := by
    have aux {L L' : X.Opens} (q : L = L')
        (B : Module.Basis (Fin n) Γ(X, L) Γ(M, L)) :
        (show Module.Basis (Fin n) Γ(X, L') Γ(M, L') from q ▸ B) j =
          M.presheaf.map (eqToHom q.symm).op (B j) := by
      subst L'
      simp
    exact (aux (hi W) _).trans (congrArg _ ((hB (g ⁻¹ᵁ W.left)).choose_spec j))
  have natural {W W' : Over U} (i : W ⟶ W') (j : Fin n) :
      M.val.map i.left.op (a W' j) = a W j := by
    change M.presheaf.map i.left.op (a W' j) = a W j
    rw [ha, ha]
    let t := ((Opens.map g.base).map i.left).op
    have hn := congrArg (fun k => k (tilde.toOpen K (g ⁻¹ᵁ W'.left) (b j)))
      ((e.hom.mapPresheaf).naturality t)
    have ht := congrArg (fun k => k (b j))
      (tilde.toOpen_res K (g ⁻¹ᵁ W'.left) (g ⁻¹ᵁ W.left) t.unop)
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
    have heq : (eqToHom (hi W').symm).op ≫ i.left.op =
        (homOfLE (g.image_mono t.unop.le)).op ≫ (eqToHom (hi W).symm).op :=
      Subsingleton.elim _ _
    rw [heq, Functor.map_comp, ConcreteCategory.comp_apply]
    apply congrArg (fun m ↦ M.presheaf.map (eqToHom (hi W).symm).op m)
    have hu := Scheme.Modules.map_restrictAppIso_hom_apply g M t
      (e.hom.app (g ⁻¹ᵁ W'.left) (tilde.toOpen K (g ⁻¹ᵁ W'.left) (b j)))
    exact hu.symm.trans (congrArg ((M.restrictAppIso g (g ⁻¹ᵁ W.left)).hom)
      (hn.symm.trans (congrArg (e.hom.app (g ⁻¹ᵁ W.left)) ht)))

  refine ⟨⟨a, natural⟩, fun x hx W j ↦ ?_⟩
  change a W j = (relativeDifferential f).d (X.presheaf.map W.hom.op (x j))
  rw [ha, hx]
  have h := he (g ⁻¹ᵁ W.left) (x j)
  let i : g ''ᵁ g ⁻¹ᵁ W.left ⟶ U :=
    homOfLE ((g.image_le_opensRange _).trans hU.opensRange_fromSpec.le)
  have h' : (M.restrictAppIso g (g ⁻¹ᵁ W.left)).hom
      (e.hom.app (g ⁻¹ᵁ W.left) (tilde.toOpen K (g ⁻¹ᵁ W.left)
        (CommRingCat.KaehlerDifferential.d (x j)))) =
      (relativeDifferential f).d (X.presheaf.map i.op (x j)) := h
  rw [h']
  have hn := ((relativeDifferential f).d_map (eqToHom (hi W).symm).op
    (X.presheaf.map i.op (x j))).symm
  refine hn.trans ?_
  exact congrArg ((relativeDifferential f).d) <|
    congrArg (fun k : Γ(X, U) ⟶ Γ(X, W.left) ↦ k (x j)) <|
      ((X.presheaf.map_comp i.op (eqToHom (hi W).symm).op).symm.trans
        (congrArg X.presheaf.map (Subsingleton.elim _ _)))

open private isIso_sectionMap_iff from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles

set_option backward.isDefEq.respectTransparency false in
private lemma isIso_sectionMap_wedgeFrame {M : X.Modules} {U : X.Opens}
    (b : LocalFrame M U 1) :
    IsIso (sectionMap (b.basis (Over.mk (𝟙 U)) 0)) := by
  let m := b.basis (Over.mk (𝟙 U)) 0
  apply (isIso_sectionMap_iff m).mpr
  intro W hW
  let i : Over.mk (homOfLE hW) ⟶ Over.mk (𝟙 U) := Over.homMk (homOfLE hW)
  have hi : restrictSection (homOfLE hW) m =
      b.basis (Over.mk (homOfLE hW)) 0 := b.map_basis i 0
  rw [hi]
  let c := b.basis (Over.mk (homOfLE hW))
  have h₁ : Function.LeftInverse (fun m : Γ(M, W) ↦ c.repr m 0)
      (fun r : Γ(X, W) ↦ r • c 0) := by
    intro r
    change (c.repr (r • c 0)) 0 = r
    rw [LinearEquiv.map_smul, Module.Basis.repr_self]
    simp
  have h₂ : Function.RightInverse (fun m : Γ(M, W) ↦ c.repr m 0)
      (fun r : Γ(X, W) ↦ r • c 0) := by
    intro m
    simpa using c.sum_repr m
  exact ⟨h₁.injective, h₂.surjective⟩

set_option backward.isDefEq.respectTransparency false in
private lemma smoothCanonicalLine (s : X ⟶ S) (d : ℕ)
    (hs : SmoothOfRelativeDimension d s) :
    SchemeFoundations.LineBundles.IsLineBundle (relativeDifferentialForms s d) := by
  intro x
  let : SmoothOfRelativeDimension d s := hs
  obtain ⟨U, hU, V, hV, hxV, h, he⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := d) (f := s) x
  let R := Γ(S, U)
  let A := Γ(X, V)
  let r := s.appLE U V h
  let : Nonempty V := ⟨⟨x, hxV⟩⟩
  let : Nontrivial A := Scheme.component_nontrivial X V
  let : Algebra R A := r.hom.toAlgebra
  let : Algebra.IsStandardSmoothOfRelativeDimension d R A := he
  let : Algebra.IsStandardSmooth R A := Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth d
  let : Algebra.FinitePresentation R A := Algebra.IsStandardSmooth.finitePresentation
  let hR := Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential (R := R) (S := A) d
  have hF : Module.finrank A Ω[A⁄R] = d := by
    rw [Module.finrank, hR, Cardinal.toNat_natCast]
  let b : Module.Basis (Fin d) A (CommRingCat.KaehlerDifferential r) :=
    Module.finBasisOfFinrankEq A Ω[A⁄R] hF
  obtain ⟨c, _⟩ := affineDifferentialFrame s V U hV hU h b
  obtain ⟨e, _⟩ := SchemeFoundations.exteriorPower_hasDeterminantFrame _ _ _ c
  let m : Γ(relativeDifferentialForms s d, V) := e.basis (Over.mk (𝟙 V)) 0
  let : IsIso (sectionMap m) := isIso_sectionMap_wedgeFrame e
  exact ⟨V, hxV, ⟨(asIso (sectionMap m)).symm⟩⟩

open private kernelSheaf idealModuleIsoKernelSheaf idealModuleIsoKernelSheaf_section from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothCenterBlowupCharts
open private tensorUnitLeft_section tensor_frame from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles

private def idealInclusion (I : X.IdealSheafData) : idealModule I ⟶ unit X :=
  (idealModuleIsoKernelSheaf I).hom ≫ ⟨(kernelPower (i I) 1).ι⟩

private lemma idealInclusion_section (I : X.IdealSheafData) (U : X.Opens)
    (a : RingHom.ker ((i I).app U).hom) :
    (idealInclusion I).app U (idealSection I U a) = a.1 := by
  change (kernelPower (i I) 1).ι.app (op U)
    ((idealModuleIsoKernelSheaf I).hom.app U (idealSection I U a)) = _
  rw [idealModuleIsoKernelSheaf_section]
  rfl

private def idealPowerInclusion (I : X.IdealSheafData) :
    ∀ n : ℕ, tensorPower (idealModule I) n ⟶ unit X
  | 0 => 𝟙 _
  | n + 1 =>
    tensorMap (idealPowerInclusion I n) (idealInclusion I) ≫ (tensorUnitLeft (unit X)).hom

private def idealPowerSection {I : X.IdealSheafData} {U : X.Opens}
    (r : Γ(idealModule I, U)) : (n : ℕ) → Γ(tensorPower (idealModule I) n, U)
  | 0 => (1 : Γ(X, U))
  | n + 1 => tensorSection (tensorPower (idealModule I) n) (idealModule I)
      U (idealPowerSection r n) r

set_option backward.isDefEq.respectTransparency false in
private lemma idealPowerInclusion_section (I : X.IdealSheafData) (U : X.Opens)
    (r : Γ(idealModule I, U)) (n : ℕ) :
    (idealPowerInclusion I n).app U (idealPowerSection r n) =
      (show Γ(X, U) from (idealInclusion I).app U r) ^ n := by
  induction n with
  | zero =>
    change (1 : Γ(X, U)) = _
    rw [pow_zero]
  | succ n ih =>
    change (tensorUnitLeft (unit X)).hom.app U
      ((tensorMap (idealPowerInclusion I n) (idealInclusion I)).app U
        (tensorSection _ _ U (idealPowerSection r n) r)) = _
    rw [tensorMap_section, tensorUnitLeft_section, ih]
    let a : Γ(X, U) := (idealInclusion I).app U r
    change a ^ n * a = a ^ (n + 1)
    exact (pow_succ a n).symm

set_option backward.isDefEq.respectTransparency false in
private lemma idealPowerSection_frame (I : X.IdealSheafData) (U : X.Opens)
    (r : Γ(idealModule I, U)) (hr : IsIso (sectionMap r)) (n : ℕ) :
    IsIso (sectionMap (idealPowerSection r n)) := by
  induction n with
  | zero =>
    apply (isIso_sectionMap_iff _).mpr
    intro V hV
    change Function.Bijective (fun t : Γ(X, V) ↦ t * X.presheaf.map (homOfLE hV).op 1)
    simp only [map_one, mul_one]
    exact Function.bijective_id
  | succ n ih => exact tensor_frame ih hr

private def idealPowerAction (I : X.IdealSheafData) (n : ℕ) (M : X.Modules) :
    tensor (tensorPower (idealModule I) n) M ⟶ M :=
  tensorMap (idealPowerInclusion I n) (𝟙 M) ≫ (tensorUnitLeft M).hom

set_option backward.isDefEq.respectTransparency false in
private lemma idealPowerAction_section (I : X.IdealSheafData) (U : X.Opens)
    (r : Γ(idealModule I, U)) (n : ℕ) {M : X.Modules} (m : Γ(M, U)) :
    (idealPowerAction I n M).app U
      (tensorSection (tensorPower (idealModule I) n) M U (idealPowerSection r n) m) =
      (show Γ(X, U) from (idealInclusion I).app U r) ^ n • m := by
  change (tensorUnitLeft M).hom.app U ((tensorMap (idealPowerInclusion I n) (𝟙 M)).app U _) = _
  rw [tensorMap_section, tensorUnitLeft_section, idealPowerInclusion_section]
  rfl

set_option maxHeartbeats 500000 in
set_option backward.isDefEq.respectTransparency false in
private lemma lineBundle_quasicoherent {M : X.Modules} (hM : IsLineBundle M) :
    M.IsQuasicoherent := by
  classical
  choose U hU e using hM
  let Uₓ (x : X) := U x
  have eq (x : X) : SheafOfModules.free (R := X.ringCatSheaf.over (Uₓ x)) PUnit.{u+1} ≅
      M.over (Uₓ x) :=
    coproductUniqueIso _ ≪≫
      ((Uₓ x).sheafOfModulesEquivOverInverseUnit X.ringCatSheaf).symm ≪≫
      (Scheme.Modules.overEquiv (Uₓ x)).inverse.mapIso (e x).some.symm ≪≫
      (Scheme.Modules.overEquiv (Uₓ x)).inverse.mapIso
        ((Scheme.Modules.overFunctorEquiv (Uₓ x)).app M).symm ≪≫
      ((Scheme.Modules.overEquiv (Uₓ x)).unitIso.app (M.over (Uₓ x))).symm
  let g (x : X) : (M.over (Uₓ x)).GeneratingSections :=
    (SheafOfModules.free.generatingSections PUnit.{u+1}).ofEpi (eq x).hom
  have hg (x : X) : IsIso (g x).π := by
    dsimp only [g]
    rw [SheafOfModules.GeneratingSections.ofEpi_π, SheafOfModules.free.generatingSections_π]
    exact IsIso.comp_isIso' (by infer_instance) (eq x).isIso_hom
  let F : M.LocalGeneratorsData :=
    { I := X
      X := Uₓ
      coversTop := (Opens.coversTop_iff (X : Type u) Uₓ).mpr (by
        rw [IsOpenCover, eq_top_iff]
        exact fun x _ ↦ Opens.mem_iSup.mpr ⟨x, hU x⟩)
      generators := g }
  let : F.IsLocallyFreeData := by
    constructor
    exact hg
  exact F.quasiCoherentData.isQuasicoherent

/-- Restriction of sections along a principal localization, viewed as a linear map
over the sections of the affine open. -/
private def basicOpenRes (M : X.Modules) (r : Γ(X, U)) :
    let : Module Γ(X, U) Γ(M, X.basicOpen r) :=
      Module.compHom _ (X.presheaf.map (homOfLE (X.basicOpen_le r)).op).hom
    Γ(M, U) →ₗ[Γ(X, U)] Γ(M, X.basicOpen r) :=
  (M.val.map (homOfLE (X.basicOpen_le r)).op).hom

set_option backward.isDefEq.respectTransparency false in
private lemma basicOpenRes_isLocalized (hU : IsAffineOpen U) (M : X.Modules)
    (hM : M.IsQuasicoherent) (r : Γ(X, U)) :
    let : Module Γ(X, U) Γ(M, X.basicOpen r) :=
      Module.compHom _ (X.presheaf.map (homOfLE (X.basicOpen_le r)).op).hom
    IsLocalizedModule.Away r (basicOpenRes M r) := by
  let V := X.basicOpen r
  let ρ := X.presheaf.map (homOfLE (X.basicOpen_le r)).op
  let : Algebra Γ(X, U) Γ(X, V) := ρ.hom.toAlgebra
  let : Module Γ(X, U) Γ(M, V) := Module.compHom _ ρ.hom
  let : IsScalarTower Γ(X, U) Γ(X, V) Γ(M, V) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let : IsLocalization.Away r Γ(X, V) := hU.isLocalization_basicOpen r
  obtain ⟨e, he⟩ := SchemeFoundations.QuasiCoherentAffineTest.module_tensor_restriction
    X M hM U V hU (hU.basicOpen r) (X.basicOpen_le r)
  exact (isLocalizedModule_iff_isBaseChange (.powers r) Γ(X, V) (basicOpenRes M r)).mpr
    (IsBaseChange.of_equiv e fun m ↦ (he 1 m).trans (one_smul _ _))

set_option backward.isDefEq.respectTransparency false in
private lemma affineRange_of_local {M N : X.Modules} (f : M ⟶ N) (I : X.IdealSheafData)
    (hM : M.IsQuasicoherent) (hN : N.IsQuasicoherent) (n : ℕ)
    (U : X.affineOpens)
    (h : ∀ x : X, x ∈ U.1 →
      ∃ r : Γ(X, U.1), x ∈ X.basicOpen r ∧
        LinearMap.range (onSections f (X.basicOpen r)) =
          (show Ideal Γ(X, X.basicOpen r) from I.ideal (X.affineBasicOpen (U := U) r) ^ n) •
            (⊤ : Submodule Γ(X, X.basicOpen r) Γ(N, X.basicOpen r))) :
    LinearMap.range (onSections f U.1) =
      (I.ideal U ^ n) • (⊤ : Submodule Γ(X, U.1) Γ(N, U.1)) := by
  let R := Γ(X, U.1)
  let t : Set R := {r | LinearMap.range (onSections f (X.basicOpen r)) =
    (show Ideal Γ(X, X.basicOpen r) from I.ideal (X.affineBasicOpen (U := U) r) ^ n) •
      (⊤ : Submodule Γ(X, X.basicOpen r) Γ(N, X.basicOpen r))}
  have ht : Ideal.span t = ⊤ := (U.2.self_le_iSup_basicOpen_iff).mp (by
    intro x hx
    obtain ⟨r, hx', hr⟩ := h x hx
    exact Opens.mem_iSup.mpr ⟨⟨r, hr⟩, hx'⟩)
  let V (r : t) := X.basicOpen (r : R)
  let ρ (r : t) : R ⟶ Γ(X, V r) := X.presheaf.map (homOfLE (X.basicOpen_le (r : R))).op
  let (r : t) : Algebra R Γ(X, V r) := (ρ r).hom.toAlgebra
  let (r : t) : IsLocalization.Away (r : R) Γ(X, V r) := U.2.isLocalization_basicOpen r
  let (r : t) : Module R Γ(M, V r) := Module.compHom _ (ρ r).hom
  let (r : t) : Module R Γ(N, V r) := Module.compHom _ (ρ r).hom
  let (r : t) : IsScalarTower R Γ(X, V r) Γ(M, V r) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let (r : t) : IsScalarTower R Γ(X, V r) Γ(N, V r) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let sM (r : t) : Γ(M, U.1) →ₗ[R] Γ(M, V r) := basicOpenRes M (r : R)
  let sN (r : t) : Γ(N, U.1) →ₗ[R] Γ(N, V r) := basicOpenRes N (r : R)
  let (r : t) : IsLocalizedModule.Away (r : R) (sM r) := basicOpenRes_isLocalized U.2 M hM (r : R)
  let (r : t) : IsLocalizedModule.Away (r : R) (sN r) := basicOpenRes_isLocalized U.2 N hN (r : R)
  apply Submodule.eq_of_isLocalized'_span t ht (fun r : t ↦ Γ(X, V r))
    (fun r : t ↦ Γ(N, V r)) sN
  intro r
  have H : IsLocalizedModule.map (.powers (r : R)) (sM r) (sN r) (onSections f U.1) =
      (onSections f (V r)).restrictScalars R := by
    apply IsLocalizedModule.linearMap_ext (S := .powers (r : R)) (f := sM r) (f' := sN r)
    ext m
    change IsLocalizedModule.map (.powers (r : R)) (sM r) (sN r) (onSections f U.1)
      (sM r m) = onSections f (V r) (sM r m)
    rw [IsLocalizedModule.map_apply]
    exact congrArg (fun a : Γ(M, U.1) ⟶ Γ(N, V r) ↦ a m)
      (f.mapPresheaf.naturality (homOfLE (X.basicOpen_le (r : R))).op).symm
  rw [LinearMap.localized'_range_eq_range_localizedMap (Γ(X, V r))
    (.powers (r : R)) (sM r) (sN r) (onSections f U.1), H]
  have hmap : ((onSections f (V r)).restrictScalars R).extendScalarsOfIsLocalization
      (.powers (r : R)) Γ(X, V r) = onSections f (V r) := by ext; rfl
  rw [hmap, r.property, Submodule.localized'_smul, Submodule.localized'_top,
    Ideal.localized'_eq_map, Ideal.map_pow]
  have hm := I.map_ideal_basicOpen U (r : R)
  exact congrArg (fun J : Ideal Γ(X, V r) ↦ J ^ n • (⊤ : Submodule Γ(X, V r) Γ(N, V r))) hm.symm

set_option backward.isDefEq.respectTransparency false in
private lemma differentials_of_baseIso {R R' A : CommRingCat.{u}}
    (p : R' ⟶ A) (a : R ≅ R') :
    let q := a.hom ≫ p
    ∃ e : CommRingCat.KaehlerDifferential q ≅ CommRingCat.KaehlerDifferential p,
      ∀ x : A, e.hom (CommRingCat.KaehlerDifferential.d (f := q) x) =
        CommRingCat.KaehlerDifferential.d (f := p) x := by
  let q := a.hom ≫ p
  let Kp := CommRingCat.KaehlerDifferential p
  let Kq := CommRingCat.KaehlerDifferential q
  let u : Kp.Derivation q := ModuleCat.Derivation.mk
    (CommRingCat.KaehlerDifferential.d (f := p)) (by simp) (by simp)
    (fun x ↦ (CommRingCat.KaehlerDifferential.D p).d_map (a.hom x))
  have hbase : a.inv ≫ q = p := a.inv_hom_id_assoc p
  let v : Kq.Derivation p := ModuleCat.Derivation.mk
    (CommRingCat.KaehlerDifferential.d (f := q)) (by simp) (by simp)
    (fun x ↦ (congrArg (fun k : R' ⟶ A ↦
      (CommRingCat.KaehlerDifferential.D q).d (k x)) hbase).symm.trans
      ((CommRingCat.KaehlerDifferential.D q).d_map (a.inv x)))
  have h1 : u.desc ≫ v.desc = 𝟙 Kq := by
    apply CommRingCat.KaehlerDifferential.ext
    intro x
    change v.desc (u.desc (CommRingCat.KaehlerDifferential.d (f := q) x)) = _
    rw [u.desc_d]
    exact v.desc_d x
  have h2 : v.desc ≫ u.desc = 𝟙 Kp := by
    apply CommRingCat.KaehlerDifferential.ext
    intro x
    change u.desc (v.desc (CommRingCat.KaehlerDifferential.d (f := p) x)) = _
    rw [v.desc_d]
    exact u.desc_d x
  exact ⟨⟨u.desc, v.desc, h1, h2⟩, u.desc_d⟩

set_option backward.isDefEq.respectTransparency false in
private lemma affineSectionsOfBaseIso (s : X ⟶ S) (U : X.Opens) (V : S.Opens)
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (h : U ≤ s ⁻¹ᵁ V)
    {R : CommRingCat.{u}} (a : R ≅ Γ(S, V)) :
    let q := a.hom ≫ s.appLE V U h
    ∃ e : CommRingCat.KaehlerDifferential q ≅ (relativeDifferentials s).val.obj (op U),
      ∀ x : Γ(X, U), e.hom (CommRingCat.KaehlerDifferential.d (f := q) x) =
        (relativeDifferential s).d x := by
  obtain ⟨e, he⟩ := SchemeFoundations.QuasiCoherentDifferentials.affine_sections s U V hU hV h
  obtain ⟨k, hk⟩ := differentials_of_baseIso (s.appLE V U h) a
  exact ⟨k ≪≫ e, fun x ↦ (congrArg e.hom (hk x)).trans (he x)⟩

set_option backward.isDefEq.respectTransparency false in
private lemma affineWedgeFormula {R : CommRingCat.{u}}
    (s : X ⟶ S) {U : X.Opens} {q : R ⟶ Γ(X, U)} {n : ℕ}
    (e : CommRingCat.KaehlerDifferential q ≅ (relativeDifferentials s).val.obj (op U))
    (he : ∀ x : Γ(X, U), e.hom (CommRingCat.KaehlerDifferential.d (f := q) x) =
      (relativeDifferential s).d x)
    (x y : Fin n → Γ(X, U)) (c : Γ(X, U))
    (h : (_root_.exteriorPower.ιMulti Γ(X, U) n)
        (fun j ↦ CommRingCat.KaehlerDifferential.d (f := q) (x j)) =
      c • (_root_.exteriorPower.ιMulti Γ(X, U) n)
        (fun j ↦ CommRingCat.KaehlerDifferential.d (f := q) (y j))) :
    exteriorProduct (relativeDifferentials s) n U
        (fun j ↦ (relativeDifferential s).d (x j)) =
      c • exteriorProduct (relativeDifferentials s) n U
        (fun j ↦ (relativeDifferential s).d (y j)) := by
  let P := exteriorPowerPresheaf (R := X.presheaf) (relativeDifferentials s).val n
  let Φ : P ⟶ (exteriorPower (relativeDifferentials s) n).val :=
    PresheafOfModules.sheafificationHomEquiv (𝟙 X.ringCatSheaf.obj) (𝟙 _)
  let w := _root_.exteriorPower.map n e.hom.hom
  have h' := (congrArg w h).trans (w.map_smul c _)
  rw [_root_.exteriorPower.map_apply_ιMulti, _root_.exteriorPower.map_apply_ιMulti] at h'
  have hx : (⇑e.hom.hom ∘ (fun j ↦ CommRingCat.KaehlerDifferential.d (f := q) (x j))) =
      (fun j ↦ (relativeDifferential s).d (x j)) := funext fun j ↦ he (x j)
  have hy : (⇑e.hom.hom ∘ (fun j ↦ CommRingCat.KaehlerDifferential.d (f := q) (y j))) =
      (fun j ↦ (relativeDifferential s).d (y j)) := funext fun j ↦ he (y j)
  rw [hx, hy] at h'
  exact (congrArg (Φ.app (op U)).hom h').trans ((Φ.app (op U)).hom.map_smul c _)


open Specs.SchemeFoundations.RelativeDifferentialSheaf
  (relativeDifferentials relativeDifferential relativeDifferentialForms)
open private exteriorPowerPresheaf_map_mk from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeDifferentialSheaf

set_option backward.isDefEq.respectTransparency false in
private lemma restrict_wedge {M : X.Modules} {U V : X.Opens} (h : V ≤ U)
    (d : ℕ) (x : Fin d → Γ(M, U)) :
    (Specs.SchemeFoundations.RelativeDifferentialSheaf.exteriorPower M d).presheaf.map (homOfLE h).op
        (exteriorProduct M d U x) =
      exteriorProduct M d V (fun j ↦ M.presheaf.map (homOfLE h).op (x j)) := by
  let P := exteriorPowerPresheaf (R := X.presheaf) M.val d
  let F := Specs.SchemeFoundations.RelativeDifferentialSheaf.exteriorPower M d
  let τ : P ⟶ F.val := PresheafOfModules.sheafificationHomEquiv (𝟙 X.ringCatSheaf.obj) (𝟙 _)
  let z := ModuleCat.exteriorPower.mk (M := PresheafOfModulesOfCommRing.obj
    (R := X.presheaf) M.val (op U)) x
  have h₁ := PresheafOfModules.naturality_apply τ (homOfLE h).op z
  have h₂ := exteriorPowerPresheaf_map_mk M.val d (homOfLE h).op x
  exact h₁.symm.trans (congrArg (τ.app (op V)) h₂)

set_option backward.isDefEq.respectTransparency false in
private lemma chartEquation {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) {d : ℕ}
    (U : X.affineOpens) (V : (B I).affineOpens)
    (v : V.1 ≤ π I ⁻¹ᵁ U.1) (x : Fin d → Γ(X, U.1)) (T : Finset (Fin d)) (j : T)
    (r : MvPolynomial (Fin d) k →+* Γ(B I, V.1)) (he : r.Etale)
    (hI : I.ideal U = Ideal.span (x '' (T : Set (Fin d)))) :
    letI : Algebra k Γ(X, U.1) :=
      ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ s.appLE ⊤ U.1 le_top).hom.toAlgebra
    (∀ p, (π I).appLE U.1 V.1 v (MvPolynomial.aeval (R := k) x p) =
      r (chartSubstitution k T j.1 p)) →
    let a := r (MvPolynomial.X j.1)
    a ∈ nonZeroDivisors Γ(B I, V.1) ∧ (exceptionalIdeal I).ideal V = Ideal.span {a} := by
  intro h
  classical
  let P := MvPolynomial (Fin d) k
  let A := Γ(B I, V.1)
  let a := r (MvPolynomial.X j.1)
  let : Algebra P A := r.toAlgebra
  let : Algebra.Etale P A := he
  let f := (π I).appLE U.1 V.1 v
  constructor
  · have h₀ : MvPolynomial.X (R := k) j.1 ∈ nonZeroDivisors P :=
      mem_nonZeroDivisors_iff_ne_zero.mpr (MvPolynomial.X_ne_zero j.1)
    have h₁ := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := A) h₀
    apply mem_nonZeroDivisors_iff_left.mpr
    intro z hz
    exact h₁ (show MvPolynomial.X (R := k) j.1 • z = MvPolynomial.X (R := k) j.1 • 0 by
      change a * z = a * 0
      rw [hz, mul_zero])
  · rw [BlowupOfIdeal.imageIdealSections I (π I) U V v, hI, Ideal.map_span]
    have hχ (i : Fin d) : f (x i) = r (chartSubstitution k T j.1 (MvPolynomial.X i)) := by
      simpa only [MvPolynomial.aeval_X] using h (MvPolynomial.X i)
    apply le_antisymm
    · apply Ideal.span_le.mpr
      rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      rw [hχ]
      have hri : r (chartSubstitution k T j.1 (MvPolynomial.X i)) =
          if i = j.1 then a else a * r (MvPolynomial.X i) := by
        by_cases e : i = j.1
        · subst i
          simp [chartSubstitution, a]
        · have hi' : i ∈ T := hi
          simp [chartSubstitution, e, hi', a]
      rw [hri]
      split
      · exact Ideal.mem_span_singleton_self a
      · exact Ideal.mem_span_singleton.mpr ⟨_, rfl⟩
    · apply Ideal.span_le.mpr
      rintro _ rfl
      apply Ideal.subset_span
      refine ⟨x j.1, ⟨j.1, j.2, rfl⟩, ?_⟩
      rw [hχ]
      simp [chartSubstitution]

set_option backward.isDefEq.respectTransparency false in
private lemma adaptedWedge_onAffine {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) {d : ℕ}
    (U : X.affineOpens) (V : (B I).affineOpens)
    (v : V.1 ≤ π I ⁻¹ᵁ U.1) (x : Fin d → Γ(X, U.1)) (T : Finset (Fin d)) (j : T)
    (r : MvPolynomial (Fin d) k →+* Γ(B I, V.1))
    {δ : (Scheme.Modules.pullback (π I)).obj (relativeDifferentialForms s d) ⟶
      relativeDifferentialForms (π I ≫ s) d}
    (hδ : IsDeterminantPullback s (π I) d δ) :
    letI : Algebra k Γ(X, U.1) :=
      ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ s.appLE ⊤ U.1 le_top).hom.toAlgebra
    (∀ p, (π I).appLE U.1 V.1 v (MvPolynomial.aeval (R := k) x p) =
      r (chartSubstitution k T j.1 p)) →
    let y := fun i ↦ r (MvPolynomial.X i)
    let m := exteriorProduct (relativeDifferentials s) d U.1
      (fun i ↦ (relativeDifferential s).d (x i))
    let m' := pullSection (π I) (relativeDifferentialForms s d) U.1 m
    δ.app V.1 (((Scheme.Modules.pullback (π I)).obj (relativeDifferentialForms s d)).presheaf.map
        (homOfLE v).op m') =
      (r (MvPolynomial.X j.1)) ^ (T.card - 1) •
        exteriorProduct (relativeDifferentials (π I ≫ s)) d V.1
          (fun i ↦ (relativeDifferential (π I ≫ s)).d (y i)) := by
  intro h
  let P := MvPolynomial (Fin d) k
  let A := Γ(X, U.1)
  let D := Γ(B I, V.1)
  let K := CommRingCat.of k
  let f := π I
  let q := f.appLE U.1 V.1 v
  let a : K ⟶ A := (Scheme.ΓSpecIso K).inv ≫ s.appLE ⊤ U.1 le_top
  let : Algebra k A := a.hom.toAlgebra
  let t : (CommRingCat.of P) ⟶ A := CommRingCat.ofHom (MvPolynomial.aeval (R := k) x).toRingHom
  let b : K ⟶ D := (Scheme.ΓSpecIso K).inv ≫ (f ≫ s).appLE ⊤ V.1 le_top
  let : Algebra k D := b.hom.toAlgebra
  let : Algebra P D := r.toAlgebra
  have hab : a ≫ q = b := by
    dsimp only [a, b, q]
    rw [Category.assoc, Scheme.Hom.appLE_comp_appLE]
  have ht (z : k) : t (algebraMap k P z) = a z := (MvPolynomial.aeval x).commutes z
  let : IsScalarTower k P D := IsScalarTower.of_algebraMap_eq fun z ↦ by
    have hh := h (algebraMap k P z)
    change q (t (algebraMap k P z)) = r (chartSubstitution k T j.1 (algebraMap k P z)) at hh
    rw [ht, (chartSubstitution k T j.1).commutes] at hh
    exact (congrArg (fun g : K ⟶ D ↦ g z) hab).symm.trans hh
  let M := relativeDifferentialForms (f ≫ s) d
  let w := exteriorProduct (relativeDifferentials s) d U.1
    (fun i ↦ (relativeDifferential s).d (x i))
  let wp := pullSection f (relativeDifferentialForms s d) U.1 w
  have hp := hδ U.1 x
  have hn := congrArg (fun g ↦ g wp) (δ.mapPresheaf.naturality (homOfLE v).op)
  change δ.app V.1 (((Scheme.Modules.pullback f).obj
    (relativeDifferentialForms s d)).presheaf.map (homOfLE v).op wp) =
    M.presheaf.map (homOfLE v).op (δ.app (f ⁻¹ᵁ U.1) wp) at hn
  change δ.app (f ⁻¹ᵁ U.1) wp = _ at hp
  refine hn.trans ?_
  rw [hp]
  let z : Fin d → Γ(relativeDifferentials (f ≫ s), f ⁻¹ᵁ U.1) :=
    fun i ↦ (relativeDifferential (f ≫ s)).d (f.app U.1 (x i))
  refine (restrict_wedge v d z).trans ?_
  have hv (i : Fin d) :
      (relativeDifferentials (f ≫ s)).presheaf.map (homOfLE v).op
        ((relativeDifferential (f ≫ s)).d (f.app U.1 (x i))) =
      (relativeDifferential (f ≫ s)).d (q (x i)) :=
    ((relativeDifferential (f ≫ s)).d_map (homOfLE v).op _).symm
  have hx (i : Fin d) : q (x i) = r (chartSubstitution k T j.1 (MvPolynomial.X i)) := by
    simpa only [MvPolynomial.aeval_X] using h (MvPolynomial.X i)
  have heq := funext fun i ↦ (hv i).trans
    (congrArg (relativeDifferential (f ≫ s)).d (hx i))
  change exteriorProduct (relativeDifferentials (f ≫ s)) d V.1
    (fun i ↦ (relativeDifferentials (f ≫ s)).presheaf.map (homOfLE v).op
      ((relativeDifferential (f ≫ s)).d (f.app U.1 (x i)))) = _
  rw [heq]
  obtain ⟨e, he⟩ := affineSectionsOfBaseIso (f ≫ s) V.1 ⊤ V.2
    (isAffineOpen_top _) le_top (Scheme.ΓSpecIso K).symm
  exact affineWedgeFormula (f ≫ s) e he _ _ _
    (etaleChart_topWedge D T j.1 j.2)


set_option maxHeartbeats 500000 in
set_option backward.isDefEq.respectTransparency false in
private lemma fieldWedgeFrame {k : Type u} [Field k] (s : X ⟶ Spec (CommRingCat.of k))
    (U : X.affineOpens) {d : ℕ} (x : Fin d → Γ(X, U.1)) :
    let p := s.appLE ⊤ U.1 le_top
    let q := (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ p
    ∀ b : Module.Basis (Fin d) Γ(X, U.1) (CommRingCat.KaehlerDifferential q),
      (∀ i, b i = CommRingCat.KaehlerDifferential.d (f := q) (x i)) →
      IsIso (sectionMap (M := relativeDifferentialForms s d) (U := U.1) (exteriorProduct (relativeDifferentials s) d U.1
        (fun i ↦ (relativeDifferential s).d (x i)))) := by
  intro p q b hb
  obtain ⟨e, he⟩ := differentials_of_baseIso p (Scheme.ΓSpecIso (CommRingCat.of k)).symm
  let E := LinearEquiv.ofBijective e.hom.hom (ConcreteCategory.bijective_of_isIso e.hom)
  let b' := b.map E
  have hb' (i : Fin d) : b' i = CommRingCat.KaehlerDifferential.d (f := p) (x i) :=
    (Module.Basis.map_apply b _ i).trans ((congrArg e.hom (hb i)).trans (he (x i)))
  obtain ⟨c, hc⟩ := affineDifferentialFrame s U.1 ⊤ U.2 (isAffineOpen_top _) le_top b'
  obtain ⟨a, ha⟩ := SchemeFoundations.exteriorPower_hasDeterminantFrame _ _ _ c
  let T := Over.mk (𝟙 U.1)
  have H : a.basis T 0 = exteriorProduct (relativeDifferentials s) d U.1
      (fun i ↦ (relativeDifferential s).d (x i)) := by
    refine (ha T).trans ?_
    apply congrArg (exteriorProduct (relativeDifferentials s) d U.1)
    funext i
    exact (hc x hb' T i).trans (congrArg (relativeDifferential s).d
      (by simp [T]))
  exact H ▸ isIso_sectionMap_wedgeFrame a


section AssembleImage

open SchemeFoundations.DivisorSpecs (IsEffectiveCartier)

variable {M N : X.Modules}

/-- A map of line bundles has the prescribed scalar in the displayed local frames. -/
private structure DeterminantFrame (f : M ⟶ N) (I : X.IdealSheafData) (n : ℕ)
    (U : X.affineOpens) where
  eqn : Γ(X, U.1)
  regular : eqn ∈ nonZeroDivisors Γ(X, U.1)
  ideal_eq : I.ideal U = Ideal.span {eqn}
  source : Γ(M, U.1)
  target : Γ(N, U.1)
  source_frame : IsIso (sectionMap source)
  target_frame : IsIso (sectionMap target)
  formula : f.app U.1 source = eqn ^ n • target

set_option backward.isDefEq.respectTransparency false in
private lemma isIso_restrict_frame {M : X.Modules} {U V : X.Opens} (h : V ≤ U)
    (s : Γ(M, U)) (hs : IsIso (sectionMap s)) :
    IsIso (sectionMap (restrictSection (homOfLE h) s)) := by
  apply (isIso_sectionMap_iff _).mpr
  intro W hW
  simpa only [restrictSection_comp, homOfLE_comp] using
    (isIso_sectionMap_iff s).mp hs W (hW.trans h)

set_option backward.isDefEq.respectTransparency false in
private def determinantFrame_restrict {f : M ⟶ N} {I : X.IdealSheafData} {n : ℕ}
    {U V : X.affineOpens} (F : DeterminantFrame f I n U) (h : V ≤ U) :
    DeterminantFrame f I n V := by
  let i : V.1 ⟶ U.1 := homOfLE h
  let ρ := X.presheaf.map i.op
  have hflat : ρ.hom.Flat := by
    have e : V.1 ≤ (𝟙 X : X ⟶ X) ⁻¹ᵁ U.1 := by simpa using h
    have ht := (𝟙 X : X ⟶ X).flat_appLE U.2 V.2 e
    convert ht using 1
    congr 1
  let : Algebra Γ(X, U.1) Γ(X, V.1) := ρ.hom.toAlgebra
  let : Module.Flat Γ(X, U.1) Γ(X, V.1) := hflat
  have hreg := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := Γ(X, V.1)) F.regular
  refine ⟨ρ F.eqn, mem_nonZeroDivisors_iff_left.mpr (fun z hz ↦ hreg (by
    change ρ F.eqn * z = ρ F.eqn * 0
    rw [hz, mul_zero])), ?_,
    restrictSection (homOfLE h) F.source, restrictSection (homOfLE h) F.target,
    isIso_restrict_frame h F.source F.source_frame, isIso_restrict_frame h F.target F.target_frame, ?_⟩
  · rw [← I.map_ideal h, F.ideal_eq, Ideal.map_span, Set.image_singleton]
    rfl
  · have ht := congrArg (fun g : Γ(M, U.1) ⟶ Γ(N, V.1) ↦ g F.source)
      (f.mapPresheaf.naturality (homOfLE h).op)
    change f.app V.1 (restrictSection (homOfLE h) F.source) =
      restrictSection (homOfLE h) (f.app U.1 F.source) at ht
    rw [ht, F.formula]
    change N.presheaf.map i.op (F.eqn ^ n • F.target) =
      (ρ F.eqn) ^ n • N.presheaf.map i.op F.target
    rw [N.map_smul i, map_pow]

set_option backward.isDefEq.respectTransparency false in
private lemma exists_basis_of_frame {M : X.Modules} {U : X.Opens}
    (m : Γ(M, U)) (hm : IsIso (sectionMap m)) :
    ∃ b : Module.Basis (Fin 1) Γ(X, U) Γ(M, U), b 0 = m := by
  have h := (isIso_sectionMap_iff m).mp hm U le_rfl
  have hb : Function.Bijective (LinearMap.toSpanSingleton Γ(X, U) Γ(M, U) m) := by
    change Function.Bijective (fun r : Γ(X, U) ↦ r • m)
    exact (by simpa only [restrictSection_self] using h)
  let e := LinearEquiv.ofBijective _ hb
  exact ⟨(Module.Basis.singleton (Fin 1) Γ(X, U)).map e, by
    rw [Module.Basis.map_apply, Module.Basis.singleton_apply]
    exact LinearMap.toSpanSingleton_apply_one _ _ _⟩

private lemma determinantFrame_image {f : M ⟶ N} {I : X.IdealSheafData} {n : ℕ}
    {U : X.affineOpens} (F : DeterminantFrame f I n U) :
    Function.Injective (f.app U.1) ∧ LinearMap.range (onSections f U.1) =
      (I.ideal U ^ n) • (⊤ : Submodule Γ(X, U.1) Γ(N, U.1)) := by
  obtain ⟨b, hb⟩ := exists_basis_of_frame F.source F.source_frame
  obtain ⟨a, ha⟩ := exists_basis_of_frame F.target F.target_frame
  have hg : (onSections f U.1) (b 0) = F.eqn ^ n • a 0 := by
    rw [hb, ha]
    exact F.formula
  rw [F.ideal_eq]
  exact principal_image_of_frames b a F.eqn F.regular n hg

set_option backward.isDefEq.respectTransparency false in
private lemma image_idealPowerAction {f : M ⟶ N} {I : X.IdealSheafData} {n : ℕ}
    {U : X.affineOpens} (F : DeterminantFrame f I n U) :
    Function.Injective ((idealPowerAction I n N).app U.1) ∧
      LinearMap.range (onSections (idealPowerAction I n N) U.1) =
        (I.ideal U ^ n) • (⊤ : Submodule Γ(X, U.1) Γ(N, U.1)) := by
  let a : I.ideal U := ⟨F.eqn, F.ideal_eq.symm ▸ Ideal.mem_span_singleton_self F.eqn⟩
  let j := idealSection I U.1 (affineIdealEquation I U a)
  let : IsIso (sectionMap j) :=
    SmoothCenterBlowupCharts.idealModuleFrame I U F.eqn F.regular F.ideal_eq
  let b := idealPowerSection j n
  have hb : IsIso (sectionMap b) := idealPowerSection_frame I U.1 j inferInstance n
  let w := tensorSection (tensorPower (idealModule I) n) N U.1 b F.target
  have hw : IsIso (sectionMap w) := tensor_frame hb F.target_frame
  apply determinantFrame_image (I := I) (n := n)
  exact ⟨F.eqn, F.regular, F.ideal_eq, w, F.target, hw, F.target_frame,
    (idealPowerAction_section I U.1 j n F.target).trans
      (by rw [show (idealInclusion I).app U.1 j = F.eqn from
        idealInclusion_section I U.1 (affineIdealEquation I U a)])⟩

set_option backward.isDefEq.respectTransparency false in
private theorem assembleImage {I : X.IdealSheafData} {n : ℕ} (f : M ⟶ N)
    (hM : IsLineBundle M) (hN : IsLineBundle N) (hI : IsEffectiveCartier I)
    (h : ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧ Nonempty (DeterminantFrame f I n U)) :
    Mono f ∧ Nonempty (N ≅ tensor M (tensorPower (dual (idealModule I)) n)) ∧
      ∀ U : X.affineOpens, LinearMap.range (onSections f U.1) =
        (I.ideal U ^ n) • (⊤ : Submodule Γ(X, U.1) Γ(N, U.1)) := by
  let μ := idealPowerAction I n N
  have hloc (W : X.Opens) (x : X) (hx : x ∈ W) :
      ∃ V : X.affineOpens, V.1 ≤ W ∧ x ∈ V.1 ∧ Nonempty (DeterminantFrame f I n V) := by
    obtain ⟨U, hxU, ⟨F⟩⟩ := h x
    obtain ⟨r, hr, hxr⟩ := U.2.exists_basicOpen_le (⟨x, hx⟩ : W) hxU
    exact ⟨X.affineBasicOpen (U := U) r, hr, hxr, ⟨determinantFrame_restrict F (X.basicOpen_le r)⟩⟩
  have hf := locallyInjective (f := f) fun W x hx ↦ by
    obtain ⟨V, hV, hxV, ⟨F⟩⟩ := hloc W x hx
    exact ⟨V.1, hV, hxV, (determinantFrame_image F).1⟩
  have hμ := locallyInjective (f := μ) fun W x hx ↦ by
    obtain ⟨V, hV, hxV, ⟨F⟩⟩ := hloc W x hx
    exact ⟨V.1, hV, hxV, (image_idealPowerAction F).1⟩
  have localImage (W : X.Opens) (x : X) (hx : x ∈ W) :
      ∃ V : X.Opens, ∃ (_ : V ≤ W), x ∈ V ∧
        LinearMap.range (onSections f V) = LinearMap.range (onSections μ V) := by
    obtain ⟨V, hV, hxV, ⟨F⟩⟩ := hloc W x hx
    exact ⟨V.1, hV, hxV, (determinantFrame_image F).2.trans (image_idealPowerAction F).2.symm⟩
  have hfg (W : X.Opens) : LinearMap.range (onSections f W) =
      LinearMap.range (onSections μ W) := le_antisymm
    (range_le_of_locally (fun U x hx ↦ by
      obtain ⟨V, hV, hxV, hV'⟩ := localImage U x hx
      exact ⟨V, hV, hxV, hV'.le⟩) hμ W)
    (range_le_of_locally (fun U x hx ↦ by
      obtain ⟨V, hV, hxV, hV'⟩ := localImage U x hx
      exact ⟨V, hV, hxV, hV'.ge⟩) hf W)
  have hJ := SmoothCenterBlowupCharts.idealModuleLineBundle I hI
  refine ⟨?_, ⟨twistOfImage hJ n (isoOfSameImage f μ hf hμ hfg)⟩, fun U ↦ ?_⟩
  · constructor
    intro L g g' hw
    apply (Scheme.Modules.toPresheaf X).map_injective
    ext U t
    apply hf U
    exact congrArg (fun a : L ⟶ N ↦ a.app U t) hw
  · apply affineRange_of_local f I (lineBundle_quasicoherent hM) (lineBundle_quasicoherent hN) n U
    intro x hx
    obtain ⟨V, hV, hxV, ⟨F⟩⟩ := hloc U.1 x hx
    obtain ⟨r, hr, hxr⟩ := U.2.exists_basicOpen_le (⟨x, hxV⟩ : V.1) hx
    exact ⟨r, hxr, (determinantFrame_image
      (determinantFrame_restrict (V := X.affineBasicOpen (U := U) r) F hr)).2⟩

end AssembleImage


open private pullback_frame from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierAndWeilDivisors

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
private lemma determinantFrame_onAdaptedChart {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) {d : ℕ}
    (U : X.affineOpens) (V : (B I).affineOpens)
    (v : V.1 ≤ π I ⁻¹ᵁ U.1) (x : Fin d → Γ(X, U.1)) (T : Finset (Fin d)) (j : T)
    (r : MvPolynomial (Fin d) k →+* Γ(B I, V.1)) (he' : r.Etale)
    (hI : I.ideal U = Ideal.span (x '' (T : Set (Fin d))))
    {δ : (Scheme.Modules.pullback (π I)).obj (relativeDifferentialForms s d) ⟶
      relativeDifferentialForms (π I ≫ s) d}
    (hδ : IsDeterminantPullback s (π I) d δ) :
    letI : Algebra k Γ(X, U.1) :=
      ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ s.appLE ⊤ U.1 le_top).hom.toAlgebra
    (MvPolynomial.aeval (R := k) x).toRingHom.Etale →
    (∀ p, (π I).appLE U.1 V.1 v (MvPolynomial.aeval (R := k) x p) =
      r (chartSubstitution k T j.1 p)) →
    Nonempty (DeterminantFrame δ (exceptionalIdeal I) (T.card - 1) V) := by
  intro he h
  let P := MvPolynomial (Fin d) k
  let A := Γ(X, U.1)
  let D := Γ(B I, V.1)
  let K := CommRingCat.of k
  let f := π I
  let q := f.appLE U.1 V.1 v
  let a : K ⟶ A := (Scheme.ΓSpecIso K).inv ≫ s.appLE ⊤ U.1 le_top
  let b : K ⟶ D := (Scheme.ΓSpecIso K).inv ≫ (f ≫ s).appLE ⊤ V.1 le_top
  let : Algebra k A := a.hom.toAlgebra
  let : Algebra k D := b.hom.toAlgebra
  let t : P →ₐ[k] A := MvPolynomial.aeval x
  let : Algebra P A := t.toRingHom.toAlgebra
  let : Algebra.Etale P A := he
  let : IsScalarTower k P A := IsScalarTower.of_algebraMap_eq' t.comp_algebraMap.symm
  let : Algebra P D := r.toAlgebra
  let : Algebra.Etale P D := he'
  have hab : a ≫ q = b := by
    dsimp only [a, b, q]
    rw [Category.assoc, Scheme.Hom.appLE_comp_appLE]
  let : IsScalarTower k P D := IsScalarTower.of_algebraMap_eq fun z ↦ by
    have hh := h (algebraMap k P z)
    change q (t (algebraMap k P z)) = r (chartSubstitution k T j.1 (algebraMap k P z)) at hh
    rw [t.commutes, (chartSubstitution k T j.1).commutes] at hh
    exact (congrArg (fun g : K ⟶ D ↦ g z) hab).symm.trans hh
  let y : Fin d → D := fun i ↦ r (MvPolynomial.X i)
  let m : Γ(relativeDifferentialForms s d, U.1) := exteriorProduct (relativeDifferentials s) d U.1
    (fun i ↦ (relativeDifferential s).d (x i))
  let n : Γ(relativeDifferentialForms (f ≫ s) d, V.1) :=
    exteriorProduct (relativeDifferentials (f ≫ s)) d V.1 (fun i ↦ (relativeDifferential (f ≫ s)).d (y i))
  have hm : IsIso (sectionMap m) := fieldWedgeFrame s U x (etaleCoordinateBasis (k := k) (d := d) A) fun i ↦ by
    have hi := etaleCoordinateBasis_apply (k := k) A i
    exact hi.trans (congrArg (KaehlerDifferential.D k A) (MvPolynomial.aeval_X x i))
  have hn : IsIso (sectionMap n) := fieldWedgeFrame (f ≫ s) V y (etaleCoordinateBasis (k := k) (d := d) D)
    (etaleCoordinateBasis_apply (k := k) D)
  obtain ⟨hreg, hspan⟩ := chartEquation s I U V v x T j r he' hI h
  let m' := restrictSection (homOfLE v) (pullSection f (relativeDifferentialForms s d) U.1 m)
  exact ⟨⟨r (MvPolynomial.X j.1), hreg, hspan, m', n,
    isIso_restrict_frame v _ (pullback_frame f m hm), hn,
    adaptedWedge_onAffine s I U V v x T j r hδ h⟩⟩

open private fieldSectionsMap fieldSectionsMap_comp standardNeighborhood standardOfBasicOpen
  differentialFrame ideal_eq_top_off_support from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothCenterBlowupCharts

set_option backward.isDefEq.respectTransparency false in
private lemma offCenter_restrictIso {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.Opens)
    (hU : U ≤ I.support.compl) : IsIso (π I ∣_ U) := by
  let C : X.Opens := I.support.compl
  let f := π I
  let V := C.ι ⁻¹ᵁ U
  have hV : C.ι ''ᵁ V = U := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
      inf_eq_right.mpr hU]
  let : IsIso (f ∣_ C) := BlowupUniversalProperty.offCenter X I
  have h := (Arrow.isIso_iff_isIso_of_isIso (morphismRestrictRestrict f C V).hom).mp
    (show IsIso (f ∣_ C ∣_ V) from inferInstance)
  exact hV ▸ h

set_option backward.isDefEq.respectTransparency false in
private lemma isIso_app_of_restrict {X Y : Scheme.{u}} (f : Y ⟶ X) (U : X.Opens)
    [IsIso (f ∣_ U)] : IsIso (f.app U) := by
  have hU : U.ι ''ᵁ (⊤ : U.toScheme.Opens) = U := by simp
  have h := morphismRestrict_appTop f U
  have h' : IsIso (f.app (U.ι ''ᵁ (⊤ : U.toScheme.Opens))) := by
    let ψ := Y.presheaf.map (eqToHom (image_morphismRestrict_preimage f U ⊤)).op
    have hh : IsIso (f.app (U.ι ''ᵁ (⊤ : U.toScheme.Opens)) ≫ ψ) := h ▸ inferInstance
    exact (isIso_comp_right_iff _ ψ).mp hh
  exact hU ▸ h'

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
private lemma determinantFrame_offCenter {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) {d : ℕ}
    (hs : SmoothOfRelativeDimension d s)
    {δ : (Scheme.Modules.pullback (π I)).obj (relativeDifferentialForms s d) ⟶
      relativeDifferentialForms (π I ≫ s) d}
    (hδ : IsDeterminantPullback s (π I) d δ)
    (n : ℕ) (y : B I) (hy : π I y ∈ I.support.compl) :
    ∃ V : (B I).affineOpens, y ∈ V.1 ∧ Nonempty (DeterminantFrame δ (exceptionalIdeal I) n V) := by
  let f := π I
  obtain ⟨U₀, hU₀, hstd₀⟩ := standardNeighborhood s hs (f y)
  obtain ⟨z, hz, hyz⟩ := U₀.2.exists_basicOpen_le (⟨f y, hy⟩ : (I.support.compl : X.Opens)) hU₀
  let U := X.affineBasicOpen (U := U₀) z
  have hU : (fieldSectionsMap s U.1).IsStandardSmoothOfRelativeDimension d :=
    standardOfBasicOpen s U₀ z d hstd₀
  let : IsIso (f ∣_ U.1) := offCenter_restrictIso I U.1 hz
  let : IsIso (f.app U.1) := isIso_app_of_restrict f U.1
  let : IsAffine U.1.toScheme := U.2
  let V : (B I).affineOpens := ⟨f ⁻¹ᵁ U.1, IsAffine.of_isIso (f ∣_ U.1)⟩
  let A := Γ(X, U.1)
  let D := Γ(B I, V.1)
  let q := f.app U.1
  let : Algebra k A := (fieldSectionsMap s U.1).toAlgebra
  let : Algebra k D := (fieldSectionsMap (f ≫ s) V.1).toAlgebra
  let : Algebra A D := q.hom.toAlgebra
  let : IsScalarTower k A D := IsScalarTower.of_algebraMap_eq'
    (fieldSectionsMap_comp s f U.1)
  let : Algebra.IsStandardSmoothOfRelativeDimension d k A := hU
  let : Algebra.Etale A D := RingHom.Etale.of_bijective (ConcreteCategory.bijective_of_isIso q)
  obtain ⟨b, x, hb⟩ := differentialFrame (k := k) (A := A) d
  let c := (b.baseChange D).map (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k A D)
  have hc (i : Fin d) : c i = KaehlerDifferential.D k D (q (x i)) := by
    dsimp only [c]
    rw [Module.Basis.map_apply, Module.Basis.baseChange_apply, hb,
      KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
      KaehlerDifferential.mapBaseChange_tmul, one_smul, KaehlerDifferential.map_D]
    rfl
  let m : Γ(relativeDifferentialForms s d, U.1) :=
    exteriorProduct (relativeDifferentials s) d U.1 (fun i ↦ (relativeDifferential s).d (x i))
  let n' : Γ(relativeDifferentialForms (f ≫ s) d, V.1) :=
    exteriorProduct (relativeDifferentials (f ≫ s)) d V.1
      (fun i ↦ (relativeDifferential (f ≫ s)).d (q (x i)))
  have hm : IsIso (sectionMap m) := fieldWedgeFrame s U x b hb
  have hn : IsIso (sectionMap n') := fieldWedgeFrame (f ≫ s) V (q ∘ x) c hc
  have hi : (exceptionalIdeal I).ideal V = Ideal.span {(1 : D)} := by
    rw [BlowupOfIdeal.imageIdealSections I f U V (show V.1 ≤ f ⁻¹ᵁ U.1 from le_rfl),
      ideal_eq_top_off_support I U hz, Ideal.map_top, Ideal.span_singleton_one]
  refine ⟨V, hyz, ⟨⟨1, Submonoid.one_mem _, hi, pullSection f (relativeDifferentialForms s d) U.1 m,
    n', pullback_frame f m hm, hn, ?_⟩⟩⟩
  rw [one_pow, one_smul]
  exact hδ U.1 x

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
/-- The determinant of the blowup projection vanishes to order `c - 1`
along the exceptional divisor and identifies the corresponding canonical lines. -/
theorem canonicalBundle : CanonicalBundleStatement.{u} := by
  intro k _ _ X s I d c h
  classical
  obtain ⟨δ, hδ⟩ := exists_determinantPullback s (π I) d
  have hloc (y : B I) :
      ∃ V : (B I).affineOpens, y ∈ V.1 ∧
        Nonempty (DeterminantFrame δ (exceptionalIdeal I) (c - 1) V) := by
    by_cases hy : π I y ∈ I.support
    · have hy' : π I y ∈ Set.range (i I) := by
        rwa [Scheme.IdealSheafData.range_subschemeι]
      obtain ⟨z, hz⟩ := hy'
      obtain ⟨U, hU, x, he, hi⟩ := SmoothCenterBlowupCharts.adaptedCoordinates s I d c h z
      let T : Finset (Fin d) := Finset.univ.map (Fin.castLEEmb h.le_dim)
      have hi' : I.ideal U = Ideal.span (x '' (T : Set (Fin d))) := by
        rw [hi]
        congr 1
        simp [T, Set.range_comp']
      have hyU : π I y ∈ U.1 := hz ▸ hU
      obtain ⟨V, hyV, _, hv, j, r, hre, hr⟩ :=
        exists_adaptedAffineChart s I U x T hi' ⊤ y trivial hyU he
      have hT : T.card = c := by simp [T]
      exact ⟨V, hyV, hT ▸ determinantFrame_onAdaptedChart s I U V hv x T j r hre hi' hδ he hr⟩
    · exact determinantFrame_offCenter s I h.ambient hδ (c - 1) y hy
  have hK := smoothCanonicalLine (π I ≫ s) d (SmoothCenterBlowupCharts.smoothBlowup s I d c h)
  have hW := pullbackIsLineBundle (π I) _ (smoothCanonicalLine s d h.ambient)
  have hE := (SmoothCenterBlowupCharts.exceptionalPullback I).1
  obtain ⟨hmono, hiso, himage⟩ := assembleImage δ hW hK hE hloc
  exact ⟨hK, hW, SmoothCenterBlowupCharts.idealModuleLineBundle _ hE, hiso, δ, hmono, hδ, himage⟩


set_option maxHeartbeats 500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The monomorphism with the stated affine images is invertible on the
complement of the support of the ideal. -/
theorem isIso_offExceptional {M N : X.Modules} (J : X.IdealSheafData) (n : ℕ)
    (f : M ⟶ N) [Mono f]
    (hf : ∀ U : X.affineOpens, LinearMap.range (onSections f U.1) =
      (J.ideal U ^ n) • (⊤ : Submodule Γ(X, U.1) Γ(N, U.1))) :
    let U : X.Opens := J.support.compl
    IsIso ((Scheme.Modules.restrictFunctor U.ι).map f) := by
  let U : X.Opens := J.support.compl
  let g := (Scheme.Modules.restrictFunctor U.ι).map f
  let F : U.toScheme.Modules ⥤ TopCat.Sheaf AddCommGrpCat.{u} U.toScheme :=
    SheafOfModules.toSheaf U.toScheme.ringCatSheaf
  have hb : Opens.IsBasis (Set.range (fun W : U.toScheme.affineOpens ↦ W.1)) := by
    rw [Subtype.range_coe]
    exact U.toScheme.isBasis_affineOpens
  have h : IsIso (F.map g) := by
    apply TopCat.Sheaf.isIso_iff_isIso_basis hb
    intro W
    let V : X.affineOpens := ⟨U.ι ''ᵁ W.1, W.2.image_of_isOpenImmersion U.ι⟩
    have htop := ideal_eq_top_off_support J V (U.ι_image_le W.1)
    have hrange := hf V
    rw [htop, Ideal.top_pow, Submodule.top_smul] at hrange
    have hsurj := LinearMap.range_eq_top.mp hrange
    have hsurj' : Function.Surjective (f.app V.1) := hsurj
    have hmono : Mono (f.val.app (op V.1)) :=
      inferInstanceAs (Mono ((SheafOfModules.evaluation X.ringCatSheaf (op V.1)).map f))
    have hinj : Function.Injective (f.app V.1) := (ModuleCat.mono_iff_injective _).mp hmono
    exact (ConcreteCategory.isIso_iff_bijective _).mpr ⟨hinj, hsurj'⟩
  let : IsIso (F.map g) := h
  let : IsIso ((Scheme.Modules.toPresheaf U.toScheme).map g) :=
    Functor.map_isIso (TopCat.Sheaf.forget _ _) (F.map g)
  exact isIso_of_reflects_iso g (Scheme.Modules.toPresheaf U.toScheme)
end SchemeFoundations.SmoothCenterBlowupCanonical
