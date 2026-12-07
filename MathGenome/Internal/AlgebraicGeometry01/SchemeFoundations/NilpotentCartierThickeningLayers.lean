import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.NilpotentCartierThickeningLayers
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FormalFunctions
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperCohomologyFiniteness
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FiniteTwistPresentations
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Category.ModuleCat.Kernels
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u v

set_option linter.style.haveILetI false

namespace SchemeFoundations.NilpotentCartierThickeningLayers

open Specs.SchemeFoundations.NilpotentCartierThickeningLayers
open Scheme.IdealSheafData (inclusion inclusion_comp inclusion_subschemeι)

/-- Sections of the actual thickening over an ambient affine open are the
quotient by the corresponding power of the chart ideal. -/
abbrev thickeningAffineRingEquiv :=
  @Specs.SchemeFoundations.NilpotentCartierThickeningLayers.thickeningAffineRingEquiv

@[simp]
theorem thickeningAffineRingEquiv_mk {W : Scheme.{u}} (J : W.IdealSheafData)
    (U : W.affineOpens) (n : ℕ) (r : Γ(W, U.val)) :
    thickeningAffineRingEquiv J U n (Ideal.Quotient.mk _ r) = (thickeningι J n).app U.val r :=
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem thickeningAffineRingEquiv_transition {W : Scheme.{u}} (J : W.IdealSheafData)
    (U : W.affineOpens) {m n : ℕ} (h : m ≤ n) (x : Γ(W, U.val) ⧸ (J.ideal U) ^ n) :
    (thickeningTransition J h).appLE ((thickeningι J n) ⁻¹ᵁ U.val)
      ((thickeningι J m) ⁻¹ᵁ U.val) (thickeningTransition_preimage J h U.val).ge
      (thickeningAffineRingEquiv J U n x) =
      thickeningAffineRingEquiv J U m (Ideal.Quotient.factor (Ideal.pow_le_pow_right h) x) := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [Ideal.Quotient.factor_mk, thickeningAffineRingEquiv_mk, thickeningAffineRingEquiv_mk]
  have hi : thickeningTransition J h ≫ thickeningι J n = thickeningι J m :=
    Scheme.IdealSheafData.inclusion_subschemeι _
  have he := Scheme.Hom.congr_app hi.symm U.val
  rw [Scheme.Hom.comp_app, Category.assoc] at he
  rw [Scheme.Hom.appLE, ← CommRingCat.comp_apply]
  have hh : eqToHom (thickeningTransition_preimage J h U.val).symm =
      homOfLE (thickeningTransition_preimage J h U.val).ge := Subsingleton.elim _ _
  rw [show eqToHom _ = _ from hh] at he
  exact congrArg (fun f : Γ(W, U.val) ⟶ _ ↦ f r) he.symm

theorem thickeningAffineRingEquiv_restrict {W : Scheme.{u}} (J : W.IdealSheafData)
    {U V : W.affineOpens} (h : V ≤ U) (n : ℕ) (x : Γ(W, U.val) ⧸ (J.ideal U) ^ n) :
    ((thickening J n).presheaf.map
      (homOfLE ((thickeningι J n).preimage_mono h)).op)
        (thickeningAffineRingEquiv J U n x) =
      thickeningAffineRingEquiv J V n
        (Ideal.quotientMap ((J.ideal V) ^ n)
          (W.presheaf.map (homOfLE (show V.val ≤ U.val from h)).op).hom
          (show (J.ideal U) ^ n ≤ _ from (J ^ n).ideal_le_comap_ideal h) x) := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  simp only [Ideal.quotientMap_mk, thickeningAffineRingEquiv_mk]
  let a := homOfLE (show V.val ≤ U.val from h)
  have hn := ((thickeningι J n).naturality a.op).symm
  have he : (Opens.map (thickeningι J n).base).map a =
      homOfLE ((thickeningι J n).preimage_mono h) := Subsingleton.elim _ _
  rw [show a.op.unop = a from rfl, he] at hn
  exact congrArg (fun f : Γ(W, U.val) ⟶ _ ↦ f r) hn

/-- A kernel in sheaves of modules evaluates to the kernel on sections.
The equivalence sends a section to its image under the kernel inclusion. -/
def kernelSectionsEquiv {W : Scheme.{u}} {M N : W.Modules}
    (f : M ⟶ N) (U : W.Opens) :
    let G := SheafOfModules.evaluation W.ringCatSheaf (Opposite.op U)
    G.obj (kernel f) ≃ₗ[W.ringCatSheaf.obj.obj (Opposite.op U)] (G.map f).hom.ker := by
  let G := SheafOfModules.evaluation W.ringCatSheaf (Opposite.op U)
  exact ((PreservesKernel.iso G f).trans (ModuleCat.kernelIsoKer (G.map f))).toLinearEquiv

set_option backward.isDefEq.respectTransparency false in
theorem kernelSectionsEquiv_apply {W : Scheme.{u}} {M N : W.Modules}
    (f : M ⟶ N) (U : W.Opens) (x : Γ(kernel f, U)) :
    (kernelSectionsEquiv f U x).val = (kernel.ι f).app U x := by
  let G := SheafOfModules.evaluation W.ringCatSheaf (Opposite.op U)
  change (((PreservesKernel.iso G f).hom ≫ (ModuleCat.kernelIsoKer (G.map f)).hom) ≫
    ModuleCat.ofHom (G.map f).hom.ker.subtype) x = (G.map (kernel.ι f)) x
  rw [Category.assoc, ModuleCat.kernelIsoKer_hom_ker_subtype,
    PreservesKernel.iso_hom, kernelComparison_comp_ι]

open MvPolynomial in
/-- Scaling all variable values multiplies evaluation of a homogeneous
polynomial by the matching power of the scale. -/
theorem eval₂_mul_variables_of_isHomogeneous
    {σ R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (x : σ → S) (r : S)
    {P : MvPolynomial σ R} {n : ℕ} (hP : P.IsHomogeneous n) :
    P.eval₂ f (fun i ↦ r * x i) = r ^ n * P.eval₂ f x := by
  classical
  rw [eval₂_eq, eval₂_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  simp only [mul_pow, Finset.prod_mul_distrib]
  have he := hP.degree_eq_sum_deg_support hd
  rw [Finset.prod_pow_eq_pow_sum, ← he]
  ac_rfl

section PrincipalThickenings

variable {R : Type u} [CommRing R]

/-- The kernel of restriction between successive principal thickenings has a frame
given by the corresponding power of the chosen regular equation. -/
theorem principalPowerKernel (r : R) (hr : r ∈ nonZeroDivisors R) (n : ℕ) :
    ∃ e : (R ⧸ principalIdeal r) ≃ₗ[R] (principalPowerTransition r n).ker,
      ∀ a : R, (e (Ideal.Quotient.mk (principalIdeal r) a)).val =
        Ideal.Quotient.mk (principalIdeal r ^ (n + 1)) (a * r ^ n) := by
  let I := principalIdeal r
  let T := principalPowerTransition r n
  let f : R →ₗ[R] R ⧸ I ^ (n + 1) :=
    (Ideal.Quotient.mkₐ R (I ^ (n + 1))).toLinearMap.comp (LinearMap.mulRight R (r ^ n))
  let g : R →ₗ[R] T.ker := f.codRestrict _ fun x ↦ by
    change Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ n))
      (Ideal.Quotient.mk (I ^ (n + 1)) (x * r ^ n)) = 0
    rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem, Ideal.span_singleton_pow]
    exact Ideal.mem_span_singleton'.mpr ⟨x, rfl⟩
  have hg : LinearMap.ker g = I := by
    ext x
    change (g x = 0 ↔ x ∈ I)
    have hz : g x = 0 ↔ Ideal.Quotient.mk (I ^ (n + 1)) (x * r ^ n) = 0 :=
      ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ Subtype.ext h⟩
    rw [hz, Ideal.Quotient.eq_zero_iff_mem, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton', Ideal.mem_span_singleton']
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, (mul_cancel_right_mem_nonZeroDivisors (pow_mem hr n)).mp (by
      rw [mul_assoc, ← pow_succ', ha])⟩, fun ⟨a, ha⟩ ↦ ⟨a, by
      rw [pow_succ', ← mul_assoc, ha]⟩⟩
  have hsurj : Function.Surjective g := by
    intro x
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective x.val
    have hm : a ∈ I ^ n := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      have h := x.property
      change Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ n)) x.val = 0 at h
      rw [← ha, Ideal.Quotient.factor_mk] at h
      exact h
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at hm
    obtain ⟨b, rfl⟩ := hm
    exact ⟨b, Subtype.ext ha⟩
  refine ⟨(Submodule.quotEquivOfEq I (LinearMap.ker g) hg.symm).trans
    (g.quotKerEquivOfSurjective hsurj), fun a ↦ ?_⟩
  rfl

end PrincipalThickenings


set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- The kernel sheaf on the larger thickening has, on each Cartier chart,
a frame given by the indicated power of the local equation. -/
theorem thickeningLayer_affineFrame {W : Scheme.{u}} (J : W.IdealSheafData)
    (U : W.affineOpens) (n : ℕ) (r : Γ(W, U.val)) (hr : r ∈ nonZeroDivisors _)
    (hJ : J.ideal U = Ideal.span {r}) :
    let V := (thickeningι J (n + 1)) ⁻¹ᵁ U.val
    ∃ e : (Γ(W, U.val) ⧸ Ideal.span {r}) ≃ Γ(thickeningLayer J n, V),
      ∀ a : Γ(W, U.val),
        Scheme.Modules.Hom.app (kernel.ι (thickeningLayerMap J n)) V (e (Ideal.Quotient.mk _ a)) =
          (thickeningι J (n + 1)).app U.val (a * r ^ n) := by
  let V := (thickeningι J (n + 1)) ⁻¹ᵁ U.val
  let t := thickeningTransition J (Nat.le_succ n)
  let f := thickeningLayerMap J n
  let I : Ideal Γ(W, U.val) := Ideal.span {r}
  let Q (j : ℕ) : (Γ(W, U.val) ⧸ I ^ j) ≃+* Γ(thickening J j, (thickeningι J j) ⁻¹ᵁ U.val) :=
    (Ideal.quotEquivOfEq (congrArg (· ^ j) hJ.symm)).trans (thickeningAffineRingEquiv J U j)
  have hQ (j : ℕ) (a : Γ(W, U.val)) :
      Q j (Ideal.Quotient.mk _ a) = (thickeningι J j).app U.val a := rfl
  let G := SheafOfModules.evaluation (thickening J (n + 1)).ringCatSheaf (Opposite.op V)
  let eK := kernelSectionsEquiv f V
  let T := principalPowerTransition r n
  have hmem (x : Γ(W, U.val) ⧸ I ^ (n + 1)) :
      T x = 0 ↔ (G.map f).hom (Q (n + 1) x) = 0 := by
    let h := Ideal.pow_le_pow_right (I := I) (Nat.le_succ n)
    let b := t.appLE V ((thickeningι J n) ⁻¹ᵁ U.val)
      (thickeningTransition_preimage J (Nat.le_succ n) U.val).ge
    have hh : IsIso ((thickening J n).presheaf.map
        (homOfLE (thickeningTransition_preimage J (Nat.le_succ n) U.val).ge).op) := by
      have e : (thickeningι J n) ⁻¹ᵁ U.val = t ⁻¹ᵁ V :=
        (thickeningTransition_preimage J (Nat.le_succ n) U.val).symm
      have he : homOfLE e.le = eqToHom e := Subsingleton.elim _ _
      rw [he]
      infer_instance
    have hb : b (Q (n + 1) x) = Q n (Ideal.Quotient.factor h x) := by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      simp only [hQ, Ideal.Quotient.factor_mk]
      have eq := thickeningAffineRingEquiv_transition J U (Nat.le_succ n)
        (Ideal.Quotient.mk _ a)
      simpa only [b, t, V, Ideal.Quotient.factor_mk, thickeningAffineRingEquiv_mk] using eq
    change Ideal.Quotient.factor h x = 0 ↔ t.app V (Q (n + 1) x) = 0
    rw [← (Q n).map_eq_zero_iff, ← hb]
    let s := (thickening J n).presheaf.map
      (homOfLE (thickeningTransition_preimage J (Nat.le_succ n) U.val).ge).op
    change s (t.app V (Q (n + 1) x)) = 0 ↔ _
    rw [← map_zero s.hom]
    exact (ConcreteCategory.bijective_of_isIso s).1.eq_iff
  let eSub : T.ker ≃ (G.map f).hom.ker :=
    (Q (n + 1)).toEquiv.subtypeEquiv (fun x ↦ hmem x)
  obtain ⟨e, he⟩ := principalPowerKernel r hr n
  refine ⟨e.toEquiv.trans (eSub.trans eK.symm.toEquiv), ?_⟩
  intro a
  change Scheme.Modules.Hom.app (kernel.ι f) V (eK.symm (eSub (e (Ideal.Quotient.mk I a)))) = _
  rw [← kernelSectionsEquiv_apply, LinearEquiv.apply_symm_apply]
  change Q (n + 1) (e (Ideal.Quotient.mk I a)).val = _
  rw [he, hQ]

/-- The chosen affine frame for the layer, with the indicated local equation. -/
def thickeningLayerFrame {W : Scheme.{u}} (J : W.IdealSheafData)
    (U : W.affineOpens) (n : ℕ) (r : Γ(W, U.val)) (hr : r ∈ nonZeroDivisors _)
    (hJ : J.ideal U = Ideal.span {r}) :
    let V := (thickeningι J (n + 1)) ⁻¹ᵁ U.val
    (Γ(W, U.val) ⧸ Ideal.span {r}) ≃ Γ(thickeningLayer J n, V) :=
  (thickeningLayer_affineFrame J U n r hr hJ).choose

theorem thickeningLayerFrame_mk {W : Scheme.{u}} (J : W.IdealSheafData)
    (U : W.affineOpens) (n : ℕ) (r : Γ(W, U.val)) (hr : r ∈ nonZeroDivisors _)
    (hJ : J.ideal U = Ideal.span {r}) (a : Γ(W, U.val)) :
    Scheme.Modules.Hom.app (kernel.ι (thickeningLayerMap J n))
      ((thickeningι J (n + 1)) ⁻¹ᵁ U.val)
        (thickeningLayerFrame J U n r hr hJ (Ideal.Quotient.mk _ a)) =
      (thickeningι J (n + 1)).app U.val (a * r ^ n) :=
  (thickeningLayer_affineFrame J U n r hr hJ).choose_spec a

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Restricting the frame multiplies its coefficient by the (n)-th power
of the ratio of the two local equations. -/
theorem thickeningLayerFrame_restrict {W : Scheme.{u}} (J : W.IdealSheafData)
    {U V : W.affineOpens} (h : V ≤ U) (n : ℕ) {r : Γ(W, U.val)} {s : Γ(W, V.val)}
    (hr : r ∈ nonZeroDivisors _) (hs : s ∈ nonZeroDivisors _)
    (hU : J.ideal U = Ideal.span {r}) (hV : J.ideal V = Ideal.span {s})
    (u : Γ(W, V.val)) (a : Γ(W, U.val)) :
    let ρ := (W.presheaf.map (homOfLE (show V.val ≤ U.val from h)).op).hom
    ρ r = u * s →
      (thickeningLayer J n).val.map
          (homOfLE ((thickeningι J (n + 1)).preimage_mono h)).op
          (thickeningLayerFrame J U n r hr hU (Ideal.Quotient.mk _ a)) =
        thickeningLayerFrame J V n s hs hV (Ideal.Quotient.mk _ (ρ a * u ^ n)) := by
  intro ρ hρ
  let i := thickeningι J (n + 1)
  let j := kernel.ι (thickeningLayerMap J n)
  let U' := i ⁻¹ᵁ U.val
  let V' := i ⁻¹ᵁ V.val
  let b := homOfLE (show V.val ≤ U.val from h)
  let b' := homOfLE (i.preimage_mono h)
  let x := thickeningLayerFrame J U n r hr hU (Ideal.Quotient.mk _ a)
  have hj : Function.Injective (Scheme.Modules.Hom.app j V') := by
    intro y z hz
    apply (kernelSectionsEquiv (thickeningLayerMap J n) V').injective
    apply Subtype.ext
    simpa only [kernelSectionsEquiv_apply] using hz
  apply hj
  have hn := (PresheafOfModules.naturality_apply j.val b'.op x).symm
  change (SheafOfModules.unit (thickening J (n + 1)).ringCatSheaf).val.map b'.op
      (Scheme.Modules.Hom.app j U' x) =
    Scheme.Modules.Hom.app j V' ((thickeningLayer J n).val.map b'.op x) at hn
  rw [← hn]
  rw [show Scheme.Modules.Hom.app j U' x = i.app U.val (a * r ^ n) from
        thickeningLayerFrame_mk J U n r hr hU a,
      thickeningLayerFrame_mk J V n s hs hV]
  let e := thickeningAffineRingEquiv_restrict J h (n + 1) (Ideal.Quotient.mk _ (a * r ^ n))
  simp only [Ideal.quotientMap_mk, thickeningAffineRingEquiv_mk] at e
  change ((thickening J (n + 1)).presheaf.map b'.op) (i.app U.val (a * r ^ n)) =
    i.app V.val ((ρ a * u ^ n) * s ^ n)
  rw [e]
  congr 1
  rw [map_mul, map_pow, hρ, mul_pow, mul_assoc]

open MvPolynomial in
/-- Polynomial evaluation on an affine chart uses the powers of the same
Cartier equation that normalize the layer frame. -/
theorem thickeningLayerFrame_eval₂ {W : Scheme.{u}} (J : W.IdealSheafData)
    (U : W.affineOpens) (n : ℕ) (r : Γ(W, U.val)) (hr : r ∈ nonZeroDivisors _)
    (hJ : J.ideal U = Ideal.span {r}) {σ k : Type*} [CommSemiring k]
    (f : k →+* Γ(W, U.val)) (a : σ → Γ(W, U.val))
    {P : MvPolynomial σ k} (hP : P.IsHomogeneous n) :
    let i := thickeningι J (n + 1)
    Scheme.Modules.Hom.app (kernel.ι (thickeningLayerMap J n))
      (i ⁻¹ᵁ U.val) (thickeningLayerFrame J U n r hr hJ (Ideal.Quotient.mk _ (P.eval₂ f a))) =
      P.eval₂ ((i.app U.val).hom.comp f) (fun j ↦ (i.app U.val) (r * a j)) := by
  dsimp only
  rw [thickeningLayerFrame_mk]
  rw [show (fun j ↦ (thickeningι J (n + 1)).app U.val (r * a j)) =
      ((thickeningι J (n + 1)).app U.val).hom ∘ (fun j ↦ r * a j) from rfl,
    ← eval₂_comp_left, eval₂_mul_variables_of_isHomogeneous f a r hP, mul_comm (r ^ n)]

open MvPolynomial in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- A homogeneous polynomial in arbitrary lifts of the first layer has the
coefficient prescribed by the conormal frame. -/
theorem thickeningLayerFrame_eval₂_lifts {W : Scheme.{u}} (J : W.IdealSheafData)
    (U : W.affineOpens) (n : ℕ) (h : 2 ≤ n + 1)
    (r : Γ(W, U.val)) (hr : r ∈ nonZeroDivisors _)
    (hJ : J.ideal U = Ideal.span {r}) {σ k : Type*} [CommSemiring k]
    (f : k →+* Γ(W, U.val)) (a : σ → Γ(W, U.val))
    (x : σ → Γ(thickening J (n + 1), (thickeningι J (n + 1)) ⁻¹ᵁ U.val))
    (hx : ∀ j, (thickeningTransition J h).appLE ((thickeningι J (n + 1)) ⁻¹ᵁ U.val)
      ((thickeningι J 2) ⁻¹ᵁ U.val) (thickeningTransition_preimage J h U.val).ge (x j) =
      (thickeningι J 2).app U.val (r * a j))
    {P : MvPolynomial σ k} (hP : P.IsHomogeneous n) :
    P.eval₂ (((thickeningι J (n + 1)).app U.val).hom.comp f) x =
      Scheme.Modules.Hom.app (kernel.ι (thickeningLayerMap J n)) ((thickeningι J (n + 1)) ⁻¹ᵁ U.val)
        (thickeningLayerFrame J U n r hr hJ (Ideal.Quotient.mk _ (P.eval₂ f a))) := by
  classical
  let i := thickeningι J (n + 1)
  let i₂ := thickeningι J 2
  have hrep : ∀ j, ∃ b : Γ(W, U.val), i.app U.val b = x j :=
    fun j ↦ Scheme.IdealSheafData.subschemeι_app_surjective (J ^ (n + 1)) U (x j)
  choose b hb using hrep
  have hcorr : ∀ j, ∃ c : Γ(W, U.val), b j = r * (a j + c * r) := by
    intro j
    have ht := thickeningAffineRingEquiv_transition J U h (Ideal.Quotient.mk _ (b j))
    simp only [thickeningAffineRingEquiv_mk, Ideal.Quotient.factor_mk] at ht
    have hj := hx j
    rw [← hb j] at hj
    have hz : (i₂.app U.val).hom (b j - r * a j) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact ht.symm.trans hj
    have hz' : b j - r * a j ∈ (J.ideal U) ^ 2 := by
      change b j - r * a j ∈ (J ^ 2).ideal U
      rw [← Scheme.IdealSheafData.ker_subschemeι_app (J ^ 2) U]
      exact hz
    rw [hJ, Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at hz'
    obtain ⟨c, hc⟩ := hz'
    refine ⟨c, ?_⟩
    calc
      b j = r * a j + (b j - r * a j) := by ring
      _ = r * (a j + c * r) := by rw [← hc]; ring
  choose c hc using hcorr
  let a' (j : σ) := a j + c j * r
  have ha' : ∀ j, (Ideal.Quotient.mk (Ideal.span {r})) (a' j) =
      Ideal.Quotient.mk (Ideal.span {r}) (a j) := by
    intro j
    have hz : Ideal.Quotient.mk (Ideal.span {r}) r = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton r))
    simp only [a', map_add, map_mul, hz, mul_zero, add_zero]
  have hcoef : Ideal.Quotient.mk (Ideal.span {r}) (P.eval₂ f a') =
      Ideal.Quotient.mk (Ideal.span {r}) (P.eval₂ f a) := by
    rw [eval₂_comp_left, eval₂_comp_left]
    exact congrArg (fun g ↦ P.eval₂ ((Ideal.Quotient.mk (Ideal.span {r})).comp f) g)
      (funext ha')
  have hvar : x = fun j ↦ i.app U.val (r * a' j) := by
    funext j
    exact (hb j).symm.trans (congrArg (fun z ↦ i.app U.val z) (hc j))
  rw [hvar, ← thickeningLayerFrame_eval₂ J U n r hr hJ f a' hP, hcoef]

/-- On an affine chart the ideal of a smaller thickening in a larger thickening
is the image of the corresponding power of the ambient ideal. -/
theorem thickeningTransition_idealOnAffine {W : Scheme.{u}} (J : W.IdealSheafData)
    {m n : ℕ} (hmn : m ≤ n) (U : W.affineOpens) :
    let i := thickeningι J n
    let V : (thickening J n).affineOpens := ⟨i ⁻¹ᵁ U.val, U.property.preimage i⟩
    ((thickeningTransition J hmn).ker.ideal V) =
      ((J ^ m).ideal U).map (i.app U.val).hom := by
  let i := thickeningι J n
  let t := thickeningTransition J hmn
  let V : (thickening J n).affineOpens := ⟨i ⁻¹ᵁ U.val, U.property.preimage i⟩
  have hti : t ≫ i = thickeningι J m := inclusion_subschemeι _
  have h := congrArg (fun K : W.IdealSheafData ↦ K.ideal U) (show t.ker.map i = J ^ m by
    rw [Scheme.IdealSheafData.map_ker, hti, Scheme.IdealSheafData.ker_subschemeι])
  rw [Scheme.IdealSheafData.ideal_map_of_isAffineHom] at h
  change (t.ker.ideal V).comap (i.app U.val).hom = (J ^ m).ideal U at h
  exact ((congrArg (Ideal.map (i.app U.val).hom) h).symm.trans
    (Ideal.map_comap_of_surjective _ (Scheme.IdealSheafData.subschemeι_app_surjective _ U) _)).symm

private theorem ideal_eq_sup_of_map_eq {R S : Type u} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : Function.Surjective f) {I D : Ideal R}
    (he : D.map f = I.map f) (hle : RingHom.ker f ≤ I) :
    I = D ⊔ RingHom.ker f := by
  have he' := congrArg (Ideal.comap f) he
  rw [Ideal.comap_map_of_surjective' f hf, Ideal.comap_map_of_surjective' f hf,
    sup_eq_left.mpr hle] at he'
  exact he'.symm

set_option maxHeartbeats 700000 in
/-- Ambient generators of the square-zero layer generate the curve ideal modulo its square. -/
theorem generationModuloSquare_eq {W : Scheme.{u}} (J : W.IdealSheafData)
    (D : Ideal Γ(W, ⊤))
    (h : (thickeningTransition J (by decide : 1 ≤ 2)).ker =
      Scheme.IdealSheafData.ofIdealTop (D.map (thickeningι J 2).appTop.hom)) :
    J = Scheme.IdealSheafData.ofIdealTop D ⊔ J ^ 2 := by
  let i := thickeningι J 2
  apply Scheme.IdealSheafData.ext
  funext U
  let V : (thickening J 2).affineOpens := ⟨i ⁻¹ᵁ U.val, U.property.preimage i⟩
  let a := (i.app U.val).hom
  let r := (W.presheaf.map (homOfLE (show U.val ≤ ⊤ from le_top)).op).hom
  let r' := ((thickening J 2).presheaf.map (homOfLE (show V.val ≤ ⊤ from le_top)).op).hom
  have he := thickeningTransition_idealOnAffine J (by decide : 1 ≤ 2) U
  change (thickeningTransition J (by decide : 1 ≤ 2)).ker.ideal V =
    ((J ^ 1).ideal U).map a at he
  rw [h, pow_one, Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_map] at he
  have hnat : r'.comp i.appTop.hom = a.comp r := by
    change r'.comp (i.app ⊤).hom = a.comp r
    exact congrArg CommRingCat.Hom.hom (i.naturality (homOfLE (show U.val ≤ ⊤ from le_top)).op).symm
  change D.map (r'.comp i.appTop.hom) = (J.ideal U).map a at he
  rw [hnat, ← Ideal.map_map] at he
  have hp : (J.ideal U) ^ 2 ≤ J.ideal U := by
    simpa only [pow_one] using Ideal.pow_le_pow_right (I := J.ideal U) (Nat.le_succ 1)
  have hker : RingHom.ker a = (J.ideal U) ^ 2 :=
    (Scheme.IdealSheafData.ker_subschemeι_app (J ^ 2) U)
  have hle : RingHom.ker a ≤ J.ideal U := hker.le.trans hp
  have he' := ideal_eq_sup_of_map_eq a
    (Scheme.IdealSheafData.subschemeι_app_surjective (J ^ 2) U) he hle
  change J.ideal U = (Scheme.IdealSheafData.ofIdealTop D).ideal U ⊔ (J ^ 2).ideal U
  rw [Scheme.IdealSheafData.ofIdealTop_ideal]
  exact he'.trans (congrArg (fun K ↦ D.map r ⊔ K) hker)

/-- Global generators of the square-zero ideal on the second thickening give
ambient generators of the curve ideal modulo its square. -/
theorem generatesModuloSquare_of_generatesOnSecond {W : Scheme.{u}} (J : W.IdealSheafData)
    (D : Ideal Γ(W, ⊤))
    (h : (thickeningTransition J (by decide : 1 ≤ 2)).ker =
      Scheme.IdealSheafData.ofIdealTop (D.map (thickeningι J 2).appTop.hom)) :
    J ≤ Scheme.IdealSheafData.ofIdealTop D ⊔ J ^ 2 :=
  (generationModuloSquare_eq J D h).le

/-- A transition between thickenings of the same ideal is a closed immersion. -/
theorem thickeningTransition_isClosedImmersion {W : Scheme.{u}} (J : W.IdealSheafData)
    {m n : ℕ} (h : m ≤ n) : IsClosedImmersion (thickeningTransition J h) := by
  let i := thickeningι J n
  have : IsClosedImmersion i := inferInstanceAs (IsClosedImmersion (J ^ n).subschemeι)
  have : IsClosedImmersion (thickeningTransition J h ≫ i) := by
    rw [show thickeningTransition J h ≫ i = thickeningι J m from
      Scheme.IdealSheafData.inclusion_subschemeι _]
    infer_instance
  exact IsClosedImmersion.of_comp_isClosedImmersion (thickeningTransition J h) i

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
private theorem thickeningApp_eq_zero {W : Scheme.{u}} (J : W.IdealSheafData)
    (U : W.affineOpens) {m n : ℕ} (h : m ≤ n) (a : Γ(W, U.val)) :
    (thickeningTransition J h).app ((thickeningι J n) ⁻¹ᵁ U.val)
      ((thickeningι J n).app U.val a) = 0 ↔ a ∈ (J.ideal U) ^ m := by
  let i := thickeningι J n
  let t := thickeningTransition J h
  let V := i ⁻¹ᵁ U.val
  let V' := (thickeningι J m) ⁻¹ᵁ U.val
  have eq : V' = t ⁻¹ᵁ V := (thickeningTransition_preimage J h U.val).symm
  let ρ := (thickening J m).presheaf.map (homOfLE eq.le).op
  haveI : IsIso ρ := by
    dsimp only [ρ]
    rw [show homOfLE eq.le = eqToHom eq from Subsingleton.elim _ _]
    infer_instance
  have ht := thickeningAffineRingEquiv_transition J U h (Ideal.Quotient.mk _ a)
  simp only [thickeningAffineRingEquiv_mk, Ideal.Quotient.factor_mk] at ht
  change t.app V (i.app U.val a) = 0 ↔ a ∈ (J.ideal U) ^ m
  rw [← (ConcreteCategory.bijective_of_isIso ρ).1.eq_iff, map_zero ρ.hom,
    show ρ (t.app V (i.app U.val a)) = (thickeningι J m).app U.val a from ht]
  change a ∈ RingHom.ker ((thickeningι J m).app U.val).hom ↔ a ∈ (J ^ m).ideal U
  rw [Scheme.IdealSheafData.ker_subschemeι_app (J ^ m) U]

set_option backward.isDefEq.respectTransparency false in
private theorem layerInclusion_injective {W : Scheme.{u}} (J : W.IdealSheafData)
    (n : ℕ) (V : (thickening J (n + 1)).Opens) :
    Function.Injective (Scheme.Modules.Hom.app (layerInclusion J n) V) := by
  intro x y hxy
  apply (kernelSectionsEquiv (thickeningLayerMap J n) V).injective
  apply Subtype.ext
  exact (kernelSectionsEquiv_apply (thickeningLayerMap J n) V x).trans
    (hxy.trans (kernelSectionsEquiv_apply (thickeningLayerMap J n) V y).symm)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
private theorem thickeningLayer_killed_on_chart {W : Scheme.{u}} (J : W.IdealSheafData)
    (U : W.affineOpens) (n : ℕ)
    (a : Γ(thickening J (n + 1), (thickeningι J (n + 1)) ⁻¹ᵁ U.val))
    (ha : (firstInclusion J n).app ((thickeningι J (n + 1)) ⁻¹ᵁ U.val) a = 0)
    (s : Γ(thickeningLayer J n, (thickeningι J (n + 1)) ⁻¹ᵁ U.val)) : a • s = 0 := by
  let i := thickeningι J (n + 1)
  let V := i ⁻¹ᵁ U.val
  let f := thickeningLayerMap J n
  let l := layerInclusion J n
  obtain ⟨b, hb⟩ := Scheme.IdealSheafData.subschemeι_app_surjective (J ^ (n + 1)) U a
  obtain ⟨c, hc⟩ := Scheme.IdealSheafData.subschemeι_app_surjective (J ^ (n + 1)) U
    (Scheme.Modules.Hom.app l V s)
  have hb' : b ∈ J.ideal U := by
    rw [← hb] at ha
    simpa only [pow_one] using
      (thickeningApp_eq_zero J U (Nat.succ_le_succ (Nat.zero_le n)) b).mp ha
  have hs := (kernelSectionsEquiv f V s).property
  change (SheafOfModules.evaluation _ (Opposite.op V)).map f
    (kernelSectionsEquiv f V s).val = 0 at hs
  rw [kernelSectionsEquiv_apply, ← hc] at hs
  have hc' : c ∈ (J.ideal U) ^ n :=
    (thickeningApp_eq_zero J U (Nat.le_succ n) c).mp hs
  apply layerInclusion_injective J n V
  rw [Scheme.Modules.Hom.app_smul, map_zero]
  change a * (show Γ(thickening J (n + 1), V) from Scheme.Modules.Hom.app l V s) = 0
  rw [← hb, ← hc, ← map_mul ((i.app U.val).hom)]
  change b * c ∈ RingHom.ker (i.app U.val).hom
  rw [Scheme.IdealSheafData.ker_subschemeι_app (J ^ (n + 1)) U]
  change b * c ∈ (J.ideal U) ^ (n + 1)
  rw [pow_succ']
  exact Ideal.mul_mem_mul hb' hc'

theorem affineFrames : affineFramesType.{u} := by
  intro W J
  exact ⟨thickeningLayerFrame J, thickeningLayerFrame_mk J,
    @thickeningLayerFrame_restrict W J⟩

theorem affineLiftEval : affineLiftEvalType.{u} := by
  intro W J U n h r hr hJ σ k hk f a x hx P hP
  rw [thickeningLayerFrame_eval₂_lifts J U n h r hr hJ f a x hx hP,
    thickeningLayerFrame_mk]

open Specs.SchemeFoundations.FormalFunctions (globalBaseMap)
private theorem appLE_top_eq_appTop {X Y : Scheme.{u}} (f : X ⟶ Y) :
    f.appLE ⊤ ⊤ le_top = f.appTop := f.appLE_eq_app

theorem degreeZero : degreeZeroType.{u} := by
  intro k _ W J p n a
  let j := firstInclusion J n
  let i := thickeningι J (n + 1)
  have hj : j ≫ i = thickeningι J 1 :=
    thickeningTransition_comp_ι J (Nat.succ_le_succ (Nat.zero_le n))
  have he : globalBaseMap (i ≫ p) ≫ j.appTop =
      globalBaseMap (thickeningι J 1 ≫ p) := by
    change ((Scheme.ΓSpecIso _).inv ≫ (i ≫ p).appLE ⊤ ⊤ le_top) ≫ j.appTop =
      (Scheme.ΓSpecIso _).inv ≫ (thickeningι J 1 ≫ p).appLE ⊤ ⊤ le_top
    rw [appLE_top_eq_appTop, appLE_top_eq_appTop, Category.assoc,
      ← Scheme.Hom.comp_appTop, ← Category.assoc, hj]
  exact congrArg (fun g : CommRingCat.of k ⟶ Γ(thickening J 1, ⊤) ↦ g a) he

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
private theorem thickeningLayer_annihilated {W : Scheme.{u}} (J : W.IdealSheafData)
    (n : ℕ) :
    Specs.SchemeFoundations.CoherentModules.IsAnnihilated
      (firstInclusion J n).ker (thickeningLayer J n) := by
  let X := thickening J (n + 1)
  let i := thickeningι J (n + 1)
  let j := firstInclusion J n
  let K : X.Modules := thickeningLayer J n
  intro U a ha s
  haveI : IsClosedImmersion i := inferInstanceAs (IsClosedImmersion (J ^ (n + 1)).subschemeι)
  haveI : IsClosedImmersion j := thickeningTransition_isClosedImmersion J _
  have hb : j.app U a = 0 := by
    have eq := (SchemeFoundations.ClosedSubschemes.structure_sheaf_quotient j).1 U
    rwa [← eq] at ha
  apply (Scheme.Modules.isSheaf K).section_ext
  intro x hx
  have basis := W.isBasis_affineOpens.of_isInducing i.isClosedEmbedding.isInducing
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ := Opens.isBasis_iff_nbhd.mp basis hx
  let V₀ : W.affineOpens := ⟨V, hV⟩
  let O := i ⁻¹ᵁ V
  let b : O ⟶ U := homOfLE hVU
  refine ⟨O, hVU, hxV, ?_⟩
  change K.presheaf.map b.op (a • s) = K.presheaf.map b.op 0
  rw [Scheme.Modules.map_smul, map_zero (K.presheaf.map b.op).hom]
  refine thickeningLayer_killed_on_chart J V₀ n _ ?_ _
  have h := j.naturality b.op
  change X.presheaf.map b.op ≫ j.app O =
    j.app U ≫ (thickening J 1).presheaf.map ((Opens.map j.base).map b).op at h
  change j.app O ((X.presheaf.map b.op) a) = 0
  rw [← CommRingCat.comp_apply, h, CommRingCat.comp_apply, hb, map_zero]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- The actual adjacent kernel descends along the inclusion of the first thickening. -/
theorem thickeningLayer_descends {W : Scheme.{u}} [IsLocallyNoetherian W]
    (J : W.IdealSheafData) (n : ℕ) :
    ∃ M : (thickening J 1).Modules, CoherentModules.IsCoherent M ∧
      Nonempty (LayerComparison J n M) := by
  let X := thickening J (n + 1)
  let T := thickening J n
  let i := thickeningι J (n + 1)
  let t := thickeningTransition J (Nat.le_succ n)
  let j := firstInclusion J n
  haveI : IsClosedImmersion i := inferInstanceAs (IsClosedImmersion (J ^ (n + 1)).subschemeι)
  haveI : IsClosedImmersion j := thickeningTransition_isClosedImmersion J _
  haveI : IsClosedImmersion t := thickeningTransition_isClosedImmersion J _
  haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian i
  haveI : IsLocallyNoetherian T := LocallyOfFiniteType.isLocallyNoetherian t
  have hO := CoherentModules.coherent_structure_sheaf X
  have hP := CoherentModules.closed_pushforward_coherent t _ (CoherentModules.coherent_structure_sheaf T)
  have hK := (CoherentModules.coherent_kernel_cokernel (thickeningLayerMap J n) hO hP).1
  exact ((CoherentModules.closed_pushforward_image j).2 _).mpr
    ⟨hK, thickeningLayer_annihilated J n⟩

set_option backward.isDefEq.respectTransparency false in
private theorem pushChartSection_bijective {W : Scheme.{u}} (J : W.IdealSheafData)
    (n : ℕ) (M : (thickening J 1).Modules) (U : W.Opens) :
    Function.Bijective (pushChartSection J n M U) := by
  let V := (thickeningι J (n + 1)) ⁻¹ᵁ U
  let j := firstInclusion J n
  let eq := thickeningTransition_preimage J (Nat.succ_le_succ (Nat.zero_le n)) U
  let δ : Γ(M, (thickeningι J 1) ⁻¹ᵁ U) ⟶ Γ(M, j ⁻¹ᵁ V) :=
    M.presheaf.map (eqToHom eq).op
  let he := congrArg (fun A : AddCommGrpCat.{u} ↦ (A : Type u))
    (Scheme.Modules.pushforward_obj_obj j M V).symm
  have hδ : IsIso δ := by
    dsimp [δ]
    infer_instance
  exact (Equiv.cast he).bijective.comp (ConcreteCategory.bijective_of_isIso δ)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 500000 in
private theorem layerChartValue_injective {W : Scheme.{u}} (J : W.IdealSheafData)
    {n : ℕ} {M : (thickening J 1).Modules} (e : LayerComparison J n M) (U : W.Opens) :
    Function.Injective (layerChartValue J e U) := by
  let V := (thickeningι J (n + 1)) ⁻¹ᵁ U
  intro x y h
  apply (pushChartSection_bijective J n M U).injective
  apply (ConcreteCategory.bijective_of_isIso (e.hom.app V)).injective
  apply layerInclusion_injective J n V
  exact h


set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
theorem layerChartCoordinates {W : Scheme.{u}} (J : W.IdealSheafData)
    {n : ℕ} {M : (thickening J 1).Modules} (e : LayerComparison J n M)
    (U : W.affineOpens) (r : Γ(W, U.val)) (hr : r ∈ nonZeroDivisors _)
    (hJ : J.ideal U = Ideal.span {r}) :
    ∃ Q : Γ(thickening J 1, (thickeningι J 1) ⁻¹ᵁ U.val) ≃
        Γ(M, (thickeningι J 1) ⁻¹ᵁ U.val),
      ∀ a : Γ(W, U.val), layerChartValue J e U.val (Q ((thickeningι J 1).app U.val a)) =
        (thickeningι J (n + 1)).app U.val (a * r ^ n) := by
  let j := firstInclusion J n
  let i := thickeningι J (n + 1)
  let V := i ⁻¹ᵁ U.val
  let E := (Equiv.ofBijective _ (pushChartSection_bijective J n M U.val)).trans
    (Equiv.ofBijective _ (ConcreteCategory.bijective_of_isIso (e.hom.app V)))
  have hpow : (J.ideal U) ^ 1 = Ideal.span {r} := by rw [pow_one, hJ]
  let Q := (Ideal.quotEquivOfEq hpow.symm).trans (thickeningAffineRingEquiv J U 1)
  let F := thickeningLayerFrame J U n r hr hJ
  refine ⟨Q.symm.toEquiv.trans (F.trans E.symm), fun a ↦ ?_⟩
  have hQ : Q (Ideal.Quotient.mk _ a) = (thickeningι J 1).app U.val a := rfl
  have hQ' : Q.symm ((thickeningι J 1).app U.val a) = Ideal.Quotient.mk _ a :=
    Q.symm_apply_eq.mpr hQ
  change Scheme.Modules.Hom.app (layerInclusion J n) V
    (E (E.symm (F (Q.symm ((thickeningι J 1).app U.val a))))) = _
  rw [E.apply_symm_apply, hQ']
  exact thickeningLayerFrame_mk J U n r hr hJ a

private def pushforwardSection {A B : Scheme.{u}} (f : A ⟶ B) (M : A.Modules)
    (U : B.Opens) (s : Γ(M, f ⁻¹ᵁ U)) : Γ((Scheme.Modules.pushforward f).obj M, U) :=
  cast (congrArg (fun C : AddCommGrpCat.{u} ↦ (C : Type u))
    (Scheme.Modules.pushforward_obj_obj f M U).symm) s

set_option backward.isDefEq.respectTransparency false in
private theorem pushforwardSection_smul {A B : Scheme.{u}} (f : A ⟶ B) (M : A.Modules)
    (U : B.Opens) (r : Γ(B, U)) (s : Γ(M, f ⁻¹ᵁ U)) :
    pushforwardSection f M U (f.app U r • s) = r • pushforwardSection f M U s := by
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem pushforwardSection_restrict {A B : Scheme.{u}} (f : A ⟶ B) (M : A.Modules)
    {U V : B.Opens} (b : V ⟶ U) (s : Γ(M, f ⁻¹ᵁ U)) :
    ((Scheme.Modules.pushforward f).obj M).presheaf.map b.op (pushforwardSection f M U s) =
      pushforwardSection f M V (M.presheaf.map ((Opens.map f.base).map b).op s) := by
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem pushChartSection_eq {W : Scheme.{u}} (J : W.IdealSheafData) (n : ℕ)
    (M : (thickening J 1).Modules) (U : W.Opens) (s : Γ(M, (thickeningι J 1) ⁻¹ᵁ U)) :
    pushChartSection J n M U s =
      pushforwardSection (firstInclusion J n) M ((thickeningι J (n + 1)) ⁻¹ᵁ U)
        (M.presheaf.map (eqToHom (thickeningTransition_preimage J
          (Nat.succ_le_succ (Nat.zero_le n)) U)).op s) := rfl

set_option backward.isDefEq.respectTransparency false in
private theorem pushChartSection_restrict {W : Scheme.{u}} (J : W.IdealSheafData)
    (n : ℕ) (M : (thickening J 1).Modules) {U V : W.Opens} (h : V ≤ U)
    (s : Γ(M, (thickeningι J 1) ⁻¹ᵁ U)) :
    (firstPush J n M).presheaf.map (homOfLE ((thickeningι J (n + 1)).preimage_mono h)).op
        (pushChartSection J n M U s) =
      pushChartSection J n M V
        (M.presheaf.map (homOfLE ((thickeningι J 1).preimage_mono h)).op s) := by
  rw [pushChartSection_eq, pushChartSection_eq, pushforwardSection_restrict,
    ← M.presheaf.map_comp_apply, ← M.presheaf.map_comp_apply]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem pushChartSection_smul {W : Scheme.{u}} (J : W.IdealSheafData)
    (n : ℕ) (M : (thickening J 1).Modules) (U : W.Opens) (a : Γ(W, U))
    (s : Γ(M, (thickeningι J 1) ⁻¹ᵁ U)) :
    pushChartSection J n M U ((thickeningι J 1).app U a • s) =
      (thickeningι J (n + 1)).app U a • pushChartSection J n M U s := by
  let i := thickeningι J (n + 1)
  let i₁ := thickeningι J 1
  let j := firstInclusion J n
  let eq := thickeningTransition_preimage J (Nat.succ_le_succ (Nat.zero_le n)) U
  let d := eqToHom eq
  have h := Scheme.Hom.congr_app (thickeningTransition_comp_ι J
    (Nat.succ_le_succ (Nat.zero_le n))) U
  have h' : i.app U ≫ j.app (i ⁻¹ᵁ U) = i₁.app U ≫ (thickening J 1).presheaf.map d.op := h
  rw [pushChartSection_eq, pushChartSection_eq, Scheme.Modules.map_smul,
    ← pushforwardSection_smul]
  apply congrArg (fun c : Γ(thickening J 1, j ⁻¹ᵁ (i ⁻¹ᵁ U)) ↦
    pushforwardSection j M (i ⁻¹ᵁ U) (c • M.presheaf.map d.op s))
  exact (congrArg (fun φ : Γ(W, U) ⟶ _ ↦ φ a) h').symm

set_option backward.isDefEq.respectTransparency false in
private theorem moduleToStructure_naturality {X : Scheme.{u}} {P : X.Modules}
    (φ : P ⟶ (SheafOfModules.unit X.ringCatSheaf : X.Modules)) {U V : X.Opens}
    (b : V ⟶ U) (s : Γ(P, U)) :
    X.presheaf.map b.op (φ.app U s) = φ.app V (P.presheaf.map b.op s) :=
  (PresheafOfModules.naturality_apply φ.val b.op s).symm

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 500000 in
private theorem layerChartValue_restrict {W : Scheme.{u}} (J : W.IdealSheafData)
    {n : ℕ} {M : (thickening J 1).Modules} (e : LayerComparison J n M)
    {U V : W.Opens} (h : V ≤ U) (s : Γ(M, (thickeningι J 1) ⁻¹ᵁ U)) :
    (thickening J (n + 1)).presheaf.map
      (homOfLE ((thickeningι J (n + 1)).preimage_mono h)).op (layerChartValue J e U s) =
      layerChartValue J e V
        (M.presheaf.map (homOfLE ((thickeningι J 1).preimage_mono h)).op s) := by
  let f := e.hom ≫ layerInclusion J n
  let b := homOfLE ((thickeningι J (n + 1)).preimage_mono h)
  have h₁ := moduleToStructure_naturality f b (pushChartSection J n M U s)
  have h₂ := congrArg (fun z : Γ(firstPush J n M, (thickeningι J (n + 1)) ⁻¹ᵁ V) ↦
      f.app ((thickeningι J (n + 1)) ⁻¹ᵁ V) z) (pushChartSection_restrict J n M h s)
  exact h₁.trans h₂

set_option backward.isDefEq.respectTransparency false in
private theorem layerChartValue_smul {W : Scheme.{u}} (J : W.IdealSheafData)
    {n : ℕ} {M : (thickening J 1).Modules} (e : LayerComparison J n M)
    (U : W.Opens) (a : Γ(W, U)) (s : Γ(M, (thickeningι J 1) ⁻¹ᵁ U)) :
    layerChartValue J e U ((thickeningι J 1).app U a • s) =
      (thickeningι J (n + 1)).app U a * layerChartValue J e U s := by
  rw [layerChartValue, pushChartSection_smul, Scheme.Modules.Hom.app_smul]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem restrict_regular {W : Scheme.{u}} {U V : W.affineOpens} (h : V ≤ U)
    (r : Γ(W, U.val)) (hr : r ∈ nonZeroDivisors _) :
    (W.presheaf.map (homOfLE (show V.val ≤ U.val from h)).op) r ∈ nonZeroDivisors _ := by
  let f := (W.presheaf.map (homOfLE (show V.val ≤ U.val from h)).op).hom
  have hf : f.Flat := by
    have e := (𝟙 W : W ⟶ W).flat_appLE U.property V.property h
    change ((𝟙 W : W ⟶ W).appLE U.val V.val h).hom.Flat at e
    simpa only [Scheme.Hom.appLE, Scheme.Hom.id_app, Category.id_comp] using e
  letI : Algebra Γ(W, U.val) Γ(W, V.val) := f.toAlgebra
  letI : Module.Flat Γ(W, U.val) Γ(W, V.val) := hf
  apply mem_nonZeroDivisors_iff_left.mpr
  intro y hy
  exact (isSMulRegular_iff_right_eq_zero_of_smul.mp
    (Module.Flat.isSMulRegular_of_nonZeroDivisors (M := Γ(W, V.val)) hr)) y hy

open SchemeFoundations.LineBundleSpecs

open private sectionMap_app from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles

set_option backward.isDefEq.respectTransparency false in
private theorem sectionMap_isIso_of_basis {X : Scheme.{u}} {M : X.Modules} {U : X.Opens}
    (s : Γ(M, U)) {ι : Type v} (B : ι → U.toScheme.Opens)
    (hB : Opens.IsBasis (Set.range B))
    (h : ∀ i, Function.Bijective (fun r : Γ(X, U.ι ''ᵁ B i) ↦
      r • restrictSection (homOfLE (U.ι_image_le (B i))) s)) :
    IsIso (sectionMap s) := by
  let F : U.toScheme.Modules ⥤ TopCat.Sheaf AddCommGrpCat.{u} U.toScheme :=
    SheafOfModules.toSheaf U.toScheme.ringCatSheaf
  haveI : F.ReflectsIsomorphisms :=
    inferInstanceAs (SheafOfModules.toSheaf.{u} U.toScheme.ringCatSheaf).ReflectsIsomorphisms
  refine (isIso_iff_of_reflects_iso (sectionMap s) F).mp ?_
  refine TopCat.Sheaf.isIso_iff_isIso_basis hB ?_
  intro i
  let V := B i
  have h' := (h i).comp (ConcreteCategory.bijective_of_isIso (U.ι.appIso V).inv)
  have hb : Function.Bijective (fun r : Γ(U.toScheme, V) ↦
      (M.restrictAppIso U.ι V).hom ((sectionMap s).app V r)) := by
    rw [show (fun r : Γ(U.toScheme, V) ↦
        (M.restrictAppIso U.ι V).hom ((sectionMap s).app V r)) =
        (fun r : Γ(X, U.ι ''ᵁ V) ↦
          r • restrictSection (homOfLE (U.ι_image_le V)) s) ∘ (U.ι.appIso V).inv from
          funext (sectionMap_app s V)]
    exact h'
  exact (ConcreteCategory.isIso_iff_bijective ((sectionMap s).app V)).2
    (((ConcreteCategory.bijective_of_isIso (M.restrictAppIso U.ι V).hom).of_comp_iff'
      (fun r : Γ(U.toScheme, V) ↦ (sectionMap s).app V r)).mp hb)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
private theorem layerChartBasis {W : Scheme.{u}} (J : W.IdealSheafData)
    {n : ℕ} {M : (thickening J 1).Modules} (e : LayerComparison J n M)
    (U : W.affineOpens) (r : Γ(W, U.val)) (hr : r ∈ nonZeroDivisors _)
    (hJ : J.ideal U = Ideal.span {r}) :
    ∃ s : Γ(M, (thickeningι J 1) ⁻¹ᵁ U.val),
      layerChartValue J e U.val s = (thickeningι J (n + 1)).app U.val (r ^ n) ∧
      Function.Bijective (fun a : Γ(thickening J 1, (thickeningι J 1) ⁻¹ᵁ U.val) ↦ a • s) := by
  obtain ⟨Q, hQ⟩ := layerChartCoordinates J e U r hr hJ
  let s := Q 1
  have hs : layerChartValue J e U.val s = (thickeningι J (n + 1)).app U.val (r ^ n) := by
    simpa only [map_one, one_mul, s] using hQ 1
  refine ⟨s, hs, ?_⟩
  suffices h : (fun a : Γ(thickening J 1, (thickeningι J 1) ⁻¹ᵁ U.val) ↦ a • s) = Q from
    h ▸ Q.bijective
  funext a
  obtain ⟨b, rfl⟩ := Scheme.IdealSheafData.subschemeι_app_surjective (J ^ 1) U a
  apply layerChartValue_injective J e U.val
  rw [hQ, layerChartValue_smul, hs, map_mul ((thickeningι J (n + 1)).app U.val).hom]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
private theorem preimageSubcharts_basis {W T : Scheme.{u}} (i : T ⟶ W) [IsClosedImmersion i]
    (U : W.Opens) :
    Opens.IsBasis (Set.range (fun V : {V : W.affineOpens // V.val ≤ U} ↦
      (i ⁻¹ᵁ U).ι ⁻¹ᵁ (i ⁻¹ᵁ V.1.val))) := by
  let A := i ⁻¹ᵁ U
  let f := A.ι ≫ i
  have hf : Topology.IsInducing f :=
    i.isClosedEmbedding.isInducing.comp A.ι.isOpenEmbedding.isInducing
  have hb := W.isBasis_affineOpens.of_isInducing hf
  rw [Opens.isBasis_iff_nbhd]
  intro O x hx
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVO⟩ := Opens.isBasis_iff_nbhd.mp hb hx
  have hxU : f x ∈ U := x.2
  obtain ⟨Z, hZ, hxZ, hZU⟩ := Opens.isBasis_iff_nbhd.mp W.isBasis_affineOpens
    (show f x ∈ V ⊓ U from ⟨hxV, hxU⟩)
  let Z' : {V : W.affineOpens // V.val ≤ U} := ⟨⟨Z, hZ⟩, hZU.trans inf_le_right⟩
  refine ⟨A.ι ⁻¹ᵁ (i ⁻¹ᵁ Z), ⟨Z', rfl⟩, hxZ, ?_⟩
  exact fun y hy ↦ hVO ((hZU hy).1)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
private theorem layerChartHasFrame {W : Scheme.{u}} (J : W.IdealSheafData)
    {n : ℕ} {M : (thickening J 1).Modules} (e : LayerComparison J n M)
    (U : W.affineOpens) (r : Γ(W, U.val)) (hr : r ∈ nonZeroDivisors _)
    (hJ : J.ideal U = Ideal.span {r}) :
    ∃ s : Γ(M, (thickeningι J 1) ⁻¹ᵁ U.val),
      IsIso (sectionMap s) ∧
      layerChartValue J e U.val s = (thickeningι J (n + 1)).app U.val (r ^ n) := by
  let j := thickeningι J 1
  let T := thickening J 1
  let A := j ⁻¹ᵁ U.val
  let B (V : {V : W.affineOpens // V.val ≤ U.val}) := A.ι ⁻¹ᵁ (j ⁻¹ᵁ V.1.val)
  haveI : IsClosedImmersion j := inferInstanceAs (IsClosedImmersion (J ^ 1).subschemeι)
  obtain ⟨s, hs, hb⟩ := layerChartBasis J e U r hr hJ
  refine ⟨s, sectionMap_isIso_of_basis s B (preimageSubcharts_basis j U.val) ?_, hs⟩
  intro V
  let hV : V.1 ≤ U := V.2
  let ρ := (W.presheaf.map (homOfLE (show V.1.val ≤ U.val from hV)).op).hom
  let r' := ρ r
  have hr' : r' ∈ nonZeroDivisors _ := restrict_regular hV r hr
  have hJ' : J.ideal V.1 = Ideal.span {r'} := by
    rw [← J.map_ideal hV, hJ, Ideal.map_span, Set.image_singleton]
    rfl
  obtain ⟨s', hs', hb'⟩ := layerChartBasis J e V.1 r' hr' hJ'
  have hcompat : restrictSection (homOfLE (j.preimage_mono hV)) s = s' := by
    apply layerChartValue_injective J e V.1.val
    change layerChartValue J e V.1.val (M.presheaf.map
      (homOfLE (j.preimage_mono hV)).op s) = layerChartValue J e V.1.val s'
    rw [← layerChartValue_restrict J e (show V.1.val ≤ U.val from hV) s, hs, hs']
    have he := thickeningAffineRingEquiv_restrict J hV (n + 1)
      (Ideal.Quotient.mk _ (r ^ n))
    simpa only [thickeningAffineRingEquiv_mk, Ideal.quotientMap_mk, map_pow] using he
  have himg : A.ι ''ᵁ B V = j ⁻¹ᵁ V.1.val := by
    change A.ι ''ᵁ (A.ι ⁻¹ᵁ (j ⁻¹ᵁ V.1.val)) = _
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
      inf_eq_right.mpr (j.preimage_mono hV)]
  have transfer {S S' : T.Opens} (he : S = S') (hS : S ≤ A) (hS' : S' ≤ A) :
      Function.Bijective (fun a : Γ(T, S) ↦ a • restrictSection (homOfLE hS) s) ↔
        Function.Bijective (fun a : Γ(T, S') ↦ a • restrictSection (homOfLE hS') s) := by
    subst S'
    rfl
  exact (transfer himg (A.ι_image_le (B V)) (j.preimage_mono hV)).mpr
    (hcompat.symm ▸ hb')

/-- The actual degree-one comparison identifies the Cartier frames on every chart. -/
theorem frameSystemOfComparison {W : Scheme.{u}} (J : W.IdealSheafData)
    {L : (thickening J 1).Modules} (e : LayerComparison J 1 L) : FrameSystem J L e := by
  intro U r hr hU
  simpa only [pow_one] using layerChartHasFrame J e U r hr hU

theorem conormalLine : conormalLineType.{u} := by
  intro W _ J hJ
  obtain ⟨M, _, ⟨e⟩⟩ := thickeningLayer_descends J 1
  have hF := frameSystemOfComparison J e
  refine ⟨M, e, ?_, hF⟩
  intro x
  obtain ⟨U, hU, r, hr, h⟩ := hJ (thickeningι J 1 x)
  obtain ⟨s, hs, _⟩ := hF U r hr h
  exact ⟨(thickeningι J 1) ⁻¹ᵁ U.val, hU, ⟨(@asIso _ _ _ _ (sectionMap s) hs).symm⟩⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 500000 in
theorem degreeZeroLayer : degreeZeroLayerType.{u} := by
  intro W J
  let A := thickening J 1
  let B := thickening J 0
  let j := firstInclusion J 0
  let t := thickeningTransition J (Nat.le_succ 0)
  let P : A.Modules := SheafOfModules.unit A.ringCatSheaf
  let Q : B.Modules := SheafOfModules.unit B.ringCatSheaf
  have hB (x : B) : False := by
    have h : thickeningι J 0 x ∈ Set.range (thickeningι J 0) := ⟨x, rfl⟩
    change (J ^ 0).subschemeι x ∈ Set.range (J ^ 0).subschemeι at h
    rw [Scheme.IdealSheafData.range_subschemeι] at h
    have he : (J ^ 0).support = ⊥ := by
      rw [pow_zero]
      exact Scheme.IdealSheafData.support_top
    rwa [he] at h
  have hz : IsZero Q := by
    rw [IsZero.iff_id_eq_zero]
    apply Scheme.Modules.hom_ext
    intro U
    ext x
    apply Q.isSheaf.section_ext
    exact fun y _ ↦ (hB y).elim
  have hmap : thickeningLayerMap J 0 = 0 :=
    ((Scheme.Modules.pushforward t).map_isZero hz).eq_of_tgt _ _
  haveI : IsIso (layerInclusion J 0) := kernel.ι_of_zero hmap
  have hj : j = 𝟙 A := Scheme.IdealSheafData.inclusion_id _
  let u : P ⟶ firstPush J 0 P :=
    SheafOfModules.unitToPushforwardObjUnit j.toRingCatSheafHom
  haveI : IsIso u := by
    rw [Scheme.Modules.Hom.isIso_iff_isIso_app]
    intro V
    apply (ConcreteCategory.isIso_iff_bijective (u.app V)).2
    change Function.Bijective (j.app V)
    rw [hj, Scheme.Hom.id_app]
    exact Function.bijective_id
  let E : firstPush J 0 P ≅ P := (asIso u).symm
  refine ⟨E ≪≫ (asIso (layerInclusion J 0)).symm, fun x ↦ ?_⟩
  have he : ((E ≪≫ (asIso (layerInclusion J 0)).symm).hom ≫ layerInclusion J 0) = E.hom := by
    simp
  rw [layerGlobalValue, he]
  change (Scheme.Modules.Hom.app E.hom ⊤) (show Γ(firstPush J 0 P, ⊤) from x) = _
  have hx : u.app ⊤ (show Γ(P, ⊤) from x) =
      (show Γ(firstPush J 0 P, ⊤) from x) := by
    change j.appTop x = x
    rw [hj, Scheme.Hom.id_appTop]
    exact rfl
  have hcomp := congrArg (fun f : P ⟶ P ↦ f.app ⊤ (show Γ(P, ⊤) from x))
    (asIso u).hom_inv_id
  exact (congrArg (fun z : Γ(firstPush J 0 P, ⊤) ↦ E.hom.app ⊤ z) hx).symm.trans hcomp

section LayerCohomology

open SchemeFoundations.DerivedSchemeSections (sections baseScalars cohomologyLongExact)
open Specs.SchemeFoundations.DerivedSchemeSections (baseCohomologyValue transportSystem)
open Specs.AdvancedHomologicalAlgebra.UniversalDeltaFunctors (rightSystem)

attribute [local instance] HasDerivedCategory.standard

/-- Vanishing in degree one of the kernel of an epimorphism gives a
surjection on global sections, with scalars from the given affine base. -/
theorem surjective_globalSections_of_isZero_kernelH1
    {A : CommRingCat.{u}} {W : Scheme.{u}} (p : W ⟶ Spec A)
    {M N : W.Modules} (f : M ⟶ N) [Epi f]
    (h : IsZero ((baseCohomologyValue p ⊤ 1).obj (kernel f))) :
    Function.Surjective (f.app ⊤) := by
  let S := ShortComplex.mk (kernel.ι f) f (kernel.condition f)
  have hS : S.ShortExact :=
    { exact := S.exact_of_f_is_kernel (kernelIsKernel f)
      mono_f := inferInstanceAs (Mono (kernel.ι f))
      epi_g := inferInstanceAs (Epi f) }
  obtain ⟨c, hc⟩ := cohomologyLongExact.2.2 p ⊤
  let T := transportSystem (rightSystem (sections ⊤ ⋙ baseScalars p ⊤))
    (baseCohomologyValue p ⊤) c
  have he := hc.exact₃ hS 0
  have hδ : T.δ hS 0 = 0 := h.eq_of_tgt _ _
  have hEpi : Epi ((baseCohomologyValue p ⊤ 0).map f) :=
    (ShortComplex.exact_iff_epi _ hδ).mp he.exact
  let e := Functor.isoWhiskerRight (sections (⊤ : W.Opens)).rightDerivedZeroIsoSelf
    (baseScalars p ⊤)
  let G := sections (⊤ : W.Opens) ⋙ baseScalars p ⊤
  have : Epi (((sections (⊤ : W.Opens)).rightDerived 0 ⋙ baseScalars p ⊤).map f) := hEpi
  have : Epi (G.map f) := epi_of_epi_fac (e.hom.naturality f).symm
  exact (ModuleCat.epi_iff_surjective (G.map f)).mp inferInstance

open private unitMap unitMap_epi from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FormalFunctions

/-- First cohomology of the actual layer controls surjectivity of the
adjacent transition on global functions. -/
theorem surjective_thickeningTransition_of_isZero_layerH1
    {A : CommRingCat.{u}} {W : Scheme.{u}} (p : W ⟶ Spec A)
    (J : W.IdealSheafData) (n : ℕ)
    (h : IsZero ((baseCohomologyValue (thickeningι J (n + 1) ≫ p) ⊤ 1).obj
      (thickeningLayer J n))) :
    Function.Surjective (thickeningTransition J (Nat.le_succ n)).appTop := by
  let t := thickeningTransition J (Nat.le_succ n)
  let : IsClosedImmersion t := thickeningTransition_isClosedImmersion J (Nat.le_succ n)
  let : Epi (unitMap t) := unitMap_epi t
  exact surjective_globalSections_of_isZero_kernelH1 (thickeningι J (n + 1) ≫ p)
    (unitMap t) h

end LayerCohomology

open SchemeFoundations.LineBundleSpecs in
private theorem tensorPower_isLineBundle {X : Scheme.{u}} (L : X.Modules)
    (hL : IsLineBundle L) (n : ℕ) : IsLineBundle (tensorPower L n) := by
  induction n with
  | zero => exact LineBundles.unitIsLineBundle X
  | succ m hm => exact LineBundles.tensorIsLineBundle X _ _ hm hL

section LayerCohomologyOnFirst

attribute [local instance] HasDerivedCategory.standard

open Specs.SchemeFoundations.DerivedSchemeSections (baseCohomologyValue)
open private closedCohomologyIso from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperCohomologyFiniteness

theorem surjectiveOfPowerH1 : surjectiveOfPowerH1Type.{u} := by
  intro k _ W _ J p L hL n e h
  let j := firstInclusion J n
  let i := thickeningι J (n + 1)
  let M := LineBundleSpecs.tensorPower L n
  letI : IsClosedImmersion j := thickeningTransition_isClosedImmersion J _
  letI : IsLocallyNoetherian (thickening J 1) :=
    LocallyOfFiniteType.isLocallyNoetherian (thickeningι J 1)
  have hj : j ≫ i = thickeningι J 1 := thickeningTransition_comp_ι J _
  obtain ⟨q⟩ := closedCohomologyIso j (i ≫ p) M
    (FiniteTwistPresentations.lineBundle_coherent M (tensorPower_isLineBundle L hL n)) 1
  have hz : IsZero ((baseCohomologyValue (j ≫ i ≫ p) ⊤ 1).obj M) := by
    rw [← Category.assoc, hj]
    exact h
  exact surjective_thickeningTransition_of_isZero_layerH1 p J n
    (hz.of_iso (((baseCohomologyValue (i ≫ p) ⊤ 1).mapIso e.symm) ≪≫ q))

end LayerCohomologyOnFirst


open Opposite


set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 500000 in
/-- Multiplication by a lift of a degree-zero class acts through the
restriction to the first thickening. -/
theorem layerGlobalValue_smul {W : Scheme.{u}} (J : W.IdealSheafData)
    {n : ℕ} {M : (thickening J 1).Modules} (e : LayerComparison J n M)
    (a : Γ(thickening J (n + 1), ⊤)) (s : Γ(M, ⊤)) :
    layerGlobalValue J e ((firstInclusion J n).appTop a • s) = a * layerGlobalValue J e s := by
  let f := e.hom ≫ layerInclusion J n
  let j := firstInclusion J n
  change f.app ⊤ (pushforwardSection j M ⊤ (j.appTop a • s)) =
    a * (show Γ(thickening J (n + 1), ⊤) from f.app ⊤ (pushforwardSection j M ⊤ s))
  have hh := pushforwardSection_smul j M (⊤ : (thickening J (n + 1)).Opens) a s
  have h := congrArg (fun z : Γ(firstPush J n M, ⊤) ↦ f.app ⊤ z) hh
  exact h.trans (Scheme.Modules.Hom.app_smul f a (pushforwardSection j M ⊤ s))

theorem layerGlobalValue_base_smul {k : Type u} [Field k] {W : Scheme.{u}}
    (J : W.IdealSheafData) (p : W ⟶ Spec (.of k)) {n : ℕ} {M : (thickening J 1).Modules}
    (e : LayerComparison J n M) (a : k) (s : Γ(M, ⊤)) :
    layerGlobalValue J e (globalBaseMap (thickeningι J 1 ≫ p) a • s) =
      globalBaseMap (thickeningι J (n + 1) ≫ p) a * layerGlobalValue J e s := by
  rw [← degreeZero J p n a]
  exact layerGlobalValue_smul J e _ s

private structure CartierChart {W : Scheme.{u}} (J : W.IdealSheafData) where
  U : W.affineOpens
  equation : Γ(W, U.val)
  regular : equation ∈ nonZeroDivisors _
  generates : J.ideal U = Ideal.span {equation}

private def CartierChart.restrict {W : Scheme.{u}} {J : W.IdealSheafData}
    (C : CartierChart J) {V : W.affineOpens} (h : V ≤ C.U) : CartierChart J where
  U := V
  equation := (W.presheaf.map (homOfLE (show V.val ≤ C.U.val from h)).op) C.equation
  regular := restrict_regular h _ C.regular
  generates := by
    rw [← J.map_ideal h, C.generates, Ideal.map_span, Set.image_singleton]
    rfl

private theorem cartierCharts_basis {W : Scheme.{u}} {J : W.IdealSheafData}
    (hJ : SchemeFoundations.DivisorSpecs.IsEffectiveCartier J) :
    Opens.IsBasis (Set.range (fun C : CartierChart J ↦ C.U.val)) := by
  rw [Opens.isBasis_iff_nbhd]
  intro S x hx
  obtain ⟨U, hU, r, hr, he⟩ := hJ x
  let C : CartierChart J := ⟨U, r, hr, he⟩
  obtain ⟨V, hV, hxV, hVS⟩ := Opens.isBasis_iff_nbhd.mp W.isBasis_affineOpens
    (show x ∈ S ⊓ U.val from ⟨hx, hU⟩)
  let V' : W.affineOpens := ⟨V, hV⟩
  let D := C.restrict (show V' ≤ C.U from hVS.trans inf_le_right)
  exact ⟨V, ⟨D, rfl⟩, hxV, hVS.trans inf_le_left⟩

private theorem preimage_cartierCharts_basis {W Z : Scheme.{u}} {J : W.IdealSheafData}
    (hJ : SchemeFoundations.DivisorSpecs.IsEffectiveCartier J) (i : Z ⟶ W)
    (hi : Topology.IsInducing i) :
    Opens.IsBasis (Set.range (fun C : CartierChart J ↦ i ⁻¹ᵁ C.U.val)) := by
  convert (cartierCharts_basis hJ).of_isInducing hi using 1
  ext V
  change (∃ C : CartierChart J, i ⁻¹ᵁ C.U.val = V) ↔
    ∃ U ∈ Set.range (fun C : CartierChart J ↦ C.U.val), i ⁻¹ᵁ U = V
  exact ⟨fun ⟨C, h⟩ ↦ ⟨_, ⟨C, rfl⟩, h⟩, fun ⟨_, ⟨C, rfl⟩, h⟩ ↦ ⟨C, h⟩⟩

section BasisExtension

variable {X : Scheme.{u}} {ι : Type v} {M N : X.Modules}

set_option backward.isDefEq.respectTransparency false in
/-- Linear maps on a basis that commute with restriction extend across all opens. -/
private theorem extendBasisModuleHom (B : ι → X.Opens) (hB : Opens.IsBasis (Set.range B))
    (g : ∀ i, Γ(M, B i) →ₗ[Γ(X, B i)] Γ(N, B i))
    (hg : ∀ {i j} (h : B j ≤ B i) (s : Γ(M, B i)),
      N.presheaf.map (homOfLE h).op (g i s) = g j (M.presheaf.map (homOfLE h).op s)) :
    ∃ f : M ⟶ N, ∀ i (s : Γ(M, B i)), f.app (B i) s = g i s := by
  let S := (SheafOfModules.toSheaf X.ringCatSheaf).obj N
  let g₀ : (inducedFunctor B).op ⋙ M.presheaf ⟶ (inducedFunctor B).op ⋙ N.presheaf :=
    { app i := AddCommGrpCat.ofHom (g i.unop).toAddMonoidHom
      naturality i j a := by
        ext s
        exact (hg (leOfHom ((inducedFunctor B).map a.unop)) s).symm }
  let α : M.presheaf ⟶ N.presheaf := TopCat.Sheaf.restrictHomEquivHom M.presheaf S hB g₀
  have happ (i : ι) (s : Γ(M, B i)) : α.app (op (B i)) s = g i s := by
    rw [TopCat.Sheaf.extend_hom_app M.presheaf S hB g₀ i]
    rfl
  have hsmul (U : X.Opens) (r : Γ(X, U)) (s : Γ(M, U)) :
      α.app (op U) (r • s) = r • α.app (op U) s := by
    apply N.isSheaf.section_ext
    intro x hx
    obtain ⟨_, ⟨i, rfl⟩, hxi, hi⟩ := Opens.isBasis_iff_nbhd.mp hB hx
    let a : B i ⟶ U := homOfLE hi
    refine ⟨B i, hi, hxi, ?_⟩
    change N.presheaf.map a.op (α.app (op U) (r • s)) =
      N.presheaf.map a.op (r • α.app (op U) s)
    rw [← α.naturality_apply a.op, Scheme.Modules.map_smul, Scheme.Modules.map_smul,
      ← α.naturality_apply a.op, happ, happ, (g i).map_smul]
  let f : M ⟶ N :=
    ⟨{ app U := ModuleCat.ofHom
          { toFun := α.app U
            map_add' := fun a b ↦ map_add (α.app U).hom a b
            map_smul' := hsmul U.unop }
       naturality {i j} a := by
         ext s
         exact α.naturality_apply a s }⟩
  refine ⟨f, fun i s ↦ ?_⟩
  exact happ i s

end BasisExtension

open private tensor_frame tensorSection_smul isIso_sectionMap_iff from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles

set_option backward.isDefEq.respectTransparency false in
private def frameLinearEquiv {X : Scheme.{u}} {M : X.Modules} {U : X.Opens}
    (s : Γ(M, U)) (hs : IsIso (sectionMap s)) : Γ(X, U) ≃ₗ[Γ(X, U)] Γ(M, U) :=
  LinearEquiv.ofBijective ((LinearMap.id : Γ(X, U) →ₗ[Γ(X, U)] Γ(X, U)).smulRight s)
    (by
      change Function.Bijective (fun r : Γ(X, U) ↦ r • s)
      simpa only [LineBundles.restrictSection_self] using (isIso_sectionMap_iff s).mp hs U le_rfl)


private theorem frameLinearEquiv_apply {X : Scheme.{u}} {M : X.Modules} {U : X.Opens}
    (s : Γ(M, U)) (hs : IsIso (sectionMap s)) (a : Γ(X, U)) :
    frameLinearEquiv s hs a = a • s := rfl

private theorem tensorRepeat_frame {X : Scheme.{u}} {L : X.Modules} {U : X.Opens}
    (s : Γ(L, U)) (hs : IsIso (sectionMap s)) (n : ℕ) :
    IsIso (sectionMap (tensorRepeat s n)) := by
  induction n with
  | zero =>
    apply (isIso_sectionMap_iff (M := unit X) (U := U) (1 : Γ(X, U))).mpr
    intro V h
    change Function.Bijective (fun r : Γ(X, V) ↦
      r * X.presheaf.map (homOfLE h).op 1)
    simp only [map_one, mul_one]
    exact Function.bijective_id
  | succ n ih => exact tensor_frame ih hs

private theorem tensorRepeat_smul {X : Scheme.{u}} {L : X.Modules} {U : X.Opens}
    (s : Γ(L, U)) (a : Γ(X, U)) (n : ℕ) :
    tensorRepeat (a • s) n = a ^ n • tensorRepeat s n := by
  induction n with
  | zero =>
    change (1 : Γ(X, U)) = a ^ 0 • (1 : Γ(X, U))
    rw [pow_zero, one_smul]
  | succ n ih =>
    change tensorSection _ _ U (tensorRepeat (a • s) n) (a • s) =
      a ^ (n + 1) • tensorSection _ _ U (tensorRepeat s n) s
    rw [ih, pow_succ]
    exact tensorSection_smul U (a ^ n) a (tensorRepeat s n) s

private theorem restrict_tensorRepeat {X : Scheme.{u}} {L : X.Modules} {U V : X.Opens}
    (s : Γ(L, U)) (h : V ⟶ U) (n : ℕ) :
    restrictSection h (tensorRepeat s n) = tensorRepeat (restrictSection h s) n := by
  induction n with
  | zero =>
    exact (X.presheaf.map h.op).hom.map_one
  | succ n ih =>
    exact (LineBundles.restrictSection_tensorSection h (tensorRepeat s n) s).trans
      (congrArg (fun q : Γ(tensorPower L n, V) ↦
        tensorSection _ _ V q (restrictSection h s)) ih)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 500000 in
/-- Compatible chart isomorphisms glue on the closed subscheme. Comparability of
the preimages alone suffices, by refinement into the ambient intersection. -/
private theorem glueCartierChartIso {W T : Scheme.{u}} (i : T ⟶ W) [IsClosedImmersion i]
    {J : W.IdealSheafData} (hJ : SchemeFoundations.DivisorSpecs.IsEffectiveCartier J)
    {M N : T.Modules}
    (c : ∀ C : CartierChart J, Γ(M, i ⁻¹ᵁ C.U.val) ≃ₗ[Γ(T, i ⁻¹ᵁ C.U.val)] Γ(N, i ⁻¹ᵁ C.U.val))
    (hnested : ∀ (C D : CartierChart J) (h : D.U ≤ C.U) (z : Γ(M, i ⁻¹ᵁ C.U.val)),
      restrictSection (homOfLE (i.preimage_mono h)) (c C z) =
        c D (restrictSection (homOfLE (i.preimage_mono h)) z)) :
    ∃ e : M ≅ N, ∀ (C : CartierChart J) (z : Γ(M, i ⁻¹ᵁ C.U.val)),
      e.hom.app (i ⁻¹ᵁ C.U.val) z = c C z := by
  let A : CartierChart J → T.Opens := fun C ↦ i ⁻¹ᵁ C.U.val
  have hA : Opens.IsBasis (Set.range A) :=
    preimage_cartierCharts_basis hJ i i.isClosedEmbedding.isInducing
  have hnat {C D : CartierChart J} (h : A D ≤ A C) (z : Γ(M, A C)) :
      N.presheaf.map (homOfLE h).op (c C z) =
        c D (M.presheaf.map (homOfLE h).op z) := by
    apply (Scheme.Modules.isSheaf N).section_ext
    intro x hx
    have hx' : i x ∈ C.U.val ⊓ D.U.val := ⟨h hx, hx⟩
    obtain ⟨V, hV, hxV, hle⟩ := Opens.isBasis_iff_nbhd.mp W.isBasis_affineOpens hx'
    let V' : W.affineOpens := ⟨V, hV⟩
    let E := D.restrict (V := V') (hle.trans inf_le_right)
    have hED : E.U ≤ D.U := hle.trans inf_le_right
    have hEC : E.U ≤ C.U := hle.trans inf_le_left
    let p : A E ⟶ A D := homOfLE (i.preimage_mono hED)
    let q : A E ⟶ A C := homOfLE (i.preimage_mono hEC)
    let w : A D ⟶ A C := homOfLE h
    refine ⟨A E, i.preimage_mono hED, hxV, ?_⟩
    have hpq : (p ≫ w) = q := Subsingleton.elim _ _
    have hD := hnested D E hED (M.presheaf.map w.op z)
    have hC := hnested C E hEC z
    change N.presheaf.map p.op (N.presheaf.map w.op (c C z)) =
      N.presheaf.map p.op (c D (M.presheaf.map w.op z))
    rw [← N.presheaf.map_comp_apply, ← op_comp, hpq]
    change N.presheaf.map q.op (c C z) = restrictSection p (c D (M.presheaf.map w.op z))
    rw [hD]
    change _ = c E (M.presheaf.map p.op (M.presheaf.map w.op z))
    rw [← M.presheaf.map_comp_apply, ← op_comp, hpq]
    exact hC
  obtain ⟨f, hf⟩ := extendBasisModuleHom A hA (fun C ↦ (c C).toLinearMap) hnat
  let F : T.Modules ⥤ TopCat.Sheaf AddCommGrpCat.{u} T := SheafOfModules.toSheaf T.ringCatSheaf
  haveI : F.ReflectsIsomorphisms :=
    inferInstanceAs (SheafOfModules.toSheaf.{u} T.ringCatSheaf).ReflectsIsomorphisms
  haveI : IsIso f := by
    refine (isIso_iff_of_reflects_iso f F).mp (TopCat.Sheaf.isIso_iff_isIso_basis hA ?_)
    intro C
    apply (ConcreteCategory.isIso_iff_bijective (f.app (A C))).mpr
    exact (funext (hf C)).symm ▸ (c C).bijective
  exact ⟨asIso f, hf⟩

/-- Gluing two local frame systems with the same transition coefficients. -/
private theorem glueCompatibleFrames {W T : Scheme.{u}} (i : T ⟶ W) [IsClosedImmersion i]
    {J : W.IdealSheafData} (hJ : SchemeFoundations.DivisorSpecs.IsEffectiveCartier J)
    {M N : T.Modules} (s : ∀ C : CartierChart J, Γ(M, i ⁻¹ᵁ C.U.val))
    (t : ∀ C : CartierChart J, Γ(N, i ⁻¹ᵁ C.U.val))
    (hs : ∀ C, IsIso (sectionMap (s C))) (ht : ∀ C, IsIso (sectionMap (t C)))
    (hchange : ∀ (C D : CartierChart J) (h : D.U ≤ C.U),
      ∃ b : Γ(T, i ⁻¹ᵁ D.U.val),
        restrictSection (homOfLE (i.preimage_mono h)) (s C) = b • s D ∧
        restrictSection (homOfLE (i.preimage_mono h)) (t C) = b • t D) :
    ∃ e : M ≅ N, ∀ (C : CartierChart J) (b : Γ(T, i ⁻¹ᵁ C.U.val)),
      e.hom.app (i ⁻¹ᵁ C.U.val) (b • s C) = b • t C := by
  let A : CartierChart J → T.Opens := fun C ↦ i ⁻¹ᵁ C.U.val
  let c (C : CartierChart J) : Γ(M, A C) ≃ₗ[Γ(T, A C)] Γ(N, A C) :=
    (frameLinearEquiv (s C) (hs C)).symm.trans (frameLinearEquiv (t C) (ht C))
  have hc (C : CartierChart J) (b : Γ(T, A C)) :
      c C (b • s C) = b • t C := by
    change frameLinearEquiv (t C) (ht C)
      ((frameLinearEquiv (s C) (hs C)).symm (frameLinearEquiv (s C) (hs C) b)) = _
    rw [LinearEquiv.symm_apply_apply, frameLinearEquiv_apply]
  have hnested (C D : CartierChart J) (h : D.U ≤ C.U) (z : Γ(M, A C)) :
      restrictSection (homOfLE (i.preimage_mono h)) (c C z) =
        c D (restrictSection (homOfLE (i.preimage_mono h)) z) := by
    let u : A D ⟶ A C := homOfLE (i.preimage_mono h)
    obtain ⟨d, hd₁, hd₂⟩ := hchange C D h
    obtain ⟨b, rfl⟩ := (frameLinearEquiv (s C) (hs C)).surjective z
    change restrictSection u (c C (b • s C)) = c D (restrictSection u (b • s C))
    rw [hc]
    have smulRes {Q : T.Modules} (z : Γ(Q, A C)) :
        restrictSection u (b • z) = T.presheaf.map u.op b • restrictSection u z :=
      Scheme.Modules.map_smul Q u b z
    rw [smulRes, smulRes, hd₁, hd₂, smul_smul, smul_smul, hc]
  obtain ⟨e, he⟩ := glueCartierChartIso i hJ c hnested
  exact ⟨e, fun C b ↦ (he C _).trans (hc C b)⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 650000 in
private theorem restrictNormalizedFrame {W : Scheme.{u}} (J : W.IdealSheafData)
    {M : (thickening J 1).Modules} {n : ℕ} (e : LayerComparison J n M)
    {U V : W.affineOpens} (h : V ≤ U) (r : Γ(W, U.val)) (r' c : Γ(W, V.val))
    (hc : (W.presheaf.map (homOfLE (show V.val ≤ U.val from h)).op) r = c * r')
    (s : Γ(M, (thickeningι J 1) ⁻¹ᵁ U.val))
    (s' : Γ(M, (thickeningι J 1) ⁻¹ᵁ V.val))
    (hs : layerChartValue J e U.val s = (thickeningι J (n + 1)).app U.val (r ^ n))
    (hs' : layerChartValue J e V.val s' = (thickeningι J (n + 1)).app V.val (r' ^ n)) :
    restrictSection (homOfLE ((thickeningι J 1).preimage_mono h)) s =
      ((thickeningι J 1).app V.val c) ^ n • s' := by
  let φ := thickeningι J (n + 1)
  let ρ := (W.presheaf.map (homOfLE (show V.val ≤ U.val from h)).op).hom
  apply layerChartValue_injective J e V.val
  change layerChartValue J e V.val
    (M.presheaf.map (homOfLE ((thickeningι J 1).preimage_mono h)).op s) = _
  have hQ := thickeningAffineRingEquiv_restrict J h (n + 1) (Ideal.Quotient.mk _ (r ^ n))
  simp only [thickeningAffineRingEquiv_mk, Ideal.quotientMap_mk] at hQ
  rw [← layerChartValue_restrict J e (show V.val ≤ U.val from h) s, hs, hQ,
    show ((thickeningι J 1).app V.val c) ^ n = (thickeningι J 1).app V.val (c ^ n) from
      (((thickeningι J 1).app V.val).hom.map_pow c n).symm,
    layerChartValue_smul, hs', ← map_mul (φ.app V.val).hom]
  congr 1
  rw [map_pow ρ, hc, mul_pow]

private theorem CartierChart.changeEquation {W : Scheme.{u}} {J : W.IdealSheafData}
    (C D : CartierChart J) (h : D.U ≤ C.U) :
    ∃ c : Γ(W, D.U.val),
      (W.presheaf.map (homOfLE (show D.U.val ≤ C.U.val from h)).op) C.equation =
        c * D.equation := by
  have hs : C.equation ∈ J.ideal C.U :=
    C.generates.symm ▸ Ideal.subset_span (Set.mem_singleton _)
  have ht := J.ideal_le_comap_ideal h hs
  rw [Ideal.mem_comap, D.generates, Ideal.mem_span_singleton'] at ht
  obtain ⟨c, hc⟩ := ht
  exact ⟨c, hc.symm⟩

private def equivOfEqualKernels {R A B : Type u} [Ring R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] (f : R →ₗ[R] A)
    (g : R →ₗ[R] B) (hf : Function.Surjective f) (hg : Function.Surjective g)
    (hk : f.ker = g.ker) : A ≃ₗ[R] B :=
  (f.quotKerEquivOfSurjective hf).symm.trans
    ((Submodule.quotEquivOfEq f.ker g.ker hk).trans (g.quotKerEquivOfSurjective hg))

private theorem equivOfEqualKernels_apply {R A B : Type u} [Ring R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] (f : R →ₗ[R] A)
    (g : R →ₗ[R] B) (hf : Function.Surjective f) (hg : Function.Surjective g)
    (hk : f.ker = g.ker) (r : R) : equivOfEqualKernels f g hf hg hk (f r) = g r := by
  rw [equivOfEqualKernels, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]

set_option backward.isDefEq.respectTransparency false in
private def residueChartEquiv {W : Scheme.{u}} (J : W.IdealSheafData) (U : W.affineOpens)
    (r : Γ(W, U.val)) (hU : J.ideal U = Ideal.span {r}) :
    (Γ(W, U.val) ⧸ Ideal.span {r}) ≃+* Γ(thickening J 1, (thickeningι J 1) ⁻¹ᵁ U.val) :=
  (Ideal.quotEquivOfEq (show Ideal.span {r} = (J.ideal U) ^ 1 by rw [pow_one, hU])).trans
    (thickeningAffineRingEquiv J U 1)

private theorem residueChartEquiv_apply_mk {W : Scheme.{u}} (J : W.IdealSheafData) (U : W.affineOpens)
    (r : Γ(W, U.val)) (hU : J.ideal U = Ideal.span {r}) (a : Γ(W, U.val)) :
    residueChartEquiv J U r hU (Ideal.Quotient.mk _ a) = (thickeningι J 1).app U.val a := rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 450000 in
private theorem chartPowerIso {W : Scheme.{u}} (J : W.IdealSheafData) (U : W.affineOpens)
    (n : ℕ) (r : Γ(W, U.val)) (hr : r ∈ nonZeroDivisors _)
    (hU : J.ideal U = Ideal.span {r}) {M : (thickening J 1).Modules}
    (s : Γ(M, (thickeningι J 1) ⁻¹ᵁ U.val)) (hs : IsIso (sectionMap s)) :
    let A := (thickeningι J (n + 1)) ⁻¹ᵁ U.val
    ∃ e : Γ(firstPush J n M, A) ≃ₗ[Γ(thickening J (n + 1), A)] Γ(thickeningLayer J n, A),
      ∀ a : Γ(W, U.val), e (pushChartSection J n M U.val ((thickeningι J 1).app U.val a • s)) =
        thickeningLayerFrame J U n r hr hU (Ideal.Quotient.mk _ a) := by
  let T := thickening J (n + 1)
  let A := (thickeningι J (n + 1)) ⁻¹ᵁ U.val
  let q : Γ(W, U.val) →+* Γ(T, A) := ((thickeningι J (n + 1)).app U.val).hom
  let q₁ : Γ(W, U.val) →+* Γ(thickening J 1, (thickeningι J 1) ⁻¹ᵁ U.val) :=
    ((thickeningι J 1).app U.val).hom
  let F := thickeningLayerFrame J U n r hr hU
  let s' := pushChartSection J n M U.val s
  let t := F (Ideal.Quotient.mk _ (1 : Γ(W, U.val)))
  let f : Γ(T, A) →ₗ[Γ(T, A)] Γ(firstPush J n M, A) :=
    (LinearMap.id : Γ(T, A) →ₗ[Γ(T, A)] Γ(T, A)).smulRight s'
  let g : Γ(T, A) →ₗ[Γ(T, A)] Γ(thickeningLayer J n, A) :=
    (LinearMap.id : Γ(T, A) →ₗ[Γ(T, A)] Γ(T, A)).smulRight t
  have hf (a : Γ(W, U.val)) : f (q a) = pushChartSection J n M U.val (q₁ a • s) :=
    (pushChartSection_smul J n M U.val a s).symm
  have hg (a : Γ(W, U.val)) : g (q a) = F (Ideal.Quotient.mk _ a) := by
    apply layerInclusion_injective J n A
    change Scheme.Modules.Hom.app (layerInclusion J n) A (q a • t) =
      Scheme.Modules.Hom.app (layerInclusion J n) A (F (Ideal.Quotient.mk _ a))
    rw [Scheme.Modules.Hom.app_smul]
    have h₁ : Scheme.Modules.Hom.app (layerInclusion J n) A t = q (r ^ n) := by
      exact (thickeningLayerFrame_mk J U n r hr hU 1).trans (congrArg q (one_mul _))
    have ha := thickeningLayerFrame_mk J U n r hr hU a
    rw [h₁, ha]
    exact (q.map_mul _ _).symm
  have hfs : Function.Surjective f := by
    intro x
    obtain ⟨y, hy⟩ := (pushChartSection_bijective J n M U.val).surjective x
    obtain ⟨c, hc⟩ := (frameLinearEquiv s hs).surjective y
    obtain ⟨a, ha⟩ := Scheme.IdealSheafData.subschemeι_app_surjective (J ^ 1) U c
    refine ⟨q a, (hf a).trans ?_⟩
    change q₁ a = c at ha
    rw [ha, ← frameLinearEquiv_apply s hs, hc, hy]
  have hgs : Function.Surjective g := by
    intro x
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (F.symm x)
    exact ⟨q a, (hg a).trans ((congrArg F ha).trans (F.apply_symm_apply x))⟩
  have hk : f.ker = g.ker := by
    ext z
    obtain ⟨a, rfl⟩ := Scheme.IdealSheafData.subschemeι_app_surjective (J ^ (n + 1)) U z
    change f (q a) = 0 ↔ g (q a) = 0
    have h0f : f (q 0) = 0 := by rw [map_zero, map_zero]
    have h0g : g (q 0) = 0 := by rw [map_zero, map_zero]
    rw [← h0f, ← h0g, hf, hf, hg, hg,
      (pushChartSection_bijective J n M U.val).injective.eq_iff, F.injective.eq_iff]
    have h₁ : q₁ a • s = q₁ 0 • s ↔ q₁ a = q₁ 0 :=
      (frameLinearEquiv s hs).injective.eq_iff
    have h₂ : q₁ a = q₁ 0 ↔ Ideal.Quotient.mk (Ideal.span {r}) a = Ideal.Quotient.mk _ 0 :=
      by
        change (thickeningι J 1).app U.val a = (thickeningι J 1).app U.val 0 ↔ _
        rw [← residueChartEquiv_apply_mk J U r hU a, ← residueChartEquiv_apply_mk J U r hU 0]
        exact (residueChartEquiv J U r hU).injective.eq_iff
    exact h₁.trans h₂
  let e := equivOfEqualKernels f g hfs hgs hk
  refine ⟨e, fun a ↦ ?_⟩
  change e (pushChartSection J n M U.val (q₁ a • s)) = _
  rw [← hf, equivOfEqualKernels_apply, hg]

private def chartTensorInput {W : Scheme.{u}} (J : W.IdealSheafData) (n : ℕ)
    {L : (thickening J 1).Modules} (U : W.Opens) (s : Γ(L, (thickeningι J 1) ⁻¹ᵁ U))
    (a : Γ(W, U)) :
    Γ(firstPush J n (tensorPower L n), (thickeningι J (n + 1)) ⁻¹ᵁ U) :=
  pushChartSection J n (tensorPower L n) U ((thickeningι J 1).app U a • tensorRepeat s n)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 300000 in
private theorem chartTensorInput_surjective {W : Scheme.{u}} (J : W.IdealSheafData)
    (n : ℕ) {L : (thickening J 1).Modules} (U : W.affineOpens)
    (s : Γ(L, (thickeningι J 1) ⁻¹ᵁ U.val)) (hs : IsIso (sectionMap s)) :
    Function.Surjective (chartTensorInput J n U.val s) := by
  intro z
  obtain ⟨x, hx⟩ := (pushChartSection_bijective J n (tensorPower L n) U.val).2 z
  let e := frameLinearEquiv (tensorRepeat s n) (tensorRepeat_frame s hs n)
  obtain ⟨b, hb⟩ := e.surjective x
  obtain ⟨a, ha⟩ := Scheme.IdealSheafData.subschemeι_app_surjective (J ^ 1) U b
  refine ⟨a, ?_⟩
  change pushChartSection J n (tensorPower L n) U.val
    ((thickeningι J 1).app U.val a • tensorRepeat s n) = z
  have h : (thickeningι J 1).app U.val a • tensorRepeat s n = x := by
    rw [ha]
    exact hb
  exact (congrArg (pushChartSection J n (tensorPower L n) U.val) h).trans hx

set_option backward.isDefEq.respectTransparency false in
private theorem restrictTensorFrame_smul {X : Scheme.{u}} {L : X.Modules} {U V : X.Opens}
    (p : V ⟶ U) (s : Γ(L, U)) (t : Γ(L, V))
    (a : Γ(X, U)) (d : Γ(X, V)) (n : ℕ)
    (ht : restrictSection p s = d • t) :
    restrictSection p (a • tensorRepeat s n) =
      (X.presheaf.map p.op a * d ^ n) • tensorRepeat t n := by
  rw [show restrictSection p (a • tensorRepeat s n) =
      X.presheaf.map p.op a • restrictSection p (tensorRepeat s n) from
        Scheme.Modules.map_smul (tensorPower L n) p _ _,
    restrict_tensorRepeat, ht, tensorRepeat_smul, smul_smul]

set_option backward.isDefEq.respectTransparency false in
private theorem ringApp_res {W Z : Scheme.{u}} (j : Z ⟶ W) {U V : W.Opens} (h : V ≤ U)
    (a : Γ(W, U)) :
    Z.presheaf.map (homOfLE (j.preimage_mono h)).op (j.app U a) =
      j.app V (W.presheaf.map (homOfLE h).op a) := by
  let f : V ⟶ U := homOfLE h
  have hcomp := (j.naturality f.op).symm
  have he : (Opens.map j.base).map f = homOfLE (j.preimage_mono h) := Subsingleton.elim _ _
  rw [show f.op.unop = f from rfl, he] at hcomp
  exact congrArg (fun k : Γ(W, U) ⟶ Γ(Z, j ⁻¹ᵁ V) ↦ k a) hcomp

set_option backward.isDefEq.respectTransparency false in
private theorem restrictAmbientTensorCoefficient {W T : Scheme.{u}} (j : T ⟶ W)
    {U V : W.Opens} (h : V ≤ U) {L : T.Modules} (n : ℕ)
    (s : Γ(L, j ⁻¹ᵁ U)) (t : Γ(L, j ⁻¹ᵁ V)) (a : Γ(W, U)) (d : Γ(W, V))
    (ht : restrictSection (homOfLE (j.preimage_mono h)) s = j.app V d • t) :
    (tensorPower L n).presheaf.map (homOfLE (j.preimage_mono h)).op
        (j.app U a • tensorRepeat s n) =
      j.app V (W.presheaf.map (homOfLE h).op a * d ^ n) • tensorRepeat t n := by
  let p : (j ⁻¹ᵁ V) ⟶ (j ⁻¹ᵁ U) := homOfLE (j.preimage_mono h)
  let ρ := (W.presheaf.map (homOfLE h).op).hom
  let f : Γ(W, V) →+* Γ(T, j ⁻¹ᵁ V) := (j.app V).hom
  have ha : T.presheaf.map p.op (j.app U a) = f (ρ a) := ringApp_res j h a
  have hc : T.presheaf.map p.op (j.app U a) * (f d) ^ n = f (ρ a * d ^ n) :=
    (congrArg (· * (f d) ^ n) ha).trans
      ((congrArg (f (ρ a) * ·) (f.map_pow d n).symm).trans (f.map_mul _ _).symm)
  exact (restrictTensorFrame_smul p s t (j.app U a) (f d) n ht).trans
    (congrArg (fun b : Γ(T, j ⁻¹ᵁ V) ↦ b • tensorRepeat t n) hc)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 110000 in
private theorem chartTensorInput_restrict_of_eq {W : Scheme.{u}} (J : W.IdealSheafData)
    (n : ℕ) {L : (thickening J 1).Modules} {U V : W.Opens} (h : V ≤ U)
    (s : Γ(L, (thickeningι J 1) ⁻¹ᵁ U)) (t : Γ(L, (thickeningι J 1) ⁻¹ᵁ V))
    (a : Γ(W, U)) (b : Γ(W, V))
    (hx : (tensorPower L n).presheaf.map (homOfLE ((thickeningι J 1).preimage_mono h)).op
      ((thickeningι J 1).app U a • tensorRepeat s n) =
      (thickeningι J 1).app V b • tensorRepeat t n) :
    (firstPush J n (tensorPower L n)).presheaf.map
      (homOfLE ((thickeningι J (n + 1)).preimage_mono h)).op (chartTensorInput J n U s a) =
      chartTensorInput J n V t b := by
  have h₁ := pushChartSection_restrict J n (tensorPower L n) h
    ((thickeningι J 1).app U a • tensorRepeat s n)
  have h₂ := congrArg (pushChartSection J n (tensorPower L n) V) hx
  exact h₁.trans h₂

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 130000 in
private theorem chartTensorInput_restrict {W : Scheme.{u}} (J : W.IdealSheafData)
    (n : ℕ) {L : (thickening J 1).Modules} {U V : W.affineOpens} (h : V ≤ U)
    (s : Γ(L, (thickeningι J 1) ⁻¹ᵁ U.val)) (t : Γ(L, (thickeningι J 1) ⁻¹ᵁ V.val))
    (a : Γ(W, U.val)) (d : Γ(W, V.val))
    (ht : restrictSection (homOfLE ((thickeningι J 1).preimage_mono h)) s =
      (thickeningι J 1).app V.val d • t) :
    (firstPush J n (tensorPower L n)).presheaf.map
      (homOfLE ((thickeningι J (n + 1)).preimage_mono h)).op
      (chartTensorInput J n U.val s a) =
        chartTensorInput J n V.val t
          ((W.presheaf.map (homOfLE (show V.val ≤ U.val from h)).op) a * d ^ n) :=
  chartTensorInput_restrict_of_eq J n (show V.val ≤ U.val from h) s t a _
    (restrictAmbientTensorCoefficient (thickeningι J 1) (show V.val ≤ U.val from h) n s t a d ht)

private theorem naturalityFromCoordinates {R R' A A' B B' : Type u}
    (q : R → R') (a : R → A) (a' : R' → A') (b : R → B) (b' : R' → B')
    (resA : A → A') (resB : B → B') (f : A → B) (f' : A' → B')
    (ha : Function.Surjective a)
    (hA : ∀ r, resA (a r) = a' (q r)) (hB : ∀ r, resB (b r) = b' (q r))
    (hf : ∀ r, f (a r) = b r) (hf' : ∀ r, f' (a' r) = b' r) (x : A) :
    resB (f x) = f' (resA x) := by
  obtain ⟨r, rfl⟩ := ha x
  rw [hf, hB, hA, hf']

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 140000 in
private theorem restrictFrameSection {W : Scheme.{u}} (J : W.IdealSheafData) (n : ℕ)
    {U V : W.affineOpens} (h : V ≤ U)
    (r : Γ(W, U.val)) (s : Γ(W, V.val))
    (hr : r ∈ nonZeroDivisors _) (hs : s ∈ nonZeroDivisors _)
    (hU : J.ideal U = Ideal.span {r}) (hV : J.ideal V = Ideal.span {s})
    (d : Γ(W, V.val)) (a : Γ(W, U.val))
    (hd : (W.presheaf.map (homOfLE (show V.val ≤ U.val from h)).op) r = d * s) :
    restrictSection (homOfLE ((thickeningι J (n + 1)).preimage_mono h))
      (thickeningLayerFrame J U n r hr hU (Ideal.Quotient.mk _ a)) =
        thickeningLayerFrame J V n s hs hV (Ideal.Quotient.mk _
          ((W.presheaf.map (homOfLE (show V.val ≤ U.val from h)).op) a * d ^ n)) :=
  thickeningLayerFrame_restrict J h n hr hs hU hV d a hd
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 200000 in
private theorem powerTransport {W : Scheme.{u}} (J : W.IdealSheafData)
    {L : (thickening J 1).Modules} (n : ℕ) {U V : W.affineOpens} (h : V ≤ U)
    (r : Γ(W, U.val)) (r' d : Γ(W, V.val))
    (hr : r ∈ nonZeroDivisors _) (hr' : r' ∈ nonZeroDivisors _)
    (hU : J.ideal U = Ideal.span {r}) (hV : J.ideal V = Ideal.span {r'})
    (hratio : (W.presheaf.map (homOfLE (show V.val ≤ U.val from h)).op) r = d * r')
    (s : Γ(L, (thickeningι J 1) ⁻¹ᵁ U.val)) (t : Γ(L, (thickeningι J 1) ⁻¹ᵁ V.val))
    (hst : restrictSection (homOfLE ((thickeningι J 1).preimage_mono h)) s =
      (thickeningι J 1).app V.val d • t)
    (hs : IsIso (sectionMap s))
    (c : Γ(firstPush J n (tensorPower L n), (thickeningι J (n + 1)) ⁻¹ᵁ U.val) →
      Γ(thickeningLayer J n, (thickeningι J (n + 1)) ⁻¹ᵁ U.val))
    (c' : Γ(firstPush J n (tensorPower L n), (thickeningι J (n + 1)) ⁻¹ᵁ V.val) →
      Γ(thickeningLayer J n, (thickeningι J (n + 1)) ⁻¹ᵁ V.val))
    (hc : ∀ a : Γ(W, U.val), c (chartTensorInput J n U.val s a) =
      thickeningLayerFrame J U n r hr hU (Ideal.Quotient.mk _ a))
    (hc' : ∀ a : Γ(W, V.val), c' (chartTensorInput J n V.val t a) =
      thickeningLayerFrame J V n r' hr' hV (Ideal.Quotient.mk _ a))
    (z : Γ(firstPush J n (tensorPower L n), (thickeningι J (n + 1)) ⁻¹ᵁ U.val)) :
    restrictSection (homOfLE ((thickeningι J (n + 1)).preimage_mono h)) (c z) =
      c' ((firstPush J n (tensorPower L n)).presheaf.map
        (homOfLE ((thickeningι J (n + 1)).preimage_mono h)).op z) :=
  naturalityFromCoordinates (fun a : Γ(W, U.val) ↦
      (W.presheaf.map (homOfLE (show V.val ≤ U.val from h)).op) a * d ^ n)
    (chartTensorInput J n U.val s) (chartTensorInput J n V.val t)
    (fun a : Γ(W, U.val) ↦ thickeningLayerFrame J U n r hr hU (Ideal.Quotient.mk _ a))
    (fun a : Γ(W, V.val) ↦ thickeningLayerFrame J V n r' hr' hV (Ideal.Quotient.mk _ a))
    ((firstPush J n (tensorPower L n)).presheaf.map
      (homOfLE ((thickeningι J (n + 1)).preimage_mono h)).op)
    (restrictSection (homOfLE ((thickeningι J (n + 1)).preimage_mono h))) c c'
    (chartTensorInput_surjective J n U s hs)
    (fun a ↦ chartTensorInput_restrict J n h s t a d hst)
    (fun a ↦ restrictFrameSection J n h r r' hr hr' hU hV d a hratio) hc hc' z
set_option backward.isDefEq.respectTransparency false in
private theorem degreeOneFrameRestriction {W : Scheme.{u}} {J : W.IdealSheafData}
    {L : (thickening J 1).Modules} (e : LayerComparison J 1 L) (C D : CartierChart J)
    (h : D.U ≤ C.U) (d : Γ(W, D.U.val))
    (hc : (W.presheaf.map (homOfLE (show D.U.val ≤ C.U.val from h)).op) C.equation =
      d * D.equation)
    (s : Γ(L, (thickeningι J 1) ⁻¹ᵁ C.U.val))
    (t : Γ(L, (thickeningι J 1) ⁻¹ᵁ D.U.val))
    (hs : layerChartValue J e C.U.val s = (thickeningι J 2).app C.U.val C.equation)
    (ht : layerChartValue J e D.U.val t = (thickeningι J 2).app D.U.val D.equation) :
    restrictSection (homOfLE ((thickeningι J 1).preimage_mono h)) s =
      (thickeningι J 1).app D.U.val d • t := by
  let i := thickeningι J 2
  let p : i ⁻¹ᵁ D.U.val ⟶ i ⁻¹ᵁ C.U.val := homOfLE (i.preimage_mono h)
  let σ : Γ(W, D.U.val) →+* Γ(thickening J 2, i ⁻¹ᵁ D.U.val) := (i.app D.U.val).hom
  apply layerChartValue_injective J e D.U.val
  calc
    _ = (thickening J 2).presheaf.map p.op (layerChartValue J e C.U.val s) :=
      (layerChartValue_restrict J e (show D.U.val ≤ C.U.val from h) s).symm
    _ = (thickening J 2).presheaf.map p.op (i.app C.U.val C.equation) :=
      congrArg (fun a ↦ (thickening J 2).presheaf.map p.op a) hs
    _ = σ ((W.presheaf.map (homOfLE (show D.U.val ≤ C.U.val from h)).op) C.equation) :=
      ringApp_res i (show D.U.val ≤ C.U.val from h) C.equation
    _ = σ d * σ D.equation := (congrArg σ hc).trans (σ.map_mul _ _)
    _ = σ d * layerChartValue J e D.U.val t := congrArg (σ d * ·) ht.symm
    _ = _ := (layerChartValue_smul J e D.U.val d t).symm

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 260000 in
private theorem comparePowerChartRestriction {W : Scheme.{u}} {J : W.IdealSheafData}
    {L : (thickening J 1).Modules} (n : ℕ) (e₁ : LayerComparison J 1 L)
    (C D : CartierChart J) (h : D.U ≤ C.U)
    (sC : Γ(L, (thickeningι J 1) ⁻¹ᵁ C.U.val))
    (sD : Γ(L, (thickeningι J 1) ⁻¹ᵁ D.U.val))
    (hsC : IsIso (sectionMap sC))
    (hnC : layerChartValue J e₁ C.U.val sC = (thickeningι J 2).app C.U.val C.equation)
    (hnD : layerChartValue J e₁ D.U.val sD = (thickeningι J 2).app D.U.val D.equation)
    (cC : Γ(firstPush J n (tensorPower L n), (thickeningι J (n + 1)) ⁻¹ᵁ C.U.val) →
      Γ(thickeningLayer J n, (thickeningι J (n + 1)) ⁻¹ᵁ C.U.val))
    (cD : Γ(firstPush J n (tensorPower L n), (thickeningι J (n + 1)) ⁻¹ᵁ D.U.val) →
      Γ(thickeningLayer J n, (thickeningι J (n + 1)) ⁻¹ᵁ D.U.val))
    (hc : ∀ a : Γ(W, C.U.val), cC (chartTensorInput J n C.U.val sC a) =
      thickeningLayerFrame J C.U n C.equation C.regular C.generates (Ideal.Quotient.mk _ a))
    (hd : ∀ a : Γ(W, D.U.val), cD (chartTensorInput J n D.U.val sD a) =
      thickeningLayerFrame J D.U n D.equation D.regular D.generates (Ideal.Quotient.mk _ a))
    (z : Γ(firstPush J n (tensorPower L n), (thickeningι J (n + 1)) ⁻¹ᵁ C.U.val)) :
    restrictSection (homOfLE ((thickeningι J (n + 1)).preimage_mono h)) (cC z) =
      cD ((firstPush J n (tensorPower L n)).presheaf.map
      (homOfLE ((thickeningι J (n + 1)).preimage_mono h)).op z) := by
  obtain ⟨d, hd'⟩ := C.changeEquation D h
  have hsR := degreeOneFrameRestriction e₁ C D h d hd' sC sD hnC hnD
  exact powerTransport J n h C.equation D.equation d C.regular D.regular C.generates
    D.generates hd' sC sD hsR hsC cC cD hc hd z

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 220000 in
private theorem powerComparison_of_charts {W : Scheme.{u}} (J : W.IdealSheafData)
    {L : (thickening J 1).Modules} (n : ℕ) (e₁ : LayerComparison J 1 L)
    (e : LayerComparison J n (tensorPower L n))
    (s : ∀ C : CartierChart J, Γ(L, (thickeningι J 1) ⁻¹ᵁ C.U.val))
    (hs : ∀ C : CartierChart J, layerChartValue J e₁ C.U.val (s C) =
      (thickeningι J 2).app C.U.val C.equation)
    (he : ∀ (C : CartierChart J) (a : Γ(W, C.U.val)),
      e.hom.app ((thickeningι J (n + 1)) ⁻¹ᵁ C.U.val) (chartTensorInput J n C.U.val (s C) a) =
        thickeningLayerFrame J C.U n C.equation C.regular C.generates (Ideal.Quotient.mk _ a)) :
    IsPowerComparison J e₁ e := by
  intro U r hr hU s₀ hs₀ a
  let C : CartierChart J := ⟨U, r, hr, hU⟩
  have hsame : s₀ = s C :=
    layerChartValue_injective J e₁ U.val (hs₀.trans (hs C).symm)
  subst s₀
  let A := (thickeningι J (n + 1)) ⁻¹ᵁ U.val
  have he₁ := congrArg (fun z : Γ(thickeningLayer J n, A) ↦
    Scheme.Modules.Hom.app (layerInclusion J n) A z) (he C a)
  exact he₁.trans (thickeningLayerFrame_mk J U n r hr hU a)

private theorem glueCartierChartIso_map {W T : Scheme.{u}} (i : T ⟶ W) [IsClosedImmersion i]
    {J : W.IdealSheafData} (hJ : SchemeFoundations.DivisorSpecs.IsEffectiveCartier J)
    {M N : T.Modules}
    (c : ∀ C : CartierChart J, Γ(M, i ⁻¹ᵁ C.U.val) ≃ₗ[Γ(T, i ⁻¹ᵁ C.U.val)] Γ(N, i ⁻¹ᵁ C.U.val))
    (hnested : ∀ (C D : CartierChart J) (h : D.U ≤ C.U) (z : Γ(M, i ⁻¹ᵁ C.U.val)),
      restrictSection (homOfLE (i.preimage_mono h)) (c C z) =
        c D (M.presheaf.map (homOfLE (i.preimage_mono h)).op z)) :
    ∃ e : M ≅ N, ∀ (C : CartierChart J) (z : Γ(M, i ⁻¹ᵁ C.U.val)),
      e.hom.app (i ⁻¹ᵁ C.U.val) z = c C z :=
  glueCartierChartIso i hJ c hnested

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 420000 in
theorem higherLayers : higherLayersType.{u} := by
  classical
  intro W J hJ L _ e₁ hF n _
  let i := thickeningι J (n + 1)
  haveI : IsClosedImmersion i := inferInstanceAs (IsClosedImmersion (J ^ (n + 1)).subschemeι)
  choose s hs hs' using fun C : CartierChart J ↦ hF C.U C.equation C.regular C.generates
  choose c hc using fun C : CartierChart J ↦ chartPowerIso J C.U n C.equation C.regular
    C.generates (tensorRepeat (s C) n) (tensorRepeat_frame (s C) (hs C) n)
  have hcoef (C : CartierChart J) (a : Γ(W, C.U.val)) :
      c C (chartTensorInput J n C.U.val (s C) a) =
        thickeningLayerFrame J C.U n C.equation C.regular C.generates (Ideal.Quotient.mk _ a) :=
    hc C a
  obtain ⟨f, hf⟩ := glueCartierChartIso_map i hJ c fun C D h z ↦
    comparePowerChartRestriction n e₁ C D h (s C) (s D) (hs C) (hs' C) (hs' D)
      (c C) (c D) (hcoef C) (hcoef D) z
  exact ⟨f, powerComparison_of_charts J n e₁ f s hs'
    fun C a ↦ (hf C (chartTensorInput J n C.U.val (s C) a)).trans (hcoef C a)⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 500000 in
private theorem layerGlobalValue_restrict {W : Scheme.{u}} (J : W.IdealSheafData)
    {n : ℕ} {M : (thickening J 1).Modules} (e : LayerComparison J n M)
    (U : W.Opens) (s : Γ(M, ⊤)) :
    (thickening J (n + 1)).presheaf.map
        (homOfLE (show (thickeningι J (n + 1)) ⁻¹ᵁ U ≤ ⊤ from le_top)).op
        (layerGlobalValue J e s) =
      layerChartValue J e U (M.presheaf.map
        (homOfLE (show (thickeningι J 1) ⁻¹ᵁ U ≤ ⊤ from le_top)).op s) := by
  let f := e.hom ≫ layerInclusion J n
  let V := (thickeningι J (n + 1)) ⁻¹ᵁ U
  let b := homOfLE (show V ≤ ⊤ from le_top)
  let a := homOfLE (show (thickeningι J 1) ⁻¹ᵁ U ≤ ⊤ from le_top)
  let j := firstInclusion J n
  have hs := moduleToStructure_naturality f b (pushforwardSection j M ⊤ s)
  change _ = f.app V (pushChartSection J n M U (M.presheaf.map a.op s))
  refine hs.trans ?_
  apply congrArg (fun z : Γ(firstPush J n M, V) ↦ f.app V z)
  change (firstPush J n M).presheaf.map b.op (pushforwardSection j M ⊤ s) =
    pushChartSection J n M U (M.presheaf.map a.op s)
  rw [pushChartSection_eq, pushforwardSection_restrict, ← M.presheaf.map_comp_apply]
  rfl

/-- Products of degree-one classes depend only on their reductions modulo the square. -/
theorem list_prod_sub_prod_mem_pow {R : Type u} [CommRing R] (I : Ideal R)
    {xs ys : List R}
    (h : List.Forall₂ (fun x y ↦ x ∈ I ∧ y ∈ I ∧ x - y ∈ I ^ 2) xs ys) :
    xs.prod ∈ I ^ xs.length ∧ ys.prod ∈ I ^ xs.length ∧
      xs.prod - ys.prod ∈ I ^ (xs.length + 1) := by
  induction h with
  | nil =>
    simp
  | @cons x y xs ys hxy _ ih =>
    rcases hxy with ⟨hx, hy, hxy⟩
    rcases ih with ⟨hxs, hys, hdiff⟩
    simp only [List.prod_cons, List.length_cons]
    refine ⟨?_, ?_, ?_⟩
    · rw [pow_succ']
      exact Ideal.mul_mem_mul hx hxs
    · rw [pow_succ']
      exact Ideal.mul_mem_mul hy hys
    · rw [show x * xs.prod - y * ys.prod =
          x * (xs.prod - ys.prod) + (x - y) * ys.prod by ring]
      refine (I ^ (xs.length + 1 + 1)).add_mem ?_ ?_
      · rw [pow_succ']
        exact Ideal.mul_mem_mul hx hdiff
      · rw [show xs.length + 1 + 1 = 2 + xs.length by omega, pow_add]
        exact Ideal.mul_mem_mul hxy hys

open SchemeFoundations.LineBundleSpecs
open private tensorSection_smul isIso_sectionMap_iff from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles

set_option backward.isDefEq.respectTransparency false in
private theorem restrict_tensorList_coordinates {X : Scheme.{u}} {L : X.Modules}
    {U V : X.Opens} (g : V ⟶ U) (s : Γ(L, V))
    (a : Γ(L, U) → Γ(X, V)) (ha : ∀ x, restrictSection g x = a x • s)
    (xs : List Γ(L, U)) :
    (tensorPower L xs.length).presheaf.map g.op (tensorList xs) =
      (xs.map a).prod • tensorRepeat s xs.length := by
  induction xs with
  | nil =>
    change X.presheaf.map g.op 1 = (1 : Γ(X, V)) • (1 : Γ(X, V))
    rw [one_smul]
    exact map_one (X.presheaf.map g.op).hom
  | cons x xs ih =>
    change restrictSection g (tensorSection _ _ U (tensorList xs) x) =
      ((a x * (xs.map a).prod) • tensorSection _ _ V (tensorRepeat s xs.length) s)
    refine (LineBundles.restrictSection_tensorSection g (tensorList xs) x).trans ?_
    change tensorSection _ _ V (restrictSection g (tensorList xs)) (restrictSection g x) = _
    rw [show restrictSection g (tensorList xs) = _ from ih, ha]
    exact (tensorSection_smul V ((xs.map a).prod) (a x) (tensorRepeat s xs.length) s).trans
      (congrArg (fun c : Γ(X, V) ↦ c • tensorSection _ _ V (tensorRepeat s xs.length) s)
        (mul_comm _ _))

set_option backward.isDefEq.respectTransparency false in
private theorem transition_appLE_restrictTop {W : Scheme.{u}} (J : W.IdealSheafData)
    {m n : ℕ} (h : m ≤ n) (U : W.Opens) (z : Γ(thickening J n, ⊤)) :
    let V := (thickeningι J n) ⁻¹ᵁ U
    let V' := (thickeningι J m) ⁻¹ᵁ U
    (thickeningTransition J h).appLE V V' (thickeningTransition_preimage J h U).ge
      ((thickening J n).presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op z) =
      (thickening J m).presheaf.map (homOfLE (show V' ≤ ⊤ from le_top)).op
        ((thickeningTransition J h).appTop z) := by
  dsimp only
  rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, Scheme.Hom.map_appLE]
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
theorem liftProduct : liftProductType.{u} := by
  classical
  intro W J hJ L e₁ hF xs h e he ys hys
  let n := xs.length
  let T := thickening J (n + 1)
  let i := thickeningι J (n + 1)
  let i₁ := thickeningι J 1
  let i₂ := thickeningι J 2
  let t := thickeningTransition J h
  haveI : IsClosedImmersion i := inferInstanceAs (IsClosedImmersion (J ^ (n + 1)).subschemeι)
  apply TopCat.Presheaf.IsSheaf.section_ext T.sheaf.property
  intro x hx
  obtain ⟨U, hxU, r, hr, hJU⟩ := hJ (i x)
  let V := i ⁻¹ᵁ U.val
  let V₁ := i₁ ⁻¹ᵁ U.val
  let V₂ := i₂ ⁻¹ᵁ U.val
  let g : V₁ ⟶ ⊤ := homOfLE le_top
  let res : Γ(T, ⊤) →+* Γ(T, V) := (T.presheaf.map
    (homOfLE (show V ≤ ⊤ from le_top)).op).hom
  let res₂ : Γ(thickening J 2, ⊤) →+* Γ(thickening J 2, V₂) :=
    ((thickening J 2).presheaf.map (homOfLE (show V₂ ≤ ⊤ from le_top)).op).hom
  refine ⟨V, le_top, hxU, ?_⟩
  change res ys.prod = res (layerGlobalValue J e (tensorList xs))
  obtain ⟨s, hs, hs'⟩ := hF U r hr hJU
  have hscalar := ((isIso_sectionMap_iff s).mp hs V₁ le_rfl).surjective
  have hcoef (x : Γ(L, ⊤)) : ∃ a : Γ(W, U.val),
      restrictSection g x = i₁.app U.val a • s := by
    obtain ⟨a, ha⟩ := hscalar (restrictSection g x)
    obtain ⟨b, rfl⟩ := Scheme.IdealSheafData.subschemeι_app_surjective (J ^ 1) U a
    exact ⟨b, ha.symm.trans (congrArg (fun y : Γ(L, V₁) ↦ (i₁.app U.val b) • y)
      (LineBundles.restrictSection_self s))⟩
  choose a ha using hcoef
  have hright : res (layerGlobalValue J e (tensorList xs)) =
      i.app U.val ((xs.map a).prod * r ^ n) := by
    rw [show res (layerGlobalValue J e (tensorList xs)) =
        layerChartValue J e U.val ((tensorPower L n).presheaf.map g.op (tensorList xs)) from
      layerGlobalValue_restrict J e U.val (tensorList xs)]
    rw [restrict_tensorList_coordinates g s (fun x ↦ i₁.app U.val (a x)) ha]
    have hprod := List.prod_map_hom xs a (i₁.app U.val).hom
    rw [show (xs.map (fun x ↦ i₁.app U.val (a x))).prod = i₁.app U.val (xs.map a).prod from hprod]
    exact he U r hr hJU s hs' (xs.map a).prod
  rw [hright, ← List.prod_hom]
  obtain ⟨bs, hbs⟩ := (List.map_surjective_iff.mpr
    (Scheme.IdealSheafData.subschemeι_app_surjective (J ^ (n + 1)) U)) (ys.map res)
  rw [← hbs, List.prod_hom]
  let cs := xs.map (fun x ↦ a x * r)
  have hcprod : cs.prod = (xs.map a).prod * r ^ n := by
    simp only [cs, List.prod_map_mul, List.map_const', List.prod_replicate, n]
  rw [← hcprod]
  have hex : bs.map (i₂.app U.val) = cs.map (i₂.app U.val) := by
    let tt := (t.appLE V V₂ (thickeningTransition_preimage J h U.val).ge)
    have h₁ : bs.map (i₂.app U.val) = (bs.map (i.app U.val)).map tt := by
      rw [List.map_map]
      apply List.map_congr_left
      intro b hb
      have ht := thickeningAffineRingEquiv_transition J U h (Ideal.Quotient.mk _ b)
      change i₂.app U.val b = tt (i.app U.val b)
      simpa only [Ideal.Quotient.factor_mk, thickeningAffineRingEquiv_mk] using ht.symm
    have h₂ : (ys.map res).map tt = (ys.map t.appTop).map res₂ := by
      rw [List.map_map, List.map_map]
      exact List.map_congr_left (fun z _ ↦ transition_appLE_restrictTop J h U.val z)
    rw [h₁, hbs, h₂, hys, List.map_map, List.map_map]
    apply List.map_congr_left
    intro z hz
    change res₂ (layerGlobalValue J e₁ z) = i₂.app U.val (a z * r)
    rw [show res₂ (layerGlobalValue J e₁ z) =
        layerChartValue J e₁ U.val (restrictSection g z) from layerGlobalValue_restrict J e₁ U.val z,
      ha, layerChartValue_smul, hs', map_mul ((i₂.app U.val).hom)]
  have hrel : List.Forall₂ (fun b z ↦ i₂.app U.val b = i₂.app U.val (a z * r)) bs xs := by
    have h₀ : List.Forall₂ Eq (bs.map (i₂.app U.val))
        (xs.map (fun z ↦ i₂.app U.val (a z * r))) := by
      rw [List.forall₂_eq_eq_eq]
      have heq : cs.map (i₂.app U.val) = xs.map (fun z ↦ i₂.app U.val (a z * r)) := by
        rw [show cs = xs.map (fun z ↦ a z * r) from rfl, List.map_map]
        exact List.map_congr_left (fun z _ ↦ rfl)
      exact hex.trans heq
    exact List.forall₂_map_left_iff.mp (List.forall₂_map_right_iff.mp h₀)
  have hrels : List.Forall₂ (fun b c ↦ b ∈ J.ideal U ∧ c ∈ J.ideal U ∧
      b - c ∈ (J.ideal U) ^ 2) bs cs := by
    apply List.forall₂_map_right_iff.mpr
    apply List.Forall₂.imp ?_ hrel
    intro b z heq
    let c := a z * r
    have hc : c ∈ J.ideal U := by
      rw [hJU, Ideal.mem_span_singleton']
      exact ⟨a z, rfl⟩
    have hdiff : b - c ∈ (J.ideal U) ^ 2 := by
      change b - c ∈ (J ^ 2).ideal U
      rw [← Scheme.IdealSheafData.ker_subschemeι_app (J ^ 2) U]
      change (i₂.app U.val).hom (b - c) = 0
      rw [map_sub, sub_eq_zero]
      exact heq
    have hb : b ∈ J.ideal U := by
      rw [← sub_add_cancel b c]
      exact (J.ideal U).add_mem
        (by simpa only [pow_one] using Ideal.pow_le_pow_right (Nat.le_succ 1) hdiff) hc
    exact ⟨hb, hc, hdiff⟩
  have hn : bs.length = n := by
    have hb := congrArg List.length hbs
    have hy := congrArg List.length hys
    simp only [List.length_map] at hb hy
    exact hb.trans hy
  have hmem := (list_prod_sub_prod_mem_pow (J.ideal U) hrels).2.2
  rw [hn] at hmem
  have : bs.prod - cs.prod ∈ RingHom.ker (i.app U.val).hom := by
    rw [Scheme.IdealSheafData.ker_subschemeι_app (J ^ (n + 1)) U]
    exact hmem
  change (i.app U.val).hom (bs.prod - cs.prod) = 0 at this
  rw [map_sub, sub_eq_zero] at this
  exact this

set_option backward.isDefEq.respectTransparency false in
private theorem mul_sub_mul_mem_pow {R : Type u} [CommRing R] (I : Ideal R)
    {a b : ℕ} {x y x₀ y₀ : R} (hx : x - x₀ ∈ I ^ (a + 1))
    (hy : y - y₀ ∈ I ^ (b + 1)) (hx₀ : x₀ ∈ I ^ a) (hy₀ : y₀ ∈ I ^ b) :
    x * y - x₀ * y₀ ∈ I ^ (a + b + 1) := by
  have hy' : y ∈ I ^ b := by
    rw [← sub_add_cancel y y₀]
    exact (I ^ b).add_mem (Ideal.pow_le_pow_right (Nat.le_succ b) hy) hy₀
  rw [show x * y - x₀ * y₀ = (x - x₀) * y + x₀ * (y - y₀) by ring]
  refine (I ^ (a + b + 1)).add_mem ?_ ?_
  · rw [show a + b + 1 = (a + 1) + b by omega, pow_add]
    exact Ideal.mul_mem_mul hx hy'
  · rw [show a + b + 1 = a + (b + 1) by omega, pow_add]
    exact Ideal.mul_mem_mul hx₀ hy

set_option backward.isDefEq.respectTransparency false in
private theorem chartLift_difference {W : Scheme.{u}} (J : W.IdealSheafData)
    (U : W.affineOpens) {m n : ℕ} (h : m ≤ n)
    (x : Γ(thickening J n, ⊤)) (a b : Γ(W, U.val))
    (ha : (thickeningι J n).app U.val a =
      ((thickening J n).presheaf.map
        (homOfLE (show (thickeningι J n) ⁻¹ᵁ U.val ≤ ⊤ from le_top)).op) x)
    (hb : (thickeningι J m).app U.val b =
      ((thickening J m).presheaf.map
        (homOfLE (show (thickeningι J m) ⁻¹ᵁ U.val ≤ ⊤ from le_top)).op)
        ((thickeningTransition J h).appTop x)) :
    a - b ∈ (J.ideal U) ^ m := by
  have h₁ := transition_appLE_restrictTop J h U.val x
  dsimp only at h₁
  rw [← ha, ← hb] at h₁
  have h₂ := thickeningAffineRingEquiv_transition J U h (Ideal.Quotient.mk _ a)
  simp only [thickeningAffineRingEquiv_mk, Ideal.Quotient.factor_mk] at h₂
  change a - b ∈ (J ^ m).ideal U
  rw [← Scheme.IdealSheafData.ker_subschemeι_app (J ^ m) U]
  change ((thickeningι J m).app U.val).hom (a - b) = 0
  rw [map_sub, sub_eq_zero]
  exact h₂.symm.trans h₁

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
private theorem productOfNormalizedComparisons {W : Scheme.{u}} (J : W.IdealSheafData)
    (hJ : SchemeFoundations.DivisorSpecs.IsEffectiveCartier J)
    {L : (thickening J 1).Modules} (e₁ : LayerComparison J 1 L)
    (hF : FrameSystem J L e₁) (a b : ℕ)
    (ea : LayerComparison J a (tensorPower L a))
    (eb : LayerComparison J b (tensorPower L b))
    (eab : LayerComparison J (a + b) (tensorPower L (a + b)))
    (ha : IsPowerComparison J e₁ ea) (hb : IsPowerComparison J e₁ eb)
    (hab : IsPowerComparison J e₁ eab)
    (m : tensor (tensorPower L a) (tensorPower L b) ⟶ tensorPower L (a + b))
    (hm : ∀ (V : (thickening J 1).Opens) (s : Γ(L, V)),
      m.app V (tensorSection _ _ V (tensorRepeat s a) (tensorRepeat s b)) = tensorRepeat s (a + b))
    (s : Γ(tensorPower L a, ⊤)) (t : Γ(tensorPower L b, ⊤))
    (x y : Γ(thickening J (a + b + 1), ⊤))
    (hx : (thickeningTransition J (Nat.succ_le_succ (Nat.le_add_right a b))).appTop x =
      layerGlobalValue J ea s)
    (hy : (thickeningTransition J (Nat.succ_le_succ (Nat.le_add_left b a))).appTop y =
      layerGlobalValue J eb t) :
    x * y = layerGlobalValue J eab (m.app ⊤ (tensorSection _ _ ⊤ s t)) := by
  let N := a + b
  let T := thickening J (N + 1)
  let i := thickeningι J (N + 1)
  let j := thickeningι J 1
  apply TopCat.Presheaf.IsSheaf.section_ext T.sheaf.property
  intro z hz
  obtain ⟨U, hzU, r, hr, hU⟩ := hJ (i z)
  let V := i ⁻¹ᵁ U.val
  let V₁ := j ⁻¹ᵁ U.val
  let g : V₁ ⟶ ⊤ := homOfLE le_top
  let res : Γ(T, ⊤) →+* Γ(T, V) := (T.presheaf.map
    (homOfLE (show V ≤ ⊤ from le_top)).op).hom
  refine ⟨V, le_top, hzU, ?_⟩
  change res (x * y) = res (layerGlobalValue J eab (m.app ⊤ (tensorSection _ _ ⊤ s t)))
  obtain ⟨s₀, h₀, hn₀⟩ := hF U r hr hU
  have hcoords (d : ℕ) (w : Γ(tensorPower L d, V₁)) :
      ∃ c : Γ(W, U.val), w = (j.app U.val c) • tensorRepeat s₀ d := by
    obtain ⟨c, hc⟩ := (frameLinearEquiv _ (tensorRepeat_frame s₀ h₀ d)).surjective w
    obtain ⟨l, rfl⟩ := Scheme.IdealSheafData.subschemeι_app_surjective (J ^ 1) U c
    exact ⟨l, hc.symm⟩
  obtain ⟨p, hp⟩ := hcoords a (restrictSection g s)
  obtain ⟨q, hq⟩ := hcoords b (restrictSection g t)
  have hpa := ha U r hr hU s₀ hn₀ p
  have hqb := hb U r hr hU s₀ hn₀ q
  have hpq := hab U r hr hU s₀ hn₀ (p * q)
  have right : res (layerGlobalValue J eab (m.app ⊤ (tensorSection _ _ ⊤ s t))) =
      i.app U.val ((p * q) * r ^ N) := by
    rw [show res (layerGlobalValue J eab (m.app ⊤ (tensorSection _ _ ⊤ s t))) =
        layerChartValue J eab U.val
          ((tensorPower L N).presheaf.map g.op (m.app ⊤ (tensorSection _ _ ⊤ s t))) from
      layerGlobalValue_restrict J eab U.val _]
    let hnat := (m.mapPresheaf.naturality_apply g.op (tensorSection _ _ ⊤ s t)).symm
    change (tensorPower L N).presheaf.map g.op (m.app ⊤ (tensorSection _ _ ⊤ s t)) =
      m.app V₁ (restrictSection g (tensorSection _ _ ⊤ s t)) at hnat
    rw [hnat]
    have hrt := LineBundles.restrictSection_tensorSection g s t
    change restrictSection g (tensorSection _ _ ⊤ s t) =
      tensorSection _ _ V₁ (restrictSection g s) (restrictSection g t) at hrt
    rw [hrt, hp, hq]
    have hsmul : tensorSection _ _ V₁ (j.app U.val p • tensorRepeat s₀ a)
        (j.app U.val q • tensorRepeat s₀ b) =
        (j.app U.val p * j.app U.val q) •
          tensorSection _ _ V₁ (tensorRepeat s₀ a) (tensorRepeat s₀ b) :=
      tensorSection_smul V₁ _ _ _ _
    rw [hsmul, Scheme.Modules.Hom.app_smul, hm, ← map_mul (j.app U.val).hom]
    exact hpq
  obtain ⟨f, hf⟩ := Scheme.IdealSheafData.subschemeι_app_surjective (J ^ (N + 1)) U (res x)
  obtain ⟨k, hk⟩ := Scheme.IdealSheafData.subschemeι_app_surjective (J ^ (N + 1)) U (res y)
  have hf' : f - p * r ^ a ∈ (J.ideal U) ^ (a + 1) := by
    refine chartLift_difference J U (Nat.succ_le_succ (Nat.le_add_right a b)) x f _ hf ?_
    rw [hx, layerGlobalValue_restrict, show (tensorPower L a).presheaf.map g.op s = _ from hp]
    exact hpa.symm
  have hk' : k - q * r ^ b ∈ (J.ideal U) ^ (b + 1) := by
    refine chartLift_difference J U (Nat.succ_le_succ (Nat.le_add_left b a)) y k _ hk ?_
    rw [hy, layerGlobalValue_restrict, show (tensorPower L b).presheaf.map g.op t = _ from hq]
    exact hqb.symm
  have hrI (d : ℕ) (c : Γ(W, U.val)) : c * r ^ d ∈ (J.ideal U) ^ d := by
    rw [hU, Ideal.span_singleton_pow, Ideal.mem_span_singleton']
    exact ⟨c, rfl⟩
  have hd := mul_sub_mul_mem_pow (J.ideal U) hf' hk' (hrI a p) (hrI b q)
  have hm' : (i.app U.val).hom (f * k - (p * r ^ a) * (q * r ^ b)) = 0 := by
    change _ ∈ RingHom.ker (i.app U.val).hom
    rw [Scheme.IdealSheafData.ker_subschemeι_app (J ^ (N + 1)) U]
    exact hd
  rw [map_sub, sub_eq_zero] at hm'
  rw [map_mul res, ← hf, ← hk, ← map_mul (i.app U.val).hom, right, hm']
  congr 1
  rw [pow_add]
  ring

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 700000 in
private theorem tensorPowerMultiplication {W : Scheme.{u}} (J : W.IdealSheafData)
    (hJ : SchemeFoundations.DivisorSpecs.IsEffectiveCartier J)
    {L : (thickening J 1).Modules} (e₁ : LayerComparison J 1 L) (hF : FrameSystem J L e₁) (a b : ℕ) :
    ∃ m : tensor (tensorPower L a) (tensorPower L b) ≅ tensorPower L (a + b),
      ∀ (V : (thickening J 1).Opens) (s : Γ(L, V)),
        m.hom.app V (tensorSection _ _ V (tensorRepeat s a) (tensorRepeat s b)) =
          tensorRepeat s (a + b) := by
  classical
  let T := thickening J 1
  let i := thickeningι J 1
  let A : CartierChart J → T.Opens := fun C ↦ i ⁻¹ᵁ C.U.val
  let P := tensor (tensorPower L a) (tensorPower L b)
  let Q := tensorPower L (a + b)
  haveI : IsClosedImmersion i := inferInstanceAs (IsClosedImmersion (J ^ 1).subschemeι)
  choose s hs hs' using fun C : CartierChart J ↦ hF C.U C.equation C.regular C.generates
  let sP (C : CartierChart J) : Γ(P, A C) :=
    tensorSection _ _ (A C) (tensorRepeat (s C) a) (tensorRepeat (s C) b)
  let sQ (C : CartierChart J) : Γ(Q, A C) := tensorRepeat (s C) (a + b)
  have hP (C : CartierChart J) : IsIso (sectionMap (sP C)) :=
    tensor_frame (tensorRepeat_frame (s C) (hs C) a) (tensorRepeat_frame (s C) (hs C) b)
  have hQ (C : CartierChart J) : IsIso (sectionMap (sQ C)) :=
    tensorRepeat_frame (s C) (hs C) (a + b)
  have hchange (C D : CartierChart J) (h : D.U ≤ C.U) :
      ∃ d : Γ(T, A D),
        restrictSection (homOfLE (i.preimage_mono h)) (sP C) = d • sP D ∧
        restrictSection (homOfLE (i.preimage_mono h)) (sQ C) = d • sQ D := by
    let u : A D ⟶ A C := homOfLE (i.preimage_mono h)
    obtain ⟨c, hc⟩ := C.changeEquation D h
    let d := i.app D.U.val c
    have hR : restrictSection u (s C) = d • s D := by
      simpa only [pow_one] using restrictNormalizedFrame J e₁ h _ _ _ hc
        (s C) (s D) (by simpa only [pow_one] using hs' C)
        (by simpa only [pow_one] using hs' D)
    refine ⟨d ^ (a + b), ?_, ?_⟩
    · have h := LineBundles.restrictSection_tensorSection u (tensorRepeat (s C) a)
          (tensorRepeat (s C) b)
      change restrictSection u (sP C) =
        tensorSection _ _ (A D) (restrictSection u (tensorRepeat (s C) a))
          (restrictSection u (tensorRepeat (s C) b)) at h
      rw [h, restrict_tensorRepeat, restrict_tensorRepeat, hR, tensorRepeat_smul,
        tensorRepeat_smul, pow_add]
      exact tensorSection_smul (A D) _ _ _ _
    · change restrictSection u (tensorRepeat (s C) (a + b)) = _
      rw [restrict_tensorRepeat, hR, tensorRepeat_smul]
  obtain ⟨e, he⟩ := glueCompatibleFrames i hJ sP sQ hP hQ hchange
  refine ⟨e, fun V z ↦ ?_⟩
  have hA : Opens.IsBasis (Set.range A) :=
    preimage_cartierCharts_basis hJ i i.isClosedEmbedding.isInducing
  apply (Scheme.Modules.isSheaf Q).section_ext
  intro x hx
  obtain ⟨_, ⟨C, rfl⟩, hCx, hCV⟩ := Opens.isBasis_iff_nbhd.mp hA hx
  let u : A C ⟶ V := homOfLE hCV
  refine ⟨A C, hCV, hCx, ?_⟩
  obtain ⟨c, hc⟩ := (frameLinearEquiv (s C) (hs C)).surjective (restrictSection u z)
  have hcoef : restrictSection u z = c • s C := hc.symm
  change restrictSection u (e.hom.app V (tensorSection _ _ V (tensorRepeat z a) (tensorRepeat z b))) =
    restrictSection u (tensorRepeat z (a + b))
  have hnat := (e.hom.mapPresheaf.naturality_apply u.op
    (tensorSection _ _ V (tensorRepeat z a) (tensorRepeat z b))).symm
  change restrictSection u (e.hom.app V (tensorSection _ _ V (tensorRepeat z a) (tensorRepeat z b))) =
    e.hom.app (A C) (restrictSection u (tensorSection _ _ V (tensorRepeat z a) (tensorRepeat z b))) at hnat
  rw [hnat]
  have hpure := LineBundles.restrictSection_tensorSection u (tensorRepeat z a) (tensorRepeat z b)
  change restrictSection u (tensorSection _ _ V (tensorRepeat z a) (tensorRepeat z b)) =
    tensorSection _ _ (A C) (restrictSection u (tensorRepeat z a)) (restrictSection u (tensorRepeat z b)) at hpure
  rw [hpure, restrict_tensorRepeat, restrict_tensorRepeat, restrict_tensorRepeat, hcoef,
    tensorRepeat_smul, tensorRepeat_smul, tensorRepeat_smul]
  have hsmul : tensorSection _ _ (A C) (c ^ a • tensorRepeat (s C) a) (c ^ b • tensorRepeat (s C) b) =
      (c ^ (a + b)) • sP C := by
    rw [pow_add]
    exact tensorSection_smul (A C) _ _ _ _
  rw [hsmul]
  exact he C (c ^ (a + b))

theorem layerProduct : layerProductType.{u} := by
  intro W J hJ L e₁ hF a b _ _ ea eb eab ha hb hab
  obtain ⟨m, hm⟩ := tensorPowerMultiplication J hJ e₁ hF a b
  exact ⟨m, hm, productOfNormalizedComparisons J hJ e₁ hF a b ea eb eab ha hb hab m.hom hm⟩

open MvPolynomial in
/-- The affine evaluation formula represents a section of the normalized tensor power. -/
theorem affinePolynomialRepresentsTensorPower {W : Scheme.{u}} (J : W.IdealSheafData)
    {L : (thickening J 1).Modules} (e₁ : LayerComparison J 1 L)
    {n : ℕ} (e : LayerComparison J n (tensorPower L n)) (he : IsPowerComparison J e₁ e)
    (U : W.affineOpens) (h : 2 ≤ n + 1) (r : Γ(W, U.val)) (hr : r ∈ nonZeroDivisors _)
    (hU : J.ideal U = Ideal.span {r}) (s : Γ(L, (thickeningι J 1) ⁻¹ᵁ U.val))
    (hs : layerChartValue J e₁ U.val s = (thickeningι J 2).app U.val r)
    {σ k : Type*} [CommSemiring k] (f : k →+* Γ(W, U.val)) (a : σ → Γ(W, U.val))
    (x : σ → Γ(thickening J (n + 1), (thickeningι J (n + 1)) ⁻¹ᵁ U.val))
    (hx : ∀ j, (thickeningTransition J h).appLE ((thickeningι J (n + 1)) ⁻¹ᵁ U.val)
      ((thickeningι J 2) ⁻¹ᵁ U.val) (thickeningTransition_preimage J h U.val).ge (x j) =
      (thickeningι J 2).app U.val (r * a j))
    {P : MvPolynomial σ k} (hP : P.IsHomogeneous n) :
    P.eval₂ (((thickeningι J (n + 1)).app U.val).hom.comp f) x =
      layerChartValue J e U.val ((thickeningι J 1).app U.val (P.eval₂ f a) • tensorRepeat s n) :=
  (affineLiftEval J U n h r hr hU f a x hx hP).trans
    (he U r hr hU s hs (P.eval₂ f a)).symm

end SchemeFoundations.NilpotentCartierThickeningLayers
