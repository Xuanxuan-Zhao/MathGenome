import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.Adjoint
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.Forms
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.MaurerForm

open Set
open scoped ContDiff Manifold

noncomputable section

namespace GeoEleven

open Specs.GeoEleven.MaurerForm

/-- The left Maurer–Cartan form, with values in the identity tangent coordinates. -/
def maurerForm : maurerFormType := @maurerFormValue

section

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace E G]

local notation "𝓘E" => 𝓘(ℝ, E)

@[simp]
theorem maurerForm_apply (g : G) (v : Fin 1 → TangentSpace 𝓘E g) :
    maurerForm (E := E) g v = mfderiv 𝓘E 𝓘E (g⁻¹ * ·) g (v 0) := rfl

variable [LieGroup 𝓘(ℝ, E) ∞ G]

private theorem leftDerivative_comp (a b x : G) (v : TangentSpace 𝓘E x) :
    mfderiv 𝓘E 𝓘E (a * ·) (b * x) (mfderiv 𝓘E 𝓘E (b * ·) x v) =
      mfderiv 𝓘E 𝓘E ((a * b) * ·) x v := by
  rw [show ((a * b) * ·) = (a * ·) ∘ (b * ·) from funext (mul_assoc a b)]
  exact (mfderiv_comp_apply_of_eq x
    ((contMDiff_mul_left (I := 𝓘E) (n := ∞)).mdifferentiableAt (by simp))
    ((contMDiff_mul_left (I := 𝓘E) (n := ∞)).mdifferentiableAt (by simp)) rfl v).symm

end

theorem maurerForm_leftFrame : maurerForm_leftFrameType := by
  intro E G _ _ _ _ _ _ _ _ _ _ I g
  change
    (∀ v : TangentSpace I (1 : G),
      mfderiv I I (g⁻¹ * ·) g (mfderiv I I (g * ·) 1 v) = v) ∧
    (∀ u : TangentSpace I g,
      mfderiv I I (g * ·) 1 (mfderiv I I (g⁻¹ * ·) g u) = u)
  constructor
  · intro v
    have h := leftDerivative_comp (E := E) g⁻¹ g 1 v
    rwa [mul_one, inv_mul_cancel, show ((1 : G) * ·) = id from funext one_mul, mfderiv_id] at h
  · intro u
    have h := leftDerivative_comp (E := E) g g⁻¹ g u
    rwa [inv_mul_cancel, mul_inv_cancel, show ((1 : G) * ·) = id from funext one_mul, mfderiv_id] at h

theorem maurerForm_leftInvariant : maurerForm_leftInvariantType := by
  intro E G _ _ _ _ _ _ _ _ _ _ I a
  funext g
  ext v
  change mfderiv I I ((a * g)⁻¹ * ·) (a * g) (mfderiv I I (a * ·) g (v 0)) =
    mfderiv I I (g⁻¹ * ·) g (v 0)
  rw [leftDerivative_comp, show (a * g)⁻¹ * a = g⁻¹ by simp [mul_assoc]]

theorem maurerForm_rightEquivariant : maurerForm_rightEquivariantType := by
  intro E G _ _ _ _ _ _ _ _ _ _ I a g v
  change mfderiv I I ((g * a)⁻¹ * ·) (g * a) (mfderiv I I (· * a) g (v 0)) =
    mfderiv I I (fun x : G => a⁻¹ * x * (a⁻¹)⁻¹) 1 (mfderiv I I (g⁻¹ * ·) g (v 0))
  have hl (b : G) : ContMDiff I I ∞ (b * ·) := contMDiff_mul_left
  have hr (b : G) : ContMDiff I I ∞ (· * b) := contMDiff_mul_right
  have hc : ContMDiff I I ∞ (fun x : G => a⁻¹ * x * (a⁻¹)⁻¹) := (hr _).comp (hl _)
  rw [← mfderiv_comp_apply_of_eq (I' := I) (I'' := I) g
    ((hl _).mdifferentiableAt (by simp)) ((hr _).mdifferentiableAt (by simp)) rfl,
    ← mfderiv_comp_apply_of_eq (I' := I) (I'' := I) g
    (hc.mdifferentiableAt (by simp)) ((hl _).mdifferentiableAt (by simp)) (inv_mul_cancel g)]
  congr 1
  congr 1
  funext x
  simp [mul_assoc]

theorem maurerForm_smooth : maurerForm_smoothType := by
  intro E G _ _ _ _ _ _ _ _ _ _ I a z hz
  let c := extChartAt I a
  let d := extChartAt I (1 : G)
  let F (x y : E) : E := d ((c.symm x)⁻¹ * c.symm y)
  let alt := ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := E) (0 : Fin 1)
  let A (x : E) := alt (fderiv ℝ (F x) x)
  have hOpen : IsOpen c.target := isOpen_extChartAt_target a
  have hRange : range I = univ := ModelWithCorners.Boundaryless.range_eq_univ
  have hInvChart (x : E) (hx : x ∈ c.target) :
      ContMDiffAt 𝓘(ℝ, E) I ∞ c.symm x :=
    (contMDiffOn_extChartAt_symm (I := I) a x hx).contMDiffAt (hOpen.mem_nhds hx)
  have hOn : ContDiffOn ℝ ∞ A c.target := by
    intro x hx
    have h₁ : ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ, E)) I ∞ (fun p : E × E => c.symm p.1) (x, x) :=
      (hInvChart x hx).comp (x, x) contMDiffAt_fst
    have h₂ : ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ, E)) I ∞ (fun p : E × E => c.symm p.2) (x, x) :=
      (hInvChart x hx).comp (x, x) contMDiffAt_snd
    have hprod := h₁.inv.mul h₂
    have hD : ContMDiffAt I 𝓘(ℝ, E) ∞ d ((c.symm x)⁻¹ * c.symm x) := by
      rw [inv_mul_cancel]
      exact contMDiffAt_extChartAt
    have hFM : ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
        (Function.uncurry F) (x, x) := hD.comp (x, x) hprod
    have hF : ContDiffAt ℝ ∞ (Function.uncurry F) (x, x) := by
      apply ContMDiffAt.contDiffAt
      rwa [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    have hDer : ContDiffAt ℝ ∞ (fun y => fderiv ℝ (F y) y) x :=
      hF.fderiv contDiffAt_id (by simp)
    exact (alt.toContinuousLinearEquiv.contDiff.comp_contDiffAt x hDer).contDiffWithinAt
  have hEq : EqOn A (Specs.GeoEleven.Forms.coefficientsValue I maurerFormValue a) c.target := by
    intro x hx
    have hL : MDifferentiableAt I I ((c.symm x)⁻¹ * ·) (c.symm x) :=
      (contMDiff_mul_left (I := I) (n := ∞)).mdifferentiableAt (by simp)
    have hi := (hInvChart x hx).mdifferentiableAt (by simp)
    have hd : MDifferentiableAt I 𝓘(ℝ, E) d (1 : G) :=
      mdifferentiableAt_extChartAt (mem_chart_source E (1 : G))
    have hD :
        fderiv ℝ (F x) x =
          (mfderiv I I ((c.symm x)⁻¹ * ·) (c.symm x)).comp
            (mfderivWithin 𝓘(ℝ, E) I c.symm (range I) x) := by
      have hv : fderiv ℝ (F x) x = (show E →L[ℝ] E from
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F x) x) := by
        ext w
        exact (DFunLike.congr_fun (mfderiv_eq_fderiv (f := F x) (x := x)) w).symm
      rw [hv, hRange, mfderivWithin_univ]
      apply ContinuousLinearMap.ext
      intro w
      change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (d ∘ ((c.symm x)⁻¹ * ·) ∘ c.symm) x w = _
      have hChart : mfderiv I 𝓘(ℝ, E) d (1 : G) =
          ContinuousLinearMap.id ℝ (TangentSpace I (1 : G)) := mfderiv_extChartAt_self
      calc
        _ = mfderiv I 𝓘(ℝ, E) d (1 : G)
            (mfderiv 𝓘(ℝ, E) I (((c.symm x)⁻¹ * ·) ∘ c.symm) x w) :=
          mfderiv_comp_apply_of_eq x hd (hL.comp x hi) (inv_mul_cancel (c.symm x)) w
        _ = _ := by
          rw [hChart, mfderiv_comp x hL hi]
          rfl
    apply ContinuousAlternatingMap.ext
    intro v
    change fderiv ℝ (F x) x (v 0) =
      mfderiv I I ((c.symm x)⁻¹ * ·) (c.symm x)
        (mfderivWithin 𝓘(ℝ, E) I c.symm (range I) x (v 0))
    rw [hD]
    rfl
  exact ⟨c.target, A, hOpen, hz, hOn, fun _ hy => hEq hy.1, hEq hz⟩

end GeoEleven
