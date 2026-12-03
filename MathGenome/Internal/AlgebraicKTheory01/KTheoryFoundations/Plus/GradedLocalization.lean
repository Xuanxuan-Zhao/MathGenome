import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Plus.GradedLocalization
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.LinearAlgebra.Quotient.Basic

open CategoryTheory CategoryTheory.Limits

universe u v w g

namespace KTheoryFoundations.GradedLocalization

private noncomputable def project {I : Type v} {A : ModuleCat.{u} ℤ}
    {A₀ : I → ModuleCat.{u} ℤ} {leg : ∀ i, A₀ i ⟶ A}
    (h : IsColimit (Cofan.mk A leg)) (P : I → Prop) [DecidablePred P] : A ⟶ A :=
  Cofan.IsColimit.desc h (fun i => if P i then leg i else 0)

private theorem project_leg {I : Type v} {A : ModuleCat.{u} ℤ}
    {A₀ : I → ModuleCat.{u} ℤ} {leg : ∀ i, A₀ i ⟶ A}
    (h : IsColimit (Cofan.mk A leg)) (P : I → Prop) [DecidablePred P] (i : I) :
    leg i ≫ project h P = if P i then leg i else 0 :=
  Cofan.IsColimit.fac h (fun i => if P i then leg i else 0) i

/-- Every class in the degree-zero summand is represented by a stage map. -/
theorem stageSurjectivity : GradedLocalizationSpec.stageSurjectivity.{u, v, w, g} := by
  classical
  intro I K G _ A B A₀ B₀ uLeg vLeg hA hB p q r j₀ h₀ F T C J hF hT hShift hNested
    hClear hTransfer y
  obtain ⟨m, z, hz⟩ := hClear y

  let P := project hA (fun i => p i = m • r)
  let Q := project hB (fun j => q j = m • r)
  have hP (i : I) : uLeg i ≫ P = if p i = m • r then uLeg i else 0 :=
    project_leg hA _ i
  have hQ (j : K) : vLeg j ≫ Q = if q j = m • r then vLeg j else 0 :=
    project_leg hB _ j
  have hComm : P ≫ F = F ≫ Q := by
    apply Cofan.IsColimit.hom_ext hA
    intro i
    change uLeg i ≫ (P ≫ F) = uLeg i ≫ (F ≫ Q)
    obtain ⟨j, hj, f, hf⟩ := hF i
    rw [← Category.assoc, hP, ← Category.assoc, hf, Category.assoc, hQ, hj]
    by_cases hi : p i = m • r
    · simpa only [ite_eq_left hi] using hf
    · simp only [ite_eq_right hi, Limits.zero_comp, Limits.comp_zero]
  have hFixed : Q (T m (vLeg j₀ y)) = T m (vLeg j₀ y) := by
    obtain ⟨k, hk, t, ht⟩ := hShift m j₀
    have hk' : q k = m • r := by simpa only [h₀, zero_add] using hk
    have e : vLeg j₀ ≫ ModuleCat.ofHom (T m).toLinearMap ≫ Q =
        vLeg j₀ ≫ ModuleCat.ofHom (T m).toLinearMap := by
      rw [← Category.assoc, ht, Category.assoc, hQ, ite_eq_left hk']
    exact congrArg (fun f : B₀ j₀ ⟶ B => f y) e
  have hz' : F (P z) = T m (vLeg j₀ y) := by
    calc
      F (P z) = Q (F z) := congrArg (fun f : A ⟶ B => f z) hComm
      _ = T m (vLeg j₀ y) := by rw [← hz, hFixed]

  let legs : ∀ j, B₀ j ⟶ B₀ j₀ :=
    fun j => if e : j = j₀ then eqToHom (congrArg B₀ e) else 0
  let R : B ⟶ B₀ j₀ := Cofan.IsColimit.desc hB legs
  have hR : vLeg j₀ ≫ R = 𝟙 (B₀ j₀) := by
    calc
      vLeg j₀ ≫ R = legs j₀ := Cofan.IsColimit.fac hB legs j₀
      _ = 𝟙 (B₀ j₀) := by simp [legs]

  let S (n : ℕ) : Submodule ℤ (B₀ j₀) := LinearMap.range (J n).hom
  let U : Submodule ℤ (B₀ j₀) := ⨆ n, S n
  let : Module ℤ ((B₀ j₀) ⧸ U) := Submodule.Quotient.module U
  let π : B₀ j₀ ⟶ ModuleCat.of ℤ ((B₀ j₀) ⧸ U) := ModuleCat.ofHom U.mkQ
  let L : A ⟶ B₀ j₀ := P ≫ F ≫ ModuleCat.ofHom (T m).symm.toLinearMap ≫ R
  have hL : L ≫ π = 0 := by
    apply Cofan.IsColimit.hom_ext hA
    intro i
    change uLeg i ≫ (L ≫ π) = uLeg i ≫ 0
    rw [Limits.comp_zero]
    by_cases hi : p i = m • r
    · apply ModuleCat.hom_ext
      ext x
      obtain ⟨a, w, hw⟩ := hTransfer m i hi x
      have he : (T m).symm (F (uLeg i x)) = vLeg j₀ (J (m + a) w) := by
        apply (T m).injective
        rw [LinearEquiv.apply_symm_apply]
        exact (T a).injective (hw.trans (hT m a _))
      have hPx : P (uLeg i x) = uLeg i x :=
        congrArg (fun f : A₀ i ⟶ A => f x) ((hP i).trans (ite_eq_left hi))
      have hRx : R (vLeg j₀ (J (m + a) w)) = J (m + a) w :=
        congrArg (fun f : B₀ j₀ ⟶ B₀ j₀ => f (J (m + a) w)) hR
      change π (R ((T m).symm (F (P (uLeg i x))))) = 0
      rw [hPx, he, hRx]
      exact (Submodule.Quotient.mk_eq_zero U).2 (le_iSup S _ (LinearMap.mem_range_self _ w))
    · simp only [L, ← Category.assoc, hP, ite_eq_right hi, Limits.zero_comp]
  have hy : L z = y := by
    change R ((T m).symm (F (P z))) = y
    rw [hz', LinearEquiv.symm_apply_apply]
    exact congrArg (fun f : B₀ j₀ ⟶ B₀ j₀ => f y) hR
  have hyQ : π y = 0 := by
    rw [← hy]
    exact congrArg (fun f : A ⟶ ModuleCat.of ℤ ((B₀ j₀) ⧸ U) => f z) hL
  have hyU : y ∈ U := (Submodule.Quotient.mk_eq_zero U).mp hyQ
  have hyS := (Submodule.mem_iSup_of_directed S hNested.directed_le).mp hyU
  obtain ⟨n, w, hw⟩ := hyS
  exact ⟨n, w, hw⟩

end KTheoryFoundations.GradedLocalization
