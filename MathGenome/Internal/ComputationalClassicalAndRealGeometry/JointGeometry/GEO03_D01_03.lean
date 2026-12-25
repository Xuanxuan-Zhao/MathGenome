import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_D01_03
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_MatchVector
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace JointGeometry.GEO03

section

open QuadraticMap

local notation "B" => QuadraticMap.associated

variable {U V W : Type*}
  [AddCommGroup U] [Module ℚ U]
  [AddCommGroup V] [Module ℚ V]
  [AddCommGroup W] [Module ℚ W]

private abbrev perpendicular (Q : QuadraticForm ℚ W) (w : W) : Submodule ℚ W :=
  LinearMap.BilinForm.orthogonal (B Q) (ℚ ∙ w)

private theorem mem_perpendicular (Q : QuadraticForm ℚ W) (w x : W) :
    x ∈ perpendicular Q w ↔ B Q w x = 0 := by
  change x ∈ LinearMap.BilinForm.orthogonal (B Q) (ℚ ∙ w) ↔ _
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  constructor
  · exact fun h => h w (Submodule.mem_span_singleton_self w)
  · intro h y hy
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
    simp [h]

private theorem perpendicular_nondegenerate (Q : QuadraticForm ℚ W) (w : W)
    (hQ : Q.Nondegenerate) (hw : Q w ≠ 0) :
    (Q.restrict (perpendicular Q w)).Nondegenerate := by
  apply nondegenerate_associated_iff.mp
  have hB : (B Q).Nondegenerate := nondegenerate_associated_iff.mpr hQ
  have hs : (B Q).IsRefl := (QuadraticForm.associated_isSymm ℚ Q).isRefl
  have hd : B Q w w ≠ 0 := by rwa [associated_eq_self_apply ℚ Q w]
  exact LinearMap.BilinForm.restrict_nondegenerate_orthogonal_spanSingleton (B Q) hB hs hd

private theorem exists_nonisotropic (Q : QuadraticForm ℚ W) (hQ : Q.Nondegenerate)
    [Nontrivial W] : ∃ w, Q w ≠ 0 := by
  by_contra! h
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  have hw' : w ∈ Q.radical := by
    rw [mem_radical_iff']
    exact ⟨h w, fun x => (h (w + x)).trans (h x).symm⟩
  exact hw (by simpa [hQ.radical_eq_bot] using hw')

private theorem map_associated (QU : QuadraticForm ℚ U) (QV : QuadraticForm ℚ V)
    (e : QU.IsometryEquiv QV) (x y : U) :
    B QV (e x) (e y) = B QU x y := by
  simp only [associated_apply, ← map_add, e.map_app]

private theorem associated_prod_inr (QU : QuadraticForm ℚ U) (QW : QuadraticForm ℚ W)
    (w : W) (x : U × W) : B (QU.prod QW) (0, w) x = B QW w x.2 := by
  simp

/-- An isometry matching the two copies of a vector restricts to an isometry
of the orthogonal complements of those vectors. -/
private theorem restrict_matched_vector
    (QU : QuadraticForm ℚ U) (QV : QuadraticForm ℚ V) (QW : QuadraticForm ℚ W) (w : W)
    (e : (QU.prod QW).IsometryEquiv (QV.prod QW)) (he : e (0, w) = (0, w)) :
    (QU.prod (QW.restrict (perpendicular QW w))).Equivalent
      (QV.prod (QW.restrict (perpendicular QW w))) := by
  let K := perpendicular QW w
  have hpair (x : U × W) : B QW w (e x).2 = B QW w x.2 := by
    simpa only [he, associated_prod_inr] using
      map_associated (QU.prod QW) (QV.prod QW) e (0, w) x
  let iU : U × K →ₗ[ℚ] U × W := LinearMap.id.prodMap K.subtype
  let iV : V × K →ₗ[ℚ] V × W := LinearMap.id.prodMap K.subtype
  have hiU : Function.Injective iU := fun _ _ h =>
    Prod.ext (show _ from congrArg (fun z : _ × W => z.1) h)
      (Subtype.ext (show _ from congrArg (fun z : _ × W => z.2) h))
  have hiV : Function.Injective iV := fun _ _ h =>
    Prod.ext (show _ from congrArg (fun z : _ × W => z.1) h)
      (Subtype.ext (show _ from congrArg (fun z : _ × W => z.2) h))
  have hmem (x : U × K) : (e (iU x)).2 ∈ K := by
    rw [mem_perpendicular, hpair]
    exact (mem_perpendicular QW w _).mp x.2.property
  let f : U × K →ₗ[ℚ] V × K :=
    { toFun := fun x => ((e (iU x)).1, ⟨(e (iU x)).2, hmem x⟩)
      map_add' := fun x y => by
        apply hiV
        change e (iU (x + y)) = e (iU x) + e (iU y)
        rw [map_add, map_add]
      map_smul' := fun a x => by
        apply hiV
        change e (iU (a • x)) = a • e (iU x)
        rw [map_smul, map_smul] }
  have hf (x : U × K) : iV (f x) = e (iU x) := rfl
  have hbij : Function.Bijective f := by
    constructor
    · intro x y h
      apply hiU
      apply e.toLinearEquiv.injective
      change e (iU x) = e (iU y)
      rw [← hf, ← hf, h]
    · intro y
      let x := e.symm (iV y)
      have hx : e x = iV y := e.toLinearEquiv.apply_symm_apply _
      have hxK : x.2 ∈ K := by
        rw [mem_perpendicular, ← hpair, hx]
        exact (mem_perpendicular QW w _).mp y.2.property
      refine ⟨(x.1, ⟨x.2, hxK⟩), hiV ?_⟩
      rw [hf]
      exact hx
  refine ⟨{ __ := LinearEquiv.ofBijective f hbij, map_app' := ?_ }⟩
  intro x
  change (QV.prod QW) (iV (f x)) = (QU.prod QW) (iU x)
  rw [hf, e.map_app]

private def drop_subsingleton (QU : QuadraticForm ℚ U) (QW : QuadraticForm ℚ W)
    [Subsingleton W] : (QU.prod QW).IsometryEquiv QU := by
  letI : Unique W := uniqueOfSubsingleton 0
  refine { __ := LinearEquiv.prodUnique, map_app' := fun x => ?_ }
  change QU x.1 = QU x.1 + QW x.2
  rw [Subsingleton.elim x.2 0, map_zero, add_zero]

private theorem cancel_by_finrank (QU : QuadraticForm ℚ U) (QV : QuadraticForm ℚ V)
    (n : ℕ) :
    ∀ {W : Type u} [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W]
      (QW : QuadraticForm ℚ W), Module.finrank ℚ W = n → QW.Nondegenerate →
        (QU.prod QW).Equivalent (QV.prod QW) → QU.Equivalent QV := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W _ _ _ QW hn hQW h
    obtain ⟨e⟩ := h
    rcases subsingleton_or_nontrivial W with hW | hW
    · exact ⟨((drop_subsingleton QU QW).symm.trans e).trans (drop_subsingleton QV QW)⟩
    · obtain ⟨w, hw⟩ := exists_nonisotropic QW hQW
      have heval : (QV.prod QW) (e (0, w)) = (QV.prod QW) (0, w) := by
        rw [e.map_app]
        simp
      have hval : (QV.prod QW) (e (0, w)) ≠ 0 := by
        simpa [e.map_app] using hw
      obtain ⟨s, hs⟩ := exists_isometry_apply (QV.prod QW) (e (0, w)) (0, w) heval hval
      have hl : (e.trans s) (0, w) = (0, w) := hs
      have hk : perpendicular QW w ≠ ⊤ := by
        intro hk
        have hm : w ∈ perpendicular QW w := hk ▸ Submodule.mem_top
        exact hw (by simpa only [associated_eq_self_apply ℚ QW] using
          (mem_perpendicular QW w w).mp hm)
      have hlt : Module.finrank ℚ (perpendicular QW w) < n :=
        hn ▸ Submodule.finrank_lt hk
      exact ih _ hlt _ rfl (perpendicular_nondegenerate QW w hQW hw)
        (restrict_matched_vector QU QV QW w (e.trans s) hl)

end

/-- A finite-dimensional nondegenerate rational quadratic summand cancels
from an isometry of orthogonal sums. -/
theorem cancel_orthogonal_summand
    {U V W : Type*}
    [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U]
    [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W]
    (QU : QuadraticForm ℚ U) (QV : QuadraticForm ℚ V) (QW : QuadraticForm ℚ W)
    (_hQU : QU.Nondegenerate) (_hQV : QV.Nondegenerate) (hQW : QW.Nondegenerate)
    (h : (QU.prod QW).Equivalent (QV.prod QW)) : QU.Equivalent QV :=
  cancel_by_finrank QU QV (Module.finrank ℚ W) QW rfl hQW h

end JointGeometry.GEO03
