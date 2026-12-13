import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.AffineQuotientCohomology
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineAcyclicity
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineModuleOperations
import Mathlib.Algebra.Homology.HomologySequence

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open SchemeFoundations
universe u
noncomputable section
namespace GeoVolumeTwo.AffineQuotientCohomology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {R : CommRingCat.{u}}

theorem qcExtension {S : ShortComplex (Spec R).Modules} (h : S.ShortExact)
    [S.X₁.IsQuasicoherent] [S.X₃.IsQuasicoherent] : S.X₂.IsQuasicoherent := by
  let U : (Spec R).Opens := ⊤
  let F := DerivedSchemeSections.sections U
  have hv := AffineAcyclicity.affineAcyclicity (Spec R) S.X₁ 1 (by decide)
  obtain ⟨_, he⟩ := DerivedSchemeSections.cohomologyLongExact.1 U
  have hq : Epi ((Specs.SchemeFoundations.DerivedSchemeSections.cohomologyValue U 0).map S.g) :=
    (he.exact₃ h 0).exact.epi_f (hv.eq_of_tgt _ _)
  obtain ⟨e, _⟩ := DerivedSchemeSections.degreeZero.1 U
  have hg : Epi (F.map S.g) := epi_of_epi_fac (e.hom.naturality S.g).symm
  have hf := h.mono_f
  have hs : (S.map F).ShortExact := ShortComplex.ShortExact.mk'
    (h.exact.map_of_mono_of_preservesKernel F hf inferInstance)
    (show Mono (F.map S.f) by infer_instance) hg
  let G := ModuleCat.restrictScalars (Scheme.ΓSpecIso R).inv.hom
  obtain ⟨hl, hc⟩ := DerivedFormalization.AffineModuleSheaves.tilde_exact R
  have ht := (hs.map_of_exact G).map_of_exact (tilde.functor R)
  let φ : ((S.map F).map G).map (tilde.functor R) ⟶ S :=
    ShortComplex.homMk S.X₁.fromTildeΓ S.X₂.fromTildeΓ S.X₃.fromTildeΓ
      (Scheme.Modules.fromTildeΓNatTrans.naturality S.f).symm
      (Scheme.Modules.fromTildeΓNatTrans.naturality S.g).symm
  apply (isQuasicoherent_iff_isIso_fromTildeΓ _).mpr
  exact ShortComplex.isIso₂_of_shortExact_of_isIso₁₃' φ ht h
    (show IsIso S.X₁.fromTildeΓ by infer_instance)
    (show IsIso S.X₃.fromTildeΓ by infer_instance)

open Specs.SchemeFoundations.AffineModuleOperations (QC inclusion)

theorem qcKernelCokernel {M N : (Spec R).Modules} (f : M ⟶ N)
    (hM : M.IsQuasicoherent) (hN : N.IsQuasicoherent) :
    (kernel f).IsQuasicoherent ∧ (cokernel f).IsQuasicoherent := by
  obtain ⟨hl, hc⟩ := (AffineModuleOperations.affine_exact R).2.2.2.2.2.2
  let A : QC R := ⟨M, hM⟩
  let B : QC R := ⟨N, hN⟩
  let g : A ⟶ B := ObjectProperty.homMk f
  let P := SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf
  let e : (kernel g).obj ≅ kernel f := PreservesKernel.iso (inclusion R) g
  let d : (cokernel g).obj ≅ cokernel f := PreservesCokernel.iso (inclusion R) g
  exact ⟨P.prop_of_iso e (kernel g).property, P.prop_of_iso d (cokernel g).property⟩

/-- Cut a five-term exact sequence at its central object. -/
theorem cutExact {C : Type (u+1)} [Category.{u} C] [Abelian C]
    {A B D E F : C} {a : A ⟶ B} {b : B ⟶ D} {c : D ⟶ E} {d : E ⟶ F}
    {ab : a ≫ b = 0} {bc : b ≫ c = 0} {cd : c ≫ d = 0}
    (h₁ : (ShortComplex.mk a b ab).Exact)
    (h₂ : (ShortComplex.mk b c bc).Exact)
    (h₃ : (ShortComplex.mk c d cd).Exact) :
    ∃ w : cokernel.desc a b ab ≫ kernel.lift d c cd = 0,
      (ShortComplex.mk _ _ w).ShortExact := by
  let i := cokernel.desc a b ab
  let p := kernel.lift d c cd
  have ic : i ≫ c = 0 := by
    apply (cancel_epi (cokernel.π a)).mp
    simp [i, bc]
  have ip : i ≫ p = 0 := by
    apply (cancel_mono (kernel.ι d)).mp
    simp [p, ic]
  let T := ShortComplex.mk i c ic
  let U := ShortComplex.mk i p ip
  let φ : ShortComplex.mk b c bc ⟶ T :=
    ShortComplex.homMk (cokernel.π a) (𝟙 D) (𝟙 E) (by simp [T, i]) (by simp [T])
  let ψ : U ⟶ T :=
    ShortComplex.homMk (𝟙 _) (𝟙 D) (kernel.ι d) (by simp [U, T]) (by simp [U, T, p])
  have : Epi φ.τ₁ := inferInstanceAs (Epi (cokernel.π a))
  have : IsIso φ.τ₂ := inferInstanceAs (IsIso (𝟙 D))
  have : Mono φ.τ₃ := inferInstanceAs (Mono (𝟙 E))
  have : Epi ψ.τ₁ := inferInstanceAs (Epi (𝟙 (cokernel a)))
  have : IsIso ψ.τ₂ := inferInstanceAs (IsIso (𝟙 D))
  have : Mono ψ.τ₃ := inferInstanceAs (Mono (kernel.ι d))
  have ht : T.Exact := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mp h₂
  have hu : U.Exact := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono ψ).mpr ht
  exact ⟨ip, ShortComplex.ShortExact.mk' hu h₁.mono_cokernelDesc h₃.epi_kernelLift⟩

theorem propagate : Specs.GeoVolumeTwo.AffineQuotientCohomology.propagate.{u} := by
  rintro R A D ⟨f, g, w, h⟩ hA n
  obtain ⟨z, hz⟩ := cutExact (h.homology_exact₂ n)
    (h.homology_exact₃ n (n+1) rfl) (h.homology_exact₁ n (n+1) rfl)
  have hl := (qcKernelCokernel (HomologicalComplex.homologyMap f n) (hA n) (hA n)).2
  have hr := (qcKernelCokernel (HomologicalComplex.homologyMap f (n+1))
    (hA (n+1)) (hA (n+1))).1
  exact qcExtension hz

end GeoVolumeTwo.AffineQuotientCohomology
