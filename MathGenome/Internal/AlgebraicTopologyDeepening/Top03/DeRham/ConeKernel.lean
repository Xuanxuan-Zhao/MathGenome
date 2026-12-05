import MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.DeRham.ConeKernel
import MathGenome.Internal.AlgebraicTopologyDeepening.Top03.DeRham.ExactComparison
import Mathlib.Algebra.Homology.Homotopy

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace Top03.DeRham

universe u

variable {C D C' D' : RealCochain.{u}}

/-- The inclusion of the cochain kernel as the first coordinate of the relative cone. -/
noncomputable abbrev kernelToRelativeCone (r : C ⟶ D) : kernel r ⟶ relativeCone r :=
  ConeKernelSpec.kernelToRelativeCone r

@[simp]
theorem kernelToRelativeCone_f_apply (r : C ⟶ D) (q : ℤ) (x : (kernel r).X q) :
    (kernelToRelativeCone r).f q x = ((kernel.ι r).f q x, 0) :=
  rfl

/-- The kernel inclusion commutes with the maps induced by a commuting square. -/
theorem kernelToRelativeCone_natural (r : C ⟶ D) (r' : C' ⟶ D')
    (f : C ⟶ C') (g : D ⟶ D') (h : r ≫ g = f ≫ r') :
    kernel.map r r' f g h ≫ kernelToRelativeCone r' =
      kernelToRelativeCone r ≫ relativeConeMap r r' f g h := by
  ext q x
  have hi := congrArg (fun m : (kernel r).X q ⟶ C'.X q => m x)
    (congr_hom (kernel.lift_ι r' (kernel.ι r ≫ f) (by simp [← h])) q)
  change (kernel.ι r').f q ((kernel.map r r' f g h).f q x) =
    f.f q ((kernel.ι r).f q x) at hi
  simp only [comp_f, ModuleCat.comp_apply, kernelToRelativeCone_f_apply,
    relativeConeMap_f_apply, map_zero, hi]
  rfl

private noncomputable def relativeConeQuotient (r : C ⟶ D) :
    relativeCone r ⟶ relativeCone (𝟙 D) :=
  relativeConeMap r (𝟙 D) r (𝟙 D) rfl

private theorem relativeConeQuotient_f_apply (r : C ⟶ D) (q : ℤ)
    (x : ExactComparisonSpec.coneDegree C D q) :
    (relativeConeQuotient r).f q x = (r.f q x.1, x.2) :=
  rfl

private noncomputable def kernelConeSequence (r : C ⟶ D) : ShortComplex RealCochain.{u} :=
  ShortComplex.mk (kernelToRelativeCone r) (relativeConeQuotient r) (by
    ext q x
    have hr := congrArg (fun m : (kernel r).X q ⟶ D.X q => m x)
      (congr_hom (kernel.condition r) q)
    change r.f q ((kernel.ι r).f q x) = 0 at hr
    change (relativeConeQuotient r).f q ((kernel.ι r).f q x, 0) = (0, 0)
    rw [relativeConeQuotient_f_apply, hr])

private theorem kernelConeSequence_shortExact (r : C ⟶ D)
    (hr : ∀ q : ℤ, Function.Surjective (r.f q)) : (kernelConeSequence r).ShortExact := by
  apply shortExact_of_degreewise_shortExact
  intro q
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · rw [ShortComplex.moduleCat_exact_iff]
    rintro ⟨c, b⟩ (hb : (r.f q c, b) = (0, 0))
    have hc : r.f q c = 0 := congrArg Prod.fst hb
    have hb₀ : b = 0 := congrArg Prod.snd hb
    subst b
    let E := eval (ModuleCat.{u} ℝ) (ComplexShape.up ℤ) q
    let e := PreservesKernel.iso E r ≪≫ ModuleCat.kernelIsoKer (r.f q)
    have hι : e.inv ≫ (kernel.ι r).f q = ModuleCat.ofHom (r.f q).hom.ker.subtype := by
      change (ModuleCat.kernelIsoKer (r.f q)).inv ≫ (PreservesKernel.iso E r).inv ≫
        E.map (kernel.ι r) = _
      rw [PreservesKernel.iso_inv_ι]
      exact ModuleCat.kernelIsoKer_inv_kernel_ι _
    let x : (r.f q).hom.ker := ⟨c, hc⟩
    refine ⟨e.inv x, ?_⟩
    have hx := congrArg (fun m : ModuleCat.of ℝ (r.f q).hom.ker ⟶ C.X q => m x) hι
    change (kernel.ι r).f q (e.inv x) = c at hx
    change ((kernel.ι r).f q (e.inv x), 0) = (c, 0)
    rw [hx]
  · rw [ModuleCat.mono_iff_injective]
    intro x y hxy
    apply (ModuleCat.mono_iff_injective ((kernel.ι r).f q)).mp inferInstance
    exact congrArg Prod.fst hxy
  · rw [ModuleCat.epi_iff_surjective]
    rintro ⟨a, b⟩
    obtain ⟨c, hc⟩ := hr q a
    refine ⟨(c, b), ?_⟩
    change (r.f q c, b) = (a, b)
    rw [hc]

open ExactComparisonSpec (degreeCast coneDegree)

private theorem relativeConeId_d_apply (D : RealCochain.{u}) {i j : ℤ}
    (h : (ComplexShape.up ℤ).Rel i j) (x : coneDegree D D i) :
    (relativeCone (𝟙 D)).d i j x =
      (D.d i j x.1, degreeCast D (show i = j + (-1) by
        change i + 1 = j at h
        omega) x.1 - D.d (i + (-1)) (j + (-1)) x.2) := by
  change i + 1 = j at h
  subst j
  exact relativeCone_d_apply (𝟙 D) i x

/-- In the relative cone of the identity, the contraction sends `(a, b)` to `(b, 0)`. -/
private noncomputable def relativeConeIdContraction (D : RealCochain.{u}) (i j : ℤ) :
    coneDegree D D i ⟶ coneDegree D D j :=
  if h : i + (-1) = j then
    ModuleCat.ofHom ((LinearMap.inl ℝ _ _).comp
      ((degreeCast D h).hom.comp (LinearMap.snd ℝ _ _)))
  else 0

private theorem relativeConeIdContraction_apply (D : RealCochain.{u}) {i j : ℤ}
    (h : i + (-1) = j) (x : coneDegree D D i) :
    relativeConeIdContraction D i j x = (degreeCast D h x.2, 0) := by
  rw [relativeConeIdContraction, dite_eq_left h]
  rfl

private theorem degreeCast_cancel (D : RealCochain.{u}) {i j : ℤ}
    (h : i = j) (x : D.X i) :
    degreeCast D h.symm (degreeCast D h x) = x := by
  subst j
  rfl

private theorem degreeCast_d (D : RealCochain.{u}) {i j k : ℤ}
    (h : j = k) (x : D.X i) :
    degreeCast D h (D.d i j x) = D.d i k x := by
  subst k
  rfl

private noncomputable def relativeConeIdHomotopy (D : RealCochain.{u}) :
    Homotopy (𝟙 (relativeCone (𝟙 D))) 0 where
  hom := relativeConeIdContraction D
  zero i j h := dite_eq_right (by
    change j + 1 ≠ i at h
    omega)
  comm q := by
    have hs : (ComplexShape.up ℤ).Rel q (q + 1) := rfl
    have hp : (ComplexShape.up ℤ).Rel (q + (-1)) q := by
      change q + (-1) + 1 = q
      omega
    erw [dNext_eq _ hs, prevD_eq _ hp]
    simp only [id_f, zero_f, add_zero]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change x = @Add.add ↑(coneDegree D D q) _
      (relativeConeIdContraction D (q + 1) q ((relativeCone (𝟙 D)).d q (q + 1) x))
      ((relativeCone (𝟙 D)).d (q + (-1)) q (relativeConeIdContraction D q (q + (-1)) x))
    erw [relativeConeIdContraction_apply D (show q + 1 + (-1) = q by omega),
      relativeConeId_d_apply D hs, relativeConeIdContraction_apply D rfl,
      relativeConeId_d_apply D hp]
    rcases x with ⟨a, b⟩
    change (a, b) =
      (degreeCast D (show q + 1 + (-1) = q by omega)
        (degreeCast D (show q = q + 1 + (-1) by omega) a -
          D.d (q + (-1)) (q + 1 + (-1)) b), 0) +
      (D.d (q + (-1)) q b, b - D.d (q + (-1) + (-1)) (q + (-1)) 0)
    simp [map_sub, degreeCast_cancel, degreeCast_d]

private theorem relativeConeId_homology_isZero (D : RealCochain.{u}) (q : ℤ) :
    IsZero ((relativeCone (𝟙 D)).homology q) := by
  rw [IsZero.iff_id_eq_zero]
  simpa only [homologyMap_id, homologyMap_zero] using
    (relativeConeIdHomotopy D).homologyMap_eq q

/-- A degreewise surjective map has a quasi-isomorphic kernel inclusion into its relative cone. -/
theorem quasiIso_kernelToRelativeCone (r : C ⟶ D)
    (hr : ∀ q : ℤ, Function.Surjective (r.f q)) : QuasiIso (kernelToRelativeCone r) := by
  let S := kernelConeSequence r
  have hS : S.ShortExact := kernelConeSequence_shortExact r hr
  rw [quasiIso_iff]
  intro q
  rw [quasiIsoAt_iff_isIso_homologyMap]
  change IsIso (homologyMap S.f q)
  have hp : (ComplexShape.up ℤ).Rel (q + (-1)) q := by
    change q + (-1) + 1 = q
    omega
  have hz (i : ℤ) : IsZero (S.X₃.homology i) := relativeConeId_homology_isZero D i
  have hmono : Mono (homologyMap S.f q) :=
    (hS.homology_exact₁ (q + (-1)) q hp).mono_g ((hz _).eq_zero_of_src _)
  have hepi : Epi (homologyMap S.f q) :=
    (hS.homology_exact₂ q).epi_f ((hz _).eq_zero_of_tgt _)
  exact isIso_of_mono_of_epi _

end Top03.DeRham
