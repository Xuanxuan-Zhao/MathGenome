import MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.DeRham.ExactComparison

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace Top03.DeRham.ConeKernelSpec

universe u

variable {C D : RealCochain.{u}}

/-- The map from the cochain kernel into the relative cone, with zero second coordinate. -/
noncomputable def kernelToRelativeCone (r : C ⟶ D) :
    kernel r ⟶ ExactComparisonSpec.relativeCone r :=
  CochainComplex.ofHom
    (fun q => ModuleCat.ofHom ((LinearMap.inl ℝ _ _).comp ((kernel.ι r).f q).hom))
    (by
      intro q
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      have hr := congrArg (fun m : (kernel r).X q ⟶ D.X q => m x)
        (congr_hom (kernel.condition r) q)
      change r.f q ((kernel.ι r).f q x) = 0 at hr
      have hd := congrArg (fun m : (kernel r).X q ⟶ C.X (q + 1) => m x)
        ((kernel.ι r).comm q (q + 1))
      change C.d q (q + 1) ((kernel.ι r).f q x) =
        (kernel.ι r).f (q + 1) ((kernel r).d q (q + 1) x) at hd
      simp only [ExactComparisonSpec.relativeCone, CochainComplex.of_d]
      change (C.d q (q + 1) ((kernel.ι r).f q x),
        ExactComparisonSpec.degreeCast D (show q = q + 1 + (-1) by omega)
          (r.f q ((kernel.ι r).f q x)) - D.d (q + (-1)) (q + 1 + (-1)) 0) =
        ((kernel.ι r).f (q + 1) ((kernel r).d q (q + 1) x), 0)
      simp [hr, hd])

def KernelToRelativeConeType :=
  ∀ {C D : RealCochain.{u}} (r : C ⟶ D),
    kernel r ⟶ ExactComparisonSpec.relativeCone r

def kernelToRelativeCone_f_apply : Prop :=
  ∀ {C D : RealCochain.{u}} (r : C ⟶ D) (q : ℤ) (x : (kernel r).X q),
    (kernelToRelativeCone r).f q x = ((kernel.ι r).f q x, 0)

def kernelToRelativeCone_natural : Prop :=
  ∀ {C D C' D' : RealCochain.{u}} (r : C ⟶ D) (r' : C' ⟶ D')
    (f : C ⟶ C') (g : D ⟶ D') (h : r ≫ g = f ≫ r'),
    kernel.map r r' f g h ≫ kernelToRelativeCone r' =
      kernelToRelativeCone r ≫ ExactComparisonSpec.relativeConeMap r r' f g h

def quasiIso_kernelToRelativeCone : Prop :=
  ∀ {C D : RealCochain.{u}} (r : C ⟶ D),
    (∀ q : ℤ, Function.Surjective (r.f q)) → QuasiIso (kernelToRelativeCone r)

end Top03.DeRham.ConeKernelSpec
