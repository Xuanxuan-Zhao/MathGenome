import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D05.U344.Kernel
import MathGenome.Internal.D05.M15.WedgeSign.KernelRank

/-! R057-D05-344. The exterior kernel and its homogeneous parts. -/
namespace NotesR057.D05.U344
open Specs.D05.M15.WedgeSign.KernelRank

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

theorem quotient_map_kernel (U : Submodule K V) :
    TwoSidedIdeal.ker (ExteriorAlgebra.map U.mkQ).toRingHom = generatedIdeal U :=
  D05.M15.WedgeSign.KernelRank.quotient_map_kernel U

theorem map_kernel (f : V →ₗ[K] W) :
    TwoSidedIdeal.ker (ExteriorAlgebra.map f).toRingHom = generatedIdeal (LinearMap.ker f) := by
  let U := LinearMap.ker f
  let g : V ⧸ U →ₗ[K] W := U.liftQ f le_rfl
  have hg : LinearMap.ker g = ⊥ := U.ker_liftQ_eq_bot f le_rfl le_rfl
  have hinj := ExteriorAlgebra.map_injective_field hg
  have hfactor : (ExteriorAlgebra.map g).comp (ExteriorAlgebra.map U.mkQ) =
      ExteriorAlgebra.map f := by
    rw [ExteriorAlgebra.map_comp_map]
    rfl
  rw [← quotient_map_kernel U, ← hfactor]
  ext x
  simp only [TwoSidedIdeal.mem_ker]
  change ExteriorAlgebra.map g (ExteriorAlgebra.map U.mkQ x) = 0 ↔
    ExteriorAlgebra.map U.mkQ x = 0
  exact map_eq_zero_iff _ hinj

theorem mem_power_kernel_iff (f : V →ₗ[K] W) (p : ℕ) (x : ⋀[K]^p V) :
    x ∈ LinearMap.ker (exteriorPower.map p f) ↔
      (x : ExteriorAlgebra K V) ∈ generatedIdeal (LinearMap.ker f) := by
  rw [LinearMap.mem_ker, ← map_kernel f, TwoSidedIdeal.mem_ker]
  change exteriorPower.map p f x = 0 ↔ ExteriorAlgebra.map f x.val = 0
  rw [← exteriorPower.coe_map]
  exact Subtype.ext_iff

end NotesR057.D05.U344
