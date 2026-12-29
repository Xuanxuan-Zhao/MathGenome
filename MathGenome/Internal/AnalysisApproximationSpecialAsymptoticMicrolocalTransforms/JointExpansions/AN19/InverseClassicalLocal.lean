import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.InverseClassicalLocal
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C01_04
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.KernelLimit
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.InverseTensorTests

open TopologicalSpace Topology Filter
namespace JointExpansions.AN19.InverseClassicalLocal
open AmplitudeReduction CompactSymbolTransform

variable {n : ℕ} {m : ℝ} {a : Sym n}

private theorem onOpen (V : Opens (E n)) (ha : IsSymbol Set.univ m a) :
    IsSymbol V m a :=
  ⟨V.isOpen, ha.2.1.mono (Set.prod_mono (Set.subset_univ _) le_rfl),
    fun K _ => ha.2.2 K (Set.subset_univ _)⟩

private theorem classicalOn (V : Opens (E n)) (ha : ClassicalSymbol Set.univ m a) :
    ClassicalSymbol V m a := by
  obtain ⟨χ,b,hs,hχ,hb,hr⟩ := ha
  refine ⟨χ,b,onOpen V hs,hχ,fun j => ?_,fun N h => onOpen V (hr N h)⟩
  exact ⟨fun x _ => (hb j).1 x trivial,
    (hb j).2.mono (Set.prod_mono (Set.subset_univ _) le_rfl)⟩

theorem left : Expected.left := by
  intro n m O W M L x P hx hML hP hL
  obtain ⟨hWO,hML⟩ := hML
  obtain ⟨X,q,hX,_,hq,he,hcl⟩ :=
    localization hP.1 {x} (Set.singleton_subset_iff.mpr hx) isCompact_singleton
  have near : {z : E n × E n | ∀ ξ, q (z.1,z.2,ξ) = P (z.1,z.2,ξ)} ∈ 𝓝 (x,x) :=
    nhds_le_nhdsSet (x := (x,x)) (s := ({x} : Set (E n)) ×ˢ ({x} : Set (E n))) ⟨rfl,rfl⟩ he
  obtain ⟨S,T,hS,hxS,hT,hxT,hST⟩ := mem_nhds_prod_iff'.mp near
  let V : Opens (E n) := ⟨(W : Set _) ∩ (S ∩ T), W.isOpen.inter (hS.inter hT)⟩
  have hv : V ≤ W := fun _ h => h.1
  have hs := onOpen V (reduction hX hX hq).2.2.1
  refine ⟨V,⟨hx,hxS,hxT⟩,hv,symbol q,?_,classicalOn V
    (AmplitudeReduction.classical hX hX hq (hcl hP))⟩
  let D : Kernel V := L.comp (TestFunction.monoCLM ℂ)
  have restrictD (φ : KernelTest V) : D φ = L (extendKernelTest hv φ) := by
    have hd : kernelDomain V ≤ kernelDomain W := Set.prod_mono hv hv
    apply congrArg L
    apply DFunLike.ext'
    change ⇑(TestFunction.monoCLM ℂ φ : KernelTest W) = ⇑(extendKernelTest hv φ)
    rw [TestFunction.monoCLM_apply, ite_eq_left ⟨le_rfl,hd⟩]
    rfl
  have hD : IsAmplitudeKernel P D := by
    intro χ hχ φ
    rw [restrictD]
    exact hL χ hχ (extendKernelTest hv φ)
  obtain ⟨A,hA,_⟩ := KernelLimit.distributionLimit (KernelLimit.leftAmplitude hs)
  have eq : D = A := by
    apply InverseTensorTests.ext
    intro u v
    rw [KernelLimit.agreement hs hA u v]
    apply localized_action hD hX hX hq
    intro y hy z hz
    exact hST (a := (y,z)) ⟨(v.tsupport_subset hy).2.1,(u.tsupport_subset hz).2.2⟩
  refine ⟨D,⟨hv.trans hWO,fun φ => (hML (extendKernelTest hv φ)).trans
    (restrictD φ).symm⟩,hs,A,hA,?_⟩
  rw [eq,sub_self]
  exact ⟨fun _ => 0,contDiffOn_const,fun φ => by simp [kernelPairing]⟩

end JointExpansions.AN19.InverseClassicalLocal
