import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BOddRing
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BOrientedOddStep
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C2_16
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BLerayLocal
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Cohomology.Pairs
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Logic.Equiv.Fin.Rotate

noncomputable section
open CategoryTheory P202Specs.CupProduct P202Specs.CohomologyPairs
namespace JointTopology.OrientedRings
open Bundles.Frames Specs.Geo0702.Core.Principal
open SphereRank Characteristic OddRing
attribute [-instance] AddCommGroup.toIntModule
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option linter.style.haveILetI false

section Variables
variable {K A : Type} [CommRing K] [Ring A] [Algebra K A]

theorem joinVariables {n : ℕ} (p : ℕ → A → Prop)
    (D : Polynomial (MvPolynomial (Fin n) K) ≃ₐ[K] A)
    (h : ∀ i : Fin n, p (i.val+1) (D (Polynomial.C (MvPolynomial.X i))))
    (last : p (n+1) (D Polynomial.X)) :
    ∃ E : MvPolynomial (Fin (n+1)) K ≃ₐ[K] A, ∀ i, p (i.val+1) (E (MvPolynomial.X i)) := by
  refine ⟨(MvPolynomial.renameEquiv K (finRotate (n+1))).trans
    ((MvPolynomial.finSuccEquiv K n).trans D), ?_⟩
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa only [AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply,
      MvPolynomial.rename_X, finRotate_last, MvPolynomial.finSuccEquiv_X_zero,
      Fin.val_last] using last
  · have rot : finRotate (n+1) j.castSucc = j.succ := finRotate_of_lt j.isLt
    simpa only [AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply,
      MvPolynomial.rename_X, rot, MvPolynomial.finSuccEquiv_X_succ,
      Fin.val_castSucc] using h j
end Variables

lemma detOne (g : GeneralLinear ℝ 1) (h : LinearEquiv.det g = 1) : g = 1 := by
  have hv := congrArg (fun u : ℝˣ => (u : ℝ)) h
  change ↑(LinearEquiv.det g) = (1 : ℝ) at hv
  rw [LinearEquiv.coe_det, ← LinearMap.det_toMatrix', Matrix.det_fin_one,
    LinearMap.toMatrix'_apply] at hv
  ext v i
  have e : v = v 0 • (Pi.single (0 : Fin 1) (1 : ℝ) : Fin 1 → ℝ) := by
    funext j
    rw [Subsingleton.elim j 0]
    simp
  change g.toLinearMap v i = v i
  rw [Subsingleton.elim i 0,e,map_smul,Pi.smul_apply,hv]
  simp

lemma trivialBase {X P G : Type} [TopologicalSpace X] [TopologicalSpace P]
    [ContractibleSpace P] [Group G] [TopologicalSpace G] [Subsingleton G]
    (B : PrincipalBundle G X P) : ContractibleSpace X := by
  have inj : Function.Injective B.proj := by
    intro p q e
    obtain ⟨c,_,h⟩ := B.covers (B.proj p)
    let a : B.proj ⁻¹' c.baseSet := ⟨p,h⟩
    let b : B.proj ⁻¹' c.baseSet := ⟨q,show B.proj q ∈ c.baseSet from e ▸ h⟩
    have eq : a = b := c.trivialization.injective (Prod.ext
      (Subtype.ext ((c.over_base a).trans (e.trans (c.over_base b).symm))) (Subsingleton.elim _ _))
    exact congrArg Subtype.val eq
  have surj : Function.Surjective B.proj := by
    intro x
    obtain ⟨c,_,h⟩ := B.covers x
    exact ⟨_,c.section_proj ⟨x,h⟩⟩
  let e := Equiv.ofBijective B.proj ⟨inj,surj⟩
  have cont : Continuous e.symm := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    obtain ⟨c,_,h⟩ := B.covers x
    have eq : Set.domRestrict c.baseSet e.symm = c.section := by
      funext y
      apply inj
      exact (e.apply_symm_apply y.val).trans (c.section_proj y).symm
    apply ContinuousWithinAt.continuousAt _ (c.isOpen_baseSet.mem_nhds h)
    apply (continuousOn_iff_continuous_domRestrict.mpr ?_) x h
    rw [eq]
    exact continuous_subtype_val.comp (c.trivialization.symm.continuous.comp
      (continuous_id.prodMk continuous_const))
  exact (show P ≃ₜ X from ⟨e,B.continuous_proj,cont⟩).symm.contractibleSpace

variable {K : Type} [CommRing K] (ν : NaturalCohomologyRing.{0,0} K)

lemma groundRing (Y : TopCat.{0}) [ContractibleSpace Y]
    (ev : ∀ x : Y, ∃ f : H K Y 0 →ₗ[K] K,
      letI := (ν.ring Y).gradedRing
      f GradedMonoid.GOne.one = 1 ∧ ∀ a : HStar K Y,
        ν.pullback (TopCat.ofHom (ContinuousMap.const Y x)) a = f (a 0) • (1 : HStar K Y)) :
    letI := (ν.ring Y).gradedRing
    letI := (ν.ring Y).algebra
    Nonempty (MvPolynomial (Fin 0) K ≃ₐ[K] HStar K Y) := by
  letI := (ν.ring Y).gradedRing
  letI := (ν.ring Y).algebra
  obtain ⟨x,⟨h⟩⟩ := id_nullhomotopic Y
  obtain ⟨f,hf,hc⟩ := ev x
  let g : Y ⟶ Y := TopCat.ofHom (ContinuousMap.const Y x)
  have fixed (a : HStar K Y) : ν.pullback g a = a := by
    induction a using DirectSum.induction_on with
    | zero => simp
    | add a b ha hb => rw [map_add,ha,hb]
    | of n a =>
      have he := (P202.CohomologyPairs.homotopy_invariant K K).1
        (show TopCat.Homotopy g (𝟙 Y) from h.symm) n
      rw [ν.pullback_homogeneous,hPullback,he,op_id]
      erw [(ordinaryCohomologyFunctor K K (n : ℤ)).map_id (Opposite.op Y)]
      rfl
  have eval (k : K) : f ((algebraMap K (HStar K Y) k) 0) = k := by
    rw [Algebra.algebraMap_eq_smul_one, DirectSum.one_def, ← DirectSum.of_smul,
      DirectSum.of_eq_same,map_smul,hf,smul_eq_mul,mul_one]
  refine ⟨(MvPolynomial.isEmptyAlgEquiv K (Fin 0)).trans
    (AlgEquiv.ofBijective (Algebra.ofId K (HStar K Y)) ⟨?_,?_⟩)⟩
  · exact (show Function.LeftInverse (fun a : HStar K Y => f (a 0))
      (Algebra.ofId K (HStar K Y)) from eval).injective
  · intro a
    refine ⟨f (a 0),?_⟩
    change algebraMap K (HStar K Y) _ = _
    rw [Algebra.algebraMap_eq_smul_one, ← hc]
    exact fixed a

variable (μ : NaturalCohomologyRing.{0,0} ℤ)

lemma rankOne : Odd μ ν 0 := by
  intro Y P _ _ _ _ U M C
  have one (g : SO 1) : g = 1 :=
    Subtype.ext (Subtype.ext (detOne g.val.val g.property))
  letI : Subsingleton (SO 1) := ⟨fun g h => (one g).trans (one h).symm⟩
  letI : ContractibleSpace Y := trivialBase M.B
  have ev (x : TopCat.of Y) :
      ∃ f : H K (TopCat.of Y) 0 →ₗ[K] K,
        letI := (ν.ring (TopCat.of Y)).gradedRing
        f GradedMonoid.GOne.one = 1 ∧ ∀ a : HStar K (TopCat.of Y),
          ν.pullback (TopCat.ofHom (ContinuousMap.const Y x)) a =
            f (a 0) • (1 : HStar K (TopCat.of Y)) := by
    let s := BLerayLocal.cs (U := TopCat.of Y) x 0
    refine ⟨BLerayLocal.atZero s,BLerayLocal.zero_one ν s,fun a => ?_⟩
    have e : BLerayLocal.pt s = x := by
      unfold BLerayLocal.pt
      simp [s,BLerayLocal.cs]
    have ht := BLerayLocal.pullConst ν s (TopCat.of Y) a
    rw [e] at ht
    exact ht
  obtain ⟨D⟩ := groundRing ν (TopCat.of Y) ev
  exact ⟨D,fun i => Fin.elim0 i⟩

lemma oddStep (step : OddRing.stepType)
    (hK : IsUnit (2 : K)) (n : ℕ) (prev : Even μ ν (n+1)) : Odd μ ν (n+1) := by
  intro Y P _ _ _ _ U M C
  letI := (ν.ring (TopCat.of Y)).gradedRing
  letI := (ν.ring (TopCat.of Y)).algebra
  obtain ⟨D,_,lo,hi,_⟩ := step hK μ ν (n+1) (by omega) U M C (by
    intro _ W N
    obtain ⟨B⟩ := Characteristic.complexificationExists W.V
    exact ⟨B,prev W N B⟩)
  exact joinVariables (IsP μ C) D lo hi

theorem oddBaseAndStep_conditional (step : OddRing.stepType) : oddBaseAndStepType := by
  intro R _ hK u v
  exact ⟨rankOne v u, oddStep v u step hK⟩

end JointTopology.OrientedRings

theorem _root_.«JointTopology».«OrientedRings».«oddBaseAndStep» : _root_.«JointTopology».«OrientedRings».«oddBaseAndStepType» :=
  @_root_.«JointTopology».«OrientedRings».«oddBaseAndStep_conditional» (@_root_.«JointTopology».«OddRing».«step»)
