import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.BolkerGeometry

noncomputable section
open scoped ContDiff
open Module
namespace JointExpansions.AN19

private abbrev Cot (k : ℕ) := E k × (E k →L[ℝ] ℝ)

private lemma cotDim (k : ℕ) : finrank ℝ (Cot k) = k + k := by
  have e := (LinearMap.toContinuousLinearMap :
    Dual ℝ (E k) ≃ₗ[ℝ] (E k →L[ℝ] ℝ)).finrank_eq
  rw [finrank_prod, ← e, Subspace.dual_finrank_eq]
  simp [E]

private def symp (k : ℕ) : Cot k →ₗ[ℝ] Dual ℝ (Cot k) where
  toFun v :=
    { toFun := fun w => v.2 w.1 - w.2 v.1
      map_add' := by intros; simp; ring
      map_smul' := by intros; simp [mul_sub] }
  map_add' := by intros; apply LinearMap.ext; intro; simp; ring
  map_smul' := by intros; apply LinearMap.ext; intro; simp [mul_sub]

private lemma symp_inj (k : ℕ) : Function.Injective (symp k) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v h
  apply Prod.ext
  · have e := DFunLike.congr_fun h (0, innerSL ℝ v.1)
    simpa [symp, real_inner_self_eq_norm_sq] using e
  · apply ContinuousLinearMap.ext
    intro x
    simpa [symp] using DFunLike.congr_fun h (x, 0)

private lemma rankBolker {l n : ℕ}
    (A : E (l+n) →ₗ[ℝ] Cot l) (B : E (l+n) →ₗ[ℝ] Cot n)
    (ha : Function.Injective A)
    (hi : ∀ v w, symp l (A v) (A w) = symp n (B v) (B w)) :
    Function.Surjective B ∧ n ≤ l ∧ finrank ℝ (LinearMap.ker B) = l - n := by
  let F := ((symp l).comp A).comp (LinearMap.ker B).subtype
  have hf : ∀ v, F v ∈ (LinearMap.range A).dualAnnihilator := by
    intro v
    apply (Submodule.mem_dualAnnihilator _).mpr
    rintro _ ⟨w,rfl⟩
    change symp l (A v.val) (A w) = 0
    rw [hi, show B v.val = 0 from v.property, map_zero, LinearMap.zero_apply]
  have inj : Function.Injective (F.codRestrict _ hf) := by
    intro v w h
    exact Subtype.ext (ha (symp_inj l (congrArg Subtype.val h)))
  have bound := LinearMap.finrank_le_finrank_of_injective inj
  have dim := Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.range A)
  have dom : finrank ℝ (E (l+n)) = l+n := by simp [E]
  rw [LinearMap.finrank_range_of_inj ha, dom, cotDim] at dim
  have rk := B.finrank_range_add_finrank_ker
  rw [dom] at rk
  have up := (LinearMap.range B).finrank_le
  rw [cotDim] at up
  refine ⟨LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq ?_), by omega, by omega⟩
  rw [cotDim]
  omega

theorem bolkerGeometry : Expected.bolkerGeometry := by
  intro l n U Y X _ _ _ hinj himm hiso D M
  have hm : M = D '' U := by
    ext ⟨c,d⟩
    constructor
    · rintro ⟨hc,hd,e⟩
      exact ⟨c,hc,Prod.ext rfl (hinj hc hd e)⟩
    · rintro ⟨a,ha,h⟩
      change (a,a) = (c,d) at h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      exact ⟨ha,ha,rfl⟩
  refine ⟨hm, contDiff_id.prodMk contDiff_id, contDiff_fst, ?_, ?_⟩
  · rw [hm, Set.image_image, Set.image_image]
  intro c hc A B
  obtain ⟨hs,hle,hk⟩ := rankBolker A.toLinearMap B.toLinearMap (himm c hc) (hiso c hc)
  refine ⟨hs,hle,hk,?_⟩
  have hd : fderiv ℝ D c = (ContinuousLinearMap.id ℝ (E (l+n))).prod
      (ContinuousLinearMap.id ℝ (E (l+n))) :=
    ((hasFDerivAt_id (𝕜 := ℝ) c).prodMk (hasFDerivAt_id c)).fderiv
  rw [hd]
  ext ⟨v,w⟩
  constructor
  · rintro ⟨a,h⟩
    change (a,a) = (v,w) at h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact rfl
  · intro h
    exact ⟨v,Prod.ext rfl (himm c hc h)⟩

end JointExpansions.AN19
