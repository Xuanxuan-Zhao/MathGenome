import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.OddCylinderChart

noncomputable section
open scoped Manifold ContDiff unitInterval Topology
open Set Filter
namespace IndexGeometry.TOP08.OddCylinderChart
open OddCylinderChartSpec
variable {r : ℕ}
set_option maxHeartbeats 1200000

private lemma round (S : MiddleSpec.Sphere (r+2)) :
    ∃ e : X r ≃ₜ S.P, ∀ p : S.P, (e.symm p).val =
      (EuclideanSpace.equiv (Fin (r+3)) ℝ).symm (S.e p) := by
  let L := (EuclideanSpace.equiv (Fin (r+3)) ℝ).symm
  have mem (v : Fin (r+3) → ℝ) : L v ∈ P202.Cellular.Sphere (r+3) ↔ v ∈ range S.e := by
    rw [S.image, mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      EuclideanSpace.real_norm_sq_eq, one_pow]
    simp only [mem_ofPred_eq, sq]
    rfl
  let g : S.P → X r := fun p => ⟨L (S.e p), (mem _).mpr ⟨p,rfl⟩⟩
  have bij : Function.Bijective g := by
    constructor
    · exact fun _ _ h => S.smooth.2.1.injective (L.injective (congrArg Subtype.val h))
    · intro x
      obtain ⟨p,hp⟩ := (mem (L.symm x.val)).mp (by rw [L.apply_symm_apply]; exact x.property)
      exact ⟨p, Subtype.ext (show L (S.e p) = x.val by rw [hp,L.apply_symm_apply])⟩
  let : CompactSpace S.P := S.closed.1
  have c : Continuous (Equiv.ofBijective g bij) :=
    (L.continuous.comp S.smooth.2.1.continuous).subtype_mk _
  exact ⟨c.homeoOfEquivCompactToT2.symm, fun _ => rfl⟩

private def time : OpenPartialHomeomorph I ℝ where
  toFun t := 2*t.val - 3/2
  invFun u := projIcc 0 1 zero_le_one (u/2 + 3/4)
  source := Subtype.val ⁻¹' Ioo (0 : ℝ) 1
  target := (fun u : ℝ => u/2 + 3/4) ⁻¹' Ioo 0 1
  map_source' t ht := by
    change (2*t.val - 3/2)/2 + 3/4 ∈ Ioo (0 : ℝ) 1
    ring_nf
    exact ht
  map_target' u hu := by
    change u/2 + 3/4 ∈ Ioo (0 : ℝ) 1 at hu
    rw [projIcc_of_mem _ (Ioo_subset_Icc_self hu)]
    exact hu
  left_inv' t _ := by
    rw [show (2*t.val - 3/2)/2 + 3/4 = t.val by ring, projIcc_of_mem _ t.property]
  right_inv' u hu := by
    change u/2 + 3/4 ∈ Ioo (0 : ℝ) 1 at hu
    rw [projIcc_of_mem _ (Ioo_subset_Icc_self hu)]
    dsimp
    ring
  open_source := isOpen_Ioo.preimage continuous_subtype_val
  open_target := isOpen_Ioo.preimage (by fun_prop)
  continuousOn_toFun := by fun_prop
  continuousOn_invFun := by fun_prop

private lemma spatial (S : MiddleSpec.Sphere (r+2))
    (a : PartialDiffeomorph 𝓘(ℝ,D r) S.P.model (D r) S.P ∞) (ha : 0 ∈ a.source) :
    let g := (EuclideanSpace.equiv (Fin (r+3)) ℝ).symm ∘ S.e ∘ a
    ContDiffAt ℝ 1 g 0 ∧ Function.Injective (fderiv ℝ g 0) := by
  let L := (EuclideanSpace.equiv (Fin (r+3)) ℝ).symm
  have c : ContDiffAt ℝ ∞ (S.e ∘ a) 0 :=
    contMDiffAt_iff_contDiffAt.mp ((S.smooth.1 _).comp 0
      (a.isLocalDiffeomorphAt _ _ _ ha).contMDiffAt)
  have j : Function.Injective
      (mfderiv 𝓘(ℝ,D r) 𝓘(ℝ,Fin (r+3) → ℝ) (S.e ∘ a) 0) := by
    rw [mfderiv_comp 0 ((S.smooth.1 _).mdifferentiableAt (by simp))
      (a.mdifferentiableAt (by simp) ha)]
    exact (S.smooth.2.2 _).comp
      ((a.isLocalDiffeomorphAt _ _ _ ha).mfderivToContinuousLinearEquiv (by simp)).injective
  rw [mfderiv_eq_fderiv] at j
  refine ⟨L.contDiff.contDiffAt.comp 0 (c.of_le (by simp)), ?_⟩
  change Function.Injective (fderiv ℝ (L ∘ S.e ∘ a) 0)
  rw [(L.hasFDerivAt.comp 0 (c.differentiableAt (by simp)).hasFDerivAt).fderiv]
  exact L.injective.comp j

private lemma productChart (A : F r ≃L[ℝ] (ℝ × D r)) (g : D r → F r)
    (cg : ContDiffAt ℝ 1 g 0) (jg : Function.Injective (fderiv ℝ g 0)) :
    let f := Prod.map (fun u : ℝ => u/2 + 3/4) g ∘ A
    ContDiffAt ℝ 1 f 0 ∧ Function.Injective (fderiv ℝ f 0) := by
  let b : ℝ → ℝ := fun u => u/2 + 3/4
  have cb : ContDiffAt ℝ 1 b 0 := by unfold b; fun_prop
  have db : HasDerivAt b (1/2) 0 := ((hasDerivAt_id' (0 : ℝ)).div_const 2).add_const _
  have hb : Function.Injective (fderiv ℝ b 0) := by
    rw [db.hasFDerivAt.fderiv]
    intro x y h
    change x • (1/2 : ℝ) = y • (1/2 : ℝ) at h
    simp only [smul_eq_mul] at h
    linarith
  have c : ContDiffAt ℝ 1 (Prod.map b g) (A 0) := by
    rw [map_zero]
    exact cb.prodMap cg
  have d : HasFDerivAt (Prod.map b g) ((fderiv ℝ b 0).prodMap (fderiv ℝ g 0)) (A 0) := by
    rw [map_zero]
    exact HasFDerivAt.prodMap (p := (0 : ℝ × D r))
      (cb.differentiableAt (by simp)).hasFDerivAt (cg.differentiableAt (by simp)).hasFDerivAt
  refine ⟨c.comp 0 A.contDiff.contDiffAt, ?_⟩
  change Function.Injective (fderiv ℝ (Prod.map b g ∘ A) 0)
  rw [(d.comp 0 A.hasFDerivAt).fderiv]
  intro x y h
  exact A.injective (Prod.ext (hb (congrArg Prod.fst h)) (jg (congrArg Prod.snd h)))

theorem centered : OddCylinderChartSpec.centered := by
  intro r _ S a ha
  obtain ⟨e,he⟩ := round S
  let A : F r ≃L[ℝ] (ℝ × D r) := ContinuousLinearEquiv.ofFinrankEq (by
    simp [F,D,Module.finrank_prod]
    omega)
  let b := e.toOpenPartialHomeomorph.trans a.symm.toOpenPartialHomeomorph
  let d := (time.prod b).trans A.symm.toHomeomorph.toOpenPartialHomeomorph
  refine ⟨e,A,d,?_⟩
  intro z i emb
  have hi : i ∈ d.source := by
    refine ⟨⟨?_,⟨Set.mem_univ _,?_⟩⟩,Set.mem_univ _⟩
    · change (3/4 : ℝ) ∈ Ioo 0 1
      constructor <;> norm_num
    · change e (e.symm (a 0)) ∈ a.target
      rw [e.apply_symm_apply]
      exact a.map_source ha
  have coords (y : M r) : d y = A.symm (2*y.1.val - 3/2,a.symm (e y.2)) := rfl
  refine ⟨hi,?_,?_⟩
  · rw [coords]
    change A.symm (2*(3/4) - 3/2,a.symm (e (e.symm (a 0)))) = 0
    rw [e.apply_symm_apply,show a.symm (a 0) = 0 from a.left_inv ha,show (2*(3/4)-3/2 : ℝ) = 0 by norm_num]
    exact map_zero A.symm
  let g := (EuclideanSpace.equiv (Fin (r+3)) ℝ).symm ∘ S.e ∘ a
  have loc : emb ∘ d.symm =ᶠ[𝓝 0] Prod.map (fun u : ℝ => u/2 + 3/4) g ∘ A := by
    have n : ∀ᶠ x in 𝓝 (0 : F r), (A x).1/2 + 3/4 ∈ Ioo (0 : ℝ) 1 :=
      (show Continuous (fun x => (A x).1/2 + 3/4) by fun_prop).continuousAt.eventually
        (isOpen_Ioo.eventually_mem (by simp; norm_num))
    filter_upwards [n] with x hx
    change ((projIcc 0 1 zero_le_one ((A x).1/2 + 3/4)).val,
      (e.symm (a (A x).2)).val) = ((A x).1/2 + 3/4,g (A x).2)
    rw [projIcc_of_mem _ (Ioo_subset_Icc_self hx),he]
    rfl
  obtain ⟨cg,jg⟩ := spatial S a ha
  obtain ⟨c,j⟩ := productChart A g cg jg
  refine ⟨c.congr_of_eventuallyEq loc, by rw [loc.fderiv_eq]; exact j, ?_⟩
  filter_upwards [d.open_source.eventually_mem hi] with y hy
  refine ⟨?_,hy.1.2.2⟩
  rw [coords,A.apply_symm_apply]
  apply Prod.ext
  · simp only [Prod.fst_add]
    ring
  · simp

end IndexGeometry.TOP08.OddCylinderChart
