import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DGerms
import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace JointTopology.SurfaceGerm
noncomputable section
open Filter Topology ContDiff

abbrev DGerms.LocalChange : Contracts.LocalChangeType := JointTopology.SurfaceGerm.LocalChange
abbrev DGerms.RightLeft : Contracts.RightLeftType := JointTopology.SurfaceGerm.RightLeft
abbrev DGerms.IsFold : Contracts.IsFoldType := JointTopology.SurfaceGerm.IsFold
abbrev DGerms.IsCusp : Contracts.IsCuspType := JointTopology.SurfaceGerm.IsCusp
abbrev DGerms.RankOne : Contracts.RankOneType := JointTopology.SurfaceGerm.RankOne
abbrev DGerms.LocusTangent : Contracts.LocusTangentType := JointTopology.SurfaceGerm.LocusTangent
abbrev DGerms.KernelDimensions : Contracts.KernelDimensionsType := JointTopology.SurfaceGerm.KernelDimensions
abbrev DGerms.GraphMap : Contracts.GraphMapType := JointTopology.SurfaceGerm.GraphMap

private theorem vertical (D : Plane →L[ℝ] ℝ) (y : ℝ) :
    D (0,y) = y * D (0,1) := by
  simpa using D.map_smul y ((0,1) : Plane)

theorem DGerms.locus : Contracts.locus := by
  intro g z hg
  have hd : HasFDerivAt (GraphMap g)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (fderiv ℝ g z)) z :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.prodMk hg.hasFDerivAt
  unfold JointTopology.SurfaceGerm.RankOne
  rw [hd.fderiv]
  constructor
  · rintro ⟨_, ⟨x,y⟩, hn, he⟩
    change (x, fderiv ℝ g z (x,y)) = ((0,0) : Plane) at he
    obtain ⟨rfl, h⟩ := Prod.mk.inj he
    rw [vertical] at h
    exact (mul_eq_zero.mp h).resolve_left (fun hy => hn (by simp [hy]))
  · intro h
    refine ⟨?_, (0,1), by simp, Prod.ext rfl h⟩
    intro he
    have hh := congrArg (fun L : Plane →L[ℝ] Plane => (L (1,0)).1) he
    exact one_ne_zero (α := ℝ) hh

theorem localChange_of_deriv {a : Plane → Plane} {p : Plane}
    (ha : SmoothNear a p) {A : Plane ≃L[ℝ] Plane}
    (hA : HasFDerivAt a (A : Plane →L[ℝ] Plane) p) : LocalChange a p (a p) := by
  have h := ha.self_of_nhds
  let e := h.toOpenPartialHomeomorph a hA (by simp)
  have hp : p ∈ e.source := h.mem_toOpenPartialHomeomorph_source hA (by simp)
  have hq : a p ∈ e.target := e.map_source hp
  refine ⟨rfl, ha, e.symm, ?_, (e.open_source.eventually_mem hp).mono
    (fun _ hx => e.left_inv hx), (e.open_target.eventually_mem hq).mono
    (fun _ hy => e.right_inv hy)⟩
  have hi : Tendsto e.symm (𝓝 (a p)) (𝓝 p) := by
    have he : e.symm (a p) = p := e.left_inv hp
    have ht := (e.continuousAt_symm hq).tendsto
    rw [he] at ht
    exact ht
  have hD : ∀ᶠ x in 𝓝 p, ∃ B : Plane ≃L[ℝ] Plane,
      (B : Plane →L[ℝ] Plane) = fderiv ℝ a x := by
    refine (h.continuousAt_fderiv (by simp)).preimage_mem_nhds (t := Set.range ((↑) : (Plane ≃L[ℝ] Plane) → Plane →L[ℝ] Plane)) ?_
    rw [hA.fderiv]
    exact A.nhds
  filter_upwards [e.open_target.eventually_mem hq, hi.eventually ha, hi.eventually hD]
    with y hy hs hb
  obtain ⟨B,hB⟩ := hb
  apply e.contDiffAt_symm (f₀' := B) hy _ hs
  rw [hB]
  exact (hs.differentiableAt (by simp)).hasFDerivAt

private theorem completeRow (D : Plane →L[ℝ] ℝ) (hn : D ≠ 0) :
    ∃ L : Plane →L[ℝ] ℝ, ∃ A : Plane ≃L[ℝ] Plane,
      (A : Plane →L[ℝ] Plane) = D.prod L := by
  suffices ∃ L : Plane →L[ℝ] ℝ, ∀ v, D v = 0 → L v = 0 → v = 0 by
    obtain ⟨L,hL⟩ := this
    let T := D.prod L
    have hk : LinearMap.ker T.toLinearMap = ⊥ := by
      apply LinearMap.ker_eq_bot'.mpr
      intro v hv
      exact hL v (congrArg Prod.fst hv) (congrArg Prod.snd hv)
    have hr := LinearMap.range_eq_top.mpr
      (LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp hk))
    exact ⟨L, ContinuousLinearEquiv.ofBijective T hk hr, rfl⟩
  have horiz (x : ℝ) : D (x,0) = x * D (1,0) := by
    simpa using D.map_smul x ((1,0) : Plane)
  by_cases hx : D (1,0) = 0
  · have hy : D (0,1) ≠ 0 := by
      intro he
      apply hn
      apply ContinuousLinearMap.ext
      rintro ⟨x,y⟩
      change D (x,y) = 0
      have e := D.map_add (x,0) (0,y)
      rw [horiz, vertical, hx, he] at e
      simpa using e
    refine ⟨ContinuousLinearMap.fst ℝ ℝ ℝ, ?_⟩
    rintro ⟨x,y⟩ h (h' : x = 0)
    subst x
    rw [vertical] at h
    simp [(mul_eq_zero.mp h).resolve_right hy]
  · refine ⟨ContinuousLinearMap.snd ℝ ℝ ℝ, ?_⟩
    rintro ⟨x,y⟩ h (h' : y = 0)
    subst y
    rw [horiz] at h
    simp [(mul_eq_zero.mp h).resolve_right hx]

private theorem selectRow (D : Plane →L[ℝ] Plane) (hn : D ≠ 0) :
    ∃ E : Plane ≃L[ℝ] Plane,
      (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (E.toContinuousLinearMap.comp D) ≠ 0 := by
  by_cases h : (ContinuousLinearMap.fst ℝ ℝ ℝ).comp D = 0
  · refine ⟨ContinuousLinearEquiv.prodComm ℝ ℝ ℝ, fun he => hn ?_⟩
    exact ContinuousLinearMap.ext fun v => Prod.ext
      (congrArg (fun L : Plane →L[ℝ] ℝ => L v) h)
      (congrArg (fun L : Plane →L[ℝ] ℝ => L v) he)
  · exact ⟨ContinuousLinearEquiv.refl ℝ Plane, h⟩

private theorem reduceGerm (f : Plane → Plane) (p : Plane)
    (hf : SmoothNear f p) (hr : RankOne f p) :
    ∃ g : Plane → ℝ, SmoothNear g 0 ∧ g 0 = 0 ∧ RightLeft f p (GraphMap g) 0 ∧
      fderiv ℝ g 0 (0,1) = 0 := by
  obtain ⟨E,hE⟩ := selectRow _ hr.1
  obtain ⟨L,A,hA⟩ := completeRow _ hE
  let b : Plane → Plane := fun y => E y - E (f p)
  have hb : SmoothNear b (f p) :=
    Eventually.of_forall fun _ => E.contDiff.contDiffAt.sub contDiffAt_const
  have db : HasFDerivAt b E.toContinuousLinearMap (f p) :=
    E.hasFDerivAt.sub_const _
  have b0 : b (f p) = 0 := sub_self _
  let F := b ∘ f
  have F0 : F p = 0 := b0
  have hs : SmoothNear F p := by
    filter_upwards [hf, hf.self_of_nhds.continuousAt.tendsto.eventually hb] with x hx hy
    exact hy.comp x hx
  have dF : HasFDerivAt F (E.toContinuousLinearMap.comp (fderiv ℝ f p)) p :=
    db.comp p (hf.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  let a : Plane → Plane := fun x => ((F x).1, L x - L p)
  have a0 : a p = 0 := by simp [a,F0]
  have ha : SmoothNear a p := hs.mono fun x hx =>
    hx.fst.prodMk (L.contDiff.contDiffAt.sub contDiffAt_const)
  have da : HasFDerivAt a (A : Plane →L[ℝ] Plane) p := by
    rw [hA]
    exact dF.fst.prodMk (L.hasFDerivAt.sub_const _)
  have hac := localChange_of_deriv ha da
  rw [a0] at hac
  obtain ⟨u,hu,hl,_⟩ := hac.2.2
  have u0 : u 0 = p := by simpa [a0] using hl.self_of_nhds
  let g : Plane → ℝ := fun z => (F (u z)).2
  have hg : SmoothNear g 0 := by
    have ht := hu.self_of_nhds.continuousAt.tendsto
    rw [u0] at ht
    filter_upwards [hu, ht.eventually hs] with z hz hw
    exact (hw.comp z hz).snd
  have g0 : g 0 = 0 := by simp [g,u0,F0]
  have eq : F =ᶠ[𝓝 p] GraphMap g ∘ a := by
    filter_upwards [hl] with x hx
    exact Prod.ext rfl (show (F x).2 = (F (u (a x))).2 by rw [hx])
  refine ⟨g,hg,g0, ⟨a,b,hac,?_,eq⟩,?_⟩
  · have hbc := localChange_of_deriv hb db
    rwa [show GraphMap g 0 = b (f p) by simp [GraphMap,g0,b0]]
  · have dg := (hg.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    have dG : HasFDerivAt (GraphMap g)
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (fderiv ℝ g 0)) 0 :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.prodMk dg
    have dGa := dG
    rw [← a0] at dGa
    have hcomp := dF.unique ((dGa.comp p da).congr_of_eventuallyEq eq)
    obtain ⟨v,hv,hv0⟩ := hr.2
    apply (DGerms.locus g 0 dg.differentiableAt).mp
    rw [show RankOne (GraphMap g) 0 = RankOne (GraphMap g) (a p) by rw [a0]]
    unfold RankOne
    rw [dGa.fderiv]
    refine ⟨?_, A v, (map_ne_zero_iff A A.injective).mpr hv, ?_⟩
    · intro he
      exact one_ne_zero (α := ℝ)
        (congrArg (fun T : Plane →L[ℝ] Plane => (T (1,0)).1) he)
    · change (((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (fderiv ℝ g (a p))).comp
        A.toContinuousLinearMap) v = 0
      rw [← hcomp, ContinuousLinearMap.comp_apply, hv0, map_zero]

theorem DGerms.reduction : Contracts.reduction := reduceGerm
end
end JointTopology.SurfaceGerm
