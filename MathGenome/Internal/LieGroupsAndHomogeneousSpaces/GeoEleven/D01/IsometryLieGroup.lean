import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.IsometryLieGroup
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.IsometrySmoothAction
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.LocalInverse

open scoped ContDiff Manifold Bundle Topology
open Set Filter
open Specs.GeoEleven.FrameCharts Specs.GeoEleven.IsometryFrames
open Specs.GeoEleven.IsometryLieGroup

namespace GeoEleven

noncomputable section

private theorem smoothInversionOfMultiplication
    {A G : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace A G] [IsManifold 𝓘(ℝ, A) ∞ G]
    (hmul : ContMDiff (𝓘(ℝ, A).prod 𝓘(ℝ, A)) 𝓘(ℝ, A) ∞ (fun p : G × G => p.1 * p.2)) :
    ContMDiff 𝓘(ℝ, A) 𝓘(ℝ, A) ∞ (fun x : G => x⁻¹) := by
  let I := 𝓘(ℝ, A)
  let J := I.prod I
  let m : G × G → G := fun p => p.1 * p.2
  let F : G × G → G × G := fun p => (p.1, m p)
  let p : G × G := (1, 1)
  have hp : F p = p := by simp [F, p, m]
  have hF : ContMDiff J J ∞ F := contMDiff_fst.prodMk hmul
  have hm : MDifferentiableAt J I m p := hmul.contMDiffAt.mdifferentiableAt (by simp)
  have dm (v : TangentSpace J p) : mfderiv J I m p v = v.1 + v.2 := by
    have hleft : (fun z => m (z, p.2)) = id := by ext z; simp [m, p]
    have hright : (fun z => m (p.1, z)) = id := by ext z; simp [m, p]
    rw [mfderiv_prod_eq_add_apply hm, hleft, hright]
    simp only [mfderiv_id]
    rfl
  have dF (v : TangentSpace J p) : mfderiv J J F p v = (v.1, v.1 + v.2) := by
    have hprod := mfderiv_prodMk (mdifferentiableAt_fst (I := I) (I' := I) (x := p)) hm
    have hpair : mfderiv J J F p v =
        ((mfderiv J I Prod.fst p v, mfderiv J I m p v) : TangentSpace J (F p)) :=
      congrArg (fun L => L v) hprod
    have hfst : mfderiv J I Prod.fst p v = v.1 :=
      congrArg (fun L => L v) (mfderiv_fst (I := I) (I' := I) (x := p))
    exact hpair.trans (Prod.ext hfst (dm v))
  have hbij : Function.Bijective (mfderiv J J F p) := by
    constructor
    · intro a b hab
      have hpair : ((a.1, a.1 + a.2) : A × A) = (b.1, b.1 + b.2) :=
        (dF a).symm.trans (hab.trans (dF b))
      have h₁ := congrArg Prod.fst hpair
      have h₂ := congrArg Prod.snd hpair
      exact Prod.ext h₁ (add_left_cancel (h₁ ▸ h₂))
    · intro b
      let a : TangentSpace J p := (b.1, b.2 - b.1)
      refine ⟨a, (dF a).trans ?_⟩
      exact Prod.ext rfl (by change b.1 + (b.2 - b.1) = b.2; simp)
  let : ChartedSpace (A × A) (G × G) :=
    inferInstanceAs (ChartedSpace (ModelProd A A) (G × G))
  have hmodel : 𝓘(ℝ, A × A) = J := modelWithCornersSelf_prod
  let : IsManifold 𝓘(ℝ, A × A) ∞ (G × G) := by
    rw [hmodel]
    exact IsManifold.prod (I := I) (I' := I) G G
  have hF' : ContMDiff 𝓘(ℝ, A × A) 𝓘(ℝ, A × A) ∞ F := by
    rw [hmodel]
    exact hF
  have hb' : Function.Bijective (mfderiv 𝓘(ℝ, A × A) 𝓘(ℝ, A × A) F p) := by
    rw [hmodel]
    exact hbij
  obtain ⟨hlocal, _⟩ := localInverse (E := A × A) (F := A × A) (f := F) (x := p) hF' hb'
  have hlocalSmooth : ContMDiffAt J J ∞ hlocal.localInverse p := by
    simpa only [hmodel, hp] using hlocal.contMDiffAt_localInverse
  let s : G → G × G := fun x => (x, 1)
  have hs : ContMDiff I J ∞ s := contMDiff_id.prodMk contMDiff_const
  have hi : ContMDiffAt I I ∞ (Prod.snd ∘ hlocal.localInverse ∘ s) 1 := by
    have hSnd : ContMDiff J I ∞ (Prod.snd : G × G → G) := contMDiff_snd
    have hInvS : ContMDiffAt I J ∞ (hlocal.localInverse ∘ s) 1 :=
      hlocalSmooth.comp (f := s) 1 hs.contMDiffAt
    exact hSnd.contMDiffAt.comp 1 hInvS
  have hInvOne : ContMDiffAt I I ∞ (fun x : G => x⁻¹) 1 := by
    apply hi.congr_of_eventuallyEq
    have hmem := hlocal.localInverse_mem_source
    rw [hp] at hmem
    have hsource : hlocal.localInverse.source ∈ 𝓝 (s 1) :=
      hlocal.localInverse_open_source.mem_nhds hmem
    filter_upwards [hs.continuous.continuousAt.preimage_mem_nhds hsource] with x hx
    have he := hlocal.localInverse_right_inv hx
    change ((hlocal.localInverse (s x)).1,
      (hlocal.localInverse (s x)).1 * (hlocal.localInverse (s x)).2) = (x, 1) at he
    have hfst := congrArg Prod.fst he
    have hsnd := congrArg Prod.snd he
    change (hlocal.localInverse (s x)).1 = x at hfst
    change (hlocal.localInverse (s x)).1 * (hlocal.localInverse (s x)).2 = 1 at hsnd
    rw [hfst] at hsnd
    exact (eq_inv_of_mul_eq_one_right hsnd).symm
  intro a
  let L : G → G := fun x => a⁻¹ * x
  let R : G → G := fun x => x * a⁻¹
  have hL : ContMDiff I I ∞ L := hmul.comp (contMDiff_const.prodMk contMDiff_id)
  have hR : ContMDiff I I ∞ R := hmul.comp (contMDiff_id.prodMk contMDiff_const)
  have ha : L a = 1 := inv_mul_cancel a
  have hiL : ContMDiffAt I I ∞ (fun x : G => x⁻¹) (L a) := ha ▸ hInvOne
  have hcomp := hR.contMDiffAt.comp a (hiL.comp a hL.contMDiffAt)
  simpa [Function.comp_def, L, R] using hcomp

/-- The compact-open group atlas transported from a base frame is a Lie
group atlas, with smooth evaluation in the same structure. -/
theorem isometryLieGroupFromFrame : isometryLieGroupFromFrameType := by
  intro E M _ _ _ _ _ _ _ _ _ g hg h u Iso O
  obtain ⟨A, B, orbitCharts, groupCharts, ops, hslice, hO, hIso, hT, hSecond,
    hone, hmul, hinv, hj, hEval, hMul⟩ := isometrySmoothAction g hg (h := h) u
  letI := groupCharts
  letI := ops
  let := hIso
  let := hT
  let := hSecond
  let := (FrameCharts.frameGeometry h).2.2.2
  let : FiniteDimensional ℝ A := inferInstance
  have hLie : LieGroup 𝓘(ℝ, A) ∞ Iso :=
    { contMDiff_mul := hMul
      contMDiff_inv := smoothInversionOfMultiplication hMul }
  exact ⟨A, B, orbitCharts, groupCharts, ops, inferInstance,
    hslice, hO, hIso, hT, hSecond, hone, hmul, hinv, hj, hEval, hLie⟩

/-- The full smooth Riemannian isometry group is a finite-dimensional real
Lie group in the compact-open topology, acting smoothly by evaluation. -/
theorem isometryLieGroup : isometryLieGroupType := by
  intro E M _ _ _ _ _ _ _ _ _ g hg Iso
  let h : IsOpen (frameSet E M) := FrameCharts.frameSet_isOpen
  let x : M := Classical.choice (inferInstance : Nonempty M)
  let e : E ≃L[ℝ] TangentSpace 𝓘(ℝ, E) x := ContinuousLinearEquiv.refl ℝ E
  let u : frameOpen h := ⟨⟨x, e.toContinuousLinearMap⟩, ⟨e, rfl⟩⟩
  obtain ⟨A, _, _, charts, ops, hA, _, _, hm, hT, hSecond,
    hone, hmul, hinv, _, hEval, hLie⟩ := isometryLieGroupFromFrame g hg (h := h) u
  exact ⟨A, charts, ops, hA, hm, hT, hSecond, hone, hmul, hinv, hLie, hEval⟩

end

end GeoEleven
