import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.FrameSumIsomorphism
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch05.MetricSplittings

noncomputable section
namespace JointTopology.Bundles.FrameSumIsomorphism
open SmoothManifolds.ModelData SmoothManifolds.BundleData SmoothFrames
variable {K : Type} [RCLike K] {n : ℕ} {X : Type} [TopologicalSpace X]
  {S : Manifold n .euclidean X} {V W R : VBundle K X}
  {A : Lift S V} {D : Lift S W} {F : Lift S R}

private theorem carries_comp {f : V.Total → R.Total} {g : R.Total → W.Total}
    (hf : Carries A F f) (hg : Carries F D g) : Carries A D (g ∘ f) := by
  unfold Carries at *
  have h := SmoothManifolds.manifoldContDiff_comp _ _ _ _
    F.B.totalManifold.smoothStructure.property.1.1 _ _ hf hg
  have he : D.total.symm ∘ (g ∘ f) ∘ A.total =
      (D.total.symm ∘ g ∘ F.total) ∘ F.total.symm ∘ f ∘ A.total := by
    funext z
    simp only [Function.comp_apply, Homeomorph.apply_symm_apply]
  rw [he]
  exact h

private theorem carries_cont {f : V.Total → W.Total} (hf : Carries A D f) :
    Continuous f := by
  have h : Continuous (D.total.symm ∘ f ∘ A.total) :=
    continuous_iff_continuousAt.mpr fun z => (hf z).1
  apply (D.total.continuous.comp (h.comp A.total.symm.continuous)).congr
  intro z
  simp only [Function.comp_apply, Homeomorph.apply_symm_apply]

private theorem transport (A : Lift S V) (D : Lift S W) (f : ∀ x, V.E x → W.E x) :
    Carries A D (fun z => ⟨z.1,f z.1 z.2⟩) ↔
    IsSmooth A.B.totalManifold D.B.totalManifold
      (fun z => ⟨z.1,(D.e z.1).symm (f z.1 (A.e z.1 z.2))⟩) := by
  unfold Carries
  apply iff_of_eq
  congr 1
  funext z
  cases z
  apply D.total.injective
  simp only [Function.comp_apply]
  rw [Homeomorph.apply_symm_apply, A.over, D.over, AddEquiv.apply_symm_apply]

private theorem real_smul (A : Lift S V) (x : X) (c : ℝ) (v : A.E x) :
    A.e x (c • v) = algebraMap ℝ K c • A.e x v := by
  obtain ⟨i,hi⟩ := A.B.covers x
  obtain ⟨a,ha⟩ := A.adapted i x hi
  apply a.injective
  rw [map_smul a, ha, ha, algebraMap_smul]
  exact map_smul ((A.B.fiberCoordinates i x hi).trans A.model) c v

private def conjugate (A : Lift S V) (D : Lift S W)
    (e : ∀ x, V.E x ≃ₗ[K] W.E x) (x : X) : A.E x ≃ₗ[ℝ] D.E x :=
  { ((A.e x).trans (e x).toAddEquiv).trans (D.e x).symm with
    map_smul' := by
      intro c v
      change (D.e x).symm (e x (A.e x (c • v))) =
        c • (D.e x).symm (e x (A.e x v))
      apply (D.e x).injective
      rw [real_smul D, real_smul A, map_smul, AddEquiv.apply_symm_apply,
        AddEquiv.apply_symm_apply] }

private theorem inverse (e : ∀ x, V.E x ≃ₗ[K] W.E x)
    (h : Carries A D (fun z => ⟨z.1,e z.1 z.2⟩)) :
    Carries D A (fun z => ⟨z.1,(e z.1).symm z.2⟩) := by
  apply (transport D A (fun x => (e x).symm)).mpr
  exact SmoothManifolds.MetricSplittings.inverse_smooth A.B D.B (conjugate A D e)
    ((transport A D (fun x => e x)).mp h)

private theorem addition (f g : ∀ x, V.E x → W.E x)
    (hf : Carries A D (fun z => ⟨z.1,f z.1 z.2⟩))
    (hg : Carries A D (fun z => ⟨z.1,g z.1 z.2⟩)) :
    Carries A D (fun z => ⟨z.1,f z.1 z.2 + g z.1 z.2⟩) := by
  have h := (transport A D f).mp hf
  have k := (transport A D g).mp hg
  apply (transport A D (fun x v => f x v + g x v)).mpr
  intro z
  obtain ⟨i,hi⟩ := D.B.covers z.1
  have a := (SmoothManifolds.Frames.trivializationCoordinates_smoothAt D.B i _ hi).comp
    D.B.totalManifold.smoothStructure.property.1.1 (h z)
  have b := (SmoothManifolds.Frames.trivializationCoordinates_smoothAt D.B i _ hi).comp
    D.B.totalManifold.smoothStructure.property.1.1 (k z)
  have s := (a.prod b).postcomp (contDiff_fst.add contDiff_snd)
  apply SmoothManifolds.Frames.smoothAt_from_trivialization D.B
    A.B.totalManifold.smoothStructure.property.1 i hi (A.B.projection_smooth z) s (fun _ => rfl)
  have ho : IsOpen (D.B.baseSet i) :=
    D.B.trivialization_baseSet i ▸ (D.B.trivialization i).open_baseSet
  filter_upwards [(A.B.projection_smooth z).1.preimage_mem_nhds (ho.mem_nhds hi)] with y hy
  simp only [map_add]
  exact (D.B.fiberCoordinates i y.1 hy).map_add _ _

theorem result : statement := by
  intro K _ n X _ S V R W A F D U hU i j hi hj hb
  let e : ∀ x, (V.sum R).E x ≃ₗ[K] W.E x :=
    fun x => LinearEquiv.ofBijective ((i x).coprod (j x)) (hb x)
  have h : Carries U D (fun z => ⟨z.1,e z.1 z.2⟩) :=
    addition (A := U) (D := D) (fun x v => i x v.1) (fun x v => j x v.2)
      (carries_comp hU.1 hi) (carries_comp hU.2 hj)
  have k := inverse e h
  exact ⟨⟨e, carries_cont h, carries_cont k⟩, h, k, fun _ _ _ => rfl⟩

end JointTopology.Bundles.FrameSumIsomorphism
