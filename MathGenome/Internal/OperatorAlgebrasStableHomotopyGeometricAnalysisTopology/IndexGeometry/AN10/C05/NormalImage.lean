import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.C05.NormalImage
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.NormalKernel
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.NormalMap
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C05.Kaplansky
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C05.Predual
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C02.Homomorphisms
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Module.WeakDual

noncomputable section
namespace IndexGeometry.AN10.C05
open IndexGeometry.AN10.Star Filter Topology
open scoped InnerProductSpace ComplexOrder CStarAlgebra
open private closedNorm from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.PositiveLift
open private imageNet from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.NormalMap
universe u v w
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {M : StarSubalgebra ℂ (Operator H)} {N : StarSubalgebra ℂ (Operator K)}
set_option maxHeartbeats 1000000

private lemma isoMono (hM : isVonNeumann H M) (e : M ≃⋆ₐ[ℂ] N)
    {x y : M} (h : x.val ≤ y.val) : (e x).val ≤ (e y).val := by
  let : IsClosed (M : Set (Operator H)) := closedNorm M hM
  let : CStarAlgebra M := {}
  obtain ⟨b,hb⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
    (show 0 ≤ y - x from sub_nonneg.mpr h)
  have he := congrArg e hb
  rw [map_sub, map_mul, map_star] at he
  apply sub_nonneg.mp
  change 0 ≤ (e y - e x).val
  rw [he]
  exact star_mul_self_nonneg (e b).val

private lemma isoNormalOne (hM : isVonNeumann H M) (hN : isVonNeumann K N)
    (e : M ≃⋆ₐ[ℂ] N) : isNormal H K M N e.toAlgEquiv.toLinearEquiv.toLinearMap := by
  let : IsClosed (M : Set (Operator H)) := closedNorm M hM
  let : CStarAlgebra M := {}
  let : IsClosed (N : Set (Operator K)) := closedNorm N hN
  let : CStarAlgebra N := {}
  let f : M →L[ℂ] N := ⟨e.toAlgEquiv.toLinearEquiv.toLinearMap,
    show Continuous e.toStarAlgHom by fun_prop⟩
  have hp (x : M) (hx : 0 ≤ x.val) : 0 ≤ (f x).val := by
    have ht := isoMono hM e (x := 0) (y := x) hx
    rw [map_zero] at ht
    exact ht
  suffices hs : Spec.mapPreservesSuprema.{u,v,u} f from
    (normalMap.{u,v,u} H K M N hM hN f hp).mpr ⟨hs,hs⟩
  intro ι _ _ _ A ha hm hb a hl
  obtain ⟨hx,hy,hb'⟩ := imageNet hp ha hm hb
  obtain ⟨T,hT,_,ht,_⟩ := MonotoneNets.vonNeumannSupremum K N hN ι
    (fun i => (f (A i)).val) (fun i => (f (A i)).property) hx hy hb'
  have hu : a.val ≤ (e.symm ⟨T,hT⟩).val := by
    apply hl.2
    rintro _ ⟨i,rfl⟩
    have h := isoMono hN e.symm (x := e (A i)) (y := ⟨T,hT⟩) (ht.1 ⟨i,rfl⟩)
    rwa [e.symm_apply_apply] at h
  have hv := isoMono hM e hu
  rw [e.apply_symm_apply] at hv
  have he : (f a).val = T := le_antisymm hv (ht.2 (by
    rintro _ ⟨i,rfl⟩
    exact isoMono hM e (x := A i) (y := a) (hl.1 ⟨i,rfl⟩)))
  rw [he]
  exact ht

theorem normalIso : Spec.normalIso.{u,v} := by
  intro H _ _ _ K _ _ _ M N hM hN e
  exact ⟨isoNormalOne hM hN e, isoNormalOne hN hM e.symm⟩

private lemma dualBall {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (D : E ≃ₗᵢ[ℂ] (F →L[ℂ] ℂ)) (r : ℝ) :
    @IsCompact E (.induced (fun x q => D x q) Pi.topologicalSpace) {x | ‖x‖ ≤ r} := by
  let g : WeakDual ℂ F → E := fun y => D.symm (WeakDual.toStrongDual y)
  have he : {x : E | ‖x‖ ≤ r} = g '' (WeakDual.toStrongDual ⁻¹'
      Metric.closedBall (0 : StrongDual ℂ F) r) := by
    ext x
    constructor
    · intro hx
      refine ⟨StrongDual.toWeakDual (D x), ?_, D.symm_apply_apply x⟩
      change D x ∈ Metric.closedBall (0 : F →L[ℂ] ℂ) r
      simpa [Metric.mem_closedBall] using (show ‖x‖ ≤ r from hx)
    · rintro ⟨y,hy,rfl⟩
      change WeakDual.toStrongDual y ∈ Metric.closedBall (0 : F →L[ℂ] ℂ) r at hy
      change ‖D.symm (WeakDual.toStrongDual y)‖ ≤ r
      simpa [Metric.mem_closedBall] using hy
  rw [he]
  let : TopologicalSpace E := .induced (fun x q => D x q) Pi.topologicalSpace
  apply (WeakDual.isCompact_closedBall (0 : StrongDual ℂ F) r).image
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro q
  change Continuous fun y : WeakDual ℂ F => D (D.symm (WeakDual.toStrongDual y)) q
  simp only [LinearIsometryEquiv.apply_symm_apply]
  exact WeakDual.eval_continuous q

private lemma uwHausdorff (K : Type v) [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] : @T2Space _ (ultraweak K) := by
  let c := fun (T : Operator K) (p : Vectors K × Vectors K) =>
    ∑' j, ⟪p.2 j, T (p.1 j)⟫_ℂ
  let : TopologicalSpace (Operator K) := ultraweak K
  suffices h : IsEmbedding c from h.t2Space
  refine ⟨⟨rfl⟩, ?_⟩
  intro A B h
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℂ
  intro y
  have he (T : Operator K) : c T (lp.single 2 0 x, lp.single 2 0 y) = ⟪y, T x⟫_ℂ := by
    unfold c
    rw [tsum_eq_single 0]
    · simp
    · intro j hj
      simp [lp.single_apply, Pi.single_eq_of_ne hj]
  rw [← he A, ← he B, h]

private lemma compactImage (hM : isVonNeumann H M) (π : M →⋆ₐ[ℂ] Operator K)
    (hn : @Continuous M (Operator K) (.induced Subtype.val (ultraweak H)) (ultraweak K) π)
    (r : ℝ) : @IsClosed _ (ultraweak K) (π '' {x | ‖x‖ ≤ r}) := by
  obtain ⟨P,_,_,_,_,⟨D,_,_,_,_,ht⟩,_⟩ := concretePredual H M hM
  have hc : @IsCompact M (.induced Subtype.val (ultraweak H)) {x | ‖x‖ ≤ r} := by
    rw [ht]
    exact dualBall D r
  let : TopologicalSpace M := .induced Subtype.val (ultraweak H)
  let : TopologicalSpace (Operator K) := ultraweak K
  let : T2Space (Operator K) := uwHausdorff K
  exact (hc.image hn).isClosed

open private approxFilter from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C05.Kaplansky
open private both strong weak from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C05.BoundedTopologies

private lemma closedLimit {X : Type*} {t : TopologicalSpace X} {s : Set X} {x : X}
    {l : Filter X} [l.NeBot] (hs : @IsClosed X t s) (ht : Tendsto id l (@nhds X t x))
    (hm : ∀ᶠ y in l, y ∈ s) : x ∈ s := hs.mem_of_tendsto ht hm

private lemma vonNeumannOfBall (A : StarSubalgebra ℂ (Operator K))
    (hA : IsClosed (A : Set (Operator K))) (S : Set (Operator K))
    (hs : @IsClosed _ (ultraweak K) S) (hsub : S ⊆ A)
    (hball : ∀ y ∈ A, ‖y‖ ≤ 1 → y ∈ S) : isVonNeumann K A := by
  let B := Set.centralizer (Set.centralizer (A : Set (Operator K)))
  have unit (x : Operator K) (hx : x ∈ B) (hx' : ‖x‖ ≤ 1) : x ∈ A := by
    obtain ⟨l,hl,hm,ht⟩ := approxFilter ((kaplansky K).1 A hA x hx hx').2.2
    have st := ((both (sot K)).mp ht).1
    have wt : Tendsto id l (@nhds _ (wot K) x) :=
      weak.mpr fun a b => tendsto_const_nhds.inner (strong.mp st a)
    have ut := (boundedConvergence K _ l id x 1 (hm.mono fun _ h => h.2)).1.mp wt
    exact hsub (closedLimit hs ut (hm.mono fun y h => hball y h.1 h.2))
  apply (isVonNeumann_iff_bicommutant K A).mpr
  refine Set.Subset.antisymm Set.subset_centralizer_centralizer ?_
  intro x hx
  by_cases hz : x = 0
  · exact hz.symm ▸ A.zero_mem
  have hn := norm_ne_zero_iff.mpr hz
  have hy : ‖x‖⁻¹ • x ∈ B := by
    intro y hy
    rw [mul_smul_comm, smul_mul_assoc, hx y hy]
  have ha := unit _ hy (by rw [norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀ hn])
  have hb := A.smul_mem ha (‖x‖ : ℂ)
  rwa [Complex.coe_smul, smul_inv_smul₀ hn] at hb

theorem normalImage : Spec.normalImage.{u,v} := by
  intro H _ _ _ K _ _ _ M hM π hn
  constructor
  · let : IsClosed (M : Set (Operator H)) := closedNorm M hM
    let : CStarAlgebra M := {}
    let hA : IsClosed (π.range : Set (Operator K)) :=
      C02.Homomorphisms.quotientAndControl.2.2.2 M (Operator K) π.toNonUnitalStarAlgHom
    let : CStarAlgebra π.range := {}
    let f : M →L[ℂ] π.range := ⟨π.rangeRestrict.toAlgHom.toLinearMap,
      show Continuous π.rangeRestrict by fun_prop⟩
    have sur : Function.Surjective f := by
      rintro ⟨y,x,rfl⟩
      exact ⟨x,rfl⟩
    obtain ⟨C,hC,hpre⟩ := f.exists_preimage_norm_le sur
    refine vonNeumannOfBall π.range hA _ (compactImage hM π hn C) ?_ ?_
    · rintro _ ⟨x,_,rfl⟩
      exact ⟨x,rfl⟩
    intro y hy h
    obtain ⟨x,hx,hb⟩ := hpre ⟨y,hy⟩
    exact ⟨x,hb.trans (mul_le_of_le_one_right hC.le h),congrArg Subtype.val hx⟩
  · obtain ⟨_,_,z,hz,_,_,hc,_,he⟩ := NormalKernel.normalKernel H K M hM π hn
    exact ⟨z,hz.1.choose,hz.2,hc,he⟩

end IndexGeometry.AN10.C05
