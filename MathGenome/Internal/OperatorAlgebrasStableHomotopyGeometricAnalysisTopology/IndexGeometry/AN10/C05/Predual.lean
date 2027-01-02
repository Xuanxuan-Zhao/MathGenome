import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.C05.Predual
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.TraceDual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace IndexGeometry.AN10.C05
open TraceClass TraceDual Star.Spec ExpandedFA.TraceIdeals.TraceClassDefinitions
open private induced_le from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.TraceDual
universe u v
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {F : Type v} [NormedAddCommGroup F] [NormedSpace ℂ F]

private theorem pull_norm (N : Submodule ℂ E) (g : (E ⧸ N) →L[ℂ] ℂ) :
    ‖g.comp N.mkQL‖ = ‖g‖ := by
  apply le_antisymm
  · refine (g.comp N.mkQL).opNorm_le_bound (norm_nonneg g) ?_
    intro s
    exact (g.le_opNorm (N.mkQ s)).trans
      (mul_le_mul_of_nonneg_left (Submodule.Quotient.norm_mk_le N s) (norm_nonneg _))
  apply g.opNorm_le_bound (norm_nonneg _)
  intro q
  let c := ‖g.comp N.mkQL‖
  have hc : 0 ≤ c := norm_nonneg _
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨s, hs, h⟩ := Submodule.Quotient.norm_mk_lt q
    (show 0 < ε / (c+1) by positivity)
  have h' := (div_mul_cancel₀ ε (show c+1 ≠ 0 by positivity))
  rw [← hs] at *
  exact ((g.comp N.mkQL).le_opNorm s).trans (show c * ‖s‖ ≤ c * _ + ε by
    nlinarith [mul_le_mul_of_nonneg_left h.le hc, show 0 < ε / (c+1) by positivity])

private theorem separate {A B : Type*} [AddCommGroup A] [Module ℂ A]
    [Module ℝ A] [IsScalarTower ℝ ℂ A] [AddCommGroup B] [Module ℂ B]
    (b : A →ₗ[ℂ] B →ₗ[ℂ] ℂ) (P : Submodule ℂ (WeakBilin b))
    (hc : IsClosed (P : Set (WeakBilin b))) (x : WeakBilin b)
    (h : ∀ s, (∀ y ∈ P, b y s = 0) → b x s = 0) : x ∈ P := by
  by_contra hx
  obtain ⟨f, r, hr, hx'⟩ := RCLike.geometric_hahn_banach_closed_point (𝕜 := ℂ)
    (P.restrictScalars ℝ).convex hc hx
  obtain ⟨s, hs⟩ := LinearMap.dualEmbedding_surjective b f
  have he (a : WeakBilin b) : b a s = f a := DFunLike.congr_fun hs a
  have hz : f x = 0 := by
    rw [← he]
    apply h s
    intro y hy
    rw [he]
    by_contra hn
    have hh := hr _ (P.smul_mem (f x / f y) hy)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hn] at hh
    exact (hh.trans hx').false
  have h0 := hr 0 P.zero_mem
  rw [map_zero] at h0
  rw [hz] at hx'
  exact (h0.trans hx').false

private def evaluation {Q : Type*} [SeminormedAddCommGroup Q] [NormedSpace ℂ Q]
    (D : F ≃ₗᵢ[ℂ] (Q →L[ℂ] ℂ)) : Q →ₗᵢ[ℂ] (F →L[ℂ] ℂ) where
  toFun q := (ContinuousLinearMap.apply ℂ ℂ q).comp D.toContinuousLinearEquiv.toContinuousLinearMap
  map_add' q r := by
    ext x
    exact map_add (D x) q r
  map_smul' c q := by
    ext x
    exact map_smul (D x) c q
  norm_map' q := by
    apply le_antisymm
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg q) ?_
      intro x
      simpa only [D.norm_map, mul_comm] using! (D x).le_opNorm q
    obtain ⟨g,hg,he⟩ := exists_dual_vector'' ℂ q
    obtain ⟨x,rfl⟩ := D.surjective g
    rw [D.norm_map] at hg
    let a := (ContinuousLinearMap.apply ℂ ℂ q).comp D.toContinuousLinearEquiv.toContinuousLinearMap
    have ha : a x = (‖q‖ : ℂ) := he
    simpa only [ha, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg q)] using!
      a.unit_le_opNorm x hg

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (M : StarSubalgebra ℂ (Operator H))

private theorem doubleAnn (hM : Spec.isVonNeumann H M) (T : Operator H)
    (h : ∀ s, (∀ x : M, pairing x.val s = 0) → pairing T s = 0) : T ∈ M := by
  let P : Submodule ℂ (WeakBilin (traceBilin (H := H))) := M.toSubalgebra.toSubmodule
  have hw : Spec.ultraweak H ≤ Spec.wot H := by
    rw [weakStar H]
    apply induced_le
    intro p
    exact ⟨theta p.1 p.2, fun x => pairing_theta x _ _⟩
  have hc := IsClosed.mono (show @IsClosed _ (Spec.wot H) (M : Set (Operator H)) from hM) hw
  rw [weakStar H] at hc
  exact separate (traceBilin (H := H)) P hc T (fun s hs => h s (fun x => hs x.val x.property))

private theorem restricted (f : M →ₗ[ℂ] ℂ) :
    Spec.isNormalFunctional H M f ↔ ∃ s : S₁ H, ∀ x : M, f x = trace (x.val * op s) := by
  unfold Spec.isNormalFunctional
  rw [weakStar H, induced_compose]
  let B := traceBilin.comp M.toSubalgebra.toSubmodule.subtype
  constructor
  · intro hf
    let g : WeakBilin B →L[ℂ] ℂ := { toLinearMap := f, cont := hf }
    obtain ⟨s,hs⟩ := LinearMap.dualEmbedding_surjective B g
    exact ⟨s, fun x => DFunLike.congr_fun hs.symm x⟩
  · rintro ⟨s,hs⟩
    rw [funext hs]
    exact WeakBilin.eval_continuous B s

private theorem quotientDual (N : Submodule ℂ (S₁ H))
    (hN : ∀ s, s ∈ N ↔ ∀ x : M, pairing x.val s = 0)
    (hd : ∀ T : Operator H, (∀ s ∈ N, pairing T s = 0) ↔ T ∈ M) :
    ∃ D : M ≃ₗᵢ[ℂ] ((S₁ H ⧸ N) →L[ℂ] ℂ), ∀ x s, D x (N.mkQ s) = pairing x.val s := by
  let d (x : M) := N.liftQL (pairing x.val) (fun s hs => (hN s).mp hs x)
  have dp (x : M) : (d x).comp N.mkQL = traceIsometry x.val := by
    ext s
    rfl
  let L : M →ₗᵢ[ℂ] ((S₁ H ⧸ N) →L[ℂ] ℂ) :=
    { toFun := d
      map_add' := by
        intro x y
        ext q
        obtain ⟨s,rfl⟩ := N.mkQ_surjective q
        exact DFunLike.congr_fun (map_add traceIsometry x.val y.val) s
      map_smul' := by
        intro c x
        ext q
        obtain ⟨s,rfl⟩ := N.mkQ_surjective q
        exact DFunLike.congr_fun (map_smul traceIsometry c x.val) s
      norm_map' := by
        intro x
        change ‖d x‖ = ‖x.val‖
        rw [← pull_norm N, dp, LinearIsometry.norm_map] }
  have surj : Function.Surjective L := by
    intro g
    obtain ⟨T,hT⟩ := traceSurjective (g.comp N.mkQL)
    have he (s : S₁ H) : pairing T s = g (N.mkQ s) := DFunLike.congr_fun hT s
    have ht : T ∈ M := by
      apply (hd T).mp
      intro s hs
      rw [he, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero N).mpr hs, map_zero]
    refine ⟨⟨T,ht⟩, ?_⟩
    ext q
    obtain ⟨s,rfl⟩ := N.mkQ_surjective q
    exact he s
  exact ⟨LinearIsometryEquiv.ofSurjective L surj, fun _ _ => rfl⟩

theorem concretePredual : Spec.concretePredual.{u} := by
  intro H _ _ _ M hM
  let N : Submodule ℂ (S₁ H) := ⨅ x : M, (pairing x.val).ker
  have hN (s) : s ∈ N ↔ ∀ x : M, pairing x.val s = 0 := by
    unfold N
    rw [Submodule.mem_iInf]
    rfl
  have hc : IsClosed (N : Set (S₁ H)) := by
    have eq : (N : Set (S₁ H)) = ⋂ x : M, ((pairing x.val).ker : Set (S₁ H)) := by
      ext s
      rw [Set.mem_iInter]
      exact hN s
    rw [eq]
    exact isClosed_iInter fun x => (pairing x.val).isClosed_ker
  have hd (T : Operator H) : (∀ s ∈ N, pairing T s = 0) ↔ T ∈ M :=
    ⟨fun h => doubleAnn M hM T (fun s hs => h s ((hN s).mpr hs)),
      fun ht s hs => (hN s).mp hs ⟨T,ht⟩⟩
  refine ⟨N,hN,hc,inferInstance,hd,?_,restricted M⟩
  obtain ⟨D,hD⟩ := quotientDual M N hN hd
  refine ⟨D,evaluation D,hD,fun _ _ => rfl,
    (evaluation D).isometry.isClosedEmbedding.isClosed_range,?_⟩
  rw [weakStar H, induced_compose]
  apply le_antisymm
  · apply induced_le
    intro q
    obtain ⟨s,rfl⟩ := N.mkQ_surjective q
    exact ⟨s,fun x => (hD x s).symm⟩
  · apply induced_le
    intro s
    exact ⟨N.mkQ s,fun x => hD x s⟩

end IndexGeometry.AN10.C05
