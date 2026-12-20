import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Immersion.AugmentedFlat
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Immersion.AdaptedCurvature
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Immersion.AugmentedConnection
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Basis.SMul
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

noncomputable section

namespace Geo0702.Immersion.AugmentedFlat

open SmoothManifolds (ModelKind)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.BundleData
  SmoothManifolds.BundleMetricData SmoothManifolds.SectionExtensionData SmoothManifolds.TangentData
open P202.ConnectionData P202.MetricData P202.LeviCivitaData
open P202.TorsionMetricData (bracket MetricCompatible)
open P202.CurvatureEquationsData (bundleCurvature)
open P202.Geometry.ConnectionForms (section_ext section_add_apply section_zero_apply
  mulSection_apply scalarDerivative_global)
open P202.Geometry.GaussCodazziRicci (bundleCurvature_apply)
open Geo0702.BundleData (HasIndex IndefiniteMetric IsMetricCompatible)
open Geo0702.Immersion.AugmentedConnection
open Specs.Geo0702.Immersion.AugmentedConnection (AugmentedBundle)
open Module (Basis)

universe u v w

section Signature

variable {F : Type w} [AddCommGroup F] [Module ℝ F]

private theorem pairing_index {r : ℕ} (b₀ : Basis (Fin r) ℝ F)
    (g : LinearMap.BilinForm ℝ F) (hs : ∀ x y, g x y = g y x)
    (hp : ∀ x, x ≠ 0 → 0 < g x x) {c : ℝ} (hc : c ≠ 0) :
    HasIndex (r + 1) (if c < 0 then 1 else 0) (pairing g c) := by
  classical
  letI : FiniteDimensional ℝ F := b₀.finiteDimensional_of_finite
  letI : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
  have hr : Module.finrank ℝ F = r := by
    rw [Module.finrank_eq_card_basis b₀, Fintype.card_fin]
  obtain ⟨b, hb⟩ := LinearMap.BilinForm.exists_orthogonal_basis
    (B := g) ⟨hs⟩
  let a : Basis (Fin r) ℝ F := b.reindex (finCongr hr)
  have ha (i j : Fin r) (hij : i ≠ j) : g (a i) (a j) = 0 := by
    simpa only [a, Basis.reindex_apply] using
      hb (fun h => hij ((finCongr hr).symm.injective h))
  have hpos (i : Fin r) : 0 < g (a i) (a i) := hp _ (a.ne_zero i)
  let u (i : Fin r) : ℝˣ :=
    Units.mk0 (Real.sqrt (g (a i) (a i)))⁻¹
      (inv_ne_zero (ne_of_gt (Real.sqrt_pos.2 (hpos i))))
  let a' := a.unitsSMul u
  have ha' (i j : Fin r) : g (a' i) (a' j) = if i = j then 1 else 0 := by
    have he (i : Fin r) : a' i = (Real.sqrt (g (a i) (a i)))⁻¹ • a i := by
      rw [Basis.unitsSMul_apply]
      rfl
    simp only [he, map_smul, LinearMap.smul_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst j
      rw [ite_eq_left rfl]
      have hsq := Real.sq_sqrt (hpos i).le
      calc
        _ = g (a i) (a i) / (Real.sqrt (g (a i) (a i))) ^ 2 := by ring
        _ = 1 := by rw [hsq, div_self (ne_of_gt (hpos i))]
    · rw [ite_eq_right hij, ha i j hij, mul_zero, mul_zero]
  let radialScale : ℝˣ := Units.mk0 (Real.sqrt |c|)
    (ne_of_gt (Real.sqrt_pos.2 (abs_pos.2 hc)))
  let l := (Basis.singleton (Fin 1) ℝ).unitsSMul (fun _ => radialScale)
  have hl (i : Fin 1) : l i = Real.sqrt |c| := by
    rw [Basis.unitsSMul_apply, Basis.singleton_apply]
    change Real.sqrt |c| * 1 = _
    exact mul_one _
  have hlc : Real.sqrt |c| * Real.sqrt |c| / c = if c < 0 then -1 else 1 := by
    rw [← sq, Real.sq_sqrt (abs_nonneg c)]
    split_ifs with hcneg
    · rw [abs_of_neg hcneg]
      field_simp
    · rw [abs_of_nonneg (le_of_not_gt hcneg), div_self hc]
  let e : Fin 1 ⊕ Fin r ≃ Fin (r + 1) :=
    finSumFinEquiv.trans (finCongr (Nat.add_comm 1 r))
  let d := ((l.prod a').map (LinearEquiv.prodComm ℝ ℝ F)).reindex e
  have hleft (i : Fin 1) : d (e (.inl i)) = (0, Real.sqrt |c|) := by
    simp [d, Basis.prod_apply, hl]
  have hright (i : Fin r) : d (e (.inr i)) = (a' i, 0) := by
    simp [d, Basis.prod_apply]
  have hleft_index (i : Fin 1) :
      (e (.inl i)).val < (if c < 0 then 1 else 0) ↔ c < 0 := by
    have hi : i.val = 0 := Nat.lt_one_iff.mp i.isLt
    change i.val < _ ↔ _
    rw [hi]
    split_ifs <;> simp_all
  have hright_index (i : Fin r) :
      ¬ (e (.inr i)).val < (if c < 0 then 1 else 0) := by
    change ¬ 1 + i.val < _
    split_ifs <;> omega
  refine ⟨by split_ifs <;> omega, d, ?_⟩
  intro i j
  obtain ⟨i, rfl⟩ := e.surjective i
  obtain ⟨j, rfl⟩ := e.surjective j
  rcases i with i | i <;> rcases j with j | j
  · have hij : i = j := Subsingleton.elim _ _
    subst j
    simpa only [hleft, pairing_apply, map_zero,
      LinearMap.zero_apply, zero_add, ite_self, ite_true, hleft_index] using hlc
  · simp [hleft, hright, e.injective.eq_iff]
  · simp [hleft, hright, e.injective.eq_iff]
  · simp [hright, hright_index, ha', e.injective.eq_iff]

end Signature

section Bundle

variable {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {ι : Type v} {F : M → Type w}
  [∀ p, AddCommGroup (F p)] [∀ p, Module ℝ (F p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean r) F)]
  {V : SmoothVectorBundle S r ι F}
  (W : AugmentedBundle V) (g : SmoothFiberMetric V) (D : Connection V)
  (θ : Field S →ₗ[ℝ] Section V) (c : ℝ)

private def augmentedMetric (hc : c ≠ 0) :
    letI := (space W).topology
    IndefiniteMetric (space W).bundle (if c < 0 then 1 else 0) := by
  letI := (space W).topology
  refine
    { form := fun p => pairing (g.form p) c
      symmetric := fun p => pairing_symmetric _ _ (g.symmetric p)
      nondegenerate := fun p => pairing_nondegenerate _ _ hc (g.positive p)
      index_le_rank := by split_ifs <;> omega
      index := fun p => ?_
      smooth := pairing_smooth W g c }
  obtain ⟨i, hi⟩ := V.covers p
  exact pairing_index ((Pi.basisFun ℝ (Fin r)).map (V.fiberCoordinates i p hi).symm)
    (g.form p) (g.symmetric p) (g.positive p) hc

open private metricPair act_smul act_product from MathGenome.Internal.RiemannianGeometry02.Geo0702.Immersion.AugmentedConnection

private theorem act_metricPair (hD : MetricCompatible V D g)
    (X : Field S) (s t : Section V) (p : M) :
    (act S X (metricPair g s t)).val p =
      g.form p ((D.cov X s).val p) (t.val p) +
        g.form p (s.val p) ((D.cov X t).val p) :=
  (scalarDerivative_global (metricPair g s t) X p).symm.trans (hD X s t p)

private theorem act_sub (X : Field S) (f b : GlobalSmooth S) (p : M) :
    (act S X (f - b)).val p = (act S X f).val p - (act S X b).val p :=
  congrArg (fun z : GlobalSmooth S => z.val p) (map_sub (act S X).toLinearMap f b)

private theorem act_add (X : Field S) (f b : GlobalSmooth S) (p : M) :
    (act S X (f + b)).val p = (act S X f).val p + (act S X b).val p :=
  congrArg (fun z : GlobalSmooth S => z.val p) (map_add (act S X).toLinearMap f b)

private theorem smooth_sub_smul_apply (f h : GlobalSmooth S) (c : ℝ) (p : M) :
    (f - c • h).val p = f.val p - c * h.val p := rfl

variable (K : AugmentedCovariantDerivative W)
variable (hK : IsAugmentedConnection W g D θ c K)

include hK in
private theorem basePart_cov (X : Field S) (t : AugmentedSection W) :
    letI := (space W).topology
    basePart W (K.cov X t) = D.cov X (basePart W t) + mulSection (scalarPart W t) (θ X) := by
  letI := (space W).topology
  exact section_ext fun p => congrArg Prod.fst
    (hK X (basePart W t) (scalarPart W t) t (fun _ => rfl) p)

include hK in
private theorem scalarPart_cov (X : Field S) (t : AugmentedSection W) :
    letI := (space W).topology
    scalarPart W (K.cov X t) =
      act S X (scalarPart W t) - c • metricPair g (θ X) (basePart W t) := by
  letI := (space W).topology
  exact Subtype.ext (funext fun p => congrArg Prod.snd
    (hK X (basePart W t) (scalarPart W t) t (fun _ => rfl) p))

include hK in
private theorem metric_compatible (hc : c ≠ 0) (hD : MetricCompatible V D g) :
    letI := (space W).topology
    IsMetricCompatible K (fun p => pairing (g.form p) c) := by
  letI := (space W).topology
  intro X t₁ t₂ p
  let s₁ := basePart W t₁
  let s₂ := basePart W t₂
  let b₁ := scalarPart W t₁
  let b₂ := scalarPart W t₂
  let f : GlobalSmooth S := metricPair g s₁ s₂ + c⁻¹ • (b₁ * b₂)
  have hf : (fun q => pairing (g.form q) c (t₁.val q) (t₂.val q)) = f.val := by
    funext q
    rw [pairing_apply, div_eq_mul_inv]
    change g.form q (s₁.val q) (s₂.val q) + b₁.val q * b₂.val q * c⁻¹ =
      g.form q (s₁.val q) (s₂.val q) + c⁻¹ * (b₁.val q * b₂.val q)
    ring
  rw [hf, scalarDerivative_global]
  dsimp only [f]
  rw [act_add, act_smul, act_product, act_metricPair g D hD]
  rw [hK X s₁ b₁ t₁ (fun _ => rfl) p, hK X s₂ b₂ t₂ (fun _ => rfl) p]
  simp only [pairing_apply, map_add, LinearMap.add_apply,
    map_smul, LinearMap.smul_apply, smul_eq_mul]
  change _ = g.form p ((D.cov X s₁).val p) (s₂.val p) +
    b₁.val p * g.form p ((θ X).val p) (s₂.val p) +
    ((act S X b₁).val p - c * g.form p ((θ X).val p) (s₁.val p)) * b₂.val p / c +
    (g.form p (s₁.val p) ((D.cov X s₂).val p) +
      b₂.val p * g.form p (s₁.val p) ((θ X).val p) +
      b₁.val p * ((act S X b₂).val p - c * g.form p ((θ X).val p) (s₂.val p)) / c)
  rw [g.symmetric p (s₁.val p) ((θ X).val p)]
  field_simp [hc]
  ring

include hK in
private theorem flat (hD : MetricCompatible V D g)
    (hθ : ∀ (X Y : Field S) (p : M),
      (D.cov X (θ Y)).val p - (D.cov Y (θ X)).val p = (θ (bracket X Y)).val p)
    (hR : ∀ (X Y : Field S) (s : Section V) (p : M),
      (bundleCurvature D X Y s).val p =
        c • (g.form p ((θ Y).val p) (s.val p) • (θ X).val p -
          g.form p ((θ X).val p) (s.val p) • (θ Y).val p)) :
    letI := (space W).topology
    ∀ (X Y : Field S) (t : AugmentedSection W), bundleCurvature K X Y t = 0 := by
  letI := (space W).topology
  intro X Y t
  apply section_ext
  intro p
  rw [bundleCurvature_apply, section_zero_apply]
  let s := basePart W t
  let b := scalarPart W t
  let Z := bracket X Y
  have hb (A : Field S) :
      basePart W (K.cov A t) = D.cov A s + mulSection b (θ A) :=
    basePart_cov W g D θ c K hK A t
  have ha (A : Field S) :
      scalarPart W (K.cov A t) = act S A b - c • metricPair g (θ A) s :=
    scalarPart_cov W g D θ c K hK A t
  have hxy := hK X (basePart W (K.cov Y t)) (scalarPart W (K.cov Y t)) _ (fun _ => rfl) p
  have hyx := hK Y (basePart W (K.cov X t)) (scalarPart W (K.cov X t)) _ (fun _ => rfl) p
  rw [hxy, hyx, hK Z s b t (fun _ => rfl) p, hb, hb, ha, ha]
  apply Prod.ext
  · -- The tangent–normal block cancels the prescribed curvature.
    simp only [Prod.fst_sub, Prod.fst_zero, map_add, D.leibniz,
      section_add_apply, mulSection_apply, smooth_sub_smul_apply]
    change _ - _ - _ = (0 : F p)
    calc
      _ = (bundleCurvature D X Y s).val p -
          c • (g.form p ((θ Y).val p) (s.val p) • (θ X).val p -
            g.form p ((θ X).val p) (s.val p) • (θ Y).val p) +
          b.val p • ((D.cov X (θ Y)).val p - (D.cov Y (θ X)).val p - (θ Z).val p) := by
        simp only [bundleCurvature_apply]
        dsimp only [metricPair]
        module
      _ = 0 := by rw [hR, hθ, sub_self, sub_self, smul_zero, add_zero]
  · -- The scalar derivative commutator and the metric adjoint cancel separately.
    have hbr := P202.Geometry.TorsionAndMetric.bracket_act X Y b p
    rw [scalarDerivative_global] at hbr
    have hcl := congrArg (fun v => g.form p v (s.val p)) (hθ X Y p)
    simp only [map_sub, LinearMap.sub_apply] at hcl
    simp only [Prod.snd_sub, Prod.snd_zero, act_sub, act_smul,
      act_metricPair g D hD, section_add_apply, mulSection_apply, map_add, map_smul,
      smul_eq_mul, g.symmetric p ((θ Y).val p) ((θ X).val p)]
    change _ = (0 : ℝ)
    rw [show (act S Z b).val p = _ from hbr]
    linear_combination -c * hcl

end Bundle

open Specs.Geo0702.Immersion.ImmersionData (NormalData)

theorem exists_flat_augmentation :
    Specs.Geo0702.Immersion.AugmentedFlat.ExistsFlatAugmentation.{u,v,w} := by
  intro n k a M _ S ι E _ _ _ B g C hC N c hc he V
  letI := V.space.topology
  intro W
  letI := W.line.space.topology
  letI := W.sum.space.topology
  let G := FundamentalData.sumMetric V g N
  let D := FundamentalData.adaptedConnection V g C N
  let θ := thetaSection V
  let K := adaptedAugmentedConnection V g N W D c
  have hK : IsAugmentedConnection W G D θ c K :=
    augmentedConnection_formula W G D θ c (thetaSection_mul V)
  have hD : MetricCompatible V.space.bundle D G :=
    AdaptedCurvature.metric_compatible V g C N hC
  refine ⟨D, K, augmentedMetric W G c hc,
    FundamentalData.adaptedConnection_formula V g C N,
    adaptedAugmentedConnection_formula V g N W D c, rfl,
    metric_compatible W G D θ c K hK hc hD, ?_⟩
  exact flat W G D θ c K hK hD (AdaptedCurvature.solder_closed V g C N hC)
    (AdaptedCurvature.curvature_formula V g C N hC he)

end Geo0702.Immersion.AugmentedFlat
