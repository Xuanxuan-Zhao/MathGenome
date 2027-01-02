import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Topology.Baire.LocallyCompactRegular
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Quantize
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.LocalCalculus
import Mathlib.Analysis.Convex.Integral
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.LiftAveraging
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.LiftBundleGeometry
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.LiftMeanOrbit
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.LiftMeanCoordinate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.LiftMeanDiagonal
import Batteries.Tactic.OpenPrivate

noncomputable section
open Set MeasureTheory
namespace IndexGeometry.GEO12.LiftAveraging
open Psi LiftBundleGeometry
open private translate_smooth from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.LiftBundleGeometry

variable {K : CompactGroup} {M : Manifold} {z : BaseAction K M}
  {D T : SmoothBundle M ℂ} (U : LinearAction z D) (V : LinearAction z T)

theorem onto (z : BaseAction K M) (g : K.G) : Function.Surjective (z.act g) :=
  fun x => ⟨z.act g⁻¹ x, by rw [← z.mul, mul_inv_cancel, z.one]⟩

theorem translate_formula (g : K.G) (s : D.sections) (x : M) :
    (U.map g⁻¹ (z.act g x)).symm (s.val _) = U.map g x (s.val x) := by
  apply (U.map g⁻¹ (z.act g x)).injective
  rw [LinearEquiv.apply_symm_apply]
  apply eq_of_heq
  refine HEq.trans ?_ (U.mul g⁻¹ g x (s.val x))
  rw [inv_mul_cancel]
  exact HEq.trans (by rw [← z.mul, inv_mul_cancel, z.one]) (U.one x (s.val x)).symm

def translate (g : K.G) : D.sections →ₗ[ℂ] D.sections where
  toFun s := ⟨fun x => (U.map g⁻¹ x).symm (s.val _),
    translate_smooth U g s _ (translate_formula U g s)⟩
  map_add' _ _ := Subtype.ext (funext fun x => map_add (U.map g⁻¹ x).symm _ _)
  map_smul' c _ := Subtype.ext (funext fun x => map_smul (U.map g⁻¹ x).symm c _)

theorem translates (g : K.G) (s : D.sections) : Translates U g s (translate U g s) :=
  translate_formula U g s

theorem translate_mul (g h : K.G) (s : D.sections) :
    translate U (g*h) s = translate U g (translate U h s) := by
  apply Subtype.ext
  funext x
  obtain ⟨y,rfl⟩ := onto z (g*h) x
  rw [translates U (g*h) s y]
  apply eq_of_heq
  refine (U.mul g h y (s.val y)).trans ?_
  rw [z.mul, translates U g _ (z.act h y), translates U h s y]

theorem translate_one (s : D.sections) : translate U 1 s = s := by
  apply Subtype.ext
  funext x
  obtain ⟨y,rfl⟩ := onto z 1 x
  rw [translates U 1 s y]
  apply eq_of_heq
  exact (U.one y (s.val y)).trans (by rw [z.one])

def sectionAction (g : K.G) : D.sections ≃ₗ[ℂ] D.sections where
  __ := translate U g
  invFun := translate U g⁻¹
  left_inv s := by change translate U g⁻¹ (translate U g s) = s
                   rw [← translate_mul, inv_mul_cancel, translate_one]
  right_inv s := by change translate U g (translate U g⁻¹ s) = s
                    rw [← translate_mul, mul_inv_cancel, translate_one]

theorem intertwines_iff (P : Action D T) : Intertwines U V P ↔
    ∀ g s, P (translate U g s) = translate V g (P s) := by
  constructor
  · intro h g s
    apply Subtype.ext
    funext x
    obtain ⟨y,rfl⟩ := onto z g x
    exact (h g s _ (translates U g s) y).trans (translates V g (P s) y).symm
  · intro h g s t ht
    have e : t = translate U g s := by
      apply Subtype.ext
      funext x
      obtain ⟨y,rfl⟩ := onto z g x
      exact (ht y).trans (translates U g s y).symm
    rw [e,h]
    exact translates V g _

def conjugate (Q : Action D T) (s : D.sections) (g : K.G) :=
  translate V g (Q (translate U g⁻¹ s))

theorem conjugate_mul (Q : Action D T) (s : D.sections) (h g : K.G) :
    conjugate U V Q (translate U h s) (h*g) = translate V h (conjugate U V Q s g) := by
  unfold conjugate
  rw [← translate_mul U, mul_inv_rev, inv_mul_cancel_right, translate_mul V]

theorem integral_intertwines [MeasurableSpace K.G] [BorelSpace K.G]
    (μ : Measure K.G) [Measure.IsMulLeftInvariant μ] (Q R : Action D T)
    (hR : ∀ s x, T.coord x x ((R s).val x) =
      ∫ g, T.coord x x ((conjugate U V Q s g).val x) ∂μ) :
    Intertwines U V R := by
  rw [intertwines_iff]
  intro h s
  apply Subtype.ext
  funext y
  obtain ⟨x,rfl⟩ := onto z h y
  apply (T.coord _ _).injective
  rw [hR, translates V h (R s) x]
  let A := (((T.coord x x).symm.trans (V.map h x)).trans
    (T.coord (z.act h x) (z.act h x))).toContinuousLinearEquiv
  have e (w : T.fiber x) : T.coord (z.act h x) (z.act h x) (V.map h x w) =
      A (T.coord x x w) := by simp [A]
  rw [e, hR, ← A.integral_comp_comm, ← integral_mul_left_eq_self (μ := μ)
    (fun g => T.coord (z.act h x) (z.act h x)
      ((conjugate U V Q (translate U h s) g).val (z.act h x))) h]
  apply integral_congr_ae
  filter_upwards with g
  rw [conjugate_mul, translates V h _ x, e]

section Hilbert
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  (l : X ≃L[ℂ] X) (m : Y ≃L[ℂ] Y)

def changeNorm (L : X →L[ℂ] Y) :=
  m.toContinuousLinearMap.comp (L.comp l.symm.toContinuousLinearMap)

theorem comparison (L : X →L[ℂ] Y) :
    ‖changeNorm l m L‖ ≤ ‖m.toContinuousLinearMap‖ * (‖L‖ * ‖l.symm.toContinuousLinearMap‖) := by
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))

theorem original_bound (B ε : ℝ) (L N : X →L[ℂ] Y)
    (hb : ‖L‖ ≤ B * ε) (hn : ‖changeNorm l m N‖ ≤ ‖changeNorm l m L‖) :
    ‖N‖ ≤ (‖m.symm.toContinuousLinearMap‖ * (‖m.toContinuousLinearMap‖ *
      (B * ‖l.symm.toContinuousLinearMap‖) * ‖l.toContinuousLinearMap‖)) * ε := by
  have hi : changeNorm l.symm m.symm (changeNorm l m N) = N := by
    ext x
    simp [changeNorm]
  have h := comparison l.symm m.symm (changeNorm l m N)
  rw [hi, ContinuousLinearEquiv.symm_symm] at h
  refine h.trans ?_
  calc
    _ ≤ ‖m.symm.toContinuousLinearMap‖ * (‖m.toContinuousLinearMap‖ *
        ((B * ε) * ‖l.symm.toContinuousLinearMap‖) * ‖l.toContinuousLinearMap‖) := by
      have h' := hn.trans (comparison l m L)
      gcongr
      exact h'.trans (by gcongr)
    _ = _ := by ring

theorem strong_average [CompleteSpace Y] (hav : LiftApproximation.Spec.averaging)
    [MeasurableSpace K.G] [BorelSpace K.G] (μ : Measure K.G)
    [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant μ]
    (u : K.G → X ≃ₗᵢ[ℂ] X) (v : K.G → Y ≃ₗᵢ[ℂ] Y)
    (hu : Continuous (fun p : K.G × X => u p.1 p.2))
    (hv : Continuous (fun p : K.G × Y => v p.1 p.2))
    (mu : ∀ g h x, u (g*h) x = u g (u h x))
    (mv : ∀ g h y, v (g*h) y = v g (v h y))
    (L : X →L[ℂ] Y) :
    ∃ N : X →L[ℂ] Y,
      (∀ x, m (N (l.symm x)) = ∫ g, v g (m (L (l.symm (u g⁻¹ x)))) ∂μ) ∧
      (∀ g x, changeNorm l m N (u g x) = v g (changeNorm l m N x)) ∧
      ‖changeNorm l m N‖ ≤ ‖changeNorm l m L‖ := by
  obtain ⟨R,hr,he,hn⟩ := hav μ u v hu hv mu mv (changeNorm l m L)
  let N := changeNorm l.symm m.symm R
  have h : changeNorm l m N = R := by
    ext x
    simp [N,changeNorm]
  refine ⟨N,fun x => (DFunLike.congr_fun h x).trans (hr x),?_,?_⟩
  · rw [h]; exact he
  · rw [h]; simpa using hn 0 (by simp)
end Hilbert

section SymbolBound
variable [MeasurableSpace K.G] (μ : Measure K.G) [IsProbabilityMeasure μ]

theorem integral_bound (v : BundleNorm T) (x : M) (f : K.G → T.fiber x)
    (hf : Integrable (fun g => T.coord x x (f g)) μ)
    (w : T.fiber x) (hw : T.coord x x w = ∫ g, T.coord x x (f g) ∂μ)
    (r : ℝ) (hr : ∀ g, v.size x (f g) ≤ r) : v.size x w ≤ r := by
  let S := {c : Fin T.rank → ℂ | v.size x ((T.coord x x).symm c) ≤ r}
  have hs : IsClosed S := by
    apply isClosed_le _ continuous_const
    exact (v.cont x).comp_continuous (continuous_const.prodMk continuous_id)
      (fun _ => ⟨T.covers x,trivial⟩)
  have hc : Convex ℝ S := by
    intro a ha b hb s t h₁ h₂ hst
    change v.size x ((T.coord x x).symm (s • a + t • b)) ≤ r
    rw [← Complex.coe_smul, ← Complex.coe_smul t, map_add, map_smul, map_smul]
    refine (v.triangle _ _ _).trans ?_
    rw [v.scale, v.scale, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg h₁,
      Real.norm_of_nonneg h₂]
    exact (add_le_add (mul_le_mul_of_nonneg_left ha h₁)
      (mul_le_mul_of_nonneg_left hb h₂)).trans_eq (by rw [← add_mul,hst,one_mul])
  have hw' : T.coord x x w ∈ S := by
    rw [hw]
    apply hc.integral_mem hs _ hf
    filter_upwards with g
    simpa [S] using hr g
  simpa [S] using hw'

def symbolOrbit (a : Symbol D T) (x : M) (ξ : Cotangent M x) (w : D.fiber x)
    (g : K.G) : T.fiber x :=
  (V.map g⁻¹ x).symm (a _ (pushCov (z := z) g⁻¹ x ξ) (U.map g⁻¹ x w))

theorem average_bound (g : CotNorm M) (u : BundleNorm D) (v : BundleNorm T)
    {a b σ : Symbol D T} (hσ : SymbolIntertwines U V σ)
    (hf : ∀ x ξ, ξ ≠ 0 → ∀ w, Integrable
      (fun k => T.coord x x (symbolOrbit U V a x ξ w k)) μ)
    (hb : ∀ x ξ, ξ ≠ 0 → ∀ w, T.coord x x (b x ξ w) =
      ∫ k, T.coord x x (symbolOrbit U V a x ξ w k) ∂μ)
    (B : ℝ) (he : ∀ x ξ, g.size x ξ = 1 → ∀ w k,
      v.size x (symbolOrbit U V (a - σ) x ξ w k) ≤ B * u.size x w) :
    CosphereBound g u v (b - σ) B := by
  intro x ξ hx w
  have hn : ξ ≠ 0 := by intro h; rw [h,g.zero] at hx; exact zero_ne_one hx
  have e (k : K.G) : T.coord x x (symbolOrbit U V (a - σ) x ξ w k) =
      T.coord x x (symbolOrbit U V a x ξ w k) - T.coord x x (σ x ξ w) := by
    simp only [symbolOrbit, Pi.sub_apply, LinearMap.sub_apply, map_sub,
      hσ _ x ξ hn w, LinearEquiv.symm_apply_apply]
  have hi := hf x ξ hn w
  apply integral_bound μ v x (symbolOrbit U V (a - σ) x ξ w) _ _ _ _ (he x ξ hx w)
  · simp_rw [e]
    exact hi.sub (integrable_const (T.coord x x (σ x ξ w)))
  · simp_rw [e]
    rw [integral_sub hi (integrable_const _), ← hb x ξ hn w]
    simp
end SymbolBound

open LocalCalculus in
theorem order_one {P : Action D T} {a : Symbol D T} (ha : PrincipalSymbol 1 P a)
    (x : M) (ξ : Cotangent M x) (hξ : ξ ≠ 0) (t : ℝ) (ht : 0 < t) (w : D.fiber x) :
    a x (t • ξ) w = (t : ℂ) • a x ξ w := by
  obtain ⟨C,_,b,_,_,hb,hr⟩ := ha
  obtain ⟨i,hi⟩ := C.atlas.cover (C.base x)
  let y := C.atlas.chart i (C.base x)
  have h : b i (y, covector C i x (t • ξ)) = (t : ℂ) • b i (y, covector C i x ξ) := by
    ext j k : 1
    have he := (hb.1.1 i).1 j k y ((C.atlas.chart i).map_source hi)
      _ (covector_ne C i hξ) t ht
    rw [Real.rpow_one, ← Complex.coe_smul] at he
    exact he
  apply (T.coord (C.center i) x).injective
  rw [map_smul, hr i x hi _ (smul_ne_zero ht.ne' hξ), hr i x hi _ hξ]
  unfold covector at h
  rw [h, map_smul]
  rfl

def rescale (g : CotNorm M) (r : ℝ) (hr : 0 < r) : CotNorm M where
  size x ξ := g.size x ξ / r
  zero x := by rw [g.zero, zero_div]
  pos x ξ h := div_pos (g.pos x ξ h) hr
  scale x t ξ := by rw [g.scale, mul_div_assoc]
  triangle x ξ η := by rw [← add_div]; exact div_le_div_of_nonneg_right (g.triangle _ _ _) hr.le
  cont a := (g.cont a).div_const _

theorem neg_size (v : BundleNorm T) (x : M) (w : T.fiber x) :
    v.size x (-w) = v.size x w := by simpa using v.scale x (-1) w

open Filter Topology in
theorem limit_order_one {P : Action D T} {σ Q a} (ha : Approximation P σ Q a)
    (g : CotNorm M) (u : BundleNorm D) (v : BundleNorm T)
    (x : M) (ξ : Cotangent M x) (hξ : ξ ≠ 0) (t : ℝ) (ht : 0 < t) (w : D.fiber x) :
    σ x (t • ξ) w = (t : ℂ) • σ x ξ w := by
  have bound (η : Cotangent M x) (hn : η ≠ 0) :
      ∃ C : ℝ, ∀ ε ∈ Ioo (0:ℝ) 1, v.size x (a ε x η w - σ x η w) ≤ C * ε := by
    have hp := g.pos x η hn
    obtain ⟨C,_,hc⟩ := ha.2.2.1 (rescale g _ hp) u v
    refine ⟨C * u.size x w,fun ε he => ?_⟩
    rw [mul_right_comm]
    exact hc ε he x η (div_self hp.ne') w
  obtain ⟨A,hA⟩ := bound ξ hξ
  obtain ⟨B,hB⟩ := bound (t • ξ) (smul_ne_zero ht.ne' hξ)
  by_contra hn
  have hp := v.pos x _ (sub_ne_zero.mpr hn)
  apply hp.not_ge
  have hlim : Tendsto (fun e : ℝ => B * e + t * (A * e)) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (h.const_mul B).add ((h.const_mul A).const_mul t)
  apply ge_of_tendsto hlim
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with ε he
  have eq : σ x (t • ξ) w - (t : ℂ) • σ x ξ w =
      -(a ε x (t • ξ) w - σ x (t • ξ) w) + (t : ℂ) • (a ε x ξ w - σ x ξ w) := by
    rw [order_one (ha.2.1 ε he) x ξ hξ t ht, smul_sub]
    abel
  rw [eq]
  refine (v.triangle _ _ _).trans ?_
  rw [neg_size,v.scale,Complex.norm_real,Real.norm_of_nonneg ht.le]
  exact add_le_add (hB ε he) (mul_le_mul_of_nonneg_left (hA ε he) ht.le)

theorem radial_bound {P : Action D T} {σ Q a} (ha : Approximation P σ Q a)
    (g : CotNorm M) (u : BundleNorm D) (v : BundleNorm T)
    {ε : ℝ} (he : ε ∈ Ioo (0:ℝ) 1) {C : ℝ}
    (h : CosphereBound g u v (a ε - σ) C) (x : M) (ξ : Cotangent M x)
    (hn : ξ ≠ 0) (w : D.fiber x) :
    v.size x ((a ε - σ) x ξ w) ≤ g.size x ξ * (C * u.size x w) := by
  let r := g.size x ξ
  have hr : 0 < r := g.pos x ξ hn
  let η := r⁻¹ • ξ
  have hu : g.size x η = 1 := by
    unfold η
    rw [g.scale,abs_of_pos (inv_pos.mpr hr)]
    exact inv_mul_cancel₀ hr.ne'
  have hη : η ≠ 0 := smul_ne_zero (inv_pos.mpr hr).ne' hn
  have eq : (a ε - σ) x ξ w = (r : ℂ) • ((a ε - σ) x η w) := by
    simp only [Pi.sub_apply, LinearMap.sub_apply, smul_sub]
    rw [← order_one (ha.2.1 ε he) x η hη r hr, ← limit_order_one ha g u v x η hη r hr,
      show r • η = ξ from smul_inv_smul₀ hr.ne' ξ]
  rw [eq,v.scale,Complex.norm_real,Real.norm_of_nonneg hr.le]
  exact mul_le_mul_of_nonneg_left (h x η hu w) hr.le

theorem uniform_average [MeasurableSpace K.G] (μ : Measure K.G) [IsProbabilityMeasure μ]
    {P : Action D T} {σ Q a} (ha : Approximation P σ Q a)
    (hσ : SymbolIntertwines U V σ) (b : ℝ → Symbol D T)
    (hf : ∀ ε ∈ Ioo (0:ℝ) 1, ∀ x ξ, ξ ≠ 0 → ∀ w, Integrable
      (fun k => T.coord x x (symbolOrbit U V (a ε) x ξ w k)) μ)
    (hb : ∀ ε ∈ Ioo (0:ℝ) 1, ∀ x ξ, ξ ≠ 0 → ∀ w, T.coord x x (b ε x ξ w) =
      ∫ k, T.coord x x (symbolOrbit U V (a ε) x ξ w k) ∂μ)
    (g : CotNorm M) (u : BundleNorm D) (v : BundleNorm T)
    {A B F : ℝ} (ha' : 0 ≤ A) (hb' : 0 ≤ B) (hf' : 0 ≤ F)
    (hc : ∀ k x ξ, g.size x ξ = 1 → pushCov (z := z) k x ξ ≠ 0 ∧
      g.size _ (pushCov (z := z) k x ξ) ≤ A)
    (hu : ∀ k x w, u.size _ (U.map k x w) ≤ B * u.size x w)
    (hv : ∀ k x w, v.size x ((V.map k x).symm w) ≤ F * v.size _ w) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε ∈ Ioo (0:ℝ) 1, CosphereBound g u v (b ε - σ) (C * ε) := by
  obtain ⟨C,hC,h⟩ := ha.2.2.1 g u v
  refine ⟨F * A * C * B, by positivity, fun ε he =>
    average_bound U V μ g u v hσ (hf ε he) (hb ε he) _ ?_⟩
  intro x ξ hx w k
  obtain ⟨hn,hle⟩ := hc k⁻¹ x ξ hx
  have hε := he.1
  have hw := LiftBundleGeometry.Results.size_nonneg u x w
  refine (hv _ _ _).trans (mul_le_mul_of_nonneg_left
    (radial_bound ha g u v he (h ε he) _ _ hn _) hf' |>.trans ?_)
  calc
    _ ≤ F * (A * (C * ε * (B * u.size x w))) := by
      gcongr
      · exact mul_nonneg (mul_nonneg hC hε.le) (LiftBundleGeometry.Results.size_nonneg u _ _)
      · exact hu _ _ _
    _ = _ := by ring

section BundleBounds
open Topology
theorem local_distortion (u : BundleNorm D) (a b : M) (S : Set (K.G × M))
    (hs : IsCompact S) (hp : ∀ p ∈ S, p.2 ∈ D.patch a ∧ z.act p.1 p.2 ∈ D.patch b) :
    ∃ C : ℝ, ∀ p ∈ S, ∀ w, u.size _ (U.map p.1 p.2 w) ≤ C * u.size p.2 w := by
  let E := Fin D.rank → ℂ
  let W := S ×ˢ Metric.sphere (0 : E) 1
  let f := fun p : (K.G × M) × E => (D.coord a p.1.2).symm p.2
  let L := fun (p : K.G × M) => ((D.coord a p.2).symm.trans (U.map p.1 p.2)).trans
    (D.coord b (z.act p.1 p.2))
  have hl : ContinuousOn (fun p : (K.G × M) × E => L p.1 p.2) W := by
    apply continuousOn_pi.mpr
    intro i
    have h (j : Fin D.rank) : ContinuousOn (fun p : (K.G × M) × E =>
        p.2 j * L p.1 (Pi.single j 1) i) W :=
      ((continuous_apply j).comp continuous_snd).continuousOn.mul
        ((U.smooth a b (Pi.single j 1) i).continuousOn.comp continuous_fst.continuousOn
          (fun p h => hp _ h.1))
    apply (continuousOn_finsetSum (s := Finset.univ) (fun j _ => h j)).congr
    intro p _
    conv_lhs => dsimp only; rw [show L p.1 p.2 = L p.1 (∑ j, p.2 j • Pi.single j (1 : ℂ)) from congrArg (L p.1) (pi_eq_sum_univ' p.2)]
    simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  let F := fun p : (K.G × M) × E => u.size _ (U.map p.1.1 p.1.2 (f p))
  let H := fun p : (K.G × M) × E => u.size _ (f p)
  have hF : ContinuousOn F W := by
    apply ((u.cont b).comp (((z.smooth.continuous.comp continuous_fst).continuousOn).prodMk hl)
      (fun p h => ⟨(hp _ h.1).2,trivial⟩)).congr
    intro p _
    simp [F,f,L,Function.uncurry]
  have hH : ContinuousOn H W :=
    (u.cont a).comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd).continuousOn
      (fun p h => ⟨(hp _ h.1).1,trivial⟩)
  have pos (p) (h : p ∈ W) : 0 < H p := by
    apply u.pos
    unfold f
    rw [map_ne_zero_iff _ (D.coord _ _).symm.injective]
    exact norm_pos_iff.mp ((mem_sphere_zero_iff_norm.mp h.2).symm ▸ zero_lt_one)
  obtain ⟨C,hC⟩ := (hs.prod (isCompact_sphere (0 : E) 1)).exists_bound_of_continuousOn
    (hF.div hH (fun p h => (pos p h).ne'))
  refine ⟨C,fun p h w => ?_⟩
  by_cases hw : w = 0
  · simp [hw,u.zero]
  let v := D.coord a p.2 w
  have hv : v ≠ 0 := (map_ne_zero_iff _ (D.coord _ _).injective).mpr hw
  let q := (p,(‖v‖⁻¹ : ℂ) • v)
  have hq : q ∈ W := ⟨h,mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hv)⟩
  have he := (div_le_iff₀ (pos q hq)).mp ((le_abs_self _).trans (hC q hq))
  simp [F,H,f,q,v,u.scale] at he
  rw [mul_left_comm] at he
  exact le_of_mul_le_mul_left he (inv_pos.mpr (norm_pos_iff.mpr hv))

theorem distortion (hM : Closed M) (u : BundleNorm D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k x w, u.size _ (U.map k x w) ≤ C * u.size x w := by
  let := hM.1
  let A := Function.uncurry z.act
  have loc (p : K.G × M) : ∃ S ∈ 𝓝 p, ∃ C : ℝ, ∀ q ∈ S, ∀ w,
      u.size _ (U.map q.1 q.2 w) ≤ C * u.size q.2 w := by
    obtain ⟨S,hs,hp,sub⟩ := exists_compact_subset
      (((D.opened p.2).preimage (continuous_snd (X := K.G))).inter
        ((D.opened (A p)).preimage z.smooth.continuous))
      (show p ∈ _ from ⟨D.covers _,D.covers _⟩)
    exact ⟨S,mem_interior_iff_mem_nhds.mp hp,local_distortion U u p.2 (A p) S hs
      (fun _ h => sub h)⟩
  choose S hS C hC using loc
  obtain ⟨t,ht⟩ := CompactSpace.elim_nhds_subcover S hS
  refine ⟨∑ p ∈ t, |C p|,by positivity,fun k x w => ?_⟩
  have h : (k,x) ∈ ⋃ p ∈ t, S p := by rw [ht]; trivial
  obtain ⟨p,hp,hs⟩ := mem_iUnion₂.mp h
  exact (hC p _ hs w).trans (mul_le_mul_of_nonneg_right
    ((le_abs_self _).trans (Finset.single_le_sum (f := fun i => |C i|)
      (fun _ _ => abs_nonneg _) hp)) (LiftBundleGeometry.Results.size_nonneg u x w))
end BundleBounds

theorem inverse_distortion (hM : Closed M) (u : BundleNorm D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k x w, u.size x ((U.map k x).symm w) ≤ C * u.size _ w := by
  obtain ⟨C,hC,h⟩ := distortion U hM u
  refine ⟨C,hC,fun k x w => ?_⟩
  obtain ⟨v,rfl⟩ := (U.map k x).surjective w
  rw [LinearEquiv.symm_apply_apply]
  have hsize (x y : M) (hxy : x = y) (v : D.fiber x) (w : D.fiber y) (he : HEq v w) :
      u.size x v = u.size y w := by
    subst y
    rw [eq_of_heq he]
  refine le_trans (le_of_eq (hsize _ _ ?_ _ _ ?_)) (h k⁻¹ _ (U.map k x v))
  · rw [← z.mul,inv_mul_cancel,z.one]
  · exact HEq.trans (by rw [inv_mul_cancel]; exact (U.one x v).symm)
      (U.mul k⁻¹ k x v)

open scoped ContDiff

def baseEquiv (z : BaseAction K M) (k : K.G) : Diffeomorph M.model M.model M M ∞ where
  toFun := z.act k
  invFun := z.act k⁻¹
  left_inv x := by rw [← z.mul,inv_mul_cancel,z.one]
  right_inv x := by rw [← z.mul,mul_inv_cancel,z.one]
  contMDiff_toFun := z.smooth.comp ((contMDiff_const (c := k)).prodMk contMDiff_id)
  contMDiff_invFun := z.smooth.comp ((contMDiff_const (c := k⁻¹)).prodMk contMDiff_id)

theorem push_apply (k : K.G) (x : M) (ξ : Cotangent M x) (w : Tangent M x) :
    pushCov (z := z) k x ξ (mfderiv M.model M.model (z.act k) x w) = ξ w := by
  have h : (mfderiv M.model M.model (z.act k) x).IsInvertible :=
    (baseEquiv z k).isInvertible_mfderiv (by simp)
  change ξ ((mfderiv M.model M.model (z.act k) x).inverse _) = _
  exact congrArg ξ (h.inverse_apply_eq.mpr rfl)

theorem push_ne (k : K.G) (x : M) {ξ : Cotangent M x} (hn : ξ ≠ 0) :
    pushCov (z := z) k x ξ ≠ 0 := by
  intro h
  apply hn
  ext w
  rw [← push_apply (z := z) k x ξ w,h]
  rfl

open Bundle

theorem derivative_frame (z : BaseAction K M) (a : M) (i : Fin M.dim) :
    ContinuousOn (fun p : K.G × M =>
      (⟨z.act p.1 p.2, mfderiv M.model M.model (z.act p.1) p.2 (chartBasis a p.2 i)⟩ :
        TangentBundle M.model M)) (univ ×ˢ chartDomain a) := by
  have h₁ : Continuous (fun k : K.G => (⟨k,0⟩ : TangentBundle K.G.model K.G)) :=
    (contMDiff_zeroSection (n := ∞) (IB := K.G.model) ℝ (TangentSpace K.G.model)).continuous
  have h₂ := (SymbolRules.chartFrame a i).continuousOn
  have h₃ := (contMDiff_equivTangentBundleProd_symm (I := K.G.model) (I' := M.model)
    (M := K.G.carrier) (M' := M.carrier) (n := ∞)).continuous
  apply ((z.smooth.continuous_tangentMap (by simp)).comp_continuousOn
    (h₃.comp_continuousOn (h₁.continuousOn.prodMap h₂))).congr
  intro p _
  have h := mfderiv_prod_eq_add_apply (p := p) (v := ((0 : Model K.G),
    (show Model M from chartBasis a p.2 i))) (z.smooth.mdifferentiableAt (by simp))
  have e : mfderiv K.G.model M.model (fun k => z.act k p.2) p.1 0 = 0 := map_zero _
  apply congrArg (fun w : Tangent M (z.act p.1 p.2) => (⟨z.act p.1 p.2,w⟩ : TangentBundle M.model M))
  exact ((h.trans (congrArg (· + _) e)).trans (zero_add _)).symm

theorem coord_apply (a x : M) (hx : x ∈ chartDomain a) (v : Tangent M x) :
    (chartBasis a x).equivFun v =
    (trivializationAt (Model M) (TangentSpace M.model) a (⟨x,v⟩ : TangentBundle M.model M)).2 := by
  let e := trivializationAt (Model M) (TangentSpace M.model) a
  have hb : x ∈ e.baseSet := by
    unfold e
    rw [TangentBundle.trivializationAt_baseSet]
    rwa [chartDomain,extChartAt_source] at hx
  change _ = e.continuousLinearEquivAt ℝ x hb v
  unfold chartBasis
  rw [dite_eq_left hb]
  simp [e]

def pull (z : BaseAction K M) (k : K.G) (x : M) (η : Cotangent M (z.act k x)) :
    Cotangent M x := η.comp (mfderiv M.model M.model (z.act k) x).toLinearMap

theorem pull_coordinates (z : BaseAction K M) (a b : M) (S : Set (K.G × M))
    (hp : ∀ p ∈ S, p.2 ∈ chartDomain a ∧ z.act p.1 p.2 ∈ chartDomain b)
    (g : CotNorm M) :
    ContinuousOn (fun p : (K.G × M) × Model M =>
      g.size p.1.2 (pull z p.1.1 p.1.2 (dualCoord b _ p.2))) (S ×ˢ univ) := by
  let e := trivializationAt (Model M) (TangentSpace M.model) b
  let A := fun (p : K.G × M) i => (chartBasis b (z.act p.1 p.2)).equivFun
    (mfderiv M.model M.model (z.act p.1) p.2 (chartBasis a p.2 i))
  have hA (i) : ContinuousOn (fun p => A p i) S := by
    apply (e.continuousOn.comp ((derivative_frame z a i).mono
      (show S ⊆ univ ×ˢ chartDomain a from fun p h => ⟨trivial,(hp p h).1⟩)) ?_).snd.congr
    · intro p h
      exact coord_apply _ _ (hp p h).2 _
    · intro p h
      rw [e.mem_source]
      change z.act p.1 p.2 ∈ e.baseSet
      unfold e
      rw [TangentBundle.trivializationAt_baseSet]
      simpa only [chartDomain,extChartAt_source] using (hp p h).2
  let L := fun (p : (K.G × M) × Model M) i => ∑ j, A p.1 i j * p.2 j
  have hl : ContinuousOn L (S ×ˢ univ) := by
    apply continuousOn_pi.mpr
    intro i
    apply continuousOn_finsetSum
    intro j _
    exact
      ((continuous_apply j).comp_continuousOn
        ((hA i).comp continuous_fst.continuousOn (fun _ h => h.1))).mul
        ((continuous_apply j).comp continuous_snd).continuousOn
  apply ((g.cont a).comp ((continuous_snd.comp continuous_fst).continuousOn.prodMk hl)
    (fun p h => ⟨(hp _ h.1).1,trivial⟩)).congr
  intro p _
  apply congrArg (g.size p.1.2)
  apply (chartBasis a p.1.2).ext
  intro i
  dsimp only [Function.comp_apply,dualCoord,pull,LinearMap.comp_apply]
  rw [Module.Basis.constr_basis, Module.Basis.constr_apply, Finsupp.sum_fintype _ _ (by simp)]
  rfl

theorem local_cot_bound (z : BaseAction K M) (a b : M) (S : Set (K.G × M))
    (hs : IsCompact S) (hp : ∀ p ∈ S, p.2 ∈ chartDomain a ∧ z.act p.1 p.2 ∈ chartDomain b)
    (g : CotNorm M) :
    ∃ C : ℝ, ∀ p ∈ S, ∀ η, g.size (z.act p.1 p.2) η ≤ C * g.size p.2 (pull z p.1 p.2 η) := by
  let W := S ×ˢ Metric.sphere (0 : Model M) 1
  let A := Function.uncurry z.act
  let F := fun p : (K.G × M) × Model M => g.size (A p.1) (dualCoord b _ p.2)
  let H := fun p : (K.G × M) × Model M =>
    g.size p.1.2 (pull z p.1.1 p.1.2 (dualCoord b _ p.2))
  have hF : ContinuousOn F W :=
    (g.cont b).comp ((z.smooth.continuous.comp continuous_fst).prodMk continuous_snd).continuousOn
      (fun p h => ⟨(hp _ h.1).2,trivial⟩)
  have hH : ContinuousOn H W := (pull_coordinates z a b S hp g).mono
    (prod_mono (Subset.refl _) (subset_univ _))
  have pos (p) (h : p ∈ W) : 0 < H p := by
    apply g.pos
    intro he
    have hz : p.2 = 0 := by
      funext j
      obtain ⟨w,hw⟩ := ((baseEquiv z p.1.1).mfderivToContinuousLinearEquiv (by simp) p.1.2).surjective
        (chartBasis b (A p.1) j)
      have e := DFunLike.congr_fun he w
      change dualCoord b (A p.1) p.2 (_ ) = 0 at e
      change mfderiv M.model M.model (z.act p.1.1) p.1.2 w = _ at hw
      simp only [ContinuousLinearMap.coe_coe] at e
      rw [hw] at e
      simpa [dualCoord] using e
    have := mem_sphere_zero_iff_norm.mp h.2
    simp [hz] at this
  obtain ⟨C,hC⟩ := (hs.prod (isCompact_sphere (0 : Model M) 1)).exists_bound_of_continuousOn
    (hF.div hH (fun p h => (pos p h).ne'))
  refine ⟨C,fun p h η => ?_⟩
  let v : Model M := fun i => η (chartBasis b (A p) i)
  have heq : dualCoord b (A p) v = η := by
    apply (chartBasis b (A p)).ext
    intro j
    simp [dualCoord,v]
    rfl
  by_cases hv : v = 0
  · rw [hv] at heq
    have hz : η = 0 := heq.symm.trans (map_zero ((chartBasis b (A p)).constr ℝ))
    simp [hz,pull,g.zero]
  let q := (p,‖v‖⁻¹ • v)
  have hq : q ∈ W := ⟨h,mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hv)⟩
  have he := (div_le_iff₀ (pos q hq)).mp ((le_abs_self _).trans (hC q hq))
  have hd : dualCoord b (A p) (‖v‖⁻¹ • v) = ‖v‖⁻¹ • η :=
    (map_smul ((chartBasis b (A p)).constr ℝ) _ v).trans (congrArg _ heq)
  change g.size (A p) (dualCoord b (A p) (‖v‖⁻¹ • v)) ≤
    C * g.size p.2 (pull z p.1 p.2 (dualCoord b (A p) (‖v‖⁻¹ • v))) at he
  erw [hd,show pull z p.1 p.2 (‖v‖⁻¹ • η) = ‖v‖⁻¹ • pull z p.1 p.2 η by rfl,
    g.scale,g.scale,mul_left_comm C] at he
  exact le_of_mul_le_mul_left he (abs_pos.mpr (inv_ne_zero (norm_ne_zero_iff.mpr hv)))

open Topology in
theorem cot_distortion (z : BaseAction K M) (hM : Closed M) (g : CotNorm M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k x ξ, g.size x ξ = 1 →
      pushCov (z := z) k x ξ ≠ 0 ∧ g.size _ (pushCov (z := z) k x ξ) ≤ C := by
  let := hM.1
  let A := Function.uncurry z.act
  have loc (p : K.G × M) : ∃ S ∈ 𝓝 p, ∃ C : ℝ, ∀ q ∈ S, ∀ η,
      g.size (z.act q.1 q.2) η ≤ C * g.size q.2 (pull z q.1 q.2 η) := by
    obtain ⟨S,hs,hp,sub⟩ := exists_compact_subset
      (((isOpen_extChartAt_source (I := M.model) p.2).preimage (continuous_snd (X := K.G))).inter
        ((isOpen_extChartAt_source (I := M.model) (A p)).preimage z.smooth.continuous))
      (show p ∈ _ from ⟨mem_extChartAt_source _,mem_extChartAt_source _⟩)
    exact ⟨S,mem_interior_iff_mem_nhds.mp hp,local_cot_bound z p.2 (A p) S hs
      (fun _ h => sub h) g⟩
  choose S hS C hC using loc
  obtain ⟨t,ht⟩ := CompactSpace.elim_nhds_subcover S hS
  refine ⟨∑ p ∈ t, |C p|,by positivity,fun k x ξ hx =>
    ⟨push_ne k x (by intro h; rw [h,g.zero] at hx; exact zero_ne_one hx),?_⟩⟩
  have h : (k,x) ∈ ⋃ p ∈ t, S p := by rw [ht]; trivial
  obtain ⟨p,hp,hs⟩ := mem_iUnion₂.mp h
  refine (hC p _ hs _).trans ?_
  have eq : pull z k x (pushCov (z := z) k x ξ) = ξ := LinearMap.ext (push_apply k x ξ)
  dsimp only
  rw [eq,hx,mul_one]
  exact (le_abs_self _).trans (Finset.single_le_sum (f := fun i => |C i|)
    (fun _ _ => abs_nonneg _) hp)

theorem cosphere_average (hM : Closed M)
    [MeasurableSpace K.G] (μ : Measure K.G) [IsProbabilityMeasure μ]
    {P : Action D T} {σ Q a} (ha : Approximation P σ Q a)
    (hσ : SymbolIntertwines U V σ) (b : ℝ → Symbol D T)
    (hf : ∀ ε ∈ Ioo (0:ℝ) 1, ∀ x ξ, ξ ≠ 0 → ∀ w, Integrable
      (fun k => T.coord x x (symbolOrbit U V (a ε) x ξ w k)) μ)
    (hb : ∀ ε ∈ Ioo (0:ℝ) 1, ∀ x ξ, ξ ≠ 0 → ∀ w, T.coord x x (b ε x ξ w) =
      ∫ k, T.coord x x (symbolOrbit U V (a ε) x ξ w k) ∂μ)
    (g : CotNorm M) (u : BundleNorm D) (v : BundleNorm T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε ∈ Ioo (0:ℝ) 1, CosphereBound g u v (b ε - σ) (C * ε) := by
  obtain ⟨_,hA,hc⟩ := cot_distortion z hM g
  obtain ⟨_,hB,hu⟩ := distortion U hM u
  obtain ⟨_,hF,hv⟩ := inverse_distortion V hM v
  exact uniform_average U V μ ha hσ b hf hb g u v hA hB hF hc hu hv

theorem inverse_entry (x : M) (b : M) (w : Fin D.rank → ℂ) (j : Fin D.rank) :
    ContinuousOn (fun k : K.G =>
      D.coord x x ((U.map k x).symm ((D.coord b _).symm w)) j)
      {k | z.act k x ∈ D.patch b} := by
  have h : Continuous (fun k : K.G => z.act k x) :=
    z.smooth.continuous.comp (continuous_id.prodMk continuous_const)
  apply ((U.smooth b x w j).continuousOn.comp (continuous_inv.prodMk h).continuousOn
    (fun k hk => ⟨hk,by
      change z.act k⁻¹ (z.act k x) ∈ D.patch x
      rw [← z.mul,inv_mul_cancel,z.one]; exact D.covers x⟩)).congr
  intro k _
  let t := (D.coord b (z.act k x)).symm w
  have eq (y : M) (s : D.fiber y) (h : y = x) (he : HEq s ((U.map k x).symm t)) :
      D.coord x x ((U.map k x).symm t) j = D.coord x y s j := by
    subst y; rw [eq_of_heq he]
  apply eq (z.act k⁻¹ (z.act k x)) (U.map k⁻¹ _ t)
  · rw [← z.mul, inv_mul_cancel,z.one]
  · obtain ⟨v,hv⟩ := (U.map k x).surjective t
    rw [← hv, LinearEquiv.symm_apply_apply]
    exact (U.mul k⁻¹ k x v).symm.trans (by rw [inv_mul_cancel]; exact U.one x v)

theorem push_entry (z : BaseAction K M) (x b : M) (ξ : Cotangent M x) (i : Fin M.dim) :
    ContinuousOn (fun k : K.G =>
      pushCov (z := z) k x ξ (chartBasis b (z.act k x) i)) {k | z.act k x ∈ chartDomain b} := by
  have h : Continuous (fun k : K.G => z.act k x) :=
    z.smooth.continuous.comp (continuous_id.prodMk continuous_const)
  have hd := (derivative_frame z b i).comp (continuous_inv.prodMk h).continuousOn
    (show MapsTo _ {k | z.act k x ∈ chartDomain b} _ from fun _ hk => ⟨trivial,hk⟩)
  let e := trivializationAt (Model M) (TangentSpace M.model) x
  have hc : ContinuousOn (fun k : K.G =>
      (⟨x,(mfderiv M.model M.model (z.act k) x).inverse (chartBasis b (z.act k x) i)⟩ :
        TangentBundle M.model M)) {k | z.act k x ∈ chartDomain b} := by
    apply hd.congr
    intro k _
    let f := z.act k
    let r := z.act k⁻¹
    have hi : r ∘ f = id := by funext y; simp [f,r,← z.mul,z.one]
    let w := (mfderiv M.model M.model f x).inverse (chartBasis b (f x) i)
    have hw : mfderiv M.model M.model f x w = chartBasis b (f x) i := by
      have hinv : (mfderiv M.model M.model f x).IsInvertible :=
        (baseEquiv z k).isInvertible_mfderiv (by simp)
      exact (hinv.inverse_apply_eq.mp (rfl : _ = w)).symm
    have he : (⟨(r ∘ f) x,mfderiv M.model M.model (r ∘ f) x w⟩ : TangentBundle M.model M) =
        ⟨x,w⟩ := by rw [hi,mfderiv_id]; rfl
    have hf : MDifferentiableAt M.model M.model f x :=
      (baseEquiv z k).contMDiff.mdifferentiableAt (by simp)
    have hr : MDifferentiableAt M.model M.model r (f x) :=
      (baseEquiv z k⁻¹).contMDiff.mdifferentiableAt (by simp)
    rw [mfderiv_comp x hr hf,ContinuousLinearMap.comp_apply,hw] at he
    exact he.symm
  have hx : x ∈ e.baseSet := by
    unfold e
    rw [TangentBundle.trivializationAt_baseSet]
    exact mem_chart_source _ _
  let L := ξ.toContinuousLinearMap.comp (e.continuousLinearEquivAt ℝ x hx).symm.toContinuousLinearMap
  apply (L.continuous.comp_continuousOn (e.continuousOn.comp hc
    (fun _ _ => e.mem_source.mpr hx)).snd).congr
  intro k _
  exact congrArg ξ ((e.continuousLinearEquivAt ℝ x hx).symm_apply_apply _).symm

open LocalCalculus JointExpansions.AN19 in
theorem orbit_continuous {P : Action D T} {a : Psi.Symbol D T} (ha : PrincipalSymbol 1 P a)
    (x : M) (ξ : Cotangent M x) (hn : ξ ≠ 0) (w : D.fiber x) :
    Continuous (fun k : K.G => T.coord x x (symbolOrbit U V a x ξ w k)) := by
  obtain ⟨C,_,A,_,_,hA,hr⟩ := ha
  let y := fun k : K.G => z.act k x
  have hy : Continuous y := z.smooth.continuous.comp (continuous_id.prodMk continuous_const)
  let η := fun k : K.G => pushCov (z := z) k x ξ
  let t := fun k : K.G => a (y k) (η k) (U.map k x w)
  suffices Continuous (fun k => T.coord x x ((V.map k x).symm (t k))) from
    this.comp continuous_inv
  rw [← continuousOn_univ]
  apply continuousOn_of_locally_continuousOn
  intro k _
  obtain ⟨i,hi⟩ := C.atlas.cover (C.base (y k))
  let b := C.center i
  let S := (C.base ∘ y) ⁻¹' (C.atlas.chart i).source
  refine ⟨S,(C.atlas.chart i).open_source.preimage (C.base.continuous.comp hy),hi,?_⟩
  rw [univ_inter]
  have hp (l) (h : l ∈ S) : y l ∈ operatorPatch D T b := C.domain i _ h
  have hc : ContinuousOn (fun l => covector C i (y l) (η l)) S := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin M.dim => ℝ)).comp_continuousOn
    exact continuousOn_pi.mpr fun j => (push_entry z x b ξ j).mono (fun l h => (hp l h).1.1)
  let p := fun l => (C.atlas.chart i (C.base (y l)),covector C i (y l) (η l))
  have hcp : ContinuousOn p S :=
    ((C.atlas.chart i).continuousOn.comp (C.base.continuous.comp hy).continuousOn
      (fun _ h => h)).prodMk hc
  have hmat (j r) : ContinuousOn (fun l => A i (p l) j r) S :=
    ((hA.1.1 i).2 j r).continuousOn.comp hcp (fun l hl =>
      ⟨(C.atlas.chart i).map_source hl,covector_ne C i (push_ne l x hn)⟩)
  have hsrc (r) : ContinuousOn (fun l => D.coord b (y l) (U.map l x w) r) S := by
    apply ((U.smooth x b (D.coord x x w) r).continuousOn.comp
      (continuous_id.prodMk continuous_const).continuousOn
      (fun l hl => ⟨D.covers x,(hp l hl).1.2⟩)).congr
    intro l _
    simp [y]
  have hdst (j) : ContinuousOn (fun l => T.coord b (y l) (t l) j) S := by
    apply (continuousOn_finsetSum Finset.univ (fun r _ => (hmat j r).mul (hsrc r))).congr
    intro l hl
    unfold t b
    exact congrFun (hr i _ hl _ (push_ne l x hn) (U.map l x w)) j
  apply continuousOn_pi.mpr
  intro j
  have he (r : Fin T.rank) := (inverse_entry V x b (Pi.single r 1) j).mono
    (show S ⊆ _ from fun l hl => (hp l hl).2)
  apply (continuousOn_finsetSum Finset.univ (fun r _ => (hdst r).mul (he r))).congr
  intro l _
  have heq := pi_eq_sum_univ' (T.coord b (y l) (t l))
  have hh := congrArg (fun u => T.coord x x ((V.map l x).symm ((T.coord b (y l)).symm u)) j) heq
  simp only [LinearEquiv.symm_apply_apply,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul] at hh
  exact hh

section IntegralSymbol
variable [MeasurableSpace K.G] [BorelSpace K.G] (μ : Measure K.G) [IsProbabilityMeasure μ]

theorem orbit_integrable {P : Action D T} {a : Symbol D T} (ha : PrincipalSymbol 1 P a)
    (x : M) (ξ : Cotangent M x) (hn : ξ ≠ 0) (w : D.fiber x) :
    Integrable (fun k => T.coord x x (symbolOrbit U V a x ξ w k)) μ :=
  (orbit_continuous U V ha x ξ hn w).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

def meanSymbol (a : Symbol D T) : Symbol D T := by
  classical
  intro x ξ
  by_cases h : ξ ≠ 0 ∧ ∃ P, PrincipalSymbol 1 P a
  · have hi := orbit_integrable U V μ h.2.choose_spec x ξ h.1
    refine (T.coord x x).symm.toLinearMap.comp
      ({ toFun := fun w => ∫ k, T.coord x x (symbolOrbit U V a x ξ w k) ∂μ
         map_add' := ?_
         map_smul' := ?_ } : D.fiber x →ₗ[ℂ] (Fin T.rank → ℂ))
    · intro w v
      rw [← integral_add (hi w) (hi v)]
      simp [symbolOrbit]
    · intro c w
      simp [symbolOrbit,integral_smul]
  · exact 0

theorem mean_formula {P : Action D T} {a : Symbol D T} (ha : PrincipalSymbol 1 P a)
    (x : M) (ξ : Cotangent M x) (hn : ξ ≠ 0) (w : D.fiber x) :
    T.coord x x (meanSymbol U V μ a x ξ w) =
      ∫ k, T.coord x x (symbolOrbit U V a x ξ w k) ∂μ := by
  have h : ξ ≠ 0 ∧ ∃ P, PrincipalSymbol 1 P a := ⟨hn,P,ha⟩
  simp [meanSymbol,h]
  rfl

theorem mean_estimate (hM : Closed M)
    {P : Action D T} {σ Q a} (ha : Approximation P σ Q a)
    (hσ : SymbolIntertwines U V σ) (g : CotNorm M) (u : BundleNorm D) (v : BundleNorm T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε ∈ Ioo (0:ℝ) 1,
      CosphereBound g u v (meanSymbol U V μ (a ε) - σ) (C * ε) :=
  cosphere_average U V hM μ ha hσ _ (fun ε he => orbit_integrable U V μ (ha.2.1 ε he))
    (fun ε he => mean_formula U V μ (ha.2.1 ε he)) g u v
end IntegralSymbol

open TopologicalSpace
def probability (K : CompactGroup) [MeasurableSpace K.G] [BorelSpace K.G] : Measure K.G :=
  Measure.haarMeasure (⟨⟨univ,isCompact_univ⟩,by simp⟩ : PositiveCompacts K.G)

instance (K : CompactGroup) [MeasurableSpace K.G] [BorelSpace K.G] :
    IsProbabilityMeasure (probability K) :=
  ⟨Measure.haarMeasure_self (K₀ := (⟨⟨univ,isCompact_univ⟩,by simp⟩ : PositiveCompacts K.G))⟩

instance (K : CompactGroup) [MeasurableSpace K.G] [BorelSpace K.G] :
    Measure.IsMulLeftInvariant (probability K) := by unfold probability; infer_instance

theorem probability_unique [MeasurableSpace K.G] [BorelSpace K.G] (μ : Measure K.G)
    [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant μ] :
    μ = probability K := by
  let W : PositiveCompacts K.G := ⟨⟨univ,isCompact_univ⟩,by simp⟩
  have h : μ W = 1 := measure_univ
  exact (Measure.haarMeasure_unique μ W).trans (by rw [h,one_smul]; rfl)

theorem conjugate_error (P Q : Action D T) (hP : Intertwines U V P)
    (s : D.sections) (k : K.G) :
    conjugate U V (P - Q) s k = P s - conjugate U V Q s k := by
  simp only [conjugate,LinearMap.sub_apply,map_sub,(intertwines_iff U V P).mp hP,
    ← translate_mul,mul_inv_cancel,translate_one]

section Extensions
variable {δ : PositiveDensity M} (ν : Sobolev.DensityMeasure δ)
  {I : Sobolev.Partition D univ} {O : Sobolev.Partition T univ} {s : ℝ}
  (A : Sobolev.Scale.Model δ I s) (B : Sobolev.Scale.Model δ O (s-1))

def invariantExtension (l : A.V ≃L[ℂ] A.V) (u : K.G → A.V ≃ₗᵢ[ℂ] A.V) :=
  ∀ g, ExtendsAction ν A A (translate U g) (changeNorm l.symm l.symm
    (u g).toContinuousLinearEquiv.toContinuousLinearMap)

theorem conjugate_extension (l : A.V ≃L[ℂ] A.V) (m : B.V ≃L[ℂ] B.V)
    (u : K.G → A.V ≃ₗᵢ[ℂ] A.V) (v : K.G → B.V ≃ₗᵢ[ℂ] B.V)
    (hu : invariantExtension U ν A l u) (hv : invariantExtension V ν B m v)
    (Q : Action D T) (L : A.V →L[ℂ] B.V) (hl : ExtendsAction ν A B Q L)
    (f : D.sections) (x : A.V) (hx : Sobolev.Scale.Regular ν f.val (A.e.symm x).val) (k : K.G) :
    Sobolev.Scale.Regular ν (conjugate U V Q f k).val
      (B.e.symm (m.symm (v k (m (L (l.symm (u k⁻¹ (l x)))))))).val :=
  hv k _ _ (hl _ _ (hu k⁻¹ f x hx))
end Extensions

section Weak
open Sobolev Sobolev.Scale
variable {δ : PositiveDensity M} {O : Sobolev.Partition T univ} {s : ℝ}
  (B : Sobolev.Scale.Model δ O s)

theorem weighted_ext (x y : B.V) (he : ∀ j i ξ,
    weighted O s (B.e.symm x).val j i ξ = weighted O s (B.e.symm y).val j i ξ) :
    x = y := by
  have hz : hNorm O s (B.e.symm (x-y)).val = 0 := by
    have hw (j i) : weighted O s (B.e.symm (x-y)).val j i = 0 := by
      funext ξ
      have h := he j i ξ
      unfold weighted transform at h ⊢
      rw [sub_eq_add_neg x y,← neg_one_smul ℂ y]
      have hc : complexify (K := ℂ) = id := by funext c; rfl
      simp only [B.action,hc,id_eq,Pi.zero_apply] at h ⊢
      linear_combination h
    simp [hNorm,hw]
  rw [B.norm,B.e.apply_symm_apply,ENNReal.ofReal_eq_zero] at hz
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hz (norm_nonneg _)))

variable [MeasurableSpace K.G] [BorelSpace K.G] (μ : Measure K.G)
  [IsProbabilityMeasure μ]

theorem weak_integral (hM : Closed M) (f : K.G → B.V) (hf : Continuous f) (y : B.V)
    (hi : ∀ φ, Integrable (fun k => (B.e.symm (f k)).val.act φ) μ)
    (hy : ∀ φ, (B.e.symm y).val.act φ = ∫ k, (B.e.symm (f k)).val.act φ ∂μ) :
    y = ∫ k, f k ∂μ := by
  apply weighted_ext B
  intro j i ξ
  obtain ⟨L,hL⟩ := weighted_eval hM B s j i ξ
  rw [← hL (∫ k, f k ∂μ), ← L.integral_comp_comm
    (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  simp_rw [hL]
  have hc : complexify (K := ℂ) = id := by funext c; rfl
  simp only [weighted,transform,hc,id_eq,hy]
  rw [integral_const_mul, integral_sub (hi _) ((hi _).const_mul _), integral_const_mul]

local instance bMeas (M : Manifold) : MeasurableSpace M := borel M
local instance (M : Manifold) : BorelSpace M := ⟨rfl⟩

theorem finite_density (hM : Closed M) (ν : DensityMeasure δ) : IsFiniteMeasure ν.μ := by
  let := hM.1
  suffices IsLocallyFiniteMeasure ν.μ from inferInstance
  constructor
  intro a
  let c := openChart hM a
  obtain ⟨S,hS,ha,hs⟩ := exists_compact_subset c.open_source (show a ∈ c.source from
    mem_extChartAt_source a)
  refine ⟨S,mem_interior_iff_mem_nhds.mp ha,?_⟩
  have hi := hS.image_of_continuousOn (c.continuousOn.mono hs)
  have hc : AEMeasurable c (ν.μ.restrict c.source) :=
    c.continuousOn.aemeasurable c.open_source.measurableSet
  let r := fun y => rho δ a (c.symm y)
  have hr : ContinuousOn r (c '' S) :=
    ((rho_smooth δ a).continuousOn.comp c.continuousOn_symm c.mapsTo_symm).mono
      (image_subset_iff.mpr (fun _ h => c.map_source (hs h)))
  have hle : ν.μ S ≤ Measure.map c (ν.μ.restrict c.source) (c '' S) := by
    rw [Measure.map_apply_of_aemeasurable hc hi.measurableSet,
      Measure.restrict_apply' c.open_source.measurableSet]
    exact measure_mono (fun x hx => ⟨mem_image_of_mem c hx,hs hx⟩)
  refine lt_of_le_of_lt hle ?_
  change Measure.map (chart a) (ν.μ.restrict (chart a).source) _ < _
  rw [ν.formula,withDensity_apply _ hi.measurableSet]
  exact lt_of_le_of_lt (lintegral_mono (fun y => Real.ofReal_le_enorm (r y)))
    (hr.integrableOn_compact hi (μ := volume.restrict (chart a).target)).2

def JointSection (H : K.G → T.sections) :=
  ∀ a j, ContinuousOn (fun p : K.G × M =>
    T.coord a p.2 ((H p.1).val p.2) j) (univ ×ˢ T.patch a)

omit [MeasurableSpace K.G] [BorelSpace K.G] in
theorem joint_pairing (H : K.G → T.sections) (h : JointSection H)
    (φ : DualField T) (hφ : Test T univ φ) :
    Continuous (fun p : K.G × M => φ p.2 ((H p.1).val p.2)) := by
  rw [← continuousOn_univ]
  apply continuousOn_of_locally_continuousOn
  intro p _
  let a := p.2
  refine ⟨univ ×ˢ T.patch a,isOpen_univ.prod (T.opened a),⟨trivial,T.covers a⟩,?_⟩
  rw [univ_inter]
  have hc (i : Fin T.rank) := ((hφ.2.2 a (Pi.single i 1)).continuousOn.comp
    continuous_snd.continuousOn (show MapsTo Prod.snd ((univ : Set K.G) ×ˢ T.patch a)
      (T.patch a) from fun _ h => h.2))
  apply (continuousOn_finsetSum Finset.univ (fun i _ => (h a i).mul (hc i))).congr
  intro q _
  have eq := congrArg (fun v => φ q.2 ((T.coord a q.2).symm v))
    (pi_eq_sum_univ' (T.coord a q.2 ((H q.1).val q.2)))
  simp only [LinearEquiv.symm_apply_apply,map_sum,map_smul,smul_eq_mul] at eq
  exact eq

theorem regular_integral (hM : Closed M) (ν : DensityMeasure δ)
    (H : K.G → T.sections) (h : JointSection H) (R : T.sections)
    (hr : ∀ x, T.coord x x (R.val x) = ∫ k, T.coord x x ((H k).val x) ∂μ)
    (f : K.G → B.V) (hf : Continuous f)
    (hreg : ∀ k, Regular ν (H k).val (B.e.symm (f k)).val) :
    Regular ν R.val (B.e.symm (∫ k, f k ∂μ)).val := by
  let := hM.1
  let := finite_density hM ν
  obtain ⟨e,_,he⟩ := Quantize.smoothMap hM ν B
  apply (he _ _).mpr
  have eq (φ : DualField T) : Integrable (fun k => (B.e.symm (f k)).val.act φ) μ ∧
      (B.e.symm (e R)).val.act φ = ∫ k, (B.e.symm (f k)).val.act φ ∂μ := by
    by_cases ht : Test T univ φ
    · have h1 (k) := hreg k φ ht
      have h2 := (he R _).mpr rfl φ ht
      simp only [h1,h2,regularAction,Measure.restrict_univ]
      have hi := (joint_pairing H h φ ht).integrable_of_hasCompactSupport
        (μ := μ.prod ν.μ) (HasCompactSupport.of_compactSpace _)
      refine ⟨hi.integral_prod_left,?_⟩
      rw [integral_integral_swap hi]
      apply integral_congr_ae
      filter_upwards with x
      let L := ((φ x).comp (T.coord x x).symm.toLinearMap).toContinuousLinearMap
      have hc : Continuous (fun k => T.coord x x ((H k).val x)) :=
        continuous_pi fun j => continuousOn_univ.mp
          ((h x j).comp (continuous_id.prodMk continuous_const).continuousOn
            (fun _ _ => ⟨trivial,T.covers x⟩))
      have heq := congrArg L (hr x)
      rw [← L.integral_comp_comm
        (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))] at heq
      simpa [L] using heq
    · simp only [Distribution.outside _ φ ht,integral_zero]
      exact ⟨integrable_zero _ _ _,trivial⟩
  exact weak_integral B μ hM f hf (e R) (fun φ => (eq φ).1) (fun φ => (eq φ).2)
end Weak

section Transfer
variable {δ : PositiveDensity M} (ν : Sobolev.DensityMeasure δ)
  {I : Sobolev.Partition D univ} {O : Sobolev.Partition T univ} {s : ℝ}
  (A : Sobolev.Scale.Model δ I s) (B : Sobolev.Scale.Model δ O (s-1))

structure UnitaryModel where
  l : A.V ≃L[ℂ] A.V
  u : K.G → A.V ≃ₗᵢ[ℂ] A.V
  extendsTranslation : invariantExtension U ν A l u
  cont : Continuous (fun p : K.G × A.V => u p.1 p.2)
  mul : ∀ g h x, u (g*h) x = u g (u h x)

theorem transfer (hM : Closed M) (hav : LiftApproximation.Spec.averaging)
    [MeasurableSpace K.G] [BorelSpace K.G] (X : UnitaryModel U ν A) (Y : UnitaryModel V ν B)
    (Q R : Action D T) (h : ∀ f, JointSection (conjugate U V Q f))
    (hr : ∀ f x, T.coord x x ((R f).val x) =
      ∫ k, T.coord x x ((conjugate U V Q f k).val x) ∂probability K)
    (L : A.V →L[ℂ] B.V) (hl : ExtendsAction ν A B Q L) :
    ∃ N, ExtendsAction ν A B R N ∧
      (∀ (μ : Measure K.G) [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant μ],
        ∀ x, Y.l (N (X.l.symm x)) =
          ∫ k, Y.u k (Y.l (L (X.l.symm (X.u k⁻¹ x)))) ∂μ) ∧
      ‖changeNorm X.l Y.l N‖ ≤ ‖changeNorm X.l Y.l L‖ := by
  obtain ⟨N,hN,_,hn⟩ := strong_average X.l Y.l hav (probability K) X.u Y.u
    X.cont Y.cont X.mul Y.mul L
  refine ⟨N,?_,fun μ _ _ => by rw [probability_unique μ]; exact hN,hn⟩
  intro f x hx
  let F := fun k => Y.u k (Y.l (L (X.l.symm (X.u k⁻¹ (X.l x)))))
  have hc : Continuous F := Y.cont.comp (continuous_id.prodMk (Y.l.continuous.comp
    (L.continuous.comp (X.l.symm.continuous.comp
      (X.cont.comp (continuous_inv.prodMk continuous_const))))))
  have he : N x = ∫ k, Y.l.symm (F k) ∂probability K := by
    rw [Y.l.symm.integral_comp_comm]
    have hnx := hN (X.l x)
    rw [ContinuousLinearEquiv.symm_apply_apply] at hnx
    exact (Y.l.symm_apply_eq.mpr hnx.symm).symm
  rw [he]
  exact regular_integral B (probability K) hM ν _ (h f) (R f) (hr f) _
    (Y.l.symm.continuous.comp hc) (conjugate_extension U V ν A B X.l Y.l X.u Y.u
      X.extendsTranslation Y.extendsTranslation Q L hl f x hx)
end Transfer

def Unitarizable : Prop :=
  ∀ {δ : PositiveDensity M} (ν : Sobolev.DensityMeasure δ)
    {I : Sobolev.Partition D univ} {s : ℝ} (A : Sobolev.Scale.Model δ I s),
      Nonempty (UnitaryModel U ν A)

section Assembly
local instance groupMeas (K : CompactGroup) : MeasurableSpace K.G := borel K.G
local instance (K : CompactGroup) : BorelSpace K.G := ⟨rfl⟩

theorem error_average (P Q R : Action D T) (hP : Intertwines U V P)
    (h : ∀ f, JointSection (conjugate U V Q f))
    (hr : ∀ f x, T.coord x x ((R f).val x) =
      ∫ k, T.coord x x ((conjugate U V Q f k).val x) ∂probability K) :
    (∀ f, JointSection (conjugate U V (P-Q) f)) ∧
    ∀ f x, T.coord x x (((P-R) f).val x) =
      ∫ k, T.coord x x ((conjugate U V (P-Q) f k).val x) ∂probability K := by
  constructor
  · intro f b j
    simp only [conjugate_error U V P Q hP,Submodule.coe_sub,Pi.sub_apply,map_sub]
    exact (((P f).property b j).continuousOn.comp continuous_snd.continuousOn
      (fun _ hp => ⟨trivial,hp.2⟩)).sub (h f b j)
  · intro f x
    have hc : Continuous (fun k => T.coord x x ((conjugate U V Q f k).val x)) :=
      continuous_pi fun j => continuousOn_univ.mp
        ((h f x j).comp (continuous_id.prodMk continuous_const).continuousOn
          (fun _ _ => ⟨trivial,T.covers x⟩))
    simp only [conjugate_error U V P Q hP,LinearMap.sub_apply,Submodule.coe_sub,
      Pi.sub_apply,map_sub,hr]
    rw [integral_sub (integrable_const _)
      (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    simp

theorem assemble (hM : Closed M) (hav : LiftApproximation.Spec.averaging)
    (hU : Unitarizable U) (hV : Unitarizable V)
    {P : Action D T} {σ Q a} (hp : Intertwines U V P)
    (hσ : SymbolIntertwines U V σ) (ha : Approximation P σ Q a)
    (R : ℝ → Action D T)
    (h : ∀ ε ∈ Ioo (0:ℝ) 1, ∀ f, JointSection (conjugate U V (Q ε) f))
    (hr : ∀ ε ∈ Ioo (0:ℝ) 1, ∀ f x, T.coord x x ((R ε f).val x) =
      ∫ k, T.coord x x ((conjugate U V (Q ε) f k).val x) ∂probability K)
    (hclass : ∀ ε ∈ Ioo (0:ℝ) 1, PrincipalSymbol 1 (R ε)
      (meanSymbol U V (probability K) (a ε))) : Average U V P σ Q a := by
  have err (ε) (he : ε ∈ Ioo (0:ℝ) 1) :=
    error_average U V P (Q ε) (R ε) hp (h ε he) (hr ε he)
  refine ⟨hp,R,fun ε => meanSymbol U V (probability K) (a ε),sectionAction U,
    ⟨ha.1,hclass,mean_estimate U V (probability K) hM ha hσ,?_⟩,translates U,
    fun ε he => integral_intertwines U V (probability K) (Q ε) (R ε) (hr ε he),?_,?_⟩
  · intro δ ν I O s A B
    obtain ⟨X⟩ := hU ν A
    obtain ⟨Y⟩ := hV ν B
    obtain ⟨C,hC,he⟩ := ha.2.2.2 ν A B
    refine ⟨‖Y.l.symm.toContinuousLinearMap‖ * (‖Y.l.toContinuousLinearMap‖ *
      (C * ‖X.l.symm.toContinuousLinearMap‖) * ‖X.l.toContinuousLinearMap‖),
      by positivity,fun ε hε => ?_⟩
    obtain ⟨L,hl,hb⟩ := he ε hε
    obtain ⟨N,hn,_,hN⟩ := transfer U V ν A B hM hav X Y _ _ (err ε hε).1 (err ε hε).2 L hl
    exact ⟨N,hn,original_bound X.l Y.l C ε L N hb hN⟩
  · intro μ _ _ ε he x
    rw [probability_unique μ]
    exact ⟨fun f => hr ε he f x,mean_formula U V (probability K) (ha.2.1 ε he) x⟩
  · intro δ ν I O s A B
    obtain ⟨X⟩ := hU ν A
    obtain ⟨Y⟩ := hV ν B
    refine ⟨X.l,Y.l,sectionAction V,X.u,Y.u,translates V,X.extendsTranslation,
      Y.extendsTranslation,X.cont,Y.cont,fun ε he => ?_⟩
    obtain ⟨_,_,hb⟩ := ha.2.2.2 ν A B
    obtain ⟨L,hl,_⟩ := hb ε he
    obtain ⟨N,hn,hint,hN⟩ := transfer U V ν A B hM hav X Y _ _ (err ε he).1 (err ε he).2 L hl
    exact ⟨L,N,hl,hn,hint,hN⟩
end Assembly

section Products
variable {d : BundleData} (G : ProductAction d)
include G in
theorem other_cutoff (j : Fin d.P.n) (hj : j ≠ G.i) (x : d.X) : d.P.φ j x = 0 := by
  have le : (d.P.φ j x)^2 + (d.P.φ G.i x)^2 ≤ ∑ l, (d.P.φ l x)^2 := by
    have h := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun l => (d.P.φ l x)^2) (Finset.subset_univ ({j,G.i} : Finset _))
      (fun _ _ _ => sq_nonneg _)
    simpa [hj] using h
  rw [d.P.squares,G.unit] at le
  nlinarith [sq_nonneg (d.P.φ j x)]

theorem col_zero {K : CompactGroup} {X F : Manifold} {P : Principal K X} {r : BaseAction K F}
    {Z : Associated P r M} {E : SmoothBundle X ℂ} {V : SmoothBundle F ℂ}
    {L : LinearAction r V} (C : Coeff Z E L)
    (i : Fin P.n) (x : X) (hx : x ∈ P.U i) (y : F)
    (w : C.total.fiber (Z.enter i (x,y)))
    (hw : ∀ l, C.col i x hx y y w l = 0) : w = 0 := by
  apply (C.cols y (P.sec i x) y).injective
  erw [map_zero]
  funext l
  have hcast (t : X) (he : t = x) (v : E.fiber t) (hv : (he ▸ v : E.fiber x) = 0) :
      v = 0 := by subst t; exact hv
  exact hcast _ (P.proj i x hx) _ (hw l)

theorem horizontal_product {H W} (hl : SliceLift d H W) (s : d.D.total.sections) :
    HorizontalFormula d d.A s (H s) G.i := by
  obtain ⟨u,hu,hf⟩ := hl.1 s
  rw [hu,Fintype.sum_eq_single G.i]
  · exact hf G.i
  intro i hi
  apply Subtype.ext
  funext m
  by_cases h : m ∈ d.Z.region i
  · rw [← LiftBundleGeometry.Results.enter_leave d.Z i m h]
    apply col_zero d.H i (d.Z.base m) h (d.Z.read i m)
    intro l
    obtain ⟨v,_,hv⟩ := (hf i).2 (d.Z.read i m) (d.Z.read i m) l
    erw [(hv _ h).2,other_cutoff G i hi]
    simp
  · exact (hf i).1 m h

theorem horizontal_symbol_product {h w} (hl : LiftedSymbol d h w)
    (x : d.X) (hx : x ∈ d.P.U G.i) (y b : d.F) (l : Fin d.V.rank)
    (ξ : Cotangent d.M (d.Z.enter G.i (x,y))) (v : d.D.total.fiber (d.Z.enter G.i (x,y))) :
    d.H.col G.i x hx y b (h _ ξ v) l =
      zeroAxis d.α x (HorizontalCov d.Z G.i x y ξ) (d.D.col G.i x hx y b v l) := by
  obtain ⟨u,hu,hf⟩ := hl.1
  rw [hu,Fintype.sum_eq_single G.i]
  · rw [(hf G.i).2 x hx y b l ξ v,G.unit]
    simp
  intro i hi
  funext m
  by_cases hm : m ∈ d.Z.region i
  · rw [← LiftBundleGeometry.Results.enter_leave d.Z i m hm]
    funext η
    apply LinearMap.ext
    intro t
    apply col_zero d.H i (d.Z.base m) hm (d.Z.read i m)
    intro j
    erw [(hf i).2 _ hm _ _ j η t,other_cutoff G i hi]
    simp
  · exact funext ((hf i).1 m hm)
end Products
end IndexGeometry.GEO12.LiftAveraging

namespace IndexGeometry.GEO12.LiftAveraging
open Set Psi LiftBundleGeometry
noncomputable section
section Tensor
variable {K J : CompactGroup} {M X F : Manifold} {P : Principal K X} {r : BaseAction K F}
    {Z : Associated P r M} {E : SmoothBundle X ℂ} {V : SmoothBundle F ℂ}
    {L : LinearAction r V} (C : Coeff Z E L)

def reindex (E : SmoothBundle X ℂ) {x y : X} (h : x = y) : E.fiber x ≃ₗ[ℂ] E.fiber y := by
  subst y
  exact LinearEquiv.refl _ _

theorem reindex_apply {x y : X} (h : x = y) (v : E.fiber x) :
    reindex E h v = (h ▸ v : E.fiber y) := by subst y; rfl

theorem reindex_val {x y : X} (h : x = y) (s : ∀ z, E.fiber z) :
    reindex E h (s x) = s y := by subst y; rfl

theorem reindex_coord {x y : X} (h : x = y) (a : X) (v : E.fiber x) :
    E.coord a y (reindex E h v) = E.coord a x v := by subst y; rfl

variable (i : Fin P.n) (x : X) (hx : x ∈ P.U i) (y : F)

def columns (b : F) : C.total.fiber (Z.enter i (x,y)) ≃ₗ[ℂ] (Fin V.rank → E.fiber x) :=
  (C.cols b (P.sec i x) y).trans (LinearEquiv.piCongrRight fun _ => reindex E (P.proj i x hx))

theorem columns_apply (b : F) (w : C.total.fiber (Z.enter i (x,y))) (l : Fin V.rank) :
    columns C i x hx y b w l = C.col i x hx y b w l :=
  reindex_apply (P.proj i x hx) _

abbrev rows (a : X) : C.total.fiber (Z.enter i (x,y)) ≃ₗ[ℂ] (Fin E.rank → V.fiber y) :=
  C.rows a (P.sec i x) y

theorem rectangle (a : X) (b : F) (w : C.total.fiber (Z.enter i (x,y))) (k l) :
    V.coord b y (rows C i x y a w k) l = E.coord a x (columns C i x hx y b w l) k :=
  (C.rectangle a b (P.sec i x) y w k l).trans
    (congrFun (reindex_coord (E := E) (P.proj i x hx) a _) k).symm

theorem pure_rows (w : C.total.fiber (Z.enter i (x,y))) (u : E.fiber x) (v : V.fiber y)
    (h : Pure C i x hx y w u v) (a : X) (k : Fin E.rank) :
    rows C i x y a w k = E.coord a x u k • v := by
  apply (V.coord y y).injective
  funext l
  rw [rectangle C i x hx,columns_apply,h,map_smul,map_smul,Pi.smul_apply,Pi.smul_apply]
  exact mul_comm _ _

theorem pure_of_rows (w : C.total.fiber (Z.enter i (x,y))) (u : E.fiber x) (v : V.fiber y)
    (a : X) (h : ∀ k, rows C i x y a w k = E.coord a x u k • v) :
    Pure C i x hx y w u v := by
  intro b l
  apply (E.coord a x).injective
  funext k
  rw [← columns_apply,← rectangle,h,map_smul,map_smul,Pi.smul_apply,Pi.smul_apply]
  exact mul_comm _ _

theorem pure_of_columns (w : C.total.fiber (Z.enter i (x,y))) (u : E.fiber x) (v : V.fiber y)
    (b : F) (h : ∀ l, columns C i x hx y b w l = V.coord b y v l • u) :
    Pure C i x hx y w u v := by
  apply pure_of_rows C i x hx y w u v x
  intro k
  apply (V.coord b y).injective
  funext l
  rw [rectangle C i x hx,h,map_smul,map_smul,Pi.smul_apply,Pi.smul_apply]
  exact mul_comm _ _

def basisVector (E : SmoothBundle X ℂ) (x : X) (k : Fin E.rank) : E.fiber x :=
  (E.coord x x).symm (Pi.single k 1)

theorem expand_fiber {W H : Type} [AddCommGroup W] [Module ℂ W] [AddCommGroup H] [Module ℂ H]
    {n : ℕ} (B : W ≃ₗ[ℂ] (Fin n → H)) (w : W) :
    w = ∑ k, B.symm (fun l => ((Pi.single k 1 : Fin n → ℂ) l) • B w k) := by
  apply B.injective
  rw [map_sum]
  funext j
  simp only [Finset.sum_apply,LinearEquiv.apply_symm_apply]
  rw [Fintype.sum_eq_single j]
  · simp
  · intro k hk
    simp [Pi.single_eq_of_ne (Ne.symm hk)]

variable {a : BaseAction J X} {b : BaseAction J F} {c : BaseAction J M}
    {i : Fin P.n} {hi : P.U i = univ}
    {e : LinearAction a E} {f : LinearAction b V} {t : LinearAction c C.total}
    {hp : ∀ g x y, c.act g (Z.enter i (x,y)) = Z.enter i (a.act g x,b.act g y)}

def entry {N : Manifold} {z : BaseAction J N} {W : SmoothBundle N ℂ} (U : LinearAction z W)
    (g : J.G) (x : N) (l k : Fin W.rank) : ℂ :=
  W.coord (z.act g x) (z.act g x) (U.map g x (basisVector W x k)) l

def productMap (t : LinearAction c C.total)
    (hp : ∀ g x y, c.act g (Z.enter i (x,y)) = Z.enter i (a.act g x,b.act g y))
    (g : J.G) (x : X) (y : F) :=
  (t.map g (Z.enter i (x,y))).trans (reindex C.total (hp g x y))

theorem columns_action (law : TensorAction C i hi e f t hp) (g : J.G) (x : X)
    (hx : x ∈ P.U i) (hx' : a.act g x ∈ P.U i) (y : F)
    (w : C.total.fiber (Z.enter i (x,y))) (l : Fin V.rank) :
    columns C i _ hx' (b.act g y) (b.act g y) (productMap C t hp g x y w) l =
      ∑ j, entry f g y l j • e.map g x (columns C i x hx y y w j) := by
  let B := columns C i x hx y y
  conv_lhs => rw [expand_fiber B w]
  rw [map_sum,map_sum,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  let q := B.symm (fun l => (Pi.single j 1 : Fin _ → ℂ) l • B w j)
  have hq : Pure C i x hx y q (B w j) (basisVector V y j) := by
    apply pure_of_columns C i x hx y _ _ _ y
    intro l
    change B q l = _
    simp [q,basisVector]
  rw [columns_apply]
  unfold productMap
  rw [LinearEquiv.trans_apply,reindex_apply]
  exact law g x y q _ _ hq _ l

theorem rows_action (law : TensorAction C i hi e f t hp) (g : J.G) (x : X) (y : F)
    (w : C.total.fiber (Z.enter i (x,y))) (l : Fin E.rank) :
    rows C i (a.act g x) (b.act g y) (a.act g x) (productMap C t hp g x y w) l =
      ∑ j, entry e g x l j • f.map g y (rows C i x y x w j) := by
  let B := rows C i x y x
  conv_lhs => rw [expand_fiber B w]
  rw [map_sum,map_sum,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  let q := B.symm (fun l => (Pi.single j 1 : Fin _ → ℂ) l • B w j)
  have hq : Pure C i x (by rw [hi]; trivial) y q (basisVector E x j) (B w j) := by
    apply pure_of_rows C i x _ y _ _ _ x
    intro l
    change B q l = _
    simp [q,basisVector]
  unfold productMap
  rw [LinearEquiv.trans_apply,reindex_apply]
  exact pure_rows C i _ _ _ _ _ _ (law g x y q _ _ hq) _ l

end Tensor

section ProductLifts

theorem slice_matrix {J : CompactGroup} {X : Manifold} {a : BaseAction J X}
    {E E' : SmoothBundle X ℂ} {e : LinearAction a E} {e' : LinearAction a E'}
    {A : Action E E'} (he : Intertwines e e' A)
    (g : J.G) {n : ℕ} (c : Fin n → ℂ) (u : Fin n → E.sections) (v : E.sections)
    (h : ∀ x, v.val (a.act g x) = ∑ j, c j • e.map g x ((u j).val x)) (x : X) :
    (A v).val (a.act g x) = ∑ j, c j • e'.map g x ((A (u j)).val x) := by
  have ht : Translates e g (∑ j, c j • u j) v := by
    intro y
    rw [h]
    simp only [Submodule.coe_sum,Submodule.coe_smul_of_tower,Finset.sum_apply,
      Pi.smul_apply,map_sum,map_smul]
  rw [he g _ v ht x]
  simp only [map_sum,map_smul,Submodule.coe_sum,Submodule.coe_smul_of_tower,Finset.sum_apply,
    Pi.smul_apply]

variable {d : BundleData} (G : ProductAction d)
theorem in_chart (x : d.X) : x ∈ d.P.U G.i := by rw [G.globalChart]; trivial

theorem product_onto (m : d.M) : ∃ x y, d.Z.enter G.i (x,y) = m := by
  refine ⟨d.Z.base m,d.Z.read G.i m,?_⟩
  exact LiftBundleGeometry.Results.enter_leave d.Z G.i m (in_chart G _)

theorem horizontal_slices {H W} (hl : SliceLift d H W) (s : d.D.total.sections)
    (y : d.F) (l : Fin d.V.rank) :
    ∃ u : d.E.sections, ∀ x,
      u.val x = columns d.D G.i x (in_chart G x) y y (s.val _) l ∧
      (d.A u).val x = columns d.H G.i x (in_chart G x) y y ((H s).val _) l := by
  obtain ⟨u,_,hu⟩ := (horizontal_product G hl s).2 y y l
  refine ⟨u,fun x => ?_⟩
  obtain ⟨ha,hb⟩ := hu x (in_chart G x)
  rw [G.unit,Complex.ofReal_one,one_smul] at ha hb
  rw [columns_apply,columns_apply]
  exact ⟨ha,hb.symm⟩

theorem vertical_slices {H W} (hl : SliceLift d H W) (s : d.D.total.sections)
    (x : d.X) (k : Fin d.E.rank) :
    ∃ v : d.V.sections, ∀ y,
      v.val y = rows d.D G.i x y x (s.val _) k ∧
      (d.B v).val y = rows d.W G.i x y x ((W s).val _) k := by
  obtain ⟨v,hv,hb⟩ := hl.2 s (d.P.sec G.i x) x k
  exact ⟨v,fun y => ⟨hv y,hb y⟩⟩

theorem translated_at {T : SmoothBundle d.M ℂ} {t : LinearAction G.z T}
    {g : G.group.G} {s s' : T.sections} (ht : Translates t g s s') (x : d.X) (y : d.F) :
    s'.val (d.Z.enter G.i (G.x.act g x,G.y.act g y)) =
      reindex T (G.product g x y) (t.map g _ (s.val _)) := by
  rw [← ht,reindex_val]

theorem test_at {T : SmoothBundle d.M ℂ} {t : LinearAction G.z T}
    {g : G.group.G} {s s' : T.sections}
    (h : ∀ x y, s'.val (d.Z.enter G.i (G.x.act g x,G.y.act g y)) =
      reindex T (G.product g x y) (t.map g _ (s.val _))) : Translates t g s s' := by
  intro m
  obtain ⟨x,y,rfl⟩ := product_onto G m
  apply (reindex T (G.product g x y)).injective
  rw [reindex_val,h]

theorem horizontal_intertwines {H W} (hl : SliceLift d H W) :
    Intertwines G.src G.hor H := by
  intro g s t ht
  apply test_at G
  intro x y
  apply (columns d.H G.i _ (in_chart G _) (G.y.act g y) (G.y.act g y)).injective
  funext l
  choose u hu using horizontal_slices G hl s y
  obtain ⟨v,hv⟩ := horizontal_slices G hl t (G.y.act g y) l
  have aux (p : d.X) :
      v.val (G.x.act g p) = ∑ j, entry G.f g y l j • G.e.map g p ((u j).val p) := by
    rw [(hv _).1, translated_at G ht]
    simp_rw [fun j => (hu j p).1]
    exact columns_action d.D G.srcLaw g p (in_chart G p) (in_chart G _) y (s.val _) l
  refine (hv _).2.symm.trans ((slice_matrix G.eqA g _ u v aux x).trans ?_)
  simp_rw [fun j => (hu j x).2]
  exact (columns_action d.H G.horLaw g x (in_chart G x) (in_chart G _) y ((H s).val _) l).symm

theorem vertical_intertwines {H W} (hl : SliceLift d H W) :
    Intertwines G.src G.ver W := by
  intro g s t ht
  apply test_at G
  intro x y
  apply (rows d.W G.i (G.x.act g x) (G.y.act g y) (G.x.act g x)).injective
  funext l
  choose u hu using vertical_slices G hl s x
  obtain ⟨v,hv⟩ := vertical_slices G hl t (G.x.act g x) l
  have aux (p : d.F) :
      v.val (G.y.act g p) = ∑ j, entry G.e g x l j • G.f.map g p ((u j).val p) := by
    rw [(hv _).1, translated_at G ht]
    simp_rw [fun j => (hu j p).1]
    exact rows_action d.D G.srcLaw g x p (s.val _) l
  refine (hv _).2.symm.trans ((slice_matrix G.eqB g _ u v aux y).trans ?_)
  simp_rw [fun j => (hu j y).2]
  exact (rows_action d.W G.verLaw g x y ((W s).val _) l).symm

open scoped ContDiff
def castCov {N : Manifold} {x y : N} (h : x = y) (ξ : Cotangent N x) : Cotangent N y :=
  h ▸ ξ

theorem equal_pull {M X : Manifold} (f h : X → M) (he : f = h) (x : X)
    (ξ : Cotangent M (f x)) (v : Tangent X x) :
    castCov (congrFun he x) ξ (mfderiv X.model M.model h x v) =
      ξ (mfderiv X.model M.model f x v) := by
  subst h
  rfl

theorem square_pull {K : CompactGroup} {M X : Manifold}
    (u : BaseAction K X) (z : BaseAction K M) (g : K.G) (f h : X → M)
    (hf : Smooth X M f) (hh : Smooth X M h)
    (hc : ∀ x, z.act g (f x) = h (u.act g x)) (x : X) (ξ : Cotangent M (f x)) :
    (castCov (hc x) (pushCov (z := z) g (f x) ξ)).comp
      (mfderiv X.model M.model h (u.act g x)).toLinearMap =
    pushCov (z := u) g x (ξ.comp (mfderiv X.model M.model f x).toLinearMap) := by
  have hu : MDifferentiableAt X.model X.model (u.act g) x :=
    (baseEquiv u g).contMDiff.mdifferentiableAt (by simp)
  have hz : MDifferentiableAt M.model M.model (z.act g) (f x) :=
    (baseEquiv z g).contMDiff.mdifferentiableAt (by simp)
  ext w
  obtain ⟨v,rfl⟩ := ((baseEquiv u g).mfderivToContinuousLinearEquiv (by simp) x).surjective w
  have H := equal_pull (z.act g ∘ f) (h ∘ u.act g) (funext hc) x
    (pushCov (z := z) g (f x) ξ) v
  rw [mfderiv_comp x (hh.mdifferentiableAt (by simp)) hu,
    mfderiv_comp x hz (hf.mdifferentiableAt (by simp)),
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,push_apply] at H
  exact H.trans (push_apply (z := u) g x (ξ.comp (mfderiv X.model M.model f x).toLinearMap) v).symm

theorem horizontal_smooth (y : d.F) :
    Smooth d.X d.M (fun x => d.Z.enter G.i (x,y)) := by
  apply contMDiffOn_univ.mp
  exact (LiftBundleGeometry.Results.enter_smooth d.Z G.i).comp
    (contMDiffOn_id.prodMk contMDiffOn_const) (fun x _ => ⟨in_chart G x,trivial⟩)

theorem vertical_smooth (q : d.P.Q) : Smooth d.F d.M (d.Z.pair q) :=
  d.Z.smooth.comp (contMDiff_const.prodMk contMDiff_id)

theorem horizontal_push (g : G.group.G) (x : d.X) (y : d.F)
    (ξ : Cotangent d.M (d.Z.enter G.i (x,y))) :
    HorizontalCov d.Z G.i (G.x.act g x) (G.y.act g y)
      (castCov (G.product g x y) (pushCov (z := G.z) g _ ξ)) =
    pushCov (z := G.x) g x (HorizontalCov d.Z G.i x y ξ) :=
  square_pull G.x G.z g _ _ (horizontal_smooth G y) (horizontal_smooth G (G.y.act g y))
    (fun p => G.product g p y) x ξ

theorem vertical_push (g : G.group.G) (x : d.X) (y : d.F)
    (ξ : Cotangent d.M (d.Z.enter G.i (x,y))) :
    VerticalCov d.Z (d.P.sec G.i (G.x.act g x)) (G.y.act g y)
      (castCov (G.product g x y) (pushCov (z := G.z) g _ ξ)) =
    pushCov (z := G.y) g y (VerticalCov d.Z (d.P.sec G.i x) y ξ) :=
  square_pull G.y G.z g _ _ (vertical_smooth (d := d) (d.P.sec G.i x))
    (vertical_smooth (d := d) (d.P.sec G.i (G.x.act g x))) (G.product g x) y ξ

theorem axis_intertwines {J : CompactGroup} {N : Manifold} {a : BaseAction J N}
    {E E' : SmoothBundle N ℂ} {e : LinearAction a E} {e' : LinearAction a E'}
    {α : Symbol E E'} (h : SymbolIntertwines e e' α)
    (g : J.G) (x : N) (ξ : Cotangent N x) (v : E.fiber x) :
    zeroAxis α (a.act g x) (pushCov (z := a) g x ξ) (e.map g x v) =
      e'.map g x (zeroAxis α x ξ v) := by
  by_cases hn : ξ = 0
  · subst ξ
    have hz : pushCov (z := a) g x 0 = 0 := rfl
    simp [zeroAxis,hz]
  simp [zeroAxis,hn,push_ne (z := a) g x hn,h g x ξ hn v]

theorem symbol_reindex {N : Manifold} {D T : SmoothBundle N ℂ} (σ : Symbol D T)
    {x y : N} (h : x = y) (ξ : Cotangent N x) (v : D.fiber x) :
    reindex T h (σ x ξ v) = σ y (castCov h ξ) (reindex D h v) := by
  subst y
  rfl

theorem test_symbol {T : SmoothBundle d.M ℂ} (t : LinearAction G.z T)
    (σ : Symbol d.D.total T)
    (h : ∀ g x y ξ v, σ (d.Z.enter G.i (G.x.act g x,G.y.act g y))
      (castCov (G.product g x y) (pushCov (z := G.z) g _ ξ))
      (productMap d.D G.src G.product g x y v) =
      reindex T (G.product g x y) (t.map g _ (σ _ ξ v))) :
    SymbolIntertwines G.src t σ := by
  intro g m ξ _ v
  obtain ⟨x,y,rfl⟩ := product_onto G m
  apply (reindex T (G.product g x y)).injective
  rw [symbol_reindex]
  exact h g x y ξ v

theorem horizontal_value {h w} (hl : LiftedSymbol d h w) (x : d.X) (y : d.F)
    (ξ : Cotangent d.M (d.Z.enter G.i (x,y))) (v : d.D.total.fiber (d.Z.enter G.i (x,y)))
    (l : Fin d.V.rank) :
    columns d.H G.i x (in_chart G x) y y (h _ ξ v) l =
      zeroAxis d.α x (HorizontalCov d.Z G.i x y ξ)
        (columns d.D G.i x (in_chart G x) y y v l) := by
  rw [columns_apply,columns_apply,horizontal_symbol_product G hl]

theorem horizontal_symbol_intertwines {h w} (hl : LiftedSymbol d h w)
    (he : SymbolIntertwines G.e G.e' d.α) : SymbolIntertwines G.src G.hor h := by
  apply test_symbol G
  intro g x y ξ v
  apply (columns d.H G.i _ (in_chart G _) (G.y.act g y) (G.y.act g y)).injective
  funext l
  change _ = columns d.H G.i _ (in_chart G _) _ _ (productMap d.H G.hor G.product
    g x y (h _ ξ v)) l
  rw [horizontal_value G hl,horizontal_push,
    columns_action d.D G.srcLaw g x (in_chart G x) (in_chart G _) y v,
    columns_action d.H G.horLaw g x (in_chart G x) (in_chart G _) y (h _ ξ v),map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul,axis_intertwines he,horizontal_value G hl]

theorem vertical_value {h w} (hl : LiftedSymbol d h w) (x : d.X) (y : d.F)
    (ξ : Cotangent d.M (d.Z.enter G.i (x,y))) (v : d.D.total.fiber (d.Z.enter G.i (x,y)))
    (k : Fin d.E.rank) :
    rows d.W G.i x y x (w _ ξ v) k = zeroAxis d.β y (VerticalCov d.Z (d.P.sec G.i x) y ξ)
       (rows d.D G.i x y x v k) :=
  hl.2 (d.P.sec G.i x) y x k ξ v

theorem vertical_symbol_intertwines {h w} (hl : LiftedSymbol d h w)
    (he : SymbolIntertwines G.f G.f' d.β) : SymbolIntertwines G.src G.ver w := by
  apply test_symbol G
  intro g x y ξ v
  apply (rows d.W G.i (G.x.act g x) (G.y.act g y) (G.x.act g x)).injective
  funext l
  change _ = rows d.W G.i _ _ _ (productMap d.W G.ver G.product g x y (w _ ξ v)) l
  erw [vertical_value G hl,vertical_push G g x y ξ,rows_action d.D G.srcLaw,rows_action d.W G.verLaw,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul,axis_intertwines he,vertical_value G hl]
end ProductLifts

section MeanEquivariance
open MeasureTheory
variable {K : CompactGroup} {M : Manifold} {z : BaseAction K M}
  {D T : SmoothBundle M ℂ} (U : LinearAction z D) (V : LinearAction z T)

theorem push_mul (z : BaseAction K M) (g h : K.G) (x : M) (ξ : Cotangent M x) :
    castCov (z.mul g h x) (pushCov (z := z) (g*h) x ξ) =
      pushCov (z := z) g (z.act h x) (pushCov (z := z) h x ξ) := by
  ext w
  obtain ⟨u,rfl⟩ := ((baseEquiv z g).mfderivToContinuousLinearEquiv (by simp)
    (z.act h x)).surjective w
  obtain ⟨v,rfl⟩ := ((baseEquiv z h).mfderivToContinuousLinearEquiv (by simp) x).surjective u
  have hg : MDifferentiableAt M.model M.model (z.act g) (z.act h x) :=
    (baseEquiv z g).contMDiff.mdifferentiableAt (by simp)
  have hh : MDifferentiableAt M.model M.model (z.act h) x :=
    (baseEquiv z h).contMDiff.mdifferentiableAt (by simp)
  have he := equal_pull (z.act (g*h)) (z.act g ∘ z.act h) (funext (z.mul g h)) x
    (pushCov (z := z) (g*h) x ξ) v
  rw [mfderiv_comp x hg hh,ContinuousLinearMap.comp_apply,push_apply] at he
  exact he.trans ((push_apply (z := z) g (z.act h x) (pushCov (z := z) h x ξ)
    (mfderiv M.model M.model (z.act h) x v)).trans (push_apply h x ξ v)).symm

theorem map_mul (g h : K.G) (x : M) (w : D.fiber x) :
    reindex D (z.mul g h x) (U.map (g*h) x w) = U.map g _ (U.map h x w) := by
  apply eq_of_heq
  refine HEq.trans ?_ (U.mul g h x w)
  exact (show ∀ (x y : M) (h : x = y) (u : D.fiber x), HEq (reindex D h u) u from
    fun x y h u => by subst y; rfl) _ _ _ _

theorem symbol_orbit_mul (a : Symbol D T) (h g : K.G) (x : M) (ξ : Cotangent M x)
    (w : D.fiber x) :
    symbolOrbit U V a (z.act h x) (pushCov (z := z) h x ξ) (U.map h x w) (h*g) =
      V.map h x (symbolOrbit U V a x ξ w g) := by
  unfold symbolOrbit
  apply (V.map (h*g)⁻¹ (z.act h x)).injective
  rw [LinearEquiv.apply_symm_apply, ← map_mul V, ← map_mul U, ← push_mul,
    ← symbol_reindex]
  apply congrArg (reindex T _)
  rw [mul_inv_rev,inv_mul_cancel_right,LinearEquiv.apply_symm_apply]

theorem mean_intertwines [MeasurableSpace K.G] [BorelSpace K.G] (μ : Measure K.G)
    [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant μ]
    {Q : Action D T} {a : Symbol D T} (ha : PrincipalSymbol 1 Q a) :
    SymbolIntertwines U V (meanSymbol U V μ a) := by
  intro h x ξ hn w
  apply (T.coord _ _).injective
  let A := (((T.coord x x).symm.trans (V.map h x)).trans
    (T.coord (z.act h x) (z.act h x))).toContinuousLinearEquiv
  have e (v : T.fiber x) : T.coord (z.act h x) (z.act h x) (V.map h x v) =
      A (T.coord x x v) := by simp [A]
  rw [mean_formula U V μ ha _ _ (push_ne _ _ hn),e,mean_formula U V μ ha _ _ hn,
    ← A.integral_comp_comm, ← integral_mul_left_eq_self (μ := μ)
      (fun g => T.coord (z.act h x) (z.act h x)
        (symbolOrbit U V a (z.act h x) (pushCov (z := z) h x ξ) (U.map h x w) g)) h]
  apply integral_congr_ae
  filter_upwards with g
  rw [symbol_orbit_mul,e]

local instance actionMeas (K : CompactGroup) : MeasurableSpace K.G := borel K.G
local instance (K : CompactGroup) : BorelSpace K.G := ⟨rfl⟩

/-- The integral and principal symbol identities for one classical operator.
This is independent of the approximating parameter and of Sobolev norms. -/
def ClassicalMean (Q : Action D T) (a : Symbol D T) (R : Action D T) :=
  (∀ f, JointSection (conjugate U V Q f)) ∧
  (∀ f x, T.coord x x ((R f).val x) =
    ∫ k, T.coord x x ((conjugate U V Q f k).val x) ∂probability K) ∧
  PrincipalSymbol 1 R (meanSymbol U V (probability K) a)

theorem symbol_of_fixed (hM : Closed M) {Q R : Action D T} {a : Symbol D T}
    (ha : PrincipalSymbol 1 Q a) (he : Intertwines U V Q)
    (hr : ClassicalMean U V Q a R) : SymbolIntertwines U V a := by
  have hc (f : D.sections) (g : K.G) : conjugate U V Q f g = Q f := by
    unfold conjugate
    rw [(intertwines_iff U V Q).mp he,← translate_mul,mul_inv_cancel,translate_one]
  have eq : R = Q := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext x
    apply (T.coord x x).injective
    rw [hr.2.1]
    simp [hc]
  subst R
  obtain ⟨C,K₁,_,h₁,h₂,_⟩ := id ha
  obtain ⟨_,_,b,_,_,_,_,hb⟩ := LocalCalculus.transport hM
    (D := D) (T := T) (m := 1) (P := Q) ⟨C,K₁,h₁,h₂⟩ C
  have ea (x : M) (ξ : Cotangent M x) (hn : ξ ≠ 0) :
      a x ξ = meanSymbol U V (probability K) a x ξ :=
    ((hb a).mp ha x ξ hn).trans (((hb _).mp hr.2.2 x ξ hn).symm)
  intro g x ξ hn w
  rw [ea x ξ hn,ea _ _ (push_ne g x hn)]
  exact mean_intertwines U V (probability K) ha g x ξ hn w

theorem assemble_family (hM : Closed M) (hav : LiftApproximation.Spec.averaging)
    (hU : Unitarizable U) (hV : Unitarizable V)
    {P : Action D T} {σ Q a} (hp : Intertwines U V P)
    (hσ : SymbolIntertwines U V σ) (ha : Approximation P σ Q a)
    (hr : ∀ ε ∈ Ioo (0:ℝ) 1, ∃ R, ClassicalMean U V (Q ε) (a ε) R) :
    Average U V P σ Q a := by
  choose! R hR using hr
  exact assemble U V hM hav hU hV hp hσ ha R
    (fun ε he => (hR ε he).1) (fun ε he => (hR ε he).2.1) (fun ε he => (hR ε he).2.2)

theorem assemble_product (hav : LiftApproximation.Spec.averaging)
    (d : BundleData) (G : ProductAction d) {H W h w Q R a b}
    (hs : SliceLift d H W) (hl : LiftedSymbol d h w)
    (hQ : Approximation H h Q a) (hR : Approximation W w R b)
    (hD : Unitarizable G.src) (hH : Unitarizable G.hor) (hW : Unitarizable G.ver)
    (ca : ∃ A, ClassicalMean G.e G.e' d.A d.α A)
    (cb : ∃ B, ClassicalMean G.f G.f' d.B d.β B)
    (ch : ∀ ε ∈ Ioo (0:ℝ) 1, ∃ N, ClassicalMean G.src G.hor (Q ε) (a ε) N)
    (cv : ∀ ε ∈ Ioo (0:ℝ) 1, ∃ N, ClassicalMean G.src G.ver (R ε) (b ε) N) :
    (SymbolIntertwines G.src G.hor h ∧ SymbolIntertwines G.src G.ver w) ∧
    Average G.src G.hor H h Q a ∧ Average G.src G.ver W w R b := by
  have eh := horizontal_symbol_intertwines G hl
    (symbol_of_fixed G.e G.e' d.hX d.pa G.eqA ca.choose_spec)
  have ev := vertical_symbol_intertwines G hl
    (symbol_of_fixed G.f G.f' d.hF d.pb G.eqB cb.choose_spec)
  have hc := LiftBundleGeometry.Results.closed d.Z d.hX d.hF
  exact ⟨⟨eh,ev⟩,assemble_family G.src G.hor hc hav hD hH (horizontal_intertwines G hs) eh hQ ch,
    assemble_family G.src G.ver hc hav hD hW (vertical_intertwines G hs) ev hR cv⟩
end MeanEquivariance
end
end IndexGeometry.GEO12.LiftAveraging

namespace IndexGeometry.GEO12.LiftAveraging
open MeasureTheory InnerProductSpace Set Psi LiftBundleGeometry
open scoped InnerProductSpace ComplexOrder ContinuousLinearMap
noncomputable section
section Gram
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]

theorem gram_change (T : X →L[ℂ] X)
    (h : ∀ x, ∃ r : ℝ, ‖x‖^2 ≤ r ∧ ⟪T x,x⟫_ℂ = (r : ℂ)) :
    ∃ l : X ≃L[ℂ] X, ∀ x, ‖l x‖ ^ 2 = RCLike.re ⟪T x,x⟫_ℂ := by
  have ht : 1 ≤ T := by
    rw [← sub_nonneg,ContinuousLinearMap.nonneg_iff_isPositive,
      ContinuousLinearMap.isPositive_iff_complex]
    intro x
    obtain ⟨r,hr,he⟩ := h x
    rw [sub_apply,one_apply_eq_self,inner_sub_left,he,
      inner_self_eq_norm_sq_to_K,← RCLike.ofReal_pow]
    erw [← Complex.ofReal_sub]
    exact ⟨rfl, sub_nonneg.mpr hr⟩
  have hp : 0 ≤ T := zero_le_one.trans ht
  have hu := (CFC.isUnit_sqrt_iff T hp).mpr (CStarAlgebra.isUnit_of_le 1 ht)
  refine ⟨ContinuousLinearEquiv.ofUnit hu.unit,fun x => ?_⟩
  change ‖CFC.sqrt T x‖ ^ 2 = _
  have he : ContinuousLinearMap.adjoint (CFC.sqrt T) = CFC.sqrt T :=
    (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg T)).star_eq
  rw [ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_left,he]
  exact congrArg (fun S : X →L[ℂ] X => RCLike.re ⟪S x,x⟫_ℂ) (CFC.sqrt_mul_sqrt_self T hp)

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ]

omit [Group G] [IsTopologicalGroup G] in
theorem gram_integral (A : G → X →L[ℂ] X)
    (hc : ∀ x, Continuous fun g => A g x) (C : ℝ)
    (hb : ∀ g x, ‖A g x‖ ≤ C * ‖x‖) (hl : ∀ g x, ‖x‖ ≤ ‖A g x‖) :
    ∃ l : X ≃L[ℂ] X, ∀ x, ‖l x‖ ^ 2 = ∫ g, ‖A g x‖ ^ 2 ∂μ := by
  have hi (x y : X) : Integrable (fun g => ⟪A g x,A g y⟫_ℂ) μ :=
    ((hc x).inner (hc y)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let L : X →ₗ⋆[ℂ] X →ₗ[ℂ] ℂ := {
    toFun x := {
      toFun y := ∫ g, ⟪A g x,A g y⟫_ℂ ∂μ
      map_add' y z := by
        simp only [map_add,inner_add_right,integral_add (hi x y) (hi x z)]
      map_smul' c y := by simp [inner_smul_right,integral_const_mul] }
    map_add' x y := by
      ext z : 1
      simp [inner_add_left, integral_add (hi x z) (hi y z)]
    map_smul' c x := by
      ext z : 1
      simp [inner_smul_left, integral_const_mul] }
  have normL (x y : X) : ‖L x y‖ ≤ C^2 * ‖x‖ * ‖y‖ := by
    apply le_trans (norm_integral_le_of_norm_le_const (C := C^2 * ‖x‖ * ‖y‖) ?_) (by simp)
    filter_upwards with g
    exact (norm_inner_le_norm _ _).trans
      ((mul_le_mul (hb g x) (hb g y) (norm_nonneg _) ((norm_nonneg _).trans (hb g x))).trans_eq
        (by ring))
  let T := continuousLinearMapOfBilin (L.mkContinuous₂ (C^2) normL)
  have he (x : X) : ⟪T x,x⟫_ℂ = ((∫ g, ‖A g x‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    unfold T
    rw [continuousLinearMapOfBilin_apply]
    change (∫ g, ⟪A g x,A g x⟫_ℂ ∂μ) = _
    simp [inner_self_eq_norm_sq_to_K,← Complex.ofReal_pow,integral_complex_ofReal]
  have bound (x : X) : ‖x‖^2 ≤ ∫ g, ‖A g x‖ ^ 2 ∂μ := by
    have hj := ((hc x).norm.pow 2).integrable_of_hasCompactSupport
      (μ := μ) (HasCompactSupport.of_compactSpace _)
    simpa using integral_mono (integrable_const (‖x‖^2)) hj (fun g =>
      pow_le_pow_left₀ (norm_nonneg _) (hl g x) 2)
  obtain ⟨l,hl⟩ := gram_change T (fun x => ⟨_,bound x,he x⟩)
  exact ⟨l,fun x => by rw [hl,he]; simp⟩

theorem invariant_metric [Measure.IsMulLeftInvariant μ] (A : G → X →L[ℂ] X)
    (hc : ∀ x, Continuous fun g => A g x)
    (hm : ∀ g h x, A (g*h) x = A g (A h x)) (ho : ∀ x, A 1 x = x) :
    ∃ l : X ≃L[ℂ] X, ∀ g x, ‖l (A g x)‖ = ‖l x‖ := by
  have bound (x : X) : ∃ C : ℝ, ∀ g, ‖A g x‖ ≤ C := by
    obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn (hc x).continuousOn
    exact ⟨C,fun g => hC _ (mem_univ g)⟩
  obtain ⟨C,hC⟩ := banach_steinhaus (g := A) bound
  have hn : 0 ≤ C := (norm_nonneg _).trans (hC 1)
  have hu (g : G) (x : X) : ‖A g x‖ ≤ C * ‖x‖ :=
    (A g).le_of_opNorm_le (hC g) _
  let B := fun g : G => (C : ℂ) • A g⁻¹
  have eq (g : G) (x : X) : ‖B g x‖ = C * ‖A g⁻¹ x‖ := by
    simp [B,norm_smul,abs_of_nonneg hn]
  have hi (g : G) (x : X) : ‖B g x‖ ≤ (C*C) * ‖x‖ := by
    rw [eq,mul_assoc]; exact mul_le_mul_of_nonneg_left (hu _ _) hn
  have hlo (g : G) (x : X) : ‖x‖ ≤ ‖B g x‖ := by
    rw [eq]
    simpa only [← hm,mul_inv_cancel,ho] using hu g (A g⁻¹ x)
  obtain ⟨l,hl⟩ := gram_integral μ B
    (fun x => ((hc x).comp continuous_inv).const_smul (C : ℂ)) _ hi hlo
  refine ⟨l,fun h x => ?_⟩
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [hl,hl,← integral_mul_left_eq_self (μ := μ) (fun g => ‖B g (A h x)‖ ^ 2) h]
  apply integral_congr_ae
  filter_upwards with g
  rw [eq,eq,← hm,mul_inv_rev,inv_mul_cancel_right]

theorem unitarize [Measure.IsMulLeftInvariant μ] (A : G → X →L[ℂ] X)
    (hc : Continuous (fun p : G × X => A p.1 p.2))
    (hm : ∀ g h x, A (g*h) x = A g (A h x)) (ho : ∀ x, A 1 x = x) :
    ∃ (l : X ≃L[ℂ] X) (u : G → X ≃ₗᵢ[ℂ] X),
      (∀ g x, l.symm (u g (l x)) = A g x) ∧
      Continuous (fun p : G × X => u p.1 p.2) ∧
      ∀ g h x, u (g*h) x = u g (u h x) := by
  obtain ⟨l,hl⟩ := invariant_metric μ A
    (fun x => hc.comp (continuous_id.prodMk continuous_const)) hm ho
  let U := fun g => changeNorm l l (A g)
  have mul (g h : G) (x : X) : U (g*h) x = U g (U h x) := by
    simp [U,changeNorm,hm]
  have one (x : X) : U 1 x = x := by simp [U,changeNorm,ho]
  let u : G → X ≃ₗᵢ[ℂ] X := fun g => {
    toLinearEquiv := {
      __ := (U g).toLinearMap
      invFun := U g⁻¹
      left_inv x := by change U g⁻¹ (U g x) = x; rw [← mul,inv_mul_cancel,one]
      right_inv x := by change U g (U g⁻¹ x) = x; rw [← mul,mul_inv_cancel,one] }
    norm_map' x := by change ‖l (A g (l.symm x))‖ = ‖x‖; rw [hl,l.apply_symm_apply] }
  refine ⟨l,u,?_,?_,mul⟩
  · intro g x
    change l.symm (l (A g (l.symm (l x)))) = _
    simp
  · exact l.continuous.comp (hc.comp
      (continuous_fst.prodMk (l.symm.continuous.comp continuous_snd)))
end Gram

section StrongContinuity
open Topology
variable {G X : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [NormedAddCommGroup X] [NormedSpace ℂ X]

theorem continuous_of_dense_orbits (A : G → X →L[ℂ] X)
    (hm : ∀ g h x, A (g*h) x = A g (A h x)) {S : Set X}
    (hd : Dense S) (hc : ∀ x ∈ S, Continuous (fun g => A g x)) :
    Continuous (fun p : G × X => A p.1 p.2) := by
  let F := fun n : ℕ => ⋂ x ∈ S, {g : G | ‖A g x‖ ≤ n * ‖x‖}
  have hclosed (n) : IsClosed (F n) :=
    isClosed_iInter fun x => isClosed_iInter fun hx =>
      isClosed_le (hc x hx).norm continuous_const
  have cover : ⋃ n, F n = univ := by
    apply eq_univ_of_forall
    intro g
    obtain ⟨n,hn⟩ := exists_nat_ge ‖A g‖
    exact mem_iUnion.mpr ⟨n,mem_iInter₂.mpr fun x _ => (A g).le_of_opNorm_le hn x⟩
  obtain ⟨n,g,hg⟩ := nonempty_interior_of_iUnion_of_closed hclosed cover
  have bound (k : G) (hk : k ∈ F n) : ‖A k‖ ≤ n := by
    apply (A k).opNorm_le_bound (by positivity)
    intro x
    exact closure_minimal (show S ⊆ {y | ‖A k y‖ ≤ n * ‖y‖} from
      fun y hy => mem_iInter₂.mp hk y hy)
      (isClosed_le (A k).continuous.norm (continuous_const.mul continuous_id.norm)) (hd x)
  let W := fun k : G => (fun h => g * k⁻¹ * h) ⁻¹' F n
  have hw (k : G) : W k ∈ 𝓝 k :=
    (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds
      (mem_interior_iff_mem_nhds.mp (by simpa using hg : g * k⁻¹ * k ∈ interior (F n)))
  obtain ⟨s,hs⟩ := CompactSpace.elim_nhds_subcover W hw
  let C := ∑ k ∈ s, ‖A (g * k⁻¹)⁻¹‖ * n
  have hC : 0 ≤ C := by unfold C; positivity
  have hA (h : G) : ‖A h‖ ≤ C := by
    have hh : h ∈ ⋃ k ∈ s, W k := by rw [hs]; trivial
    obtain ⟨k,hk,hmem⟩ := mem_iUnion₂.mp hh
    have eq : A h = (A (g * k⁻¹)⁻¹).comp (A (g * k⁻¹ * h)) := by
      ext x
      rw [ContinuousLinearMap.comp_apply,← hm,inv_mul_cancel_left]
    rw [eq]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul_of_nonneg_left (bound _ hmem) (norm_nonneg _)).trans
        (Finset.single_le_sum (f := fun k => ‖A (g * k⁻¹)⁻¹‖ * n) (fun _ _ => by positivity) hk))
  exact continuous_prod_of_dense_continuous_lipschitzWith' _ ⟨C,hC⟩ hd
    (fun h => (A h).lipschitzWith.weaken (show ‖A h‖₊ ≤ ⟨C,hC⟩ from hA h)) hc
end StrongContinuity

theorem model_of_translation_bounds {K : CompactGroup} {M : Manifold} {z : BaseAction K M}
    {D : SmoothBundle M ℂ} (U : LinearAction z D) (hM : Closed M)
    {δ : PositiveDensity M} (ν : Sobolev.DensityMeasure δ)
    {I : Sobolev.Partition D univ} {s : ℝ} (A : Sobolev.Scale.Model δ I s)
    (e : D.sections →ₗ[ℂ] A.V) (hd : DenseRange e)
    (he : ∀ f x, Sobolev.Scale.Regular ν f.val (A.e.symm x).val ↔ e f = x)
    (hb : ∀ k, ∃ C : ℝ, 0 ≤ C ∧ ∀ f, ‖e (translate U k f)‖ ≤ C * ‖e f‖)
    (hc : ∀ f, Continuous (fun k => e (translate U k f))) :
    Nonempty (UnitaryModel U ν A) := by
  have ex (k) : ∃ L, ExtendsAction ν A A (translate U k) L := by
    obtain ⟨C,hC,h⟩ := hb k
    obtain ⟨L,hL,_⟩ := Quantize.extendEstimate hM ν A A (translate U k) hC
      (fun f x y hx hy => by rw [← (he _ _).mp hx,← (he _ _).mp hy]; exact h f)
    exact ⟨L,hL⟩
  choose L hL using ex
  have hl (k f) : L k (e f) = e (translate U k f) :=
    ((he _ _).mp (hL k f _ ((he _ _).mpr rfl))).symm
  have hm (g h) (x : A.V) : L (g*h) x = L g (L h x) := by
    apply closure_minimal _ (isClosed_eq (L (g*h)).continuous
      ((L g).continuous.comp (L h).continuous)) (hd x)
    rintro _ ⟨f,rfl⟩
    change L (g*h) (e f) = L g (L h (e f))
    rw [hl,hl,hl,translate_mul]
  have ho (x : A.V) : L 1 x = x := by
    apply closure_minimal _ (isClosed_eq (L 1).continuous continuous_id) (hd x)
    rintro _ ⟨f,rfl⟩
    exact (hl _ f).trans (congrArg e (translate_one U f))
  have cont := continuous_of_dense_orbits L hm hd (by
    rintro _ ⟨f,rfl⟩
    simp_rw [hl]
    exact hc f)
  let := borel K.G
  let : BorelSpace K.G := ⟨rfl⟩
  obtain ⟨l,u,hu,huc,hum⟩ := unitarize (probability K) L cont hm ho
  refine ⟨⟨l,u,?_,huc,hum⟩⟩
  intro g f x hx
  change Sobolev.Scale.Regular ν (translate U g f).val (A.e.symm (l.symm (u g (l x)))).val
  rw [hu]
  exact hL g f x hx

end
end IndexGeometry.GEO12.LiftAveraging

namespace IndexGeometry.GEO12.LiftAveraging
open MeasureTheory Set Psi LiftBundleGeometry Topology Filter
noncomputable section

theorem some_continuous_orbit {G X Y : Type} [TopologicalSpace G] [Nonempty G] [BaireSpace G]
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    (f : G → X) (φ : X → Y) (hφ : Continuous φ) (hinj : Function.Injective φ)
    (hc : Continuous (fun g => φ (f g))) (S : ℕ → Set X) (hs : ∀ n, IsCompact (S n))
    (hcover : ∀ g, ∃ n, f g ∈ S n) : ∃ g, ContinuousAt f g := by
  have hclosed (n) : IsClosed (f ⁻¹' S n) := by
    have eq : f ⁻¹' S n = (fun g => φ (f g)) ⁻¹' (φ '' S n) := by
      ext g
      exact (hinj.mem_set_image).symm
    rw [eq]
    exact ((hs n).image hφ).isClosed.preimage hc
  obtain ⟨n,g,hg⟩ := nonempty_interior_of_iUnion_of_closed hclosed
    (eq_univ_of_forall (fun g => mem_iUnion.mpr (hcover g)))
  refine ⟨g,?_⟩
  apply tendsto_nhds.mpr
  intro U hU hgU
  have hx : φ (f g) ∉ φ '' (S n \ U) := by
    rintro ⟨x,hx,he⟩
    exact hx.2 ((hinj he).symm ▸ hgU)
  have hne := ((hs n).diff hU).image hφ
  filter_upwards [mem_interior_iff_mem_nhds.mp hg,
    hc.continuousAt.preimage_mem_nhds (hne.isClosed.isOpen_compl.mem_nhds hx)] with k hk hk'
  by_contra h
  exact hk' ⟨f k,⟨hk,h⟩,rfl⟩

variable {K : CompactGroup} {M : Manifold} {z : BaseAction K M}
  {D : SmoothBundle M ℂ} (U : LinearAction z D)

theorem joint_translate (s : D.sections) : JointSection (fun g => translate U g s) := by
  intro b j
  let r := fun p : K.G × M => z.act p.1⁻¹ p.2
  have hr : Continuous r := z.smooth.continuous.comp (continuous_fst.inv.prodMk continuous_snd)
  have hi (p : K.G × M) : z.act p.1 (r p) = p.2 := by
    unfold r; rw [← z.mul,mul_inv_cancel,z.one]
  apply continuousOn_of_locally_continuousOn
  intro p _
  let a := r p
  refine ⟨r ⁻¹' D.patch a,(D.opened a).preimage hr,D.covers a,?_⟩
  let S := (univ ×ˢ D.patch b) ∩ r ⁻¹' D.patch a
  let A := fun (q : K.G × M) v => D.coord b _
    (U.map q.1 (r q) ((D.coord a (r q)).symm v)) j
  have ha (v) : ContinuousOn (fun q => A q v) S := by
    apply (U.smooth a b v j).continuousOn.comp (continuous_fst.prodMk hr).continuousOn
    intro q hq
    exact ⟨hq.2,by change z.act q.1 (r q) ∈ D.patch b; rw [hi]; exact hq.1.2⟩
  have hs (i) : ContinuousOn (fun q => D.coord a (r q) (s.val (r q)) i) S :=
    (s.property a i).continuousOn.comp hr.continuousOn (fun _ h => ⟨trivial,h.2⟩)
  apply (continuousOn_finsetSum Finset.univ
    (fun i _ => (hs i).mul (ha (Pi.single i 1)))).congr
  intro q _
  have eq : D.coord b q.2 ((translate U q.1 s).val q.2) j =
      A q (D.coord a (r q) (s.val (r q))) := by
    unfold A
    rw [LinearEquiv.symm_apply_apply,← translates U q.1 s (r q),hi]
  refine eq.trans ?_
  conv_lhs => arg 2; rw [pi_eq_sum_univ' (D.coord a (r q) (s.val (r q)))]
  simp only [A,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply]

section CompactRange
open Sobolev Sobolev.Scale
variable {δ : PositiveDensity M} (ν : DensityMeasure δ)
  {I : Partition D univ} {s : ℝ} (B : Sobolev.Scale.Model δ I s)

theorem compact_cover (hM : Closed M) :
    ∃ S : ℕ → Set B.V, (∀ n, IsCompact (S n)) ∧ ∀ (u : D.sections) (x : B.V),
      Regular ν u.val (B.e.symm x).val → ∃ n, x ∈ S n := by
  obtain ⟨R,hR,_⟩ := realization M hM ℂ D δ I
  obtain ⟨T,ht,he⟩ := hR s (s+1) (by linarith)
  obtain ⟨J,hj⟩ := Quantize.changePartition hM (R s) B
  have hi (n : ℕ) := (ht.isCompact_closure_image_closedBall n).image J.continuous
  refine ⟨_,hi,fun u x hx => ?_⟩
  obtain ⟨e,_,h⟩ := Quantize.smoothMap hM ν (R (s+1))
  obtain ⟨n,hn⟩ := exists_nat_ge ‖e u‖
  refine ⟨n,T (e u),subset_closure ⟨e u,by simpa [Metric.mem_closedBall] using hn,rfl⟩,?_⟩
  apply B.e.symm.injective
  apply Subtype.ext
  rw [hj,he]
  exact regular_unique ((h u _).mpr rfl) hx

local instance baseMeas (M : Manifold) : MeasurableSpace M := borel M
local instance (M : Manifold) : BorelSpace M := ⟨rfl⟩

theorem smooth_orbit_point (hM : Closed M) (H : K.G → D.sections) (hH : JointSection H)
    (f : K.G → B.V) (h : ∀ g, Regular ν (H g).val (B.e.symm (f g)).val) :
    ∃ g, ContinuousAt f g := by
  let := hM.1
  let := finite_density hM ν
  obtain ⟨S,hs,he⟩ := compact_cover ν B hM
  let φ := fun x : B.V => weighted I s (B.e.symm x).val
  have hc : Continuous φ := by
    refine continuous_pi fun j => continuous_pi fun i => continuous_pi fun ξ => ?_
    obtain ⟨L,hL⟩ := weighted_eval hM B s j i ξ
    exact L.continuous.congr hL
  have hw (ψ : DualField D) : Continuous (fun g => (B.e.symm (f g)).val.act ψ) := by
    by_cases ht : Test D univ ψ
    · simp_rw [fun g => h g ψ ht]
      exact continuous_parametric_integral_of_continuous
        (f := fun g x => ψ x ((H g).val x)) (joint_pairing H hH ψ ht) isCompact_univ
    · simp only [Distribution.outside _ ψ ht]
      exact continuous_const
  refine some_continuous_orbit f φ hc (fun x y hxy =>
    weighted_ext B x y (fun j i ξ => congrFun (congrFun (congrFun hxy j) i) ξ))
    ?_ S hs (fun g => he _ _ (h g))
  refine continuous_pi fun j => continuous_pi fun i => continuous_pi fun ξ => ?_
  have eq : complexify (K := ℂ) = id := by funext c; rfl
  simp only [φ,weighted,transform,eq,id_eq]
  exact continuous_const.mul ((hw _).sub (continuous_const.mul (hw _)))

theorem unitary_of_extensions (hM : Closed M)
    (hL : ∀ k, ∃ L, ExtendsAction ν B B (translate U k) L) :
    Nonempty (UnitaryModel U ν B) := by
  obtain ⟨e,hd,he⟩ := Quantize.smoothMap hM ν B
  choose L hl using hL
  have eq (k f) : e (translate U k f) = L k (e f) :=
    (he _ _).mp (hl k f _ ((he f _).mpr rfl))
  refine model_of_translation_bounds U hM ν B e hd he (fun k =>
    ⟨‖L k‖,norm_nonneg _,fun f => by rw [eq]; exact (L k).le_opNorm _⟩) ?_
  intro f
  obtain ⟨g,hg⟩ := smooth_orbit_point ν B hM _ (joint_translate U f)
    (fun k => e (translate U k f)) (fun k => (he _ _).mpr rfl)
  rw [continuous_iff_continuousAt]
  intro k
  let a := k * g⁻¹
  have hh : a⁻¹ * k = g := by simp [a]
  have hcont : ContinuousAt (fun j => e (translate U j f)) (a⁻¹ * k) := by rw [hh]; exact hg
  have hc := (L a).continuous.continuousAt.comp (x := k)
    (hcont.comp (continuous_const.mul continuous_id).continuousAt)
  apply hc.congr_of_eventuallyEq
  filter_upwards with j
  change e (translate U j f) = L a (e (translate U (a⁻¹ * j) f))
  rw [← eq,← translate_mul,mul_inv_cancel_left]

end CompactRange
end
end IndexGeometry.GEO12.LiftAveraging

namespace IndexGeometry.GEO12.LiftAveraging
open MeasureTheory Set Psi LiftBundleGeometry Topology Filter TopologicalSpace
open scoped ContDiff
noncomputable section
namespace Translation
open Sobolev.Scale
open JointExpansions.AN19 ClosedDuality
open private J from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SobolevDensity
variable {K : CompactGroup} {M : Manifold} {z : BaseAction K M}
  (D : SmoothBundle M ℂ) (hM : Closed M)

variable {D} {δ : PositiveDensity M} (ν : Sobolev.DensityMeasure δ)
    {s : ℝ} {P Q : Sobolev.Partition D univ}
    (X : Sobolev.Scale.Model δ P s) (Y : Sobolev.Scale.Model δ Q s)

include ν in
lemma localize (i : Fin P.count) (l : Fin D.rank)
    (f : D.sections) (x : X.V) (hx : Regular ν f.val (X.e.symm x).val) :
    ∃ v : SchwartzTests M.dim,
      (∀ p ∈ Sobolev.patch D (P.center i), v (bundleChart D hM (P.center i) p) =
        (P.cut i p : ℂ) * D.coord (P.center i) p (f.val p) l) ∧
      tsupport v ⊆ tsupport (localCut hM P i) ∧
      mc hM P X x (i,l) = SobolevCore.factor M.dim • J s v := by
  let : CompactSpace (bundleAtlas D hM).Base := hM.1
  have hr := regular_repr hM P ν _ f hx
  obtain ⟨v,hv,he⟩ := smooth_raw (smooth_fieldSection hM (E := D) f) hr l (localCut hM P i)
  refine ⟨v,?_,?_,congrArg (fun w : SobolevCore.Hilbert M.dim => SobolevCore.factor M.dim • w) he⟩
  · intro p hp
    let e := bundleChart D hM (P.center i)
    have hs := (bundleSource D hM _ p).mpr hp
    have ht : e p ∈ patch (bundleAtlas D hM) (P.center i) := e.map_source hs
    rw [hv]
    have hc : localCut hM P i (e p) = (P.cut i p : ℂ) := localCut_apply hM P i p hp
    rw [hc]
    simp only [chartValue]
    rw [dite_eq_left ht]
    change (P.cut i p : ℂ) * D.coord (P.center i) (e.symm (e p)) (f.val _) l = _
    rw [e.left_inv hs]
  · rw [show ⇑v = _ from funext hv]
    exact tsupport_mul_subset_left

variable (D) (z) (k : K.G) (a b : M)

def region : Opens (Eucl M) :=
  let e := bundleChart D hM a
  let d := bundleChart D hM b
  ⟨e.target ∩ e.symm ⁻¹' (z.act k ⁻¹' d.source),
    e.continuousOn_symm.isOpen_inter_preimage e.open_target
      (d.open_source.preimage (baseEquiv z k).continuous)⟩

def forward (t : Eucl M) :=
  bundleChart D hM b (z.act k ((bundleChart D hM a).symm t))

lemma forward_maps : MapsTo (forward z D hM k a b) (region z D hM k a b)
    (region z D hM k⁻¹ b a) := by
  intro t ht
  let e := bundleChart D hM a
  let d := bundleChart D hM b
  have hs : z.act k (e.symm t) ∈ d.source := ht.2
  refine ⟨d.map_source hs,?_⟩
  change z.act k⁻¹ (d.symm (d _)) ∈ e.source
  rw [d.left_inv hs,← z.mul,inv_mul_cancel,z.one]
  exact e.map_target ht.1

lemma forward_inv (t) (ht : t ∈ region z D hM k a b) :
    forward z D hM k⁻¹ b a (forward z D hM k a b t) = t := by
  unfold forward
  rw [(bundleChart D hM b).left_inv ht.2,← z.mul,inv_mul_cancel,z.one,
    (bundleChart D hM a).right_inv ht.1]

lemma forward_smooth : ContDiffOn ℝ ∞ (forward z D hM k a b) (region z D hM k a b) :=
  ((chartSmooth D hM b).comp ((baseEquiv z k).contMDiff.comp_contMDiffOn
    ((invSmooth D hM a).mono (show (region z D hM k a b : Set (Eucl M)) ⊆ _ from fun _ h => h.1)))
    (fun _ h => h.2)).contDiffOn

def changeChart : P102.U4.SmoothChart (region z D hM k a b) (region z D hM k⁻¹ b a) where
  toFun := forward z D hM k⁻¹ b a
  invFun := forward z D hM k a b
  mapsTo := by simpa using forward_maps z D hM k⁻¹ b a
  inv_mapsTo := forward_maps z D hM k a b
  left_inv := by simpa using forward_inv z D hM k⁻¹ b a
  right_inv := forward_inv z D hM k a b
  smooth := forward_smooth z D hM k⁻¹ b a
  inv_smooth := forward_smooth z D hM k a b

variable {z D} (U : LinearAction z D)
def matrix (m l : Fin D.rank) (p : M) :=
  D.coord b _ (U.map k p ((D.coord a p).symm (Pi.single m 1))) l

lemma smoothMatrix (m l : Fin D.rank) :
    ContDiffOn ℝ ∞ (fun t => matrix k a b U m l (z.act k⁻¹ ((bundleChart D hM b).symm t)))
      (region z D hM k⁻¹ b a) := by
  have hc := (baseEquiv z k⁻¹).contMDiff.comp_contMDiffOn
    ((invSmooth D hM b).mono (show (region z D hM k⁻¹ b a : Set (Eucl M)) ⊆ _ from fun _ h => h.1))
  apply ContMDiffOn.contDiffOn
  apply (U.smooth a b (Pi.single m 1) l).comp (contMDiffOn_const.prodMk hc)
  intro t ht
  refine ⟨((bundleSource D hM _ _).mp ht.2).2,?_⟩
  change z.act k (z.act k⁻¹ ((bundleChart D hM b).symm t)) ∈ D.patch b
  rw [← z.mul,mul_inv_cancel,z.one]
  exact ((bundleSource D hM _ _).mp ((bundleChart D hM b).map_target ht.1)).2

lemma expand (l : Fin D.rank) (p : M) (w : D.fiber p) :
    D.coord b _ (U.map k p w) l =
    ∑ m, matrix k a b U m l p * D.coord a p w m := by
  let L := fun v => D.coord b _ (U.map k p ((D.coord a p).symm v)) l
  calc
    _ = L (D.coord a p w) := by simp [L]
    _ = _ := by
      conv_lhs => arg 1; rw [pi_eq_sum_univ' (D.coord a p w)]
      simp only [matrix,L,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm]

variable (i : Fin P.count) (j : Fin Q.count)
    (matchCut : ∀ p, Q.cut j p = P.cut i (z.act k⁻¹ p))

include matchCut in
lemma supported : tsupport (localCut hM Q j) ⊆
    region z D hM k⁻¹ (Q.center j) (P.center i) := by
  let := hM.1
  let e := bundleChart D hM (Q.center j)
  have hs : tsupport (Q.cut j) ⊆ e.source :=
    fun x hx => (bundleSource D hM _ x).mpr (Q.subordinate j hx)
  have hc := (isClosed_tsupport (Q.cut j)).isCompact.image_of_continuousOn
    (e.continuousOn.mono hs)
  have hi : tsupport (localCut hM Q j) ⊆ e '' tsupport (Q.cut j) := by
    apply closure_minimal _ hc.isClosed
    intro y hy
    change e.target.indicator (fun y => (Q.cut j (e.symm y) : ℂ)) y ≠ 0 at hy
    by_cases ht : y ∈ e.target
    · rw [indicator_of_mem ht] at hy
      exact ⟨e.symm y, subset_tsupport _ (Complex.ofReal_ne_zero.mp hy), e.right_inv ht⟩
    exact (hy (indicator_of_notMem ht _)).elim
  intro t ht
  obtain ⟨p,hp,rfl⟩ := hi ht
  refine ⟨e.map_source (hs hp),?_⟩
  change z.act k⁻¹ (e.symm (e p)) ∈ (bundleChart D hM _).source
  rw [e.left_inv (hs hp)]
  rw [show Q.cut j = P.cut i ∘ z.act k⁻¹ from funext matchCut] at hp
  exact (bundleSource D hM _ _).mpr (P.subordinate i
    (tsupport_comp_subset_preimage _ (baseEquiv z k⁻¹).continuous hp))
open CoordinateSobolev
include matchCut ν in
lemma estimate (l : Fin D.rank) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : D.sections) (x : X.V) (y : Y.V),
      Regular ν f.val (X.e.symm x).val → Regular ν (translate U k f).val (Y.e.symm y).val →
      ‖mc hM Q Y y (j,l)‖ ≤ C * ‖mc hM P X x‖ := by
  let a := P.center i
  let b := Q.center j
  let e := bundleChart D hM a
  let d := bundleChart D hM b
  let V := region z D hM k⁻¹ b a
  let F := changeChart z D hM k a b
  let θ : TestSpace V := ⟨localCut hM Q j,(localCut hM Q j).contDiff,
    (localCut hM Q j).hasCompactSupport,supported hM k i j matchCut⟩
  let A := fun m => localMul (larger θ) _ (smoothMatrix hM k a b U m l)
  choose C hc using fun m => estimateReal F s (A m)
  refine ⟨∑ m, |C m|, Finset.sum_nonneg (fun _ _ => abs_nonneg _),?_⟩
  intro f x y hx hy
  choose v hv _ he using fun m => localize hM ν X i m f x hx
  obtain ⟨w,hw,hs,hy'⟩ := localize hM ν Y j l _ y hy
  have eq : w = ∑ m, CoordinateSobolev.pull F (A m) (v m) := by
    ext t
    rw [sum_apply]
    simp only [CoordinateSobolev.pull_apply]
    by_cases ht : t ∈ V
    · let p := z.act k⁻¹ (d.symm t)
      have hp : p ∈ e.source := ht.2
      have hq : z.act k p = d.symm t := by unfold p; rw [← z.mul,mul_inv_cancel,z.one]
      have hd : z.act k p ∈ d.source := hq.symm ▸ d.map_target ht.1
      have ht' : d (z.act k p) = t := by rw [hq,d.right_inv ht.1]
      have hcut : Q.cut j (z.act k p) = P.cut i p := by rw [matchCut,← z.mul,inv_mul_cancel,z.one]
      have hval := hw _ ((bundleSource D hM _ _).mp hd)
      rw [ht',hcut,translates,expand k a b U] at hval
      rw [hval]
      change _ = ∑ m, (larger θ t * matrix k a b U m l p) * v m (e p)
      have hv' (m) : v m (e p) = (P.cut i p : ℂ) * D.coord a p (f.val p) m :=
        hv m p ((bundleSource D hM _ _).mp hp)
      simp only [hv']
      by_cases h0 : P.cut i p = 0
      · simp [h0]
      have hn : θ t ≠ 0 := by
        have heq : θ (d (z.act k p)) = (Q.cut j (z.act k p) : ℂ) :=
          localCut_apply hM Q j _ ((bundleSource D hM _ _).mp hd)
        rw [ht',hcut] at heq
        rw [heq]; exact Complex.ofReal_ne_zero.mpr h0
      rw [larger_eq θ t (subset_tsupport _ hn),Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m _
      ring
    · rw [image_eq_zero_of_notMem_tsupport (fun ht' => ht (θ.tsupport_subset (hs ht')))]
      symm
      exact Finset.sum_eq_zero fun m _ => mul_eq_zero_of_left
        (image_eq_zero_of_notMem_tsupport (fun h => ht ((A m).tsupport_subset h))) _
  rw [hy',eq,map_sum,Finset.smul_sum,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  have hb := PiLp.norm_apply_le (mc hM P X x) (i,m)
  rw [he m,norm_smul] at hb
  rw [norm_smul]
  calc
    _ ≤ ‖SobolevCore.factor M.dim‖ * (|C m| * ‖J s (v m)‖) :=
      mul_le_mul_of_nonneg_left ((hc m _).trans
        (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))) (norm_nonneg _)
    _ = |C m| * (‖SobolevCore.factor M.dim‖ * ‖J s (v m)‖) := mul_left_comm _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (abs_nonneg _)

include hM in
theorem bounded : ∃ L, ExtendsAction ν X X (translate U k) L := by
  let W := fun p : M => Sobolev.patch D p ∩ z.act k ⁻¹' Sobolev.patch D (z.act k p)
  have ho (p : M) : IsOpen (Sobolev.patch D p) :=
    (isOpen_extChartAt_source p).inter (D.opened p)
  have hm (p : M) : p ∈ Sobolev.patch D p := ⟨mem_extChartAt_source p,D.covers p⟩
  obtain ⟨R⟩ := LiftBundleGeometry.Results.refinement hM W
    (fun p => (ho p).inter ((ho _).preimage (baseEquiv z k).continuous))
    (fun p _ => mem_iUnion.mpr ⟨p,hm p,hm _⟩)
  let A : Sobolev.Partition D univ :=
    ⟨R.n,R.idx,R.cut,R.smooth,fun i p _ => R.nonneg i p,
      fun i _ h => (R.sub i h).1,fun p _ => R.unity p⟩
  let B : Sobolev.Partition D univ :=
    ⟨R.n,fun i => z.act k (R.idx i),fun i => R.cut i ∘ z.act k⁻¹,
      fun i => (R.smooth i).comp (baseEquiv z k⁻¹).contMDiff.contMDiffOn
        (fun _ _ => mem_univ _),fun i p _ => R.nonneg i _,by
        intro i p hp
        have hh : z.act k (z.act k⁻¹ p) ∈ Sobolev.patch D (z.act k (R.idx i)) :=
          (R.sub i (tsupport_comp_subset_preimage _ (baseEquiv z k⁻¹).continuous hp)).2
        rwa [← z.mul,mul_inv_cancel,z.one] at hh,
      fun p _ => R.unity _⟩
  obtain ⟨S,_⟩ := realization M hM ℂ D δ A
  obtain ⟨T,_⟩ := realization M hM ℂ D δ B
  obtain ⟨L,hL⟩ := Quantize.patchEstimate hM ν (S s) (T s) (translate U k)
    (fun j => estimate hM ν (S s) (T s) k U j.1 j.1 (fun _ => rfl) j.2)
  exact Quantize.transferExtension hM ν X X hL

end Translation

variable {K : CompactGroup} {M : Manifold} {z : BaseAction K M}
  {D : SmoothBundle M ℂ}

theorem unitarizable (hM : Closed M) (U : LinearAction z D) : Unitarizable U := by
  intro δ ν I s B
  exact unitary_of_extensions U ν B hM fun k => Translation.bounded hM ν B k U

end
end IndexGeometry.GEO12.LiftAveraging

namespace IndexGeometry.GEO12.LiftAveraging
open Psi LiftBundleGeometry

/-- Closure under averaging for a single classical operator. -/
def ClassicalAveraging : Prop :=
  ∀ {K : CompactGroup} {M : Manifold}, Closed M → ∀ {z : BaseAction K M}
    {D T : SmoothBundle M ℂ} (U : LinearAction z D) (V : LinearAction z T)
    {Q a}, PrincipalSymbol 1 Q a → ∃ R, ClassicalMean U V Q a R

theorem average_of_classical (h : ClassicalAveraging) : Spec.averageApproximation := by
  intro hav K M hM z D T U V P σ Q a hp hσ ha
  exact assemble_family U V hM hav (unitarizable hM U) (unitarizable hM V) hp hσ ha
    fun ε he => h hM U V (ha.2.1 ε he)

theorem product_of_classical (h : ClassicalAveraging) : Spec.productApproximation := by
  intro hav d G H W p q Q R a b hs hl hQ hR
  have hc := LiftBundleGeometry.Results.closed d.Z d.hX d.hF
  exact assemble_product hav d G hs hl hQ hR
    (unitarizable hc G.src) (unitarizable hc G.hor) (unitarizable hc G.ver)
    (h d.hX G.e G.e' d.pa) (h d.hF G.f G.f' d.pb)
    (fun ε he => h hc G.src G.hor (hQ.2.1 ε he))
    (fun ε he => h hc G.src G.ver (hR.2.1 ε he))

end IndexGeometry.GEO12.LiftAveraging

noncomputable section
namespace IndexGeometry.GEO12.LiftAveraging.Parameter
open Set MeasureTheory Sobolev.Scale LiftBundleGeometry Psi
open scoped ContDiff
variable {K : CompactGroup} {M : Manifold} {z : BaseAction K M}
  {D T : SmoothBundle M ℂ} (hM : Closed M) (H : K.G → T.sections)

def SmoothOrbit : Prop :=
  ∀ a b i, let e := bundleChart T hM b
    SmoothFamily (e.target ∩ e.symm ⁻¹' T.patch a)
      (fun g t => T.coord a (e.symm t) ((H g).val (e.symm t)) i)

lemma SmoothOrbit.jointSection (h : SmoothOrbit hM H) : JointSection H := by
  intro a i
  apply continuousOn_of_locally_continuousOn
  intro p _
  let e := bundleChart T hM p.2
  refine ⟨univ ×ˢ e.source,isOpen_univ.prod e.open_source,
    ⟨trivial,(bundleSource T hM _ _).mpr ⟨mem_extChartAt_source _,T.covers _⟩⟩,?_⟩
  let S := ((univ : Set K.G) ×ˢ T.patch a) ∩ (univ ×ˢ e.source)
  have hc : ContinuousOn (fun q : K.G × M => (q.1,e q.2)) S :=
    continuous_fst.continuousOn.prodMk (e.continuousOn.comp continuous_snd.continuousOn
      (fun _ hq => hq.2.2))
  have hm : MapsTo (fun q : K.G × M => (q.1,e q.2)) S
      (univ ×ˢ (e.target ∩ e.symm ⁻¹' T.patch a)) := by
    intro q hq
    refine ⟨trivial,e.map_source hq.2.2,?_⟩
    change e.symm (e q.2) ∈ T.patch a
    rw [e.left_inv hq.2.2]; exact hq.1.2
  apply (((h a p.2 i).joint []).comp hc hm).congr
  intro q hq
  change _ = T.coord a (e.symm (e q.2)) ((H q.1).val _) i
  rw [e.left_inv hq.2.2]

variable [MeasurableSpace K.G] [BorelSpace K.G] (μ : Measure K.G) [IsProbabilityMeasure μ]

def meanField (x : M) : T.fiber x :=
  (T.coord x x).symm (∫ g, T.coord x x ((H g).val x) ∂μ)

lemma coord_integrable (h : JointSection H) (x : M) :
    Integrable (fun g => T.coord x x ((H g).val x)) μ := by
  have hc : Continuous (fun g => T.coord x x ((H g).val x)) :=
    continuous_pi fun j => continuousOn_univ.mp
      ((h x j).comp (continuous_id.prodMk continuous_const).continuousOn
        (fun _ _ => ⟨trivial,T.covers x⟩))
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma meanField_apply (h : JointSection H) (a x : M) (i : Fin T.rank) :
    T.coord a x (meanField H μ x) i = ∫ g, T.coord a x ((H g).val x) i ∂μ := by
  let L := ((LinearMap.proj i).comp ((T.coord a x).toLinearMap.comp
    (T.coord x x).symm.toLinearMap)).toContinuousLinearMap
  simpa [L,meanField] using (L.integral_comp_comm (coord_integrable H μ h x)).symm

lemma smooth_mean (h : SmoothOrbit hM H) : T.SectionOn univ (meanField H μ) := by
  intro a i
  apply contMDiffOn_of_locally_contMDiffOn
  intro x _
  let e := bundleChart T hM x
  refine ⟨e.source,e.open_source,(bundleSource T hM _ _).mpr
    ⟨mem_extChartAt_source _,T.covers _⟩,?_⟩
  let S := (univ ∩ T.patch a) ∩ e.source
  have hm : MapsTo e S (e.target ∩ e.symm ⁻¹' T.patch a) := by
    intro y hy
    refine ⟨e.map_source hy.2,?_⟩
    change e.symm (e y) ∈ T.patch a
    rw [e.left_inv hy.2]; exact hy.1.2
  apply ((mean_smooth μ (h a x i)).contMDiffOn.comp
    ((chartSmooth T hM x).mono (show S ⊆ e.source from inter_subset_right)) hm).congr
  intro y hy
  rw [meanField_apply H μ (h.jointSection hM H)]
  change _ = ∫ g, T.coord a (e.symm (e y)) ((H g).val _) i ∂μ
  rw [e.left_inv hy.2]

variable (U : LinearAction z D) (V : LinearAction z T) (Q : Action D T)
  (h : ∀ f, SmoothOrbit hM (conjugate U V Q f))

def averagedAction : Action D T where
  toFun f := ⟨meanField (conjugate U V Q f) μ,smooth_mean hM _ μ (h f)⟩
  map_add' f g := by
    apply Subtype.ext
    funext x
    change meanField _ _ x = meanField _ _ x + meanField _ _ x
    have hi (w) := coord_integrable _ μ ((h w).jointSection hM _) x
    unfold meanField
    simp only [conjugate,map_add,Pi.add_apply,Submodule.coe_add]
    have eq := integral_add (hi f) (hi g)
    unfold conjugate at eq
    rw [eq,map_add]
  map_smul' c f := by
    apply Subtype.ext
    funext x
    change meanField (conjugate U V Q (c • f)) μ x = c • meanField (conjugate U V Q f) μ x
    simp only [meanField,conjugate,map_smul,Pi.smul_apply,Submodule.coe_smul,integral_smul]

lemma averagedAction_apply (f : D.sections) (x : M) :
    T.coord x x ((averagedAction hM μ U V Q h f).val x) =
      ∫ g, T.coord x x ((conjugate U V Q f g).val x) ∂μ :=
  (T.coord x x).apply_symm_apply _

end IndexGeometry.GEO12.LiftAveraging.Parameter
end

namespace IndexGeometry.GEO12.LiftAveraging
open MeasureTheory Psi LiftBundleGeometry Sobolev.Scale Parameter

/-- In inverse bundle charts all spatial derivatives of the conjugates vary
continuously with the group element. -/
theorem smooth_conjugate {K : CompactGroup} {M : Manifold} (hM : Closed M)
    {z : BaseAction K M} {D T : SmoothBundle M ℂ}
    (U : LinearAction z D) (V : LinearAction z T)
    {Q : Action D T} {a : Symbol D T} (ha : PrincipalSymbol 1 Q a) (f : D.sections) :
    SmoothOrbit hM (conjugate U V Q f) := by
  intro c b i
  let e := bundleChart T hM b
  let W := e.target ∩ e.symm ⁻¹' T.patch c
  have ho : IsOpen W :=
    e.continuousOn_symm.isOpen_inter_preimage e.open_target (T.opened c)
  obtain ⟨hs,hj⟩ := LiftMeanOrbit.orbitRegularity hM U V (translate U) (translate V)
    (translates U) (translates V) Q a ha f c i W ho e.symm
    ((invSmooth T hM b).mono Set.inter_subset_left) (fun _ ht => ht.2)
  exact ⟨ho,hs,hj⟩

/-- The Haar integral gives one operator on smooth sections, with its
principal symbol given by the same integral on the punctured cotangent bundle. -/
theorem classicalAveraging : ClassicalAveraging := by
  intro K M hM z D T U V Q a ha
  letI : MeasurableSpace K.G := borel K.G
  letI : BorelSpace K.G := ⟨rfl⟩
  have hs := smooth_conjugate hM U V ha
  have hj (f) : JointSection (conjugate U V Q f) := (hs f).jointSection hM _
  let R := averagedAction hM (probability K) U V Q hs
  have hr := averagedAction_apply hM (probability K) U V Q hs
  refine ⟨R,hj,hr,?_⟩
  exact LiftMeanDiagonal.principalMean hM U V (translate U) (translate V)
    (translates U) (translates V) Q a ha (probability K) R hr hj
    (meanSymbol U V (probability K) a) (mean_formula U V (probability K) ha)

theorem averageApproximation : Spec.averageApproximation :=
  average_of_classical classicalAveraging

theorem productApproximation : Spec.productApproximation :=
  product_of_classical classicalAveraging

end IndexGeometry.GEO12.LiftAveraging
