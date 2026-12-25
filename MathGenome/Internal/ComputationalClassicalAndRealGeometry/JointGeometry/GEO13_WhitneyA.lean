import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_FaultCharts
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_TameDerivative
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_SmoothPieces
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_WhitneyA

namespace JointGeometry.GEO13

open Set Filter MvPolynomial
open scoped Topology
open Specs.JointGeometry.GEO13_WhitneyA
open Specs.JointGeometry.GEO13_FaultCharts
open Specs.JointGeometry.GEO13_TameDerivative (spatialPartial)
open Specs.JointGeometry.GEO13_Dimension (familyFiber restrictFamily)

open private dCongr dPull dAnd dNot dEx dAll dImp dFiniteAll dLt
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Definability
open private dIoo' dMember from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_MonotoneInterval
open private dLinearMap dLinearGraph dCoordinateBox nhds_coordinateBoxes
  intrinsicDimension_cell_patch exists_full_cell full_iff_interior_real cell_power_real dRestrictedMap
  dPolynomialEq dProjectionGraph projectionGraph coordinateMatrix apply_coordinateMatrix tendsto_apply_operator
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_FaultCharts
open private isOpen_coordinateBox from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_TameDerivative
open private chart_scalar_graph scalarGraph_iff dense_continuous_open
  realDimension_lt_of_empty_interior closure_has_empty_interior dRealClosure denseOpen_iInter from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_SmoothPieces

open private dPos from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_UnarySmooth
open private dimension_reindex from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_C04_03
open private dFiber stableRight_definable from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Choice

noncomputable section

set_option maxHeartbeats 1000000
set_option linter.style.haveILetI false

universe v w

local notation "Coords" => fun n : ℕ => Fin n → ℝ
local notation "Euc" => fun n : ℕ => EuclideanSpace ℝ (Fin n)
variable {E : Expansion.{0,v,w} ℝ} {n d p : ℕ}

private theorem definable_manifold_subset_dimension_le (ho : IsOMinimal E)
    {F T : Set (Coords n)} (hT : IsDefinableManifold E p d T)
    (hF : Definable E F) (hFT : F ⊆ T) :
    intrinsicDimension E F ≤ (d : WithBot ℕ) := by
  rcases eq_or_ne (intrinsicDimension E F) ⊥ with h | h
  · simp [h]
  obtain ⟨k, hk⟩ := WithBot.ne_bot_iff_exists.mp h
  have hk' : intrinsicDimension E F = (k : WithBot ℕ) := hk.symm
  obtain ⟨D, hD, c, hcF, hcDim⟩ := exists_full_cell ho hF hk'
  obtain ⟨g, _, _⟩ := cell_power_real D hD c
  let x := g.symm ⟨0, mem_univ _⟩
  have hx : x.val ∈ c.val.carrier := x.property
  obtain ⟨e, U, f, W, _, _, hW, hxW, hchart⟩ := hT.2.2.2 x (hFT (hcF hx))
  obtain ⟨s, hs, hsW⟩ := (nhds_coordinateBoxes x).mem_iff.mp (hW.mem_nhds hxW)
  let Q : Set (Coords n) := {z | ∀ i, s (.inl i) < z i ∧ z i < s (.inr i)}
  have hQ : Definable E Q := dCoordinateBox (s ∘ Sum.inl) (s ∘ Sum.inr)
  have hQo : IsOpen Q := by
    change IsOpen (openBox (s ∘ Sum.inl) (s ∘ Sum.inr))
    exact isOpen_coordinateBox
  have hDim := intrinsicDimension_cell_patch ho D hD c hQ hQo ⟨x, hx, hs⟩
  rw [hcDim] at hDim
  let R := F ∩ Q
  let A := (ContinuousLinearMap.fst ℝ (Coords d) (Coords (n - d))).comp e.toContinuousLinearMap
  have hA : DefinableMap E (fun z : R => A z.val) := dLinearMap (dAnd hF hQ) A.toLinearMap
  have hAt (z : R) : (e z.val).2 = f (A z.val) :=
    ((hchart _ (hsW z.property.2)).mp (hFT z.property.1)).2
  have hinj : Function.Injective (fun z : R => A z.val) := by
    intro j k hjk
    apply Subtype.ext
    apply e.injective
    exact Prod.ext hjk ((hAt j).trans ((congrArg f hjk).trans (hAt k).symm))
  let j : R ≃ range (fun z : R => A z.val) := Equiv.ofInjective _ hinj
  rw [hk', ← hDim]
  exact (intrinsic_dimension_mono E ho (inter_subset_inter_left Q hcF)).trans
    ((intrinsic_dimension_bijection E j hA).le.trans (intrinsic_dimension_le_ambient E ho _))

private theorem coordinate_box_in_open {V : Set (Coords d)} (hV : IsOpen V)
    (hn : V.Nonempty) :
    ∃ a b : Coords d, (openBox a b).Nonempty ∧ openBox a b ⊆ V := by
  obtain ⟨q, hq⟩ := hn
  obtain ⟨s, hs, hsV⟩ := (nhds_coordinateBoxes q).mem_iff.mp (hV.mem_nhds hq)
  exact ⟨s ∘ Sum.inl, s ∘ Sum.inr, ⟨q, hs⟩, hsV⟩

private def normalError (S : Set (Coords n)) (x : Coords n) (u : Euc n) : ℝ :=
  ‖u - tangentProjection S x u‖

private theorem normalError_le_dist {S : Set (Coords n)} {x : Coords n}
    {u w : Euc n} (hw : w ∈ embeddedTangentSpace S x) :
    normalError S x u ≤ ‖u - w‖ := by
  change ‖u - (embeddedTangentSpace S x).starProjection u‖ ≤ ‖u - w‖
  rw [← dist_eq_norm, Submodule.dist_starProjection_eq_infDist, ← dist_eq_norm]
  exact Metric.infDist_le_dist_of_mem hw

private theorem normalError_le_add {S : Set (Coords n)} (x : Coords n) (u w : Euc n) :
    normalError S x u ≤ normalError S x w + 2 * ‖u - w‖ := by
  let P := tangentProjection S x
  have hP : ‖P (u - w)‖ ≤ ‖u - w‖ := Submodule.norm_starProjection_apply_le _ _
  have h₁ := norm_sub_le (u - w) (P (u - w))
  have h₂ := norm_add_le (w - P w) ((u - w) - P (u - w))
  have hEq : w - P w + (u - w - P (u - w)) = u - P u := by
    rw [map_sub]
    abel
  rw [hEq] at h₂
  change ‖u - P u‖ ≤ ‖w - P w‖ + 2 * ‖u - w‖
  linarith

private theorem tangent_velocity {S : Set (Coords n)} {x : Coords n}
    {c : ℝ → Coords n} {v : Coords n} (h0 : c 0 = x)
    (hS : ∀ᶠ r in 𝓝 (0 : ℝ), c r ∈ S) (hd : HasDerivAt c v 0) :
    toEuclidean n v ∈ embeddedTangentSpace S x := by
  apply Submodule.subset_span
  exact ⟨c, h0, hS, by rw [(toEuclidean n).symm_apply_apply]; exact hd⟩

private def graphVelocity (g : Coords d → Coords n) (i : Fin d) (y : Coords d) : Euc n :=
  toEuclidean n (fderiv ℝ g y (Pi.single i 1))

private theorem fault_has_graphVelocity {S T : Set (Coords n)} {y : Coords d}
    {e : Coords n ≃L[ℝ] (Coords d × Coords (n - d))}
    {U : Set (Coords d)} {f : Coords d → Coords (n - d)} {W : Set (Coords n)}
    (hp : 0 < p) (hy : y ∈ U)
    (hchart : IsLocalSmoothGraph p T (e.symm (y, f y)) e U f W)
    (hfault : WhitneyAFault S T (e.symm (y, f y))) :
    ∃ (i : Fin d) (x : ℕ → S) (L : Submodule ℝ (Euc n)),
      Tendsto (fun k => (x k).val) atTop (𝓝 (e.symm (y, f y))) ∧
      Tendsto (fun k => tangentProjection S (x k).val) atTop (𝓝 L.starProjection) ∧
      graphVelocity (fun q => e.symm (q, f q)) i y ∉ L := by
  obtain ⟨hyT, x, L, hx, hP, hL⟩ := hfault
  suffices h : ∃ i, graphVelocity (fun q => e.symm (q, f q)) i y ∉ L by
    obtain ⟨i, hi⟩ := h
    exact ⟨i, x, L, hx, hP, hi⟩
  by_contra! hall
  apply hL
  have hd := ((hchart.2.1.contDiffAt (hchart.1.mem_nhds hy)).differentiableAt
    (by exact_mod_cast (Nat.ne_of_gt hp))).hasFDerivAt
  have hg := e.symm.hasFDerivAt.comp y ((hasFDerivAt_id y).prodMk hd)
  have hder : fderiv ℝ (fun q => e.symm (q, f q)) y = _ := hg.fderiv
  rw [tangentSpace_of_localGraph hp hyT hchart]
  rintro _ ⟨v, rfl⟩
  have hpv : (e (e.symm (y,f y))).1 = y := by rw [e.apply_symm_apply]
  rw [hpv]
  have hmem (i : Fin d) : toEuclidean n (fderiv ℝ (fun q => e.symm (q, f q)) y
      (Pi.single i 1)) ∈ L := hall i
  have hmem' : toEuclidean n (fderiv ℝ (fun q => e.symm (q, f q)) y v) ∈ L := by
    rw [pi_eq_sum_univ' v, map_sum, map_sum]
    exact Submodule.sum_mem L fun i _ => by
      rw [map_smul, map_smul]
      exact L.smul_mem _ (hmem i)
  rw [hder] at hmem'
  exact hmem'

/-- On a patch consisting entirely of faults, a single fixed ambient vector
has uniformly positive normal error near each point of a smaller patch. -/
private theorem uniform_normalError_patch {S : Set (Coords n)} {V : Set (Coords d)}
    (hV : IsOpen V) (hn : V.Nonempty) {g : Coords d → Coords n}
    (hg : ContDiffOn ℝ 1 g V)
    (hfault : ∀ y ∈ V, ∃ (i : Fin d) (x : ℕ → S) (L : Submodule ℝ (Euc n)),
      Tendsto (fun k => (x k).val) atTop (𝓝 (g y)) ∧
      Tendsto (fun k => tangentProjection S (x k).val) atTop (𝓝 L.starProjection) ∧
      graphVelocity g i y ∉ L) :
    ∃ (O : Set (Coords d)) (i : Fin d) (u : Euc n) (η : ℝ),
      IsOpen O ∧ O.Nonempty ∧ O ⊆ V ∧ 0 < η ∧
      (∀ y ∈ O, ‖graphVelocity g i y - u‖ < η / 4) ∧
      ∀ y ∈ O, g y ∈ closure {x ∈ S | η < normalError S x u} := by
  letI : Nonempty V := hn.to_subtype
  letI : BaireSpace V := hV.baireSpace
  let cutoff (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  have hp (k : ℕ) : 0 < cutoff k := by dsimp [cutoff]; positivity
  have hvel (i : Fin d) : ContinuousOn (graphVelocity g i) V := by
    intro y hy
    have h := (hg.contDiffAt (hV.mem_nhds hy)).continuousAt_fderiv (by decide)
    exact ((toEuclidean n).continuous.continuousAt.comp
      (h.clm_apply continuousAt_const)).continuousWithinAt
  let R (k : ℕ) : Set (Coords n × Euc n) :=
    {z | z.1 ∈ S ∧ cutoff k < normalError S z.1 z.2}
  let A (ik : Fin d × ℕ) : Set V :=
    (fun y : V => (g y.val, graphVelocity g ik.1 y.val)) ⁻¹' closure (R ik.2)
  have hc (ik : Fin d × ℕ) : IsClosed (A ik) := isClosed_closure.preimage
    (hg.continuousOn.domRestrict.prodMk (hvel ik.1).domRestrict)
  have hcover : ⋃ ik, A ik = univ := by
    apply eq_univ_of_forall
    intro y
    obtain ⟨i, x, L, hx, hP, hi⟩ := hfault y.val y.property
    let v := graphVelocity g i y.val
    have he : 0 < ‖v - L.starProjection v‖ := by
      apply norm_pos_iff.mpr
      intro h
      exact hi (L.starProjection_eq_self_iff.mp (sub_eq_zero.mp h).symm)
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt he
    have ht := ((tendsto_const_nhds (x := v)).sub
      (tendsto_apply_operator hP (tendsto_const_nhds (x := v)))).norm
    have hR : ∀ᶠ j in atTop, ((x j).val, v) ∈ R k :=
      (ht.eventually (lt_mem_nhds hk)).mono fun j hj => ⟨(x j).property, hj⟩
    exact mem_iUnion.mpr ⟨(i,k), mem_closure_of_tendsto
      (hx.prodMk_nhds tendsto_const_nhds) hR⟩
  obtain ⟨⟨i,k⟩, hk⟩ := nonempty_interior_of_iUnion_of_closed hc hcover
  let B := Subtype.val '' interior (A (i,k))
  have hB : IsOpen B := hV.isOpenMap_subtype_val _ isOpen_interior
  have hBV : B ⊆ V := by rintro _ ⟨y, _, rfl⟩; exact y.property
  obtain ⟨q, hq⟩ := hk.image Subtype.val
  let u := graphVelocity g i q
  let η := cutoff k / 2
  have hη : 0 < η := by dsimp [η]; positivity
  let O := B ∩ (graphVelocity g i) ⁻¹' Metric.ball u (η / 4)
  have hO : IsOpen O := (hvel i |>.mono hBV).isOpen_inter_preimage hB Metric.isOpen_ball
  refine ⟨O, i, u, η, hO, ⟨q, hq, Metric.mem_ball_self (by positivity)⟩,
    inter_subset_left.trans hBV, hη, fun y hy => ?_, ?_⟩
  · exact Metric.mem_ball.mp hy.2
  · intro y hy
    obtain ⟨z, hz, rfl⟩ := hy.1
    have hclose : (g z.val, graphVelocity g i z.val) ∈ closure (R k) := (interior_subset (s := A (i,k)) hz)
    have hv : ‖graphVelocity g i z.val - u‖ < η / 4 := Metric.mem_ball.mp hy.2
    rw [mem_closure_iff] at hclose ⊢
    intro N hN hNy
    obtain ⟨⟨x,w⟩, ⟨hxN, hw⟩, hxS, hxw⟩ := hclose
      (N ×ˢ Metric.ball u (η / 4)) (hN.prod Metric.isOpen_ball) ⟨hNy, hy.2⟩
    have hwu : ‖w - u‖ < η / 4 := Metric.mem_ball.mp hw
    have hbound := normalError_le_add (S := S) x w u
    refine ⟨x, hxN, hxS, ?_⟩
    change cutoff k < normalError S x w at hxw
    dsimp [η] at *
    linarith

private abbrev Pred {ι : Type} (E : Expansion.{0,v,w} ℝ) (P : (ι → ℝ) → Prop) :=
  Definable E {z | P z}

private theorem dGraph {ι κ : Type} {U : Set (ι → ℝ)} {f : (ι → ℝ) → κ → ℝ}
    (hf : DefinableMap E (fun z : U => f z.val)) :
    Pred E (fun z : ι ⊕ κ → ℝ => z ∘ Sum.inl ∈ U ∧ z ∘ Sum.inr = f (z ∘ Sum.inl)) := by
  apply dCongr hf
  intro z
  exact ⟨fun ⟨hz, h⟩ => ⟨⟨_, hz⟩, rfl, h⟩, fun ⟨x, hx, h⟩ => ⟨hx ▸ x.property, hx ▸ h⟩⟩

private theorem definableMap_of_dGraph {ι κ : Type} {U : Set (ι → ℝ)}
    {f : (ι → ℝ) → κ → ℝ}
    (hf : Pred E (fun z : ι ⊕ κ → ℝ => z ∘ Sum.inl ∈ U ∧ z ∘ Sum.inr = f (z ∘ Sum.inl))) :
    DefinableMap E (fun z : U => f z.val) := by
  apply dCongr hf
  intro z
  exact ⟨fun ⟨x, hx, h⟩ => ⟨hx ▸ x.property, hx ▸ h⟩, fun ⟨hz, h⟩ => ⟨⟨_, hz⟩, rfl, h⟩⟩

private theorem dPolynomialLt {ι : Type} (p q : MvPolynomial ι ℝ) :
    Pred E (fun z => eval z p < eval z q) := by
  have h := dEx (dAnd
    (dMember (dIoo' E 0 1) (Sum.inr (0 : Fin 1)))
    (dPolynomialEq (E := E)
      ((rename Sum.inl (q-p)) * (1 - X (Sum.inr 0))) (X (Sum.inr 0))))
  refine dCongr h fun z => ?_
  simp only [eval_mul, eval_rename, Sum.elim_comp_inl, map_sub, eval_X, map_one,
    Sum.elim_inr, mem_Ioo]
  constructor
  · intro hlt
    let r := eval z q - eval z p
    have hr : 0 < r := sub_pos.mpr hlt
    refine ⟨fun _ => r / (1+r), ⟨div_pos hr (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩, ?_⟩
    change r * (1 - r / (1+r)) = r / (1+r)
    field_simp
    ring
  · rintro ⟨w, hw, he⟩
    exact sub_pos.mp (pos_of_mul_pos_left (he ▸ hw.1) (by linarith [hw.2]))

private theorem dLarge_normalError {S : Set (Coords n)}
    (hS : IsDefinableManifold E p d S) {η : ℝ} (hη : 0 < η) (u : Euc n) :
    Definable E {x ∈ S | η < normalError S x u} := by
  let poly : MvPolynomial (Fin n ⊕ (Fin n × Fin n)) ℝ :=
    ∑ i, (C (u i) - ∑ j, X (Sum.inr (i,j)) * C (u j)) ^ 2
  apply dCongr (dEx (dAnd (dProjectionGraph hS) (dPolynomialLt (C (η ^ 2)) poly)))
  intro x
  have he (m : Fin n × Fin n → ℝ)
      (hm : m = coordinateMatrix n (tangentProjection S x)) :
      eval (Sum.elim x m) poly = (normalError S x u)^2 := by
    simp [poly, normalError, EuclideanSpace.real_norm_sq_eq, hm, apply_coordinateMatrix]
  constructor
  · rintro ⟨hx, hn⟩
    refine ⟨coordinateMatrix n (tangentProjection S x), ⟨hx, rfl⟩, ?_⟩
    rw [eval_C, he _ rfl]
    exact (sq_lt_sq₀ hη.le (norm_nonneg _)).mpr hn
  · rintro ⟨m, ⟨hx, hm⟩, hh⟩
    refine ⟨hx, (sq_lt_sq₀ hη.le (norm_nonneg _)).mp ?_⟩
    rwa [eval_C, he m hm] at hh

local notation "TimeCoords" => fun d : ℕ => (Fin d ⊕ Fin 1) → ℝ

private def timeProductEquiv (d : ℕ) : Coords (d+1) ≃L[ℝ] (Coords d × ℝ) where
  toFun z := (z ∘ (finSumFinEquiv ∘ Sum.inl), z (finSumFinEquiv (Sum.inr 0)))
  invFun z := Sum.elim z.1 (fun _ => z.2) ∘ finSumFinEquiv.symm
  left_inv z := by
    funext j
    obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective j
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    rcases i with i | i
    · rfl
    · fin_cases i
      rfl
  right_inv z := by
    ext i <;> simp [Function.comp_def]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := (continuous_pi fun i => continuous_apply _).prodMk (continuous_apply _)
  continuous_invFun := continuous_pi fun j => by
    rcases h : finSumFinEquiv.symm j with i | i
    · simpa only [Function.comp_def, h, Sum.elim_inl] using
        (continuous_apply i).comp (continuous_fst (Y := ℝ))
    · simpa only [Function.comp_apply, h, Sum.elim_inr] using
        (continuous_snd (X := Coords d))

private abbrev timePoint (y : Coords d) (t : ℝ) : TimeCoords d :=
  Sum.elim y (fun _ => t)

private abbrev timeDomain (U : Set (Coords d)) (δ : ℝ) : Set (TimeCoords d) :=
  {z | z ∘ Sum.inl ∈ U ∧ z (Sum.inr 0) ∈ Ioo 0 δ}

private theorem dTimeDomain {U : Set (Coords d)} (hU : Definable E U) (δ : ℝ) :
    Definable E (timeDomain U δ) :=
  dAnd (dPull hU Sum.inl) (dMember (dIoo' E 0 δ) (Sum.inr 0))

private theorem timePoint_parts (z : TimeCoords d) :
    timePoint (z ∘ Sum.inl) (z (Sum.inr 0)) = z := by
  funext j
  rcases j with i | i
  · rfl
  · fin_cases i
    rfl

private theorem timeProductEquiv_apply (z : Coords (d+1)) :
    timeProductEquiv d z = (z ∘ (finSumFinEquiv ∘ Sum.inl), z (finSumFinEquiv (Sum.inr 0))) :=
  rfl

private theorem timeProductEquiv_symm (y : Coords d) (t : ℝ) :
    (timeProductEquiv d).symm (y,t) = timePoint y t ∘ finSumFinEquiv.symm :=
  rfl

private theorem dCloseMapSelection (ho : IsOMinimal E)
    {U : Set (Coords d)} {g : Coords d → Coords n} {B : Set (Coords n)}
    (hU : Definable E U) (hg : DefinableMap E (fun y : U => g y.val))
    (hB : Definable E B) (hclose : ∀ y ∈ U, g y ∈ closure B) :
    ∃ x : (Coords d × ℝ) → Coords n,
      DefinableMap E (fun z : timeDomain U 1 => x (z.val ∘ Sum.inl, z.val (Sum.inr 0))) ∧
      ∀ y ∈ U, ∀ t ∈ Ioo (0 : ℝ) 1, x (y,t) ∈ B ∧ ‖x (y,t) - g y‖ < t := by
  classical
  let R : Set ((Fin d ⊕ Fin 1) ⊕ Fin n → ℝ) := {z |
    z ∘ Sum.inr ∈ B ∧ ‖(z ∘ Sum.inr) - g (z ∘ (Sum.inl ∘ Sum.inl))‖ < z (.inl (.inr 0)) ∧
    z ∘ (Sum.inl ∘ Sum.inl) ∈ U ∧ z (.inl (.inr 0)) ∈ Ioo 0 1}
  have hR : Definable E R := by
    let J := ((Fin d ⊕ Fin 1) ⊕ Fin n) ⊕ Fin n
    let a : Fin d → J := Sum.inl ∘ Sum.inl ∘ Sum.inl
    let b : Fin n → J := Sum.inl ∘ Sum.inr
    let c : Fin n → J := Sum.inr
    let r : J := .inl (.inl (.inr 0))
    let P (i : Fin n) : MvPolynomial J ℝ := X (b i) - X (c i)
    let Q : MvPolynomial J ℝ := X r
    have h₁ := dPull (dGraph (f := g) hg) (Sum.elim a c)
    have h₂ := dPull hB b
    have h₃ := dMember (dIoo' E 0 1) r
    have h₄ : Pred E (fun z : J → ℝ => ∀ i : Fin n, -(z r) < z (b i) - z (c i) ∧
        z (b i) - z (c i) < z r) := by
      apply dFiniteAll
      intro i
      refine dCongr (dAnd (dPolynomialLt (E := E) (-Q) (P i))
        (dPolynomialLt (E := E) (P i) Q)) ?_
      intro z
      simp [P, Q]
    refine dCongr (dEx (dAnd h₁ (dAnd h₂ (dAnd h₃ h₄)))) ?_
    intro z
    change (_ ∧ _ ∧ _ ∧ _) ↔ ∃ w : Coords n,
      ((z ∘ (Sum.inl ∘ Sum.inl) ∈ U) ∧ w = g (z ∘ (Sum.inl ∘ Sum.inl))) ∧
      z ∘ Sum.inr ∈ B ∧ z (.inl (.inr 0)) ∈ Ioo 0 1 ∧
      ∀ i, -(z (.inl (.inr 0))) < z (.inr i) - w i ∧ z (.inr i) - w i < z (.inl (.inr 0))
    constructor
    · rintro ⟨hb, hn, hu, ht⟩
      refine ⟨_, ⟨hu, rfl⟩, hb, ht, fun i => ?_⟩
      exact abs_lt.mp ((pi_norm_lt_iff ht.1).mp hn i)
    · rintro ⟨w, ⟨hu, rfl⟩, hb, ht, hn⟩
      exact ⟨hb, (pi_norm_lt_iff ht.1).mpr fun i => abs_lt.mpr (hn i), hu, ht⟩
  obtain ⟨sel, hsel, hs⟩ := definable_choice E ho (dTimeDomain hU 1) hR (by
    intro z hz
    obtain ⟨x, hx, hb⟩ := Metric.mem_closure_iff.mp (hclose _ hz.1) _ hz.2.1
    refine ⟨x, hx, ?_, hz.1, hz.2⟩
    change ‖x - g (z ∘ Sum.inl)‖ < z (Sum.inr 0)
    rw [norm_sub_rev, ← dist_eq_norm]
    exact hb)
  let x (yt : Coords d × ℝ) := if h : timePoint yt.1 yt.2 ∈ timeDomain U 1
    then sel ⟨_, h⟩ else 0
  refine ⟨x, ?_, ?_⟩
  · have he (z : timeDomain U 1) : x (z.val ∘ Sum.inl, z.val (Sum.inr 0)) = sel z := by
      simp only [x, timePoint_parts, dite_eq_left z.property]
    simpa only [he] using hsel
  · intro y hy t ht
    have hz : timePoint y t ∈ timeDomain U 1 := ⟨hy, ht⟩
    have h := hs ⟨_, hz⟩
    rw [show x (y,t) = sel ⟨timePoint y t,hz⟩ from dite_eq_left hz]
    exact ⟨h.1, h.2.1⟩

private theorem dInitialInterval {G : Set (TimeCoords d)} (hG : Definable E G)
    {U : Set (Coords d)} (hU : Definable E U) :
    Pred E (fun z : TimeCoords d => z ∘ Sum.inl ∈ U ∧ z (Sum.inr 0) ∈ Ioo 0 1 ∧
      ∀ t ∈ Ioo 0 (z (Sum.inr 0)), timePoint (z ∘ Sum.inl) t ∈ G) := by
  refine dAnd (dPull hU Sum.inl) (dAnd (dMember (dIoo' E 0 1) _) ?_)
  apply dCongr (dAll (dImp (dAnd (dPos (E := E) (Sum.inr (0 : Fin 1)))
    (dLt (Sum.inr 0) (Sum.inl (Sum.inr 0)))) (dPull hG (Sum.map Sum.inl id))))
  intro z
  have he (w : Fin 1 → ℝ) :
      Sum.elim z w ∘ Sum.map Sum.inl id = timePoint (z ∘ Sum.inl) (w 0) := by
    funext j
    rcases j with j | j
    · rfl
    · fin_cases j
      rfl
  simp only [he, Sum.elim_inl, Sum.elim_inr]
  exact ⟨fun h w hw => h (w 0) hw, fun h t ht => h (fun _ => t) ht⟩

/-- A dense definable open part of a product contains a smaller product
abutting the zero end of the time interval. -/
private theorem initial_smooth_product (ho : IsOMinimal E)
    {a b : Coords d} (hn : (openBox a b).Nonempty) {x : (Coords d × ℝ) → Coords n}
    (hx : DefinableMap E (fun z : timeDomain (openBox a b) 1 =>
      x (z.val ∘ Sum.inl, z.val (Sum.inr 0)))) :
    ∃ (a' b' : Coords d) (δ : ℝ), (openBox a' b').Nonempty ∧
      openBox a' b' ⊆ openBox a b ∧ 0 < δ ∧ δ ≤ 1 ∧
      ContDiffOn ℝ 1 x (openBox a' b' ×ˢ Ioo 0 δ) := by
  let U := openBox a b
  have hU : Definable E U := dCoordinateBox a b
  have hUo : IsOpen U := isOpen_coordinateBox
  let e := timeProductEquiv d
  let D := e ⁻¹' (U ×ˢ Ioo 0 1)
  let X := x ∘ e
  have hDo : IsOpen D := (hUo.prod isOpen_Ioo).preimage e.continuous
  have heD (z : Coords (d+1)) : z ∈ D ↔ z ∘ finSumFinEquiv ∈ timeDomain U 1 := by
    change timeProductEquiv d z ∈ U ×ˢ Ioo (0 : ℝ) 1 ↔ _
    rw [timeProductEquiv_apply]
    rfl
  have hDd : Definable E D := dCongr (dPull (dTimeDomain hU 1) finSumFinEquiv) heD
  have hX : DefinableMap E (fun z : D => X z.val) := definableMap_of_dGraph (by
    have h := dPull (dGraph (f := fun z => x (z ∘ Sum.inl,z (Sum.inr 0))) hx)
      (Sum.map finSumFinEquiv id)
    apply dCongr h
    intro z
    have heX : X (z ∘ Sum.inl) =
        x ((z ∘ Sum.inl) ∘ finSumFinEquiv ∘ Sum.inl, z (.inl (finSumFinEquiv (.inr 0)))) := by
      unfold X e
      rw [Function.comp_apply, timeProductEquiv_apply]
      rfl
    rw [heX]
    exact and_congr_left' (heD (z ∘ Sum.inl)))
  obtain ⟨V, hVD, hVo, hVd, hVc, hVs⟩ := dense_smooth_open E ho
    (fun j z => X z j) (p := 1) (by omega) hDo hDd
    (fun j => scalarGraph_iff.mp (chart_scalar_graph hX j))
  let G : Set (TimeCoords d) := {z | z ∘ finSumFinEquiv.symm ∈ V}
  let bad := timeDomain U 1 \ G
  have hG : Definable E G := dPull hVd finSumFinEquiv.symm
  have hbad : Definable E bad := dAnd (dTimeDomain hU 1) (dNot hG)
  have hbad' : {z : Coords (d+1) | z ∘ finSumFinEquiv ∈ bad} = D \ V := by
    ext z
    change ((z ∘ finSumFinEquiv ∈ timeDomain U 1) ∧
      ¬ (z ∘ finSumFinEquiv) ∘ finSumFinEquiv.symm ∈ V) ↔ z ∈ D \ V
    rw [← heD]
    simp [Function.comp_def]
  have hbdim : intrinsicDimension E bad < ((d+1 : ℕ) : WithBot ℕ) := by
    rw [← dimension_reindex finSumFinEquiv hbad, hbad']
    apply realDimension_lt_of_empty_interior ho (dAnd hDd (dNot hVd))
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    have hzD := (interior_subset hz).1
    obtain ⟨v, hv, hvV⟩ := mem_closure_iff.mp (hVc hzD) _ isOpen_interior hz
    exact (interior_subset hv).2 hvV
  obtain ⟨hBd, hBdim⟩ := family_dimension_formula E ho bad hbad
  -- An interval in a bad fiber would make that fiber one-dimensional.
  let B := {y | intrinsicDimension E (familyFiber bad y) = (↑(1 : ℕ) : WithBot ℕ)}
  have hB : Definable E B := hBd _
  have hBi : interior B = ∅ := by
    by_contra h
    have hdB : intrinsicDimension E B = (d : WithBot ℕ) :=
      (full_iff_interior_real ho hB).mpr (nonempty_iff_ne_empty.mpr h)
    have hdim : intrinsicDimension E (restrictFamily bad B) = intrinsicDimension E B + (↑(1 : ℕ) : WithBot ℕ) :=
      hBdim 1 ((nonempty_iff_ne_empty.mpr h).mono interior_subset)
    have hRd : Definable E (restrictFamily bad B) := dAnd hbad (dPull hB Sum.inl)
    have hle : intrinsicDimension E (restrictFamily bad B) ≤ intrinsicDimension E bad := by
      rw [← dimension_reindex finSumFinEquiv hRd, ← dimension_reindex finSumFinEquiv hbad]
      exact intrinsic_dimension_mono E ho (fun z hz => hz.1)
    rw [hdim, hdB] at hle
    exact hbdim.not_ge hle
  let U₀ := U \ closure B
  have hU₀ : Definable E U₀ := dAnd hU (dNot (dRealClosure hB))
  have hU₀o : IsOpen U₀ := hUo.sdiff isClosed_closure
  have hU₀n : U₀.Nonempty := by
    obtain ⟨y, hy⟩ := hn
    by_contra h
    have hs : U ⊆ closure B := by
      intro z hz
      by_contra hnz
      exact h ⟨z, hz, hnz⟩
    have hy' := interior_maximal hs hUo hy
    rw [closure_has_empty_interior ho hB hBi] at hy'
    exact hy'
  have htail (y : U₀) : ∃ r ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo 0 r, timePoint y.val t ∈ G := by
    obtain ⟨r, hr, hb | hb⟩ := stableRight_definable ho (dFiber hbad y.val) 0
    · exfalso
      apply y.property.2
      apply subset_closure
      have hFib := dFiber hbad y.val
      have hEq : {w : Fin 1 → ℝ | timePoint y.val (w 0) ∈ bad} = familyFiber bad y.val := by
        ext w
        change Sum.elim y.val (fun _ : Fin 1 => w 0) ∈ bad ↔ Sum.elim y.val w ∈ bad
        rw [show (fun _ : Fin 1 => w 0) = w by funext i; fin_cases i; rfl]
      change Definable E {w : Fin 1 → ℝ | timePoint y.val (w 0) ∈ bad} at hFib
      rw [hEq] at hFib
      refine (full_iff_interior_real ho hFib).mpr ?_
      let J : Set (Fin 1 → ℝ) := {z | z 0 ∈ Ioo 0 r}
      have hJ : IsOpen J := isOpen_Ioo.preimage (continuous_apply 0)
      exact ⟨fun _ => r/2, interior_maximal (show J ⊆ familyFiber bad y.val by
        intro w hw
        have he : (fun _ : Fin 1 => w 0) = w := by funext i; fin_cases i; rfl
        have hm := hb hw
        change timePoint y.val (w 0) ∈ bad at hm
        change Sum.elim y.val (fun _ : Fin 1 => w 0) ∈ bad at hm
        rw [he] at hm
        exact hm) hJ ⟨by linarith, by linarith⟩⟩
    · refine ⟨min (1/2) r, ⟨lt_min (by norm_num) hr, lt_of_le_of_lt (min_le_left _ _) (by norm_num)⟩,
        fun t ht => ?_⟩
      have h1 : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans_le ((min_le_left _ _).trans (by norm_num))⟩
      exact not_not.mp (fun h => hb ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩ ⟨⟨y.property.1, h1⟩, h⟩)
  obtain ⟨r, hr, hrG⟩ := definable_choice E ho hU₀ (dInitialInterval hG hU₀) (by
    intro y hy
    obtain ⟨s, hs, hg⟩ := htail ⟨y, hy⟩
    exact ⟨fun _ => s, hy, hs, hg⟩)
  classical
  let r' (y : Coords d) : Coords 1 := if h : y ∈ U₀ then r ⟨y,h⟩ else 0
  have hr' : DefinableMap E (fun y : U₀ => r' y.val) := by
    have heq (y : U₀) : r' y.val = r y := dite_eq_left y.property
    simpa only [heq] using hr
  obtain ⟨O, hOU, hOo, _, hOc, hOr⟩ := dense_continuous_open ho hU₀o hU₀
    (f := fun j y => r' y j) (fun j => scalarGraph_iff.mp (chart_scalar_graph hr' j))
  have hOn : O.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, closure_empty] at hOc
    exact hU₀n.not_subset_empty hOc
  obtain ⟨q, hq⟩ := hOn
  let δ := r' q 0 / 2
  have hqG := hrG ⟨q,hOU hq⟩
  have hq1 : r' q 0 ∈ Ioo (0 : ℝ) 1 := by
    rw [show r' q = r ⟨q,hOU hq⟩ from dite_eq_left (hOU hq)]
    exact hqG.2.1
  have hδ : 0 < δ := by dsimp [δ]; linarith [hq1.1]
  have hδ1 : δ ≤ 1 := by dsimp [δ]; linarith [hq1.2]
  have hO' := (hOr 0).isOpen_inter_preimage hOo (isOpen_Ioi (a := δ))
  obtain ⟨a', b', hn', hsub⟩ := coordinate_box_in_open hO' ⟨q, hq, by
    show δ < r' q 0
    dsimp [δ]; linarith [hq1.1]⟩
  refine ⟨a', b', δ, hn', fun y hy => (hOU (hsub hy).1).1, hδ, hδ1, ?_⟩
  have hXV : ContDiffOn ℝ 1 X V := contDiffOn_pi.mpr hVs
  have hmap : MapsTo e.symm (openBox a' b' ×ˢ Ioo 0 δ) V := by
    rintro ⟨y,t⟩ ⟨hy,ht⟩
    rw [timeProductEquiv_symm]
    have hy₀ := hOU (hsub hy).1
    have hyt : t < r ⟨y,hy₀⟩ 0 := ht.2.trans (by
      have hh : δ < r' y 0 := (hsub hy).2
      rwa [show r' y = r ⟨y,hy₀⟩ from dite_eq_left hy₀] at hh)
    exact (hrG ⟨y,hy₀⟩).2.2 t ⟨ht.1, hyt⟩
  simpa [X, Function.comp_def] using hXV.comp e.symm.contDiff.contDiffOn hmap

private theorem dChartParametrization
    {V : Set (Coords d)} {f : Coords d → Coords (n-d)}
    (e : Coords n ≃L[ℝ] (Coords d × Coords (n-d)))
    (hf : DefinableMap E (fun q : V => f q.val)) :
    DefinableMap E (fun q : V => e.symm (q.val, f q.val)) := by
  apply definableMap_of_dGraph (f := fun q => e.symm (q, f q))
  let L : (Fin d ⊕ Fin (n-d) → ℝ) →ₗ[ℝ] Coords n :=
    e.symm.toLinearMap.comp
      (LinearEquiv.sumArrowLequivProdArrow (Fin d) (Fin (n-d)) ℝ ℝ).toLinearMap
  apply dCongr (dEx (dAnd
    (dPull (dGraph (f := f) hf) (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr))
    (dLinearGraph L (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr) (Sum.inl ∘ Sum.inr))))
  intro z
  change (_ ∧ _) ↔ ∃ w : Coords (n-d),
    (_ ∈ V ∧ w = f (z ∘ Sum.inl)) ∧ z ∘ Sum.inr = e.symm (z ∘ Sum.inl,w)
  constructor
  · rintro ⟨hz, h⟩
    exact ⟨f (z ∘ Sum.inl), ⟨hz, rfl⟩, h⟩
  · rintro ⟨w, ⟨hz, hw⟩, h⟩
    exact ⟨hz, hw ▸ h⟩

private theorem dSpatialDifference {U V : Set (Coords d)} {δ : ℝ}
    {x : (Coords d × ℝ) → Coords n} {g : Coords d → Coords n}
    (hU : Definable E U) (hUV : U ⊆ V) (hδ : δ ≤ 1)
    (hx : DefinableMap E (fun z : timeDomain V 1 =>
      x (z.val ∘ Sum.inl, z.val (Sum.inr 0))))
    (hg : DefinableMap E (fun y : U => g y.val)) (j : Fin n) :
    Definable E {z : (Fin d ⊕ (Fin 1 ⊕ Fin 1)) → ℝ |
      z ∘ Sum.inl ∈ U ∧ z (.inr (.inl 0)) ∈ Ioo 0 δ ∧
      x (z ∘ Sum.inl, z (.inr (.inl 0))) j - g (z ∘ Sum.inl) j = z (.inr (.inr 0))} := by
  let a : Fin d ⊕ Fin 1 → Fin d ⊕ (Fin 1 ⊕ Fin 1) :=
    Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)
  let J := (Fin d ⊕ (Fin 1 ⊕ Fin 1)) ⊕ (Fin n ⊕ Fin n)
  let b : Fin n → J := Sum.inr ∘ Sum.inl
  let c : Fin n → J := Sum.inr ∘ Sum.inr
  let r : J := .inl (.inr (.inr 0))
  apply dCongr (dEx (dAnd (dPull (dTimeDomain hU δ) (Sum.inl ∘ a))
    (dAnd (dPull (dGraph (f := fun z => x (z ∘ Sum.inl,z (Sum.inr 0))) hx) (Sum.elim (Sum.inl ∘ a) b))
    (dAnd (dPull (dGraph (f := g) hg) (Sum.elim (Sum.inl ∘ Sum.inl) c))
      (dPolynomialEq (X (b j) - X (c j)) (X r))))))
  intro z
  simp only [a, b, c, r, map_sub, eval_X, Sum.elim_inl]
  constructor
  · rintro ⟨hy, ht, he⟩
    exact ⟨Sum.elim (x (z ∘ Sum.inl,z (.inr (.inl 0)))) (g (z ∘ Sum.inl)),
      ⟨hy, ht⟩, ⟨⟨hUV hy, ht.1, ht.2.trans_le hδ⟩, rfl⟩, ⟨hy, rfl⟩, he⟩
  · rintro ⟨w, ⟨hy, ht⟩, ⟨_, hxw⟩, ⟨_, hgw⟩, he⟩
    refine ⟨hy, ht, ?_⟩
    change w (.inl j) - w (.inr j) = z (.inr (.inr 0)) at he
    change w ∘ Sum.inl = x (z ∘ Sum.inl, z (.inr (.inl 0))) at hxw
    change w ∘ Sum.inr = g (z ∘ Sum.inl) at hgw
    exact (congrArg₂ (· - ·) (congrFun hxw j) (congrFun hgw j)).symm.trans he

private theorem spatial_tangent_contradiction (ho : IsOMinimal E)
    {a b a' b' : Coords d} {δ η : ℝ} (hη : 0 < η)
    (hn : (openBox a' b').Nonempty) (hsub : openBox a' b' ⊆ openBox a b)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {S : Set (Coords n)} {x : (Coords d × ℝ) → Coords n} {g : Coords d → Coords n}
    {i : Fin d} {u : Euc n}
    (hvel : ∀ y ∈ openBox a' b', ‖graphVelocity g i y - u‖ < η / 4)
    (hx : DefinableMap E (fun z : timeDomain (openBox a b) 1 =>
      x (z.val ∘ Sum.inl, z.val (Sum.inr 0))))
    (hg : DefinableMap E (fun y : openBox a' b' => g y.val))
    (hgc : ContDiffOn ℝ 1 g (openBox a' b'))
    (hxc : ContDiffOn ℝ 1 x (openBox a' b' ×ˢ Ioo 0 δ))
    (hnear : ∀ y ∈ openBox a b, ∀ t ∈ Ioo (0 : ℝ) 1,
      (x (y,t) ∈ S ∧ η < normalError S (x (y,t)) u) ∧ ‖x (y,t) - g y‖ < t) : False := by
  let U := openBox a' b'
  have hU : Definable E U := dCoordinateBox a' b'
  have hUo : IsOpen U := isOpen_coordinateBox
  let h (j : Fin n) (yt : Coords d × ℝ) := x yt j - g yt.1 j
  have hc : ∀ j, ContDiffOn ℝ 1 (h j) (U ×ˢ Ioo 0 δ) := fun j =>
    (contDiffOn_pi.mp hxc j).sub
      (contDiffOn_pi.mp hgc j |>.comp contDiffOn_fst (fun _ hz => hz.1))
  have hlim (j : Fin n) (y : Coords d) (hy : y ∈ U) :
      Tendsto (fun t => h j (y,t)) (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    apply (nhdsGT_basis 0).eventually_iff.mpr
    refine ⟨min 1 ε, lt_min zero_lt_one hε, fun t ht => ?_⟩
    rw [dist_eq_norm, sub_zero]
    exact (norm_le_pi_norm (x (y,t) - g y) j).trans_lt
      ((hnear y (hsub hy) t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩).2.trans
      (ht.2.trans_le (min_le_right _ _)))
  let bad (j : Fin n) := {y ∈ U | ¬ Tendsto (spatialPartial (h j) i y) (𝓝[>] 0) (𝓝 0)}
  have hb (j : Fin n) : Definable E (bad j) ∧ intrinsicDimension E (bad j) < (d : WithBot ℕ) :=
    tame_spatial_derivative E ho (h j) hδ (dSpatialDifference hU hsub hδ1 hx hg j)
      (hc j) (hlim j) i
  let V (j : Fin n) := U \ closure (bad j)
  have hd (j : Fin n) : U ⊆ closure (V j) := by
    intro y hy
    have hi : interior (bad j) = ∅ := by
      by_contra hh
      exact (hb j).2.ne ((full_iff_interior_real ho (hb j).1).mpr (nonempty_iff_ne_empty.mpr hh))
    have hcl := closure_has_empty_interior ho (hb j).1 hi
    rw [mem_closure_iff]
    intro N hN hyN
    have hnot : ¬ N ∩ U ⊆ closure (bad j) := by
      intro hs
      have hm := interior_maximal hs (hN.inter hUo) (show y ∈ N ∩ U from ⟨hyN,hy⟩)
      rwa [hcl] at hm
    obtain ⟨z, hz, hz'⟩ := not_subset.mp hnot
    exact ⟨z,hz.1,hz.2,hz'⟩
  obtain ⟨W, hWU, _, _, hWd, hWV⟩ := denseOpen_iInter hUo hU
    (V := V) (fun _ => sdiff_subset) (fun _ => hUo.sdiff isClosed_closure)
    (fun j => dAnd hU (dNot (dRealClosure (hb j).1))) hd
  obtain ⟨y, hy⟩ : W.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, closure_empty] at hWd
    exact hn.not_subset_empty hWd
  have hyU := hWU hy
  have hj (j : Fin n) : Tendsto (spatialPartial (h j) i y) (𝓝[>] 0) (𝓝 0) := by
    by_contra hbad
    exact (hWV j hy).2 (subset_closure ⟨hyU, hbad⟩)
  -- Differentiate the selected curves in the chosen spatial direction.
  let v : Coords d := Pi.single i 1
  let w (t : ℝ) : Coords n := fderiv ℝ x (y,t) (v,0)
  let w₀ := fderiv ℝ g y v
  have hgd := ((hgc.contDiffAt (hUo.mem_nhds hyU)).differentiableAt
    (by decide)).hasFDerivAt
  have hgd' (t : ℝ) := hgd.comp (y,t)
    (hasFDerivAt_fst (𝕜 := ℝ) (p := (y,t)))
  have hevent : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 δ :=
    (nhdsGT_basis 0).eventually_iff.mpr ⟨δ, hδ, fun _ ht => ht⟩
  have hwt : Tendsto w (𝓝[>] 0) (𝓝 w₀) := by
    have hdiff : Tendsto (fun t => w t - w₀) (𝓝[>] 0) (𝓝 0) := by
      apply tendsto_pi_nhds.mpr
      intro j
      apply (hj j).congr'
      filter_upwards [hevent] with t ht
      have hxd := ((hxc.contDiffAt ((hUo.prod isOpen_Ioo).mem_nhds
        (mk_mem_prod hyU ht))).differentiableAt (by decide)).hasFDerivAt
      have hh := (ContinuousLinearMap.proj j).hasFDerivAt.comp (y,t) (hxd.sub (hgd' t))
      change fderiv ℝ (h j) (y,t) (v,0) = _
      exact congrArg (fun L : (Coords d × ℝ) →L[ℝ] ℝ => L (v,0)) hh.fderiv
    simpa [sub_add_cancel] using hdiff.add (tendsto_const_nhds (x := w₀))
  have hvlim : Tendsto (fun t => toEuclidean n (w t)) (𝓝[>] 0) (𝓝 (toEuclidean n w₀)) :=
    (toEuclidean n).continuous.continuousAt.tendsto.comp hwt
  have htang (t : ℝ) (ht : t ∈ Ioo 0 δ) :
      toEuclidean n (w t) ∈ embeddedTangentSpace S (x (y,t)) := by
    let c (s : ℝ) := (y + s • v,t)
    have hcd : HasDerivAt c (v,0) 0 := by
      simpa [c] using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y).prodMk
        (hasDerivAt_const (0 : ℝ) t)
    have hc0 : c 0 = (y,t) := by simp [c]
    have hxd := ((hxc.contDiffAt ((hUo.prod isOpen_Ioo).mem_nhds
      (mk_mem_prod hyU ht))).differentiableAt (by decide)).hasFDerivAt
    have hh := hxd.comp_hasDerivAt_of_eq (0 : ℝ) hcd hc0.symm
    apply tangent_velocity (c := x ∘ c) (by simp [hc0])
    · have hcy : ∀ᶠ s in 𝓝 (0 : ℝ), (c s).1 ∈ U :=
        hcd.continuousAt.fst.eventually_mem (hUo.mem_nhds (by simpa only [hc0] using hyU))
      exact hcy.mono fun s hs => (hnear _ (hsub hs) t ⟨ht.1, ht.2.trans_le hδ1⟩).1.1
    · exact hh
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖toEuclidean n (w t) - toEuclidean n w₀‖ < η / 2 :=
    hvlim.eventually (Metric.ball_mem_nhds _ (by positivity))
  obtain ⟨t, ht, hw⟩ := (hevent.and hsmall).exists
  have hw₀ : ‖toEuclidean n w₀ - u‖ < η / 4 := hvel y hyU
  have hnrm := normalError_le_dist (u := u) (htang t ht)
  have hlarge := (hnear y (hsub hyU) t ⟨ht.1, ht.2.trans_le hδ1⟩).1.2
  have htri := norm_sub_le_norm_sub_add_norm_sub (toEuclidean n (w t)) (toEuclidean n w₀) u
  rw [norm_sub_rev u] at hnrm
  linarith

/-- Whitney (a) holds outside a lower-dimensional definable subset of the
lower manifold of an incident pair. -/
theorem whitneyAFault_dimension : whitneyAFaultDimensionStatement.{v,w} := by
  intro n dS dT p E S T ho hS hT hST hcl _
  let F := {y | WhitneyAFault S T y}
  have hF : Definable E F := (whitneyFaults_definable E hS hT hST hcl).1
  have hFT : F ⊆ T := fun _ hy => hy.1
  refine lt_of_le_of_ne (definable_manifold_subset_dimension_le ho hT hF hFT) ?_
  intro hdim
  obtain ⟨y,e,U,f,W,V,hy,hchart,hV,hyV,hVU,hVF,hf⟩ :=
    fullDimension_flatPatch E F T ho hT hF hFT hdim
  let g (q : Coords dT) := e.symm (q,f q)
  have hp := hT.2.1
  have hg : ContDiffOn ℝ 1 g V := e.symm.contDiff.comp_contDiffOn
    (contDiffOn_id.prodMk ((hchart.2.1.of_le (by exact_mod_cast hp)).mono hVU))
  have hpatch (q : Coords dT) (hq : q ∈ V) :
      IsLocalSmoothGraph p T (g q) e U f W :=
    ⟨hchart.1,hchart.2.1,hchart.2.2.1,(hVF q hq).1,hchart.2.2.2.2⟩
  obtain ⟨O,i,u,η,hO,hOn,hOV,hη,hvel,hclose⟩ :=
    uniform_normalError_patch hV ⟨_,hyV⟩ hg
      (fun q hq => fault_has_graphVelocity hp (hVU hq) (hpatch q hq) (hVF q hq).2)
  obtain ⟨a,b,hn,hbox⟩ := coordinate_box_in_open hO hOn
  have hgd (U' : Set (Coords dT)) (hU' : Definable E U') (hs : U' ⊆ V) :
      DefinableMap E (fun y : U' => g y.val) :=
    dRestrictedMap (dChartParametrization e hf) hU' hs
  obtain ⟨x,hx,hnear⟩ := dCloseMapSelection ho (dCoordinateBox a b)
    (hgd _ (dCoordinateBox a b) (hbox.trans hOV)) (dLarge_normalError hS hη u)
    (fun q hq => hclose q (hbox hq))
  obtain ⟨a',b',δ,hn',hsub,hδ,hδ1,hxc⟩ := initial_smooth_product ho hn hx
  exact spatial_tangent_contradiction ho hη hn' hsub hδ hδ1
    (fun q hq => hvel q (hbox (hsub hq))) hx
    (hgd _ (dCoordinateBox a' b') (hsub.trans (hbox.trans hOV)))
    (hg.mono (hsub.trans (hbox.trans hOV))) hxc hnear

end
end JointGeometry.GEO13
