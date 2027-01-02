import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.MonomorphismObstruction
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.MovieInsertion
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.MovieFormal
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.MovieImmersion
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.MovieSpherePatch
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.MovieTubePatch

noncomputable section
open scoped Manifold ContDiff InnerProductSpace
open IndexGeometry.GEO12 IndexGeometry.TOP05 IndexGeometry.TOP05.BordismSpec
namespace IndexGeometry.TOP08.MovieInsertion
open NormalSpec NormalMapSpec CoreSpec CoreMovieSpec MovieImmersionSpec MovieFormalSpec
open JointTopology.Homotopy Filter Topology
open MovieSpherePatchSpec (Spatial Sheet flat EndZone SheetOp sheetBase Patch)
open MovieTubePatchSpec (Domain Comparison)
set_option maxHeartbeats 1200000

section
variable {Y : Type} [TopologicalSpace Y] {U G : Type}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

lemma continuousRetraction (A : C(Y,U →L[ℝ] G)) (ha : ∀ y, Function.Injective (A y)) :
    ∃ J : C(Y,G →L[ℝ] U), ∀ y u, J y (A y u) = u := by
  let E := EuclideanSpace ℝ (Fin (Module.finrank ℝ G))
  let e : G ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
  let B y := e.toContinuousLinearMap.comp (A y)
  have cb : Continuous B := continuous_const.clm_comp A.continuous
  let D y := ContinuousLinearMap.adjoint (B y)
  have cd : Continuous D := ContinuousLinearMap.adjoint.continuous.comp cb
  let M y := (D y).comp (B y)
  have cm : Continuous M := cd.clm_comp cb
  have hi (y) : (M y).IsInvertible := by
    have inj : Function.Injective (M y).toLinearMap :=
      (B y).adjoint_comp_self_injective_iff.mpr (e.injective.comp (ha y))
    exact ⟨(LinearEquiv.ofBijective (M y).toLinearMap
      ⟨inj,LinearMap.surjective_of_injective inj⟩).toContinuousLinearEquiv,rfl⟩
  have ci : Continuous fun y => (M y).inverse :=
    continuous_iff_continuousAt.mpr fun y =>
      ((hi y).contDiffAt_map_inverse (n := 1)).continuousAt.comp cm.continuousAt
  exact ⟨⟨fun y => (M y).inverse.comp ((D y).comp e.toContinuousLinearMap),
    ci.clm_comp (cd.clm_comp continuous_const)⟩,fun y u => (hi y).inverse_apply_self u⟩

/-- A condition propagated in both directions near the time diagonal holds
throughout the interval. Compactness makes each step uniform in the base. -/
lemma propagate [CompactSpace Y] (p : Time → Prop)
    (R : (Time × Time) × Y → G →L[ℝ] G) (cr : Continuous R)
    (diag : ∀ t y v, R ((t,t),y) v = v)
    (step : ∀ s t, (∀ y, Function.Injective (R ((s,t),y))) → p s → p t)
    (start : p 0) : p 1 := by
  let bad := {q | ¬ Function.Injective (R q)}
  have closed : IsClosed (Prod.fst '' bad) :=
    isClosedMap_fst_of_compactSpace _ (ContinuousLinearMap.isOpen_injective.preimage cr).isClosed_compl
  have localStep (s : Time) : ∀ᶠ t in 𝓝 s, p s ↔ p t := by
    have ok : (s,s) ∈ (Prod.fst '' bad)ᶜ := by
      rintro ⟨⟨a,y⟩,h,rfl'⟩
      change a = (s,s) at rfl'
      subst a
      exact h (fun u v he => by rwa [diag,diag] at he)
    have hn := closed.isOpen_compl.mem_nhds ok
    filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds hn,
      (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds hn] with t h j
    exact ⟨step s t (fun y => Classical.byContradiction fun b => h ⟨((s,t),y),b,rfl⟩),
      step t s (fun y => Classical.byContradiction fun b => j ⟨((t,s),y),b,rfl⟩)⟩
  have cl : IsClopen {s | p s} :=
    ⟨isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun s h =>
       (localStep s).mono fun _ e => mt e.mpr h),
     isOpen_iff_mem_nhds.mpr fun s h => (localStep s).mono fun _ e => e.mp h⟩
  exact (show (1 : Time) ∈ {s | p s} by rw [cl.eq_univ ⟨0,start⟩]; trivial)
end

variable {k m : ℕ} {X : TopCat.{0}} {ξ : Oriented X}
  {P : Representative (2*k+1) ξ} {x : P.M} {d : HMarkedDisk.Spec.Chart k}

/-- Relative transport, allowing the centre itself to move. -/
lemma transport (g : C(Time × Domain k,P.M))
    (H : C(Time × Domain k,N k →L[ℝ] V P.b.ambient))
    (inj : ∀ z u, inner ℝ z.2.2.val u = 0 → H z u = 0 → u = 0)
    (tan : ∀ z u, H z u ∈ LinearMap.range (derivative P.M P.b.emb (g z)))
    (A : Set (Domain k))
    (fix : ∀ t y, y ∈ A → g (t,y) = g (0,y) ∧ H (t,y) = H (0,y))
    (W : C(Domain k,T k →L[ℝ] V P.b.ambient))
    (full : ∀ y, MovieFormal.FullAt P (g (0,y)) y.2 (W y))
    (init : ∀ y u, inner ℝ y.2.val u = 0 → W y (u,0) = H (0,y) u) :
    ∃ Z : C(Domain k,T k →L[ℝ] V P.b.ambient),
      (∀ y, MovieFormal.FullAt P (g (1,y)) y.2 (Z y)) ∧ Set.EqOn Z W A ∧
      ∀ y u, inner ℝ y.2.val u = 0 → Z y (u,0) = H (1,y) u := by
  let G := V P.b.ambient
  let B (z : Time × Domain k) := (H z).prod (innerSL ℝ z.2.2.val)
  have cb : Continuous B := continuous_clm_apply.mpr fun u =>
    (H.continuous.clm_apply continuous_const).prodMk
      (continuous_snd.snd.subtype_val.inner continuous_const)
  obtain ⟨J,hJ⟩ := continuousRetraction ⟨B,cb⟩ (fun z =>
    (injective_iff_map_eq_zero (B z)).mpr fun u h =>
      inj z u (congrArg Prod.snd h) (congrArg Prod.fst h))
  let L z := (J z).comp (ContinuousLinearMap.inl ℝ G ℝ)
  have cl : Continuous L := J.continuous.clm_comp continuous_const
  have hl (z : Time × Domain k) (u) (hu : inner ℝ z.2.2.val u = 0) :
      L z (H z u) = u := by
    have e : (H z u,(0:ℝ)) = B z u := Prod.ext rfl hu.symm
    exact (congrArg (J z) e).trans (hJ z u)
  obtain ⟨Q,hq⟩ := MovieFormal.tangentProjector P
  let D z := LinearMap.range (derivative P.M P.b.emb (g z))
  let q := Q.comp g
  have mem (z) (v) : q z v ∈ D z := (hq _).1 _
  have onD (z) (v) (h : v ∈ D z) : q z v = v := (hq _).2.1 _ h
  let R (a b : Time × Domain k) : G →L[ℝ] G :=
    (q b).comp (q a) + (ContinuousLinearMap.id ℝ G - q b).comp
      (ContinuousLinearMap.id ℝ G - q a) +
      (H b - (q b).comp (H a)).comp ((L a).comp (q a))
  have formula (a b) (v : G) :
      R a b v = q b (q a v) + ((v - q a v) - q b (v - q a v)) +
        (H b (L a (q a v)) - q b (H a (L a (q a v)))) := rfl
  have same (a b) (eq : q b = q a) (eh : H b = H a) (v) : R a b v = v := by
    rw [formula,eq,eh,map_sub,onD _ _ (mem _ _),onD _ _ (tan _ _)]
    abel
  let p (t : Time) := ∃ Z : C(Domain k,T k →L[ℝ] G),
      (∀ y, MovieFormal.FullAt P (g (t,y)) y.2 (Z y)) ∧ Set.EqOn Z W A ∧
      ∀ y u, inner ℝ y.2.val u = 0 → Z y (u,0) = H (t,y) u
  let a (z : (Time × Time) × Domain k) := (z.1.1,z.2)
  let b (z : (Time × Time) × Domain k) := (z.1.2,z.2)
  have ca : Continuous a := continuous_fst.fst.prodMk continuous_snd
  have cb' : Continuous b := continuous_fst.snd.prodMk continuous_snd
  have cr : Continuous fun z => R (a z) (b z) := by
    have qa := q.continuous.comp ca
    have qb := q.continuous.comp cb'
    exact ((qb.clm_comp qa).add ((continuous_const.sub qb).clm_comp
      (continuous_const.sub qa))).add (((H.continuous.comp cb').sub
        (qb.clm_comp (H.continuous.comp ca))).clm_comp ((cl.comp ca).clm_comp qa))
  refine propagate p _ cr (fun t y => same (t,y) (t,y) rfl rfl) ?_ ⟨W,full,Set.eqOn_refl _ _,init⟩
  rintro s t hi ⟨Z,hz,he,ht⟩
  let M y := R (s,y) (t,y)
  have cm : Continuous M := cr.comp ((continuous_const (y := (s,t))).prodMk continuous_id)
  refine ⟨⟨fun y => (M y).comp (Z y),cm.clm_comp Z.continuous⟩,?_,?_,?_⟩
  · intro y
    obtain ⟨rad,mono,ran⟩ := hz y
    refine ⟨(congrArg (M y) rad).trans (map_zero _),fun u v hu h =>
      mono u v hu (hi y (h.trans (map_zero (M y)).symm)),?_⟩
    have iff (v) : M y v ∈ D (t,y) ↔ v ∈ D (s,y) := by
      have comm : q (t,y) (M y v) = M y (q (s,y) v) := by
        unfold M
        rw [formula,formula _ _ (q (s,y) v),onD _ _ (mem _ _)]
        simp only [map_add,map_sub,onD _ _ (mem _ _),onD _ _ (tan _ _),
          sub_self,map_zero,add_zero]
      constructor
      · intro h
        have e : q (s,y) v = v := hi y (comm.symm.trans (onD _ _ h))
        exact e ▸ mem (s,y) v
      · intro h
        rw [onD _ _ h] at comm
        exact comm ▸ mem (t,y) (M y v)
    ext v
    constructor
    · rintro ⟨w,rfl⟩
      apply (iff _).mpr
      unfold D
      rw [← ran]
      exact ⟨w,rfl⟩
    · intro hv
      obtain ⟨u,rfl⟩ := LinearMap.surjective_of_injective
        (f := (M y).toLinearMap) (hi y) v
      have hu : u ∈ LinearMap.range (Z y).toLinearMap := by rw [ran]; exact (iff u).mp hv
      obtain ⟨w,rfl⟩ := hu
      exact ⟨w,rfl⟩
  · intro y hy
    apply ContinuousLinearMap.ext
    intro v
    have e := (fix t y hy).1.trans (fix s y hy).1.symm
    exact (same (s,y) (t,y) (congrArg Q e) ((fix t y hy).2.trans (fix s y hy).2.symm)
      (Z y v)).trans (DFunLike.congr_fun (he hy) v)
  · intro y u hu
    change R (s,y) (t,y) (Z y (u,0)) = _
    rw [ht y u hu,formula,onD _ _ (tan _ _),hl (s,y) u hu,sub_self,map_zero]
    abel

lemma finish {A B : ListData P x d m} {F L : Family P.M k m} {W : FramesOver P m}
    (hw : Formal A B F W) {δ : ℝ} (pos : 0 < δ) (cmp : ∀ i, Comparison P F L W δ i) :
    Move P F L ∧ ∃ Z : FramesOver P m, Formal A B L Z ∧ MovieInsertionSpec.Actual P L Z := by
  choose g H g₀ g₁ inj tan fix init last using cmp
  constructor
  · intro i
    refine ⟨g i,fun s y => g₀ i (s,y),fun s y => g₁ i (s,y),?_⟩
    intro t s y hs
    refine ((fix i t (s,y) ?_).1).trans (g₀ i (s,y))
    rcases hs with rfl|rfl
    · exact Or.inl pos.le
    · exact Or.inr (sub_le_self 1 pos.le)
  let C : Set (Domain k) := {y | y.1.val ≤ δ ∨ 1-δ ≤ y.1.val}
  choose Z full eq act using fun i => transport (P := P) (g i) (H i) (inj i) (tan i)
    C (fix i) (W i) (fun y => by rw [g₀]; exact hw.1 i y.1 y.2) (init i)
  obtain ⟨ε,hε,ha,hb⟩ := hw.2
  refine ⟨Z,⟨?_,min δ ε,lt_min pos hε,?_,?_⟩,fun i s y u h =>
    (act i (s,y) u h).trans (last i s y u h)⟩
  · intro i s y
    have h := full i (s,y)
    rw [g₁] at h
    exact h
  · intro s hs i y u v hu
    rw [eq i (show (s,y) ∈ C from Or.inl (le_min_iff.mp hs).1)]
    exact ha s (le_min_iff.mp hs).2 i y u v hu
  · intro s hs i y u v hu
    rw [eq i (show (s,y) ∈ C from Or.inr ((sub_le_sub_left (min_le_left δ ε) 1).trans hs))]
    exact hb s ((sub_le_sub_left (min_le_right δ ε) 1).trans hs) i y u v hu


/-- A radial model before normalization. Its second component uses the actual
signed differential at the unique inverse image of the south pole. -/
def cone (r : ℝ) (L : Joint k ≃L[ℝ] Joint k) (z : Joint k) : Col k :=
  let a := max 0 (1 - ‖z‖ / r)
  (1-2*a, a • L z)

lemma straightenBubble {v : Joint k → Col k} {ρ σ : ℝ} (hv : bubble v ρ σ) :
    ∃ (L : Joint k ≃L[ℝ] Joint k) (δ : ℝ),
      0 < σ * L.toContinuousLinearMap.det ∧ 0 < δ ∧
      ∀ r, 0 < r → r ≤ δ → ∀ z (t : Time),
        (1-t.val) • v z + t.val • cone r L z ≠ 0 := by
  obtain ⟨cv,unit,_,south,sign⟩ := hv
  let f := fun z => (v z).2
  have df : HasFDerivAt f (fderiv ℝ f 0) 0 :=
    (cv.snd.differentiable (by simp) 0).hasFDerivAt
  have nz : (fderiv ℝ f 0).toLinearMap.det ≠ 0 :=
    right_ne_zero_of_mul (ne_of_gt sign)
  let L := (LinearMap.equivOfDetNeZero _ nz).toContinuousLinearEquiv
  have e : L.toContinuousLinearMap = fderiv ℝ f 0 := rfl
  have d : HasFDerivAt (L.symm ∘ f) (ContinuousLinearMap.id ℝ _) 0 := by
    rw [← e] at df
    have eq : L.symm.toContinuousLinearMap.comp L.toContinuousLinearMap =
        ContinuousLinearMap.id ℝ _ := ContinuousLinearMap.ext L.symm_apply_apply
    rw [← eq]
    exact (L.symm.toContinuousLinearMap.hasFDerivAt).comp 0 df
  have zero := (south 0).mpr rfl
  have f0 : f 0 = 0 := by simp [f,zero,axis]
  obtain ⟨δ,hδ,small⟩ := Metric.mem_nhds_iff.mp
    ((hasFDerivAt_iff_isLittleO_nhds_zero.mp d).bound (show (0:ℝ) < 1/2 by norm_num))
  refine ⟨L,δ,sign,hδ,?_⟩
  intro r hr hrd z t h
  let a := max 0 (1 - ‖z‖ / r)
  have h₁ : (1-t.val) * (v z).1 + t.val * (1-2*a) = 0 := congrArg Prod.fst h
  have h₂ : (1-t.val) • f z + t.val • (a • L z) = 0 := congrArg Prod.snd h
  by_cases hz : z = 0
  · subst z
    simp [a,zero,axis] at h₁
    linarith
  rcases lt_or_ge ‖z‖ r with hsmall|hbig
  · have ha : 0 < a := lt_max_of_lt_right (sub_pos.mpr ((div_lt_one hr).mpr hsmall))
    have err : ‖L.symm (f z) - z‖ ≤ 1/2 * ‖z‖ := by
      have hh := small (show z ∈ Metric.ball 0 δ by
        rw [Metric.mem_ball,dist_zero_right]; exact hsmall.trans_le hrd)
      simpa [f0] using hh
    have he : (1-t.val) • (L.symm (f z) - z) =
        -((1-t.val + t.val*a) • z) := by
      have hh := congrArg L.symm h₂
      rw [map_add,map_smul,map_smul,map_smul,L.symm_apply_apply,map_zero,smul_smul] at hh
      rw [smul_sub,add_smul,eq_neg_of_add_eq_zero_left hh]
      abel
    have ht := t.property
    have ht' : 0 < 1-t.val + t.val*a := by
      rcases ht.2.eq_or_lt with e'|e'
      · rw [e']; simpa using ha
      · exact add_pos_of_pos_of_nonneg (sub_pos.mpr e') (mul_nonneg ht.1 ha.le)
    have hn := congrArg norm he
    rw [norm_neg,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr ht.2),abs_of_pos ht'] at hn
    have hlt : (1-t.val) * (1/2) < 1-t.val + t.val*a := by
      linarith [mul_nonneg ht.1 ha.le]
    nlinarith [mul_lt_mul_of_pos_right hlt (norm_pos_iff.mpr hz),
      mul_le_mul_of_nonneg_left err (sub_nonneg.mpr ht.2)]
  · have ha : a = 0 := max_eq_left (sub_nonpos.mpr ((one_le_div hr).mpr hbig))
    rw [ha] at h₁ h₂
    have ht : 1-t.val ≠ 0 := by intro e'; rw [e'] at h₁; linarith
    have hf : (v z).2 = 0 := (smul_eq_zero.mp (by simpa using h₂ :
      (1-t.val) • f z = 0)).resolve_left ht
    have hsq := unit z
    simp [hf,roundSq] at hsq
    have hne : (v z).1 ≠ -1 := fun e' => hz ((south z).mp (Prod.ext e' (by simp [hf,axis])))
    have ho : (v z).1 = 1 := by
      rcases hsq with h'|h'
      · exact h'
      · contradiction
    rw [ho] at h₁
    linarith

lemma bubbleDeformation {v : Joint k → Col k} {ρ σ : ℝ} (hv : bubble v ρ σ)
    (hr : 0 < ρ) :
    ∃ (L : Joint k ≃L[ℝ] Joint k) (r : ℝ) (H : C(Time × Joint k,Col k)),
      0 < σ * L.toContinuousLinearMap.det ∧ 0 < r ∧ r ≤ ρ ∧
      (∀ z, H (0,z) = v z) ∧ (∀ z, H (1,z) = cone r L z) ∧
      (∀ p, H p ≠ 0) ∧ ∀ t z, ρ ≤ ‖z‖ → H (t,z) = axis k := by
  obtain ⟨L,δ,sign,hd,ne⟩ := straightenBubble hv
  let r := min ρ δ
  have hp : 0 < r := lt_min hr hd
  have cc : Continuous (cone r L) := by unfold cone; fun_prop
  let H : C(Time × Joint k,Col k) :=
    ⟨fun p => (1-p.1.val) • v p.2 + p.1.val • cone r L p.2,
      ((continuous_const.sub continuous_fst.subtype_val).smul
        (hv.1.continuous.comp continuous_snd)).add
        (continuous_fst.subtype_val.smul (cc.comp continuous_snd))⟩
  refine ⟨L,r,H,sign,hp,min_le_left _ _,fun z => ?_,fun z => ?_,
    fun p => ne r hp (min_le_right _ _) p.2 p.1,?_⟩
  · change (1-(0:ℝ)) • v z + (0:ℝ) • cone r L z = _
    simp
  · change (1-(1:ℝ)) • v z + (1:ℝ) • cone r L z = _
    simp
  intro t z hz
  have hq : ρ^2 ≤ roundSq z := by
    rw [Prod.norm_def,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs] at hz
    unfold roundSq
    rcases le_max_iff.mp hz with h|h
    · rcases le_max_iff.mp h with h|h
      · nlinarith [sq_nonneg z.1.2,sq_nonneg z.2]
      · nlinarith [sq_abs z.1.2,sq_nonneg ‖z.1.1‖,sq_nonneg z.2]
    · nlinarith [sq_abs z.2,sq_nonneg ‖z.1.1‖,sq_nonneg z.1.2]
  have hc : cone r L z = axis k := by
    have ha : max 0 (1-‖z‖ / r) = 0 :=
      max_eq_left (sub_nonpos.mpr ((one_le_div hp).mpr ((min_le_left ρ δ).trans hz)))
    simp [cone,ha,axis]
  change (1-t.val) • v z + t.val • cone r L z = _
  rw [hc,hv.2.2.1 z hq,← add_smul,sub_add_cancel,one_smul]


section Rays
open NormedSpace
def tent (z : Joint k) : Col k := (2*‖z‖-1,(1-‖z‖) • z)

lemma tent_ne (z : Joint k) : tent z ≠ 0 := by
  intro h
  have a : 2*‖z‖-1 = 0 := congrArg Prod.fst h
  have b : (1-‖z‖) • z = 0 := congrArg Prod.snd h
  rcases smul_eq_zero.mp b with e | e
  · linarith
  · simp [e] at a

lemma tent_edge (z : Joint k) (hz : ‖z‖ = 1) : tent z = axis k := by
  norm_num [tent,hz,axis]

lemma tent_axis {z : Joint k} {c : ℝ} (hc : 0 < c)
    (e : tent z = c • axis k) : ‖z‖ = 1 := by
  have a : 2*‖z‖-1 = c * 1 := congrArg Prod.fst e
  have b : (1-‖z‖) • z = 0 := by simpa [tent,axis] using congrArg Prod.snd e
  rcases smul_eq_zero.mp b with h|h
  · linarith
  · rw [h,norm_zero] at a; linarith

lemma tent_ray {z w : Joint k} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) {c : ℝ}
    (hc : 0 < c) (e : tent z = c • tent w) : z = w ∨ ‖z‖ = 1 := by
  rcases hz.eq_or_lt with h|h
  · exact Or.inr h
  rcases hw.eq_or_lt with j|j
  · rw [tent_edge _ j] at e
    exact Or.inr (tent_axis hc e)
  have a : 2*‖z‖-1 = c * (2*‖w‖-1) := congrArg Prod.fst e
  have b : (1-‖z‖) • z = c • (1-‖w‖) • w := congrArg Prod.snd e
  have bn := congrArg norm b
  simp only [norm_smul,Real.norm_eq_abs,abs_of_pos hc,abs_of_pos (sub_pos.mpr h),
    abs_of_pos (sub_pos.mpr j)] at bn
  have eq : (‖z‖ - ‖w‖) * (‖z‖*‖w‖ + (1-‖z‖)*(1-‖w‖)) = 0 := by
    linear_combination (1-‖w‖)*‖w‖ * a - (2*‖w‖-1) * bn
  have pos := add_pos_of_nonneg_of_pos (mul_nonneg (norm_nonneg z) (norm_nonneg w))
    (mul_pos (sub_pos.mpr h) (sub_pos.mpr j))
  have he := sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right pos.ne')
  rw [he] at a b bn
  have one : c = 1 := by
    by_cases h0 : ‖w‖ = 0
    · rw [h0] at a; linarith
    exact mul_right_cancel₀ (mul_pos (sub_pos.mpr j)
      ((norm_nonneg _).lt_of_ne (Ne.symm h0))).ne' (by rw [one_mul]; exact bn.symm)
  rw [one,one_smul] at b
  exact Or.inl (smul_right_injective (Joint k) (sub_pos.mpr j).ne' b)

lemma tent_onto (p : Col k) (hp : p ≠ 0) :
    ∃ z : Joint k, ‖z‖ ≤ 1 ∧ ∃ c : ℝ, 0 < c ∧ tent z = c • p := by
  obtain ⟨u,w⟩ := p
  by_cases h : w = 0
  · subst w
    have hu : u ≠ 0 := fun e => hp (by rw [e]; rfl)
    rcases lt_or_gt_of_ne hu with h|h
    · refine ⟨0,by simp,-u⁻¹,neg_pos.mpr (inv_lt_zero.mpr h),?_⟩
      ext <;> simp [tent,hu]
    · let z : Joint k := (0,1)
      have hz : ‖z‖ = 1 := by simp [z,Prod.norm_def]
      refine ⟨z,hz.le,u⁻¹,inv_pos.mpr h,?_⟩
      rw [tent_edge _ hz]
      simp [axis,hu]
  have hw := norm_pos_iff.mpr h
  let f (s : ℝ) := (2*s-1) * ‖w‖ - (1-s)*s*u
  have cf : Continuous f := by unfold f; fun_prop
  obtain ⟨s,hs,eq⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1 by norm_num)
    cf.continuousOn (show (0:ℝ) ∈ Set.Icc (f 0) (f 1) by
      unfold f; constructor <;> linarith)
  unfold f at eq
  have spos : 0 < s := hs.1.lt_of_ne (by intro e; rw [← e] at eq; linarith)
  have slt : s < 1 := hs.2.lt_of_ne (by intro e; rw [e] at eq; linarith)
  have n : ‖(s/‖w‖) • w‖ = s := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos spos hw),div_mul_cancel₀ _ hw.ne']
  refine ⟨(s/‖w‖) • w,n.le.trans hs.2,(1-s)*(s/‖w‖),
    mul_pos (sub_pos.mpr slt) (div_pos spos hw),?_⟩
  unfold tent
  rw [n,smul_smul]
  refine Prod.ext ?_ rfl
  change 2*s-1 = (1-s)*(s/‖w‖)*u
  field_simp
  linarith

end Rays
open P202Specs.Topology NormedSpace
variable {n : ℕ}

abbrev Round (n : ℕ) := C1_1.Spec.Sphere (n+2)
abbrev Chart (k n : ℕ) := Col k ≃L[ℝ] EuclideanSpace ℝ (Fin (n+2+1))

/-- Keep track of the boundary in the parametrization of the closed unit ball. -/
structure Box (k n : ℕ) where
  f : C(UnitCube (n+2),Joint k)
  inj : Function.Injective f
  bound : ∀ t, ‖f t‖ ≤ 1
  edge : ∀ t, ‖f t‖ = 1 ↔ t ∈ CubeBoundary (n+2)
  onto : ∀ z, ‖z‖ ≤ 1 → ∃ t, f t = z

def direction (J : Chart k n) (w : Col k) (hw : w ≠ 0) : Round n :=
  ⟨normalize (J w),mem_sphere_zero_iff_norm.mpr
    (norm_normalize ((map_ne_zero_iff J J.injective).mpr hw))⟩

lemma direction_cont {Y : Type} [TopologicalSpace Y] (J : Chart k n)
    {f : Y → Col k} (cf : Continuous f) (hf : ∀ y, f y ≠ 0) :
    Continuous fun y => direction J (f y) (hf y) := by
  have c := J.continuous.comp cf
  exact ((c.norm.inv₀ fun y => norm_ne_zero_iff.mpr
    ((map_ne_zero_iff J J.injective).mpr (hf y))).smul c).subtype_mk _

lemma direction_ray {J : Chart k n} {u v : Col k} {hu : u ≠ 0} {hv : v ≠ 0}
    (e : direction J u hu = direction J v hv) : ∃ c : ℝ, 0 < c ∧ u = c • v := by
  have h : normalize (J u) = normalize (J v) := congrArg Subtype.val e
  refine ⟨‖J u‖ * ‖J v‖⁻¹,mul_pos (norm_pos_iff.mpr ((map_ne_zero_iff J J.injective).mpr hu))
    (inv_pos.mpr (norm_pos_iff.mpr ((map_ne_zero_iff J J.injective).mpr hv))),J.injective ?_⟩
  rw [map_smul,mul_smul]
  change J u = ‖J u‖ • normalize (J v)
  rw [← h,norm_smul_normalize]

lemma axis_ne (k : ℕ) : axis k ≠ 0 := fun h => one_ne_zero (α := ℝ) (congrArg Prod.fst h)

def pole (J : Chart k n) := direction J (axis k) (axis_ne k)

def tentCube (J : Chart k n) (B : Box k n) : CubeMap (n+2) (pole J) :=
  ⟨⟨fun t => direction J (tent (B.f t)) (tent_ne _),
    direction_cont J (show Continuous (fun t => tent (B.f t)) by unfold tent; fun_prop)
      (fun _ => tent_ne _)⟩,fun t ht =>
    Subtype.ext (congrArg (fun z => normalize (J z)) (tent_edge _ ((B.edge t).mpr ht)))⟩

theorem tent_presentation (J : Chart k n) (B : Box k n) :
    C2_6.Spec.presentation (tentCube J B) := by
  have surj : Function.Surjective (tentCube J B).val := by
    intro p
    have np := mem_sphere_zero_iff_norm.mp p.property
    have h : J.symm p.val ≠ 0 := (map_ne_zero_iff _ J.symm.injective).mpr
      (norm_ne_zero_iff.mp (by rw [np]; norm_num))
    obtain ⟨z,hz,c,hc,e⟩ := tent_onto _ h
    obtain ⟨t,ht⟩ := B.onto z hz
    refine ⟨t,Subtype.ext ?_⟩
    change normalize (J (tent (B.f t))) = p.val
    rw [ht,e,map_smul,J.apply_symm_apply,normalize_smul_of_pos hc,
      normalize_eq_self_of_norm_eq_one np]
  refine ⟨.of_surjective_continuous surj (tentCube J B).val.continuous,?_,?_⟩
  · intro t
    refine ⟨fun h => ?_,(tentCube J B).property t⟩
    obtain ⟨_,hc,e⟩ := direction_ray (J := J) (u := tent (B.f t)) (v := axis k)
      (hu := tent_ne _) (hv := axis_ne _) h
    exact (B.edge t).mp (tent_axis hc e)
  · intro s t h
    obtain ⟨_,hc,e⟩ := direction_ray (J := J) (u := tent (B.f s)) (v := tent (B.f t))
      (hu := tent_ne _) (hv := tent_ne _) h
    exact (tent_ray (B.bound s) (B.bound t) hc e).imp (fun eq => B.inj eq) fun he =>
      (tentCube J B).property s ((B.edge s).mp he)

open Metric in
lemma box_exists (dim : k = n+1) : Nonempty (Box k n) := by
  obtain ⟨d,hd⟩ := HCubeSphere.disk (n+2)
  let E := EuclideanSpace ℝ (Fin (n+2))
  let e : E ≃L[ℝ] Joint k := ContinuousLinearEquiv.ofFinrankEq (by
    simp [E,Joint,Base,CoreSpec.E,Module.finrank_prod,dim])
  let U := closedBall (0 : E) 1
  have hc : Convex ℝ (e '' U) := (convex_closedBall _ _).linear_image e.toLinearMap
  have hi : (interior (e '' U)).Nonempty := by
    change (interior (e.toHomeomorph '' U)).Nonempty
    rw [← Homeomorph.image_interior]
    exact Set.Nonempty.image _ ⟨0,mem_interior_iff_mem_nhds.mpr
      (closedBall_mem_nhds _ one_pos)⟩
  have hK : IsCompact (e '' U) := (isCompact_closedBall _ _).image e.continuous
  obtain ⟨g,_,hg,hf⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    hc hi hK.isBounded
  let T := e.toHomeomorph.trans g
  rw [hK.isClosed.closure_eq,Set.image_image] at hg
  change T '' U = closedBall 0 1 at hg
  change g '' frontier (e.toHomeomorph '' U) = _ at hf
  rw [← Homeomorph.image_frontier,Set.image_image,show frontier U = sphere (0 : E) 1 from
    frontier_closedBall _ one_ne_zero] at hf
  change T '' sphere (0 : E) 1 = sphere 0 1 at hf
  refine ⟨⟨⟨fun t => T (d t).val,T.continuous.comp d.continuous.subtype_val⟩,
    T.injective.comp (Subtype.val_injective.comp d.injective),?_,?_,?_⟩⟩
  · intro t
    apply mem_closedBall_zero_iff.mp
    rw [← hg]
    exact ⟨_,(d t).property,rfl⟩
  · intro t
    change ‖T (d t).val‖ = 1 ↔ _
    rw [← mem_sphere_zero_iff_norm,← hf,T.injective.mem_set_image]
    exact hd t
  · intro z hz
    have h : z ∈ T '' U := hg.symm ▸ mem_closedBall_zero_iff.mpr hz
    obtain ⟨u,hu,rfl⟩ := h
    obtain ⟨t,ht⟩ := d.surjective ⟨u,hu⟩
    exact ⟨t,congrArg (fun w => T w.val) ht⟩

def readCube (J : Chart k n) (f : C(UnitCube (n+2),Col k)) (ne : ∀ t, f t ≠ 0)
    (edge : ∀ t ∈ CubeBoundary (n+2), f t = axis k) : CubeMap (n+2) (pole J) :=
  ⟨⟨_,direction_cont J f.continuous ne⟩,fun t ht =>
    Subtype.ext (congrArg (fun z => normalize (J z)) (edge t ht))⟩

lemma cone_axis {r : ℝ} (hr : 0 < r) (L : Joint k ≃L[ℝ] Joint k)
    (z : Joint k) (hz : r ≤ ‖z‖) : cone r L z = axis k := by
  have ha : max 0 (1-‖z‖ / r) = 0 :=
    max_eq_left (sub_nonpos.mpr ((one_le_div hr).mpr hz))
  simp [cone,ha,axis]

lemma cone_presentation (J : Chart k n) (B : Box k n)
    {r : ℝ} (hr : 0 < r) (L : Joint k ≃L[ℝ] Joint k)
    (q : CubeMap (n+2) (pole J))
    (hq : ∀ t, (q.val t).val = normalize (J (cone r L (r • B.f t)))) :
    C2_6.Spec.presentation q := by
  let S := (LinearEquiv.smulOfNeZero ℝ (Joint k) r hr.ne').toContinuousLinearEquiv
  let T := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (S.trans L)
  let J' := T.trans J
  have a : pole J = pole J' := by
    apply Subtype.ext
    change normalize (J (axis k)) = normalize (J (T (axis k)))
    rw [show T (axis k) = axis k from Prod.ext rfl (map_zero (S.trans L))]
  have e : q.val = (tentCube J' B).val := by
    ext t : 1
    apply Subtype.ext
    rw [hq]
    change _ = normalize (J (T (tent (B.f t))))
    congr 2
    have h : ‖r • B.f t‖ / r = ‖B.f t‖ := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,mul_div_cancel_left₀ _ hr.ne']
    unfold cone
    rw [h,max_eq_right (sub_nonneg.mpr (B.bound _))]
    refine Prod.ext ?_ ?_
    · change 1-2*(1-‖B.f t‖) = 2*‖B.f t‖-1
      ring
    · change (1-‖B.f t‖) • L (r • B.f t) = (S.trans L) ((1-‖B.f t‖) • B.f t)
      exact (map_smul (S.trans L) (1-‖B.f t‖) (B.f t)).symm
  unfold C2_6.Spec.presentation
  rw [e,a]
  exact tent_presentation J' B

lemma read_path (J : Chart k n) (H : C(Time × UnitCube (n+2),Col k))
    (ne : ∀ p, H p ≠ 0) (edge : ∀ s t, t ∈ CubeBoundary (n+2) → H (s,t) = axis k) :
    ∃ a b : CubeMap (n+2) (pole J), cubeClass a = cubeClass b ∧
      (∀ t, (a.val t).val = normalize (J (H (0,t)))) ∧
      (∀ t, (b.val t).val = normalize (J (H (1,t)))) := by
  let q (s : Time) := readCube J ⟨fun t => H (s,t),
    H.continuous.comp (continuous_const.prodMk continuous_id)⟩ (fun t => ne (s,t)) (edge s)
  refine ⟨q 0,q 1,?_,fun _ => rfl,fun _ => rfl⟩
  apply congrArg MulOpposite.op
  apply Quotient.sound
  refine ⟨⟨⟨⟨_,direction_cont J H.continuous ne⟩,fun _ => rfl,fun _ => rfl⟩,?_⟩⟩
  intro s t ht
  exact Subtype.ext (congrArg (fun w => normalize (J w))
    ((edge s t ht).trans (edge 0 t ht).symm))

lemma bubble_class (J : Chart k n) (B : Box k n)
    {v : Joint k → Col k} {ρ σ R : ℝ} (hv : bubble v ρ σ)
    (hp : 0 < ρ) (hR : ρ ≤ R) :
    ∃ a b : CubeMap (n+2) (pole J),
      (∀ t, (a.val t).val = normalize (J (v (R • B.f t)))) ∧
      cubeClass a = cubeClass b ∧ C2_6.Spec.presentation b := by
  obtain ⟨L,r,H,_,hr,hle,h0,h1,ne,edge⟩ := bubbleDeformation hv hp
  have norm (t) (ht : t ∈ CubeBoundary (n+2)) (u : ℝ) (hu : 0 < u) :
      ‖u • B.f t‖ = u := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hu,(B.edge t).mpr ht,mul_one]
  obtain ⟨a,b,eq,ha,hb⟩ := read_path J
    ⟨fun p => H (p.1,R • B.f p.2),H.continuous.comp (continuous_fst.prodMk
      ((continuous_const (y := R)).smul (B.f.continuous.comp continuous_snd)))⟩
    (fun _ => ne _) (fun s t ht => edge s _ (hR.trans_eq (norm t ht R (hp.trans_le hR)).symm))
  let u (s : Time) := R + s.val * (r-R)
  have cu : Continuous u := by unfold u; fun_prop
  have low (s) : r ≤ u s := by
    unfold u
    nlinarith [s.property.2,hle.trans hR]
  let F : C(Time × UnitCube (n+2),Col k) :=
    ⟨fun p => cone r L (u p.1 • B.f p.2),by unfold cone; fun_prop⟩
  have nz (p) : F p ≠ 0 := by
    change cone r L _ ≠ 0
    rw [← h1]
    exact ne _
  obtain ⟨c,d,eq',hc,hd⟩ := read_path J F nz (fun s t ht =>
    cone_axis hr L _ (by rw [norm t ht _ (hr.trans_le (low s))]; exact low s))
  have bc : b = c := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro t
    apply Subtype.ext
    rw [hb,hc]
    change normalize (J (H (1,R • B.f t))) = normalize (J (cone r L (u 0 • B.f t)))
    rw [h1,show u 0 = R by simp [u]]
  refine ⟨a,d,fun t => (ha t).trans (congrArg (fun w => normalize (J w)) (h0 _)),
    eq.trans ((congrArg cubeClass bc).trans eq'),cone_presentation J B hr L d ?_⟩
  intro t
  rw [hd]
  change normalize (J (cone r L (u 1 • B.f t))) = _
  rw [show u 1 = r by simp [u]]

section Stiefel
open JointTopology.Bundles.Stages FirstGroup
open C1_8.Spec (F)
open private inducedEquiv from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C4_3

/-- The degree coordinate is based at the given frame. Its positive generator
is chosen by the oriented bubble itself. Reversing a cube coordinate then
gives its inverse in this same coordinate. -/
theorem bubbleGenerator {N j : ℕ} (x : Frames N j)
    (e : ↥(F drop x) ≃ₜ Round n) (J : Chart k n) (B : Box k n)
    (base : e (C1_8.Spec.pt drop x) = pole J)
    {v : Joint k → Col k} {ρ σ R : ℝ} (hv : bubble v ρ σ)
    (hp : 0 < ρ) (hR : ρ ≤ R) :
    ∃ a : CubeMap (n+2) x, Generator (n+1) x (cubeClass a) ∧
      ∀ t, ∃ w : F drop x, w.val = a.val t ∧
        (e w).val = normalize (J (v (R • B.f t))) := by
  obtain ⟨q,b,hq,eq,hb⟩ := bubble_class J B hv hp hR
  obtain ⟨_,d,hd,_⟩ := (C2_6.degree n (pole J)).2 b hb
  let D : DegreeCoord (n+1) x :=
    (inducedEquiv (n+1) e base).trans d.toMultiplicativeRight
  let f : PointedMap _ _ (C1_8.Spec.pt drop x) (pole J) := ⟨⟨e,e.continuous⟩,base⟩
  let g : PointedMap _ _ (pole J) (C1_8.Spec.pt drop x) :=
    ⟨⟨e.symm,e.symm.continuous⟩,e.symm_apply_eq.mpr base.symm⟩
  let w := cubeMap g q
  have one : D (cubeClass w) = Multiplicative.ofAdd 1 := by
    change Multiplicative.ofAdd (d (Additive.ofMul (cubeClass (cubeMap f w)))) = _
    have id : cubeMap f w = q :=
      Subtype.ext (ContinuousMap.ext fun t => e.apply_symm_apply (q.val t))
    rw [id,eq,hd]
  refine ⟨cubeMap (C1_4.Spec.incl (C1_8.Spec.pt drop x)) w,⟨D,?_⟩,?_⟩
  · rw [← one,D.symm_apply_apply]
    rfl
  · intro t
    refine ⟨e.symm (q.val t),rfl,?_⟩
    rw [e.apply_symm_apply,hq]

variable {Y : Type} [TopologicalSpace Y] {y : Y}

def prepend (i : Fin (n+2)) (a b : CubeMap (n+2) y) : ℕ → CubeMap (n+2) y
  | 0 => b
  | l+1 => GenLoop.transAt i a (prepend i a b l)

lemma prepend_class (i : Fin (n+2)) (a b : CubeMap (n+2) y) (l : ℕ) :
    cubeClass (prepend i a b l) = cubeClass a ^ l * cubeClass b := by
  induction l with
  | zero => simp [prepend]
  | succ l ih =>
    rw [prepend,pow_succ',mul_assoc,← ih]
    apply MulOpposite.unop_injective
    exact (HomotopyGroup.mul_spec (i := i)).symm

lemma reverse_class (i : Fin (n+2)) (a : CubeMap (n+2) y) :
    cubeClass (GenLoop.symmAt i a) = (cubeClass a)⁻¹ := by
  apply MulOpposite.unop_injective
  exact (HomotopyGroup.inv_spec (i := i)).symm

/-- Literal time concatenation of finitely many copies of a generator or its
reverse cancels any prescribed relative cube, including the trivial one. -/
theorem cancel_cube {N j : ℕ} (dim : N = j + (n+3)) {x : Frames N j}
    (i : Fin (n+2)) (a b : CubeMap (n+2) x) (ha : Generator (n+1) x (cubeClass a)) :
    ∃ (l : ℕ) (u : CubeMap (n+2) x), (u = a ∨ u = GenLoop.symmAt i a) ∧
      Nonempty (CubeHomotopy (prepend i u b l) GenLoop.const) := by
  obtain ⟨d,hd⟩ := ha
  obtain ⟨m,hm⟩ := (Mono.degrees N j n dim x).2 d ((cubeClass b)⁻¹)
  rw [hd] at hm
  have finish (u : CubeMap (n+2) x) (l : ℕ) (e : cubeClass u ^ l = (cubeClass b)⁻¹) :
      Nonempty (CubeHomotopy (prepend i u b l) GenLoop.const) := by
    apply (C1_1.representatives.2 _ _ _ _ _).mp
    rw [prepend_class,e,inv_mul_cancel]
    rfl
  cases m with
  | ofNat l => exact ⟨l,a,Or.inl rfl,finish a l (by simpa using hm)⟩
  | negSucc l =>
    refine ⟨l+1,_,Or.inr rfl,finish _ _ ?_⟩
    rw [reverse_class,inv_pow]
    simpa using hm

end Stiefel

def inSpace (k : ℕ) : Spatial k →L[ℝ] Joint k :=
  ((ContinuousLinearMap.fst ℝ (CoreSpec.E (k-1)) ℝ).prod 0).prod
    (ContinuousLinearMap.snd ℝ _ _)

def sheet (h : Joint k → Col k) (z : Joint k) : Sheet k := (z.1.1,h z)

def partialD (h : Joint k → Col k) (z : Joint k) : Spatial k →L[ℝ] Sheet k :=
  (ContinuousLinearMap.fst ℝ (CoreSpec.E (k-1)) ℝ).prod
    ((fderiv ℝ h z).comp (inSpace k))

lemma partialD_eq {h : Joint k → Col k} (ch : ContDiff ℝ ∞ h) (z : Joint k) :
    (fderiv ℝ (sheet h) z).comp (inSpace k) = partialD h z := by
  let p := (ContinuousLinearMap.fst ℝ (CoreSpec.E (k-1)) ℝ).comp
    (ContinuousLinearMap.fst ℝ (Base k) ℝ)
  have e : HasFDerivAt (sheet h) (p.prod (fderiv ℝ h z)) z :=
    p.hasFDerivAt.prodMk (ch.differentiable (by simp) z).hasFDerivAt
  rw [e.fderiv]
  rfl

lemma partialD_out {h : Joint k → Col k} {a : ℝ}
    (out : ∀ z, a ≤ ‖z‖ → h z = z.2 • axis k) {z : Joint k} (hz : a < ‖z‖) :
    partialD h z = flat (axis k) := by
  let p := (ContinuousLinearMap.snd ℝ (Base k) ℝ).smulRight (axis k)
  have eq : h =ᶠ[𝓝 z] p := (continuous_norm.continuousAt.eventually
    (Ioi_mem_nhds hz)).mono fun t ht => out t (le_of_lt ht)
  unfold partialD
  rw [eq.fderiv_eq,p.hasFDerivAt.fderiv]
  rfl

/-- Straighten the graph columns while undoing the integral correction.
Both operations preserve the horizontal projection. -/
lemma straighten_sheet {v : Joint k → Col k} {χ : ℝ → ℝ}
    (cv : Continuous v) (ch : ContDiff ℝ ∞ (height v χ))
    (nz : ∀ z (r : Time), v z - r.val • (χ z.2 • jump v z.1) ≠ 0)
    (last : ∀ z, fderiv ℝ (height v χ) z (0,1) = corrected v χ z) :
    ∃ H : C(Time × Joint k,Spatial k →L[ℝ] Sheet k),
      (∀ z, H (0,z) = flat (v z)) ∧
      (∀ z, H (1,z) = (fderiv ℝ (sheet (height v χ)) z).comp (inSpace k)) ∧
      (∀ p, Function.Injective (H p)) ∧
      ∀ z, v z = axis k → partialD (height v χ) z = flat (axis k) →
        ∀ t, H (t,z) = flat (axis k) := by
  let h := height v χ
  let H (p : Time × Joint k) :=
    (1-p.1.val) • flat (v p.2) + p.1.val • partialD h p.2
  have cf : Continuous fun z => flat (v z) := continuous_clm_apply.mpr fun u =>
    continuous_const.prodMk ((continuous_const (y := u.2)).smul cv)
  have cd : Continuous (partialD h) := continuous_clm_apply.mpr fun u =>
    continuous_const.prodMk ((ch.continuous_fderiv (by simp)).clm_apply
      (continuous_const (y := inSpace k u)))
  have cH : Continuous H := ((continuous_const.sub continuous_fst.subtype_val).smul
    (cf.comp continuous_snd)).add (continuous_fst.subtype_val.smul (cd.comp continuous_snd))
  refine ⟨⟨H,cH⟩,fun z => ?_,fun z => ?_,?_,?_⟩
  · change H (0,z) = _
    apply ContinuousLinearMap.ext; intro u; simp [H,ContinuousLinearMap.smul_apply]
  · rw [partialD_eq ch]
    change H (1,z) = _
    apply ContinuousLinearMap.ext; intro u; simp [H,h,ContinuousLinearMap.smul_apply]
  · rintro ⟨t,z⟩
    apply (injective_iff_map_eq_zero (H (t,z))).mpr
    rintro ⟨u,s⟩ eq
    have eu : (1-t.val) • u + t.val • u = 0 := congrArg Prod.fst eq
    rw [← add_smul,sub_add_cancel,one_smul] at eu
    subst u
    have es : (1-t.val) • (s • v z) + t.val • fderiv ℝ h z ((0,0),s) = 0 :=
      congrArg Prod.snd eq
    have line : (((0,0),s) : Joint k) = s • (0,1) := by simp
    rw [line,map_smul,last z,corrected,smul_comm (1-t.val) s,smul_comm t.val s,
      ← smul_add,smul_sub,← add_sub_assoc,← add_smul,sub_add_cancel,one_smul] at es
    exact Prod.ext rfl ((smul_eq_zero.mp es).resolve_right (nz z t))
  · intro z e f t
    change H (t,z) = _
    unfold H h
    rw [e,f]
    apply ContinuousLinearMap.ext; intro u
    rw [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,
      ← add_smul,sub_add_cancel,one_smul]

/-- In a product sheet chart there is a smooth displacement and a continuous
path of monomorphisms from its last-column model to its derivative,
relative to the exterior of a smaller box. -/
theorem loop_sheet (loops : CoreMovieSpec.loop) (hk : 2 ≤ k)
    {ε : ℝ} (hε : 0 < ε) {σ : ℝ} (hs : σ = 1 ∨ σ = -1) :
    ∃ (ρ : ℝ) (v h : Joint k → Col k) (H : C(Time × Joint k,Spatial k →L[ℝ] Sheet k)),
      0 < ρ ∧ ρ < ε/4 ∧ bubble v ρ σ ∧ ContDiff ℝ ∞ h ∧
      (∀ z, ‖h z - z.2 • axis k‖ < ε) ∧
      (∀ p, Function.Injective (H p)) ∧
      (∀ z, H (0,z) = flat (v z)) ∧
      (∀ z, H (1,z) = (fderiv ℝ (sheet h) z).comp (inSpace k)) ∧
      ∀ z, 3*ε/4 < ‖z‖ → h z = z.2 • axis k ∧ ∀ t, H (t,z) = flat (axis k) := by
  obtain ⟨ρ,v,χ,hρ,small,bub,_,_,_,_,smooth,est⟩ := loops k hk ε hε σ hs
  obtain ⟨H,h0,h1,inj,fix⟩ := straighten_sheet bub.1.continuous smooth
    (fun z => (est z).2.1) (fun z => (est z).2.2.2.2.1)
  have out (z : Joint k) (hz : 3*ε/4 ≤ ‖z‖) : height v χ z = z.2 • axis k := by
    rw [height,(est z).2.2.2.1 hz,add_zero]
  refine ⟨ρ,v,height v χ,H,hρ,small,bub,smooth,?_,inj,h0,h1,?_⟩
  · intro z
    rw [height,add_sub_cancel_left]
    exact (est z).2.2.1
  intro z hz
  obtain ⟨_,_,G,_,_,_,g0,_,_,ge⟩ := bubbleDeformation bub hρ
  have eq : v z = axis k := (g0 z).symm.trans (ge 0 z (by linarith))
  exact ⟨out z hz.le,fix z eq (partialD_out out hz)⟩

section Coordinates
open JointTopology.Bundles.Stages FirstGroup
open C1_8.Spec (F)

/-- Read the complementary block in linear isometric coordinates. -/
lemma columnChart {N j : ℕ} (dim : N = j + (n+3))
    (a : JointTopology.Bundles.Stages.V ℝ N j) :
    ∃ (Y : Ambient ℝ (n+3) →ₗᵢ[ℝ] Ambient ℝ N)
      (u : Round n ≃ₜ UnitComplement a), Set.range Y = Columns.perp a ∧ ∀ z, (u z).val = Y z.val := by
  obtain ⟨W,hW,⟨L⟩⟩ := Columns.perpendicularCoordinates a
  have hdim : Module.finrank ℝ W = n+3 := by
    rw [L.toLinearEquiv.finrank_eq,finrank_euclideanSpace_fin]
    omega
  let E := ((stdOrthonormalBasis ℝ W).reindex (finCongr hdim)).repr
  let Y : Ambient ℝ (n+3) →ₗᵢ[ℝ] Ambient ℝ N := W.subtypeₗᵢ.comp E.symm.toLinearIsometry
  let f (w : Round n) : UnitComplement a := ⟨Y w.val,by
    rw [Y.norm_map]; exact mem_sphere_zero_iff_norm.mp w.property,by
    have hw : (E.symm w.val).val ∈ (W : Set _) := (E.symm w.val).property
    rw [hW] at hw
    exact hw⟩
  have cf : Continuous f := (Y.continuous.comp continuous_subtype_val).subtype_mk _
  have bij : Function.Bijective f := by
    refine ⟨fun v w e => Subtype.ext (Y.injective (congrArg (fun z : UnitComplement a => z.val) e)),?_⟩
    intro w
    let v : W := ⟨w.val,show w.val ∈ (W : Set _) by rw [hW]; exact w.property.2⟩
    refine ⟨⟨E v,mem_sphere_zero_iff_norm.mpr ((E.norm_map v).trans w.property.1)⟩,?_⟩
    exact Subtype.ext (congrArg (fun z : W => z.val) (E.symm_apply_apply v))
  refine ⟨Y,Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f bij) cf,?_,fun _ => rfl⟩
  rw [← hW]
  ext z
  constructor
  · rintro ⟨w,rfl⟩
    exact (E.symm w).property
  · intro hz
    let w : W := ⟨z,hz⟩
    exact ⟨E w,congrArg (fun v : W => v.val) (E.symm_apply_apply w)⟩

theorem linearGenerator {N j : ℕ} (dim : N = j + (n+3))
    (a : JointTopology.Bundles.Stages.V ℝ N j) (J : Chart k n) (B : Box k n)
    {v : Joint k → Col k} {ρ σ R : ℝ} (hv : bubble v ρ σ)
    (hp : 0 < ρ) (hR : ρ ≤ R) :
    ∃ (Y : Ambient ℝ (n+3) →ₗᵢ[ℝ] Ambient ℝ N) (x : Frames N j) (q : CubeMap (n+2) x),
      Set.range Y = Columns.perp a ∧ drop x = a ∧ last x = Y (normalize (J (axis k))) ∧
      Generator (n+1) x (cubeClass q) ∧
      ∀ t, drop (q.val t) = a ∧ last (q.val t) = Y (normalize (J (v (R • B.f t)))) := by
  obtain ⟨Y,u,perp,hu⟩ := columnChart dim a
  let x := JointTopology.Bundles.Stages.join a (u (pole J))
  have dx : drop x = a := drop_join ..
  let e₀ : ↥(F drop x) ≃ₜ UnitComplement a :=
    (Homeomorph.setCongr (show F drop x = {z | drop z = a} by unfold F; rw [dx])).trans
      (fiberHomeo a)
  let e := e₀.trans u.symm
  have base : e (C1_8.Spec.pt drop x) = pole J :=
    u.symm_apply_eq.mpr (Subtype.ext (last_join ..))
  obtain ⟨q,gen,hq⟩ := bubbleGenerator x e J B base hv hp hR
  refine ⟨Y,x,q,perp,dx,(last_join ..).trans (hu _),gen,?_⟩
  intro t
  obtain ⟨w,hw,hval⟩ := hq t
  rw [← hw,← hval]
  refine ⟨w.property.trans dx,?_⟩
  have eq : u (e w) = e₀ w := u.apply_symm_apply _
  exact (congrArg Subtype.val eq.symm).trans (hu _)

end Coordinates

section Differential
set_option synthInstance.maxHeartbeats 150000
open RelativeCore hiding atCore

lemma sphereDerivative {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : ℝ × T k → G) (g : T k → G) (s : ℝ) (y : S k)
    (df : DifferentiableAt ℝ f (s,pt y)) (dg : DifferentiableAt ℝ g (pt y))
    (e : ∀ z : S k, f (s,pt z) = g (pt z))
    (u : N k) (hu : inner ℝ y.val u = 0) :
    fderiv ℝ f (s,pt y) (0,u,0) = fderiv ℝ g (pt y) (u,0) := by
  let j : N k → T k := fun z => (unitVec z,0)
  let a : N k → ℝ × T k := fun z => (s,j z)
  have eq : f ∘ a =ᶠ[𝓝 y.val] g ∘ j := by
    filter_upwards [eventually_ne_nhds (MovieImmersion.radial_ne y)] with z hz
    exact e ⟨unitVec z,mem_sphere_zero_iff_norm.mpr (by
      simp [unitVec,norm_smul,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)])⟩
  have dj := ((unitVec_smooth (MovieImmersion.radial_ne y)).differentiableAt
    (by simp)).hasFDerivAt.prodMk (hasFDerivAt_const (0 : N k) y.val)
  have da := (hasFDerivAt_const s y.val).prodMk dj
  have ej : j y.val = pt y := by simp [j,pt,unitVec,mem_sphere_zero_iff_norm.mp y.property]
  have ea : a y.val = (s,pt y) := Prod.ext rfl ej
  have he := eq.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ (show DifferentiableAt ℝ f (a y.val) by rwa [ea]) da.differentiableAt,
    fderiv_comp _ (show DifferentiableAt ℝ g (j y.val) by rwa [ej]) dj.differentiableAt,
    ea,ej] at he
  have ha : fderiv ℝ a y.val u = (0,u,0) := by
    rw [show fderiv ℝ a y.val = _ from da.fderiv]
    exact Prod.ext rfl (Prod.ext (unitVec_deriv y u hu) rfl)
  have hj : fderiv ℝ j y.val u = (u,0) := by
    rw [show fderiv ℝ j y.val = _ from dj.fderiv]
    exact Prod.ext (unitVec_deriv y u hu) rfl
  simpa only [ContinuousLinearMap.comp_apply,ha,hj] using DFunLike.congr_fun he u

def tangential (y : S k) : N k →L[ℝ] N k :=
  ContinuousLinearMap.id ℝ _ - (innerSL ℝ y.val).smulRight y.val

lemma tangential_fix {y : S k} {u : N k} (hu : inner ℝ y.val u = 0) :
    tangential y u = u := by
  change u - inner ℝ y.val u • y.val = u
  rw [hu,zero_smul,sub_zero]

lemma frameInverse {A B : ListData P x d m} {F : Family P.M k m} {W : FramesOver P m}
    (hw : Formal A B F W) (i : Fin m) :
    ∃ J : C(Domain k,V P.b.ambient →L[ℝ] T k),
      (∀ z u v, inner ℝ z.2.val u = 0 → J z (W i z (u,v)) = (u,v)) ∧
      ∀ z w, w ∈ LinearMap.range (W i z).toLinearMap →
        inner ℝ z.2.val (J z w).1 = 0 ∧ W i z (J z w) = w := by
  let U := EuclideanSpace ℝ (Fin (Module.finrank ℝ (T k)))
  let e : U ≃L[ℝ] T k := ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin
  let K (z : Domain k) := (W i z).prod ((innerSL ℝ z.2.val).comp
    (ContinuousLinearMap.fst ℝ (N k) (N k)))
  have ck : Continuous K := continuous_clm_apply.mpr fun u =>
    ((W i).continuous.clm_apply continuous_const).prodMk
      (continuous_snd.subtype_val.inner continuous_const)
  have ik (z : Domain k) : Function.Injective (K z) := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨u,v⟩ h
    have f := (hw.1 i z.1 z.2).2.1 u v (congrArg Prod.snd h) (congrArg Prod.fst h)
    exact Prod.ext f.1 f.2
  obtain ⟨L,hl⟩ := continuousRetraction
    (⟨fun z => (K z).comp e.toContinuousLinearMap,ck.clm_comp continuous_const⟩ :
      C(Domain k,U →L[ℝ] V P.b.ambient × ℝ)) (fun z => (ik z).comp e.injective)
  let J z := e.toContinuousLinearMap.comp ((L z).comp (ContinuousLinearMap.inl ℝ _ ℝ))
  have left (z : Domain k) (u v : N k) (hu : inner ℝ z.2.val u = 0) :
      J z (W i z (u,v)) = (u,v) := by
    have eq : (W i z (u,v),(0:ℝ)) = K z (u,v) := Prod.ext rfl hu.symm
    change e (L z (W i z (u,v),0)) = (u,v)
    rw [eq]
    have hh := hl z (e.symm (u,v))
    change L z (K z (e (e.symm (u,v)))) = _ at hh
    rw [e.apply_symm_apply] at hh
    rw [hh,e.apply_symm_apply]
  refine ⟨⟨J,continuous_const.clm_comp (L.continuous.clm_comp continuous_const)⟩,left,?_⟩
  rintro z _ ⟨⟨u,v⟩,rfl⟩
  have eq : W i z (u,v) = W i z (slice z.2 u,v) := by
    have sub : (slice z.2 u,v) = (u,v) - inner ℝ z.2.val u • (z.2.val,(0 : N k)) :=
      Prod.ext rfl (by simp)
    rw [sub,map_sub,map_smul,(hw.1 i z.1 z.2).1,smul_zero,sub_zero]
  change inner ℝ z.2.val (J z (W i z (u,v))).1 = 0 ∧
    W i z (J z (W i z (u,v))) = W i z (u,v)
  rw [eq,left z _ _ (slice_orth _ _)]
  exact ⟨slice_orth _ _,rfl⟩

/-- Coordinates of the spatial derivative in the prescribed moving frame.
The two product collars give the standard inclusion on both ends. -/
lemma differentialCoordinates {A B : ListData P x d m} {F : Family P.M k m}
    {W : FramesOver P m} (hi : Immersed A B F) (hw : Formal A B F W) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i,
    ∃ D : C(Domain k,N k →L[ℝ] T k),
      (∀ z u, inner ℝ z.2.val (D z u).1 = 0) ∧
      (∀ z u, inner ℝ z.2.val u = 0 → D z u = 0 → u = 0) ∧
      (∀ z u, inner ℝ z.2.val u = 0 →
        W i z (D z u) = fderiv ℝ (P.b.emb ∘ F i) (z.1.val,pt z.2) (0,u,0)) ∧
      ∀ z, z.1.val ≤ δ ∨ 1-δ ≤ z.1.val → ∀ u, D z u = (slice z.2 u,0) := by
  obtain ⟨α,hα,a₀,a₁⟩ := hi.2
  obtain ⟨β,hβ,b₀,b₁⟩ := hw.2
  refine ⟨min α β,lt_min hα hβ,fun i => ?_⟩
  obtain ⟨J,left,right⟩ := frameInverse hw i
  let f := P.b.emb ∘ F i
  let p (z : Domain k) := (z.1.val,pt z.2)
  have cp : Continuous p := continuous_fst.subtype_val.prodMk
    (continuous_snd.subtype_val.prodMk continuous_const)
  have df (z) : ContDiffAt ℝ ∞ f (p z) :=
    ((P.b.regular.1 _).comp (p z) (hi.1 i z.1 z.2).1).contDiffAt
  have cd : Continuous fun z => fderiv ℝ f (p z) :=
    continuous_iff_continuousAt.mpr fun z =>
      ((df z).continuousAt_fderiv (by simp)).comp cp.continuousAt
  let U (z : Domain k) : N k →L[ℝ] ℝ × T k := (0 : N k →L[ℝ] ℝ).prod
    ((tangential z.2).prod 0)
  have cu : Continuous U := by
    apply continuous_clm_apply.mpr
    intro u
    change Continuous (fun z : Domain k => ((0:ℝ),u - inner ℝ z.2.val u • z.2.val,(0 : N k)))
    fun_prop
  let D (z) := (J z).comp ((fderiv ℝ f (p z)).comp (U z))
  have deriv (z) (u : N k) : fderiv ℝ f (p z) (0,u,0) =
      derivative P.M P.b.emb (atCore (P := P) F z.1 (i,z.2))
        (mfderiv 𝓘(ℝ,ℝ × T k) P.M.model (F i) (p z) (0,u,0)) := by
    have e := mfderiv_comp (p z) (P.b.regular.1.mdifferentiable (by simp) _)
      ((hi.1 i z.1 z.2).1.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at e
    exact DFunLike.congr_fun e _
  have act (z : Domain k) (u : N k) : inner ℝ z.2.val (D z u).1 = 0 ∧
      W i z (D z u) = fderiv ℝ f (p z) (0,slice z.2 u,0) := by
    apply right
    change fderiv ℝ f (p z) (0,slice z.2 u,0) ∈ LinearMap.range (W i z).toLinearMap
    rw [(hw.1 i z.1 z.2).2.2,deriv]
    exact ⟨_,rfl⟩
  have exactD (z : Domain k) (u : N k) (hu : inner ℝ z.2.val u = 0) :
      W i z (D z u) = fderiv ℝ f (p z) (0,u,0) := by
    simpa only [slice,hu,zero_smul,sub_zero] using (act z u).2
  refine ⟨⟨D,J.continuous.clm_comp (cd.clm_comp cu)⟩,fun z u => (act z u).1,
    ?_,exactD,?_⟩
  · intro z u hu he
    change D z u = 0 at he
    have e := exactD z u hu
    rw [he,map_zero,deriv] at e
    exact (hi.1 i z.1 z.2).2.2 u hu
      (P.b.regular.2.2 _ (e.symm.trans (map_zero _).symm))
  intro z hz u
  suffices ∀ C : ListData P x d m,
      (∀ y, atCore (P := P) F z.1 (i,y) = foot C i y) → agrees C W z.1 →
      D z u = (slice z.2 u,0) by
    rcases hz with h|h
    · exact this A (a₀ _ (le_min_iff.mp h).1 i) (b₀ _ (le_min_iff.mp h).2)
    · exact this B (a₁ _ ((sub_le_sub_left (min_le_left α β) 1).trans h) i)
        (b₁ _ ((sub_le_sub_left (min_le_right α β) 1).trans h))
  intro C hc hW
  have dr : ContMDiffAt 𝓘(ℝ,T k) P.M.model ∞ (C.t i).ext (pt z.2) :=
    (C.t i).regular (z.2,center _)
  have eq := sphereDerivative f (P.b.emb ∘ (C.t i).ext) z.1.val z.2
    ((df z).differentiableAt (by simp))
    (((P.b.regular.1 _).comp _ dr).contDiffAt.differentiableAt (by simp))
    (fun y => congrArg P.b.emb (hc y)) _ (slice_orth z.2 u)
  have ec := mfderiv_comp (pt z.2) (P.b.regular.1.mdifferentiable (by simp) _)
    (dr.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at ec
  change J z (fderiv ℝ f (z.1.val,pt z.2) (0,slice z.2 u,0)) = _
  rw [eq]
  refine (congrArg (J z) (DFunLike.congr_fun ec (slice z.2 u,0))).trans ?_
  exact (congrArg (J z) (hW i z.2 _ 0 (slice_orth z.2 u)).symm).trans
    (left z _ _ (slice_orth z.2 u))
end Differential

/-- A path of operators valid over one point can be cut off uniformly for
every movie time. The endpoints of the cutoff have open collars. -/
lemma cutoff {Y : Type} [MetricSpace Y] [CompactSpace Y] (p : Y)
    {G : Type} [TopologicalSpace G] (U : Set G) (ho : IsOpen U)
    (K : C(Y × Time × Time,G)) (hp : ∀ t s, K (p,t,s) ∈ U)
    (start : ∀ y s, K (y,0,s) ∈ U) :
    ∃ r : C(Y,Time), (∀ᶠ y in 𝓝 p, r y = 1) ∧
      ∀ y t s, K (y,t * r y,s) ∈ U := by
  let bad := Prod.fst '' (K ⁻¹' Uᶜ)
  have hc : IsClosed bad := isClosedMap_fst_of_compactSpace _
    (ho.isClosed_compl.preimage K.continuous)
  have hn : p ∈ badᶜ := by
    rintro ⟨⟨y,t,s⟩,h,e⟩
    change y = p at e
    subst y
    exact h (hp t s)
  obtain ⟨ε,he,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hc.isOpen_compl.mem_nhds hn)
  obtain ⟨f,hf,hg,hb⟩ := exists_continuous_zero_one_of_isCompact'
    (isCompact_closedBall p ε) hc (Set.disjoint_left.mpr fun _ h => hsub h)
  let r : C(Y,Time) := ⟨fun y => ⟨f y,hb y⟩,f.continuous.subtype_mk _⟩
  refine ⟨r,?_,?_⟩
  · filter_upwards [Metric.closedBall_mem_nhds p he] with y hy
    exact Subtype.ext (hg hy)
  intro y t s
  by_cases h : y ∈ bad
  · rw [show r y = 0 from Subtype.ext (hf h),mul_zero]
    exact start y s
  exact Classical.byContradiction fun hh => h ⟨(y,t * r y,s),hh,rfl⟩


section Localization
set_option synthInstance.maxHeartbeats 150000
abbrev Op (k : ℕ) := N k →L[ℝ] T k
def standard (y : S k) : Op k := (tangential y).prod 0

def Good (y : S k) (D : Op k) : Prop :=
  (∀ u, inner ℝ y.val (D u).1 = 0) ∧
  ∀ u, inner ℝ y.val u = 0 → D u = 0 → u = 0

def projectAt (y : S k) : T k →L[ℝ] T k :=
  (tangential y).prodMap (ContinuousLinearMap.id ℝ _)

lemma projCont : Continuous (projectAt (k := k)) := by
  apply continuous_clm_apply.mpr
  intro u
  change Continuous (fun y : S k => (u.1 - inner ℝ y.val u.1 • y.val,u.2))
  fun_prop

lemma stdCont : Continuous (standard (k := k)) := by
  apply continuous_clm_apply.mpr
  intro u
  change Continuous (fun y : S k => (u - inner ℝ y.val u • y.val,(0 : N k)))
  fun_prop

lemma proj_fix {y : S k} {D : Op k} (h : Good y D) : (projectAt y).comp D = D := by
  apply ContinuousLinearMap.ext
  intro u
  exact Prod.ext (tangential_fix (h.1 u)) rfl

lemma stdGood (y : S k) : Good y (standard y) := by
  refine ⟨RelativeCore.slice_orth y,?_⟩
  intro u hu he
  exact (tangential_fix hu).symm.trans (congrArg Prod.fst he)

/-- A contraction of the evaluated loop, fixed on both time collars, removes
a whole neighborhood of the evaluation point from the support. -/
lemma localize (D : C(Domain k,Op k)) (p : S k) (A : Set Time)
    (hd : ∀ z, Good z.2 (D z)) (da : ∀ s ∈ A, ∀ y, D (s,y) = standard y)
    (G : C(Time × Time,Op k)) (hg : ∀ z, Good p (G z))
    (g₀ : ∀ s, G (0,s) = D (s,p)) (g₁ : ∀ s, G (1,s) = standard p)
    (ga : ∀ t s, s ∈ A → G (t,s) = standard p) :
    ∃ K : C(Time × Domain k,Op k), (∀ z, Good z.2.2 (K z)) ∧
      (∀ z, K (0,z) = D z) ∧ (∀ t s, s ∈ A → ∀ y, K (t,s,y) = standard y) ∧
      ∀ᶠ y in 𝓝 p, ∀ s, K (1,s,y) = standard y := by
  let L (q : S k × Time × Time) :=
    (projectAt q.1).comp (standard q.1 + (G q.2 - standard p) +
      (1-q.2.1.val) • ((D (q.2.2,q.1)-standard q.1) - (D (q.2.2,p)-standard p)))
  have cl : Continuous L := by
    have c := stdCont (k := k)
    exact (projCont.comp continuous_fst).clm_comp (((c.comp continuous_fst).add
      ((G.continuous.comp continuous_snd).sub continuous_const)).add
      ((continuous_const.sub continuous_snd.fst.subtype_val).smul
        (((D.continuous.comp (continuous_snd.snd.prodMk continuous_fst)).sub
          (c.comp continuous_fst)).sub
          ((D.continuous.comp (continuous_snd.snd.prodMk continuous_const)).sub continuous_const))))
  have l0 (y s) : L (y,0,s) = D (s,y) := by
    simp only [L,g₀,show (0 : Time).val = 0 from rfl,sub_zero,one_smul]
    refine Eq.trans (congrArg (projectAt y).comp ?_) (proj_fix (hd (s,y)))
    abel
  have lp (t s) : L (p,t,s) = G (t,s) := by
    simp only [L,sub_self,smul_zero,add_zero]
    refine Eq.trans (congrArg (projectAt p).comp ?_) (proj_fix (hg (t,s)))
    abel
  let B (q : S k × Time × Time) := (L q).prod (innerSL ℝ q.1.val)
  have cb : Continuous B := continuous_clm_apply.mpr fun u =>
    (cl.clm_apply continuous_const).prodMk (continuous_fst.subtype_val.inner continuous_const)
  have inj (q : S k × Time × Time) (h : Good q.1 (L q)) : Function.Injective (B q) :=
    (injective_iff_map_eq_zero _).mpr fun u e => h.2 u (congrArg Prod.snd e) (congrArg Prod.fst e)
  obtain ⟨r,hr,valid⟩ := cutoff p _ ContinuousLinearMap.isOpen_injective ⟨B,cb⟩
    (fun t s => inj (p,t,s) (by rw [lp]; exact hg _))
    (fun y s => inj (y,0,s) (by rw [l0]; exact hd _))
  let K (z : Time × Domain k) := L (z.2.2,z.1 * r z.2.2,z.2.1)
  have ck : Continuous K := cl.comp (continuous_snd.snd.prodMk
    ((continuous_fst.mul (r.continuous.comp continuous_snd.snd)).prodMk continuous_snd.fst))
  refine ⟨⟨K,ck⟩,?_,?_,?_,?_⟩
  · rintro ⟨t,s,y⟩
    refine ⟨fun u => RelativeCore.slice_orth y _,fun u hu he => ?_⟩
    have i : Function.Injective (B (y,t*r y,s)) := valid y t s
    exact i ((show B (y,t*r y,s) u = 0 from Prod.ext he hu).trans (map_zero _).symm)
  · rintro ⟨s,y⟩
    change L (y,0 * r y,s) = _
    rw [zero_mul,l0]
  · intro t s hs y
    change L (y,t * r y,s) = _
    simp only [L,ga _ _ hs,da _ hs,sub_self,smul_zero,add_zero]
    exact proj_fix (stdGood y)
  filter_upwards [hr] with y hy
  intro s
  change L (y,1 * r y,s) = _
  rw [hy,one_mul]
  simp only [L,g₁,show (1 : Time).val = 1 from rfl,sub_self,add_zero]
  refine Eq.trans (congrArg (projectAt y).comp ?_) (proj_fix (stdGood y))
  apply ContinuousLinearMap.ext
  intro u
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,zero_smul,add_zero]

end Localization

section Evaluation
open MonoSpec (Injections Operators)
open JointTopology.Bundles.Stages.FirstGroup
open private colEquiv from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.MonomorphismObstruction

lemma framesSimply {N j : ℕ} (hd : j+3 ≤ N) : SimplyConnectedSpace (Frames N j) := by
  have h := Columns.prove_stiefel N (j+1) (by omega)
  refine simply_connected_iff_loops_nullhomotopic.mpr ⟨h.2.1 (by omega),?_⟩
  intro x γ
  let a : CubeMap 1 x := ⟨⟨fun t => γ (t 0),γ.continuous.comp (continuous_apply 0)⟩,by
    rintro t ⟨i,he⟩
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    change γ (t 0) = x
    rcases he with e|e
    · rw [e,γ.source]
    · rw [e,γ.target]⟩
  have eq : cubeClass a = cubeClass (GenLoop.const : CubeMap 1 x) :=
    (h.2.2 0 (by omega) x).elim _ _
  obtain ⟨H⟩ := (C1_1.representatives.2 _ _ _ _ _).mp eq
  refine ⟨⟨⟨⟨fun z => H (z.1,fun _ => z.2), H.continuous.comp
    (continuous_fst.prodMk (continuous_pi fun _ => continuous_snd))⟩,
    fun s => H.apply_zero (fun _ => s),fun s => H.apply_one (fun _ => s)⟩,?_⟩⟩
  intro t s hs
  exact H.eq_fst t (x := fun _ => s) ⟨0,hs⟩

lemma injectionsSimply {N j : ℕ} (hd : j+3 ≤ N) : SimplyConnectedSpace (Injections N j) := by
  obtain ⟨R,_⟩ := Mono.gram N j
  let e : ContinuousMap.HomotopyEquiv (Injections N j) (Frames N j) :=
    ⟨R.read,R.includeFrame,⟨R.deform.symm⟩,by
      rw [show R.read.comp R.includeFrame = ContinuousMap.id _ from
        ContinuousMap.ext R.retract]⟩
  exact e.simplyConnectedSpace_iff.mpr (framesSimply hd)

abbrev MonoOp (N j : ℕ) := {u : Operators N j // Function.Injective u}

def asColumns (N j : ℕ) : MonoOp N j ≃ₜ Injections N j :=
  (colEquiv N j).toContinuousLinearEquiv.toHomeomorph.subtype fun u => by
    change Function.Injective u ↔ Function.Injective ((colEquiv N j).symm (colEquiv N j u))
    rw [LinearEquiv.symm_apply_apply]

lemma operatorsSimply {N j : ℕ} (hd : j+3 ≤ N) : SimplyConnectedSpace (MonoOp N j) :=
  (asColumns N j).toHomotopyEquiv.simplyConnectedSpace_iff.mpr (injectionsSimply hd)

end Evaluation

section Contract
variable {U G : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

lemma monomorphismsSimply (pos : 0 < Module.finrank ℝ U)
    (gap : Module.finrank ℝ U + 2 ≤ Module.finrank ℝ G) :
    SimplyConnectedSpace {f : U →L[ℝ] G // Function.Injective f} := by
  let j := Module.finrank ℝ U - 1
  let N := Module.finrank ℝ G
  let e : U ≃L[ℝ] MonoSpec.Source j :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [MonoSpec.Source,j,Nat.sub_add_cancel pos])
  let f : G ≃L[ℝ] Columns.E N := ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
  let T : {g : U →L[ℝ] G // Function.Injective g} ≃ₜ MonoOp N j :=
    (e.arrowCongr f).toHomeomorph.subtype fun g => by
      change Function.Injective g ↔ Function.Injective (fun x => f (g (e.symm x)))
      exact ⟨fun h => f.injective.comp (h.comp e.symm.injective),fun h =>
        (Function.Injective.of_comp (f := f) (g := g ∘ e.symm) h).of_comp_right e.symm.surjective⟩
  exact T.toHomotopyEquiv.simplyConnectedSpace_iff.mpr (operatorsSimply (by unfold j N; omega))

lemma contractLoop (pos : 0 < Module.finrank ℝ U)
    (gap : Module.finrank ℝ U + 2 ≤ Module.finrank ℝ G)
    (f : C(Time,U →L[ℝ] G)) (hi : ∀ s, Function.Injective (f s))
    (v : U →L[ℝ] G) {δ : ℝ} (hδ : 0 < δ) (edge : ∀ s ∈ EndZone δ, f s = v) :
    ∃ (a : ℝ) (H : C(Time × Time,U →L[ℝ] G)), 0 < a ∧ a ≤ δ ∧
      (∀ z, Function.Injective (H z)) ∧
      (∀ s, H (0,s) = f s) ∧ (∀ s, H (1,s) = v) ∧
      ∀ t s, s ∈ EndZone a → H (t,s) = v := by
  let Y := {g : U →L[ℝ] G // Function.Injective g}
  letI : SimplyConnectedSpace Y := monomorphismsSimply pos gap
  have f0 := edge 0 (Or.inl hδ.le)
  have f1 := edge 1 (Or.inr (sub_le_self 1 hδ.le))
  let b : Y := ⟨v,f0 ▸ hi 0⟩
  let γ : Path b b := ⟨⟨fun s => ⟨f s,hi s⟩,f.continuous.subtype_mk _⟩,
    Subtype.ext f0,Subtype.ext f1⟩
  obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic γ (Path.refl b)
  obtain ⟨a,r,ha,h0,h1,hr⟩ := MovieFormal.retime hδ
  refine ⟨min a δ,⟨fun z => (H (z.1,r z.2)).val,
    (H.continuous.comp (continuous_fst.prodMk (r.continuous.comp continuous_snd))).subtype_val⟩,
    lt_min ha hδ,min_le_right _ _,fun _ => (H _).property,?_,?_,?_⟩
  · intro s
    refine (congrArg Subtype.val (H.apply_zero (r s))).trans ?_
    change f (r s) = f s
    rcases hr s with h|⟨h,j⟩|⟨h,j⟩
    · rw [h]
    · exact (edge _ (Or.inl j)).trans (edge _ (Or.inl h)).symm
    · exact (edge _ (Or.inr j)).trans (edge _ (Or.inr h)).symm
  · intro s
    exact congrArg (fun y : Y => y.val) (H.apply_one (r s))
  intro t s hs
  change (H (t,r s)).val = v
  rcases hs with h|h
  · rw [h0 _ (le_min_iff.mp h).1,H.source]
  · rw [h1 _ ((sub_le_sub_left (min_le_left a δ) 1).trans h),H.target]
end Contract

section Pole
open Submodule
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 2000000

lemma pointContraction (hk : 2 ≤ k) (p : S k) (D : C(Time,Op k))
    (hd : ∀ s, Good p (D s)) {δ : ℝ} (hδ : 0 < δ)
    (edge : ∀ s ∈ EndZone δ, D s = standard p) :
    ∃ (a : ℝ) (K : C(Time × Time,Op k)), 0 < a ∧ a ≤ δ ∧
      (∀ z, Good p (K z)) ∧
      (∀ s, K (0,s) = (D s).comp (tangential p)) ∧
      (∀ s, K (1,s) = standard p) ∧
      ∀ t s, s ∈ EndZone a → K (t,s) = standard p := by
  let P := (ℝ ∙ p.val)ᗮ
  letI : Fact (Module.finrank ℝ (N k) = k+1) := ⟨finrank_euclideanSpace_fin⟩
  have dim : Module.finrank ℝ P = k :=
    finrank_orthogonal_span_singleton (MovieImmersion.radial_ne p)
  have orth (v : P) : inner ℝ p.val v.val = 0 :=
    mem_orthogonal_singleton_iff_inner_right.mp v.property
  let π := (tangential p).codRestrict P (fun u =>
    mem_orthogonal_singleton_iff_inner_right.mpr (RelativeCore.slice_orth p u))
  let E := P.subtypeL.prodMap (ContinuousLinearMap.id ℝ (N k))
  have ei : Function.Injective E := by
    intro x y h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (congrArg (fun z : T k => z.2) h)
  let L (s : Time) := (D s).comp P.subtypeL
  let f (s : Time) : P →L[ℝ] P × N k :=
    (((ContinuousLinearMap.fst ℝ (N k) (N k)).comp (L s)).codRestrict P
      (fun u => mem_orthogonal_singleton_iff_inner_right.mpr ((hd s).1 u.val))).prod
      ((ContinuousLinearMap.snd ℝ (N k) (N k)).comp (L s))
  have cf : Continuous f := by
    apply continuous_clm_apply.mpr
    intro u
    have c := D.continuous.clm_apply (continuous_const (y := u.val))
    exact (c.fst.subtype_mk _).prodMk c.snd
  have inj (s) : Function.Injective (f s) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro u h
    exact Subtype.ext ((hd s).2 u.val (orth u) ((congrArg E h).trans (map_zero _)))
  let v := ContinuousLinearMap.inl ℝ P (N k)
  have endf (s) (hs : s ∈ EndZone δ) : f s = v := by
    apply ContinuousLinearMap.ext
    intro u
    apply ei
    change D s u.val = (u.val,0)
    rw [edge s hs]
    exact Prod.ext (tangential_fix (orth u)) rfl
  have gap : Module.finrank ℝ P + 2 ≤ Module.finrank ℝ (P × N k) := by
    rw [Module.finrank_prod,dim,finrank_euclideanSpace_fin]
    omega
  obtain ⟨a,H,ha,le,mono,h0,h1,he⟩ :=
    contractLoop (by rw [dim]; omega) gap ⟨f,cf⟩ inj v hδ endf
  let K z := E.comp ((H z).comp π)
  have ck : Continuous K := continuous_const.clm_comp (H.continuous.clm_comp continuous_const)
  refine ⟨a,⟨K,ck⟩,ha,le,?_,?_,?_,?_⟩
  · intro z
    refine ⟨fun u => orth (H z (π u)).1,?_⟩
    intro u hu eq
    have h : π u = 0 := mono z ((ei (eq.trans (map_zero E).symm)).trans (map_zero _).symm)
    exact (tangential_fix hu).symm.trans (congrArg (fun v : P => v.val) h)
  · intro s
    change E.comp ((H (0,s)).comp π) = _
    rw [h0] <;> rfl
  · intro s
    change E.comp ((H (1,s)).comp π) = _
    rw [h1] <;> rfl
  · intro t s hs
    change E.comp ((H (t,s)).comp π) = _
    rw [he _ _ hs] <;> rfl

end Pole

/-- Each comparison can be made standard off a compact subset of the
punctured sphere times the open interval. The initial section here is the
actual differential expressed in the formal frame. -/
theorem compactComparison (hk : 2 ≤ k) {A B : ListData P x d m} {F : Family P.M k m}
    {W : FramesOver P m} (hi : Immersed A B F) (hw : Formal A B F W)
    (i : Fin m) (p : S k) :
    ∃ (δ : ℝ) (K : C(Time × Domain k,Op k)), 0 < δ ∧
      (∀ z, Good z.2.2 (K z)) ∧
      (∀ z u, inner ℝ z.2.val u = 0 → W i z (K (0,z) u) =
        fderiv ℝ (P.b.emb ∘ F i) (z.1.val,pt z.2) (0,u,0)) ∧
      (∀ t s, s ∈ EndZone δ → ∀ y, K (t,s,y) = standard y) ∧
      ∀ᶠ y in 𝓝 p, ∀ s, K (1,s,y) = standard y := by
  obtain ⟨δ,hδ,coord⟩ := differentialCoordinates hi hw
  obtain ⟨D,tan,inj,act,ed⟩ := coord i
  have good (z : Domain k) : Good z.2 (D z) := ⟨tan z,inj z⟩
  have endD (s) (hs : s ∈ EndZone δ) (y) : D (s,y) = standard y :=
    ContinuousLinearMap.ext (ed (s,y) hs)
  obtain ⟨a,G,ha,le,hg,g₀,g₁,ga⟩ := pointContraction hk p
    ⟨fun s => D (s,p),D.continuous.comp (continuous_id.prodMk continuous_const)⟩
    (fun s => good (s,p)) hδ (fun s h => endD s h p)
  have ct : Continuous (tangential (k := k)) := by
    apply continuous_clm_apply.mpr
    intro u
    change Continuous (fun y : S k => u - inner ℝ y.val u • y.val)
    fun_prop
  let D' : C(Domain k,Op k) := ⟨fun z => (D z).comp (tangential z.2),
    D.continuous.clm_comp (ct.comp continuous_snd)⟩
  have hd' (z : Domain k) : Good z.2 (D' z) := by
    refine ⟨fun u => tan z _,fun u hu he => inj z u hu ?_⟩
    change D z (tangential z.2 u) = 0 at he
    rwa [tangential_fix hu] at he
  have edge (s) (hs : s ∈ EndZone a) (y) : D' (s,y) = standard y := by
    have h : s ∈ EndZone δ :=
      Or.imp (fun h => le_trans h le) (fun h => (sub_le_sub_left le 1).trans h) hs
    change (D (s,y)).comp (tangential y) = _
    rw [endD s h]
    apply ContinuousLinearMap.ext
    intro u
    exact Prod.ext (tangential_fix (y := y) (u := tangential y u)
      (RelativeCore.slice_orth y u)) rfl
  obtain ⟨K,hK,h0,he,hp⟩ := localize D' p (EndZone a) hd' edge G hg g₀ g₁ ga
  refine ⟨a,K,ha,hK,?_,he,hp⟩
  intro z u hu
  rw [h0]
  change W i z (D z (tangential z.2 u)) = _
  rw [tangential_fix hu]
  exact act z u hu

section TimeBox
open private joinCube joined from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HMarkedDisk

structure BallParam (n : ℕ) (G : Type) [NormedAddCommGroup G] where
  f : C(UnitCube n,G)
  inj : Function.Injective f
  bound : ∀ t, ‖f t‖ ≤ 1
  edge : ∀ t, ‖f t‖ = 1 ↔ t ∈ CubeBoundary n
  onto : ∀ z, ‖z‖ ≤ 1 → ∃ t, f t = z

variable {G : Type} [NormedAddCommGroup G]

def affineTime (s : Time) : ℝ := 2*s.val-1

lemma affine_bound (s : Time) : ‖affineTime s‖ ≤ 1 := by
  rw [Real.norm_eq_abs,abs_le]
  unfold affineTime
  constructor <;> linarith [s.property.1,s.property.2]

lemma affine_edge (s : Time) : ‖affineTime s‖ = 1 ↔ s = 0 ∨ s = 1 := by
  rw [Real.norm_eq_abs,abs_eq (by norm_num : (0:ℝ) ≤ 1)]
  unfold affineTime
  constructor
  · rintro (h|h)
    · right; apply Subtype.ext; change s.val = 1; linarith
    · left; apply Subtype.ext; change s.val = 0; linarith
  · rintro (rfl|rfl) <;> norm_num

def BallParam.extend (B : BallParam n G) : BallParam (n+1) (G × ℝ) where
  f := ⟨fun t => (B.f ((joinCube n).symm t).1,affineTime ((joinCube n).symm t).2),
    (B.f.continuous.comp (joinCube n).symm.continuous.fst).prodMk
      ((show Continuous affineTime by unfold affineTime; fun_prop).comp
        (joinCube n).symm.continuous.snd)⟩
  inj := by
    intro t u eq
    apply (joinCube n).symm.injective
    refine Prod.ext (B.inj (congrArg Prod.fst eq)) (Subtype.ext ?_)
    have h : affineTime ((joinCube n).symm t).2 = affineTime ((joinCube n).symm u).2 :=
      congrArg Prod.snd eq
    unfold affineTime at h
    linarith
  bound := fun t => max_le (B.bound _) (affine_bound _)
  edge := by
    intro t
    obtain ⟨⟨x,s⟩,rfl⟩ := (joinCube n).surjective t
    simp only [ContinuousMap.coe_mk,Homeomorph.symm_apply_apply,Prod.norm_def,joined,
      HRel.Spec.J,HRel.Spec.T,Set.mem_setOf_eq]
    rw [← B.edge,or_assoc,← affine_edge]
    have h := B.bound x
    have j := affine_bound s
    rcases le_total ‖B.f x‖ ‖affineTime s‖ with l|l
    · rw [max_eq_right l]; grind
    · rw [max_eq_left l]; grind
  onto := by
    rintro ⟨x,t⟩ ht
    rw [Prod.norm_def,max_le_iff,Real.norm_eq_abs,abs_le] at ht
    obtain ⟨z,hz⟩ := B.onto x ht.1
    let s : Time := ⟨(t+1)/2,by constructor <;> linarith [ht.2.1,ht.2.2]⟩
    refine ⟨joinCube n (z,s),?_⟩
    simp only [ContinuousMap.coe_mk,Homeomorph.symm_apply_apply,hz]
    exact Prod.ext rfl (by change 2*((t+1)/2)-1 = t; ring)

lemma spatialBox (n : ℕ) : Nonempty (BallParam (n+1) (Spatial (n+1))) := by
  obtain ⟨e,he⟩ := HCubeSphere.disk n
  let B : BallParam n (CoreSpec.E n) :=
    ⟨⟨fun t => (e t).val,e.continuous.subtype_val⟩,
      Subtype.val_injective.comp e.injective,
      fun t => mem_closedBall_zero_iff.mp (e t).property,
      fun t => mem_sphere_zero_iff_norm.symm.trans (he t),
      fun z hz => ⟨e.symm ⟨z,mem_closedBall_zero_iff.mpr hz⟩,
        congrArg Subtype.val (e.apply_symm_apply _)⟩⟩
  exact ⟨B.extend⟩

def toJoint (z : Spatial k × ℝ) : Joint k := ((z.1.1,z.2),z.1.2)

lemma toJoint_norm (z : Spatial k × ℝ) : ‖toJoint z‖ = ‖z‖ := by
  simp only [toJoint,Prod.norm_def]
  exact max_right_comm _ _ _

def timeBox (B : BallParam (n+1) (Spatial k)) : Box k n where
  f := ⟨toJoint ∘ B.extend.f,
    (show Continuous (toJoint (k := k)) by unfold toJoint; fun_prop).comp B.extend.f.continuous⟩
  inj := by
    intro s t h
    exact B.extend.inj (congrArg (fun z : Joint k => ((z.1.1,z.2),z.1.2)) h)
  bound := fun t => (toJoint_norm _).le.trans (B.extend.bound t)
  edge := fun t => by
    change ‖toJoint (B.extend.f t)‖ = 1 ↔ _
    rw [toJoint_norm,B.extend.edge]
  onto := by
    intro z hz
    let w := ((z.1.1,z.2),z.1.2)
    obtain ⟨t,ht⟩ := B.extend.onto w ((toJoint_norm (k := k) w).symm.le.trans hz)
    exact ⟨t,congrArg toJoint ht⟩

lemma timeBox_apply (B : BallParam (n+1) (Spatial k)) (x : UnitCube (n+1)) (s : Time) :
    (timeBox B).f (C1_2.Spec.snoc (x,s)) = (( (B.f x).1, affineTime s),(B.f x).2) := by
  change toJoint (B.extend.f (joinCube _ (x,s))) = _
  simp [BallParam.extend,toJoint]

end TimeBox

section Lift
open JointTopology.Bundles.Stages.FirstGroup

/-- The same finite cancellation works in the unnormalized injection space.
Only the inserted generator and the common boundary frame need be orthonormal. -/
lemma cancel_operators {N j : ℕ} (dim : N = j + (n+3)) (x : Frames N j)
    (q : CubeMap (n+2) x) (gen : Generator (n+1) x (cubeClass q))
    (v : MonoOp N j) (hv : (asColumns N j v).val = x.val)
    (u b : CubeMap (n+2) v) (hu : ∀ t, (asColumns N j (u.val t)).val = (q.val t).val)
    (i : Fin (n+2)) :
    ∃ (l : ℕ) (w : CubeMap (n+2) v), (w = u ∨ w = GenLoop.symmAt i u) ∧
      Nonempty (CubeHomotopy (prepend i w b l) GenLoop.const) := by
  obtain ⟨R,_,inc,fix,_⟩ := Mono.gram N j
  let E := asColumns N j
  have ev : E v = R.includeFrame x := Subtype.ext (hv.trans (inc x).symm)
  let f : PointedMap _ _ v x :=
    ⟨R.read.comp ⟨E,E.continuous⟩,(congrArg R.read ev).trans (R.retract _)⟩
  let g : PointedMap _ _ x v :=
    ⟨(⟨E.symm,E.symm.continuous⟩ : C(_, _)).comp R.includeFrame,
      E.symm_apply_eq.mpr ev.symm⟩
  have qu : cubeMap f u = q := by
    refine Subtype.ext (ContinuousMap.ext fun t => ?_)
    have e : E (u.val t) = R.includeFrame (q.val t) :=
      Subtype.ext ((hu t).trans (inc _).symm)
    exact (congrArg R.read e).trans (R.retract _)
  have lift (a : CubeMap (n+2) v) :
      Nonempty (CubeHomotopy a (cubeMap g (cubeMap f a))) := by
    let K (z : Time × UnitCube (n+2)) := E.symm (R.deform (z.1,E (a.val z.2)))
    have ck : Continuous K := E.symm.continuous.comp (R.deform.continuous.comp
      (continuous_fst.prodMk (E.continuous.comp (a.val.continuous.comp continuous_snd))))
    refine ⟨⟨⟨⟨K,ck⟩,?_,?_⟩,?_⟩⟩
    · intro t
      exact (congrArg E.symm (R.deform.apply_zero (E (a.val t)))).trans (E.symm_apply_apply _)
    · intro t
      exact congrArg E.symm (R.deform.apply_one _)
    · intro s t ht
      change E.symm (R.deform (s,E (a.val t))) = a.val t
      rw [a.property t ht,ev,fix,E.symm_apply_eq]
      exact ev.symm
  obtain ⟨l,w,how,h⟩ := cancel_cube dim i q (cubeMap f b) gen
  obtain ⟨u',choice,eq⟩ : ∃ u' : CubeMap (n+2) v,
      (u' = u ∨ u' = GenLoop.symmAt i u) ∧ cubeMap f u' = w := by
    rcases how with rfl|rfl
    · exact ⟨u,Or.inl rfl,qu⟩
    · exact ⟨_,Or.inr rfl,congrArg (GenLoop.symmAt i) qu⟩
  have map (m : ℕ) : cubeMap f (prepend i u' b m) = prepend i w (cubeMap f b) m := by
    induction m with
    | zero => rfl
    | succ m ih => rw [prepend,prepend,cubeMap_transAt,eq,ih]
  refine ⟨l,u',choice,?_⟩
  obtain ⟨h₁⟩ := lift (prepend i u' b l)
  rw [map] at h₁
  obtain ⟨h₂⟩ := h
  have eg : g.map.comp (ContinuousMap.const _ x : C(UnitCube (n+2),_)) =
      ContinuousMap.const _ v := ContinuousMap.ext fun _ => g.point
  exact ⟨h₁.trans ((h₂.compContinuousMap g.map).cast rfl eg)⟩

end Lift

set_option synthInstance.maxHeartbeats 150000
lemma unit_chart (hk : k = n+1) : ∃ J : Chart k n, ‖J (axis k)‖ = 1 := by
  let J : Chart k n := ContinuousLinearEquiv.ofFinrankEq (by
    simp [Col,Joint,Base,CoreSpec.E,Module.finrank_prod,hk]
    <;> omega)
  have hn := norm_ne_zero_iff.mpr ((map_ne_zero_iff _ J.injective).mpr (axis_ne k))
  let L := (LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin (n+2+1))) _ (inv_ne_zero hn)).toContinuousLinearEquiv
  refine ⟨J.trans L,?_⟩
  change ‖normalize (J (axis k))‖ = 1
  exact norm_normalize (norm_ne_zero_iff.mp hn)

lemma normalizeSheet (J : Chart k n) (hJ : ‖J (axis k)‖ = 1)
    (v : Joint k → Col k) (cv : Continuous v)
    (H : C(Time × Joint k,Spatial k →L[ℝ] Sheet k))
    (inj : ∀ p, Function.Injective (H p)) (h₀ : ∀ z, H (0,z) = flat (v z)) :
    ∃ K : C(Time × Joint k,Spatial k →L[ℝ] Sheet k),
      (∀ p, Function.Injective (K p)) ∧
      (∀ z, K (0,z) = flat (J.symm (normalize (J (v z))))) ∧
      (∀ z, K (1,z) = H (1,z)) ∧
      ∀ z, (∀ t, H (t,z) = flat (axis k)) → ∀ t, K (t,z) = flat (axis k) := by
  have nz (z) : J (v z) ≠ 0 := by
    apply (map_ne_zero_iff _ J.injective).mpr
    intro e
    have h := inj (0,z)
    rw [h₀,e] at h
    have eq : flat (0 : Col k) (0,1) = 0 := Prod.ext rfl (one_smul ℝ _)
    exact one_ne_zero (α := ℝ) (congrArg Prod.snd (h (eq.trans (map_zero _).symm)))
  let r (p : Time × Joint k) := (1-p.1.val)*‖J (v p.2)‖⁻¹ + p.1.val
  have cr : Continuous r := ((continuous_const.sub continuous_fst.subtype_val).mul
    ((J.continuous.comp (cv.comp continuous_snd)).norm.inv₀
      (fun p => norm_ne_zero_iff.mpr (nz p.2)))).add continuous_fst.subtype_val
  have pos (p : Time × Joint k) : 0 < r p := by
    unfold r
    rcases p.1.property.2.eq_or_lt with e|e
    · rw [e]; simp
    exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr e)
      (inv_pos.mpr (norm_pos_iff.mpr (nz _)))) p.1.property.1
  let L (p : Time × Joint k) : Spatial k →L[ℝ] Spatial k :=
    (ContinuousLinearMap.fst ℝ _ _).prod (r p • ContinuousLinearMap.snd ℝ _ _)
  have cl : Continuous L := continuous_clm_apply.mpr fun u =>
    continuous_const.prodMk (cr.smul (continuous_const (y := u.2)))
  have id (p) (e : r p = 1) (u : Spatial k) : L p u = u :=
    Prod.ext rfl (show r p • u.2 = u.2 by rw [e,one_smul])
  refine ⟨⟨fun p => (H p).comp (L p),H.continuous.clm_comp cl⟩,?_,?_,?_,?_⟩
  · intro p
    refine (inj p).comp (show Function.Injective (L p) from ?_)
    intro u w e
    have ex := congrArg (fun u : Spatial k => u.1) e
    exact Prod.ext ex (smul_right_injective ℝ (pos p).ne'
      (show r p • u.2 = r p • w.2 from congrArg Prod.snd e))
  · intro z
    change (H (0,z)).comp (L (0,z)) = _
    rw [h₀]
    apply ContinuousLinearMap.ext
    intro u
    refine Prod.ext rfl ?_
    change (r (0,z)*u.2) • v z = u.2 • J.symm (normalize (J (v z)))
    rw [show r (0,z) = ‖J (v z)‖⁻¹ by simp [r],mul_comm,mul_smul,
      NormedSpace.normalize,map_smul,J.symm_apply_apply]
  · intro z
    exact ContinuousLinearMap.ext fun u => congrArg (H (1,z)) (id (1,z) (by simp [r]) u)
  · intro z h t
    have e : v z = axis k := by
      have he := congrArg (fun f : Spatial k →L[ℝ] Sheet k => (f (0,1)).2)
        ((h₀ z).symm.trans (h 0))
      change (1:ℝ) • v z = (1:ℝ) • axis k at he
      simpa using he
    change (H (t,z)).comp (L (t,z)) = _
    refine Eq.trans ?_ (h t)
    exact ContinuousLinearMap.ext fun u => congrArg (H (t,z))
      (id (t,z) (by simp [r,e,hJ]) u)
section LocalCancellation
open JointTopology.Bundles.Stages FirstGroup

/-- The small smooth sheet realizes a generator on a product of the spatial
box and time. In these coordinates cancellation uses the last (time) factor. -/
theorem localCancellation (loops : CoreMovieSpec.loop) (hk' : 2 ≤ k)
    {N : ℕ} (dim : N = n + (n+3)) (a : JointTopology.Bundles.Stages.V ℝ N n)
    (J : Chart k n) (hJ : ‖J (axis k)‖ = 1) (B : BallParam (n+1) (Spatial k)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (v h : Joint k → Col k) (H : C(Time × Joint k,Spatial k →L[ℝ] Sheet k))
      (Y : Ambient ℝ (n+3) →ₗᵢ[ℝ] Ambient ℝ N) (x : Frames N n) (q : CubeMap (n+2) x),
      Continuous v ∧ ContDiff ℝ ∞ h ∧ (∀ z, ‖h z - z.2 • axis k‖ < ε) ∧
      (∀ p, Function.Injective (H p)) ∧ (∀ z, H (0,z) = flat (J.symm (normalize (J (v z))))) ∧
      (∀ z, H (1,z) = (fderiv ℝ (sheet h) z).comp (inSpace k)) ∧
      (∀ z, 3*ε/4 < ‖z‖ → h z = z.2 • axis k ∧ ∀ t, H (t,z) = flat (axis k)) ∧
      Set.range Y = Columns.perp a ∧ drop x = a ∧ last x = Y (normalize (J (axis k))) ∧
      Generator (n+1) x (cubeClass q) ∧
      (∀ (w : UnitCube (n+1)) (s : Time), let t := C1_2.Spec.snoc (w,s);
              drop (q.val t) = a ∧ last (q.val t) =
                Y (normalize (J (v (ε • toJoint (B.f w,affineTime s)))))) ∧
      ∀ b : CubeMap (n+2) x, ∃ (l : ℕ) (u : CubeMap (n+2) x),
        (u = q ∨ u = GenLoop.symmAt (Fin.last (n+1)) q) ∧
        Nonempty (CubeHomotopy (prepend (Fin.last (n+1)) u b l) GenLoop.const) := by
  obtain ⟨ρ,v,h,H,hρ,small,bub,ch,est,inj,h0,h1,out⟩ :=
    loop_sheet loops hk' hε (Or.inl rfl)
  obtain ⟨Y,x,q,perp,dx,lx,gen,eq⟩ :=
    linearGenerator dim a J (timeBox B) bub hρ (show ρ ≤ ε by linarith)
  obtain ⟨K,ki,k0,k1,ko⟩ := normalizeSheet J hJ v bub.1.continuous H inj h0
  refine ⟨v,h,K,Y,x,q,bub.1.continuous,ch,est,ki,k0,
    fun z => (k1 z).trans (h1 z),fun z hz => ⟨(out z hz).1,ko z (out z hz).2⟩,perp,dx,lx,gen,?_,
    fun b => cancel_cube dim _ q b gen⟩
  intro w s
  have he := eq (C1_2.Spec.snoc (w,s))
  rw [timeBox_apply] at he
  exact he
end LocalCancellation

section Bridge
open JointTopology.Bundles.Stages FirstGroup
open private splitColumns from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.MonomorphismObstruction
variable {N : ℕ}

def changeSheet (e : MonoSpec.Source n ≃L[ℝ] Spatial k)
    (f : Sheet k ≃L[ℝ] Ambient ℝ N) : SheetOp k ≃ₜ MonoOp N n :=
  (e.symm.arrowCongr f).toHomeomorph.subtype fun g => by
    change Function.Injective g ↔ Function.Injective (fun x => f (g (e x)))
    exact ⟨fun h => f.injective.comp (h.comp e.injective),fun h =>
      (Function.Injective.of_comp (f := f) (g := g ∘ e) h).of_comp_right e.surjective⟩

def horizontal (n : ℕ) : MonoSpec.Source n ≃L[ℝ] ((Fin n → ℝ) × ℝ) :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun z => (fun i => z i.castSucc,z (Fin.last n))
    invFun := fun z => Fin.snoc z.1 z.2
    left_inv := by intro z; funext i; cases i using Fin.lastCases <;> simp
    right_inv := by intro z; ext <;> simp
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }

lemma horizontal_cast (i : Fin n) :
    horizontal n (Pi.single i.castSucc 1) = (Pi.single i 1,0) := by
  change ((fun j : Fin n => (Pi.single i.castSucc 1 : MonoSpec.Source n) j.castSucc),
    (Pi.single i.castSucc 1 : MonoSpec.Source n) (Fin.last n)) = _
  ext <;> simp [Pi.single_apply,Ne.symm (Fin.castSucc_ne_last i)]

lemma horizontal_last (n : ℕ) :
    horizontal n (Pi.single (Fin.last n) 1) = (0,1) := by
  change ((fun j : Fin n => (Pi.single (Fin.last n) 1 : MonoSpec.Source n) j.castSucc),
    (Pi.single (Fin.last n) 1 : MonoSpec.Source n) (Fin.last n)) = _
  ext <;> simp

lemma sheetCoordinates (hk : k = n+1) (dim : N = n+(n+3))
    (a : JointTopology.Bundles.Stages.V ℝ N n)
    (Y : Ambient ℝ (n+3) →ₗᵢ[ℝ] Ambient ℝ N) (perp : Set.range Y = Columns.perp a)
    (J : Chart k n) :
    ∃ E : SheetOp k ≃ₜ MonoOp N n, ∀ (D : SheetOp k) (v : Col k) (x : Frames N n),
      D.val = flat v → drop x = a → last x = Y (J v) →
      (asColumns N n (E D)).val = x.val := by
  have tr (z) (hz : Y z ∈ Submodule.span ℝ (Set.range a.val)) : z = 0 := by
    have hy : Y z ∈ Columns.perp a := perp ▸ (show Y z ∈ Set.range Y from ⟨z,rfl⟩)
    have ort : ∀ y ∈ Submodule.span ℝ (Set.range a.val), inner ℝ y (Y z) = 0 := by
      intro y h
      induction h using Submodule.span_induction with
      | mem y h => obtain ⟨i,rfl⟩ := h; exact hy i
      | zero => simp
      | add _ _ _ _ hx hw => simp [inner_add_left,hx,hw]
      | smul _ _ _ hx => simp [inner_smul_left,hx]
    exact Y.injective ((inner_self_eq_zero.mp (ort _ hz)).trans (map_zero Y).symm)
  obtain ⟨A,ha,qa⟩ := splitColumns dim a.val Y.toLinearMap a.property.linearIndependent tr
  let R : (Fin n → ℝ) ≃L[ℝ] CoreSpec.E (k-1) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [CoreSpec.E,hk])
  let e := (horizontal n).trans (R.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ))
  let f := (R.symm.prodCongr J).trans A.toContinuousLinearEquiv
  refine ⟨changeSheet e f,?_⟩
  intro D v x hd dx lx
  funext i
  change f (D.val (e (Pi.single i 1))) = x.val i
  rw [hd]
  cases i using Fin.lastCases with
  | last =>
    change f (flat v ((R.prodCongr _) (horizontal n _))) = last x
    rw [horizontal_last,lx]
    change A (R.symm (R 0),J ((1:ℝ) • v)) = _
    rw [R.symm_apply_apply,one_smul,qa]; rfl
  | cast i =>
    change f (flat v ((R.prodCongr _) (horizontal n _))) = (drop x).val i
    rw [horizontal_cast,dx]
    change A (R.symm (R (Pi.single i 1)),J ((0:ℝ) • v)) = _
    rw [R.symm_apply_apply,zero_smul,map_zero,ha]

lemma cancel_sheet (dim : N = n+(n+3)) (x : Frames N n)
    (q : CubeMap (n+2) x) (gen : Generator (n+1) x (cubeClass q))
    (E : SheetOp k ≃ₜ MonoOp N n)
    (hv : (asColumns N n (E (sheetBase k))).val = x.val)
    (u b : CubeMap (n+2) (sheetBase k))
    (hu : ∀ t, (asColumns N n (E (u.val t))).val = (q.val t).val)
    (i : Fin (n+2)) :
    ∃ (l : ℕ) (w : CubeMap (n+2) (sheetBase k)), (w = u ∨ w = GenLoop.symmAt i u) ∧
      Nonempty (CubeHomotopy (prepend i w b l) GenLoop.const) := by
  let f : PointedMap _ _ (sheetBase k) (E (sheetBase k)) := ⟨⟨E,E.continuous⟩,rfl⟩
  obtain ⟨l,w,hw,hh⟩ := cancel_operators dim x q gen _ hv (cubeMap f u) (cubeMap f b) hu i
  obtain ⟨w',hw',he⟩ : ∃ w' : CubeMap (n+2) (sheetBase k),
      (w' = u ∨ w' = GenLoop.symmAt i u) ∧ cubeMap f w' = w := by
    rcases hw with rfl|rfl
    · exact ⟨u,Or.inl rfl,rfl⟩
    · exact ⟨_,Or.inr rfl,rfl⟩
  have map (m : ℕ) : cubeMap f (prepend i w' b m) = prepend i w (cubeMap f b) m := by
    induction m with
    | zero => rfl
    | succ m ih => rw [prepend,prepend,cubeMap_transAt,he,ih]
  rw [← map] at hh
  obtain ⟨H⟩ := hh
  let g : C(MonoOp N n,SheetOp k) := ⟨E.symm,E.symm.continuous⟩
  exact ⟨l,w',hw',⟨(H.compContinuousMap g).cast
    (ContinuousMap.ext fun t => E.symm_apply_apply _) (ContinuousMap.ext fun t =>
      E.symm_apply_apply _)⟩⟩

open private joinCube from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HMarkedDisk

/-- Cancellation in sheet coordinates using the actual spatial derivative.
The same smooth height works for all comparison cubes. -/
theorem derivativeCancellation (loops : CoreMovieSpec.loop) (hk : k = n+1) (hk' : 2 ≤ k)
    (B : BallParam (n+1) (Spatial k)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (h : Joint k → Col k) (u : CubeMap (n+2) (sheetBase k)),
      ContDiff ℝ ∞ h ∧ (∀ z, ‖h z - z.2 • axis k‖ < ε) ∧
      (∀ z, 3*ε/4 < ‖z‖ → h z = z.2 • axis k) ∧
      (∀ z, Function.Injective ((fderiv ℝ (sheet h) z).comp (inSpace k))) ∧
      (∀ t, (u.val t).val =
        (fderiv ℝ (sheet h) (ε • (timeBox B).f t)).comp (inSpace k)) ∧
      ∀ b : CubeMap (n+2) (sheetBase k), ∃ (l : ℕ) (w : CubeMap (n+2) (sheetBase k)),
        (w = u ∨ w = GenLoop.symmAt (Fin.last (n+1)) u) ∧
        Nonempty (CubeHomotopy (prepend (Fin.last (n+1)) w b l) GenLoop.const) := by
  let a : JointTopology.Bundles.Stages.V ℝ (n+(n+3)) n :=
    ⟨_,(EuclideanSpace.basisFun (Fin (n+(n+3))) ℝ).orthonormal.comp
      (Fin.castAdd (n+3)) (Fin.castAdd_injective _ _)⟩
  obtain ⟨J,hJ⟩ := unit_chart hk
  obtain ⟨v,h,H,Y,x,q,_,ch,est,inj,h0,h1,out,perp,dx,lx,gen,eq,_⟩ :=
    localCancellation loops hk' rfl a J hJ B hε
  obtain ⟨E,he⟩ := sheetCoordinates hk rfl a Y perp J
  let z (t) := ε • (timeBox B).f t
  have cz : Continuous z := (continuous_const (y := ε)).smul (timeBox B).f.continuous
  let K (p : Time × UnitCube (n+2)) : SheetOp k := ⟨H (p.1,z p.2),inj _⟩
  have ck : Continuous K := (H.continuous.comp
    (continuous_fst.prodMk (cz.comp continuous_snd))).subtype_mk _
  have edge (s : Time) (t) (ht : t ∈ CubeBoundary (n+2)) : K (s,t) = sheetBase k := by
    apply Subtype.ext
    apply (out (z t) _).2 s
    rw [show z t = ε • (timeBox B).f t from rfl, norm_smul,
      Real.norm_of_nonneg hε.le,((timeBox B).edge t).mpr ht]
    linarith
  let U (s : Time) : CubeMap (n+2) (sheetBase k) :=
    ⟨⟨fun t => K (s,t),ck.comp (continuous_const.prodMk continuous_id)⟩,edge s⟩
  have hom : cubeClass (U 0) = cubeClass (U 1) := by
    apply congrArg MulOpposite.op
    apply Quotient.sound
    exact ⟨⟨⟨⟨K,ck⟩,fun _ => rfl,fun _ => rfl⟩,fun s t ht =>
      (edge s t ht).trans (edge 0 t ht).symm⟩⟩
  have base := he (sheetBase k) (axis k) x rfl dx (by
    rw [lx,NormedSpace.normalize,hJ,inv_one,one_smul])
  have cols (t) : (asColumns _ _ (E ((U 0).val t))).val = (q.val t).val := by
    apply he _ _ _ (h0 (z t))
    · obtain ⟨⟨w,s⟩,rfl⟩ := (joinCube (n+1)).surjective t
      exact (eq w s).1
    · rw [J.apply_symm_apply]
      obtain ⟨⟨w,s⟩,rfl⟩ := (joinCube (n+1)).surjective t
      unfold z
      change last (q.val _) = Y (normalize (J (v (ε • (timeBox B).f (C1_2.Spec.snoc (w,s))))))
      rw [timeBox_apply]
      exact (eq w s).2
  refine ⟨h,U 1,ch,est,fun z hz => (out z hz).1,fun z => h1 z ▸ inj (1,z),
    fun t => h1 (z t),?_⟩
  intro b
  let i := Fin.last (n+1)
  obtain ⟨l,w,hw,hh⟩ := cancel_sheet rfl x q gen E base (U 0) b cols i
  have good := (C1_1.representatives.2 _ _ _ _ _).mpr hh
  rw [prepend_class] at good
  rcases hw with rfl|rfl
  · refine ⟨l,U 1,Or.inl rfl,(C1_1.representatives.2 _ _ _ _ _).mp ?_⟩
    rw [prepend_class,← hom]; exact good
  · refine ⟨l,_,Or.inr rfl,(C1_1.representatives.2 _ _ _ _ _).mp ?_⟩
    rw [reverse_class] at good
    rw [prepend_class,reverse_class,← hom]; exact good
end Bridge

section Realization
structure Realizes (B : BallParam (n+1) (Spatial k)) (ε : ℝ)
    (u : CubeMap (n+2) (sheetBase k)) (p : Patch k) : Prop where
  smooth : ContDiff ℝ ∞ (Function.uncurry p)
  small : ∀ s x, ‖p s x - flat (axis k) x‖ < ε
  outside : ∀ s x, 3*ε/4 < ‖x‖ → p s x = flat (axis k) x
  collar : ∃ δ : ℝ, 0 < δ ∧ ∀ s, s ≤ δ ∨ 1-δ ≤ s → p s = flat (axis k)
  injective : ∀ s x, Function.Injective (fderiv ℝ (p s) x)
  read : ∀ w (s : Time), (u.val (C1_2.Spec.snoc (w,s))).val =
    fderiv ℝ (p s.val) (ε • B.f w)

variable {B : BallParam (n+1) (Spatial k)} {ε : ℝ}
  {u v : CubeMap (n+2) (sheetBase k)} {p r : Patch k}

lemma realizeOne (loops : CoreMovieSpec.loop) (hk : k = n+1) (hk' : 2 ≤ k)
    (B : BallParam (n+1) (Spatial k)) (hε : 0 < ε) :
    ∃ (p : Patch k) (u : CubeMap (n+2) (sheetBase k)), Realizes B ε u p ∧
      ∀ b : CubeMap (n+2) (sheetBase k), ∃ (l : ℕ) (w : CubeMap (n+2) (sheetBase k)),
        (w = u ∨ w = GenLoop.symmAt (Fin.last (n+1)) u) ∧
        Nonempty (CubeHomotopy (prepend (Fin.last (n+1)) w b l) GenLoop.const) := by
  obtain ⟨h,u,ch,est,out,inj,eq,cancel⟩ := derivativeCancellation loops hk hk' B hε
  let z (s : ℝ) (x : Spatial k) : Joint k := ((x.1,ε*(2*s-1)),x.2)
  let p (s : ℝ) := sheet h ∘ z s
  have cs : ContDiff ℝ ∞ (sheet h) := (contDiff_fst.comp contDiff_fst).prodMk ch
  have deriv (s x) : fderiv ℝ (p s) x =
      (fderiv ℝ (sheet h) (z s x)).comp (inSpace k) := by
    have dz : HasFDerivAt (z s) (inSpace k) x :=
      (hasFDerivAt_fst.prodMk (hasFDerivAt_const _ _)).prodMk hasFDerivAt_snd
    exact (((cs.differentiable (by simp) _).hasFDerivAt).comp x dz).fderiv
  have off (s x) (hz : 3*ε/4 < ‖z s x‖) : p s x = flat (axis k) x :=
    Prod.ext rfl (out _ hz)
  refine ⟨p,u,⟨cs.comp (f := fun t : ℝ × Spatial k => z t.1 t.2) ?_,?_,?_,?_,?_,?_⟩,cancel⟩
  · unfold z; fun_prop
  · intro s x
    rw [Prod.norm_def]
    exact max_lt (by change ‖x.1 - x.1‖ < ε; simpa using hε) (est _)
  · intro s x hx
    apply off
    rw [Prod.norm_def] at hx
    rw [Prod.norm_def,Prod.norm_def]
    exact hx.trans_le (max_le_max (le_max_left _ _) le_rfl)
  · refine ⟨1/16,by norm_num,?_⟩
    intro s hs
    funext x
    apply off
    rw [Prod.norm_def,Prod.norm_def]
    apply lt_of_lt_of_le _ (le_trans (le_max_right _ _) (le_max_left _ _))
    change 3*ε/4 < ‖ε*(2*s-1)‖
    rw [Real.norm_eq_abs,lt_abs]
    rcases hs with h|h
    · right; nlinarith
    · left; nlinarith
  · intro s x; rw [deriv]; exact inj _
  · intro w s
    rw [eq,timeBox_apply,deriv]
    rfl

lemma Realizes.reverse (hp : Realizes B ε u p) :
    Realizes B ε (GenLoop.symmAt (Fin.last (n+1)) u) (fun s => p (1-s)) := by
  refine ⟨hp.smooth.comp (f := fun t : ℝ × Spatial k => (1-t.1,t.2)) (by fun_prop),
    fun _ => hp.small _,fun _ => hp.outside _,?_,fun _ => hp.injective _,?_⟩
  · obtain ⟨δ,hδ,h⟩ := hp.collar
    exact ⟨δ,hδ,fun s hs => h _ (by rcases hs with hs|hs; right; linarith; left; linarith)⟩
  intro w s
  let t := C1_2.Spec.snoc (w,s)
  let i := Fin.last (n+1)
  change (u.val (fun j => if j = i then unitInterval.symm (t i) else t j)).val = _
  have e : (fun j => if j = i then unitInterval.symm (t i) else t j) =
      C1_2.Spec.snoc (w,unitInterval.symm s) := by
    funext j
    cases j using Fin.lastCases <;> simp [t,i,C1_2.Spec.snoc]
  rw [e]
  exact hp.read w _

lemma Realizes.concat (hp : Realizes B ε u p) (hr : Realizes B ε v r) :
    ∃ q, Realizes B ε (GenLoop.transAt (Fin.last (n+1)) u v) q := by
  let q : Patch k := fun s x => p (2*s) x + r (2*s-1) x - flat (axis k) x
  obtain ⟨a,ha,pa⟩ := hp.collar
  obtain ⟨b,hb,rb⟩ := hr.collar
  have left (s : ℝ) (hs : s ≤ 1/2) : q s = p (2*s) := by
    funext x
    simp [q,rb (2*s-1) (Or.inl (by linarith))]
  have right (s : ℝ) (hs : 1/2 ≤ s) : q s = r (2*s-1) := by
    funext x
    simp [q,pa (2*s) (Or.inr (by linarith))]
  have alt (s : ℝ) : (∃ t, q s = p t) ∨ (∃ t, q s = r t) :=
    (le_total s (1/2)).imp (fun h => ⟨_,left s h⟩) (fun h => ⟨_,right s h⟩)
  refine ⟨q,⟨?_,?_,?_,?_,?_,?_⟩⟩
  · exact ((hp.smooth.comp (f := fun z : ℝ × Spatial k => (2*z.1,z.2)) (by fun_prop)).add
      (hr.smooth.comp (f := fun z : ℝ × Spatial k => (2*z.1-1,z.2)) (by fun_prop))).sub
      ((flat (axis k)).contDiff.comp contDiff_snd)
  · intro s x
    rcases alt s with ⟨t,h⟩|⟨t,h⟩
    · rw [h]; exact hp.small _ _
    · rw [h]; exact hr.small _ _
  · intro s x hx
    rcases alt s with ⟨t,h⟩|⟨t,h⟩
    · rw [h]; exact hp.outside _ _ hx
    · rw [h]; exact hr.outside _ _ hx
  · refine ⟨min (min a b) 1 / 2,by positivity,?_⟩
    intro s hs
    have m := min_le_left (min a b) (1:ℝ)
    have m' := min_le_right (min a b) (1:ℝ)
    rcases hs with hs|hs
    · exact (left s (by linarith)).trans (pa _ (Or.inl (by linarith [min_le_left a b])))
    · exact (right s (by linarith)).trans (rb _ (Or.inr (by linarith [min_le_right a b])))
  · intro s x
    rcases alt s with ⟨t,h⟩|⟨t,h⟩
    · rw [h]; exact hp.injective _ _
    · rw [h]; exact hr.injective _ _
  intro w s
  let t := C1_2.Spec.snoc (w,s)
  let i := Fin.last (n+1)
  have update (d : Time) : Function.update t i d = C1_2.Spec.snoc (w,d) := by
    funext j
    cases j using Fin.lastCases <;> simp [t,i,C1_2.Spec.snoc]
  have ti : t i = s := by simp [t,i,C1_2.Spec.snoc]
  change (if (t i).val ≤ 1/2 then
      u.val (Function.update t i (Set.projIcc 0 1 zero_le_one (2*(t i).val))) else
      v.val (Function.update t i (Set.projIcc 0 1 zero_le_one (2*(t i).val-1)))).val = _
  rw [ti]
  split_ifs with e
  · have mem : 2*s.val ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [s.property.1],by linarith⟩
    rw [update,Set.projIcc_of_mem _ mem,hp.read,left _ e]
  · have mem : 2*s.val-1 ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith,by linarith [s.property.2]⟩
    rw [update,Set.projIcc_of_mem _ mem,hr.read,right _ (le_of_not_ge e)]

lemma Realizes.repeatLoop (hp : Realizes B ε u p) (hε : 0 < ε) (l : ℕ) :
    ∃ q, Realizes B ε (prepend (Fin.last (n+1)) u GenLoop.const l) q := by
  induction l with
  | zero =>
    refine ⟨fun _ => flat (axis k),⟨(flat (axis k)).contDiff.comp contDiff_snd,
      fun _ _ => by simpa using hε,fun _ _ _ => rfl,⟨1,one_pos,fun _ _ => rfl⟩,?_,?_⟩⟩
    · intro s x
      rw [(flat (axis k)).hasFDerivAt.fderiv]
      exact (sheetBase k).property
    · intro w s
      rw [(flat (axis k)).hasFDerivAt.fderiv]
      rfl
  | succ l ih =>
    obtain ⟨q,hq⟩ := ih
    exact hp.concat hq

/-- A single smooth patch, constant near both ends, cancels the given
comparison by concatenation along the movie parameter. -/
theorem patchCancellation (loops : CoreMovieSpec.loop) (hk : k = n+1) (hk' : 2 ≤ k)
    (B : BallParam (n+1) (Spatial k)) (hε : 0 < ε) (b : CubeMap (n+2) (sheetBase k)) :
    ∃ (p : Patch k) (u : CubeMap (n+2) (sheetBase k)), Realizes B ε u p ∧
      Nonempty (CubeHomotopy (GenLoop.transAt (Fin.last (n+1)) u b) GenLoop.const) := by
  obtain ⟨p,u,hp,can⟩ := realizeOne loops hk hk' B hε
  obtain ⟨l,w,choice,hh⟩ := can b
  obtain ⟨r,hr⟩ : ∃ r, Realizes B ε w r := by
    rcases choice with rfl|rfl
    · exact ⟨_,hp⟩
    · exact ⟨_,hp.reverse⟩
  obtain ⟨q,hq⟩ := hr.repeatLoop hε l
  refine ⟨q,_,hq, (C1_1.representatives.2 _ _ _ _ _).mp ?_⟩
  have good := (C1_1.representatives.2 _ _ _ _ _).mpr hh
  rw [prepend_class] at good
  have mul (a : CubeMap (n+2) (sheetBase k)) :
      cubeClass (GenLoop.transAt (Fin.last (n+1)) a b) = cubeClass a * cubeClass b := by
    apply MulOpposite.unop_injective
    exact (HomotopyGroup.mul_spec (i := Fin.last (n+1))).symm
  rw [mul,prepend_class,show cubeClass (GenLoop.const : CubeMap (n+2) (sheetBase k)) = 1 from rfl,
    mul_one]
  exact good
end Realization
section Extension
open private joinCube joined from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HMarkedDisk
open Metric

lemma BallParam.clip {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (B : BallParam n G) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : C(G,UnitCube n), (∀ x, ‖x‖ ≤ ε → ε • B.f (c x) = x) ∧
      ∀ x, ε ≤ ‖x‖ → c x ∈ CubeBoundary n := by
  let F : UnitCube n → closedBall (0 : G) 1 := fun t =>
    ⟨B.f t,mem_closedBall_zero_iff.mpr (B.bound t)⟩
  have bij : Function.Bijective F := by
    refine ⟨fun t w e => B.inj (congrArg Subtype.val e),?_⟩
    intro x
    obtain ⟨t,ht⟩ := B.onto x.val (mem_closedBall_zero_iff.mp x.property)
    exact ⟨t,Subtype.ext ht⟩
  let e := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F bij)
    (B.f.continuous.subtype_mk _)
  let a (x : G) := max ε ‖x‖
  have pos (x) : 0 < a x := lt_of_lt_of_le hε (le_max_left _ _)
  have norm (x) : ‖(a x)⁻¹ • x‖ = (a x)⁻¹ * ‖x‖ := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (pos x).le)]
  let r (x : G) : closedBall (0 : G) 1 := ⟨(a x)⁻¹ • x,mem_closedBall_zero_iff.mpr (by
    rw [norm,inv_mul_le_iff₀ (pos x),mul_one]; exact le_max_right _ _)⟩
  have cr : Continuous r := (((continuous_const.max continuous_norm).inv₀
    (fun x => (pos x).ne')).smul continuous_id).subtype_mk _
  have eq (x) : B.f (e.symm (r x)) = (a x)⁻¹ • x :=
    congrArg Subtype.val (e.apply_symm_apply (r x))
  refine ⟨⟨_,e.symm.continuous.comp cr⟩,?_,?_⟩
  · intro x hx
    exact (congrArg (ε • ·) (eq x)).trans (by
      rw [show a x = ε from max_eq_left hx,smul_inv_smul₀ hε.ne'])
  · intro x hx
    apply (B.edge _).mp
    change ‖B.f (e.symm (r x))‖ = 1
    rw [eq,norm,show a x = ‖x‖ from max_eq_right hx,inv_mul_cancel₀ (hε.trans_le hx).ne']

lemma Realizes.exterior {B : BallParam (n+1) (Spatial k)} {ε : ℝ}
    {u : CubeMap (n+2) (sheetBase k)} {p : Patch k}
    (hp : Realizes B ε u p) (hε : 0 < ε) (s : ℝ) (x : Spatial k) (hx : ε ≤ ‖x‖) :
    fderiv ℝ (p s) x = (sheetBase k).val := by
  have e : p s =ᶠ[𝓝 x] flat (axis k) :=
    (continuous_norm.continuousAt.eventually
      (Ioi_mem_nhds (show 3*ε/4 < ‖x‖ by linarith))).mono (hp.outside s)
  exact e.fderiv_eq.trans (flat (axis k)).hasFDerivAt.fderiv

/-- Extend cancellation across the exterior of the spatial box. -/
theorem chartCancellation (loops : CoreMovieSpec.loop) (hk : k = n+1) (hk' : 2 ≤ k)
    (B : BallParam (n+1) (Spatial k)) {ε : ℝ} (hε : 0 < ε)
    (D : C(Time × Spatial k,SheetOp k))
    (off : ∀ s x, ε ≤ ‖x‖ → D (s,x) = sheetBase k)
    (ends : ∀ s x, s = 0 ∨ s = 1 → D (s,x) = sheetBase k) :
    ∃ (p : Patch k) (u : CubeMap (n+2) (sheetBase k))
      (H : C(Time × Time × Spatial k,SheetOp k)), Realizes B ε u p ∧
      (∀ s x, H (1,s,x) = sheetBase k) ∧
      (∀ t s x, ε ≤ ‖x‖ ∨ s = 0 ∨ s = 1 → H (t,s,x) = sheetBase k) ∧
      (∀ (s : Time) x, s.val ≤ 1/2 → (H (0,s,x)).val = fderiv ℝ (p (2*s.val)) x) ∧
      ∀ (s : Time) x, 1/2 < s.val →
        H (0,s,x) = D (Set.projIcc 0 1 zero_le_one (2*s.val-1),x) := by
  let j := joinCube (n+1)
  let b₀ (z : UnitCube (n+2)) := D ((j.symm z).2,ε • B.f (j.symm z).1)
  have cb : Continuous b₀ := D.continuous.comp (j.symm.continuous.snd.prodMk
    ((continuous_const (y := ε)).smul (B.f.continuous.comp j.symm.continuous.fst)))
  have edge (z) (hz : z ∈ CubeBoundary (n+2)) : b₀ z = sheetBase k := by
    obtain ⟨⟨w,s⟩,rfl⟩ := j.surjective z
    unfold b₀
    rw [j.symm_apply_apply]
    rcases (joined _).mp hz with (h|h)|h
    · apply off
      rw [norm_smul,Real.norm_of_nonneg hε.le,(B.edge w).mpr h,mul_one]
    · exact ends _ _ (Or.inl h)
    · exact ends _ _ (Or.inr h)
  let b : CubeMap (n+2) (sheetBase k) := ⟨⟨b₀,cb⟩,edge⟩
  obtain ⟨p,u,hp,⟨K⟩⟩ := patchCancellation loops hk hk' B hε b
  obtain ⟨c,inside,outside⟩ := B.clip hε
  let H : C(Time × Time × Spatial k,SheetOp k) :=
    ⟨fun z => K (z.1,j (c z.2.2,z.2.1)),K.continuous.comp (continuous_fst.prodMk
      (j.continuous.comp ((c.continuous.comp continuous_snd.snd).prodMk continuous_snd.fst)))⟩
  have ext (t s x) (hx : ε ≤ ‖x‖ ∨ s = 0 ∨ s = 1) : H (t,s,x) = sheetBase k := by
    have h : j (c x,s) ∈ CubeBoundary (n+2) := by
      apply (joined _).mpr
      exact or_assoc.mpr (hx.imp_left (outside x))
    exact K.eq_snd t h
  refine ⟨p,u,H,hp,fun s x => K.apply_one _,ext,?_,?_⟩
  all_goals
    intro s x hs
    rcases le_total ε ‖x‖ with hx|hx
    · rw [ext _ _ _ (Or.inl hx)]
      first | exact (hp.exterior hε _ _ hx).symm | exact (off _ _ hx).symm
    have h0 := K.apply_zero (j (c x,s))
    let i := Fin.last (n+1)
    let z := j (c x,s)
    have zi : z i = s := by change C1_2.Spec.snoc (c x,s) i = s; simp [C1_2.Spec.snoc,i]
    have update (d : Time) : Function.update z i d = j (c x,d) := by
      funext a
      change Function.update (C1_2.Spec.snoc (c x,s)) i d a = C1_2.Spec.snoc (c x,d) a
      cases a using Fin.lastCases <;> simp [i,C1_2.Spec.snoc]
    change H (0,s,x) = if (z i).val ≤ 1/2 then
      u.val (Function.update z i (Set.projIcc 0 1 zero_le_one (2*(z i).val))) else
      b.val (Function.update z i (Set.projIcc 0 1 zero_le_one (2*(z i).val-1))) at h0
    rw [zi,update,update] at h0
  · have mem : 2*s.val ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [s.property.1],by linarith⟩
    rw [ite_eq_left hs,Set.projIcc_of_mem _ mem] at h0
    rw [h0]
    exact (hp.read (c x) _).trans (by rw [inside x hx])
  · rw [ite_eq_right (not_le.mpr hs)] at h0
    rw [h0]
    change b₀ (j (c x,_)) = _
    unfold b₀
    rw [j.symm_apply_apply,inside x hx]

/-- Fit the entire correction into an initial product collar. Beyond the
insertion interval the comparison still uses the original time variable. -/
theorem collarCancellation (loops : CoreMovieSpec.loop) (hk : k = n+1) (hk' : 2 ≤ k)
    (B : BallParam (n+1) (Spatial k)) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (D : C(Time × Spatial k,SheetOp k))
    (off : ∀ s x, ε ≤ ‖x‖ → D (s,x) = sheetBase k)
    (ends : ∀ s x, s ∈ EndZone δ → D (s,x) = sheetBase k) :
    ∃ (a : ℝ) (p : Patch k) (u : CubeMap (n+2) (sheetBase k))
      (H : C(Time × Time × Spatial k,SheetOp k)), 0 < a ∧ a ≤ δ ∧ a ≤ 1/4 ∧
      Realizes B ε u p ∧ (∀ s x, H (1,s,x) = sheetBase k) ∧
      (∀ t s x, ε ≤ ‖x‖ ∨ s ∈ EndZone (a/2) → H (t,s,x) = sheetBase k) ∧
      (∀ (s : Time) x, s.val ≤ a → (H (0,s,x)).val = fderiv ℝ (p (2*s.val/a-1)) x) ∧
      ∀ (s : Time) x, a ≤ s.val → H (0,s,x) = D (s,x) := by
  obtain ⟨p,u,H,hp,h1,ext,left,right⟩ := chartCancellation loops hk hk' B hε D off
    (fun s x hs => ends s x (by
      rcases hs with rfl|rfl
      · exact Or.inl hδ.le
      · exact Or.inr (sub_le_self 1 hδ.le)))
  obtain ⟨b,r,hb,r0,r1,hr⟩ := MovieFormal.retime hδ
  let a := min b (min δ (1/4))
  have ha : 0 < a := lt_min hb (lt_min hδ (by norm_num))
  have ab : a ≤ b := min_le_left _ _
  obtain ⟨ad,aq⟩ := le_min_iff.mp (show a ≤ min δ (1/4) from min_le_right _ _)
  let f (s : Time) := 2*s.val/a-1
  let c (s : Time) := min (max (f s) 0) 1
  have cc : Continuous c := by unfold c f; fun_prop
  have cn (s) : 0 ≤ c s := le_min (le_max_right _ _) zero_le_one
  have co (s) : c s ≤ 1 := min_le_right _ _
  let g (s : Time) : Time := ⟨(c s+(r s).val)/2,by
    constructor <;> linarith [(r s).property.1,(r s).property.2,cn s,co s]⟩
  have cg : Continuous g :=
    ((cc.add r.continuous.subtype_val).div_const _).subtype_mk _
  have early (s : Time) (hs : s.val ≤ a/2) : c s = 0 := by
    have l : f s ≤ 0 := sub_nonpos.mpr ((div_le_iff₀ ha).mpr (by linarith))
    exact (congrArg (min · (1:ℝ)) (max_eq_right l)).trans (min_eq_left zero_le_one)
  have late (s : Time) (hs : a ≤ s.val) : c s = 1 := by
    apply min_eq_right
    exact le_max_of_le_left (by unfold f; rw [le_sub_iff_add_le,le_div_iff₀ ha]; linarith)
  let K : C(Time × Time × Spatial k,SheetOp k) :=
    ⟨fun z => H (z.1,g z.2.1,z.2.2),H.continuous.comp (continuous_fst.prodMk
      ((cg.comp continuous_snd.fst).prodMk continuous_snd.snd))⟩
  refine ⟨a,p,u,K,ha,ad,aq,hp,fun s x => h1 _ _,?_,?_,?_⟩
  · intro t s x hs
    apply ext
    rcases hs with h|h|h
    · exact Or.inl h
    · right; left
      apply Subtype.ext
      change (c s+(r s).val)/2 = 0
      rw [early _ h,r0 _ (by linarith)]
      norm_num
    · right; right
      apply Subtype.ext
      change (c s+(r s).val)/2 = 1
      rw [late _ (by linarith),r1 _ (by linarith)]
      norm_num
  · intro s x hs
    have eq : 2*(g s).val = c s := by
      change 2*((c s+(r s).val)/2) = _
      rw [r0 _ (hs.trans ab)]
      simp; ring
    refine (left (g s) x (by linarith [co s])).trans ?_
    rw [eq]
    change fderiv ℝ (p (c s)) x = fderiv ℝ (p (f s)) x
    rcases le_total s.val (a/2) with l|l
    · obtain ⟨d,hd,h⟩ := hp.collar
      have hf : f s ≤ 0 := sub_nonpos.mpr ((div_le_iff₀ ha).mpr (by linarith))
      rw [early _ l,h 0 (Or.inl hd.le),h _ (Or.inl (hf.trans hd.le))]
    · have lo : 0 ≤ f s := sub_nonneg.mpr ((le_div_iff₀ ha).mpr (by linarith))
      have hi : f s ≤ 1 := by unfold f; rw [sub_le_iff_le_add,div_le_iff₀ ha]; linarith
      rw [show c s = f s by simp [c,max_eq_left lo,min_eq_left hi]]
  intro s x hs
  have eq : 2*(g s).val-1 = (r s).val := by
    change 2*((c s+(r s).val)/2)-1 = _
    rw [late _ hs]; ring
  have same : D (r s,x) = D (s,x) := by
    rcases hr s with h|⟨l,j⟩|⟨l,j⟩
    · rw [h]
    · exact (ends _ _ (Or.inl j)).trans (ends _ _ (Or.inl l)).symm
    · exact (ends _ _ (Or.inr j)).trans (ends _ _ (Or.inr l)).symm
  refine Eq.trans ?_ same
  rcases (r s).property.1.eq_or_lt with hz|hz
  · have g0 : 2*(g s).val = 1 := by linarith
    apply Subtype.ext
    change (H (0,g s,x)).val = _
    rw [left _ _ (by linarith),g0,ends _ _ (Or.inl (by linarith))]
    obtain ⟨d,hd,h⟩ := hp.collar
    rw [h 1 (Or.inr (by linarith)),(flat (axis k)).hasFDerivAt.fderiv]
    rfl
  · refine (right (g s) x (by linarith)).trans ?_
    rw [eq,Set.projIcc_of_mem _ (r s).property]

/-- Compact support of the comparison can be arbitrarily large relative
to the smooth insertion. The spatial rescaling changes during a time
interval on which the comparison is constant. -/
theorem supportedCancellation (loops : CoreMovieSpec.loop) (hk' : 2 ≤ k)
    {ε δ R : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (le : ε ≤ R)
    (D : C(Time × Spatial k,SheetOp k))
    (off : ∀ s x, R ≤ ‖x‖ → D (s,x) = sheetBase k)
    (ends : ∀ s x, s ∈ EndZone δ → D (s,x) = sheetBase k) :
    ∃ (a : ℝ) (p : Patch k) (H : C(Time × Time × Spatial k,SheetOp k)),
      0 < a ∧ a ≤ δ ∧ a ≤ 1/4 ∧
      ContDiff ℝ ∞ (Function.uncurry p) ∧
      (∀ s x, ‖p s x - flat (axis k) x‖ < ε) ∧
      (∀ s x, 3*ε/4 < ‖x‖ → p s x = flat (axis k) x) ∧
      (∃ d : ℝ, 0 < d ∧ ∀ s, s ≤ d ∨ 1-d ≤ s → p s = flat (axis k)) ∧
      (∀ s x, Function.Injective (fderiv ℝ (p s) x)) ∧
      (∀ s x, H (1,s,x) = sheetBase k) ∧
      (∀ t s x, R ≤ ‖x‖ ∨ s ∈ EndZone (a/2) → H (t,s,x) = sheetBase k) ∧
      (∀ (s : Time) x, s.val ≤ a → (H (0,s,x)).val = fderiv ℝ (p (2*s.val/a-1)) x) ∧
      ∀ (s : Time) x, a ≤ s.val → H (0,s,x) = D (s,x) := by
  have pos := hε.trans_le le
  let m := R/ε
  have hm : 1 ≤ m := (one_le_div hε).mpr le
  have mp : 0 < m := zero_lt_one.trans_le hm
  have me : m * ε = R := div_mul_cancel₀ _ hε.ne'
  let E : C(Time × Spatial k,SheetOp k) :=
    ⟨fun z => D (z.1,m • z.2),D.continuous.comp
      (continuous_fst.prodMk ((continuous_const (y := m)).smul continuous_snd))⟩
  have eo (s x) (hx : ε ≤ ‖x‖) : E (s,x) = sheetBase k := by
    apply off
    rw [norm_smul,Real.norm_of_nonneg mp.le,← me]
    exact mul_le_mul_of_nonneg_left hx mp.le
  have ee (s x) (hs : s ∈ EndZone (δ/2)) : E (s,x) = sheetBase k := by
    apply ends
    rcases hs with hs|hs
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  have hk : k = k-1+1 := by omega
  obtain ⟨B⟩ : Nonempty (BallParam (k-1+1) (Spatial k)) := by
    exact (congrArg (fun j => Nonempty (BallParam (k-1+1) (Spatial j))) hk.symm).mp (spatialBox (k-1))
  obtain ⟨a,p,u,K,ha,ad,aq,hp,k1,ko,kl,kr⟩ :=
    collarCancellation loops hk hk' B hε (half_pos hδ) E eo ee
  let f (s : Time) := min 1 (max m⁻¹ (2-2*s.val/δ))
  have cf : Continuous f := by unfold f; fun_prop
  have mi : m⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hm
  have lo (s) : m⁻¹ ≤ f s := le_min mi (le_max_left _ _)
  have early (s : Time) (hs : s.val ≤ a) : f s = 1 := by
    apply min_eq_left
    apply le_max_of_le_right
    rw [le_sub_comm,div_le_iff₀ hδ]; linarith
  have late (s : Time) (hs : δ ≤ s.val) : f s = m⁻¹ := by
    have h : 2-2*s.val/δ ≤ m⁻¹ := by
      rw [sub_le_comm,le_div_iff₀ hδ]
      nlinarith [mul_pos (inv_pos.mpr mp) hδ]
    exact (congrArg (min (1:ℝ)) (max_eq_left h)).trans (min_eq_right mi)
  let H : C(Time × Time × Spatial k,SheetOp k) :=
    ⟨fun z => K (z.1,z.2.1,f z.2.1 • z.2.2),K.continuous.comp (continuous_fst.prodMk
      (continuous_snd.fst.prodMk ((cf.comp continuous_snd.fst).smul continuous_snd.snd)))⟩
  refine ⟨a,p,H,ha,by linarith,aq,hp.smooth,hp.small,hp.outside,hp.collar,hp.injective,
    fun _ _ => k1 _ _,?_,?_,?_⟩
  · intro t s x h
    apply ko
    apply h.imp_left
    intro hx
    rw [norm_smul,Real.norm_of_nonneg ((inv_pos.mpr mp).le.trans (lo s))]
    exact le_trans ((le_inv_mul_iff₀ mp).mpr (me.le.trans hx))
      (mul_le_mul_of_nonneg_right (lo s) (norm_nonneg _))
  · intro s x hs
    change (K (0,s,f s • x)).val = _
    rw [early _ hs,one_smul,kl _ _ hs]
  intro s x hs
  refine (kr s (f s • x) hs).trans ?_
  change D (s,m • f s • x) = D (s,x)
  rcases le_total s.val δ with h|h
  · exact (ends _ _ (Or.inl h)).trans (ends _ _ (Or.inl h)).symm
  · rw [late s h,smul_inv_smul₀ mp.ne']
end Extension

/-- Localize the comparison of each component in its formal frame.
The common part of the three collars is a product region for the
sphere patch and the original tube coordinates. -/
lemma componentPatch (hk : 2 ≤ k) (eu : MovieSpherePatchSpec.Euclidean k)
    {A B : ListData P x d m} {F : Family P.M k m} {W : FramesOver P m}
    (hi : Immersed A B F) (hw : Formal A B F W) (i : Fin m) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ D : C(Domain k,Op k),
      MovieSpherePatchSpec.PatchData k δ D ∧
      (∀ s : Time, s.val ≤ δ → (∀ y, atCore (P := P) F s (i,y) = foot A i y) ∧ agrees A W s) ∧
      ∀ s y u, inner ℝ y.val u = 0 →
        W i (s,y) (D (s,y) u) = fderiv ℝ (P.b.emb ∘ F i) (s.val,pt y) (0,u,0) := by
  obtain ⟨p⟩ : Nonempty (S k) := (NormedSpace.sphere_nonempty.mpr zero_le_one).coe_sort
  obtain ⟨r,K,hr,good,act,edge,pole⟩ := compactComparison hk hi hw i p
  obtain ⟨a,ha,footA,_⟩ := hi.2
  obtain ⟨b,hb,frameA,_⟩ := hw.2
  let δ := min r (min a b)
  have pos : 0 < δ := lt_min hr (lt_min ha hb)
  have le : δ ≤ r := min_le_left _ _
  have sub (s : Time) (hs : s ∈ EndZone δ) : s ∈ EndZone r :=
    Or.imp (fun h => h.trans le) (fun h => (sub_le_sub_left le 1).trans h) hs
  have patch := MovieSpherePatch.spherePatch hk eu pos p K
    (fun t s y => (good (t,s,y)).1) (fun t s y => (good (t,s,y)).2)
    (fun t s hs y u => DFunLike.congr_fun (edge t s (sub s hs) y) u)
    (pole.mono fun y h s u => DFunLike.congr_fun (h s) u)
  refine ⟨δ,pos,_,patch,?_,fun s y => act (s,y)⟩
  intro s hs
  obtain ⟨sa,sb⟩ := le_min_iff.mp (le_min_iff.mp hs).2
  exact ⟨footA s sa i,frameA s sb⟩

/-- Cancel by finite sheet insertions and carry the complementary
columns along the resulting relative comparison of tangent injections. -/
theorem insertion : MovieInsertionSpec.insertion := by
  intro loops _ X ξ k m hk P x d A B F W hi hw
  have eu : MovieSpherePatchSpec.Euclidean k := by
    intro ε δ R hε hδ le D off ends
    exact supportedCancellation loops hk hε hδ le D off ends
  obtain ⟨L,hL,η,hη,cmp⟩ := MovieTubePatch.realize hk A B F W hi hw
    (componentPatch hk eu hi hw)
  exact ⟨L,hL,finish hw hη cmp⟩

end IndexGeometry.TOP08.MovieInsertion
