import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.MiddleImmersion
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.EvenNormalTransition
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

noncomputable section
open scoped Manifold unitInterval
open Set
namespace IndexGeometry.TOP08.EvenNormalTransition
open GEO12 NormalMapSpec TOP05.BordismSpec NormalSpec MiddleSpec
open Columns P202Specs.SpheresDisks
set_option maxHeartbeats 1600000
variable {n : ℕ} {Z : TopCat.{0}} {A : NormalSpec.Oriented Z}
  {R : Representative (2*(n+1)) A} {S : Sphere (n+1)} {c : Core S.P R.M Z R.f}
  {hk : 3 ≤ n+1}

private def coords (z : Cone n) : V (n+2) :=
  Fin.cons (if z.1 then Real.sqrt (1-z.2.1.val^2) else -Real.sqrt (1-z.2.1.val^2))
    (fun i => z.2.1.val * z.2.2.val i)

private lemma coords_cont : Continuous (coords (n := n)) := by
  apply continuous_prod_of_discrete_left.mpr
  intro b
  apply continuous_pi
  intro i
  cases i using Fin.cases with
  | zero => cases b <;> simp [coords] <;> fun_prop
  | succ j => simp [coords]; fun_prop

private lemma coords_unit (z : Cone n) : ∑ i, coords z i * coords z i = 1 := by
  obtain ⟨b,t,x⟩ := z
  have hx := EuclideanSpace.real_norm_sq_eq x.val
  rw [norm_eq_of_mem_sphere x,one_pow] at hx
  have ht : 0 ≤ 1 - t.val^2 := by nlinarith [t.property.1,t.property.2]
  rw [Fin.sum_univ_succ]
  simp only [coords,Fin.cons_succ,Fin.cons_zero,← pow_two,mul_pow,← Finset.mul_sum,← hx]
  cases b <;> simp [Real.sq_sqrt ht]

private lemma coords_fibers (b : Bool) (t : I) (x : sphere n) (d : Bool) (u : I) (y : sphere n) :
    coords (b,t,x) = coords (d,u,y) ↔
      t = u ∧ (t = 0 ∨ x = y) ∧ (t = 1 ∨ b = d) := by
  constructor
  · intro h
    have e : t.val • x.val = u.val • y.val := by
      ext i
      simpa [coords] using congrFun h i.succ
    have eq := congrArg norm e
    simp only [norm_smul,norm_eq_of_mem_sphere,mul_one,Real.norm_eq_abs,
      abs_of_nonneg t.property.1,abs_of_nonneg u.property.1] at eq
    obtain rfl : t = u := Subtype.ext eq
    refine ⟨rfl,or_iff_not_imp_left.mpr fun ht => Subtype.ext
      (smul_right_injective _ (fun he => ht (Subtype.ext he)) e),?_⟩
    by_cases hbd : b = d
    · exact Or.inr hbd
    left
    apply Subtype.ext
    change t.val = 1
    have hh := congrFun h 0
    have hs := Real.sq_sqrt (show 0 ≤ 1-t.val^2 by nlinarith [t.property.1,t.property.2])
    cases b <;> cases d <;> first | exact (hbd rfl).elim | (simp [coords] at hh; nlinarith [t.property.1])
  · rintro ⟨rfl,h,k⟩
    ext i
    cases i using Fin.cases with
    | zero => rcases k with rfl|rfl <;> simp [coords]
    | succ j => rcases h with rfl|rfl <;> simp [coords]

private lemma coords_onto (v : V (n+2)) (hv : ∑ i, v i * v i = 1) :
    ∃ z : Cone n, coords z = v := by
  let w : E (n+1) := WithLp.toLp 2 (fun i => v i.succ)
  have e : v 0 ^ 2 + ‖w‖^2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    rw [Fin.sum_univ_succ] at hv
    simpa only [pow_two,w,WithLp.ofLp_toLp] using hv
  let t : I := ⟨‖w‖,norm_nonneg _,by nlinarith [sq_nonneg (v 0)]⟩
  obtain ⟨x,hx⟩ : ∃ x : sphere n, t.val • x.val = w := by
    by_cases hw : w = 0
    · exact ⟨⟨EuclideanSpace.single 0 1,by simp⟩,by simp [t,hw]⟩
    exact ⟨⟨‖w‖⁻¹ • w,by simp [norm_smul,hw]⟩,smul_inv_smul₀ (norm_ne_zero_iff.mpr hw) w⟩
  refine ⟨(decide (0 ≤ v 0),t,x),?_⟩
  ext i
  cases i using Fin.cases with
  | zero =>
    have eq : 1-t.val^2 = v 0 ^ 2 := by change 1-‖w‖^2 = _; linarith
    simp only [coords,Fin.cons_zero,eq,Real.sqrt_sq_eq_abs,decide_eq_true_eq]
    split
    · exact abs_of_nonneg ‹_›
    · rw [abs_of_neg (lt_of_not_ge ‹_›),neg_neg]
  | succ j => simpa [coords,w] using congrArg (fun y : E (n+1) => y j) hx

theorem chartsExist (S : Sphere (n+1)) : Nonempty (Charts S) := by
  have h (z : Cone n) : coords z ∈ range S.e := by
    rw [S.image]
    exact coords_unit z
  choose p hp using h
  have cp : Continuous p := S.smooth.2.1.continuous_iff.mpr
    (coords_cont.congr fun z => (hp z).symm)
  refine ⟨⟨⟨p,cp⟩,fun b t x => hp (b,t,x),?_,?_⟩⟩
  · intro x
    have hx := mem_range_self (f := S.e) x
    rw [S.image] at hx
    obtain ⟨z,hz⟩ := coords_onto _ hx
    exact ⟨z,S.smooth.2.1.injective ((hp z).trans hz)⟩
  · intro b t x d u y
    change p _ = p _ ↔ _
    rw [← S.smooth.2.1.injective.eq_iff,hp,hp,coords_fibers]

private def twist (P : Presentation R S c hk)
    (H : P.a.Homotopy (ContinuousMap.const _ (identity n))) :
    C(Cone n,GroupSpace (n+1) true) :=
  ⟨fun z => if z.1 then H (σ z.2.1,z.2.2) else identity n, by
    apply continuous_prod_of_discrete_left.mpr
    intro b
    cases b
    · exact continuous_const
    · exact H.continuous.comp (by fun_prop : Continuous fun z : I × sphere n => (σ z.1,z.2))⟩

private theorem globalNormal (P : Presentation R S c hk)
    (H : P.a.Homotopy (ContinuousMap.const _ (identity n))) :
    ∃ N : S.P → Frame (n+1) R.b.ambient,
      Continuous (fun p : S.P × E (n+1) => N p.1 p.2) ∧
      ∀ x, range (fun w => (N x w).ofLp) = normalSpace R S c x := by
  let g := twist P H
  let D (z : Cone n) := (P.N z).comp (iso (g z).val).toLinearIsometry
  have cg : Continuous (fun z => op (g z).val) :=
    (continuous_induced_rng (f := op) (g := fun z => (g z).val)).mp
      (continuous_subtype_val.comp g.continuous)
  have pole (b : Bool) (x : sphere n) : D (b,0,x) = P.N (b,0,x) := by
    cases b
    · rfl
    · have he : g (true,0,x) = identity n := by
        change H (σ 0,x) = _
        rw [unitInterval.symm_zero]
        exact H.map_one_left x
      unfold D
      rw [he]
      rfl
  have eq (b : Bool) (x : sphere n) : D (b,1,x) = P.N (false,1,x) := by
    cases b
    · rfl
    · have he : g (true,1,x) = P.a x := by
        change H (σ 1,x) = _
        rw [unitInterval.symm_one]
        exact H.map_zero_left x
      unfold D
      rw [he]
      exact LinearIsometry.ext (P.change x)
  have compat : Function.FactorsThrough D P.charts.point := by
    rintro ⟨b,t,x⟩ ⟨d,u,y⟩ h
    obtain ⟨rfl,hx,hb⟩ := (P.charts.fibers _ _ _ _ _ _).mp h
    rcases hx with rfl|rfl
    · obtain rfl := hb.resolve_left zero_ne_one
      rw [pole,pole,P.pole b x y]
    · rcases hb with rfl|rfl
      · rw [eq,eq]
      · rfl
  choose s hs using P.charts.onto
  let N (x : S.P) := D (s x)
  have fac (z) : N (P.charts.point z) = D z := compat (hs _)
  refine ⟨N,?_,fun x => ?_⟩
  · let : CompactSpace (sphere n) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
    have q : Topology.IsQuotientMap P.charts.point :=
      .of_surjective_continuous P.charts.onto P.charts.point.continuous
    have h : Continuous (fun x => (N x).toContinuousLinearMap) := by
      apply continuous_clm_apply.mpr
      intro w
      apply q.continuous_iff.mpr
      exact (P.cont.comp (continuous_id.prodMk (cg.clm_apply (continuous_const (y := w))))).congr
        fun z => congrArg (fun f : Frame (n+1) R.b.ambient => f w) (fac z).symm
    exact (h.comp continuous_fst).clm_apply continuous_snd
  · have hh := P.image (s x)
    rw [hs] at hh
    rw [← hh]
    exact (iso (g (s x)).val).surjective.range_comp (fun w => (P.N (s x) w).ofLp)

private def flat (m : ℕ) : E m ≃L[ℝ] V m :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m => ℝ)

private def normalMap {k m : ℕ} (N : Frame k m) : E k →ₗ[ℝ] V m :=
  (flat m).toLinearMap.comp N.toLinearMap

private theorem separated (hi : Immersion S.P R.M c.u) (x : S.P)
    (N : Frame (n+1) R.b.ambient)
    (hn : range (fun w => (N w).ofLp) = normalSpace R S c x)
    (v : Tangent S.P x) (w : E (n+1))
    (h : differential R S c x v + normalMap N w = 0) : v = 0 ∧ w = 0 := by
  have mem : normalMap N w ∈ normalSpace R S c x := hn ▸ mem_range_self
    (f := fun a => (N a).ofLp) w
  have h0 := mem.2 v
  rw [eq_neg_of_add_eq_zero_left h] at h0
  simp only [Pi.neg_apply,mul_neg,Finset.sum_neg_distrib,neg_eq_zero] at h0
  have hw : w = 0 := by
    have hsq : ‖N w‖^2 = 0 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp only [pow_two]
      exact h0
    rw [N.norm_map] at hsq
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  subst w
  rw [map_zero,add_zero] at h
  have inj : Function.Injective (differential R S c x) :=
    (R.b.regular.2.2 (c.u x)).comp (hi.2 x)
  exact ⟨inj (h.trans (map_zero _).symm),rfl⟩

private theorem sumRange (hi : Immersion S.P R.M c.u) (x : S.P)
    (N : Frame (n+1) R.b.ambient)
    (hn : range (fun w => (N w).ofLp) = normalSpace R S c x)
    : let J := (differential R S c x).coprod (normalMap N)
      Module.finrank ℝ (LinearMap.range J) = 2*(n+1) ∧
      LinearMap.range J = LinearMap.range (derivative R.M R.b.emb (c.u x)) := by
  let J := (differential R S c x).coprod (normalMap N)
  let L := derivative R.M R.b.emb (c.u x)
  have inj : Function.Injective J := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨v,w⟩ h
    exact Prod.ext (separated hi x N hn v w h).1 (separated hi x N hn v w h).2
  have hj : Module.finrank ℝ (LinearMap.range J) = 2*(n+1) := by
    rw [LinearMap.finrank_range_of_inj inj]
    change Module.finrank ℝ (V S.P.dim × EuclideanSpace ℝ (Fin (n+1))) = _
    simp [Module.finrank_prod,V,S.dim,two_mul]
  have hL : LinearMap.range J ≤ LinearMap.range L := by
    rintro _ ⟨⟨v,w⟩,rfl⟩
    have mem : normalMap N w ∈ normalSpace R S c x := by
      rw [← hn]
      exact ⟨w,rfl⟩
    exact (LinearMap.range L).add_mem ⟨mfderiv S.P.model R.M.model c.u x v,rfl⟩ mem.1
  have eqL := Submodule.eq_of_le_of_finrank_le hL (by
    rw [hj]
    apply (LinearMap.finrank_range_le L).trans
    change Module.finrank ℝ (V R.M.dim) ≤ _
    simp [V,R.dim])
  exact ⟨hj,eqL⟩

private theorem assemble (hi : Immersion S.P R.M c.u) (x : S.P)
    (N : Frame (n+1) R.b.ambient)
    (hn : range (fun w => (N w).ofLp) = normalSpace R S c x)
    (M : MiddleSpec.Columns R)
    (hm : ∀ v w, M (radial S hk x v w) =
      differential R S c x v + normalMap N (WithLp.toLp 2 w)) :
    Function.Injective M ∧ range M = range (derivative R.M R.b.emb (c.u x)) := by
  let J := (differential R S c x).coprod (normalMap N)
  obtain ⟨hj,eqL⟩ := sumRange hi x N hn
  have hM : LinearMap.range J ≤ LinearMap.range M := by
    rintro _ ⟨⟨v,w⟩,rfl⟩
    exact ⟨_,hm v w.ofLp⟩
  have eqM := Submodule.eq_of_le_of_finrank_le hM (by
    rw [hj]
    exact (LinearMap.finrank_range_le M).trans (by simp [V]))
  refine ⟨?_,congrArg SetLike.coe (eqM.symm.trans eqL)⟩
  have h := M.finrank_range_add_finrank_ker
  rw [← eqM,hj,show Module.finrank ℝ (V (2*(n+1))) = 2*(n+1) by simp [V]] at h
  exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))

theorem glue : Spec.glue := by
  intro n h _ Z A R S c hi _ P hP
  obtain ⟨H⟩ := hP
  obtain ⟨N,cn,hn⟩ := globalNormal P H
  let M (x : S.P) := P.split.T x + (normalMap (N x)).comp (P.split.B x)
  have hm (x v w) : M x (radial S (by omega) x v w) =
      differential R S c x v + normalMap (N x) (WithLp.toLp 2 w) := by
    simp only [M,LinearMap.add_apply,LinearMap.comp_apply,P.split.tangent,P.split.normal]
  refine ⟨M,⟨?_,fun x => assemble hi x _ (hn x) _ (hm x)⟩,?_⟩
  · exact P.split.contT.add ((flat _).continuous.comp
      (cn.comp (continuous_fst.prodMk P.split.contB)))
  · intro x v
    rw [hm]
    change _ + normalMap (N x) 0 = _
    rw [map_zero,add_zero]

open Submodule
open scoped InnerProductSpace
private lemma connectedSphere (hn : 0 < n) : PathConnectedSpace (sphere n) :=
  isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_sphere
    (Module.lt_rank_of_lt_finrank (by simp [E,hn] : 1 < Module.finrank ℝ (E (n+1)))) 0 zero_le_one)

private lemma positiveAlong {k : ℕ} (g : I → Orth k) (h : Continuous g)
    (hz : 0 < (op (g 0)).det) (t : I) : 0 < (op (g t)).det := by
  have c : Continuous (fun t => (op (g t)).det) :=
    ContinuousLinearMap.continuous_det.comp (show Continuous (op ∘ g) from continuous_induced_rng.mp h)
  by_contra! hn
  obtain ⟨s,_,hs⟩ := intermediate_value_Icc' (show (0 : I) ≤ t from bot_le)
    c.continuousOn ⟨hn,hz.le⟩
  exact (iso (g s)).toLinearEquiv.isUnit_det'.ne_zero hs

section Paths
private abbrev O (k : ℕ) := E k ≃ₗᵢ[ℝ] E k
variable {k : ℕ}
private def Moving (f : I → O k) := Continuous fun q : I × E k => f q.1 q.2
private lemma Moving.mul {f g : I → O k} (hf : Moving f) (hg : Moving g) :
    Moving (fun x => f x * g x) := Continuous.comp hf (continuous_fst.prodMk hg)
private lemma Moving.asOrth {f : I → O k} (hf : Moving f) :
    Continuous (show I → Orth k from f) := by
  apply continuous_induced_rng.mpr
  apply continuous_clm_apply.mpr
  intro w
  exact Continuous.comp hf (continuous_id.prodMk continuous_const)

private def ref (v : E k) := (ℝ ∙ v)ᗮ.reflection
private lemma ref_cont {v : I → E k}
    (hv : Continuous v) (hn : ∀ x, ‖v x‖ = 1) : Moving (fun x => ref (v x)) := by
  unfold Moving
  simp only [ref,reflection_orthogonal_apply,reflection_singleton_apply,hn,
    RCLike.ofReal_real_eq_id,id_eq,one_pow,div_one]
  fun_prop

private lemma path_identity (hn : 0 < n) (p : sphere n) (A : O (n+1)) (hp : 0 < (op A).det) :
    ∃ P : I → O (n+1), Moving P ∧ P 0 = A ∧ P 1 = 1 := by
  let : PathConnectedSpace (sphere n) := connectedSphere hn
  have slide (v : E (n+1)) :
      ∃ P : I → O (n+1), Moving P ∧ P 0 = ref v ∧ (P 1 = 1 ∨ P 1 = ref p.val) := by
    by_cases hv : v = 0
    · subst v
      refine ⟨fun _ => 1,continuous_snd,?_,Or.inl rfl⟩
      apply LinearIsometryEquiv.ext
      intro y
      exact (reflection_mem_subspace_eq_self (mem_orthogonal_singleton_iff_inner_right.mpr
        (inner_zero_left _))).symm
    let z : sphere n := ⟨‖v‖⁻¹ • v,by simp [norm_smul,hv]⟩
    obtain ⟨q⟩ := PathConnectedSpace.joined z p
    refine ⟨fun t => ref (q t).val,
      ref_cont (continuous_subtype_val.comp q.continuous) (fun _ => norm_eq_of_mem_sphere _),
      ?_,Or.inr (by simp)⟩
    simp only [q.source]
    have e : ℝ ∙ z.val = ℝ ∙ v :=
      span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr hv))) v
    simp only [ref,e]
  have prod (l : List (E (n+1))) :
      ∃ P : I → O (n+1), Moving P ∧ P 0 = (l.map ref).prod ∧ (P 1 = 1 ∨ P 1 = ref p.val) := by
    induction l with
    | nil => exact ⟨fun _ => 1,continuous_snd,rfl,Or.inl rfl⟩
    | cons v l ih =>
      obtain ⟨P,cP,p0,p1⟩ := slide v
      obtain ⟨Q,cQ,q0,q1⟩ := ih
      refine ⟨fun t => P t * Q t,cP.mul cQ,by simp [p0,q0],?_⟩
      rcases p1 with h|h <;> rcases q1 with e|e <;>
        simp only [h,e,one_mul,mul_one,ref,reflection_mul_reflection,true_or,or_true]
  obtain ⟨l,_,hl⟩ := A.reflections_generate_dim
  obtain ⟨P,cP,p0,p1⟩ := prod l
  have e : P 0 = A := p0.trans hl.symm
  refine ⟨P,cP,e,p1.resolve_right ?_⟩
  intro eq
  have h := positiveAlong P cP.asOrth (by rw [e]; exact hp) 1
  rw [eq] at h
  change 0 < LinearMap.det (ℝ ∙ p.val)ᗮ.reflection.toLinearMap at h
  rw [det_reflection,orthogonal_orthogonal,finrank_span_singleton
    (norm_ne_zero_iff.mp (by simp : ‖p.val‖ ≠ 0))] at h
  norm_num at h
end Paths

section Inversion
variable {D Y X : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [FiniteDimensional ℝ D] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [FiniteDimensional ℝ Y] [TopologicalSpace X]

private theorem inverse_cont (f : X → D ≃ₗ[ℝ] Y)
    (hf : Continuous fun p : X × D => f p.1 p.2) :
    Continuous fun p : X × Y => (f p.1).symm p.2 := by
  rw [continuous_iff_continuousAt]
  intro p
  let B := (f p.1).symm.toLinearMap.toContinuousLinearMap
  let G (x : X) := B.comp (f x).toLinearMap.toContinuousLinearMap
  have cG : Continuous G := continuous_clm_apply.mpr fun v =>
    B.continuous.comp (hf.comp (continuous_id.prodMk continuous_const))
  have hG (x) : IsUnit (G x) := by
    let e := ((f x).trans (f p.1).symm).toContinuousLinearEquiv
    exact ⟨⟨G x,e.symm.toContinuousLinearMap,ContinuousLinearMap.ext e.apply_symm_apply,
      ContinuousLinearMap.ext e.symm_apply_apply⟩,rfl⟩
  have ci : Continuous (fun x => Ring.inverse (G x)) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    obtain ⟨u,hu⟩ := hG x
    have ha := NormedRing.inverse_continuousAt u
    rw [hu] at ha
    exact ha.comp cG.continuousAt
  apply Continuous.continuousAt
  refine ((ci.comp continuous_fst).clm_apply (B.continuous.comp continuous_snd)).congr ?_
  rintro ⟨x,y⟩
  have he : B y = G x ((f x).symm y) := by
    change _ = B (f x _)
    rw [LinearEquiv.apply_symm_apply]
  change Ring.inverse (G x) (B y) = (f x).symm y
  rw [he]
  exact congrArg (fun g : D →L[ℝ] D => g ((f x).symm y)) (Ring.inverse_mul_cancel _ (hG x))
end Inversion

private abbrev W (n : ℕ) := E (n+1) × E (n+2)
private abbrev Y (n : ℕ) := V (2*(n+1)) × ℝ

/-- Cancel the value at a fixed meridian while contracting both disks.
The remaining constant rotation can simultaneously be joined to one. -/
private lemma ratioNull (hn : 0 < n) (a : C(sphere n,GroupSpace (n+1) true))
    (F : Cone n → W n ≃ₗ[ℝ] Y n)
    (cf : Continuous fun p : Cone n × W n => F p.1 p.2)
    (pole : ∀ b x y, F (b,0,x) = F (b,0,y))
    (eq : ∀ x (w : W n), F (true,1,x) (iso (a x).val w.1,w.2) = F (false,1,x) w) :
    EvenFrameSpec.StablyNull a := by
  let p : sphere n := ⟨EuclideanSpace.single 0 1,by simp⟩
  obtain ⟨P,cp,p0,p1⟩ := path_identity hn p (iso (a p).val) ((a p).property rfl)
  let G (z : I × sphere n) := (F (false,σ z.1,z.2)).trans (F (true,σ z.1,z.2)).symm
  have cg : Continuous fun z : (I × sphere n) × W n => G z.1 z.2 :=
    (inverse_cont F cf).comp ((show Continuous (fun z : (I × sphere n) × W n =>
      (true,σ z.1.1,z.1.2)) by fun_prop).prodMk (cf.comp
        (by fun_prop : Continuous fun z : (I × sphere n) × W n => ((false,σ z.1.1,z.1.2),z.2))))
  have g0 (x) (w : W n) : G (0,x) w = (iso (a x).val w.1,w.2) := by
    change (F (true,σ 0,x)).symm (F (false,σ 0,x) w) = _
    rw [unitInterval.symm_zero,← eq,LinearEquiv.symm_apply_apply]
  have g1 (x) : G (1,x) = G (1,p) := by
    change (F (false,σ 1,x)).trans (F (true,σ 1,x)).symm =
      (F (false,σ 1,p)).trans (F (true,σ 1,p)).symm
    rw [unitInterval.symm_one,pole false x p,pole true x p]
  let Q (t : I) := (P t).toLinearEquiv.prodCongr (LinearEquiv.refl ℝ (E (n+2)))
  have cq : Continuous (fun z : I × W n => Q z.1 z.2) :=
    (Continuous.comp cp (continuous_fst.prodMk continuous_snd.fst)).prodMk continuous_snd.snd
  refine ⟨n+2,fun z => ((G z).trans (G (z.1,p)).symm).trans (Q z.1),?_,?_,?_⟩
  · exact cq.comp (continuous_fst.fst.prodMk ((inverse_cont G cg).comp
      ((continuous_fst.fst.prodMk continuous_const).prodMk cg)))
  · intro x v
    have e : Q 0 = G (0,p) := by
      unfold Q
      rw [p0]
      exact LinearEquiv.ext fun w => (g0 p w).symm
    change Q 0 ((G (0,p)).symm (G (0,x) v)) = _
    rw [e,LinearEquiv.apply_symm_apply,g0]
  · intro x v
    change Q 1 ((G (1,p)).symm (G (1,x) v)) = _
    rw [g1 x,LinearEquiv.symm_apply_apply]
    unfold Q
    rw [p1]
    rfl

private def axis (n : ℕ) : E (n+2) →ₗ[ℝ] V (2*(n+1)) where
  toFun u := resize (show n+2+n = 2*(n+1) by ring) (Fin.append u.ofLp (0 : V n))
  map_add' := by
    intro v w
    ext i
    simp only [resize,Function.comp_apply,Pi.add_apply]
    generalize Fin.cast _ i = j
    cases j using Fin.addCases <;> simp
  map_smul' := by
    intro a v
    ext i
    simp only [resize,Function.comp_apply,Pi.smul_apply,RingHom.id_apply]
    generalize Fin.cast _ i = j
    cases j using Fin.addCases <;> simp

private lemma axisRadial (S : Sphere (n+1)) (hk : 3 ≤ n+1) (x : S.P)
    (v : Tangent S.P x) (a : ℝ) :
    ∃ u, axis n u = radial S hk x v (Pi.single 0 a) := by
  refine ⟨WithLp.toLp 2 (derivative S.P S.e x v +
    ((-1 : ℝ)^(n+1) * (Pi.single (0 : Fin (n+1)) a : V (n+1)) 0) • S.e x),?_⟩
  have eq : (fun i : Fin (n+1-1) => (Pi.single 0 a : V (n+1))
      ⟨i.val+1,by omega⟩) = 0 := by
    ext i
    exact Pi.single_eq_of_ne (by simp) _
  unfold radial
  rw [eq]
  rfl

private def augment (D : Splitting R S c hk)
    (C : S.P → V R.b.ambient →ₗ[ℝ] V (2*(n+1))) (x : S.P)
    (N : Frame (n+1) R.b.ambient) : W n →ₗ[ℝ] Y n :=
  let j := (axis n).comp (LinearMap.snd ℝ (E (n+1)) _)
  (C x |>.comp (((D.T x).comp j) + (normalMap N).comp (LinearMap.fst ℝ _ _))).prod
    ((LinearMap.proj 0).comp ((flat _).toLinearMap.comp ((D.B x).comp j)))

private theorem stableFromCoordinates (hn : 0 < n) (hi : Immersion S.P R.M c.u)
    (P : Presentation R S c hk)
    (C : S.P → V R.b.ambient →ₗ[ℝ] V (2*(n+1)))
    (cc : Continuous fun p : S.P × V R.b.ambient => C p.1 p.2)
    (sur : ∀ x y, ∃ z ∈ range (derivative R.M R.b.emb (c.u x)), C x z = y) :
    EvenFrameSpec.StablyNull P.a := by
  let q := P.charts.point
  let F (z) := augment P.split C (q z) (P.N z)
  have bij (z) : Function.Bijective (F z) := by
    have h : Function.Surjective (F z) := by
      rintro ⟨y,a⟩
      obtain ⟨l,hl,el⟩ := sur (q z) y
      have hl' : l ∈ LinearMap.range (derivative R.M R.b.emb (c.u (q z))) := hl
      rw [← (sumRange hi _ _ (P.image z)).2] at hl'
      obtain ⟨⟨v,w⟩,rfl⟩ := hl'
      obtain ⟨u,hu⟩ := axisRadial S hk (q z) v a
      refine ⟨(w,u),Prod.ext ?_ ?_⟩
      · change C (q z) (P.split.T (q z) (axis n u) + normalMap (P.N z) w) = y
        rw [hu,P.split.tangent]
        exact el
      · change (P.split.B (q z) (axis n u)).ofLp 0 = a
        rw [hu,P.split.normal]
        change (Pi.single 0 a : V (n+1)) 0 = a
        simp
    exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      simp [W,Y,E,V,Module.finrank_prod]; omega) (f := F z)).mpr h,h⟩
  apply ratioNull hn P.a (fun z => LinearEquiv.ofBijective (F z) (bij z))
  · have cq := q.continuous.comp (continuous_fst (Y := W n))
    have cj : Continuous fun p : Cone n × W n => axis n p.2.2 :=
      (axis n).continuous_of_finiteDimensional.comp continuous_snd.snd
    have ct := P.split.contT.comp (cq.prodMk cj)
    have cb := P.split.contB.comp (cq.prodMk cj)
    have cn := (flat _).continuous.comp (P.cont.comp ((continuous_fst (Y := W n)).prodMk continuous_snd.fst))
    exact (cc.comp (cq.prodMk (ct.add cn))).prodMk
      ((continuous_apply 0).comp ((flat _).continuous.comp cb))
  · intro b x y
    have e : q (b,0,x) = q (b,0,y) :=
      (P.charts.fibers _ _ _ _ _ _).mpr ⟨rfl,Or.inl rfl,Or.inr rfl⟩
    apply LinearEquiv.ext
    intro w
    change F _ w = F _ w
    unfold F
    rw [e,P.pole b x y]
  · intro x w
    have e : q (true,1,x) = q (false,1,x) :=
      (P.charts.fibers _ _ _ _ _ _).mpr ⟨rfl,Or.inr rfl,Or.inl rfl⟩
    change F (true,1,x) _ = F (false,1,x) w
    unfold F
    rw [e]
    exact congrArg (fun v => (C (q (false,1,x))
      (P.split.T (q (false,1,x)) (axis n w.2) + (flat _) v),
      (P.split.B (q (false,1,x)) (axis n w.2)).ofLp 0)) (P.change x w.1)

open private MiddleTangentAdjustment.coordinates from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.MiddleTangentAdjustment

private theorem actualExists (R : Representative (2*(n+1)) A) (S : Sphere (n+1))
    (c : Core S.P R.M Z R.f) (hk : 3 ≤ n+1) :
    ∃ L, Actual R ⟨c.u,c.disk,c.rim⟩ L := by
  obtain ⟨⟨r,⟨T⟩⟩,k⟩ := MiddleImmersion.single hk R S ⟨c.u,c.disk,c.rim⟩ c.centre
  obtain ⟨L,_,hL,_⟩ := k r T
  exact ⟨L,hL⟩

theorem stableNull : Spec.stableNull := by
  intro n h _ Z A R S c hi _ P
  obtain ⟨L,hL⟩ := actualExists R S c (by omega)
  obtain ⟨C,cc,inv,_⟩ := MiddleTangentAdjustment.coordinates L
    (continuous_clm_apply.mpr fun v => hL.1.comp (continuous_id.prodMk continuous_const))
    (fun x => (hL.2 x).1)
  apply stableFromCoordinates (by omega) hi P C cc
  intro x y
  rw [← (hL.2 x).2]
  exact ⟨L x y,⟨y,rfl⟩,inv x y⟩

open Bundle
private theorem splittingExists (hi : Immersion S.P R.M c.u) (hk : 3 ≤ n+1) :
    Nonempty (Splitting R S c hk) := by
  let J := MiddleImmersion.thickening S hk
  let U (x) := LinearEquiv.ofBijective (J x) (MiddleImmersion.thickening_bijective S hk x)
  let T (x) := (differential R S c x).comp
    ((LinearMap.fst ℝ _ _).comp (U x).symm.toLinearMap)
  let B (x) := (flat (n+1)).symm.toLinearMap.comp
    ((LinearMap.snd ℝ _ _).comp (U x).symm.toLinearMap)
  have eq (x v w) : (U x).symm (radial S hk x v w) = (v,w) :=
    (U x).symm_apply_eq.mpr (MiddleImmersion.thickening_apply S hk x v w).symm
  have cd : Continuous (fun p : TangentBundle S.P.model S.P => differential R S c p.1 p.2) :=
    continuousOn_univ.mp (NormalBundles.derivCont R.b.regular
      (fun p : TangentBundle S.P.model S.P => c.u p.1) univ
      (fun p => mfderiv S.P.model R.M.model c.u p.1 p.2)
      (hi.1.continuous_tangentMap (by simp)).continuousOn)
  suffices h : Continuous (fun p : S.P × V (2*(n+1)) =>
      ((⟨p.1,((U p.1).symm p.2).1⟩ : TangentBundle S.P.model S.P),((U p.1).symm p.2).2)) by
    refine ⟨⟨T,B,cd.comp h.fst,(flat _).symm.continuous.comp h.snd,?_,?_⟩⟩
    · intro x v w
      exact congrArg (fun p => differential R S c x p.1) (eq x v w)
    · intro x v w
      exact congrArg (fun p => (flat _).symm p.2) (eq x v w)
  rw [continuous_iff_continuousAt]
  intro p
  let t := trivializationAt (V S.P.dim) (TangentSpace S.P.model) p.1
  let X := t.baseSet
  let l (x : X) := Trivialization.continuousLinearEquivAt ℝ t x.val x.property
  have cs : Continuous (fun q : X × V S.P.dim =>
      (⟨q.1.val,(l q.1).symm q.2⟩ : TangentBundle S.P.model S.P)) := by
    have h := t.continuousOn_symm.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      (fun q => ⟨q.1.property,trivial⟩)
    refine h.congr fun q => ?_
    simp [l]
  let g (x : X) := ((l x).symm.toLinearEquiv.prodCongr (LinearEquiv.refl ℝ (V (n+1)))).trans
    (U x.val)
  have cg : Continuous (fun q : X × V S.P.dim × V (n+1) => g q.1 q.2) := by
    refine ((MiddleImmersion.continuous_radial S hk).comp
      ((cs.comp (continuous_fst.prodMk continuous_snd.fst)).prodMk continuous_snd.snd)).congr ?_
    intro q
    exact (MiddleImmersion.thickening_apply S hk _ _ _).symm
  have ci := inverse_cont g cg
  have hh := (cs.comp (continuous_fst.prodMk ci.fst)).prodMk ci.snd
  have hu : IsOpen X := t.open_baseSet
  have hp : p.1 ∈ X := FiberBundle.mem_baseSet_trivializationAt _ _ _
  apply ContinuousOn.continuousAt (s := Prod.fst ⁻¹' X) _ ((hu.preimage continuous_fst).mem_nhds hp)
  apply continuousOn_iff_continuous_domRestrict.mpr
  let b (q : ↥(Prod.fst ⁻¹' X : Set (S.P × V (2*(n+1))))) : X × V (2*(n+1)) :=
    (⟨q.val.1,q.property⟩,q.val.2)
  have cb : Continuous b :=
    (continuous_subtype_val.fst.subtype_mk _).prodMk continuous_subtype_val.snd
  refine (hh.comp cb).congr fun q => ?_
  change ((⟨q.val.1,(l (b q).1).symm (l (b q).1 (((U q.val.1).symm q.val.2).1))⟩ :
      TangentBundle S.P.model S.P),((U q.val.1).symm q.val.2).2) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]
  rfl
open InnerProductSpace

section Orthonormal
variable {k m : ℕ} {X : Type} [TopologicalSpace X]
private lemma orthonormalize (F : X → E k →ₗ[ℝ] E m)
    (cf : ∀ w, Continuous fun x => F x w) (hi : ∀ x, Function.Injective (F x)) :
    ∃ N : X → Frame k m, Continuous (fun z : X × E k => N z.1 z.2) ∧
      (∀ x, range (N x) = range (F x)) ∧ ∀ x y, F x = F y → N x = N y := by
  let b := EuclideanSpace.basisFun (Fin k) ℝ
  let v (x : X) (i) := F x (b i)
  have ind (x) : LinearIndependent ℝ (v x) :=
    b.orthonormal.linearIndependent.map' (F x)
      (LinearMap.ker_eq_bot.mpr (hi x))
  have co (i) : Continuous (fun x => gramSchmidt ℝ (v x) i) := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      simp_rw [show ∀ x, gramSchmidt ℝ (v x) i = _ from
        fun x => eq_sub_of_add_eq (gramSchmidt_def'' ℝ (v x) i).symm]
      apply (cf (b i)).sub
      apply continuous_finsetSum
      intro j hj
      have d := ih j (Finset.mem_Iio.mp hj)
      exact ((d.inner (𝕜 := ℝ) (cf (b i))).div
        ((RCLike.continuous_ofReal.comp d.norm).pow 2)
          (fun x => pow_ne_zero _ (RCLike.ofReal_ne_zero.mpr
            (norm_ne_zero_iff.mpr (gramSchmidt_ne_zero j (ind x)))))).smul d
  let u (x) := gramSchmidtNormed ℝ (v x)
  have cu (i) : Continuous (fun x => u x i) := by
    simp only [u,gramSchmidtNormed,RCLike.ofReal_real_eq_id,id_eq]
    exact ((co i).norm.inv₀ fun x => norm_ne_zero_iff.mpr (gramSchmidt_ne_zero i (ind x))).smul (co i)
  let L (x) := b.toBasis.constr ℝ (u x)
  have hl (x) : L x ∘ b.toBasis = u x := by ext i : 1; simp [L]
  let N (x) := (L x).isometryOfOrthonormal (v := b.toBasis) b.orthonormal
    (by rw [hl]; exact gramSchmidtNormed_orthonormal (ind x))
  refine ⟨N,?_,?_,?_⟩
  · have c : Continuous fun x => (L x).toContinuousLinearMap := by
      apply continuous_clm_apply.mpr
      intro w
      have he (x) : L x w = ∑ i, b.repr w i • u x i := by
        conv => lhs; rw [← b.sum_repr w]
        simp [L]
      change Continuous fun x => L x w
      simp_rw [he]
      exact continuous_finsetSum _ fun i _ => (continuous_const (y := b.repr w i)).smul (cu i)
    exact (c.comp continuous_fst).clm_apply continuous_snd
  · intro x
    suffices LinearMap.range (L x) = LinearMap.range (F x) from congrArg SetLike.coe this
    have he (f : E k →ₗ[ℝ] E m) : span ℝ (range (f ∘ b.toBasis)) = LinearMap.range f := by
      rw [Set.range_comp,← Submodule.map_span,b.toBasis.span_eq,Submodule.map_top]
    rw [← he,hl,← he (F x)]
    exact (span_gramSchmidtNormed_range (𝕜 := ℝ) (v x)).trans (span_gramSchmidt ℝ (v x))
  · intro x y h
    apply LinearIsometry.ext
    intro w
    change L x w = L y w
    simp [L,u,v,h]
end Orthonormal

private abbrev Aug (n : ℕ) := E (2*(n+1)+1)
private def perpSpace (f : E (n+2) →L[ℝ] Aug n) := (LinearMap.range f.toLinearMap)ᗮ

private lemma invEval {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {X : Type} [TopologicalSpace X] (D : X → V →L[ℝ] V)
    (cd : Continuous D) (h : ∀ z, Function.Bijective (D z)) (v : V) :
    Continuous fun z => (LinearEquiv.ofBijective (D z).toLinearMap (h z)).symm v := by
  let K (z) := LinearEquiv.ofBijective (D z).toLinearMap (h z)
  have ck : Continuous fun p : X × V => K p.1 p.2 := (cd.comp continuous_fst).clm_apply continuous_snd
  have hK := inverse_cont K ck
  have he := hK.comp (continuous_id.prodMk (continuous_const (y := v)))
  exact he

private theorem perpendicularFamily
    (a : I × sphere n → E (n+2) →L[ℝ] Aug n) (ca : Continuous a)
    (hi : ∀ z, Function.Injective (a z)) (pole : ∀ x y, a (0,x) = a (0,y)) :
    ∃ B : I × sphere n → E (n+1) →ₗ[ℝ] Aug n,
      (∀ w, Continuous fun z => B z w) ∧ (∀ z, Function.Injective (B z)) ∧
      (∀ z, LinearMap.range (B z) = perpSpace (a z)) ∧ ∀ x y, B (0,x) = B (0,y) := by
  let : CompactSpace (sphere n) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let p : sphere n := ⟨EuclideanSpace.single 0 1,by simp⟩
  have dim (z) : Module.finrank ℝ (perpSpace (a z)) = n+1 := by
    have e := (LinearMap.range (a z).toLinearMap).finrank_add_finrank_orthogonal
    rw [LinearMap.finrank_range_of_inj (hi z)] at e
    rw [finrank_euclideanSpace_fin,finrank_euclideanSpace_fin] at e
    change n+2 + Module.finrank ℝ (perpSpace (a z)) = 2*(n+1)+1 at e

    omega
  let U := perpSpace (a (0,p))
  obtain ⟨f⟩ : Nonempty (E (n+1) ≃ₗᵢ[ℝ] U) :=
    ⟨((stdOrthonormalBasis ℝ U).reindex (finCongr (dim (0,p)))).repr.symm⟩
  obtain ⟨G,cg,g0,hg⟩ := MiddleImmersion.Motion.liftTail a ca hi
  let D (z) := ContinuousLinearMap.adjoint (G z)
  have cd : Continuous D := ContinuousLinearMap.adjoint.continuous.comp cg
  have bij (z) : Function.Bijective (D z) := by
    have inj : Function.Injective (D z) := by
      apply (injective_iff_map_eq_zero _).mpr
      intro v hv
      obtain ⟨w,hw⟩ := (MiddleImmersion.Motion.equiv (G z) (hg z.1 z.2).1).surjective v
      change G z w = v at hw
      apply inner_self_eq_zero (𝕜 := ℝ) |>.mp
      nth_rw 1 [← hw]
      rw [← ContinuousLinearMap.adjoint_inner_right]
      exact (congrArg (inner ℝ w) hv).trans (inner_zero_right _)
    exact ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (D z).toLinearMap) rfl).mp inj⟩
  let K (z) := LinearEquiv.ofBijective (D z).toLinearMap (bij z)
  let B (z) : E (n+1) →ₗ[ℝ] Aug n :=
    { toFun w := (K z).symm (f w).val
      map_add' := by intros; simp
      map_smul' := by intros; simp }
  have inj (z) : Function.Injective (B z) :=
    (K z).symm.injective.comp (Subtype.val_injective.comp f.injective)
  refine ⟨B,?_,inj,?_,?_⟩
  · intro w
    exact invEval D cd bij (f w).val
  · intro z
    apply Submodule.eq_of_le_of_finrank_le
    · rintro _ ⟨w,rfl⟩ _ ⟨v,rfl⟩
      change inner ℝ (a z v) (B z w) = 0
      have he : G z (a (0,z.2) v) = a z v := (hg z.1 z.2).2.1 v
      rw [← he,← ContinuousLinearMap.adjoint_inner_right]
      have h : D z (B z w) = (f w).val := (K z).apply_symm_apply _
      change inner ℝ _ (D z (B z w)) = 0
      rw [h,pole z.2 p]
      exact (f w).property _ ⟨v,rfl⟩
    · rw [dim,LinearMap.finrank_range_of_inj (inj z)]
      simp [E]
  · intro x y
    have h : K (0,x) = K (0,y) := by
      apply LinearEquiv.ext
      intro w
      change D (0,x) w = D (0,y) w
      simp only [D,g0]
    unfold B
    rw [h]

private def tail (m : ℕ) : E (m+1) →ₗ[ℝ] V m where
  toFun v i := v i.succ
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

private def cons (m : ℕ) : (ℝ × E m) →ₗ[ℝ] E (m+1) where
  toFun v := WithLp.toLp 2 (Fin.cons v.1 v.2.ofLp)
  map_add' := by
    intro v w
    ext i
    cases i using Fin.cases <;> simp
  map_smul' := by
    intro a v
    ext i
    cases i using Fin.cases <;> simp

private def dualMap {m d : ℕ} (L : V d →ₗ[ℝ] V m) : V m →ₗ[ℝ] E d :=
  (ContinuousLinearMap.adjoint
    (((flat m).symm.toLinearMap.comp (L.comp (flat d).toLinearMap)).toContinuousLinearMap)).toLinearMap.comp
    (flat m).symm.toLinearMap

private lemma pairing {m d : ℕ} (L : V d →ₗ[ℝ] V m) (z : V m) (r : ℝ) (y : E (d+1)) :
    inner ℝ (cons d (r,dualMap L z)) y = y 0 * r + ∑ i, L (tail d y) i * z i := by
  have eq : inner ℝ (dualMap L z) ((flat d).symm (tail d y)) = ∑ i, L (tail d y) i * z i := by
    let f := ((flat m).symm.toLinearMap.comp (L.comp (flat d).toLinearMap)).toContinuousLinearMap
    change inner ℝ (ContinuousLinearMap.adjoint f ((flat m).symm z)) _ = _
    rw [ContinuousLinearMap.adjoint_inner_left,PiLp.inner_apply]
    simp only [Real.inner_apply]
    simp_rw [mul_comm (L _ _) _]
    rfl
  rw [← eq,PiLp.inner_apply,Fin.sum_univ_succ,PiLp.inner_apply]
  simp only [cons,LinearMap.coe_mk,AddHom.coe_mk,WithLp.ofLp_toLp,
    Fin.cons_zero,Fin.cons_succ,Real.inner_apply]
  rw [mul_comm r]
  rfl

private def test (D : Splitting R S c hk) (L : S.P → MiddleSpec.Columns R) (x : S.P) :
    E (n+2) →L[ℝ] Aug n :=
  ((cons _).comp (((LinearMap.proj 0).comp
    ((flat _).toLinearMap.comp ((D.B x).comp (axis n)))).prod
    ((dualMap (L x)).comp ((D.T x).comp (axis n))))).toContinuousLinearMap

private lemma testCont (D : Splitting R S c hk) {L : S.P → MiddleSpec.Columns R}
    (hL : Actual R ⟨c.u,c.disk,c.rim⟩ L) : Continuous (test D L) := by
  let f (x) := ((flat _).symm.toLinearMap.comp ((L x).comp
    (flat _).toLinearMap)).toContinuousLinearMap
  have cf : Continuous f := continuous_clm_apply.mpr fun v =>
    (flat _).symm.continuous.comp (hL.1.comp (continuous_id.prodMk continuous_const))
  apply continuous_clm_apply.mpr
  intro v
  have cb := D.contB.comp (continuous_id.prodMk (continuous_const (y := axis n v)))
  have ct := D.contT.comp (continuous_id.prodMk (continuous_const (y := axis n v)))
  exact (cons _).continuous_of_finiteDimensional.comp
    (((continuous_apply 0).comp ((flat _).continuous.comp cb)).prodMk
      ((ContinuousLinearMap.adjoint.continuous.comp cf).clm_apply
        ((flat _).symm.continuous.comp ct)))

private def modelTest (R : Representative (2*(n+1)) A) (S : Sphere (n+1))
    (c : Core S.P R.M Z R.f) (L : S.P → MiddleSpec.Columns R) (x : S.P) :
    Tangent S.P x × ℝ →ₗ[ℝ] Aug n :=
  (cons _).comp ((LinearMap.snd ℝ _ _).prod
    (((dualMap (L x)).comp (differential R S c x)).comp (LinearMap.fst ℝ _ _)))

private theorem testRange (hi : Immersion S.P R.M c.u)
    (D : Splitting R S c hk) {L : S.P → MiddleSpec.Columns R}
    (hL : Actual R ⟨c.u,c.disk,c.rim⟩ L) (x : S.P) :
    Function.Injective (test D L x) ∧
    LinearMap.range (test D L x).toLinearMap = LinearMap.range (modelTest R S c L x) := by
  let J := modelTest R S c L x
  have ij : Function.Injective J := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨v,r⟩ h
    change cons _ (r,dualMap (L x) (differential R S c x v)) = 0 at h
    have hr : r = 0 := by
      simpa [cons] using congrArg (fun y : Aug n => y 0) h
    subst r
    have mem : differential R S c x v ∈ range (L x) := by
      rw [(hL.2 x).2]
      exact ⟨_,rfl⟩
    obtain ⟨w,hw⟩ := mem
    let y := cons _ (0,(flat _).symm w)
    have ey : tail _ y = w := by
      ext i
      change Fin.cons (α := fun _ => ℝ) (0 : ℝ) w i.succ = _
      simp
    have e := pairing (L x) (differential R S c x v) 0 y
    rw [h,inner_zero_left,mul_zero,zero_add,ey,hw] at e
    have ez : ‖(flat _).symm (differential R S c x v)‖^2 = 0 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp only [pow_two]
      exact e.symm
    have inj : Function.Injective (differential R S c x) :=
      (R.b.regular.2.2 (c.u x)).comp (hi.2 x)
    have h0 := norm_eq_zero.mp (sq_eq_zero_iff.mp ez)
    exact Prod.ext (inj ((flat _).symm.injective
      (h0.trans (by simp)) : differential R S c x v = differential R S c x 0)) rfl
  have dim : Module.finrank ℝ (LinearMap.range J) = n+2 := by
    rw [LinearMap.finrank_range_of_inj ij]
    change Module.finrank ℝ (V S.P.dim × ℝ) = _
    simp [V,S.dim,Module.finrank_prod]
  have le : LinearMap.range J ≤ LinearMap.range (test D L x).toLinearMap := by
    rintro _ ⟨⟨v,r⟩,rfl⟩
    obtain ⟨u,hu⟩ := axisRadial S hk x v r
    refine ⟨u,?_⟩
    change cons _ ((D.B x (axis n u)).ofLp 0,dualMap (L x) (D.T x (axis n u))) =
      cons _ (r,dualMap (L x) (differential R S c x v))
    rw [hu,D.tangent,D.normal]
    simp
  have eq := Submodule.eq_of_le_of_finrank_le le (by
    rw [dim]
    exact (LinearMap.finrank_range_le _).trans (by simp [E]))
  refine ⟨?_,eq.symm⟩
  have h := (test D L x).toLinearMap.finrank_range_add_finrank_ker
  rw [← eq,dim,finrank_euclideanSpace_fin] at h
  exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))

private lemma tailCons {d : ℕ} (w : V d) :
    tail d (cons _ (0,(flat d).symm w)) = w := by
  ext i
  change Fin.cons (α := fun _ => ℝ) (0 : ℝ) w i.succ = _
  simp

private lemma perpIff (hi : Immersion S.P R.M c.u)
    (D : Splitting R S c hk) {L : S.P → MiddleSpec.Columns R}
    (hL : Actual R ⟨c.u,c.disk,c.rim⟩ L) (x : S.P) (y : Aug n) :
    y ∈ perpSpace (test D L x) ↔
      y 0 = 0 ∧ L x (tail _ y) ∈ normalSpace R S c x := by
  unfold perpSpace
  rw [(testRange hi D hL x).2]
  have h (v : Tangent S.P x) (r : ℝ) : inner ℝ (modelTest R S c L x (v,r)) y =
      y 0 * r + ∑ i, L x (tail _ y) i * differential R S c x v i :=
    pairing _ _ _ _
  constructor
  · intro hy
    have h0 := (h 0 1).symm.trans (hy _ ⟨(0,1),rfl⟩)
    refine ⟨by simpa using h0,?_,fun v => ?_⟩
    · rw [← (hL.2 x).2]
      exact ⟨_,rfl⟩
    · simpa using (h v 0).symm.trans (hy _ ⟨(v,0),rfl⟩)
  · rintro ⟨hy,_,hv⟩ _ ⟨⟨v,r⟩,rfl⟩
    rw [h,hy,zero_mul,zero_add,hv v]

private lemma hemisphere (hi : Immersion S.P R.M c.u)
    (D : Splitting R S c hk) {L : S.P → MiddleSpec.Columns R}
    (hL : Actual R ⟨c.u,c.disk,c.rim⟩ L) (Q : Charts S) (b : Bool) :
    ∃ N : I × sphere n → Frame (n+1) R.b.ambient,
      Continuous (fun z : (I × sphere n) × E (n+1) => N z.1 z.2) ∧
      (∀ z, range (fun w => (N z w).ofLp) = normalSpace R S c (Q.point (b,z))) ∧
      ∀ x y, N (0,x) = N (0,y) := by
  let p (z : I × sphere n) := Q.point (b,z)
  have cp : Continuous p := Q.point.continuous.comp (continuous_const.prodMk continuous_id)
  have ep (x y) : p (0,x) = p (0,y) :=
    (Q.fibers _ _ _ _ _ _).mpr ⟨rfl,Or.inl rfl,Or.inr rfl⟩
  obtain ⟨B,cb,ib,rb,pb⟩ := perpendicularFamily (fun z => test D L (p z))
    ((testCont D hL).comp cp) (fun z => (testRange hi D hL _).1)
    (fun x y => congrArg (test D L) (ep x y))
  let F (z) := (flat _).symm.toLinearMap.comp ((L (p z)).comp ((tail _).comp (B z)))
  have cf (w) : Continuous fun z => F z w := (flat _).symm.continuous.comp
    (hL.1.comp (cp.prodMk ((tail _).continuous_of_finiteDimensional.comp (cb w))))
  have cond (z w) := (perpIff hi D hL (p z) (B z w)).mp (by rw [← rb]; exact ⟨w,rfl⟩)
  have inj (z) : Function.Injective (F z) := by
    intro v w h
    have e : tail _ (B z v) = tail _ (B z w) :=
      (hL.2 (p z)).1 ((flat _).symm.injective h)
    apply ib z
    ext i
    cases i using Fin.cases with
    | zero => exact (cond z v).1.trans (cond z w).1.symm
    | succ j => exact congrFun e j
  obtain ⟨N,cn,rn,en⟩ := orthonormalize F cf inj
  refine ⟨N,cn,?_,fun x y => en _ _ ?_⟩
  · intro z
    change range (WithLp.ofLp ∘ N z) = normalSpace R S c (p z)
    rw [Set.range_comp,rn,← Set.range_comp]
    ext u
    constructor
    · rintro ⟨w,rfl⟩
      exact (cond z w).2
    · intro hu
      have hm := hu.1
      rw [← (hL.2 (p z)).2] at hm
      obtain ⟨v,hv⟩ := hm
      let y := cons _ (0,(flat _).symm v)
      have ey : tail _ y = v := tailCons v
      have hy : y ∈ LinearMap.range (B z) := by
        rw [rb,perpIff hi D hL,ey,hv]
        exact ⟨by simp [y,cons],hu⟩
      obtain ⟨w,hw⟩ := hy
      refine ⟨w,?_⟩
      change L (p z) (tail _ (B z w)) = u
      rw [hw,ey,hv]
  · unfold F
    rw [ep x y,pb x y]

private lemma transition {m : ℕ} (hn : 0 < n)
    (f g : sphere n → Frame (n+1) m)
    (cf : Continuous fun z : sphere n × E (n+1) => f z.1 z.2)
    (cg : Continuous fun z : sphere n × E (n+1) => g z.1 z.2)
    (eq : ∀ x, range (f x) = range (g x)) :
    ∃ (u : E (n+1) ≃ₗᵢ[ℝ] E (n+1)) (a : C(sphere n,GroupSpace (n+1) true)),
      ∀ x w, f x (iso (a x).val w) = g x (u w) := by
  let T (x) := (ContinuousLinearMap.adjoint (f x).toContinuousLinearMap).comp
    (g x).toContinuousLinearMap
  have ct : Continuous T := by
    have h : Continuous fun x => (f x).toContinuousLinearMap :=
      continuous_clm_apply.mpr fun v => cf.comp (continuous_id.prodMk continuous_const)
    have k : Continuous fun x => (g x).toContinuousLinearMap :=
      continuous_clm_apply.mpr fun v => cg.comp (continuous_id.prodMk continuous_const)
    exact (ContinuousLinearMap.adjoint.continuous.comp h).clm_comp k
  have he (x w) : f x (T x w) = g x w := by
    obtain ⟨v,hv⟩ : g x w ∈ range (f x) := by rw [eq]; exact ⟨w,rfl⟩
    change f x (ContinuousLinearMap.adjoint (f x).toContinuousLinearMap (g x w)) = _
    rw [← hv]
    exact congrArg (f x) (DFunLike.congr_fun (f x).adjoint_comp_self v)
  let U (x) : E (n+1) →ₗᵢ[ℝ] E (n+1) :=
    { (T x).toLinearMap with
      norm_map' := fun w => by
        change ‖T x w‖ = ‖w‖
        rw [← (f x).norm_map,he,(g x).norm_map] }
  let R (x) : E (n+1) ≃ₗᵢ[ℝ] E (n+1) := LinearIsometryEquiv.ofSurjective (U x)
    ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (U x).toLinearMap) rfl).mp (U x).injective)
  let p : sphere n := ⟨EuclideanSpace.single 0 1,by simp⟩
  let a : sphere n → Orth (n+1) := fun x => (R p).symm.trans (R x)
  have ca : Continuous a := by
    apply continuous_induced_rng.mpr
    apply continuous_clm_apply.mpr
    intro w
    exact ct.clm_apply (continuous_const (y := (R p).symm w))
  have pos (x) : 0 < (op (a x)).det := by
    let : PathConnectedSpace (sphere n) := connectedSphere hn
    obtain ⟨q⟩ := PathConnectedSpace.joined p x
    have ep : a p = (identity n).val :=
      LinearIsometryEquiv.ext fun w => (R p).apply_symm_apply w
    have h := positiveAlong (a ∘ q) (ca.comp q.continuous) (by
      rw [Function.comp_apply,q.source,ep]
      exact (identity n).property rfl) 1
    rwa [Function.comp_apply,q.target] at h
  exact ⟨(R p).symm,⟨fun x => ⟨a x,fun _ => pos x⟩,ca.subtype_mk _⟩,
    fun x w => he x ((R p).symm w)⟩

theorem presentation : Spec.presentation := by
  intro n h _ Z A R S c hi _
  let hk : 3 ≤ n+1 := by omega
  obtain ⟨Q⟩ := chartsExist S
  obtain ⟨D⟩ := splittingExists hi hk
  obtain ⟨L,hL⟩ := actualExists R S c hk
  obtain ⟨f,cf,rf,pf⟩ := hemisphere hi D hL Q true
  obtain ⟨g,cg,rg,pg⟩ := hemisphere hi D hL Q false
  have eq (x) : range (f (1,x)) = range (g (1,x)) := by
    have e := (Q.fibers true 1 x false 1 x).mpr ⟨rfl,Or.inr rfl,Or.inl rfl⟩
    have hfg := (rf (1,x)).trans ((congrArg (normalSpace R S c) e).trans (rg (1,x)).symm)
    ext w
    exact (show w ∈ range (f (1,x)) ↔ w.ofLp ∈ range (fun v => (f (1,x) v).ofLp) from
      ⟨fun ⟨v,hv⟩ => ⟨v,congrArg WithLp.ofLp hv⟩,
       fun ⟨v,hv⟩ => ⟨v,(flat _).injective hv⟩⟩).trans (by
        rw [hfg]
        exact ⟨fun ⟨v,hv⟩ => ⟨v,(flat _).injective hv⟩,
          fun ⟨v,hv⟩ => ⟨v,congrArg WithLp.ofLp hv⟩⟩)
  obtain ⟨u,a,ha⟩ := transition (by omega : 0 < n) (fun x => f (1,x)) (fun x => g (1,x))
    (cf.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd))
    (cg.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)) eq
  let N (z : Cone n) := if z.1 then f z.2 else (g z.2).comp u.toLinearIsometry
  refine ⟨⟨Q,D,N,?_,?_,?_,a,ha⟩⟩
  · have cc : Continuous fun z : Bool × (I × sphere n) × E (n+1) =>
        N (z.1,z.2.1) z.2.2 := by
      apply continuous_prod_of_discrete_left.mpr
      intro b
      cases b
      · exact cg.comp (continuous_fst.prodMk (u.continuous.comp continuous_snd))
      · exact cf
    exact cc.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))
  · rintro ⟨b,z⟩
    cases b
    · exact (u.surjective.range_comp (fun w => (g z w).ofLp)).trans (rg z)
    · exact rf z
  · intro b x y
    cases b
    · exact congrArg (fun v : Frame (n+1) R.b.ambient => v.comp u.toLinearIsometry) (pg x y)
    · exact pf x y

end IndexGeometry.TOP08.EvenNormalTransition
