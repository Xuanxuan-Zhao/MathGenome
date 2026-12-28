import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DSurfaceCurve
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DGerms
import Mathlib.Topology.DiscreteSubset
import Mathlib.Tactic.Ring

namespace JointTopology.SurfaceGerm.SurfaceCurve
noncomputable section
open Filter Topology ContDiff
set_option maxHeartbeats 800000

private theorem mult (A B : Plane →L[ℝ] Plane) :
    area (A.comp B) = area A * area B := by
  have lin (v : Plane) : A v = v.1 • A (1,0) + v.2 • A (0,1) := by
    rw [← map_smul, ← map_smul, ← map_add]
    simp
  unfold area
  simp only [ContinuousLinearMap.comp_apply]
  rw [lin (B (1,0)), lin (B (0,1))]
  simp
  ring

private theorem unitArea (A : Plane →L[ℝ] Plane) (h : Function.Injective A) :
    area A ≠ 0 := by
  let e := ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.mpr h)
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp h))
  have he : e.symm.toContinuousLinearMap.comp A = ContinuousLinearMap.id ℝ Plane :=
    ContinuousLinearMap.ext fun v => e.symm_apply_apply v
  have H := mult e.symm.toContinuousLinearMap A
  rw [he] at H
  intro hz
  simp [area] at H hz
  exact one_ne_zero (H.trans (by rw [hz, mul_zero]))

private theorem smoothJ {f : Plane → Plane} {x : Plane} (h : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (jac f) x := by
  have hv (v : Plane) : ContDiffAt ℝ ∞ (fun z => fderiv ℝ f z v) x :=
    (h.fderiv_right (by simp)).clm_apply contDiffAt_const
  exact ((hv (1,0)).fst.mul (hv (0,1)).snd).sub ((hv (1,0)).snd.mul (hv (0,1)).fst)

private def model (b : Bool) (z : Plane) : Plane :=
  if b then (z.1,z.1*z.2+z.2^3) else (z.1,z.2^2)
private def J (b : Bool) (z : Plane) : ℝ :=
  if b then z.1 + 3*z.2^2 else 2*z.2
private def H (b : Bool) (z : Plane) : ℝ :=
  if b then 6*z.2 else 2

private theorem modelSmooth (b : Bool) : ContDiff ℝ ∞ (model b) := by
  unfold model; cases b <;> simp <;> fun_prop
private theorem jSmooth (b : Bool) : ContDiff ℝ ∞ (J b) := by
  unfold J; cases b <;> simp <;> fun_prop

private theorem formula (b : Bool) (z v : Plane) :
    fderiv ℝ (model b) z v =
      (v.1,(if b then z.2 else 0)*v.1 + J b z*v.2) ∧
    fderiv ℝ (J b) z v = (if b then v.1 else 0) + H b z*v.2 := by
  unfold model J H
  have X := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := z)
  have Y := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := z)
  cases b
  · have A := X.prodMk (Y.mul Y)
    have B := (hasFDerivAt_const (𝕜 := ℝ) (2 : ℝ) z).mul Y
    simp only [Bool.false_eq_true,ite_false,pow_two]
    convert And.intro (congrArg (fun L : Plane →L[ℝ] Plane => L v) A.fderiv)
      (congrArg (fun L : Plane →L[ℝ] ℝ => L v) B.fderiv) using 2 <;> first | rfl | (simp; done) | (simp; ring)
  · have A := X.prodMk ((X.mul Y).add ((Y.mul Y).mul Y))
    have B := X.add ((hasFDerivAt_const (𝕜 := ℝ) (3 : ℝ) z).mul (Y.mul Y))
    simp only [ite_true,pow_succ,pow_zero,one_mul]
    convert And.intro (congrArg (fun L : Plane →L[ℝ] Plane => L v) A.fderiv)
      (congrArg (fun L : Plane →L[ℝ] ℝ => L v) B.fderiv) using 2 <;> first | rfl | (simp; ring)

variable {f a u : Plane → Plane} {p : Plane} {b : Bool}

private theorem inverseD (ha : ContDiffAt ℝ ∞ a p) (hu : ContDiffAt ℝ ∞ u (a p))
    (hl : ∀ᶠ x in 𝓝 p, u (a x) = x) :
    Function.Injective (fderiv ℝ a p) ∧
    ∀ v, fderiv ℝ a p (fderiv ℝ u (a p) v) = v := by
  have he : u ∘ a =ᶠ[𝓝 p] id := hl
  have hd := ((hu.differentiableAt (by simp)).hasFDerivAt.comp p
    (ha.differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq he.symm
  have h : Function.LeftInverse (fderiv ℝ u (a p)) (fderiv ℝ a p) :=
    fun x => congrArg (fun L : Plane →L[ℝ] Plane => L x) (hd.unique (hasFDerivAt_id _))
  have sur : Function.Surjective (fderiv ℝ a p) :=
    LinearMap.injective_iff_surjective (f := (fderiv ℝ a p).toLinearMap) |>.mp h.injective
  exact ⟨h.injective,h.rightInverse_of_surjective sur⟩

private theorem changeD {q : Plane} (ha : LocalChange a p q) :
    ∃ u : Plane → Plane, SmoothNear u q ∧ u q = p ∧
      (∀ᶠ y in 𝓝 q, a (u y) = y) ∧
      ∀ᶠ x in 𝓝 p, u (a x) = x ∧ ContDiffAt ℝ ∞ a x ∧
        Function.Injective (fderiv ℝ a x) ∧
        ∀ v, fderiv ℝ a x (fderiv ℝ u (a x) v) = v := by
  obtain ⟨rfl,hs,u,hu,hl,hr⟩ := ha
  refine ⟨u,hu,hl.self_of_nhds,hr,?_⟩
  filter_upwards [hs,hl.eventually_nhds,hs.self_of_nhds.continuousAt.tendsto.eventually hu]
    with x hx hy hz
  exact ⟨hy.self_of_nhds,hx,inverseD hx hz hy⟩

private structure Info (f a u : Plane → Plane) (r : Plane → ℝ) (b : Bool) (x : Plane) : Prop where
  left : u (a x) = x
  inj : Function.Injective (fderiv ℝ a x)
  inv : ∀ v, fderiv ℝ a x (fderiv ℝ u (a x) v) = v
  nz : r x ≠ 0
  eq : jac f x = r x * J b (a x)
  ker : ∀ v, fderiv ℝ f x v = 0 ↔ (fderiv ℝ a x v).1 = 0 ∧
    J b (a x) * (fderiv ℝ a x v).2 = 0
  dj : J b (a x) = 0 → ∀ v, fderiv ℝ (jac f) x v =
    r x * fderiv ℝ (J b) (a x) (fderiv ℝ a x v)

private theorem chart (hf : SmoothNear f p) (h : RightLeft f p (model b) 0) :
    ∃ (a u : Plane → Plane) (r : Plane → ℝ), a p = 0 ∧ u 0 = p ∧
      SmoothNear u 0 ∧ SmoothNear r p ∧ (∀ᶠ z in 𝓝 (0 : Plane), a (u z) = z) ∧
      ∀ᶠ x in 𝓝 p, Info f a u r b x := by
  obtain ⟨a,d,ha,hd,he⟩ := h
  obtain ⟨u,hu,hu0,hr,ha'⟩ := changeD ha
  obtain ⟨_,_,_,_,hd'⟩ := changeD hd
  let r := fun x => jac a x / jac d (f x)
  have base := ha'.and (hf.and (hf.self_of_nhds.continuousAt.tendsto.eventually hd'))
  have sr : SmoothNear r p := by
    filter_upwards [base] with x hx
    exact (smoothJ hx.1.2.1).div ((smoothJ hx.2.2.2.1).comp x hx.2.1)
      (unitArea _ hx.2.2.2.2.1)
  refine ⟨a,u,r,ha.1,hu0,hu,sr,hr,?_⟩
  have chain : ∀ᶠ x in 𝓝 p, (fderiv ℝ d (f x)).comp (fderiv ℝ f x) =
      (fderiv ℝ (model b) (a x)).comp (fderiv ℝ a x) := by
    filter_upwards [base,he.eventually_nhds] with x hx hxx
    exact (((hx.2.2.2.1.differentiableAt (by simp)).hasFDerivAt.comp x
      (hx.2.1.differentiableAt (by simp)).hasFDerivAt).unique
      ((((modelSmooth b).differentiable (by simp) (a x)).hasFDerivAt.comp x
        (hx.1.2.1.differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq hxx))
  have eq : jac f =ᶠ[𝓝 p] r * (J b ∘ a) := by
    filter_upwards [base,chain] with x hx hc
    have ht := congrArg area hc
    rw [mult,mult,show area (fderiv ℝ (model b) (a x)) = J b (a x) by
      simp [area,(formula b (a x) _).1]] at ht
    have hn := unitArea _ hx.2.2.2.2.1
    change jac f x = jac a x / jac d (f x) * J b (a x)
    unfold jac
    rw [div_mul_eq_mul_div, eq_div_iff hn, mul_comm, ht, mul_comm]
  filter_upwards [base,chain,eq.eventually_nhds,sr] with x hx hc heq hs
  refine ⟨hx.1.1,hx.1.2.2.1,hx.1.2.2.2,div_ne_zero (unitArea _ hx.1.2.2.1)
    (unitArea _ hx.2.2.2.2.1),heq.self_of_nhds,?_,?_⟩
  · intro v
    rw [← hx.2.2.2.2.1.eq_iff, map_zero, ← ContinuousLinearMap.comp_apply, hc,
      ContinuousLinearMap.comp_apply, (formula _ _ _).1, Prod.ext_iff]
    simp only [Prod.fst_zero,Prod.snd_zero]
    exact and_congr_right fun h0 => by simp [h0]
  · intro hz v
    have hj := ((jSmooth b).differentiable (by simp) (a x)).hasFDerivAt.comp x
      (hx.1.2.1.differentiableAt (by simp)).hasFDerivAt
    rw [((hs.differentiableAt (by simp)).hasFDerivAt.mul hj |>.congr_of_eventuallyEq heq).fderiv]
    simp [hz]

variable {r : Plane → ℝ}

private theorem Info.locus (i : Info f a u r b p) :
    RankOne f p ↔ J b (a p) = 0 := by
  constructor
  · rintro ⟨_,v,hv,h⟩
    obtain ⟨hx,hy⟩ := (i.ker v).mp h
    exact (mul_eq_zero.mp hy).resolve_right fun h0 => hv
      (i.inj (by rw [map_zero]; exact Prod.ext hx h0))
  · intro hz
    refine ⟨?_, fderiv ℝ u (a p) (0,1), ?_, (i.ker _).mpr (by simp [i.inv,hz])⟩
    · intro h
      have he := ((i.ker (fderiv ℝ u (a p) (1,0))).mp (by simp [h])).1
      simp [i.inv] at he
    · intro h
      have he := i.inv (0,1)
      simp [h] at he
      exact zero_ne_one (α := ℝ) (congrArg Prod.snd he)

private theorem Info.test (i : Info f a u r b p) (hp : RankOne f p)
    {v : Plane} (hv : v ≠ 0) (hk : fderiv ℝ f p v = 0) :
    fderiv ℝ (jac f) p v = 0 ↔ H b (a p) = 0 := by
  have hx := ((i.ker v).mp hk).1
  have hy : (fderiv ℝ a p v).2 ≠ 0 :=
    fun h0 => hv (i.inj (by rw [map_zero]; exact Prod.ext hx h0))
  rw [i.dj (i.locus.mp hp), (formula _ _ _).2]
  simp [hx,i.nz,hy]

private theorem Info.regular (i : Info f a u r b p) (hp : RankOne f p) :
    fderiv ℝ (jac f) p ≠ 0 := by
  intro h
  have e := i.dj (i.locus.mp hp) (fderiv ℝ u (a p) (if b then (1,0) else (0,1)))
  rw [h,i.inv,(formula _ _ _).2] at e
  cases b <;> simp [H,i.nz] at e
  exact i.nz e.symm

private theorem cuspData (hf : SmoothNear f p) (hc : IsCusp f p) :
    RankOne f p ∧ Simple f p ∧
    ∃ v : Plane, v ∈ LocusTangent f p ∧ v ≠ 0 ∧ fderiv ℝ f p v = 0 := by
  obtain ⟨a,u,r,ha,hu,su,sr,hr,hi⟩ := chart (b := true) hf hc
  have i := hi.self_of_nhds
  have hp := i.locus.mpr (by simp [ha,J])
  let z : ℝ → Plane := fun t => (-3*t^2,t)
  have z0 : z 0 = 0 := by simp [z]
  have sz : ContDiff ℝ ∞ z := by unfold z; fun_prop
  have dz : HasDerivAt z (0,1) 0 := by
    have Y := hasDerivAt_id' (0 : ℝ)
    have X := (hasDerivAt_const (0 : ℝ) (-3 : ℝ)).mul (Y.mul Y)
    simpa [z,pow_two] using (X.hasFDerivAt.prodMk Y.hasFDerivAt).hasDerivAt
  let c := u ∘ z
  let K := fun t => fderiv ℝ u (z t) (0,1)
  have c0 : c 0 = p := by simp [c,z0,hu]
  have uz : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ ∞ u (z t) ∧ a (u (z t)) = z t :=
    dz.continuousAt.tendsto.eventually (by rw [z0]; exact su.and hr)
  have sc : SmoothNear c 0 := uz.mono fun t ht => ht.1.comp t sz.contDiffAt
  have sk : SmoothNear K 0 := uz.mono fun t ht =>
    ((ht.1.fderiv_right (m := ∞) (by simp)).comp t sz.contDiffAt).clm_apply contDiffAt_const
  have dc : HasDerivAt c (K 0) 0 :=
    (uz.self_of_nhds.1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 dz
  have tc := dc.continuousAt.tendsto
  rw [c0] at tc
  have aux : ∀ᶠ t in 𝓝 (0 : ℝ), (RankOne f (c t) ∧ K t ≠ 0 ∧
      fderiv ℝ f (c t) (K t) = 0) ∧
      fderiv ℝ (jac f) (c t) (K t) = r (c t) * (6*t) := by
    filter_upwards [uz,tc.eventually hi] with t ht it
    have ac : a (c t) = z t := ht.2
    have j0 : J true (a (c t)) = 0 := by rw [ac]; simp [J,z]
    have ak : fderiv ℝ a (c t) (K t) = (0,1) := by
      simpa only [ac,K] using it.inv (0,1)
    refine ⟨⟨it.locus.mpr j0,fun h => ?_,(it.ker _).mpr (by simp [ak,j0])⟩,?_⟩
    · simp [h] at ak
      exact zero_ne_one (α := ℝ) (congrArg Prod.snd ak)
    · rw [it.dj j0,ak,(formula _ _ _).2,ac]
      simp [H,z]
  have h := aux.self_of_nhds.1
  have hk : fderiv ℝ f p (K 0) = 0 := c0 ▸ h.2.2
  refine ⟨hp,⟨c,K,c0,sc,by rw [dc.deriv]; exact h.2.1,sk,aux.mono (fun _ ht => ht.1),
    (i.test hp h.2.1 hk).mpr (by simp [ha,H]),r p * 6,mul_ne_zero i.nz (by norm_num),?_⟩,
    K 0,Submodule.subset_span ⟨c,c0,sc,dc,aux.mono (fun _ ht => ht.1.1)⟩,h.2.1,hk⟩
  have ds : DifferentiableAt ℝ (r ∘ c) 0 :=
    (show DifferentiableAt ℝ r (c 0) by rw [c0]; exact sr.self_of_nhds.differentiableAt (by simp)).comp 0 dc.differentiableAt
  have de := ds.hasDerivAt.mul ((hasDerivAt_id' (0 : ℝ)).const_mul (6 : ℝ))
  apply HasDerivAt.congr_of_eventuallyEq _ (show (fun t => fderiv ℝ (jac f) (c t) (K t))
    =ᶠ[𝓝 (0 : ℝ)] (fun t => r (c t) * (6*t)) from aux.mono fun _ ht => ht.2)
  simpa [Function.comp_def,c0] using! de

private theorem tangent (hf : SmoothNear f p)
    (hl : ∀ᶠ x in 𝓝 p, RankOne f x ↔ jac f x = 0) :
    LocusTangent f p ≤ LinearMap.ker (fderiv ℝ (jac f) p).toLinearMap := by
  apply Submodule.span_le.mpr
  rintro v ⟨c,rfl,_,hd,hc⟩
  have he : jac f ∘ c =ᶠ[𝓝 (0 : ℝ)] fun _ => 0 := by
    filter_upwards [hc,hd.continuousAt.tendsto.eventually hl] with t ht hh
    exact hh.mp ht
  have hj := ((smoothJ hf.self_of_nhds).differentiableAt (by simp)).hasFDerivAt
  exact ((hj.comp_hasDerivAt 0 hd).congr_of_eventuallyEq he.symm).unique
    (hasDerivAt_const _ _)

private theorem small {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Plane →L[ℝ] E) (hn : L ≠ 0) :
    Module.finrank ℝ (LinearMap.ker L.toLinearMap) ≤ 1 := by
  have h : LinearMap.ker L.toLinearMap < ⊤ :=
    lt_top_iff_ne_top.mpr fun e => hn (ContinuousLinearMap.ext fun v =>
      LinearMap.mem_ker.mp (show v ∈ LinearMap.ker L.toLinearMap by rw [e]; trivial))
  have hh := Submodule.finrank_lt_finrank_of_lt h
  simp [Plane,Module.finrank_prod] at hh
  omega

private theorem positive {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (S : Submodule ℝ V) {v : V} (hv : v ≠ 0) (hm : v ∈ S) :
    0 < Module.finrank ℝ S := by
  exact Nat.pos_of_ne_zero fun h => hv (Submodule.mem_bot ℝ |>.mp
    (Submodule.finrank_eq_zero.mp h ▸ hm : v ∈ (⊥ : Submodule ℝ V)))

private theorem firstDim (hp : RankOne f p) : (KernelDimensions f p).1 = 1 := by
  obtain ⟨hn,v,hv,hk⟩ := hp
  exact le_antisymm (small _ hn) (positive _ hv (LinearMap.mem_ker.mpr hk))

private theorem secondCusp (hf : SmoothNear f p) (hc : IsCusp f p)
    (hl : ∀ᶠ x in 𝓝 p, RankOne f x ↔ jac f x = 0)
    (hj : fderiv ℝ (jac f) p ≠ 0) : (KernelDimensions f p).2 = 1 := by
  obtain ⟨_,_,v,hm,hv,hk⟩ := cuspData hf hc
  let w : LocusTangent f p := ⟨v,hm⟩
  have hw : w ≠ 0 := fun e => hv (congrArg Subtype.val e)
  let D := (fderiv ℝ f p).toLinearMap.domRestrict (LocusTangent f p)
  exact le_antisymm (D.ker.finrank_le.trans ((Submodule.finrank_mono (tangent hf hl)).trans
    (small _ hj))) (positive D.ker hw (LinearMap.mem_ker.mpr hk))

private theorem zeroKernel (hs : Simple f p) :
    ∃ v : Plane, v ≠ 0 ∧ fderiv ℝ f p v = 0 ∧ fderiv ℝ (jac f) p v = 0 := by
  obtain ⟨c,K,rfl,_,_,_,h,hz,_⟩ := hs
  exact ⟨K 0,h.self_of_nhds.2.1,h.self_of_nhds.2.2,hz⟩

private theorem foldTest (hf : SmoothNear f p) (h : IsFold f p) :
    RankOne f p ∧ ∀ v : Plane, v ≠ 0 → fderiv ℝ f p v = 0 →
      fderiv ℝ (jac f) p v ≠ 0 := by
  obtain ⟨a,u,r,ha,_,_,_,_,hi⟩ := chart (b := false) hf h
  have i := hi.self_of_nhds
  have hp := i.locus.mpr (by simp [J,ha])
  exact ⟨hp,fun _ hv hk => mt (i.test hp hv hk).mp (by simp [H])⟩

private theorem cuspZero (hf : SmoothNear f p) (h : IsCusp f p) :
    jac f p = 0 ∧ ∀ v : Plane, v ≠ 0 → fderiv ℝ f p v = 0 →
      fderiv ℝ (jac f) p v = 0 := by
  obtain ⟨a,u,r,ha,_,_,_,_,hi⟩ := chart (b := true) hf h
  have i := hi.self_of_nhds
  have hp := i.locus.mpr (by simp [J,ha])
  exact ⟨by rw [i.eq,i.locus.mp hp,mul_zero],
    fun _ hv hk => (i.test hp hv hk).mpr (by simp [H,ha])⟩

private theorem isolated (hf : SmoothNear f p) (hg : Good f p) :
    ∀ᶠ x in 𝓝 p, IsCusp f x → x = p := by
  rcases hg with h | h
  · have hn : jac f p ≠ 0 := unitArea _ h
    filter_upwards [hf.eventually_nhds,
      (smoothJ hf.self_of_nhds).continuousAt.eventually_ne hn] with x hx hy
    exact fun hc => (hy (cuspZero hx hc).1).elim
  obtain ⟨b,hb⟩ : ∃ b, RightLeft f p (model b) 0 :=
    h.elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
  obtain ⟨a,u,r,_,hu,_,_,_,hi⟩ := chart hf hb
  filter_upwards [hf.eventually_nhds,hi] with x hx i
  intro hc
  obtain ⟨hp,hs,_⟩ := cuspData hx hc
  obtain ⟨v,hv,hk,hz⟩ := zeroKernel hs
  have h1 := i.locus.mp hp
  have h2 := (i.test hp hv hk).mp hz
  suffices a x = 0 by rw [← i.left,this,hu]
  cases b
  · simp [H] at h2
  · simp [H] at h2
    simp [J,h2] at h1
    exact Prod.ext h1 h2

open private completeRow from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DGerms

theorem localResult : localType := by
  intro f p hf hg
  have he : (IsFold f p ∨ IsCusp f p) ↔ RankOne f p := by
    constructor
    · exact Or.rec (fun h => (foldTest hf h).1) (fun h => (cuspData hf h).1)
    · rintro ⟨_,v,hv,hk⟩
      exact hg.resolve_left fun hi => hv (hi (by rw [hk,map_zero]))
  refine ⟨isolated hf hg,he,?_⟩
  intro hp
  have h := he.mpr hp
  obtain ⟨b,hb⟩ : ∃ b, RightLeft f p (model b) 0 :=
    h.elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
  obtain ⟨a,u,r,_,_,_,_,_,hi⟩ := chart hf hb
  have hl : ∀ᶠ x in 𝓝 p, RankOne f x ↔ jac f x = 0 := by
    filter_upwards [hi] with x i
    rw [i.locus,i.eq,mul_eq_zero,or_iff_right i.nz]
  have hj := hi.self_of_nhds.regular hp
  refine ⟨hf.mono (fun _ hx => smoothJ hx),hj,hl,?_,⟨fun hc => (cuspData hf hc).2.1,?_⟩,
    ?_,?_,fun hc => Prod.ext (firstDim hp) (secondCusp hf hc hl hj)⟩
  · obtain ⟨L,A,hA⟩ := completeRow _ hj
    let e := fun x => (jac f x,L x - L p)
    have se : SmoothNear e p := hf.mono fun x hx =>
      (smoothJ hx).prodMk (L.contDiff.contDiffAt.sub contDiffAt_const)
    have de : HasFDerivAt e A.toContinuousLinearMap p := by
      rw [hA]
      exact ((smoothJ hf.self_of_nhds).differentiableAt (by simp)).hasFDerivAt.prodMk
        (L.hasFDerivAt.sub_const _)
    have he := localChange_of_deriv se de
    rw [show e p = 0 by simp [e,hl.self_of_nhds.mp hp]] at he
    exact ⟨e,he,fun _ => rfl⟩
  · intro hs
    obtain ⟨v,hv,hk,hz⟩ := zeroKernel hs
    exact h.resolve_left fun h0 => (foldTest hf h0).2 v hv hk hz
  · intro v hv hk
    exact ⟨fun h0 => (foldTest hf h0).2 v hv hk,
      fun hn => h.resolve_right fun hc => hn ((cuspZero hf hc).2 v hv hk)⟩
  · intro h0
    refine Prod.ext (firstDim hp) (Submodule.finrank_eq_zero.mpr (LinearMap.ker_eq_bot'.mpr ?_))
    intro v hv
    apply Subtype.ext
    by_contra hn
    exact (foldTest hf h0).2 v.val hn hv (LinearMap.mem_ker.mp (tangent hf hl v.property))

theorem globalResult : globalType := by
  intro X _ C h
  have iso (x : X) : ∀ᶠ y in 𝓝 x, y ∈ C → y = x := by
    obtain ⟨a,f,ha,hf,hg,he⟩ := h x
    filter_upwards [he,ha.tendsto.eventually (isolated hf hg)] with y hy hy'
    exact fun hc => hy.1 (hy' (hy.2.mp hc))
  have cl : IsClosed C := by
    apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    filter_upwards [iso x] with y hy
    exact fun hc => hx (hy hc ▸ hc)
  refine ⟨cl,fun x _ => iso x,?_⟩
  intro hX
  have hd : IsDiscrete C := by
    apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
    intro x hx
    obtain ⟨U,hU,ho,hm⟩ := mem_nhds_iff.mp (iso x)
    refine ⟨U,ho,Set.ext fun y => ⟨fun hy => hU hy.1 hy.2,?_⟩⟩
    rintro rfl
    exact ⟨hm,hx⟩
  let := isDiscrete_iff_discreteTopology.mp hd
  let := isCompact_iff_compactSpace.mp cl.isCompact
  exact Set.finite_coe_iff.mp (finite_of_compact_of_discrete : Finite C)

end
end JointTopology.SurfaceGerm.SurfaceCurve
