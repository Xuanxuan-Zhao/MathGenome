import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.ChartQuotient
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.DirectionSeparation
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.SpaceCharts
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.DimensionDrop
import Mathlib.Topology.MetricSpace.HausdorffDimension

import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.RankPieces
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.SectionTopology
noncomputable section
open Filter Topology TopologicalSpace Set Module Metric
namespace FourVolumes.AN05.Directions
variable {d m n q e : ℕ}

/-- A vertical tangent vector to a normalized incidence chart goes into
the kernel in T. The normalized vector itself is outside this image. -/
lemma incidenceDimension (T : Submodule ℂ (Cn m)) (L : Cn m →ₗ[ℂ] Cn n)
    (G H : Cn d →ₗ[ℂ] Cn m) (v : Cn m) (j : Fin m)
    (hv : v ∈ T) (lv : L v = 0) (hj : v j = 1)
    (hT : finrank ℂ T ≤ e)
    (rank : finrank ℂ G.range ≤ finrank ℂ (T.map L))
    (vert : ∀ w, G w = 0 → H w ∈ T ∧ L (H w) = 0 ∧ H w j = 0)
    (imm : ∀ w, G w = 0 → H w = 0 → w = 0) : d < e := by
  let B : G.ker →ₗ[ℂ] T := (H.domRestrict G.ker).codRestrict T
    (fun w => (vert w w.property).1)
  have inj : Function.Injective B := by
    refine LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr ?_)
    intro w hw
    exact Subtype.ext (imm _ w.property (congrArg Subtype.val (LinearMap.mem_ker.mp hw)))
  have lt : B.range < (L.domRestrict T).ker := by
    constructor
    · rintro _ ⟨w,rfl⟩
      exact (vert w w.property).2.1
    · intro sub
      obtain ⟨w,hw⟩ := sub (show (⟨v,hv⟩ : T) ∈ (L.domRestrict T).ker from lv)
      have eq : H w = v := congrArg Subtype.val hw
      have h := (vert w w.property).2.2
      rw [eq,hj] at h
      exact one_ne_zero h
  have less := Submodule.finrank_lt_finrank_of_lt lt
  rw [LinearMap.finrank_range_of_inj inj] at less
  have a := (L.domRestrict T).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict] at a
  have b := G.finrank_range_add_finrank_ker
  rw [show finrank ℂ (Cn d) = d by simp [Cn]] at b
  omega

/-- When one global coordinate detects a normalized direction with value
one, varying its coefficient translates the entire evaluation by a constant. -/
lemma residualShift {Y : Type} [TopologicalSpace Y] {U : Set (Cn d)}
    (o : IsOpen U) (lt : d < q) (E : Y → Cn d → Cn q)
    (joint : Continuous (fun p : Y × U => E p.1 p.2))
    (diff : ∀ y, DifferentiableOn ℂ (E y) U)
    (shift : ∀ y, ∃ t : Cn q → Y, ContinuousAt t 0 ∧ t 0 = y ∧
      ∀ a z, z ∈ U → E (t a) z = E y z + a) :
    ∀ᶠ y in residual Y, ∀ z ∈ U, E y z ≠ 0 := by
  have den : Dense {y | ∀ z ∈ U, E y z ≠ 0} := by
    intro y
    rw [mem_closure_iff_nhds]
    intro V hV
    obtain ⟨t,ct,ty,et⟩ := shift y
    have bd : dimH U < finrank ℝ (Cn q) := by
      apply lt_of_le_of_lt (dimH_mono (subset_univ U))
      rw [Real.dimH_univ_eq_finrank, Nat.cast_lt]
      simp only [Cn, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]
      exact Nat.mul_lt_mul_of_pos_right lt Module.finrank_pos
    have hd := ((diff y).neg.restrictScalars ℝ).dense_compl_image_of_dimH_lt_finrank bd
    rw [← ty] at hV
    obtain ⟨a,ha,ht⟩ := hd.inter_nhds_nonempty (ct.preimage_mem_nhds hV)
    refine ⟨t a,ht,?_⟩
    intro z hz he
    rw [et a z hz] at he
    exact ha ⟨z,hz,(eq_neg_of_add_eq_zero_right he).symm⟩
  let : LocallyCompactSpace U := o.locallyCompactSpace
  obtain ⟨K,hK,cov⟩ := isSigmaCompact_iff_sigmaCompactSpace.mpr
    (inferInstance : SigmaCompactSpace U)
  have aux : ∀ᶠ y in residual Y, ∀ i, ∀ z ∈ K i, E y z ≠ 0 := by
    apply eventually_countable_forall.mpr
    intro i
    have sub : K i ⊆ U := cov ▸ subset_iUnion K i
    let : CompactSpace (K i) := isCompact_iff_compactSpace.mp (hK i)
    have cont : Continuous (fun p : Y × K i => E p.1 p.2) :=
      joint.comp (continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk (fun p => sub p.2.property)))
    have cl := isClosedMap_fst_of_compactSpace _ (isClosed_eq cont (continuous_const (y := 0)))
    have op : IsOpen {y | ∀ z ∈ K i, E y z ≠ 0} := by
      convert cl.isOpen_compl using 1
      ext y
      simp [Set.mem_image, Subtype.exists]
    apply residual_of_dense_open op
    apply Dense.mono _ den
    intro y hy z hz
    exact hy z (sub hz)
  filter_upwards [aux] with y hy z hz
  rw [← cov] at hz
  obtain ⟨i,hi⟩ := mem_iUnion.mp hz
  exact hy i z hi

/-- In constant-rank coordinates for f, g is locally constant on the
central fiber whenever the possible g-values on that fiber are discrete. -/
lemma fiberKernel (cr : Expected.holomorphicConstantRank)
    {U : Set (Cn d)} {a : Cn d} {f : Cn d → Cn n} {g : Cn d → Cn m}
    (hf : HolomorphicMapOn f U) (ha : a ∈ U)
    (df : DifferentiableAt ℂ f a) (dg : DifferentiableAt ℂ g a)
    (rank : ∀ x ∈ U, finrank ℂ (fderiv ℂ f x).range ≤ finrank ℂ (fderiv ℂ f a).range)
    (isol : ∀ᶠ x in 𝓝 a, f x = f a → g x = g a) :
    (fderiv ℂ f a).ker ≤ (fderiv ℂ g a).ker := by
  obtain ⟨p,q,V,ε,k,h,he,ov,av,_,_,dk,_,_,lk,_,_,_,graph⟩ :=
    cr hf ha rfl rank
  let F := fun x => (p (f x),q x)
  let G := fun x => (p (f a),q x)
  have e : k (F a) = a := lk av
  have dK := dk.differentiableAt (x := F a)
    ((isOpen_ball.prod isOpen_ball).mem_nhds ⟨mem_ball_self he,mem_ball_self he⟩)
  have dF := (p.hasFDerivAt.comp a df.hasFDerivAt).prodMk (q.hasFDerivAt (x := a))
  have dG := (hasFDerivAt_const (𝕜 := ℂ) (p (f a)) a).prodMk (q.hasFDerivAt (x := a))
  have dH : DifferentiableAt ℂ g (k (F a)) := e.symm ▸ dg
  have d := dH.hasFDerivAt.comp (F a) dK.hasFDerivAt
  have E₁ : g =ᶠ[𝓝 a] (g ∘ k) ∘ F := by
    filter_upwards [ov.mem_nhds av] with x hx
    exact congrArg g (lk hx).symm
  have E₂ : (fun _ => g a) =ᶠ[𝓝 a] (g ∘ k) ∘ G := by
    have tend : Tendsto (k ∘ G) (𝓝 a) (𝓝 a) := by
      have t : ContinuousAt (k ∘ G) a := dK.continuousAt.comp (f := G) dG.continuousAt
      simpa only [show (k ∘ G) a = a from e] using t.tendsto
    filter_upwards [tend.eventually isol, q.continuous.continuousAt
      (ball_mem_nhds (q a) he)] with x hx hq
    apply Eq.symm
    apply hx
    exact (graph _ (mem_ball_self he) _ hq).trans
      ((graph _ (mem_ball_self he) _ (mem_ball_self he)).symm.trans (congrArg f e))
  have A := ((d.comp a dF).congr_of_eventuallyEq E₁).unique dg.hasFDerivAt
  have B := ((d.comp (f := G) a dG).congr_of_eventuallyEq E₂).unique
    (hasFDerivAt_const (𝕜 := ℂ) (g a) a)
  intro w hw
  change fderiv ℂ f a w = 0 at hw
  change fderiv ℂ g a w = 0
  rw [← A]
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    zero_apply,hw,map_zero] using DFunLike.congr_fun B w


lemma verticalConstraint {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {a : Cn d} {g h : Cn d → Cn m} {L : Cn m → Cn m →L[ℂ] E}
    (dg : DifferentiableAt ℂ g a) (dh : DifferentiableAt ℂ h a)
    (dl : DifferentiableAt ℂ L (g a))
    (eq : ∀ᶠ x in 𝓝 a, L (g x) (h x) = 0)
    (w : Cn d) (hw : fderiv ℂ g a w = 0) :
    L (g a) (fderiv ℂ h a w) = 0 := by
  have A := (dl.hasFDerivAt.comp a dg.hasFDerivAt).clm_apply dh.hasFDerivAt
  have B := (A.congr_of_eventuallyEq (show (fun _ => (0 : E)) =ᶠ[𝓝 a]
    (fun x => L (g x) (h x)) from eq.mono fun _ t => t.symm)).unique
    (hasFDerivAt_const (𝕜 := ℂ) (0 : E) a)
  simpa [hw] using DFunLike.congr_fun B w

lemma baseRank {a : Cn d} {g : Cn d → Cn m} {f : Cn m → Cn n}
    (T : Submodule ℂ (Cn m)) (dg : DifferentiableAt ℂ g a)
    (df : DifferentiableAt ℂ f (g a))
    (ran : (fderiv ℂ g a).range ≤ T)
    (ker : (fderiv ℂ (f ∘ g) a).ker ≤ (fderiv ℂ g a).ker) :
    finrank ℂ (fderiv ℂ g a).range ≤ finrank ℂ (T.map (fderiv ℂ f (g a)).toLinearMap) := by
  have le : (fderiv ℂ (f ∘ g) a).range ≤ T.map (fderiv ℂ f (g a)).toLinearMap := by
    rw [fderiv_comp a df dg]
    rintro _ ⟨w,rfl⟩
    exact ⟨_,ran (LinearMap.mem_range_self _ w),rfl⟩
  apply le_trans _ (Submodule.finrank_mono le)
  have h := Submodule.finrank_mono ker
  have G := (fderiv ℂ g a).toLinearMap.finrank_range_add_finrank_ker
  have F := (fderiv ℂ (f ∘ g) a).toLinearMap.finrank_range_add_finrank_ker
  change finrank ℂ (fderiv ℂ g a).range + finrank ℂ (fderiv ℂ g a).ker = _ at G
  change finrank ℂ (fderiv ℂ (f ∘ g) a).range + finrank ℂ (fderiv ℂ (f ∘ g) a).ker = _ at F
  omega

lemma derivativeOfConstant {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {a : Cn d} {g : Cn d → Cn m} {f : Cn m → E} {c : E}
    (dg : DifferentiableAt ℂ g a) (df : DifferentiableAt ℂ f (g a))
    (eq : ∀ᶠ x in 𝓝 a, f (g x) = c) (w : Cn d) :
    fderiv ℂ f (g a) (fderiv ℂ g a w) = 0 := by
  have h := ((df.hasFDerivAt.comp a dg.hasFDerivAt).congr_of_eventuallyEq
    (show (fun _ => c) =ᶠ[𝓝 a] f ∘ g from eq.mono fun _ t => t.symm)).unique
    (hasFDerivAt_const (𝕜 := ℂ) c a)
  exact DFunLike.congr_fun h w


variable {X : TopCat.{0}} {A : ComplexSpace X}

/-- The full direction locus can be stratified directly, using the base
projection and its composite with F as the two rank tests. -/
lemma chartEstimate (cr : Expected.holomorphicConstantRank)
    (C : AnalyticChart A.toLocalComplexSheaf m) (x : C.domain)
    (j : Fin m) (bound : cotangentBound A e)
    {U : Set (Cn d)} {a : Cn d} (ha : a ∈ U)
    {g h : Cn d → Cn m} {f : Cn m → Cn n}
    (gx : C.coord x = g a)
    (dg : DifferentiableAt ℂ g a) (dh : DifferentiableAt ℂ h a)
    (df : DifferentiableAt ℂ f (g a))
    (d2f : DifferentiableAt ℂ (fderiv ℂ f) (g a))
    (de : ∀ i, DifferentiableAt ℂ (C.eqn i) (g a))
    (d2e : ∀ i, DifferentiableAt ℂ (fderiv ℂ (C.eqn i)) (g a))
    (eqs : ∀ᶠ z in 𝓝 a, h z j = 1 ∧ fderiv ℂ f (g z) (h z) = 0 ∧
      ∀ i, C.eqn i (g z) = 0 ∧ fderiv ℂ (C.eqn i) (g z) (h z) = 0)
    (hf : HolomorphicMapOn (f ∘ g) U)
    (hr : ∀ z ∈ U, finrank ℂ (fderiv ℂ (f ∘ g) z).range ≤
      finrank ℂ (fderiv ℂ (f ∘ g) a).range)
    (isol : ∀ᶠ z in 𝓝 a, f (g z) = f (g a) → g z = g a)
    (p : Cn m × Cn m → Cn d) (dp : DifferentiableAt ℂ p (g a,h a))
    (inv : ∀ᶠ z in 𝓝 a, p (g z,h z) = z) :
    d < e ∧ finrank ℂ (fderiv ℂ g a).range ≤
      finrank ℂ ((tangent A C x).map (fderiv ℂ f (g a)).toLinearMap) := by
  have mem (v : Cn m) (hv : ∀ i, fderiv ℂ (C.eqn i) (g a) v = 0) :
      v ∈ tangent A C x := by
    apply (Submodule.mem_iInf _).mpr
    intro i
    change fderiv ℂ (C.eqn i) (C.coord x) v = 0
    rw [gx]
    exact hv i
  have ran : (fderiv ℂ g a).range ≤ tangent A C x := by
    rintro _ ⟨w,rfl⟩
    exact mem _ fun i => derivativeOfConstant dg (de i)
      (eqs.mono fun _ t => (t.2.2 i).1) w
  have rk := baseRank _ dg df ran (fiberKernel cr hf ha (df.comp a dg) dg hr isol)
  refine ⟨?_,rk⟩
  have t := eqs.self_of_nhds
  apply incidenceDimension (tangent A C x) (fderiv ℂ f (g a)).toLinearMap
    (fderiv ℂ g a).toLinearMap (fderiv ℂ h a).toLinearMap (h a) j
    (mem _ fun i => (t.2.2 i).2) t.2.1 t.1 (bound _ C x) rk
  · intro w hw
    refine ⟨mem _ fun i => verticalConstraint dg dh (d2e i)
      (eqs.mono fun _ s => (s.2.2 i).2) w hw,
      verticalConstraint dg dh d2f (eqs.mono fun _ s => s.2.1) w hw,?_⟩
    let l : Cn m →L[ℂ] ℂ := ContinuousLinearMap.proj j
    have dz := derivativeOfConstant dh (l.differentiableAt) (eqs.mono fun _ s => s.1) w
    rw [l.hasFDerivAt.fderiv] at dz
    exact dz
  · intro w hw kw
    have idd := ((dp.hasFDerivAt.comp a (dg.hasFDerivAt.prodMk dh.hasFDerivAt)).congr_of_eventuallyEq
      (show id =ᶠ[𝓝 a] p ∘ (fun z => (g z,h z)) from inv.mono fun _ s => s.symm)).unique
      (hasFDerivAt_id (𝕜 := ℂ) a)
    change fderiv ℂ g a w = 0 at hw
    change fderiv ℂ h a w = 0 at kw
    have ev := DFunLike.congr_fun idd w
    change fderiv ℂ p (g a,h a) (fderiv ℂ g a w,fderiv ℂ h a w) = w at ev
    rw [hw,kw,show ((0,0) : Cn m × Cn m) = 0 from rfl,map_zero] at ev
    exact ev.symm

lemma zeroBound (h : cotangentBound A 0) (F : Fin n → GlobalHolomorphic A) :
    (∀ H : Fin q → GlobalHolomorphic A, detects A F H) ∧
    ∀ m (C : AnalyticChart A.toLocalComplexSheaf m) (j : Fin m), slice A C F j = ∅ := by
  have bot (m) (C : AnalyticChart A.toLocalComplexSheaf m) (x : C.domain) :
      tangent A C x = ⊥ := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero (h m C x))
  constructor
  · intro H m C x v hv _ _
    rwa [bot,Submodule.mem_bot] at hv
  · intro m C j
    apply Set.eq_empty_of_forall_notMem
    rintro p ⟨x,_,hj,hv,_⟩
    rw [bot,Submodule.mem_bot] at hv
    simp [hv] at hj


lemma isolateBase (C : AnalyticChart A.toLocalComplexSheaf m)
    (F : Fin n → GlobalHolomorphic A) (disc : discreteFibers A F)
    {a : Cn d} {g : Cn d → Cn m} {f : Cn m → Cn n}
    (cg : ContinuousAt g a)
    (rep : ∀ᶠ z in 𝓝 a, ∃ x : C.domain, C.coord x = g z ∧
      ∀ i, globalValue A (F i) x.val = f (g z) i) :
    ∀ᶠ z in 𝓝 a, f (g z) = f (g a) → g z = g a := by
  have ds := ((disc (f (g a))).preimage continuous_subtype_val.continuousOn
    (Subtype.val_injective (p := fun x => x ∈ C.domain))).image C.embedding.isInducing
  obtain ⟨x,hx,vx⟩ := rep.self_of_nhds
  obtain ⟨V,ov,eq⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp ds (g a) ⟨x,vx,hx⟩
  have av : g a ∈ V := (show g a ∈ V ∩ _ from eq.symm ▸ mem_singleton _).1
  filter_upwards [rep,cg (ov.mem_nhds av)] with z hz vz h
  obtain ⟨y,hy,vy⟩ := hz
  apply mem_singleton_iff.mp
  rw [← eq]
  exact ⟨vz,y,fun i => (vy i).trans (congrFun h i),hy⟩

def avoids (C : AnalyticChart A.toLocalComplexSheaf m)
    (P : Set (Cn m × Cn m)) (H : Fin q → GlobalHolomorphic A) : Prop :=
  ∀ x : C.domain, ∀ v, (C.coord x,v) ∈ P → ¬killed A C x H v

lemma detectInChart (C : AnalyticChart A.toLocalComplexSheaf m)
    (F : Fin n → GlobalHolomorphic A) (H : Fin q → GlobalHolomorphic A)
    (ok : ∀ j, avoids C (slice A C F j) H) (x : C.domain)
    (v : Cn m) (hv : v ∈ tangent A C x) (kf : killed A C x F v)
    (kh : killed A C x H v) : v = 0 := by
  ext j
  by_contra h
  have scale {r : ℕ} {R : Fin r → GlobalHolomorphic A} (k : killed A C x R v) :
      killed A C x R ((v j)⁻¹ • v) := by
    intro i g hg
    rw [map_smul,k i g hg,smul_zero]
  exact ok j x _ ⟨x,rfl,inv_mul_cancel₀ h,(tangent A C x).smul_mem _ hv,scale kf⟩ (scale kh)

/-- Assemble the open dense conditions for a fixed ambient chart. -/
lemma residualInChart (C : AnalyticChart A.toLocalComplexSheaf m)
    (F : Fin n → GlobalHolomorphic A)
    (cover : ∀ j, ∃ S : Set (Set (Cn m × Cn m)), S.Countable ∧
      ⋃₀ S = slice A C F j ∧ ∀ P ∈ S, piece A C F e P)
    (localAvoid : letI := globalTopology A
                  ∀ j P, P ⊆ slice A C F j → piece A C F e P →
                    ∀ᶠ H : Fin q → GlobalHolomorphic A in residual _, avoids C P H) :
    letI := globalTopology A
    ∀ᶠ H : Fin q → GlobalHolomorphic A in residual _, ∀ x : C.domain,
      ∀ v ∈ tangent A C x, killed A C x F v → killed A C x H v → v = 0 := by
  let := globalTopology A
  have aux : ∀ᶠ H : Fin q → GlobalHolomorphic A in residual _,
      ∀ j, avoids C (slice A C F j) H := by
    apply eventually_countable_forall.mpr
    intro j
    obtain ⟨S,cs,un,ps⟩ := cover j
    have all : ∀ᶠ H : Fin q → GlobalHolomorphic A in residual _, ∀ P ∈ S, avoids C P H :=
      (eventually_countable_ball cs).mpr fun P hp =>
        localAvoid j P ((subset_sUnion_of_mem hp).trans_eq un) (ps P hp)
    filter_upwards [all] with H hh x v hv
    rw [← un] at hv
    obtain ⟨P,hp,hv⟩ := hv
    exact hh P hp x v hv
  exact aux.mono fun H h => detectInChart C F H h


lemma liftDiff {C : AnalyticChart A.toLocalComplexSheaf m} {x : C.domain}
    {s : GlobalHolomorphic A} {f : Cn m → ℂ} (hf : liftAt A C x s f) :
    DifferentiableAt ℂ f (C.coord x) := by
  obtain ⟨⟨_,g,⟨U,o,h,H⟩,rfl⟩,eq,_⟩ := hf
  exact ((powerDifferentiable H).differentiableAt (o.mem_nhds h)).congr_of_eventuallyEq
    (Germ.coe_eq.mp eq.symm)

/-- Vanishing of the first jet in direction v is preserved under
multiplication by arbitrary coefficients, so the whole ideal vanishes. -/
lemma idealJet (C : AnalyticChart A.toLocalComplexSheaf m) (x : C.domain)
    {v : Cn m} (hv : v ∈ tangent A C x)
    (u : germRing (C.coord x)) (hu : C.proj x u = 0) :
    ∃ f : Cn m → ℂ, u.val = (f : Germ (𝓝 (C.coord x)) ℂ) ∧
      DifferentiableAt ℂ f (C.coord x) ∧ f (C.coord x) = 0 ∧
      fderiv ℂ f (C.coord x) v = 0 := by
  rw [C.kernel] at hu
  induction hu using Submodule.span_induction with
  | mem g h =>
    obtain ⟨i,rfl⟩ := h
    have hcoord : C.coord x ∈ Set.range C.coord := mem_range_self x
    rw [C.image] at hcoord
    exact ⟨C.eqn i,rfl,(powerDifferentiable (C.holo i)).differentiableAt
      (C.ambient.isOpen.mem_nhds (C.inside x)),hcoord.2 i,(Submodule.mem_iInf _).mp hv i⟩
  | zero =>
    exact ⟨fun _ => 0,rfl,differentiableAt_const _,rfl,by simp⟩
  | add g l _ _ ih il =>
    obtain ⟨f,hf,df,vf,ef⟩ := ih
    obtain ⟨b,hb,db,vb,eb⟩ := il
    refine ⟨f+b,?_,df.add db,by simp [vf,vb],?_⟩
    · change g.val + l.val = _
      rw [hf,hb]
      rfl
    · rw [fderiv_add df db]
      simp [ef,eb]
  | smul g l _ ih =>
    rcases g with ⟨_,f,⟨U,o,h,H⟩,rfl⟩
    have df := (powerDifferentiable H).differentiableAt (o.mem_nhds h)
    obtain ⟨b,hb,db,vb,eb⟩ := ih
    refine ⟨f*b,?_,df.mul db,by simp [vb],?_⟩
    · change (f : Germ (𝓝 (C.coord x)) ℂ) * l.val = _
      rw [hb]
      rfl
    · rw [fderiv_mul df db]
      simp [vb,eb]

lemma liftDerivative {C : AnalyticChart A.toLocalComplexSheaf m} {x : C.domain}
    {s : GlobalHolomorphic A} {f g : Cn m → ℂ}
    (hf : liftAt A C x s f) (hg : liftAt A C x s g)
    {v : Cn m} (hv : v ∈ tangent A C x) :
    fderiv ℂ f (C.coord x) v = fderiv ℂ g (C.coord x) v := by
  have df := liftDiff hf
  have dg := liftDiff hg
  obtain ⟨u,hu,pu⟩ := hf
  obtain ⟨b,hb,pb⟩ := hg
  obtain ⟨l,hl,_,_,el⟩ := idealJet C x hv (u-b) (by rw [map_sub,pu,pb,sub_self])
  change u.val - b.val = _ at hl
  rw [hu,hb] at hl
  have e : f - g =ᶠ[𝓝 (C.coord x)] l := Germ.coe_eq.mp hl
  rw [← e.fderiv_eq, fderiv_sub df dg] at el
  exact sub_eq_zero.mp el


lemma localTuple (C : AnalyticChart A.toLocalComplexSheaf m) (x : C.domain)
    (F : Fin n → GlobalHolomorphic A) :
    ∃ (f : Cn m → Cn n) (U : Set (Cn m)), C.coord x ∈ U ∧ U ⊆ C.ambient ∧
      HolomorphicMapOn f U ∧ ∀ y : C.domain, C.coord y ∈ U →
        ∀ i, liftAt A C y (F i) (fun z => f z i) := by
  have one (i) : ∃ f : Cn m → ℂ, (∀ᶠ z in 𝓝 (C.coord x), DifferentiableAt ℂ f z) ∧
      ∀ᶠ y in 𝓝 x, liftAt A C y (F i) f := by
    obtain ⟨V,f,d,L,_,_,p,t⟩ := SpaceCharts.sectionExtension C x ⊤ trivial (F i)
    obtain ⟨a,_⟩ := t ⟨x.val,p⟩
    refine ⟨f,(V.isOpen.eventually_mem a).mono fun _ u =>
      (powerDifferentiable d).differentiableAt (V.isOpen.mem_nhds u),?_⟩
    filter_upwards [continuous_subtype_val.continuousAt.eventually (L.isOpen.eventually_mem p)]
      with y hy
    obtain ⟨b,k⟩ := t ⟨y.val,hy⟩
    exact ⟨ambientGerm f V.isOpen d _ b,rfl,k.symm⟩
  choose f df lf using one
  have ev := eventually_all.mpr lf
  rw [C.embedding.toIsInducing.nhds_eq_comap, eventually_comap] at ev
  obtain ⟨U,sub,o,h⟩ := _root_.mem_nhds_iff.mp
    ((C.ambient.isOpen.eventually_mem (C.inside x)).and ((eventually_all.mpr df).and ev))
  refine ⟨fun z i => f i z,U,h,fun _ hz => (sub hz).1,(holomorphicMapIff o).mpr ?_,
    fun y hy => (sub hy).2.2 y rfl⟩
  exact fun z hz => (differentiableAt_pi.mpr (sub hz).2.1).differentiableWithinAt

lemma globalResidue (C : AnalyticChart A.toLocalComplexSheaf m) (x : C.domain)
    {s : GlobalHolomorphic A} {f : Cn m → ℂ} (lift : liftAt A C x s f) :
    globalValue A s x.val = f (C.coord x) := by
  have char {k} (B : AnalyticChart A.toLocalComplexSheaf k) (y : B.domain)
      (u : germRing (B.coord y)) (hu : B.proj y u = globalGerm A s y.val) (c : ℂ) :
      germValue _ u = c ↔ ¬ IsUnit (globalGerm A s y.val -
        globalGerm A (A.scalar ⊤ c) y.val) := by
    obtain ⟨v,_,p,h,nv,_⟩ := (SpaceCharts.chartAlgebra B y).2
    have sc : globalGerm A (A.scalar ⊤ c) y.val =
        TopCat.Presheaf.germ A.ring.obj B.domain y.val y.property (A.scalar B.domain c) := by
      let i := CategoryTheory.homOfLE (show B.domain ≤ ⊤ from le_top)
      unfold globalGerm
      rw [← TopCat.Presheaf.germ_res_apply A.ring.obj i y.val y.property,A.natural]
    rw [← nv, map_sub,sc,h,← hu,p,sub_eq_zero]
  obtain ⟨u,hu,pu⟩ := lift
  let h := (A.cover x.val).choose_spec
  let y : h.choose.domain := ⟨x.val,h.choose_spec⟩
  have ex := h.choose.onto y (globalGerm A s x.val)
  apply (char h.choose y _ ex.choose_spec _).mpr
  apply (char C x u pu _).mp
  change Germ.valueRingHom u.val = _
  rw [hu]
  rfl


lemma diffScalarJac {a : Cn m} {U : Set (Cn m)} {f : Cn m → ℂ}
    (hf : HolomorphicOn f U) (ha : a ∈ U) :
    DifferentiableAt ℂ (fderiv ℂ f) a := by
  obtain ⟨r,_,c,hc⟩ := hf a ha
  have hs := Power.base hc
  have hn : polydisc a r ∈ 𝓝 a := by
    unfold polydisc
    simp only [ofPred_forall]
    exact Filter.iInter_mem.mpr fun j =>
      (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simpa using r.property j)
  let D := fun x => ∑ j, coordinateDeriv j f x •
    (ContinuousLinearMap.proj j : Cn m →L[ℂ] ℂ)
  have dd : DifferentiableAt ℂ D a := by
    exact DifferentiableAt.fun_sum fun j _ =>
      ((powerDifferentiable (hs.step j).holo).differentiableAt hn).smul
        (differentiableAt_const _)
  apply dd.congr_of_eventuallyEq
  filter_upwards [hn] with x hx
  have hd := (hs.df hx).1
  apply ContinuousLinearMap.coe_injective
  apply (Pi.basisFun ℂ (Fin m)).ext
  intro j
  simp [D, Pi.single_apply, Power.coord hd,hd.fderiv]

lemma diffJac {a : Cn m} {U : Set (Cn m)} {f : Cn m → Cn n}
    (hf : HolomorphicMapOn f U) (ha : a ∈ U) :
    DifferentiableAt ℂ (fderiv ℂ f) a := by
  let L : (Fin n → Cn m →L[ℂ] ℂ) →ₗ[ℂ] (Cn m →L[ℂ] Cn n) :=
    { toFun := fun b => ContinuousLinearMap.pi b
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have dd := L.toContinuousLinearMap.differentiableAt.comp a
    (differentiableAt_pi.mpr fun i => diffScalarJac (hf.2 i) ha)
  apply dd.congr_of_eventuallyEq
  filter_upwards [hf.1.mem_nhds ha] with z hz
  exact fderiv_pi (fun i => (powerDifferentiable (hf.2 i)).differentiableAt (hf.1.mem_nhds hz))

lemma killedIff {C : AnalyticChart A.toLocalComplexSheaf m} {x : C.domain}
    {F : Fin n → GlobalHolomorphic A} {f : Cn m → Cn n} {v : Cn m}
    (hv : v ∈ tangent A C x)
    (lift : ∀ i, liftAt A C x (F i) (fun y => f y i)) :
    killed A C x F v ↔ fderiv ℂ f (C.coord x) v = 0 := by
  have df := fderiv_pi (fun i => liftDiff (lift i))
  change fderiv ℂ f (C.coord x) = _ at df
  rw [df]
  constructor
  · exact fun h => funext fun i => h i _ (lift i)
  · intro h i g hg
    exact (liftDerivative hg (lift i) hv).trans (congrFun h i)

end FourVolumes.AN05.Directions
noncomputable section
open Filter Topology TopologicalSpace Set Module Metric
namespace FourVolumes.AN05.Directions
variable {d m n q e : ℕ} {X : TopCat.{0}} {A : ComplexSpace X}
variable (C : AnalyticChart A.toLocalComplexSheaf m)
    (F : Fin n → GlobalHolomorphic A) (j : Fin m)
    (E : Cn (m+m) ≃L[ℂ] Cn m × Cn m)
    {U : Set (Cn m)} {f : Cn m → Cn n}

def constraints (f : Cn m → Cn n) (p : Cn m × Cn m) : Prop :=
  p.2 j = 1 ∧ fderiv ℂ f p.1 p.2 = 0 ∧
    ∀ i, C.eqn i p.1 = 0 ∧ fderiv ℂ (C.eqn i) p.1 p.2 = 0

lemma sliceIff (sub : U ⊆ C.ambient)
    (lift : ∀ y : C.domain, C.coord y ∈ U → ∀ i, liftAt A C y (F i) (fun z => f z i))
    (p : Cn m × Cn m) (hp : p.1 ∈ U) :
    p ∈ slice A C F j ↔ constraints C j f p := by
  rcases p with ⟨a,v⟩
  change a ∈ U at hp
  constructor
  · rintro ⟨x,hx,hj,hv,hk⟩
    change C.coord x = a at hx
    subst a
    have hc : C.coord x ∈ Set.range C.coord := mem_range_self x
    rw [C.image] at hc
    exact ⟨hj,(killedIff hv (lift x hp)).mp hk,
      fun i => ⟨hc.2 i,(Submodule.mem_iInf _).mp hv i⟩⟩
  · rintro ⟨hj,hk,hc⟩
    obtain ⟨x,rfl⟩ := (show a ∈ Set.range C.coord by
      rw [C.image]; exact ⟨sub hp,fun i => (hc i).1⟩)
    have hv : v ∈ tangent A C x := (Submodule.mem_iInf _).mpr fun i => (hc i).2
    exact ⟨x,rfl,hj,hv,(killedIff hv (lift x hp)).mpr hk⟩

def cut (E : Cn (m+m) ≃L[ℂ] Cn m × Cn m) (U : Set (Cn m)) :=
  {z | (E z).1 ∈ U}

lemma analyticSlice (sub : U ⊆ C.ambient) (hf : HolomorphicMapOn f U)
    (lift : ∀ y : C.domain, C.coord y ∈ U → ∀ i, liftAt A C y (F i) (fun z => f z i)) :
    IsAnalyticSubset (cut E U) (cut E U ∩ E ⁻¹' slice A C F j) := by
  let b := fun z => (E z).1
  let v := fun z => (E z).2
  have db : Differentiable ℂ b := E.differentiable.fst
  have dv : Differentiable ℂ v := E.differentiable.snd
  have o : IsOpen (cut E U) := hf.1.preimage db.continuous
  let I := Unit ⊕ Fin n ⊕ Fin C.count ⊕ Fin C.count
  let eqs : I → Cn (m+m) → ℂ := Sum.elim (fun _ z => v z j - 1)
    (Sum.elim (fun i z => fderiv ℂ f (b z) (v z) i)
    (Sum.elim (fun i z => C.eqn i (b z)) (fun i z => fderiv ℂ (C.eqn i) (b z) (v z))))
  let t := (Fintype.equivFin I).symm
  refine ⟨o,inter_subset_left,fun a ha => ⟨_,o,ha,Subset.rfl,_,eqs ∘ t,?_,?_⟩⟩
  · intro k
    apply (holomorphicIff o).mpr
    intro z hz
    change b z ∈ U at hz
    apply DifferentiableAt.differentiableWithinAt
    change DifferentiableAt ℂ (eqs (t k)) z
    rcases t k with _ | i | i | i
    · exact ((differentiableAt_apply j (v z)).comp z (dv z)).sub_const _
    · exact differentiableAt_pi.mp (((diffJac hf hz).comp z (db z)).clm_apply (dv z)) i
    · exact ((powerDifferentiable (C.holo i)).differentiableAt
        (C.ambient.isOpen.mem_nhds (sub hz))).comp z (db z)
    · exact ((diffScalarJac (C.holo i) (sub hz)).comp z (db z)).clm_apply (dv z)
  · intro z hz
    rw [mem_inter_iff, and_iff_right hz,mem_preimage,sliceIff C F j sub lift _ hz]
    change _ ↔ ∀ i, eqs (t i) z = 0
    rw [← t.surjective.forall (p := fun i => eqs i z = 0)]
    simp only [I,eqs,Sum.forall,Sum.elim_inl,Sum.elim_inr,forall_const,sub_eq_zero,
      constraints,Pi.zero_apply,funext_iff,b,v,forall_and]

def pairTests (f : Cn m → Cn n) : RankTests (m+m) where
  t := 2
  m := Fin.cases m (fun _ => n)
  f := Fin.cases (fun z => (E z).1) (fun _ z => f (E z).1)
  s := 0
  rows := Fin.elim0
  cols := Fin.elim0
  mat := fun i => Fin.elim0 i

lemma pairHolo (hf : HolomorphicMapOn f U) : (pairTests E f).Holo (cut E U) := by
  have db : Differentiable ℂ (fun z => (E z).1) := E.differentiable.fst
  have o : IsOpen (cut E U) := hf.1.preimage db.continuous
  refine ⟨fun i => (holomorphicMapIff o).mpr ?_,fun i => Fin.elim0 i⟩
  change Fin 2 at i
  induction i using Fin.cases with
  | zero => exact db.differentiableOn
  | succ i => exact ((holomorphicMapIff hf.1).mp hf).comp db.differentiableOn (fun _ h => h)


lemma liftRange (x : C.domain) (f b : Cn m → Cn n)
    (lf : ∀ i, liftAt A C x (F i) (fun z => f z i))
    (lb : ∀ i, liftAt A C x (F i) (fun z => b z i)) :
    (tangent A C x).map (fderiv ℂ f (C.coord x)).toLinearMap ≤
    (tangent A C x).map (fderiv ℂ b (C.coord x)).toLinearMap := by
  rintro _ ⟨v,hv,rfl⟩
  refine ⟨v,hv,?_⟩
  change fderiv ℂ b _ v = fderiv ℂ f _ v
  have db := fderiv_pi (fun i => liftDiff (lb i))
  have df := fderiv_pi (fun i => liftDiff (lf i))
  change fderiv ℂ b _ = _ at db
  change fderiv ℂ f _ = _ at df
  rw [db,df]
  exact funext fun i => liftDerivative (lb i) (lf i) hv

set_option maxHeartbeats 1000000 in
lemma transferPiece (disc : discreteFibers A F) (bd : cotangentBound A e)
    (sub : U ⊆ C.ambient) (hf : HolomorphicMapOn f U)
    (lift : ∀ y : C.domain, C.coord y ∈ U → ∀ i, liftAt A C y (F i) (fun z => f z i))
    {P : Set (Cn (m+m))} (ne : P.Nonempty)
    (inc : P ⊆ cut E U ∩ E ⁻¹' slice A C F j)
    (hp : RankPiece (pairTests E f) P) : piece A C F e (E '' P) := by
  obtain ⟨lc,d,V,b,W,p,hb,im,pw,ph,inv,test,_⟩ := hp
  let g := fun z => (E (b z)).1
  let h := fun z => (E (b z)).2
  have mb {z} (hz : z ∈ V) : b z ∈ P := im ▸ mem_image_of_mem b hz
  have gu {z} (hz : z ∈ V) : g z ∈ U := (inc (mb hz)).1
  have sl {z} (hz : z ∈ V) : (g z,h z) ∈ slice A C F j := (inc (mb hz)).2
  have db := E.differentiable.comp_differentiableOn ((holomorphicMapIff hb.1).mp hb)
  have dg : DifferentiableOn ℂ g V := db.fst
  have dh : DifferentiableOn ℂ h V := db.snd
  have df := (holomorphicMapIff hf.1).mp hf
  have comp := (holomorphicMapIff hb.1).mpr (df.comp dg (fun _ hz => gu hz))
  obtain ⟨r,hr⟩ := test (0 : Fin 2)
  obtain ⟨s,hs⟩ := test (1 : Fin 2)
  change ∀ z ∈ V, finrank ℂ (fderiv ℂ g z).range = r at hr
  change ∀ z ∈ V, finrank ℂ (fderiv ℂ (f ∘ g) z).range = s at hs
  let p' := p ∘ E.symm
  have dp (y) (hy : y ∈ E '' P) : DifferentiableAt ℂ p' y := by
    obtain ⟨z,hz,rfl⟩ := hy
    apply DifferentiableAt.comp _ _ E.symm.differentiableAt
    rw [E.symm_apply_apply]
    exact ((holomorphicMapIff ph.1).mp ph).differentiableAt (ph.1.mem_nhds (pw hz))
  have li : LeftInvOn p' (fun z => (g z,h z)) V := by
    intro z hz
    change p (E.symm (E (b z))) = z
    rw [E.symm_apply_apply,inv hz]
  have est (a) (ha : a ∈ V) (x : C.domain) (hx : C.coord x = g a) :
      d < e ∧ r ≤ finrank ℂ ((tangent A C x).map (fderiv ℂ f (g a)).toLinearMap) := by
    have ev := hb.1.eventually_mem ha
    rw [← hr a ha]
    refine chartEstimate holomorphicConstantRank C x j bd ha hx
      (dg.differentiableAt ev) (dh.differentiableAt ev (x := a))
      (df.differentiableAt (hf.1.mem_nhds (gu ha))) (diffJac hf (gu ha))
      (fun i => (powerDifferentiable (C.holo i)).differentiableAt
        (C.ambient.isOpen.mem_nhds (sub (gu ha)))) (fun i => diffScalarJac (C.holo i) (sub (gu ha)))
      ?_ comp (fun z hz => le_of_eq ((hs _ hz).trans (hs _ ha).symm)) ?_
      p' (dp _ (mem_image_of_mem E (mb ha))) (ev.mono fun _ hz => li hz)
    · exact ev.mono fun z hz => (sliceIff C F j sub lift (g z,h z) (gu hz)).mp (sl hz)
    · apply isolateBase C F disc (dg.differentiableAt ev).continuousAt
      filter_upwards [ev] with z hz
      obtain ⟨y,hy,_⟩ := sl hz
      change C.coord y = g z at hy
      have uy : C.coord y ∈ U := hy.symm ▸ gu hz
      exact ⟨y,hy,fun i => (globalResidue C y (lift y uy i)).trans (by rw [hy])⟩
  obtain ⟨_,a,ha,_⟩ := (show (b '' V).Nonempty by rwa [im])
  obtain ⟨x,hx,_⟩ := sl ha
  refine ⟨lc.image E.toHomeomorph.isInducing (by rw [E.surjective.range_eq]; exact isOpen_univ.isLocallyClosed),
    d,r,V,g,h,(est a ha x hx).1,(holomorphicMapIff hb.1).mpr dg,
    (holomorphicMapIff hb.1).mpr dh,?_,⟨p',li,dp⟩,?_⟩
  · rw [← im,image_image]
  intro z hz
  refine ⟨hr z hz,?_⟩
  intro y hy l hl
  apply (est z hz y hy).2.trans
  apply Submodule.finrank_mono
  rw [← hy]
  exact liftRange C F y f l (lift y (by rw [hy]; exact gu hz)) hl

theorem _root_.FourVolumes.AN05.directionCharts_conditional
    (rank : Expected.rankPieces) : Expected.directionCharts := by
  intro X A n e F stein _ disc bd m C j
  let : SecondCountableTopology X := stein.1
  let E : Cn (m+m) ≃L[ℂ] Cn m × Cn m := ContinuousLinearEquiv.ofFinrankEq
    (by simp [Cn,finrank_prod])
  choose f U mem sub hf lift using fun x : C.domain => localTuple C x F
  obtain ⟨D,cd,cov⟩ := isLindelof_univ.elim_countable_subcover
    (fun x : C.domain => C.coord ⁻¹' U x)
    (fun x => (hf x).1.preimage C.embedding.continuous)
    (fun y _ => mem_iUnion.mpr ⟨y,mem y⟩)
  choose S cs un ps using fun x : C.domain =>
    rank (pairTests E (f x)) (analyticSlice C F j E (sub x) (hf x) (lift x)) (pairHolo E (hf x))
  let B := fun x => (fun P => E '' P) '' {P ∈ S x | P.Nonempty}
  have bc (x) : (B x).Countable := ((cs x).mono (sep_subset _ _)).image _
  have inc (x) (P) (hp : P ∈ S x) :
      P ⊆ cut E (U x) ∩ E ⁻¹' slice A C F j :=
    (subset_sUnion_of_mem hp).trans_eq (un x)
  refine ⟨⋃ x ∈ D, B x,cd.biUnion (fun x _ => bc x),?_,?_⟩
  · ext p
    constructor
    · rintro ⟨P,hP,hp⟩
      obtain ⟨x,_,Q,⟨hQ,_⟩,rfl⟩ := mem_iUnion₂.mp hP
      obtain ⟨z,hz,rfl⟩ := hp
      exact (inc x Q hQ hz).2
    · intro hp
      obtain ⟨y,hy,_⟩ := id hp
      obtain ⟨x,hx,hxy⟩ := mem_iUnion₂.mp (cov (mem_univ y))
      have ht : E.symm p ∈ ⋃₀ S x := by
        rw [un]
        change (E (E.symm p)).1 ∈ U x ∧ E (E.symm p) ∈ slice A C F j
        rw [E.apply_symm_apply,← hy]
        exact ⟨hxy,hp⟩
      obtain ⟨Q,hQ,hq⟩ := ht
      exact ⟨E '' Q,mem_iUnion₂.mpr ⟨x,hx,Q,⟨hQ,_,hq⟩,rfl⟩,_,hq,E.apply_symm_apply p⟩
  · intro P hP
    obtain ⟨x,_,Q,⟨hQ,ne⟩,rfl⟩ := mem_iUnion₂.mp hP
    exact transferPiece C F j E disc bd (sub x) (hf x) (lift x) ne (inc x Q hQ) (ps x Q hQ)

end FourVolumes.AN05.Directions

noncomputable section
open Filter Topology TopologicalSpace Set Module Metric CategoryTheory TopCat.Presheaf
namespace FourVolumes.AN05.Directions
open SectionTopology
variable {d m n q e : ℕ} {X : TopCat.{0}} {A : ComplexSpace X}

def coeffFn {D : Opens (Cn m)} (u : Coeff D) := u.property.choose

lemma coeffDeriv {D : Opens (Cn m)} :
    Continuous (fun p : Coeff D × D => fderiv ℂ (coeffFn p.1) p.2.val) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨u,x⟩
  let L := 𝓝 ((u,x) : Coeff D × D)
  have hx : Tendsto (fun p : Coeff D × D => p.2.val) L (𝓝 x.val) :=
    (continuous_subtype_val.comp continuous_snd).continuousAt
  have h0 (a : Coeff D) : HolomorphicOn (coeffFn a) D := a.property.choose_spec.1
  have tc := (diffScalarJac (h0 u) x.property).continuousAt.tendsto.comp hx
  have td : Tendsto (fun p : Coeff D × D =>
      fderiv ℂ (coeffFn p.1) p.2.val - fderiv ℂ (coeffFn u) p.2.val) L (𝓝 0) := by
    obtain ⟨r,hr,hD⟩ := nhds_basis_closedBall.mem_iff.mp (D.isOpen.mem_nhds x.property)
    let K := closedBall x.val r
    have hk : IsCompact (Subtype.val ⁻¹' K : Set D) := IsEmbedding.subtypeVal.isCompact_iff.mpr (by
      rw [image_preimage_eq_of_subset (by rw [Subtype.range_coe]; exact hD)]
      exact isCompact_closedBall _ _)
    have t : Tendsto (fun p : Coeff D × D => p.1.val) L (𝓝 u.val) :=
      (continuous_subtype_val.comp continuous_fst).continuousAt
    have un := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp t _ hk
    apply Metric.tendsto_nhds.mpr
    intro ε he
    have hr' : 0 < r/2 := by positivity
    filter_upwards [hx (ball_mem_nhds _ hr'), Metric.tendstoUniformlyOn_iff.mp un
      (ε*r/8) (by positivity)] with p hp hu
    have small : ball p.2.val (r/2) ⊆ K := by
      intro z hz
      change dist p.2.val x.val < r/2 at hp
      exact mem_closedBall.mpr (by linarith [dist_triangle z p.2.val x.val, mem_ball.mp hz])
    have bnd (z) (hz : z ∈ K) : ‖(coeffFn p.1 - coeffFn u) z‖ < ε*r/8 := by
      have t' := hu ⟨z,hD hz⟩ hz
      rw [dist_comm,dist_eq_norm_sub,← p.1.property.choose_spec.2,← u.property.choose_spec.2] at t'
      exact t'
    have diff (a) := powerDifferentiable (h0 a)
    have h := Complex.norm_fderiv_le_div_of_mapsTo_ball
      (((diff p.1).sub (diff u)).mono (small.trans hD)) (R₂ := ε*r/4) (by
        intro z hz
        rw [mem_closedBall,dist_eq_norm_sub]
        linarith [norm_sub_le ((coeffFn p.1 - coeffFn u) z) ((coeffFn p.1 - coeffFn u) p.2.val),
          bnd z (small hz),bnd p.2.val (small (mem_ball_self hr'))]) hr'
    rw [fderiv_sub ((diff p.1).differentiableAt (D.isOpen.mem_nhds p.2.property))
      ((diff u).differentiableAt (D.isOpen.mem_nhds p.2.property))] at h
    rw [dist_zero_right]
    exact h.trans_lt ((div_lt_iff₀ hr').mpr (by nlinarith))
  change Tendsto _ L _
  simpa [Function.comp_def] using td.add tc


variable (C : AnalyticChart A.toLocalComplexSheaf m) (D : Opens (Cn m))
    (W : Opens X) (sub : W ≤ C.domain)
    (cutW : ∀ y : C.domain, y.val ∈ W ↔ C.coord y ∈ D)

set_option backward.isDefEq.respectTransparency.types false in
lemma projectSection (u : Coeff D) :
    ∃ s : Scalars A.ring W, ∀ (g : Cn m → ℂ) (hg : HolomorphicOn g D),
      (∀ z : D, g z.val = u.val z) → ∀ x : W,
      germ A.ring.obj W x.val x.property s =
        C.proj ⟨x.val,sub x.property⟩
          (ambientGerm g D.isOpen hg _ ((cutW ⟨x.val,sub x.property⟩).mp x.property)) := by
  obtain ⟨f,hf,ef⟩ := u.property
  choose V k t hv ht using fun x : W =>
    C.sections D f hf ⟨x.val,sub x.property⟩ ((cutW ⟨x.val,sub x.property⟩).mp x.property)
  have vw (x : W) : V x ≤ W := fun z hz =>
    (cutW ⟨z,k x hz⟩).mpr (ht x ⟨z,hz⟩).choose
  have cov : W ≤ ⨆ x, V x := fun z hz => Opens.mem_iSup.mpr ⟨⟨z,hz⟩,hv _⟩
  have comp : IsCompatible A.ring.obj V t := by
    intro x y
    apply TopCat.Presheaf.section_ext A.ring
    intro z hz
    rw [germ_res_apply,germ_res_apply]
    exact (ht x ⟨z,hz.1⟩).choose_spec.trans (ht y ⟨z,hz.2⟩).choose_spec.symm
  obtain ⟨s,hs,_⟩ := TopCat.Sheaf.existsUnique_gluing A.ring V t comp
  refine ⟨A.ring.obj.map (homOfLE cov).op s,?_⟩
  intro g hg eg x
  rw [germ_res_apply,← germ_res_apply A.ring.obj (Opens.leSupr V x) x.val (hv x),hs x]
  apply (ht x ⟨x.val,hv x⟩).choose_spec.trans
  apply congrArg
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  exact (D.isOpen.eventually_mem ((cutW ⟨x.val,sub x.property⟩).mp x.property)).mono
    fun z hz => (ef ⟨z,hz⟩).trans (eg ⟨z,hz⟩).symm

lemma unitRow : generates (SheafOfModules.unit A.ring) (fun _ : Fin 1 => (1 : Scalars A.ring W)) := by
  intro V h t x hx
  refine ⟨V,le_rfl,hx,fun _ => t,?_⟩
  let a : Scalars A.ring V := t
  change (∑ _ : Fin 1, a * A.ring.obj.map (homOfLE h).op 1) = A.ring.obj.map (𝟙 V).op a
  simp

def unitPatch (disk : ∃ a r, (D : Set (Cn m)) = polydisc a r) (inside : D ≤ C.ambient)
    (sub : W ≤ C.domain) (cutW : ∀ y : C.domain, y.val ∈ W ↔ C.coord y ∈ D) :
    Patch A (SheafOfModules.unit A.ring) where
  dim := m
  e := C
  D := D
  disk := disk
  inside := inside
  W := W
  sub := sub
  cut := cutW
  q := fun u => (projectSection C D W sub cutW u).choose
  germs := fun u => (projectSection C D W sub cutW u).choose_spec
  rank := 1
  row := fun _ => (1 : Scalars A.ring W)
  gen := unitRow W


lemma repDiff {x : C.domain} {f : Cn m → ℂ} (u : germRing (C.coord x))
    (eq : u.val = (f : Germ (𝓝 (C.coord x)) ℂ)) :
    DifferentiableAt ℂ f (C.coord x) := by
  obtain ⟨g,⟨V,o,h,H⟩,e⟩ := u.property
  exact ((powerDifferentiable H).differentiableAt (o.mem_nhds h)).congr_of_eventuallyEq
    (Germ.coe_eq.mp (e.trans eq).symm)

def jet (x : C.domain) (t : analyticStalk A.ring x.val) (v : Cn m) : ℂ :=
  fderiv ℂ (C.onto x t).choose.property.choose (C.coord x) v

lemma jet_rep {x : C.domain} {v : Cn m} (hv : v ∈ tangent A C x)
    {t : analyticStalk A.ring x.val} (f : Cn m → ℂ) (b : germRing (C.coord x))
    (hb : b.val = (f : Germ (𝓝 (C.coord x)) ℂ)) (pb : C.proj x b = t) :
    jet C x t v = fderiv ℂ f (C.coord x) v := by
  let u := (C.onto x t).choose
  let g := u.property.choose
  have hu : u.val = (g : Germ (𝓝 (C.coord x)) ℂ) := u.property.choose_spec.2.symm
  have pu : C.proj x u = t := (C.onto x t).choose_spec
  obtain ⟨l,hl,_,_,el⟩ := idealJet C x hv (u-b) (by rw [map_sub,pu,pb,sub_self])
  change u.val - b.val = _ at hl
  rw [hu,hb] at hl
  have eq : g - f =ᶠ[𝓝 (C.coord x)] l := Germ.coe_eq.mp hl
  rw [← eq.fderiv_eq, fderiv_sub (repDiff C u hu) (repDiff C b hb)] at el
  exact sub_eq_zero.mp el

lemma jet_lift {x : C.domain} {v : Cn m} (hv : v ∈ tangent A C x)
    {s : GlobalHolomorphic A} {f : Cn m → ℂ} (h : liftAt A C x s f) :
    jet C x (globalGerm A s x.val) v = fderiv ℂ f (C.coord x) v := by
  obtain ⟨u,hu,pu⟩ := h
  exact jet_rep C hv f u hu pu


variable {Y : Type} [TopologicalSpace Y]

set_option maxHeartbeats 800000 in
lemma patchContinuous (chart : chartType) (coh : coherent (SheafOfModules.unit A.ring))
    (disk : ∃ a r, (D : Set (Cn m)) = polydisc a r) (inside : D ≤ C.ambient)
    (sub : W ≤ C.domain) (cutW : ∀ y : C.domain, y.val ∈ W ↔ C.coord y ∈ D)
    [LocallyCompactSpace Y] (x : Y → C.domain) (v : Y → Cn m)
    (cx : Continuous (C.coord ∘ x)) (cv : Continuous v)
    (hv : ∀ y, v y ∈ tangent A C (x y)) (xd : ∀ y, C.coord (x y) ∈ D) :
    letI := globalTopology A
    Continuous (fun p : GlobalHolomorphic A × Y =>
      jet C (x p.2) (globalGerm A p.1 (x p.2).val) (v p.2)) := by
  let P := unitPatch C D W disk inside sub cutW
  let T := SheafOfModules.unit A.ring
  let : TopologicalSpace (Sections T W) := P.space
  have qm : IsQuotientMap (fun a : Fin 1 → Coeff D => (show Sections T W from P.lift a)) := ⟨⟨rfl⟩,((chart A T coh).2 P).1⟩
  have xw (y) : (x y).val ∈ W := (cutW _).mpr (xd y)
  let J := fun p : Sections T W × Y =>
    jet C (x p.2) (germ A.ring.obj W (x p.2).val (xw p.2) p.1) (v p.2)
  have cj : Continuous J := by
    apply qm.continuous_lift_prod_left
    let c : (Fin 1 → Coeff D) × Y → Coeff D := fun p => p.1 0
    have cc : Continuous c := (continuous_apply 0).comp continuous_fst
    have cd : Continuous (fun y => (⟨C.coord (x y),xd y⟩ : D)) := cx.subtype_mk xd
    have cont := (coeffDeriv.comp (cc.prodMk (cd.comp continuous_snd))).clm_apply
      (cv.comp continuous_snd)
    apply cont.congr
    rintro ⟨a,y⟩
    have ha : P.lift a = P.q (a 0) := by
      change (∑ i : Fin 1, (P.q (a i)) * (1 : Scalars A.ring P.W)) = _
      simp
    change fderiv ℂ (coeffFn (a 0)) (C.coord (x y)) (v y) = J (P.lift a,y)
    rw [ha]
    exact (jet_rep C (hv y) _ _ rfl
      ((projectSection C D W sub cutW (a 0)).choose_spec _
        (a 0).property.choose_spec.1 (a 0).property.choose_spec.2 ⟨_,xw y⟩).symm).symm
  let := globalTopology A
  have res : Continuous (fun s : GlobalHolomorphic A => (show Sections T W from restrict T (show W ≤ ⊤ from le_top) s)) :=
    continuous_iInf_dom (t₁ := test A T ⊤) (i := ⟨P,le_top⟩) continuous_induced_dom
  apply (cj.comp ((res.comp continuous_fst).prodMk continuous_snd)).congr
  rintro ⟨s,y⟩
  exact congrArg (fun t => jet C (x y) t (v y))
    (germ_res_apply A.ring.obj (homOfLE (show W ≤ ⊤ from le_top)) (x y).val (xw y) s)


lemma jetContinuous (chart : chartType) (coh : coherent (SheafOfModules.unit A.ring))
    [LocallyCompactSpace Y] (x : Y → C.domain) (v : Y → Cn m)
    (cx : Continuous (C.coord ∘ x)) (cv : Continuous v)
    (hv : ∀ y, v y ∈ tangent A C (x y)) :
    letI := globalTopology A
    Continuous (fun p : GlobalHolomorphic A × Y =>
      jet C (x p.2) (globalGerm A p.1 (x p.2).val) (v p.2)) := by
  let := globalTopology A
  apply continuous_iff_continuousAt.mpr
  rintro ⟨s,y⟩
  obtain ⟨r,inside,_⟩ := ((holomorphicIff C.ambient.isOpen).mpr
    (differentiableOn_const (0 : ℂ))) _ (C.inside (x y))
  let D : Opens (Cn m) := ⟨_,SpaceCharts.discOpen (C.coord (x y)) r⟩
  let W : Opens X := ⟨Subtype.val '' (C.coord ⁻¹' (D : Set _)),
    C.domain.isOpen.isOpenMap_subtype_val _ (D.isOpen.preimage C.embedding.continuous)⟩
  have sub : W ≤ C.domain := by rintro _ ⟨a,_,rfl⟩; exact a.property
  have cutW (z : C.domain) : z.val ∈ W ↔ C.coord z ∈ D :=
    Subtype.val_injective.mem_set_image
  let V := (C.coord ∘ x) ⁻¹' (D : Set _)
  have op : IsOpen V := D.isOpen.preimage cx
  have hy : y ∈ V := by
    change ∀ i, ‖C.coord (x y) i - C.coord (x y) i‖ < r.val i
    simpa using r.property
  let : LocallyCompactSpace V := op.locallyCompactSpace
  have emb : IsOpenEmbedding (Prod.map (id : GlobalHolomorphic A → _) (Subtype.val : V → Y)) :=
    IsOpenEmbedding.id.prodMap op.isOpenEmbedding_subtypeVal
  apply (emb.continuousAt_iff (x := (s,⟨y,hy⟩))).mp
  exact (patchContinuous C D W chart coh ⟨_,r,rfl⟩ inside sub cutW
    (x ∘ Subtype.val) (v ∘ Subtype.val) (cx.comp continuous_subtype_val)
    (cv.comp continuous_subtype_val) (fun z => hv z.val) (fun z => z.property)).continuousAt

lemma jetShift (x : C.domain) {v : Cn m} (hv : v ∈ tangent A C x)
    (s u : GlobalHolomorphic A) (a : ℂ) (j : Fin m)
    (hu : liftAt A C x u (fun z => z j)) :
    jet C x (globalGerm A (s + A.scalar ⊤ a * u) x.val) v =
      jet C x (globalGerm A s x.val) v + a * v j := by
  obtain ⟨b,hb⟩ := C.onto x (globalGerm A s x.val)
  obtain ⟨f,_,ef⟩ := b.property
  obtain ⟨c,hc,pc⟩ := hu
  let k := ambientGerm (fun _ : Cn m => a) isOpen_univ
    ((holomorphicIff isOpen_univ).mpr (differentiableOn_const _)) (C.coord x) (mem_univ _)
  have pk : C.proj x k = globalGerm A (A.scalar ⊤ a) x.val := by
    rw [C.constants x a k rfl]
    unfold globalGerm
    rw [← germ_res_apply A.ring.obj (homOfLE (show C.domain ≤ ⊤ from le_top)) x.val x.property
      (A.scalar ⊤ a),A.natural]
  have eq : (b+k*c).val = ((fun z : Cn m => f z + a * z j) : Germ (𝓝 (C.coord x)) ℂ) := by
    change b.val + k.val*c.val = _
    rw [← ef,hc]
    rfl
  have sum : C.proj x (b+k*c) = globalGerm A (s + A.scalar ⊤ a * u) x.val := by
    rw [map_add,map_mul,hb,pk,pc]
    unfold globalGerm
    simp
  rw [jet_rep C hv _ _ eq sum,jet_rep C hv _ _ ef.symm hb]
  let l : Cn m →L[ℂ] ℂ := ContinuousLinearMap.proj j
  have h := (repDiff C b ef.symm).hasFDerivAt.add ((l.hasFDerivAt (x := C.coord x)).const_mul a)
  exact DFunLike.congr_fun h.fderiv v

lemma continuousShift (fr : Frechet A (SheafOfModules.unit A.ring) ⊤ (globalTopology A))
    (H : Fin q → GlobalHolomorphic A) (u : GlobalHolomorphic A) :
    letI := globalTopology A
    Continuous (fun a : Cn q => fun i => H i + A.scalar ⊤ (a i) * u) := by
  let T := Sections (SheafOfModules.unit A.ring) ⊤
  let : TopologicalSpace T := globalTopology A
  let := Module.compHom T (A.scalar ⊤)
  obtain ⟨g,sm,_⟩ := fr
  have add : IsTopologicalAddGroup T := g
  have smul : ContinuousSMul ℂ T := sm
  have ct : Continuous (fun a : Cn q => fun i => (show T from H i) + a i • (show T from u)) :=
    continuous_pi fun i => (continuous_const (y := (show T from H i))).add
      ((continuous_apply i).smul (continuous_const (y := (show T from u))))
  exact ct

def entry (H : Fin q → GlobalHolomorphic A) (x : C.domain) (v : Cn m) : Cn q :=
  fun i => jet C x (globalGerm A (H i) x.val) v

lemma entryZero (H : Fin q → GlobalHolomorphic A) (x : C.domain) (v : Cn m)
    (hv : v ∈ tangent A C x) (k : killed A C x H v) : entry C H x v = 0 := by
  ext i
  obtain ⟨b,hb⟩ := C.onto x (globalGerm A (H i) x.val)
  obtain ⟨f,_,ef⟩ := b.property
  exact (jet_rep C hv _ _ ef.symm hb).trans (k i f ⟨b,ef.symm,hb⟩)

lemma entryDiff (H : Fin q → GlobalHolomorphic A) {U : Set (Cn d)}
    {g h : Cn d → Cn m} (dg : HolomorphicMapOn g U) (dh : HolomorphicMapOn h U)
    (x : U → C.domain) (gx : ∀ z : U, C.coord (x z) = g z)
    (hv : ∀ z : U, h z ∈ tangent A C (x z))
    {b : Cn d → Cn q} (eq : ∀ z : U, b z = entry C H (x z) (h z)) :
    DifferentiableOn ℂ b U := by
  intro a ha
  let y : U := ⟨a,ha⟩
  obtain ⟨f,V,av,_,hf,lf⟩ := localTuple C (x y) H
  have da := ((holomorphicMapIff dg.1).mp dg).differentiableAt (dg.1.mem_nhds ha)
  have db := ((holomorphicMapIff dh.1).mp dh).differentiableAt (dg.1.mem_nhds ha)
  rw [gx] at av
  apply DifferentiableAt.differentiableWithinAt
  apply differentiableAt_pi.mpr
  intro i
  apply (((diffScalarJac (hf.2 i) av).comp a da).clm_apply db).congr_of_eventuallyEq
  filter_upwards [dg.1.mem_nhds ha, da.continuousAt (hf.1.mem_nhds av)] with z hz vz
  let w : U := ⟨z,hz⟩
  have k := jet_lift C (hv w) (lf (x w) (by rw [gx]; exact vz) i)
  change b w i = _
  rw [eq]
  exact k.trans (by rw [gx]; rfl)


set_option maxHeartbeats 800000 in
lemma avoidPiece (chart : chartType) (coh : coherent (SheafOfModules.unit A.ring))
    (fr : Frechet A (SheafOfModules.unit A.ring) ⊤ (globalTopology A))
    (G : GlobalChartCoordinates A C) (F : Fin n → GlobalHolomorphic A)
    (le : e ≤ q) (j : Fin m) (P : Set (Cn m × Cn m))
    (inc : P ⊆ slice A C F j) (pieceP : piece A C F e P) :
    letI := globalTopology A
    ∀ᶠ H : Fin q → GlobalHolomorphic A in residual _, avoids C P H := by
  classical
  let := globalTopology A
  obtain ⟨_,d,_,U,g,h,lt,dg,dh,im,_⟩ := pieceP
  obtain ⟨u,hu⟩ := G
  have sl (z : U) : (g z,h z) ∈ slice A C F j :=
    inc (im ▸ mem_image_of_mem (fun y => (g y,h y)) z.property)
  choose x gx hj hv _ using sl
  let b := fun H : Fin q → GlobalHolomorphic A => fun z : Cn d =>
    if hz : z ∈ U then entry C H (x ⟨z,hz⟩) (h z) else 0
  have eq (H) (z : U) : b H z = entry C H (x z) (h z) := by simp [b,z.property]
  have aux : ∀ᶠ H in residual _, ∀ z ∈ U, b H z ≠ 0 := by
    apply residualShift dg.1 (lt.trans_le le) b _ (fun H => entryDiff C H dg dh x gx hv (eq H))
    · intro H
      refine ⟨_,(continuousShift fr H (u j)).continuousAt,?_,?_⟩
      · ext i
        simp
      intro a z hz
      let w : U := ⟨z,hz⟩
      change b _ w = b H w + a
      rw [eq,eq]
      ext i
      have hd := jetShift C (x w) (hv w) (H i) (u j) (a i) j (hu (x w) j)
      rw [hj w,mul_one] at hd
      exact hd
    · let : LocallyCompactSpace U := dg.1.locallyCompactSpace
      have cx : Continuous (C.coord ∘ x) := by
        rw [show C.coord ∘ x = fun z => g z.val from funext gx]
        exact ((holomorphicMapIff dg.1).mp dg).continuousOn.domRestrict
      have cv := ((holomorphicMapIff dh.1).mp dh).continuousOn.domRestrict
      have cj := jetContinuous C chart coh x (fun z => h z) cx cv hv
      apply continuous_pi
      intro i
      apply (cj.comp (((continuous_apply i).comp continuous_fst).prodMk continuous_snd)).congr
      exact fun p => congrFun (eq p.1 p.2).symm i
  filter_upwards [aux] with H hh y v hp k
  rw [← im] at hp
  obtain ⟨z,hz,he⟩ := hp
  let w : U := ⟨z,hz⟩
  have ey : x w = y := C.embedding.injective ((gx w).trans (congrArg Prod.fst he))
  have ev : h w = v := congrArg Prod.snd he
  apply hh z hz
  change b H w = _
  rw [eq]
  rw [← ey,← ev] at k
  exact entryZero C H _ _ (hv w) k


lemma jetZero (x : C.domain) {v : Cn m} (hv : v ∈ tangent A C x) :
    jet C x 0 v = 0 := by
  rw [jet_rep C hv (fun _ => 0) 0 rfl (map_zero _)]
  simp

set_option maxHeartbeats 800000 in
lemma changeDirection (B : AnalyticChart A.toLocalComplexSheaf n)
    (x : C.domain) (hx : x.val ∈ B.domain) {v : Cn m} (hv : v ∈ tangent A C x) :
    ∃ w ∈ tangent A B ⟨x.val,hx⟩, ∀ t : analyticStalk A.ring x.val,
      jet C x t v = jet B ⟨x.val,hx⟩ t w := by
  let y : B.domain := ⟨x.val,hx⟩
  obtain ⟨V,f,a,_,hf,_,r⟩ := ChartQuotient.coordinates A C B x hx
  obtain ⟨_,eq,rep⟩ := r x a
  change f (C.coord x) = B.coord y at eq
  have df := ((holomorphicMapIff hf.1).mp hf).differentiableAt (hf.1.mem_nhds a)
  let w := fderiv ℂ f (C.coord x) v
  have aux (g : Cn n → ℂ) (b : germRing (B.coord y))
      (hb : b.val = (g : Germ (𝓝 (B.coord y)) ℂ)) :
      jet C x (B.proj y b) v = fderiv ℂ g (B.coord y) w := by
    obtain ⟨u,hu,pu⟩ := rep g b hb
    have dg := repDiff B b hb
    rw [jet_rep C hv _ _ hu pu,fderiv_comp _ (by rw [eq]; exact dg) df,
      ContinuousLinearMap.comp_apply,eq]
  have hw : w ∈ tangent A B y := by
    apply (Submodule.mem_iInf _).mpr
    intro i
    let u := ambientGerm (B.eqn i) B.ambient.isOpen (B.holo i) _ (B.inside y)
    have p : B.proj y u = 0 := (B.kernel y u).mpr (Ideal.subset_span (mem_range_self i))
    change fderiv ℂ (B.eqn i) (B.coord y) w = 0
    rw [← aux _ u rfl,p,jetZero C x hv]
  refine ⟨w,hw,?_⟩
  intro t
  obtain ⟨b,hb⟩ := B.onto y t
  obtain ⟨g,_,eg⟩ := b.property
  exact (congrArg (fun t => jet C x t v) hb.symm).trans
    ((aux g b eg.symm).trans (jet_rep B hw g b eg.symm hb).symm)

lemma jetDetects (x : C.domain) {v : Cn m} (hv : v ∈ tangent A C x)
    (h : ∀ t, jet C x t v = 0) : v = 0 := by
  ext j
  let l : Cn m →L[ℂ] ℂ := ContinuousLinearMap.proj j
  let u := ambientGerm l isOpen_univ ((holomorphicIff isOpen_univ).mpr
    l.differentiable.differentiableOn) (C.coord x) (mem_univ _)
  have eq := h (C.proj x u)
  rw [jet_rep C hv l u rfl rfl,l.hasFDerivAt.fderiv] at eq
  exact eq


lemma transportDetection (B : AnalyticChart A.toLocalComplexSheaf n)
    (x : C.domain) (hx : x.val ∈ B.domain)
    {F : Fin d → GlobalHolomorphic A} {H : Fin q → GlobalHolomorphic A}
    (good : ∀ y : B.domain, ∀ w ∈ tangent A B y,
      killed A B y F w → killed A B y H w → w = 0)
    (v : Cn m) (hv : v ∈ tangent A C x) (kf : killed A C x F v)
    (kh : killed A C x H v) : v = 0 := by
  obtain ⟨w,hw,eq⟩ := changeDirection C B x hx hv
  let y : B.domain := ⟨x.val,hx⟩
  have trans {r} (R : Fin r → GlobalHolomorphic A) (k : killed A C x R v) :
      killed A B y R w := by
    intro i g hg
    rw [← jet_lift B hw hg,← eq]
    exact congrFun (entryZero C R x v hv k) i
  have zw := good y w hw (trans F kf) (trans H kh)
  apply jetDetects C x hv
  intro t
  rw [eq,zw]
  exact map_zero _

end FourVolumes.AN05.Directions

namespace FourVolumes.AN05
open Directions SectionTopology

theorem directionSeparation_conditional (rank : Expected.rankPieces)
    (chart : SectionTopology.chartType) (matching : SectionTopology.matchingType) :
    Expected.directionSeparation := by
  intro X A n e q F stein dim disc bd le
  let : SecondCountableTopology X := stein.1
  let : TopologicalSpace (GlobalHolomorphic A) := globalTopology A
  have coh := Oka.okaSpace A
  have fr := (matching A _ coh ⊤).1
  choose m C hx gc using stein.2.2.2.2
  obtain ⟨D,cd,cov⟩ := isLindelof_univ.elim_countable_subcover
    (fun x : X => ((C x).domain : Set X)) (fun x => (C x).domain.isOpen)
    (fun y _ => mem_iUnion.mpr ⟨y,hx y⟩)
  have aux : ∀ᶠ H : Fin q → GlobalHolomorphic A in residual _, ∀ i ∈ D,
      ∀ y : (C i).domain, ∀ v ∈ tangent A (C i) y,
        killed A (C i) y F v → killed A (C i) y H v → v = 0 := by
    apply (eventually_countable_ball cd).mpr
    intro i _
    exact residualInChart (C i) F (directionCharts_conditional rank A F stein dim disc bd _ (C i))
      (avoidPiece (C i) chart coh fr (gc i) F le)
  filter_upwards [aux] with H hh k B x
  obtain ⟨i,hi,hy⟩ := mem_iUnion₂.mp (cov (mem_univ x.val))
  exact transportDetection B (C i) x hy (hh i hi)

end FourVolumes.AN05

theorem _root_.«FourVolumes».«AN05».«directionCharts» : _root_.«FourVolumes».«AN05».«Expected».«directionCharts» :=
  @_root_.«FourVolumes».«AN05».«directionCharts_conditional» (@_root_.«FourVolumes».«AN05».«rankPieces»)
theorem _root_.«FourVolumes».«AN05».«directionSeparation» : _root_.«FourVolumes».«AN05».«Expected».«directionSeparation» :=
  @_root_.«FourVolumes».«AN05».«directionSeparation_conditional» (@_root_.«FourVolumes».«AN05».«rankPieces») (@_root_.«FourVolumes».«AN05».«SectionTopology».«chart») (@_root_.«FourVolumes».«AN05».«SectionTopology».«matching»)
