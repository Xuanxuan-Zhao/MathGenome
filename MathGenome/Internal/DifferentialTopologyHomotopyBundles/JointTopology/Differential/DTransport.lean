import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Geometry.Manifold.PartitionOfUnity
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DTransport
import MathGenome.Internal.ODEDynamics.D13Unified.Ch06.CkDependence
import MathGenome.Internal.ODEDynamics.D13Unified.Ch04.CompactEscape
import Mathlib.Analysis.InnerProductSpace.Calculus

namespace JointTopology.Transport
open Set D13Unified D13Unified.Ch06.C1Dependence
open Specs.D13Unified.Ch01.AutonomousParameters Specs.D13Unified.Ch04.MaximalSolutionMap
open scoped ContDiff RealInnerProductSpace
noncomputable section
universe u v

theorem lift : liftType.{u} := by
  intro E _ _ _ T
  let h : IsCompl T Tᗮ := T.isCompl_orthogonal
  let L := T.quotientEquivOfIsCompl Tᗮ h
  refine ⟨L, fun v => ?_, fun w => L.symm_apply_apply w⟩
  have he : T.mkQ (v - T.starProjection v) = T.mkQ v := by
    rw [map_sub, (show T.mkQ (T.starProjection v) = 0 from (Submodule.Quotient.mk_eq_zero T).mpr (T.starProjection_apply_mem v)), sub_zero]
  rw [← he]
  exact congrArg Subtype.val (L.apply_symm_apply
    (⟨v - T.starProjection v, T.sub_starProjection_mem_orthogonal v⟩ : Tᗮ))

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {P : ℝ → E →L[ℝ] E} {I : Set ℝ} {e f : ℝ → E}

private theorem pairing (hc : Convex ℝ I) (hu : UniqueDiffOn ℝ I)
    (hd : ∀ t ∈ I, DifferentiableAt ℝ P t)
    (hs : ∀ t ∈ I, ∀ v w, ⟪P t v,w⟫ = ⟪v,P t w⟫)
    (he : Solves P I e) (hf : Solves P I f)
    {s t : ℝ} (ht : t ∈ I) (hs₀ : s ∈ I) : ⟪e t,f t⟫ = ⟪e s,f s⟫ := by
  have hz (r : ℝ) (hr : r ∈ I) :
      HasDerivWithinAt (fun a => ⟪e a,f a⟫) 0 I r := by
    have d := (hd r hr).hasDerivAt.hasDerivWithinAt (s := I)
    have ds (v w : E) : ⟪deriv P r v,w⟫ = ⟪v,deriv P r w⟫ := by
      have dv := d.clm_apply (hasDerivWithinAt_const r I v)
      have dw := d.clm_apply (hasDerivWithinAt_const r I w)
      have a := dv.inner ℝ (hasDerivWithinAt_const r I w)
      have b := (hasDerivWithinAt_const r I v).inner ℝ dw
      have a' := a.congr (fun y hy => (hs y hy v w).symm) (hs r hr v w).symm
      simpa using (a'.derivWithin (hu r hr)).symm.trans (b.derivWithin (hu r hr))
    have a := (he r hr).inner ℝ (hf r hr)
    unfold comm at a
    rw [inner_sub_left, inner_sub_right, ds, hs r hr, hs r hr, ds, sub_add_sub_cancel] at a
    simpa using a
  refine hc.is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
    (f := fun a => ⟪e a,f a⟫) (fun r hr => (hz r hr).differentiableWithinAt)
    (fun r hr => ?_) ht hs₀
  rw [(hz r hr).hasFDerivWithinAt.fderivWithin (hu r hr)]
  simp

theorem overlap : overlapType.{u} := by
  intro E _ _ P I J hi hj h e f he hf s hs h0 t ht
  by_cases hst : s = t
  · exact hst ▸ h0
  have sub := (hi.inter hj).uIcc_subset hs ht
  have sol : Solves P (uIcc s t) (fun r => e r - f r) := by
    intro r hr
    simp only [comm, map_sub]
    rw [sub_sub_sub_comm]
    exact
      ((he r (sub hr).1).mono (sub.trans inter_subset_left)).sub
        ((hf r (sub hr).2).mono (sub.trans inter_subset_right))
  have z := pairing (convex_Icc _ _) (uniqueDiffOn_uIcc hst)
    (fun r hr => (h r (sub hr)).1) (fun r hr => (h r (sub hr)).2)
    sol sol right_mem_uIcc left_mem_uIcc
  simpa [h0, sub_eq_zero] using z

private theorem projected (hu : UniqueDiffOn ℝ I)
    (hd : ∀ t ∈ I, DifferentiableAt ℝ P t)
    (hp : ∀ t ∈ I, ∀ v, P t (P t v) = P t v)
    (he : Solves P I e) : Solves P I (fun r => P r (e r)) := by
  intro t ht
  have d := (hd t ht).hasDerivAt.hasDerivWithinAt (s := I)
  have diff (v : E) : deriv P t (P t v) + P t (deriv P t v) = deriv P t v := by
    have dv := d.clm_apply (hasDerivWithinAt_const t I v)
    have a := (d.clm_apply dv).congr (fun y hy => (hp y hy v).symm) (hp t ht v).symm
    simpa using (a.derivWithin (hu t ht)).symm.trans (dv.derivWithin (hu t ht))
  have hz (v : E) : P t (deriv P t (P t v)) = 0 := by
    have h := diff (P t v)
    rw [hp t ht] at h
    exact add_left_cancel (h.trans (add_zero _).symm)
  have a := d.clm_apply (he t ht)
  unfold comm at *
  rw [map_sub, hz, hp t ht, zero_sub, ← sub_eq_add_neg,
    sub_eq_iff_eq_add.mpr (diff (e t)).symm] at a
  rw [hp t ht, hz, sub_zero]
  exact a

variable [FiniteDimensional ℝ E]

private theorem full (F : ODE E) (hl : F.LocallyLipschitzInState)
    (v : E) (hD : ∀ t ∈ Icc (0:ℝ) 1, ∀ w, (t,w) ∈ F.domain)
    (hn : ∀ t ∈ (maximalIntervalValue F 0 v).carrier, t ∈ Ioc (0:ℝ) 1 →
      ‖solutionValueValue F t 0 v‖ = ‖v‖) :
    Icc (0:ℝ) 1 ⊆ (maximalIntervalValue F 0 v).carrier := by
  have hs := hD 0 (left_mem_Icc.mpr zero_le_one) v
  obtain ⟨_, _, _, _, hend, _⟩ := ODE.canonical_solution F hl 0 v hs
  intro r hr
  change r ∈ (maximalDataValue F 0 v).interval.carrier
  rw [hend.2.2]
  refine ⟨hend.1.trans_le (EReal.coe_le_coe_iff.mpr hr.1), ?_⟩
  change (r : EReal) < upperEndpointValue F 0 v
  by_contra! hle
  have hbot : upperEndpointValue F 0 v ≠ ⊥ := ne_bot_of_gt hend.2.1
  lift upperEndpointValue F 0 v to ℝ using ⟨ne_top_of_lt (hle.trans_lt (EReal.coe_lt_top _)), hbot⟩ with b hb
  have hb0 : (0:ℝ) < b := EReal.coe_lt_coe_iff.mp (hb ▸ hend.2.1)
  have hb1 := (EReal.coe_le_coe_iff.mp hle).trans hr.2
  obtain ⟨τ,hτ,esc⟩ := Ch04.CompactEscape.right_escape F hl 0 v hs b hb.symm
    (Icc 0 1 ×ˢ Metric.closedBall 0 ‖v‖) (isCompact_Icc.prod (isCompact_closedBall _ _))
    (fun q hq => hD _ hq.1 _)
  obtain ⟨t,lo,hi⟩ := exists_between (max_lt hτ hb0)
  have ht := (le_max_right τ 0).trans_lt lo
  have ht1 := hi.le.trans hb1
  have htI : t ∈ (maximalIntervalValue F 0 v).carrier := by
    change t ∈ (maximalDataValue F 0 v).interval.carrier
    rw [hend.2.2]
    exact ⟨hend.1.trans (EReal.coe_lt_coe_iff.mpr ht),
      (EReal.coe_lt_coe_iff.mpr hi).trans_eq hb⟩
  exact esc t ⟨(le_max_left τ 0).trans_lt lo,hi⟩
    ⟨⟨ht.le,ht1⟩,by simpa [Metric.mem_closedBall] using (hn t htI ⟨ht,ht1⟩).le⟩

variable {X : Type v} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

private theorem integrate (D : Set X) (A : X → ℝ → E →L[ℝ] E)
    (hd : ∀ x ∈ D, ∀ t ∈ Icc (0:ℝ) 1, DifferentiableAt ℝ (A x) t)
    (hs : ∀ x ∈ D, ∀ t ∈ Icc (0:ℝ) 1, ∀ v w, ⟪A x t v,w⟫ = ⟪v,A x t w⟫)
    (Ω : Set ((ℝ × E) × X)) (ho : IsOpen Ω)
    (hD : ∀ x ∈ D, ∀ t ∈ Icc (0:ℝ) 1, ∀ w, ((t,w),x) ∈ Ω)
    (G : (ℝ × E) × X → E) (hg : ContDiffOn ℝ ∞ G Ω)
    (heq : ∀ x ∈ D, ∀ t ∈ Icc (0:ℝ) 1, ∀ w,
      G ((t,w),x) = comm (A x t) (deriv (A x) t) w) (v : E) :
    ∃ e : ℝ → X → E, (∃ V : Set (ℝ × X), IsOpen V ∧ Icc (0:ℝ) 1 ×ˢ D ⊆ V ∧
      ContDiffOn ℝ ∞ (fun q : ℝ × X => e q.1 q.2) V) ∧
      ∀ x ∈ D, e 0 x = v ∧ Solves (A x) (Icc 0 1) (fun t => e t x) := by
  let F : ParameterODE E X := ⟨Ω, ho, fun q => G q.val,
    continuousOn_iff_continuous_domRestrict.mp hg.continuousOn⟩
  have hF : ContDiffOn ℝ ∞ (field F) F.domain := by
    apply hg.congr
    intro q hq
    unfold field parameterEvalValue
    rw [dite_eq_left hq]
  have hl := F.locallyLipschitzInState_of_contDiffOn (hF.of_le (by simp))
  let e := fun (t : ℝ) (x : X) => solutionValueValue (atParameterValue F x) t 0 v
  have allx (x : X) (hx : x ∈ D) :
      Icc (0:ℝ) 1 ⊆ (maximalIntervalValue (atParameterValue F x) 0 v).carrier ∧
      e 0 x = v ∧ Solves (A x) (Icc 0 1) (fun t => e t x) := by
    let H := atParameterValue F x
    have lip := ParameterODE.LocallyLipschitzInState.atParameter F hl x
    have init := ODE.solutionValue_ivp H lip 0 v (hD x hx 0 (left_mem_Icc.mpr zero_le_one) v)
    have solve (J : Set ℝ) (hj : J ⊆ Icc 0 1)
        (hj' : J ⊆ (maximalIntervalValue H 0 v).carrier) :
        Solves (A x) J (fun t => e t x) := by
      intro t ht
      have a : HasDerivAt (fun r => e r x) (H.eval t (e t x)) t := init.1.2.2 _ (hj' ht)
      have b : H.eval t (e t x) = G ((t,e t x),x) := by
        unfold ODE.eval
        rw [dite_eq_left (show (t,e t x) ∈ H.domain from hD x hx t (hj ht) _)]
        rfl
      rw [b, heq x hx t (hj ht)] at a
      exact a.hasDerivWithinAt
    have total : Icc (0:ℝ) 1 ⊆ (maximalIntervalValue H 0 v).carrier := by
      apply full H lip v (hD x hx)
      intro t ht ht'
      have sub : Icc 0 t ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc_right ht'.2
      have sol := solve (Icc 0 t) sub
        ((maximalIntervalValue H 0 v).ordConnected.out init.2.1 ht)
      have a := pairing (convex_Icc 0 t) (uniqueDiffOn_Icc ht'.1)
        (fun r hr => hd x hx r (sub hr)) (fun r hr => hs x hx r (sub hr))
        sol sol (right_mem_Icc.mpr ht'.1.le) (left_mem_Icc.mpr ht'.1.le)
      change ⟪e t x,e t x⟫ = ⟪e 0 x,e 0 x⟫ at a
      rw [show e 0 x = v from init.2.2, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq] at a
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp a
    exact ⟨total,init.2.2,solve _ (Subset.refl _) total⟩
  obtain ⟨ho',hs'⟩ := Ch06.CkDependence.joint_smooth F hF
  let g := fun q : ℝ × X => (q.1,(((0:ℝ),v),q.2))
  have cg : ContDiff ℝ ∞ g := by unfold g; fun_prop
  refine ⟨e, ⟨g ⁻¹' parameterSolutionDomainValue F, ho'.preimage cg.continuous,
    ?_, hs'.comp cg.contDiffOn (fun _ h => h)⟩, fun x hx => (allx x hx).2⟩
  intro q hq
  exact ⟨hD _ hq.2 0 (left_mem_Icc.mpr zero_le_one) v, (allx _ hq.2).1 hq.1⟩

theorem radial : radialType.{u,v} := by
  intro E _ _ _ X _ _ _ D U hD ho sub K P hP hK k hr c hc b hb
  let r := fun (x : X) (t : ℝ) => c + t • (x-c)
  let A := fun x => P ∘ r x
  have mem (x : X) (hx : x ∈ D) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      r x t ∈ D := hD.add_smul_sub_mem hc hx ht
  have diff (x : X) (hx : x ∈ D) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt (A x) (fderiv ℝ P (r x t) (x-c)) t := by
    have dr : HasDerivAt (r x) (x-c) t := by
      simpa [r] using ((hasDerivAt_id' t).smul_const (x-c)).const_add c
    exact ((hP.contDiffAt (ho.mem_nhds (sub (mem x hx t ht)))).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt t dr
  have hd := fun x hx t ht => (diff x hx t ht).differentiableAt
  have hs (x : X) (hx : x ∈ D) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (v w : E) :
      ⟪A x t v,w⟫ = ⟪v,A x t w⟫ := by
    simp only [A,Function.comp_apply,hK _ (mem x hx t ht)]
    exact Submodule.inner_starProjection_left_eq_right _ _ _
  let R := fun q : (ℝ × E) × X => r q.2 q.1.1
  let Ω := R ⁻¹' U
  have cr : ContDiff ℝ ∞ R := by unfold R r; fun_prop
  let G := fun q : (ℝ × E) × X =>
    comm (P (R q)) (fderiv ℝ P (R q) (q.2-c)) q.1.2
  have cg : ContDiffOn ℝ ∞ G Ω := by
    have hR : MapsTo R Ω U := fun _ h => h
    have a := hP.comp cr.contDiffOn hR
    have d := ((hP.fderiv_of_isOpen ho (m := ∞) (by simp)).comp cr.contDiffOn hR).clm_apply
      (show ContDiffOn ℝ ∞ (fun q : (ℝ × E) × X => q.2-c) Ω by fun_prop)
    have y : ContDiffOn ℝ ∞ (fun q : (ℝ × E) × X => q.1.2) Ω := by fun_prop
    exact (d.clm_apply (a.clm_apply y)).sub (a.clm_apply (d.clm_apply y))
  have ivp := integrate D A hd hs Ω (ho.preimage cr.continuous)
    (fun x hx t ht _ => sub (mem x hx t ht)) G cg (by
      intro x hx t ht w
      rw [(diff x hx t ht).deriv]
      rfl)
  choose e smooth sol using fun i => ivp (b i)
  refine ⟨fun t x i => e i t x, smooth, ?_⟩
  intro x hx
  have hi (i) := (sol i x hx).1
  have he (i) := (sol i x hx).2
  refine ⟨funext hi, he, ?_⟩
  intro t ht
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have onb : Orthonormal ℝ (fun i => e i t x) := by
    rw [orthonormal_iff_ite]
    intro i j
    exact (pairing (convex_Icc _ _) uniqueDiffOn_Icc_zero_one (hd x hx) (hs x hx)
      (he i) (he j) ht h0).trans (by simpa only [hi] using
        (show ⟪e i 0 x,e j 0 x⟫ = _ by rw [hi, hi]; exact orthonormal_iff_ite.mp hb.1 i j))
  refine ⟨onb, Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr ?_) ?_⟩
  · rintro _ ⟨i,rfl⟩
    have hp (s : ℝ) (h : s ∈ Icc (0:ℝ) 1) (v : E) : A x s (A x s v) = A x s v := by
      simp only [A,Function.comp_apply,hK _ (mem x hx s h)]
      exact Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ _)
    have psol := projected uniqueDiffOn_Icc_zero_one (hd x hx) hp (he i)
    have base : A x 0 (e i 0 x) = e i 0 x := by
      have hbi : b i ∈ K c := hb.2 ▸ Submodule.subset_span (mem_range_self i)
      simpa [A,r,hi,hK _ hc] using (Submodule.starProjection_eq_self_iff.mpr hbi)
    have a := overlap (A x) _ _ ordConnected_Icc ordConnected_Icc
      (fun s h => ⟨hd x hx s h.1,hs x hx s h.1⟩) _ _ psol (he i) 0 ⟨h0,h0⟩ base
      (show t ∈ Icc (0:ℝ) 1 ∩ Icc 0 1 from ⟨ht,ht⟩)
    change A x t (e i t x) = e i t x at a
    rw [show A x t = (K (r x t)).starProjection from hK _ (mem x hx t ht)] at a
    exact Submodule.starProjection_eq_self_iff.mp a
  · change _ = Module.finrank ℝ (K (r x t))
    rw [finrank_span_eq_card onb.linearIndependent, Fintype.card_fin, hr _ (mem x hx t ht)]


open scoped Manifold Topology

private theorem glue {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (D : Set X) (f : X → Y)
    (h : ∀ x ∈ D, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧
      ∃ g : X → Y, ContDiffOn ℝ ∞ g V ∧ EqOn g f (V ∩ D)) :
    ∃ U : Set X, IsOpen U ∧ D ⊆ U ∧ ∃ g : X → Y, ContDiffOn ℝ ∞ g U ∧ EqOn g f D := by
  classical
  let U : TopologicalSpace.Opens X := ⟨{x | ∃ V : Set X, IsOpen V ∧ x ∈ V ∧
      ∃ g : X → Y, ContDiffOn ℝ ∞ g V ∧ EqOn g f (V ∩ D)}, by
    apply isOpen_iff_forall_mem_open.mpr
    rintro x ⟨V,o,hx,g,c,a⟩
    exact ⟨V,fun y hy => ⟨V,o,hy,g,c,a⟩,o,hx⟩⟩
  let t := fun x : U => {z : Y | x.val ∈ D → z = f x.val}
  have cv (x : U) : Convex ℝ (t x) := by
    by_cases hx : x.val ∈ D
    · simp [t,hx]
    · simpa [t,hx] using (convex_univ : Convex ℝ (univ : Set Y))
  let : ProperSpace X := FiniteDimensional.proper ℝ X
  let : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  obtain ⟨g,hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ,X)
    (n := ⊤) cv (by
      intro x
      obtain ⟨V,o,hx,b,c,a⟩ := x.property
      refine ⟨Subtype.val ⁻¹' V, (o.preimage continuous_subtype_val).mem_nhds hx,
        fun y => b y.val, fun y hy => ?_, fun y hy hd => a ⟨hy,hd⟩⟩
      exact (contMDiffAt_subtype_iff.mpr (c.contDiffAt (o.mem_nhds hy)).contMDiffAt).contMDiffWithinAt)
  let G : X → Y := Function.extend (Subtype.val : U → X) g 0
  have eq (x : U) : G x.val = g x := Subtype.val_injective.extend_apply _ _ _
  refine ⟨U,U.isOpen,h,G,?_,fun x hx => (eq ⟨x,h x hx⟩).trans (hg _ hx)⟩
  intro x hx
  have cg : ContMDiffAt 𝓘(ℝ,X) 𝓘(ℝ,Y) ∞ (fun y : U => G y.val) ⟨x,hx⟩ := by
    rw [funext eq]
    exact g.contMDiff _
  exact (contMDiffAt_subtype_iff.mp cg).contDiffAt.contDiffWithinAt

theorem projection : projectionType.{u,v} := by
  intro E _ _ _ X _ _ _ D K k h
  constructor
  · apply glue D (fun y => (K y).starProjection)
    intro x hx
    obtain ⟨V,o,hv,b,c,a⟩ := h x hx
    refine ⟨V,o,hv,fun y => ∑ i, InnerProductSpace.rankOne ℝ (b i y) (b i y), ?_, ?_⟩
    · apply ContDiffOn.sum
      intro i _
      exact ((InnerProductSpace.rankOne ℝ (E := E) (F := E)).contDiff.comp_contDiffOn
        (c i)).clm_apply (c i)
    · intro y hy
      obtain ⟨B,hB⟩ := a y hy
      simpa only [hB] using B.starProjection_eq_sum_rankOne.symm
  · intro x hx
    obtain ⟨V,o,hv,b,c,a⟩ := h x hx
    obtain ⟨B,_⟩ := a x ⟨hv,hx⟩
    have hr := Module.finrank_eq_card_basis B.toBasis
    rw [Fintype.card_fin] at hr
    have onb : Orthonormal ℝ (fun i => (B i).val) := by
      rw [orthonormal_iff_ite]
      exact orthonormal_iff_ite.mp B.orthonormal
    refine ⟨hr,_,onb,Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr ?_) ?_⟩
    · rintro _ ⟨i,rfl⟩
      exact (B i).property
    · rw [finrank_span_eq_card onb.linearIndependent,Fintype.card_fin,hr]

open InnerProductSpace

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ X] in
private theorem smoothGS {k : ℕ} (b : X → Fin k → E) (W : Set X)
    (c : ∀ i, ContDiffOn ℝ ∞ (fun y => b y i) W)
    (li : ∀ y ∈ W, LinearIndependent ℝ (b y)) (i : Fin k) :
    ContDiffOn ℝ ∞ (fun y => gramSchmidtNormed ℝ (b y) i) W := by
  have nz (j : Fin k) (y : X) (hy : y ∈ W) :
      gramSchmidt ℝ (b y) j ≠ 0 := gramSchmidt_ne_zero j (li y hy)
  have gs (j : Fin k) : ContDiffOn ℝ ∞ (fun y => gramSchmidt ℝ (b y) j) W := by
    induction j using WellFoundedLT.induction with
    | ind j ih =>
      simp_rw [gramSchmidt_def ℝ _ j, Submodule.starProjection_singleton, RCLike.ofReal_real_eq_id,
        id_eq]
      apply (c j).sub
      apply ContDiffOn.sum
      intro l hl
      have d := ih l (Finset.mem_Iio.mp hl)
      exact (((d.inner ℝ (c j)).div (d.norm_sq ℝ) (fun y hy =>
        pow_ne_zero _ (norm_ne_zero_iff.mpr (nz l y hy)))).smul d)
  simp only [gramSchmidtNormed, RCLike.ofReal_real_eq_id, id_eq]
  exact (((gs i).norm ℝ (nz i)).inv (fun y hy => norm_ne_zero_iff.mpr (nz i y hy))).smul (gs i)

theorem projectionOfBasis : projectionOfBasisType.{u,v} := by
  intro E _ _ _ X _ _ _ D K k h
  apply projection D K k
  intro x hx
  obtain ⟨V,o,hv,b,c,a⟩ := h x hx
  let f := fun y i => b i y
  have li (y : X) (hy : y ∈ V ∩ D) : LinearIndependent ℝ (f y) := by
    obtain ⟨B,e⟩ := a y hy
    rw [show f y = (K y).subtype ∘ B from (funext e).symm]
    exact B.linearIndependent.map' _ (Submodule.ker_subtype _)
  have cf : ContinuousAt f x := continuousAt_pi.mpr fun i =>
    ((c i).contDiffAt (o.mem_nhds hv)).continuousAt
  obtain ⟨W,sub,ow,hw⟩ := mem_nhds_iff.mp
    (Filter.inter_mem (o.mem_nhds hv) (cf.eventually (li x ⟨hv,hx⟩).eventually))
  have lw : ∀ y ∈ W, LinearIndependent ℝ (f y) := fun _ hy => (sub hy).2
  refine ⟨W,ow,hw,fun i y => gramSchmidtNormed ℝ (f y) i,
    smoothGS f W (fun i => (c i).mono (fun _ hy => (sub hy).1)) lw, ?_⟩
  intro y hy
  obtain ⟨B,e⟩ := a y ⟨(sub hy.1).1,hy.2⟩
  have mem (i : Fin k) : gramSchmidtNormed ℝ (f y) i ∈ K y := by
    have le : Submodule.span ℝ (range (gramSchmidtNormed ℝ (f y))) ≤ K y := by
      rw [span_gramSchmidtNormed_range, span_gramSchmidt]
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      change b j y ∈ K y
      exact (e j) ▸ (B j).property
    exact le (Submodule.subset_span (mem_range_self i))
  let w := fun i => (⟨_,mem i⟩ : K y)
  have onb : Orthonormal ℝ w := by
    rw [orthonormal_iff_ite]
    exact orthonormal_iff_ite.mp (gramSchmidtNormed_orthonormal (lw y hy.1))
  have sp : Submodule.span ℝ (range w) = ⊤ := by
    apply Submodule.eq_of_le_of_finrank_eq le_top
    rw [finrank_span_eq_card onb.linearIndependent,finrank_top,Module.finrank_eq_card_basis B]
  exact ⟨OrthonormalBasis.mk onb sp.ge, fun i => by rw [OrthonormalBasis.coe_mk]⟩

end
end JointTopology.Transport
