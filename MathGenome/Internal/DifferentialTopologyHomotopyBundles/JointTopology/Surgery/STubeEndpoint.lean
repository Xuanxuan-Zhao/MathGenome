import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.STubeEndpoint
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.STubeVector
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DTimeFlow
import MathGenome.Internal.ODEDynamics.D13Unified.Ch06.CkDependence
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch03.InteriorInverse
import Batteries.Tactic.OpenPrivate
namespace JointTopology.TubeEndpoint
open TubeVector
open SmoothManifolds TubeData
  FrameData PartitionData Set Filter
open scoped Topology
noncomputable section
universe u v w z t k l
variable {n m : ℕ} {a b : ModelKind} {A : Type u} {M : Type v}
  [TopologicalSpace A] [TopologicalSpace M] {S : Manifold n a A} {T : Manifold m b M}
  {i : A → M} {J : Type k}
open FiniteRegularity InteriorInverse Metric
open private unique_box from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DTimeFlow
set_option maxHeartbeats 900000
variable {P : TubeProblem.{u,v,w,z,t,k} S T i J}
  {D : ∀ s, Patch P s} {ρ : A → A → ℝ} {O : Set (A × M)}
  {q : A} {e d : ModelChart m b M} {c : ModelChart n a A}

section ODE
open D13Unified D13Unified.Ch06.C1Dependence
open Specs.D13Unified.Ch01.AutonomousParameters Specs.D13Unified.Ch04.MaximalSolutionMap
open scoped ContDiff

/- In coordinates the ODE domain records both the base and the state. At zero
   the constant curve is a competitor on all of ℝ. The parameter variation
   then solves Z' = L ∘ snd, Z(0) = 0 on that same interval. -/
private theorem localODE (L : Euclidean n × Euclidean m → Op m)
    (W : Set (Euclidean n × Euclidean m)) (ho : IsOpen W)
    (hl : ContDiffOn ℝ ∞ L W)
    (B : Euclidean n → Euclidean m) (U : Set (Euclidean n)) (hu : IsOpen U)
    (hb : ContDiffOn ℝ ∞ B U) (p : Euclidean n) (hp : p ∈ U) (hw : (p,B p) ∈ W) :
    ∃ (R : Set (Euclidean n × Euclidean m)) (F : Euclidean n × Euclidean m → Euclidean m),
      IsOpen R ∧ (p,0) ∈ R ∧ ContDiffOn ℝ ∞ F R ∧
      HasFDerivAt (fun v => F (p,v)) (L (p,B p)) 0 ∧
      ∀ z ∈ R, z.1 ∈ U ∧ (z.2 = 0 → F z = B z.1) ∧
        ∃ y : ℝ → Euclidean m, y 0 = B z.1 ∧ y 1 = F z ∧
        ∀ t ∈ Icc (0 : ℝ) 1, (z.1,y t) ∈ W ∧ HasDerivAt y (L (z.1,y t) z.2) t := by
  classical
  let H := fun z : (ℝ × Euclidean m) × (Euclidean n × Euclidean m) => (z.2.1,z.1.2)
  let G := fun z => L (H z) z.2.2
  have hH : ContDiff ℝ ∞ H := contDiff_snd.fst.prodMk contDiff_fst.snd
  have hG : ContDiffOn ℝ ∞ G (H ⁻¹' W) :=
    (hl.comp hH.contDiffOn (fun _ h => h)).clm_apply contDiff_snd.snd.contDiffOn
  let X : ParameterODE (Euclidean m) (Euclidean n × Euclidean m) :=
    ⟨H ⁻¹' W,ho.preimage hH.continuous,fun z => G z.val,hG.continuousOn.domRestrict⟩
  have eval (r x z) (h : (z.1,x) ∈ W) :
      parameterEvalValue X r x z = L (z.1,x) z.2 := by
    unfold parameterEvalValue
    exact dite_eq_left (show ((r,x),z) ∈ X.domain from h)
  have hx : ContDiffOn ℝ ∞ (D13Unified.Ch06.C1Dependence.field X) X.domain :=
    hG.congr (fun z h => eval _ _ _ h)
  have h1 := hx.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)
  have lip := X.locallyLipschitzInState_of_contDiffOn h1
  obtain ⟨hop,hsm⟩ := D13Unified.Ch06.CkDependence.joint_smooth X hx
  have stat (u : Euclidean n) (h : (u,B u) ∈ W) (r : ℝ) :
      (r,((0,B u),(u,0))) ∈ parameterSolutionDomainValue X ∧
      solution X (r,((0,B u),(u,0))) = B u := by
    have hi : ((0,B u),(u,0)) ∈ X.domain := h
    obtain ⟨_,_,_,_,_,hmax,_⟩ := ParameterODE.canonical_solution X lip 0 (B u) (u,0) hi
    let I : OpenTimeInterval := {carrier := univ, nonempty := univ_nonempty, ordConnected := ordConnected_univ, isOpen := isOpen_univ}
    have hconst := hmax I (fun _ => B u)
      ⟨⟨contDiffOn_const, fun _ _ => h, fun t _ => by
        have ht : (t,B u) ∈ (atParameterValue X (u,0)).domain := h
        rw [ODE.eval,dite_eq_left ht]
        change HasDerivAt (fun _ : ℝ => B u) (L (u,B u) 0) t
        rw [map_zero]
        exact hasDerivAt_const _ _⟩,mem_univ _,rfl⟩
    have hd : (r,((0,B u),(u,0))) ∈ parameterSolutionDomainValue X :=
      ⟨hi,hconst.1 (mem_univ _)⟩
    exact ⟨hd,(ParameterODE.solutionValue_on_domain X lip r 0 (B u) (u,0) hd).1.trans
      (hconst.2 (mem_univ r))⟩
  let j := fun z : Euclidean n × Euclidean m => ((1 : ℝ),(((0 : ℝ),B z.1),z))
  have hj : ContDiffOn ℝ ∞ j (Prod.fst ⁻¹' U) :=
    contDiffOn_const.prodMk ((contDiffOn_const.prodMk
      (hb.comp contDiffOn_fst (fun _ h => h))).prodMk contDiffOn_id)
  let R := (Prod.fst ⁻¹' U) ∩ j ⁻¹' parameterSolutionDomainValue X
  refine ⟨R,solution X ∘ j,hj.continuousOn.isOpen_inter_preimage
    (hu.preimage continuous_fst) hop,⟨hp,(stat p hw 1).1⟩,
    hsm.comp (hj.mono inter_subset_left) (fun _ h => h.2),?_,?_⟩
  · let A := (L (p,B p)).comp (ContinuousLinearMap.snd ℝ (Euclidean n) (Euclidean m))
    have hi : ((0,B p),(p,0)) ∈ X.domain := hw
    obtain ⟨_,hder,huniq⟩ := parameter_variation X h1 0 (B p) (p,0) hi
    have hv := huniq (fun t => t • A) (continuous_id.smul continuous_const).continuousOn
      (zero_smul _ _) (by
        intro r hr
        have hs : stateCoefficient X 0 (B p) (p,0) r = 0 := by
          unfold stateCoefficient
          rw [(stat p hw r).2]
          apply HasFDerivAt.fderiv
          apply (hasFDerivAt_const (0 : Euclidean m) (B p) (𝕜 := ℝ)).congr_of_eventuallyEq
          filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
            (ho.mem_nhds hw)] with x h
          rw [eval r x (p,0) h,map_zero]
        have ha : parameterCoefficient X 0 (B p) (p,0) r = A := by
          unfold parameterCoefficient
          rw [(stat p hw r).2]
          have hd := ((hl.contDiffAt (ho.mem_nhds hw)).differentiableAt (by simp)).hasFDerivAt
          have hm := (hd.comp (p,(0 : Euclidean m))
            ((hasFDerivAt_fst (𝕜 := ℝ)).prodMk (hasFDerivAt_const (B p) (p,(0 : Euclidean m))))).clm_apply
              (hasFDerivAt_snd (𝕜 := ℝ))
          apply HasFDerivAt.fderiv
          apply HasFDerivAt.congr_of_eventuallyEq _ (show
            (fun z => parameterEvalValue X r (B p) z) =ᶠ[𝓝 (p,0)]
              (fun z => L (z.1,B p) z.2) from by
                filter_upwards [(continuous_fst.prodMk continuous_const).continuousAt.preimage_mem_nhds
                  (ho.mem_nhds hw)] with z h
                exact eval _ _ _ h)
          simpa [A,Function.comp_def] using hm
        rw [hs,ha,ContinuousLinearMap.zero_comp,zero_add]
        simpa using (hasDerivAt_id' r).smul_const A)
    have ht := (stat p hw 1).1.2
    have hd := (hder 1 ht).1
    rw [← hv ht] at hd
    simp only [one_smul] at hd
    exact hd.comp 0 ((hasFDerivAt_const p (0 : Euclidean m)).prodMk (hasFDerivAt_id _))
  · rintro ⟨u,v⟩ ⟨hu',hd⟩
    change (1,((0,B u),(u,v))) ∈ parameterSolutionDomainValue X at hd
    have iv := ParameterODE.solutionValue_ivp X lip 0 (B u) (u,v) hd.1
    refine ⟨hu',fun h => ?_,fun r => solution X (r,((0,B u),(u,v))),iv.2.2,rfl,?_⟩
    · change v = 0 at h
      subst v
      exact (stat u hd.1 1).2
    intro r hr
    have ht := (parameterMaximalIntervalValue X 0 (B u) (u,v)).ordConnected.out iv.2.1 hd.2 hr
    have hm := iv.1.2.1 r ht
    have hy := iv.1.2.2 r ht
    rw [eval _ _ _ hm] at hy
    exact ⟨hm,hy⟩
end ODE

/- The derivative on a complementary slice is (u,v) ↦ L u + V v.
   Modulo the range of L this is v, so the derivative is bijective. -/
private theorem slice {L : Euclidean n →L[ℝ] Euclidean m} {V : Op m}
    {F : Euclidean n × Euclidean m → Euclidean m} {R : Set (Euclidean n × Euclidean m)}
    {p : Euclidean n} (ho : IsOpen R) (hp : (p,0) ∈ R) (hf : ContDiffOn ℝ (⊤ : ℕ∞) F R)
    (hL : HasFDerivAt (fun x => F (x,0)) L p)
    (hV : HasFDerivAt (fun v => F (p,v)) V 0)
    (hi : Function.Injective L) (hn : ∀ v, V v - v ∈ LinearMap.range L.toLinearMap) :
    SliceInverse L F p (F (p,0)) := by
  let T := LinearMap.range L.toLinearMap
  obtain ⟨K,hK⟩ := T.exists_isCompl
  let j := (ContinuousLinearMap.fst ℝ (Euclidean n) K).prod
    (K.subtypeL.comp (ContinuousLinearMap.snd ℝ (Euclidean n) K))
  let B := L.coprod (V.comp K.subtypeL)
  have hB : Function.Bijective B := by
    constructor
    · suffices ∀ x, B x = 0 → x = 0 by
        intro x y he
        exact sub_eq_zero.mp (this _ (by rw [map_sub,he,sub_self]))
      rintro ⟨x,v⟩ h
      change L x + V v.val = 0 at h
      have hm : v.val ∈ T := by
        have hh := T.sub_mem (hn v.val) (show V v.val ∈ T from
          (eq_neg_of_add_eq_zero_right h).symm ▸ T.neg_mem ⟨x,rfl⟩)
        simpa using T.neg_mem hh
      have hv : v = 0 := Subtype.ext (Submodule.disjoint_def.mp hK.disjoint _ hm v.property)
      subst v
      simp at h
      exact Prod.ext (hi (h.trans (map_zero _).symm)) rfl
    · intro y
      obtain ⟨_,⟨x,rfl⟩,v,hv,rfl⟩ := Submodule.mem_sup.mp
        (show y ∈ T ⊔ K by rw [hK.sup_eq_top]; trivial)
      obtain ⟨u,hu⟩ := hn v
      change L u = V v - v at hu
      refine ⟨(x-u,⟨v,hv⟩),?_⟩
      change L (x-u) + V v = L x + v
      rw [map_sub,hu]
      abel
  let E := (LinearEquiv.ofBijective B.toLinearMap hB).toContinuousLinearEquiv
  let a : Euclidean n × K := (p,0)
  have hd := ((hf.contDiffAt (ho.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  have h₁ := (hd.comp p ((hasFDerivAt_id _).prodMk
    (hasFDerivAt_const (0 : Euclidean m) p))).unique hL
  have h₂ := (hd.comp 0 ((hasFDerivAt_const p (0 : Euclidean m)).prodMk
    (hasFDerivAt_id _))).unique hV
  have hdf : HasFDerivAt (F ∘ j) (E : Euclidean n × K →L[ℝ] Euclidean m) a := by
    have heq : (fderiv ℝ F (p,0)).comp j = (E : Euclidean n × K →L[ℝ] Euclidean m) := by
      apply ContinuousLinearMap.ext
      rintro ⟨x,v⟩
      change fderiv ℝ F (p,0) (x,v.val) = L x + V v.val
      rw [← h₁,← h₂]
      simpa using map_add (fderiv ℝ F (p,0)) (x,0) (0,v.val)
    rw [← heq]
    exact hd.comp a j.hasFDerivAt
  have hsm := hf.comp j.contDiff.contDiffOn (show MapsTo j (j ⁻¹' R) R from fun _ h => h)
  have hopen := ho.preimage j.continuous
  have ha : a ∈ j ⁻¹' R := hp
  have hc := hsm.contDiffAt (hopen.mem_nhds ha)
  let g := hc.toOpenPartialHomeomorph (F ∘ j) hdf (by simp)
  have hsource : a ∈ g.source := hc.mem_toOpenPartialHomeomorph_source hdf _
  have ht : F (p,0) ∈ g.target := g.map_source hsource
  refine ⟨K,hK,g.symm,?_,?_,?_⟩
  ·
    have he : ∀ᶠ x in 𝓝 a, fderiv ℝ (F ∘ j) x ∈ Set.range
        (fun e : (Euclidean n × K) ≃L[ℝ] Euclidean m => (e : Euclidean n × K →L[ℝ] Euclidean m)) :=
      ((hsm.continuousOn_fderiv_of_isOpen hopen (by simp)).continuousAt
        (hopen.mem_nhds ha)).preimage_mem_nhds
          (ContinuousLinearEquiv.isOpen.mem_nhds ⟨E,hdf.fderiv.symm⟩)
    have tend : Tendsto g.symm (𝓝 (F (p,0))) (𝓝 a) := by
      have hh := (g.symm.continuousAt ht).tendsto
      rwa [show g.symm (F (p,0)) = a from g.left_inv hsource] at hh
    filter_upwards [g.open_target.mem_nhds ht,tend.eventually he,
      tend (hopen.mem_nhds ha)] with y hy hreg hy'
    obtain ⟨D,hD⟩ := hreg
    have hs := hsm.contDiffAt (hopen.mem_nhds hy')
    apply g.contDiffAt_symm (f₀' := D) hy
    · rw [show (D : Euclidean n × K →L[ℝ] Euclidean m) = _ from hD]
      exact (hs.differentiableAt (by simp)).hasFDerivAt
    · exact hs
  · filter_upwards [g.open_target.mem_nhds ht] with x hx using g.right_inv hx
  · filter_upwards [g.open_source.mem_nhds hsource] with x hx using g.left_inv hx

local notation "I" => Icc (0 : ℝ) 1

private theorem chain {r : ℝ} {γ : ℝ → M} {v : Euclidean m} {d : ModelChart m b M}
    {N : Type l} [TopologicalSpace N] {k : ℕ} {a' : ModelKind}
    {f : M → N} {e' : ModelChart k a' N}
    (hc : ContinuousWithinAt γ I r)
    (hd : HasDerivWithinAt (fun t => (d (γ t)).val) v I r)
    (hf : ChartContDiffAt ⊤ d e' f (γ r)) :
    HasDerivWithinAt (fun t => (e' (f (γ t))).val) (chartDerivative d e' f (γ r) v) I r := by
  obtain ⟨G,hG,hg⟩ := chartDerivative_exists ⊤ (by simp) d e' f (γ r) hf
  apply (hG.comp_hasDerivWithinAt r hd).congr_of_eventuallyEq
  · exact (hc.tendsto.eventually hg).mono fun _ h => h.symm
  · exact hg.eq_of_nhds.symm

private theorem preserved {γ : ℝ → M} {v : Euclidean m}
    (hg : Path D ρ O e q v γ) (H : LocalMap.{v,l} T)
    (hkills : ∀ r ∈ I, ∀ d, AtChart T (γ r) d →
      Kills H (γ r) d (field D ρ e d q (γ r) v)) : Preserved H (γ 1) (i q) := by
  classical
  have hm (r) (hr : r ∈ I) : γ r ∈ H.domain := by
    obtain ⟨d,hd,hx⟩ := T.smoothStructure.property.1.1 (γ r)
    exact (hkills r hr d ⟨hd,hx⟩).1
  let f := fun x => if h : x ∈ H.domain then H.map ⟨x,h⟩ else
    H.map ⟨γ 0,hm _ (left_mem_Icc.mpr zero_le_one)⟩
  have hf (x : H.domain) : f x.val = H.map x := by simp [f,x.property]
  have hs (r : ℝ) (hr : r ∈ I) :
      ManifoldContDiffAt ⊤ T.smoothStructure.val H.manifold.smoothStructure.val f (γ r) := by
    obtain ⟨g,hg',he⟩ := H.smooth ⟨γ r,hm r hr⟩
    have hh : f =ᶠ[𝓝 (γ r)] g := by
      filter_upwards [H.isOpen.mem_nhds (hm r hr)] with x hx
      exact (hf ⟨x,hx⟩).trans (he ⟨x,hx⟩).symm
    refine ⟨hg'.1.congr hh.symm,?_⟩
    intro d hd k hk hx hy
    rw [hh.eq_of_nhds] at hy
    obtain ⟨U,ho,hp,G,hG,hg''⟩ := hg'.2 d hd k hk hx hy
    refine ⟨U,ho,hp,G,hG,?_⟩
    filter_upwards [hg'',hh] with x h h'
    rw [h,h']
  have hloc : IsLocallyConstant (fun r : I => f (γ r)) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro r
    obtain ⟨k,hk,hy⟩ := H.manifold.smoothStructure.property.1.1 (f (γ r))
    have hc := (hs r r.property).1.comp_continuousWithinAt (hg.2.1 r r.property)
    obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhdsWithin_iff.mp
      (hc.preimage_mem_nhdsWithin (k.open_source.mem_nhds hy))
    let J := ball r.val δ ∩ I
    let g := fun t => (k (f (γ t))).val
    have hd : ∀ t ∈ J, HasDerivWithinAt g 0 J t := by
      intro t ht
      obtain ⟨d,hd,hx⟩ := T.smoothStructure.property.1.1 (γ t)
      have h := chain (hg.2.1 t ht.2) ((hg.2.2 t ht.2).2 d ⟨hd,hx⟩)
        ((hs t ht.2).2 d hd k hk hx (hsub ht))
      rw [(hkills t ht.2 d ⟨hd,hx⟩).2 f (hs t ht.2) hf k ⟨hk,hsub ht⟩] at h
      exact h.mono inter_subset_right
    filter_upwards [ball_mem_nhds r hδ] with s hs'
    have hsj : s.val ∈ J := ⟨hs',s.property⟩
    apply k.injOn (hsub hsj) hy
    apply Subtype.ext
    have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f' := fun _ => 0) hd (C := 0) (by simp)
      ((convex_ball r.val δ).inter (convex_Icc _ _)) ⟨mem_ball_self hδ,r.property⟩ hsj
    simpa [g,sub_eq_zero] using hh
  rw [← hg.1]
  have h0 : (0 : ℝ) ∈ I := left_mem_Icc.mpr zero_le_one
  have h1 : (1 : ℝ) ∈ I := right_mem_Icc.mpr zero_le_one
  refine ⟨hm _ h1,hm _ h0,?_⟩
  rw [← hf,← hf]
  exact hloc.apply_eq_of_preconnectedSpace ⟨1,h1⟩ ⟨0,h0⟩

private theorem unique (h : Good D ρ O) (hc : AtChart S q c) (he : AtChart T (i q) e)
    {v : Euclidean m} {γ η : ℝ → M} (hg : Path D ρ O e q v γ)
    {e' : ModelChart m b M} (he' : AtChart T (i q) e') (u : Euclidean n)
    (hh : Path D ρ O e' q (chartDerivative e e' id (i q) v + chartDerivative c e' i q u) η) :
    EqOn γ η I := by
  let : T2Space M := T.topologicalManifold.hausdorff
  have closed : IsClosed {r : I | γ r = η r} :=
    isClosed_eq hg.2.1.domRestrict hh.2.1.domRestrict
  have opened : IsOpen {r : I | γ r = η r} := by
    apply isOpen_iff_mem_nhds.mpr
    intro r hr
    change γ r = η r at hr
    obtain ⟨d,hd,hx⟩ := T.smoothStructure.property.1.1 (γ r)
    have hy : η r ∈ d.source := hr ▸ hx
    let f := fun t => (d (γ t)).val
    let g := fun t => (d (η t)).val
    have hfg : f r = g r := congrArg (fun x => (d x).val) hr
    have H := h.2.2.2.2.2.1
    obtain ⟨U,ho,hu,L,hl,heq⟩ :=
      (H q _ (hg.2.2 _ r.property).1 e d he ⟨hd,hx⟩).1 c d hc ⟨hd,hx⟩
    let V := fun y => L ((c q).val,y) v
    have hl' : ContDiffAt ℝ 1 V (f r) := by
      apply ContDiffAt.clm_apply _ contDiffAt_const
      exact ((hl.contDiffAt (ho.mem_nhds hu)).of_le (by simp)).comp _
        (contDiffAt_const.prodMk contDiffAt_id)
    obtain ⟨K,B,hB,hlip⟩ := hl'.exists_lipschitzOnWith
    have hn : ∀ᶠ x in 𝓝 (γ r), x ∈ d.source ∧ (d x).val ∈ B ∧
        L ((c q).val,(d x).val) = field D ρ e d q x := by
      have hc' : ContinuousAt (fun x => (d x).val) (γ r) :=
        continuous_subtype_val.continuousAt.comp (d.continuousAt hx)
      exact (d.open_source.eventually_mem hx).and
        ((hc'.tendsto.eventually hB).and
          ((continuous_const.prodMk continuous_id).continuousAt.tendsto.eventually heq))
    have hη := hn
    rw [hr] at hη
    obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhdsWithin_iff.mp
      (((hg.2.1 _ r.property).tendsto.eventually hn).and
        ((hh.2.1 _ r.property).tendsto.eventually hη))
    let J := ball r.val δ ∩ I
    have df (t) (ht : t ∈ J) : HasDerivWithinAt f (V (f t)) I t := by
      unfold V f
      rw [(hsub ht).1.2.2]
      exact (hg.2.2 _ ht.2).2 d ⟨hd,(hsub ht).1.1⟩
    have dg (t) (ht : t ∈ J) : HasDerivWithinAt g (V (g t)) I t := by
      have hd' : AtChart T (η t) d := ⟨hd,(hsub ht).2.1⟩
      obtain ⟨hm,hdv⟩ := hh.2.2 _ ht.2
      have hder := hdv d hd'
      rw [map_add,(H q _ hm e' d he' hd').2.2.2.1 c hc u,add_zero,
        (H q _ hm e d he hd').2.2.1 e' d he' hd' v,chartDerivative_id d _ hd'.2] at hder
      unfold V g
      rw [(hsub ht).2.2.2]
      exact hder
    have box (l u : ℝ) (hlu : l ≤ u) (hi : Icc l u ⊆ J) :=
      unique_box (f := f) (g := g) (v := fun _ => V) (U := B) (K := K) hlu
        (fun _ _ => hlip)
        (fun t ht => (df t (hi ht)).mono (hi.trans inter_subset_right))
        (fun t ht => (dg t (hi ht)).mono (hi.trans inter_subset_right))
        (fun _ ht => (hsub (hi ht)).1.2.1) (fun _ ht => (hsub (hi ht)).2.2.1)
    filter_upwards [ball_mem_nhds r hδ] with s hs
    have hsj : s.val ∈ J := ⟨hs,s.property⟩
    have hrj : r.val ∈ J := ⟨mem_ball_self hδ,r.property⟩
    have hi : OrdConnected J := (convex_ball r.val δ).ordConnected.inter ordConnected_Icc
    apply d.injOn (hsub hsj).1.1 (hsub hsj).2.1
    apply Subtype.ext
    rcases le_total r.val s.val with h|h
    · exact (box _ _ h (hi.out hrj hsj)).1 hfg
    · exact (box _ _ h (hi.out hsj hrj)).2 hfg
  have hall := (show IsClopen {r : I | γ r = η r} from ⟨closed,opened⟩).eq_univ
    ⟨⟨0,left_mem_Icc.mpr zero_le_one⟩,hg.1.trans hh.1.symm⟩
  exact fun t ht => (show (⟨t,ht⟩ : I) ∈ {r : I | γ r = η r} from hall ▸ mem_univ _)

private theorem interiorMem (hs : IsBoundaryless S) (hc : AtChart S q c) :
    q ∈ (ambientChart c).source := by
  refine ⟨hc.2,?_⟩
  change (c q).val ∈ interior (modelSet n a)
  by_contra he
  have hh : q ∈ boundary S :=
    ⟨c,hc.1,hc.2,(mem_modelFace_iff_not_mem_interior (c q)).mpr he⟩
  rw [hs] at hh
  exact hh

private theorem toPath (h : Good D ρ O) (he : AtChart T (i q) e)
    {v : Euclidean m} {y : ℝ → Euclidean m} (hy : y 0 = (e (i q)).val)
    (hm : ∀ t ∈ I, y t ∈ (ambientChart e).target ∧
      (q,(ambientChart e).symm (y t)) ∈ O ∧
      HasDerivAt y (field D ρ e e q ((ambientChart e).symm (y t)) v) t) :
    Path D ρ O e q v ((ambientChart e).symm ∘ y) := by
  let E := ambientChart e
  let γ := E.symm ∘ y
  have hc : ContinuousOn γ I := fun t ht =>
    ((E.symm.continuousAt (hm t ht).1).comp (hm t ht).2.2.continuousAt).continuousWithinAt
  refine ⟨?_,hc,?_⟩
  · exact (congrArg E.symm hy).trans (E.left_inv (interiorMem P.ambient he))
  intro t ht
  obtain ⟨hy',ho,hd⟩ := hm t ht
  refine ⟨ho,?_⟩
  intro d hd'
  have het : AtChart T (γ t) e := ⟨he.1,(E.map_target hy').1⟩
  have hder : HasDerivWithinAt (fun s => (e (γ s)).val)
      (field D ρ e e q (γ t) v) I t := by
    apply hd.hasDerivWithinAt.congr_of_eventuallyEq _ (E.right_inv hy')
    filter_upwards [self_mem_nhdsWithin] with s hs using E.right_inv (hm s hs).1
  have hd'' := chain (hc t ht) hder
    (chartContDiffAt_of_compatible (T.smoothStructure.property.1.2 e he.1 d hd'.1) het.2 hd'.2)
  have hh := (h.2.2.2.2.2.1 q (γ t) ho e e he het).2.2.1 e d he hd' v
  rw [chartDerivative_id e _ he.2] at hh
  rw [← hh] at hd''
  exact hd''

/-- Apply the coordinate construction to any witnesses of the weighted field
    theorem. The ODE domain is restricted before solving so the entire path
    remains in every contributing chart. -/
theorem endpoints_of_good (h : Good D ρ O) : Endpoints D ρ O := by
  intro p c e hc he
  let C := ambientChart c
  let E := ambientChart e
  have hp : p ∈ C.source := interiorMem P.center hc
  have hi : i p ∈ E.source := interiorMem P.ambient he
  have tc : Tendsto C.symm (𝓝 (C p)) (𝓝 p) := by
    simpa only [C.left_inv hp] using (C.symm.continuousAt (C.map_source hp)).tendsto
  have te : Tendsto E.symm (𝓝 (E (i p))) (𝓝 (i p)) := by
    simpa only [E.left_inv hi] using (E.symm.continuousAt (E.map_source hi)).tendsto
  obtain ⟨U,ho,hu,B,hB,hb⟩ := (P.embedded.1 p).2 c hc.1 e he.1 hc.2 he.2
  have hbp : B (C p) = E (i p) := hb.eq_of_nhds
  have hbd : HasFDerivAt B (chartDerivative c e i p) (C p) := by
    have hd := ((hB.contDiffAt (ho.mem_nhds hu)).differentiableAt (by simp)).hasFDerivAt
    rw [show chartDerivative c e i p = fderiv ℝ B (C p) from coordinateDerivative_eq c _ p hc.2 _ ⟨B,hd,hb⟩]
    exact hd
  have hbase : ∀ᶠ u in 𝓝 (C p), u ∈ U ∧ i (C.symm u) ∈ E.source ∧
      B u = E (i (C.symm u)) := by
    filter_upwards [ho.mem_nhds hu,C.open_target.mem_nhds (C.map_source hp),
      tc.eventually hb, ((P.embedded.1 p).1.tendsto.comp tc)
        (E.open_source.mem_nhds hi)] with u h1 h2 h3 h4
    exact ⟨h1,h4,(congrArg B (C.right_inv h2)).symm.trans h3⟩
  obtain ⟨U',hub,huo,hpu⟩ := _root_.mem_nhds_iff.mp hbase
  have H := h.2.2.2.2.2.1
  obtain ⟨W,hwo,hw,L,hL,hl⟩ :=
    (H p _ (h.2.2.2.1 p) e e he he).1 c e hc he
  have hlp : L (C p,B (C p)) = field D ρ e e p (i p) := by
    rw [hbp]
    have h₀ := Filter.Eventually.self_of_nhds hl
    exact h₀
  have hw' : ∀ᶠ z : Euclidean n × Euclidean m in 𝓝 (C p,E (i p)),
      z ∈ W ∧ z.2 ∈ E.target ∧ (C.symm z.1,E.symm z.2) ∈ O ∧
      L z = field D ρ e e (C.symm z.1) (E.symm z.2) := by
    have tg : Tendsto (fun z : Euclidean n × Euclidean m => (C.symm z.1,E.symm z.2))
        (𝓝 (C p,E (i p))) (𝓝 (p,i p)) :=
      (tc.comp continuousAt_fst.tendsto).prodMk_nhds (te.comp continuousAt_snd.tendsto)
    filter_upwards [hwo.mem_nhds hw,continuousAt_fst.preimage_mem_nhds
      (C.open_target.mem_nhds (C.map_source hp)),continuousAt_snd.preimage_mem_nhds
      (E.open_target.mem_nhds (E.map_source hi)),tg (h.2.2.1.mem_nhds (h.2.2.2.1 p)),
      tg.eventually hl] with z h1 h2 h3 h4 h5
    refine ⟨h1,h3,h4,?_⟩
    change L (C (C.symm z.1),E (E.symm z.2)) = _ at h5
    rwa [C.right_inv h2,E.right_inv h3] at h5
  obtain ⟨W',hwb,hwo',hpw⟩ := _root_.mem_nhds_iff.mp hw'
  obtain ⟨R,F,hr,hpr,hF,hv,hsol⟩ := localODE L W' hwo' (hL.mono fun _ h => (hwb h).1)
    B U' huo (hB.mono fun _ h => (hub h).1) (C p) hpu (by rwa [hbp])
  rw [hlp] at hv
  have hz : (fun x => F (x,0)) =ᶠ[𝓝 (C p)] B := by
    filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
      (hr.mem_nhds hpr)] with x hx
    exact (hsol (x,0) hx).2.1 rfl
  have hinj : Function.Injective (chartDerivative c e i p) := by
    obtain ⟨_,X,Y,A,hA,hj⟩ := P.embedded.2.2.1 p
    exact (MapClasses.differential_chart_invariants S T i p X Y c e hc.1 he.1 hc.2 he.2 A hA).2.1.mp hj
  refine ⟨R,F,hr,hpr,hF,hv,?_,?_⟩
  · have hs := slice hr hpr hF (hbd.congr_of_eventuallyEq hz) hv hinj
      (h.2.2.2.2.2.2 p c e hc he)
    rw [show F (C p,0) = E (i p) from hz.eq_of_nhds.trans hbp] at hs
    exact hs
  intro q hq v hqv
  have hcq : AtChart S q c := ⟨hc.1,hq⟩
  have hc' : C.symm (C q) = q := C.left_inv (interiorMem P.center hcq)
  obtain ⟨hu',hz',y,hy,hy1,hy'⟩ := hsol (C q,v) hqv
  obtain ⟨_,heq,hbq⟩ := hub hu'
  change i (C.symm (C q)) ∈ E.source at heq
  change B (C q) = E (i (C.symm (C q))) at hbq
  rw [hc'] at heq hbq
  have he' : AtChart T (i q) e := ⟨he.1,heq.1⟩
  let γ := E.symm ∘ y
  have hm (t) (ht : t ∈ I) : y t ∈ E.target ∧ (q,γ t) ∈ O ∧
      HasDerivAt y (field D ρ e e q (γ t) v) t := by
    obtain ⟨hw'',hd⟩ := hy' t ht
    obtain ⟨_,ht',ho',hl'⟩ := hwb (show (C q,y t) ∈ W' from hw'')
    change (C.symm (C q),γ t) ∈ O at ho'
    change L (C q,y t) = field D ρ e e (C.symm (C q)) (γ t) at hl'
    rw [hc'] at ho' hl'
    rw [← hl']
    exact ⟨ht',ho',hd⟩
  have hg : Path D ρ O e q v γ := toPath h he' (hy.trans hbq) hm
  have hstay (t) (ht : t ∈ I) : γ t ∈ e.source ∧ ∀ s, 0 < ρ s q → γ t ∈ (D s).W :=
    ⟨(E.map_target (hm t ht).1).1,fun s hs => h.2.2.2.2.1 _ _ (hm t ht).2.1 s
      (subset_closure (ne_of_gt hs))⟩
  refine ⟨he'.2,γ,hg,hstay,hy1.symm.trans
    (E.right_inv (hm 1 (right_mem_Icc.mpr zero_le_one)).1).symm,?_,?_,?_,?_⟩
  · intro h0
    exact (congrArg E.symm (hy1.trans ((hz' h0).trans hbq))).trans (E.left_inv heq)
  · exact preserved hg P.H (fun t ht d hd =>
      (H q _ (hm t ht).2.1 e d he' hd).2.2.2.2.1 v)
  · intro j hj
    exact preserved hg (P.constraint j) (fun t ht d hd =>
      (H q _ (hm t ht).2.1 e d he' hd).2.2.2.2.2 j (fun s hs =>
        ⟨γ 1,(hstay 1 (right_mem_Icc.mpr zero_le_one)).2 s hs,hj⟩) v)
  · exact fun _ h' u _ hh => unique h hcq he' hg h' u hh

theorem endpoint : endpointType.{u,v,w,z,t,k} := by
  intro n m a b A M _ _ S T i J P
  obtain ⟨D,ρ,O,h⟩ := TubeVector.vector P
  exact ⟨D,ρ,O,h,endpoints_of_good h⟩

end
end JointTopology.TubeEndpoint
