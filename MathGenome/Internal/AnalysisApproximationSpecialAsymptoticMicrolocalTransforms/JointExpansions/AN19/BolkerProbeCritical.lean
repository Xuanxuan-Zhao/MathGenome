import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.BolkerProbeCritical
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PhaseGeometry
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Batteries.Tactic.OpenPrivate

noncomputable section
open TopologicalSpace Filter Topology
open scoped ContDiff
namespace JointExpansions.AN19.Bolker.PrincipalDensity.ProbeCritical
open Conversion FioLimits
open private radial scaleDiff from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PhaseGeometry

set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096
variable {l n N M r : ℕ} {X : Opens (E n)} {Y : Opens (E l)}
variable (P : Patch Y X N) (Q : Patch Y X M)

private lemma diff {q} (h : q ∈ P.Ω) : HasFDerivAt P.φ (fderiv ℝ P.φ q) q :=
  ((P.rep.2.1.1.2.1.contDiffAt (P.rep.2.1.1.1.1.mem_nhds h)).differentiableAt
    (by simp)).hasFDerivAt

private lemma leftD {q} (h : q ∈ P.Ω) :
    (lift P q).1.2 = (fderiv ℝ P.φ q).comp
      ((ContinuousLinearMap.inl ℝ (E l × E n) (E N)).comp
        (ContinuousLinearMap.inl ℝ (E l) (E n))) :=
  ((diff P h).comp q.1.1 ((hasFDerivAt_prodMk_left (𝕜 := ℝ) q.1.1 q.1.2).prodMk
    (hasFDerivAt_const (𝕜 := ℝ) q.2 q.1.1))).fderiv

private lemma rightD {q} (h : q ∈ P.Ω) :
    (lift P q).2.2 = -((fderiv ℝ P.φ q).comp
      ((ContinuousLinearMap.inl ℝ (E l × E n) (E N)).comp
        (ContinuousLinearMap.inr ℝ (E l) (E n)))) :=
  congrArg Neg.neg ((diff P h).comp q.1.2
    ((hasFDerivAt_prodMk_right (𝕜 := ℝ) q.1.1 q.1.2).prodMk
    (hasFDerivAt_const (𝕜 := ℝ) q.2 q.1.2))).fderiv

private lemma vertical {q} (h : q ∈ criticalSet P.Ω P.φ) (t : E N) :
    fderiv ℝ P.φ q (0,t) = 0 := by
  rw [(phaseGeometry P.rep.2.1).2.1] at h
  exact DFunLike.congr_fun h.2 t

private lemma value {q} (h : q ∈ criticalSet P.Ω P.φ) : P.φ q = 0 :=
  (radial P.rep.2.1.1 h.1).symm.trans (vertical P h _)

private lemma splitD {q} (h : q ∈ P.Ω) (y : E l) (x : E n) (t : E N) :
    fderiv ℝ P.φ q ((y,x),t) =
    (lift P q).1.2 y - (lift P q).2.2 x + fderiv ℝ P.φ q (0,t) := by
  rw [leftD P h,rightD P h,neg_apply,sub_neg_eq_add]
  change _ = fderiv ℝ P.φ q ((y,0),0) + fderiv ℝ P.φ q ((0,x),0) + _
  rw [← map_add,← map_add]
  simp

private lemma crossD (z : E n × E n) {w : Cross l n N M}
    (a : firstArg z.1 w ∈ P.Ω) (b : secondArg w ∈ Q.Ω) (v : Cross l n N M) :
    fderiv ℝ (crossPhase P Q z) w v =
    (lift Q (secondArg w)).1.2 v.1.1 - (lift Q (secondArg w)).2.2 v.2.1 +
      fderiv ℝ Q.φ (secondArg w) (0,v.2.2) -
      ((lift P (firstArg z.1 w)).1.2 v.1.1 + fderiv ℝ P.φ (firstArg z.1 w) (0,v.1.2)) +
      (object z).2 v.2.1 := by
  have d := hasFDerivAt_id (𝕜 := ℝ) w
  have c := hasFDerivAt_const (𝕜 := ℝ) z.1 w
  have dp := (diff P a).comp w ((d.fst.fst.prodMk c).prodMk d.fst.snd)
  have dq := (diff Q b).comp w ((d.fst.fst.prodMk d.snd.fst).prodMk d.snd.snd)
  have dm := (object z).2.hasFDerivAt.comp w (d.snd.fst.sub c)
  refine (DFunLike.congr_fun ((dq.sub dp).add dm).fderiv v).trans ?_
  change fderiv ℝ Q.φ (secondArg w) ((v.1.1,v.2.1),v.2.2) -
    fderiv ℝ P.φ (firstArg z.1 w) ((v.1.1,0),v.1.2) + (object z).2 (v.2.1-0) = _
  rw [splitD Q b,splitD P a,map_zero,sub_zero,sub_zero]

@[local simp] private lemma zeroPair (g : Space l n N →L[ℝ] ℝ) : g (0,0) = 0 := map_zero g

theorem stationary : Expected.stationary := by
  intro l n r X Y F C m H _ z _ _ i j w
  constructor
  · intro a b e f
    have D := crossD (F.P i) (F.P j) z a b
    constructor
    · intro hd
      rw [hd] at D
      have ai : firstArg z.1 w ∈ active F i := by
        refine ⟨⟨a,fun k => ?_⟩,e⟩
        simpa [phasePartial] using D ((0,EuclideanSpace.single k 1),(0,0))
      have aj : secondArg w ∈ active F j := by
        refine ⟨⟨b,fun k => ?_⟩,f⟩
        simpa [phasePartial] using (D ((0,0),(0,EuclideanSpace.single k 1))).symm
      have eq : lift (F.P j) (secondArg w) = lift (F.P i) (firstArg z.1 w) := by
        apply H.inj (Set.mem_iUnion.mpr ⟨j,_,aj,rfl⟩) (Set.mem_iUnion.mpr ⟨i,_,ai,rfl⟩)
        refine Prod.ext rfl (ContinuousLinearMap.ext fun y => ?_)
        exact sub_eq_zero.mp (by simpa using (D ((y,0),(0,0))).symm)
      refine ⟨_,?_,⟨ai,rfl⟩,aj,eq⟩
      refine Prod.ext rfl ?_
      rw [← eq]
      apply ContinuousLinearMap.ext
      intro x
      have h := D ((0,0),(x,0))
      simp at h
      linarith
    · rintro ⟨c,hc,⟨ai,hi⟩,aj,hj⟩
      apply ContinuousLinearMap.ext
      intro v
      rw [D,vertical _ ai.1,vertical _ aj.1,hi,hj,hc]
      simp only [zero_apply]
      abel
  · rintro ⟨c,hc,⟨ai,_⟩,aj,hj⟩
    have hx : w.2.1 = z.1 := congrArg Prod.fst ((congrArg Prod.snd hj).trans hc)
    refine ⟨hx,?_⟩
    rw [crossPhase,value _ aj.1,value _ ai.1,hx,sub_self,sub_self,map_zero,add_zero]

private lemma compactEq {A B : Type} [TopologicalSpace A] [T2Space A]
    [TopologicalSpace B] [T2Space B] {s : Set A} (hs : IsCompact s)
    {f g : A → B} (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    IsCompact {x ∈ s | f x = g x} :=
  hs.of_isClosed_subset ((hf.prodMk hg).preimage_isClosed_of_isClosed hs.isClosed
    isClosed_diagonal) Set.inter_subset_left

private lemma partialSupport (v : List (Space l n N)) :
    tsupport (partials v P.a) ⊆ tsupport P.a := by
  induction v with
  | nil => exact Set.Subset.rfl
  | cons x xs ih => exact (tsupport_fderiv_apply_subset ℝ x).trans ih

private def unitArg (q : Space l n N) : Space l n N := (q.1, ‖q.2‖⁻¹ • q.2)

private lemma unit_mem {K : Set (Space l n N)} (hk : IsCompact K)
    (ha : ∀ q ∈ tsupport P.a, q.2 ≠ 0 → unitArg q ∈ K)
    {q} (hq : q ∈ phaseEssentialSupport P.a) : unitArg q ∈ K := by
  by_contra hn
  let V := {p : Space l n N | p.2 ≠ 0 ∧ unitArg p ∉ K}
  have ho : IsOpen V := by
    apply isOpen_iff_mem_nhds.mpr
    intro p hp
    have hc : ContinuousAt unitArg p :=
      continuousAt_fst.prodMk ((continuousAt_snd.norm.inv₀
        (norm_ne_zero_iff.mpr hp.1)).smul continuousAt_snd)
    exact inter_mem ((isOpen_ne_fun continuous_snd continuous_const).mem_nhds hp.1)
      (hc (hk.isClosed.isOpen_compl.mem_nhds hp.2))
  apply hq.2
  refine ⟨V,⟨ho,?_⟩,⟨hq.1,hn⟩,?_⟩
  · intro p hp
    refine ⟨hp.1,fun t ht => ⟨smul_ne_zero ht.ne' hp.1,?_⟩⟩
    have e : unitArg (p.1,t • p.2) = unitArg p := by
      simp [unitArg,norm_smul,Real.norm_of_nonneg ht.le,mul_inv_rev,smul_smul,
        ht.ne']
    rw [e]
    exact hp.2
  · intro m u v
    refine ⟨0,le_rfl,fun p hp => ?_⟩
    rw [image_eq_zero_of_notMem_tsupport (fun h => hp.1.2
      (ha p (partialSupport P _ h) hp.1.1)),norm_zero,zero_mul]

variable (F : Family Y X r) (i j : Fin r)

private lemma scaleActive {q} (h : q ∈ active F i) {t : ℝ} (ht : 0 < t) :
    (q.1,t • q.2) ∈ active F i ∧
    (lift (F.P i) (q.1,t • q.2)).2.2 = t • (lift (F.P i) q).2.2 := by
  have hc := ((phaseGeometry (F.P i).rep.2.1).2.2.2 q h.1).2.2.2.1 t ht
  refine ⟨⟨hc.1,smul_ne_zero ht.ne' h.2.1,?_⟩,?_⟩
  · rintro ⟨V,hV,hp,hb⟩
    apply h.2.2
    refine ⟨V,hV,?_,hb⟩
    simpa [inv_smul_smul₀ ht.ne'] using (hV.2 _ hp).2 t⁻¹ (inv_pos.mpr ht)
  · rw [rightD _ hc.1.1,rightD _ h.1.1]
    apply ContinuousLinearMap.ext
    intro x
    have e := scaleDiff (F.P i).rep.2.1.1 h.1.1 ht ((0,x),0)
    simp only [smul_zero] at e
    change -fderiv ℝ (F.P i).φ _ ((0,x),0) = t * (-fderiv ℝ (F.P i).φ q ((0,x),0))
    rw [e,mul_neg]

private lemma compactActive {K : Set (Space l n (F.N i))} (hk : IsCompact K)
    (hs : K ⊆ (F.P i).Ω) : IsCompact (K ∩ active F i) := by
  let P := F.P i
  have g := phaseGeometry P.rep.2.1
  have h := compactEq hk (g.1.continuousOn.mono hs) (continuousOn_const (c := 0))
  have eq : K ∩ active F i =
      {q ∈ K | (fderiv ℝ P.φ q).comp
        (ContinuousLinearMap.inr ℝ (E l × E n) (E (F.N i))) = 0} ∩
        closure (phaseEssentialSupport P.a) := by
    ext q
    change q ∈ K ∩ (criticalSet P.Ω P.φ ∩ phaseEssentialSupport P.a) ↔ _
    rw [g.2.1]
    constructor
    · exact fun h => ⟨⟨h.1,h.2.1.2⟩,subset_closure h.2.2⟩
    · rintro ⟨⟨hq,he⟩,hc⟩
      refine ⟨hq,⟨hs hq,he⟩,(P.rep.2.1.1.1.2 _ (hs hq)).1,?_⟩
      rintro ⟨V,hV,hp,hb⟩
      obtain ⟨p,hp',ha⟩ := mem_closure_iff.mp hc V hV.1 hp
      exact ha.2 ⟨V,hV,hp',hb⟩
  rw [eq]
  exact h.inter_right isClosed_closure

private lemma liftCont : ContinuousOn (lift P) P.Ω := by
  have d := (P.rep.2.1.1.2.1.fderiv_of_isOpen P.rep.2.1.1.1.1 (m := ∞)
    (by simp)).continuousOn
  let L := (ContinuousLinearMap.inl ℝ (E l × E n) (E N)).comp
    (ContinuousLinearMap.inl ℝ (E l) (E n))
  let R := (ContinuousLinearMap.inl ℝ (E l × E n) (E N)).comp
    (ContinuousLinearMap.inr ℝ (E l) (E n))
  have h : ContinuousOn (fun q : Space l n N =>
      ((q.1.1,(fderiv ℝ P.φ q).comp L),(q.1.2,-(fderiv ℝ P.φ q).comp R))) P.Ω :=
    (continuous_fst.fst.continuousOn.prodMk (d.clm_comp continuousOn_const)).prodMk
      (continuous_fst.snd.continuousOn.prodMk (d.clm_comp continuousOn_const).neg)
  exact h.congr fun q hq => Prod.ext (Prod.ext rfl (leftD P hq)) (Prod.ext rfl (rightD P hq))

private def fiber (z : E n × E n) :=
  {q ∈ active F i | (lift (F.P i) q).2 = object z}

/-- On each active ray the prescribed object norm fixes a unique radius. -/
private lemma compactFiber (z : E n × E n) (hz : z.2 ≠ 0) :
    IsCompact (fiber F i z) := by
  let P := F.P i
  obtain ⟨K,hk,hs,ha⟩ := P.rep.2.2.1
  let S := K ∩ active F i
  have hS : IsCompact S := compactActive F i hk hs
  let d := fun q => ‖(lift P q).2.2‖
  have pos (q) (h : q ∈ S) : 0 < d q :=
    norm_pos_iff.mpr (neg_ne_zero.mpr (P.legs q h.2).2)
  have hd : ContinuousOn d S :=
    (liftCont P).snd.snd.norm.mono (fun _ h => hs h.1)
  let R := fun q => ‖z.2‖ / d q
  let T := fun q : Space l n (F.N i) => (q.1,R q • q.2)
  have ht : ContinuousOn T S := continuousOn_fst.prodMk
    ((continuousOn_const.div hd (fun q h => (pos q h).ne')).smul continuousOn_snd)
  have sub : T '' S ⊆ active F i := by
    rintro _ ⟨q,hq,rfl⟩
    exact (scaleActive F i hq.2 (div_pos (norm_pos_iff.mpr hz) (pos q hq))).1
  have eq : fiber F i z = {q ∈ T '' S | (lift P q).2 = object z} := by
    ext q
    constructor
    · rintro ⟨h,e⟩
      have hp := norm_pos_iff.mpr h.2.1
      have hq := scaleActive F i h (inv_pos.mpr hp)
      refine ⟨⟨unitArg q,⟨unit_mem P hk ha h.2,hq.1⟩,?_⟩,e⟩
      have de : d (unitArg q) = ‖q.2‖⁻¹ * ‖z.2‖ := by
        change ‖(lift (F.P i) (q.1,‖q.2‖⁻¹ • q.2)).2.2‖ = _
        rw [hq.2,e,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hp).le]
        simp [object]
      have re : R (unitArg q) = ‖q.2‖ := by
        unfold R
        rw [de,div_eq_iff (mul_pos (inv_pos.mpr hp) (norm_pos_iff.mpr hz)).ne',
          ← mul_assoc,mul_inv_cancel₀ hp.ne',one_mul]
      unfold T
      rw [re]
      exact Prod.ext rfl (smul_inv_smul₀ hp.ne' q.2)
    · exact fun h => ⟨sub h.1,h.2⟩
  rw [eq]
  exact compactEq (hS.image_of_continuousOn ht)
    ((liftCont P).snd.mono fun _ h => (sub h).1.1) continuousOn_const

private lemma compactMatches (z : E n × E n) (hz : z.2 ≠ 0) :
    IsCompact {w | Matches F i j z w} := by
  let S := fiber F i z ×ˢ fiber F j z
  have hs : IsCompact S := (compactFiber F i z hz).prod (compactFiber F j z hz)
  let A := fun p : Space l n (F.N i) × Space l n (F.N j) => lift (F.P i) p.1
  let B := fun p : Space l n (F.N i) × Space l n (F.N j) => lift (F.P j) p.2
  have ha : ContinuousOn A S :=
    (liftCont _).comp continuousOn_fst (fun _ h => h.1.1.1.1)
  have hb : ContinuousOn B S :=
    (liftCont _).comp continuousOn_snd (fun _ h => h.2.1.1.1)
  let T := fun p : Space l n (F.N i) × Space l n (F.N j) =>
    ((p.1.1.1,p.1.2),(p.2.1.2,p.2.2))
  have ht : Continuous T := by unfold T; fun_prop
  have eq : {w | Matches F i j z w} = T '' {p ∈ S | A p = B p} := by
    ext w
    constructor
    · rintro ⟨c,hc,⟨ai,hi⟩,aj,hj⟩
      exact ⟨(firstArg z.1 w, secondArg w),
        ⟨⟨⟨ai,(congrArg Prod.snd hi).trans hc⟩,aj,(congrArg Prod.snd hj).trans hc⟩,
        hi.trans hj.symm⟩,rfl⟩
    · rintro ⟨⟨p,q⟩,⟨⟨⟨hp,hx⟩,hq,_⟩,e⟩,rfl⟩
      have ex : p.1.2 = z.1 := congrArg Prod.fst hx
      have ey : p.1.1 = q.1.1 := congrArg (fun c : Rel l n => c.1.1) e
      have ep : firstArg z.1 (T (p,q)) = p := Prod.ext (Prod.ext rfl ex.symm) rfl
      have eq : secondArg (T (p,q)) = q := Prod.ext (Prod.ext ey rfl) rfl
      change Matches F i j z (T (p,q))
      unfold Matches
      rw [ep,eq]
      exact ⟨_,hx,⟨hp,rfl⟩,hq,e.symm⟩
  rw [eq]
  exact (compactEq hs ha hb).image ht

private lemma windowExists (z : E n × E n) (hz : z.2 ≠ 0) :
    ∃ β, Window F i j z β := by
  let U := {w : Cross l n (F.N i) (F.N j) |
    firstArg z.1 w ∈ (F.P i).Ω ∧ secondArg w ∈ (F.P j).Ω}
  have ho : IsOpen U :=
    ((F.P i).rep.2.1.1.1.1.preimage
      (show Continuous (firstArg (l := l) (N := F.N i) (M := F.N j) z.1) by
        unfold firstArg; fun_prop)).inter
    ((F.P j).rep.2.1.1.1.1.preimage (by unfold secondArg; fun_prop))
  have sub : {w | Matches F i j z w} ⊆ U := by
    rintro w ⟨c,_,a,b⟩
    exact ⟨a.1.1.1,b.1.1.1⟩
  obtain ⟨K,hk,hsk,hku⟩ := exists_compact_between (compactMatches F i j z hz) ho sub
  obtain ⟨L,hl,hsl,hlk⟩ := exists_compact_between (compactMatches F i j z hz)
    isOpen_interior hsk
  obtain ⟨β,hβ,_,hs,he⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    isOpen_interior hl.isClosed hlk
  have ht : tsupport β ⊆ K := closure_minimal (hs ▸ interior_subset) hk.isClosed
  refine ⟨β,hβ,hk.of_isClosed_subset isClosed_closure ht,fun _ h => hku (ht h),?_⟩
  intro w hw
  filter_upwards [isOpen_interior.mem_nhds (hsl hw)] with v hv
  exact (he v).mp (interior_subset hv)

theorem windows : Expected.windows := by
  intro l n r X Y F C m _ _ z _ hz
  refine ⟨fun i j => compactMatches F i j z hz,?_⟩
  choose β hβ using fun i j => windowExists F i j z hz
  exact ⟨β,hβ⟩

end JointExpansions.AN19.Bolker.PrincipalDensity.ProbeCritical
