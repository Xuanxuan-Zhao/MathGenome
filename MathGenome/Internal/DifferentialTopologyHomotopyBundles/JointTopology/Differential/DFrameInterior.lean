import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DFrameInterior
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DFrameBoundary
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DDiskFill
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DTransport

noncomputable section
namespace JointTopology.DFrameInterior
open SmoothManifolds FrameBoundary DiskCollar DiskFill DDiskFill DFrameBoundary
  Set Filter Topology Module MeasureTheory DJetTest
open scoped ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {d : ℕ} {U V : Set Plane} {ψ : Plane → W d}

/-- On the moving region, bad constant corrections are parametrized by a point,
a tangent vector and k coefficients. Their image is null by Sard. -/
theorem avoid {k : ℕ} (hk : k + 4 < (d+1)+(d+1))
    (ho : IsOpen U) (hψ : ContDiffOn ℝ ∞ ψ U)
    (X : Plane → Fin k → W d) (hx : ContDiffOn ℝ ∞ X U)
    (a : Plane → W d) (ha : ContDiff ℝ ∞ a)
    (ρ : Plane → ℝ) (hρ : ContDiff ℝ ∞ ρ) :
    ∃ v : W d, ∀ p ∈ U, ρ p ≠ 0 →
      normalMap ψ p (a p + ρ p • v) ∉ Submodule.span ℝ (range (normalMap ψ p ∘ X p)) := by
  let D := U ∩ {p | ρ p ≠ 0}
  have hd : IsOpen D := ho.inter (isOpen_ne_fun hρ.continuous continuous_const)
  let H (z : Plane × Plane × (Fin k → ℝ)) :=
    (ρ z.1)⁻¹ • ((∑ i, z.2.2 i • X z.1 i) + fderiv ℝ ψ z.1 z.2.1 - a z.1)
  have hh : ContDiffOn ℝ ∞ H (Prod.fst ⁻¹' D) := by
    intro z hz
    have hp := ho.mem_nhds hz.1
    have ht := (hψ.contDiffAt hp).fderiv_right (m := ∞) (by simp)
    apply ContDiffAt.contDiffWithinAt
    refine (((hρ.contDiffAt.inv hz.2).comp z contDiffAt_fst)).smul
      ((ContDiffAt.sum (fun i _ => ?_) |>.add ((ht.comp z contDiffAt_fst).clm_apply
        (contDiffAt_fst.comp z contDiffAt_snd))).sub (ha.contDiffAt.comp z contDiffAt_fst))
    exact (contDiffAt_pi.mp (contDiffAt_snd.comp z contDiffAt_snd) i).smul
      ((contDiffAt_pi.mp (hx.contDiffAt hp) i).comp z contDiffAt_fst)
  have hn := critical_null (hd.preimage continuous_fst) hh
  obtain ⟨y,hy⟩ := (show ∃ y, y ∉ (coord (W d) ∘ H) ''
      {z ∈ Prod.fst ⁻¹' D | ¬ Function.Surjective (fderiv ℝ H z)} from by
    by_contra! he
    exact (volume.measure_pos_of_mem_nhds (x := coord (W d) 0) (Eventually.of_forall he)).ne' hn)
  let v := (coord (W d)).symm y
  refine ⟨v,fun p hp he hm => ?_⟩
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hm
  have hker : a p + ρ p • v - ∑ i, c i • X p i ∈ LinearMap.ker (normalMap ψ p) := by
    rw [LinearMap.mem_ker,map_sub,map_sum,sub_eq_zero]
    simpa [Function.comp_def] using hc.symm
  unfold normalMap at hker
  rw [Submodule.ker_mkQ] at hker
  obtain ⟨u,hu⟩ := hker
  change fderiv ℝ ψ p u = _ at hu
  apply hy
  refine ⟨(p,u,c),⟨⟨hp,he⟩,fun hs => ?_⟩,?_⟩
  · have hl := LinearMap.finrank_le_finrank_of_surjective
      (f := (fderiv ℝ H (p,u,c)).toLinearMap) hs
    simp [finrank_prod,W,World,ModelData.Euclidean] at hl
    omega
  · change coord (W d) ((ρ p)⁻¹ • ((∑ i, c i • X p i) + fderiv ℝ ψ p u - a p)) = y
    rw [hu,add_sub_cancel,add_sub_cancel_left,inv_smul_smul₀ he]
    exact (coord (W d)).apply_symm_apply y

theorem split {k : ℕ} (p : Plane) (A : Fin (k+1) → W d) :
    LinearIndependent ℝ (normalMap ψ p ∘ A) ↔
    LinearIndependent ℝ (normalMap ψ p ∘ (A ∘ Fin.succ)) ∧
    normalMap ψ p (A 0) ∉ Submodule.span ℝ (range (normalMap ψ p ∘ (A ∘ Fin.succ))) := by
  rw [show normalMap ψ p ∘ A = (Fin.cons (normalMap ψ p (A 0))
    (normalMap ψ p ∘ (A ∘ Fin.succ)) : Fin (k+1) → _) by
      funext i; cases i using Fin.cases <;> simp, linearIndependent_finCons]

theorem extendFirst (hd : 2 ≤ d) (ho : IsOpen U) (hψ : ContDiffOn ℝ ∞ ψ U)
    (hv : IsOpen V) (hr : rim ⊆ V) {k : ℕ} (hk : k ≤ d)
    (A : Plane → Fin k → W d) (ha : ContDiffOn ℝ ∞ A V)
    (hi : ∀ p ∈ V, LinearIndependent ℝ (normalMap ψ p ∘ A p)) :
    ∃ F : Plane → Fin k → W d, ContDiffOn ℝ ∞ F U ∧ F =ᶠ[𝓝ˢ rim] A ∧
      ∀ p ∈ U, LinearIndependent ℝ (normalMap ψ p ∘ F p) := by
  induction k with
  | zero =>
    exact ⟨0,contDiffOn_const,Eventually.of_forall fun _ => funext fun i => i.elim0,
      fun _ _ => linearIndependent_empty_type⟩
  | succ k ih =>
    let X := fun p => A p ∘ Fin.succ
    have hx : ContDiffOn ℝ ∞ X V := by
      intro p hp
      exact contDiffWithinAt_pi.mpr fun i => contDiffWithinAt_pi.mp (ha p hp) i.succ
    obtain ⟨Y,hy,ey,iy⟩ := ih (by omega) X hx (fun p hp => ((split p _).mp (hi p hp)).1)
    obtain ⟨K,⟨hn,hc⟩,hs⟩ := DDiskCollar.compact_rim.nhdsSet_basis_isCompact.mem_iff.mp
      (inter_mem (hv.mem_nhdsSet.mpr hr) ey)
    obtain ⟨a,sa,ea⟩ := cutoff hv hc (fun p hp => (hs hp).1)
      (ψ := fun p => A p 0) (fun p hp => contDiffWithinAt_pi.mp (ha p hp) 0)
    obtain ⟨ρ,sρ,_,eρ,_⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
      hc.isClosed.isOpen_compl isClosed_empty (empty_subset _)
    obtain ⟨v,hv'⟩ := avoid (by omega) ho hψ Y hy a sa ρ sρ
    let F : Plane → Fin (k+1) → W d := fun p => Fin.cons (a p + ρ p • v) (Y p)
    have eq (p) (hp : p ∈ K) : F p = A p := by
      have hz : ρ p = 0 := by
        by_contra h
        exact (show p ∈ Kᶜ by rw [← eρ]; exact h) hp
      funext i
      cases i using Fin.cases with
      | zero => simp [F,hz,ea hp]
      | succ i => simpa [F,X] using congrFun (show Y p = X p from (hs hp).2) i
    refine ⟨F,?_,Eventually.mono hn eq,fun p hp => ?_⟩
    · intro p hp
      apply contDiffWithinAt_pi.mpr
      intro i
      cases i using Fin.cases with
      | zero => simp only [F,Fin.cons_zero]; exact (sa.add (sρ.smul (contDiff_const (c := v)))).contDiffWithinAt (x := p)  (s := U)
      | succ i => simpa only [F,Fin.cons_succ] using contDiffWithinAt_pi.mp (hy p hp) i
    by_cases h : p ∈ K
    · rw [eq p h]; exact hi p (hs h).1
    have hn' : ρ p ≠ 0 := by change p ∈ Function.support ρ; rwa [eρ]
    rw [split,show F p ∘ Fin.succ = Y p by funext i; simp [F]]
    exact ⟨iy p hp,by simpa only [F,Fin.cons_zero] using hv' p hp hn'⟩

section
variable {E ι κ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Fintype ι]

theorem projector (X : Plane → ι → E) (ho : IsOpen U)
    (hx : ContDiffOn ℝ ∞ X U) (hi : ∀ p ∈ U, LinearIndependent ℝ (X p)) :
    ∃ P : Plane → E →L[ℝ] E, ContDiffOn ℝ ∞ P U ∧
      ∀ p ∈ U, (∀ x, P p x ∈ Submodule.span ℝ (range (X p))) ∧
        ∀ x ∈ Submodule.span ℝ (range (X p)), P p x = x := by
  let H := EuclideanSpace ℝ (Fin (finrank ℝ E))
  let e : E ≃L[ℝ] H := ContinuousLinearEquiv.ofFinrankEq (by simp [H])
  let r := Fintype.equivFin ι
  let b (p : Plane) := e ∘ X p ∘ r.symm
  let K := fun p => Submodule.span ℝ (range (b p))
  have hb (p) (hp : p ∈ U) : LinearIndependent ℝ (b p) :=
    ((hi p hp).comp _ r.symm.injective).map' e.toLinearEquiv.toLinearMap
      (LinearMap.ker_eq_bot.mpr e.injective)
  obtain ⟨⟨O,hO,hu,Q,hq,eq⟩,_⟩ := Transport.projectionOfBasis U K (Fintype.card ι) (by
    intro p hp
    refine ⟨U,ho,hp,fun i q => b q i,fun i q h => ?_,fun q h => ⟨Basis.span (hb q h.1),?_⟩⟩
    · exact e.contDiff.contDiffAt.comp_contDiffWithinAt q (contDiffWithinAt_pi.mp (hx q h) _)
    · intro i; exact Basis.coe_span_apply (hb q h.1) i)
  have mem (p : Plane) (x : E) : e x ∈ K p ↔ x ∈ Submodule.span ℝ (range (X p)) := by
    change e.toLinearEquiv.toLinearMap x ∈ Submodule.span ℝ
      (range (e.toLinearEquiv.toLinearMap ∘ X p ∘ r.symm)) ↔ _
    rw [range_comp,r.symm.surjective.range_comp,← Submodule.map_span]
    constructor
    · rintro ⟨y,hy,he⟩; rwa [← show y = x from e.injective he]
    · exact fun h => ⟨x,h,rfl⟩
  refine ⟨fun p => e.symm.toContinuousLinearMap.comp (Q p |>.comp e.toContinuousLinearMap),
    fun p hp => ?_,fun p hp => ?_⟩
  · exact contDiffWithinAt_const.clm_comp ((hq.mono hu p hp).clm_comp contDiffWithinAt_const)
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,eq p hp]
  constructor
  · intro x
    rw [← mem,e.apply_symm_apply]
    exact (K p).starProjection_apply_mem _
  · intro x h
    rw [Submodule.starProjection_eq_self_iff.mpr ((mem p x).mpr h),e.symm_apply_apply]

theorem transfer {X Y : ι → E} {B : κ → E} (h : LinearIndependent ℝ (Sum.elim X B))
    (hy : LinearIndependent ℝ Y) (L : E →L[ℝ] E) (hl : Function.Injective L)
    (hm : ∀ x ∈ Submodule.span ℝ (range X), L x ∈ Submodule.span ℝ (range Y)) :
    LinearIndependent ℝ (Sum.elim Y (L ∘ B)) := by
  have hi := h.map' L.toLinearMap (LinearMap.ker_eq_bot.mpr hl)
  rw [show L.toLinearMap ∘ Sum.elim X B = Sum.elim (L ∘ X) (L ∘ B) by
    funext i; cases i <;> rfl] at hi
  obtain ⟨hx,hb,hd⟩ := linearIndependent_sum.mp hi
  change LinearIndependent ℝ (L ∘ X) at hx
  change Disjoint (Submodule.span ℝ (range (L ∘ X))) (Submodule.span ℝ (range (L ∘ B))) at hd
  have he : Submodule.span ℝ (range (L ∘ X)) = Submodule.span ℝ (range Y) := by
    apply Submodule.eq_of_le_of_finrank_eq
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact hm _ (Submodule.subset_span (mem_range_self i))
    · rw [finrank_span_eq_card hx,finrank_span_eq_card hy]
  rw [he] at hd
  exact hy.sum_type hb hd
end

def vert (t : unitInterval) (p : Plane) : Plane :=
  beta p.1 + t.val • (p - beta p.1)

theorem graph_mem (p : Plane) (hp : p ∈ lens) : p.1 ∈ Icc (0:ℝ) 1 := by
  have h : p.1 * (p.1 - 1) ≤ 0 := hp.1.trans hp.2
  constructor <;> nlinarith [sq_nonneg p.1,sq_nonneg (p.1-1)]

theorem vert_mem (t : unitInterval) (p : Plane) (hp : p ∈ lens) : vert t p ∈ lens := by
  have h : height p.1 ≤ p.2 := hp.1
  have h' : p.2 ≤ 0 := hp.2
  simp only [lens,mem_ofPred_eq,vert,beta,Prod.fst_add,Prod.snd_add,Prod.smul_fst,
    Prod.smul_snd,Prod.fst_sub,Prod.snd_sub,smul_eq_mul,sub_self,mul_zero,add_zero]
  constructor <;> nlinarith [t.property.1,t.property.2]

theorem smoothVert (t : unitInterval) : ContDiff ℝ ∞ (vert t) := by
  unfold vert beta height; fun_prop

theorem subdivision {R : unitInterval × unitInterval → Prop}
    (h : ∀ t, ∀ᶠ z in 𝓝 (t,t), R z) (Q : unitInterval → Prop)
    (h0 : Q 0) (hs : ∀ s t, R (s,t) → Q s → Q t) : Q 1 := by
  have localR (t : unitInterval) : ∃ O : Set unitInterval, IsOpen O ∧ t ∈ O ∧
      ∀ s ∈ O, ∀ u ∈ O, R (s,u) := by
    obtain ⟨A,ha,B,hb,hh⟩ := mem_nhds_prod_iff.mp (h t)
    exact ⟨interior A ∩ interior B,isOpen_interior.inter isOpen_interior,
      ⟨mem_interior_iff_mem_nhds.mpr ha,mem_interior_iff_mem_nhds.mpr hb⟩,
      fun s h1 u h2 => hh ⟨interior_subset h1.1,interior_subset h2.2⟩⟩
  choose O ho hm he using localR
  obtain ⟨t,ht,mt,⟨n,hn⟩,hc⟩ := exists_monotone_Icc_subset_open_cover_unitInterval ho
    (fun x _ => mem_iUnion.mpr ⟨x,hm x⟩)
  rw [← hn n le_rfl]
  clear hn
  induction n with
  | zero => rwa [ht]
  | succ n ih =>
    obtain ⟨i,hi⟩ := hc n
    have hle := mt (Nat.le_succ n)
    exact hs _ _ (he i _ (hi (left_mem_Icc.mpr hle)) _ (hi (right_mem_Icc.mpr hle))) ih

def graph := beta '' Icc 0 1

theorem compactGraph : IsCompact graph :=
  isCompact_Icc.image (by unfold beta height; fun_prop)

theorem graphLens : graph ⊆ lens := fun _ h => rimLens (Or.inr h)

section
variable {E ι κ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Fintype ι] [Fintype κ]

/-- Transport using I + P(t) - P(s) for successive subdivision points.
This is the identity along constant paths and carries the fixed span onto
the next fixed span, hence induces an isomorphism on the quotients. -/
theorem vertical (X : Plane → ι → E) (ho : IsOpen U) (hu : lens ⊆ U)
    (hx : ContDiffOn ℝ ∞ X U) (hi : ∀ p ∈ U, LinearIndependent ℝ (X p))
    (B : Plane → κ → E) (hb : ContDiff ℝ ∞ B)
    (hB : ∀ p ∈ graph, LinearIndependent ℝ (Sum.elim (X p) (B p))) :
    ∃ G : Plane → κ → E, ContDiff ℝ ∞ G ∧ EqOn G B graph ∧
      ∀ p ∈ lens, LinearIndependent ℝ (Sum.elim (X p) (G p)) := by
  obtain ⟨P,hP,proj⟩ := projector X ho hx hi
  obtain ⟨D,sd,ed⟩ := cutoff ho compactLens hu hP
  let L (s t : unitInterval) (p : Plane) : E →L[ℝ] E :=
    ContinuousLinearMap.id ℝ E + (D (vert t p) - D (vert s p))
  let R := fun z : unitInterval × unitInterval => ∀ p ∈ lens, Function.Injective (L z.1 z.2 p)
  have diag (t : unitInterval) : ∀ᶠ z in 𝓝 (t,t), R z := by
    apply compactLens.eventually_forall_of_forall_eventually
    intro p _
    have hc : Continuous (fun z : (unitInterval × unitInterval) × Plane =>
        L z.1.1 z.1.2 z.2) := by
      have hd := sd.continuous
      unfold L vert beta height
      fun_prop
    refine (hc.tendsto ((t,t),p)).eventually (ContinuousLinearMap.isOpen_injective.eventually_mem ?_)
    change Function.Injective (L t t p)
    simp [L]
    exact Function.injective_id
  let Q (t : unitInterval) := ∃ G : Plane → κ → E, ContDiff ℝ ∞ G ∧ EqOn G B graph ∧
    ∀ p ∈ lens, LinearIndependent ℝ (Sum.elim (X (vert t p)) (G p))
  have start : Q 0 := by
    refine ⟨B ∘ vert 0,hb.comp (smoothVert _),?_,fun p hp => hB _ ?_⟩
    · rintro _ ⟨t,ht,rfl⟩
      simp [vert,beta]
    · exact ⟨p.1,graph_mem p hp,by simp [vert]⟩
  have step (s t) (h : R (s,t)) : Q s → Q t := by
    rintro ⟨G,sg,eg,ig⟩
    refine ⟨fun p => L s t p ∘ G p,?_,?_,fun p hp => ?_⟩
    · have sl : ContDiff ℝ ∞ (L s t) :=
        contDiff_const.add ((sd.comp (smoothVert t)).sub (sd.comp (smoothVert s)))
      exact contDiff_pi.mpr fun i => sl.clm_apply (contDiff_pi.mp sg i)
    · intro p hp
      rw [← eg hp]
      obtain ⟨u,_,rfl⟩ := hp
      funext i
      simp [L,vert,beta]
    · refine transfer (ig p hp) (hi _ (hu (vert_mem t p hp))) (L s t p) (h p hp) ?_
      intro x hxs
      have hs := vert_mem s p hp
      have ht := vert_mem t p hp
      simp only [L,add_apply,ContinuousLinearMap.id_apply,
        sub_apply,ed hs,ed ht,(proj _ (hu hs)).2 x hxs,
        add_sub_cancel]
      exact (proj _ (hu ht)).1 x
  obtain ⟨G,sg,eg,ig⟩ := subdivision diag Q start step
  exact ⟨G,sg,eg,fun p hp => by simpa [vert] using ig p hp⟩

/-- Restore the prescribed ambient lifts near the graph. Compactness of the
weight interval gives one neighborhood valid for every blend. -/
theorem relativeCompletion (X : Plane → ι → E) (ho : IsOpen U) (hu : lens ⊆ U)
    (hx : ContDiffOn ℝ ∞ X U) (hi : ∀ p ∈ U, LinearIndependent ℝ (X p))
    (B : Plane → κ → E) (hv : IsOpen V) (hr : graph ⊆ V) (hb : ContDiffOn ℝ ∞ B V)
    (hB : ∀ p ∈ graph, LinearIndependent ℝ (Sum.elim (X p) (B p))) :
    ∃ G : Plane → κ → E, ContDiff ℝ ∞ G ∧ G =ᶠ[𝓝ˢ graph] B ∧
      ∀ p ∈ lens, LinearIndependent ℝ (Sum.elim (X p) (G p)) := by
  obtain ⟨K,⟨hn,hk⟩,hs⟩ := compactGraph.nhdsSet_basis_isCompact.mem_iff.mp
    (hv.mem_nhdsSet.mpr hr)
  obtain ⟨C,sc,ec⟩ := cutoff hv hk hs hb
  have ic (p) (hp : p ∈ graph) : LinearIndependent ℝ (Sum.elim (X p) (C p)) := by
    rw [ec (subset_of_mem_nhdsSet hn hp)]
    exact hB p hp
  obtain ⟨G,sg,eg,ig⟩ := vertical X ho hu hx hi C sc ic
  let J (p : Plane) (w : ℝ) := G p + w • (C p - G p)
  let S := {p | ∀ w ∈ Icc (0:ℝ) 1, LinearIndependent ℝ (Sum.elim (X p) (J p w))}
  have hS : graph ⊆ interior S := by
    intro p hp
    apply mem_interior_iff_mem_nhds.mpr
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro w _
    let Y (z : Plane × ℝ) := Sum.elim (X z.1) (J z.1 z.2)
    have cy : ContinuousAt Y (p,w) := by
      have cj : Continuous (fun z : Plane × ℝ => J z.1 z.2) :=
        (sg.continuous.comp continuous_fst).add (continuous_snd.smul
          ((sc.continuous.comp continuous_fst).sub (sg.continuous.comp continuous_fst)))
      apply continuousAt_pi.mpr
      rintro (i|j)
      · exact (continuousAt_pi.mp (hx.contDiffAt
          (ho.mem_nhds (hu (graphLens hp)))).continuousAt i).comp (continuousAt_fst (p := (p,w)))
      · exact continuousAt_pi.mp cj.continuousAt j
    have iy : LinearIndependent ℝ (Y (p,w)) := by simpa [Y,J,eg hp] using ic p hp
    exact cy.eventually iy.eventually
  obtain ⟨T,⟨ht,ct⟩,st⟩ := compactGraph.nhdsSet_basis_isCompact.mem_iff.mp
    (isOpen_interior.mem_nhdsSet.mpr hS)
  obtain ⟨η,sη,rη,eη,oη⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    isOpen_interior ct.isClosed st
  refine ⟨fun p => J p (η p),sg.add (sη.smul (sc.sub sg)),?_,fun p hp => ?_⟩
  · filter_upwards [ht,hn] with p h k
    simp [J,(oη p).mp h,ec k]
  by_cases he : η p = 0
  · simpa [J,he] using ig p hp
  have h : p ∈ interior S := by rw [← eη]; exact he
  exact (show p ∈ S from interior_subset h) _ (rη (mem_range_self p))

omit [FiniteDimensional ℝ E] in
theorem openCompletion (X : Plane → ι → E) (ho : IsOpen U) (hu : lens ⊆ U)
    (hx : ContDiffOn ℝ ∞ X U) (G : Plane → κ → E) (sg : ContDiff ℝ ∞ G)
    (ig : ∀ p ∈ lens, LinearIndependent ℝ (Sum.elim (X p) (G p))) :
    ∃ O : Set Plane, IsOpen O ∧ lens ⊆ O ∧ O ⊆ U ∧
      ∀ p ∈ O, LinearIndependent ℝ (Sum.elim (X p) (G p)) := by
  let Y := fun p => Sum.elim (X p) (G p)
  refine ⟨interior {p ∈ U | LinearIndependent ℝ (Y p)},isOpen_interior,?_,
    fun _ h => (interior_subset h).1,fun _ h => (interior_subset h).2⟩
  intro p hp
  have h := ho.mem_nhds (hu hp)
  have cy : ContinuousAt Y p := by
    apply continuousAt_pi.mpr
    rintro (i|j)
    · exact continuousAt_pi.mp (hx.contDiffAt h).continuousAt i
    · exact continuousAt_pi.mp sg.continuous.continuousAt j
  exact mem_interior_iff_mem_nhds.mpr (inter_mem h (cy.eventually (ig p hp).eventually))
end

theorem assemble {p : Plane} (hi : Function.Injective (fderiv ℝ ψ p))
    (A B : Columns d) (h : LinearIndependent ℝ (normalMap ψ p ∘ Sum.elim A B)) :
    LinearIndependent ℝ (Sum.elim (fixedCols ψ p A) B) := by
  let e : Fixed d ⊕ Fin d ≃ (Fin d ⊕ Fin d) ⊕ TwoIdx :=
    (Equiv.sumAssoc _ _ _).trans ((Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _)).trans
      (Equiv.sumAssoc _ _ _).symm)
  have he : Sum.elim (fixedCols ψ p A) B =
      Sum.elim (Sum.elim A B) (fderiv ℝ ψ p ∘ planarBasis) ∘ e := by
    funext i
    rcases i with (i|i)|i <;> rfl
  rw [he]
  exact ((normal_iff planarBasis _ hi _).mp h).comp _ e.injective

theorem quotientBasis {p : Plane} (hi : Function.Injective (fderiv ℝ ψ p))
    (A B : Columns d) (h : LinearIndependent ℝ (Sum.elim (fixedCols ψ p A) B)) :
    let C := normalMap ψ p ∘ Sum.elim A B
    LinearIndependent ℝ C ∧ Submodule.span ℝ (range C) = ⊤ := by
  have hc : Completes ⊤ (fixedCols ψ p A) B := by
    refine ⟨h,Submodule.eq_of_le_of_finrank_eq le_top ?_⟩
    rw [finrank_span_eq_card h,finrank_top]
    simp [Fixed,TwoIdx,OneIdx,W,World,ModelData.Euclidean]
    omega
  obtain ⟨hl,hs⟩ := complementary_of_full hi hc
  let e := Equiv.sumComm (Fin d) (Fin d)
  have he : normalMap ψ p ∘ Sum.elim A B = (normalMap ψ p ∘ Sum.elim B A) ∘ e := by
    funext i; cases i <;> rfl
  dsimp only
  rw [he,e.surjective.range_comp]
  exact ⟨hl.comp _ e.injective,hs⟩

theorem extend : FrameInterior.extensionType := by
  intro d hd U V ψ A B ho hu hψ hi hv hr ha hb ia ib
  obtain ⟨F,sf,ef,if'⟩ := extendFirst hd ho hψ hv hr le_rfl A ha ia
  let X (p : Plane) := fixedCols ψ p (F p)
  have sx : ContDiffOn ℝ ∞ X U := by
    intro p hp
    apply contDiffWithinAt_pi.mpr
    rintro (i|j)
    · exact contDiffWithinAt_pi.mp (sf p hp) i
    · exact (((hψ.contDiffAt (ho.mem_nhds hp)).fderiv_right (m := ∞) (by simp)).clm_apply
        (contDiffAt_const (c := planarBasis j))).contDiffWithinAt
  have ix (p) (hp : p ∈ U) : LinearIndependent ℝ (X p) :=
    (normal_iff planarBasis _ (hi p hp) _).mp (if' p hp)
  have ig : ∀ p ∈ graph, LinearIndependent ℝ (Sum.elim (X p) (B p)) := by
    rintro _ ⟨t,ht,rfl⟩
    apply assemble (hi _ (hu (graphLens ⟨t,ht,rfl⟩)))
    have he : F (beta t) = A (beta t) :=
      (ef.filter_mono (nhds_le_nhdsSet (show beta t ∈ rim from Or.inr ⟨t,ht,rfl⟩))).self_of_nhds
    rw [he]
    exact ib t ht
  obtain ⟨G,sg,eg,hg⟩ := relativeCompletion X ho hu sx ix B hv (fun _ h => hr (Or.inr h)) hb ig
  obtain ⟨O,hO,hL,hs,h⟩ := openCompletion X ho hu sx G sg hg
  exact ⟨O,F,G,hO,hL,hs,sf.mono hs,sg.contDiffOn,ef,eg,
    fun p hp => quotientBasis (hi p (hs hp)) _ _ (h p hp)⟩

end JointTopology.DFrameInterior
