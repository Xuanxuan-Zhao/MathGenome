import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.C02_07
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.Canonical
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.Overlap
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.RelativeTime
import MathGenome.Internal.ODEDynamics.D13Unified.Ch05.Lifespan
import Batteries.Tactic.OpenPrivate

open Set Filter D13Unified
open scoped Topology
namespace FourVolumes.EQ02.C02_07
universe u v
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Type v} [NormedAddCommGroup P] [NormedSpace ℝ P]

private lemma sliceUnique (F : ParameterODE E P) (h : LocalStateLipschitz F.domain F.eval)
    (p : P) : TwoSidedLocalUniqueness (DomainSlice F.domain p) (FieldSlice F.eval p) := by
  apply LocalStateLipschitzOnTime.twoSidedLocalUniqueness (f := FieldSlice F.eval p)
    (F.atParameter p).isOpen_domain (F.atParameter p).continuousOn_eval
  rintro ⟨z, _⟩ hz
  obtain ⟨ht, A, ha, B, hb, D, hd, sub, box, L, hl, est⟩ := h (z,p) hz
  have hp : p ∈ D := mem_of_mem_nhds hd
  exact ⟨ht, A, ha, B, hb, univ, univ_mem, sub,
    fun q hq => box (a := (q.1,p)) ⟨hq.1,hp⟩, L, hl,
    fun t ht x hx y hy _ _ => est t ht x hx y hy p hp⟩

theorem openDomain : Types.openDomain.{u,v} := by
  intro E _ _ _ P _ _ _ F h
  have hl := (Canonical.parameter_lipschitz_iff F).mp h
  refine ⟨Ch05.OpenDomain.open_domain F hl, Ch05.OpenDomain.continuous_solutionMap F hl,
    Ch05.Lifespan.lowerSemicontinuous_upperEndpoint F hl,
    Ch05.Lifespan.upperSemicontinuous_lowerEndpoint F hl, ?_⟩
  intro s ξ p hs
  obtain ⟨_, hm, hb, _, _, he, _, _, hd⟩ :=
    Canonical.parameter_canonical F s ξ p (sliceUnique F h p) hs
  exact ⟨hm, hb, he, hd⟩

open private clamp from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.RelativeTime

theorem punctured : Types.punctured := by
  let F : ODE ℝ := ⟨{((1,0) : ℝ × ℝ)}ᶜ, isClosed_singleton.isOpen_compl,
    fun _ => 0, continuous_const⟩
  have zero : ∀ t x, F.eval t x = 0 := by
    intro t x
    simp [ODE.eval, F]
  have lip : LocalStateLipschitzOnTime univ F.domain F.eval := by
    rintro ⟨⟨s, ξ⟩, _⟩ hs
    obtain ⟨A, ha, B, hb, sub⟩ := mem_nhds_prod_iff.mp
      (F.isOpen_domain.mem_nhds (show (s,ξ) ∈ F.domain from hs))
    refine ⟨mem_univ _, A, mem_nhdsWithin_of_mem_nhds ha, B, hb, univ, univ_mem,
      subset_univ _, fun q hq => sub hq.1, 0, le_rfl, ?_⟩
    intros
    simp [zero]
  have hu := LocalStateLipschitzOnTime.twoSidedLocalUniqueness (f := F.eval) F.isOpen_domain F.continuousOn_eval lip
  have init : ∀ ξ, ((0 : ℝ), ξ) ∈ F.domain := by simp [F]
  have reaches (ξ : ℝ) (J : Set ℝ) (hj : SolutionInterval J) (hz : 0 ∈ J)
      (hg : ∀ t ∈ J, (t,ξ) ∈ F.domain) : ∀ t ∈ J, (t : EReal) < F.upperEndpoint 0 ξ := by
    obtain ⟨_, _, _, _, eq, large, _⟩ := Canonical.canonical F 0 ξ hu (init ξ)
    have ivp : ClassicalIVP F.domain F.eval J (fun _ => ξ) 0 ξ :=
      (ivp_iff_integral (f := F.eval) (x := fun _ => ξ) hj hz hg continuousOn_const F.continuousOn_eval).mpr (by simp [zero])
    intro t ht
    have ht' := (large _ _ ivp).1 ht
    rw [eq] at ht'
    exact ht'.2
  refine ⟨F, rfl, zero, lip, le_antisymm ?_ ?_, ?_⟩
  · obtain ⟨hm, hb, lo, _, eq, _⟩ := Canonical.canonical F 0 0 hu (init 0)
    by_contra! h
    have ht : (1 : ℝ) ∈ (F.maximalInterval 0 0).carrier := by
      rw [eq]
      exact ⟨lo.trans (by norm_num), by simpa using h⟩
    have e := (hm.1.rebase hb.1).2.2.2.2.2 1 ht
    simp only [zero, intervalIntegral.integral_zero, add_zero, hb.2] at e
    have bad := hm.1.2.1 1 ht
    rw [e] at bad
    exact bad rfl
  · by_contra! h
    obtain ⟨t, ht, ht'⟩ := EReal.exists_between_coe_real h
    have hJ : SolutionInterval (Iio (1 : ℝ)) :=
      ⟨ordConnected_Iio, ⟨0, by norm_num, -1, by norm_num, by norm_num⟩⟩
    exact ht.not_ge (reaches 0 _ hJ (show (0 : ℝ) < 1 by norm_num)
      (fun r hr => fun e => (ne_of_lt hr) (congrArg Prod.fst e))
      t (EReal.coe_lt_coe_iff.mp (by simpa using ht'))).le
  intro ξ hξ
  by_contra h
  obtain ⟨t, ht, _⟩ := EReal.exists_between_coe_real (lt_top_iff_ne_top.mpr h)
  exact ht.not_ge (reaches ξ univ ⟨ordConnected_univ, ⟨0, mem_univ _, 1, mem_univ _, zero_ne_one⟩⟩ (mem_univ _)
    (fun r _ e => hξ (congrArg Prod.snd e)) t (mem_univ _)).le

private lemma extendField {T : Set ℝ} {U : Set ((ℝ × E) × P)} {f : ℝ → E → P → E}
    (hT : SolutionInterval T) (ho : RelativeParameterDomain T U)
    (hf : ContinuousOn (fun z : (ℝ × E) × P => f z.1.1 z.1.2 z.2) U)
    (hl : LocalStateLipschitzWithin T U f) :
    ∃ F : ParameterODE E P, LocalStateLipschitz F.domain F.eval ∧
      (∀ z, z ∈ U ↔ z ∈ F.domain ∧ z.1.1 ∈ T) ∧
      ∀ t x p, ((t,x),p) ∈ U → F.eval t x p = f t x p := by
  obtain ⟨r, hr, er, _, _, near⟩ := clamp hT
  let R : (ℝ × E) × P → (ℝ × E) × P := fun z => ((r z.1.1,z.1.2),z.2)
  have cr : Continuous R :=
    ((hr.comp continuous_fst.fst).prodMk continuous_fst.snd).prodMk continuous_snd
  let V := interior (R ⁻¹' U)
  have mv : MapsTo R V U := show V ⊆ R ⁻¹' U from interior_subset
  let F : ParameterODE E P := ⟨V, isOpen_interior,
    fun z => f (r z.val.1.1) z.val.1.2 z.val.2,
    continuousOn_iff_continuous_domRestrict.mp (hf.comp cr.continuousOn mv)⟩
  have eq : ∀ z, z ∈ U ↔ z ∈ F.domain ∧ z.1.1 ∈ T := by
    intro z
    constructor
    · intro hz
      have ht := (ho.1 hz).1.1
      refine ⟨mem_interior_iff_mem_nhds.mpr ?_, ht⟩
      have td : Tendsto R (𝓝 z) (𝓝[(T ×ˢ univ) ×ˢ univ] z) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · simpa [R, er ht] using cr.tendsto z
        filter_upwards [(continuous_fst.fst.tendsto z).eventually (near _ ht)] with w hw
        exact ⟨⟨hw, mem_univ _⟩, mem_univ _⟩
      exact td (ho.2 z hz)
    · rintro ⟨hv,ht⟩
      simpa [R, er ht] using mv hv
  have ev (t x p) (h : ((t,x),p) ∈ F.domain) : F.eval t x p = f (r t) x p :=
    Canonical.parameter_eval_mem F t x p h
  refine ⟨F, ?_, eq, ?_⟩
  · intro z hz
    obtain ⟨_, A, ha, B, hb, D, hd, _, box, L, hL, bound⟩ := hl (R z) (mv hz)
    have td : Tendsto r (𝓝 z.1.1) (𝓝[T] (r z.1.1)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨hr.tendsto _, ?_⟩
      have c : Continuous (fun t : ℝ => ((t,z.1.2),z.2)) :=
        (continuous_id.prodMk continuous_const).prodMk continuous_const
      filter_upwards [(c.tendsto z.1.1).eventually (F.isOpen_domain.mem_nhds hz)] with t ht
      exact (ho.1 (mv ht)).1.1
    have ma : MapsTo r (interior (r ⁻¹' A)) A := show interior (r ⁻¹' A) ⊆ r ⁻¹' A from interior_subset
    let W := (interior (r ⁻¹' A) ×ˢ interior B) ×ˢ interior D
    have sub : W ⊆ F.domain := by
      refine interior_maximal ?_ ((isOpen_interior.prod isOpen_interior).prod isOpen_interior)
      intro w hw
      exact box (a := R w) ⟨⟨ma hw.1.1, interior_subset hw.1.2⟩, interior_subset hw.2⟩
    refine ⟨mem_univ _, _, mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.mpr (td ha)),
      _, interior_mem_nhds.mpr hb, _, interior_mem_nhds.mpr hd, subset_univ _, sub, L, hL, ?_⟩
    intro t ht x hx y hy p hp
    rw [ev t x p (sub ⟨⟨ht,hx⟩,hp⟩), ev t y p (sub ⟨⟨ht,hy⟩,hp⟩)]
    exact bound _ (ma ht) _ (interior_subset hx) _ (interior_subset hy) _
      (interior_subset hp)
  intro t x p h
  obtain ⟨hv,ht⟩ := (eq _).mp h
  rw [ev t x p hv, show r t = t from er ht]

private lemma changeField {U V : Set (ℝ × E)} {f g : ℝ → E → E} {I : Set ℝ} {x : ℝ → E}
    (h : ClassicalSolution U f I x) (hg : GraphIn V I x)
    (he : ∀ t ∈ I, g t (x t) = f t (x t)) : ClassicalSolution V g I x := by
  refine ⟨h.1, hg, h.2.2.1, h.2.2.2.1.congr (fun t ht => he t ht), ?_⟩
  intro t ht
  rw [he t ht]
  exact h.2.2.2.2 t ht

private lemma interNontrivial {T I : Set ℝ} {s : ℝ}
    (hT : SolutionInterval T) (hs : s ∈ T) (hi : I ∈ 𝓝 s) : (I ∩ T).Nontrivial := by
  obtain ⟨a,b,⟨ha,hb⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hi
  obtain ⟨t,ht,ne⟩ := hT.2.exists_ne s
  refine ⟨s, ⟨mem_of_mem_nhds hi, hs⟩, ?_⟩
  rcases ne.lt_or_gt with h|h
  · obtain ⟨r,hr,rs⟩ := exists_between (max_lt ha h)
    exact ⟨r, ⟨sub ⟨(le_max_left _ _).trans_lt hr, rs.trans hb⟩,
      hT.1.out ht hs ⟨(le_max_right _ _).trans hr.le, rs.le⟩⟩, rs.ne'⟩
  obtain ⟨r,sr,hr⟩ := exists_between (lt_min hb h)
  exact ⟨r, ⟨sub ⟨ha.trans sr, hr.trans_le (min_le_left _ _)⟩,
    hT.1.out hs ht ⟨sr.le, hr.le.trans (min_le_right _ _)⟩⟩, sr.ne⟩

theorem relative : Types.relative.{u,v} := by
  intro E _ _ _ P _ _ _ T U f hT ho hf hl
  obtain ⟨F, lip, eq, ev⟩ := extendField hT ho hf hl
  let j : T × ((T × E) × P) → ℝ × ((ℝ × E) × P) :=
    fun q => (q.1.val, ((q.2.1.1.val, q.2.1.2), q.2.2))
  have cj : Continuous j := by unfold j; fun_prop
  have op := (openDomain F lip).1.preimage cj
  suffices he : {q : T × ((T × E) × P) | ∃ I x,
      MaximalClassicalSolution (DomainSlice U q.2.2) (FieldSlice f q.2.2) I x ∧
      BasedAt I x q.2.1.1.val q.2.1.2 ∧ q.1.val ∈ I} = j ⁻¹' solutionDomain F by
    rw [he]
    exact op
  ext ⟨t,⟨⟨s,ξ⟩,p⟩⟩
  have up {I x} (hx : ClassicalSolution (DomainSlice U p) (FieldSlice f p) I x) :
      ClassicalSolution (DomainSlice F.domain p) (FieldSlice F.eval p) I x :=
    changeField hx (fun r hr => ((eq ((r,x r),p)).mp (hx.2.1 r hr)).1)
      (fun r hr => ev r (x r) p (hx.2.1 r hr))
  constructor
  · rintro ⟨I,x,hm,hb,ht⟩
    have hs : ((s.val,ξ),p) ∈ F.domain := by
      rw [← show x s.val = ξ from hb.2]
      exact (up hm.1).2.1 _ hb.1
    obtain ⟨_,_,_,_,_,_,large,_⟩ :=
      Canonical.parameter_canonical F s ξ p (sliceUnique F lip p) hs
    exact ⟨hs, (large _ _ ⟨up hm.1,hb⟩).1 ht⟩
  intro h
  change (t.val, ((s.val,ξ),p)) ∈ solutionDomain F at h
  obtain ⟨_,hm,hb,_,_,_,large,_⟩ :=
    Canonical.parameter_canonical F s ξ p (sliceUnique F lip p) h.1
  let I := lifespan F s ξ p
  let x := F.solutionCurve s ξ p
  have hn : (I ∩ T).Nontrivial := interNontrivial hT s.property
    ((F.maximalInterval s ξ p).isOpen.mem_nhds hb.1)
  have hx := hm.1.restrict (J := I ∩ T) ⟨hm.1.1.1.inter hT.1, hn⟩ inter_subset_left
  have hg : GraphIn (DomainSlice U p) (I ∩ T) x :=
    fun r hr => (eq ((r,x r),p)).mpr ⟨hx.2.1 r hr, hr.2⟩
  refine ⟨I ∩ T,x,⟨changeField hx hg (fun r hr => (ev r _ p (hg r hr)).symm), ?_⟩,
    ⟨⟨hb.1,s.property⟩,hb.2⟩, ⟨h.2,t.property⟩⟩
  intro J y hy ex
  have hs : s.val ∈ I ∩ T := ⟨hb.1,s.property⟩
  have sub := (large J y ⟨up hy,ex.1 hs,(ex.2 hs).trans hb.2⟩).1
  exact fun r hr => ⟨sub hr, ((eq ((r,y r),p)).mp (hy.2.1 r hr)).2⟩

end FourVolumes.EQ02.C02_07
