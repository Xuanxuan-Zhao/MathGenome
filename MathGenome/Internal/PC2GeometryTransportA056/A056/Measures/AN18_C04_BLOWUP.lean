import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.AN18_C04_BLOWUP
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.PerimeterLimit
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.BVJumps
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal RealInnerProductSpace CompactlySupported
namespace A056
namespace Blowup
open PerimeterLimit PerimeterScaling
open private Rigidity.off_plane from MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.HalfSpaceRigidity

lemma estimates {n : ℕ} [NeZero n] {Ω s : Set (E n)} {μ : Measure Ω} {ν : Ω → E n}
    (ho : IsOpen Ω) (hs : HasLocallyFinitePerimeter Ω s) (hp : IsOutwardPolar s μ ν)
    {x : E n} (hx : x ∈ reducedBoundary μ ν) :
    growth μ x ∧ ∃ c : ℝ, 0 < c ∧ phases s x c := by
  classical
  by_cases hn : 2 ≤ n
  · obtain ⟨c,C,hc,hC,h⟩ := sphericalFlux n hn
    have hb := h ho hs hp x hx
    exact ⟨grows hC (hb.mono fun _ a => a.2.2),c,hc,hb.mono fun _ a => ⟨a.1,a.2.1⟩⟩
  have : n = 1 := by have := NeZero.ne n; omega
  subst n
  have := ho.locallyCompactSpace
  have := (radon ho hp).2.1
  obtain ⟨hc,_,_,_,f,hf,hstep,_⟩ := bvJumps ho hs hp
  obtain ⟨hxΩ,hxs⟩ := hx.1
  let p : Ω := ⟨x,hxΩ⟩
  constructor
  · obtain ⟨d,hd,hi⟩ := Jumps.isolated hc p
    apply grows (C := 1) one_pos
    filter_upwards [Ioo_mem_nhdsGT hd] with t ht
    rw [hc, Measure.restrict_apply (measurable_subtype_coe measurableSet_ball)]
    have h : Subtype.val ⁻¹' ball x t ∩ μ.support ⊆ {p} :=
      fun y hy => hi y (ball_subset_ball ht.2.le (show y ∈ ball p t from hy.1)) hy.2
    exact (measure_mono h).trans (by simp)
  obtain ⟨l,d,hd,hl,hu,hf',hj,_⟩ := hstep p
  have hne := hj.mp hxs
  obtain ⟨b,hb,hsub⟩ := isOpen_iff.mp ho x hxΩ
  refine ⟨1,one_pos,?_⟩
  filter_upwards [Ioo_mem_nhdsGT (lt_min hd hb)] with t ht
  have hphase (A : Set (E 1)) (c : ℝ) (hc0 : c = 0 ∨ c = 1) (ha : ∀ y, y ∈ A ↔ characteristic s y = c) :
      volume (A ∩ ball x t) = ENNReal.ofReal t := by
    have h := Jumps.phaseVol x t ht.1 (l = c) (f x = c) A (by
      filter_upwards [(ae_restrict_iff' ho.measurableSet).mp hf] with y hy hyt
      rw [ha,← hy (hsub (ball_subset_ball (lt_min_iff.mp ht.2).2.le hyt)),
        hf' y (ball_subset_ball (lt_min_iff.mp ht.2).1.le hyt)]
      change ((if y 0 < x 0 then l else f x) = c) ↔ if y 0 < x 0 then l = c else f x = c
      split <;> simp)
    have hnot : ¬(l = c ↔ f x = c) := by
      change f x = 0 ∨ f x = 1 at hu
      change l ≠ f x at hne
      rcases hl with h|h <;> rcases hu with u|u <;> grind
    rw [ite_eq_right hnot,Jumps.ballVol,div_eq_mul_inv] at h
    have ht0 := ht.1
    rw [← mul_one (volume _),← ENNReal.inv_mul_cancel
      (by positivity : ENNReal.ofReal (2*t) ≠ 0) ENNReal.ofReal_ne_top,← mul_assoc,h,
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  have a := hphase s 1 (Or.inr rfl) (by intro y; by_cases h : y ∈ s <;> simp [characteristic,h])
  have b' := hphase sᶜ 0 (Or.inl rfl) (by intro y; by_cases h : y ∈ s <;> simp [characteristic,h])
  rw [inter_comm] at b'
  change volume (ball x t \ s) = _ at b'
  simp [a,b']

variable {n : ℕ} {Ω s : Set (E n)} {μ : Measure Ω} {ν : Ω → E n} {x e : E n}

def plane (e : E n) := (H ((n-1 : ℕ) : ℝ)).restrict {z : E n | ⟪z,e⟫ = 0}

lemma planeBall (he : ‖e‖ = 1) :
    plane e (ball 0 1) = ω (n-1) ∧ plane e (closedBall 0 1) = ω (n-1) := by
  let V := (ℝ ∙ e)ᗮ
  have hv : (V : Set (E n)) = {z | ⟪z,e⟫ = 0} := by
    ext z
    exact Submodule.mem_orthogonal_singleton_iff_inner_left
  have hn : e ≠ 0 := by intro h; simp [h] at he
  have hd : Module.finrank ℝ V = n-1 := by
    have h := (ℝ ∙ e).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton hn,finrank_euclideanSpace_fin,add_comm] at h
    exact Nat.eq_sub_of_add_eq h
  let L : E (Module.finrank ℝ V) ≃ₗᵢ[ℝ] V := (stdOrthonormalBasis ℝ V).repr.symm
  unfold plane
  rw [← hv,← hd,← planeLaw,Measure.map_apply measurable_subtype_coe measurableSet_ball,
    Measure.map_apply measurable_subtype_coe measurableSet_closedBall,
    ← L.measurePreserving.measure_preimage (measurable_subtype_coe measurableSet_ball).nullMeasurableSet,
    ← L.measurePreserving.measure_preimage (measurable_subtype_coe measurableSet_closedBall).nullMeasurableSet]
  have hball : L ⁻¹' (Subtype.val ⁻¹' ball (0 : E n) 1) = ball 0 1 := by
    ext y
    simp [mem_ball]
    change ‖L y‖ < 1 ↔ _
    rw [L.norm_map]
  have hclosed : L ⁻¹' (Subtype.val ⁻¹' closedBall (0 : E n) 1) = closedBall 0 1 := by
    ext y
    simp [mem_closedBall]
    change ‖L y‖ ≤ 1 ↔ _
    rw [L.norm_map]
  rw [hball,hclosed,← lebesgueVolume_apply,← lebesgueVolume_apply]
  exact lebesgueVolume_unitBalls 0

open private RadonCompactness.cutoff from MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.RadonCompactness
open CompactlySupportedContinuousMap

lemma unitMass {M : ℕ → Measure (E n)} {m : Measure (E n)}
    (hm : IsRadon m) (hv : VaguelyConverges atTop M m)
    (hf : ∀ᶠ i in atTop, M i (ball 0 2) < ∞)
    (hb : m (ball 0 1) = ω (n-1)) (hc : m (closedBall 0 1) = ω (n-1)) :
    Tendsto (fun i => M i (ball 0 1)) atTop (𝓝 (ω (n-1))) := by
  have := hm.2.1
  have := hm.2.2.1
  have := hm.2.2.2
  let B := ball (0 : E n) 1
  let D := ball (0 : E n) 2
  have bound {K O : Set (E n)} (hk : IsCompact K) (ho : IsOpen O)
      (hko : K ⊆ O) (hod : O ⊆ D) :
      m K ≤ liminf (fun i => M i O) atTop ∧ limsup (fun i => M i K) atTop ≤ m O := by
    obtain ⟨g,he,hc',ht,hg⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen hk ho hko
    let f : C_c(E n, ℝ) := ⟨g,hc'⟩
    have a := RadonCompactness.cutoff m hm hk f hg (fun _ hx => he hx) ht
    have b : ∀ᶠ i in atTop, M i K ≤ ENNReal.ofReal (∫ y, f y ∂M i) ∧
        ENNReal.ofReal (∫ y, f y ∂M i) ≤ M i O := by
      filter_upwards [hf] with i hi
      have : IsFiniteMeasure ((M i).restrict D) := isFiniteMeasure_restrict.mpr hi.ne
      have hr : IsRadon ((M i).restrict D) :=
        ⟨inferInstance,inferInstance,inferInstance,inferInstance⟩
      have q := RadonCompactness.cutoff _ hr hk f hg (fun _ hx => he hx) ht
      rw [Measure.restrict_apply hk.measurableSet,inter_eq_self_of_subset_left (hko.trans hod),
        Measure.restrict_apply ho.measurableSet,inter_eq_self_of_subset_left hod,
        setIntegral_eq_integral_of_forall_compl_eq_zero (f := ⇑f)
          (fun y hy => image_eq_zero_of_notMem_tsupport (fun h => hy (hod (ht h))))] at q
      exact q
    have t := ENNReal.tendsto_ofReal (hv f)
    exact ⟨a.1.trans (t.liminf_eq.ge.trans (liminf_le_liminf (b.mono fun _ h => h.2))),
      (limsup_le_limsup (b.mono fun _ h => h.1)).trans (t.limsup_eq.le.trans a.2)⟩
  refine tendsto_of_le_liminf_of_limsup_le ?_ ?_
  · rw [← hb,isOpen_ball.measure_eq_iSup_isCompact m]
    exact iSup_le fun K => iSup_le fun hs => iSup_le fun hk =>
      (bound hk isOpen_ball hs (ball_subset_ball (by norm_num))).1
  · rw [← hc,(isCompact_closedBall (0 : E n) 1).measure_eq_iInf_isOpen]
    refine le_iInf fun O => le_iInf fun hs => le_iInf fun ho => ?_
    have h := bound (isCompact_closedBall (0 : E n) 1) (ho.inter isOpen_ball)
      (subset_inter hs (closedBall_subset_ball (by norm_num : (1 : ℝ) < 2))) inter_subset_right
    exact (limsup_le_limsup (Eventually.of_forall fun i =>
      measure_mono (μ := M i) ball_subset_closedBall)).trans (h.2.trans (measure_mono inter_subset_left))

lemma halfVolume (he : ‖e‖ = 1) :
    volume (ball (0 : E n) 1 ∩ lower e) / ω n = 1 / 2 := by
  let B := ball (0 : E n) 1
  let A := B ∩ lower e
  have heq : volume (B \ lower e) = volume A := by
    have h : B \ lower e =ᵐ[volume] (fun z => -z) ⁻¹' A := by
      filter_upwards [Rigidity.off_plane he 0] with y hy
      apply propext
      simp [B,A,lower,mem_ball,inner_neg_left,le_iff_lt_or_eq,Ne.symm hy]
    rw [measure_congr h]
    exact (LinearIsometryEquiv.neg ℝ (E := E n)).measurePreserving.measure_preimage
      (measurableSet_ball.inter (lowerMeas e)).nullMeasurableSet
  have h : volume A + volume A = ω n := by
    rw [show volume A + volume A = volume (B ∩ lower e) + volume (B \ lower e) by rw [heq],
      measure_inter_add_sdiff _ (lowerMeas e)]
    rfl
  rw [← two_mul] at h
  change volume A / ω n = _
  have hA : volume A = (1 / 2 : ℝ≥0∞) * ω n := by
    rw [← h,← mul_assoc,one_div,ENNReal.inv_mul_cancel (by norm_num) (by finiteness),one_mul]
  rw [hA,div_eq_mul_inv,mul_assoc,ENNReal.mul_inv_cancel (ω_pos n).ne' (ω_lt_top n).ne,mul_one]


lemma ratio (k : ℕ) (r : ℝ) (a : ℝ≥0∞) :
    ((ENNReal.ofReal r ^ k)⁻¹ * a) / ω k = a / (ω k * ENNReal.ofReal r ^ k) := by
  rw [div_eq_mul_inv,div_eq_mul_inv,ENNReal.mul_inv (Or.inl (ω_pos k).ne')
    (Or.inl (ω_lt_top k).ne)]
  rw [mul_comm _ a,mul_assoc,mul_comm _ (ω k)⁻¹]

lemma volumeDensity {a : ℕ → ℝ} (ha : ∀ i, 0 < a i) (he : ‖e‖ = 1)
    (hs : NullMeasurableSet s volume)
    (hl : TendstoL1Loc univ (fun i => characteristic (η x (a i) '' s)) (characteristic (lower e))) :
    Tendsto (fun i => volume (s ∩ ball x (a i)) / volume (ball x (a i))) atTop
      (𝓝 (1/2 : ℝ≥0∞)) := by
  have h := ENNReal.tendsto_ofReal (phaseLimit (lowerMeas e) hs ha hl 1)
  have fin (S : Set (E n)) : volume (ball 0 1 ∩ S) ≠ ∞ :=
    ((measure_mono inter_subset_left).trans_lt measure_ball_lt_top).ne
  simp only [ofReal_measureReal (fin _)] at h
  have t := ENNReal.Tendsto.div_const h (Or.inr (ω_pos n).ne')
  rw [halfVolume he] at t
  apply t.congr'
  filter_upwards with i
  have hb : η x (a i) '' ball x (a i) = ball 0 1 := by
    have h' := ballEq x (ha i) 1
    rw [one_mul] at h'
    rw [← h']
    exact (zoom x (ha i)).surjective.image_preimage _
  have hi : η x (a i) '' (s ∩ ball x (a i)) =
      η x (a i) '' s ∩ η x (a i) '' ball x (a i) := image_inter (zoom x (ha i)).injective
  rw [hb,inter_comm (η x (a i) '' s)] at hi
  rw [← hi,volumeScaling x (ha i),ratio,← lebesgueVolume_apply (ball x (a i)),
    lebesgueVolume_ball x (ha i)]

lemma perimeterDensity {a : ℕ → ℝ} (ha : ∀ i, 0 < a i)
    (ht : Tendsto a atTop (𝓝[>] 0)) (ho : IsOpen Ω)
    (hg : growth μ x) (he : ‖e‖ = 1) (hm : IsRadon (plane e))
    (hv : VaguelyConverges atTop (fun i => blowUp (n-1) (μ.map Subtype.val) x (a i)) (plane e)) :
    Tendsto (fun i => densityRatio (n-1) (μ.map Subtype.val) x (a i)) atTop (𝓝 1) := by
  obtain ⟨C,_,hc⟩ := hg 2 (by norm_num)
  have hf : ∀ᶠ i in atTop, blowUp (n-1) (μ.map Subtype.val) x (a i) (ball 0 2) < ∞ := by
    filter_upwards [ht.eventually hc] with i hi
    rw [massEq' ho _ _ _ _ (ha i)]
    exact hi.trans_lt ENNReal.ofReal_lt_top
  have t := ENNReal.Tendsto.div_const (unitMass hm hv hf (planeBall he).1 (planeBall he).2)
    (Or.inr (ω_pos (n-1)).ne')
  rw [ENNReal.div_self (ω_pos _).ne' (ω_lt_top _).ne] at t
  apply t.congr'
  filter_upwards with i
  rw [massEq' ho _ _ _ _ (ha i),one_mul,weight,ratio,densityRatio,
    Measure.map_apply measurable_subtype_coe measurableSet_ball]

/-- Any proposed bad set of radii contains a sequence tending to zero.
On a subsequence the two compactness arguments produce all five limits. -/
lemma fullLimit [NeZero n] (ho : IsOpen Ω) (hs : HasLocallyFinitePerimeter Ω s)
    (hp : IsOutwardPolar s μ ν) (hx : x ∈ reducedBoundary μ ν)
    {α : Type*} {g : ℝ → α} {F : Filter α}
    (test : ∀ a : ℕ → ℝ,
      TendstoL1Loc univ (fun j => characteristic (η x (a j) '' s)) (characteristic (lower e)) →
      VaguelyConverges atTop (fun j => blowUp (n-1) (μ.map Subtype.val) x (a j)) (plane e) →
      (∀ (v : E n) (f : C_c(E n, ℝ)), Tendsto (fun j => outward μ ν x v f (a j)) atTop
        (𝓝 (⟪v,e⟫ * ∫ z, f z ∂plane e))) →
      Tendsto (fun j => densityRatio (n-1) (μ.map Subtype.val) x (a j)) atTop (𝓝 1) →
      Tendsto (fun j => volume (s ∩ ball x (a j)) / volume (ball x (a j))) atTop
        (𝓝 (1/2 : ℝ≥0∞)) →
      Tendsto (fun j => g (a j)) atTop F)
    (he : ‖e‖ = 1) (ht : Tendsto (polarAverage μ ν x) (𝓝[>] 0) (𝓝 e)) :
    Tendsto g (𝓝[>] 0) F := by
  by_contra h
  obtain ⟨U,hU,hbad⟩ := not_tendsto_iff_exists_frequently_notMem.mp h
  obtain ⟨r,hr,hr'⟩ := exists_seq_forall_of_frequently
    (hbad.and_eventually (self_mem_nhdsWithin : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioi 0))
  have pos (j) : 0 < r j := (hr' j).2
  have := (radon ho hp).2.1
  obtain ⟨hg,c,hc,hphase⟩ := estimates ho hs hp hx
  obtain ⟨φ,S,hφ,hS,hl⟩ := indicatorCompact ho hs hp hx hg pos hr
  obtain ⟨ψ,m,hψ,hm,hv⟩ := scalarCompact ho hx.1.choose hg (fun i => pos (φ i))
    (hr.comp hφ.tendsto_atTop)
  let a := fun j => r (φ (ψ j))
  have ha (i) : 0 < a i := pos _
  have ta : Tendsto a atTop (𝓝[>] 0) := hr.comp (hφ.comp hψ).tendsto_atTop
  have hl' : TendstoL1Loc univ (fun j => characteristic (η x (a j) '' s))
      (characteristic S) :=
    ⟨fun j => hl.1 (ψ j),hl.2.1,fun K hk h => (hl.2.2 K hk h).comp hψ.tendsto_atTop⟩
  have vec := vectorLimit hp he ht hg ta hv
  have law := distribution ho hs hp hx.1.choose ta hl' vec
  have rigid := halfSpaceRigidity S e m hS.nullMeasurableSet he hm.2.1
    (fun v f hf hk => by rw [law v f hf hk,neg_mul])
  have hlower := replaceLimit hl' (rigid.2.2 (phasePos hS hs.2.1 ha ta hl' hc hphase))
  have := hm.2.1
  have eq : m = plane e := identify he (distribution ho hs hp hx.1.choose ta hlower vec e)
  subst m
  have good := test a hlower hv vec (perimeterDensity ha ta ho hg he hm hv)
    (volumeDensity ha he hs.2.1 hlower)
  obtain ⟨i,hi⟩ := (good.eventually hU).exists
  exact (hr' (φ (ψ i))).1 hi

end Blowup

theorem perimeterBlowup : perimeterBlowupSpec := by
  intro n hn Ω s ho hs μ ν hp x hx
  have he : ‖reducedNormal μ ν x‖ = 1 ∧
      Tendsto (polarAverage μ ν x) (𝓝[>] 0) (𝓝 (reducedNormal μ ν x)) := by
    obtain ⟨v,t,hv⟩ := hx.2
    rw [reducedNormal,ite_eq_left hx,t.limUnder_eq]
    exact ⟨hv,t⟩
  refine ⟨fun K hk => ?_,fun f => ?_,fun v f => ?_,?_,?_⟩
  · exact Blowup.fullLimit ho hs hp hx (fun _ h _ _ _ _ => h.2.2 K hk (subset_univ _)) he.1 he.2
  · exact Blowup.fullLimit ho hs hp hx (fun _ _ h _ _ _ => h f) he.1 he.2
  · exact Blowup.fullLimit ho hs hp hx (fun _ _ _ h _ _ => h v f) he.1 he.2
  · exact Blowup.fullLimit ho hs hp hx (fun _ _ _ _ h _ => h) he.1 he.2
  · exact Blowup.fullLimit ho hs hp hx (fun _ _ _ _ _ h => h) he.1 he.2

end A056
