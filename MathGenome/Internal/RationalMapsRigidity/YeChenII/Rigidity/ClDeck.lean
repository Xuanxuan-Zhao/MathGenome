import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClDeck
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.ClCentralizer
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Lift
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Schwarz
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.SphereMetric

namespace YeChenII.ClDeck

open Set Filter Function GermSpec LiftSpec
open scoped Topology
open private holomorphic_id from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Lift
local notation "D" => DiskSpec.unitDisk
local notation "S" => DiskSpec.S

abbrev IsDiskDeck := ClDeckSpec.IsDiskDeck
abbrev SphereAutomorphismPair := ClDeckSpec.SphereAutomorphismPair
abbrev NormalizesDiskDeck := ClDeckSpec.NormalizesDiskDeck

private theorem zero_mem_disk : (0 : ℂ) ∈ D := Metric.mem_ball_self zero_lt_one
private theorem open_disk : IsOpen D := Metric.isOpen_ball
private theorem preconnected_disk : IsPreconnected D := (convex_ball _ _).isPreconnected

private theorem holomorphic_continuousOn {A B : Model} {U : Set A.Point} {f : A.Point → B.Point}
    (hf : Holomorphic U f) : ContinuousOn f U :=
  fun x hx => ((Germs.holomorphic_iff U f).mp hf).2 x hx |>.1.continuousWithinAt

private theorem lift_eq {U : Set S} {p : ℂ → S} {W : Set ℂ} {f g : ℂ → ℂ}
    (hp : CoverdefsSpec.IsPlaneSphereHolomorphicCover D U p) (hW : IsPreconnected W)
    (hf : ContinuousOn f W) (hg : ContinuousOn g W)
    (hfD : MapsTo f W D) (hgD : MapsTo g W D)
    (he : EqOn (p ∘ f) (p ∘ g) W) {z : ℂ} (hz : z ∈ W) (hz' : f z = g z) :
    EqOn f g W := by
  let : PreconnectedSpace W := isPreconnected_iff_preconnectedSpace.mp hW
  obtain ⟨hpU, _, hcov⟩ := hp.2.2.1
  let F : W → D := fun x => ⟨f x, hfD x.property⟩
  let G : W → D := fun x => ⟨g x, hgD x.property⟩
  have hF : Continuous F := (continuousOn_iff_continuous_domRestrict.mp hf).subtype_mk _
  have hG : Continuous G := (continuousOn_iff_continuous_domRestrict.mp hg).subtype_mk _
  have hFG := hcov.eq_of_comp_eq hF hG (funext fun x => Subtype.ext (he x.property))
    (⟨z, hz⟩ : W) (Subtype.ext hz')
  intro x hx
  exact congrArg Subtype.val (congr_fun hFG ⟨x, hx⟩)

theorem diskDeck_free_discrete : ClDeckSpec.diskDeck_free_discrete_type := by
  intro U p hp
  have unique (d e : ℂ → ℂ) (hd : IsDiskDeck p d) (he : IsDiskDeck p e)
      (z : ℂ) (hz : z ∈ D) (h : d z = e z) : EqOn d e D := by
    obtain ⟨di, hd'⟩ := hd.1
    obtain ⟨ei, he'⟩ := he.1
    exact lift_eq hp preconnected_disk (holomorphic_continuousOn (A := .plane) (B := .plane) hd'.1)
      (holomorphic_continuousOn (A := .plane) (B := .plane) he'.1) hd'.2.2.1 he'.2.2.1
      (hd.2.trans he.2.symm) hz h
  refine ⟨unique, fun d hd => ?_⟩
  obtain ⟨di, hd'⟩ := hd.1
  obtain ⟨W, Z, k, hW, _, hdz, _, _, _, _, _, hk, _, _⟩ :=
    hp.2.2.2 (d 0) (hd'.2.2.1 zero_mem_disk)
  refine ⟨W, hW, hdz, fun e he heW => unique e d he hd 0 zero_mem_disk ?_⟩
  exact hk.injOn heW hdz ((he.2 zero_mem_disk).trans (hd.2 zero_mem_disk).symm)

private theorem disk_id : D12Complex.IsBiholomorphism D D id := by
  refine ⟨id, ?_⟩
  have h : Holomorphic (M := .plane) (N := .plane) D id :=
    holomorphic_id open_disk
  exact ⟨h, h, mapsTo_id D, mapsTo_id D, fun _ _ => rfl, fun _ _ => rfl⟩

private theorem deck_fixedPointFree {U : Set S} {p : ℂ → S}
    (hp : CoverdefsSpec.IsPlaneSphereHolomorphicCover D U p) {d : ℂ → ℂ}
    (hd : IsDiskDeck p d) (hne : ¬ EqOn d id D) : ¬ ∃ z ∈ D, d z = z := by
  rintro ⟨z, hz, heq⟩
  exact hne ((diskDeck_free_discrete hp).1 d id hd ⟨disk_id, fun _ _ => rfl⟩ z hz heq)

theorem diskDeck_torsionFree : ClDeckSpec.diskDeck_torsionFree_type := by
  intro U p hp d hd m hm hpow
  by_contra h
  exact diskAutomorphism_positive_powers d hd.1 (deck_fixedPointFree hp hd h)
    0 zero_mem_disk (fun _ => m) (fun _ => hm)
    (by simpa only [show d^[m] 0 = 0 from hpow zero_mem_disk] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 0)))

private theorem sphere_iterate {U : Set S} {G K : S → S} (h : SphereAutomorphismPair U G K)
    (hU : IsOpen U) (m : ℕ) : SphereAutomorphismPair U (G^[m]) (K^[m]) := by
  have HG : ∀ i : ℕ, Holomorphic (M := .sphere) (N := .sphere) U (G^[i]) := by
    intro i
    induction i with
    | zero => exact holomorphic_id hU
    | succ i ih =>
      rw [iterate_succ']
      exact Germs.holomorphic_comp ih h.1 (h.2.2.1.iterate i)
  have HK : ∀ i : ℕ, Holomorphic (M := .sphere) (N := .sphere) U (K^[i]) := by
    intro i
    induction i with
    | zero => exact holomorphic_id hU
    | succ i ih =>
      rw [iterate_succ']
      exact Germs.holomorphic_comp ih h.2.1 (h.2.2.2.1.iterate i)
  refine ⟨HG m, HK m, h.2.2.1.iterate m, h.2.2.2.1.iterate m, ?_, ?_⟩
  · intro x hx
    induction m with
    | zero => rfl
    | succ i ih =>
      rw [iterate_succ_apply' G, iterate_succ_apply K, h.2.2.2.2.1 (h.2.2.1.iterate i hx)]
      exact ih
  · intro x hx
    induction m with
    | zero => rfl
    | succ i ih =>
      rw [iterate_succ_apply' K, iterate_succ_apply G, h.2.2.2.2.2 (h.2.2.2.1.iterate i hx)]
      exact ih

private theorem lift_pair {U : Set S} {p : ℂ → S} {G K : S → S} {e : ℂ}
    (hp : CoverdefsSpec.IsPlaneSphereHolomorphicCover D U p)
    (h : SphereAutomorphismPair U G K) (he : e ∈ D) (hpe : p e = G (p 0)) :
    ∃ L M, D12Complex.BiholomorphicPair D D L M ∧ L 0 = e ∧
      EqOn (p ∘ L) (G ∘ p) D ∧ EqOn (p ∘ M) (K ∘ p) D := by
  have hp' : HolomorphicCover (E := .plane) (B := .sphere) D U p := hp
  obtain ⟨hpU, _, _⟩ := hp.2.2.1
  have hGp := Germs.holomorphic_comp (M := .plane) (N := .sphere) (P := .sphere) hp.1 h.1 hpU
  have hKp := Germs.holomorphic_comp (M := .plane) (N := .sphere) (P := .sphere) hp.1 h.2.1 hpU
  obtain ⟨L, hL, hLD, hL0, hLp, _⟩ := Lift.pointed_holomorphic_lift (A := .plane) (E := .plane) (B := .sphere)
    Lift.unitDisk_simplyConnected hp' hGp (h.2.2.1.comp hpU) zero_mem_disk he hpe
  have hpe' : p 0 = K (p e) := by rw [hpe, h.2.2.2.2.1 (hpU zero_mem_disk)]
  obtain ⟨M, hM, hMD, hMe, hMp, _⟩ := Lift.pointed_holomorphic_lift (A := .plane) (E := .plane) (B := .sphere)
    Lift.unitDisk_simplyConnected hp' hKp (h.2.2.2.1.comp hpU) he zero_mem_disk hpe'
  have hLc := holomorphic_continuousOn hL
  have hMc := holomorphic_continuousOn hM
  have hML : LeftInvOn M L D :=
    lift_eq hp preconnected_disk (hMc.comp hLc hLD) continuousOn_id (hMD.comp hLD)
      (mapsTo_id D) (fun z hz => by
        change p (M (L z)) = p z
        rw [show p (M (L z)) = K (p (L z)) from hMp (hLD hz),
          show p (L z) = G (p z) from hLp hz, h.2.2.2.2.1 (hpU hz)])
      zero_mem_disk (by simp [hL0, hMe])
  have hLM : RightInvOn M L D :=
    lift_eq hp preconnected_disk (hLc.comp hMc hMD) continuousOn_id (hLD.comp hMD)
      (mapsTo_id D) (fun z hz => by
        change p (L (M z)) = p z
        rw [show p (L (M z)) = G (p (M z)) from hLp (hMD hz),
          show p (M z) = K (p z) from hMp hz, h.2.2.2.2.2 (hpU hz)])
      he (by simp [hMe, hL0])
  exact ⟨L, M, ⟨hL, hM, hLD, hMD, hML, hLM⟩, hL0, hLp, hMp⟩


private theorem biholo_comp {f fi g gi : ℂ → ℂ}
    (hf : D12Complex.BiholomorphicPair D D f fi) (hg : D12Complex.BiholomorphicPair D D g gi) :
    D12Complex.BiholomorphicPair D D (f ∘ g) (gi ∘ fi) := by
  refine ⟨Germs.holomorphic_comp (M := .plane) (N := .plane) (P := .plane) hg.1 hf.1 hg.2.2.1,
    Germs.holomorphic_comp (M := .plane) (N := .plane) (P := .plane) hf.2.1 hg.2.1 hf.2.2.2.1,
    hf.2.2.1.comp hg.2.2.1, hg.2.2.2.1.comp hf.2.2.2.1,
    hg.2.2.2.2.1.comp hf.2.2.2.2.1 hg.2.2.1, ?_⟩
  intro z hz
  change f (g (gi (fi z))) = z
  rw [hg.2.2.2.2.2 (hf.2.2.2.1 hz), hf.2.2.2.2.2 hz]

private theorem normalize_lift {U : Set S} {p : ℂ → S} {G K : S → S} {L M : ℂ → ℂ}
    (hpU : MapsTo p D U) (h : SphereAutomorphismPair U G K)
    (hL : D12Complex.BiholomorphicPair D D L M)
    (hLp : EqOn (p ∘ L) (G ∘ p) D) (hMp : EqOn (p ∘ M) (K ∘ p) D) :
    NormalizesDiskDeck p L M := by
  have hM : D12Complex.BiholomorphicPair D D M L :=
    ⟨hL.2.1, hL.1, hL.2.2.2.1, hL.2.2.1, hL.2.2.2.2.2, hL.2.2.2.2.1⟩
  intro d hd
  obtain ⟨di, hd'⟩ := hd.1
  refine ⟨⟨⟨_, biholo_comp hL (biholo_comp hd' hM)⟩, ?_⟩,
    ⟨⟨_, biholo_comp hM (biholo_comp hd' hL)⟩, ?_⟩⟩
  · intro z hz
    change p (L (d (M z))) = p z
    rw [show p (L (d (M z))) = G (p (d (M z))) from hLp (hd'.2.2.1 (hM.2.2.1 hz)),
      show p (d (M z)) = p (M z) from hd.2 (hM.2.2.1 hz),
      show p (M z) = K (p z) from hMp hz, h.2.2.2.2.2 (hpU hz)]
  · intro z hz
    change p (M (d (L z))) = p z
    rw [show p (M (d (L z))) = K (p (d (L z))) from hMp (hd'.2.2.1 (hL.2.2.1 hz)),
      show p (d (L z)) = p (L z) from hd.2 (hL.2.2.1 hz),
      show p (L z) = G (p z) from hLp hz, h.2.2.2.2.1 (hpU hz)]

private theorem tendsto_diskPhi {ι : Type*} {l : Filter ι} {a z : ι → ℂ} {w : ℂ}
    (ha : Tendsto a l (𝓝 0)) (hz : Tendsto z l (𝓝 w)) :
    Tendsto (fun j => D12Complex.DiskPhi (a j) (z j)) l (𝓝 w) := by
  have hstar : Tendsto (fun j => star (a j)) l (𝓝 0) := by simpa using ha.star
  have hden : Tendsto (fun j => 1 - star (a j) * z j) l (𝓝 1) := by
    simpa only [zero_mul, sub_zero] using tendsto_const_nhds.sub (hstar.mul hz)
  simpa only [D12Complex.DiskPhi, sub_zero, div_one, Pi.div_def] using (hz.sub ha).div hden one_ne_zero

private theorem diskAutomorphisms_tendsto_id {L : ℕ → ℂ → ℂ} {w : ℂ}
    (hL : ∀ j, D12Complex.IsBiholomorphism D D (L j))
    (hw : w ∈ D) (hw0 : w ≠ 0)
    (h0 : Tendsto (fun j => L j 0) atTop (𝓝 0))
    (h1 : Tendsto (fun j => L j w) atTop (𝓝 w)) :
    ∀ z ∈ D, Tendsto (fun q : ℕ × ℂ => L q.1 q.2) (atTop ×ˢ 𝓝 z) (𝓝 z) := by
  classical
  have hparams (j : ℕ) := (diskAutomorphism_classification.1 (L j) (hL j)).exists
  choose b hbD hb1 hbEq using hparams
  -- Evaluation at zero determines the modulus of the disk parameter.
  have hmod (j : ℕ) : ‖L j 0‖ = ‖(b j).1‖ := by
    simp [hbEq j zero_mem_disk, D12Complex.DiskPhi, hb1 j]
  have ha : Tendsto (fun j => (b j).1) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [norm_zero, hmod] using h0.norm
  have hφ := tendsto_diskPhi ha (tendsto_const_nhds (x := w))
  -- A second evaluation, away from zero, determines the rotation parameter.
  have hc : Tendsto (fun j => (b j).2) atTop (𝓝 1) := by
    have ht := (h1.div hφ hw0)
    rw [div_self hw0] at ht
    apply ht.congr'
    filter_upwards [hφ.eventually_ne hw0] with j hj
    change L j w / D12Complex.DiskPhi (b j).1 w = (b j).2
    rw [hbEq j hw, mul_div_cancel_right₀ _ hj]
  intro z hz
  have hs : Tendsto (Prod.snd : ℕ × ℂ → ℂ) (atTop ×ˢ 𝓝 z) (𝓝 z) := tendsto_snd
  have ht := (hc.comp tendsto_fst).mul (tendsto_diskPhi (ha.comp tendsto_fst) hs)
  rw [one_mul] at ht
  apply ht.congr'
  filter_upwards [Filter.Eventually.prod_inr (show ∀ᶠ w in 𝓝 z, w ∈ D from open_disk.mem_nhds hz) atTop] with q hq
  exact (hbEq q.1 hq).symm

private theorem joint_tendsto_iff_locallyUniformlyOn {X : Type*} [MetricSpace X]
    {U : Set X} {F : ℕ → X → X} (hU : IsOpen U) :
    (∀ x ∈ U, Tendsto (fun q : ℕ × X => F q.1 q.2) (atTop ×ˢ 𝓝 x) (𝓝 x)) ↔
      TendstoLocallyUniformlyOn F id atTop U := by
  rw [hU.tendstoLocallyUniformlyOn_iff_forall_tendsto]
  refine forall₂_congr fun x hx => ?_
  rw [tendsto_uniformity_iff_dist_tendsto_zero]
  constructor
  · intro h
    simpa only [dist_self, id_eq] using tendsto_snd.dist h
  · intro h
    exact tendsto_snd.congr_dist h

/-- The product-filter hypothesis on the sphere is equivalent to uniform
convergence to the identity on each compact part of the domain. -/
theorem sphere_joint_tendsto_iff_uniformOnCompacts {U : Set S} {F : ℕ → S → S}
    (hU : IsOpen U) :
    (∀ x ∈ U, Tendsto (fun q : ℕ × S => F q.1 q.2) (atTop ×ˢ 𝓝 x) (𝓝 x)) ↔
      ∀ C, C ⊆ U → IsCompact C → ∀ ε > 0,
        ∀ᶠ j in atTop, ∀ x ∈ C, DiskSpec.sphericalDist x (F j x) < ε := by
  obtain ⟨m, ht, hd, hc⟩ := sphericalMetric
  let P (t : TopologicalSpace S) : Prop := @IsOpen S t U →
    ((∀ x ∈ U, Tendsto (fun q : ℕ × S => F q.1 q.2)
      (atTop ×ˢ @nhds S t x) (@nhds S t x)) ↔
      ∀ C, C ⊆ U → @IsCompact S t C → ∀ ε > 0,
        ∀ᶠ j in atTop, ∀ x ∈ C, DiskSpec.sphericalDist x (F j x) < ε)
  have hP : P m.toUniformSpace.toTopologicalSpace := by
    let : MetricSpace S := m
    let : TopologicalSpace S := m.toUniformSpace.toTopologicalSpace
    let : CompactSpace S := hc
    dsimp only [P]
    intro ho
    rw [joint_tendsto_iff_locallyUniformlyOn ho, tendstoLocallyUniformlyOn_iff_forall_isCompact ho]
    simp only [Metric.tendstoUniformlyOn_iff, id_eq, hd]
  have hP' : P (inferInstance : TopologicalSpace S) := ht ▸ hP
  exact hP' hU

theorem diskDeck_recurrent_lifts : ClDeckSpec.diskDeck_recurrent_lifts_type := by
  classical
  intro U p G K n hp h _ hlim
  obtain ⟨hpU, hsurj, _⟩ := hp.2.2.1
  obtain ⟨W, Z, k, hW, hZ, h0W, hp0Z, hWD, hZU, hpW, hkW, hkp, hpk, hk⟩ :=
    hp.2.2.2 0 zero_mem_disk
  have hp0 := ((Germs.holomorphic_iff (M := .plane) (N := .sphere) D p).mp hp.1).2 0 zero_mem_disk |>.1
  have hnear := (hlim (p 0) (hpU zero_mem_disk)).comp
    ((tendsto_id (x := (atTop : Filter ℕ))).prodMap hp0.tendsto)
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_prod_iff.mp (hnear (hZ.mem_nhds hp0Z))
  obtain ⟨r, hr, hrB⟩ := Metric.mem_nhds_iff.mp (inter_mem hB (hW.mem_nhds h0W))
  let T := Metric.ball (0 : ℂ) r
  have h0T : (0 : ℂ) ∈ T := Metric.mem_ball_self hr
  have hTW : T ⊆ W := fun _ hx => (hrB hx).2
  have hTD : T ⊆ D := hTW.trans hWD
  have hTZ {j : ℕ} (hj : j ∈ A) : MapsTo (G^[n j] ∘ p) T Z :=
    fun z hz => hAB (show (j, z) ∈ A ×ˢ B from ⟨hj, (hrB hz).1⟩)
  have hbase (j : ℕ) : G^[n j] (p 0) ∈ U := h.2.2.1.iterate (n j) (hpU zero_mem_disk)
  have hex (j : ℕ) : ∃ e ∈ D, p e = G^[n j] (p 0) ∧
      (j ∈ A → e = k (G^[n j] (p 0))) := by
    by_cases hj : j ∈ A
    · exact ⟨_, hWD (hkW (hTZ hj h0T)), hpk (hTZ hj h0T), fun _ => rfl⟩
    · obtain ⟨e, he⟩ := hsurj ⟨_, hbase j⟩
      exact ⟨e, e.property, congrArg Subtype.val he, fun ha => (hj ha).elim⟩
  choose e heD hep heA using hex
  have hpair (j : ℕ) := lift_pair hp (sphere_iterate h hp.2.1 (n j)) (heD j) (hep j)
  choose L M hLM hL0 hLp hMp using hpair
  -- On a fixed small disk, both maps lift the same map and have the same value at zero.
  have hlocal {j : ℕ} (hj : j ∈ A) : EqOn (L j) (k ∘ (G^[n j] ∘ p)) T := by
    refine lift_eq hp (convex_ball _ _).isPreconnected
      ((holomorphic_continuousOn (A := .plane) (B := .plane) (hLM j).1).mono hTD)
      ((holomorphic_continuousOn (A := .sphere) (B := .plane) hk).comp
        (((holomorphic_continuousOn (A := .sphere) (B := .sphere) h.1).iterate
          (h.2.2.1) (n j)).comp
          ((holomorphic_continuousOn (A := .plane) (B := .sphere) hp.1).mono hTD)
          (hpU.mono_left hTD)) (hTZ hj))
      ((hLM j).2.2.1.mono_left hTD) ((hkW.mono_right hWD).comp (hTZ hj)) ?_ h0T ?_
    · intro z hz
      exact (hLp j (hTD hz)).trans (hpk (hTZ hj hz)).symm
    · exact (hL0 j).trans (heA j hj)
  have hsmall (z : ℂ) (hz : z ∈ T) : Tendsto (fun j => L j z) atTop (𝓝 z) := by
    have hpzZ : p z ∈ Z := hpW (hTW hz)
    have hpt : Tendsto (fun j => G^[n j] (p z)) atTop (𝓝 (p z)) :=
      (hlim (p z) (hpU (hTD hz))).comp (tendsto_id.prodMk tendsto_const_nhds)
    have hkc := ((Germs.holomorphic_iff (M := .sphere) (N := .plane) Z k).mp hk).2 _ hpzZ |>.1
    have ht := hkc.tendsto.comp hpt
    rw [hkp (hTW hz)] at ht
    exact ht.congr' (Filter.Eventually.mono (show ∀ᶠ j in atTop, j ∈ A from hA)
      fun j hj => (hlocal hj hz).symm)
  let w : ℂ := (r / 2 : ℝ)
  have hw : w ∈ T := by
    change w ∈ Metric.ball (0 : ℂ) r
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith
  have hw0 : w ≠ 0 := by
    dsimp [w]
    exact_mod_cast (show r / 2 ≠ 0 by positivity)
  have hJoint := diskAutomorphisms_tendsto_id (fun j => ⟨M j, hLM j⟩) (hTD hw) hw0
    (hsmall 0 h0T) (hsmall w hw)
  refine ⟨L, M, fun j => ⟨hLM j, hLp j,
    normalize_lift hpU (sphere_iterate h hp.2.1 (n j)) (hLM j) (hLp j) (hMp j)⟩, ?_, ?_⟩
  · exact (joint_tendsto_iff_locallyUniformlyOn open_disk).mp hJoint
  · intro d hd
    obtain ⟨di, hd'⟩ := hd.1
    have hpoint (z : ℂ) (hz : z ∈ D) : Tendsto (fun j => L j z) atTop (𝓝 z) :=
      (hJoint z hz).comp (tendsto_id.prodMk tendsto_const_nhds)
    have hdz := hd'.2.2.1 zero_mem_disk
    obtain ⟨V, _, _, hV, _, hd0, _, _, _, _, _, hv, _, _⟩ := hp.2.2.2 (d 0) hdz
    have hdc := ((Germs.holomorphic_iff (M := .plane) (N := .plane) D d).mp hd'.1).2 0
      zero_mem_disk |>.1
    filter_upwards [hpoint (d 0) hdz (hV.mem_nhds hd0),
      (hdc.tendsto.comp (hpoint 0 zero_mem_disk)) (hV.mem_nhds hd0)] with j hj hj'
    have he : EqOn (p ∘ (L j ∘ d)) (p ∘ (d ∘ L j)) D := by
      intro z hz
      change p (L j (d z)) = p (d (L j z))
      rw [show p (L j (d z)) = G^[n j] (p (d z)) from hLp j (hd'.2.2.1 hz),
        show p (d z) = p z from hd.2 hz,
        show p (d (L j z)) = p (L j z) from hd.2 ((hLM j).2.2.1 hz)]
      exact (hLp j hz).symm
    have hLc := holomorphic_continuousOn (A := .plane) (B := .plane) (hLM j).1
    have hdc := holomorphic_continuousOn (A := .plane) (B := .plane) hd'.1
    exact lift_eq hp preconnected_disk (hLc.comp hdc hd'.2.2.1)
      (hdc.comp hLc (hLM j).2.2.1) ((hLM j).2.2.1.comp hd'.2.2.1)
      (hd'.2.2.1.comp (hLM j).2.2.1) he zero_mem_disk (hv.injOn hj hj' (he zero_mem_disk))

theorem diskDeck_abelian : ClDeckSpec.diskDeck_abelian_type := by
  intro U p G K n hp h hn hlim hinf d e hd he
  by_contra hne
  have hd₀ : ¬ EqOn d id D := by
    obtain ⟨ei, he'⟩ := he.1
    intro hdi
    exact hne (fun z hz => show d (e z) = e (d z) by rw [hdi (he'.2.2.1 hz), hdi hz]; rfl)
  have he₀ : ¬ EqOn e id D := by
    obtain ⟨di, hd'⟩ := hd.1
    intro hei
    exact hne (fun z hz => show d (e z) = e (d z) by rw [hei (hd'.2.2.1 hz), hei hz]; rfl)
  obtain ⟨L, M, hL, _, hc⟩ := diskDeck_recurrent_lifts hp h hn hlim
  obtain ⟨j, hjd, hje⟩ := ((hc d hd).and (hc e he)).exists
  have hj := diskAutomorphism_common_centralizer d e (L j) hd.1 he.1 ⟨M j, (hL j).1⟩
    (deck_fixedPointFree hp hd hd₀) (deck_fixedPointFree hp he he₀) hne hjd hje
  obtain ⟨hpU, hsurj, _⟩ := hp.2.2.1
  apply hinf (n j) (hn j)
  intro y hy
  obtain ⟨z, hz⟩ := hsurj ⟨y, hy⟩
  have hzy : p z = y := congrArg Subtype.val hz
  have hz' := (hL j).2.1 z.property
  change p (L j z) = G^[n j] (p z) at hz'
  rw [show L j z = z from hj z.property, hzy] at hz'
  exact hz'.symm

end YeChenII.ClDeck
