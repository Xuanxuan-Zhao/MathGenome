import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClDeckquot
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClDeck
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClRotation
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtEndChart
import Mathlib.Topology.Algebra.Order.ArchimedeanDiscrete
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Batteries.Tactic.OpenPrivate

noncomputable section

namespace YeChenII.ClDeckquot

open Set Filter Function D12Complex GermSpec ClDeckSpec ClDeckquotSpec
open CoverdefsSpec LiftSpec ClRotationSpec RtEndChartSpec
open scoped Topology
open D12Complex.HalfplaneAutomorphisms (pair_comp pair_symm)
open private disk_id deck_fixedPointFree lift_eq lift_pair from MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClDeck
open private biholo_mapsTo chart_centralizer_dilation chart_centralizer_translation
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.ClCentralizer

local notation "D" => DiskSpec.unitDisk
local notation "H" => D12Complex.upperHalfPlane
local notation "S" => DiskSpec.S
local notation "act" => halfPlaneAction

private theorem disk_open : IsOpen D := Metric.isOpen_ball
private theorem disk_zero : (0 : ℂ) ∈ D := Metric.mem_ball_self zero_lt_one
private theorem disk_preconnected : IsPreconnected D := (convex_ball _ _).isPreconnected

private theorem deck_through {U : Set S} {p : ℂ → S}
    (hp : IsPlaneSphereHolomorphicCover D U p) {z w : ℂ} (hz : z ∈ D) (hw : w ∈ D)
    (hzw : p z = p w) : ∃ g, IsDiskDeck p g ∧ g z = w := by
  have hp' : HolomorphicCover (E := .plane) (B := .sphere) D U p := hp
  have hmap := hp.2.2.1.1
  obtain ⟨g, hg, hgD, hgz, hgp, _⟩ :=
    Lift.pointed_holomorphic_lift (A := .plane) (E := .plane) (B := .sphere) Lift.unitDisk_simplyConnected hp' hp'.1 hmap hz hw hzw.symm
  obtain ⟨k, hk, hkD, hkw, hkp, _⟩ :=
    Lift.pointed_holomorphic_lift (A := .plane) (E := .plane) (B := .sphere) Lift.unitDisk_simplyConnected hp' hp'.1 hmap hw hz hzw
  have hgc := (Germs.holomorphic_iff D g).mp hg
  have hkc := (Germs.holomorphic_iff D k).mp hk
  have hc (l : ℂ → ℂ) (hl : ∀ x ∈ D, ContinuousAt l x) : ContinuousOn l D :=
    fun x hx => (hl x hx).continuousWithinAt
  have hgcon := hc g fun x hx => (hgc.2 x hx).1
  have hkcon := hc k fun x hx => (hkc.2 x hx).1
  refine ⟨g, ⟨⟨k, hg, hk, hgD, hkD, ?_, ?_⟩, hgp⟩, hgz⟩
  · exact lift_eq hp disk_preconnected (hkcon.comp hgcon hgD) continuousOn_id
      (hkD.comp hgD) (mapsTo_id D) (fun v hv => (hkp (hgD hv)).trans (hgp hv))
      hz (by simp [hgz, hkw])
  · exact lift_eq hp disk_preconnected (hgcon.comp hkcon hkD) continuousOn_id
      (hgD.comp hkD) (mapsTo_id D) (fun v hv => (hgp (hkD hv)).trans (hkp hv))
      hw (by simp [hgz, hkw])

private theorem action_maps (d : Bool) (t : ℝ) : MapsTo (act d t) H H := by
  intro z hz
  change 0 < z.im at hz
  change 0 < (act d t z).im
  cases d with
  | false => simpa only [halfPlaneAction, Bool.false_eq_true, ite_false, Complex.add_im,
      Complex.ofReal_im, add_zero] using hz
  | true => simpa only [halfPlaneAction, ite_true, Complex.mul_im, Complex.ofReal_im,
      Complex.ofReal_re, zero_mul, add_zero] using mul_pos (Real.exp_pos t) hz

@[simp] private theorem action_zero (d : Bool) (z : ℂ) : act d 0 z = z := by
  cases d <;> simp [halfPlaneAction]

private theorem action_add (d : Bool) (t u : ℝ) (z : ℂ) :
    act d (t + u) z = act d t (act d u z) := by
  cases d with
  | false => simp only [halfPlaneAction, Bool.false_eq_true, ite_false, Complex.ofReal_add]; ring
  | true => simp [halfPlaneAction, Real.exp_add, Complex.ofReal_mul, mul_assoc]

private theorem action_injective (d : Bool) {z : ℂ} (hz : z ∈ H) :
    Injective (fun t => act d t z) := by
  change 0 < z.im at hz
  have hz0 : z ≠ 0 := by intro e; simp [e] at hz
  intro t u he
  cases d with
  | false =>
    have e : (t : ℂ) = (u : ℂ) := add_left_cancel he
    exact_mod_cast e
  | true =>
    have e : (Real.exp t : ℂ) = (Real.exp u : ℂ) := mul_right_cancel₀ hz0 he
    apply Real.exp_injective
    exact_mod_cast e

private theorem action_continuous (d : Bool) (z : ℂ) :
    Continuous (fun t => act d t z) := by
  cases d
  · exact continuous_const.add Complex.continuous_ofReal
  · exact (Complex.continuous_ofReal.comp Real.continuous_exp).mul continuous_const

private def periodSubgroup (P : ℂ → S) (d : Bool) : AddSubgroup ℝ where
  carrier := {t | ∀ z ∈ H, P (act d t z) = P z}
  zero_mem' := by simp
  add_mem' := fun ht hu z hz => by
    rw [action_add, ht _ (action_maps _ _ hz), hu _ hz]
  neg_mem' := fun {t} ht z hz => by
    have e := ht _ (action_maps d (-t) hz)
    rw [← action_add, add_neg_cancel, action_zero] at e
    exact e.symm

private theorem cyclic_of_local_isolation (A : AddSubgroup ℝ)
    (hn : ∃ t ∈ A, (t : ℝ) ≠ 0)
    (hi : ∃ W : Set ℝ, IsOpen W ∧ 0 ∈ W ∧ ∀ t ∈ W, t ∈ A → t = 0) :
    ∃ b : ℝ, 0 < b ∧ ∀ t : ℝ, t ∈ A ↔ ∃ j : ℤ, t = (j : ℝ) * b := by
  obtain ⟨W, hW, h0, hi⟩ := hi
  have hd : ¬ Dense (A : Set ℝ) := by
    obtain ⟨ε, hε, hεW⟩ := Metric.isOpen_iff.mp hW 0 h0
    intro hd
    obtain ⟨t, ht, htA⟩ := hd.inter_open_nonempty (Ioo 0 ε) isOpen_Ioo
      (nonempty_Ioo.mpr hε)
    have htW : t ∈ W := hεW (by simpa [Real.dist_eq, abs_of_pos ht.1] using ht.2)
    exact ht.1.ne' (hi t htW htA)
  have hc := A.dense_or_isCyclic.resolve_left hd
  obtain ⟨b, rfl⟩ := A.isAddCyclic_iff_exists_zmultiples_eq_top.mp hc
  have hb : b ≠ 0 := by
    rintro rfl
    simp at hn
  have hpos (c : ℝ) (hc : 0 < c) :
      ∃ b' : ℝ, 0 < b' ∧ ∀ t : ℝ, t ∈ AddSubgroup.zmultiples c ↔
        ∃ j : ℤ, t = (j : ℝ) * b' :=
    ⟨c, hc, fun t => by simp only [AddSubgroup.mem_zmultiples_iff, zsmul_eq_mul, eq_comm]⟩
  rcases lt_or_gt_of_ne hb with h | h
  · simpa only [AddSubgroup.zmultiples_neg] using hpos (-b) (neg_pos.mpr h)
  · exact hpos b h

private theorem periods_in_chart {U : Set S} {p : ℂ → S} {C Ci : ℂ → ℂ}
    (hp : IsPlaneSphereHolomorphicCover D U p) (hC : BiholomorphicPair D H C Ci)
    (dilation : Bool)
    (hforms : ∀ g, IsDiskDeck p g → ∃ t, EqOn (C ∘ g) (act dilation t ∘ C) D)
    (hne : ∃ g, IsDiskDeck p g ∧ ¬ EqOn g id D) :
    ∃ b : ℝ, 0 < b ∧ HasCyclicFibres (p ∘ Ci) dilation b := by
  let P := p ∘ Ci
  let A := periodSubgroup P dilation
  have hparam {g : ℂ → ℂ} (hg : IsDiskDeck p g) {t : ℝ}
      (ht : EqOn (C ∘ g) (act dilation t ∘ C) D) : t ∈ A := by
    intro v hv
    have he : C (g (Ci v)) = act dilation t v := by
      simpa only [comp_apply, hC.2.2.2.2.2 hv] using ht (hC.2.2.2.1 hv)
    change p (Ci (act dilation t v)) = p (Ci v)
    rw [← he, hC.2.2.2.2.1 (biholo_mapsTo hg.1 (hC.2.2.2.1 hv))]
    exact hg.2 (hC.2.2.2.1 hv)
  have hnonzero : ∃ t ∈ A, (t : ℝ) ≠ 0 := by
    obtain ⟨g, hg, hgid⟩ := hne
    obtain ⟨t, ht⟩ := hforms g hg
    refine ⟨t, hparam hg ht, ?_⟩
    rintro rfl
    apply hgid
    intro z hz
    apply hC.2.2.2.2.1.injOn (biholo_mapsTo hg.1 hz) hz
    simpa only [comp_apply, action_zero] using ht hz
  have hisol : ∃ W : Set ℝ, IsOpen W ∧ 0 ∈ W ∧ ∀ t ∈ W, t ∈ A → t = 0 := by
    obtain ⟨W, Z, k, hW, _, h0, _, _, _, _, _, hk, _, _⟩ := hp.2.2.2 0 disk_zero
    let e := C 0
    have he : e ∈ H := hC.2.2.1 disk_zero
    have hc : ContinuousOn Ci H := fun x hx => (hC.2.1.2 x hx).continuousAt.continuousWithinAt
    have hv : Continuous (fun t => act dilation t e) := action_continuous _ _
    let V := (fun t => Ci (act dilation t e)) ⁻¹' W
    have hV : IsOpen V :=
      (continuousOn_univ.mp
        (hc.comp hv.continuousOn (fun _ _ => action_maps _ _ he))).isOpen_preimage _ hW
    have hV0 : 0 ∈ V := by simpa [V, e, hC.2.2.2.2.1 disk_zero] using h0
    refine ⟨V, hV, hV0, fun t ht htA => ?_⟩
    have heq : Ci (act dilation t e) = Ci e := by
      have ht' : p (Ci (act dilation t e)) = p (Ci e) := htA e he
      rw [hC.2.2.2.2.1 disk_zero] at ht' ⊢
      exact hk.injOn ht h0 ht'
    apply action_injective dilation he
    change act dilation t e = act dilation 0 e
    rw [action_zero]
    exact hC.2.2.2.2.2.injOn (action_maps _ _ he) he heq
  obtain ⟨b, hb, hA⟩ := cyclic_of_local_isolation A hnonzero hisol
  refine ⟨b, hb, fun z hz w hw => ?_⟩
  constructor
  · intro he
    obtain ⟨g, hg, hgw⟩ := deck_through hp (hC.2.2.2.1 hz) (hC.2.2.2.1 hw) he
    obtain ⟨t, ht⟩ := hforms g hg
    obtain ⟨j, rfl⟩ := (hA t).mp (hparam hg ht)
    refine ⟨j, ?_⟩
    simpa only [comp_apply, hgw, hC.2.2.2.2.2 hw, hC.2.2.2.2.2 hz] using
      ht (hC.2.2.2.1 hz)
  · rintro ⟨j, rfl⟩
    have hm : (j : ℝ) * b ∈ A := (hA _).mpr ⟨j, rfl⟩
    exact (hm z hz).symm

private theorem action_holomorphic (d : Bool) (b : ℝ) :
    D12Complex.HolomorphicOn H (act d b) := by
  have hopen : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  refine ⟨hopen, fun z _ => ?_⟩
  cases d
  · exact differentiableAt_id.add_const _
  · exact differentiableAt_id.const_mul _

private theorem deck_powers_in_chart {U : Set S} {p : ℂ → S} {C Ci : ℂ → ℂ}
    {d : Bool} {b : ℝ} (hp : IsPlaneSphereHolomorphicCover D U p)
    (hC : BiholomorphicPair D H C Ci)
    (hP : HasCyclicFibres (p ∘ Ci) d b) :
    (∀ g, IsDiskDeck p g → ∃ j : ℤ, EqOn (C ∘ g) (act d ((j : ℝ) * b) ∘ C) D) ∧
    (∀ j : ℤ, ∃ g, IsDiskDeck p g ∧ EqOn (C ∘ g) (act d ((j : ℝ) * b) ∘ C) D) := by
  have hpowers (j : ℤ) : ∃ g, IsDiskDeck p g ∧ EqOn (C ∘ g) (act d ((j : ℝ) * b) ∘ C) D := by
    let t := (j : ℝ) * b
    let g := Ci ∘ (act d t ∘ C)
    let gi := Ci ∘ (act d (-t) ∘ C)
    have hpair : BiholomorphicPair H H (act d t) (act d (-t)) :=
      ⟨action_holomorphic d t, action_holomorphic d (-t), action_maps d t, action_maps d (-t),
        fun _ _ => by rw [← action_add, neg_add_cancel, action_zero],
        fun _ _ => by rw [← action_add, add_neg_cancel, action_zero]⟩
    have hg : BiholomorphicPair D D g gi := by
      simpa only [g, gi, comp_assoc] using pair_comp hC (pair_comp hpair (pair_symm hC))
    refine ⟨g, ⟨⟨gi, hg⟩, fun z hz => ?_⟩, fun z hz => ?_⟩
    · have hzH := hC.2.2.1 hz
      have he := (hP _ hzH _ (action_maps d t hzH)).mpr ⟨j, rfl⟩
      exact he.symm.trans (congrArg p (hC.2.2.2.2.1 hz))
    · exact hC.2.2.2.2.2 (action_maps d t (hC.2.2.1 hz))
  refine ⟨fun g hg => ?_, hpowers⟩
  have hg0 := biholo_mapsTo hg.1 disk_zero
  have h0 := hC.2.2.1 disk_zero
  have he : (p ∘ Ci) (C 0) = (p ∘ Ci) (C (g 0)) := by
    simpa only [comp_apply, hC.2.2.2.2.1 disk_zero, hC.2.2.2.2.1 hg0] using (hg.2 disk_zero).symm
  obtain ⟨j, hj⟩ := (hP _ h0 _ (hC.2.2.1 hg0)).mp he
  obtain ⟨g', hg', hj'⟩ := hpowers j
  have hg'0 := biholo_mapsTo hg'.1 disk_zero
  have heq : g 0 = g' 0 :=
    hC.2.2.2.2.1.injOn hg0 hg'0 (hj.trans (hj' disk_zero).symm)
  have hgg' := (ClDeck.diskDeck_free_discrete hp).1 g g' hg hg' 0 disk_zero heq
  exact ⟨j, fun z hz => (congrArg C (hgg' hz)).trans (hj' hz)⟩

theorem abelianDiskDeck_periods : abelianDiskDeck_periods_type := by
  intro U p hp hab hnt
  obtain ⟨f, hf, hne⟩ := id hnt
  obtain ⟨C, Ci, hC, ha | hb⟩ := (diskAutomorphism_normalForm f hf.1).mp
    (deck_fixedPointFree hp hf hne)
  · obtain ⟨a, ha, ha1, hR⟩ := ha
    have hforms (g : ℂ → ℂ) (hg : IsDiskDeck p g) :
        ∃ t, EqOn (C ∘ g) (act true t ∘ C) D := by
      obtain ⟨s, hs, h⟩ := chart_centralizer_dilation hC (biholo_mapsTo hf.1) hg.1
        ha ha1 hR (hab g f hg hf)
      exact ⟨Real.log s, by simpa [halfPlaneAction, Real.exp_log hs, comp_def] using h⟩
    obtain ⟨b, hb, hP⟩ := periods_in_chart hp hC true hforms hnt
    exact ⟨C, Ci, hC, true, b, hb, hP, deck_powers_in_chart hp hC hP⟩
  · obtain ⟨b, hb, hR⟩ := hb
    have hforms (g : ℂ → ℂ) (hg : IsDiskDeck p g) :
        ∃ t, EqOn (C ∘ g) (act false t ∘ C) D :=
      chart_centralizer_translation hC (biholo_mapsTo hf.1) hg.1 hb hR (hab g f hg hf)
    obtain ⟨a, ha, hP⟩ := periods_in_chart hp hC false hforms hnt
    exact ⟨C, Ci, hC, false, a, ha, hP, deck_powers_in_chart hp hC hP⟩

open private chart_inverse_continuous from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs

private theorem holomorphic_of_local {A B : Model} {U : Set A.Point}
    {f : A.Point → B.Point} (hU : IsOpen U)
    (hloc : ∀ x ∈ U, ∃ W, ∃ g : A.Point → B.Point,
      x ∈ W ∧ Holomorphic W g ∧ EqOn f g W) : Holomorphic U f := by
  apply (Germs.holomorphic_iff U f).mpr
  refine ⟨hU, fun x hx => ?_⟩
  obtain ⟨W, g, hxW, hg, he⟩ := hloc x hx
  obtain ⟨hW, hh⟩ := (Germs.holomorphic_iff W g).mp hg
  have hWn : ∀ᶠ y in 𝓝 x, y ∈ W := hW.mem_nhds hxW
  have heq : f =ᶠ[𝓝 x] g := hWn.mono fun _ hy => he hy
  have h := hh x hxW
  refine ⟨h.1.congr heq.symm, fun c d hc hd => ?_⟩
  have hd' : g x ∈ (GermSpec.chart d).source := he hxW ▸ hd
  apply (h.2 c d hc hd').congr
  have hct : Tendsto (GermSpec.chart c).symm (𝓝 (GermSpec.chart c x)) (𝓝 x) := by
    simpa only [(GermSpec.chart c).left_inv hc] using
      (chart_inverse_continuous c ((GermSpec.chart c).map_source hc)).tendsto
  exact (heq.symm.comp_tendsto hct).mono
      fun z hz => congrArg (GermSpec.chart d) hz

private theorem cover_surj {U : Set S} {p : ℂ → S}
    (hp : IsPlaneSphereHolomorphicCover D U p) : SurjOn p D U := by
  intro x hx
  obtain ⟨z, hz⟩ := hp.2.2.1.2.1 ⟨x, hx⟩
  exact ⟨z.val, z.property, congrArg Subtype.val hz⟩

private theorem quotient_coordinates {U : Set S} {p : ℂ → S} {A : Set ℂ} {q : ℂ → ℂ}
    (hp : IsPlaneSphereHolomorphicCover D U p) (hA : IsOpen A)
    (hqm : MapsTo q D A) (hqs : SurjOn q D A)
    (hqd : ∀ z ∈ D, ∃ a ≠ 0, HasStrictDerivAt q a z)
    (hfib : ∀ z ∈ D, ∀ w ∈ D, q z = q w ↔ p z = p w) :
    ∃ (φ : ℂ → S) (ψ : S → ℂ),
      DiskSpec.PlaneSphereHolomorphicOn A φ ∧ DiskSpec.SpherePlaneHolomorphicOn U ψ ∧
      MapsTo φ A U ∧ MapsTo ψ U A ∧ InvOn ψ φ A U ∧
      EqOn (φ ∘ q) p D ∧ EqOn (ψ ∘ p) q D := by
  classical
  let preq (w : ℂ) := if hw : w ∈ A then (hqs hw).choose else 0
  let prep (x : S) := if hx : x ∈ U then (cover_surj hp hx).choose else 0
  have hpreq {w : ℂ} (hw : w ∈ A) : preq w ∈ D ∧ q (preq w) = w := by
    simpa [preq, hw] using (hqs hw).choose_spec
  have hprep {x : S} (hx : x ∈ U) : prep x ∈ D ∧ p (prep x) = x := by
    simpa [prep, hx] using (cover_surj hp hx).choose_spec
  let φ := p ∘ preq
  let ψ := q ∘ prep
  have hφ : EqOn (φ ∘ q) p D := fun z hz =>
    (hfib _ (hpreq (hqm hz)).1 z hz).mp (hpreq (hqm hz)).2
  have hψ : EqOn (ψ ∘ p) q D := fun z hz =>
    (hfib _ (hprep (hp.2.2.1.1 hz)).1 z hz).mpr (hprep (hp.2.2.1.1 hz)).2
  have hφU : MapsTo φ A U := fun _ hw => hp.2.2.1.1 (hpreq hw).1
  have hψA : MapsTo ψ U A := fun _ hx => hqm (hprep hx).1
  refine ⟨φ, ψ, ?_, ?_, hφU, hψA,
    ⟨fun w hw => (hψ (hpreq hw).1).trans (hpreq hw).2,
      fun x hx => (hφ (hprep hx).1).trans (hprep hx).2⟩, hφ, hψ⟩
  · apply holomorphic_of_local (A := .plane) (B := .sphere) hA
    intro w hw
    obtain ⟨z, hz, rfl⟩ := hqs hw
    obtain ⟨a, ha, hd⟩ := hqd z hz
    let e := (hd.hasStrictFDerivAt_equiv ha).toOpenPartialHomeomorph q
    have hze : z ∈ e.source := (hd.hasStrictFDerivAt_equiv ha).mem_toOpenPartialHomeomorph_source
    let W := e.target ∩ e.symm ⁻¹' D
    have hWo : IsOpen W := e.isOpen_inter_preimage_symm disk_open
    have hzW : q z ∈ W := ⟨e.map_source hze, show e.symm (e z) ∈ D by rw [e.left_inv hze]; exact hz⟩
    have hLD : MapsTo e.symm W D := fun _ hv => hv.2
    have hLdiff : D12Complex.HolomorphicOn W e.symm := by
      refine ⟨hWo, fun v hv => ?_⟩
      obtain ⟨c, hc, hqv⟩ := hqd (e.symm v) hv.2
      have hsource : e.symm v ∈ e.source := e.map_target hv.1
      have hsn : ∀ᶠ u in 𝓝 (e.symm v), u ∈ e.source := e.open_source.mem_nhds hsource
      have heq : ∀ᶠ u in 𝓝 (e.symm v), e.symm (q u) = u :=
        hsn.mono fun u hu => e.left_inv hu
      have hv' : q (e.symm v) = v := e.right_inv hv.1
      have hdiff := (hqv.to_local_left_inverse hc heq).hasDerivAt.differentiableAt
      rwa [hv'] at hdiff
    refine ⟨W, p ∘ e.symm, hzW, Germs.holomorphic_comp (M := .plane) (N := .plane) (P := .sphere)
      hLdiff hp.1 hLD, ?_⟩
    intro v hv
    simpa only [comp_apply, show q (e.symm v) = v from e.right_inv hv.1] using hφ (hLD hv)
  · apply holomorphic_of_local (A := .sphere) (B := .plane) hp.2.1
    intro x hx
    obtain ⟨z, hz, rfl⟩ := cover_surj hp hx
    obtain ⟨W, Z, k, _, _, _, hzZ, hWD, _, _, hkW, _, hpk, hk⟩ := hp.2.2.2 z hz
    have hqhol : D12Complex.HolomorphicOn D q :=
      ⟨disk_open, fun v hv => (hqd v hv).choose_spec.2.hasDerivAt.differentiableAt⟩
    refine ⟨Z, q ∘ k, hzZ, Germs.holomorphic_comp (M := .sphere) (N := .plane) (P := .plane)
      hk hqhol (fun _ hv => hWD (hkW hv)), ?_⟩
    intro v hv
    simpa only [comp_apply, hpk hv] using hψ (hWD (hkW hv))

private def stripParameter (d : Bool) (b : ℝ) (z : ℂ) : ℂ :=
  (if d then Complex.log z else z) / (b : ℂ)

private def annulusRadius (d : Bool) (b : ℝ) : ℝ :=
  if d then Real.exp (-(2 * Real.pi) * (Real.pi / b)) else 0

private def stripCap (d : Bool) (b : ℝ) : Option ℝ :=
  if d then some (Real.pi / b) else none

private def quotientChart (d : Bool) (b : ℝ) : ℂ → ℂ :=
  RtEndChartSpec.chart true ∘ stripParameter d b

private theorem slit_of_upper {z : ℂ} (hz : z ∈ H) : z ∈ Complex.slitPlane := by
  change 0 < z.im at hz
  exact Complex.mem_slitPlane_iff.mpr (Or.inr hz.ne')

private theorem log_im_bounds {z : ℂ} (hz : z ∈ H) :
    0 < (Complex.log z).im ∧ (Complex.log z).im < Real.pi := by
  change 0 < z.im at hz
  rw [Complex.log_im]
  exact ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hz.le)
    (fun e => hz.ne' (Complex.arg_eq_zero_iff.mp e.symm).2),
    Complex.arg_lt_pi_iff.mpr (Or.inr hz.ne')⟩

private theorem stripParameter_maps (d : Bool) {b : ℝ} (hb : 0 < b) :
    MapsTo (stripParameter d b) H (strip true 0 (stripCap d b)) := by
  intro z hz
  cases d
  · change 0 < z.im at hz
    simp [stripParameter, stripCap, strip, height, Complex.div_ofReal_im, hb, hz]
  · obtain ⟨hpos, hlt⟩ := log_im_bounds hz
    simp [stripParameter, stripCap, strip, height, Complex.div_ofReal_im, hb, hpos,
      div_lt_div_iff_of_pos_right hb, hlt]

private theorem stripParameter_surj (d : Bool) {b : ℝ} (hb : 0 < b) :
    SurjOn (stripParameter d b) H (strip true 0 (stripCap d b)) := by
  have hbC : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  intro w hw
  have hm : ((b : ℂ) * w).im = b * w.im := by simp [Complex.mul_im]
  cases d with
  | false =>
    have hw' : 0 < w.im := hw.1
    refine ⟨(b : ℂ) * w, ?_, ?_⟩
    · change 0 < ((b : ℂ) * w).im
      rw [hm]
      positivity
    · simp [stripParameter, mul_div_cancel_left₀, hbC]
  | true =>
    have hw' : 0 < w.im ∧ w.im < Real.pi / b := by simpa [strip, stripCap, height] using hw
    have h₀ : 0 < ((b : ℂ) * w).im := hm ▸ mul_pos hb hw'.1
    have hπ : ((b : ℂ) * w).im < Real.pi := by
      rw [hm, mul_comm]
      exact (lt_div_iff₀ hb).mp hw'.2
    refine ⟨Complex.exp ((b : ℂ) * w), ?_, ?_⟩
    · change 0 < (Complex.exp ((b : ℂ) * w)).im
      rw [Complex.exp_im]
      exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi h₀ hπ)
    · simp [stripParameter, Complex.log_exp (show -Real.pi < ((b : ℂ) * w).im by
        linarith [Real.pi_pos]) hπ.le, mul_div_cancel_left₀, hbC]

private theorem stripParameter_inj (d : Bool) {b : ℝ} (hb : 0 < b) :
    InjOn (stripParameter d b) H := by
  have hbC : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  intro z hz w hw e
  cases d with
  | false => exact (div_left_inj' hbC).mp e
  | true =>
    have he : Complex.log z = Complex.log w := (div_left_inj' hbC).mp e
    simpa only [Complex.exp_log (Complex.slitPlane_ne_zero (slit_of_upper hz)),
      Complex.exp_log (Complex.slitPlane_ne_zero (slit_of_upper hw))] using congrArg Complex.exp he

private theorem stripParameter_add (d : Bool) (b t : ℝ)
    {z : ℂ} (hz : z ∈ H) :
    stripParameter d b (act d t z) = stripParameter d b z + ((t / b : ℝ) : ℂ) := by
  cases d
  · simp [stripParameter, halfPlaneAction, add_div]
  · simp only [stripParameter, halfPlaneAction, ite_true,
      Complex.log_ofReal_mul (Real.exp_pos t) (Complex.slitPlane_ne_zero (slit_of_upper hz)),
      Real.log_exp, Complex.ofReal_div, add_div]
    exact add_comm _ _

private theorem quotientChart_fibres (d : Bool) {b : ℝ} (hb : 0 < b)
    {z w : ℂ} (hz : z ∈ H) (hw : w ∈ H) :
    quotientChart d b z = quotientChart d b w ↔
      ∃ j : ℤ, w = act d ((j : ℝ) * b) z := by
  rw [quotientChart, comp_apply, comp_apply, (stripExponential true 0 (stripCap d b)).2.2.2.2]
  have he (j : ℤ) : stripParameter d b (act d ((j : ℝ) * b) z) =
      stripParameter d b z + (j : ℂ) := by
    rw [stripParameter_add d b _ hz, mul_div_cancel_right₀ _ hb.ne']
    simp
  exact exists_congr fun j => ⟨fun h =>
    stripParameter_inj d hb hw (action_maps d _ hz) (h.trans (he j).symm),
    fun h => h.symm ▸ he j⟩

private theorem quotientChart_deriv (d : Bool) {b : ℝ} (hb : 0 < b) {z : ℂ} (hz : z ∈ H) :
    ∃ a ≠ 0, HasStrictDerivAt (quotientChart d b) a z := by
  have hbC : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have hp : ∃ a ≠ 0, HasStrictDerivAt (stripParameter d b) a z := by
    cases d
    · exact ⟨1 / (b : ℂ), div_ne_zero one_ne_zero hbC, (hasStrictDerivAt_id z).div_const _⟩
    · have hsl := slit_of_upper hz
      exact ⟨z⁻¹ / (b : ℂ), div_ne_zero (inv_ne_zero (Complex.slitPlane_ne_zero hsl)) hbC,
        (Complex.hasStrictDerivAt_log hsl).div_const _⟩
  obtain ⟨a, ha, hp⟩ := hp
  obtain ⟨hd, hn⟩ := (stripExponential true 0 (stripCap d b)).2.2.2.1 (stripParameter d b z)
  exact ⟨_, mul_ne_zero hn ha, hd.comp z hp⟩

private theorem annulus_eq_chartDomain (d : Bool) (b : ℝ) :
    roundAnnulus (annulusRadius d b) 1 = chartDomain 0 (stripCap d b) := by
  cases d <;> simp [roundAnnulus, annulusRadius, chartDomain, stripCap, radius]

private theorem plane_continuousOn {A : Set ℂ} {f : ℂ → ℂ}
    (h : D12Complex.HolomorphicOn A f) : ContinuousOn f A :=
  fun z hz => (h.2 z hz).continuousAt.continuousWithinAt

private theorem lift_period_intertwining {U : Set S} {p : ℂ → S} {C Ci : ℂ → ℂ}
    {d : Bool} {b : ℝ} {F : ℂ → ℂ} {G : S → S}
    (hp : IsPlaneSphereHolomorphicCover D U p) (hC : BiholomorphicPair D H C Ci)
    (hP : HasCyclicFibres (p ∘ Ci) d b)
    (hF : D12Complex.HolomorphicOn H F) (hFH : MapsTo F H H)
    (hFG : EqOn ((p ∘ Ci) ∘ F) (G ∘ (p ∘ Ci)) H) :
    ∃ j : ℤ, EqOn (F ∘ act d b) (act d ((j : ℝ) * b) ∘ F) H := by
  let P := p ∘ Ci
  let T := act d b
  have hT : MapsTo T H H := action_maps d b
  have hper {z : ℂ} (hz : z ∈ H) (j : ℤ) :
      P (act d ((j : ℝ) * b) z) = P z :=
    ((hP z hz _ (action_maps d _ hz)).mpr ⟨j, rfl⟩).symm
  have hper1 {z : ℂ} (hz : z ∈ H) : P (T z) = P z := by
    simpa [T] using hper hz 1
  let v := C 0
  have hv : v ∈ H := hC.2.2.1 disk_zero
  have he (z : ℂ) (hz : z ∈ H) : P (F (T z)) = P (F z) := by
    rw [show P (F (T z)) = G (P (T z)) from hFG (hT hz),
      show P (F z) = G (P z) from hFG hz, hper1 hz]
  obtain ⟨j, hj⟩ := (hP (F v) (hFH hv) _ (hFH (hT hv))).mp (he v hv).symm
  let J := act d ((j : ℝ) * b)
  have hJ : MapsTo J H H := action_maps d _
  let L := Ci ∘ (F ∘ (T ∘ C))
  let M := Ci ∘ (J ∘ (F ∘ C))
  have hLD : MapsTo L D D := hC.2.2.2.1.comp (hFH.comp (hT.comp hC.2.2.1))
  have hMD : MapsTo M D D := hC.2.2.2.1.comp (hJ.comp (hFH.comp hC.2.2.1))
  have hCc := plane_continuousOn hC.1
  have hCic := plane_continuousOn hC.2.1
  have hFc := plane_continuousOn hF
  have hTc := plane_continuousOn (action_holomorphic d b)
  have hJc := plane_continuousOn (action_holomorphic d ((j : ℝ) * b))
  have hLc : ContinuousOn L D := hCic.comp (hFc.comp (hTc.comp hCc hC.2.2.1)
    (hT.comp hC.2.2.1)) (hFH.comp (hT.comp hC.2.2.1))
  have hMc : ContinuousOn M D := hCic.comp (hJc.comp (hFc.comp hCc hC.2.2.1)
    (hFH.comp hC.2.2.1)) (hJ.comp (hFH.comp hC.2.2.1))
  have heq : EqOn (p ∘ L) (p ∘ M) D := fun z hz =>
    (he (C z) (hC.2.2.1 hz)).trans (hper (hFH (hC.2.2.1 hz)) j).symm
  have hLM := lift_eq hp disk_preconnected hLc hMc hLD hMD heq disk_zero (congrArg Ci hj)
  refine ⟨j, fun z hz => ?_⟩
  have hz' : Ci z ∈ D := hC.2.2.2.1 hz
  have hl : Ci (F (T z)) = Ci (J (F z)) := by
    simpa only [L, M, comp_apply, hC.2.2.2.2.2 hz] using hLM hz'
  exact hC.2.2.2.2.2.injOn (hFH (hT hz)) (hJ (hFH hz)) hl

private theorem intertwining_integer_powers {d : Bool} {b : ℝ} {F : ℂ → ℂ} {j : ℤ}
    (he : EqOn (F ∘ act d b) (act d ((j : ℝ) * b) ∘ F) H) :
    ∀ k : ℤ, ∀ z ∈ H, F (act d ((k : ℝ) * b) z) =
      act d (((k * j : ℤ) : ℝ) * b) (F z) := by
  have hstep {t u : ℝ} {z : ℂ} (hz : z ∈ H)
      (h : F (act d t z) = act d u (F z)) :
      F (act d (t + b) z) = act d (u + (j : ℝ) * b) (F z) := by
    rw [add_comm t, add_comm u, action_add, action_add]
    rw [show F (act d b (act d t z)) = act d ((j : ℝ) * b) (F (act d t z)) from
      he (action_maps d t hz), h]
  have hback {t u : ℝ} {z : ℂ} (hz : z ∈ H)
      (h : F (act d t z) = act d u (F z)) :
      F (act d (t - b) z) = act d (u - (j : ℝ) * b) (F z) := by
    have hh := he (action_maps d (t - b) hz)
    change F (act d b (act d (t - b) z)) =
      act d ((j : ℝ) * b) (F (act d (t - b) z)) at hh
    rw [← action_add, show b + (t - b) = t by ring, h] at hh
    have hh' := congrArg (act d (-((j : ℝ) * b))) hh
    rwa [← action_add, ← action_add, neg_add_cancel, action_zero, show -(↑j * b) + u = u - ↑j * b by ring, eq_comm] at hh'
  intro k
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    intro z hz
    simpa only [add_mul, Int.cast_add, Int.cast_one, Int.cast_mul, one_mul] using
      hstep hz (ih z hz)
  | pred k ih =>
    intro z hz
    simpa only [sub_mul, Int.cast_sub, Int.cast_one, Int.cast_mul, one_mul] using
      hback hz (ih z hz)

open D12Complex.HalfplaneAutomorphisms (RealCoefficients realFraction)
open private intertwining_matrices translationMatrix det_translationMatrix fraction_translationMatrix
  matrix_entries affine_fraction from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.ClCentralizer

private theorem halfPlane_translation_cannot_reverse {b : ℝ} (hb : 0 < b)
    {F : ℂ → ℂ} (hF : IsBiholomorphism H H F)
    (he : EqOn (F ∘ act false b) (act false (-b) ∘ F) H) : False := by
  obtain ⟨M, hM, hEq⟩ := (HalfplaneAutomorphisms.classification F).mp hF
  obtain ⟨r, _, hr⟩ := intertwining_matrices
    (P := translationMatrix b) (Q := translationMatrix (-b))
    hM (by simp [det_translationMatrix]) (by simp [det_translationMatrix]) hEq (by
      simpa only [halfPlaneAction, Bool.false_eq_true, ite_false, comp_def,
        fraction_translationMatrix] using he)
  have h00 := matrix_entries hr 0 0
  have h01 := matrix_entries hr 0 1
  have h10 := matrix_entries hr 1 0
  have h11 := matrix_entries hr 1 1
  simp [translationMatrix, Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h10 h11
  have hc : M 1 0 = 0 := by
    by_contra hn
    have : r = 1 := sub_eq_zero.mp ((mul_eq_zero.mp
      (show M 1 0 * (r-1) = 0 by linear_combination -h10)).resolve_left hn)
    subst r
    simp only [one_mul] at h11
    exact hn ((mul_eq_zero.mp (show M 1 0 * b = 0 by linear_combination h11)).resolve_right hb.ne')
  have hd : M 1 1 ≠ 0 := by
    intro hn
    simp [Matrix.det_fin_two, hc, hn] at hM
  have hr₁ : r = 1 := by
    rw [hc, zero_mul, zero_add] at h11
    exact sub_eq_zero.mp ((mul_eq_zero.mp
      (show M 1 1 * (r-1) = 0 by linear_combination -h11)).resolve_left hd)
  subst r
  simp only [one_mul] at h01
  have had : M 0 0 = -M 1 1 := by
    have hsum := (mul_eq_zero.mp (show (M 0 0 + M 1 1) * b = 0 by
      linear_combination h01)).resolve_right hb.ne'
    linarith
  have hpos := (affine_fraction hM hc 0).1
  rw [had, neg_div, div_self hd] at hpos
  linarith

private theorem halfPlane_dilation_reverse_order_two {b : ℝ} (hb : 0 < b)
    {F : ℂ → ℂ} (hF : IsBiholomorphism H H F)
    (he : EqOn (F ∘ act true b) (act true (-b) ∘ F) H) :
    EqOn (F ∘ F) id H := by
  let M : RealCoefficients := !![0, -1; 1, 0]
  let J := realFraction M
  have hJform (z : ℂ) : J z = -1 / z := by simp [J, M, realFraction]
  have hJp := HalfplaneAutomorphisms.positive_biholomorphicPair M
    (by norm_num [M, Matrix.det_fin_two])
  have hJH := hJp.2.2.1
  have hFmap := biholo_mapsTo hF
  have hJF : IsBiholomorphism H H (J ∘ F) := by
    obtain ⟨Fi, hFi⟩ := hF
    exact ⟨_, pair_comp hFi hJp⟩
  have hcomm : EqOn (fun z => (J ∘ F) ((Real.exp b : ℂ) * z))
      (fun z => (Real.exp b : ℂ) * (J ∘ F) z) H := by
    intro z hz
    have hbC : (Real.exp b : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos b).ne'
    have hz0 := Complex.slitPlane_ne_zero (slit_of_upper (hFmap hz))
    change J (F (act true b z)) = (Real.exp b : ℂ) * J (F z)
    rw [show F (act true b z) = act true (-b) (F z) from he hz, hJform, hJform]
    simp only [halfPlaneAction, ite_true, Real.exp_neg, Complex.ofReal_inv]
    field_simp
  obtain ⟨s, hs, hJFs⟩ := (halfPlane_dilation_centralizer (Real.exp b) (Real.exp_pos b)
    (fun hh => hb.ne' (Real.exp_injective (hh.trans Real.exp_zero.symm))) _ hJF).mp hcomm
  have hJinv {z : ℂ} (hz : z ≠ 0) : J (J z) = z := by
    rw [hJform, hJform]
    field_simp
  have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hform {z : ℂ} (hz : z ∈ H) : F z = -1 / ((s : ℂ) * z) := by
    have hh : J (F z) = (s : ℂ) * z := hJFs hz
    simpa only [hJinv (Complex.slitPlane_ne_zero (slit_of_upper (hFmap hz))), hJform ((s : ℂ) * z)]
      using congrArg J hh
  intro z hz
  change F (F z) = z
  rw [hform (hFmap hz), hform hz]
  field_simp [Complex.slitPlane_ne_zero (slit_of_upper hz)]

private theorem quotientChart_action (d : Bool) (b t : ℝ) {z : ℂ}
    (hz : z ∈ H) :
    quotientChart d b (act d t z) =
      RtEndChartSpec.chart true ((t / b : ℝ) : ℂ) * quotientChart d b z := by
  simp only [quotientChart, comp_apply, stripParameter_add d b t hz, RtEndChartSpec.chart]
  rw [mul_add, Complex.exp_add, mul_comm]

private theorem halfPlane_lift_alternative {U : Set S} {p : ℂ → S} {C Ci : ℂ → ℂ}
    {d : Bool} {b : ℝ} {F Fi : ℂ → ℂ} {G K : S → S}
    (hp : IsPlaneSphereHolomorphicCover D U p) (hC : BiholomorphicPair D H C Ci)
    (hb : 0 < b) (hP : HasCyclicFibres (p ∘ Ci) d b)
    (hF : BiholomorphicPair H H F Fi)
    (hG : EqOn ((p ∘ Ci) ∘ F) (G ∘ (p ∘ Ci)) H)
    (hK : EqOn ((p ∘ Ci) ∘ Fi) (K ∘ (p ∘ Ci)) H) :
    (∃ t : ℝ, EqOn F (act d t) H) ∨ (d = true ∧ EqOn (F ∘ F) id H) := by
  obtain ⟨j, hj⟩ := lift_period_intertwining hp hC hP hF.1 hF.2.2.1 hG
  obtain ⟨k, hk⟩ := lift_period_intertwining hp hC hP hF.2.1 hF.2.2.2.1 hK
  have hz : (Complex.I : ℂ) ∈ H := by change 0 < Complex.I.im; simp
  have hji := intertwining_integer_powers hk j (F Complex.I) (hF.2.2.1 hz)
  have hjk : j * k = 1 := by
    have hbI := action_maps d b hz
    have hI : F (act d b Complex.I) = act d ((j : ℝ) * b) (F Complex.I) := hj hz
    rw [← hI, hF.2.2.2.2.1 hbI, hF.2.2.2.2.1 hz] at hji
    have ha := action_injective d hz hji
    have hreal : ((j * k : ℤ) : ℝ) = 1 := by
      apply mul_right_cancel₀ hb.ne'
      simpa only [one_mul] using ha.symm
    exact_mod_cast hreal
  have hjunit : j = 1 ∨ j = -1 := by
    exact Int.eq_one_or_neg_one_of_mul_eq_one hjk
  rcases hjunit with rfl | rfl
  · left
    rw [Int.cast_one, one_mul] at hj
    cases d
    · obtain ⟨t, ht⟩ := (halfPlane_translation_centralizer b hb.ne' F ⟨Fi, hF⟩).mp hj
      exact ⟨t, ht⟩
    · obtain ⟨s, hs, ht⟩ := (halfPlane_dilation_centralizer (Real.exp b) (Real.exp_pos b)
        (fun hh => hb.ne' (Real.exp_injective (hh.trans Real.exp_zero.symm))) F ⟨Fi, hF⟩).mp hj
      refine ⟨Real.log s, fun z hz => ?_⟩
      change F z = (Real.exp (Real.log s) : ℂ) * z
      rw [Real.exp_log hs]
      exact ht hz
  · rw [Int.cast_neg, Int.cast_one, neg_one_mul] at hj
    cases d
    · exact False.elim (halfPlane_translation_cannot_reverse hb ⟨Fi, hF⟩ hj)
    · exact Or.inr ⟨rfl, halfPlane_dilation_reverse_order_two hb ⟨Fi, hF⟩ hj⟩

private theorem biholo_strictDeriv {A B : Set ℂ} {C Ci : ℂ → ℂ}
    (h : BiholomorphicPair A B C Ci) {z : ℂ} (hz : z ∈ A) :
    ∃ a ≠ 0, HasStrictDerivAt C a z := by
  have ha : AnalyticAt ℂ C z :=
    Complex.analyticAt_iff_eventually_differentiableAt.mpr
      ((show ∀ᶠ v in 𝓝 z, v ∈ A from h.1.1.mem_nhds hz).mono fun v hv => h.1.2 v hv)
  have hc := ha.hasStrictDerivAt
  have hi := (h.2.1.2 _ (h.2.2.1 hz)).hasDerivAt
  have hcomp := hi.comp z hc.hasDerivAt
  have he : Ci ∘ C =ᶠ[𝓝 z] id :=
    (show ∀ᶠ v in 𝓝 z, v ∈ A from h.1.1.mem_nhds hz).mono fun v hv => h.2.2.2.2.1 hv
  have hh : deriv Ci (C z) * deriv C z = 1 :=
    (hcomp.congr_of_eventuallyEq he.symm).unique (hasDerivAt_id z)
  exact ⟨_, right_ne_zero_of_mul (hh.symm ▸ one_ne_zero), hc⟩

theorem cyclicDiskDeck_quotient : cyclicDiskDeck_quotient_type := by
  intro U p C Ci d b G K hp hC hb hP hGK
  let r := annulusRadius d b
  let A := roundAnnulus r 1
  let Q := quotientChart d b
  let q := Q ∘ C
  have hA : IsOpen A :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hAE : A = chartDomain 0 (stripCap d b) := annulus_eq_chartDomain d b
  obtain ⟨hchartm, hcharts, _⟩ := stripExponential true 0 (stripCap d b)
  have hQm : MapsTo Q H A := hAE ▸ hchartm.comp (stripParameter_maps d hb)
  have hQs : SurjOn Q H A := hAE ▸ hcharts.comp (stripParameter_surj d hb)
  have hqm : MapsTo q D A := hQm.comp hC.2.2.1
  have hqs : SurjOn q D A :=
    hQs.comp (fun z hz => ⟨Ci z, hC.2.2.2.1 hz, hC.2.2.2.2.2 hz⟩)
  have hqd (z : ℂ) (hz : z ∈ D) : ∃ a ≠ 0, HasStrictDerivAt q a z := by
    obtain ⟨a, ha, hd⟩ := quotientChart_deriv d hb (hC.2.2.1 hz)
    obtain ⟨c, hc, hcd⟩ := biholo_strictDeriv hC hz
    exact ⟨_, mul_ne_zero ha hc, hd.comp z hcd⟩
  have hfib (z : ℂ) (hz : z ∈ D) (w : ℂ) (hw : w ∈ D) : q z = q w ↔ p z = p w := by
    change Q (C z) = Q (C w) ↔ p z = p w
    rw [quotientChart_fibres d hb (hC.2.2.1 hz) (hC.2.2.1 hw)]
    simpa only [comp_apply, hC.2.2.2.2.1 hz, hC.2.2.2.2.1 hw] using
      (hP _ (hC.2.2.1 hz) _ (hC.2.2.1 hw)).symm
  obtain ⟨φ, ψ, hφ, hψ, hφm, hψm, hinv, hφq, hψp⟩ :=
    quotient_coordinates hp hA hqm hqs hqd hfib
  let P := p ∘ Ci
  have hφQ : EqOn (φ ∘ Q) P H := by
    intro z hz
    change φ (Q z) = p (Ci z)
    simpa only [q, comp_apply, hC.2.2.2.2.2 hz] using hφq (hC.2.2.2.1 hz)
  obtain ⟨e, he, hpe⟩ := cover_surj hp (hGK.2.2.1 (hp.2.2.1.1 disk_zero))
  obtain ⟨L, M, hLM, _, hLp, hMp⟩ := lift_pair hp hGK he hpe
  let F := C ∘ (L ∘ Ci)
  let Fi := C ∘ (M ∘ Ci)
  have hF : BiholomorphicPair H H F Fi := by
    have hh := pair_comp (pair_symm hC) (pair_comp hLM hC)
    simpa only [F, Fi, comp_assoc] using hh
  have hFG : EqOn (P ∘ F) (G ∘ P) H := by
    intro z hz
    simpa only [P, F, comp_apply, hC.2.2.2.2.1 (hLM.2.2.1 (hC.2.2.2.1 hz))] using
      hLp (hC.2.2.2.1 hz)
  have hFK : EqOn (P ∘ Fi) (K ∘ P) H := by
    intro z hz
    simpa only [P, Fi, comp_apply, hC.2.2.2.2.1 (hLM.2.2.2.1 (hC.2.2.2.1 hz))] using
      hMp (hC.2.2.2.1 hz)
  have hr0 : 0 ≤ r := by cases d <;> simp [r, annulusRadius, Real.exp_nonneg]
  have hr1 : r < 1 := by
    cases d
    · simp [r, annulusRadius]
    · change Real.exp (-(2 * Real.pi) * (Real.pi / b)) < 1
      rw [← Real.exp_zero, Real.exp_lt_exp]
      exact mul_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (div_pos Real.pi_pos hb)
  refine ⟨r, φ, ψ, rfl, hr0, hr1, hφ, hψ, hφm, hψm, hinv, ?_⟩
  rcases halfPlane_lift_alternative hp hC hb hP hF hFG hFK with ⟨t, ht⟩ | ⟨hd, hFF⟩
  · left
    let multiplier := RtEndChartSpec.chart true ((t / b : ℝ) : ℂ)
    refine ⟨multiplier, ?_, fun z hz => ?_⟩
    · simp [multiplier, RtEndChartSpec.chart, scale, Complex.norm_exp, Complex.mul_re]
    · obtain ⟨v, hv, rfl⟩ := hQs hz
      rw [show φ (Q v) = P v from hφQ hv, ← show P (F v) = G (P v) from hFG hv,
        ← show φ (Q (F v)) = P (F v) from hφQ (hF.2.2.1 hv), ht hv]
      exact congrArg φ (quotientChart_action d b t hv)
  · right
    refine ⟨hd, fun x hx => ?_⟩
    obtain ⟨z, hz, rfl⟩ := cover_surj hp hx
    have hv := hC.2.2.1 hz
    have hvx : P (C z) = p z := congrArg p (hC.2.2.2.2.1 hz)
    change G (G (p z)) = p z
    rw [← hvx, ← show P (F (C z)) = G (P (C z)) from hFG hv,
      ← show P (F (F (C z))) = G (P (F (C z))) from hFG (hF.2.2.1 hv)]
    exact congrArg P (hFF hv)

open private derivative_norm_chosen density_pos holomorphic_restrict chart_target_open from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs

private theorem derivative_norm_congr {A B : Model} {W : Set A.Point}
    {f g : A.Point → B.Point} (hW : IsOpen W) {x : A.Point} (hx : x ∈ W)
    (he : EqOn f g W) :
    derivativeNorm f x = derivativeNorm g x := by
  rw [derivative_norm_chosen, derivative_norm_chosen, he hx]
  let c := chosenChart A x
  have hc := Germs.chart_valid A x
  have ht : Tendsto (GermSpec.chart c).symm (𝓝 (GermSpec.chart c x)) (𝓝 x) := by
    simpa only [(GermSpec.chart c).left_inv hc] using
      (chart_inverse_continuous c ((GermSpec.chart c).map_source hc)).tendsto
  have hWn : ∀ᶠ y in 𝓝 x, y ∈ W := hW.mem_nhds hx
  have hfg : coordinateMap c (chosenChart B (g x)) f =ᶠ[𝓝 (GermSpec.chart c x)]
      coordinateMap c (chosenChart B (g x)) g :=
    (ht.eventually hWn).mono fun y hy => congrArg (GermSpec.chart (chosenChart B (g x))) (he hy)
  rw [hfg.deriv_eq]

private theorem fixed_derivative_norm {d : ℕ} (f : RatdefsSpec.Rat d) {m : ℕ} {x : S}
    (hx : RatdefsSpec.ratIterate f m x = x) :
    derivativeNorm (M := .sphere) (N := .sphere) (RatdefsSpec.ratIterate f m) x =
      ‖CyclesSpec.returnMultiplier f x m‖ := by
  rw [derivative_norm_chosen, hx]
  change ‖CyclesSpec.returnMultiplier f x m‖ * density .sphere _ / density .sphere _ = _
  exact mul_div_cancel_right₀ _ (density_pos .sphere _).ne'

private theorem sphere_id_derivative_norm (x : S) :
    derivativeNorm (M := .sphere) (N := .sphere) id x = 1 := by
  rw [derivative_norm_chosen]
  let c := chosenChart .sphere x
  have hc := Germs.chart_valid .sphere x
  have hcT : ∀ᶠ z in 𝓝 (GermSpec.chart c x), z ∈ (GermSpec.chart c).target :=
    (chart_target_open c).mem_nhds ((GermSpec.chart c).map_source hc)
  have hid : coordinateMap c c id =ᶠ[𝓝 (GermSpec.chart c x)] id :=
    hcT.mono fun _ hz => (GermSpec.chart c).right_inv hz
  rw [show (id : S → S) x = x from rfl, hid.deriv_eq, deriv_id, norm_one, one_mul,
    div_self (density_pos .sphere _).ne']

private theorem cover_derivative_ne_zero {U : Set S} {p : ℂ → S}
    (hp : IsPlaneSphereHolomorphicCover D U p) {z : ℂ} (hz : z ∈ D) :
    derivativeNorm (M := .plane) (N := .sphere) p z ≠ 0 := by
  obtain ⟨W, Z, k, hW, _, hzW, _, hWD, _, hpZ, _, hkp, _, hk⟩ := hp.2.2.2 z hz
  have hpW := holomorphic_restrict (M := .plane) (N := .sphere) hp.1 hW hWD
  have h := Germs.derivative_norm_comp (M := .plane) (N := .sphere) (P := .plane) hpW hk hpZ hzW
  have he : EqOn (k ∘ p) id W := hkp
  rw [derivative_norm_congr (A := .plane) (B := .plane) hW hzW he] at h
  change ‖deriv id z‖ = _ at h
  rw [deriv_id, norm_one] at h
  intro h0
  rw [h0, mul_zero] at h
  exact one_ne_zero h

private theorem cover_lift_iterate {p : ℂ → S} {G : S → S} {F : ℂ → ℂ}
    (hF : MapsTo F D D) (h : EqOn (p ∘ F) (G ∘ p) D) :
    ∀ k : ℕ, EqOn (p ∘ F^[k]) (G^[k] ∘ p) D := by
  intro k
  induction k with
  | zero => exact fun _ _ => rfl
  | succ k ih =>
    intro z hz
    simp only [comp_apply, iterate_succ_apply' F, iterate_succ_apply' G]
    exact (h (hF.iterate k hz)).trans (congrArg G (ih hz))

private theorem no_finite_return {d : ℕ} {f : RatdefsSpec.Rat d} {m : ℕ}
    {U : Set S} (hU : IsOpen U) (hUne : U.Nonempty) (hm : 0 < m)
    (hn : ∀ x k, 0 < k → RatdefsSpec.ratIterate f k x = x →
      ‖CyclesSpec.returnMultiplier f x k‖ ≠ 1) :
    ∀ k : ℕ, 0 < k → ¬ EqOn ((RatdefsSpec.ratIterate f m)^[k]) id U := by
  intro k hk he
  have he' : EqOn (RatdefsSpec.ratIterate f (m * k)) id U := by
    simpa only [RatdefsSpec.ratIterate, iterate_mul] using he
  obtain ⟨x, hx⟩ := hUne
  exact hn x (m * k) (Nat.mul_pos hm hk) (he' hx)
    ((fixed_derivative_norm f (he' hx)).symm.trans
      ((derivative_norm_congr (A := .sphere) (B := .sphere) hU hx he').trans
        (sphere_id_derivative_norm x)))

private theorem trivial_deck_impossible {d : ℕ} {f : RatdefsSpec.Rat d} {m : ℕ}
    {U : Set S} {p : ℂ → S} {K : S → S} {n : ℕ → ℕ}
    (hp : IsPlaneSphereHolomorphicCover D U p)
    (hGK : SphereAutomorphismPair U (RatdefsSpec.ratIterate f m) K) (hm : 0 < m)
    (hn : ∀ x k, 0 < k → RatdefsSpec.ratIterate f k x = x →
      ‖CyclesSpec.returnMultiplier f x k‖ ≠ 1)
    (hnpos : ∀ j, 0 < n j)
    (hrec : ∀ x ∈ U, Tendsto (fun q : ℕ × S => (RatdefsSpec.ratIterate f m)^[n q.1] q.2)
      (atTop ×ˢ 𝓝 x) (𝓝 x)) :
    ∃ g, IsDiskDeck p g ∧ ¬ EqOn g id D := by
  by_contra htriv
  have hinj : InjOn p D := by
    intro z hz w hw he
    obtain ⟨g, hg, hgz⟩ := deck_through hp hz hw he
    have hgid : EqOn g id D := by by_contra hh; exact htriv ⟨g, hg, hh⟩
    exact (hgid hz).symm.trans hgz
  let G := RatdefsSpec.ratIterate f m
  obtain ⟨e, he, hpe⟩ := cover_surj hp (hGK.2.2.1 (hp.2.2.1.1 disk_zero))
  obtain ⟨F, Fi, hF, _, hFG, _⟩ := lift_pair hp hGK he hpe
  have hFfix : ¬ ∃ z ∈ D, F z = z := by
    rintro ⟨z, hz, hfz⟩
    have hx : p z ∈ U := hp.2.2.1.1 hz
    have hGx : G (p z) = p z := (hFG hz).symm.trans (congrArg p hfz)
    have hS := (D12Complex.SchwarzPick.automorphism_equalities F ⟨Fi, hF⟩ z hz).2
    rw [hfz] at hS
    have hδ : 1 - ‖z‖ ^ 2 ≠ 0 := by
      have hz' : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      nlinarith [norm_nonneg z]
    have hFderiv : derivativeNorm (M := .plane) (N := .plane) F z = 1 :=
      (div_left_inj' hδ).mp hS
    have ha := Germs.derivative_norm_comp (M := .plane) (N := .plane) (P := .sphere)
      hF.1 hp.1 hF.2.2.1 hz
    have hb := Germs.derivative_norm_comp (M := .plane) (N := .sphere) (P := .sphere)
      hp.1 hGK.1 hp.2.2.1.1 hz
    rw [derivative_norm_congr (A := .plane) (B := .sphere) disk_open hz hFG,
      hb, hfz, hFderiv, mul_one] at ha
    have hc : derivativeNorm (M := .sphere) (N := .sphere) G (p z) = 1 := by
      apply mul_right_cancel₀ (cover_derivative_ne_zero hp hz)
      simpa only [one_mul] using ha
    exact hn (p z) m hm hGx ((fixed_derivative_norm f hGx).symm.trans hc)
  have hconv : Tendsto (fun j : ℕ => F^[n j] 0) atTop (𝓝 0) := by
    obtain ⟨W, Z, k, _, hZ, h0W, h0Z, hWD, _, _, hkW, hkp, hpk, hkh⟩ := hp.2.2.2 0 disk_zero
    have hpair : Tendsto (fun j : ℕ => (j, p 0)) atTop (atTop ×ˢ 𝓝 (p 0)) :=
      (tendsto_id (x := (atTop : Filter ℕ))).prodMk tendsto_const_nhds
    have hGn : Tendsto (fun j : ℕ => G^[n j] (p 0)) atTop (𝓝 (p 0)) := by
      simpa only [Function.comp_def, G] using
        (hrec (p 0) (hp.2.2.1.1 disk_zero)).comp hpair
    have hkc := ((Germs.holomorphic_iff (M := .sphere) (N := .plane) Z k).mp hkh).2 _ h0Z |>.1
    have hk0 := hkp h0W
    have ht := hkc.tendsto.comp hGn
    rw [show k (p 0) = 0 from hk0] at ht
    refine ht.congr' ?_
    filter_upwards [hGn.eventually (hZ.mem_nhds h0Z)] with j hj
    have hs := cover_lift_iterate hF.2.2.1 hFG (n j) disk_zero
    exact hinj (hWD (hkW hj)) (hF.2.2.1.iterate (n j) disk_zero) ((hpk hj).trans hs.symm)
  exact diskAutomorphism_positive_powers F ⟨Fi, hF⟩ hFfix 0 disk_zero n hnpos hconv

theorem recurrentFirstReturn_rotationAnnulus : recurrentFirstReturn_rotationAnnulus_type := by
  intro d f m U p K n hm hp hG hn hnpos hrec
  let G := RatdefsSpec.ratIterate f m
  have hinf := no_finite_return hp.2.1 ⟨p 0, hp.2.2.1.1 disk_zero⟩ hm.2.1 hn
  have hab := ClDeck.diskDeck_abelian hp hG hnpos hrec hinf
  have hnt := trivial_deck_impossible hp hG hm.2.1 hn hnpos hrec
  obtain ⟨C, Ci, hC, dil, b, hb, hP, _, _⟩ := abelianDiskDeck_periods hp hab hnt
  obtain ⟨r, φ, ψ, _, hr, hr1, hφ, hψ, hφm, hψm, he, hrot | htwo⟩ :=
    cyclicDiskDeck_quotient hp hC hb hP hG
  · obtain ⟨c, hnC, hc⟩ := hrot
    have hrC (z : ℂ) (hz : z ∈ roundAnnulus r 1) : c * z ∈ roundAnnulus r 1 := by
      change r < ‖c * z‖ ∧ ‖c * z‖ < 1
      simpa only [norm_mul, hnC, one_mul] using (show r < ‖z‖ ∧ ‖z‖ < 1 from hz)
    have hpow (j : ℕ) : ∀ z ∈ roundAnnulus r 1, G^[j] (φ z) = φ (c ^ j * z) := by
      induction j with
      | zero => simp
      | succ j ih =>
        intro z hz
        have hc' : G (φ z) = φ (c * z) := hc z hz
        rw [iterate_succ_apply G, hc', ih (c * z) (hrC z hz), pow_succ, mul_assoc]
    refine ⟨hm, r, 1, φ, ψ, c, hr, hr1, hφ, hψ, hφm, hψm, he, hnC,
      fun j hj hpow1 => hinf j hj ?_, hc⟩
    intro x hx
    have hx' : ψ x ∈ roundAnnulus r 1 := hψm hx
    have hh := hpow j (ψ x) hx'
    change G^[j] x = x
    simpa only [he.2 hx, hpow1, one_mul] using hh
  · exact False.elim (hinf 2 (by decide) htwo.2)

end YeChenII.ClDeckquot
