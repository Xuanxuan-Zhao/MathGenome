import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.C04_CANTOR
import MathGenome.Internal.PointSetTopology.D10Topology.Ch18.CantorSurjection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

noncomputable section
namespace JointAnalysis.AN08
open Set Topology
universe u

theorem cantorImage (K : Type u) [MetricSpace K] [CompactSpace K] [Nonempty K] :
    ∃ g : cantorSet → K, Continuous g ∧ Function.Surjective g := by
  obtain ⟨h, _⟩ := D10Topology.Ch18.cantor_homeomorph
  obtain ⟨f, hf, hs⟩ := D10Topology.Ch18.cantor_surjection K
  exact ⟨f ∘ h.symm, hf.comp h.symm.continuous, hs.comp h.symm.surjective⟩

private theorem oneCantor : (1 : ℝ) ∈ cantorSet := by
  apply mem_iInter.mpr
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [preCantorSet_succ]
    exact Or.inr ⟨1, ih, by norm_num⟩

-- Include degenerate intervals to parametrize the Cantor points too.
private def chords : Set (cantorSet × cantorSet × unitInterval) :=
  {p | p.1 ≤ p.2.1 ∧ ∀ c : cantorSet, c ≤ p.1 ∨ p.2.1 ≤ c}

private instance : CompactSpace chords := by
  apply isCompact_iff_compactSpace.mp
  apply IsClosed.isCompact
  unfold chords
  rw [ofPred_and, ofPred_forall]
  exact (isClosed_le continuous_fst continuous_snd.fst).inter
    (isClosed_iInter fun c => (isClosed_le continuous_const continuous_fst).union
      (isClosed_le (by fun_prop) (by fun_prop)))

private theorem bounds (a b t : ℝ) (hab : a ≤ b) (ht : t ∈ unitInterval) :
    a ≤ (1-t)*a + t*b ∧ (1-t)*a + t*b ≤ b := by
  constructor
  · linarith [mul_nonneg ht.1 (sub_nonneg.mpr hab)]
  · linarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hab)]

private def point (p : chords) : unitInterval :=
  ⟨(1-p.val.2.2.val)*p.val.1.val + p.val.2.2.val*p.val.2.1.val, by
    have h := bounds _ _ _ (Subtype.coe_le_coe.mpr p.property.1) p.val.2.2.property
    exact ⟨(cantorSet_subset_unitInterval p.val.1.property).1.trans h.1,
      h.2.trans (cantorSet_subset_unitInterval p.val.2.1.property).2⟩⟩

private theorem point_surj : Function.Surjective point := by
  intro x
  obtain ⟨a, ⟨ha, ax⟩, hmax⟩ :=
    (isCompact_cantorSet.inter_right (isClosed_Iic (a := x.val))).exists_isGreatest
      ⟨0, zero_mem_cantorSet, x.property.1⟩
  obtain ⟨b, ⟨hb, xb⟩, hmin⟩ :=
    (isCompact_cantorSet.inter_right (isClosed_Ici (a := x.val))).exists_isLeast
      ⟨1, oneCantor, x.property.2⟩
  change a ≤ x.val at ax
  change x.val ≤ b at xb
  have gap : ∀ c : cantorSet, c.val ≤ a ∨ b ≤ c.val := by
    intro c
    exact (le_total c.val x.val).imp (fun h => hmax ⟨c.property,h⟩) (fun h => hmin ⟨c.property,h⟩)
  obtain ⟨t, ht⟩ : ∃ t : unitInterval, (1-t.val)*a+t.val*b = x.val := by
    rcases (ax.trans xb).eq_or_lt with e|h
    · exact ⟨0, by change (1-(0:ℝ))*a+0*b = x.val; linarith⟩
    have hp := sub_pos.mpr h
    refine ⟨⟨(x.val-a)/(b-a), div_nonneg (sub_nonneg.mpr ax) hp.le,
      (div_le_one hp).mpr (by linarith)⟩, ?_⟩
    dsimp
    field_simp
    ring
  exact ⟨⟨(⟨a,ha⟩, ⟨b,hb⟩, t), ax.trans xb, gap⟩, Subtype.ext ht⟩

private theorem quotientPoint : IsQuotientMap point := by
  have h : Continuous point := by unfold point; fun_prop
  exact h.isClosedMap.isQuotientMap h point_surj

variable {𝕜 : Type u} [RCLike 𝕜]

private def value (f : C(cantorSet, 𝕜)) (p : chords) : 𝕜 :=
  (1-p.val.2.2.val) • f p.val.1 + p.val.2.2.val • f p.val.2.1

private theorem atCantor (f : C(cantorSet, 𝕜)) (p : chords) (c : cantorSet)
    (e : (point p).val = c.val) : value f p = f c := by
  rcases p with ⟨⟨a,b,t⟩,hab,gap⟩
  change a ≤ b at hab
  change (1-t.val)*a.val+t.val*b.val = c.val at e
  change (1-t.val) • f a + t.val • f b = f c
  obtain ⟨l,r⟩ := bounds _ _ _ (Subtype.coe_le_coe.mpr hab) t.property
  rw [e] at l r
  rcases hab.eq_or_lt with h|h
  · subst b
    have hc : c = a := Subtype.ext (le_antisymm r l)
    rw [hc, ← add_smul, sub_add_cancel, one_smul]
  have hp : 0 < b.val - a.val := sub_pos.mpr h
  rcases gap c with hc|hc
  · have ca : c = a := Subtype.ext (le_antisymm hc l)
    subst c
    have tz : t.val = 0 := (mul_eq_zero.mp
      (show t.val * (b.val-a.val) = 0 by linarith)).resolve_right hp.ne'
    simp [tz]
  · have cb : c = b := Subtype.ext (le_antisymm r hc)
    subst c
    have tz : 1-t.val = 0 := (mul_eq_zero.mp
      (show (1-t.val) * (b.val-a.val) = 0 by linarith)).resolve_right hp.ne'
    simp [show t.val = 1 by linarith]

private theorem interior (p : chords) (x : ℝ) (e : (point p).val = x)
    (hx : x ∉ cantorSet) : p.val.1.val < x ∧ x < p.val.2.1.val := by
  have h := bounds _ _ _ (Subtype.coe_le_coe.mpr p.property.1) p.val.2.2.property
  subst x
  change p.val.1.val ≤ (point p).val ∧ (point p).val ≤ p.val.2.1.val at h
  exact ⟨h.1.lt_of_ne (fun he => hx (he ▸ p.val.1.property)),
    h.2.lt_of_ne (fun he => hx (he.symm ▸ p.val.2.1.property))⟩

private theorem sameValue (f : C(cantorSet, 𝕜)) (p q : chords)
    (e : point p = point q) : value f p = value f q := by
  by_cases hx : (point q).val ∈ cantorSet
  · exact (atCantor f p ⟨_,hx⟩ (congrArg Subtype.val e)).trans
      (atCantor f q ⟨_,hx⟩ rfl).symm
  obtain ⟨l,r⟩ := interior p _ (congrArg Subtype.val e) hx
  obtain ⟨s,u⟩ := interior q _ rfl hx
  have ha : p.val.1 = q.val.1 := le_antisymm
    ((q.property.2 p.val.1).resolve_right (not_le.mpr (l.trans u)))
    ((p.property.2 q.val.1).resolve_right (not_le.mpr (s.trans r)))
  have hb : p.val.2.1 = q.val.2.1 := le_antisymm
    ((p.property.2 q.val.2.1).resolve_left (not_le.mpr (l.trans u)))
    ((q.property.2 p.val.2.1).resolve_left (not_le.mpr (s.trans r)))
  have he := congrArg Subtype.val e
  unfold point at he
  dsimp only at he
  rw [ha,hb] at he
  have ht : p.val.2.2.val = q.val.2.2.val := by
    apply mul_right_cancel₀ (sub_pos.mpr (s.trans u)).ne'
    linarith
  unfold value
  rw [ha,hb,ht]

private def liftPoint (x : unitInterval) : chords := (point_surj x).choose

private theorem point_lift (x : unitInterval) : point (liftPoint x) = x :=
  (point_surj x).choose_spec

private def extendLinear : C(cantorSet, 𝕜) →ₗ[𝕜] C(unitInterval, 𝕜) where
  toFun f := ⟨value f ∘ liftPoint, by
    apply quotientPoint.continuous_iff.mpr
    have h : (value f ∘ liftPoint) ∘ point = value f :=
      funext fun p => sameValue f _ _ (point_lift (point p))
    rw [h]
    unfold value
    fun_prop⟩
  map_add' f g := by
    ext x
    change value (f+g) (liftPoint x) = value f (liftPoint x) + value g (liftPoint x)
    simp only [value, ContinuousMap.add_apply, smul_add]
    abel
  map_smul' k f := by
    ext x
    change value (k • f) (liftPoint x) = k • value f (liftPoint x)
    simp only [value, ContinuousMap.smul_apply, smul_add]
    rw [smul_comm k, smul_comm k]

private theorem extendBound (f : C(cantorSet, 𝕜)) : ‖extendLinear f‖ ≤ 1 * ‖f‖ := by
  rw [one_mul]
  apply (ContinuousMap.norm_le _ (norm_nonneg f)).mpr
  intro x
  change ‖value f (liftPoint x)‖ ≤ ‖f‖
  generalize liftPoint x = p
  rcases p with ⟨⟨a,b,t⟩, _⟩
  change ‖(1-t.val) • f a + t.val • f b‖ ≤ ‖f‖
  apply (norm_add_le _ _).trans
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr t.property.2),
    Real.norm_of_nonneg t.property.1]
  exact (add_le_add (mul_le_mul_of_nonneg_left (f.norm_coe_le_norm a)
    (sub_nonneg.mpr t.property.2)) (mul_le_mul_of_nonneg_left (f.norm_coe_le_norm b)
      t.property.1)).trans (by ring_nf; exact le_rfl)

theorem cantorExtension (𝕜 : Type u) [RCLike 𝕜] :
    ∃ E : C(cantorSet, 𝕜) →L[𝕜] C(unitInterval, 𝕜), ‖E‖ = 1 ∧
      (∀ f (a : cantorSet), E f ⟨a, cantorSet_subset_unitInterval a.property⟩ = f a) ∧
      ∀ f (a b : cantorSet), a < b →
        (∀ c : cantorSet, c ≤ a ∨ b ≤ c) →
        ∀ x t : unitInterval, x.val = (1 - t.val) * a.val + t.val * b.val →
          E f x = (1 - t.val) • f a + t.val • f b := by
  let E : C(cantorSet, 𝕜) →L[𝕜] C(unitInterval, 𝕜) :=
    (extendLinear (𝕜 := 𝕜)).mkContinuous 1 (extendBound (𝕜 := 𝕜))
  have he (f : C(cantorSet, 𝕜)) (a : cantorSet) :
      E f ⟨a, cantorSet_subset_unitInterval a.property⟩ = f a := by
    let x : unitInterval := ⟨a, cantorSet_subset_unitInterval a.property⟩
    exact atCantor f (liftPoint x) a (congrArg Subtype.val (point_lift x))
  have hup : ‖E‖ ≤ 1 := (extendLinear (𝕜 := 𝕜)).mkContinuous_norm_le (C := 1) zero_le_one (extendBound (𝕜 := 𝕜))
  refine ⟨E, le_antisymm hup ?_, he, ?_⟩
  · let f := ContinuousMap.const cantorSet (1 : 𝕜)
    let a : cantorSet := ⟨0, zero_mem_cantorSet⟩
    have hf : ‖f‖ ≤ 1 := (ContinuousMap.norm_le f zero_le_one).mpr fun _ => (norm_one (α := 𝕜)).le
    calc
      (1 : ℝ) = ‖f a‖ := (norm_one (α := 𝕜)).symm
      _ = ‖E f ⟨a, cantorSet_subset_unitInterval a.property⟩‖ := by rw [he]
      _ ≤ ‖E f‖ := (E f).norm_coe_le_norm _
      _ ≤ ‖E‖ * ‖f‖ := E.le_opNorm _
      _ ≤ ‖E‖ := mul_le_of_le_one_right E.opNorm_nonneg hf
  · intro f a b hab gap x t hx
    let p : chords := ⟨(a,b,t), hab.le, gap⟩
    exact sameValue f (liftPoint x) p ((point_lift x).trans (Subtype.ext hx))

end JointAnalysis.AN08
