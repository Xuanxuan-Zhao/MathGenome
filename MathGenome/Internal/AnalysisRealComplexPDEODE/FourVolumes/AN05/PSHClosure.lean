import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.PSHClosure
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.PlaneComparison
import Batteries.Tactic.OpenPrivate
import Mathlib.Topology.Semicontinuity.Basic

noncomputable section
open Metric Filter Topology Real Set
open scoped Classical
namespace FourVolumes.AN05
open private approxCircle from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.PlaneComparison
variable {n : ℕ} {D G : Set (Cn n)} {u v : Cn n → EReal}

private def Test (w : ℂ → EReal) (a : ℂ) (r : ℝ) : Prop :=
  ∀ f : ℂ → ℝ, ContinuousOn f (sphere a r) →
    (∀ z ∈ sphere a r, w z ≤ ↑(f z)) → w a ≤ ↑(circleAverage f a r)

private lemma testLine (hu : IsPlurisubharmonicOn D u) (b d : Cn n) (hd : d ≠ 0)
    (a : ℂ) {r : ℝ} (hr : 0 < r)
    (hs : closedBall a r ⊆ (fun z : ℂ => b + z • d) ⁻¹' D) :
    Test (fun z => u (b + z • d)) a r := by
  have ha := mem_closedBall_self (x := a) hr.le
  have h := hu.2.2 b d hd a (hs ha)
  intro f hf huf
  exact (h.2.2 a (mem_connectedComponentIn (hs ha)) r hr
    ((convex_closedBall a r).isPreconnected.subset_connectedComponentIn ha hs)).trans
      (extendedCircleMean_le hr hf huf)

private lemma ofTest (ho : IsOpen D) (hu : IsUpperSemicontinuousPotential D u)
    (h : ∀ (b d : Cn n), d ≠ 0 → ∀ a : ℂ, b + a • d ∈ D →
      ∃ G : Set (Cn n), IsOpen G ∧ b + a • d ∈ G ∧
        ∀ r : ℝ, 0 < r → closedBall a r ⊆ (fun z : ℂ => b + z • d) ⁻¹' G →
          Test (fun z => u (b + z • d)) a r) : IsPlurisubharmonicOn D u := by
  refine ⟨ho,hu,?_⟩
  intro b d hd L t ht
  have hc : Continuous L := by unfold L; fun_prop
  have hm : MapsTo L (connectedComponentIn (L ⁻¹' D) t) D := connectedComponentIn_subset _ _
  have hp := hu.1.comp hc.continuousOn hm
  have hop := (ho.preimage hc).connectedComponentIn (x := t)
  apply subharmonic_of_small hop ⟨hp,fun z hz => hu.2 _ (hm hz)⟩
  intro a ha
  obtain ⟨G,hG,hga,hT⟩ := h b d hd a (hm ha)
  obtain ⟨δ,hδ,hsub⟩ := Metric.isOpen_iff.mp (hop.inter (hG.preimage hc)) a ⟨ha,hga⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)] with r hr hr'
  have hs := (closedBall_subset_ball hr').trans hsub
  have hs' := sphere_subset_closedBall.trans (hs.trans inter_subset_left)
  exact le_extendedCircleMean hr ⟨hp.mono hs',fun z hz => hu.2 _ (hm (hs' hz))⟩
    (hT r hr (hs.trans inter_subset_right))

private lemma uniform_lt {S : Set ℂ} (hs : IsCompact S) (w : ℕ → ℂ → EReal)
    (hw : ∀ i, UpperSemicontinuousOn (w i) S)
    (ha : ∀ z ∈ S, Antitone fun i => w i z)
    {f : ℂ → ℝ} (hf : ContinuousOn f S) (hl : ∀ z ∈ S, ∃ i, w i z < ↑(f z)) :
    ∃ i, ∀ z ∈ S, w i z ≤ ↑(f z) := by
  let U := fun i => interior {z | z ∈ S → w i z < ↑(f z)}
  have hm : Monotone U := by
    intro i j hij
    exact interior_mono fun z hz hzS => (ha z hzS hij).trans_lt (hz hzS)
  have hc : S ⊆ ⋃ i, U i := by
    intro z hz
    obtain ⟨i,hi⟩ := hl z hz
    obtain ⟨c,hc,hc'⟩ := EReal.exists_between_coe_real hi
    refine mem_iUnion.mpr ⟨i,mem_interior_iff_mem_nhds.mpr ?_⟩
    apply eventually_nhdsWithin_iff.mp
    filter_upwards [hw i z hz _ hc, (hf z hz).eventually
      (lt_mem_nhds (EReal.coe_lt_coe_iff.mp hc'))] with y hy hy'
    exact hy.trans (EReal.coe_lt_coe_iff.mpr hy')
  obtain ⟨i,hi⟩ := hs.elim_directed_cover U (fun _ => isOpen_interior) hc hm.directed_le
  exact ⟨i,fun z hz => (interior_subset (hi hz) hz).le⟩

private lemma strictTest {w : ℂ → EReal} {a : ℂ} {r : ℝ} (hr : 0 < r)
    (h : ∀ f : ℂ → ℝ, ContinuousOn f (sphere a r) →
      (∀ z ∈ sphere a r, w z < ↑(f z)) → w a ≤ ↑(circleAverage f a r)) :
    Test w a r := by
  intro f hf hb
  by_contra! hn
  obtain ⟨c,hc,hc'⟩ := EReal.exists_between_coe_real hn
  let e := c - circleAverage f a r
  have he : 0 < e := sub_pos.mpr (EReal.coe_lt_coe_iff.mp hc)
  have hle := h (f + fun _ => e) (hf.add continuousOn_const)
    (fun z hz => (hb z hz).trans_lt (EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right _ he)))
  rw [circleAverage_add (hf.circleIntegrable hr.le) (continuousOn_const.circleIntegrable hr.le),
    circleAverage_const, show circleAverage f a r + e = c by unfold e; ring] at hle
  exact hc'.not_ge hle

theorem pshDecreasing : Specs.pshDecreasing := by
  intro n D u hu ha
  have hp : IsUpperSemicontinuousPotential D (fun z => ⨅ i, u i z) := by
    refine ⟨?_, fun z hz => ((iInf_le (fun i => u i z) 0).trans_lt
      ((hu 0).2.1.2 z hz).lt_top).ne⟩
    intro z hz c hc
    obtain ⟨i,hi⟩ := iInf_lt_iff.mp hc
    filter_upwards [(hu i).2.1.1 z hz c hi] with y hy
    exact (iInf_le (fun j => u j y) i).trans_lt hy
  apply ofTest (hu 0).1 hp
  intro b d hd a ha'
  refine ⟨D,(hu 0).1,ha',fun r hr hs => strictTest hr ?_⟩
  intro f hf hb
  let L := fun z : ℂ => b + z • d
  have hc : Continuous L := by unfold L; fun_prop
  have hm : MapsTo L (sphere a r) D := sphere_subset_closedBall.trans hs
  obtain ⟨i,hi⟩ := uniform_lt (isCompact_sphere a r) (fun i => u i ∘ L)
    (fun i => (hu i).2.1.1.comp hc.continuousOn hm)
    (fun z hz => ha _ (hm hz)) hf (fun z hz => iInf_lt_iff.mp (hb z hz))
  exact (iInf_le (fun j => u j (L a)) i).trans (testLine (hu i) b d hd a hr hs f hf hi)

private lemma addPsh (hu : IsPlurisubharmonicOn D u) (hv : IsPlurisubharmonicOn D v) :
    IsPlurisubharmonicOn D (fun z => u z + v z) := by
  apply ofTest hu.1 ⟨hu.2.1.1.add' hv.2.1.1 (fun z hz =>
    EReal.continuousAt_add (.inl (hu.2.1.2 z hz)) (.inr (hv.2.1.2 z hz))),
    fun z hz => EReal.add_ne_top (hu.2.1.2 z hz) (hv.2.1.2 z hz)⟩
  intro b d hd a ha
  refine ⟨D,hu.1,ha,fun r hr hs => strictTest hr ?_⟩
  intro f hf hb
  let L := fun z : ℂ => b + z • d
  have hc : Continuous L := by unfold L; fun_prop
  have hm : MapsTo L (sphere a r) D := sphere_subset_closedBall.trans hs
  obtain ⟨g,hg,hb',hg',ht⟩ := approxCircle hr (u := v ∘ L)
    ⟨hv.2.1.1.comp hc.continuousOn hm, fun z hz => hv.2.1.2 _ (hm hz)⟩
  obtain ⟨i,hi⟩ := uniform_lt (isCompact_sphere a r)
    (fun i z => u (L z) + ↑(g i z))
    (fun i => (hu.2.1.1.comp hc.continuousOn hm).add' (g := fun z => ↑(g i z))
      (continuous_coe_real_ereal.comp_continuousOn (hg i)).upperSemicontinuousOn
      (fun z hz => EReal.continuousAt_add (.inl (hu.2.1.2 _ (hm hz))) (.inr (EReal.coe_ne_top _))))
    (fun z _ _ _ hij => add_le_add le_rfl (EReal.coe_le_coe (hg' hij z))) hf
    (fun z hz => by
      have hcont := EReal.continuousAt_add (p := (u (L z),v (L z)))
        (.inl (hu.2.1.2 _ (hm hz))) (.inr (hv.2.1.2 _ (hm hz)))
      exact ((hcont.tendsto.comp (tendsto_const_nhds.prodMk_nhds (ht z hz))).eventually
        (gt_mem_nhds (hb z hz))).exists)
  have h1 := testLine hu b d hd a hr hs (f - g i) (hf.sub (hg i)) (fun z hz => by
    rw [Pi.sub_apply,EReal.coe_sub,EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _))
      (.inl (EReal.coe_ne_top _))]
    exact hi z hz)
  rw [circleAverage_sub (hf.circleIntegrable hr.le) ((hg i).circleIntegrable hr.le),
    EReal.coe_sub, EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _))
      (.inl (EReal.coe_ne_top _))] at h1
  exact (add_le_add le_rfl (testLine hv b d hd a hr hs _ (hg i) (hb' i))).trans h1

theorem pshGlue : Specs.pshGlue := by
  intro n D G u v hu hv hGD hlim
  let w := fun z => if z ∈ G then max (u z) (v z) else u z
  have hwu (z) : u z ≤ w z := by unfold w; split <;> simp
  have hwv (z) (hz : z ∈ G) : v z ≤ w z := by simp [w,hz]
  have hp : IsUpperSemicontinuousPotential D w := by
    constructor
    · intro x hx c hc
      have he : ∀ᶠ y in 𝓝[G] x, v y < c := by
        by_cases h : x ∈ G
        · exact hv.2.1.1 x h c ((hwv x h).trans_lt hc)
        by_cases h' : x ∈ closure G
        · exact eventually_lt_of_limsup_lt ((hlim x ⟨hx,h',fun hi => h (interior_subset hi)⟩).trans_lt
            ((hwu x).trans_lt hc))
        apply eventually_nhdsWithin_iff.mpr
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds h'] with y hy
        exact fun hy' => False.elim (hy (subset_closure hy'))
      filter_upwards [hu.2.1.1 x hx c ((hwu x).trans_lt hc),
        (eventually_nhdsWithin_iff.mp he).filter_mono nhdsWithin_le_nhds] with y hy hy'
      unfold w
      split
      · exact max_lt hy (hy' ‹_›)
      · exact hy
    · intro x hx
      unfold w
      split
      · exact (max_lt (hu.2.1.2 _ hx).lt_top (hv.2.1.2 _ ‹_›).lt_top).ne
      · exact hu.2.1.2 _ hx
  apply ofTest hu.1 hp
  intro b d hd a ha
  by_cases h : w (b + a • d) = u (b + a • d)
  · refine ⟨D,hu.1,ha,?_⟩
    intro r hr hs f hf hb
    simp only [h]
    exact testLine hu b d hd a hr hs f hf (fun z hz => (hwu _).trans (hb z hz))
  have hg : b + a • d ∈ G := by by_contra hn; exact h (ite_eq_right hn)
  have he : w (b + a • d) = v (b + a • d) := by
    simp only [w,ite_eq_left hg] at h ⊢
    exact max_eq_right (le_of_not_ge (fun hl => h (max_eq_left hl)))
  refine ⟨G,hv.1,hg,?_⟩
  intro r hr hs f hf hb
  simp only [he]
  exact testLine hv b d hd a hr hs f hf (fun z hz =>
    (hwv _ (hs (sphere_subset_closedBall hz))).trans (hb z hz))

private lemma maxPsh (hu : IsPlurisubharmonicOn D u) (hv : IsPlurisubharmonicOn D v) :
    IsPlurisubharmonicOn D (fun z => max (u z) (v z)) := by
  apply ofTest hu.1 ⟨hu.2.1.1.sup hv.2.1.1,fun z hz =>
    (max_lt (hu.2.1.2 _ hz).lt_top (hv.2.1.2 _ hz).lt_top).ne⟩
  intro b d hd a ha
  refine ⟨D,hu.1,ha,?_⟩
  intro r hr hs f hf hb
  exact max_le (testLine hu b d hd a hr hs f hf (fun z hz => (le_max_left _ _).trans (hb z hz)))
    (testLine hv b d hd a hr hs f hf (fun z hz => (le_max_right _ _).trans (hb z hz)))

theorem pshMaximum : Specs.pshMaximum := by
  intro n D ι s hs u hu
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert i s _ ih =>
    by_cases h : s.Nonempty
    · simp only [Finset.sup'_insert h]
      exact maxPsh (hu i (by simp)) (ih h (fun j hj => hu _ (Finset.mem_insert_of_mem hj)))
    · simp only [Finset.not_nonempty_iff_eq_empty.mp h]
      exact hu i (by simp)

private lemma scalePsh (hu : IsPlurisubharmonicOn D u) {c : ℝ} (hc : 0 < c) :
    IsPlurisubharmonicOn D (fun z => (c : EReal) * u z) := by
  have hle (x : EReal) (y : ℝ) : (c : EReal) * x ≤ ↑y ↔ x ≤ ↑(c⁻¹ * y) := by
    cases x <;> simp [EReal.coe_mul_bot_of_pos hc,EReal.coe_mul_top_of_pos hc,
      ← EReal.coe_mul, le_inv_mul_iff₀ hc]
  have hlt (x : EReal) (y : ℝ) : (c : EReal) * x < ↑y ↔ x < ↑(c⁻¹ * y) := by
    cases x <;> simp [EReal.coe_mul_bot_of_pos hc,EReal.coe_mul_top_of_pos hc,
      ← EReal.coe_mul, lt_inv_mul_iff₀ hc]
  have hp : IsUpperSemicontinuousPotential D (fun z => (c : EReal) * u z) := by
    constructor
    · intro z hz t ht
      obtain ⟨y,hy,hy'⟩ := EReal.exists_between_coe_real ht
      filter_upwards [hu.2.1.1 z hz _ ((hlt _ y).mp hy)] with x hx
      exact ((hlt _ y).mpr hx).trans hy'
    · intro z hz
      obtain ⟨y,hy,_⟩ := EReal.exists_between_coe_real (hu.2.1.2 z hz).lt_top
      exact (((hlt _ (c * y)).mpr (by rw [inv_mul_cancel_left₀ hc.ne']; exact hy)).trans
        (EReal.coe_lt_top _)).ne
  apply ofTest hu.1 hp
  intro b d hd a ha
  refine ⟨D,hu.1,ha,?_⟩
  intro r hr hs f hf hb
  apply (hle _ _).mpr
  have h := testLine hu b d hd a hr hs (c⁻¹ • f) (continuousOn_const.smul hf)
    (fun z hz => (hle _ _).mp (hb z hz))
  rw [circleAverage_smul,smul_eq_mul] at h
  exact h

private lemma zeroPsh (ho : IsOpen D) : IsPlurisubharmonicOn D (fun _ => 0) := by
  apply ofTest ho ⟨continuousOn_const.upperSemicontinuousOn,fun _ _ => by simp⟩
  intro b d hd a ha
  refine ⟨D,ho,ha,?_⟩
  intro r hr hs f hf hb
  apply EReal.coe_nonneg.mpr
  apply circleAverage_nonneg_of_nonneg
  rw [abs_of_pos hr]
  exact fun z hz => EReal.coe_nonneg.mp (hb z hz)

theorem pshCombination : Specs.pshCombination := by
  intro n D ho ι s c u hc hu
  induction s using Finset.induction_on with
  | empty => simpa using zeroPsh ho
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    apply addPsh _ (ih (fun j hj => hc j (Finset.mem_insert_of_mem hj))
      (fun j hj => hu j (Finset.mem_insert_of_mem hj)))
    rcases (hc i (by simp)).eq_or_lt with h|h
    · simpa [← h] using zeroPsh ho
    · exact scalePsh (hu i (by simp) h) h

end FourVolumes.AN05
