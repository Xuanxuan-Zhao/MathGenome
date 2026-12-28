import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DHandleBlock
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DSmoothHandle
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C3_2
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DAbsorb
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DHandleDomains
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DHandleAttachment
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DHandleField
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DHandleCollar
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace JointTopology.SmoothHandle
open SmoothManifolds ModelData MorseData HandleData HandleBlock Set Topology Filter Corners
open scoped ContDiff
universe u
variable {n k q : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : Manifold n a M} {f : M → ℝ} {p : M}

open private changeGraph small oldGraph inward from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C3_2

/-- Smooth the shell quadrant from inside. Negating both normal coordinates
gives the reflected graph used on the attachment side of the seam. -/
theorem profileExists {r s : ℝ} (hs : 0 < s) (hr : s < r) : Nonempty (Profile r s) := by
  obtain ⟨φ,hφ,_,h,_,_⟩ := DRound.exists_rounding ((s/2)/4) (by linarith)
  let a : ℝ → ℝ := fun w => -|w|
  let b : ℝ → ℝ := fun w => -φ (-w)
  let c := fun w => a w + (s/2)/2
  have ha (w) : a w < c w := by unfold c; linarith
  have hb (w) : b w < c w := by
    have hl := (h (-w)).1
    rw [abs_neg] at hl
    unfold c b a
    linarith
  have H : small (s/2) c a b := by
    intro w
    obtain ⟨hl,hu,_,ht⟩ := h (-w)
    rw [abs_neg] at hl hu ht
    rcases lt_or_ge |w| ((s/2)/4) with hw|hw
    · right
      unfold c a b
      exact ⟨hw,by linarith,by linarith,by linarith [abs_nonneg w]⟩
    · left
      simp [a,b,ht hw]
  have ca : Continuous a := by unfold a; fun_prop
  have cb : Continuous b := (hφ.continuous.comp continuous_neg).neg
  obtain ⟨_,homeo⟩ := changeGraph (r := r) (by linarith : s/2 < r)
    (ca.add continuous_const) ca cb ha hb H
  have eq : angle r = rounded a r := oldGraph false r
  rw [← eq] at homeo
  obtain ⟨e,fix⟩ := homeo
  exact ⟨⟨φ,hφ,h,e,fix,inward hφ (fun w => (h w).2.2.1)⟩⟩

variable {L : LocalModel S f p k q} {ε d : ℝ} {C : Cut L ε} {D : Stages L ε C}

lemma deepOutside (J : CollarData L ε d D) {x : M} (hx : f x ≤ f p - d) :
    x ∉ zone L ε C.s := by
  rintro ⟨he,hz⟩
  have h := (abs_lt.mp hz.1).1
  change -C.s < ε - ‖(L.e x).1‖^2 + ‖(L.e x).2‖^2 at h
  linarith [L.form x he,J.supported]

lemma deepOpen (I : Input L ε d) (J : CollarData L ε d D)
    (x : D.W.body.X) (hx : f (D.W.i x) ≤ f p - d) : x ∈ J.E.U := by
  rcases J.E.cover x with h|⟨z,t,ht,rfl⟩
  · exact h
  have hz : D.T.i (J.E.full.j z 0) ∈ C.K := by
    rw [J.shellEq]
    exact ⟨z,0,⟨le_rfl,J.E.nonneg z⟩,rfl⟩
  have lo : f p - ε ≤ f (D.T.i (J.E.full.j z 0)) :=
    (I.sharp.regular _ (C.smaller hz)).1.1
  rw [← J.incl, J.E.glue z t ht, J.speed z t ⟨ht.1,ht.2.trans (J.E.nonneg z)⟩] at hx
  linarith [ht.1,J.narrow]

theorem finish (I : Input L ε d) (H : Attached L ε D) (J : CollarData L ε d D) :
    ∃ F : D.W.body.X → D.T.body.X,
      IsDiffeomorphism D.W.body.smooth D.T.body.smooth F ∧ EqOn F J.E.old J.E.U ∧
      (∀ z, F (J.E.inner.j z 0) = J.E.full.j z (J.E.len z)) ∧
      ∀ x, f (D.A.i x) ≤ f p - d →
        D.T.i (F (H.step.old x)) = D.A.i x ∧ H.step.old x ∉ H.step.rounding.zone := by
  obtain ⟨F,ρ,hF,fix,_,_,_,high,formula⟩ := Absorption.absorb _ _ _ J.E
  refine ⟨F,hF,fix,?_,?_⟩
  · intro z
    rw [(formula z).2 0 ⟨neg_lt_zero.mpr J.E.pos,le_rfl⟩,
      high 0 (by linarith [J.E.pos]),mul_one,zero_add]
  · intro x hx
    obtain ⟨ho,hz⟩ := H.original x (deepOutside J hx)
    have hu := deepOpen I J (H.step.old x) (by rwa [ho])
    exact ⟨by rw [fix hu,J.incl,ho],hz⟩

theorem radii (I : Input L ε d) :
    ∃ r s : ℝ, 0 < s ∧ s < r ∧ r < ε/4 ∧ s < d - ε ∧
      (∀ w : Space k q, normals ε w ∈ square r → w ∈ L.e.target) ∧
      Nonempty (Profile r s) := by
  obtain ⟨R,hR,_,hfor,hback⟩ := I.product
  obtain ⟨r,hr,hr'⟩ := exists_between (lt_min hR (by linarith [I.pos] : 0 < ε/4))
  obtain ⟨s,hs,hs'⟩ := exists_between (lt_min hr (sub_pos.mpr I.small))
  refine ⟨r,s,hs,(lt_min_iff.mp hs').1,(lt_min_iff.mp hr').2,(lt_min_iff.mp hs').2,
    ?_,profileExists hs (lt_min_iff.mp hs').1⟩
  intro w hw
  have lt := (lt_min_iff.mp hr').1
  have ht : normals ε w ∈ square R := ⟨hw.1.trans lt,hw.2.trans lt⟩
  obtain ⟨hx,hy,heq,_⟩ := hback w ht
  have hf := (hfor (⟨_,hx⟩,⟨_,hy⟩) _ ht).1
  change polar ε (directions w, normals ε w) ∈ L.e.target at hf
  rwa [heq] at hf

lemma Profile.agree {r s : ℝ} (G : Profile r s) (hs : 0 < s)
    (u v : ℝ) (h : (u,v) ∉ square s) :
    (u + v - G.φ (u-v) ≤ 0 ↔ u ≤ 0 ∨ v ≤ 0) ∧
    (0 ≤ u + v - G.φ (u-v) ↔ 0 ≤ u ∧ 0 ≤ v) := by
  obtain ⟨hl,hu,_,he⟩ := G.bounds (u-v)
  by_cases hw : (s/2)/4 ≤ |u-v|
  · rw [he hw,sub_nonpos,sub_nonneg,le_abs,abs_le]
    constructor <;> constructor
    · rintro (a|a)
      · right; linarith
      · left; linarith
    · rintro (a|a)
      · right; linarith
      · left; linarith
    · rintro ⟨a,b⟩; constructor <;> linarith
    · rintro ⟨a,b⟩; constructor <;> linarith
  obtain ⟨h₁,h₂⟩ := abs_lt.mp (lt_of_not_ge hw)
  change ¬ (|u| < s ∧ |v| < s) at h
  rw [abs_lt,abs_lt] at h
  push Not at h hw
  rcases le_or_gt 0 (u+v) with hsum|hsum
  · have big : s ≤ u+v := by
      by_contra! hh
      exact (not_le.mpr (by linarith)) (h (by constructor <;> linarith) (by linarith))
    have hu' : 0 < u := by linarith
    have hv' : 0 < v := by linarith
    have hp : 0 < u+v-G.φ (u-v) := by linarith
    simp [hu'.le,hv'.le,hp.le,not_le.mpr hu',not_le.mpr hv',not_le.mpr hp]
  · have hn : u+v-G.φ (u-v) < 0 := by linarith [abs_nonneg (u-v)]
    have hl' : u ≤ 0 ∨ v ≤ 0 := by by_cases h' : u ≤ 0; exact Or.inl h'; right; linarith
    have hn' : ¬ (0 ≤ u ∧ 0 ≤ v) := by rintro ⟨a,b⟩; linarith
    simp [hn.le,not_le.mpr hn,hl',hn']

lemma psiCont {φ : ℝ → ℝ} (hc : Continuous φ) {x : M} (hx : x ∈ L.e.source) :
    ContinuousAt (psi L ε φ) x := by
  have h := L.e.continuousAt hx
  unfold psi normals
  fun_prop

lemma heightZone {r : ℝ} (hr : r < ε) (he : 0 < ε) {x} (h : x ∈ zone L ε r) :
    f x < f p + ε := by
  have h₁ := (abs_lt.mp h.2.1).2
  change ε - ‖(L.e x).1‖^2 + ‖(L.e x).2‖^2 < r at h₁
  linarith [L.form x h.1]

/-- Increasing the second radius raises both normals by the same amount,
so the argument of the smoothing function stays constant. -/
lemma positiveNearby {r : ℝ} (hr : r < ε/4) {x} (h : x ∈ zone L ε r)
    {φ : ℝ → ℝ} (hx : 0 ≤ psi L ε φ x) :
    x ∈ closure {y | y ∈ zone L ε r ∧ 0 < psi L ε φ y} := by
  let w := L.e x
  let g : ℝ → Space k q := fun t => (w.1,t • w.2)
  have cg : Continuous g := by unfold g; fun_prop
  have hg : Tendsto g (𝓝[>] 1) (𝓝 w) := by
    simpa [g] using (cg.continuousWithinAt (x := 1) (s := Ioi 1)).tendsto
  have ht := L.e.map_source h.1
  have hu : Tendsto (L.e.symm ∘ g) (𝓝[>] 1) (𝓝 x) := by
    simpa only [L.e.left_inv h.1] using (L.e.symm.continuousAt ht).tendsto.comp hg
  have hy := (abs_lt.mp h.2.2).1
  change -r < ‖w.2‖^2 - ε/4 at hy
  apply mem_closure_of_tendsto hu
  filter_upwards [self_mem_nhdsWithin, hg (L.e.open_target.mem_nhds ht),
    hu ((Field.zoneOpen L ε r).mem_nhds h)] with t ht' hgt hz
  change 1 < t at ht'
  have hbig : ‖w.2‖^2 < ‖(g t).2‖^2 := by
    change _ < ‖t • w.2‖^2
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by linarith),mul_pow]
    exact lt_mul_of_one_lt_left (by linarith) (by nlinarith)
  refine ⟨hz,?_⟩
  simp only [psi,normals,Function.comp_apply,L.e.right_inv hgt] at hx ⊢
  have eq : ε - ‖(g t).1‖^2 + ‖(g t).2‖^2 - (‖(g t).2‖^2 - ε/4) =
      ε - ‖(L.e x).1‖^2 + ‖(L.e x).2‖^2 - (‖(L.e x).2‖^2 - ε/4) := by
    simp only [g,w]; ring
  rw [eq]
  simp only [g,w] at hbig ⊢
  linarith

set_option maxHeartbeats 1000000 in
theorem cutExists (I : Input L ε d) : ∃ C : Cut L ε, C.s < d - ε := by
  let := S.topologicalManifold.hausdorff
  obtain ⟨r,s,hs,hsr,hr,hsd,fit,⟨G⟩⟩ := radii I
  have he := I.pos
  have hree : r < ε := by linarith
  let Z := zone L ε r
  let P := psi L ε G.φ
  let Y := unionSet L ε ∪ {x | x ∈ Z ∧ P x ≤ 0}
  let K := shell L ε \ {x | x ∈ Z ∧ P x < 0}
  have high (x) (h : x ∈ Z) := heightZone hree he h
  have inside (x) (h : x ∈ Z) : (x ∈ Y ↔ P x ≤ 0) ∧ (x ∈ K ↔ 0 ≤ P x) := by
    obtain ⟨_,hk,hy⟩ := I.sharp.localShape x h.1 (high x h)
    have hφ := (G.bounds ((normals ε (L.e x)).1 - (normals ε (L.e x)).2)).1
    obtain ⟨u,v⟩ := abs_le.mp hφ
    constructor
    · refine ⟨?_,fun H => Or.inr ⟨h,H⟩⟩
      rintro (hm|hm)
      · unfold P psi
        rcases hy.mp hm with ht|ht <;> linarith
      · exact hm.2
    · refine ⟨fun hm => le_of_not_gt fun hn => hm.2 ⟨h,hn⟩,fun hm => ?_⟩
      refine ⟨hk.mpr ?_,fun hn => (not_lt.mpr hm) hn.2⟩
      unfold P psi at hm
      constructor <;> linarith
  have outside (x) (h : x ∉ zone L ε s) :
      (x ∈ Y ↔ x ∈ unionSet L ε) ∧ (x ∈ K ↔ x ∈ shell L ε) := by
    by_cases hz : x ∈ Z
    · obtain ⟨_,hk,hy⟩ := I.sharp.localShape x hz.1 (high x hz)
      obtain ⟨h₁,h₂⟩ := G.agree hs (normals ε (L.e x)).1 (normals ε (L.e x)).2
        (fun ht => h ⟨hz.1,ht⟩)
      exact ⟨(inside x hz).1.trans (h₁.trans hy.symm),(inside x hz).2.trans (h₂.trans hk.symm)⟩
    · simp [Y,K,hz]
  have cover : Y ∪ K = sublevel f (f p + ε) := by
    ext x
    by_cases hz : x ∈ Z
    · rw [mem_union,(inside x hz).1,(inside x hz).2]
      exact iff_of_true (le_total _ _) (high x hz).le
    · have ho := outside x (fun h => hz ⟨h.1,h.2.1.trans hsr,h.2.2.trans hsr⟩)
      rw [mem_union,ho.1,ho.2]
      constructor
      · rintro ((h|⟨w,rfl⟩)|h)
        · change f x ≤ f p - ε at h
          change f x ≤ _
          linarith
        · exact (I.block.bounds w).2.trans (by linarith)
        · exact (I.sharp.regular x h).1.2
      · intro hx
        by_cases h : x ∈ unionSet L ε
        · exact Or.inl h
        · exact Or.inr (subset_closure (show x ∈ sublevel f (f p + ε) \ unionSet L ε from ⟨hx,h⟩))
  have strict (x) (hx : x ∈ Y) : f x < f p + ε := by
    rcases hx with (h|⟨w,rfl⟩)|h
    · change f x ≤ f p - ε at h
      linarith
    · linarith [(I.block.bounds w).2]
    · exact high x h.1
  have ko : IsOpen {x | x ∈ Z ∧ P x < 0} := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨hx,hp⟩
    exact inter_mem ((Field.zoneOpen L ε r).mem_nhds hx)
      ((psiCont G.smooth.continuous hx.1) (gt_mem_nhds hp))
  have kc : IsClosed K := isClosed_closure.sdiff ko
  have hf := scalarCont I.smooth
  have yc : IsClosed Y := by
    rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
    intro x hx
    by_cases hz : x ∈ Z
    · have hp := lt_of_not_ge (mt (inside x hz).1.mpr hx)
      filter_upwards [(Field.zoneOpen L ε r).mem_nhds hz,
        (psiCont G.smooth.continuous hz.1).tendsto (lt_mem_nhds hp)] with y hy hpy
      exact mt (inside y hy).1.mp (not_le.mpr hpy)
    · have ho : IsClosed (unionSet L ε) :=
        (isClosed_le hf continuous_const).union I.block.compact.isClosed
      have hm : x ∉ unionSet L ε := fun h => hx (Or.inl h)
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds ((show x ∉ closure (zone L ε s) from fun h => hz (Field.zoneClosure hsr fit h))),
        ho.isOpen_compl.mem_nhds hm] with y hy hy'
      exact mt (outside y (fun h => hy (subset_closure h))).1.mp hy'
  refine ⟨⟨r,s,hs,hsr,hree,hr,fit,G,Y,K,inside,outside,subset_union_left,
    sdiff_subset,cover,?_,I.sharp.compact.of_isClosed_subset kc sdiff_subset,?_,strict⟩,hsd⟩
  · intro x hx
    have ht : f x = f p + ε := hx
    have hm : x ∈ Y ∪ K := by rw [cover]; exact ht.le
    exact hm.resolve_left (fun hy => (strict x hy).ne ht)
  · rw [frontier_eq_closure_inter_closure,yc.closure_eq]
    apply Set.ext
    intro x
    apply and_congr_right
    intro hx
    constructor
    · intro h
      by_contra hn
      obtain ⟨y,⟨hy,hy'⟩,ho⟩ := mem_closure_iff.mp h _
        ((isOpen_lt hf continuous_const).inter kc.isOpen_compl) ⟨strict x hx,hn⟩
      have hm : y ∈ Y ∪ K := by rw [cover]; exact (show f y < f p + ε from hy).le
      exact ho (hm.resolve_right hy')
    · intro h
      by_cases hz : x ∈ Z
      · refine closure_mono ?_ (positiveNearby hr hz ((inside x hz).2.mp h))
        exact fun y hy => mt (inside y hy.1).1.mp (not_le.mpr hy.2)
      · apply mem_closure_iff.mpr
        intro U hU hu
        obtain ⟨y,⟨hy,hy'⟩,_,hn⟩ := mem_closure_iff.mp h.1 _
          (hU.inter isClosed_closure.isOpen_compl) ⟨hu,(show x ∉ closure (zone L ε s) from fun h => hz (Field.zoneClosure hsr fit h))⟩
        exact ⟨y,hy,mt (outside y (fun h => hy' (subset_closure h))).1.mp hn⟩

/-- The same local model works for all small ε. -/
theorem inputs (S : Manifold n a M) (f : M → ℝ) (p : M) (d : ℝ)
    (hf : IsSmoothReal S f) (hp : IsNondegenerateCritical S f p) (hi : HasIndex S f p k)
    (hd : 0 < d) (hc : IsCompact (slab f (f p - d) (f p + d)))
    (hg : ∀ z ∈ slab f (f p - d) (f p + d), z ∉ boundary S ∧ (IsCritical S f z → z = p)) :
    ∃ q, ∃ L : LocalModel S f p k q, ∀ᶠ ε in 𝓝[>] (0 : ℝ), Input L ε d := by
  obtain ⟨q,hq,L,hL⟩ := HandleBlock.construct S f p d hf hp hi hd hc hg
  refine ⟨q,L,?_⟩
  filter_upwards [self_mem_nhdsWithin,hL] with ε hε h
  exact ⟨hq,hf,hε,h.1,hc,hg,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1⟩

/-- Round the attachment, construct its outer flow collar and absorb it.
All three smooth domains, the wall and the collar use the same cut. -/
theorem construct : result.{u} := by
  intro n k q a M _ S f p L ε d I
  obtain ⟨C,hs⟩ := cutExists I
  obtain ⟨D⟩ := domains L ε d I C hs
  obtain ⟨H⟩ := attachment L ε d I C hs D
  obtain ⟨J⟩ := collarDataExists L ε d I C hs D
  exact ⟨C,D,H,J,finish I H J⟩

/-- The smooth construction for the compact critical slab of Theorem 3.8.
Keep the unrounded block and the transverse field for the chosen cut available
at the same heights as the diffeomorphism. -/
theorem eventually_construct (S : Manifold n a M) (f : M → ℝ) (p : M) (d : ℝ)
    (hf : IsSmoothReal S f) (hp : IsNondegenerateCritical S f p) (hi : HasIndex S f p k)
    (hd : 0 < d) (hc : IsCompact (slab f (f p - d) (f p + d)))
    (hg : ∀ z ∈ slab f (f p - d) (f p + d), z ∉ boundary S ∧ (IsCritical S f z → z = p)) :
    ∃ q, k + q = n ∧ ∃ L : LocalModel S f p k q, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      Input L ε d ∧ ∃ (C : Cut L ε) (D : Stages L ε C) (H : Attached L ε D)
        (J : CollarData L ε d D) (F : D.W.body.X → D.T.body.X),
        Nonempty (FlowData L ε C) ∧
        IsDiffeomorphism D.W.body.smooth D.T.body.smooth F ∧ EqOn F J.E.old J.E.U ∧
        (∀ z, F (J.E.inner.j z 0) = J.E.full.j z (J.E.len z)) ∧
        ∀ x, f (D.A.i x) ≤ f p - d →
          D.T.i (F (H.step.old x)) = D.A.i x ∧ H.step.old x ∉ H.step.rounding.zone := by
  obtain ⟨q,L,hL⟩ := inputs S f p d hf hp hi hd hc hg
  obtain ⟨_,hI⟩ := hL.exists
  refine ⟨q,hI.dim,L,?_⟩
  filter_upwards [hL] with ε I
  obtain ⟨C,D,H,J,F,hF⟩ := construct L ε d I
  exact ⟨I,C,D,H,J,F,flowDataExists L ε d I C J.supported,hF⟩

end JointTopology.SmoothHandle
