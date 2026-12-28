import MathGenome.Internal.TopologyRiemannianGeometry.P202.Applications.InvarianceDomain
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DRound
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SRoundCompare
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SCollarCompare
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SDualRimReduction
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SRim

noncomputable section
namespace JointTopology.RelativeTrace
open HandleData SurgeryData Surgery Topology Set
universe u
variable {d k q : ℕ} {L M : Closed.{u} d} {a : Framing L k q} {C : Cobordism L M}
variable {D : Cobordism L M}
open Filter SmoothManifolds
open scoped ContDiff
namespace Graph
variable {n : ℕ} {W Y : Body.{u} n} {i : Wall k q → W.X}
  {P : Pushout W Y i} (R : HandleData.Rounding P)

private theorem maxnorm (x : Plane) : ‖x‖ = max |x.1| |x.2| := by
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]

private theorem inSquare (p : Plane) (r : ℝ) : p ∈ square r ↔ ‖p‖ < r := by
  rw [maxnorm,max_lt_iff]
  rfl

/-- The inverse change may have a larger support. Both supports fit
strictly inside the product square. -/
theorem commonSupport :
    ∃ r, R.support < r ∧ r < R.radius ∧
      ∀ p : R.domain, p.val ∉ square r → (R.change.symm p).val = p.val := by
  let K : Set Plane := Metric.closedBall 0 R.support ∩
    ({p | 0 ≤ p.1} ∪ {p | 0 ≤ p.2})
  have hk : IsCompact K := (isCompact_closedBall _ _).inter_right
    ((isClosed_le continuous_const continuous_fst).union
      (isClosed_le continuous_const continuous_snd))
  have ka : K ⊆ range (Subtype.val : angle R.radius → Plane) := by
    intro p hp
    have m : ‖p‖ ≤ R.support := by
      simpa only [Metric.mem_closedBall,dist_zero_right] using hp.1
    exact ⟨⟨p,(inSquare _ _).mpr (m.trans_lt R.small),hp.2⟩,rfl⟩
  have compact := IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hk ka
  have ne : (Subtype.val ⁻¹' K : Set (angle R.radius)).Nonempty := by
    have h : (0:Plane) ∈ K := ⟨Metric.mem_closedBall_self R.pos.le,Or.inl (show (0:ℝ) ≤ 0 from le_rfl)⟩
    obtain ⟨x,hx⟩ := ka h
    exact ⟨x,show x.val ∈ K from hx.symm ▸ h⟩
  obtain ⟨x,_,bound⟩ := compact.exists_isMaxOn ne
    (continuous_subtype_val.comp R.change.continuous).norm.continuousOn
  have m := (inSquare _ _).mp ((show (R.change x).val ∈
    {p | p ∈ square R.radius ∧ R.graph (p.1 - p.2) ≤ p.1 + p.2} by
      rw [← R.shape]; exact (R.change x).property).1)
  obtain ⟨r,h,h'⟩ := exists_between (max_lt R.small m)
  refine ⟨r,(max_lt_iff.mp h).1,h',?_⟩
  intro p hp
  let y := R.change.symm p
  have hy : y.val ∉ square R.support := by
    intro hys
    have mk : y.val ∈ K := ⟨by
      rw [Metric.mem_closedBall,dist_zero_right]
      exact ((inSquare _ _).mp hys).le,y.property.2⟩
    have my : ‖(R.change y).val‖ ≤ ‖(R.change x).val‖ := bound (show y ∈ _ from mk)
    rw [show R.change y = p from R.change.apply_symm_apply p] at my
    exact hp ((inSquare _ _).mpr (my.trans_lt (max_lt_iff.mp h).2))
  exact (R.fixed y hy).symm.trans (congrArg Subtype.val (R.change.apply_symm_apply p))

theorem domainIff {w s : ℝ} (h : slice w s ∈ square R.radius) :
    slice w s ∈ R.domain ↔ R.graph w ≤ s := by
  have ew : (slice w s).1 - (slice w s).2 = w := by simp only [slice]; ring
  have es : (slice w s).1 + (slice w s).2 = s := by simp only [slice]; ring
  rw [R.shape,mem_ofPred_eq,and_iff_right h,ew,es]

/-- The signed graph has bounded displacement in a smaller square
and exactly agrees with the original graph on its two tails. -/
theorem graphBounds :
    ∃ r : ℝ, 0 < r ∧ r < R.radius ∧
      (∀ w, |w| ≤ r → |R.graph w| + |w| ≤ 2*r) ∧
      (∀ w, r ≤ |w| → |w| < R.radius → R.graph w = -|w|) ∧
      (∀ w s, r ≤ |w| → slice w s ∈ square R.radius →
        (R.graph w ≤ s ↔ -|w| ≤ s)) := by
  obtain ⟨r,hr,hr',hi⟩ := commonSupport R
  have hpos := R.pos.trans hr
  have eq (w s : ℝ) (a : |s| + |w| < 2*R.radius) (b : 2*r ≤ |s| + |w|) :
      R.graph w ≤ s ↔ -|w| ≤ s := by
    have h := (squareIff _ _ _).mpr a
    rw [← domainIff R h,← angleIff R h]
    constructor
    · intro hd
      let p : R.domain := ⟨slice w s,hd⟩
      have e : (R.change.symm p).val = slice w s :=
        hi p (fun m => b.not_gt ((squareIff _ _ _).mp m))
      exact e ▸ (R.change.symm p).property
    · intro ha
      let p : angle R.radius := ⟨slice w s,ha⟩
      have e : (R.change p).val = slice w s :=
        R.fixed p (fun m => by have := (squareIff w s _).mp m; linarith)
      exact e ▸ (R.change p).property
  have tail (w : ℝ) (lo : r ≤ |w|) (up : |w| < R.radius) : R.graph w = -|w| := by
    apply le_antisymm
    · exact (eq w (-|w|) (by rw [abs_neg,abs_abs]; linarith)
        (by rw [abs_neg,abs_abs]; linarith)).mpr le_rfl
    · by_contra! h
      obtain ⟨s,hs,hs'⟩ := exists_between (max_lt h
        (show |w| - 2*R.radius < -|w| by linarith))
      obtain ⟨h1,h2⟩ := max_lt_iff.mp hs
      have hn : |s| = -s := abs_of_neg (by linarith)
      exact hs'.not_ge ((eq w s (by linarith) (by linarith)).mp h1.le)
  refine ⟨r,hpos,hr',?_,tail,?_⟩
  · intro w hw
    let u := 2*r - |w|
    have hu : 0 < u := by unfold u; linarith
    have eu : u + |w| = 2*r := by unfold u; ring
    have up := (eq w u (by rw [abs_of_pos hu]; linarith)
      (by rw [abs_of_pos hu]; linarith)).mpr (by linarith)
    rcases hw.eq_or_lt with e|lt
    · rw [tail w e.ge (e.le.trans_lt hr'),abs_neg,abs_abs]; linarith
    have lo : -u < R.graph w := by
      by_contra! h
      have := (eq w (-u) (by rw [abs_neg,abs_of_pos hu]; linarith)
        (by rw [abs_neg,abs_of_pos hu]; linarith)).mp h
      linarith
    have hb : |R.graph w| ≤ u := abs_le.mpr ⟨lo.le,up⟩
    linarith
  · intro w s hw h
    by_cases h' : |w| < R.radius
    · rw [tail w hw h']
    have m := (squareIff _ _ _).mp h
    have sl : |w| - 2*R.radius < s := by linarith [neg_le_abs s]
    have su : |w| - 2*R.radius < 0 := by linarith [abs_nonneg s]
    obtain ⟨t,ht,ht'⟩ := exists_between
      (lt_min sl (lt_min su (show |w| - 2*R.radius < |w| - 2*r by linarith)))
    obtain ⟨ts,tn,tr⟩ := (show t < s ∧ t < 0 ∧ t < |w| - 2*r from by
      simpa only [lt_min_iff] using ht')
    have tgood := (eq w t (by rw [abs_of_neg tn]; linarith)
      (by rw [abs_of_neg tn]; linarith)).mpr (by linarith)
    exact iff_of_true (tgood.trans ts.le) (by linarith)

open scoped NNReal

/-- One small step of a compactly supported displacement. -/
private theorem smallStep (v : Plane → Plane) (hv : ContDiff ℝ ∞ v)
    {K : ℝ≥0} (hl : LipschitzWith K v) (hk : K < 1) :
    ∃ e : Plane ≃ₜ Plane, (∀ p, e p = p + v p) ∧ ContDiff ℝ ∞ e ∧ ContDiff ℝ ∞ e.symm := by
  let F := fun x => x + v x
  let I := ContinuousLinearEquiv.refl ℝ Plane
  have app : ApproximatesLinearOn F (I : Plane →L[ℝ] Plane) univ K := by
    intro x _ y _
    have eq : F x - F y - I (x-y) = v x - v y := by
      change x + v x - (y + v y) - (x-y) = _
      abel
    rw [show (I : Plane →L[ℝ] Plane) (x-y) = I (x-y) from rfl,eq]
    exact hl.norm_sub_le x y
  have h : K < ‖(I.symm : Plane →L[ℝ] Plane)‖₊⁻¹ := by
    change K < ‖ContinuousLinearMap.id ℝ Plane‖₊⁻¹
    simpa using hk
  let e := app.toHomeomorph F (f' := I) (Or.inr h)
  have hf : ContDiff ℝ ∞ F := contDiff_id.add hv
  refine ⟨e,fun _ => rfl,hf,contDiff_iff_contDiffAt.mpr ?_⟩
  intro y
  let x := e.symm y
  have hd : HasFDerivAt F (ContinuousLinearMap.id ℝ Plane + fderiv ℝ v x) x :=
    (hasFDerivAt_id _).add (hv.differentiable (by simp) x).hasFDerivAt
  have inj : Function.Injective (fderiv ℝ F x) := by
    rw [hd.fderiv]
    apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    change z + fderiv ℝ v x z = 0 at hz
    by_contra hn
    have hzn : ‖fderiv ℝ v x z‖ = ‖z‖ := by
      rw [show fderiv ℝ v x z = -z from eq_neg_of_add_eq_zero_left ((add_comm _ _).trans hz),norm_neg]
    have hlt : ‖fderiv ℝ v x‖ < 1 := lt_of_le_of_lt
      (norm_fderiv_le_of_lipschitz ℝ hl) (by exact_mod_cast hk)
    exact (mul_lt_of_lt_one_left (norm_pos_iff.mpr hn) hlt).not_ge
      (hzn ▸ (fderiv ℝ v x).le_opNorm z)
  obtain ⟨j,m,ej,hj⟩ := Radial.smoothInverse isOpen_univ hf.contDiffOn (mem_univ x) inj
  have my : y ∈ j.target := by
    have eq : j x = y := (congrFun ej x).trans (e.apply_symm_apply y)
    exact eq ▸ j.map_source m
  apply (hj.contDiffAt (j.open_target.mem_nhds my)).congr_of_eventuallyEq
  filter_upwards [j.open_target.mem_nhds my] with z hz
  exact e.injective ((e.apply_symm_apply z).trans
    ((j.right_inv hz).symm.trans (congrFun ej _)))

private theorem steps (v : Plane → Plane) (hv : ContDiff ℝ ∞ v)
    (hc : HasCompactSupport v) :
    ∃ (N : ℕ) (e : Plane ≃ₜ Plane), 0 < N ∧
      (∀ p, e p = p + (N:ℝ)⁻¹ • v p) ∧ ContDiff ℝ ∞ e ∧ ContDiff ℝ ∞ e.symm ∧
      ∀ w s t : ℝ, s < t → (e (w,s)).2 < (e (w,t)).2 := by
  obtain ⟨K,hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hv (by simp)
  obtain ⟨N,hN⟩ := exists_nat_gt (K : ℝ)
  have hn : 0 < (N:ℝ) := K.coe_nonneg.trans_lt hN
  let L : ℝ≥0 := ⟨(N:ℝ)⁻¹ * K,by positivity⟩
  have hL : L < 1 := by
    change (N:ℝ)⁻¹ * K < 1
    rw [inv_mul_lt_iff₀ hn,mul_one]
    exact hN
  let f := fun p => (N:ℝ)⁻¹ • v p
  have hl : LipschitzWith L f := by
    apply lipschitzWith_iff_norm_sub_le.mpr
    intro x y
    unfold f
    rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn)]
    exact (mul_le_mul_of_nonneg_left (hK.norm_sub_le x y)
      (inv_pos.mpr hn).le).trans (le_of_eq (mul_assoc _ _ _).symm)
  obtain ⟨e,he,hd,hi⟩ := smallStep f ((contDiff_const (c := (N:ℝ)⁻¹)).smul hv) hl hL
  refine ⟨N,e,by exact_mod_cast hn,he,hd,hi,?_⟩
  intro w s t h
  have m := (norm_snd_le (f (w,s) - f (w,t))).trans (hl.norm_sub_le _ _)
  have b : ‖((w,s) : Plane) - (w,t)‖ = t-s := by
    rw [Prod.norm_def]
    simp [Real.norm_eq_abs,abs_of_neg (sub_neg.mpr h),h.le]
  rw [b] at m
  have u : (L:ℝ) < 1 := by exact_mod_cast hL
  have m' := m.trans_lt (mul_lt_of_lt_one_left (sub_pos.mpr h) u)
  rw [he,he,Prod.snd_add,Prod.snd_add]
  have := lt_of_le_of_lt (le_abs_self _) (show |(f (w,s)).2 - (f (w,t)).2| < t-s from m')
  linarith


private theorem iterateSmooth (f : Plane → Plane) (hf : ContDiff ℝ ∞ f) (N : ℕ) :
    ContDiff ℝ ∞ f^[N] := by
  induction N with
  | zero => exact contDiff_id
  | succ n h => exact h.comp hf

/-- Translate in finitely many small steps. The cutoff equals one on
the full interval between the two graphs and vanishes near the square's edge. -/
theorem move {r b : ℝ} (hr : 0 < r) (hb : r < b) (g h : ℝ → ℝ)
    (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    (bg : ∀ w, |w| ≤ r → |g w| + |w| ≤ 2*r)
    (bh : ∀ w, |w| ≤ r → |h w| + |w| ≤ 2*r) :
    ∃ E : Plane ≃ₜ Plane, ContDiff ℝ ∞ E ∧ ContDiff ℝ ∞ E.symm ∧
      (∀ p, (E p).1 = p.1) ∧ (∀ w, StrictMono fun s => (E (w,s)).2) ∧
      (∀ p, 2*b ≤ |p.2| + |p.1| ∨ b ≤ |p.1| ∨ g p.1 = h p.1 → E p = p) ∧
      ∀ w, |w| ≤ r → E (w,g w) = (w,h w) := by
  let A := {p : Plane | |p.2| + |p.1| < 2*b ∧ |p.1| < b}
  let B := {p : Plane | |p.2| + |p.1| ≤ 2*r ∧ |p.1| ≤ r}
  have oa : IsOpen A := (isOpen_lt (continuous_snd.abs.add continuous_fst.abs)
    continuous_const).inter (isOpen_lt continuous_fst.abs continuous_const)
  have cb : IsClosed B := (isClosed_le (continuous_snd.abs.add continuous_fst.abs)
    continuous_const).inter (isClosed_le continuous_fst.abs continuous_const)
  have sub : B ⊆ A := fun p m => ⟨m.1.trans_lt (by linarith),m.2.trans_lt hb⟩
  obtain ⟨χ,hχ,_,supp,one⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := ⊤) oa cb sub
  let v := fun p : Plane => ((0:ℝ),χ p * (h p.1 - g p.1))
  have hv : ContDiff ℝ ∞ v :=
    contDiff_const.prodMk (hχ.mul ((hh.comp contDiff_fst).sub (hg.comp contDiff_fst)))
  have off (p : Plane) (m : p ∉ A) : v p = 0 := by
    have eq : χ p = 0 := by
      by_contra h'
      exact m (supp ▸ (show p ∈ Function.support χ from h'))
    apply Prod.ext <;> simp [v,eq]
  have hc : HasCompactSupport v := by
    apply HasCompactSupport.intro' (isCompact_closedBall (0:Plane) (2*b)) Metric.isClosed_closedBall
    intro p hp
    apply off
    intro m
    apply hp
    rw [Metric.mem_closedBall,dist_zero_right,maxnorm,max_le_iff]
    exact ⟨by linarith [m.2],by linarith [m.1,abs_nonneg p.1]⟩
  obtain ⟨N,e,hn,he,hd,hi,mono⟩ := steps v hv hc
  have hN : (0:ℝ) < N := by exact_mod_cast hn
  let E : Plane ≃ₜ Plane :=
    { toFun := (⇑e)^[N]
      invFun := (⇑e.symm)^[N]
      left_inv := e.left_inv.iterate N
      right_inv := e.right_inv.iterate N
      continuous_toFun := (iterateSmooth e hd N).continuous
      continuous_invFun := (iterateSmooth e.symm hi N).continuous }
  have fst (p) : (e p).1 = p.1 := by simp [he,v]
  have fx (n : ℕ) (p : Plane) : ((⇑e)^[n] p).1 = p.1 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',fst,ih]
  refine ⟨E,iterateSmooth e hd N,iterateSmooth e.symm hi N,fx N,?_,?_,?_⟩
  · intro w s t hst
    suffices ∀ n : ℕ, ((⇑e)^[n] (w,s)).2 < ((⇑e)^[n] (w,t)).2 from this N
    intro n
    induction n with
    | zero => exact hst
    | succ n ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      have m := mono w _ _ ih
      have es : (w,((⇑e)^[n] (w,s)).2) = (⇑e)^[n] (w,s) := Prod.ext (fx n (w,s)).symm rfl
      have et : (w,((⇑e)^[n] (w,t)).2) = (⇑e)^[n] (w,t) := Prod.ext (fx n (w,t)).symm rfl
      rwa [es,et] at m
  · intro p hp
    apply Function.iterate_fixed
    rw [he]
    have hzero : v p = 0 := by
      rcases hp with h'|h'|h'
      · exact off p (fun m => h'.not_gt m.1)
      · exact off p (fun m => h'.not_gt m.2)
      · apply Prod.ext <;> simp [v,h']
    rw [hzero,smul_zero,add_zero]
  · intro w hw
    let l := fun n : ℕ => g w + (n:ℝ) / N * (h w - g w)
    have path (n : ℕ) (m : n ≤ N) : (⇑e)^[n] (w,g w) = (w,l n) := by
      induction n with
      | zero => simp [l]
      | succ n ih =>
        have mn := Nat.le_of_succ_le m
        rw [Function.iterate_succ_apply',ih mn,he]
        have t0 : 0 ≤ (n:ℝ)/N := by positivity
        have t1 : (n:ℝ)/N ≤ 1 := (div_le_one hN).mpr (by exact_mod_cast mn)
        have mid : (w,l n) ∈ B := by
          refine ⟨show |l n| + |w| ≤ 2*r from ?_,hw⟩
          have ag := abs_le.mp (show |g w| ≤ 2*r - |w| by linarith [bg w hw])
          have ah := abs_le.mp (show |h w| ≤ 2*r - |w| by linarith [bh w hw])
          have bb : |l n| ≤ 2*r - |w| := by
            rw [abs_le]
            unfold l
            constructor
            · nlinarith [mul_le_mul_of_nonneg_left ag.1 (sub_nonneg.mpr t1),
                mul_le_mul_of_nonneg_left ah.1 t0]
            · nlinarith [mul_le_mul_of_nonneg_left ag.2 (sub_nonneg.mpr t1),
                mul_le_mul_of_nonneg_left ah.2 t0]
          linarith
        apply Prod.ext
        · simp [v]
        · simp [v,(one _).mp mid,l]
          ring
    have ll : l N = h w := by unfold l; rw [div_self hN.ne']; ring
    exact (path N le_rfl).trans (congrArg (Prod.mk w) ll)


/-- A change to any sufficiently thin standard profile, in difference
and sum coordinates. The map fixes a neighborhood of the square's edge. -/
theorem normalize :
    ∃ b ε : ℝ, 0 < b ∧ b < R.radius ∧ 0 < ε ∧
      ∀ δ, 0 < δ → δ < ε → ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ →
        (∀ w, |w| ≤ φ w ∧ φ w ≤ |w| + δ ∧ (δ ≤ |w| → φ w = |w|)) →
        ∃ E : Plane ≃ₜ Plane, ContDiff ℝ ∞ E ∧ ContDiff ℝ ∞ E.symm ∧
          (∀ p, (E p).1 = p.1) ∧ (∀ w, StrictMono fun s => (E (w,s)).2) ∧
          (∀ p, 2*b ≤ |p.2| + |p.1| → E p = p) ∧
          ∀ w s, slice w s ∈ R.domain ↔
            slice w (E (w,s)).2 ∈ square R.radius ∧ -φ w ≤ (E (w,s)).2 := by
  obtain ⟨r,hr,hr',bd,tail,isTail⟩ := graphBounds R
  obtain ⟨b,rb,br⟩ := exists_between hr'
  refine ⟨b,r/2,hr.trans rb,br,by positivity,?_⟩
  intro δ hδ lt φ hφ pro
  have neg (w) (hw : |w| ≤ r) : |-φ w| + |w| ≤ 2*r := by
    obtain ⟨lo,up,eq⟩ := pro w
    rw [abs_neg,abs_of_nonneg ((abs_nonneg w).trans lo)]
    rcases le_total δ |w| with h|h
    · rw [eq h]; linarith
    · linarith
  obtain ⟨E,dE,di,fst,mono,off,on⟩ := move hr rb R.graph (fun x => -φ x)
    R.smooth hφ.neg bd neg
  refine ⟨E,dE,di,fst,mono,fun p h => off p (.inl h),?_⟩
  intro w s
  have sq : slice w (E (w,s)).2 ∈ square R.radius ↔ slice w s ∈ square R.radius := by
    rw [squareIff,squareIff]
    have eq (p : Plane) (hp : 2*R.radius ≤ |p.2| + |p.1|) : E p = p :=
      off p (.inl (by linarith))
    by_cases h : 2*R.radius ≤ |s| + |w|
    · rw [eq (w,s) h]
    have h' : |(E (w,s)).2| + |(E (w,s)).1| < 2*R.radius := by
      by_contra! he
      have e := E.injective (eq (E (w,s)) he)
      rw [e] at he
      exact h he
    rw [fst] at h'
    exact iff_of_true h' (lt_of_not_ge h)
  rw [sq]
  by_cases m : slice w s ∈ square R.radius
  · rw [and_iff_right m,domainIff R m]
    rcases le_total |w| r with hw|hw
    · have eq : (E (w,R.graph w)).2 = -φ w := congrArg Prod.snd (on w hw)
      rw [← eq]
      exact (mono w).le_iff_le.symm
    have eh := (pro w).2.2 (by linarith)
    have idw : E (w,s) = (w,s) := by
      apply off
      right
      rcases le_total b |w| with h|h
      · exact Or.inl h
      exact Or.inr ((tail w hw (h.trans_lt br)).trans (congrArg Neg.neg eh.symm))
    rw [idw,eh]
    exact isTail w s hw m
  · exact iff_of_false (fun h => m (by rw [R.shape] at h; exact h.1)) (fun h => m h.1)


private theorem planeChange {b : ℝ} {φ : ℝ → ℝ} (E : Plane ≃ₜ Plane)
    (hd : ContDiff ℝ ∞ E) (hi : ContDiff ℝ ∞ E.symm)
    (fst : ∀ p, (E p).1 = p.1)
    (off : ∀ p, 2*b ≤ |p.2| + |p.1| → E p = p)
    (shape : ∀ w s, slice w s ∈ R.domain ↔
      slice w (E (w,s)).2 ∈ square R.radius ∧ -φ w ≤ (E (w,s)).2) :
    ∃ F : Plane ≃ₜ Plane, ContDiff ℝ ∞ F ∧ ContDiff ℝ ∞ F.symm ∧
      (∀ p, p ∉ square b → F p = p) ∧
      (∀ p, (F p).1 - (F p).2 = p.1-p.2) ∧
      ∀ p, p ∈ R.domain ↔ F p ∈ square R.radius ∧ -φ ((F p).1 - (F p).2) ≤ (F p).1 + (F p).2 := by
  have ds : ContDiff ℝ ∞ sumDiff :=
    (contDiff_fst.sub contDiff_snd).prodMk (contDiff_fst.add contDiff_snd)
  have di : ContDiff ℝ ∞ sumDiff.symm :=
    ((contDiff_snd.add contDiff_fst).div_const 2).prodMk
      ((contDiff_snd.sub contDiff_fst).div_const 2)
  let F := sumDiff.trans (E.trans sumDiff.symm)
  refine ⟨F,di.comp (hd.comp ds),di.comp (hi.comp ds),?_,?_,?_⟩
  · intro p hp
    have m : 2*b ≤ |(sumDiff p).2| + |(sumDiff p).1| := by
      by_contra! h
      have h' : sumDiff.symm (sumDiff p) ∈ square b := (squareIff _ _ _).mpr h
      exact hp (by simpa using h')
    exact (congrArg sumDiff.symm (off _ m)).trans (sumDiff.symm_apply_apply p)
  · intro p
    exact (congrArg Prod.fst (sumDiff.apply_symm_apply (E (sumDiff p)))).trans (fst _)
  · intro p
    have eq : sumDiff (F p) = E (sumDiff p) := sumDiff.apply_symm_apply _
    have e1 : (F p).1 - (F p).2 = (sumDiff p).1 :=
      (congrArg Prod.fst eq).trans (fst _)
    have e2 : (F p).1 + (F p).2 = (E (sumDiff p)).2 := congrArg Prod.snd eq
    have ep : F p = slice (sumDiff p).1 (E (sumDiff p)).2 := by
      change slice (E (sumDiff p)).1 (E (sumDiff p)).2 = _
      rw [fst]
    have m := shape (sumDiff p).1 (sumDiff p).2
    rw [show slice (sumDiff p).1 (sumDiff p).2 = p from sumDiff.symm_apply_apply p] at m
    rw [e1,e2,ep]
    exact m

private theorem postPlane {A B : Set Plane} (F : Plane → Plane) (hF : ContDiff ℝ ∞ F)
    (J : A → B) (e : ∀ p, (J p).val = F p.val)
    {m} {s : Set (Euclidean m)} (p : s → Rim k q × A) (x : s)
    (hp : seamPlots k q A s p x) :
    seamPlots k q B s (fun y => ((p y).1,J (p y).2)) x := by
  let f := fun z : V k × V q × Plane => (z.1,z.2.1,F z.2.2)
  have df : ContDiff ℝ ∞ f := contDiff_fst.prodMk
    ((contDiff_fst.comp contDiff_snd).prodMk (hF.comp (contDiff_snd.comp contDiff_snd)))
  have h := Radial.ambient_comp hp isOpen_univ (mem_univ _) df.contDiffOn
  simpa only [seamPlots,ambient,Function.comp_def,e,f] using h

theorem standardProfile (δ : ℝ) (hδ : 0 < δ) : Nonempty (RoundCompare.Profile δ) := by
  obtain ⟨φ,h,_,b,_⟩ := DRound.exists_rounding δ hδ
  exact ⟨φ,h,fun w => ⟨(b w).1,(b w).2.1⟩,fun w => (b w).2.2.1,fun w => (b w).2.2.2⟩

/-- On the same pushout, rechart the rounded region by an arbitrarily
thin profile without moving any point of either marked summand. -/
theorem rechart :
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → δ < ε → ∀ φ : RoundCompare.Profile δ,
      ∃ S : HandleData.Rounding P, S.radius = R.radius ∧
        S.graph = (fun w => -φ.f w) ∧ R.zone ⊆ S.zone ∧ range S.chart = range R.chart ∧ R.support ≤ S.support ∧
        (∀ z (p : leftHalf R.radius) (q : leftHalf S.radius), p.val = q.val →
          R.left (z,p) = S.left (z,q)) ∧
        (∀ z (p : quadrant R.radius) (q : quadrant S.radius), p.val = q.val →
          R.right (z,p) = S.right (z,q)) ∧
        ∀ (p : angle R.radius) (q : angle S.radius), p.val = q.val →
          (R.change p).val.1 - (R.change p).val.2 =
          (S.change q).val.1 - (S.change q).val.2 := by
  obtain ⟨b,ε,_,br,he,hn⟩ := normalize R
  refine ⟨ε,he,?_⟩
  intro δ hd lt φ
  obtain ⟨E,dE,iE,h1,_,ho,hs⟩ := hn δ hd lt φ.f φ.smooth
    (fun w => ⟨(φ.bounds w).1,(φ.bounds w).2,φ.tail w⟩)
  obtain ⟨F,df,di,off,diff,shape⟩ := planeChange R E dE iE h1 ho hs
  let A := {p : Plane | p ∈ square R.radius ∧ -φ.f (p.1-p.2) ≤ p.1+p.2}
  let J : R.domain ≃ₜ A := F.subtype shape
  let K := (Homeomorph.refl (Rim k q)).prodCongr J.symm
  have prod : openProduct (seamPlots k q A) (charts Y.smooth) (R.chart ∘ K) := by
    refine ⟨R.product.1.comp K.isOpenEmbedding,?_⟩
    intro z m s p x hx
    refine Iff.trans ?_ (R.product.2 _ m s (K ∘ p) x rfl)
    constructor
    · exact postPlane F.symm di J.symm (fun _ => rfl) p x
    · intro h
      have a := postPlane F df J (fun _ => rfl) (K ∘ p) x h
      exact (show K.symm ∘ K ∘ p = p from funext fun y => K.symm_apply_apply (p y)) ▸
        (show seamPlots k q A s (K.symm ∘ K ∘ p) x from a)
  let S : HandleData.Rounding P := {
    R with
    support := max R.support b
    pos := R.pos.trans_le (le_max_left _ _)
    small := max_lt R.small br
    graph := fun w => -φ.f w
    smooth := φ.smooth.neg
    domain := A
    shape := rfl
    change := R.change.trans J
    fixed := by
      intro p hp
      rw [inSquare,not_lt] at hp
      have m := max_le_iff.mp hp
      change F (R.change p).val = _
      rw [R.fixed p (fun h => m.1.not_gt ((inSquare _ _).mp h))]
      exact off _ (fun h => m.2.not_gt ((inSquare _ _).mp h))
    chart := R.chart ∘ K
    product := prod
    oldChart := by
      intro p
      rw [R.oldChart]
      apply congrArg R.chart
      exact Prod.ext rfl (J.symm_apply_apply _).symm
    blockChart := by
      intro p
      rw [R.blockChart]
      apply congrArg R.chart
      exact Prod.ext rfl (J.symm_apply_apply _).symm }
  refine ⟨S,rfl,rfl,?_,?_,le_max_left _ _,?_,?_,?_⟩
  · rintro _ ⟨p,hp,rfl⟩
    refine ⟨K.symm p,?_,congrArg R.chart (K.apply_symm_apply p)⟩
    change (R.change.symm (J.symm (J p.2))).val ∈ square (max R.support b)
    rw [J.symm_apply_apply,inSquare]
    exact ((inSquare _ _).mp hp).trans_le (le_max_left _ _)
  · exact K.surjective.range_comp R.chart
  · exact fun z _ _ e => congrArg (fun x => R.left (z,x)) (Subtype.ext e)
  · exact fun z _ _ e => congrArg (fun x => R.right (z,x)) (Subtype.ext e)
  · intro p q e
    have m : p = q := Subtype.ext e
    subst p
    exact (diff _).symm


/-- Keep the marked maps and the entire trace body while replacing
the description of the same smooth region. -/
theorem standardTrace (T : Trace a C) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → δ < ε → ∀ φ : RoundCompare.Profile δ,
      ∃ V : Trace a C, V.step.endMap = T.step.endMap ∧
        V.step.glue.block = T.step.glue.block ∧
        V.step.glue.old ∘ V.parametrization = T.step.glue.old ∘ T.parametrization ∧
        V.step.glue.rounding.graph = (fun w => -φ.f w) ∧
        T.step.glue.rounding.support ≤ V.step.glue.rounding.support := by
  obtain ⟨ε,he,h⟩ := rechart T.step.glue.rounding
  refine ⟨ε,he,?_⟩
  intro δ hd lt φ
  obtain ⟨S,_,eq,sub,_,le,_⟩ := h δ hd lt φ
  let A : Attachment T.cylinder C.W (T.top.map ∘ a.a) := {
    toPushout := T.step.glue.toPushout
    foot := T.step.glue.foot
    rounding := S
    original := fun x hx => T.step.glue.original x (fun m => hx (sub m))
    added := fun x hx => T.step.glue.added x (fun m => hx (sub m))
    glue := fun x hx => T.step.glue.glue x (fun m => hx (sub m)) }
  let V : Trace a C := { T with
    step := ⟨A,T.step.endMap,T.step.oldEnd,T.step.newEnd⟩
    bottom := T.bottom }
  exact ⟨V,rfl,rfl,rfl,eq,le⟩

/-- Choose one common thin graph, including for different support widths. -/
theorem paired (T : Trace a C) (U : Trace a D) (r : ℝ) (hr : 0 < r) :
    ∃ (δ : ℝ) (φ : RoundCompare.Profile δ) (V : Trace a C) (Z : Trace a D),
      0 < δ ∧ δ < r ∧ V.step.endMap = T.step.endMap ∧ Z.step.endMap = U.step.endMap ∧
      V.step.glue.rounding.graph = (fun w => -φ.f w) ∧
      Z.step.glue.rounding.graph = (fun w => -φ.f w) := by
  obtain ⟨x,hx,h⟩ := standardTrace T
  obtain ⟨y,hy,g⟩ := standardTrace U
  obtain ⟨δ,hδ,m⟩ := exists_between (lt_min hr (lt_min hx hy))
  obtain ⟨φ⟩ := standardProfile δ hδ
  rw [lt_min_iff,lt_min_iff] at m
  obtain ⟨V,hv,_,_,ev,_⟩ := h δ hδ m.2.1 φ
  obtain ⟨Z,hz,_,_,ez,_⟩ := g δ hδ m.2.2 φ
  exact ⟨δ,φ,V,Z,hδ,m.1,hv,hz,ev,ez⟩

end Graph

namespace Graph

private theorem interior_map {A B : Set Plane} (e : A ≃ₜ B) (x : A)
    (hx : x.val ∈ interior A) : (e x).val ∈ interior B := by
  let c : Plane ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    (ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (E := Plane)
      (F := EuclideanSpace ℝ (Fin 2)) (by simp [Plane,Module.finrank_prod])).toHomeomorph
  let U := c.symm ⁻¹' interior A
  let g : U → A := fun y => ⟨c.symm y.val, interior_subset y.property⟩
  have cg : Continuous g := (c.symm.continuous.comp continuous_subtype_val).subtype_mk _
  have ig : Function.Injective g := fun _ _ h =>
    Subtype.ext (c.symm.injective (congrArg Subtype.val h))
  let f := c ∘ Subtype.val ∘ e ∘ g
  have ho := (P202.InvarianceDomain.invarianceDomain 2 (by decide) U
    (isOpen_interior.preimage c.symm.continuous) f
    (c.continuous.comp (continuous_subtype_val.comp (e.continuous.comp cg)))
    (c.injective.comp (Subtype.val_injective.comp (e.injective.comp ig)))).2.1
  refine interior_maximal (t := c ⁻¹' range f) ?_ (ho.preimage c.continuous) ?_
  swap
  · let y : U := ⟨c x.val,show c.symm (c x.val) ∈ interior A by simpa using hx⟩
    have h : g y = x := Subtype.ext (c.symm_apply_apply _)
    exact ⟨y,by simp [f,h]⟩
  · rintro z ⟨y,hy⟩
    exact c.injective hy ▸ (e (g y)).property

private theorem slice_boundary {r w s : ℝ} {A : Set Plane} {g : ℝ → ℝ}
    (hg : Continuous g) (hs : slice w s ∈ square r)
    (ha : ∀ u v, slice u v ∈ square r → (slice u v ∈ A ↔ g u ≤ v)) :
    slice w s ∈ interior A ↔ g w < s := by
  have os : IsOpen (square r) := (isOpen_lt continuous_fst.abs continuous_const).inter
    (isOpen_lt continuous_snd.abs continuous_const)
  constructor
  · intro h
    have nh := (show Continuous (slice w) by unfold slice; fun_prop).continuousAt
      |>.preimage_mem_nhds (inter_mem (mem_interior_iff_mem_nhds.mp h) (os.mem_nhds hs))
    obtain ⟨t,ht,lt⟩ := Filter.nonempty_of_mem
      (inter_mem (mem_nhdsWithin_of_mem_nhds nh) (show Iio s ∈ 𝓝[<] s from self_mem_nhdsWithin))
    exact ((ha w t ht.2).mp ht.1).trans_lt lt
  · intro h
    let V := square r ∩ {p : Plane | g (p.1-p.2) < p.1+p.2}
    have ov : IsOpen V := os.inter
      (isOpen_lt (hg.comp (continuous_fst.sub continuous_snd)) (continuous_fst.add continuous_snd))
    refine interior_maximal (t := V) ?_ ov ?_
    swap
    · exact ⟨hs,by change g ((slice w s).1 - (slice w s).2) < (slice w s).1 + (slice w s).2
                   simp only [slice]; ring_nf; exact h⟩
    · rintro p ⟨hp,hg'⟩
      have eq : slice (p.1-p.2) (p.1+p.2) = p := sumDiff.symm_apply_apply p
      exact eq ▸ (ha _ _ (eq.symm ▸ hp)).mpr (le_of_lt hg')

variable {n : ℕ} {W Y : Body.{u} n} {i : Wall k q → W.X}
  {P : Pushout W Y i} (R : HandleData.Rounding P)

theorem boundary_image (w : ℝ) (hw : |w| < R.radius) :
    (R.change (sharp R w hw)).val =
      slice (boundaryCoord R w) (R.graph (boundaryCoord R w)) := by
  let x := sharp R w hw
  have hn : x.val ∉ interior (angle R.radius) := by
    exact fun h => lt_irrefl (-|w|) ((slice_boundary (g := fun u => -|u|)
      (by fun_prop) (show slice w (-|w|) ∈ square R.radius from x.property.1)
      (fun _ _ => angleIff R)).mp h)
  let p := R.change x
  have hp : p.val ∉ interior R.domain := by
    intro h
    apply hn
    simpa [p] using interior_map R.change.symm p h
  let u := (sumDiff p.val).1
  let v := (sumDiff p.val).2
  have eq : slice u v = p.val := sumDiff.symm_apply_apply _
  have m : slice u v ∈ R.domain := eq.symm ▸ p.property
  have sq : slice u v ∈ square R.radius := by rw [R.shape] at m; exact m.1
  have e : R.graph u = v := ((domainIff R sq).mp m).eq_or_lt.resolve_right (fun h =>
    hp (eq ▸ (slice_boundary R.smooth.continuous sq (fun _ _ => domainIff R)).mpr h))
  unfold boundaryCoord
  rw [dite_eq_left hw]
  change p.val = slice u (R.graph u)
  rw [e,eq]

theorem boundary_fixed (w : ℝ) (hw : R.support ≤ |w|) : boundaryCoord R w = w := by
  unfold boundaryCoord
  split
  next h =>
    rw [R.fixed (sharp R w h) (fun m => by
      have := (squareIff w (-|w|) R.support).mp m
      rw [abs_neg,abs_abs] at this
      linarith)]
    exact congrArg Prod.fst (sumDiff.apply_symm_apply (w,-|w|))
  next => rfl

theorem boundary_order :
    ∃ f : ℝ ≃o ℝ, ∀ w : ℝ, f w = boundaryCoord R w := by
  let I := Icc (-R.support) R.support
  have inrad (w : ℝ) (h : w ∈ I) : |w| < R.radius := (abs_le.mpr h).trans_lt R.small
  let e : I → angle R.radius := fun w => sharp R w.val (inrad _ w.property)
  have ce : Continuous e := by
    have c : Continuous (fun w : I => slice w.val (-|w.val|)) := by unfold slice; fun_prop
    exact c.subtype_mk _
  have cf : ContinuousOn (boundaryCoord R) I := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h : I.domRestrict (boundaryCoord R) =
        fun w => (sumDiff (R.change (e w)).val).1 := by
      funext w
      exact dite_eq_left (inrad _ w.property)
    rw [h]
    exact (sumDiff.continuous.comp (continuous_subtype_val.comp
      (R.change.continuous.comp ce))).fst
  have inj : InjOn (boundaryCoord R) I := by
    intro x hx y hy h
    have eq : sharp R x (inrad _ hx) = sharp R y (inrad _ hy) := by
      apply R.change.injective
      apply Subtype.ext
      rw [boundary_image,boundary_image,h]
    have hx' := congrArg (fun p : angle R.radius => (sumDiff p.val).1) eq
    change (sumDiff (sumDiff.symm (x,-|x|))).1 = (sumDiff (sumDiff.symm (y,-|y|))).1 at hx'
    simpa using hx'
  have ab : -R.support ≤ R.support := neg_le_self R.pos.le
  have ha := boundary_fixed R (-R.support) (by rw [abs_neg,abs_of_pos R.pos])
  have hb := boundary_fixed R R.support (le_abs_self _)
  have mono := ContinuousOn.strictMonoOn_of_injOn_Icc ab (by rw [ha,hb]; exact ab) cf inj
  have bounds (x) (h : x ∈ I) : boundaryCoord R x ∈ I := by
    exact ⟨ha ▸ mono.monotoneOn (left_mem_Icc.mpr ab) h h.1,
      hb ▸ mono.monotoneOn h (right_mem_Icc.mpr ab) h.2⟩
  have off (x) (h : x ∉ I) : boundaryCoord R x = x :=
    boundary_fixed R x (le_of_not_ge (fun he => h (abs_le.mp he)))
  have m : StrictMono (boundaryCoord R) := by
    intro x y h
    by_cases hx : x ∈ I <;> by_cases hy : y ∈ I
    · exact mono hx hy h
    · rw [off y hy]
      have b := bounds x hx
      exact b.2.trans_lt (lt_of_not_ge (fun l => hy ⟨hx.1.trans h.le,l⟩))
    · rw [off x hx]
      exact lt_of_lt_of_le (lt_of_not_ge (fun l => hx ⟨l,h.le.trans hy.2⟩)) (bounds y hy).1
    · rwa [off x hx,off y hy]
  have sur : Function.Surjective (boundaryCoord R) := by
    intro y
    by_cases hy : y ∈ I
    · obtain ⟨x,_,h⟩ := intermediate_value_Icc ab cf (show y ∈ _ by rw [ha,hb]; exact hy)
      exact ⟨x,h⟩
    · exact ⟨y,off y hy⟩
  exact ⟨m.orderIsoOfSurjective _ sur,fun _ => rfl⟩

open SmoothManifolds
open scoped ContDiff
variable {m : ℕ} {s : Set (Euclidean m)}

theorem outgoing_plots (T : Trace a C) (p : s → M.X) (x : s) :
    charts M.smooth s p x ↔ charts C.W.smooth s (C.outgoing.map ∘ p) x := by
  let H := T.collars.right
  let l := fun y => (p y,(⟨0,le_rfl,H.pos⟩ : Ico (0:ℝ) H.width))
  have e : C.outgoing.map ∘ p = H.j ∘ l := funext fun y => (H.base _).symm
  rw [e]
  refine Iff.trans ?_ (H.product.2 _ _ _ l x rfl)
  exact (and_iff_left (show ambient Subtype.val s (Prod.snd ∘ l) x from
    ⟨univ,isOpen_univ,mem_univ _,fun _ => 0,contDiffOn_const,Filter.EventuallyEq.rfl⟩)).symm

theorem free_plots (T : Trace a C) (p : s → Handle k q) (x : s)
    (hp : ∀ y, p y ∈ freeFace k q) :
    handlePlots k q s p x ↔ charts C.W.smooth s (T.step.glue.block ∘ p) x := by
  let l : s → Wall q k := fun y => (⟨(p y).2.val,hp y⟩,(p y).1)
  have e : T.step.glue.block ∘ p = C.outgoing.map ∘ (T.step.endMap.insert ∘ l) :=
    funext fun y => (T.step.newEnd (l y)).symm
  rw [e,← outgoing_plots T]
  refine Iff.trans ?_ (T.step.endMap.insertSmooth _ _ _ l x rfl)
  constructor
  · intro h
    exact Radial.ambient_comp h isOpen_univ (mem_univ _)
      (contDiff_snd.prodMk contDiff_fst).contDiffOn
  · intro h
    exact Radial.ambient_comp h isOpen_univ (mem_univ _)
      (contDiff_snd.prodMk contDiff_fst).contDiffOn

theorem free_boundary_plots (T : Trace a C)
    (p : s → Rim k q × quadrant T.step.glue.rounding.radius) (x : s)
    (hp : ∀ y, (p y).2.val.2 = 0) :
    seamPlots k q (quadrant T.step.glue.rounding.radius) s p x ↔ seamPlots k q T.step.glue.rounding.domain s
      (fun y => ((p y).1,T.step.glue.rounding.change
        ⟨(p y).2.val,(p y).2.property.1, Or.inr (p y).2.property.2.2⟩)) x := by
  let S := T.step.glue.rounding
  let l := fun y => ((p y).1,S.change ⟨(p y).2.val,(p y).2.property.1, Or.inr (p y).2.property.2.2⟩)
  refine (S.rightProduct.2 _ _ _ p x rfl).trans ((free_plots T _ _ (fun y =>
    (S.rightFree _).mpr (hp y))).trans (Iff.trans ?_ (S.product.2 _ _ _ l x rfl).symm))
  exact iff_of_eq (congrArg (fun f => charts C.W.smooth s f x)
    (funext fun y => S.blockChart (p y)))


open Filter

private theorem no_open_wall (z : Wall k q) : range (@wall k q) ∉ 𝓝 (wall z) := by
  let p : unitInterval → Handle k q := fun t =>
    (⟨t.val • z.1.val,by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg t.property.1,
      z.1.property,mul_one]; exact t.property.2⟩,z.2)
  have cp : Continuous p := by unfold p; fun_prop
  have e : p 1 = wall z := by ext <;> simp [p,wall]
  intro h
  rw [← e] at h
  have : (𝓝[<] (1:unitInterval)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,zero_lt_one⟩
  obtain ⟨t,ht,lt⟩ := Filter.nonempty_of_mem (inter_mem
    (mem_nhdsWithin_of_mem_nhds (cp.continuousAt.preimage_mem_nhds h))
    (show Iio (1:unitInterval) ∈ 𝓝[<] 1 from self_mem_nhdsWithin))
  obtain ⟨w,hw⟩ := ht
  have eq := congrArg (fun b : Handle k q => ‖b.1.val‖) hw
  change ‖w.1.val‖ = ‖t.val • z.1.val‖ at eq
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg t.property.1,z.1.property,
    w.1.property,mul_one] at eq
  exact (show t.val < 1 from lt).ne eq.symm

private theorem old_only (p : Rim k q × leftHalf R.radius) (hp : p.2.val.2 < 0) :
    P.old (R.left p) ∉ range P.block := by
  let A : Set (Rim k q × R.domain) := {y | (R.change.symm y.2).val.2 < 0}
  have o : IsOpen A := isOpen_lt
    (continuous_subtype_val.comp (R.change.symm.continuous.comp continuous_snd)).snd continuous_const
  have m : P.old (R.left p) ∈ R.chart '' A := by
    rw [R.oldChart]
    exact ⟨_,by simpa [A] using hp,rfl⟩
  rintro ⟨b,hb⟩
  obtain ⟨z,_,rfl⟩ := (P.meet _ _).mp hb.symm
  apply no_open_wall z
  refine mem_of_superset (P.blockEmb.continuous.continuousAt.preimage_mem_nhds
    ((R.product.1.isOpenMap A o).mem_nhds (hb.symm ▸ m : P.block (wall z) ∈ R.chart '' A))) ?_
  rintro b ⟨y,hy,he⟩
  let t := R.change.symm y.2
  have ht := t.property.2.resolve_right (not_le.mpr (show t.val.2 < 0 from hy))
  let l : Rim k q × leftHalf R.radius := (y.1,⟨t.val,t.property.1,ht⟩)
  have eq : P.old (R.left l) = P.block b := by
    rw [R.oldChart,← he]
    exact congrArg R.chart (Prod.ext rfl (R.change.apply_symm_apply _))
  obtain ⟨w,_,e⟩ := (P.meet _ _).mp eq
  exact ⟨w,e⟩

private theorem left_center (z : Rim k q) (h : (0:Plane) ∈ square R.radius) :
    R.left (z,⟨0,h,le_rfl⟩) = i (rim z) := by
  let b : Rim k q × quadrant R.radius := (z,⟨0,h,le_rfl,le_rfl⟩)
  apply P.oldEmb.injective
  rw [R.oldChart, (P.meet _ _).mpr (show ∃ w, i w = i (rim z) ∧ wall w = R.right b from
    ⟨rim z,rfl,(R.center b rfl).symm⟩),R.blockChart]


private theorem left_at_top (T : Trace a C)
    (p : Rim k q × leftHalf T.step.glue.rounding.radius) (hp : p.2.val.1 = 0) :
    T.step.glue.rounding.left p ∈ range T.top.map := by
  let S := T.step.glue.rounding
  let J := Ioo (-S.radius) S.radius
  have hr := S.pos.trans S.small
  let z : J := ⟨0,neg_lt_zero.mpr hr,hr⟩
  let l : J → Rim k q × leftHalf S.radius := fun t =>
    (p.1,⟨(0,t.val),⟨by simpa using hr,abs_lt.mpr t.property⟩,le_rfl⟩)
  have cl : Continuous l := by unfold l; fun_prop
  let f : J → boundary T.cylinder.smooth :=
    fun t => ⟨S.left (l t),(S.leftFace _).mpr rfl⟩
  have cf : Continuous f := (S.leftProduct.1.continuous.comp cl).subtype_mk _
  have h0 : z ∈ f ⁻¹' range T.top.incl := by
    refine ⟨a.a (rim p.1),Subtype.ext ?_⟩
    exact (left_center S p.1 (l z).2.property.1).symm
  have : PreconnectedSpace J := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  have all := (T.top.components.preimage cf).eq_univ ⟨z,h0⟩
  let t : J := ⟨p.2.val.2,abs_lt.mp p.2.property.1.2⟩
  obtain ⟨b,hb⟩ := (show t ∈ f ⁻¹' range T.top.incl from all.symm ▸ mem_univ _)
  have e : l t = p := Prod.ext rfl (Subtype.ext (Prod.ext hp.symm rfl))
  refine ⟨b,?_⟩
  exact (congrArg Subtype.val hb).trans (congrArg S.left e)

private theorem left_in_keep (T : Trace a C)
    (p : Rim k q × leftHalf T.step.glue.rounding.radius) (hp : p.2.val.1 = 0)
    (hv : p.2.val.2 ≤ 0) :
    ∃ b : complement a, T.top.map b.val = T.step.glue.rounding.left p := by
  obtain ⟨b,hb⟩ := left_at_top T p hp
  refine ⟨⟨b,?_⟩,hb⟩
  rintro ⟨w,hw,rfl⟩
  let S := T.step.glue.rounding
  rcases hv.eq_or_lt with h|h
  · have e : p.2.val = 0 := Prod.ext hp h
    have hz : (0:Plane) ∈ square S.radius := e ▸ p.2.property.1
    have he : p = (p.1,⟨0,hz,le_rfl⟩) := Prod.ext rfl (Subtype.ext e)
    have eq : w = rim p.1 := by
      apply a.emb.injective
      have m : T.top.map (a.a w) = T.top.map (a.a (rim p.1)) :=
        hb.trans ((congrArg S.left he).trans (left_center S _ hz))
      rw [T.level,T.level] at m
      exact congrArg Prod.fst (T.product.1.1.injective m)
    change ‖w.2.val‖ < 1 at hw
    rw [eq] at hw
    exact hw.ne p.1.2.property
  · apply old_only S p h
    exact ⟨wall w, ((T.step.glue.meet _ _).mpr ⟨w,hb,rfl⟩).symm⟩


theorem kept_plots (T : Trace a C) (p : s → T.cylinder.X) (x : s)
    (hp : ∀ y, ∃ b : complement a, T.top.map b.val = p y) :
    charts T.cylinder.smooth s p x ↔ charts C.W.smooth s (T.step.glue.old ∘ p) x := by
  choose l hl using hp
  let g := fun y => ((l y).val,(1 : unitInterval))
  have e : T.parametrization ∘ g = p :=
    funext fun y => (T.level _).symm.trans (hl y)
  have eq : T.step.glue.old ∘ p = C.outgoing.map ∘ (T.step.endMap.keep ∘ l) :=
    funext fun y => ((T.step.oldEnd (l y)).trans (congrArg _ (hl y))).symm
  rw [eq,← outgoing_plots T,← e]
  refine (T.product.1.2 _ _ _ g x rfl).symm.trans
    (Iff.trans ?_ (T.step.endMap.keepSmooth _ _ _ l x rfl))
  exact and_iff_left (show ambient Subtype.val s (Prod.snd ∘ g) x from
    ⟨univ,isOpen_univ,mem_univ _,fun _ => 1,contDiffOn_const,Filter.EventuallyEq.rfl⟩)

theorem kept_boundary_plots (T : Trace a C)
    (p : s → Rim k q × leftHalf T.step.glue.rounding.radius) (x : s)
    (hp : ∀ y, (p y).2.val.1 = 0) (hv : ∀ y, (p y).2.val.2 ≤ 0) :
    seamPlots k q (leftHalf T.step.glue.rounding.radius) s p x ↔
    seamPlots k q T.step.glue.rounding.domain s
      (fun y => ((p y).1,T.step.glue.rounding.change
        ⟨(p y).2.val,(p y).2.property.1, Or.inl (p y).2.property.2⟩)) x := by
  let S := T.step.glue.rounding
  let l := fun y => ((p y).1,S.change ⟨(p y).2.val,(p y).2.property.1, Or.inl (p y).2.property.2⟩)
  refine (S.leftProduct.2 _ _ _ p x rfl).trans ((kept_plots T _ _ (fun y =>
    left_in_keep T _ (hp y) (hv y))).trans (Iff.trans ?_ (S.product.2 _ _ _ l x rfl).symm))
  exact iff_of_eq (congrArg (fun f => charts C.W.smooth s f x)
    (funext fun y => S.oldChart (p y)))


private theorem slice_plot {A : Set Plane} (z : Rim k q)
    (w : s → ℝ) (x : s) (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g)
    (p : s → A) (hp : ∀ y, (p y).val = slice (w y) (g (w y))) :
    ambient id s w x ↔ seamPlots k q A s (fun y => (z,p y)) x := by
  constructor
  · intro h
    let j := fun t : ℝ => (z.1.val,z.2.val,slice t (g t))
    have hj : ContDiff ℝ ∞ j := by unfold j slice; fun_prop
    have m := Radial.ambient_comp h isOpen_univ (mem_univ _) hj.contDiffOn
    simpa only [seamPlots,ambient,Function.comp_def,hp,j,id] using m
  · intro h
    let j := fun b : V k × V q × Plane => b.2.2.1 - b.2.2.2
    have hj : ContDiff ℝ ∞ j := by unfold j; fun_prop
    have m := Radial.ambient_comp h isOpen_univ (mem_univ _) hj.contDiffOn
    have e (t u : ℝ) : (slice t u).1 - (slice t u).2 = t := by unfold slice; ring
    simpa only [ambient,Function.comp_def,hp,j,id,e] using m

/-- Each closed half of the marked boundary coordinate, including its endpoint,
preserves and reflects smooth plots with arbitrary Euclidean subset domain. -/
theorem boundary_coord_plots (T : Trace a C) (z : Rim k q) (w : s → ℝ) (x : s)
    (hw : ∀ y, |w y| < T.step.glue.rounding.radius)
    (side : (∀ y, w y ≤ 0) ∨ (∀ y, 0 ≤ w y)) :
    ambient id s w x ↔ ambient id s (boundaryCoord T.step.glue.rounding ∘ w) x := by
  let S := T.step.glue.rounding
  let p := fun y => sharp S (w y) (hw y)
  refine Iff.trans ?_ (slice_plot z (boundaryCoord S ∘ w) x S.graph S.smooth
    (fun y => S.change (p y)) (fun y => boundary_image S _ (hw y))).symm
  rcases side with hn|hn
  · have e (y) : (p y).val = (w y,0) := by
      simp only [p,sharp,slice,abs_of_nonpos (hn y)]
      ext <;> ring
    let b : s → quadrant S.radius := fun y =>
      ⟨(p y).val,(p y).property.1,by rw [e]; exact ⟨hn _,le_rfl⟩⟩
    have hb (y) : (b y).val.2 = 0 := congrArg Prod.snd (e y)
    refine Iff.trans (slice_plot z w x id contDiff_id b (fun y => ?_))
      (free_boundary_plots T (fun y => (z,b y)) x hb)
    simp only [b,p,sharp,abs_of_nonpos (hn y),neg_neg,id]
  · have e (y) : (p y).val = (0,-w y) := by
      simp only [p,sharp,slice,abs_of_nonneg (hn y)]
      ext <;> ring
    let b : s → leftHalf S.radius := fun y =>
      ⟨(p y).val,(p y).property.1,by rw [e]⟩
    have hb (y) : (b y).val.1 = 0 := congrArg Prod.fst (e y)
    have hv (y) : (b y).val.2 ≤ 0 := by
      change (p y).val.2 ≤ 0
      rw [e]
      exact neg_nonpos.mpr (hn y)
    refine Iff.trans (slice_plot z w x (fun t => -t) contDiff_id.neg b (fun y => ?_))
      (kept_boundary_plots T (fun y => (z,b y)) x hb hv)
    simp only [b,p,sharp,abs_of_nonneg (hn y)]

open SmoothManifolds Filter
open scoped ContDiff

private theorem ofLinePlots (A : Set ℝ) (f : ℝ → ℝ)
    (h : ∀ (s : Set (Euclidean 1)) (w : s → ℝ) (x : s),
      (∀ y, w y ∈ A) → ambient id s w x → ambient id s (f ∘ w) x) :
    ContDiffOn ℝ ∞ f A := by
  let e : ℝ ≃L[ℝ] Euclidean 1 := ContinuousLinearEquiv.ofFinrankEq
    (by simp [Euclidean,ModelData.Euclidean])
  let s := e.symm ⁻¹' A
  let w : s → ℝ := fun y => e.symm y.val
  let j : A → s := fun y => ⟨e y.val,show e.symm (e y.val) ∈ A by simpa using y.property⟩
  have cj : Continuous j := (e.continuous.comp continuous_subtype_val).subtype_mk _
  intro x hx
  obtain ⟨U,o,m,g,hg,eq⟩ := h s w (j ⟨x,hx⟩) (fun y => y.property)
    ⟨univ,isOpen_univ,mem_univ _,e.symm,e.symm.contDiff.contDiffOn,EventuallyEq.rfl⟩
  have d : ContDiffAt ℝ ∞ (g ∘ e) x :=
    (hg.contDiffAt (o.mem_nhds (show e x ∈ U from m))).comp x e.contDiff.contDiffAt
  refine d.contDiffWithinAt.congr_of_eventuallyEq_of_mem ?_ hx
  rw [nhdsWithin_eq_map_subtype_coe hx]
  apply eventually_map.mpr
  filter_upwards [cj.continuousAt.eventually eq] with y hy
  simpa [w,j] using hy.symm

def boundaryOrder : ℝ ≃o ℝ := (boundary_order R).choose

theorem boundaryOrder_apply (w : ℝ) : boundaryOrder R w = boundaryCoord R w :=
  (boundary_order R).choose_spec w

theorem boundary_regular (T : Trace a C) (z : Rim k q) (A : Set ℝ)
    (hw : ∀ y ∈ A, |y| < T.step.glue.rounding.radius)
    (side : (∀ y ∈ A, y ≤ 0) ∨ (∀ y ∈ A, 0 ≤ y)) :
    let f := boundaryOrder T.step.glue.rounding
    ContDiffOn ℝ ∞ f A ∧ ContDiffOn ℝ ∞ f.symm (f '' A) ∧
      ∀ y ∈ A, UniqueDiffWithinAt ℝ A y → 0 < derivWithin f A y := by
  let f := boundaryOrder T.step.glue.rounding
  have h (s : Set (Euclidean 1)) (w : s → ℝ) (x : s) (m : ∀ y, w y ∈ A) :
      ambient id s w x ↔ ambient id s (f ∘ w) x := by
    rw [show f ∘ w = boundaryCoord T.step.glue.rounding ∘ w from funext fun _ =>
      boundaryOrder_apply _ _]
    exact boundary_coord_plots T z w x (fun y => hw _ (m y))
      (side.imp (fun h y => h _ (m y)) (fun h y => h _ (m y)))
  have d := ofLinePlots A f (fun s w x m => (h s w x m).mp)
  have i : ContDiffOn ℝ ∞ f.symm (f '' A) := by
    apply ofLinePlots
    intro s w x m p
    have sub (y) : f.symm (w y) ∈ A := by
      obtain ⟨t,ht,e⟩ := m y
      rwa [← e,f.symm_apply_apply]
    apply (h s (f.symm ∘ w) x sub).mpr
    simpa only [Function.comp_def,OrderIso.apply_symm_apply] using p
  refine ⟨d,i,?_⟩
  intro y hy u
  have df := (d.differentiableOn (by simp) y hy).hasDerivWithinAt
  have di := (i.differentiableOn (by simp) _ (mem_image_of_mem f hy)).hasDerivWithinAt
  have dh := di.comp y df (mapsTo_image f A)
  rw [show f.symm ∘ f = id from funext f.symm_apply_apply] at dh
  have eq := (dh.derivWithin u).symm.trans (derivWithin_id y A u)
  apply lt_of_le_of_ne (f.monotone.monotoneOn A).derivWithin_nonneg
  intro hz
  change 0 = derivWithin f A y at hz
  rw [← hz,mul_zero] at eq
  exact zero_ne_one eq


/-- The chart contains even the closed support, since the closed square
still fits strictly inside the coordinate patch. -/
theorem closure_zone_bound {x : Y.X} (hx : x ∈ closure R.zone) :
    ∃ (z : Rim k q) (p : angle R.radius), ‖p.val‖ ≤ R.support ∧ R.chart (z,R.change p) = x := by
  let : T2Space Y.X := Y.smooth.topologicalManifold.hausdorff
  let : CompactSpace (HandleData.Sphere k) := Radial.sphereCompact
  let : CompactSpace (HandleData.Sphere q) := Radial.sphereCompact
  let K : Set Plane := Metric.closedBall 0 R.support ∩
    ({p | 0 ≤ p.1} ∪ {p | 0 ≤ p.2})
  have hk : IsCompact K := (isCompact_closedBall _ _).inter_right
    ((isClosed_le continuous_const continuous_fst).union
      (isClosed_le continuous_const continuous_snd))
  have ka : K ⊆ range (Subtype.val : angle R.radius → Plane) := by
    intro p hp
    have m : ‖p‖ ≤ R.support := by
      simpa only [Metric.mem_closedBall,dist_zero_right] using hp.1
    exact ⟨⟨p,(inSquare _ _).mpr (m.trans_lt R.small),hp.2⟩,rfl⟩
  let F := fun x : Rim k q × angle R.radius => R.chart (x.1,R.change x.2)
  have cf : Continuous F := R.product.1.continuous.comp
    (continuous_fst.prodMk (R.change.continuous.comp continuous_snd))
  have hc := (isCompact_univ (X := Rim k q)).prod
    (IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hk ka)
  suffices sub : R.zone ⊆ F '' (univ ×ˢ (Subtype.val ⁻¹' K : Set (angle R.radius))) by
    obtain ⟨⟨z,p⟩,h,hx⟩ := closure_minimal sub (hc.image cf).isClosed hx
    refine ⟨z,p,?_,hx⟩
    simpa only [Metric.mem_closedBall,dist_zero_right] using (show p.val ∈ K from h.2).1
  · rintro _ ⟨⟨z,p⟩,hp,rfl⟩
    refine ⟨(z,R.change.symm p),⟨mem_univ _,?_,(R.change.symm p).property.2⟩,?_⟩
    · rw [Metric.mem_closedBall,dist_zero_right]
      exact ((inSquare _ _).mp hp).le
    · simp [F]
 
theorem closure_zone_subset : closure R.zone ⊆ range R.chart := by
  intro x hx
  obtain ⟨z,p,_,h⟩ := closure_zone_bound R hx
  exact ⟨_,h⟩

/-- Identical coordinates in open product charts detect the germ even
for test plots which leave the product away from the base point. -/
theorem match_products {X : Type*} [TopologicalSpace X] {A : Plots X}
    {j : X → C.W.X} {l : X → D.W.X}
    (hj : openProduct A (charts C.W.smooth) j)
    (hl : openProduct A (charts D.W.smooth) l)
    (e : C.W.X ≃ₜ D.W.X) (he : ∀ z, e (j z) = l z) (z : X) :
    matchesAt (charts C.W.smooth) (charts D.W.smooth) e (j z) := by
  classical
  intro m s f x hx
  have aux (hf : ContinuousAt f x) :
      charts C.W.smooth s f x ↔ charts D.W.smooth s (e ∘ f) x := by
    let : Nonempty X := ⟨z⟩
    let p := Function.invFun j ∘ f
    have ep : j ∘ p =ᶠ[𝓝 x] f := by
      filter_upwards [hf.preimage_mem_nhds (hj.1.isOpen_range.mem_nhds
        (show f x ∈ range j from ⟨z,hx.symm⟩))] with y hy
      exact Function.invFun_eq hy
    have el : l ∘ p =ᶠ[𝓝 x] e ∘ f := by
      filter_upwards [ep] with y hy
      exact (he (p y)).symm.trans (congrArg e hy)
    have h := (hj.2 _ _ _ p x rfl).symm.trans (hl.2 _ _ _ p x rfl)
    exact ⟨fun a => CollarComparison.charts_congr
      (h.mp (CollarComparison.charts_congr a ep.symm)) el,
      fun a => CollarComparison.charts_congr
      (h.mpr (CollarComparison.charts_congr a el.symm)) ep⟩
  exact ⟨fun h => (aux h.1).mp h, fun h =>
    (aux (e.isEmbedding.continuousAt_iff.mpr h.1)).mpr h⟩


private theorem match_domains {A B : Set Plane}
    {j : Rim k q × A → C.W.X} {l : Rim k q × B → D.W.X}
    (hj : openProduct (seamPlots k q A) (charts C.W.smooth) j)
    (hl : openProduct (seamPlots k q B) (charts D.W.smooth) l)
    (e : C.W.X ≃ₜ D.W.X) (hab : A = B)
    (he : ∀ z p t, Subtype.val p = Subtype.val t → e (j (z,p)) = l (z,t)) :
    e ⁻¹' range l ⊆ range j ∧
    ∀ x ∈ range j, matchesAt (charts C.W.smooth) (charts D.W.smooth) e x := by
  subst B
  have h (x : Rim k q × A) := he x.1 x.2 x.2 rfl
  constructor
  · rintro x ⟨y,hy⟩
    exact ⟨y,e.injective ((h y).trans hy)⟩
  · rintro _ ⟨y,rfl⟩
    exact match_products hj hl e h y

/-- Alignment conditions on the two sharp coordinate systems. The
condition on the plane is independent of the tangential rim parameter. -/
structure Aligned (T : Trace a C) (U : Trace a D) : Prop where
  domain : T.step.glue.rounding.domain = U.step.glue.rounding.domain
  unround : ∀ p t, Subtype.val p = Subtype.val t →
    (T.step.glue.rounding.change.symm p).val = (U.step.glue.rounding.change.symm t).val
  left : ∀ z p t, Subtype.val p = Subtype.val t → ∃ x,
    T.step.glue.rounding.left (z,p) = T.parametrization x ∧
    U.step.glue.rounding.left (z,t) = U.parametrization x
  right : ∀ z p t, Subtype.val p = Subtype.val t →
    T.step.glue.rounding.right (z,p) = U.step.glue.rounding.right (z,t)

theorem Aligned.comparison {T : Trace a C} {U : Trace a D} (h : Aligned T U)
    (e : C.W.X ≃ₜ D.W.X)
    (ho : ∀ p, e (T.step.glue.old (T.parametrization p)) =
      U.step.glue.old (U.parametrization p))
    (hb : ∀ z, e (T.step.glue.block z) = U.step.glue.block z) :
    ∃ O : Set C.W.X, IsOpen O ∧
      closure T.step.glue.rounding.zone ∪ (e ⁻¹' closure U.step.glue.rounding.zone) ⊆ O ∧
      ∀ x ∈ O, matchesAt (charts C.W.smooth) (charts D.W.smooth) e x := by
  let A := T.step.glue.rounding
  let B := U.step.glue.rounding
  suffices H : ∀ z (p : A.domain) (t : B.domain), Subtype.val p = Subtype.val t →
      e (A.chart (z,p)) = B.chart (z,t) by
    obtain ⟨sub,m⟩ := match_domains A.product B.product e h.domain H
    exact ⟨range A.chart,A.product.1.isOpen_range,union_subset (closure_zone_subset A)
      ((preimage_mono (closure_zone_subset B)).trans sub),m⟩
  intro z p t eq
  have L : (A.change.symm p).val = (B.change.symm t).val := h.unround p t eq
  let x := A.change.symm p
  let y := B.change.symm t
  change x.val = y.val at L
  by_cases hx : 0 ≤ x.val.1
  · let b : leftHalf A.radius := ⟨x.val,x.property.1,hx⟩
    let c : leftHalf B.radius := ⟨y.val,y.property.1,by rwa [← L]⟩
    obtain ⟨v,hv,gv⟩ := h.left z b c L
    have a1 : T.step.glue.old (A.left (z,b)) = A.chart (z,p) :=
      (A.oldChart (z,b)).trans (congrArg (fun u => A.chart (z,u)) (A.change.apply_symm_apply p))
    have a2 : U.step.glue.old (B.left (z,c)) = B.chart (z,t) :=
      (B.oldChart (z,c)).trans (congrArg (fun u => B.chart (z,u)) (B.change.apply_symm_apply t))
    rw [← a1,← a2]
    exact (congrArg (e ∘ T.step.glue.old) hv).trans
      ((ho v).trans (congrArg U.step.glue.old gv.symm))
  · have hy : ¬ 0 ≤ y.val.1 := by rwa [← L]
    let b : quadrant A.radius := ⟨x.val,x.property.1,(lt_of_not_ge hx).le,x.property.2.resolve_left hx⟩
    let c : quadrant B.radius := ⟨y.val,y.property.1,(lt_of_not_ge hy).le,y.property.2.resolve_left hy⟩
    have a1 : T.step.glue.block (A.right (z,b)) = A.chart (z,p) :=
      (A.blockChart (z,b)).trans (congrArg (fun u => A.chart (z,u)) (A.change.apply_symm_apply p))
    have a2 : U.step.glue.block (B.right (z,c)) = B.chart (z,t) :=
      (B.blockChart (z,c)).trans (congrArg (fun u => B.chart (z,u)) (B.change.apply_symm_apply t))
    rw [← a1,← a2,hb]
    exact congrArg U.step.glue.block (h.right z b c L)


/-- Linear rescaling from the graph of -a up to height δ, extended
by the identity at greater heights. -/
def stretch (δ a b s : ℝ) : ℝ :=
  δ + min (s-δ) 0 * ((δ+b)/(δ+a)) + max (s-δ) 0

private theorem stretch_high {δ s : ℝ} (a b : ℝ) (h : δ ≤ s) :
    stretch δ a b s = s := by
  unfold stretch
  rw [min_eq_right (sub_nonneg.mpr h),max_eq_left (sub_nonneg.mpr h)]
  ring

private theorem stretch_low {δ s : ℝ} (a b : ℝ) (h : s ≤ δ) :
    stretch δ a b s = δ + (s-δ) * ((δ+b)/(δ+a)) := by
  unfold stretch
  rw [min_eq_left (sub_nonpos.mpr h),max_eq_right (sub_nonpos.mpr h),add_zero]

private theorem stretch_bounds {δ a b s : ℝ} (ha : 0 < δ+a) (hb : 0 < δ+b)
    (lo : -a ≤ s) (hi : s ≤ δ) : stretch δ a b s ∈ Icc (-b) δ := by
  rw [stretch_low a b hi]
  have h := div_pos hb ha
  have l := mul_le_mul_of_nonneg_right (sub_le_sub_left lo δ) h.le
  have eq : (δ - -a) * ((δ+b)/(δ+a)) = δ+b := by
    rw [show δ - -a = δ+a by ring,mul_div_cancel₀ _ ha.ne']
  constructor
  · linarith
  · linarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hi) h.le]

private theorem stretch_inv {δ a b s : ℝ} (ha : 0 < δ+a) (hb : 0 < δ+b)
    (lo : -a ≤ s) : stretch δ b a (stretch δ a b s) = s := by
  rcases le_total δ s with h|h
  · rw [stretch_high a b h,stretch_high b a h]
  rw [stretch_low b a (stretch_bounds ha hb lo h).2,stretch_low a b h]
  field_simp
  ring

def region (r : ℝ) (a : ℝ → ℝ) : Set Plane :=
  {p | p ∈ square r ∧ -a (p.1-p.2) ≤ p.1+p.2}

def rescale (δ : ℝ) (a b : ℝ → ℝ) (p : Plane) : Plane :=
  let w := p.1-p.2
  slice w (stretch δ (a w) (b w) (p.1+p.2))

private theorem rescale_map {δ r : ℝ} (hd : 0 < δ) (hr : 2*δ ≤ r)
    {a b : ℝ → ℝ} (ha : ∀ w, |w| ≤ a w ∧ a w ≤ |w| + δ)
    (hb : ∀ w, |w| ≤ b w ∧ b w ≤ |w| + δ)
    (tail : ∀ w, δ ≤ |w| → a w = b w) (p : region r a) :
    rescale δ a b p.val ∈ region r b ∧
    (p.val ∉ square (2*δ) → rescale δ a b p.val = p.val) ∧
    rescale δ b a (rescale δ a b p.val) = p.val := by
  let w := p.val.1-p.val.2
  let s := p.val.1+p.val.2
  have hp : slice w s = p.val := sumDiff.symm_apply_apply p.val
  have lo : -a w ≤ s := p.property.2
  have pa := hd.trans_le (le_add_of_nonneg_right ((abs_nonneg w).trans (ha w).1))
  have pb := hd.trans_le (le_add_of_nonneg_right ((abs_nonneg w).trans (hb w).1))
  let t := stretch δ (a w) (b w) s
  have e1 : (slice w t).1 - (slice w t).2 = w := by unfold slice; ring
  have e2 : (slice w t).1 + (slice w t).2 = t := by unfold slice; ring
  change (slice w t ∈ square r ∧ -b ((slice w t).1 - (slice w t).2) ≤ (slice w t).1 + (slice w t).2) ∧ (_ → slice w t = p.val) ∧
    rescale δ b a (slice w t) = p.val
  unfold rescale
  simp only [e1,e2]
  have inv : stretch δ (b w) (a w) t = s := stretch_inv pa pb lo
  rw [inv,hp]
  have sq : slice w s ∈ square r := hp.symm ▸ p.property.1
  rcases le_total δ |w| with hw|hw
  · have eq : t = s := by
      unfold t stretch
      rw [← tail w hw, div_self pa.ne',mul_one]
      linarith [min_add_max (s-δ) 0]
    rw [eq,← tail w hw]
    exact ⟨⟨sq,lo⟩,fun _ => hp,rfl⟩
  rcases le_total δ s with hs|hs
  · rw [show t = s from stretch_high _ _ hs]
    exact ⟨⟨sq,by linarith [(hb w).1,abs_nonneg w]⟩,fun _ => hp,rfl⟩
  have ht : t ∈ Icc (-b w) δ := stretch_bounds pa pb lo hs
  have small : p.val ∈ square (2*δ) := by
    rw [← hp,squareIff]
    cases le_total 0 s with
    | inl h => rw [abs_of_nonneg h]; linarith
    | inr h => rw [abs_of_nonpos h]; linarith [(ha w).2]
  refine ⟨⟨?_,ht.1⟩,fun h => False.elim (h small),rfl⟩
  rw [squareIff]
  rcases le_total 0 t with h|h
  · rw [abs_of_nonneg h]; linarith [ht.2]
  · rw [abs_of_nonpos h]; linarith [ht.1,(hb w).2]

private theorem rescale_cont {δ : ℝ} (hd : 0 < δ) {a b : ℝ → ℝ}
    (ca : Continuous a) (cb : Continuous b) (ha : ∀ w, |w| ≤ a w) :
    Continuous (rescale δ a b) := by
  have h (x : Plane) : δ + a (x.1-x.2) ≠ 0 :=
    (add_pos_of_pos_of_nonneg hd ((abs_nonneg _).trans (ha _))).ne'
  unfold rescale stretch slice
  fun_prop (disch := intro x; exact (add_pos_of_pos_of_nonneg hd ((abs_nonneg _).trans (ha _))).ne')

/-- A standard change for either sharp product. Its support is controlled
by the chosen profile width alone and it preserves the difference coordinate. -/
theorem thinChange {δ r : ℝ} (hd : 0 < δ) (hr : 2*δ < r) (φ : RoundCompare.Profile δ) :
    ∃ H : angle r ≃ₜ region r φ.f,
      (∀ p, p.val ∉ square (2*δ) → (H p).val = p.val) ∧
      (∀ p, (H p).val.1 - (H p).val.2 = p.val.1 - p.val.2) ∧
      (∀ p, (H p).val = rescale δ abs φ.f p.val) ∧
      (∀ p, (H.symm p).val = rescale δ φ.f abs p.val) := by
  have eq : angle r = region r abs := by
    ext ⟨x,y⟩
    change (_ ∧ (0 ≤ x ∨ 0 ≤ y)) ↔ (_ ∧ -|x-y| ≤ x+y)
    apply and_congr_right
    intro _
    rcases le_total 0 (x-y) with h|h
    · rw [abs_of_nonneg h]; constructor
      · rintro (m|m) <;> linarith
      · intro; left; linarith
    · rw [abs_of_nonpos h]; constructor
      · rintro (m|m) <;> linarith
      · intro; right; linarith
  rw [eq]
  have ha (w : ℝ) : |w| ≤ |w| ∧ |w| ≤ |w| + δ := ⟨le_rfl,by linarith⟩
  have f := rescale_map hd hr.le (a := abs) ha φ.bounds (fun w h => (φ.tail w h).symm)
  have g := rescale_map hd hr.le (b := abs) φ.bounds ha φ.tail
  let H : region r abs ≃ₜ region r φ.f := {
    toFun := fun p => ⟨_,(f p).1⟩
    invFun := fun p => ⟨_,(g p).1⟩
    left_inv := fun p => Subtype.ext (f p).2.2
    right_inv := fun p => Subtype.ext (g p).2.2
    continuous_toFun := ((rescale_cont hd continuous_abs φ.smooth.continuous
      (fun _ => le_rfl)).comp continuous_subtype_val).subtype_mk _
    continuous_invFun := ((rescale_cont hd φ.smooth.continuous continuous_abs
      (fun w => (φ.bounds w).1)).comp continuous_subtype_val).subtype_mk _ }
  refine ⟨H,fun p => (f p).2.1,?_,fun _ => rfl,fun _ => rfl⟩
  intro p
  change (rescale δ abs φ.f p.val).1 - (rescale δ abs φ.f p.val).2 = _
  simp only [rescale,slice]
  ring


/-- Extend conjugation by an open embedding when all nontrivial
orbits are contained in a relatively compact part of the chart. -/
theorem extendChart {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    {j : X → Z} (hj : IsOpenEmbedding j) (f : X ≃ₜ X)
    (K : Set Z) (hk : closure K ⊆ range j)
    (fix : ∀ x, j x ∉ K → f x = x) :
    ∃ F : Z ≃ₜ Z, (∀ x, F (j x) = j (f x)) ∧ ∀ y ∉ K, F y = y := by
  classical
  let g (e : X ≃ₜ X) (z : Z) := if h : z ∈ range j then j (e h.choose) else z
  have onJ (e : X ≃ₜ X) (x : X) : g e (j x) = j (e x) := by
    have h : j x ∈ range j := mem_range_self _
    simp only [g,dite_eq_left h,hj.injective h.choose_spec]
  have off (e : X ≃ₜ X) (z : Z) (hz : z ∉ range j) : g e z = z := dite_eq_right hz
  have outside (e : X ≃ₜ X) (he : ∀ x, j x ∉ K → e x = x) (z : Z) (hz : z ∉ K) :
      g e z = z := by
    by_cases h : z ∈ range j
    · obtain ⟨x,rfl⟩ := h
      rw [onJ,he _ hz]
    exact off _ _ h
  have cont (e : X ≃ₜ X) (he : ∀ x, j x ∉ K → e x = x) : Continuous (g e) := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases h : z ∈ range j
    · obtain ⟨x,rfl⟩ := h
      apply hj.continuousAt_iff.mp
      rw [show g e ∘ j = j ∘ e from funext (onJ e)]
      exact (hj.continuous.comp e.continuous).continuousAt
    · apply continuousAt_id.congr
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds (show z ∈ (closure K)ᶜ
        from fun hz => h (hk hz))] with y hy
      exact (outside e he y (fun m => hy (subset_closure m))).symm
  have inv (e : X ≃ₜ X) (z : Z) : g e.symm (g e z) = z := by
    by_cases h : z ∈ range j
    · obtain ⟨x,rfl⟩ := h
      rw [onJ,onJ,e.symm_apply_apply]
    rw [off _ _ h,off _ _ h]
  exact ⟨⟨⟨g f,g f.symm,inv f,inv f.symm⟩,cont f fix,
    cont f.symm (fun x h => f.symm_apply_eq.mpr (fix x h).symm)⟩,onJ f,outside f fix⟩

/-- Change both summand embeddings by the same homeomorphism of the body. -/
def movePushout (P : Pushout W Y i) (F : Y.X ≃ₜ Y.X) : Pushout W Y i where
  old := F ∘ P.old
  block := F ∘ P.block
  oldEmb := F.isEmbedding.comp P.oldEmb
  blockEmb := F.isEmbedding.comp P.blockEmb
  meet := fun x p => F.injective.eq_iff.trans (P.meet x p)
  quotientMap := by
    rw [show Sum.elim (F ∘ P.old) (F ∘ P.block) = F ∘ Sum.elim P.old P.block by
      funext x; cases x <;> rfl]
    exact F.isQuotientMap.comp P.quotientMap

theorem moveChange (J : angle R.radius ≃ₜ R.domain)
    (fixed : ∀ p, p.val ∉ square R.support → (J p).val = p.val) :
    ∃ F : Y.X ≃ₜ Y.X,
      (∀ z p, F (R.chart (z,R.change p)) = R.chart (z,J p)) ∧
      ∀ y ∉ R.zone, F y = y := by
  let f := (Homeomorph.refl (Rim k q)).prodCongr (R.change.symm.trans J)
  have h (x : Rim k q × R.domain) (hx : R.chart x ∉ R.zone) : f x = x := by
    have out : (R.change.symm x.2).val ∉ square R.support := fun m => hx ⟨x,m,rfl⟩
    refine Prod.ext rfl ?_
    apply Subtype.ext
    exact (fixed _ out).trans ((R.fixed _ out).symm.trans
      (congrArg Subtype.val (R.change.apply_symm_apply x.2)))
  obtain ⟨F,H,off⟩ := extendChart R.product.1 f R.zone (closure_zone_subset R) h
  refine ⟨F,fun z p => (H _).trans (congrArg R.chart (Prod.ext rfl ?_)),off⟩
  exact congrArg J (R.change.symm_apply_apply p)

def reround (J : angle R.radius ≃ₜ R.domain) (b : ℝ) (hb : 0 < b) (br : b < R.radius)
    (fixed : ∀ p, p.val ∉ square b → (J p).val = p.val) (F : Y.X ≃ₜ Y.X)
    (onChart : ∀ z p, F (R.chart (z,R.change p)) = R.chart (z,J p)) :
    HandleData.Rounding (movePushout P F) where
  radius := R.radius
  support := b
  pos := hb
  small := br
  graph := R.graph
  smooth := R.smooth
  domain := R.domain
  shape := R.shape
  change := J
  fixed := fixed
  chart := R.chart
  product := R.product
  left := R.left
  right := R.right
  leftProduct := R.leftProduct
  rightProduct := R.rightProduct
  leftFace := R.leftFace
  rightWall := R.rightWall
  rightFree := R.rightFree
  center := R.center
  oldChart := fun p => (congrArg F (R.oldChart p)).trans (onChart _ _)
  blockChart := fun p => (congrArg F (R.blockChart p)).trans (onChart _ _)

/-- Normalize the topological change, retaining the sharp charts,
and bound the new support independently of the original support. -/
theorem thinRounding {δ : ℝ} (φ : RoundCompare.Profile δ) (hd : 0 < δ)
    (hs : 2*δ ≤ R.support) (hg : R.graph = fun w => -φ.f w) :
    ∃ (F : Y.X ≃ₜ Y.X) (S : HandleData.Rounding (movePushout P F)),
      (∀ y ∉ R.zone, F y = y) ∧ S.support = 2*δ ∧ S.radius = R.radius ∧
      S.domain = R.domain ∧ S.graph = R.graph ∧
      (∀ p, (S.change p).val.1 - (S.change p).val.2 = p.val.1 - p.val.2) ∧
      (∀ z (p : leftHalf R.radius) (t : leftHalf S.radius),
        p.val = t.val → R.left (z,p) = S.left (z,t)) ∧
      (∀ z (p : quadrant R.radius) (t : quadrant S.radius),
        p.val = t.val → R.right (z,p) = S.right (z,t)) ∧
      ∀ z (p : R.domain) (t : S.domain), p.val = t.val → R.chart (z,p) = S.chart (z,t) := by
  have hr := hs.trans_lt R.small
  obtain ⟨H,hf,hw,_⟩ := thinChange hd hr φ
  have he : region R.radius φ.f = R.domain := by rw [R.shape,hg]; rfl
  let J := H.trans (Homeomorph.setCongr he)
  have hj (p : angle R.radius) (h : p.val ∉ square (2*δ)) : (J p).val = p.val := hf p h
  obtain ⟨F,onC,off⟩ := moveChange R J (fun p hp => hj p (fun h =>
    hp ((inSquare _ _).mpr (((inSquare _ _).mp h).trans_le hs))))
  refine ⟨F,reround R J _ (by positivity) hr hj F onC,off,rfl,rfl,rfl,rfl,hw,?_,?_,?_⟩
  · exact fun z _ _ e => congrArg (fun x => R.left (z,x)) (Subtype.ext e)
  · exact fun z _ _ e => congrArg (fun x => R.right (z,x)) (Subtype.ext e)
  · exact fun z _ _ e => congrArg (fun x => R.chart (z,x)) (Subtype.ext e)


private theorem ambient_congr {X : Type*} {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {j : X → E} {x : s} {f g : s → X} (h : ambient j s f x)
    (e : j ∘ f =ᶠ[𝓝 x] j ∘ g) : ambient j s g x := by
  obtain ⟨U,o,m,F,d,l⟩ := h
  exact ⟨U,o,m,F,d,l.trans e⟩

private theorem seam_germ {X : Type*} [TopologicalSpace X] {A : Plots X}
    {B : Set Plane} {l : Rim k q × B → X} {j : X → Y.X}
    (hl : openProduct (seamPlots k q B) A l) (hj : IsEmbedding j)
    (localA : ∀ {m} {s : Set (Euclidean m)} {f g : s → X} {x : s},
      A s f x → f =ᶠ[𝓝 x] g → A s g x)
    (contA : ∀ {m} {s : Set (Euclidean m)} {f : s → X} {x : s},
      A s f x → ContinuousAt f x)
    (c : B → R.domain) (hc : ∀ p, j (l p) = R.chart (p.1,c p.2))
    (p : Rim k q × B) (fixed : ∀ᶠ t in 𝓝 p, (c t.2).val = t.2.val) :
    matchesAt A (charts Y.smooth) j (l p) := by
  classical
  intro m s f x hx
  by_cases h : ContinuousAt f x
  · let : Nonempty (Rim k q × B) := ⟨p⟩
    let q := Function.invFun l ∘ f
    have eq : l ∘ q =ᶠ[𝓝 x] f := by
      filter_upwards [h.preimage_mem_nhds (hl.1.isOpen_range.mem_nhds
        (show f x ∈ range l from ⟨p,hx.symm⟩))] with y hy
      exact Function.invFun_eq hy
    have tq : Tendsto q (𝓝 x) (𝓝 p) := hl.1.isEmbedding.tendsto_nhds_iff.mpr
      ((show Tendsto f (𝓝 x) (𝓝 (l p)) by rw [← hx]; exact h).congr' eq.symm)
    let u := fun y => ((q y).1,c (q y).2)
    have ep : (fun y => ((q y).1.1.val,(q y).1.2.val,(q y).2.val)) =ᶠ[𝓝 x]
        (fun y => ((u y).1.1.val,(u y).1.2.val,(u y).2.val)) := by
      filter_upwards [tq.eventually fixed] with y hy
      exact congrArg (fun z => ((q y).1.1.val,(q y).1.2.val,z)) hy.symm
    have eu : R.chart ∘ u =ᶠ[𝓝 x] j ∘ f := by
      filter_upwards [eq] with y hy
      exact (hc (q y)).symm.trans (congrArg j hy)
    have a := hl.2 _ m s q x rfl
    have b := R.product.2 _ m s u x rfl
    constructor
    · intro h'
      apply CollarComparison.charts_congr _ eu
      apply b.mp
      obtain ⟨V,o,r,F,d,e⟩ := a.mpr (localA h' eq.symm)
      exact ⟨V,o,r,F,d,e.trans ep⟩
    · intro h'
      apply localA _ eq
      apply a.mp
      obtain ⟨V,o,r,F,d,e⟩ := b.mpr (CollarComparison.charts_congr h' eu.symm)
      exact ⟨V,o,r,F,d,e.trans ep.symm⟩
  exact iff_of_false (fun a => h (contA a)) (fun b => h (hj.continuousAt_iff.mpr b.1))


theorem old_in_chart (x : W.X) (hx : P.old x ∈ range R.chart) : x ∈ range R.left := by
  obtain ⟨⟨z,t⟩,ht⟩ := hx
  let p := R.change.symm t
  have e : R.chart (z,R.change p) = P.old x := by simpa [p] using ht
  by_cases h : 0 ≤ p.val.1
  · exact ⟨(z,⟨p.val,p.property.1,h⟩),P.oldEmb.injective ((R.oldChart _).trans e)⟩
  let b : Rim k q × quadrant R.radius :=
    (z,⟨p.val,p.property.1,(lt_of_not_ge h).le,p.property.2.resolve_left h⟩)
  obtain ⟨w,_,hw⟩ := (P.meet _ _).mp (e.symm.trans (R.blockChart b).symm)
  exact False.elim (h ((R.rightWall b).mp ⟨w,hw⟩).ge)

theorem block_in_chart (foot : framed W i) (x : Handle k q)
    (hx : P.block x ∈ range R.chart) : x ∈ range R.right := by
  obtain ⟨⟨z,t⟩,ht⟩ := hx
  let p := R.change.symm t
  have e : R.chart (z,R.change p) = P.block x := by simpa [p] using ht
  have aux (h : 0 ≤ p.val.1) : p.val.1 = 0 ∧ 0 ≤ p.val.2 := by
    let b : Rim k q × leftHalf R.radius := (z,⟨p.val,p.property.1,h⟩)
    have m : P.old (R.left b) = P.block x := (R.oldChart _).trans e
    obtain ⟨w,hw,_⟩ := (P.meet _ _).mp m
    exact ⟨(R.leftFace b).mp (foot.2.1 ⟨w,hw⟩),
      le_of_not_gt (fun ht => old_only R b ht ⟨x,m.symm⟩)⟩
  have h : p.val.1 ≤ 0 ∧ 0 ≤ p.val.2 := by
    rcases le_or_gt 0 p.val.1 with h|h
    · exact ⟨(aux h).1.le,(aux h).2⟩
    exact ⟨h.le,p.property.2.resolve_left h.not_ge⟩
  exact ⟨(z,⟨p.val,p.property.1,h⟩),P.blockEmb.injective ((R.blockChart _).trans e)⟩

def innerZone (b : ℝ) : Set Y.X := R.chart '' {p | (R.change.symm p.2).val ∈ square b}

private theorem outside_norm {b : ℝ} {p : angle R.radius} {z : Rim k q}
    (h : R.chart (z,R.change p) ∉ innerZone R b) : b ≤ ‖p.val‖ := by
  apply le_of_not_gt
  intro ht
  apply h
  refine ⟨(z,R.change p),?_,rfl⟩
  simpa only [mem_ofPred_eq,Homeomorph.symm_apply_apply] using (inSquare _ _).mpr ht

theorem old_germ {b t : ℝ} (hbt : b < t)
    (fixed : ∀ p : angle R.radius, p.val ∉ square b → (R.change p).val = p.val)
    (x : W.X) (hx : P.old x ∈ range R.chart) (ht : P.old x ∉ innerZone R t) :
    matchesAt (charts W.smooth) (charts Y.smooth) P.old x := by
  obtain ⟨p,rfl⟩ := old_in_chart R x hx
  rw [R.oldChart] at ht
  have hp : b < ‖p.2.val‖ := hbt.trans_le (outside_norm R ht)
  let c : leftHalf R.radius → R.domain := fun y =>
    R.change ⟨y.val,y.property.1,Or.inl y.property.2⟩
  refine seam_germ R R.leftProduct P.oldEmb
    (fun h e => CollarComparison.charts_congr h e) (fun h => h.1) c R.oldChart p ?_
  filter_upwards [(isOpen_lt (continuous_const (y := b))
    (show Continuous (fun y : Rim k q × leftHalf R.radius => ‖y.2.val‖) from (continuous_subtype_val.comp continuous_snd).norm)).mem_nhds hp] with y hy
  exact fixed _ (fun m => (show b < ‖y.2.val‖ from hy).not_ge ((inSquare _ _).mp m).le)

theorem block_germ {b t : ℝ} (hbt : b < t)
    (fixed : ∀ p : angle R.radius, p.val ∉ square b → (R.change p).val = p.val)
    (foot : framed W i) (x : Handle k q) (hx : P.block x ∈ range R.chart)
    (ht : P.block x ∉ innerZone R t) :
    matchesAt (handlePlots k q) (charts Y.smooth) P.block x := by
  obtain ⟨p,rfl⟩ := block_in_chart R foot x hx
  rw [R.blockChart] at ht
  have hp : b < ‖p.2.val‖ := hbt.trans_le (outside_norm R ht)
  let c : quadrant R.radius → R.domain := fun y =>
    R.change ⟨y.val,y.property.1,Or.inr y.property.2.2⟩
  refine seam_germ R R.rightProduct P.blockEmb ?_ ?_ c R.blockChart p ?_
  · intro m s f g x h e
    exact ambient_congr h (e.fun_comp _)
  · intro m s f x h
    obtain ⟨U,o,r,F,d,e⟩ := h
    apply (IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal).continuousAt_iff.mpr
    exact ((d.continuousOn.continuousAt (o.mem_nhds r)).comp
      continuous_subtype_val.continuousAt).congr e
  · filter_upwards [(isOpen_lt (continuous_const (y := b))
      (show Continuous (fun y : Rim k q × quadrant R.radius => ‖y.2.val‖) from (continuous_subtype_val.comp continuous_snd).norm)).mem_nhds hp] with y hy
    exact fixed _ (fun m => (show b < ‖y.2.val‖ from hy).not_ge ((inSquare _ _).mp m).le)


/-- A change which is locally the identity at a wall point preserves
its signed patch, after restricting both base and height. -/
theorem movePatch {z : Wall k q} (h : signedPatch P z) (F : Y.X ≃ₜ Y.X)
    (hf : F =ᶠ[𝓝 (P.old (i z))] id) : signedPatch (movePushout P F) z := by
  obtain ⟨U,r,o,hz,hr,sub,j,l,g,hj,hl,hg,base,eq⟩ := h
  let x : U := ⟨z,hz⟩
  let t : Ioo (-r) r := ⟨0,neg_lt_zero.mpr hr,hr⟩
  let p : U × Ico (0:ℝ) r := (x,⟨0,le_rfl,hr⟩)
  have e : j (x,t) = P.old (i z) :=
    (eq p t rfl).1.trans (congrArg P.old (base p rfl).1)
  rw [← e] at hf
  have m : {y | F (j y) = j y} ∈ 𝓝 (x,t) := hj.1.continuous.continuousAt.eventually hf
  obtain ⟨A,B,oa,xa,ob,tb,small⟩ := mem_nhds_prod_iff'.mp m
  let V := Subtype.val '' A
  have vo : IsOpen V := o.isOpenMap_subtype_val A oa
  have vu : V ⊆ U := by rintro _ ⟨a,_,rfl⟩; exact a.property
  have bo : IsOpen (Subtype.val '' B) := isOpen_Ioo.isOpenMap_subtype_val B ob
  obtain ⟨b,hb,bs⟩ := Metric.mem_nhds_iff.mp (bo.mem_nhds
    (show (0:ℝ) ∈ Subtype.val '' B from ⟨t,tb,rfl⟩))
  let d := min r b
  have hd := lt_min hr hb
  have dr : d ≤ r := min_le_left _ _
  have isub : Ioo (-d) d ⊆ Ioo (-r) r :=
    Ioo_subset_Ioo (neg_le_neg dr) dr
  have csub : Ico (0:ℝ) d ⊆ Ico 0 r := Ico_subset_Ico_right dr
  let a := inclusion vu
  let v := inclusion isub
  let w := inclusion csub
  have ha : IsOpenEmbedding a := IsOpenEmbedding.inclusion vu (vo.preimage continuous_subtype_val)
  have hv : IsOpenEmbedding v := IsOpenEmbedding.inclusion isub
    (isOpen_Ioo.preimage continuous_subtype_val)
  have hw : IsOpenEmbedding w := by
    apply IsOpenEmbedding.inclusion
    rw [show (Subtype.val : Ico (0:ℝ) r → ℝ) ⁻¹' Ico 0 d = {x | x.val < d} by ext y; exact and_iff_right y.property.1]
    exact (show IsOpen {x : Ico (0:ℝ) r | x.val < d} from
      isOpen_lt continuous_subtype_val continuous_const)
  have fix (y : Band V d) : F (j (a y.1,v y.2)) = j (a y.1,v y.2) := by
    refine small (show (a y.1,v y.2) ∈ A ×ˢ B from ?_)
    constructor
    · obtain ⟨z,hz,he⟩ := y.1.property
      exact (show z = a y.1 from Subtype.ext he) ▸ hz
    · have h : y.2.val ∈ Metric.ball (0:ℝ) b := by
        rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs]
        exact (abs_lt.mpr y.2.property).trans_le (min_le_right _ _)
      obtain ⟨z,hz,he⟩ := bs h
      exact (show z = v y.2 from Subtype.ext he) ▸ hz
  refine ⟨V,d,vo,⟨x,xa,rfl⟩,hd,vu.trans sub,j ∘ Prod.map a v,l ∘ Prod.map a w,
    g ∘ Prod.map a w,⟨hj.1.comp (ha.prodMap hv),?_⟩,⟨hl.1.comp (ha.prodMap hw),?_⟩,
    ⟨hg.1.comp (ha.prodMap hw),?_⟩,fun p e => base (Prod.map a w p) e,?_⟩
  · intro z n s f y _
    exact hj.2 _ n s (Prod.map a v ∘ f) y rfl
  · intro z n s f y _
    exact hl.2 _ n s (Prod.map a w ∘ f) y rfl
  · intro z n s f y _
    exact hg.2 _ n s (Prod.map a w ∘ f) y rfl
  · intro p t e
    have m := eq (Prod.map a w p) (v t) e
    exact ⟨(fix (p.1,t)).symm.trans (congrArg F m.1),
      fun s es => (fix (p.1,s)).symm.trans (congrArg F (m.2 (v s) es))⟩


private theorem wall_emb : IsEmbedding (@wall k q) := by
  apply (IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal).of_comp_iff.mp
  exact IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal

private theorem wall_inj : Function.Injective (@wall k q) := wall_emb.injective

def wallBase (b : ℝ) : Set (Wall k q) :=
  wall ⁻¹' (R.right '' {p | b < p.2.val.2})

def wallCoord (b : ℝ) (x : wallBase R b) : Rim k q × quadrant R.radius :=
  x.property.choose

theorem wallCoord_spec (b : ℝ) (x : wallBase R b) :
    b < (wallCoord R b x).2.val.2 ∧ R.right (wallCoord R b x) = wall x.val :=
  x.property.choose_spec

theorem wallCoord_zero (b : ℝ) (x : wallBase R b) : (wallCoord R b x).2.val.1 = 0 :=
  (R.rightWall _).mp ⟨_,(wallCoord_spec R b x).2.symm⟩

theorem wallCoord_embedding (b : ℝ) : IsEmbedding (wallCoord R b) := by
  apply R.rightProduct.1.isEmbedding.of_comp_iff.mp
  rw [show R.right ∘ wallCoord R b = wall ∘ Subtype.val from funext fun x =>
    (wallCoord_spec R b x).2]
  exact wall_emb.comp IsEmbedding.subtypeVal

theorem wallBase_open (b : ℝ) : IsOpen (wallBase R b) :=
  (R.rightProduct.1.isOpenMap _ (isOpen_lt continuous_const
    (continuous_subtype_val.comp continuous_snd).snd)).preimage wall_emb.continuous

theorem wallCoord_surj {b : ℝ} (z : Rim k q) (v : ℝ)
    (h : b < v) (hv : 0 ≤ v) (hr : v < R.radius) :
    ∃ x : wallBase R b, (wallCoord R b x).1 = z ∧ (wallCoord R b x).2.val.2 = v := by
  let p : Rim k q × quadrant R.radius :=
    (z,⟨(0,v),⟨by simpa using R.pos.trans R.small,by simpa [abs_of_nonneg hv] using hr⟩,
      le_rfl,hv⟩)
  obtain ⟨w,hw⟩ := (R.rightWall p).mpr rfl
  let x : wallBase R b := ⟨w,p,h,hw.symm⟩
  have he : wallCoord R b x = p :=
    R.rightProduct.1.injective ((wallCoord_spec R b x).2.trans hw)
  exact ⟨x,by rw [he],by rw [he]⟩

private theorem ambient_pair {E G X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (l : X → E) (j : X → G) (f : s → X) (x : s) :
    ambient (fun p => (l p,j p)) s f x ↔ ambient l s f x ∧ ambient j s f x := by
  constructor
  · intro h
    exact ⟨Radial.ambient_comp h isOpen_univ (mem_univ _) contDiff_fst.contDiffOn,
      Radial.ambient_comp h isOpen_univ (mem_univ _) contDiff_snd.contDiffOn⟩
  · rintro ⟨⟨U,o,m,F,d,e⟩,⟨V,a,n,G',c,h⟩⟩
    refine ⟨U ∩ V,o.inter a,⟨m,n⟩,fun y => (F y,G' y),
      (d.mono inter_subset_left).prodMk (c.mono inter_subset_right),?_⟩
    filter_upwards [e,h] with y ey hy
    exact Prod.ext ey hy

def bandPoint {b : ℝ} {I : Set ℝ} {A : Set Plane} (σ : ℝ)
    (inside : ∀ x : wallBase R b, ∀ t : I, (σ*t.val,(wallCoord R b x).2.val.2) ∈ A)
    (p : wallBase R b × I) : Rim k q × A :=
  ((wallCoord R b p.1).1,⟨_,inside p.1 p.2⟩)

theorem bandPoint_open {b : ℝ} (hb : 0 < b) {I : Set ℝ} {A : Set Plane} (σ : ℝ)
    (hσ : σ * σ = 1)
    (inside : ∀ x : wallBase R b, ∀ t : I, (σ*t.val,(wallCoord R b x).2.val.2) ∈ A)
    (cover : ∀ p : A, b < p.val.2 → p.val.2 < R.radius ∧ σ*p.val.1 ∈ I) :
    IsOpenEmbedding (bandPoint R σ inside) := by
  let f := bandPoint R σ inside
  let read := fun p : Rim k q × A => ((p.1,((0:ℝ),p.2.val.2)),σ*p.2.val.1)
  let j : Rim k q × quadrant R.radius → Rim k q × Plane := Prod.map id Subtype.val
  have ej : IsEmbedding j := IsEmbedding.id.prodMap IsEmbedding.subtypeVal
  have e : read ∘ f = Prod.map (j ∘ wallCoord R b) Subtype.val := by
    funext p
    refine Prod.ext (Prod.ext rfl (Prod.ext (wallCoord_zero R b p.1).symm rfl)) ?_
    change σ * (σ * p.2.val) = p.2.val
    rw [← mul_assoc,hσ,one_mul]
  have cc := (wallCoord_embedding R b).continuous
  have cf : Continuous f := by
    unfold f bandPoint
    fun_prop
  have ef : IsEmbedding f := by
    refine IsEmbedding.of_comp cf (show Continuous read by unfold read; fun_prop) ?_
    rw [e]
    exact (ej.comp (wallCoord_embedding R b)).prodMap IsEmbedding.subtypeVal
  have range_eq : range f = {p | b < p.2.val.2} := by
    ext p
    constructor
    · rintro ⟨x,rfl⟩
      exact (wallCoord_spec R b x.1).1
    · intro hp
      obtain ⟨hr,hi⟩ := cover p.2 hp
      obtain ⟨x,hz,hv⟩ := wallCoord_surj R p.1 p.2.val.2 hp (hb.trans hp).le hr
      refine ⟨(x,⟨_,hi⟩),Prod.ext hz (Subtype.ext (Prod.ext ?_ hv))⟩
      change σ * (σ * p.2.val.1) = p.2.val.1
      rw [← mul_assoc,hσ,one_mul]
  refine ⟨ef,?_⟩
  change IsOpen (range f)
  rw [range_eq]
  exact isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd).snd


theorem bandPoint_plots {b : ℝ} {I : Set ℝ} {A : Set Plane} (σ : ℝ)
    (hσ : σ * σ = 1)
    (inside : ∀ x : wallBase R b, ∀ t : I, (σ*t.val,(wallCoord R b x).2.val.2) ∈ A)
    (p : s → wallBase R b × I) (x : s) :
    ambient (fun y => (y.1.val.1.val,y.1.val.2.val,y.2.val)) s p x ↔
      seamPlots k q A s (bandPoint R σ inside ∘ p) x := by
  let u := wallCoord R b ∘ Prod.fst ∘ p
  have e : R.right ∘ u = fun y => wall (p y).1.val :=
    funext fun y => (wallCoord_spec R b _).2
  have m := R.rightProduct.2 _ _ _ u x rfl
  rw [e] at m
  have h0 : ambient (fun z : Rim k q × quadrant R.radius => z.2.val.1) s u x := by
    refine ⟨univ,isOpen_univ,mem_univ _,fun _ => 0,contDiffOn_const,?_⟩
    exact Eventually.of_forall fun y => (wallCoord_zero R b _).symm
  have l : ambient (fun y => (p y).2.val) s id x ↔
      ambient (fun y => σ * (p y).2.val) s id x := by
    have h : ContDiff ℝ ∞ (fun t : ℝ => σ*t) := contDiff_const.mul contDiff_id
    constructor
    · exact fun a => Radial.ambient_comp a isOpen_univ (mem_univ _) h.contDiffOn
    · intro a
      have r := Radial.ambient_comp a isOpen_univ (mem_univ _) h.contDiffOn
      simpa only [Function.comp_def,← mul_assoc,hσ,one_mul] using r
  simp only [seamPlots,handlePlots,ambient_pair] at m ⊢
  exact ⟨fun a => by
    obtain ⟨r,t,_,v⟩ := m.mpr ⟨a.1,a.2.1⟩
    exact ⟨r,t,l.mp a.2.2,v⟩,
    fun a => by
      obtain ⟨r,t⟩ := m.mp ⟨a.1,a.2.1,h0,a.2.2.2⟩
      exact ⟨r,t,l.mpr a.2.2.1⟩⟩

theorem wall_patch {b : ℝ} (hb : 0 < b)
    (fixed : ∀ p : angle R.radius, p.val ∉ square b → (R.change p).val = p.val)
    {z : Wall k q} (hz : z ∈ wallBase R b) : signedPatch P z := by
  let U := wallBase R b
  let r := R.radius
  have hr : 0 < r := R.pos.trans R.small
  have vpos (x : U) : 0 < (wallCoord R b x).2.val.2 :=
    hb.trans (wallCoord_spec R b x).1
  have sub : U ⊆ {p | ‖p.2.val‖ < 1} := by
    intro p hp
    let x : U := ⟨p,hp⟩
    apply lt_of_le_of_ne p.2.property
    intro h
    apply (vpos x).ne'
    exact (R.rightFree _).mp (by rw [(wallCoord_spec R b x).2]; exact h)
  have a (x : U) (t : Ioo (-r) r) : (1*t.val,(wallCoord R b x).2.val.2) ∈ angle r := by
    rw [one_mul]
    exact ⟨⟨abs_lt.mpr t.property,(wallCoord R b x).2.property.1.2⟩,Or.inr (vpos x).le⟩
  have l (x : U) (t : Ico (0:ℝ) r) : (1*t.val,(wallCoord R b x).2.val.2) ∈ leftHalf r := by
    rw [one_mul]
    exact ⟨⟨by simpa [abs_of_nonneg t.property.1] using t.property.2,
      (wallCoord R b x).2.property.1.2⟩,t.property.1⟩
  have g (x : U) (t : Ico (0:ℝ) r) : (-1*t.val,(wallCoord R b x).2.val.2) ∈ quadrant r := by
    rw [neg_one_mul]
    exact ⟨⟨by simpa [abs_of_nonneg t.property.1] using t.property.2,
      (wallCoord R b x).2.property.1.2⟩,neg_nonpos.mpr t.property.1,(vpos x).le⟩
  let A := bandPoint R 1 a
  let L := bandPoint R 1 l
  let G := bandPoint R (-1) g
  let J := (Homeomorph.refl (Rim k q)).prodCongr R.change
  have oa : IsOpenEmbedding A := by
    apply bandPoint_open R hb _ (one_mul _) a
    intro p _
    rw [one_mul]
    exact ⟨(abs_lt.mp p.property.1.2).2,abs_lt.mp p.property.1.1⟩
  have ol : IsOpenEmbedding L := by
    apply bandPoint_open R hb _ (one_mul _) l
    intro p _
    rw [one_mul]
    exact ⟨(abs_lt.mp p.property.1.2).2,p.property.2,(abs_lt.mp p.property.1.1).2⟩
  have og : IsOpenEmbedding G := by
    apply bandPoint_open R hb _ (by norm_num) g
    intro p _
    rw [neg_one_mul]
    exact ⟨(abs_lt.mp p.property.1.2).2,neg_nonneg.mpr p.property.2.1,
      neg_lt.mp (abs_lt.mp p.property.1.1).1⟩
  refine ⟨U,r,wallBase_open R b,hz,hr,sub,R.chart ∘ J ∘ A,R.left ∘ L,R.right ∘ G,
    ⟨R.product.1.comp (J.isOpenEmbedding.comp oa),?_⟩,
    ⟨R.leftProduct.1.comp ol,?_⟩,⟨R.rightProduct.1.comp og,?_⟩,?_,?_⟩
  · intro _ m s p x _
    refine (bandPoint_plots R 1 (one_mul _) a p x).trans (Iff.trans ?_
      (R.product.2 _ m s (J ∘ A ∘ p) x rfl))
    have e (y : s) : (R.change (A (p y)).2).val = (A (p y)).2.val := by
      apply fixed
      intro h
      exact (wallCoord_spec R b (p y).1).1.not_ge ((le_abs_self _).trans h.2.le)
    have e' (y : s) : (J (A (p y))).2.val = (A (p y)).2.val := e y
    simp only [seamPlots,ambient,Function.comp_def,e']
    rfl
  · intro _ m s p x _
    exact (bandPoint_plots R 1 (one_mul _) l p x).trans (R.leftProduct.2 _ m s (L ∘ p) x rfl)
  · intro _ m s p x _
    exact (bandPoint_plots R (-1) (by norm_num) g p x).trans (R.rightProduct.2 _ m s (G ∘ p) x rfl)
  · intro p hp
    have eg : G p = wallCoord R b p.1 := by
      refine Prod.ext rfl (Subtype.ext (Prod.ext ?_ rfl))
      change -1*p.2.val = _
      rw [hp,mul_zero,wallCoord_zero]
    have hg : R.right (G p) = wall p.1.val := eg ▸ (wallCoord_spec R b p.1).2
    refine ⟨P.oldEmb.injective ?_,hg⟩
    change P.old (R.left (L p)) = _
    rw [R.oldChart,(P.meet _ _).mpr (show ∃ w, i w = i p.1.val ∧ wall w = R.right (G p)
      from ⟨_,rfl,hg.symm⟩),R.blockChart]
    apply congrArg R.chart
    refine Prod.ext rfl (congrArg R.change (Subtype.ext (Prod.ext ?_ rfl)))
    change 1*p.2.val = -1*p.2.val
    rw [hp,mul_zero,mul_zero]
  · intro p t e
    constructor
    · change R.chart (J (A (p.1,t))) = P.old (R.left (L p))
      rw [R.oldChart]
      exact congrArg R.chart (Prod.ext rfl (congrArg R.change
        (Subtype.ext (Prod.ext (congrArg (1 * ·) e.symm) rfl))))
    · intro u h
      change R.chart (J (A (p.1,u))) = P.block (R.right (G p))
      rw [R.blockChart]
      apply congrArg R.chart
      refine Prod.ext rfl (congrArg R.change (Subtype.ext (Prod.ext ?_ rfl)))
      change 1*u.val = -1*p.2.val
      rw [e,h,one_mul,neg_one_mul]

theorem wall_germ {b t : ℝ} (hb : 0 < b) (hbt : b < t)
    (fixed : ∀ p : angle R.radius, p.val ∉ square b → (R.change p).val = p.val)
    (foot : framed W i) (z : Wall k q) (hx : P.old (i z) ∈ range R.chart)
    (ht : P.old (i z) ∉ innerZone R t) : signedPatch P z := by
  have e := (P.meet (i z) (wall z)).mpr ⟨z,rfl,rfl⟩
  rw [e] at hx ht
  obtain ⟨p,hp⟩ := block_in_chart R foot _ hx
  rw [← hp,R.blockChart] at ht
  have low : b < ‖p.2.val‖ := hbt.trans_le (outside_norm R ht)
  have zero := (R.rightWall p).mp ⟨z,hp.symm⟩
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,zero,abs_zero,
    abs_of_nonneg p.2.property.2.2,max_eq_right p.2.property.2.2] at low
  exact wall_patch R hb fixed ⟨p,low,hp⟩

private theorem unchanged {X : Type*} {A : Plots X} (j : X → Y.X) (F : Y.X ≃ₜ Y.X)
    (x : X) (h : matchesAt A (charts Y.smooth) j x)
    (off : F =ᶠ[𝓝 (j x)] id) : matchesAt A (charts Y.smooth) (F ∘ j) x := by
  intro n s f y e
  refine (h n s f y e).trans ?_
  have eq (c : ContinuousAt (j ∘ f) y) : F ∘ j ∘ f =ᶠ[𝓝 y] j ∘ f := by
    rw [← e] at off
    exact c.eventually off
  exact ⟨fun a => CollarComparison.charts_congr a (eq a.1).symm,
    fun a => CollarComparison.charts_congr a (eq (F.isEmbedding.continuousAt_iff.mpr a.1))⟩

private theorem off_chart (F : Y.X ≃ₜ Y.X) (off : ∀ y ∉ R.zone, F y = y)
    {x : Y.X} (hx : F x ∉ range R.chart) :
    x ∉ R.zone ∧ F =ᶠ[𝓝 x] id := by
  have h : F x ∉ closure R.zone := fun m => hx (closure_zone_subset R m)
  have he : F x = x := F.injective (off _ (fun m => h (subset_closure m)))
  rw [he] at h
  refine ⟨fun m => h (subset_closure m),?_⟩
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds h] with y hy
  exact off y (fun m => hy (subset_closure m))

/-- A buffer between the actual support of the new change and its
declared support supplies smooth signed collars even at the latter's edge. -/
def replaceChange (B : Attachment W Y i)
    (J : angle B.rounding.radius ≃ₜ B.rounding.domain)
    {b t : ℝ} (hb : 0 < b) (hbt : b < t) (ht : t < B.rounding.radius)
    (fixed : ∀ p : angle B.rounding.radius, p.val ∉ square b → (J p).val = p.val)
    (F : Y.X ≃ₜ Y.X)
    (onChart : ∀ z p, F (B.rounding.chart (z,B.rounding.change p)) =
      B.rounding.chart (z,J p))
    (off : ∀ y ∉ B.rounding.zone, F y = y) : Attachment W Y i := by
  let S := reround B.rounding J t (hb.trans hbt) ht (fun p h => fixed p (fun m =>
    h ((inSquare _ _).mpr (((inSquare _ _).mp m).trans hbt)))) F onChart
  refine ⟨movePushout B.toPushout F,B.foot,S,?_,?_,?_⟩
  · intro x hx ha
    by_cases h : F (B.old x) ∈ range B.rounding.chart
    · exact old_germ S hbt fixed x h hx
    obtain ⟨m,e⟩ := off_chart B.rounding F off h
    exact unchanged _ F x (B.original x m ha) e
  · intro x hx ha
    by_cases h : F (B.block x) ∈ range B.rounding.chart
    · exact block_germ S hbt fixed B.foot x h hx
    obtain ⟨m,e⟩ := off_chart B.rounding F off h
    exact unchanged _ F x (B.added x m ha) e
  · intro z hz
    by_cases h : F (B.old (i z)) ∈ range B.rounding.chart
    · exact wall_germ S hb hbt fixed B.foot z h hz
    obtain ⟨m,e⟩ := off_chart B.rounding F off h
    exact movePatch (B.glue z m) F e

theorem thinAttachment (B : Attachment W Y i) {δ : ℝ} (φ : RoundCompare.Profile δ)
    (hd : 0 < δ) (hs : 2*δ ≤ B.rounding.support)
    (hg : B.rounding.graph = fun w => -φ.f w) (t : ℝ)
    (ht : 2*δ < t) (hr : t < B.rounding.radius) :
    ∃ (F : Y.X ≃ₜ Y.X) (A : Attachment W Y i),
      (∀ y ∉ B.rounding.zone, F y = y) ∧ A.old = F ∘ B.old ∧ A.block = F ∘ B.block ∧
      A.rounding.support = t ∧ A.rounding.radius = B.rounding.radius ∧
      A.rounding.domain = B.rounding.domain ∧ A.rounding.graph = B.rounding.graph ∧
      (∀ p, (A.rounding.change p).val.1 - (A.rounding.change p).val.2 = p.val.1 - p.val.2) ∧
      (∀ p, (A.rounding.change p).val = rescale δ abs φ.f p.val) ∧
      (∀ p, (A.rounding.change.symm p).val = rescale δ φ.f abs p.val) ∧
      (∀ z (p : leftHalf B.rounding.radius) (q : leftHalf A.rounding.radius),
        p.val = q.val → B.rounding.left (z,p) = A.rounding.left (z,q)) ∧
      (∀ z (p : quadrant B.rounding.radius) (q : quadrant A.rounding.radius),
        p.val = q.val → B.rounding.right (z,p) = A.rounding.right (z,q)) ∧
      ∀ z (p : B.rounding.domain) (q : A.rounding.domain),
        p.val = q.val → B.rounding.chart (z,p) = A.rounding.chart (z,q) := by
  let R := B.rounding
  obtain ⟨H,hf,hw,forward,backward⟩ := thinChange hd (ht.trans hr) φ
  have he : region R.radius φ.f = R.domain := by rw [R.shape,hg]; rfl
  let J := H.trans (Homeomorph.setCongr he)
  have hj (p : angle R.radius) (h : p.val ∉ square (2*δ)) : (J p).val = p.val := hf p h
  obtain ⟨F,onC,off⟩ := moveChange R J (fun p hp => hj p (fun h =>
    hp ((inSquare _ _).mpr (((inSquare _ _).mp h).trans_le hs))))
  refine ⟨F,replaceChange B J (by positivity) ht hr hj F onC off,
    off,rfl,rfl,rfl,rfl,rfl,rfl,hw,forward,fun x => backward ((Homeomorph.setCongr he).symm x),?_,?_,?_⟩
  · exact fun z _ _ e => congrArg (fun x => R.left (z,x)) (Subtype.ext e)
  · exact fun z _ _ e => congrArg (fun x => R.right (z,x)) (Subtype.ext e)
  · exact fun z _ _ e => congrArg (fun x => R.chart (z,x)) (Subtype.ext e)


private theorem euclidean_open {n : ℕ} (hn : 0 < n) {U : Set (Euclidean n)} (ho : IsOpen U)
    (f : U → Euclidean n) (cf : Continuous f) (hf : Function.Injective f) : IsOpen (range f) := by
  let B : Euclidean n ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Euclidean,ModelData.Euclidean])
  let j : (B.symm ⁻¹' U) → U := fun y => ⟨B.symm y.val,y.property⟩
  have cj : Continuous j := (B.symm.continuous.comp continuous_subtype_val).subtype_mk _
  have ij : Function.Injective j :=
    fun _ _ e => Subtype.ext (B.symm.injective (congrArg Subtype.val e))
  have sj : Function.Surjective j := fun y =>
    ⟨⟨B y.val,show B.symm (B y.val) ∈ U by simpa using y.property⟩,
      Subtype.ext (B.symm_apply_apply _)⟩
  have o := (P202.InvarianceDomain.invarianceDomain n hn _ (ho.preimage B.symm.continuous)
    (B ∘ f ∘ j) (B.continuous.comp (cf.comp cj)) (B.injective.comp (hf.comp ij))).2.1
  rw [range_comp, sj.range_comp] at o
  exact B.toHomeomorph.isOpen_image.mp o

/-- The product axiom does not explicitly mention the bottom face.
Invariance of domain excludes an interior cylinder chart at height zero. -/
theorem bottom_boundary (T : Trace a C) (x : L.X) :
    T.parametrization (x,0) ∈ boundary T.cylinder.smooth := by
  by_contra h
  let E := Equiv.toHomeomorphOfContinuousOpen (Equiv.ofBijective T.parametrization
    ⟨T.product.1.1.injective,T.product.2⟩) T.product.1.1.continuous T.product.1.1.isOpenMap
  obtain ⟨c,hc,hm,hi⟩ := (show E (x,0) ∈ manifoldInterior T.cylinder.smooth by
    rw [← compl_intrinsicBoundary]; exact h)
  let e := InteriorInverse.ambientChart c
  have m : E (x,0) ∈ e.source := ⟨hm,hi⟩
  obtain ⟨l,hl,hx⟩ := L.smooth.smoothStructure.property.1.1 x
  let U := e.target ∩ e.symm ⁻¹' (E.symm ⁻¹' (Prod.fst ⁻¹' l.source))
  have ou : IsOpen U := e.symm.isOpen_inter_preimage
    ((l.open_source.preimage continuous_fst).preimage E.symm.continuous)
  have mx : e (E (x,0)) ∈ U := by
    refine ⟨e.map_source m,?_⟩
    change (E.symm (e.symm (e (E (x,0))))).1 ∈ l.source
    rw [e.left_inv m,E.symm_apply_apply]
    exact hx
  let f : U → L.X × unitInterval := fun z => E.symm (e.symm z.val)
  have cf : Continuous f := E.symm.continuous.comp
    (e.symm.continuousOn.comp_continuous continuous_subtype_val (fun z => z.property.1))
  let j : U → Euclidean d × ℝ := fun z => ((l (f z).1).val,(f z).2.val)
  have cj : Continuous j := (continuous_subtype_val.comp
    (l.continuousOn.comp_continuous cf.fst (fun z => z.property.2))).prodMk
      (continuous_subtype_val.comp cf.snd)
  have ij : Function.Injective j := by
    intro y z h
    have eq : f y = f z := Prod.ext
      (l.injOn y.property.2 z.property.2 (Subtype.ext (congrArg Prod.fst h)))
      (Subtype.ext (congrArg Prod.snd h))
    exact Subtype.ext (e.symm.injOn y.property.1 z.property.1 (E.symm.injective eq))
  let B : (Euclidean d × ℝ) ≃L[ℝ] Euclidean (d+1) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Euclidean,ModelData.Euclidean,Module.finrank_prod])
  have o := euclidean_open (by omega) ou (B ∘ j) (B.continuous.comp cj) (B.injective.comp ij)
  let g : ℝ → Euclidean (d+1) := fun t => B ((l x).val,t)
  have cg : Continuous g := B.continuous.comp (continuous_const.prodMk continuous_id)
  have mg : g 0 ∈ range (B ∘ j) := by
    refine ⟨⟨_,mx⟩,?_⟩
    simp only [Function.comp_apply,j,f,e.left_inv m,E.symm_apply_apply]
    rfl
  obtain ⟨t,⟨y,hy⟩,ht⟩ := Filter.nonempty_of_mem (inter_mem
    (mem_nhdsWithin_of_mem_nhds (cg.continuousAt.preimage_mem_nhds (o.mem_nhds mg)))
    (show Iio (0:ℝ) ∈ 𝓝[<] (0:ℝ) from self_mem_nhdsWithin))
  have eq : (f y).2.val = t := congrArg Prod.snd (B.injective hy)
  exact (not_lt_of_ge (f y).2.property.1) (eq.trans_lt ht)

theorem bottom_outside (T : Trace a C) (x : L.X) :
    T.step.glue.old (T.parametrization (x,0)) ∉ range T.step.glue.rounding.chart := by
  intro h
  let S := T.step.glue.rounding
  obtain ⟨p,hp⟩ := old_in_chart S _ h
  have h0 := (S.leftFace p).mp (hp.symm ▸ bottom_boundary T x)
  obtain ⟨y,hy⟩ := left_at_top T p h0
  rw [T.level,hp] at hy
  exact one_ne_zero (congrArg Prod.snd (T.product.1.1.injective hy))

private theorem interior_preserved {B : Body.{u} (d+1)} (F : B.X ≃ₜ B.X) (x : B.X)
    (h : x ∈ manifoldInterior B.smooth) : F x ∈ manifoldInterior B.smooth := by
  obtain ⟨c,hc,hm,hi⟩ := h
  let e := InteriorInverse.ambientChart c
  have m : x ∈ e.source := ⟨hm,hi⟩
  obtain ⟨l,hl,hx⟩ := B.smooth.smoothStructure.property.1.1 (F x)
  let U := e.target ∩ e.symm ⁻¹' (F ⁻¹' l.source)
  have ou : IsOpen U := e.symm.isOpen_inter_preimage (l.open_source.preimage F.continuous)
  have mx : e x ∈ U := by
    refine ⟨e.map_source m,?_⟩
    change F (e.symm (e x)) ∈ l.source
    rwa [e.left_inv m]
  let f : U → B.X := fun z => F (e.symm z.val)
  have cf : Continuous f := F.continuous.comp
    (e.symm.continuousOn.comp_continuous continuous_subtype_val (fun z => z.property.1))
  let j : U → Euclidean (d+1) := fun z => (l (f z)).val
  have cj : Continuous j := continuous_subtype_val.comp
    (l.continuousOn.comp_continuous cf (fun z => z.property.2))
  have ij : Function.Injective j := by
    intro y z h
    have eq : f y = f z := l.injOn y.property.2 z.property.2 (Subtype.ext h)
    exact Subtype.ext (e.symm.injOn y.property.1 z.property.1 (F.injective eq))
  refine ⟨l,hl,hx,interior_maximal (t := range j) ?_ (euclidean_open (by omega) ou j cj ij)
    ⟨⟨_,mx⟩,?_⟩⟩
  · rintro _ ⟨y,rfl⟩
    exact (l (f y)).property
  · simp only [j,f,e.left_inv m]

theorem outgoing_embedding (T : Trace a C) : IsEmbedding C.outgoing.map := by
  let H := T.collars.right
  let j := fun x : M.X => (x,(⟨0,le_rfl,H.pos⟩ : Ico (0:ℝ) H.width))
  rw [show C.outgoing.map = H.j ∘ j from funext fun x => (H.base x).symm]
  exact H.product.1.isEmbedding.comp
    (IsEmbedding.of_comp (continuous_id.prodMk continuous_const) continuous_fst .id)

private theorem outgoing_maps (F : C.W.X ≃ₜ C.W.X)
    (fix : ∀ x, F (C.incoming.map x) = C.incoming.map x) :
    MapsTo F (range C.outgoing.map) (range C.outgoing.map) := by
  rintro _ ⟨y,rfl⟩
  have h : F (C.outgoing.map y) ∈ boundary C.W.smooth := by
    by_contra hn
    have m : F (C.outgoing.map y) ∈ manifoldInterior C.W.smooth := by
      rw [← compl_intrinsicBoundary]; exact hn
    have e := interior_preserved (B := C.W) F.symm _ m
    rw [F.symm_apply_apply,← compl_intrinsicBoundary] at e
    exact e (C.outgoing.incl y).property
  have hm : (⟨_,h⟩ : boundary C.W.smooth) ∈ range C.incoming.incl ∪ range C.outgoing.incl :=
    C.cover.symm ▸ mem_univ _
  rcases hm with ⟨x,hx⟩ | ⟨x,hx⟩
  · have e : C.incoming.map x = C.outgoing.map y :=
      F.injective ((fix x).trans (congrArg Subtype.val hx))
    exact False.elim (Set.disjoint_left.mp C.separate (mem_range_self x)
      ⟨y,Subtype.ext e.symm⟩)
  · exact ⟨x,congrArg Subtype.val hx⟩

theorem outgoing_action (T : Trace a C) (F : C.W.X ≃ₜ C.W.X)
    (off : ∀ y ∉ T.step.glue.rounding.zone, F y = y) :
    (∀ x, F (C.incoming.map x) = C.incoming.map x) ∧
    ∃ K : M.X ≃ₜ M.X, ∀ y, C.outgoing.map (K y) = F (C.outgoing.map y) := by
  have fix (x) : F (C.incoming.map x) = C.incoming.map x := by
    rw [← T.bottom]
    exact off _ (fun h => bottom_outside T x (image_subset_range _ _ h))
  have inv (x) : F.symm (C.incoming.map x) = C.incoming.map x :=
    F.symm_apply_eq.mpr (fix x).symm
  let e := (outgoing_embedding T).toHomeomorph
  have he (x) : x ∈ range C.outgoing.map ↔ F x ∈ range C.outgoing.map := by
    refine ⟨fun h => outgoing_maps (C := C) F fix h,fun h => ?_⟩
    simpa only [F.symm_apply_apply] using outgoing_maps (C := C) F.symm inv h
  let g := F.subtype he
  refine ⟨fix,e.trans (g.trans e.symm),fun y => ?_⟩
  exact congrArg Subtype.val (e.apply_symm_apply (g (e y)))


theorem edge_embedding : IsEmbedding (edge R) := by
  let j := fun t : Ioo (-R.radius) R.radius => sharp R t.val (abs_lt.mpr t.property)
  let a := fun p : angle R.radius => p.val.1 - p.val.2
  have cj : Continuous j := by unfold j sharp slice; fun_prop
  have ej : IsEmbedding j := by
    apply IsEmbedding.of_comp cj (show Continuous a by unfold a; fun_prop)
    have e : a ∘ j = Subtype.val := by
      funext t
      simp only [Function.comp_apply,a,j,sharp,slice]
      ring
    rw [e]
    exact IsEmbedding.subtypeVal
  exact R.product.1.isEmbedding.comp (IsEmbedding.id.prodMap (R.change.isEmbedding.comp ej))

theorem sharp_nonpos {w : ℝ} (hw : |w| < R.radius) (h : w ≤ 0) :
    (sharp R w hw).val = (w,0) := by
  simp only [sharp,slice,abs_of_nonpos h]
  ext <;> ring

theorem sharp_nonneg {w : ℝ} (hw : |w| < R.radius) (h : 0 ≤ w) :
    (sharp R w hw).val = (0,-w) := by
  simp only [sharp,slice,abs_of_nonneg h]
  ext <;> ring

theorem edge_insert (T : Trace a C) (p : Edge k q T.step.glue.rounding.radius)
    (h : p.2.val ≤ 0) :
    ∃ x, edge T.step.glue.rounding p = C.outgoing.map (T.step.endMap.insert x) ∧
      (p.2.val = 0 → x = rim p.1.swap) := by
  let S := T.step.glue.rounding
  let v := sharp S p.2.val (abs_lt.mpr p.2.property)
  have e : v.val = (p.2.val,0) := sharp_nonpos S _ h
  let b : Rim k q × quadrant S.radius :=
    (p.1,⟨v.val,v.property.1,by rw [e]; exact ⟨h,le_rfl⟩⟩)
  have hf := (S.rightFree b).mpr (congrArg Prod.snd e)
  let x : Wall q k := (⟨(S.right b).2.val,hf⟩,(S.right b).1)
  have eq : free x = S.right b := rfl
  refine ⟨x,?_,?_⟩
  · rw [T.step.newEnd,eq]
    exact (S.blockChart b).symm
  · intro hz
    have m : S.right b = wall (rim p.1) := S.center b (by
      change v.val = _; rw [e,hz])
    apply wall_inj
    exact congrArg Prod.swap (eq.trans m)

theorem edge_keep (T : Trace a C) (p : Edge k q T.step.glue.rounding.radius)
    (h : 0 ≤ p.2.val) :
    ∃ x, edge T.step.glue.rounding p = C.outgoing.map (T.step.endMap.keep x) := by
  let S := T.step.glue.rounding
  let v := sharp S p.2.val (abs_lt.mpr p.2.property)
  have e : v.val = (0,-p.2.val) := sharp_nonneg S _ h
  let b : Rim k q × leftHalf S.radius := (p.1,⟨v.val,v.property.1,by rw [e]⟩)
  obtain ⟨x,hx⟩ := left_in_keep T b (congrArg Prod.fst e)
    ((congrArg Prod.snd e).trans_le (neg_nonpos.mpr h))
  refine ⟨x,?_⟩
  rw [T.step.oldEnd,hx]
  exact (S.oldChart b).symm

theorem edge_outgoing (T : Trace a C) (p : Edge k q T.step.glue.rounding.radius) :
    edge T.step.glue.rounding p ∈ range C.outgoing.map := by
  rcases le_total 0 p.2.val with h|h
  · obtain ⟨x,e⟩ := edge_keep T p h
    exact ⟨_,e.symm⟩
  · obtain ⟨x,e,_⟩ := edge_insert T p h
    exact ⟨_,e.symm⟩

theorem edge_of_insert (T : Trace a C) (x : Wall q k)
    (hx : C.outgoing.map (T.step.endMap.insert x) ∈ range T.step.glue.rounding.chart) :
    ∃ p, edge T.step.glue.rounding p = C.outgoing.map (T.step.endMap.insert x) ∧
      p.2.val ≤ 0 := by
  rw [T.step.newEnd] at hx ⊢
  let S := T.step.glue.rounding
  obtain ⟨b,hb⟩ := block_in_chart S T.step.glue.foot _ hx
  have h : b.2.val.2 = 0 := (S.rightFree b).mp (by rw [hb]; exact x.1.property)
  let p : Edge k q S.radius := (b.1,⟨b.2.val.1,abs_lt.mp b.2.property.1.1⟩)
  refine ⟨p,?_,b.2.property.2.1⟩
  rw [← hb,S.blockChart]
  apply congrArg S.chart
  refine Prod.ext rfl (congrArg S.change (Subtype.ext ?_))
  exact (sharp_nonpos S _ b.2.property.2.1).trans (Prod.ext rfl h.symm)

theorem edge_of_keep (T : Trace a C) (x : complement a)
    (hx : C.outgoing.map (T.step.endMap.keep x) ∈ range T.step.glue.rounding.chart) :
    ∃ p, edge T.step.glue.rounding p = C.outgoing.map (T.step.endMap.keep x) ∧
      0 ≤ p.2.val := by
  rw [T.step.oldEnd] at hx ⊢
  let S := T.step.glue.rounding
  obtain ⟨b,hb⟩ := old_in_chart S _ hx
  have h : b.2.val.1 = 0 := (S.leftFace b).mp (by rw [hb]; exact (T.top.incl _).property)
  have hn : b.2.val.2 ≤ 0 := by
    by_contra! hv
    let c : Rim k q × quadrant S.radius := (b.1,⟨b.2.val,b.2.property.1,h.le,hv.le⟩)
    have eq : T.step.glue.old (T.top.map x.val) = T.step.glue.block (S.right c) := by
      rw [← hb,S.oldChart,S.blockChart]
    obtain ⟨w,hw,e⟩ := (T.step.glue.meet _ _).mp eq
    have ne : ‖w.2.val‖ ≠ 1 := fun he => hv.ne' ((S.rightFree c).mp (by rw [← e]; exact he))
    have m : T.top.map (a.a w) = T.top.map x.val := hw
    rw [T.level,T.level] at m
    exact x.property ⟨w,lt_of_le_of_ne w.2.property ne,congrArg Prod.fst (T.product.1.1.injective m)⟩
  let p : Edge k q S.radius := (b.1,⟨-b.2.val.2,abs_lt.mp (by rw [abs_neg]; exact b.2.property.1.2)⟩)
  refine ⟨p,?_,neg_nonneg.mpr hn⟩
  rw [← hb,S.oldChart]
  apply congrArg S.chart
  refine Prod.ext rfl (congrArg S.change (Subtype.ext ?_))
  exact (sharp_nonneg S _ (neg_nonneg.mpr hn)).trans (Prod.ext h.symm (neg_neg _))

def edgePlots (k q : ℕ) (r : ℝ) : Plots (Edge k q r) :=
  ambient (fun p => (p.1.1.val,p.1.2.val,p.2.val))

theorem edge_graph_plots (p : s → Edge k q R.radius) (x : s) :
    charts Y.smooth s (edge R ∘ p) x ↔
      ambient (fun t => (t.1.1.val,t.1.2.val,boundaryCoord R t.2.val)) s p x := by
  let l := fun y => ((p y).1,R.change (sharp R (p y).2.val (abs_lt.mpr (p y).2.property)))
  refine (R.product.2 _ _ _ l x rfl).symm.trans ?_
  constructor
  · intro h
    let j := fun t : V k × V q × Plane => (t.1,t.2.1,t.2.2.1-t.2.2.2)
    have d : ContDiff ℝ ∞ j := by unfold j; fun_prop
    obtain ⟨U,o,m,G,c,e⟩ := Radial.ambient_comp h isOpen_univ (mem_univ _) d.contDiffOn
    refine ⟨U,o,m,G,c,e.trans (Eventually.of_forall fun y => ?_)⟩
    refine Prod.ext rfl (Prod.ext rfl ?_)
    exact (show boundaryCoord R (p y).2.val = _ from
      dite_eq_left (abs_lt.mpr (p y).2.property)).symm
  · intro h
    let j := fun t : V k × V q × ℝ => (t.1,t.2.1,slice t.2.2 (R.graph t.2.2))
    have d : ContDiff ℝ ∞ j := by
      have := R.smooth
      unfold j slice
      fun_prop
    obtain ⟨U,o,m,G,c,e⟩ := Radial.ambient_comp h isOpen_univ (mem_univ _) d.contDiffOn
    refine ⟨U,o,m,G,c,e.trans (Eventually.of_forall fun y => ?_)⟩
    exact Prod.ext rfl (Prod.ext rfl (boundary_image R _ (abs_lt.mpr (p y).2.property)).symm)

theorem edge_side_plots (T : Trace a C) (p : s → Edge k q T.step.glue.rounding.radius) (x : s)
    (side : (∀ y, (p y).2.val ≤ 0) ∨ (∀ y, 0 ≤ (p y).2.val)) :
    charts C.W.smooth s (edge T.step.glue.rounding ∘ p) x ↔
      edgePlots k q T.step.glue.rounding.radius s p x := by
  rw [edge_graph_plots]
  simp only [edgePlots,ambient_pair]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  exact (boundary_coord_plots T (p x).1 (fun y => (p y).2.val) x
    (fun y => abs_lt.mpr (p y).2.property) side).symm

def Straight (T : Trace a C) (F : C.W.X ≃ₜ C.W.X) : Prop :=
  ∀ m (s : Set (Euclidean m)) (p : s → Edge k q T.step.glue.rounding.radius) (x : s),
    edgePlots k q T.step.glue.rounding.radius s p x ↔
      charts C.W.smooth s (F ∘ edge T.step.glue.rounding ∘ p) x

theorem straight_of_change (T : Trace a C)
    (J : angle T.step.glue.rounding.radius ≃ₜ T.step.glue.rounding.domain)
    (fixed : ∀ p, p.val ∉ square T.step.glue.rounding.support → (J p).val = p.val)
    (diff : ∀ p, (J p).val.1 - (J p).val.2 = p.val.1 - p.val.2)
    (F : C.W.X ≃ₜ C.W.X)
    (onC : ∀ z p, F (T.step.glue.rounding.chart (z,T.step.glue.rounding.change p)) =
      T.step.glue.rounding.chart (z,J p)) : Straight T F := by
  let R := T.step.glue.rounding
  let S := reround R J R.support R.pos R.small fixed F onC
  have e : F ∘ edge R = edge S := funext fun p => onC _ _
  have eq (p : Edge k q S.radius) : boundaryCoord S p.2.val = p.2.val := by
    unfold boundaryCoord
    rw [dite_eq_left (abs_lt.mpr p.2.property)]
    exact (diff _).trans (congrArg Prod.fst
      (sumDiff.apply_symm_apply (p.2.val,-|p.2.val|)))
  intro m s p x
  change _ ↔ charts C.W.smooth s ((F ∘ edge R) ∘ p) x
  rw [e]
  refine Iff.trans ?_ (edge_graph_plots S p x).symm
  have h : (fun t : Edge k q S.radius => (t.1.1.val,t.1.2.val,boundaryCoord S t.2.val)) =
      (fun t => (t.1.1.val,t.1.2.val,t.2.val)) := funext fun t => by rw [eq]
  rw [h]
  rfl

theorem action_side (T : Trace a C) (F : C.W.X ≃ₜ C.W.X)
    (off : ∀ y ∉ T.step.glue.rounding.zone, F y = y) (st : Straight T F)
    (p : s → C.W.X) (x : s)
    (side : (∀ y, ∃ a, p y = C.outgoing.map (T.step.endMap.keep a)) ∨
      (∀ y, ∃ b, p y = C.outgoing.map (T.step.endMap.insert b))) :
    charts C.W.smooth s p x ↔ charts C.W.smooth s (F ∘ p) x := by
  let R := T.step.glue.rounding
  by_cases h : ContinuousAt p x
  swap
  · exact iff_of_false (fun a => h a.1) (fun b => h (F.isEmbedding.continuousAt_iff.mpr b.1))
  by_cases hx : p x ∈ range R.chart
  swap
  · have n : p x ∈ (closure R.zone)ᶜ := fun m => hx (closure_zone_subset R m)
    have eq : F ∘ p =ᶠ[𝓝 x] p := by
      filter_upwards [h.preimage_mem_nhds (isClosed_closure.isOpen_compl.mem_nhds n)] with y hy
      exact off _ (fun m => hy (subset_closure m))
    exact ⟨fun a => CollarComparison.charts_congr a eq.symm,
      fun b => CollarComparison.charts_congr b eq⟩
  have lifts : ∃ q : s → Edge k q R.radius,
      edge R ∘ q =ᶠ[𝓝 x] p ∧ ((∀ y, (q y).2.val ≤ 0) ∨ (∀ y, 0 ≤ (q y).2.val)) := by
    classical
    have aux (L : Edge k q R.radius → Prop)
        (hl : ∀ y, p y ∈ range R.chart → ∃ t, edge R t = p y ∧ L t) :
        ∃ q : s → Edge k q R.radius, edge R ∘ q =ᶠ[𝓝 x] p ∧ ∀ y, L (q y) := by
      choose l el al using hl
      let q := fun y => if hy : p y ∈ range R.chart then l y hy else l x hx
      refine ⟨q,?_,fun y => ?_⟩
      · filter_upwards [h.preimage_mem_nhds (R.product.1.isOpen_range.mem_nhds hx)] with y hy
        simp only [Function.comp_apply,q,dite_eq_left (show p y ∈ range R.chart from hy),el]
      · unfold q; split <;> exact al _ _
    rcases side with m|m
    · obtain ⟨q,e,l⟩ := aux (fun t => 0 ≤ t.2.val) (by
        intro y
        obtain ⟨a,ha⟩ := m y
        rw [ha]
        exact edge_of_keep T a)
      exact ⟨q,e,Or.inr l⟩
    · obtain ⟨q,e,l⟩ := aux (fun t => t.2.val ≤ 0) (by
        intro y
        obtain ⟨b,hb⟩ := m y
        rw [hb]
        exact edge_of_insert T b)
      exact ⟨q,e,Or.inl l⟩
  obtain ⟨q,e,l⟩ := lifts
  have iff := (edge_side_plots T q x l).trans (st _ _ q x)
  exact ⟨fun a => CollarComparison.charts_congr
    (iff.mp (CollarComparison.charts_congr a e.symm)) (e.fun_comp F),
    fun b => CollarComparison.charts_congr
    (iff.mpr (CollarComparison.charts_congr b (e.fun_comp F).symm)) e⟩

theorem edge_range (T : Trace a C) :
    C.outgoing.map ⁻¹' range (edge T.step.glue.rounding) =
    C.outgoing.map ⁻¹' range T.step.glue.rounding.chart := by
  ext y
  constructor
  · rintro ⟨p,hp⟩
    exact ⟨_,hp⟩
  · obtain ⟨x,rfl⟩ := T.step.endMap.quotientMap.surjective y
    cases x with
    | inl x =>
      intro h
      obtain ⟨p,e,_⟩ := edge_of_keep T x h
      exact ⟨p,e⟩
    | inr x =>
      intro h
      obtain ⟨p,e,_⟩ := edge_of_insert T x h
      exact ⟨p,e⟩

theorem edge_seam (T : Trace a C) :
    ∃ j : Edge k q T.step.glue.rounding.radius → M.X, IsOpenEmbedding j ∧
      (∀ p, C.outgoing.map (j p) = edge T.step.glue.rounding p) ∧
      (∀ p, p.2.val = 0 → j p = T.step.endMap.insert (rim p.1.swap)) ∧
      ∀ p, (j p ∈ range T.step.endMap.keep ↔ 0 ≤ p.2.val) ∧
        (j p ∈ range T.step.endMap.insert ↔ p.2.val ≤ 0) := by
  let R := T.step.glue.rounding
  choose j hj using edge_outgoing T
  have e : C.outgoing.map ∘ j = edge R := funext hj
  have emb := outgoing_embedding T
  have ej : IsEmbedding j := emb.of_comp_iff.mp (by rw [e]; exact edge_embedding R)
  have o : IsOpen (range j) := by
    have h := edge_range T
    rw [← e,range_comp,preimage_image_eq _ emb.injective] at h
    rw [h]
    exact R.product.1.isOpen_range.preimage emb.continuous
  have pos (p : Edge k q R.radius) (h : 0 ≤ p.2.val) : j p ∈ range T.step.endMap.keep := by
    obtain ⟨x,hx⟩ := edge_keep T p h
    exact ⟨_,emb.injective (hx.symm.trans (hj p).symm)⟩
  have neg (p : Edge k q R.radius) (h : p.2.val ≤ 0) : j p ∈ range T.step.endMap.insert := by
    obtain ⟨x,hx,_⟩ := edge_insert T p h
    exact ⟨_,emb.injective (hx.symm.trans (hj p).symm)⟩
  refine ⟨j,⟨ej,o⟩,hj,?_,?_⟩
  · intro p h
    obtain ⟨x,hx,m⟩ := edge_insert T p h.le
    rw [← m h]
    exact emb.injective ((hj p).trans hx)
  · intro p
    refine ⟨⟨?_,pos p⟩,⟨?_,neg p⟩⟩
    · rintro ⟨x,hx⟩
      have a := (congrArg C.outgoing.map hx).trans (hj p)
      obtain ⟨t,e,ht⟩ := edge_of_keep T x ⟨_,a.symm⟩
      rwa [show p = t from (edge_embedding R).injective (a.symm.trans e.symm)]
    · rintro ⟨x,hx⟩
      have a := (congrArg C.outgoing.map hx).trans (hj p)
      obtain ⟨t,e,ht⟩ := edge_of_insert T x ⟨_,a.symm⟩
      rwa [show p = t from (edge_embedding R).injective (a.symm.trans e.symm)]

theorem straightReplacement (T : Trace a C) (F : C.W.X ≃ₜ C.W.X)
    (off : ∀ y ∉ T.step.glue.rounding.zone, F y = y) (st : Straight T F)
    (K : M.X ≃ₜ M.X) (hk : ∀ y, C.outgoing.map (K y) = F (C.outgoing.map y)) :
    ∃ B : Replacement a M, B.keep = K ∘ T.step.endMap.keep ∧
      B.insert = K ∘ T.step.endMap.insert := by
  obtain ⟨j,ej,hj,zero,sides⟩ := edge_seam T
  let B := T.step.endMap
  let R := T.step.glue.rounding
  have smooth {m : ℕ} {s : Set (Euclidean m)} (p : s → M.X)
      (side : (∀ y, ∃ a, p y = B.keep a) ∨ (∀ y, ∃ b, p y = B.insert b)) (x : s) :
      charts M.smooth s p x ↔ charts M.smooth s (K ∘ p) x := by
    rw [outgoing_plots T,outgoing_plots T]
    have e : C.outgoing.map ∘ K ∘ p = F ∘ C.outgoing.map ∘ p :=
      funext fun y => hk _
    rw [e]
    apply action_side T F off
    · exact st
    · exact side.imp (fun m y => (m y).imp fun _ e => congrArg C.outgoing.map e)
        (fun m y => (m y).imp fun _ e => congrArg C.outgoing.map e)
  have hsum : Sum.elim (K ∘ B.keep) (K ∘ B.insert) = K ∘ Sum.elim B.keep B.insert := by
    funext z; cases z <;> rfl
  refine ⟨{
    keep := K ∘ B.keep
    insert := K ∘ B.insert
    kept := K.isEmbedding.comp B.kept
    inserted := K.isEmbedding.comp B.inserted
    keepSmooth := ?_
    insertSmooth := ?_
    meet := fun x y => K.injective.eq_iff.trans (B.meet x y)
    quotientMap := hsum.symm ▸ K.isQuotientMap.comp B.quotientMap
    width := R.radius
    pos := R.pos.trans R.small
    seam := K ∘ j
    product := ⟨K.isOpenEmbedding.comp ej,?_⟩
    center := fun p e => congrArg K (zero p e)
    sides := ?_ },rfl,rfl⟩
  · intro _ m s p x _
    exact (B.keepSmooth _ m s p x rfl).trans (smooth (B.keep ∘ p) (Or.inl fun y => ⟨_,rfl⟩) x)
  · intro _ m s p x _
    exact (B.insertSmooth _ m s p x rfl).trans (smooth (B.insert ∘ p) (Or.inr fun y => ⟨_,rfl⟩) x)
  · intro _ m s p x _
    change edgePlots k q R.radius s p x ↔ charts M.smooth s ((K ∘ j) ∘ p) x
    rw [outgoing_plots T,show C.outgoing.map ∘ (K ∘ j) ∘ p =
        F ∘ edge R ∘ p from funext fun y => (hk _).trans (congrArg F (hj (p y)))]
    exact st m s p x
  · intro p
    simp only [Function.comp_apply,range_comp,K.injective.mem_set_image]
    exact sides p

/-- Thin the rounding of a normalized trace on the very same cobordism.
The new outgoing marking is expressed by the induced homeomorphism K.
The two sharp product parametrizations are unchanged. -/
theorem thinTrace (T : Trace a C) {δ : ℝ} (φ : RoundCompare.Profile δ)
    (hd : 0 < δ) (hs : 2*δ ≤ T.step.glue.rounding.support)
    (hg : T.step.glue.rounding.graph = fun w => -φ.f w) (t : ℝ)
    (ht : 2*δ < t) (hr : t < T.step.glue.rounding.radius) :
    ∃ (V : Trace a C) (F : C.W.X ≃ₜ C.W.X) (K : M.X ≃ₜ M.X),
      (∀ y ∉ T.step.glue.rounding.zone, F y = y) ∧
      (∀ x, F (C.incoming.map x) = C.incoming.map x) ∧
      (∀ y, C.outgoing.map (K y) = F (C.outgoing.map y)) ∧
      V.step.endMap.keep = K ∘ T.step.endMap.keep ∧
      V.step.endMap.insert = K ∘ T.step.endMap.insert ∧
      V.step.glue.old ∘ V.parametrization = F ∘ T.step.glue.old ∘ T.parametrization ∧
      V.step.glue.block = F ∘ T.step.glue.block ∧
      V.step.glue.rounding.support = t ∧ V.step.glue.rounding.radius = T.step.glue.rounding.radius ∧
      V.step.glue.rounding.graph = (fun w => -φ.f w) ∧
      (∀ p, (V.step.glue.rounding.change p).val = rescale δ abs φ.f p.val) ∧
      (∀ p, (V.step.glue.rounding.change.symm p).val = rescale δ φ.f abs p.val) ∧
      (∀ z (p : leftHalf T.step.glue.rounding.radius) (q : leftHalf V.step.glue.rounding.radius),
        p.val = q.val → ∀ x, T.step.glue.rounding.left (z,p) = T.parametrization x →
          V.step.glue.rounding.left (z,q) = V.parametrization x) ∧
      ∀ z (p : quadrant T.step.glue.rounding.radius) (q : quadrant V.step.glue.rounding.radius),
        p.val = q.val → T.step.glue.rounding.right (z,p) = V.step.glue.rounding.right (z,q) := by
  let R := T.step.glue.rounding
  obtain ⟨H,hf,hw,forward,backward⟩ := thinChange hd (ht.trans hr) φ
  have he : region R.radius φ.f = R.domain := by rw [R.shape,hg]; rfl
  let J := H.trans (Homeomorph.setCongr he)
  have hj (p : angle R.radius) (h : p.val ∉ square (2*δ)) : (J p).val = p.val := hf p h
  have fix (p : angle R.radius) (h : p.val ∉ square R.support) : (J p).val = p.val :=
    hj p (fun m => h ((inSquare _ _).mpr (((inSquare _ _).mp m).trans_le hs)))
  obtain ⟨F,onC,off⟩ := moveChange R J fix
  let A := replaceChange T.step.glue J (by positivity) ht hr hj F onC off
  have st := straight_of_change T J fix hw F onC
  obtain ⟨bottom,K,hk⟩ := outgoing_action T F off
  obtain ⟨B,bk,bi⟩ := straightReplacement T F off st K hk
  let V : Trace a C := { T with
    step := {
      glue := A
      endMap := B
      oldEnd := by
        intro x
        rw [bk,Function.comp_apply,hk,T.step.oldEnd]
        rfl
      newEnd := by
        intro x
        rw [bi,Function.comp_apply,hk,T.step.newEnd]
        rfl }
    bottom := fun x => (congrArg F (T.bottom x)).trans (bottom x) }
  refine ⟨V,F,K,off,bottom,hk,bk,bi,rfl,rfl,rfl,rfl,hg,forward,
    fun x => backward ((Homeomorph.setCongr he).symm x),?_,?_⟩
  · intro z p q e x hx
    exact (congrArg (fun u => R.left (z,u)) (Subtype.ext e)).symm.trans hx
  · exact fun z _ _ e => congrArg (fun u => R.right (z,u)) (Subtype.ext e)


def subangle {r : ℝ} (hr : r ≤ R.radius) : angle r → angle R.radius :=
  inclusion (fun _ h => ⟨(inSquare _ _).mpr (((inSquare _ _).mp h.1).trans_le hr),h.2⟩)

def subchart {r : ℝ} (hr : r ≤ R.radius) (p : Rim k q × angle r) : Y.X :=
  R.chart (p.1,R.change (subangle R hr p.2))

def changedPlots (k q : ℕ) (r : ℝ) (f : Plane → Plane) : Plots (Rim k q × angle r) :=
  ambient (fun p => (p.1.1.val,p.1.2.val,f p.2.val))

theorem subchart_product {r : ℝ} (hr : r ≤ R.radius)
    (f : Plane → Plane) (hf : ∀ p, (R.change p).val = f p.val) :
    openProduct (changedPlots k q r f) (charts Y.smooth) (subchart R hr) := by
  have o : IsOpenEmbedding (subangle R hr) := by
    unfold subangle
    refine IsOpenEmbedding.inclusion _ ?_
    have e : (Subtype.val : angle R.radius → Plane) ⁻¹' angle r =
        {p | ‖p.val‖ < r} := by
      ext p
      exact (and_iff_left p.property.2).trans (inSquare _ _)
    rw [e]
    exact isOpen_lt continuous_subtype_val.norm continuous_const
  refine ⟨R.product.1.comp (IsOpenEmbedding.id.prodMap (R.change.isOpenEmbedding.comp o)),?_⟩
  intro _ m s p x _
  let j := fun y => ((p y).1,R.change (subangle R hr (p y).2))
  refine Iff.trans ?_ (R.product.2 _ m s j x rfl)
  simp only [changedPlots,seamPlots,ambient,Function.comp_def,j,hf]
  rfl

theorem subchart_cover {r : ℝ} (hr : r ≤ R.radius) (hs : R.support < r) :
    closure R.zone ⊆ range (subchart R hr) := by
  intro x hx
  obtain ⟨z,p,hp,h⟩ := closure_zone_bound R hx
  exact ⟨(z,⟨p.val,(inSquare _ _).mpr (hp.trans_lt hs),p.property.2⟩),h⟩

/-- A common sharp parametrization is needed only on a smaller square
containing both supports. The charts themselves may have different radii. -/
structure SharpAgreement (T : Trace a C) (U : Trace a D) (r : ℝ) : Prop where
  left : ∀ z p t, Subtype.val p = Subtype.val t → Subtype.val p ∈ square r → ∃ x,
    T.step.glue.rounding.left (z,p) = T.parametrization x ∧
    U.step.glue.rounding.left (z,t) = U.parametrization x
  right : ∀ z p t, Subtype.val p = Subtype.val t → Subtype.val p ∈ square r →
    T.step.glue.rounding.right (z,p) = U.step.glue.rounding.right (z,t)

theorem SharpAgreement.comparison {T : Trace a C} {U : Trace a D} {r : ℝ}
    (h : SharpAgreement T U r)
    (ha : T.step.glue.rounding.support < r) (hb : U.step.glue.rounding.support < r)
    (ra : r ≤ T.step.glue.rounding.radius) (rb : r ≤ U.step.glue.rounding.radius)
    (f : Plane → Plane)
    (fa : ∀ p, (T.step.glue.rounding.change p).val = f p.val)
    (fb : ∀ p, (U.step.glue.rounding.change p).val = f p.val)
    (e : C.W.X ≃ₜ D.W.X)
    (ho : ∀ p, e (T.step.glue.old (T.parametrization p)) =
      U.step.glue.old (U.parametrization p))
    (hg : ∀ z, e (T.step.glue.block z) = U.step.glue.block z) :
    ∃ O : Set C.W.X, IsOpen O ∧
      closure T.step.glue.rounding.zone ∪ (e ⁻¹' closure U.step.glue.rounding.zone) ⊆ O ∧
      ∀ x ∈ O, matchesAt (charts C.W.smooth) (charts D.W.smooth) e x := by
  let A := T.step.glue.rounding
  let B := U.step.glue.rounding
  have agree (x : Rim k q × angle r) : e (subchart A ra x) = subchart B rb x := by
    let p := subangle A ra x.2
    let q := subangle B rb x.2
    by_cases h0 : 0 ≤ x.2.val.1
    · let l : leftHalf A.radius := ⟨p.val,p.property.1,h0⟩
      let m : leftHalf B.radius := ⟨q.val,q.property.1,h0⟩
      obtain ⟨y,hy,gy⟩ := h.left x.1 l m rfl x.2.property.1
      have e1 : T.step.glue.old (A.left (x.1,l)) = subchart A ra x := A.oldChart _
      have e2 : U.step.glue.old (B.left (x.1,m)) = subchart B rb x := B.oldChart _
      rw [← e1,← e2]
      exact (congrArg (e ∘ T.step.glue.old) hy).trans ((ho y).trans
        (congrArg U.step.glue.old gy.symm))
    · have l0 := (lt_of_not_ge h0).le
      have l1 := x.2.property.2.resolve_left h0
      let l : quadrant A.radius := ⟨p.val,p.property.1,l0,l1⟩
      let m : quadrant B.radius := ⟨q.val,q.property.1,l0,l1⟩
      have e1 : T.step.glue.block (A.right (x.1,l)) = subchart A ra x := A.blockChart _
      have e2 : U.step.glue.block (B.right (x.1,m)) = subchart B rb x := B.blockChart _
      rw [← e1,← e2,hg]
      exact congrArg U.step.glue.block (h.right x.1 l m rfl x.2.property.1)
  have pa := subchart_product A ra f fa
  have pb := subchart_product B rb f fb
  refine ⟨range (subchart A ra),pa.1.isOpen_range,union_subset (subchart_cover A ra ha) ?_,?_⟩
  · intro x hx
    obtain ⟨y,hy⟩ := subchart_cover B rb hb hx
    exact ⟨y,e.injective ((agree y).trans hy)⟩
  · rintro _ ⟨y,rfl⟩
    exact match_products pa pb e agree y

namespace Coordinates
variable {T : Trace a C} {Z : Trace a D} (H : Coordinates T Z)

theorem wall_iff (x : Handle k q) : H.handle x ∈ range wall ↔ x ∈ range wall := by
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨z,rfl⟩ := H.face.surjective y
    exact ⟨z,H.handle.injective ((H.wall_eq z).trans hy)⟩
  · rintro ⟨z,rfl⟩
    exact ⟨_,(H.wall_eq _).symm⟩

theorem attach_iff (x : T.cylinder.X) :
    H.cylinder x ∈ range (Z.top.map ∘ a.a) ↔ x ∈ range (T.top.map ∘ a.a) := by
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨z,rfl⟩ := H.face.surjective y
    exact ⟨z,H.cylinder.injective ((H.attach z).trans hy)⟩
  · rintro ⟨z,rfl⟩
    exact ⟨_,(H.attach _).symm⟩

def push : Pushout T.cylinder D.W (T.top.map ∘ a.a) where
  old := H.body ∘ Z.step.glue.old ∘ H.cylinder
  block := H.body ∘ Z.step.glue.block ∘ H.handle
  oldEmb := H.body.isEmbedding.comp (Z.step.glue.oldEmb.comp H.cylinder.isEmbedding)
  blockEmb := H.body.isEmbedding.comp (Z.step.glue.blockEmb.comp H.handle.isEmbedding)
  meet := by
    intro x b
    simp only [Function.comp_apply,H.body.injective.eq_iff,Z.step.glue.meet]
    constructor
    · rintro ⟨y,h,g⟩
      obtain ⟨z,rfl⟩ := H.face.surjective y
      exact ⟨z,H.cylinder.injective ((H.attach z).trans h),
        H.handle.injective ((H.wall_eq z).trans g)⟩
    · rintro ⟨y,rfl,rfl⟩
      exact ⟨_,(H.attach y).symm,(H.wall_eq y).symm⟩
  quotientMap := by
    have eq : Sum.elim (H.body ∘ Z.step.glue.old ∘ H.cylinder)
        (H.body ∘ Z.step.glue.block ∘ H.handle) =
        H.body ∘ Sum.elim Z.step.glue.old Z.step.glue.block ∘ (H.cylinder.sumCongr H.handle) := by
      funext x; cases x <;> rfl
    rw [eq]
    exact H.body.isQuotientMap.comp (Z.step.glue.quotientMap.comp (Homeomorph.isQuotientMap _))

private theorem post {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {P : Plots X} {Q : Plots Y} {A : Plots Z} {f : X → Y} (h : openProduct P Q f)
    (e : Y ≃ₜ Z) (m : ∀ y, matchesAt Q A e y) : openProduct P A (e ∘ f) :=
  ⟨e.isOpenEmbedding.comp h.1,fun x n s p t a => (h.2 x n s p t a).trans
    (m _ n s (f ∘ p) t rfl)⟩

private theorem inverse {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {P : Plots X} {Q : Plots Y} (e : X ≃ₜ Y) (m : ∀ y, matchesAt P Q e y) :
    ∀ x, matchesAt Q P e.symm x := by
  intro _ n s f x _
  have h := m _ n s (e.symm ∘ f) x rfl
  rw [show e ∘ e.symm ∘ f = f from funext fun y => e.apply_symm_apply _] at h
  exact h.symm

def rounded : HandleData.Rounding H.push :=
  let R := Z.step.glue.rounding
  { radius := R.radius
    support := R.support
    pos := R.pos
    small := R.small
    graph := R.graph
    smooth := R.smooth
    domain := R.domain
    shape := R.shape
    change := R.change
    fixed := R.fixed
    chart := H.body ∘ R.chart
    product := post R.product H.body H.bodySmooth
    left := H.cylinder.symm ∘ R.left
    right := H.handle.symm ∘ R.right
    leftProduct := post R.leftProduct _ (inverse H.cylinder H.cylinderSmooth)
    rightProduct := post R.rightProduct _ (inverse H.handle H.handleSmooth)
    leftFace := by
      intro p
      rw [H.boundary_iff,Function.comp_apply,H.cylinder.apply_symm_apply,R.leftFace]
    rightWall := by
      intro p
      rw [← H.wall_iff,Function.comp_apply,H.handle.apply_symm_apply,R.rightWall]
    rightFree := by
      intro p
      rw [H.free_iff,Function.comp_apply,H.handle.apply_symm_apply,R.rightFree]
    center := by
      intro p hp
      rw [Function.comp_apply,R.center p hp,H.handle.symm_apply_eq,H.wall_eq,H.center]
    oldChart := by
      intro p
      change H.body (Z.step.glue.old (H.cylinder (H.cylinder.symm (R.left p)))) = _
      rw [H.cylinder.apply_symm_apply,R.oldChart]
      rfl
    blockChart := by
      intro p
      change H.body (Z.step.glue.block (H.handle (H.handle.symm (R.right p)))) = _
      rw [H.handle.apply_symm_apply,R.blockChart]
      rfl }

theorem zone (y : D.W.X) : H.body y ∈ H.rounded.zone ↔ y ∈ Z.step.glue.rounding.zone := by
  constructor
  · rintro ⟨p,h,e⟩
    exact ⟨p,h,H.body.injective e⟩
  · rintro ⟨p,h,e⟩
    exact ⟨p,h,congrArg H.body e⟩

private theorem pre {X : Type*} [TopologicalSpace X] {Q : Plots X}
    {I : Set ℝ} {U : Set (Wall k q)} {f : U × I → X}
    (h : openProduct (ambient (fun p => (p.1.val.1.val,p.1.val.2.val,p.2.val))) Q f) :
    let e : (H.face ⁻¹' U) ≃ₜ U := H.face.subtype (fun _ => Iff.rfl)
    openProduct (ambient (fun p => (p.1.val.1.val,p.1.val.2.val,p.2.val))) Q
      (f ∘ Prod.map e id) := by
  intro e
  refine ⟨h.1.comp (e.isOpenEmbedding.prodMap IsOpenEmbedding.id),?_⟩
  intro _ n s p x _
  refine Iff.trans ?_ (h.2 _ n s (Prod.map e id ∘ p) x rfl)
  let a := fun y => wall (p y).1.val
  have m := H.handleSmooth _ n s a x rfl
  have eq : H.handle ∘ a = fun y => wall (e (p y).1).val := funext fun y => H.wall_eq _
  rw [eq] at m
  simp only [handlePlots,ambient_pair] at m ⊢
  rw [← and_assoc,← and_assoc]
  exact and_congr m Iff.rfl

theorem patch (z : Wall k q) (hz : H.push.old ((T.top.map ∘ a.a) z) ∉ H.rounded.zone) :
    signedPatch H.push z := by
  have h : Z.step.glue.old ((Z.top.map ∘ a.a) (H.face z)) ∉ Z.step.glue.rounding.zone := by
    intro m
    apply hz
    change H.body (Z.step.glue.old (H.cylinder (T.top.map (a.a z)))) ∈ _
    rw [H.attach]
    exact (H.zone _).mpr m
  obtain ⟨U,r,o,hz,hr,sub,j,l,g,hj,hl,hg,base,eq⟩ := Z.step.glue.glue (H.face z) h
  let e : (H.face ⁻¹' U) ≃ₜ U := H.face.subtype (fun _ => Iff.rfl)
  refine ⟨H.face ⁻¹' U,r,o.preimage H.face.continuous,hz,hr,?_,
    H.body ∘ j ∘ Prod.map e id,H.cylinder.symm ∘ l ∘ Prod.map e id,
    H.handle.symm ∘ g ∘ Prod.map e id,
    post (H.pre hj) _ H.bodySmooth,post (H.pre hl) _ (inverse H.cylinder H.cylinderSmooth),
    post (H.pre hg) _ (inverse H.handle H.handleSmooth),?_,?_⟩
  · intro x hx
    apply lt_of_le_of_ne x.2.property
    intro m
    have hm := (H.free_iff (wall x)).mp m
    rw [H.wall_eq] at hm
    exact (show ‖(H.face x).2.val‖ < 1 from sub hx).ne hm
  · intro p hp
    obtain ⟨b,c⟩ := base (Prod.map e id p) hp
    exact ⟨H.cylinder.symm_apply_eq.mpr (b.trans (H.attach _).symm),
      H.handle.symm_apply_eq.mpr (c.trans (H.wall_eq _).symm)⟩
  · intro p t ht
    have m := eq (Prod.map e id p) t ht
    constructor
    · change H.body (j (e p.1,t)) = H.body (Z.step.glue.old
        (H.cylinder (H.cylinder.symm (l (Prod.map e id p)))))
      rw [H.cylinder.apply_symm_apply]
      exact congrArg H.body m.1
    · intro v hv
      change H.body (j (e p.1,v)) = H.body (Z.step.glue.block
        (H.handle (H.handle.symm (g (Prod.map e id p)))))
      rw [H.handle.apply_symm_apply]
      exact congrArg H.body (m.2 _ hv)

def attachment : Attachment T.cylinder D.W (T.top.map ∘ a.a) where
  toPushout := H.push
  foot := T.step.glue.foot
  rounding := H.rounded
  original := by
    intro x hx h
    have m := Z.step.glue.original (H.cylinder x)
      (fun v => hx ((H.zone _).mpr v)) (mt (H.attach_iff x).mp h)
    intro n s f y e
    exact (H.cylinderSmooth x n s f y e).trans
      ((m n s (H.cylinder ∘ f) y (congrArg H.cylinder e)).trans
        (H.bodySmooth _ n s (Z.step.glue.old ∘ H.cylinder ∘ f) y rfl))
  added := by
    intro x hx h
    have m := Z.step.glue.added (H.handle x)
      (fun v => hx ((H.zone _).mpr v)) (mt (H.wall_iff x).mp h)
    intro n s f y e
    exact (H.handleSmooth x n s f y e).trans
      ((m n s (H.handle ∘ f) y (congrArg H.handle e)).trans
        (H.bodySmooth _ n s (Z.step.glue.block ∘ H.handle ∘ f) y rfl))
  glue := H.patch

/-- Conditions on the coordinate changes sufficient to restore both
actual end maps and identify the two sharp patches on one square. -/
structure Fits (r : ℝ) : Prop where
  bottom : ∀ x, H.body (Z.step.glue.old (H.cylinder (T.parametrization (x,0)))) =
    D.incoming.map x
  keep : ∀ x : complement a, H.body (Z.step.glue.old (H.cylinder (T.top.map x.val))) =
    D.outgoing.map (T.step.endMap.keep x)
  insert : ∀ x, H.body (Z.step.glue.block (H.handle (free x))) =
    D.outgoing.map (T.step.endMap.insert x)
  left : ∀ z p t, Subtype.val p = Subtype.val t → Subtype.val p ∈ square r →
    H.cylinder (T.step.glue.rounding.left (z,p)) = Z.step.glue.rounding.left (z,t)
  right : ∀ z p t, Subtype.val p = Subtype.val t → Subtype.val p ∈ square r →
    H.handle (T.step.glue.rounding.right (z,p)) = Z.step.glue.rounding.right (z,t)

theorem finish {r : ℝ} (fit : H.Fits r)
    (ha : T.step.glue.rounding.support < r) (hb : Z.step.glue.rounding.support < r)
    (ra : r ≤ T.step.glue.rounding.radius) (rb : r ≤ Z.step.glue.rounding.radius)
    (f : Plane → Plane)
    (fa : ∀ p, (T.step.glue.rounding.change p).val = f p.val)
    (fb : ∀ p, (Z.step.glue.rounding.change p).val = f p.val) :
    ∃ U : Trace a D,
      T.step.endMap.keep = U.step.endMap.keep ∧ T.step.endMap.insert = U.step.endMap.insert ∧
      ∀ e : C.W.X ≃ₜ D.W.X,
        (∀ p, e (T.step.glue.old (T.parametrization p)) = U.step.glue.old (U.parametrization p)) →
        (∀ z, e (T.step.glue.block z) = U.step.glue.block z) →
        ∃ O : Set C.W.X, IsOpen O ∧
          closure T.step.glue.rounding.zone ∪ (e ⁻¹' closure U.step.glue.rounding.zone) ⊆ O ∧
          ∀ x ∈ O, matchesAt (charts C.W.smooth) (charts D.W.smooth) e x := by
  let U : Trace a D := {
    collars := Z.collars
    cylinder := T.cylinder
    parametrization := T.parametrization
    product := T.product
    top := T.top
    level := T.level
    step := ⟨H.attachment,T.step.endMap,fun x => (fit.keep x).symm,fun x => (fit.insert x).symm⟩
    bottom := fit.bottom }
  have h : SharpAgreement T U r := by
    constructor
    · intro z p t e m
      obtain ⟨x,hx⟩ := T.product.2 (T.step.glue.rounding.left (z,p))
      exact ⟨x,hx.symm,(H.cylinder.symm_apply_eq.mpr ((fit.left z p t e m).symm)).trans hx.symm⟩
    · intro z p t e m
      exact (H.handle.symm_apply_eq.mpr (fit.right z p t e m).symm).symm
  exact ⟨U,rfl,rfl,h.comparison ha hb ra rb f fa fb⟩

end Coordinates


theorem Corrects.unique {T : Trace a C} {K L : M.X ≃ₜ M.X} (h : Corrects T K)
    (g : Corrects T L) : K = L := by
  apply Homeomorph.ext
  intro y
  let R := T.step.glue.rounding
  by_cases hy : C.outgoing.map y ∈ range R.chart
  · have m : y ∈ C.outgoing.map ⁻¹' range (edge R) := by rw [edge_range T]; exact hy
    obtain ⟨p,hp⟩ := m
    let f := boundaryOrder R
    have fixed (w : ℝ) (hw : R.support ≤ |w|) : f w = w :=
      (boundaryOrder_apply R w).trans (boundary_fixed R w hw)
    have hq : f.symm p.2.val ∈ Ioo (-R.radius) R.radius := by
      have h1 : f (-R.radius) = -R.radius := fixed _ (by
        rw [abs_neg,abs_of_pos (R.pos.trans R.small)]; exact R.small.le)
      have h2 : f R.radius = R.radius := fixed _ (by
        rw [abs_of_pos (R.pos.trans R.small)]; exact R.small.le)
      exact ⟨f.lt_iff_lt.mp (by rw [h1,f.apply_symm_apply]; exact p.2.property.1),
        f.lt_iff_lt.mp (by rw [h2,f.apply_symm_apply]; exact p.2.property.2)⟩
    let q : Edge k q R.radius := (p.1,⟨_,hq⟩)
    have e : p.2.val = boundaryCoord R q.2.val :=
      (f.apply_symm_apply _).symm.trans (boundaryOrder_apply _ _)
    exact (outgoing_embedding T).injective
      ((h.along y p q hp.symm rfl e).trans (g.along y p q hp.symm rfl e).symm)
  exact (h.away y hy).trans (g.away y hy).symm

private theorem edge_congr {S : HandleData.Rounding P}
    (left : ∀ z (p : leftHalf R.radius) (q : leftHalf S.radius),
        p.val = q.val → R.left (z,p) = S.left (z,q))
    (right : ∀ z (p : quadrant R.radius) (q : quadrant S.radius),
        p.val = q.val → R.right (z,p) = S.right (z,q))
    (p : Edge k q R.radius) (q : Edge k q S.radius)
    (ez : p.1 = q.1) (ew : p.2.val = q.2.val) : edge R p = edge S q := by
  let v := sharp R p.2.val (abs_lt.mpr p.2.property)
  let w := sharp S q.2.val (abs_lt.mpr q.2.property)
  have eq : v.val = w.val := by simp only [v,w,sharp,ew]
  by_cases h : 0 ≤ v.val.1
  · let l : leftHalf R.radius := ⟨v.val,v.property.1,h⟩
    let m : leftHalf S.radius := ⟨w.val,w.property.1,by rwa [← eq]⟩
    exact (R.oldChart (p.1,l)).symm.trans ((congrArg P.old
      ((left _ l m eq).trans (congrArg (fun z => S.left (z,m)) ez))).trans (S.oldChart (q.1,m)))
  · have h' : ¬ 0 ≤ w.val.1 := by rwa [← eq]
    let l : quadrant R.radius := ⟨v.val,v.property.1,(lt_of_not_ge h).le,v.property.2.resolve_left h⟩
    let m : quadrant S.radius := ⟨w.val,w.property.1,(lt_of_not_ge h').le,w.property.2.resolve_left h'⟩
    exact (R.blockChart (p.1,l)).symm.trans ((congrArg P.block
      ((right _ l m eq).trans (congrArg (fun z => S.right (z,m)) ez))).trans (S.blockChart (q.1,m)))

private theorem change_edge
    (J : angle R.radius ≃ₜ R.domain)
    (fixed : ∀ p, p.val ∉ square R.support → (J p).val = p.val)
    (diff : ∀ p, (J p).val.1 - (J p).val.2 = p.val.1 - p.val.2)
    (F : Y.X ≃ₜ Y.X)
    (onC : ∀ z p, F (R.chart (z,R.change p)) = R.chart (z,J p))
    (p q : Edge k q R.radius) (ez : p.1 = q.1) (ew : p.2.val = boundaryCoord R q.2.val) :
    F (edge R p) = edge R q := by
  let S := reround R J R.support R.pos R.small fixed F onC
  have m : boundaryCoord S p.2.val = boundaryCoord R q.2.val := by
    unfold boundaryCoord at *
    rw [dite_eq_left (show |p.2.val| < S.radius from abs_lt.mpr p.2.property)]
    exact (diff _).trans ((congrArg Prod.fst
      (sumDiff.apply_symm_apply (p.2.val,-|p.2.val|))).trans ew)
  unfold edge
  rw [onC]
  apply congrArg R.chart
  refine Prod.ext ez (Subtype.ext ?_)
  have h := boundary_image S _ (abs_lt.mpr p.2.property)
  rw [m] at h
  exact h.trans (boundary_image R _ (abs_lt.mpr q.2.property)).symm

structure ThinStep (T : Trace a C) (K : M.X ≃ₜ M.X) (t : ℝ) (f : Plane → Plane) where
  step : Step T.top C.outgoing a
  bottom : ∀ x, step.glue.old (T.parametrization (x,0)) = C.incoming.map x
  keep : step.endMap.keep = K ∘ T.step.endMap.keep
  insert : step.endMap.insert = K ∘ T.step.endMap.insert
  radius : step.glue.rounding.radius = T.step.glue.rounding.radius
  support : step.glue.rounding.support = t
  change : ∀ p, (step.glue.rounding.change p).val = f p.val
  left : ∀ z p q, Subtype.val p = Subtype.val q →
    T.step.glue.rounding.left (z,p) = step.glue.rounding.left (z,q)
  right : ∀ z p q, Subtype.val p = Subtype.val q →
    T.step.glue.rounding.right (z,p) = step.glue.rounding.right (z,q)

def ThinFamily (T : Trace a C) (K : M.X ≃ₜ M.X) (ε : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < ε → ∀ φ : RoundCompare.Profile δ,
    Nonempty (ThinStep T K (3*δ) (rescale δ abs φ.f))

private theorem rechart_step (T : Trace a C)
    (S : HandleData.Rounding T.step.glue.toPushout)
    (sub : T.step.glue.rounding.zone ⊆ S.zone)
    (eq : range S.chart = range T.step.glue.rounding.chart)
    (rad : S.radius = T.step.glue.rounding.radius)
    (left : ∀ z p q, Subtype.val p = Subtype.val q →
      T.step.glue.rounding.left (z,p) = S.left (z,q))
    (right : ∀ z p q, Subtype.val p = Subtype.val q →
      T.step.glue.rounding.right (z,p) = S.right (z,q))
    (diff : ∀ p q, Subtype.val p = Subtype.val q →
      (T.step.glue.rounding.change p).val.1 - (T.step.glue.rounding.change p).val.2 =
      (S.change q).val.1 - (S.change q).val.2)
    {δ : ℝ} (φ : RoundCompare.Profile δ) (hd : 0 < δ) (hs : 3*δ < S.support)
    (hg : S.graph = fun w => -φ.f w) :
    ∃ K : M.X ≃ₜ M.X, Corrects T K ∧ Nonempty (ThinStep T K (3*δ) (rescale δ abs φ.f)) := by
  let A : Attachment T.cylinder C.W (T.top.map ∘ a.a) := {
    toPushout := T.step.glue.toPushout
    foot := T.step.glue.foot
    rounding := S
    original := fun x hx => T.step.glue.original x (fun m => hx (sub m))
    added := fun x hx => T.step.glue.added x (fun m => hx (sub m))
    glue := fun x hx => T.step.glue.glue x (fun m => hx (sub m)) }
  let V : Trace a C := { T with
    step := ⟨A,T.step.endMap,T.step.oldEnd,T.step.newEnd⟩
    bottom := T.bottom }
  have h2 : 2*δ < 3*δ := by linarith
  have hr := hs.trans S.small
  obtain ⟨H,hf,hw,forward,_⟩ := thinChange hd (h2.trans hr) φ
  have he : region S.radius φ.f = S.domain := by rw [S.shape,hg]; rfl
  let J := H.trans (Homeomorph.setCongr he)
  have hj (p : angle S.radius) (h : p.val ∉ square (2*δ)) : (J p).val = p.val := hf p h
  have fix (p : angle S.radius) (h : p.val ∉ square S.support) : (J p).val = p.val :=
    hj p (fun m => h ((inSquare _ _).mpr (((inSquare _ _).mp m).trans (h2.trans hs))))
  obtain ⟨F,onC,off⟩ := moveChange S J fix
  let G := replaceChange A J (by positivity) h2 hr hj F onC off
  have st := straight_of_change V J fix hw F onC
  obtain ⟨bottom,K,hk⟩ := outgoing_action V F off
  obtain ⟨B,bk,bi⟩ := straightReplacement V F off st K hk
  let P : Step T.top C.outgoing a := {
    glue := G
    endMap := B
    oldEnd := by
      intro x
      rw [bk,Function.comp_apply,hk,V.step.oldEnd]
      rfl
    newEnd := by
      intro x
      rw [bi,Function.comp_apply,hk,V.step.newEnd]
      rfl }
  refine ⟨K,⟨?_,?_⟩,⟨⟨P,fun x => (congrArg F (T.bottom x)).trans (bottom x),
    bk,bi,rad,rfl,forward,left,right⟩⟩⟩
  · intro y hy
    apply (outgoing_embedding T).injective
    rw [hk]
    exact off _ (fun m => hy (eq ▸ (image_subset_range _ _ m : C.outgoing.map y ∈ range S.chart)))
  · intro y p qx ey ez ew
    let R := T.step.glue.rounding
    let lift := fun t : Edge k q R.radius =>
      (t.1, (⟨t.2.val,by rw [rad]; exact t.2.property⟩ : Ioo (-S.radius) S.radius))
    have el (t) : edge R t = edge S (lift t) := edge_congr R left right _ _ rfl rfl
    rw [hk,ey,el p,el qx]
    apply change_edge S J fix hw F onC _ _ ez
    refine ew.trans ?_
    unfold boundaryCoord
    rw [dite_eq_left (abs_lt.mpr qx.2.property),dite_eq_left (abs_lt.mpr (lift qx).2.property)]
    exact diff _ _ rfl

/-- The same end marking and sharp coordinates work for all sufficiently
small widths. In particular one can first choose the comparison germs and
only then choose the profile inside their common domain. -/
theorem thinFamily (T : Trace a C) :
    ∃ (K : M.X ≃ₜ M.X) (ε : ℝ), Corrects T K ∧ 0 < ε ∧ ThinFamily T K ε := by
  let R := T.step.glue.rounding
  obtain ⟨u,hu,h⟩ := rechart R
  let ε := min u (R.support / 3)
  have he : 0 < ε := lt_min hu (div_pos R.pos (by norm_num))
  have aux (δ : ℝ) (hd : 0 < δ) (lt : δ < ε) (φ : RoundCompare.Profile δ) :
      ∃ K : M.X ≃ₜ M.X, Corrects T K ∧ Nonempty (ThinStep T K (3*δ) (rescale δ abs φ.f)) := by
    obtain ⟨m,n⟩ := lt_min_iff.mp lt
    obtain ⟨S,rad,hg,sub,eq,le,l,r,d⟩ := h δ hd m φ
    exact rechart_step T S sub eq rad l r d φ hd ((show 3*δ < R.support by linarith).trans_le le) hg
  obtain ⟨δ,hd,lt⟩ := exists_between he
  obtain ⟨φ⟩ := standardProfile δ hd
  obtain ⟨K,hk,_⟩ := aux δ hd lt φ
  refine ⟨K,ε,hk,he,?_⟩
  intro d a b ψ
  obtain ⟨J,hj,m⟩ := aux d a b ψ
  exact hj.unique hk ▸ m

def ThinStep.trace {T : Trace a C} {K : M.X ≃ₜ M.X} {t : ℝ} {f : Plane → Plane}
    (A : ThinStep T K t f) : Trace a C :=
  { T with step := A.step, bottom := A.bottom }

theorem Compatible.rebuild {T : Trace a C} {Z : Trace a D} {H : Coordinates T Z}
    {K J : M.X ≃ₜ M.X} {r : ℝ} (h : Compatible H K J r)
    {t : ℝ} {f : Plane → Plane}
    (A : ThinStep T K t f) (B : ThinStep Z J t f) :
    ∃ G : Coordinates A.trace B.trace, G.Fits r := by
  let G : Coordinates A.trace B.trace :=
    ⟨H.cylinder,H.handle,H.face,H.body,H.cylinderSmooth,H.handleSmooth,H.bodySmooth,
      H.boundary_iff,H.free_iff,H.attach,H.wall_eq,H.center⟩
  refine ⟨G,⟨?_,?_,?_,?_,?_⟩⟩
  · intro x
    change H.body (B.step.glue.old (H.cylinder (T.parametrization (x,0)))) = _
    rw [h.bottom,B.bottom,h.incoming]
  · intro x
    obtain ⟨y,e,m⟩ := h.keep x
    change H.body (B.step.glue.old (H.cylinder (T.top.map x.val))) = D.outgoing.map (A.step.endMap.keep x)
    rw [e,← B.step.oldEnd,B.keep,A.keep]
    exact m
  · intro x
    obtain ⟨y,e,m⟩ := h.insert x
    change H.body (B.step.glue.block (H.handle (free x))) = D.outgoing.map (A.step.endMap.insert x)
    rw [e,← B.step.newEnd,B.insert,A.insert]
    exact m
  · intro z x y e m
    let p : leftHalf T.step.glue.rounding.radius :=
      ⟨x.val,by rw [← A.radius]; exact x.property⟩
    let q : leftHalf Z.step.glue.rounding.radius :=
      ⟨y.val,by rw [← B.radius]; exact y.property⟩
    exact (congrArg H.cylinder (A.left z p x rfl).symm).trans
      ((h.left z p q e m).trans (B.left z q y rfl))
  · intro z x y e m
    let p : quadrant T.step.glue.rounding.radius :=
      ⟨x.val,by rw [← A.radius]; exact x.property⟩
    let q : quadrant Z.step.glue.rounding.radius :=
      ⟨y.val,by rw [← B.radius]; exact y.property⟩
    exact (congrArg H.handle (A.right z p x rfl).symm).trans
      ((h.right z p q e m).trans (B.right z q y rfl))

theorem reduction
    (align : ∀ {d k q : ℕ} {L M : Closed.{u} d} {a : Framing L k q} {C D : Cobordism L M},
      0 < k → 0 < q → ∀ (T : Trace a C) (Z : Trace a D),
      T.step.endMap.keep = Z.step.endMap.keep → T.step.endMap.insert = Z.step.endMap.insert →
      ∀ K J : M.X ≃ₜ M.X, Corrects T K → Corrects Z J →
      ∃ (H : Coordinates T Z) (r : ℝ), 0 < r ∧ Compatible H K J r) :
    rimAlignmentType.{u} := by
  intro d k q L M a C D hk hq T Z keep ins
  obtain ⟨K,u,ck,hu,tk⟩ := thinFamily T
  obtain ⟨J,v,cj,hv,tj⟩ := thinFamily Z
  obtain ⟨H,w,hw,h⟩ := align hk hq T Z keep ins K J ck cj
  let r := min w (min T.step.glue.rounding.radius Z.step.glue.rounding.radius)
  have hr : 0 < r := lt_min hw (lt_min
    (T.step.glue.rounding.pos.trans T.step.glue.rounding.small)
    (Z.step.glue.rounding.pos.trans Z.step.glue.rounding.small))
  obtain ⟨δ,hd,lt⟩ := exists_between (lt_min hu (lt_min hv (div_pos hr (by norm_num : (0:ℝ) < 3))))
  rw [lt_min_iff,lt_min_iff] at lt
  obtain ⟨φ⟩ := standardProfile δ hd
  obtain ⟨A⟩ := tk δ hd lt.1 φ
  obtain ⟨B⟩ := tj δ hd lt.2.1 φ
  obtain ⟨G,fit⟩ := h.rebuild A B
  have ht : 3*δ < r := by linarith [lt.2.2]
  have rw' : r ≤ w := min_le_left _ _
  have fit' : G.Fits r := {
    fit with
    left := fun z p t e m => fit.left z p t e
      ((inSquare _ _).mpr (((inSquare _ _).mp m).trans_le rw'))
    right := fun z p t e m => fit.right z p t e
      ((inSquare _ _).mpr (((inSquare _ _).mp m).trans_le rw')) }
  have ra : r ≤ T.step.glue.rounding.radius := (min_le_right _ _).trans (min_le_left _ _)
  have rb : r ≤ Z.step.glue.rounding.radius := (min_le_right _ _).trans (min_le_right _ _)
  exact ⟨A.trace,G.finish fit' (A.support.trans_lt ht) (B.support.trans_lt ht)
    (ra.trans_eq A.radius.symm) (rb.trans_eq B.radius.symm) _ A.change B.change⟩


theorem extendEnd (Z : Trace a D) (I : EndIsotopy M) :
    ∃ F : D.W.X ≃ₜ D.W.X, (∀ y, matchesAt (charts D.W.smooth) (charts D.W.smooth) F y) ∧
      (∀ x, F (D.incoming.map x) = D.incoming.map x) ∧
      ∀ y, F (D.outgoing.map y) = D.outgoing.map (I.path 1 y) := by
  let H := Z.collars.right
  let r := H.width / 2
  have hr : 0 < r := half_pos H.pos
  have lt : r < H.width := half_lt_self H.pos
  let χ := fun t : ℝ => Real.smoothTransition (1 - t/r)
  have dχ : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.div_const _))
  have cχ : Continuous (fun p : M.X × Ico (0:ℝ) H.width => (χ p.2.val,p.1)) :=
    (dχ.continuous.comp (continuous_subtype_val.comp continuous_snd)).prodMk continuous_fst
  let g : M.X × Ico (0:ℝ) H.width ≃ₜ M.X × Ico (0:ℝ) H.width := {
    toFun := fun p => (I.path (χ p.2.val) p.1,p.2)
    invFun := fun p => ((I.path (χ p.2.val)).symm p.1,p.2)
    left_inv := fun p => Prod.ext ((I.path _).symm_apply_apply _) rfl
    right_inv := fun p => Prod.ext ((I.path _).apply_symm_apply _) rfl
    continuous_toFun := (I.cont.comp cχ).prodMk continuous_snd
    continuous_invFun := (I.back.comp cχ).prodMk continuous_snd }
  let K := H.j '' {p | p.2.val ≤ r}
  have ck : IsClosed K := by
    let : CompactSpace M.X := M.closed.1
    let : T2Space D.W.X := D.W.smooth.topologicalManifold.hausdorff
    have sub : Icc (0:ℝ) r ⊆ range (Subtype.val : Ico (0:ℝ) H.width → ℝ) :=
      fun t h => ⟨⟨t,h.1,h.2.trans_lt lt⟩,rfl⟩
    have c := (isCompact_univ (X := M.X)).prod
      (IsEmbedding.subtypeVal.isInducing.isCompact_preimage' isCompact_Icc sub)
    have eq : K = H.j '' (univ ×ˢ (Subtype.val ⁻¹' Icc (0:ℝ) r : Set (Ico (0:ℝ) H.width))) := by
      apply congrArg (H.j '' ·)
      ext p
      exact ⟨fun h => ⟨mem_univ _,p.2.property.1,h⟩,fun h => h.2.2⟩
    rw [eq]
    exact (c.image H.product.1.continuous).isClosed
  have sub : closure K ⊆ range H.j := by
    rw [ck.closure_eq]
    exact image_subset_range _ _
  have fix (p) (h : H.j p ∉ K) : g p = p := by
    have m : r < p.2.val := lt_of_not_ge (fun he => h ⟨p,he,rfl⟩)
    have e : χ p.2.val = 0 := Real.smoothTransition.zero_of_nonpos
      (sub_nonpos.mpr ((one_le_div hr).mpr m.le))
    refine Prod.ext ?_ rfl
    change I.path (χ p.2.val) p.1 = p.1
    rw [e,I.start]
  obtain ⟨F,hf,off⟩ := extendChart H.product.1 g K sub fix
  have prod : openProduct (pair (charts M.smooth) (ambient Subtype.val))
      (charts D.W.smooth) (H.j ∘ g) := by
    refine ⟨H.product.1.comp g.isOpenEmbedding,?_⟩
    intro _ m s p x _
    refine Iff.trans ?_ (H.product.2 _ m s (g ∘ p) x rfl)
    have aux (h : ambient Subtype.val s (Prod.snd ∘ p) x) :=
      I.plots (fun y => χ (p y).2.val) (Prod.fst ∘ p) x
        (Radial.ambient_comp h isOpen_univ (mem_univ _) dχ.contDiffOn)
    exact ⟨fun h => ⟨(aux h.2).mp h.1,h.2⟩,fun h => ⟨(aux h.2).mpr h.1,h.2⟩⟩
  refine ⟨F,?_,?_,?_⟩
  · intro y
    by_cases h : y ∈ range H.j
    · obtain ⟨p,rfl⟩ := h
      exact match_products (C := D) (D := D) H.product prod F hf p
    have he : F =ᶠ[𝓝 y] id := by
      filter_upwards [ck.isOpen_compl.mem_nhds (show y ∈ Kᶜ from fun m =>
        h (sub (subset_closure m)))] with z hz
      exact off _ hz
    exact unchanged (Y := D.W) id F y (fun _ _ _ _ _ => Iff.rfl) he
  · intro x
    apply off
    rintro ⟨p,_,hp⟩
    have e := (H.inward p).mp (hp.symm ▸ (D.incoming.incl x).property)
    have b : p = (p.1,⟨0,le_rfl,H.pos⟩) := Prod.ext rfl (Subtype.ext e)
    have eq : D.outgoing.map p.1 = D.incoming.map x := (H.base _).symm.trans
      ((congrArg H.j b.symm).trans hp)
    exact Set.disjoint_left.mp D.separate (mem_range_self x) ⟨_,Subtype.ext eq⟩
  · intro y
    rw [← H.base y,hf,← H.base (I.path 1 y)]
    apply congrArg H.j
    refine Prod.ext ?_ rfl
    change I.path (χ 0) y = _
    simp [χ]

/-- The end correction can be constructed independently on M. Here the
body field of H is unused and can be supplied by the identity. -/
theorem compatible_of_isotopy {T : Trace a C} {Z : Trace a D}
    (H : Coordinates T Z) (K J : M.X ≃ₜ M.X) (r : ℝ) (I : EndIsotopy M)
    (bottom : ∀ x, H.cylinder (T.parametrization (x,0)) = Z.parametrization (x,0))
    (keep : ∀ x : complement a, ∃ y : complement a,
      H.cylinder (T.top.map x.val) = Z.top.map y.val ∧
      I.path 1 (J (Z.step.endMap.keep y)) = K (T.step.endMap.keep x))
    (insert : ∀ x : Wall q k, ∃ y : Wall q k, H.handle (free x) = free y ∧
      I.path 1 (J (Z.step.endMap.insert y)) = K (T.step.endMap.insert x))
    (left : ∀ z p t, Subtype.val p = Subtype.val t → Subtype.val p ∈ square r →
      H.cylinder (T.step.glue.rounding.left (z,p)) = Z.step.glue.rounding.left (z,t))
    (right : ∀ z p t, Subtype.val p = Subtype.val t → Subtype.val p ∈ square r →
      H.handle (T.step.glue.rounding.right (z,p)) = Z.step.glue.rounding.right (z,t)) :
    ∃ G : Coordinates T Z, Compatible G K J r := by
  obtain ⟨F,smooth,fix,act⟩ := extendEnd Z I
  let G : Coordinates T Z := { H with body := F, bodySmooth := smooth }
  refine ⟨G,bottom,fix,?_,?_,left,right⟩
  · intro x
    obtain ⟨y,e,h⟩ := keep x
    exact ⟨y,e,(act _).trans (congrArg D.outgoing.map h)⟩
  · intro x
    obtain ⟨y,e,h⟩ := insert x
    exact ⟨y,e,(act _).trans (congrArg D.outgoing.map h)⟩


/-- In the corrected smooth product on the outgoing manifold, the two
original sharp half-collars have exactly the common signed parameter. -/
theorem Corrects.seam {T : Trace a C} {K : M.X ≃ₜ M.X} (h : Corrects T K)
    (j : Edge k q T.step.glue.rounding.radius → M.X) (ej : IsOpenEmbedding j)
    (hj : ∀ p, C.outgoing.map (j p) = edge T.step.glue.rounding p) :
    openProduct (edgePlots k q T.step.glue.rounding.radius) (charts M.smooth) (K ∘ j) := by
  let R := T.step.glue.rounding
  let f := boundaryOrder R
  have sub (w : Ioo (-R.radius) R.radius) : f.symm w.val ∈ Ioo (-R.radius) R.radius := by
    have fixed (v : ℝ) (hv : R.support ≤ |v|) : f v = v :=
      (boundaryOrder_apply R v).trans (boundary_fixed R v hv)
    have h1 : f (-R.radius) = -R.radius := fixed _ (by
      rw [abs_neg,abs_of_pos (R.pos.trans R.small)]; exact R.small.le)
    have h2 : f R.radius = R.radius := fixed _ (by
      rw [abs_of_pos (R.pos.trans R.small)]; exact R.small.le)
    exact ⟨f.lt_iff_lt.mp (by rw [h1,f.apply_symm_apply]; exact w.property.1),
      f.lt_iff_lt.mp (by rw [h2,f.apply_symm_apply]; exact w.property.2)⟩
  let l := fun p : Edge k q R.radius => (p.1,(⟨_,sub p.2⟩ : Ioo (-R.radius) R.radius))
  have eq (p : Edge k q R.radius) : p.2.val = boundaryCoord R (l p).2.val :=
    (f.apply_symm_apply _).symm.trans (boundaryOrder_apply _ _)
  have e : C.outgoing.map ∘ K ∘ j = edge R ∘ l :=
    funext fun p => h.along _ _ _ (hj p) rfl (eq p)
  refine ⟨K.isOpenEmbedding.comp ej,?_⟩
  intro _ n s p x _
  refine Iff.trans ?_ (outgoing_plots T ((K ∘ j) ∘ p) x).symm
  change _ ↔ charts C.W.smooth s ((C.outgoing.map ∘ K ∘ j) ∘ p) x
  rw [e,Function.comp_assoc,edge_graph_plots]
  simp only [edgePlots,ambient,Function.comp_def,← eq]
  rfl

theorem Corrects.halves {T : Trace a C} {K : M.X ≃ₜ M.X} (h : Corrects T K) :
    (∀ x, matchesAt (fun s f t => charts L.smooth s (Subtype.val ∘ f) t)
      (charts M.smooth) (K ∘ T.step.endMap.keep) x) ∧
    ∀ x, matchesAt (wallPlots q k) (charts M.smooth) (K ∘ T.step.endMap.insert) x := by
  obtain ⟨J,ε,c,he,f⟩ := thinFamily T
  obtain ⟨δ,hd,lt⟩ := exists_between he
  obtain ⟨φ⟩ := standardProfile δ hd
  obtain ⟨A⟩ := f δ hd lt φ
  rw [h.unique c,← A.keep,← A.insert]
  exact ⟨A.step.endMap.keepSmooth,A.step.endMap.insertSmooth⟩

end Graph
end JointTopology.RelativeTrace
