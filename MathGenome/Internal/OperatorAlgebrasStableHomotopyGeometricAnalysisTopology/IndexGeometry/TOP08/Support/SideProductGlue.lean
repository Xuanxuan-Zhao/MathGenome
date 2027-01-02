import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SideProductGlue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

noncomputable section
namespace IndexGeometry.TOP08.SideMorse.Product
open JointTopology HandleData MorseData Set Topology SmoothManifolds Filter
universe u v
namespace Gluing
variable {d : ℕ} {C : Region.{u} d} {g : C.W.X → ℝ} {U V : Set C.W.X}
  {a b c e : ℝ} {i : U × Icc a c → C.W.X} {j : V × Icc b e → C.W.X}

private theorem Band.slice (hi : Band C g U a c i) (t : Icc a c)
    (z : C.W.X) (hz : g z = t.val) : ∃ x, i (x,t) = z := by
  have h : z ∈ range i := by
    rw [hi.2.1]
    change g z ∈ Icc a c
    rw [hz]
    exact t.property
  obtain ⟨⟨x,s⟩,rfl⟩ := h
  have eq : s = t := Subtype.ext ((hi.2.2.2.1 x s).symm.trans hz)
  exact ⟨x,by rw [eq]⟩

private theorem transition (hi : Band C g U a c i) (hj : Band C g V b e j)
    (ab : a < b) (ce : c < e) :
    ∃ T : Icc b c → U → V, (∀ t, Function.Bijective (T t)) ∧
      ∀ t x, j (T t x,⟨t.val,t.property.1,t.property.2.trans ce.le⟩) =
        i (x,⟨t.val,ab.le.trans t.property.1,t.property.2⟩) := by
  let l (t : Icc b c) : Icc a c := ⟨t.val,ab.le.trans t.property.1,t.property.2⟩
  let r (t : Icc b c) : Icc b e := ⟨t.val,t.property.1,t.property.2.trans ce.le⟩
  choose T hT using fun (t : Icc b c) (x : U) =>
    hj.slice (r t) (i (x,l t)) (hi.2.2.2.1 x _)
  refine ⟨T,fun t => ⟨?_,?_⟩,hT⟩
  · intro x y h
    exact congrArg Prod.fst (hi.1.injective
      ((hT t x).symm.trans (by rw [h,hT])))
  · intro y
    obtain ⟨x,hx⟩ := hi.slice (l t) (j (y,r t)) (hj.2.2.2.1 y _)
    exact ⟨x,congrArg Prod.fst (hj.1.injective ((hT t x).trans hx))⟩

private theorem cutoff (bc : b < c) :
    ∃ (m : Ioo b c) (h : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) h ∧
      (∀ t, t ≤ m.val → h t = t) ∧ (∀ t, c ≤ t → h t = m.val) ∧
      ∀ t, b ≤ t → h t ∈ Icc b c := by
  obtain ⟨m,bm,mc⟩ := exists_between bc
  let w (t : ℝ) := Real.smoothTransition ((t-m)/(c-m))
  have pos := sub_pos.mpr mc
  have lo (t : ℝ) (ht : t ≤ m) : w t = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr ht) pos.le)
  have hi (t : ℝ) (ht : c ≤ t) : w t = 1 :=
    Real.smoothTransition.one_of_one_le ((le_div_iff₀ pos).mpr (by linarith))
  refine ⟨⟨m,bm,mc⟩,fun t => t + w t * (m-t),?_,?_,?_,?_⟩
  · unfold w
    fun_prop
  · intro t ht
    simp [lo t ht]
  · intro t ht
    simp [hi t ht]
  · intro t ht
    rcases le_total t m with l|l
    · simpa [lo t l] using (show t ∈ Icc b c from ⟨ht,l.trans mc.le⟩)
    rcases le_total c t with r|r
    · simpa [hi t r] using (show m ∈ Icc b c from ⟨bm.le,mc.le⟩)
    have w0 : 0 ≤ w t := Real.smoothTransition.nonneg _
    have w1 : w t ≤ 1 := Real.smoothTransition.le_one _
    constructor
    · linarith [mul_le_mul_of_nonneg_right w1 (sub_nonneg.mpr l)]
    · linarith [mul_nonpos_of_nonneg_of_nonpos w0 (sub_nonpos.mpr l)]

variable {A : Type v}

/-- Common rules for convergence and for smooth test germs. -/
private structure Test (C : Region.{u} d) (A : Type v) where
  L : Filter A
  P : (A → C.W.X) → Prop
  Q : (A → ℝ) → Prop
  changeP : ∀ {f g}, f =ᶠ[L] g → (P f ↔ P g)
  changeQ : ∀ {f g}, f =ᶠ[L] g → (Q f ↔ Q g)
  smooth : ∀ {f h}, ContDiff ℝ (⊤ : ℕ∞) h → Q f → Q (h ∘ f)
  band : ∀ {l r : ℝ} {D : Set C.W.X} {G : C.W.X → ℝ} {p : D × Icc l r → C.W.X},
    Band C G D l r p → ∀ (x : A → D) (t : A → Icc l r),
    P (fun y => p (x y,t y)) ↔ P (fun y => (x y).val) ∧ Q (fun y => (t y).val)

private def convergence (C : Region.{u} d) (z : A) (L : Filter A) (hz : pure z ≤ L) :
    Test C A where
  L := L
  P f := Tendsto f L (𝓝 (f z))
  Q f := Tendsto f L (𝓝 (f z))
  changeP := by
    intro f g h
    have e : f z = g z := h.filter_mono hz
    rw [e,tendsto_congr' h]
  changeQ := by
    intro f g h
    have e : f z = g z := h.filter_mono hz
    rw [e,tendsto_congr' h]
  smooth := fun {_ _} h hf => h.continuous.continuousAt.tendsto.comp hf
  band := by
    intro l r D G p hp x t
    have eq := hp.1.toIsInducing.tendsto_nhds_iff
      (f := fun y => (x y,t y)) (l := L) (y := (x z,t z))
    refine eq.symm.trans ?_
    refine Iff.trans ?_ (and_congr (IsInducing.subtypeVal.tendsto_nhds_iff (f := x) (y := x z) (l := L))
      (IsInducing.subtypeVal.tendsto_nhds_iff (f := t) (y := t z) (l := L)))
    exact ⟨fun h => ⟨(continuous_fst.tendsto _).comp h,(continuous_snd.tendsto _).comp h⟩,fun h => h.1.prodMk_nhds h.2⟩

private def germs (C : Region.{u} d) {n : ℕ} {s : Set (ModelData.Euclidean n)} (z : s) :
    Test C s where
  L := 𝓝 z
  P f := charts C.W.smooth s f z
  Q f := ambient id s f z
  changeP := by
    suffices H : ∀ f g : s → C.W.X, f =ᶠ[𝓝 z] g →
        charts C.W.smooth s f z → charts C.W.smooth s g z from
      fun {f g} h => ⟨H f g h,H g f h.symm⟩
    intro f g h hf
    refine ⟨hf.1.congr h,?_⟩
    intro c hc hm
    obtain ⟨B,o,m,F,dF,eF⟩ := hf.2 c hc (h.eq_of_nhds.symm ▸ hm)
    exact ⟨B,o,m,F,dF,eF.trans (h.fun_comp _)⟩
  changeQ := by
    intro f g h
    constructor
    · rintro ⟨B,o,m,F,dF,eF⟩
      exact ⟨B,o,m,F,dF,eF.trans h⟩
    · rintro ⟨B,o,m,F,dF,eF⟩
      exact ⟨B,o,m,F,dF,eF.trans h.symm⟩
  smooth := by
    rintro f h dh ⟨B,o,m,F,dF,eF⟩
    exact ⟨B,o,m,h ∘ F,dh.comp_contDiffOn dF,eF.fun_comp h⟩
  band := fun hp x t => (hp.2.2.1 _ n s (fun y => (x y,t y)) z rfl).symm

private theorem compareTests (hi : Band C g U a c i) (hj : Band C g V b e j)
    (ab : a < b) (ce : c < e) (m : Ioo b c)
    (h : ℝ → ℝ) (dh : ContDiff ℝ (⊤ : ℕ∞) h)
    (H : Icc a e → Icc b c) (hh : ∀ t, b ≤ t.val → (H t).val = h t.val)
    (T : Icc b c → U → V)
    (tr : ∀ t x, j (T t x,⟨t.val,t.property.1,t.property.2.trans ce.le⟩) =
        i (x,⟨t.val,ab.le.trans t.property.1,t.property.2⟩))
    (k : U × Icc a e → C.W.X)
    (lo : ∀ x (t : Icc a e) (l : t.val ≤ m.val),
      k (x,t) = i (x,⟨t.val,t.property.1,l.trans m.property.2.le⟩))
    (up : ∀ x (t : Icc a e) (l : b ≤ t.val),
      k (x,t) = j (T (H t) x,⟨t.val,l,t.property.2⟩))
    (D : Test C A) (x : A → U) (t : A → Icc a e) (z : A)
    (ht : Tendsto (fun y => (t y).val) D.L (𝓝 (t z).val)) :
    D.P (fun y => k (x y,t y)) ↔ D.P (fun y => (x y).val) ∧ D.Q (fun y => (t y).val) := by
  rcases lt_or_ge (t z).val m.val with low|high
  · let r (y : A) : Icc a c := if l : (t y).val ≤ m.val then
      ⟨_,(t y).property.1,l.trans m.property.2.le⟩ else ⟨a,le_rfl,(ab.trans (m.property.1.trans m.property.2)).le⟩
    have ev := ht.eventually (gt_mem_nhds low)
    refine (D.changeP (g := fun y => i (x y,r y)) ?_).trans
      ((D.band hi x r).trans (and_congr_right fun _ => D.changeQ ?_))
    · filter_upwards [ev] with y hy
      rw [lo _ _ (le_of_lt hy)]
      simp only [r,dite_eq_left (le_of_lt hy)]
    · filter_upwards [ev] with y hy
      simp only [r,dite_eq_left (le_of_lt hy)]
  · let r (y : A) : Icc b e := if l : b ≤ (t y).val then
      ⟨_,l,(t y).property.2⟩ else ⟨b,le_rfl,(m.property.1.trans (m.property.2.trans ce)).le⟩
    have ev := ht.eventually (lt_mem_nhds (m.property.1.trans_le high))
    let u := H ∘ t
    let X (y : A) := T (u y) (x y)
    have rt : (fun y => (r y).val) =ᶠ[D.L] (fun y => (t y).val) := by
      filter_upwards [ev] with y hy
      simp only [r,dite_eq_left (le_of_lt hy)]
    refine (D.changeP (g := fun y => j (X y,r y)) ?_).trans
      ((D.band hj X r).trans ((and_congr Iff.rfl (D.changeQ rt)).trans ?_))
    · filter_upwards [ev] with y hy
      rw [up _ _ (le_of_lt hy)]
      simp only [r,dite_eq_left (le_of_lt hy),X,u,Function.comp_apply]
    apply and_congr_left
    intro qt
    have qu : D.Q (fun y => (u y).val) := by
      refine (D.changeQ ?_).mpr (D.smooth dh qt)
      filter_upwards [ev] with y hy
      exact hh _ (le_of_lt hy)
    let l' (y : A) : Icc a c := ⟨_,ab.le.trans (u y).property.1,(u y).property.2⟩
    let r' (y : A) : Icc b e := ⟨_,(u y).property.1,(u y).property.2.trans ce.le⟩
    have eq := (D.band hj X r').symm.trans
      ((D.changeP (Eventually.of_forall fun y => tr (u y) (x y))).trans (D.band hi x l'))
    exact ⟨fun p => (eq.mp ⟨p,qu⟩).1,fun p => (eq.mpr ⟨p,qu⟩).1⟩

private theorem inducing {k : U × Icc a e → C.W.X} (cg : Continuous g)
    (height : ∀ z, g (k z) = z.2.val)
    (cmp : ∀ (D : Test C (U × Icc a e)) (z : U × Icc a e),
      Tendsto (fun y : U × Icc a e => y.2.val) D.L (𝓝 z.2.val) →
      (D.P k ↔ D.P (fun y => y.1.val) ∧ D.Q (fun y => y.2.val))) :
    IsInducing k := by
  apply isInducing_iff_nhds.mpr
  intro z
  apply le_antisymm
  · have ht := (continuous_subtype_val.comp continuous_snd :
        Continuous (fun y : U × Icc a e => y.2.val)).tendsto z
    exact tendsto_iff_comap.mp ((cmp (convergence C z _ (pure_le_nhds z)) z ht).mpr
      ⟨(continuous_subtype_val.comp continuous_fst).tendsto z,ht⟩)
  · let L := comap k (𝓝 (k z))
    have hz : pure z ≤ L := tendsto_iff_comap.mp (by
      rw [Tendsto,map_pure]
      exact pure_le_nhds _)
    have hk : Tendsto k L (𝓝 (k z)) := tendsto_comap
    have ht : Tendsto (fun y : U × Icc a e => y.2.val) L (𝓝 z.2.val) := by
      simpa only [Function.comp_def,height] using (cg.tendsto _).comp hk
    have hx : Tendsto (fun y : U × Icc a e => y.1.val) L (𝓝 z.1.val) :=
      ((cmp (convergence C z L hz) z ht).mp hk).1
    have hf := (IsInducing.subtypeVal.tendsto_nhds_iff (f := Prod.fst) (y := z.1) (l := L)).mpr hx
    have hs := (IsInducing.subtypeVal.tendsto_nhds_iff (f := Prod.snd) (y := z.2) (l := L)).mpr ht
    have hid : Tendsto id L (𝓝 z) := hf.prodMk_nhds hs
    rw [Tendsto,map_id] at hid
    exact hid

private theorem plotTime {n : ℕ} {s : Set (ModelData.Euclidean n)} {z : s}
    {t : s → ℝ} (ht : ambient id s t z) : ContinuousAt t z := by
  obtain ⟨B,o,m,F,dF,eF⟩ := ht
  exact ((dF.continuousOn.continuousAt (o.mem_nhds m)).comp
    (continuous_subtype_val.continuousAt (x := z))).congr eF

end Gluing
open Gluing

set_option maxHeartbeats 1000000 in
theorem glueBands : Gluing.glueType.{u} := by
  intro d C g U V a b c e cg ha ab bc ce he i j hi hj
  obtain ⟨T,bij,tr⟩ := transition hi hj ab ce
  obtain ⟨m,h,dh,low,high,bounds⟩ := cutoff bc
  let M : Icc b c := ⟨m.val,m.property.1.le,m.property.2.le⟩
  let H (t : Icc a e) : Icc b c :=
    if l : b ≤ t.val then ⟨h t.val,bounds _ l⟩ else M
  have hh (t : Icc a e) (l : b ≤ t.val) : (H t).val = h t.val := by
    simp only [H,dite_eq_left l]
  let k (z : U × Icc a e) := if l : b ≤ z.2.val then
      j (T (H z.2) z.1,⟨_,l,z.2.property.2⟩)
    else i (z.1,⟨_,z.2.property.1,(lt_of_not_ge l).le.trans bc.le⟩)
  have up (x : U) (t : Icc a e) (l : b ≤ t.val) :
      k (x,t) = j (T (H t) x,⟨t.val,l,t.property.2⟩) := by
    simp only [k,dite_eq_left l]
  have lo (x : U) (t : Icc a e) (l : t.val ≤ m.val) :
      k (x,t) = i (x,⟨t.val,t.property.1,l.trans m.property.2.le⟩) := by
    by_cases q : b ≤ t.val
    · rw [up _ _ q]
      have eq : H t = ⟨t.val,q,l.trans m.property.2.le⟩ :=
        Subtype.ext ((hh t q).trans (low _ l))
      rw [eq]
      exact tr _ _
    · simp only [k,dite_eq_right q]
  have height (z : U × Icc a e) : g (k z) = z.2.val := by
    obtain ⟨x,t⟩ := z
    rcases le_total t.val m.val with l|r
    · rw [lo _ _ l,hi.2.2.2.1]
    · rw [up _ _ (m.property.1.le.trans r),hj.2.2.2.1]
  refine ⟨k,T M,⟨⟨?_,?_⟩,?_,?_,fun x t => height (x,t),?_⟩,(bij M).2,?_,?_⟩
  · apply Gluing.inducing cg height
    intro D z ht
    exact compareTests hi hj ab ce m h dh H hh T tr k lo up D Prod.fst Prod.snd z ht
  · rintro ⟨x,t⟩ ⟨y,s⟩ eq
    have ts : t = s := Subtype.ext ((height (x,t)).symm.trans
      ((congrArg g eq).trans (height (y,s))))
    subst s
    suffices x = y by rw [this]
    rcases le_total t.val m.val with l|r
    · rw [lo _ _ l,lo _ _ l] at eq
      exact congrArg Prod.fst (hi.1.injective eq)
    · have q := m.property.1.le.trans r
      rw [up _ _ q,up _ _ q] at eq
      exact (bij _).1 (congrArg Prod.fst (hj.1.injective eq))
  · ext z
    change z ∈ range k ↔ g z ∈ Icc a e
    constructor
    · rintro ⟨w,rfl⟩
      rw [height]
      exact w.2.property
    · intro hz
      let t : Icc a e := ⟨g z,hz⟩
      rcases le_total t.val m.val with l|r
      · obtain ⟨x,hx⟩ := hi.slice ⟨g z,hz.1,l.trans m.property.2.le⟩ z rfl
        exact ⟨(x,t),(lo x t l).trans hx⟩
      · have q := m.property.1.le.trans r
        obtain ⟨y,hy⟩ := hj.slice ⟨g z,q,hz.2⟩ z rfl
        obtain ⟨x,hx⟩ := (bij (H t)).2 y
        exact ⟨(x,t),by rw [up _ _ q,hx]; exact hy⟩
  · intro w n s f z _
    have cmp := compareTests hi hj ab ce m h dh H hh T tr k lo up
      (germs C z) (Prod.fst ∘ f) (Prod.snd ∘ f) z
    constructor
    · intro p
      exact (cmp (plotTime (t := fun y => (f y).2.val) p.2)).mpr p
    · intro p
      have ht : ContinuousAt (fun y => (f y).2.val) z := by
        simpa only [Function.comp_def,height] using cg.continuousAt.comp p.1
      exact (cmp ht).mp p
  · obtain ⟨w,hw⟩ := hi.2.2.2.2
    obtain ⟨v,hv⟩ := hj.2.2.2.2
    refine ⟨min w v,?_⟩
    intro p hp
    obtain ⟨x,hx⟩ := hw p (hp.trans_le (min_le_left w v))
    obtain ⟨y,hy⟩ := hv p (hp.trans_le (min_le_right w v))
    refine ⟨x,?_⟩
    intro t s eq
    rcases le_total t.val m.val with l|r
    · rw [lo _ _ l]
      exact hx _ _ eq
    · rw [up _ _ (m.property.1.le.trans r)]
      have fixed (u : Icc b c) : T u x = y := by
        let q : unitInterval := ⟨u.val,(ha.trans ab.le).trans u.property.1,
          u.property.2.trans (ce.le.trans he)⟩
        have eq' := (tr u x).trans (hx _ q rfl)
        exact congrArg Prod.fst (hj.1.injective
          (eq'.trans (hy ⟨u.val,u.property.1,u.property.2.trans ce.le⟩ q rfl).symm))
      rw [fixed]
      exact hy _ _ eq
  · intro x t s eq l
    rw [lo _ _ (l.trans m.property.1.le)]
    exact congrArg (fun r => i (x,r)) (Subtype.ext eq)
  · intro x t s eq l
    have q := bc.le.trans l
    have hm : H t = M := Subtype.ext ((hh t q).trans (high _ l))
    rw [up _ _ q,hm]
    exact congrArg (fun r => j (T M x,r)) (Subtype.ext eq)

end IndexGeometry.TOP08.SideMorse.Product
