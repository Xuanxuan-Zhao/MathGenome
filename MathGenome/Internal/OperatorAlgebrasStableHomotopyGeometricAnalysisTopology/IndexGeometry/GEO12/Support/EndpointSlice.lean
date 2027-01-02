import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.EndpointSlice
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.EndpointTower

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace IndexGeometry.GEO12.Parabolic.C06_05
open Systems Sobolev
namespace SliceTime
open IndexGeometry.GEO12.Localization
variable {M : Manifold} {K : Type} [RCLike K] {E : SmoothBundle M K}
  {G : Background E} {Q : QuasilinearData E} {J : Tower E}
  {α s a b T : ℝ} {v w : Path E} {n : ℕ}

lemma smoothD (G : Background E) (hv : SmoothPath (Ico s T) v) :
    SmoothPath (Ico s T) (timeDerivative (Ico s T) v) := by
  intro c
  let I := Ico s T
  let U := domain E c univ
  let f := fun p : X M × ℝ => Frozen.rep c (v p.2) p.1
  have hf : ContDiffOn ℝ ∞ f (U ×ˢ I) := hv c
  have hi := uniqueDiffOn_Ico s T
  have hu : UniqueDiffOn ℝ U := (Charts.domain_open G.closed _).uniqueDiffOn
  let d := fderivWithin ℝ f (U ×ˢ I)
  have hd : ContDiffOn ℝ ∞ (fun p => d p (0,1)) (U ×ˢ I) :=
    (hf.fderivWithin (hu.prod hi) (by simp : (∞ : ℕ∞ω)+1 ≤ (∞ : ℕ∞ω))).clm_apply contDiffOn_const
  apply hd.congr
  intro p hp
  let x := (chart c).symm p.1
  let z := fun t => E.coord c x (v t x)
  have hf' := (hf.differentiableOn (by simp) p hp).hasFDerivWithinAt
  have aux := hf'.comp_hasDerivWithinAt p.2
      (((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2)).hasDerivWithinAt)
      (show MapsTo (fun t => (p.1,t)) I (U ×ˢ I) from fun _ ht => ⟨hp.1,ht⟩)
  have h : HasDerivWithinAt z (d p (0,1)) I p.2 := aux
  let e := ((E.coord c x).symm.trans (E.coord x x)).toContinuousLinearEquiv
  let L := e.toContinuousLinearMap.restrictScalars ℝ
  have he := (L.hasFDerivAt.comp_hasDerivWithinAt p.2 h).derivWithin (hi _ hp.2)
  have eq : L ∘ z = fun t => E.coord x x (v t x) := by
    funext t
    exact congrArg (E.coord x x) ((E.coord c x).symm_apply_apply _)
  rw [eq] at he
  change E.coord c x (timeDerivative I v p.2 x) = _
  unfold timeDerivative
  rw [he]
  change E.coord c x ((E.coord x x).symm (E.coord x x ((E.coord c x).symm _))) = _
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]

lemma diff {t : ℝ} (ht : t ∈ Ico s T) (hv : SmoothPath (Ico s T) v) (x : M) :
    DifferentiableWithinAt ℝ (fun u => E.coord x x (v u x)) (Ico s T) t := by
  have hx : x ∈ patch E x := ⟨mem_extChartAt_source x, E.covers x⟩
  have hd : chart x x ∈ domain E x univ := ⟨x, ⟨hx, trivial⟩, rfl⟩
  have h := (hv x).comp (f := fun u : ℝ => (chart x x,u))
    (contDiffOn_const.prodMk contDiffOn_id) (s := Ico s T) (fun _ hu => ⟨hd, hu⟩)
  have he : (chart x).symm (chart x x) = x := (chart x).left_inv hx.1
  apply (h.differentiableOn (by simp) _ ht).congr_of_eventuallyEq
  · filter_upwards with u
    change E.coord x x (v u x) = E.coord x ((chart x).symm (chart x x)) (v u _)
    rw [he]
  · change E.coord x x (v t x) = E.coord x ((chart x).symm (chart x x)) (v t _)
    rw [he]

lemma spatialAdd (G : Background E) (ha : a ∈ Ico s T)
    (hv : SmoothPath (Ico s T) v) (hw : SmoothPath (Ico s T) w)
    (bv : SpatialBounds (Ico a T) v) (bw : SpatialBounds (Ico a T) w) :
    SpatialBounds (Ico a T) (v+w) := by
  intro k c S hc hs
  obtain ⟨C,hC⟩ := bv k c S hc hs
  obtain ⟨D,hD⟩ := bw k c S hc hs
  refine ⟨C+D, fun t ht x hx => ?_⟩
  have ht' : t ∈ Ico s T := ⟨ha.1.trans ht.1,ht.2⟩
  have hn := (Charts.domain_open (E := E) G.closed c).mem_nhds
    (show chart c x ∈ domain E c univ from ⟨x,⟨hs hx,trivial⟩,rfl⟩)
  have he : Frozen.rep c ((v+w) t) = Frozen.rep c (v t) + Frozen.rep c (w t) := by
    funext y
    simp [Frozen.rep]
  change ‖iteratedFDeriv ℝ k (Frozen.rep c ((v+w) t)) (chart c x)‖ ≤ _
  rw [he, iteratedFDeriv_add_apply
    (((Frozen.rep_smooth hv ht' c).contDiffAt hn).of_le (by simp : (k : ℕ∞ω) ≤ ∞))
    (((Frozen.rep_smooth hw ht' c).contDiffAt hn).of_le (by simp))]
  exact (norm_add_le _ _).trans (add_le_add (hC t ht x hx) (hD t ht x hx))

def Good (s a T : ℝ) (n : ℕ) (v : Path E) : Prop :=
  SmoothPath (Ico s T) v ∧
  ∀ j ≤ n, SpatialBounds (Ico a T) ((timeDerivative (Ico s T))^[j] v)

lemma Good.lower (hv : Good s a T (n+1) v) : Good s a T n v :=
  ⟨hv.1, fun j hj => hv.2 j (Nat.le_succ_of_le hj)⟩

lemma Good.next (G : Background E) (hv : Good s a T (n+1) v) :
    Good s a T n (timeDerivative (Ico s T) v) :=
  ⟨smoothD G hv.1, fun j hj => hv.2 (j+1) (Nat.succ_le_succ hj)⟩

lemma advance (ha : a ∈ Ico s T) (hv : SmoothPath (Ico s T) v)
    (hb : SpatialBounds (Ico a T) v)
    (he : EqOn (timeDerivative (Ico s T) v) w (Ico s T)) (hw : Good s a T n w) :
    Good s a T (n+1) v := by
  refine ⟨hv, ?_⟩
  rintro (_|j) hj
  · exact hb
  have eq : EqOn ((timeDerivative (Ico s T))^[j+1] v)
      ((timeDerivative (Ico s T))^[j] w) (Ico s T) := by
    clear hj
    induction j with
    | zero => exact he
    | succ j ih =>
      rw [Function.iterate_succ_apply' _ (j+1), Function.iterate_succ_apply' _ j w]
      intro t ht
      funext x
      unfold timeDerivative at ih ⊢
      congr 1
      exact derivWithin_congr (fun u hu => by rw [ih hu]) (by rw [ih ht])
  intro k c S hc hs
  obtain ⟨C,hC⟩ := hw.2 j (Nat.le_of_succ_le_succ hj) k c S hc hs
  refine ⟨C, fun t ht x hx => ?_⟩
  rw [eq (show t ∈ Ico s T from ⟨ha.1.trans ht.1,ht.2⟩)]
  exact hC t ht x hx

lemma Good.add (G : Background E) (ha : a ∈ Ico s T)
    (hv : Good s a T n v) (hw : Good s a T n w) : Good s a T n (v+w) := by
  induction n generalizing v w with
  | _ =>
    have sm : SmoothPath (Ico s T) (v+w) := by
      intro c
      simp only [Pi.add_apply,map_add]
      exact (hv.1 c).add (hw.1 c)
    have bd := spatialAdd G ha hv.1 hw.1 (hv.2 0 (Nat.zero_le _)) (hw.2 0 (Nat.zero_le _))
    first
    | exact ⟨sm, fun j hj => by obtain rfl := Nat.eq_zero_of_le_zero hj; exact bd⟩
    | rename_i n ih
      refine advance ha sm bd ?_ (ih (hv.next G) (hw.next G))
      intro t ht
      funext x
      simp only [timeDerivative,Pi.add_apply,map_add]
      rw [derivWithin_fun_add (diff ht hv.1 x) (diff ht hw.1 x),map_add]

lemma goodZero : Good s a T n (0 : Path E) := by
  have hz : timeDerivative (Ico s T) (0 : Path E) = 0 := by
    funext t x
    simp [timeDerivative]
  refine ⟨?_, fun j _ k c S _ _ => ?_⟩
  · intro c
    simp only [Pi.zero_apply,map_zero]
    exact contDiffOn_const
  rw [Function.iterate_fixed hz]
  exact ⟨0, fun t _ x _ => by simp [spatialJet,iteratedFDeriv_fun_zero]⟩

lemma goodSum (G : Background E) (ha : a ∈ Ico s T) {ι : Type} (S : Finset ι)
    (f : ι → Path E) (hf : ∀ i, Good s a T n (f i)) :
    Good s a T n (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (goodZero (E := E) (s := s) (a := a) (T := T) (n := n))
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact Good.add G ha (hf i) ih

lemma slabD {t : ℝ} (ht : t < b) (hb : b < T) (u : Path E) :
    timeDerivative (Icc s b) u t = timeDerivative (Ico s T) u t := by
  funext x
  unfold timeDerivative
  congr 1
  apply derivWithin_congr_set
  filter_upwards [gt_mem_nhds ht] with r hr
  exact propext ⟨fun h => ⟨h.1,h.2.trans_lt hb⟩,fun h => ⟨h.1,le_of_lt hr⟩⟩

lemma compatible (hc : TimeCompatible G Q J) (hv : SmoothPath (Ico s T) v)
    (had : ∀ t ∈ Ico s T, admissible G Q t (v t)) (m : ℕ) (h : List (Path E))
    (hh : ∀ w ∈ h, SmoothPath (Ico s T) w) :
    SmoothPath (Ico s T) (liftTower J m v h) ∧
    EqOn (timeDerivative (Ico s T) (liftTower J m v h))
      (liftTower J (m+1) v h + liftTower J m v (timeDerivative (Ico s T) v :: h) +
        ∑ i : Fin h.length,
          liftTower J m v (h.set i.val (timeDerivative (Ico s T) (h.get i)))) (Ico s T) := by
  have loc (b : ℝ) (hs : s < b) (hb : b < T) := by
    have sub : Icc s b ⊆ Ico s T := fun _ ht => ⟨ht.1,ht.2.trans_lt hb⟩
    have res (u : Path E) (hu : SmoothPath (Ico s T) u) : SmoothPath (Icc s b) u :=
      fun c => (hu c).mono (prod_mono Subset.rfl sub)
    exact hc s b hs v (res v hv) (fun t ht => had t (sub ht)) m h
      (fun w hw => res w (hh w hw))
  constructor
  · intro c p hp
    obtain ⟨b,ht,hb⟩ := exists_between hp.2.2
    apply ((loc b (hp.2.1.trans_lt ht) hb).1 c p ⟨hp.1,hp.2.1,ht.le⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (continuous_snd.continuousAt.preimage_mem_nhds (gt_mem_nhds ht))] with q hq hlt
    exact ⟨hq.1,hq.2.1,le_of_lt hlt⟩
  · intro t ht
    obtain ⟨b,htb,hb⟩ := exists_between ht.2
    have e := (loc b (ht.1.trans_lt htb) hb).2 t ⟨ht.1,htb.le⟩
    simp only [Pi.add_apply,Finset.sum_apply,liftTower,List.map_cons,List.map_set,
      slabD htb hb] at e ⊢
    exact e

lemma tower (hst : s < T) (ha : a ∈ Ico s T) (hQ : QuasilinearSystem G Q)
    (hα : 0 < α) (hα' : α < 1) (hm : Multilinear G J Q)
    (hs : ScaleSmooth G Q J α) (hc : TimeCompatible G Q J)
    (had : ∀ t ∈ Ico s T, admissible G Q t (v t))
    (hj : CompactJets G Q (Ico a T) v) (hv : Good s a T n v)
    (m : ℕ) (h : List (Path E)) (hh : ∀ w ∈ h, Good s a T n w) :
    Good s a T n (liftTower J m v h) := by
  induction n generalizing m h with
  | _ =>
    obtain ⟨sm,eq⟩ := compatible hc hv.1 had m h (fun w hw => (hh w hw).1)
    have bd := tower_spatial_bounds hst ha hQ hα hα' hm hs hc hv.1 had hj
      (hv.2 0 (Nat.zero_le _)) m h
      (fun w hw => ⟨(hh w hw).1,(hh w hw).2 0 (Nat.zero_le _)⟩)
    first
    | exact ⟨sm, fun j hj => by obtain rfl := Nat.eq_zero_of_le_zero hj; exact bd⟩
    | rename_i n ih
      apply advance ha sm bd eq
      have step := ih hv.lower
      refine Good.add G ha (Good.add G ha
        (step (m+1) h (fun w hw => (hh w hw).lower)) (step m _ ?_))
        (goodSum G ha _ _ ?_)
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hw
        · exact hv.next G
        · exact (hh w hw).lower
      · intro i
        apply step
        intro w hw
        rcases List.mem_or_eq_of_mem_set hw with hw | rfl
        · exact (hh w hw).lower
        · exact (hh _ (List.get_mem h i)).next G

end SliceTime

theorem slice_time_bounds : Specs.IndexGeometry.GEO12.Parabolic.EndpointSlice.expected := by
  intro M K inst E G Q α s a T F v hst ha hQ hf hv had hj n hb
  obtain ⟨hα,hα',J,hJ,hm,hs,hc⟩ := hf
  rw [show (fun t => F t (v t)) = liftTower J 0 v [] from funext fun t => (hJ t (v t)).symm]
  exact SliceTime.tower (n := n) hst ha hQ hα hα' hm hs hc had hj ⟨hv,hb⟩ 0 [] (by simp)

end IndexGeometry.GEO12.Parabolic.C06_05
