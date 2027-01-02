import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultC06_05
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.QuasilinearLocal
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.QuasilinearBootstrap
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.QuasilinearEndpoint
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SliceRegularity

noncomputable section
open Set Filter Topology
open scoped Pointwise ContDiff ENNReal
namespace IndexGeometry.GEO12.Parabolic.C06_05
open Systems IndexGeometry.GEO12.Localization QuasilinearLocal
open Sobolev hiding Holder holderNorm
variable {M : Manifold} {K : Type} [RCLike K] {E : SmoothBundle M K}
  {G : Background E} {Q : QuasilinearData E} {F : Slice E} {v w : Path E}
  {α a b s T : ℝ} {I L : Set ℝ}

lemma getFull (hq : QuasilinearSystem G Q) (hf : SliceCondition G Q F) :
    ∃ α, FullSliceHypotheses G Q α F := by
  rcases hf with rfl | h
  · exact ⟨1/2, Support.SliceRegularity.full_zero G Q _ hq (by norm_num) (by norm_num)⟩
  exact h

def tr (s : ℝ) (v : Path E) : Path E := fun t => v (s+t)
@[simp] lemma tr_inv (s : ℝ) (v : Path E) : tr s (tr (-s) v) = v := by
  funext t
  simp [tr]
lemma tr_norm_le (G : Background E) (he : s +ᵥ I = L) (m : ℕ) (α : ℝ) (v : Path E) :
    holderNorm G.atlas I m α (tr s v) ≤ holderNorm G.atlas L m α v :=
  Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ =>
    shift_norm (M := M) (v := cutPath G v j i) he

lemma tr_norm (G : Background E) (he : s +ᵥ I = L) (m : ℕ) (α : ℝ) (v : Path E) :
    scaleNorm G.atlas I m α (tr s v) = scaleNorm G.atlas L m α v := by
  have h := tr_norm_le G (show -s +ᵥ L = I by rw [← he]; simp) m α (tr s v)
  rw [show tr (-s) (tr s v) = v by funext t; simp [tr]] at h
  exact congrArg ENNReal.toReal (le_antisymm (tr_norm_le G he m α v) h)

lemma tr_mem (he : s +ᵥ I = L) {m : ℕ} (hv : v ∈ Holder G.atlas L m α) :
    tr s v ∈ Holder G.atlas I m α :=
  ⟨hv.1,hv.2.1,hv.2.2.1,(tr_norm_le G he m α v).trans_lt hv.2.2.2.1,
    fun j i => shift_regular (M := M) (v := cutPath G v j i) he (hv.2.2.2.2 j i)⟩

lemma tr_smooth (he : s +ᵥ I = L) (hv : SmoothPath L v) : SmoothPath I (tr s v) :=
  fun x => (hv x).comp (f := fun p : X M × ℝ => (p.1,s+p.2)) (by fun_prop)
    (fun _ hp => ⟨hp.1,shift_mem he hp.2⟩)

lemma tr_dt (he : s +ᵥ I = L) (v : Path E) :
    timeDerivative I (tr s v) = tr s (timeDerivative L v) := by
  funext t x
  simp only [timeDerivative,tr,derivWithin]
  rw [fderivWithin_comp_add_left (f := fun u => E.coord x x (v u x)) s,he]

def tq (s : ℝ) (Q : QuasilinearData E) : QuasilinearData E :=
  let f := fun z : Jet E => (z.1,s+z.2.1,z.2.2)
  ⟨fun x => f ⁻¹' Q.allowed x,fun x => Q.A x ∘ f,fun x => Q.B x ∘ f⟩

lemma tr_system (s : ℝ) (hq : QuasilinearSystem G Q) : QuasilinearSystem G (tq s Q) := by
  refine ⟨fun x => ?_,fun x y hy t => hq.2 x y hy (s+t)⟩
  obtain ⟨ho,hp,ha,hb⟩ := hq.1 x
  let f := fun z : Jet E => (z.1,s+z.2.1,z.2.2)
  have h : ContDiff ℝ ∞ f := by unfold f; fun_prop
  exact ⟨ho.preimage h.continuous,fun z hz => hp (f z) hz,
    ha.comp h.contDiffOn (mapsTo_preimage _ _),hb.comp h.contDiffOn (mapsTo_preimage _ _)⟩

def tj (s : ℝ) (J : Tower E) : Tower E := fun m t => J m (s+t)
lemma tr_lift (s : ℝ) (J : Tower E) (m : ℕ) (v : Path E) (h : List (Path E)) :
    tr s (liftTower J m (tr (-s) v) (h.map (tr (-s)))) = liftTower (tj s J) m v h := by
  funext t
  simp [tr,liftTower,tj,List.map_map,Function.comp_def]


lemma inv_lift (s : ℝ) (J : Tower E) (m : ℕ) (v : Path E) (h : List (Path E)) :
    liftTower J m (tr (-s) v) (h.map (tr (-s))) = tr (-s) (liftTower (tj s J) m v h) := by
  funext t
  simp [tr,liftTower,tj,List.map_map,Function.comp_def]

lemma inv_ad (s : ℝ) (h : ∀ t ∈ Icc a b, admissible G (tq s Q) t (v t)) :
    ∀ t ∈ Icc (s+a) (s+b), admissible G Q t (tr (-s) v t) := by
  intro t ht
  have e : admissible G Q (s+(-s+t)) (v (-s+t)) := h _ (by constructor <;> linarith [ht.1,ht.2])
  rwa [add_neg_cancel_left] at e

set_option maxHeartbeats 800000 in
lemma tr_scale (s : ℝ) {J : Tower E} (h : ScaleSmooth G Q J α) :
    ScaleSmooth G (tq s Q) (tj s J) α := by
  intro k n a b hab v hv had
  have e : -s +ᵥ Icc (s+a) (s+b) = Icc a b := by simp
  obtain ⟨δ,C,hδ,hC,H⟩ := h k n _ _ (add_lt_add_right hab s) _ (tr_mem e hv) (inv_ad s had)
  refine ⟨δ,C,hδ,hC,?_⟩
  intro c d hac hcd hdb I X N Y R u hu hnu
  have f : -s +ᵥ Icc (s+c) (s+d) = I := by simp [I]
  have g : s +ᵥ I = Icc (s+c) (s+d) := by simp [I]
  have back {m} {w : Path E} (hw : tr (-s) w ∈ Holder G.atlas (Icc (s+c) (s+d)) m α) :
      w ∈ Holder G.atlas I m α := by simpa only [tr_inv] using tr_mem g hw
  obtain ⟨ha,hy,hx⟩ := H _ _ (add_le_add_right hac s) (add_lt_add_right hcd s)
    (add_le_add_right hdb s) _ (tr_mem f hu) (by unfold N at hnu; rw [← tr_norm G f _ _ (u-v)] at hnu; exact hnu)
  refine ⟨?_,?_,?_⟩
  · intro t ht
    have hh := ha _ (shift_mem g ht)
    simp only [tr,neg_add_cancel_left] at hh
    exact hh
  · intro w hw
    have hh := hy _ (tr_mem f hw)
    rw [← show [w].map (tr (-s)) = [tr (-s) w] from rfl,inv_lift,tr_norm G f,tr_norm G f] at hh
    exact ⟨back hh.1,hh.2⟩
  intro l hl hm B
  have hh := hx (l.map (tr (-s))) (by simpa) (by
    intro w hw
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hw
    exact tr_mem f (hm z hz))
  dsimp only at hh
  rw [inv_lift,tr_norm G f,List.map_map,
    show scaleNorm G.atlas (Icc (s+c) (s+d)) (k+2) α ∘ tr (-s) = N from
      funext (tr_norm G f _ _)] at hh
  refine ⟨back hh.1,hh.2.1,?_⟩
  intro w hw hn
  have hh' := hh.2.2 _ (tr_mem f hw) (by unfold N at hn; rw [← tr_norm G f _ _ (u+w-v)] at hn; exact hn)
  rw [show tr (-s) u + tr (-s) w = tr (-s) (u+w) by rfl,inv_lift,
    ← List.map_cons,inv_lift,tr_norm G f (k+2)] at hh'
  unfold R
  rw [← tr_norm G f k α (_ - _ - _)]
  exact hh'

lemma tr_time (s : ℝ) {J : Tower E} (h : TimeCompatible G Q J) :
    TimeCompatible G (tq s Q) (tj s J) := by
  intro a b hab I v hv had m l hl
  have e : -s +ᵥ Icc (s+a) (s+b) = I := by simp [I]
  have g : s +ᵥ I = Icc (s+a) (s+b) := by simp [I]
  obtain ⟨hs,hd⟩ := h _ _ (add_lt_add_right hab s) _ (tr_smooth e hv) (inv_ad s had)
    m (l.map (tr (-s))) (by
      intro w hw
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hw
      exact tr_smooth e (hl z hz))
  refine ⟨by rw [← tr_lift]; exact tr_smooth g hs,?_⟩
  intro t ht
  have ev (i : ℕ) (l : List (Path E)) :
      liftTower J i (tr (-s) v) (l.map (tr (-s))) (s+t) = liftTower (tj s J) i v l t :=
    congrFun (tr_lift s J i v l) t
  rw [← tr_lift s J m v l,tr_dt g]
  change timeDerivative _ _ (s+t) = _
  rw [hd _ (shift_mem g ht),ev,tr_dt e,← List.map_cons,ev]
  congr 1
  apply Fintype.sum_equiv (finCongr (List.length_map (tr (-s))))
  intro i
  simp only [List.get_eq_getElem,List.getElem_map,tr_dt e,finCongr_apply,Fin.val_cast,
    ← List.map_set,ev]

lemma tr_slice (s : ℝ) (hf : SliceHypotheses G Q α F) :
    SliceHypotheses G (tq s Q) α (fun t => F (s+t)) := by
  obtain ⟨h,h',J,hj,hm,hs,ht⟩ := hf
  exact ⟨h,h',tj s J,fun t => hj (s+t),fun m t => hm m (s+t),tr_scale s hs,tr_time s ht⟩


theorem smooth_short_time : shortTime := by
  intro M K inst E G Q F hq hf s z hz had
  obtain ⟨α,hs,hl⟩ := getFull hq hf
  let f : Slice E := fun t => F (s+t)
  have ha : admissible G (tq s Q) 0 z := by
    change admissible G Q (s+0) z
    rwa [add_zero]
  obtain ⟨C,r,T,_,_,ht,_,H⟩ := short_time G (tq s Q) f α (tr_system s hq) (tr_slice s hs) z hz ha
  obtain ⟨_,ha',_,_,u,hu,he,_⟩ := H T ⟨ht,le_rfl⟩
  have had' := (ha' u hu).1
  have hst : s < s+T := by linarith
  have e : -s +ᵥ Icc s (s+T) = Icc 0 T := by simp
  have hv := tr_mem (G := G) e (m := 2) (α := α) (v := u) hu.1
  have hz' : tr (-s) u s = z := by simp [tr,hu.2.1]
  have had'' : ∀ t ∈ Icc s (s+T), admissible G Q t (tr (-s) u t) := by
    simpa using inv_ad s had'
  have hd : ∀ t ∈ Icc s (s+T), timeDerivative (Icc s (s+T)) (tr (-s) u) t =
      evolution G Q F (tr (-s) u) t := by
    intro t ht'
    rw [tr_dt e]
    have h : timeDerivative (Icc 0 T) u (-s+t) - evolution G (tq s Q) f u (-s+t) = 0 :=
      he (shift_mem e ht')
    have h' : timeDerivative (Icc 0 T) u (-s+t) =
        evolution G Q F (fun _ => u (-s+t)) (s+(-s+t)) := sub_eq_zero.mp h
    rw [add_neg_cancel_left] at h'
    exact h'
  exact ⟨_,hst,_,hz',(bootstrap G Q hq α hs.1 hs.2.1 F hl _ _ hst _ hv
    (hz'.symm ▸ hz) had'' hd).2,fun t ht' => ⟨had'' t ht',hd t ht'⟩⟩

lemma restrict_sol (hab : a < b) (hi : Icc a b ⊆ I) (hv : SmoothSolution G Q F I v) :
    SmoothSolution G Q F (Icc a b) v := by
  refine ⟨fun x => (hv.1 x).mono (prod_mono Subset.rfl hi),fun t ht =>
    ⟨(hv.2 t (hi ht)).1,?_⟩⟩
  rw [← (hv.2 t (hi ht)).2]
  funext x
  unfold timeDerivative
  congr 1
  exact (((fixed_point_smooth hv.1 x).differentiableOn (by simp) t
    (hi ht)).hasDerivWithinAt.mono hi).derivWithin (uniqueDiffOn_Icc hab t ht)

lemma tr_sol (he : s +ᵥ I = L) (hv : SmoothSolution G Q F L v) :
    SmoothSolution G (tq s Q) (fun t => F (s+t)) I (tr s v) := by
  refine ⟨tr_smooth he hv.1,fun t ht => ⟨(hv.2 _ (shift_mem he ht)).1,?_⟩⟩
  rw [tr_dt he]
  exact (hv.2 _ (shift_mem he ht)).2



open Higher Flat
open Support.SliceRegularity hiding FullSliceHypotheses LowerOrderOnScales

lemma join_deriv {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f d : ℝ → V} (ha : a < T) (hb : T < b)
    (hl : ∀ t ∈ Icc a T, HasDerivWithinAt f (d t) (Icc a T) t)
    (hr : ∀ t ∈ Icc T b, HasDerivWithinAt f (d t) (Icc T b) t) :
    ∀ t ∈ Icc a b, HasDerivWithinAt f (d t) (Icc a b) t := by
  intro t ht
  rcases lt_trichotomy t T with h|rfl|h
  · apply (hl t ⟨ht.1,h.le⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h)] with x hx hx'
    exact ⟨hx.1,hx'.le⟩
  · rw [← Icc_union_Icc_eq_Icc ha.le hb.le]
    exact (hl _ ⟨ha.le,le_rfl⟩).union (hr _ ⟨le_rfl,hb.le⟩)
  apply (hr t ⟨h.le,ht.2⟩).mono_of_mem_nhdsWithin
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds h)] with x hx hx'
  exact ⟨hx'.le,hx.2⟩

variable {B : ℝ} {D : Set (X M)} {f : Fn M K}

lemma join_diff {β : ℝ} (hβ : 0 ≤ β) (hB : 0 ≤ B)
    (R : ℝ → ℝ → ℝ) (hR : ∀ t u, 0 ≤ R t u)
    (hm : ∀ t u x, |t-u| ≤ |t-x| → R t u ≤ R t x)
    (hs : ∀ t u, R t u = R u t)
    (g : ℝ → K)
    (h : ∀ J ∈ ({Icc a T,Icc T b} : Set (Set ℝ)), ∀ t ∈ J, ∀ u ∈ J,
      ‖g t - g u‖ ≤ B * R t u ^ β) :
    ∀ t ∈ Icc a b, ∀ u ∈ Icc a b, ‖g t - g u‖ ≤ (2*B) * R t u ^ β := by
  have aux (t) (ht : t ∈ Icc a b) (u) (hu : u ∈ Icc a b) (htu : t ≤ u) :
      ‖g t - g u‖ ≤ (2*B) * R t u ^ β := by
    have hle := mul_le_mul_of_nonneg_right (show B ≤ 2*B by linarith)
      (Real.rpow_nonneg (hR t u) β)
    by_cases h1 : u ≤ T
    · exact (h _ (by simp : Icc a T ∈ ({Icc a T,Icc T b} : Set (Set ℝ)))
        t ⟨ht.1,htu.trans h1⟩ u ⟨hu.1,h1⟩).trans hle
    by_cases h2 : T ≤ t
    · exact (h (Icc T b) (by simp) t ⟨h2,ht.2⟩ u ⟨h2.trans htu,hu.2⟩).trans hle
    have ht' := le_of_not_ge h2
    have hu' := le_of_not_ge h1
    rw [two_mul,add_mul]
    apply (norm_sub_le_norm_sub_add_norm_sub (g t) (g T) (g u)).trans
    apply add_le_add
    · exact (h (Icc a T) (by simp) t ⟨ht.1,ht'⟩ T ⟨ht.1.trans ht',le_rfl⟩).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hR _ _) (hm t T u (by
          rw [abs_of_nonpos (sub_nonpos.mpr ht'),abs_of_nonpos (sub_nonpos.mpr htu)]
          linarith)) hβ) hB)
    rw [norm_sub_rev,hs t]
    exact (h (Icc T b) (by simp) u ⟨hu',hu.2⟩ T ⟨le_rfl,hu'.trans hu.2⟩).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hR _ _) (hm u T t (by
        rw [abs_of_nonneg (sub_nonneg.mpr hu'),abs_of_nonneg (sub_nonneg.mpr htu)]
        linarith)) hβ) hB)
  intro t ht u hu
  rcases le_total t u with h|h
  · exact aux t ht u hu h
  rw [norm_sub_rev,hs]
  exact aux u hu t ht h



lemma join_jets (hD : IsOpen D) (ha : a < T) (hb : T < b) (hα : 0 < α)
    {k : ℕ} (hk : k ≤ 2)
    (hl : Jets M D (Icc a T) k α B f) (hr : Jets M D (Icc T b) k α B f)
    (hd : 2 ≤ k → Temporal M D (Icc a b) f) :
    Jets M D (Icc a b) k α (3*B) f := by
  induction k using Nat.strong_induction_on generalizing f with
  | h k ih =>
    have hB := hl.val.pos
    have side (J) (hj : J ∈ ({Icc a T,Icc T b} : Set (Set ℝ))) : Jets M D J k α B f := by
      simp only [mem_insert_iff,mem_singleton_iff] at hj
      rcases hj with rfl|rfl <;> assumption
    have choose (t) (ht : t ∈ Icc a b) :
        ∃ J ∈ ({Icc a T,Icc T b} : Set (Set ℝ)), t ∈ J := by
      rcases le_total t T with h|h
      · exact ⟨Icc a T,by simp,ht.1,h⟩
      exact ⟨Icc T b,by simp,h,ht.2⟩
    rw [Jets]
    refine ⟨⟨by positivity,?_,?_⟩,fun h => ⟨?_,?_,?_⟩,fun h => ⟨hd h,?_⟩⟩
    · intro p hp
      obtain ⟨J,hj,ht⟩ := choose _ hp.2
      exact ((side J hj).val.norm p ⟨hp.1,ht⟩).trans (by linarith)
    · intro p hp q hq
      obtain ⟨J,hj,ht⟩ := choose _ hp.2
      have h1 := (side J hj).val.diff p ⟨hp.1,ht⟩ (q.1,p.2) ⟨hq.1,ht⟩
      have h2 := join_diff (a := a) (b := b) (T := T) hα.le hB (fun t u => Real.sqrt |t-u|)
        (fun _ _ => Real.sqrt_nonneg _) (fun _ _ _ h => Real.sqrt_le_sqrt h)
        (fun _ _ => by rw [abs_sub_comm]) (fun t => f (q.1,t))
        (fun L hL t ht u hu => by
          simpa [distance] using (side L hL).val.diff (q.1,t) ⟨hq.1,ht⟩ (q.1,u) ⟨hq.1,hu⟩)
        _ hp.2 _ hq.2
      apply (norm_sub_le_norm_sub_add_norm_sub _ (f (q.1,p.2)) _).trans
      rw [show 3*B = B+2*B by ring,add_mul]
      apply add_le_add
      · apply h1.trans
        apply mul_le_mul_of_nonneg_left _ hB
        apply Real.rpow_le_rpow (by unfold distance; positivity) _ hα.le
        simp [distance]
      exact h2.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Real.sqrt_nonneg _)
        (le_add_of_nonneg_left dist_nonneg) hα.le) (by positivity))
    · intro x hx t ht u hu
      exact (join_diff (a := a) (b := b) (T := T) (β := (1+α)/2) (by positivity) hB
        (fun t u => |t-u|) (fun _ _ => abs_nonneg _) (fun _ _ _ h => h)
        abs_sub_comm (fun t => f (x,t)) (fun J hj => ((side J hj).space h).1 x hx)
        t ht u hu).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    · intro p hp
      obtain ⟨J,hj,ht⟩ := choose _ hp.2
      exact ((side J hj).space h).2.1 p ⟨hp.1,ht⟩
    · intro e he
      exact ih (k-1) (by omega) (by omega) ((hl.space h).2.2 e he)
        ((hr.space h).2.2 e he) (by intro; omega)
    · have aux (J) (hj : J ∈ ({Icc a T,Icc T b} : Set (Set ℝ)))
          (hu : UniqueDiffOn ℝ J) (hs : J ⊆ Icc a b) :
          Jets M D J (k-2) α B (dt M (Icc a b) f) := by
        apply ((side J hj).time h).2.restrict hD hu Subset.rfl Subset.rfl
        intro p hp
        exact (((hd h p ⟨hp.1,hs hp.2⟩).hasDerivWithinAt.mono hs).derivWithin
          (hu _ hp.2)).symm
      exact ih (k-2) (by omega) (by omega)
        (aux _ (by simp) (uniqueDiffOn_Icc ha) (Icc_subset_Icc_right hb.le))
        (aux _ (by simp) (uniqueDiffOn_Icc hb) (Icc_subset_Icc_left ha.le)) (by intro; omega)

lemma smooth_charts (P : SchauderCover G) (m : ℕ) (ha : 0 < α) (ha' : α < 1)
    (hab : a < b) (hv : SmoothPath (Icc a b) v) :
    ∃ B, 0 ≤ B ∧ chartJets P (Icc a b) m α B v := by
  obtain ⟨C,hC,h⟩ := chart_bound P m ha ha' (sub_pos.mpr hab)
  exact ⟨_,mul_nonneg hC.le ENNReal.toReal_nonneg,
    h _ _ hab le_rfl v ((Higher.smooth_iff G α a b ha ha' hab v).mp hv m)⟩

lemma sol_deriv (hv : SmoothSolution G Q F I v) (x : M) (t : ℝ) (ht : t ∈ I) :
    HasDerivWithinAt (fun r => E.coord x x (v r x)) (E.coord x x (evolution G Q F v t x)) I t := by
  rw [← (hv.2 t ht).2]
  simp only [timeDerivative,LinearEquiv.apply_symm_apply]
  exact ((fixed_point_smooth hv.1 x).differentiableOn (by simp) t ht).hasDerivWithinAt

lemma join_solution (ha : a < T) (hb : T < b) (hq : QuasilinearSystem G Q)
    (hf : FullSliceHypotheses G Q α F)
    (hl : SmoothSolution G Q F (Icc a T) v) (hr : SmoothSolution G Q F (Icc T b) v) :
    SmoothSolution G Q F (Icc a b) v := by
  have hab := ha.trans hb
  have had (t) (ht : t ∈ Icc a b) : admissible G Q t (v t) := by
    rcases le_total t T with h|h
    · exact (hl.2 t ⟨ht.1,h⟩).1
    exact (hr.2 t ⟨h,ht.2⟩).1
  have hd (x : M) := join_deriv ha hb (sol_deriv hl x) (sol_deriv hr x)
  have he (t) (ht : t ∈ Icc a b) : timeDerivative (Icc a b) v t = evolution G Q F v t := by
    funext x
    unfold timeDerivative
    rw [(hd x t ht).derivWithin (uniqueDiffOn_Icc hab t ht),LinearEquiv.symm_apply_apply]
  obtain ⟨P⟩ := exists_schauderCover G
  have hα := hf.1.1
  have hα' := hf.1.2.1
  obtain ⟨A,hA,h₁⟩ := smooth_charts P 2 hα hα' ha hl.1
  obtain ⟨B,hB,h₂⟩ := smooth_charts P 2 hα hα' hb hr.1
  have hv : v ∈ Holder G.atlas (Icc a b) 2 α := by
    apply from_charts P hab hα hα' (B := 3*(A+B)) (by positivity)
    intro j i
    apply join_jets Metric.isOpen_ball ha hb hα le_rfl
      ((h₁ j i).lower le_rfl (le_add_of_nonneg_right hB))
      ((h₂ j i).lower le_rfl (le_add_of_nonneg_left hA))
    intro _ p hp
    let c := G.atlas.center (P.index j)
    let x := (chart c).symm p.1
    let e := ((E.coord x x).symm.trans (E.coord c x)).toContinuousLinearEquiv
    have h := ((e.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt
      p.2 (hd x _ hp.2)).differentiableWithinAt
    have eq : (e.toContinuousLinearMap.restrictScalars ℝ) ∘ (fun t => E.coord x x (v t x)) =
        fun t => E.coord c x (v t x) := by
      funext t
      exact congrArg (E.coord c x) (LinearEquiv.symm_apply_apply _ _)
    rw [eq] at h
    exact differentiableWithinAt_pi.mp h i
  exact ⟨(bootstrap G Q hq α hα hα' F hf.2 a b hab v hv
    (smooth_slice hl.1 (left_mem_Icc.mpr ha.le)) had he).2,fun t ht => ⟨had t ht,he t ht⟩⟩


lemma congr_sol (hv : SmoothSolution G Q F I v) (he : EqOn w v I) :
    SmoothSolution G Q F I w := by
  refine ⟨fun x => (hv.1 x).congr (fun p hp => by dsimp; rw [he hp.2]),?_⟩
  intro t ht
  have h : timeDerivative I w t = timeDerivative I v t := by
    funext x
    unfold timeDerivative
    congr 1
    exact derivWithin_congr (fun r hr => by rw [he hr]) (by rw [he ht])
  rw [h,(hv.2 t ht).2]
  exact ⟨by rw [he ht]; exact (hv.2 t ht).1,by funext x; simp only [evolution,he ht]⟩

theorem smooth_continuation : continuation := by
  intro M K inst E G Q F hq hf s T hst v hv hb
  obtain ⟨α,h⟩ := getFull hq hf
  obtain ⟨u,he,hu,hl⟩ := endpoint G Q α F hq h.1 s T hst v hv hb
  have ht := right_mem_Icc.mpr hst.le
  obtain ⟨b,htb,w,hw,hs⟩ := smooth_short_time G Q F hq hf T (u T)
    (smooth_slice hu.1 ht) (hu.2 T ht).1
  let z : Path E := fun t => if t ≤ T then u t else w t
  have left : EqOn z u (Icc s T) := fun _ ht => ite_eq_left ht.2
  have right : EqOn z w (Icc T b) := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl|h'
    · simp [z,hw]
    exact ite_eq_right h'.not_ge
  exact ⟨b,htb,z,join_solution hst htb hq h (congr_sol hu left) (congr_sol hs right),
    fun t ht => (left (Ico_subset_Icc_self ht)).trans (he ht),by rw [left ht]; exact hl⟩

/- Two spare orders control increments. Zero trace and matching velocity
give decay also for the second spatial derivatives and the time derivative. -/
set_option maxHeartbeats 800000 in
lemma decay_jets {c : X M} {R L : ℝ} (hα : 0 < α) (hα' : α < 1)
    (ht : T ∈ Ioc (0:ℝ) 1) (hL : 0 < L)
    (hc : ∀ f : Fn M K, Jets M (Metric.ball c R) (Icc 0 T) 2 α B f →
      controlled (M := M) (Metric.ball c R) (Icc 0 T) 2 α (L*B) f)
    {k : ℕ} (hk : k ≤ 2) (hj : Jets M (Metric.ball c R) (Icc 0 T) (k+2) α B f)
    (hz : ∀ x ∈ Metric.ball c R, f (x,0) = 0)
    (hd : 2 ≤ k → ∀ x ∈ Metric.ball c R, dt M (Icc 0 T) f (x,0) = 0) :
    Jets M (Metric.ball c R) (Icc 0 T) k α
      (2*(L*B)*T^((1-α)/2)) f := by
  induction k using Nat.strong_induction_on generalizing f with
  | h k ih =>
    have hB := hj.val.pos
    have hLB := mul_nonneg hL.le hB
    have h₀ := ht.1
    have hθ : 0 < (1-α)/2 := by linarith
    have hf := hc f (hj.lower (by omega) le_rfl)
    have hval : BoundOn M (Metric.ball c R ×ˢ Icc 0 T) α (2*(L*B)*T^((1-α)/2)) f := by
      let g : Fn M K := fun p => f p - f (p.1,0)
      have eg : EqOn g f (Metric.ball c R ×ˢ Icc 0 T) := fun p hp => by simp [g,hz _ hp.1]
      have hg := (hj.lower (l := 2) (by omega) le_rfl).restrict Metric.isOpen_ball
        (uniqueDiffOn_Icc ht.1) Subset.rfl Subset.rfl eg
      have hh := (first_jet_decay Metric.isOpen_ball (convex_ball _ _) hα hα' ht hLB
        (hc g hg) (by simp [g])).1
      have he := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge h₀ ht.2
        (show (1-α)/2 ≤ (1+α)/2*(1-α) by nlinarith)) (show 0 ≤ 2*(L*B) by positivity)
      refine ⟨by positivity,fun p hp => ?_,fun p hp q hq => ?_⟩
      · rw [← eg hp]
        exact (hh.size p hp).trans he
      rw [← eg hp,← eg hq]
      exact (hh.diff p hp q hq).trans (mul_le_mul_of_nonneg_right he
        (Real.rpow_nonneg (by unfold distance; positivity) _))
    rw [Jets]
    refine ⟨hval,fun h => ⟨?_,(hj.space (by omega)).2.1,?_⟩,fun h =>
      ⟨(hj.time (by omega)).1,?_⟩⟩
    · intro x hx t ht' u hu
      apply (time_increment h₀ hLB hf ht' hu hx).trans
      have hs : |t-u| ≤ T := abs_le.mpr ⟨by linarith [hu.2,ht'.1],by linarith [ht'.2,hu.1]⟩
      calc
        _ = L*B * |t-u|^((1-α)/2) * |t-u|^((1+α)/2) := by
          rw [mul_assoc (L*B),← Real.rpow_add_of_nonneg (abs_nonneg _) hθ.le (by positivity),
            show (1-α)/2+(1+α)/2 = 1 by ring,Real.rpow_one]
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul (by linarith)
          (Real.rpow_le_rpow (abs_nonneg _) hs hθ.le) (by positivity) (by positivity)) (by positivity)
    · intro e he
      have he' := (hj.space (by omega)).2.2 e he
      rw [show k+2-1 = k-1+2 by omega] at he'
      apply ih (k-1) (by omega) (by omega) he' _ (by intro; omega)
      intro x hx
      have eq : (fun y => f (y,0)) =ᶠ[𝓝 x] fun _ => 0 :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hx) hz
      simp [Higher.dx,eq.fderiv_eq]
    · have ht' := (hj.time (by omega)).2
      rw [show k+2-2 = k-2+2 by omega] at ht'
      exact ih (k-2) (by omega) (by omega) ht' (hd h) (by intro; omega)


lemma small_trace (G : Background E) (ha : 0 < α) (ha' : α < 1) (hb : 0 < b)
    (hv : SmoothPath (Icc 0 b) v) (hz : v 0 = 0)
    (hd : ∀ t ∈ Ioc 0 b, timeDerivative (Icc 0 t) v 0 = 0)
    {r : ℝ} (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Ioc 0 δ, holderNorm G.atlas (Icc 0 t) 2 α v ≤ ENNReal.ofReal r := by
  obtain ⟨P⟩ := exists_schauderCover G
  obtain ⟨B,hB,hj⟩ := smooth_charts P 4 ha ha' hb hv
  obtain ⟨C,hC,hin⟩ := Higher.inner P 2 α 1 ha ha' one_pos
  obtain ⟨L,hL,hc⟩ := jets_to_controlled M K 2 α 1 ha ha' one_pos
  obtain ⟨δ,hδ,hsmall⟩ := small_power (show 0 < (1-α)/2 by linarith) (C*(L*(2*(L*B)))) hr
  refine ⟨min δ (min b 1),by positivity,?_⟩
  intro t ht
  obtain ⟨htδ,htb,ht1⟩ := show t ≤ δ ∧ t ≤ b ∧ t ≤ 1 by simpa using ht.2
  have ht0 := ht.1
  have ht' : t-0 ≤ 1 := by simpa
  let A := 2*(L*B)*t^((1-α)/2)
  have hA : 0 ≤ A := by unfold A; positivity
  apply le_trans _ (ENNReal.ofReal_le_ofReal (show C*(L*A) ≤ r by
    simpa only [A,mul_assoc] using (hsmall t ⟨ht0,htδ⟩).le))
  apply (hin 0 t ht0 ht' v (L*A) (by positivity) ?_).2
  intro j i
  have H (l) := (hj j l).restrict (w := rawComponents P v j l) Metric.isOpen_ball
    (uniqueDiffOn_Icc ht0) (Metric.ball_subset_ball (P.margin j).le)
    (Icc_subset_Icc_right htb) (fun _ _ => rfl)
  apply hc _ _ _ _ _ ht0 ht' hA
  apply decay_jets ha ha' ⟨ht0,ht1⟩ hL (hc _ _ _ _ B ht0 ht' hB) le_rfl (H i)
  · intro x _
    simp [rawComponents,hz]
  intro _ x hx
  have h0 : (0:ℝ) ∈ Icc 0 t := ⟨le_rfl,ht0.le⟩
  let a := G.atlas.center (P.index j)
  let y := (chart a).symm x
  have h := Bundle.time_chart a y v (uniqueDiffOn_Icc ht0 0 h0)
    (fun l => ((H l).time (by decide)).1 (x,0) ⟨hx,h0⟩) i
  rw [hd t ⟨ht0,htb⟩] at h
  exact h.trans (by simp)

lemma near_predictor (hq : QuasilinearSystem G Q) (hf : SliceHypotheses G Q α F)
    (hb : 0 < b) (hv : SmoothSolution G Q F (Icc 0 b) v)
    {r : ℝ} (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Ioc 0 δ,
      holderNorm G.atlas (Icc 0 t) 2 α (v - predictor G Q F (v 0)) ≤ ENNReal.ofReal r := by
  have h0 := left_mem_Icc.mpr hb.le
  have hz := smooth_slice hv.1 h0
  let p := predictor G Q F (v 0)
  have hp : SmoothPath (Icc 0 b) p :=
    smooth_affine hz (smooth_initial_speed hq hf hz (hv.2 0 h0).1) _
  apply small_trace G hf.1 hf.2.1 hb _ (by simp) _ hr
  · intro x
    apply ((hv.1 x).sub (hp x)).congr
    intro q _
    simp only [Pi.sub_apply,map_sub,p]
  intro t ht
  have hi : Icc 0 t ⊆ Icc 0 b := Icc_subset_Icc_right ht.2
  have ht0 := left_mem_Icc.mpr ht.1.le
  have he : timeDerivative (Icc 0 t) v 0 = timeDerivative (Icc 0 t) p 0 := by
    rw [(restrict_sol ht.1 hi hv).2 0 ht0 |>.2,predictor_velocity G Q F (v 0) ht.1 ht0]
    rfl
  funext x
  change timeDerivative (Icc 0 t) (v-p) 0 x = 0
  have eq := congrArg (E.coord x x) (congrFun he x)
  simp only [timeDerivative,LinearEquiv.apply_symm_apply] at eq
  have h1 := ((fixed_point_smooth hv.1 x).mono hi).differentiableOn (by simp) 0 ht0
  have h2 := ((fixed_point_smooth hp x).mono hi).differentiableOn (by simp) 0 ht0
  simp only [timeDerivative,Pi.sub_apply,map_sub]
  rw [derivWithin_fun_sub h1 h2,eq,sub_self,map_zero]


lemma agree_zero (hq : QuasilinearSystem G Q) (hf : SliceHypotheses G Q α F)
    (hb : 0 < b) (hv : SmoothSolution G Q F (Icc 0 b) v)
    (hw : SmoothSolution G Q F (Icc 0 b) w) (hz : v 0 = w 0) :
    ∃ t ∈ Ioc 0 b, v t = w t := by
  have h0 := left_mem_Icc.mpr hb.le
  obtain ⟨C,r,τ,_,hr,hτ,_,h⟩ := short_time G Q F α hq hf (v 0)
    (smooth_slice hv.1 h0) (hv.2 0 h0).1
  obtain ⟨d,hd,hv'⟩ := near_predictor hq hf hb hv hr
  obtain ⟨e,he,hw'⟩ := near_predictor hq hf hb hw hr
  let t := min b (min τ (min d e))
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨htb,htτ,htd,hte⟩ := show t ≤ b ∧ t ≤ τ ∧ t ≤ d ∧ t ≤ e by
    rw [← le_min_iff,← le_min_iff,← le_min_iff]
  obtain ⟨_,_,_,_,u,_,_,hu⟩ := h t ⟨ht,htτ⟩
  have aux (z : Path E) (hs : SmoothSolution G Q F (Icc 0 b) z) (hz' : z 0 = v 0)
      (hn : holderNorm G.atlas (Icc 0 t) 2 α (z - predictor G Q F (z 0)) ≤ ENNReal.ofReal r) :
      z t = u t := by
    have sol := restrict_sol ht (Icc_subset_Icc_right htb) hs
    rw [hz'] at hn
    apply hu z ⟨(Higher.smooth_iff G α 0 t hf.1 hf.2.1 ht z).mp sol.1 2,hz',hn⟩ _
      (right_mem_Icc.mpr ht.le)
    intro x hx
    exact sub_eq_zero.mpr (sol.2 x hx).2
  exact ⟨t,⟨ht,htb⟩,(aux v hv rfl (hv' t ⟨ht,htd⟩)).trans
    (aux w hw hz.symm (hw' t ⟨ht,hte⟩)).symm⟩

theorem smooth_uniqueness : uniqueness := by
  intro M K inst E G Q F hq hf I s hI hs v w hv hw hz
  obtain ⟨α,hα,_⟩ := getFull hq hf
  intro b hb
  have hi := hI.out hs.1 hb
  let S := {t | v t = w t}
  have hc : IsClosed (S ∩ Icc s b) := by
    let f := fun (z : Path E) (t : ℝ) (x : M) => E.coord x x (z t x)
    have hcont (z : Path E) (h : SmoothPath I z) : ContinuousOn (f z) (Icc s b) :=
      continuousOn_pi.mpr fun x => (fixed_point_smooth h x).continuousOn.mono hi
    have eq : S ∩ Icc s b = {t | t ∈ Icc s b ∧ f v t = f w t} := by
      ext t
      constructor
      · rintro ⟨h,ht⟩
        change v t = w t at h
        exact ⟨ht,by unfold f; rw [h]⟩
      rintro ⟨ht,h⟩
      exact ⟨funext fun x => (E.coord x x).injective (congrFun h x),ht⟩
    rw [eq]
    exact isClosed_Icc.isClosed_eq (hcont v hv.1) (hcont w hw.1)
  apply hc.Icc_subset_of_forall_exists_gt hz _ (right_mem_Icc.mpr (hs.2 hb))
  intro x hx y hy
  let c := min y b
  have hxc : x < c := lt_min hy hx.2.2
  have hsub : Icc x c ⊆ I := (Icc_subset_Icc hx.2.1 (min_le_right y b)).trans hi
  have e : x +ᵥ Icc 0 (c-x) = Icc x c := by simp
  obtain ⟨t,ht,he⟩ := agree_zero (tr_system x hq) (tr_slice x hα) (sub_pos.mpr hxc)
    (tr_sol e (restrict_sol hxc hsub hv)) (tr_sol e (restrict_sol hxc hsub hw))
    (by simp only [tr,add_zero]; exact hx.1)
  exact ⟨x+t,he,by linarith [ht.1],by linarith [ht.2,show c ≤ y from min_le_left _ _]⟩

end IndexGeometry.GEO12.Parabolic.C06_05




