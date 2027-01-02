import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.QuasilinearBootstrap
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.HigherHolder
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SliceRegularity

noncomputable section
open Set Filter Topology
open scoped ENNReal ContDiff Manifold
namespace IndexGeometry.GEO12.Parabolic.C06_05
open Systems IndexGeometry.GEO12.Localization Localization.Higher Localization.Bundle Sobolev
variable {M : Manifold} {K : Type} [RCLike K] {E : SmoothBundle M K}
  {G : Background E} {Q : QuasilinearData E} {α a b : ℝ} {v : Path E}

open Localization.Charts
set_option maxHeartbeats 1000000

lemma formula_exists (G : Background E) (c : M) : ∃ W, ChartFormula G c W := by
  obtain ⟨Γ,hΓ⟩ := MetricFormula.metric_law G c
  exact ⟨_,formula_of_laws (frame_law G c) hΓ⟩

def pureSecond (E : SmoothBundle M K) (A : Flat.Fn M (Mat M)) : LinearData E :=
  ⟨fun _ => A, fun _ _ => 0, fun _ _ => 0⟩

lemma pure_eq (G : Background E) (c x : M) (t : ℝ) (w : Field E)
    (A : Flat.Fn M (Mat M)) :
    linearAt G (pureSecond E A) c t w x =
      Systems.principal G.metric G.conn c (A (chart c x,t)) w x := by
  have hz (z : Vec E) : act (E := E) 0 z = 0 := by funext i; simp [act]
  simp [linearAt,pureSecond,hz]

lemma quasi_contact {c x : M} (hx : x ∈ patch E c) (G : Background E)
    (Q : QuasilinearData E) (t : ℝ) {w z : Field E}
    (h : ∀ i, Contact (chart c x) (localField c w i) (localField c z i)) :
    jet G.conn c t w x = jet G.conn c t z x ∧
    quasiAt G Q c t w x = quasiAt G Q c t z x := by
  obtain ⟨W,hW⟩ := formula_exists G c
  have hy : chart c x ∈ domain E c univ := ⟨x,⟨hx,trivial⟩,rfl⟩
  have hw := hW.2 _ hy w (fun i => (h i).left)
  have hz := hW.2 _ hy z (fun i => (h i).right)
  unfold Expansion at hw hz
  dsimp only at hw hz
  rw [(chart c).left_inv hx.1] at hw hz
  have e0 (i) := (h i).jet.1
  have e1 (i) := (h i).jet.2.1
  have ej : jet G.conn c t w x = jet G.conn c t z x := by
    unfold jet
    congr 1
    refine Prod.ext rfl ?_
    apply Prod.ext
    · funext i
      have e := e0 i
      unfold localField at e
      rwa [(chart c).left_inv hx.1] at e
    · funext i u
      dsimp
      rw [hw.1,hz.1]
      simp only [spatialPartial,e0,e1]
  refine ⟨ej,?_⟩
  have e := operator_contact hW hx h (pureSecond E (fun _ => Q.A c (jet G.conn c t z x))) t
  rw [pure_eq,pure_eq] at e
  unfold quasiAt
  dsimp only
  rw [ej,e]

lemma quasi_descent (hQ : QuasilinearSystem G Q) {c x : M} (hx : x ∈ patch E c)
    {t : ℝ} {z : Field E} (had : admissible G Q t z)
    (hz : ∀ i, ContDiffAt ℝ 2 (localField c z i) (chart c x)) :
    jet G.conn c t z x ∈ Q.allowed c ∧ quasiAt G Q x t z x = quasiAt G Q c t z x := by
  have hn : (chart c).target ∈ 𝓝 (chart c x) :=
    mem_of_superset (chart_domain_nhds G.closed hx) fun _ h => (domain_target h).1
  obtain ⟨w,hw,hj⟩ := match_section hn z hz
  have h (i) : Contact (chart c x) (localField c w i) (localField c z i) := by
    have hs := ((hw c i).comp (contMDiffOn_extChartAt_symm (I := M.model) (n := ∞) c |>.mono
      (fun y (hy : y ∈ domain E c univ) => (domain_target hy).1))
      (fun y hy => ⟨(domain_target hy).2,(domain_target hy).2.2⟩)).contDiffOn
    exact ⟨(hs.contDiffAt (chart_domain_nhds G.closed hx)).of_le (by simp),hz i,hj i⟩
  have xx : x ∈ patch E x := ⟨mem_extChartAt_source x,E.covers x⟩
  have ec := quasi_contact hx G Q t h
  have ex := quasi_contact xx G Q t (contact_change G.closed hx xx h)
  have hd := hQ.2 c x hx t w _ (patch_open E c) hx hw
  have hc := hd.1.mpr (ex.1.symm ▸ had x : jet G.conn x t w x ∈ Q.allowed x)
  rw [← ec.1,← ec.2,← ex.2]
  exact ⟨hc,(hd.2 hc).symm⟩


variable (P : SchauderCover G) (j : Fin P.count)

def chartJet (G : Background E) (c : M) (v : Path E) (p : X M × ℝ) :=
  jet G.conn c p.2 (v p.2) ((chart c).symm p.1)

def frozen (Q : QuasilinearData E) (v : Path E) :=
  pureSecond E (fun p => Q.A (frame P j) (chartJet G (frame P j) v p))

def sourceTerm (Q : QuasilinearData E) (F : Slice E) (v : Path E) : Unknown M K E.rank :=
  fun u p => Q.B (frame P j) (chartJet G (frame P j) v p) u +
    rawComponents P (fun t => F t (v t)) j u p

lemma chart_equation (hQ : QuasilinearSystem G Q) (hab : a < b)
    (had : ∀ t ∈ Icc a b, admissible G Q t (v t)) {F : Slice E}
    (he : ∀ t ∈ Icc a b, timeDerivative (Icc a b) v t = evolution G Q F v t)
    {W : Correction E} (hw : ChartFormula G (frame P j) W)
    (hv : ∀ i, Regular (M := M) (Bundle.outer P j) (Icc a b) 2 (rawComponents P v j i)) :
    MapsTo (chartJet G (frame P j) v) (Bundle.outer P j ×ˢ Icc a b) (Q.allowed (frame P j)) ∧
    solves (M := M) (Bundle.outer P j) (Icc a b) (corrected P j W (frozen P j Q v))
      (rawComponents P v j) (sourceTerm P j Q F v) := by
  let c := frame P j
  have hd (y) (hy : y ∈ Bundle.outer P j) (t) (ht : t ∈ Icc a b) :
      let x := (chart c).symm y
      chartJet G c v (y,t) ∈ Q.allowed c ∧ quasiAt G Q x t (v t) x = quasiAt G Q c t (v t) x := by
    have h := domain_target (P.inside j (Metric.ball_subset_closedBall hy))
    apply quasi_descent hQ h.2 (had t ht)
    rw [(chart c).right_inv h.1]
    exact fun i => (raw_space P j hv t ht i).contDiffAt (Metric.isOpen_ball.mem_nhds hy)
  refine ⟨fun p hp => (hd _ hp.1 _ hp.2).1,?_⟩
  intro y hy t ht u
  let x := (chart c).symm y
  have h := P.inside j (Metric.ball_subset_closedBall hy)
  have hr : chart c x = y := (chart c).right_inv (domain_target h).1
  have hex := hw.2 y h (v t) (fun i =>
    (raw_space P j hv t ht i).contDiffAt (Metric.isOpen_ball.mem_nhds hy))
  have e := expand_operator P j W (v t) (frozen P j Q v) t hy hex u
  change E.coord c x (linearAt G (frozen P j Q v) c t (v t) x) u = _ at e
  unfold frozen at e
  rw [pure_eq,hr] at e
  change derivWithin (fun s => E.coord c x (v s x) u) (Icc a b) t =
    expression (corrected P j W (frozen P j Q v)) c (v t) y t u +
      (Q.B c (chartJet G c v (y,t)) u + E.coord c x (F t (v t) x) u)
  rw [time_chart c x v (uniqueDiffOn_Icc hab t ht)
    (fun i => ((hv i 1 (by decide)).1 y hy).differentiableOn (by simp) t ht), he t ht]
  unfold evolution
  rw [(hd y hy t ht).2]
  dsimp only [x]
  simp only [quasiAt,map_add,Pi.add_apply,LinearEquiv.apply_symm_apply,add_assoc]
  exact congrArg (· + (Q.B c (chartJet G c v (y,t)) u + E.coord c x (F t (v t) x) u)) e


variable {P j} {k : ℕ}

lemma outer_control (P : SchauderCover G) (ha : 0 < α) (ha' : α < 1) (hab : a < b)
    (hv : v ∈ Systems.Holder G.atlas (Icc a b) k α) :
    ∃ B : ℝ, 0 < B ∧ ∀ j i, controlled (M := M) (Bundle.outer P j) (Icc a b) k α B
      (rawComponents P v j i) := by
  obtain ⟨C,hC,h⟩ := Higher.outer P k α (b-a) ha ha' (sub_pos.mpr hab)
  let N := holderNorm G.atlas (Icc a b) k α v
  have hn : N < ⊤ := hv.2.2.2.1
  refine ⟨C*(N.toReal+1),by positivity,h a b hab le_rfl v hv _ (by positivity) ?_⟩
  exact (ENNReal.ofReal_toReal hn.ne).ge.trans (ENNReal.ofReal_le_ofReal (by linarith))

lemma initial_control (P : SchauderCover G) (j : Fin P.count) (k : ℕ)
    (ha : 0 < α) (ha' : α < 1) (hab : a < b) (hs : E.SectionOn univ (v a)) :
    ∃ Z : ℝ, 0 < Z ∧ ∀ i, controlled (M := M) (Bundle.outer P j) (Icc a b) k α Z
      (fun p => rawComponents P v j i (p.1,a)) := by
  have h : E.SectionOn (patch E (frame P j)) (v a) :=
    fun c i => (hs c i).mono (inter_subset_inter (subset_univ _) Subset.rfl)
  obtain ⟨B,hB,hb⟩ := uniform_finite (fun i =>
    stationary_jets (M := M) ((P.pos j).trans (P.margin j)) ha ha' k
      ((section_smooth_in_chart h i).mono (P.inside j)))
  obtain ⟨C,hC,ofJ⟩ := jets_to_controlled M K k α (b-a) ha ha' (sub_pos.mpr hab)
  refine ⟨C*B,by positivity,fun i => ?_⟩
  obtain ⟨d,hle,hd⟩ := hb i
  exact ofJ _ _ a b B hab le_rfl hB.le _ ((hd _ (uniqueDiffOn_Icc hab)).lower le_rfl hle)

def CoefficientControl (P : SchauderCover G) (j : Fin P.count) (Q : QuasilinearData E)
    (F : Slice E) (v : Path E) (W : Correction E) (a b α : ℝ) (k : ℕ) :=
  ∃ R l L H : ℝ, P.r j < R ∧ R ≤ P.R j ∧ 0 < l ∧ l ≤ L ∧ 0 ≤ H ∧
    bounds (Metric.ball (P.center j) R) (Icc a b) k α l L H (corrected P j W (frozen P j Q v)) ∧
    ∀ i, controlled (M := M) (Metric.ball (P.center j) R) (Icc a b) k α H (sourceTerm P j Q F v i)

lemma local_gain (P : SchauderCover G) (j : Fin P.count)
    (ha : 0 < α) (ha' : α < 1) (hab : a < b)
    (hQ : QuasilinearSystem G Q) (hs : E.SectionOn univ (v a))
    (had : ∀ t ∈ Icc a b, admissible G Q t (v t)) {F : Slice E}
    (he : ∀ t ∈ Icc a b, timeDerivative (Icc a b) v t = evolution G Q F v t)
    (hv : v ∈ Systems.Holder G.atlas (Icc a b) 2 α)
    (hc : ∀ W, ChartFormula G (frame P j) W →
      MapsTo (chartJet G (frame P j) v) (Bundle.outer P j ×ˢ Icc a b) (Q.allowed (frame P j)) →
      CoefficientControl P j Q F v W a b α k) :
    ∃ B : ℝ, 0 < B ∧ ∀ i, controlled (M := M) (Metric.ball (P.center j) (P.r j))
      (Icc a b) (k+2) α B (rawComponents P v j i) := by
  obtain ⟨W,hW⟩ := formula_exists G (frame P j)
  obtain ⟨B,hB,hv'⟩ := outer_control P ha ha' hab hv
  obtain ⟨hm,eq⟩ := chart_equation P j hQ hab had he hW (fun i => (hv' j i).1)
  obtain ⟨R,l,L,H,hr,hR,hl,hL,hH,hA,hf⟩ := hc W hW hm
  obtain ⟨Z,hZ,hz⟩ := initial_control P j (k+2) ha ha' hab hs
  obtain ⟨C,n,hC,est⟩ := local_schauder M K E.rank k α l L H (b-a) ha ha' hl hL hH (sub_pos.mpr hab)
  obtain ⟨D,hD,toJ⟩ := controlled_to_jets M K 2 α (b-a) ha ha' (sub_pos.mpr hab)
  let δ := min 1 (R-P.r j)
  have hd : 0 < δ := lt_min one_pos (sub_pos.mpr hr)
  have sub := Metric.ball_subset_ball (x := P.center j) hR
  have hi := uniqueDiffOn_Icc hab
  have res {m : ℕ} {N : ℝ} {g : Flat.Fn M K}
      (h : controlled (M := M) (Bundle.outer P j) (Icc a b) m α N g) :=
    controlled_restrict Metric.isOpen_ball.uniqueDiffOn Metric.isOpen_ball.uniqueDiffOn hi hi
      sub Subset.rfl h (w := g) (fun _ _ => rfl)
  refine ⟨C * δ⁻¹^n * (H + D*B + if a = a then Z else 0),by simp; positivity,
    est (P.center j) (P.r j) R a b a δ (P.pos j) ⟨hd,min_le_left _ _⟩
      (by unfold δ; linarith [min_le_right (1:ℝ) (R-P.r j)]) le_rfl hab le_rfl (.inl rfl)
      _ hA _ _ (fun x hx => eq x (sub hx)) H (D*B) Z hH (by positivity) hZ.le hf ?_
      (fun _ i => res (hz i))⟩
  intro i
  have h := res (hv' j i)
  refine ⟨h.1,h.2.trans_lt ENNReal.ofReal_lt_top,?_⟩
  have hj := toJ _ _ a b B hab le_rfl hB.le _ h
  exact iSup_le fun p => iSup_le fun hp => ENNReal.ofReal_le_ofReal (hj.val.norm p hp)


section Composition
open Flat
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {D : Set (X M)} {I : Set ℝ}
  {f : Fn M V} {g : Fn M W}

/-- Component-independent version of the jet estimates. Only coordinate
directions are needed here, so each derivative may have its own bound. -/
def Scale (M : Manifold) (D : Set (X M)) (I : Set ℝ) (k : ℕ) (α : ℝ) (f : Fn M V) : Prop :=
  (∃ B : ℝ, 0 < B ∧ BoundOn M (D ×ˢ I) α B f ∧
    (1 ≤ k → ∀ x ∈ D, ∀ t ∈ I, ∀ u ∈ I, ‖f (x,t)-f (x,u)‖ ≤ B * |t-u|^((1+α)/2))) ∧
  (∀ l : ℕ, l+1 ≤ k → ∃ d : Fn M (X M →L[ℝ] V),
    (∀ p ∈ D ×ˢ I, HasFDerivAt (fun y => f (y,p.2)) (d p) p.1) ∧
    ∀ i, Scale M D I l α (fun p => d p (axisVec M i))) ∧
  (∀ l : ℕ, l+2 ≤ k → ∃ d : Fn M V,
    (∀ p ∈ D ×ˢ I, HasDerivWithinAt (fun s => f (p.1,s)) (d p) I p.2) ∧
    Scale M D I l α d)
termination_by k

lemma Scale.lower {l : ℕ} (h : Scale M D I k α f) (hl : l ≤ k) : Scale M D I l α f := by
  rw [Scale] at h ⊢
  obtain ⟨⟨B,hB,hb,ht⟩,hx,hu⟩ := h
  exact ⟨⟨B,hB,hb,fun _ => ht (by omega)⟩,fun i hi => hx i (by omega),fun i hi => hu i (by omega)⟩

lemma Scale.pair (hf : Scale M D I k α f) (hg : Scale M D I k α g) :
    Scale M D I k α (fun p => (f p,g p)) := by
  induction k using Nat.strong_induction_on generalizing f g with
  | h k ih =>
    rw [Scale] at hf hg ⊢
    obtain ⟨⟨B,hB,hb,ht⟩,hx,hu⟩ := hf
    obtain ⟨⟨C,hC,hc,hs⟩,hy,hv⟩ := hg
    refine ⟨⟨max B C,by positivity,⟨by positivity,?_,?_⟩,?_⟩,?_,?_⟩
    · exact fun p hp => max_le_max (hb.norm p hp) (hc.norm p hp)
    · intro p hp q hq
      have hn := Real.rpow_nonneg (distance_nonneg (M := M) p q) α
      exact max_le ((hb.diff p hp q hq).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hn))
        ((hc.diff p hp q hq).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hn))
    · intro hk x h t h' u h''
      exact max_le ((ht hk x h t h' u h'').trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
        ((hs hk x h t h' u h'').trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
    · intro l hl
      obtain ⟨d,hd,dd⟩ := hx l hl
      obtain ⟨e,he,ee⟩ := hy l hl
      exact ⟨fun p => (d p).prod (e p),fun p hp => (hd p hp).prodMk (he p hp),
        fun i => ih l (by omega) (dd i) (ee i)⟩
    · intro l hl
      obtain ⟨d,hd,dd⟩ := hu l hl
      obtain ⟨e,he,ee⟩ := hv l hl
      exact ⟨fun p => (d p,e p),fun p hp => (hd p hp).prodMk (he p hp),
        ih l (by omega) dd ee⟩

lemma scale_pi {ι : Type} [Fintype ι] {u : ι → Fn M V} (h : ∀ i, Scale M D I k α (u i)) :
    Scale M D I k α (fun p i => u i p) := by
  induction k using Nat.strong_induction_on generalizing u with
  | h k ih =>
    simp only [Scale.eq_1 (k := k)] at h ⊢
    refine ⟨?_,?_,?_⟩
    · obtain ⟨B,hB,hb⟩ := uniform_finite (fun i => (h i).1)
      refine ⟨B,hB,⟨hB.le,?_,?_⟩,?_⟩
      · intro p hp
        apply (pi_norm_le_iff_of_nonneg hB.le).mpr
        intro i
        obtain ⟨c,hle,hi,_⟩ := hb i
        exact (hi.norm p hp).trans hle
      · intro p hp q hq
        apply (pi_norm_le_iff_of_nonneg (mul_nonneg hB.le (Real.rpow_nonneg (distance_nonneg _ _) _))).mpr
        intro i
        obtain ⟨c,hle,hi,_⟩ := hb i
        exact (hi.diff p hp q hq).trans (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg (distance_nonneg _ _) _))
      · intro hk x hx t ht s hs
        apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
        intro i
        obtain ⟨c,hle,_,hi⟩ := hb i
        exact (hi hk x hx t ht s hs).trans (mul_le_mul_of_nonneg_right hle (by positivity))
    · intro l hl
      choose d hd dd using fun i => (h i).2.1 l hl
      exact ⟨fun p => ContinuousLinearMap.pi (fun i => d i p),
        fun p hp => hasFDerivAt_pi.mpr (fun i => hd i p hp),
        fun j => ih l (by omega) (fun i => dd i j)⟩
    · intro l hl
      choose d hd dd using fun i => (h i).2.2 l hl
      exact ⟨fun p i => d i p,fun p hp => hasDerivWithinAt_pi.mpr (fun i => hd i p hp),
        ih l (by omega) dd⟩


lemma Scale.bounded [FiniteDimensional ℝ V] (hf : Scale M D I k α f) :
    ∃ S, IsCompact S ∧ MapsTo f (D ×ˢ I) S := by
  rw [Scale] at hf
  obtain ⟨B,_,hb,_⟩ := hf.1
  exact ⟨_,isCompact_closedBall (0 : V) B,fun p hp => by simpa using hb.norm p hp⟩

lemma Scale.smooth [FiniteDimensional ℝ V] (hf : Scale M D I k α f)
    {S U : Set V} (hs : IsCompact S) (hm : MapsTo f (D ×ˢ I) S)
    (hu : IsOpen U) (sub : S ⊆ U) {φ : V → W} (hφ : ContDiffOn ℝ ∞ φ U) :
    Scale M D I k α (fun p => φ (f p)) := by
  induction k using Nat.strong_induction_on generalizing V with
  | h k ih =>
    have hd (p) (hp : p ∈ D ×ˢ I) := (hφ.contDiffAt (hu.mem_nhds (sub (hm hp)))).differentiableAt
      (by simp)
    have hh := hf
    rw [Scale] at hh ⊢
    obtain ⟨⟨B,hB,hb,ht⟩,hx,hy⟩ := hh
    let ψ : V × V → W := fun z => fderiv ℝ φ z.1 z.2
    have hψ : ContDiffOn ℝ ∞ ψ (U ×ˢ univ) := by
      have h := hφ.fderiv_of_isOpen hu (by simp : (∞ : ℕ∞ω)+1 ≤ (∞ : ℕ∞ω))
      exact (h.comp contDiffOn_fst (fun _ hz => hz.1)).clm_apply contDiffOn_snd
    have step {l : ℕ} (hl : l < k) {d : Fn M V} (hd' : Scale M D I l α d) :
        Scale M D I l α (fun p => ψ (f p,d p)) := by
      obtain ⟨T,hT,hm'⟩ := hd'.bounded
      exact ih l hl ((hf.lower hl.le).pair hd') (hs.prod hT)
        (fun p hp => ⟨hm hp,hm' hp⟩) (hu.prod isOpen_univ)
        (Set.prod_mono sub (subset_univ _)) hψ
    refine ⟨?_,?_,?_⟩
    · have hloc : LocallyLipschitzOn S φ := by
        intro x hx
        obtain ⟨L,T,hT,hL⟩ := ((hφ.contDiffAt (hu.mem_nhds (sub hx))).of_le
          (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).exists_lipschitzOnWith
        exact ⟨L,T,mem_nhdsWithin_of_mem_nhds hT,hL⟩
      obtain ⟨L,hL⟩ := hloc.exists_lipschitzOnWith_of_compact hs
      obtain ⟨A,hA⟩ := hs.exists_bound_of_continuousOn (hφ.continuousOn.mono sub)
      let C := 1 + |A| + L*B
      have hC : 0 < C := by unfold C; positivity
      have inc (p) (hp : p ∈ D ×ˢ I) (q) (hq : q ∈ D ×ˢ I) (r : ℝ) (hr : 0 ≤ r)
          (h : ‖f p - f q‖ ≤ B*r) : ‖φ (f p)-φ (f q)‖ ≤ C*r := by
        rw [← dist_eq_norm] at h ⊢
        apply (hL.dist_le_mul _ (hm hp) _ (hm hq)).trans
        refine (mul_le_mul_of_nonneg_left h L.coe_nonneg).trans ?_
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hr
      refine ⟨C,hC,⟨hC.le,fun p hp => (hA _ (hm hp)).trans ?_,fun p hp q hq =>
        inc p hp q hq _ (Real.rpow_nonneg (distance_nonneg _ _) _) (hb.diff p hp q hq)⟩,
        fun hk x h t h' u h'' => inc (x,t) ⟨h,h'⟩ (x,u) ⟨h,h''⟩ _ (by positivity)
          (ht hk x h t h' u h'')⟩
      exact (le_abs_self A).trans ((le_add_of_nonneg_left zero_le_one).trans
        (le_add_of_nonneg_right (by positivity)))
    · intro l hl
      obtain ⟨d,h,d'⟩ := hx l hl
      exact ⟨fun p => (fderiv ℝ φ (f p)).comp (d p),
        fun p hp => (hd p hp).hasFDerivAt.comp p.1 (h p hp),
        fun i => step (by omega) (d' i)⟩
    · intro l hl
      obtain ⟨d,h,d'⟩ := hy l hl
      exact ⟨_,fun p hp => (hd p hp).hasFDerivAt.comp_hasDerivWithinAt p.2 (h p hp),step (by omega) d'⟩


variable {u : Fn M K}

lemma scale_of_jets {B : ℝ} (h : Jets M D I k α B u) : Scale M D I k α u := by
  induction k using Nat.strong_induction_on generalizing u with
  | h k ih =>
    have hb := h.val.pos
    have hle : B ≤ B+1 := by linarith
    rw [Scale]
    refine ⟨⟨B+1,by positivity,h.val.mono Subset.rfl hle,fun h1 =>
      ((h.lower le_rfl hle).space h1).1⟩,?_,?_⟩
    · intro l hl
      obtain ⟨_,hd,hj⟩ := h.space (by omega)
      refine ⟨fun p => fderiv ℝ (fun x => u (x,p.2)) p.1,fun p hp => (hd p hp).hasFDerivAt,
        fun i => ih l (by omega) ?_⟩
      exact (hj (axisVec M i) (by simp [axisVec,Pi.norm_single])).lower (by omega) le_rfl
    · intro l hl
      obtain ⟨hd,hj⟩ := h.time (by omega)
      exact ⟨Higher.dt M I u,fun p hp => (hd p hp).hasDerivWithinAt,ih l (by omega)
        (hj.lower (by omega) le_rfl)⟩

lemma Scale.jets (h : Scale M D I k α u) (ho : IsOpen D) (hi : UniqueDiffOn ℝ I) :
    ∃ B : ℝ, 0 < B ∧ Jets M D I k α B u := by
  induction k using Nat.strong_induction_on generalizing u with
  | h k ih =>
    rw [Scale] at h
    obtain ⟨⟨B,hB,hb,ht⟩,hx,hy⟩ := h
    have space : ∃ A : ℝ, 0 < A ∧ (1 ≤ k → Spatial M D I u ∧
        ∀ e : X M, ‖e‖ ≤ 1 → Jets M D I (k-1) α A (Higher.dx M e u)) := by
      by_cases hk : 1 ≤ k
      · obtain ⟨d,hd,dd⟩ := hx (k-1) (by omega)
        obtain ⟨C,hC,hc⟩ := uniform_finite (fun i => ih (k-1) (by omega) (dd i))
        refine ⟨1 + Fintype.card (Ix M)*C,by positivity,fun _ =>
          ⟨fun p hp => (hd p hp).differentiableAt,fun e he => ?_⟩⟩
        refine (jets_directions (v := u) ho hi hC.le ?_ e he).lower le_rfl
          (le_add_of_nonneg_left zero_le_one)
        intro i
        obtain ⟨c,hle,hj⟩ := hc i
        apply (hj.lower le_rfl hle).restrict ho hi Subset.rfl Subset.rfl
        intro p hp
        unfold Higher.dx
        rw [(hd p hp).fderiv]
      exact ⟨1,one_pos,fun h => (hk h).elim⟩
    have time : ∃ A : ℝ, 0 < A ∧ (2 ≤ k → Temporal M D I u ∧
        Jets M D I (k-2) α A (Higher.dt M I u)) := by
      by_cases hk : 2 ≤ k
      · obtain ⟨d,hd,dd⟩ := hy (k-2) (by omega)
        obtain ⟨C,hC,hc⟩ := ih (k-2) (by omega) dd
        exact ⟨C,hC,fun _ => ⟨fun p hp => (hd p hp).differentiableWithinAt,
          hc.restrict ho hi Subset.rfl Subset.rfl (fun p hp => (hd p hp).derivWithin (hi _ hp.2))⟩⟩
      exact ⟨1,one_pos,fun h => (hk h).elim⟩
    obtain ⟨A,hA,hs⟩ := space
    obtain ⟨C,hC,hc⟩ := time
    refine ⟨B+A+C,by positivity,?_⟩
    rw [Jets]
    refine ⟨hb.mono Subset.rfl (by linarith),fun hk => ⟨?_,(hs hk).1,
      fun e he => ((hs hk).2 e he).lower le_rfl (by linarith)⟩,
      fun hk => ⟨(hc hk).1,(hc hk).2.lower le_rfl (by linarith)⟩⟩
    intro x h t h' s h''
    exact (ht hk x h t h' s h'').trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))


lemma Scale.global_comp [FiniteDimensional ℝ V] (hf : Scale M D I k α f)
    {φ : V → W} (hφ : ContDiff ℝ ∞ φ) : Scale M D I k α (fun p => φ (f p)) := by
  obtain ⟨S,hs,hm⟩ := hf.bounded
  exact hf.smooth hs hm isOpen_univ (subset_univ _) hφ.contDiffOn

lemma Scale.add {w : Fn M K} (hu : Scale M D I k α u) (hw : Scale M D I k α w) :
    Scale M D I k α (fun p => u p + w p) :=
  (hu.pair hw).global_comp (φ := fun z => z.1 + z.2) (by fun_prop)

lemma Scale.mul {w : Fn M K} (hu : Scale M D I k α u) (hw : Scale M D I k α w) :
    Scale M D I k α (fun p => u p * w p) :=
  (hu.pair hw).global_comp (φ := fun z => z.1 * z.2) (by fun_prop)

lemma scale_sum {ι : Type} [Fintype ι] {w : ι → Fn M K} (h : ∀ i, Scale M D I k α (w i)) :
    Scale M D I k α (fun p => ∑ i, w i p) :=
  (scale_pi h).global_comp (φ := fun z => ∑ i, z i) (by fun_prop)

lemma Scale.replace {w : Fn M K} {D' : Set (X M)} (h : Scale M D I k α u)
    (ho : IsOpen D) (ho' : IsOpen D') (hi : UniqueDiffOn ℝ I) (hs : D' ⊆ D)
    (he : EqOn w u (D' ×ˢ I)) : Scale M D' I k α w := by
  obtain ⟨_,_,hj⟩ := h.jets ho hi
  exact scale_of_jets (hj.restrict ho' hi hs Subset.rfl he)

lemma Scale.cont (h : Scale M D I k α f) (ha : 0 < α) : ContinuousOn f (D ×ˢ I) := by
  rw [Scale] at h
  obtain ⟨_,_,hb,_⟩ := h.1
  exact Comparison.continuous_bound ha hb

lemma Scale.uniform {ι : Type} [Fintype ι] {w : ι → Fn M K} {z : X M} {R : ℝ}
    (ha : 0 < α) (ha' : α < 1) (hab : a < b)
    (h : ∀ i, Scale M (Metric.ball z R) (Icc a b) k α (w i)) :
    ∃ B : ℝ, 0 < B ∧ ∀ i, controlled (M := M) (Metric.ball z R) (Icc a b) k α B (w i) := by
  obtain ⟨A,hA,hh⟩ := uniform_finite (fun i => (h i).jets Metric.isOpen_ball (uniqueDiffOn_Icc hab))
  obtain ⟨C,hC,hc⟩ := jets_to_controlled M K k α (b-a) ha ha' (sub_pos.mpr hab)
  refine ⟨C*A,by positivity,fun i => ?_⟩
  obtain ⟨_,hle,hj⟩ := hh i
  exact hc _ _ a b A hab le_rfl hA.le _ (hj.lower le_rfl hle)
end Composition

lemma raw_jets (P : SchauderCover G) (j : Fin P.count)
    (ha : 0 < α) (ha' : α < 1) (hab : a < b)
    (hv : v ∈ Systems.Holder G.atlas (Icc a b) k α) :
    ∃ B : ℝ, ∀ i, Jets M (Bundle.outer P j) (Icc a b) k α B (rawComponents P v j i) := by
  obtain ⟨A,hA,hv'⟩ := outer_control P ha ha' hab hv
  obtain ⟨C,_,hc⟩ := controlled_to_jets M K k α (b-a) ha ha' (sub_pos.mpr hab)
  exact ⟨C*A,fun i => hc _ _ a b A hab le_rfl hA.le _ (hv' j i)⟩

lemma chart_scale (P : SchauderCover G) (j : Fin P.count)
    (ha : 0 < α) (ha' : α < 1) (hab : a < b)
    (hv : v ∈ Systems.Holder G.atlas (Icc a b) (k+2) α)
    (hv₂ : v ∈ Systems.Holder G.atlas (Icc a b) 2 α)
    {W : Correction E} (hw : ChartFormula G (frame P j) W) :
    Scale M (Bundle.outer P j) (Icc a b) (k+1) α (chartJet G (frame P j) v) := by
  obtain ⟨_,hj⟩ := raw_jets P j ha ha' hab hv
  obtain ⟨_,_,hr⟩ := outer_control P ha ha' hab hv₂
  have hi := uniqueDiffOn_Icc hab
  have hp := (P.pos j).trans (P.margin j)
  have h (i) := (scale_of_jets (hj i)).lower (show k+1 ≤ k+2 by omega)
  have hs (i : Ix M) (u w : Fin E.rank) := (stationary_jets (M := M) hp ha ha' (k+1)
    ((hw.1.1 i u w).mono (P.inside j)))
  have hfirst (i : Ix M) (u : Fin E.rank) :
      Scale M (Bundle.outer P j) (Icc a b) (k+1) α
        (fun p => (chartJet G (frame P j) v p).2.2.2 i u) := by
    have hd := scale_of_jets (((hj u).space (by omega)).2.2 (axisVec M i)
      (by simp [axisVec,Pi.norm_single]))
    have hm (w) : Scale M (Bundle.outer P j) (Icc a b) (k+1) α
        (fun p => W.firstOrder i u w p.1 * rawComponents P v j w p) := by
      obtain ⟨_,_,hf⟩ := hs i u w
      exact (scale_of_jets (hf _ hi)).mul (h w)
    apply (hd.add (scale_sum hm)).replace Metric.isOpen_ball Metric.isOpen_ball hi Subset.rfl
    intro p hpp
    exact (hw.2 p.1 (P.inside j (Metric.ball_subset_closedBall hpp.1)) (v p.2)
      (fun w => (raw_space P j (fun z => (hr j z).1) p.2 hpp.2 w).contDiffAt
        (Metric.isOpen_ball.mem_nhds hpp.1))).1 i u
  have hspace (i : Ix M) : Scale M (Bundle.outer P j) (Icc a b) (k+1) α
      (fun p => (chartJet G (frame P j) v p).1 i) := by
    obtain ⟨_,_,hx⟩ := stationary_jets (M := M) hp ha ha' (k+1)
      (w := fun y => y i) (by fun_prop)
    apply (scale_of_jets (hx _ hi)).replace Metric.isOpen_ball Metric.isOpen_ball hi Subset.rfl
    intro p hpp
    exact congrFun ((chart (frame P j)).right_inv
      (domain_target (P.inside j (Metric.ball_subset_closedBall hpp.1))).1) i
  obtain ⟨_,_,ht⟩ := smooth_jets (M := M) hp hab ha ha' (v := fun p => p.2)
    contDiffOn_snd (k+1)
  exact (scale_pi hspace).pair ((scale_of_jets ht).pair
    ((scale_pi h).pair (scale_pi (fun i => scale_pi (hfirst i)))))


/-- Uniform positivity on a compact family, also when the space of
directions is zero dimensional or the family is empty. -/
lemma compact_positive {S : Set (Mat M)} (hc : IsCompact S)
    (hp : ∀ A ∈ S, Positive (M := M) A) :
    ∃ l L, 0 < l ∧ l ≤ L ∧ ∀ A ∈ S, Flat.elliptic (M := M) l L A := by
  let U := {z : X M | ∑ i, z i ^ 2 = (1 : ℝ)}
  have hu : IsCompact U := by
    refine (isCompact_closedBall (0 : X M) 1).of_isClosed_subset
      (isClosed_eq (by fun_prop) continuous_const) ?_
    intro z hz
    rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have h : z i ^ 2 ≤ 1 := (Finset.single_le_sum (f := fun j => z j ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)).trans_eq hz
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> nlinarith
  let q := fun p : Mat M × X M => quad (M := M) p.1 p.2
  have hq : Continuous q := by unfold q quad; fun_prop
  have h : ∃ l L, 0 < l ∧ l ≤ L ∧ ∀ p ∈ S ×ˢ U, l ≤ q p ∧ q p ≤ L := by
    by_cases hn : (S ×ˢ U).Nonempty
    · obtain ⟨x,hx,hmin⟩ := (hc.prod hu).exists_isMinOn hn hq.continuousOn
      obtain ⟨y,hy,hmax⟩ := (hc.prod hu).exists_isMaxOn hn hq.continuousOn
      have hne : x.2 ≠ 0 := by
        intro he
        simpa [U,he] using hx.2
      exact ⟨q x,q y,(hp _ hx.1).2 _ hne,hmin hy,fun p h => ⟨hmin h,hmax h⟩⟩
    exact ⟨1,1,one_pos,le_rfl,fun p h => (hn ⟨p,h⟩).elim⟩
  obtain ⟨l,L,hl,hL,hb⟩ := h
  refine ⟨l,L,hl,hL,fun A ha => ⟨hp A ha,?_⟩⟩
  intro z
  by_cases hz : z = 0
  · simp [hz,quad]
  let r := Real.sqrt (∑ i, z i ^ 2)
  have hr : 0 < r := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
    exact Real.sqrt_pos.mpr (Finset.sum_pos' (fun _ _ => sq_nonneg _)
      ⟨i,Finset.mem_univ i,sq_pos_of_ne_zero hi⟩)
  have he : (∑ i, z i ^ 2) = r^2 := (Real.sq_sqrt (Finset.sum_nonneg
    fun _ _ => sq_nonneg _)).symm
  have hunit : r⁻¹ • z ∈ U := by
    simp only [U,mem_ofPred_eq,Pi.smul_apply,smul_eq_mul,mul_pow,← Finset.mul_sum,he,
      inv_pow,inv_mul_cancel₀ (pow_ne_zero 2 hr.ne')]
  have eq : q (A,r⁻¹ • z) * r^2 = quad (M := M) A z := by
    simp only [q,quad,Finset.sum_mul,Pi.smul_apply,smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    field_simp
  obtain ⟨h₁,h₂⟩ := hb (A,r⁻¹ • z) ⟨ha,hunit⟩
  rw [he,← eq]
  exact ⟨mul_le_mul_of_nonneg_right h₁ (sq_nonneg _),
    mul_le_mul_of_nonneg_right h₂ (sq_nonneg _)⟩

lemma Scale.restrict {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {D U : Set (X M)} {I : Set ℝ} {f : Flat.Fn M V}
    (h : Scale M D I k α f) (hs : U ⊆ D) : Scale M U I k α f := by
  induction k using Nat.strong_induction_on generalizing f with
  | h k ih =>
    rw [Scale] at h ⊢
    obtain ⟨⟨B,hB,hb,ht⟩,hx,hy⟩ := h
    have sub : U ×ˢ I ⊆ D ×ˢ I := Set.prod_mono hs Subset.rfl
    refine ⟨⟨B,hB,⟨hb.pos,fun p hp => hb.norm p (sub hp),
      fun p hp q hq => hb.diff p (sub hp) q (sub hq)⟩,fun hk x h => ht hk x (hs h)⟩,?_,?_⟩
    · intro l hl
      obtain ⟨d,hd,dd⟩ := hx l hl
      exact ⟨d,fun p hp => hd p (sub hp),fun i => ih l (by omega) (dd i)⟩
    · intro l hl
      obtain ⟨d,hd,dd⟩ := hy l hl
      exact ⟨d,fun p hp => hd p (sub hp),ih l (by omega) dd⟩

lemma enlarge {D : Set (X M)} {I : Set ℝ} {u : Flat.Fn M K} {B C : ℝ}
    (h : controlled (M := M) D I k α B u) (hle : B ≤ C) :
    controlled (M := M) D I k α C u :=
  ⟨h.1,h.2.trans (ENNReal.ofReal_le_ofReal hle)⟩


lemma coefficient_control (P : SchauderCover G) (j : Fin P.count)
    (ha : 0 < α) (ha' : α < 1) (hab : a < b)
    (hQ : QuasilinearSystem G Q) {F : Slice E}
    (hv : v ∈ Systems.Holder G.atlas (Icc a b) (k+2) α)
    (hv₂ : v ∈ Systems.Holder G.atlas (Icc a b) 2 α)
    (hf : (fun t => F t (v t)) ∈ Systems.Holder G.atlas (Icc a b) (k+1) α)
    (W : Correction E) (hw : ChartFormula G (frame P j) W)
    (hm : MapsTo (chartJet G (frame P j) v) (Bundle.outer P j ×ˢ Icc a b)
      (Q.allowed (frame P j))) :
    CoefficientControl P j Q F v W a b α (k+1) := by
  obtain ⟨R,hr,hR⟩ := exists_between (P.margin j)
  let c := frame P j
  let z := chartJet G c v
  let D := Metric.ball (P.center j) R
  let T := Metric.closedBall (P.center j) R
  let I := Icc a b
  have hd : D ⊆ T := Metric.ball_subset_closedBall
  have ht : T ⊆ Bundle.outer P j := Metric.closedBall_subset_ball hR
  have hs := hd.trans ht
  have hj : Scale M (Bundle.outer P j) I (k+1) α z := chart_scale P j ha ha' hab hv hv₂ hw
  have hz := hj.restrict hs
  let S := z '' (T ×ˢ I)
  have hc : IsCompact S := ((isCompact_closedBall _ _).prod isCompact_Icc).image_of_continuousOn
    ((hj.cont ha).mono (Set.prod_mono ht Subset.rfl))
  have hsub : S ⊆ Q.allowed c := image_subset_iff.mpr (hm.mono_left (Set.prod_mono ht Subset.rfl))
  have hmaps : MapsTo z (D ×ˢ I) S := fun p hp => ⟨p,⟨hd hp.1,hp.2⟩,rfl⟩
  obtain ⟨ho,hpos,hA,hB⟩ := hQ.1 c
  have hmat := hz.smooth hc hmaps ho hsub hA
  have hvec := hz.smooth hc hmaps ho hsub hB
  obtain ⟨l,L,hl,hL,hell⟩ := compact_positive (M := M)
    (hc.image_of_continuousOn (hA.continuousOn.mono hsub))
    (by rintro _ ⟨w,hw',rfl⟩; exact (hpos w (hsub hw')).2)
  have mat (i r : Ix M) : Scale M D I (k+1) α (fun p => Q.A c (z p) i r) :=
    hmat.global_comp (φ := fun A => A i r) (by fun_prop)
  have cast (i r : Ix M) : Scale M D I (k+1) α (fun p => (Q.A c (z p) i r : K)) :=
    (mat i r).global_comp (φ := RCLike.ofRealCLM) (RCLike.ofRealCLM : ℝ →L[ℝ] K).contDiff
  have stationary (w : X M → K) (h : ContDiffOn ℝ ∞ w (domain E c univ)) :
      Scale M D I (k+1) α (fun p => w p.1) := by
    obtain ⟨_,_,h'⟩ := stationary_jets (M := M) ((P.pos j).trans (P.margin j)) ha ha' (k+1)
      (h.mono (P.inside j))
    exact (scale_of_jets (h' I (uniqueDiffOn_Icc hab))).restrict hs
  let A := corrected P j W (frozen P j Q v)
  have grad (m : Ix M) (u w : Fin E.rank) :
      Scale M D I (k+1) α (fun p => A.B p m u w) := by
    simp only [A,corrected,frozen,pureSecond,Pi.zero_apply,zero_add]
    exact scale_sum (fun i => scale_sum (fun r => (cast i r).mul
      (stationary _ (hw.1.2.1 i r m u w))))
  have val (u w : Fin E.rank) : Scale M D I (k+1) α (fun p => A.C p u w) := by
    simp [A,corrected,frozen,pureSecond]
    exact scale_sum (fun i => scale_sum (fun r => (cast i r).mul
      (stationary _ (hw.1.2.2 i r u w))))
  obtain ⟨_,hjf⟩ := raw_jets P j ha ha' hab hf
  have force (u : Fin E.rank) : Scale M D I (k+1) α (sourceTerm P j Q F v u) :=
    (hvec.global_comp (φ := fun w => w u) (by fun_prop)).add
      ((scale_of_jets (hjf u)).restrict hs)
  obtain ⟨A₀,ha₀,h₀⟩ := Scale.uniform ha ha' hab (fun p : Ix M × Ix M => mat p.1 p.2)
  obtain ⟨A₁,ha₁,h₁⟩ := Scale.uniform ha ha' hab (fun p : Ix M × Fin E.rank × Fin E.rank =>
    grad p.1 p.2.1 p.2.2)
  obtain ⟨A₂,ha₂,h₂⟩ := Scale.uniform ha ha' hab (fun p : Fin E.rank × Fin E.rank => val p.1 p.2)
  obtain ⟨A₃,ha₃,h₃⟩ := Scale.uniform ha ha' hab force
  refine ⟨R,l,L,A₀+A₁+A₂+A₃,hr,hR.le,hl,hL,by positivity,⟨?_,?_,?_,?_⟩,?_⟩
  · exact fun p hp => hell _ ⟨z p,hmaps hp,rfl⟩
  · exact fun i r => enlarge (h₀ (i,r)) (by linarith)
  · exact fun m u w => enlarge (h₁ (m,u,w)) (by linarith)
  · exact fun u w => enlarge (h₂ (u,w)) (by linarith)
  · exact fun u => enlarge (h₃ u) (by linarith)


/-- Gain one spatial order without shortening the closed time interval.
The trace cost is paid separately at each order. -/
theorem bootstrap_step (hQ : QuasilinearSystem G Q)
    (ha : 0 < α) (ha' : α < 1) {F : Slice E} (hF : LowerOrderOnScales G Q α F)
    (hab : a < b) (hv₂ : v ∈ Systems.Holder G.atlas (Icc a b) 2 α)
    (hs : E.SectionOn univ (v a))
    (had : ∀ t ∈ Icc a b, admissible G Q t (v t))
    (he : ∀ t ∈ Icc a b, timeDerivative (Icc a b) v t = evolution G Q F v t)
    (hv : v ∈ Systems.Holder G.atlas (Icc a b) (k+2) α) :
    v ∈ Systems.Holder G.atlas (Icc a b) (k+1+2) α := by
  obtain ⟨P⟩ := exists_schauderCover G
  have hf := hF k a b hab v hv had
  obtain ⟨B,hB,hb⟩ := uniform_finite (fun j => local_gain P j ha ha' hab hQ hs had he hv₂
    (coefficient_control P j ha ha' hab hQ hv hv₂ hf))
  obtain ⟨_,_,inn⟩ := Higher.inner P (k+1+2) α (b-a) ha ha' (sub_pos.mpr hab)
  refine (inn a b hab le_rfl v B hB.le ?_).1
  intro j i
  obtain ⟨_,hle,hj⟩ := hb j
  exact enlarge (hj i) hle

theorem bootstrap : expected_bootstrap := by
  intro M K _ E G Q hQ α ha ha' F hF a b hab I v hv hs had he
  have higher (k : ℕ) : v ∈ Systems.Holder G.atlas I (k+2) α := by
    induction k with
    | zero => exact hv
    | succ k ih => exact bootstrap_step hQ ha ha' hF hab hv hs had he ih
  have hall (m : ℕ) : v ∈ Systems.Holder G.atlas I m α := by
    obtain ⟨_,_,incl⟩ := Higher.inclusion G (m+2) m (by omega) α (b-a) ha ha' (sub_pos.mpr hab)
    exact (incl a b hab le_rfl v (higher m)).1
  exact ⟨hall,(Higher.smooth_iff G α a b ha ha' hab v).mpr hall⟩

end IndexGeometry.GEO12.Parabolic.C06_05

