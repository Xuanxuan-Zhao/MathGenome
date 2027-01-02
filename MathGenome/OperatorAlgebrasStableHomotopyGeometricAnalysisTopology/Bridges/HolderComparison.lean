import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.HigherHolder
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SchauderBundle

noncomputable section
open Set Filter Topology
open scoped ENNReal ContDiff
namespace IndexGeometry.GEO12.Localization.ConnectionComparison
open Sobolev Parabolic.Systems Flat Higher
variable {M : Manifold} {K : Type} [RCLike K] {E : SmoothBundle M K}
  {G : Background E} {α : ℝ}

abbrev U (P : SchauderCover G) (j : Fin P.count) := Metric.ball (P.center j) (P.r j)

abbrev pd (M : Manifold) (i : Ix M) (f : Fn M K) := Higher.dx M (Charts.axisVec M i) f

def firstJet (P : SchauderCover G) (j : Fin P.count) (v : Path E)
    (i : Ix M) (u : Fin E.rank) : Fn M K := fun p =>
  let a := Bundle.frame P j
  let x := (chart a).symm p.1
  E.coord a x (first G.conn (v p.2) x (axis a x i)) u

def secondJet (P : SchauderCover G) (j : Fin P.count) (v : Path E)
    (i r : Ix M) (u : Fin E.rank) : Fn M K := fun p =>
  let a := Bundle.frame P j
  let x := (chart a).symm p.1
  E.coord a x (second G.metric G.conn a (v p.2) x i r) u

/-- Parabolic control measured in a background connection. Spatial C² and time
differentiability are membership conditions, not quantitative chart estimates.
Only the covariant first and second spatial derivatives are measured. -/
structure Cov (P : SchauderCover G) (j : Fin P.count) (I : Set ℝ) (α B : ℝ) (v : Path E) : Prop where
  slice : ∀ t ∈ I, ∀ u, ContDiffOn ℝ 2 (fun x => rawComponents P v j u (x,t)) (U P j)
  value : ∀ u, Jets M (U P j) I 0 α B (rawComponents P v j u)
  time : ∀ u, TimeBound M (U P j) I α B (rawComponents P v j u)
  regular : ∀ u, Temporal M (U P j) I (rawComponents P v j u)
  velocity : ∀ u, Jets M (U P j) I 0 α B (Higher.dt M I (rawComponents P v j u))
  grad : ∀ i u, Jets M (U P j) I 0 α B (firstJet P j v i u)
  gradTime : ∀ i u, TimeBound M (U P j) I α B (firstJet P j v i u)
  hess : ∀ i r u, Jets M (U P j) I 0 α B (secondJet P j v i r u)

variable {I : Set ℝ} {D : Set (X M)} {k : ℕ} {B F H : ℝ} {v w f : Fn M K}
lemma time_mono (h : TimeBound M D I α B f) (hle : B ≤ H) :
    TimeBound M D I α H f := by
  intro x hx t ht u hu
  exact (h x hx t ht u hu).trans (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg (abs_nonneg _) _))

lemma time_sub (hv : TimeBound M D I α B v) (hw : TimeBound M D I α F w)
    (eq : ∀ p ∈ D ×ˢ I, v p = f p + w p) :
    TimeBound M D I α (B+F) f := by
  intro x hx t ht u hu
  rw [eq_sub_iff_add_eq.mpr (eq (x,t) ⟨hx,ht⟩).symm,
      eq_sub_iff_add_eq.mpr (eq (x,u) ⟨hx,hu⟩).symm]
  rw [sub_sub_sub_comm, add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hv x hx t ht u hu) (hw x hx t ht u hu))

lemma subtract (ho : IsOpen D) (hi : UniqueDiffOn ℝ I)
    (hv : Jets M D I k α B v) (hw : Jets M D I k α F w)
    (eq : ∀ p ∈ D ×ˢ I, v p = f p + w p) :
    Jets M D I k α (B+F) f := by
  have h := hw.smul_field (-1) ho hi
  rw [norm_neg, norm_one, one_mul] at h
  apply (hv.add h ho hi).restrict ho hi Subset.rfl Subset.rfl
  intro p hp
  dsimp only
  rw [eq p hp]
  simp

lemma pdBound (hv : Jets M D I k α B v) (hk : 1 ≤ k) (i : Ix M) :
    Jets M D I (k-1) α B (pd M i v) :=
  (hv.space hk).2.2 (Charts.axisVec M i) (by simp [Charts.axisVec, Pi.norm_single])

lemma step (ho : IsOpen D) (hi : UniqueDiffOn ℝ I)
    (hB : 0 ≤ B) (hF : 0 ≤ F)
    (hv : Jets M D I 0 α B v)
    (ht : TimeBound M D I α B v) (hs : Spatial M D I v)
    (hd : ∀ i : Ix M, Jets M D I 0 α F (pd M i v)) :
    Jets M D I 1 α (B + Fintype.card (Ix M)*F) v := by
  have hle : B ≤ B + Fintype.card (Ix M)*F := le_add_of_nonneg_right (by positivity)
  rw [Jets]
  refine ⟨hv.val.mono Subset.rfl hle, fun _ => ⟨time_mono ht hle,hs,?_⟩,fun h => by omega⟩
  intro e he
  exact (jets_directions ho hi hF hd e he).lower le_rfl (le_add_of_nonneg_left hB)

lemma matrixBound {z : X M} {R : ℝ} (hr : 0 < R) (ha : 0 < α) (ha' : α < 1)
    (k : ℕ) {ι ρ : Type} [Fintype ι] [Fintype ρ] (A : ρ → ι → X M → K)
    (hs : ∀ r i, ContDiffOn ℝ ∞ (A r i) (Metric.closedBall z R)) :
    ∃ C : ℝ, 0 < C ∧ ∀ r I, UniqueDiffOn ℝ I → ∀ B : ℝ, 0 ≤ B →
      ∀ g : ι → Fn M K, (∀ i, Jets M (Metric.ball z R) I k α B (g i)) →
      Jets M (Metric.ball z R) I k α (C*B) (fun p => ∑ i, A r i p.1 * g i p) := by
  obtain ⟨C,hC,hc⟩ := Charts.uniform_finite (fun r => jet_matrix (M:=M) hr ha ha' k (hs r))
  refine ⟨C,hC,fun r I hi B hB g hg => ?_⟩
  obtain ⟨c,hle,h⟩ := hc r
  exact (h I hi B hB g hg).lower le_rfl (mul_le_mul_of_nonneg_right hle hB)

variable (P : SchauderCover G) (j : Fin P.count)

abbrev A (W : Bundle.Correction E) (i : Ix M) (u : Fin E.rank)
    (g : Fin E.rank → Fn M K) : Fn M K :=
  fun p => ∑ w, W.firstOrder i u w p.1 * g w p

abbrev L (W : Bundle.Correction E) (i r : Ix M) (u : Fin E.rank)
    (g : Fin E.rank → Fn M K) : Fn M K :=
  fun p => ∑ kw : Ix M × Fin E.rank, W.gradient i r kw.1 u kw.2 p.1 * pd M kw.1 (g kw.2) p

abbrev Z (W : Bundle.Correction E) (i r : Ix M) (u : Fin E.rank)
    (g : Fin E.rank → Fn M K) : Fn M K :=
  fun p => ∑ w, W.value i r u w p.1 * g w p

structure Laws (W : Bundle.Correction E) (α C : ℝ) : Prop where
  formula : Bundle.ChartFormula G (Bundle.frame P j) W
  bar : 0 < C
  first : ∀ k : ℕ, k ≤ 1 → ∀ i u I, UniqueDiffOn ℝ I → ∀ B : ℝ, 0 ≤ B →
    ∀ g : Fin E.rank → Fn M K, (∀ w, Jets M (U P j) I k α B (g w)) →
      Jets M (U P j) I k α (C*B) (A W i u g)
  grad : ∀ i r u I, UniqueDiffOn ℝ I → ∀ B : ℝ, 0 ≤ B →
    ∀ g : Fin E.rank → Fn M K, (∀ i w, Jets M (U P j) I 0 α B (pd M i (g w))) →
      Jets M (U P j) I 0 α (C*B) (L W i r u g)
  zero : ∀ i r u I, UniqueDiffOn ℝ I → ∀ B : ℝ, 0 ≤ B →
    ∀ g : Fin E.rank → Fn M K, (∀ w, Jets M (U P j) I 0 α B (g w)) →
      Jets M (U P j) I 0 α (C*B) (Z W i r u g)

lemma laws (ha : 0 < α) (ha' : α < 1) : ∃ W C, Laws P j W α C := by
  obtain ⟨Γ,hΓ⟩ := Bundle.MetricFormula.metric_law G (Bundle.frame P j)
  let W := Bundle.correction (Bundle.connMatrix G (Bundle.frame P j)) Γ
  have hf : Bundle.ChartFormula G (Bundle.frame P j) W :=
    Bundle.formula_of_laws (Bundle.frame_law G _) hΓ
  have hsub := (Metric.closedBall_subset_closedBall (x:=P.center j) (P.margin j).le).trans (P.inside j)
  have hm := fun k => matrixBound (M:=M) (z:=P.center j) (P.pos j) ha ha' k
    (fun r : Ix M × Fin E.rank => W.firstOrder r.1 r.2)
    (fun r w => (hf.1.1 _ _ w).mono hsub)
  obtain ⟨a,ha0,ba⟩ := hm 0
  obtain ⟨b,hb0,bb⟩ := hm 1
  obtain ⟨l,hl,bl⟩ := matrixBound (M:=M) (z:=P.center j) (P.pos j) ha ha' 0
    (fun (z : Ix M × Ix M × Fin E.rank) (kw : Ix M × Fin E.rank) =>
      W.gradient z.1 z.2.1 kw.1 z.2.2 kw.2) (fun _ _ => (hf.1.2.1 _ _ _ _ _).mono hsub)
  obtain ⟨z,hz,bz⟩ := matrixBound (M:=M) (z:=P.center j) (P.pos j) ha ha' 0
    (fun (z : Ix M × Ix M × Fin E.rank) => W.value z.1 z.2.1 z.2.2)
    (fun _ _ => (hf.1.2.2 _ _ _ _).mono hsub)
  refine ⟨W,a+b+l+z,hf,by positivity,?_,?_,?_⟩
  · intro k hk i u I hi B hB g hg
    interval_cases k
    · exact (ba (i,u) I hi B hB g hg).lower le_rfl (mul_le_mul_of_nonneg_right (by linarith) hB)
    · exact (bb (i,u) I hi B hB g hg).lower le_rfl (mul_le_mul_of_nonneg_right (by linarith) hB)
  · intro i r u I hi B hB g hg
    exact (bl (i,r,u) I hi B hB (fun kw => pd M kw.1 (g kw.2)) (fun kw => hg _ _)).lower
      le_rfl (mul_le_mul_of_nonneg_right (by linarith) hB)
  · intro i r u I hi B hB g hg
    exact (bz (i,r,u) I hi B hB g hg).lower le_rfl (mul_le_mul_of_nonneg_right (by linarith) hB)

variable {C : ℝ} {W : Bundle.Correction E} {v₀ : Path E}
abbrev Slice (I : Set ℝ) (v : Path E) :=
  ∀ t ∈ I, ∀ u, ContDiffOn ℝ 2 (fun x => rawComponents P v j u (x,t)) (U P j)

lemma expand (h : Laws P j W α C) (s : Slice P j I v₀) (p : X M × ℝ)
    (hp : p ∈ U P j ×ˢ I) :
    let g := rawComponents P v₀ j
    (∀ i u, firstJet P j v₀ i u p = pd M i (g u) p + A W i u g p) ∧
    ∀ i r u, secondJet P j v₀ i r u p =
      pd M i (pd M r (g u)) p + L W i r u g p + Z W i r u g p := by
  have hy := P.inside j (Metric.ball_subset_closedBall
    (Metric.ball_subset_ball (P.margin j).le hp.1))
  have t := h.formula.2 p.1 hy (v₀ p.2) (fun u =>
    (s p.2 hp.2 u).contDiffAt (Metric.isOpen_ball.mem_nhds hp.1))
  refine ⟨t.1,?_⟩
  intro i r u
  dsimp only [L]
  rw [Fintype.sum_prod_type]
  exact t.2 i r u

lemma chartToCov (h : Laws P j W α C) (ha : 0 < α)
    (hi : UniqueDiffOn ℝ I) (hB : 0 ≤ B)
    (chartJets : ∀ u, Jets M (U P j) I 2 α B (rawComponents P v₀ j u)) :
    Cov P j I α ((1+C+C)*B) v₀ := by
  let g := rawComponents P v₀ j
  have ho : IsOpen (U P j) := Metric.isOpen_ball
  have hc := h.bar
  have b1 : B + C*B ≤ (1+C+C)*B := by rw [add_mul,add_mul,one_mul]; exact le_add_of_nonneg_right (by positivity)
  have b0 : B ≤ (1+C+C)*B := (le_add_of_nonneg_right (by positivity)).trans b1
  have s : Slice P j I v₀ := fun t ht i =>
    spatial_regular (Higher.Comparison.jets_regular ho hi ha (chartJets i)) ht
  have d (i u) : Jets M (U P j) I 1 α B (pd M i (g u)) :=
    pdBound (chartJets u) (by decide) i
  have d1 (i u) : Jets M (U P j) I 1 α ((1+C+C)*B) (firstJet P j v₀ i u) := by
    have l := h.first 1 le_rfl i u I hi B hB g (fun w => (chartJets w).lower (by decide) le_rfl)
    exact (((d i u).add l ho hi).restrict ho hi Subset.rfl Subset.rfl
      (w := firstJet P j v₀ i u) (fun p hp => (expand P j h s p hp).1 i u)).lower le_rfl b1
  refine ⟨s,fun u => (chartJets u).lower (by decide) b0,
    fun u => time_mono ((chartJets u).space (by decide)).1 b0,
    fun u => ((chartJets u).time (by decide)).1,
    fun u => ((chartJets u).time (by decide)).2.lower le_rfl b0,
    fun i u => (d1 i u).lower (by decide) le_rfl,
    fun i u => ((d1 i u).space le_rfl).1,?_⟩
  intro i r u
  have l := h.grad i r u I hi B hB g (fun i w => (d i w).lower (by decide) le_rfl)
  have z := h.zero i r u I hi B hB g (fun w => (chartJets w).lower (by decide) le_rfl)
  rw [add_mul,add_mul,one_mul]
  apply (((pdBound (d r u) le_rfl i).add l ho hi).add z ho hi).restrict ho hi Subset.rfl Subset.rfl
  exact fun p hp => (expand P j h s p hp).2 i r u

def reverseFactor (M : Manifold) (C : ℝ) : ℝ :=
  let n : ℝ := Fintype.card (Ix M)
  let d := 1+C
  let l := 1+n*d
  let m := d + (1+C*l)
  let w := 1+C+C*d
  1+n*(m+n*w)

lemma reversePos (M : Manifold) (hC : 0 < C) : 0 < reverseFactor M C := by
  unfold reverseFactor
  dsimp
  positivity

lemma covToChart (h : Laws P j W α C)
    (hi : UniqueDiffOn ℝ I) (hB : 0 ≤ B) (hv : Cov P j I α B v₀) (u : Fin E.rank) :
    Jets M (U P j) I 2 α (reverseFactor M C * B) (rawComponents P v₀ j u) := by
  let g := rawComponents P v₀ j
  let n : ℝ := Fintype.card (Ix M)
  let d := 1+C
  let l := 1+n*d
  let m := d + (1+C*l)
  let w := 1+C+C*d
  have ho : IsOpen (U P j) := Metric.isOpen_ball
  have hc := h.bar
  have hn : 0 ≤ n := by unfold n; positivity
  have hd : 0 < d := by unfold d; positivity
  have hl : 0 < l := by unfold l; positivity
  have hm : 0 < m := by unfold m; positivity
  have hw : 0 < w := by unfold w; positivity
  have ds (i) : Spatial M (U P j) I (g i) :=
    fun p hp => ((hv.slice _ hp.2 i).contDiffAt (ho.mem_nhds hp.1)).differentiableAt (by simp)
  have low (i z) : Jets M (U P j) I 0 α (d*B) (pd M i (g z)) := by
    rw [show d*B = B+C*B by unfold d; ring]
    apply subtract ho hi (hv.grad i z) (h.first 0 (by decide) i z I hi B hB g hv.value)
    exact fun p hp => (expand P j h hv.slice p hp).1 i z
  have val1 (z) : Jets M (U P j) I 1 α (l*B) (g z) := by
    rw [show l*B = B + Fintype.card (Ix M)*(d*B) by unfold l n; ring]
    exact step ho hi hB (by positivity) (hv.value z) (hv.time z) (ds z) (fun i => low i z)
  have high (i r) : Jets M (U P j) I 0 α (w*B) (pd M i (pd M r (g u))) := by
    rw [show w*B = B+C*B+C*(d*B) by unfold w; ring]
    have l0 := h.grad i r u I hi _ (by positivity : 0 ≤ d*B) g low
    have z0 := h.zero i r u I hi B hB g hv.value
    have hz : Jets M (U P j) I 0 α (B+C*B)
        (fun p => pd M i (pd M r (g u)) p + L W i r u g p) :=
      subtract ho hi (hv.hess i r u) z0 (fun p hp => (expand P j h hv.slice p hp).2 i r u)
    exact subtract ho hi hz l0 (fun _ _ => rfl)
  have der (r) : Jets M (U P j) I 1 α ((m+n*w)*B) (pd M r (g u)) := by
    rw [show (m+n*w)*B = m*B + Fintype.card (Ix M)*(w*B) by unfold n; ring]
    apply step ho hi (by positivity) (by positivity) _ _ _ (fun i => high i r)
    · exact (low r u).lower le_rfl
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hB)
    · have bound := (h.first 1 le_rfl r u I hi _ (by positivity : 0 ≤ l*B) g val1).space le_rfl
      apply time_mono (time_sub (f := pd M r (g u)) (hv.gradTime r u) bound.1
        (fun p hp => (expand P j h hv.slice p hp).1 r u))
      rw [show m*B = d*B+(B+C*(l*B)) by unfold m; ring]
      exact le_add_of_nonneg_left (by positivity)
    · intro p hp
      have h2 := (hv.slice _ hp.2 u).contDiffAt (ho.mem_nhds hp.1)
      exact ((h2.fderiv_right (by norm_num : (1:ℕ∞ω)+1 ≤ 2)).clm_apply
        (contDiffAt_const (c:=Charts.axisVec M r))).differentiableAt (by simp)
  have b0 : B ≤ reverseFactor M C*B := by
    change B ≤ (1+n*(m+n*w))*B
    rw [add_mul, one_mul]
    exact le_add_of_nonneg_right (by positivity)
  rw [Jets]
  refine ⟨(hv.value u).val.mono Subset.rfl b0,fun _ => ⟨time_mono (hv.time u) b0,ds u,?_⟩,
    fun _ => ⟨hv.regular u,(hv.velocity u).lower le_rfl b0⟩⟩
  intro e he
  apply (jets_directions ho hi (by positivity : 0 ≤ (m+n*w)*B) der e he).lower le_rfl
  change n * ((m+n*w)*B) ≤ (1+n*(m+n*w))*B
  rw [add_mul 1,one_mul,mul_assoc n (m+n*w) B]
  exact le_add_of_nonneg_left hB

lemma raiseCov (hv : Cov P j I α B v₀) (h : B ≤ H) : Cov P j I α H v₀ :=
  ⟨hv.slice, fun u => (hv.value u).lower le_rfl h,
    fun u => time_mono (hv.time u) h, hv.regular,
    fun u => (hv.velocity u).lower le_rfl h, fun i u => (hv.grad i u).lower le_rfl h,
    fun i u => time_mono (hv.gradTime i u) h, fun i r u => (hv.hess i r u).lower le_rfl h⟩

def Admissible (I : Set ℝ) (α B : ℝ) (v : Path E) : Prop :=
  0 ≤ B ∧ ∀ j, Cov P j I α B v

/-- Least uniform component bound in the fixed finite cover, infinite if
the spatial or temporal regularity or any Hölder requirement fails. -/
def connectionNorm (I : Set ℝ) (α : ℝ) (v : Path E) : ℝ≥0∞ :=
  ⨅ c : {b : ℝ // Admissible P I α b v}, ENNReal.ofReal c.val

lemma compareBounds {T : ℝ} (ha : 0 < α) (ha' : α < 1) (hT : 0 < T) :
    ∃ C : ℝ, 0 < C ∧ ∀ a b : ℝ, a < b → b-a ≤ T →
    ∀ (v : Path E) (B : ℝ), 0 ≤ B →
      ((v ∈ Holder G.atlas (Icc a b) 2 α →
          holderNorm G.atlas (Icc a b) 2 α v ≤ ENNReal.ofReal B →
          Admissible P (Icc a b) α (C*B) v) ∧
       (Admissible P (Icc a b) α B v →
          v ∈ Holder G.atlas (Icc a b) 2 α ∧
          holderNorm G.atlas (Icc a b) 2 α v ≤ ENNReal.ofReal (C*B))) := by
  have hx (j : Fin P.count) : ∃ c : ℝ, 0 < c ∧ ∃ W F,
      Laws P j W α F ∧ 1+F+F ≤ c ∧ reverseFactor M F ≤ c := by
    obtain ⟨W,F,h⟩ := laws P j ha ha'
    have hF := h.bar
    have hr := reversePos M hF
    exact ⟨1+F+F + reverseFactor M F, by positivity, W,F,h,
      le_add_of_nonneg_right hr.le,le_add_of_nonneg_left (by positivity)⟩
  obtain ⟨R,hR,hj⟩ := Charts.uniform_finite hx
  obtain ⟨A,hA,loc⟩ := Higher.outer P 2 α T ha ha' hT
  obtain ⟨D,hD,glue⟩ := Higher.inner P 2 α T ha ha' hT
  obtain ⟨L,hL,toJ⟩ := Higher.controlled_to_jets M K 2 α T ha ha' hT
  obtain ⟨S,hS,ofJ⟩ := Higher.jets_to_controlled M K 2 α T ha ha' hT
  refine ⟨R*(L*A) + D*(S*R),by positivity,?_⟩
  intro a b hab ht v B hb
  have hi := uniqueDiffOn_Icc hab
  constructor
  · intro hv hn
    refine ⟨by positivity,?_⟩
    intro j
    obtain ⟨c,hc,W,F,h,hf,_⟩ := hj j
    have hsmall (u) :
        Jets M (U P j) (Icc a b) 2 α (L*(A*B)) (rawComponents P v j u) := by
      have hloc := loc a b hab ht v hv B hb hn j u
      have htj := toJ _ _ a b (A*B) hab ht (by positivity) _ hloc
      exact htj.restrict Metric.isOpen_ball hi (Metric.ball_subset_ball (P.margin j).le)
        Subset.rfl (fun _ _ => rfl)
    apply raiseCov P j (chartToCov P j h ha hi (by positivity) hsmall)
    rw [← mul_assoc L,← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right (hf.trans hc) (by positivity)).trans
        (le_add_of_nonneg_right (by positivity))) hb
  · intro hv
    have hi' (j u) : controlled (M:=M) (U P j) (Icc a b) 2 α (S*(R*B))
        (rawComponents P v j u) := by
      obtain ⟨c,hc,W,F,h,_,hr⟩ := hj j
      exact ofJ _ _ a b _ hab ht (by positivity) _
        ((covToChart P j h hi hb (hv.2 j) u).lower le_rfl
          (mul_le_mul_of_nonneg_right (hr.trans hc) hb))
    obtain ⟨hv0,hv1⟩ := glue a b hab ht v _ (by positivity) hi'
    refine ⟨hv0,hv1.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    rw [← mul_assoc S,← mul_assoc D]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hb

/-- The parabolic norm at spatial order 2 is equivalent to the corresponding
finite-cover norm measured using the metric and bundle connection. The
constant works for every closed subinterval of positive length at most T,
without an initial condition, a prescribed section or a PDE. -/
def connectionEquivalenceStatement : Prop :=
  ∀ {M : Manifold} {K : Type} [RCLike K] {E : SmoothBundle M K} (G : Background E),
    Nonempty (SchauderCover G) ∧
    ∀ (P : SchauderCover G) (α T : ℝ), 0 < α → α < 1 → 0 < T →
    ∃ C : ℝ, 0 < C ∧ ∀ a b : ℝ, a < b → b-a ≤ T →
    ∀ v : Path E,
      (v ∈ Holder G.atlas (Icc a b) 2 α ↔ connectionNorm P (Icc a b) α v < ⊤) ∧
      (v ∈ Holder G.atlas (Icc a b) 2 α →
        (ENNReal.ofReal C)⁻¹ * holderNorm G.atlas (Icc a b) 2 α v ≤ connectionNorm P (Icc a b) α v ∧
        connectionNorm P (Icc a b) α v ≤ ENNReal.ofReal C * holderNorm G.atlas (Icc a b) 2 α v)

theorem connectionEquivalence : connectionEquivalenceStatement := by
  intro M K _ E G
  refine ⟨exists_schauderCover G,?_⟩
  intro P α T ha ha' ht
  obtain ⟨C,hC,h⟩ := compareBounds P ha ha' ht
  refine ⟨C,hC,?_⟩
  intro a b hab hT v
  let I := Icc a b
  let N := holderNorm G.atlas I 2 α v
  have fst (hv : v ∈ Holder G.atlas I 2 α) : connectionNorm P I α v ≤ ENNReal.ofReal C * N := by
    have hn : N < ⊤ := hv.2.2.2.1
    have hreg := (h a b hab hT v N.toReal ENNReal.toReal_nonneg).1 hv
      (ENNReal.ofReal_toReal hn.ne).ge
    have val := iInf_le (fun c : {b : ℝ // Admissible P I α b v} => ENNReal.ofReal c.val)
      ⟨C*N.toReal,hreg⟩
    change connectionNorm P I α v ≤ ENNReal.ofReal (C*N.toReal) at val
    rwa [ENNReal.ofReal_mul hC.le,ENNReal.ofReal_toReal hn.ne] at val
  have snd : (ENNReal.ofReal C)⁻¹ * N ≤ connectionNorm P I α v := by
    apply le_iInf
    intro c
    rw [ENNReal.inv_mul_le_iff (ENNReal.ofReal_pos.mpr hC).ne' ENNReal.ofReal_ne_top,
        ← ENNReal.ofReal_mul hC.le]
    exact ((h a b hab hT v c.val c.property.1).2 c.property).2
  refine ⟨⟨?_,?_⟩, fun hv => ⟨snd,fst hv⟩⟩
  · intro hv
    exact (fst hv).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hv.2.2.2.1)
  · intro hfin
    by_contra hbad
    apply hfin.not_ge
    apply le_iInf
    intro c
    exact (hbad ((h a b hab hT v c.val c.property.1).2 c.property).1).elim

end IndexGeometry.GEO12.Localization.ConnectionComparison
