import MathGenome.Internal.LinearPDE.P201.Elliptic.StrongMaximum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.GraphPeak
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SheetFrameCompactness
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SheetTransversality
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SheetPlaneSelection
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.SheetExtraction

noncomputable section
open Metric Filter TopologicalSpace Set
open scoped Manifold ContDiff Topology
namespace IndexGeometry.GEO12.SheetExtraction
open Geometry GraphPeak

variable {N : Manifold} {h : RiemannianMetric N} {s : ℕ → Sheet h}
  {U : Set N} {x : N}

theorem LocalSheets.reindex (H : LocalSheets s U x) {t : ℕ → Sheet h}
    {φ : ℕ → ℕ} (hp : Tendsto φ atTop atTop) (he : s ∘ φ =ᶠ[atTop] t) :
    LocalSheets t U x := by
  obtain ⟨e,r,a,m,v,u,hr,ha,sub,inside,hx,f,b,eqn,lim,ord⟩ := H
  refine ⟨e,r,a,m,fun i => v i ∘ φ,u,hr,ha,sub,inside,hx,f,b,?_,?_,ord⟩
  · filter_upwards [hp.eventually eqn,he] with n hn en
    rw [← en]
    exact hn
  intro i
  refine ⟨?_,(lim i).2⟩
  intro k K hc hs V hV
  exact hp.eventually ((lim i).1 k K hc hs V hV)

theorem LocalSheets.neighborhood (H : LocalSheets s U x) :
    ∃ W : Set N, x ∈ W ∧ IsOpen W ∧ ∀ y ∈ W, LocalSheets s U y := by
  obtain ⟨e,r,a,m,v,u,hr,ha,sub,inside,hx,rest⟩ := H
  exact ⟨_,hx,e.isOpen_image_of_subset_source (isOpen_ball.prod isOpen_Ioo) sub,
    fun _ hy => ⟨e,r,a,m,v,u,hr,ha,sub,inside,hy,rest⟩⟩

/-- Decide each predicate by refinement. A negative decision excludes it
even on further subsequences of the diagonal. -/
theorem diagonal_decisions (P : ℕ → (ℕ → ℕ) → Prop)
    (stable : ∀ i σ τ, StrictMono σ → StrictMono τ →
      (∀ᶠ n in atTop, τ n ∈ range σ) → P i σ → P i τ) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ i φ, StrictMono φ → P i (σ ∘ φ) → P i σ := by
  classical
  let S := {σ : ℕ → ℕ // StrictMono σ}
  have step (i : ℕ) (a : S) : ∃ b : S, range b.val ⊆ range a.val ∧
      ((∃ t : S, (∀ᶠ n in atTop, t.val n ∈ range a.val) ∧ P i t.val) → P i b.val) := by
    by_cases h : ∃ t : S, (∀ᶠ n in atTop, t.val n ∈ range a.val) ∧ P i t.val
    · obtain ⟨t,ht,hp⟩ := h
      obtain ⟨φ,hφ,hf⟩ := extraction_of_eventually_atTop ht
      exact ⟨⟨t.val ∘ φ,t.property.comp hφ⟩,range_subset_iff.mpr hf,fun _ =>
        stable i _ _ t.property (t.property.comp hφ) (Eventually.of_forall fun n =>
          ⟨φ n,rfl⟩) hp⟩
    exact ⟨a,Subset.rfl,fun H => (h H).elim⟩
  choose nextSeq spec using step
  let a : ℕ → S := fun n => Nat.rec (motive := fun _ => S) ⟨id,strictMono_id⟩ nextSeq n
  have dec : Antitone (fun n => range (a n).val) :=
    antitone_nat_of_succ_le fun n => (spec n (a n)).1
  have freq (n : ℕ) : ∃ᶠ k in atTop, k ∈ range (a n).val := by
    rw [frequently_atTop']
    intro k
    exact ⟨_,lt_of_lt_of_le (Nat.lt_succ_self k) ((a n).property.id_le (k+1)),k+1,rfl⟩
  obtain ⟨σ,hs,member⟩ := extraction_forall_of_frequently freq
  have tail (i : ℕ) : ∀ᶠ n in atTop, σ n ∈ range (a i).val := by
    filter_upwards [eventually_ge_atTop i] with n hn
    exact dec hn (member n)
  refine ⟨σ,hs,?_⟩
  intro i φ hφ hP
  apply stable i _ _ (a (i+1)).property hs (tail (i+1))
  exact (spec i (a i)).2 ⟨⟨σ ∘ φ,hs.comp hφ⟩,hφ.tendsto_atTop.eventually (tail i),hP⟩

theorem global_of_local
    (localStep : ∀ σ : ℕ → ℕ, StrictMono σ → ∀ x ∈ U,
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ LocalSheets (s ∘ σ ∘ φ) U x) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ x ∈ U, LocalSheets (s ∘ σ) U x := by
  obtain ⟨B,hB⟩ := ((countable_countableBasis N).insert ∅).exists_eq_range
    (insert_nonempty _ _)
  let P := fun i (σ : ℕ → ℕ) => ∀ y ∈ B i, LocalSheets (s ∘ σ) U y
  have stable : ∀ i σ τ, StrictMono σ → StrictMono τ →
      (∀ᶠ n in atTop, τ n ∈ range σ) → P i σ → P i τ := by
    intro i σ τ hσ hτ hm hp y hy
    let ψ := Function.invFun σ ∘ τ
    have eq : ∀ᶠ n in atTop, σ (ψ n) = τ n :=
      hm.mono fun _ hn => Function.invFun_eq hn
    have ht : Tendsto ψ atTop atTop := by
      apply Filter.tendsto_atTop.2
      intro k
      filter_upwards [eq,hτ.tendsto_atTop.eventually (eventually_ge_atTop (σ k))] with n en hn
      exact hσ.le_iff_le.mp (en.symm ▸ hn : σ k ≤ σ (ψ n))
    exact (hp y hy).reindex ht (eq.mono fun _ en => congrArg s en)
  obtain ⟨σ,hs,dec⟩ := diagonal_decisions P stable
  refine ⟨σ,hs,?_⟩
  intro x hx
  obtain ⟨φ,hφ,hx'⟩ := localStep σ hs x hx
  obtain ⟨W,hw,ho,all⟩ := hx'.neighborhood
  obtain ⟨V,hV,hxV,hVW⟩ := (isBasis_countableBasis N).exists_subset_of_mem_open hw ho
  obtain ⟨i,rfl⟩ := (show V ∈ range B by rw [← hB]; exact mem_insert_of_mem _ hV)
  exact dec i φ hφ (fun y hy => all y (hVW hy)) x hxV

attribute [local instance] GraphPeak.meas
open MeasureTheory

/-- An open graph patch is determined by one point, since projection
gives the same inverse everywhere the two parametrizations meet. -/
theorem graph_unique {X : Type} [TopologicalSpace X] [T2Space X]
    {r : ℝ} {q p : Plane → X} {π : X → Plane}
    (hq : ContinuousOn q (ball 0 r)) (hp : ContinuousOn p (ball 0 r))
    (op : IsOpen (p '' ball 0 r)) (lq : LeftInvOn π q (ball 0 r))
    (lp : LeftInvOn π p (ball 0 r)) {z : Plane} (hz : z ∈ ball 0 r) (eq : q z = p z) :
    EqOn q p (ball 0 r) := by
  let D := ball (0 : Plane) r
  let A := D ∩ q ⁻¹' (p '' D)
  let B := D ∩ (fun y => (q y,p y)) ⁻¹' (diagonal X)ᶜ
  have same {y} (hy : y ∈ A) : q y = p y := by
    obtain ⟨hy,w,hw,he⟩ := hy
    have hw' : w = y := (lp hw).symm.trans ((congrArg π he).trans (lq hy))
    exact he.symm.trans (congrArg p hw')
  have ha : IsOpen A := hq.isOpen_inter_preimage isOpen_ball op
  have hb : IsOpen B := (hq.prodMk hp).isOpen_inter_preimage isOpen_ball
    isClosed_diagonal.isOpen_compl
  have dis : Disjoint A B := disjoint_left.mpr fun _ h₁ h₂ => h₂.2 (same h₁)
  have sub : D ⊆ A ∪ B := by
    intro y hy
    by_cases e : q y = p y
    · exact Or.inl ⟨hy,y,hy,e.symm⟩
    exact Or.inr ⟨hy,e⟩
  have inc := (convex_ball (0 : Plane) r).isPreconnected.subset_left_of_subset_union
    ha hb dis sub ⟨z,hz,hz,z,hz,eq.symm⟩
  exact fun _ hy => same (inc hy)

theorem graph_order {t : Sheet h} {r : ℝ} {q p : Plane → t.S}
    {u v : Plane → ℝ} {c : N → Space} (hr : 0 < r)
    (hq : ContinuousOn q (ball 0 r)) (hp : ContinuousOn p (ball 0 r))
    (op : IsOpen (p '' ball 0 r))
    (cq : ∀ z ∈ ball 0 r, c (t.f (q z)) = (z,u z))
    (cp : ∀ z ∈ ball 0 r, c (t.f (p z)) = (z,v z))
    (inj : ∀ z ∈ ball 0 r, u z = v z → q z = p z)
    (hu : ContinuousOn u (ball 0 r)) (hv : ContinuousOn v (ball 0 r))
    (lt : u 0 < v 0) : ∀ z ∈ ball 0 r, u z < v z := by
  intro z hz
  by_contra! le
  have h0 : (0 : Plane) ∈ ball 0 r := mem_ball_self hr
  obtain ⟨w,hw,he⟩ := (convex_ball (0 : Plane) r).isPreconnected.intermediate_value₂
    h0 hz hu hv lt.le le
  have same := graph_unique (π := fun y => (c (t.f y)).1) hq hp op
    (fun y hy => congrArg Prod.fst (cq y hy)) (fun y hy => congrArg Prod.fst (cp y hy))
    hw (inj w hw he)
  have e := cq 0 h0
  rw [same h0,cp 0 h0] at e
  exact lt.ne (congrArg Prod.snd e.symm)

theorem count_disks {t : Sheet h} {m : ℕ} (P : ChartPartition t.S)
    (D : Fin m → Set t.S) (ho : ∀ i, IsOpen (D i))
    (hd : Pairwise (Function.onFun Disjoint D)) {B b : ℝ} (hb : 0 < b)
    (cost : ∀ i, ENNReal.ofReal b ≤ area t P (D i))
    (total : area t P univ ≤ ENNReal.ofReal B) :
    (m : ℝ) ≤ max B 0 / b := by
  have : BorelSpace t.S := ⟨rfl⟩
  have hle : ENNReal.ofReal (m * b) ≤ ENNReal.ofReal B := by
    calc
      _ = ∑ _i : Fin m, ENNReal.ofReal b := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
        simp
      _ ≤ ∑ i, area t P (D i) := Finset.sum_le_sum fun i _ => cost i
      _ = area t P (⋃ i, D i) := by
        rw [measure_iUnion hd (fun i => (ho i).measurableSet), tsum_fintype]
      _ ≤ _ := (measure_mono (subset_univ _)).trans total
  apply (le_div_iff₀ hb).mpr
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rwa [ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_ofReal'] at this

open BoundedContinuousFunction

theorem extract_uniform {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (v : ℕ → Plane → F) {r R C L : ℝ} (hr : r < R)
    (diff : ∀ n, ∀ x ∈ ball 0 R, DifferentiableAt ℝ (v n) x)
    (bnd : ∀ n, ∀ x ∈ ball 0 R, ‖v n x‖ ≤ C)
    (db : ∀ n, ∀ x ∈ ball 0 R, ‖fderiv ℝ (v n) x‖ ≤ L) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ u, TendstoUniformlyOn (v ∘ σ) u atTop (ball 0 r) := by
  let K := closedBall (0 : Plane) r
  have sub : K ⊆ ball 0 R := closedBall_subset_ball hr
  have : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hc (n : ℕ) : ContinuousOn (v n) K :=
    fun x hx => (diff n x (sub hx)).continuousAt.continuousWithinAt
  let V : ℕ → K →ᵇ F := fun n => mkOfCompact ⟨_,continuousOn_iff_continuous_domRestrict.mp (hc n)⟩
  have compact : IsCompact (closure (range V)) := by
    apply BoundedContinuousFunction.arzela_ascoli (closedBall 0 C) (isCompact_closedBall _ _)
    · rintro _ x ⟨n,rfl⟩
      exact mem_closedBall_zero_iff.mpr (bnd n x (sub x.property))
    intro x
    refine Metric.equicontinuousAt_iff.mpr fun ε he => ?_
    have pos : 0 < |L| + 1 := by positivity
    refine ⟨ε / (|L|+1), by positivity, ?_⟩
    rintro y hy ⟨_,n,rfl⟩
    change dist (v n x) (v n y) < ε
    rw [dist_eq_norm]
    have ht := (convex_ball (0 : Plane) R).norm_image_sub_le_of_norm_fderiv_le
      (diff n) (db n) (sub y.property) (sub x.property)
    rw [← dist_eq_norm (a := (x : Plane)), dist_comm (x : Plane)] at ht
    exact ht.trans_lt ((mul_le_mul_of_nonneg_right
      ((le_abs_self L).trans (le_add_of_nonneg_right zero_le_one)) dist_nonneg).trans_lt
        (by rw [mul_comm]; exact (lt_div_iff₀ pos).mp hy))
  obtain ⟨u,_,σ,hs,hu⟩ := compact.tendsto_subseq (x := V) fun n => subset_closure (mem_range_self n)
  classical
  refine ⟨σ,hs,fun x => if hx : x ∈ K then u ⟨x,hx⟩ else 0,Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  intro ε he
  filter_upwards [Metric.tendsto_nhds.mp hu ε he] with n hn
  intro x hx
  have hx' : x ∈ K := ball_subset_closedBall hx
  rw [dite_eq_left hx',dist_comm]
  exact lt_of_le_of_lt (dist_coe_le_dist (f := V (σ n)) (g := u) ⟨x,hx'⟩) hn

theorem reindex_uniform {F : Type} [UniformSpace F] {v : ℕ → Plane → F}
    {u : Plane → F} {D : Set Plane} {σ τ : ℕ → ℕ}
    (hs : StrictMono σ) (ht : StrictMono τ) (hm : ∀ᶠ n in atTop, τ n ∈ range σ)
    (hu : TendstoUniformlyOn (v ∘ σ) u atTop D) :
    TendstoUniformlyOn (v ∘ τ) u atTop D := by
  intro W hw
  obtain ⟨k,hk⟩ := eventually_atTop.1 (hu W hw)
  filter_upwards [hm,ht.tendsto_atTop.eventually (eventually_ge_atTop (σ k))] with n hn hle
  obtain ⟨j,hj⟩ := hn
  rw [Function.comp_apply,← hj]
  exact hk j (hs.le_iff_le.mp (hle.trans_eq hj.symm))

abbrev Jet (k : ℕ) := ContinuousMultilinearMap ℝ (fun _ : Fin k => Plane) ℝ

theorem finite_jet (k : ℕ) : FiniteDimensional ℝ (Jet k) := by
  induction k with
  | zero => exact (continuousMultilinearCurryFin0 ℝ Plane ℝ).symm.toLinearEquiv.finiteDimensional
  | succ k ih =>
    let : FiniteDimensional ℝ (Jet k) := ih
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) => Plane) ℝ).symm.toLinearEquiv.finiteDimensional

theorem extract_jets {v : ℕ → Plane → ℝ} {r R : ℝ} (hr : r < R)
    (smooth : ∀ n, ContDiffOn ℝ ∞ (v n) (ball 0 R))
    (C : ℕ → ℝ) (bnd : ∀ n k, ∀ z ∈ ball 0 R, ‖iteratedFDeriv ℝ k (v n) z‖ ≤ C k) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ k : ℕ, ∃ u : Plane → Jet k,
      TendstoUniformlyOn (fun n => iteratedFDeriv ℝ k (v (σ n))) u atTop (ball 0 r) := by
  let P := fun k (σ : ℕ → ℕ) => ∃ u : Plane → Jet k,
    TendstoUniformlyOn (fun n => iteratedFDeriv ℝ k (v (σ n))) u atTop (ball 0 r)
  obtain ⟨σ,hs,dec⟩ := diagonal_decisions P (by
    rintro k σ τ hs ht hm ⟨u,hu⟩
    exact ⟨u,reindex_uniform (v := fun n => iteratedFDeriv ℝ k (v n)) hs ht hm hu⟩)
  refine ⟨σ,hs,?_⟩
  intro k
  have : FiniteDimensional ℝ (Jet k) := finite_jet k
  obtain ⟨φ,hφ,hp⟩ := extract_uniform (fun n => iteratedFDeriv ℝ k (v (σ n))) (L := C (k+1))
    hr (fun n x hx => ((smooth (σ n)).contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt_iteratedFDeriv
      (by exact_mod_cast (ENat.natCast_lt_top k))) (fun n => bnd (σ n) k) (by
        intro n x hx
        rw [norm_fderiv_iteratedFDeriv]
        exact bnd (σ n) (k+1) x hx)
  exact dec k φ hφ hp

theorem identify_jets {v : ℕ → Plane → ℝ} {r : ℝ}
    (smooth : ∀ n, ContDiffOn ℝ ∞ (v n) (ball 0 r))
    (g : ∀ k : ℕ, Plane → Jet k)
    (lim : ∀ k : ℕ, TendstoUniformlyOn (fun n => iteratedFDeriv ℝ k (v n))
      (g k) atTop (ball 0 r)) :
    ∃ u, ContDiffOn ℝ ∞ u (ball 0 r) ∧ SmoothLimit r v u := by
  let u := (continuousMultilinearCurryFin0 ℝ Plane ℝ) ∘ g 0
  let T := fun k : ℕ => continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) => Plane) ℝ
  have step (k : ℕ) (eq : EqOn (g k) (iteratedFDeriv ℝ k u) (ball 0 r))
      (x : Plane) (hx : x ∈ ball 0 r) :
      HasFDerivAt (iteratedFDeriv ℝ k u) (T k (g (k+1) x)) x := by
    have du : TendstoUniformlyOn (fun n => fderiv ℝ (iteratedFDeriv ℝ k (v n)))
        (T k ∘ g (k+1)) atTop (ball 0 r) := by
      intro W hw
      exact lim (k+1) _ ((T k).isometry.uniformContinuous hw)
    exact hasFDerivAt_of_tendstoUniformlyOn isOpen_ball du (f := fun n => iteratedFDeriv ℝ k (v n))
      (fun n y hy => (((smooth n).contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt_iteratedFDeriv
        (m := k) (by exact_mod_cast ENat.natCast_lt_top k)).hasFDerivAt)
      (fun _ hy => ((lim k).congr_right eq).tendsto_at hy) hx
  have eq (k : ℕ) : EqOn (g k) (iteratedFDeriv ℝ k u) (ball 0 r) := by
    induction k with
    | zero =>
      intro x _
      rw [iteratedFDeriv_zero_eq_comp]
      exact ((continuousMultilinearCurryFin0 ℝ Plane ℝ).symm_apply_apply _).symm
    | succ k ih =>
      intro x hx
      apply (T k).injective
      exact (step k ih x hx).fderiv.symm
  have diff (k : ℕ) : DifferentiableOn ℝ (iteratedFDerivWithin ℝ k u (ball 0 r)) (ball 0 r) :=
    DifferentiableOn.congr (f := iteratedFDeriv ℝ k u)
      (fun x hx => (step k (eq k) x hx).differentiableAt.differentiableWithinAt)
      (iteratedFDerivWithin_of_isOpen k isOpen_ball)
  refine ⟨u,?_,fun k _ _ hs => ((lim k).congr_right (eq k)).mono hs⟩
  exact (contDiffOn_iff_continuousOn_differentiableOn isOpen_ball.uniqueDiffOn).mpr
    ⟨fun k _ => (diff k).continuousOn,fun k _ => diff k⟩

theorem extract_smooth {v : ℕ → Plane → ℝ} {r R : ℝ} (hr : r < R)
    (smooth : ∀ n, ContDiffOn ℝ ∞ (v n) (ball 0 R))
    (C : ℕ → ℝ) (bnd : ∀ n k, ∀ z ∈ ball 0 R, ‖iteratedFDeriv ℝ k (v n) z‖ ≤ C k) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ u, ContDiffOn ℝ ∞ u (ball 0 r) ∧ SmoothLimit r (v ∘ σ) u := by
  obtain ⟨σ,hs,hg⟩ := extract_jets hr smooth C bnd
  choose g lim using hg
  exact ⟨σ,hs,identify_jets (v := v ∘ σ)
    (fun n => (smooth (σ n)).mono (ball_subset_ball hr.le)) g lim⟩

theorem extract_family {m : ℕ} {v : Fin m → ℕ → Plane → ℝ} {r R : ℝ} (hr : r < R)
    (smooth : ∀ i n, ContDiffOn ℝ ∞ (v i n) (ball 0 R))
    (C : ℕ → ℝ) (bnd : ∀ i n k, ∀ z ∈ ball 0 R, ‖iteratedFDeriv ℝ k (v i n) z‖ ≤ C k) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ u : Fin m → Plane → ℝ,
      ∀ i, ContDiffOn ℝ ∞ (u i) (ball 0 r) ∧ SmoothLimit r (v i ∘ σ) (u i) := by
  let P := fun k (σ : ℕ → ℕ) => ∀ i : Fin m, i.val = k →
    ∃ u, ContDiffOn ℝ ∞ u (ball 0 r) ∧ SmoothLimit r (v i ∘ σ) u
  obtain ⟨σ,hs,dec⟩ := diagonal_decisions P (by
    intro k σ τ hs ht hm hP i hi
    obtain ⟨u,hu,lim⟩ := hP i hi
    refine ⟨u,hu,?_⟩
    intro j K hc hk
    exact reindex_uniform (v := fun n => iteratedFDeriv ℝ j (v i n)) hs ht hm
      (lim j K hc hk))
  have one (i : Fin m) : ∃ u, ContDiffOn ℝ ∞ u (ball 0 r) ∧ SmoothLimit r (v i ∘ σ) u := by
    obtain ⟨φ,hφ,H⟩ := extract_smooth (v := v i ∘ σ) hr (fun n => smooth i (σ n)) C
      (fun n => bnd i (σ n))
    apply dec i.val φ hφ _ i rfl
    intro j hj
    rw [Fin.ext hj]
    exact H
  choose u hu using one
  exact ⟨σ,hs,u,hu⟩

theorem SmoothLimit.pointwise {v : ℕ → Plane → ℝ} {u : Plane → ℝ} {r : ℝ}
    (lim : SmoothLimit r v u) {z : Plane} (hz : z ∈ ball 0 r) :
    Tendsto (fun n => v n z) atTop (𝓝 (u z)) := by
  have h0 := (lim 0 {z} isCompact_singleton (singleton_subset_iff.mpr hz)).tendsto_at
    (mem_singleton z)
  simpa only [iteratedFDeriv_zero_eq_comp,Function.comp_def,LinearIsometryEquiv.apply_symm_apply]
    using ((continuousMultilinearCurryFin0 ℝ Plane ℝ).continuous.tendsto _).comp h0

theorem tangent_at_contact {u w : Plane → ℝ} {r : ℝ}
    (hu : ContDiffOn ℝ ∞ u (ball 0 r)) (hw : ContDiffOn ℝ ∞ w (ball 0 r))
    (ord : ∀ y ∈ ball 0 r, u y ≤ w y) {z : Plane} (hz : z ∈ ball 0 r) (he : u z = w z) :
    fderiv ℝ u z = fderiv ℝ w z := by
  have hm : IsLocalMin (w - u) z := by
    filter_upwards [isOpen_ball.eventually_mem hz] with y hy
    simp only [Pi.sub_apply, he, sub_self, sub_nonneg]
    exact ord y hy
  have hd := hm.fderiv_eq_zero
  rw [fderiv_sub ((hw.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt (by simp))
    ((hu.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt (by simp)), sub_eq_zero] at hd
  exact hd.symm

structure Box (N : Manifold) where
  e : OpenPartialHomeomorph Space N
  R : ℝ
  a : ℝ
  d : ℝ
  hR : 0 < R
  ha : 0 < a
  gap : d < a
  sub : cylinder R a ⊆ e.source
  forward : ContMDiffOn 𝓘(ℝ, Space) N.model ∞ e (cylinder R a)
  backward : ContMDiffOn N.model 𝓘(ℝ, Space) ∞ e.symm (e '' cylinder R a)

structure Disks (t : Sheet h) (B : Box N) (C : ℕ → ℝ) (b : ℝ) (m : ℕ)
    (v : Fin m → Plane → ℝ) : Prop where
  smooth : ∀ i, ContDiffOn ℝ ∞ (v i) (ball 0 B.R)
  bounds : ∀ i k, ∀ z ∈ ball 0 B.R, ‖iteratedFDeriv ℝ k (v i) z‖ ≤ C k
  height : ∀ i, ∀ z ∈ ball 0 B.R, v i z ∈ Icc (-B.d) B.d
  order : StrictMono (fun i => v i 0)
  param : ∃ q : Fin m → Plane → t.S, ∀ i, ContinuousOn (q i) (ball 0 B.R) ∧
    IsOpen (q i '' ball 0 B.R) ∧
    (∀ z ∈ ball 0 B.R, t.f (q i z) = B.e (z,v i z)) ∧
    ∀ P, ENNReal.ofReal b ≤ area t P (q i '' ball 0 B.R)
  cover : ∀ z ∈ ball 0 (B.R/2), ∀ y ∈ Ioo (-B.a) B.a,
    B.e (z,y) ∈ range t.f → ∃ i, v i z = y

variable {t : Sheet h} {B : Box N} {C : ℕ → ℝ} {b : ℝ} {m : ℕ} {v : Fin m → Plane → ℝ}

theorem Box.interior (B : Box N) {y : ℝ} (hy : y ∈ Icc (-B.d) B.d) :
    y ∈ Ioo (-B.a) B.a := ⟨(neg_lt_neg B.gap).trans_le hy.1,hy.2.trans_lt B.gap⟩

theorem Disks.ordered_count (D : Disks t B C b m v) (hb : 0 < b)
    {M : ℝ} (P : ChartPartition t.S) (total : area t P univ ≤ ENNReal.ofReal M) :
    (∀ z ∈ ball 0 B.R, StrictMono (fun i => v i z)) ∧ (m : ℝ) ≤ max M 0 / b := by
  obtain ⟨q,hq⟩ := D.param
  have coord (i) (z) (hz : z ∈ ball 0 B.R) : B.e.symm (t.f (q i z)) = (z,v i z) := by
    rw [(hq i).2.2.1 z hz]
    exact B.e.left_inv (B.sub ⟨hz,B.interior (D.height i z hz)⟩)
  have ord : ∀ z ∈ ball 0 B.R, StrictMono (fun i => v i z) := by
    intro z hz i j hij
    apply graph_order B.hR (hq i).1 (hq j).1 (hq j).2.1 (coord i) (coord j) _
      (D.smooth i).continuousOn (D.smooth j).continuousOn (D.order hij) z hz
    intro y hy e
    apply t.embedded.2.injective
    rw [(hq i).2.2.1 y hy,(hq j).2.2.1 y hy,e]
  refine ⟨ord,count_disks P (fun i => q i '' ball 0 B.R) (fun i => (hq i).2.1)
    ?_ hb (fun i => (hq i).2.2.2 P) total⟩
  intro i j hij
  apply disjoint_left.mpr
  rintro _ ⟨z,hz,rfl⟩ ⟨y,hy,eq⟩
  have e := coord j y hy
  rw [eq,coord i z hz] at e
  obtain rfl : z = y := congrArg Prod.fst e
  exact hij ((ord _ hz).injective (congrArg Prod.snd e))

theorem stabilize_count (areaBound : BoundedArea s) (hb : 0 < b)
    (many : ∃ᶠ n in atTop, ∃ m v, Disks (s n) B C b m v) :
    ∃ (φ : ℕ → ℕ) (m : ℕ) (v : ℕ → Fin m → Plane → ℝ), StrictMono φ ∧
      ∀ n, Disks (s (φ n)) B C b m (v n) ∧
        ∀ z ∈ ball 0 B.R, StrictMono (fun i => v n i z) := by
  obtain ⟨M,hM⟩ := areaBound
  obtain ⟨k,hk⟩ := exists_nat_gt (max M 0 / b)
  have freq : ∃ᶠ n in atTop, ∃ m ∈ Iic k, ∃ v, Disks (s n) B C b m v ∧
      ∀ z ∈ ball 0 B.R, StrictMono (fun i => v i z) := by
    apply many.mono
    rintro n ⟨m,v,D⟩
    obtain ⟨P,hP⟩ := hM n
    obtain ⟨ord,le⟩ := D.ordered_count hb P hP
    exact ⟨m,Nat.cast_le.mp (le.trans hk.le),v,D,ord⟩
  obtain ⟨m,_,hf⟩ := (finite_Iic k).frequently_exists.mp freq
  obtain ⟨φ,hφ,hv⟩ := extraction_of_frequently_atTop hf
  choose v hv using hv
  exact ⟨φ,m,v,hφ,hv⟩

def FixedCoordinates (s : ℕ → Sheet h) (U : Set N) (x : N) : Prop :=
  ∃ (B : Box N) (C : ℕ → ℝ) (b : ℝ), 0 < b ∧
    B.e '' cylinder (B.R/2) B.a ⊆ U ∧ x ∈ B.e '' cylinder (B.R/2) B.a ∧
    ∃ᶠ n in atTop, ∃ m v, Disks (s n) B C b m v

def MinimalLimit (h : RiemannianMetric N) : Prop :=
  ∀ (B : Box N) (s : ℕ → Sheet h) (v : ℕ → Plane → ℝ) (u : Plane → ℝ),
    (∀ n, ContDiffOn ℝ ∞ (v n) (ball 0 (B.R/2))) →
    (∀ n, ∀ z ∈ ball 0 (B.R/2), v n z ∈ Ioo (-B.a) B.a ∧
      ∃ x : (s n).S, (s n).f x = B.e (z,v n z) ∧
        ∀ᶠ y in 𝓝 x, (B.e.symm ((s n).f y)).2 = v n (B.e.symm ((s n).f y)).1) →
    ContDiffOn ℝ ∞ u (ball 0 (B.R/2)) → SmoothLimit (B.R/2) v u →
    ∀ z ∈ ball 0 (B.R/2), u z ∈ Ioo (-B.a) B.a → MinimalGraph h B.e u z

def Contact (h : RiemannianMetric N) : Prop :=
  ∀ (B : Box N) (u w : Plane → ℝ),
    ContDiffOn ℝ ∞ u (ball 0 (B.R/2)) → ContDiffOn ℝ ∞ w (ball 0 (B.R/2)) →
    (∀ z ∈ ball 0 (B.R/2), u z ∈ Ioo (-B.a) B.a ∧ MinimalGraph h B.e u z) →
    (∀ z ∈ ball 0 (B.R/2), w z ∈ Ioo (-B.a) B.a ∧ MinimalGraph h B.e w z) →
    (∀ z ∈ ball 0 (B.R/2), u z ≤ w z) →
    ∀ z ∈ ball 0 (B.R/2), u z = w z → fderiv ℝ u z = fderiv ℝ w z →
      EqOn u w (ball 0 (B.R/2))

theorem Disks.patch_at (D : Disks t B C b m v) (i : Fin m) (z : Plane)
    (hz : z ∈ ball 0 B.R) :
    ∃ x : t.S, t.f x = B.e (z,v i z) ∧
      ∀ᶠ y in 𝓝 x, (B.e.symm (t.f y)).2 = v i (B.e.symm (t.f y)).1 := by
  obtain ⟨q,hq⟩ := D.param
  refine ⟨q i z,(hq i).2.2.1 z hz,?_⟩
  filter_upwards [(hq i).2.1.eventually_mem (mem_image_of_mem (q i) hz)] with y hy
  obtain ⟨w,hw,rfl⟩ := hy
  have hs : (w,v i w) ∈ B.e.source := B.sub ⟨hw,B.interior (D.height i w hw)⟩
  rw [(hq i).2.2.1 w hw,B.e.left_inv hs]

theorem local_of_disks (ha : BoundedArea s) (fixed : FixedCoordinates s U x)
    (minimal : MinimalLimit h) (contact : Contact h) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ LocalSheets (s ∘ σ) U x := by
  obtain ⟨B,C,b,hb,sub,hx,many⟩ := fixed
  obtain ⟨φ,m,v,hφ,H⟩ := stabilize_count ha hb many
  have hr := half_lt_self B.hR
  have inc : ball (0 : Plane) (B.R/2) ⊆ ball 0 B.R := ball_subset_ball hr.le
  have inc' : cylinder (B.R/2) B.a ⊆ cylinder B.R B.a := prod_mono inc Subset.rfl
  obtain ⟨ψ,hψ,u,lim⟩ := extract_family (v := fun i n => v n i) hr
    (fun i n => (H n).1.smooth i) C (fun i n => (H n).1.bounds i)
  let V := fun i n => v (ψ n) i
  have cv (i) : SmoothLimit (B.R/2) (V i) (u i) := (lim i).2
  have height (i n z) (hz : z ∈ ball 0 (B.R/2)) : V i n z ∈ Ioo (-B.a) B.a :=
    B.interior ((H (ψ n)).1.height i z (inc hz))
  have mem (i n z) (hz : z ∈ ball 0 (B.R/2)) :
      B.e (z,V i n z) ∈ range (s (φ (ψ n))).f := by
    obtain ⟨q,hq⟩ := (H (ψ n)).1.param
    exact ⟨q i z,(hq i).2.2.1 z (inc hz)⟩
  have good (i) (z) (hz : z ∈ ball 0 (B.R/2)) :
      u i z ∈ Ioo (-B.a) B.a ∧ MinimalGraph h B.e (u i) z := by
    have hi : u i z ∈ Ioo (-B.a) B.a :=
      B.interior (isClosed_Icc.mem_of_tendsto ((cv i).pointwise hz)
        (Eventually.of_forall fun n => (H (ψ n)).1.height i z (inc hz)))
    exact ⟨hi,minimal B (s ∘ φ ∘ ψ) (V i) (u i)
      (fun n => ((H (ψ n)).1.smooth i).mono inc)
      (fun n y hy => ⟨height i n y hy,(H (ψ n)).1.patch_at i y (inc hy)⟩) (lim i).1 (cv i) z hz hi⟩
  refine ⟨φ ∘ ψ,hφ.comp hψ,B.e,B.R/2,B.a,m,V,u,half_pos B.hR,B.ha,inc'.trans B.sub,
    sub,hx,B.forward.mono inc',B.backward.mono (image_mono inc'),?_,
    fun i => ⟨cv i,(lim i).1,good i⟩,?_⟩
  · refine Eventually.of_forall fun n =>
      ⟨fun i => ((H (ψ n)).1.smooth i).mono inc,?_⟩
    intro z hz
    refine ⟨(H (ψ n)).2 z (inc hz),fun i => height i n z hz,?_⟩
    intro y hy
    refine ⟨(H (ψ n)).1.cover z hz y hy,?_⟩
    rintro ⟨i,rfl⟩
    exact mem i n z hz
  intro i j hij
  have ord (z) (hz : z ∈ ball 0 (B.R/2)) : u i z ≤ u j z :=
    le_of_tendsto_of_tendsto ((cv i).pointwise hz) ((cv j).pointwise hz)
      (Eventually.of_forall fun n => ((H (ψ n)).2 z (inc hz) hij).le)
  by_cases eq : ∃ z ∈ ball 0 (B.R/2), u i z = u j z
  · obtain ⟨z,hz,e⟩ := eq
    exact Or.inl (contact B _ _ (lim i).1 (lim j).1 (good i) (good j) ord z hz e
      (tangent_at_contact (lim i).1 (lim j).1 ord hz e))
  exact Or.inr fun z hz => (ord z hz).lt_of_ne fun e => eq ⟨z,hz,e⟩

theorem extraction_of_local_geometry
    (boxes : ∀ (N : Manifold), N.dim = 3 → Closed N → ∀ (h : RiemannianMetric N)
      (s : ℕ → Sheet h) (U : Set N), IsOpen U → BoundedArea s → LocalBounds s U →
      ∀ x ∈ U, FixedCoordinates s U x)
    (minimal : ∀ (N : Manifold), N.dim = 3 → Closed N → ∀ h : RiemannianMetric N, MinimalLimit h)
    (contact : ∀ (N : Manifold), N.dim = 3 → Closed N → ∀ h : RiemannianMetric N, Contact h) :
    extraction := by
  intro N dim closed h s U ho ha hk
  apply global_of_local
  intro σ hs x hx
  have area' : BoundedArea (s ∘ σ) := by
    obtain ⟨M,hM⟩ := ha
    exact ⟨M,fun n => hM (σ n)⟩
  have curv' : LocalBounds (s ∘ σ) U := by
    intro y hy
    obtain ⟨r,K,hr,bd⟩ := hk y hy
    exact ⟨r,K,hr,hs.tendsto_atTop.eventually bd⟩
  exact local_of_disks area' (boxes N dim closed h _ U ho area' curv' x hx)
    (minimal N dim closed h) (contact N dim closed h)

theorem local_graphs (dim : N.dim = 3) (closed : Closed N)
    (bound : LocalBounds s U) (hx : x ∈ U) :
    ∃ (R δ b : ℝ) (C : ℕ → ℝ), 0 < R ∧ 0 < δ ∧ 0 < b ∧
      ∀ᶠ n in atTop, ∀ p ∈ portion (s n) x R, Graph (s n) p 1 R δ b C := by
  obtain ⟨r,K,hr,hk⟩ := bound x hx
  obtain ⟨δ,b,C,hδ,hb,H⟩ := Support.graphs N dim closed h (r/2) (max K 1)
    (half_pos hr) (lt_of_lt_of_le one_pos (le_max_right _ _))
  refine ⟨r/2,δ,b,C,half_pos hr,hδ,hb,?_⟩
  filter_upwards [hk] with n hn
  intro p hp
  apply H _ _ _ le_rfl
  intro z hz
  rw [mul_one]
  apply le_trans (hn z _) (le_max_left _ _)
  rw [div_one] at hz
  have ht := (triangle h x ((s n).f p) ((s n).f z)).trans_lt
    (ENNReal.add_lt_add (show distance h x ((s n).f p) < ENNReal.ofReal (r/2) from hp)
      (show distance h ((s n).f p) ((s n).f z) < ENNReal.ofReal (r/2) from hz))
  rw [← ENNReal.ofReal_add (half_pos hr).le (half_pos hr).le,add_halves] at ht
  exact ht

structure Disk (t : Sheet h) (B : Box N) (C : ℕ → ℝ) (b : ℝ)
    (v : Plane → ℝ) (q : Plane → t.S) : Prop where
  smooth : ContDiffOn ℝ ∞ v (ball 0 B.R)
  bounds : ∀ k, ∀ z ∈ ball 0 B.R, ‖iteratedFDeriv ℝ k v z‖ ≤ C k
  height : ∀ z ∈ ball 0 B.R, v z ∈ Icc (-B.d) B.d
  cont : ContinuousOn q (ball 0 B.R)
  opened : IsOpen (q '' ball 0 B.R)
  graph : ∀ z ∈ ball 0 B.R, t.f (q z) = B.e (z,v z)
  area_lower : ∀ P, ENNReal.ofReal b ≤ area t P (q '' ball 0 B.R)

variable {w u : Plane → ℝ} {p q : Plane → t.S}

theorem Disk.coord (D : Disk t B C b u q) {z} (hz : z ∈ ball 0 B.R) :
    B.e.symm (t.f (q z)) = (z,u z) := by
  rw [D.graph z hz]
  exact B.e.left_inv (B.sub ⟨hz,B.interior (D.height z hz)⟩)

theorem Disk.same (D : Disk t B C b u q) (E : Disk t B C b w p)
    {y z} (hy : y ∈ ball 0 B.R) (hz : z ∈ ball 0 B.R) (eq : q y = p z) :
    EqOn u w (ball 0 B.R) := by
  have e := D.coord hy
  rw [eq,E.coord hz] at e
  obtain rfl : z = y := congrArg Prod.fst e
  have same := graph_unique (π := fun x => (B.e.symm (t.f x)).1) D.cont E.cont E.opened
    (fun _ ha => congrArg Prod.fst (D.coord ha)) (fun _ ha => congrArg Prod.fst (E.coord ha))
    hy eq
  intro x hx
  have c := D.coord hx
  rw [same hx,E.coord hx] at c
  exact congrArg Prod.snd c.symm

def centers (t : Sheet h) (B : Box N) (C : ℕ → ℝ) (b : ℝ) : Set ℝ :=
  {y | ∃ u q, Disk t B C b u q ∧ u 0 = y}

theorem finite_centers (hb : 0 < b) {M : ℝ} (P : ChartPartition t.S)
    (total : area t P univ ≤ ENNReal.ofReal M) : (centers t B C b).Finite := by
  by_contra inf
  obtain ⟨k,hk⟩ := exists_nat_gt (max M 0 / b)
  let f := Set.Infinite.natEmbedding _ inf
  have ex (i : Fin k) : ∃ u q, Disk t B C b u q ∧ u 0 = (f i).val := (f i).property
  choose u q D hu using ex
  apply hk.not_ge
  refine count_disks P (fun i => q i '' ball 0 B.R) (fun i => (D i).opened)
    ?_ hb (fun i => (D i).area_lower P) total
  intro i j hij
  apply disjoint_left.mpr
  rintro _ ⟨y,hy,rfl⟩ ⟨z,hz,he⟩
  have eq := (D i).same (D j) hy hz he.symm (mem_ball_self B.hR)
  rw [hu,hu] at eq
  exact hij (Fin.ext (f.injective (Subtype.ext eq)))

theorem enumerate_disks (hb : 0 < b) {M : ℝ} (P : ChartPartition t.S)
    (total : area t P univ ≤ ENNReal.ofReal M)
    (through : ∀ z ∈ ball 0 (B.R/2), ∀ y ∈ Ioo (-B.a) B.a, B.e (z,y) ∈ range t.f →
      ∃ u q, Disk t B C b u q ∧ u z = y) :
    ∃ m v, Disks t B C b m v := by
  let fin := finite_centers (B := B) (C := C) hb P total
  let f := fin.toFinset.orderEmbOfFin rfl
  have ran : range f = centers t B C b := by
    rw [Finset.range_orderEmbOfFin,Set.Finite.coe_toFinset]
  have ex (i : Fin fin.toFinset.card) : ∃ u q, Disk t B C b u q ∧ u 0 = f i :=
    ran.subset (mem_range_self i)
  choose u q D hu using ex
  refine ⟨_,u,fun i => (D i).smooth,fun i => (D i).bounds,fun i => (D i).height,
    ?_,⟨q,fun i => ⟨(D i).cont,(D i).opened,(D i).graph,(D i).area_lower⟩⟩,?_⟩
  · intro i j hij
    simpa only [hu] using (show f i < f j from f.strictMono hij)
  intro z hz y hy mem
  obtain ⟨w,p,E,ew⟩ := through z hz y hy mem
  have hw : w 0 ∈ centers t B C b := ⟨w,p,E,rfl⟩
  rw [← ran] at hw
  obtain ⟨i,hi⟩ := hw
  have h0 : (0 : Plane) ∈ ball 0 B.R := mem_ball_self B.hR
  have eq : q i 0 = p 0 := by
    apply t.embedded.2.injective
    rw [(D i).graph 0 h0,E.graph 0 h0,hu,hi]
  exact ⟨i,((D i).same E h0 h0 eq (ball_subset_ball (half_lt_self B.hR).le hz)).trans ew⟩

theorem fixed_of_pointwise (ha : BoundedArea s) (hb : 0 < b)
    (sub : B.e '' cylinder (B.R/2) B.a ⊆ U) (hx : x ∈ B.e '' cylinder (B.R/2) B.a)
    (through : ∃ᶠ n in atTop, ∀ z ∈ ball 0 (B.R/2), ∀ y ∈ Ioo (-B.a) B.a,
      B.e (z,y) ∈ range (s n).f → ∃ u q, Disk (s n) B C b u q ∧ u z = y) :
    FixedCoordinates s U x := by
  obtain ⟨M,hM⟩ := ha
  refine ⟨B,C,b,hb,sub,hx,through.mono ?_⟩
  intro n hn
  obtain ⟨P,hP⟩ := hM n
  exact enumerate_disks hb P hP hn

/-- Subset convergence formulated by testing neighborhoods, including the
case of eventually empty sets. In a compact ambient space every open set
containing the closed limit eventually contains the entire approximant. -/
theorem extract_sets {X : Type} [TopologicalSpace X] [SecondCountableTopology X]
    (A : ℕ → Set X) :
    ∃ (σ : ℕ → ℕ) (L : Set X), StrictMono σ ∧ IsClosed L ∧
      (∀ x ∈ L, ∀ V ∈ 𝓝 x, ∀ᶠ n in atTop, (A (σ n) ∩ V).Nonempty) ∧
      (∀ K : Set X, IsCompact K → Disjoint K L → ∀ᶠ n in atTop, Disjoint (A (σ n)) K) := by
  obtain ⟨B,hB⟩ := ((countable_countableBasis X).insert ∅).exists_eq_range (insert_nonempty _ _)
  let P := fun i (σ : ℕ → ℕ) => ∀ᶠ n in atTop, Disjoint (A (σ n)) (B i)
  have stable : ∀ i σ τ, StrictMono σ → StrictMono τ →
      (∀ᶠ n in atTop, τ n ∈ range σ) → P i σ → P i τ := by
    intro i σ τ hs ht hm hp
    obtain ⟨k,hk⟩ := eventually_atTop.mp hp
    filter_upwards [hm,ht.tendsto_atTop.eventually (eventually_ge_atTop (σ k))] with n hn hle
    obtain ⟨j,hj⟩ := hn
    rw [← hj]
    exact hk j (hs.le_iff_le.mp (hle.trans_eq hj.symm))
  obtain ⟨σ,hs,dec⟩ := diagonal_decisions P stable
  let S := {V : Set X | IsOpen V ∧ ∀ᶠ n in atTop, Disjoint (A (σ n)) V}
  refine ⟨σ,(⋃₀ S)ᶜ,hs,(isOpen_sUnion fun _ hv => hv.1).isClosed_compl,?_,?_⟩
  · intro x hx V hv
    obtain ⟨W,hWV,ho,hxW⟩ := mem_nhds_iff.mp hv
    obtain ⟨U,hU,hxU,hUW⟩ := (isBasis_countableBasis X).exists_subset_of_mem_open hxW ho
    obtain ⟨i,rfl⟩ := (show U ∈ range B by rw [← hB]; exact mem_insert_of_mem _ hU)
    by_contra hn
    obtain ⟨φ,hφ,hp⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
    have hi : P i σ := dec i φ hφ (Eventually.of_forall fun n =>
      disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp
        (fun he => hp n (he.mono (inter_subset_inter_right _ (hUW.trans hWV))))))
    exact hx (mem_sUnion.mpr ⟨B i,⟨isOpen_of_mem_countableBasis hU,hi⟩,hxU⟩)
  intro K hc hd
  have sub : K ⊆ ⋃₀ S := fun x hx => by
    by_contra h
    exact disjoint_left.mp hd hx h
  rw [sUnion_eq_biUnion] at sub
  obtain ⟨T,hTS,fin,cov⟩ := hc.elim_finite_subcover_image (b := S) (c := id) (fun _ h => h.1) sub
  filter_upwards [fin.eventually_all.mpr (fun V hV => (hTS hV).2)] with n hn
  apply disjoint_left.mpr
  intro x hx hk
  obtain ⟨V,hV,hxV⟩ := mem_iUnion₂.mp (cov hk)
  exact disjoint_left.mp (hn V hV) hx hxV

end IndexGeometry.GEO12.SheetExtraction

end

noncomputable section
open Metric Filter TopologicalSpace Set
open scoped ContDiff Topology
namespace IndexGeometry.GEO12.SheetExtraction.Comparison
open P201Specs.Elliptic
abbrev E := EuclideanSpace ℝ (Fin 2)
abbrev D := E →L[ℝ] ℝ
abbrev J := (E × ℝ) × D

theorem linearize {A : Set E} {V : Set J} (ho : IsOpen V) (hc : Convex ℝ V)
    {p q : E → J} (hp : ContinuousOn p A) (hq : ContinuousOn q A)
    (mp : MapsTo p A V) (mq : MapsTo q A V)
    {f : J → ℝ} (hf : ContDiffOn ℝ 1 f V) :
    ∃ L : E → J →L[ℝ] ℝ, ContinuousOn L A ∧
      ∀ x ∈ A, L x (q x - p x) = f (q x) - f (p x) := by
  let line := fun x (t : ℝ) => p x + t • (q x - p x)
  let g := fun x t => fderiv ℝ f (line x (projIcc 0 1 zero_le_one t).val)
  have mem (x) (hx : x ∈ A) (t) (ht : t ∈ Icc (0 : ℝ) 1) : line x t ∈ V :=
    hc.add_smul_sub_mem (mp hx) (mq hx) ht
  have cg : Continuous (Function.uncurry (fun x : A => g x)) := by
    have cp := continuousOn_iff_continuous_domRestrict.mp hp
    have cq := continuousOn_iff_continuous_domRestrict.mp hq
    apply (hf.continuousOn_fderiv_of_isOpen ho le_rfl).comp_continuous
      (f := fun y : A × ℝ => line y.1 (projIcc 0 1 zero_le_one y.2).val)
    · exact (cp.comp continuous_fst).add
        ((continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd)).smul
        ((cq.comp continuous_fst).sub (cp.comp continuous_fst)))
    exact fun y => mem _ y.1.property _ (projIcc 0 1 zero_le_one y.2).property
  refine ⟨fun x => ∫ t in (0:ℝ)..1, g x t,continuousOn_iff_continuous_domRestrict.mpr
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' cg _ _),?_⟩
  intro x hx
  have c : Continuous (g x) := cg.comp (continuous_const (y := (⟨x,hx⟩ : A)) |>.prodMk continuous_id)
  rw [ContinuousLinearMap.intervalIntegral_apply (c.intervalIntegrable _ _)]
  have hd (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (f ∘ line x) (g x t (q x - p x)) t := by
    rw [uIcc_of_le zero_le_one] at ht
    simp only [g,projIcc_of_mem _ ht]
    have hline : HasDerivAt (line x) (q x - p x) t := by
      simpa [line] using (((hasDerivAt_id' t).smul_const (q x - p x)).const_add (p x))
    exact ((hf.contDiffAt (ho.mem_nhds (mem x hx t ht))).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t hline
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((c.clm_apply continuous_const).intervalIntegrable _ _)]
  simp [line]

abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ
def jet (u : E → ℝ) (x : E) : J := ((x,u x),fderiv ℝ u x)
def unit : J := ((0,1),0)
def dir (i : Fin 2) : J := ((0,0),EuclideanSpace.proj i)
def drift (L : J →L[ℝ] ℝ) : E := WithLp.toLp 2 (fun i => L (dir i))

theorem decomp (u w : E → ℝ) (x : E) (L : J →L[ℝ] ℝ) :
    L (jet w x - jet u x) =
    (∑ i, drift L i * (firstPartial w i x - firstPartial u i x)) + L unit * (w x - u x) := by
  let p := fderiv ℝ w x - fderiv ℝ u x
  have dec : jet w x - jet u x = (∑ i, p (P201Specs.coordinate 2 i) • dir i) +
      (w x - u x) • unit := by
    apply Prod.ext
    · simp [jet,dir,unit,Prod.smul_mk]
    · apply ContinuousLinearMap.ext
      intro z
      have h : ∑ i, z i • P201Specs.coordinate 2 i = z :=
        (EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr z
      change p z = _
      conv_lhs => rw [← h]
      simp [dir,unit,mul_comm]
  rw [dec,map_add,map_sum,map_smul]
  simp only [drift,firstPartial,p,map_smul,smul_eq_mul,WithLp.ofLp_toLp,
    sub_apply,mul_comm]

theorem uniform_lower {K : Set E} (hk : IsCompact K) {a : E → Mat}
    (ha : ∀ i j, ContinuousOn (fun x => a x i j) K)
    (hp : ∀ x ∈ K, ∀ ξ : E, ξ ≠ 0 → 0 < ∑ i, ∑ j, a x i j * ξ i * ξ j) :
    ∃ l : ℝ, 0 < l ∧ ∀ x ∈ K, ∀ ξ : E, l * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j := by
  let q := fun p : E × E => ∑ i, ∑ j, a p.1 i j * p.2 i * p.2 j
  have hq : ContinuousOn q (K ×ˢ sphere 0 1) := by
    apply continuousOn_finsetSum
    intro i _
    apply continuousOn_finsetSum
    intro j _
    have h (i : Fin 2) : Continuous (fun p : E × E => p.2 i) :=
      (EuclideanSpace.proj i).continuous.comp continuous_snd
    exact (((ha i j).comp continuous_fst.continuousOn (fun _ hy => hy.1)).mul
      (h i).continuousOn).mul (h j).continuousOn
  obtain ⟨l,hl,h⟩ := (hk.prod (isCompact_sphere (0 : E) 1)).exists_forall_le' hq
    (a := 0) (fun p h => hp _ h.1 p.2 (by
      have ht := mem_sphere_zero_iff_norm.mp h.2
      exact norm_ne_zero_iff.mp (ht.trans_ne one_ne_zero)))
  refine ⟨l,hl,?_⟩
  intro x hx ξ
  by_cases he : ξ = 0
  · simp [he]
  have hn := norm_ne_zero_iff.mpr he
  have hξ : ‖ξ‖⁻¹ • ξ ∈ sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),
      inv_mul_cancel₀ hn]
  refine (mul_le_mul_of_nonneg_right (h (x,_) ⟨hx,hξ⟩) (sq_nonneg _)).trans_eq ?_
  simp only [q,Finset.sum_mul,PiLp.smul_apply,smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by field_simp

def Solves (a : Fin 2 → Fin 2 → J → ℝ) (f : J → ℝ) (u : E → ℝ) (x : E) :=
  ∑ i, ∑ j, a i j (jet u x) * secondPartial u i j x = f (jet u x)

variable {V : Set J} {a : Fin 2 → Fin 2 → J → ℝ} {f : J → ℝ}
  {r : ℝ} {u w : E → ℝ}

theorem continuous_jet (hu : ContDiffOn ℝ 2 u (ball 0 r)) :
    ContinuousOn (jet u) (ball 0 r) :=
  (continuousOn_id.prodMk hu.continuousOn).prodMk
    (hu.continuousOn_fderiv_of_isOpen isOpen_ball (by norm_num))

theorem difference (ho : IsOpen V) (hc : Convex ℝ V)
    (ha : ∀ i j, ContDiffOn ℝ 1 (a i j) V) (hf : ContDiffOn ℝ 1 f V)
    (hu : ContDiffOn ℝ 2 u (ball 0 r)) (hw : ContDiffOn ℝ 2 w (ball 0 r))
    (mu : MapsTo (jet u) (ball 0 r) V) (mw : MapsTo (jet w) (ball 0 r) V)
    (eu : ∀ x ∈ ball 0 r, Solves a f u x) (ew : ∀ x ∈ ball 0 r, Solves a f w x) :
    ∃ (b : E → E) (c : E → ℝ), ContinuousOn b (ball 0 r) ∧ ContinuousOn c (ball 0 r) ∧
      ∀ x ∈ ball 0 r, nondivergenceOperator
        (fun y => Matrix.of fun i j => a i j (jet w y)) b c (w-u) x = 0 := by
  let Ω : P201Specs.Domain 2 := ⟨ball 0 r,isOpen_ball⟩
  have lin := @linearize (ball 0 r) V ho hc (jet u) (jet w) (continuous_jet hu) (continuous_jet hw) mu mw
  choose A hA hAeq using fun i j => lin (ha i j)
  obtain ⟨F,hF,hFeq⟩ := lin hf
  let L := fun x => (∑ i, ∑ j, secondPartial u i j x • A i j x) - F x
  have hL (v : J) : ContinuousOn (fun x => L x v) (ball 0 r) := by
    simp only [L,sub_apply,sum_apply,smul_apply]
    apply ContinuousOn.sub _ (hF.clm_apply continuousOn_const)
    apply continuousOn_finsetSum
    intro i _
    apply continuousOn_finsetSum
    intro j _
    have h := P201.Elliptic.firstPartial_contDiffOn (Ω := Ω) hu j
    exact ((h.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl).clm_apply
      (continuousOn_const (c := P201Specs.coordinate 2 i))).smul ((hA i j).clm_apply continuousOn_const)
  refine ⟨fun x => drift (L x),fun x => L x unit,?_, hL unit,?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
      continuousOn_iff_continuous_domRestrict.mp (hL (dir i)))
  intro x hx
  have h1 (i) : firstPartial (w-u) i x = firstPartial w i x - firstPartial u i x := by
    simpa [Pi.sub_def] using P201.Elliptic.firstPartial_mul_sub (Ω := Ω) hw hu 1 i hx
  have h2 (i j) : secondPartial (w-u) i j x =
      secondPartial w i j x - secondPartial u i j x := by
    simpa [Pi.sub_def] using P201.Elliptic.secondPartial_mul_sub (Ω := Ω) hw hu 1 i j hx
  simp only [nondivergenceOperator,Matrix.of_apply,h1,h2,Pi.sub_apply,add_assoc]
  rw [← decomp u w x (L x)]
  have eq : L x (jet w x - jet u x) =
      (∑ i, ∑ j, secondPartial u i j x * (a i j (jet w x) - a i j (jet u x))) -
        (f (jet w x) - f (jet u x)) := by
    simp [L, hAeq _ _ x hx, hFeq x hx]
  rw [eq,← show _ = f (jet w x) from ew x hx,← show _ = f (jet u x) from eu x hx]
  simp only [mul_sub,sub_mul,Finset.sum_sub_distrib,mul_comm (secondPartial u _ _ x)]
  ring

theorem compare (ho : IsOpen V) (hc : Convex ℝ V)
    (ha : ∀ i j, ContDiffOn ℝ 1 (a i j) V) (hf : ContDiffOn ℝ 1 f V)
    (sym : ∀ p ∈ V, ∀ i j, a i j p = a j i p)
    (pos : ∀ p ∈ V, ∀ ξ : E, ξ ≠ 0 → 0 < ∑ i, ∑ j, a i j p * ξ i * ξ j)
    (hu : ContDiffOn ℝ 2 u (ball 0 r)) (hw : ContDiffOn ℝ 2 w (ball 0 r))
    (mu : MapsTo (jet u) (ball 0 r) V) (mw : MapsTo (jet w) (ball 0 r) V)
    (eu : ∀ x ∈ ball 0 r, Solves a f u x) (ew : ∀ x ∈ ball 0 r, Solves a f w x)
    (ord : ∀ x ∈ ball 0 r, u x ≤ w x)
    {x : E} (hx : x ∈ ball 0 r) (he : u x = w x) : EqOn u w (ball 0 r) := by
  obtain ⟨b,c,hb,hc',eq⟩ := difference ho hc ha hf hu hw mu mw eu ew
  let A : E → Mat := fun y => Matrix.of fun i j => a i j (jet w y)
  have cA (i j) : ContinuousOn (fun x => A x i j) (ball 0 r) :=
    (ha i j).continuousOn.comp (continuous_jet hw) mw
  intro y hy
  obtain ⟨R,hR,hr⟩ := exists_between (max_lt (mem_ball.mp hx) (mem_ball.mp hy))
  let Ω : P201Specs.Domain 2 := ⟨ball 0 R,isOpen_ball⟩
  have hx' : x ∈ (Ω : Set E) := (le_max_left _ _).trans_lt hR
  have hy' : y ∈ (Ω : Set E) := (le_max_right _ _).trans_lt hR
  have sub : closedBall (0 : E) R ⊆ ball 0 r := closedBall_subset_ball hr
  have inc : (Ω : Set E) ⊆ ball 0 r := ball_subset_ball hr.le
  have bound := uniform_lower (a := A) (isCompact_closedBall 0 R)
    (fun i j => (cA i j).mono sub) (fun z hz => pos _ (mw (sub hz)))
  let c' := fun z => min (c z) 0
  have co : EllipticCoefficients Ω A b c' := by
    refine ⟨?_,hb.mono inc, (hc'.inf continuousOn_const).mono inc,
      fun z hz => sym _ (mw (inc hz)),?_⟩
    · apply continuousOn_iff_continuous_domRestrict.mpr
      exact continuous_matrix fun i j => continuousOn_iff_continuous_domRestrict.mp
        ((cA i j).mono inc)
    obtain ⟨l,hl,h⟩ := bound
    exact ⟨l,hl,fun z hz => h z (ball_subset_closedBall hz)⟩
  have nn (z) (hz : z ∈ (Ω : Set E)) : 0 ≤ (w-u) z := sub_nonneg.mpr (ord _ (inc hz))
  have le (z) (hz : z ∈ (Ω : Set E)) : nondivergenceOperator A b c' (w-u) z ≤ 0 := by
    apply le_trans _ (eq z (inc hz)).le
    exact add_le_add_right (mul_le_mul_of_nonneg_right (min_le_left _ _) (nn z hz)) _
  have e := P201.Elliptic.strongMinimum (by decide : 1 ≤ 2)
    (convex_ball (0 : E) R).isPreconnected co (fun _ _ => min_le_right _ _)
    ((hw.sub hu).mono inc) le nn ⟨x,hx',sub_eq_zero.mpr he.symm⟩ y hy'
  exact (sub_eq_zero.mp e).symm

theorem limit_solutions {v : ℕ → E → ℝ} {x : E}
    (ho : IsOpen V) (ha : ∀ i j, ContinuousOn (a i j) V) (hf : ContinuousOn f V)
    (mu : jet u x ∈ V)
    (hu : ContDiffAt ℝ ∞ u x) (hv : ∀ n, ContDiffAt ℝ ∞ (v n) x)
    (ev : ∀ n, Solves a f (v n) x)
    (lim : ∀ k : ℕ, Tendsto (fun n => iteratedFDeriv ℝ k (v n) x)
      atTop (𝓝 (iteratedFDeriv ℝ k u x))) :
    Solves a f u x := by
  have h0 : Tendsto (fun n => v n x) atTop (𝓝 (u x)) := by
    simpa only [iteratedFDeriv_zero_eq_comp,Function.comp_def,LinearIsometryEquiv.apply_symm_apply]
      using ((continuousMultilinearCurryFin0 ℝ E ℝ).continuous.tendsto _).comp (lim 0)
  have h1 : Tendsto (fun n => fderiv ℝ (v n) x) atTop (𝓝 (fderiv ℝ u x)) := by
    let C := continuousMultilinearCurryFin1 ℝ E ℝ
    have hc (g : E → ℝ) : C (iteratedFDeriv ℝ 1 g x) = fderiv ℝ g x := by
      ext y
      exact iteratedFDeriv_one_apply (fun _ => y)
    simpa only [Function.comp_def,hc] using (C.continuous.tendsto _).comp (lim 1)
  have hj : Tendsto (fun n => jet (v n) x) atTop (𝓝 (jet u x)) :=
    (tendsto_const_nhds.prodMk_nhds h0).prodMk_nhds h1
  have h2 (i j : Fin 2) : Tendsto (fun n => secondPartial (v n) i j x)
      atTop (𝓝 (secondPartial u i j x)) := by
    let m : Fin 2 → E := ![P201Specs.coordinate 2 i,P201Specs.coordinate 2 j]
    have hc (g : E → ℝ) (hg : ContDiffAt ℝ ∞ g x) :
        iteratedFDeriv ℝ 2 g x m = secondPartial g i j x := by
      rw [iteratedFDeriv_two_apply]
      have hd := (hg.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
      have he := hd.hasFDerivAt.clm_apply (hasFDerivAt_const (P201Specs.coordinate 2 j) x)
      unfold secondPartial firstPartial
      rw [he.fderiv]
      simp [m]
    have ct : Continuous (fun T : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) ℝ => T m) :=
      continuous_eval_const m
    simpa only [Function.comp_def,hc _ hu,hc _ (hv _)] using (ct.tendsto _).comp (lim 2)
  have hl := tendsto_finsetSum Finset.univ fun i _ => tendsto_finsetSum Finset.univ fun j _ =>
    (((ha i j).continuousAt (ho.mem_nhds mu)).tendsto.comp hj).mul (h2 i j)
  exact tendsto_nhds_unique_of_eventuallyEq hl
    ((hf.continuousAt (ho.mem_nhds mu)).tendsto.comp hj) (Eventually.of_forall ev)

end IndexGeometry.GEO12.SheetExtraction.Comparison

end

noncomputable section
open Metric Filter TopologicalSpace Set
open scoped ContDiff Topology
namespace IndexGeometry.GEO12.SheetExtraction.Comparison

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem hessian_chain {k : X → Y} {y : X} (hk : ContDiffAt ℝ ∞ k y)
    {u : Y → ℝ} (hu : ContDiffAt ℝ ∞ u (k y)) (v w g : X) :
    fderiv ℝ (fun x => fderiv ℝ (u ∘ k) x w) y v - fderiv ℝ (u ∘ k) y g =
    fderiv ℝ (fderiv ℝ u) (k y) (fderiv ℝ k y v) (fderiv ℝ k y w) +
    fderiv ℝ u (k y) (fderiv ℝ (fderiv ℝ k) y v w - fderiv ℝ k y g) := by
  have hd := hk.differentiableAt (by simp)
  have h : (fun x => fderiv ℝ (u ∘ k) x w) =ᶠ[𝓝 y]
      (fun x => fderiv ℝ u (k x) (fderiv ℝ k x w)) := by
    filter_upwards [(hk.of_le (m := 1) (by simp)).eventually (by simp),
      hd.continuousAt.eventually ((hu.of_le (m := 1) (by simp)).eventually (by simp))] with x hx hx'
    rw [fderiv_comp x (hx'.differentiableAt (by simp)) (hx.differentiableAt (by simp))]
    rfl
  have hd₁ := ((hu.fderiv_right (m := ∞) (by simp)).differentiableAt
    (by simp)).hasFDerivAt.comp y hd.hasFDerivAt
  have hd₂ := ((hk.fderiv_right (m := ∞) (by simp)).differentiableAt
    (by simp)).hasFDerivAt.clm_apply (hasFDerivAt_const w y)
  erw [h.fderiv_eq,(hd₁.clm_apply hd₂).fderiv,fderiv_comp y (hu.differentiableAt (by simp)) hd]
  simp [map_sub]
  ring

theorem level_deriv {u : Y → ℝ} {y : Y × ℝ} (hu : ContDiffAt ℝ ∞ u y.1)
    (v w : Y × ℝ) :
    let l := fun t : Y × ℝ => t.2 - u t.1
    (fderiv ℝ l y v = v.2 - fderiv ℝ u y.1 v.1) ∧
    (fderiv ℝ (fderiv ℝ l) y v w = -fderiv ℝ (fderiv ℝ u) y.1 v.1 w.1) := by
  let l := fun t : Y × ℝ => t.2 - u t.1
  let P := ContinuousLinearMap.fst ℝ Y ℝ
  let Q := ContinuousLinearMap.snd ℝ Y ℝ
  let R := (ContinuousLinearMap.compL ℝ (Y × ℝ) Y ℝ).flip P
  have e : fderiv ℝ l =ᶠ[𝓝 y] (fun t => Q - R (fderiv ℝ u t.1)) := by
    filter_upwards [continuous_fst.continuousAt.eventually
      ((hu.of_le (m := 1) (by simp)).eventually (by simp))] with x hx
    exact (Q.hasFDerivAt.sub ((hx.differentiableAt (by simp)).hasFDerivAt.comp x
      P.hasFDerivAt)).fderiv
  refine ⟨congrArg (fun T : Y × ℝ →L[ℝ] ℝ => T v) e.eq_of_nhds,?_⟩
  have hd := ((hu.fderiv_right (m := ∞) (by simp)).differentiableAt
    (by simp)).hasFDerivAt.comp y P.hasFDerivAt
  change fderiv ℝ (fderiv ℝ l) y v w = _
  erw [e.fderiv_eq,((R.hasFDerivAt.comp y hd).const_sub Q).fderiv]
  rfl

end IndexGeometry.GEO12.SheetExtraction.Comparison

end

noncomputable section
open Metric Filter TopologicalSpace Set
open scoped Manifold ContDiff Topology
namespace IndexGeometry.GEO12.SheetExtraction
open Geometry GraphPeak
namespace Symbol
open GraphIdentities Support.GraphIdentities
variable {p : X}

theorem admissible_of_positive
    (h : ∀ v : Space, v ≠ 0 → 0 < p.1.1 v v) : p ∈ U := by
  have pos (v : Plane) (hv : v ≠ 0) : 0 < g p v v :=
    h _ (fun he => hv (congrArg Prod.fst he))
  have h0 : 0 < g p (unitVec 0) (unitVec 0) := by
    apply pos
    intro he
    have := congrArg (fun v : Plane => v 0) he
    simp [unit_apply] at this
  intro i
  apply pos
  intro he
  by_cases hi : i = 0
  · exact h0.ne' (by rw [show unitVec 0 = 0 by simpa [b, hi] using he]; simp [g])
  have := congrArg (fun v : Plane => v 1) he
  simp [b, hi, unit_apply] at this
  exact h0.ne' this

theorem elliptic (hp : p ∈ U) (ξ : Plane) (hne : ξ ≠ 0) :
    0 < ∑ i, ∑ j, a i j p * ξ i * ξ j := by
  let l := (innerSL ℝ ξ).toLinearMap
  have nz : ∃ k, l (b p k) ≠ 0 := by
    by_contra! hn
    have h := test hp l hn ξ
    change inner ℝ ξ ξ = 0 at h
    rw [real_inner_self_eq_norm_sq] at h
    exact (sq_pos_of_pos (norm_pos_iff.mpr hne)).ne' h
  have val (v : Plane) : l v = ∑ i, v i * ξ i := by
    change inner ℝ ξ v = _
    simp [PiLp.inner_apply]
  have eq : ∑ i, ∑ j, a i j p * ξ i * ξ j = ∑ k, wt k p * (l (b p k))^2 := by
    simp only [a, val, sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm (f := fun i j => ∑ k, _)]
    conv_lhs =>
      arg 2; ext j
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [eq]
  obtain ⟨k,hk⟩ := nz
  exact Finset.sum_pos' (fun i _ => mul_nonneg (inv_pos.mpr (hp i)).le (sq_nonneg _))
    ⟨k,Finset.mem_univ _,mul_pos (inv_pos.mpr (hp k)) (sq_pos_of_ne_zero hk)⟩

theorem inverse (hp : p ∈ U) (hs : ∀ v w, p.1.1 v w = p.1.1 w v) :
    (Matrix.of (fun i j => g p (unitVec i) (unitVec j)))⁻¹ =
      Matrix.of (fun i j => a i j p) := by
  apply Matrix.inv_eq_left_inv
  ext i j
  let L : Plane →ₗ[ℝ] ℝ :=
    (∑ k, (wt k p * b p k i) • ((p.1.1 (tang k p)).comp (lift p)).toLinearMap) -
    (EuclideanSpace.proj i).toLinearMap
  have eval (v : Plane) : L v = (∑ k, wt k p * b p k i * g p (b p k) v) - v i := by
    simp [L,g,tang]
  have zero (k) : L (b p k) = 0 := by
    rw [eval]
    have h (l) : g p (b p l) (b p k) = if l = k then len l p else 0 := orthog hs l k
    simp [h,wt,(hp k).ne',mul_comm]
  have e := test hp L zero (unitVec j)
  rw [eval,sub_eq_zero,unit_apply] at e
  simp only [eq_comm (a := j) (b := i)] at e
  rw [Matrix.mul_apply,Matrix.one_apply,← e]
  simp only [Matrix.of_apply,a,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h : (∑ l, b p k l • unitVec l) = b p k :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr (b p k)
  conv_rhs => arg 2; arg 2; rw [← h]
  simp only [g,map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by ring
end Symbol
end IndexGeometry.GEO12.SheetExtraction

end

noncomputable section
open Metric Filter TopologicalSpace Set
open scoped Manifold ContDiff Topology
namespace IndexGeometry.GEO12.SheetExtraction
open Geometry GraphPeak GraphIdentities
open Support.GraphCoordinates.Coordinates

variable {N : Manifold} {h : RiemannianMetric N} {B : Box N}
def region (B : Box N) := cylinder B.R B.a
theorem region_open (B : Box N) : IsOpen (region B) := isOpen_ball.prod isOpen_Ioo

structure Laws (h : RiemannianMetric N) (B : Box N) (t : Space) (W : E) : Prop where
  metric : ∀ v w, W.1 v w = h.g (B.e t)
    (mfderiv 𝓘(ℝ, Space) N.model B.e t v) (mfderiv 𝓘(ℝ, Space) N.model B.e t w)
  hess : ∀ (O : Set Space), IsOpen O → t ∈ O → ∀ φ : Space → ℝ, ContDiffOn ℝ ∞ φ O →
    ∀ v w, Hess h (φ ∘ B.e.symm) (B.e t)
      (mfderiv 𝓘(ℝ, Space) N.model B.e t v) (mfderiv 𝓘(ℝ, Space) N.model B.e t w) =
        fderiv ℝ (fderiv ℝ φ) t v w + fderiv ℝ φ t (W.2 v w)

theorem Laws.unique {t : Space} {W Z : E} (l : Laws h B t W) (r : Laws h B t Z) : W = Z := by
  apply Prod.ext
  · exact ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w =>
      (l.metric v w).trans (r.metric v w).symm
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  apply SeparatingDual.eq_iff_forall_dual_eq (R := ℝ) |>.mpr
  intro f
  have a := l.hess univ isOpen_univ (mem_univ t) f f.contDiff.contDiffOn v w
  have b := r.hess univ isOpen_univ (mem_univ t) f f.contDiff.contDiffOn v w
  simpa only [f.fderiv] using add_left_cancel (a.symm.trans b)

set_option maxHeartbeats 1200000 in
theorem local_tensors (closed : Closed N) (h : RiemannianMetric N)
    (B : Box N) {z : Space} (hz : z ∈ region B) :
    ∃ (V : Set Space) (W : Space → E), IsOpen V ∧ z ∈ V ∧
      ContDiffOn ℝ ∞ W V ∧ ∀ t ∈ V, Laws h B t (W t) := by
  let a := B.e z
  let c := chart closed a
  let V := region B ∩ B.e ⁻¹' c.source
  have hv : IsOpen V := B.forward.continuousOn.isOpen_inter_preimage (region_open B) c.open_source
  have vz : z ∈ V := ⟨hz,mem_extChartAt_source a⟩
  have sub : V ⊆ B.e.source := inter_subset_left.trans B.sub
  have src : B.e '' V ⊆ c.source := by
    rintro _ ⟨t,ht,rfl⟩
    exact ht.2
  let Y := c '' (B.e '' V)
  have hy : IsOpen Y := c.isOpen_image_of_subset_source
    (B.e.isOpen_image_of_subset_source hv sub) src
  let f := c ∘ B.e
  let k := B.e.symm ∘ c.symm
  have m : MapsTo f V Y := fun _ ht => mem_image_of_mem _ (mem_image_of_mem _ ht)
  have sY : Y ⊆ c.target := by rintro _ ⟨y,hy,rfl⟩; exact c.map_source (src hy)
  have sf : ContDiffOn ℝ ∞ f V := contMDiffOn_iff_contDiffOn.mp
    ((chart_smooth closed a).comp (B.forward.mono inter_subset_left) (fun _ ht => ht.2))
  have sk : ContDiffOn ℝ ∞ k Y := by
    apply contMDiffOn_iff_contDiffOn.mp
    apply B.backward.comp ((inv_smooth closed a).mono sY)
    rintro _ ⟨y,hy,rfl⟩
    change c.symm (c y) ∈ image B.e (region B)
    rw [c.left_inv (src hy)]
    exact image_mono inter_subset_left hy
  have inv (t) (ht : t ∈ V) : k (f t) = t := by
    change B.e.symm (c.symm (c (B.e t))) = t
    rw [c.left_inv ht.2,B.e.left_inv (sub ht)]
  let J := fderiv ℝ f
  let K := fderiv ℝ k
  let W : Space → E := fun t =>
    ((metric a h (f t)).bilinearComp (J t) (J t),
      (fderiv ℝ K (f t)).bilinearComp (J t) (J t) -
      (ContinuousLinearMap.compL ℝ Space (Model N) Space (K (f t))).comp
        ((gamma a h (f t)).bilinearComp (J t) (J t)))
  have sj : ContDiffOn ℝ ∞ J V := sf.fderiv_of_isOpen hv (by simp)
  have sl : ContDiffOn ℝ ∞ K Y := sk.fderiv_of_isOpen hy (by simp)
  have sm := (metric_smooth a h).comp sf (show MapsTo f V c.target from m.mono_right sY)
  have sg := (gamma_smooth a h).comp sf (show MapsTo f V c.target from m.mono_right sY)
  refine ⟨V,W,hv,vz,?_,?_⟩
  · apply ContDiffOn.prodMk
    · exact contDiffOn_clm_apply.mpr fun v => contDiffOn_clm_apply.mpr fun w =>
        (sm.clm_apply (sj.clm_apply contDiffOn_const)).clm_apply (sj.clm_apply contDiffOn_const)
    refine contDiffOn_clm_apply.mpr fun v => contDiffOn_clm_apply.mpr fun w => ?_
    have s₁ := sj.clm_apply (contDiffOn_const (c := v))
    have s₂ := sj.clm_apply (contDiffOn_const (c := w))
    exact ((((sl.fderiv_of_isOpen hy (by simp)).comp sf m).clm_apply s₁).clm_apply s₂).sub
      ((sl.comp sf m).clm_apply ((sg.clm_apply s₁).clm_apply s₂))
  intro t ht
  have md := (B.forward.contMDiffAt ((region_open B).mem_nhds ht.1)).mdifferentiableAt (by simp)
  have ax (v : Space) := chain_vector closed a md ht.2 (g := f) EventuallyEq.rfl v
  constructor
  · intro v w
    have hm := metric_apply a h ht.2 (mfderiv 𝓘(ℝ, Space) N.model B.e t v)
      (mfderiv 𝓘(ℝ, Space) N.model B.e t w)
    erw [ax,ax] at hm
    exact hm
  intro O hO hto φ hφ v w
  have hU := hy.inter (sk.continuousOn.isOpen_inter_preimage hy hO)
  have htU : f t ∈ Y ∩ (Y ∩ k ⁻¹' O) := ⟨m ht,m ht,show k (f t) ∈ O by rwa [inv t ht]⟩
  have sφ := hφ.comp (sk.mono (inter_subset_left : Y ∩ (Y ∩ k ⁻¹' O) ⊆ Y))
    (fun _ he => he.2.2)
  have hv' := B.e.isOpen_image_of_subset_source hv sub
  have hb := B.backward.mono (image_mono (show V ⊆ region B from inter_subset_left))
  have hr := hb.continuousOn.isOpen_inter_preimage hv' hO
  have htr : B.e t ∈ B.e '' V ∩ B.e.symm ⁻¹' O :=
    ⟨mem_image_of_mem _ ht,show B.e.symm (B.e t) ∈ O by rwa [B.e.left_inv (sub ht)]⟩
  have smooth : ScalarOn N _ (φ ∘ B.e.symm) :=
    hφ.contMDiffOn.comp (hb.mono (inter_subset_left : B.e '' V ∩ B.e.symm ⁻¹' O ⊆ _))
      (fun _ he => he.2)
  have ev : φ ∘ B.e.symm =ᶠ[𝓝 (B.e t)] (φ ∘ k) ∘ c := by
    filter_upwards [c.open_source.eventually_mem ht.2] with y hy'
    simp only [Function.comp_apply,k,c.left_inv hy']
  have e := scalar_hess a h closed hr smooth htr ht.2 ev hU htU sφ
    (mfderiv 𝓘(ℝ, Space) N.model B.e t v) (mfderiv 𝓘(ℝ, Space) N.model B.e t w)
  dsimp only at e
  erw [ax,ax] at e
  have kf (v : Space) : fderiv ℝ k (f t) (fderiv ℝ f t v) = v := by
    have eq : k ∘ f =ᶠ[𝓝 t] id := eventuallyEq_of_mem (hv.mem_nhds ht) inv
    have df := (sf.contDiffAt (hv.mem_nhds ht)).differentiableAt (by simp)
    have dk := (sk.contDiffAt (hy.mem_nhds (m ht))).differentiableAt (by simp)
    rw [← ContinuousLinearMap.comp_apply,← fderiv_comp t dk df,eq.fderiv_eq,fderiv_id]
    rfl
  have ch := Comparison.hessian_chain (sk.contDiffAt (hy.mem_nhds (m ht)))
    (u := φ) (by rw [inv t ht]; exact hφ.contDiffAt (hO.mem_nhds hto))
    (J t v) (J t w) (gamma a h (f t) (J t v) (J t w))
  erw [inv t ht,kf,kf] at ch
  exact e.trans ch
end IndexGeometry.GEO12.SheetExtraction

end

noncomputable section
open Metric Filter TopologicalSpace Set
open scoped Manifold ContDiff Topology
namespace IndexGeometry.GEO12.SheetExtraction
open Geometry GraphPeak GraphIdentities
variable {N : Manifold} {h : RiemannianMetric N} {B : Box N}
structure Tensors (h : RiemannianMetric N) (B : Box N) where
  W : Space → E
  smooth : ContDiffOn ℝ ∞ W (region B)
  laws : ∀ t ∈ region B, Laws h B t (W t)

theorem tensors_exist (closed : Closed N) (h : RiemannianMetric N)
    (B : Box N) : Nonempty (Tensors h B) := by
  classical
  have ex (t : Space) : ∃ w, t ∈ region B → Laws h B t w := by
    by_cases ht : t ∈ region B
    · obtain ⟨_,W,_,hv,_,l⟩ := local_tensors closed h B ht
      exact ⟨W t,fun _ => l t hv⟩
    exact ⟨0,fun h => (ht h).elim⟩
  choose W hw using ex
  refine ⟨W,?_,hw⟩
  intro t ht
  obtain ⟨V,F,ho,hv,hs,l⟩ := local_tensors closed h B ht
  have eq : W =ᶠ[𝓝 t] F := by
    filter_upwards [ho.eventually_mem hv,(region_open B).eventually_mem ht] with z hz hz'
    exact (hw _ hz').unique (l _ hz)
  exact ((hs.contDiffAt (ho.mem_nhds hv)).congr_of_eventuallyEq eq).contDiffWithinAt

theorem Box.left {t : Space} (ht : t ∈ region B) (v : Space) :
    mfderiv N.model 𝓘(ℝ, Space) B.e.symm (B.e t)
      (mfderiv 𝓘(ℝ, Space) N.model B.e t v) = v := by
  have hf := (B.forward.contMDiffAt ((region_open B).mem_nhds ht)).mdifferentiableAt (by simp)
  have hg := (B.backward.contMDiffAt ((B.e.isOpen_image_of_subset_source
    (region_open B) B.sub).mem_nhds (mem_image_of_mem _ ht))).mdifferentiableAt (by simp)
  have eq : B.e.symm ∘ B.e =ᶠ[𝓝 t] id :=
    eventuallyEq_of_mem (B.e.open_source.mem_nhds (B.sub ht)) fun _ hx => B.e.left_inv hx
  have ev := mfderiv_comp_apply t hg hf v
  rw [eq.mfderiv_eq,mfderiv_id] at ev
  exact ev.symm

namespace Tensors
open Support.GraphIdentities
variable (T : Tensors h B)

def input (p : Comparison.J) : X := (T.W p.1,p.2)
def principal (i j : Fin 2) := a i j ∘ T.input
def force := F ∘ T.input
def jets (B : Box N) : Set Comparison.J := region B ×ˢ univ

theorem valid {p : Comparison.J} (hp : p ∈ jets B) : T.input p ∈ U := by
  apply Symbol.admissible_of_positive
  intro v hv
  change 0 < (T.W p.1).1 v v
  rw [(T.laws p.1 hp.1).metric]
  apply h.positive
  intro he
  have e := Box.left (B := B) (t := p.1) hp.1 v
  rw [he,map_zero] at e
  exact hv e.symm

theorem symmetric {p : Comparison.J} (hp : p ∈ jets B) (v w : Space) :
    (T.W p.1).1 v w = (T.W p.1).1 w v := by
  rw [(T.laws p.1 hp.1).metric,(T.laws p.1 hp.1).metric,h.symm]

theorem regular :
    (∀ i j, ContDiffOn ℝ 1 (T.principal i j) (jets B)) ∧
    ContDiffOn ℝ 1 T.force (jets B) := by
  have d : ContDiffOn ℝ ∞ T.input (jets B) :=
    (T.smooth.comp contDiffOn_fst (fun _ hp => hp.1)).prodMk contDiffOn_snd
  have m : MapsTo T.input (jets B) U := fun _ hp => T.valid hp
  exact ⟨fun i j => ((smooth_a i j).comp d m).of_le (by simp),
    (smooth_F.comp d m).of_le (by simp)⟩

theorem contraction (p : X) :
    ∑ i, ∑ j, a i j p * H p (unitVec i) (unitVec j) = F p := by
  have H' (v w : Plane) :
      ∑ i, ∑ j, v i * w j * H p (unitVec i) (unitVec j) = H p v w :=
    expand_bilinear (bil_H p).toLinearMap.toContinuousBilinearMap v w
  simp only [a,Finset.sum_mul]
  conv_lhs =>
    arg 2; ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simpa only [mul_assoc,Finset.mul_sum] using congrArg (wt k p * ·) (H' (b p k) (b p k))

theorem hess_graph {u : Plane → ℝ} {r : ℝ} (hu : ContDiffOn ℝ ∞ u (ball 0 r))
    {z : Plane} (hz : z ∈ ball 0 r) (ht : (z,u z) ∈ region B) (v w : Plane) :
    let p := T.input (Comparison.jet u z)
    let φ := fun x => (B.e.symm x).2 - u (B.e.symm x).1
    let J := mfderiv 𝓘(ℝ, Space) N.model B.e (z,u z)
    Hess h φ (B.e (z,u z)) (J (lift p v)) (J (lift p w)) =
      H p v w - fderiv ℝ (fderiv ℝ u) z v w := by
  let t : Space := (z,u z)
  let p := T.input (Comparison.jet u z)
  let l := fun y : Space => y.2 - u y.1
  have hl : ContDiffOn ℝ ∞ l (ball 0 r ×ˢ univ) :=
    contDiffOn_snd.sub (hu.comp contDiffOn_fst (fun _ hx => hx.1))
  have hess := (T.laws t ht).hess _ (isOpen_ball.prod isOpen_univ) ⟨hz,trivial⟩ l hl
    (lift p v) (lift p w)
  have d := Comparison.level_deriv (y := t) (u := u) (hu.contDiffAt (isOpen_ball.mem_nhds hz))
  refine hess.trans ?_
  rw [(d _ _).2,(d _ (0 : Space)).1]
  exact neg_add_eq_sub _ _

theorem minimal_iff {u : Plane → ℝ} {r : ℝ} (hu : ContDiffOn ℝ ∞ u (ball 0 r))
    {z : Plane} (hz : z ∈ ball 0 r) (ht : (z,u z) ∈ region B) :
    MinimalGraph h B.e u z ↔ Comparison.Solves T.principal T.force u z := by
  let t := (z,u z)
  let p := T.input (Comparison.jet u z)
  let J := mfderiv 𝓘(ℝ, Space) N.model B.e t
  let V := fun i => J (lift p (unitVec i))
  let G := Matrix.of fun i j => h.g (B.e t) (V i) (V j)
  let φ := fun x => (B.e.symm x).2 - u (B.e.symm x).1
  have hp : Comparison.jet u z ∈ jets B := ⟨ht,trivial⟩
  have ge : G = Matrix.of (fun i j => g p (unitVec i) (unitVec j)) :=
    Matrix.ext fun i j => ((T.laws t ht).metric _ _).symm
  have he (i j) : Hess h φ (B.e t) (V i) (V j) =
      H p (unitVec i) (unitVec j) - P201Specs.Elliptic.secondPartial u i j z := by
    rw [second_partial_formula u z (hu.contDiffAt (isOpen_ball.mem_nhds hz))]
    exact T.hess_graph hu hz ht (unitVec i) (unitVec j)
  unfold MinimalGraph
  simp only [← EuclideanSpace.basisFun_apply]
  change (∑ i, ∑ j, G⁻¹ i j * Hess h φ (B.e t) (V i) (V j) = 0) ↔
    (∑ i, ∑ j, a i j p * P201Specs.Elliptic.secondPartial u i j z = F p)
  rw [ge,Symbol.inverse (T.valid hp) (T.symmetric hp)]
  simp only [Matrix.of_apply,he,mul_sub,Finset.sum_sub_distrib,p,contraction,sub_eq_zero]
  exact eq_comm

theorem inside {u : Plane → ℝ} (ht : ∀ z ∈ ball 0 (B.R/2), u z ∈ Ioo (-B.a) B.a) :
    MapsTo (Comparison.jet u) (ball 0 (B.R/2)) (jets B) :=
  fun z hz => ⟨⟨ball_subset_ball (half_lt_self B.hR).le hz,ht z hz⟩,trivial⟩

theorem contact (closed : Closed N) (h : RiemannianMetric N) : Contact h := by
  intro B u w hu hw gu gw ord z hz eq _
  obtain ⟨T⟩ := tensors_exist closed h B
  have mu := inside (B := B) (u := u) fun x hx => (gu x hx).1
  have mw := inside (B := B) (u := w) fun x hx => (gw x hx).1
  have cv : Convex ℝ (jets B) := ((convex_ball _ _).prod (convex_Ioo _ _)).prod convex_univ
  refine Comparison.compare ((region_open B).prod isOpen_univ) cv
    T.regular.1 T.regular.2 ?_ (fun p hp => Symbol.elliptic (T.valid hp))
    (hu.of_le (by simp)) (hw.of_le (by simp)) mu mw
    (fun x hx => (T.minimal_iff hu hx (mu hx).1).mp (gu x hx).2)
    (fun x hx => (T.minimal_iff hw hx (mw hx).1).mp (gw x hx).2) ord hz eq
  intro p _ i j
  simp only [principal,Function.comp_apply,a,mul_comm]

include T in
theorem minimal_limit {r : ℝ} {v : ℕ → Plane → ℝ} {u : Plane → ℝ}
    (hv : ∀ n, ContDiffOn ℝ ∞ (v n) (ball 0 r)) (hu : ContDiffOn ℝ ∞ u (ball 0 r))
    (lim : SmoothLimit r v u) {z : Plane} (hz : z ∈ ball 0 r)
    (mt : (z,u z) ∈ region B) (mv : ∀ n, (z,v n z) ∈ region B)
    (mv' : ∀ n, MinimalGraph h B.e (v n) z) :
    MinimalGraph h B.e u z := by
  apply (T.minimal_iff hu hz mt).mpr
  exact Comparison.limit_solutions (V := jets B) ((region_open B).prod isOpen_univ)
    (fun i j => (T.regular.1 i j).continuousOn) T.regular.2.continuousOn ⟨mt,trivial⟩
    (hu.contDiffAt (isOpen_ball.mem_nhds hz))
    (fun n => (hv n).contDiffAt (isOpen_ball.mem_nhds hz))
    (fun n => (T.minimal_iff (hv n) hz (mv n)).mp (mv' n))
    (fun k => (lim k {z} isCompact_singleton (singleton_subset_iff.mpr hz)).tendsto_at
      (mem_singleton z))
end Tensors
end IndexGeometry.GEO12.SheetExtraction

end

noncomputable section
open Metric Filter TopologicalSpace Set
open scoped Manifold ContDiff Topology
namespace IndexGeometry.GEO12.SheetExtraction
open Geometry TensorCalculus Transport.Native GraphPeak GraphIdentities
variable {N : Manifold} {h : RiemannianMetric N} {B : Box N}

theorem zero_deriv {S : Manifold} {x : S} {g : S → ℝ} (he : g =ᶠ[𝓝 x] fun _ => 0)
    (v : Tangent S x) : d g x v = 0 := by
  rw [d_congr he]
  simp only [d,mfderiv_const]
  rfl

theorem trace_zero (s : Sheet h) {x : s.S} {φ : N → ℝ}
    {O : Set N} (ho : IsOpen O) (hs : ScalarOn N O φ) (hx : s.f x ∈ O)
    (he : φ ∘ s.f =ᶠ[𝓝 x] fun _ => 0) :
    let R := mfderiv s.S.model N.model s.f x
    traceMetric s.g x (fun v w => Hess h φ (s.f x) (R v) (R w)) = 0 := by
  let R := mfderiv s.S.model N.model s.f x
  have eq (v w : Tangent s.S x) : Hess h φ (s.f x) (R v) (R w) =
      -(d φ (s.f x) (II s x v w)) := by
    have zero : act (extend x w) (φ ∘ s.f) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [eventually_eventually_nhds.mpr he] with y hy
      exact zero_deriv hy _
    exact eq_neg_of_add_eq_zero_left ((restriction_hessian s ho hs hx (zero_deriv he) v w).symm.trans
      (zero_deriv zero v))
  let L : Tangent N (s.f x) →ₗ[ℝ] ℝ := (mfderiv N.model 𝓘(ℝ, ℝ) φ (s.f x)).toLinearMap
  have hz := congrArg L (s.minimal x)
  simp only [map_sum,map_smul,smul_eq_mul,map_zero] at hz
  dsimp only
  change traceMetric s.g x (fun v w => Hess h φ (s.f x) (R v) (R w)) = 0
  simp only [traceMetric,eq,mul_neg,Finset.sum_neg_distrib,neg_eq_zero]
  exact hz

namespace Tensors
open Support.GraphIdentities
variable (T : Tensors h B)

theorem at_image {u : Plane → ℝ} {r : ℝ} (hu : ContDiffOn ℝ ∞ u (ball 0 r))
    {z : Plane} (hz : z ∈ ball 0 r) {y : N} (hy : y = B.e (z,u z))
    (ht : (z,u z) ∈ region B) :
    let p := T.input (Comparison.jet u z)
    let φ := fun x => (B.e.symm x).2 - u (B.e.symm x).1
    let D := mfderiv N.model 𝓘(ℝ, Space) B.e.symm y
    (∀ v w, p.1.1 (D v) (D w) = h.g y v w) ∧
    (∀ v, d φ y v = (D v).2 - fderiv ℝ u z (D v).1) ∧
    ∀ v w a b, D v = lift p a → D w = lift p b →
      -Hess h φ y v w = res p (fderiv ℝ (fderiv ℝ u) z) a b := by
  subst y
  let t := (z,u z)
  let J := mfderiv 𝓘(ℝ, Space) N.model B.e t
  let D := mfderiv N.model 𝓘(ℝ, Space) B.e.symm (B.e t)
  have hd := (B.backward.contMDiffAt ((B.e.isOpen_image_of_subset_source
    (region_open B) B.sub).mem_nhds (mem_image_of_mem _ ht))).mdifferentiableAt (by simp)
  have inv (v : Tangent N (B.e t)) : J (D v) = v := by
    have eq : B.e ∘ B.e.symm =ᶠ[𝓝 (B.e t)] id := by
      filter_upwards [B.e.open_target.eventually_mem (B.e.map_source (B.sub ht))] with a ha
      exact B.e.right_inv ha
    have he := (B.forward.contMDiffAt ((region_open B).mem_nhds ht)).mdifferentiableAt (by simp)
    have ev := mfderiv_comp_apply_of_eq (B.e t) he hd (B.e.left_inv (B.sub ht)) v
    rw [eq.mfderiv_eq,mfderiv_id] at ev
    exact ev.symm
  refine ⟨fun v w => ?_,fun v => ?_,?_⟩
  · exact ((T.laws t ht).metric (D v) (D w)).trans (by
      change h.g _ (J (D v)) (J (D w)) = _
      rw [inv,inv])
  · let l := fun s : Space => s.2 - u s.1
    have dl : DifferentiableAt ℝ l (B.e.symm (B.e t)) := by
      rw [B.e.left_inv (B.sub ht)]
      exact differentiableAt_snd.sub (((hu.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt
        (by simp)).comp t differentiableAt_fst)
    have eq := mfderiv_comp_apply (B.e t) dl.mdifferentiableAt hd v
    rw [mfderiv_eq_fderiv] at eq
    refine eq.trans ?_
    change fderiv ℝ l (B.e.symm (B.e t)) (D v) = _
    rw [B.e.left_inv (B.sub ht)]
    exact (Comparison.level_deriv (y := t) (u := u)
      (hu.contDiffAt (isOpen_ball.mem_nhds hz)) (D v) 0).1
  intro v w a b hv hw
  have eq := T.hess_graph hu hz ht a b
  dsimp only at eq
  erw [← hv,← hw,inv,inv] at eq
  rw [eq,neg_sub]
  rfl

include T in
set_option maxHeartbeats 1200000 in
theorem minimal_of_open (s : Sheet h) {u : Plane → ℝ} {r : ℝ}
    (hu : ContDiffOn ℝ ∞ u (ball 0 r))
    {z : Plane} (hz : z ∈ ball 0 r) {x : s.S} (hy : s.f x = B.e (z,u z))
    (ht : (z,u z) ∈ region B)
    (loc : ∀ᶠ y in 𝓝 x, (B.e.symm (s.f y)).2 = u (B.e.symm (s.f y)).1) :
    MinimalGraph h B.e u z := by
  let t := (z,u z)
  let p := T.input (Comparison.jet u z)
  let φ := fun y => (B.e.symm y).2 - u (B.e.symm y).1
  let R := mfderiv s.S.model N.model s.f x
  let D := mfderiv N.model 𝓘(ℝ, Space) B.e.symm (s.f x)
  let P := ((ContinuousLinearMap.fst ℝ Plane ℝ).comp (D.comp R)).toLinearMap
  have hO := B.e.isOpen_image_of_subset_source (region_open B) B.sub
  have hx : s.f x ∈ B.e '' region B := ⟨_,ht,hy.symm⟩
  have coord : B.e.symm (s.f x) = t := (congrArg B.e.symm hy).trans (B.e.left_inv (B.sub ht))
  have hr := B.backward.continuousOn.isOpen_inter_preimage hO
    (isOpen_ball.prod isOpen_univ : IsOpen (ball (0 : Plane) r ×ˢ (univ : Set ℝ)))
  have hx' : s.f x ∈ B.e '' region B ∩ B.e.symm ⁻¹' (ball (0 : Plane) r ×ˢ univ) :=
    ⟨hx,by rw [mem_preimage,coord]; exact ⟨hz,trivial⟩⟩
  have hl : ContDiffOn ℝ ∞ (fun v : Space => v.2 - u v.1) (ball 0 r ×ˢ univ) :=
    contDiffOn_snd.sub (hu.comp contDiffOn_fst (fun _ h => h.1))
  have smooth : ScalarOn N (B.e '' region B ∩ B.e.symm ⁻¹' (ball (0 : Plane) r ×ˢ univ)) φ :=
    hl.contMDiffOn.comp (B.backward.mono inter_subset_left) (fun _ h => h.2)
  have he : φ ∘ s.f =ᶠ[𝓝 x] fun _ => 0 := loc.mono fun _ eq => sub_eq_zero.mpr eq
  obtain ⟨hg,hd,hh⟩ := T.at_image hu hz hy ht
  have lift_eq (v : Tangent s.S x) : D (R v) = lift p (P v) := by
    have e := mfderiv_comp_apply x
      ((smooth.contMDiffAt (hr.mem_nhds hx')).mdifferentiableAt (by simp))
      (s.embedded.1.1.mdifferentiable (by simp) x) v
    have zero : d φ (s.f x) (R v) = 0 := e.symm.trans (zero_deriv he v)
    exact Prod.ext rfl (sub_eq_zero.mp ((hd (R v)).symm.trans zero))
  have hm (v w : Tangent s.S x) : g p (P v) (P w) = (1:ℝ)^2 * s.g.g x v w := by
    rw [g,← lift_eq,← lift_eq,one_pow,one_mul]
    exact (hg _ _).trans (s.induced.2 x v w)
  have inj : Function.Injective P := by
    apply (injective_iff_map_eq_zero P).mpr
    intro v hv
    by_contra hn
    have m := hm v v
    simp [hv,g] at m
    exact (s.g.positive x _ hn).ne m
  let : FiniteDimensional ℝ (Tangent s.S x) := Module.Finite.of_basis (basis x)
  have dim : Module.finrank ℝ (Tangent s.S x) = Module.finrank ℝ Plane := by
    rw [Module.finrank_eq_card_basis (basis x)]
    simp [Plane,s.dim]
  let Q := LinearEquiv.ofBijective P
    ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp inj⟩
  let Y := fderiv ℝ (fderiv ℝ u) z
  have hp : Comparison.jet u z ∈ jets B := ⟨ht,trivial⟩
  have tr := contract s.g x 1 Q (T.valid hp) (T.symmetric hp) hm one_ne_zero
    (res p Y) (bil_res p Y)
  have e (v w : Tangent s.S x) :
      res p Y (Q v) (Q w) = -Hess h φ (s.f x) (R v) (R w) :=
    (hh _ _ _ _ (lift_eq v) (lift_eq w)).symm
  have hz0 : traceMetric s.g x (fun v w => Hess h φ (s.f x) (R v) (R w)) = 0 :=
    trace_zero s hr smooth hx' he
  have neg : traceMetric s.g x (fun v w => res p Y (Q v) (Q w)) = 0 := by
    simp only [traceMetric,e,mul_neg,Finset.sum_neg_distrib,neg_eq_zero]
    exact hz0
  apply (T.minimal_iff hu hz ht).mpr
  have sc : ∑ i, ∑ j, a i j p * P201Specs.Elliptic.secondPartial u i j z =
      ∑ k, wt k p * Y (b p k) (b p k) := by
    simp only [second_partial_formula u z (hu.contDiffAt (isOpen_ball.mem_nhds hz)),a,Finset.sum_mul]
    conv_lhs =>
      arg 2; ext i
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    simpa only [Y,mul_assoc,Finset.mul_sum] using congrArg (wt k p * ·)
      (expand_bilinear Y (b p k) (b p k))
  change ∑ i, ∑ j, a i j p * P201Specs.Elliptic.secondPartial u i j z = F p
  rw [sc]
  change _ = ∑ k, wt k p * H p (b p k) (b p k)
  change (1 ^ 2 : ℝ)⁻¹ * traceMetric s.g x (fun v w => res p Y (Q v) (Q w)) =
      ∑ k, wt k p * res p Y (b p k) (b p k) at tr
  rw [neg,mul_zero] at tr
  simp only [res,mul_sub,Finset.sum_sub_distrib] at tr
  exact sub_eq_zero.mp tr.symm
end Tensors
end IndexGeometry.GEO12.SheetExtraction

namespace IndexGeometry.GEO12.SheetExtraction
open GraphPeak
variable {N : Manifold}

theorem minimalLimit (closed : Closed N) (h : RiemannianMetric N) : MinimalLimit h := by
  intro B s v u hv loc hu lim z hz hgt
  obtain ⟨T⟩ := tensors_exist closed h B
  have hz' := ball_subset_ball (half_lt_self B.hR).le hz
  have mt (n) : (z,v n z) ∈ region B := ⟨hz',(loc n z hz).1⟩
  refine T.minimal_limit hv hu lim hz ⟨hz',hgt⟩ mt ?_
  intro n
  obtain ⟨x,he,hx⟩ := (loc n z hz).2
  exact T.minimal_of_open (s n) (hv n) hz he (mt n) hx

theorem extraction_of_fixed_coordinates
    (boxes : ∀ (N : Manifold), N.dim = 3 → Closed N → ∀ (h : RiemannianMetric N)
      (s : ℕ → Sheet h) (U : Set N), IsOpen U → BoundedArea s → LocalBounds s U →
      ∀ x ∈ U, FixedCoordinates s U x) :
    extraction :=
  extraction_of_local_geometry boxes (fun _ _ closed => minimalLimit closed)
    (fun _ _ closed => Tensors.contact closed)

end IndexGeometry.GEO12.SheetExtraction

end

noncomputable section
open Metric Filter TopologicalSpace Set MeasureTheory
open scoped Manifold ContDiff Topology
namespace IndexGeometry.GEO12.SheetExtraction
open Geometry GraphPeak
variable {N : Manifold} {h : RiemannianMetric N} {B : Box N} {s : ℕ → Sheet h}
  {t : Sheet h} {C : ℕ → ℝ} {b : ℝ} {u : Plane → ℝ} {q : Plane → t.S}

theorem Disk.open_sub (D : Disk t B C b u q) {r : ℝ} (hr : r ≤ B.R) :
    IsOpen (q '' ball 0 r) := by
  let g := fun p : t.S => (B.e.symm (t.f p)).1
  have cg : ContinuousOn g (q '' ball 0 B.R) := by
    apply ContinuousOn.fst
    apply B.e.symm.continuousOn.comp t.embedded.2.continuous.continuousOn
    rintro _ ⟨z,hz,rfl⟩
    rw [D.graph z hz]
    exact B.e.map_source (B.sub ⟨hz,B.interior (D.height z hz)⟩)
  have eq : q '' ball 0 r = (q '' ball 0 B.R) ∩ g ⁻¹' ball 0 r := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      have h := ball_subset_ball hr hz
      exact ⟨mem_image_of_mem _ h, by simpa only [mem_preimage,g,D.coord h] using hz⟩
    rintro ⟨⟨z,hz,rfl⟩,hy⟩
    exact mem_image_of_mem _ (by simpa only [mem_preimage,g,D.coord hz] using hy)
  rw [eq]
  exact cg.isOpen_inter_preimage D.opened isOpen_ball

/-- Among k equally spaced levels, one avoids absolute center heights
by at least ε whenever k disjoint disks would exceed the area budget. -/
theorem avoid_levels {M : ℝ} (P : ChartPartition t.S)
    (total : area t P univ ≤ ENNReal.ofReal M) (hb : 0 < b)
    {k : ℕ} (hk : max M 0 / b < k) {ε : ℝ} (hε : 0 < ε) (B : Box N) (C : ℕ → ℝ) :
    ∃ i : Fin k, ∀ y ∈ centers t B C b, ε ≤ abs (|y| - 4*ε*(i.val+1)) := by
  by_contra! hn
  choose y hy less using hn
  have neq {i j : Fin k} (lt : i < j) : y i ≠ y j := by
    intro eq
    have step : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val + 1 ≤ j.val from lt)
    have a := (abs_lt.mp (less i)).2
    rw [eq] at a
    nlinarith [mul_le_mul_of_nonneg_left step hε.le,(abs_lt.mp (less j)).1]
  have ex (i : Fin k) : ∃ u q, Disk t B C b u q ∧ u 0 = y i := hy i
  choose u q D hu using ex
  apply hk.not_ge
  refine count_disks P (fun i => q i '' ball 0 B.R) (fun i => (D i).opened)
    ?_ hb (fun i => (D i).area_lower P) total
  intro i j hij
  apply disjoint_left.mpr
  rintro _ ⟨z,hz,rfl⟩ ⟨w,hw,he⟩
  have e := (D i).same (D j) hz hw he.symm (mem_ball_self B.hR)
  rw [hu,hu] at e
  exact (lt_or_gt_of_ne hij).elim (fun h => neq h e) (fun h => neq h e.symm)

def Box.shrink (B : Box N) {r a d : ℝ} (hr : 0 < r) (hr' : r ≤ B.R)
    (ha : 0 < a) (ha' : a ≤ B.a) (hd : d < a) : Box N :=
  have sub : cylinder r a ⊆ cylinder B.R B.a := prod_mono
    (ball_subset_ball hr') (Ioo_subset_Ioo (neg_le_neg ha') ha')
  ⟨B.e,r,a,d,hr,ha,hd,sub.trans B.sub,B.forward.mono sub,B.backward.mono (image_mono sub)⟩

theorem Disk.osc (D : Disk t B C b u q)
    {ε r : ℝ} (hr : r ≤ B.R) (he : |C 1| * r < ε) {z : Plane} (hz : z ∈ ball 0 r) :
    |u z - u 0| < ε := by
  have est : ∀ x ∈ ball 0 B.R, ‖fderiv ℝ u x‖ ≤ |C 1| := by
    intro x hx
    rw [← norm_iteratedFDeriv_one]
    exact (D.bounds 1 _ hx).trans (le_abs_self _)
  have le := (convex_ball (0 : Plane) B.R).norm_image_sub_le_of_norm_fderiv_le
    (fun x hx => (D.smooth.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by simp))
    est (mem_ball_self B.hR) (ball_subset_ball hr hz)
  rw [Real.norm_eq_abs,sub_zero] at le
  exact le.trans_lt ((mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hz).le (abs_nonneg _)).trans_lt he)

def WideGraphs (s : ℕ → Sheet h) (U : Set N) (x : N) : Prop :=
  ∃ (B : Box N) (A : ℝ) (C : ℕ → ℝ) (cost : ℝ → ℝ), B.e 0 = x ∧
    B.e '' cylinder B.R B.a ⊆ U ∧ 0 < A ∧ A ≤ B.a ∧
    (∀ r > 0, r ≤ B.R → 0 < cost r) ∧
    ∃ᶠ n in atTop, ∀ z ∈ ball 0 (B.R/2), ∀ y ∈ Ioo (-A) A, B.e (z,y) ∈ range (s n).f →
      ∃ u q, Disk (s n) B C (cost B.R) u q ∧ u z = y ∧
        ∀ r > 0, r ≤ B.R → ∀ P, ENNReal.ofReal (cost r) ≤ area (s n) P (q '' ball 0 r)

set_option maxHeartbeats 800000 in
theorem fixed_of_wide {U : Set N} {x : N} (ha : BoundedArea s)
    (wide : WideGraphs s U x) : FixedCoordinates s U x := by
  obtain ⟨B,A,C,cost,hx,hU,hA,hAB,hc,many⟩ := wide
  obtain ⟨M,hM⟩ := ha
  obtain ⟨k,hk⟩ := exists_nat_gt (max M 0 / cost B.R)
  let ε := A / (4*((k:ℝ)+1))
  have hε : 0 < ε := by unfold ε; positivity
  let level := fun i : Fin k => 4 * ε * (i.val+1)
  let gap := fun i n => ∀ y ∈ centers (s n) B C (cost B.R), ε ≤ abs (|y| - level i)
  have every (n) : ∃ i, gap i n := by
    obtain ⟨P,hP⟩ := hM n
    exact avoid_levels P hP (hc _ B.hR le_rfl) hk hε B C
  obtain ⟨i,hi⟩ := frequently_exists.mp (many.mono fun n hn =>
    (every n).imp fun i h => And.intro h hn)
  let a := level i
  have pos : 0 < a := by unfold a level; positivity
  have small : a ≤ A := by
    have hi' : (i.val:ℝ) ≤ k := by exact_mod_cast i.isLt.le
    calc
      a ≤ 4*ε*((k:ℝ)+1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = A := by unfold ε; field_simp
  let r := min B.R ((ε/4)/(|C 1|+1))
  have hr : 0 < r := lt_min B.hR (by positivity)
  have hr' : r ≤ B.R := min_le_left _ _
  have he : |C 1| * r < ε/4 := by
    have hr'' : r ≤ (ε/4)/(|C 1|+1) := min_le_right _ _
    linarith [(le_div_iff₀ (by positivity : 0 < |C 1|+1)).mp hr'']
  let B' := B.shrink hr hr' pos (small.trans hAB) (show a - ε/2 < a by linarith)
  apply fixed_of_pointwise (B := B') (C := C) ⟨M,hM⟩ (hc r hr hr')
  · apply Subset.trans _ hU
    exact image_mono (prod_mono (ball_subset_ball ((half_lt_self hr).le.trans hr'))
      (Ioo_subset_Ioo (neg_le_neg (small.trans hAB)) (small.trans hAB)))
  · exact ⟨0,⟨mem_ball_self (half_pos hr),neg_lt_zero.mpr pos,pos⟩,hx⟩
  apply hi.mono
  rintro n ⟨hn,graphs⟩ z hz y hy mem
  have hz' : z ∈ ball 0 r := ball_subset_ball (half_lt_self hr).le hz
  obtain ⟨u,q,D,eq,vol⟩ := graphs z (ball_subset_ball (div_le_div_of_nonneg_right hr' (by norm_num : (0:ℝ) ≤ 2)) hz)
    y (Ioo_subset_Ioo (neg_le_neg small) small hy) mem
  have sep : ε ≤ abs (|u 0| - a) := hn _ ⟨u,q,D,rfl⟩
  have center : |u 0| ≤ a - ε := by
    have hy' : |u z| < a := abs_lt.mpr (eq.symm ▸ hy)
    have est := (abs_sub_abs_le_abs_sub (u 0) (u z)).trans_lt
      (by rw [abs_sub_comm]; exact D.osc hr' he hz' : |u 0 - u z| < ε/4)
    rcases le_abs.mp sep with e|e <;> linarith
  refine ⟨u,q,⟨D.smooth.mono (ball_subset_ball hr'),fun k z hz => D.bounds k z
    (ball_subset_ball hr' hz),?_,D.cont.mono (ball_subset_ball hr'),D.open_sub hr',
    fun z hz => D.graph z (ball_subset_ball hr' hz),vol r hr hr'⟩,eq⟩
  intro w hw
  have h := (abs_sub_abs_le_abs_sub (u w) (u 0)).trans_lt (D.osc hr' he hw)
  exact abs_le.mp (show |u w| ≤ a - ε/2 by linarith)
end IndexGeometry.GEO12.SheetExtraction

namespace IndexGeometry.GEO12.SheetExtraction
open GraphPeak

theorem extraction_of_wide_graphs
    (wide : ∀ (N : Manifold), N.dim = 3 → Closed N → ∀ (h : RiemannianMetric N)
      (s : ℕ → Sheet h) (U : Set N), IsOpen U → BoundedArea s → LocalBounds s U →
      ∀ x ∈ U, WideGraphs s U x) :
    extraction :=
  extraction_of_fixed_coordinates fun N dim hc h s U ho ha hk x hx =>
    fixed_of_wide ha (wide N dim hc h s U ho ha hk x hx)

end IndexGeometry.GEO12.SheetExtraction

end

noncomputable section
open Metric Filter TopologicalSpace Set MeasureTheory
open scoped Manifold ContDiff Topology
namespace IndexGeometry.GEO12.SheetExtraction
open Geometry GraphPeak P201Specs.Elliptic

variable {N : Manifold} {h : RiemannianMetric N} {t : Sheet h}
  {e : OpenPartialHomeomorph Space N} {ρ R δ : ℝ}
  {u : Plane → ℝ} {q : Plane → t.S}

structure CenteredDisk (t : Sheet h) (p : t.S) (e : OpenPartialHomeomorph Space N)
    (ρ δ : ℝ) (C : ℕ → ℝ) (u : Plane → ℝ) (q : Plane → t.S) : Prop where
  patch : Patch t e ρ δ u q
  smooth : ContDiffOn ℝ ∞ u (ball 0 δ)
  center : q 0 = p
  zero : u 0 = 0
  flat : fderiv ℝ u 0 = 0
  slope : ∀ z ∈ ball 0 δ, ‖fderiv ℝ u z‖ ≤ 1/10
  bounds : ∀ k : ℕ, ∀ z ∈ ball 0 δ, ‖iteratedFDeriv ℝ k u z‖ ≤ C k

set_option maxHeartbeats 1500000 in
theorem adapted_disks (dim : N.dim = 3) (h : RiemannianMetric N)
    {K : ℝ} (hK : 0 ≤ K) (hρ : 0 < ρ) (hR : 0 < R) (C : ℕ → ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ ρ ∧ ∃ D : ℕ → ℝ, ∀ (t : Sheet h) (p : t.S)
      (e : OpenPartialHomeomorph Space N) (W : Space → GraphIdentities.E),
      Support.GraphCoordinates.Bounds h 1 ρ e W C → e 0 = t.f p →
      (∀ v, (coordD t e p v).2 = 0) → (∀ x ∈ portion t (t.f p) R, A t x ≤ K) →
      ∃ u q, CenteredDisk t p e ρ δ D u q := by
  let M := 4 + 8 * |C 0|
  have hM : 0 ≤ M := by unfold M; positivity
  obtain ⟨d,hd,hdρ,_,_,build⟩ := uniform_patch hR hK hρ hM
  obtain ⟨U,a,F,Q,ho,ha,hF,hQ,bounded,identify⟩ := Support.GraphIdentities.identities
  obtain ⟨V,hV,hVU,includeJet⟩ := bounded |C 0| (abs_nonneg _)
  obtain ⟨r,D,hr,hrd,estimate⟩ := GraphInterior.interior ρ d (4*M*(1+K))
    hρ hd (by linarith) (by positivity) C V U hV ho hVU a F Q ha hF hQ
  refine ⟨r,hr,by linarith,D,?_⟩
  intro s p c W hc center hor curvature
  have chart : ChartData s c ρ := ⟨hc.sub,hc.forward,hc.backward⟩
  have lower : Lower h c 1 ρ := fun x hx v => by rw [← hc.metric x hx]; exact hc.lower _ hx v
  have bounds : CoordinateBounds h c 1 ρ M := by
    refine ⟨?_,fun y hy m hm => (hc.estimates one_pos y hy m hm).1,
      fun y hy m hm => (hc.estimates one_pos y hy m hm).2⟩
    intro x hx v
    rw [← hc.metric x hx]
    exact hc.upper _ hx v
  obtain ⟨v,j,patch,hv,h0,hflat,hj,_,control,ell,pde,_⟩ :=
    build s p c 1 one_pos chart bounds lower center hor (by simpa using curvature)
  have data : GraphIdentities.Data s 1 ρ d c W v j :=
    ⟨dim,le_rfl,hc.sub,hc.forward,hc.backward,hc.metric,hc.hess,hv,patch.smooth,patch.inside,patch.graph⟩
  let J := fun z => (W (z,v z),fderiv ℝ v z)
  let mat := fun z => Matrix.of fun i j => a i j (J z)
  have inV (z) (hz : z ∈ ball 0 d) : J z ∈ V := by
    have ht := patch.inside z hz
    have hw := hc.bound 0 _ ht
    rw [norm_iteratedFDeriv_zero] at hw
    refine includeJet _ ⟨?_,hc.lower _ ht,hw.trans (le_abs_self _),(control z hz).2.2.1⟩
    intro x y
    change (W (z,v z)).1 x y = (W (z,v z)).1 y x
    rw [hc.metric _ ht,hc.metric _ ht,scaledMetric,scaledMetric,h.symm]
  have fm (z) (hz : z ∈ ball 0 d) :
      mat z = principal s c ρ 1 j z ∧ F (J z) = forcing s c 1 v j z := by
    have hi := identify s 1 ρ d c W v j data z hz (hVU (inV z hz))
    simp only [patch.horizontal hz] at hi
    exact ⟨Matrix.ext fun i k => hi.1 i k,hi.2.1⟩
  have he : VariableSchauder.UniformlyEllipticOn (1/4) mat (ball 0 d) := by
    constructor
    · intro z hz i k
      rw [(fm z hz).1]; exact ell.1 z hz i k
    intro z hz ξ
    rw [(fm z hz).1]; exact ell.2 z hz ξ
  have hp (z) (hz : z ∈ ball 0 d) : nondivergenceOperator mat 0 0 v z = F (J z) := by
    rw [(fm z hz).2,← pde z hz]
    simp only [nondivergenceOperator,(fm z hz).1]
  have slope := fun z hz => (control z hz).2.2.1
  have est := estimate W v hc.smooth hc.bound hv h0 slope (fun z hz => (control z hz).2.2.2)
    (fun z hz => (control z hz).1) inV he hp
  exact ⟨v,j,patch.restrict hrd,hv.mono (ball_subset_ball hrd),hj,h0,hflat,
    fun z hz => slope z (ball_subset_ball hrd hz),fun k z hz => (est z hz).1 k⟩
end IndexGeometry.GEO12.SheetExtraction

end

noncomputable section
open Metric Filter TopologicalSpace Set MeasureTheory
open scoped Manifold ContDiff Topology
namespace IndexGeometry.GEO12.SheetExtraction
open Geometry GraphPeak
variable {N : Manifold} {h : RiemannianMetric N} {t : Sheet h}
  {e : OpenPartialHomeomorph Space N} {ρ R δ : ℝ}
  {u : Plane → ℝ} {q : Plane → t.S}

abbrev Slope := Plane →L[ℝ] ℝ

def shear (m : Slope) : Space ≃L[ℝ] Space where
  toFun z := (z.1,z.2 + m z.1)
  invFun z := (z.1,z.2 - m z.1)
  left_inv := by intro; simp
  right_inv := by intro; simp
  map_add' := by intros; simp; abel
  map_smul' := by intros; simp [mul_add]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def shift (e : OpenPartialHomeomorph Space N) (y : Space) (m : Slope) :=
  SheetFrames.affine e y (shear m)

theorem shift_apply (y z : Space) (m : Slope) :
    shift e y m z = e (y + shear m z) := rfl

theorem affine_bound {x : Plane} (m : Slope) (hm : ‖m‖ ≤ 1) (y : ℝ)
    (k : ℕ) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖iteratedFDeriv ℝ k (fun z => y + m z) x‖ ≤ 2 := by
  cases k with
  | zero =>
    rw [norm_iteratedFDeriv_zero]
    exact (norm_add_le _ _).trans (by
      have a := (m.le_opNorm x).trans ((mul_le_of_le_one_left (norm_nonneg _) hm).trans hx)
      linarith)
  | succ k =>
    rw [← norm_iteratedFDeriv_fderiv]
    have eq : fderiv ℝ (fun z => y + m z) = fun _ => m :=
      funext fun z => (m.hasFDerivAt.const_add y).fderiv
    rw [eq]
    cases k with
    | zero => rw [norm_iteratedFDeriv_zero]; linarith
    | succ k => simp [iteratedFDeriv_succ_const]

theorem CenteredDisk.move {D : ℕ → ℝ} {p : t.S} {y : Space} {m : Slope}
    (a : CenteredDisk t p (shift e y m) ρ δ D u q)
    (chart : ChartData t e R) (hm : ‖m‖ ≤ 1)
    {r : ℝ} (hr : 0 < r) (hr1 : 2*r ≤ 1) (hrδ : 2*r ≤ δ) (hrR : 6*r < R)
    (hy : y ∈ ball 0 r) :
    ∃ v j, Patch t e R r v j ∧ v y.1 = y.2 ∧ ContDiffOn ℝ ∞ v (ball 0 r) ∧
      (∀ k : ℕ, ∀ z ∈ ball 0 r, ‖iteratedFDeriv ℝ k v z‖ ≤ D k + 2) ∧
      ∀ z ∈ ball 0 r, |v z| ≤ 5*r := by
  let f := fun z => -y.1 + z
  let v := fun z => u (f z) + (y.2 + m (f z))
  have sy := mem_ball_zero_iff.mp hy
  have h₁ := (norm_fst_le y).trans_lt sy
  have h₂ := (norm_snd_le y).trans_lt sy
  have close (z) (hz : z ∈ ball (0 : Plane) r) : ‖f z‖ < 2*r := by
    apply (norm_add_le _ _).trans_lt
    rw [norm_neg]
    linarith [mem_ball_zero_iff.mp hz]
  have maps : MapsTo f (ball 0 r) (ball 0 δ) :=
    fun z hz => mem_ball_zero_iff.mpr ((close z hz).trans_le hrδ)
  have sf : ContDiff ℝ ∞ f := contDiff_const.add contDiff_id
  have ht (z) (hz : z ∈ ball 0 r) : |v z| ≤ 5*r := by
    have hδ : 0 < δ := by linarith
    have hu := (convex_ball (0 : Plane) δ).norm_image_sub_le_of_norm_fderiv_le
      (fun x hx => (a.smooth.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by simp))
      a.slope (mem_ball_self hδ) (maps hz)
    rw [a.zero,sub_zero,sub_zero] at hu
    have hm' := (m.le_opNorm (f z)).trans (mul_le_of_le_one_left (norm_nonneg _) hm)
    rw [← Real.norm_eq_abs]
    refine (norm_add_le _ _).trans ?_
    linarith [close z hz,norm_add_le y.2 (m (f z))]
  have image : (q ∘ f) '' ball 0 r = q '' (f '' ball 0 r) := image_comp _ _ _
  have op : IsOpen ((q ∘ f) '' ball 0 r) := by
    rw [image]
    exact a.patch.homeomorph.isOpen_image_symm_of_subset_target
      ((Homeomorph.addLeft (-y.1)).isOpenMap _ isOpen_ball) maps.image_subset
  have hq := a.patch.smooth.comp sf.contMDiff.contMDiffOn maps
  refine ⟨v,q ∘ f,⟨chart,hq,op,?_,?_⟩,?_,?_,?_,ht⟩
  · intro z hz
    rw [mem_ball_zero_iff,Prod.norm_mk,Real.norm_eq_abs]
    exact max_lt ((mem_ball_zero_iff.mp hz).trans (by linarith)) ((ht z hz).trans_lt (by linarith))
  · intro z hz
    rw [Function.comp_apply,a.patch.graph _ (maps hz),shift_apply]
    apply congrArg e
    ext <;> simp [shear,v,f]
    ring
  · simp [v,f,a.zero]
  · exact (a.smooth.comp sf.contDiffOn maps).add
      (contDiffOn_const.add (m.contDiff.comp sf).contDiffOn)
  intro k z hz
  have hb := (a.smooth.contDiffAt (isOpen_ball.mem_nhds (maps hz))).of_le
    (by simp : (k : WithTop ℕ∞) ≤ ∞)
  have hc : ContDiffAt ℝ k (fun x => y.2 + m x) (f z) := (contDiff_const.add m.contDiff).contDiffAt
  change ‖iteratedFDeriv ℝ k (fun z => (u + (fun x => y.2 + m x)) (-y.1+z)) z‖ ≤ _
  rw [iteratedFDeriv_comp_add_left,iteratedFDeriv_add_apply hb hc]
  exact (norm_add_le _ _).trans (add_le_add (a.bounds k _ (maps hz))
    (affine_bound m hm _ _ ((close z hz).le.trans hr1) (by linarith)))

def FlatWindow (s : ℕ → Sheet h) (U : Set N) (x : N) : Prop :=
  ∃ (e : OpenPartialHomeomorph Space N) (R ρ K d r : ℝ) (C : ℕ → ℝ),
    0 < R ∧ 0 < ρ ∧ 0 ≤ K ∧ 0 < d ∧ 0 < r ∧
    e 0 = x ∧ ball 0 R ⊆ e.source ∧ e '' ball 0 R ⊆ U ∧
    ContMDiffOn 𝓘(ℝ, Space) N.model ∞ e (ball 0 R) ∧
    ContMDiffOn N.model 𝓘(ℝ, Space) ∞ e.symm (e '' ball 0 R) ∧ Lower h e 1 R ∧
    ∃ᶠ n in atTop, ∀ y ∈ ball 0 r, ∀ p : (s n).S, e y = (s n).f p →
      (∀ q ∈ portion (s n) ((s n).f p) d, A (s n) q ≤ K) ∧
      ∃ (m : Slope) (W : Space → GraphIdentities.E), ‖m‖ ≤ 1 ∧
        Support.GraphCoordinates.Bounds h 1 ρ (shift e y m) W C ∧
        ∀ v, (coordD (s n) (shift e y m) p v).2 = 0

theorem wide_of_flat (dim : N.dim = 3) {s : ℕ → Sheet h} {U : Set N} {x : N}
    (flat : FlatWindow s U x) : WideGraphs s U x := by
  obtain ⟨e,R,ρ,K,d,r,C,hR,hρ,hK,hd,hr,hx,sub,reg,hf,hg,low,many⟩ := flat
  obtain ⟨δ,hδ,_,D,adapt⟩ := adapted_disks dim h hK hρ hd C
  let l := min (min (R/8) (δ/2)) (min r (1/2))
  have hl : 0 < l := by unfold l; positivity
  have h1 : 2*l ≤ 1 := by have : l ≤ 1/2 := (min_le_right _ _).trans (min_le_right _ _); linarith
  have h2 : 2*l ≤ δ := by have : l ≤ δ/2 := (min_le_left _ _).trans (min_le_right _ _); linarith
  have h3 : 6*l < R := by have : l ≤ R/8 := (min_le_left _ _).trans (min_le_left _ _); linarith
  have h4 : l ≤ r := (min_le_right _ _).trans (min_le_left _ _)
  have inc : cylinder l (6*l) ⊆ ball (0 : Space) R := by
    rintro ⟨a,b⟩ ⟨ha,hb⟩
    rw [mem_ball_zero_iff,Prod.norm_mk,Real.norm_eq_abs]
    exact max_lt ((mem_ball_zero_iff.mp ha).trans (by linarith)) ((abs_lt.mpr hb).trans h3)
  let B : Box N := ⟨e,l,6*l,5*l,hl,by positivity,by linarith,inc.trans sub,hf.mono inc,
    hg.mono (image_mono inc)⟩
  let cost := fun a : ℝ => if ha : 0 < a then (uniform_area ha).choose else 0
  have volume {s : Sheet h} {u : Plane → ℝ} {q : Plane → s.S}
      (p : Patch s e R l u q) (a) (ha : 0 < a) (hal : a ≤ l) (P : ChartPartition s.S) :
      ENNReal.ofReal (cost a) ≤ area s P (q '' ball 0 a) := by
    rw [show cost a = _ from dite_eq_left ha]
    simpa only [one_pow,div_one] using (uniform_area ha).choose_spec.2
      (p.restrict hal) one_pos low P
  refine ⟨B,l,fun k => D k + 2,cost,hx,(image_mono inc).trans reg,hl,
    show l ≤ 6*l by linarith,?_,?_⟩
  · intro a ha _
    simp only [cost,dite_eq_left ha]
    exact (uniform_area ha).choose_spec.1
  apply many.mono
  rintro n hn z hz y hy ⟨p,hp⟩
  have ht : (z,y) ∈ ball (0 : Space) l := by
    rw [mem_ball_zero_iff,Prod.norm_mk,Real.norm_eq_abs]
    exact max_lt (mem_ball_zero_iff.mp (ball_subset_ball (half_lt_self hl).le hz)) (abs_lt.mpr hy)
  obtain ⟨bound,m,W,hm,hw,hor⟩ := hn _ (ball_subset_ball h4 ht) p hp.symm
  have h0 : shift e (z,y) m 0 = (s n).f p := by rw [shift_apply,map_zero,add_zero]; exact hp.symm
  obtain ⟨u,q,a⟩ := adapt (s n) p _ W hw h0 hor bound
  obtain ⟨v,j,patch,eq,smooth,bounds,height⟩ := a.move ⟨sub,hf,hg⟩ hm hl h1 h2 h3 ht
  exact ⟨v,j,⟨smooth,bounds,fun w hw => abs_le.mp (height w hw),patch.smooth.continuousOn,
    patch.opened,patch.graph,volume patch l hl le_rfl⟩,eq,volume patch⟩

end IndexGeometry.GEO12.SheetExtraction

end

noncomputable section
open Metric Filter TopologicalSpace Set
open scoped Manifold ContDiff Topology
namespace IndexGeometry.GEO12.SheetExtraction
open Geometry GraphPeak GraphIdentities
variable {N : Manifold} {h : RiemannianMetric N} {B : Box N}
namespace Tensors
abbrev EndSpace := Space →L[ℝ] Space
abbrev Param := Space × EndSpace × EndSpace

def point (q : Param × Space) := q.1.1 + q.1.2.1 q.2

def transform (T : Tensors h B) (q : Param × Space) : E :=
  let A := q.1.2.1
  let W := T.W (point q)
  (W.1.bilinearComp A A,(ContinuousLinearMap.compL ℝ Space Space Space q.1.2.2).comp
    (W.2.bilinearComp A A))

theorem smooth_transform (T : Tensors h B) :
    ContDiffOn ℝ ∞ T.transform (point ⁻¹' region B) := by
  have hp : ContDiff ℝ ∞ point := by unfold point; fun_prop
  have hw := T.smooth.comp hp.contDiffOn (show MapsTo point (point ⁻¹' region B) (region B)
    from fun _ h => h)
  have hv (v : Space) : ContDiffOn ℝ ∞ (fun q : Param × Space => q.1.2.1 v) (point ⁻¹' region B) :=
    contDiffOn_fst.snd.fst.clm_apply contDiffOn_const
  apply ContDiffOn.prodMk
  · exact contDiffOn_clm_apply.mpr fun v => contDiffOn_clm_apply.mpr fun w =>
      (hw.fst.clm_apply (hv v)).clm_apply (hv w)
  exact contDiffOn_clm_apply.mpr fun v => contDiffOn_clm_apply.mpr fun w =>
    contDiffOn_fst.snd.snd.clm_apply ((hw.snd.clm_apply (hv v)).clm_apply (hv w))

def par (y : Space) (A : Space ≃L[ℝ] Space) : Param :=
  (y,A.toContinuousLinearMap,A.symm.toContinuousLinearMap)

set_option maxHeartbeats 600000
theorem around {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
    (p : X) {U : Set (X × Space)} (ho : IsOpen U) (h0 : (p,0) ∈ U)
    {F : X × Space → Y} (hs : ContDiffOn ℝ ∞ F U)
    :
    ∃ (r : ℝ) (C : ℕ → ℝ), 0 < r ∧ ∀ a ∈ ball p r, ∀ z ∈ ball (0 : Space) r,
      (a,z) ∈ U ∧
      (∀ k, ‖iteratedFDeriv ℝ k (fun t => F (a,t)) z‖ ≤ C k) ∧
      dist (F (a,z)) (F (p,0)) < 1/2 := by
  have ct := hs.continuousOn.continuousAt (ho.mem_nhds h0)
  have nh := inter_mem (ho.mem_nhds h0)
    (ct (ball_mem_nhds _ (by norm_num : (0:ℝ) < 1/2)))
  obtain ⟨r,hr,sub⟩ := nhds_basis_closedBall.mem_iff.mp nh
  have hj := (Support.GraphCoordinates.regular_of_joint ho hs continuous_id).2
  choose C hC using fun k => (isCompact_closedBall (p,0) r).exists_bound_of_continuousOn
    ((hj k).mono (sub.trans inter_subset_left))
  refine ⟨r,C,hr,?_⟩
  intro a ha z hz
  have incl : (a,z) ∈ closedBall (p,0) r := by
    rw [mem_closedBall,Prod.dist_eq]
    exact (max_lt (mem_ball.mp ha) (mem_ball.mp hz)).le
  exact ⟨(sub incl).1,fun k => hC k (a,z) incl, mem_ball.mp (sub incl).2⟩

theorem param_bounds (T : Tensors h B) (p : Param) (hp : p.1 ∈ region B)
    (orth : ∀ v : Space, (T.W p.1).1 (p.2.1 v) (p.2.1 v) = inner ℝ v.1 v.1 + v.2*v.2) :
    ∃ (r : ℝ) (C : ℕ → ℝ), 0 < r ∧ ∀ a ∈ ball p r, ∀ z ∈ ball (0 : Space) r,
      point (a,z) ∈ region B ∧
      (∀ k, ‖iteratedFDeriv ℝ k (fun t => T.transform (a,t)) z‖ ≤ C k) ∧
      ∀ v, ‖v‖^2 ≤ 4 * (T.transform (a,z)).1 v v ∧
        (T.transform (a,z)).1 v v ≤ 4 * ‖v‖^2 := by
  let U := point ⁻¹' region B
  have ho : IsOpen U := (region_open B).preimage (show Continuous point by unfold point; fun_prop)
  have h0 : (p,0) ∈ U := by simpa [U,point] using hp
  obtain ⟨r,C,hr,H⟩ := around p ho h0 T.smooth_transform
  refine ⟨r,C,hr,?_⟩
  intro a ha z hz
  obtain ⟨reg,bnd,near⟩ := H a ha z hz
  refine ⟨reg,bnd,Support.GraphCoordinates.compare (z := T.transform (a,z)) (z₀ := T.transform (p,0)) ?_ ?_⟩
  · exact lt_of_eq_of_lt (dist_eq_norm (T.transform (a,z)) (T.transform (p,0))).symm near
  intro v
  change (T.W (point (p,0))).1 (p.2.1 v) (p.2.1 v) = _
  rw [show point (p,0) = p.1 by simp [point]]
  exact orth v

theorem bounds (T : Tensors h B) (p : Param) (hp : p.1 ∈ region B)
    (orth : ∀ v : Space, (T.W p.1).1 (p.2.1 v) (p.2.1 v) = inner ℝ v.1 v.1 + v.2*v.2) :
    ∃ (r : ℝ) (C : ℕ → ℝ), 0 < r ∧ ∀ y A, par y A ∈ ball p r →
      Support.GraphCoordinates.Bounds h 1 r (SheetFrames.affine B.e y A)
        (fun t => T.transform (par y A,t)) C := by
  obtain ⟨r,C,hr,H⟩ := T.param_bounds p hp orth
  refine ⟨r,C,hr,?_⟩
  intro y A ha
  let f := fun z => y + A z
  let k := fun z => A.symm (-y + z)
  let c := SheetFrames.affine B.e y A
  have m : MapsTo f (ball 0 r) (region B) := fun _ hz => (H _ ha _ hz).1
  have sf : ContDiff ℝ ∞ f := contDiff_const.add A.contDiff
  have sk : ContDiff ℝ ∞ k := A.symm.contDiff.comp (contDiff_const.add contDiff_id)
  have deriv (z) (hz : z ∈ ball 0 r) (v : Space) :
      mfderiv 𝓘(ℝ, Space) N.model c z v =
      mfderiv 𝓘(ℝ, Space) N.model B.e (f z) (A v) := by
    have he := (B.forward.contMDiffAt ((region_open B).mem_nhds (m hz))).mdifferentiableAt (by simp)
    have d := mfderiv_comp_apply z he (sf.differentiable (by simp) z).mdifferentiableAt v
    rw [mfderiv_eq_fderiv,show fderiv ℝ f z = A.toContinuousLinearMap from
      (A.hasFDerivAt.const_add y).fderiv] at d
    exact d
  refine ⟨fun z hz => ⟨trivial,B.sub (m hz)⟩,B.forward.comp sf.contMDiff.contMDiffOn m,
    ?_,?_,fun k z hz => (H _ ha z hz).2.1 k,?_,?_,
    fun z hz v => ((H _ ha z hz).2.2 v).1,fun z hz v => ((H _ ha z hz).2.2 v).2⟩
  · change ContMDiffOn N.model 𝓘(ℝ, Space) ∞ (k ∘ B.e.symm) _
    apply sk.contMDiff.comp_contMDiffOn
    exact B.backward.mono (by rintro _ ⟨z,hz,rfl⟩; exact ⟨_,m hz,rfl⟩)
  · exact T.smooth_transform.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun _ hz => m hz)
  · intro z hz v w
    change _ = scaledMetric h 1 c v w z
    rw [scaledMetric,one_pow,one_mul,deriv z hz,deriv z hz]
    exact (T.laws _ (m hz)).metric (A v) (A w)
  intro z hz l v w
  let L := l.comp A.symm.toContinuousLinearMap
  let φ := fun u => l (k u)
  have d : fderiv ℝ φ = fun _ => L := by
    funext u
    exact (L.hasFDerivAt.comp u ((hasFDerivAt_id u).const_add (-y))).fderiv
  have e := (T.laws _ (m hz)).hess univ isOpen_univ trivial φ
    (l.contDiff.comp sk).contDiffOn (A v) (A w)
  rw [d,fderiv_const_apply] at e
  dsimp only at e ⊢
  change _ = Hess h (φ ∘ B.e.symm) (B.e (f z))
    (mfderiv 𝓘(ℝ, Space) N.model c z v) (mfderiv 𝓘(ℝ, Space) N.model c z w)
  rw [deriv z hz,deriv z hz,e]
  rw [zero_apply,zero_apply,zero_add]
  rfl
end Tensors
end IndexGeometry.GEO12.SheetExtraction

end

noncomputable section
open Metric Filter TopologicalSpace Set
open scoped Manifold ContDiff Topology
namespace IndexGeometry.GEO12.SheetExtraction
open Geometry GraphPeak Tensors
variable {N : Manifold} {h : RiemannianMetric N} {B : Box N}

def NormalWindow (s : ℕ → Sheet h) (x : N) : Prop :=
  ∃ (B : Box N) (T : Tensors h B), B.e 0 = x ∧
    (∀ v : Space, (T.W 0).1 v v = inner ℝ v.1 v.1 + v.2*v.2) ∧
    ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ ∃ᶠ n in atTop, ∀ y ∈ ball 0 r,
      ∀ p : (s n).S, B.e y = (s n).f p →
        ∃ m : Slope, ‖m‖ < ε ∧ ∀ v, (coordD (s n) B.e p v).2 = m (coordD (s n) B.e p v).1

theorem shift_horizontal {s : Sheet h} {y : Space} {x : N} {R : ℝ}
    {e : OpenPartialHomeomorph Space N} (c : SheetFrames.Centered h x e R)
    (hy : y ∈ ball 0 R) {p : s.S} (he : e y = s.f p) {m : Slope}
    (hor : ∀ v, (coordD s e p v).2 = m (coordD s e p v).1) (v) :
    (coordD s (shift e y m) p v).2 = 0 := by
  change (SheetFrames.D s (SheetFrames.affine e y (shear m)) p v).2 = 0
  rw [Support.changeD N h x e R c y hy s p he]
  exact sub_eq_zero.mpr (hor v)

theorem shear_cont : Continuous (fun a : Space × Slope => par a.1 (shear a.2)) := by
  suffices ContDiff ℝ ∞ (fun a : Space × Slope => par a.1 (shear a.2)) from this.continuous
  rw [← contDiffOn_univ]
  apply ContDiffOn.prodMk contDiffOn_fst
  apply ContDiffOn.prodMk
  · apply contDiffOn_clm_apply.mpr
    intro v
    exact contDiffOn_const.prodMk (contDiffOn_const.add (contDiffOn_snd.clm_apply contDiffOn_const))
  apply contDiffOn_clm_apply.mpr
  intro v
  exact contDiffOn_const.prodMk (contDiffOn_const.sub (contDiffOn_snd.clm_apply contDiffOn_const))

set_option maxHeartbeats 800000
/-- The product norm on the chart gives a cylinder inside the centered ball.
Keep the very same chart when constructing its metric and Hessian tensors. -/
theorem centered_tensors (closed : Closed N) {x : N} {R : ℝ}
    {e : OpenPartialHomeomorph Space N} (c : SheetFrames.Centered h x e R) :
    ∃ (B : Box N) (T : Tensors h B), B.e = e ∧
      ∀ v : Space, (T.W 0).1 v v = inner ℝ v.1 v.1 + v.2*v.2 := by
  obtain ⟨hr,_,sub,hf,hg,orth⟩ := c
  have inc : cylinder R R ⊆ ball (0 : Space) R := by
    rintro ⟨z,t⟩ ⟨hz,ht⟩
    rw [mem_ball_zero_iff,Prod.norm_mk,Real.norm_eq_abs]
    exact max_lt (mem_ball_zero_iff.mp hz) (abs_lt.mpr ht)
  let B : Box N := ⟨e,R,R,0,hr,hr,hr,inc.trans sub,hf.mono inc,hg.mono (image_mono inc)⟩
  obtain ⟨T⟩ := tensors_exist closed h B
  have hz : (0 : Space) ∈ region B := ⟨mem_ball_self B.hR,neg_lt_zero.mpr B.ha,B.ha⟩
  refine ⟨B,T,rfl,fun v => ?_⟩
  rw [(T.laws _ hz).metric]
  have hv := orth v
  rw [scaledMetric,one_pow,one_mul] at hv
  exact hv

/-- A single metric comparison controls the area estimate and the distance
from a moving center to the origin of the fixed chart. -/
theorem Tensors.metric_bounds (T : Tensors h B)
    (orth : ∀ v : Space, (T.W 0).1 v v = inner ℝ v.1 v.1 + v.2*v.2) :
    ∃ t > 0, ∀ y ∈ ball (0 : Space) t, y ∈ region B ∧
      (∀ v, ‖v‖^2 ≤ 4 * scaledMetric h 1 B.e v v y) ∧
      distance h (B.e 0) (B.e y) ≤ ENNReal.ofReal (2 * ‖y‖) := by
  have hz : (0 : Space) ∈ region B := ⟨mem_ball_self B.hR,neg_lt_zero.mpr B.ha,B.ha⟩
  let i := par 0 (ContinuousLinearEquiv.refl ℝ Space)
  obtain ⟨t,_,ht,base⟩ := T.param_bounds i hz orth
  have met (y : Space) (hy : y ∈ ball 0 t) : y ∈ region B ∧
      ∀ v, ‖v‖^2 ≤ 4 * scaledMetric h 1 B.e v v y ∧ scaledMetric h 1 B.e v v y ≤ 4 * ‖v‖^2 := by
    obtain ⟨reg,_,comp⟩ := base i (mem_ball_self ht) y hy
    have eq : point (i,y) = y := zero_add _
    rw [eq] at reg
    refine ⟨reg,fun v => ?_⟩
    rw [scaledMetric,one_pow,one_mul,← (T.laws y reg).metric]
    have e := comp v
    unfold transform at e
    rw [eq] at e
    exact e
  have inc : ball 0 t ⊆ region B := fun y hy => (met y hy).1
  refine ⟨t,ht,fun y hy => ⟨inc hy,fun v => ((met y hy).2 v).1,?_⟩⟩
  simpa only [div_one] using radial_distance (h := h) one_pos (B.forward.mono inc)
    (fun z hz v => ((met z hz).2 v).2) hy

theorem nearby_bound {t : Sheet h} {b K : ℝ} {x : N} {p : t.S} {y : Space}
    (hb : 0 < b) (bound : ∀ q ∈ portion t x b, A t q ≤ K)
    (hd : distance h x (t.f p) ≤ ENNReal.ofReal (2 * ‖y‖)) (hy : ‖y‖ < b/4) :
    ∀ q ∈ portion t (t.f p) (b/2), A t q ≤ max K 0 := by
  intro q hq
  apply le_trans (bound q _) (le_max_left _ _)
  have hdist := hd.trans_lt (ENNReal.ofReal_lt_ofReal_iff (half_pos hb) |>.mpr (by linarith))
  have ht := (triangle h x (t.f p) (t.f q)).trans_lt
    (ENNReal.add_lt_add hdist (show distance h (t.f p) (t.f q) < ENNReal.ofReal (b/2) from hq))
  rw [← ENNReal.ofReal_add (half_pos hb).le (half_pos hb).le,add_halves] at ht
  exact ht

/-- Near a limiting orthonormal frame, translation and both linear coordinate
maps vary in a fixed neighborhood of the limiting parameters. The adapted
graph estimate therefore gives uniform disks along the given subsequence. -/
theorem disk_supply (dim : N.dim = 3) (closed : Closed N) {s : ℕ → Sheet h}
    {U : Set N} {x : N} (hk : LocalBounds s U) (hx : x ∈ U) :
    SheetPlaneSelection.DiskSupply h s x := by
  intro e R c σ hσ y hy p a L ha hL hadapt
  obtain ⟨B,T,rfl,orth⟩ := centered_tensors closed c
  have hz : (0 : Space) ∈ region B := ⟨mem_ball_self B.hR,neg_lt_zero.mpr B.ha,B.ha⟩
  let j := par 0 L
  have jo : ∀ v : Space, (T.W j.1).1 (j.2.1 v) (j.2.1 v) = inner ℝ v.1 v.1 + v.2*v.2 :=
    fun v => (orth (L v)).trans (hL v)
  obtain ⟨ρ,C,hρ,H⟩ := T.bounds j hz jo
  have hpar : Tendsto (fun n => par (y n) (a n)) atTop (𝓝 j) :=
    hy.prodMk_nhds (ha.1.prodMk_nhds ha.2)
  obtain ⟨b,K,hb,event⟩ := hk x hx
  obtain ⟨t,ht,met⟩ := T.metric_bounds orth
  obtain ⟨δ,hδ,_,D,adapt⟩ := adapted_disks dim h (le_max_right K 0) hρ (half_pos hb) C
  refine ⟨δ,hδ,D,?_⟩
  filter_upwards [hσ.tendsto_atTop.eventually event, hadapt,
    hy.eventually (ball_mem_nhds 0 ht), hy.eventually (ball_mem_nhds 0 (show 0 < b/4 by positivity)),
    hpar.eventually (ball_mem_nhds j hρ)] with n bound hn ht' hyb hj
  have hp := hn.2.1
  have center : SheetFrames.affine B.e (y n) (a n) 0 = (s (σ n)).f (p n) := by
    change B.e (y n + a n 0) = _
    rw [map_zero,add_zero,hp]
  have hd := (met _ ht').2.2
  rw [c.2.1,hp] at hd
  have bd := nearby_bound hb bound hd (mem_ball_zero_iff.mp hyb)
  obtain ⟨u,q,disk⟩ := adapt (s (σ n)) (p n) _ _ (H _ _ hj) center hn.2.2.2 bd
  refine ⟨u,q,disk.smooth,disk.zero,disk.flat,
    fun z hz => ⟨disk.slope z hz,fun k => disk.bounds k z hz⟩,
    disk.patch.smooth.continuousOn,disk.patch.opened,fun z hz => ⟨?_,disk.patch.graph z hz⟩⟩
  exact (disk.patch.chart.sub (disk.patch.inside z hz)).2

theorem normal_window (dim : N.dim = 3) (closed : Closed N) {s : ℕ → Sheet h}
    {U : Set N} {x : N} (hk : LocalBounds s U) (hx : x ∈ U) : NormalWindow s x := by
  obtain ⟨e,R,c,cone⟩ := Support.sheetPlaneSelection N dim closed h s x (disk_supply dim closed hk hx)
  obtain ⟨B,T,rfl,orth⟩ := centered_tensors closed c
  exact ⟨B,T,c.2.1,orth,cone⟩

theorem flat_of_normal {s : ℕ → Sheet h} {U : Set N} {x : N} (ho : IsOpen U)
    (hk : LocalBounds s U) (hx : x ∈ U) (win : NormalWindow s x) : FlatWindow s U x := by
  obtain ⟨B,T,h0,orth,cone⟩ := win
  have hz : (0 : Space) ∈ region B := ⟨mem_ball_self B.hR,neg_lt_zero.mpr B.ha,B.ha⟩
  obtain ⟨t,ht,met⟩ := T.metric_bounds orth
  have ct := B.forward.continuousOn.continuousAt ((region_open B).mem_nhds hz)
  obtain ⟨R,hR,sub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (ball_mem_nhds (0 : Space) ht) (ct (ho.mem_nhds (h0.symm ▸ hx : B.e 0 ∈ U))))
  have reg : ball 0 R ⊆ region B := fun y hy => (met y (sub hy).1).1
  let j := par 0 (shear 0)
  have jo : ∀ v : Space, (T.W j.1).1 (j.2.1 v) (j.2.1 v) = inner ℝ v.1 v.1 + v.2*v.2 := by
    intro v
    change (T.W 0).1 (shear 0 v) (shear 0 v) = _
    simpa [shear] using orth v
  obtain ⟨ρ,C,hρ,H⟩ := T.bounds j hz jo
  obtain ⟨ε,hε,near⟩ := Metric.continuousAt_iff.mp (shear_cont.continuousAt (x := 0)) ρ hρ
  obtain ⟨r,hr,many⟩ := cone (min ε 1) (by positivity)
  obtain ⟨b,K,hb,event⟩ := hk x hx
  let l := min (min R r) (min ε (b/4))
  have hl : 0 < l := by unfold l; positivity
  have hf := B.forward.mono reg
  have c : SheetFrames.Centered h x B.e R := by
    refine ⟨hR,h0,reg.trans B.sub,hf,B.backward.mono (image_mono reg),fun v => ?_⟩
    rw [scaledMetric,one_pow,one_mul,← (T.laws _ hz).metric,orth]
  refine ⟨B.e,R,ρ,max K 0,b/2,l,C,hR,hρ,le_max_right _ _,half_pos hb,hl,h0,reg.trans B.sub,
    image_subset_iff.mpr (sub.trans inter_subset_right),hf,B.backward.mono (image_mono reg),
    fun y hy => (met y (sub hy).1).2.1,?_⟩
  apply (many.and_eventually event).mono
  rintro n ⟨hn,bound⟩ y hy p hp
  rw [mem_ball_zero_iff] at hy
  obtain ⟨⟨hY,hyr⟩,hye,hyb⟩ := (show (‖y‖ < R ∧ ‖y‖ < r) ∧ ‖y‖ < ε ∧ ‖y‖ < b/4 by
    simpa only [l,lt_min_iff] using hy)
  have hmem := mem_ball_zero_iff.mpr hY
  obtain ⟨m,hm,hor⟩ := hn y (mem_ball_zero_iff.mpr hyr) p hp
  have hpar : par y (shear m) ∈ ball j ρ := by
    apply near (x := (y,m))
    rw [dist_zero_right,Prod.norm_mk]
    exact max_lt hye (lt_min_iff.mp hm).1
  have hd := (met y (sub hmem).1).2.2
  rw [h0,hp] at hd
  exact ⟨nearby_bound hb bound hd hyb,m,_,(lt_min_iff.mp hm).2.le,
    H y (shear m) hpar,shift_horizontal c hmem hp hor⟩

theorem extraction_of_normal_windows
    (win : ∀ (N : Manifold), N.dim = 3 → Closed N → ∀ (h : RiemannianMetric N)
      (s : ℕ → Sheet h) (U : Set N), IsOpen U → BoundedArea s → LocalBounds s U →
      ∀ x ∈ U, NormalWindow s x) : extraction :=
  extraction_of_wide_graphs fun N dim hc h s U ho ha hk x hx =>
    wide_of_flat dim (flat_of_normal ho hk hx (win N dim hc h s U ho ha hk x hx))

end IndexGeometry.GEO12.SheetExtraction

namespace IndexGeometry.GEO12.Support

/-- Smooth convergence, including multiplicities, on the open set of locally
uniform curvature control in D03.06. -/
theorem sheetExtraction : SheetExtraction.extraction :=
  SheetExtraction.extraction_of_normal_windows fun _ dim closed _ _ _ _ _ hk _ hx =>
    SheetExtraction.normal_window dim closed hk hx

end IndexGeometry.GEO12.Support
