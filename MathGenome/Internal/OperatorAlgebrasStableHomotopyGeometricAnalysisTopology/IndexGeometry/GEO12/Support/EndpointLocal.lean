import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.EndpointLocal
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.HigherHolder
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.Calculus.ContDiff.Bounds

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace IndexGeometry.GEO12.Parabolic.C06_05
open Systems Sobolev IndexGeometry.GEO12.Localization Localization.Bundle Localization.Charts
namespace Local
variable {M : Manifold} {K : Type} [RCLike K] {E : SmoothBundle M K}
  {F H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- The smoothness domain is D × I. Only the subset P is tested for uniform bounds. -/
structure Box (M : Manifold) where
  D : Set (X M)
  I : Set ℝ
  P : Set (X M × ℝ)
  op : IsOpen D
  ui : UniqueDiffOn ℝ I
  sub : P ⊆ D ×ˢ I

variable {b : Box M} {n k : ℕ} {f g : X M × ℝ → F}

def Box.U (b : Box M) := b.D ×ˢ b.I
lemma Box.ud (b : Box M) : UniqueDiffOn ℝ b.U := b.op.uniqueDiffOn.prod b.ui

def dir (b : Box M) (e : X M × ℝ) (f : X M × ℝ → F) :=
  fun p => fderivWithin ℝ f b.U p e

def cost (e : X M × ℝ) : ℕ := if e.2 = 0 then 0 else 1

/-- Control all words of at most k directional derivatives containing at most n time derivatives. The other directions are arbitrary fixed spatial vectors. -/
def Bit (b : Box M) : ℕ → ℕ → (X M × ℝ → F) → Prop
  | 0, _, f => ContDiffOn ℝ ∞ f b.U ∧ ∃ C, ∀ p ∈ b.P, ‖f p‖ ≤ C
  | k+1, n, f => Bit b k n f ∧ ∀ e : X M × ℝ,
    (e.2 = 0 ∨ e = (0,1)) → cost (M := M) e ≤ n →
    Bit b k (n-cost (M := M) e) (dir b e f)

def Good (b : Box M) (n : ℕ) (f : X M × ℝ → F) := ∀ k, Bit b k n f

lemma Bit.base (h : Bit b k n f) : ContDiffOn ℝ ∞ f b.U ∧ ∃ C, ∀ p ∈ b.P, ‖f p‖ ≤ C := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih h.1

lemma Bit.congr (h : Bit b k n f) (he : EqOn g f b.U) : Bit b k n g := by
  induction k generalizing n f g with
  | zero =>
    obtain ⟨hs,C,hC⟩ := h.base
    exact ⟨hs.congr he,C,fun p hp => by rw [he (b.sub hp)]; exact hC p hp⟩
  | succ k ih =>
    refine ⟨ih h.1 he,fun e a c => ih (h.2 e a c) ?_⟩
    intro p hp
    unfold dir
    rw [fderivWithin_congr he (he hp)]

lemma Bit.pair {w : X M × ℝ → H} (h : Bit b k n f) (hw : Bit b k n w) :
    Bit b k n (fun p => (f p,w p)) := by
  induction k generalizing n f w with
  | zero =>
    obtain ⟨hs,C,hC⟩ := h.base
    obtain ⟨ht,L,hL⟩ := hw.base
    exact ⟨hs.prodMk ht,max C L,fun p hp => by
      rw [Prod.norm_def]; exact max_le_max (hC p hp) (hL p hp)⟩
  | succ k ih =>
    refine ⟨ih h.1 hw.1,fun e a c => (ih (h.2 e a c) (hw.2 e a c)).congr ?_⟩
    intro p hp
    unfold dir
    rw [(((h.base.1.differentiableOn (by simp) p hp).hasFDerivWithinAt).prodMk
      (hw.base.1.differentiableOn (by simp) p hp).hasFDerivWithinAt).fderivWithin (b.ud p hp)]
    rfl

/-- Differentiate a composition by applying the smooth map (z,w) ↦ Dφ(z)w to the pair of the input and its directional derivative. Only the first factor needs compact containment in the domain of φ. -/
lemma Bit.comp [FiniteDimensional ℝ F] (h : Bit b k n f) {U L : Set F} {φ : F → H}
    (ho : IsOpen U) (hs : ContDiffOn ℝ ∞ φ U) (hm : MapsTo f b.U U)
    (hc : IsCompact L) (hl : L ⊆ U) (hr : MapsTo f b.P L) :
    Bit b k n (φ ∘ f) := by
  induction k generalizing F n with
  | zero =>
    obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn (hs.continuousOn.mono hl)
    exact ⟨hs.comp h.base.1 hm,C,fun p hp => hC _ (hr hp)⟩
  | succ k ih =>
    refine ⟨ih h.1 ho hs hm hc hl hr,?_⟩
    intro e a c
    have hd := h.2 e a c
    obtain ⟨C,hC⟩ := hd.base.2
    have hd' : Bit b k (n-cost (M := M) e) f := by
      have lower {j m l : ℕ} {u : X M × ℝ → F} (z : Bit b j m u) (le : l ≤ m) : Bit b j l u := by
        induction j generalizing m l u with
        | zero => exact z
        | succ j rec => exact ⟨rec z.1 le,fun v a' c' =>
            rec (z.2 v a' (c'.trans le)) (Nat.sub_le_sub_right le _)⟩
      exact lower h.1 (Nat.sub_le _ _)
    let ψ := fun z : F × F => fderiv ℝ φ z.1 z.2
    have hp : ContDiffOn ℝ ∞ ψ (U ×ˢ univ) :=
      ((hs.fderiv_of_isOpen ho (by simp : (∞ : ℕ∞ω)+1 ≤ (∞ : ℕ∞ω))).comp
        contDiffOn_fst (fun _ hz => hz.1)).clm_apply contDiffOn_snd
    apply (ih (hd'.pair hd) (ho.prod isOpen_univ) hp (fun _ hz => ⟨hm hz,trivial⟩)
      (hc.prod (isCompact_closedBall (0 : F) C)) (prod_mono hl (subset_univ _))
      (fun p hz => ⟨hr hz, by simpa using hC p hz⟩)).congr
    intro p hz
    unfold dir
    rw [(((hs.contDiffAt (ho.mem_nhds (hm hz))).differentiableAt (by simp)).hasFDerivAt.comp_hasFDerivWithinAt p
      (h.base.1.differentiableOn (by simp) p hz).hasFDerivWithinAt).fderivWithin (b.ud p hz)]
    rfl

lemma Good.smooth (h : Good b n f) : ContDiffOn ℝ ∞ f b.U := (h 0).base.1
lemma Good.congr (h : Good b n f) (he : EqOn g f b.U) : Good b n g :=
  fun k => (h k).congr he
lemma Good.pair {w : X M × ℝ → H} (h : Good b n f) (hw : Good b n w) :
    Good b n (fun p => (f p,w p)) := fun k => (h k).pair (hw k)
lemma Good.map [FiniteDimensional ℝ F] (h : Good b n f) {φ : F → H}
    (hs : ContDiff ℝ ∞ φ) : Good b n (fun p => φ (f p)) := by
  obtain ⟨C,hC⟩ := (h 0).base.2
  exact fun k => (h k).comp isOpen_univ hs.contDiffOn (mapsTo_univ _ _)
    (isCompact_closedBall 0 C) (subset_univ _) (fun p hp => by simpa using hC p hp)
lemma Good.add [FiniteDimensional ℝ F] (h : Good b n f) (hg : Good b n g) :
    Good b n (fun p => f p + g p) :=
  (h.pair hg).map (φ := fun z => z.1 + z.2) (by fun_prop)
lemma Good.mul {v w : X M × ℝ → K} (h : Good b n v) (hw : Good b n w) :
    Good b n (fun p => v p * w p) :=
  (h.pair hw).map (φ := fun z => z.1 * z.2) (by fun_prop)

lemma constant (b : Box M) (n : ℕ) (x : F) : Good b n (fun _ => x) := by
  intro k
  induction k generalizing n x with
  | zero => exact ⟨contDiffOn_const,‖x‖,fun _ _ => le_rfl⟩
  | succ k ih =>
    refine ⟨ih n x,fun e _ _ => (ih _ 0).congr ?_⟩
    intro p hp
    simp [dir]

lemma goodSum [FiniteDimensional ℝ F] {ι : Type} [Fintype ι] {v : ι → X M × ℝ → F}
    (h : ∀ i, Good b n (v i)) : Good b n (fun p => ∑ i, v i p) := by
  classical
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty => simpa using constant b n (0 : F)
  | insert i s hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih

lemma goodPi [FiniteDimensional ℝ F] {ι : Type} [Fintype ι] {v : X M × ℝ → ι → F}
    (h : ∀ i, Good b n (fun p => v p i)) : Good b n v := by
  classical
  let L (i : ι) := (LinearMap.single ℝ (fun _ : ι => F) i).toContinuousLinearMap
  apply (goodSum (v := fun i p => L i (v p i)) fun i => (h i).map (L i).contDiff).congr
  intro p _
  funext j
  simp [L,Finset.sum_apply,Pi.single_apply]

def dx (e : X M) (f : X M × ℝ → F) := fun p : X M × ℝ =>
  fderiv ℝ (fun y => f (y,p.2)) p.1 e

lemma dir_x (h : ContDiffOn ℝ ∞ f b.U) (e : X M) :
    EqOn (dx (M := M) e f) (dir b (e,0) f) b.U := by
  intro p hp
  have d := (h.differentiableOn (by simp) p hp).hasFDerivWithinAt
  have q := (d.comp p.1 (hasFDerivAt_prodMk_left p.1 p.2).hasFDerivWithinAt
    (show MapsTo (fun x => (x,p.2)) b.D b.U from fun _ hy => ⟨hy,hp.2⟩)).hasFDerivAt
      (b.op.mem_nhds hp.1)
  exact congrArg (fun L : X M →L[ℝ] F => L e) q.fderiv

lemma Good.space (h : Good b n f) (e : X M) : Good b n (dx (M := M) e f) := by
  intro k
  apply Bit.congr _ (dir_x h.smooth e)
  simpa [cost] using (h (k+1)).2 (e,0) (Or.inl rfl) (by simp [cost])

lemma Good.time (h : Good b (n+1) f) : Good b n (dir b (0,1) f) := by
  intro k
  simpa [cost] using (h (k+1)).2 (0,1) (Or.inr rfl) (by simp [cost])

lemma dir_smooth (h : ContDiffOn ℝ ∞ f b.U) (e : X M × ℝ) :
    ContDiffOn ℝ ∞ (dir b e f) b.U :=
  (h.fderivWithin b.ud (by simp : (∞ : ℕ∞ω)+1 ≤ (∞ : ℕ∞ω))).clm_apply contDiffOn_const

lemma dir_comm (hd : b.U ⊆ closure (interior b.U)) (h : ContDiffOn ℝ ∞ f b.U)
    (e v : X M × ℝ) :
    EqOn (dir b e (dir b v f)) (dir b v (dir b e f)) b.U := by
  intro p hp
  have q := ((h.fderivWithin b.ud (by simp : (∞ : ℕ∞ω)+1 ≤ (∞ : ℕ∞ω))).differentiableOn
    (by simp) p hp).hasFDerivWithinAt
  have he (u w : X M × ℝ) : dir b u (dir b w f) p =
      fderivWithin ℝ (fderivWithin ℝ f b.U) b.U p u w := by
    unfold dir
    exact congrArg (fun L : X M × ℝ →L[ℝ] F => L u) (((ContinuousLinearMap.apply ℝ F w).hasFDerivAt.comp_hasFDerivWithinAt p q).fderivWithin (b.ud p hp))
  rw [he,he]
  exact (h p hp).isSymmSndFDerivWithinAt (by simp) b.ud (hd hp) hp e v


def Norms (b : Box M) (f : X M × ℝ → F) : Prop :=
  ∀ k : ℕ, ∃ C, ∀ p ∈ b.P, ‖iteratedFDeriv ℝ k (fun y => f (y,p.2)) p.1‖ ≤ C

lemma slice (h : ContDiffOn ℝ ∞ f b.U) {p : X M × ℝ} (hp : p ∈ b.U) :
    ContDiffAt ℝ ∞ (fun y => f (y,p.2)) p.1 :=
  (h.comp (f := fun y => (y,p.2)) (contDiffOn_id.prodMk contDiffOn_const)
    (show MapsTo _ b.D b.U from fun _ hy => ⟨hy,hp.2⟩)).contDiffAt (b.op.mem_nhds hp.1)

lemma Norms.congr (h : Norms b f) (he : EqOn g f b.U) : Norms b g := by
  intro k
  obtain ⟨C,hC⟩ := h k
  refine ⟨C,fun p hp => ?_⟩
  have eq : (fun y => g (y,p.2)) =ᶠ[𝓝 p.1] fun y => f (y,p.2) := by
    filter_upwards [b.op.mem_nhds (b.sub hp).1] with y hy
    exact he (show (y,p.2) ∈ b.U from ⟨hy,(b.sub hp).2⟩)
  rw [(eq.iteratedFDeriv ℝ k).eq_of_nhds]
  exact hC p hp

lemma Norms.space (h : Norms b f) (hs : ContDiffOn ℝ ∞ f b.U) (e : X M) :
    Norms b (dir b (e,0) f) := by
  apply Norms.congr _ (dir_x hs e).symm
  intro k
  obtain ⟨C,hC⟩ := h (k+1)
  let L := ContinuousLinearMap.apply ℝ F e
  refine ⟨‖L‖*C,fun p hp => ?_⟩
  have h' := (slice hs (b.sub hp)).fderiv_right (by simp : (∞ : ℕ∞ω)+1 ≤ (∞ : ℕ∞ω))
  apply (L.norm_iteratedFDeriv_comp_left h' (n := k) (by simp)).trans
  rw [norm_iteratedFDeriv_fderiv]
  exact mul_le_mul_of_nonneg_left (hC p hp) (norm_nonneg _)

lemma uniform_multilinear {ι : Type}
    (u : ι → ContinuousMultilinearMap ℝ (fun _ : Fin k => X M) F)
    (h : ∀ m, ∃ C, ∀ i, ‖u i m‖ ≤ C) : ∃ C, ∀ i, ‖u i‖ ≤ C := by
  induction k with
  | zero => simpa using h 0
  | succ k ih =>
    have z := banach_steinhaus (g := fun i => (u i).curryLeft)
      (fun x => ih (fun i => (u i).curryLeft x) fun m => h (Fin.cons x m))
    simpa using z

/-- For each spatial order, recover the multilinear operator norm bound from pointwise bounds on tuples of directions by repeated uniform boundedness. -/
lemma Good.norms (h : Good b n f) : Norms b f := by
  have aux (k : ℕ) (m : Fin k → X M) :
      ∃ C, ∀ p ∈ b.P, ‖iteratedFDeriv ℝ k (fun y => f (y,p.2)) p.1 m‖ ≤ C := by
    induction k generalizing f with
    | zero => simpa using (h 0).base.2
    | succ k ih =>
      let e := m (Fin.last k)
      obtain ⟨C,hC⟩ := ih (h.space e) (Fin.init m)
      refine ⟨C,fun p hp => ?_⟩
      let L := ContinuousLinearMap.apply ℝ F e
      have h' := (slice h.smooth (b.sub hp)).fderiv_right (by simp : (∞ : ℕ∞ω)+1 ≤ (∞ : ℕ∞ω))
      have hh := hC p hp
      change ‖iteratedFDeriv ℝ k (L ∘ fderiv ℝ (fun y => f (y,p.2))) p.1 (Fin.init m)‖ ≤ C at hh
      rw [L.iteratedFDeriv_comp_left h' (by simp : (k : ℕ∞ω) ≤ ∞)] at hh
      rw [iteratedFDeriv_succ_apply_right]
      exact hh
  intro k
  obtain ⟨C,hC⟩ := uniform_multilinear (M := M)
    (fun p : b.P => iteratedFDeriv ℝ k (fun y => f (y,p.val.2)) p.val.1)
    (fun m => by obtain ⟨C,hC⟩ := aux k m; exact ⟨C,fun p => hC p p.property⟩)
  exact ⟨C,fun p hp => hC ⟨p,hp⟩⟩

/-- The given bounds come in a prescribed order, with time derivatives taken first. Symmetry of the joint second derivative lets us commute one spatial derivative past them. -/
def Pre (b : Box M) (n : ℕ) (f : X M × ℝ → F) :=
  ∀ j ≤ n, let w := (dir b (0,1))^[j] f
           ContDiffOn ℝ ∞ w b.U ∧ Norms b w

lemma dir_congr (e : X M × ℝ) (h : EqOn f g b.U) :
    EqOn (dir b e f) (dir b e g) b.U := by
  intro p hp
  unfold dir
  rw [fderivWithin_congr h (h hp)]

lemma Pre.space (h : Pre b n f) (hd : b.U ⊆ closure (interior b.U)) (e : X M) :
    Pre b n (dir b (e,0) f) := by
  intro j hj w
  have eq : EqOn w (dir b (e,0) ((dir b (0,1))^[j] f)) b.U := by
    unfold w
    induction j with
    | zero => exact (fun _ _ => rfl)
    | succ j ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply' _ j f]
      exact (dir_congr _ (ih (by omega))).trans
        (dir_comm hd (h j (by omega)).1 _ _)
  exact ⟨(dir_smooth (h j hj).1 _).congr eq,((h j hj).2.space (h j hj).1 e).congr eq⟩

lemma Pre.good (h : Pre b n f) (hd : b.U ⊆ closure (interior b.U)) : Good b n f := by
  intro k
  induction k generalizing n f with
  | zero =>
    have h0 : ContDiffOn ℝ ∞ f b.U ∧ Norms b f := h 0 (Nat.zero_le _)
    exact ⟨h0.1,by simpa using h0.2 0⟩
  | succ k ih =>
    refine ⟨ih h,?_⟩
    rintro ⟨e,t⟩ (ht|ht) hc
    · change t = 0 at ht
      subst t
      simpa [cost] using ih (h.space hd e)
    · cases ht
      simp [cost] at hc ⊢
      apply ih
      intro j hj
      simpa only [Function.iterate_succ_apply] using h (j+1) (by omega)

lemma identity (hb : ∃ C, ∀ p ∈ b.P, ‖p‖ ≤ C) : Good b n (fun p => p) := by
  intro k
  induction k with
  | zero => exact ⟨contDiffOn_id,hb⟩
  | succ k ih =>
    refine ⟨ih,fun e _ _ => (constant b _ e k).congr ?_⟩
    intro p hp
    unfold dir
    change fderivWithin ℝ id b.U p e = e
    rw [(hasFDerivAt_id p).hasFDerivWithinAt.fderivWithin (b.ud p hp)]
    rfl

variable {G : Background E} {Q : QuasilinearData E} {c : M} {v : Path E}
def rep (c : M) (v : Path E) (p : X M × ℝ) : Vec E :=
  E.coord c ((chart c).symm p.1) (v p.2 ((chart c).symm p.1))

/-- Pass the intrinsic time derivative through a fixed frame change at the spatial point. This also works for a one-sided derivative. -/
lemma rep_time (_hd : b.D = domain E c univ) (h : ContDiffOn ℝ ∞ (rep c v) b.U) :
    EqOn (rep c (timeDerivative b.I v)) (dir b (0,1) (rep c v)) b.U := by
  intro p hp
  let x := (chart c).symm p.1
  let L := (((E.coord c x).symm.trans (E.coord x x)).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ)
  have q := (h.differentiableOn (by simp) p hp).hasFDerivWithinAt
  have dt := q.comp_hasDerivWithinAt p.2
    (((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2)).hasDerivWithinAt)
    (show MapsTo (fun t => (p.1,t)) b.I b.U from fun _ hy => ⟨hp.1,hy⟩)
  have he : HasDerivWithinAt (fun t => E.coord x x (v t x))
      (L (dir b (0,1) (rep c v) p)) b.I p.2 := by
    apply (L.hasFDerivAt.comp_hasDerivWithinAt p.2 dt).congr
    · intro t _
      change _ = E.coord x x ((E.coord c x).symm (E.coord c x (v t x)))
      simp
    · change _ = E.coord x x ((E.coord c x).symm (E.coord c x (v p.2 x)))
      simp
  change E.coord c x ((E.coord x x).symm (derivWithin (fun t => E.coord x x (v t x)) b.I p.2)) = _
  rw [he.derivWithin (b.ui _ hp.2)]
  change E.coord c x ((E.coord x x).symm (E.coord x x ((E.coord c x).symm _))) = _
  simp

lemma rep_iter (hd : b.D = domain E c univ) (h : ContDiffOn ℝ ∞ (rep c v) b.U) (j : ℕ) :
    ContDiffOn ℝ ∞ (rep c ((timeDerivative b.I)^[j] v)) b.U ∧
    EqOn (rep c ((timeDerivative b.I)^[j] v)) ((dir b (0,1))^[j] (rep c v)) b.U := by
  induction j with
  | zero => exact ⟨h,(fun _ _ => rfl)⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply' _ j (rep c v)]
    have ht := rep_time hd ih.1
    exact ⟨(dir_smooth ih.1 _).congr ht,ht.trans (dir_congr _ ih.2)⟩


lemma rep_section (hd : b.D = domain E c univ) (h : ContDiffOn ℝ ∞ (rep c v) b.U)
    {t : ℝ} (ht : t ∈ b.I) : E.SectionOn (patch E c) (v t) := by
  intro a i
  let U := patch E c ∩ E.patch a
  have hc : ContMDiffOn M.model (modelWithCornersSelf ℝ (X M)) ∞ (chart c) (chart c).source := by
    rw [show (chart c).source = _ from extChartAt_source (I := M.model) c]
    exact contMDiffOn_extChartAt
  have hp : ContDiffOn ℝ ∞ (fun y => rep c v (y,t)) b.D :=
    h.comp (f := fun y => (y,t)) (contDiffOn_id.prodMk contDiffOn_const) (fun _ hy => ⟨hy,ht⟩)
  have hm : MapsTo (chart c) U b.D := by
    rw [hd]
    exact fun x hx => ⟨x,⟨hx.1,trivial⟩,rfl⟩
  have hv (k : Fin E.rank) : ScalarOn M U (fun x => E.coord c x (v t x) k) := by
    apply (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin E.rank => K) k).contDiff.comp_contDiffOn hp).contMDiffOn.comp
      (hc.mono (fun _ hx => hx.1.1)) hm).congr
    intro x hx
    exact congrArg (fun z => E.coord c z (v t z) k) ((chart c).left_inv hx.1.1).symm
  have q (k : Fin E.rank) : ScalarOn M U (fun x =>
      E.coord a x ((E.coord c x).symm (Pi.single k 1)) i * E.coord c x (v t x) k) :=
    (show ContDiff ℝ ∞ (fun p : K × K => p.1 * p.2) by fun_prop).contMDiff.comp_contMDiffOn <|
    ((E.transition a c (Pi.single k 1) i).mono (show U ⊆ _ from fun _ hx => ⟨hx.2,hx.1.2⟩)).prodMk_space
      (hv k)
  unfold ScalarOn
  exact (contMDiffOn_finsetSum (t := Finset.univ) (fun k _ => q k)).congr
    (fun x _ => frame_expansion a c x _ i)

lemma Good.apply {ι : Type} [Fintype ι] [FiniteDimensional ℝ F]
    {w : X M × ℝ → ι → F} (h : Good b n w) (i : ι) : Good b n (fun p => w p i) :=
  h.map (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => F) i).contDiff

structure Region (b : Box M) (E : SmoothBundle M K) (c : M) : Prop where
  dom : b.D = domain E c univ
  bd : ∃ C, ∀ p ∈ b.P, ‖p‖ ≤ C
  compact : ∃ L, IsCompact L ∧ L ⊆ b.D ∧ MapsTo Prod.fst b.P L

lemma Region.coeff (r : Region b E c) {u : X M → K}
    (h : ContDiffOn ℝ ∞ u (domain E c univ)) : Good b n (fun p => u p.1) := by
  rw [← r.dom] at h
  obtain ⟨L,hL,hl,hm⟩ := r.compact
  have hx : Good b n (fun p => p.1) := (identity r.bd).map (φ := Prod.fst) contDiff_fst
  exact fun k => (hx k).comp b.op h (fun _ hp => hp.1) hL hl hm

def jets (G : Background E) (c : M) (v : Path E) (p : X M × ℝ) :=
  jet G.conn c p.2 (v p.2) ((chart c).symm p.1)

def rhs (G : Background E) (Q : QuasilinearData E) (c : M) (v : Path E) (p : X M × ℝ) :=
  let x := (chart c).symm p.1
  E.coord c x (quasiAt G Q c p.2 (v p.2) x)

lemma chart_formula (G : Background E) (c : M) : ∃ W, ChartFormula G c W := by
  obtain ⟨Γ,hΓ⟩ := MetricFormula.metric_law G c
  exact ⟨_,formula_of_laws (frame_law G c) hΓ⟩

lemma expand {W : Correction E} (r : Region b E c) (hw : ChartFormula G c W)
    (h : Good b n (rep c v)) {p : X M × ℝ} (hp : p ∈ b.U) :
    Expansion c W (v p.2) p.1 G :=
  hw.2 p.1 (r.dom ▸ hp.1) _ (fun i => (slice (h.apply i).smooth hp).of_le (by simp))

lemma good_jet (G : Background E) (r : Region b E c) (h : Good b n (rep c v)) :
    Good b n (jets G c v) := by
  obtain ⟨W,hw⟩ := chart_formula G c
  have h0 : Good b n (fun p => chart c ((chart c).symm p.1)) := by
    apply ((identity r.bd).map (φ := Prod.fst) contDiff_fst).congr
    intro p hp
    exact (chart c).right_inv (domain_target (E := E) (a := c) (r.dom ▸ hp.1)).1
  have ht : Good b n (fun p => p.2) := (identity r.bd).map (φ := Prod.snd) contDiff_snd
  refine h0.pair (ht.pair (h.pair (goodPi fun i => goodPi fun u => ?_)))
  apply (((h.apply u).space (Pi.single i 1)).add
    (goodSum fun w => (r.coeff (hw.1.1 i u w)).mul (h.apply w))).congr
  intro p hp
  exact (expand r hw h hp).1 i u

lemma good_second (G : Background E) (r : Region b E c) (h : Good b n (rep c v))
    (i j : Ix M) (u : Fin E.rank) :
    Good b n (fun p => let x := (chart c).symm p.1
                       E.coord c x (second G.metric G.conn c (v p.2) x i j) u) := by
  obtain ⟨W,hw⟩ := chart_formula G c
  have d (i : Ix M) (w) := (h.apply w).space (Pi.single i 1)
  apply ((((d j u).space (Pi.single i 1)).add
    (goodSum fun k => goodSum fun w => (r.coeff (hw.1.2.1 i j k u w)).mul (d k w))).add
      (goodSum fun w => (r.coeff (hw.1.2.2 i j u w)).mul (h.apply w))).congr
  intro p hp
  exact (expand r hw h hp).2 i j u

lemma jet_allowed (r : Region b E c) (hQ : QuasilinearSystem G Q) (h : Good b n (rep c v))
    (ha : ∀ t ∈ b.I, admissible G Q t (v t)) :
    MapsTo (jets G c v) b.U (Q.allowed c) ∧
      EqOn (rep c (fun t x => quasiAt G Q x t (v t) x)) (rhs G Q c v) b.U := by
  have aux (p) (hp : p ∈ b.U) := hQ.2 c ((chart c).symm p.1)
    (domain_target (E := E) (a := c) (r.dom ▸ hp.1)).2 p.2 (v p.2) _
    (patch_open E c) (domain_target (E := E) (a := c) (r.dom ▸ hp.1)).2
    (rep_section r.dom h.smooth hp.2)
  have hm : MapsTo (jets G c v) b.U (Q.allowed c) :=
    fun p hp => (aux p hp).1.mpr (ha p.2 hp.2 _)
  exact ⟨hm,fun p hp => congrArg (E.coord c _) ((aux p hp).2 (hm hp)).symm⟩

lemma good_rhs (r : Region b E c) (hQ : QuasilinearSystem G Q) (h : Good b n (rep c v))
    (hm : MapsTo (jets G c v) b.U (Q.allowed c))
    {L : Set (Jet E)} (hc : IsCompact L) (hl : L ⊆ Q.allowed c) (hr : MapsTo (jets G c v) b.P L) :
    Good b n (rhs G Q c v) := by
  have hj := good_jet G r h
  have hA : Good b n (Q.A c ∘ jets G c v) :=
    fun k => (hj k).comp (hQ.1 c).1 (hQ.1 c).2.2.1 hm hc hl hr
  have hB : Good b n (Q.B c ∘ jets G c v) :=
    fun k => (hj k).comp (hQ.1 c).1 (hQ.1 c).2.2.2 hm hc hl hr
  apply goodPi
  intro u
  apply ((goodSum fun i => goodSum fun j =>
    ((((hA.apply i).apply j).map (RCLike.ofRealCLM (K := K)).contDiff).mul
      (good_second G r h i j u))).add (hB.apply u)).congr
  intro p _
  simp only [rhs,quasiAt,Systems.principal,map_add,map_sum,Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul,Pi.add_apply,LinearEquiv.apply_symm_apply,Function.comp_apply,jets]
  rfl

/-- With an empty test set, the same calculus gives smoothness without any bounds. -/
lemma empty_good (he : b.P = ∅) (h : ContDiffOn ℝ ∞ f b.U) : Good b n f := by
  intro k
  induction k generalizing n f with
  | zero => exact ⟨h,0,by simp [he]⟩
  | succ k ih => exact ⟨ih h,fun e _ _ => ih (dir_smooth h e)⟩

lemma time_cont {s T : ℝ} (h : ContDiffOn ℝ ∞ f (domain E c univ ×ˢ Icc s T)) :
    ContinuousOn (fun t => f (chart c c,t)) (Icc s T) :=
  h.continuousOn.comp (f := fun t => (chart c c,t)) (continuousOn_const.prodMk continuousOn_id)
    (fun _ ht => ⟨⟨c,⟨⟨mem_extChartAt_source c,E.covers c⟩,trivial⟩,rfl⟩,ht⟩)

def closedBox (G : Background E) (c : M) {s T : ℝ} (hs : s < T) : Box M :=
  ⟨domain E c univ,Icc s T,∅,domain_open G.closed c,uniqueDiffOn_Icc hs,empty_subset _⟩

lemma closedRegion (G : Background E) (c : M) {s T : ℝ} (hs : s < T) :
    Region (closedBox G c hs) E c :=
  ⟨rfl,⟨0,fun _ h => False.elim h⟩,∅,isCompact_empty,empty_subset _,fun _ h => False.elim h⟩

end Local
open Local

theorem jet_time_continuous : ExpectedLocal.jet_time_continuous := by
  intro M K _ E G Q s T hs _ u hu x
  have h : Good (closedBox G x hs) 0 (rep x u) := empty_good rfl (hu x)
  have ht := time_cont (E := E) (c := x) (s := s) (T := T)
    (good_jet G (closedRegion G x hs) h).smooth
  simpa only [jets,(chart x).left_inv (show x ∈ (chart x).source from mem_extChartAt_source x)] using ht

theorem quasi_time_continuous : ExpectedLocal.quasi_time_continuous := by
  intro M K _ E G Q s T hs hQ u hu xok x
  have h : Good (closedBox G x hs) 0 (rep x u) := empty_good rfl (hu x)
  have r := closedRegion G x hs
  have hm := (jet_allowed r hQ h xok).1
  have hh := good_rhs r hQ h hm isCompact_empty (empty_subset _) (fun _ hp => False.elim hp)
  have ht := time_cont (E := E) (c := x) (s := s) (T := T) hh.smooth
  apply ht.congr
  intro t _
  have eq : (chart x).symm (chart x x) = x := (chart x).left_inv (mem_extChartAt_source x)
  exact congrArg (fun y => E.coord x y (quasiAt G Q x t (u t) y)) eq.symm

namespace Local
variable {M : Manifold} {K : Type} [RCLike K] {E : SmoothBundle M K}
  {G : Background E} {Q : QuasilinearData E} {c : M} {v : Path E}
  {s a T : ℝ} {S : Set M} {b : Box M} {n : ℕ}

lemma tail_region (G : Background E) (ha : a ∈ Ico s T) (hs : IsCompact S) (hp : S ⊆ patch E c) :
    ∃ b : Box M, Region b E c ∧ b.I = Ico s T ∧ b.P = (chart c '' S) ×ˢ Ico a T ∧
      b.U ⊆ closure (interior b.U) := by
  have hm : chart c '' S ⊆ domain E c univ := image_mono (fun x hx => ⟨hp hx,trivial⟩)
  have hc := hs.image_of_continuousOn
    (show ContinuousOn (chart c) S from (continuousOn_extChartAt _).mono (fun _ hx => (hp hx).1))
  let b : Box M := ⟨domain E c univ,Ico s T,(chart c '' S) ×ˢ Ico a T,
    domain_open G.closed c,uniqueDiffOn_Ico _ _,Set.prod_mono hm (Ico_subset_Ico_left ha.1)⟩
  obtain ⟨C,hC⟩ := (hc.prod (isCompact_Icc (a := a) (b := T))).exists_bound_of_continuousOn
    (continuousOn_id)
  refine ⟨b,⟨rfl,⟨C,fun p h => hC p ⟨h.1,h.2.1,h.2.2.le⟩⟩,_,hc,hm,fun _ h => h.1⟩,rfl,rfl,?_⟩
  change b.D ×ˢ Ico s T ⊆ closure (interior (b.D ×ˢ Ico s T))
  rw [interior_prod_eq, b.op.interior_eq, interior_Ico, closure_prod_eq,
    closure_Ioo (ha.1.trans_lt ha.2).ne]
  exact Set.prod_mono subset_closure Ico_subset_Icc_self

lemma rep_good (r : Region b E c) (ht : b.P = (chart c '' S) ×ˢ Ico a T)
    (hd : b.U ⊆ closure (interior b.U)) (hs : IsCompact S) (hp : S ⊆ patch E c)
    (hv : SmoothPath b.I v)
    (hb : ∀ j ≤ n, SpatialBounds (Ico a T) ((timeDerivative b.I)^[j] v)) :
    Good b n (rep c v) := by
  have h : ContDiffOn ℝ ∞ (rep c v) b.U := by
    unfold Box.U
    rw [r.dom]
    exact hv c
  apply Pre.good _ hd
  intro j hj w
  obtain ⟨h1,h2⟩ := rep_iter r.dom h j
  refine ⟨h1.congr h2.symm,Norms.congr ?_ h2.symm⟩
  intro k
  obtain ⟨C,hC⟩ := hb j hj k c S hs hp
  refine ⟨C,?_⟩
  rw [ht]
  rintro ⟨y,t⟩ ⟨⟨x,hx,rfl⟩,hT⟩
  exact hC t hT x hx

lemma Good.iter {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : X M × ℝ → F} (h : Good b n f) : Good b 0 ((dir b (0,1))^[n] f) := by
  induction n generalizing f with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact ih h.time

lemma local_estimate (r : Region b E c) (ht : b.P = (chart c '' S) ×ˢ Ico a T)
    (hd : b.U ⊆ closure (interior b.U)) (hs : IsCompact S) (hp : S ⊆ patch E c)
    (hQ : QuasilinearSystem G Q) (hv : SmoothPath b.I v)
    (ha : ∀ t ∈ b.I, admissible G Q t (v t)) (hj : CompactJets G Q (Ico a T) v)
    (hb : ∀ j ≤ n, SpatialBounds (Ico a T) ((timeDerivative b.I)^[j] v))
    (f : Path E) (hf : SmoothPath b.I f)
    (hbf : ∀ j ≤ n, SpatialBounds (Ico a T) ((timeDerivative b.I)^[j] f))
    (he : EqOn (timeDerivative b.I v) (fun t x => quasiAt G Q x t (v t) x + f t x) b.I) :
    Norms b (rep c ((timeDerivative b.I)^[n+1] v)) := by
  have hu := rep_good r ht hd hs hp hv hb
  have hw := rep_good r ht hd hs hp hf hbf
  obtain ⟨hm,eq⟩ := jet_allowed r hQ hu ha
  obtain ⟨L,hc,hl,hr⟩ := hj c S hs hp
  have hj' : MapsTo (jets G c v) b.P L := by
    rw [ht]
    rintro ⟨y,t⟩ ⟨⟨x,hx,rfl⟩,hT⟩
    change jet G.conn c t (v t) ((chart c).symm (chart c x)) ∈ L
    rw [(chart c).left_inv (hp hx).1]
    exact hr t hT x hx
  have hq := (good_rhs r hQ hu hm hc hl hj').congr eq
  have h1 : Good b n (rep c (timeDerivative b.I v)) := by
    apply (hq.add hw).congr
    intro p h
    unfold rep
    rw [he h.2,map_add]
  rw [Function.iterate_succ_apply]
  exact h1.iter.norms.congr (rep_iter r.dom h1.smooth n).2

end Local

theorem local_time_step : ExpectedLocal.local_time_step := by
  intro M K _ E G Q s a T _ ha hQ v hv had hj n hb f hf hbf he k c S hs hp
  obtain ⟨b,r,hi,ht,hd⟩ := tail_region G ha hs hp
  have est := local_estimate (G := G) (Q := Q) (v := v) (n := n)
    r ht hd hs hp hQ (hi.symm ▸ hv) (hi.symm ▸ had) hj (hi.symm ▸ hb)
    f (hi.symm ▸ hf) (hi.symm ▸ hbf) (hi.symm ▸ he)
  rw [hi] at est
  obtain ⟨C,hC⟩ := est k
  rw [ht] at hC
  exact ⟨C,fun t ht' x hx => hC (chart c x,t) ⟨⟨x,hx,rfl⟩,ht'⟩⟩

end IndexGeometry.GEO12.Parabolic.C06_05
