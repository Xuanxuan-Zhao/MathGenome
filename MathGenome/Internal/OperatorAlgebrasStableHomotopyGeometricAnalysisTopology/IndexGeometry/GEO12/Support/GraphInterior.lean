import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.GraphInterior
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.EllipticHolder

noncomputable section
open Set Metric Filter
open scoped ContDiff Topology
open P201Specs.Elliptic P201Specs.Elliptic.VariableSchauder
open P201Specs.Elliptic.NewtonHessian P201Specs.Elliptic.PoissonSchauder
open P201.Elliptic.BallSchauderSolvability
open IndexGeometry.GEO12.Support.EllipticHolder
namespace IndexGeometry.GEO12.GraphInterior
open GraphPeak

variable {I X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {R : ℝ} {k : ℕ} {g l : I → Plane → X} {b : I → Plane → Y}

abbrev disk (r : ℝ) := ball (0 : Plane) r
abbrev α : ℝ := 1/2

def Base (R : ℝ) (g : I → Plane → X) : Prop :=
  (∀ p, ContDiffOn ℝ ∞ (g p) (disk R)) ∧
  ∀ r : ℝ, 0 < r → r < R → ∃ M H : ℝ, 0 ≤ M ∧ 0 ≤ H ∧
    (∀ p, ∀ x ∈ disk r, ‖g p x‖ ≤ M) ∧
    ∀ p, ∀ x ∈ disk r, ∀ y ∈ disk r, dist (g p x) (g p y) ≤ H * dist x y ^ α

def Reg (R : ℝ) : ℕ → (I → Plane → X) → Prop
  | 0, g => Base R g
  | k+1, g => Reg R k g ∧ ∀ i : Fin 2, Reg R k (fun p => partialAt (g p) i)

lemma Reg.lower (h : Reg R (k+1) g) : Reg R k g := by
  rw [Reg] at h
  exact h.1

lemma Reg.part (h : Reg R (k+1) g) (i : Fin 2) :
    Reg R k (fun p => partialAt (g p) i) := by
  rw [Reg] at h
  exact h.2 i

lemma Reg.base (h : Reg R k g) : Base R g := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih h.lower

lemma Reg.congr (h : Reg R k g) (e : ∀ p, EqOn (l p) (g p) (disk R)) :
    Reg R k l := by
  induction k generalizing g l with
  | zero =>
    change Base R g at h
    refine show Base R l from ⟨fun p => (h.1 p).congr (e p), ?_⟩
    intro r hr hrR
    obtain ⟨M,H,hm,hh,hn,hd⟩ := h.2 r hr hrR
    have he := fun p {x} (hx : x ∈ disk r) => e p (ball_subset_ball hrR.le hx)
    refine ⟨M,H,hm,hh,fun p x hx => ?_,fun p x hx y hy => ?_⟩
    · rw [he p hx]; exact hn p x hx
    · rw [he p hx, he p hy]; exact hd p x hx y hy
  | succ k ih =>
    rw [Reg]
    refine ⟨ih h.lower e, fun i => ih (h.part i) ?_⟩
    intro p x hx
    unfold partialAt
    rw [((e p).eventuallyEq_of_mem (isOpen_ball.mem_nhds hx)).fderiv_eq]

lemma Reg.pair (h : Reg R k g) (hb : Reg R k b) :
    Reg R k (fun p x => (g p x, b p x)) := by
  induction k generalizing g b with
  | zero =>
    have a := h.base
    have c := hb.base
    rw [Reg]
    refine ⟨fun p => (a.1 p).prodMk (c.1 p), ?_⟩
    intro r hr hrR
    obtain ⟨M,H,hm,hh,hn,hd⟩ := a.2 r hr hrR
    obtain ⟨N,L,hn',hl,hb',he⟩ := c.2 r hr hrR
    refine ⟨max M N,max H L,le_max_of_le_left hm,le_max_of_le_left hh,
      fun p x hx => max_le_max (hn p x hx) (hb' p x hx),fun p x hx y hy => ?_⟩
    rw [Prod.dist_eq, max_mul_of_nonneg _ _ (by positivity)]
    exact max_le_max (hd p x hx y hy) (he p x hx y hy)
  | succ k ih =>
    rw [Reg]
    refine ⟨ih h.lower hb.lower, fun i => (ih (h.part i) (hb.part i)).congr ?_⟩
    intro p x hx
    have ht := isOpen_ball.mem_nhds hx
    unfold partialAt
    rw [((h.base.1 p).contDiffAt ht |>.differentiableAt (by simp)).fderiv_prodMk
      ((hb.base.1 p).contDiffAt ht |>.differentiableAt (by simp))]
    rfl


lemma Reg.comp [FiniteDimensional ℝ X] (h : Reg R k g) {F : X → Y}
    {U : Set X} (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ F U)
    (hu : ∀ p, MapsTo (g p) (disk R) U)
    (hc : ∀ r, 0 < r → r < R → ∃ K : Set X, IsCompact K ∧ K ⊆ U ∧
      ∀ p, MapsTo (g p) (disk r) K) :
    Reg R k (fun p => F ∘ g p) := by
  induction k generalizing X with
  | zero =>
    rw [Reg]
    refine ⟨fun p => hf.comp (h.base.1 p) (hu p), ?_⟩
    intro r hr hrR
    obtain ⟨K,hk,hs,ht⟩ := hc r hr hrR
    obtain ⟨M,hm⟩ := hk.exists_bound_of_continuousOn (hf.continuousOn.mono hs)
    have hl : LocallyLipschitzOn K F := by
      intro x hx
      obtain ⟨L,t,ht',hL⟩ := ((hf.contDiffAt (ho.mem_nhds (hs hx))).of_le
        (show 1 ≤ ∞ by simp)).exists_lipschitzOnWith
      exact ⟨L,t,mem_nhdsWithin_of_mem_nhds ht',hL⟩
    obtain ⟨L,hL⟩ := hl.exists_lipschitzOnWith_of_compact hk
    obtain ⟨_,H,_,hh,_,hd⟩ := h.base.2 r hr hrR
    refine ⟨max M 0,L * H, le_max_right _ _,by positivity,
      fun p x hx => le_max_of_le_left (hm _ (ht p hx)),fun p x hx y hy => ?_⟩
    rw [mul_assoc]
    exact (hL.dist_le_mul _ (ht p hx) _ (ht p hy)).trans
      (mul_le_mul_of_nonneg_left (hd p x hx y hy) L.coe_nonneg)
  | succ k ih =>
    rw [Reg]
    refine ⟨ih h.lower ho hf hu hc,fun i => ?_⟩
    let T : X × X → Y := fun z => fderiv ℝ F z.1 z.2
    have hT : ContDiffOn ℝ ∞ T (U ×ˢ univ) :=
      ((hf.fderiv_of_isOpen ho (by simp)).comp contDiffOn_fst
        (fun _ hx => hx.1)).clm_apply contDiffOn_snd
    refine (ih (h.lower.pair (h.part i)) (ho.prod isOpen_univ) hT
      (fun p x hx => ⟨hu p hx, trivial⟩) ?_).congr ?_
    · intro r hr hrR
      obtain ⟨K,hk,hs,ht⟩ := hc r hr hrR
      obtain ⟨M,_,_,_,hm,_⟩ := (h.part i).base.2 r hr hrR
      refine ⟨_,hk.prod (isCompact_closedBall (0 : X) M),
        prod_mono hs (subset_univ _),fun p x hx => ⟨ht p hx,?_⟩⟩
      simpa only [mem_closedBall, dist_zero_right] using hm p x hx
    · intro p x hx
      unfold partialAt
      rw [fderiv_comp x ((hf.contDiffAt (ho.mem_nhds (hu p hx))).differentiableAt (by simp))
        (((h.base.1 p).contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by simp))]
      rfl

lemma Reg.map [FiniteDimensional ℝ X] (h : Reg R k g) {F : X → Y}
    (hf : ContDiff ℝ ∞ F) : Reg R k (fun p x => F (g p x)) := by
  apply h.comp isOpen_univ hf.contDiffOn (fun _ _ _ => trivial)
  intro r hr hrR
  obtain ⟨M,_,_,_,hm,_⟩ := h.base.2 r hr hrR
  refine ⟨_,isCompact_closedBall 0 M,subset_univ _,fun p x hx => ?_⟩
  simpa only [mem_closedBall,dist_zero_right] using hm p x hx

lemma Reg.deriv [FiniteDimensional ℝ X] (h : Reg R (k+1) g) :
    Reg R k (fun p => fderiv ℝ (g p)) := by
  let T : X × X →ₗ[ℝ] (Plane →L[ℝ] X) :=
    { toFun := fun z =>
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight z.1 +
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight z.2
      map_add' := by
        intro a b
        ext v
        simp [smul_add, add_add_add_comm]
      map_smul' := by
        intro c a
        ext v
        simp [smul_add, smul_comm c] }
  apply (((h.part 0).pair (h.part 1)).map T.toContinuousLinearMap.contDiff).congr
  intro p x hx
  apply ContinuousLinearMap.ext
  intro v
  change fderiv ℝ (g p) x v = v 0 • fderiv ℝ (g p) x (P201Specs.coordinate 2 0) +
    v 1 • fderiv ℝ (g p) x (P201Specs.coordinate 2 1)
  rw [← map_smul, ← map_smul, ← map_add]
  congr 1
  simpa [Fin.sum_univ_two, P201Specs.coordinate, P102.U4.coordinateVector] using
    ((EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr v).symm

lemma Reg.bound [FiniteDimensional ℝ X] (h : Reg R k g) {r : ℝ} (hr : 0 < r) (hrR : r < R) :
    ∃ M : ℝ, ∀ p, ∀ x ∈ disk r, ‖iteratedFDeriv ℝ k (g p) x‖ ≤ M := by
  induction k generalizing X with
  | zero =>
    obtain ⟨M,_,_,_,hm,_⟩ := h.base.2 r hr hrR
    exact ⟨M,fun p x hx => by rw [norm_iteratedFDeriv_zero]; exact hm p x hx⟩
  | succ k ih =>
    obtain ⟨M,hm⟩ := ih h.deriv
    exact ⟨M,fun p x hx => by rw [← norm_iteratedFDeriv_fderiv]; exact hm p x hx⟩

variable {u f : I → Plane → ℝ} {A : I → Plane → Matrix (Fin 2) (Fin 2) ℝ}

abbrev dom (r : ℝ) : P201Specs.Domain 2 := ⟨disk r, isOpen_ball⟩

lemma Base.scalar (h : Base R f) {r : ℝ} (hr : 0 < r) (ht : r < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p, IsHolderOn α (f p) (disk r) ∧
      holderNormOn α (f p) (disk r) ≤ C := by
  obtain ⟨M,H,hm,hh,hn,hd⟩ := h.2 r hr ht
  refine ⟨M+H,add_nonneg hm hh,fun p => ?_⟩
  simp only [dist_eq_norm_sub] at hd
  exact ⟨⟨M,H,hm,hh,hn p,hd p⟩,holderNormOn_le_of_bounds hm hh (hn p) (hd p)⟩

lemma Base.loc (h : Base R f) (p : I) :
    IsHolderLoc α (f p) (dom R) :=
  holder_of_c1 (by norm_num [α]) (by norm_num [α]) ((h.1 p).of_le (by simp))

lemma gainBase (ha : ∀ i j, Base R (fun p x => A p x i j))
    (he : ∀ p, UniformlyEllipticOn (1/4) (A p) (disk R))
    (hu : Reg R 1 u) (hf : Base R f)
    (eqn : ∀ p, ∀ x ∈ disk R, nondivergenceOperator (A p) 0 0 (u p) x = f p x) :
    Reg R 2 u := by
  rw [Reg]
  refine ⟨hu,fun j => ?_⟩
  rw [Reg]
  refine ⟨hu.part j,fun i => ?_⟩
  rw [Reg]
  refine ⟨fun p => (((hu.part j).base.1 p).fderiv_of_isOpen isOpen_ball
    (by simp)).clm_apply contDiffOn_const,?_⟩
  intro r hr hrR
  obtain ⟨t,hrt,htR⟩ := exists_between hrR
  have ht := hr.trans hrt
  choose L hl hL using fun i j => (ha i j).scalar ht htR
  obtain ⟨N,hn,hN⟩ := hf.scalar ht htR
  obtain ⟨M,_,hm,_,hM,_⟩ := hu.base.2 t ht htR
  let K := ∑ i, ∑ j, L i j
  have hk : 0 ≤ K := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hl i j
  obtain ⟨C,hc,hC⟩ := P201.Elliptic.SchauderRegularity.interior_estimate
    (n := 2) (by decide) α (by norm_num [α]) (by norm_num [α]) (dom R) (dom r) (dom t)
    isBounded_ball (closure_ball_subset_closedBall.trans (closedBall_subset_ball hrt))
    (ball_subset_ball htR.le) (1/4) K (by norm_num) hk
  have hz : IsHolderOn α (fun _ : Plane => 0) (disk t) :=
    ⟨0,0,le_rfl,le_rfl,by simp,by simp⟩
  have zl : IsHolderLoc α (fun _ : Plane => 0) (dom R) :=
    holder_of_c1 (by norm_num [α]) (by norm_num [α]) contDiffOn_const
  have est (p : I) : IsC2HolderOn α (u p) (disk r) ∧
      c2HolderNormOn α (u p) (disk r) ≤ C * (M+N) := by
    have hb : coefficientNormOn α (A p) 0 0 (disk t) ≤ K := by
      unfold coefficientNormOn
      have z : holderNormOn α (0 : Plane → ℝ) (disk t) = 0 := holderNormOn_zero _ _
      simp only [Pi.zero_apply, PiLp.zero_apply, holderNormOn_zero, z, Finset.sum_const_zero, add_zero]
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (hL i j p).2
    obtain ⟨h1,h2⟩ := hC (A p) 0 0 (he p)
      ⟨fun i j => (ha i j).loc p,fun _ => zl,zl⟩
      ⟨fun i j => (hL i j p).1,fun _ => hz,hz⟩ hb
      (u p) (f p) ((hu.base.1 p).of_le (by simp)) (hf.loc p) (eqn p)
      ⟨M,hm,hM p⟩ (hN p).1
    refine ⟨h1,h2.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ (hN p).2) hc.le)⟩
    exact Real.sSup_le (by rintro q ⟨x,hx,rfl⟩; exact hM p x hx) hm
  have em (p : I) (x : Plane) (hx : x ∈ disk r) :
      partialAt (partialAt (u p) j) i x = P201Specs.multiPartial (u p) {i,j} x :=
    secondPartial_eq_multiPartial_at ((est p).1.1.contDiffAt (isOpen_ball.mem_nhds hx)) i j
  have bound (p : I) := ((P201.Elliptic.PoissonSchauder.c2HolderNormOn_components
    α (u p) (disk r)).2.2 i j).trans (est p).2
  refine ⟨C*(M+N),C*(M+N),by positivity,by positivity,fun p x hx => ?_,fun p x hx y hy => ?_⟩
  · dsimp only
    rw [em p x hx]
    exact (norm_le_holderNormOn ((est p).1.2.2.2 i j) hx).trans (bound p)
  · dsimp only
    rw [em p x hx, em p y hy, dist_eq_norm_sub]
    exact (holder_difference_le_holderNormOn ((est p).1.2.2.2 i j) hx hy).trans
      (mul_le_mul_of_nonneg_right (bound p) (by positivity))

lemma gain (ha : ∀ i j, Reg R k (fun p x => A p x i j))
    (he : ∀ p, UniformlyEllipticOn (1/4) (A p) (disk R))
    (hu : Reg R 1 u) (hf : Reg R k f)
    (eqn : ∀ p, ∀ x ∈ disk R, nondivergenceOperator (A p) 0 0 (u p) x = f p x) :
    Reg R (k+2) u := by
  induction k generalizing u f with
  | zero => exact gainBase (fun i j => (ha i j).base) he hu hf.base eqn
  | succ k ih =>
    have hal := fun i j => (ha i j).lower
    have hs := ih hal hu hf.lower eqn
    rw [Reg]
    refine ⟨hs, fun q => ?_⟩
    let v := fun p => firstPartial (u p) q
    let b := fun p => differentiatedSource (A p) (u p) (f p) q
    have hv : Reg R 1 v := by
      have aux {m : ℕ} {w : I → Plane → ℝ} (hw : Reg R (m+1) w) : Reg R 1 w := by
        induction m with
        | zero => exact hw
        | succ m h => exact h hw.lower
      exact aux (hs.part q)
    have hb : Reg R k b := by
      have term (i j) : Reg R k (fun p x =>
          firstPartial (fun t => A p t i j) q x * secondPartial (u p) i j x) :=
        (((ha i j).part q).pair ((hs.part j).part i)).map (F := fun z => z.1*z.2)
          (contDiff_fst.mul contDiff_snd)
      have add {w t : I → Plane → ℝ} (hw : Reg R k w) (ht : Reg R k t) :
          Reg R k (fun p x => w p x + t p x) :=
        (hw.pair ht).map (F := fun z => z.1+z.2) (contDiff_fst.add contDiff_snd)
      unfold b differentiatedSource
      simp only [Fin.sum_univ_two]
      exact ((hf.part q).pair (add (add (term 0 0) (term 0 1))
        (add (term 1 0) (term 1 1)))).map (F := fun z => z.1-z.2)
        (contDiff_fst.sub contDiff_snd)
    refine ih hal hv hb ?_
    intro p
    have hac := fun i j => (ha i j).base.1 p
    have hw := differentiate_equation (Ω := dom R) (a := A p) hac
      ((hu.base.1 p).of_le (by simp)) ((hf.base.1 p).of_le (by simp)) (eqn p) q
    exact (weakRegularity (by decide) α (by norm_num [α]) (by norm_num [α])
      (dom R) (A p) (v p) (b p)
      (P201.Elliptic.SchauderRegularity.locallyUniformlyEllipticOn_of_uniform
        (by norm_num : (0:ℝ) < 1/4) (he p)) hac
      ⟨(hv.base.1 p).of_le (by simp),fun i => (hv.part i).base.loc p⟩ (hb.base.loc p) hw).2

lemma baseLip (hR : R ≤ 1/2) (hs : ∀ p, ContDiffOn ℝ ∞ (g p) (disk R))
    (M L : ℝ) (hm : ∀ p, ∀ x ∈ disk R, ‖g p x‖ ≤ M)
    (hl : ∀ p, ∀ x ∈ disk R, ‖fderiv ℝ (g p) x‖ ≤ L) : Reg R 0 g := by
  rw [Reg]
  refine ⟨hs,fun r hr ht => ⟨max M 0,max L 0,le_max_right _ _,le_max_right _ _,
    fun p x hx => le_max_of_le_left (hm p x (ball_subset_ball ht.le hx)),?_⟩⟩
  intro p x hx y hy
  have hd : dist x y ≤ 1 := by
    linarith [dist_triangle x 0 y, mem_ball.mp hx, mem_ball.mp hy, dist_comm (0 : Plane) y]
  have he := (convex_ball (0 : Plane) R).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => ((hs p).contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt (by simp))
    (hl p) (ball_subset_ball ht.le hy) (ball_subset_ball ht.le hx)
  rw [dist_eq_norm_sub]
  simpa only [dist_eq_norm_sub] using he.trans (mul_le_mul (le_max_left L 0)
    (show ‖x-y‖ ≤ dist x y ^ α by
      rw [← dist_eq_norm_sub]
      exact Real.self_le_rpow_of_le_one dist_nonneg hd (by norm_num [α]))
    (norm_nonneg _) (le_max_right _ _))

lemma ambient [FiniteDimensional ℝ X] {t : I → Plane → Space} (ht : Reg R k t)
    {ρ : ℝ} (htb : ∀ p, MapsTo (t p) (disk R) (ball 0 ρ))
    {W : I → Space → X} (hs : ∀ p, ContDiffOn ℝ ∞ (W p) (ball 0 ρ))
    (C : ℕ → ℝ) (hw : ∀ p, ∀ n : ℕ, ∀ z ∈ ball 0 ρ, ‖iteratedFDeriv ℝ n (W p) z‖ ≤ C n) :
    Reg R k (fun p => W p ∘ t p) := by
  induction k generalizing X C with
  | zero =>
    rw [Reg]
    refine ⟨fun p => (hs p).comp (ht.base.1 p) (htb p),?_⟩
    intro r hr hrR
    obtain ⟨_,H,_,hh,_,hd⟩ := ht.base.2 r hr hrR
    have mem := fun p {x} (hx : x ∈ disk r) => htb p (ball_subset_ball hrR.le hx)
    refine ⟨max (C 0) 0,max (C 1) 0 * H,le_max_right _ _,by positivity,
      fun p x hx => le_max_of_le_left ?_,fun p x hx y hy => ?_⟩
    · simpa only [norm_iteratedFDeriv_zero,Function.comp_apply] using hw p 0 _ (mem p hx)
    · have he := (convex_ball (0 : Space) ρ).norm_image_sub_le_of_norm_fderiv_le
        (fun z hz => ((hs p).contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt (by simp))
        (C := max (C 1) 0) (fun z hz => le_max_of_le_left (by
          simpa only [norm_iteratedFDeriv_one] using hw p 1 z hz)) (mem p hy) (mem p hx)
      rw [← dist_eq_norm_sub, ← dist_eq_norm_sub] at he
      rw [mul_assoc]
      exact he.trans (mul_le_mul_of_nonneg_left (hd p x hx y hy) (le_max_right _ _))
  | succ k ih =>
    rw [Reg]
    refine ⟨ih ht.lower hs C hw,fun i => ?_⟩
    have hW := ih ht.lower (W := fun p => fderiv ℝ (W p))
      (fun p => (hs p).fderiv_of_isOpen isOpen_ball (by simp)) (fun n => C (n+1))
      (fun p n z hz => by rw [norm_iteratedFDeriv_fderiv]; exact hw p (n+1) z hz)
    refine (((hW.pair (ht.part i)).map (F := fun z => z.1 z.2)
      (contDiff_fst.clm_apply contDiff_snd))).congr ?_
    intro p x hx
    unfold partialAt
    rw [fderiv_comp x (((hs p).contDiffAt (isOpen_ball.mem_nhds (htb p hx))).differentiableAt
      (by simp)) (((ht.base.1 p).contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by simp))]
    rfl

lemma regConst (c : X) : Reg R k (fun (_ : I) (_ : Plane) => c) := by
  induction k generalizing c with
  | zero =>
    rw [Reg]
    exact ⟨fun _ => contDiffOn_const,fun _ _ _ =>
      ⟨‖c‖,0,norm_nonneg _,le_rfl,fun _ _ _ => le_rfl,by simp⟩⟩
  | succ k ih =>
    rw [Reg]
    refine ⟨ih c,fun i => (ih 0).congr ?_⟩
    intro p x hx
    simp [partialAt]

lemma regId (hR : R ≤ 1/2) : Reg R k (fun (_ : I) (x : Plane) => x) := by
  induction k with
  | zero =>
    exact baseLip hR (fun _ => contDiffOn_id) R 1 (fun _ x hx => (mem_ball_zero_iff.mp hx).le)
      (fun _ x _ => by simp)
  | succ k ih =>
    rw [Reg]
    refine ⟨ih,fun i => (regConst (P201Specs.coordinate 2 i)).congr ?_⟩
    intro p x hx
    simp [partialAt]

lemma Reg.osc (hg : Reg R 0 g)
    {K : Set X} (hk : IsCompact K) (hm : ∀ p, MapsTo (g p) (disk R) K)
    {Q : X → ℝ} (hq : ContinuousOn Q K) (hR : 0 < R) :
    ∃ r : ℝ, 0 < r ∧ r < R ∧
      ∀ p, ∀ x ∈ disk r, |Q (g p x) - Q (g p 0)| ≤ 1/4 := by
  obtain ⟨t,ht,htr⟩ := exists_between hR
  obtain ⟨_,H,_,_,_,hd⟩ := hg.base.2 t ht htr
  obtain ⟨ε,hε,he⟩ := Metric.uniformContinuousOn_iff.mp
    (hk.uniformContinuousOn_of_continuous hq) (1/4) (by norm_num)
  have hc : Continuous (fun x : Plane => H * dist x 0 ^ α) :=
    continuous_const.mul ((continuous_id.dist continuous_const).rpow_const
      (fun _ => Or.inr (by norm_num [α])))
  have hn : {x : Plane | H * dist x 0 ^ α < ε} ∈ 𝓝 0 :=
    hc.continuousAt (gt_mem_nhds (by simpa [α,Real.zero_rpow] using hε))
  obtain ⟨s,hs,hsub⟩ := Metric.mem_nhds_iff.mp hn
  refine ⟨min s t,lt_min hs ht,(min_le_right _ _).trans_lt htr,fun p x hx => ?_⟩
  have hxt := ball_subset_ball (min_le_right s t) hx
  rw [← Real.dist_eq]
  exact (he _ (hm p (ball_subset_ball htr.le hxt)) _ (hm p (mem_ball_self hR))
    ((hd p x hxt 0 (mem_ball_self ht)).trans_lt (hsub
      (ball_subset_ball (min_le_left s t) hx)))).le

structure Solution (ρ δ B : ℝ) (C : ℕ → ℝ) (K : Set (E × D))
    (a : Fin 2 → Fin 2 → E × D → ℝ) (F : E × D → ℝ) where
  W : Space → E
  u : Plane → ℝ
  smoothW : ContDiffOn ℝ ∞ W (ball 0 ρ)
  bounds : ∀ k : ℕ, ∀ x ∈ ball 0 ρ, ‖iteratedFDeriv ℝ k W x‖ ≤ C k
  smooth : ContDiffOn ℝ ∞ u (disk δ)
  slope : ∀ z ∈ disk δ, ‖fderiv ℝ u z‖ ≤ 1/10
  hess : ∀ z ∈ disk δ, ‖fderiv ℝ (fderiv ℝ u) z‖ ≤ B
  image : ∀ z ∈ disk δ, (z, u z) ∈ ball (0 : Space) δ
  jets : ∀ z ∈ disk δ, (W (z,u z), fderiv ℝ u z) ∈ K
  ell : UniformlyEllipticOn (1/4) (fun z => Matrix.of fun i j =>
    a i j (W (z,u z), fderiv ℝ u z)) (disk δ)
  eqn : ∀ z ∈ disk δ, nondivergenceOperator (fun x => Matrix.of fun i j =>
    a i j (W (x,u x), fderiv ℝ u x)) 0 0 u z = F (W (z,u z), fderiv ℝ u z)

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 1600000 in
theorem interior : interiorType := by
  intro ρ δ B hρ hδ hδρ _ C K U hk ho hsub a F Q ha hf hq
  let S := Solution ρ δ B C K a F
  let R := min δ (1/2)
  have hR : 0 < R := lt_min hδ (by norm_num)
  have small : R ≤ 1/2 := min_le_right _ _
  have sub : disk R ⊆ disk δ := ball_subset_ball (min_le_left _ _)
  let u : S → Plane → ℝ := fun p => p.u
  let t := fun (p : S) z => (z,u p z)
  let J := fun (p : S) z => (p.W (t p z), fderiv ℝ (u p) z)
  let A := fun (p : S) z => Matrix.of fun i j => a i j (J p z)
  have sm : ∀ p, ContDiffOn ℝ ∞ (u p) (disk R) := fun p => p.smooth.mono sub
  have hu : Reg R 0 u := by
    refine baseLip small sm δ (1/10) ?_ (fun p x hx => p.slope x (sub hx))
    intro p x hx
    exact (norm_snd_le (x,p.u x)).trans (mem_ball_zero_iff.mp (p.image x (sub hx))).le
  have hd : Reg R 0 (fun p => fderiv ℝ (u p)) :=
    baseLip small (fun p => (sm p).fderiv_of_isOpen isOpen_ball (by simp)) (1/10) B
      (fun p x hx => p.slope x (sub hx)) (fun p x hx => p.hess x (sub hx))
  have hu1 : Reg R 1 u := by
    rw [Reg]
    refine ⟨hu,fun i => ?_⟩
    exact hd.map (F := fun L => L (P201Specs.coordinate 2 i))
      (contDiff_id.clm_apply contDiff_const)
  have hj {n : ℕ} (h : Reg R (n+1) u) : Reg R n J := by
    have ht : Reg R n t := (regId small).pair h.lower
    exact (ambient ht (ρ := ρ)
      (fun p x hx => ball_subset_ball (show δ ≤ ρ by linarith) (p.image x (sub hx)))
      (fun p => p.smoothW) C (fun p => p.bounds)).pair h.deriv
  have mem : ∀ p, MapsTo (J p) (disk R) K := fun p x hx => p.jets x (sub hx)
  have post {n : ℕ} (h : Reg R n J) {G : E × D → ℝ} (hg : ContDiffOn ℝ ∞ G U) :
      Reg R n (fun p => G ∘ J p) :=
    h.comp ho hg (fun p _ hx => hsub (mem p hx)) (fun r _ hr =>
      ⟨K,hk,hsub,fun p _ hx => mem p (ball_subset_ball hr.le hx)⟩)
  have he : ∀ p, UniformlyEllipticOn (1/4) (A p) (disk R) :=
    fun p => ⟨fun x hx => p.ell.1 x (sub hx),fun x hx => p.ell.2 x (sub hx)⟩
  have all (n : ℕ) : Reg R (n+1) u := by
    induction n with
    | zero => exact hu1
    | succ n ih =>
      exact gain (A := A) (fun i j => post (hj ih) (ha i j)) he hu1 (post (hj ih) hf)
        (fun p x hx => p.eqn x (sub hx))
  have full := (hj hu1).pair (all 1).deriv.deriv
  obtain ⟨r,hr,hrR,hq'⟩ := full.osc (hk.prod (isCompact_closedBall 0 B))
    (fun p x hx => ⟨mem p hx,mem_closedBall_zero_iff.mpr (p.hess x (sub hx))⟩)
    (hq.mono (prod_mono hsub (subset_univ _))) hR
  choose M hM using fun n => (all n).lower.bound hr hrR
  refine ⟨r,M,hr,hrR.le.trans (min_le_left _ _),?_⟩
  intro W v hw hb hv _ hsl hh him J' A' hj' he' eqn z hz
  let p : S := ⟨W,v,hw,hb,hv,hsl,hh,him,hj',he',eqn⟩
  exact ⟨fun n => hM n p z hz,hq' p z hz⟩

end IndexGeometry.GEO12.GraphInterior
