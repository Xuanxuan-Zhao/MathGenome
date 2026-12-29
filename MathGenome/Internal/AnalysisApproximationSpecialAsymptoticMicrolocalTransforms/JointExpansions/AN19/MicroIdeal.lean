import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.D04_07
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.CompactComposition
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.MicroIdeal
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.ProperAction
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C01_02
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.BundleCalculus
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C03_01
noncomputable section
open TopologicalSpace Filter Topology Metric
open scoped ContDiff
namespace JointExpansions.AN19.MicroIdeal
open Bookkeeping C01_02
open private addBd zeroBd from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C01_02

variable {n : ℕ} {U : Set (E n)} {a b : Sym n} {m l : ℝ}

private lemma raiseOrder {s t C : ℝ} (h : s ≤ t) (hc : 0 ≤ C) (ξ : E n) :
    C * rho ξ ^ s ≤ C * rho ξ ^ t :=
  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
    (show 1 ≤ rho ξ from Real.one_le_sqrt.mpr (by simp)) h) hc

theorem symbolSmoothing_conditional : Expected.symbolSmoothing := by
  intro n U m a ha h s
  refine ⟨ha.1, ha.2.1, ?_⟩
  intro K hKU hK α β
  let D := sphere (0 : E n) 1
  let P (T : Set (E n × E n)) := ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ T, ∀ t : ℝ, 0 < t →
    ‖mixed α β a (z.1,t • z.2)‖ ≤ C * rho (t • z.2) ^ (s - degree β)
  have main : P (K ×ˢ D) := by
    refine (hK.prod (isCompact_sphere (0 : E n) 1)).induction_on (p := P)
      ⟨0, le_rfl, by simp⟩ ?_ ?_ ?_
    · rintro S T hST ⟨C,hC,hb⟩
      exact ⟨C,hC,fun z hz => hb z (hST hz)⟩
    · rintro S T ⟨C,hC,hb⟩ ⟨B,hB,hb'⟩
      refine ⟨max C B,le_max_of_le_left hC,?_⟩
      rintro z (hz|hz) t ht
      · exact (hb z hz t ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (Real.rpow_nonneg (by unfold rho; positivity) _))
      · exact (hb' z hz t ht).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
          (Real.rpow_nonneg (by unfold rho; positivity) _))
    · intro z hz
      have hz1 : ‖z.2‖ = 1 := mem_sphere_zero_iff_norm.mp hz.2
      obtain ⟨G,hG,_,ho,hr⟩ := h z (hKU hz.1) (norm_ne_zero_iff.mp (by rw [hz1]; norm_num))
      obtain ⟨ε,he,hsub⟩ := nhds_basis_closedBall.mem_iff.mp (ho.1.mem_nhds hG)
      have inc : closedBall z.1 ε ×ˢ (D ∩ closedBall z.2 ε) ⊆ G := by
        intro w hw
        apply hsub
        rw [mem_closedBall, Prod.dist_eq]
        exact max_le hw.1 hw.2.2
      obtain ⟨C,hC,hb⟩ := hr (min s (-1)) (lt_of_le_of_lt (min_le_right _ _) (by norm_num))
        _ _ (isCompact_closedBall _ _) (isClosed_sphere.inter isClosed_closedBall)
        (fun _ hw => mem_sphere_zero_iff_norm.mp hw.1) inc α β
      refine ⟨closedBall z ε ∩ (K ×ˢ D), inter_mem (mem_nhdsWithin_of_mem_nhds
        (closedBall_mem_nhds _ he)) self_mem_nhdsWithin, C,hC,?_⟩
      intro w hw t ht
      have hd := hw.1
      rw [mem_closedBall, Prod.dist_eq, max_le_iff] at hd
      exact (hb _ hd.1 _ ⟨hw.2.2,hd.2⟩ t ht).trans
        (raiseOrder (sub_le_sub (min_le_left _ _) le_rfl) hC _)
  obtain ⟨C,hC,hb⟩ := main
  obtain ⟨B,hB,h0⟩ := ha.2.2 K hKU hK α β
  refine ⟨max C B,le_max_of_le_left hC,?_⟩
  intro x hx ξ
  by_cases hξ : ξ = 0
  · subst ξ
    simpa [rho] using (h0 x hx 0).trans (mul_le_mul_of_nonneg_right (le_max_right C B)
      (Real.rpow_nonneg (by unfold rho; positivity) _))
  have hp := norm_pos_iff.mpr hξ
  have hd : ‖ξ‖⁻¹ • ξ ∈ D := mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hp.ne'])
  have e := hb (x,_) ⟨hx,hd⟩ ‖ξ‖ hp
  dsimp only at e
  rw [smul_inv_smul₀ hp.ne'] at e
  exact e.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
    (Real.rpow_nonneg (by unfold rho; positivity) _))

variable {T : Set (E n × E n)}

private structure Estimates (U : Set (E n)) (T : Set (E n × E n)) (m : ℝ) (a : Sym n) : Prop where
  op : IsOpen U
  inside : ∀ z ∈ T, z.1 ∈ U
  smooth : ContDiffOn ℝ ∞ a (U ×ˢ Set.univ)
  bounds : ∀ N, ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ T, Bound N C m a z

private lemma Estimates.raise (ha : Estimates U T m a) (h : m ≤ l) : Estimates U T l a := by
  refine ⟨ha.op,ha.inside,ha.smooth,fun N => ?_⟩
  obtain ⟨C,hC,hb⟩ := ha.bounds N
  exact ⟨C,hC,fun z hz α β hd => (hb z hz α β hd).trans
    (raiseOrder (sub_le_sub h le_rfl) hC _)⟩

private lemma Estimates.add (ha : Estimates U T m a) (hb : Estimates U T m b) :
    Estimates U T m (a+b) := by
  refine ⟨ha.op,ha.inside,ha.smooth.add hb.smooth,fun N => ?_⟩
  obtain ⟨A,hA,hf⟩ := ha.bounds N
  obtain ⟨B,hB,hg⟩ := hb.bounds N
  exact ⟨A+B,add_nonneg hA hB,fun z hz => addBd (ha.op.prod isOpen_univ)
    ⟨ha.inside z hz,trivial⟩ ha.smooth hb.smooth (hf z hz) (hg z hz)⟩

private lemma Estimates.mul (ha : Estimates U T m a) (hb : Estimates U T l b) :
    Estimates U T (m+l) (a*b) := by
  refine ⟨ha.op,ha.inside,ha.smooth.mul hb.smooth,fun N => ?_⟩
  obtain ⟨A,hA,hf⟩ := ha.bounds N
  obtain ⟨B,hB,hg⟩ := hb.bounds N
  obtain ⟨C,hC,h⟩ := product_bounds N A B hA hB
  exact ⟨C,hC,fun z hz => h ha.op (ha.inside z hz) ha.smooth hb.smooth (hf z hz) (hg z hz)⟩

open private smMix from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C01_02

private lemma Estimates.diff (ha : Estimates U T m a) (α β : MI n) :
    Estimates U T m (mixed α β a) := by
  apply Estimates.raise (m := m - degree β) _ (sub_le_self _ (by positivity))
  refine ⟨ha.op,ha.inside,smMix (ha.op.prod isOpen_univ) ha.smooth α β,fun N => ?_⟩
  obtain ⟨C,hC,h⟩ := ha.bounds (N + degree α + degree β)
  exact ⟨C,hC,fun z hz => derivative_bounds ha.op (ha.inside z hz) ha.smooth α β N (h z hz)⟩

private lemma constEst (ho : IsOpen U) (hi : ∀ z ∈ T, z.1 ∈ U) (c : ℂ) :
    Estimates U T 0 (fun _ => c) := by
  refine ⟨ho,hi,contDiffOn_const,fun N => ⟨‖c‖,norm_nonneg _,?_⟩⟩
  intro z hz α β hd
  have aux (ds : List (E n × E n)) :
      partials ds (fun _ => c) = if ds = [] then (fun _ => c) else (0 : Sym n) := by
    classical
    induction ds with
    | nil => simp [partials]
    | cons v ds ih =>
      funext x
      change fderiv ℝ (partials ds (fun _ => c)) x v = _
      rw [ih,ite_eq_right (List.cons_ne_nil _ _)]
      split
      · simp
      · simp
  classical
  unfold mixed
  rw [aux]
  split
  next e =>
    have he := congrArg List.length e
    simp [coords,List.length_flatMap,← List.sum_toFinset _ (List.nodup_finRange n)] at he
    simp [degree, he.2]
  next => simp only [Pi.zero_apply,norm_zero]; unfold rho; positivity

private lemma expansionEst (ha : Estimates U T m a) (hb : Estimates U T l b) (N : ℕ) :
    Estimates U T (m+l) (CompactComposition.expansion a b N) := by
  let f (α : MI n) : Sym n := (mixed 0 α a * mixed α 0 b) *
    (fun _ => (-Complex.I) ^ degree α / (∏ i, (Nat.factorial (α i) : ℂ)))
  have e : CompactComposition.expansion a b N = ∑ α ∈ CompactComposition.indices n N, f α := by
    funext z
    rw [Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro α _
    simp only [f,Pi.mul_apply]
    ring
  rw [e]
  generalize CompactComposition.indices n N = s
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact ⟨ha.op,ha.inside,contDiffOn_const,fun _ => ⟨0,le_rfl,fun _ _ => zeroBd⟩⟩
  | @insert α s hs ih =>
    rw [Finset.sum_insert hs]
    apply Estimates.add _ ih
    unfold f
    rw [← add_zero (m+l)]
    exact ((ha.diff _ _).mul (hb.diff _ _)).mul (constEst ha.op ha.inside _)

private lemma onSet (ha : IsSymbol U m a) {K : Set (E n)} (hk : IsCompact K)
    (hu : K ⊆ U) (ht : ∀ z ∈ T, z.1 ∈ K) : Estimates U T m a := by
  refine ⟨ha.1,fun z hz => hu (ht z hz),ha.2.1,fun N => ?_⟩
  obtain ⟨C,hC,h⟩ := finite_bounds (ha.2.2 K hu hk) N
  exact ⟨C,hC,fun z hz => h _ (ht z hz) _⟩

private lemma common (ho : IsOpen U) (hi : ∀ z ∈ T, z.1 ∈ U)
    (ha : ContDiffOn ℝ ∞ a (U ×ˢ Set.univ))
    (h : ∀ α β, ∃ C : ℝ, ∀ z ∈ T,
      ‖mixed α β a z‖ ≤ C * rho z.2 ^ (m - degree β)) : Estimates U T m a := by
  refine ⟨ho,hi,ha,fun N => ?_⟩
  choose C hc using h
  let f (u : Fin n → Fin (N+1)) : MI n := fun i => u i
  obtain ⟨M,hM⟩ := Finite.bddAbove_range
    (fun p : (Fin n → Fin (N+1)) × (Fin n → Fin (N+1)) => C (f p.1) (f p.2))
  refine ⟨max M 0,le_max_right _ _,?_⟩
  intro z hz α β hd
  apply (hc α β z hz).trans
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by unfold rho; positivity) _)
  have small (γ : MI n) (hg : degree γ ≤ N) : ∃ u, f u = γ := by
    refine ⟨fun i => ⟨γ i,Nat.lt_succ_of_le (le_trans ?_ hg)⟩,rfl⟩
    exact Finset.single_le_sum (f := γ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  obtain ⟨u,rfl⟩ := small α (by omega)
  obtain ⟨v,rfl⟩ := small β (by omega)
  exact le_max_of_le_left (hM (Set.mem_range.mpr ⟨(u,v),rfl⟩))

theorem sumExpansion {q : ℕ} {a b : Fin q → Sym n} {c : Sym n}
    {G : Set (E n × E n)} (op : OpenCone U G)
    (ha : ∀ i, IsSymbol U m (a i)) (hb : ∀ i, IsSymbol U l (b i))
    (hc : IsSymbol U (m+l) c)
    (rem : ∀ N : ℕ, 1 ≤ N → IsSymbol U (m+l-N)
      (c - ∑ i, CompactComposition.expansion (a i) (b i) N))
    (rapid : ∀ i, RapidOnCone U G (a i) ∨ RapidOnCone U G (b i)) :
    RapidOnCone U G c := by
  refine ⟨⟨_,hc⟩,op,?_⟩
  intro s hs K D hk hd unit sub α β
  rcases D.eq_empty_or_nonempty with rfl|⟨v₀,hv₀⟩
  · exact ⟨0,le_rfl,by simp⟩
  have hu : K ⊆ U := fun x hx => (op.2 (x,v₀) (sub ⟨hx,hv₀⟩)).1
  let T : Set (E n × E n) := {z | z.1 ∈ K ∧ ∃ v ∈ D, ∃ t : ℝ, 0 < t ∧ z.2 = t • v}
  have ht : ∀ z ∈ T, z.1 ∈ K := fun _ hz => hz.1
  have low {f : Sym n} (hf : RapidOnCone U G f) (r : ℝ) : Estimates U T r f := by
    obtain ⟨⟨_,hf⟩,_,bound⟩ := hf
    apply Estimates.raise (m := min r (-1)) _ (min_le_left _ _)
    apply common hf.1 (fun z hz => hu (ht z hz)) hf.2.1
    intro γ δ
    obtain ⟨C,_,hC⟩ := bound (min r (-1)) (lt_of_le_of_lt (min_le_right r _) (by norm_num))
      K D hk hd unit sub γ δ
    refine ⟨C,?_⟩
    rintro ⟨x,ξ⟩ ⟨hx,v,hv,t,hp,rfl⟩
    exact hC x hx v hv t hp
  obtain ⟨N,hN⟩ := exists_nat_gt (max (m+l-s) 0)
  have hn : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (by
    intro e
    simp [e] at hN)
  have er := (onSet (rem N hn) hk hu ht).raise (l := s)
    (by linarith [le_max_left (m+l-s) (0 : ℝ)])
  have ex (I : Finset (Fin q)) : Estimates U T s
      (∑ i ∈ I, CompactComposition.expansion (a i) (b i) N) := by
    induction I using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      exact ⟨hc.1,er.inside,contDiffOn_const,fun _ => ⟨0,le_rfl,fun _ _ => zeroBd⟩⟩
    | @insert i I hi ih =>
      rw [Finset.sum_insert hi]
      apply Estimates.add _ ih
      rcases rapid i with h|h
      · simpa using expansionEst (low h (s-l)) (onSet (hb i) hk hu ht) N
      · rw [show s = m + (s-m) by ring]
        exact expansionEst (onSet (ha i) hk hu ht) (low h (s-m)) N
  have total := er.add (ex Finset.univ)
  rw [sub_add_cancel] at total
  obtain ⟨C,hC,h⟩ := total.bounds (degree α + degree β)
  exact ⟨C,hC,fun x hx v hv t hp =>
    h (x,t • v) ⟨hx,v,hv,t,hp,rfl⟩ α β le_rfl⟩


theorem symbolProduct_conditional : Expected.symbolProduct := by
  intro n U G m l a b c ha hb hc rem rapid
  have op : OpenCone U G := rapid.elim (fun h => h.2.1) (fun h => h.2.1)
  exact sumExpansion (q := 1) (a := fun _ => a) (b := fun _ => b) op
    (fun _ => ha) (fun _ => hb) hc (by simpa using rem) (fun _ => rapid)

private lemma shrink {G H : Set (E n × E n)} (op : OpenCone U G)
    (sub : G ⊆ H) (h : RapidOnCone U H a) : RapidOnCone U G a :=
  ⟨h.1, op, fun s hs K D hk hd unit inc =>
    h.2.2 s hs K D hk hd unit (inc.trans sub)⟩

theorem sumRapidAt {q : ℕ} {a b : Fin q → Sym n} {c : Sym n} {z : E n × E n}
    (hz : z.1 ∈ U) (hn : z.2 ≠ 0)
    (ha : ∀ i, IsSymbol U m (a i)) (hb : ∀ i, IsSymbol U l (b i))
    (hc : IsSymbol U (m+l) c)
    (rem : ∀ N : ℕ, 1 ≤ N → IsSymbol U (m+l-N)
      (c - ∑ i, CompactComposition.expansion (a i) (b i) N))
    (rapid : ∀ i, Conic.RapidAt U (a i) z ∨ Conic.RapidAt U (b i) z) :
    Conic.RapidAt U c z := by
  have aux (i) : ∃ H, z ∈ H ∧ OpenCone U H ∧
      (RapidOnCone U H (a i) ∨ RapidOnCone U H (b i)) := by
    rcases rapid i with ⟨H,hz',h⟩|⟨H,hz',h⟩
    · exact ⟨H,hz',h.2.1,.inl h⟩
    · exact ⟨H,hz',h.2.1,.inr h⟩
  choose H hZ hO hR using aux
  let G := (U ×ˢ ({0}ᶜ : Set (E n))) ∩ ⋂ i, H i
  have op : OpenCone U G := by
    refine ⟨(hc.1.prod isClosed_singleton.isOpen_compl).inter
      (isOpen_iInter_of_finite fun i => (hO i).1),?_⟩
    intro w hw
    refine ⟨hw.1.1,hw.1.2,fun t ht => ⟨⟨hw.1.1,smul_ne_zero ht.ne' (show w.2 ≠ 0 from hw.1.2)⟩,
      Set.mem_iInter.mpr fun i => (hO i).2 w (Set.mem_iInter.mp hw.2 i) |>.2.2 t ht⟩⟩
  refine ⟨G,⟨⟨hz,hn⟩,Set.mem_iInter.mpr hZ⟩,sumExpansion op ha hb hc rem ?_⟩
  intro i
  have inc : G ⊆ H i := fun _ hw => Set.mem_iInter.mp hw.2 i
  exact (hR i).imp (shrink op inc) (shrink op inc)

section
variable {Ω V : Opens (E n)} {K L M : Kernel Ω} {c : Sym n}

private lemma localOrder (ha : HasLocalLeftSymbol V m K a) : IsSymbol V m a := by
  obtain ⟨_,_,h,_⟩ := ha
  exact h

theorem smoothingOfRepresentative (rep : Conic.Expected.representative)
    (ha : HasLocalLeftSymbol V m K a)
    (h : ∀ z ∈ kernelMicrosupport K, z.1 ∉ V) : Smoothing V a := by
  apply symbolSmoothing_conditional (localOrder ha)
  intro z hz hn
  apply (rep ha z hz).1.mp
  obtain ⟨_,⟨inc,_⟩,_⟩ := ha
  exact Classical.byContradiction fun k => h z ⟨inc hz,hn,k⟩ hz

theorem intersectionOfExpansion (rep : Conic.Expected.representative)
    (ha : HasLocalLeftSymbol V m K a) (hb : HasLocalLeftSymbol V l L b)
    (hc : HasLocalLeftSymbol V (m+l) M c)
    (he : ∀ N : ℕ, 1 ≤ N → IsSymbol V (m+l-N) (c - CompactComposition.expansion a b N))
    {z : E n × E n} (hz : z.1 ∈ V) (h : z ∈ kernelMicrosupport M) :
    z ∈ kernelMicrosupport K ∩ kernelMicrosupport L := by
  constructor
  · refine ⟨h.1,h.2.1,fun hr => ?_⟩
    obtain ⟨G,hzG,hG⟩ := (rep ha z hz).1.mp hr
    exact h.2.2 ⟨V,m+l,c,G,hc,hzG,symbolProduct_conditional (localOrder ha)
      (localOrder hb) (localOrder hc) he (.inl hG)⟩
  · refine ⟨h.1,h.2.1,fun hr => ?_⟩
    obtain ⟨G,hzG,hG⟩ := (rep hb z hz).1.mp hr
    exact h.2.2 ⟨V,m+l,c,G,hc,hzG,symbolProduct_conditional (localOrder ha)
      (localOrder hb) (localOrder hc) he (.inr hG)⟩
end

open _root_.JointExpansions.AN19.Composition

theorem bundleIntersectionOfExpansion (rep : Conic.Expected.representative)
    (bun : Conic.Expected.bundle)
    {p q r : ℕ} {A : SmoothAtlas n} {D : FrameBundle A r} {B : FrameBundle A q}
    {R : FrameBundle A p} {K : BundleKernel B R} {L : BundleKernel D B}
    {M : BundleKernel D R} (hk : IsBundlePsi m K) (hl : IsBundlePsi l L)
    {z : PuncturedCotangent A} (i : A.Index) (hi : z.val.1 ∈ (A.chart i).source)
    {V : Opens (E n)} (hv : A.chart i z.val.1 ∈ V)
    {a : MatrixSym n p q} {b : MatrixSym n q r} {c : MatrixSym n p r}
    (ha : LocalMatrixSymbol V m (diagonalKernel K i) a)
    (hb : LocalMatrixSymbol V l (diagonalKernel L i) b)
    (hc : LocalMatrixSymbol V (m+l) (diagonalKernel M i) c)
    (he : ∀ u v, ∀ N : ℕ, 1 ≤ N → IsSymbol V (m+l-N)
      ((fun w => c w u v) - ∑ k, CompactComposition.expansion
        (fun w => a w u k) (fun w => b w k v) N))
    (h : z ∈ bundleMicrosupport M) : z ∈ bundleMicrosupport K ∩ bundleMicrosupport L := by
  suffices ¬ (BundleRapidAt K z ∨ BundleRapidAt L z) from
    ⟨fun h' => this (.inl h'),fun h' => this (.inr h')⟩
  intro rapid
  apply h
  refine ⟨i,hi,?_⟩
  intro u v
  let w := (A.chart i z.val.1, z.val.2.coord i hi)
  apply (rep (hc u v) w hv).1.mpr
  apply sumRapidAt (z := w) hv (z.property i hi)
    (fun k => localOrder (ha u k)) (fun k => localOrder (hb k v))
    (localOrder (hc u v)) (he u v)
  intro k
  exact rapid.imp
    (fun t => (rep (ha u k) w hv).1.mp ((bun.1 hk z i hi).mp t u k))
    (fun t => (rep (hb k v) w hv).1.mp ((bun.1 hl z i hi).mp t k v))


section Scalar
variable {V W Ω : Opens (E n)}

private def singleAtlas (V : Opens (E n)) (h : Nonempty V) : SmoothAtlas n where
  Base := V
  Index := Unit
  chart _ := V.openPartialHomeomorphSubtypeCoe h
  cover _ := ⟨(),Set.mem_univ _⟩
  smooth _ _ := contDiffOn_id.congr fun _ hx =>
    (V.openPartialHomeomorphSubtypeCoe h).right_inv hx.1

private def line (A : SmoothAtlas n) : FrameBundle A 1 where
  S _ _ _ := 1
  smooth _ _ _ _ := contDiffOn_const
  unit _ _ _ := rfl
  cocycle _ _ _ _ _ _ := one_mul _

private lemma selfJac (e : OpenPartialHomeomorph V (E n)) (x : E n) (hx : x ∈ e.target) :
    absJacobian (fun t => e (e.symm t)) x = 1 := by
  have eq : (fun t => e (e.symm t)) =ᶠ[𝓝 x] id :=
    Filter.Eventually.mono (e.open_target.mem_nhds hx) fun _ hy => e.right_inv hy
  unfold absJacobian
  rw [eq.fderiv.eq_of_nhds, fderiv_id]
  simp

private def asBundle (h : Nonempty V) (K : Kernel (patch (singleAtlas V h) ())) :
    BundleKernel (line (singleAtlas V h)) (line (singleAtlas V h)) where
  val _ _ _ _ := K
  glue := by
    intro i j k l a b φ hφ
    classical
    change Unit at i j k l
    cases i; cases j; cases k; cases l
    refine ⟨fun _ _ => φ,?_,by simp⟩
    intro c d
    have hac := Subsingleton.elim a c
    have hdb := Subsingleton.elim d b
    subst c d
    funext z
    rw [Set.indicator_apply]
    split
    next hz =>
      let e := V.openPartialHomeomorphSubtypeCoe h
      change φ z = (1 : Matrix (Fin 1) (Fin 1) ℂ) a a * (1 : Matrix (Fin 1) (Fin 1) ℂ) b b *
        φ (e (e.symm z.1),e (e.symm z.2)) * (absJacobian (fun t => e (e.symm t)) z.1 : ℂ)
      rw [selfJac e _ hz.1.1,e.right_inv hz.1.1,e.right_inv hz.2.1]
      simp
    next hz => exact image_eq_zero_of_notMem_tsupport fun hw => hz (hφ hw)

theorem scalarSmooth (smooth : BundleCalculus.Expected.smoothing)
    (K : Kernel V) (hk : ∀ r, IsPsi r K) : IsSmoothingKernel K := by
  by_cases h : Nonempty V
  · let A := singleAtlas V h
    have he : patch A () = V := SetLike.coe_injective (V.openPartialHomeomorphSubtypeCoe_target h)
    suffices ∀ L : Kernel (patch A ()), (∀ r, IsPsi r L) → IsSmoothingKernel L by
      rw [he] at this
      exact this K hk
    intro L hl
    apply show BundleCalculus.Smooth (asBundle h L) → IsSmoothingKernel L from
      fun g => g.2 () 0 0
    apply (smooth _).mp
    intro r
    refine ⟨?_,fun _ _ _ => hl r⟩
    intro i j a b
    obtain ⟨f,hf,eq⟩ := (hl r).1
    refine ⟨f,hf.mono ?_,fun φ hp => eq φ (hp.trans ?_)⟩ <;>
      exact fun z hz => ⟨hz.1,fun e => hz.2 (congrArg (A.chart ()).symm e)⟩
  · refine ⟨0,contDiffOn_const,?_⟩
    intro φ
    have e : φ = 0 := by
      ext z
      exact image_eq_zero_of_notMem_tsupport fun hz => h ⟨_,(φ.tsupport_subset hz).1⟩
    rw [e,map_zero]
    simp [kernelPairing]

open KernelLimit
open private Realized realized_add from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.ProperAction

private lemma restrictAmplitude {p : E n × E n × E n → ℂ} {K : Kernel V}
    (hK : IsAmplitudeKernel p K) (inc : W ≤ V) (hp : IsAmplitude W m p) :
    ∃ L : Kernel W, KernelRestriction K L ∧ Realized m L := by
  obtain ⟨L,hL,_⟩ := distributionLimit hp
  refine ⟨L,⟨inc,fun φ => ?_⟩,p,hp,hL⟩
  obtain ⟨χ,hχ⟩ := exists_cutoff n
  exact tendsto_nhds_unique (hK χ hχ (extendKernelTest inc φ)) (hL χ hχ φ)

private lemma localExtension {g : E n × E n → ℂ} (hg : ContDiffOn ℝ ∞ g (kernelDomain V : Set _))
    {x : E n} (hx : x ∈ V) :
    ∃ W : Opens (E n), x ∈ W ∧ W ≤ V ∧ ∃ f : E n × E n → ℂ, ContDiff ℝ ∞ f ∧
      Set.EqOn f g (kernelDomain W) := by
  obtain ⟨S,hs,hi,hv⟩ := exists_compact_between (isCompact_singleton (x := x))
    V.isOpen (Set.singleton_subset_iff.mpr hx)
  obtain ⟨T,ht,hi',htv⟩ := exists_compact_between hs V.isOpen hv
  obtain ⟨b,hb,_,supp,one⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    (isOpen_interior.prod isOpen_interior) (hs.prod hs).isClosed (Set.prod_mono hi' hi')
  let f := fun z => (b z : ℂ) * g z
  refine ⟨⟨interior S,isOpen_interior⟩,hi rfl,interior_subset.trans hv,f,?_,?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ T ×ˢ T
    · exact (Complex.ofRealCLM.contDiff.comp hb).contDiffAt.mul
        (hg.contDiffAt ((kernelDomain V).isOpen.mem_nhds (Set.prod_mono htv htv hz)))
    apply contDiffAt_const (c := (0 : ℂ)) |>.congr_of_eventuallyEq
    filter_upwards [(ht.prod ht).isClosed.isOpen_compl.mem_nhds hz] with w hw
    have hn : w ∉ Function.support b := by
      rw [supp]
      exact fun h => hw (Set.prod_mono interior_subset interior_subset h)
    simp [f,not_not.mp (show ¬ b w ≠ 0 from hn)]
  · intro z hz
    simp [f,(one z).mp (Set.prod_mono interior_subset interior_subset hz)]

private lemma smoothOnOverlap (rep : Conic.Expected.representative) {K : Kernel Ω}
    (ha : HasLocalLeftSymbol V m K a)
    (empty : ∀ z ∈ kernelMicrosupport K, z.1 ∉ W) (r : ℝ) :
    IsSymbol (V ⊓ W : Opens (E n)) r a := by
  have h := localOrder ha
  let D := V ⊓ W
  have hd : IsSymbol D m a :=
    ⟨D.isOpen,h.2.1.mono (Set.prod_mono (show D ≤ V from inf_le_left) Set.Subset.rfl),
      fun C hc => h.2.2 C (hc.trans (show D ≤ V from inf_le_left))⟩
  apply symbolSmoothing_conditional hd _ r
  intro z hz hn
  have hr : KernelRapidAt K z := by
    obtain ⟨_,⟨inc,_⟩,_⟩ := ha
    exact Classical.byContradiction fun e => empty z ⟨inc hz.1,hn,e⟩ hz.2
  obtain ⟨G,hzG,hg⟩ := (rep ha z hz.1).1.mp hr
  refine ⟨G ∩ ((D : Set _) ×ˢ Set.univ),⟨hzG,hz,trivial⟩,⟨_,hd⟩,
    ⟨hg.2.1.1.inter (D.isOpen.prod isOpen_univ),?_⟩,?_⟩
  · intro w hw
    have hh := hg.2.1.2 w hw.1
    exact ⟨hw.2.1,hh.2.1,fun t ht => ⟨hh.2.2 t ht,hw.2.1,trivial⟩⟩
  · intro t ht C F hC hF u sub
    exact hg.2.2 t ht C F hC hF u (sub.trans Set.inter_subset_left)

theorem localSmoothing_conditional (smooth : BundleCalculus.Expected.smoothing)
    (rep : Conic.Expected.representative) : Expected.localSmoothing := by
  intro n U V m K L hK hL empty
  obtain ⟨inc,eq⟩ := hL
  apply scalarSmooth smooth
  intro r
  constructor
  · obtain ⟨g,hg,eg⟩ := hK.1
    refine ⟨g,hg.mono (fun z hz => ⟨⟨inc hz.1.1,inc hz.1.2⟩,hz.2⟩),?_⟩
    intro φ hφ
    rw [← eq]
    exact eg _ (fun z hz => ⟨⟨inc (hφ hz).1.1,inc (hφ hz).1.2⟩,(hφ hz).2⟩)
  intro x hx
  rcases subsingleton_or_nontrivial (E n) with h|h
  · obtain ⟨D,hd,J,⟨du,ej⟩,p,hp,hj⟩ := hK.2 x (inc hx)
    let W := D ⊓ V
    have wd : W ≤ D := inf_le_left
    have hw : IsAmplitude W r p := by
      refine ⟨W.isOpen,hp.2.1.mono (Set.prod_mono wd (Set.prod_mono wd Set.Subset.rfl)),?_⟩
      intro C hc hC F hf hF α γ β
      obtain ⟨B,hB,hb⟩ := hp.2.2 C (hc.trans wd) hC F (hf.trans wd) hF α γ β
      refine ⟨B,hB,fun y hy z hz ξ => ?_⟩
      have e : rho ξ = 1 := by simp [rho,Subsingleton.elim ξ 0]
      simpa only [e,Real.one_rpow] using hb y hy z hz ξ
    obtain ⟨Q,⟨_,eQ⟩,hq⟩ := restrictAmplitude hj wd hw
    refine ⟨W,⟨hd,hx⟩,Q,⟨inf_le_right,?_⟩,hq⟩
    intro φ
    rw [← eq,← eQ,← ej]
    rfl
  obtain ⟨ξ,hξ⟩ := exists_ne (0 : E n)
  have rapid : KernelRapidAt K (x,ξ) :=
    Classical.byContradiction fun e => empty (x,ξ) ⟨inc hx,hξ,e⟩ hx
  obtain ⟨D,t,a,G,ha,hG,hg⟩ := rapid
  have hd : x ∈ D := (hg.2.1.2 _ hG).1
  have hs := smoothOnOverlap rep ha empty r
  obtain ⟨J,⟨du,ej⟩,_,P,hP,g,hg,eg⟩ := ha
  obtain ⟨W,hw,wd,f,hf,ef⟩ := localExtension hg hd
  let Y := W ⊓ V
  have yd : Y ≤ D := le_trans inf_le_left wd
  have yv : Y ≤ V := inf_le_right
  have yi : Y ≤ D ⊓ V := le_inf yd yv
  have hy : IsSymbol Y r a :=
    ⟨Y.isOpen,hs.2.1.mono (Set.prod_mono yi Set.Subset.rfl),fun C hc => hs.2.2 C (hc.trans yi)⟩
  obtain ⟨Q,⟨_,eQ⟩,hq⟩ := restrictAmplitude hP yd (leftAmplitude hy)
  obtain ⟨p,hp,ep⟩ := ProperAction.smooth_amplitude hf Y r
  obtain ⟨R,hR,_⟩ := distributionLimit hp
  refine ⟨Y,⟨hw,hx⟩,Q+R,⟨yv,?_⟩,realized_add hq ⟨p,hp,hR⟩⟩
  intro φ
  have pair : kernelPairing f φ = kernelPairing g (extendKernelTest yd φ) := by
    apply MeasureTheory.integral_congr_ae
    filter_upwards with z
    change f z * φ z = g z * φ z
    by_cases hz : z ∈ tsupport φ
    · have hm := φ.tsupport_subset hz
      rw [ef (show z ∈ kernelDomain W from ⟨hm.1.1,hm.2.1⟩)]
    · simp [image_eq_zero_of_notMem_tsupport hz]
  rw [← eq,add_apply,ep R hR,pair,← eg,sub_apply,
    ← eQ,← ej,add_sub_cancel]
  rfl

end Scalar

section Cotangent
variable {A : SmoothAtlas n} {x : A.Base} {i j k : A.Index}

private lemma transitionAt (hi : x ∈ (A.chart i).source) (j : A.Index) :
    transition A j i (A.chart i x) = A.chart j x := by
  unfold transition
  rw [(A.chart i).left_inv hi]

private lemma overlapNhds (hi : x ∈ (A.chart i).source) (hj : x ∈ (A.chart j).source) :
    overlap A j i ∈ 𝓝 (A.chart i x) := by
  have ht := (A.chart i).map_source hi
  refine inter_mem ((A.chart i).open_target.mem_nhds ht) ?_
  apply (A.chart i).symm.continuousAt ht
  exact (A.chart j).open_source.mem_nhds (by rwa [(A.chart i).left_inv hi])

private lemma transitionDiff (hi : x ∈ (A.chart i).source) (hj : x ∈ (A.chart j).source) :
    DifferentiableAt ℝ (transition A j i) (A.chart i x) :=
  ((A.smooth j i).contDiffAt (overlapNhds hi hj)).differentiableAt (by simp)

private lemma cotAt (hi : x ∈ (A.chart i).source) (j : A.Index) (ξ : E n) :
    cotangentTransition A j i (A.chart i x) ξ =
      ContinuousLinearMap.adjoint (fderiv ℝ (transition A i j) (A.chart j x)) ξ := by
  unfold cotangentTransition
  rw [transitionAt hi]

private lemma cotSelf (hi : x ∈ (A.chart i).source) (ξ : E n) :
    cotangentTransition A i i (A.chart i x) ξ = ξ := by
  have eq : transition A i i =ᶠ[𝓝 (A.chart i x)] id := by
    filter_upwards [overlapNhds hi hi] with t ht
    exact (A.chart i).right_inv ht.1
  rw [cotAt hi,eq.fderiv.eq_of_nhds,fderiv_id]
  rw [ContinuousLinearMap.adjoint_id]
  rfl

private lemma cotCompose (hi : x ∈ (A.chart i).source) (hj : x ∈ (A.chart j).source)
    (hk : x ∈ (A.chart k).source) (ξ : E n) :
    cotangentTransition A k i (A.chart i x) ξ =
      cotangentTransition A k j (A.chart j x) (cotangentTransition A j i (A.chart i x) ξ) := by
  have eq : transition A i k =ᶠ[𝓝 (A.chart k x)] transition A i j ∘ transition A j k := by
    filter_upwards [overlapNhds hk hj] with t ht
    simp only [Function.comp_apply,transition,(A.chart j).left_inv ht.2]
  have hf : DifferentiableAt ℝ (transition A i j) (transition A j k (A.chart k x)) := by
    rw [transitionAt hk]
    exact transitionDiff hj hi
  rw [cotAt hi,cotAt hj,cotAt hi,eq.fderiv.eq_of_nhds,
    fderiv_comp _ hf (transitionDiff hk hj),transitionAt hk,ContinuousLinearMap.adjoint_comp]
  rfl

theorem chartCovector (hi : x ∈ (A.chart i).source) {ξ : E n} (hn : ξ ≠ 0) :
    ∃ p : AtlasCovector A x, p.coord i hi = ξ ∧ ∀ j hj, p.coord j hj ≠ 0 := by
  refine ⟨⟨fun j _ => cotangentTransition A j i (A.chart i x) ξ,
    fun j k hj hk => cotCompose hi hk hj ξ⟩,cotSelf hi ξ,?_⟩
  intro j hj he
  have e := cotCompose hi hj hi ξ
  change cotangentTransition A j i (A.chart i x) ξ = 0 at he
  rw [cotSelf hi,he] at e
  exact hn (e.trans (map_zero _))

end Cotangent

theorem smoothing_conditional (smooth : BundleCalculus.Expected.smoothing)
    (rep : Conic.Expected.representative) (bun : Conic.Expected.bundle) : Expected.smoothing := by
  intro n p q A B R m K hk empty
  refine ⟨hk.1,?_⟩
  intro i u v
  apply localSmoothing_conditional smooth rep (hk.2 i u v) ⟨le_rfl,fun _ => rfl⟩
  intro z hz _
  have hi := (A.chart i).map_target hz.1
  obtain ⟨t,ht,hn⟩ := chartCovector (A := A) (i := i) hi hz.2.1
  let w : PuncturedCotangent A := ⟨⟨(A.chart i).symm z.1,t⟩,hn⟩
  have h : BundleRapidAt K w := by
    by_contra h'
    exact Set.notMem_empty w (empty ▸ (show w ∈ bundleMicrosupport K from h'))
  have hr := (bun.1 hk w i hi).mp h u v
  apply hz.2.2
  change KernelRapidAt _ (A.chart i ((A.chart i).symm z.1),t.coord i hi) at hr
  rwa [(A.chart i).right_inv hz.1,ht] at hr


section Tensor
open JointAnalysis.AN07 WithSeminorms
variable {V : Opens (E n)}

private def flatten (φ : KernelTest V) : TestSpace (productOpen V V) := by
  let e := splitCoords n n
  have sub : tsupport (φ ∘ e) ⊆ e ⁻¹' tsupport φ :=
    closure_minimal (fun _ h => subset_tsupport φ h) ((isClosed_tsupport _).preimage e.continuous)
  exact ⟨_,φ.contDiff.comp e.contDiff,
    (e.toHomeomorph.isCompact_preimage.mpr φ.hasCompactSupport).of_isClosed_subset
      (isClosed_tsupport _) sub,sub.trans (Set.preimage_mono φ.tsupport_subset)⟩

private def unflatten : TestSpace (productOpen V V) →ₗ[ℂ] KernelTest V := by
  let e := (splitCoords n n).symm
  refine { toFun := fun φ => ?_, map_add' := ?_, map_smul' := ?_ }
  · have sub : tsupport (φ ∘ e) ⊆ e ⁻¹' tsupport φ :=
      closure_minimal (fun _ h => subset_tsupport φ h) ((isClosed_tsupport _).preimage e.continuous)
    refine ⟨_,φ.contDiff.comp e.contDiff,
      (e.toHomeomorph.isCompact_preimage.mpr φ.hasCompactSupport).of_isClosed_subset
        (isClosed_tsupport _) sub,?_⟩
    intro z hz
    have mem : splitCoords n n (e z) ∈ kernelDomain V := φ.tsupport_subset (sub hz)
    rw [show splitCoords n n (e z) = z from (splitCoords n n).apply_symm_apply _] at mem
    exact mem
  · intro f g; apply TestFunction.ext; intro z; rfl
  · intro c f; apply TestFunction.ext; intro z; rfl

private lemma unflatten_cont (C : Compacts (E (n+n))) (hc : (C : Set (E (n+n))) ⊆ (productOpen V V : Set (E (n+n)))) :
    Continuous (unflatten ∘ P102.U4.stageInclusion ℂ hc) := by
  let e := (splitCoords n n).symm.toContinuousLinearMap
  let D : Compacts (E n × E n) :=
    ⟨e ⁻¹' C,(splitCoords n n).symm.toHomeomorph.isCompact_preimage.mpr C.isCompact⟩
  have hd : (D : Set (E n × E n)) ⊆ (kernelDomain V : Set _) := by
    intro z hz
    have mem : splitCoords n n ((splitCoords n n).symm z) ∈ kernelDomain V := hc hz
    rwa [ContinuousLinearEquiv.apply_symm_apply] at mem
  let L : P102.U4.FixedSupport (n+n) ℂ C →ₗ[ℂ] ContDiffMapSupportedIn (E n × E n) ℂ ⊤ D :=
    { toFun := fun f => .of_support_subset (f.contDiff.comp e.contDiff)
        (fun _ h => f.support_subset h)
      map_add' := fun _ _ => ContDiffMapSupportedIn.ext fun _ => rfl
      map_smul' := fun _ _ => ContDiffMapSupportedIn.ext fun _ => rfl }
  have hL : Continuous L := by
    refine continuous_of_isBounded (ContDiffMapSupportedIn.withSeminorms ..)
      (ContDiffMapSupportedIn.withSeminorms ..) L
      (.of_real fun i => ⟨{i}, ‖e‖ ^ i, fun f => ?_⟩)
    simp only [Finset.sup_singleton]
    apply (ContDiffMapSupportedIn.seminorm_top_le_iff ℂ (by positivity) _ _).mpr
    intro z _
    change ‖iteratedFDeriv ℝ i (f ∘ e) z‖ ≤ _
    rw [e.iteratedFDeriv_comp_right f.contDiff z (by exact_mod_cast le_top)]
    apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
    rw [mul_comm]
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    exact mul_le_mul_of_nonneg_left
      (ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℂ) (by positivity)
  exact (TestFunction.ofSupportedInCLM ℂ hd).continuous.comp hL

theorem kernelExt {K L : Kernel V} (h : ∀ u v, kernelAction K u v = kernelAction L u v) :
    K = L := by
  apply ContinuousLinearMap.ext
  intro φ
  obtain ⟨C,hc,x,s,hx,hs,ht⟩ := productApproximation n n V V (flatten φ)
  have he : productSpan V V ≤ LinearMap.ker ((K-L).toLinearMap.comp unflatten) := by
    apply Submodule.span_le.mpr
    rintro ψ ⟨f,g,eq⟩
    have e : unflatten ψ = kernelTensor f g := by
      apply TestFunction.ext
      intro z
      change ψ ((splitCoords n n).symm z) = f z.1 * g z.2
      rw [eq,ContinuousLinearEquiv.apply_symm_apply]
    change K (unflatten ψ) - L (unflatten ψ) = 0
    rw [e]
    exact sub_eq_zero.mpr (h g f)
  have t := (unflatten_cont C hc).continuousAt.tendsto.comp ht
  have e : unflatten (flatten φ) = φ := by
    apply TestFunction.ext
    intro z
    exact congrArg φ ((splitCoords n n).apply_symm_apply z)
  rw [Function.comp_apply,hx,e] at t
  apply tendsto_nhds_unique (K.continuous.continuousAt.tendsto.comp t)
  apply (L.continuous.continuousAt.tendsto.comp t).congr'
  exact Eventually.of_forall fun j => (sub_eq_zero.mp (he (hs j))).symm

end Tensor

section LocalProduct
open ProperAction CompactComposition KernelLimit
open private pair_apply pair_ext pairCLM times from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.ProperAction

variable {Ω V : Opens (E n)} {K L M : Kernel Ω}

private def extendTest (h : V ≤ Ω) (u : TestSpace V) : TestSpace Ω :=
  ⟨u,u.contDiff,u.hasCompactSupport,u.tsupport_subset.trans h⟩

private def whole (u : TestSpace V) : TestSpace (n := n) ⊤ :=
  extendTest le_top u

private lemma localizeOrder (V : Opens (E n)) (ha : IsSymbol Set.univ m a) :
    IsSymbol V m a :=
  ⟨V.isOpen,ha.2.1.mono (Set.prod_mono (Set.subset_univ _) Set.Subset.rfl),
    fun C _ => ha.2.2 C (Set.subset_univ _)⟩

private lemma localizeAction (h : V ≤ Ω) (ha : IsSymbol Set.univ m a)
    (act : ∀ u v : TestSpace V, kernelAction K (extendTest h u) (extendTest h v) =
      testPairing (Op a u) v) : HasLocalLeftSymbol V m K a := by
  have hs := localizeOrder V ha
  obtain ⟨A,hA,_⟩ := distributionLimit (leftAmplitude hs)
  let D : Kernel V := K.comp (TestFunction.monoCLM ℂ)
  have hr : KernelRestriction K D := by
    refine ⟨h,fun φ => ?_⟩
    change K _ = K (TestFunction.monoCLM ℂ φ)
    congr 1
    apply TestFunction.ext
    intro z
    have hd : kernelDomain V ≤ kernelDomain Ω := Set.prod_mono h h
    rw [TestFunction.monoCLM_apply,ite_eq_left ⟨le_rfl,hd⟩]
    rfl
  have eq : D = A := by
    apply kernelExt
    intro u v
    obtain ⟨_,e⟩ := hr
    rw [agreement hs hA,← act]
    exact (e (kernelTensor v u)).symm
  refine ⟨D,hr,hs,A,hA,?_⟩
  rw [eq,sub_self]
  exact ⟨0,contDiffOn_const,fun φ => by simp [kernelPairing]⟩

private lemma cutSymbol (hK : IsPsi m K) (χ ψ : TestSpace Ω) :
    ∃ a, IsSymbol Set.univ m a ∧ CompactComposition.Base (tsupport χ) a ∧
      ∀ u v, kernelAction K (times ψ u) (times χ v) = testPairing (Op a u) v := by
  obtain ⟨p,Q,hp,hQ,eq⟩ := local_rectangle hK χ ψ
  obtain ⟨a,ha,hs,act⟩ := localized_amplitude hp hQ χ ψ
  exact ⟨a,ha,hs,fun u v => ((eq (whole u) (whole v)).1.trans (act (whole u) (whole v)))⟩

private lemma timesExtend (h : V ≤ Ω) {χ : TestSpace Ω} (hc : ∀ x ∈ V, χ x = 1)
    (u : TestSpace V) : times χ (extendTest h u) = extendTest h u := by
  apply TestFunction.ext
  intro x
  change u x * χ x = u x
  by_cases hx : x ∈ tsupport u
  · rw [hc _ (u.tsupport_subset hx),mul_one]
  · simp [image_eq_zero_of_notMem_tsupport hx]

private lemma opOutput {ψ : TestSpace Ω} {u w : TestSpace Ω}
    (hb : IsSymbol Set.univ l b) (hs : CompactComposition.Base (tsupport ψ) b)
    (act : ∀ v : TestSpace Ω, testPairing (Op b u) v = testPairing w (times ψ v)) :
    Op b u = ⇑(times ψ w) := by
  have sub : tsupport (Op b u) ⊆ tsupport ψ := by
    apply closure_minimal _ (isClosed_tsupport _)
    intro x hx
    by_contra e
    apply hx
    simp [Op,inverseFourier,hs x e]
  let y : TestSpace Ω := ⟨_,smooth_op hb (whole u),
    IsCompact.of_isClosed_subset ψ.hasCompactSupport (isClosed_tsupport _) sub,
    sub.trans ψ.tsupport_subset⟩
  suffices y = times ψ w by exact congrArg DFunLike.coe this
  apply pair_ext
  intro v
  rw [pair_apply,pair_apply]
  change testPairing (Op b u) v = _
  rw [act]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with x
  change w x * (v x * ψ x) = w x * ψ x * v x
  ring

theorem localProduct_conditional (rep : Conic.Expected.representative) :
    Expected.localProduct := by
  intro n U m l K L M hk hl hm z hz
  obtain ⟨P,T,act,prod⟩ := hm
  obtain ⟨χ,hχ⟩ := compact_cutoff (U := U) isCompact_singleton
    (Set.singleton_subset_iff.mpr hz.1)
  obtain ⟨η,_,_,insertK⟩ := insert_cutoff hk.2 χ
  obtain ⟨ψ,hψ⟩ := compact_cutoff (U := U)
    (IsCompact.union η.hasCompactSupport (isCompact_singleton (x := z.1)))
    (Set.union_subset η.tsupport_subset (Set.singleton_subset_iff.mpr hz.1))
  obtain ⟨a,ha,sa,ea⟩ := cutSymbol hk.1 χ ψ
  obtain ⟨b,hb,sb,eb⟩ := cutSymbol hl.1 ψ χ
  have hh := (hχ z.1 rfl).and (hψ z.1 (.inr rfl))
  obtain ⟨D,hd,ho,hzD⟩ := _root_.mem_nhds_iff.mp (inter_mem (U.isOpen.mem_nhds hz.1) hh)
  let V : Opens (E n) := ⟨D,ho⟩
  have vu : V ≤ U := fun _ h => (hd h).1
  let ext := extendTest vu
  have ec (u : TestSpace V) : times χ (ext u) = ext u :=
    timesExtend vu (fun _ h => (hd h).2.1) u
  have ep (u : TestSpace V) : times ψ (ext u) = ext u :=
    timesExtend vu (fun _ h => (hd h).2.2) u
  have ka : HasLocalLeftSymbol V m K a := by
    apply localizeAction vu ha
    intro u v
    have e := ea (ext u) (ext v)
    rw [ep,ec] at e
    exact e
  have lb : HasLocalLeftSymbol V l L b := by
    apply localizeAction vu hb
    intro u v
    have e := eb (ext u) (ext v)
    rw [ec,ep] at e
    exact e
  have hc := symbolExpansion χ.hasCompactSupport ψ.hasCompactSupport sa sb ha hb
  have mc : HasLocalLeftSymbol V (m+l) M (composeSymbol a b) := by
    apply localizeAction vu hc.1
    intro u v
    have out : Op b (ext u) = ⇑(times ψ (T (ext u))) := by
      apply opOutput hb sb
      intro w
      rw [← eb,ec,act.1]
    have eq (w : TestSpace U) :
        kernelAction K w (ext v) = kernelAction K (times ψ w) (ext v) := by
      have aux : times η (times ψ w) = times η w := by
        apply TestFunction.ext
        intro x
        change w x * ψ x * η x = w x * η x
        by_cases hx : x ∈ tsupport η
        · rw [(hψ x (.inl hx)).self_of_nhds,mul_one]
        · simp [image_eq_zero_of_notMem_tsupport hx]
      have e := (insertK w (ext v)).1
      have f := (insertK (times ψ w) (ext v)).1
      change kernelAction K w (times χ (ext v)) = kernelAction K (times η w) (times χ (ext v)) at e
      change kernelAction K (times ψ w) (times χ (ext v)) =
        kernelAction K (times η (times ψ w)) (times χ (ext v)) at f
      rw [ec] at e
      rw [ec,aux] at f
      exact e.trans f.symm
    have e := ea (times ψ (T (ext u))) (ext v)
    rw [ec] at e
    change kernelAction M (ext u) (ext v) = _
    rw [prod,eq,eq (times ψ (T (ext u))),e]
    have Eact : Op a (times ψ (T (ext u))) = Op (composeSymbol a b) u := by
      funext x
      have E := (exactComposition χ.hasCompactSupport ψ.hasCompactSupport sa sb ha hb).2.2 (ext u) x
      rw [out] at E
      exact E
    rw [Eact]
    rfl
  exact intersectionOfExpansion rep ka lb mc (fun N _ => localizeOrder V (hc.2 N)) hzD hz

end LocalProduct

section Multipliers
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {D : Opens X} {g : X → ℂ}

omit [FiniteDimensional ℝ X] in
private lemma extendByZero {S : Set X} (hs : IsOpen S) {C : Set X} (hc : IsClosed C)
    (inc : C ⊆ S) (hg : ContDiffOn ℝ ∞ g S) (hz : ∀ x ∉ C, g x = 0) :
    ContDiff ℝ ∞ g := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases h : x ∈ C
  · exact hg.contDiffAt (hs.mem_nhds (inc h))
  exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    (Filter.Eventually.mono (hc.isOpen_compl.mem_nhds h) hz)

private def weightTest (hg : ContDiffOn ℝ ∞ g (D : Set _)) :
    TestFunction D ℂ ⊤ →L[ℂ] TestFunction D ℂ ⊤ := by
  let F (φ : TestFunction D ℂ ⊤) : TestFunction D ℂ ⊤ :=
    ⟨fun z => φ z * g z,extendByZero D.isOpen (isClosed_tsupport _) φ.tsupport_subset
      (φ.contDiff.contDiffOn.mul hg) (fun _ h => by simp [image_eq_zero_of_notMem_tsupport h]),
      φ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) tsupport_mul_subset_left,
      tsupport_mul_subset_left.trans φ.tsupport_subset⟩
  refine TestFunction.mkCLM ℂ F (fun φ ψ => TestFunction.ext fun z => add_mul _ _ _)
    (fun c φ => TestFunction.ext fun z => mul_assoc c _ _) ?_
  intro C hc
  obtain ⟨S,hs,hi,hv⟩ := exists_compact_between C.isCompact D.isOpen hc
  obtain ⟨b,hb,_,supp,one⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    isOpen_interior C.isCompact.isClosed hi
  have hd : ContDiff ℝ ∞ (fun z => (b z : ℂ) * g z) := by
    apply extendByZero D.isOpen hs.isClosed hv ((Complex.ofRealCLM.contDiff.comp hb).contDiffOn.mul hg)
    intro z hz
    have hn : z ∉ Function.support b := by rw [supp]; exact fun h => hz (interior_subset h)
    simp [not_not.mp (show ¬ b z ≠ 0 from hn)]
  let B : TestFunction D ℂ ⊤ →L[ℂ] TestFunction D ℂ ⊤ :=
    TestFunction.bilinLeftCLM (ContinuousLinearMap.mul ℂ ℂ) hd
  apply (B.continuous.comp (TestFunction.ofSupportedInCLM ℂ hc).continuous).congr
  intro φ
  apply TestFunction.ext
  intro z
  change φ z * ((b z : ℂ) * g z) = φ z * g z
  by_cases hz : z ∈ C
  · simp [(one z).mp hz]
  · simp [φ.zero_on_compl hz]

end Multipliers

section BundleCut
open BundleCalculus
variable {p q r : ℕ} {A : SmoothAtlas n} {B : FrameBundle A q} {R : FrameBundle A p}
  {K : BundleKernel B R} {i j : A.Index}

private def ChartSmooth (A : SmoothAtlas n) (c : A.Base → ℂ) :=
  ∀ i, ContDiffOn ℝ ∞ (fun t => c ((A.chart i).symm t)) (patch A i : Set _)

private lemma liftSupport (χ : TestSpace (patch A i)) :
    Function.support (liftCut A i χ) ⊆ (A.chart i).symm '' tsupport χ := by
  intro x hx
  have hi : x ∈ (A.chart i).source := by
    by_contra e
    exact hx (Set.indicator_of_notMem e _)
  refine ⟨_,subset_tsupport χ ?_,(A.chart i).left_inv hi⟩
  simpa only [Function.mem_support,liftCut,Set.indicator_of_mem hi] using hx

private lemma liftCompact (χ : TestSpace (patch A i)) :
    IsCompact ((A.chart i).symm '' tsupport χ) :=
  χ.hasCompactSupport.image_of_continuousOn
    ((A.chart i).symm.continuousOn.mono χ.tsupport_subset)

private lemma liftSmooth (χ : TestSpace (patch A i)) : ChartSmooth A (liftCut A i χ) := by
  intro j t ht
  let x := (A.chart j).symm t
  by_cases hx : x ∈ (A.chart i).source
  · have ov : t ∈ overlap A i j := ⟨ht,hx⟩
    have ho : overlap A i j ∈ 𝓝 t := by
      have e := overlapNhds (A := A) (i := j) (j := i) ((A.chart j).map_target ht) hx
      rwa [(A.chart j).right_inv ht] at e
    apply ContDiffAt.contDiffWithinAt
    apply (χ.contDiff.contDiffAt.comp t ((A.smooth i j).contDiffAt ho)).congr_of_eventuallyEq
    filter_upwards [ho] with w hw
    exact Set.indicator_of_mem (show (A.chart j).symm w ∈ (A.chart i).source from hw.2) (fun x => χ (A.chart i x))
  · have hn : x ∉ (A.chart i).symm '' tsupport χ := by
      rintro ⟨y,hy,e⟩
      exact hx (e ▸ (A.chart i).map_target (χ.tsupport_subset hy))
    apply ContDiffAt.contDiffWithinAt
    apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [(A.chart j).symm.continuousAt ht
      ((liftCompact χ).isClosed.isOpen_compl.mem_nhds hn)] with y hy
    exact not_not.mp fun e => hy (liftSupport χ e)

variable {c d : A.Base → ℂ}
private def factor (c d : A.Base → ℂ) (i j : A.Index) (z : E n × E n) :=
  c ((A.chart i).symm z.1) * d ((A.chart j).symm z.2)

private lemma factorSmooth (hc : ChartSmooth A c) (hd : ChartSmooth A d) (i j : A.Index) :
    ContDiffOn ℝ ∞ (factor (A := A) c d i j) (rectangle (patch A i) (patch A j) : Set _) :=
  ((hc i).comp contDiffOn_fst (fun _ h => h.1)).mul
    ((hd j).comp contDiffOn_snd (fun _ h => h.2))

private def weightedKernel (K : BundleKernel B R) (hc : ChartSmooth A c) (hd : ChartSmooth A d) :
    BundleKernel B R where
  val i j a b := (K.val i j a b).comp (weightTest (factorSmooth hc hd i j))
  glue := by
    intro i j k l a b φ hφ
    obtain ⟨ψ,hψ,eq⟩ := K.glue i j k l a b φ hφ
    obtain ⟨θ,hθ,e⟩ := K.glue i j k l a b (weightTest (factorSmooth hc hd i j) φ)
      (tsupport_mul_subset_left.trans hφ)
    refine ⟨ψ,hψ,e.trans ?_⟩
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro v _
    change K.val k l u v _ = K.val k l u v _
    congr 1
    apply TestFunction.ext
    intro z
    change θ u v z = ψ u v z * factor (A := A) c d k l z
    rw [hθ,hψ]
    by_cases hz : z ∈ overlap A i k ×ˢ overlap A j l
    · rw [Set.indicator_of_mem hz,Set.indicator_of_mem hz]
      let w := (transition A i k z.1,transition A j l z.2)
      have ef : factor (A := A) c d i j w = factor (A := A) c d k l z := by
        simp only [factor,w,transition,(A.chart i).left_inv hz.1.2,(A.chart j).left_inv hz.2.2]
      change _ * (φ w * factor (A := A) c d i j w) * _ = _
      rw [ef]
      unfold w
      ring
    · rw [Set.indicator_of_notMem hz,Set.indicator_of_notMem hz,zero_mul]

private lemma closedSupport (K : BundleKernel B R) : IsClosed (bundleKernelSupport K) := by
  rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
  intro z hz
  obtain ⟨i,j,W,hi,hj,ho,hw,hs,h⟩ := not_not.mp hz
  have ht := ((A.chart i).continuousAt hi).comp (continuousAt_fst (p := z))
  have ht' := ((A.chart j).continuousAt hj).comp (continuousAt_snd (p := z))
  filter_upwards [continuousAt_fst ((A.chart i).open_source.mem_nhds hi),
    continuousAt_snd ((A.chart j).open_source.mem_nhds hj),
    (ht.prodMk_nhds ht') (ho.mem_nhds hw)] with y yi yj yw
  exact fun e => e ⟨i,j,W,yi,yj,ho,yw,hs,h⟩

private lemma weightedProper (hc : ChartSmooth A c) (hd : ChartSmooth A d)
    (hk : BundleProperlySupported K) : BundleProperlySupported (weightedKernel K hc hd) := by
  have inc : bundleKernelSupport (weightedKernel K hc hd) ⊆ bundleKernelSupport K := by
    intro z hz
    rintro ⟨i,j,W,hi,hj,ho,hw,hs,h⟩
    exact hz ⟨i,j,W,hi,hj,ho,hw,hs,fun a b φ hφ =>
      h a b _ (tsupport_mul_subset_left.trans hφ)⟩
  exact ⟨fun C h => (hk.1 C h).of_isClosed_subset
      ((closedSupport _).inter (h.isClosed.preimage continuous_fst))
      (Set.inter_subset_inter inc Set.Subset.rfl),
    fun C h => (hk.2 C h).of_isClosed_subset
      ((closedSupport _).inter (h.isClosed.preimage continuous_snd))
      (Set.inter_subset_inter inc Set.Subset.rfl)⟩

open MeasureTheory in
private lemma weightedSmooth (hc : ChartSmooth A c) (hd : ChartSmooth A d)
    (hk : BundleSmoothOffDiagonal K)
    (sep : ∀ x, (∀ᶠ y in 𝓝 x, c y = 0) ∨ (∀ᶠ y in 𝓝 x, d y = 0)) :
    Smooth (weightedKernel K hc hd) := by
  have aux (i j : A.Index) (a : Fin p) (b : Fin q) :
      ∃ g : E n × E n → ℂ, ContDiffOn ℝ ∞ g (rectangle (patch A i) (patch A j) : Set _) ∧
        ∀ φ, (weightedKernel K hc hd).val i j a b φ =
          ∫ z, g z * φ z ∂(euclideanVolume n).prod (euclideanVolume n) := by
    obtain ⟨f,hf,ef⟩ := hk i j a b
    let F := factor (A := A) c d i j
    let X := fun z : E n × E n => (A.chart i).symm z.1
    let Y := fun z : E n × E n => (A.chart j).symm z.2
    let D := rectangle (patch A i) (patch A j)
    have cx (z) (hz : z ∈ D) : ContinuousAt X z :=
      ((A.chart i).symm.continuousAt hz.1).comp continuousAt_fst
    have cy (z) (hz : z ∈ D) : ContinuousAt Y z :=
      ((A.chart j).symm.continuousAt hz.2).comp continuousAt_snd
    have vanish (z) (hz : z ∈ D) (e : X z = Y z) : ∀ᶠ w in 𝓝 z, F w = 0 := by
      rcases sep (X z) with h|h
      · filter_upwards [(cx z hz).eventually h] with w hw
        exact mul_eq_zero_of_left hw _
      · rw [e] at h
        filter_upwards [(cy z hz).eventually h] with w hw
        exact mul_eq_zero_of_right _ hw
    refine ⟨fun z => f z * F z,?_,?_⟩
    · intro z hz
      apply ContDiffAt.contDiffWithinAt
      by_cases e : X z = Y z
      · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
        filter_upwards [vanish z hz e] with w hw
        exact mul_eq_zero_of_right _ hw
      have hn : ∀ᶠ w in 𝓝 z, X w ≠ Y w := ((cx z hz).ne_iff_eventually_ne (cy z hz)).mp e
      exact (hf.contDiffAt (inter_mem (D.isOpen.mem_nhds hz) hn)).mul
        ((factorSmooth hc hd i j).contDiffAt (D.isOpen.mem_nhds hz))
    · intro φ
      let ψ := weightTest (factorSmooth hc hd i j) φ
      change K.val i j a b ψ = _
      rw [ef ψ]
      · apply integral_congr_ae
        filter_upwards with z
        change f z * (φ z * F z) = f z * F z * φ z
        ring
      · intro z hz
        have h := ψ.tsupport_subset hz
        refine ⟨h,fun e => ?_⟩
        have he : ψ =ᶠ[𝓝 z] (fun _ => 0) := by
          filter_upwards [vanish z h e] with w hw
          exact mul_eq_zero_of_right (φ w) hw
        exact (notMem_tsupport_iff_eventuallyEq.mpr he) hz
  constructor
  · intro i j a b
    obtain ⟨g,hg,eg⟩ := aux i j a b
    exact ⟨g,hg.mono (fun _ hz => hz.1),fun φ _ => eg φ⟩
  · exact fun i a b => aux i i a b

private lemma overlapOpen (A : SmoothAtlas n) (j i : A.Index) : IsOpen (overlap A j i) := by
  apply isOpen_iff_mem_nhds.mpr
  intro t ht
  have e := overlapNhds (A := A) (i := i) (j := j) ((A.chart i).map_target ht.1) ht.2
  rwa [(A.chart i).right_inv ht.1] at e

private lemma transitionMaps (A : SmoothAtlas n) (j i : A.Index) :
    Set.MapsTo (transition A j i) (overlap A j i) (overlap A i j) := by
  intro t ht
  refine ⟨(A.chart j).map_source ht.2,?_⟩
  change (A.chart j).symm (A.chart j ((A.chart i).symm t)) ∈ (A.chart i).source
  rw [(A.chart j).left_inv ht.2]
  exact (A.chart i).map_target ht.1

private lemma ownLift (χ : TestSpace (patch A i)) {t : E n} (ht : t ∈ patch A i) :
    liftCut A i χ ((A.chart i).symm t) = χ t := by
  rw [liftCut,Set.indicator_of_mem ((A.chart i).map_target ht),(A.chart i).right_inv ht]

private lemma cutOverlap (ψ : TestSpace (patch A i)) (u : TestSpace (patch A j)) :
    tsupport (weightTest (liftSmooth ψ j) u) ⊆ overlap A i j := by
  intro t ht
  have hu := (weightTest (liftSmooth ψ j) u).tsupport_subset ht
  refine ⟨hu,?_⟩
  by_contra hn
  have e : (A.chart j).symm t ∉ (A.chart i).symm '' tsupport ψ := by
    rintro ⟨x,hx,h⟩
    apply hn
    change (A.chart j).symm t ∈ (A.chart i).source
    rw [← h]
    exact (A.chart i).map_target (ψ.tsupport_subset hx)
  apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) ht
  filter_upwards [(A.chart j).symm.continuousAt hu
    ((liftCompact ψ).isClosed.isOpen_compl.mem_nhds e)] with y hy
  exact mul_eq_zero_of_right (u y)
    (show liftCut A i ψ ((A.chart j).symm y) = 0 from not_not.mp fun h => hy (liftSupport ψ h))

private def shift (B : FrameBundle A q) (ψ : TestSpace (patch A i))
    (b a : Fin q) (u : TestSpace (patch A j)) : TestSpace (patch A i) := by
  let t := weightTest (liftSmooth ψ j) u
  let f := (overlap A j i).indicator (fun y =>
    B.S i j (transition A j i y) b a * t (transition A j i y))
  let S := transition A i j '' tsupport t
  have hs : IsCompact S :=
    t.hasCompactSupport.image_of_continuousOn ((A.smooth i j).continuousOn.mono (cutOverlap ψ u))
  have inc : S ⊆ overlap A j i := Set.image_subset_iff.mpr
    (fun _ h => transitionMaps A i j (cutOverlap ψ u h))
  have hz : Function.support f ⊆ S := by
    intro y hy
    by_cases h : y ∈ overlap A j i
    · simp only [Function.mem_support,f,Set.indicator_of_mem h] at hy
      refine ⟨_,subset_tsupport t (right_ne_zero_of_mul hy),?_⟩
      simp only [transition,(A.chart j).left_inv h.2,(A.chart i).right_inv h.1]
    exact (hy (Set.indicator_of_notMem h _)).elim
  have ht : tsupport f ⊆ S := closure_minimal hz hs.isClosed
  refine ⟨f,extendByZero (overlapOpen A j i) hs.isClosed inc ?_
      (fun _ hn => not_not.mp fun h => hn (hz h)),
    hs.of_isClosed_subset (isClosed_tsupport _) ht,fun _ h => (inc (ht h)).1⟩
  have he : ContDiffOn ℝ ∞ (transition A j i) (overlap A j i) := A.smooth j i
  exact (((B.smooth i j b a).comp he (transitionMaps A j i)).mul
    (t.contDiff.comp_contDiffOn he)).congr fun _ h => Set.indicator_of_mem h _

private lemma shiftEq (B : FrameBundle A q) (ψ : TestSpace (patch A i))
    (b a : Fin q) (u : TestSpace (patch A j)) (y : E n) :
    shift B ψ b a u y = (overlap A j i).indicator (fun t =>
      B.S i j (transition A j i t) b a *
        weightTest (liftSmooth ψ j) u (transition A j i t)) y := rfl

private lemma selfJacAtlas (A : SmoothAtlas n) (i : A.Index) {x} (hx : x ∈ patch A i) :
    absJacobian (transition A i i) x = 1 := by
  have eq : transition A i i =ᶠ[𝓝 x] id :=
    Filter.Eventually.mono ((A.chart i).open_target.mem_nhds hx) fun _ hy => (A.chart i).right_inv hy
  unfold absJacobian
  rw [eq.fderiv.eq_of_nhds,fderiv_id]
  simp

private lemma changeInput (K : BundleKernel B R) (ψ : TestSpace (patch A i))
    (a : Fin p) (b : Fin q) (u : TestSpace (patch A j)) (v : TestSpace (patch A i)) :
    K.val i j a b (productTest v (weightTest (liftSmooth ψ j) u)) =
      ∑ d, kernelAction (diagonalKernel K i a d) (shift B ψ d b u) v := by
  let t := weightTest (liftSmooth ψ j) u
  have hs : tsupport (productTest v t) ⊆ overlap A i i ×ˢ overlap A i j := by
    have sub : tsupport (productTest v t) ⊆ tsupport v ×ˢ tsupport t := by
      apply closure_minimal _ ((isClosed_tsupport _).prod (isClosed_tsupport _))
      intro z hz
      change v z.1 * t z.2 ≠ 0 at hz
      exact ⟨subset_tsupport v (left_ne_zero_of_mul hz),subset_tsupport t (right_ne_zero_of_mul hz)⟩
    exact sub.trans (Set.prod_mono (fun _ h => ⟨v.tsupport_subset h,(A.chart i).map_target (v.tsupport_subset h)⟩) (cutOverlap ψ u))
  obtain ⟨θ,hθ,eθ⟩ := K.glue i j i i a b (productTest v t) hs
  rw [eθ,Finset.sum_eq_single a]
  · apply Finset.sum_congr rfl
    intro d _
    change K.val i i a d _ = K.val i i a d _
    congr 1
    apply TestFunction.ext
    intro z
    change θ a d z = v z.1 * shift B ψ d b u z.2
    rw [hθ,shiftEq]
    by_cases h : z.1 ∈ overlap A i i
    · by_cases g : z.2 ∈ overlap A j i
      · rw [Set.indicator_of_mem (show z ∈ overlap A i i ×ˢ overlap A j i from ⟨h,g⟩),
          Set.indicator_of_mem g,R.unit i _ h.1,selfJacAtlas A i h.1,
          show transition A i i z.1 = z.1 from (A.chart i).right_inv h.1]
        change _ * _ * (v z.1 * t _) * _ = _
        simp only [Matrix.one_apply_eq,Complex.ofReal_one,mul_one,one_mul]
        change _ = _ * (_ * t _)
        ring
      · rw [Set.indicator_of_notMem (show z ∉ overlap A i i ×ˢ overlap A j i from fun e => g e.2),
          Set.indicator_of_notMem g,mul_zero]
    · rw [Set.indicator_of_notMem (show z ∉ overlap A i i ×ˢ overlap A j i from fun e => h e.1),
        image_eq_zero_of_notMem_tsupport (f := ⇑v) (x := z.1) (fun e =>
          h ⟨v.tsupport_subset e,(A.chart i).map_target (v.tsupport_subset e)⟩),zero_mul]
  · intro c _ h
    apply Finset.sum_eq_zero
    intro d _
    have hz : θ c d = 0 := by
      apply TestFunction.ext
      intro z
      rw [hθ]
      by_cases g : z ∈ overlap A i i ×ˢ overlap A j i
      · rw [Set.indicator_of_mem g,R.unit i _ g.1.1,Matrix.one_apply_ne h.symm]
        simp
      · rw [Set.indicator_of_notMem g]; rfl
    rw [hz,map_zero]
  · simp

private def singleTest {V : Opens (E n)} (a : Fin p) (v : TestSpace V) (b : Fin p) :
    TestSpace V := if b = a then v else 0

private lemma rowAction (K : BundleKernel B R) (a : Fin p) (u : Tests A j q)
    (v : TestSpace (patch A i)) :
    bundleKernelAction K i j u (singleTest a v) =
      ∑ b, K.val i j a b (productTest v (u b)) := by
  unfold bundleKernelAction
  rw [Finset.sum_eq_single a]
  · simp [singleTest]
  · intro c _ h
    apply Finset.sum_eq_zero
    intro b _
    have e : productTest (singleTest a v c) (u b) = 0 := by
      apply TestFunction.ext
      intro z
      change singleTest a v c z.1 * u b z.2 = 0
      simp [singleTest,h]
    rw [e,map_zero]
  · simp

private lemma entryAction (K : BundleKernel B R) (a : Fin p) (b : Fin q)
    (u v : TestSpace (patch A i)) :
    bundleKernelAction K i i (singleTest b u) (singleTest a v) =
      kernelAction (diagonalKernel K i a b) u v := by
  rw [rowAction,Finset.sum_eq_single b]
  · rw [show singleTest b u b = u from ite_eq_left rfl]; rfl
  · intro c _ h
    have e : productTest v (singleTest b u c) = 0 := by
      apply TestFunction.ext
      intro z
      change v z.1 * singleTest b u c z.2 = 0
      simp [singleTest,h]
    rw [e,map_zero]
  · simp

private def evalTest {V : Opens (E n)} (z : E n) : TestSpace V →ₗ[ℂ] ℂ where
  toFun f := f z
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def inputMap {V : Opens (E n)} (L : Kernel V) (v : TestSpace V) :
    TestSpace V →ₗ[ℂ] ℂ where
  toFun u := kernelAction L u v
  map_add' u w := by
    unfold kernelAction
    rw [← map_add]
    congr 1
    apply TestFunction.ext
    intro z
    exact mul_add (v z.1) (u z.2) (w z.2)
  map_smul' c u := by
    change L (kernelTensor v (c • u)) = c • L (kernelTensor v u)
    rw [← map_smul]
    congr 1
    apply TestFunction.ext
    intro z
    exact mul_left_comm (v z.1) c (u z.2)

private def moved (B : FrameBundle A q) (ψ : TestSpace (patch A i))
    (u : Tests A j q) (b : Fin q) : TestSpace (patch A i) :=
  ∑ a, shift B ψ b a (u a)

private lemma moved_apply (B : FrameBundle A q) (ψ : TestSpace (patch A i))
    (u : Tests A j q) (b : Fin q) (x : E n) :
    moved B ψ u b x = components B i j u x b * ψ x := by
  change evalTest x (∑ a, shift B ψ b a (u a)) = _
  rw [map_sum]
  simp only [evalTest,LinearMap.coe_mk,AddHom.coe_mk,shiftEq,components]
  by_cases h : x ∈ overlap A j i
  · simp only [Set.indicator_of_mem h,Matrix.mulVec,dotProduct,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    have he : liftCut A i ψ ((A.chart j).symm (transition A j i x)) = ψ x := by
      unfold transition
      rw [(A.chart j).left_inv h.2,ownLift ψ h.1]
    change _ * (u a _ * liftCut A i ψ _) = _
    rw [he,mul_assoc]
  · simp [Set.indicator_of_notMem h]

private lemma splitRow (K : BundleKernel B R) (χ ψ : TestSpace (patch A i))
    (hd : ChartSmooth A (fun x => 1 - liftCut A i ψ x))
    (a : Fin p) (u : Tests A j q) (v : TestSpace (patch A i))
    (hv : ∀ x ∈ tsupport v, χ x = 1) :
    bundleKernelAction K i j u (singleTest a v) -
      bundleKernelAction (weightedKernel K (liftSmooth χ) hd) i j u (singleTest a v) =
      ∑ b, inputMap (diagonalKernel K i a b) v (moved B ψ u b) := by
  rw [rowAction,rowAction,← Finset.sum_sub_distrib]
  simp only [moved,map_sum]
  rw [Finset.sum_comm (f := fun b c => inputMap (diagonalKernel K i a b) v (shift B ψ b c (u c)))]
  apply Finset.sum_congr rfl
  intro b _
  change K.val i j a b _ - K.val i j a b _ = ∑ d,
    kernelAction (diagonalKernel K i a d) (shift B ψ d b (u b)) v
  rw [← changeInput,← map_sub]
  congr 1
  apply TestFunction.ext
  intro z
  change v z.1 * u b z.2 - v z.1 * u b z.2 *
    (liftCut A i χ ((A.chart i).symm z.1) * (1 - liftCut A i ψ ((A.chart j).symm z.2))) =
    v z.1 * (u b z.2 * liftCut A i ψ ((A.chart j).symm z.2))
  by_cases hz : z.1 ∈ tsupport v
  · rw [ownLift χ (v.tsupport_subset hz),hv _ hz]; ring
  · simp [image_eq_zero_of_notMem_tsupport hz]

open ProperAction
open private times pair_apply pair_ext from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.ProperAction

private lemma localOutput {D : FrameBundle A r} (L : BundleKernel D B)
    (ψ : TestSpace (patch A i)) (c : Fin r) (u : TestSpace (patch A i))
    {N : ℕ} {s : Fin N → A.Index} {w : (k : Fin N) → Tests A (s k) q}
    (ho : Output L i (singleTest c u) N s w) (b : Fin q) (v : TestSpace (patch A i)) :
    kernelAction (diagonalKernel L i b c) u (times ψ v) =
      testPairing (∑ k, moved B ψ (w k) b : TestSpace (patch A i)) v := by
  rw [← entryAction,ho,Finset.sum_eq_single b]
  · rw [show singleTest b (times ψ v) b = times ψ v from ite_eq_left rfl]
    apply MeasureTheory.integral_congr_ae
    filter_upwards with x
    change _ * (v x * ψ x) = evalTest x (∑ k, moved B ψ (w k) b) * v x
    rw [map_sum]
    simp only [evalTest,LinearMap.coe_mk,AddHom.coe_mk,moved_apply,← Finset.sum_mul]
    ring
  · intro d _ h
    simp [testPairing,singleTest,h]
  · simp

private lemma localCompose {D : FrameBundle A r} {L : BundleKernel D B} {M S : BundleKernel D R}
    (χ ψ : TestSpace (patch A i)) (hd : ChartSmooth A (fun x => 1 - liftCut A i ψ x))
    (prod : Product K L M) (ps : Product (weightedKernel K (liftSmooth χ) hd) L S)
    (a : Fin p) (c : Fin r) (u v : TestSpace (patch A i)) (hv : ∀ x ∈ tsupport v, χ x = 1) :
    ∃ y : Tests A i q, (∀ b w, kernelAction (diagonalKernel L i b c) u (times ψ w) =
        testPairing (y b) w) ∧
      kernelAction (diagonalKernel M i a c - diagonalKernel S i a c) u v =
        ∑ b, kernelAction (diagonalKernel K i a b) (y b) v := by
  obtain ⟨N,s,w,ho⟩ := (prod i (singleTest c u)).1
  refine ⟨fun b => ∑ k, moved B ψ (w k) b,localOutput L ψ c u ho,?_⟩
  change kernelAction (diagonalKernel M i a c) u v - kernelAction (diagonalKernel S i a c) u v = _
  rw [← entryAction,← entryAction,(prod _ _).2 _ _ _ ho,(ps _ _).2 _ _ _ ho,
    ← Finset.sum_sub_distrib]
  simp_rw [splitRow K χ ψ hd a _ v hv]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  exact (map_sum (inputMap (diagonalKernel K i a b) v) (fun k => moved B ψ (w k) b)
    Finset.univ).symm

end BundleCut

section Sums
open KernelLimit MeasureTheory
variable {V Ω : Opens (E n)} {q : ℕ}

private lemma sumSymbol {f : Fin q → Sym n} (ha : ∀ i, IsSymbol Set.univ m (f i)) :
    IsSymbol Set.univ m (∑ i, f i) := by
  refine ⟨isOpen_univ,?_,?_⟩
  · simp only [show (∑ i, f i) = fun z => ∑ i, f i z by funext z; rw [Finset.sum_apply]]
    exact ContDiffOn.sum (fun i _ => (ha i).2.1)
  intro C _ hc α β
  let T := C ×ˢ (Set.univ : Set (E n))
  have e (s : Finset (Fin q)) : Estimates Set.univ T m (∑ i ∈ s, f i) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      exact ⟨isOpen_univ,fun _ _ => trivial,contDiffOn_const,fun _ => ⟨0,le_rfl,fun _ _ => zeroBd⟩⟩
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact (onSet (ha i) hc (Set.subset_univ _) (T := T) (fun _ h => h.1)).add ih
  obtain ⟨B,hB,h⟩ := (e Finset.univ).bounds (degree α + degree β)
  exact ⟨B,hB,fun x hx ξ => h (x,ξ) ⟨hx,trivial⟩ α β le_rfl⟩

private lemma pairingIntegral (ha : IsSymbol Set.univ m a) (u v : TestSpace V) :
    testPairing (Op a u) v = coeff n *
      ∫ z : E n × E n, phaseInput a u z.1 z.2 * v z.2 ∂volume := by
  change _ = coeff n * ∫ z : E n × E n, phaseInput a u z.1 z.2 * v z.2 ∂volume.prod volume
  rw [integral_prod_symm _ (phase_integrable (localizeOrder V ha) u v),← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [integral_mul_const,← mul_assoc]
  rfl

private lemma pairingSum {f : Fin q → Sym n} (ha : ∀ i, IsSymbol Set.univ m (f i))
    (u v : TestSpace V) :
    testPairing (Op (∑ i, f i) u) v = ∑ i, testPairing (Op (f i) u) v := by
  rw [pairingIntegral (sumSymbol ha)]
  simp_rw [show ∀ i, testPairing (Op (f i) u) v = _ from fun i => pairingIntegral (ha i) u v]
  rw [← Finset.mul_sum,← integral_finsetSum _ (fun i _ =>
    phase_integrable (localizeOrder V (ha i)) u v)]
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  simp only [phaseInput,Finset.sum_apply,Finset.sum_mul,Finset.mul_sum]

private lemma addSmooth {M S : Kernel Ω} (hs : IsSmoothingKernel S)
    (h : HasLocalLeftSymbol V m (M-S) a) : HasLocalLeftSymbol V m M a := by
  obtain ⟨Q,⟨inc,e⟩,ha,P,hp,g,hg,eg⟩ := h
  obtain ⟨f,hf,ef⟩ := hs
  let D : Kernel V := S.comp (TestFunction.monoCLM ℂ)
  have ed (φ : KernelTest V) : D φ = S (extendKernelTest inc φ) := by
    change S (TestFunction.monoCLM ℂ φ) = S _
    congr 1
    apply TestFunction.ext
    intro z
    have hd : kernelDomain V ≤ kernelDomain Ω := Set.prod_mono inc inc
    rw [TestFunction.monoCLM_apply,ite_eq_left ⟨le_rfl,hd⟩]
    rfl
  have ff : ContDiffOn ℝ ∞ f (kernelDomain V : Set _) :=
    hf.mono (Set.prod_mono inc inc)
  refine ⟨Q+D,⟨inc,?_⟩,ha,P,hp,g+f,hg.add ff,?_⟩
  · intro φ
    rw [add_apply,← e,sub_apply,ed,sub_add_cancel]
  intro φ
  have hi {b : E n × E n → ℂ} (hb : ContDiffOn ℝ ∞ b (kernelDomain V : Set _)) :
      Integrable (fun z => b z * φ z) ((euclideanVolume n).prod (euclideanVolume n)) := by
    have hφ : ContDiff ℝ ∞ (fun z => b z * φ z) :=
      extendByZero (kernelDomain V).isOpen (isClosed_tsupport _) φ.tsupport_subset
        (hb.mul φ.contDiff.contDiffOn) (fun _ h => by simp [image_eq_zero_of_notMem_tsupport h])
    unfold euclideanVolume
    exact hφ.continuous.integrable_of_hasCompactSupport
      (φ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) tsupport_mul_subset_right)
  rw [add_sub_right_comm,add_apply,eg,ed,ef]
  unfold kernelPairing
  simp only [Pi.add_apply,add_mul]
  rw [integral_add (hi hg) (hi ff)]
  rfl

end Sums

section BundleProduct
open BundleCalculus ProperAction CompactComposition
open private times times_one pair_ext pair_apply from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.ProperAction

variable {p q r : ℕ} {A : SmoothAtlas n} {B : FrameBundle A q} {R : FrameBundle A p}
  {D : FrameBundle A r} {K : BundleKernel B R} {L : BundleKernel D B}
  {M S : BundleKernel D R} {i : A.Index} {V Ω : Opens (E n)}

private lemma separated (χ ψ : TestSpace (patch A i))
    (hp : ∀ x ∈ tsupport χ, ∀ᶠ y in 𝓝 x, ψ y = 1) (x : A.Base) :
    (∀ᶠ y in 𝓝 x, liftCut A i χ y = 0) ∨ (∀ᶠ y in 𝓝 x, 1 - liftCut A i ψ y = 0) := by
  by_cases h : x ∈ (A.chart i).symm '' tsupport χ
  · obtain ⟨t,ht,rfl⟩ := h
    have hi := (A.chart i).map_target (χ.tsupport_subset ht)
    have hh := hp t ht
    rw [← (A.chart i).right_inv (χ.tsupport_subset ht)] at hh
    right
    filter_upwards [(A.chart i).open_source.mem_nhds hi,
      ((A.chart i).continuousAt hi).eventually hh] with y hy he
    rw [liftCut,Set.indicator_of_mem hy,he,sub_self]
  · left
    filter_upwards [(liftCompact χ).isClosed.isOpen_compl.mem_nhds h] with y hy
    exact not_not.mp fun e => hy (liftSupport χ e)

private lemma outputEq {ψ : TestSpace Ω} {u w : TestSpace Ω}
    (hb : IsSymbol Set.univ l b) (hs : CompactComposition.Base (tsupport ψ) b)
    (act : ∀ v : TestSpace Ω, testPairing (Op b u) v = testPairing w v) :
    Op b u = ⇑w ∧ tsupport w ⊆ tsupport ψ := by
  have sub : tsupport (Op b u) ⊆ tsupport ψ := by
    apply closure_minimal _ (isClosed_tsupport _)
    intro x hx
    by_contra e
    apply hx
    simp [Op,inverseFourier,hs x e]
  let y : TestSpace Ω := ⟨_,smooth_op hb (whole u),
    IsCompact.of_isClosed_subset ψ.hasCompactSupport (isClosed_tsupport _) sub,
    sub.trans ψ.tsupport_subset⟩
  have eq : y = w := by
    apply pair_ext
    intro v
    rw [pair_apply,pair_apply]
    exact act v
  subst w
  exact ⟨rfl,sub⟩

private lemma symbolFromCut {P : Kernel Ω} {χ ψ : TestSpace Ω} (h : V ≤ Ω)
    (hc : ∀ x ∈ V, χ x = 1) (hp : ∀ x ∈ V, ψ x = 1) (ha : IsSymbol Set.univ m a)
    (act : ∀ u v, kernelAction P (times ψ u) (times χ v) = testPairing (Op a u) v) :
    HasLocalLeftSymbol V m P a := by
  apply localizeAction h ha
  intro u v
  have e := act (extendTest h u) (extendTest h v)
  rw [timesExtend h hp,timesExtend h hc] at e
  exact e

private lemma chartSymbol (χ ψ θ : TestSpace (patch A i))
    (hd : ChartSmooth A (fun x => 1 - liftCut A i ψ x))
    (prod : Product K L M) (ps : Product (weightedKernel K (liftSmooth χ) hd) L S)
    (hs : Smooth S) (h : V ≤ patch A i) (hc : ∀ x ∈ V, χ x = 1)
    (ht : ∀ x ∈ tsupport ψ, ∀ᶠ y in 𝓝 x, θ y = 1)
    (a : Fin p) (c : Fin r) (f g : Fin q → Sym n)
    (hf : ∀ b, IsSymbol Set.univ m (f b))
    (sf : ∀ b, CompactComposition.Base (tsupport χ) (f b))
    (ef : ∀ b u v, kernelAction (diagonalKernel K i a b) (times θ u) (times χ v) =
      testPairing (Op (f b) u) v)
    (hg : ∀ b, IsSymbol Set.univ l (g b))
    (sg : ∀ b, CompactComposition.Base (tsupport ψ) (g b))
    (eg : ∀ b u v, kernelAction (diagonalKernel L i b c) (times χ u) (times ψ v) =
      testPairing (Op (g b) u) v) :
    HasLocalLeftSymbol V (m+l) (diagonalKernel M i a c)
      (∑ b, composeSymbol (f b) (g b)) := by
  have sym (b) := (symbolExpansion χ.hasCompactSupport ψ.hasCompactSupport
    (sf b) (sg b) (hf b) (hg b)).1
  apply addSmooth (hs.2 i a c)
  apply localizeAction h (sumSymbol sym)
  intro u v
  obtain ⟨y,ey,ep⟩ := localCompose χ ψ hd prod ps a c (extendTest h u) (extendTest h v)
    (fun x hx => hc _ (v.tsupport_subset hx))
  rw [ep,pairingSum sym]
  apply Finset.sum_congr rfl
  intro b _
  have out : Op (g b) (extendTest h u) = ⇑(y b) ∧ tsupport (y b) ⊆ tsupport ψ := by
    apply outputEq (hg b) (sg b)
    intro w
    rw [← eg,timesExtend h hc,ey]
  have e := ef b (y b) (extendTest h v)
  rw [times_one ht out.2,timesExtend h hc] at e
  rw [e]
  have eop : Op (f b) (y b) = Op (composeSymbol (f b) (g b)) u := by
    funext x
    have he := (exactComposition χ.hasCompactSupport ψ.hasCompactSupport
      (sf b) (sg b) (hf b) (hg b)).2.2 (extendTest h u) x
    rw [out.1] at he
    exact he
  rw [eop]
  rfl

set_option maxHeartbeats 800000 in
theorem product_conditional (smooth : BundleCalculus.Expected.smoothing)
    (ideal : BundleCalculus.Expected.ideal) (rep : Conic.Expected.representative)
    (bun : Conic.Expected.bundle) : Expected.product := by
  intro n p q r A D B R m l K L M hk hl prod z hz
  obtain ⟨i,hi⟩ := A.cover z.val.1
  let x := A.chart i z.val.1
  have hx : x ∈ patch A i := (A.chart i).map_source hi
  obtain ⟨χ,hχ⟩ := compact_cutoff (U := patch A i) isCompact_singleton
    (Set.singleton_subset_iff.mpr hx)
  obtain ⟨ψ,hψ⟩ := compact_cutoff (U := patch A i) χ.hasCompactSupport χ.tsupport_subset
  obtain ⟨θ,hθ⟩ := compact_cutoff (U := patch A i) ψ.hasCompactSupport ψ.tsupport_subset
  have hd : ChartSmooth A (fun y => 1 - liftCut A i ψ y) :=
    fun j => contDiffOn_const.sub (liftSmooth ψ j)
  have hw := weightedSmooth (liftSmooth χ) hd hk.2.1 (separated χ ψ hψ)
  obtain ⟨S,ps,_,hs⟩ := ideal (m := m)
    ⟨weightedProper (liftSmooth χ) hd hk.1,(smooth _).mpr hw m⟩ hl (.inl hw)
  have h1 := hχ x rfl
  have h2 := hψ x (subset_tsupport χ (show χ x ≠ 0 by rw [h1.self_of_nhds]; exact one_ne_zero))
  have h3 := hθ x (subset_tsupport ψ (show ψ x ≠ 0 by rw [h2.self_of_nhds]; exact one_ne_zero))
  obtain ⟨W,sub,ho,hxW⟩ := _root_.mem_nhds_iff.mp
    (inter_mem ((patch A i).isOpen.mem_nhds hx) (h1.and (h2.and h3)))
  let V : Opens (E n) := ⟨W,ho⟩
  have inc : V ≤ patch A i := fun _ h => (sub h).1
  have hc : ∀ y ∈ V, χ y = 1 := fun _ h => (sub h).2.1
  have hp : ∀ y ∈ V, ψ y = 1 := fun _ h => (sub h).2.2.1
  have ht : ∀ y ∈ V, θ y = 1 := fun _ h => (sub h).2.2.2
  choose f hf sf ef using fun a b => cutSymbol (hk.2.2 i a b) χ θ
  choose g hg sg eg using fun b c => cutSymbol (hl.2.2 i b c) ψ χ
  let F : MatrixSym n p q := fun w => Matrix.of fun a b => f a b w
  let G : MatrixSym n q r := fun w => Matrix.of fun b c => g b c w
  let H : MatrixSym n p r := fun w => Matrix.of fun a c =>
    (∑ b, composeSymbol (f a b) (g b c)) w
  apply bundleIntersectionOfExpansion rep bun hk.2 hl.2 i hi (V := V) hxW
    (a := F) (b := G) (c := H) _ _ _ _ hz
  · exact fun a b => symbolFromCut inc hc ht (hf a b) (ef a b)
  · exact fun b c => symbolFromCut inc hp hc (hg b c) (eg b c)
  · exact fun a c => chartSymbol χ ψ θ hd prod ps hs inc hc hθ a c (f a) (fun b => g b c)
      (hf a) (sf a) (ef a) (fun b => hg b c) (fun b => sg b c) (fun b => eg b c)
  · intro a c N _
    change IsSymbol V (m+l-N) ((∑ b, composeSymbol (f a b) (g b c)) -
      ∑ b, expansion (f a b) (g b c) N)
    rw [← Finset.sum_sub_distrib]
    exact localizeOrder V (sumSymbol fun b => (symbolExpansion χ.hasCompactSupport
      ψ.hasCompactSupport (sf a b) (sg b c) (hf a b) (hg b c)).2 N)

end BundleProduct
end JointExpansions.AN19.MicroIdeal

theorem _root_.«JointExpansions».«AN19».«MicroIdeal».«localProduct» : _root_.«JointExpansions».«AN19».«MicroIdeal».«Expected».«localProduct» :=
  @_root_.«JointExpansions».«AN19».«MicroIdeal».«localProduct_conditional» (@_root_.«JointExpansions».«AN19».«Conic».«representative»)
theorem _root_.«JointExpansions».«AN19».«MicroIdeal».«localSmoothing» : _root_.«JointExpansions».«AN19».«MicroIdeal».«Expected».«localSmoothing» :=
  @_root_.«JointExpansions».«AN19».«MicroIdeal».«localSmoothing_conditional» (@_root_.«JointExpansions».«AN19».«BundleCalculus».«smoothing») (@_root_.«JointExpansions».«AN19».«Conic».«representative»)
theorem _root_.«JointExpansions».«AN19».«MicroIdeal».«product» : _root_.«JointExpansions».«AN19».«MicroIdeal».«Expected».«product» :=
  @_root_.«JointExpansions».«AN19».«MicroIdeal».«product_conditional» (@_root_.«JointExpansions».«AN19».«BundleCalculus».«smoothing») (@_root_.«JointExpansions».«AN19».«BundleCalculus».«ideal») (@_root_.«JointExpansions».«AN19».«Conic».«representative») (@_root_.«JointExpansions».«AN19».«Conic».«bundle»)
theorem _root_.«JointExpansions».«AN19».«MicroIdeal».«smoothing» : _root_.«JointExpansions».«AN19».«MicroIdeal».«Expected».«smoothing» :=
  @_root_.«JointExpansions».«AN19».«MicroIdeal».«smoothing_conditional» (@_root_.«JointExpansions».«AN19».«BundleCalculus».«smoothing») (@_root_.«JointExpansions».«AN19».«Conic».«representative») (@_root_.«JointExpansions».«AN19».«Conic».«bundle»)
theorem _root_.«JointExpansions».«AN19».«MicroIdeal».«symbolProduct» : _root_.«JointExpansions».«AN19».«MicroIdeal».«Expected».«symbolProduct» :=
  @_root_.«JointExpansions».«AN19».«MicroIdeal».«symbolProduct_conditional»
theorem _root_.«JointExpansions».«AN19».«MicroIdeal».«symbolSmoothing» : _root_.«JointExpansions».«AN19».«MicroIdeal».«Expected».«symbolSmoothing» :=
  @_root_.«JointExpansions».«AN19».«MicroIdeal».«symbolSmoothing_conditional»
