import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultD01_02
import Mathlib.Analysis.Convex.Integral
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.UniformPullbackAverage
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Quantize
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.EquivariantSeamSmoothing
noncomputable section
namespace IndexGeometry.GEO12.Equivariant.Relative
open ExpandedFA.Fredholm Psi.Summand Set
open scoped _root_.Manifold ContDiff
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 400000
variable {L H G : Type} [NormedAddCommGroup L] [NormedSpace ℝ L]
  [TopologicalSpace H] [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {I : ModelWithCorners ℝ L H} {U : Manifold}
  [MulAction G U] [ContMDiffSMul I U.model ∞ G U]
  {D T : Psi.Summand U} {a : SummandAction (G := G) I D}
  {b : SummandAction (G := G) I T}

namespace Seam
variable (p : Seam a b)

lemma boundaryInvariant : InvariantSymbol a b (p.s 1) :=
  fun g x ξ h => p.invariant g x 1 ξ ⟨⟨zero_le_one,le_rfl⟩,Or.inl rfl,Or.inr h⟩

lemma boundaryInvertible : SymbolInvertible (p.s 1) :=
  fun x ξ h => p.iso x 1 ξ ⟨⟨zero_le_one,le_rfl⟩,Or.inl rfl,Or.inr h⟩

lemma rescaleEdge {K : Set U} {x : U} {r : ℝ} {ξ : Cotangent U x}
    (h : Edge K x r ξ) {c : ℝ} (hc : c ∈ Icc (0:ℝ) 1) (he : x ∈ K → c = 1) :
    Edge K x (c*r) ξ := by
  refine ⟨⟨mul_nonneg hc.1 h.1.1, (mul_le_of_le_one_left h.1.1 hc.2).trans h.1.2⟩,?_,?_⟩
  · by_cases hx : x ∈ K
    · exact Or.inl (by rw [he hx,one_mul]; exact h.2.1.resolve_right (not_not.mpr hx))
    exact Or.inr hx
  exact h.2.2.imp_left (fun e => by rw [e,mul_zero])

lemma rescaleContinuous {K : Set U} (sub : p.K ⊆ K) (c : ℝ → U → ℝ)
    (hc : Continuous (fun z : ℝ × U => c z.1 z.2))
    (bounds : ∀ t ∈ Icc (0:ℝ) 1, ∀ x, c t x ∈ Icc (0:ℝ) 1)
    (fixed : ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ p.K, c t x = 1) :
    ContinuousSeam K (fun t r x => p.s (c t x * r) x) := by
  intro u v
  let F := fun z : ℝ × U × ℝ × (Fin U.dim → ℝ) =>
    (z.1,z.2.1,c z.1 z.2.1 * z.2.2.1,z.2.2.2)
  have cf : Continuous F := by
    have h := hc.comp (show Continuous (fun z : ℝ × U × ℝ × (Fin U.dim → ℝ) =>
      (z.1,z.2.1)) by fun_prop)
    exact continuous_fst.prodMk (continuous_snd.fst.prodMk
      ((h.mul continuous_snd.snd.fst).prodMk continuous_snd.snd.snd))
  apply (p.continuous u v).comp cf.continuousOn
  rintro z ⟨ht,hx,hr,ho,hn⟩
  exact ⟨ht,hx,rescaleEdge ⟨hr,ho.imp_right (mt (@sub _)),hn⟩
    (bounds _ ht _) (fixed _ ht _)⟩

def rescale (c : U → ℝ) (hc : Continuous c) (hb : ∀ x, c x ∈ Icc (0:ℝ) 1)
    (hf : ∀ x ∈ p.K, c x = 1) (hi : ∀ (g : G) x, c (g • x) = c x) : Seam a b where
  K := p.K
  compact := p.compact
  stable := p.stable
  s r x := p.s (c x * r) x
  continuous := p.rescaleContinuous Subset.rfl (fun _ => c) (hc.comp continuous_snd)
    (fun _ _ => hb) (fun _ _ => hf)
  iso x r ξ h := p.iso x _ ξ (rescaleEdge h (hb x) (hf x))
  rays x r ξ h := p.rays x _ ξ (rescaleEdge h (hb x) (hf x))
  center x h ξ := by simp only [mul_zero]; exact p.center x h ξ
  invariant g x r ξ h := by
    unfold symbolOrbit
    change (b.act g x).comp ((p.s (c (g⁻¹ • x) * r) _ _).comp _) = _
    rw [hi]
    exact p.invariant g x _ ξ (rescaleEdge h (hb x) (hf x))

theorem flatten [CompactSpace G] [IsTopologicalGroup G] [LieGroup I ∞ G]
    [BoundarylessManifold U.model U] [LocallyCompactSpace U] (cut : cutoffSpec)
    {W : Set U} (hw : IsOpen W) (hs : p.K ⊆ W) (hi : ∀ g : G, ∀ x ∈ W, g • x ∈ W) :
    ∃ q : Seam a b, Path p q ∧ Flat q ∧ p.K ⊆ interior q.K ∧ q.K ⊆ W ∧
      ∀ x ∈ p.K, ∀ r, q.s r x = p.s r x := by
  obtain ⟨χ,C,hχ,hb,inv,h1,hC,sub,stable,h0⟩ := cut I U.model p.K W p.compact hw hs hi
  have one (x) (hx : x ∈ p.K) : χ x = 1 := show x ∈ {z | χ z = 1} from interior_subset (h1 hx)
  have inc : p.K ⊆ interior C := by
    apply h1.trans (interior_mono _)
    intro x hx
    by_contra hn
    exact zero_ne_one ((h0 x hn).symm.trans hx)
  have small : p.K ⊆ C := inc.trans interior_subset
  let c (t : ℝ) (x : U) := 1-t+t*χ x
  have cc : Continuous (fun z : ℝ × U => c z.1 z.2) :=
    (continuous_const.sub continuous_fst).add
      (continuous_fst.mul (hχ.continuous.comp continuous_snd))
  have bd (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (x : U) : c t x ∈ Icc (0:ℝ) 1 := by
    exact ⟨add_nonneg (sub_nonneg.mpr ht.2) (mul_nonneg ht.1 (hb x).1),
      (add_le_add le_rfl (mul_le_of_le_one_right ht.1 (hb x).2)).trans_eq (sub_add_cancel _ _)⟩
  have fixc (t : ℝ) (_ : t ∈ Icc (0:ℝ) 1) (x) (hx : x ∈ p.K) : c t x = 1 := by
    simp [c,one x hx]
  classical
  let Ht (t : ℝ) := if h : t ∈ Icc (0:ℝ) 1 then
    p.rescale (c t) (cc.comp (continuous_const.prodMk continuous_id)) (bd t h) (fixc t h)
      (fun g x => by simp only [c,inv]) else p
  have eq (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : (Ht t).s = fun r x => p.s (c t x * r) x := by
    simp only [Ht,dite_eq_left ht]; rfl
  let q : Seam a b := {
    K := C
    compact := hC
    stable := stable
    s := (Ht 1).s
    continuous := by
      rw [eq 1 (right_mem_Icc.mpr zero_le_one)]
      exact p.rescaleContinuous (inc.trans interior_subset) (fun _ => c 1)
        ((cc.comp (continuous_const.prodMk continuous_snd))) (fun _ _ => bd 1 (by simp))
        (fun _ _ => fixc 1 (by simp))
    iso := by
      intro x r ξ ⟨hr,ho,hn⟩
      apply (Ht 1).iso
      simp only [Ht, right_mem_Icc, zero_le_one, dite_true,rescale]
      exact ⟨hr,ho.imp_right (mt (@small _)),hn⟩
    rays := by
      intro x r ξ ⟨hr,ho,hn⟩
      apply (Ht 1).rays
      simp only [Ht, right_mem_Icc, zero_le_one, dite_true,rescale]
      exact ⟨hr,ho.imp_right (mt (@small _)),hn⟩
    center := by
      intro x hx ξ
      apply (Ht 1).center
      simp only [Ht, right_mem_Icc, zero_le_one, dite_true,rescale]
      exact mt (@small x) hx
    invariant := by
      intro g x r ξ ⟨hr,ho,hn⟩
      apply (Ht 1).invariant
      simp only [Ht, right_mem_Icc, zero_le_one, dite_true,rescale]
      exact ⟨hr,ho.imp_right (mt (@small _)),hn⟩ }
  refine ⟨q,⟨C,hC,stable,inc.trans interior_subset,Subset.rfl,Ht,?_,?_,?_⟩,?_,inc,sub,?_⟩
  · intro u v
    apply (p.rescaleContinuous (inc.trans interior_subset) c cc bd fixc u v).congr
    intro z hz
    simp only [eq _ hz.1]
  · intro t ht
    simp only [Ht,dite_eq_left ht,rescale]
    exact inc.trans interior_subset
  · intro x r ξ _
    exact ⟨by rw [eq 0 (by simp)]; simp [c],rfl⟩
  · intro x hx r ξ _
    change (Ht 1).s r x ξ = (Ht 1).s 0 x 0
    rw [eq 1 (by simp)]
    simp only [c,h0 x hx,sub_self,mul_zero,add_zero,zero_mul]
    exact p.center x (mt (@small x) hx) ξ
  · intro x hx r
    change (Ht 1).s r x = _
    rw [eq 1 (by simp)]
    simp [c,one x hx]
end Seam

theorem Seam.rescaleExists (p : Seam a b) (c : U → ℝ) (hc : Continuous c)
    (hb : ∀ x, c x ∈ Icc (0:ℝ) 1) (hf : ∀ x ∈ p.K, c x = 1)
    (hi : ∀ (g : G) x, c (g • x) = c x) :
    ∃ q : Seam a b, q.K = p.K ∧ ∀ r x, q.s r x = p.s (c x * r) x :=
  ⟨p.rescale c hc hb hf hi, rfl, fun _ _ => rfl⟩

lemma Edge.mono {K W : Set U} {x : U} {r : ℝ} {ξ : Cotangent U x}
    (h : Edge W x r ξ) (sub : K ⊆ W) : Edge K x r ξ :=
  ⟨h.1,h.2.1.imp_right (mt (@sub x)),h.2.2⟩

namespace Path
variable {p q r : Seam a b}

theorem refl (p : Seam a b) : Path p p :=
  ⟨p.K,p.compact,p.stable,Subset.rfl,Subset.rfl,fun _ => p,p.continuous,
    fun _ _ => Subset.rfl,fun _ _ _ _ => ⟨rfl,rfl⟩⟩

theorem symm (h : Path p q) : Path q p := by
  obtain ⟨K,hK,st,sp,sq,f,cf,sf,ef⟩ := h
  have rev (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : 1-t ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  refine ⟨K,hK,st,sq,sp,fun t => f (1-t),?_,fun t ht => sf _ (rev t ht),?_⟩
  · intro u v
    apply (cf u v).comp (show Continuous (fun z : ℝ × U × ℝ × (Fin U.dim → ℝ) =>
      (1-z.1,z.2)) by fun_prop).continuousOn
    exact fun z hz => ⟨rev _ hz.1,hz.2⟩
  · intro x r ξ he
    simp only [sub_zero,sub_self]
    exact (ef x r ξ he).symm

theorem trans (h : Path p q) (j : Path q r) : Path p r := by
  obtain ⟨K,hK,st,sp,_,f,cf,sf,ef⟩ := h
  obtain ⟨W,hW,sw,_,sr,g,cg,sg,eg⟩ := j
  have l (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (hl : 2*t ≤ 1) :
      2*t ∈ Icc (0:ℝ) 1 := ⟨mul_nonneg (by norm_num) ht.1,hl⟩
  have d (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (hd : 1 ≤ 2*t) :
      2*t-1 ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hd,by linarith [ht.2]⟩
  let k (t : ℝ) := if 2*t ≤ 1 then f (2*t) else g (2*t-1)
  refine ⟨K ∪ W,hK.union hW,fun a x hx => hx.imp (st a x) (sw a x),
    sp.trans subset_union_left,sr.trans subset_union_right,k,?_,?_,?_⟩
  · intro u v
    let eval (w : ℝ → Seam a b) (z : ℝ × U × ℝ × (Fin U.dim → ℝ)) :=
      T.B.coord u z.2.1 (extendSym ((w z.1).s z.2.2.1) z.2.1 (cov u z.2.1 z.2.2.2)
        ((D.B.coord u z.2.1).symm v))
    let L := fun z : ℝ × U × ℝ × (Fin U.dim → ℝ) => (2*z.1,z.2)
    let R := fun z : ℝ × U × ℝ × (Fin U.dim → ℝ) => (2*z.1-1,z.2)
    have c : Continuous (fun z : ℝ × U × ℝ × (Fin U.dim → ℝ) => 2*z.1) := by fun_prop
    have e : eval k = fun z => if 2*z.1 ≤ 1 then eval f (L z) else eval g (R z) := by
      funext z
      by_cases hz : 2*z.1 ≤ 1 <;> simp only [eval,k,L,R,ite_eq_left,hz,ite_eq_right,not_false_eq_true]
    change ContinuousOn (eval k) _
    rw [e]
    apply ContinuousOn.if
    · rintro z ⟨⟨_,_,he⟩,hz⟩
      have eq : 2*z.1 = 1 := frontier_le_subset_eq c continuous_const hz
      simp only [eval,extendSym,L,R,eq,sub_self,(ef _ _ _ (Edge.mono he subset_union_left)).2,
        (eg _ _ _ (Edge.mono he subset_union_right)).1]
    · apply (cf u v).comp (show Continuous L from c.prodMk continuous_snd).continuousOn
      rintro z ⟨⟨ht,hx,he⟩,hz⟩
      rw [(isClosed_le c continuous_const).closure_eq] at hz
      exact ⟨l _ ht hz,hx,Edge.mono he subset_union_left⟩
    · apply (cg u v).comp (show Continuous R from
        (c.sub continuous_const).prodMk continuous_snd).continuousOn
      rintro z ⟨⟨ht,hx,he⟩,hz⟩
      simp only [not_le] at hz
      exact ⟨d _ ht (closure_lt_subset_le continuous_const c hz),hx,
        Edge.mono he subset_union_right⟩
  · intro t ht
    unfold k
    split
    · exact (sf _ (l _ ht ‹_›)).trans subset_union_left
    · exact (sg _ (d _ ht (le_of_not_ge ‹_›))).trans subset_union_right
  · intro x s ξ he
    norm_num [k]
    exact ⟨(ef x s ξ (he.mono subset_union_left)).1,
      (eg x s ξ (he.mono subset_union_right)).2⟩

end Path
end IndexGeometry.GEO12.Equivariant.Relative
noncomputable section
namespace IndexGeometry.GEO12.Equivariant.Relative
open D01_02 Set
open scoped _root_.Manifold ContDiff
variable {U M : Manifold}

lemma openBoundary (i : Inclusion U M) (hm : Closed M) (hi : Excision.InverseSmooth i) :
    BoundarylessManifold U.model U := by
  classical
  have : BoundarylessManifold M.model M :=
    ModelWithCorners.Boundaryless.of_boundary_eq_empty hm.2
  have hd : IsLocalDiffeomorph U.model M.model ∞ i.f := by
    intro x
    let := Nonempty.intro x
    let g := Function.invFun i.f
    have hg : Function.LeftInverse g i.f := Function.leftInverse_invFun i.embedding.injective
    let φ : PartialDiffeomorph U.model M.model U M ∞ := {
      toFun := i.f
      invFun := g
      source := univ
      target := range i.f
      map_source' := fun y _ => mem_range_self y
      map_target' := fun _ _ => mem_univ _
      left_inv' := fun y _ => hg y
      right_inv' := by rintro _ ⟨y,rfl⟩; rw [hg y]
      open_source := isOpen_univ
      open_target := i.embedding.isOpen_range
      contMDiffOn_toFun := ContMDiff.contMDiffOn i.smooth
      contMDiffOn_invFun := by rintro _ ⟨y,rfl⟩; exact (hi hg y).contMDiffWithinAt }
    exact ⟨φ,mem_univ x,fun _ _ => rfl⟩
  exact hd.boundarylessManifold (by simp)
end IndexGeometry.GEO12.Equivariant.Relative

namespace IndexGeometry.GEO12.Equivariant.Relative
open Psi.Summand Set
open scoped _root_.Manifold ContDiff
variable {L H G : Type} [NormedAddCommGroup L] [NormedSpace ℝ L]
  [TopologicalSpace H] [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {I : ModelWithCorners ℝ L H} {U : Manifold}
  [MulAction G U] [ContMDiffSMul I U.model ∞ G U]
  {D T : Psi.Summand U} {a : SummandAction (G := G) I D}
  {b : SummandAction (G := G) I T}
  {p q : Seam a b}

/-- The representing field is only prescribed on punctured fibers. -/
lemma exactEndpoints (σ : ℝ → D.Symb T)
    (hs : Psi.SmoothPath 0 (fun t => extendSym (σ t)))
    (hi : ∀ t ∈ Icc (0:ℝ) 1, InvariantSymbol a b (σ t))
    (hb : ∀ t ∈ Icc (0:ℝ) 1, SymbolInvertible (σ t))
    (h₀ : ∀ x ξ, ξ ≠ 0 → σ 0 x ξ = p.s 1 x ξ)
    (h₁ : ∀ x ξ, ξ ≠ 0 → σ 1 x ξ = q.s 1 x ξ) :
    ∃ τ : ℝ → D.Symb T, Psi.SmoothPath 0 (fun t => extendSym (τ t)) ∧
      (∀ t ∈ Icc (0:ℝ) 1, InvariantSymbol a b (τ t)) ∧
      (∀ t ∈ Icc (0:ℝ) 1, SymbolInvertible (τ t)) ∧ τ 0 = p.s 1 ∧ τ 1 = q.s 1 := by
  classical
  let τ := fun t : ℝ => if t = 0 then p.s 1 else if t = 1 then q.s 1 else σ t
  have e (t : ℝ) (x : U) (ξ : Cotangent U x) (hn : ξ ≠ 0) :
      τ t x ξ = σ t x ξ := by
    unfold τ
    split
    · subst t; exact (h₀ _ _ hn).symm
    split
    · subst t; exact (h₁ _ _ hn).symm
    rfl
  refine ⟨τ,?_,?_,?_,by simp [τ],by simp [τ]⟩
  · obtain ⟨C,F,hF,reg⟩ := hs
    refine ⟨C,F,fun t ht => ⟨(hF t ht).1,?_⟩,reg⟩
    intro i x hx ξ hn v
    simpa only [extendSym,e t x ξ hn] using (hF t ht).2 i x hx ξ hn v
  · intro t ht
    unfold τ
    split
    · exact p.boundaryInvariant
    split
    · exact q.boundaryInvariant
    exact hi t ht
  · intro t ht x ξ hn
    rw [e _ _ _ hn]
    exact hb t ht x ξ hn

def ContinuousBoundary (σ : ℝ → D.Symb T) : Prop :=
  ∀ u v, ContinuousOn (fun z : ℝ × U × (Fin U.dim → ℝ) => T.B.coord u z.2.1
    (extendSym (σ z.1) z.2.1 (cov u z.2.1 z.2.2) ((D.B.coord u z.2.1).symm v)))
    {z | z.1 ∈ Icc (0:ℝ) 1 ∧ z.2.1 ∈ operatorPatch D.B T.B u ∧
      cov u z.2.1 z.2.2 ≠ 0}

lemma Path.boundary (h : Path p q) :
    ∃ σ : ℝ → D.Symb T, ContinuousBoundary σ ∧
      (∀ t, InvariantSymbol a b (σ t)) ∧ (∀ t, SymbolInvertible (σ t)) ∧
      (∀ t x ξ, ξ ≠ 0 → ∀ c : ℝ, 0 < c → σ t x (c • ξ) = σ t x ξ) ∧
      ∀ x ξ, ξ ≠ 0 → σ 0 x ξ = p.s 1 x ξ ∧ σ 1 x ξ = q.s 1 x ξ := by
  obtain ⟨K,_,_,_,_,f,cf,_,ef⟩ := h
  have edge (W : Set U) (x : U) (ξ : Cotangent U x) (hn : ξ ≠ 0) : Edge W x 1 ξ :=
    ⟨by simp,Or.inl rfl,Or.inr hn⟩
  refine ⟨fun t => (f t).s 1,?_,fun t => (f t).boundaryInvariant,
    fun t => (f t).boundaryInvertible,fun t x ξ hn => (f t).rays _ _ _ (edge _ x ξ hn),
    fun x ξ hn => ef x 1 ξ (edge K x ξ hn)⟩
  intro u v
  apply (cf u v).comp (show Continuous (fun z : ℝ × U × (Fin U.dim → ℝ) =>
    (z.1,z.2.1,(1:ℝ),z.2.2)) by fun_prop).continuousOn
  exact fun z hz => ⟨hz.1,hz.2.1,edge _ _ _ hz.2.2⟩


lemma zeroCovector (hd : U.dim = 0) (x : U) (ξ : Cotangent U x) : ξ = 0 := by
  apply (chartBasis x x).ext
  intro i
  exact (Nat.not_lt_zero _ (i.isLt.trans_eq hd)).elim

lemma homogeneousZeroDim (hd : U.dim = 0) (hu : Closed U) (p : Seam a b) :
    Psi.HomogeneousSymbol 0 (extendSym (p.s 1)) := by
  obtain ⟨C,_⟩ := LocalCalculus.triple hu D.B T.B T.B
  refine ⟨C,0,⟨fun i => ⟨?_,?_⟩,?_⟩,?_⟩
  · intro j k x hx ξ hn c hc
    simp
  · intro j k
    exact contDiffOn_const
  · intro i j t ht ξ hn
    simp
  · intro i x hx ξ hn
    exact (hn (zeroCovector hd x ξ)).elim

lemma smoothHomotopyZeroDim (hd : U.dim = 0)
    (hp : Psi.HomogeneousSymbol 0 (extendSym (p.s 1))) (q : Seam a b) :
    ∃ σ : ℝ → D.Symb T, Psi.SmoothPath 0 (fun t => extendSym (σ t)) ∧
      (∀ t ∈ Icc (0:ℝ) 1, InvariantSymbol a b (σ t)) ∧
      (∀ t ∈ Icc (0:ℝ) 1, SymbolInvertible (σ t)) ∧ σ 0 = p.s 1 ∧ σ 1 = q.s 1 := by
  refine exactEndpoints (fun _ => p.s 1) ?_ (fun _ _ => p.boundaryInvariant)
    (fun _ _ => p.boundaryInvertible) (fun _ _ _ => rfl)
    (fun x ξ hn => (hn (zeroCovector hd x ξ)).elim)
  obtain ⟨C,F,s,r⟩ := hp
  refine ⟨C,fun _ => F,fun _ _ => ⟨s,r⟩,?_⟩
  intro i j k
  exact ((s.1 i).2 j k).comp contDiff_snd.contDiffOn (fun _ hz => hz.2)


lemma inverseAct_act (a : SummandAction (G := G) I D) (g : G) (x : U)
    (v : D.fiber (g⁻¹ • x)) : inverseAct a g x (a.act g x v) = v := by
  classical
  let s : ∀ y, D.fiber y := fun y => if h : g⁻¹ • x = y then moveFiber D h v else 0
  have hs : s (g⁻¹ • x) = v := by simp [s,moveFiber]
  have move {y z : U} (h : y = z) :
      moveFiber D h (a.act g y (s _)) = a.act g z (s _) := by subst z; rfl
  rw [← hs]
  simp only [inverseAct,LinearMap.comp_apply,move]
  exact (a.mul s g⁻¹ g _).trans (by rw [inv_mul_cancel]; exact a.unit s _)

lemma Seam.centerEquivariant (p : Seam a b) (g : G) (x : U) (hx : x ∉ p.K)
    (v : D.fiber (g⁻¹ • x)) :
    p.s 0 x 0 (a.act g x v) = b.act g x (p.s 0 _ 0 v) := by
  have inv := p.invariant g x 0 0 ⟨by simp,Or.inr hx,Or.inl rfl⟩
  have hn : g⁻¹ • x ∉ p.K := fun h => hx (by simpa using p.stable g _ h)
  have e := LinearMap.congr_fun inv (a.act g x v)
  change b.act g x (p.s 0 (g⁻¹ • x) (Excision.push (backMap I g) x 0)
    (inverseAct a g x (a.act g x v))) = _ at e
  rw [inverseAct_act] at e
  exact e.symm.trans (congrArg (b.act g x) (LinearMap.congr_fun (p.center _ hn _) v))

lemma scalarZeroDim (hd : U.dim = 0) (W : Set U) (f : U → ℂ) : ScalarOn U W f := by
  intro x _
  apply ContMDiffAt.contMDiffWithinAt
  apply (contMDiffAt_const (c := f x)).congr_of_eventuallyEq
  let c := chartAt (SmoothManifolds.ModelData.ModelSpace U.dim U.kind) x
  have hx : x ∈ c.source := mem_chart_source _ _
  filter_upwards [c.open_source.mem_nhds hx] with y hy
  have h : y = x := c.injOn hy hx (by
    apply Subtype.ext
    funext i
    exact (Nat.not_lt_zero _ (i.isLt.trans_eq hd)).elim)
  rw [h]

lemma smoothFlatZeroDim (hd : U.dim = 0) (p : Seam a b) : SmoothFlat p := by
  classical
  have bij (x : U) (hx : x ∉ p.K) : Function.Bijective (p.s 0 x 0) :=
    p.iso x 0 0 ⟨by simp,Or.inr hx,Or.inl rfl⟩
  let m := fun x => if x ∈ p.K then 0 else p.s 0 x 0
  let n := fun x => if h : x ∈ p.K then (0 : T.fiber x →ₗ[ℂ] D.fiber x)
    else (LinearEquiv.ofBijective _ (bij x h)).symm.toLinearMap
  have left (x : U) (hx : x ∉ p.K) : Function.LeftInverse (n x) (m x) := by
    simp only [n,m,dite_eq_right hx,ite_eq_right hx]
    exact (LinearEquiv.ofBijective _ (bij x hx)).symm_apply_apply
  have right (x : U) (hx : x ∉ p.K) : Function.LeftInverse (m x) (n x) := by
    simp only [n,m,dite_eq_right hx,ite_eq_right hx]
    exact (LinearEquiv.ofBijective _ (bij x hx)).apply_symm_apply
  have stable (g : G) (x : U) : g⁻¹ • x ∈ p.K ↔ x ∈ p.K :=
    ⟨fun h => by simpa using p.stable g _ h, p.stable _ _⟩
  have eqm (g : G) (x : U) (v : D.fiber (g⁻¹ • x)) :
      m x (a.act g x v) = b.act g x (m _ v) := by
    by_cases hx : x ∈ p.K
    · simp [m,hx,(stable g x).mpr hx]
    simpa only [m,ite_eq_right hx,ite_eq_right (mt (stable g x).mp hx)] using
      p.centerEquivariant g x hx v
  refine ⟨?_,?_,m,n,⟨eqm,fun _ _ _ _ => scalarZeroDim hd _ _⟩,
    ⟨?_,fun _ _ _ _ => scalarZeroDim hd _ _⟩,
    fun x hx => ⟨by simp [m,hx],left x hx,right x hx⟩⟩
  · intro x hx r ξ he
    rw [he.2.2.resolve_right (not_not.mpr (zeroCovector hd x ξ))]
    exact p.center x hx ξ
  · intro u v j z hz
    exact (hz.2 (zeroCovector hd _ _)).elim
  · intro g x v
    by_cases hx : x ∈ p.K
    · simp [n,hx,(stable g x).mpr hx]
    apply (left x hx).injective
    rw [right x hx,eqm,right _ (mt (stable g x).mp hx)]


def segment (p q : Seam a b) (t r : ℝ) : D.Symb T :=
  fun x ξ => (1 - (t : ℂ)) • p.s r x ξ + (t : ℂ) • q.s r x ξ

lemma segmentContinuous {K : Set U} (sp : p.K ⊆ K) (sq : q.K ⊆ K)
    {c : ℝ → ℝ} (hc : Continuous c) :
    ContinuousSeam K (fun t => segment p q (c t)) := by
  intro u v
  have aux (w : Seam a b) (sw : w.K ⊆ K) :
      ContinuousOn (fun z : ℝ × U × ℝ × (Fin U.dim → ℝ) =>
        T.B.coord u z.2.1 (extendSym (w.s z.2.2.1) z.2.1 (cov u z.2.1 z.2.2.2)
          ((D.B.coord u z.2.1).symm v)))
        {z | z.1 ∈ Icc (0:ℝ) 1 ∧ z.2.1 ∈ operatorPatch D.B T.B u ∧
          Edge K z.2.1 z.2.2.1 (cov u z.2.1 z.2.2.2)} :=
    (w.continuous u v).mono fun _ hz => ⟨hz.1,hz.2.1,Edge.mono hz.2.2 sw⟩
  have C : Continuous (fun z : ℝ × U × ℝ × (Fin U.dim → ℝ) => (c z.1 : ℂ)) :=
    Complex.continuous_ofReal.comp (hc.comp continuous_fst)
  apply (((continuous_const (y := (1:ℂ))).sub C).continuousOn.smul (aux p sp) |>.add
    (C.continuousOn.smul (aux q sq))).congr
  intro z _
  simp only [segment,extendSym,LinearMap.comp_apply,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,Pi.add_apply]
  rfl

lemma Path.ofSegment {K : Set U} (hk : IsCompact K) (st : ∀ g : G, ∀ x ∈ K, g • x ∈ K)
    (sp : p.K ⊆ K) (sq : q.K ⊆ K)
    (iso : ∀ t ∈ Icc (0:ℝ) 1, ∀ x r ξ, Edge K x r ξ →
      Function.Bijective (segment p q t r x ξ)) : Path p q := by
  classical
  let w (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : Seam a b := {
    K := K
    compact := hk
    stable := st
    s := segment p q t
    continuous := segmentContinuous sp sq (continuous_const (y := t))
    iso := iso t ht
    rays := by
      intro x r ξ he c hc
      simp only [segment,p.rays _ _ _ (he.mono sp) c hc,q.rays _ _ _ (he.mono sq) c hc]
    center := by
      intro x hx ξ
      simp only [segment,p.center x (mt (@sp x) hx) ξ,q.center x (mt (@sq x) hx) ξ]
    invariant := by
      intro g x r ξ he
      have ep := p.invariant g x r ξ (he.mono sp)
      have eq := q.invariant g x r ξ (he.mono sq)
      apply LinearMap.ext
      intro v
      let y := g⁻¹ • x
      let η : Cotangent U y := Excision.push (backMap I g) x ξ
      let u := inverseAct a g x v
      have epv : b.act g x (p.s r y η u) = p.s r x ξ v := LinearMap.congr_fun ep v
      have eqv : b.act g x (q.s r y η u) = q.s r x ξ v := LinearMap.congr_fun eq v
      change b.act g x ((1 - (t:ℂ)) • p.s r y η u + (t:ℂ) • q.s r y η u) = _
      rw [map_add,map_smul,map_smul,epv,eqv]
      rfl }
  let f := fun t => if h : t ∈ Icc (0:ℝ) 1 then w t h else p
  have e (t) (h : t ∈ Icc (0:ℝ) 1) : f t = w t h := dite_eq_left h
  refine ⟨K,hk,st,sp,sq,f,?_,?_,?_⟩
  · intro u v
    apply (segmentContinuous sp sq continuous_id u v).congr
    intro z hz
    simp only [e _ hz.1,w,id_eq]
  · intro t ht
    rw [e t ht]
  · intro x r ξ _
    rw [e 0 (by simp),e 1 (by simp)]
    simp [w,segment]

end IndexGeometry.GEO12.Equivariant.Relative

namespace IndexGeometry.GEO12.Equivariant.Relative
open Psi.Summand Set LocalCalculus JointExpansions.AN19
open scoped _root_.Manifold ContDiff
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 400000
variable {U : Manifold} {D T : Psi.Summand U}

lemma cov_coords (u x : U) (ξ : Cotangent U x) :
    cov u x (fun l => ξ (chartBasis u x l)) = ξ := by
  apply (chartBasis u x).ext
  intro l
  simp [cov]

lemma cov_ne (u x : U) {η : E U.dim} (h : η ≠ 0) :
    cov u x (fun l => η l) ≠ 0 := by
  intro he
  apply h
  ext l
  have e := LinearMap.congr_fun he (chartBasis u x l)
  simpa [cov] using e

lemma cov_scale (u x : U) (v : Fin U.dim → ℝ) (c : ℝ) :
    cov u x (c • v) = c • cov u x v := by
  apply (chartBasis u x).ext
  intro l
  simp [cov]

namespace BoundaryField
variable (C : Psi.Presentation D.B T.B)

def coordinates (σ : D.Symb T) (u x : U) (v : Fin U.dim → ℝ) :
    (Fin D.B.rank → ℂ) →ₗ[ℂ] (Fin T.B.rank → ℂ) :=
  (T.B.coord u x).toLinearMap.comp
    ((extendSym σ x (cov u x v)).comp (D.B.coord u x).symm.toLinearMap)

def field (σ : D.Symb T) : BundleCalculus.Field C.atlas T.B.rank D.B.rank :=
  fun i z => LinearMap.toMatrix'
    (coordinates σ (C.center i) (backPoint C i z.1) (fun l => z.2 l))

lemma represents (σ : D.Symb T) : Psi.Represents C (field C σ) (extendSym σ) := by
  intro i x hx ξ _ v
  simp only [field,back_chart C i hx,Matrix.toLin'_toMatrix']
  simp only [coordinates,WithLp.ofLp_toLp,cov_coords,LinearMap.comp_apply,
    LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]

lemma transitionLaw (hu : Closed U) (σ : D.Symb T) (i j : C.atlas.Index) (t : E U.dim)
    (ht : t ∈ overlap C.atlas i j) (ξ : E U.dim) (hn : ξ ≠ 0) :
    field C σ i (transition C.atlas i j t,cotangentTransition C.atlas i j t ξ) *
      C.src.S i j t = C.dst.S i j t * field C σ j (t,ξ) := by
  let x := backPoint C j t
  have hj : C.base x ∈ (C.atlas.chart j).source := back_mem C j ht.1
  have hi : C.base x ∈ (C.atlas.chart i).source := by
    unfold x backPoint
    rw [Homeomorph.apply_symm_apply]
    exact ht.2
  have et : C.atlas.chart j (C.base x) = t := by
    unfold x backPoint
    rw [Homeomorph.apply_symm_apply,(C.atlas.chart j).right_inv ht.1]
  let η := cov (C.center j) x (fun l => ξ l)
  have hη : η ≠ 0 := cov_ne _ _ hn
  have eξ : covector C j x η = ξ := by
    ext l
    change η (chartBasis (C.center j) x l) = _
    simp [η,cov]
  have rep (k : C.atlas.Index) (hk : C.base x ∈ (C.atlas.chart k).source)
      (v : D.B.fiber x) :
      Matrix.toLin' (field C σ k (C.atlas.chart k (C.base x),covector C k x η))
        (D.B.coord (C.center k) x v) = T.B.coord (C.center k) x (extendSym σ x η v) :=
    (represents C σ k x hk η hη v).symm
  rw [← et,← eξ,covector_change C hu hi hj]
  unfold transition
  rw [(C.atlas.chart j).left_inv hj]
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul,Matrix.toLin'_mul]
  apply LinearMap.ext
  intro w
  obtain ⟨v,rfl⟩ := (D.B.coord (C.center j) x).surjective w
  rw [LinearMap.comp_apply,LinearMap.comp_apply,C.src_change i j x hi hj,
    rep i hi,rep j hj,C.dst_change i j x hi hj]

lemma regular (hu : Closed U) {σ : D.Symb T} (hs : SmoothBoundary σ)
    (i : C.atlas.Index) (u : Fin T.B.rank) (v : Fin D.B.rank) :
    ContDiffOn ℝ ∞ (fun z => field C σ i z u v)
      ((patch C.atlas i : Set _) ×ˢ {ξ | ξ ≠ 0}) := by
  let L := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin U.dim => ℝ)
  let f := fun z : E U.dim × E U.dim => (backPoint C i z.1,L z.2)
  apply contMDiffOn_iff_contDiffOn.mp
  apply (hs (C.center i) (Pi.single v 1) u).comp (f := f)
  · intro z hz
    exact (((smoothBack C hu i hz.1).comp z contDiffAt_fst.contMDiffAt).prodMk
      (L.contDiff.comp contDiff_snd).contMDiff.contMDiffAt).contMDiffWithinAt
  · intro z hz
    exact ⟨C.domain i _ (back_mem C i hz.1),cov_ne _ _ hz.2⟩

lemma symbol (hu : Closed U) {σ : D.Symb T} (hs : SmoothBoundary σ)
    (hr : ∀ x ξ, ξ ≠ 0 → ∀ c : ℝ, 0 < c → σ x (c • ξ) = σ x ξ) :
    BundleCalculus.Symbol C.src C.dst 0 (field C σ) := by
  refine ⟨fun i => ⟨?_,regular C hu hs i⟩,transitionLaw C hu σ⟩
  intro u v t ht ξ hn c hc
  have e : (fun l => (c • ξ) l) = c • (fun l => ξ l) := rfl
  simp only [field,coordinates,e,cov_scale,extendSym,
    hr _ _ (cov_ne _ _ hn) c hc,Real.rpow_zero,one_smul]

end BoundaryField

variable {L H G : Type} [NormedAddCommGroup L] [NormedSpace ℝ L]
  [TopologicalSpace H] [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {I : ModelWithCorners ℝ L H} [MulAction G U] [ContMDiffSMul I U.model ∞ G U]
  {a : SummandAction (G := G) I D} {b : SummandAction (G := G) I T}

theorem Seam.homogeneous (p : Seam a b) (hu : Closed U) (hs : SmoothBoundary (p.s 1)) :
    Psi.HomogeneousSymbol 0 (extendSym (p.s 1)) := by
  obtain ⟨C⟩ := LocalCalculus.frames hu D.B T.B
  exact ⟨C,BoundaryField.field C (p.s 1),BoundaryField.symbol C hu hs
    (fun x ξ hn => p.rays x 1 ξ ⟨by simp,Or.inl rfl,Or.inr hn⟩),
    BoundaryField.represents C _⟩


theorem closedApprox_of_smoothApprox (smooth : SmoothingSpec.smoothApprox) :
    SmoothingSpec.closedApprox := by
  intro L H G _ _ _ _ _ _ I U _ _ D T a b _ _ _ _ cut p hu
  let i : D01_02.Inclusion U U :=
    ⟨id,contMDiff_id,.id,fun x => by rw [mfderiv_id]; exact Function.bijective_id⟩
  obtain ⟨q,hp,hq⟩ := smooth cut p i hu (fun _ _ => rfl)
  exact ⟨q,hp,q.homogeneous hu hq.2.1⟩

namespace BoundaryField
variable (C : Psi.Presentation D.B T.B)

lemma regularOfHomogeneous (hu : Closed U) {σ : D.Symb T}
    (hs : Psi.HomogeneousSymbol 0 (extendSym σ))
    (i : C.atlas.Index) (u : Fin T.B.rank) (v : Fin D.B.rank) :
    ContDiffOn ℝ ∞ (fun z => field C σ i z u v)
      ((patch C.atlas i : Set _) ×ˢ {ξ | ξ ≠ 0}) := by
  obtain ⟨P,hP⟩ := Quantize.quantize hu hs
  obtain ⟨K,A,_,_,hA,hrep⟩ := presentSymbol C LocalCalculus.transport hu hP
  apply ((hA.1.1 i).2 u v).congr
  intro z hz
  exact congrArg (fun B => B u v)
    (sameField C (represents C σ) hrep i z.1 hz.1 z.2 hz.2)

variable {J : Type} [Fintype J]

def weighted (w : J → ℝ → ℂ) (s : J → D.Symb T) (t : ℝ) : D.Symb T :=
  fun x ξ => ∑ j, w j t • s j x ξ

lemma field_weighted (w : J → ℝ → ℂ) (s : J → D.Symb T) (t : ℝ)
    (i : C.atlas.Index) (z : E U.dim × E U.dim) (u : Fin T.B.rank) (v : Fin D.B.rank) :
    field C (weighted w s t) i z u v = ∑ j, w j t * field C (s j) i z u v := by
  let x := backPoint C i z.1
  let η := cov (C.center i) x (fun l => z.2 l)
  let d := D.project x ((D.B.coord (C.center i) x).symm (Pi.single v 1))
  let e := (T.B.coord (C.center i) x).toLinearMap.comp (T.fiber x).subtype
  change e ((∑ j, w j t • s j x η) d) u = ∑ j, w j t * e (s j x η d) u
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul]

lemma smoothWeighted (hu : Closed U) (w : J → ℝ → ℂ) (s : J → D.Symb T)
    (hw : ∀ j, ContDiffOn ℝ ∞ (w j) (Icc 0 1))
    (hs : ∀ j, Psi.HomogeneousSymbol 0 (extendSym (s j)))
    (hr : ∀ j x ξ, ξ ≠ 0 → ∀ c : ℝ, 0 < c → s j x (c • ξ) = s j x ξ) :
    Psi.SmoothPath 0 (fun t => extendSym (weighted w s t)) := by
  obtain ⟨P⟩ := LocalCalculus.frames hu D.B T.B
  have reg (i : P.atlas.Index) (u : Fin T.B.rank) (v : Fin D.B.rank) :
      ContDiffOn ℝ ∞ (fun z : ℝ × E U.dim × E U.dim =>
        field P (weighted w s z.1) i z.2 u v)
        (Icc 0 1 ×ˢ ((patch P.atlas i : Set _) ×ˢ {ξ | ξ ≠ 0})) := by
    simp only [field_weighted]
    apply ContDiffOn.sum
    intro j _
    exact ((hw j).comp contDiff_fst.contDiffOn (fun _ hz => hz.1)).mul
      ((regularOfHomogeneous P hu (hs j) i u v).comp contDiff_snd.contDiffOn
        (fun _ hz => hz.2))
  refine ⟨P,fun t => field P (weighted w s t),fun t ht =>
    ⟨⟨fun i => ⟨?_,?_⟩,transitionLaw P hu _⟩,represents P _⟩,reg⟩
  · intro u v y hy ξ hn c hc
    have e : (fun l => (c • ξ) l) = c • (fun l => ξ l) := rfl
    have er (x : U) (η : Cotangent U x) (hne : η ≠ 0) :
        weighted w s t x (c • η) = weighted w s t x η := by
      simp only [weighted,hr _ _ _ hne c hc]
    simp only [field,coordinates,e,cov_scale,extendSym,
      er _ _ (cov_ne _ _ hn),Real.rpow_zero,one_smul]
  · intro u v
    exact (reg i u v).comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun z hz => ⟨ht,hz⟩)

lemma invariantWeighted (w : J → ℝ → ℂ) (s : J → D.Symb T)
    (hs : ∀ j, InvariantSymbol a b (s j)) (t : ℝ) :
    InvariantSymbol a b (weighted w s t) := by
  intro g x ξ hn
  apply LinearMap.ext
  intro v
  let y := g⁻¹ • x
  let η : Cotangent U y := Excision.push (backMap I g) x ξ
  let u := inverseAct a g x v
  have e (j : J) : b.act g x (s j y η u) = s j x ξ v :=
    LinearMap.congr_fun (hs j g x ξ hn) v
  change b.act g x ((∑ j, w j t • s j y η) u) = (∑ j, w j t • s j x ξ) v
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,e]

end BoundaryField

namespace Exterior

abbrev V (n : ℕ) := Fin n → ℂ

lemma smoothMatrix {E H N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N]
    {J : ModelWithCorners ℝ E H} {n m : ℕ} {k : N → V n →L[ℝ] V m} {y : N}
    (h : ∀ v, ContMDiffAt J 𝓘(ℝ,V m) ∞ (fun x => k x v) y) :
    ContMDiffAt J 𝓘(ℝ,V n →L[ℝ] V m) ∞ k y := by
  let B := Module.finBasis ℝ (V n)
  let e : (V n →L[ℝ] V m) →ₗ[ℝ] (Fin (Module.finrank ℝ (V n)) → V m) := {
    toFun t j := t (B j)
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  have hi : Function.Injective e := by
    intro t s eq
    have hts : t.toLinearMap = s.toLinearMap := B.ext (congrFun eq)
    exact ContinuousLinearMap.ext fun v => LinearMap.congr_fun hts v
  obtain ⟨l,hl⟩ := e.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  have he : ContMDiffAt J 𝓘(ℝ,Fin (Module.finrank ℝ (V n)) → V m) ∞
      (fun x => e (k x)) y := contMDiffAt_pi_module_iff.mpr fun j => h (B j)
  apply (l.toContinuousLinearMap.contMDiff.contMDiffAt.comp y he).congr_of_eventuallyEq
  exact Filter.Eventually.of_forall fun x => (LinearMap.congr_fun hl (k x)).symm

def incl (D : Psi.Summand U) (u x : U) : D.fiber x →ₗ[ℂ] V D.B.rank :=
  (D.B.coord u x).toLinearMap.comp (D.fiber x).subtype

def proj (D : Psi.Summand U) (u x : U) : V D.B.rank →ₗ[ℂ] D.fiber x :=
  (D.project x).comp (D.B.coord u x).symm.toLinearMap

lemma retract (D : Psi.Summand U) (u x : U) (v : D.fiber x) :
    proj D u x (incl D u x v) = v := by
  change D.project x ((D.B.coord u x).symm (D.B.coord u x v.val)) = v
  rw [LinearEquiv.symm_apply_apply]
  exact Subtype.ext (sub_eq_zero.mp v.property)

lemma smoothProjection (a : SummandAction (G := G) I D) (u y : U) (hy : y ∈ D.B.patch u)
    (v : V D.B.rank) :
    ContMDiffAt U.model 𝓘(ℝ,V D.B.rank) ∞ (fun x => incl D u x (proj D u x v)) y := by
  have h := a.regular u u v 1 y hy (by simpa)
  apply (h.comp y (contMDiffAt_const.prodMk contMDiffAt_id)).congr_of_eventuallyEq
  exact Filter.Eventually.of_forall fun x =>
    congrArg (incl D u x) (a.unit (fun z => proj D u z v) x).symm

def matrix (u w : U) (m : ∀ x, D.fiber x →ₗ[ℂ] T.fiber x) (x : U) :
    V D.B.rank →L[ℝ] V T.B.rank :=
  ((incl T w x).comp ((m x).comp (proj D u x))).toContinuousLinearMap.restrictScalars ℝ

lemma smoothInverseAt (a : SummandAction (G := G) I D) (b : SummandAction (G := G) I T)
    (u w y : U) (hu : y ∈ D.B.patch u) (hw : y ∈ T.B.patch w)
    (m : ∀ x, D.fiber x →ₗ[ℂ] T.fiber x) (n : ∀ x, T.fiber x →ₗ[ℂ] D.fiber x)
    (hm : ∀ v, ContMDiffAt U.model 𝓘(ℝ,V T.B.rank) ∞ (fun x => matrix u w m x v) y)
    (hl : Function.LeftInverse (n y) (m y))
    (hr : ∀ᶠ x in nhds y, Function.LeftInverse (m x) (n x)) (v : V T.B.rank) :
    ContMDiffAt U.model 𝓘(ℝ,V D.B.rank) ∞ (fun x => matrix w u n x v) y := by
  let R := matrix w u n y
  let P := matrix u u (fun x => (LinearMap.id : D.fiber x →ₗ[ℂ] D.fiber x))
  let K := fun x => (1 : V D.B.rank →L[ℝ] V D.B.rank) - P x + R.comp (matrix u w m x)
  have hK : ContMDiffAt U.model 𝓘(ℝ,V D.B.rank →L[ℝ] V D.B.rank) ∞ K y := by
    apply smoothMatrix
    intro z
    exact ((contMDiffAt_const (c := z)).sub (smoothProjection a u y hu z)).add
      (R.contMDiff.contMDiffAt.comp y (hm z))
  have ky : K y = 1 := by
    ext z : 1
    change z - incl D u y (proj D u y z) + incl D u y (n y
      (proj T w y (incl T w y (m y (proj D u y z))))) = z
    rw [retract,hl,sub_add_cancel]
  have ci : ContDiffAt ℝ ∞ Ring.inverse (K y) := by
    rw [ky]
    exact contDiffAt_ringInverse ℝ (1 : (V D.B.rank →L[ℝ] V D.B.rank)ˣ)
  have hv := R.contMDiff.contMDiffAt.comp y (smoothProjection b w y hw v)
  apply ((ci.comp_contMDiffAt hK).clm_apply hv).congr_of_eventuallyEq
  filter_upwards [hK.continuousAt.eventually
    (Units.isOpen.eventually_mem (show IsUnit (K y) by rw [ky]; exact isUnit_one)),hr]
    with x hx hright
  have eq : K x (matrix w u n x v) = R (incl T w x (proj T w x v)) := by
    let z := n x (proj T w x v)
    change incl D u x z - incl D u x (proj D u x (incl D u x z)) +
      R (incl T w x (m x (proj D u x (incl D u x z)))) = _
    rw [retract,sub_self,zero_add]
    exact congrArg (fun t => R (incl T w x t)) (hright _)
  change matrix w u n x v = Ring.inverse (K x) (R (incl T w x (proj T w x v)))
  rw [← eq]
  exact congrArg (fun t : V D.B.rank →L[ℝ] V D.B.rank => t (matrix w u n x v))
    (Ring.inverse_mul_cancel _ hx).symm


def changeFrame (B : SmoothBundle U ℂ) (u w x : U) : V B.rank →L[ℝ] V B.rank :=
  ((B.coord w x).symm.trans (B.coord u x)).toLinearMap.toContinuousLinearMap.restrictScalars ℝ

lemma changeSmooth (B : SmoothBundle U ℂ) (u w y : U)
    (hu : y ∈ B.patch u) (hw : y ∈ B.patch w) :
    ContMDiffAt U.model 𝓘(ℝ,V B.rank →L[ℝ] V B.rank) ∞ (changeFrame B u w) y := by
  apply smoothMatrix
  intro v
  exact contMDiffAt_pi_module_iff.mpr fun j =>
    (B.transition u w v j).contMDiffAt (((B.opened u).inter (B.opened w)).mem_nhds ⟨hu,hw⟩)

def centerMap (p : Seam a b) (x : U) := p.s 0 x 0

lemma smoothCenter (p : Seam a b) (flat : Flat p) (hs : SmoothBoundary (p.s 1))
    (u w y : U) (hu : y ∈ D.B.patch u) (hw : y ∈ T.B.patch w) (hy : y ∉ p.K)
    (v : V D.B.rank) :
    ContMDiffAt U.model 𝓘(ℝ,V T.B.rank) ∞ (fun x => matrix u w (centerMap p) x v) y := by
  by_cases hd : U.dim = 0
  · apply contMDiffAt_pi_module_iff.mpr
    exact fun j => (contMDiffOn_univ.mp (scalarZeroDim hd _ _)) y
  let l : Fin U.dim := ⟨0,Nat.pos_of_ne_zero hd⟩
  let η : Fin U.dim → ℝ := fun _ => 1
  have ne (x : U) : cov y x η ≠ 0 := by
    intro h
    have he := LinearMap.congr_fun h (chartBasis y x l)
    simp [cov,η] at he
  have mem : operatorPatch D.B T.B y ∈ nhds y :=
    (((isOpen_extChartAt_source y).inter (D.B.opened y)).inter (T.B.opened y)).mem_nhds
      ⟨⟨mem_extChartAt_source y,D.B.covers y⟩,T.B.covers y⟩
  have H : ContMDiffAt U.model 𝓘(ℝ,V D.B.rank →L[ℝ] V T.B.rank) ∞
      (matrix y y (centerMap p)) y := by
    apply smoothMatrix
    intro z
    apply contMDiffAt_pi_module_iff.mpr
    intro j
    have h := (hs y z j).comp (f := fun x : U => (x,η))
      ((contMDiff_id.prodMk contMDiff_const).contMDiffOn (s := operatorPatch D.B T.B y))
      (fun x hx => ⟨hx,ne x⟩)
    apply (h.contMDiffAt mem).congr_of_eventuallyEq
    filter_upwards [p.compact.isClosed.isOpen_compl.mem_nhds hy] with x hx
    have he := flat x hx 1 _ ⟨by simp,Or.inl rfl,Or.inr (ne x)⟩
    change T.B.coord y x (p.s 0 x 0 (proj D y x z)).val j =
      T.B.coord y x (p.s 1 x (cov y x η) (proj D y x z)).val j
    rw [he]
  have input := (changeSmooth D.B y u y (D.B.covers y) hu).clm_apply (contMDiffAt_const (c := v))
  have output := (changeSmooth T.B w y y hw (T.B.covers y)).clm_apply (H.clm_apply input)
  apply output.congr_of_eventuallyEq
  apply Filter.Eventually.of_forall
  intro x
  change T.B.coord w x (centerMap p x (D.project x ((D.B.coord u x).symm v))).val =
    T.B.coord w x ((T.B.coord y x).symm (T.B.coord y x (centerMap p x
      (D.project x ((D.B.coord y x).symm (D.B.coord y x ((D.B.coord u x).symm v))))).val))
  rw [LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]


def scaled (χ : U → ℝ) (m : ∀ x, D.fiber x →ₗ[ℂ] T.fiber x) (x : U) :=
  (1 - (χ x : ℂ)) • m x

lemma smoothScaled {K : Set U} {χ : U → ℝ} (hχ : ContMDiff U.model 𝓘(ℝ,ℝ) ∞ χ)
    (hi : ∀ (g : G) x, χ (g • x) = χ x) (hone : K ⊆ interior {x | χ x = 1})
    (m : ∀ x, D.fiber x →ₗ[ℂ] T.fiber x)
    (he : ∀ (g : G) x, x ∉ K → ∀ v, m x (a.act g x v) = b.act g x (m _ v))
    (hm : ∀ u w y, y ∈ D.B.patch u → y ∈ T.B.patch w → y ∉ K → ∀ v,
      ContMDiffAt U.model 𝓘(ℝ,V T.B.rank) ∞ (fun x => matrix u w m x v) y) :
    SmoothMap a b (scaled χ m) := by
  constructor
  · intro g x v
    simp only [scaled,LinearMap.smul_apply,map_smul,hi]
    by_cases hx : x ∈ K
    · have ex : χ x = 1 := show x ∈ {z | χ z = 1} from interior_subset (hone hx)
      simp [ex]
    rw [he g x hx]
  · intro u w v j y hy
    apply ContMDiffAt.contMDiffWithinAt
    by_cases h : y ∈ K
    · apply (contMDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
      filter_upwards [mem_interior_iff_mem_nhds.mp (hone h)] with x hx
      simp [scaled,show χ x = 1 from hx]
    have hs : ContMDiffAt U.model 𝓘(ℝ,ℂ) ∞ (fun x => 1 - (χ x : ℂ)) y :=
      contMDiffAt_const.sub ((Complex.ofRealCLM.contMDiff.comp hχ) y)
    apply (((contMDiffAt_const (c := ContinuousLinearMap.mul ℝ ℂ)).clm_apply hs).clm_apply (contMDiffAt_pi_module_iff.mp (hm u w y hy.1 hy.2 h v) j)).congr_of_eventuallyEq
    apply Filter.Eventually.of_forall
    intro x
    change T.B.coord w x (((1 - (χ x : ℂ)) • m x (proj D u x v)).val) j =
      (1 - (χ x : ℂ)) * T.B.coord w x (m x (proj D u x v)).val j
    simp

end Exterior
open Exterior

lemma Seam.enlarge (p : Seam a b) {K : Set U} (hK : IsCompact K)
    (st : ∀ g : G, ∀ x ∈ K, g • x ∈ K) (sub : p.K ⊆ K) :
    ∃ q : Seam a b, Path p q ∧ q.K = K ∧ q.s = p.s := by
  let q : Seam a b := {
    K := K
    compact := hK
    stable := st
    s := p.s
    continuous := fun u v => (p.continuous u v).mono fun _ h =>
      ⟨h.1,h.2.1,Edge.mono h.2.2 sub⟩
    iso := fun _ _ _ h => p.iso _ _ _ (h.mono sub)
    rays := fun _ _ _ h => p.rays _ _ _ (h.mono sub)
    center := fun x hx => p.center x (mt (@sub x) hx)
    invariant := fun g _ _ _ h => p.invariant g _ _ _ (h.mono sub) }
  exact ⟨q,⟨K,hK,st,sub,Subset.rfl,fun _ => q,q.continuous,
    fun _ _ => Subset.rfl,fun _ _ _ _ => ⟨rfl,rfl⟩⟩,rfl,rfl⟩

theorem Seam.cutoffInverse [CompactSpace G] [IsTopologicalGroup G] [LieGroup I ∞ G]
    [BoundarylessManifold U.model U] [LocallyCompactSpace U]
    (p : Seam a b) (cut : cutoffSpec) (flat : Flat p) (hs : SmoothBoundary (p.s 1)) :
    ∃ q : Seam a b, Path p q ∧ SmoothFlat q ∧ q.s = p.s := by
  classical
  obtain ⟨χ,K,hχ,_,hi,h1,hK,_,st,h0⟩ :=
    cut (G := G) I U.model p.K univ p.compact isOpen_univ (subset_univ _) (fun _ _ _ => trivial)
  have sub : p.K ⊆ K := by
    intro x hx
    by_contra h
    exact zero_ne_one ((h0 x h).symm.trans (show x ∈ {z | χ z = 1} from interior_subset (h1 hx)))
  obtain ⟨q,hq,ek,es⟩ := p.enlarge hK st sub
  have bij (x : U) (hx : x ∉ p.K) : Function.Bijective (centerMap p x) :=
    p.iso x 0 0 ⟨by simp,Or.inr hx,Or.inl rfl⟩
  let n := fun x => if h : x ∈ p.K then (0 : T.fiber x →ₗ[ℂ] D.fiber x)
    else (LinearEquiv.ofBijective _ (bij x h)).symm.toLinearMap
  have left (x : U) (hx : x ∉ p.K) : Function.LeftInverse (n x) (centerMap p x) := by
    simp only [n,dite_eq_right hx]
    exact (LinearEquiv.ofBijective _ (bij x hx)).symm_apply_apply
  have right (x : U) (hx : x ∉ p.K) : Function.LeftInverse (centerMap p x) (n x) := by
    simp only [n,dite_eq_right hx]
    exact (LinearEquiv.ofBijective _ (bij x hx)).apply_symm_apply
  have hm := smoothCenter p flat hs
  refine ⟨q,hq,⟨?_,es.symm ▸ hs,scaled χ (centerMap p),scaled χ n,
    smoothScaled hχ hi h1 _ p.centerEquivariant hm,smoothScaled hχ hi h1 n ?_ ?_,?_⟩,es⟩
  · unfold Flat
    rw [ek,es]
    exact fun x hx r ξ he => flat x (mt (@sub x) hx) r ξ (he.mono sub)
  · intro g x hx v
    have hn : g⁻¹ • x ∉ p.K := fun h => hx (by simpa using p.stable g _ h)
    apply (left x hx).injective
    rw [right x hx]
    exact ((p.centerEquivariant g x hx (n _ v)).trans
      (congrArg (b.act g x) (right _ hn v))).symm
  · intro w u y hw hu hy v
    apply smoothInverseAt a b u w y hu hw (centerMap p) n (hm u w y hu hw hy) (left y hy) _ v
    filter_upwards [p.compact.isClosed.isOpen_compl.mem_nhds hy] with x hx
    exact right x hx
  · rw [ek,es]
    intro x hx
    simp only [scaled,h0 x hx,Complex.ofReal_zero,sub_zero,one_smul]
    exact ⟨rfl,left x (mt (@sub x) hx),right x (mt (@sub x) hx)⟩

lemma cov_nonzero_iff (u x : U) (v : Fin U.dim → ℝ) : cov u x v ≠ 0 ↔ v ≠ 0 := by
  constructor
  · rintro h rfl
    apply h
    simp [cov]
  · intro h e
    apply h
    funext l
    simpa [cov] using LinearMap.congr_fun e (chartBasis u x l)

lemma chartOpen (D T : Psi.Summand U) (u : U) : IsOpen (operatorPatch D.B T.B u) :=
  ((isOpen_extChartAt_source u).inter (D.B.opened u)).inter (T.B.opened u)

lemma SmoothBoundary.chartContinuous {σ : D.Symb T} (hs : SmoothBoundary σ)
    (u : U) (v : Fin D.B.rank → ℂ) (z : U × (Fin U.dim → ℝ))
    (hx : z.1 ∈ operatorPatch D.B T.B u) (hn : z.2 ≠ 0) :
    ContinuousAt (fun y : U × (Fin U.dim → ℝ) =>
      T.B.coord u y.1 (extendSym σ y.1 (cov u y.1 y.2) ((D.B.coord u y.1).symm v))) z := by
  apply continuousAt_pi.mpr
  intro j
  apply (hs u v j).continuousOn.continuousAt
  simp only [cov_nonzero_iff]
  exact (((chartOpen D T u).preimage continuous_fst).inter
    (isOpen_ne_fun continuous_snd continuous_const)).mem_nhds ⟨hx,hn⟩

lemma SmoothBoundary.flatContinuous {K : Set U} (hK : IsCompact K)
    (hd : U.dim ≠ 0) {σ : D.Symb T} (hs : SmoothBoundary σ)
    (out : ∀ x ∉ K, ∀ ξ, σ x ξ = σ x 0) :
    ContinuousSeam K (fun _ _ => σ) := by
  intro u v z hz
  let Z := ℝ × U × ℝ × (Fin U.dim → ℝ)
  by_cases hn : z.2.2.2 ≠ 0
  · exact ((hs.chartContinuous u v (z.2.1,z.2.2.2) hz.2.1 hn).comp (f := fun t : Z => (t.2.1,t.2.2.2))
      (show ContinuousAt (fun t : Z => (t.2.1,t.2.2.2)) z from
        (continuous_snd.fst.prodMk continuous_snd.snd.snd).continuousAt)).continuousWithinAt
  have hr : z.2.2.1 = 0 := hz.2.2.2.2.resolve_right (mt (cov_nonzero_iff _ _ _).mp hn)
  have hx : z.2.1 ∉ K := hz.2.2.2.1.resolve_left (by rw [hr]; exact zero_ne_one)
  let η : Fin U.dim → ℝ := fun _ => 1
  have he : η ≠ 0 := fun e => one_ne_zero (congrFun e ⟨0,Nat.pos_of_ne_zero hd⟩)
  have h := (hs.chartContinuous u v (z.2.1,η) hz.2.1 he).comp (f := fun t : Z => (t.2.1,η))
    (show ContinuousAt (fun t : Z => (t.2.1,η)) z from
      (continuous_snd.fst.prodMk continuous_const).continuousAt)
  apply ContinuousAt.continuousWithinAt
  apply h.congr_of_eventuallyEq
  filter_upwards [(show Continuous (fun t : Z => t.2.1) from continuous_snd.fst).continuousAt
    (hK.isClosed.isOpen_compl.mem_nhds hx)] with t ht
  have ho := out t.2.1 ht
  simp only [Function.comp_apply,extendSym,ho]

/-- An approximation on the punctured fibers suffices. The value at zero is
chosen independently, using one nonzero covector at each exterior point. -/
lemma flatReplacement (p : Seam a b) (flat : Flat p) (hd : U.dim ≠ 0)
    {K : Set U} (hK : IsCompact K) (stable : ∀ g : G, ∀ x ∈ K, g • x ∈ K)
    (sub : p.K ⊆ K) (σ : D.Symb T) (hs : SmoothBoundary σ)
    (inv : InvariantSymbol a b σ)
    (rays : ∀ x ξ, ξ ≠ 0 → ∀ c : ℝ, 0 < c → σ x (c • ξ) = σ x ξ)
    (out : ∀ x ∉ K, ∀ ξ η, ξ ≠ 0 → η ≠ 0 → σ x ξ = σ x η)
    (iso : ∀ t ∈ Icc (0:ℝ) 1, ∀ x ξ, ξ ≠ 0 →
      Function.Bijective ((1-(t:ℂ)) • p.s 1 x ξ + (t:ℂ) • σ x ξ)) :
    ∃ q : Seam a b, Path p q ∧ Flat q ∧ SmoothBoundary (q.s 1) ∧
      ∀ x ξ, ξ ≠ 0 → q.s 1 x ξ = σ x ξ := by
  classical
  let e (x : U) := cov x x (fun _ => 1)
  have en (x : U) : e x ≠ 0 := (cov_nonzero_iff _ _ _).mpr
    (fun h => one_ne_zero (congrFun h ⟨0,Nat.pos_of_ne_zero hd⟩))
  let f (x : U) (ξ : Cotangent U x) := if ξ = 0 then e x else ξ
  have fn (x : U) (ξ : Cotangent U x) : f x ξ ≠ 0 := by
    unfold f
    split
    · exact en x
    assumption
  let τ : D.Symb T := fun x ξ => σ x (f x ξ)
  have eq (x : U) (ξ : Cotangent U x) (hn : ξ ≠ 0) : τ x ξ = σ x ξ := by
    simp only [τ,f,ite_eq_right hn]
  have extEq (x : U) (hx : x ∉ K) (ξ : Cotangent U x) : τ x ξ = τ x 0 :=
    out x hx _ _ (fn _ _) (fn _ _)
  have reg : SmoothBoundary τ := by
    intro u v j
    apply (hs u v j).congr
    intro z hz
    simp only [extendSym,eq _ _ hz.2]
  have bi (x : U) (ξ : Cotangent U x) : Function.Bijective (τ x ξ) := by
    simpa only [Complex.ofReal_one,sub_self,zero_smul,one_smul,zero_add] using
      iso 1 (by simp) x _ (fn x ξ)
  have iv (g : G) (x : U) (ξ : Cotangent U x) (hn : ξ ≠ 0) :
      symbolOrbit a b τ g x ξ = τ x ξ := by
    unfold symbolOrbit
    have ne : Excision.push (backMap I g) x ξ ≠ 0 := by
      intro he
      apply hn
      let i := backMap (M := U) I g
      let L := LinearEquiv.ofBijective (mfderiv U.model U.model i.f x).toLinearMap (i.regular x)
      ext v
      obtain ⟨w,rfl⟩ := L.symm.surjective v
      exact LinearMap.congr_fun he w
    rw [eq _ _ hn,eq _ _ ne]
    exact inv g x ξ hn
  let q : Seam a b := {
    K := K
    compact := hK
    stable := stable
    s := fun _ => τ
    continuous := reg.flatContinuous hK hd extEq
    iso := fun x _ ξ _ => bi x ξ
    rays := by
      intro x r ξ _ c hc
      by_cases h : ξ = 0
      · rw [h,smul_zero]
      rw [eq _ _ (smul_ne_zero hc.ne' h),eq _ _ h,rays _ _ h c hc]
    center := extEq
    invariant := by
      intro g x r ξ he
      by_cases h : ξ ≠ 0
      · exact iv g x ξ h
      have hr := he.2.2.resolve_right h
      have hx := he.2.1.resolve_left (by rw [hr]; exact zero_ne_one)
      have hy : (backMap I g).f x ∉ K := fun m => hx (by
        change g⁻¹ • x ∈ K at m
        simpa using stable g _ m)
      have hv := iv g x (e x) (en x)
      simpa only [symbolOrbit,extEq x hx,extEq _ hy] using hv }
  refine ⟨q,Path.ofSegment hK stable sub Subset.rfl ?_,fun x hx _ ξ _ => extEq x hx ξ,reg,eq⟩
  intro t ht x r ξ he
  have hp : p.s r x ξ = p.s 1 x (f x ξ) := by
    rcases he.2.1 with hr | hx
    · subst r
      have hn := he.2.2.resolve_left one_ne_zero
      simp only [f,ite_eq_right hn]
    have hx' := mt (@sub x) hx
    exact (flat x hx' r ξ (he.mono sub)).trans
      (flat x hx' 1 _ ⟨by simp,Or.inl rfl,Or.inr (fn x ξ)⟩).symm
  unfold segment
  rw [hp]
  exact iso t ht x _ (fn x ξ)

section Time
open BoundaryField
local instance symbReal (D T : Psi.Summand U) : Module ℝ (D.Symb T) :=
  Module.compHom (D.Symb T) (algebraMap ℝ ℂ)

/-- Smooth selection along the time interval from locally admissible homogeneous
samples. The admissible sets may be singletons at the endpoints. -/
lemma smoothSelection (hu : Closed U) (A : ℝ → Set (D.Symb T))
    (hc : ∀ t ∈ Icc (0:ℝ) 1, Convex ℝ (A t))
    (hl : ∀ t ∈ Icc (0:ℝ) 1, ∃ p : Seam a b, Psi.HomogeneousSymbol 0 (extendSym (p.s 1)) ∧
      ∀ᶠ r in nhdsWithin t (Icc (0:ℝ) 1), p.s 1 ∈ A r) :
    ∃ σ : ℝ → D.Symb T, Psi.SmoothPath 0 (fun t => extendSym (σ t)) ∧
      (∀ t ∈ Icc (0:ℝ) 1, InvariantSymbol a b (σ t)) ∧ ∀ t ∈ Icc (0:ℝ) 1, σ t ∈ A t := by
  classical
  let B := Icc (0:ℝ) 1
  choose p hp hm using fun t : B => hl t t.property
  have h (t : B) : ∃ W : Set ℝ, IsOpen W ∧ t.val ∈ W ∧
      ∀ r ∈ B, r ∈ W → (p t).s 1 ∈ A r := by
    obtain ⟨W,hW,ho,ht⟩ := mem_nhdsWithin.mp (hm t)
    exact ⟨W,hW,ho,fun r hr hw => ht ⟨hw,hr⟩⟩
  choose W ho ht hw using h
  obtain ⟨J,hJ⟩ := (show IsCompact B from isCompact_Icc).elim_finite_subcover W ho
    (fun r hr => mem_iUnion.mpr ⟨⟨r,hr⟩,ht _⟩)
  have cover : B ⊆ ⋃ j : J, W j.val := by
    intro r hr
    obtain ⟨t,htj,htw⟩ := mem_iUnion₂.mp (hJ hr)
    exact mem_iUnion.mpr ⟨⟨t,htj⟩,htw⟩
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ,ℝ)
    (show IsClosed B from isClosed_Icc) _ (fun j : J => ho j.val) cover
  let s := fun j : J => (p j.val).s 1
  let w := fun j : J => fun t => (ρ j t : ℂ)
  have reg (j : J) : ContDiffOn ℝ ∞ (w j) B :=
    (Complex.ofRealCLM.contDiff.comp (contMDiff_iff_contDiff.mp (ρ j).contMDiff)).contDiffOn
  refine ⟨weighted w s,smoothWeighted hu w s reg (fun j => hp j.val)
    (fun j x ξ hn => (p j.val).rays _ 1 _ ⟨by simp,Or.inl rfl,Or.inr hn⟩),
    fun t _ => invariantWeighted w s (fun j => (p j.val).boundaryInvariant) t,?_⟩
  intro t ht
  have hsum := (hc t ht).finsum_mem (z := s) (fun j => ρ.nonneg j t) (ρ.sum_eq_one ht)
    (fun j hj => hw j.val t ht (hρ j (subset_tsupport _ hj)))
  rw [finsum_eq_sum_of_fintype] at hsum
  have e : weighted w s t = ∑ j : J, ρ j t • s j := by
    funext x ξ
    rw [Finset.sum_apply]
    simp only [Finset.sum_apply]
    rfl
  exact e.symm ▸ hsum

end Time

namespace LocalApprox
open Metric BoundaryField

/-- Freeze the base near one point and approximate on the full sphere there.
The same error bound then holds on nearby fibers by compactness. -/
lemma conical {n : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (x : U) (A : U → E n → F)
    (ha : ∀ ξ, ξ ≠ 0 → ContinuousAt (fun z : U × E n => A z.1 z.2) (x,ξ))
    (hr : ∀ y ξ, ξ ≠ 0 → ∀ c : ℝ, 0 < c → A y (c • ξ) = A y ξ)
    {ε : ℝ} (he : 0 < ε) :
    ∃ B : E n → F, (∀ ξ, ξ ≠ 0 → ContDiffAt ℝ ∞ B ξ) ∧
      (∀ ξ, ∀ c : ℝ, 0 < c → B (c • ξ) = B ξ) ∧
      ∀ᶠ y in nhds x, ∀ ξ, ξ ≠ 0 → dist (B ξ) (A y ξ) < ε := by
  classical
  let S := sphere (0 : E n) 1
  have ne (ξ : E n) (h : ξ ∈ S) : ξ ≠ 0 := by
    rintro rfl
    simp [S] at h
  let V := fun ξ : E n => if ξ ∈ S then ball (A x ξ) ε else univ
  have hc (ξ) : Convex ℝ (V ξ) := by
    unfold V
    split
    · exact convex_ball _ _
    · exact convex_univ
  have loc (ξ) : ∃ c, ∀ᶠ η in nhds ξ, c ∈ V η := by
    by_cases h : ξ ∈ S
    · refine ⟨A x ξ,?_⟩
      have ca : ContinuousAt (A x) ξ :=
        (ha ξ (ne ξ h)).comp (f := fun η => (x,η))
          (continuous_const.prodMk continuous_id).continuousAt
      filter_upwards [ca (ball_mem_nhds _ he)] with η hη
      unfold V
      split
      · exact mem_ball.mpr ((dist_comm (A x ξ) (A x η)).trans_lt (mem_ball.mp hη))
      · trivial
    · refine ⟨0,?_⟩
      filter_upwards [(show IsClosed S from isClosed_sphere).isOpen_compl.mem_nhds h] with η hη
      rw [show V η = univ from ite_eq_right (show η ∉ S from hη)]
      trivial
  obtain ⟨g,hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const
    (n := ⊤) 𝓘(ℝ,E n) hc loc
  let N := fun ξ : E n => ‖ξ‖⁻¹ • ξ
  have cg : ContDiff ℝ ∞ g := contMDiff_iff_contDiff.mp g.contMDiff
  refine ⟨fun ξ => g (N ξ),?_,?_,?_⟩
  · intro ξ hn
    exact cg.contDiffAt.comp ξ (((contDiffAt_norm ℝ hn).inv
      (norm_ne_zero_iff.mpr hn)).smul contDiffAt_id)
  · intro ξ c hc
    change g (‖c • ξ‖⁻¹ • (c • ξ)) = g (‖ξ‖⁻¹ • ξ)
    rw [norm_smul,Real.norm_of_nonneg hc.le,mul_inv_rev,smul_smul,mul_assoc,
      inv_mul_cancel₀ hc.ne',mul_one]
  · have uniform : ∀ᶠ y in nhds x, ∀ ξ ∈ S, dist (g ξ) (A y ξ) < ε := by
      apply (show IsCompact S from isCompact_sphere _ _).eventually_forall_of_forall_eventually
      intro ξ hξ
      have h : dist (g ξ) (A x ξ) < ε := by
        simpa only [V,ite_eq_left hξ,mem_ball] using hg ξ
      exact ((cg.continuous.comp continuous_snd).continuousAt.dist
        (ha ξ (ne ξ hξ))).eventually (gt_mem_nhds h)
    filter_upwards [uniform] with y hy
    intro ξ hn
    have hN : N ξ ∈ S := by
      simp only [S,mem_sphere_zero_iff_norm,N,norm_smul,Real.norm_of_nonneg
        (inv_nonneg.mpr (norm_nonneg ξ)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]
    exact (hr y ξ hn _ (inv_pos.mpr (norm_pos_iff.mpr hn))) ▸ hy (N ξ) hN

abbrev Mat (D T : Psi.Summand U) := V D.B.rank →L[ℂ] V T.B.rank

def localMatrix (p : Seam a b) (u y : U) (ξ : E U.dim) : Mat D T :=
  (coordinates (p.s 1) u y (fun l => ξ l)).toContinuousLinearMap

lemma continuousMatrix (p : Seam a b) (u y : U) (hy : y ∈ operatorPatch D.B T.B u)
    (ξ : E U.dim) (hn : ξ ≠ 0) :
    ContinuousAt (fun z : U × E U.dim => localMatrix p u z.1 z.2) (y,ξ) := by
  apply continuousAt_clm_apply.mpr
  intro v
  let L := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin U.dim => ℝ)
  let f := fun z : U × E U.dim => ((0:ℝ),z.1,(1:ℝ),L z.2)
  have cf : Continuous f := continuous_const.prodMk (continuous_fst.prodMk
    (continuous_const.prodMk (L.continuous.comp continuous_snd)))
  have h := (p.continuous u v).comp cf.continuousOn
    (s := operatorPatch D.B T.B u ×ˢ {η | η ≠ 0})
    (fun z hz => ⟨by simp [f],hz.1,⟨by simp [f],Or.inl rfl,Or.inr (cov_ne _ _ hz.2)⟩⟩)
  exact h.continuousAt (((chartOpen D T u).prod isOpen_ne).mem_nhds ⟨hy,hn⟩)

lemma approximate (p : Seam a b) (u : U) {ε : ℝ} (he : 0 < ε) :
    ∃ B : E U.dim → Mat D T, (∀ ξ, ξ ≠ 0 → ContDiffAt ℝ ∞ B ξ) ∧
      (∀ ξ, ∀ c : ℝ, 0 < c → B (c • ξ) = B ξ) ∧
      ∀ᶠ y in nhds u, ∀ ξ, ξ ≠ 0 → dist (B ξ) (localMatrix p u y ξ) < ε := by
  apply conical u (localMatrix p u)
    (continuousMatrix p u u ⟨⟨mem_extChartAt_source u,D.B.covers u⟩,T.B.covers u⟩) _ he
  intro y ξ hn c hc
  have e : (fun l => (c • ξ) l) = c • (fun l => ξ l) := rfl
  simp only [localMatrix,BoundaryField.coordinates,e,cov_scale,extendSym,
    p.rays y 1 _ ⟨by simp,Or.inl rfl,Or.inr (cov_ne _ _ hn)⟩ c hc]


abbrev Ray (U : Manifold) := Fin U.dim → ℝ
def chartRay (u x : U) (ξ : Cotangent U x) : E U.dim :=
  WithLp.toLp 2 (fun i => ξ (chartBasis u x i))

lemma chartRay_ne (u x : U) {ξ : Cotangent U x} (h : ξ ≠ 0) : chartRay u x ξ ≠ 0 := by
  intro e
  apply h
  apply (chartBasis u x).ext
  intro i
  exact congrArg (fun z : E U.dim => z i) e

lemma cov_eval (w x : U) (hx : x ∈ chartDomain w) (v : Ray U) (d : Tangent U x) :
    cov w x v d = ∑ j, (trivializationAt (Model U) (TangentSpace U.model) w ⟨x,d⟩).2 j * v j := by
    let e := trivializationAt (Model U) (TangentSpace U.model) w
    have hb {y : U} (hy : y ∈ chartDomain w) : y ∈ e.baseSet := by
      unfold e
      rw [TangentBundle.trivializationAt_baseSet]
      rwa [chartDomain,extChartAt_source] at hy
    have rep : d = ∑ j, (e ⟨x,d⟩).2 j • chartBasis w x j := by
      apply (e.continuousLinearEquivAt ℝ x (hb hx)).injective
      rw [map_sum]
      have he (j) : e.continuousLinearEquivAt ℝ x (hb hx) (chartBasis w x j) =
          Pi.single j (1 : ℝ) := by
        have hj : chartBasis w x j =
            (e.continuousLinearEquivAt ℝ x (hb hx)).symm (Pi.single j (1 : ℝ)) := by
          have mem := hb hx
          unfold e at mem ⊢
          rw [chartBasis,dite_eq_left mem,Module.Basis.map_apply,Pi.basisFun_apply]
          rfl
        rw [hj,ContinuousLinearEquiv.apply_symm_apply]
      simp only [map_smul,he]
      change (e ⟨x,d⟩).2 = _
      ext j
      simp [Finset.sum_apply,Pi.single_apply]
    conv_lhs => rw [rep,map_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp [cov,e]

lemma transitionRay (u w : U) (z : U × Ray U) (hu : z.1 ∈ chartDomain u)
    (hw : z.1 ∈ chartDomain w) :
    ContMDiffAt (U.model.prod 𝓘(ℝ,Ray U)) 𝓘(ℝ,E U.dim) ∞
      (fun t : U × Ray U => chartRay u t.1 (cov w t.1 t.2)) z := by
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin U.dim => ℝ)).symm
  let e := trivializationAt (Model U) (TangentSpace U.model) w
  have hb {x : U} (hx : x ∈ chartDomain w) : x ∈ e.baseSet := by
    unfold e chartDomain at *
    rw [TangentBundle.trivializationAt_baseSet]
    rwa [extChartAt_source] at hx
  let A (i : Fin U.dim) (x : U) := (e ⟨x,chartBasis u x i⟩).2
  have hA (i) : ContMDiffAt U.model 𝓘(ℝ,Ray U) ∞ (A i) z.1 :=
    (Bundle.Trivialization.contMDiffAt_section_iff (s := fun x => chartBasis u x i)
      e (hb hw)).mp ((SymbolRules.chartFrame u i).contMDiffAt
        ((isOpen_extChartAt_source u).mem_nhds hu))
  have eq (x : U) (hx : x ∈ chartDomain w) (v : Ray U) (i : Fin U.dim) :
      cov w x v (chartBasis u x i) = ∑ j, A i x j * v j :=
    cov_eval w x hx v _
  have h : ContMDiffAt (U.model.prod 𝓘(ℝ,Ray U)) 𝓘(ℝ,Ray U) ∞
      (fun t : U × Ray U => fun i => ∑ j, A i t.1 j * t.2 j) z := by
    apply contMDiffAt_pi_module_iff.mpr
    intro i
    apply ContMDiffAt.sum
    intro j _
    exact ((contMDiffAt_pi_module_iff.mp (hA i) j).comp z contMDiffAt_fst).mul
      (contMDiffAt_pi_module_iff.mp contMDiffAt_snd j)
  apply (L.contDiff.contMDiff.contMDiffAt.comp z h).congr_of_eventuallyEq
  filter_upwards [(show Continuous (fun t : U × Ray U => t.1) from continuous_fst).continuousAt
    ((isOpen_extChartAt_source w).mem_nhds hw)] with t ht
  exact congrArg L (funext (eq _ ht t.2))

def liftMatrix (D T : Psi.Summand U) (u : U) (B : E U.dim → Mat D T) : D.Symb T :=
  fun x ξ => (proj T u x).comp ((B (chartRay u x ξ)).toLinearMap.comp (incl D u x))

lemma liftMatrix_rays (u : U) (B : E U.dim → Mat D T)
    (hr : ∀ ξ, ∀ c : ℝ, 0 < c → B (c • ξ) = B ξ)
    (x : U) (ξ : Cotangent U x) (c : ℝ) (hc : 0 < c) :
    liftMatrix D T u B x (c • ξ) = liftMatrix D T u B x ξ := by
  have e : chartRay u x (c • ξ) = c • chartRay u x ξ := by ext j; rfl
  simp only [liftMatrix,e,hr _ _ hc]

lemma liftMatrix_smooth (a : SummandAction (G := G) I D) (b : SummandAction (G := G) I T)
    (u : U) (B : E U.dim → Mat D T) (hs : ∀ ξ, ξ ≠ 0 → ContDiffAt ℝ ∞ B ξ)
    (w : U) (v : V D.B.rank) (z : U × Ray U)
    (hu : z.1 ∈ operatorPatch D.B T.B u) (hw : z.1 ∈ operatorPatch D.B T.B w)
    (hn : cov w z.1 z.2 ≠ 0) :
    ContMDiffAt (U.model.prod 𝓘(ℝ,Ray U)) 𝓘(ℝ,V T.B.rank) ∞
      (fun t : U × Ray U => BoundaryField.coordinates (liftMatrix D T u B) w t.1 t.2 v) z := by
  let A := fun x => matrix w w (fun x => (LinearMap.id : D.fiber x →ₗ[ℂ] D.fiber x)) x
  let Q := fun x => matrix u u (fun x => (LinearMap.id : T.fiber x →ₗ[ℂ] T.fiber x)) x
  have hd : ContMDiffAt U.model 𝓘(ℝ,V D.B.rank) ∞ (fun x => A x v) z.1 :=
    smoothProjection a w z.1 hw.1.2 v
  have hq : ContMDiffAt U.model 𝓘(ℝ,V T.B.rank →L[ℝ] V T.B.rank) ∞ Q z.1 :=
    smoothMatrix (smoothProjection b u z.1 hu.2)
  have hi := (changeSmooth D.B u w z.1 hu.1.2 hw.1.2).clm_apply hd
  have hB := (hs _ (chartRay_ne u _ hn)).contMDiffAt.comp z
    (transitionRay u w z hu.1.1 hw.1.1)
  let R : Mat D T →ₗ[ℝ] (V D.B.rank →L[ℝ] V T.B.rank) := {
    toFun t := t.restrictScalars ℝ
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  have h := (R.toContinuousLinearMap.contMDiff.contMDiffAt.comp z hB).clm_apply
    (hi.comp z contMDiffAt_fst)
  have h' := (hq.comp z contMDiffAt_fst).clm_apply h
  apply (((changeSmooth T.B w u z.1 hw.2 hu.2).comp z contMDiffAt_fst).clm_apply h').congr_of_eventuallyEq
  apply Filter.Eventually.of_forall
  intro t
  let x := t.1
  let d := proj D w x v
  let M := B (chartRay u x (cov w x t.2))
  change T.B.coord w x (proj T u x (M (D.B.coord u x d.val))).val =
    T.B.coord w x ((T.B.coord u x).symm (T.B.coord u x
      (proj T u x (M (D.B.coord u x ((D.B.coord w x).symm (D.B.coord w x d.val))))).val))
  rw [LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]


variable {J : Type} (ρ : SmoothPartitionOfUnity J U.model U univ)
  (s : J → D.Symb T)

def combine : D.Symb T :=
  fun x ξ => ∑ i ∈ ρ.finsupport x, (ρ i x : ℂ) • s i x ξ

lemma combine_eq (x : U) (ξ : Cotangent U x) (L : Finset J) (h : ρ.finsupport x ⊆ L) :
    combine ρ s x ξ = ∑ i ∈ L, (ρ i x : ℂ) • s i x ξ := by
  apply Finset.sum_subset h
  intro i _ hn
  have e : ρ i x = 0 := by
    by_contra he
    exact hn ((ρ.mem_finsupport x).mpr he)
  rw [e,Complex.ofReal_zero,zero_smul]

lemma combine_rays
    (hr : ∀ i x, x ∈ tsupport (ρ i) → ∀ ξ, ∀ c : ℝ, 0 < c → s i x (c • ξ) = s i x ξ)
    (x : U) (ξ : Cotangent U x) (c : ℝ) (hc : 0 < c) :
    combine ρ s x (c • ξ) = combine ρ s x ξ := by
  apply Finset.sum_congr rfl
  intro i hi
  rw [hr i x (subset_tsupport _ ((ρ.mem_finsupport x).mp hi)) ξ c hc]

lemma combine_smooth
    (hs : ∀ i w v (z : U × Ray U), z.1 ∈ tsupport (ρ i) →
      z.1 ∈ operatorPatch D.B T.B w → cov w z.1 z.2 ≠ 0 →
      ContMDiffAt (U.model.prod 𝓘(ℝ,Ray U)) 𝓘(ℝ,V T.B.rank) ∞
        (fun t : U × Ray U => BoundaryField.coordinates (s i) w t.1 t.2 v) z) :
    SmoothBoundary (combine ρ s) := by
  intro w v j z hz
  let L := ρ.fintsupport z.1
  let f (i : J) (t : U × Ray U) :=
    (ρ i t.1 : ℂ) * BoundaryField.coordinates (s i) w t.1 t.2 v j
  have h : ContMDiffAt (U.model.prod 𝓘(ℝ,Ray U)) 𝓘(ℝ,ℂ) ∞
      (fun t => ∑ i ∈ L, f i t) z := by
    apply ContMDiffAt.sum
    intro i hi
    have a := (Complex.ofRealCLM.contMDiff.comp (ρ i).contMDiff).contMDiffAt
      (x := z.1)
    have b := contMDiffAt_pi_module_iff.mp
      (hs i w v z ((ρ.mem_fintsupport_iff _ _).mp hi) hz.1 hz.2) j
    exact ((contMDiffAt_const (c := ContinuousLinearMap.mul ℝ ℂ)).clm_apply
      (a.comp z contMDiffAt_fst)).clm_apply b
  apply ContMDiffAt.contMDiffWithinAt
  apply h.congr_of_eventuallyEq
  filter_upwards [(show Continuous (fun t : U × Ray U => t.1) from continuous_fst).continuousAt
    (ρ.eventually_finsupport_subset z.1)] with t ht
  let e := (T.B.coord w t.1).toLinearMap.comp (T.fiber t.1).subtype
  let d := proj D w t.1 v
  let ξ := cov w t.1 t.2
  change e (combine ρ s t.1 ξ d) j = ∑ i ∈ L, (ρ i t.1 : ℂ) * e (s i t.1 ξ d) j
  rw [combine_eq ρ s t.1 ξ L ht]
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul]


lemma exterior_matrix (p : Seam a b) (flat : Flat p) (u y : U) (hy : y ∉ p.K)
    (ξ η : E U.dim) (hn : ξ ≠ 0) (he : η ≠ 0) :
    localMatrix p u y ξ = localMatrix p u y η := by
  have e (ζ : E U.dim) (hz : ζ ≠ 0) : p.s 1 y (cov u y (fun j => ζ j)) = p.s 0 y 0 :=
    flat y hy 1 _ ⟨by simp,Or.inl rfl,Or.inr (cov_ne _ _ hz)⟩
  simp only [localMatrix,BoundaryField.coordinates,extendSym,e ξ hn,e η he]

/-- A base chart contributes only constant matrices in the exterior. -/
lemma localChoice (p : Seam a b) (flat : Flat p) (hd : U.dim ≠ 0)
    {K : Set U} (hK : p.K ⊆ interior K) (u : U) {ε : ℝ} (he : 0 < ε) :
    ∃ (W : Set U) (B : E U.dim → Mat D T), IsOpen W ∧ u ∈ W ∧
      W ⊆ operatorPatch D.B T.B u ∧
      (∀ ξ, ξ ≠ 0 → ContDiffAt ℝ ∞ B ξ) ∧
      (∀ ξ, ∀ c : ℝ, 0 < c → B (c • ξ) = B ξ) ∧
      (∀ y ∈ W, ∀ ξ, ξ ≠ 0 → dist (B ξ) (localMatrix p u y ξ) < ε) ∧
      (∀ y ∈ W, y ∉ K → ∀ ξ η, B ξ = B η) := by
  obtain ⟨B,hb,hr,hc⟩ := approximate p u he
  obtain ⟨V,hv,ho,hu⟩ := mem_nhds_iff.mp hc
  let W := V ∩ operatorPatch D.B T.B u
  have hw : IsOpen W := ho.inter (chartOpen D T u)
  have mem : u ∈ W := ⟨hu,⟨mem_extChartAt_source u,D.B.covers u⟩,T.B.covers u⟩
  by_cases h : u ∈ p.K
  · exact ⟨W ∩ interior K,B,hw.inter isOpen_interior,⟨mem,hK h⟩,
      fun _ hy => hy.1.2,hb,hr,fun _ hy => hv hy.1.1,
      fun _ hy hn => (hn (interior_subset hy.2)).elim⟩
  let η := chartRay u u (cov u u (fun _ => 1))
  have ne : η ≠ 0 := chartRay_ne _ _ ((cov_nonzero_iff _ _ _).mpr
    (fun eq => one_ne_zero (congrFun eq ⟨0,Nat.pos_of_ne_zero hd⟩)))
  refine ⟨W ∩ p.Kᶜ,fun _ => B η,hw.inter p.compact.isClosed.isOpen_compl,⟨mem,h⟩,
    fun _ hy => hy.1.2,fun _ _ => contDiffAt_const,fun _ _ _ => rfl,?_,
    fun _ _ _ _ _ => rfl⟩
  intro y hy ξ hn
  rw [exterior_matrix p flat u y hy.2 ξ η hn ne]
  exact hv hy.1.1 η ne

/-- Smooth approximation for arbitrary pointwise convex constraints which
admit a local tolerance in ambient matrix coordinates. -/
theorem approximateConvex [LocallyCompactSpace U] (p : Seam a b) (flat : Flat p)
    (hd : U.dim ≠ 0) {K : Set U} (hK : p.K ⊆ interior K)
    (A : ∀ x : U, Cotangent U x → Set (D.fiber x →ₗ[ℂ] T.fiber x))
    (comb : ∀ x ξ, ξ ≠ 0 → ∀ (J : Finset U) (w : U → ℝ)
      (m : U → D.fiber x →ₗ[ℂ] T.fiber x), (∀ i ∈ J, 0 ≤ w i) →
      (∑ i ∈ J, w i) = 1 → (∀ i ∈ J, m i ∈ A x ξ) →
      (∑ i ∈ J, (w i : ℂ) • m i) ∈ A x ξ)
    (tol : ∀ u : U, ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ x in nhds u, ∀ ξ : Cotangent U x, ξ ≠ 0 →
      ∀ B : Mat D T, dist B (localMatrix p u x (chartRay u x ξ)) < ε →
        (proj T u x).comp (B.toLinearMap.comp (incl D u x)) ∈ A x ξ) :
    ∃ σ : D.Symb T, SmoothBoundary σ ∧
      (∀ x ξ, ∀ c : ℝ, 0 < c → σ x (c • ξ) = σ x ξ) ∧
      (∀ x ∉ K, ∀ ξ η, σ x ξ = σ x η) ∧ ∀ x ξ, ξ ≠ 0 → σ x ξ ∈ A x ξ := by
  classical
  choose ε hε ht using tol
  choose W B ho hw hp hb hr hc he using fun u => localChoice p flat hd hK u (hε u)
  choose V hv vo vu using fun u => mem_nhds_iff.mp (ht u)
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate U.model isClosed_univ
    (fun i => W i ∩ V i) (fun i => (ho i).inter (vo i))
    (fun x _ => mem_iUnion.mpr ⟨x,hw x,vu x⟩)
  let s := fun u => liftMatrix D T u (B u)
  refine ⟨combine ρ s,combine_smooth ρ s ?_,
    combine_rays ρ s (fun i x _ => liftMatrix_rays i _ (hr i) x),?_,?_⟩
  · intro i w v z hz
    exact liftMatrix_smooth a b i _ (hb i) w v z (hp i (hρ i hz).1)
  · intro x hx ξ η
    apply Finset.sum_congr rfl
    intro i hi
    have h := he i x (hρ i (subset_tsupport _ ((ρ.mem_finsupport x).mp hi))).1 hx
    simp only [s,liftMatrix,h (chartRay i x ξ) (chartRay i x η)]
  · intro x ξ hn
    apply comb x ξ hn (ρ.finsupport x) (fun i => ρ i x) (fun i => s i x ξ)
      (fun i _ => ρ.nonneg i x) (ρ.sum_finsupport x trivial)
    intro i hi
    have h := hρ i (subset_tsupport _ ((ρ.mem_finsupport x).mp hi))
    exact hv i h.2 ξ hn _ (hc i x h.1 _ (chartRay_ne _ _ hn))

end LocalApprox

namespace Control
open LocalApprox Metric

lemma inverseAct_section (b : SummandAction (G := G) I T) (g : G) (x : U)
    (s : ∀ x, T.fiber x) :
    inverseAct b g x (s x) = b.act g⁻¹ (g⁻¹ • x) (s _) := by
  have move {y z : U} (h : y = z) : moveFiber T h (s y) = s z := by subst z; rfl
  simp only [inverseAct,LinearMap.comp_apply,move]

lemma act_inverseAct (b : SummandAction (G := G) I T) (g : G) (x : U) (v : T.fiber x) :
    b.act g x (inverseAct b g x v) = v := by
  classical
  let s : ∀ y, T.fiber y := fun y => if h : x = y then moveFiber T h v else 0
  have hx : s x = v := by simp [s,moveFiber]
  rw [← hx,inverseAct_section]
  exact (b.mul s g g⁻¹ x).trans (by rw [mul_inv_cancel]; exact b.unit s x)

variable (ρ : SmoothPartitionOfUnity U U.model U univ)

def test (b : SummandAction (G := G) I T) (g : G) (i x : U) :
    T.fiber x →ₗ[ℂ] V T.B.rank :=
  (incl T i (g⁻¹ • x)).comp (inverseAct b g x)

lemma test_injective (b : SummandAction (G := G) I T) (g : G) (i x : U) :
    Function.Injective (test b g i x) :=
  (show Function.LeftInverse (proj T i (g⁻¹ • x)) (incl T i (g⁻¹ • x))
    from retract T i _).injective.comp
    (show Function.LeftInverse (b.act g x) (inverseAct b g x) from act_inverseAct b g x).injective

def Allowed (b : SummandAction (G := G) I T) (δ : ℝ)
    (x : U) (P : D.fiber x →ₗ[ℂ] T.fiber x) : Set (D.fiber x →ₗ[ℂ] T.fiber x) :=
  {Q | ∀ g i, g⁻¹ • x ∈ tsupport (ρ i) → ∀ v,
    dist (test b g i x (Q v)) (test b g i x (P v)) ≤ δ * ‖test b g i x (P v)‖}

lemma allowed_sum {x : U} {P : D.fiber x →ₗ[ℂ] T.fiber x} {δ : ℝ}
    {J : Type} (S : Finset J) (w : J → ℝ) (m : J → D.fiber x →ₗ[ℂ] T.fiber x)
    (hn : ∀ i ∈ S, 0 ≤ w i) (ho : (∑ i ∈ S, w i) = 1)
    (hm : ∀ i ∈ S, m i ∈ Allowed ρ b δ x P) :
    (∑ i ∈ S, (w i : ℂ) • m i) ∈ Allowed ρ b δ x P := by
  intro g i hi v
  let F := test b g i x
  have h := (convex_closedBall (F (P v)) (δ * ‖F (P v)‖)).sum_mem (z := fun j => F (m j v))
    hn ho (fun j hj => hm j hj g i hi v)
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul]
  simp only [Complex.coe_smul]
  exact h

lemma bijective {x : U} {P Q : D.fiber x →ₗ[ℂ] T.fiber x}
    (hp : Function.Bijective P) {δ : ℝ} (hd : δ < 1) (h : Q ∈ Allowed ρ b δ x P) :
    Function.Bijective Q := by
  letI : FiniteDimensional ℂ (D.B.fiber x) :=
    FiniteDimensional.of_injective _ (D.B.coord x x).injective
  letI : FiniteDimensional ℂ (T.B.fiber x) :=
    FiniteDimensional.of_injective _ (T.B.coord x x).injective
  obtain ⟨i,hi⟩ := ρ.exists_pos_of_mem (mem_univ x)
  have hx : (1 : G)⁻¹ • x ∈ tsupport (ρ i) := by
    simpa using (subset_tsupport (ρ i) (show x ∈ Function.support (ρ i) from hi.ne'))
  have inj : Function.Injective Q := by
    apply (injective_iff_map_eq_zero Q).mpr
    intro v hv
    have hh := h 1 i hx v
    rw [hv,map_zero,dist_zero_left] at hh
    by_contra hn
    have pos : 0 < ‖test b 1 i x (P v)‖ :=
      norm_pos_iff.mpr (fun hz => hn (hp.1 ((test_injective b 1 i x)
        (hz.trans (by rw [map_zero,map_zero])))))
    exact (mul_lt_of_lt_one_left pos hd).not_ge hh
  exact ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (LinearEquiv.ofBijective P hp).finrank_eq).mp inj⟩

lemma segment {x : U} {P Q : D.fiber x →ₗ[ℂ] T.fiber x}
    (hp : Function.Bijective P) {δ : ℝ} (hd : δ < 1) (h : Q ∈ Allowed ρ b δ x P)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    Function.Bijective ((1-(t:ℂ)) • P + (t:ℂ) • Q) := by
  apply bijective ρ hp hd (b := b)
  intro g i hi v
  have e : test b g i x (((1-(t:ℂ)) • P + (t:ℂ) • Q) v) - test b g i x (P v) =
      (t:ℂ) • (test b g i x (Q v) - test b g i x (P v)) := by
    rw [LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,map_add,map_smul,
      map_smul,sub_smul,one_smul,smul_sub]
    abel
  rw [dist_eq_norm,e,norm_smul,Complex.norm_real,Real.norm_of_nonneg ht.1,← dist_eq_norm]
  exact (mul_le_of_le_one_left dist_nonneg ht.2).trans (h g i hi v)


variable [IsTopologicalGroup G] [LieGroup I ∞ G]

def viewMap (b : SummandAction (G := G) I T) (u i : U) (g : G) (x : U) :
    V T.B.rank →L[ℂ] V T.B.rank :=
  ((test b g i x).comp (proj T u x)).toContinuousLinearMap

lemma view_cont (b : SummandAction (G := G) I T) (u i : U) (g : G) (x : U)
    (hx : x ∈ T.B.patch u) (hi : g⁻¹ • x ∈ T.B.patch i) :
    ContinuousAt (fun p : G × U => viewMap b u i p.1 p.2) (g,x) := by
  apply continuousAt_clm_apply.mpr
  intro v
  have H := b.regular i u v g⁻¹ (g⁻¹ • x) hi (by simpa)
  have c : Continuous (fun p : G × U => (p.1⁻¹,p.1⁻¹ • p.2)) :=
    continuous_fst.inv.prodMk ((contMDiff_smul (n := ∞) (I := I) (I' := U.model)).continuous.comp
      (continuous_fst.inv.prodMk continuous_snd))
  apply (H.continuousAt.comp (f := fun p : G × U => (p.1⁻¹,p.1⁻¹ • p.2))
    c.continuousAt).congr_of_eventuallyEq
  apply Filter.Eventually.of_forall
  intro p
  exact congrArg (incl T i (p.1⁻¹ • p.2))
    (inverseAct_section b p.1 p.2 (fun z => proj T u z v))

abbrev Input (D T : Psi.Summand U) (G : Type) :=
  (U × Mat D T) × G × E U.dim × V D.B.rank

def defect (p : Seam a b) (u i : U) (δ : ℝ) (z : Input D T G) : Prop :=
  let y := z.1.1
  let R := viewMap b u i z.2.1 y
  let w := z.2.2.2
  ‖R (z.1.2 w)‖ < δ * ‖R (localMatrix p u y z.2.2.1 w)‖ +
    ‖w - incl D u y (proj D u y w)‖

lemma defect_near (p : Seam a b) (u i : U) {δ : ℝ} (hd : 0 < δ)
    (g : G) (hi : g⁻¹ • u ∈ T.B.patch i) (ξ : E U.dim) (hn : ξ ≠ 0)
    (v : V D.B.rank) (hv : v ≠ 0) :
    ∀ᶠ z in nhds (((u,0),g,ξ,v) : Input D T G), defect p u i δ z := by
  let z₀ : Input D T G := ((u,0),g,ξ,v)
  let R := fun z : Input D T G => viewMap b u i z.2.1 z.1.1
  let P := fun x => matrix u u (fun x => (LinearMap.id : D.fiber x →ₗ[ℂ] D.fiber x)) x
  have cp : ContinuousAt P u :=
    continuousAt_clm_apply.mpr fun w => (smoothProjection a u u (D.B.covers u) w).continuousAt
  have cr : ContinuousAt R z₀ :=
    (view_cont b u i g u (T.B.covers u) hi).comp
      (x := z₀) (f := fun z : Input D T G => (z.2.1,z.1.1)) (by fun_prop)
  have ca : ContinuousAt (fun z : Input D T G => localMatrix p u z.1.1 z.2.2.1) z₀ :=
    (continuousMatrix p u u ⟨⟨mem_extChartAt_source u,D.B.covers u⟩,T.B.covers u⟩ ξ hn).comp
      (x := z₀) (f := fun z : Input D T G => (z.1.1,z.2.2.1)) (by fun_prop)
  have cw : ContinuousAt (fun z : Input D T G => z.2.2.2) z₀ := by fun_prop
  have cL := (cr.clm_apply ((show ContinuousAt (fun z : Input D T G => z.1.2) z₀ by
    fun_prop).clm_apply cw)).norm
  have cR := ((continuousAt_const (y := δ)).mul (cr.clm_apply (ca.clm_apply cw)).norm).add
    (cw.sub ((cp.comp (f := fun z : Input D T G => z.1.1) (by fun_prop)).clm_apply cw)).norm
  apply cL.eventually_lt cR
  change ‖viewMap b u i g u (0 : V T.B.rank)‖ <
    δ * ‖viewMap b u i g u (localMatrix p u u ξ v)‖ + ‖v - P u v‖
  rw [map_zero,norm_zero]
  by_cases e : v = P u v
  · have h : proj D u u v ≠ 0 := by
      intro hz
      apply hv
      exact e.trans (show incl D u u (proj D u u v) = 0 by rw [hz,map_zero])
    have he : viewMap b u i g u (localMatrix p u u ξ v) ≠ 0 := by
      change test b g i u (proj T u u (incl T u u
        (p.s 1 u (cov u u (fun l => ξ l)) (proj D u u v)))) ≠ 0
      rw [retract]
      exact fun hz => h ((p.boundaryInvertible u _ (cov_ne _ _ hn)).1
        (test_injective b g i u (hz.trans (by rw [map_zero,map_zero]))))
    exact add_pos_of_pos_of_nonneg (mul_pos hd (norm_pos_iff.mpr he)) (norm_nonneg _)
  exact add_pos_of_nonneg_of_pos (mul_nonneg hd.le (norm_nonneg _))
    (norm_pos_iff.mpr (sub_ne_zero.mpr e))


variable [CompactSpace G]

lemma defect_uniform (hρ : ρ.IsSubordinate T.B.patch)
    (p : Seam a b) (u : U) {δ : ℝ} (hd : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ x in nhds u, ∀ M : Mat D T, ‖M‖ < ε →
      ∀ (g : G) (ξ : E U.dim) (v : V D.B.rank), ‖ξ‖ = 1 → ‖v‖ = 1 →
      ∀ i, g⁻¹ • x ∈ tsupport (ρ i) → defect p u i δ ((x,M),g,ξ,v) := by
  let S := (univ : Set G) ×ˢ sphere (0 : E U.dim) 1 ×ˢ sphere (0 : V D.B.rank) 1
  have hc : IsCompact S := isCompact_univ.prod
    ((isCompact_sphere _ _).prod (isCompact_sphere _ _))
  have hh : ∀ᶠ w in nhds ((u,0) : U × Mat D T), ∀ z ∈ S,
      ∀ i, z.1⁻¹ • w.1 ∈ tsupport (ρ i) → defect p u i δ (w,z) := by
    apply hc.eventually_forall_of_forall_eventually
    rintro ⟨g,ξ,v⟩ ⟨_,hξ,hv⟩
    have hn : ξ ≠ 0 := by rintro rfl; simp at hξ
    have hnv : v ≠ 0 := by rintro rfl; simp at hv
    have H : ∀ᶠ z in nhds (((u,0),g,ξ,v) : Input D T G),
        ∀ i ∈ ρ.fintsupport (g⁻¹ • u), defect p u i δ z := by
      apply (Filter.eventually_all_finset _).mpr
      intro i hi
      exact defect_near p u i hd g (hρ i ((ρ.mem_fintsupport_iff _ _).mp hi)) ξ hn v hnv
    have c : Continuous (fun z : Input D T G => z.2.1⁻¹ • z.1.1) :=
      (contMDiff_smul (n := ∞) (G := G) (I := I) (I' := U.model)).continuous.comp
        (continuous_snd.fst.inv.prodMk continuous_fst.fst)
    filter_upwards [H,(c.tendsto (((u,0),g,ξ,v) : Input D T G)).eventually
      (ρ.eventually_fintsupport_subset (g⁻¹ • u))] with z hz hs
    exact fun i hi => hz i (hs ((ρ.mem_fintsupport_iff _ _).mpr hi))
  obtain ⟨W,hw,V',hv,sub⟩ := mem_nhds_prod_iff.mp hh
  obtain ⟨ε,he,hε⟩ := Metric.mem_nhds_iff.mp hv
  refine ⟨ε,he,?_⟩
  filter_upwards [hw] with x hx
  intro M hM g ξ v hξ hv
  exact sub (show (x,M) ∈ W ×ˢ V' from ⟨hx,hε (by simpa using hM)⟩)
    (g,ξ,v) ⟨trivial,mem_sphere_zero_iff_norm.mpr hξ,mem_sphere_zero_iff_norm.mpr hv⟩

lemma localMatrix_ray (p : Seam a b) (u x : U) (ξ : Cotangent U x) (hn : ξ ≠ 0)
    (c : ℝ) (hc : 0 < c) (v : D.fiber x) :
    localMatrix p u x (c • chartRay u x ξ) (incl D u x v) =
      incl T u x (p.s 1 x ξ v) := by
  have e : (fun l => (c • chartRay u x ξ) l) = c • (fun l => ξ (chartBasis u x l)) := rfl
  change incl T u x (p.s 1 x (cov u x (fun l => (c • chartRay u x ξ) l))
    (proj D u x (incl D u x v))) = _
  rw [e,cov_scale,cov_coords,p.rays _ _ _ ⟨by simp,Or.inl rfl,Or.inr hn⟩ c hc,retract]

lemma tolerance (hρ : ρ.IsSubordinate T.B.patch)
    (p : Seam a b) (u : U) {δ : ℝ} (hd : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ x in nhds u, ∀ ξ : Cotangent U x, ξ ≠ 0 →
      ∀ B : Mat D T, dist B (localMatrix p u x (chartRay u x ξ)) < ε →
        (proj T u x).comp (B.toLinearMap.comp (incl D u x)) ∈ Allowed ρ b δ x (p.s 1 x ξ) := by
  obtain ⟨ε,he,h⟩ := defect_uniform ρ hρ p u hd
  refine ⟨ε,he,?_⟩
  filter_upwards [h] with x hx
  intro ξ hn B hB g i hi v
  by_cases hv : v = 0
  · simp [hv]
  let η := chartRay u x ξ
  let w := incl D u x v
  have hη : 0 < ‖η‖ := norm_pos_iff.mpr (chartRay_ne _ _ hn)
  have hw : 0 < ‖w‖ := norm_pos_iff.mpr fun e => hv
    ((retract D u x v).symm.trans ((congrArg (proj D u x) e).trans (map_zero _)))
  let c : ℂ := (‖w‖⁻¹ : ℝ)
  have cv : 0 < ‖c‖ := by simp [c,hw]
  have ew : ‖c • w‖ = 1 := by simp [norm_smul,c,hw.ne']
  have eη : ‖‖η‖⁻¹ • η‖ = 1 := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hη.ne']
  let A := localMatrix p u x η
  have H := hx (B-A) (by rwa [← dist_eq_norm]) g _ _ eη ew i hi
  let R := viewMap b u i g x
  change ‖R ((B-A) (c • w))‖ < δ * ‖R (localMatrix p u x (‖η‖⁻¹ • η) (c • w))‖ +
    ‖c • w - incl D u x (proj D u x (c • w))‖ at H
  have eq : A w = incl T u x (p.s 1 x ξ v) := by
    simpa only [one_smul] using localMatrix_ray p u x ξ hn 1 zero_lt_one v
  have eq' : localMatrix p u x (‖η‖⁻¹ • η) w = incl T u x (p.s 1 x ξ v) :=
    localMatrix_ray p u x ξ hn _ (inv_pos.mpr hη) v
  have ew' : incl D u x (proj D u x w) = w := congrArg _ (retract D u x v)
  have er (z) : R (incl T u x z) = test b g i x z := congrArg (test b g i x) (retract T u x z)
  rw [map_smul,map_smul,map_smul,map_smul,map_smul,map_smul,ew',sub_self,norm_zero,add_zero,
    ContinuousLinearMap.sub_apply,eq,eq',map_sub,er,norm_smul,norm_smul,
    mul_left_comm δ,← dist_eq_norm] at H
  exact (lt_of_mul_lt_mul_left H cv.le).le


theorem beforeAverage [LocallyCompactSpace U] (hρ : ρ.IsSubordinate T.B.patch)
    (p : Seam a b) (flat : Flat p) (hd : U.dim ≠ 0) {K : Set U}
    (hK : p.K ⊆ interior K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ σ : D.Symb T, SmoothBoundary σ ∧
      (∀ x ξ, ∀ c : ℝ, 0 < c → σ x (c • ξ) = σ x ξ) ∧
      (∀ x ∉ K, ∀ ξ η, σ x ξ = σ x η) ∧
      ∀ x ξ, ξ ≠ 0 → σ x ξ ∈ Allowed ρ b δ x (p.s 1 x ξ) :=
  approximateConvex p flat hd hK (fun x ξ => Allowed ρ b δ x (p.s 1 x ξ))
    (fun _ _ _ => allowed_sum ρ) (fun u => tolerance ρ hρ p u hδ)

end Control

namespace Orbit
open Control LocalApprox Excision
abbrev Raw (U : Manifold) := Module.Dual ℝ (Model U)

def backward (I : ModelWithCorners ℝ L H) [ContMDiffSMul I U.model ∞ G U]
    (g : G) (x : U) : Model U ≃ₗ[ℝ] Model U :=
  LinearEquiv.ofBijective (mfderiv U.model U.model (backMap I g).f x).toLinearMap
    ((backMap I g).regular x)

variable [IsTopologicalGroup G] [LieGroup I ∞ G]

lemma backward_mul (I : ModelWithCorners ℝ L H) [ContMDiffSMul I U.model ∞ G U]
    (g h : G) (x : U) (v : Model U) :
    backward I (g*h) x v = backward I h (g⁻¹ • x) (backward I g x v) := by
  let i := backMap (M := U) I g
  let j := backMap (M := U) I h
  have e : (backMap (M := U) I (g*h)).f = j.f ∘ i.f := by
    funext z
    change (g*h)⁻¹ • z = h⁻¹ • g⁻¹ • z
    rw [mul_inv_rev,mul_smul]
  have eq := congrArg (fun f : U → U => (mfderiv U.model U.model f x v : Model U)) e
  exact eq.trans (congrArg (fun l : Tangent U x →L[ℝ] Tangent U ((j.f ∘ i.f) x) => l v)
    (mfderiv_comp x ((j.smooth _).mdifferentiableAt (by simp))
      ((i.smooth _).mdifferentiableAt (by simp))))

lemma push_mul (I : ModelWithCorners ℝ L H) [ContMDiffSMul I U.model ∞ G U]
    (g h : G) (x : U) (ξ : Cotangent U x) :
    (push (backMap I (g*h)) x ξ : Raw U) =
      push (backMap I h) (g⁻¹ • x) (push (backMap I g) x ξ) := by
  ext v
  change ξ ((backward I (g*h) x).symm v) =
    ξ ((backward I g x).symm ((backward I h (g⁻¹ • x)).symm v))
  apply congrArg ξ
  apply (backward I (g*h) x).injective
  erw [LinearEquiv.apply_symm_apply,backward_mul,LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]

lemma push_nonzero (I : ModelWithCorners ℝ L H) [ContMDiffSMul I U.model ∞ G U]
    (g : G) (x : U) {ξ : Cotangent U x} (hn : ξ ≠ 0) :
    push (backMap I g) x ξ ≠ 0 := by
  intro h
  apply hn
  ext v
  obtain ⟨w,rfl⟩ := (backward I g x).symm.surjective v
  exact LinearMap.congr_fun h w

lemma orbit_mul (σ : D.Symb T) (g h : G) (x : U) (ξ : Cotangent U x) :
    symbolOrbit a b (symbolOrbit a b σ h) g x ξ = symbolOrbit a b σ (g*h) x ξ := by
  classical
  apply LinearMap.ext
  intro v
  let η : Raw U := push (backMap I (g*h)) x ξ
  let s : ∀ z, D.fiber z := fun z => if e : (g*h)⁻¹ • x = z then
    moveFiber D e (inverseAct a (g*h) x v) else 0
  have e : s ((g*h)⁻¹ • x) = inverseAct a (g*h) x v := by simp [s,moveFiber]
  have ev : inverseAct a g x v = a.act h (g⁻¹ • x) (s _) := by
    apply (show Function.Injective (a.act g x) from
      (show Function.LeftInverse (inverseAct a g x) (a.act g x) from inverseAct_act a g x).injective)
    rw [act_inverseAct]
    exact ((a.mul s g h x).trans ((congrArg (a.act (g*h) x) e).trans
      (act_inverseAct a (g*h) x v))).symm
  change b.act g x (b.act h (g⁻¹ • x) (σ _ (push (backMap I h) (g⁻¹ • x)
    (push (backMap I g) x ξ)) (inverseAct a h _ (inverseAct a g x v)))) =
    b.act (g*h) x (σ _ η (inverseAct a (g*h) x v))
  rw [ev,inverseAct_act,← e]
  have eh := push_mul I g h x ξ
  change η = _ at eh
  erw [← eh]
  exact b.mul (fun y => σ y η (s y)) g h x


lemma inverse_backward (I : ModelWithCorners ℝ L H) [ContMDiffSMul I U.model ∞ G U]
    (g : G) (x : U) (v : Model U) :
    (backward I g x).symm v = mfderiv U.model U.model (fun y : U => g • y) (g⁻¹ • x) v := by
  let j := fun y : U => g • y
  have hj : ContMDiff U.model U.model ∞ j :=
    (contMDiff_smul (G := G) (I := I) (I' := U.model)).comp
      (contMDiff_const.prodMk contMDiff_id)
  let i := backMap (M := U) I g
  have e : j ∘ i.f = id := by
    funext y
    exact smul_inv_smul g y
  have h (w : Tangent U x) :
      mfderiv U.model U.model j (i.f x) (mfderiv U.model U.model i.f x w) = w := by
    have eq := congrArg (fun f : U → U => (mfderiv U.model U.model f x w : Model U)) e
    change mfderiv U.model U.model (j ∘ i.f) x w = mfderiv U.model U.model id x w at eq
    rw [mfderiv_comp x ((hj _).mdifferentiableAt (by simp))
      ((i.smooth _).mdifferentiableAt (by simp)),mfderiv_id] at eq
    exact eq
  have hh := h ((backward I g x).symm v)
  erw [show mfderiv U.model U.model i.f x ((backward I g x).symm v) = v from
    (backward I g x).apply_symm_apply v] at hh
  exact hh.symm

def movedFrame (I : ModelWithCorners ℝ L H) [ContMDiffSMul I U.model ∞ G U]
    (w : U) (j : Fin U.dim) (p : G × U) : TangentBundle U.model U :=
  ⟨p.2,(backward I p.1 p.2).symm (chartBasis w (p.1⁻¹ • p.2) j)⟩

lemma movedSmooth (w : U) (j : Fin U.dim) (g : G) (x : U)
    (hw : g⁻¹ • x ∈ chartDomain w) :
    ContMDiffAt (I.prod U.model) (U.model.prod 𝓘(ℝ,Model U)) ∞
      (movedFrame (G := G) I w j) (g,x) := by
  let f := fun z : G × U => z.1 • z.2
  have h : ContMDiff (I.prod U.model) U.model ∞ f := contMDiff_smul
  have hy : ContMDiff (I.prod U.model) U.model ∞ (fun z : G × U => z.1⁻¹ • z.2) :=
    h.comp (((contMDiff_inv I ∞).comp contMDiff_fst).prodMk contMDiff_snd)
  have hb := ((SymbolRules.chartFrame w j).contMDiffAt
    ((isOpen_extChartAt_source w).mem_nhds hw)).comp (g,x) (hy (g,x))
  have hz : ContMDiff I (I.prod 𝓘(ℝ,L)) ∞ (fun k : G => (⟨k,0⟩ : TangentBundle I G)) :=
    Bundle.contMDiff_zeroSection ℝ (TangentSpace I : G → Type)
  have ht := (hz.contMDiffAt.comp (g,x) contMDiffAt_fst).prodMk hb
  have hprod := (contMDiff_equivTangentBundleProd_symm (I := I) (I' := U.model)
    (M := G) (M' := U) (n := ∞)).contMDiffAt.comp (g,x) ht
  apply ((h.contMDiff_tangentMap (m := ∞) (by simp)).contMDiffAt.comp (g,x)
    hprod).congr_of_eventuallyEq
  apply Filter.Eventually.of_forall
  rintro ⟨k,y⟩
  let z := k⁻¹ • y
  let v := chartBasis w z j
  have d : (mfderiv U.model U.model (fun t : U => k • t) z v : Model U) =
      mfderiv (I.prod U.model) U.model f (k,z) (0,v) := by
    change mfderiv U.model U.model (f ∘ fun t => (k,t)) z v = _
    erw [mfderiv_comp z ((h _).mdifferentiableAt (by simp))
      ((mdifferentiableAt_const (c := k)).prodMk mdifferentiableAt_id),mfderiv_prod_right]
    rfl
  change (⟨y,(backward I k y).symm v⟩ : TangentBundle U.model U) =
    ⟨k • z,mfderiv (I.prod U.model) U.model f (k,z) (0,v)⟩
  exact congrArg₂ (fun (u : U) (v : Model U) => (⟨u,v⟩ : TangentBundle U.model U))
    (smul_inv_smul k y).symm ((inverse_backward I k y v).trans d)


def pullRay (I : ModelWithCorners ℝ L H) [ContMDiffSMul I U.model ∞ G U]
    (u w : U) (p : G × U × Ray U) : Ray U :=
  fun j => push (backMap I p.1) p.2.1 (cov u p.2.1 p.2.2)
    (chartBasis w (p.1⁻¹ • p.2.1) j)

lemma pullSmooth (u w : U) (z : G × U × Ray U)
    (hu : z.2.1 ∈ chartDomain u) (hw : z.1⁻¹ • z.2.1 ∈ chartDomain w) :
    ContMDiffAt (I.prod (U.model.prod 𝓘(ℝ,Ray U))) 𝓘(ℝ,Ray U) ∞
      (pullRay (G := G) I u w) z := by
  let e := trivializationAt (Model U) (TangentSpace U.model) u
  apply contMDiffAt_pi_module_iff.mpr
  intro j
  have mem : movedFrame I w j (z.1,z.2.1) ∈ e.source := by
    apply e.mem_source.mpr
    unfold e
    rw [TangentBundle.trivializationAt_baseSet]
    rwa [chartDomain,extChartAt_source] at hu
  have h := ((e.contMDiffAt_iff mem).mp (movedSmooth (I := I) w j z.1 z.2.1 hw)).2
  let A := fun t : G × U × Ray U => (e (movedFrame I w j (t.1,t.2.1))).2
  have hA : ContMDiffAt (I.prod (U.model.prod 𝓘(ℝ,Ray U))) 𝓘(ℝ,Ray U) ∞ A z :=
    h.comp z (f := fun t : G × U × Ray U => (t.1,t.2.1)) (contMDiffAt_fst.prodMk (contMDiffAt_fst.comp z contMDiffAt_snd))
  have hh : ContMDiffAt (I.prod (U.model.prod 𝓘(ℝ,Ray U))) 𝓘(ℝ,ℝ) ∞
      (fun t : G × U × Ray U => ∑ l, A t l * t.2.2 l) z := by
    apply ContMDiffAt.sum
    intro l _
    exact (contMDiffAt_pi_module_iff.mp hA l).mul
      (contMDiffAt_pi_module_iff.mp (contMDiffAt_snd.comp z contMDiffAt_snd) l)
  apply hh.congr_of_eventuallyEq
  filter_upwards [(show Continuous (fun t : G × U × Ray U => t.2.1)
    from continuous_snd.fst).continuousAt ((isOpen_extChartAt_source u).mem_nhds hu)] with t ht
  exact cov_eval u _ ht t.2.2 (movedFrame I w j (t.1,t.2.1)).2


def actMatrix (a : SummandAction (G := G) I D) (u w : U) (p : G × U) :
    V D.B.rank →L[ℝ] V D.B.rank :=
  ((incl D u p.2).comp ((a.act p.1 p.2).comp (proj D w _))).toContinuousLinearMap.restrictScalars ℝ

lemma smoothAct (a : SummandAction (G := G) I D) (u w : U) (g : G) (x : U)
    (hu : x ∈ D.B.patch u) (hw : g⁻¹ • x ∈ D.B.patch w) :
    ContMDiffAt (I.prod U.model) 𝓘(ℝ,V D.B.rank →L[ℝ] V D.B.rank) ∞
      (actMatrix a u w) (g,x) :=
  smoothMatrix (fun v => a.regular u w v g x hu hw)

lemma smoothMatrixAt {σ : D.Symb T} (hs : SmoothBoundary σ)
    (u : U) (x : U) (v : Ray U) (hx : x ∈ operatorPatch D.B T.B u)
    (hn : cov u x v ≠ 0) :
    ContMDiffAt (U.model.prod 𝓘(ℝ,Ray U)) 𝓘(ℝ,V D.B.rank →L[ℝ] V T.B.rank) ∞
      (fun z : U × Ray U => (BoundaryField.coordinates σ u z.1 z.2).toContinuousLinearMap.restrictScalars ℝ)
      (x,v) := by
  apply smoothMatrix
  intro d
  apply contMDiffAt_pi_module_iff.mpr
  intro j
  apply (hs u d j).contMDiffAt
  simp only [cov_nonzero_iff] at hn ⊢
  exact (((chartOpen D T u).preimage continuous_fst).inter
    (isOpen_ne_fun continuous_snd continuous_const)).mem_nhds ⟨hx,hn⟩

lemma orbitSmooth (a : SummandAction (G := G) I D) (b : SummandAction (G := G) I T)
    {σ : D.Symb T} (hs : SmoothBoundary σ) (u : U) (v : V D.B.rank)
    (z : G × U × Ray U) (hu : z.2.1 ∈ operatorPatch D.B T.B u)
    (hn : cov u z.2.1 z.2.2 ≠ 0) :
    ContMDiffAt (I.prod (U.model.prod 𝓘(ℝ,Ray U))) 𝓘(ℝ,V T.B.rank) ∞
      (fun t : G × U × Ray U =>
        BoundaryField.coordinates (symbolOrbit a b σ t.1) u t.2.1 t.2.2 v) z := by
  let Z := G × U × Ray U
  let Y (t : Z) := t.1⁻¹ • t.2.1
  let w := Y z
  let J := I.prod (U.model.prod 𝓘(ℝ,Ray U))
  have hw : w ∈ operatorPatch D.B T.B w :=
    ⟨⟨mem_extChartAt_source w,D.B.covers w⟩,T.B.covers w⟩
  have cg : ContMDiffAt J I ∞ (fun t : Z => t.1⁻¹) z :=
    (contMDiff_inv I ∞).contMDiffAt.comp z contMDiffAt_fst
  have cx : ContMDiffAt J U.model ∞ (fun t : Z => t.2.1) z :=
    contMDiffAt_fst.comp z contMDiffAt_snd
  have cy : ContMDiffAt J U.model ∞ Y z :=
    (contMDiff_smul (I := I) (I' := U.model) (n := ∞) (G := G)).contMDiffAt.comp z (cg.prodMk cx)
  have h₁ := (a.regular w u v z.1⁻¹ w hw.1.2 (by simpa [w,Y] using hu.1.2)).comp z
    (cg.prodMk cy)
  have hη := pullSmooth (I := I) u w z hu.1.1 hw.1.1
  have hne : cov w w (pullRay I u w z) ≠ 0 := by
    unfold pullRay
    erw [cov_coords]
    exact push_nonzero I _ _ hn
  have h₂ := ((smoothMatrixAt hs w w _ hw hne).comp z (cy.prodMk hη)).clm_apply h₁
  have h₃ := ((smoothAct b u w z.1 z.2.1 hu.2 hw.2).comp z
    (contMDiffAt_fst.prodMk cx)).clm_apply h₂
  apply h₃.congr_of_eventuallyEq
  apply Filter.Eventually.of_forall
  intro t
  let ξ := cov u t.2.1 t.2.2
  let d := fun x => proj D u x v
  let A := a.act t.1⁻¹ (Y t) (d _)
  change incl T u t.2.1 (b.act t.1 t.2.1
    (σ _ (push (backMap I t.1) t.2.1 ξ) (inverseAct a t.1 t.2.1 (d t.2.1)))) =
    incl T u t.2.1 (b.act t.1 t.2.1 (proj T w (Y t) (incl T w (Y t)
      (σ _ (cov w (Y t) (pullRay I u w t)) (proj D w (Y t) (incl D w (Y t) A))))))
  rw [inverseAct_section,retract,retract]
  unfold pullRay
  erw [cov_coords]

  rfl

open MeasureTheory
variable [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsFiniteMeasure μ]

lemma integralSmooth [BoundarylessManifold U.model U] {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : G → U × Ray U → F)
    {W : Set (U × Ray U)} (ho : IsOpen W)
    (hs : ∀ g z, z ∈ W → ContMDiffAt (I.prod (U.model.prod 𝓘(ℝ,Ray U))) 𝓘(ℝ,F) ∞
      (fun t : G × U × Ray U => f t.1 t.2) (g,z)) :
    ContMDiffOn (U.model.prod 𝓘(ℝ,Ray U)) 𝓘(ℝ,F) ∞ (fun z => ∫ g, f g z ∂μ) W := by
  intro z hz
  let e := extChartAt U.model z.1
  let A := fun t : U × Ray U => (e t.1,t.2)
  let B := fun t : Model U × Ray U => (e.symm t.1,t.2)
  let V := {t : Model U × Ray U | t.1 ∈ interior e.target}
  have vo : IsOpen V := isOpen_interior.preimage continuous_fst
  have cB : ContMDiffOn 𝓘(ℝ,Model U × Ray U) (U.model.prod 𝓘(ℝ,Ray U)) ∞ B V := by
    intro t ht
    have h := (contMDiffOn_extChartAt_symm (I := U.model) (n := ∞) z.1).contMDiffAt
      (mem_interior_iff_mem_nhds.mp (show t.1 ∈ interior e.target from ht))
    exact ((h.comp t contDiffAt_fst.contMDiffAt).prodMk
      contDiffAt_snd.contMDiffAt).contMDiffWithinAt
  let S := V ∩ B ⁻¹' W
  have so : IsOpen S := cB.continuousOn.isOpen_inter_preimage vo ho
  have mem : A z ∈ S :=
    ⟨U.model.isInteriorPoint_iff.mp BoundarylessManifold.isInteriorPoint,by
      change (e.symm (e z.1),z.2) ∈ W
      rw [e.left_inv (mem_extChartAt_source z.1)]
      exact hz⟩
  have hh : LocalAverage.Smooth I S (fun g t => f g (B t)) := by
    intro g t ht
    exact (hs g (B t) ht.2).comp (g,t) (contMDiffAt_fst.prodMk
      ((cB.contMDiffAt (vo.mem_nhds ht.1)).comp _ contMDiffAt_snd))
  have cA : ContMDiffAt (U.model.prod 𝓘(ℝ,Ray U)) 𝓘(ℝ,Model U × Ray U) ∞ A z :=
    (contMDiffAt_extChartAt.comp z contMDiffAt_fst).prodMk_space contMDiffAt_snd
  apply ContMDiffAt.contMDiffWithinAt
  apply (((hh.integral (μ := μ) so).contDiffAt (so.mem_nhds mem)).contMDiffAt.comp z
    cA).congr_of_eventuallyEq
  filter_upwards [(show Continuous (fun t : U × Ray U => t.1) from continuous_fst).continuousAt
    (extChartAt_source_mem_nhds (I := U.model) z.1)] with t ht
  change _ = ∫ g, f g (e.symm (e t.1),t.2) ∂μ
  rw [e.left_inv ht]

def encoded (a : SummandAction (G := G) I D) (b : SummandAction (G := G) I T)
    (σ : D.Symb T) (x : U) (ξ : Cotangent U x) (g : G) : Mat D T :=
  ((incl T x x).comp ((symbolOrbit a b σ g x ξ).comp (proj D x x))).toContinuousLinearMap

lemma encoded_cont (a : SummandAction (G := G) I D) (b : SummandAction (G := G) I T)
    {σ : D.Symb T} (hs : SmoothBoundary σ) (x : U) (ξ : Cotangent U x) (hn : ξ ≠ 0) :
    Continuous (encoded a b σ x ξ) := by
  apply continuous_clm_apply.mpr
  intro v
  let η := fun j => ξ (chartBasis x x j)
  have h : cov x x η ≠ 0 := by rw [show cov x x η = ξ from cov_coords x x ξ]; exact hn
  apply continuous_iff_continuousAt.mpr
  intro g
  have c := (orbitSmooth a b hs x v (g,x,η)
    ⟨⟨mem_extChartAt_source x,D.B.covers x⟩,T.B.covers x⟩ h).continuousAt.comp
      (x := g) (f := fun k : G => (k,x,η)) (by fun_prop)
  apply c.congr_of_eventuallyEq
  apply Filter.Eventually.of_forall
  intro k
  change _ = incl T x x (symbolOrbit a b σ k x (cov x x η) (proj D x x v))
  rw [show cov x x η = ξ from cov_coords x x ξ]
  rfl

def average (a : SummandAction (G := G) I D) (b : SummandAction (G := G) I T)
    (σ : D.Symb T) : D.Symb T := fun x ξ =>
  (proj T x x).comp ((∫ g, encoded a b σ x ξ g ∂μ).toLinearMap.comp (incl D x x))

lemma average_eval (a : SummandAction (G := G) I D) (b : SummandAction (G := G) I T)
    {σ : D.Symb T} (hs : SmoothBoundary σ) (x : U) (ξ : Cotangent U x) (hn : ξ ≠ 0)
    (v : D.fiber x) {n : ℕ} (F : T.fiber x →ₗ[ℂ] V n) :
    F (average μ a b σ x ξ v) = ∫ g, F (symbolOrbit a b σ g x ξ v) ∂μ := by
  let L : Mat D T →ₗ[ℂ] V n := {
    toFun A := F (proj T x x (A (incl D x x v)))
    map_add' := by intro A B; simp
    map_smul' := by intro c A; simp }
  have hi := (encoded_cont a b hs x ξ hn).integrable_of_hasCompactSupport
    (μ := μ) (.of_compactSpace _)
  change L.toContinuousLinearMap (∫ g, encoded a b σ x ξ g ∂μ) = _
  rw [← L.toContinuousLinearMap.integral_comp_comm hi]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro g
  change F (proj T x x (incl T x x (symbolOrbit a b σ g x ξ
    (proj D x x (incl D x x v))))) = _
  rw [retract,retract]


lemma smoothAverage [BoundarylessManifold U.model U]
    (a : SummandAction (G := G) I D) (b : SummandAction (G := G) I T)
    {σ : D.Symb T} (hs : SmoothBoundary σ) : SmoothBoundary (average μ a b σ) := by
  intro u v j
  let W := {z : U × Ray U | z.1 ∈ operatorPatch D.B T.B u ∧ cov u z.1 z.2 ≠ 0}
  have ho : IsOpen W := by
    simp only [W,cov_nonzero_iff]
    exact ((chartOpen D T u).preimage continuous_fst).inter
      (isOpen_ne_fun continuous_snd continuous_const)
  let f := fun (g : G) (z : U × Ray U) =>
    BoundaryField.coordinates (symbolOrbit a b σ g) u z.1 z.2 v
  have h := integralSmooth (I := I) μ f ho (fun g z hz => orbitSmooth a b hs u v (g,z) hz.1 hz.2)
  apply (contMDiffOn_pi_module_iff.mp h j).congr
  intro z hz
  exact congrFun (average_eval μ a b hs z.1 _ hz.2 (proj D u z.1 v) (incl T u z.1)) j

lemma averageInvariant [SecondCountableTopology G] [Measure.IsMulLeftInvariant μ]
    (a : SummandAction (G := G) I D) (b : SummandAction (G := G) I T)
    {σ : D.Symb T} (hs : SmoothBoundary σ) : InvariantSymbol a b (average μ a b σ) := by
  intro g x ξ hn
  apply LinearMap.ext
  intro v
  apply (show Function.LeftInverse (proj T x x) (incl T x x) from retract T x x).injective
  let y := g⁻¹ • x
  let η : Cotangent U y := push (backMap I g) x ξ
  let d := inverseAct a g x v
  let F := (incl T x x).comp (b.act g x)
  change F (average μ a b σ y η d) = _
  rw [average_eval μ a b hs y η (push_nonzero I g x hn),average_eval μ a b hs x ξ hn]
  let f := fun k => incl T x x (symbolOrbit a b σ k x ξ v)
  refine Eq.trans ?_ (integral_mul_left_eq_self (μ := μ) f g)
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro k
  exact congrArg (incl T x x) (LinearMap.congr_fun (orbit_mul (a := a) (b := b) σ g k x ξ) v)

lemma test_act (b : SummandAction (G := G) I T) (g h : G) (i x : U)
    (v : T.fiber (h⁻¹ • x)) :
    test b g i x (b.act h x v) = test b (h⁻¹*g) i (h⁻¹ • x) v := by
  classical
  let s : ∀ y, T.fiber y := fun y => if e : h⁻¹ • x = y then moveFiber T e v else 0
  have e : s (h⁻¹ • x) = v := by simp [s,moveFiber]
  rw [← e]
  let t := fun y => b.act h y (s _)
  change incl T i _ (inverseAct b g x (t x)) =
    incl T i _ (inverseAct b (h⁻¹*g) (h⁻¹ • x) (s _))
  rw [inverseAct_section,inverseAct_section]
  change incl T i _ (b.act g⁻¹ _ (b.act h _ (s _))) = _
  rw [b.mul s g⁻¹ h]
  have e1 : (h⁻¹*g)⁻¹ = g⁻¹*h := by simp
  have e2 : (h⁻¹*g)⁻¹ • h⁻¹ • x = g⁻¹ • x := by rw [e1,mul_smul,smul_inv_smul]
  exact congrArg₂ (fun (k : G) (y : U) => incl T i y (b.act k y (s _))) e1.symm e2.symm

lemma averageAllowed [IsProbabilityMeasure μ]
    (ρ : SmoothPartitionOfUnity U U.model U univ)
    (p : Seam a b) {σ : D.Symb T} (hs : SmoothBoundary σ) {δ : ℝ}
    (h : ∀ x ξ, ξ ≠ 0 → σ x ξ ∈ Allowed ρ b δ x (p.s 1 x ξ))
    (x : U) (ξ : Cotangent U x) (hn : ξ ≠ 0) :
    average μ a b σ x ξ ∈ Allowed ρ b δ x (p.s 1 x ξ) := by
  intro g i hi v
  let F := test b g i x
  rw [average_eval μ a b hs x ξ hn]
  apply (convex_closedBall (F (p.s 1 x ξ v)) (δ * ‖F (p.s 1 x ξ v)‖)).integral_mem
    Metric.isClosed_closedBall
  · apply Filter.Eventually.of_forall
    intro k
    have he := p.boundaryInvariant k x ξ hn
    let y := k⁻¹ • x
    let η : Cotangent U y := push (backMap I k) x ξ
    let d := inverseAct a k x v
    have e : b.act k x (p.s 1 y η d) = p.s 1 x ξ v := LinearMap.congr_fun he v
    have hk : (k⁻¹*g)⁻¹ • y ∈ tsupport (ρ i) := by
      simpa only [y,mul_inv_rev,inv_inv,mul_smul,smul_inv_smul]
    change dist (test b g i x (b.act k x (σ y η d))) (test b g i x (p.s 1 x ξ v)) ≤
      δ * ‖test b g i x (p.s 1 x ξ v)‖
    rw [← e,test_act,test_act]
    exact h y η (push_nonzero I k x hn) _ _ hk d
  · have c := (F.comp (proj T x x)).toContinuousLinearMap.continuous.comp
      ((encoded_cont a b hs x ξ hn).clm_apply (continuous_const (y := incl D x x v)))
    apply Continuous.integrable_of_hasCompactSupport _ (.of_compactSpace _)
    apply c.congr
    intro k
    change F (proj T x x (incl T x x (symbolOrbit a b σ k x ξ (proj D x x (incl D x x v))))) = _
    rw [retract,retract]


lemma averageRays (a : SummandAction (G := G) I D) (b : SummandAction (G := G) I T)
    {σ : D.Symb T} (hr : ∀ x ξ, ∀ c : ℝ, 0 < c → σ x (c • ξ) = σ x ξ)
    (x : U) (ξ : Cotangent U x) (c : ℝ) (hc : 0 < c) :
    average μ a b σ x (c • ξ) = average μ a b σ x ξ := by
  have e (g : G) : push (backMap I g) x (c • ξ) = c • push (backMap I g) x ξ := by
    ext; rfl
  simp only [average,encoded,symbolOrbit,e,hr _ _ c hc]

lemma averageExterior (a : SummandAction (G := G) I D) (b : SummandAction (G := G) I T)
    {K : Set U} (st : ∀ g : G, ∀ x ∈ K, g • x ∈ K)
    {σ : D.Symb T} (he : ∀ x ∉ K, ∀ ξ η, σ x ξ = σ x η)
    (x : U) (hx : x ∉ K) (ξ η : Cotangent U x) :
    average μ a b σ x ξ = average μ a b σ x η := by
  have e : encoded a b σ x ξ = encoded a b σ x η := by
    funext g
    have hn : (backMap I g).f x ∉ K := fun h => hx (by
      change g⁻¹ • x ∈ K at h
      simpa using st g _ h)
    unfold encoded symbolOrbit
    rw [he _ hn (push (backMap I g) x ξ) (push (backMap I g) x η)]
  simp only [average,e]

end Orbit
open Control Orbit MeasureTheory
variable [CompactSpace G] [IsTopologicalGroup G] [LieGroup I ∞ G] [SecondCountableTopology G]

lemma controlledApproximation [BoundarylessManifold U.model U] [LocallyCompactSpace U]
    (ρ : SmoothPartitionOfUnity U U.model U univ) (hρ : ρ.IsSubordinate T.B.patch)
    (p : Seam a b) (flat : Flat p) (hd : U.dim ≠ 0) {K : Set U}
    (hK : IsCompact K) (st : ∀ g : G, ∀ x ∈ K, g • x ∈ K)
    (sub : p.K ⊆ interior K) {δ : ℝ} (hδ : 0 < δ) (hl : δ < 1) :
    ∃ q : Seam a b, Path p q ∧ Flat q ∧ SmoothBoundary (q.s 1) ∧
      ∀ x ξ, ξ ≠ 0 → q.s 1 x ξ ∈ Allowed ρ b δ x (p.s 1 x ξ) := by
  obtain ⟨σ,hs,hr,he,ha⟩ := beforeAverage ρ hρ p flat hd sub hδ
  letI : MeasurableSpace G := borel G
  letI : BorelSpace G := ⟨rfl⟩
  let C : TopologicalSpace.PositiveCompacts G := ⟨⟨univ,isCompact_univ⟩,by simp⟩
  let μ := Measure.haarMeasure C
  letI : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self (K₀ := C)⟩
  have bound := averageAllowed μ ρ p hs ha
  obtain ⟨q,hq,hf,hb,eq⟩ := flatReplacement p flat hd hK st (sub.trans interior_subset)
    (average μ a b σ) (smoothAverage μ a b hs) (averageInvariant μ a b hs)
    (fun x ξ _ => averageRays μ a b hr x ξ)
    (fun x hx ξ η _ _ => averageExterior μ a b st he x hx ξ η)
    (fun t ht x ξ hn => Control.segment ρ (p.boundaryInvertible x ξ hn) hl (bound x ξ hn) t ht)
  refine ⟨q,hq,hf,hb,?_⟩
  intro x ξ hn
  rw [eq x ξ hn]
  exact bound x ξ hn

theorem smoothApprox : SmoothingSpec.smoothApprox := by
  intro L H G _ _ _ _ _ _ I U _ _ D T a b _ _ _ _ cut p M _ _ i hm _
  by_cases hd : U.dim = 0
  · exact ⟨p,Path.refl p,smoothFlatZeroDim hd p⟩
  letI : CompactSpace M := hm.1
  letI : LocallyCompactSpace U := i.embedding.locallyCompactSpace
  letI : BoundarylessManifold U.model U := openBoundary i hm (fun h => i.smoothInverse h)
  obtain ⟨q,hq,hf,_⟩ := p.flatten cut isOpen_univ (subset_univ _)
    (fun _ _ _ => trivial)
  obtain ⟨χ,K,_,_,_,h1,hK,_,st,h0⟩ :=
    cut (G := G) I U.model q.K univ q.compact isOpen_univ (subset_univ _) (fun _ _ _ => trivial)
  have sub : q.K ⊆ interior K := by
    apply h1.trans (interior_mono _)
    intro x hx
    by_contra h
    exact zero_ne_one ((h0 x h).symm.trans hx)
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate U.model isClosed_univ
    T.B.patch T.B.opened (fun x _ => mem_iUnion.mpr ⟨x,T.B.covers x⟩)
  obtain ⟨r,hr,hfr,hbr,_⟩ := controlledApproximation ρ hρ q hf hd hK st sub
    (δ := 1/2) (by norm_num) (by norm_num)
  obtain ⟨s,hs,hss,_⟩ := r.cutoffInverse cut hfr hbr
  exact ⟨s,hq.trans (hr.trans hs),hss⟩

theorem closedApprox : SmoothingSpec.closedApprox := closedApprox_of_smoothApprox smoothApprox

open LocalApprox Metric BoundaryField
abbrev Times := Icc (0:ℝ) 1

lemma jointMatrix (f : ℝ → Seam a b) (hf : ContinuousBoundary (fun t => (f t).s 1))
    (t : Times) (u y : U) (hy : y ∈ operatorPatch D.B T.B u)
    (ξ : E U.dim) (hn : ξ ≠ 0) :
    ContinuousAt (fun z : (Times × U) × E U.dim =>
      localMatrix (f z.1.1) u z.1.2 z.2) ((t,y),ξ) := by
  apply continuousAt_clm_apply.mpr
  intro v
  let L := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin U.dim => ℝ)
  let k := fun z : (Times × U) × E U.dim => (z.1.1.val,z.1.2,L z.2)
  have ck : Continuous k := by unfold k; fun_prop
  have h := (hf u v).comp ck.continuousOn
    (s := (univ ×ˢ operatorPatch D.B T.B u) ×ˢ {η | η ≠ 0})
    (fun z hz => ⟨z.1.1.property,hz.1.2,cov_ne _ _ hz.2⟩)
  exact h.continuousAt (((isOpen_univ.prod (chartOpen D T u)).prod isOpen_ne).mem_nhds
    ⟨⟨trivial,hy⟩,hn⟩)

lemma scaleMatrix (p : Seam a b) (u y : U) (ξ : E U.dim) (hn : ξ ≠ 0)
    (c : ℝ) (hc : 0 < c) : localMatrix p u y (c • ξ) = localMatrix p u y ξ := by
  have e : (fun l => (c • ξ) l) = c • (fun l => ξ l) := rfl
  simp only [localMatrix,BoundaryField.coordinates,e,cov_scale,extendSym,
    p.rays y 1 _ ⟨by simp,Or.inl rfl,Or.inr (cov_ne _ _ hn)⟩ c hc]

lemma variation [CompactSpace U] (ρ : SmoothPartitionOfUnity U U.model U univ)
    (hρ : ρ.IsSubordinate T.B.patch) (f : ℝ → Seam a b)
    (hf : ContinuousBoundary (fun t => (f t).s 1)) (t : ℝ) (ht : t ∈ Times) :
    ∀ᶠ r in nhdsWithin t Times, ∀ x ξ, ξ ≠ 0 →
      (f r).s 1 x ξ ∈ Allowed ρ b (1/8) x ((f t).s 1 x ξ) := by
  let s : Times := ⟨t,ht⟩
  rw [← show Filter.map Subtype.val (nhds s) = nhdsWithin t Times from map_nhds_subtype_val s,
    Filter.eventually_map]
  suffices h : ∀ᶠ r in nhds s, ∀ x ∈ (univ : Set U), ∀ ξ, ξ ≠ 0 →
      (f r.val).s 1 x ξ ∈ Allowed ρ b (1/8) x ((f t).s 1 x ξ) from
    h.mono fun _ hr x => hr x trivial
  apply isCompact_univ.eventually_forall_of_forall_eventually
  intro u _
  obtain ⟨ε,he,hw⟩ := tolerance ρ hρ (f t) u (δ := 1/8) (by norm_num)
  have hy : u ∈ operatorPatch D.B T.B u :=
    ⟨⟨mem_extChartAt_source u,D.B.covers u⟩,T.B.covers u⟩
  have h : ∀ᶠ z in nhds (s,u), ∀ ξ ∈ sphere (0 : E U.dim) 1,
      dist (localMatrix (f z.1.val) u z.2 ξ) (localMatrix (f t) u z.2 ξ) < ε := by
    apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
    intro ξ hξ
    have hn := norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp hξ).trans_ne one_ne_zero)
    have c := jointMatrix f hf s u u hy ξ hn
    have d := jointMatrix (fun _ => f t) (by
      intro i v
      exact (hf i v).comp (show Continuous (fun z : ℝ × U × (Fin U.dim → ℝ) =>
        (t,z.2)) by fun_prop).continuousOn (fun z hz => ⟨ht,hz.2⟩)) s u u hy ξ hn
    exact (c.dist d).eventually (gt_mem_nhds (show dist (localMatrix (f t) u u ξ)
      (localMatrix (f t) u u ξ) < ε by rwa [dist_self]))
  filter_upwards [h, (continuous_snd.tendsto (s,u)).eventually hw] with z hz hz'
  intro ξ hn
  let η := chartRay u z.2 ξ
  have hη : η ≠ 0 := chartRay_ne _ _ hn
  have hc := inv_pos.mpr (norm_pos_iff.mpr hη)
  have e := hz (‖η‖⁻¹ • η) (mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul,Real.norm_of_nonneg hc.le,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hη)]))
  rw [scaleMatrix _ _ _ η hη _ hc,scaleMatrix _ _ _ η hη _ hc] at e
  have H := hz' ξ hn _ e
  convert H using 1
  apply LinearMap.ext
  intro v
  change _ = proj T u z.2 (localMatrix (f z.1.val) u z.2 η (incl D u z.2 v))
  have E' := localMatrix_ray (f z.1.val) u z.2 ξ hn 1 zero_lt_one v
  rw [one_smul] at E'
  unfold η
  rw [E',retract]

lemma changeCenter (ρ : SmoothPartitionOfUnity U U.model U univ)
    {x : U} {P Q R : D.fiber x →ₗ[ℂ] T.fiber x}
    (hq : Q ∈ Allowed ρ b (1/8) x P) (hr : R ∈ Allowed ρ b (1/8) x P) :
    Q ∈ Allowed ρ b (1/2) x R := by
  intro g i hi v
  let F := test b g i x
  have h1 := hq g i hi v
  have h2 := hr g i hi v
  have h3 := dist_triangle_right (F (Q v)) (F (R v)) (F (P v))
  have h4 := norm_sub_norm_le (F (P v)) (F (R v))
  rw [← dist_eq_norm,dist_comm] at h4
  unfold F at *
  linarith [norm_nonneg (test b g i x (P v))]

attribute [local instance] symbReal

theorem smoothHomotopy : SmoothingSpec.smoothHomotopy := by
  intro L H G _ _ _ _ _ _ I U _ _ D T a b _ _ _ _ cut p q hu hp hq h
  by_cases hd : U.dim = 0
  · exact smoothHomotopyZeroDim hd hp q
  letI : CompactSpace U := hu.1
  letI : BoundarylessManifold U.model U :=
    ModelWithCorners.Boundaryless.of_boundary_eq_empty hu.2
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate U.model isClosed_univ
    T.B.patch T.B.opened (fun x _ => mem_iUnion.mpr ⟨x,T.B.covers x⟩)
  obtain ⟨K,_,_,_,_,f,cf,_,ef⟩ := h
  have edge (W : Set U) (x : U) (ξ : Cotangent U x) (hn : ξ ≠ 0) : Edge W x 1 ξ :=
    ⟨by simp,Or.inl rfl,Or.inr hn⟩
  have hf : ContinuousBoundary (fun t => (f t).s 1) := by
    intro u v
    apply (cf u v).comp (show Continuous (fun z : ℝ × U × (Fin U.dim → ℝ) =>
      (z.1,z.2.1,(1:ℝ),z.2.2)) by fun_prop).continuousOn
    exact fun z hz => ⟨hz.1,hz.2.1,edge _ _ _ hz.2.2⟩
  let A := fun t : ℝ => {σ : D.Symb T |
    (∀ x ξ, ξ ≠ 0 → σ x ξ ∈ Allowed ρ b (1/2) x ((f t).s 1 x ξ)) ∧
    (t = 0 → σ = p.s 1) ∧ (t = 1 → σ = q.s 1)}
  have hc : ∀ t ∈ Times, Convex ℝ (A t) := by
    intro t _ σ hσ τ hτ c d c0 d0 cd
    refine ⟨?_,fun e => ?_,fun e => ?_⟩
    · intro x ξ hn g i hi v
      let F := test b g i x
      let w := F ((f t).s 1 x ξ v)
      have H := convex_closedBall w (1/2 * ‖w‖)
        (x := F (σ x ξ v)) (y := F (τ x ξ v))
        (hσ.1 x ξ hn g i hi v) (hτ.1 x ξ hn g i hi v) c0 d0 cd
      change dist (F (((c : ℂ) • σ x ξ + (d : ℂ) • τ x ξ) v)) w ≤ _
      simp only [LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul]
      simp only [Complex.coe_smul]
      exact H
    · rw [hσ.2.1 e,hτ.2.1 e,← add_smul,cd,one_smul]
    · rw [hσ.2.2 e,hτ.2.2 e,← add_smul,cd,one_smul]
  have sample (t : ℝ) : ∃ r : Seam a b, Psi.HomogeneousSymbol 0 (extendSym (r.s 1)) ∧
      (∀ x ξ, ξ ≠ 0 → r.s 1 x ξ ∈ Allowed ρ b (1/8) x ((f t).s 1 x ξ)) ∧
      (t = 0 → r.s 1 = p.s 1) ∧ (t = 1 → r.s 1 = q.s 1) := by
    by_cases h0 : t = 0
    · subst t
      refine ⟨p,hp,?_,fun _ => rfl,by simp⟩
      intro x ξ hn g i hi v
      rw [(ef x 1 ξ (edge K x ξ hn)).1,dist_self]
      positivity
    by_cases h1 : t = 1
    · subst t
      refine ⟨q,hq,?_,by simp,fun _ => rfl⟩
      intro x ξ hn g i hi v
      rw [(ef x 1 ξ (edge K x ξ hn)).2,dist_self]
      positivity
    obtain ⟨w,_,ek,es⟩ := (f t).enlarge isCompact_univ (fun _ _ _ => trivial) (subset_univ _)
    have hw : Flat w := fun x hx => False.elim (hx (by rw [ek]; trivial))
    obtain ⟨r,_,_,hr,ha⟩ := controlledApproximation ρ hρ w hw hd isCompact_univ
      (fun _ _ _ => trivial) (by simp) (δ := 1/8) (by norm_num) (by norm_num)
    rw [es] at ha
    exact ⟨r,r.homogeneous hu hr,ha,fun e => (h0 e).elim,fun e => (h1 e).elim⟩
  have hl : ∀ t ∈ Times, ∃ r : Seam a b, Psi.HomogeneousSymbol 0 (extendSym (r.s 1)) ∧
      ∀ᶠ z in nhdsWithin t Times, r.s 1 ∈ A z := by
    intro t ht
    obtain ⟨r,hr,ha,h0,h1⟩ := sample t
    refine ⟨r,hr,?_⟩
    have avoid (c : ℝ) : ∀ᶠ z in nhdsWithin t Times, z = c → t = c := by
      by_cases e : t = c
      · exact Filter.Eventually.of_forall fun _ _ => e
      have hne : ∀ᶠ z in nhds t, z ≠ c := isOpen_ne.mem_nhds e
      exact (hne.filter_mono nhdsWithin_le_nhds).mono fun _ hn he => (hn he).elim
    filter_upwards [variation ρ hρ f hf t ht,avoid 0,avoid 1] with z hz z0 z1
    exact ⟨fun x ξ hn => changeCenter ρ (ha x ξ hn) (hz x ξ hn),h0 ∘ z0,h1 ∘ z1⟩
  obtain ⟨σ,hs,hi,ha⟩ := smoothSelection hu A hc hl
  exact ⟨σ,hs,hi,fun t ht x ξ hn => Control.bijective ρ ((f t).boundaryInvertible x ξ hn)
    (by norm_num : (1:ℝ)/2 < 1) ((ha t ht).1 x ξ hn),
    (ha 0 (by simp)).2.1 rfl,(ha 1 (by simp)).2.2 rfl⟩

end IndexGeometry.GEO12.Equivariant.Relative
