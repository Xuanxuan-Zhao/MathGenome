import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.LocalTriple
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.EquivariantQuantization
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.EquivariantSmoothTransfer
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.EquivariantSeamSmoothing
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.EquivariantClosedSeamIndex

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

open MeasureTheory
variable [CompactSpace G] [IsTopologicalGroup G] [LieGroup I ∞ G] [SecondCountableTopology G]
    {d : PositiveDensity U} {ν : Sobolev.DensityMeasure d}
    (X : InvariantSpace ν a) (Y : InvariantSpace ν b)
    {p : Seam a b}

/-- One equivariant quantization together with its regular realization. -/
structure Lift (p : Seam a b) where
  P : D.Op T
  A : HilbOp X Y
  principal : Principal 0 P (p.s 1)
  realizes : Realizes X Y P A
  model : RegularModel (X := D.sections) (Y := T.sections) G P A
  src : model.src = X.rep
  dst : model.dst = Y.rep
  left : model.A = X.unitary.u
  right : model.B = Y.unitary.u

lemma liftExists
    (strong : strongAverageSpec) (path : pathInvariantSpec) (compact : compactInvariantSpec)
    (hu : Closed U) (hp : Psi.HomogeneousSymbol 0 (extendSym (p.s 1))) :
    Nonempty (Lift X Y p) := by
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let C : TopologicalSpace.PositiveCompacts G := ⟨⟨univ,isCompact_univ⟩,by simp⟩
  let μ := Measure.haarMeasure C
  have : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self (K₀ := C)⟩
  obtain ⟨⟨A,P,hP,hA⟩,avg,_⟩ := averageQuantization strong path compact I μ hu X Y _ p.boundaryInvariant hp
  obtain ⟨_,⟨_,_,Q,hQ,_,he,_⟩,_⟩ := avg P A hP hA
  obtain ⟨B,R,hB,hs,ht,hl,hr,_⟩ := regularRealization hu X Y hQ p.boundaryInvertible he
  refine ⟨Q,X.transport Y B,hQ,?_,R,hs,ht,hl,hr⟩
  intro s
  change Y.unitary.e (B (X.unitary.e.symm (X.unitary.e (X.inc s)))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply,hB]
  rfl

namespace Lift
variable {X Y} (l : Lift X Y p)

def value := index l.model.A l.model.B l.A l.model.fred l.model.inter

omit [CompactSpace G] [IsTopologicalGroup G] [LieGroup I ∞ G] [SecondCountableTopology G] in
lemma inter : Intertwines X.unitary.u Y.unitary.u l.A :=
  l.left ▸ l.right ▸ l.model.inter

lemma compare (ci : compactInvariantSpec)
    (hu : Closed U) (A : HilbOp X Y) (ha : Quantization X Y (p.s 1) A)
    (e : Intertwines X.unitary.u Y.unitary.u A) :
    ∃ f : IsFredholm A, index X.unitary.u Y.unitary.u A f e = l.value := by
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let C : TopologicalSpace.PositiveCompacts G := ⟨⟨univ,isCompact_univ⟩,by simp⟩
  let μ := Measure.haarMeasure C
  have : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self (K₀ := C)⟩
  have hc := compactDifference I μ hu X Y ha (B := l.A) ⟨l.P,l.principal,l.realizes⟩
  have he : Intertwines X.unitary.u Y.unitary.u (A-l.A) := by
    intro g v
    simp only [sub_apply,e g v,l.inter g v,map_sub]
  have aux := ci G _ _ X.unitary.u Y.unitary.u l.A (A-l.A) l.model.fred l.inter he
    ((ExpandedFA.Compactness.compact_iff_isCompactOperator _).mpr hc)
  rw [show l.A + (A-l.A) = A by abel] at aux
  obtain ⟨f,_,eq⟩ := aux
  refine ⟨f,eq.trans ?_⟩
  unfold value index
  rw [l.left,l.right]

omit [CompactSpace G] [IsTopologicalGroup G] [LieGroup I ∞ G] [SecondCountableTopology G] in
lemma sameOperator
    {d' : PositiveDensity U} {ν' : Sobolev.DensityMeasure d'}
    {X' : InvariantSpace ν' a} {Y' : InvariantSpace ν' b} (m : Lift X' Y' p)
    (eq : l.P = m.P) : l.value = m.value := by
  apply smoothTransferUnbundled l.model m.model LinearMap.id LinearMap.id LinearMap.id LinearMap.id
  · intro x; simp [eq]
  · intro x; simp [eq]
  · intro g x; simp [l.src,m.src]
    exact Subtype.ext (Subtype.ext (funext fun z => (X.translates g x z).trans (X'.translates g x z).symm))
  · intro g y; simp [l.dst,m.dst]
    exact Subtype.ext (Subtype.ext (funext fun z => (Y.translates g y z).trans (Y'.translates g y z).symm))
  · exact fun _ _ => rfl
  · intro y; simp
  · exact fun _ _ => rfl
  · intro y; simp

lemma computes
    (ci : compactInvariantSpec)
    (hu : Closed U) : Computes p l.value := by
  intro d' ν' X' Y'
  have eqv (g : G) (s : D.sections) : l.P (X'.rep g s) = Y'.rep g (l.P s) := by
    have ex : X'.rep g s = X.rep g s := Subtype.ext (Subtype.ext (funext fun x =>
      (X'.translates g s x).trans (X.translates g s x).symm))
    have ey : Y'.rep g (l.P s) = Y.rep g (l.P s) := Subtype.ext (Subtype.ext (funext fun x =>
      (Y'.translates g _ x).trans (Y.translates g _ x).symm))
    rw [ex,ey,← l.src,← l.dst]
    exact l.model.commutes _ _
  obtain ⟨B,R,hB,hs,ht,hl,hr,_⟩ := regularRealization hu X' Y' l.principal p.boundaryInvertible eqv
  have h : Realizes X' Y' l.P (X'.transport Y' B) := by
    intro s
    change Y'.unitary.e (B (X'.unitary.e.symm (X'.unitary.e (X'.inc s)))) = _
    rw [ContinuousLinearEquiv.symm_apply_apply,hB]
    rfl
  let m : Lift X' Y' p := ⟨l.P,_,l.principal,h,R,hs,ht,hl,hr⟩
  refine ⟨⟨m.A,⟨m.P,m.principal,m.realizes⟩,m.inter⟩,?_⟩
  rw [l.sameOperator m rfl]
  exact m.compare ci hu

lemma homotopy (strong : strongAverageSpec)
    (path : pathInvariantSpec) (ci : compactInvariantSpec) (hu : Closed U)
    {q : Seam a b} (m : Lift X Y q) (σ : ℝ → D.Symb T)
    (smooth : Psi.SmoothPath 0 (fun t => extendSym (σ t)))
    (inv : ∀ t ∈ Icc (0:ℝ) 1, InvariantSymbol a b (σ t))
    (iso : ∀ t ∈ Icc (0:ℝ) 1, SymbolInvertible (σ t))
    (h₀ : σ 0 = p.s 1) (h₁ : σ 1 = q.s 1) : l.value = m.value := by
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let C : TopologicalSpace.PositiveCompacts G := ⟨⟨univ,isCompact_univ⟩,by simp⟩
  let μ := Measure.haarMeasure C
  have : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self (K₀ := C)⟩
  obtain ⟨_,_,_,_,_,_,same⟩ := averageHomotopy strong path ci I μ hu X Y σ smooth inv
  obtain ⟨_,_,e⟩ := same iso 0 (by simp) 1 (by simp) l.A m.A
    (h₀.symm ▸ (show Quantization X Y (p.s 1) l.A from ⟨_,l.principal,l.realizes⟩))
    (h₁.symm ▸ (show Quantization X Y (q.s 1) m.A from ⟨_,m.principal,m.realizes⟩))
    l.inter m.inter
  unfold value index
  rw [l.left,l.right,m.left,m.right]
  exact e

end Lift

section Local
set_option backward.isDefEq.respectTransparency false
omit [CompactSpace G] [IsTopologicalGroup G] [LieGroup I ∞ G] [SecondCountableTopology G]

/-- The inverse multiplier may be cut off in the core. Its values there
play no role, provided it still acts pointwise. -/
structure LocalForm (P : D.Op T) where
  K : Set U
  mul : D.Op T
  rem : D.Op T
  inv : T.Op D
  decomp : ∀ u, P u = mul u - rem u
  support : SupportedIn rem K
  localMul : ∀ u x, u.val.val x = 0 → (mul u).val.val x = 0
  localInv : ∀ v x, v.val.val x = 0 → (inv v).val.val x = 0
  left : ∀ x ∉ K, ∀ u, (inv (mul u)).val.val x = u.val.val x
  right : ∀ x ∉ K, ∀ v, (mul (inv v)).val.val x = v.val.val x

namespace LocalForm
variable {P : D.Op T} (α : LocalForm P)

lemma off {S : Psi.Summand U} {v : S.sections} {x : U}
    (h : x ∉ sectionSupport v.val) : v.val.val x = 0 :=
  by_contra fun hn => h (subset_closure hn)

lemma ker (u : D.sections) (hu : P u = 0) (hs : Disjoint (sectionSupport u.val) α.K) :
    u = 0 := by
  rw [α.decomp,(α.support u).2 hs,sub_zero (α.mul u)] at hu
  apply Subtype.ext
  apply Subtype.ext
  funext x
  by_cases hx : x ∈ α.K
  · exact off (v := u) (fun h => disjoint_left.mp hs h hx)
  rw [← α.left x hx u,hu,map_zero]

lemma range (v : T.sections) (hs : Disjoint (sectionSupport v.val) α.K) :
    v ∈ LinearMap.range P := by
  have h : sectionSupport (α.inv v).val ⊆ sectionSupport v.val :=
    closure_mono (fun x hx hz => hx (α.localInv v x hz))
  refine ⟨α.inv v,?_⟩
  rw [α.decomp,(α.support _).2 (hs.mono_left h),sub_zero (α.mul (α.inv v))]
  apply Subtype.ext
  apply Subtype.ext
  funext x
  by_cases hx : x ∈ α.K
  · have hv := off (v := v) (x := x) (fun h => disjoint_left.mp hs h hx)
    -- The exterior identity does not prescribe multiplication on the core.
    rw [hv]
    exact α.localMul _ _ (α.localInv _ _ hv)
  exact α.right _ hx v

variable {N : Manifold} {S R : Psi.Summand N} {Q : S.Op R} (β : LocalForm Q)

structure Agreement (F : D.sections →ₗ[ℂ] S.sections) (B : S.sections →ₗ[ℂ] D.sections)
    (C : T.sections →ₗ[ℂ] R.sections) (E : R.sections →ₗ[ℂ] T.sections) : Prop where
  src : ∀ u, Disjoint (sectionSupport (u - B (F u)).val) α.K
  dst : ∀ v, Disjoint (sectionSupport (v - E (C v)).val) α.K
  localDst : ∀ (v : T.sections) x, v.val.val x = 0 → (v - E (C v)).val.val x = 0
  mult : ∀ u, β.mul (F u) = C (α.mul u)

variable {F : D.sections →ₗ[ℂ] S.sections} {B : S.sections →ₗ[ℂ] D.sections}
    {C : T.sections →ₗ[ℂ] R.sections} {E : R.sections →ₗ[ℂ] T.sections}

lemma exterior (h : Agreement α β F B C E) (f : ∀ u, Q (F u) = C (P u))
    (r : ∀ v, P (B v) = E (Q v)) :
    (∀ u, P u = 0 → B (F u) = u) ∧ ∀ v, v - E (C v) ∈ LinearMap.range P := by
  refine ⟨?_,fun v => α.range _ (h.dst v)⟩
  intro u hu
  symm
  apply sub_eq_zero.mp
  apply α.ker _ _ (h.src u)
  rw [map_sub P u (B (F u)),r,f,hu,map_zero C,map_zero E,sub_zero (0 : T.sections)]

lemma chain (h : Agreement α β F B C E) (k : Agreement β α B F E C)
    (carry : ∀ v, β.rem v = C (α.rem (B v))) :
    (∀ u, Q (F u) = C (P u)) ∧ ∀ v, P (B v) = E (Q v) := by
  constructor
  · intro u
    have eq := (α.support _).2 (h.src u)
    rw [map_sub α.rem u (B (F u)),sub_eq_zero] at eq
    rw [β.decomp,α.decomp,h.mult,carry,← eq,map_sub C (α.mul u) (α.rem u)]
  · intro v
    have eq : E (C (α.rem (B v))) = α.rem (B v) := by
      symm
      apply sub_eq_zero.mp
      apply Subtype.ext
      apply Subtype.ext
      funext x
      by_cases hx : x ∈ α.K
      · exact off (v := α.rem (B v) - E (C (α.rem (B v)))) (fun hx' =>
          disjoint_left.mp (h.dst _) hx' hx)
      have hz := off (v := α.rem (B v)) (x := x) (fun h => hx ((α.support (B v)).1 h))
      -- Need the composite to act pointwise off the common patch as well.
      exact h.localDst _ _ hz
    rw [α.decomp,β.decomp,k.mult,carry,map_sub E (β.mul v) (C (α.rem (B v))),eq]

end LocalForm

variable {N : Manifold} [MulAction G N] [ContMDiffSMul I N.model ∞ G N]
    {S R : Psi.Summand N} {c : SummandAction (G := G) I S} {e : SummandAction (G := G) I R}
    {δ : PositiveDensity N} {νN : Sobolev.DensityMeasure δ}
    {Z : InvariantSpace νN c} {V : InvariantSpace νN e} {q : Seam c e}

theorem compareLocal {X : InvariantSpace ν a} {Y : InvariantSpace ν b}
    (l : Lift X Y p) (m : Lift Z V q) (α : LocalForm l.P) (β : LocalForm m.P)
    {F : D.sections →ₗ[ℂ] S.sections} {B : S.sections →ₗ[ℂ] D.sections}
    {C : T.sections →ₗ[ℂ] R.sections} {E : R.sections →ₗ[ℂ] T.sections}
    (h : LocalForm.Agreement α β F B C E) (k : LocalForm.Agreement β α B F E C)
    (carry : ∀ v, β.rem v = C (α.rem (B v)))
    (ef : ∀ g x, F (X.rep g x) = Z.rep g (F x))
    (ec : ∀ g y, C (Y.rep g y) = V.rep g (C y)) : l.value = m.value := by
  obtain ⟨f,r⟩ := α.chain β h k carry
  obtain ⟨u,v⟩ := α.exterior β h f r
  obtain ⟨w,z⟩ := β.exterior α k r f
  apply smoothTransferUnbundled l.model m.model F C B E f r _ _ u v w z
  · rw [l.src,m.src]; exact ef
  · rw [l.dst,m.dst]; exact ec

omit [ContMDiffSMul I U.model ∞ G U] [ContMDiffSMul I N.model ∞ G N] in
/-- Equivariance of a cutoff move along a common chart. The fiber
condition is tested on fields before applying the scalar cutoff. -/
lemma moveEquivariant {W : Manifold} [MulAction G W]
    (i : D01_02.Inclusion W U) (j : D01_02.Inclusion W N)
    (hj : ∀ (g : G) x, j.f (g • x) = g • j.f x)
    (A : ∀ x, D.fiber (i.f x) →ₗ[ℂ] S.fiber (j.f x))
    (χ : W → ℂ) (inv : ∀ (g : G) x, χ (g • x) = χ x)
    (eqv : ∀ (g : G) x, χ x ≠ 0 → ∀ (s : ∀ y, D.fiber y) (t : ∀ y, S.fiber y),
      t (j.f (g⁻¹ • x)) = A _ (s _) →
      A x (a.act g (i.f x) (s _)) = c.act g (j.f x) (t _))
    (F : D.sections →ₗ[ℂ] S.sections)
    (atImage : ∀ s x, S.project _ ((F s).val.val (j.f x)) =
      χ x • A x (D.project _ (s.val.val (i.f x))))
    (off : ∀ s y, y ∉ range j.f → S.project _ ((F s).val.val y) = 0)
    (X : InvariantSpace ν a) (Z : InvariantSpace νN c) :
    ∀ g s, F (X.rep g s) = Z.rep g (F s) := by
  classical
  have proj {M : Manifold} {B : Psi.Summand M} (s : B.sections) (x : M) :
      (B.project x (s.val.val x)).val = s.val.val x := by
    change B.p x (s.val.val x) = _
    rw [← B.point]
    exact congrArg (fun w : B.B.sections => w.val x) (sub_eq_zero.mp s.property)
  intro g s
  apply Subtype.ext
  apply Subtype.ext
  funext y
  rw [← proj (F _) y,Z.translates]
  apply congrArg Subtype.val
  by_cases hy : y ∈ range j.f
  · obtain ⟨x,rfl⟩ := hy
    rw [atImage]
    let u := fun z => D.project z (s.val.val z)
    have h : D.project (i.f x) ((X.rep g s).val.val (i.f x)) =
        a.act g (i.f x) (u _) := Subtype.ext ((proj _ _).trans (X.translates g s _))
    rw [h]
    let v := fun z => S.project z ((F s).val.val z)
    let t : ∀ z, S.fiber z := Function.update 0 (j.f (g⁻¹ • x)) (A _ (u _))
    have ht : t (j.f (g⁻¹ • x)) = A _ (u _) := Function.update_self _ _ _
    have hv : v (g⁻¹ • j.f x) = χ x • t (g⁻¹ • j.f x) := by
      rw [← hj,ht]
      exact (atImage s _).trans (by rw [inv])
    change χ x • A x _ = c.act g (j.f x) (v _)
    rw [hv,map_smul]
    by_cases hx : χ x = 0
    · rw [hx,zero_smul,zero_smul]
    rw [eqv g x hx u t ht]
  · have hn : g⁻¹ • y ∉ range j.f := by
      rintro ⟨x,hx⟩
      exact hy ⟨g • x,by rw [hj,hx,smul_inv_smul]⟩
    rw [off _ _ hy,off _ _ hn,map_zero]
end Local


/-- Localize the *difference* before averaging. This ensures that averaging
cannot enlarge the two-sided support beyond the invariant compact buffer. -/
theorem supportedDifference (cut : cutoffSpec)
    (strong : strongAverageSpec) (path : pathInvariantSpec) (ci : compactInvariantSpec)
    (hu : Closed U) (p : Seam a b) (m : ∀ x, D.fiber x →ₗ[ℂ] T.fiber x)
    (hm : InvariantSymbol a b (fun x _ => m x))
    (hd : Psi.HomogeneousSymbol 0 (extendSym (fun x ξ => m x - p.s 1 x ξ)))
    (outside : ∀ x ∉ p.K, ∀ ξ, ξ ≠ 0 → p.s 1 x ξ = m x)
    {W : Set U} (hw : IsOpen W) (hs : p.K ⊆ W) (hi : ∀ g : G, ∀ x ∈ W, g • x ∈ W) :
    ∃ (K : Set U) (R : D.Op T), IsCompact K ∧ p.K ⊆ interior K ∧ K ⊆ W ∧
      (∀ g : G, ∀ x ∈ K, g • x ∈ K) ∧
      Principal 0 R (fun x ξ => m x - p.s 1 x ξ) ∧ SupportedIn R K ∧
      ∀ g s, R (X.rep g s) = Y.rep g (R s) := by
  let := hu.1
  have : BoundarylessManifold U.model U :=
    ModelWithCorners.Boundaryless.of_boundary_eq_empty hu.2
  obtain ⟨χ,K,hχ,_,_,h1,hK,sub,stable,h0⟩ := cut I U.model p.K W p.compact hw hs hi
  have inc : p.K ⊆ interior K := by
    apply h1.trans (interior_mono _)
    intro x hx
    by_contra hn
    exact zero_ne_one ((h0 x hn).symm.trans hx)
  let f : U → ℂ := fun x => χ x
  have cf : ScalarOn U univ f := (Complex.ofRealCLM.contMDiff.comp hχ).contMDiffOn
  have sf : tsupport f ⊆ K :=
    closure_minimal (fun x hx => by
      by_contra h
      exact hx (show (χ x : ℂ) = 0 by rw [h0 _ h]; simp)) hK.isClosed
  let σ : D.Symb T := fun x ξ => m x - p.s 1 x ξ
  have inv : InvariantSymbol a b σ := by
    intro g x ξ hx
    have h := hm g x ξ hx
    have h' := p.boundaryInvariant g x ξ hx
    unfold symbolOrbit at *
    refine Eq.trans ?_ (congrArg₂ (· - ·) h h')
    ext v : 1
    exact map_sub (b.act g x) (m _ (inverseAct a g x v))
      (p.s 1 _ (Excision.push (backMap I g) x ξ) (inverseAct a g x v))
  have fixf (x : U) (ξ : Cotangent U x) (hn : ξ ≠ 0) (h : σ x ξ ≠ 0) : f x = 1 := by
    have hx : x ∈ p.K := by
      by_contra he
      exact h (sub_eq_zero.mpr (outside x he ξ hn).symm)
    have hx' : χ x = 1 := show x ∈ {z | χ z = 1} from interior_subset (h1 hx)
    simp [f,hx']
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let C : TopologicalSpace.PositiveCompacts G := ⟨⟨univ,isCompact_univ⟩,by simp⟩
  let μ := Measure.haarMeasure C
  have : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self (K₀ := C)⟩
  obtain ⟨P,_,_,_,_,sP,_,_,R,hR,_,eR,sR⟩ :=
    (averageQuantization strong path ci I μ hu X Y σ inv hd).2.2 K hK stable f cf sf fixf
  exact ⟨K,R,hK,inc,sub,stable,hR,sR K hK stable sP,eR⟩

end IndexGeometry.GEO12.Equivariant.Relative
noncomputable section
namespace IndexGeometry.GEO12.Equivariant.Relative
open ExpandedFA.Fredholm Psi.Summand Set D01_02 Localized
open scoped _root_.Manifold ContDiff
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
variable {L H G : Type} [NormedAddCommGroup L] [NormedSpace ℝ L]
  [TopologicalSpace H] [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {I : ModelWithCorners ℝ L H} {U M N : Manifold}
  {D T : Psi.Summand M} {S R : Psi.Summand N}

lemma subtractPrincipal (hm : Closed M) {P A : D.Op T} {σ : D.Symb T}
    {m : ∀ x, D.fiber x →ₗ[ℂ] T.fiber x}
    (hp : Principal 0 P (fun x _ => m x))
    (ha : Principal 0 A (fun x ξ => m x - σ x ξ)) :
    Principal 0 (Excision.opSub P A) σ := by
  change Psi.PrincipalSymbol 0 (extendOp P - extendOp A) (extendSym σ)
  apply LocalTriple.principalSub hm hp ha
  intro x ξ _
  apply LinearMap.ext
  intro v
  exact congrArg (fun z : T.fiber x => z.val)
    (sub_sub_cancel (m x (D.project x v)) (σ x ξ (D.project x v))).symm

variable [MulAction G M] [ContMDiffSMul I M.model ∞ G M]
    {a : SummandAction (G := G) I D} {b : SummandAction (G := G) I T}
    {δ : PositiveDensity M} {ν : Sobolev.DensityMeasure δ}
    (X : InvariantSpace ν a) (Y : InvariantSpace ν b)

lemma liftSpecified (hm : Closed M) {p : Seam a b} {P : D.Op T}
    (hp : Principal 0 P (p.s 1)) (he : ∀ g s, P (X.rep g s) = Y.rep g (P s)) :
    ∃ l : Lift X Y p, l.P = P := by
  obtain ⟨B,Z,hB,hs,ht,hl,hr,_⟩ := regularRealization hm X Y hp p.boundaryInvertible he
  exact ⟨⟨P,X.transport Y B,hp,(transportOperators X Y).2 B B |>.2.2 P hB,
    Z,hs,ht,hl,hr⟩,rfl⟩

variable {i : Inclusion U M} {j : Inclusion U N}

lemma moveLocal (C : Move i j T R) (E : Move j i R T)
    (v : T.sections) (x : M) (h : v.val.val x = 0) :
    (v - E.act (C.act v)).val.val x = 0 := by
  change v.val.val x - (E.act (C.act v)).val.val x = 0
  rw [← value_eq,← value_eq]
  have hv : value v x = 0 := Subtype.ext ((value_eq v x).trans h)
  by_cases hx : x ∈ Set.range i.f
  · obtain ⟨y,rfl⟩ := hx
    rw [E.atImage,C.atImage,hv,map_zero,map_zero,sub_self]
  rw [hv,E.off _ _ hx,sub_self]

lemma agreement {P : D.Op T} {Q : S.Op R}
    (α : LocalForm P) (β : LocalForm Q)
    {m : ∀ x, D.fiber x →ₗ[ℂ] T.fiber x} {n : ∀ x, S.fiber x →ₗ[ℂ] R.fiber x}
    (hm : ∀ s x, value (α.mul s) x = m x (value s x))
    (hn : ∀ s x, value (β.mul s) x = n x (value s x))
    (F : Move i j D S) (B : Move j i S D) (C : Move i j T R) (E : Move j i R T)
    (src : F.NearOn B α.K) (dst : C.NearOn E α.K)
    (matchMult : ∀ x v, n (j.f x) (F.fiber x v) = C.fiber x (m (i.f x) v)) :
    LocalForm.Agreement α β F.act B.act C.act E.act := by
  refine ⟨F.near B src,C.near E dst,moveLocal C E,?_⟩
  intro u
  apply Move.extVal
  intro y
  rw [hn]
  by_cases hy : y ∈ Set.range j.f
  · obtain ⟨x,rfl⟩ := hy
    rw [F.atImage,C.atImage,hm,matchMult]
  rw [F.off _ _ hy,C.off _ _ hy,map_zero]

variable [MulAction G U] [MulAction G N] [ContMDiffSMul I N.model ∞ G N]
    {c : SummandAction (G := G) I S} {e : SummandAction (G := G) I R}
    {δ' : PositiveDensity N} {ν' : Sobolev.DensityMeasure δ'}
    {Z : InvariantSpace ν' c} {V : InvariantSpace ν' e}
    {K W : Set U}

lemma invariantCut [CompactSpace G] [IsTopologicalGroup G] [LieGroup I ∞ G]
    [ContMDiffSMul I U.model ∞ G U] [LocallyCompactSpace U] [BoundarylessManifold U.model U]
    (cut : cutoffSpec) (hk : IsCompact K) (ho : IsOpen W)
    (sub : K ⊆ W) (inv : ∀ g : G, ∀ x ∈ W, g • x ∈ W) :
    ∃ χ : Move.Cut K W, ∀ (g : G) x, χ.f (g • x) = χ.f x := by
  obtain ⟨χ,C,hχ,_,he,h1,hC,hs,_,h0⟩ := cut I U.model K W hk ho sub inv
  refine ⟨⟨fun x => χ x,Complex.ofRealCLM.contMDiff.comp hχ,C,hC,hs,
    fun x hx => by simp [h0 x hx],h1.trans (interior_mono ?_)⟩,?_⟩
  · intro x hx
    exact show (χ x : ℂ) = 1 by rw [show χ x = 1 from hx]; simp
  · exact fun g x => congrArg Complex.ofReal (he g x)

def PatchEquivariant (a : SummandAction (G := G) I D) (c : SummandAction (G := G) I S)
    (A : Move.PatchIso i j D S W) : Prop :=
  ∀ (g : G) x, x ∈ W → ∀ (s : ∀ y, D.fiber y) (t : ∀ y, S.fiber y),
    t (j.f (g⁻¹ • x)) = A.f _ (s _) →
    A.f x (a.act g (i.f x) (s _)) = c.act g (j.f x) (t _)

omit [ContMDiffSMul I M.model ∞ G M] [ContMDiffSMul I N.model ∞ G N] in
lemma pushEquivariant (Z : InvariantSpace ν' c)
    (hj : ∀ (g : G) x, j.f (g • x) = g • j.f x)
    (A : Move.PatchIso i j D S W) (χ : Move.Cut K W) (ho : IsOpen W)
    (inv : ∀ (g : G) x, χ.f (g • x) = χ.f x) (eq : PatchEquivariant a c A) :
    ∀ g s, (A.push χ ho).act (X.rep g s) = Z.rep g ((A.push χ ho).act s) :=
  moveEquivariant i j hj A.f χ.f inv
    (fun g x hx => eq g x (χ.sub (by_contra fun h => hx (χ.vanishes x h))))
    (A.push χ ho).act (A.push χ ho).atImage (A.push χ ho).off X Z

theorem comparePatch
    {p : Seam a b} {q : Seam c e} (l : Lift X Y p) (r : Lift Z V q)
    (α : LocalForm l.P) (β : LocalForm r.P)
    {m : ∀ x, D.fiber x →ₗ[ℂ] T.fiber x} {n : ∀ x, S.fiber x →ₗ[ℂ] R.fiber x}
    (hm : ∀ s x, value (α.mul s) x = m x (value s x))
    (hn : ∀ s x, value (β.mul s) x = n x (value s x))
    (hj : ∀ (g : G) x, j.f (g • x) = g • j.f x)
    (A : Move.PatchIso i j D S W) (B : Move.PatchIso i j T R W)
    (ea : PatchEquivariant a c A) (eb : PatchEquivariant b e B)
    (eq : ∀ x ∈ W, ∀ v, n (j.f x) (A.f x v) = B.f x (m (i.f x) v))
    (χ : Move.Cut K W) (ho : IsOpen W) (inv : ∀ (g : G) x, χ.f (g • x) = χ.f x)
    (ha : α.K ⊆ i.f '' K) (hb : β.K ⊆ j.f '' K)
    (carry : ∀ v, β.rem v = (B.push χ ho).act (α.rem ((A.symm.push χ ho).act v))) :
    l.value = r.value := by
  have f := agreement α β hm hn _ _ _ _ (A.nearOn χ ho ha) (B.nearOn χ ho ha)
    (A.commute χ ho B m n eq)
  have g := agreement β α hn hm _ _ _ _ (A.symm.nearOn χ ho hb) (B.symm.nearOn χ ho hb)
    (A.commuteBack χ ho B m n eq)
  exact compareLocal l r α β f g carry (pushEquivariant X Z hj A χ ho inv ea)
    (pushEquivariant Y V hj B χ ho inv eb)

end IndexGeometry.GEO12.Equivariant.Relative

noncomputable section
namespace IndexGeometry.GEO12.Equivariant.Relative
open ExpandedFA.Fredholm Psi.Summand Set D01_02 Localized
open scoped _root_.Manifold ContDiff
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
variable {L H G : Type} [NormedAddCommGroup L] [NormedSpace ℝ L]
  [TopologicalSpace H] [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {I : ModelWithCorners ℝ L H} {M : Manifold}
  {D T : Psi.Summand M} [MulAction G M] [ContMDiffSMul I M.model ∞ G M]
  {a : SummandAction (G := G) I D} {b : SummandAction (G := G) I T}
  {δ : PositiveDensity M} {ν : Sobolev.DensityMeasure δ}
  (X : InvariantSpace ν a) (Y : InvariantSpace ν b)

include X Y in
lemma computesUnique {p : Seam a b} {k j : G → ℂ → ℤ}
    (hk : Computes p k) (hj : Computes p j) : k = j := by
  obtain ⟨⟨A,hA,e⟩,u⟩ := hk X Y
  obtain ⟨_,rfl⟩ := u A hA e
  exact ((hj X Y).2 A hA e).choose_spec

variable [CompactSpace G] [IsTopologicalGroup G] [LieGroup I ∞ G] [SecondCountableTopology G]

theorem closedIndex : ClosedSpec.closedIndex := by
  intro unit strong path ci L H G _ _ _ _ _ _ I M _ _ D T a b _ _ _ _ hm p hp
  obtain ⟨d,μ,spaces⟩ := commonDensity (G := G) unit hm I
  obtain ⟨Z⟩ := spaces D a
  obtain ⟨V⟩ := spaces T b
  obtain ⟨l⟩ := liftExists Z V strong path ci hm hp
  exact ⟨l.value,l.computes ci hm,fun _ h => computesUnique Z V h (l.computes ci hm)⟩

/-- A cut-off bundle map and cut-off inverse. Only their pointwise
composition outside the core is prescribed. -/
structure Multipliers (p : Seam a b) where
  m : ∀ x, D.fiber x →ₗ[ℂ] T.fiber x
  n : ∀ x, T.fiber x →ₗ[ℂ] D.fiber x
  P : D.Op T
  B : T.Op D
  mul : ∀ s x, value (P s) x = m x (value s x)
  inv : ∀ s x, value (B s) x = n x (value s x)
  left : ∀ x ∉ p.K, Function.LeftInverse (n x) (m x)
  right : ∀ x ∉ p.K, Function.LeftInverse (m x) (n x)
  outside : ∀ x ∉ p.K, ∀ ξ, ξ ≠ 0 → p.s 1 x ξ = m x
  invariant : InvariantSymbol a b (fun x _ => m x)
  equiv : ∀ g s, P (X.rep g s) = Y.rep g (P s)
  principal : Principal 0 P (fun x _ => m x)
  difference : Psi.HomogeneousSymbol 0 (extendSym (fun x ξ => m x - p.s 1 x ξ))

theorem localizedLift (cut : cutoffSpec) (strong : strongAverageSpec)
    (path : pathInvariantSpec) (ci : compactInvariantSpec)
    (hm : Closed M) (p : Seam a b) (d : Multipliers X Y p)
    {W : Set M} (hw : IsOpen W) (hs : p.K ⊆ W) (hi : ∀ g : G, ∀ x ∈ W, g • x ∈ W) :
    ∃ (l : Lift X Y p) (α : LocalForm l.P), Computes p l.value ∧
      IsCompact α.K ∧ p.K ⊆ interior α.K ∧ α.K ⊆ W ∧
      (∀ g : G, ∀ x ∈ α.K, g • x ∈ α.K) ∧ α.mul = d.P ∧
      Principal 0 α.rem (fun x ξ => d.m x - p.s 1 x ξ) ∧
      ∀ g s, α.rem (X.rep g s) = Y.rep g (α.rem s) := by
  obtain ⟨K,A,hK,inc,sub,inv,hA,sA,eA⟩ := supportedDifference X Y cut strong path ci
    hm p d.m d.invariant d.difference d.outside hw hs hi
  have hp := subtractPrincipal hm d.principal hA
  have eq (g : G) (s : D.sections) :
      Excision.opSub d.P A (X.rep g s) = Y.rep g (Excision.opSub d.P A s) := by
    change d.P _ - A _ = Y.rep g (d.P s - A s)
    rw [d.equiv,eA,map_sub (Y.rep g) (d.P s) (A s)]
  obtain ⟨l,hl⟩ := liftSpecified X Y hm hp eq
  have small : p.K ⊆ K := inc.trans interior_subset
  let α : LocalForm l.P := {
    K := K
    mul := d.P
    rem := A
    inv := d.B
    decomp := fun u => DFunLike.congr_fun hl u
    support := sA
    localMul := by
      intro u x hx
      rw [← value_eq,d.mul]
      have z : value u x = 0 := Subtype.ext ((value_eq u x).trans hx)
      rw [z,map_zero]; rfl
    localInv := by
      intro u x hx
      rw [← value_eq,d.inv]
      have z : value u x = 0 := Subtype.ext ((value_eq u x).trans hx)
      rw [z,map_zero]; rfl
    left := by
      intro x hx u
      rw [← value_eq,d.inv,d.mul,d.left _ (mt (@small x) hx) _,value_eq]
    right := by
      intro x hx u
      rw [← value_eq,d.mul,d.inv,d.right _ (mt (@small x) hx) _,value_eq] }
  exact ⟨l,α,l.computes ci hm,hK,inc,sub,inv,rfl,hA,eA⟩


omit [CompactSpace G] [IsTopologicalGroup G] [LieGroup I ∞ G] [SecondCountableTopology G] in
/-- Adding an identity operator on a common space of smooth sections
does not change the virtual representation. The two section equivalences
need only intertwine on the original summands. -/
theorem identityBlock {S R : Psi.Summand M}
    {c : SummandAction (G := G) I S} {e : SummandAction (G := G) I R}
    {δ' : PositiveDensity M} {ν' : Sobolev.DensityMeasure δ'}
    {Z : InvariantSpace ν' c} {V : InvariantSpace ν' e}
    {p : Seam a b} {q : Seam c e} (l : Lift X Y p) (r : Lift Z V q)
    {F : Type} [AddCommGroup F] [Module ℂ F]
    (u : (D.sections × F) ≃ₗ[ℂ] S.sections) (v : (T.sections × F) ≃ₗ[ℂ] R.sections)
    (actU : ∀ g x, u (X.rep g x,0) = Z.rep g (u (x,0)))
    (actV : ∀ g y, v (Y.rep g y,0) = V.rep g (v (y,0)))
    (block : ∀ x w, r.P (u (x,w)) = v (l.P x,w)) :
    l.value = r.value := by
  let A := u.toLinearMap.comp (LinearMap.inl ℂ D.sections F)
  let B := (LinearMap.fst ℂ D.sections F).comp u.symm.toLinearMap
  let C := v.toLinearMap.comp (LinearMap.inl ℂ T.sections F)
  let E := (LinearMap.fst ℂ T.sections F).comp v.symm.toLinearMap
  apply smoothTransferUnbundled l.model r.model A C B E
  · intro x; exact block x 0
  · intro x
    obtain ⟨⟨y,w⟩,rfl⟩ := u.surjective x
    change l.P (u.symm (u (y,w))).1 = (v.symm (r.P (u (y,w)))).1
    rw [block,u.symm_apply_apply,v.symm_apply_apply]
  · rw [l.src,r.src]
    exact actU
  · rw [l.dst,r.dst]
    exact actV
  · intro x _
    change (u.symm (u (x,0))).1 = x
    rw [u.symm_apply_apply]
  · intro y
    change y - (v.symm (v (y,0))).1 ∈ LinearMap.range l.P
    rw [v.symm_apply_apply,sub_self y]
    exact Submodule.zero_mem _
  · intro x hx
    obtain ⟨⟨y,w⟩,rfl⟩ := u.surjective x
    rw [block, map_eq_zero_iff v v.injective] at hx
    have hw : w = 0 := congrArg Prod.snd hx
    change u ((u.symm (u (y,w))).1,0) = u (y,w)
    rw [u.symm_apply_apply,hw]
  · intro z
    obtain ⟨⟨y,w⟩,rfl⟩ := v.surjective z
    refine ⟨u (0,w),?_⟩
    change r.P _ = v (y,w) - v ((v.symm (v (y,w))).1,0)
    rw [block,v.symm_apply_apply,← map_sub v (y,w) (y,0),map_zero l.P]
    simp only [Prod.mk_sub_mk,sub_self,sub_zero]

end IndexGeometry.GEO12.Equivariant.Relative
noncomputable section
namespace IndexGeometry.GEO12.Equivariant.Relative
open Psi.Summand Set D01_02 Localized Excision Excision.KernelTransfer
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
variable {U M N : Manifold} {i : Inclusion U M} {j : Inclusion U N}
    {D T : Psi.Summand M} {S R : Psi.Summand N} {K W : Set U}

private lemma rayNe (i : Inclusion U M) (x : U) {ξ : Cotangent U x} (h : ξ ≠ 0) :
    push i x ξ ≠ 0 := by
  intro eq
  apply h
  let f := LinearEquiv.ofBijective (mfderiv U.model M.model i.f x).toLinearMap (i.regular x)
  ext w
  change ξ w = 0
  have e : ξ (f.symm (f w)) = 0 := DFunLike.congr_fun eq (f w)
  rwa [f.symm_apply_apply] at e

lemma cutMatrix (A : Move.PatchIso i j D S W) (χ : Move.Cut K W) (ho : IsOpen W) :
    MatrixOn i j D.B S.B (ambient i j D S A.f χ.f) := by
  intro b c v k
  exact (Move.scaleRegular χ ho A.forward b c v k).mono inter_subset_right

/-- Transfer a supported remainder using only patch data. Away from the
patch the second symbol vanishes, including in the empty-chart case. -/
theorem transportRemainder (hm : Closed M) (hn : Closed N)
    (A : Move.PatchIso i j D S W) (B : Move.PatchIso i j T R W)
    (χ : Move.Cut K W) (ho : IsOpen W) (hk : IsCompact K)
    {P : D.Op T} {σ : D.Symb T} {τ : S.Symb R}
    (hp : Principal 0 P σ) (hs : SupportedIn P (i.f '' K))
    (outside : ∀ y ∉ j.f '' K, ∀ ξ, ξ ≠ 0 → τ y ξ = 0)
    (agree : ∀ x ∈ W, ∀ ξ, ξ ≠ 0 → ∀ v, τ (j.f x) (push j x ξ) (A.f x v) =
      B.f x (σ (i.f x) (push i x ξ) v))
    (zero : ∀ x ∉ K, ∀ ξ, ξ ≠ 0 → σ (i.f x) (push i x ξ) = 0)
    (witness : ∃ Q : S.Op R, ∃ η, Principal 0 Q η) :
    let Q := (B.push χ ho).act.comp (P.comp (A.symm.push χ ho).act)
    SupportedIn Q (j.f '' K) ∧ Principal 0 Q τ := by
  let d := A.symm.push χ ho
  let c := B.push χ ho
  have hd (s x) : value (d.act s) (i.f x) = χ.f x • A.g x (value s (j.f x)) := d.atImage s x
  have hc (s x) : value (c.act s) (j.f x) = χ.f x • B.f x (value s (i.f x)) := c.atImage s x
  have off (y : N) (hy : y ∉ range j.f) (ξ : Cotangent N y) (hξ : ξ ≠ 0) :
      extendSym τ y ξ = 0 := by
    apply LinearMap.ext
    intro v
    simp [extendSym,outside y (fun h => hy (image_subset_range j.f K h)) ξ hξ]
  constructor
  · have t := transferSupport (i := i) (j := j) (hk.image i.embedding.continuous)
      (image_subset_range _ _) P d.act c.act hs
      (preserves_zero (i := j) (j := i) (a := A.g) (χ := χ.f) d.act hd)
      (preserves_zero (i := i) (j := j) (a := B.f) (χ := χ.f) c.act hc)
      (fun s y hy => by rw [← value_eq,c.off s y hy]; rfl)
    rw [Set.preimage_image_eq _ i.embedding.injective] at t
    exact t
  unfold Principal
  by_cases hu : Nonempty U
  case neg =>
    obtain ⟨Q,_,hQ⟩ := witness
    have eq : extendOp (D := S) (T := R) (c.act.comp (P.comp d.act)) = extendOp Q - extendOp Q := by
      apply LinearMap.ext
      intro s
      have h := (hs (d.act (S.proj s))).2 (disjoint_left.mpr fun _ _ hx => hu ⟨hx.choose⟩)
      change (c.act (P (d.act (S.proj s)))).val = extendOp Q s - extendOp Q s
      rw [h,map_zero,sub_self]
      rfl
    rw [eq]
    apply LocalTriple.principalSub hn hQ hQ
    intro y ξ hξ
    rw [sub_self]
    exact off _ (fun h => hu ⟨h.choose⟩) _ hξ
  let := hu
  rw [extend_comp (S := D) (T := T) (V := S) (W := R)]
  refine changeBase hm hn i j (fun h => i.smoothInverse h) (fun h => j.smoothInverse h)
    _ _ hp _ _ (cutMatrix A.symm χ ho) (cutMatrix B χ ho) ?_ _ _
    (send_val d.act hd) (send_off d.act d.off) (send_val c.act hc) (send_off c.act c.off)
    _ ?_ off
  · refine ⟨χ.K,χ.compact,fun x hx => ?_⟩
    constructor <;> apply LinearMap.ext <;> intro v <;> simp [ambient,χ.vanishes x hx]
  · intro x ξ hξ v
    have proj {M : Manifold} {E : Psi.Summand M} {x : M} (v : E.fiber x) :
        E.project x v.val = v := Subtype.ext (sub_eq_zero.mp v.property)
    change (τ _ _ (S.project _ v)).val =
      (χ.f x • B.f x (T.project _ (σ _ _
        (D.project _ (χ.f x • A.g x (S.project _ v)).val)).val)).val
    rw [proj,proj]
    by_cases hx : x ∈ K
    · have one : χ.f x = 1 := show x ∈ {z | χ.f z = 1} from interior_subset (χ.one hx)
      have hw : x ∈ W := χ.sub (by_contra fun h => zero_ne_one ((χ.vanishes x h).symm.trans one))
      rw [one,one_smul,one_smul]
      have he := agree x hw ξ hξ (A.g x (S.project _ v))
      rw [A.fg x hw] at he
      exact congrArg Subtype.val he
    have hn : j.f x ∉ j.f '' K := fun ⟨z,hz,he⟩ => hx (j.embedding.injective he ▸ hz)
    have ne := rayNe j x hξ
    rw [outside _ hn _ ne,zero x hx _ hξ,LinearMap.zero_apply,LinearMap.zero_apply,map_zero,smul_zero]


open scoped _root_.Manifold ContDiff
variable {L H G : Type} [NormedAddCommGroup L] [NormedSpace ℝ L]
  [TopologicalSpace H] [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {I : ModelWithCorners ℝ L H} [MulAction G M] [MulAction G N] [MulAction G U]
  [ContMDiffSMul I M.model ∞ G M] [ContMDiffSMul I N.model ∞ G N]
  [ContMDiffSMul I U.model ∞ G U] [LocallyCompactSpace U] [BoundarylessManifold U.model U]
  {a : SummandAction (G := G) I D} {b : SummandAction (G := G) I T}
  {c : SummandAction (G := G) I S} {e : SummandAction (G := G) I R}
  {δ : PositiveDensity M} {ν : Sobolev.DensityMeasure δ}
  {δ' : PositiveDensity N} {ν' : Sobolev.DensityMeasure δ'}
  {X : InvariantSpace ν a} {Y : InvariantSpace ν b}
  {Z : InvariantSpace ν' c} {V : InvariantSpace ν' e}
  [CompactSpace G] [IsTopologicalGroup G] [LieGroup I ∞ G] [SecondCountableTopology G]

/-- Smooth patch comparison. No operator or transfer data is required.
The remainder is quantized on M, averaged there, then moved to N. -/
theorem smoothPatchIndex (cut : cutoffSpec) (strong : strongAverageSpec)
    (path : pathInvariantSpec) (ci : compactInvariantSpec)
    (hm : Closed M) (hn : Closed N) {p : Seam a b} {q : Seam c e}
    (d : Multipliers X Y p) (t : Multipliers Z V q)
    (hi : ∀ (g : G) x, i.f (g • x) = g • i.f x)
    (hj : ∀ (g : G) x, j.f (g • x) = g • j.f x)
    (ho : IsOpen W) (inv : ∀ g : G, ∀ x ∈ W, g • x ∈ W)
    (sub : p.K ⊆ i.f '' W) (core : q.K ⊆ j.f '' (i.f ⁻¹' p.K))
    (A : Move.PatchIso i j D S W) (B : Move.PatchIso i j T R W)
    (ea : PatchEquivariant a c A) (eb : PatchEquivariant b e B)
    (era : PatchEquivariant c a A.symm)
    (mult : ∀ x ∈ W, ∀ v, t.m (j.f x) (A.f x v) = B.f x (d.m (i.f x) v))
    (sym : ∀ x ∈ W, ∀ ξ, ξ ≠ 0 → ∀ v, q.s 1 (j.f x) (push j x ξ) (A.f x v) =
      B.f x (p.s 1 (i.f x) (push i x ξ) v)) :
    ∃ k, Computes p k ∧ Computes q k := by
  have st : ∀ g : G, ∀ x ∈ i.f '' W, g • x ∈ i.f '' W := by
    rintro g _ ⟨x,hx,rfl⟩
    exact ⟨g • x,inv _ _ hx,hi g x⟩
  obtain ⟨l,α,cl,hk,hp,hw,_,hmul,hrem,erem⟩ :=
    localizedLift X Y cut strong path ci hm p d (i.embedding.isOpenMap W ho) sub st
  let L₀ := i.f ⁻¹' α.K
  have hs : α.K ⊆ range i.f := hw.trans (image_subset_range _ _)
  have hh : i.f '' L₀ = α.K := image_preimage_eq_of_subset hs
  have hL : IsCompact L₀ := Move.compactPull i hk hs
  have inc : L₀ ⊆ W := by
    intro x hx
    obtain ⟨y,hy,eq⟩ := hw hx
    exact i.embedding.injective eq ▸ hy
  obtain ⟨χ,hχ⟩ := invariantCut (I := I) cut hL ho inc inv
  have tq : q.K ⊆ j.f '' L₀ :=
    core.trans (image_mono (preimage_mono (hp.trans interior_subset)))
  let F := (A.symm.push χ ho).act
  let C := (B.push χ ho).act
  let P : S.Op R := C.comp (α.rem.comp F)
  have support : SupportedIn α.rem (i.f '' L₀) := hh.symm ▸ α.support
  have hp' : SupportedIn P (j.f '' L₀) ∧
      Principal 0 P (fun y ξ => t.m y - q.s 1 y ξ) := by
    apply transportRemainder hm hn A B χ ho hL hrem support _ _ _ ⟨_,_,t.principal⟩
    · intro y hy ξ hξ
      exact sub_eq_zero.mpr (t.outside y (mt (@tq y) hy) ξ hξ).symm
    · intro x hx ξ hξ v
      rw [LinearMap.sub_apply,LinearMap.sub_apply,map_sub,mult x hx,sym x hx ξ hξ]
    · intro x hx ξ hξ
      exact sub_eq_zero.mpr (d.outside _ (fun h => hx (show i.f x ∈ α.K from interior_subset (hp h))) _
        (rayNe i x hξ)).symm
  have eqv (g : G) (s : S.sections) :
      Excision.opSub t.P P (Z.rep g s) = V.rep g (Excision.opSub t.P P s) := by
    change t.P _ - C (α.rem (F _)) = V.rep g (t.P s - C (α.rem (F s)))
    have ef : F (Z.rep g s) = X.rep g (F s) := pushEquivariant Z X hi A.symm χ ho hχ era g s
    have ec : ∀ v, C (Y.rep g v) = V.rep g (C v) := pushEquivariant Y V hj B χ ho hχ eb g
    rw [t.equiv,ef,erem,ec,map_sub (V.rep g) (t.P s) (C (α.rem (F s)))]
  obtain ⟨r,hr⟩ := liftSpecified Z V hn (subtractPrincipal hn t.principal hp'.2) eqv
  let β : LocalForm r.P := {
    K := j.f '' L₀
    mul := t.P
    rem := P
    inv := t.B
    decomp := fun u => DFunLike.congr_fun hr u
    support := hp'.1
    localMul := by
      intro u x hx
      rw [← value_eq,t.mul]
      have z : value u x = 0 := Subtype.ext ((value_eq u x).trans hx)
      rw [z,map_zero]; rfl
    localInv := by
      intro u x hx
      rw [← value_eq,t.inv]
      have z : value u x = 0 := Subtype.ext ((value_eq u x).trans hx)
      rw [z,map_zero]; rfl
    left := by
      intro x hx u
      rw [← value_eq,t.inv,t.mul,t.left _ (mt (@tq x) hx) _,value_eq]
    right := by
      intro x hx u
      rw [← value_eq,t.mul,t.inv,t.right _ (mt (@tq x) hx) _,value_eq] }
  have he := comparePatch X Y l r α β (m := d.m) (by rw [hmul]; exact d.mul) t.mul
    hj A B ea eb mult χ ho hχ hh.ge Subset.rfl (fun _ => rfl)
  exact ⟨l.value,cl,he.symm ▸ r.computes ci hn⟩
end IndexGeometry.GEO12.Equivariant.Relative

namespace IndexGeometry.GEO12.Equivariant.Relative

theorem closedValuePath : ClosedSpec.closedValuePath := by
  intro L H G _ _ _ _ _ _ I U _ _ D T a b p q h k
  constructor
  · rintro ⟨r,pr,hr,hk⟩
    exact ⟨r,h.symm.trans pr,hr,hk⟩
  · rintro ⟨r,qr,hr,hk⟩
    exact ⟨r,h.trans qr,hr,hk⟩

/-- Compare lifts on the very same pair of invariant spaces, so that
the smoothed path has fixed source and target Hilbert representations. -/
theorem closedValueComputes : ClosedSpec.closedValueComputes := by
  intro cut unit strong path ci L H G _ _ _ _ _ _ I U _ _ D T a b _ _ _ _ hu p hp k
  constructor
  · rintro ⟨r,pr,hr,hk⟩
    obtain ⟨d,μ,spaces⟩ := commonDensity (G := G) unit hu I
    obtain ⟨X⟩ := spaces D a
    obtain ⟨Y⟩ := spaces T b
    obtain ⟨l⟩ := liftExists X Y strong path ci hu hp
    obtain ⟨m⟩ := liftExists X Y strong path ci hu hr
    obtain ⟨σ,hs,hi,he,h₀,h₁⟩ := smoothHomotopy cut hu hp hr pr
    have eq := l.homotopy strong path ci hu m σ hs hi he h₀ h₁
    rw [computesUnique X Y hk (m.computes ci hu), ← eq]
    intro d₂ ν₂ X₂ Y₂
    exact l.computes ci hu X₂ Y₂
  · exact fun hk => ⟨p,Path.refl p,hp,hk⟩

theorem closedValueUnique : ClosedSpec.closedValueUnique := by
  intro cut unit strong path ci L H G _ _ _ _ _ _ I U _ _ D T a b _ _ _ _ hu p
  obtain ⟨r,pr,hr⟩ := closedApprox cut p hu
  obtain ⟨k,hk,uniq⟩ := closedIndex unit strong path ci hu r hr
  refine ⟨k,⟨r,pr,hr,hk⟩,?_⟩
  intro j hj
  exact uniq j ((closedValueComputes cut unit strong path ci hu r hr j).mp
    ((closedValuePath pr j).mp hj))

end IndexGeometry.GEO12.Equivariant.Relative
