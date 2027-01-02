import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.LiftLocalization
noncomputable section
open scoped Manifold ContDiff Topology
open Set JointExpansions.AN19
namespace IndexGeometry.GEO12.LiftLocalization.Results
open Psi LiftApproximation LiftBundleGeometry
variable {M N : Manifold} {D T : SmoothBundle M ℂ} {B R : SmoothBundle N ℂ}
local instance complexMul : ContMDiffMul 𝓘(ℝ, ℂ) ∞ ℂ :=
  ⟨ContMDiff.clm_apply (ContMDiff.clm_apply
    (contMDiff_const (c := ContinuousLinearMap.mul ℝ ℂ)) contMDiff_fst) contMDiff_snd⟩

theorem smooth_read {U : Set N} (f : N → M) (hf : ContMDiffOn N.model M.model ∞ f U)
    (L : ∀ x, D.fiber (f x) →ₗ[ℂ] ℂ)
    (hL : ∀ c u, ScalarOn N (U ∩ f ⁻¹' D.patch c)
      (fun x => L x ((D.coord c (f x)).symm u))) (s : D.sections) :
    ScalarOn N U (fun x => L x (s.val (f x))) := by
  apply contMDiffOn_of_locally_contMDiffOn
  intro z hz
  let c := f z
  obtain ⟨V,ho,hzV,hV⟩ := mem_nhdsWithin.mp
    (hf.continuousOn z hz ((D.opened c).mem_nhds (D.covers c)))
  refine ⟨V,ho,hzV,?_⟩
  let A := fun x u => L x ((D.coord c (f x)).symm u)
  have he (x : N) : L x (s.val (f x)) =
      ∑ j, D.coord c (f x) (s.val (f x)) j * A x (Pi.single j 1) := by
    have h₁ : L x (s.val (f x)) = A x (D.coord c (f x) (s.val (f x))) := by
      simp [A]
    rw [h₁]
    conv_lhs => arg 2; rw [pi_eq_sum_univ' (D.coord c (f x) (s.val (f x)))]
    simp only [A,map_sum,map_smul,smul_eq_mul]
  refine ContMDiffOn.congr (f := fun x => ∑ j, D.coord c (f x) (s.val (f x)) j *
    A x (Pi.single j 1)) ?_ (fun x _ => he x)
  apply contMDiffOn_finsetSum
  intro j _
  exact ((s.property c j).comp (hf.mono inter_subset_left)
    (fun _ hx => ⟨trivial,hV ⟨hx.2,hx.1⟩⟩)).mul
      ((hL c _).mono fun _ hx => ⟨hx.1,hV ⟨hx.2,hx.1⟩⟩)

/-- The input test of an entry after the spatial multiplier. -/
def testValue (t : Term D T) (s : D.sections) (z : E t.N.dim) :=
  t.piece.η z * chartComponent t.piece.C t.B t.piece.j (t.change.before s) t.piece.b z

/-- Pointwise evaluation of a transported entry, with the passive coordinate
fixed before applying the active quantization. -/
def value (t : Term D T) (s : D.sections) (x : M) : T.fiber x := by
  classical
  let p := t.piece
  let i := p.W.idx p.k
  let m := t.change.e x
  let z := p.C.atlas.chart i (p.C.base m)
  let y := p.axes.passive z
  let U := fun u : Tests p.p => ∀ w, u w = testValue t s (p.axes.coord.symm (w,y))
  exact if p.C.base m ∈ (p.C.atlas.chart i).source then
    if h : ∃ u, U u then
      t.change.left x ((t.R.coord (p.C.center i) m).symm
        (fun l => if l = p.r then p.W.outCut p.k z * Op p.a h.choose (p.axes.active z) else 0))
    else 0
  else 0

namespace Spatial
variable {G H : SmoothBundle M ℂ}

/-- A smooth bundle map, including noninvertible local frame multipliers. -/
structure Map (D T : SmoothBundle M ℂ) where
  val : ∀ x, D.fiber x →ₗ[ℂ] T.fiber x
  smooth : ∀ a b u i, ScalarOn M (T.patch a ∩ D.patch b)
    (fun x => T.coord a x (val x ((D.coord b x).symm u)) i)

namespace Map
variable (F : Map D T)

def act : Action D T where
  toFun s := ⟨fun x => F.val x (s.val x),by
    intro a i
    let L := fun x => (LinearMap.proj i).comp ((T.coord a x).toLinearMap.comp (F.val x))
    exact smooth_read (D := D) id contMDiffOn_id L
      (fun c u => (F.smooth a c u i).mono fun _ h => ⟨h.1.2,h.2⟩) s⟩
  map_add' s t := Subtype.ext (funext fun x => map_add (F.val x) _ _)
  map_smul' c s := Subtype.ext (funext fun x => map_smul (F.val x) c _)

end Map
theorem contraction {U : Set M} (v : ∀ x, G.fiber x) (L : ∀ x, G.fiber x →ₗ[ℂ] ℂ)
    (hv : ∀ c j, ScalarOn M (U ∩ G.patch c) (fun x => G.coord c x (v x) j))
    (hl : ∀ c u, ScalarOn M (U ∩ G.patch c) (fun x => L x ((G.coord c x).symm u))) :
    ScalarOn M U (fun x => L x (v x)) := by
  apply contMDiffOn_of_locally_contMDiffOn
  intro z _
  refine ⟨G.patch z,G.opened z,G.covers z,?_⟩
  let A := fun x j => L x ((G.coord z x).symm (Pi.single j 1))
  refine ContMDiffOn.congr (f := fun x => ∑ j, G.coord z x (v x) j * A x j)
    (contMDiffOn_finsetSum fun j _ => (hv z j).mul (hl z _)) ?_
  intro x _
  conv_lhs => rw [← (G.coord z x).symm_apply_apply (v x),pi_eq_sum_univ' (G.coord z x (v x))]
  simp only [A,map_sum,map_smul,smul_eq_mul]

def factors (F : Transport G H B R) (A : Map D G) (Z : Map H T) :
    Transport D T B R where
  e := F.e
  smooth := F.smooth
  inverse := F.inverse
  left x := (Z.val x).comp (F.left x)
  right x := (F.right x).comp (A.val x)
  leftSmooth := by
    intro a b u i
    refine contraction (G := H) (fun x => F.left x ((R.coord b (F.e x)).symm u))
      (fun x => (LinearMap.proj i).comp ((T.coord a x).toLinearMap.comp (Z.val x))) ?_ ?_
    · exact fun c j => (F.leftSmooth c b u j).mono fun _ h => ⟨h.2,h.1.2⟩
    exact fun c w => (Z.smooth a c w i).mono fun _ h => ⟨h.1.1,h.2⟩
  rightSmooth := by
    intro a b u i
    refine contraction (G := G) (fun x => A.val x ((D.coord a x).symm u))
      (fun x => (LinearMap.proj i).comp ((B.coord b (F.e x)).toLinearMap.comp (F.right x))) ?_ ?_
    · exact fun c j => (A.smooth c a u j).mono fun _ h => ⟨h.2,h.1.1⟩
    exact fun c w => (F.rightSmooth c b w i).mono fun _ h => ⟨h.2,h.1.2⟩
  before := F.before.comp A.act
  after := Z.act.comp F.after
  input s x := F.input (A.act s) x
  output s x := congrArg (Z.val x) (F.output s x)

end Spatial
variable (d : BundleData)

def FiberCovariance : Prop :=
  ∀ (g : d.K.G) (y : d.F) (η : Cotangent d.F (d.r.act g y)) (v : d.V.fiber y),
    d.R.map g y (zeroAxis d.β y (η.comp
      (mfderiv d.F.model d.F.model (d.r.act g) y).toLinearMap) v) =
      zeroAxis d.β (d.r.act g y) η (d.L.map g y v)

end IndexGeometry.GEO12.LiftLocalization.Results


namespace IndexGeometry.GEO12.LiftLocalization.Results.Active
open Psi LiftApproximation LiftBundleGeometry
open BundleCalculus ClosedDuality
variable {M : Manifold} {D T : SmoothBundle M ℂ} (hM : Closed M)
    (C : Presentation D T)

structure Coefficient (i : C.atlas.Index) where
  j : C.atlas.Index
  η : TestSpace (patch C.atlas j)
  b : Fin D.rank
  d : Sym M.dim
  order : IsSymbol univ 1 d
  e : Sym M.dim
  kind : (JointExpansions.AN19.Smoothing univ d ∧ e = 0) ∨
    (j = i ∧ PrincipalHomogeneous univ 1 d e)

variable {C} {i : C.atlas.Index}


/-- The defining Fourier integral of Op on the localized column. -/
def Coefficient.read (_hM : Closed M) (c : Coefficient C i) (s : D.sections) (y : E M.dim) :=
  inverseFourier (fun ξ => c.d (y, ξ) * fourier
    (fun z => c.η z * chartComponent C D c.j s c.b z) ξ) y

def Coefficient.principal (c : Coefficient C i) (x : M) (ξ : Cotangent M x) (v : D.fiber x) :=
  let y := C.atlas.chart i (C.base x)
  normalized c.e (y,WithLp.toLp 2 (fun l => ξ (chartBasis (C.center i) x l))) * c.η y *
    D.coord (C.center i) x v c.b

def Row (P : Action D T) (σ : Psi.Symbol D T) (rapid : Prop)
    (i : C.atlas.Index) (a : Fin T.rank) (χ : TestSpace (patch C.atlas i)) :=
  ∃ (ι : Type) (_ : Fintype ι) (c : ι → Coefficient C i),
    (rapid → ∀ l, JointExpansions.AN19.Smoothing univ (c l).d) ∧
    (∀ (s : D.sections) y, y ∈ patch C.atlas i →
      χ y * chartComponent C T i (P s) a y = ∑ l, (c l).read hM s y) ∧
    ∀ x, C.base x ∈ (C.atlas.chart i).source → ∀ ξ v,
      χ (C.atlas.chart i (C.base x)) * T.coord (C.center i) x (zeroAxis σ x ξ v) a =
        ∑ l, (c l).principal x ξ v

end IndexGeometry.GEO12.LiftLocalization.Results.Active
namespace IndexGeometry.GEO12.LiftLocalization.Results.Active
open Psi LiftApproximation BundleCalculus TopologicalSpace
variable {M N X : Manifold} {D T : SmoothBundle M ℂ} {B R : SmoothBundle N ℂ}
  {G H : SmoothBundle X ℂ}

open Classical in
def entryMap (p : Piece B R) (a : Sym N.dim) : Psi.Symbol B R := fun x ξ =>
  let i := p.W.idx p.k
  let z := p.C.atlas.chart i (p.C.base x)
  let c := p.W.outCut p.k z * a (z,WithLp.toLp 2 (fun l => ξ (chartBasis (p.C.center i) x l))) * p.η z
  if p.C.base x ∈ (p.C.atlas.chart i).source then
    (R.coord (p.C.center i) x).symm.toLinearMap.comp (LinearMap.pi fun l =>
      if l = p.r then c • ((LinearMap.proj p.b).comp
        (B.coord (p.C.center i) x).toLinearMap) else 0)
  else 0

theorem entryMap_spec (p : Piece B R) (a : Sym N.dim) :
    EntrySymbol p a (entryMap p a) := by
  constructor
  · intro x hx ξ
    simp [entryMap,hx]
  intro x hx ξ u l
  simp only [entryMap,ite_eq_left hx,LinearMap.comp_apply,LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply,LinearMap.pi_apply]
  split <;> rfl

theorem entryMap_zero (p : Piece B R) : entryMap p 0 = 0 := by
  funext x ξ
  simp [entryMap,LinearMap.pi_zero]

variable {n p q : ℕ} {U : Opens (E p)} {V : Opens (E q)} {W : Opens (E n)}

def tensorTest (A : ProductChart n p q) (u : TestSpace U) (v : TestSpace V)
    (h : A.coord.symm '' (tsupport u ×ˢ tsupport v) ⊆ W) : TestSpace W := by
  let f := fun z => u (A.active z) * v (A.passive z)
  have hc := (u.hasCompactSupport.prod v.hasCompactSupport).image A.coord.symm.continuous
  have hs : tsupport f ⊆ A.coord.symm '' (tsupport u ×ˢ tsupport v) := by
    apply closure_minimal _ hc.isClosed
    intro z hz
    change u (A.active z) * v (A.passive z) ≠ 0 at hz
    refine ⟨(A.active z,A.passive z),⟨subset_tsupport _ (left_ne_zero_of_mul hz),
      subset_tsupport _ (right_ne_zero_of_mul hz)⟩,?_⟩
    rw [← A.components,A.coord.symm_apply_apply]
  exact ⟨f,(u.contDiff.comp A.active.contDiff).mul (v.contDiff.comp A.passive.contDiff),
    hc.of_isClosed_subset (isClosed_tsupport f) hs,hs.trans h⟩

variable {C : Presentation G H} {i : C.atlas.Index} (c : Coefficient C i)

/-- A chart and spatial factors for placing one active coefficient on the total space. -/
structure Placement (c : Coefficient C i) (D T : SmoothBundle M ℂ)
    (B R : SmoothBundle N ℂ) (q : ℕ) where
  closed : Closed N
  axes : ProductChart N.dim X.dim q
  atlas : Presentation B R
  cuts : Cutoffs atlas.atlas
  k : cuts.I
  j : atlas.atlas.Index
  diagonal : c.j = i → j = cuts.idx k
  passive : Tests q
  withinPatch : axes.coord.symm '' (tsupport c.η ×ˢ tsupport passive) ⊆ patch atlas.atlas j
  input : Fin B.rank
  output : Fin R.rank
  change : Transport D T B R
  compatible : change.Compatible

namespace Placement
variable {c} (f : Placement c D T B R q)

def piece : Piece B R :=
  ⟨X.dim,q,f.axes,c.d,c.order,f.atlas,f.cuts,f.k,f.j,
    tensorTest f.axes c.η f.passive f.withinPatch,f.input,f.output⟩

def termValue : Term D T where
  N := N
  closed := f.closed
  B := B
  R := R
  piece := f.piece
  change := f.change
  compatible := f.compatible
  limit := entryMap f.piece (liftSymbol f.axes.toAxes (normalized c.e))
  cut ε := entryMap f.piece (liftTerm f.axes.toAxes ε (normalized c.e))
  leading := by
    rcases c.kind with ⟨hd,he⟩ | ⟨hj,h⟩
    · left
      refine ⟨hd,?_,?_⟩
      · rw [he,show liftSymbol f.axes.toAxes (normalized (0 : Sym X.dim)) = 0 by
          funext z; simp [liftSymbol,normalized],entryMap_zero]
      · funext ε
        rw [he,show liftTerm f.axes.toAxes ε (normalized (0 : Sym X.dim)) = 0 by
          funext z; simp [liftTerm,liftSymbol,normalized],entryMap_zero]
        rfl
    exact Or.inr ⟨f.diagonal hj,c.e,h,entryMap_spec _ _,fun _ _ => entryMap_spec _ _⟩


end Placement
end IndexGeometry.GEO12.LiftLocalization.Results.Active

namespace IndexGeometry.GEO12.LiftLocalization.Results.Expected
open Psi LiftApproximation LiftBundleGeometry BundleCalculus ClosedDuality Active

def vertical_input : Prop := ∀ (d : BundleData) (s : d.D.total.sections) (q : d.P.Q) (a : d.X)
    (k : Fin d.E.rank),
    ∃ v : d.V.sections, ∀ y, v.val y = d.D.rows a q y (s.val _) k

def horizontal_input : Prop := ∀ (d : BundleData) (s : d.D.total.sections) (i : Fin d.P.n) (y b : d.F)
    (l : Fin d.V.rank),
    ∃ v : d.E.sections, (∀ x ∉ d.P.U i, v.val x = 0) ∧
      ∀ x (hx : x ∈ d.P.U i),
        v.val x = (d.P.φ i x : ℂ) • d.D.col i x hx y b (s.val _) l

def horizontal_output : Prop := ∀ (d : BundleData) (A : Action d.E d.E') (s : d.D.total.sections) (i : Fin d.P.n),
    ∃ t : ∀ m, d.H.total.fiber m, (∀ m ∉ d.Z.region i, t m = 0) ∧
    ∀ y b l, ∃ v : d.E.sections,
      (∀ x ∉ d.P.U i, v.val x = 0) ∧ ∀ x (hx : x ∈ d.P.U i),
        v.val x = (d.P.φ i x : ℂ) • d.D.col i x hx y b (s.val _) l ∧
        d.H.col i x hx y b (t _) l = (d.P.φ i x : ℂ) • (A v).val x

def vertical_output : Prop := ∀ (d : BundleData) (A : Action d.V d.V') (_eqA : Intertwines d.L d.R A)
    (s : d.D.total.sections),
    ∃ t : ∀ m, d.W.total.fiber m, ∀ q a k,
      ∃ v : d.V.sections, (∀ y, v.val y = d.D.rows a q y (s.val _) k) ∧
        ∀ y, (A v).val y = d.W.rows a q y (t _) k

def covariance : Prop := ∀ (d : LiftBundleGeometry.BundleData), FiberCovariance d

def symbols : Prop := ∀ (d : BundleData), ∃ h w, LiftedSymbol d h w

def finite_rows : Prop := ∀ {M : Manifold} {D T : SmoothBundle M ℂ} (hM : Closed M) (_sep : LiftApproximation.Spec.separateEntries)
    (_diag : LiftApproximation.Spec.diagonalEntry) (_rect : LiftApproximation.Spec.smoothRectangle)
    {P : Action D T} {σ : Psi.Symbol D T} {rapid : Prop}
    (_h : (PrincipalSymbol 1 P σ ∧ ¬ rapid) ∨ (Psi.Smoothing P ∧ σ = 0)),
    ∃ (A : Presentation D T) (J : FiniteLocalization A.atlas),
      ∀ k a, Row (C := A) hM P σ rapid (J.idx k) a (J.cut k)

def reconstruct : Prop := ∀ {M : Manifold} {D T : SmoothBundle M ℂ} {C : Presentation D T} (J : FiniteLocalization C.atlas) (x : M) (v : T.fiber x)
    (w : Fin J.count → Fin T.rank → ℂ)
    (_hw : ∀ k, C.base x ∈ (C.atlas.chart (J.idx k)).source →
      ∀ a, w k a = J.cut k (C.atlas.chart (J.idx k) (C.base x)) *
        T.coord (C.center (J.idx k)) x v a),
    v = ∑ k, (C.atlas.chart (J.idx k)).source.indicator
      (fun _ => (T.coord (C.center (J.idx k)) x).symm (w k)) (C.base x)

def term_expression : Prop := ∀ {M : Manifold} {D T : SmoothBundle M ℂ} (t : Term D T),
    FrameExpression (t.change.sym t.limit) (fun ε => t.change.sym (t.cut ε))

def assemble_values : Prop := ∀ {M : Manifold} {D T : SmoothBundle M ℂ} (_slices : LiftApproximation.Spec.slices)
    (_partialActions : LiftApproximation.Spec.partialActions)
    {ι : Type} [Fintype ι] (r : ι → Term D T)
    (F : D.sections → ∀ x, T.fiber x) (σ : Symbol D T) (rapid : Prop)
    (_hr : rapid → ∀ i, JointExpansions.AN19.Smoothing univ (r i).piece.a)
    (_hv : ∀ s x, F s x = ∑ i, value (r i) s x)
    (_hs : σ = ∑ i, (r i).change.sym (r i).limit),
    ∃ P : Action D T, (∀ s, (P s).val = F s) ∧ LiftLocalization.LocalExpansion P σ rapid

def expansion_sum : Prop := ∀ {M : Manifold} {D T : SmoothBundle M ℂ} {ι : Type} [Fintype ι] {P : ι → Action D T}
    {σ : ι → Symbol D T} {rapid : Prop}
    (_h : ∀ i, LiftLocalization.LocalExpansion (P i) (σ i) rapid),
    LiftLocalization.LocalExpansion (∑ i, P i) (∑ i, σ i) rapid

open Spatial

def factors_compatible : Prop := ∀ {M N : Manifold} {D T : SmoothBundle M ℂ} {B R : SmoothBundle N ℂ} {G H : SmoothBundle M ℂ} (_hM : Closed M) (F : Transport G H B R) (_hf : F.Compatible)
    (A : Map D G) (Z : Map H T), (factors F A Z).Compatible

def termType := {M N X : Manifold} → {D T : SmoothBundle M ℂ} → {B R : SmoothBundle N ℂ} →
  {G H : SmoothBundle X ℂ} → {q : ℕ} → {C : Presentation G H} → {i : C.atlas.Index} →
  {c : Coefficient C i} → Placement c D T B R q → Term D T
def placedTerm : termType := @Placement.termValue
end IndexGeometry.GEO12.LiftLocalization.Results.Expected
