import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Matrix.Permutation
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Cohomology.ComplexProjectiveRing
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.RelativeFundamentalClass
import Mathlib.Geometry.Convex.ConvexSpace.Barycenter
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.RelativeSingularChains
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SeamFundamental
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.NormalBundles
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.SingularChains

noncomputable section
open scoped Manifold ContinuousMap Topology ContDiff
open Set Filter Module
namespace IndexGeometry.TOP08.SeamFundamental
open GEO12 TOP05.CollarSpec TOP05.BordismSpec NormalMapSpec PDSpec SeamSpec
open SeamFundamentalSpec NormalSpec P202Specs.SingularChains CategoryTheory
set_option maxHeartbeats 1200000
variable {A W : Manifold} {i : C(A,W)} (hi : Embedding A W i) (h : A.dim = W.dim)

def tangentIso (hi : Embedding A W i) (h : A.dim = W.dim) (x : A) :
    Tangent A x ≃ₗ[ℝ] Tangent W (i x) :=
  LinearMap.linearEquivOfInjective (mfderiv A.model W.model i x).toLinearMap
    (hi.1.2 x) (by
      change Module.finrank ℝ (V A.dim) = Module.finrank ℝ (V W.dim)
      rw [h])

def pullFrame (hi : Embedding A W i) (h : A.dim = W.dim) (x : A)
    (f : Frame W (i x)) : Frame A x :=
  (f.map (tangentIso hi h x).symm).reindex (finCongr h.symm)

lemma pullFrame_apply (x : A) (f : Frame W (i x)) (k : Fin A.dim) :
    mfderiv A.model W.model i x (pullFrame hi h x f k) = f (Fin.cast h k) := by
  change tangentIso hi h x _ = _
  simp [pullFrame]

lemma pullFrame_det (x : A) (f g : Frame W (i x)) :
    ((pullFrame hi h x f).toMatrix (pullFrame hi h x g)).det = (f.toMatrix g).det := by
  rw [← Matrix.det_submatrix_equiv_self (finCongr h) (f.toMatrix g)]
  congr 1
  ext j k
  simp [pullFrame,Basis.toMatrix_apply,Matrix.submatrix_apply]

def sideSign (hi : Embedding A W i) (h : A.dim = W.dim) (o : GEO12.Orientation A)
    (x : A) (f : Frame W (i x)) := o.sign x (pullFrame hi h x f)

lemma sideSign_change (o : GEO12.Orientation A) (x : A) (f g : Frame W (i x)) :
    sideSign hi h o x g = polarity (f.toMatrix g).det * sideSign hi h o x f := by
  unfold sideSign
  rw [o.change x (pullFrame hi h x f) (pullFrame hi h x g), pullFrame_det]
  rfl

lemma restricts_of_sideSign (o : GEO12.Orientation A) (p : GEO12.Orientation W)
    (e : ∀ x f, p.sign (i x) f = sideSign hi h o x f) : Restricts i h o p := by
  intro x b f hb
  rw [e,sideSign]
  congr 1
  ext k
  exact hi.1.2 x ((pullFrame_apply hi h x f k).trans (hb k).symm)

open scoped Simplicial
open Opposite

/-- A local class equality at the literal chain level used by Fundamental. -/
def Represents {n : ℕ} (r : cycles (X := space W) (bd W) n)
    (x : W) (s : Simplex (space W) n) (k : ℤ) : Prop :=
  ∃ l e : cycles (X := space W) ({x}ᶜ) n,
    l.val = r.val ∧ e.val = Finsupp.single s k ∧ cls l = cls e

lemma local_simplex {n d : ℕ} {o : GEO12.Orientation A} {u : A → V d}
    {hn : A.dim = n} {z : H (X := space A) (bd A) n}
    {r : cycles (X := space W) (bd W) n}
    (hz : Fundamental A o u hn z) (hr : LocalAgreement i z r) (x : A) (hx : x ∉ bd A) :
    i x ∉ bd W ∧
    ∃ (b : Frame A x) (P : V d →ₗ[ℝ] V n) (ρ : ℝ) (s : Simplex (space A) n) (k : ℤ),
      0 < ρ ∧ (k : ℝ) = o.sign x b ∧
      (∀ j, P (derivative A u x (b j)) = Pi.single (Fin.cast hn j) 1) ∧
      x ∈ range (simplexEquiv (space A) n s) ∧
      (∀ t j, P (u (simplexEquiv (space A) n s t) - u x) j =
        ρ * (t.weights j.succ - 1 / ((n : ℝ) + 1))) ∧
      Represents r (i x) ((TopCat.toSSet.map (TopCat.ofHom i)).app (op ⦋n⦌) s) k := by
  obtain ⟨b,P,ρ,s,c,k,hρ,hk,hP,hs,ht,hc,p,q,hp,hq,he⟩ := hz x hx
  obtain ⟨hy,ha⟩ := hr x hx
  obtain ⟨l,e,hl,he',hle⟩ := ha c hc p q hp he
  refine ⟨hy,b,P,ρ,s,k,hρ,hk,hP,hs,ht,l,e,hl,?_,hle⟩
  rw [he',hq]
  exact P202.SingularChains.chainMap_single ℤ ℤ (TopCat.ofHom i) n s k

def pushFrame (hi : Embedding A W i) (h : A.dim = W.dim) (x : A)
    (f : Frame A x) : Frame W (i x) :=
  (f.map (tangentIso hi h x)).reindex (finCongr h)

lemma sideSign_push (o : GEO12.Orientation A) (x : A) (b : Frame A x) :
    sideSign hi h o x (pushFrame hi h x b) = o.sign x b := by
  unfold sideSign
  congr 1
  ext k
  simp [pullFrame,pushFrame]

lemma sign_formula (o : GEO12.Orientation A) (x : A) (b : Frame A x)
    (f g : Frame W (i x)) :
    sideSign hi h o x f = polarity (g.toMatrix f).det *
      (polarity (g.toMatrix (pushFrame hi h x b)).det * o.sign x b) := by
  rw [sideSign_change hi h o x g f, ← sideSign_push hi h o x b,
    sideSign_change hi h o x g (pushFrame hi h x b), ← mul_assoc _ _ (sideSign hi h o x g)]
  have sq (a : ℝ) : polarity a * polarity a = 1 := by
    unfold polarity
    split <;> simp
  rw [sq,one_mul]

/-- A common reference frame measures the determinant signs of all
continuous families along the map at x. -/
lemma reference (x : A) :
    ∃ g : ∀ y : A, Frame W (i y), ∀ f : ∀ y : A, Frame W (i y),
      (∀ j, ContinuousAt (fun y => (⟨i y,f y j⟩ : TangentBundle W.model W)) x) →
      ContinuousAt (fun y => polarity ((g y).toMatrix (f y)).det) x := by
  classical
  let t := trivializationAt (V W.dim) (TangentSpace W.model) (i x)
  let a := Pi.basisFun ℝ (Fin W.dim)
  let g : ∀ y : A, Frame W (i y) := fun y =>
    if hy : i y ∈ t.baseSet then
      a.map (t.continuousLinearEquivAt ℝ (i y) hy).symm.toLinearEquiv
    else a
  refine ⟨g,?_⟩
  intro f hf
  have hx : i x ∈ t.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  have hc : ContinuousAt (fun y => (g y).toMatrix (f y)) x := by
    apply continuousAt_pi.mpr
    intro j
    apply continuousAt_pi.mpr
    intro k
    have hv := (t.continuousAt (t.mem_source.mpr hx)).comp (hf k)
    apply ((continuous_apply j).continuousAt.comp hv.snd).congr
    filter_upwards [i.continuous.continuousAt (t.open_baseSet.mem_nhds hx)] with y hy
    change (t ⟨i y, f y k⟩).2 j = _
    have eq : g y = a.map (t.continuousLinearEquivAt ℝ (i y) hy).symm.toLinearEquiv :=
      dite_eq_left (show i y ∈ t.baseSet from hy)
    rw [eq, Basis.toMatrix_apply, Basis.map_repr]
    simp [a]
  exact (NormalBundles.pol_cont (NormalBundles.nz (g x) (f x))).comp
    (f := fun y => ((g y).toMatrix (f y)).det)
    ((continuous_id.matrix_det.continuousAt).comp (f := fun y => (g y).toMatrix (f y)) hc)

lemma side_continuous (o : GEO12.Orientation A) (U : Set W) (hu : IsOpen U)
    (f : ∀ y, Frame W y) (hf : FrameOn W U f) (x : A) (hx : i x ∈ U) :
    ContinuousAt (fun y => sideSign hi h o y (f (i y))) x := by
  obtain ⟨g,hg⟩ := reference (i := i) x
  obtain ⟨D,b,hd,hx',hb⟩ := NormalBundles.smoothFrame (M := A) x
  have cf := hg (fun y => f (i y)) fun j =>
    ((hf j).continuousOn.continuousAt (hu.mem_nhds hx)).comp i.continuous.continuousAt
  have cb := hg (fun y => pushFrame hi h y (b y)) fun j => by
    simp only [pushFrame,Basis.reindex_apply,Basis.map_apply]
    exact (hi.1.1.continuous_tangentMap (by simp)).continuousAt.comp
        ((hb ((finCongr h).symm j)).continuousOn.continuousAt (hd.mem_nhds hx'))
  simp_rw [fun y => sign_formula hi h o y (b y) (f (i y)) (g y)]
  exact cf.mul (cb.mul ((o.continuous D hd b hb).continuousAt (hd.mem_nhds hx')))

lemma continuous_range [CompactSpace A] (o : GEO12.Orientation A)
    (σ : ∀ y : W, Frame W y → ℝ) (e : ∀ x, σ (i x) = sideSign hi h o x)
    (U : Set W) (hu : IsOpen U) (f : ∀ y, Frame W y) (hf : FrameOn W U f)
    (w : W) (hw : w ∈ U) :
    ContinuousWithinAt (fun y => σ y (f y)) (range i) w := by
  by_cases hm : w ∈ range i
  · obtain ⟨x,rfl⟩ := hm
    rw [ContinuousWithinAt, ← hi.2.map_nhds_eq, tendsto_map'_iff]
    change ContinuousAt (fun y => σ (i y) (f (i y))) x
    simp_rw [e]
    exact side_continuous hi h o U hu f hf x hw
  · have hc : IsClosed (range i) := (isCompact_range i.continuous).isClosed
    rw [ContinuousWithinAt, notMem_closure_iff_nhdsWithin_eq_bot.mp (by rwa [hc.closure_eq])]
    exact tendsto_bot

variable {B M : Manifold} {a : Face M A} {b : Face M B} {c : Collar A} {d : Collar B}

/-- Pasting frame signs on the closed images. The overlap equation is
isolated here so its homological derivation can be handled separately. -/
lemma paste [CompactSpace A] [CompactSpace B] (s : Stack a b c d)
    (hB : B.dim = s.W.dim) (o : GEO12.Orientation A) (p : GEO12.Orientation B)
    (agree : ∀ x y, s.i x = s.j y →
      HEq (sideSign s.left s.dim.symm o x) (sideSign s.right hB p y)) :
    ∃ q : GEO12.Orientation s.W,
      Restricts s.i s.dim.symm o q ∧ Restricts s.j hB p q := by
  have ex (w : s.W) : ∃ z : Frame s.W w → ℝ,
      (∀ x, s.i x = w → HEq z (sideSign s.left s.dim.symm o x)) ∧
      (∀ y, s.j y = w → HEq z (sideSign s.right hB p y)) := by
    have hw : w ∈ range s.i ∪ range s.j := s.cover.symm ▸ mem_univ w
    rcases hw with ⟨x,rfl⟩ | ⟨y,rfl⟩
    · refine ⟨sideSign s.left s.dim.symm o x,?_,fun y e => agree x y e.symm⟩
      intro z e
      rw [s.left.2.injective e]
    · refine ⟨sideSign s.right hB p y,fun x e => (agree x y e).symm,?_⟩
      intro z e
      rw [s.right.2.injective e]
  choose σ hσ using ex
  have l (x) := eq_of_heq ((hσ (s.i x)).1 x rfl)
  have r (y) := eq_of_heq ((hσ (s.j y)).2 y rfl)
  have cov (w : s.W) : w ∈ range s.i ∪ range s.j := by rw [s.cover]; trivial
  refine ⟨⟨σ,?_,?_,?_⟩, restricts_of_sideSign s.left s.dim.symm o _ (fun x f => congrFun (l x) f),
    restricts_of_sideSign s.right hB p _ (fun y f => congrFun (r y) f)⟩
  · intro w f
    rcases cov w with ⟨x,rfl⟩ | ⟨y,rfl⟩
    · rw [l]; exact o.unit _ _
    · rw [r]; exact p.unit _ _
  · intro w f g
    rcases cov w with ⟨x,rfl⟩ | ⟨y,rfl⟩
    · rw [l]; exact sideSign_change _ _ _ _ _ _
    · rw [r]; exact sideSign_change _ _ _ _ _ _
  · intro U hu f hf w hw
    apply ContinuousAt.continuousWithinAt
    rw [← continuousWithinAt_univ, ← s.cover, continuousWithinAt_union]
    exact ⟨continuous_range s.left s.dim.symm o σ l U hu f hf w hw,
      continuous_range s.right hB p σ r U hu f hf w hw⟩

lemma dense_interior (x : A) : x ∈ closure ((bd A : Set A)ᶜ) := by
  let e := extChartAt A.model x
  have ht : e x ∈ closure (interior e.target) :=
    extChartAt_target_subset_closure_interior (mem_extChartAt_target x)
  rw [mem_closure_iff_nhds]
  intro U hu
  have hv : e.symm ⁻¹' U ∈ 𝓝 (e x) :=
    (continuousAt_extChartAt_symm (I := A.model) x).preimage_mem_nhds (by
      rwa [(extChartAt A.model x).left_inv (mem_extChartAt_source x)])
  obtain ⟨z,hz,hz'⟩ := mem_closure_iff_nhds.mp ht _ hv
  have ht' := interior_subset hz'
  refine ⟨e.symm z,hz,?_⟩
  apply (A.model.isInteriorPoint_iff_not_isBoundaryPoint _).mp
  apply (A.model.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp)
    (chart_mem_atlas _ x) (by rw [← extChartAt_source A.model]; exact e.map_target ht')).mpr
  change e (e.symm z) ∈ interior e.target
  rwa [e.right_inv ht']

lemma limit_sign (o : GEO12.Orientation A) (U : Set W) (hu : IsOpen U)
    (f : ∀ y, Frame W y) (hf : FrameOn W U f) (x : A) (hx : i x ∈ U)
    (k : ℝ) (hk : ∀ᶠ y in 𝓝 x, y ∉ bd A → sideSign hi h o y (f (i y)) = k) :
    sideSign hi h o x (f (i x)) = k := by
  have : NeBot (𝓝[(bd A : Set A)ᶜ] x) := mem_closure_iff_nhdsWithin_neBot.mp (dense_interior x)
  apply tendsto_nhds_unique_of_eventuallyEq
    (side_continuous hi h o U hu f hf x hx).continuousWithinAt
    (tendsto_const_nhds (x := k) (f := 𝓝[(bd A : Set A)ᶜ] x))
  filter_upwards [hk.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with y hy h'
  exact hy h'

lemma overlap_interior (s : Stack a b c d) (x : A) (y : B) (e : s.i x = s.j y) :
    s.i x ∉ bd s.W := by
  apply (s.W.model.isInteriorPoint_iff_not_isBoundaryPoint _).mp
  apply TOP05.Collars.interior_coord
  rw [s.bd]
  obtain ⟨z,hx,hy⟩ := (s.seam x y).mp e
  rintro (⟨v,hv,he⟩|⟨v,hv,he⟩)
  · exact hv.2 ⟨z,hx.trans (s.left.2.injective he).symm⟩
  · exact hv.2 ⟨z,hy.trans (s.right.2.injective (he.trans e)).symm⟩

/-- Local coefficient in the chart induced by a linear projection. -/
def Test {n m : ℕ} (hn : W.dim = n) (r : cycles (X := space W) (bd W) n)
    (u : W → V m) (x : W) (f : Frame W x) (k : ℤ) : Prop :=
  ∃ (P : V m →ₗ[ℝ] V n) (ρ : ℝ) (s : Simplex (space W) n),
    0 < ρ ∧
    (∀ j, P (derivative W u x (f j)) = Pi.single (Fin.cast hn j) 1) ∧
    x ∈ range (simplexEquiv (space W) n s) ∧
    (∀ t j, P (u (simplexEquiv (space W) n s t) - u x) j =
      ρ * (t.weights j.succ - 1 / ((n : ℝ) + 1))) ∧ Represents r x s k

/-- In a smooth frame, express the coefficient of the cycle near an
interior point by one integer. Read it in any source chart whose centre
lands sufficiently near the point. -/
def LocalComparison : Prop :=
  ∀ {W : Manifold} {n m : ℕ} (hn : W.dim = n+2)
    (r : cycles (X := space W) (bd W) (n+2)) (u : W → V m), Embedded W u →
    ∀ (w : W), w ∉ bd W → ∀ U : Set W, IsOpen U → w ∈ U →
    ∀ f : ∀ y, Frame W y, FrameOn W U f →
    ∃ k : ℤ, Test hn r u w (f w) k ∧
      ∀ᶠ y in 𝓝 w, ∀ {A : Manifold} {i : C(A,W)} (hi : Embedding A W i)
        (h : A.dim = W.dim) (x : A), i x = y → x ∉ bd A →
        ∀ {d : ℕ} (v : A → V d), Embedded A v →
        ∀ (o : GEO12.Orientation A) (z : H (X := space A) (bd A) (n+2)),
          Fundamental A o v (h.trans hn) z → LocalAgreement i z r →
          sideSign hi h o x (f (i x)) = k

lemma coefficient (hc : LocalComparison) {n m : ℕ} (hn : W.dim = n+2)
    (r : cycles (X := space W) (bd W) (n+2)) (u : W → V m) (hu : Embedded W u)
    (w : W) (hw : w ∉ bd W) :
    ∃ (f : ∀ y, Frame W y) (k : ℤ), Test hn r u w (f w) k ∧
      ∀ {X : TopCat.{0}} {D : Oriented X} (R : Representative (n+2) D)
        {j : C(R.M,W)} (hj : Embedding R.M W j), LocalAgreement j R.z r →
        ∀ x, j x = w → sideSign hj (R.dim.trans hn.symm) R.o x (f (j x)) = k := by
  obtain ⟨U,f,ho,hx,hf⟩ := NormalBundles.smoothFrame (M := W) w
  obtain ⟨k,ht,hk⟩ := hc hn r u hu w hw U ho hx f hf
  refine ⟨f,k,ht,?_⟩
  intro X D R j hj ha x e
  apply limit_sign hj _ R.o U ho f hf x (e.symm ▸ hx)
  have ev := (j.continuous.continuousAt (x := x)).tendsto.eventually (e.symm ▸ hk)
  filter_upwards [ev] with y hy
  intro h'
  exact hy hj (R.dim.trans hn.symm) y rfl h' R.b.emb R.b.regular R.o R.z R.fundamental ha

lemma heq_sign {x y : W} (e : x = y) (l : Frame W x → ℝ) (r : Frame W y → ℝ)
    (f : ∀ z, Frame W z) (eq : l (f x) = r (f y))
    (hl : ∀ g, l g = polarity ((f x).toMatrix g).det * l (f x))
    (hr : ∀ g, r g = polarity ((f y).toMatrix g).det * r (f y)) : HEq l r := by
  subst y
  apply heq_of_eq
  funext g
  exact (hl g).trans (by rw [eq, ← hr])

theorem extend_of_comparison (hc : LocalComparison) : SeamFundamentalSpec.extend := by
  intro n X Y D E R T M _ a b c d s r hl hr
  let hn := s.dim.trans R.dim
  let := R.compact
  let := T.compact
  let := s.compact
  have agree : ∀ x y, s.i x = s.j y →
      HEq (sideSign s.left s.dim.symm R.o x)
        (sideSign s.right (T.dim.trans hn.symm) T.o y) := by
    obtain ⟨m,u,hu⟩ := NormalBundles.embedding s.W
    intro x y e
    obtain ⟨f,k,_,hk⟩ := coefficient hc hn r u hu (s.i x) (overlap_interior s x y e)
    exact heq_sign e _ _ f ((hk R s.left hl x rfl).trans (hk T s.right hr y e.symm).symm)
      (sideSign_change _ _ _ _ _) (sideSign_change _ _ _ _ _)
  obtain ⟨q,hq,hq'⟩ := paste s (T.dim.trans hn.symm) R.o T.o agree
  refine ⟨q,hq,hq',?_⟩
  intro m u hu w hw
  obtain ⟨f,k,⟨P,ρ,t,hρ,hP,ht,he,hlocal⟩,hk⟩ := coefficient hc hn r u hu w hw
  refine ⟨f w,P,ρ,t,r,k,hρ,?_,hP,ht,he,rfl,hlocal⟩
  have cov : w ∈ range s.i ∪ range s.j := by rw [s.cover]; trivial
  rcases cov with ⟨x,rfl⟩ | ⟨y,rfl⟩
  · rw [hq x _ _ (pullFrame_apply s.left s.dim.symm x (f (s.i x)))]
    exact (hk R s.left hl x rfl).symm
  · rw [hq' y _ _ (pullFrame_apply s.right (T.dim.trans hn.symm) y (f (s.j y)))]
    exact (hk T s.right hr y rfl).symm

/-- The coefficient of any relative cycle is locally constant when read
in a smooth moving frame. The centre itself is included. -/
def ChartConstancy : Prop :=
  ∀ {W : Manifold} {n m : ℕ} (hn : W.dim = n+2)
    (r : cycles (X := space W) (bd W) (n+2)) (u : W → V m), Embedded W u →
    ∀ (w : W), w ∉ bd W → ∀ U : Set W, IsOpen U → w ∈ U →
    ∀ f : ∀ y, Frame W y, FrameOn W U f →
    ∃ k : ℤ, ∀ᶠ y in 𝓝 w, Test hn r u y (f y) k

/-- Change of coordinates for two signed simplices representing the
same punctured-space class. The first chart is pushed by an embedding. -/
def ChartChange : Prop :=
  ∀ {W A : Manifold} {n m d : ℕ} (hn : W.dim = n+2)
    (r : cycles (X := space W) (bd W) (n+2))
    (u : W → V m), Embedded W u → ∀ (v : A → V d), Embedded A v →
    ∀ {i : C(A,W)} (hi : Embedding A W i) (h : A.dim = W.dim)
      (x : A), x ∉ bd A → i x ∉ bd W →
    ∀ (b : Frame A x) (P : V d →ₗ[ℝ] V (n+2)) (ρ : ℝ) (s : Simplex (space A) (n+2))
      (l : ℤ), 0 < ρ →
      (∀ j, P (derivative A v x (b j)) = Pi.single (Fin.cast (h.trans hn) j) 1) →
      x ∈ range (simplexEquiv (space A) (n+2) s) →
      (∀ t j, P (v (simplexEquiv (space A) (n+2) s t) - v x) j =
        ρ * (t.weights j.succ - 1 / (((n+2 : ℕ) : ℝ) + 1))) →
      Represents r (i x) ((TopCat.toSSet.map (TopCat.ofHom i)).app (op ⦋n+2⦌) s) l →
      ∀ (f : Frame W (i x)) (k : ℤ), Test hn r u (i x) f k →
        polarity ((pushFrame hi h x b).toMatrix f).det * (l : ℝ) = k

lemma comparison_of_charts (hc : ChartConstancy) (hd : ChartChange) : LocalComparison := by
  intro W n m hn r u hu w hw U ho hU f hf
  obtain ⟨k,hk⟩ := hc hn r u hu w hw U ho hU f hf
  refine ⟨k,hk.self_of_nhds,?_⟩
  filter_upwards [hk] with y hy
  intro A i hi h x e hx d v hv o z hz ha
  subst y
  obtain ⟨hix,b,P,ρ,s,l,hρ,hl,hP,hs,ht,hr⟩ := local_simplex hz ha x hx
  rw [sideSign_change hi h o x (pushFrame hi h x b), sideSign_push, ← hl]
  exact hd hn r u hu v hv hi h x hx hix b P ρ s l hρ hP hs ht hr _ k hy

theorem extend_of_charts (hc : ChartConstancy) (hd : ChartChange) :
    SeamFundamentalSpec.extend :=
  extend_of_comparison (comparison_of_charts hc hd)

open LocalSpec.Singular P202Specs.RelativeSingularChains
variable {X : TopCat.{0}} {n : ℕ}

lemma away_iff (x : X) (v : Chains ℤ X n) :
    π X {x}ᶜ n v = 0 ↔ ∀ s ∈ v.support, x ∉ range (simplexEquiv X n s) := by
  classical
  obtain ⟨e,he⟩ := P202.RelativeSingularChains.quotient_coordinates ℤ ℤ ⟨X,{x}ᶜ⟩ n
  have eq : e (π X {x}ᶜ n v) = outsideProjection ℤ ℤ ⟨X,{x}ᶜ⟩ n v := he v
  rw [← e.injective.eq_iff,eq,map_zero]
  constructor
  · rintro h s hs ⟨t,ht⟩
    let a : Outside ⟨X,{x}ᶜ⟩ n := ⟨s,fun hf => hf t ht⟩
    exact Finsupp.mem_support_iff.mp hs (DFunLike.congr_fun h a)
  · intro h
    ext a
    change v a.val = 0
    by_contra hv
    exact a.property (fun t ht => h _ (Finsupp.mem_support_iff.mpr hv) ⟨t,ht⟩)

lemma away_near [T2Space X] {x : X} {v : Chains ℤ X n} (hv : π X {x}ᶜ n v = 0) :
    ∀ᶠ y in 𝓝 x, π X {y}ᶜ n v = 0 := by
  simp_rw [away_iff]
  apply (eventually_all_finset v.support).2
  intro s hs
  exact (isCompact_range (simplexEquiv X n s).continuous).isClosed.isOpen_compl.mem_nhds
    ((away_iff x v).mp hv s hs)

lemma diff_projection (x : X) (v : Chains ℤ X (n+1)) :
    diff X {x}ᶜ n (π X {x}ᶜ (n+1) v) =
      π X {x}ᶜ n (P202Specs.SingularChains.boundary ℤ ℤ X n v) :=
  congrArg (fun g => g v) ((projection (chainFunctor ℤ ℤ) ⟨X,{x}ᶜ⟩).comm (n+1) n)

lemma relative_boundary_near [T2Space X] {x : X} {v : Chains ℤ X n}
    (hv : π X {x}ᶜ n v ∈ LinearMap.range (diff X {x}ᶜ n)) :
    ∀ᶠ y in 𝓝 x, π X {y}ᶜ n v ∈ LinearMap.range (diff X {y}ᶜ n) := by
  obtain ⟨z,hz⟩ := hv
  obtain ⟨e,he⟩ := P202.RelativeSingularChains.quotient_coordinates ℤ ℤ ⟨X,{x}ᶜ⟩ (n+1)
  obtain ⟨c,hc⟩ := P202.RelativeSingularChains.outsideProjection_surjective ℤ ℤ ⟨X,{x}ᶜ⟩ (n+1) (e z)
  have eq : π X {x}ᶜ (n+1) c = z := e.injective ((he c).trans hc)
  rw [← eq,diff_projection] at hz
  let b : Chains ℤ X n := P202Specs.SingularChains.boundary ℤ ℤ X n c
  change π X {x}ᶜ n b = _ at hz
  have hh := away_near (show π X {x}ᶜ n (b - v) = 0 by rw [map_sub,hz,sub_self])
  filter_upwards [hh] with y hy
  refine ⟨π X {y}ᶜ (n+1) c,?_⟩
  rw [diff_projection]
  rw [map_sub,sub_eq_zero] at hy
  exact hy

/-- A fixed simplex representing the class at x continues to do so
near x, even before we change the barycentric centre. -/
lemma represents_near {r : cycles (X := space W) (bd W) (n+1)}
    {x : W} {s : Simplex (space W) (n+1)} {k : ℤ} (hrep : Represents r x s k) :
    ∀ᶠ y in 𝓝 x, Represents r y s k := by
  obtain ⟨l,e,hl,he,h⟩ := hrep
  have hh : π (space W) {x}ᶜ (n+1) (l.val - e.val) ∈
      LinearMap.range (diff (space W) {x}ᶜ (n+1)) := (Submodule.Quotient.eq _).mp h
  have cl : π (space W) {x}ᶜ n
      (P202Specs.SingularChains.boundary ℤ ℤ (space W) n l.val) = 0 := l.property
  have ce : π (space W) {x}ᶜ n
      (P202Specs.SingularChains.boundary ℤ ℤ (space W) n e.val) = 0 := e.property
  filter_upwards [away_near cl, away_near ce, relative_boundary_near hh] with y h₁ h₂ h₃
  exact ⟨⟨l.val,h₁⟩,⟨e.val,h₂⟩,hl,he,(Submodule.Quotient.eq _).mpr h₃⟩


lemma local_inverse {g : W → V n} {x : W} (hx : x ∉ bd W) (hn : W.dim = n)
    (hg : ContMDiff W.model 𝓘(ℝ,V n) ∞ g)
    (hi : Function.Injective (mfderiv W.model 𝓘(ℝ,V n) g x)) :
    ∃ (p : V n → W) (U : Set (V n)), IsOpen U ∧ g x ∈ U ∧ ContinuousOn p U ∧
      p (g x) = x ∧ (∀ y ∈ U, g (p y) = y) ∧ ∀ᶠ z in 𝓝 x, p (g z) = z := by
  let e := extChartAt W.model x
  have hin := (W.model.isInteriorPoint_iff_not_isBoundaryPoint x).mpr hx
  have ht : e.target ∈ 𝓝 (e x) :=
    mem_interior_iff_mem_nhds.mp (ModelWithCorners.isInteriorPoint_iff.mp hin)
  have he : ContMDiffAt 𝓘(ℝ,V W.dim) W.model ∞ e.symm (e x) :=
    (contMDiffWithinAt_extChartAt_symm_target_self x).contMDiffAt ht
  have hl : e.symm (e x) = x := e.left_inv (mem_extChartAt_source x)
  let F := g ∘ e.symm
  have hf : ContDiffAt ℝ ∞ F (e x) := ((hg x).comp_of_eq he hl).contDiffAt
  have inj : Function.Injective (mfderiv 𝓘(ℝ,V W.dim) 𝓘(ℝ,V n) F (e x)) := by
    unfold F
    rw [mfderiv_comp_of_eq (hg.mdifferentiable (by simp) x) (he.mdifferentiableAt (by simp)) hl]
    have hgi : Function.Injective (mfderiv W.model 𝓘(ℝ,V n) g (e.symm (e x))) := by rw [hl]; exact hi
    apply hgi.comp
    rw [← mfderivWithin_of_mem_nhds (range_mem_nhds_isInteriorPoint hin),
      mfderivWithin_range_extChartAt_symm]
    exact Function.injective_id
  rw [mfderiv_eq_fderiv] at inj
  have sur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (fderiv ℝ F (e x)).toLinearMap) (by simp [V,hn])).mp inj
  let L := ContinuousLinearEquiv.ofBijective (fderiv ℝ F (e x))
    (LinearMap.ker_eq_bot.mpr inj) (LinearMap.range_eq_top.mpr sur)
  have hL : HasFDerivAt F L.toContinuousLinearMap (e x) :=
    (hf.differentiableAt (by simp)).hasFDerivAt
  let b := hf.toOpenPartialHomeomorph F hL (by simp)
  have hb : e x ∈ b.source := hf.mem_toOpenPartialHomeomorph_source hL (by simp)
  have eq : b (e x) = g x := congrArg g hl
  have inv : b.symm (g x) = e x := eq ▸ b.left_inv hb
  have mem : g x ∈ b.target := eq ▸ b.map_source hb
  let U := b.target ∩ b.symm ⁻¹' interior e.target
  have ho : IsOpen U := b.symm.isOpen_inter_preimage isOpen_interior
  refine ⟨e.symm ∘ b.symm,U,ho,⟨mem,by
    change b.symm (g x) ∈ interior e.target
    rwa [inv,mem_interior_iff_mem_nhds]⟩,?_,by simp [inv,hl],fun y hy => b.right_inv hy.1,?_⟩
  · exact (continuousOn_extChartAt_symm x).comp (b.symm.continuousOn.mono inter_subset_left)
      fun y hy => interior_subset hy.2
  · have hc : ContinuousAt e x := (contMDiffAt_extChartAt (n := ∞)).continuousAt
    filter_upwards [extChartAt_source_mem_nhds (I := W.model) x,
      hc.preimage_mem_nhds (b.open_source.mem_nhds hb)] with z hz hz'
    have eq' : b (e z) = g z := congrArg g (e.left_inv hz)
    simp only [Function.comp_apply,← eq',b.left_inv (show e z ∈ b.source from hz'),e.left_inv hz]

lemma projection_exists {m : ℕ} (hn : W.dim = n) {u : W → V m} (hu : Embedded W u)
    (x : W) (f : Frame W x) :
    ∃ P : V m →ₗ[ℝ] V n, (∀ j, P (derivative W u x (f j)) = Pi.single (Fin.cast hn j) 1) ∧
      Function.Injective (mfderiv W.model 𝓘(ℝ,V n) (P ∘ u) x) := by
  obtain ⟨R,hR⟩ := (derivative W u x).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (hu.2.2 x))
  let E := (f.reindex (finCongr hn)).equivFun
  let P := E.toLinearMap.comp R
  have e (v) : P (derivative W u x v) = E v := congrArg E (DFunLike.congr_fun hR v)
  refine ⟨P,?_,?_⟩
  · intro j
    rw [e]
    funext k
    simp [E,Finsupp.single_apply,Pi.single_apply,eq_comm]
  · let Q := P.toContinuousLinearMap
    change Function.Injective (mfderiv W.model 𝓘(ℝ,V n) (Q ∘ u) x)
    rw [mfderiv_comp x (Q.contMDiff.mdifferentiable (n := ∞) (by simp) _)
      (hu.1.mdifferentiable (by simp) _),mfderiv_eq_fderiv,Q.hasFDerivAt.fderiv]
    intro v w h'
    exact E.injective ((e v).symm.trans (h'.trans (e w)))

abbrev Delta (n : ℕ) := Convexity.StdSimplex ℝ (Fin (n+1))

def offset (t : Delta n) : V n := fun i => t.weights i.succ - 1 / ((n : ℝ)+1)

lemma offset_continuous : Continuous (offset (n := n)) := by
  apply continuous_pi
  intro i
  exact (Convexity.StdSimplex.continuous_weights_apply ℝ i.succ).sub continuous_const

lemma offset_zero : offset (Convexity.StdSimplex.barycenter : Delta n) = 0 := by
  ext j
  simp [offset,Convexity.StdSimplex.weights_barycenter_apply,one_div]

lemma small_copy (x : V n) (U : Set (V n)) (ho : IsOpen U) (hx : x ∈ U) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ t : Delta n, x + ρ • offset t ∈ U := by
  let F : ℝ × Delta n → V n := fun p => x + p.1 • offset p.2
  have hc : Continuous F :=
    continuous_const.add (continuous_fst.smul (offset_continuous.comp continuous_snd))
  have hs : ({0} : Set ℝ) ×ˢ (univ : Set (Delta n)) ⊆ F ⁻¹' U := by
    rintro ⟨r,t⟩ ⟨hr,_⟩
    change r = 0 at hr
    simpa [F,hr] using hx
  obtain ⟨D,E,hD,_,hd,he,h⟩ := generalized_tube_lemma isCompact_singleton isCompact_univ
    (ho.preimage hc) hs
  obtain ⟨ρ,hρ,hρ'⟩ := Filter.Eventually.exists (Filter.Eventually.and
    (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))
    (mem_nhdsWithin_of_mem_nhds (hD.mem_nhds (hd (mem_singleton 0)))))
  exact ⟨ρ,hρ,fun t => h (a := (ρ,t)) ⟨hρ',he (mem_univ t)⟩⟩

lemma projected_simplex {m : ℕ} (hn : W.dim = n) {u : W → V m} (hu : Embedded W u)
    (x : W) (hx : x ∉ bd W) (f : Frame W x) :
    ∃ (P : V m →ₗ[ℝ] V n) (ρ : ℝ) (s : Simplex (space W) n),
      0 < ρ ∧
      (∀ j, P (derivative W u x (f j)) = Pi.single (Fin.cast hn j) 1) ∧
      x ∈ range (simplexEquiv (space W) n s) ∧
      (∀ t j, P (u (simplexEquiv (space W) n s t) - u x) j =
        ρ * (t.weights j.succ - 1 / ((n : ℝ) + 1))) := by
  obtain ⟨P,hP,hi⟩ := projection_exists hn hu x f
  let g := P ∘ u
  have hg : ContMDiff W.model 𝓘(ℝ,V n) ∞ g := P.toContinuousLinearMap.contMDiff.comp hu.1
  obtain ⟨p,U,ho,hx',hp,hl,hr,_⟩ := local_inverse hx hn hg hi
  obtain ⟨ρ,hρ,h⟩ := small_copy (g x) U ho hx'
  let T : C(Delta n,space W) := ⟨fun t => p (g x + ρ • offset t),
    hp.comp_continuous (continuous_const.add (offset_continuous.const_smul ρ)) h⟩
  refine ⟨P,ρ,(simplexEquiv (space W) n).symm T,hρ,hP,?_⟩
  rw [Equiv.apply_symm_apply]
  constructor
  · refine ⟨Convexity.StdSimplex.barycenter,?_⟩
    change p (g x + ρ • offset _) = x
    rw [offset_zero,smul_zero,add_zero,hl]
  · intro t j
    rw [map_sub]
    change (g (p (g x + ρ • offset t)) - g x) j = _
    rw [hr _ (h t),add_sub_cancel_left]
    rfl

lemma offset_injective : Function.Injective (offset (n := n)) := by
  intro t s e
  have hs (j : Fin n) : t.weights j.succ = s.weights j.succ :=
    sub_left_inj.mp (show t.weights j.succ - 1 / ((n : ℝ)+1) = s.weights j.succ - 1 / ((n : ℝ)+1) from congrFun e j)
  have total (u : Delta n) : ∑ j, u.weights j = 1 := u.total_of_fintype
  ext j
  cases j using Fin.cases with
  | zero =>
    have eq := (total t).trans (total s).symm
    simp only [Fin.sum_univ_succ,hs] at eq
    exact add_right_cancel eq
  | succ j => exact hs j

lemma barycenter_not_face (i : Fin (n+2)) (t : Delta n) :
    faceInclusion i t ≠ Convexity.StdSimplex.barycenter := by
  intro h
  have hz : (faceInclusion i t).weights i = 0 := by
    change (t.weights.mapDomain i.succAbove) i = 0
    exact Finsupp.mapDomain_of_notMem_range _ _ (by simp)
  rw [h,Convexity.StdSimplex.weights_barycenter_apply,Fintype.card_fin] at hz
  exact (by positivity : ((↑(n+2 : ℕ) : ℝ)⁻¹) ≠ 0) hz

lemma cycle_of_center {x : X} {s : Simplex X (n+1)}
    (hc : ∀ t, simplexEquiv X (n+1) s t = x → t = Convexity.StdSimplex.barycenter)
    (k : ℤ) : Finsupp.single s k ∈ cycles (X := X) {x}ᶜ (n+1) := by
  change π X {x}ᶜ n (P202Specs.SingularChains.boundary ℤ ℤ X n (Finsupp.single s k)) = 0
  have eq : (P202Specs.SingularChains.boundary ℤ ℤ X n (Finsupp.single s k) : Chains ℤ X n) =
      ∑ i : Fin (n+2), (-1 : ℤ) ^ i.val • Finsupp.single (face i s) k :=
    P202.SingularChains.boundary_single ℤ ℤ X n s k
  rw [eq,map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [map_zsmul]
  suffices h : π X {x}ᶜ n (Finsupp.single (face i s) k) = 0 by rw [h]; exact zsmul_zero _
  apply (away_iff _ _).mpr
  intro a ha
  have he : a = face i s := Finset.mem_singleton.mp (Finsupp.support_single_subset ha)
  subst a
  rintro ⟨t,ht⟩
  rw [P202.SingularChains.simplexEquiv_face] at ht
  exact barycenter_not_face i t (hc _ ht)

lemma projection_center {m : ℕ} {u : W → V m} {x : W} {s : Simplex (space W) n}
    {P : V m →ₗ[ℝ] V n} {ρ : ℝ} (hρ : 0 < ρ)
    (ht : ∀ t j, P (u (simplexEquiv (space W) n s t) - u x) j =
        ρ * (t.weights j.succ - 1 / ((n : ℝ) + 1))) :
    ∀ t, simplexEquiv (space W) n s t = x → t = Convexity.StdSimplex.barycenter := by
  intro t he
  apply offset_injective
  rw [offset_zero]
  funext j
  have h := ht t j
  rw [he,sub_self,map_zero,Pi.zero_apply] at h
  exact (mul_eq_zero.mp h.symm).resolve_left hρ.ne'


lemma restrict_cycle {r : cycles (X := space W) (bd W) (n+1)}
    {x : W} (hx : x ∉ bd W) : r.val ∈ cycles (X := space W) {x}ᶜ (n+1) := by
  let v : Chains ℤ (space W) n := P202Specs.SingularChains.boundary ℤ ℤ (space W) n r.val
  have hv : π (space W) (bd W) n v = 0 := r.property
  change π (space W) {x}ᶜ n v = 0
  apply (away_iff x v).mpr
  obtain ⟨e,he⟩ := P202.RelativeSingularChains.quotient_coordinates ℤ ℤ ⟨space W,bd W⟩ n
  have hz : outsideProjection ℤ ℤ ⟨space W,bd W⟩ n v = 0 :=
    (he v).symm.trans ((congrArg e hv).trans e.map_zero)
  rintro s hs ⟨t,ht⟩
  let a : Outside ⟨space W,bd W⟩ n := ⟨s,fun hf => hx (ht ▸ (show simplexEquiv
    (space W) n s t ∈ bd W from hf t))⟩
  exact Finsupp.mem_support_iff.mp hs (DFunLike.congr_fun hz a)

/-- Both classes are now in the same punctured pair. -/
lemma represents_iff {r : cycles (X := space W) (bd W) (n+1)}
    {x : W} (hx : x ∉ bd W) {s : Simplex (space W) (n+1)}
    (hc : ∀ t, simplexEquiv (space W) (n+1) s t = x → t = Convexity.StdSimplex.barycenter)
    (k : ℤ) :
    Represents r x s k ↔
      cls (X := space W) (A := {x}ᶜ) (n := n+1) ⟨r.val,restrict_cycle (r := r) hx⟩ =
      cls ⟨Finsupp.single s k,cycle_of_center hc k⟩ := by
  constructor
  · rintro ⟨l,e,hl,he,h⟩
    exact (congrArg cls (Subtype.ext hl.symm)).trans (h.trans (congrArg cls (Subtype.ext he)))
  · exact fun h => ⟨_,_,rfl,rfl,h⟩

section Relative
open P202Specs.RelativeFundamentalClass.PrismLift P202.RelativeFundamentalClass.PrismLift
open P202Specs.SpheresDisks P202Specs.LocalOrientation
open HomologicalComplex
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

lemma class_eq (K : ChainComplex (ModuleCat.{0} ℤ) ℤ) (j : ℤ)
    (x y : K.X j) (hx : K.d j (j-1) x = 0) (hy : K.d j (j-1) y = 0) :
    classOf ℤ K j x hx = classOf ℤ K j y hy ↔
      ∃ b : K.X (j+1), K.d (j+1) j b = x-y := by
  let a := K.cyclesMk x (j-1) ((ComplexShape.down ℤ).next_eq' (by simp)) hx
  let c := K.cyclesMk y (j-1) ((ComplexShape.down ℤ).next_eq' (by simp)) hy
  change K.homologyπ j a = K.homologyπ j c ↔ _
  rw [← sub_eq_zero, ← map_sub]
  have he : K.iCycles j (a-c) = x-y := by
    rw [map_sub]
    exact congrArg₂ (· - ·) (K.i_cyclesMk _ _ _ hx) (K.i_cyclesMk _ _ _ hy)
  have hh := P202.CupProduct.shortComplex_homologyπ_eq_zero_iff ℤ (K.sc j) (a-c)
  change K.homologyπ j (a-c) = 0 ↔ ∃ b : K.X ((ComplexShape.down ℤ).prev j), K.d ((ComplexShape.down ℤ).prev j) j b = K.iCycles j (a-c) at hh
  rwa [(ComplexShape.down ℤ).prev_eq' (show (ComplexShape.down ℤ).Rel (j+1) j by simp),he] at hh

variable {S : Set X}
lemma quotient_cycle (z : cycles (X := X) S (n+1)) :
    (ordinary ℤ ℤ ⟨X,S⟩).d (↑(n+1 : ℕ)) ((↑(n+1 : ℕ) : ℤ)-1)
      (quotientChain ℤ ⟨X,S⟩ (n+1) z.val) = 0 := by
  rw [show (↑(n+1 : ℕ) : ℤ)-1 = n by omega, quotientChain_boundary]
  have h : π X S n (P202Specs.SingularChains.boundary ℤ ℤ X n z.val) = 0 := z.property
  exact (congrArg (ordinaryDegreeIso ℤ ℤ ⟨X,S⟩ n).inv h).trans (map_zero _)

def catClass (z : cycles (X := X) S (n+1)) :
    relativeHomology ℤ ℤ ⟨X,S⟩ (↑(n+1 : ℕ)) :=
  classOf ℤ _ _ _ (quotient_cycle z)

lemma cls_iff_catClass (z t : cycles (X := X) S (n+1)) :
    cls z = cls t ↔ catClass z = catClass t := by
  rw [catClass,catClass,class_eq]
  let P : Pair := ⟨X,S⟩
  let e := ordinaryDegreeIso ℤ ℤ P (n+1)
  let e' := ordinaryDegreeIso ℤ ℤ P (n+2)
  rw [← Nat.cast_succ]
  refine Iff.trans (Submodule.Quotient.eq (nullCycles S (n+1)) (x := z) (y := t)) ?_
  change π X S (n+1) (z.val - t.val) ∈ LinearMap.range (diff X S (n+1)) ↔ _
  rw [map_sub]
  have hd (a : (ordinary ℤ ℤ P).X (↑(n+2 : ℕ))) :
      e.hom ((ordinary ℤ ℤ P).d (↑(n+2 : ℕ)) (↑(n+1 : ℕ)) a) =
      diff X S (n+1) (e'.hom a) := by
    have q := congrArg (fun g => g (e'.hom a)) (P202.RelativeSingularChains.ordinary_boundary ℤ ℤ P (n+1))
    change e.hom ((ordinary ℤ ℤ P).d (↑(n+2 : ℕ)) (↑(n+1 : ℕ)) (e'.inv (e'.hom a))) = _ at q
    rw [← ModuleCat.comp_apply e'.hom e'.inv, Iso.hom_inv_id] at q
    exact q
  constructor
  · rintro ⟨b,hb⟩
    refine ⟨e'.inv b, (ModuleCat.mono_iff_injective e.hom).mp inferInstance ?_⟩
    rw [hd,map_sub]
    simp [e,e',P,quotientChain]
    exact hb
  · rintro ⟨b,hb⟩
    refine ⟨e'.hom b,?_⟩
    rw [← hd,hb,map_sub]
    simp [e,P,quotientChain,π]
    rfl

open P202.SpheresDisks
lemma affine_quotient (n : ℕ) (k : ℤ) :
    relativeAffineChain ℤ ℤ n k = quotientChain ℤ (simplexPair n) n (affineChain ℤ n k) := by
  apply (ModuleCat.mono_iff_injective (ordinaryDegreeIso ℤ ℤ (simplexPair n) n).hom).mp
    inferInstance
  rw [quotientChain_coordinates, relativeAffineChain, ← ModuleCat.comp_apply,
      P202.RelativeSingularChains.ordinary_degree]
  rw [ModuleCat.comp_apply,affineChainZ]
  exact congrArg (fun a => (projection (chainFunctor ℤ ℤ) (simplexPair n)).f n a)
    (congrArg (fun g => g (affineChain ℤ n k)) (ordinaryNonnegativeIso ℤ ℤ (simplex n) n).inv_hom_id)

def param (s : Simplex X n) (hs : ∀ t ∈ (simplexPair n).subspace,
    simplexEquiv X n s t ∈ S) : simplexPair n ⟶ (⟨X,S⟩ : Pair) :=
  ⟨TopCat.ofHom (simplexEquiv X n s),hs⟩

lemma param_chain (s : Simplex X n) (hs : ∀ t ∈ (simplexPair n).subspace,
    simplexEquiv X n s t ∈ S) (k : ℤ) :
    (relativeMap (ordinaryFunctor ℤ ℤ) (param s hs)).f (n : ℤ)
      (relativeAffineChain ℤ ℤ n k) = quotientChain ℤ ⟨X,S⟩ n (Finsupp.single s k) := by
  rw [affine_quotient,quotientChain_naturality]
  apply congrArg (quotientChain ℤ ⟨X,S⟩ n)
  refine (P202.SingularChains.chainMap_single ℤ ℤ (param s hs).map n (affineSimplex n) k).trans ?_
  congr 1

lemma param_class (s : Simplex X (n+1)) (hs : ∀ t ∈ (simplexPair (n+1)).subspace,
    simplexEquiv X (n+1) s t ∈ S) (k : ℤ) (hk : Finsupp.single s k ∈ cycles (X := X) S (n+1)) :
    (relativeHomologyFunctor ℤ ℤ (↑(n+1 : ℕ))).map (param s hs)
      (affineClassLinear ℤ ℤ (n+1) k) = catClass (S := S) (n := n) ⟨_,hk⟩ := by
  rw [affineClassLinear_apply]
  let f := relativeMap (ordinaryFunctor ℤ ℤ) (param s hs)
  have he := param_chain s hs k
  have hq := quotient_cycle (X := X) (S := S) (n := n) ⟨_,hk⟩
  have h' := P202.MayerVietoris.classOf_map f (↑(n+1 : ℕ)) _
    (relativeAffineChain_cycle ℤ ℤ (n+1) k) (by unfold f; rw [he]; exact hq)
  refine h'.trans ?_
  exact P202.SpheresDisks.SimplexOrientation.classOf_congr ℤ _ _ _ _ _ _ he

open P202.ComplexProjectiveRing P202Specs.ComplexProjectiveRing
abbrev RH (n : ℕ) := relativeHomologyFunctor ℤ ℤ (n : ℤ)

def shear (n : ℕ) : V n →ₗ[ℝ] V n where
  toFun v i := v i + ∑ j, v j
  map_add' v w := by ext i; simp [Finset.sum_add_distrib]; ring
  map_smul' r v := by ext i; simp [Finset.mul_sum,mul_add]

lemma shear_offset (t : Delta n) : shear n (offset t) = positiveSimplexCoordinates n t := by
  have ht := t.total_of_fintype
  rw [Fin.sum_univ_succ] at ht
  ext j
  simp [shear,offset,positiveSimplexCoordinates,Finset.sum_sub_distrib]
  field_simp
  linarith [congrArg (fun r : ℝ => ((n : ℝ)+1)*r) ht]

lemma shear_injective (n : ℕ) : Function.Injective (shear n) := by
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro v h
  have he (i) : v i = -(∑ j, v j) := eq_neg_of_add_eq_zero_left (congrFun h i)
  have hs : ∑ j, v j = 0 := by
    have ht := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => he i)
    simp at ht
    have eq : ((n : ℝ) + 1) * (∑ j, v j) = 0 := by linarith
    exact (mul_eq_zero.mp eq).resolve_left (by positivity)
  ext i
  rw [he i,hs,neg_zero,Pi.zero_apply]

lemma offset_boundary (t : Delta n) (ht : t ∈ (simplexPair n).subspace) : offset t ≠ 0 := by
  intro h
  exact positiveSimplexCoordinates_ne_zero_on_boundary n t ht
    (by rw [← shear_offset,h,map_zero])

def flat (n : ℕ) : simplexPair n ⟶ localPair (V n) 0 :=
  ⟨TopCat.ofHom ⟨offset,offset_continuous⟩, fun t ht => offset_boundary t ht⟩

lemma flat_iso (n : ℕ) : IsIso ((RH n).map (flat n)) := by
  let e := (LinearMap.linearEquivOfInjective (shear n) (shear_injective n) rfl).toContinuousLinearEquiv
  let a : localPair (V n) 0 ⟶ localPair (V n) 0 :=
    ⟨TopCat.ofHom ⟨e,e.continuous⟩, fun _ h he => h (e.injective (he.trans (map_zero e).symm))⟩
  have ha : IsIso a := by
    let b : localPair (V n) 0 ⟶ localPair (V n) 0 :=
      ⟨TopCat.ofHom ⟨e.symm,e.symm.continuous⟩, fun _ h he =>
        h (e.symm.injective (he.trans (map_zero e.symm).symm))⟩
    exact ⟨b,PairMap.ext _ _ (by ext v; exact e.symm_apply_apply v),
      PairMap.ext _ _ (by ext v; exact e.apply_symm_apply v)⟩
  have hf : flat n ≫ a = positiveRealLocalSimplex n := by
    apply PairMap.ext
    ext t
    exact shear_offset t
  have h : IsIso ((RH n).map (flat n) ≫ (RH n).map a) := by
    rw [← Functor.map_comp,hf]
    exact positiveRealLocalSimplex_isIso n _
  exact IsIso.of_isIso_comp_right _ ((RH n).map a)

lemma local_chart {g : W → V n} {x : W} (hx : x ∉ bd W) (hn : W.dim = n)
    (hg : ContMDiff W.model 𝓘(ℝ,V n) ∞ g)
    (hi : Function.Injective (mfderiv W.model 𝓘(ℝ,V n) g x)) :
    ∃ e : OpenPartialHomeomorph W (V n), x ∈ e.source ∧ ⇑e = g := by
  obtain ⟨p,U,ho,hu,hp,hl,hr,h⟩ := local_inverse hx hn hg hi
  obtain ⟨D,hD,hd,hx'⟩ := mem_nhds_iff.mp h
  let e : OpenPartialHomeomorph W (V n) := {
    toFun := g
    invFun := p
    source := D ∩ g ⁻¹' U
    target := U ∩ p ⁻¹' D
    map_source' := fun y hy => ⟨hy.2,show p (g y) ∈ D from (show p (g y) = y from hD hy.1).symm ▸ hy.1⟩
    map_target' := fun y hy => ⟨hy.2,show g (p y) ∈ U from (hr y hy.1).symm ▸ hy.1⟩
    left_inv' := fun _ hy => hD hy.1
    right_inv' := fun y hy => hr y hy.1
    open_source := hd.inter (ho.preimage hg.continuous)
    open_target := hp.isOpen_inter_preimage ho hd
    continuousOn_toFun := hg.continuous.continuousOn
    continuousOn_invFun := hp.mono inter_subset_left }
  exact ⟨e,⟨hx',hu⟩,rfl⟩

lemma chart_iso {Y : Type} [TopologicalSpace Y] [T2Space Y]
    (x : Y) (e : OpenPartialHomeomorph Y (V n)) (hx : x ∈ e.source)
    (a : V n ≃ₜ V n) (ha : a 0 = e x)
    (ht : ∀ t : Delta n, a (offset t) ∈ e.target)
    (q : simplexPair n ⟶ localPair Y x)
    (hq : ∀ t : Delta n, q.map t = e.symm (a (offset t))) :
    IsIso ((RH n).map q) := by
  let z : e.target := ⟨e x,e.map_source hx⟩
  let b : simplexPair n ⟶ localPair e.target z := {
    map := TopCat.ofHom ⟨fun t => ⟨a (offset t),ht t⟩,
      (a.continuous.comp offset_continuous).subtype_mk _⟩
    mapsTo := fun t h h' => offset_boundary t h
      (a.injective ((congrArg Subtype.val h').trans ha.symm)) }
  let j := openLocalInclusion e.target z
  let l : localPair (V n) 0 ⟶ localPair (V n) (e x) :=
    ⟨TopCat.ofHom ⟨a,a.continuous⟩,fun _ h h' => h (a.injective (h'.trans ha.symm))⟩
  have il : IsIso l := by
    let l' : localPair (V n) (e x) ⟶ localPair (V n) 0 :=
      ⟨TopCat.ofHom ⟨a.symm,a.symm.continuous⟩,fun y h h' =>
        h ((a.symm_apply_eq.mp h').trans ha)⟩
    exact ⟨l',PairMap.ext _ _ (by ext v; exact a.symm_apply_apply v),
      PairMap.ext _ _ (by ext v; exact a.apply_symm_apply v)⟩
  have ij : IsIso ((RH n).map j) :=
    P202.LocalOrientation.openLocalInclusion_isIso ℤ _ e.open_target z n
  have ib : IsIso ((RH n).map b) := by
    have he : b ≫ j = flat n ≫ l := PairMap.ext _ _ rfl
    have hh : IsIso ((RH n).map b ≫ (RH n).map j) := by
      rw [← Functor.map_comp,he,Functor.map_comp]
      have := flat_iso n
      infer_instance
    exact IsIso.of_isIso_comp_right _ ((RH n).map j)
  let k : localPair e.target z ⟶ localPair Y x :=
    ⟨TopCat.ofHom ⟨_,e.symm.isOpenEmbedding_restrict.continuous⟩,
      fun y h h' => h (e.symm.isOpenEmbedding_restrict.injective
        (h'.trans (e.left_inv hx).symm))⟩
  have ik : IsIso ((RH n).map k) := by
    have hk (w : Y) (hw : e.symm z = w) : ∀ k' : localPair e.target z ⟶ localPair Y w,
        k'.map = k.map → IsIso ((RH n).map k') := by
      subst w
      intro k' h'
      have eq : k' = openEmbeddingLocalMap _ e.symm.isOpenEmbedding_restrict z :=
        PairMap.ext _ _ h'
      rw [eq]
      exact openEmbeddingLocalMap_isIso _ e.symm.isOpenEmbedding_restrict z n
    exact hk x (e.left_inv hx) k rfl
  have eq : q = b ≫ k := PairMap.ext _ _ (by ext t; exact hq t)
  rw [eq,Functor.map_comp]
  infer_instance

open P202Specs.PrismHomotopy
variable {x : W}

def asSimplex (q : simplexPair n ⟶ localPair W x) : Simplex (space W) n :=
  (simplexEquiv (space W) n).symm q.map.hom

@[simp] lemma asSimplex_eq (q : simplexPair n ⟶ localPair W x) :
    simplexEquiv (space W) n (asSimplex q) = q.map.hom :=
  Equiv.apply_symm_apply _ _

lemma asSimplex_cycle (q : simplexPair (n+1) ⟶ localPair W x) (k : ℤ) :
    Finsupp.single (asSimplex q) k ∈ cycles (X := space W) {x}ᶜ (n+1) := by
  change π (space W) {x}ᶜ n (P202Specs.SingularChains.boundary ℤ ℤ (space W) n
    (Finsupp.single (asSimplex q) k)) = 0
  have eq : (P202Specs.SingularChains.boundary ℤ ℤ (space W) n
      (Finsupp.single (asSimplex q) k) : Chains ℤ (space W) n) =
      ∑ i : Fin (n+2), (-1 : ℤ) ^ i.val • Finsupp.single (face i (asSimplex q)) k :=
    P202.SingularChains.boundary_single ℤ ℤ _ n _ k
  rw [eq,map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [map_zsmul]
  suffices h : π (space W) {x}ᶜ n (Finsupp.single (face i (asSimplex q)) k) = 0 by
    rw [h]; exact zsmul_zero _
  apply (away_iff _ _).mpr
  intro a ha
  have he : a = face i (asSimplex q) := Finset.mem_singleton.mp (Finsupp.support_single_subset ha)
  subst a
  rintro ⟨t,ht⟩
  rw [P202.SingularChains.simplexEquiv_face,asSimplex_eq] at ht
  exact q.mapsTo (show faceInclusion i t ∈ (simplexPair (n+1)).subspace from
    (boundaryFace i t).property) ht

def localValue (r : cycles (X := space W) (bd W) (n+1)) (hx : x ∉ bd W) :
    (RH (n+1)).obj (localPair W x) :=
  catClass (X := space W) (S := {x}ᶜ) (n := n) ⟨r.val,restrict_cycle (r := r) hx⟩

lemma represents_map (r : cycles (X := space W) (bd W) (n+1)) (hx : x ∉ bd W)
    (q : simplexPair (n+1) ⟶ localPair W x) (k : ℤ) :
    Represents r x (asSimplex q) k ↔ localValue r hx =
      (RH (n+1)).map q (affineClassLinear ℤ ℤ (n+1) k) := by
  have hs : ∀ t ∈ (simplexPair (n+1)).subspace, simplexEquiv (space W) (n+1)
      (asSimplex q) t ∈ ({x}ᶜ : Set (space W)) := by
    rw [asSimplex_eq]
    exact q.mapsTo
  have eq : param (asSimplex q) hs = q := by
    apply PairMap.ext
    ext t
    change simplexEquiv (space W) (n+1) (asSimplex q) t = _
    rw [asSimplex_eq]
    rfl
  have h := param_class (asSimplex q) hs k (asSimplex_cycle q k)
  rw [eq] at h
  refine Iff.trans (b := localValue r hx = catClass (X := space W) (S := {x}ᶜ) (n := n) ⟨_,asSimplex_cycle q k⟩) ?_ ⟨fun ht => ht.trans h.symm,fun ht => ht.trans h⟩
  rw [localValue,← cls_iff_catClass]
  constructor
  · rintro ⟨l,e,hl,he,h'⟩
    exact (congrArg cls (Subtype.ext hl.symm)).trans (h'.trans (congrArg cls (Subtype.ext he)))
  · exact fun h' => ⟨_,_,rfl,rfl,h'⟩

lemma unique_read (r : cycles (X := space W) (bd W) (n+1)) (hx : x ∉ bd W)
    (q : simplexPair (n+1) ⟶ localPair W x) (hi : IsIso ((RH (n+1)).map q)) :
    ∃! k : ℤ, Represents r x (asSimplex q) k := by
  have hb := SimplexOrientation.affineClassLinear_ring_bijective ℤ (n+1)
  have h := ((asIso ((RH (n+1)).map q)).toLinearEquiv.bijective).comp hb
  obtain ⟨k,hk⟩ := h.surjective (localValue r hx)
  refine ⟨k,(represents_map r hx q k).mpr hk.symm,?_⟩
  intro l hl
  exact h.injective (((represents_map r hx q l).mp hl).symm.trans hk.symm)

lemma shift_rep {r : cycles (X := space W) (bd W) (n+1)} {k : ℤ} (hx : x ∉ bd W)
    {q q' : simplexPair (n+1) ⟶ localPair W x} (H : PairHomotopy q q')
    (h : Represents r x (asSimplex q) k) : Represents r x (asSimplex q') k := by
  have eq : (RH (n+1)).map q = (RH (n+1)).map q' :=
    (P202.PrismHomotopy.relativeHomology ℤ ℤ H _).1
  rw [represents_map r hx,← eq]
  exact (represents_map r hx q k).mp h

def front (n : ℕ) : Set (Delta n) := (simplexPair n).subspace

lemma front_closed (n : ℕ) : IsClosed (front n) := by
  have h : front n = ⋃ j : Fin (n+1), Set.ofPred (fun t : Delta n => t.weights j = 0) := by
    ext t
    rw [Set.mem_iUnion]; rfl
  rw [h]
  exact isClosed_iUnion_of_finite fun j =>
    isClosed_eq (Convexity.StdSimplex.continuous_weights_apply ℝ j) continuous_const

open unitInterval
def mix (F : W → Delta n → V n) (x y : W) (z : I × Delta n) :=
  (1-z.1.val) • F x z.2 + z.1.val • F y z.2

lemma mix_zero (F : W → Delta n → V n) (x y : W) (t : Delta n) :
    mix F x y (0,t) = F x t := by simp [mix]

lemma mix_one (F : W → Delta n → V n) (x y : W) (t : Delta n) :
    mix F x y (1,t) = F y t := by simp [mix]

lemma mix_same (F : W → Delta n → V n) (x : W) (z : I × Delta n) :
    mix F x x z = F x z.2 := by simp [mix,← add_smul]

lemma mix_near (e : OpenPartialHomeomorph W (V n)) (hx : x ∈ e.source)
    (F : W → Delta n → V n)
    (hf : ∀ t, ContinuousAt (Function.uncurry F) (x,t))
    (ht : ∀ t, F x t ∈ e.target)
    (hb : ∀ t ∈ front n, F x t ≠ e x) :
    ∀ᶠ y in 𝓝 x, ∀ z : I × Delta n, mix F x y z ∈ e.target ∧
      (z.2 ∈ front n → mix F x y z ≠ e y) := by
  suffices h : ∀ᶠ y in 𝓝 x, ∀ z ∈ (univ : Set (I × Delta n)), mix F x y z ∈ e.target ∧
      (z.2 ∈ front n → mix F x y z ≠ e y) from h.mono fun _ h z => h z trivial
  apply isCompact_univ.eventually_forall_of_forall_eventually
  intro z _
  let g : W × I × Delta n → V n := fun p => mix F x p.1 p.2
  have cg : ContinuousAt g (x,z) := by
    have c : ContinuousAt (fun p : W × I × Delta n => p.2.1.val) (x,z) := by fun_prop
    have c₁ : ContinuousAt (fun p : W × I × Delta n => F x p.2.2) (x,z) :=
      (hf z.2).comp (x := (x,z)) (g := Function.uncurry F) (f := fun p : W × I × Delta n => (x,p.2.2)) (by fun_prop)
    have c₂ : ContinuousAt (fun p : W × I × Delta n => F p.1 p.2.2) (x,z) :=
      (hf z.2).comp (x := (x,z)) (g := Function.uncurry F) (f := fun p : W × I × Delta n => (p.1,p.2.2)) (by fun_prop)
    exact (continuousAt_const.sub c).smul c₁ |>.add (c.smul c₂)
  have ht' : g (x,z) ∈ e.target := by simp [g,mix_same,ht]
  apply Filter.Eventually.and (cg.eventually (e.open_target.eventually_mem ht'))
  by_cases h : z.2 ∈ front n
  · have hn : g (x,z) ≠ e x := by simpa [g,mix_same] using hb z.2 h
    have ce : ContinuousAt (fun p : W × I × Delta n => e p.1) (x,z) :=
      (e.continuousAt hx).comp (f := Prod.fst) continuousAt_fst
    exact ((cg.ne_iff_eventually_ne ce).mp hn).mono
      fun p hp _ => hp
  · have hc : ContinuousAt (fun p : W × I × Delta n => p.2.2) (x,z) := by fun_prop
    exact (hc.eventually ((front_closed n).isOpen_compl.eventually_mem h)).mono
      fun p hp h' => (hp h').elim

def inChart (e : OpenPartialHomeomorph W (V n)) (_hx : x ∈ e.source)
    (v : Delta n → V n) (hv : Continuous v) (ht : ∀ t, v t ∈ e.target)
    (hb : ∀ t ∈ front n, v t ≠ e x) : simplexPair n ⟶ localPair W x where
  map := TopCat.ofHom ⟨fun t => e.symm (v t),e.continuousOn_invFun.comp_continuous hv ht⟩
  mapsTo := fun t h h' => hb t h ((e.right_inv (ht t)).symm.trans (congrArg e h'))

lemma moving (r : cycles (X := space W) (bd W) (n+1)) (hx : x ∉ bd W)
    (e : OpenPartialHomeomorph W (V (n+1))) (he : x ∈ e.source)
    (F : W → Delta (n+1) → V (n+1)) (c : ∀ y, Continuous (F y))
    (hf : ∀ t, ContinuousAt (Function.uncurry F) (x,t))
    (a : V (n+1) ≃ₜ V (n+1)) (ha : a 0 = e x)
    (hF : ∀ t, F x t = a (offset t)) (ht : ∀ t, F x t ∈ e.target) :
    ∃ k : ℤ, ∀ᶠ y in 𝓝 x, ∃ s : Simplex (space W) (n+1), Represents r y s k ∧
      (∀ t, simplexEquiv (space W) (n+1) s t = e.symm (F y t)) ∧
      (∀ t, F y t ∈ e.target) := by
  have hb (t) (h : t ∈ front (n+1)) : F x t ≠ e x := by
    rw [hF,← ha]
    exact fun h' => offset_boundary t h (a.injective h')
  let q := inChart e he (F x) (c x) ht hb
  have iso : IsIso ((RH (n+1)).map q) :=
    chart_iso x e he a ha (fun t => hF t ▸ ht t) q (fun t => congrArg e.symm (hF t))
  obtain ⟨k,hk,_⟩ := unique_read r hx q iso
  refine ⟨k,?_⟩
  have oi : IsOpen (W.model.interior W) := W.model.isOpen_interior (n := ∞) (by simp)
  have hx' : x ∈ W.model.interior W := (W.model.isInteriorPoint_iff_not_isBoundaryPoint x).mpr hx
  filter_upwards [represents_near hk, mix_near e he F hf ht hb,
    oi.mem_nhds hx', e.open_source.mem_nhds he] with y hy hm hi hy'
  have hyb : y ∉ bd W := (W.model.isInteriorPoint_iff_not_isBoundaryPoint y).mp hi
  have hb₀ (t) (h : t ∈ front (n+1)) : F x t ≠ e y := by
    simpa only [mix_zero] using (hm (0,t)).2 h
  have hb₁ (t) (h : t ∈ front (n+1)) : F y t ≠ e y := by
    simpa only [mix_one] using (hm (1,t)).2 h
  have ht₁ (t) : F y t ∈ e.target := by simpa only [mix_one] using (hm (1,t)).1
  let q₀ := inChart e hy' (F x) (c x) ht hb₀
  let q₁ := inChart e hy' (F y) (c y) ht₁ hb₁
  have cm : Continuous (mix F x y) := by
    have cp : Continuous (fun z : I × Delta (n+1) => z.1.val) := continuous_subtype_val.comp continuous_fst
    exact ((continuous_const.sub cp).smul ((c x).comp continuous_snd)).add
      (cp.smul ((c y).comp continuous_snd))
  let H : PairHomotopy q₀ q₁ := {
    homotopy := {
      toFun := fun z => e.symm (mix F x y z)
      continuous_toFun := e.continuousOn_invFun.comp_continuous cm (fun z => (hm z).1)
      map_zero_left := fun t => congrArg e.symm (mix_zero F x y t)
      map_one_left := fun t => congrArg e.symm (mix_one F x y t) }
    preserves := fun t v h => (hm (t,v.val)).2 v.property
      ((e.right_inv (hm (t,v.val)).1).symm.trans (congrArg e h)) }
  exact ⟨asSimplex q₁,shift_rep hyb H hy,fun t => by rw [asSimplex_eq]; rfl,ht₁⟩

open scoped Matrix
lemma projected_family {m : ℕ} (hn : W.dim = n) {u : W → V m} (hu : Embedded W u)
    (P : V m →ₗ[ℝ] V n) (U : Set W) (ho : IsOpen U) (hx : x ∈ U)
    (f : ∀ y, Frame W y) (hf : FrameOn W U f)
    (hp : ∀ j, P (derivative W u x (f x j)) = Pi.single (Fin.cast hn j) 1) :
    ∃ A : W → Matrix (Fin n) (Fin n) ℝ, ContinuousAt A x ∧ A x = 1 ∧
      ∀ y j, P (derivative W u y (f y j)) = (A y) *ᵥ Pi.single (Fin.cast hn j) 1 := by
  let A := fun y : W => Matrix.of fun i j : Fin n =>
    P (derivative W u y (f y (Fin.cast hn.symm j))) i
  refine ⟨A,?_,?_,?_⟩
  · apply continuousAt_pi.mpr
    intro i
    apply continuousAt_pi.mpr
    intro j
    let k := Fin.cast hn.symm j
    have hc : ContinuousAt (fun y => derivative W u y (f y k)) x :=
      (NormalBundles.derivCont hu id U (fun y => f y k) (hf k).continuousOn).continuousAt
        (ho.mem_nhds hx)
    exact (continuous_apply i).continuousAt.comp (P.continuous_of_finiteDimensional.continuousAt.comp hc)
  · ext i j
    simp [A,hp,Pi.single_apply,Matrix.one_apply]
  · intro y j
    ext i
    simp [A]

theorem chartConstancy : ChartConstancy := by
  intro W n m hn r u hu x hx U ho hx' f hf
  obtain ⟨P,hP,hi⟩ := projection_exists hn hu x (f x)
  have hg : ContMDiff W.model 𝓘(ℝ,V (n+2)) ∞ (P ∘ u) :=
    P.toContinuousLinearMap.contMDiff.comp hu.1
  obtain ⟨e,he,eg⟩ := local_chart hx hn hg hi
  obtain ⟨ρ,hρ,ht⟩ := small_copy (e x) e.target e.open_target (e.map_source he)
  obtain ⟨A,hA,h1,hA'⟩ := projected_family hn hu P U ho hx' f hf hP
  let F := fun (y : W) (t : Delta (n+2)) => e y + A y *ᵥ (ρ • offset t)
  have cf (y : W) : Continuous (F y) :=
    continuous_const.add (continuous_const.matrix_mulVec (offset_continuous.const_smul ρ))
  have hf' (t : Delta (n+2)) : ContinuousAt (Function.uncurry F) (x,t) := by
    have hmv : Continuous (fun p : Matrix (Fin (n+2)) (Fin (n+2)) ℝ × V (n+2) =>
        p.1 *ᵥ p.2) := continuous_fst.matrix_mulVec continuous_snd
    have ha : ContinuousAt (fun p : W × Delta (n+2) => A p.1) (x,t) :=
      hA.comp (x := (x,t)) (f := Prod.fst) continuousAt_fst
    exact ((e.continuousAt he).comp (x := (x,t)) (f := Prod.fst) continuousAt_fst).add
      (hmv.continuousAt.comp (ha.prodMk_nhds
        (((offset_continuous.const_smul ρ).comp continuous_snd).continuousAt)))
  let a : V (n+2) ≃ₜ V (n+2) :=
    (Homeomorph.smulOfNeZero ρ hρ.ne').trans (Homeomorph.addLeft (e x))
  have hxF (t) : F x t = e x + ρ • offset t := by simp [F,h1]
  obtain ⟨k,hk⟩ := moving r hx e he F cf hf' a
    (by change e x + ρ • (0 : V (n+2)) = e x; simp) hxF (fun t => hxF t ▸ ht t)
  have hd : ContinuousAt (fun y => (A y).det) x :=
    continuous_id.matrix_det.continuousAt.comp (f := A) hA
  refine ⟨k,?_⟩
  filter_upwards [hk,hd.eventually_ne (show (A x).det ≠ 0 by simp [h1]),
    e.open_source.mem_nhds he] with y hy hdet hys
  obtain ⟨s,hs,hst,hmem⟩ := hy
  let B := ((A y)⁻¹).toLin'
  have hb (v : V (n+2)) : B (A y *ᵥ v) = v := by
    simp [B,Matrix.toLin'_apply,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet)]
  refine ⟨B.comp P,ρ,s,hρ,?_,?_,?_,hs⟩
  · intro j
    rw [LinearMap.comp_apply,hA']
    exact hb _
  · refine ⟨Convexity.StdSimplex.barycenter,?_⟩
    rw [hst]
    simp [F,offset_zero,e.left_inv hys]
  · intro t j
    rw [LinearMap.comp_apply,map_sub,hst]
    have ht' : P (u (e.symm (F y t))) = F y t := by
      exact (congrFun eg (e.symm (F y t))).symm.trans (e.right_inv (hmem t))
    rw [ht',show P (u y) = e y from (congrFun eg y).symm]
    unfold F
    rw [add_sub_cancel_left,hb]
    rfl

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
abbrev originPair (n : ℕ) := localPair (V n) 0

def matrixPair (A : Mat n) (h : A.det ≠ 0) : originPair n ⟶ originPair n where
  map := TopCat.ofHom ⟨A.mulVec, (Matrix.toLin' A).continuous_of_finiteDimensional⟩
  mapsTo := fun _ hv he => hv (Matrix.mulVec_injective_of_det_ne_zero h
    (he.trans (Matrix.mulVec_zero A).symm))

def basisZ (n : ℕ) : ℤ ≃ₗ[ℤ] (RH n).obj (originPair n) :=
  letI := flat_iso n
  (LinearEquiv.ofBijective (affineClassLinear ℤ ℤ n)
    (SimplexOrientation.affineClassLinear_ring_bijective ℤ n)).trans
    (asIso ((RH n).map (flat n))).toLinearEquiv

def character (A : Mat n) : ℤ := by
  classical
  exact if h : A.det ≠ 0 then
    (basisZ n).symm ((RH n).map (matrixPair A h) (basisZ n 1)) else 0

lemma character_action (A : Mat n) (h : A.det ≠ 0) (k : ℤ) :
    (RH n).map (matrixPair A h) (basisZ n k) = basisZ n (character A * k) := by
  rw [character,dite_eq_left h,mul_comm,← smul_eq_mul,map_zsmul,LinearEquiv.apply_symm_apply,
      ← map_zsmul,← map_zsmul]
  simp

lemma character_one (n : ℕ) : character (1 : Mat n) = 1 := by
  have h : (1 : Mat n).det ≠ 0 := by simp
  have he : matrixPair (1 : Mat n) h = 𝟙 _ :=
    PairMap.ext _ _ (by ext v; exact Matrix.one_mulVec v)
  have q := character_action 1 h 1
  rw [he,(RH n).map_id, mul_one] at q
  exact (basisZ n).injective q.symm

lemma character_mul {A B : Mat n} (ha : A.det ≠ 0) (hb : B.det ≠ 0) :
    character (A * B) = character A * character B := by
  have h : (A * B).det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero ha hb
  have he : matrixPair (A * B) h = matrixPair B hb ≫ matrixPair A ha :=
    PairMap.ext _ _ (by ext v; exact (Matrix.mulVec_mulVec v A B).symm)
  have q := character_action (A*B) h 1
  rw [he,Functor.map_comp,ModuleCat.comp_apply,character_action,character_action,mul_one,mul_one] at q
  exact (basisZ n).injective q.symm

lemma character_unit {A : Mat n} (ha : A.det ≠ 0) : IsUnit (character A) := by
  have hb : (A⁻¹).det ≠ 0 := by rw [Matrix.det_nonsing_inv,Ring.inverse_eq_inv]; exact inv_ne_zero ha
  have h := character_mul ha hb
  rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ha),character_one] at h
  exact isUnit_of_mul_isUnit_left (show IsUnit (character A * character A⁻¹) by rw [← h]; exact isUnit_one)

lemma character_square {A : Mat n} (ha : A.det ≠ 0) : character (A * A) = 1 := by
  rw [character_mul ha ha,Int.isUnit_mul_self (character_unit ha)]

lemma character_transvection (t : Matrix.TransvectionStruct (Fin n) ℝ) :
    character t.toMatrix = 1 := by
  have h : (Matrix.transvection t.i t.j (t.c/2)).det ≠ 0 := by
    rw [Matrix.det_transvection_of_ne _ _ t.hij]; exact one_ne_zero
  have he := character_square h
  rw [Matrix.transvection_mul_transvection_same _ _ t.hij,add_halves] at he
  exact he

def scaleOne (i : Fin n) (c : ℝ) : Mat n :=
  Matrix.diagonal fun j => if i = j then c else 1

@[simp] lemma scale_det (i : Fin n) (c : ℝ) : (scaleOne i c).det = c := by
  simp [scaleOne,Matrix.det_diagonal]

@[simp] lemma scale_one (i : Fin n) : scaleOne i 1 = 1 := by simp [scaleOne]

lemma scale_mul (i : Fin n) (c d : ℝ) :
    scaleOne i c * scaleOne i d = scaleOne i (c*d) := by
  unfold scaleOne
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  ext j
  split <;> simp

lemma scale_character (i j : Fin n) {c : ℝ} (hc : c ≠ 0) :
    character (scaleOne i c) = character (scaleOne j c) := by
  let perm := Equiv.swap i j
  let B := perm.permMatrix ℝ
  have hb : B.det ≠ 0 := by
    have h : B * B = 1 := by
      apply Matrix.mulVec_injective
      funext v
      rw [← Matrix.mulVec_mulVec]
      simp [B,Matrix.permMatrix_mulVec,Function.comp_def,perm]
    exact left_ne_zero_of_mul (show B.det * B.det ≠ 0 by rw [← Matrix.det_mul,h]; simp)
  have he : scaleOne i c * B = B * scaleOne j c := by
    apply Matrix.mulVec_injective
    funext v
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    ext k
    simp only [B,Matrix.permMatrix_mulVec,Function.comp_apply,scaleOne,Matrix.mulVec_diagonal]
    have h : j = perm k ↔ i = k := by rw [← Equiv.symm_apply_eq]; simp [perm]
    simp [h]
  have hi : (scaleOne i c).det ≠ 0 := by simpa using hc
  have hj : (scaleOne j c).det ≠ 0 := by simpa using hc
  apply mul_right_cancel₀ (character_unit hb).ne_zero
  rw [← character_mul hi hb,he,character_mul hb hj,mul_comm]

lemma diagonal_character (i : Fin n) (D : V n) (hd : ∀ j, D j ≠ 0) (s : Finset (Fin n)) :
    character (Matrix.diagonal fun j => if j ∈ s then D j else 1) =
      character (scaleOne i (∏ j ∈ s, D j)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    let B : Mat n := Matrix.diagonal fun k => if k ∈ s then D k else 1
    have hB : B.det ≠ 0 := by
      unfold B; rw [Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.mpr fun k _ => by split; exact hd k; exact one_ne_zero
    have he : (Matrix.diagonal fun k => if k ∈ insert j s then D k else 1) =
        scaleOne j (D j) * B := by
      unfold scaleOne B
      rw [Matrix.diagonal_mul_diagonal]
      congr 1
      ext k
      by_cases hk : j = k
      · subst k; simp [hj]
      · simp [hk,Ne.symm hk]
    rw [he,character_mul (by simpa using hd j) hB,scale_character j i (hd j),
      Finset.prod_insert hj,← scale_mul,character_mul (by simpa using hd j)
        (by rw [scale_det]; exact Finset.prod_ne_zero_iff.mpr fun k _ => hd k)]
    exact congrArg _ ih

lemma character_det (i : Fin n) (A : Mat n) (ha : A.det ≠ 0) :
    character A = character (scaleOne i A.det) := by
  apply Matrix.diagonal_transvection_induction_of_det_ne_zero
    (fun B : Mat n => character B = character (scaleOne i B.det)) A ha
  · intro D hD
    rw [Matrix.det_diagonal] at *
    simpa using diagonal_character i D (fun j => Finset.prod_ne_zero_iff.mp hD j (Finset.mem_univ j))
      Finset.univ
  · intro t
    rw [character_transvection,t.det,scale_one,character_one]
  · intro B C hb hc eb ec
    rw [character_mul hb hc,eb,ec,Matrix.det_mul,← scale_mul,
      character_mul (by simpa using hb) (by simpa using hc)]

/-- Repeating the vertex with index one after the next vertex leaves
precisely two nondegenerate faces, with the same boundary sign. -/
def repeatVertex (i : Fin (n+4)) : Fin (n+3) :=
  ⟨if i.val ≤ 2 then i.val else if i.val = 3 then 1 else i.val-1,by clear * - i n; split_ifs <;> omega⟩

def vOne (n : ℕ) : Fin (n+4) := ⟨1,by clear * - n; omega⟩
def vThree (n : ℕ) : Fin (n+4) := ⟨3,by clear * - n; omega⟩
def swapPerm (n : ℕ) : Equiv.Perm (Fin (n+2)) := Equiv.swap 0 1
def swapVertices (n : ℕ) : Equiv.Perm (Fin (n+3)) := Equiv.swap (Fin.succ 0) (Fin.succ 1)

lemma omit_three (n : ℕ) : repeatVertex ∘ (vThree n).succAbove = id := by
  funext j
  apply Fin.ext
  simp only [Function.comp_apply,repeatVertex,vThree,Fin.succAbove,id_eq]
  split_ifs <;> simp_all only [Fin.val_succ,Fin.val_castSucc,Fin.lt_def] <;> omega

lemma omit_one (n : ℕ) : repeatVertex ∘ (vOne n).succAbove = swapVertices n := by
  funext j
  obtain ⟨j,hj⟩ := j
  match j with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | j+3 =>
    apply Fin.ext
    simp only [Function.comp_apply,repeatVertex,vOne,Fin.succAbove,swapVertices,
      Equiv.swap_apply_def,Fin.ext_iff,Fin.val_succ,Fin.val_castSucc,Fin.lt_def,Fin.val_zero,Fin.val_one]
    split_ifs <;> simp_all only [Fin.val_succ,Fin.val_castSucc] <;> omega

lemma omit_other (i : Fin (n+4)) (h : i ≠ vOne n) (h' : i ≠ vThree n) :
    repeatVertex i ∉ range (repeatVertex ∘ i.succAbove) := by
  rintro ⟨j,hj⟩
  have he := congrArg Fin.val hj
  have hn := i.succAbove_ne j
  clear hj
  simp only [vOne,vThree,Function.comp_apply,repeatVertex,Ne,Fin.ext_iff] at h h' he hn
  split_ifs at he <;> omega

lemma swap_offset (t : Delta (n+2)) :
    offset (t.map (swapVertices n)) = (swapPerm n).permMatrix ℝ *ᵥ offset t := by
  rw [Matrix.permMatrix_mulVec]
  ext j
  have he : swapVertices n j.succ = (swapPerm n j).succ := by
    simp only [swapVertices,swapPerm,Equiv.swap_apply_def,Fin.succ_inj,apply_ite Fin.succ]
  simp only [offset,Function.comp_apply,Convexity.StdSimplex.weights_map,← he]
  conv_lhs =>
    enter [1,2]
    rw [← Equiv.apply_symm_apply (swapVertices n) j.succ]
  rw [Finsupp.mapDomain_apply_of_injective (swapVertices n).injective]
  simp [swapVertices]

abbrev Eu (n : ℕ) := TopCat.of (V n)
def repeated (n : ℕ) : Simplex (Eu (n+2)) (n+3) :=
  (simplexEquiv _ _).symm ⟨fun t => offset (t.map repeatVertex),
    offset_continuous.comp (Convexity.StdSimplex.continuous_map ℝ repeatVertex)⟩

lemma repeated_face (i : Fin (n+4)) (t : Delta (n+2)) :
    simplexEquiv (Eu (n+2)) (n+2) (face i (repeated n)) t =
      offset (t.map (repeatVertex ∘ i.succAbove)) := by
  rw [P202.SingularChains.simplexEquiv_face,repeated,Equiv.apply_symm_apply,
    Convexity.StdSimplex.map_comp]
  rfl

lemma repeated_away (i : Fin (n+4)) (h : i ≠ vOne n) (h' : i ≠ vThree n) :
    π (Eu (n+2)) {(0 : V (n+2))}ᶜ (n+2) (Finsupp.single (face i (repeated n)) 1) = 0 := by
  apply (away_iff _ _).mpr
  intro s hs
  have e : s = face i (repeated n) := Finset.mem_singleton.mp (Finsupp.support_single_subset hs)
  subst s
  rintro ⟨t,ht⟩
  rw [repeated_face] at ht
  apply offset_boundary _ _ ht
  exact ⟨repeatVertex i,Finsupp.mapDomain_of_notMem_range _ _ (omit_other i h h')⟩

lemma repeated_boundary (n : ℕ) :
    let X := Eu (n+2)
    let S : Set X := {(0 : V (n+2))}ᶜ
    let u : Chains ℤ X (n+2) := Finsupp.single (face (vOne n) (repeated n)) 1
    let v : Chains ℤ X (n+2) := Finsupp.single (face (vThree n) (repeated n)) (-1)
    π X S (n+2) (u - v) ∈ LinearMap.range (diff X S (n+2)) := by
  intro X S u v
  let w : Chains ℤ X (n+3) := Finsupp.single (repeated n) 1
  refine ⟨-π X S (n+3) w,?_⟩
  rw [map_neg,diff_projection]
  have eq : (P202Specs.SingularChains.boundary ℤ ℤ X (n+2) w : Chains ℤ X (n+2)) =
      ∑ i : Fin (n+4), (-1 : ℤ)^i.val • Finsupp.single (face i (repeated n)) 1 :=
    P202.SingularChains.boundary_single ℤ ℤ X (n+2) _ _
  rw [eq,map_sum]
  let F (i : Fin (n+4)) := π X S (n+2)
    ((-1 : ℤ)^i.val • Finsupp.single (face i (repeated n)) 1)
  have hf : ∑ i, F i = ∑ i ∈ ({vOne n,vThree n} : Finset _), F i := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hi
    unfold F
    rw [map_zsmul,repeated_away i hi.1 hi.2]
    exact zsmul_zero _
  change -(∑ i, F i) = _
  have hne : vOne n ≠ vThree n := by simp [vOne,vThree,Fin.ext_iff]
  rw [hf,Finset.sum_pair hne]
  have h1 : (vOne n).val = 1 := rfl
  have h3 : (vThree n).val = 3 := rfl
  unfold F u v
  rw [h1,h3]
  norm_num [sub_eq_add_neg,Finsupp.single_neg]
  abel

lemma flat_face_class (s : Simplex (Eu (n+2)) (n+2))
    (q : simplexPair (n+2) ⟶ originPair (n+2))
    (h : ∀ t, simplexEquiv (Eu (n+2)) (n+2) s t = q.map t)
    (k : ℤ) (hk : Finsupp.single s k ∈ cycles (X := Eu (n+2)) {(0 : V (n+2))}ᶜ (n+2)) :
    (RH (n+2)).map q (affineClassLinear ℤ ℤ (n+2) k) =
      catClass (X := Eu (n+2)) (S := {(0 : V (n+2))}ᶜ) (n := n+1) ⟨_,hk⟩ := by
  have hs : ∀ t ∈ (simplexPair (n+2)).subspace, simplexEquiv (Eu (n+2)) (n+2) s t ∈
      ({(0 : V (n+2))}ᶜ : Set (Eu (n+2))) := by
    intro t ht
    rw [h]
    exact q.mapsTo ht
  have he : param s hs = q := PairMap.ext _ _ (by ext t j; exact congrFun (h t) j)
  have hc := param_class s hs k hk
  rw [he] at hc
  exact hc

lemma swap_det (n : ℕ) : ((swapPerm n).permMatrix ℝ).det = -1 := by
  simp [swapPerm,Matrix.det_permutation]

lemma swap_character (n : ℕ) : character ((swapPerm n).permMatrix ℝ) = -1 := by
  let A := (swapPerm n).permMatrix ℝ
  have ha : A.det ≠ 0 := by rw [swap_det]; norm_num
  let S := ({(0 : V (n+2))}ᶜ : Set (Eu (n+2)))
  let s := face (vOne n) (repeated n)
  let t := face (vThree n) (repeated n)
  have hs (z) : simplexEquiv (Eu (n+2)) (n+2) s z = A *ᵥ offset z := by
    rw [repeated_face,omit_one,swap_offset]
  have ht (z) : simplexEquiv (Eu (n+2)) (n+2) t z = offset z := by
    rw [repeated_face,omit_three,Convexity.StdSimplex.map_id]
  have cs : Finsupp.single s 1 ∈ cycles (X := Eu (n+2)) S (n+2) := by
    apply cycle_of_center
    intro z hz
    rw [hs] at hz
    apply offset_injective
    rw [offset_zero]
    exact Matrix.mulVec_injective_of_det_ne_zero ha (hz.trans (Matrix.mulVec_zero A).symm)
  have ct : Finsupp.single t (-1) ∈ cycles (X := Eu (n+2)) S (n+2) := by
    apply cycle_of_center
    intro z hz
    rw [ht] at hz
    exact offset_injective (hz.trans offset_zero.symm)
  have eq : catClass (X := Eu (n+2)) (S := S) (n := n+1) ⟨_,cs⟩ =
      catClass (X := Eu (n+2)) (S := S) (n := n+1) ⟨_,ct⟩ :=
    (cls_iff_catClass _ _).mp ((Submodule.Quotient.eq _).mpr (repeated_boundary n))
  have hx := (flat_face_class s (flat _ ≫ matrixPair A ha) hs 1 cs).trans
    (eq.trans (flat_face_class t (flat _) ht (-1) ct).symm)
  rw [Functor.map_comp,ModuleCat.comp_apply] at hx
  change (RH (n+2)).map (matrixPair A ha) (basisZ (n+2) 1) = basisZ (n+2) (-1) at hx
  rw [character_action,mul_one] at hx
  exact (basisZ (n+2)).injective hx

lemma character_sign {A : Mat (n+2)} (ha : A.det ≠ 0) :
    (character A : ℝ) = polarity A.det := by
  have pos (c : ℝ) (h : 0 < c) : character (scaleOne (0 : Fin (n+2)) c) = 1 := by
    have hd : (scaleOne (0 : Fin (n+2)) (Real.sqrt c)).det ≠ 0 := by
      rw [scale_det]; positivity
    have e := character_square hd
    rwa [scale_mul,Real.mul_self_sqrt h.le] at e
  rw [character_det 0 A ha]
  rcases ha.lt_or_gt with h|h
  · have hs : ((swapPerm n).permMatrix ℝ).det ≠ 0 := by rw [swap_det]; norm_num
    have eq := character_det 0 _ hs
    rw [swap_character,swap_det] at eq
    have he := character_mul (A := scaleOne (0 : Fin (n+2)) (-1))
      (B := scaleOne 0 (-A.det)) (by simp) (by simpa using ha)
    rw [scale_mul,neg_mul_neg,one_mul,← eq,pos _ (neg_pos.mpr h),mul_one] at he
    simp [he,polarity,h.not_gt]
  · simp [pos _ h,polarity,h]

open Convexity
def shrink (r : I) (t : Delta n) : Delta n :=
  convexCombPair (R := ℝ) (unitInterval.symm r) r (unitInterval.nonneg _)
    (unitInterval.nonneg _) (by simp) StdSimplex.barycenter t

lemma continuous_shrink : Continuous (fun z : I × Delta n => shrink z.1 z.2) := by
  rw [(StdSimplex.isEmbedding_toFun_comp_weights _ _).continuous_iff]
  apply continuous_pi
  intro i
  simp only [Function.comp_apply,shrink,unitInterval.coe_symm_eq,StdSimplex.weights_convexCombPair,
    Finsupp.coe_add,Finsupp.coe_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  fun_prop

lemma offset_shrink (r : I) (t : Delta n) :
    offset (shrink r t) = r.val • offset t := by
  ext i
  simp only [offset,shrink,unitInterval.coe_symm_eq,StdSimplex.weights_convexCombPair,
    Finsupp.coe_add,Finsupp.coe_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    StdSimplex.weights_barycenter_apply,Fintype.card_fin,Nat.cast_add,Nat.cast_one,one_div]
  ring

lemma shrink_zero (t : Delta n) : shrink 0 t = StdSimplex.barycenter := by
  apply offset_injective
  simp [offset_shrink,offset_zero]

lemma shrink_one (t : Delta n) : shrink 1 t = t := by
  apply offset_injective
  simp [offset_shrink]

lemma shrink_near {D : Set (Delta n)} (hd : D ∈ 𝓝 StdSimplex.barycenter) :
    ∃ r : I, 0 < r.val ∧ ∀ t, shrink r t ∈ D := by
  have h : ∀ᶠ r : I in 𝓝 0, ∀ t ∈ (univ : Set (Delta n)), shrink r t ∈ D := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro t _
    apply (continuous_shrink (n := n)).continuousAt.preimage_mem_nhds
    simpa [shrink_zero] using hd
  have : (𝓝[>] (0 : I)).NeBot := nhdsGT_neBot_of_exists_gt ⟨1,zero_lt_one⟩
  obtain ⟨r,hr,hr'⟩ := Filter.Eventually.exists (Filter.Eventually.and
    (eventually_mem_nhdsWithin (a := (0 : I)) (s := Ioi 0))
    (mem_nhdsWithin_of_mem_nhds h))
  exact ⟨r,hr,fun t => hr' t trivial⟩

lemma shrink_cont (r : I) : Continuous (shrink (n := n) r) := by
  have hc : Continuous (fun t : Delta n => (r,t)) := continuous_const.prodMk continuous_id
  have hh := (continuous_shrink (n := n)).comp hc
  exact hh

def shrinkPair (r : I) (hr : 0 < r.val) : simplexPair n ⟶
    localPair (Delta n) StdSimplex.barycenter where
  map := TopCat.ofHom ⟨shrink r,shrink_cont r⟩
  mapsTo := by

    intro t ht he
    have h := congrArg offset (show shrink r t = StdSimplex.barycenter from he)
    rw [offset_shrink,offset_zero] at h
    exact offset_boundary t ht ((smul_eq_zero.mp h).resolve_left hr.ne')

def interpolate (r s : I) : I := ⟨(1-s.val)*r.val+s.val,by
  constructor
  · exact add_nonneg (mul_nonneg (sub_nonneg.mpr s.property.2) r.property.1) s.property.1
  · nlinarith [s.property.2,r.property.2]⟩

lemma interpolate_pos {r : I} (hr : 0 < r.val) (s : I) : 0 < (interpolate r s).val := by
  change 0 < (1-s.val)*r.val+s.val
  nlinarith [r.property.2,s.property.1]

lemma shrink_invariant (r : I) (hr : 0 < r.val) :
    (RH n).map (shrinkPair (n := n) r hr) =
    (RH n).map (shrinkPair 1 (by norm_num)) := by
  have hc : Continuous (fun z : I × Delta n => (interpolate r z.1,z.2)) := by unfold interpolate; fun_prop
  have hh := (continuous_shrink (n := n)).comp hc
  let H : PairHomotopy (shrinkPair (n := n) r hr) (shrinkPair 1 (by norm_num)) := {
    homotopy := {
      toFun := fun z => shrink (interpolate r z.1) z.2
      continuous_toFun := hh
      map_zero_left := fun t => congrArg (fun s => shrink s t)
        (show interpolate r 0 = r by ext; simp [interpolate])
      map_one_left := fun t => congrArg (fun s => shrink s t)
        (show interpolate r 1 = 1 by ext; simp [interpolate]) }
    preserves := fun s t => (shrinkPair (interpolate r s) (interpolate_pos hr s)).mapsTo t.property }
  exact (P202.PrismHomotopy.relativeHomology ℤ ℤ H _).1

def line (s : I) (a b : V n) := (1-s.val) • a + s.val • b

lemma line_ne {a b c : V n} (hc : c ≠ 0)
    (ha : ‖a-c‖ ≤ 1/2 * ‖c‖) (hb : ‖b-c‖ ≤ 1/2 * ‖c‖) (s : I) :
    line s a b ≠ 0 := by
  intro h
  have he : (1-s.val) • (a-c) + s.val • (b-c) = -c := by
    rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul]
    unfold line at h; simp [h]
  have ht := norm_add_le ((1-s.val) • (a-c)) (s.val • (b-c))
  rw [he,norm_neg,norm_smul,norm_smul,Real.norm_of_nonneg s.property.1,
    Real.norm_of_nonneg (sub_nonneg.mpr s.property.2)] at ht
  linarith [norm_pos_iff.mpr hc,mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr s.property.2),
    mul_le_mul_of_nonneg_left hb s.property.1]

lemma line_near {g k : W → V n} {x : W} (hx : x ∉ bd W) (hn : W.dim = n)
    (hg : ContMDiff W.model 𝓘(ℝ,V n) ∞ g)
    (hk : ContMDiff W.model 𝓘(ℝ,V n) ∞ k)
    (heq : mfderiv W.model 𝓘(ℝ,V n) g x = mfderiv W.model 𝓘(ℝ,V n) k x)
    (hi : Function.Injective (mfderiv W.model 𝓘(ℝ,V n) g x)) :
    ∀ᶠ y in 𝓝 x, y ≠ x → ∀ s, line s (g y - g x) (k y - k x) ≠ 0 := by
  let e := extChartAt W.model x
  have hin := (W.model.isInteriorPoint_iff_not_isBoundaryPoint x).mpr hx
  have ht : e.target ∈ 𝓝 (e x) :=
    mem_interior_iff_mem_nhds.mp (ModelWithCorners.isInteriorPoint_iff.mp hin)
  have he : ContMDiffAt 𝓘(ℝ,V W.dim) W.model ∞ e.symm (e x) :=
    (contMDiffWithinAt_extChartAt_symm_target_self x).contMDiffAt ht
  have hl : e.symm (e x) = x := e.left_inv (mem_extChartAt_source x)
  let F := g ∘ e.symm
  have hf : ContDiffAt ℝ ∞ F (e x) := ((hg x).comp_of_eq he hl).contDiffAt
  have inj : Function.Injective (mfderiv 𝓘(ℝ,V W.dim) 𝓘(ℝ,V n) F (e x)) := by
    unfold F
    rw [mfderiv_comp_of_eq (hg.mdifferentiable (by simp) x) (he.mdifferentiableAt (by simp)) hl]
    have hgi : Function.Injective (mfderiv W.model 𝓘(ℝ,V n) g (e.symm (e x))) := by rw [hl]; exact hi
    apply hgi.comp
    rw [← mfderivWithin_of_mem_nhds (range_mem_nhds_isInteriorPoint hin),
      mfderivWithin_range_extChartAt_symm]
    exact Function.injective_id
  rw [mfderiv_eq_fderiv] at inj
  have sur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (fderiv ℝ F (e x)).toLinearMap) (by simp [V,hn])).mp inj
  let L := ContinuousLinearEquiv.ofBijective (fderiv ℝ F (e x))
    (LinearMap.ker_eq_bot.mpr inj) (LinearMap.range_eq_top.mpr sur)
  have hL : HasFDerivAt F L.toContinuousLinearMap (e x) :=
    (hf.differentiableAt (by simp)).hasFDerivAt
  have hK : HasFDerivAt (k ∘ e.symm) L.toContinuousLinearMap (e x) := by
    have eq : mfderiv 𝓘(ℝ,V W.dim) 𝓘(ℝ,V n) (k ∘ e.symm) (e x) = mfderiv 𝓘(ℝ,V W.dim) 𝓘(ℝ,V n) F (e x) := by
      unfold F
      have hed (z : W) (hz : z = x) : mfderiv W.model 𝓘(ℝ,V n) k z = mfderiv W.model 𝓘(ℝ,V n) g z := by subst z; exact heq.symm
      rw [
        mfderiv_comp_of_eq (hk.mdifferentiable (by simp) x) (he.mdifferentiableAt (by simp)) hl,
        mfderiv_comp_of_eq (hg.mdifferentiable (by simp) x) (he.mdifferentiableAt (by simp)) hl,hed _ hl]
    rw [mfderiv_eq_fderiv,mfderiv_eq_fderiv] at eq
    have eq' : fderiv ℝ (k ∘ e.symm) (e x) = fderiv ℝ F (e x) := eq
    change HasFDerivAt _ (fderiv ℝ F (e x)) _
    rw [← eq']
    exact (((hk x).comp_of_eq he hl).contDiffAt.differentiableAt (by simp)).hasFDerivAt
  have hc : ContinuousAt e x := (contMDiffAt_extChartAt (n := ∞)).continuousAt
  have hb := L.isBigO_sub_rev (𝓝 (e x)) (e x)
  have hm : e.source ∈ 𝓝 x := extChartAt_source_mem_nhds x
  filter_upwards [hm,
    hc.preimage_mem_nhds ((hL.isLittleO.trans_isBigO hb).def (show (0:ℝ)<1/2 by norm_num)),
    hc.preimage_mem_nhds ((hK.isLittleO.trans_isBigO hb).def (show (0:ℝ)<1/2 by norm_num))] with y hy ha hb'
  intro hne s
  apply line_ne (c := L (e y - e x)) _ _ _ s
  · exact (map_ne_zero_iff _ L.injective).mpr (sub_ne_zero.mpr
      (fun h => hne (e.injOn hy (mem_extChartAt_source x) h)))
  · simpa [F,hl,e.left_inv hy] using ha
  · simpa [hl,e.left_inv hy] using hb'

def chartRead (e : OpenPartialHomeomorph W (V n)) (hx : x ∈ e.source) :
    (RH n).obj (localPair W x) ⟶ (RH n).obj (originPair n) :=
  let z : e.source := ⟨x,hx⟩
  let j := openLocalInclusion e.source z
  letI : IsIso ((RH n).map j) :=
    P202.LocalOrientation.openLocalInclusion_isIso ℤ _ e.open_source z n
  let c : localPair e.source z ⟶ originPair n :=
    ⟨TopCat.ofHom ⟨fun y => e y - e x,
      e.isOpenEmbedding_restrict.continuous.sub continuous_const⟩,
      fun _y hy h => hy (e.isOpenEmbedding_restrict.injective (sub_eq_zero.mp h))⟩
  inv ((RH n).map j) ≫ (RH n).map c

def centerMap {Y : Type} [TopologicalSpace Y] (x : Y) (q : C(Delta n,Y))
    (hq : ∀ t, q t = x → t = StdSimplex.barycenter) :
    localPair (Delta n) StdSimplex.barycenter ⟶ localPair Y x :=
  ⟨TopCat.ofHom q, fun t ht h => ht (hq t h)⟩

lemma shrunk_map {Y : Type} [TopologicalSpace Y] (x : Y) (q : C(Delta n,Y))
    (hq : ∀ t, q t = x → t = StdSimplex.barycenter)
    (p : simplexPair n ⟶ localPair Y x) (hp : ∀ t, p.map t = q t)
    (r : I) (hr : 0 < r.val) :
    (RH n).map p = (RH n).map (shrinkPair r hr ≫ centerMap x q hq) := by
  rw [Functor.map_comp,shrink_invariant,← Functor.map_comp]
  congr 1
  apply PairMap.ext
  ext t
  change p.map t = q (shrink 1 t)
  rw [shrink_one,hp]

lemma line_cont (p q : Delta n → V n) (cp : Continuous p) (cq : Continuous q) :
    Continuous (fun z : I × Delta n => line z.1 (p z.2) (q z.2)) := by
  unfold line; fun_prop

lemma hom_line (p q : simplexPair n ⟶ originPair n)
    (h : ∀ t ∈ (simplexPair n).subspace, ∀ s, line s (p.map t) (q.map t) ≠ 0) :
    (RH n).map p = (RH n).map q := by
  have cp : Continuous (fun t : Delta n => (p.map t : V n)) := p.map.hom.continuous
  have cq : Continuous (fun t : Delta n => (q.map t : V n)) := q.map.hom.continuous
  have hc : Continuous (fun z : I × Delta n => line z.1 (p.map z.2) (q.map z.2)) :=
    line_cont _ _ cp cq
  let H : PairHomotopy p q := {
    homotopy := {
      toFun := fun z => line z.1 (p.map z.2) (q.map z.2)
      continuous_toFun := hc
      map_zero_left := fun t => by simp [line]
      map_one_left := fun t => by simp [line] }
    preserves := fun s t => h t t.property s }
  exact (P202.PrismHomotopy.relativeHomology ℤ ℤ H _).1

lemma chartRead_map (e : OpenPartialHomeomorph W (V n)) (hx : x ∈ e.source)
    (M : Mat n) (hm : M.det ≠ 0) (q : C(Delta n,W))
    (hq : ∀ t, q t = x → t = StdSimplex.barycenter)
    (hb : q StdSimplex.barycenter = x)
    (p : simplexPair n ⟶ localPair W x) (hp : ∀ t, p.map t = q t)
    (hl : ∀ᶠ t in 𝓝 StdSimplex.barycenter, t ≠ StdSimplex.barycenter →
      ∀ s, line s (e (q t) - e x) (M *ᵥ offset t) ≠ 0) :
    (RH n).map p ≫ chartRead e hx = (RH n).map (flat n ≫ matrixPair M hm) := by
  have hs : ∀ᶠ t in 𝓝 StdSimplex.barycenter, q t ∈ e.source :=
    q.continuous.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds (hb.symm ▸ hx))
  obtain ⟨r,hr,ht⟩ := shrink_near (hs.and hl)
  let z : e.source := ⟨x,hx⟩
  let j := openLocalInclusion e.source z
  have ij : IsIso ((RH n).map j) :=
    P202.LocalOrientation.openLocalInclusion_isIso ℤ _ e.open_source z n
  let d : simplexPair n ⟶ localPair e.source z := {
    map := TopCat.ofHom ⟨fun t => ⟨q (shrink r t),(ht t).1⟩,
      (q.continuous.comp (shrink_cont r)).subtype_mk _⟩
    mapsTo := fun t h he => (shrinkPair r hr).mapsTo h (hq _ (congrArg Subtype.val he)) }
  have he : shrinkPair r hr ≫ centerMap x q hq = d ≫ j := PairMap.ext _ _ rfl
  let a : C(Delta n,V n) := ⟨fun t => M *ᵥ offset t,
    (Matrix.toLin' M).continuous_of_finiteDimensional.comp offset_continuous⟩
  have ha : ∀ t, a t = 0 → t = StdSimplex.barycenter := by
    intro t h
    apply offset_injective
    rw [offset_zero]
    exact Matrix.mulVec_injective_of_det_ne_zero hm (h.trans (Matrix.mulVec_zero M).symm)
  rw [shrunk_map x q hq p hp r hr,he,Functor.map_comp,
    shrunk_map 0 a ha (flat n ≫ matrixPair M hm) (fun _ => rfl) r hr]
  unfold chartRead
  rw [Category.assoc,IsIso.hom_inv_id_assoc,← Functor.map_comp]
  apply hom_line
  exact fun t h => (ht t).2 ((shrinkPair r hr).mapsTo h)

lemma read_value (e : OpenPartialHomeomorph W (V (n+2))) (hx : x ∈ e.source)
    (hw : x ∉ bd W) (M : Mat (n+2)) (hm : M.det ≠ 0) {ρ : ℝ} (hr : 0 < ρ)
    (r : cycles (X := space W) (bd W) (n+2))
    (s : Simplex (space W) (n+2)) (l : ℤ) (hs : Represents r x s l)
    (q : C(Delta (n+2),W)) (eq : ∀ t, simplexEquiv (space W) (n+2) s t = q t)
    (hq : ∀ t, q t = x → t = StdSimplex.barycenter)
    (hb : q StdSimplex.barycenter = x)
    (hl : ∀ᶠ t in 𝓝 StdSimplex.barycenter, t ≠ StdSimplex.barycenter →
      ∀ a, line a (e (q t) - e x) (M *ᵥ (ρ • offset t)) ≠ 0) :
    chartRead e hx (localValue r hw) = basisZ (n+2) (character M * l) := by
  let p := shrinkPair 1 (by norm_num) ≫ centerMap x q hq
  have hp (t : Delta (n+2)) : p.map t = q t := congrArg q (shrink_one t)
  have es : asSimplex p = s := by
    apply (simplexEquiv (space W) (n+2)).injective
    rw [asSimplex_eq]
    ext t
    exact (hp t).trans (eq t).symm
  have hm' : (ρ • M).det ≠ 0 := by rw [Matrix.det_smul]; exact mul_ne_zero (pow_ne_zero _ hr.ne') hm
  have ec : character (ρ • M) = character M := by
    apply Int.cast_injective (α := ℝ)
    rw [character_sign hm',character_sign hm,Matrix.det_smul,
      NormalBundles.pol_mul (pow_ne_zero _ hr.ne') hm]
    simp [polarity,pow_pos hr]
  have ht := chartRead_map e hx (ρ • M) hm' q hq hb p hp (by
    simpa only [Matrix.smul_mulVec,Matrix.mulVec_smul] using hl)
  rw [← es,represents_map r hw] at hs
  rw [hs,← ModuleCat.comp_apply,ht,Functor.map_comp,ModuleCat.comp_apply,← ec]
  exact character_action _ hm' l

lemma projection_d {m : ℕ} (hn : W.dim = n) {u : W → V m} (hu : Embedded W u)
    (x : W) (f : Frame W x) (P : V m →ₗ[ℝ] V n)
    (hp : ∀ j, P (derivative W u x (f j)) = Pi.single (Fin.cast hn j) 1) :
    (mfderiv W.model 𝓘(ℝ,V n) (P ∘ u) x).toLinearMap =
      (f.reindex (finCongr hn)).equivFun.toLinearMap := by
  let Q := P.toContinuousLinearMap
  change (mfderiv W.model 𝓘(ℝ,V n) (Q ∘ u) x).toLinearMap = _
  rw [mfderiv_comp x (Q.contMDiff.mdifferentiable (n := ∞) (by simp) _)
    (hu.1.mdifferentiable (by simp) _),mfderiv_eq_fderiv,Q.hasFDerivAt.fderiv]
  apply f.ext
  intro j
  change P (derivative W u x (f j)) = (f.reindex (finCongr hn)).equivFun (f j)
  rw [hp]
  ext k
  simp [Finsupp.single_apply,Pi.single_apply,eq_comm]


def transition (hn : W.dim = n) (b f : Frame W x) : Mat n :=
  (f.reindex (finCongr hn)).toMatrix (b.reindex (finCongr hn))

lemma transition_det (hn : W.dim = n) (b f : Frame W x) :
    (transition hn b f).det = (f.toMatrix b).det := by
  rw [← Matrix.det_submatrix_equiv_self (finCongr hn.symm) (f.toMatrix b)]
  congr 1
  ext j k
  simp [transition,Basis.toMatrix_apply,Matrix.submatrix_apply]

lemma transition_sign (hn : W.dim = n) (b f : Frame W x) :
    polarity (transition hn b f).det = polarity (b.toMatrix f).det := by
  rw [transition_det]
  have ht := congrArg Matrix.det (f.toMatrix_mul_toMatrix_flip b)
  rw [Matrix.det_mul,Matrix.det_one] at ht
  have h := NormalBundles.pol_mul (NormalBundles.nz f b) (NormalBundles.nz b f)
  rw [ht] at h
  unfold polarity at *
  split_ifs at * <;> norm_num at *

lemma transition_d (hi : Embedding A W i) (h : A.dim = W.dim) (hn : W.dim = n)
    (x : A) (b : Frame A x) (f : Frame W (i x))
    {g : W → V n} {k : A → V n}
    (hg : ContMDiff W.model 𝓘(ℝ,V n) ∞ g)
    (hk : ContMDiff A.model 𝓘(ℝ,V n) ∞ k)
    (dg : (mfderiv W.model 𝓘(ℝ,V n) g (i x)).toLinearMap =
      (f.reindex (finCongr hn)).equivFun.toLinearMap)
    (dk : (mfderiv A.model 𝓘(ℝ,V n) k x).toLinearMap =
      (b.reindex (finCongr (h.trans hn))).equivFun.toLinearMap) :
    mfderiv A.model 𝓘(ℝ,V n) (g ∘ i) x =
    mfderiv A.model 𝓘(ℝ,V n)
      ((Matrix.toLin' (transition hn (pushFrame hi h x b) f)).toContinuousLinearMap ∘ k) x := by
  let M := transition hn (pushFrame hi h x b) f
  let L := (Matrix.toLin' M).toContinuousLinearMap
  change _ = mfderiv A.model 𝓘(ℝ,V n) (L ∘ k) x
  rw [mfderiv_comp x (hg.mdifferentiable (by simp) _) (hi.1.1.mdifferentiable (by simp) _),
    mfderiv_comp x (L.contMDiff.mdifferentiable (n := ∞) (by simp) _) (hk.mdifferentiable (by simp) _),
    mfderiv_eq_fderiv,L.hasFDerivAt.fderiv]
  refine (show ∀ a c : Tangent A x →L[ℝ] V n, a.toLinearMap = c.toLinearMap → a = c from
    fun a c h => ContinuousLinearMap.ext fun v => LinearMap.congr_fun h v) _ _ ?_
  apply b.ext
  intro j
  change (mfderiv W.model 𝓘(ℝ,V n) g (i x)).toLinearMap (tangentIso hi h x (b j)) =
    M *ᵥ ((mfderiv A.model 𝓘(ℝ,V n) k x).toLinearMap (b j))
  rw [dg,dk]
  have he : (b.reindex (finCongr (h.trans hn))).equivFun.toLinearMap (b j) =
      Pi.single (Fin.cast (h.trans hn) j) 1 := by
    ext t
    simp [Finsupp.single_apply,Pi.single_apply,eq_comm]
  erw [he,Matrix.mulVec_single_one]
  change (f.reindex (finCongr hn)).equivFun (tangentIso hi h x (b j)) = M.col (Fin.cast (h.trans hn) j)
  funext t
  simp [M,transition,Matrix.col,Basis.toMatrix_apply,pushFrame]

theorem chartChange : ChartChange := by
  intro W A n m d hn r u hu v hv i hi h x hx hw b P ρ s l hρ hp hs ht hl f k hk
  obtain ⟨Q,δ,t,hδ,hq,ht',hu',hk⟩ := hk
  let g := Q ∘ u
  let w := P ∘ v
  have hg : ContMDiff W.model 𝓘(ℝ,V (n+2)) ∞ g :=
    Q.toContinuousLinearMap.contMDiff.comp hu.1
  have hw' : ContMDiff A.model 𝓘(ℝ,V (n+2)) ∞ w :=
    P.toContinuousLinearMap.contMDiff.comp hv.1
  have dg := projection_d hn hu (i x) f Q hq
  have dw := projection_d (h.trans hn) hv x b P hp
  have ig : Function.Injective (mfderiv W.model 𝓘(ℝ,V (n+2)) g (i x)) := by
    change Function.Injective (mfderiv W.model 𝓘(ℝ,V (n+2)) (Q ∘ u) (i x)).toLinearMap
    rw [dg]
    exact (f.reindex (finCongr hn)).equivFun.injective
  obtain ⟨e,he,eg⟩ := local_chart hw hn hg ig
  let M := transition hn (pushFrame hi h x b) f
  have hm : M.det ≠ 0 := NormalBundles.nz _ _
  let a := simplexEquiv (space A) (n+2) s
  let c := simplexEquiv (space W) (n+2) t
  have ca : ∀ z, a z = x → z = StdSimplex.barycenter :=
    projection_center (W := A) (s := s) (P := P) (u := v) hρ ht
  have cc : ∀ z, c z = i x → z = StdSimplex.barycenter :=
    projection_center (W := W) (s := t) (P := Q) (u := u) hδ hu'
  obtain ⟨z,hz⟩ := hs
  obtain ⟨z',hz'⟩ := ht'
  have ba : a StdSimplex.barycenter = x := (ca z hz) ▸ hz
  have bc : c StdSimplex.barycenter = i x := (cc z' hz') ▸ hz'
  have right := read_value e he hw 1 (by simp) hδ r t k hk c (fun _ => rfl) cc bc (by
    filter_upwards with y
    intro hy p
    have eq : e (c y) - e (i x) = δ • offset y := by
      rw [eg]
      change Q (u (c y)) - Q (u (i x)) = _
      rw [← map_sub]
      exact funext (hu' y)
    rw [eq,Matrix.one_mulVec,line,← add_smul,sub_add_cancel,one_smul]
    apply smul_ne_zero hδ.ne'
    exact fun h => hy (offset_injective (h.trans offset_zero.symm)))
  have di : Function.Injective (mfderiv A.model 𝓘(ℝ,V (n+2)) (g ∘ i) x) := by
    rw [mfderiv_comp x (hg.mdifferentiable (by simp) _) (hi.1.1.mdifferentiable (by simp) _)]
    exact ig.comp (hi.1.2 x)
  have near := line_near hx (h.trans hn) (hg.comp hi.1.1)
    ((Matrix.toLin' M).toContinuousLinearMap.contMDiff.comp hw')
    (transition_d hi h hn x b f hg hw' dg dw) di
  have ha : Tendsto a (𝓝 StdSimplex.barycenter) (𝓝 x) :=
    ba ▸ a.continuous.continuousAt
  have left := read_value e he hw M hm hρ r _ l hl (i.comp a) (fun _ => rfl)
    (fun z h => ca z (hi.2.injective h)) (congrArg i ba) (by
      filter_upwards [ha.eventually near] with y hy
      intro hne p
      have eq : w (a y) - w x = ρ • offset y := by
        change P (v (a y)) - P (v x) = _
        rw [← map_sub]
        exact funext (ht y)
      rw [eg,← eq,Matrix.mulVec_sub]
      exact hy (fun h => hne (ca y h)) p)
  rw [character_one,one_mul] at right
  have hh := (basisZ (n+2)).injective (left.symm.trans right)
  have eq := congrArg (Int.cast (R := ℝ)) hh
  rw [Int.cast_mul,character_sign hm,transition_sign] at eq
  exact eq

theorem extend : SeamFundamentalSpec.extend :=
  extend_of_charts chartConstancy chartChange

end Relative
end IndexGeometry.TOP08.SeamFundamental
