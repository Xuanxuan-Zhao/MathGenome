import Mathlib.Analysis.Calculus.ContDiff.Operations
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.BundleTransport
import Mathlib.Topology.TietzeExtension
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.VectorBundle.Pullback
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.FramedSum
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.NormalBundles
import Mathlib.Tactic.Linarith
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FramedSum
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FramedCollar
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.Intersections
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.MiddleImmersion
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.OddFrame
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.OddDiskComparison
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.OddSheetOrientation
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.OddCoreUniqueness
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.OddMovieInvariance
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.DoubleTrace
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.DeckChains
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result4_A12
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.SingularChains
import Mathlib.Tactic.Abel

noncomputable section

open IndexGeometry.TOP08.OddCoreUniqueness (piOne projection Pull second intoPull pull_equivalence)
open IndexGeometry.TOP08.OddCoreUniqueness.North (absCycle same_class cycle_abs map_boundary)
open IndexGeometry.TOP08.OddDiskComparisonSpec (cone)
open private rim_unit cone_rim cone_quotient cone_eq from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.OddDiskComparison

namespace IndexGeometry.TOP08.OddMiddle.Cut
open FramedSumSpec IndexGeometry.TOP08.Geometry IntersectionSpec
open JointTopology.Homotopy.HCover.Spec P202Specs.Topology
open scoped Classical
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {X : TopCat.{0}} {A : NormalSpec.Oriented X} {m : ℕ}
  {R : NormalMapSpec.Representative m A} {b : R.M}
  {P : Space} (S : FramedSumSpec.Sphere P)

def height (x : P) : ℝ := (S.rim x).val 0

theorem height_cont : Continuous (height S) :=
  (continuous_apply _).comp (continuous_subtype_val.comp S.rim.continuous)

theorem height_bounds (x : P) : -1 ≤ height S x ∧ height S x ≤ 1 := by
  have e := (norm_le_pi_norm (S.rim x).val 0).trans (rim_unit S x).le
  rwa [Real.norm_eq_abs,abs_le] at e

variable (inj : Function.Injective S.rim)
include inj in
theorem param {Z : Type} [TopologicalSpace Z] (u : Z → E (P.dim+1))
    (hu : Continuous u) (hn : ∀ z, ‖u z‖ = 1) :
    ∃ f : C(Z,P), ∀ z, (S.rim (f z)).val = u z := by
  let d : C(Z, Disk P.dim) :=
    ⟨fun z => ⟨u z, by simp [Metric.mem_closedBall,hn]⟩,by apply Continuous.subtype_mk; exact hu⟩
  have mem (z : Z) : d z ∈ Set.range S.rim := by rw [S.boundary]; exact hn z
  choose f hf using mem
  let : CompactSpace P := S.closed.1
  have cf : Continuous f := by
    apply (S.rim.continuous.isClosedEmbedding inj).isEmbedding.continuous_iff.mpr
    rw [show S.rim ∘ f = d from funext hf]
    exact d.continuous
  exact ⟨⟨f,cf⟩,fun z => congrArg Subtype.val (hf z)⟩

def Reparam (v : ℝ → ℝ) (f : C(P,P)) : Prop :=
  ∀ x i, (S.rim (f x)).val i = if i = 0 then v (height S x) else (S.rim x).val i

include inj in
theorem adjust (v : ℝ → ℝ) (cv : Continuous v)
    (bv : ∀ s, -1 ≤ s → s ≤ 1 → -1 ≤ v s ∧ v s ≤ 1)
    (left : v (-1) = -1) (right : v 1 = 1) :
    ∃ f : C(P,P), (ContinuousMap.id P).Homotopic f ∧ Reparam S v f := by
  let w (q : Time × P) := (1-q.1.val) * height S q.2 + q.1.val * v (height S q.2)
  let u (q : Time × P) (i : Fin (P.dim+1)) := if i = 0 then w q else (S.rim q.2).val i
  have cu : Continuous u := by
    have ch := height_cont S
    apply continuous_pi
    intro i
    by_cases hi : i = 0
    · simp only [u,ite_eq_left hi,w]
      fun_prop
    · simp only [u,ite_eq_right hi]
      exact (continuous_apply i).comp (continuous_subtype_val.comp (S.rim.continuous.comp continuous_snd))
  have nu (q : Time × P) : ‖u q‖ = 1 := by
    obtain ⟨lo,hi⟩ := height_bounds S q.2
    obtain ⟨vl,vh⟩ := bv _ lo hi
    obtain ⟨t0,t1⟩ := q.1.property
    have t' := sub_nonneg.mpr t1
    apply le_antisymm
    · rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      by_cases he : i = 0
      · simp only [u,ite_eq_left he,Real.norm_eq_abs,abs_le,w]
        constructor
        · nlinarith [mul_le_mul_of_nonneg_left lo t',mul_le_mul_of_nonneg_left vl t0]
        · nlinarith [mul_le_mul_of_nonneg_left hi t',mul_le_mul_of_nonneg_left vh t0]
      · simp only [u,ite_eq_right he]
        exact (norm_le_pi_norm _ i).trans (rim_unit S _).le
    · by_contra! h
      apply (ne_of_lt ((pi_norm_lt_iff zero_lt_one).mpr ?_)) (rim_unit S q.2)
      intro i
      have sm := (pi_norm_lt_iff zero_lt_one).mp h i
      by_cases he : i = 0
      · subst i
        simp only [u,ite_true,Real.norm_eq_abs,abs_lt,w] at sm
        change ‖height S q.2‖ < 1
        rw [Real.norm_eq_abs,abs_lt]
        constructor
        · apply lt_of_le_of_ne lo
          intro e
          rw [← e,left] at sm
          linarith
        · apply lt_of_le_of_ne hi
          intro e
          rw [e,right] at sm
          linarith
      · simpa only [u,ite_eq_right he] using sm
  obtain ⟨F,hF⟩ := param S inj u cu nu
  refine ⟨⟨fun x => F (1,x),by fun_prop⟩,⟨⟨F,?_,fun _ => rfl⟩⟩,?_⟩
  · intro x
    apply inj
    apply Subtype.ext
    change (S.rim (F (0,x))).val = (S.rim x).val
    rw [hF]
    funext i
    by_cases hi : i = 0 <;> simp [u,w,hi,height]
  · intro x i
    simpa [u,w] using congrFun (hF (1,x)) i

include inj in
theorem seam :
    ∃ f : C(P,P), (∃ a : P, f.Homotopic (ContinuousMap.const P a)) ∧
      ∀ x i, (S.rim (f x)).val i = if i = 0 then 1 else (S.rim x).val i := by
  let u (q : Time × P) (i : Fin (P.dim+1)) :=
    if i = 0 then (1 : ℝ) else (1-q.1.val) * (S.rim q.2).val i
  have cu : Continuous u := by
    apply continuous_pi
    intro i
    have hi : Continuous (fun q : Time × P => (S.rim q.2).val i) :=
      (continuous_apply i).comp (continuous_subtype_val.comp (S.rim.continuous.comp continuous_snd))
    by_cases he : i = 0 <;> simp only [u,he,ite_true,ite_false] <;> fun_prop
  have nu (q : Time × P) : ‖u q‖ = 1 := by
    apply le_antisymm
    · rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      by_cases he : i = 0
      · simp [u,he]
      · simp only [u,ite_eq_right he,norm_mul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr q.1.property.2)]
        apply le_trans (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ q.1.property.1))
        rw [← Real.norm_eq_abs]
        exact (norm_le_pi_norm _ _).trans (rim_unit S _).le
    · simpa [u] using norm_le_pi_norm (u q) 0
  obtain ⟨F,hF⟩ := param S inj u cu nu
  obtain ⟨x₀⟩ : Nonempty P := by
    let y : Disk P.dim := ⟨fun _ => 1, by simp [Metric.mem_closedBall]⟩
    have h : y ∈ Set.range S.rim := by
      rw [S.boundary]
      change ‖(fun _ : Fin (P.dim+1) => (1:ℝ))‖ = 1
      simp
    exact ⟨h.choose⟩
  refine ⟨⟨fun x => F (0,x),by fun_prop⟩,⟨F (1,x₀),⟨⟨F,fun _ => rfl,?_⟩⟩⟩,?_⟩
  · intro x
    apply inj
    apply Subtype.ext
    change (S.rim (F (1,x))).val = (S.rim (F (1,x₀))).val
    rw [hF,hF]
    funext i
    simp [u]
  · intro x i
    simpa [u] using congrFun (hF (0,x)) i

def low (s : ℝ) := min 0 (2*s+1)
def high (s : ℝ) := max 0 (2*s-1)
def flat (s : ℝ) := low s + high s
def west (s : ℝ) := 2 * low s + 1
def east (s : ℝ) := 2 * high s - 1

variable {S}

theorem south {z l : Core S R b} {f : C(Disk P.dim, Disk P.dim)}
    (hl : Half z l (-1) f)
    {u v : C(P,P)} (hu : Reparam S flat u) (hv : Reparam S west v)
    (x : P) (hx : height S x < 1/2) : l.lift (v x) = z.lift (u x) := by
  apply hl.2.2
  apply Subtype.ext
  funext i
  rw [hl.1,hv,hu]
  have e : high (height S x) = 0 := max_eq_left (by linarith)
  by_cases hi : i = 0 <;> simp [hi,flat,west,e]

theorem north {z r : Core S R b} {g : C(Disk P.dim, Disk P.dim)}
    (hr : Half z r 1 g)
    {u v : C(P,P)} (hu : Reparam S flat u) (hv : Reparam S east v)
    (x : P) (hx : -1/2 < height S x) : r.lift (v x) = z.lift (u x) := by
  apply hr.2.2
  apply Subtype.ext
  funext i
  rw [hr.1,hv,hu]
  have e : low (height S x) = 0 := min_eq_left (by linarith)
  by_cases hi : i = 0 <;> simp [hi,flat,east,e]

include inj in
theorem splitting {z l r : Core S R b} {f g : C(Disk P.dim, Disk P.dim)}
    (hl : Half z l (-1) f) (hr : Half z r 1 g)
    (hmid : ∀ x y, f (S.rim x) = g (S.rim y) → l.lift x = r.lift y) :
    ∃ (Z L R' D : C(P,Total b)) (p : Total b),
      z.lift.Homotopic Z ∧ l.lift.Homotopic L ∧ r.lift.Homotopic R' ∧
      D.Homotopic (ContinuousMap.const P p) ∧
      (∀ x, height S x < 1/2 → Z x = L x ∧ D x = R' x) ∧
      ∀ x, -1/2 < height S x → Z x = R' x ∧ D x = L x := by
  obtain ⟨u,uh,hu⟩ := adjust S inj flat (by unfold flat low high; fun_prop)
    (by intro s sl sr; unfold flat low high; rw [min_def,max_def]; split_ifs <;> constructor <;> linarith)
    (by norm_num [flat,low,high]) (by norm_num [flat,low,high])
  obtain ⟨v,vh,hv⟩ := adjust S inj west (by unfold west low; fun_prop)
    (by intro s sl sr; unfold west low; rw [min_def]; split <;> constructor <;> linarith)
    (by norm_num [west,low]) (by norm_num [west,low])
  obtain ⟨w,wh,hw⟩ := adjust S inj east (by unfold east high; fun_prop)
    (by intro s sl sr; unfold east high; rw [max_def]; split <;> constructor <;> linarith)
    (by norm_num [east,high]) (by norm_num [east,high])
  obtain ⟨d,⟨p,dh⟩,hd⟩ := seam S inj
  refine ⟨z.lift.comp u,l.lift.comp v,r.lift.comp w,l.lift.comp d,l.lift p,
    (ContinuousMap.Homotopic.refl _).comp uh,(ContinuousMap.Homotopic.refl _).comp vh,
    (ContinuousMap.Homotopic.refl _).comp wh,(ContinuousMap.Homotopic.refl _).comp dh,?_,?_⟩
  · intro x hx
    refine ⟨(south hl hu hv x hx).symm,hmid _ _ ?_⟩
    apply Subtype.ext
    funext i
    rw [hl.1,hr.1,hd,hw]
    have e : high (height S x) = 0 := max_eq_left (by linarith)
    by_cases hi : i = 0 <;> simp [hi,east,e]
  · intro x hx
    refine ⟨(north hr hu hw x hx).symm,congrArg l.lift (inj ?_)⟩
    apply Subtype.ext
    funext i
    rw [hd,hv]
    have e : low (height S x) = 0 := min_eq_left (by linarith)
    simp [west,e]

open P202Specs.SingularChains P202Specs.SmallChainHomology P202Specs.SingularSubdivision

def sides (S : FramedSumSpec.Sphere P) : OpenCover (TopCat.of P) Bool where
  sets i := if i then {x | height S x < 1/2} else {x | -1/2 < height S x}
  isOpen i := by
    cases i
    · exact isOpen_lt continuous_const (height_cont S)
    · exact isOpen_lt (height_cont S) continuous_const
  covers x := by
    by_cases h : height S x < 1/2
    · exact ⟨true,h⟩
    · exact ⟨false,show -1/2 < height S x by linarith⟩

theorem same_simplex {Y : Type} [TopologicalSpace Y] {k : ℕ} (f g : C(P,Y))
    (s : Simplex (TopCat.of P) k)
    (e : ∀ x ∈ Set.range (simplexEquiv (TopCat.of P) k s), f x = g x) :
    imageChain f (Finsupp.single s (1 : ℤ)) = imageChain g (Finsupp.single s (1 : ℤ)) := by
  unfold imageChain
  rw [P202.SingularChains.chainMap_single,P202.SingularChains.chainMap_single]
  apply congrArg (fun i => Finsupp.single i (1 : ℤ))
  apply (simplexEquiv (TopCat.of Y) k).injective
  rw [P202.SingularChains.simplexEquiv_postcomp,P202.SingularChains.simplexEquiv_postcomp]
  exact ContinuousMap.ext fun t => e _ ⟨t,rfl⟩

theorem on_small {Y : Type} [TopologicalSpace Y] {Z L H D : C(P,Y)}
    (lo : ∀ x, height S x < 1/2 → Z x = L x ∧ D x = H x)
    (hi : ∀ x, -1/2 < height S x → Z x = H x ∧ D x = L x)
    {c : Cn P P.dim} (hc : IsSmall (sides S).sets c) :
    imageChain Z c + imageChain D c = imageChain L c + imageChain H c := by
  let push := fun f : C(P,Y) =>
    (((chainMap ℤ ℤ (TopCat.ofHom f)).f P.dim).hom : Cn P P.dim →ₗ[ℤ] Cn Y P.dim)
  have part (s : Simplex (TopCat.of P) P.dim) (hs : s ∈ c.support) :
      let t := Finsupp.single s (1 : ℤ)
      imageChain Z t + imageChain D t = imageChain L t + imageChain H t := by
    obtain ⟨i,sub⟩ := hc s hs
    dsimp only
    cases i with
    | true =>
      rw [same_simplex Z L s (fun x hx => (lo x (sub hx)).1),
          same_simplex D H s (fun x hx => (lo x (sub hx)).2)]
    | false =>
      rw [same_simplex Z H s (fun x hx => (hi x (sub hx)).1),
          same_simplex D L s (fun x hx => (hi x (sub hx)).2),add_comm]
  let delta := push Z + push D - (push L + push H)
  suffices delta c = 0 from sub_eq_zero.mp this
  exact SheetTransfer.on_generators delta c (fun s hs => sub_eq_zero.mpr (part s hs))

end IndexGeometry.TOP08.OddMiddle.Cut

namespace IndexGeometry.TOP08.OddMiddle
open CategoryTheory P202.Cellular
open OddMiddleSpec TOP08.Geometry Quadratic IntersectionSpec FramedSumSpec
open P202Specs.Topology JointTopology.Homotopy HCover.Spec
open P202Specs.SingularChains (chainMap boundary)
open scoped Classical
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

variable {X : TopCat.{0}} {A : NormalSpec.Oriented X} {m k : ℕ}
  {R : NormalMapSpec.Representative m A} {b : R.M}
  {F : C(Total b,Total (R.f b))} {x y : Chain R b k}

theorem kernel_add (hx : Kernel R b F x) (hy : Kernel R b F y) :
    Kernel R b F (x+y) := by
  obtain ⟨cx,u,hu⟩ := hx
  obtain ⟨cy,v,hv⟩ := hy
  constructor
  · intro i
    rw [map_add,cx i,cy i,zero_add]
  · exact ⟨u+v,by rw [map_add,hu,hv,sub_zero,sub_zero,sub_zero]; exact (map_add ((chainMap ℤ ℤ (TopCat.ofHom F)).f k).hom x y).symm⟩

theorem kernel_right (D : Pi1 R.M b → C(Total b,Total b))
    (E : Pi1 X (R.f b) → C(Total (R.f b),Total (R.f b)))
    (eq : ∀ g z, F (D g z) = E (DeckSpec.inducedAt R.f b g) (F z))
    (hx : Kernel R b F x) (a : RingAt R b) : Kernel R b F (right D x a) := by
  obtain ⟨cx,w,hw⟩ := hx
  rw [sub_zero] at hw
  let T := fun g : Pi1 R.M b => E (DeckSpec.inducedAt R.f b g⁻¹)
  unfold right Finsupp.sum
  constructor
  · intro j
    rw [map_sum]
    refine Finset.sum_eq_zero fun g _ => ?_
    rw [map_zsmul]
    have e := congrArg (fun t => ModuleCat.Hom.hom t x)
      ((chainMap ℤ ℤ (TopCat.ofHom (D g⁻¹))).comm k j)
    change _ = imageChain (D g⁻¹) (((P202Specs.SingularChains.complex ℤ ℤ
      (TopCat.of (Total b))).d k j).hom x) at e
    rw [cx j,imageChain,map_zero] at e
    exact (congrArg (fun z => a.coeff g • z) e).trans (smul_zero _)
  · refine ⟨∑ g ∈ a.coeff.support, a.coeff g • imageChain (T g) w,?_⟩
    rw [sub_zero,map_sum,imageChain,map_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [map_zsmul,map_zsmul]
    apply congrArg (fun u : Cn (Total (R.f b)) k => a.coeff g • u)
    have e : boundary ℤ ℤ _ k (imageChain (T g) w) =
        imageChain (T g) (boundary ℤ ℤ _ k w) :=
      congrArg (fun t => ModuleCat.Hom.hom t w)
        ((chainMap ℤ ℤ (TopCat.ofHom (T g))).comm (k+1) k)
    rw [e,hw]
    have ce : TopCat.ofHom F ≫ TopCat.ofHom (T g) =
        TopCat.ofHom (D g⁻¹) ≫ TopCat.ofHom F := by
      ext z
      exact (eq _ z).symm
    have p := congrArg (chainMap ℤ ℤ) ce
    rw [P202.SingularChains.chainMap_comp,P202.SingularChains.chainMap_comp] at p
    exact congrArg (fun t => (t.f k).hom x) p

theorem lift_equivariant [CWStructure R.M] [ConnectedSpace R.M] :
    ∃ F : C(Total b, Total (R.f b)), (∀ z, (F z).1 = R.f z.1) ∧
      ∀ g z, F (prepend g z) = prepend (DeckSpec.inducedAt R.f b g) (F z) := by
  obtain ⟨L,hov,eq,_⟩ := DeckChains.pathLift R.f b
  let i : C(Total b, DeckSpec.IdSpace b) :=
    ⟨fun z => ⟨(z.1,z),rfl⟩,by
      apply Continuous.subtype_mk
      exact (P202.Topology.covering_to_library ((Covering.cw R.M).2.2.2 b).2.1.1).continuous.prodMk continuous_id⟩
  let p : C(DeckSpec.Space R.f (R.f b),Total (R.f b)) :=
    ⟨fun z => z.val.2,continuous_snd.comp continuous_subtype_val⟩
  refine ⟨p.comp (L.comp i),fun z => ?_,fun g z => congrArg p (eq g (i z))⟩
  exact (L (i z)).property.symm.trans (congrArg R.f (hov (i z)))

theorem count_transport {d : RingAt R b} (hyx : homologous y x) (h : Counted R b x d) :
    Counted R b y d := by
  cases h with
  | sheet a c hc hx hd =>
    obtain ⟨s,hs⟩ := hyx
    obtain ⟨t,ht⟩ := hx
    exact .sheet a c hc ⟨s+t,by rw [map_add,hs,ht]; abel⟩ hd

/-- Descend the geometric counts to homology. Equality on the same
cycle suffices since a witness can be transported across any boundary. -/
theorem descend
    (ex : ∀ x : Chain R b k, Kernel R b F x → ∃ d, Counted R b x d)
    (unique : ∀ x : Chain R b k, Kernel R b F x → ∀ d e,
      Counted R b x d → Counted R b x e → project k d = project k e) :
    ∃ μ : Chain R b k → Q (Pi1 R.M b) k, ∀ x, Kernel R b F x →
      (∀ d, Counted R b x d → μ x = project k d) ∧
      ∀ y, Kernel R b F y → homologous x y → μ x = μ y := by
  let μ := fun x : Chain R b k =>
    if h : Kernel R b F x then project k (ex x h).choose else 0
  have value (x : Chain R b k) (hx : Kernel R b F x) (d) (hd : Counted R b x d) :
      μ x = project k d := by
    simp only [μ,dite_eq_left hx]
    exact unique x hx _ _ (ex x hx).choose_spec hd
  refine ⟨μ,fun x hx => ⟨value x hx,fun y hy hxy => ?_⟩⟩
  obtain ⟨d,hd⟩ := ex y hy
  exact (value x hx d (count_transport hxy hd)).trans (value y hy d hd).symm

section Scalar
variable {G : Type} [Group G]

theorem projected_flip (ho : Odd k) (v : Lambda G) :
    project k (-(bar v)) = project k v := by
  have h : v - epsilon G k * bar v ∈ relations G k :=
    AddSubgroup.subset_closure ⟨v,rfl⟩
  have he : epsilon G k = -1 := ho.neg_one_pow
  rw [he,neg_one_mul] at h
  exact (QuotientAddGroup.eq_iff_sub_mem.mpr h).symm

theorem projected_cross (ho : Odd k) (a b d : Lambda G) :
    project k (bar (a+b) * d * (a+b)) =
      project k (bar a * d * a) + project k (bar b * d * b) +
        project k (bar a * (d - bar d) * b) := by
  have flip := projected_flip ho (bar b * d * a)
  rw [bar_mul,bar_mul,bar_bar,← mul_assoc,map_neg] at flip
  simp only [map_add,mul_add,add_mul,mul_sub,sub_mul,map_sub]
  rw [← flip]
  abel

/-- The discrepancy between the two scalar formulas is additive.
The positive whiskers therefore suffice even for negative coefficients. -/
theorem conjugate_of_generators (ho : Odd k) (d : Lambda G) (f : Lambda G → Q G k)
    (add : ∀ a b, f (a+b) = f a + f b + project k (bar a * (d - bar d) * b))
    (gen : ∀ g : G, let a : Lambda G := MonoidAlgebra.single g 1
                    f a = project k (bar a * d * a)) :
    ∀ a, f a = project k (bar a * d * a) := by
  let δ := fun a => f a - project k (bar a * d * a)
  have ha : ∀ a b, δ (a+b) = δ a + δ b := by
    intro a b
    unfold δ
    rw [add,projected_cross ho]
    abel
  let L : Lambda G →+ Q G k := AddMonoidHom.mk' δ ha
  intro a
  suffices L a = 0 from sub_eq_zero.mp this
  induction a using MonoidAlgebra.induction_linear with
  | zero => exact map_zero _
  | add a b ia ib => rw [map_add,ia,ib,zero_add]
  | single g z =>
    have eg : L (MonoidAlgebra.single g 1) = 0 := sub_eq_zero.mpr (gen g)
    have es : MonoidAlgebra.single g z = z • (MonoidAlgebra.single g 1 : Lambda G) := by
      rw [MonoidAlgebra.smul_single,smul_eq_mul,mul_one]
    rw [es,map_zsmul,eg,smul_zero]
end Scalar

variable {D : Pi1 R.M b → C(Total b,Total b)}
  {B : Chain R b k → Chain R b k → RingAt R b}
  {μ : Chain R b k → Q (Pi1 R.M b) k}

theorem right_add (x : Chain R b k) (a r : RingAt R b) :
    right D x (a+r) = right D x a + right D x r := by
  unfold right
  rw [MonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index' (fun _ => zero_smul ℤ _) (fun _ _ _ => add_smul _ _ _)

theorem scalar_law (ho : Odd k) (laws : Laws D B) (hx : Kernel R b F x)
    (closed : ∀ a, Kernel R b F (right D x a))
    (add : ∀ y z, Kernel R b F y → Kernel R b F z →
      μ (y+z) = μ y + μ z + project k (B y z))
    (d : RingAt R b) (diag : B x x = d - bar d)
    (whisker : ∀ g : Pi1 R.M b, let a : RingAt R b := MonoidAlgebra.single g 1
                                μ (right D x a) = project k (bar a * d * a)) :
    ∀ a, μ (right D x a) = project k (bar a * d * a) := by
  apply conjugate_of_generators ho d (fun a => μ (right D x a)) _ whisker
  intro a r
  rw [right_add,add _ _ (closed a) (closed r),(laws x x hx.1 hx.1).2.2.2,diag]

open HRel.Spec P202.Topology.MappingCylinder

section Representatives
variable {P : TOP08.Geometry.Space} {S : FramedSumSpec.Sphere P}
    {h : P.dim + P.dim = R.M.dim}

theorem order_independent (a : Sheet S R b h) {v w : RingAt R b}
    (hv : DoubleCount a v) (hw : DoubleCount a w) :
    project P.dim v = project P.dim w := by
  obtain ⟨s,g,hs,gs,rfl⟩ := hv
  obtain ⟨t,l,ht,lt,rfl⟩ := hw
  let pick (r : Finset (P × P)) (p : P × P) := if p ∈ r then p else p.swap
  have st (p) (hp : p ∈ s) : pick t p ∈ t := by
    unfold pick
    split
    · assumption
    · exact ((ht p).mpr ((hs p).mp (.inl hp))).resolve_left (by assumption)
  have ts (p) (hp : p ∈ t) : pick s p ∈ s := by
    unfold pick
    split
    · assumption
    · exact ((hs p).mpr ((ht p).mp (.inl hp))).resolve_left (by assumption)
  rw [map_sum,map_sum]
  refine Finset.sum_bij' (fun p _ => pick t p) (fun p _ => pick s p) st ts ?_ ?_ ?_
  · intro p hp
    by_cases he : p ∈ t <;> simp [pick,he,hp,(gs p hp).1]
  · intro p hp
    by_cases he : p ∈ s <;> simp [pick,he,hp,(lt p hp).1]
  · intro p hp
    obtain ⟨ne,hit⟩ := (hs p).mp (.inl hp)
    by_cases he : p ∈ t
    · have eq := (HCover.simplyTransitive (a.lift p.2) (a.lift p.1) hit.symm).unique
        (gs p hp).2 (lt p he).2
      simp [pick,he,eq]
    · have ht' : p.swap ∈ t := by simpa [pick,he] using st p hp
      obtain ⟨inv,sg⟩ := Intersections.exchange R.M P b h R.o S.u a.lift p.1 p.2 (g p)
        (gs p hp).2 (a.transverse _ _ ne hit)
      have eq := (HCover.simplyTransitive (a.lift p.1) (a.lift p.2) hit).unique
        inv (lt p.swap ht').2
      simp only [pick,ite_eq_right he,Prod.fst_swap,Prod.snd_swap,← eq,sg]
      symm
      convert proj_eps (k := P.dim) (MonoidAlgebra.single (g p)
        (orientedSign h R.o S.u a.lift a.lift p.1 p.2)) using 2
      have ep : epsilon (Pi1 R.M b) P.dim = ((-1 : ℤ)^P.dim : ℤ) := by simp [epsilon]
      rw [ep,bar_single]
      rcases neg_one_pow_eq_or ℤ P.dim with e|e <;> simp [e]
end Representatives

theorem canonical_pairing [ConnectedSpace R.M] (h : k+k = R.M.dim) :
    ∃ L : Chain R b k → Chain R b k → RingAt R b,
      Laws (Intersections.deck (b := b)) L ∧ Counts h R.o L := by
  obtain ⟨d,L,act,laws,cnt,_⟩ := Intersections.comparison R.M b R.o k k h
  have e : d = Intersections.deck := funext fun g => ContinuousMap.ext (act g)
  exact ⟨L,e ▸ laws,cnt⟩

theorem closure [CWStructure X] [ConnectedSpace X] [ConnectedSpace R.M]
    (eq : ∀ g z, F (prepend g z) = prepend (DeckSpec.inducedAt R.f b g) (F z))
    (hx : Kernel R b F x) (a : RingAt R b) :
    Kernel R b F (right Intersections.deck x a) := by
  let E := fun g : Pi1 X (R.f b) =>
    (⟨prepend g,(HCover.action (b := R.f b)).2.2.2 g⟩ : C(Total (R.f b),Total (R.f b)))
  exact kernel_right Intersections.deck E eq hx a

theorem right_generator [ConnectedSpace R.M] (x : Chain R b k) (g : Pi1 R.M b) :
    right Intersections.deck x (MonoidAlgebra.single g 1) =
      imageChain (Intersections.deck g⁻¹) x := by
  simp [right]

section SphereAddition
variable {P : TOP08.Geometry.Space} {S : FramedSumSpec.Sphere P}
    {c : Cn P P.dim} {n : ℕ}

theorem hom_trans {u v w : Chain R b k} (a : homologous u v) (e : homologous v w) :
    homologous u w := by
  obtain ⟨s,hs⟩ := a
  obtain ⟨t,ht⟩ := e
  exact ⟨s+t,by rw [map_add,hs,ht]; abel⟩

theorem hom_add {u v w z : Chain R b k} (a : homologous u v) (e : homologous w z) :
    homologous (u+w) (v+z) := by
  obtain ⟨s,hs⟩ := a
  obtain ⟨t,ht⟩ := e
  exact ⟨s+t,by rw [map_add,hs,ht]; abel⟩

theorem constant_zero {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(Y,Z)) (z : Z) (hz : ∀ y, f y = z) {v : Cn Y k}
    (hk : 0 < k) (hv : cycle v) : homologous (imageChain f v) 0 := by
  cases k with
  | zero => omega
  | succ i =>
    let p := ContinuousMap.const Y (0 : ℝ)
    let q := ContinuousMap.const ℝ z
    have h : TopCat.ofHom f = TopCat.ofHom p ≫ TopCat.ofHom q := by ext y; exact hz y
    have e : imageChain f v = imageChain q (imageChain p v) := by
      unfold imageChain
      rw [h,P202.SingularChains.chainMap_comp]
      rfl
    obtain ⟨w,hw⟩ := SheetTransfer.fill_positive (imageChain p v)
      (Intersections.cycle_image p hv i)
    have ht : homologous (imageChain p v) 0 := ⟨w, by rw [hw,sub_zero]⟩
    rw [e]
    have eq : imageChain q (0 : Cn ℝ (i+1)) = 0 :=
      map_zero ((chainMap ℤ ℤ (TopCat.ofHom q)).f _).hom
    exact eq ▸ map_boundary q ht

theorem positive_copy {l a : Core S R b} (hc : cycle c) (hl : Copy a l 1 false) :
    homologous (imageChain l.lift c) (imageChain a.lift c) := by
  obtain ⟨z,f,r,⟨H,_⟩,hf,_,hr⟩ := hl
  have e : z.lift = a.lift := by
    ext x : 1
    have idf (y) : f y = y := Subtype.ext (funext fun i => by simp [hf])
    have rx := FramedCollar.rim_injective S ((hr x).1.trans (idf _))
    rw [(hr x).2,rx,inv_one]
    exact (HCover.action (b := b)).1 _
  rw [← e]
  exact Intersections.image_homologous H hc

def JoinAdd (S : FramedSumSpec.Sphere P) (R : NormalMapSpec.Representative m A)
    (b : R.M) (c : Cn P P.dim) : Prop :=
  ∀ l r z : Core S R b, Join l r z →
    homologous (imageChain z.lift c) (imageChain l.lift c + imageChain r.lift c)

theorem binary_sum (hc : cycle c) (hj : JoinAdd S R b c) (a : Fin n → Core S R b)
    (i j : Fin n) (z : Core S R b)
    (hz : SumCore a [(i,1,false),(j,1,false)] z) :
    homologous (imageChain z.lift c)
      (imageChain (a i).lift c + imageChain (a j).lift c) := by
  cases hz with
  | cons _ _ _ l r hl hr h =>
    apply hom_trans (hj l r z h)
    apply hom_add (positive_copy hc hl)
    cases hr with
    | cons _ _ _ u v hu hv h' =>
      apply hom_trans (hj u v r h')
      cases hv with
      | nil _ t p rel hconst _ =>
        have hzero := hom_trans (Intersections.image_homologous rel.choose hc)
          (constant_zero t.lift p hconst (by have := S.pos; omega) hc)
        simpa only [add_zero] using hom_add (positive_copy hc hu) hzero
end SphereAddition

/-- Geometric input to descent, at the chain level. The representatives
for each pair may be chosen on a common round sphere. -/
def GeometricCounts (R : NormalMapSpec.Representative m A) (b : R.M)
    (F : C(Total b,Total (R.f b))) {k : ℕ}
    (B : Chain R b k → Chain R b k → RingAt R b) : Prop :=
  ∀ x y : Chain R b k, Kernel R b F x → Kernel R b F y → ∃ d,
    Counted R b x d ∧ B x x = d + epsilon _ k * bar d ∧
    (∀ g : Pi1 R.M b, let a : RingAt R b := MonoidAlgebra.single g 1
                      ∃ v, Counted R b (right Intersections.deck x a) v ∧
                        project k v = project k (bar a * d * a)) ∧
    ∃ e v, Counted R b y e ∧ Counted R b (x+y) v ∧
      project k v = project k (d+e+B x y)

def Independent (R : NormalMapSpec.Representative m A) (b : R.M)
    (F : C(Total b,Total (R.f b))) (k : ℕ) : Prop :=
  ∀ x : Chain R b k, Kernel R b F x → ∀ d e,
    Counted R b x d → Counted R b x e → project k d = project k e

theorem of_counts [CWStructure X] [ConnectedSpace X] [ConnectedSpace R.M]
    (hk : 3 ≤ k) (ho : Odd k) (conn : relativeConnected k (Set.range (bottom R.f)))
    (cov : ∀ z, (F z).1 = R.f z.1)
    (eq : ∀ g z, F (prepend g z) = prepend (DeckSpec.inducedAt R.f b g) (F z))
    {h : k+k = R.M.dim}
    (laws : Laws Intersections.deck B) (count : Counts h R.o B)
    (geom : GeometricCounts R b F B) (indep : Independent R b F k) : Result R b k := by
  have ex (x : Chain R b k) (hx : Kernel R b F x) : ∃ d, Counted R b x d := by
    obtain ⟨d,hd,_⟩ := geom x x hx hx
    exact ⟨d,hd⟩
  obtain ⟨μ,hm⟩ := descend ex indep
  have plus (x y : Chain R b k) (hx : Kernel R b F x) (hy : Kernel R b F y) :
      μ (x+y) = μ x + μ y + project k (B x y) := by
    obtain ⟨d,hd,_,_,e,v,he,hv,ev⟩ := geom x y hx hy
    rw [(hm _ (kernel_add hx hy)).1 v hv,ev,map_add,map_add,(hm _ hx).1 d hd,(hm _ hy).1 e he]
  refine ⟨piOne hk conn b,F,Intersections.deck,h,B,μ,cov,eq,fun _ _ => rfl,laws,count,?_⟩
  intro x hx
  obtain ⟨v,hv,diag,wh,_⟩ := geom x x hx hx
  have val := (hm _ hx).1 v hv
  have ep : epsilon (Pi1 R.M b) k = -1 := ho.neg_one_pow
  have diagonal (d) (hd : μ x = project k d) : B x x = d - bar d := by
    obtain ⟨s,hs,_⟩ := symmetrizeProof (Pi1 R.M b) k
    rw [diag,← hs,← val,hd,hs,ep,neg_one_mul,sub_eq_add_neg]
  have stable := closure eq hx
  refine ⟨⟨v,hv⟩,(hm _ hx).1,(hm _ hx).2,diagonal,
    fun y hy => ⟨kernel_add hx hy,plus x y hx hy⟩,fun a => ⟨stable a,?_⟩⟩
  intro d hd
  have law := scalar_law ho laws hx stable plus v (diagonal v val)
    (fun g => by
      obtain ⟨w,hw,ew⟩ := wh g
      exact ((hm _ (stable _)).1 _ hw).trans ew) a
  obtain ⟨C,hC⟩ := descentProof (Pi1 R.M b) k a
  rw [law,← hC,← val,hd,hC]

section Computation
variable {P : TOP08.Geometry.Space} {S : FramedSumSpec.Sphere P}
    {c : Cn P P.dim} {h : P.dim + P.dim = R.M.dim}
    {L : Chain R b P.dim → Chain R b P.dim → RingAt R b}

theorem reverse_hom {u v : Chain R b k} (e : homologous u v) : homologous v u := by
  obtain ⟨t,ht⟩ := e
  exact ⟨-t,by rw [map_neg,ht,neg_sub]⟩

/-- Homology of the boundary of a disk cut in two. After reparametrizing
all three spheres, each small simplex sees one outer sheet and one copy
of the shared face. The extra face factors through a contractible disk. -/
theorem join_add (hc : cycle c) : JoinAdd S R b c := by
  intro a e out hjoin
  obtain ⟨z,l,r,f,g,hz,hl,hr,hmid,ha,he⟩ := hjoin
  obtain ⟨Z,L,H,D,p,uz,ul,ur,ud,lo,hi⟩ :=
    Cut.splitting (FramedCollar.rim_injective S) hl hr hmid
  obtain ⟨t,ht,ct,tc⟩ := SheetTransfer.small_cycle (Cut.sides S) hc
  have outer : homologous (imageChain out.lift c) (imageChain Z t) :=
    hom_trans (Intersections.image_homologous (hz.choose.trans uz.some) hc)
      (reverse_hom (map_boundary Z tc))
  have left : homologous (imageChain L t) (imageChain a.lift c) :=
    hom_trans (map_boundary L tc)
      (Intersections.image_homologous (ul.some.symm.trans ha.choose) hc)
  have right : homologous (imageChain H t) (imageChain e.lift c) :=
    hom_trans (map_boundary H tc)
      (Intersections.image_homologous (ur.some.symm.trans he.choose) hc)
  have seam : homologous (imageChain D t) 0 :=
    hom_trans (Intersections.image_homologous ud.some ct)
      (constant_zero _ p (fun _ => rfl) (by have := S.pos; omega) ct)
  have both := hom_add outer (reverse_hom seam)
  rw [add_zero,Cut.on_small lo hi ht] at both
  exact hom_trans both (hom_add left right)

theorem single_sum (hc : cycle c) (hj : JoinAdd S R b c)
    (a : Core S R b) (g : Pi1 R.M b) (z : Core S R b)
    (hz : SumCore (fun _ : Fin 1 => a) [(0,g,false)] z) :
    homologous (imageChain z.lift c) (imageChain (Intersections.deck g⁻¹) (imageChain a.lift c)) := by
  cases hz with
  | cons _ _ _ l r hl hr h' =>
    apply hom_trans (hj l r z h')
    cases hr with
    | nil _ t p rel hconst _ =>
      have hzero := hom_trans (Intersections.image_homologous rel.choose hc)
        (constant_zero t.lift p hconst (by have := S.pos; omega) hc)
      obtain ⟨u,f,j,⟨H,_⟩,hf,_,hj'⟩ := hl
      have e : TopCat.ofHom u.lift = TopCat.ofHom a.lift ≫ TopCat.ofHom (Intersections.deck g⁻¹) := by
        ext x
        have idf (y) : f y = y := Subtype.ext (funext fun i => by simp [hf])
        have jx := FramedCollar.rim_injective S ((hj' x).1.trans (idf _))
        exact (hj' x).2.trans (congrArg (fun y => prepend g⁻¹ (a.lift y)) jx)
      have eq : imageChain u.lift c = imageChain (Intersections.deck g⁻¹) (imageChain a.lift c) := by
        unfold imageChain
        rw [e,P202.SingularChains.chainMap_comp]
        rfl
      rw [← eq]
      simpa only [add_zero] using hom_add (Intersections.image_homologous H hc) hzero

open SheetCharts (innerChart)

theorem evaluated [ConnectedSpace R.M] (a : Sheet S R b h) (hc : cycle c)
    (wc : ∀ x, Weight c x (innerChart x) (chartSign S.u x))
    (laws : Laws Intersections.deck L) (cnt : Counts h R.o L)
    {x : Chain R b P.dim} (hx : cycle x) (ha : homologous x (imageChain a.lift c)) :
    ∃ d, DoubleCount a d ∧ L x x = d + epsilon _ P.dim * bar d := by
  obtain ⟨d,hd⟩ := FramedSum.hasDoubleCount a
  have hi := Intersections.cycle_image a.lift hc
  rw [(laws _ _ hx hx).1 _ _ hi hi ha ha]
  exact ⟨d,hd,FramedSum.diagonal hc wc laws cnt a hd⟩

theorem geometric [ConnectedSpace R.M]
    (hc : cycle c) (wc : ∀ x, Weight c x (innerChart x) (chartSign S.u x))
    (laws : Laws Intersections.deck L) (cnt : Counts h R.o L)
    (hj : JoinAdd S R b c)
    (x y : Chain R b P.dim) (hx : Kernel R b F x) (hy : Kernel R b F y)
    (rep : ∀ z : Chain R b P.dim, z = x ∨ z = y →
      ∃ a : Sheet S R b h, homologous z (imageChain a.lift c)) :
    ∃ d, Counted R b x d ∧ L x x = d + epsilon _ P.dim * bar d ∧
    (∀ g : Pi1 R.M b, let u : RingAt R b := MonoidAlgebra.single g 1
                      ∃ v, Counted R b (right Intersections.deck x u) v ∧
                        project P.dim v = project P.dim (bar u * d * u)) ∧
    ∃ e v, Counted R b y e ∧ Counted R b (x+y) v ∧
      project P.dim v = project P.dim (d+e+L x y) := by
  have fund : Fundamental P S c :=
    ⟨hc,fun x => ⟨innerChart x,Filter.Eventually.of_forall (fun _ => rfl),wc x⟩⟩
  obtain ⟨a,ha⟩ := rep x (.inl rfl)
  obtain ⟨d,hd,diag⟩ := evaluated a hc wc laws cnt hx.1 ha
  refine ⟨d,.sheet a c fund ha hd,diag,?_,?_⟩
  · intro g
    obtain ⟨M,_,_,_,rows⟩ := FramedSum.realization R b P S h 1 (fun _ => a) (fun _ => d) (fun _ => hd)
    obtain ⟨o,_,core,ds,_⟩ := rows 1 (fun _ => [(0,g,false)])
    obtain ⟨v,hv,ev⟩ := ds 0
    have he := single_sum hc hj a.toCore g (o 0).toCore (core 0)
    refine ⟨v,.sheet (o 0) c fund ?_ hv,?_⟩
    · rw [right_generator]
      exact hom_trans (map_boundary _ ha) (reverse_hom he)
    · simpa [doubles,crossTerms,coeff] using ev
  · obtain ⟨r,hr⟩ := rep y (.inr rfl)
    obtain ⟨e,he,_⟩ := evaluated r hc wc laws cnt hy.1 hr
    let sheets : Fin 2 → Sheet S R b h := ![a,r]
    let vals : Fin 2 → RingAt R b := ![d,e]
    have ds : ∀ i, DoubleCount (sheets i) (vals i) := by
      intro i
      fin_cases i
      · exact hd
      · exact he
    obtain ⟨M,_,_,push,rows⟩ := FramedSum.realization R b P S h 2 sheets vals ds
    obtain ⟨q,hq,cross⟩ := push 0 1
    have hit := hom_trans hr (Intersections.image_homologous hq.choose.symm hc)
    have paired := (laws x y hx.1 hy.1).1 _ _ (Intersections.cycle_image a.lift hc)
      (Intersections.cycle_image q.lift hc) ha hit
    have mix : M 0 1 = L x y :=
      (paired.trans (FramedSum.crossing hc wc cnt a q cross)).symm
    obtain ⟨o,_,core,sums,_⟩ := rows 1 (fun _ => [(0,1,false),(1,1,false)])
    obtain ⟨v,hv,ev⟩ := sums 0
    have he' := binary_sum hc hj (fun i => (sheets i).toCore) 0 1 (o 0).toCore (core 0)
    refine ⟨e,v,.sheet r c fund hr he,.sheet (o 0) c fund ?_ hv,?_⟩
    · exact hom_trans (hom_add ha hr) (reverse_hom he')
    · rw [FramedSum.two_doubles,mix] at ev
      exact ev
end Computation

/-- Representatives of each pair of kernel classes on one oriented sphere.
Independence will also compare sheets on different parameter spheres. -/
def SphereInput (R : NormalMapSpec.Representative m A) (b : R.M)
    (F : C(Total b,Total (R.f b))) (k : ℕ) : Prop :=
  ∀ x y : Chain R b k, Kernel R b F x → Kernel R b F y →
  ∃ (P : TOP08.Geometry.Space) (S : FramedSumSpec.Sphere P)
    (c : Cn P P.dim) (h : P.dim + P.dim = R.M.dim),
    ∃ dim : P.dim = k, cycle c ∧
    (∀ x, Weight c x (SheetCharts.innerChart x) (chartSign S.u x)) ∧
    ∀ z : Chain R b k, z = x ∨ z = y →
      ∃ a : Sheet S R b h, homologous z (dim ▸ imageChain a.lift c)

theorem from_spheres [CWStructure X] [ConnectedSpace X] [ConnectedSpace R.M]
    (hk : 3 ≤ k) (ho : Odd k) (conn : relativeConnected k (Set.range (bottom R.f)))
    (cov : ∀ z, (F z).1 = R.f z.1)
    (eq : ∀ g z, F (prepend g z) = prepend (DeckSpec.inducedAt R.f b g) (F z))
    (sp : SphereInput R b F k) (indep : Independent R b F k) : Result R b k := by
  have h : k+k = R.M.dim := by
    have hz : Kernel R b F (0 : Chain R b k) := by
      refine ⟨fun j => map_zero _,0,?_⟩
      simp [imageChain]
    obtain ⟨P,_,_,h,dim,_⟩ := sp 0 0 hz hz
    rwa [dim] at h
  obtain ⟨L,laws,cnt⟩ := canonical_pairing (R := R) (b := b) h
  refine of_counts hk ho conn cov eq laws cnt ?_ indep
  intro x y hx hy
  obtain ⟨P,S,c,h',rfl,hc,wc,rep⟩ := sp x y hx hy
  exact geometric hc wc laws cnt (join_add hc) x y hx hy rep

end IndexGeometry.TOP08.OddMiddle

namespace IndexGeometry.TOP08.OddMiddle
open CategoryTheory P202.Cellular OddMiddleSpec IntersectionSpec P202Specs.Topology
open JointTopology.Homotopy HCover.Spec
open P202Specs.SingularChains (chainMap boundary)
set_option backward.isDefEq.respectTransparency false
variable {X : TopCat.{0}} {A : NormalSpec.Oriented X} {m k : ℕ}
section Pullback
open PDSpec (degreeOne)

theorem abs_bounds {Y : Type} [TopologicalSpace Y] {y : Cn Y k} (hy : cycle y)
    (h : homologous y 0) : PDSpec.cls (absCycle hy) = 0 := by
  obtain ⟨v,hv⟩ := h
  rw [sub_zero] at hv
  apply (Submodule.Quotient.mk_eq_zero (PDSpec.nullCycles (X := TopCat.of Y) ∅ k)).mpr
  refine ⟨LocalSpec.Singular.π (TopCat.of Y) ∅ (k+1) v,?_⟩
  rw [LocalCoefficients.Singular.diff_π,hv]
  rfl

variable {R : NormalMapSpec.Representative m A} {b : R.M} [ConnectedSpace R.M]
    [CWStructure X] [ConnectedSpace X]
    {F : C(Total b,Total (R.f b))} {x : Chain R b k}

theorem pull_kernel (cov : ∀ z, (F z).1 = R.f z.1) (hx : Kernel R b F x) :
    degreeOne (TopCat.ofHom (second R b))
      (PDSpec.cls (absCycle (Intersections.cycle_image (intoPull cov) hx.1))) 0 := by
  refine ⟨Set.mapsTo_empty _ _,_,absCycle (Intersections.cycle_image F hx.1),rfl,
    abs_bounds _ hx.2,?_⟩
  change imageChain (second R b) (imageChain (intoPull cov) x) = imageChain F x
  have e : TopCat.ofHom F = TopCat.ofHom (intoPull cov) ≫ TopCat.ofHom (second R b) := rfl
  unfold imageChain
  rw [e,P202.SingularChains.chainMap_comp]
  rfl

open P202.Topology.MappingCylinder HRel.Spec
theorem framed_pull
    (hk : 3 ≤ k) (ho : Odd k) {A : NormalSpec.Oriented X}
    (R : NormalMapSpec.Representative (2*k) A) [ConnectedSpace R.M]
    (conn : relativeConnected k (Set.range (bottom R.f))) (b : R.M)
    (F : C(Total b, Total (R.f b))) (cov : ∀ z, (F z).1 = R.f z.1)
    (n : ℕ) (x : Fin n → Chain R b k) (hx : ∀ i, Kernel R b F (x i)) :
    ∃ (S : MiddleSpec.Sphere k) (c : Fin n → MiddleSpec.Core S.P (Pull R b)
        (Total (R.f b)) (second R b)),
      (∀ i, degreeOne (TopCat.ofHom (c i).u) S.z
        (PDSpec.cls (absCycle (Intersections.cycle_image (intoPull cov) (hx i).1)))) ∧
      MiddleSpec.Position S.P R.M (fun i t => ((c i).u t).val.1) ∧
      ∀ i, OddSpec.Framed R S hk
        ⟨⟨fun t => ((c i).u t).val.1,
          continuous_fst.comp (continuous_subtype_val.comp (c i).u.continuous)⟩,
          (projection R b).comp (c i).disk,fun t =>
            (congrArg (projection R b) ((c i).rim t)).trans ((c i).u t).property.symm⟩ := by
  have can := (Covering.cw X).2.2.2 (R.f b)
  let : SimplyConnectedSpace (Total (R.f b)) := can.1
  exact OddFrame.framedRepresent k hk ho R conn _ (projection R b)
    (P202.Topology.covering_to_library can.2.1.1) n _ (fun i => pull_kernel cov (hx i))

end Pullback
end IndexGeometry.TOP08.OddMiddle

namespace IndexGeometry.TOP08.OddMiddle.Round
open IndexGeometry.GEO12 IndexGeometry.TOP08.Geometry NormalSpec IntersectionSpec
open TOP05.BordismSpec (Embedded)
open Module
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

variable {P : Space} {e : P → E (P.dim+1)}
  (he : Embedded P e) (unit : ∀ x, ∑ i, (e x i)^2 = 1)

def columns (e : P → E (P.dim+1)) (x : P) (a : Frame P x) : Fin (P.dim+1) → E (P.dim+1) :=
  Fin.cons (e x) (fun j => NormalSpec.derivative P e x (a j))

def matrix (e : P → E (P.dim+1)) (x : P) (a : Frame P x) :=
  Matrix.of fun i j => columns e x a j i

include he unit in
theorem transverse (x : P) : e x ∉ LinearMap.range (NormalSpec.derivative P e x) := by
  let q : E (P.dim+1) → ℝ := fun v => ∑ i, (v i)^2
  have dq : DifferentiableAt ℝ q (e x) := by unfold q; fun_prop
  have eq : q ∘ e = fun _ => 1 := funext unit
  have kill : mfderiv P.model 𝓘(ℝ,ℝ) (q ∘ e) x = 0 := by rw [eq,mfderiv_const]
  rw [mfderiv_comp x dq.mdifferentiableAt (he.1.mdifferentiable (by simp) x),
    mfderiv_eq_fderiv] at kill
  rintro ⟨v,hv⟩
  have hz : fderiv ℝ q (e x) (e x) = 0 := by
    exact (congrArg (fderiv ℝ q (e x)) hv.symm).trans (DFunLike.congr_fun kill v)
  have d : HasDerivAt (fun t : ℝ => t • e x) (e x) 1 := by
    simpa using (hasDerivAt_id' (1:ℝ)).smul_const (e x)
  have t := dq.hasFDerivAt.comp_hasDerivAt_of_eq (1:ℝ) d (by simp)
  have f : q ∘ (fun t : ℝ => t • e x) = fun t => t^2 := by
    funext t
    simp only [Function.comp_apply,q,Pi.smul_apply,smul_eq_mul,mul_pow,← Finset.mul_sum,unit,mul_one]
  rw [f,hz] at t
  have h := t.unique ((hasDerivAt_id' (1:ℝ)).pow 2)
  norm_num at h

include he unit in
theorem det_ne (x : P) (a : Frame P x) : (matrix e x a).det ≠ 0 := by
  let D := NormalSpec.derivative P e x
  have hi : LinearIndependent ℝ (D ∘ a) :=
    a.linearIndependent.map' D (LinearMap.ker_eq_bot.mpr (he.2.2 x))
  have hr : Submodule.span ℝ (Set.range (D ∘ a)) ≤ LinearMap.range D :=
    Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact ⟨a i,rfl⟩)
  have li : LinearIndependent ℝ (columns e x a) :=
    hi.finCons (fun h => transverse he unit x (hr h))
  let z := basisOfLinearIndependentOfCardEqFinrank li (by simp [E])
  have eq : matrix e x a = (Pi.basisFun ℝ (Fin (P.dim+1))).toMatrix z := by
    ext i j
    simp [matrix,Basis.toMatrix_apply,z,coe_basisOfLinearIndependentOfCardEqFinrank]
  rw [eq]
  exact NormalBundles.nz _ _

theorem change (x : P) (a b : Frame P x) :
    (matrix e x b).det = (matrix e x a).det * (a.toMatrix b).det := by
  let T : Matrix (Fin (P.dim+1)) (Fin (P.dim+1)) ℝ :=
    Matrix.of fun i j => Fin.cases (if i = 0 then (1:ℝ) else 0)
      (fun l => Fin.cases 0 (fun k => a.toMatrix b k l) i) j
  have det : T.det = (a.toMatrix b).det := by
    rw [Matrix.det_succ_column_zero,Finset.sum_eq_single 0]
    · have sub : T.submatrix (0 : Fin (P.dim+1)).succAbove Fin.succ = a.toMatrix b := by
        ext i j
        simp [T]
      rw [sub]
      simp [T]
    · intro i _ hi
      simp [T,hi]
    · simp
  have mat : matrix e x b = matrix e x a * T := by
    ext i j
    rw [Matrix.mul_apply,Fin.sum_univ_succ]
    cases j using Fin.cases with
    | zero => simp [T,matrix,columns]
    | succ j =>
      have h := congrArg (fun w => NormalSpec.derivative P e x w i) (a.sum_repr (b j))
      simp only [map_sum,Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul] at h
      simp [T,matrix,columns,Basis.toMatrix_apply,← h,mul_comm]
  rw [mat,Matrix.det_mul,det]

def outward (he : Embedded P e) (unit : ∀ x, ∑ i, (e x i)^2 = 1) :
    GEO12.Orientation P where
  sign x a := polarity (matrix e x a).det
  unit := by intro x a; unfold polarity; split <;> simp
  change := by
    intro x a b
    rw [change x a b,NormalBundles.pol_mul (det_ne he unit x a) (NormalBundles.nz a b),mul_comm]
    rfl
  continuous := by
    intro U ho a ha
    rw [continuousOn_iff_continuous_domRestrict]
    have cm : Continuous (fun x : U => matrix e x.val (a x.val)) := by
      apply continuous_matrix
      intro i j
      cases j using Fin.cases with
      | zero =>
        simp only [matrix,Matrix.of_apply,columns,Fin.cons_zero]
        exact (continuous_apply i).comp (he.1.continuous.comp continuous_subtype_val)
      | succ j =>
        simp only [matrix,Matrix.of_apply,columns,Fin.cons_succ]
        have d := NormalBundles.derivCont he id U (fun x => a x j) (ha j).continuousOn
        exact (continuous_apply i).comp d.domRestrict
    exact continuous_iff_continuousAt.mpr fun x =>
      (NormalBundles.pol_cont (det_ne he unit x.val (a x.val))).comp
        (f := fun t : U => (matrix e t.val (a t.val)).det) cm.matrix_det.continuousAt

include unit in
theorem nz (x : P) : e x ≠ 0 := by
  intro h
  have q := unit x
  simp [h] at q

def cubeRim (he : Embedded P e) (unit : ∀ x, ∑ i, (e x i)^2 = 1) :
    C(P, FramedSumSpec.Disk P.dim) :=
  ⟨fun x => ⟨‖e x‖⁻¹ • e x,by
    rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg
      (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr (nz unit x))]⟩,
    by
      apply Continuous.subtype_mk
      exact (he.1.continuous.norm.inv₀ fun x => norm_ne_zero_iff.mpr (nz unit x)).smul he.1.continuous⟩

theorem rim_surj (onto : Set.range e = {v | ∑ i, (v i)^2 = 1}) :
    Set.range (cubeRim he unit) = {y | ‖y.val‖ = 1} := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    change ‖‖e x‖⁻¹ • e x‖ = 1
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (nz unit x))]
  · intro hy
    change ‖y.val‖ = 1 at hy
    have pos : 0 < ∑ i, (y.val i)^2 := by
      obtain ⟨i,hi⟩ := Function.ne_iff.mp (show y.val ≠ 0 from norm_ne_zero_iff.mp (by rw [hy]; norm_num))
      exact Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero hi⟩
    let r := Real.sqrt (∑ i, (y.val i)^2)
    have hr : 0 < r := Real.sqrt_pos.2 pos
    have mem : r⁻¹ • y.val ∈ Set.range e := by
      rw [onto]
      change ∑ i, ((r⁻¹ • y.val) i)^2 = 1
      simp only [Pi.smul_apply,smul_eq_mul,mul_pow,← Finset.mul_sum,inv_pow,r,Real.sq_sqrt pos.le]
      exact inv_mul_cancel₀ pos.ne'
    obtain ⟨x,hx⟩ := mem
    refine ⟨x,Subtype.ext ?_⟩
    change ‖e x‖⁻¹ • e x = y.val
    rw [hx,norm_smul,hy,mul_one,Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
      inv_inv,smul_inv_smul₀ hr.ne']

def sphere (pos : 3 ≤ P.dim) (closed : GEO12.Closed P) (he : Embedded P e)
    (onto : Set.range e = {v | ∑ i, (v i)^2 = 1}) : FramedSumSpec.Sphere P :=
  let unit : ∀ x, ∑ i, (e x i)^2 = 1 := fun x =>
    show e x ∈ {v | ∑ i, (v i)^2 = 1} from onto ▸ Set.mem_range_self x
  { closed := closed
    u := outward he unit
    pos := pos
    radial := e
    smooth := he.1
    regular := he.2.2
    emb := he.2.1
    onto := onto
    positive := fun _ _ => rfl
    rim := cubeRim he unit
    boundary := rim_surj he unit onto
    coord := fun _ => rfl }

open FramedSumSpec
variable (S : FramedSumSpec.Sphere P)

theorem descend_cone {Y : Type} [TopologicalSpace Y] (g : C(Time × P,Y))
    (center : ∀ x y, g (0,x) = g (0,y)) :
    ∃ a : C(Disk P.dim,Y), ∀ p, a (cone S p) = g p := by
  have h : Function.FactorsThrough g (cone S) := by
    rintro ⟨t,x⟩ ⟨s,y⟩ e
    rcases cone_eq S e with h|⟨ht,hs⟩
    · exact congrArg g h
    · change t = 0 at ht
      change s = 0 at hs
      subst t s
      exact center x y
  exact ⟨(cone_quotient S).lift g h,fun p => DFunLike.congr_fun ((cone_quotient S).lift_comp g h) p⟩
end IndexGeometry.TOP08.OddMiddle.Round

namespace IndexGeometry.TOP08.OddMiddle
open CategoryTheory P202.Cellular OddMiddleSpec IntersectionSpec P202Specs.Topology
open JointTopology.Homotopy HCover.Spec
open P202Specs.SingularChains (chainMap boundary)
open TOP08.Geometry
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {X : TopCat.{0}} {A : NormalSpec.Oriented X} {m k : ℕ}
  {R : NormalMapSpec.Representative m A} {b : R.M}
  [CWStructure X] [ConnectedSpace X] [ConnectedSpace R.M]
  {F : C(Total b,Total (R.f b))} {P : Space}

theorem transport_core (S : FramedSumSpec.Sphere P)
    (cov : ∀ z, (F z).1 = R.f z.1)
    (e : Total b ≃ₜ Pull R b) (he : ∀ z, e z = intoPull cov z)
    (a : MiddleSpec.Core P (Pull R b) (Total (R.f b)) (second R b)) :
    ∃ d : FramedSumSpec.Core S R b, d.lift = (⟨e.symm,e.symm.continuous⟩ : C(Pull R b,Total b)).comp a.u ∧
      (∀ x, baseMap d.lift x = (a.u x).val.1) ∧
      ∀ p, d.fill (cone S p) = projection R b (a.disk p) := by
  obtain ⟨f,hf⟩ := Round.descend_cone S ((projection R b).comp a.disk)
    (fun x y => congrArg (projection R b) (a.centre x y))
  have h (x : P) : baseMap ((⟨e.symm,e.symm.continuous⟩ : C(Pull R b,Total b)).comp a.u) x = (a.u x).val.1 :=
    congrArg (fun q : Pull R b => q.val.1)
      ((he _).symm.trans (e.apply_symm_apply (a.u x)))
  refine ⟨⟨_,f,?_⟩,rfl,h,hf⟩
  intro x
  refine Eq.trans ?_ (congrArg R.f (h x).symm)
  rw [← cone_rim S x,hf,ContinuousMap.comp_apply,a.rim]
  exact (a.u x).property.symm

theorem transport_class (cov : ∀ z, (F z).1 = R.f z.1)
    (e : Total b ≃ₜ Pull R b) (he : ∀ z, e z = intoPull cov z)
    (u : C(P,Pull R b)) {x : Chain R b k} (hx : cycle x)
    {c : Cn P k} (hc : cycle c) {z : PDSpec.Absolute (TopCat.of P) k}
    {r : ℤ} (eq : PDSpec.cls (absCycle hc) = r • z)
    (hd : PDSpec.degreeOne (TopCat.ofHom u) z
      (PDSpec.cls (absCycle (Intersections.cycle_image (intoPull cov) hx)))) :
    homologous (r • x) (imageChain ((⟨e.symm,e.symm.continuous⟩ : C(Pull R b,Total b)).comp u) c) := by
  obtain ⟨_,a,d,rfl,hd,had⟩ := hd
  have ha : homologous c (r • a.val) :=
    same_class (c := absCycle hc) (d := r • a) (by
      unfold PDSpec.cls at *
      rw [map_smul,eq])
  obtain ⟨w,hw⟩ := map_boundary u ha
  obtain ⟨v,hv⟩ := same_class hd
  have rel : homologous (r • imageChain (intoPull cov) x) (imageChain u c) := by
    refine ⟨-(w + r • v),?_⟩
    change imageChain u a.val = d.val at had
    rw [map_neg,map_add,hw,map_zsmul,hv]
    change -(imageChain u c - imageChain u (r • a.val) +
      r • (d.val - imageChain (intoPull cov) x)) = _
    unfold imageChain at *
    rw [map_zsmul,had,smul_sub]
    rw [sub_add_sub_cancel, neg_sub]
  have hid : TopCat.ofHom (intoPull cov) ≫ TopCat.ofHom (⟨e.symm,e.symm.continuous⟩ : C(Pull R b,Total b)) =
      𝟙 (TopCat.of (Total b)) := by
    ext t
    exact (congrArg e.symm (he t).symm).trans (e.symm_apply_apply t)
  have h := map_boundary (⟨e.symm,e.symm.continuous⟩ : C(Pull R b,Total b)) rel
  unfold imageChain at *
  rw [map_zsmul,← LinearMap.comp_apply,← ModuleCat.hom_comp,
    ← HomologicalComplex.comp_f,← P202.SingularChains.chainMap_comp,hid,
    P202.SingularChains.chainMap_id] at h
  rw [show TopCat.ofHom ((⟨e.symm,e.symm.continuous⟩ : C(Pull R b,Total b)).comp u) =
    TopCat.ofHom u ≫ TopCat.ofHom (⟨e.symm,e.symm.continuous⟩ : C(Pull R b,Total b)) from rfl,
    P202.SingularChains.chainMap_comp]
  exact h

open IntersectionFundamental P202Specs.LocalOrientation P202Specs.RelativeSingularChains
open JointTopology.DiskProduct SheetCharts
open private modBd mod_rep mod_boundary from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DiskProduct

theorem primitive (x : P) (o : GEO12.Orientation P)
    {c : Cn P P.dim} (hc : cycle c)
    (wc : ∀ y, Weight c y (innerChart y) (chartSign o y))
    {z : PDSpec.Absolute (TopCat.of P) P.dim} {r : ℤ}
    (eq : PDSpec.cls (absCycle hc) = r • z) : r = 1 ∨ r = -1 := by
  obtain ⟨a,rfl⟩ := Submodule.Quotient.mk_surjective _ z
  obtain ⟨t,ht⟩ := same_class (c := absCycle hc) (d := r • a) (by
    unfold PDSpec.cls at *
    rw [map_smul]
    exact eq)
  let d := fun y : P => asChart (innerChart y)
  have hx (y : P) : y ∈ (innerChart y).source := (wc y).choose
  let M : Manifold P.dim P := ⟨inferInstance,inferInstance,Set.univ,fun y =>
    ⟨d y,Set.mem_univ _,hx y⟩⟩
  let g := IntersectionFundamental.value (d x) ⟨x,hx x⟩
  have gen : Function.Bijective (fun r : ℤ => r • g) := by
    simp_rw [← Int.cast_smul_eq_zsmul ℤ,Int.cast_id]
    exact value_gen M (d x) ⟨x,hx x⟩
  have rep := (weight_iff _ (hx x) _ c).mp (wc x)
  obtain ⟨u,hu⟩ := SheetTransfer.image_rep Set.univ (ContinuousMap.id P) (cycle_abs a)
  unfold imageChain at hu
  rw [show TopCat.ofHom (ContinuousMap.id P) = 𝟙 (TopCat.of P) from rfl,
    P202.SingularChains.chainMap_id] at hu
  have hv := restrict_rep (Set.mem_univ x) hu
  obtain ⟨n,hn⟩ := gen.2 (restrictPoint ℤ (Set.mem_univ x) P.dim u)
  have e : chartSign o x = r * n := by
    apply gen.1
    dsimp only at hn ⊢
    rw [mul_smul,hn]
    apply (ModuleCat.mono_iff_injective
      ((ordinary ℤ ℤ (localPair P x)).homologyι P.dim)).mp inferInstance
    erw [map_zsmul ((ordinary ℤ ℤ (localPair P x)).homologyι P.dim).hom r,(mod_rep ℤ).mp rep,(mod_rep ℤ).mp hv]
    have b := mod_boundary ℤ (localPair P x) P.dim t
    erw [ht,map_sub,sub_eq_zero] at b
    exact b.trans (map_zsmul (modBd ℤ (localPair P x) P.dim) r a.val)
  apply Int.isUnit_iff.mp
  apply isUnit_of_mul_isUnit_left (y := n)
  rw [← e,Int.isUnit_iff]
  unfold chartSign
  split <;> simp

theorem oriented_cycle (S : FramedSumSpec.Sphere P)
    (z : PDSpec.Absolute (TopCat.of P) P.dim)
    (gen : ∀ a, ∃! r : ℤ, r • z = a) :
    ∃ (c : Cn P P.dim) (hc : cycle c) (r : ℤ), (r = 1 ∨ r = -1) ∧
      PDSpec.cls (absCycle hc) = r • z ∧
      ∀ x, Weight c x (innerChart x) (chartSign S.u x) := by
  obtain ⟨c,hc,wc⟩ := Intersections.fundamentalCycle S.closed S.u
  obtain ⟨r,hr,_⟩ := gen (PDSpec.cls (absCycle hc))
  have em : (Pi.single 0 1 : E (P.dim+1)) ∈ Set.range S.radial := by
    rw [S.onto]
    simp [Pi.single_apply]
  obtain ⟨x,_⟩ := em
  exact ⟨c,hc,r,primitive x S.u hc wc hr.symm,hr.symm,wc⟩
end IndexGeometry.TOP08.OddMiddle

namespace IndexGeometry.TOP08.OddMiddle
open GEO12 NormalSpec IntersectionSpec TOP08.Geometry Bundle Set Filter
open scoped Manifold ContDiff Topology Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
variable {P M : Space} {d : ℕ}

theorem smooth_column [CompactSpace P] (f : P → M) (hf : Smooth P M f)
    {e : M → E d} (he : TOP05.BordismSpec.Embedded M e)
    (g : P → E d) (cg : Continuous g)
    (hg : ∀ x, g x ∈ LinearMap.range (NormalSpec.derivative M e (f x)))
    {ε : ℝ} (hp : 0 < ε) :
    ∃ N : P → E M.dim,
      ContMDiff P.model (M.model.prod 𝓘(ℝ,E M.dim)) ∞
        (fun x => (⟨f x,N x⟩ : TangentBundle M.model M)) ∧
      ∀ x, dist (NormalSpec.derivative M e (f x) (N x)) (g x) < ε := by
  let F : ContMDiffMap P.model M.model P M ∞ := ⟨f,hf⟩
  let V := F *ᵖ (TangentSpace M.model)
  let group : ∀ x, AddCommGroup (V x) := fun x => (inferInstance : AddCommGroup (Tangent M (f x)))
  let t := fun x : P => (NormalSpec.derivative M e (f x)) ⁻¹' Metric.ball (g x) ε
  have conv (x : P) : Convex ℝ (t x) := (convex_ball _ _).linear_preimage _
  have along (s : ∀ x, V x) (x : P)
      (hs : ContMDiffAt P.model (P.model.prod 𝓘(ℝ,E M.dim)) ∞
        (fun y => (⟨y,s y⟩ : TotalSpace (E M.dim) V)) x) :
      ContMDiffAt P.model (M.model.prod 𝓘(ℝ,E M.dim)) ∞
        (fun y => (⟨f y,s y⟩ : TangentBundle M.model M)) x := by
    rw [contMDiffAt_totalSpace] at hs ⊢
    exact ⟨hf x,hs.2⟩
  obtain ⟨s,hs⟩ := exists_contMDiffSection_forall_mem_convex_of_local
    (n := ⊤) (F_fiber := E M.dim) P.model V t conv (by
      intro x
      obtain ⟨v,hv⟩ := hg x
      let a := trivializationAt (E M.dim) V x
      have hx : x ∈ a.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
      let w := (a ⟨x,v⟩).2
      let l : ∀ y, V y := fun y => a.symm y w
      have hl : ContMDiffOn P.model (P.model.prod 𝓘(ℝ,E M.dim)) ∞
          (fun y => (⟨y,l y⟩ : TotalSpace (E M.dim) V)) a.baseSet := by
        apply (a.contMDiffOn_section_iff a.open_baseSet (Subset.rfl)).mpr
        exact (contMDiffOn_const (c := w)).congr fun y hy =>
          by change (a ⟨y,a.symm y w⟩).2 = w; rw [a.apply_mk_symm hy]
      have h : ContinuousOn (fun y => NormalSpec.derivative M e (f y) (l y)) a.baseSet :=
        NormalBundles.derivCont he f _ l (fun y hy =>
          (along l y (hl.contMDiffAt (a.open_baseSet.mem_nhds hy))).continuousAt.continuousWithinAt)
      have h0 : l x = v := a.symm_apply_apply_mk hx v
      have near : ∀ᶠ y in 𝓝 x, l y ∈ t y :=
        ((h.continuousAt (a.open_baseSet.mem_nhds hx)).dist cg.continuousAt).eventually
          (gt_mem_nhds (by simpa only [h0,hv,dist_self] using hp))
      exact ⟨_,inter_mem (a.open_baseSet.mem_nhds hx) near,l,hl.mono inter_subset_left,
        fun _ hy => hy.2⟩)
  exact ⟨s,fun x => along s x (s.contMDiff x),hs⟩
end IndexGeometry.TOP08.OddMiddle

namespace IndexGeometry.TOP08.OddMiddle
open GEO12 IntersectionSpec TOP08.Geometry Bundle Set Filter FramedSumSpec
open scoped Manifold ContDiff Topology Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

abbrev Source (k r : ℕ) := E (k+1) × E k × E r
variable {k r d : ℕ}

def corrected (B : Source k r ≃ₗ[ℝ] E d × ℝ) (t : ℝ) (δ : Fin k → E d) :
    Source k r →ₗ[ℝ] E d × ℝ where
  toFun z := B z + (t • ∑ i, z.2.1 i • δ i,0)
  map_add' z w := by
    simp only [map_add,Prod.fst_add,Prod.snd_add,Pi.add_apply,add_smul,Finset.sum_add_distrib,
      smul_add]
    ext <;> simp
    abel
  map_smul' a z := by
    simp only [map_smul, RingHom.id_apply,Prod.smul_snd,smul_add,
      Prod.smul_mk,smul_zero,Finset.smul_sum]
    simp
    simp_rw [mul_smul,smul_comm t a]

theorem uniform_correction {Y : Type} [TopologicalSpace Y] [CompactSpace Y]
    (B : Y → Source k r ≃ₗ[ℝ] E d × ℝ) (cb : ∀ z, Continuous fun x => B x z)
    (t : Y → ℝ) (ct : Continuous t) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x (δ : Fin k → E d), (∀ i, ‖δ i‖ < ε) →
      Function.Bijective (corrected (B x) (t x) δ) := by
  let L := fun p : (Fin k → E d) × Y =>
    (corrected (B p.2) (t p.2) p.1).toContinuousLinearMap
  have cl : Continuous L := by
    apply continuous_clm_apply.mpr
    intro z
    change Continuous fun p : (Fin k → E d) × Y =>
      B p.2 z + (t p.2 • ∑ i, z.2.1 i • p.1 i, (0 : ℝ))
    exact ((cb z).comp continuous_snd).add
      (((ct.comp continuous_snd).smul (by fun_prop)).prodMk continuous_const)
  let U := {p | Function.Injective (L p)}
  have op : IsOpen U := ContinuousLinearMap.isOpen_injective.preimage cl
  have sub : ({0} : Set (Fin k → E d)) ×ˢ (univ : Set Y) ⊆ U := by
    rintro ⟨δ,y⟩ ⟨rfl : δ = 0,_⟩
    have eq : ⇑(L (0,y)) = ⇑(B y) := by ext <;> simp [L,corrected]
    change Function.Injective (L (0,y))
    rw [eq]
    exact (B y).injective
  obtain ⟨V,W,hv,_,h0,hw,hs⟩ := generalized_tube_lemma
    isCompact_singleton isCompact_univ op sub
  obtain ⟨ε,hε,hε'⟩ := Metric.isOpen_iff.mp hv 0 (h0 (mem_singleton _))
  refine ⟨ε,hε,fun x δ hδ => ?_⟩
  have hd : δ ∈ Metric.ball 0 ε := by
    rw [Metric.mem_ball,dist_zero_right,pi_norm_lt_iff hε]
    exact hδ
  have inj : Function.Injective (corrected (B x) (t x) δ) :=
    hs (show (δ,x) ∈ V ×ˢ W from ⟨hε' hd,hw trivial⟩)
  exact ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (B x).finrank_eq).mp inj⟩
end IndexGeometry.TOP08.OddMiddle

namespace IndexGeometry.TOP08.OddMiddle
open GEO12 IntersectionSpec TOP08.Geometry Set Filter FramedSumSpec
open scoped Manifold ContDiff Topology Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
variable {P : Space} {X : TopCat.{0}} {A : NormalSpec.Oriented X} {m r : ℕ}
  {R : NormalMapSpec.Representative m A} {b : R.M} {S : FramedSumSpec.Sphere P}

abbrev Stabilizer (R : NormalMapSpec.Representative m A) := NormalSpec.stabilized A R.b.extra
structure DiskFrame (a : Core S R b) (r : ℕ) where
  coord : ∀ y, (Stabilizer R).Fiber (a.fill y) ≃ₗ[ℝ] E r
  ct : ∀ (Y : Type) [TopologicalSpace Y] (p : C(Y, Disk P.dim))
    (v : ∀ y, (Stabilizer R).Fiber (a.fill (p y))),
    Continuous (fun y => (Stabilizer R).point (a.fill (p y)) (v y)) →
      Continuous fun y => coord (p y) (v y)
  B : Disk P.dim → Source P.dim r ≃ₗ[ℝ] E R.b.ambient × ℝ
  cb : ∀ z, Continuous fun y => B y z
  g : Fin P.dim → P → E R.b.ambient
  cg : ∀ i, Continuous (g i)
  tangent : ∀ i x, g i x ∈ LinearMap.range (NormalSpec.derivative R.M R.b.emb (baseMap a.lift x))
  edge : ∀ x (w : Tangent P x) (t : ℝ) (s : E P.dim)
    (v : NormalSpec.normal R.M R.b.emb (baseMap a.lift x))
    (u : (Stabilizer R).Fiber (a.fill (S.rim x))),
    HEq u (R.b.iso (baseMap a.lift x) v) →
    B (S.rim x) (NormalSpec.derivative P S.radial x w + t • S.radial x,s,coord (S.rim x) u) =
      (NormalSpec.derivative R.M R.b.emb (baseMap a.lift x) (derivative a.lift x w) +
        (∑ i, s i • g i x) + v.val,t)

theorem extend_small {d : ℕ} (inj : Function.Injective S.rim)
    (g : P → E d) (cg : Continuous g) {ε : ℝ} (hp : 0 < ε) (hg : ∀ x, ‖g x‖ < ε) :
    ∃ a : Disk P.dim → E d, Continuous a ∧ (∀ y, ‖a y‖ < ε) ∧ ∀ x, a (S.rim x) = g x := by
  let : CompactSpace P := S.closed.1
  have he := S.rim.continuous.isClosedEmbedding inj
  have hb (i : Fin d) (x : P) : g x i ∈ Ioo (-ε) ε :=
    abs_lt.mp ((norm_le_pi_norm (g x) i).trans_lt (hg x))
  choose f hf eq using fun i =>
    ContinuousMap.exists_extension_forall_mem_of_isClosedEmbedding
      (⟨fun x => g x i,(continuous_apply i).comp cg⟩ : C(P,ℝ)) (hb i)
      ⟨0,neg_neg_of_pos hp,hp⟩ he
  refine ⟨fun y i => f i y,continuous_pi fun i => (f i).continuous,fun y => ?_,fun x => ?_⟩
  · rw [pi_norm_lt_iff hp]
    exact fun i => abs_lt.mpr (hf i y)
  · exact funext fun i => congrFun (eq i) x

def pad {k d : ℕ} (B : Source k r ≃ₗ[ℝ] E d × ℝ)
    {W : Type} [AddCommGroup W] [Module ℝ W] (e : W ≃ₗ[ℝ] E r) :
    (E (k+1) × E k × W × E 0) ≃ₗ[ℝ] (E d × ℝ × E 0) where
  toFun z := ((B (z.1,z.2.1,e z.2.2.1)).1,(B (z.1,z.2.1,e z.2.2.1)).2,z.2.2.2)
  invFun z := ((B.symm (z.1,z.2.1)).1,(B.symm (z.1,z.2.1)).2.1,
    e.symm (B.symm (z.1,z.2.1)).2.2,z.2.2)
  left_inv := by rintro ⟨l,s,u,z⟩; simp
  right_inv := by rintro ⟨a,b,c⟩; simp
  map_add' := by
    rintro ⟨l,s,u,z⟩ ⟨l',s',u',z'⟩
    simp only [Prod.mk_add_mk,map_add]
    rw [← Prod.mk_add_mk,← Prod.mk_add_mk,map_add]; rfl
  map_smul' := by
    rintro c ⟨l,s,u,z⟩
    simp only [Prod.smul_mk,map_smul,RingHom.id_apply]
    rw [← Prod.smul_mk,← Prod.smul_mk,map_smul]; rfl

theorem DiskFrame.smooth_extends {a : Core S R b} (D : DiskFrame a r)
    (inj : Function.Injective S.rim) (sm : Smooth P R.M (baseMap a.lift)) :
    ∃ N : Fin P.dim → P → E R.M.dim,
      (∀ i, ContMDiff P.model (R.M.model.prod 𝓘(ℝ,E R.M.dim)) ∞
        (fun x => (⟨baseMap a.lift x,N i x⟩ : TangentBundle R.M.model R.M))) ∧ Extends a N := by
  let : CompactSpace P := S.closed.1
  obtain ⟨ε,hp,hε⟩ := uniform_correction D.B D.cb (fun _ => 1) continuous_const
  choose N hn hN using fun i => smooth_column _ sm R.b.regular (D.g i) (D.cg i) (D.tangent i) hp
  let err := fun i x =>
    NormalSpec.derivative R.M R.b.emb (baseMap a.lift x) (N i x) - D.g i x
  have ce (i) : Continuous (err i) :=
    (continuousOn_univ.mp (NormalBundles.derivCont R.b.regular (baseMap a.lift)
      Set.univ (N i) (hn i).continuous.continuousOn)).sub (D.cg i)
  choose δ cδ hδ rim using fun i => extend_small inj (err i) (ce i) hp
    (fun x => by simpa only [err,← dist_eq_norm] using hN i x)
  let L := fun y => LinearEquiv.ofBijective (corrected (D.B y) 1 (fun i => δ i y))
    (hε y _ (fun i => hδ i y))
  have cl : Continuous fun y => (L y).toLinearMap.toContinuousLinearMap := by
    apply continuous_clm_apply.mpr
    intro z
    change Continuous fun y => D.B y z + ((1 : ℝ) • ∑ i, z.2.1 i • δ i y,(0 : ℝ))
    have cs : Continuous (fun y => ∑ i, z.2.1 i • δ i y) := by fun_prop
    exact (D.cb z).add (((continuous_const (y := (1 : ℝ))).smul cs).prodMk continuous_const)
  refine ⟨N,hn,0,fun y => pad (L y) (D.coord y),?_,?_⟩
  · intro Y inst p v cv l s z
    have c := (cl.comp p.continuous).clm_apply
      (l.continuous.prodMk (s.continuous.prodMk (D.ct Y p v cv)))
    exact c.fst.prodMk (c.snd.prodMk z.continuous)
  · intro x w t s v z u hu
    let l := NormalSpec.derivative P S.radial x w + t • S.radial x
    let q := (l,s,D.coord (S.rim x) u)
    let de := NormalSpec.derivative R.M R.b.emb (baseMap a.lift x)
    have h : L (S.rim x) q = (de (derivative a.lift x w + ∑ i, s i • N i x) + v.val,t) := by
      change D.B (S.rim x) (l,s,D.coord (S.rim x) u) +
        ((1 : ℝ) • ∑ i, s i • δ i (S.rim x),(0 : ℝ)) = _
      unfold l de
      rw [D.edge x w t s v u hu,one_smul,Prod.mk_add_mk,add_zero]
      simp only [rim,err,smul_sub,Finset.sum_sub_distrib,map_add,map_sum,map_smul]
      congr 1
      abel
    change ((L (S.rim x) q).1,(L (S.rim x) q).2,z) = _
    rw [h]

theorem frame_of_extension {a : Core S R b} {N : Fin P.dim → P → E R.M.dim}
    (h : P.dim + P.dim = R.M.dim)
    (cn : ∀ i, ContMDiff P.model (R.M.model.prod 𝓘(ℝ,E R.M.dim)) ∞
      (fun x => (⟨baseMap a.lift x,N i x⟩ : TangentBundle R.M.model R.M)))
    (ex : Extends a N) : Framing a.lift N := by
  obtain ⟨j,T,_,edge⟩ := ex
  refine ⟨cn,fun x => ?_⟩
  let L : E P.dim × E P.dim →ₗ[ℝ] E R.M.dim := (derivative a.lift x).toLinearMap.coprod
    (∑ i, (LinearMap.proj i : E P.dim →ₗ[ℝ] ℝ).smulRight (N i x))
  have eq (v w : E P.dim) : L (v,w) = derivative a.lift x v + ∑ i, w i • N i x := by
    simp [L,LinearMap.sum_apply]
  change Function.Bijective fun z : E P.dim × E P.dim =>
    derivative a.lift x z.1 + ∑ i, z.2 i • N i x
  rw [show (fun z : E P.dim × E P.dim =>
    derivative a.lift x z.1 + ∑ i, z.2 i • N i x) = L from funext fun z => (eq _ _).symm]
  suffices hi : Function.Injective L from ⟨hi,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [Module.finrank_prod,E,h])).mp hi⟩
  rintro ⟨v,w⟩ ⟨v',w'⟩ ev
  have hu : HEq (0 : (Stabilizer R).Fiber (a.fill (S.rim x)))
      (R.b.iso (baseMap a.lift x) 0) := by
    rw [map_zero,a.edge]
  have cmp (p q : E P.dim) := edge x p 0 q 0 0 0 hu
  rw [eq,eq] at ev
  have t := cmp v w
  rw [ev] at t
  have u := (T (S.rim x)).injective (t.trans (cmp v' w').symm)
  simp only [zero_smul,add_zero,Prod.mk.injEq,and_true] at u
  exact Prod.ext (S.regular x u.1) u.2
end IndexGeometry.TOP08.OddMiddle

namespace IndexGeometry.TOP08.OddMiddle
open JointTopology TOP05 PlaneBundle TOP05.Transport Bundle Set Filter IntersectionSpec
open scoped Topology Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {r : ℕ}

theorem level_coordinates (D : VBundle ℝ X) (f : C(Y,X))
    (b : ∀ y, E r ≃ₗ[ℝ] D.E (f y))
    (hb : ∀ i, Continuous fun y => (⟨f y,b y (Pi.single i 1)⟩ : D.Total))
    (v : ∀ y, D.E (f y)) (hv : Continuous fun y => (⟨f y,v y⟩ : D.Total)) :
    Continuous fun y => (b y).symm (v y) := by
  apply continuous_iff_continuousAt.mpr
  intro y
  let e := trivializationAt D.F D.E (f y)
  let U := f ⁻¹' e.baseSet
  have hu : U ∈ 𝓝 y := (e.open_baseSet.preimage f.continuous).mem_nhds
    (FiberBundle.mem_baseSet_trivializationAt _ _ _)
  let L : U → E r ≃L[ℝ] D.F := fun z =>
    (b z.val).toContinuousLinearEquiv.trans (e.continuousLinearEquivAt ℝ (f z.val) z.property)
  have local_ct (u : ∀ y, D.E (f y)) (c : Continuous fun y => (⟨f y,u y⟩ : D.Total)) :
      Continuous fun z : U => e.continuousLinearEquivAt ℝ (f z.val) z.property (u z.val) := by
    have c' := e.continuousOn.comp_continuous (c.comp (continuous_subtype_val (p := U)))
      (fun z => e.mem_source.mpr z.property)
    apply c'.snd.congr
    intro z
    rfl
  have cl : Continuous fun z => (L z).toContinuousLinearMap := by
    apply continuous_clm_apply.mpr
    intro w
    have repr : ∑ i, w i • (Pi.single i 1 : E r) = w := by
      simpa [Pi.basisFun_apply] using (Pi.basisFun ℝ (Fin r)).sum_repr w
    rw [← repr]
    simp only [map_sum,map_smul]
    exact continuous_finsetSum _ fun i _ => (local_ct _ (hb i)).const_smul _
  have ci : Continuous fun z => (L z).symm.toContinuousLinearMap := by
    apply continuous_iff_continuousAt.mpr
    intro z
    have c := (contDiffAt_map_inverse (n := 1) (L z)).continuousAt.comp
      (f := fun w => (L w).toContinuousLinearMap) cl.continuousAt
    simpa only [Function.comp_def,ContinuousLinearMap.inverse_equiv] using c
  apply ContinuousOn.continuousAt _ hu
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply (ci.clm_apply (local_ct v hv)).congr
  intro z
  change (b z.val).symm ((e.continuousLinearEquivAt ℝ (f z.val) z.property).symm
    ((e.continuousLinearEquivAt ℝ (f z.val) z.property) (v z.val))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]
  rfl

theorem bundle_coordinates (D : PlaneBundle ℝ X) (f : C(Y,X))
    (b : ∀ y, E r ≃ₗ[ℝ] D.Fiber (f y))
    (hb : ∀ i, Continuous fun y => D.point (f y) (b y (Pi.single i 1)))
    (v : ∀ y, D.Fiber (f y)) (hv : Continuous fun y => D.point (f y) (v y)) :
    Continuous fun y => (b y).symm (v y) := by
  apply local_rank (D.rank.comp f)
  intro n
  let g : C(Level (D.rank.comp f) n,Level D.rank n) :=
    ⟨fun z => ⟨f z.val,z.property⟩,(f.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have h := level_coordinates (D.part n) g
    (fun z => (b z.val).trans (atLevel D n (g z)))
    (fun i => (level_cont D n g (fun z => b z.val (Pi.single i 1))).mp
      ((hb i).comp continuous_subtype_val))
    (fun z => atLevel D n (g z) (v z.val))
    ((level_cont D n g (fun z => v z.val)).mp (hv.comp continuous_subtype_val))
  exact h.congr fun z => congrArg (b z.val).symm ((atLevel D n (g z)).symm_apply_apply _)

end IndexGeometry.TOP08.OddMiddle

namespace IndexGeometry.TOP08.OddMiddle
open TOP08.Geometry FramedSumSpec IntersectionSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

/-- Pull back the disk basis along each parameter map to obtain continuous
inverse coordinates. This lets us smooth the columns while keeping the
comparison on the given filling. -/
theorem smooth_framing {X : TopCat.{0}} {A : NormalSpec.Oriented X} {m : ℕ}
    {R : NormalMapSpec.Representative m A} {b : R.M}
    {P : Space} {S : FramedSumSpec.Sphere P} {a : Core S R b}
    (h : P.dim + P.dim = R.M.dim) (sm : GEO12.Smooth P R.M (baseMap a.lift))
    (frame : OddDiskComparisonSpec.FrameExists a) :
    ∃ N, Framing a.lift N ∧ Extends a N := by
  obtain ⟨r,q,B,g,cq,cB,cg,tan,edge⟩ := frame
  let D : DiskFrame a r := {
    coord := fun y => (q y).symm
    ct := by
      intro Y inst p v cv
      exact bundle_coordinates (Stabilizer R) (a.fill.comp p) (fun y => q (p y))
        (fun i => (cq i).comp p.continuous) v cv
    B := B
    cb := cB
    g := g
    cg := cg
    tangent := tan
    edge := edge }
  obtain ⟨N,cN,ext⟩ := D.smooth_extends (FramedCollar.rim_injective S) sm
  exact ⟨N,frame_of_extension h cN ext,ext⟩

end IndexGeometry.TOP08.OddMiddle

namespace IndexGeometry.TOP08.OddMiddle
open CategoryTheory P202.Cellular OddMiddleSpec IntersectionSpec P202Specs.Topology
open JointTopology.Homotopy HCover.Spec P202.Topology.MappingCylinder HRel.Spec
open TOP08.Geometry FramedSumSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
variable {X : TopCat.{0}} {A : NormalSpec.Oriented X} {k : ℕ}
  [CWStructure X] [ConnectedSpace X]

omit [CWStructure X] [ConnectedSpace X] in
theorem kernel_negative {m : ℕ} {R : NormalMapSpec.Representative m A} {b : R.M}
    {F : C(Total b,Total (R.f b))} {x : Chain R b k}
    (hx : Kernel R b F x) : Kernel R b F (-x) := by
  obtain ⟨hc,w,hw⟩ := hx
  refine ⟨fun j => ?_,-w,?_⟩
  · rw [map_neg,hc,neg_zero]
  · rw [map_neg,hw,sub_zero,sub_zero]
    unfold imageChain
    rw [map_neg]

/-- The generator returned by the immersion theorem may have either sign.
Use both signs of each input so a single outward fundamental cycle works
for both representatives, with the original orientations of the classes. -/
theorem sphere_input
    (hk : 3 ≤ k) (ho : Odd k) (R : NormalMapSpec.Representative (2*k) A)
    [ConnectedSpace R.M] (conn : relativeConnected k (Set.range (bottom R.f)))
    (b : R.M) (F : C(Total b,Total (R.f b))) (cov : ∀ z, (F z).1 = R.f z.1)
    (eq : ∀ g z, F (prepend g z) = prepend (DeckSpec.inducedAt R.f b g) (F z)) :
    SphereInput R b F k := by
  intro x y hx hy
  let f : Fin 4 → Chain R b k := ![x,y,-x,-y]
  have hf : ∀ i, Kernel R b F (f i) := by
    intro i
    fin_cases i
    · exact hx
    · exact hy
    · exact kernel_negative hx
    · exact kernel_negative hy
  obtain ⟨⟨P,dim,closed,u,emb,onto,z,gen⟩,a,deg,pos,fr⟩ :=
    framed_pull hk ho R conn b F cov 4 f hf
  subst k
  let U : MiddleSpec.Sphere P.dim := ⟨P,rfl,closed,u,emb,onto,z,gen⟩
  let S := Round.sphere hk closed emb (by simpa only [pow_two] using onto)
  obtain ⟨c,hc,r,hr,ec,wc⟩ := oriented_cycle S z gen
  have h : P.dim + P.dim = R.M.dim := by rw [R.dim,two_mul]
  refine ⟨P,S,c,h,rfl,hc,wc,?_⟩
  obtain ⟨e,he⟩ := pull_equivalence hk conn cov eq
  intro v hv
  obtain ⟨i,hi⟩ : ∃ i : Fin 4, r • f i = v := by
    rcases hr with rfl | rfl <;> rcases hv with rfl | rfl
    · exact ⟨0,one_smul ℤ _⟩
    · exact ⟨1,one_smul ℤ _⟩
    · exact ⟨2,by rw [neg_one_smul]; exact neg_neg _⟩
    · exact ⟨3,by rw [neg_one_smul]; exact neg_neg _⟩
  obtain ⟨d,dl,db,df⟩ := transport_core S cov e he (a i)
  have frame := OddDiskComparison.comparison P.dim hk ho R b U S HEq.rfl d _ (fr i)
    (fun x => (db x).symm) (fun t x => (df (t,x)).symm)
  have sm : GEO12.Smooth P R.M (baseMap d.lift) := by
    rw [funext db]
    exact (pos.1 i).1.1
  obtain ⟨N,hn,ext⟩ := smooth_framing h sm frame
  obtain ⟨s,hs⟩ := OddSheetOrientation.orient R b S ho h d N hn ext 4 _ pos i db
  refine ⟨s,?_⟩
  have sl : s.lift = d.lift := congrArg Core.lift hs
  change homologous v (imageChain s.lift c)
  rw [sl,dl,← hi]
  exact transport_class cov e he (a i).u (hf i).1 hc ec (deg i)

omit [CWStructure X] [ConnectedSpace X] in
/-- Expose the degree equality without identifying the two parameter
manifolds or choosing the same ordering of their double points. -/
theorem counted_sheet {m : ℕ} {R : NormalMapSpec.Representative m A} {b : R.M}
    {x : Chain R b k} {d : RingAt R b} (hd : Counted R b x d) :
    ∃ (P : Space) (dim : P.dim = k) (S : FramedSumSpec.Sphere P)
      (h : P.dim + P.dim = R.M.dim) (a : Sheet S R b h) (c : Cn P P.dim),
      Fundamental P S c ∧
      homologous x (OddCoreUniquenessSpec.changeDegree dim (imageChain a.lift c)) ∧
      DoubleCount a d := by
  cases hd with
  | @sheet P S h a c hc x hx d hd => exact ⟨P,rfl,S,h,a,c,hc,hx,hd⟩

/-- Connectivity of the underlying map already implies source connectedness.
The cap section and relative Hurewicz comparison identify the lifted cores,
so the double trace for these cores compares all counted representatives. -/
theorem framedKernel_of_connected_map (hk : 3 ≤ k) (ho : Odd k)
    (T : Subcomplex X) (w : PDSpec.H (X := X) T.carrier (2*k))
    (pd : SmoothPDSpec.simplePair T (2*k) w)
    (f : NormalMapSpec.PairMap (X := X) T.carrier (2*k) w)
    (bd : ∃ P : SimpleSpec.SmoothPair f.rep.M (f.rep.M.model.boundary f.rep.M),
      letI := P.cw
      Subdivision.SimpleOn P.sub T f.rep.f)
    (conn : relativeConnected k (Set.range (bottom f.rep.f))) (b : f.rep.M) :
    Result f.rep b k := by
  let : PathConnectedSpace X := (Covering.cw X).2.1
  let : PathConnectedSpace f.rep.M :=
    MiddleImmersion.sourcePathConnected f.rep.f (k := k) (by omega) conn
  obtain ⟨P,hP⟩ := bd
  let := P.cw
  obtain ⟨F,cov,eqv⟩ := lift_equivariant (R := f.rep) (b := b)
  refine from_spheres hk ho conn cov eqv (sphere_input hk ho f.rep conn b F cov eqv) ?_
  intro x hx d e hd he
  obtain ⟨U,du,S,h,a,c,hc,hx₁,ha⟩ := counted_sheet hd
  obtain ⟨V,dv,S',h',a',c',hc',hx₂,ha'⟩ := counted_sheet he
  have same := OddCoreUniqueness.uniqueCore k hk ho T w pd f ⟨P,hP⟩ conn b F cov eqv
    U V du dv S S' h h' a a' c c' hc hc' x hx hx₁ hx₂
  exact OddMovieInvariance.equalCounts k hk ho f.rep b du dv a a' same d e ha ha'

/-- Normally framed representatives and the odd quadratic refinement of the
middle kernel, with the right action by inverse deck translations. -/
theorem framedKernel : OddMiddleSpec.statement := by
  intro k hk ho X cw cx T w pd f _ bd conn b
  exact framedKernel_of_connected_map hk ho T w pd f bd conn b

end IndexGeometry.TOP08.OddMiddle

namespace IndexGeometry.TOP08.OddMiddle
open OddMiddleSpec Quadratic IntersectionSpec P202.Cellular
open JointTopology.Homotopy HCover.Spec HRel.Spec P202Specs.Topology
open P202.Topology.MappingCylinder
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

variable {X : TopCat.{0}} {A : NormalSpec.Oriented X} {m k : ℕ}
  {R : NormalMapSpec.Representative m A} {b : R.M}
  {F : C(Total b,Total (R.f b))}

/-- The kernel on singular homology of the universal covers.
Here `degreeOne` is the graph of pushforward between absolute classes. -/
abbrev HomologyKernel (R : NormalMapSpec.Representative m A) (b : R.M)
    (F : C(Total b,Total (R.f b))) (k : ℕ) :=
  {z : PDSpec.Absolute (TopCat.of (Total b)) k // PDSpec.degreeOne (TopCat.ofHom F) z 0}

def kernelClass {x : Chain R b k} (hx : Kernel R b F x) : HomologyKernel R b F k :=
  ⟨PDSpec.cls (absCycle hx.1),Set.mapsTo_empty _ _,absCycle hx.1,
    absCycle (Intersections.cycle_image F hx.1),rfl,abs_bounds _ hx.2,rfl⟩

theorem kernel_representative (z : HomologyKernel R b F k) :
    ∃ (x : Chain R b k) (hx : Kernel R b F x), kernelClass hx = z := by
  obtain ⟨z,_,c,d,hc,hd,eq⟩ := z
  have zero : homologous (imageChain F c.val) 0 := by
    change imageChain F c.val = d.val at eq
    rw [eq]
    exact same_class (c := d) (d := 0) (by rw [hd,PDSpec.cls,map_zero])
  exact ⟨c.val,⟨cycle_abs c,zero⟩,Subtype.ext hc⟩

/-- Read the cycle formulation on actual homology classes, with all labels
and scalars expressed over the target. The same change of labels acts on
the group ring and its additive quotient. -/
theorem target_coordinates [CWStructure X] [ConnectedSpace X]
    (hk : 3 ≤ k) (ho : Odd k)
    (W : Subcomplex X) (w : PDSpec.H (X := X) W.carrier (2*k))
    (pd : SmoothPDSpec.simplePair W (2*k) w)
    (f : NormalMapSpec.PairMap (X := X) W.carrier (2*k) w)
    (bd : ∃ P : SimpleSpec.SmoothPair f.rep.M (f.rep.M.model.boundary f.rep.M),
      letI := P.cw
      Subdivision.SimpleOn P.sub W f.rep.f)
    (conn : relativeConnected k (Set.range (bottom f.rep.f))) (b : f.rep.M) :
    let R := f.rep
    ∃ (F : C(Total b,Total (R.f b))) (D : Pi1 R.M b → C(Total b,Total b))
      (h : k+k = R.M.dim) (B : Chain R b k → Chain R b k → RingAt R b)
      (T : RingAt R b ≃+* Lambda (Pi1 X (R.f b)))
      (μ : HomologyKernel R b F k → Q (Pi1 X (R.f b)) k),
      (∀ z, (F z).1 = R.f z.1) ∧
      (∀ g z, F (prepend g z) = prepend (DeckSpec.inducedAt R.f b g) (F z)) ∧
      (∀ g z, D g z = prepend g z) ∧ Laws D B ∧ Counts h R.o B ∧
      (∀ g n, T (MonoidAlgebra.single g n) =
        MonoidAlgebra.single (DeckSpec.inducedAt R.f b g) n) ∧
      (∀ a, T (bar a) = bar (T a)) ∧
      ∀ x (hx : Kernel R b F x),
        (∃ d, Counted R b x d) ∧
        (∀ d, Counted R b x d → μ (kernelClass hx) = project k (T d)) ∧
        (∀ d, μ (kernelClass hx) = project k d → T (B x x) = d - bar d) ∧
        (∀ y (hy : Kernel R b F y), ∃ hxy : Kernel R b F (x+y),
          μ (kernelClass hxy) = μ (kernelClass hx) + μ (kernelClass hy) + project k (T (B x y))) ∧
        ∀ a, ∃ hxa : Kernel R b F (right D x (T.symm a)),
          ∀ d, μ (kernelClass hx) = project k d →
            μ (kernelClass hxa) = project k (bar a * d * a) := by
  let R := f.rep
  obtain ⟨bij,F,D,h,B,u,cov,eqv,act,laws,cnt,form⟩ :=
    framedKernel_of_connected_map hk ho W w pd f bd conn b
  let e := MulEquiv.ofBijective (DeckSpec.inducedAt R.f b) bij
  let T := MonoidAlgebra.mapDomainRingEquiv ℤ e
  let J := DoubleTrace.changeLabels k e.toMonoidHom
  have rel (d : RingAt R b) : J (project k d) = project k (T d) := rfl
  have inv (d : RingAt R b) : T (bar d) = bar (T d) := by
    induction d using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add,map_add,ha,hb,map_add,map_add]
    | single g n => simp [T]
  choose r hr er using kernel_representative (R := R) (b := b) (F := F) (k := k)
  let μ := fun z => J (u (r z))
  have val (x) (hx : Kernel R b F x) : μ (kernelClass hx) = J (u x) := by
    have same := congrArg Subtype.val (er (kernelClass hx))
    exact congrArg J ((form _ (hr _)).2.2.1 x hx
      (same_class (c := absCycle (hr (kernelClass hx)).1) (d := absCycle hx.1) same))
  refine ⟨F,D,h,B,T,μ,cov,eqv,act,laws,cnt,fun g n =>
    MonoidAlgebra.mapDomainRingEquiv_single e n g,inv,?_⟩
  intro x hx
  obtain ⟨ex,counts,_,diag,add,scalar⟩ := form x hx
  have back (d) (hd : μ (kernelClass hx) = project k d) : u x = project k (T.symm d) := by
    obtain ⟨v,hv⟩ := ex
    rw [val,counts v hv] at hd
    have eq := congrArg (DoubleTrace.changeLabels k e.symm.toMonoidHom) hd
    change project k (T.symm (T v)) = project k (T.symm d) at eq
    rw [T.symm_apply_apply] at eq
    exact (counts v hv).trans eq
  refine ⟨ex,fun d hd => by rw [val,counts d hd,rel],?_,?_,?_⟩
  · intro d hd
    rw [diag _ (back d hd),map_sub,inv,T.apply_symm_apply]
  · intro y hy
    obtain ⟨hxy,hadd⟩ := add y hy
    exact ⟨hxy,by rw [val,hadd,map_add,map_add,val,val,rel]⟩
  · intro a
    obtain ⟨hxa,hmul⟩ := scalar (T.symm a)
    refine ⟨hxa,fun d hd => ?_⟩
    rw [val,hmul _ (back d hd),rel,map_mul T,map_mul T,inv,T.apply_symm_apply,T.apply_symm_apply]

end IndexGeometry.TOP08.OddMiddle
