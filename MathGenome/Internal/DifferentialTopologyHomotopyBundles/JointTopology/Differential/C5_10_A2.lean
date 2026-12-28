import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DAnnulusDiskMove
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DAnnulusCylinder
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Geometry.Euclidean.Inversion.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DCap
import Mathlib.Analysis.SpecialFunctions.Sqrt
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.C5_10_A2
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DOne
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DSurfaceSum
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DGlue

noncomputable section
namespace JointTopology.LowDimension
open SmoothManifolds ModelData RegularLevels GoodProjectionData FiniteRegularity
  HandleData SurfaceSum Bands Cap Set Filter Topology
open scoped ContDiff
universe u

theorem oneManifold : oneManifoldType.{u} := DOne.classification

/-- Plot criterion for an embedded copy, also used for individual model pieces. -/
def Realized {X : Type u} [TopologicalSpace X] (P : Plots X) : Prop :=
  CompactSpace X ∧ ∃ f : X → ModelData.Euclidean 4, IsEmbedding f ∧
    ∀ x, matchesAt P (ambient id) f x

def Embeddable (X : Body.{u} 2) := Realized (charts X.smooth)

theorem immersion {X : Type u} [TopologicalSpace X] {a : ModelKind}
    (S : Manifold 2 a X) (f : X → ModelData.Euclidean 4) (hf : IsEmbedding f)
    (h : ∀ x, matchesAt (charts S) (ambient id) f x) : IsEuclideanImmersion S f := by
  have forward (c : ModelData.ModelChart 2 a X) (hc : c ∈ S.smoothStructure.val)
      (x : X) (hx : x ∈ c.source) :
      ∃ U : Set (ModelData.Euclidean 2), IsOpen U ∧ (c x).val ∈ U ∧
        ∃ F : ModelData.Euclidean 2 → ModelData.Euclidean 4, ContDiffOn ℝ ∞ F U ∧
          (fun t => F (c t).val) =ᶠ[𝓝 x] f := by
    have ht := c.map_source hx
    have plot : charts S (ModelData.modelSet 2 a) c.symm (c x) :=
      (DGlue.testChart S hc _ _ _ (c.map_target ht)).mpr
        ⟨c.symm.continuousAt ht,univ,isOpen_univ,mem_univ _,id,contDiff_id.contDiffOn,
          (c.open_target.eventually_mem ht).mono fun _ hw => congrArg Subtype.val (c.right_inv hw).symm⟩
    obtain ⟨U,o,m,F,s,e⟩ := (h _ 2 _ c.symm (c x) rfl).mp plot
    refine ⟨U,o,m,F,s,?_⟩
    filter_upwards [(c.continuousAt hx).eventually e,c.open_source.eventually_mem hx] with y ey hy
    exact ey.trans (congrArg f (c.left_inv hy))
  refine ⟨fun x => ⟨hf.continuous.continuousAt,fun c hc hx => forward c hc x hx⟩,?_⟩
  intro c hc x hx
  let e := hf.toHomeomorph
  have back : charts S (range f) e.symm (e x) := by
    apply (h _ 4 _ e.symm (e x) rfl).mpr
    refine ⟨univ,isOpen_univ,mem_univ _,id,contDiff_id.contDiffOn,Eventually.of_forall fun p => ?_⟩
    exact congrArg Subtype.val (e.apply_symm_apply p).symm
  obtain ⟨V,o,m,G,g,eg⟩ := back.2 c hc (by simpa using hx)
  have eq : G ∘ f =ᶠ[𝓝 x] fun y => (c y).val := by
    filter_upwards [e.continuous.continuousAt.eventually eg] with y hy
    exact hy.trans (congrArg (fun t => (c t).val) (e.symm_apply_apply y))
  obtain ⟨U,u,p,F,s,ef⟩ := forward c hc x hx
  have fd := ((s.contDiffAt (u.mem_nhds p)).differentiableAt (by simp)).hasFDerivAt
  rw [coordinateDerivative_eq c f x hx _ ⟨F,fd,ef⟩]
  have gd : DifferentiableAt ℝ G (F (c x).val) := by
    rw [ef.eq_of_nhds]
    exact (g.contDiffAt (o.mem_nhds m)).differentiableAt (by simp)
  have inv := extension_independence c (fun y => (c y).val) x hx _ _
    ⟨G ∘ F,gd.hasFDerivAt.comp _ fd,(ef.fun_comp G).trans eq⟩ ⟨id,hasFDerivAt_id _,.rfl⟩
  intro v w hv
  have h' := congrArg (fderiv ℝ G (F (c x).val)) hv
  change ((fderiv ℝ G (F (c x).val)).comp (fderiv ℝ F (c x).val)) v =
    ((fderiv ℝ G (F (c x).val)).comp (fderiv ℝ F (c x).val)) w at h'
  rw [inv] at h'
  exact h'

theorem embedding {X : Body.{u} 2} (h : Embeddable X) :
    ∃ T : Manifold 4 .euclidean (ModelData.Euclidean 4), RegularLevelData.HasStandardEuclideanChart T ∧
      ∃ f : X.X → ModelData.Euclidean 4, IsSmoothEmbedding X.smooth T f := by
  obtain ⟨comp,f,hf,h⟩ := h
  have std := standardEuclideanManifold_standard 4
  exact ⟨_,std,f,WeakWhitney.compactEmbedding _ _ _ (WeakWhitney.toSmoothImmersion _ _ _
    std (immersion X.smooth f hf h)) hf.injective⟩

theorem change {X Y : Body.{u} 2} (h : Embeddable X) (e : Unchanged X Y) :
    Embeddable Y := by
  obtain ⟨comp,f,hf,p⟩ := h
  obtain ⟨j,hj,i,hi,l,r⟩ := e
  let a : X.X ≃ₜ Y.X := ⟨⟨j,i,l,r⟩,continuous_iff_continuousAt.mpr fun x => (hj x).1,
    continuous_iff_continuousAt.mpr fun y => (hi y).1⟩
  refine ⟨a.compactSpace,f ∘ i,hf.comp a.symm.isEmbedding,?_⟩
  intro y d s g z _
  exact (DGlue.diffeoPlots (S := Y.smooth) (T := X.smooth) (f := i)
    ⟨hi,j,hj,r,l⟩ g z).trans (p _ d s (i ∘ g) z rfl)

theorem sphereRealized : Realized (X := HandleData.Sphere 3) (ambient Subtype.val) := by
  let A : V 3 → ModelData.Euclidean 4 := fun v => Fin.cons 0 ((EuclideanSpace.equiv (Fin 3) ℝ) v)
  let B : ModelData.Euclidean 4 → V 3 := fun v => (EuclideanSpace.equiv (Fin 3) ℝ).symm (fun i => v i.succ)
  have ba (v : V 3) : B (A v) = v := by simp [A,B]
  have sa : ContDiff ℝ ∞ A := by
    apply contDiff_pi.mpr
    intro i
    cases i using Fin.cases with
    | zero => simp [A]; exact contDiff_const
    | succ i =>
      simp only [A,Fin.cons_succ]
      fun_prop
  have sb : ContDiff ℝ ∞ B := by unfold B; fun_prop
  have comp : CompactSpace (HandleData.Sphere 3) := isCompact_iff_compactSpace.mp (by
    change IsCompact {v : V 3 | ‖v‖ = 1}
    simpa [Metric.sphere] using isCompact_sphere (0 : V 3) 1)
  have inj : Function.Injective A := Function.LeftInverse.injective (g := B) ba
  refine ⟨comp,A ∘ Subtype.val,
    ((sa.continuous.comp continuous_subtype_val).isClosedEmbedding
      (inj.comp Subtype.val_injective)).isEmbedding,?_⟩
  intro x d s g z _
  constructor
  · rintro ⟨U,o,h,F,t,q⟩
    exact ⟨U,o,h,A ∘ F,sa.comp_contDiffOn t,q.fun_comp A⟩
  · rintro ⟨U,o,h,F,t,q⟩
    refine ⟨U,o,h,B ∘ F,sb.comp_contDiffOn t,?_⟩
    filter_upwards [q] with y hy
    exact (congrArg B hy).trans (ba _)

abbrev R4 := ModelData.Euclidean 4

theorem matchThrough {X : Type*} [TopologicalSpace X] {Y : Body.{u} 2}
    {P : Plots X} {i : X → Y.X} {x : X}
    (hi : IsEmbedding i) (o : range i ∈ 𝓝 (i x)) (p : matchesAt P (charts Y.smooth) i x)
    {f : Y.X → R4} (hf : IsEmbedding f)
    (h : matchesAt P (ambient id) (f ∘ i) x) :
    matchesAt (charts Y.smooth) (ambient id) f (i x) := by
  intro d s g z eq
  have step (c : ContinuousAt g z) : charts Y.smooth s g z ↔ ambient id s (f ∘ g) z := by
    let : Nonempty X := ⟨x⟩
    let k := Function.invFun i ∘ g
    have m : range i ∈ 𝓝 (g z) := eq.symm ▸ o
    have e : i ∘ k =ᶠ[𝓝 z] g := (c.eventually m).mono fun _ hy => Function.invFun_eq hy
    have kz : k z = x := hi.injective (e.eq_of_nhds.trans eq)
    have a := (p d s k z kz).symm.trans (h d s k z kz)
    refine (DGlue.chartsCongr Y.smooth e).symm.trans (a.trans ?_)
    constructor
    · rintro ⟨U,o,m,F,t,q⟩
      exact ⟨U,o,m,F,t,q.trans (e.fun_comp f)⟩
    · rintro ⟨U,o,m,F,t,q⟩
      exact ⟨U,o,m,F,t,q.trans (e.symm.fun_comp f)⟩
  refine ⟨fun p => (step p.1).mp p,fun b => (step ?_).mpr b⟩
  obtain ⟨U,o,m,F,t,q⟩ := b
  exact hf.isInducing.continuousAt_iff.mpr
    (((t.continuousOn.continuousAt (o.mem_nhds m)).comp continuousAt_subtype_val).congr q)

theorem localMatch {X : Type*} [TopologicalSpace X] {Y : Body.{u} 2}
    {P : Plots X} {i : X → Y.X} (hi : openProduct P (charts Y.smooth) i)
    {f : Y.X → R4} (hf : IsEmbedding f)
    (h : ∀ x, matchesAt P (ambient id) (f ∘ i) x) (x : X) :
    matchesAt (charts Y.smooth) (ambient id) f (i x) := by
  exact matchThrough (Y := Y) hi.1.isEmbedding
    (hi.1.isOpen_range.mem_nhds (mem_range_self x)) (hi.2 x) hf (h x)

theorem union {X : Type u} {Z : Type} [TopologicalSpace X] [TopologicalSpace Z]
    {P : Plots X} {Q : Plots Z} {Y : Body.{u} 2}
    (hx : Realized P) (hz : Realized Q) (e : X ⊕ Z ≃ₜ Y.X)
    (l : openProduct P (charts Y.smooth) (e ∘ Sum.inl))
    (r : openProduct Q (charts Y.smooth) (e ∘ Sum.inr)) : Embeddable Y := by
  obtain ⟨cx,f,hf,p⟩ := hx
  obtain ⟨cz,g,hg,q⟩ := hz
  obtain ⟨a,ha⟩ := (isCompact_range (show Continuous (fun x => f x 0) from
    (continuous_apply 0).comp hf.continuous)).bddAbove
  obtain ⟨b,hb⟩ := (isCompact_range (show Continuous (fun z => g z 0) from
    (continuous_apply 0).comp hg.continuous)).bddBelow
  let v : R4 := fun _ => a - b + 1
  let k : Z → R4 := fun z => g z + v
  have dis (x : X) (z : Z) : f x ≠ k z := by
    intro he
    have h0 : f x 0 = g z 0 + (a - b + 1) := congrFun he 0
    have hx : f x 0 ≤ a := ha (mem_range_self x)
    have hz : b ≤ g z 0 := hb (mem_range_self z)
    linarith
  have inj : Function.Injective (Sum.elim f k) := by
    rintro (x|x) (z|z) h
    · exact congrArg Sum.inl (hf.injective h)
    · exact (dis x z h).elim
    · exact (dis z x h.symm).elim
    · exact congrArg Sum.inr (hg.injective (add_right_cancel (show g x + v = g z + v from h)))
  have cont : Continuous (Sum.elim f k) := continuous_sum_dom.mpr
    ⟨hf.continuous,hg.continuous.add continuous_const⟩
  let F := Sum.elim f k ∘ e.symm
  have emb : IsEmbedding F := (cont.isClosedEmbedding inj).isEmbedding.comp e.symm.isEmbedding
  refine ⟨e.compactSpace,F,emb,?_⟩
  intro y
  obtain ⟨x|z,rfl⟩ := e.surjective y
  · apply localMatch (Y := Y) l emb _ x
    rwa [show F ∘ (e ∘ Sum.inl) = f by ext; simp [F]]
  · apply localMatch (Y := Y) r emb _ z
    rw [show F ∘ (e ∘ Sum.inr) = k by ext; simp [F]]
    intro w d s j t _
    refine (q _ d s j t rfl).trans ?_
    constructor
    · rintro ⟨U,o,m,A,u,h⟩
      exact ⟨U,o,m,fun y => A y + v,u.add contDiffOn_const,h.mono fun _ h' => congrArg (· + v) h'⟩
    · rintro ⟨U,o,m,A,u,h⟩
      refine ⟨U,o,m,fun y => A y - v,u.sub contDiffOn_const,h.mono fun y h' => ?_⟩
      exact (congrArg (· - v) h').trans (add_sub_cancel_right _ _)

open GlueData

def TubeStep : Prop :=
  ∀ {C D : Input.{u} 1} {P : Joined C} {Q : Joined D},
    Embeddable (resultBody P) → connectedSumValue D C P Q → Embeddable (resultBody Q)

def JoinStep : Prop :=
  ∀ {E H J : Input.{u} 1} {A : Joined E} {T : Joined H} {R : Joined J},
    Full E → Disks E.N 1 → Full H → Disks H.N 1 → Full J → J.M = E.M → J.N = H.M →
    Embeddable (resultBody A) → Embeddable (resultBody T) → Embeddable (resultBody R)

def MappingTori : Prop :=
  ∀ {H : Input.{u} 1} (T : Joined H) (twist : Bool), Annulus.Standard T.smooth twist →
    Embeddable (resultBody T)

def ProjectivePlane : Prop :=
  ∀ G : Bundles.Projective.Geometry ℝ 2 2, Realized (charts G.model)

theorem reverse {X Y : Body.{u} 2} (e : Unchanged X Y) : Unchanged Y X := by
  obtain ⟨f,s,g,t,l,r⟩ := e
  exact ⟨g,t,f,s,r,l⟩

theorem generatedEmbedding (rp : ProjectivePlane) (mt : MappingTori.{u})
    (tube : TubeStep.{u}) (join : JoinStep.{u}) {W : Body.{u} 2} (h : Generated W) :
    Embeddable W := by
  induction h with
  | empty X he =>
    let f : X.X → R4 := fun _ => 0
    have c : Continuous f := continuous_const
    exact ⟨inferInstance,f,(c.isClosedEmbedding (fun x => isEmptyElim x)).isEmbedding,
      fun x => isEmptyElim x⟩
  | change _ e ih => exact change ih e
  | birth _ e l r ih => exact union ih sphereRealized e l r
  | crosscap _ sum ih =>
    obtain ⟨C,D,P,Q,G,e,l,r,_,_,s,b⟩ := sum
    have hp : Embeddable (resultBody P) := union ih (rp G) e l r
    exact change (tube hp s) (reverse b)
  | tube _ sum ih => exact tube ih sum
  | @selfTube C D P Q _ twist sum ih =>
    obtain ⟨E,H,J,A,T,R,fe,de,fh,dh,fj,jm,jn,st,eq,e,hp,_⟩ := sum
    have a : Embeddable (resultBody A) := change ih (reverse ⟨e,hp⟩)
    exact change (join (R := R) fe de fh dh fj jm jn a (mt T twist st)) eq

theorem closedSurfaceOfSteps (dec : decompositionType.{u}) (rp : ProjectivePlane)
    (mt : MappingTori.{u}) (tube : TubeStep.{u}) (join : JoinStep.{u}) :
    closedSurfaceType.{u} := by
  intro a M top con S cl
  let W : HandleData.Closed 2 := ⟨⟨M,a,S⟩,cl⟩
  exact embedding (generatedEmbedding rp mt tube join (dec W con))

end JointTopology.LowDimension

namespace JointTopology.LowDimension.RP
open Bundles.Projective HandleData SmoothManifolds.ModelData Set Filter Topology
open scoped ContDiff
abbrev L := Lines ℝ 2
abbrev Vec := Fin 3 → ℝ
abbrev Mat := Fin 3 → Vec
variable (G : Geometry ℝ 2 2)

include G in
theorem repExists (p : L) : ∃ v ∈ p.space, ∃ i : Fin 3, v i.val ≠ 0 := by
  obtain ⟨i,h⟩ := G.covers p
  rw [G.source] at h
  obtain ⟨v,m,n⟩ := h
  exact ⟨v,m,i,n⟩

def rep (p : L) := (repExists G p).choose
def v (p : L) : Vec := fun i => rep G p i.val

theorem pivot {i : Fin 3} {p : L} : p ∈ (G.chart i).source ↔ v G p i ≠ 0 := by
  rw [G.source]
  obtain ⟨mem,j,hj⟩ := (repExists G p).choose_spec
  refine ⟨fun h eq => ?_, fun h => ⟨rep G p,mem,h⟩⟩
  obtain ⟨e,he⟩ := G.linear i p h
  have z : (⟨rep G p,mem⟩ : p.space) = 0 := e.injective (by rw [map_zero,he]; exact eq)
  exact hj (congrFun (congrArg Subtype.val z) j.val)

def den (x : Vec) := x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2
def proj (x : Vec) : Mat := fun i j => x i * x j / den x
def matrix (p : L) := proj (v G p)

theorem pos {x : Vec} {i : Fin 3} (h : x i ≠ 0) : 0 < den x := by
  unfold den
  fin_cases i <;> simp at h <;> nlinarith [sq_pos_of_ne_zero h]

theorem positive (p : L) : 0 < den (v G p) := by
  obtain ⟨i,h⟩ := G.covers p
  exact pos ((pivot G).mp h)

def lift (i : Fin 3) (y : Euclidean 2) : Vec := i.insertNth 1 (G.coords.symm y)

theorem liftPlot (i : Fin 3) : ContDiff ℝ ∞ (fun y => proj (lift G i y)) := by
  have h : ∀ j, ContDiff ℝ ∞ (fun y => lift G i y j) := by
    rw [Fin.forall_iff_succAbove i]
    constructor
    · simp only [lift,Fin.insertNth_apply_same]; exact contDiff_const
    · intro j
      simp only [lift,Fin.insertNth_apply_succAbove]
      fun_prop
  apply contDiff_pi.mpr
  intro j
  apply contDiff_pi.mpr
  intro k
  exact ((h j).mul (h k)).div ((((h 0).pow 2).add ((h 1).pow 2)).add ((h 2).pow 2))
    fun y => (pos (x := lift G i y) (i := i) (by simp [lift])).ne'

theorem chart {i : Fin 3} {p : L} (h : p ∈ (G.chart i).source) :
    (G.chart i p).val = G.coords (fun j => v G p (i.succAbove j) / v G p i) :=
  G.formula _ _ _ (repExists G p).choose_spec.1 ((pivot G).mp h)

theorem formula {i : Fin 3} {p : L} (h : p ∈ (G.chart i).source) :
    proj (lift G i (G.chart i p).val) = matrix G p := by
  have n := (pivot G).mp h
  have e : ∀ j, lift G i (G.chart i p).val j = v G p j / v G p i := by
    rw [Fin.forall_iff_succAbove i,chart G h]
    simp [lift,n]
  funext j k
  unfold matrix proj den
  simp only [e,div_pow,← add_div,div_mul_div_comm,← sq]
  rw [div_div_div_cancel_right₀ (pow_ne_zero 2 n)]

theorem inj : Function.Injective (matrix G) := by
  intro p q eq
  obtain ⟨i,m⟩ := G.covers p
  have a := (pivot G).mp m
  have non (w : L) : matrix G w i i ≠ 0 ↔ v G w i ≠ 0 := by
    simp [matrix,proj,(positive G w).ne']
  have b := (non q).mp (eq ▸ (non p).mpr a)
  have n := (pivot G).mpr b
  apply (G.chart i).injOn m n
  apply Subtype.ext
  rw [chart G m,chart G n]
  have ratio (w : L) (nw : v G w i ≠ 0) (j : Fin 3) :
      matrix G w i j / matrix G w i i = v G w j / v G w i := by
    unfold matrix proj
    rw [div_div_div_cancel_right₀ (positive G w).ne',mul_div_mul_left _ _ nw]
  congr 1
  funext j
  rw [← ratio p a,← ratio q b,eq]

def code (m : Mat) : R4 := ![m 0 0 - m 1 1, 2*m 0 1, m 0 2, m 1 2]
def decode (w : R4) (r : ℝ) : Mat :=
  ![![(r+w 0)/2, w 1/2, w 2], ![w 1/2,(r-w 0)/2,w 3], ![w 2,w 3,1-r]]
def radius (m : Mat) := m 0 0 + m 1 1
def first (w : R4) := w 0 ^ 2 + w 1 ^ 2
def second (w : R4) := 1 - 4*(w 2 ^ 2 + w 3 ^ 2)

theorem restore (p : L) :
    decode (code (matrix G p)) (radius (matrix G p)) = matrix G p := by
  have h := (positive G p).ne'
  funext i j
  fin_cases i <;> fin_cases j <;> simp [decode,code,radius,matrix,proj] <;>
    field_simp; unfold den; ring

theorem first_eq (p : L) : first (code (matrix G p)) = radius (matrix G p) ^ 2 := by
  simp [first,code,radius,matrix,proj]
  ring

theorem second_eq (p : L) :
    second (code (matrix G p)) = (1 - 2 * radius (matrix G p)) ^ 2 := by
  have h := (positive G p).ne'
  simp [second,code,radius,matrix,proj]
  field_simp
  unfold den
  ring

theorem retrieve (p : L) :
    √(first (code (matrix G p))) = radius (matrix G p) := by
  rw [first_eq, Real.sqrt_sq]
  unfold radius matrix proj
  have h := positive G p
  exact add_nonneg (div_nonneg (mul_self_nonneg _) h.le) (div_nonneg (mul_self_nonneg _) h.le)

theorem codeSmooth : ContDiff ℝ ∞ code := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [code] <;> fun_prop

theorem decodeSmooth : ContDiff ℝ ∞ (fun x : R4 × ℝ => decode x.1 x.2) := by
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  fin_cases i <;> fin_cases j <;> simp [decode] <;> fun_prop

theorem continuousMatrix : Continuous (matrix G) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  obtain ⟨i,h⟩ := G.covers p
  exact ((liftPlot G i).continuous.continuousAt.comp
    (continuousAt_subtype_val.comp ((G.chart i).continuousAt h))).congr
      (((G.chart i).open_source.eventually_mem h).mono fun _ m => formula G m)

theorem codeEmb : IsEmbedding (code ∘ matrix G) := by
  have := G.closed.1
  apply (codeSmooth.continuous.comp (continuousMatrix G)).isClosedEmbedding _ |>.isEmbedding
  intro p q e
  apply inj G
  have h (x : L) : decode (code (matrix G x)) √(first (code (matrix G x))) = matrix G x := by
    rw [retrieve,restore]
  exact (h p).symm.trans ((congrArg (fun w => decode w √(first w)) e).trans (h q))

variable {d : ℕ} {s : Set (Euclidean d)} {z : s}

theorem inversePlot {g : s → L} (hc : ContinuousAt g z)
    (a : ambient id s ((code ∘ matrix G) ∘ g) z) :
    ambient id s (matrix G ∘ g) z := by
  obtain ⟨U,o,m,F,t,h⟩ := a
  have aux (A : R4 → ℝ) (sa : ContDiff ℝ ∞ A) (nz : A (F z.val) ≠ 0)
      (b : ℝ → ℝ) (sb : ContDiff ℝ ∞ b)
      (e : ∀ᶠ y in 𝓝 z, b √(A (F y.val)) = radius (matrix G (g y))) :
      ambient id s (matrix G ∘ g) z := by
    let W := U ∩ (A ∘ F) ⁻¹' {0}ᶜ
    have t' := sa.comp_contDiffOn t
    have wo : IsOpen W := t'.continuousOn.isOpen_inter_preimage o isClosed_singleton.isOpen_compl
    have ss : ContDiffOn ℝ ∞ (fun x => √(A (F x))) W :=
      (t'.mono inter_subset_left).sqrt fun x hx => hx.2
    refine ⟨W,wo,⟨m,nz⟩,_,decodeSmooth.comp_contDiffOn
      ((t.mono inter_subset_left).prodMk (sb.comp_contDiffOn ss)),?_⟩
    filter_upwards [e,h] with y ey hy
    change decode (F y.val) (b √(A (F y.val))) = matrix G (g y)
    rw [ey,show F y.val = code (matrix G (g y)) from hy,restore]
  have hz : F z.val = code (matrix G (g z)) := h.eq_of_nhds
  by_cases r : radius (matrix G (g z)) = 0
  · apply aux second (by unfold second; fun_prop) (by rw [hz,second_eq,r]; norm_num)
      (fun t => (1-t)/2) (by fun_prop)
    have c : ContinuousAt (fun y => radius (matrix G (g y))) z :=
      (show Continuous radius by unfold radius; fun_prop).continuousAt.comp
        ((continuousMatrix G).continuousAt.comp hc)
    filter_upwards [h,c.eventually (gt_mem_nhds (show radius (matrix G (g z)) < 1/2 by
      rw [r]; norm_num))] with y hy sm
    change radius (matrix G (g y)) < 1/2 at sm
    rw [show F y.val = code (matrix G (g y)) from hy,second_eq,Real.sqrt_sq (by linarith)]
    ring
  · apply aux first (by unfold first; fun_prop) (by rw [hz,first_eq]; exact pow_ne_zero _ r)
      id contDiff_id
    filter_upwards [h] with y hy
    rw [show F y.val = code (matrix G (g y)) from hy]
    exact retrieve G _

theorem projectivePlane : ProjectivePlane := by
  intro G
  refine ⟨G.closed.1,_,codeEmb G,?_⟩
  intro p d s g z _
  obtain ⟨i,h⟩ := G.covers (g z)
  rw [DGlue.testChart G.model (G.smooth i) s g z h]
  constructor
  · rintro ⟨c,U,o,m,F,t,e⟩
    refine ⟨U,o,m,_,codeSmooth.comp_contDiffOn ((liftPlot G i).comp_contDiffOn t),?_⟩
    filter_upwards [e,c.eventually ((G.chart i).open_source.eventually_mem h)] with y ey hy
    change code (proj (lift G i (F y.val))) = code (matrix G (g y))
    rw [show F y.val = (G.chart i (g y)).val from ey,formula G hy]
  intro a
  have c : ContinuousAt g z := by
    obtain ⟨U,o,m,F,t,q⟩ := a
    exact (codeEmb G).isInducing.continuousAt_iff.mpr
      (((t.continuousOn.continuousAt (o.mem_nhds m)).comp continuousAt_subtype_val).congr q)
  refine ⟨c,?_⟩
  obtain ⟨U,o,m,F,t,e⟩ := inversePlot G c a
  let W := U ∩ (fun y => F y i i) ⁻¹' {0}ᶜ
  have sm (k : Fin 3) : ContDiffOn ℝ ∞ (fun y => F y i k) U :=
    (contDiffOn_pi.mp (contDiffOn_pi.mp t i) k)
  have wo : IsOpen W := (sm i).continuousOn.isOpen_inter_preimage o isClosed_singleton.isOpen_compl
  have nz : F z.val i i ≠ 0 := by
    rw [show F z.val = matrix G (g z) from e.eq_of_nhds]
    simp [matrix,proj,(positive G _).ne',(pivot G).mp h]
  have smooth : ContDiffOn ℝ ∞ (fun y j => F y i (i.succAbove j) / F y i i) W := by
    apply contDiffOn_pi.mpr
    exact fun j => ((sm _).mono inter_subset_left).div ((sm _).mono inter_subset_left)
      (fun y hy => hy.2)
  refine ⟨W,wo,⟨m,nz⟩,_,G.coords.contDiff.comp_contDiffOn smooth,?_⟩
  filter_upwards [e,c.eventually ((G.chart i).open_source.eventually_mem h)] with y ey hy
  change G.coords (fun j => F y.val i (i.succAbove j) / F y.val i i) = (G.chart i (g y)).val
  rw [chart G hy,show F y.val = matrix G (g y) from ey]
  congr 1
  funext j
  unfold matrix proj
  rw [div_div_div_cancel_right₀ (positive G _).ne',mul_div_mul_left _ _ ((pivot G).mp hy)]

end JointTopology.LowDimension.RP
namespace JointTopology.LowDimension.MT
open HandleData Cap Cap.Polar Set Filter Topology Real
open scoped ContDiff
abbrev Plane := ℝ × ℝ
abbrev Space := ℂ × ℂ

def spinArg (b : Bool) (y : ℝ) := if b then π*y else 0

def model (b : Bool) (p : Plane) : Space :=
  ((↑(2 + cos p.1) : ℂ) * ray (period*p.2), (sin p.1 : ℂ) * ray (spinArg b p.2))

theorem smoothSpin (b : Bool) : ContDiff ℝ ∞ (spinArg b) := by
  unfold spinArg; cases b <;> simp <;> fun_prop

theorem smooth (b : Bool) : ContDiff ℝ ∞ (model b) :=
  ((Complex.ofRealCLM.contDiff.comp (contDiff_const.add contDiff_fst.cos)).mul
    (ray_smooth.comp (contDiff_const.mul contDiff_snd))).prodMk
    ((Complex.ofRealCLM.contDiff.comp contDiff_fst.sin).mul
      (ray_smooth.comp ((smoothSpin b).comp contDiff_snd)))

theorem rayCoords (x : ℝ) : ray x = (cos x : ℂ) + (sin x : ℂ) * Complex.I :=
  Complex.exp_ofReal_mul_I x

theorem spinShift (b : Bool) (y : ℝ) (n : ℤ) :
    ray (spinArg b (y+n)) =
      if b = true ∧ Odd n then -ray (spinArg b y) else ray (spinArg b y) := by
  cases b
  · simp [spinArg]
  simp only [spinArg,ite_true,true_and]
  have shift (k : ℤ) : ray (π*y + k * (2*π)) = ray (π*y) :=
    congrArg Subtype.val (_root_.Circle.exp_eq_exp.mpr ⟨k,rfl⟩)
  split
  next h =>
    obtain ⟨k,rfl⟩ := h
    rw [show π*(y+↑(2*k+1)) = π*y + k * (2*π) + π by push_cast; ring,ray_add,shift,
      rayCoords π,cos_pi,sin_pi]
    simp
  next h =>
    obtain ⟨k,rfl⟩ := Int.not_odd_iff_even.mp h
    rw [show π*(y+↑(k+k)) = π*y + k * (2*π) by push_cast; ring,shift]

theorem rad (b : Bool) (p : Plane) : ‖(model b p).1‖ = 2 + cos p.1 := by
  simp only [model,norm_mul,ray_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (show 0 < 2 + cos p.1 by linarith [neg_one_le_cos p.1])]

theorem fibers (b : Bool) (p q : Plane) : model b p = model b q ↔
    ∃ m n : ℤ, q.2 = p.2 + n ∧
      q.1 = (if b = true ∧ Odd n then -p.1 else p.1) + m * period := by
  have base : model b p = model b q ↔ cos p.1 = cos q.1 ∧
      ray (period*p.2) = ray (period*q.2) ∧
      (sin p.1 : ℂ) * ray (spinArg b p.2) = (sin q.1 : ℂ) * ray (spinArg b q.2) := by
    constructor
    · intro e
      have h := rad b p
      rw [e,rad] at h
      have c : cos p.1 = cos q.1 := by linarith
      refine ⟨c,?_,congrArg Prod.snd e⟩
      have k : (↑(2 + cos p.1) : ℂ) * ray (period*p.2) =
          (↑(2 + cos q.1) : ℂ) * ray (period*q.2) := congrArg Prod.fst e
      rw [← c] at k
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (by linarith [neg_one_le_cos p.1])) k
    · rintro ⟨c,r,t⟩
      exact Prod.ext (by simp only [model,c,r]) t
  have angleEq (x y : ℝ) : (∃ m : ℤ, y = x + m * period) ↔ cos x = cos y ∧ sin x = sin y := by
    have a : (∃ m : ℤ, y = x + m * period) ↔ ray x = ray y :=
      _root_.Circle.exp_eq_exp.symm.trans (eq_comm.trans Subtype.ext_iff)
    rw [a,rayCoords,rayCoords]
    simp only [Complex.ext_iff,Complex.add_re,Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,Complex.add_im,Complex.mul_im]; simp
  rw [base]
  constructor
  · rintro ⟨c,r,t⟩
    obtain ⟨n,h⟩ := _root_.Circle.exp_eq_exp.mp (Subtype.ext r.symm)
    have e : q.2 = p.2 + n := by
      unfold period at h
      apply mul_left_cancel₀ (show (2:ℝ)*π ≠ 0 by positivity)
      rw [h]; ring
    rw [e,spinShift] at t
    suffices ∃ m : ℤ, q.1 = (if b = true ∧ Odd n then -p.1 else p.1) + m * period by
      obtain ⟨m,s⟩ := this
      exact ⟨m,n,e,s⟩
    rw [angleEq]
    by_cases hh : b = true ∧ Odd n <;> simp only [hh,true_and,ite_true,ite_false] at t ⊢
    · rw [mul_neg,← neg_mul] at t
      simp only [cos_neg,sin_neg,c,true_and]
      exact Complex.ofReal_injective (by rw [Complex.ofReal_neg, mul_right_cancel₀ (ray_ne _) t,neg_neg])
    · exact ⟨c,Complex.ofReal_injective (mul_right_cancel₀ (ray_ne _) t)⟩
  · rintro ⟨m,n,e,h⟩
    obtain ⟨c,t⟩ := (angleEq _ _).mp ⟨m,h⟩
    rw [e,spinShift]
    have r : ray (period*p.2) = ray (period*(p.2+n)) :=
      congrArg Subtype.val (_root_.Circle.exp_eq_exp.mpr ⟨n,by unfold period; ring⟩).symm
    refine ⟨by simpa [apply_ite Real.cos] using c,r,?_⟩
    by_cases hh : b = true ∧ Odd n <;> simp only [hh,true_and,ite_true,ite_false] at t ⊢ <;> rw [← t]; simp

def unit (w : Space) := w.1 / (‖w.1‖ : ℂ)
def recoverY (p : Plane) (w : Space) := Polar.angle (period*p.2) (unit w) / period
def phase (b : Bool) (p : Plane) (w : Space) :=
  (↑(‖w.1‖-2) : ℂ) + (w.2 / ray (spinArg b (recoverY p w))) * Complex.I
def recover (b : Bool) (p : Plane) (w : Space) :=
  (Polar.angle p.1 (phase b p w),recoverY p w)

theorem unit_eq (b : Bool) (p : Plane) : unit (model b p) = ray (period*p.2) := by
  unfold unit
  rw [rad]
  exact (div_eq_iff (Complex.ofReal_ne_zero.mpr (by linarith [neg_one_le_cos p.1]))).mpr
    (mul_comm _ _)

theorem recoverY_eq (b : Bool) (p : Plane) : recoverY p ∘ model b =ᶠ[𝓝 p] Prod.snd := by
  have hc : Continuous (fun q : Plane => period*q.2) := by fun_prop
  filter_upwards [(hc.tendsto p).eventually (angle_ray _)] with q h
  change Polar.angle (period*p.2) (unit (model b q)) / period = q.2
  rw [unit_eq,show Polar.angle (period*p.2) (ray (period*q.2)) = period*q.2 from h]
  exact mul_div_cancel_left₀ _ (by unfold period; positivity)

theorem phase_eq (b : Bool) (p : Plane) : phase b p ∘ model b =ᶠ[𝓝 p] ray ∘ Prod.fst := by
  filter_upwards [recoverY_eq b p] with q h
  change phase b p (model b q) = ray q.1
  unfold phase
  rw [rad,show recoverY p (model b q) = q.2 from h,rayCoords q.1]
  simp [model,ray_ne]

theorem recover_eq (b : Bool) (p : Plane) : recover b p ∘ model b =ᶠ[𝓝 p] id := by
  filter_upwards [recoverY_eq b p,phase_eq b p,
    (continuous_fst.tendsto p).eventually (angle_ray _)] with q a h e
  exact Prod.ext ((congrArg (Polar.angle p.1) h).trans e) a

theorem localAngle (t : ℝ) : ∀ᶠ z in 𝓝 (ray t), ContDiffAt ℝ ∞ (Polar.angle t) z := by
  have c : Continuous (fun z : ℂ => z / ray t) := continuous_id.div_const _
  have h : ray t / ray t ∈ Complex.slitPlane := by
    rw [div_self (ray_ne t)]; exact Complex.one_mem_slitPlane
  exact ((c.tendsto _).eventually (Complex.isOpen_slitPlane.eventually_mem h)).mono
    fun _ hz => angle_smooth hz

theorem recover_smooth (b : Bool) (p : Plane) :
    ∀ᶠ w in 𝓝 (model b p), ContDiffAt ℝ ∞ (recover b p) w := by
  have n : ∀ᶠ w in 𝓝 (model b p), w.1 ≠ 0 := by
    have nz : (model b p).1 ≠ 0 := norm_pos_iff.mp (by rw [rad]; linarith [neg_one_le_cos p.1])
    exact continuous_fst.continuousAt.eventually_ne nz
  have u : ∀ᶠ w in 𝓝 (model b p), ContDiffAt ℝ ∞ unit w := by
    filter_upwards [n] with w h
    have s : ContDiffAt ℝ ∞ (fun x : Space => (‖x.1‖ : ℂ)) w :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp w (contDiffAt_fst.norm ℂ h)
    unfold unit
    simp only [div_eq_mul_inv]
    exact contDiffAt_fst.mul (s.inv (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h)))
  have sy : ∀ᶠ w in 𝓝 (model b p), ContDiffAt ℝ ∞ (recoverY p) w := by
    have c : Tendsto unit (𝓝 (model b p)) (𝓝 (ray (period*p.2))) := by
      rw [← unit_eq b]; exact u.self_of_nhds.continuousAt
    filter_upwards [u,c.eventually (localAngle _)] with w h t
    exact (t.comp _ h).div_const _
  have ph : ∀ᶠ w in 𝓝 (model b p), ContDiffAt ℝ ∞ (phase b p) w := by
    filter_upwards [n,sy] with w h t
    have a : ContDiffAt ℝ ∞ (fun x => ray (spinArg b (recoverY p x))) w :=
      ray_smooth.contDiffAt.comp w ((smoothSpin b).contDiffAt.comp w t)
    have d : ContDiffAt ℝ ∞ (fun x : Space => x.2 / ray (spinArg b (recoverY p x))) w := by
      simp only [div_eq_mul_inv]
      exact contDiffAt_snd.mul (a.inv (ray_ne _))
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp w
      ((contDiffAt_fst.norm ℂ h).sub contDiffAt_const)).add
      (d.mul contDiffAt_const)
  have c : Tendsto (phase b p) (𝓝 (model b p)) (𝓝 (ray p.1)) := by
    rw [← show phase b p (model b p) = ray p.1 from (phase_eq b p).eq_of_nhds]
    exact ph.self_of_nhds.continuousAt
  filter_upwards [sy,ph,c.eventually (localAngle _)] with w h t a
  exact (a.comp _ t).prodMk h

def coord : Space ≃L[ℝ] R4 := ContinuousLinearEquiv.ofFinrankEq (by
  simp [Module.finrank_prod, R4,SmoothManifolds.ModelData.Euclidean])

theorem patch (b : Bool) {U : Set Plane} (emb : IsEmbedding (fun y : U => coord (model b y.val))) (u : U) :
    matchesAt (ambient Subtype.val) (ambient id) (fun y : U => coord (model b y.val)) u := by
  intro d s g z _
  constructor
  · rintro ⟨V,o,m,F,t,e⟩
    exact ⟨V,o,m,_,coord.contDiff.comp_contDiffOn ((smooth b).comp_contDiffOn t),
      e.fun_comp (coord ∘ model b)⟩
  rintro ⟨V,o,m,F,t,e⟩
  let A := coord.symm ∘ F
  have sa : ContDiffOn ℝ ∞ A V := coord.symm.contDiff.comp_contDiffOn t
  have h : ∀ᶠ y in 𝓝 z, A y.val = model b (g y).val := by
    filter_upwards [e] with y hy
    exact (congrArg coord.symm hy).trans (coord.symm_apply_apply _)
  let p := (g z).val
  have cn : Tendsto A (𝓝 z.val) (𝓝 (model b p)) := by
    rw [← show A z.val = model b p from h.self_of_nhds]
    exact sa.continuousOn.continuousAt (o.mem_nhds m)
  obtain ⟨W,sub,wo,wz⟩ := mem_nhds_iff.mp
    ((o.eventually_mem m).and (cn.eventually (recover_smooth b p)))
  refine ⟨W,wo,wz,recover b p ∘ A,fun x hx =>
    (((sub hx).2).comp x (sa.contDiffAt (o.mem_nhds (sub hx).1))).contDiffWithinAt,?_⟩
  have cg : ContinuousAt g z := by
    exact emb.isInducing.continuousAt_iff.mpr
      (((t.continuousOn.continuousAt (o.mem_nhds m)).comp continuousAt_subtype_val).congr e)
  filter_upwards [h,(continuousAt_subtype_val.comp cg).eventually (recover_eq b p)] with y hy hr
  exact (congrArg (recover b p) hy).trans hr

universe u
theorem mappingTori : MappingTori.{u} := by
  intro H T b h
  obtain ⟨p,sur,loc,rel⟩ := h
  let j := Function.surjInv sur
  let f := coord ∘ model b ∘ j
  have eq (x y) : model b x = model b y ↔ p x = p y := (fibers b x y).trans (rel x y).symm
  have e (x) : f (p x) = coord (model b x) :=
    congrArg coord ((eq _ _).mpr (Function.surjInv_eq sur _))
  have inj : Function.Injective f := by
    intro x y hxy
    have k : p (j x) = p (j y) := (eq _ _).mp (coord.injective hxy)
    exact (Function.surjInv_eq sur x).symm.trans (k.trans (Function.surjInv_eq sur y))
  have c : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro x
    obtain ⟨q,rfl⟩ := sur x
    obtain ⟨U,o,m,l⟩ := loc q
    apply (l.1.continuousAt_iff (x := ⟨q,m⟩)).mp
    exact ((coord.continuous.comp ((smooth b).continuous.comp continuous_subtype_val)).congr
      (fun y : U => (e y.val).symm)).continuousAt
  have := T.closed.1
  have emb := (c.isClosedEmbedding inj).isEmbedding
  refine ⟨T.closed.1,f,emb,?_⟩
  intro x
  obtain ⟨q,rfl⟩ := sur x
  obtain ⟨U,o,m,l⟩ := loc q
  apply localMatch (Y := Bands.resultBody T) l emb _ ⟨q,m⟩
  change ∀ u : U, matchesAt (ambient Subtype.val) (ambient id) (f ∘ (fun y : U => p y.val)) u
  rw [show f ∘ (fun y : U => p y.val) = (fun y : U => coord (model b y.val)) from funext fun y => e _]
  exact patch b (by
    rw [← show f ∘ (fun y : U => p y.val) = (fun y : U => coord (model b y.val)) from funext fun y => e _]
    exact emb.comp l.1.isEmbedding)

end JointTopology.LowDimension.MT

namespace JointTopology.LowDimension
universe u

theorem closedSurfaceOfSurgery (dec : SurfaceSum.decompositionType.{u})
    (tube : TubeStep.{u}) (join : JoinStep.{u}) : closedSurfaceType.{u} :=
  closedSurfaceOfSteps dec RP.projectivePlane MT.mappingTori tube join

end JointTopology.LowDimension

namespace JointTopology.LowDimension
open HandleData GlueData Cap DGlue Bands Set Topology Filter
open private recoverPlot from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DCap
universe u

variable {D : Input.{u} 1}

def central (D : Input.{u} 1) (a : D.A.X) : Strip D :=
  (a,⟨0,neg_lt_zero.mpr D.L.pos,D.R.pos⟩)

def collarMap (D : Input.{u} 1) (l : D.M.X → R4) (r : D.N.X → R4) (z : Strip D) : R4 :=
  if h : z.2.val ≤ 0 then
    l (D.L.j (z.1,⟨-z.2.val,neg_nonneg.mpr h,by simpa using neg_lt_neg z.2.property.1⟩))
  else
    r (D.R.j (D.h z.1,⟨z.2.val,le_of_not_ge h,z.2.property.2⟩))

theorem paste (Q : Joined D) (l : D.M.X → R4) (r : D.N.X → R4)
    (el : IsEmbedding l) (er : IsEmbedding r)
    (ml : ∀ x, matchesAt (charts D.M.smooth) (ambient id) l x)
    (mr : ∀ y, matchesAt (charts D.N.smooth) (ambient id) r y)
    (meet : ∀ x y, l x = r y ↔ ∃ a, D.F.map a = x ∧ D.G.map (D.h a) = y)
    (collar : IsEmbedding (collarMap D l r) → ∀ a, matchesAt (stripPlots D) (ambient id) (collarMap D l r) (central D a)) :
    Embeddable (resultBody Q) := by
  have point (z : Q.space.Y) : ∃ v : R4,
      (∀ x, Q.space.i x = z → v = l x) ∧ (∀ y, Q.space.j y = z → v = r y) := by
    rcases allSides Q.space z with ⟨x,rfl⟩|⟨y,rfl⟩
    · exact ⟨l x,fun t e => congrArg l (Q.space.left.injective e).symm,
        fun y e => (meet x y).mpr ((Q.space.meet x y).mp e.symm)⟩
    · exact ⟨r y,fun x e => ((meet x y).mpr ((Q.space.meet x y).mp e)).symm,
        fun t e => congrArg r (Q.space.right.injective e).symm⟩
  choose f hf using point
  have L (x) := (hf _).1 x rfl
  have R (y) := (hf _).2 y rfl
  have c : Continuous f := by
    apply Q.space.quotient.continuous_iff.mpr
    rw [show f ∘ Sum.elim Q.space.i Q.space.j = Sum.elim l r from
      funext fun z => by cases z with | inl x => exact L x | inr y => exact R y]
    exact continuous_sum_dom.mpr ⟨el.continuous,er.continuous⟩
  have inj : Function.Injective f := by
    intro x y
    rcases allSides Q.space x with ⟨x,rfl⟩|⟨x,rfl⟩ <;>
      rcases allSides Q.space y with ⟨y,rfl⟩|⟨y,rfl⟩ <;> simp only [L,R]
    · exact fun h => congrArg _ (el.injective h)
    · exact fun h => (Q.space.meet _ _).mpr ((meet _ _).mp h)
    · exact fun h => ((Q.space.meet _ _).mpr ((meet _ _).mp h.symm)).symm
    · exact fun h => congrArg _ (er.injective h)
  have := Q.closed.1
  have emb := (c.isClosedEmbedding inj).isEmbedding
  refine ⟨Q.closed.1,f,emb,?_⟩
  intro z
  change matchesAt (charts Q.smooth) (ambient id) f z
  by_cases hx : z ∈ range Q.space.i
  · obtain ⟨x,rfl⟩ := hx
    by_cases hy : Q.space.i x ∈ range Q.space.j
    · obtain ⟨y,e⟩ := hy
      obtain ⟨a,rfl,_⟩ := (Q.space.meet x y).mp e.symm
      have seam : Q.space.seam (central D a) = Q.space.i (D.F.map a) := by
        rw [Q.space.minus _ le_rfl]
        simp only [central,neg_zero]
        exact congrArg Q.space.i (D.L.base a)
      rw [← seam]
      have h : f ∘ Q.space.seam = collarMap D l r := by
        funext w
        simp only [Function.comp_apply,collarMap]
        split
        next t => rw [Q.space.minus _ t,L]
        next t => rw [Q.space.plus _ (le_of_not_ge t),R]
      have ek : IsEmbedding (collarMap D l r) := h ▸ emb.comp Q.space.patch.isEmbedding
      exact matchThrough (Y := resultBody Q) Q.space.patch.isEmbedding
        (Q.space.patch.isOpen_range.mem_nhds (mem_range_self _)) (Q.seam.2 (central D a))
        emb (h.symm ▸ collar ek a)
    have o : range Q.space.i ∈ 𝓝 (Q.space.i x) := mem_of_superset
      ((openLeft Q.space).mem_nhds hy) (fun z h => (allSides Q.space z).resolve_right h)
    apply matchThrough (Y := resultBody Q) (P := charts D.M.smooth) Q.space.left o _ emb
    · exact (show f ∘ Q.space.i = l from funext L).symm ▸ ml x
    · exact fun _ _ _ _ _ => ⟨smoothPlots Q.left.1,recoverPlot Q.space.left Q.left⟩
  obtain ⟨y,rfl⟩ := (allSides Q.space z).resolve_left hx
  have o : range Q.space.j ∈ 𝓝 (Q.space.j y) := mem_of_superset
    ((openRight Q.space).mem_nhds hx) (fun z h => (allSides Q.space z).resolve_left h)
  apply matchThrough (Y := resultBody Q) (P := charts D.N.smooth) Q.space.right o _ emb
  · exact (show f ∘ Q.space.j = r from funext R).symm ▸ mr y
  · exact fun _ _ _ _ _ => ⟨smoothPlots Q.right.1,recoverPlot Q.space.right Q.right⟩

end JointTopology.LowDimension
noncomputable section
namespace JointTopology.LowDimension.Neck
open EuclideanGeometry Set Filter Topology Real
open scoped ContDiff
abbrev E := EuclideanSpace ℂ (Fin 2)
abbrev S := _root_.Circle

def equator : ℂ →L[ℝ] E :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => EuclideanSpace.single 0 z
      map_add' := by intro a b; ext i; fin_cases i <;> simp
      map_smul' := by intro a b; ext i; fin_cases i <;> simp }

def pr : E →L[ℝ] ℂ := (EuclideanSpace.proj 0).restrictScalars ℝ

@[simp] theorem pr_eq (z : ℂ) : pr (equator z) = z := by
  change EuclideanSpace.single (0 : Fin 2) z 0 = z
  simp

@[simp] theorem equator_norm (z : ℂ) : ‖equator z‖ = ‖z‖ := by
  change ‖EuclideanSpace.single (0 : Fin 2) z‖ = ‖z‖
  simp

def ringPoint (z : S) (t : ℝ) : E := exp t • equator z

@[simp] theorem norm_ringPoint (z : S) (t : ℝ) : ‖ringPoint z t‖ = exp t := by
  rw [ringPoint,norm_smul,Real.norm_of_nonneg (exp_pos _).le,equator_norm,z.norm_coe,mul_one]

def angleCoord (x : E) : ℂ := ‖x‖⁻¹ • pr x

@[simp] theorem angleCoord_ringPoint (z : S) (t : ℝ) : angleCoord (ringPoint z t) = z := by
  rw [angleCoord,norm_ringPoint,ringPoint,map_smul,pr_eq,inv_smul_smul₀ (exp_pos _).ne']

theorem ringPoint_eq {z w : S} {a b : ℝ} :
    ringPoint z a = ringPoint w b ↔ z = w ∧ a = b := by
  constructor
  · intro h
    exact ⟨Subtype.ext (by simpa using congrArg angleCoord h),
      exp_injective (by simpa using congrArg norm h)⟩
  · rintro ⟨rfl,rfl⟩; rfl

def flip : E → E := inversion 0 1

@[simp] lemma norm_flip (x : E) : ‖flip x‖ = ‖x‖⁻¹ := by
  simpa [flip] using dist_inversion_center (0:E) x 1

@[simp] lemma flip_flip (x : E) : flip (flip x) = x :=
  inversion_inversion _ one_ne_zero _

@[simp] lemma flip_ringPoint (z : S) (a : ℝ) : flip (ringPoint z a) = ringPoint z (-a) := by
  rw [flip,inversion,dist_zero_right,norm_ringPoint,vsub_eq_sub,sub_zero,vadd_eq_add,
    add_zero,ringPoint,ringPoint,smul_smul,exp_neg]
  congr 1
  field_simp

theorem smoothFlip : ContDiffOn ℝ ∞ flip {x | x ≠ 0} :=
  contDiffOn_const.inversion contDiffOn_const contDiffOn_id (fun _ h => h)

theorem smoothAngle : ContDiffOn ℝ ∞ angleCoord {x | x ≠ 0} :=
  (((show ContDiffOn ℝ ∞ (@id E) {x | x ≠ 0} from contDiffOn_id).norm ℂ (fun _ h => h)).inv (fun x h => norm_ne_zero_iff.mpr (show x ≠ 0 from h))).smul
    pr.contDiff.contDiffOn

theorem smoothLog : ContDiffOn ℝ ∞ (fun x : E => log ‖x‖) {x | x ≠ 0} :=
  ((show ContDiffOn ℝ ∞ (@id E) {x | x ≠ 0} from contDiffOn_id).norm ℂ (fun _ h => h)).log (fun x h => norm_ne_zero_iff.mpr (show x ≠ 0 from h))

end JointTopology.LowDimension.Neck
namespace JointTopology.LowDimension.Neck
def flatten : E ≃L[ℝ] (Fin 4 → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by
  rw [← Module.finrank_mul_finrank ℝ ℂ E]
  simp [E])
end JointTopology.LowDimension.Neck

namespace JointTopology.LowDimension.Neck
open HandleData Set Filter Topology Real SmoothManifolds.ModelData
open scoped ContDiff
universe u
variable {d : ℕ} {s : Set (Euclidean d)} {x : s}
  {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]

theorem plotComp {f : s → A} (p : ambient id s f x) {g : A → B} {U : Set A}
    (o : IsOpen U) (h : f x ∈ U) (sm : ContDiffOn ℝ ∞ g U)
    {k : s → B} (e : g ∘ f =ᶠ[𝓝 x] k) : ambient id s k x := by
  obtain ⟨V,v,m,F,t,q⟩ := p
  refine ⟨V ∩ F ⁻¹' U,t.continuousOn.isOpen_inter_preimage v o,
    ⟨m,show F x.val ∈ U from q.eq_of_nhds.symm ▸ h⟩,g ∘ F,sm.comp_inter t,?_⟩
  exact (q.fun_comp g).trans e

theorem plotMap {f : s → A} (p : ambient id s f x) {g : A → B} (sm : ContDiff ℝ ∞ g) :
    ambient id s (g ∘ f) x :=
  plotComp p isOpen_univ (mem_univ _) sm.contDiffOn .rfl

theorem plotCongr {f g : s → A} (h : f =ᶠ[𝓝 x] g) :
    ambient id s f x ↔ ambient id s g x :=
  ⟨fun a => plotComp a isOpen_univ (mem_univ _) contDiff_id.contDiffOn h,
    fun a => plotComp a isOpen_univ (mem_univ _) contDiff_id.contDiffOn h.symm⟩

theorem plotContinuous {f : s → A} (h : ambient id s f x) : ContinuousAt f x := by
  obtain ⟨U,o,m,F,t,q⟩ := h
  exact ((t.continuousOn.continuousAt (o.mem_nhds m)).comp continuousAt_subtype_val).congr q

theorem plotEquiv {f : s → A} (e : A ≃L[ℝ] B) :
    ambient id s (e ∘ f) x ↔ ambient id s f x :=
  ⟨fun h => plotComp h isOpen_univ (mem_univ _) e.symm.contDiff.contDiffOn
    (Eventually.of_forall fun _ => e.symm_apply_apply _),fun h => plotMap h e.contDiff⟩

theorem flipPlot {f : s → E} (n : f x ≠ 0) :
    ambient id s (flip ∘ f) x ↔ ambient id s f x := by
  have o : IsOpen {x : E | x ≠ 0} := isClosed_singleton.isOpen_compl
  have nz : flip (f x) ≠ 0 := fun h => n ((EuclideanGeometry.inversion_eq_center one_ne_zero).mp h)
  exact ⟨fun p => plotComp p o nz smoothFlip (Eventually.of_forall fun _ => flip_flip _),
    fun p => plotComp p o n smoothFlip .rfl⟩

theorem ringPlot (z : s → S) (t : s → ℝ) :
    ambient id s (fun y => ringPoint (z y) (t y)) x ↔
      ambient id s (fun y => (z y : ℂ)) x ∧ ambient id s t x := by
  constructor
  · intro p
    have o : IsOpen {x : E | x ≠ 0} := isClosed_singleton.isOpen_compl
    have nz : ringPoint (z x) (t x) ≠ 0 := norm_pos_iff.mp (by rw [norm_ringPoint]; exact exp_pos _)
    exact ⟨plotComp p o nz smoothAngle (Eventually.of_forall fun _ => angleCoord_ringPoint _ _),
      plotComp p o nz smoothLog (Eventually.of_forall fun y => by simp)⟩
  · rintro ⟨⟨U,o,m,F,u,h⟩,⟨V,w,n,G,v,k⟩⟩
    refine ⟨U ∩ V,o.inter w,⟨m,n⟩,fun y => exp (G y) • equator (F y),
      (v.mono inter_subset_right).exp.smul (equator.contDiff.comp_contDiffOn (u.mono inter_subset_left)),?_⟩
    filter_upwards [h,k] with y a b
    exact congrArg₂ (fun t z => exp t • equator z) b a

structure Placed (W : Body.{u} 2) (f : W.X → E) : Prop where
  emb : IsEmbedding f
  plots : ∀ y, matchesAt (charts W.smooth) (ambient id) f y

theorem Placed.inverted {W : Body.{u} 2} [CompactSpace W.X] {f : W.X → E}
    (h : Placed W f) (nz : ∀ y, f y ≠ 0) : Placed W (flip ∘ f) := by
  have c : Continuous (flip ∘ f) := continuous_iff_continuousAt.mpr fun y =>
    (smoothFlip.continuousOn.continuousAt
      (isClosed_singleton.isOpen_compl.mem_nhds (nz y))).comp h.emb.continuous.continuousAt
  have inj : Function.Injective flip := Function.LeftInverse.injective (g := flip) flip_flip
  refine ⟨(c.isClosedEmbedding (inj.comp h.emb.injective)).isEmbedding,?_⟩
  intro y d s g x _
  exact (h.plots _ d s g x rfl).trans (flipPlot (f := f ∘ g) (nz _)).symm

end JointTopology.LowDimension.Neck

namespace JointTopology.LowDimension.Neck
open HandleData Set Filter Topology Real SmoothManifolds.ModelData
open scoped ContDiff
universe u

/-- The discrete coordinate distinguishes boundary circles. -/
structure Rims (A : Closed.{u} 1) (n : ℕ) where
  e : A.X ≃ₜ Fin n × S
  plots : ∀ {d : ℕ} (s : Set (Euclidean d)) (g : s → A.X) (x : s),
    charts A.smooth s g x ↔ ContinuousAt g x ∧ ambient id s (fun y => ((e (g y)).2 : ℂ)) x

variable {W : Body.{u} 2} {A : Closed.{u} 1} {n : ℕ}
  {F : Face W A} {C : Collar A.smooth W F.map} {w : Rims A n}
  {i : Fin n} {f : W.X → E}

/-- Except at the chosen rim the image is strictly outside the unit sphere.
Signed distance in the input collar is logarithmic radius in the image. -/
structure Outside (F : Face W A) (C : Collar A.smooth W F.map)
    (w : Rims A n) (i : Fin n) (f : W.X → E) : Prop extends Placed W f where
  bound : ∀ x, 1 ≤ ‖f x‖
  contact : ∀ x, ‖f x‖ = 1 → ∃ a, F.map a = x ∧ (w.e a).1 = i
  germ : ∃ δ : ℝ, 0 < δ ∧ ∀ a, (w.e a).1 = i → ∀ t : Ico (0:ℝ) C.width,
    t.val < δ → f (C.j (a,t)) = ringPoint (w.e a).2 t.val

theorem Outside.rim (h : Outside F C w i f) {a} (ha : (w.e a).1 = i) :
    f (F.map a) = ringPoint (w.e a).2 0 := by
  obtain ⟨_,pos,b⟩ := h.germ
  simpa only [C.base] using b a ha ⟨0,le_rfl,C.pos⟩ pos

theorem Outside.nz (h : Outside F C w i f) (x) : f x ≠ 0 :=
  norm_pos_iff.mp (zero_lt_one.trans_le (h.bound x))

theorem Outside.inside (h : Outside F C w i f) (x) : ‖flip (f x)‖ ≤ 1 := by
  rw [norm_flip]
  exact inv_le_one_of_one_le₀ (h.bound x)

theorem Outside.meeting {Y : Body.{u} 2} {B : Closed.{u} 1}
    {G : Face Y B} {K : Collar B.smooth Y G.map} {v : Rims B 1} {g : Y.X → E}
    {u : Rims A 1} (l : Outside F C u 0 f) (r : Outside G K v 0 g)
    (b : A.X → B.X) (eq : ∀ a, v.e (b a) = u.e a) (x y) :
    f x = flip (g y) ↔ ∃ a, F.map a = x ∧ G.map (b a) = y := by
  have base (a : A.X) : f (F.map a) = flip (g (G.map (b a))) := by
    rw [l.rim (Subsingleton.elim _ _),r.rim (Subsingleton.elim _ _),eq,flip_ringPoint,neg_zero]
  constructor
  · intro h
    obtain ⟨a,rfl,_⟩ := l.contact x (le_antisymm (h ▸ r.inside y) (l.bound x))
    have inj : Function.Injective flip := Function.LeftInverse.injective (g := flip) flip_flip
    exact ⟨a,rfl,r.emb.injective (inj ((base a).symm.trans h))⟩
  · rintro ⟨a,rfl,rfl⟩
    exact base a

end JointTopology.LowDimension.Neck

namespace JointTopology.LowDimension.Neck
open HandleData Set Filter Topology Real SmoothManifolds.ModelData
open scoped ContDiff
universe u
variable {A : Closed.{u} 1} {n : ℕ} {I : Set ℝ}

theorem ringMatch (w : Rims A n) (u : A.X × I) (f : A.X × I → E)
    (emb : IsEmbedding f) (b c : ℝ) (h : c ≠ 0)
    (e : ∀ᶠ v in 𝓝 u, f v = ringPoint (w.e v.1).2 (b + c*v.2.val)) :
    matchesAt (pair (charts A.smooth) (ambient Subtype.val)) (ambient id) f u := by
  intro d s g x gx
  have step (cg : ContinuousAt g x) :
      pair (charts A.smooth) (ambient Subtype.val) s g x ↔ ambient id s (f ∘ g) x := by
    let z := fun y => (w.e (g y).1).2
    let t := fun y => (g y).2.val
    have he : f ∘ g =ᶠ[𝓝 x] fun y => ringPoint (z y) (b + c*t y) :=
      by subst u; exact cg.eventually e
    rw [plotCongr he,ringPlot]
    change charts A.smooth s (Prod.fst ∘ g) x ∧ ambient id s t x ↔ _
    rw [w.plots, and_iff_right (show ContinuousAt (Prod.fst ∘ g) x from cg.fst)]
    refine and_congr_right fun _ => ?_
    constructor
    · intro a
      exact plotMap a (g := fun r => b + c*r) (by fun_prop)
    · intro a
      apply plotComp a isOpen_univ (mem_univ _) (g := fun r => (r-b)/c)
        (by fun_prop)
      exact Eventually.of_forall fun y => by
        change (b + c * t y - b)/c = t y
        rw [add_sub_cancel_left,mul_div_cancel_left₀ _ h]
  constructor
  · intro a
    have cg : ContinuousAt g x := a.1.1.prodMk_nhds
      (IsInducing.subtypeVal.continuousAt_iff.mpr
        (plotContinuous (f := fun y => (g y).2.val) a.2))
    exact (step cg).mp a
  · intro a
    exact (step (emb.isInducing.continuousAt_iff.mpr (plotContinuous a))).mpr a

theorem Placed.flat {W : Body.{u} 2} {f : W.X → E} (h : Placed W f) :
    IsEmbedding (flatten ∘ f) ∧ ∀ x, matchesAt (charts W.smooth) (ambient id) (flatten ∘ f) x :=
  ⟨flatten.toHomeomorph.isEmbedding.comp h.emb,
   fun _ d s g x _ => (h.plots _ d s g x rfl).trans (plotEquiv (f := f ∘ g) flatten).symm⟩

end JointTopology.LowDimension.Neck

namespace JointTopology.LowDimension.Neck
open HandleData Set Topology Filter Real
universe u
variable {W : Body.{u} 2}

theorem Placed.enlarge {f : W.X → E} (p : Placed W f) :
    Placed W (fun x => exp 1 • f x) := by
  let L : E ≃L[ℝ] E :=
    { toFun := fun x => exp 1 • x
      invFun := fun x => (exp 1)⁻¹ • x
      map_add' := by intro x y; rw [smul_add]
      map_smul' := by intro r x; exact smul_comm _ _ _
      left_inv := fun x => inv_smul_smul₀ (exp_pos _).ne' _
      right_inv := fun x => smul_inv_smul₀ (exp_pos _).ne' _
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact ⟨L.toHomeomorph.isEmbedding.comp p.emb,
    fun _ d s g x _ => (p.plots _ d s g x rfl).trans (plotEquiv (f := f ∘ g) L).symm⟩

theorem Placed.separate [CompactSpace W.X] {f g : W.X → E} (p : Placed W f) (q : Placed W g)
    (B : Set W.X) (cl : IsClopen B) (dis : ∀ x y, f x ≠ g y) :
    ∃ l, Placed W l ∧ EqOn l f B ∧ EqOn l g Bᶜ := by
  classical
  let l := B.piecewise f g
  have left (x : W.X) (h : x ∈ B) : l =ᶠ[𝓝 x] f :=
    (cl.isOpen.eventually_mem h).mono fun _ m => piecewise_eq_of_mem _ _ _ m
  have right (x : W.X) (h : x ∉ B) : l =ᶠ[𝓝 x] g :=
    (cl.isClosed.isOpen_compl.eventually_mem h).mono fun _ m => piecewise_eq_of_notMem _ _ _ m
  have c : Continuous l := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases h : x ∈ B
    · exact p.emb.continuous.continuousAt.congr (left x h).symm
    · exact q.emb.continuous.continuousAt.congr (right x h).symm
  have inj : Function.Injective l := by
    intro x y h
    by_cases hx : x ∈ B <;> by_cases hy : y ∈ B
    · exact p.emb.injective ((left x hx).eq_of_nhds.symm.trans (h.trans (left y hy).eq_of_nhds))
    · exact (dis x y ((left x hx).eq_of_nhds.symm.trans (h.trans (right y hy).eq_of_nhds))).elim
    · exact (dis y x ((left y hy).eq_of_nhds.symm.trans (h.symm.trans (right x hx).eq_of_nhds))).elim
    · exact q.emb.injective ((right x hx).eq_of_nhds.symm.trans (h.trans (right y hy).eq_of_nhds))
  refine ⟨l,⟨(c.isClosedEmbedding inj).isEmbedding,?_⟩,fun x h => (left x h).eq_of_nhds,
    fun x h => (right x h).eq_of_nhds⟩
  intro y d s k x _
  have step (a : W.X → E) (pa : Placed W a) (e : l =ᶠ[𝓝 (k x)] a) :
      charts W.smooth s k x ↔ ambient id s (l ∘ k) x := by
    have aux (ck : ContinuousAt k x) :=
      (pa.plots _ d s k x rfl).trans (plotCongr (e.symm.comp_tendsto ck))
    exact ⟨fun h => (aux h.1).mp h, fun h => (aux
      (IsInducing.continuousAt_iff (c.isClosedEmbedding inj).isEmbedding.isInducing |>.mpr
        (plotContinuous h))).mpr h⟩
  by_cases h : k x ∈ B
  · exact step f p (left _ h)
  · exact step g q (right _ h)

theorem mul_ringPoint (z : S) (t : ℝ) :
    exp 1 • ringPoint z t = ringPoint z (1 + t) := by
  rw [ringPoint,ringPoint,exp_add,smul_smul]

end JointTopology.LowDimension.Neck

namespace JointTopology.LowDimension.Neck
open HandleData GlueData Set Topology Filter
universe u
variable {D : Input.{u} 1}

/-- Maps on the two sides with the prescribed identification and an explicit
round parametrization in signed collar coordinates. -/
structure Fitting (D : Input.{u} 1) (l : D.M.X → E) (r : D.N.X → E) : Prop where
  left : Placed D.M l
  right : Placed D.N r
  meet : ∀ x y, l x = r y ↔ ∃ a, D.F.map a = x ∧ D.G.map (D.h a) = y
  neck : ∃ n : ℕ, ∃ w : Rims D.A n, ∀ a, ∃ b c δ : ℝ, c ≠ 0 ∧ 0 < δ ∧
    ∀ a', (w.e a').1 = (w.e a).1 →
      (∀ t : Ico (0:ℝ) D.L.width, t.val < δ →
        l (D.L.j (a',t)) = ringPoint (w.e a').2 (b + c * -t.val)) ∧
      (∀ t : Ico (0:ℝ) D.R.width, t.val < δ →
        r (D.R.j (D.h a',t)) = ringPoint (w.e a').2 (b + c * t.val))

theorem fitSingle {u : Rims D.A 1} {v : Rims D.B 1} {f : D.M.X → E} {g : D.N.X → E}
    (l : Outside D.F D.L u 0 f) (r : Outside D.G D.R v 0 g)
    (eq : ∀ a, v.e (D.h a) = u.e a) : Fitting D f (flip ∘ g) := by
  have := D.cn
  refine ⟨l.toPlaced,r.toPlaced.inverted r.nz,l.meeting r D.h eq,1,u,?_⟩
  obtain ⟨d,dp,dl⟩ := l.germ
  obtain ⟨e,ep,er⟩ := r.germ
  intro a
  refine ⟨0,-1,min d e,by norm_num,lt_min dp ep,?_⟩
  intro a' _
  constructor
  · intro t ht
    rw [dl _ (Subsingleton.elim _ _) t (lt_of_lt_of_le ht (min_le_left _ _))]
    simp
  · intro t ht
    rw [Function.comp_apply,er _ (Subsingleton.elim _ _) t (lt_of_lt_of_le ht (min_le_right _ _)),
      eq,flip_ringPoint]
    simp

end JointTopology.LowDimension.Neck

namespace JointTopology.LowDimension.Neck
open HandleData GlueData Set Topology Filter Real
universe u
variable {D : Input.{u} 1}

def level (i : Fin 2) : ℝ := if i = 0 then 0 else 1
def slope (i : Fin 2) : ℝ := if i = 0 then 1 else -1

structure RoundBand (D : Input.{u} 1) (w : Rims D.A 2) (r : D.N.X → E) : Prop
    extends Placed D.N r where
  bounds : ∀ y, 1 ≤ ‖r y‖ ∧ ‖r y‖ ≤ exp 1
  germ : ∃ δ : ℝ, 0 < δ ∧ ∀ a, ∀ t : Ico (0:ℝ) D.R.width, t.val < δ →
    r (D.R.j (D.h a,t)) =
      ringPoint (w.e a).2 (level (w.e a).1 + slope (w.e a).1 * t.val)

theorem fitDouble {w : Rims D.A 2} {f g : D.M.X → E} {r : D.N.X → E}
    (left : Outside D.F D.L w 0 f) (right : Outside D.F D.L w 1 g)
    (B : Set D.M.X) (cl : IsClopen B) (side : ∀ a, D.F.map a ∈ B ↔ (w.e a).1 = 0)
    (band : RoundBand D w r) : ∃ l, Fitting D l r := by
  have := D.cm
  have large (x) : exp 1 ≤ ‖exp 1 • g x‖ := by
    rw [norm_smul,Real.norm_of_nonneg (exp_pos _).le]
    exact le_mul_of_one_le_right (exp_pos _).le (right.bound _)
  have gap : 1 < exp 1 := Real.one_lt_exp_iff.mpr one_pos
  have dis (x y) : flip (f x) ≠ exp 1 • g y :=
    fun e => (lt_of_le_of_lt (left.inside x) (gap.trans_le (large y))).ne (congrArg norm e)
  obtain ⟨l,pl,h₀,h₁⟩ := (left.toPlaced.inverted left.nz).separate
    right.toPlaced.enlarge B cl dis
  obtain ⟨u,up,hu⟩ := left.germ
  obtain ⟨v,vp,hv⟩ := right.germ
  obtain ⟨s,sp,hs⟩ := band.germ
  have base (a : D.A.X) : l (D.F.map a) = r (D.G.map (D.h a)) := by
    have e := hs a ⟨0,le_rfl,D.R.pos⟩ sp
    simp only [D.R.base,mul_zero,add_zero] at e
    rw [e]
    by_cases h : (w.e a).1 = 0
    · rw [h₀ ((side a).mpr h),Function.comp_apply,left.rim h,flip_ringPoint,neg_zero]
      simp [level,h]
    · have j : (w.e a).1 = 1 := by omega
      simp only [h₁ (show D.F.map a ∉ B from mt (side a).mp h),right.rim j,mul_ringPoint]
      simp [level,h]
  refine ⟨l,pl,band.toPlaced,?_,2,w,?_⟩
  · intro x y
    constructor
    · intro h
      have ex : ∃ a, D.F.map a = x := by
        by_cases m : x ∈ B
        · have lo := (band.bounds y).1
          rw [← h,h₀ m,Function.comp_apply,norm_flip] at lo
          obtain ⟨a,e,_⟩ := left.contact x
            (le_antisymm ((one_le_inv₀ (norm_pos_iff.mpr (left.nz x))).mp lo) (left.bound x))
          exact ⟨a,e⟩
        · have hi := (band.bounds y).2
          rw [← h,h₁ m,norm_smul,Real.norm_of_nonneg (exp_pos _).le] at hi
          obtain ⟨a,e,_⟩ := right.contact x
            (le_antisymm ((mul_le_iff_le_one_right (exp_pos _)).mp hi) (right.bound x))
          exact ⟨a,e⟩
      obtain ⟨a,rfl⟩ := ex
      exact ⟨a,rfl,band.emb.injective ((base a).symm.trans h)⟩
    · rintro ⟨a,rfl,rfl⟩
      exact base a
  intro a
  have same (a' : D.A.X) (t : Ico (0:ℝ) D.L.width) :
      D.L.j (a',t) ∈ B ↔ (w.e a').1 = 0 := by
    let z : Ico (0:ℝ) D.L.width := ⟨0,le_rfl,D.L.pos⟩
    let k := fun t : Ico (0:ℝ) D.L.width => D.L.j (a',t)
    have cp : Continuous k := D.L.product.1.continuous.comp (continuous_const.prodMk continuous_id)
    have clp := cl.preimage cp
    have rel : k z ∈ B ↔ (w.e a').1 = 0 := by
      unfold k z
      rw [D.L.base,side]
    have : PreconnectedSpace (Ico (0:ℝ) D.L.width) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ico
    exact Iff.trans (show t ∈ k ⁻¹' B ↔ z ∈ k ⁻¹' B from
      ⟨fun ht => (clp.eq_univ ⟨t,ht⟩).symm ▸ mem_univ z,
       fun hz => (clp.eq_univ ⟨z,hz⟩).symm ▸ mem_univ t⟩) rel
  refine ⟨level (w.e a).1,slope (w.e a).1,min (min u v) s,by unfold slope; split <;> norm_num,
    lt_min (lt_min up vp) sp,?_⟩
  intro a' ha
  rw [← ha]
  constructor
  · intro t ht
    have h := lt_of_lt_of_le ht (min_le_left _ _)
    by_cases m : (w.e a').1 = 0
    · rw [h₀ ((same _ t).mpr m),Function.comp_apply,hu a' m t
        (lt_of_lt_of_le h (min_le_left _ _)),flip_ringPoint]
      simp [level,slope,m]
    · have j : (w.e a').1 = 1 := by omega
      have no : D.L.j (a',t) ∉ B := mt (same _ _).mp m
      simp only [h₁ no,hv a' j t (lt_of_lt_of_le h (min_le_right _ _)),mul_ringPoint]
      simp [level,slope,m]
  · intro t ht
    exact hs a' t (lt_of_lt_of_le ht (min_le_right _ _))

end JointTopology.LowDimension.Neck

namespace JointTopology.LowDimension.Neck
open HandleData GlueData Cap Set Topology Filter
universe u

theorem separateBoundary {C : Input.{u} 1} (P : Joined C) (full : Full C)
    (disks : Disks C.N 2) {x y : C.N.X}
    (diff : P.space.j y ∉ connectedComponent (P.space.j x)) :
    ∃ B : Set C.M.X, IsClopen B ∧ (B ∩ boundary C.M.smooth).Nonempty ∧
      (Bᶜ ∩ boundary C.M.smooth).Nonempty := by
  have := P.space.hausdorff
  have := P.space.compact
  rw [connectedComponent_eq_iInter_isClopen,mem_iInter] at diff
  obtain ⟨⟨V,cl,hx⟩,hy⟩ := not_forall.mp diff
  let B := P.space.i ⁻¹' V
  obtain ⟨d,_,bd⟩ := disks
  have : PreconnectedSpace (Disk 2) := by
    apply isPreconnected_iff_preconnectedSpace.mp
    change IsPreconnected {u : HandleData.V 2 | ‖u‖ ≤ 1}
    simpa [Metric.closedBall] using (convex_closedBall (0 : HandleData.V 2) 1).isPreconnected
  have touch (Z : Set P.space.Y) (c : IsClopen Z) (u : C.N.X) (h : P.space.j u ∈ Z) :
      (P.space.i ⁻¹' Z ∩ boundary C.M.smooth).Nonempty := by
    obtain ⟨⟨i,t⟩,rfl⟩ := d.surjective u
    let k := fun a : Disk 2 => P.space.j (d (i,a))
    have ck : Continuous k := P.space.right.continuous.comp
      (d.continuous.comp (continuous_const.prodMk continuous_id))
    have all : k ⁻¹' Z = univ := (c.preimage ck).eq_univ ⟨t,h⟩
    let z : Disk 2 := ⟨EuclideanSpace.single 0 1,by simp⟩
    have hz : d (i,z) ∈ range C.G.map := by rw [full.2,bd]; simp [z]
    obtain ⟨b,hb⟩ := hz
    obtain ⟨l,_,_,r⟩ := C.diffeo.2
    have eq : P.space.i (C.F.map (l b)) = k z :=
      (P.space.meet _ _).mpr ⟨l b,rfl,by rw [r b,hb]⟩
    refine ⟨C.F.map (l b),?_,by rw [← full.1]; exact mem_range_self _⟩
    rw [mem_preimage,eq]
    exact show z ∈ k ⁻¹' Z by rw [all]; trivial
  exact ⟨B,cl.preimage P.space.left.continuous,touch V cl x hx,touch Vᶜ cl.compl y hy⟩

theorem orderSides {W : Body.{u} 2} {A : Closed.{u} 1} (F : Face W A)
    (full : range F.map = boundary W.smooth) (w : Rims A 2)
    (sep : ∃ B : Set W.X, IsClopen B ∧ (B ∩ boundary W.smooth).Nonempty ∧
      (Bᶜ ∩ boundary W.smooth).Nonempty) :
    ∃ B : Set W.X, IsClopen B ∧ ∀ a, F.map a ∈ B ↔ (w.e a).1 = 0 := by
  obtain ⟨B,c,⟨x,hx,bx⟩,⟨y,hy,by'⟩⟩ := sep
  rw [← full] at bx by'
  obtain ⟨a,rfl⟩ := bx
  obtain ⟨b,rfl⟩ := by'
  have cf : Continuous F.map := continuous_subtype_val.comp
    (continuous_iff_continuousAt.mpr fun t => (F.embedding.1 t).1)
  have same (u v : A.X) (e : (w.e u).1 = (w.e v).1) (h : F.map u ∈ B) : F.map v ∈ B := by
    let k := fun z : S => F.map (w.e.symm ((w.e u).1,z))
    have ck : Continuous k := cf.comp (w.e.symm.continuous.comp (continuous_const.prodMk continuous_id))
    have all : k ⁻¹' B = univ := (c.preimage ck).eq_univ
      ⟨(w.e u).2,by simpa [k] using h⟩
    have hv : (w.e v).2 ∈ k ⁻¹' B := by rw [all]; trivial
    simpa [k,e] using hv
  have ne : (w.e a).1 ≠ (w.e b).1 := fun e => hy (same _ _ e hx)
  have side (t : A.X) : F.map t ∈ B ↔ (w.e t).1 = (w.e a).1 := by
    refine ⟨fun h => ?_,fun e => same a t e.symm hx⟩
    have : (w.e t).1 ≠ (w.e b).1 := fun e => hy (same _ _ e h)
    omega
  by_cases m : (w.e a).1 = 0
  · exact ⟨B,c,fun t => (side t).trans (by rw [m])⟩
  · refine ⟨Bᶜ,c.compl,fun t => ?_⟩
    rw [mem_compl_iff,side]
    omega

end JointTopology.LowDimension.Neck

namespace JointTopology.LowDimension.Neck
open HandleData GlueData Bands Cap Set Topology Filter DGlue
universe u

theorem Fitting.realize {D : Input.{u} 1} {l : D.M.X → E} {r : D.N.X → E}
    (p : Fitting D l r) (Q : Joined D) : Embeddable (resultBody Q) := by
  refine paste Q _ _ p.left.flat.1 p.right.flat.1 p.left.flat.2 p.right.flat.2
    (fun x y => flatten.injective.eq_iff.trans (p.meet x y)) ?_
  intro emb a
  obtain ⟨n,w,hw⟩ := p.neck
  obtain ⟨b,c,δ,nc,pos,H⟩ := hw a
  let k := collarMap D (flatten ∘ l) (flatten ∘ r)
  have ef : IsEmbedding (flatten.symm ∘ k) := flatten.symm.toHomeomorph.isEmbedding.comp emb
  have ev : ∀ᶠ v in 𝓝 (central D a),
      flatten.symm (k v) = ringPoint (w.e v.1).2 (b + c*v.2.val) := by
    have co : Continuous (fun v : Strip D => (w.e v.1).1) :=
      (w.e.continuous.comp continuous_fst).fst
    have ct : Continuous (fun v : Strip D => v.2.val) :=
      continuous_subtype_val.comp continuous_snd
    have m : (w.e (central D a).1).1 ∈ ({(w.e a).1} : Set (Fin n)) := rfl
    have t : (central D a).2.val ∈ Ioo (-δ) δ := ⟨neg_lt_zero.mpr pos,pos⟩
    filter_upwards [(co.tendsto _).eventually ((isOpen_discrete _).eventually_mem m),
      (ct.tendsto _).eventually (isOpen_Ioo.eventually_mem t)] with v hv ht
    have h := H v.1 hv
    unfold k collarMap
    split
    next s =>
      have lt : -v.2.val < δ := neg_lt.mp ht.1
      rw [Function.comp_apply,flatten.symm_apply_apply,h.1 _ lt]
      simp
    next s =>
      rw [Function.comp_apply,flatten.symm_apply_apply,h.2 _ ht.2]
  intro d s g x gx
  exact (ringMatch w _ _ ef b c nc ev d s g x gx).trans (plotEquiv (f := k ∘ g) flatten.symm)

end JointTopology.LowDimension.Neck

namespace JointTopology.LowDimension.Neck
open HandleData GlueData Cap Cap.Polar DGlue Set Topology Filter Real
open scoped ContDiff
universe u
variable {A B : Closed.{u} 1} {n : ℕ}

def Rims.ofSmooth {w : (Fin n × S) ≃ₜ A.X} (h : SmoothRims A w) : Rims A n where
  e := w.symm
  plots := by
    intro d s g x
    have step (c : ContinuousAt g x) :
        charts A.smooth s g x ↔ ambient id s (fun y => ((w.symm (g y)).2 : ℂ)) x := by
      let i := (w.symm (g x)).1
      let z := fun y => (w.symm (g y)).2
      have ev : (fun y => w (i,z y)) =ᶠ[𝓝 x] g := by
        have e : ContinuousAt (fun y => (w.symm (g y)).1) x :=
          (w.symm.continuous.continuousAt.comp c).fst
        filter_upwards [e.eventually ((isOpen_discrete ({i} : Set (Fin n))).eventually_mem
          (show (w.symm (g x)).1 ∈ ({i} : Set (Fin n)) from rfl))] with y hy
        rw [← show (w.symm (g y)).1 = i from hy]
        exact w.apply_symm_apply _
      exact (chartsCongr A.smooth ev).symm.trans
        ((h i _ d s z x rfl).symm.trans
          (plotEquiv (f := fun y => (z y : ℂ)) plane.toContinuousLinearEquiv))
    exact ⟨fun a => ⟨a.1,(step a.1).mp a⟩,fun a => (step a.1).mpr a.2⟩

def Rims.pull {f : A.X → B.X} (hf : IsDiffeomorphism A.smooth B.smooth f)
    (w : Rims B n) : Rims A n where
  e := (show A.X ≃ₜ B.X from ⟨⟨f,hf.2.choose,hf.2.choose_spec.2.1,hf.2.choose_spec.2.2⟩,
    continuous_iff_continuousAt.mpr fun a => (hf.1 a).1,
    continuous_iff_continuousAt.mpr fun b => (hf.2.choose_spec.1 b).1⟩).trans w.e
  plots := by
    intro d s g x
    refine ⟨fun h => ⟨h.1,((w.plots _ _ x).mp (smoothPlots hf.1 h)).2⟩,?_⟩
    intro h
    exact (diffeoPlots hf g x).mpr ((w.plots _ _ x).mpr ⟨(hf.1 _).1.comp h.1,h.2⟩)

open AnnulusCylinder

theorem round {D : Input.{u} 1} (a : Aligned D.G D.R) :
    ∃ (w : Rims D.A 2) (r : D.N.X → E), RoundBand D w r := by
  let w := Rims.pull D.diffeo (Rims.ofSmooth a.sm)
  let r (y : D.N.X) := ringPoint (a.d.symm y).1 (a.d.symm y).2.val
  have inj : Function.Injective r := by
    intro x y e
    obtain ⟨l,k⟩ := ringPoint_eq.mp e
    exact a.d.symm.injective (Prod.ext l (Subtype.ext k))
  have c : Continuous r := by
    unfold r ringPoint
    exact ((continuous_subtype_val.comp a.d.symm.continuous.snd).rexp).smul
      (equator.continuous.comp (continuous_subtype_val.comp a.d.symm.continuous.fst))
  have := D.cn
  refine ⟨w,r,⟨⟨(c.isClosedEmbedding inj).isEmbedding,?_⟩,?_,min a.r 1,lt_min a.pos one_pos,?_⟩⟩
  · intro y d s g x _
    let k := a.d.symm ∘ g
    have e : a.d ∘ k = g := funext fun _ => a.d.apply_symm_apply _
    have p := a.plots _ d s k x rfl
    rw [e] at p
    refine p.symm.trans (Iff.trans ?_ (ringPlot (fun y => (k y).1) (fun y => (k y).2.val)).symm)
    exact and_congr (plotEquiv (f := fun y => ((k y).1 : ℂ)) plane.toContinuousLinearEquiv) Iff.rfl
  · intro y
    unfold r
    rw [norm_ringPoint]
    exact ⟨one_le_exp_iff.mpr (a.d.symm y).2.property.1,exp_le_exp.mpr (a.d.symm y).2.property.2⟩
  · intro x t ht
    let q : unitInterval := ⟨t.val,t.property.1,(lt_min_iff.mp ht).2.le⟩
    let i := (a.w.symm (D.h x)).1
    let z := (a.w.symm (D.h x)).2
    have e := a.eq i z q t rfl (lt_min_iff.mp ht).1
    rw [show a.w (i,z) = D.h x from a.w.apply_symm_apply _] at e
    change ringPoint (a.d.symm _).1 (a.d.symm _).2.val =
      ringPoint z (level i + slope i * t.val)
    rw [← e,a.d.symm_apply_apply]
    have time : (rev i q).val = level i + slope i * t.val := by
      generalize i = j
      fin_cases j <;> simp [level,slope,q,unitInterval.symm,sub_eq_add_neg]
    exact congrArg (ringPoint z) time

end JointTopology.LowDimension.Neck

namespace JointTopology.LowDimension.Neck
open HandleData GlueData Cap Cap.Polar DGlue Bands Set Topology Filter
universe u
variable {W : Body.{u} 2} {A B : Closed.{u} 1} {n : ℕ}

theorem faceEquiv (F : Face W A) (G : Face W B) (h : range F.map = range G.map) :
    ∃ e, IsDiffeomorphism A.smooth B.smooth e ∧ ∀ a, G.map (e a) = F.map a := by
  have := A.closed.1
  have := B.closed.1
  have := W.smooth.topologicalManifold.hausdorff
  have p := C3_1.faceParam F
  have q := C3_1.faceParam G
  have ef := ((continuous_iff_continuousAt.mpr fun a => (p.sm a).1).isClosedEmbedding p.inj).isEmbedding
  have eg := ((continuous_iff_continuousAt.mpr fun b => (q.sm b).1).isClosedEmbedding q.inj).isEmbedding
  have ex (a : A.X) : ∃ b, G.map b = F.map a := h.subset (mem_range_self a)
  have ey (b : B.X) : ∃ a, F.map a = G.map b := h.symm.subset (mem_range_self b)
  choose e he using ex
  choose i hi using ey
  have sm : IsSmooth A.smooth B.smooth e := by
    have eq : G.map ∘ e = F.map := funext he
    exact (q.lift (eq.symm ▸ p) (eg.isInducing.continuous_iff.mpr (eq.symm ▸ ef.continuous))).sm
  have si : IsSmooth B.smooth A.smooth i := by
    have eq : F.map ∘ i = G.map := funext hi
    exact (p.lift (eq.symm ▸ q) (ef.isInducing.continuous_iff.mpr (eq.symm ▸ eg.continuous))).sm
  exact ⟨e,⟨sm,i,si,fun a => p.inj ((hi _).trans (he a)),fun b => q.inj ((he _).trans (hi b))⟩,he⟩

def Capping (W : Body.{u} 2) (n : ℕ) : Prop :=
  ∃ (C : Input.{u} 1) (P : Joined C), W = C.M ∧ Full C ∧ Disks C.N n ∧ Embeddable (resultBody P)

theorem getRims (F : Face W A) (full : range F.map = boundary W.smooth)
    (h : Capping W n) : Nonempty (Rims A n) := by
  obtain ⟨C,P,rfl,fc,⟨d,p,b⟩,_⟩ := h
  obtain ⟨f,hf,_⟩ := faceEquiv F C.F (full.trans fc.1.symm)
  let M : Family C.N n := ⟨d,p,b⟩
  obtain ⟨w,e⟩ := rimEquiv C.G fc.2 M
  exact ⟨Rims.pull hf (Rims.pull C.diffeo (Rims.ofSmooth (rimPlots C.G M w e)))⟩

/-- Normal form needed only for one distinguished boundary component at a time. -/
def Puncture : Prop :=
  ∀ {W : Body.{u} 2} {A : Closed.{u} 1} {n : ℕ} (F : Face W A)
    (C : Collar A.smooth W F.map) (w : Rims A n) (i : Fin n),
    range F.map = boundary W.smooth → Capping W n → ∃ f, Outside F C w i f

theorem joinStep (p : Puncture.{u}) : JoinStep.{u} := by
  intro E H J A T R fe de fh dh fj jm jn a t
  have ca : Capping J.M 1 := ⟨E,A,jm,fe,de,a⟩
  have ct : Capping J.N 1 := ⟨H,T,jn,fh,dh,t⟩
  obtain ⟨w⟩ := getRims J.G fj.2 ct
  obtain ⟨f,l⟩ := p J.F J.L (w.pull J.diffeo) 0 fj.1 ca
  obtain ⟨g,r⟩ := p J.G J.R w 0 fj.2 ct
  exact (fitSingle (D := J) l r (fun _ => rfl)).realize R

theorem tubeStep (p : Puncture.{u}) : TubeStep.{u} := by
  intro C D P Q h sum
  obtain ⟨⟨fc,dc,eq,fd,ann⟩,x,y,ne⟩ := sum
  have ca : Capping D.M 2 := ⟨C,P,eq,fc,dc,h⟩
  obtain ⟨a⟩ := AnnulusCylinder.align D.G D.R fd.2 ann
  obtain ⟨w,r,hr⟩ := round (D := D) a
  obtain ⟨B,cl,side⟩ := orderSides D.F fd.1 w (by rw [eq]; exact separateBoundary P fc dc ne)
  obtain ⟨f,l⟩ := p D.F D.L w 0 fd.1 ca
  obtain ⟨g,j⟩ := p D.F D.L w 1 fd.1 ca
  obtain ⟨_,k⟩ := fitDouble (D := D) l j B cl side hr
  exact k.realize Q

theorem closedSurfaceOfPuncture (dec : SurfaceSum.decompositionType.{u}) (p : Puncture.{u}) :
    closedSurfaceType.{u} := closedSurfaceOfSurgery dec (tubeStep p) (joinStep p)

end JointTopology.LowDimension.Neck
noncomputable section
namespace JointTopology.LowDimension.Neck
open HandleData Set Filter Topology Metric Real SmoothManifolds.ModelData AnnulusDiskMove
open scoped ContDiff
universe u

theorem straighten {j : ℂ → E} (sm : ∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ j z)
    (inj : Function.Injective (fderiv ℝ j 0)) :
    ∃ F : E ≃ₜ E, ContDiff ℝ ∞ F ∧ ContDiff ℝ ∞ F.symm ∧
      (∀ᶠ z in 𝓝 0, F (j z) = equator z) := by
  let L := fderiv ℝ j 0
  let a := LinearEquiv.ofInjective L.toLinearMap inj
  let b := LinearEquiv.ofInjective equator.toLinearMap
    (show Function.Injective equator from Function.LeftInverse.injective (g := pr) pr_eq)
  obtain ⟨B,hB⟩ := Submodule.exists_linearEquiv_restrict_eq (a.symm.trans b)
  let A := B.toContinuousLinearEquiv
  have eq (z : ℂ) : A (L z) = equator z := by
    have t := hB (a z)
    rw [LinearEquiv.trans_apply,a.symm_apply_apply] at t
    exact t.symm
  let f := fun z => A (j z - j 0) - equator z
  have df : HasFDerivAt f (0 : ℂ →L[ℝ] E) 0 := by
    have h : HasFDerivAt j L 0 := (sm.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    have e : A.toContinuousLinearMap.comp L - equator = 0 := by
      ext z : 1
      exact sub_eq_zero.mpr (eq z)
    rw [← e]
    exact (A.hasFDerivAt.comp 0 (h.sub_const _)).sub equator.hasFDerivAt
  have d : HasFDerivAt (f ∘ pr) (0 : E →L[ℝ] E) 0 := by
    have e : HasFDerivAt f (0 : ℂ →L[ℝ] E) (pr 0) := by rw [map_zero]; exact df
    simpa using e.comp 0 pr.hasFDerivAt
  obtain ⟨δ,pos,g⟩ := smallGerm (E := E) univ univ_mem
  have s : ∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ (f ∘ pr) x := by
    have t : Tendsto pr (𝓝 0) (𝓝 0) := by simpa using pr.continuous.tendsto 0
    filter_upwards [t.eventually sm] with x hx
    exact ((A.contDiff.contDiffAt.comp _ (hx.sub contDiffAt_const)).sub
      equator.contDiff.contDiffAt).comp _ pr.contDiff.contDiffAt
  obtain ⟨G,gs,gi,h,_⟩ := g _ (by simp [f]) s (by rw [d.fderiv,norm_zero]; exact pos)
  let F := ((Homeomorph.addRight (-(j 0))).trans A.toHomeomorph).trans G.symm
  refine ⟨F,gi.comp (A.contDiff.comp (contDiff_id.add contDiff_const)),?_,?_⟩
  · exact (A.symm.contDiff.comp gs).sub contDiff_const
  · have t : Tendsto equator (𝓝 0) (𝓝 0) := by simpa using equator.continuous.tendsto 0
    filter_upwards [t.eventually h] with z hz
    change G.symm (A (j z + -j 0)) = _
    rw [G.symm_apply_eq,hz]
    simp [f,sub_eq_add_neg,add_comm]

/-- A parametrized cap disk extended out along the chosen collar. -/
structure Mount {W : Body.{u} 2} {A : Closed.{u} 1} {n : ℕ} (F : Face W A)
    (C : Collar A.smooth W F.map) (w : Rims A n) (i : Fin n)
    (f : W.X → E) (j : ℂ → E) (R : ℝ) : Prop extends Placed W f where
  large : 1 < R
  smooth : ContDiffOn ℝ ∞ j (ball 0 R)
  one : InjOn j (ball 0 R)
  detect : ∀ {d : ℕ} {s : Set (Euclidean d)} (k : s → ℂ) (x : s),
    ContinuousAt k x → ‖k x‖ < R → ambient id s (j ∘ k) x → ambient id s k x
  leaves : ∀ x z, ‖z‖ < R → f x = j z →
    1 ≤ ‖z‖ ∧ (‖z‖ = 1 → ∃ a, F.map a = x ∧ (w.e a).1 = i) ∧
    ∃ g : W.X → ℂ, ContinuousAt g x ∧ g x = z ∧ j ∘ g =ᶠ[𝓝 x] f
  fit : ∃ δ : ℝ, 0 < δ ∧ ∀ a, (w.e a).1 = i → ∀ t : Ico (0:ℝ) C.width, t.val < δ →
    f (C.j (a,t)) = j (exp t.val • ((w.e a).2 : ℂ))

variable {W : Body.{u} 2} {A : Closed.{u} 1} {n : ℕ} {F : Face W A}
  {C : Collar A.smooth W F.map} {w : Rims A n} {i : Fin n}
  {f : W.X → E} {j : ℂ → E} {R : ℝ}

theorem Mount.derivative (h : Mount F C w i f j R) : Function.Injective (fderiv ℝ j 0) := by
  have z : (0:ℂ) ∈ ball (0:ℂ) R := mem_ball_self (zero_lt_one.trans h.large)
  let T := closedBall (0:ℂ) 1
  have sub : T ⊆ ball (0:ℂ) R := closedBall_subset_ball h.large
  have : CompactSpace T := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let a : T → Euclidean 4 := flatten ∘ j ∘ Subtype.val
  have c : Continuous a := flatten.continuous.comp
    (continuousOn_iff_continuous_domRestrict.mp (h.smooth.continuousOn.mono sub))
  have emb : IsEmbedding a := (c.isClosedEmbedding (fun x y e =>
    Subtype.ext (h.one (sub x.property) (sub y.property) (flatten.injective e)))).isEmbedding
  let e := emb.toHomeomorph
  let o : T := ⟨0,mem_closedBall_self zero_le_one⟩
  let k : range a → ℂ := Subtype.val ∘ e.symm
  have inv (x : T) : k (e x) = x.val := congrArg Subtype.val (e.symm_apply_apply x)
  have p : ambient id (range a) (j ∘ k) (e o) := by
    apply (plotEquiv flatten).mp
    exact ⟨univ,isOpen_univ,mem_univ _,id,contDiff_id.contDiffOn,
      Eventually.of_forall fun y => congrArg Subtype.val (e.apply_symm_apply y).symm⟩
  obtain ⟨V,v,m,G,t,q⟩ := h.detect k (e o)
    (continuous_subtype_val.comp e.symm.continuous).continuousAt
    (by rw [inv]; exact show ‖(0:ℂ)‖ < R by rw [norm_zero]; exact zero_lt_one.trans h.large) p
  have dj := ((h.smooth.contDiffAt (isOpen_ball.mem_nhds z)).differentiableAt (by simp)).hasFDerivAt
  have dg := ((t.contDiffAt (v.mem_nhds m)).differentiableAt (by simp)).hasFDerivAt
  have d : HasFDerivAt (G ∘ flatten ∘ j) _ 0 := dg.comp 0 (flatten.hasFDerivAt.comp 0 dj)
  have eq : G ∘ flatten ∘ j =ᶠ[𝓝 0] id := by
    have ev : ∀ᶠ x in 𝓝 o, G (flatten (j x.val)) = x.val :=
      ((e.continuous.tendsto o).eventually q).mono fun x hx => hx.trans (inv x)
    rw [show 𝓝 o = comap (Subtype.val : T → ℂ) (𝓝 (0:ℂ)) from
      IsInducing.subtypeVal.nhds_eq_comap o] at ev
    obtain ⟨D,hd,s⟩ := ev
    filter_upwards [hd,closedBall_mem_nhds (0:ℂ) one_pos] with y hy hm
    exact s (show (⟨y,hm⟩ : T) ∈ Subtype.val ⁻¹' D from hy)
  have i := d.unique ((hasFDerivAt_id _).congr_of_eventuallyEq eq)
  intro a b ab
  have hh := congrArg (fun v => fderiv ℝ G (e o).val (flatten v)) ab
  change (ContinuousLinearMap.comp (fderiv ℝ G (e o).val)
    (flatten.toContinuousLinearMap.comp (fderiv ℝ j 0))) a =
    (ContinuousLinearMap.comp (fderiv ℝ G (e o).val)
    (flatten.toContinuousLinearMap.comp (fderiv ℝ j 0))) b at hh
  rw [i] at hh
  exact hh

theorem Mount.flat (h : Mount F C w i f j R) :
    ∃ f' j', Mount F C w i f' j' R ∧ j' =ᶠ[𝓝 0] equator := by
  have m : ball (0:ℂ) R ∈ 𝓝 0 := ball_mem_nhds _ (zero_lt_one.trans h.large)
  obtain ⟨B,s,t,e⟩ := straighten (Filter.Eventually.mono m fun z hz =>
    h.smooth.contDiffAt (isOpen_ball.mem_nhds hz)) h.derivative
  refine ⟨B ∘ f,B ∘ j,⟨⟨B.isEmbedding.comp h.emb,?_⟩,h.large,s.comp_contDiffOn h.smooth,
    fun _ hx _ hy eq => h.one hx hy (B.injective eq),?_,?_,?_⟩,e⟩
  · intro y d u k x _
    exact (h.plots _ d u k x rfl).trans ⟨fun p => plotMap p s,fun p =>
      plotComp p isOpen_univ (mem_univ _) t.contDiffOn
        (Eventually.of_forall fun _ => B.symm_apply_apply _)⟩
  · intro d u k x c n b
    exact h.detect k x c n (plotComp b isOpen_univ (mem_univ _) t.contDiffOn
      (Eventually.of_forall fun _ => B.symm_apply_apply _))
  · intro x z hz eq
    obtain ⟨a,b,g,c,gx,k⟩ := h.leaves x z hz (B.injective eq)
    exact ⟨a,b,g,c,gx,k.fun_comp B⟩
  · obtain ⟨δ,pos,k⟩ := h.fit
    exact ⟨δ,pos,fun a ha t ht => congrArg B (k a ha t ht)⟩

theorem growScale {R : ℝ} (h : 1 < R) {b : ℝ} (hb : b ∈ Ioc (0:ℝ) 1) :
    ∃ (G : ℂ ≃ₜ ℂ) (r q : ℝ), 1 < r ∧ r < q ∧ q < R ∧ ContDiff ℝ ∞ G ∧
      ContDiff ℝ ∞ G.symm ∧ (∀ z, ‖z‖ ≤ r → G z = b • z) ∧ ∀ z, q ≤ ‖z‖ → G z = z := by
  obtain ⟨q,hq,hR⟩ := exists_between h
  obtain ⟨r,hr,h'⟩ := exists_between hq
  have rp := zero_lt_one.trans hr
  obtain ⟨g,s,t,e,l⟩ := scalesDisk (E := ℂ) (q/r) ((one_lt_div rp).mpr h')
    (right_mem_Ioc.mpr zero_lt_one) hb
  let a : ℂ ≃ₜ ℂ := Homeomorph.smulOfNeZero r rp.ne'
  have aa (x : ℂ) : a.symm x = r⁻¹ • x := rfl
  have sa : ContDiff ℝ ∞ a := by change ContDiff ℝ ∞ (fun z : ℂ => r • z); fun_prop
  have sb : ContDiff ℝ ∞ a.symm := by change ContDiff ℝ ∞ (fun z : ℂ => r⁻¹ • z); fun_prop
  refine ⟨(a.symm.trans g).trans a,r,q,hr,h',hR,sa.comp (s.comp sb),sa.comp (t.comp sb),?_,?_⟩
  · intro z hz
    have m : ‖a.symm z‖ ≤ 1 := by
      rw [aa,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos rp,inv_mul_eq_div]
      exact (div_le_one rp).mpr hz
    change a (g (a.symm z)) = _
    simp only [one_smul] at e
    rw [e _ m]
    change r • (b • (a.symm z)) = _
    rw [smul_comm]
    exact congrArg (b • ·) (a.apply_symm_apply z)
  · intro z hz
    change a (g (a.symm z)) = _
    rw [l,a.apply_symm_apply]
    rw [aa,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos rp,inv_mul_eq_div]
    exact div_le_div_of_nonneg_right hz rp.le

/-- Apply a change of coordinates supported on a smaller disk, extending by
the identity. Its restriction to the surface will be smooth. -/
theorem alter {q : ℝ} (hq : q < R) (h : Mount F C w i f j R)
    (G : ℂ ≃ₜ ℂ) (fix : ∀ z, q ≤ ‖z‖ → G z = z) :
    ∃ T : E → E, Function.Injective T ∧
      (∀ z, ‖z‖ < R → T (j z) = j (G z)) ∧
      ∀ v ∉ j '' closedBall (0:ℂ) q, T v = v := by
  classical
  let B := ball (0:ℂ) R
  have sub : closedBall (0:ℂ) q ⊆ B := closedBall_subset_ball hq
  have mem (z) (hz : z ∈ B) : G z ∈ B := by
    by_contra n
    have large : R ≤ ‖G z‖ := by simpa [B] using n
    exact n ((G.injective (fix _ (hq.le.trans large))).symm ▸ hz)
  have ex (v : E) (hv : v ∈ j '' B) : ∃ z ∈ B, j z = v := hv
  let t (v) (hv : v ∈ j '' B) := (ex v hv).choose
  have ht (v) (hv : v ∈ j '' B) : t v hv ∈ B ∧ j (t v hv) = v := (ex v hv).choose_spec
  let T (v : E) := if hv : v ∈ j '' B then j (G (t v hv)) else v
  have inside (z) (hz : z ∈ B) : T (j z) = j (G z) := by
    have m : j z ∈ j '' B := ⟨z,hz,rfl⟩
    rw [show T (j z) = j (G (t _ m)) by unfold T; rw [dite_eq_left m],
      h.one (ht _ m).1 hz (ht _ m).2]
  refine ⟨T,?_,fun z hz => inside z (by simpa [B] using hz),?_⟩
  · intro x y e
    by_cases mx : x ∈ j '' B <;> by_cases my : y ∈ j '' B
    · obtain ⟨a,ha,rfl⟩ := mx
      obtain ⟨b,hb,rfl⟩ := my
      rw [inside a ha,inside b hb] at e
      exact congrArg j (G.injective (h.one (mem _ ha) (mem _ hb) e))
    · obtain ⟨a,ha,rfl⟩ := mx
      rw [inside a ha,show T y = y by unfold T; rw [dite_eq_right my]] at e
      exact (my ⟨_,mem _ ha,e⟩).elim
    · obtain ⟨b,hb,rfl⟩ := my
      rw [inside b hb,show T x = x by unfold T; rw [dite_eq_right mx]] at e
      exact (mx ⟨_,mem _ hb,e.symm⟩).elim
    · unfold T at e; rwa [dite_eq_right mx,dite_eq_right my] at e
  · intro v n
    by_cases m : v ∈ j '' B
    · obtain ⟨z,hz,rfl⟩ := m
      rw [inside z hz,fix z (le_of_not_ge fun l => n ⟨z,by simpa using l,rfl⟩)]
    · unfold T; rw [dite_eq_right m]

theorem Mount.move [CompactSpace W.X] (h : Mount F C w i f j R)
    {q : ℝ} (hq : q < R) (G : ℂ ≃ₜ ℂ) (s : ContDiff ℝ ∞ G) (t : ContDiff ℝ ∞ G.symm)
    (fix : ∀ z, q ≤ ‖z‖ → G z = z)
    (T : E → E) (inj : Function.Injective T)
    (eq : ∀ z, ‖z‖ < R → T (j z) = j (G z))
    (off : ∀ v ∉ j '' closedBall (0:ℂ) q, T v = v) : Placed W (T ∘ f) := by
  have cases (x : W.X) : (T ∘ f =ᶠ[𝓝 x] f) ∨
      ∃ g : W.X → ℂ, ContinuousAt g x ∧ j ∘ g =ᶠ[𝓝 x] f ∧
        j ∘ G ∘ g =ᶠ[𝓝 x] T ∘ f ∧ g x ∈ ball (0:ℂ) R ∧ G (g x) ∈ ball (0:ℂ) R := by
    by_cases m : f x ∈ j '' closedBall (0:ℂ) q
    · obtain ⟨z,n,e⟩ := m
      have hz : ‖z‖ < R := lt_of_le_of_lt (by simpa using n) hq
      obtain ⟨_,_,g,c,gx,l⟩ := h.leaves x z hz e.symm
      have v : g x ∈ ball (0:ℂ) R := by simpa [gx] using hz
      refine Or.inr ⟨g,c,l,?_,v,?_⟩
      · filter_upwards [l,c.eventually (isOpen_ball.eventually_mem v)] with y hy hm
        exact (eq _ (by simpa using hm)).symm.trans (congrArg T hy)
      · rw [gx,mem_ball,dist_zero_right]
        by_contra! bad
        have r := G.injective (fix _ (hq.le.trans bad))
        exact hz.not_ge (r ▸ bad)
    · have k := (isCompact_closedBall (0:ℂ) q).image_of_continuousOn
        (h.smooth.continuousOn.mono (closedBall_subset_ball hq))
      exact Or.inl ((h.emb.continuous.continuousAt.eventually
        (k.isClosed.isOpen_compl.eventually_mem m)).mono fun _ n => off _ n)
  have a : Continuous (T ∘ f) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    rcases cases x with l|⟨g,c,_,e,_,u⟩
    · exact h.emb.continuous.continuousAt.congr l.symm
    · exact ((h.smooth.continuousOn.continuousAt (isOpen_ball.mem_nhds u)).comp (f := G ∘ g)
        (G.continuous.continuousAt.comp (f := g) c)).congr e
  have b := (a.isClosedEmbedding (inj.comp h.emb.injective)).isEmbedding
  refine ⟨b,?_⟩
  intro y d u k x _
  have go (ck : ContinuousAt k x) :
      ambient id u (f ∘ k) x ↔ ambient id u ((T ∘ f) ∘ k) x := by
    rcases cases (k x) with l|⟨g,c,a,e,m,n⟩
    · exact plotCongr (l.symm.comp_tendsto ck)
    refine (plotCongr (a.symm.comp_tendsto ck)).trans
      (Iff.trans ?_ (plotCongr (e.comp_tendsto ck)))
    constructor
    · intro p
      have v := h.detect (g ∘ k) x (c.comp ck) (by simpa using m) p
      exact plotComp (plotMap v s) isOpen_ball n h.smooth .rfl
    · intro p
      have v := h.detect (G ∘ g ∘ k) x (G.continuous.continuousAt.comp (c.comp ck))
        (by simpa using n) p
      have z : ambient id u (g ∘ k) x := plotComp v isOpen_univ (mem_univ _) t.contDiffOn
        (Eventually.of_forall fun _ => G.symm_apply_apply _)
      exact plotComp z isOpen_ball m h.smooth .rfl
  exact ⟨fun p => (go p.1).mp ((h.plots _ d u k x rfl).mp p),
    fun p => (h.plots _ d u k x rfl).mpr
      ((go (b.isInducing.continuousAt_iff.mpr (plotContinuous p))).mpr p)⟩

theorem Mount.outside [CompactSpace W.X] (h : Mount F C w i f j R) :
    ∃ f', Outside F C w i f' := by
  obtain ⟨f,j,h,flat⟩ := h.flat
  obtain ⟨Q,ql,qr⟩ := exists_between h.large
  obtain ⟨d,dp,df⟩ := Metric.mem_nhds_iff.mp flat
  have z0 : j 0 = 0 := flat.eq_of_nhds.trans (map_zero _)
  let K := closedBall (0:ℂ) Q \ ball 0 d
  have sub : K ⊆ ball (0:ℂ) R := sdiff_subset.trans (closedBall_subset_ball qr)
  have ck : IsCompact (range f ∪ j '' K) :=
    (isCompact_range h.emb.continuous).union
      (((isCompact_closedBall _ _).diff isOpen_ball).image_of_continuousOn (h.smooth.continuousOn.mono sub))
  have nul : (0:E) ∉ range f ∪ j '' K := by
    rintro (⟨x,hx⟩|⟨x,hx,e⟩)
    · have := (h.leaves x 0 (by simpa using zero_lt_one.trans h.large) (hx.trans z0.symm)).1
      norm_num at this
    · have eq := h.one (sub hx) (mem_ball_self (zero_lt_one.trans h.large)) (e.trans z0.symm)
      exact hx.2 (eq.symm ▸ mem_ball_self dp)
  obtain ⟨ε,ep,gap⟩ := Metric.mem_nhds_iff.mp (ck.isClosed.isOpen_compl.mem_nhds nul)
  obtain ⟨b,bp,bl⟩ := exists_between (lt_min (lt_min dp ep) zero_lt_one)
  have bd := (lt_min_iff.mp (lt_min_iff.mp bl).1).1
  have be := (lt_min_iff.mp (lt_min_iff.mp bl).1).2
  obtain ⟨G,r,q,rl,rq,qq,s,t,sm,fix⟩ := growScale ql
    (show b ∈ Ioc (0:ℝ) 1 from ⟨bp,(lt_min_iff.mp bl).2.le⟩)
  obtain ⟨T,inj,eq,off⟩ := alter (qq.trans qr) h G fix
  have moved := h.move (qq.trans qr) G s t fix T inj eq off
  have near (x) (m : ‖T (f x)‖ ≤ b) :
      ‖T (f x)‖ = b ∧ ∃ a, F.map a = x ∧ (w.e a).1 = i := by
    have no : T (f x) ∉ range f ∪ j '' K := gap (by simpa using m.trans_lt be)
    have mem : f x ∈ j '' closedBall (0:ℂ) q := by
      by_contra n
      exact no (Or.inl ⟨x,(off _ n).symm⟩)
    obtain ⟨z,hz,e⟩ := mem
    have lt : ‖z‖ < R := lt_of_le_of_lt (by simpa using hz) (qq.trans qr)
    have em : T (f x) = j (G z) := (congrArg T e.symm).trans (eq z lt)
    have gm : G z ∈ closedBall (0:ℂ) Q := by
      by_contra n
      have l : Q < ‖G z‖ := by simpa using n
      have v := G.injective (fix _ (qq.trans l).le)
      exact n (v.symm ▸ closedBall_subset_closedBall qq.le hz)
    have small : G z ∈ ball (0:ℂ) d := by
      by_contra n
      exact no (Or.inr ⟨G z,⟨gm,n⟩,em.symm⟩)
    rw [em,show j (G z) = equator (G z) from df small,equator_norm] at m ⊢
    have k : ‖b⁻¹ • G z‖ ≤ 1 := by
      rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos bp,inv_mul_eq_div]
      exact (div_le_one bp).mpr m
    have ze : b⁻¹ • G z = z := G.injective
      ((sm _ (k.trans rl.le)).trans (smul_inv_smul₀ bp.ne' _))
    rw [ze] at k
    obtain ⟨a,c,_⟩ := h.leaves x z lt e.symm
    have u := k.antisymm a
    refine ⟨?_,c u⟩
    rw [sm z (k.trans rl.le),norm_smul,u,mul_one,Real.norm_of_nonneg bp.le]
  let L : E ≃L[ℝ] E := (LinearEquiv.ofBijective
    (b⁻¹ • LinearMap.id : E →ₗ[ℝ] E)
    ⟨fun x y e => by
        have r := congrArg (b • ·) (show b⁻¹ • x = b⁻¹ • y from e)
        simpa only [smul_inv_smul₀ bp.ne'] using r,
      fun x => ⟨b • x,inv_smul_smul₀ bp.ne' x⟩⟩).toContinuousLinearEquiv
  have ln (x : W.X) : ‖L (T (f x))‖ = ‖T (f x)‖ / b := by
    change ‖b⁻¹ • T (f x)‖ = _
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos bp,inv_mul_eq_div]
  refine ⟨L ∘ T ∘ f,⟨⟨L.toHomeomorph.isEmbedding.comp moved.emb,fun _ d s g x _ =>
    (moved.plots _ d s g x rfl).trans (plotEquiv (f := (T ∘ f) ∘ g) L).symm⟩,?_,?_,?_⟩⟩
  · intro x
    rw [Function.comp_apply,Function.comp_apply,ln,one_le_div bp]
    exact le_of_not_gt fun l => l.ne (near x l.le).1
  · intro x e
    rw [Function.comp_apply,Function.comp_apply,ln,div_eq_one_iff_eq bp.ne'] at e
    exact (near x e.le).2
  obtain ⟨δ,pos,fit⟩ := h.fit
  have less := one_lt_div bp |>.mpr bd
  refine ⟨min δ (min (log r) (log (d/b))),lt_min pos (lt_min (log_pos rl) (log_pos less)),?_⟩
  intro a ha y hy
  obtain ⟨u,hy⟩ := lt_min_iff.mp hy
  obtain ⟨v,l⟩ := lt_min_iff.mp hy
  let z := exp y.val • ((w.e a).2 : ℂ)
  have nz : ‖z‖ = exp y.val := by
    unfold z; rw [norm_smul,Real.norm_of_nonneg (exp_pos _).le,Circle.norm_coe,mul_one]
  have zr : ‖z‖ < r := nz ▸ (lt_log_iff_exp_lt (zero_lt_one.trans rl)).mp v
  have bz : b • z ∈ ball (0:ℂ) d := by
    rw [mem_ball,dist_zero_right,norm_smul,Real.norm_of_nonneg bp.le,nz,mul_comm]
    exact (lt_div_iff₀ bp).mp ((lt_log_iff_exp_lt (by positivity)).mp l)
  change b⁻¹ • T (f _) = _
  rw [fit a ha y u,eq z (zr.trans (rq.trans (qq.trans qr))),sm z zr.le,
    show j (b • z) = equator (b • z) from df bz,map_smul,inv_smul_smul₀ bp.ne']
  exact map_smul equator _ _
end JointTopology.LowDimension.Neck
noncomputable section
namespace JointTopology.LowDimension.Neck
open HandleData GlueData Cap Cap.Polar DGlue Set Filter Topology Metric Real SmoothManifolds.ModelData
open scoped ContDiff
universe u
variable {W : Body.{u} 2} {A B : Closed.{u} 1} {n : ℕ}

def polarZ (z : S) (t : ℝ) := exp t • (z:ℂ)

@[simp] theorem polarNorm (z : S) (t : ℝ) : ‖polarZ z t‖ = exp t := by
  simp [polarZ]

def direction (z : ℂ) : S :=
  if h : 0 < ‖z‖ then ⟨‖z‖⁻¹ • z,by
    change _ ∈ sphere (0:ℂ) 1
    rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ h.ne']⟩
  else 1

theorem dirVal {z : ℂ} (h : 0 < ‖z‖) : (direction z : ℂ) = ‖z‖⁻¹ • z := by
  simp [direction,h]

theorem dirCont {z : ℂ} (h : 0 < ‖z‖) : ContinuousAt direction z := by
  apply IsInducing.subtypeVal.continuousAt_iff.mpr
  apply ((continuousAt_id.norm.inv₀ h.ne').smul continuousAt_id).congr
  filter_upwards [continuousAt_id.norm.eventually (lt_mem_nhds h)] with y hy
  exact (dirVal hy).symm

@[simp] theorem dirPolar (z : S) (t : ℝ) : direction (polarZ z t) = z := by
  apply Subtype.ext
  rw [dirVal (by rw [polarNorm]; exact exp_pos _),polarNorm]
  exact inv_smul_smul₀ (exp_pos _).ne' _

theorem polarDir {z : ℂ} (h : 0 < ‖z‖) : polarZ (direction z) (log ‖z‖) = z := by
  rw [polarZ,exp_log h,dirVal h,smul_inv_smul₀ h.ne']

abbrev Short := Ico (0:ℝ) 1

def radial (p : S × Short) : Disk 2 :=
  ⟨plane (polarZ p.1 (-p.2.val)),by
    rw [plane.norm_map,polarNorm,exp_le_one_iff]; exact neg_nonpos.mpr p.2.property.1⟩

theorem radialOpen : IsOpenEmbedding radial := by
  let T := {d : Disk 2 | exp (-1) < ‖d.val‖}
  have op : IsOpen T := isOpen_lt continuous_const continuous_subtype_val.norm
  have pos (d : T) : 0 < ‖d.val.val‖ := (exp_pos _).trans d.property
  let e : S × Short ≃ₜ T := {
    toFun := fun p => ⟨radial p,by
      change exp (-1) < ‖plane _‖
      rw [plane.norm_map,polarNorm,exp_lt_exp]; exact neg_lt_neg p.2.property.2⟩
    invFun := fun d => (direction (plane.symm d.val.val), ⟨-log ‖d.val.val‖,
      neg_nonneg.mpr (log_nonpos (pos d).le d.val.property),
      neg_lt.mpr ((lt_log_iff_exp_lt (pos d)).mpr d.property)⟩)
    left_inv := by
      rintro ⟨z,t⟩
      apply Prod.ext
      · simp [radial]
      · apply Subtype.ext; simp [radial]
    right_inv := by
      intro d
      apply Subtype.ext
      apply Subtype.ext
      change plane (polarZ _ (- -log ‖d.val.val‖)) = _
      rw [neg_neg,← plane.symm.norm_map d.val.val,polarDir (by rw [plane.symm.norm_map]; exact pos d),
        plane.apply_symm_apply]
    continuous_toFun := by unfold radial polarZ; fun_prop
    continuous_invFun := by
      apply continuous_iff_continuousAt.mpr
      intro d
      have c := continuous_subtype_val.comp (continuous_subtype_val (p := fun x => x ∈ T))
      apply ContinuousAt.prodMk
      · exact (dirCont (by simp only [plane.symm.norm_map]; exact pos d)).comp (plane.symm.continuous.comp c).continuousAt
      · apply IsInducing.subtypeVal.continuousAt_iff.mpr
        exact (c.norm.continuousAt.log (pos d).ne').neg
  }
  exact op.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding

section
variable {d : ℕ} {s : Set (Euclidean d)} {x : s}

theorem polarPlot (z : s → S) (t : s → ℝ) :
    ambient id s (fun y => polarZ (z y) (t y)) x ↔
      ambient id s (fun y => (z y : ℂ)) x ∧ ambient id s t x := by
  rw [← ringPlot]
  constructor
  · intro p
    exact plotComp p isOpen_univ (mem_univ _) equator.contDiff.contDiffOn
      (Eventually.of_forall fun y => map_smul equator _ _)
  · intro p
    exact plotComp p isOpen_univ (mem_univ _) pr.contDiff.contDiffOn
      (Eventually.of_forall fun y => by simp only [Function.comp_apply,ringPoint,map_smul,pr_eq,polarZ])

theorem negPlot (t : s → ℝ) :
    ambient id s (fun y => -t y) x ↔ ambient id s t x := by
  exact ⟨fun p => plotComp p isOpen_univ (mem_univ _) contDiff_id.neg.contDiffOn
    (Eventually.of_forall fun y => neg_neg _),fun p => plotMap p contDiff_id.neg⟩

theorem rimPlot (w : Rims A n) (i : Fin n) (z : s → S) :
    charts A.smooth s (fun y => w.e.symm (i,z y)) x ↔ ambient id s (fun y => (z y:ℂ)) x := by
  rw [w.plots]
  simp only [Homeomorph.apply_symm_apply]
  exact ⟨And.right,fun p => ⟨w.e.symm.continuous.continuousAt.comp
    (continuousAt_const.prodMk (IsInducing.subtypeVal.continuousAt_iff.mpr (plotContinuous p))),p⟩⟩

theorem moveRim (w v : Rims A n) :
    IsDiffeomorphism A.smooth A.smooth (v.e.symm ∘ w.e) := by
  have sm (a b : Rims A n) : IsSmooth A.smooth A.smooth (b.e.symm ∘ a.e) := by
    have c := b.e.symm.continuous.comp a.e.continuous
    apply smoothOfMatches c
    intro _ k r g y _
    refine (a.plots _ _ _).trans (Iff.trans ?_ (b.plots _ _ _).symm)
    simp only [Function.comp_apply,Homeomorph.apply_symm_apply]
    exact and_congr ((a.e.trans b.e.symm).isInducing.continuousAt_iff) Iff.rfl
  exact ⟨sm w v,_,sm v w,(w.e.trans v.e.symm).symm_apply_apply,(w.e.trans v.e.symm).apply_symm_apply⟩

end

def diskCollar (M : Family W n) (w : Rims A n) (F : Face W A)
    (b : ∀ i z, F.map (w.e.symm (i,z)) = M.d (i,rimPoint z)) :
    Collar A.smooth W F.map where
  width := 1
  pos := zero_lt_one
  j p := M.d ((w.e p.1).1,radial ((w.e p.1).2,p.2))
  base a := by
    obtain ⟨⟨i,z⟩,rfl⟩ := w.e.symm.surjective a
    simp only [w.e.apply_symm_apply,b]
    congr 2
    apply Subtype.ext
    change plane (polarZ z (-0)) = plane z
    simp [polarZ]
  inward p := by
    rw [M.bd]
    change ‖plane (polarZ _ (-p.2.val))‖ = 1 ↔ _
    rw [plane.norm_map,polarNorm,exp_eq_one_iff,neg_eq_zero]
  product := by
    have o := M.d.isOpenEmbedding.comp ((IsOpenEmbedding.id.prodMap radialOpen).comp
      (((w.e.prodCongr (Homeomorph.refl Short)).trans (Homeomorph.prodAssoc _ _ _)).isOpenEmbedding))
    refine ⟨o,?_⟩
    intro _ k s g x _
    let i := (w.e (g x).1).1
    let z := fun y => (w.e (g y).1).2
    let t := fun y => (g y).2.val
    let l := fun y => radial (z y,(g y).2)
    have step (c : ContinuousAt (Prod.fst ∘ g) x) :
        pair (charts A.smooth) (ambient Subtype.val) s g x ↔
        charts W.smooth s (fun y => M.d ((w.e (g y).1).1,l y)) x := by
      have ev : (fun y => M.d (i,l y)) =ᶠ[𝓝 x] (fun y => M.d ((w.e (g y).1).1,l y)) := by
        filter_upwards [(w.e.continuous.continuousAt.comp c).fst.eventually
          ((isOpen_discrete {i}).eventually_mem (show (w.e (g x).1).1 ∈ {i} from rfl))] with y hy
        rw [show (w.e (g y).1).1 = i from hy]
      refine Iff.trans ?_ (((M.plots i _ k s l x rfl)).trans (chartsCongr W.smooth ev))
      change charts A.smooth s (Prod.fst ∘ g) x ∧ ambient id s t x ↔
        ambient id s (plane.toContinuousLinearEquiv ∘ fun y => polarZ (z y) (-t y)) x
      rw [w.plots,plotEquiv,polarPlot,negPlot]
      exact and_congr (and_iff_right c) Iff.rfl
    exact ⟨fun h => (step h.1.1).mp h,fun h =>
      (step (o.isInducing.continuousAt_iff.mpr h.1).fst).mpr h⟩

def changeFamily (M : Family W n) {f : W.X → W.X}
    (h : IsDiffeomorphism W.smooth W.smooth f)
    (bd : ∀ y, f y ∈ boundary W.smooth ↔ y ∈ boundary W.smooth) : Family W n where
  d := M.d.trans (show W.X ≃ₜ W.X from
    ⟨⟨f,h.2.choose,h.2.choose_spec.2.1,h.2.choose_spec.2.2⟩,
    continuous_iff_continuousAt.mpr fun x => (h.1 x).1,
    continuous_iff_continuousAt.mpr fun x => (h.2.choose_spec.1 x).1⟩)
  plots i _ k s g x _ := (M.plots i _ k s g x rfl).trans (diffeoPlots h _ x)
  bd i p := (bd _).trans (M.bd i p)

theorem alignDisk (M : Family W n) (w : Rims A n) (F : Face W A)
    (C : Collar A.smooth W F.map) (full : range F.map = boundary W.smooth) :
    ∃ (N : Family W n) (r : ℝ), 0 < r ∧ ∀ i z (t : Short) (s : Ico (0:ℝ) C.width),
      t.val = s.val → t.val < r → N.d (i,radial (z,t)) = C.j (w.e.symm (i,z),s) := by
  obtain ⟨v,hv⟩ := rimEquiv F full M
  let a := Rims.ofSmooth (rimPlots F M v hv)
  obtain ⟨e,he,b⟩ := diskExtension F full M _ (moveRim a w)
  have bd : ∀ y, e y ∈ boundary W.smooth ↔ y ∈ boundary W.smooth := by
    intro y
    rw [← full]
    obtain ⟨g,_,l,_⟩ := he.2
    constructor
    · rintro ⟨x,hx⟩
      obtain ⟨z,rfl⟩ := (a.e.trans w.e.symm).surjective x
      exact ⟨z,Function.LeftInverse.injective l ((b z).trans hx)⟩
    · rintro ⟨x,rfl⟩
      exact ⟨_,(b x).symm⟩
  let N := changeFamily M he bd
  have base (i z) : F.map (w.e.symm (i,z)) = N.d (i,rimPoint z) := by
    change _ = e (M.d _)
    rw [← hv,b]
    change _ = F.map (w.e.symm (v.symm (v _)))
    rw [v.symm_apply_apply]
  let c := diskCollar N w F base
  have := A.closed.1
  obtain ⟨f,r,h,_,fix,pos,_,_,eq⟩ := CollarComparison.compareCollars c C univ
    isCompact_univ univ isOpen_univ (subset_univ _)
  have fixed (x) : f (F.map x) = F.map x := fix ⟨x,mem_univ _,rfl⟩
  have bd' (y) : f y ∈ boundary W.smooth ↔ y ∈ boundary W.smooth := by
    rw [← full]
    constructor
    · rintro ⟨x,hx⟩
      exact ⟨x,Function.LeftInverse.injective h.2.choose_spec.2.1 ((fixed x).trans hx)⟩
    · rintro ⟨x,rfl⟩
      exact ⟨x,(fixed x).symm⟩
  refine ⟨changeFamily N h bd',r,pos,?_⟩
  intro i z t s ts tr
  have H := eq (w.e.symm (i,z)) (mem_univ _) t s ts tr
  change f (N.d ((w.e (w.e.symm (i,z))).1,radial ((w.e (w.e.symm (i,z))).2,t))) = _ at H
  rw [w.e.apply_symm_apply] at H
  exact H

end JointTopology.LowDimension.Neck
noncomputable section
namespace JointTopology.LowDimension.Neck
open HandleData GlueData Cap Cap.Polar DGlue Set Filter Topology Metric Real SmoothManifolds.ModelData
open scoped ContDiff
universe u
variable {W : Body.{u} 2} {A B : Closed.{u} 1} {n : ℕ}

open private diffeoOpen recoverPlot from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DCap

def pullLeft (F : Face W A) (G : Face W B) (C : Collar B.smooth W G.map)
    {a : A.X → B.X} (ha : IsDiffeomorphism A.smooth B.smooth a)
    (base : ∀ x, G.map (a x) = F.map x) : Collar A.smooth W F.map where
  width := C.width
  pos := C.pos
  j p := C.j (a p.1,p.2)
  base x := by rw [C.base]; exact base x
  inward p := C.inward _
  product := by
    refine ⟨C.product.1.comp ((diffeoOpen ha).prodMap IsOpenEmbedding.id),?_⟩
    intro _ d s g x _
    exact (and_congr (diffeoPlots ha (Prod.fst ∘ g) x) Iff.rfl).trans
      (C.product.2 _ d s (fun y => (a (g y).1,(g y).2)) x rfl)

abbrev Slot (r : ℝ) := Ioo (-r) r

structure Patch (F : Face W A) (C : Collar A.smooth W F.map) (w : Rims A n)
    (i : Fin n) where
  f : W.X → E
  placed : Placed W f
  b : Disk 2 → E
  inj : Function.Injective b
  plots : ∀ p, matchesAt (ambient Subtype.val) (ambient id) b p
  apart : ∀ x d, f x = b d → ‖d.val‖ = 1
  r : ℝ
  pos : 0 < r
  small : r ≤ C.width
  k : S × Slot r → E
  seam : ∀ p, matchesAt (pair (ambient (fun z : S => (z:ℂ))) (ambient Subtype.val))
    (ambient id) k p
  inside : ∀ z (t : Slot r) (a : Short), -t.val = a.val →
    k (z,t) = b (radial (z,a))
  short : r ≤ 1
  outside : ∀ z (t : Slot r) (a : Ico (0:ℝ) C.width), t.val = a.val →
    k (z,t) = f (C.j (w.e.symm (i,z),a))

theorem patchExists (F : Face W A) (C : Collar A.smooth W F.map) (w : Rims A n)
    (i : Fin n) (full : range F.map = boundary W.smooth) (hc : Capping W n) :
    Nonempty (Patch F C w i) := by
  obtain ⟨D,P,rfl,fc,⟨d,p,b⟩,_,q,eq,sq⟩ := hc
  obtain ⟨a,ha,ba⟩ := faceEquiv F D.F (full.trans fc.1.symm)
  let L := pullLeft F D.F D.L ha ba
  have := A.closed.1
  obtain ⟨H,l,hH,_,_,lp,lc,ld,el⟩ := CollarComparison.compareCollars C L univ
    isCompact_univ univ isOpen_univ (subset_univ _)
  obtain ⟨g,hg,gl,gr⟩ := ha.2
  obtain ⟨j,hj,jl,jr⟩ := D.diffeo.2
  let v := Rims.pull (A := D.B) (B := D.A) (f := j) ⟨hj,D.h,D.diffeo.1,jr,jl⟩
    (Rims.pull (A := D.A) (B := A) (f := g) ⟨hg,a,ha.1,gr,gl⟩ w)
  have ev (z : S) : v.e.symm (i,z) = D.h (a (w.e.symm (i,z))) := by
    apply v.e.injective
    rw [v.e.apply_symm_apply]
    change _ = w.e (g (j _))
    rw [jl _,gl _,w.e.apply_symm_apply]
  obtain ⟨M,m,mp,em⟩ := alignDisk ⟨d,p,b⟩ v D.G D.R fc.2
  let u : P.space.Y → E := flatten.symm ∘ q
  have eu : IsEmbedding u := flatten.symm.toHomeomorph.isEmbedding.comp eq
  have su : ∀ x, matchesAt (charts P.smooth) (ambient id) u x :=
    fun _ k s h x _ => (sq _ k s h x rfl).trans (plotEquiv (f := q ∘ h) flatten.symm).symm
  let r := min l (min m (min D.R.width 1))
  have rp : 0 < r := lt_min lp (lt_min mp (lt_min D.R.pos zero_lt_one))
  have rl : r ≤ l := min_le_left _ _
  have rm : r ≤ m := (min_le_right _ _).trans (min_le_left _ _)
  have rr : r ≤ D.R.width := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  let strip : S × Slot r → Strip D := fun x =>
    (a (w.e.symm (i,x.1)),⟨-x.2.val,neg_lt_neg (x.2.property.2.trans_le (rl.trans ld)),
      (neg_lt.mpr x.2.property.1).trans_le rr⟩)
  refine ⟨⟨u ∘ P.space.i ∘ H,⟨eu.comp (P.space.left.comp (diffeoOpen hH).isEmbedding),?_⟩,
    u ∘ P.space.j ∘ fun x => M.d (i,x),?_,?_,?_,r,rp,rl.trans lc,
    u ∘ P.space.seam ∘ strip,?_,?_,(min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_right _ _)),?_⟩⟩
  · intro _ k s t x _
    exact (diffeoPlots hH t x).trans ((Iff.intro (smoothPlots P.left.1)
      (recoverPlot P.space.left P.left)).trans (su _ k s (P.space.i ∘ H ∘ t) x rfl))
  · exact eu.injective.comp (P.space.right.injective.comp (M.d.injective.comp
      (fun _ _ h => congrArg Prod.snd h)))
  · intro _ k s t x _
    exact (M.plots i _ k s t x rfl).trans ((Iff.intro (smoothPlots P.right.1)
      (recoverPlot P.space.right P.right)).trans
        (su _ k s (fun y => P.space.j (M.d (i,t y))) x rfl))
  · intro x y e
    obtain ⟨z,_,hz⟩ := (P.space.meet (H x) (M.d (i,y))).mp (eu.injective e)
    exact (M.bd i y).mp (fc.2.subset ⟨_,hz⟩)
  · intro _ k s t x _
    exact (and_congr ((rimPlot w i (Prod.fst ∘ t)).symm.trans
      (diffeoPlots ha _ x)) (negPlot (fun y => (t y).2.val)).symm).trans
      ((P.seam.2 _ k s (strip ∘ t) x rfl).trans (su _ k s (P.space.seam ∘ strip ∘ t) x rfl))
  · intro z t y ty
    let s : Ico (0:ℝ) D.R.width := ⟨-t.val,ty.symm ▸ y.property.1,
      (neg_lt.mpr t.property.1).trans_le rr⟩
    have h := em i z y s ty.symm (ty ▸ (neg_lt.mpr t.property.1).trans_le rm)
    rw [ev] at h
    simp only [Function.comp_apply]
    rw [P.space.plus (strip (z,t)) (show 0 ≤ -t.val from s.property.1),h]
  · intro z t y ty
    let s : Ico (0:ℝ) L.width := ⟨- -t.val,by rw [neg_neg,ty]; exact y.property.1,
      by rw [neg_neg]; exact t.property.2.trans_le (rl.trans ld)⟩
    have h := el (w.e.symm (i,z)) (mem_univ _) y s (by simp [s,ty])
      (ty ▸ t.property.2.trans_le rl)
    simp only [Function.comp_apply]
    rw [P.space.minus (strip (z,t)) (show -t.val ≤ 0 from neg_nonpos.mpr (ty.symm ▸ y.property.1)),h]
    rfl

namespace Patch
variable {F : Face W A} {C : Collar A.smooth W F.map} {w : Rims A n} {i : Fin n}
  (P : Patch F C w i)

def disk (z : ℂ) : Disk 2 :=
  if h : ‖z‖ < 1 then ⟨plane z,by rw [plane.norm_map]; exact h.le⟩ else rimPoint 1

theorem diskVal {z : ℂ} (h : ‖z‖ < 1) : (disk z).val = plane z := by simp [disk,h]

def time (z : ℂ) : Slot P.r :=
  if h : log ‖z‖ ∈ Slot P.r then ⟨_,h⟩ else ⟨0,neg_lt_zero.mpr P.pos,P.pos⟩

theorem timeVal {z : ℂ} (h : log ‖z‖ ∈ Slot P.r) : (P.time z).val = log ‖z‖ := by
  simp [time,h]

def chart (z : ℂ) : E :=
  if ‖z‖ < 1 then P.b (disk z) else P.k (direction z,P.time z)

theorem ann {z : ℂ} (pos : 0 < ‖z‖) (h : log ‖z‖ ∈ Slot P.r) :
    P.chart z = P.k (direction z,P.time z) := by
  unfold chart
  split
  · rename_i lt
    let a : Short := ⟨-log ‖z‖,neg_nonneg.mpr (log_nonpos pos.le lt.le),
      (neg_lt.mpr h.1).trans_le P.short⟩
    rw [P.inside _ _ a (congrArg Neg.neg (P.timeVal h))]
    congr 1
    apply Subtype.ext
    rw [diskVal lt]
    change plane z = plane (polarZ (direction z) (- - log ‖z‖))
    rw [neg_neg,polarDir pos]
  · rfl

theorem extEq (z : S) (a : Ico (0:ℝ) C.width) (ar : a.val < P.r) :
    P.chart (polarZ z a.val) = P.f (C.j (w.e.symm (i,z),a)) := by
  have h : log ‖polarZ z a.val‖ ∈ Slot P.r := by
    rw [polarNorm,log_exp]
    exact ⟨(neg_lt_zero.mpr P.pos).trans_le a.property.1,ar⟩
  rw [P.ann (by rw [polarNorm]; exact exp_pos _) h,dirPolar]
  apply P.outside
  rw [P.timeVal h,polarNorm,log_exp]

theorem exterior {z : ℂ} (u : 1 ≤ ‖z‖) (v : ‖z‖ < exp P.r) :
    ∃ a : Ico (0:ℝ) C.width, a.val < P.r ∧ z = polarZ (direction z) a.val ∧
      P.chart z = P.f (C.j (w.e.symm (i,direction z),a)) := by
  have pos := zero_lt_one.trans_le u
  have t := (log_lt_iff_lt_exp pos).mpr v
  let a : Ico (0:ℝ) C.width := ⟨log ‖z‖,log_nonneg u,t.trans_le P.small⟩
  exact ⟨a,t,(polarDir pos).symm,(congrArg P.chart (polarDir pos).symm).trans
    (P.extEq _ a t)⟩

theorem sep {x : W.X} {z : ℂ} (e : P.f x = P.chart z) : 1 ≤ ‖z‖ := by
  by_contra! h
  rw [chart,ite_eq_left h] at e
  have a := P.apart _ _ e
  rw [diskVal h,plane.norm_map] at a
  exact h.ne a

theorem injective : InjOn P.chart (ball 0 (exp P.r)) := by
  intro z hz y hy e
  rw [mem_ball,dist_zero_right] at hz hy
  by_cases l : ‖z‖ < 1
  · have m : ‖y‖ < 1 := by
      by_contra! m
      obtain ⟨a,_,_,eq⟩ := P.exterior m hy
      exact l.not_ge (P.sep (eq.symm.trans e.symm))
    rw [chart,ite_eq_left l,chart,ite_eq_left m] at e
    have h := congrArg Subtype.val (P.inj e)
    rw [diskVal l,diskVal m] at h
    exact plane.injective h
  obtain ⟨a,_,az,ea⟩ := P.exterior (le_of_not_gt l) hz
  obtain ⟨b,_,by',eb⟩ := P.exterior (P.sep (ea.symm.trans e)) hy
  have h := C.product.1.injective (P.placed.emb.injective (ea.symm.trans (e.trans eb)))
  have d : direction z = direction y := congrArg Prod.snd (w.e.symm.injective (congrArg Prod.fst h))
  exact az.trans (by rw [d,show a = b from congrArg Prod.snd h]; exact by'.symm)


theorem test {d : ℕ} {s : Set (Euclidean d)} (g : s → ℂ) (x : s)
    (cg : ContinuousAt g x) (hx : ‖g x‖ < exp P.r) :
    ambient id s g x ↔ ambient id s (P.chart ∘ g) x := by
  by_cases l : ‖g x‖ < 1
  · have ev := cg.norm.eventually (gt_mem_nhds l)
    have e : (plane.toContinuousLinearEquiv ∘ g) =ᶠ[𝓝 x] (Subtype.val ∘ disk ∘ g) := by
      filter_upwards [ev] with y hy
      exact (diskVal hy).symm
    have b : (P.b ∘ disk ∘ g) =ᶠ[𝓝 x] (P.chart ∘ g) := by
      filter_upwards [ev] with y hy
      exact (ite_eq_left (show ‖g y‖ < 1 from hy)).symm
    exact (plotEquiv (f := g) plane.toContinuousLinearEquiv).symm.trans ((plotCongr e).trans
      ((P.plots _ d s (disk ∘ g) x rfl).trans (plotCongr b)))
  have pos := zero_lt_one.trans_le (le_of_not_gt l)
  have inr : log ‖g x‖ ∈ Slot P.r :=
    ⟨(neg_lt_zero.mpr P.pos).trans_le (log_nonneg (le_of_not_gt l)),(log_lt_iff_lt_exp pos).mpr hx⟩
  have ev : ∀ᶠ y in 𝓝 x, 0 < ‖g y‖ ∧ log ‖g y‖ ∈ Slot P.r :=
    (cg.norm.eventually (lt_mem_nhds pos)).and
      ((cg.norm.log pos.ne').eventually (isOpen_Ioo.eventually_mem inr))
  let t := fun y => (direction (g y),P.time (g y))
  have e : g =ᶠ[𝓝 x] (fun y => polarZ (t y).1 (t y).2.val) := by
    filter_upwards [ev] with y hy
    dsimp [t]
    rw [P.timeVal hy.2,polarDir hy.1]
  have b : P.chart ∘ g =ᶠ[𝓝 x] P.k ∘ t := by
    filter_upwards [ev] with y hy
    exact P.ann hy.1 hy.2
  exact (plotCongr e).trans ((polarPlot (fun y => (t y).1) (fun y => (t y).2.val)).trans
    ((P.seam _ d s t x rfl).trans (plotCongr b.symm)))

theorem smooth : ContDiffOn ℝ ∞ P.chart (ball 0 (exp P.r)) := by
  let e : ℂ ≃L[ℝ] Euclidean 2 := plane.toContinuousLinearEquiv.trans (EuclideanSpace.equiv _ _)
  intro z hz
  rw [mem_ball,dist_zero_right] at hz
  let x : (univ : Set (Euclidean 2)) := ⟨e z,mem_univ _⟩
  have h : ambient id univ (e.symm ∘ Subtype.val) x :=
    ⟨univ,isOpen_univ,mem_univ _,e.symm,e.symm.contDiff.contDiffOn,.rfl⟩
  obtain ⟨U,o,m,f,df,ef⟩ := (P.test _ x (plotContinuous h)
    (by change ‖e.symm (e z)‖ < _; rwa [e.symm_apply_apply])).mp h
  let k : ℂ → (univ : Set (Euclidean 2)) := fun y => ⟨e y,mem_univ _⟩
  have c : ContinuousAt k z := (e.continuous.subtype_mk _).continuousAt
  have a : f ∘ e =ᶠ[𝓝 z] P.chart := by
    filter_upwards [ef.comp_tendsto c] with y hy
    change f (e y) = P.chart (e.symm (e y)) at hy
    rwa [e.symm_apply_apply] at hy
  exact ((df.contDiffAt (o.mem_nhds m) |>.comp z e.contDiff.contDiffAt).congr_of_eventuallyEq
    a.symm).contDiffWithinAt

theorem fit (a : A.X) (ha : (w.e a).1 = i) (t : Ico (0:ℝ) C.width) (ht : t.val < P.r) :
    P.f (C.j (a,t)) = P.chart (polarZ (w.e a).2 t.val) := by
  rw [P.extEq _ t ht,show (i,(w.e a).2) = w.e a by rw [← ha],w.e.symm_apply_apply]

theorem localLift (a : A.X) (ha : (w.e a).1 = i) (t : Ico (0:ℝ) C.width)
    (ht : t.val < P.r) :
    ∃ g : W.X → ℂ, ContinuousAt g (C.j (a,t)) ∧
      g (C.j (a,t)) = polarZ (w.e a).2 t.val ∧ P.chart ∘ g =ᶠ[𝓝 (C.j (a,t))] P.f := by

  have : Nonempty (A.X × Ico (0:ℝ) C.width) := ⟨(a,t)⟩
  let v : (A.X × Ico (0:ℝ) C.width) → ℂ := fun p => polarZ (w.e p.1).2 p.2.val
  have cv : Continuous v := by unfold v polarZ; fun_prop
  let g := v ∘ Function.invFun C.j
  have eq : g ∘ C.j = v := funext fun p => congrArg v (Function.leftInverse_invFun C.product.1.injective p)
  refine ⟨g,?_,congrFun eq (a,t),?_⟩
  · unfold ContinuousAt
    rw [← C.product.1.map_nhds_eq,← show v (a,t) = g (C.j (a,t)) from (congrFun eq _).symm]
    rw [tendsto_map'_iff,eq]
    exact cv.continuousAt
  · rw [← C.product.1.map_nhds_eq]
    have ci : Continuous (fun p : (A.X × Ico (0:ℝ) C.width) => (w.e p.1).1) := by fun_prop
    have ct : Continuous (fun p : (A.X × Ico (0:ℝ) C.width) => p.2.val) := by fun_prop
    apply eventually_map.mpr
    filter_upwards [ci.continuousAt.eventually ((isOpen_discrete {i}).eventually_mem
      (show (w.e (a,t).1).1 ∈ {i} from ha)),ct.continuousAt.eventually (gt_mem_nhds ht)]
      with p hi hp
    change P.chart ((g ∘ C.j) p) = P.f (C.j p)
    rw [eq]
    exact (P.fit p.1 hi p.2 hp).symm

theorem mount : Mount F C w i P.f P.chart (exp P.r) where
  toPlaced := P.placed
  large := one_lt_exp_iff.mpr P.pos
  smooth := P.smooth
  one := P.injective
  detect g x c h := (P.test g x c h).mpr
  leaves := by
    intro x z hz h
    obtain ⟨t,ht,zt,eq⟩ := P.exterior (P.sep h) hz
    have e := P.placed.emb.injective (h.trans eq)
    have hi : (w.e (w.e.symm (i,direction z))).1 = i := by rw [w.e.apply_symm_apply]
    refine ⟨P.sep h,?_,?_⟩
    · intro nz
      have tt : t.val = 0 := by
        rw [← Real.exp_eq_one_iff]
        exact (polarNorm _ _).symm.trans ((congrArg norm zt).symm.trans nz)
      refine ⟨_,?_,hi⟩
      rw [e,show t = (⟨0,le_rfl,C.pos⟩ : Ico (0:ℝ) C.width) from Subtype.ext tt,C.base]
    · obtain ⟨g,c,v,b⟩ := P.localLift _ hi _ ht
      rw [w.e.apply_symm_apply] at v
      rw [e]
      exact ⟨g,c,v.trans zt.symm,b⟩
  fit := ⟨P.r,P.pos,P.fit⟩

end Patch

theorem puncture : Puncture.{u} := by
  intro W A n F C w i full hc
  have : CompactSpace W.X := by
    obtain ⟨D,_,rfl,_⟩ := hc
    exact D.cm
  obtain ⟨P⟩ := patchExists F C w i full hc
  exact P.mount.outside

end JointTopology.LowDimension.Neck


namespace JointTopology.LowDimension
universe u

theorem closedSurface : closedSurfaceType.{u} :=
  Neck.closedSurfaceOfPuncture SurfaceSum.decomposition Neck.puncture

end JointTopology.LowDimension
