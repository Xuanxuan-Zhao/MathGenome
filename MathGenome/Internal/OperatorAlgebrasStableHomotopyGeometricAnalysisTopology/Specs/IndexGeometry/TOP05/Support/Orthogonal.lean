import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Sequential
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomSpace
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Topology.TietzeExtension

noncomputable section
open JointGeometry.Spectra.Specs CategoryTheory
open scoped OnePoint unitInterval RealInnerProductSpace
namespace IndexGeometry.TOP05.OrthogonalSpec
universe u
abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Total space of the complement over the Stiefel space, with the
subspace topology of pointwise convergence and vector convergence. -/
structure Total (m n : ℕ) where
  emb : V m →ₗᵢ[ℝ] V n
  vec : V n
  perp : ∀ x, ⟪vec, emb x⟫ = 0

variable {a b c d : ℕ}
instance : TopologicalSpace (Total a b) :=
  TopologicalSpace.induced (fun p => ((p.emb : V a → V b), p.vec)) inferInstance

/-- Compact-base Thom model, also for empty Stiefel space or rank zero. -/
abbrev J (m n : ℕ) := OnePoint (Total m n)

def unit (n : ℕ) : J n n :=
  OnePoint.some ⟨LinearIsometry.id, 0, by simp⟩

def compose : J b c → J a b → J a c
  | .some p, .some q => OnePoint.some
    ⟨p.emb.comp q.emb, p.vec + p.emb q.vec, fun x => by
      change ⟪p.vec + p.emb q.vec, p.emb (q.emb x)⟫ = 0
      rw [inner_add_left, p.perp, p.emb.inner_map_map, q.perp, add_zero]⟩
  | _, _ => ∞

def split (m n : ℕ) : V (m+n) ≃ₗᵢ[ℝ] WithLp 2 (V m × V n) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finSumFinEquiv.symm).trans
    (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ => ℝ))

def block (f : V a →ₗᵢ[ℝ] V b) (g : V c →ₗᵢ[ℝ] V d) :
    WithLp 2 (V a × V c) →ₗᵢ[ℝ] WithLp 2 (V b × V d) :=
  LinearMap.isometryOfInner
    { toFun := fun x => WithLp.toLp 2 (f x.ofLp.1, g x.ofLp.2)
      map_add' := by intros; simp; rfl
      map_smul' := by intros; simp; rfl } (by
        intros; simp [WithLp.prod_inner_apply])

def directSum : J a b → J c d → J (a+c) (b+d)
  | .some p, .some q => OnePoint.some
    ⟨(split b d).symm.toLinearIsometry.comp
      ((block p.emb q.emb).comp (split a c).toLinearIsometry),
     (split b d).symm (WithLp.toLp 2 (p.vec, q.vec)), fun x => by
       change ⟪(split b d).symm _, (split b d).symm _⟫ = _
       rw [LinearIsometryEquiv.inner_map_map, WithLp.prod_inner_apply]
       exact (congrArg₂ (· + ·) (p.perp ((split a c x).ofLp.1))
         (q.perp ((split a c x).ofLp.2))).trans (add_zero _)⟩
  | _, _ => ∞

def inclusion (n : ℕ) : V n →ₗᵢ[ℝ] V (n+1) :=
  LinearMap.isometryOfInner
    { toFun := fun x => WithLp.toLp 2 (Fin.cons (0 : ℝ) x.ofLp)
      map_add' := by
        intro x y
        ext i
        cases i using Fin.cases <;> simp
      map_smul' := by
        intro r x
        ext i
        cases i using Fin.cases <;> simp } (by
          intro x y
          simp [PiLp.inner_apply, Fin.sum_univ_succ])

def standard (n : ℕ) (r : ℝ) : Total n (n+1) :=
  ⟨inclusion n, EuclideanSpace.single 0 r, fun x => by
    simp [inclusion, LinearMap.isometryOfInner, EuclideanSpace.single,
      PiLp.inner_apply]⟩

def circle (n : ℕ) (t : I) : J n (n+1) :=
  if h : 2 * t.val - 1 ∈ Set.Ioo (-1 : ℝ) 1 then
    OnePoint.some (standard n ((orderIsoIooNegOneOne ℝ).symm ⟨_,h⟩))
  else ∞

theorem continuous_standard (n : ℕ) : Continuous (standard n) := by
  apply continuous_induced_rng.mpr
  refine continuous_const.prodMk ?_
  refine (PiLp.continuous_toLp 2 (fun _ : Fin (n+1) => ℝ)).comp (f := fun r : ℝ => (standard n r).vec.ofLp) ?_
  apply continuous_pi
  intro i
  by_cases h : i = 0 <;> simp [standard, EuclideanSpace.single, h] <;> fun_prop

theorem continuous_circle (n : ℕ) : Continuous (circle n) := by
  let e := (orderIsoIooNegOneOne ℝ).toHomeomorph
  let v : I → ℝ := fun t => 2 * t.val - 1
  have hv : Continuous v := by unfold v; fun_prop
  let f : ℝ → J n (n+1) := fun r =>
    if h : r ∈ Set.Ioo (-1 : ℝ) 1 then OnePoint.some (standard n (e.symm ⟨r,h⟩)) else ∞
  suffices Continuous f from this.comp hv
  have hf (x : ℝ) : f (e x) = OnePoint.some (standard n x) := by
    dsimp only [f]; rw [dite_eq_left (e x).property]; simp
  refine continuous_def.mpr fun s hs => ?_
  let A := (fun x => OnePoint.some (standard n x)) ⁻¹' s
  have ha : IsOpen A := hs.2.preimage (continuous_standard n)
  let g : ℝ → ℝ := fun x => e x
  have hg : Continuous g := continuous_subtype_val.comp e.continuous
  by_cases h : ∞ ∈ s
  · have hc : IsCompact Aᶜ := by
      let pr : Total n (n+1) → ℝ := fun p => p.vec 0
      have hp : Continuous pr :=
        (PiLp.continuous_apply 2 (fun _ : Fin (n+1) => ℝ) 0).comp
          (continuous_induced_dom (f := fun p : Total n (n+1) => ((p.emb : V n → V (n+1)), p.vec))).snd
      apply ((hs.1 h).image hp).of_isClosed_subset ha.isClosed_compl
      intro r hr
      exact ⟨standard n r, hr, by simp [pr, standard, EuclideanSpace.single]⟩
    have he : (f ⁻¹' s)ᶜ = g '' Aᶜ := by
      ext r
      constructor
      · intro hr
        change f r ∉ s at hr
        by_cases hr' : r ∈ Set.Ioo (-1 : ℝ) 1
        · exact ⟨e.symm ⟨r,hr'⟩, by unfold f at hr; rw [dite_eq_left hr'] at hr; exact hr,
            by simp [g]⟩
        · unfold f at hr; rw [dite_eq_right hr'] at hr; contradiction
      · rintro ⟨x,hx,rfl⟩
        change f (e x) ∉ s
        rw [hf]
        exact hx
    exact isClosed_compl_iff.mp (he.symm ▸ (hc.image hg).isClosed)
  · have he : f ⁻¹' s = g '' A := by
      ext r
      constructor
      · intro hr
        change f r ∈ s at hr
        by_cases hr' : r ∈ Set.Ioo (-1 : ℝ) 1
        · exact ⟨e.symm ⟨r,hr'⟩, by unfold f at hr; rw [dite_eq_left hr'] at hr; exact hr,
            by simp [g]⟩
        · unfold f at hr; rw [dite_eq_right hr'] at hr; contradiction
      · rintro ⟨x,hx,rfl⟩
        change f (e x) ∈ s
        rw [hf]
        exact hx
    rw [he]
    exact (isOpen_Ioo.isOpenEmbedding_subtypeVal.isOpenMap).comp e.isOpenMap A ha

/-- Separate the formulas for diagrams from the enriched functor laws. -/
structure Diagram where
  level : ℕ → BasedSpace.{u}
  act : ∀ {m n}, J m n → level m → level n

structure IsSpectrum (X : Diagram.{u}) : Prop where
  convenient : ∀ n, IsCGWH (X.level n)
  continuous : ∀ m n, Continuous (fun p : J m n × X.level m => X.act p.1 p.2)
  infinity : ∀ m n (x : X.level m), X.act (∞ : J m n) x = (X.level n).point
  based : ∀ {m n} (j : J m n), X.act j (X.level m).point = (X.level n).point
  identity : ∀ n (x : X.level n), X.act (unit n) x = x
  composition : ∀ {l m n} (j : J m n) (i : J l m) (x : X.level l),
    X.act (compose j i) x = X.act j (X.act i x)

abbrev OrthogonalSpectrum := {X : Diagram.{u} // IsSpectrum X}

@[ext] structure Map (X Y : OrthogonalSpectrum.{u}) where
  level : ∀ n, BasedMap (X.val.level n) (Y.val.level n)
  natural : ∀ {m n} (j : J m n) (x : X.val.level m),
    level n (X.val.act j x) = Y.val.act j (level m x)

instance : Category OrthogonalSpectrum.{u} where
  Hom := Map
  id X := ⟨fun n => BasedMap.id _, fun _ _ => rfl⟩
  comp f g := ⟨fun n => (g.level n).comp (f.level n), by
    intro m n j x
    change g.level n (f.level n _) = _
    rw [f.natural, g.natural]; rfl⟩

def restrict (X : OrthogonalSpectrum.{u}) : Sequential.SequentialSpectrum.{u} where
  obj := {
    stage := X.val.level
    structureMap := fun n => suspDesc
      ⟨fun p => X.val.act (circle n p.1) p.2, (X.property.continuous n (n+1)).comp
        (((continuous_circle n).comp continuous_fst).prodMk continuous_snd)⟩ (by
          rintro ⟨t,x⟩ (ht|ht|hx)
          · change t = 0 at ht
            subst t
            have h : circle n 0 = ∞ := by simp [circle]
            exact (congrArg (fun j => X.val.act j x) h).trans (X.property.infinity n (n+1) x)
          · change t = 1 at ht
            subst t
            have h : circle n 1 = ∞ := by norm_num [circle]
            exact (congrArg (fun j => X.val.act j x) h).trans (X.property.infinity n (n+1) x)
          · change x = _ at hx
            subst x
            exact X.property.based _) }
  property := X.property.convenient

def restriction : OrthogonalSpectrum.{u} ⥤ Sequential.SequentialSpectrum.{u} where
  obj := restrict
  map f := ObjectProperty.homMk { level := f.level, commute := fun n t x => f.natural (circle n t) x }
  map_id _ := rfl
  map_comp _ _ := rfl

def homSpace (m n : ℕ) : BasedSpace.{u} := based (ULift.{u} (J m n)) ⟨∞⟩

def free (m : ℕ) (K : Spaces.Objects.{u}) : Diagram.{u} where
  level n := smash (homSpace m n) K.val
  act {i j} f := Quot.lift
    (fun p : ULift.{u} (J m i) × K.val =>
      (Quot.mk _ (ULift.up (compose f p.1.down), p.2) : smash (homSpace m j) K.val))
    (by
      have aux (p : ULift.{u} (J m i) × K.val) (h : p.1 = ⟨∞⟩ ∨ p.2 = K.val.point) :
          ULift.up.{u} (compose f p.1.down) = ⟨∞⟩ ∨ p.2 = K.val.point := by
        rcases h with h|h
        · left; rw [h]; cases f <;> rfl
        · exact .inr h
      exact fun x y h => Quot.sound ⟨aux x h.1, aux y h.2⟩)

abbrev Seq := Sequential.SequentialSpectrum.{u}

/-- Before imposing the smash, wedge and balancing relations. The J factor
is compact Hausdorff so the ordinary product with each level suffices. -/
abbrev Terms (E : Seq.{u}) (n : ℕ) := Σ m, J m n × E.obj.stage m

def degenerate (E : Seq.{u}) (n : ℕ) (p : Terms E n) : Prop :=
  p.2.1 = ∞ ∨ p.2.2 = (E.obj.stage p.1).point

/-- The sequential category is generated by its successive circles.
Balancing a string of circle parameters amounts to balancing one at a time. -/
inductive Balance (E : Seq.{u}) (n : ℕ) : Terms E n → Terms E n → Prop
  | collapse (p q) : degenerate E n p → degenerate E n q → Balance E n p q
  | step (m : ℕ) (j : J (m+1) n) (t : I) (x : E.obj.stage m) :
      Balance E n ⟨m, compose j (circle m t), x⟩
        ⟨m+1, j, E.obj.structureMap m (suspMk _ t x)⟩

def coend (E : Seq.{u}) (n : ℕ) : BasedSpace.{u} :=
  based (Quot (Balance E n)) (Quot.mk _ ⟨0, ∞, (E.obj.stage 0).point⟩)

def inject (E : Seq.{u}) (n : ℕ) (p : Terms E n) : weakHausdorffReflection (coend E n) :=
  Quotient.mk _ (Quot.mk (Balance E n) p)

def post (E : Seq.{u}) (f : J a b) (p : Terms E a) : Terms E b :=
  ⟨p.1, compose f p.2.1, p.2.2⟩

open Topology
def coords (p : Total a b) : (V a → V b) × V b := (p.emb, p.vec)

theorem closed_coords : IsClosedEmbedding (@coords a b) := by
  refine ⟨⟨⟨rfl⟩, ?_⟩, ?_⟩
  · rintro ⟨f,x,h⟩ ⟨g,y,k⟩ e
    have ef : f = g := by
      apply LinearIsometry.ext; intro z
      exact congrFun (congrArg Prod.fst e) z
    have ex : x = y := congrArg Prod.snd e
    subst g y; rfl
  · have eq : Set.range (@coords a b) =
        {p : (V a → V b) × V b |
          (∀ x y, p.1 (x+y) = p.1 x + p.1 y) ∧
          (∀ (r : ℝ) x, p.1 (r • x) = r • p.1 x) ∧
          (∀ x, ‖p.1 x‖ = ‖x‖) ∧ ∀ x, ⟪p.2, p.1 x⟫ = 0} := by
      ext p
      constructor
      · rintro ⟨q,rfl⟩
        exact ⟨map_add q.emb, map_smul q.emb, q.emb.norm_map, q.perp⟩
      · rintro ⟨ha,hs,hn,hp⟩
        exact ⟨⟨⟨⟨⟨p.1,ha⟩,hs⟩,hn⟩,p.2,hp⟩, rfl⟩
    rw [eq]
    simp only [Set.ofPred_and, Set.ofPred_forall]
    repeat' first | apply IsClosed.inter | (apply isClosed_iInter; intro i)
    all_goals apply isClosed_eq <;> fun_prop

instance : T2Space (Total a b) := closed_coords.isEmbedding.t2Space

theorem compact_disk (R : ℝ) : IsCompact {p : Total a b | ‖p.vec‖ ≤ R} := by
  have hc := closed_coords (a := a) (b := b)
  have hk := hc.isCompact_preimage
    ((isCompact_pi_infinite (fun x : V a => isCompact_closedBall (0 : V b) ‖x‖)).prod
      (isCompact_closedBall (0 : V b) R))
  simpa [Set.ext_iff, Set.preimage, coords, Metric.mem_closedBall] using hk

theorem continuous_left (f : J b c) : Continuous (compose (a := a) f) := by
  cases f using OnePoint.rec with
  | infty =>
    have e : compose (a := a) (∞ : J b c) = fun _ => ∞ := by
      funext x; cases x <;> rfl
    rw [e]; exact continuous_const
  | coe p =>
    let F : Total a b → Total a c := fun q =>
      ⟨p.emb.comp q.emb, p.vec + p.emb q.vec, fun x => by
        change ⟪p.vec + p.emb q.vec, p.emb (q.emb x)⟫ = 0
        rw [inner_add_left, p.perp, p.emb.inner_map_map, q.perp, add_zero]⟩
    have e : compose (a := a) (OnePoint.some p) = OnePoint.map F := by
      funext x; cases x <;> rfl
    rw [e]
    have hq := (closed_coords (a := a) (b := b)).continuous
    have hF : Continuous F := by
      apply continuous_induced_rng.mpr
      exact (continuous_pi fun x => p.emb.continuous.comp
        ((continuous_apply x).comp hq.fst)).prodMk
          (continuous_const.add (p.emb.continuous.comp hq.snd))
    refine continuous_def.mpr fun s hs => ⟨fun h => ?_, hs.2.preimage hF⟩
    obtain ⟨R,hR⟩ := (hs.1 h).exists_bound_of_continuousOn
      (closed_coords (a := a) (b := c)).continuous.snd.continuousOn
    apply (compact_disk (R + ‖p.vec‖)).of_isClosed_subset (hs.2.preimage hF).isClosed_compl
    intro q hq'
    have hh : ‖p.vec + p.emb q.vec‖ ≤ R := hR (F q) hq'
    change ‖q.vec‖ ≤ _
    have bound := norm_sub_le (p.vec + p.emb q.vec) p.vec
    rw [add_sub_cancel_left, p.emb.norm_map] at bound
    exact bound.trans (add_le_add_left hh _)

theorem compose_assoc (f : J c d) (g : J b c) (h : J a b) :
    compose f (compose g h) = compose (compose f g) h := by
  cases f using OnePoint.rec <;> cases g using OnePoint.rec <;>
    cases h using OnePoint.rec <;> try rfl
  rename_i p q r
  apply congrArg OnePoint.some
  apply closed_coords.injective
  apply Prod.ext
  · rfl
  · change p.vec + p.emb (q.vec + q.emb r.vec) =
      p.vec + p.emb q.vec + p.emb (q.emb r.vec)
    rw [map_add, add_assoc]

theorem post_degenerate (E : Seq.{u}) (f : J a b) (p : Terms E a)
    (h : degenerate E a p) : degenerate E b (post E f p) := by
  rcases h with h|h
  · left; change compose f p.2.1 = ∞
    rw [h]; cases f <;> rfl
  · exact .inr h

def coendMap (E : Seq.{u}) (f : J a b) : BasedMap (coend E a) (coend E b) where
  hom := ⟨Quot.lift (fun p => Quot.mk (Balance E b) (post E f p)) (by
    intro p q h
    cases h with
    | collapse p q hp hq => exact Quot.sound (.collapse _ _ (post_degenerate E f p hp)
        (post_degenerate E f q hq))
    | step m j t x =>
      dsimp only [post]
      rw [compose_assoc]
      exact Quot.sound (.step m (compose f j) t x)), by
        apply continuous_quot_lift
        apply continuous_quot_mk.comp
        apply continuous_sigma
        intro m
        exact continuous_sigmaMk.comp
          (((continuous_left f).comp continuous_fst).prodMk continuous_snd)⟩
  point_eq := Quot.sound (Balance.collapse _ _ (.inr rfl) (.inr rfl))

instance : WeaklyLocallyCompactSpace (Total a b) where
  exists_compact_mem_nhds p := by
    refine ⟨_, compact_disk (‖p.vec‖ + 1), ?_⟩
    exact Filter.mem_of_superset
      ((closed_coords (a := a) (b := b)).continuous.snd.norm.continuousAt
        (gt_mem_nhds (show ‖p.vec‖ < ‖p.vec‖ + 1 by simp))) (fun q h => (show ‖q.vec‖ < ‖p.vec‖ + 1 from h).le)

open private compactlyGenerated_prod_compact compactlyGenerated_quot reflectionMap from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra

theorem coendCG (E : Seq.{u}) (n : ℕ) :
    UCompactlyGeneratedSpace.{u} (coend E n) := by
  have h : ∀ m, UCompactlyGeneratedSpace.{u} (J m n × E.obj.stage m) := by
    intro m
    let A := E.obj.stage m
    let K := ULift.{u} (J m n)
    have : UCompactlyGeneratedSpace.{u} A := (E.property m).1
    have : UCompactlyGeneratedSpace.{u} (A × K) := compactlyGenerated_prod_compact K
    let e : A × K ≃ₜ J m n × A := (Homeomorph.prodCongr (Homeomorph.refl A)
      Homeomorph.ulift).trans (Homeomorph.prodComm A _)
    exact uCompactlyGeneratedSpace_of_coinduced e.continuous e.isQuotientMap.eq_coinduced
  have : UCompactlyGeneratedSpace.{u} (Terms E n) := inferInstance
  exact compactlyGenerated_quot (Balance E n)

def reflectMap {X Y : BasedSpace.{u}} (hY : UCompactlyGeneratedSpace.{u} Y)
    (f : BasedMap X Y) : BasedMap (weakHausdorffReflection X) (weakHausdorffReflection Y) :=
  reflectionDesc (weakHausdorffReflection_isCGWH hY).2 ((reflectionMap Y).comp f)

def prolongation (E : Seq.{u}) : Diagram.{u} where
  level n := weakHausdorffReflection (coend E n)
  act {_ j} f := (reflectMap (coendCG E j) (coendMap E f)).hom

def prolongMap {E F : Seq.{u}} (f : E ⟶ F) (n : ℕ) :
    BasedMap ((prolongation E).level n) ((prolongation F).level n) := by
  let g : Terms E n → Terms F n := fun p => ⟨p.1, p.2.1, f.hom.level p.1 p.2.2⟩
  have hd (p : Terms E n) (h : degenerate E n p) : degenerate F n (g p) :=
    h.imp_right fun e => (congrArg (f.hom.level p.1) e).trans (f.hom.level p.1).point_eq
  apply reflectMap (coendCG F n)
  refine ⟨⟨Quot.lift (fun p => Quot.mk (Balance F n) (g p)) ?_, ?_⟩, ?_⟩
  · intro p q h
    cases h with
    | collapse p q hp hq => exact Quot.sound (.collapse _ _ (hd p hp) (hd q hq))
    | step m j t x =>
      dsimp only [g]
      rw [f.hom.commute]
      exact Quot.sound (.step m j t _)
  · apply continuous_quot_lift
    apply continuous_quot_mk.comp
    apply continuous_sigma
    intro m
    exact continuous_sigmaMk.comp
      (continuous_fst.prodMk ((f.hom.level m).hom.continuous.comp continuous_snd))
  · exact Quot.sound (Balance.collapse _ _ (hd _ (.inr rfl)) (.inr rfl))

def freeMap (m : ℕ) {K L : Spaces.Objects.{u}} (f : BasedMap K.val L.val) (n : ℕ) :
    (free m K).level n → (free m L).level n :=
  Quot.lift (fun p : ULift.{u} (J m n) × K.val =>
    (Quot.mk _ (p.1, f p.2) : smash (homSpace m n) L.val)) (by
      have aux (p : ULift.{u} (J m n) × K.val) (h : p.1 = ⟨∞⟩ ∨ p.2 = K.val.point) :
          p.1 = ⟨∞⟩ ∨ f p.2 = L.val.point :=
        h.imp_right fun e => (congrArg f e).trans f.point_eq
      exact fun x y h => Quot.sound ⟨aux x h.1, aux y h.2⟩)
def VType := BundleSpec.signature (@V)
def TotalType := BundleSpec.signature (@Total)
def TotalValue := @Total
def JType := BundleSpec.signature (@J)
def unitType := BundleSpec.signature (@unit)
def composeType := BundleSpec.signature (@compose)
def splitType := BundleSpec.signature (@split)
def blockType := BundleSpec.signature (@block)
def directSumType := BundleSpec.signature (@directSum)
def inclusionType := BundleSpec.signature (@inclusion)
def standardType := BundleSpec.signature (@standard)
def circleType := BundleSpec.signature (@circle)
def DiagramType := BundleSpec.signature (@Diagram)
def DiagramValue := @Diagram
def IsSpectrumType := BundleSpec.signature (@IsSpectrum)
def IsSpectrumValue := @IsSpectrum
def OrthogonalSpectrumType := BundleSpec.signature (@OrthogonalSpectrum)
def MapType := BundleSpec.signature (@Map)
def MapValue := @Map
def restrictType := BundleSpec.signature (@restrict)
def restrictionType := BundleSpec.signature (@restriction)
def homSpaceType := BundleSpec.signature (@homSpace)
def freeType := BundleSpec.signature (@free)
def TermsType := BundleSpec.signature (@Terms)
def BalanceType := BundleSpec.signature (@Balance)
def BalanceValue := @Balance
def coendType := BundleSpec.signature (@coend)
def injectType := BundleSpec.signature (@inject)
def coendMapType := BundleSpec.signature (@coendMap)
def prolongationType := BundleSpec.signature (@prolongation)
def prolongMapType := BundleSpec.signature (@prolongMap)
def freeMapType := BundleSpec.signature (@freeMap)
end IndexGeometry.TOP05.OrthogonalSpec
