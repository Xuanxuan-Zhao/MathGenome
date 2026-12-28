import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BProjectiveLiftEuler
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BEuler

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1400000
open CategoryTheory P202Specs.RelativeSingularChains P202Specs.SingularChains
open Top03Specs.LocalSingular (vertex)
namespace JointTopology.ProjectiveLiftEuler
open BOrientationSpec BundleOrientationSpec ThomSpec ThomClassSpec LocalSystems EulerSpec
  LinearSignSpec
universe w
attribute [-instance] AddCommGroup.toIntModule

variable {A : Type} [TopologicalSpace A] (V : VBundle ℝ A) (O : Orientation V)

def down (A : Type) [TopologicalSpace A] : C(ULift.{w} A,A) :=
  ⟨ULift.down, continuous_uliftDown⟩

abbrev lifted := V.pullback (down.{w} A)
abbrev sys := FundamentalGroupoid.map (down.{w} A) ⋙ O.system

def chart (i : Chart V) : Chart (lifted.{w} V) :=
  have := i.property
  ⟨i.val.pullback (down A), Bundle.Trivialization.pullback_linear ℝ i.val (down A)⟩

lemma frame_eq (i : Chart V) (x : ULift.{w} A) (h : x.down ∈ i.val.baseSet) :
    frame (lifted V) (chart V i) x h = frame V i x.down h := by
  suffices (frame (lifted V) (chart V i) x h).symm = (frame V i x.down h).symm from
    congrArg ContinuousLinearEquiv.symm this
  apply ContinuousLinearEquiv.ext
  funext z
  rfl

/-- Compare parallel transport first along paths contained in a lifted chart. -/
lemma parallel (D : Orientation (lifted.{w} V)) :
    ∀ (x y : FundamentalGroupoid (ULift.{w} A)) (p : x ⟶ y),
      D.system.map p ≫ ((D.fiber y.as).symm.trans (O.fiber y.as.down)).toModuleIso.hom =
      ((D.fiber x.as).symm.trans (O.fiber x.as.down)).toModuleIso.hom ≫ (sys V O).map p := by
  apply BundleOrientation.on_paths
  · intro x
    rw [D.system.map_id, (sys V O).map_id]
    rfl
  · intro x y z p q hp hq
    rw [D.system.map_comp, Functor.map_comp, Category.assoc, hq, ← Category.assoc, hp,
      Category.assoc]
  intro t
  let i := BOrientation.center V t.down
  refine ⟨ULift.down ⁻¹' i.val.baseSet,i.val.open_baseSet.preimage continuous_uliftDown,
    BOrientation.mem V _,?_⟩
  intro x y p hp
  have hx : x.down ∈ i.val.baseSet := by
    simpa using (show (p 0).down ∈ i.val.baseSet from hp 0)
  have hy : y.down ∈ i.val.baseSet := by
    simpa using (show (p 1).down ∈ i.val.baseSet from hp 1)
  let a := BOrientation.gen V (frame V i x.down hx)
  let b := BOrientation.gen V (frame V i y.down hy)
  have ha := BOrientation.oriented V (frame V i x.down hx)
  have hb := BOrientation.oriented V (frame V i y.down hy)
  have hD := D.chart (chart V i) p hx hy hp a b
    (by rw [frame_eq]; exact ha) (by rw [frame_eq]; exact hb)
  have hO := O.chart i (p.map (down A).continuous) hx hy hp a b ha hb
  apply ModuleCat.hom_ext
  apply BundleOrientation.ext_gen (BundleOrientation.send_gen (D.fiber x)
    (((BOrientation.fiber V x.down).1 (frame V i x.down hx)).choose_spec.1.2))
  change O.fiber y.down ((D.fiber y).symm
    (D.system.map (FundamentalGroupoid.fromPath (.mk p)) (D.fiber x a))) =
    O.system.map (FundamentalGroupoid.fromPath (.mk (p.map (down A).continuous)))
      (O.fiber x.down ((D.fiber x).symm (D.fiber x a)))
  rw [hD,LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]
  exact hO.symm

def orient : Orientation (lifted.{w} V) where
  system := sys V O
  fiber x := O.fiber x.down
  chart := by
    intro i x y p hx hy hp a b ha hb
    let D := BundleOrientation.canonical (lifted V)
    have hD := D.chart i p hx hy hp a b ha hb
    have h := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
      (parallel V O D ⟨x⟩ ⟨y⟩ (FundamentalGroupoid.fromPath (.mk p)))) (D.fiber x a)
    change O.fiber y.down ((D.fiber y).symm
      (D.system.map (FundamentalGroupoid.fromPath (.mk p)) (D.fiber x a))) =
      (sys V O).map (FundamentalGroupoid.fromPath (.mk p))
        (O.fiber x.down ((D.fiber x).symm (D.fiber x a))) at h
    rw [hD,LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply] at h
    exact h.symm

def upBase : C(A, ULift.{w} A) := ⟨ULift.up,continuous_uliftUp⟩

def upTotal : C(V.Total, (lifted.{w} V).Total) where
  toFun z := ⟨ULift.up z.1,z.2⟩
  continuous_toFun := by
    apply (inducing_pullbackTotalSpaceEmbedding V.F V.E (down.{w} A)).continuous_iff.mpr
    exact (continuous_uliftUp.comp (FiberBundle.continuous_proj V.F V.E)).prodMk continuous_id

def pushSimplex {X : TopCat.{0}} {Y : TopCat.{w}} (f : C(X,Y)) {n : ℕ}
    (s : Simplex X n) : Simplex Y n :=
  (simplexEquiv Y n).symm (f.comp (simplexEquiv X n s))

abbrev bs (n : ℕ) (s : Simplex (base A).space n) :
    Simplex (base (ULift.{w} A)).space n := pushSimplex upBase s

abbrev ts (n : ℕ) (s : Simplex (punctured V).space n) :
    Simplex (punctured (lifted.{w} V)).space n := pushSimplex (upTotal V) s

def pullB (n : ℕ) : RelativeCochain (base (ULift.{w} A)) (sys V O) n →ₗ[ℤ]
    RelativeCochain (base A) O.system n where
  toFun a := ⟨fun s => a.val (bs n s), fun _ hs =>
    (hs (Top03Specs.LocalSingular.initial _)).elim⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def pullT (n : ℕ) : RelativeCochain (punctured (lifted.{w} V))
    (coeff (lifted V) (orient V O)) n →ₗ[ℤ] RelativeCochain (punctured V) (coeff V O) n where
  toFun a := ⟨fun s => a.val (ts V n s), fun _ hs => a.property _ hs⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma commB (n : ℕ) (a : RelativeCochain (base (ULift.{w} A)) (sys V O) n) :
    relativeCoboundary _ _ n (pullB V O n a) = pullB V O (n+1) (relativeCoboundary _ _ n a) := by
  apply Subtype.ext
  funext s
  change coboundary O.system n _ s = coboundary (sys V O) n a.val (bs _ s)
  unfold coboundary
  rw [LinearMap.pi_apply,LinearMap.pi_apply,LinearMap.sum_apply,LinearMap.sum_apply]
  rfl

lemma commT (n : ℕ) (a : RelativeCochain (punctured (lifted.{w} V))
    (coeff (lifted V) (orient V O)) n) :
    relativeCoboundary _ _ n (pullT V O n a) = pullT V O (n+1) (relativeCoboundary _ _ n a) := by
  apply Subtype.ext
  funext s
  change coboundary (coeff V O) n _ s =
    coboundary (coeff (lifted V) (orient V O)) n a.val (ts V _ s)
  unfold coboundary
  rw [LinearMap.pi_apply,LinearMap.pi_apply,LinearMap.sum_apply,LinearMap.sum_apply]
  rfl

def cycleB {n : ℕ} (a : cycles ℤ (base (ULift.{w} A)) (sys V O) n) :
    cycles ℤ (base A) O.system n :=
  ⟨pullB V O n a.val, LinearMap.mem_ker.mpr (by
    rw [commB, LinearMap.mem_ker.mp a.property, map_zero])⟩

def cycleT {n : ℕ} (a : cycles ℤ (punctured (lifted.{w} V))
    (coeff (lifted V) (orient V O)) n) : cycles ℤ (punctured V) (coeff V O) n :=
  ⟨pullT V O n a.val, LinearMap.mem_ker.mpr (by
    rw [commT, LinearMap.mem_ker.mp a.property, map_zero])⟩

lemma congrB {n : ℕ} (a b : cycles ℤ (base (ULift.{w} A)) (sys V O) n)
    (h : (Submodule.Quotient.mk a : localH ℤ (base (ULift.{w} A)) (sys V O) n) = Submodule.Quotient.mk b) :
    (Submodule.Quotient.mk (cycleB V O a) : localH ℤ (base A) O.system n) =
      Submodule.Quotient.mk (cycleB V O b) := by
  apply (Submodule.Quotient.eq _).mpr
  have hab := (Submodule.Quotient.eq _).mp h
  change a.val - b.val ∈ boundaries ℤ (base (ULift A)) (sys V O) n at hab
  change pullB V O n a.val - pullB V O n b.val ∈ boundaries ℤ (base A) O.system n
  rw [← map_sub]
  cases n with
  | zero =>
    change a.val - b.val = 0 at hab
    rw [hab,map_zero]
    exact Submodule.zero_mem _
  | succ k =>
    obtain ⟨c,hc⟩ := hab
    exact ⟨pullB V O k c,(commB V O k c).trans (congrArg (pullB V O (k+1)) hc)⟩

section Fibers
open P202Specs.LocalOrientation ThomClass
open BundleOrientation (raiseD raiseSub raise_project project coords_project)

variable {Y : Type w} [TopologicalSpace Y] (W : VBundle ℝ Y) (y : Y)
abbrev smallPair := localPair (W.E y) 0

def raiseChain (n : ℕ) : chainAt (smallPair W y) n ≃ₗ[ℤ] chainAt (fiberPair W y) n :=
  raiseD (P := smallPair W y) (Q := fiberPair W y) Homeomorph.ulift.symm
    (raiseSub W y) (fun _ => rfl) n

lemma raise_single (n : ℕ) (s : Simplex (smallPair W y).space n) :
    raiseChain W y n (project (smallPair W y) (Finsupp.single s 1)) =
    project (fiberPair W y) (Finsupp.single (raiseSimplex W y n s) 1) := by
  unfold raiseChain
  rw [raise_project,BundleOrientation.single]
  rfl

lemma raise_cycle (z : kerAt (smallPair W y) W.rank) :
    ∃ b : kerAt (fiberPair W y) W.rank, b.val = raiseChain W y W.rank z.val ∧
      canonicalLift W y (cycleValue _ _ z) = cycleValue _ _ b := by
  obtain ⟨a,ha⟩ := Submodule.Quotient.mk_surjective _ (coords (smallPair W y) W.rank z.val)
  have h : LiftCompatible W y (canonicalLift W y) := (BundleOrientation.bridge W y).1.choose_spec
  obtain ⟨b,hb,he⟩ := h z a ha.symm
  refine ⟨b,(coords _ _).injective ?_,he⟩
  rw [hb]
  simp only [raiseChain,raiseD,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply,
    show coords (localPair (W.E y) 0) W.rank z.val = _ from ha.symm]
  rfl

lemma lower_cycle (n : ℕ) (b : kerAt (fiberPair W y) (n+1)) :
    ∃ z : kerAt (smallPair W y) (n+1), raiseChain W y (n+1) z.val = b.val := by
  obtain ⟨a,ha⟩ := (raiseChain W y (n+1)).surjective b.val
  refine ⟨⟨a,LinearMap.mem_ker.mpr ?_⟩,ha⟩
  have h := LinearMap.mem_ker.mp b.property
  let P := smallPair W y
  let Q := fiberPair W y
  let k := (ComplexShape.down ℤ).next ((n+1 : ℕ) : ℤ)
  have hk : k = n := (ComplexShape.down ℤ).next_eq' (by simp)
  change (ordinary ℤ ℤ Q).d (n+1 : ℕ) k b.val = 0 at h
  change (ordinary ℤ ℤ P).d (n+1 : ℕ) k a = 0
  rw [hk,← ha] at h
  rw [hk]
  apply (raiseChain W y n).injective
  rw [map_zero]
  exact (BundleOrientation.raise_bd (P := P) (Q := Q) Homeomorph.ulift.symm
    (raiseSub W y) (fun _ => rfl) n a).trans h

lemma lower_positive (n : ℕ) (hn : 0 < n) (b : kerAt (fiberPair W y) n) :
    ∃ z : kerAt (smallPair W y) n, raiseChain W y n z.val = b.val := by
  cases n with
  | zero => omega
  | succ n => exact lower_cycle W y n b

lemma evalSingle (n : ℕ) (B : Type*) [TopologicalSpace B] (U : VBundle ℝ B) (P : Orientation U) (y : B)
      (b : relC U P n) (t : Simplex (smallPair U y).space n) :
      functional _ _ _ (readFiber U P y n b) (raiseChain U y n
        (project (smallPair U y) (Finsupp.single t 1))) =
        (readFiber U P y n b).val (raiseSimplex U y n t) := by
    rw [raise_single,functional_single]

/-- The two relative functionals agree on all chains of the actual fiber. -/
lemma eval_agrees (x : A) (n : ℕ) (a : relC (lifted.{w} V) (orient V O) n)
    (z : chainAt (smallPair V x) n) :
    functional _ _ _ (readFiber V O x n (pullT V O n a)) (raiseChain V x n z) =
      functional _ _ _ (readFiber (lifted V) (orient V O) (ULift.up x) n a)
        (raiseChain (lifted V) (ULift.up x) n z) := by
  let f := (functional _ _ _ (readFiber V O x n (pullT V O n a))).comp
    (raiseChain V x n).toLinearMap
  let g := (functional _ _ _ (readFiber (lifted V) (orient V O) (ULift.up x) n a)).comp
    (raiseChain (lifted V) (ULift.up x) n).toLinearMap
  suffices f = g from DFunLike.congr_fun this z
  apply functional_ext (smallPair V x) (Mx V O x) n
  intro s
  exact (evalSingle n A V O x (pullT V O n a) s).trans
    (evalSingle n _ (lifted V) (orient V O) (ULift.up x) a s).symm

lemma normalized_pull (hr : 0 < V.rank)
    (a : cycles ℤ (punctured (lifted.{w} V)) (coeff (lifted V) (orient V O)) V.rank)
    (ha : normalized (lifted V) (orient V O) (canonicalLift (lifted V)) (Submodule.Quotient.mk a)) :
    normalized V O (canonicalLift V) (Submodule.Quotient.mk (cycleT V O a)) := by
  apply (normalized_iff V O _ _).mpr
  intro x
  apply (fiberTest_iff V O _ x _).mpr
  intro b
  obtain ⟨z,hz⟩ := lower_positive V x V.rank hr b
  obtain ⟨c,hc,ec⟩ := raise_cycle V x z
  obtain ⟨d,hd,ed⟩ := raise_cycle (lifted.{w} V) (ULift.up x) z
  have cb : c = b := Subtype.ext (hc.trans hz)
  subst c
  have h := (fiberTest_iff (lifted V) (orient V O) _ (ULift.up x) _).mp
    ((normalized_iff _ _ _ a).mp ha (ULift.up x)) d
  rw [hd,← ed,LinearEquiv.symm_apply_apply] at h
  rw [← ec,LinearEquiv.symm_apply_apply,← hz]
  exact (eval_agrees V O x V.rank a.val z.val).trans h

end Fibers

open ThomClass in
lemma euler_pull (hr : 0 < V.rank) (a : cycles ℤ (base (ULift.{w} A)) (sys V O) V.rank)
    (ha : Submodule.Quotient.mk a = integralEuler (lifted V) (orient V O) hr) :
    Submodule.Quotient.mk (cycleB V O a) = integralEuler V O hr := by
  let W := lifted.{w} V
  let D := orient.{w} V O
  obtain ⟨U,hU,_⟩ := canonical_unique W D hr
  obtain ⟨t,rfl⟩ := Submodule.Quotient.mk_surjective _ U
  have hsmall := normalized_pull V O hr t hU
  obtain ⟨b,hb,eb⟩ := (Euler.restriction W D hr).1 (canonicalLift W)
    (fun x => (BundleOrientation.bridge W x).1.choose_spec) _ hU
    (dropCycles ℤ _ _ _ t) rfl
  obtain ⟨c,hc,ec⟩ := (Euler.restriction V O hr).1 (canonicalLift V)
    (fun x => (BundleOrientation.bridge V x).1.choose_spec) _ hsmall
    (dropCycles ℤ _ _ _ (cycleT V O t)) rfl
  have eq : cycleB V O b = c := by
    apply Subtype.ext
    apply Subtype.ext
    funext s
    exact (eb (bs _ s)).trans (ec s).symm
  exact (congrB V O a b (ha.trans hb.symm)).trans (by rw [eq,hc])

section Model
open Bundles.Projective DiskSpec ProjectiveRingSpec ProjectiveLiftPowers
variable {K R : Type} [RCLike K] [CommRing R] {n d : ℕ} {std : E d → K}
  (D : Data K R n d std)

def model : Model.{w} K R n d std where
  W := lifted D.V
  rank := D.rank
  pos := D.pos
  identify p := D.dual.identify p.down
  scalar p := D.dual.scalar p.down
  coord i p := D.dual.coord i p.down
  formula i p := D.dual.formula i p.down
  cont i := by
    apply (inducing_pullbackTotalSpaceEmbedding D.V.F D.V.E (down.{w} (Lines K n))).continuous_iff.mpr
    exact continuous_fst.prodMk ((D.dual.cont i).comp
      ((continuous_uliftDown.comp continuous_fst).prodMk continuous_snd))
  O := orient D.V D.O
  φ := { app := fun x => D.φ.app ⟨x.as.down⟩
         naturality := fun _ _ p => D.φ.naturality ((FundamentalGroupoid.map (down _)).map p) }
  normalized i p hp := D.normalized i p.down hp

open P202Specs.CupProduct in
lemma rep_cast {m : ℕ} (h : m = d) (v : P202Specs.CupProduct.H R (X K n) d)
    (e : P202Specs.CupProduct.H R (X K n) d ≃ₗ[R]
      P202Specs.CupProduct.H R (TopCat.of (F.{w} K n)) d)
    (he : ∀ v f, ProjectiveFormula.Rep v f →
      ProjectiveFormula.Rep (e v) (fun t => f (downSimplex t)))
    (f : Simplex (X K n) m → R)
    (hf : Rep (d := m) (h.symm ▸ v) f) :
    ProjectiveFormula.Rep (n := m) (h.symm ▸ e v) (fun t => f (downSimplex t)) := by
  subst m
  exact he v f hf

theorem transport : Expected.transport.{w} := by
  intro K R _ _ n d std D v hv e he
  refine ⟨model D,?_⟩
  intro a ha
  have h := euler_pull D.V D.O D.pos a ha
  exact rep_cast D.rank v e he _ (hv _ h)

end Model
end JointTopology.ProjectiveLiftEuler
