import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result1_9
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.EMConeParameter
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.EMSphereAssembly
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.EMCellComparison
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.EMHomologyRigidity
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.EMCoefficientAction
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.LevelModel
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableModels
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.EMAssembly
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Linearize
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Convolution

noncomputable section
open CategoryTheory JointGeometry.Spectra.Specs Topology TopologicalSpace Filter
open scoped OnePoint
namespace IndexGeometry.TOP05.EMAssembly
open EMAssemblySpec OrthogonalSpec LinearizeSpec ConvolutionSpec SpaceBridge
open private compactlyGenerated_kification continuous_from_kification_id
  continuous_kprod_lift_left weakHausdorff_quotient continuous_to_kification from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra
open private smashQ smashBase intoK from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SpaceBridge
universe u
variable (A : Type u) [AddCommGroup A]
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

section Topology
variable {X Y : BasedSpace.{u}}

open Classical in
def letters (X : BasedSpace.{u}) (s : Shape A) (w : Words A X) : Fin s.1 → X :=
  if h : w.1 = s then h ▸ w.2 else fun _ => X.point

omit [AddCommGroup A] in
lemma letters_cont (s : Shape A) : Continuous (letters A X s) := by
  apply continuous_sigma
  intro t
  by_cases h : t = s
  · subst t
    simp [letters]; exact continuous_id
  · simp [letters,h,continuous_const]

omit [AddCommGroup A] in
lemma local_word (K : CompHaus.{u}) (a : C(K,Words A X)) (p : K) :
    ∃ (s : Shape A) (z : Fin s.1 → C(K,X)), ∀ᶠ r in 𝓝 p,
      a r = ⟨s,fun i => z i r⟩ := by
  let s := (a p).1
  refine ⟨s, fun i => ⟨_,(continuous_apply i).comp ((letters_cont A s).comp a.continuous)⟩, ?_⟩
  have ho : IsOpen {w : Words A X | w.1 = s} := by
    apply isOpen_sigma_iff.mpr
    intro t
    by_cases h : t = s <;> simp [Set.preimage,h]
  filter_upwards [(ho.preimage a.continuous).eventually_mem (x := p) rfl] with r hr
  change (a r).1 = s at hr
  change a r = ⟨s,letters A X s (a r)⟩
  generalize a r = w at *
  rcases w with ⟨t,y⟩
  change t = s at hr
  subst t
  simp [letters]

/-- On a compact probe, near a given parameter, letters can only have
fewer coincidences than at that parameter. Specialization preserves all
relations between finite formal sums. -/
lemma words_closed (h : WeakHausdorff.{u} X) (K : CompHaus.{u}) (a b : C(K,Words A X)) :
    IsClosed {p | evaluate A X.point (a p) = evaluate A X.point (b p)} := by
  apply isClosed_iff_frequently.mpr
  intro p hp
  obtain ⟨s,v,hv⟩ := local_word A K a p
  obtain ⟨t,w,hw⟩ := local_word A K b p
  let L := Option (Fin s.1 ⊕ Fin t.1)
  let f : L → C(K,X) := fun i => Option.elim i (.const _ X.point) (Sum.elim v w)
  have hs : ∀ᶠ r in 𝓝 p, ∀ i j, f i r = f j r → f i p = f j p := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases e : f i p = f j p
    · exact Eventually.of_forall fun _ _ => e
    exact ((h K (f i) (f j)).isOpen_compl.eventually_mem e).mono fun _ hn e' => (hn e').elim
  obtain ⟨r,hr,h',ha,hb⟩ := (hp.and_eventually (hs.and (hv.and hw))).exists
  let g := Function.extend (fun i => f i r) (fun i => f i p) (fun _ => X.point)
  have hg (i : L) : g (f i r) = f i p :=
    Function.FactorsThrough.extend_apply (g := fun i => f i p) (f := fun i => f i r)
      (fun i j => h' i j) _ i
  have step (u : Shape A) (z : Fin u.1 → C(K,X)) (e : ∀ i, g (z i r) = z i p) :
      push A X.point X.point g (evaluate A X.point ⟨u,fun i => z i r⟩) =
        evaluate A X.point ⟨u,fun i => z i p⟩ := by
    rw [Linearize.push_eval A X.point X.point g (hg none)]
    exact congrArg (fun y => evaluate A X.point ⟨u,y⟩) (funext e)
  change evaluate A X.point (a r) = evaluate A X.point (b r) at hr
  rw [ha,hb] at hr
  change evaluate A X.point (a p) = evaluate A X.point (b p)
  rw [hv.self_of_nhds,hw.self_of_nhds,← step s v (fun i => hg (some (.inl i))),
    ← step t w (fun i => hg (some (.inr i))),hr]

def KW (X : BasedSpace.{u}) := Words A X
instance (X : BasedSpace.{u}) : TopologicalSpace (KW A X) :=
  compactlyGenerated.{u} (Words A X)
instance (X : BasedSpace.{u}) : UCompactlyGeneratedSpace.{u} (KW A X) :=
  @compactlyGenerated_kification.{u} (Words A X) _
def forgetK (X : BasedSpace.{u}) : C(KW A X,Words A X) :=
  ⟨id,@continuous_from_kification_id.{u} (Words A X) _⟩
lemma wordQ (X : BasedSpace.{u}) :
    IsQuotientMap (show KW A X → linear A X from fun w => evaluate A X.point (forgetK A X w)) :=
  ⟨⟨rfl⟩, Linearize.eval_surjective A X.point⟩

lemma linearCG (h : IsCGWH X) : IsCGWH (linear A X) := by
  have q := wordQ A X
  refine ⟨uCompactlyGeneratedSpace_of_coinduced q.continuous q.eq_coinduced,
    weakHausdorff_quotient q ?_⟩
  intro K a b
  exact words_closed A h.2 K ((forgetK A X).comp a) ((forgetK A X).comp b)

lemma push_param {T : Type*} [TopologicalSpace T] (f : X → T → Y)
    (hc : Continuous (fun p : X × T => f p.1 p.2)) (hb : ∀ t, f X.point t = Y.point) :
    Continuous[compactlyGenerated.{u} (linear A X × T),inferInstance]
      (show linear A X × T → linear A Y from fun p =>
        push A X.point Y.point (fun x => f x p.2) p.1) := by
  apply continuous_kprod_lift_left (wordQ A X)
  apply continuous_from_compactlyGenerated
  intro K g
  let H : Words A X × T → Words A Y := fun p => ⟨p.1.1, fun i => f (p.1.2 i) p.2⟩
  have hh : Continuous H := by
    apply Homeomorph.sigmaProdDistrib.symm.isQuotientMap.continuous_iff.mpr
    apply continuous_sigma
    intro s
    change Continuous (fun p : (Fin s.1 → X) × T =>
      (⟨s,fun i => f (p.1 i) p.2⟩ : Words A Y))
    exact continuous_sigmaMk.comp (f := fun p : (Fin s.1 → X) × T =>
      fun i => f (p.1 i) p.2) (continuous_pi fun i =>
        hc.comp (f := fun p : (Fin s.1 → X) × T => (p.1 i,p.2)) (((continuous_apply i).comp continuous_fst).prodMk continuous_snd))
  have hg := hh.comp (((forgetK A X).continuous.comp
    g.continuous.fst).prodMk g.continuous.snd)
  have he : Continuous[compactlyGenerated.{u} (Words A Y),inferInstance]
      (show Words A Y → linear A Y from evaluate A Y.point) :=
    @continuous_coinduced_rng _ _ (evaluate A Y.point) _
  exact (@Continuous.comp _ _ _ _ (compactlyGenerated.{u} (Words A Y)) _ _ _ he (continuous_to_kification (K := K) ⟨_,hg⟩)).congr
    (fun k => (Linearize.push_eval A X.point Y.point (fun x => f x (g k).2) (hb (g k).2) (forgetK A X (g k).1)).symm)

lemma push_twice {Z : BasedSpace.{u}} (f : X → Y) (g : Y → Z)
    (hf : f X.point = Y.point) (hg : g Y.point = Z.point) (v : SumAt A X.point) :
    push A Y.point Z.point g (push A X.point Y.point f v) =
      push A X.point Z.point (g ∘ f) v := by
  obtain ⟨w,rfl⟩ := Linearize.eval_surjective A X.point v
  rw [Linearize.push_eval A _ _ _ hf,Linearize.push_eval A _ _ _ hg,
    Linearize.push_eval A _ _ _ (show (g ∘ f) X.point = Z.point by simp [hf,hg])]
  rfl

end Topology

lemma push_const {X Y : BasedSpace.{u}} (f : X → Y) (hf : ∀ x, f x = Y.point)
    (v : SumAt A X.point) : push A X.point Y.point f v = 0 := by
  obtain ⟨w,rfl⟩ := Linearize.eval_surjective A X.point v
  rw [Linearize.push_eval A _ _ _ (hf X.point)]
  simp [evaluate,hf,Linearize.symbol_base]

def linDiag (B : Sp.{u}) : Diagram.{u} where
  level n := linear A (B.val.level n)
  act j := push A _ _ (B.val.act j)

lemma linValid (B : Sp.{u}) : IsSpectrum (linDiag A B) where
  convenient n := linearCG A (B.property.convenient n)
  continuous m n := by
    let : UCompactlyGeneratedSpace.{u} (linear A (B.val.level m)) :=
      (linearCG A (B.property.convenient m)).1
    let := Convolution.prodCG (m := m) (n := n) (linear A (B.val.level m))
    have h := push_param A (X := B.val.level m) (Y := B.val.level n)
      (fun x (j : J m n) => B.val.act j x)
      ((B.property.continuous m n).comp continuous_swap) (fun j => B.property.based j)
    exact @Continuous.comp _ _ _ _ (compactlyGenerated.{u} (linear A (B.val.level m) × J m n))
      _ _ _ h (intoK continuous_swap)
  infinity m n v := push_const A (X := B.val.level m) (Y := B.val.level n)
    _ (B.property.infinity m n) v
  based j := map_zero (push A _ _ (B.val.act j))
  identity n v := by
    obtain ⟨w,rfl⟩ := Linearize.eval_surjective A (B.val.level n).point v
    exact (Linearize.push_eval A _ _ _ (B.property.based (unit n)) w).trans
      (congrArg (fun z => evaluate A (B.val.level n).point ⟨w.1,z⟩)
        (funext fun i => B.property.identity n (w.2 i)))
  composition j i v := by
    refine Eq.trans ?_ (push_twice A (X := B.val.level _) (Y := B.val.level _)
      (Z := B.val.level _) _ _ (B.property.based i) (B.property.based j) v).symm
    exact congrArg (fun f => push A _ _ f v) (funext (B.property.composition j i))

def lin (B : Sp.{u}) : Sp.{u} := ⟨_,linValid A B⟩

def linMap {B C : Sp.{u}} (f : Map B C) : Map (lin A B) (lin A C) where
  level n := Linearize.linearMap A (X := B.val.level n) (Y := C.val.level n)
    (f.level n) (f.level n).hom.continuous (f.level n).point_eq
  natural := by
    intro m n j v
    refine (push_twice A (X := B.val.level m) (Y := B.val.level n) (Z := C.val.level n)
      _ _ (B.property.based j) (f.level n).point_eq v).trans ?_
    refine Eq.trans ?_ (push_twice A (X := B.val.level m) (Y := C.val.level m)
      (Z := C.val.level n) _ _ (f.level m).point_eq (C.property.based j) v).symm
    exact congrArg (fun g => push A _ _ g v) (funext (f.natural j))

abbrev coeff : Sp.{u} := ⟨HB A,Linearize.spectrum A⟩
abbrev out (X : Spaces.Objects.{u}) := lin A (Enriched.F X 0)

variable (X : Spaces.Objects.{u})

lemma assembly_cont (n : ℕ) :
    Continuous (X := Spaces.product ((HB A).level n) X.val)
      (fun p => assemble A X n p.1 p.2) := by
  refine push_param A (X := S n) (Y := (free 0 X).level n)
    (fun z x => smashPoint _ _ z x) ?_ (fun x => smashBase (.inl rfl))
  exact (Enriched.cellQ X).continuous.comp
    ((continuous_uliftDown.comp continuous_fst).prodMk continuous_snd)

def assemblyLevel (n : ℕ) :
    BasedMap (smash ((HB A).level n) X.val) ((target A X).level n) :=
  Convolution.smashDesc (assemble A X n) (assembly_cont A X n)
    (fun _ => map_zero (push A _ _ _))
    (fun v => push_const A (X := S n) (Y := (free 0 X).level n)
      (fun z => smashPoint _ _ z X.val.point) (fun _ => smashBase (.inr rfl)) v)

lemma assemble_act {m n : ℕ} (j : J m n) (v : (HB A).level m) (x : X.val) :
    assemble A X n ((HB A).act j v) x =
      (target A X).act j (assemble A X m v x) := by
  refine (push_twice A (X := S m) (Y := S n) (Z := (free 0 X).level n)
    (Linearize.move j) (fun z => smashPoint _ _ z x)
    (Linearize.move_base j) (smashBase (.inl rfl)) v).trans ?_
  exact (push_twice A (X := S m) (Y := (free 0 X).level m) (Z := (free 0 X).level n)
    (fun z => smashPoint _ _ z x) ((free 0 X).act j)
    (smashBase (.inl rfl)) ((Enriched.freeSpec X 0).based j) v).symm

variable {Q D : Sp.{u}} (q : Map Q (coeff A))

def onTensor : Map (Convolution.tens Q X) (out A X) where
  level n := (assemblyLevel A X n).comp
    (Convolution.smashDesc (fun y x => smashPoint _ _ (q.level n y) x)
      ((smashQ _ _).continuous.comp (Convolution.kpMap (q.level n) (BasedMap.id _)))
      (fun _ => smashBase (.inl (q.level n).point_eq)) (fun _ => smashBase (.inr rfl)))
  natural := by
    intro m n j z
    obtain ⟨⟨y,x⟩,rfl⟩ := (smashQ (Q.val.level m) X.val).surjective z
    change assemble A X n (q.level n (Q.val.act j y)) x =
      (target A X).act j (assemble A X m (q.level m y) x)
    rw [q.natural]
    exact assemble_act A X j _ x

def fromDay (d : Day Q (Enriched.F X 0) D) : Map D (out A X) :=
  (show D ⟶ Convolution.tens Q X from Convolution.liftPair d (Convolution.tensPair Q X)) ≫
    (show Convolution.tens Q X ⟶ out A X from onTensor A X q)

lemma fromDay_formula (d : Day Q (Enriched.F X 0) D) (n : ℕ) y x :
    (fromDay A X q d).level n (d.p n 0 y (EnrichedSpec.gen 0 X x)) =
      assemble A X n (q.level n y) x := by
  have e : (Convolution.liftPair d (Convolution.tensPair Q X)).level n
      (d.p n 0 y (EnrichedSpec.gen 0 X x)) = smashPoint _ _ y x := by
    refine (Convolution.liftP d (Convolution.tensPair Q X) n 0 y (Enriched.generator X 0 x)).trans ?_
    exact congrArg (fun z => smashPoint _ X.val z x)
      (show Q.val.act (directSum (unit n) (unit 0)) y = y by
        rw [Convolution.dsUnit,Q.property.identity])
  exact congrArg ((onTensor A X q).level n) e

open scoped Enriched in
def construction : Construction A where
  coeff := Linearize.spectrum A
  valid X := linValid A (Enriched.F X 0)
  freeValid X := Enriched.freeSpec X 0
  assembly _ q X _ d := fromDay A X q d
  formula _ q X _ d := fromDay_formula A X q d
  onFree {X Y} f := (Enriched.freeFunctor 0).map (show X ⟶ Y from f)
  onFree_apply _ _ _ := rfl
  mapX {X Y} f := linMap A ((Enriched.freeFunctor 0).map (show X ⟶ Y from f))
  mapX_apply _ _ _ := rfl

theorem pointSet : EMAssemblySpec.pointSet.{u} := fun A _ => ⟨construction A⟩

section Naturality
variable {X Y : Spaces.Objects.{u}} (f : BasedMap X.val Y.val)

lemma assemble_map (n : ℕ) (v : (HB A).level n) (x : X.val) :
    ((construction A).mapX (X := X) (Y := Y) f).level n (assemble A X n v x) =
      assemble A Y n v (f x) := by
  rw [(construction A).mapX_apply]
  exact push_twice A (X := S n) (Y := (free 0 X).level n) (Z := (free 0 Y).level n)
    (fun z => smashPoint _ _ z x) (freeMap 0 (K := X) (L := Y) f n)
    (smashBase (.inl rfl)) (Enriched.cellBase Y (∞ : J 0 n) _ (.inl rfl)) v

lemma day_gen (d : Day Q (Enriched.F X 0) D) (n : ℕ) (z : D.val.level n) :
    ∃ y x, z = d.p n 0 y (EnrichedSpec.gen 0 X x) := by
  obtain ⟨y,x,h⟩ := EMSphereAssembly.day_cases d n z
  exact ⟨y,x,h.trans (EMSphereAssembly.day_apply d n y x)⟩

lemma day_natural {E : Sp.{u}} (d : Day Q (Enriched.F X 0) D)
    (e : Day Q (Enriched.F Y 0) E) (g : D ⟶ E)
    (hg : PushoutProductSpec.induced d e (𝟙 Q)
      ((construction A).onFree (X := X) (Y := Y) f) g) :
    g ≫ (show E ⟶ out A Y from fromDay A Y q e) =
      (show D ⟶ out A X from fromDay A X q d) ≫
        (show out A X ⟶ out A Y from (construction A).mapX (X := X) (Y := Y) f) := by
  apply Map.ext
  funext n
  apply BasedMap.ext
  intro z
  obtain ⟨y,x,rfl⟩ := day_gen d n z
  change (fromDay A Y q e).level n ((show Map D E from g).level n _) =
    ((construction A).mapX (X := X) (Y := Y) f).level n ((fromDay A X q d).level n _)
  erw [hg n 0 y (EnrichedSpec.gen 0 X x), fromDay_formula]
  rw [fromDay_formula A X q d]
  exact (assemble_map A f n _ x).symm

end Naturality

section Cofibrancy
open LevelSpec TheoriesSpec HomotopicalAlgebra CategoryTheory.Limits OrthogonalComparison ExactSpec
open P202Specs.Topology (UnitCube CubeBoundary)
open private markedSubcomplex liftCWParameter HasCubeLifts from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableModels

lemma basedLift {B C : BasedSpace.{u}} (p : BasedMap B C) (hp : HasCubeLifts p.hom)
    (Y : BasedCW.{u}) (f : BasedMap Y.toBasedSpace C) :
    ∃ g : BasedMap Y.toBasedSpace B, p.comp g = f := by
  let := Y.cells
  let := Y.hausdorff
  let S := markedSubcomplex Y
  let b : C(Y.toBasedSpace × UnitCube 0,C) := f.hom.comp ⟨Prod.fst,continuous_fst⟩
  let cap : C(Y.toBasedSpace × CubeBoundary 0,B) := ContinuousMap.const _ B.point
  let a : C(S × UnitCube 0,B) := ContinuousMap.const _ B.point
  have ha (x : S) (t : UnitCube 0) : p (a (x,t)) = b (x.val,t) := by
    change p B.point = f x.val
    rw [show x.val = Y.toBasedSpace.point from x.property,p.point_eq,f.point_eq]
  have empty (t : CubeBoundary 0) : False := by
    obtain ⟨i,_⟩ := t.property
    exact Fin.elim0 i
  obtain ⟨l,hl,_,he⟩ := liftCWParameter S p.hom 0 b cap hp a ha
    (fun _ t => (empty t).elim) (fun _ t => (empty t).elim)
  refine ⟨⟨⟨fun x => l (x,0),l.continuous.comp (continuous_id.prodMk continuous_const)⟩,
    hl ⟨Y.point,rfl⟩ 0⟩,?_⟩
  exact BasedMap.ext fun x => he x 0

lemma freeCof (P : Presentation.{u}) (Y : Cohomology.CW.{u}) :
    letI := P.model
    IsCofibrant (Enriched.F (space Y) 0) := by
  let := P.model
  rw [isCofibrant_iff,cofibration_iff,P.cof_eq]
  intro B C p hp
  refine ⟨fun {a b} sq => ?_⟩
  let : UCompactlyGeneratedSpace.{u} (orth.obj B 0) := (B.property.convenient 0).1
  let : UCompactlyGeneratedSpace.{u} (orth.obj C 0) := (C.property.convenient 0).1
  have h : HasCubeLifts (orth.map p 0).hom := by
    intro n i j eq
    obtain ⟨l,hl,he⟩ := LevelModel.boundaryTest.mpr ⟨hp.1 0,hp.2 0⟩ n i j
      (ContinuousMap.ext eq)
    exact ⟨l,DFunLike.congr_fun hl,DFunLike.congr_fun he⟩
  obtain ⟨c⟩ := Y.property.2
  obtain ⟨D,⟨v,_⟩,_⟩ := cwComparison Y.val c
  let W := BasedCW.mk Y.val c.val.hausdorff D v
  obtain ⟨l,hl⟩ := basedLift (orth.map p 0) h W
    (Enriched.freeEquiv (show Map (Enriched.F (space Y) 0) C from b))
  let m : Enriched.F (space Y) 0 ⟶ B := Enriched.freeEquiv.symm l
  refine ⟨⟨m,initialIsInitial.hom_ext _ _,?_⟩⟩
  apply Enriched.freeEquiv.injective
  exact (congrArg ((orth.map p 0).comp) ((Enriched.freeEquiv (K := space Y) (a := 0) (X := B)).apply_symm_apply l)).trans hl

open CofibrantObject.HoCat in
lemma replacement (P : Presentation.{u}) :
    letI := P.model
    ∃ (Q : Sp.{u}) (q : Q ⟶ coeff A), IsCofibrant Q ∧ orthWeak q := by
  let := P.model
  refine ⟨resolutionObj (coeff A), pResolutionObj (coeff A), inferInstance, ?_⟩
  rw [← P.weak_eq,← weakEquivalence_iff]
  infer_instance

end Cofibrancy

section Representatives
open TheoriesSpec OrthogonalComparison ExactSpec IndexGeometry.TOP05.Sequential
open MonoidalCategory HomotopicalAlgebra
open Cohomology (CW)
open scoped Enriched
abbrev F₀ (Y : CW.{u}) := Enriched.F (space Y) 0
def Fmap {Y Z : CW.{u}} (f : BasedMap Y.val Z.val) : F₀ Y ⟶ F₀ Z :=
  (Enriched.freeFunctor 0).map (show space Y ⟶ space Z from f)

lemma freeComparison (Y : CW.{u}) :
    ∃ e : suspensionSpectrumOf (space Y) ≅ restrict (F₀ Y),
      (e.hom.hom.level 0).comp (BasedMap.id Y.val) = Enriched.generator (space Y) 0 := by
  obtain ⟨e,he⟩ := (Enriched.seqZero (space Y) (restrict (F₀ Y))).surjective
    (Enriched.generator (space Y) 0)
  have iso : IsIso e := by
    obtain ⟨i,hi⟩ := (Enriched.restrictedFree (space Y)
      (suspensionSpectrumOf (space Y))).surjective (BasedMap.id _)
    refine ⟨i,?_,?_⟩
    · apply (Enriched.seqZero (space Y) _).injective
      exact (congrArg (i.hom.level 0).comp he).trans hi
    · apply (Enriched.restrictedFree (space Y) _).injective
      exact (congrArg (e.hom.level 0).comp hi).trans he
  exact ⟨asIso e,he⟩

def freeIso (Y : CW.{u}) := (freeComparison Y).choose

lemma freeIso_nat {Y Z : CW.{u}} (f : BasedMap Y.val Z.val) :
    TriangleSpec.freeMap (X := space Y) (Y := space Z) f ≫ (freeIso Z).hom =
      (freeIso Y).hom ≫ restriction.map (Fmap f) := by
  apply (Enriched.seqZero (space Y) _).injective
  apply BasedMap.ext
  intro y
  exact (congrArg (fun g : BasedMap Z.val _ => g (f y)) (freeComparison Z).choose_spec).trans
    (congrArg (fun g : BasedMap Y.val _ => (Fmap f).level 0 (g y))
      (freeComparison Y).choose_spec).symm

variable (P : Presentation.{u})

abbrev image := localizeSpectrum ⋙ P.comparison.functor

def represents : restriction ⋙ image P ≅ orthQ.{u} :=
  Functor.isoWhiskerRight P.restricts.some.symm P.comparison.functor ≪≫
    Functor.isoWhiskerLeft orthQ P.comparison.counitIso

def sigmaIso (Y : CW.{u}) : (image P).obj (suspensionSpectrumOf (space Y)) ≅ orthQ.obj (F₀ Y) :=
  (image P).mapIso (freeIso Y) ≪≫ (represents P).app _

lemma sigma_nat {Y Z : CW.{u}} (f : BasedMap Y.val Z.val) :
    P.comparison.functor.map (induced f) ≫ (sigmaIso P Z).hom =
      (sigmaIso P Y).hom ≫ orthQ.map (Fmap f) := by
  change (image P).map (TriangleSpec.freeMap (X := space Y) (Y := space Z) f) ≫
    (image P).map (freeIso Z).hom ≫ _ =
    ((image P).map (freeIso Y).hom ≫ _) ≫ _
  erw [← Category.assoc,← Functor.map_comp,freeIso_nat,Functor.map_comp,Category.assoc,Category.assoc]
  exact congrArg ((image P).map (freeIso Y).hom ≫ ·)
    ((represents P).hom.naturality (Fmap f))

def piFac (j : ℤ) :
    orthQ.{u} ⋙ TheoriesSpec.homotopy j ≅ restriction ⋙ stableGroupFunctor j :=
  Localization.fac _ (show orthWeak.IsInvertedBy
    (restriction ⋙ stableGroupFunctor j) from fun _ _ _ h => h j) orthQ

variable (hq : orthWeak (show Q ⟶ coeff A from q))

def coeffIso (hq : orthWeak (show Q ⟶ coeff A from q)) :
    (image P).obj (restrict (coeff A)) ≅ orthQ.obj Q :=
  letI : IsIso (orthQ.map (show Q ⟶ coeff A from q)) :=
    Localization.inverts orthQ orthWeak _ hq
  (represents P).app _ ≪≫ (asIso (orthQ.map (show Q ⟶ coeff A from q))).symm


include hq in
lemma dayComparison_descent :
    letI := P.model
    letI := P.strict
    ∀ hQ : IsCofibrant Q,
    ∃ e : ∀ j Y, reducedHomology P (restrict (coeff A)) j (space Y) ≅ groups (Q ⊗ F₀ Y) j,
      (∀ j Y, (e j Y).inv = EMAssemblySpec.fromDay P (coeff A) Q (F₀ Y) q Y
          (freeIso Y) j hQ (freeCof P Y)) ∧
      ∀ j {Y Z : CW.{u}} (f : BasedMap Y.val Z.val),
        pushMap P (restrict (coeff A)) j f ≫ (e j Z).hom =
          (e j Y).hom ≫ inducedPi (𝟙 Q ⊗ₘ Fmap f) j := by
  let := P.model
  let := P.strict
  let := P.closedCof
  let := P.derived
  let := P.descent
  intro hQ
  let L := CofibrantObject.ι ⋙ orthQ.{u}
  let B : CofibrantObject Sp.{u} := ⟨Q,hQ⟩
  let C (Y : CW.{u}) : CofibrantObject Sp.{u} := ⟨F₀ Y,freeCof P Y⟩
  let a := coeffIso A q P hq
  let b (Y : CW.{u}) := sigmaIso P Y
  let c (Y : CW.{u}) : orthQ.obj Q ⊗ orthQ.obj (F₀ Y) ≅ orthQ.obj (Q ⊗ F₀ Y) :=
    Functor.Monoidal.μIso L B (C Y)
  let t (Y : CW.{u}) := (a ⊗ᵢ b Y) ≪≫ c Y
  refine ⟨fun j Y => (TheoriesSpec.homotopy j).mapIso (t Y) ≪≫
    (piFac j).app (Q ⊗ F₀ Y),fun _ _ => rfl,?_⟩
  intro j Y Z f
  let g := P.comparison.functor.map (induced f)
  let k := 𝟙 Q ⊗ₘ Fmap f
  have h₁ : (𝟙 _ ⊗ₘ g) ≫ (a.hom ⊗ₘ (b Z).hom) =
      (a.hom ⊗ₘ (b Y).hom) ≫ (𝟙 _ ⊗ₘ orthQ.map (Fmap f)) := by
    rw [tensorHom_comp_tensorHom,tensorHom_comp_tensorHom,Category.id_comp,Category.comp_id]
    exact congrArg (a.hom ⊗ₘ ·) (sigma_nat P f)
  have h₂ : (𝟙 _ ⊗ₘ orthQ.map (Fmap f)) ≫ (c Z).hom = (c Y).hom ≫ orthQ.map k := by
    rw [id_tensorHom]
    unfold k
    rw [id_tensorHom]
    exact Functor.LaxMonoidal.μ_natural_right L B
      (show C Y ⟶ C Z from ⟨Fmap f⟩)
  have ht : (𝟙 _ ⊗ₘ g) ≫ (t Z).hom = (t Y).hom ≫ orthQ.map k := by
    change (𝟙 _ ⊗ₘ g) ≫ (a.hom ⊗ₘ (b Z).hom) ≫ (c Z).hom =
      ((a.hom ⊗ₘ (b Y).hom) ≫ (c Y).hom) ≫ orthQ.map k
    rw [← Category.assoc,h₁,Category.assoc,h₂,Category.assoc]
  rw [id_tensorHom] at ht
  let H := TheoriesSpec.homotopy j
  change H.map (_ ◁ g) ≫ H.map (t Z).hom ≫ (piFac j).hom.app (Q ⊗ F₀ Z) =
    (H.map (t Y).hom ≫ (piFac j).hom.app (Q ⊗ F₀ Y)) ≫ _
  erw [← Category.assoc,← Functor.map_comp,ht,Functor.map_comp,Category.assoc,Category.assoc]
  exact congrArg (H.map (t Y).hom ≫ ·) ((piFac j).hom.naturality k)

include hq in
lemma dayComparison :
    letI := P.model
    letI := P.strict
    IsCofibrant Q →
    ∃ e : ∀ j Y, reducedHomology P (restrict (coeff A)) j (space Y) ≅ groups (Q ⊗ F₀ Y) j,
      ∀ j {Y Z : CW.{u}} (f : BasedMap Y.val Z.val),
        pushMap P (restrict (coeff A)) j f ≫ (e j Z).hom =
          (e j Y).hom ≫ inducedPi (𝟙 Q ⊗ₘ Fmap f) j := by
  let := P.model
  let := P.strict
  intro hQ
  obtain ⟨e,_,he⟩ := dayComparison_descent A q P hq hQ
  exact ⟨e,he⟩

end Representatives

section StableAssembly
open TheoriesSpec ExactSpec HomotopicalAlgebra OrthogonalComparison MonoidalCategory
open Cohomology (CW)
open IndexGeometry.TOP05.Sequential

/-- Assembly from the derived smash to the spectrum of linearized smash
powers is natural for all based maps. -/
theorem derivedAssembly (P : Presentation.{u}) :
    letI := P.model
    letI := P.strict
    ∃ (B : Sp.{u}) (q : B ⟶ coeff A), IsCofibrant B ∧ orthWeak q ∧
      ∃ (e : ∀ j Y, reducedHomology P (restrict (coeff A)) j (space Y) ≅ groups (B ⊗ F₀ Y) j),
        (∀ j {Y Z : CW.{u}} (f : BasedMap Y.val Z.val),
          pushMap P (restrict (coeff A)) j f ≫ (e j Z).hom =
            (e j Y).hom ≫ inducedPi (𝟙 B ⊗ₘ Fmap f) j) ∧
        let α := fun j Y => (e j Y).hom ≫
          inducedPi (fromDay A (space Y) q (P.d B (F₀ Y))) j
        (∀ j {Y Z : CW.{u}} (f : BasedMap Y.val Z.val),
          pushMap P (restrict (coeff A)) j f ≫ α j Z =
            α j Y ≫ inducedPi ((construction A).mapX (X := space Y) (Y := space Z) f) j) := by
  let := P.model
  let := P.strict
  obtain ⟨B,r,hB,hr⟩ := replacement A P
  obtain ⟨e,he⟩ := dayComparison A r P hr hB
  refine ⟨B,r,hB,hr,e,he,?_⟩
  · dsimp only
    intro j Y Z f
    let H := restriction ⋙ stableGroupFunctor j
    have h := day_natural A r (X := space Y) (Y := space Z) f
      (P.d B (F₀ Y)) (P.d B (F₀ Z)) (𝟙 B ⊗ₘ Fmap f) (P.maps _ _)
    have eq := congrArg H.map h
    rw [Functor.map_comp,Functor.map_comp] at eq
    rw [← Category.assoc, he,Category.assoc,Category.assoc]
    exact congrArg ((e j Y).hom ≫ ·) eq
end StableAssembly

end IndexGeometry.TOP05.EMAssembly

noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex P202Specs.ChainLES
open JointGeometry.Spectra.Specs
namespace IndexGeometry.TOP05.EMAssembly.Singular
open OrdinarySpec EMAssemblySpec
open Cohomology (CW Susp IsObject collapse ConeModel)
universe u
variable (A : Type u) [AddCommGroup A]
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

abbrev H (j : ℤ) (X : BasedSpace.{u}) := ((cov A).obj (red X)).homology j

abbrev onChain (j : ℤ) {K L : Ch.{u}} (p : K ⟶ L) :=
  homologyMap ((cov A).map p) j

def map (j : ℤ) {X Y : BasedSpace.{u}} (f : BasedMap X Y) :
    H A j X ⟶ H A j Y := onChain A j (push f)

variable {X Y Z : BasedSpace.{u}}

lemma map_id (j : ℤ) (X : BasedSpace.{u}) : map A j (BasedMap.id X) = 𝟙 _ := by
  have h : push (BasedMap.id X) = 𝟙 (red X) :=
    (P202Specs.RelativeSingularChains.relativeFunctor sing).map_id ⟨X.space,{X.point}⟩
  unfold map onChain
  rw [h,CategoryTheory.Functor.map_id,homologyMap_id]

lemma map_comp (j : ℤ) (f : BasedMap X Y) (g : BasedMap Y Z) :
    map A j (g.comp f) = map A j f ≫ map A j g := by
  unfold map onChain
  rw [← Ordinary.push_comp,Functor.map_comp,homologyMap_comp]

lemma map_ht (j : ℤ) {f g : BasedMap X Y}
    (h : f.hom.HomotopicRel g.hom {X.point}) : map A j f = map A j g := by
  obtain ⟨D⟩ := h
  let P : P202Specs.RelativeSingularChains.Pair := ⟨X.space,{X.point}⟩
  let R : P202Specs.RelativeSingularChains.Pair := ⟨Y.space,{Y.point}⟩
  let i (k : BasedMap X Y) : P ⟶ R :=
    ⟨TopCat.ofHom k.hom,by rintro _ rfl; exact k.point_eq⟩
  have Ht : P202Specs.PrismHomotopy.PairHomotopy (i f) (i g) :=
    ⟨D.toHomotopy, by
      rintro t ⟨x,hx⟩
      exact (D.eq_fst t hx).trans ((congrArg f (show x = X.point from hx)).trans f.point_eq)⟩
  exact ((Ordinary.homotopy A).2 Ht j).1

abbrev rel (j : ℤ) (f : BasedMap X Y) := ((cov A).obj (coneSeq f).X₃).homology j

lemma ses (f : BasedMap X Y) : DegreewiseShortExact ((coneSeq f).map (cov A)) :=
  (Ordinary.coneExact f A).1.1

def δ (j : ℤ) (f : BasedMap X Y) : rel A (j+1) f ⟶ H A j Y :=
  connecting (ses A f) (j+1) j (by simp)

def proj (j : ℤ) (f : BasedMap X Y) : rel A j f ⟶ H A j (suspension X) :=
  onChain A j (Ordinary.coneProjection f)

lemma proj_iso (j : ℤ) (f : BasedMap X Y)
    (hx : Nonempty (Spaces.basedCells X)) (hy : Nonempty (Spaces.basedCells Y)) :
    IsIso (proj A j f) := by
  obtain ⟨p,q,hp,hq,k⟩ := Ordinary.cones.{u,u} f hx hy
  have ep : p = Cofiber.boundary f := by
    apply BasedMap.ext
    exact Cofiber.coneInd f (P := fun z => p z = Cofiber.boundary f z) hp.1 hp.2
  have eq : q = Ordinary.coneProjection f := by
    apply (cancel_epi (cokernel.π (push (coneInclusion f)))).mp
    change (coneSeq f).g ≫ q = (coneSeq f).g ≫ _
    rw [hq,ep,Ordinary.coneProjection_eq]
  have h := (k A).2.1
  rw [eq] at h
  unfold proj onChain
  infer_instance

lemma δ_iso (j : ℤ) (X : CW.{u}) : IsIso (δ A j (BasedMap.id X.val)) := by
  obtain ⟨_,_,h⟩ := Ordinary.suspensionIso X.val X.property.2 A
  exact (h j).1

lemma cone_square {W : BasedSpace.{u}} (j : ℤ)
    (f : BasedMap X Y) (g : BasedMap Z W) (i : BasedMap X Z) (k : BasedMap Y W)
    (h : ∀ x, k (f x) = g (i x)) :
    ∃ l : rel A (j+1) f ⟶ rel A (j+1) g,
      δ A j f ≫ map A j k = l ≫ δ A j g ∧
      l ≫ proj A (j+1) g = proj A (j+1) f ≫ map A (j+1) (suspMap i) := by
  obtain ⟨c,φ,_,_,h₁,_,h₃⟩ := Ordinary.coneMaps f g i k h
  refine ⟨onChain A (j+1) φ.τ₃,?_,?_⟩
  · have e := HomologySequence.δ_naturality ((cov A).mapShortComplex.map φ)
      (shortExact_of_degreewise_shortExact _ (ses A f))
      (shortExact_of_degreewise_shortExact _ (ses A g)) (j+1) j (by simp)
    change δ A j f ≫ onChain A j φ.τ₁ = onChain A (j+1) φ.τ₃ ≫ δ A j g at e
    rw [h₁] at e
    exact e
  · have e := h₃ _ _ _ _ (Ordinary.coneBoundary f) (Ordinary.coneBoundary g)
      (Ordinary.coneProjection_eq f) (Ordinary.coneProjection_eq g)
    unfold proj map onChain
    rw [← homologyMap_comp,← homologyMap_comp,← Functor.map_comp,← Functor.map_comp,e]

def shiftIso (j : ℤ) (X : CW.{u}) :
    H A j X.val ≅ H A (j+1) (suspension X.val) :=
  letI := δ_iso A j X
  letI := proj_iso A (j+1) (BasedMap.id X.val) X.property.2 X.property.2
  (asIso (δ A j (BasedMap.id X.val))).symm ≪≫ asIso (proj A (j+1) (BasedMap.id X.val))

lemma δ_shift (j : ℤ) (X : CW.{u}) :
    δ A j (BasedMap.id X.val) ≫ (shiftIso A j X).hom =
      proj A (j+1) (BasedMap.id X.val) := by
  have := δ_iso A j X
  change δ A j _ ≫ inv (δ A j (BasedMap.id X.val)) ≫ _ = _
  rw [IsIso.hom_inv_id_assoc]
  rfl

lemma shift_nat (j : ℤ) {X Y : CW.{u}} (f : BasedMap X.val Y.val) :
    map A j f ≫ (shiftIso A j Y).hom =
      (shiftIso A j X).hom ≫ map A (j+1) (suspMap f) := by
  have := δ_iso A j X
  obtain ⟨l,h,k⟩ := cone_square A j (BasedMap.id X.val) (BasedMap.id Y.val) f f (fun _ => rfl)
  apply (cancel_epi (δ A j (BasedMap.id X.val))).mp
  rw [← Category.assoc,h,Category.assoc,δ_shift,← Category.assoc,δ_shift,k]

/-- The positive boundary-of-a-lift convention identifies the connecting
map with inverse suspension followed by the attaching map. -/
lemma δ_formula (j : ℤ) {X Y : CW.{u}} (f : BasedMap X.val Y.val) :
    δ A j f = proj A (j+1) f ≫ (shiftIso A j X).inv ≫ map A j f := by
  obtain ⟨l,h,k⟩ := cone_square A j (BasedMap.id X.val) f (BasedMap.id X.val) f (fun _ => rfl)
  have hi : suspMap (BasedMap.id X.val) = BasedMap.id _ := by
    apply BasedMap.ext
    exact Cofiber.susInd X.val (P := fun z => suspMap (BasedMap.id X.val) z = z) (fun _ _ => rfl)
  rw [hi,map_id,Category.comp_id] at k
  have := proj_iso A (j+1) (BasedMap.id X.val) X.property.2 X.property.2
  have he : IsIso (l ≫ proj A (j+1) f) := by rw [k]; infer_instance
  have := proj_iso A (j+1) f X.property.2 Y.property.2
  have := IsIso.of_isIso_comp_right l (proj A (j+1) f)
  apply (cancel_epi l).mp
  rw [← h,← Category.assoc,k,← δ_shift,Category.assoc,Iso.hom_inv_id_assoc]

def graded : Homology.GradedFunctor.{u} where
  H j X := AddCommGrpCat.of (H A j X.val)
  push j {_ _} f := (map A j f).hom.toAddMonoidHom
  identity j X := by
    apply AddMonoidHom.ext
    intro a
    exact ConcreteCategory.congr_hom (map_id A j X.val) a
  composition j {_ _ _} f g := by
    apply AddMonoidHom.ext
    intro a
    exact ConcreteCategory.congr_hom (map_comp A j f g) a
  homotopy j {_ _} f g h := by
    apply AddMonoidHom.ext
    intro a
    exact ConcreteCategory.congr_hom (map_ht A j h) a
  reduced j X h := by
    have e : BasedMap.id X.val = .const X.val X.val := BasedMap.ext fun _ => h.elim _ _
    have k := map_id A j X.val
    rw [e] at k
    unfold map onChain at k
    rw [Ordinary.push_const,Functor.map_zero,homologyMap_zero] at k
    exact ⟨fun a b => (ConcreteCategory.congr_hom k a).symm.trans
      (ConcreteCategory.congr_hom k b)⟩
  shift j X _ := (shiftIso A j X).toLinearEquiv.toAddEquiv
  natural j {_ _} f _ _ a := ConcreteCategory.congr_hom (shift_nat A j f) a

abbrev quotientMap (j : ℤ) (f : BasedMap X Y) :
    H A j (mappingCone f) ⟶ rel A j f := onChain A j (coneSeq f).g

lemma quotient_proj (j : ℤ) (f : BasedMap X Y) :
    quotientMap A j f ≫ proj A j f = map A j (collapse f) := by
  unfold quotientMap proj map onChain
  rw [← homologyMap_comp,← Functor.map_comp,Ordinary.coneProjection_eq]
  rfl

def desuspend (j : ℤ) {X Y : CW.{u}} (f : BasedMap X.val Y.val) :
    rel A (j+1) f ≅ H A j X.val :=
  letI := proj_iso A (j+1) f X.property.2 Y.property.2
  asIso (proj A (j+1) f) ≪≫ (shiftIso A j X).symm

def modelIso (j : ℤ) {X Y C : CW.{u}} {f : BasedMap X.val Y.val} (D : ConeModel f C) :
    H A j C.val ≅ H A j (mappingCone f) where
  hom := map A j D.toCone
  inv := map A j D.fromCone
  hom_inv_id := by rw [← map_comp,map_ht A j D.left,map_id]
  inv_hom_id := by rw [← map_comp,map_ht A j D.right,map_id]

lemma boundary_formula (j : ℤ) {X Y C : CW.{u}} {f : BasedMap X.val Y.val} (D : ConeModel f C)
    (s : IsObject (suspension X.val)) (a : H A (j+1) C.val) :
    Homology.boundary (graded A) j D s a =
      (desuspend A j f).hom (quotientMap A (j+1) f ((modelIso A (j+1) D).hom a)) := by
  change (shiftIso A j X).inv (map A (j+1) ((collapse f).comp D.toCone) a) =
    (shiftIso A j X).inv (proj A (j+1) f (quotientMap A (j+1) f (map A (j+1) D.toCone a)))
  rw [map_comp,← quotient_proj]
  rfl

lemma transport {M N R : ModuleCat.{u} ℤ} {B C D : Type u}
    [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
    (f : M ⟶ N) (g : N ⟶ R) (ex : Function.Exact f g)
    (a : M ≃+ B) (b : N ≃+ C) (c : R ≃+ D) (i : B →+ C) (k : C →+ D)
    (l : ∀ x, i (a x) = b (f x)) (r : ∀ y, k (b y) = c (g y)) :
    Cohomology.ExactAt i k := by
  intro y
  obtain ⟨z,rfl⟩ := b.surjective y
  rw [r,map_eq_zero_iff c c.injective,ex z]
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨a x,l x⟩
  · rintro ⟨w,hw⟩
    obtain ⟨x,rfl⟩ := a.surjective w
    exact ⟨x,b.injective ((l x).symm.trans hw)⟩

lemma cofiber (j : ℤ) {X Y C : CW.{u}} (f : BasedMap X.val Y.val) (D : ConeModel f C)
    (s : IsObject (suspension X.val)) :
    let T := graded A
    let i := D.fromCone.comp (coneInclusion f)
    Cohomology.ExactAt (T.push j f) (T.push j (X := Y) (Y := C) i) ∧
    Cohomology.ExactAt (T.push (j+1) (X := Y) (Y := C) i) (Homology.boundary T j D s) ∧
    Cohomology.ExactAt (Homology.boundary T j D s) (T.push j f) := by
  let h := shortExact_of_degreewise_shortExact _ (ses A f)
  let a := (desuspend A j f).toLinearEquiv.toAddEquiv
  let b := fun n => (modelIso A n D).symm.toLinearEquiv.toAddEquiv
  let T := graded A
  let i := D.fromCone.comp (coneInclusion f)
  have hf (z : rel A (j+1) f) : T.push j f (a z) = δ A j f z := by
    rw [δ_formula]
    rfl
  have hi (n : ℤ) (z : H A n Y.val) :
      T.push n (X := Y) (Y := C) i z = b n (map A n (coneInclusion f) z) :=
    ConcreteCategory.congr_hom (map_comp A n (coneInclusion f) D.fromCone) z
  have hd (z : H A (j+1) (mappingCone f)) :
      Homology.boundary T j D s (b (j+1) z) = a (quotientMap A (j+1) f z) := by
    rw [boundary_formula]
    exact congrArg (fun v => a (quotientMap A (j+1) f v))
      (ConcreteCategory.congr_hom (modelIso A (j+1) D).inv_hom_id z)
  refine ⟨transport (δ A j f) (map A j (coneInclusion f)) ?_ a (AddEquiv.refl _)
      (b j) _ _ hf (hi j),
    transport (map A (j+1) (coneInclusion f)) (quotientMap A (j+1) f) ?_
      (AddEquiv.refl _) (b (j+1)) a _ _ (hi (j+1)) hd,
    transport (quotientMap A (j+1) f) (δ A j f) ?_ (b (j+1)) a (AddEquiv.refl _) _ _ hd hf⟩
  · exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      (h.homology_exact₁ (j+1) j (by simp))
  · exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      (h.homology_exact₂ (j+1))
  · exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      (h.homology_exact₃ (j+1) j (by simp))

open scoped DirectSum Classical in
lemma sum_bijective {J : Type u} (V : J → ModuleCat.{u} ℤ) (W : ModuleCat.{u} ℤ)
    (p : ∀ i, V i ⟶ W) (h : IsIso (Sigma.desc p)) :
    Function.Bijective (DirectSum.toAddMonoid (β := fun i => V i)
      (fun i => (p i).hom.toAddMonoidHom)) := by
  let L := ModuleCat.coproductCoconeIsColimit V
  let e := L.coconePointUniqueUpToIso (coproductIsCoproduct V)
  let b := (e ≪≫ asIso (Sigma.desc p)).toLinearEquiv.toAddEquiv
  suffices DirectSum.toAddMonoid (β := fun i => V i)
      (fun i => (p i).hom.toAddMonoidHom) = b.toAddMonoidHom by
    rw [this]
    exact b.bijective
  apply DirectSum.addHom_ext
  intro i x
  rw [DirectSum.toAddMonoid_of]
  have fac : (ModuleCat.coproductCocone V).inj i ≫ e.hom = Sigma.ι V i :=
    L.comp_coconePointUniqueUpToIso_hom (coproductIsCoproduct V) ⟨i⟩
  have eq : (ModuleCat.coproductCocone V).inj i ≫ e.hom ≫ Sigma.desc p = p i := by
    rw [← Category.assoc,fac,Sigma.ι_comp_desc]
  exact (ConcreteCategory.congr_hom eq x).symm

def theory : Homology.Theory.{u} where
  toGradedFunctor := graded A
  cofiber j {_ _ _} f D s := cofiber A j f D s
  wedge j {_J} X _w := sum_bijective (fun i => H A j (X i).val) _
    (fun i => map A j (wedgeInclusion (fun k => (X k).val) i))
    (Ordinary.wedges _ (fun i => (X i).property.2) A j).1

theorem ordinaryTheory :
    ordinaryModel A (theory A) (fun _ _ => AddEquiv.refl _) := by
  refine ⟨fun _ _ _ _ _ => rfl,?_⟩
  intro X s
  refine ⟨Ordinary.coneProjection (BasedMap.id X.val),ses A _,Ordinary.coneProjection_eq _,
    fun j => ⟨δ_iso A j X,fun z => ?_⟩⟩
  exact ConcreteCategory.congr_hom (δ_shift A j X) z

end IndexGeometry.TOP05.EMAssembly.Singular
noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite AlgebraicTopology
open JointGeometry.Spectra.Specs
open scoped Simplicial unitInterval
namespace IndexGeometry.TOP05.EMAssembly.Moore
open LinearizeSpec Linearize.Chains
open OrdinarySpec (sing red cov)
open P202Specs.RelativeSingularChains (Pair inclusion projection projection_map)
open SingularMoore (SM M forgetN)
universe u
variable (A : Type u) [AddCommGroup A]
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000

abbrev K (X : BasedSpace.{u}) := TopCat.toSSet.obj X.space
def base (X : BasedSpace.{u}) : pt ⟶ K X :=
  SSet.const (TopCat.toSSetObj₀Equiv.symm X.point)
abbrev pair (X : BasedSpace.{u}) : Pair := ⟨X.space,{X.point}⟩
abbrev π (X : BasedSpace.{u}) : sing.obj X.space ⟶ red X := projection sing (pair X)
def const (X : BasedSpace.{u}) : X.space ⟶ X.space := TopCat.const X.point

lemma base_const (X : BasedSpace.{u}) : TopCat.toSSet.map (const X) =
    collapse (K X) ≫ base X := by
  rfl

def sec (X : BasedSpace.{u}) : red X ⟶ sing.obj X.space :=
  cokernel.desc (inclusion sing (pair X)) (𝟙 _ - sing.map (const X)) (by
    have e : (pair X).inclusion ≫ const X = (pair X).inclusion := by
      ext x
      exact (show x.val = X.point from x.property).symm
    unfold P202Specs.RelativeSingularChains.inclusion
    rw [Preadditive.comp_sub,Category.comp_id,← Functor.map_comp,e,sub_self])

lemma π_sec (X : BasedSpace.{u}) : π X ≫ sec X = 𝟙 _ - sing.map (const X) :=
  cokernel.π_desc _ _ _

lemma sec_π (X : BasedSpace.{u}) : sec X ≫ π X = 𝟙 _ := by
  let c : X.space ⟶ (pair X).sub := TopCat.const ⟨X.point,rfl⟩
  have e : const X = c ≫ (pair X).inclusion := rfl
  have h : sing.map (pair X).inclusion ≫ π X = 0 := cokernel.condition (inclusion sing (pair X))
  rw [← cancel_epi (π X),← Category.assoc,π_sec,Preadditive.sub_comp,Category.id_comp,
    e,Functor.map_comp,Category.assoc,h,comp_zero,sub_zero,Category.comp_id]

def absolute (n : ℕ) : Ordinary.R.{u} ⋙ extZ ⋙ coeffH A n ≅ fullFunctor A ⋙ simpH n :=
  Functor.isoWhiskerLeft Ordinary.R (Functor.isoWhiskerRight (switchIso A) (HZ n)) ≪≫
  Functor.isoWhiskerLeft (Ordinary.R ⋙ TN A) (homologyExt n) ≪≫
  Functor.isoWhiskerRight (tensorAlt A) (HN n)

abbrev sums (X : BasedSpace.{u}) := Linearize.Real.moduleSums A (base X)

def reduced (X : BasedSpace.{u}) (n : ℕ) :
    Singular.H A n X ≅ (simpH n).obj (sums A X) := by
  refine isoOnSplittings ((absolute A n).app (K X))
    ((coeffH A n).map (sec X)) ((coeffH A n).map (π X))
    ((simpH n).map (sectionMap A (base X))) ((simpH n).map (project A (base X))) ?_ ?_ ?_
  · rw [← Functor.map_comp,sec_π,CategoryTheory.Functor.map_id]
    rfl
  · rw [← Functor.map_comp,section_project,CategoryTheory.Functor.map_id]
  · erw [← Functor.map_comp,← Functor.map_comp,π_sec,project_section,
      Functor.map_sub,Functor.map_sub,CategoryTheory.Functor.map_id,CategoryTheory.Functor.map_id,
      Preadditive.sub_comp,Preadditive.comp_sub]
    erw [Category.id_comp]
    exact congrArg (_ - ·) ((absolute A n).hom.naturality (TopCat.toSSet.map (const X)))

variable {X Y : BasedSpace.{u}}
abbrev smap (f : BasedMap X Y) := TopCat.toSSet.map (TopCat.ofHom f.hom)

def sumsMap (f : BasedMap X Y) : sums A X ⟶ sums A Y :=
  sectionMap A (base X) ≫ (fullFunctor A).map (smap f) ≫ project A (base Y)

lemma sumsMap_apply (f : BasedMap X Y) (n : SimplexCategoryᵒᵖ)
    (v : SumAt A (star (base X) n)) :
    (sumsMap A f).app n v =
      push A (star (base X) n) (star (base Y) n) ((smap f).app n) v := by
  have h : (smap f).app n (star (base X) n) = star (base Y) n := by
    apply (TopCat.toSSetObjEquiv Y.space n).injective
    ext t
    exact f.point_eq
  change proj A (star (base Y) n) (Finsupp.mapDomain ((smap f).app n)
    (incl A (star (base X) n) v)) = _
  induction v using Finsupp.induction with
  | zero => simp
  | single_add i a v _ _ ih =>
    erw [map_add,Finsupp.mapDomain_add,map_add,map_add,ih,← Linearize.symbol_ne A _ _ i.property,
      Linearize.push_symbol A _ _ _ h, incl_symbol,Finsupp.mapDomain_sub,
      Finsupp.mapDomain_single,Finsupp.mapDomain_single,h]
    rw [map_sub]; simp [proj]; rfl

private lemma compose_nat {B C D E F G H JJ : Mod.{u}} (i : B ⟶ C) (j : C ⟶ D)
    (k : D ⟶ E) (l : F ⟶ G) (m : G ⟶ H) (n : H ⟶ JJ)
    (a : B ⟶ F) (b : C ⟶ G) (c : D ⟶ H) (d : E ⟶ JJ)
    (h : a ≫ l = i ≫ b) (g : b ≫ m = j ≫ c) (r : c ≫ n = k ≫ d) :
    a ≫ l ≫ m ≫ n = (i ≫ j ≫ k) ≫ d := by
  rw [← Category.assoc,h,Category.assoc,← Category.assoc b,g,Category.assoc,r]
  simp only [Category.assoc]

lemma red_nat (f : BasedMap X Y) (n : ℕ) :
    Singular.map A n f ≫ (reduced A Y n).hom =
      (reduced A X n).hom ≫ (simpH n).map (sumsMap A f) := by
  have ep : π X ≫ OrdinarySpec.push f = sing.map (TopCat.ofHom f.hom) ≫ π Y :=
    projection_map sing (P := pair X) (Q := pair Y)
      ⟨TopCat.ofHom f.hom,by rintro _ rfl; exact f.point_eq⟩
  have ec : const X ≫ TopCat.ofHom f.hom = TopCat.ofHom f.hom ≫ const Y := by
    ext x
    exact f.point_eq
  have es : OrdinarySpec.push f ≫ sec Y = sec X ≫ sing.map (TopCat.ofHom f.hom) := by
    erw [← cancel_epi (π X),← Category.assoc,ep,Category.assoc,π_sec,← Category.assoc,
      π_sec, Preadditive.sub_comp,Preadditive.comp_sub,Category.id_comp,Category.comp_id,
      ← Functor.map_comp,← Functor.map_comp,ec]
  have eq : (fullFunctor A).map (smap f) ≫ project A (base Y) =
      project A (base X) ≫ sumsMap A f := by
    ext n v
    change proj A (star (base Y) n) (Finsupp.mapDomain ((smap f).app n)
      (show (K X).obj n →₀ A from v)) =
      (sumsMap A f).app n (proj A (star (base X) n) v)
    induction (show (K X).obj n →₀ A from v) using Finsupp.induction with
    | zero => simp
    | single_add i a v _ _ ih =>
      erw [Finsupp.mapDomain_add,map_add,map_add,map_add,ih,Finsupp.mapDomain_single,
        proj,Finsupp.liftAddHom_apply_single,proj,Finsupp.liftAddHom_apply_single,
        sumsMap_apply,sumsMap_apply]
      exact congrArg (· + _) (Linearize.push_symbol A (star (base X) n) (star (base Y) n) ((smap f).app n)
        (by apply (TopCat.toSSetObjEquiv Y.space n).injective; ext t; exact f.point_eq) i a).symm
  let H := coeffH A n
  let G := simpH n
  let e := (absolute A n).hom
  change H.map (OrdinarySpec.push f) ≫ H.map (sec Y) ≫ e.app (K Y) ≫ G.map (project A (base Y)) =
    (H.map (sec X) ≫ e.app (K X) ≫ G.map (project A (base X))) ≫ G.map (sumsMap A f)
  have nat : H.map (sing.map (TopCat.ofHom f.hom)) ≫ e.app (K Y) =
      e.app (K X) ≫ G.map ((fullFunctor A).map (smap f)) := e.naturality (smap f)
  have l := congrArg H.map es
  have r := congrArg G.map eq
  rw [H.map_comp,H.map_comp] at l
  rw [G.map_comp,G.map_comp] at r
  exact compose_nat _ _ _ _ _ _ _ _ _ _ l nat r

abbrev mH (X : BasedSpace.{u}) (n : ℕ) := (M.obj (sums A X)).homology n

def mooreIncl (X : BasedSpace.{u}) (n : ℕ) : mH A X n ≅ (simpH n).obj (sums A X) :=
  let e := DoldKan.homotopyEquivNormalizedMooreComplexAlternatingFaceMapComplex
    (Y := sums A X)
  letI := e.quasiIso_hom
  asIso (homologyMap e.hom n)

def ordinaryIso (X : BasedSpace.{u}) (n : ℕ) : mH A X n ≅ Singular.H A n X :=
  mooreIncl A X n ≪≫ (reduced A X n).symm

lemma ordinary_nat (f : BasedMap X Y) (n : ℕ) :
    homologyMap (M.map (sumsMap A f)) n ≫ (ordinaryIso A Y n).hom =
      (ordinaryIso A X n).hom ≫ Singular.map A n f := by
  have h : homologyMap (M.map (sumsMap A f)) n ≫ (mooreIncl A Y n).hom =
      (mooreIncl A X n).hom ≫ (simpH n).map (sumsMap A f) :=
    (Functor.whiskerRight (inclusionOfMooreComplex Mod) (HN n)).naturality (sumsMap A f)
  have k := red_nat A f n
  apply (cancel_mono (reduced A Y n).hom).mp
  simp only [ordinaryIso,Iso.trans_hom,Iso.symm_hom,Category.assoc,Iso.inv_hom_id,
    Category.comp_id,k,Iso.inv_hom_id_assoc,h]

open OrientedSphereModel (Δ)
abbrev RX (X : BasedSpace.{u}) := realization (K X) (base X)
open KTheoryFoundations.TopologyModelSpec (vertex)

lemma vertex_eq (X : BasedSpace.{u}) : (RX X).point =
    vertex (TopCat.toSSetObj₀Equiv.symm X.point) := by
  let a := TopCat.toSSetObj₀Equiv.symm X.point
  let p : pt ⟶ K X := SSet.yonedaEquiv.symm a
  have hp : p = base X := by
    apply SSet.yonedaEquiv.injective
    unfold p
    rw [Equiv.apply_symm_apply]
    rfl
  change (realization (K X) (base X)).point = SSet.toTop.map p default
  rw [← hp]
  let n := op ⦋0⦌
  let t : Δ n := Classical.ofNonempty
  let v : pt.obj n := Classical.ofNonempty
  have h := congrArg (fun (g : pt ⟶ TopCat.toSSet.obj (SSet.toTop.obj (K X))) => TopCat.toSSetObjEquiv (SSet.toTop.obj (K X)) n
    (g.app n v) t) (sSetTopAdj.unit.naturality p)
  rw [← OrientedSphereModel.simplex_star p n t]
  exact h.trans (congrArg (SSet.toTop.map p) (Subsingleton.elim _ _))

lemma counit_eval (X : BasedSpace.{u}) (n : SimplexCategoryᵒᵖ) (v : (K X).obj n) (t : Δ n) :
    sSetTopAdj.counit.app X.space (atSimplex (K X) n v t) =
      TopCat.toSSetObjEquiv X.space n v t :=
  congrArg (fun (g : K X ⟶ K X) => TopCat.toSSetObjEquiv X.space n (g.app n v) t)
    (sSetTopAdj.right_triangle_components X.space)

def ε (X : BasedSpace.{u}) : BasedMap (RX X) X :=
  ⟨(sSetTopAdj.counit.app X.space).hom,by
    obtain ⟨_,_,f,h,_⟩ := Cellular.basedApproximation X
    change (sSetTopAdj.counit.app X.space).hom (RX X).point = _
    rw [vertex_eq,← h]
    exact f.point_eq⟩

lemma approx (X : Cohomology.CW.{u}) :
    ∃ g : BasedMap X.val (RX X.val),
      (g.comp (ε X.val)).hom.HomotopicRel (BasedMap.id _).hom {(RX X.val).point} ∧
      ((ε X.val).comp g).hom.HomotopicRel (BasedMap.id _).hom {X.val.point} := by
  have c : Nonempty (Spaces.basedCells (RX X.val)) := by
    obtain ⟨d⟩ := (Cellular.basedApproximation X.val).2.1
    refine ⟨d.val,?_⟩
    rw [vertex_eq]
    exact d.property
  exact Cellular.basedWhitehead _ _ c.some X.property.2.some (ε X.val)
    (Cellular.singularCounit.1 X.val.space).2
end IndexGeometry.TOP05.EMAssembly.Moore
noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite AlgebraicTopology
open JointGeometry.Spectra.Specs
open scoped Simplicial unitInterval
namespace IndexGeometry.TOP05.EMAssembly.Moore
open LinearizeSpec Linearize.Chains
open OrdinarySpec (sing red cov)
open P202Specs.RelativeSingularChains (Pair inclusion projection projection_map)
open SingularMoore (SM M forgetN)
universe u
variable (A : Type u) [AddCommGroup A]
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000
open TopologicalSpace OrthogonalSpec
open private intoK from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SpaceBridge
variable {X Y : BasedSpace.{u}}

def linF (f : BasedMap X Y) : BasedMap (linear A X) (linear A Y) :=
  Linearize.linearMap A (X:=X) (Y:=Y) f f.hom.continuous f.point_eq

lemma pi_cancel (f : BasedMap X Y) (g : BasedMap Y X)
    (h : (g.comp f).hom.HomotopicRel (BasedMap.id X).hom {X.point}) (n : ℕ) :
    Function.LeftInverse (Linearize.onPi (linF A g) n) (Linearize.onPi (linF A f) n) := by
  rintro ⟨a⟩
  obtain ⟨H⟩ := h
  apply Quotient.sound
  change GenLoop.Homotopic (mapLoop (linF A g) (mapLoop (linF A f) a)) a
  let F : X → I → X := fun x t => H (t,x)
  have hb : ∀ t, F X.point t = X.point := fun t => (H.eq_fst t rfl).trans (g.comp f).point_eq
  have h0 : ∀ t, push A X.point X.point (fun x => F x 0) (a t) =
      mapLoop (linF A g) (mapLoop (linF A f) a) t := by
    intro t
    rw [show (fun x => F x 0) = g ∘ f from funext H.map_zero_left]
    exact (push_twice A (X:=X) (Y:=Y) (Z:=X) f g f.point_eq g.point_eq _).symm
  refine ⟨{ toFun := fun p => push A X.point X.point (fun x => F x p.1) (a p.2)
            continuous_toFun := ?_
            map_zero_left := h0
            map_one_left := ?_
            prop' := ?_ }⟩
  · have hc := push_param A (X:=X) (Y:=X) F (H.continuous.comp continuous_swap) hb
    exact @Continuous.comp _ _ _ _ (compactlyGenerated.{u} (linear A X × I)) _ _ _ hc
      (intoK ((a.val.continuous.comp continuous_snd).prodMk continuous_fst))
  · intro t
    obtain ⟨w,hw⟩ := Linearize.eval_surjective A X.point (a t)
    change push A X.point X.point _ (a t) = (a t : SumAt A X.point)
    rw [← hw,Linearize.push_eval A X.point X.point (fun x => F x 1) (hb 1)]
    exact congrArg (fun z => evaluate A X.point ⟨w.1,z⟩) (funext fun i => H.map_one_left (w.2 i))
  · intro s t ht
    refine Eq.trans ?_ (h0 t)
    change push A X.point X.point (fun x => F x s) (a t) = _
    rw [GenLoop.boundary a t ht]
    exact (map_zero (push A X.point X.point (fun x => F x s))).trans (map_zero (push A X.point X.point (fun x => F x 0))).symm

def piApprox (X : Cohomology.CW.{u}) (n : ℕ) :
    Spaces.pi n (linear A (RX X.val)) ≃ Spaces.pi n (linear A X.val) :=
  Equiv.ofBijective (Linearize.onPi (linF A (ε X.val)) n) (by
    obtain ⟨g,l,r⟩ := approx X
    exact ⟨(pi_cancel A _ _ l n).injective,(pi_cancel A _ _ r n).surjective⟩)

open Linearize.Real
def toPi (X : Cohomology.CW.{u}) (n : ℕ) :
    (mH A X.val n : Type u) ≃ Spaces.pi n (linear A X.val) :=
  (comparison_cycles A (base X.val) n).choose.symm.trans
    ((piReal A (base X.val) n).symm.trans (piApprox A X n))

def repLoop (X : BasedSpace.{u}) (n : ℕ) (z : (moore A (base X)).cycles n) :
    CubicalLoop n (realizedSpace A (base X)) :=
  SingularMoore.loopOf (singularModel A (base X)) (Linearize.Simplex.chart n)
    Linearize.Simplex.chart_boundary (cyclesMap (M.map (unitMap A (base X))) n z)

lemma toPi_apply (X : Cohomology.CW.{u}) (n : ℕ) (z : (moore A (base X.val)).cycles n) :
    toPi A X n ((moore A (base X.val)).homologyπ n z) =
      ⟦mapLoop (linF A (ε X.val)) (mapLoop (fromReal A (base X.val)) (repLoop A X.val n z))⟧ := by
  let p := base X.val
  have h := (comparison_cycles A p n).choose_spec.2 z (repLoop A X.val n z)
    (fun t => eval_unit A p n z (Linearize.Simplex.chart n t))
  unfold toPi
  rw [← h,Equiv.trans_apply,Equiv.symm_apply_apply]
  rfl

lemma push_comp {U V W : Type u} (x : U) (y : V) (z : W) (f : U → V) (g : V → W)
    (hf : f x = y) (hg : g y = z) (v : SumAt A x) :
    push A y z g (push A x y f v) = push A x z (g ∘ f) v := by
  obtain ⟨w,rfl⟩ := Linearize.eval_surjective A x v
  rw [Linearize.push_eval A x y f hf,Linearize.push_eval A y z g hg,
    Linearize.push_eval A x z (g ∘ f) (by simp [hf,hg])]
  rfl

def ev (X : BasedSpace.{u}) (n : SimplexCategoryᵒᵖ) (t : OrientedSphereModel.Δ n)
    (v : (K X).obj n) : X := TopCat.toSSetObjEquiv X.space n v t

lemma ev_base (X : BasedSpace.{u}) (n : SimplexCategoryᵒᵖ) (t : OrientedSphereModel.Δ n) :
    ev X n t (star (base X) n) = X.point := rfl

def repX (X : BasedSpace.{u}) (n : ℕ) (z : (moore A (base X)).cycles n) :=
  mapLoop (linF A (ε X)) (mapLoop (fromReal A (base X)) (repLoop A X n z))

lemma repX_apply (X : BasedSpace.{u}) (n : ℕ) (z : (moore A (base X)).cycles n) (t) :
    repX A X n z t =
      push A (star (base X) (op ⦋n⦌)) X.point (ev X _ (Linearize.Simplex.chart n t))
        (forgetN (sums A X) n ((moore A (base X)).iCycles n z)) := by
  let p := base X
  let m := op ⦋n⦌
  let s := Linearize.Simplex.chart n t
  let v := forgetN (sums A X) n ((moore A p).iCycles n z)
  have h : repLoop A X n z t = sheet A p m s v := eval_unit A p n z s
  change push A (RX X).point X.point (ε X) (Linearize.comparison A p (repLoop A X n z t)) = _
  rw [h,sheet,Linearize.comparison_apply]
  refine (push_comp A (star p m) (RX X).point X.point (fun a => atSimplex (K X) m a s)
    (ε X) (OrientedSphereModel.simplex_star p m s) (ε X).point_eq v).trans ?_
  exact congrArg (fun f => push A (star p m) X.point f v)
    (funext fun a => counit_eval X m a s)

lemma repX_nat (f : BasedMap X Y) (n : ℕ) (z : (moore A (base X)).cycles n) :
    repX A Y n (cyclesMap (M.map (sumsMap A f)) n z) =
      mapLoop (linF A f) (repX A X n z) := by
  apply GenLoop.ext
  intro t
  change repX A Y n _ t = push A X.point Y.point f (repX A X n z t)
  rw [repX_apply,repX_apply,← ConcreteCategory.comp_apply (cyclesMap _ _),cyclesMap_i,
    ConcreteCategory.comp_apply,forgetN_map,sumsMap_apply]
  let m := op ⦋n⦌
  let s := Linearize.Simplex.chart n t
  have hb : (smap f).app m (star (base X) m) = star (base Y) m := by
    apply (TopCat.toSSetObjEquiv Y.space m).injective
    ext u
    exact f.point_eq
  let v := forgetN (sums A X) n ((moore A (base X)).iCycles n z)
  exact (push_comp A _ _ _ ((smap f).app m) (ev Y m s) hb (ev_base Y m s) v).trans
    (push_comp A _ _ _ (ev X m s) f (ev_base X m s) f.point_eq v).symm

lemma toPi_nat {X Y : Cohomology.CW.{u}} (f : BasedMap X.val Y.val) (n : ℕ)
    (x : mH A X.val n) :
    toPi A Y n (homologyMap (M.map (sumsMap A f)) n x) =
      Linearize.onPi (linF A f) n (toPi A X n x) := by
  obtain ⟨z,rfl⟩ := (ModuleCat.epi_iff_surjective ((M.obj (sums A X.val)).homologyπ n)).mp
    inferInstance x
  rw [← ConcreteCategory.comp_apply,homologyπ_naturality,ConcreteCategory.comp_apply,
    toPi_apply,toPi_apply]
  exact congrArg Quotient.mk'' (repX_nat A f n z)

def ordinaryPi (X : Cohomology.CW.{u}) (n : ℕ) :
    Spaces.pi n (linear A X.val) ≃ (Singular.H A n X.val : Type u) :=
  (toPi A X n).symm.trans (ordinaryIso A X.val n).toLinearEquiv.toEquiv

lemma ordinaryPi_nat {X Y : Cohomology.CW.{u}} (f : BasedMap X.val Y.val) (n : ℕ)
    (x : Spaces.pi n (linear A X.val)) :
    ordinaryPi A Y n (Linearize.onPi (linF A f) n x) =
      Singular.map A n f (ordinaryPi A X n x) := by
  obtain ⟨z,rfl⟩ := (toPi A X n).surjective x
  rw [← toPi_nat A (X:=X) (Y:=Y)]
  unfold ordinaryPi
  rw [Equiv.trans_apply,Equiv.trans_apply,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  exact ConcreteCategory.congr_hom (ordinary_nat A f n) z

lemma ordinaryPi_apply (X : Cohomology.CW.{u}) (n : ℕ)
    (g : BasedMap X.val (RX X.val))
    (h : (g.comp (ε X.val)).hom.HomotopicRel (BasedMap.id _).hom {(RX X.val).point})
    (a : CubicalLoop n (linear A X.val)) :
    ordinaryPi A X n ⟦a⟧ = (ordinaryIso A X.val n).hom
      ((comparison_cycles A (base X.val) n).choose
        ⟦mapLoop (toReal A (base X.val)) (mapLoop (linF A g) a)⟧) := by
  have e : (piApprox A X n).symm = (Linearize.onPi (linF A g) n : _ → _) := by
    funext x
    obtain ⟨y,rfl⟩ := (piApprox A X n).surjective x
    exact ((piApprox A X n).symm_apply_apply y).trans (pi_cancel A _ _ h n y).symm
  change (ordinaryIso A X.val n).hom ((comparison_cycles A (base X.val) n).choose
    (piReal A (base X.val) n ((piApprox A X n).symm ⟦a⟧))) = _
  rw [e]
  rfl

theorem ordinaryPi_add (X : Cohomology.CW.{u}) (n : ℕ) :
    PiComparison _ _ _ (ordinaryPi A X n) ∧ AdditiveOnLoops A X.val n _ (ordinaryPi A X n) := by
  obtain ⟨g,l,_⟩ := approx X
  let p := base X.val
  let f := toReal A p
  let k := linF A g
  let e := (comparison_cycles A p n).choose
  have ha := (comparison_cycles A p n).choose_spec.1
  constructor
  · intro j a b
    rw [ordinaryPi_apply A X n g l,ordinaryPi_apply A X n g l,ordinaryPi_apply A X n g l,← map_add]
    apply congrArg
    have h : GenLoop.Homotopic (mapLoop f (mapLoop k (GenLoop.transAt j a b)))
        (realizedSum A p (mapLoop f (mapLoop k a)) (mapLoop f (mapLoop k b))) := by
      erw [mapLoop_transAt k j a b,mapLoop_transAt f j _ _]
      exact realizedSum_trans A p j _ _
    exact (congrArg e (Quotient.sound h)).trans (ha _ _)
  · intro a b c hc
    rw [ordinaryPi_apply A X n g l,ordinaryPi_apply A X n g l,ordinaryPi_apply A X n g l,← map_add]
    apply congrArg
    have h : mapLoop f (mapLoop k c) =
        realizedSum A p (mapLoop f (mapLoop k a)) (mapLoop f (mapLoop k b)) := by
      apply GenLoop.ext
      intro t
      let u := push A X.val.point (RX X.val).point g
      exact (congrArg (Linearize.Real.lift A p) ((congrArg u (hc t)).trans (map_add u _ _))).trans
        (map_add _ _ _)
    exact (congrArg (fun d : CubicalLoop n (realizedSpace A p) => e ⟦d⟧) h).trans (ha _ _)
end IndexGeometry.TOP05.EMAssembly.Moore
noncomputable section
open CategoryTheory JointGeometry.Spectra.Specs HomotopicalAlgebra
open scoped MonoidalCategory
namespace IndexGeometry.TOP05.EMAssembly
open OrthogonalSpec OrthogonalComparison ConvolutionSpec TheoriesSpec LinearizeSpec
open Cohomology ExactSpec IndexGeometry.TOP05.Sequential SpaceBridge EMAssemblySpec
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

def targetIdentification (A : Type u) [AddCommGroup A] : Prop :=
  ∃ w : ∀ j X, groups (out A (space X)) j ≃+ ordinary A j X,
    ∀ j {X Y : CW.{u}} (f : BasedMap X.val Y.val) a,
      w j Y (inducedPi ((construction A).mapX (X := space X) (Y := space Y) f) j a) =
        Singular.map A j f (w j X a)

def stableAssembly (A : Type u) [AddCommGroup A] (P : Presentation.{u}) : Prop :=
  letI := P.model
  letI := P.strict
  ∃ (Q : Sp.{u}) (q : Q ⟶ coeff A), IsCofibrant Q ∧ orthWeak q ∧
    ∀ (X : CW.{u}), orthWeak (show Q ⊗ F₀ X ⟶ out A (space X) from
      fromDay A (space X) q (P.d Q (F₀ X)))

end IndexGeometry.TOP05.EMAssembly

noncomputable section
open CategoryTheory CategoryTheory.Limits JointGeometry.Spectra.Specs
open scoped unitInterval
namespace IndexGeometry.TOP05.EMAssembly.Stages
open OrthogonalSpec LinearizeSpec EMAssemblySpec SpaceBridge TheoriesSpec Moore ExactSpec
open Cohomology (CW IsObject)
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

theorem susCW (X : CW.{u}) : IsObject (suspension X.val) :=
  EMCellComparison.susp_object X

abbrev iter (X : CW.{u}) (n : ℕ) := (suspensionSpectrum X.val).stage n
lemma iterCW (X : CW.{u}) (n : ℕ) : IsObject (iter X n) := by
  induction n with
  | zero => exact X.property
  | succ n h => exact susCW ⟨iter X n,h⟩

abbrev stage (X : CW.{u}) (n : ℕ) : CW := ⟨iter X n,iterCW X n⟩
variable {X Y : CW.{u}}
abbrev iterMap (f : BasedMap X.val Y.val) (n : ℕ) : BasedMap (iter X n) (iter Y n) :=
  (TriangleSpec.freeMap (X:=space X) (Y:=space Y) f).hom.level n

variable (A : Type u) [AddCommGroup A]

lemma shift_exists (j : ℤ) (n : ℕ) :
    ∃ e : ∀ X : CW.{u}, Singular.H A j X.val ≅ Singular.H A (j+n) (iter X n),
      ∀ {X Y : CW.{u}} (f : BasedMap X.val Y.val),
        Singular.map A j f ≫ (e Y).hom = (e X).hom ≫ Singular.map A (j+n) (iterMap f n) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero,add_zero]
    exact ⟨fun X => Iso.refl _,fun {X Y} f => (Category.comp_id _).trans (Category.id_comp _).symm⟩
  | succ n ih =>
    obtain ⟨e,h⟩ := ih
    rw [Nat.cast_succ,← add_assoc]
    refine ⟨fun X => e X ≪≫ Singular.shiftIso A (j+n) (stage X n),?_⟩
    intro X Y f
    rw [Iso.trans_hom,Iso.trans_hom,← Category.assoc,h,Category.assoc,Category.assoc]
    exact congrArg ((e X).hom ≫ ·)
      (Singular.shift_nat A (j+n) (X:=stage X n) (Y:=stage Y n) (iterMap f n))

lemma desusp_exists (j : ℤ) (n k : ℕ) (hk : j + (n : ℤ) = (k : ℤ)) :
    ∃ e : ∀ X : CW.{u}, Singular.H A k (iter X n) ≃+ ordinary A j X,
      ∀ {X Y : CW.{u}} (f : BasedMap X.val Y.val) a,
        e Y (Singular.map A k (iterMap f n) a) = Singular.map A j f (e X a) := by
  rw [← hk]
  obtain ⟨e,h⟩ := shift_exists A j n
  refine ⟨fun X => (e X).symm.toLinearEquiv.toAddEquiv,?_⟩
  intro X Y f a
  have eq : Singular.map A (j+n) (iterMap f n) ≫ (e Y).inv = (e X).inv ≫ Singular.map A j f := by
    rw [← cancel_epi (e X).hom,← Category.assoc,← h,Category.assoc,Iso.hom_inv_id,
      Category.comp_id,Iso.hom_inv_id_assoc]
  exact ConcreteCategory.congr_hom eq a

lemma lin_square {R S T U : BasedSpace.{u}} (i : BasedMap R S) (g : BasedMap S U)
    (f : BasedMap R T) (k : BasedMap T U) (h : ∀ x, g (i x) = k (f x))
    (m : ℕ) (x : Spaces.pi m (linear A R)) :
    Linearize.onPi (linF A g) m (Linearize.onPi (linF A i) m x) =
      Linearize.onPi (linF A k) m (Linearize.onPi (linF A f) m x) := by
  obtain ⟨a,rfl⟩ := Quotient.mk_surjective x
  apply congrArg Quotient.mk'
  apply GenLoop.ext
  intro t
  refine (push_comp A R.point S.point U.point i g i.point_eq g.point_eq (a t)).trans ?_
  refine Eq.trans ?_ (push_comp A R.point T.point U.point f k f.point_eq k.point_eq (a t)).symm
  exact congrArg (fun v => push A R.point U.point v (a t)) (funext h)

abbrev lev (X : CW.{u}) (n : ℕ) := (F₀ X).val.level n
abbrev down (X : CW.{u}) (n : ℕ) : BasedMap (lev X n) (iter X n) :=
  (freeIso X).inv.hom.level n
abbrev up (X : CW.{u}) (n : ℕ) : BasedMap (iter X n) (lev X n) :=
  (freeIso X).hom.hom.level n

def normalize (X : CW.{u}) (n m : ℕ) :
    Spaces.pi m (linear A (lev X n)) ≃ Spaces.pi m (linear A (iter X n)) where
  toFun := Linearize.onPi (linF A (down X n)) m
  invFun := Linearize.onPi (linF A (up X n)) m
  left_inv := by
    apply pi_cancel
    have h : (up X n).comp (down X n) = BasedMap.id _ :=
      congrArg (fun g => g.hom.level n) (freeIso X).inv_hom_id
    rw [h]
    exact ContinuousMap.HomotopicRel.refl _
  right_inv := by
    apply pi_cancel
    have h : (down X n).comp (up X n) = BasedMap.id _ :=
      congrArg (fun g => g.hom.level n) (freeIso X).hom_inv_id
    rw [h]
    exact ContinuousMap.HomotopicRel.refl _

lemma normalize_nat (f : BasedMap X.val Y.val) (n m : ℕ) (x : Spaces.pi m (linear A (lev X n))) :
    normalize A Y n m (Linearize.onPi (linF A ((Fmap f).level n)) m x) =
      Linearize.onPi (linF A (iterMap f n)) m (normalize A X n m x) := by
  apply lin_square
  have h : restriction.map (Fmap f) ≫ (freeIso Y).inv =
      (freeIso X).inv ≫ TriangleSpec.freeMap (X:=space X) (Y:=space Y) f := by
    rw [← cancel_mono (freeIso Y).hom,Category.assoc,Iso.inv_hom_id,Category.comp_id,
      Category.assoc,freeIso_nat,Iso.inv_hom_id_assoc]
  intro t
  exact congrArg (fun g => g.hom.level n t) h

def homology (X : CW.{u}) (n m : ℕ) :
    Spaces.pi m (linear A (lev X n)) ≃ (Singular.H A m (iter X n) : Type u) :=
  (normalize A X n m).trans (ordinaryPi A (stage X n) m)

lemma homology_nat (f : BasedMap X.val Y.val) (n m : ℕ) (x : Spaces.pi m (linear A (lev X n))) :
    homology A Y n m (Linearize.onPi (linF A ((Fmap f).level n)) m x) =
      Singular.map A m (iterMap f n) (homology A X n m x) := by
  unfold homology
  rw [Equiv.trans_apply,normalize_nat]
  exact ordinaryPi_nat A (X:=stage X n) (Y:=stage Y n) _ _ _

lemma homology_add (X : CW.{u}) (n m : ℕ) :
    PiComparison _ _ _ (homology A X n m) := by
  intro i a b
  let f := linF A (down X n)
  change ordinaryPi A (stage X n) m ⟦mapLoop f (GenLoop.transAt i a b)⟧ = _
  erw [mapLoop_transAt f i a b]
  exact (ordinaryPi_add A (stage X n) m).1 i _ _

abbrev seq (X : CW.{u}) := (restrict (out A (space X))).obj

abbrev diagram (j : ℤ) (X : CW.{u}) := stablePiDiagram (seq A X) j
abbrev transition (j : ℤ) (f : BasedMap X.val Y.val) :=
  stablePiNatTrans (restriction.map (show out A (space X) ⟶ out A (space Y) from
    (construction A).mapX (X:=space X) (Y:=space Y) f)).hom j

def stageIso (j : ℤ) (X : CW.{u}) (r : ℕ) :
    (diagram A j X).obj r ≃+
      Singular.H A (excessDegree j + r + 2 : ℕ) (iter X (tailStart j + r)) := by
  let n := tailStart j + r
  let m := excessDegree j + r + 2
  let e := homology A X n m
  change Additive (Spaces.pi (excessDegree j + r + 2) (linear A (lev X n))) ≃+ Singular.H A m (iter X n)
  refine { toFun := fun x => e (Additive.toMul x)
           invFun := fun y => Additive.ofMul (e.symm y)
           left_inv := fun x => congrArg Additive.ofMul (e.symm_apply_apply x.toMul)
           right_inv := fun y => e.apply_symm_apply y
           map_add' := ?_ }
  intro x y
  change e (x.toMul * y.toMul) = e x.toMul + e y.toMul
  generalize x.toMul = a
  generalize y.toMul = b
  obtain ⟨a,rfl⟩ := Quotient.mk_surjective a
  obtain ⟨b,rfl⟩ := Quotient.mk_surjective b
  exact (congrArg e (HomotopyGroup.mul_spec (i := (0 : Fin m)) (p := a) (q := b))).trans
    ((homology_add A X n m 0 b a).trans (add_comm _ _))

lemma stageIso_nat (j : ℤ) (f : BasedMap X.val Y.val) (r : ℕ) (x : (diagram A j X).obj r) :
    stageIso A j Y r ((transition A j f).app r x) =
      Singular.map A (excessDegree j + r + 2 : ℕ) (iterMap f (tailStart j + r))
        (stageIso A j X r x) :=
  homology_nat A f (tailStart j + r) (excessDegree j + r + 2) x.toMul

theorem stage_comparison (j : ℤ) (r : ℕ) :
    ∃ w : ∀ X : CW.{u}, (diagram A j X).obj r ≃+ ordinary A j X,
      ∀ {X Y : CW.{u}} (f : BasedMap X.val Y.val) a,
        w Y ((transition A j f).app r a) = Singular.map A j f (w X a) := by
  obtain ⟨e,h⟩ := desusp_exists A j _ _ (tail_degree j r)
  refine ⟨fun X => (stageIso A j X r).trans (e X),?_⟩
  intro X Y f a
  rw [AddEquiv.trans_apply,stageIso_nat,h]
  rfl

/-- If every arrow of the stable tail is invertible, the initial term computes
the target naturally. The indexing convention includes negative stems. -/
theorem target_of_steps
    (h : ∀ (j : ℤ) (X : CW.{u}) (r : ℕ),
      Function.Bijective ((diagram A j X).map (homOfLE (Nat.le_succ r)))) :
    targetIdentification A := by
  choose w hw using fun j => stage_comparison A j 0
  let i := fun j X => AddEquiv.ofBijective (colimit.ι (diagram A j X) 0).hom
    (Linearize.initial_bijective _ (h j X))
  refine ⟨fun j X => (i j X).symm.trans (w j X),?_⟩
  intro j X Y f a
  obtain ⟨x,rfl⟩ := (i j X).surjective a
  have eq : inducedPi ((construction A).mapX (X:=space X) (Y:=space Y) f) j (i j X x) =
      i j Y ((transition A j f).app 0 x) :=
    ConcreteCategory.congr_hom (ι_colimMap (transition A j f) 0) x
  erw [eq,AddEquiv.trans_apply,AddEquiv.symm_apply_apply,AddEquiv.trans_apply,
    AddEquiv.symm_apply_apply]
  exact hw j f x

open TopologicalSpace
open private compactlyGenerated_interval_prod from MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra
open private intoK from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SpaceBridge

/-- Suspend every letter of a reduced sum with the same interval parameter. -/
def scatter (X : CW.{u}) : BasedMap (suspension (linear A X.val))
    (linear A (suspension X.val)) := by
  letI : UCompactlyGeneratedSpace.{u} (linear A X.val) := (linearCG A X.property.1).1
  letI : UCompactlyGeneratedSpace.{u} (I × linear A X.val) := compactlyGenerated_interval_prod
  let f := fun (x : X.val) (t : I) => suspMk X.val t x
  have hb : ∀ t, f X.val.point t = (suspension X.val).point :=
    fun t => suspMk_eq_point (.inr (.inr rfl))
  have hc := push_param A (X:=X.val) (Y:=suspension X.val) f
    ((continuous_suspMk _).comp continuous_swap) hb
  refine suspDesc ⟨fun p => push A X.val.point (suspension X.val).point
    (fun x => f x p.1) p.2,?_⟩ ?_
  · exact @Continuous.comp _ _ _ _ (compactlyGenerated.{u} (linear A X.val × I)) _ _ _ hc
      (intoK continuous_swap)
  · rintro ⟨t,v⟩ (h|h|h)
    · exact push_const A (X:=X.val) (Y:=suspension X.val) (fun x => f x t)
        (fun _ => suspMk_eq_point (.inl h)) v
    · exact push_const A (X:=X.val) (Y:=suspension X.val) (fun x => f x t)
        (fun _ => suspMk_eq_point (.inr (.inl h))) v
    · change v = (linear A X.val).point at h
      subst v
      exact map_zero (push A X.val.point (suspension X.val).point (fun x => f x t))

def step (X : CW.{u}) (m : ℕ) :
    Spaces.pi m (linear A X.val) → Spaces.pi (m+1) (linear A (suspension X.val)) :=
  fun a => Linearize.onPi (scatter A X) _ (Quotient.map suspendLoop
    (fun _ _ h => suspendLoop_homotopic h) a)

lemma step_nat (f : BasedMap X.val Y.val) (m : ℕ) (a : Spaces.pi m (linear A X.val)) :
    step A Y m (Linearize.onPi (linF A f) m a) =
      Linearize.onPi (linF A (suspMap f)) (m+1) (step A X m a) := by
  obtain ⟨a,rfl⟩ := Quotient.mk_surjective a
  apply congrArg Quotient.mk'
  apply GenLoop.ext
  intro t
  let s := t (Fin.last m)
  let v := a (Fin.init t)
  exact (push_comp A X.val.point Y.val.point (suspension Y.val).point f
    (suspMk Y.val s) f.point_eq (suspMk_eq_point (.inr (.inr rfl))) v).trans
    (push_comp A X.val.point (suspension X.val).point (suspension Y.val).point
      (suspMk X.val s) (suspMap f) (suspMk_eq_point (.inr (.inr rfl))) (suspMap f).point_eq v).symm

def next (X : CW.{u}) (n m : ℕ) :
    Spaces.pi m (linear A (lev X n)) → Spaces.pi (m+1) (linear A (lev X (n+1))) :=
  fun a => Linearize.onPi ((seq A X).structureMap n) _ (Quotient.map suspendLoop
    (fun _ _ h => suspendLoop_homotopic h) a)

lemma normalize_next (X : CW.{u}) (n m : ℕ) (x : Spaces.pi m (linear A (lev X n))) :
    normalize A X (n+1) (m+1) (next A X n m x) =
      step A (stage X n) m (normalize A X n m x) := by
  obtain ⟨a,rfl⟩ := Quotient.mk_surjective x
  apply congrArg Quotient.mk'
  apply GenLoop.ext
  intro t
  let s := t (Fin.last m)
  let v := a (Fin.init t)
  let f := fun x => (F₀ X).val.act (circle n s) x
  refine (push_comp A (lev X n).point (lev X (n+1)).point (iter X (n+1)).point
    f (down X (n+1)) ((F₀ X).property.based _) (down X (n+1)).point_eq v).trans ?_
  refine Eq.trans ?_ (push_comp A (lev X n).point (iter X n).point (suspension (iter X n)).point
    (down X n) (suspMk (iter X n) s) (down X n).point_eq
    (suspMk_eq_point (.inr (.inr rfl))) v).symm
  exact congrArg (fun g => push A (lev X n).point (iter X (n+1)).point g v)
    (funext ((freeIso X).inv.hom.commute n s))

theorem target_of_suspension
    (h : ∀ (X : CW.{u}) (m : ℕ), Function.Bijective (step A X (m+2))) :
    targetIdentification A := by
  apply target_of_steps
  intro j X r
  let n := tailStart j + r
  let m := excessDegree j + r
  simp only [diagram,stablePiDiagram,Functor.ofSequence_map_homOfLE_succ]
  change Function.Bijective (next A X n (m+2))
  have eq : next A X n (m+2) = (normalize A X (n+1) (m+2+1)).symm ∘
      step A (stage X n) (m+2) ∘ normalize A X n (m+2) :=
    funext fun x => (normalize A X (n+1) (m+2+1)).eq_symm_apply.mpr (normalize_next A X n _ x)
  rw [eq]
  exact (normalize A X (n+1) _).symm.bijective.comp
    ((h (stage X n) m).comp (normalize A X n _).bijective)
end IndexGeometry.TOP05.EMAssembly.Stages

noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite AlgebraicTopology
open JointGeometry.Spectra.Specs
open scoped Simplicial unitInterval
namespace IndexGeometry.TOP05.EMAssembly.ConeChains
open LinearizeSpec Linearize.Chains Moore
open OrdinarySpec (sing red cov coneSeq)
open SingularMoore (M forgetN)
open P202Specs.RelativeSingularChains (projection_map)
universe u
variable (A : Type u) [AddCommGroup A]
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

abbrev N (X : BasedSpace.{u}) := M.obj (sums A X)
abbrev C (X : BasedSpace.{u}) := (cov A).obj (red X)
abbrev raw (X : BasedSpace.{u}) := Ordinary.R.obj (K X)

def liftN (X : BasedSpace.{u}) : N A X ⟶ (TN A).obj (raw X) :=
  (inclusionOfMooreComplex Mod).app (sums A X) ≫ Alt.map (sectionMap A (base X)) ≫
    (tensorAlt A).inv.app (K X)

def liftZ (X : BasedSpace.{u}) : extZ.obj (N A X) ⟶ C A X :=
  extZ.map (liftN A X) ≫ (switchIso A).inv.app (raw X) ≫ (cov A).map (π X)

lemma realizes (X : BasedSpace.{u}) (n : ℕ) :
    ((N A X).extendHomologyIso _ (emb_eq n)).inv ≫ homologyMap (liftZ A X) n =
      (ordinaryIso A X n).hom := by
  let i := (inclusionOfMooreComplex Mod).app (sums A X)
  let s := Alt.map (sectionMap A (base X))
  let t := (tensorAlt A).inv.app (K X)
  let r := (switchIso A).inv.app (raw X)
  let q := (cov A).map (π X)
  let e := homologyExt.{u} n
  have h := e.inv.naturality (liftN A X)
  change homologyMap (liftN A X) n ≫ e.inv.app _ =
    e.inv.app _ ≫ homologyMap (extZ.map (liftN A X)) n at h
  change e.inv.app (N A X) ≫ homologyMap (extZ.map (liftN A X) ≫ r ≫ q) (n : ℤ) =
    homologyMap i n ≫ homologyMap s n ≫
      (homologyMap t n ≫ e.inv.app ((TN A).obj (raw X)) ≫ homologyMap r (n : ℤ)) ≫
        homologyMap q (n : ℤ)
  rw [homologyMap_comp,← Category.assoc,← h,homologyMap_comp]
  unfold liftN
  rw [homologyMap_comp,homologyMap_comp]
  simp only [Category.assoc]
  rfl

variable {X Y : BasedSpace.{u}}

lemma incl_natural {B D : Type u} (b : B) (d : D) (f : B → D) (h : f b = d) (v : SumAt A b) :
    incl A d (push A b d f v) = Finsupp.mapDomain f (incl A b v) := by
  induction v using Finsupp.induction with
  | zero => simp
  | single_add i a w _ _ ih =>
    rw [map_add,map_add,map_add,Finsupp.mapDomain_add,ih,← Linearize.symbol_ne A _ _ i.property,
      Linearize.push_symbol A _ _ _ h,incl_symbol,incl_symbol,Finsupp.mapDomain_sub,
      Finsupp.mapDomain_single,Finsupp.mapDomain_single,h]

lemma section_nat (f : BasedMap X Y) :
    sumsMap A f ≫ sectionMap A (base Y) =
      sectionMap A (base X) ≫ (fullFunctor A).map (smap f) := by
  ext n v
  have h : (smap f).app n (star (base X) n) = star (base Y) n := by
    apply (TopCat.toSSetObjEquiv Y.space n).injective
    ext t
    exact f.point_eq
  change incl A (star (base Y) n) ((sumsMap A f).app n v) =
    Finsupp.mapDomain ((smap f).app n) (incl A (star (base X) n) v)
  erw [sumsMap_apply]
  exact incl_natural A _ _ _ h _

lemma liftN_nat (f : BasedMap X Y) :
    M.map (sumsMap A f) ≫ liftN A Y = liftN A X ≫ (TN A).map (Ordinary.R.map (smap f)) := by
  have h := (inclusionOfMooreComplex Mod).naturality (sumsMap A f)
  have g := congrArg Alt.map (section_nat A f)
  rw [Functor.map_comp,Functor.map_comp] at g
  have k := (tensorAlt A).inv.naturality (smap f)
  dsimp only [Functor.comp_map] at k
  unfold liftN
  erw [← Category.assoc,h,Category.assoc,← Category.assoc (Alt.map (sumsMap A f)),g,
    Category.assoc,k]
  simp only [Category.assoc]
  rfl

lemma liftZ_nat (f : BasedMap X Y) :
    extZ.map (M.map (sumsMap A f)) ≫ liftZ A Y = liftZ A X ≫ (cov A).map (OrdinarySpec.push f) := by
  have ep : π X ≫ OrdinarySpec.push f = sing.map (TopCat.ofHom f.hom) ≫ π Y :=
    projection_map sing (P := pair X) (Q := pair Y)
      ⟨TopCat.ofHom f.hom,by rintro _ rfl; exact f.point_eq⟩
  have h := congrArg (cov A).map ep
  rw [Functor.map_comp,Functor.map_comp] at h
  have k := (switchIso A).inv.naturality (Ordinary.R.map (smap f))
  dsimp only [Functor.comp_map] at k
  unfold liftZ
  rw [← Category.assoc,← Functor.map_comp,liftN_nat,Functor.map_comp,Category.assoc,
    ← Category.assoc _ ((switchIso A).inv.app _)]
  erw [k,Category.assoc,← h]
  simp only [Category.assoc]
  rfl

def atN (X : BasedSpace.{u}) (n : ℕ) : (N A X).X n ⟶ (C A X).X n :=
  ((N A X).extendXIso _ (emb_eq n)).inv ≫ (liftZ A X).f n

def onZ (X : BasedSpace.{u}) (n : ℕ) : (N A X).cycles n ⟶ (C A X).cycles n :=
  ((N A X).extendCyclesIso _ (emb_eq n)).inv ≫ cyclesMap (liftZ A X) n

lemma onZ_i (X : BasedSpace.{u}) (n : ℕ) :
    onZ A X n ≫ (C A X).iCycles n = (N A X).iCycles n ≫ atN A X n := by
  unfold onZ atN
  erw [Category.assoc,cyclesMap_i,← Category.assoc,extendCyclesIso_inv_iCycles,Category.assoc]

lemma onZ_π (X : BasedSpace.{u}) (n : ℕ) :
    onZ A X n ≫ (C A X).homologyπ n =
      (N A X).homologyπ n ≫ (ordinaryIso A X n).hom := by
  unfold onZ
  erw [Category.assoc,← homologyπ_naturality,← Category.assoc,← homologyπ_extendHomologyIso_inv,
    Category.assoc,realizes]

lemma atN_nat (f : BasedMap X Y) (n : ℕ) :
    (M.map (sumsMap A f)).f n ≫ atN A Y n =
      atN A X n ≫ ((cov A).map (OrdinarySpec.push f)).f n := by
  have h := congrArg (fun g => g.f (n : ℤ)) (liftZ_nat A f)
  simp only [HomologicalComplex.comp_f] at h
  unfold atN
  rw [Category.assoc,← h,← Category.assoc]
  erw [extendMap_f _ _ (emb_eq n)]
  simp only [Category.assoc,Iso.inv_hom_id_assoc]

lemma atN_d (X : BasedSpace.{u}) (n : ℕ) :
    (N A X).d (n+1) n ≫ atN A X n =
      atN A X (n+1) ≫ (C A X).d (↑(n+1 : ℕ)) n := by
  unfold atN
  erw [Category.assoc,Hom.comm,← Category.assoc]
  erw [extend_d_eq _ _ (emb_eq (n+1)) (emb_eq n)]
  simp only [Category.assoc,Iso.inv_hom_id_assoc]

open P202Specs.ChainLES
abbrev ZCh := ChainComplex Mod.{u} ℤ

lemma delta_lift {S : ShortComplex ZCh.{u}} (h : DegreewiseShortExact S)
    {D : ZCh.{u}} (p : S.X₃ ⟶ D) (i j : ℤ) (hij : (ComplexShape.down ℤ).Rel i j)
    (a : S.X₁.cycles j) (c : S.X₂.X i) (b : D.cycles i)
    (ha : S.X₂.d i j c = S.f.f j (S.X₁.iCycles j a))
    (hb : p.f i (S.g.f i c) = D.iCycles i b) :
    ∃ z, connecting h i j hij z = S.X₁.homologyπ j a ∧
      homologyMap p i z = D.homologyπ i b := by
  have hc : S.X₃.d i j (S.g.f i c) = 0 := by
    rw [← ConcreteCategory.comp_apply,Hom.comm,ConcreteCategory.comp_apply,ha,
      ← ConcreteCategory.comp_apply,← HomologicalComplex.comp_f,S.zero,zero_f]
    rfl
  let y := S.X₃.cyclesMk (S.g.f i c) j ((ComplexShape.down ℤ).next_eq' hij) hc
  have hy : S.X₃.iCycles i y = S.g.f i c := S.X₃.i_cyclesMk _ _ _ _
  refine ⟨S.X₃.homologyπ i y,?_,?_⟩
  · apply (shortExact_of_degreewise_shortExact S h).δ_apply' i j hij
      _ (S.X₂.pOpcycles i c) a
    · change opcyclesMap S.g i (S.X₂.pOpcycles i c) =
        S.X₃.homologyι i (S.X₃.homologyπ i y)
      rw [← ConcreteCategory.comp_apply,p_opcyclesMap,ConcreteCategory.comp_apply,
        ← ConcreteCategory.comp_apply (S.X₃.homologyπ i),homology_π_ι,ConcreteCategory.comp_apply,hy]
    · change cyclesMap S.f j a = S.X₂.opcyclesToCycles i j (S.X₂.pOpcycles i c)
      apply (ModuleCat.mono_iff_injective (S.X₂.iCycles j)).mp inferInstance
      rw [← ConcreteCategory.comp_apply,cyclesMap_i,ConcreteCategory.comp_apply,
        ← ConcreteCategory.comp_apply (S.X₂.opcyclesToCycles i j),
        ← ConcreteCategory.comp_apply (S.X₂.pOpcycles i),pOpcycles_opcyclesToCycles_iCycles,ha]
  · rw [← ConcreteCategory.comp_apply,homologyπ_naturality,ConcreteCategory.comp_apply]
    apply congrArg
    apply (ModuleCat.mono_iff_injective (D.iCycles i)).mp inferInstance
    rw [← ConcreteCategory.comp_apply,cyclesMap_i,ConcreteCategory.comp_apply,hy,hb]
end IndexGeometry.TOP05.EMAssembly.ConeChains

noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite AlgebraicTopology
open JointGeometry.Spectra.Specs
open scoped Simplicial unitInterval
namespace IndexGeometry.TOP05.EMAssembly.ConeChains
open LinearizeSpec Linearize.Chains Moore
open OrdinarySpec (red cov coneSeq)
open SingularMoore (M forgetN)
open Cohomology (CW)
open private coneContract from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Ordinary
universe u
variable (A : Type u) [AddCommGroup A]
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

abbrev cone (X : BasedSpace.{u}) := mappingCone (BasedMap.id X)
abbrev inc (X : BasedSpace.{u}) := coneInclusion (BasedMap.id X)
abbrev squash (X : BasedSpace.{u}) := Cofiber.boundary (BasedMap.id X)
abbrev nm {X Y : BasedSpace.{u}} (f : BasedMap X Y) := M.map (sumsMap A f)

lemma fill (X : BasedSpace.{u}) (n : ℕ) (z : (N A X).cycles n) :
    ∃ c : (N A (cone X)).X (n+1), (N A (cone X)).d (n+1) n c =
      (nm A (inc X)).f n ((N A X).iCycles n z) := by
  let y := cyclesMap (nm A (inc X)) n z
  have h : IsZero ((N A (cone X)).homology n) :=
    (ordinaryIso A (cone X) n).isZero_iff.mpr
      (Ordinary.contractibleGroups _ (coneContract X) A n).1
  have hy : (N A (cone X)).homologyπ n y = 0 := by
    rw [h.eq_of_tgt ((N A (cone X)).homologyπ n) 0]
    rfl
  obtain ⟨c,hc⟩ := (SingularMoore.boundary_iff _ n y).mp hy
  refine ⟨c,hc.trans ?_⟩
  exact ConcreteCategory.congr_hom (cyclesMap_i (nm A (inc X)) n) z

lemma collapse_zero (X : BasedSpace.{u}) (n : ℕ) (v : (N A X).X n) :
    (nm A (squash X)).f n ((nm A (inc X)).f n v) = 0 := by
  apply SingularMoore.forgetN_inj (sums A (suspension X)) n
  unfold nm
  rw [map_zero,forgetN_map,forgetN_map]
  erw [sumsMap_apply,sumsMap_apply]
  let k := op ⦋n⦌
  have hi : (smap (inc X)).app k (star (base X) k) = star (base (cone X)) k := rfl
  have hp : (smap (squash X)).app k (star (base (cone X)) k) =
      star (base (suspension X)) k := rfl
  refine (push_comp A _ _ _ ((smap (inc X)).app k) ((smap (squash X)).app k)
    hi hp (forgetN (sums A X) n v)).trans ?_
  obtain ⟨w,hw⟩ := Linearize.eval_surjective A (star (base X) k) (forgetN (sums A X) n v)
  let f := ((smap (squash X)).app k) ∘ ((smap (inc X)).app k)
  have hf : ∀ x, f x = star (base (suspension X)) k := fun _ => rfl
  change push A (star (base X) k) _ f _ = _
  erw [← hw,Linearize.push_eval A (star (base X) k) _ f (hf _)]
  simp [evaluate,hf,Linearize.symbol_base]

lemma collapsed_cycle (X : BasedSpace.{u}) (n : ℕ) (z : (N A X).cycles n)
    (c : (N A (cone X)).X (n+1))
    (hc : (N A (cone X)).d (n+1) n c = (nm A (inc X)).f n ((N A X).iCycles n z)) :
    ∃ b : (N A (suspension X)).cycles (n+1),
      (N A (suspension X)).iCycles (n+1) b = (nm A (squash X)).f (n+1) c := by
  apply SingularMoore.cycle_exists
  intro j hj
  have : j = n := by simp only [ComplexShape.down_Rel] at hj; omega
  subst j
  rw [← ConcreteCategory.comp_apply,Hom.comm,ConcreteCategory.comp_apply,hc]
  exact collapse_zero A X n _

def cls (X : BasedSpace.{u}) (n : ℕ) (z : (N A X).cycles n) : Singular.H A n X :=
  (ordinaryIso A X n).hom ((N A X).homologyπ n z)

lemma cls_eq (X : BasedSpace.{u}) (n : ℕ) (z : (N A X).cycles n) :
    (C A X).homologyπ n (onZ A X n z) = cls A X n z :=
  ConcreteCategory.congr_hom (onZ_π A X n) z

lemma cone_lift (X : BasedSpace.{u}) (n : ℕ) (z : (N A X).cycles n)
    (c : (N A (cone X)).X (n+1))
    (hc : (N A (cone X)).d (n+1) n c = (nm A (inc X)).f n ((N A X).iCycles n z)) :
    (C A (cone X)).d (↑(n+1 : ℕ)) n (atN A (cone X) (n+1) c) =
      ((cov A).map (OrdinarySpec.push (inc X))).f n
        ((C A X).iCycles n (onZ A X n z)) := by
  rw [← ConcreteCategory.comp_apply,← atN_d,ConcreteCategory.comp_apply,hc,
    ← ConcreteCategory.comp_apply (onZ A X n),onZ_i,ConcreteCategory.comp_apply]
  exact ConcreteCategory.congr_hom (atN_nat A (inc X) n) _

lemma cone_image (X : BasedSpace.{u}) (m : ℕ)
    (c : (N A (cone X)).X m) (b : (N A (suspension X)).cycles m)
    (hb : (N A (suspension X)).iCycles m b = (nm A (squash X)).f m c) :
    ((cov A).map (Ordinary.coneProjection (BasedMap.id X))).f m
      (((coneSeq (BasedMap.id X)).map (cov A)).g.f m (atN A (cone X) m c)) =
      (C A (suspension X)).iCycles m (onZ A (suspension X) m b) := by
  have h := congrArg (cov A).map (Ordinary.coneProjection_eq (BasedMap.id X))
  rw [Functor.map_comp] at h
  rw [← ConcreteCategory.comp_apply (onZ A _ m),onZ_i,ConcreteCategory.comp_apply,hb]
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (atN_nat A (squash X) m) c).symm
  exact ConcreteCategory.congr_hom (congrArg (fun f => f.f (m : ℤ)) h) _

lemma shift_lift (X : CW.{u}) (i j : ℤ) (hij : (ComplexShape.down ℤ).Rel i j) :
    ∃ e : Singular.H A j X.val ≃+ Singular.H A i (suspension X.val),
      ∀ y : Singular.rel A i (BasedMap.id X.val),
        e (P202Specs.ChainLES.connecting (Singular.ses A (BasedMap.id X.val)) i j hij y) =
          Singular.proj A i (BasedMap.id X.val) y := by
  have hi : i = j+1 := by simp only [ComplexShape.down_Rel] at hij; omega
  subst i
  exact ⟨(Singular.shiftIso A j X).toLinearEquiv.toAddEquiv,fun y =>
    ConcreteCategory.congr_hom (Singular.δ_shift A j X) y⟩

/-- Every normalized filling of a cycle in the cone projects to a representative
of the suspension class with the positive boundary-of-a-lift convention. -/
lemma cls_suspension (X : CW.{u}) (n : ℕ) :
    ∃ e : Singular.H A n X.val ≃+ Singular.H A (↑(n+1 : ℕ)) (suspension X.val),
      ∀ (z : (N A X.val).cycles n) (c : (N A (cone X.val)).X (n+1))
        (b : (N A (suspension X.val)).cycles (n+1)),
        (N A (cone X.val)).d (n+1) n c = (nm A (inc X.val)).f n ((N A X.val).iCycles n z) →
        (N A (suspension X.val)).iCycles (n+1) b = (nm A (squash X.val)).f (n+1) c →
        e (cls A X.val n z) = cls A (suspension X.val) (n+1) b := by
  have hr : (ComplexShape.down ℤ).Rel (↑(n+1 : ℕ)) n := by simp
  obtain ⟨e,h⟩ := shift_lift A X _ _ hr
  refine ⟨e,?_⟩
  intro z c b hc hb
  let f := BasedMap.id X.val
  obtain ⟨y,hy,hy'⟩ := delta_lift (Singular.ses A f) ((cov A).map (Ordinary.coneProjection f))
    _ _ hr (onZ A X.val n z) (atN A (cone X.val) (n+1) c) (onZ A (suspension X.val) (n+1) b)
    (cone_lift A X.val n z c hc) (cone_image A X.val _ c b hb)
  exact (congrArg e ((cls_eq A X.val n z).symm.trans hy.symm)).trans
    ((h y).trans (hy'.trans (cls_eq A _ _ b)))

end IndexGeometry.TOP05.EMAssembly.ConeChains

noncomputable section
open CategoryTheory HomologicalComplex Opposite
open JointGeometry.Spectra.Specs
open scoped Simplicial unitInterval
namespace IndexGeometry.TOP05.EMAssembly.ConeChains
open LinearizeSpec Moore
open SingularMoore (M forgetN)
open Cohomology (CW)
open P202.Cellular (StandardSimplex)
open P202Specs.SingularChains (faceInclusion)
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

/-- Slide the collapse along the cylinder. On the included copy of X the
path of maps is precisely the standard suspension coordinate. -/
def slide (X : BasedSpace.{u}) : C(I × cone X,suspension X) :=
  Cofiber.family (BasedMap.id X) ⟨_,continuous_suspMk X⟩
    (⟨fun p => suspMk X (max p.1 p.2.1) p.2.2,
      (continuous_suspMk X).comp
        ((continuous_fst.max (continuous_fst.comp continuous_snd)).prodMk
          (continuous_snd.comp continuous_snd))⟩ : C(I × I × X,suspension X))
    (by intro s x; exact congrArg (fun t => suspMk X t x) (max_eq_left unitInterval.nonneg'))
    (by intro s x
        change suspMk X (max s 1) x = suspMk X s X.point
        rw [max_eq_right unitInterval.le_one']
        exact (suspMk_eq_point (.inr (.inl rfl))).trans (suspMk_eq_point (.inr (.inr rfl))).symm)
    (by intro s t
        exact (suspMk_eq_point (.inr (.inr rfl))).trans (suspMk_eq_point (.inr (.inr rfl))).symm)

lemma slide_start (X : BasedSpace.{u}) (x : cone X) :
    slide X (0,x) = squash X x := by
  refine Cofiber.coneInd (BasedMap.id X) (P := fun y => slide X (0,y) = squash X y)
    (fun x => suspMk_eq_point (.inl rfl)) ?_ x
  intro t y
  exact congrArg (fun s => suspMk X s y) (max_eq_right unitInterval.nonneg')

lemma slide_end (X : BasedSpace.{u}) (x : cone X) :
    slide X (1,x) = (suspension X).point := by
  refine Cofiber.coneInd (BasedMap.id X) (P := fun y => slide X (1,y) = (suspension X).point)
    (fun x => suspMk_eq_point (.inr (.inl rfl))) ?_ x
  intro t y
  change suspMk X (max 1 t) y = _
  rw [max_eq_left unitInterval.le_one']
  exact suspMk_eq_point (.inr (.inl rfl))

def atTime (X : BasedSpace.{u}) (s : I) : BasedMap (cone X) (suspension X) :=
  ⟨⟨fun x => slide X (s,x),(slide X).continuous.comp (continuous_const.prodMk continuous_id)⟩,
    show suspMk X s X.point = _ from suspMk_eq_point (.inr (.inr rfl))⟩

variable (A : Type u) [AddCommGroup A]
variable {X Y : BasedSpace.{u}}

abbrev terms (X : BasedSpace.{u}) (m : ℕ) := SumAt A (star (base X) (op ⦋m⦌))

def value (X : BasedSpace.{u}) (m : ℕ) (v : terms A X m) (t : StandardSimplex m) :
    SumAt A X.point :=
  push A (star (base X) (op ⦋m⦌)) X.point (ev X _ t) v

lemma value_map (f : BasedMap X Y) (m : ℕ) (z : (N A X).X m) (t : StandardSimplex m) :
    value A Y m (forgetN (sums A Y) m ((nm A f).f m z)) t =
      push A X.point Y.point f (value A X m (forgetN (sums A X) m z) t) := by
  let k := op ⦋m⦌
  have hf : (smap f).app k (star (base X) k) = star (base Y) k := by
    apply (TopCat.toSSetObjEquiv Y.space k).injective
    ext s
    exact f.point_eq
  unfold nm value
  rw [Linearize.Chains.forgetN_map]
  erw [sumsMap_apply]
  let v := forgetN (sums A X) m z
  exact (push_comp A _ _ _ ((smap f).app k) (ev Y k t) hf (ev_base Y k t) v).trans
    (push_comp A _ _ _ (ev X k t) f (ev_base X k t) f.point_eq v).symm

lemma value_face (n : ℕ) (v : terms A X (n+1)) (i : Fin (n+2)) (t : StandardSimplex n) :
    value A X (n+1) v (faceInclusion i t) =
      value A X n ((sums A X).δ i v) t := by
  let f := (SimplexCategory.δ i).op
  exact (push_comp A _ _ _ ((K X).map f) (ev X (op ⦋n⦌) t)
    (Linearize.star_map (base X) f) (ev_base X (op ⦋n⦌) t) v).symm

lemma value_zero (X : BasedSpace.{u}) (m : ℕ) (t : StandardSimplex m) :
    value A X m 0 t = 0 := map_zero (push A (star (base X) (op ⦋m⦌)) X.point (ev X _ t))

open Convexity
local instance (n : ℕ) : T2Space (StandardSimplex n) :=
  (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n+1))).t2Space

def onSimplex (X : BasedSpace.{u}) (m : ℕ) (v : terms A (cone X) m) :
    C(I × StandardSimplex m,linear A (suspension X)) := by
  let k := op ⦋m⦌
  let F := fun (p : I × StandardSimplex m) (a : (K (cone X)).obj k) =>
    slide X (p.1,ev (cone X) k p.2 a)
  have h : ∀ p, F p (star (base (cone X)) k) = (suspension X).point :=
    fun p => (atTime X p.1).point_eq
  have g (a) : Continuous (fun p => F p a) :=
    (slide X).continuous.comp (continuous_fst.prodMk
      ((TopCat.toSSetObjEquiv (cone X).space k a).continuous.comp continuous_snd))
  refine ⟨fun p => push A (star (base (cone X)) k) (suspension X).point (F p) v,?_⟩
  exact (Linearize.push_family A (A:=ULift.{u} (I × StandardSimplex m))
    (star (base (cone X)) k) (suspension X) (fun p => F p.down)
    (fun p => h p.down) (fun a => (g a).comp continuous_uliftDown) v).comp continuous_uliftUp

lemma onSimplex_eq (X : BasedSpace.{u}) (m : ℕ) (v : terms A (cone X) m)
    (s : I) (t : StandardSimplex m) :
    onSimplex A X m v (s,t) =
      push A (cone X).point (suspension X).point (atTime X s) (value A (cone X) m v t) :=
  (push_comp A _ _ _ (ev (cone X) (op ⦋m⦌) t) (atTime X s)
    (ev_base (cone X) (op ⦋m⦌) t) (atTime X s).point_eq v).symm

lemma onSimplex_face (X : BasedSpace.{u}) (n : ℕ) (z : (N A X).cycles n)
    (c : (N A (cone X)).X (n+1))
    (hc : (N A (cone X)).d (n+1) n c = (nm A (inc X)).f n ((N A X).iCycles n z))
    (s : I) (y : StandardSimplex n) :
    onSimplex A X (n+1) (forgetN (sums A (cone X)) (n+1) c) (s, faceInclusion 0 y) =
      push A X.point (suspension X).point (suspMk X s)
        (value A X n (forgetN (sums A X) n ((N A X).iCycles n z)) y) := by
  rw [onSimplex_eq,value_face,← SingularMoore.forgetN_d,hc,value_map]
  exact push_comp A X.point (cone X).point (suspension X).point
    (inc X) (atTime X s) (inc X).point_eq (atTime X s).point_eq _

lemma onSimplex_boundary (X : BasedSpace.{u}) (n : ℕ) (c : (N A (cone X)).X (n+1))
    (s : I) (i : Fin (n+1)) (y : StandardSimplex n) :
    onSimplex A X (n+1) (forgetN (sums A (cone X)) (n+1) c) (s, faceInclusion i.succ y) =
      (linear A (suspension X)).point := by
  rw [onSimplex_eq,value_face,SingularMoore.face_zero,value_zero]
  exact map_zero (push A (cone X).point (suspension X).point (atTime X s))

lemma onSimplex_proj (X : BasedSpace.{u}) (m : ℕ) (c : (N A (cone X)).X m)
    (b : (N A (suspension X)).cycles m)
    (hb : (N A (suspension X)).iCycles m b = (nm A (squash X)).f m c)
    (t : Fin m → I) :
    repX A (suspension X) m b t =
      onSimplex A X m (forgetN (sums A (cone X)) m c) (0,Linearize.Simplex.chart m t) := by
  refine (repX_apply A (suspension X) m b t).trans ?_
  change value A (suspension X) m
    (forgetN (sums A (suspension X)) m ((N A (suspension X)).iCycles m b)) _ = _
  rw [hb,value_map,onSimplex_eq]
  exact congrArg (fun f => push A (cone X).point (suspension X).point f
    (value A (cone X) m (forgetN (sums A (cone X)) m c) (Linearize.Simplex.chart m t)))
      (funext (slide_start X)).symm

/-- The same reparametrization works for the projections of all fillings. -/
lemma loop_suspension (X : CW.{u}) (n : ℕ) :
    let U := linear A (suspension X.val)
    ∃ R : Spaces.pi (n+1) U ≃ Spaces.pi (n+1) U,
      ∀ (z : (N A X.val).cycles n) (c : (N A (cone X.val)).X (n+1))
        (b : (N A (suspension X.val)).cycles (n+1)),
        (N A (cone X.val)).d (n+1) n c = (nm A (inc X.val)).f n ((N A X.val).iCycles n z) →
        (N A (suspension X.val)).iCycles (n+1) b = (nm A (squash X.val)).f (n+1) c →
        R ⟦repX A (suspension X.val) (n+1) b⟧ =
          Stages.step A X n ⟦repX A X.val n z⟧ := by
  obtain ⟨R,hR⟩ := EMConeParameter.compare n (linear A (suspension X.val))
    (Linearize.Simplex.chart n) (Linearize.Simplex.chart (n+1))
    Linearize.Simplex.chart_boundary Linearize.Simplex.chart_boundary
  refine ⟨R,?_⟩
  intro z c b hc hb
  let v := forgetN (sums A (cone X.val)) (n+1) c
  refine hR (onSimplex A X.val (n+1) v) ?_ ?_ (onSimplex_boundary A X.val n c)
    (repX A (suspension X.val) (n+1) b) (mapLoop (Stages.scatter A X)
      (suspendLoop (repX A X.val n z))) (onSimplex_proj A X.val _ c b hb) ?_
  · intro y
    rw [onSimplex_eq]
    exact push_const A (X:=cone X.val) (Y:=suspension X.val) (atTime X.val 1)
      (slide_end X.val) _
  · intro y
    refine (onSimplex_face A X.val n z c hc 0 y).trans ?_
    exact push_const A (X:=X.val) (Y:=suspension X.val) (suspMk X.val 0)
      (fun _ => suspMk_eq_point (.inl rfl)) _
  · intro t
    refine Eq.trans ?_ (onSimplex_face A X.val n z c hc _ _).symm
    exact congrArg (push A X.val.point (suspension X.val).point (suspMk X.val (t (Fin.last n))))
      (repX_apply A X.val n z (Fin.init t))

lemma ordinaryPi_rep (X : CW.{u}) (n : ℕ) (z : (N A X.val).cycles n) :
    ordinaryPi A X n ⟦repX A X.val n z⟧ = cls A X.val n z := by
  have h : toPi A X n ((N A X.val).homologyπ n z) = ⟦repX A X.val n z⟧ :=
    toPi_apply A X n z
  rw [← h,ordinaryPi,Equiv.trans_apply,Equiv.symm_apply_apply]
  rfl

theorem step_bijective (X : CW.{u}) (n : ℕ) : Function.Bijective (Stages.step A X n) := by
  obtain ⟨e,he⟩ := cls_suspension A X n
  obtain ⟨R,hR⟩ := loop_suspension A X n
  let Y : CW := Cohomology.Susp X (Stages.susCW X)
  let g := ((ordinaryPi A X n).trans e.toEquiv).trans
    ((ordinaryPi A Y (n+1)).symm.trans R)
  suffices Stages.step A X n = ⇑g by rw [this]; exact g.bijective
  funext x
  obtain ⟨a,rfl⟩ := (toPi A X n).surjective x
  obtain ⟨z,rfl⟩ := (ModuleCat.epi_iff_surjective ((N A X.val).homologyπ n)).mp inferInstance a
  obtain ⟨c,hc⟩ := fill A X.val n z
  obtain ⟨b,hb⟩ := collapsed_cycle A X.val n z c hc
  have hz : toPi A X n ((N A X.val).homologyπ n z) = ⟦repX A X.val n z⟧ := toPi_apply A X n z
  rw [hz,← hR z c b hc hb]
  apply congrArg R
  apply (ordinaryPi A Y (n+1)).injective
  change ordinaryPi A Y (n+1) ⟦repX A Y.val (n+1) b⟧ = ordinaryPi A Y (n+1)
    ((ordinaryPi A Y (n+1)).symm (e (ordinaryPi A X n ⟦repX A X.val n z⟧)))
  rw [Equiv.apply_symm_apply,ordinaryPi_rep,ordinaryPi_rep]
  exact (he z c b hc hb).symm

theorem target : targetIdentification A :=
  Stages.target_of_suspension A fun X m => step_bijective A X (m+2)
end IndexGeometry.TOP05.EMAssembly.ConeChains

noncomputable section
open CategoryTheory JointGeometry.Spectra.Specs HomotopicalAlgebra
open scoped MonoidalCategory
namespace IndexGeometry.TOP05.EMAssembly
open OrthogonalSpec OrthogonalComparison ConvolutionSpec TheoriesSpec LinearizeSpec
open Cohomology (CW)
open ExactSpec EMAssemblySpec
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

lemma iter_sphere (n : ℕ) (X : CW.{u}) (e : X.val ≃ₜ S.{u} n)
    (he : e X.val.point = (S n).point) (k : ℕ) :
    ∃ h : Stages.iter X k ≃ₜ S.{u} (n+k), h (Stages.iter X k).point = (S (n+k)).point := by
  induction k with
  | zero => exact ⟨e,he⟩
  | succ k ih =>
    obtain ⟨a,ha⟩ := ih
    let f : BasedMap (Stages.iter X k) (S (n+k)) := ⟨⟨a,a.continuous⟩,ha⟩
    refine ⟨(EMCellComparison.suspHomeo (X:=Stages.iter X k) (Y:=S (n+k)) a ha).trans
      (Linearize.sphereHomeo (n+k)),?_⟩
    exact (congrArg (Linearize.sphereHomeo (n+k)) (suspMap f).point_eq).trans
      (Linearize.sphereStep (n+k)).point_eq

variable (A : Type u) [AddCommGroup A]

lemma sphere_vanishing (n : ℕ) (X : CW.{u}) (e : X.val ≃ₜ S.{u} n)
    (he : e X.val.point = (S n).point) (j : ℤ) (hj : j ≠ ↑n) :
    Subsingleton (ordinary A j X) := by
  let k := tailStart j + 0
  let m := excessDegree j + 0 + 2
  have hk : j + (k : ℤ) = (m : ℤ) := tail_degree j 0
  have hm : m ≠ n+k := by omega
  obtain ⟨a,ha⟩ := iter_sphere n X e he k
  obtain ⟨w,_⟩ := Stages.desusp_exists A j k m hk
  let p := Linearize.piPush A (X:=Stages.iter X k) (Y:=S (n+k)) a ha m
  have : Subsingleton (Spaces.pi m (linear A (S (n+k)))) :=
    (Linearize.levels A (construction A).coeff).1 (n+k) m hm
  exact (((w X).symm.toEquiv.trans (Moore.ordinaryPi A (Stages.stage X k) m).symm).trans
    p).injective.subsingleton

/-- Transport assembly into a natural family of homomorphisms between
ordinary theories. Cellular detection uses naturality and the dimension
bounds, independently of choices of suspension isomorphisms. -/
theorem assembly_weak (P : Presentation.{u}) (hw : targetIdentification A) :
    stableAssembly A P := by
  let := P.model
  let := P.strict
  obtain ⟨Q,q,hQ,hq,e,_,hα⟩ := derivedAssembly A P
  obtain ⟨T,r,hr⟩ := Exactness.homological.2 P (restrict (coeff A))
  obtain ⟨w,hn⟩ := hw
  let U := Singular.theory A
  let β := fun j (X : CW.{u}) => inducedPi (fromDay A (space X) q (P.d Q (F₀ X))) j
  let α := fun j X => (e j X).hom ≫ β j X
  let a : ∀ j X, T.H j X →+ U.H j X := fun j X =>
    ((w j X).toAddMonoidHom.comp (α j X).hom).comp (r j X).toAddMonoidHom
  have nat (j) {X Y : CW.{u}} (f : BasedMap X.val Y.val) (x : T.H j X) :
      a j Y (T.push j f x) = U.push j f (a j X x) := by
    change w j Y (α j Y (r j Y (T.push j f x))) =
      Singular.map A j f (w j X (α j X (r j X x)))
    rw [hr]
    refine Eq.trans (congrArg (w j Y) (ConcreteCategory.congr_hom (hα j f) (r j X x))) ?_
    exact hn j f _
  have test (j) (X : CW.{u}) : Function.Bijective (a j X) ↔ IsIso (β j X) := by
    let d := fun x => (e j X).hom (r j X x)
    have hd : Function.Bijective d :=
      ((ConcreteCategory.isIso_iff_bijective (e j X).hom).mp inferInstance).comp (r j X).bijective
    change Function.Bijective (w j X ∘ ((β j X) ∘ d)) ↔ _
    rw [Function.Bijective.of_comp_iff' (w j X).bijective,Function.Bijective.of_comp_iff _ hd]
    exact (ConcreteCategory.isIso_iff_bijective (β j X)).symm
  have spheres (n : ℕ) (X : CW.{u}) (g : X.val ≃ₜ S.{u} n)
      (hg : g X.val.point = (S n).point) (j : ℤ) : Function.Bijective (a j X) :=
    (test j X).mpr (EMSphereAssembly.spheres A (construction A) P Q q hQ hq n X g hg j)
  have all := EMCellComparison.detect T U a nat spheres (by
    intro n X g hg j hj
    have : Subsingleton (U.H j X) := sphere_vanishing A n X g hg j hj
    exact ⟨(spheres n X g hg j).injective.subsingleton,inferInstance⟩)
  exact ⟨Q,q,hQ,hq,fun X j => (test j X).mp (all j X)⟩

end IndexGeometry.TOP05.EMAssembly

noncomputable section
open CategoryTheory JointGeometry.Spectra.Specs HomologicalComplex
namespace IndexGeometry.TOP05.EMAssembly.Normalization
open Cohomology (CW Susp IsObject)
open Homology (Theory)
open EMHomologyRigidity (sphereCW)
open EMAssemblySpec
open OrdinarySpec (cov red)
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

abbrev sus (X : CW.{u}) := Susp X (Stages.susCW X)

variable (V : Theory.{u})

lemma push_inverse (j : ℤ) {X Y : CW.{u}} (f : BasedMap X.val Y.val)
    (g : BasedMap Y.val X.val) (h : g.comp f = BasedMap.id X.val) (x : V.H j X) :
    V.push j g (V.push j f x) = x := by
  have e := V.composition j f g
  rw [h,V.identity] at e
  exact DFunLike.congr_fun e.symm x

/-- The homeomorphism using the new complement coordinate identifies
the suspension of the n-sphere with the next linearization sphere. -/
def sphereMap (n : ℕ) :
    V.H (n+1 : ℤ) (sus (sphereCW n)) ≃+ V.H (n+1 : ℤ) (sphereCW (n+1)) where
  toFun := V.push _ (X := sus (sphereCW n)) (Y := sphereCW (n+1)) (Linearize.sphereStep n)
  invFun := V.push _ (X := sphereCW (n+1)) (Y := sus (sphereCW n)) (Linearize.unstep n)
  left_inv := push_inverse V _ _ _
    (BasedMap.ext fun x => (Linearize.sphereHomeo n).symm_apply_apply x)
  right_inv := push_inverse V _ _ _
    (BasedMap.ext fun x => (Linearize.sphereHomeo n).apply_symm_apply x)
  map_add' := map_add _

def sphereShift (n : ℕ) :
    V.H (n : ℤ) (sphereCW n) ≃+ V.H ((n+1 : ℕ) : ℤ) (sphereCW (n+1)) :=
  (V.shift n (sphereCW n) _).trans (sphereMap V n)

variable {T U : Theory.{u}}

/-- Once a coefficient comparison is fixed, both suspension laws determine
the desired comparison in top degree on every sphere. -/
def onSpheres (t : T.H 0 (sphereCW 0) ≃+ U.H 0 (sphereCW 0)) :
    ∀ n : ℕ, T.H n (sphereCW n) ≃+ U.H n (sphereCW n) :=
  Nat.rec (motive := fun n => T.H n (sphereCW n) ≃+ U.H n (sphereCW n)) t
    (fun n e => (sphereShift T n).symm.trans (e.trans (sphereShift U n)))

lemma commutes_on_spheres
    (t : T.H 0 (sphereCW 0) ≃+ U.H 0 (sphereCW 0))
    (a : ∀ j X, T.H j X ≃+ U.H j X)
    (nat : ∀ j {X Y : CW.{u}} (f : BasedMap X.val Y.val) x,
      a j Y (T.push j f x) = U.push j f (a j X x))
    (hs : ∀ (n : ℕ) x, a n (sphereCW n) x = onSpheres t n x)
    (n : ℕ) (x : T.H n (sphereCW n)) :
    a (n+1 : ℤ) (sus (sphereCW n)) (T.shift n _ _ x) =
      U.shift n _ _ (a n (sphereCW n) x) := by
  apply (sphereMap U n).injective
  rw [hs n]
  refine (nat (n+1 : ℤ) (X := sus (sphereCW n)) (Y := sphereCW (n+1))
    (Linearize.sphereStep n) _).symm.trans ?_
  refine (hs (n+1) (sphereShift T n x)).trans ?_
  exact congrArg (fun z => sphereShift U n (onSpheres t n z))
    ((sphereShift T n).symm_apply_apply x)

/-- The discrepancy of two successive comparison maps is a natural
automorphism in a single degree. -/
def discrepancy (a : ∀ j X, T.H j X ≃+ U.H j X) (j : ℤ) (X : CW.{u}) :
    U.H j X ≃+ U.H j X :=
  (a j X).symm.trans ((T.shift j X (Stages.susCW X)).trans
    ((a (j+1) (sus X)).trans (U.shift j X (Stages.susCW X)).symm))

lemma discrepancy_nat (a : ∀ j X, T.H j X ≃+ U.H j X)
    (nat : ∀ j {X Y : CW.{u}} (f : BasedMap X.val Y.val) x,
      a j Y (T.push j f x) = U.push j f (a j X x))
    (j : ℤ) {X Y : CW.{u}} (f : BasedMap X.val Y.val) (z : U.H j X) :
    discrepancy a j Y (U.push j f z) = U.push j f (discrepancy a j X z) := by
  obtain ⟨x,rfl⟩ := (a j X).surjective z
  apply (U.shift j Y (Stages.susCW Y)).injective
  rw [U.natural j f (Stages.susCW X),← nat]
  simp only [discrepancy, AddEquiv.trans_apply, AddEquiv.symm_apply_apply,
    AddEquiv.apply_symm_apply]
  rw [T.natural j f (Stages.susCW X)]
  exact nat (j+1) (X := sus X) (Y := sus Y) (suspMap f) _

variable (A : Type u) [AddCommGroup A]

lemma negative (j : ℤ) (hj : j < 0) (X : CW.{u}) :
    Subsingleton ((Singular.theory A).H j X) := by
  have hz : Limits.IsZero ((red X.val).X j) :=
    (P202.RelativeSingularChains.ordinary_negative ℤ ℤ (Ordinary.pt X.val) j hj).1
  have ho : Limits.IsZero (ordinary A j X) :=
    (HomologicalComplex.ExactAt.of_isZero
      ((P202Specs.UniversalCoefficientsHomology.tensorFunctor ℤ A).map_isZero hz)).isZero_homology
  exact ModuleCat.subsingleton_of_isZero ho

lemma commutes
    (t : T.H 0 (sphereCW 0) ≃+ (Singular.theory A).H 0 (sphereCW 0))
    (a : ∀ j X, T.H j X ≃+ (Singular.theory A).H j X)
    (nat : ∀ j {X Y : CW.{u}} (f : BasedMap X.val Y.val) x,
      a j Y (T.push j f x) = (Singular.theory A).push j f (a j X x))
    (hs : ∀ (n : ℕ) x, a n (sphereCW n) x = onSpheres t n x)
    (j : ℤ) (X : CW.{u}) (s : IsObject (suspension X.val)) (x : T.H j X) :
    a (j+1) (Susp X s) (T.shift j X s x) = (Singular.theory A).shift j X s (a j X x) := by
  apply ((Singular.theory A).shift j X s).symm.injective
  rw [AddEquiv.symm_apply_apply]
  rcases lt_or_ge j 0 with hj|hj
  · exact (negative A j hj X).elim _ _
  obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le hj
  have h : ∀ z, discrepancy a n (sphereCW n) z = z := by
    intro z
    obtain ⟨y,rfl⟩ := (a n (sphereCW n)).surjective z
    simp only [discrepancy, AddEquiv.trans_apply, AddEquiv.symm_apply_apply]
    rw [commutes_on_spheres t a nat hs,AddEquiv.symm_apply_apply]
  have all := EMHomologyRigidity.rigid A (Singular.theory A) (fun _ _ => AddEquiv.refl _)
    (Singular.ordinaryTheory A) (sphere_vanishing A) n (sphereCW n).property
    (discrepancy a n) (discrepancy_nat a nat n) h X (a n X x)
  simp only [discrepancy,AddEquiv.trans_apply,AddEquiv.symm_apply_apply] at all
  exact all

abbrev Coeff := cov.{u,u} A ≅ cov.{u,u} A

def act (c : Coeff A) (j : ℤ) (X : CW.{u}) :
    ordinary A j X ≃+ ordinary A j X :=
  ((homologyFunctor _ (ComplexShape.down ℤ) j).mapIso
    (c.app (red X.val))).toLinearEquiv.toAddEquiv

lemma act_nat (c : Coeff A) (j : ℤ) {X Y : CW.{u}}
    (f : BasedMap X.val Y.val) (x : ordinary A j X) :
    act A c j Y (Singular.map A j f x) = Singular.map A j f (act A c j X x) := by
  have h := c.hom.naturality (OrdinarySpec.push f)
  have h' := congrArg (fun g => homologyMap g j) h
  rw [homologyMap_comp,homologyMap_comp] at h'
  exact ConcreteCategory.congr_hom h' x

/-- Fix the target identifications by maps on the coefficient factor of
the ordinary complexes. The initial identification can be prescribed. -/
theorem normalize (t : T.H 0 (sphereCW 0) ≃+ (Singular.theory A).H 0 (sphereCW 0))
    (β : ∀ j X, T.H j X ≃+ (Singular.theory A).H j X)
    (nat : ∀ j {X Y : CW.{u}} (f : BasedMap X.val Y.val) x,
      β j Y (T.push j f x) = (Singular.theory A).push j f (β j X x)) :
    ∃ (c : ℤ → Coeff A) (η : Homology.Comparison T (Singular.theory A)),
      (∀ x, η.app 0 (sphereCW 0) x = t x) ∧
      ∀ j X, Function.Bijective (η.app j X) ∧
        ∀ x, η.app j X x = act A (c j) j X (β j X x) := by
  let g := fun (n : ℕ) => (β n (sphereCW n)).symm.trans (onSpheres t n)
  choose b k _ hk using fun n => EMCoefficientAction.realize A n (g n)
  let c : ℤ → Coeff A :=
    Int.rec (motive := fun _ => Coeff A) k (fun _ => Iso.refl _)
  let a : ∀ j X, T.H j X ≃+ (Singular.theory A).H j X := fun j X =>
    (β j X).trans (act A (c j) j X)
  have ha (j) {X Y : CW.{u}} (f : BasedMap X.val Y.val) (x : T.H j X) :
      a j Y (T.push j f x) = (Singular.theory A).push j f (a j X x) := by
    simp only [a,AddEquiv.trans_apply,nat]
    exact act_nat A (c j) j f _
  have hs (n : ℕ) (x : T.H n (sphereCW n)) : a n (sphereCW n) x = onSpheres t n x := by
    refine (hk n (β n (sphereCW n) x)).trans ?_
    exact congrArg (onSpheres t n) ((β n (sphereCW n)).symm_apply_apply x)
  exact ⟨c,⟨fun j X => (a j X).toAddMonoidHom,ha,commutes A t a ha hs⟩,
    hs 0,fun j X => ⟨(a j X).bijective,fun _ => rfl⟩⟩

end IndexGeometry.TOP05.EMAssembly.Normalization

noncomputable section
open CategoryTheory JointGeometry.Spectra.Specs HomotopicalAlgebra
open scoped MonoidalCategory
namespace IndexGeometry.TOP05.EMAssembly
open OrthogonalSpec OrthogonalComparison ConvolutionSpec TheoriesSpec LinearizeSpec
open Cohomology (CW Susp IsObject)
open ExactSpec EMAssemblySpec IndexGeometry.TOP05.Sequential
open EMHomologyRigidity (sphereCW)
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

/-- Use the theory with the suspension of the derived tensor product.
The comparison is specified simultaneously on push maps and suspension. -/
lemma spectralModel (P : Presentation.{u}) (E : SequentialSpectrum.{u}) :
    ∃ (T : Homology.Theory.{u}) (r : ∀ j X, T.H j X ≃+ reducedHomology P E j (space X)),
      (∀ j X s x, r (j+1) (Susp X s) (T.shift j X s x) =
        spectralShift P E j X s (r j X x)) ∧
      ∀ j {X Y : CW.{u}} (f : BasedMap X.val Y.val) x,
        r j Y (T.push j f x) = pushMap P E j f (r j X x) := by
  let := P.derived
  let := Exactness.smashAdj P E
  let T := Exactness.homTheory (Exactness.smashF P E) (Exactness.smashSuspension P E)
  let F := P.comparison.functor ⋙ MonoidalCategory.tensorLeft
    (P.comparison.functor.obj (localizeSpectrum.obj E))
  let r : ∀ j X, T.H j X ≃+ reducedHomology P E j (space X) :=
    fun j X => ((Exactness.comparePi P j).app
      (F.obj (localizeSpectrum.obj (Exactness.free X)))).addCommGroupIsoToAddEquiv
  refine ⟨T,r,?_,?_⟩
  · intro j X s x
    exact congrArg (fun z => r (j+1) (Susp X s) (T.shift j X s z))
      ((r j X).symm_apply_apply x).symm
  · intro j X Y f x
    exact ConcreteCategory.congr_hom
      ((Exactness.comparePi P j).hom.naturality (F.map (induced f))) x

section Unit
open private jzero total0 from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Enriched
open scoped OnePoint
variable {Q D : Sp.{u}}

/-- Insert the nonbasepoint of S⁰ in the Day pairing. -/
def insertUnit (d : Day Q (F₀ (sphereCW 0)) D) : restrict Q ≅ restrict D := by
  have : Subsingleton (Total 0 0) := ⟨fun _ _ => total0 (Subsingleton.elim _ _)⟩
  have : Finite (J 0 0) := inferInstanceAs (Finite (Option (Total 0 0)))
  have : DiscreteTopology (space (sphereCW.{u} 0)).val := inferInstanceAs (DiscreteTopology (ULift.{u} (J 0 0)))
  have h : Convolution.tip.{u} ≠ (S 0).point :=
    fun e => OnePoint.coe_ne_infty _ (congrArg ULift.down e)
  have two (x : S.{u} 0) : x = Convolution.tip ∨ x = (S 0).point :=
    (jzero x.down).symm.imp ULift.ext ULift.ext
  let s := fun n => EMSphereAssembly.twoPointSmash (X := space (sphereCW 0))
    Convolution.tip h two _ (Q.property.convenient n)
  exact EMSphereAssembly.seqIso (fun n => (s n).mul (EMSphereAssembly.dayH d n))
    (fun n t y => EMSphereAssembly.day_act d (OrthogonalSpec.circle n t) y Convolution.tip)

lemma insertUnit_apply (d : Day Q (F₀ (sphereCW 0)) D) (n : ℕ) (x : Q.val.level n) :
    (insertUnit d).hom.hom.level n x =
      d.p n 0 x (EnrichedSpec.gen 0 (space (sphereCW 0)) Convolution.tip) :=
  EMSphereAssembly.day_apply d n x Convolution.tip

variable (A : Type u) [AddCommGroup A] (q : Q ⟶ coeff A) (hq : orthWeak q)

/-- Evaluate the Day group at the two-point unit using the replacement
and the chosen coefficient isomorphism on HA. -/
def coefficientAtUnit (hq : orthWeak q) (d : Day Q (F₀ (sphereCW 0)) D)
    (κ : groups (coeff A) 0 ≃+ A) : groups D 0 ≃+ ordinary A 0 (sphereCW 0) :=
  let i := (stableGroupFunctor 0).mapIso (insertUnit d)
  letI : IsIso (inducedPi q 0) := hq 0
  ((i.symm ≪≫ asIso (inducedPi q 0)).addCommGroupIsoToAddEquiv.trans κ).trans
    (Linearize.baseCoeff A)

include hq in
lemma coefficientAtUnit_apply (d : Day Q (F₀ (sphereCW 0)) D)
    (κ : groups (coeff A) 0 ≃+ A) (x : groups Q 0) :
    coefficientAtUnit A q hq d κ ((stableGroupFunctor 0).map (insertUnit d).hom x) =
      Linearize.baseCoeff A (κ (inducedPi q 0 x)) := by
  let i := (stableGroupFunctor 0).mapIso (insertUnit d)
  exact congrArg (fun z => Linearize.baseCoeff A (κ (inducedPi q 0 z)))
    (ConcreteCategory.congr_hom i.hom_inv_id x)

end Unit

/-- Normalize the target of the assembly map for a specified Day model.
For every coefficient identification κ the square at S⁰ uses κ itself
on the replacement and the ordinary zero-chain generator on the target. -/
theorem comparisonOnDay (A : Type u) [AddCommGroup A] (P : Presentation.{u})
    (hw : targetIdentification A) (κ : groups (coeff A) 0 ≃+ A) :
    letI := P.model
    letI := P.strict
    ∀ (Q : Sp.{u}) (q : Q ⟶ coeff A), orthWeak q →
    (∀ X : CW.{u}, orthWeak (show Q ⊗ F₀ X ⟶ out A (space X) from
      fromDay A (space X) q (P.d Q (F₀ X)))) →
    ∀ (T : Homology.Theory.{u}) (d : ∀ j X, T.H j X ≃+ groups (Q ⊗ F₀ X) j),
    (∀ j {X Y : CW.{u}} (f : BasedMap X.val Y.val) x,
      d j Y (T.push j f x) = inducedPi (𝟙 Q ⊗ₘ Fmap f) j (d j X x)) →
    let α := fun j (X : CW.{u}) => inducedPi (fromDay A (space X) q (P.d Q (F₀ X))) j
    ∃ (η : Homology.Comparison T (Singular.theory A))
      (w : ∀ j X, groups (out A (space X)) j ≃+ ordinary A j X),
      (∀ j {X Y : CW.{u}} (f : BasedMap X.val Y.val) a,
        w j Y (inducedPi ((construction A).mapX (X := space X) (Y := space Y) f) j a) =
          Singular.map A j f (w j X a)) ∧
      (∀ a : groups Q 0,
        w 0 (sphereCW 0) (α 0 (sphereCW 0) ((stableGroupFunctor 0).map
          (insertUnit (P.d Q (F₀ (sphereCW 0)))).hom a)) =
          Linearize.baseCoeff A (κ (inducedPi q 0 a))) ∧
      ∀ j X, Function.Bijective (η.app j X) ∧
        ∀ x, η.app j X x = w j X (α j X (d j X x)) := by
  let := P.model
  let := P.strict
  intro Q q hq hα T d hd α
  obtain ⟨w,hw⟩ := hw
  have hi (j : ℤ) (X : CW.{u}) : IsIso (α j X) := hα X j
  let β : ∀ j X, T.H j X ≃+ (Singular.theory A).H j X := fun j X =>
    (d j X).trans ((asIso (α j X)).addCommGroupIsoToAddEquiv.trans (w j X))
  have nat (j) {X Y : CW.{u}} (f : BasedMap X.val Y.val) (x : T.H j X) :
      β j Y (T.push j f x) = (Singular.theory A).push j f (β j X x) := by
    have h := day_natural A q (X := space X) (Y := space Y) f
      (P.d Q (F₀ X)) (P.d Q (F₀ Y)) (𝟙 Q ⊗ₘ Fmap f) (P.maps _ _)
    let H := restriction ⋙ stableGroupFunctor j
    have eq := congrArg H.map h
    rw [Functor.map_comp,Functor.map_comp] at eq
    change w j Y (α j Y (d j Y (T.push j f x))) = Singular.map A j f (w j X (α j X (d j X x)))
    rw [hd]
    exact (congrArg (w j Y) (ConcreteCategory.congr_hom eq (d j X x))).trans (hw j f _)
  let i := P.d Q (F₀ (sphereCW 0))
  let t := (d 0 (sphereCW 0)).trans (coefficientAtUnit A q hq i κ)
  obtain ⟨c,η,hzero,hη⟩ := Normalization.normalize A (T := T) t β nat
  let v := fun j X => (w j X).trans (Normalization.act A (c j) j X)
  refine ⟨η,v,?_,?_,hη⟩
  · intro j X Y f a
    simp only [v,AddEquiv.trans_apply,hw]
    exact Normalization.act_nat A (c j) j f _
  · intro a
    let z := (stableGroupFunctor 0).map (insertUnit i).hom a
    obtain ⟨x,hx⟩ := (d 0 (sphereCW 0)).surjective z
    have h : v 0 (sphereCW 0) (α 0 (sphereCW 0) (d 0 (sphereCW 0) x)) =
        coefficientAtUnit A q hq i κ (d 0 (sphereCW 0) x) :=
      ((hη 0 (sphereCW 0)).2 x).symm.trans (hzero x)
    rw [hx] at h
    exact h.trans (coefficientAtUnit_apply A q hq i κ a)

/-- On CW wedges a comparison acts by the direct sum of its components.
Cofiber compatibility is `Homology.Comparison.boundary_comm`. -/
lemma wedge_comm {T U : Homology.Theory.{u}} (η : Homology.Comparison T U)
    (j : ℤ) {J : Type u} (X : J → CW.{u})
    (w : IsObject (Spaces.bouquet (fun i => (X i).val))) :
    (η.app j ⟨_,w⟩).comp (Homology.inclusions T.toGradedFunctor j X w) =
      (Homology.inclusions U.toGradedFunctor j X w).comp
        (DirectSum.map (fun i => η.app j (X i))) := by
  classical
  apply DirectSum.addHom_ext
  intro i x
  simp only [AddMonoidHom.comp_apply,Homology.inclusions,DirectSum.map_of,
    DirectSum.toAddMonoid_of]
  exact η.natural j (X := X i) (Y := ⟨_,w⟩)
    (wedgeInclusion (fun k => (X k).val) i) x

theorem comparisonSuspension_of_stable
    (hw : ∀ (A : Type u) [AddCommGroup A], targetIdentification A)
    (hs : ∀ (A : Type u) [AddCommGroup A] (P : Presentation.{u}), stableAssembly A P) :
    EMAssemblySpec.comparisonSuspension.{u} := by
  intro A inst P
  let := P.model
  let := P.strict
  obtain ⟨Q,q,hQ,hq,hα⟩ := hs A P
  obtain ⟨T,r,shift,nat⟩ := spectralModel P (restrict (coeff A))
  obtain ⟨ρ,hρ,hmap⟩ := dayComparison_descent A q P hq hQ
  let d := fun j X => (r j X).trans (ρ j X).addCommGroupIsoToAddEquiv
  have hd (j) {X Y : CW.{u}} (f : BasedMap X.val Y.val) (x : T.H j X) :
      d j Y (T.push j f x) = inducedPi (𝟙 Q ⊗ₘ Fmap f) j (d j X x) := by
    unfold d
    rw [AddEquiv.trans_apply,nat]
    exact ConcreteCategory.congr_hom (hmap j f) (r j X x)
  obtain ⟨κ⟩ := (Linearize.stable A (construction A).coeff).2.1
  obtain ⟨η,w,hn,_,he⟩ := comparisonOnDay A P (hw A) κ Q q hq hα T d hd
  refine ⟨construction A,Q,q,hq,hQ,freeCof P,freeIso,?_,T,Singular.theory A,η,r,
    fun _ _ => AddEquiv.refl _,d,w,Singular.ordinaryTheory A,?_,shift,nat,hd,hn,he⟩
  · intro X x
    exact congrArg (fun g : BasedMap X.val _ => g x) (freeComparison X).choose_spec
  · intro j X x
    exact (ConcreteCategory.congr_hom (hρ j X).symm (d j X x)).trans
      (ConcreteCategory.congr_hom (ρ j X).hom_inv_id (r j X x))

/-- The assembly map with the canonical derived and ordinary shifts. -/
theorem comparisonSuspension : EMAssemblySpec.comparisonSuspension.{u} :=
  comparisonSuspension_of_stable (fun A _ => ConeChains.target A)
    (fun A _ P => assembly_weak A P (ConeChains.target A))

lemma forgetSuspension (h : EMAssemblySpec.comparisonSuspension.{u}) :
    EMAssemblySpec.comparison.{u} := by
  intro A inst P
  let := P.model
  let := P.strict
  obtain ⟨c,Q,q,hq,hQ,hF,_,_,T,U,η,r,e,d,w,ho,_,_,hr,hd,hw,he⟩ := h A P
  exact ⟨c,Q,q,hQ,hq,hF,T,U,η,r,e,d,w,ho,hr,hd,hw,he⟩

theorem comparison_of_stable
    (hw : ∀ (A : Type u) [AddCommGroup A], targetIdentification A)
    (hs : ∀ (A : Type u) [AddCommGroup A] (P : Presentation.{u}), stableAssembly A P) :
    EMAssemblySpec.comparison.{u} :=
  forgetSuspension (comparisonSuspension_of_stable hw hs)

theorem comparison : EMAssemblySpec.comparison.{u} :=
  forgetSuspension comparisonSuspension

end IndexGeometry.TOP05.EMAssembly
