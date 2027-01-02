import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result5_4
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.DirectImage
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Symbol

noncomputable section
open scoped OnePoint unitInterval Manifold
open IndexGeometry.GEO12 Topology
namespace IndexGeometry.TOP05.TopIndex
open IndexNormalSpec DirectImageSpec SymbolSpec TopIndexSpec ThomIsoSpec
open DirectImageIndependence (musical matrixAt matrix_cont matrix_inv)
open IndexNormal (chartTM)
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
variable {M : Manifold} {n : ℕ}

section
open Bundle
open scoped ContDiff
def lower (g : RiemannianMetric M) (z : TM M) : CoT M :=
  ⟨z.1,(g.g z.1 z.2).toContinuousLinearMap⟩

lemma coord (g : RiemannianMetric M) (x : M) (z : TM M) (hz : z.1 ∈ (chartTM x).baseSet) :
    (Symbol.ctChart x (lower g z)).2 = matrixAt g x z.1 (chartTM x z).2 := by
  let e := chartTM x
  let u := trivializationAt ℝ (Bundle.Trivial M ℝ) x
  ext w
  change u.continuousLinearMapAt ℝ z.1 ((lower g z).snd (e.symmL ℝ _ w)) = _
  rw [u.continuousLinearMapAt_apply_of_mem ℝ (show z.1 ∈ u.baseSet from Set.mem_univ _),
    ← e.continuousLinearMapAt_apply_of_mem ℝ hz z.2]
  change g.g z.1 z.2 _ = g.g z.1 (e.symmL ℝ _ (e.continuousLinearMapAt ℝ _ z.2)) _
  rw [e.symmL_continuousLinearMapAt hz]
  rfl

/-- In tangent and dual charts the musical isomorphism is the metric matrix.
Its inverse varies continuously since every matrix is invertible. -/
def duality (g : RiemannianMetric M) : TM M ≃ₜ CoT M := by
  let a : TM M ≃ CoT M := {
    toFun := lower g
    invFun := fun y => ⟨y.proj,(musical g y.proj).symm y.snd.toLinearMap⟩
    left_inv := by
      intro z
      change (⟨z.1,(musical g z.1).symm (musical g z.1 z.2)⟩ : TM M) = z
      rw [LinearEquiv.symm_apply_apply]
    right_inv := by
      rintro ⟨x,v⟩
      change (⟨x,(musical g x ((musical g x).symm v.toLinearMap)).toContinuousLinearMap⟩ : CoT M) = _
      rw [LinearEquiv.apply_symm_apply]
      rfl }
  refine ⟨a,continuous_iff_continuousAt.mpr ?_,continuous_iff_continuousAt.mpr ?_⟩
  · intro z
    rw [FiberBundle.continuousAt_totalSpace]
    have c : Continuous (fun z : TM M => z.1) := FiberBundle.continuous_proj (Model M) (TangentSpace M.model)
    have hx : z.1 ∈ (chartTM z.1).baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
    refine ⟨c.continuousAt,?_⟩
    have h := ((matrix_cont g _ _ hx).comp_of_eq (c.continuousAt (x := z)) rfl).clm_apply
      ((chartTM z.1).toOpenPartialHomeomorph.continuousAt (show z ∈ (chartTM z.1).source from
        FiberBundle.mem_trivializationAt_proj_source)).snd
    apply h.congr_of_eventuallyEq
    filter_upwards [c.continuousAt ((chartTM z.1).open_baseSet.mem_nhds hx)] with w hw
    exact coord g _ w hw
  · intro y
    rw [FiberBundle.continuousAt_totalSpace]
    have c := (base M).continuous
    have hx : y.1 ∈ (chartTM y.1).baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
    refine ⟨c.continuousAt,?_⟩
    have h := ((matrix_inv g _ _ hx).contDiffAt_map_inverse (n := 2)).continuousAt.comp_of_eq
      ((matrix_cont g _ _ hx).comp_of_eq (c.continuousAt (x := y)) rfl) rfl
    apply (h.clm_apply ((Symbol.ctChart y.1).toOpenPartialHomeomorph.continuousAt
      (show y ∈ (Symbol.ctChart y.1).source from FiberBundle.mem_trivializationAt_proj_source)).snd).congr_of_eventuallyEq
    filter_upwards [c.continuousAt ((chartTM y.1).open_baseSet.mem_nhds hx)] with w hw
    symm
    apply (matrix_inv g _ _ hw).inverse_apply_eq.mpr
    apply Eq.symm
    exact (coord g y.1 (a.symm w) hw).symm.trans (congrArg
      (fun t => (Symbol.ctChart y.1 t).2) (a.apply_symm_apply w))
end

open Products (pb pb_of)
open GluingSpec ProductSpec Gluing
section
variable {X Y : Type} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]

def liftMap (d : X ≃ₜ Y) : C(OnePoint X,OnePoint Y) :=
  ⟨d.onePointCongr,d.onePointCongr.continuous⟩

def change (d : X ≃ₜ Y) : Kc Y ≃+ Kc X :=
  { toFun := Support.restrict (liftMap d) _ (pb_of _) ∞ ∞ rfl
    invFun := Support.restrict (liftMap d.symm) _ (pb_of _) ∞ ∞ rfl
    left_inv := fun z => Subtype.ext (Support.roundtrip (liftMap d.symm) (liftMap d)
      _ _ (pb_of _) (pb_of _) d.onePointCongr.apply_symm_apply z.val)
    right_inv := fun z => Subtype.ext (Support.roundtrip (liftMap d) (liftMap d.symm)
      _ _ (pb_of _) (pb_of _) d.onePointCongr.symm_apply_apply z.val)
    map_add' := fun z w => Subtype.ext (map_add (pb (liftMap d)) z.val w.val) }

lemma readChange {P : Pair.{0}} {j : X → P.space} {u : Kc X ≃+ KU P 0}
    (h : Reads P j u) (d : X ≃ₜ Y) :
    Reads P (j ∘ d.symm) ((change d).trans u) := by
  obtain ⟨e,p,hp,hj,he,hu⟩ := h
  let := compactPair P.closed
  let := hausdorffPair P.closed
  refine ⟨e.trans d.onePointCongr,p.comp (pb (liftMap d)),?_,?_,
    BundleGroup.composition ⟨e,e.continuous⟩ (liftMap d) p _ he (pb_of _),?_⟩
  · rw [Homeomorph.trans_apply,hp]; rfl
  · intro y
    rw [Function.comp_apply,Homeomorph.trans_apply,hj]
    exact congrArg OnePoint.some (d.apply_symm_apply y)
  · exact fun x => hu (change d x)

def reflect (n : ℕ) : Ambient n ≃ₜ Ambient n :=
  ⟨⟨mirror,mirror,by intro x; simp [mirror],by intro x; simp [mirror]⟩,
    continuous_fst.prodMk continuous_snd.neg,continuous_fst.prodMk continuous_snd.neg⟩

lemma reflectedExtension {P : Pair.{0}} {j : Inside P → Ambient n} {a : KU P 0 →+ Kc (Ambient n)}
    (h : ExtendsByZero P j a) :
    ExtendsByZero P (mirror ∘ j) ((change (reflect n)).toAddMonoidHom.comp a) := by
  obtain ⟨c,p,hc,hs,hp,ha⟩ := h
  let := compactPair P.closed
  let := hausdorffPair P.closed
  let f := liftMap (reflect n)
  refine ⟨c.comp f,(pb f).comp p,?_,?_,BundleGroup.composition f c _ _ (pb_of f) hp,?_⟩
  · intro u
    change c ↑((reflect n) ((reflect n).symm (j u))) = _
    rw [Homeomorph.apply_symm_apply,hc]
  · intro z hz
    apply hs
    rintro ⟨u,hu⟩
    exact hz ⟨u,(reflect n).onePointCongr.injective
      ((congrArg OnePoint.some ((reflect n).apply_symm_apply (j u))).trans hu)⟩
  · exact fun x => congrArg (pb f) (ha x)
end

section
variable [T2Space (CoT M)] [LocallyCompactSpace (CoT M)]
lemma symbols (hc : Closed M) (J : KC M →+ ℤ) : Symbols (change (Symbol.reflection M)) J := by
  intro E F m P hp
  let := hc.1
  obtain ⟨_,_,_,_,_,_,_,z,a,ha,hz,h⟩ := Symbol.construction hc P hp
  have eq : a = Symbol.reflection M := Homeomorph.ext ha
  subst a
  have e : change (Symbol.reflection M) z = z :=
    Subtype.ext (hz _ (pb_of (liftMap (Symbol.reflection M))))
  exact ⟨z,e,congrArg J e,fun l r => (h l r).1⟩

/-- Reflect the chart on the base, the complex frame on the normal quotient,
and the collapse map on the ambient space. The reflected generator cancels
the last pullback. The pullback on the input remains. -/
lemma compute {i : M → V n} {C : TM M → EndV n} (T : Tube i C)
    (h : RiemannianMetric M) (B : Theory) {b : Coordinates} {J : KC M →+ ℤ}
    {g : RiemannianMetric M} [LocallyCompactSpace (Cot M g)] [T2Space (Cot M g)]
    {f : Kc (Cot M g) →+ Kc (Ambient n)} (hf : Computes B g h T f)
    (e : Cot M g ≃ₜ CoT M) (he : ∀ y, e y = ⟨y.1,y.2.toContinuousLinearMap⟩)
    (hj : ∀ x, J x = b n (f (change e x))) :
    Computation b (change (Symbol.reflection M)) J i C T h B := by
  obtain ⟨d,u,a,hd,hu,ha,hf⟩ := hf
  have hread := readChange hu e
  let r := reflect n
  refine ⟨d.trans e,(change e).trans u,a,_,change r,?_,hread,
    readChange hread (Symbol.reflection M),?_,?_,ha,reflectedExtension ha,
    ⟨r,_,fun _ => rfl,pb_of (liftMap r),fun _ => rfl⟩,fun _ => rfl,?_⟩
  · intro z
    rw [Homeomorph.trans_apply,hd,he]
    exact ⟨rfl,rfl⟩
  · intro z
    let w : TM M := ⟨z.1,-z.2⟩
    have hw : flip ((d.trans e) z) = (d.trans e) w := by
      rw [Homeomorph.trans_apply,Homeomorph.trans_apply,hd,hd,he,he]
      simp only [w,SymbolSpec.flip,map_neg]
    rw [hw,Homeomorph.symm_apply_apply]
    exact Prod.ext rfl (map_neg (D i z.1) z.2)
  · intro z v
    rw [T.complex]
    simp [mirror,rot]
  · have eq (x) : J x = b n (a (thom T.A B.e B.r B.m 0 (u (change e x)))) :=
      (hj x).trans (congrArg (b n) (hf _))
    intro x
    refine ⟨eq x,?_⟩
    exact (congrArg (b n) ((change r).symm_apply_apply _)).trans (eq _).symm

end

open DirectImageStable DirectImageProducts Products ProductOperator
section
open BundleKSpec (ofBundle rankAt)
lemma baseRank : ∃ b : Kc (Ambient 0) ≃+ ℤ, ∀ x,
    b x = rankAt ℂ (↑(0 : Ambient 0) : OnePoint (Ambient 0)) x.val := by
  classical
  let X := OnePoint (Ambient 0)
  let x : X := ↑(0 : Ambient 0)
  let : Finite X := by unfold X; infer_instance
  let : DiscreteTopology X := inferInstance
  let E : PlaneBundle ℂ X := {
    rank := ⟨fun y => if y = x then 1 else 0,continuous_of_discreteTopology⟩
    part n := JointTopology.VBundle.trivial ℂ _ n
    dimension n := Module.finrank_fin_fun ℂ }
  have h : rankAt ℂ ∞ (ofBundle E) = 0 := by
    rw [rankBundle]
    simp [E,x]
    exact OnePoint.infty_ne_coe _
  let u : Kc (Ambient 0) := ⟨ofBundle E,(BundleK.evaluation_zero_iff _ _).mpr h⟩
  let f := (rankAt ℂ x).comp (BundleKSpec.evaluation ℂ (∞ : X)).ker.subtype
  have hu : f u = 1 := by
    change rankAt ℂ x (ofBundle E) = 1
    rw [rankBundle]
    simp [E]
  have bij : Function.Bijective f := by
    constructor
    · intro a b hab
      apply Subtype.ext
      apply Symbol.byRank
      intro y
      induction y using OnePoint.rec with
      | infty => exact (Support.rankZero _ a).trans (Support.rankZero _ b).symm
      | coe y => rw [Subsingleton.elim y (0 : Ambient 0)]; exact hab
    · exact fun m => ⟨m • u,by rw [map_zsmul,hu]; simp⟩
  exact ⟨AddEquiv.ofBijective f bij,fun _ => rfl⟩
end

/-- The graph of the projection from the trivial disk bundle identifies its
relative pair with the product pair. Excision and the Thom isomorphism
therefore give bijectivity of the external product. -/
lemma boxBij (P : Pair.{0}) {r : ℕ} {m : (trivial r).Metric}
    (D : Data DirectImageSpec.pt (trivial r) m) :
    Function.Bijective (fun x : R P =>
      boxK P (spherePair D) x (idx (spherePair D) (RelativeKSpec.mk D.model.rep))) := by
  let H := ThomIso.data P (extra P r) (extraMetric P m)
  obtain ⟨p,hp,s,hs⟩ := ThomIso.pullClass H D (toPt P)
    (ThomIso.projection (P := P) (Q := DirectImageSpec.pt) (toPt P) (trivial r))
    (fun _ => Function.bijective_id) (fun _ _ _ => rfl)
  let f : C((relative H).space,(prod P (spherePair D)).space) :=
    ⟨fun y => (KoszulSpec.base (extra P r) (extraMetric P m) y,p y),(KoszulSpec.base (extra P r) (extraMetric P m)).continuous.prodMk p.continuous⟩
  have hf : Set.MapsTo f (relative H).sub (prod P (spherePair D)).sub :=
    fun _ i => Or.symm (Or.imp (fun j => s j) id i)
  have face (y) : y ∈ (relative H).sub ↔ f y ∈ (prod P (spherePair D)).sub := by
    change (_ ∨ _) ↔ (KoszulSpec.base (extra P r) (extraMetric P m) y ∈ P.sub ∨ Thom.normSq _ m (p y).val = 1)
    rw [hp,or_comm]
    rcases y with ⟨⟨n,⟨⟨x,hx⟩,v⟩⟩,_⟩
    subst n
    rfl
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨⟨n,⟨⟨x,hx⟩,v⟩⟩,hv⟩ ⟨⟨l,⟨⟨y,hy⟩,z⟩⟩,hz⟩ a
      subst n l
      have b : x = y := congrArg Prod.fst a
      subst y
      have t := congrArg (fun w => w.2.val) a
      change (p _).val = (p _).val at t
      rw [hp,hp] at t
      have eq : v = z := ThomIso.point_injective (P := DirectImageSpec.pt) (trivial r) () t
      subst z
      rfl
    · rintro ⟨x,⟨⟨n,⟨⟨⟨⟩,hy⟩,z⟩⟩,hz⟩⟩
      subst n
      let t : Thom.Disk (extra P r) (extraMetric P m) := ⟨(extra P r).point x z,hz⟩
      exact ⟨t,Prod.ext rfl (Subtype.ext (hp t))⟩
  have ex := ThomIso.Line.excise _ _ f hf (by
    refine ⟨fun y h => mt (face y).mpr h,bij.1.injOn,?_⟩
    intro y h
    obtain ⟨z,rfl⟩ := bij.2 y
    exact ⟨z,mt (face z).mp h,rfl⟩)
  obtain ⟨B⟩ := DirectImage.theory
  obtain ⟨a,ha⟩ := B.iso _ _ _ H 0
  let t := fun x : R P => boxK P (spherePair D) x (idx (spherePair D) (RelativeKSpec.mk D.model.rep))
  have eq (x) : a x = res _ _ f hf (t x) := by
    rw [ha,thom,act_zero,hs,← res_idx]
    have e := boxK_nat P (spherePair H) P (spherePair D)
      (ContinuousMap.id _) (fun _ i => i) p s x (idx (spherePair D) (RelativeKSpec.mk D.model.rep))
    rw [res_id] at e
    rw [e,res_comp]
    rfl
  exact ⟨fun x y h => a.injective (by rw [eq,eq,show t x = t y from h]),fun y => by
    obtain ⟨x,hx⟩ := a.surjective (res _ _ f hf y)
    exact ⟨x,ex.1 ((eq x).symm.trans hx)⟩⟩

lemma extendIso (P : Pair.{0}) (k : Inside P ≃ₜ Ambient n) :
    ∃ a : KU P 0 ≃+ Kc (Ambient n), ExtendsByZero P k a.toAddMonoidHom := by
  let j : Ambient n → P.space := Subtype.val ∘ k.symm
  obtain ⟨u,d,p,hp,hj,ht,hu⟩ := DirectImageIndependence.readsExists P j
    (P.closed.isOpen_compl.isOpenEmbedding_subtypeVal.comp k.symm.isOpenEmbedding)
    (by unfold j; rw [Set.range_comp,k.symm.surjective.range_eq,Set.image_univ,Subtype.range_val]; rfl)
  let := compactPair P.closed
  let := hausdorffPair P.closed
  let f : C(OnePoint (Ambient n),Products.space P) := ⟨d.symm,d.symm.continuous⟩
  refine ⟨u.symm,f,pb f,?_,?_,pb_of f,?_⟩
  · intro x
    apply d.symm_apply_eq.mpr
    simpa only [j,Function.comp_apply,k.symm_apply_apply] using (hj (k x)).symm
  · intro x hx
    induction x using OnePoint.rec with
    | infty => exact d.symm_apply_eq.mpr hp.symm
    | coe y => exact (hx ⟨k.symm y,congrArg OnePoint.some (k.apply_symm_apply y)⟩).elim
  · intro x
    obtain ⟨y,rfl⟩ := u.surjective x
    change (u.symm (u y)).val = _
    rw [u.symm_apply_apply,hu]
    exact (Support.roundtrip f ⟨d,d.continuous⟩ _ p (pb_of f) ht d.apply_symm_apply y.val).symm

local instance ambientLocal (r : ℕ) : LocallyCompactSpace (Ambient r) := inferInstance
local instance ambientHaus (r : ℕ) : T2Space (Ambient r) := inferInstance

def Step (n : ℕ) (a : Kc (Ambient n) ≃+ Kc (Ambient (n+1))) : Prop :=
  (∀ B, BottProduct B n 1 a.toAddMonoidHom) ∧
  ∀ {M : Manifold}, Closed M → ∀ {g : RiemannianMetric M}
    [LocallyCompactSpace (Cot M g)] [T2Space (Cot M g)] (F : Family M g), Formula F →
    ∀ (i : M → V n) (hi : Embedded i) x,
      F (stabilize 1 i) (stabilized i hi 1) x = a (F i hi x)

/-- Choose a single external product operator before choosing any manifold.
Use the compatible product chart to verify that this operator computes
stabilization for every direct image satisfying the Thom formula. -/
lemma step (n : ℕ) : ∃ a, Step n a := by
  obtain ⟨m,D,w,a,hw,ha,mul⟩ := bott n 1
  let P := infinityPair n
  let Q := spherePair D
  let j := (ambientEquiv n).symm
  let l := ((insideProd P Q).symm.trans (j.prodCongr w.symm)).trans
    (unpackBlocks n 1).symm.toHomeomorph
  obtain ⟨p,hp⟩ := extendIso P j
  obtain ⟨q,hq⟩ := extendIso (prod P Q) l
  have bij : Function.Bijective a := by
    have eq : (⇑a) = (⇑q) ∘ (fun x => boxK P Q x (idx Q (RelativeKSpec.mk D.model.rep))) ∘ p.symm := by
      funext x
      obtain ⟨x,rfl⟩ := p.surjective x
      simp only [Function.comp_apply,AddEquiv.symm_apply_apply]
      exact mul P j _ hp l _ hq (product_apply j w) x
    rw [eq]
    exact q.bijective.comp ((boxBij P D).comp p.symm.bijective)
  refine ⟨AddEquiv.ofBijective a bij,ha,?_⟩
  intro M hc g _ _ F hF i hi x
  obtain ⟨B⟩ := DirectImage.theory
  obtain ⟨C,hC⟩ := IndexNormal.splittingExists i hc hi
  obtain ⟨T,_⟩ := DirectImageTubes.tubes i hc hi C hC ∅ isCompact_empty Set.univ
    isOpen_univ (Set.subset_univ _)
  let H := ThomIso.data T.P (extra T.P 1) (extraMetric T.P m)
  obtain ⟨k,hk⟩ := (ThomIso.complexThom.1 T.P T.E).2.2 T.g (extra T.P 1) (extraMetric T.P m)
  let J := ThomIso.data T.P _ k
  obtain ⟨c,d,v,hv,hd,hface,ad,av,iter⟩ := iteration_product T.A D H J B hk
  obtain ⟨S,s,b,bo,rs,rl,bl,bs,h,h0,h1,hh⟩ := geometry hi T J D w H c d v hk hw hv hd hface
  obtain ⟨u,hu⟩ := extend_open (both T.A H c) b bo
  obtain ⟨z,hz⟩ := extend_open _ _ (product_open T.tube w)
  obtain ⟨t,ht⟩ := extend_open _ _ S.opened
  have eq : a.comp (F i hi) = F _ (stabilized i hi 1) := by
    apply (DirectImage.computes_iff hF (stabilized i hi 1) (split_stab hi hC) (S.tube T J) g B _).mp
    obtain ⟨e,y,o,he,hy,ho,hf⟩ := hF i hi C hC T g B
    refine ⟨e,y,t,he,hy,ht,?_⟩
    intro X
    have sm : Set.MapsTo s (both T.A H c).sub (relative J).sub := by
      intro u hu
      rw [← h1]
      exact hh u hu 1
    rw [AddMonoidHom.comp_apply,hf,mul _ _ _ ho _ _ hz (product_apply T.k w)]
    let Y := thom J B.e B.r B.m 0 (y X)
    have hom := res_hom _ _ (f := ⟨d,d.continuous⟩) (g := s) (h := ad) (l := sm) h h0 h1 hh Y
    exact (extend_res _ av hu hz bl rl _).symm.trans
      ((congrArg u ((iter (y X)).symm.trans hom)).trans (extend_res s sm hu ht bs rs Y))
  exact (DFunLike.congr_fun eq x).symm
section
def weighted (n : ℕ) (t : I) : (V n × V n) →L[ℝ] V (n+n) :=
  (cut n n).symm.toContinuousLinearMap.comp
    (((1-t.val) • ContinuousLinearMap.fst ℝ (V n) (V n)).prod
      (t.val • ContinuousLinearMap.snd ℝ (V n) (V n)))

def join (i j : M → V n) (t : I) : M → V (n+n) :=
  weighted n t ∘ fun x => (i x,j x)

lemma join_eq (i j : M → V n) (t : I) (x : M) :
    cut n n (join i j t x) = ((1-t.val) • i x,t.val • j x) :=
  (cut n n).apply_symm_apply _

lemma weightedInj (t : I) {A : Type} {i j : A → V n}
    (hi : Function.Injective i) (hj : Function.Injective j) :
    Function.Injective (fun x => weighted n t (i x,j x)) := by
  intro x y h
  have eq : ((1-t.val) • i x,t.val • j x) = ((1-t.val) • i y,t.val • j y) :=
    (cut n n).symm.injective h
  by_cases ht : t.val = 0
  · apply hi
    simpa [ht] using congrArg Prod.fst eq
  exact hj (smul_right_injective _ ht (congrArg Prod.snd eq))

variable {i j : M → V n}
lemma derivJoin (hi : Embedded i) (hj : Embedded j) (t : I) (z : TM M) :
    D (join i j t) z.1 z.2 = weighted n t (D i z.1 z.2,D j z.1 z.2) := by
  have h := (hi.1.prodMk_space hj.1) z.1
  exact (IndexNormal.derivPost h (weighted n t) z.2).trans
    (congrArg (weighted n t) (IndexNormal.derivPair h z.2))

lemma joinEmbedded (hc : Closed M) (hi : Embedded i) (hj : Embedded j) (t : I) :
    Embedded (join i j t) := by
  let := hc.1
  have h := (weighted n t).contDiff.contMDiff.comp (hi.1.prodMk_space hj.1)
  refine ⟨h,?_,(h.continuous.isClosedEmbedding
    (weightedInj t hi.2.2.injective hj.2.2.injective)).isEmbedding⟩
  intro x u v e
  rw [derivJoin hi hj t ⟨x,u⟩,derivJoin hi hj t ⟨x,v⟩] at e
  exact weightedInj t (hi.2.1 x) (hj.2.1 x) e

lemma joint (hi : Embedded i) (hj : Embedded j) :
    Continuous (fun p : I × TM M => di (join i j p.1) p.2) := by
  have h (a b : I × TM M → V n) (ha : Continuous a) (hb : Continuous b) :
      Continuous (fun p => weighted n p.1 (a p,b p)) :=
    (cut n n).symm.continuous.comp
      (((continuous_const.sub continuous_fst.subtype_val).smul ha).prodMk
        (continuous_fst.subtype_val.smul hb))
  have ci := (IndexNormal.smooth_di hi).continuous.comp
    (continuous_snd (X := I))
  have cj := (IndexNormal.smooth_di hj).continuous.comp
    (continuous_snd (X := I))
  exact ((h _ _ ci.fst cj.fst).prodMk (h _ _ ci.snd cj.snd)).congr
    (fun p => Prod.ext rfl (derivJoin hi hj p.1 p.2).symm)

lemma ends (i j : M → V n) :
    join i j 0 = stabilize n i ∧ join i j 1 = fun x => append (0 : V n) (j x) := by
  constructor <;> funext x <;> apply (cut n n).injective <;> simp [join_eq,stabilize]
end

lemma stab_zero (i : M → V n) : stabilize 0 i = i := by
  funext x
  ext j
  exact congrFun (Fin.append_right_nil (fun k => i x k) (fun _ : Fin 0 => (0 : ℝ)) rfl) j

lemma stab_succ (i : M → V n) (r : ℕ) : stabilize (r+1) i = stabilize 1 (stabilize r i) := by
  funext x
  ext j
  have eq : Fin.append (fun _ : Fin r => (0 : ℝ)) (fun _ : Fin 1 => (0 : ℝ)) =
      fun _ => (0 : ℝ) := by
    funext a
    refine Fin.addCases (fun l => ?_) (fun l => ?_) a <;> simp
  have t := Fin.append_assoc (fun k => i x k) (fun _ : Fin r => (0 : ℝ)) (fun _ : Fin 1 => (0 : ℝ))
  rw [eq] at t
  exact (congrFun t j).symm

section
variable {g : RiemannianMetric M} [LocallyCompactSpace (Cot M g)] [T2Space (Cot M g)]
  (F : Family M g)

lemma congrFamily {i j : M → V n} (hi : Embedded i) (hj : Embedded j) (h : i = j) :
    F i hi = F j hj := by subst j; rfl

/-- Both embeddings deform to the same embedding in the second block. -/
lemma equalDim (hc : Closed M) (iso : Isotopy F) {i j : M → V n}
    (hi : Embedded i) (hj : Embedded j) :
    F (stabilize n i) (stabilized i hi n) = F (stabilize n j) (stabilized j hj n) := by
  have move (u : M → V n) (hu : Embedded u) :
      F (stabilize n u) (stabilized u hu n) = F (join j j 1) (joinEmbedded hc hj hj 1) :=
    (congrFamily F _ (joinEmbedded hc hu hj 0) (ends u j).1.symm).trans
      ((iso (join u j) (joinEmbedded hc hu hj) (joint hu hj)).trans
        (congrFamily F _ _ ((ends u j).2.trans (ends j j).2.symm)))
  exact (move i hi).trans (move j hj).symm

def Consistent (b : Coordinates) : Prop :=
  ∀ {M : Manifold}, Closed M → ∀ {g : RiemannianMetric M}
    [LocallyCompactSpace (Cot M g)] [T2Space (Cot M g)] (F : Family M g), Formula F →
    ∀ {n : ℕ} (i : M → V n) (hi : Embedded i) x,
    b (n+1) (F (stabilize 1 i) (stabilized i hi 1) x) = b n (F i hi x)

/-- Start with rank on the zero plane and invert the chosen product one
complex coordinate at a time. -/
lemma coordinates : ∃ b, Positive b ∧ Consistent b := by
  obtain ⟨b₀,h₀⟩ := baseRank
  choose a ha using step
  let b : Coordinates := Nat.rec (motive := fun n => Kc (Ambient n) ≃+ ℤ)
    b₀ (fun n e => (a n).symm.trans e)
  have eq (n) (x) : b (n+1) (a n x) = b n x := congrArg (b n) ((a n).symm_apply_apply x)
  refine ⟨b,⟨h₀,fun n => ⟨_,(ha n).1,eq n⟩⟩,?_⟩
  intro N hc k _ _ G hG n i hi x
  rw [(ha n).2 hc G hG i hi x,eq]

variable {b : Coordinates}
def value (b : Coordinates) (x : Kc (Cot M g)) (i : M → V n) (hi : Embedded i) :=
  b n (F i hi x)

lemma same (x : Kc (Cot M g)) {i j : M → V n} (hi : Embedded i) (hj : Embedded j)
    (h : i = j) : value F b x i hi = value F b x j hj :=
  congrArg (fun f : Kc (Cot M g) →+ Kc (Ambient n) => b n (f x)) (congrFamily F hi hj h)

lemma invariant (hc : Closed M) (hF : Formula F) (hb : Consistent b)
    (x : Kc (Cot M g)) (i : M → V n) (hi : Embedded i) (r : ℕ) :
    value F b x (stabilize r i) (stabilized i hi r) = value F b x i hi := by
  induction r with
  | zero => exact same F x _ _ (stab_zero i)
  | succ r ih =>
    exact (same F x _ (stabilized _ (stabilized i hi r) 1) (stab_succ i r)).trans
      ((hb hc F hF _ (stabilized i hi r) x).trans ih)

lemma independentValue (hc : Closed M) (hF : Formula F) (iso : Isotopy F)
    (hb : Consistent b) (x : Kc (Cot M g)) {m : ℕ} (i : M → V n) (hi : Embedded i)
    (j : M → V m) (hj : Embedded j) : value F b x i hi = value F b x j hj := by
  have sameN {a c : ℕ} (u : M → V a) (hu : Embedded u) (v : M → V c) (hv : Embedded v)
      (h : a = c) : value F b x u hu = value F b x v hv := by
    subst c
    exact (invariant F hc hF hb x u hu a).symm.trans
      ((congrArg (b (a+a)) (DFunLike.congr_fun (equalDim F hc iso hu hv) x)).trans
        (invariant F hc hF hb x v hv a))
  exact (invariant F hc hF hb x i hi m).symm.trans
    ((sameN _ (stabilized i hi m) _ (stabilized j hj n) (Nat.add_comm _ _)).trans
      (invariant F hc hF hb x j hj n))
end

/-- TOP-05, Theorem 5.4. The reference embedding and metric define one
homomorphism on the intrinsic cotangent space. Every computation gives it. -/
theorem topologicalIndex : TopIndexSpec.result := by
  obtain ⟨b,hb,hs⟩ := coordinates
  obtain ⟨ht,tu,_,direct⟩ := DirectImage.directImage
  refine ⟨Symbol.construction,Symbol.assembly,IndexNormal.properEmbedding,IndexNormal.splittingExists,
    IndexNormal.identification,IndexNormal.bundleIdentification,IndexNormal.independent,
    IndexNormal.metrics,ht,tu,b,hb,?_⟩
  intro N hc
  let := hc.1
  obtain ⟨n,i,hi,he,hd⟩ := GEO12.Support.existsEuclideanEmbedding N
  have hi' : Embedded i := ⟨hi,hd,he.isEmbedding⟩
  obtain ⟨hg,h⟩ := direct N hc
  obtain ⟨g⟩ := hg
  obtain ⟨hl,hh,F,hF,iso,_⟩ := h g
  let := Symbol.haus N
  let := Symbol.localCompact N
  obtain ⟨d,hd⟩ := DirectImage.reference g
  let e := d.symm.trans (duality g)
  have he (y) : e y = ⟨y.1,y.2.toContinuousLinearMap⟩ := by
    obtain ⟨z,rfl⟩ := d.surjective y
    unfold e
    rw [Homeomorph.trans_apply,d.symm_apply_apply,hd]
    rfl
  let J := (b n).toAddMonoidHom.comp ((F i hi').comp (change e).toAddMonoidHom)
  refine ⟨⟨g⟩,⟨n,i,hi'⟩,inferInstance,inferInstance,change (Symbol.reflection N),J,
    ⟨Symbol.reflection N,_,fun _ => rfl,pb_of (liftMap (Symbol.reflection N)),fun _ => rfl⟩,
    symbols hc J,?_⟩
  intro m j hj C hC T k B
  exact compute T k B (hF j hj C hC T k B) e he
    (fun x => independentValue F hc hF iso hs (change e x) i hi' j hj)

end IndexGeometry.TOP05.TopIndex
