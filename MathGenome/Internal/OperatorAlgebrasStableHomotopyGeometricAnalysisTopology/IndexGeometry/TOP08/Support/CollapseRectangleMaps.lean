import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.CollapseComparison
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.CollapseRectangleMaps
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FibreCellularPages
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.CollapseOrientation
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.CollapseCapProductCells

noncomputable section
namespace IndexGeometry.TOP08.CollapseCap
open TOP05.Couples P202.Cellular ThomFamily FibreEvaluationSpec SectionModel
open CollapseDualitySpec CollapseOrientationSpec CollapseComparison
open CategoryTheory CellPages.SectionIncidence
universe u
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {X U V : TopCat.{u}} {p : C(U,X)} {q : C(V,X)} {k l n : ℕ}
section
variable [CWStructure X] {a : classes (bare p l) (n+k+l)} (G : Geometric p q k l n a)

lemma coNegative (r i : ℤ) (h : r < 0) (x : G.S.C.E r i) :
    B G.S.C 1 r i x := by
  rw [(CellPages.coEmpty G.S r i h).elim x 0]
  exact Bzero

lemma chNegative (r i : ℤ) (h : (n : ℤ) < r)
    (y : (translate G.T.couple n).E r i) :
    B (translate G.T.couple n) 1 r i y := by
  have hs : Subsingleton ((translate G.T.couple n).E r i) :=
    CellPages.chEmpty G.T (r-n) (i-n) (by omega)
  rw [hs.elim y 0]
  exact Bzero

lemma paths [ConnectedSpace X] (x y : X) : Joined x y := by
  have closed (S : Set X) (h : ∀ a b, Joined a b → a ∈ S → b ∈ S) : IsClosed S := by
    apply (CWStructure.weak_topology _).mpr
    intro j i
    have : PathConnectedSpace (Disk j) :=
      (convex_closedBall (0 : EuclideanSpace ℝ (Fin j)) 1).isPathConnected
        (Metric.nonempty_closedBall.mpr zero_le_one) |> isPathConnected_iff_pathConnectedSpace.mp
    rcases (characteristic X j i ⁻¹' S).eq_empty_or_nonempty with e | ⟨z,hz⟩
    · rw [e]; exact isClosed_empty
    · rw [Set.eq_univ_of_forall (s := characteristic X j i ⁻¹' S)
        (fun t => h _ _ ⟨(PathConnectedSpace.somePath z t).map
          (characteristic X j i).continuous⟩ hz)]
      exact isClosed_univ
  let S := {z | Joined x z}
  have hc : IsClopen S := And.symm ⟨isClosed_compl_iff.mp
    (closed Sᶜ (fun _ _ j hn e => hn (Joined.trans e j.symm))),
    closed S (fun _ _ j e => Joined.trans e j)⟩
  change y ∈ S
  rw [hc.eq_univ ⟨x,Joined.refl x⟩]
  trivial
end

section
open CellPages CellPages.FibreFrame FibreSectionModel.Layer SectionDegree
variable (O : Operations.{u}) (P : Precomposition O) {o : Orientation p k}

lemma orientedComp (rig : Rigidity o) {x y z : X}
    {v : Square (atPoint p x) (atPoint p y)} {w : Square (atPoint p y) (atPoint p z)}
    {s : Square (atPoint p x) (atPoint p z)}
    (hv : Positive o v) (hw : Positive o w) (hs : Positive o s)
    (m : ℕ) (T : Sectioned pt.{u}) (a : ab O (stage (F p z) m) T) :
    pull O P T (O.liftMap (ptMap v.map) m)
      (pull O P T (O.liftMap (ptMap w.map) m) a) =
    pull O P T (O.liftMap (ptMap s.map) m) a := by
  have e := rig _ _ (hw.comp hv) hs
  rw [ThomFamilies.functorial.2] at e
  have h := upTrack O e m
  change Track (O.liftMap (FibreStableCone.comp (ptMap w.map) (ptMap v.map)) m) _ at h
  rw [FibreThomTower.lift_comp] at h
  rw [← FibreSectionModel.Layer.pre_comp]
  exact pre_track O P T h a

lemma orientedInverse (rig : Rigidity o) {x y : X}
    {v : Square (atPoint p x) (atPoint p y)} {w : Square (atPoint p y) (atPoint p x)}
    (hv : Positive o v) (hw : Positive o w)
    (m : ℕ) (T : Sectioned pt.{u}) (a : ab O (stage (F p x) m) T) :
    pull O P T (O.liftMap (ptMap v.map) m)
      (pull O P T (O.liftMap (ptMap w.map) m) a) = a := by
  rw [orientedComp O P rig hv hw (positiveId o x), ThomFamilies.functorial.1]
  have e : O.liftMap (ident (F p x)) m = ident (stage (F p x) m) := by
    clear a
    induction m with
    | zero => rw [O.start]; rfl
    | succ m ih =>
      rw [FibreStableCone.step_eq,ih,← FibreStableCone.one_eq O]
      exact upId O _
  change pull O P T (O.liftMap (ident (F p x)) m) a = a
  rw [e,pre_id]

theorem coefficientsAt [CWStructure X] [ConnectedSpace X]
    (hp : Spherical p k) (op : Orientation p k) (b : ℤ)
    (M : CellPages.Coordinates (mapsAt O p q k l b))
    (hm : mapTransport O P p q k l b M) :
    ∃ C : Coefficients p q k l O P op b M.sys, C.co = M.atSite := by
  have hd : ∀ j, degreeInjective.{u} j
    | 0 => degreeZero
    | j+1 => Degree.degree j
  have rig : Rigidity op := rigidityOfDegree hp op (hd k)
  obtain ⟨a⟩ := (inferInstance : Nonempty X)
  have pos (x y : X) : ∃ v : Square (atPoint p x) (atPoint p y), Positive op v := by
    obtain ⟨v,hv⟩ := alongExists p hp.1 (paths x y).somePath
    exact ⟨v,positiveAlong op hv⟩
  choose g hg using pos
  let m := l+b.toNat
  let T := fun x => stage (F q x) (k+(-b).toNat)
  let A := stage (F p a) m
  let e : ∀ x, mapsAt O p q k l b x ≃+ ab O A (T x) := fun x =>
    { toFun := pull O P (T x) (O.liftMap (ptMap (g a x).map) m)
      invFun := pull O P (T x) (O.liftMap (ptMap (g x a).map) m)
      map_add' := map_add _
      left_inv := orientedInverse O P rig (hg x a) (hg a x) m (T x)
      right_inv := orientedInverse O P rig (hg a x) (hg x a) m (T x) }
  let u := fun x => (e x).symm.trans (M.atSite x)
  have ev (x) (z) : M.atSite x z = u x (e x z) :=
    (congrArg (M.atSite x) ((e x).symm_apply_apply z)).symm
  refine ⟨⟨a,g a,hg a,M.atSite,u,ev,hm,?_⟩,rfl⟩
  intro x y γ w hw z
  obtain ⟨v,hv⟩ := alongExists p hp.1 γ.symm
  obtain ⟨t,rfl⟩ := (e x).surjective z
  let d := O.liftMap (ptMap w.map) (k+(-b).toNat)
  let f := O.liftMap (ptMap v.map) m
  change M.sys.transport _ (u x (e x t)) = u y (FibreStableCone.post O A d (e x t))
  rw [← ev,hm γ v w hv hw,ev y]
  apply congrArg (u y)
  exact (pull_post O P (O.liftMap (ptMap (g a y).map) m) d
    (pull O P (T x) f t)).trans (congrArg (FibreStableCone.post O A d)
      (orientedComp O P rig (hg a y) (positiveAlong op hv) (hg a x) m (T x) t))

theorem coefficients [CWStructure X] [ConnectedSpace X]
    (hp : Spherical p k) (op : Orientation p k) (b : ℤ)
    (M : CellPages.Coordinates (mapsAt O p q k l b))
    (hm : mapTransport O P p q k l b M) :
    Nonempty (Coefficients p q k l O P op b M.sys) := by
  obtain ⟨C,_⟩ := coefficientsAt O P hp op b M hm
  exact ⟨C⟩
end

lemma liftedImage [CWStructure X] (z : PDSpec.Absolute X n)
    (h : PDSpec.finiteComplex.{u,u} X n z) (hp : Spherical p k) (op : Orientation p k)
    (C : Data (bundle n z h p k hp op) n) (hc : compatible C)
    (a : Collapse (bundle n z h p k hp op) n l) (w : PDSpec.cycles (X := X) ∅ n)
    (ha : Normalized C l a (PDSpec.cls w)) (G : Geometric p q k l n a) :
    let D := bundle n z h p k hp op
    (∀ m v, G.model.lift.b = cls (D := sphere (n+k+l))
      (E := FilteredPairing.R (rebase (CollapseComparison.inclusion X n)
        (source p l CellPages.unitParam))) m v →
      ∃ g : Maps (reducedStage (rebase (CollapseComparison.inclusion X n)
        (source p l CellPages.unitParam)) m) (reducedStage (bare p l) m),
        (∀ y, g.map (G.model.lift.reduction.e m
          ((stage (rebase (CollapseComparison.inclusion X n)
            (source p l CellPages.unitParam)) m).collapse y)) =
          G.model.lift.plain.e m ((stage (bare p l) m).collapse
            ((G.O.liftMap (G.O.liftMap G.model.lift.removeUnit l) m).map
              (((rebaseChange (CollapseComparison.inclusion X n)
                (source p l CellPages.unitParam)).forget.iterate m).val y)))) ∧
        a = repClass (P := D) (n := n) l m (FibreStableCone.comp g v) ∧
        image C l m (FibreStableCone.comp g v) = PDSpec.cls w) := by
  intro D m v hv
  obtain ⟨g,hg,he⟩ := G.model.lift.supported m v hv
  refine ⟨g,hg,he,?_⟩
  obtain ⟨j,u,hu,hw⟩ := ha
  exact (hc l m j (FibreStableCone.comp g v) u (he.symm.trans hu)).trans hw


section Singular
open CellPages PDSpec P202Specs.SingularChains
open KTheoryFoundations.EquivariantPrismChainsSpec JointTopology.CellComparison
open scoped Classical Simplicial
variable [CWStructure X] {A : X → Ab.{u}} (M : CellPages.Coordinates A)

def readCo (j : ℕ) :
    Co M.sys j ≃+ ((Sing (emptyPair X)).X j →+ M.constant) :=
  (AddEquiv.piCongrRight (fun s : Simplex X j => M.frame (PDSpec.point s))).trans
    (Incidence.coRead (LocalComparison.basis X j) M.constant).symm

lemma readCo_eval (j : ℕ) (a : Co M.sys j) (s : Simplex X j) :
    readCo M j a (LocalComparison.basis X j s) = M.frame (PDSpec.point s) (a s) :=
  congrFun ((Incidence.coRead (LocalComparison.basis X j) M.constant).apply_symm_apply
    (fun t => M.frame (PDSpec.point t) (a t))) s

lemma readCo_delta (j : ℕ) (a : Co M.sys j) :
    readCo M (j+1) (delta M.sys j a) =
      coD (Sing (emptyPair X)) M.constant j (j+1) (readCo M j a) := by
  apply (Incidence.coRead (LocalComparison.basis X (j+1)) M.constant).injective
  funext s
  change readCo M (j+1) _ (LocalComparison.basis X (j+1) s) =
    readCo M j a ((Sing (emptyPair X)).d (j+1) j (LocalComparison.basis X (j+1) s))
  rw [readCo_eval,delta,LocalComparison.basis_d,map_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul,map_zsmul,readCo_eval]
  let t := intoFace s (SimplexCategory.δ i)
  exact congrArg (fun z : M.constant => (-1 : ℤ)^i.val • z)
    ((LocalComparison.parallel M t ((M.sys.transport t).symm (a (face i s)))).symm.trans
      (congrArg (M.frame _) ((M.sys.transport t).apply_symm_apply _)))

omit [CWStructure X] in
lemma vacuous {j : ℕ} (a : Co M.sys j) : vanishes M.sys ∅ a :=
  fun _ h => (h (.single 0)).elim

lemma readCo_cycle (j : ℕ) (a : Co M.sys j) :
    cocycle M.sys ∅ a ↔ coD (Sing (emptyPair X)) M.constant j (j+1) (readCo M j a) = 0 := by
  rw [← readCo_delta, map_eq_zero_iff _ (readCo M (j+1)).injective]
  exact ⟨And.right,fun h => ⟨vacuous M a,h⟩⟩

lemma readCo_boundary (j : ℕ) (a : Co M.sys j) :
    cobounds M.sys ∅ j a ↔ readCo M j a ∈
      (coD (Sing (emptyPair X)) M.constant (j-1) j).range := by
  cases j with
  | zero =>
    rw [Nat.zero_sub,CellPages.coZero]
    constructor
    · intro h
      change a = 0 at h
      exact ⟨0,by rw [h,map_zero,map_zero]⟩
    · rintro ⟨y,hy⟩
      exact (readCo M 0).injective (hy.symm.trans (map_zero _).symm)
  | succ j =>
    constructor
    · rintro ⟨b,_,rfl⟩
      exact ⟨readCo M j b,(readCo_delta M j b).symm⟩
    · rintro ⟨y,hy⟩
      obtain ⟨b,rfl⟩ := (readCo M j).surjective y
      exact ⟨b,vacuous M b,(readCo M _).injective ((readCo_delta M j b).trans hy)⟩

abbrev singularCo (j : ℕ) := coH (Sing (emptyPair X)) M.constant j

def coClass {j : ℕ} (a : Co M.sys j) (ha : cocycle M.sys ∅ a) :
    singularCo M j :=
  QuotientAddGroup.mk (⟨readCo M j a,(readCo_cycle M j a).mp ha⟩ :
    (coD (Sing (emptyPair X)) M.constant j (j+1)).ker)

lemma coClass_zero {j : ℕ} (a : Co M.sys j) (ha : cocycle M.sys ∅ a) :
    coClass M a ha = 0 ↔ cobounds M.sys ∅ j a := by
  rw [coClass,QuotientAddGroup.eq_zero_iff,readCo_boundary]
  rfl

lemma coClass_onto (j : ℕ) (z : singularCo M j) :
    ∃ a : Co M.sys j, ∃ ha : cocycle M.sys ∅ a, coClass M a ha = z := by
  obtain ⟨⟨x,hx⟩,rfl⟩ := QuotientAddGroup.mk'_surjective _ z
  obtain ⟨a,rfl⟩ := (readCo M j).surjective x
  exact ⟨a,(readCo_cycle M j a).mpr hx,rfl⟩

variable {C : Couple.{u}} {r i : ℤ} (R : Page C 1 r i)
    (e : R.G ≃+ singularCo M r.toNat)

def coRelation (x : C.E r i) (a : Co M.sys r.toNat) : Prop :=
  ∃ hx : Z C 1 r i x, ∃ ha : cocycle M.sys ∅ a, e (R.cls x hx) = coClass M a ha

lemma coRep (x : C.E r i) (hx : Z C 1 r i x) :
    ∃ a, cocycle M.sys ∅ a ∧ coRelation M R e x a := by
  obtain ⟨a,ha,h⟩ := coClass_onto M _ (e (R.cls x hx))
  exact ⟨a,ha,hx,ha,h.symm⟩

lemma realize (a : Co M.sys r.toNat) (ha : cocycle M.sys ∅ a) :
    ∃ x, Z C 1 r i x ∧ coRelation M R e x a := by
  obtain ⟨x,hx,h⟩ := R.onto (e.symm (coClass M a ha))
  exact ⟨x,hx,hx,ha,(congrArg e h).trans (e.apply_symm_apply _)⟩

lemma coZero (x : C.E r i) (a : Co M.sys r.toNat) (h : coRelation M R e x a)
    (hb : cobounds M.sys ∅ _ a) : B C 1 r i x := by
  obtain ⟨hx,ha,he⟩ := h
  exact (R.zero x hx).mp (e.injective
    (he.trans (((coClass_zero M a ha).mpr hb).trans (map_zero e).symm)))
open scoped TensorProduct
open LocalSpec
open Top03Specs.LocalSingular hiding homology

def readCh (j : ℕ) :
    Cn M.sys j ≃+ (M.constant ⊗[ℤ] (Sing (emptyPair X)).X j) :=
  (chainDegree (LocalComparison.system M.sys) j).symm.toLinearEquiv.toAddEquiv.trans
    (LocalComparison.chRead M j)

lemma readCh_gen {j : ℕ} (s : Simplex X j) (z : M.sys.F (PDSpec.point s)) :
    readCh M j (insertCoeff M.sys (@PDSpec.point X j) s z) =
      M.frame (PDSpec.point s) z ⊗ₜ[ℤ] LocalComparison.basis X j s :=
  LocalComparison.ch_gen M s z

lemma readCh_d (j : ℕ) (c : Cn M.sys (j+1)) :
    readCh M j (PDSpec.d M.sys j c) =
      chD (Sing (emptyPair X)) M.constant (j+1) j (readCh M (j+1) c) := by
  induction c using DirectSum.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add,hx,hy]
  | of s z =>
    change readCh M j (PDSpec.d M.sys j (insertCoeff M.sys (@PDSpec.point X (j+1)) s z)) =
      chD _ _ _ _ (readCh M (j+1) (insertCoeff M.sys (@PDSpec.point X (j+1)) s z))
    rw [readCh_gen]
    change _ = M.frame (PDSpec.point s) z ⊗ₜ[ℤ]
      (Sing (emptyPair X)).d (j+1) j (LocalComparison.basis X (j+1) s)
    rw [LocalComparison.basis_d,TensorProduct.tmul_sum,PDSpec.d,
      insertCoeff,DirectSum.toModule_lof,LinearMap.sum_apply,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.smul_apply,map_zsmul,LinearMap.comp_apply,readCh_gen]
    change _ • (M.frame _ (M.sys.transport _ z) ⊗ₜ[ℤ] _) = _
    rw [LocalComparison.parallel]
    exact (map_zsmul (TensorProduct.mk ℤ M.constant ((Sing (emptyPair X)).X j)
      (M.frame (PDSpec.point s) z)) ((-1:ℤ)^i.val) (LocalComparison.basis X j (face i s))).symm

omit [CWStructure X] in
lemma support_empty {j : ℕ} (c : Cn M.sys j) :
    supported M.sys ∅ c ↔ c = 0 := by
  constructor
  · intro h
    exact DFinsupp.ext (fun s => h s (fun e => (e (.single 0)).elim))
  · rintro rfl _ _
    rfl

lemma readCh_cycle (j : ℕ) (c : Cn M.sys j) :
    cycle M.sys ∅ j c ↔ chD (Sing (emptyPair X)) M.constant j (j-1) (readCh M j c) = 0 := by
  cases j with
  | zero => simp [cycle,CellPages.chZero]
  | succ j =>
    change supported M.sys ∅ (PDSpec.d M.sys j c) ↔
      chD (Sing (emptyPair X)) M.constant (j+1) j (readCh M (j+1) c) = 0
    rw [support_empty,← readCh_d,map_eq_zero_iff _ (readCh M j).injective]

lemma readCh_boundary (j : ℕ) (c : Cn M.sys j) :
    PDSpec.bounds M.sys ∅ c ↔ readCh M j c ∈
      (chD (Sing (emptyPair X)) M.constant (j+1) j).range := by
  simp only [PDSpec.bounds,support_empty,sub_eq_zero]
  constructor
  · rintro ⟨b,rfl⟩
    exact ⟨_,(readCh_d M j b).symm⟩
  · rintro ⟨y,hy⟩
    obtain ⟨b,rfl⟩ := (readCh M (j+1)).surjective y
    exact ⟨b,(readCh M j).injective ((readCh_d M j b).trans hy).symm⟩

abbrev singularCh (j : ℕ) := chH (Sing (emptyPair X)) M.constant j

def chClass {j : ℕ} (c : Cn M.sys j) (hc : cycle M.sys ∅ j c) :
    singularCh M j :=
  QuotientAddGroup.mk (⟨readCh M j c,(readCh_cycle M j c).mp hc⟩ :
    (chD (Sing (emptyPair X)) M.constant j (j-1)).ker)

lemma chClass_zero {j : ℕ} (c : Cn M.sys j) (hc : cycle M.sys ∅ j c) :
    chClass M c hc = 0 ↔ PDSpec.bounds M.sys ∅ c := by
  rw [chClass,QuotientAddGroup.eq_zero_iff,readCh_boundary]
  rfl

lemma chClass_eq {j : ℕ} (c d : Cn M.sys j) (hc : cycle M.sys ∅ j c)
    (hd : cycle M.sys ∅ j d) (hb : PDSpec.bounds M.sys ∅ (c-d)) :
    chClass M c hc = chClass M d hd := by
  rw [chClass,chClass,QuotientAddGroup.eq_iff_sub_mem]
  rw [readCh_boundary,map_sub] at hb
  exact hb

lemma chClass_onto (j : ℕ) (z : singularCh M j) :
    ∃ c : Cn M.sys j, ∃ hc : cycle M.sys ∅ j c, chClass M c hc = z := by
  obtain ⟨⟨x,hx⟩,rfl⟩ := QuotientAddGroup.mk'_surjective _ z
  obtain ⟨c,rfl⟩ := (readCh M j).surjective x
  exact ⟨c,(readCh_cycle M j c).mpr hx,rfl⟩

variable {j : ℕ} (f : R.G ≃+ singularCh M j)

def chRelation (x : C.E r i) (c : Cn M.sys j) : Prop :=
  ∃ hx : Z C 1 r i x, ∃ hc : cycle M.sys ∅ j c, f (R.cls x hx) = chClass M c hc

lemma chRep (x : C.E r i) (hx : Z C 1 r i x) :
    ∃ c, cycle M.sys ∅ j c ∧ chRelation M R f x c := by
  obtain ⟨c,hc,h⟩ := chClass_onto M _ (f (R.cls x hx))
  exact ⟨c,hc,hx,hc,h.symm⟩

lemma chZero (x : C.E r i) (c : Cn M.sys j) (h : chRelation M R f x c) :
    PDSpec.bounds M.sys ∅ c ↔ B C 1 r i x := by
  obtain ⟨hx,hc,he⟩ := h
  rw [← chClass_zero M c hc,← he,map_eq_zero_iff _ f.injective,R.zero]

lemma chEq (x y : C.E r i) (c d : Cn M.sys j)
    (h : chRelation M R f x c) (g : chRelation M R f y d)
    (hb : PDSpec.bounds M.sys ∅ (c-d)) : B C 1 r i (x-y) := by
  obtain ⟨hx,hc,he⟩ := h
  obtain ⟨hy,hd,hf⟩ := g
  exact (R.eq _ _ hx hy).mp (f.injective (he.trans ((chClass_eq M c d hc hd hb).trans hf.symm)))

open P202Specs.AlexanderWhitney
lemma frontCap {a b : ℕ} (h : a+b=n) (v : Co M.sys a) (s : Simplex X n) :
    readCh M b (cap M.sys h v (Finsupp.single s 1)) =
      M.frame _ (v (interval s 0 a (by omega))) ⊗ₜ[ℤ]
        LocalComparison.basis X b (interval s a b h.le) := by
  rw [cap,Finsupp.llift_apply,Finsupp.lift_apply,Finsupp.sum_single_index (by simp),one_smul]
  rw [readCh_gen]
  let t := intoFace s (intervalInclusion 0 a n (by omega))
  let z := v (interval s 0 a (by omega))
  have e := (LocalComparison.parallel M t ((M.sys.transport t).symm z)).symm.trans
    (congrArg (M.frame _) ((M.sys.transport t).apply_symm_apply z))
  exact congrArg (fun x : M.constant =>
    x ⊗ₜ[ℤ] LocalComparison.basis X b (interval s a b h.le))
    ((LocalComparison.parallel M (intoFace s (intervalInclusion a b n h.le))
      ((M.sys.transport t).symm z)).trans e)


lemma frontCapSum {a b : ℕ} (h : a+b=n) (v : Co M.sys a) (c : Chains ℤ X n) :
    readCh M b (cap M.sys h v c) =
      ∑ s ∈ c.support, c s • (readCo M a v
        (LocalComparison.basis X a (interval s 0 a (by omega))) ⊗ₜ[ℤ]
        LocalComparison.basis X b (interval s a b h.le)) := by
  conv_lhs => rw [← Finsupp.sum_single c]
  rw [Finsupp.sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have e : Finsupp.single s (c s) = c s • Finsupp.single s (1 : ℤ) := by
    rw [Finsupp.smul_single,smul_eq_mul,mul_one]
  rw [e,map_zsmul,map_zsmul,frontCap,readCo_eval]

end Singular

section Assembly
open PDSpec CellPages
variable [CWStructure X] {a : classes (bare p l) (n+k+l)}
  (G : Geometric p q k l n a) (w : cycles (X := X) ∅ n)
  (pd : orientedSpace.{u,u} X n (PDSpec.cls w))
  (r i : ℤ) (M : CellPages.Coordinates (mapsAt G.O p q k l (r-i)))
  (R : Page (translate G.T.couple n) 1 r i)
  (e : 0 ≤ r → (G.S.S.page 1 r i).G ≃+ singularCo M r.toNat)
  (f : r ≤ n → R.G ≃+ singularCh M ((n : ℤ)-r).toNat)

include pd in
theorem assemble
    (square : ∀ (h : r.toNat + ((n : ℤ)-r).toNat = n)
      (hr : 0 ≤ r) (hs : r ≤ n) x (hx : Z G.S.C 1 r i x)
      (u : Co M.sys r.toNat) (hu : cocycle M.sys ∅ u),
      e hr ((G.S.S.page 1 r i).cls x hx) = coClass M u hu →
      ∀ (hy : Z (translate G.T.couple n) 1 r i (G.M.g r i x))
        (hc : cycle M.sys ∅ _ (cap M.sys h u w.val)),
      f hs (R.cls (G.M.g r i x) hy) = chClass M (cap M.sys h u w.val) hc) :
    ∃ c : Coordinates G.M w r i, c.L = M.sys := by
  let co := fun x u => ∃ hr, coRelation M (G.S.S.page 1 r i) (e hr) x u
  let ch := fun y v => ∃ hs, chRelation M R (f hs) y v
  refine ⟨⟨M.sys,co,ch,fun h x _ => coNegative G r i h x,
    fun h y _ => chNegative G r i h y,?_,?_,?_,?_,?_,?_,?_⟩,rfl⟩
  · intro hr x hx
    obtain ⟨u,hu,h⟩ := coRep M _ (e hr) x hx
    exact ⟨u,hu,hr,h⟩
  · intro hs y hy
    obtain ⟨v,hv,h⟩ := chRep M R (f hs) y hy
    exact ⟨v,hv,hs,h⟩
  · intro hr u hu
    obtain ⟨x,hx,h⟩ := realize M _ (e hr) u hu
    exact ⟨x,hx,hr,h⟩
  · rintro x u ⟨hr,h⟩ hb
    exact CollapseCap.coZero M _ (e hr) x u h hb
  · rintro y v ⟨hs,h⟩
    exact CollapseCap.chZero M R (f hs) y v h
  · rintro y z v d ⟨hs,h⟩ ⟨_,g⟩ hb
    exact chEq M R (f hs) y z v d h g hb
  · rintro h x u hx hu ⟨hr,_,_,he⟩
    have hs : r ≤ n := by omega
    have hc := (((pd w rfl M.sys).1.1 _ _ h).1 u hu).1
    have hy := G.M.cycles hx
    exact ⟨hs,hy,hc,square h hr hs x hx u hu he hy hc⟩
end Assembly
section
open CellPages
variable [CWStructure X] [Finite (Σ j, Cell X j)] [ConnectedSpace X]
  {a : classes (bare p l) (n+k+l)} (G : Geometric p q k l n a)

theorem sectionPage (hp : Spherical p k) (hq : Spherical q l)
    (op : Orientation p k) (oq : Orientation q l) (r i : ℤ) :
    ∃ M : CellPages.Coordinates (mapsAt G.O p q k l (r-i)),
      mapTransport G.O G.P p q k l (r-i) M ∧
      Nonempty (Coefficients p q k l G.O G.P op (r-i) M.sys) ∧
      ∀ _ : 0 ≤ r, Nonempty ((G.S.S.page 1 r i).G ≃+ singularCo M r.toNat) := by
  obtain ⟨_,rows⟩ := prove_computation G.O G.P G.L p q k l hp hq op oq G.S G.T
  obtain ⟨M,_,hm,_,_,_,pages,_⟩ := rows (r-i)
  refine ⟨M,hm,coefficients G.O G.P hp op (r-i) M hm,?_⟩
  intro hr
  obtain ⟨⟨e⟩,⟨f⟩,_⟩ := pages r.toNat
  have h : (G.S.S.page 1 (↑r.toNat) (↑r.toNat-(r-i))).G =
      (G.S.S.page 1 r i).G := by
    rw [Int.toNat_of_nonneg hr,sub_sub_cancel]
  rw [← h]
  exact ⟨e.trans f⟩

theorem aboveDimension (hp : Spherical p k) (hq : Spherical q l)
    (op : Orientation p k) (oq : Orientation q l)
    (w : PDSpec.cycles (X := X) ∅ n)
    (r i : ℤ) (hr : (n : ℤ) < r) :
    ∃ c : Coordinates G.M w r i, Nonempty (Coefficients p q k l G.O G.P op (r-i) c.L) := by
  obtain ⟨M,_,hc,he⟩ := sectionPage G hp hq op oq r i
  obtain ⟨e⟩ := he (by omega)
  let R := G.S.S.page 1 r i
  refine ⟨⟨M.sys,coRelation M R e,fun _ _ => False,
    fun h x _ => coNegative G r i h x,fun h y _ => chNegative G r i h y,
    fun _ => coRep M R e,fun h => False.elim (by omega),
    fun _ => realize M R e,CollapseCap.coZero M R e,
    fun _ _ h => h.elim,fun _ _ _ _ h => h.elim,fun h => False.elim (by omega)⟩,hc⟩

theorem highCycles (hp : Spherical p k) (hq : Spherical q l)
    (op : Orientation p k) (oq : Orientation q l)
    (w : PDSpec.cycles (X := X) ∅ n)
    (pd : PDSpec.orientedSpace.{u,u} X n (PDSpec.cls w))
    (r i : ℤ) (hr : (n : ℤ) < r) (x : G.S.C.E r i)
    (hx : Z G.S.C 1 r i x) : B G.S.C 1 r i x := by
  obtain ⟨c,_⟩ := aboveDimension G hp hq op oq w r i hr
  obtain ⟨u,hu,h⟩ := c.coRep (by omega) x hx
  exact c.coZero x u h (((pd w rfl c.L).1.2 r.toNat (by omega)).1 u hu)
end

section Translation
open CellPages
variable (T : Couple.{u}) (S : Sequence T) (d r i : ℤ)

lemma dOne_formula (s m : ℤ) (hr : r+1=s) (hi : i+1=m) :
    dOne T r i s m hr hi =
      (j T s m).comp (T.k r s i m hr.symm hi.symm).hom := by
  subst s m
  rfl

lemma translate_dOne (s m : ℤ) (hr : r+1=s) (hi : i+1=m) :
    dOne (translate T d) r i s m hr hi =
      dOne T (r-d) (i-d) (s-d) (m-d) (by omega) (by omega) := by
  rw [dOne_formula,dOne_formula]
  rfl

include S in
lemma translate_Z (x : (translate T d).E r i) :
    Z (translate T d) 1 r i x ↔ Z T 1 (r-d) (i-d) x := by
  obtain ⟨_,_,⟨Q⟩⟩ := prove_construction (translate T d)
  rw [cyclesFirst _ Q _ _ (r+1) (i+1) rfl rfl,translate_dOne,
    cyclesFirst _ S _ _ (r+1-d) (i+1-d) (by omega) (by omega)]
  rfl

include S in
lemma translate_B (x : (translate T d).E r i) :
    B (translate T d) 1 r i x ↔ B T 1 (r-d) (i-d) x := by
  obtain ⟨_,_,⟨Q⟩⟩ := prove_construction (translate T d)
  rw [boundariesFirst _ Q (r-1) (i-1) _ _ (by omega) (by omega),translate_dOne,
    boundariesFirst _ S (r-1-d) (i-1-d) _ _ (by omega) (by omega)]

/-- Reuse the actual Thom page and its class map under translation. -/
def translatedPage : Page (translate T d) 1 r i where
  G := (S.page 1 (r-d) (i-d)).G
  cls x h := (S.page 1 (r-d) (i-d)).cls x ((translate_Z T S d r i x).mp h)
  onto y := by
    obtain ⟨x,hx,h⟩ := (S.page 1 (r-d) (i-d)).onto y
    exact ⟨x,(translate_Z T S d r i x).mpr hx,h⟩
  plus x y hx hy := by
    obtain ⟨hz,h⟩ := (S.page 1 (r-d) (i-d)).plus x y
      ((translate_Z T S d r i x).mp hx) ((translate_Z T S d r i y).mp hy)
    exact ⟨(translate_Z T S d r i _).mpr hz,h⟩
  eq x y hx hy := ((S.page 1 (r-d) (i-d)).eq x y _ _).trans
    (translate_B T S d r i _).symm
  zero x hx := ((S.page 1 (r-d) (i-d)).zero x _).trans
    (translate_B T S d r i x).symm
end Translation

section Negative
open CellPages
variable [CWStructure X] [Finite (Σ j, Cell X j)] [ConnectedSpace X]
  {a : classes (bare p l) (n+k+l)} (G : Geometric p q k l n a)

omit [ConnectedSpace X] in
theorem lowCycles (hp : Spherical p k) (hq : Spherical q l)
    (op : Orientation p k) (oq : Orientation q l)
    (w : PDSpec.cycles (X := X) ∅ n)
    (pd : PDSpec.orientedSpace.{u,u} X n (PDSpec.cls w))
    (r i : ℤ) (hr : r < 0) (y : (translate G.T.couple n).E r i)
    (hy : Z (translate G.T.couple n) 1 r i y) :
    B (translate G.T.couple n) 1 r i y := by
  obtain ⟨_,rows⟩ := prove_computation G.O G.P G.L p q k l hp hq op oq G.S G.T
  obtain ⟨_,N,_,_,_,_,pages,_⟩ := rows (r-i)
  let d := ((n : ℤ)-r).toNat
  obtain ⟨_,_,⟨e⟩,⟨f⟩⟩ := pages d
  have h : (G.T.pages.page 1 (-↑d) (-↑d-(r-i))).G =
      (G.T.pages.page 1 (r-n) (i-n)).G := by
    rw [show -(d : ℤ) = r-n by unfold d; omega,show r-n-(r-i) = i-n by omega]
  let R := translatedPage G.T.couple G.T.pages n r i
  have u : Nonempty (R.G ≃+ singularCh N d) := by
    change Nonempty ((G.T.pages.page 1 (r-n) (i-n)).G ≃+ _)
    rw [← h]
    exact ⟨e.trans f⟩
  obtain ⟨g⟩ := u
  obtain ⟨v,hv,hg⟩ := chRep N R g y hy
  exact (CollapseCap.chZero N R g y v hg).mp
    (((pd w rfl N.sys).1.2 d (by unfold d; omega)).2 v hv)

theorem belowZero (hp : Spherical p k) (hq : Spherical q l)
    (op : Orientation p k) (oq : Orientation q l)
    (w : PDSpec.cycles (X := X) ∅ n)
    (pd : PDSpec.orientedSpace.{u,u} X n (PDSpec.cls w))
    (r i : ℤ) (hr : r < 0) :
    ∃ c : Coordinates G.M w r i, Nonempty (Coefficients p q k l G.O G.P op (r-i) c.L) := by
  obtain ⟨M,_,hc,_⟩ := sectionPage G hp hq op oq r i
  let T := translate G.T.couple n
  let d := ((n : ℤ)-r).toNat
  let ch := fun y (v : PDSpec.Cn M.sys d) => B T 1 r i y ∧ PDSpec.bounds M.sys ∅ v
  refine ⟨⟨M.sys,fun _ _ => False,ch,fun h x _ => coNegative G r i h x,
    fun h y _ => chNegative G r i h y,fun h => False.elim (by omega),?_,
    fun h => False.elim (by omega),fun _ _ h => h.elim,
    fun _ _ h => iff_of_true h.2 h.1,fun _ _ _ _ h g _ => Bsub h.1 g.1,
    fun _ _ _ _ _ h => h.elim⟩,hc⟩
  intro _ y hy
  have hz : PDSpec.cycle M.sys ∅ d 0 :=
    (readCh_cycle M d 0).mpr (by rw [map_zero,map_zero])
  exact ⟨0,hz,lowCycles G hp hq op oq w pd r i hr y hy,
    ((pd w rfl M.sys).1.2 d (by unfold d; omega)).2 _ hz⟩
end Negative


section Common
open CellPages SectionDegree FibreThomTower
variable (O : Operations.{u}) (P : Precomposition O) (L : Cancellation O)

/-- Removing the same number of suspension coordinates on both sides
commutes with the maps on the target fibre. -/
def cancelBoth (d e : ℕ) (D : Sectioned pt.{u}) :
    ∀ t, grp O (d+t) (e+t) D ≃+ grp O d e D
  | 0 => AddEquiv.refl _
  | t+1 =>
    let s : grp O (d+(t+1)) (e+(t+1)) D ≃+ grp O (d+t) (e+t) D :=
      L.drop (src (d+t)) (stage D (e+t)) ∅
    s.trans (cancelBoth d e D t)

lemma cancelBoth_natural (d e : ℕ) {D E : Sectioned pt.{u}} (v : Maps D E)
    (t : ℕ) (x : grp O (d+t) (e+t) D) :
    cancelBoth O L d e E t (induced O v (d+t) (e+t) x) =
      induced O v d e (cancelBoth O L d e D t x) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have h : induced O v (d+(t+1)) (e+(t+1)) x =
        FibreStableCone.post O (src (d+t)).suspend
          (FibreStableCone.up (O.liftMap v (e+t))) x := by
      exact congrArg (fun w : Maps (stage D (e+t)).suspend (stage E (e+t)).suspend =>
        FibreStableCone.post O (src (d+t)).suspend w x) (FibreStableCone.step_eq O v (e+t))
    rw [h,cancelBoth,cancelBoth,AddEquiv.trans_apply,AddEquiv.trans_apply]
    exact (congrArg (cancelBoth O L d e E t)
      (FibreStableCone.natural O L (src (d+t)) (O.liftMap v (e+t)) x)).trans (ih _)

include L in
lemma cancelTo (a b d e : ℕ) (h : a+e=d+b) (he : e ≤ b) :
    ∃ f : ∀ D : Sectioned pt.{u}, grp O a b D ≃+ grp O d e D,
      ∀ {D E} (v : Maps D E) x, f E (induced O v a b x) = induced O v d e (f D x) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le he
  rw [show a = d+t by omega]
  exact ⟨fun D => cancelBoth O L d e D t,fun v x => cancelBoth_natural O L d e v t x⟩

open FibreSectionModel.Layer in
include P in
lemma changeSource {A B : Sectioned pt.{u}} (h : ConeEquiv A B) :
    ∃ f : ∀ D : Sectioned pt.{u}, ab O A D ≃+ ab O B D,
      ∀ {D E} (v : Maps D E) x, f E (FibreStableCone.post O A v x) =
        FibreStableCone.post O B v (f D x) := by
  obtain ⟨a,b,ha,hb⟩ := h
  let f (D : Sectioned pt.{u}) : ab O A D ≃+ ab O B D :=
    { toFun := SectionDegree.pull O P D b
      invFun := SectionDegree.pull O P D a
      map_add' := map_add _
      left_inv := fun x => (FibreSectionModel.Layer.pre_comp O P D b a x).symm.trans
        ((pre_track O P D ha x).trans (pre_id O P D x))
      right_inv := fun x => (FibreSectionModel.Layer.pre_comp O P D a b x).symm.trans
        ((pre_track O P D hb x).trans (pre_id O P D x)) }
  exact ⟨f,fun v x => pull_post O P b v x⟩

/- The normalized Thom coefficient has the same source and target
as evaluation on the fixed oriented fibre, after common cancellation. -/
include P L in
lemma rankChange (hp : Spherical p k) (x : X) (l : ℕ) (b : ℤ) :
    ∃ e : ∀ D : Sectioned pt.{u},
      ab O (stage (F p x) (l+b.toNat)) (stage D (k+(-b).toNat)) ≃+
        grp O (b+l).toNat (-(b+l)).toNat D,
      ∀ {D E} (v : Maps D E) z,
        e E (FibreStableCone.post O _ (O.liftMap v (k+(-b).toNat)) z) =
          induced O v (b+l).toNat (-(b+l)).toNat (e D z) := by
  obtain ⟨s,hs⟩ := modelHomeo.{u} k
  have he : ConeEquiv (atPt (Degree.model.{u} k)) (sphere k) := homeoEquiv s hs
  have h := (DiskModel.chain (fibreModel p k hp x) he).shift O (l+b.toNat)
  unfold sphere at h
  rw [DiskModel.stages] at h
  obtain ⟨g,hg⟩ := changeSource O P h
  obtain ⟨f,hf⟩ := cancelTo O L (k+(l+b.toNat)) (k+(-b).toNat)
    (b+l).toNat (-(b+l)).toNat (by omega) (by omega)
  refine ⟨fun D => (g _).trans (f D),?_⟩
  intro D E v z
  exact (congrArg (f E) (hg (O.liftMap v (k+(-b).toNat)) z)).trans (hf v _)

variable {b : ℤ} {op : Orientation p k}
  (M : CellPages.Coordinates (mapsAt O p q k l b))


include L in
theorem commonSystem (hp : Spherical p k) (C : Coefficients p q k l O P op b M.sys)
    (hc : C.co = M.atSite) :
    ∃ (e : ∀ x, thomAt O q l b x ≃+ M.sys.F x)
      (s : ∀ D : Sectioned pt.{u},
        ab O (stage (F p C.base) (l+b.toNat)) (stage D (k+(-b).toNat)) ≃+
          grp O (b+l).toNat (-(b+l)).toNat D),
      thomTransport O q l b (withThomSites O M e) ∧
      (∀ {D E} (v : Maps D E) z,
        s E (FibreStableCone.post O _ (O.liftMap v (k+(-b).toNat)) z) =
          induced O v (b+l).toNat (-(b+l)).toNat (s D z)) ∧
      ∀ x z, M.atSite x z = e x (s (F q x)
        (P.pre _ (O.liftMap (ptMap (C.generator x).map) (l+b.toNat)) z)) := by
  obtain ⟨s,hs⟩ := rankChange O P L hp C.base l b
  let e := fun x => (s (F q x)).symm.trans (C.ch x)
  have he (x) (z) : e x (s (F q x) z) = C.ch x z :=
    congrArg (C.ch x) ((s (F q x)).symm_apply_apply z)
  refine ⟨e,s,?_,hs,?_⟩
  · intro x y γ w hw z
    obtain ⟨u,rfl⟩ := (s (F q x)).surjective z
    change M.sys.transport (Path.Homotopic.Quotient.mk γ) (e x (s (F q x) u)) =
      e y (induced O (ptMap w.map) _ _ (s (F q x) u))
    rw [he,← hs,he]
    exact C.output γ w hw u
  · intro x z
    rw [he,← C.eval,hc]
end Common

section ActualSections
open CellPages CellPages.SectionIncidence DiskCoordinates
open JointTopology.CellComparison KTheoryFoundations.EquivariantPrismChainsSpec
open scoped Classical
variable [CWStructure X] {a : classes (bare p l) (n+k+l)}
  (G : Geometric p q k l n a) (b : ℤ)
  (M : CellPages.Coordinates (mapsAt G.O p q k l b))

/-- Use the restrictions of this comparison, including its path and
relative-cone coordinates, for the face computation. -/
def sectionDisks (hp : Fibration p) (hq : Fibration q) :
    GeometricCoordinates G.S M := by
  let action := fun j c => (diskActionExists G.O G.P G.L p q hp hq k l b j c).some
  let read := fun j (c : CellAt X j) =>
    (action j c).shift.trans ((M.atSite (point j c)).trans (M.frame (point j c)))
  let D := G.model.disks b
  refine ⟨D,standard,action,fun j => (D.product j).trans (AddEquiv.piCongrRight (read j)),
    fun _ _ _ => rfl,?_⟩
  intro j z c
  exact congrFun ((D.product j).apply_symm_apply ((AddEquiv.piCongrRight (read j)).symm z)) c

variable [Finite (Σ j, Cell X j)]
  (hp : Spherical p k) (hq : Spherical q l) (op : Orientation p k) (oq : Orientation q l)
  (hm : mapTransport G.O G.P p q k l b M) (ω : ∀ j, DiskOrientation.{u} j)

omit [Finite (Σ j, Cell X j)] in
lemma signCorrection (A : GeometricCoordinates G.S M)
    (aux : ∀ j : ℕ, ∃ ε : ℤˣ, ∀ c d z,
      A.a (j+1) (coFirst G.S.C b j ((A.a j).symm (Pi.single c z))) d =
        ((ε : ℤ) * Incidence.incidence ω j c d) • z) :
    ∃ σ : ℕ → ℤˣ, σ 0 = 1 ∧
      let f := fun j => (A.a j).trans (DistribMulAction.toAddEquiv _ (σ j)).symm
      ∀ j c d z, f (j+1) (coFirst G.S.C b j ((f j).symm (Pi.single c z))) d =
        Incidence.incidence ω j c d • z := by
  choose ε hε using aux
  let σ : ℕ → ℤˣ := Nat.rec (motive := fun _ => ℤˣ) 1 (fun j z => ε j * z)
  refine ⟨σ,rfl,?_⟩
  intro _ j c d z
  change (σ (j+1))⁻¹ • (A.a (j+1)
    (coFirst G.S.C b j ((A.a j).symm (σ j • Pi.single c z))) d) = _
  rw [← Pi.single_smul',hε,inv_smul_eq_iff,show σ (j+1) = ε j * σ j from rfl,
    mul_smul,mul_smul,smul_comm (Incidence.incidence ω j c d) (σ j)]
  rfl

include op oq hm in
lemma sectionSigns :
    ∃ σ : ℕ → ℤˣ, σ 0 = 1 ∧
      let A := sectionDisks G b M hp.1 hq.1
      let f := fun j => (A.a j).trans (DistribMulAction.toAddEquiv _ (σ j)).symm
      ∀ j c d z, f (j+1) (coFirst G.S.C b j ((f j).symm (Pi.single c z))) d =
        Incidence.incidence ω j c d • z := by
  let A := sectionDisks G b M hp.1 hq.1
  let B := Incidence.basis ω X
  have hB : ∀ j c, B j c = DeckSpec.diskClass (emptyPair X) j c (ω j) :=
    Incidence.basis_disk ω
  have aux (j : ℕ) : ∃ ε : ℤˣ, ∀ c d z,
      A.a (j+1) (coFirst G.S.C b j ((A.a j).symm (Pi.single c z))) d =
        ((ε : ℤ) * Incidence.incidence ω j c d) • z := by
    cases j with
    | zero => exact prove_intervalFace G.O G.P G.L p q k l hp hq op oq ω B hB b G.S M hm A
    | succ j =>
      exact prove_positiveFace G.O G.P G.L p q k l hp hq op oq ω B hB b G.S M hm A _ (Nat.succ_pos j)
  exact signCorrection G b M ω A aux

include op oq hm in
lemma sectionLayers :
    ∃ (σ : ℕ → ℤˣ) (H : CoLayers G.O G.P p q k l b G.L G.S M ω),
      σ 0 = 1 ∧ H.product = (G.model.disks b).product ∧ ∀ j x c, H.coords j x (DeckSpec.diskClass (emptyPair X) j c (ω j)) =
        (σ j)⁻¹ • M.frame (point j c) (M.atSite (point j c)
          (((sectionDisks G b M hp.1 hq.1).diskAction j c).shift
            ((G.model.disks b).product j x c))) := by
  obtain ⟨σ,hσ,h⟩ := sectionSigns G b M hp hq op oq hm ω
  let A := sectionDisks G b M hp.1 hq.1
  let f := fun j => (A.a j).trans (DistribMulAction.toAddEquiv _ (σ j)).symm
  let u := fun j (c : CellAt X j) =>
    ((A.diskAction j c).shift.trans (M.atSite (point j c))).trans
      (DistribMulAction.toAddEquiv _ (σ j)).symm
  refine ⟨σ,⟨(G.model.disks b).product,u,fun j => Incidence.coCoords ω j (f j),?_,
    fun j => Incidence.co_diff ω j (f j) (f (j+1)) (coFirst G.S.C b j) (h j)⟩,hσ,rfl,?_⟩
  · intro j x c
    rw [Incidence.co_eval]
    exact (map_zsmul (M.frame (point j c)) (((σ j)⁻¹ : ℤˣ) : ℤ)
      (M.atSite _ ((A.diskAction j c).shift ((G.model.disks b).product j x c)))).symm
  · intro j x c
    exact Incidence.co_eval ω j (f j) x c
end ActualSections

section ActualThom
open CellPages CellPages.ThomIncidence CellPages.ThomIncidence.Skeleton
open FibreThomTower FibreStableCone FibreCone
open scoped Classical
variable [CWStructure X] {b : ℤ} {d : ℕ} {c : CellAt X d} {O : Operations.{u}}

omit [CWStructure X] in
lemma square_ext {A B C D : TopCat.{u}} {f : C(A,B)} {g : C(C,D)}
    {s t : Square f g} (hb : s.base = t.base) (ht : s.total = t.total) : s = t := by
  cases s
  cases t
  congr

lemma insertionCell (u : DiskInsertion q l O b d c) : u.cell = fresh q c := by
  have hb : u.cell.base = (fresh q c).base :=
    ContinuousMap.ext fun z => Subtype.ext (u.cellBase z)
  have ht : u.cell.total = (fresh q c).total := by
    apply ContinuousMap.ext
    intro z
    exact Subtype.ext (Prod.ext ((u.cell.comm z).trans (DFunLike.congr_fun hb _))
      (u.cellTotal z))
  exact square_ext hb ht

lemma insertionFace (u : DiskInsertion q l O b d c) : u.face = Skeleton.face q c := by
  have hb : u.face.base = (Skeleton.face q c).base :=
    ContinuousMap.ext fun z => Subtype.ext (u.faceBase z)
  have ht : u.face.total = (Skeleton.face q c).total := by
    apply ContinuousMap.ext
    intro z
    exact Subtype.ext (Prod.ext ((u.face.comm z).trans (DFunLike.congr_fun hb _))
      (u.faceTotal z))
  exact square_ext hb ht

variable [Finite (Σ j, Cell X j)] {a : classes (bare p l) (n+k+l)}
  (G : Geometric p q k l n a)

def diskProjection (b : ℤ) (d : ℕ) : Reading G.O G.L q l b d :=
  (G.model.th.e (-↑d) (-↑d-b)).symm.trans (G.model.split b d)

omit [Finite (Σ j, Cell X j)] in
lemma diskProjection_single (b : ℤ) (d : ℕ) (c : CellAt X d) (z : diskCh G.O q l b d c) :
    (diskProjection G b d).symm (Pi.single c z) =
      FibreStableCone.post G.O (src (pos l (-↑d-b))) (G.model.insert b d c).send z :=
  G.model.single b d c z

lemma projection_compatible (hq : Fibration q) (b : ℤ) :
    Skeleton.compatible G.O G.L q l b (diskProjection G b) := by
  intro d
  letI : Finite (CellAt X d) := Skeleton.finite d
  letI : Fintype (CellAt X d) := Fintype.ofFinite _
  let m := neg l (-↑d-b)
  let t := pos l (-↑d-b)
  obtain ⟨K,hf,hc,C⟩ := (attachment q d).stages G.O (fun i =>
    (DiskCollar.existsCollar _ (ThomLocalComparison.pullFib hq (chart d i))).some) m
  obtain ⟨e,pr,he⟩ := K.splitAt G.O G.P G.L (src t) (fun i => (C i).some)
  have eq (i : CellAt X d) : (G.model.insert b d i).send = K.diskMap i := by
    apply extMap
    refine FibreSectionModel.Layer.cone_ind _ ?_ ?_
    · intro z
      rw [DiskInsertion.base,insertionCell]
      change _ = (incl _).map ((K.cell i).map z)
      rw [hc]
      rfl
    · intro s z
      rw [DiskInsertion.side,insertionFace]
      change _ = cyl _ (s,(K.face i).map z)
      rw [hf]
      rfl
  have hd : diskProjection G b d = e := by
    apply AddEquiv.symm_bijective.injective
    ext z
    have hz : ∑ i, Pi.single i (z i) = z := by
      funext i
      simp [Finset.sum_apply]
    rw [← hz,map_sum,map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [diskProjection_single,eq]; exact (he i (z i)).symm
  rw [hd]
  constructor
  · rw [hc] at pr
    exact pr
  intro i z
  refine (congrArg ((diagram G.O G.L q l).k (-↑d) (-↑d-b)) (he i z)).trans ?_
  let h := FibreThomTower.shifts l (-↑d-b)
  change connecting G.O G.L (advance q (-↑d)) t m _ _ h
    (Bouquet.act G.O (src t) (K.diskMap i) z) = _
  simp only [diskBoundary,connecting,AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom]
  refine Eq.trans ?_ (Attachment.naturalAlign G.O G.L (faceMap q i) t m _ _ h _)
  apply congrArg (FibreThomTower.align G.O G.L _ t m _ _ h)
  unfold Bouquet.act
  refine (post_comp G.O _ _ _ z).trans (Eq.trans ?_ (post_comp G.O _ _ _ z).symm)
  rw [K.boundaryDisk,hf]
  rfl

omit [Finite (Σ j, Cell X j)] in
lemma thomFirst (r i s j : ℤ) (hr : r+1=s) (hi : i+1=j) x :
    G.model.th.e s j (dOne G.T.couple r i s j hr hi x) =
      nextQuotient (diagram G.O G.L q l) r i s j hr hi
        ((diagram G.O G.L q l).k r i (G.model.th.e r i x)) := by
  subst s j
  exact (G.model.th.quo _ _ _).trans (congrArg _ (G.model.th.bd r i x))

lemma splitFace (hq : Fibration q) (b : ℤ) (d : ℕ) (j : CellAt X (d+1))
    (z : diskCh G.O q l b (d+1) j) :
    G.model.split b d (chFirst G.T.couple b d
      ((G.model.split b (d+1)).symm (Pi.single j z))) =
    diskProjection G b d (faceQuotient G.O G.L q l b d j z) := by
  let x := (G.model.split b (d+1)).symm (Pi.single j z)
  have h := thomFirst G (-↑(d+1 : ℕ)) (-↑(d+1 : ℕ)-b) (-↑d) (-↑d-b)
    (by omega) (by omega) x
  have v := (projection_compatible G hq b (d+1)).2 j z
  apply congrArg (G.model.split b d)
  apply (G.model.th.e (-↑d) (-↑d-b)).injective
  exact h.trans ((congrArg (nextQuotient (diagram G.O G.L q l) (-↑(d+1 : ℕ))
    (-↑(d+1 : ℕ)-b) (-↑d) (-↑d-b) (by omega) (by omega)) v).trans
    ((G.model.th.e (-↑d) (-↑d-b)).apply_symm_apply _).symm)

end ActualThom

section Control
open CellPages CellPages.ThomIncidence CellPages.ThomIncidence.NormalDisk
open CellPages.ThomIncidence.Degree CellPages.ThomIncidence.Degree.Positive
open FibreThomTower JointTopology.Incidence JointTopology.Incidence.Splitting
open JointTopology.Homotopy.HAttachBoundary (Ori)
open JointTopology.Homotopy.HLayer (Fundamental)
open JointTopology.CellComparison
open P202Specs.CellularChains (referenceDiskPair)
open scoped Classical
variable (O : Operations.{u}) (P : Precomposition O) (L : Cancellation O)
    [CWStructure X] [Finite (Σ j, Cell X j)] (q : C(V,X)) (l : ℕ) (b : ℤ)
    (η : ∀ n, Ori n) (hη : ∀ n, Fundamental n (η n))

/- Keep the suspension coordinates when obtaining incidence signs.
The orientation of the first cap determines the sign for all cells. -/
include hη P in
lemma controlledShifts (M : Models q) :
    ∃ sign : ℕ → Bool, ∀ d (j : CellAt X (d+1)) (c : CellAt X d)
      (E : NormalEntry O q l b η d j c), Single E L (shifts O L l b M sign) := by
  have signs (d : ℕ) : ∃ s : Bool, ∀ (j : CellAt X (d+1)) (c : CellAt X d)
      (E : NormalEntry O q l b η d j c), Unstaged E (M _ j) s := by
    by_cases hd : d = 0
    · subst d
      obtain ⟨s,hs⟩ := Endpoints.interval O P L q l b η hη
      exact ⟨s,fun j c E => hs j c E _⟩
    have hn := Nat.pos_of_ne_zero hd
    have : Nonempty (Fin d) := ⟨⟨0,hn⟩⟩
    obtain ⟨x,hx⟩ : (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1).Nonempty :=
      NormedSpace.sphere_nonempty.mpr zero_le_one
    let base : (referenceDiskPair.{u} d).sub :=
      ⟨ULift.up ⟨x,Metric.sphere_subset_closedBall hx⟩,by
        change ‖x‖ = 1
        simpa only [Metric.mem_sphere,dist_zero_right] using hx⟩
    choose ω hω using fun m => PinchHomology.chooseOrientation.{u} m (η m) (hη m)
    obtain ⟨s,hs,he⟩ := splitExists (caps d) ω hn
    refine ⟨decide (s 0 = -1),?_⟩
    intro j c E i _ p hp
    obtain ⟨k,hk,hw⟩ := signChoice s (hs 0) (opposite base ω s he) (E.w i) (E.signs.1 i)
    obtain ⟨f,hf⟩ := makePinch E.A.D base i
    obtain ⟨g,hg⟩ := makePinch (caps d) base k
    have eq := (PinchHomology.localCoefficient j E.A i f (π d) hf.own hf.other ω η hω E.w E.signs).trans
      (by rw [splitRead (caps d) ω s he (η d) (hω d) k g hg,hk] :
        _ = read (caps d) (ω (d+1)) g)
    obtain ⟨A,hA⟩ := evaluate (CellPages.F q (point _ j)) hn
    obtain ⟨p',hr,hc⟩ := realizesCap (q := q) (j := j) hA k g hg
    have tr := Radial.comparison q d hn (ω (d+1)) j A hA f.map g.map p p'
      (realizesPinch E hA i p hp f hf) hr (sameAction _ _ base hn _ _ _ eq)
    rw [classTrack O tr,← classTrack O (capTrack (M _ j) _ p' hc),hw]
    cases Positive.lower k
    · simp; rfl
    · simp; exact mirrorPost O P L _
  choose s hs using signs
  exact ⟨fun d => toggle (s d) (t l b (d+1)),fun d j c E =>
    single_of_parameter E L M _ (parameter_of_stableSign E P L _ _
      (stabilizeSign E P L _ _ (hs d j c E)))⟩
end Control

section ThomRows
open CellPages CellPages.ThomIncidence CellPages.ThomIncidence.Skeleton
open FibreThomTower FibreStableCone
open JointTopology.CellComparison KTheoryFoundations.EquivariantPrismChainsSpec
open scoped Classical TensorProduct
open private framedSum from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FibreThomIncidence
variable [CWStructure X] [Finite (Σ j, Cell X j)]
  {a : classes (bare p l) (n+k+l)} (G : Geometric p q k l n a)
  (hp : Spherical p k) (hq : Spherical q l) (op : Orientation p k) (oq : Orientation q l)
  (b : ℤ) (N : CellPages.Coordinates (thomAt G.O q l b))
  (hn : thomTransport G.O q l b N) (ω : ∀ j, DiskOrientation.{u} j)

def geometricShift (hq : Spherical q l) (sign : ℕ → Bool) : shiftsToSites G.O q l b :=
  let A := fun j (c : CellAt X j) => (chartModel q c hq.1).some
  fun j c => (readDisk G.O l b A j c).trans (ThomIncidence.Degree.shifts G.O G.L l b A sign j c)

include hp hq op oq hn in
lemma thomEntries :
    ∃ s : shiftsToSites G.O q l b, (∃ sign, s = geometricShift G b hq sign) ∧
    let f := fun j => (G.model.split b j).trans (readAll G.O q l b N s j)
    ∀ j c i z, f j (chFirst G.T.couple b j ((f (j+1)).symm (Pi.single i z))) c =
      Incidence.incidence ω j c i • z := by
  let B := Incidence.basis ω X
  have hB : ∀ j c, B j c = DeckSpec.diskClass (emptyPair X) j c (ω j) :=
    Incidence.basis_disk ω
  choose η hη using fun j => ThomIncidence.Ordinary.matchingOrientation j (ω j)
  let A := fun j (c : CellAt X j) => (chartModel q c hq.1).some
  obtain ⟨sign,hs⟩ := controlledShifts G.O G.P G.L q l b η (fun j => (hη j).1) A
  let u := ThomIncidence.Degree.shifts G.O G.L l b A sign
  let s : shiftsToSites G.O q l b := fun j c => (readDisk G.O l b A j c).trans (u j c)
  refine ⟨s,⟨sign,rfl⟩,?_⟩
  intro _ j c i z
  obtain ⟨E,hw,h⟩ := entry G.O G.L l b hq.1 (e := diskProjection G b j)
    (projection_compatible G hq.1 b j).1 (A _ i) (A _ c) ω B hB η hη
  let r := (localFrame G.O q l b N (point _ i)).symm z
  let x := (u (j+1) i).symm r
  have key := E.injective ((h x).trans (ThomIncidence.Degree.sum_of_single E G.P G.L u (hs j i c E) x))
  rw [AddEquiv.symm_trans_apply,readSingle,AddEquiv.trans_apply,splitFace G hq.1]
  change localFrame G.O q l b N (point j c) (u j c
    ((A j c).changeDisk G.O _ _ |>.symm <| diskProjection G b j
      (faceQuotient G.O G.L q l b j i ((A _ i).changeDisk G.O _ _ x)) c)) = _
  rw [key,AddEquiv.apply_symm_apply,framedSum G.O q l b N hn E,hw]
  unfold x r
  rw [AddEquiv.apply_symm_apply,AddEquiv.apply_symm_apply]
  rfl

include hp hq op oq hn in
lemma thomLayers :
    ∃ (s : shiftsToSites G.O q l b) (H : ChLayers G.O q l b G.L G.T N ω),
      (∃ sign, s = geometricShift G b hq sign) ∧
      (∀ j c, H.shift j c = (s j c).trans (N.atSite (point j c))) ∧
      ∀ j c z, H.coords j ((G.model.split b j).symm (Pi.single c z)) =
        readSite G.O q l b N s j c z ⊗ₜ[ℤ] DeckSpec.diskClass (emptyPair X) j c (ω j) := by
  obtain ⟨s,hgeom,h⟩ := thomEntries G hp hq op oq b N hn ω
  let f := fun j => (G.model.split b j).trans (readAll G.O q l b N s j)
  let u := fun j c => (s j c).trans (N.atSite (point j c))
  let P := fun j => Incidence.piSum (fun c => ↥(diskCh G.O q l b j c))
    (readSite G.O q l b N s j)
  have ins (j) (c : CellAt X j) (z : diskCh G.O q l b j c) :
      Incidence.chCoords ω j (f j) ((G.model.split b j).symm (Pi.single c z)) =
        readSite G.O q l b N s j c z ⊗ₜ[ℤ] DeckSpec.diskClass (emptyPair X) j c (ω j) := by
    rw [← Incidence.ch_insert ω j (f j),show (f j).symm =
      (readAll G.O q l b N s j).symm.trans (G.model.split b j).symm from rfl,
      AddEquiv.trans_apply,readSingle,AddEquiv.symm_apply_apply]
  refine ⟨s,⟨fun j => (f j).trans (P j).symm,u,fun j => Incidence.chCoords ω j (f j),
    ?_,fun j => Incidence.ch_diff ω j (f j) (f (j+1)) (chFirst G.T.couple b j) (h j)⟩,hgeom,fun _ _ => rfl,ins⟩
  intro j c z
  change Incidence.chCoords ω j (f j) ((f j).symm (P j (DirectSum.of _ c z))) = _
  unfold P
  rw [Incidence.piSum_of]
  exact Incidence.ch_insert ω j (f j) c (readSite G.O q l b N s j c z)
end ThomRows

section PageValues
open CellPages JointTopology.CellComparison KTheoryFoundations.EquivariantPrismChainsSpec
open scoped TensorProduct

/-- Keep the representative formula while passing through a chain comparison. -/
lemma mappedPage (C : Couple.{u}) (S : Sequence C) (p i : ℤ)
    {A D B A' D' B' : Type u} [AddCommGroup A] [AddCommGroup D] [AddCommGroup B]
    [AddCommGroup A'] [AddCommGroup D'] [AddCommGroup B'] (f : A →+ D) (g : D →+ B)
    (f' : A' →+ D') (g' : D' →+ B') (e : C.E p i ≃+ D)
    (v : Morphism f g f' g') (h : Function.Bijective v.induced)
    (z : ∀ x, Z C 1 p i x ↔ g (e x) = 0)
    (b : ∀ x, TOP05.Couples.B C 1 p i x ↔ e x ∈ f.range) :
    ∃ u : (S.page 1 p i).G ≃+ homology f' g', ∀ x hx y (hy : g' y = 0),
      u ((S.page 1 p i).cls x hx) = QuotientAddGroup.mk (⟨y,hy⟩ : g'.ker) ↔
        v.m (e x) - y ∈ f'.range := by
  obtain ⟨r,hr⟩ := prove_pageCalculation C S p i (AddCommGrpCat.of A) (AddCommGrpCat.of D) (AddCommGrpCat.of B) f g e z b
  refine ⟨r.symm.trans (AddEquiv.ofBijective v.induced h),?_⟩
  intro x hx y hy
  rw [← hr x hx ((z x).mp hx),AddEquiv.trans_apply,AddEquiv.symm_apply_apply]
  change v.induced (QuotientAddGroup.mk _) = _ ↔ _
  rw [Morphism.induced,QuotientAddGroup.map_mk,QuotientAddGroup.eq_iff_sub_mem]
  rfl

variable [CWStructure X] {O : Operations.{u}} {P : Precomposition O} {L : Cancellation O}
  {b : ℤ} {ω : ∀ j, DiskOrientation.{u} j}
  {S : SectionTower O P L p q k l CellPages.unitParam}
  {T : FibreThomTower.ThomTower O L q l}
  {M : CellPages.Coordinates (mapsAt O p q k l b)}
  {N : CellPages.Coordinates (thomAt O q l b)}

abbrev coImage (H : CoLayers O P p q k l b L S M ω) (j : ℕ) (x : coIndex S.C b j) :=
  pre M.constant ((comparison (emptyPair X)).inv.f j) (H.coords j x)

abbrev chImage (H : ChLayers O q l b L T N ω) (j : ℕ) (x : chIndex T.couple b j) :=
  tens N.constant ((comparison (emptyPair X)).hom.f j) (H.coords j x)

lemma coPageValue (H : CoLayers O P p q k l b L S M ω) (j : ℕ) :
    ∃ e : (S.S.page 1 j (j-b)).G ≃+ singularCo M j, ∀ x hx u hu,
      e ((S.S.page 1 j (j-b)).cls x hx) = coClass M u hu ↔
        coImage H j x - readCo M j u ∈
          (coD (Sing (emptyPair X)) M.constant (j-1) j).range := by
  let K := CCell (emptyPair X)
  let D := Sing (emptyPair X)
  obtain ⟨e,he⟩ := mappedPage S.C S.S j (j-b)
    (coD K M.constant (j-1) j) (coD K M.constant j (j+1))
    (coD D M.constant (j-1) j) (coD D M.constant j (j+1)) (H.coords j)
    (pullComplex M.constant j (comparison (emptyPair X)).inv)
    (coComparison M.constant j (emptyPair X)).bijective (by
      intro x
      exact (cyclesFirst S.C S.S _ _ (↑(j+1 : ℕ)) (↑(j+1 : ℕ)-b) (by omega)
        (by omega) x).trans ((map_eq_zero_iff _ (H.coords (j+1)).injective).symm.trans
          (by rw [H.differential]))) (by
      intro x
      cases j with
      | succ j =>
        refine (boundariesFirst S.C S.S j (j-b) _ _ (by omega) (by omega) x).trans ?_
        exact rangeChange _ _ _ _ (H.differential j) x
      | zero =>
        rw [boundariesFirst S.C S.S (-1) (-1-b) _ _ (by omega) (by omega),
          Nat.zero_sub,CellPages.coZero]
        haveI := coEmpty S (-1) (-1-b) (by decide)
        constructor
        · rintro ⟨y,rfl⟩
          rw [Subsingleton.elim y 0,map_zero,map_zero]
          exact zero_mem _
        · rintro ⟨_,hy⟩
          exact ⟨0,(H.coords 0).injective (by rw [map_zero,map_zero]; exact hy)⟩)
  exact ⟨e,fun x hx u hu => he x hx (readCo M j u) ((readCo_cycle M j u).mp hu)⟩

lemma chPageValue (H : ChLayers O q l b L T N ω) (j : ℕ) :
    ∃ e : (T.pages.page 1 (-↑j) (-↑j-b)).G ≃+ singularCh N j, ∀ x hx v hv,
      e ((T.pages.page 1 (-↑j) (-↑j-b)).cls x hx) = chClass N v hv ↔
        chImage H j x - readCh N j v ∈
          (chD (Sing (emptyPair X)) N.constant (j+1) j).range := by
  let K := CCell (emptyPair X)
  let D := Sing (emptyPair X)
  obtain ⟨e,he⟩ := mappedPage T.couple T.pages (-↑j) (-↑j-b)
    (chD K N.constant (j+1) j) (chD K N.constant j (j-1))
    (chD D N.constant (j+1) j) (chD D N.constant j (j-1)) (H.coords j)
    (pushComplex N.constant j (comparison (emptyPair X)).hom)
    (chComparison N.constant j (emptyPair X)).bijective (by
      intro x
      cases j with
      | zero =>
        rw [cyclesFirst T.couple T.pages _ _ 1 (1-b) (by omega) (by omega),
          Nat.zero_sub,CellPages.chZero]
        exact iff_of_true ((chEmpty T 1 (1-b) (by decide)).elim _ _) rfl
      | succ j =>
        refine (cyclesFirst T.couple T.pages _ _ (-↑j) (-↑j-b) (by omega) (by omega) x).trans ?_
        change chFirst T.couple b j x = 0 ↔ chD (CCell (emptyPair X)) N.constant (j+1) j (H.coords (j+1) x) = 0
        rw [← H.differential,map_eq_zero_iff _ (H.coords _).injective]) (by
      intro x
      refine (boundariesFirst T.couple T.pages (-↑(j+1 : ℕ)) (-↑(j+1 : ℕ)-b) _ _
        (by omega) (by omega) x).trans ?_
      exact rangeChange _ _ _ _ (H.differential j) x)
  exact ⟨e,fun x hx v hv => he x hx (readCh N j v) ((readCh_cycle N j v).mp hv)⟩
end PageValues

section Rows
open CellPages CellPages.ThomIncidence.Skeleton SectionDegree FibreThomTower
open JointTopology.CellComparison KTheoryFoundations.EquivariantPrismChainsSpec
open scoped Classical TensorProduct
variable [CWStructure X] {a : classes (bare p l) (n+k+l)}
  (G : Geometric p q k l n a) (hp : Spherical p k) (hq : Spherical q l)
  (op : Orientation p k) (b : ℤ)

/-- Both cellular rows use one parallel frame. In particular the product
and split referred to in the two evaluation laws belong to G.model. -/
structure Rows where
  M : CellPages.Coordinates (mapsAt G.O p q k l b)
  transport : mapTransport G.O G.P p q k l b M
  C : Coefficients p q k l G.O G.P op b M.sys
  input : C.co = M.atSite
  sites : ∀ x, thomAt G.O q l b x ≃+ M.sys.F x
  along : thomTransport G.O q l b (withThomSites G.O M sites)
  rank : ∀ D : Sectioned pt.{u},
    ab G.O (stage (F p C.base) (l+b.toNat)) (stage D (k+(-b).toNat)) ≃+
      grp G.O (b+l).toNat (-(b+l)).toNat D
  natural : ∀ {D E} (v : Maps D E) z,
    rank E (FibreStableCone.post G.O _ (G.O.liftMap v (k+(-b).toNat)) z) =
      induced G.O v (b+l).toNat (-(b+l)).toNat (rank D z)
  evaluate : ∀ x z, M.atSite x z = sites x (rank (F q x)
    (G.P.pre _ (G.O.liftMap (ptMap (C.generator x).map) (l+b.toNat)) z))
  ω : ∀ j, DiskOrientation.{u} j
  σ : ℕ → ℤˣ
  start : σ 0 = 1
  co : CoLayers G.O G.P p q k l b G.L G.S M ω
  coProduct : co.product = (G.model.disks b).product
  sectionValue : ∀ j x c, co.coords j x (DeckSpec.diskClass (emptyPair X) j c (ω j)) =
    (σ j)⁻¹ • M.frame (point j c) (M.atSite (point j c)
      (((sectionDisks G b M hp.1 hq.1).diskAction j c).shift
        ((G.model.disks b).product j x c)))
  shifts : shiftsToSites G.O q l b
  controlled : ∃ sign, shifts = geometricShift G b hq sign
  ch : ChLayers G.O q l b G.L G.T (withThomSites G.O M sites) ω
  chShift : ∀ j c, ch.shift j c = (shifts j c).trans (sites (point j c))
  thomValue : ∀ j c z, ch.coords j ((G.model.split b j).symm (Pi.single c z)) =
    M.frame (point j c) (sites _ (shifts j c z)) ⊗ₜ[ℤ]
      DeckSpec.diskClass (emptyPair X) j c (ω j)

lemma rows [Finite (Σ j, Cell X j)] [ConnectedSpace X] (oq : Orientation q l) :
    Nonempty (Rows G hp hq op b) := by
  obtain ⟨ω,h⟩ := prove_computation G.O G.P G.L p q k l hp hq op oq G.S G.T
  obtain ⟨M,_,hm,_⟩ := h b
  obtain ⟨C,hc⟩ := coefficientsAt G.O G.P hp op b M hm
  obtain ⟨e,s,ht,hn,he⟩ := commonSystem G.O G.P G.L M hp C hc
  obtain ⟨σ,H,hσ,hprod,hH⟩ := sectionLayers G b M hp hq op oq hm ω
  obtain ⟨t,R,hgeom,hshift,hR⟩ := thomLayers G hp hq op oq b (withThomSites G.O M e) ht ω
  exact ⟨⟨M,hm,C,hc,e,ht,s,hn,he,ω,σ,hσ,H,hprod,hH,t,hgeom,R,hshift,hR⟩⟩
end Rows

section Indexed
open CellPages JointTopology.CellComparison PDSpec
variable [CWStructure X] {a : classes (bare p l) (n+k+l)}
  {G : Geometric p q k l n a} {hp : Spherical p k} {hq : Spherical q l}
  {op : Orientation p k} {b : ℤ} (D : Rows G hp hq op b)


lemma coValueAt (r i : ℤ) (j : ℕ) (h : r = j) (g : i = j-b) :
    ∃ e : (G.S.S.page 1 r i).G ≃+ singularCo D.M j,
      ∀ x hx u hu, e ((G.S.S.page 1 r i).cls x hx) = coClass D.M u hu ↔
        coImage D.co j (reindexE G.S.C h g x) - readCo D.M j u ∈
          (coD (Sing (emptyPair X)) D.M.constant (j-1) j).range := by
  subst r i
  exact coPageValue D.co j

lemma chValueAt (r i : ℤ) (j : ℕ) (h : r = -↑j) (g : i = -↑j-b) :
    ∃ e : (G.T.pages.page 1 r i).G ≃+ singularCh D.M j,
      ∀ y hy v hv, e ((G.T.pages.page 1 r i).cls y hy) = chClass D.M v hv ↔
        chImage D.ch j (reindexE G.T.couple h g y) - readCh D.M j v ∈
          (chD (Sing (emptyPair X)) D.M.constant (j+1) j).range := by
  subst r i
  exact chPageValue D.ch j

lemma scaledCycle {A : X → Ab.{u}} (M : CellPages.Coordinates A)
    {j : ℕ} (v : Cn M.sys j) (hv : cycle M.sys ∅ j v) (s : ℤˣ) :
    cycle M.sys ∅ j (s • v) := by
  apply (readCh_cycle M j _).mpr
  rw [Units.smul_def,map_zsmul,map_zsmul,(readCh_cycle M j v).mp hv,smul_zero]

lemma scaledClass {A : X → Ab.{u}} (M : CellPages.Coordinates A)
    {j : ℕ} (v : Cn M.sys j) (hv : cycle M.sys ∅ j v) (s : ℤˣ) :
    chClass M (s • v) (scaledCycle M v hv s) = s • chClass M v hv := by
  let d := chD (Sing (emptyPair X)) M.constant j (j-1)
  let x : d.ker := ⟨readCh M j v,(readCh_cycle M j v).mp hv⟩
  let y : d.ker := ⟨readCh M j (s • v),(readCh_cycle M j _).mp (scaledCycle M v hv s)⟩
  have he : y = (s : ℤ) • x := by
    apply Subtype.ext
    change readCh M j (s • v) = (s : ℤ) • readCh M j v
    rw [Units.smul_def,map_zsmul]
  let π := QuotientAddGroup.mk' ((chD (Sing (emptyPair X)) M.constant (j+1) j).range.comap
    d.ker.subtype)
  change π y = s • π x
  rw [he,map_zsmul]
  rfl

variable (r i : ℤ) (H : Rows G hp hq op (r-i))
  (w : cycles (X := X) ∅ n)

/-- Singular chain form of the outstanding geometric calculation.
The sign is uniform in the section and in the representing cocycle. -/
def LayerFormula : Prop :=
  ∃ s : ℤˣ, ∀ (hr : 0 ≤ r) (hs : r ≤ n)
    (h : r.toNat + ((n : ℤ)-r).toNat = n)
    (x : G.S.C.E r i), Z G.S.C 1 r i x →
    ∀ (u : Co H.M.sys r.toNat), cocycle H.M.sys ∅ u →
    coImage H.co r.toNat (reindexE G.S.C
      (show r = ↑r.toNat by omega) (show i = ↑r.toNat-(r-i) by omega) x) -
      readCo H.M _ u ∈ (coD (Sing (emptyPair X)) H.M.constant (r.toNat-1) r.toNat).range →
    let j := ((n : ℤ)-r).toNat
    chImage H.ch j (reindexE G.T.couple
      (show r-n = -↑j by unfold j; omega) (show i-n = -↑j-(r-i) by unfold j; omega)
      (G.M.g r i x)) - s • readCh H.M j (cap H.M.sys h u w.val) ∈
        (chD (Sing (emptyPair X)) H.M.constant (j+1) j).range

lemma ofLayerFormula (pd : orientedSpace.{u,u} X n (PDSpec.cls w))
    (hr : 0 ≤ r) (hs : r ≤ n) (sq : LayerFormula r i H w) :
    ∃ c : Coordinates G.M w r i, Nonempty (Coefficients p q k l G.O G.P op (r-i) c.L) := by
  obtain ⟨s,formula⟩ := sq
  let j := ((n : ℤ)-r).toNat
  obtain ⟨e,he⟩ := coValueAt H r i r.toNat (by omega) (by omega)
  obtain ⟨f,hf⟩ := chValueAt H (r-n) (i-n) j (by unfold j; omega) (by unfold j; omega)
  let R := translatedPage G.T.couple G.T.pages n r i
  let t := DistribMulAction.toAddEquiv (singularCh H.M j) s
  suffices ∃ c : Coordinates G.M w r i, c.L = H.M.sys by
    obtain ⟨c,hc⟩ := this
    exact ⟨c,by rw [hc]; exact ⟨H.C⟩⟩
  apply assemble G w pd r i H.M R (fun _ => e) (fun _ => f.trans t.symm)
  intro h _ _ x hx u hu hu' hy hv
  apply t.symm_apply_eq.mpr
  let y := G.M.g r i x
  let v := cap H.M.sys h u w.val
  have hy' := (translate_Z G.T.couple G.T.pages n r i y).mp hy
  change f ((G.T.pages.page 1 (r-n) (i-n)).cls y hy') = s • chClass H.M v hv
  rw [← scaledClass]
  apply (hf y hy' (s • v) (scaledCycle H.M v hv s)).mpr
  rw [Units.smul_def,map_zsmul]
  exact formula hr hs h x hx u hu ((he x hx u hu).mp hu')
end Indexed

section Reduce
open PDSpec CellPages JointTopology.CellComparison P202Specs.AlexanderWhitney
open scoped Classical TensorProduct
variable [CWStructure X] {A : X → Ab.{u}} (M : CellPages.Coordinates A)
  {j d : ℕ} (w : cycles (X := X) ∅ n)

lemma cycleOfBoundary (v : Co M.sys j) (h : cobounds M.sys ∅ j v) :
    cocycle M.sys ∅ v := by
  apply (readCo_cycle M j v).mpr
  obtain ⟨z,hz⟩ := (readCo_boundary M j v).mp h
  rw [← hz]
  let K := Sing (emptyPair X)
  ext x
  change z ((K.d j (j-1)).hom ((K.d (j+1) j).hom x)) = 0
  change z (((K.d (j+1) j ≫ K.d j (j-1))).hom x) = 0
  rw [K.d_comp_d]
  exact map_zero z

lemma capDifference (h : j+d=n) (u v : Co M.sys j) :
    readCh M d (cap M.sys h (u-v) w.val) =
      readCh M d (cap M.sys h u w.val) - readCh M d (cap M.sys h v w.val) := by
  rw [frontCapSum,frontCapSum,frontCapSum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun s _ => by
    rw [map_sub,AddMonoidHom.sub_apply,TensorProduct.sub_tmul,smul_sub]

lemma capCongruence (pd : orientedSpace.{u,u} X n (PDSpec.cls w)) (h : j+d=n)
    (v : (Sing (emptyPair X)).X j →+ M.constant) (u : Co M.sys j)
    (hv : v - readCo M j u ∈ (coD (Sing (emptyPair X)) M.constant (j-1) j).range) :
    (∑ s ∈ w.val.support, w.val s •
      (v (LocalComparison.basis X j (interval s 0 j (by omega))) ⊗ₜ[ℤ]
        LocalComparison.basis X d (interval s j d h.le))) -
      readCh M d (cap M.sys h u w.val) ∈
        (chD (Sing (emptyPair X)) M.constant (d+1) d).range := by
  obtain ⟨a,rfl⟩ := (readCo M j).surjective v
  have hb := (readCo_boundary M j (a-u)).mpr (by rw [map_sub]; exact hv)
  have hc := (((pd w rfl M.sys).1.1 j d h).1 _ (cycleOfBoundary M _ hb)).2.mpr hb
  rw [readCh_boundary,capDifference,frontCapSum] at hc
  exact hc
end Reduce

section Front
open CellPages JointTopology.CellComparison PDSpec P202Specs.AlexanderWhitney
open scoped Classical TensorProduct
variable [CWStructure X] {a : classes (bare p l) (n+k+l)}
  {G : Geometric p q k l n a} {hp : Spherical p k} {hq : Spherical q l}
  {op : Orientation p k} (r i : ℤ) (H : Rows G hp hq op (r-i))
  (w : cycles (X := X) ∅ n)

/-- Compute the singular diagonal on the section cochain read in the
actual cells. The back interval is placed in the Thom factor. -/
def frontSum (hr : 0 ≤ r) (hs : r ≤ n) (x : G.S.C.E r i) :=
  let j := r.toNat
  let d := ((n : ℤ)-r).toNat
  let v := coImage H.co j (reindexE G.S.C
    (show r = ↑j by unfold j; omega) (show i = ↑j-(r-i) by unfold j; omega) x)
  ∑ s ∈ w.val.support, w.val s •
    (v (LocalComparison.basis X j (interval s 0 j (by unfold j; omega))) ⊗ₜ[ℤ]
      LocalComparison.basis X d (interval s j d (by unfold j d; omega)))

def outputChain (hs : r ≤ n) (x : G.S.C.E r i) :=
  let d := ((n : ℤ)-r).toNat
  chImage H.ch d (reindexE G.T.couple
      (show r-n = -↑d by unfold d; omega) (show i-n = -↑d-(r-i) by unfold d; omega)
      (G.M.g r i x))

def diagonalCalculation (hr : 0 ≤ r) (hs : r ≤ n) : Prop :=
  let d := ((n : ℤ)-r).toNat
  ∃ s : ℤˣ, ∀ x, Z G.S.C 1 r i x →
    outputChain r i H hs x - s • frontSum r i H w hr hs x ∈
      (chD (Sing (emptyPair X)) H.M.constant (d+1) d).range

lemma ofDiagonal (pd : orientedSpace.{u,u} X n (PDSpec.cls w))
    (hr : 0 ≤ r) (hs : r ≤ n) (hd : diagonalCalculation r i H w hr hs) :
    LayerFormula r i H w := by
  obtain ⟨s,h⟩ := hd
  refine ⟨s,?_⟩
  intro _ _ he x hx u _ hu
  let d := ((n : ℤ)-r).toNat
  let B := (chD (Sing (emptyPair X)) H.M.constant (d+1) d).range
  have ht : frontSum r i H w hr hs x - readCh H.M d (cap H.M.sys he u w.val) ∈ B :=
    capCongruence H.M w pd he _ u hu
  have hh := B.add_mem (h x hx) (B.zsmul_mem ht (s : ℤ))
  rw [smul_sub,← Units.smul_def,← Units.smul_def,sub_add_sub_cancel] at hh
  exact hh
end Front

section Evaluation
open CellPages FibreStableCone JointGeometry.Spectra.Specs
variable [CWStructure X] {a : classes (bare p l) (n+k+l)}
  (G : Geometric p q k l n a) (r i : ℤ)


abbrev projectedTarget (q : C(V,X)) (k n : ℕ) (r i : ℤ) :=
  atPt (layerSpace (codomain q k i.toNat) n r)

def projectOutput :
    (translate G.T.couple n).E r i ≃+
      SectionDegree.ab G.O (sphere (n+k+l+(-i).toNat)) (projectedTarget q k n r i) :=
  (G.model.th.e (r-n) (i-n)).trans ((G.model.out r i).shift.middle.trans
    (AddEquiv.ofBijective (post G.O (sphere (n+k+l+(-i).toNat)) (G.model.out r i).project)
      (G.model.out r i).detects))

/-- Finite data for a section layer and the lifted collapse at the
same suspension height. The output is computed by the transport formula
on the product rectangle before projection to the stable group. -/
structure Evaluation (x : G.S.C.E r i) where
  m : ℕ
  sectionMap : strict p q k l r i m
  represents : Encodes p q k l G.O r i m sectionMap
    ((G.model.localIso r i).iso.symm (G.model.sec.e r i x))
  collapseMap : Maps (stage (sphere (n+k+l)) ((-i).toNat+m))
    (reducedStage (liftSource p l n) ((-i).toNat+m))
  supported : G.model.lift.b = cls (D := sphere (n+k+l))
    (E := FilteredPairing.R (liftSource p l n)) ((-i).toNat+m) collapseMap
  layerMap : BasedMap
    (rebase (CollapseComparison.inclusion X n) (domain p l ((-i).toNat+m))).reduced
    (layerSpace (codomain q k (i.toNat+m)) n r)
  rectangle : (G.model.transport.run ((-i).toNat+m) (i.toNat+m)).formula n r sectionMap layerMap
  output : Maps (reducedStage (liftSource p l n) ((-i).toNat+m))
    (stage (projectedTarget q k n r i) m)
  value : ∀ z, output.map (G.model.lift.reduction.e ((-i).toNat+m)
      ((stage (liftSource p l n) ((-i).toNat+m)).collapse z)) =
    (G.model.out r i).reduction m
      (layerMap ((rebase (CollapseComparison.inclusion X n)
        (domain p l ((-i).toNat+m))).collapse (changedInput (CollapseComparison.inclusion X n)
          (source p l unitParam) ((-i).toNat+m) z)))

def Evaluation.result {G : Geometric p q k l n a} {r i : ℤ} {x : G.S.C.E r i}
    (E : Evaluation G r i x) :
    SectionDegree.ab G.O (sphere (n+k+l+(-i).toNat)) (projectedTarget q k n r i) :=
  cls (D := sphere (n+k+l+(-i).toNat)) (E := projectedTarget q k n r i) E.m
    (renameMap (liftSphere (n+k+l) (-i).toNat E.m) rfl (comp E.output E.collapseMap))

lemma atHeight (x : G.S.C.E r i) (N : ℕ) :
    ∃ E : Evaluation G r i x, N ≤ E.m ∧
      projectOutput G r i (G.model.sign r i • G.M.g r i x) = E.result := by
  obtain ⟨⟨j,v⟩,hv⟩ := Quot.exists_rep G.model.lift.b
  obtain ⟨m,s,hm,hs⟩ := G.model.represents r i x (N+j)
  obtain ⟨u,hu⟩ := DiskModel.Adj.late (A := sphere (n+k+l))
    (B := FilteredPairing.R (liftSource p l n)) j v ((-i).toNat+m) (by omega)
  obtain ⟨g,hg,hy⟩ := G.model.formula r i m s x hs
  obtain ⟨f,hf,he⟩ := hy u (hv.symm.trans hu)
  let E : Evaluation G r i x := ⟨m,s,hs,u,hv.symm.trans hu,g,hg,f,hf⟩
  refine ⟨E,show N ≤ m by omega,?_⟩
  let read := G.model.th.e (r-n) (i-n)
  let y : G.T.couple.E (r-n) (i-n) := G.M.g r i x
  exact (congrArg (fun z => post G.O (sphere (n+k+l+(-i).toNat))
    (G.model.out r i).project ((G.model.out r i).shift.middle z))
      (map_zsmul read (G.model.sign r i) y)).trans he

lemma actualLayer (x : G.S.C.E r i) (N : ℕ) :
    ∃ E : Evaluation G r i x, N ≤ E.m ∧
      G.M.g r i x = G.model.sign r i • (projectOutput G r i).symm E.result := by
  obtain ⟨E,hN,hE⟩ := atHeight G r i x N
  refine ⟨E,hN,?_⟩
  rw [← hE,AddEquiv.symm_apply_apply,← mul_smul]
  rcases G.model.unitSign r i with h|h <;> simp [h]
end Evaluation

section Expansion
open CellPages JointTopology.CellComparison KTheoryFoundations.EquivariantPrismChainsSpec
open scoped Classical TensorProduct
variable [CWStructure X] [Finite (Σ j, Cell X j)] {a : classes (bare p l) (n+k+l)}
  {G : Geometric p q k l n a} {hp : Spherical p k} {hq : Spherical q l}
  {op : Orientation p k} {b : ℤ} (D : Rows G hp hq op b)

lemma sectionExpansion (j : ℕ) (x : coIndex G.S.C b j)
    (z : (Sing (emptyPair X)).X j) :
    letI : Fintype (CellAt X j) := Fintype.ofFinite _
    let B := Incidence.basis D.ω X j
    coImage D.co j x z =
      ∑ c, B.repr (((comparison (emptyPair X)).inv.f j).hom z) c •
        ((D.σ j)⁻¹ • D.M.frame (point j c) (D.M.atSite (point j c)
          (((sectionDisks G b D.M hp.1 hq.1).diskAction j c).shift
            ((G.model.disks b).product j x c)))) := by
  letI : Fintype (CellAt X j) := Fintype.ofFinite _
  intro B
  let t := ((comparison (emptyPair X)).inv.f j).hom z
  change D.co.coords j x t = _
  conv_lhs => rw [← B.sum_repr t]
  rw [map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  refine (congrArg (D.co.coords j x) (int_smul_eq_zsmul
    (inferInstanceAs (Module ℤ ((Incidence.C X).X j))) (B.repr t c) (B c))).trans ?_
  refine (map_zsmul (D.co.coords j x) (B.repr t c) (B c)).trans ?_
  exact congrArg (B.repr t c • ·) ((congrArg (D.co.coords j x)
    (Incidence.basis_disk D.ω j c)).trans (D.sectionValue j x c))

lemma thomExpansion (j : ℕ) (y : chIndex G.T.couple b j) :
    letI : Fintype (CellAt X j) := Fintype.ofFinite _
    chImage D.ch j y = ∑ c, D.M.frame (point j c) (D.sites _
      (D.shifts j c (G.model.split b j y c))) ⊗ₜ[ℤ]
      ((comparison (emptyPair X)).hom.f j).hom (DeckSpec.diskClass (emptyPair X) j c (D.ω j)) := by
  letI : Fintype (CellAt X j) := Fintype.ofFinite _
  let u := G.model.split b j
  have e : ∑ c, u.symm (Pi.single c (u y c)) = y := by
    apply u.injective
    rw [map_sum]
    simp only [AddEquiv.apply_symm_apply]
    funext c
    simp [Finset.sum_apply]
  conv_lhs => rw [← e]
  unfold chImage
  rw [map_sum,map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  unfold u
  rw [D.thomValue]
  rfl
end Expansion

section CellularClass
open CellPages JointTopology.CellComparison PDSpec
open P202Specs.SingularChains P202Specs.RelativeSingularChains
open scoped Classical
variable (X : TopCat.{u}) [CWStructure X]

abbrev absoluteProjection :=
  projection (chainFunctor ℤ ℤ) (LocalComparison.pair X)

def cellularRead : complex ℤ ℤ X ⟶ CCell (emptyPair X) :=
  absoluteProjection X ≫ (comparison (emptyPair X)).inv

lemma projection_eq (n : ℕ) (z : Chains ℤ X n) :
    ((absoluteProjection X).f n).hom z = (LocalComparison.basis X n).repr.symm z := by
  let B := LocalComparison.basis X n
  have e : ((absoluteProjection X).f n).hom = B.repr.symm.toLinearMap := by
    apply Finsupp.lhom_ext'
    intro s
    apply LinearMap.ext_ring
    change ((absoluteProjection X).f n).hom (Finsupp.single s 1) =
      B.repr.symm (Finsupp.single s 1)
    rw [B.repr_symm_single_one]
    exact (LocalComparison.basis_eq s).symm
  exact DFunLike.congr_fun e z

variable {X}
def cellCycle (w : cycles (X := X) ∅ n) :=
  ((cellularRead X).f n).hom w.val

lemma cellCycle_closed (w : cycles (X := X) ∅ n) (j : ℕ) :
    ((CCell (emptyPair X)).d n j).hom (cellCycle w) = 0 := by
  have h := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom ((cellularRead X).comm n j)) w.val
  change _ = ((cellularRead X).f j).hom (((complex ℤ ℤ X).d n j).hom w.val) at h
  rw [(CollapseOrientation.memCycle w.val).mp w.property j,map_zero] at h
  exact h

lemma cellCycle_null (w : cycles (X := X) ∅ n) :
    PDSpec.cls w = 0 ↔
      ∃ b, ((CCell (emptyPair X)).d (n+1) n).hom b = cellCycle w := by
  rw [CollapseOrientation.null_iff]
  constructor
  · rintro ⟨b,hb⟩
    refine ⟨((cellularRead X).f (n+1)).hom b,?_⟩
    exact (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
      ((cellularRead X).comm (n+1) n)) b).trans (congrArg ((cellularRead X).f n).hom hb)
  rintro ⟨b,hb⟩
  let K := Sing (emptyPair X)
  let e := comparison (emptyPair X)
  let h := e.homotopyInvHomId
  let u : K.X n := ((absoluteProjection X).f n).hom w.val
  have hu : (K.d n (n-1)).hom u = 0 := by
    have he := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
      ((absoluteProjection X).comm n (n-1))) w.val
    change _ = ((absoluteProjection X).f (n-1)).hom
      (((complex ℤ ℤ X).d n (n-1)).hom w.val) at he
    rw [(CollapseOrientation.memCycle w.val).mp w.property _,map_zero] at he
    exact he
  have he := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    (homotopyAt n e.inv e.hom h)) u
  change (e.hom.f n).hom (cellCycle w) =
    (h.hom (n-1) n).hom ((K.d n (n-1)).hom u) +
      (K.d (n+1) n).hom ((h.hom n (n+1)).hom u) + u at he
  rw [hu,map_zero,zero_add,← hb] at he
  let t := (e.hom.f (n+1)).hom b - (h.hom n (n+1)).hom u
  have ht : (K.d (n+1) n).hom t = u := by
    unfold t
    rw [map_sub]
    have hc : (K.d (n+1) n).hom ((e.hom.f (n+1)).hom b) =
        (e.hom.f n).hom (((CCell (emptyPair X)).d (n+1) n).hom b) :=
      DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (e.hom.comm (n+1) n)) b
    rw [hc]
    exact sub_eq_iff_eq_add'.mpr he
  let z := (LocalComparison.basis X (n+1)).repr t
  refine ⟨z,(LocalComparison.basis X n).repr.symm.injective ?_⟩
  rw [← projection_eq,← projection_eq]
  have hz : ((absoluteProjection X).f (n+1)).hom z = t := by
    rw [projection_eq]
    exact LinearEquiv.symm_apply_apply _ _
  exact (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    ((absoluteProjection X).comm (n+1) n).symm) z).trans
      ((congrArg (K.d (n+1) n).hom hz).trans ht)

lemma cellCycle_eq (v w : cycles (X := X) ∅ n) :
    PDSpec.cls v = PDSpec.cls w ↔ ∃ b,
      ((CCell (emptyPair X)).d (n+1) n).hom b = cellCycle v - cellCycle w := by
  have h := cellCycle_null (v-w)
  unfold PDSpec.cls cellCycle at *
  rw [map_sub,sub_eq_zero,Submodule.coe_sub,map_sub] at h
  exact h

def realizeCell (b : (CCell (emptyPair X)).X n)
    (hb : ∀ j, ((CCell (emptyPair X)).d n j).hom b = 0) :
    cycles (X := X) ∅ n := by
  let e := comparison (emptyPair X)
  let t := (LocalComparison.basis X n).repr ((e.hom.f n).hom b)
  refine ⟨t,(CollapseOrientation.memCycle t).mpr fun j => ?_⟩
  apply (LocalComparison.basis X j).repr.symm.injective
  rw [map_zero,← projection_eq]
  have ht : ((absoluteProjection X).f n).hom t = (e.hom.f n).hom b := by
    rw [projection_eq]
    exact LinearEquiv.symm_apply_apply _ _
  refine (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    ((absoluteProjection X).comm n j).symm) t).trans ?_
  change ((Sing (emptyPair X)).d n j).hom (((absoluteProjection X).f n).hom t) = 0
  rw [ht]
  refine (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (e.hom.comm n j)) b).trans ?_
  change (e.hom.f j).hom (((CCell (emptyPair X)).d n j).hom b) = 0
  rw [hb,map_zero]

lemma realizeCell_boundary (b : (CCell (emptyPair X)).X n)
    (hb : ∀ j, ((CCell (emptyPair X)).d n j).hom b = 0) :
    ∃ y, ((CCell (emptyPair X)).d (n+1) n).hom y =
      cellCycle (realizeCell b hb) - b := by
  let e := comparison (emptyPair X)
  let h := e.homotopyHomInvId
  have ht : ((absoluteProjection X).f n).hom (realizeCell b hb).val = (e.hom.f n).hom b := by
    rw [projection_eq]
    exact LinearEquiv.symm_apply_apply _ _
  refine ⟨(h.hom n (n+1)).hom b,?_⟩
  change _ = (e.inv.f n).hom (((absoluteProjection X).f n).hom (realizeCell b hb).val) - b
  rw [ht]
  have he := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    (homotopyAt n e.hom e.inv h)) b
  change (e.inv.f n).hom ((e.hom.f n).hom b) =
    (h.hom (n-1) n).hom (((CCell (emptyPair X)).d n (n-1)).hom b) +
      ((CCell (emptyPair X)).d (n+1) n).hom ((h.hom n (n+1)).hom b) + b at he
  rw [hb,map_zero,zero_add] at he
  exact (sub_eq_iff_eq_add.mpr he).symm

lemma realizeCell_class (b : (CCell (emptyPair X)).X n)
    (hb : ∀ j, ((CCell (emptyPair X)).d n j).hom b = 0)
    (w : cycles (X := X) ∅ n) :
    PDSpec.cls (realizeCell b hb) = PDSpec.cls w ↔
      ∃ y, ((CCell (emptyPair X)).d (n+1) n).hom y = b - cellCycle w := by
  rw [cellCycle_eq]
  obtain ⟨t,ht⟩ := realizeCell_boundary b hb
  constructor
  · rintro ⟨v,hv⟩
    exact ⟨v-t,by rw [map_sub,hv,ht]; abel⟩
  · rintro ⟨v,hv⟩
    exact ⟨t+v,by rw [map_add,ht,hv,sub_add_sub_cancel]⟩

end CellularClass

section Canonical
open JointGeometry.Spectra.Specs hiding shift
open ThomSuspensionGroups
variable {P : Oriented.{u} k}

/-- Use the cone and suspension coordinates built from the actual
quotient maps. Keep the given Thom comparison and initial generator. -/
def canonical (C : Data P n) :=
  CollapseOrientation.data P n C.thom C.src.gen C.src.generates

lemma canonicalCompatible (C : Data P n) : compatible (canonical C) :=
  CollapseOrientation.wellDefined P n C.thom C.src.gen C.src.generates

lemma canonicalSign [CWStructure P.base] [ConnectedSpace P.base] (C : Data P n) (a : Collapse P n l)
    (w : PDSpec.cycles (X := P.base) ∅ n)
    (pd : PDSpec.orientedSpace.{u,u} P.base n (PDSpec.cls w))
    (ha : Normalized C l a (PDSpec.cls w)) :
    ∃ s : ℤˣ, ∀ m (v : RepMap P n l m), a = repClass (P := P) (n := n) l m v →
      image (canonical C) l m v = s • PDSpec.cls w := by
  have hg := CollapseOrientation.fundamental (PDSpec.cls w) pd
  have onto := (CollapseOrientation.signComparison CollapseOrientation.frameIso C _ pd hg l a).1 ha
  obtain ⟨w',hs,_,j,u,hu,hw⟩ :=
    (CollapseOrientation.signComparison CollapseOrientation.frameIso (canonical C) _ pd hg l a).2 onto
  obtain ⟨s,h⟩ : ∃ s : ℤˣ, PDSpec.cls w' = s • PDSpec.cls w := by
    rcases hs with he|he
    · exact ⟨1,by simpa using he⟩
    · exact ⟨-1,by simpa using he⟩
  exact ⟨s,fun m v hv => (canonicalCompatible C l m j v u (hv.symm.trans hu)).trans
    (hw.trans h)⟩

variable {A B : BasedSpace.{u}}
def iterMap (g : BasedMap A B) : ∀ j, BasedMap (iter A j) (iter B j)
  | 0 => g
  | j+1 => suspMap (iterMap g j)

lemma iter_natural (c : Good A) (d : Good B) (g : BasedMap A B) (i : ℤ) (j : ℕ) :
    push (iterMap g j) (i+j) ≫ (shift (CollapseOrientation.steps d) i j).hom =
    (shift (CollapseOrientation.steps c) i j).hom ≫ push g i := by
  induction j with
  | zero =>
    simp only [shift,iterMap]
    exact castPush g (by simp)
  | succ j ih =>
    have e : push (iterMap g (j+1)) (i+j+1) ≫
        ((CollapseOrientation.steps d).δ j (i+j)).hom =
        ((CollapseOrientation.steps c).δ j (i+j)).hom ≫ push (iterMap g j) (i+j) :=
      desuspend_natural (CollapseOrientation.goodIter c j) (CollapseOrientation.goodIter d j)
        (iterMap g j) (i+j)
    simp only [shift,Iso.trans_hom,eqToIso.hom,Category.assoc]
    rw [← Category.assoc,castPush,Category.assoc,← Category.assoc (push _ _),e,Category.assoc,ih]
    omega

open ThomFamilies.FibreModel

def readThom (T : CollapseOrientationSpec.Thom.{u} k) (P : Oriented.{u} k) (n l m : ℕ) :
    R (iter (iter (space P.proj) l) m) (((n+k+l : ℕ) : ℤ)+m) ⟶ ThomFamily.H P.base n :=
  (shift (CollapseOrientation.steps (CollapseOrientation.goodIter (coneGood P.proj) l))
      (n+k+l : ℕ) m).hom ≫
    eqToHom (congrArg (R (iter (space P.proj) l))
      (show ((n+k+l : ℕ) : ℤ) = (n : ℤ)+k+l by simp)) ≫
    (shift (CollapseOrientation.steps (coneGood P.proj)) (n+k : ℤ) l).hom ≫
    (T.T P n).hom

lemma readThom_natural (T : CollapseOrientationSpec.Thom.{u} k)
    {Q : Oriented.{u} k} (s : Square Q.proj P.proj)
    (hs : ThomSuspensionSpec.positive Q P s) (n l m : ℕ) :
    push (iterMap (iterMap s.map l) m) (((n+k+l : ℕ) : ℤ)+m) ≫ readThom T P n l m =
      readThom T Q n l m ≫ ThomFamily.forward s.base n := by
  unfold readThom
  simp only [Category.assoc]
  rw [← Category.assoc,iter_natural,Category.assoc,← Category.assoc (push _ _),castPush,
    Category.assoc,← Category.assoc (push _ _),iter_natural,Category.assoc,T.natural Q P s hs]
  omega

def unframed (C : Data P n) (l m : ℕ) (v : RepMap P n l m) :=
  let d := n+k+l
  (push (((canonical C).tgt.stable l).frame m).back ((d : ℤ)+m)).hom
    ((push (underlying v) ((d : ℤ)+m)).hom ((canonical C).src.generator d m))

lemma readThom_unframed (C : Data P n) (l m : ℕ) (v : RepMap P n l m) :
    (readThom C.thom P n l m).hom (unframed C l m v) =
      (canonical C).integral.e (image (canonical C) l m v) :=
  ((canonical C).integral.e.apply_symm_apply _).symm

lemma supportedThom [CWStructure P.base] [ConnectedSpace P.base]
    (C : Data P n) (a : Collapse P n l)
    (w : PDSpec.cycles (X := P.base) ∅ n)
    (pd : PDSpec.orientedSpace.{u,u} P.base n (PDSpec.cls w))
    (ha : Normalized C l a (PDSpec.cls w)) :
    ∃ ε : ℤˣ, ∀ (m : ℕ) (v : RepMap P n l m), a = repClass (P := P) (n := n) l m v →
    ∀ (Q : Oriented.{u} k) (s : Square Q.proj P.proj), ThomSuspensionSpec.positive Q P s →
    ∀ t, (push (iterMap (iterMap s.map l) m) (((n+k+l : ℕ) : ℤ)+m)).hom t =
        unframed C l m v →
      (ThomFamily.forward s.base n).hom ((readThom C.thom Q n l m).hom t) =
        (canonical C).integral.e (ε • PDSpec.cls w) := by
  obtain ⟨ε,hε⟩ := canonicalSign C a w pd ha
  refine ⟨ε,?_⟩
  intro m v hv Q s hs t ht
  refine (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    (readThom_natural C.thom s hs n l m).symm) t).trans ?_
  exact (congrArg (readThom C.thom P n l m).hom ht).trans
    ((readThom_unframed C l m v).trans (congrArg (canonical C).integral.e (hε m v hv)))


open FibreSectionModel.Layer (lat_ind lat)
open scoped unitInterval
variable {Y : TopCat.{u}} (p : C(U,X)) (f : C(Y,X))

def diskInput (l : ℕ) (z : (family p l).total) :=
  ((CollapseOrientation.target p).e l).e.symm ((family p l).collapse z)

lemma diskInput_lat (l : ℕ) (t : I) (z : (family p l).total) :
    diskInput p (l+1) ((family p l).latitude (t,z)) =
      suspMk _ t (diskInput p l z) :=
  (((CollapseOrientation.target p).e (l+1)).e.symm_apply_eq).mpr
    ((CollapseOrientation.target p).lat l t z).symm

lemma diskInput_sec (l : ℕ) (x : X) :
    diskInput p l ((family p l).sec x) = (iter (space p) l).point := by
  unfold diskInput
  rw [ThomFamilies.section_mk]
  exact (Homeomorph.symm_apply_eq _).mpr ((CollapseOrientation.target p).e l).base.symm

lemma diskInput_down [T2Space X] [LocallyCompactSpace Y] (l : ℕ)
    (z : (family (pull p f) l).total) :
    diskInput p l (((coneChange p f).iterate l).down z) =
      iterMap (ThomFamily.comparison p f).map l (diskInput (pull p f) l z) := by
  induction l with
  | zero =>
    induction z using Quot.ind with
    | _ z => rcases z with (x|x)|⟨t,a⟩ <;> rfl
  | succ l ih =>
    revert z
    apply lat_ind
    · intro x
      erw [Change.sec,diskInput_sec,diskInput_sec,BasedMap.point_eq]
    · intro t z
      change diskInput p (l+1) ((family p l).latitude
        (t,((coneChange p f).iterate l).down z)) =
        iterMap _ (l+1) (diskInput (pull p f) (l+1) ((family (pull p f) l).latitude (t,z)))
      rw [diskInput_lat,diskInput_lat,ih]
      rfl

def stableInput (l : ℕ) (r : Reduction (family p l)) (m : ℕ)
    (z : (stage (family p l) m).total) :=
  (((CollapseOrientation.target p).stable l).frame m).e.symm
    (r.e m ((stage (family p l) m).collapse z))

lemma stableInput_lat (l : ℕ) (r : Reduction (family p l)) (m : ℕ)
    (t : I) (z : (stage (family p l) m).total) :
    stableInput p l r (m+1) ((stage (family p l) m).latitude (t,z)) =
      suspMk _ t (stableInput p l r m z) := by
  apply (Homeomorph.symm_apply_eq _).mpr
  rw [r.lat, Tower.lat]
  unfold stableInput
  rw [Homeomorph.apply_symm_apply]

lemma stableInput_sec (l : ℕ) (r : Reduction (family p l)) (m : ℕ) (x : X) :
    stableInput p l r m ((stage (family p l) m).sec x) =
      (iter (iter (space p) l) m).point := by
  unfold stableInput
  rw [ThomFamilies.section_mk,r.based]
  exact (Homeomorph.symm_apply_eq _).mpr
    (((CollapseOrientation.target p).stable l).frame m).base.symm

lemma stableInput_down [T2Space X] [LocallyCompactSpace Y] (l : ℕ)
    (r : Reduction (family p l)) (s : Reduction (family (pull p f) l)) (m : ℕ)
    (z : (stage (family (pull p f) l) m).total) :
    stableInput p l r m ((((coneChange p f).iterate l).iterate m).down z) =
      iterMap (iterMap (ThomFamily.comparison p f).map l) m
        (stableInput (pull p f) l s m z) := by
  induction m with
  | zero =>
    unfold stableInput
    rw [r.zero,s.zero]
    exact diskInput_down p f l z
  | succ m ih =>
    revert z
    apply lat_ind
    · intro x
      erw [Change.sec,stableInput_sec,stableInput_sec,BasedMap.point_eq]
    · intro t z
      change stableInput p l r (m+1) ((stage (family p l) m).latitude
        (t,(((coneChange p f).iterate l).iterate m).down z)) =
        iterMap _ (m+1) (stableInput (pull p f) l s (m+1)
          ((stage (family (pull p f) l) m).latitude (t,z)))
      rw [stableInput_lat,stableInput_lat,ih]
      rfl


open FibreEvaluation.ReductionMaps
variable [T2Space X] [LocallyCompactSpace Y]

def readOver {D : Sectioned Y} (r : Reduction D) (l m : ℕ)
    (u : OverMap f (stage D m) (stage (family p l) m)) :
    BasedMap (pointed (reducedStage D m)) (iter (iter (space (pull p f)) l) m) :=
  let b := ((coneChange p f).iterate l).iterate m
  let v := u.read b (ident _)
  let s := reduction (family (pull p f) l)
  (((CollapseOrientation.target (pull p f)).stable l).frame m).back.comp
    (underlying (conjugate r s m v))

lemma readOver_comm {D : Sectioned Y} (r : Reduction D) (l m : ℕ)
    (u : OverMap f (stage D m) (stage (family p l) m))
    (s : Reduction (family p l)) (g : Maps (reducedStage D m) (reducedStage (family p l) m))
    (hg : ∀ z, g.map (r.e m ((stage D m).collapse z)) =
      s.e m ((stage (family p l) m).collapse (u.val z))) :
    (iterMap (iterMap (ThomFamily.comparison p f).map l) m).comp (readOver p f r l m u) =
      (((CollapseOrientation.target p).stable l).frame m).back.comp (underlying g) := by
  apply BasedMap.ext
  intro x
  induction x using reduced_ind r m with
  | base => erw [BasedMap.point_eq,BasedMap.point_eq]
  | mk z =>
    let b := ((coneChange p f).iterate l).iterate m
    let v := u.read b (ident _)
    let t := reduction (family (pull p f) l)
    change iterMap (iterMap (ThomFamily.comparison p f).map l) m
      ((((CollapseOrientation.target (pull p f)).stable l).frame m).e.symm
        ((conjugate r t m v).map (r.e m ((stage D m).collapse z)))) =
      (((CollapseOrientation.target p).stable l).frame m).e.symm
        (g.map (r.e m ((stage D m).collapse z)))
    rw [conjugate_apply,hg]
    have he : b.down (v.map z) = u.val z := u.read_down b (ident _) z
    exact (stableInput_down p f l s t m (v.map z)).symm.trans
      (congrArg (stableInput p l s m) he)

end Canonical
section SkeletonInput
open JointGeometry.Spectra.Specs
variable [CWStructure X] [Finite (Σ j, Cell X j)]

lemma finiteSkeleton (X : TopCat.{u}) [CWStructure X] [Finite (Σ j, Cell X j)] (n : ℕ) :
    FiniteCW (sk X n) := by
  unfold sk
  rw [P202.Topology.skeletonIndexing]
  refine ⟨P202.Topology.skeletalCWStructure (X := X) (n+1),?_⟩
  change Finite (Σ j, {c : Cell X j // j < n+1})
  refine Finite.of_injective (fun c => (⟨c.1,c.2.val⟩ : Σ j, Cell X j)) ?_
  rintro ⟨j,⟨x,h⟩⟩ ⟨i,⟨y,g⟩⟩ he
  cases he
  rfl

variable {a : classes (bare p l) (n+k+l)} (G : Geometric p q k l n a)

def overSkeleton (m : ℕ) : OverMap (CollapseComparison.inclusion X n)
    (stage (liftSource p l n) m) (stage (family p l) m) :=
  let d := (rebaseChange (CollapseComparison.inclusion X n)
    (source p l CellPages.unitParam)).forget.iterate m
  let u := G.O.liftMap (G.O.liftMap G.model.lift.removeUnit l) m
  ⟨u.map.comp d.val,fun z => (u.over _).trans (d.proj z),fun y =>
    (congrArg u.map (d.sec y)).trans (u.based _)⟩

local instance skCompact : CompactSpace (sk X n) := Encoding.compactSkeleton X n
local instance skHausdorff : T2Space (sk X n) := inferInstanceAs (T2Space (skeleton X n))

def onSkeleton (m : ℕ) :=
  readOver p (CollapseComparison.inclusion X n) G.model.lift.reduction l m (overSkeleton G m)

variable [ConnectedSpace X] (z : PDSpec.Absolute X n)
    (h : PDSpec.finiteComplex.{u,u} X n z) (hp : Spherical p k) (op : Orientation p k)
    (C : Data (bundle n z h p k hp op) n)

def supportedClass (m : ℕ) (v : Maps (stage (sphere (n+k+l)) m)
    (reducedStage (liftSource p l n) m)) :=
  let Q := ThomFamilies.reindex (bundle n z h p k hp op)
    (finiteSkeleton X n) (CollapseComparison.inclusion X n)
  let d := n+k+l
  (readThom C.thom Q n l m).hom
    ((push ((onSkeleton G m).comp (underlying v)) ((d : ℤ)+m)).hom
      ((canonical C).src.generator d m))

lemma supportedClass_inclusion (w : PDSpec.cycles (X := X) ∅ n)
    (pd : PDSpec.orientedSpace.{u,u} X n (PDSpec.cls w))
    (ha : Normalized C l a (PDSpec.cls w)) :
    ∃ ε : ℤˣ, ∀ m (v : Maps (stage (sphere (n+k+l)) m)
      (reducedStage (liftSource p l n) m)),
      G.model.lift.b = cls (D := sphere (n+k+l))
        (E := FilteredPairing.R (liftSource p l n)) m v →
      (ThomFamily.forward (CollapseComparison.inclusion X n) n).hom (supportedClass G z h hp op C m v) =
        (canonical C).integral.e (ε • PDSpec.cls w) := by
  letI : CWStructure (bundle n z h p k hp op).base := inferInstanceAs (CWStructure X)
  letI : ConnectedSpace (bundle n z h p k hp op).base := inferInstanceAs (ConnectedSpace X)
  obtain ⟨ε,hε⟩ := supportedThom C a w pd ha
  refine ⟨ε,?_⟩
  intro m v hv
  obtain ⟨g,hg,he⟩ := G.model.lift.supported m v hv
  let f := CollapseComparison.inclusion X n
  let Q := ThomFamilies.reindex (bundle n z h p k hp op) (finiteSkeleton X n) f
  let d := n+k+l
  let t := ((push ((onSkeleton G m).comp (underlying v)) ((d : ℤ)+m)).hom
      ((canonical C).src.generator d m))
  refine hε m (FibreStableCone.comp g v) he Q (ThomFamily.comparison p f)
    (ThomFamilies.Change.positiveComparison f op) t ?_
  let e := iterMap (iterMap (ThomFamily.comparison p f).map l) m
  let b := (((CollapseOrientation.target p).stable l).frame m).back
  have eq : e.comp (onSkeleton G m) = b.comp (underlying g) :=
    readOver_comm p f G.model.lift.reduction l m (overSkeleton G m) G.model.lift.plain g hg
  have eq' : e.comp ((onSkeleton G m).comp (underlying v)) =
      b.comp (underlying (FibreStableCone.comp g v)) :=
    congrArg (fun a => a.comp (underlying v)) eq
  have comm := congrArg (fun a => push a ((d : ℤ)+m)) eq'
  rw [CollapseOrientation.compPush,CollapseOrientation.compPush b] at comm
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom comm)
    ((canonical C).src.generator d m)
end SkeletonInput

section IntegralPush
open PDSpec P202Specs.SingularChains HomologicalComplex TOP05
variable {Y : TopCat.{u}} (f : C(Y,X))

def mapCycle (w : cycles (X := Y) ∅ n) : cycles (X := X) ∅ n := by
  let g := chainMap ℤ ℤ (TopCat.ofHom f)
  refine ⟨(g.f n).hom w.val,(CollapseOrientation.memCycle _).mpr fun j => ?_⟩
  refine (CategoryTheory.congr_fun (g.comm n j) w.val).trans ?_
  change (g.f j).hom (((complex ℤ ℤ Y).d n j).hom w.val) = 0
  rw [(CollapseOrientation.memCycle w.val).mp w.property j,map_zero]

lemma integral_push (S : Integral Y n) (T : Integral X n) (w : cycles (X := Y) ∅ n) :
    (ThomFamily.forward f n).hom (S.e (PDSpec.cls w)) = T.e (PDSpec.cls (mapCycle f w)) := by
  obtain ⟨b,hb,eb⟩ := S.chain w
  obtain ⟨c,hc,ec⟩ := T.chain (mapCycle f w)
  let g := OrdinarySpec.sing.map (TopCat.ofHom f)
  have eq : (cyclesMap g n).hom b = c := by
    apply (ModuleCat.mono_iff_injective ((OrdinarySpec.sing.obj X).iCycles n)).mp inferInstance
    refine (CategoryTheory.congr_fun (cyclesMap_i g (n : ℤ)) b).trans ?_
    let a := ordinaryNonnegativeIso ℤ ℤ Y n
    let d := ordinaryNonnegativeIso ℤ ℤ X n
    have eb' : a.inv.hom w.val = ((OrdinarySpec.sing.obj Y).iCycles n).hom b :=
      (congrArg a.inv.hom hb.symm).trans (a.toLinearEquiv.symm_apply_apply _)
    have ec' : d.inv.hom (mapCycle f w).val = ((OrdinarySpec.sing.obj X).iCycles n).hom c :=
      (congrArg d.inv.hom hc.symm).trans (d.toLinearEquiv.symm_apply_apply _)
    refine Eq.trans ?_ ec'
    exact (congrArg (g.f n).hom eb'.symm).trans
      (CategoryTheory.congr_fun (P202.CupProduct.ordinary_chainMap_degree ℤ (TopCat.ofHom f) n) w.val)
  rw [← eb,← ec,← eq]
  exact (CategoryTheory.congr_fun (homologyπ_naturality g (n : ℤ)) b)

end IntegralPush

section SupportedCycle
open PDSpec
variable [CWStructure X] [Finite (Σ j, Cell X j)]
    {a : classes (bare p l) (n+k+l)} (G : Geometric p q k l n a)
    [ConnectedSpace X] (z : Absolute X n) (h : finiteComplex.{u,u} X n z)
    (hp : Spherical p k) (op : Orientation p k)
    (C : Data (bundle n z h p k hp op) n)

lemma skeletonCycle (w : cycles (X := X) ∅ n)
    (pd : orientedSpace.{u,u} X n (PDSpec.cls w))
    (ha : Normalized C l a (PDSpec.cls w)) :
    ∃ ε : ℤˣ, ∀ m (v : Maps (stage (sphere (n+k+l)) m)
      (reducedStage (liftSource p l n) m)),
      G.model.lift.b = FibreEvaluationSpec.cls (D := sphere (n+k+l))
        (E := FilteredPairing.R (liftSource p l n)) m v →
      ∃ c : cycles (X := sk X n) ∅ n,
        (CollapseOrientation.integral (sk X n) n).e (PDSpec.cls c) =
          supportedClass G z h hp op C m v ∧
        PDSpec.cls (mapCycle (CollapseComparison.inclusion X n) c) = ε • PDSpec.cls w ∧
        ∃ y, ((CellPages.Incidence.C X).d (n+1) n).hom y =
          cellCycle (mapCycle (CollapseComparison.inclusion X n) c) - cellCycle (ε • w) := by
  obtain ⟨ε,hε⟩ := supportedClass_inclusion G z h hp op C w pd ha
  refine ⟨ε,?_⟩
  intro m v hv
  let S := CollapseOrientation.integral (sk X n) n
  let T : Integral X n := (canonical C).integral
  obtain ⟨c,hc⟩ := (nullCycles (X := sk X n) ∅ n).mkQ_surjective
    (S.e.symm (supportedClass G z h hp op C m v))
  have he : S.e (PDSpec.cls c) = supportedClass G z h hp op C m v :=
    (congrArg S.e hc).trans (S.e.apply_symm_apply _)
  have eq : PDSpec.cls (mapCycle (CollapseComparison.inclusion X n) c) = ε • PDSpec.cls w := by
    apply T.e.injective
    rw [← integral_push _ S T,he]
    exact hε m v hv
  refine ⟨c,he,eq,(cellCycle_eq _ _).mp ?_⟩
  rw [eq,Units.smul_def,Units.smul_def]
  exact (map_zsmul (nullCycles (X := X) ∅ n).mkQ (ε : ℤ) w).symm
end SupportedCycle
section Pullback
open FibreEvaluation.ReductionMaps JointGeometry.Spectra.Specs
variable [CWStructure X] [Finite (Σ j, Cell X j)] [ConnectedSpace X]
    {a : classes (bare p l) (n+k+l)} (G : Geometric p q k l n a)
    (z : PDSpec.Absolute X n) (h : PDSpec.finiteComplex.{u,u} X n z)
    (hp : Spherical p k) (op : Orientation p k)
    (C : Data (bundle n z h p k hp op) n)

lemma supported_of_class (m : ℕ) (v : Maps (stage (sphere (n+k+l)) m)
      (reducedStage (liftSource p l n) m))
    (hv : G.model.lift.b = cls (D := sphere (n+k+l))
      (E := FilteredPairing.R (liftSource p l n)) m v)
    (c : PDSpec.cycles (X := sk X n) ∅ n)
    (hc : (CollapseOrientation.integral (sk X n) n).e (PDSpec.cls c) =
          supportedClass G z h hp op C m v) :
    EvaluationSpec.supported G z h hp op C c := by
  letI : CompactSpace (sk X n) := Encoding.compactSkeleton X n
  letI : T2Space (sk X n) := inferInstanceAs (T2Space (skeleton X n))
  let f := CollapseComparison.inclusion X n
  let Q := ThomFamilies.reindex (bundle n z h p k hp op) (finiteSkeleton X n) f
  let B := CollapseOrientation.data Q n C.thom C.src.gen C.src.generates
  let b := ((coneChange p f).iterate l).iterate m
  let t := (overSkeleton G m).read b (ident _)
  let R := reduction (family (pull p f) l)
  let g := conjugate G.model.lift.reduction R m t
  refine ⟨inferInstance,finiteSkeleton X n,Q.spherical,Q.orientation,
    ThomFamilies.Change.positiveComparison f op,B,R,m,v,g,rfl,rfl,hv,?_,?_⟩
  · intro y
    exact ⟨t.map y,t.over y,(overSkeleton G m).read_down b (ident _) y,
      conjugate_apply G.model.lift.reduction R m t _⟩
  · apply B.integral.e.injective
    refine (readThom_unframed B l m (FibreStableCone.comp g v)).symm.trans ?_
    refine Eq.trans ?_ hc.symm
    let d := n+k+l
    let e := (((CollapseOrientation.target Q.proj).stable l).frame m).back
    let u := underlying v
    have he : e.comp (underlying (FibreStableCone.comp g v)) = (onSkeleton G m).comp u := rfl
    have heq := congrArg (fun a => push a ((d : ℤ)+m)) he
    rw [CollapseOrientation.compPush e] at heq
    exact congrArg (fun a => (readThom C.thom Q n l m).hom
      (ModuleCat.Hom.hom a ((canonical C).src.generator d m))) heq
end Pullback
section Matrix
open CellPages JointTopology.CellComparison KTheoryFoundations.EquivariantPrismChainsSpec
open scoped Classical TensorProduct
variable [CWStructure X] [Finite (Σ j, Cell X j)] {a : classes (bare p l) (n+k+l)}
  {G : Geometric p q k l n a} {hp : Spherical p k} {hq : Spherical q l}
  {op : Orientation p k} {b : ℤ} (H : Rows G hp hq op b)

lemma sectionClosed {r i : ℤ} (j : ℕ) (hr : r = ↑j) (hi : i = ↑j-b)
    (x : G.S.C.E r i) (hx : Z G.S.C 1 r i x) :
    coD (CCell (emptyPair X)) H.M.constant j (j+1)
      (H.co.coords j (reindexE G.S.C hr hi x)) = 0 := by
  subst r i
  have he : coFirst G.S.C b j x = 0 :=
    (cyclesFirst G.S.C G.S.S _ _ (↑(j+1 : ℕ)) (↑(j+1 : ℕ)-b)
      (by omega) (by omega) x).mp hx
  change coD _ _ _ _ (H.co.coords j x) = 0
  rw [← H.co.differential,he,map_zero]

def diskOutput (d : ℕ) (y : chIndex G.T.couple b d) (t : CellAt X d) :=
  H.M.frame (point d t) (H.sites _ (H.shifts d t (G.model.split b d y t)))

lemma outputExpansion (d : ℕ) (y : chIndex G.T.couple b d) :
    letI := ProductSpec.cellList X d
    H.ch.coords d y = ∑ t, diskOutput H d y t ⊗ₜ[ℤ]
      DeckSpec.diskClass (emptyPair X) d t (H.ω d) := by
  letI := ProductSpec.cellList X d
  let u := G.model.split b d
  have e : ∑ t, u.symm (Pi.single t (u y t)) = y := by
    apply u.injective
    rw [map_sum]
    simp only [AddEquiv.apply_symm_apply]
    funext t
    simp [Finset.sum_apply]
  conv_lhs => rw [← e]
  rw [map_sum]
  exact Finset.sum_congr rfl fun t _ => H.thomValue d t _

def diskInputValue (j : ℕ) (x : coIndex G.S.C b j) (t : CellAt X j) :=
  H.M.frame (point j t) (H.M.atSite (point j t)
    (((sectionDisks G b H.M hp.1 hq.1).diskAction j t).shift
      ((G.model.disks b).product j x t)))

lemma matrixSum {j d : ℕ} (e : j+d=n) (x : coIndex G.S.C b j)
    (y : chIndex G.T.couple b d) (c : PDSpec.cycles (X := sk X n) ∅ n) (s : ℤˣ)
    (h : letI := ProductSpec.cellList X j
         ∀ t, diskOutput H d y t = (s : ℤ) •
           ∑ u, productDegrees H.ω e G.model.d₁ G.model.d₂ c u t • diskInputValue H j x u) :
    H.ch.coords d y = ((s * H.σ j : ℤˣ) : ℤ) •
      EvaluationSpec.contraction G e H.ω H.M.constant (H.co.coords j x) c := by
  letI := ProductSpec.cellList X j
  letI := ProductSpec.cellList X d
  rw [outputExpansion,EvaluationSpec.contraction,Finset.sum_comm,Finset.smul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  let f := (TensorProduct.mk ℤ H.M.constant ((CCell (emptyPair X)).X d)).flip
    (DeckSpec.diskClass (emptyPair X) d t (H.ω d))
  change f (diskOutput H d y t) = _
  rw [h,map_zsmul,map_sum,Finset.smul_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [map_zsmul,H.sectionValue]
  change _ = _ • (_ • f ((H.σ j)⁻¹ • diskInputValue H j x u))
  rw [Units.smul_def,map_zsmul,Units.val_mul,mul_smul,smul_comm (H.σ j : ℤ),
    ← mul_smul (H.σ j : ℤ),← Units.val_mul,mul_inv_cancel,Units.val_one,one_smul]
end Matrix
section AssembleMatrix
open CellPages JointTopology.CellComparison KTheoryFoundations.EquivariantPrismChainsSpec
open scoped Classical TensorProduct
variable [CWStructure X] [Finite (Σ j, Cell X j)] {a : classes (bare p l) (n+k+l)}
  {G : Geometric p q k l n a} {hp : Spherical p k} {hq : Spherical q l}
  {op : Orientation p k} (r i : ℤ) (H : Rows G hp hq op (r-i))

def inputIndex (hr : 0 ≤ r) (x : G.S.C.E r i) : coIndex G.S.C (r-i) r.toNat :=
  reindexE G.S.C (show r = ↑r.toNat by omega) (show i = ↑r.toNat-(r-i) by omega) x

def outputIndex (hs : r ≤ n) :
    (translate G.T.couple n).E r i ≃+ chIndex G.T.couple (r-i) ((n:ℤ)-r).toNat :=
  reindexE G.T.couple (show r-n = -↑((n:ℤ)-r).toNat by omega)
    (show i-n = -↑((n:ℤ)-r).toNat-(r-i) by omega)

variable [ConnectedSpace X] (z : PDSpec.Absolute X n) (h : PDSpec.finiteComplex.{u,u} X n z)
    (C : Data (bundle n z h p k hp op) n)

def projectedFormula (hr : 0 ≤ r) (hs : r ≤ n) (s : ℤˣ) : Prop :=
  let j := r.toNat
  let d := ((n:ℤ)-r).toNat
  let e : j+d=n := by unfold j d; omega
  letI := ProductSpec.cellList X j
  ∀ x, Z G.S.C 1 r i x → ∃ N, ∀ E : Evaluation G r i x, N ≤ E.m →
    ∀ c : PDSpec.cycles (X := sk X n) ∅ n,
      (CollapseOrientation.integral (sk X n) n).e (PDSpec.cls c) =
        supportedClass G z h hp op C ((-i).toNat+E.m) E.collapseMap →
      ∀ t, diskOutput H d (outputIndex (G := G) r i hs
        ((projectOutput G r i).symm E.result)) t = (s : ℤ) •
          ∑ u, productDegrees H.ω e G.model.d₁ G.model.d₂ c u t •
            diskInputValue H j (inputIndex (G := G) r i hr x) u

def rowFormula (w : PDSpec.cycles (X := X) ∅ n) (hr : 0 ≤ r) (hs : r ≤ n) : Prop :=
  let j := r.toNat
  let d := ((n:ℤ)-r).toNat
  let e : j+d=n := by unfold j d; omega
  ∃ s ε : ℤˣ, ∀ x, Z G.S.C 1 r i x →
    let v := H.co.coords j (inputIndex (G := G) r i hr x)
    let y := H.ch.coords d (outputIndex (G := G) r i hs (G.M.g r i x))
    coD (CCell (emptyPair X)) H.M.constant j (j+1) v = 0 ∧
    ∃ c : PDSpec.cycles (X := sk X n) ∅ n, EvaluationSpec.supported G z h hp op C c ∧
      PDSpec.cls (mapCycle (CollapseComparison.inclusion X n) c) = ε • PDSpec.cls w ∧
      y = (s : ℤ) • EvaluationSpec.contraction G e H.ω H.M.constant v c

lemma rowOfProjected (hr : 0 ≤ r) (hs : r ≤ n) (w : PDSpec.cycles (X := X) ∅ n)
    (pd : PDSpec.orientedSpace.{u,u} X n (PDSpec.cls w))
    (ha : Normalized C l a (PDSpec.cls w))
    (s : ℤˣ) (hf : projectedFormula r i H z h C hr hs s) :
    rowFormula r i H z h C w hr hs := by
  obtain ⟨ε,hε⟩ := skeletonCycle G z h hp op C w pd ha
  obtain ⟨u,hu⟩ : ∃ u : ℤˣ, (u : ℤ) = G.model.sign r i := by
    rcases G.model.unitSign r i with e|e
    · exact ⟨1,e.symm⟩
    · exact ⟨-1,e.symm⟩
  refine ⟨u * (s * H.σ r.toNat),ε,?_⟩
  intro x hx
  obtain ⟨N,hN⟩ := hf x hx
  obtain ⟨E,hm,he⟩ := actualLayer G r i x N
  obtain ⟨c,hc,hw,_⟩ := hε _ E.collapseMap E.supported
  refine ⟨sectionClosed H _ (by omega) (by omega) x hx,c,
    supported_of_class G z h hp op C _ E.collapseMap E.supported c hc,hw,?_⟩
  have eq := matrixSum H (show r.toNat + ((n:ℤ)-r).toNat = n by omega)
    (inputIndex (G := G) r i hr x)
    (outputIndex (G := G) r i hs ((projectOutput G r i).symm E.result))
    c s (hN E hm c hc)
  dsimp only
  rw [he,map_zsmul,map_zsmul,eq,Units.val_mul u,hu,mul_smul]
end AssembleMatrix

def diskCalculation : Prop :=
    ∀ {X U V : TopCat.{u}} [CWStructure X] [ConnectedSpace X]
      (n : ℕ) (z : PDSpec.Absolute X n) (h : PDSpec.finiteComplex.{u,u} X n z)
      (p : C(U,X)) (q : C(V,X)) (k l : ℕ) (hp : Spherical p k) (hq : Spherical q l)
      (op : Orientation p k) (_ : Orientation q l),
      let D := bundle n z h p k hp op
      ∀ (C : Data D n), compatible C →
      ∀ (a : Collapse D n l) (w : PDSpec.cycles (X := X) ∅ n),
      (PDSpec.cls w = z ∨ PDSpec.cls w = -z) →
      PDSpec.orientedSpace.{u,u} X n (PDSpec.cls w) → Normalized C l a (PDSpec.cls w) →
      ∀ (G : Geometric p q k l n a) (r i : ℤ) (hr : 0 ≤ r) (hs : r ≤ n),
      letI : Finite (Σ j, Cell X j) := h.1
      ∃ (H : Rows G hp hq op (r-i)) (s : ℤˣ), projectedFormula r i H z h C hr hs s

theorem productEvaluationOfDisks (hd : diskCalculation.{u}) :
    EvaluationSpec.calculation.{u} := by
  intro X U V cw conn n z h p q k l hp hq op oq D C hc a w hw pd ha G r i hr hs
  letI : Finite (Σ j, Cell X j) := h.1
  obtain ⟨H,s,hf⟩ := hd n z h p q k l hp hq op oq C hc a w hw pd ha G r i hr hs
  obtain ⟨t,ε,ht⟩ := rowOfProjected r i H z h C hr hs w pd ha s hf
  refine ⟨H.M,H.C,H.sites,H.ω,H.co,H.ch,t,ε,H.input,H.transport,H.along,
    fun j => congrFun H.coProduct j,?_,?_⟩
  · intro j c y
    rw [H.chShift]
    exact H.thomValue j c y
  · intro x hx
    obtain ⟨hz,c,hc,he,hy⟩ := ht x hx
    refine ⟨hz,c,mapCycle (CollapseComparison.inclusion X n) c,hc,rfl,he,?_⟩
    rw [Units.smul_def]
    exact (sub_eq_zero.mpr hy).symm ▸ AddSubgroup.zero_mem _
section Degrees
open CellPages ProductSpec HomologicalComplex P202Specs.SingularChains
open P202Specs.RelativeSingularChains KTheoryFoundations.EquivariantPrismChainsSpec
variable [CWStructure X] [Finite (Σ j, Cell X j)] {a : classes (bare p l) (n+k+l)}
    (G : Geometric p q k l n a)

def rectangleImage (f : C(sk X n,(ProductSpec.layer X n).space)) :
    ThomFamily.H (sk X n) n ⟶ Rel X n :=
  homologyMap ((ordinaryFunctor ℤ ℤ).map (TopCat.ofHom f) ≫
    projection (ordinaryFunctor ℤ ℤ) (ProductSpec.layer X n)) (n : ℤ)

lemma rectangleImage_eq (f : C(sk X n,(ProductSpec.layer X n).space))
    (hf : Lifted G.model.d₁ G.model.d₂ f) (c : PDSpec.cycles (X := sk X n) ∅ n) :
    (rectangleImage f).hom ((CollapseOrientation.integral (sk X n) n).e (PDSpec.cls c)) =
    imageClass G.model.d₁ G.model.d₂ c := by
  obtain ⟨g,u,hg,hu,he⟩ := productImage _ _ G.model.cellular c
  obtain ⟨v,hv,hπ⟩ := (CollapseOrientation.integral (sk X n) n).chain c
  have eg : f = g := ContinuousMap.ext fun x => Subtype.ext ((hf x).trans (hg x).symm)
  have ev : v = u := by
    apply (ModuleCat.mono_iff_injective ((K (sk X n)).iCycles n)).mp inferInstance
    apply (ordinaryNonnegativeIso ℤ ℤ (sk X n) n).toLinearEquiv.injective
    exact hv.trans hu.symm
  rw [he,eg,← hπ,ev]
  rfl

variable [ConnectedSpace X] (z : PDSpec.Absolute X n) (h : PDSpec.finiteComplex.{u,u} X n z)
    (hp : Spherical p k) (op : Orientation p k)
    (C : Data (bundle n z h p k hp op) n)

lemma transportedDegree (m : ℕ) (v : Maps (stage (sphere (n+k+l)) m)
    (reducedStage (liftSource p l n) m)) (c : PDSpec.cycles (X := sk X n) ∅ n)
    (hc : (CollapseOrientation.integral (sk X n) n).e (PDSpec.cls c) =
          supportedClass G z h hp op C m v)
    (f : C(sk X n,(ProductSpec.layer X n).space)) (hf : Lifted G.model.d₁ G.model.d₂ f)
    (s : Square (pull p (CollapseComparison.inclusion X n)) (pull p G.model.d₂))
    (hs : ThomFamilies.Change.Along G.model.K s)
    (ω : ∀ j, DiskOrientation.{u} j) {j d : ℕ} (e : j+d=n) (u : CellAt X j) (t : CellAt X d) :
    let Q := ThomFamilies.reindex (bundle n z h p k hp op) (finiteSkeleton X n) G.model.d₂
    let r := n+k+l
    let y := (push ((onSkeleton G m).comp (underlying v)) ((r : ℤ)+m)).hom
      ((canonical C).src.generator r m)
    let w := (push (iterMap (iterMap s.map l) m) ((r : ℤ)+m)).hom y
    coords ω ((rectangleImage f).hom ((readThom C.thom Q n l m).hom w)) (rect e u t) =
      productDegrees ω e G.model.d₁ G.model.d₂ c u t := by
  intro Q r y w
  let P := ThomFamilies.reindex (bundle n z h p k hp op) (finiteSkeleton X n)
    (CollapseComparison.inclusion X n)
  obtain ⟨hb,L,h₀,hL,h₁⟩ := hs
  have pos : ThomSuspensionSpec.positive P Q s :=
    ThomFamilies.Change.positiveTransport _ op G.model.K s L hb h₀ hL h₁
  have eq : (readThom C.thom Q n l m).hom w = supportedClass G z h hp op C m v := by
    have hh := readThom_natural C.thom (P := Q) (Q := P) s pos n l m
    rw [hb] at hh
    have hId : ThomFamily.forward (.id (sk X n)) n = 𝟙 _ := by
      unfold ThomFamily.forward
      rw [show TopCat.ofHom (.id (sk X n)) = 𝟙 (sk X n) from rfl,CategoryTheory.Functor.map_id,homologyMap_id]
    erw [hId,Category.comp_id] at hh
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hh) y
  rw [eq,← hc,rectangleImage_eq G f hf]
  rfl
end Degrees

section Detect
open ProductSpec P202Specs.CellularChains P202Specs.RelativeSingularChains CellPages
open KTheoryFoundations.EquivariantPrismChainsSpec
variable [CWStructure X] [Finite (Σ j, Cell X j)]

/-- It suffices to calculate a degree on parametrized relative disks.
Only the generator 1 is needed on each such disk. -/
lemma detectDisk (ω : ∀ j, DiskOrientation.{u} j) (a : Rect X n) (D : Rel X n →+ ℤ)
    (h : ∀ b : Rect X n, ∀ f, Chart b f →
      D ((relativeHomologyFunctor ℤ ℤ (n : ℤ)).map f (ω n 1)) =
        Finsupp.single b (1 : ℤ) a) (x : Rel X n) :
    D x = coords ω x a := by
  obtain ⟨B,hB,eq⟩ := (productDiskCoordinates (X := X) n ω).1
  rw [eq]
  change D x = B x a
  suffices ∀ y, D (B.symm y) = y a by
    simpa only [LinearEquiv.symm_apply_apply] using this (B x)
  intro y
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add y z hy hz => rw [map_add,map_add,hy,hz,Finsupp.add_apply]
  | single b m =>
    obtain ⟨f,hf,he⟩ := hB b
    have hv : D (B.symm (Finsupp.single b (1 : ℤ))) = Finsupp.single b (1 : ℤ) a := by
      rw [← he,LinearEquiv.symm_apply_apply,h b f hf,he]
    rw [show Finsupp.single b m = m • Finsupp.single b (1 : ℤ) by
          rw [Finsupp.smul_single,smul_eq_mul,mul_one],map_zsmul,map_zsmul,hv,Finsupp.smul_apply]
end Detect
section Support
open CellPages
variable [CWStructure X] {a : classes (bare p l) (n+k+l)}
    {G : Geometric p q k l n a} {r i : ℤ} {x : G.S.C.E r i}

lemma newDisk {j : ℤ} (y : X) (hy : y ∈ skeleton X j) (ho : y ∉ skeleton X (j-1)) :
    ∃ c : CellAt X j.toNat, y ∈ openCell X j.toNat c.val := by
  obtain ⟨d,hd,hu⟩ := Set.mem_iUnion₂.mp hy
  have e : d = j.toNat := by
    by_contra h
    exact ho (Set.mem_iUnion₂.mpr ⟨d,by omega,hu⟩)
  subst d
  obtain ⟨c,hc⟩ := Set.mem_iUnion.mp hu
  exact ⟨⟨c,fun h => h.elim⟩,hc⟩

lemma Evaluation.nonzeroDisks (E : Evaluation G r i x)
    (z : (stage (liftSource p l n) ((-i).toNat+E.m)).total)
    (hz : E.output.map (G.model.lift.reduction.e ((-i).toNat+E.m)
      ((stage (liftSource p l n) ((-i).toNat+E.m)).collapse z)) ≠
       (stage (projectedTarget q k n r i) E.m).sec .unit) :
    let y := (stage (liftSource p l n) ((-i).toNat+E.m)).proj z
    ∃ (c : CellAt X r.toNat) (t : CellAt X ((n:ℤ)-r).toNat),
      G.model.d₂ y ∈ openCell X r.toNat c.val ∧
      G.model.d₁ y ∈ openCell X ((n:ℤ)-r).toNat t.val := by
  let D := rebase (CollapseComparison.inclusion X n) (domain p l ((-i).toNat+E.m))
  let w := changedInput (CollapseComparison.inclusion X n)
    (source p l unitParam) ((-i).toNat+E.m) z
  have ho : w ∉ old D G.model.d₁ G.model.d₂ n r := by
    intro hw
    apply hz
    exact (E.value z).trans ((congrArg ((G.model.out r i).reduction E.m)
      (E.rectangle.1 w hw)).trans ((G.model.out r i).based E.m))
  have hc : w ∈ CollapseComparison.rectangle D G.model.d₁ G.model.d₂ n r ∪ old D G.model.d₁ G.model.d₂ n r := by
    rw [rectangleCover _ _ _ _ _ G.model.cellular]
    exact Set.mem_univ _
  have h := hc.resolve_right ho
  obtain ⟨c,hc⟩ := newDisk _ h.2 (fun e => ho (.inr e))
  obtain ⟨t,ht⟩ := newDisk _ h.1 (fun e => ho (.inl e))
  exact ⟨c,t,hc,ht⟩
end Support
section Missing
open CellPages JointTopology.CellComparison
open scoped Classical
variable [CWStructure X] [Finite (Σ j, Cell X j)] [ConnectedSpace X]
  {a : classes (bare p l) (n+k+l)} {G : Geometric p q k l n a}
  {hp : Spherical p k} {hq : Spherical q l} {op : Orientation p k}
  (r i : ℤ) (H : Rows G hp hq op (r-i))
  (z : PDSpec.Absolute X n) (h : PDSpec.finiteComplex.{u,u} X n z)
  (C : Data (bundle n z h p k hp op) n)

lemma rowOfEmpty (hr : 0 ≤ r) (hs : r ≤ n) (w : PDSpec.cycles (X := X) ∅ n)
    (pd : PDSpec.orientedSpace.{u,u} X n (PDSpec.cls w))
    (ha : Normalized C l a (PDSpec.cls w))
    (hempty : IsEmpty (CellAt X r.toNat) ∨ IsEmpty (CellAt X ((n:ℤ)-r).toNat)) :
    rowFormula r i H z h C w hr hs := by
  obtain ⟨ε,hε⟩ := skeletonCycle G z h hp op C w pd ha
  obtain ⟨⟨m,v⟩,hv⟩ := Quot.exists_rep G.model.lift.b
  obtain ⟨c,hc,hw,_⟩ := hε m v hv.symm
  refine ⟨1,ε,?_⟩
  intro x hx
  refine ⟨sectionClosed H _ (by omega) (by omega) x hx,c,
    supported_of_class G z h hp op C m v hv.symm c hc,hw,?_⟩
  dsimp only
  rcases hempty with h₁|h₂
  · have hz : x = 0 := by
      apply (reindexE G.S.C (show r = ↑r.toNat by omega)
        (show i = ↑r.toNat-(r-i) by omega)).injective
      apply ((G.model.disks (r-i)).product r.toNat).injective
      exact Subsingleton.elim _ _
    rw [hz,map_zero,map_zero,map_zero,EvaluationSpec.contraction,Finset.sum_of_isEmpty,smul_zero]
  · rw [outputExpansion,Finset.sum_of_isEmpty,EvaluationSpec.contraction]
    simp only [Finset.sum_of_isEmpty,Finset.sum_const_zero,smul_zero]
end Missing

namespace SphereAction
open CellPages DiskModel StableAction CubeDegree FibreStableCone SectionDegree
open JointGeometry.Spectra.Specs JointGeometry.StableHurewicz.Absolute.Specs
open P202Specs.SingularChains P202Specs.RelativeSingularChains HomologicalComplex
open P202.Homology.CellularDegrees.ConnectingBridge
open scoped Classical
open P202.Homology.CellularDegrees.PositiveComparison

abbrev S := atPt zeroSphere.{u}
abbrev tip : S.{u}.total := Sum.inl PUnit.unit

def spread (hn : 0 < n) : BasedMap (cubeSphere.{u} n) (pointed (sphere n)) :=
  ⟨⟨fun y => (smashFamily S hn).act (y,tip),
    (smashFamily S hn).act.continuous.comp (continuous_id.prodMk continuous_const)⟩,
    (smashFamily S hn).left tip⟩

lemma spread_proj (hn : 0 < n) (x : Box.{u} n) :
    spread hn (proj n x) = (smash S n).pair (x,tip) :=
  smashFamily_proj S hn x tip

lemma spread_inverse (hn : 0 < n) :
    ∃ r : BasedMap (pointed (sphere.{u} n)) (cubeSphere n),
      (∀ y, r (spread hn y) = y) ∧ ∀ z, spread hn (r z) = z := by
  let b := (cubeSphere.{u} n).point
  let f : C(Box.{u} n × S.{u}.total,cubeSphere.{u} n) :=
    ⟨fun p => if p.2 = tip then proj n p.1 else b, by
      haveI : DiscreteTopology S.{u}.total := inferInstanceAs
        (DiscreteTopology ((PUnit : Type u) ⊕ (PUnit : Type u)))
      apply Continuous.if _ ((proj n).continuous.comp continuous_fst) continuous_const
      have h : IsClopen {x : Box.{u} n × S.{u}.total | x.2 = tip} :=
        (isClopen_discrete ({tip} : Set S.{u}.total)).preimage continuous_snd
      rw [isClopen_iff_frontier_eq_empty.mp h]
      simp⟩
  obtain ⟨v,hv,he⟩ := (smash S n).extend b f (by
    intro x hx z
    change (if z = tip then proj n x else b) = b
    split
    · exact proj_wall hn hx
    · rfl) (fun _ => ite_eq_right (by exact Sum.inr_ne_inl))
  let r : BasedMap (pointed (sphere.{u} n)) (cubeSphere n) := ⟨v,hv⟩
  have hr (y) : r (spread hn y) = y := by
    obtain ⟨x,rfl⟩ := proj_onto n y
    rw [spread_proj]
    exact (he x tip).trans (ite_eq_left rfl)
  refine ⟨r,hr,?_⟩
  intro z
  have h : spread hn (r (base (sphere n))) = base (sphere n) :=
    (congrArg (spread hn) hv).trans (spread hn).point_eq
  rcases (smash S n).cover z with rfl|⟨x,(⟨⟩|⟨⟩),rfl⟩
  · exact h
  · rw [← spread_proj hn,hr]
  · erw [(smash S n).right]
    exact h

lemma scalar_top (n : ℕ) (f : BasedMap (cubeSphere.{u} (n+1)) (cubeSphere (n+1))) (d : ℤ)
    (hf : ∀ x, (push f ((n+1 : ℕ) : ℤ)).hom x = d • x) (y) :
    (topH (n+1)).map (TopCat.ofHom f.hom) y = d • y := by
  let A := cubeSphere.{u} (n+1)
  let B : Pair.{u} := ⟨A.space,{A.point}⟩
  haveI : Nonempty B.sub := ⟨⟨A.point,rfl⟩⟩
  haveI : Subsingleton B.sub := ⟨fun a b => Subtype.ext
    ((show a.val = A.point from a.property).trans (show b.val = A.point from b.property).symm)⟩
  let e := singletonSubspaceProjectionIso ℤ ℤ B (n+1) (by omega)
  let g : B ⟶ B := ⟨TopCat.ofHom f.hom,by rintro _ rfl; exact f.point_eq⟩
  have nat : e.hom ≫ push f ((n+1 : ℕ) : ℤ) = (ordinaryH (n+1)).map g.map ≫ e.hom := by
    have h := congrArg (fun k => homologyMap k ((n+1 : ℕ) : ℤ))
      (projection_map (ordinaryFunctor ℤ ℤ) g)
    simp only [homologyMap_comp] at h
    exact h
  have act (x) : (ordinaryH (n+1)).map g.map x = d • x := by
    apply e.toLinearEquiv.injective
    rw [map_zsmul]
    exact (ConcreteCategory.congr_hom nat x).symm.trans (hf _)
  have := reducedToOrdinary_homology_isIso ℤ ℤ A.space n
  let i := asIso (homologyMap (reducedToOrdinary ℤ ℤ A.space) ((n+1 : ℕ) : ℤ))
  apply i.toLinearEquiv.injective
  have h := congrArg (fun k => homologyMap k ((n+1 : ℕ) : ℤ))
    (reducedToOrdinary_natural ℤ ℤ g.map)
  simp only [homologyMap_comp] at h
  rw [map_zsmul]
  exact (ConcreteCategory.congr_hom h y).trans (act _)

lemma idPush (U : BasedSpace.{u}) (i : ℤ) : push (BasedMap.id U) i = 𝟙 _ := by
  have h : TOP05.OrdinarySpec.push (BasedMap.id U) = 𝟙 _ :=
    (relativeFunctor TOP05.OrdinarySpec.sing).map_id ⟨U.space,{U.point}⟩
  unfold push
  rw [h,homologyMap_id]

lemma cubeConjugate (hn : 0 < n) (f : Maps (sphere.{u} n) (sphere n))
    (d : ℤ) (hf : ∀ x, (push (underlying f) n).hom x = d • x) :
    ∃ g : self.{u} n, (∀ y, spread hn (g y) = f.map (spread hn y)) ∧
      ∀ x, (push g n).hom x = d • x := by
  obtain ⟨r,hr,hs⟩ := spread_inverse.{u} hn
  let e := spread.{u} hn
  let g := r.comp ((underlying f).comp e)
  refine ⟨g,fun y => hs (f.map (e y)),?_⟩
  have he : push e n ≫ push r n = 𝟙 _ := by
    rw [← CollapseOrientation.compPush,show r.comp e = BasedMap.id _ from BasedMap.ext hr,idPush]
  have he' : push g n = push e n ≫ push (underlying f) n ≫ push r n := by
    unfold g
    rw [CollapseOrientation.compPush,CollapseOrientation.compPush,Category.assoc]
  intro x
  rw [he']
  change (push r n).hom ((push (underlying f) n).hom ((push e n).hom x)) = _
  rw [hf,map_zsmul]
  exact congrArg (d • ·) (ConcreteCategory.congr_hom he x)

lemma scalar (O : Operations.{u}) (hn : 2 ≤ n) (f : Maps (sphere.{u} n) (sphere n))
    (d : ℤ) (hf : ∀ x, (push (underlying f) n).hom x = d • x) :
    classOf O f = d • classOf O (ident (sphere n)) := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m+2 := ⟨n-2,by omega⟩
  obtain ⟨g,hg,h⟩ := cubeConjugate (by omega) f d hf
  have eq : f = endMap S (show 0 < m+2 by omega) g := by
    apply extMap
    intro z
    rcases (smash S (m+2)).cover z with rfl|⟨x,(⟨⟩|⟨⟩),rfl⟩
    · exact (f.based _).trans ((endMap S _ g).based _).symm
    · refine Eq.trans ?_ ((smashFamily S (show 0 < m+2 by omega)).run_pair
        (onCube g (by omega)) x tip).symm
      exact (congrArg f.map (spread_proj (by omega) x).symm).trans (hg (proj _ x)).symm
    · erw [(smash S (m+2)).right]
      exact (f.based _).trans ((endMap S _ g).based _).symm
  rw [eq]
  exact smash_scalar O S m g d (scalar_top (m+1) g d h)

variable (O : Operations.{u}) (L : Cancellation O) {A B T : Sectioned pt.{u}}

lemma post_zero (v : Maps A B) (f : Maps T A) :
    post O T v (classOf O f) = classOf O (comp v f) :=
  (post_cls O v (F := T) 0 f).trans (by rw [O.start]; rfl)

def cancelStage (A B : Sectioned pt.{u}) :
    ∀ m, ab O (stage A m) (stage B m) ≃+ ab O A B
  | 0 => AddEquiv.refl _
  | m+1 =>
    let e : ab O (stage A (m+1)) (stage B (m+1)) ≃+ ab O (stage A m) (stage B m) :=
      L.drop (stage A m) (stage B m) ∅
    e.trans (cancelStage A B m)

lemma cancelStage_rep (m k : ℕ) (f : Maps (stage (stage A m) k) (stage (stage B m) k)) :
    cancelStage O L A B m (cls (D := stage A m) (E := stage B m) k f) =
      cls (D := A) (E := B) (m+k) (renameMap (stages A m k) (stages B m k) f) := by
  induction m generalizing k with
  | zero =>
    have aux (j : ℕ) (h : k = j) :
        cls (D := A) (E := B) k f = cls (D := A) (E := B) j
          (renameMap (congrArg (stage A) h) (congrArg (stage B) h) f) := by
      subst j; rfl
    exact aux _ (Nat.zero_add _).symm
  | succ m ih =>
    rw [cancelStage,AddEquiv.trans_apply]
    change cancelStage O L A B m (L.drop (stage A m) (stage B m) ∅
      (cls (D := (stage A m).suspend) (E := (stage B m).suspend) k f)) = _
    rw [L.formula,ih]
    have aux {C D E F H J : Sectioned pt.{u}} (a : C = D) (b : E = F)
        (c : D = H) (d : F = J) (x : Maps C E) :
        renameMap c d (renameMap a b x) = renameMap (a.trans c) (b.trans d) x := by
      cases a; cases b; rfl
    rw [aux]
    have tr (i j : ℕ) (h : i = j) {C D : Sectioned pt.{u}} (a : C = stage A i)
        (b : D = stage B i) (x : Maps C D) :
        cls (D := A) (E := B) i (renameMap a b x) =
          cls (D := A) (E := B) j (renameMap (a.trans (congrArg (stage A) h))
            (b.trans (congrArg (stage B) h)) x) := by subst j; rfl
    exact tr (m+(k+1)) (m+1+k) (by omega) _ _ f

lemma cancelStage_zero (m : ℕ) (f : Maps (stage A m) (stage B m)) :
    cancelStage O L A B m (classOf O f) = cls (D := A) (E := B) m f :=
  cancelStage_rep O L (A := A) (B := B) m 0 f

lemma compare (hn : 2 ≤ n) (f g : Maps (sphere.{u} n) T) (d : ℤ)
    (hf : ∀ x, (push (underlying f) n).hom x = d • (push (underlying g) n).hom x)
    (e : Maps T (sphere n)) (he : Track (comp e g) (ident _))
    (hg : Track (comp g e) (ident _)) :
    classOf O f = d • classOf O g := by
  have h : push (underlying g) n ≫ push (underlying e) n = 𝟙 _ :=
    (CollapseOrientation.compPush (underlying e) (underlying g) n).symm.trans
      ((CollapseOrientation.trackPush he n).trans (idPush _ n))
  have h' : classOf O (comp e f) = d • classOf O (ident (sphere n)) := by
    apply scalar O hn
    intro x
    change (push ((underlying e).comp (underlying f)) n).hom x = _
    rw [CollapseOrientation.compPush]
    change (push (underlying e) n).hom ((push (underlying f) n).hom x) = _
    rw [hf,map_zsmul]
    exact congrArg (d • ·) (ConcreteCategory.congr_hom h x)
  let w : ab O (sphere n) (sphere n) →+ ab O (sphere n) T := post O _ g
  have a := congrArg w h'
  rw [map_zsmul] at a
  unfold w at a
  erw [post_zero,post_zero] at a
  have eq : classOf O (comp g (comp e f)) = classOf O f :=
    Quot.sound (Move.track (n := 0) (FibreSectionModel.Layer.trComp hg (ident _) f))
  exact eq.symm.trans a

lemma compareSource (hn : 2 ≤ n) (h : A = sphere n)
    (f g : Maps A T) (d : ℤ)
    (hf : ∀ x, (push (underlying f) n).hom x = d • (push (underlying g) n).hom x)
    (e : Maps T A) (he : Track (comp e g) (ident _))
    (hg : Track (comp g e) (ident _)) :
    classOf O f = d • classOf O g := by
  subst A
  exact compare O hn f g d hf e he hg

include L in
/-- Evaluate after an input disk of degree d at the actual common height m.
The image of one spanning class suffices. No condition is imposed on the
homology of the final coefficient target. -/
lemma evaluateDegree {m : ℕ} (hn : 2 ≤ n + m)
    (f g : Maps (stage (sphere.{u} n) m) T)
    (v : Maps T (stage B m)) (d : ℤ)
    (z : R (pointed (stage (sphere.{u} n) m)) ((n : ℤ)+m)) (hz : CollapseOrientation.spans z)
    (hf : (push (underlying f) ((n : ℤ)+m)).hom z =
      d • (push (underlying g) ((n : ℤ)+m)).hom z)
    (e : Maps T (stage (sphere n) m)) (he : Track (comp e g) (ident _))
    (hg : Track (comp g e) (ident _)) :
    (show ab O (sphere n) B from cls (D := sphere n) (E := B) m (comp v f)) =
      d • (show ab O (sphere n) B from cls (D := sphere n) (E := B) m (comp v g)) := by
  have h : ∀ x, (push (underlying f) ((n+m : ℕ) : ℤ)).hom x =
      d • (push (underlying g) ((n+m : ℕ) : ℤ)).hom x := by
    rw [Nat.cast_add]
    intro x
    obtain ⟨a,rfl⟩ := hz x
    rw [map_zsmul,map_zsmul,hf,smul_comm]
  have eq := compareSource O hn (stages S n m) f g d h e he hg
  let a : ab O (stage (sphere n) m) T →+ ab O (stage (sphere n) m) (stage B m) :=
    post O _ v
  have b := congrArg a eq
  rw [map_zsmul] at b
  unfold a at b
  erw [post_zero,post_zero] at b
  have w := congrArg (cancelStage O L (sphere n) B m) b
  rw [map_zsmul,cancelStage_zero,cancelStage_zero] at w
  exact w
end SphereAction

section CommonLift
open FibreEvaluation.ReductionMaps FibreStableCone
variable [CWStructure X] [Finite (Σ j, Cell X j)] {a : classes (bare p l) (n+k+l)}
    (G : Geometric p q k l n a)

local instance : CompactSpace (sk X n) := Encoding.compactSkeleton X n
local instance : T2Space (sk X n) := inferInstanceAs (T2Space (skeleton X n))

abbrev pulledInput (p : C(U,X)) (l n : ℕ) :=
  family (pull p (CollapseComparison.inclusion X n)) l

def removeParameter (m : ℕ) : Maps (stage (liftSource p l n) m)
    (stage (pulledInput p l n) m) :=
  (overSkeleton G m).read (((coneChange p (CollapseComparison.inclusion X n)).iterate l).iterate m)
    (ident _)

lemma removeParameter_raise (m : ℕ) :
    Raises (removeParameter G m) (removeParameter G (m+1)) := by
  intro t z
  let b := ((coneChange p (CollapseComparison.inclusion X n)).iterate l).iterate m
  apply b.suspend.inject
  · exact ((removeParameter G (m+1)).over _).trans ((removeParameter G m).over z).symm
  · refine ((overSkeleton G (m+1)).read_down b.suspend (ident _) _).trans ?_
    have h : b.down ((removeParameter G m).map z) = (overSkeleton G m).val z :=
      (overSkeleton G m).read_down b (ident _) z
    refine Eq.trans ?_ (congrArg (fun y => (stage (family p l) m).latitude (t,y)) h).symm
    exact G.O.step (G.O.liftMap G.model.lift.removeUnit l) m t
      (((rebaseChange (CollapseComparison.inclusion X n)
        (source p l CellPages.unitParam)).forget.iterate m).val z)

def forgetParameter (m : ℕ) : Maps (reducedStage (liftSource p l n) m)
    (reducedStage (pulledInput p l n) m) :=
  conjugate G.model.lift.reduction (reduction _) m (removeParameter G m)

lemma forgetParameter_lift (m : ℕ) :
    G.O.liftMap (forgetParameter G 0) m = forgetParameter G m := by
  induction m with
  | zero => exact G.O.start _
  | succ m ih =>
    apply extLat (D := reducedStage (liftSource p l n) m)
    intro t z
    refine (G.O.step (forgetParameter G 0) m t z).trans ?_
    rw [ih]
    exact (conjugate_raise G.model.lift.reduction (reduction _) m
      (removeParameter_raise G m) t z).symm

variable [ConnectedSpace X] (z : PDSpec.Absolute X n) (h : PDSpec.finiteComplex.{u,u} X n z)
    (hp : Spherical p k) (op : Orientation p k)
    (C : Data (bundle n z h p k hp op) n)

def liftBundle := ThomFamilies.reindex (bundle n z h p k hp op)
  (finiteSkeleton X n) (CollapseComparison.inclusion X n)

def liftData := CollapseOrientation.data (liftBundle z h hp op) n C.thom C.src.gen C.src.generates

lemma lift_image_eq (m : ℕ) (v : Maps (stage (sphere (n+k+l)) m)
    (reducedStage (liftSource p l n) m)) :
    (liftData z h hp op C).integral.e (image (liftData z h hp op C) l m
      (comp (forgetParameter G m) v)) = supportedClass G z h hp op C m v := by
  let Q := liftBundle z h hp op
  let B := liftData z h hp op C
  let g := forgetParameter G m
  refine (readThom_unframed B l m (comp g v)).symm.trans ?_
  let d := n+k+l
  let e := (((CollapseOrientation.target Q.proj).stable l).frame m).back
  have he : e.comp (underlying (comp g v)) = (onSkeleton G m).comp (underlying v) := rfl
  have heq := congrArg (fun a => push a ((d : ℤ)+m)) he
  rw [CollapseOrientation.compPush e] at heq
  exact congrArg (fun a => (readThom C.thom Q n l m).hom
    (ModuleCat.Hom.hom a ((canonical C).src.generator d m))) heq

lemma supportedClass_eq (m j : ℕ)
    (v : Maps (stage (sphere (n+k+l)) m) (reducedStage (liftSource p l n) m))
    (w : Maps (stage (sphere (n+k+l)) j) (reducedStage (liftSource p l n) j))
    (hv : G.model.lift.b = cls (D := sphere (n+k+l))
      (E := FilteredPairing.R (liftSource p l n)) m v)
    (hw : G.model.lift.b = cls (D := sphere (n+k+l))
      (E := FilteredPairing.R (liftSource p l n)) j w) :
    supportedClass G z h hp op C m v = supportedClass G z h hp op C j w := by
  rw [← lift_image_eq,← lift_image_eq]
  apply congrArg (liftData z h hp op C).integral.e
  apply CollapseOrientation.wellDefined (liftBundle z h hp op) n C.thom C.src.gen C.src.generates
  have e := congrArg (post G.O (sphere (n+k+l)) (forgetParameter G 0)) (hv.symm.trans hw)
  erw [post_cls,post_cls,forgetParameter_lift,forgetParameter_lift] at e
  exact e
end CommonLift

namespace Entries
open CellPages JointTopology.CellComparison KTheoryFoundations.EquivariantPrismChainsSpec
open scoped Classical
variable [CWStructure X] [Finite (Σ j, Cell X j)] {a : classes (bare p l) (n+k+l)}
  (G : Geometric p q k l n a) {hp : Spherical p k} {hq : Spherical q l}
  {op : Orientation p k} (r i : ℤ)

def column (hr : 0 ≤ r) :=
  (reindexE G.S.C (show r = ↑r.toNat by omega) (show i = ↑r.toNat-(r-i) by omega)).trans
    ((G.model.disks (r-i)).product r.toNat)

variable {G} (H : Rows G hp hq op (r-i))

def component (hs : r ≤ n) (t : CellAt X ((n:ℤ)-r).toNat) :
    (translate G.T.couple n).E r i →+ H.M.constant where
  toFun y := diskOutput H _ (outputIndex (G := G) r i hs y) t
  map_zero' := by simp only [diskOutput,map_zero,Pi.zero_apply]
  map_add' := by intros; simp only [diskOutput,map_add,Pi.add_apply]

variable [ConnectedSpace X] (z : PDSpec.Absolute X n) (h : PDSpec.finiteComplex.{u,u} X n z)
    (C : Data (bundle n z h p k hp op) n)

def formula (hr : 0 ≤ r) (hs : r ≤ n) (s : ℤˣ) : Prop :=
  let j := r.toNat
  let d := ((n:ℤ)-r).toNat
  let e : j+d=n := by unfold j d; omega
  ∀ u t v,
    let x := (column G r i hr).symm (Pi.single u v)
    ∃ E : Evaluation G r i x, G.M.g r i x = G.model.sign r i •
      (projectOutput G r i).symm E.result ∧
      ∀ c : PDSpec.cycles (X := sk X n) ∅ n,
        (CollapseOrientation.integral (sk X n) n).e (PDSpec.cls c) =
          supportedClass G z h hp op C ((-i).toNat+E.m) E.collapseMap →
        component r i H hs t ((projectOutput G r i).symm E.result) =
          (s : ℤ) • productDegrees H.ω e G.model.d₁ G.model.d₂ c u t •
            diskInputValue H j (inputIndex (G := G) r i hr x) u

lemma assemble (hr : 0 ≤ r) (hs : r ≤ n) (w : PDSpec.cycles (X := X) ∅ n)
    (pd : PDSpec.orientedSpace.{u,u} X n (PDSpec.cls w))
    (ha : Normalized C l a (PDSpec.cls w))
    (s : ℤˣ) (hf : formula r i H z h C hr hs s) :
    rowFormula r i H z h C w hr hs := by
  obtain ⟨ε,hε⟩ := skeletonCycle G z h hp op C w pd ha
  obtain ⟨⟨m,f⟩,hf'⟩ := Quot.exists_rep G.model.lift.b
  obtain ⟨c,hc,hw,_⟩ := hε m f hf'.symm
  obtain ⟨a',ha'⟩ : ∃ a' : ℤˣ, (a' : ℤ) = G.model.sign r i := by
    rcases G.model.unitSign r i with e|e
    · exact ⟨1,e.symm⟩
    · exact ⟨-1,e.symm⟩
  refine ⟨a' * s * H.σ r.toNat,ε,?_⟩
  intro x hx
  refine ⟨sectionClosed H _ (by omega) (by omega) x hx,c,
    supported_of_class G z h hp op C m f hf'.symm c hc,hw,?_⟩
  letI := ProductSpec.cellList X r.toNat
  apply matrixSum H _ _ _ c (a' * s)
  intro t
  let A := column G r i hr
  let single := fun u => A.symm (Pi.single u (A x u))
  have ex : ∑ u, single u = x := by
    apply A.injective
    rw [map_sum]
    simp only [single, AddEquiv.apply_symm_apply]
    funext u
    simp [Finset.sum_apply]
  change component r i H hs t (G.M.g r i x) = _
  conv_lhs => rw [← ex]
  rw [map_sum,map_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  obtain ⟨E,he,hy⟩ := hf u t (A x u)
  have eq := hc.trans (supportedClass_eq G z h hp op C m _ f _ hf'.symm E.supported)
  have hu : (G.model.disks (r-i)).product r.toNat
      (inputIndex (G := G) r i hr (single u)) u =
      (G.model.disks (r-i)).product r.toNat (inputIndex (G := G) r i hr x) u := by
    change A (A.symm _) u = A x u
    rw [AddEquiv.apply_symm_apply,Pi.single_eq_same]
  change component r i H hs t (G.M.g r i (single u)) = _
  rw [show G.M.g r i (single u) = _ from he,map_zsmul,hy c eq,Units.val_mul,ha',mul_smul]
  unfold diskInputValue
  rw [hu]
end Entries

namespace Entries
open CellPages FibreStableCone SectionDegree JointTopology.CellComparison
open JointGeometry.Spectra.Specs
open scoped Classical
variable [CWStructure X] [Finite (Σ j, Cell X j)] {a : classes (bare p l) (n+k+l)}
  {G : Geometric p q k l n a} {hp : Spherical p k} {hq : Spherical q l}
  {op : Orientation p k} {r i : ℤ} (H : Rows G hp hq op (r-i))
  (hs : r ≤ n) {B T : Sectioned pt.{u}}

def outputCells (G : Geometric p q k l n a) (r i : ℤ) (hs : r ≤ n) :=
  (outputIndex (G := G) r i hs).trans (G.model.split (r-i) ((n:ℤ)-r).toNat)

def projection (G : Geometric p q k l n a) (r i : ℤ)
    (pr : Maps (projectedTarget q k n r i) B) :
    (translate G.T.couple n).E r i →+ ab G.O (sphere (n+k+l+(-i).toNat)) B :=
  let P : ab G.O (sphere (n+k+l+(-i).toNat)) (projectedTarget q k n r i) →+
      ab G.O (sphere (n+k+l+(-i).toNat)) B := post G.O _ pr
  P.comp (projectOutput G r i).toAddMonoidHom

lemma readProjection (t : CellAt X ((n:ℤ)-r).toNat)
    (pr : Maps (projectedTarget q k n r i) B)
    (read : ab G.O (sphere (n+k+l+(-i).toNat)) B →+ H.M.constant)
    (off : ∀ u, u ≠ t → ∀ v, projection G r i pr
      ((outputCells G r i hs).symm (Pi.single u v)) = 0)
    (onDisk : ∀ v, read (projection G r i pr
      ((outputCells G r i hs).symm (Pi.single t v))) =
        H.M.frame (point _ t) (H.sites _ (H.shifts _ t v)))
    (y : (translate G.T.couple n).E r i) :
    read (projection G r i pr y) = component r i H hs t y := by
  letI := ProductSpec.cellList X ((n:ℤ)-r).toNat
  let A := outputCells G r i hs
  have ex : ∑ u, A.symm (Pi.single u (A y u)) = y := by
    apply A.injective
    rw [map_sum]
    simp only [AddEquiv.apply_symm_apply]
    funext u
    simp [Finset.sum_apply]
  conv_lhs => rw [← ex]
  rw [map_sum,Finset.sum_eq_single t]
  · exact onDisk (A y t)
  · exact fun u _ hu => off u hu _
  · simp

lemma degreeProjection {x : G.S.C.E r i} (E : Evaluation G r i x)
    (pr : Maps (projectedTarget q k n r i) B)
    (hn : 2 ≤ n+k+l+(-i).toNat + E.m)
    (f g : Maps (stage (sphere (n+k+l+(-i).toNat)) E.m) T)
    (v : Maps T (stage B E.m))
    (factor : Track (comp (G.O.liftMap pr E.m)
      (renameMap (liftSphere (n+k+l) (-i).toNat E.m) rfl (comp E.output E.collapseMap)))
      (comp v f))
    (d : ℤ) (src : Source.{u})
    (hf : let N := n+k+l+(-i).toNat
          (push (underlying f) ((N:ℤ)+E.m)).hom (src.generator N E.m) =
            d • (push (underlying g) ((N:ℤ)+E.m)).hom (src.generator N E.m))
    (e : Maps T (stage (sphere (n+k+l+(-i).toNat)) E.m))
    (he : Track (comp e g) (ident _)) (hg : Track (comp g e) (ident _)) :
    projection G r i pr ((projectOutput G r i).symm E.result) =
      d • (show ab G.O (sphere (n+k+l+(-i).toNat)) B from
        cls (D := sphere (n+k+l+(-i).toNat)) (E := B) E.m (comp v g)) := by
  change post G.O _ pr (projectOutput G r i _) = _
  rw [AddEquiv.apply_symm_apply,Evaluation.result,post_cls]
  exact (Quot.sound (Move.track (n := E.m) factor)).trans
    (SphereAction.evaluateDegree G.O G.L hn f g v d _
      (CollapseOrientation.generator_spans CollapseOrientation.frameIso src _ _) hf e he hg)
end Entries

namespace Entries
open CellPages BareFace FilteredPairing.Transport FibreCone
variable [CWStructure X] {a : classes (bare p l) (n+k+l)}
  {G : Geometric p q k l n a} {b : ℤ} {j : ℕ}

lemma encodedInput {x : coIndex G.S.C b j} (E : Evaluation G j (j-b) x) :
    let m := E.m
    let D := source p l unitParam
    let A := localObj D (stepIncl j)
    let c := (-((j:ℤ)-b)).toNat+m
    let d := ((j:ℤ)-b).toNat+m
    ∃ g : Maps (stage A c) (codomain q k d),
      (∀ w z, ∃ y : (restrict (stage D c) (skeleton X (j:ℤ))).total,
        y.val = atWord D c w z.val ∧
        g.map (atWord A c w (piece D (stepIncl j) z)) = (E.sectionMap.map y).val) ∧
      (∀ w t z, g.map (atWord A c w (edge D (stepIncl j) (t,z))) =
        (codomain q k d).sec (D.proj z.val)) ∧
      rawEquiv (G.model.disks b) j x =
        cls (D := stage A (-((j:ℤ)-b)).toNat) (E := codomain q k ((j:ℤ)-b).toNat) m
          (renameMap (flatten A _ _).symm (flatten (bare q k) _ _).symm g) := by
  obtain ⟨g,hg,he,h⟩ := E.represents
  refine ⟨g,hg,he,?_⟩
  apply (G.model.disks b |>.changeTarget j).symm.injective
  unfold BareFace.rawEquiv
  erw [AddEquiv.trans_apply,AddEquiv.symm_apply_apply,G.model.row,
    (G.model.disks b).changeTarget_inv]
  exact h

open DiskCoordinates FibreStableCone
lemma strictReading {x : coIndex G.S.C b j} (E : Evaluation G j (j-b) x)
    {M : CellPages.Coordinates (mapsAt G.O p q k l b)} (hp : Fibration p) (hq : Fibration q) :
    let m := E.m
    let D := source p l unitParam
    let A := localObj D (stepIncl j)
    let c := (-((j:ℤ)-b)).toNat+m
    let d := ((j:ℤ)-b).toNat+m
    let S := sectionDisks G b M hp hq
    ∃ g : Maps (stage A c) (codomain q k d),
      (∀ w z, ∃ y : (restrict (stage D c) (skeleton X (j:ℤ))).total,
        y.val = atWord D c w z.val ∧
        g.map (atWord A c w (piece D (stepIncl j) z)) = (E.sectionMap.map y).val) ∧
      (∀ w t z, g.map (atWord A c w (edge D (stepIncl j) (t,z))) =
        (codomain q k d).sec (D.proj z.val)) ∧
      ∀ u : CellAt X j,
        let f := renameMap (flatten A _ m).symm (flatten (bare q k) _ m).symm g
        let R := S.diskAction j u
        let y := point j u
        let a := (((localChart j D u).iterate (neg j b)).iterate m).read
          ((((coneChange q (chart j u)).iterate k).iterate (pos j b)).iterate m) f
        let t := G.O.liftMap (G.O.liftMap (G.O.liftMap R.d k) (pos j b)) m
        let w := G.O.liftMap (G.O.liftMap (S.data.relativeSource j u) (neg j b)) m
        let v := G.O.liftMap (G.O.liftMap R.rel (neg j b)) m
        R.trivialize ((G.model.disks b).product j x u) =
          cls (D := stage (DiskCoordinates.domain p y j l) (neg j b))
            (E := stage (rangeObj q y j k) (pos j b)) m (comp t (comp (comp a w) v)) := by
  intro m D A c d S
  obtain ⟨g,hg,he,h⟩ := encodedInput E
  refine ⟨g,hg,he,?_⟩
  intro u f R y a t w v
  have eq := BareFace.reading_cls S j u m f
  change rawEquiv S.data j x = cls (D := rowSource p l b j)
    (E := stage (bare q k) (pos j b)) m f at h
  rw [← h] at eq
  unfold reading at eq
  rw [rawEquiv_apply] at eq
  exact eq
end Entries
def entryCalculation : Prop :=
    ∀ {X U V : TopCat.{u}} [CWStructure X] [ConnectedSpace X]
      (n : ℕ) (z : PDSpec.Absolute X n) (h : PDSpec.finiteComplex.{u,u} X n z)
      (p : C(U,X)) (q : C(V,X)) (k l : ℕ) (hp : Spherical p k) (hq : Spherical q l)
      (op : Orientation p k) (_ : Orientation q l),
      let D := bundle n z h p k hp op
      ∀ (C : Data D n), compatible C →
      ∀ (a : Collapse D n l) (w : PDSpec.cycles (X := X) ∅ n),
      (PDSpec.cls w = z ∨ PDSpec.cls w = -z) →
      PDSpec.orientedSpace.{u,u} X n (PDSpec.cls w) → Normalized C l a (PDSpec.cls w) →
      ∀ (G : Geometric p q k l n a) (r i : ℤ) (hr : 0 ≤ r) (hs : r ≤ n),
      letI : Finite (Σ j, Cell X j) := h.1
      ∃ (H : Rows G hp hq op (r-i)) (s : ℤˣ), Entries.formula r i H z h C hr hs s

theorem productEvaluationOfEntries (hd : entryCalculation.{u}) :
    EvaluationSpec.calculation.{u} := by
  intro X U V cw conn n z h p q k l hp hq op oq D C hc a w hw pd ha G r i hr hs
  letI : Finite (Σ j, Cell X j) := h.1
  obtain ⟨H,s,hf⟩ := hd n z h p q k l hp hq op oq C hc a w hw pd ha G r i hr hs
  obtain ⟨t,ε,ht⟩ := Entries.assemble r i H z h C hr hs w pd ha s hf
  refine ⟨H.M,H.C,H.sites,H.ω,H.co,H.ch,t,ε,H.input,H.transport,H.along,
    fun j => congrFun H.coProduct j,?_,?_⟩
  · intro j c y
    rw [H.chShift]
    exact H.thomValue j c y
  · intro x hx
    obtain ⟨hz,c,hc,he,hy⟩ := ht x hx
    refine ⟨hz,c,mapCycle (CollapseComparison.inclusion X n) c,hc,rfl,he,?_⟩
    rw [Units.smul_def]
    exact (sub_eq_zero.mpr hy).symm ▸ AddSubgroup.zero_mem _

namespace Cut
open CellPages JointTopology.CellComparison
open scoped Classical
variable [CWStructure X] [Finite (Σ j, Cell X j)]
  (D : Sectioned X) (N r : ℤ) {j : ℕ} (h : N-r = (j:ℤ)) (t : CellAt X j)

def part (z : upper D N r) : layerSpace D N r :=
  if D.proj z.val ∈ openCell X j t.val then insertLayer D N r z else (layerSpace D N r).point

lemma zero (z : upper D N r) (hz : killed D N r z) :
    part D N r t z = (layerSpace D N r).point := by
  unfold part
  split
  · exact Quot.sound (LayerRel.zero z hz)
  · rfl

include h in
lemma cont : Continuous (part D N r t) := by
  let p : C(upper D N r,X) := D.proj.comp ⟨Subtype.val,continuous_subtype_val⟩
  have hp (z) : p z ∈ skeleton X j := h ▸ z.property
  let f : C(Old p j,layerSpace D N r) := .const _ (layerSpace D N r).point
  let g (u : CellAt X j) : C(NewPatch p j u,layerSpace D N r) :=
    if u = t then (insertLayer D N r).comp ⟨fun a => a.val.2,continuous_subtype_val.snd⟩
    else .const _ (layerSpace D N r).point
  have hg (u) (a : NewPatch p j u) (ha : p a.val.2 ∈ skeleton X (↑j-1)) :
      g u a = f ⟨a.val.2,ha⟩ := by
    unfold g
    split
    · exact Quot.sound (LayerRel.zero a.val.2 (.inl (by rw [← h] at ha; exact ha)))
    · rfl
  obtain ⟨F,ho,hn⟩ := glue p j hp f g hg
  apply F.continuous.congr
  intro z
  by_cases hz : p z ∈ skeleton X (↑j-1)
  · exact (ho ⟨z,hz⟩).trans (zero D N r t z (.inl (by rw [← h] at hz; exact hz))).symm
  have hex := newDisk (p z) (hp z) hz
  rw [Int.toNat_natCast] at hex
  obtain ⟨u,hu⟩ := hex
  obtain ⟨w,hw⟩ := hu
  have e := hn u ⟨(⟨interiorInclusion j w⟩,z),hw⟩
  have iff : D.proj z.val ∈ openCell X j t.val ↔ u = t := by
    constructor
    · intro ht
      have eq : (⟨j,u.val⟩ : Σ d, Cell X d) = ⟨j,t.val⟩ :=
        CWStructure.disjoint_interiors.elim_set (Set.mem_univ _) (Set.mem_univ _) _ ⟨w,hw⟩ ht
      exact Subtype.ext (eq_of_heq (Sigma.mk.inj eq).2)
    · rintro rfl
      exact ⟨w,hw⟩
  refine e.trans ?_
  unfold g part
  rw [iff]
  split <;> rfl

def cellMap (h : N-r = (j:ℤ)) : Maps (atPt (layerSpace D N r)) (atPt (layerSpace D N r)) := by
  let Y := layerSpace D N r
  let f : upper D N r ⊕ (PUnit : Type u) → Y := Sum.elim (part D N r t) (fun _ => Y.point)
  have he : ∀ a b, LayerRel D N r a b → f a = f b := by
    intro a b hab
    cases hab with
    | zero z hz => exact zero D N r t z hz
  exact ⟨⟨Quot.lift f he,continuous_quot_lift _ ((cont D N r h t).sumElim continuous_const)⟩,
    fun _ => rfl,fun _ => rfl,fun _ hz => hz.elim⟩

variable {a : classes (bare p l) (n+k+l)} (G : Geometric p q k l n a) (i : ℤ)
include h in
lemma onCell (z : upper D N r) :
    (cellMap D N r t h).map (insertLayer D N r z) = part D N r t z := rfl

def proj (h : (n:ℤ)-r = (j:ℤ)) :=
  cellMap (codomain q k i.toNat) n r t h

lemma lift (h : (n:ℤ)-r = (j:ℤ)) (m : ℕ)
    (z : upper (codomain q k (i.toNat+m)) n r) :
    (G.O.liftMap (proj (q := q) (k := k) r t i h) m).map ((G.model.out r i).reduction m
      (insertLayer _ n r z)) =
      if (codomain q k (i.toNat+m)).proj z.val ∈ openCell X j t.val then
        (G.model.out r i).reduction m (insertLayer _ n r z)
      else (stage (projectedTarget q k n r i) m).sec .unit := by
  induction m with
  | zero =>
    rw [G.O.start,(G.model.out r i).zero]
    rfl
  | succ m ih =>
    let B := projectedTarget q k n r i
    let E := codomain q k (i.toNat+m)
    rcases z with ⟨z,hz⟩
    change E.suspend.total at z
    induction z using Quot.ind with
    | _ z =>
      rcases z with x | ⟨s,z⟩
      · have e : insertLayer E.suspend n r ⟨E.suspend.sec x,hz⟩ =
            (layerSpace E.suspend n r).point := Quot.sound (.zero _ (.inr ⟨x,rfl⟩))
        erw [e,(G.model.out r i).based,MapRel.based]
        split <;> rfl
      · let w : upper E n r := ⟨z,hz⟩
        have e := (G.model.out r i).lat m s w
        erw [e,G.O.step,ih w]
        change _ = if E.proj w.val ∈ openCell X j t.val then _ else _
        split
        · rfl
        · exact FibreStableCone.axis _ _ _

variable {G r i}
lemma evaluate (h : (n:ℤ)-r = (j:ℤ)) {x : G.S.C.E r i} (E : Evaluation G r i x)
    (z : (stage (liftSource p l n) ((-i).toNat+E.m)).total) :
    let y := (stage (liftSource p l n) ((-i).toNat+E.m)).proj z
    let a := G.model.lift.reduction.e ((-i).toNat+E.m)
      ((stage (liftSource p l n) ((-i).toNat+E.m)).collapse z)
    (G.O.liftMap (proj (q := q) (k := k) r t i h) E.m).map (E.output.map a) =
      if G.model.d₁ y ∈ openCell X j t.val then E.output.map a
      else (stage (projectedTarget q k n r i) E.m).sec .unit := by
  intro y a
  let D := rebase (CollapseComparison.inclusion X n) (domain p l ((-i).toNat+E.m))
  let w := changedInput (CollapseComparison.inclusion X n)
    (source p l unitParam) ((-i).toNat+E.m) z
  have hc : w ∈ CollapseComparison.rectangle D G.model.d₁ G.model.d₂ n r ∪
      old D G.model.d₁ G.model.d₂ n r := by
    rw [rectangleCover _ _ _ _ _ G.model.cellular]
    exact Set.mem_univ _
  have eq : E.output.map a = (G.model.out r i).reduction E.m
      (E.layerMap (D.collapse w)) := E.value z
  rw [eq]
  rcases hc with hc|hc
  · obtain ⟨v,b,w',u,hv,hb,hw,hu,he⟩ := E.rectangle.2 ⟨w,hc⟩
    change E.layerMap (D.collapse w) = insertLayer _ _ _ u at he
    rw [he,lift]
    have e : (codomain q k (i.toNat+E.m)).proj u.val = G.model.d₁ y := by
      let T := G.model.transport.run ((-i).toNat+E.m) (i.toNat+E.m)
      rw [hu,T.overOut,hw]
      exact G.model.H.apply_one _
    rw [e]
  · rw [E.rectangle.1 w hc,(G.model.out r i).based,MapRel.based]
    split <;> rfl
end Cut

namespace Cut
open FibreCone
open FibreStableCone FilteredPairing.Transport FibreThomTower CellPages SectionDegree
open FibreSectionModel.Layer (lat_ind cone_ind)
open scoped unitInterval
variable {O : Operations.{u}} {L : Cancellation O} {v : Arrow.{u}} {a b c d : ℕ}

def supported (O : Operations.{u}) (v : Arrow.{u}) (b : ℕ) (P : v.V.total → Prop)
    (y : (cone (O.liftMap v.v b)).total) : Prop :=
  (∃ s z, y = cyl _ (s,z)) ∨
  ∃ w z, P z ∧ y = (incl _).map (atWord v.V b w z)

lemma alongRoute {p : Change O v a b c d} (h : Route O L v a b p)
    (P : v.V.total → Prop) {B : Sectioned pt.{u}}
    (f : Maps B (cone (O.liftMap v.v b))) (hf : ∀ z, supported O v b P (f.map z))
    (x : ab O (src a) B) :
    ∃ (T : Sectioned pt.{u}) (g : Maps T (cone (O.liftMap v.v d))) (y : ab O (src c) T),
      (∀ z, supported O v d P (g.map z)) ∧
      p.middle (post O (src a) f x) = post O (src c) g y := by
  induction h with
  | start => exact ⟨B,f,x,hf,rfl⟩
  | @next c d p h s ih =>
    obtain ⟨T,g,y,hg,eq⟩ := ih
    refine ⟨T.suspend,comp s.coneMap (up g),suspendClass O L (src c) T y,?_,?_⟩
    · intro z
      obtain ⟨⟨t,_⟩,z,rfl⟩ := BareFace.word_cases T 1 z
      change supported O v (d+1) P (s.coneMap.map ((up g).map (T.latitude (t,z))))
      rw [up_lat]
      rcases hg z with ⟨u,w,e⟩|⟨u,w,hw,e⟩
      · rw [e,s.side]
        exact .inl ⟨_,_,rfl⟩
      · rw [e,s.base]
        exact .inr ⟨(t,u),w,hw,rfl⟩
    · have nat : suspendClass O L (src c) _ (post O (src c) g y) =
          post O (src c).suspend (up g) (suspendClass O L (src c) T y) := by
        apply (suspendClass O L (src c) _).symm.injective
        rw [AddEquiv.symm_apply_apply]
        exact ((natural O L (src c) g _).trans
          (congrArg (post O (src c) g) ((suspendClass O L (src c) T).symm_apply_apply y))).symm
      change s.change.middle (p.middle _) = _
      rw [eq,s.middle,nat]
      exact post_comp O _ _ _ _

open JointGeometry.Spectra.Specs
open scoped Classical
variable [CWStructure X] {j : ℕ}

abbrev arrowAt (q : C(V,X)) (s : ℤ) : Arrow.{u} := ⟨_,_,advance q s⟩

def overChart (q : C(V,X)) (s : ℤ) (u : CellAt X j) (z : (arrowAt q s).V.total) :=
  z = (arrowAt q s).V.sec .unit ∨
  (∃ x : skeleton X (-s), x.val ∈ Set.range (chart j u) ∧
    z = coneInclusion (plusMap (ThomFamily.pull q (inclusionInt X (-s)))) (.inl x)) ∨
  ∃ t, ∃ (y : pullTotal q (inclusionInt X (-s))), y.val.1.val ∈ Set.range (chart j u) ∧
    z = coneCylinder (plusMap (ThomFamily.pull q (inclusionInt X (-s)))) (t,.inl y)

set_option maxHeartbeats 140000
lemma insertBase {b : ℤ} {u : CellAt X j} (J : DiskInsertion q l O b j u) :
    ∀ z, overChart q (-↑j) u ((ptMap J.cell.map).map z) := by
    intro z
    let Q := ThomFamily.pull (ThomFamily.pull q (chart j u))
      (show C(TopCat.of (Set.univ : Set (disk j)),disk j) from ⟨Subtype.val,continuous_subtype_val⟩)
    induction z using TOP05.Cofiber.coneInd (plusMap Q) with
    | l x =>
      rcases x with x|x
      · exact .inr (.inl ⟨J.cell.base x,⟨x.val,(J.cellBase x).symm⟩,rfl⟩)
      · exact .inl (J.cell.map.point_eq)
    | r t z =>
      rcases z with z|z
      · refine .inr (.inr ⟨t,J.cell.total z,⟨z.val.1.val,?_⟩,rfl⟩)
        exact (J.cellBase z.val.1).symm.trans (congrArg Subtype.val (J.cell.comm z).symm)
      · exact .inl ((congrArg J.cell.map (coneCylinder_point _ _)).trans J.cell.map.point_eq)
lemma insertSupport {b : ℤ} {u : CellAt X j} (J : DiskInsertion q l O b j u) :
    ∀ z, supported O ⟨_,_,advance q (-↑j)⟩ (neg l (-↑j-b))
      (overChart (j := j) q (-(j : ℤ)) u) (J.send.map z) := by
  intro z
  induction z using cone_ind (O.liftMap (sub (ThomFamily.pull q (chart j u)) (Set.subset_univ (rim j))) (neg l (-↑j-b))) with
  | a z =>
    rw [J.base]
    obtain ⟨w,z,rfl⟩ := BareFace.word_cases _ (neg l (-↑j-b)) z
    erw [liftWord]
    exact .inr ⟨w,_,insertBase J z,rfl⟩
  | b t z =>
    exact .inl ⟨t,_,J.side t z⟩
set_option maxHeartbeats 450000
variable {a₀ : classes (bare p l) (n+k+l)} (G : Geometric p q k l n a₀)

lemma singleSupport {s i b : ℤ} (hs : s = -↑j) (hi : i = -↑j-b)
    (u : CellAt X j) (z : diskCh G.O q l b j u) :
    ∃ (T : Sectioned pt.{u}) (g : Maps T (cone (G.O.liftMap (advance q s) (neg l i))))
      (y : ab G.O (src (pos l i)) T),
      (∀ w, supported G.O ⟨_,_,advance q s⟩ (neg l i) (overChart (j := j) q s u) (g.map w)) ∧
      G.model.th.e s i ((reindexE G.T.couple hs hi).symm
        ((G.model.split b j).symm (Pi.single u z))) = post G.O (src (pos l i)) g y := by
  subst s i
  exact ⟨_,_,z,insertSupport (G.model.insert b j u),G.model.single b j u z⟩

lemma shiftedSupport {r i : ℤ} (hs : r ≤ n)
    (u : CellAt X ((n:ℤ)-r).toNat) (z : diskCh G.O q l (r-i) _ u) :
    ∃ (T : Sectioned pt.{u}) (g : Maps T (cone (G.O.liftMap (advance q (r-n)) (k+i.toNat))))
      (y : ab G.O (src (n+k+l+(-i).toNat)) T),
      (∀ w, supported G.O ⟨_,_,advance q (r-n)⟩ (k+i.toNat)
        (overChart (j := ((n:ℤ)-r).toNat) q (r-n) u) (g.map w)) ∧
      projectOutput G r i ((Entries.outputCells G r i hs).symm (Pi.single u z)) =
        post G.O (src (n+k+l+(-i).toNat)) (comp (G.model.out r i).project g) y := by
  obtain ⟨T,g,y,hg,eq⟩ := singleSupport G (s := r-n) (i := i-n) (b := r-i)
    (by omega) (by omega) u z
  obtain ⟨B,f,v,hf,h⟩ := alongRoute (G.model.out r i).route _ g hg y
  refine ⟨B,f,v,hf,?_⟩
  let P := G.model.out r i
  refine Eq.trans ?_ (post_comp G.O _ P.project f v)
  exact congrArg (post G.O _ P.project) ((congrArg P.shift.middle eq).trans h)

lemma projWord {D E : Sectioned X} {m : ℕ} (h : E = stage D m)
    (z : E.total) (w : Word m) (y : D.total) (he : HEq z (atWord D m w y)) :
    E.proj z = D.proj y := by
  subst E
  rw [eq_of_heq he,Encoding.word_over]

lemma supportOut {r i : ℤ} (u : CellAt X j)
    (z : (cone (G.O.liftMap (advance q (r-n)) (k+i.toNat))).total)
    (hz : supported G.O ⟨_,_,advance q (r-n)⟩ (k+i.toNat)
      (overChart (j := j) q (r-n) u) z) :
    (G.model.out r i).project.map z = (layerSpace _ n r).point ∨
    ∃ y : upper (codomain q k i.toNat) n r,
      (codomain q k i.toNat).proj y.val ∈ Set.range (chart j u) ∧
      (G.model.out r i).project.map z = insertLayer _ n r y := by
  let P := G.model.out r i
  rcases hz with ⟨s,z,rfl⟩|⟨w,z,hz,rfl⟩
  · exact .inl (P.side s z)
  rcases hz with rfl|⟨x,hx,rfl⟩|⟨s,x,hx,rfl⟩
  · left
    erw [FibreSectionModel.Layer.word_axis,MapRel.based]
    rfl
  · obtain ⟨y,he,hy⟩ := P.centre_eq w x
    refine .inr ⟨y,?_,hy⟩
    rw [projWord (FilteredPairing.Transport.flatten (fibreCone q) k i.toNat)
      y.val w (ThomFamily.centre q x.val) he]
    exact hx
  · obtain ⟨y,he,hy⟩ := P.radius_eq w s x
    refine .inr ⟨y,?_,hy⟩
    rw [projWord (FilteredPairing.Transport.flatten (fibreCone q) k i.toNat)
      y.val w (ThomFamily.radius q (s,x.val.2)) he]
    change q x.val.2 ∈ _
    rw [← x.property]
    exact hx

variable [Finite (Σ j, Cell X j)]
lemma partChart (D : Sectioned X) (N r : ℤ) (h : N-r = (j:ℤ))
    (u t : CellAt X j) (y : upper D N r) (hy : D.proj y.val ∈ Set.range (chart j u)) :
    part D N r t y = if u = t then insertLayer D N r y else (layerSpace D N r).point := by
  by_cases ho : D.proj y.val ∈ skeleton X (N-r-1)
  · have e : insertLayer D N r y = (layerSpace D N r).point := Quot.sound (.zero _ (.inl ho))
    rw [zero D N r t y (.inl ho),e,ite_self]
  obtain ⟨x,hx⟩ := hy
  have old : D.proj y.val ∉ skeleton X ((j:ℤ)-1) := by rw [← h]; exact ho
  obtain ⟨w,_,hw⟩ := interiorOfNew D.proj j u ⟨(x,y.val),hx⟩ old
  unfold part
  have e : D.proj y.val ∈ openCell X j t.val ↔ u = t := by
    constructor
    · intro ht
      have eq : (⟨j,u.val⟩ : Σ d, Cell X d) = ⟨j,t.val⟩ :=
        CWStructure.disjoint_interiors.elim_set (Set.mem_univ _) (Set.mem_univ _) _ ⟨w,hw⟩ ht
      exact Subtype.ext (eq_of_heq (Sigma.mk.inj eq).2)
    · rintro rfl
      exact ⟨w,hw⟩
  rw [e]
  split <;> rfl

lemma postSingle {r i : ℤ} (hs : r ≤ n)
    (t u : CellAt X ((n:ℤ)-r).toNat) (z : diskCh G.O q l (r-i) _ u) :
    let h : (n:ℤ)-r = (↑((n:ℤ)-r).toNat : ℤ) := by omega
    let w := (Entries.outputCells G r i hs).symm (Pi.single u z)
    Entries.projection G r i (proj (q := q) (k := k) r t i h) w =
      if u = t then projectOutput G r i w else 0 := by
  intro h w
  obtain ⟨T,g,y,hg,e⟩ := shiftedSupport G (i := i) hs u z
  let P := (G.model.out r i).project
  let f := proj (q := q) (k := k) r t i h
  let B := projectedTarget q k n r i
  have a : comp f (comp P g) = if u = t then comp P g else nil T B ∅ := by
    apply extMap
    intro x
    change f.map (P.map (g.map x)) = _
    rcases supportOut G (i := i) u _ (hg x) with ez|⟨v,hv,ev⟩
    · change P.map (g.map x) = B.sec .unit at ez
      rw [ez,f.based]
      split
      · exact ez.symm
      · rfl
    · change P.map (g.map x) = insertLayer _ _ _ v at ev
      rw [ev]
      change part _ _ _ t v = _
      rw [partChart _ _ _ h u t v hv]
      split
      · exact ev.symm
      · rfl
  change post G.O _ f (projectOutput G r i w) = _
  change projectOutput G r i w = post G.O _ (comp P g) y at e
  erw [e,post_comp,a]
  split
  · rfl
  · exact post_nil G.O _ _

variable {G} {hp : Spherical p k} {hq : Spherical q l} {op : Orientation p k}
  {r i : ℤ} (H : Rows G hp hq op (r-i))

def readCell (hs : r ≤ n) (t : CellAt X ((n:ℤ)-r).toNat) :=
  (Entries.component r i H hs t).comp (projectOutput G r i).symm.toAddMonoidHom

lemma read_eq (hs : r ≤ n) (t : CellAt X ((n:ℤ)-r).toNat)
    (y : (translate G.T.couple n).E r i) :
    readCell H hs t (Entries.projection G r i
      (proj (q := q) (k := k) r t i (by omega)) y) = Entries.component r i H hs t y := by
  apply Entries.readProjection
  · intro u hu v
    exact (postSingle G hs t u v).trans (ite_eq_right hu)
  · intro v
    rw [postSingle,ite_eq_left rfl]
    change Entries.component r i H hs t ((projectOutput G r i).symm (projectOutput G r i _)) = _
    rw [AddEquiv.symm_apply_apply]
    let A := Entries.outputCells G r i hs
    change H.M.frame _ (H.sites _ (H.shifts _ t (A (A.symm (Pi.single t v)) t))) = _
    rw [AddEquiv.apply_symm_apply,Pi.single_eq_same]

lemma componentDegree {x : G.S.C.E r i} (E : Evaluation G r i x)
    (hs : r ≤ n) (t : CellAt X ((n:ℤ)-r).toNat)
    (hn : 2 ≤ n+k+l+(-i).toNat + E.m)
    {T : Sectioned pt.{u}}
    (f g : Maps (stage (sphere (n+k+l+(-i).toNat)) E.m) T)
    (v : Maps T (stage (projectedTarget q k n r i) E.m))
    (factor : Track (comp (G.O.liftMap (proj (q := q) (k := k) r t i (by omega)) E.m)
      (renameMap (liftSphere (n+k+l) (-i).toNat E.m) rfl (comp E.output E.collapseMap)))
      (comp v f))
    (d : ℤ) (src : Source.{u})
    (hf : let N := n+k+l+(-i).toNat
          (push (underlying f) ((N:ℤ)+E.m)).hom (src.generator N E.m) =
            d • (push (underlying g) ((N:ℤ)+E.m)).hom (src.generator N E.m))
    (e : Maps T (stage (sphere (n+k+l+(-i).toNat)) E.m))
    (he : Track (comp e g) (ident _)) (hg : Track (comp g e) (ident _)) :
    Entries.component r i H hs t ((projectOutput G r i).symm E.result) =
      d • readCell H hs t
        (cls (D := sphere (n+k+l+(-i).toNat)) (E := projectedTarget q k n r i) E.m
          (comp v g)) := by
  rw [← read_eq,Entries.degreeProjection E _ hn f g v factor d src hf e he hg,map_zsmul]
end Cut

namespace Input
open CellPages JointTopology.CellComparison FibreStableCone
open scoped Classical
variable [CWStructure X] {j : ℕ}

lemma cut [Finite (Σ d, Cell X d)] {D E : Sectioned X}
    (s : PartialMap D E j) (u : CellAt X j) :
    ∃ t : PartialMap D E j, ∀ v : CellAt X j, ∀ z,
      D.proj z.val ∈ Set.range (chart j v) →
      t.map z = if v = u then s.map z else
        (restrict E (skeleton X j)).sec ((restrict D (skeleton X j)).proj z) := by
  let A := restrict D (skeleton X j)
  let B := restrict E (skeleton X j)
  let p : C(A.total,X) := ⟨fun z => D.proj z.val,D.proj.continuous.comp continuous_subtype_val⟩
  have hp (z) : p z ∈ skeleton X j := z.property
  let axis := B.sec.comp A.proj
  let f : C(Old p j,B.total) := axis.comp ⟨Subtype.val,continuous_subtype_val⟩
  let g (v : CellAt X j) : C(NewPatch p j v,B.total) :=
    (if v = u then s.map else axis).comp ⟨fun z => z.val.2,continuous_subtype_val.snd⟩
  have hg (v) (a : NewPatch p j v) (ha : p a.val.2 ∈ skeleton X (↑j-1)) :
      g v a = f ⟨a.val.2,ha⟩ := by
    unfold g
    split
    · exact s.vanishes _ ha
    · rfl
  obtain ⟨F,ho,hn⟩ := glue p j hp f g hg
  have val (z) : F z = s.map z ∨ F z = axis z := by
    refine coverCases p j hp (fun y => F y = s.map y ∨ F y = axis y)
      (fun a => .inr (ho a)) ?_ z
    intro v a
    rw [hn v a]
    unfold g
    split
    · exact .inl rfl
    · exact .inr rfl
  refine ⟨⟨F,?_,?_,?_⟩,?_⟩
  · intro z
    rcases val z with h|h
    · exact (congrArg B.proj h).trans (s.over z)
    · exact (congrArg B.proj h).trans (B.law _)
  · intro x
    rcases val (A.sec x) with h|h
    · exact h.trans (s.based x)
    · exact h.trans (congrArg B.sec (A.law x))
  · intro z hz
    exact ho ⟨z,hz⟩
  · rintro v z ⟨x,hx⟩
    refine (hn v ⟨(x,z),hx⟩).trans ?_
    unfold g
    split <;> rfl

section
variable {Y : TopCat.{u}} {D E D' E' : Sectioned X} {A B : Sectioned Y}
    {f : C(Y,X)} {P : Prop} [Decidable P]

def agrees (S : Set X) (P : Prop) [Decidable P] (g h : Maps D E) :=
  ∀ z, D.proj z ∈ S → g.map z = if P then h.map z else E.sec (D.proj z)

lemma rename (a : D = D') (b : E = E') {S : Set X} {g h : Maps D E}
    (e : agrees S P g h) : agrees S P (renameMap a b g) (renameMap a b h) := by
  subst D' E'
  exact e

lemma read (a : OverMap f A D) (b : Change f E B) {g h : Maps D E}
    (e : agrees (Set.range f) P g h) :
    ∀ z, (a.read b g).map z = if P then (a.read b h).map z else B.sec (A.proj z) := by
  intro z
  have eq := e (a.val z) ⟨_,(a.proj z).symm⟩
  split
  · apply b.inject
    · exact ((a.read b g).over z).trans ((a.read b h).over z).symm
    · rw [OverMap.read_down,OverMap.read_down,eq,ite_eq_left (by assumption)]
  · apply b.inject
    · exact ((a.read b g).over z).trans (B.law _).symm
    · rw [OverMap.read_down,eq,ite_eq_right (by assumption),a.proj,b.sec]

lemma class_eq (O : Operations.{u}) {m : ℕ} {g h : Maps (stage A m) (stage B m)}
    (e : ∀ z, g.map z = if P then h.map z else (stage B m).sec ((stage A m).proj z)) :
    (show SectionDegree.ab O A B from cls (D := A) (E := B) m g) =
      if P then (show SectionDegree.ab O A B from cls (D := A) (E := B) m h) else 0 := by
  split
  · have eq : g = h := extMap fun z => (e z).trans (ite_eq_left (by assumption))
    subst g; rfl
  · exact (O.law A B ∅).1 m g fun z => (e z).trans (ite_eq_right (by assumption))
end

open FilteredPairing.Transport FibreSectionModel.Layer BareFace Relative
variable {a : classes (bare p l) (n+k+l)} {G : Geometric p q k l n a}
  {b : ℤ} {m : ℕ}

lemma rawInput {x : coIndex G.S.C b j} {s : strict p q k l j (j-b) m}
    (hs : Encodes p q k l G.O j (j-b) m s
      ((G.model.localIso j (j-b)).iso.symm (G.model.sec.e j (j-b) x))) :
    let D := source p l unitParam
    let A := localObj D (stepIncl j)
    let c := (-((j:ℤ)-b)).toNat+m
    let d := ((j:ℤ)-b).toNat+m
    ∃ g : Maps (stage A c) (codomain q k d),
      Encoding.Realizes c (Encoding.toFlat j s) g ∧
      rawEquiv (G.model.disks b) j x =
        cls (D := stage A (-((j:ℤ)-b)).toNat) (E := codomain q k ((j:ℤ)-b).toNat) m
          (renameMap (flatten A _ _).symm (flatten (bare q k) _ _).symm g) := by
  obtain ⟨g,hg,he,h⟩ := hs
  refine ⟨g,⟨?_,he⟩,?_⟩
  · intro w z
    obtain ⟨y,hy,eq⟩ := hg w z
    exact eq.trans (congrArg (fun t => (s.map t).val) (Subtype.ext hy))
  · apply (G.model.disks b |>.changeTarget j).symm.injective
    unfold BareFace.rawEquiv
    erw [AddEquiv.trans_apply,AddEquiv.symm_apply_apply,G.model.row,
      (G.model.disks b).changeTarget_inv]
    exact h

lemma localAgree {D E : Sectioned X} {r : ℤ} {P : Prop} [Decidable P]
    {s t : PartialMap (stage D m) E r}
    {g h : Maps (stage (localObj D (stepIncl r)) m) E}
    (hg : Encoding.Realizes m (Encoding.toFlat r s) g)
    (hh : Encoding.Realizes m (Encoding.toFlat r t) h)
    {S : Set X}
    (eq : ∀ z, (stage D m).proj z.val ∈ S → s.map z =
      if P then t.map z else (restrict E (skeleton X r)).sec
        ((restrict (stage D m) (skeleton X r)).proj z)) :
    agrees S P g h := by
  intro z
  obtain ⟨w,z,rfl⟩ := BareFace.word_cases _ m z
  rw [Encoding.word_over]
  revert z
  apply loc_ind
  · intro x hx
    rw [word_axis,g.based,h.based,Sectioned.law,ite_self]
  · intro z hz
    rw [hg.1,hh.1]
    let y : (restrict (stage D m) (skeleton X r)).total :=
      ⟨_,CollapseComparison.Transport.nested (show r+1-1 ≤ r by omega)
        (Encoding.partWord D m w z).property⟩
    have e : (stage D m).proj y.val = D.proj z.val := Encoding.word_over D m w z.val
    have hv := congrArg Subtype.val (eq y (e.symm ▸ (show D.proj z.val ∈ S from hz)))
    split at hv <;> rename_i hp
    · rw [ite_eq_left hp]; exact hv
    · rw [ite_eq_right hp]
      exact hv.trans (congrArg E.sec e)
  · intro t z _
    rw [hg.2,hh.2]
    split <;> rfl

lemma restrictCoordinate {x y : coIndex G.S.C b j} {s t : strict p q k l j (j-b) m}
    (hs : Encodes p q k l G.O j (j-b) m s
      ((G.model.localIso j (j-b)).iso.symm (G.model.sec.e j (j-b) x)))
    (ht : Encodes p q k l G.O j (j-b) m t
      ((G.model.localIso j (j-b)).iso.symm (G.model.sec.e j (j-b) y)))
    (u v : CellAt X j)
    (eq : ∀ z, (domain p l ((-((j:ℤ)-b)).toNat+m)).proj z.val ∈ Set.range (chart j v) →
      s.map z = if v = u then t.map z else
        (restrict (codomain q k (((j:ℤ)-b).toNat+m)) (skeleton X j)).sec
        ((restrict (domain p l ((-((j:ℤ)-b)).toNat+m)) (skeleton X j)).proj z)) :
    (G.model.disks b).product j x v =
      if v = u then (G.model.disks b).product j y v else 0 := by
  obtain ⟨g,hg,eg⟩ := rawInput (G := G) (b := b) hs
  obtain ⟨h,hh,eh⟩ := rawInput (G := G) (b := b) ht
  let W := G.model.disks b
  let D := source p l unitParam
  let A := localObj D (stepIncl j)
  let c := (-((j:ℤ)-b)).toNat
  let d := ((j:ℤ)-b).toNat
  have e := rename (flatten A c m).symm (flatten (bare q k) d m).symm (localAgree hg hh eq)
  have hread := read (((localChart j D v).iterate c).iterate m)
    ((((coneChange q (chart j v)).iterate k).iterate d).iterate m) e
  have hc := class_eq G.O (A := stage (obj (graphDom p l j v) (rim j)) c)
    (B := stage (bare (ThomFamily.pull q (chart j v)) k) d) (m := m) hread
  rw [W.restriction,W.restriction]
  unfold BareFace.rawEquiv at eg eh
  rw [AddEquiv.trans_apply] at eg eh
  erw [eg,eh,W.raw_cls,W.raw_cls]
  refine (congrArg (W.rawDisk j v) hc).trans ?_
  split
  · rfl
  · exact map_zero _

def concentrated {r : ℤ} (u : CellAt X j) {D E : Sectioned X} (s : PartialMap D E r) :=
  ∀ z, D.proj z.val ∉ openCell X j u.val →
    (s.map z).val = E.sec (D.proj z.val)

lemma concentration {D E : Sectioned X} (s t : PartialMap D E j) (u : CellAt X j)
    (ht : ∀ v : CellAt X j, ∀ z, D.proj z.val ∈ Set.range (chart j v) →
      t.map z = if v = u then s.map z else
        (restrict E (skeleton X j)).sec ((restrict D (skeleton X j)).proj z)) :
    concentrated u t := by
  intro z hz
  by_cases ho : D.proj z.val ∈ skeleton X (↑j-1)
  · exact congrArg Subtype.val (t.vanishes z ho)
  have hx := newDisk _ z.property ho
  rw [Int.toNat_natCast] at hx
  obtain ⟨v,hv⟩ := hx
  have hne : v ≠ u := by rintro rfl; exact hz hv
  obtain ⟨x,hx⟩ := hv
  rw [ht v z ⟨⟨interiorInclusion j x⟩,hx⟩,ite_eq_right hne]
  rfl

variable [Finite (Σ d, Cell X d)]
lemma singleSection (G : Geometric p q k l n a) (b : ℤ) (u : CellAt X j)
    (v : diskCo G.O p q k l b j u) (N : ℕ) :
    let x := ((G.model.disks b).product j).symm (Pi.single u v)
    ∃ m s, N ≤ m ∧ Encodes p q k l G.O j (j-b) m s
      ((G.model.localIso j (j-b)).iso.symm (G.model.sec.e j (j-b) x)) ∧
      concentrated u s := by
  intro x
  obtain ⟨m,s,hm,hs⟩ := G.model.represents j (j-b) x N
  obtain ⟨t,ht⟩ := cut s u
  obtain ⟨y,hy,_⟩ := G.model.encode j (j-b) m t
  have ey : y = x := by
    apply ((G.model.disks b).product j).injective
    funext w
    rw [restrictCoordinate (G := G) (b := b) hy hs u w (ht w)]
    unfold x
    rw [AddEquiv.apply_symm_apply]
    split
    · rfl
    · rename_i hne; rw [Pi.single_eq_of_ne hne]
  exact ⟨m,t,hm,ey ▸ hy,concentration s t u ht⟩

lemma singleSectionAt (G : Geometric p q k l n a) (r i : ℤ) (hr : 0 ≤ r)
    (u : CellAt X r.toNat) (v : diskCo G.O p q k l (r-i) r.toNat u) (N : ℕ) :
    let x := (Entries.column G r i hr).symm (Pi.single u v)
    ∃ m s, N ≤ m ∧ Encodes p q k l G.O r i m s
      ((G.model.localIso r i).iso.symm (G.model.sec.e r i x)) ∧
      concentrated u s := by
  suffices ∀ (b : ℤ) (j : ℕ) (hr : r = ↑j) (hi : i = ↑j-b)
      (u : CellAt X j) (v : diskCo G.O p q k l b j u),
      let x := (reindexE G.S.C hr hi).symm
        (((G.model.disks b).product j).symm (Pi.single u v))
      ∃ m s, N ≤ m ∧ Encodes p q k l G.O r i m s
        ((G.model.localIso r i).iso.symm (G.model.sec.e r i x)) ∧
        concentrated u s from this (r-i) r.toNat (by omega) (by omega) u v
  intro b j hr hi
  subst r i
  exact fun u v => singleSection G b u v N

/-- Raise before cutting. This preserves the chosen disk value at every later height. -/
lemma lateSection (G : Geometric p q k l n a) (b : ℤ) (u : CellAt X j)
    (v : diskCo G.O p q k l b j u) :
    let x := ((G.model.disks b).product j).symm (Pi.single u v)
    ∃ N, ∀ m : ℕ, N ≤ m → ∃ s, Encodes p q k l G.O j (j-b) m s
      ((G.model.localIso j (j-b)).iso.symm (G.model.sec.e j (j-b) x)) ∧
      concentrated u s := by
  intro x
  obtain ⟨N,s,_,hs⟩ := G.model.represents j (j-b) x 0
  refine ⟨N,fun m hm => ?_⟩
  have aux : ∃ w, Encodes p q k l G.O j (j-b) m w
      ((G.model.localIso j (j-b)).iso.symm (G.model.sec.e j (j-b) x)) := by
    induction m,hm using Nat.le_induction with
    | base => exact ⟨s,hs⟩
    | succ m _ ih =>
      obtain ⟨w,hw⟩ := ih
      obtain ⟨v,hv,_⟩ := G.model.raise j (j-b) m w x hw
      exact ⟨v,hv⟩
  obtain ⟨s,hs⟩ := aux
  obtain ⟨t,ht⟩ := cut s u
  obtain ⟨y,hy,_⟩ := G.model.encode j (j-b) m t
  have ey : y = x := by
    apply ((G.model.disks b).product j).injective
    funext w
    rw [restrictCoordinate (G := G) (b := b) hy hs u w (ht w)]
    unfold x
    rw [AddEquiv.apply_symm_apply]
    split
    · rfl
    · rename_i hne; rw [Pi.single_eq_of_ne hne]
  exact ⟨t,ey ▸ hy,concentration s t u ht⟩

lemma lateSectionAt (G : Geometric p q k l n a) (r i : ℤ) (hr : 0 ≤ r)
    (u : CellAt X r.toNat) (v : diskCo G.O p q k l (r-i) r.toNat u) :
    let x := (Entries.column G r i hr).symm (Pi.single u v)
    ∃ N, ∀ m : ℕ, N ≤ m → ∃ s, Encodes p q k l G.O r i m s
      ((G.model.localIso r i).iso.symm (G.model.sec.e r i x)) ∧
      concentrated u s := by
  suffices ∀ (b : ℤ) (j : ℕ) (hr : r = ↑j) (hi : i = ↑j-b)
      (u : CellAt X j) (v : diskCo G.O p q k l b j u),
      let x := (reindexE G.S.C hr hi).symm
        (((G.model.disks b).product j).symm (Pi.single u v))
      ∃ N, ∀ m : ℕ, N ≤ m → ∃ s, Encodes p q k l G.O r i m s
        ((G.model.localIso r i).iso.symm (G.model.sec.e r i x)) ∧
        concentrated u s from this (r-i) r.toNat (by omega) (by omega) u v
  intro b j hr hi
  subst r i
  exact fun u v => lateSection G b u v

lemma actualSingleLate (G : Geometric p q k l n a) (r i : ℤ) (hr : 0 ≤ r)
    (u : CellAt X r.toNat) (v : diskCo G.O p q k l (r-i) r.toNat u) :
    let x := (Entries.column G r i hr).symm (Pi.single u v)
    ∃ N, ∀ m : ℕ, N ≤ m → ∃ E : Evaluation G r i x, E.m = m ∧ concentrated u E.sectionMap ∧
      G.M.g r i x = G.model.sign r i • (projectOutput G r i).symm E.result := by
  intro x
  obtain ⟨⟨j,w⟩,hw⟩ := Quot.exists_rep G.model.lift.b
  obtain ⟨N,hN⟩ := lateSectionAt G r i hr u v
  refine ⟨N+j, fun m hm => ?_⟩
  obtain ⟨s,hs,ht⟩ := hN m (by omega)
  obtain ⟨z,hz⟩ := DiskModel.Adj.late (A := sphere (n+k+l))
    (B := FilteredPairing.R (liftSource p l n)) j w ((-i).toNat+m) (by omega)
  obtain ⟨g,hg,hy⟩ := G.model.formula r i m s x hs
  obtain ⟨f,hf,he⟩ := hy z (hw.symm.trans hz)
  let E : Evaluation G r i x := ⟨m,s,hs,z,hw.symm.trans hz,g,hg,f,hf⟩
  refine ⟨E,rfl,ht,?_⟩
  have hh : projectOutput G r i (G.model.sign r i • G.M.g r i x) = E.result := by
    let y : G.T.couple.E (r-n) (i-n) := G.M.g r i x
    exact (congrArg (fun a => post G.O (sphere (n+k+l+(-i).toNat))
      (G.model.out r i).project ((G.model.out r i).shift.middle a))
        (map_zsmul (G.model.th.e (r-n) (i-n)) (G.model.sign r i) y)).trans he
  rw [← hh,AddEquiv.symm_apply_apply,← mul_smul]
  rcases G.model.unitSign r i with h|h <;> simp [h]


def asSpec {G : Geometric p q k l n a} {r i : ℤ} {x : G.S.C.E r i}
    (E : Evaluation G r i x) : RectangleSpec.Evaluation G r i x :=
  ⟨E.m,E.sectionMap,E.represents,E.collapseMap,E.supported,E.layerMap,E.rectangle,E.output,E.value⟩

theorem late : RectangleSpec.late.{u} := by
  intro X U V _ _ p q k l n a G r i hr u v x
  obtain ⟨N,hN⟩ := actualSingleLate G r i hr u v
  refine ⟨N,fun m hm => ?_⟩
  obtain ⟨E,h,hs,he⟩ := hN m hm
  exact ⟨asSpec E,h,hs,he⟩

lemma actualSingle (G : Geometric p q k l n a) (r i : ℤ) (hr : 0 ≤ r)
    (u : CellAt X r.toNat) (v : diskCo G.O p q k l (r-i) r.toNat u) (N : ℕ) :
    let x := (Entries.column G r i hr).symm (Pi.single u v)
    ∃ E : Evaluation G r i x, N ≤ E.m ∧ concentrated u E.sectionMap ∧
      G.M.g r i x = G.model.sign r i • (projectOutput G r i).symm E.result := by
  intro x
  obtain ⟨⟨j,w⟩,hw⟩ := Quot.exists_rep G.model.lift.b
  obtain ⟨m,s,hm,hs,ht⟩ := singleSectionAt G r i hr u v (N+j)
  obtain ⟨z,hz⟩ := DiskModel.Adj.late (A := sphere (n+k+l))
    (B := FilteredPairing.R (liftSource p l n)) j w ((-i).toNat+m) (by omega)
  obtain ⟨g,hg,hy⟩ := G.model.formula r i m s x hs
  obtain ⟨f,hf,he⟩ := hy z (hw.symm.trans hz)
  let E : Evaluation G r i x := ⟨m,s,hs,z,hw.symm.trans hz,g,hg,f,hf⟩
  refine ⟨E,show N ≤ m by omega,ht,?_⟩
  have hh : projectOutput G r i (G.model.sign r i • G.M.g r i x) = E.result := by
    let y : G.T.couple.E (r-n) (i-n) := G.M.g r i x
    exact (congrArg (fun a => post G.O (sphere (n+k+l+(-i).toNat))
      (G.model.out r i).project ((G.model.out r i).shift.middle a))
        (map_zsmul (G.model.th.e (r-n) (i-n)) (G.model.sign r i) y)).trans he
  rw [← hh,AddEquiv.symm_apply_apply,← mul_smul]
  rcases G.model.unitSign r i with h|h <;> simp [h]

open JointGeometry.Spectra.Specs
section
variable {W : TopCat.{u}} {ι d₁ d₂ : C(W,X)}
    {H : ι.Homotopy d₁} {K : ι.Homotopy d₂} {D E : Sectioned X}
    {r N : ℤ} {T : Travel H K D E}
    {s : PartialMap D E r}
    {g : BasedMap (rebase ι D).reduced (layerSpace E N r)}

lemma axisTravel (hg : T.formula N r s g)
    (z : rectangle (rebase ι D) d₁ d₂ N r)
    (hs : ∀ v, v.val = T.forward (1,z.val) →
      (s.map v).val = E.sec (D.proj v.val)) :
    g ((rebase ι D).collapse z.val) = (layerSpace E N r).point := by
  obtain ⟨v,y,w,u,hv,hy,hw,hu,he⟩ := hg.2 z
  have hb : T.back y = E.sec (ι z.val.val.1) := by
    have e : y.val.2 = E.sec (K y.val.1) := by
      rw [hy]
      exact (hs v hv).trans (congrArg E.sec ((congrArg D.proj hv).trans (T.along _ _)))
    rw [T.axisBack y e,hy]
  have ew : w = (rebase ι E).sec z.val.val.1 := Subtype.ext (hw.trans (by rw [hb]; rfl))
  rw [he]
  apply Quot.sound
  exact LayerRel.zero u (.inr ⟨_,hu.trans (by rw [ew,T.axisOut])⟩)

lemma offSection (hg : T.formula N r s g) {u : CellAt X j}
    (hs : concentrated u s) (hc : productSkeleton d₁ d₂ N)
    (z : (rebase ι D).total) (hz : d₂ z.val.1 ∉ openCell X j u.val) :
    g ((rebase ι D).collapse z) = (layerSpace E N r).point := by
  have h : z ∈ rectangle (rebase ι D) d₁ d₂ N r ∪ old (rebase ι D) d₁ d₂ N r := by
    rw [rectangleCover _ _ _ _ _ hc]
    exact Set.mem_univ _
  rcases h with h|h
  · apply axisTravel hg ⟨z,h⟩
    intro v hv
    apply hs
    rw [hv,T.along,K.apply_one]
    exact hz
  · exact hg.1 _ h
end

variable {r i : ℤ} {x : G.S.C.E r i} {d : ℕ}

def slice (E : Evaluation G r i x) (t : CellAt X d) (h : (n:ℤ)-r = (d:ℤ)) :=
  FibreStableCone.comp (G.O.liftMap (Cut.proj (q := q) (k := k) r t i h) E.m) E.output

lemma rectangleValue (E : Evaluation G r i x) (t : CellAt X d) (h : (n:ℤ)-r = (d:ℤ))
    {u : CellAt X j} (hc : concentrated u E.sectionMap)
    (z : (stage (liftSource p l n) ((-i).toNat+E.m)).total) :
    let y := (stage (liftSource p l n) ((-i).toNat+E.m)).proj z
    let a := G.model.lift.reduction.e ((-i).toNat+E.m)
      ((stage (liftSource p l n) ((-i).toNat+E.m)).collapse z)
    (slice E t h).map a =
      if G.model.d₂ y ∈ openCell X j u.val ∧ G.model.d₁ y ∈ openCell X d t.val
      then E.output.map a else (stage (projectedTarget q k n r i) E.m).sec .unit := by
  intro y a
  refine (Cut.evaluate t h E z).trans ?_
  by_cases hu : G.model.d₂ y ∈ openCell X j u.val
  · simp only [hu,true_and]; rfl
  · have e := offSection E.rectangle hc G.model.cellular
      (changedInput (CollapseComparison.inclusion X n)
        (source p l unitParam) ((-i).toNat+E.m) z) hu
    have ez : E.output.map a = (stage (projectedTarget q k n r i) E.m).sec .unit :=
      (E.value z).trans ((congrArg ((G.model.out r i).reduction E.m) e).trans
        ((G.model.out r i).based E.m))
    simp only [hu,false_and,ite_false]
    split
    · exact ez
    · rfl
end Input

namespace Rectangle
open JointGeometry.Spectra.Specs CellPages
open scoped Classical unitInterval
variable {W : TopCat.{u}} {ι d₁ d₂ : C(W,X)}
    {H : ι.Homotopy d₁} {K : ι.Homotopy d₂} {D E : Sectioned X}
    (T : Travel H K D E)

def first : Maps (rebase ι D) (rebase d₂ D) where
  map := ⟨fun z => ⟨(z.val.1,T.forward (1,z)),(K.apply_one _).symm.trans (T.along 1 z).symm⟩,
    (continuous_subtype_val.fst.prodMk (T.forward.continuous.comp
      (continuous_const.prodMk continuous_id))).subtype_mk _⟩
  «over» _ := rfl
  based x := Subtype.ext (Prod.ext rfl ((T.axis 1 x).trans (congrArg D.sec (K.apply_one x))))
  vanishes _ h := h.elim

abbrev Input (d₂ : C(W,X)) (E : Sectioned X) :=
  {z : W × E.total // E.proj z.2 = d₂ z.1}

def graphOne : C(Input d₂ E,Graph (Y := TopCat.of (I × W)) K.toContinuousMap E.proj) :=
  ⟨fun z => ⟨((1,z.val.1),z.val.2),(K.apply_one _).trans z.property.symm⟩,
    ((continuous_const.prodMk continuous_subtype_val.fst).prodMk
      continuous_subtype_val.snd).subtype_mk _⟩

def returnMap : C(Input d₂ E,(rebase ι E).total) :=
  ⟨fun z => ⟨(z.val.1,T.back (graphOne (K := K) z)),(T.overBack (graphOne (K := K) z)).symm⟩,
    (continuous_subtype_val.fst.prodMk (T.back.continuous.comp graphOne.continuous)).subtype_mk _⟩

def last : C(Input d₂ E,E.total) :=
  T.out.comp ((ContinuousMap.const _ 1).prodMk (returnMap T))

lemma last_proj (z : Input d₂ E) : E.proj (last T z) = d₁ z.val.1 :=
  (T.overOut 1 (returnMap T z)).trans (H.apply_one _)

lemma last_axis (z : Input d₂ E) (hz : z.val.2 = E.sec (d₂ z.val.1)) :
    last T z = E.sec (d₁ z.val.1) := by
  have e : returnMap T z = (rebase ι E).sec z.val.1 :=
    Subtype.ext (Prod.ext rfl (T.axisBack (graphOne (K := K) z) (hz.trans (congrArg E.sec (K.apply_one _).symm))))
  change T.out (1,returnMap T z) = _
  rw [e,T.axisOut,H.apply_one]

variable [CWStructure X] [Finite (Σ i, Cell X i)] {r N : ℤ}
    (s : PartialMap D E r)

def Computes (N : ℤ) (g : BasedMap (rebase d₂ D).reduced (layerSpace E N r)) : Prop :=
  (∀ z ∈ old (rebase d₂ D) d₁ d₂ N r, g ((rebase d₂ D).collapse z) =
    (layerSpace E N r).point) ∧
  ∀ z : rectangle (rebase d₂ D) d₁ d₂ N r,
    ∃ y : upper E N r, ∃ e,
      y.val = last T ⟨(z.val.val.1,(s.map ⟨z.val.val.2,e⟩).val),by
        exact (congrArg Subtype.val (s.over _)).trans z.val.property.symm⟩ ∧
      g ((rebase d₂ D).collapse z.val) = insertLayer _ N r y

lemma compute (hc : productSkeleton d₁ d₂ N) :
    ∃ g, Computes T s N g := by
  obtain ⟨g,ho,hy⟩ := transportedLayer (rebase d₂ D) E d₁ d₂ N r hc D
    ⟨fun z => z.val.2,continuous_subtype_val.snd⟩ (fun z => z.property.symm)
    (fun _ => rfl) s (last T) (last_proj T) (last_axis T)
  refine ⟨g,ho,?_⟩
  intro z
  obtain ⟨y,e,hv,he⟩ := hy z
  exact ⟨y,z.val.property ▸ z.property.2,hv,he⟩

end Rectangle
end IndexGeometry.TOP08.CollapseCap
namespace IndexGeometry.TOP08.CollapseCap
open TOP05.Couples P202.Cellular ThomFamily FibreEvaluationSpec SectionModel
open CollapseDualitySpec CollapseOrientationSpec CollapseComparison
open CategoryTheory CellPages.SectionIncidence
universe u
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {X U V : TopCat.{u}} {p : C(U,X)} {q : C(V,X)} {k l n : ℕ}
namespace Rectangle
open JointGeometry.Spectra.Specs CellPages
open scoped Classical unitInterval
variable {W : TopCat.{u}} {ι d₁ d₂ : C(W,X)}
    {H : ι.Homotopy d₁} {K : ι.Homotopy d₂} {D E : Sectioned X}
    (T : Travel H K D E)

variable [CWStructure X] [Finite (Σ i, Cell X i)] {r N : ℤ}
    (s : PartialMap D E r)

/-- The forward leg may be taken before the strict layer map. -/
lemma separated (hc : productSkeleton d₁ d₂ N)
    {f : BasedMap (rebase ι D).reduced (layerSpace E N r)}
    (hf : T.formula N r s f)
    {g : BasedMap (rebase d₂ D).reduced (layerSpace E N r)}
    (hg : Computes T s N g) (z : (rebase ι D).total) :
    f ((rebase ι D).collapse z) =
      g ((rebase d₂ D).collapse ((first T).map z)) := by
  have h : z ∈ rectangle (rebase ι D) d₁ d₂ N r ∪ old (rebase ι D) d₁ d₂ N r := by
    rw [rectangleCover _ _ _ _ _ hc]
    exact Set.mem_univ _
  rcases h with h|h
  · obtain ⟨v,y,w,b,hv,hy,hw,hb,ef⟩ := hf.2 ⟨z,h⟩
    obtain ⟨b',e,hb',eg⟩ := hg.2 ⟨(first T).map z,h⟩
    refine ef.trans ((congrArg (insertLayer E N r) ?_).trans eg.symm)
    apply Subtype.ext
    refine hb.trans ((congrArg (fun w => T.out (1,w)) ?_).trans hb'.symm)
    apply Subtype.ext
    refine hw.trans (congrArg (fun y => (z.val.1,T.back y)) ?_)
    apply Subtype.ext
    refine hy.trans (congrArg (fun a => ((1,z.val.1),(s.map a).val)) ?_)
    exact Subtype.ext hv
  · exact (hf.1 z h).trans (hg.1 _ h).symm
end Rectangle

namespace RectangleSpec
open CellPages FibreStableCone JointGeometry.Spectra.Specs FibreEvaluation
open scoped Classical unitInterval
section
variable [CWStructure X] [Finite (Σ j, Cell X j)]
  {a : classes (bare p l) (n+k+l)} (G : Geometric p q k l n a)
  {j d : ℕ} (u : CellAt X j) (t : CellAt X d)

lemma labelCompact : CompactSpace (Label G u t) ∧ T2Space (Label G u t) := by
  letI : CompactSpace (sk X n) := Encoding.compactSkeleton X n
  letI : T2Space (sk X n) := inferInstanceAs (T2Space (skeleton X n))
  letI : CompactSpace (disk.{u} j) := inferInstanceAs (CompactSpace (ULift.{u} (Disk j)))
  letI : CompactSpace (disk.{u} d) := inferInstanceAs (CompactSpace (ULift.{u} (Disk d)))
  letI : T2Space (disk.{u} j) := inferInstanceAs (T2Space (ULift.{u} (Disk j)))
  letI : T2Space (disk.{u} d) := inferInstanceAs (T2Space (ULift.{u} (Disk d)))
  let A : Set (sk X n × disk j × disk d) :=
    {z | G.model.d₂ z.1 = chart j u z.2.1 ∧ G.model.d₁ z.1 = chart d t z.2.2}
  have h : IsClosed A :=
    (isClosed_eq (G.model.d₂.continuous.comp continuous_fst)
      ((chart j u).continuous.comp continuous_snd.fst)).inter
    (isClosed_eq (G.model.d₁.continuous.comp continuous_fst)
      ((chart d t).continuous.comp continuous_snd.snd))
  exact ⟨isCompact_iff_compactSpace.mp h.isCompact,inferInstanceAs (T2Space A)⟩
end

section
variable {Y : TopCat.{u}} {f g : C(Y,X)} {D : Sectioned X} {K : f.Homotopy g}
  (B : Motion (inward K) D)

def backAt : Maps (rebase g D) (rebase f D) where
  map := ⟨fun z => ⟨(z.val.1,B.move ⟨((1,z.val.1),z.val.2),
    (K.apply_one _).trans z.property⟩),(B.proj ⟨((1,z.val.1),z.val.2),(K.apply_one _).trans z.property⟩).symm⟩,
    (continuous_subtype_val.fst.prodMk (B.move.continuous.comp
      (((continuous_const.prodMk continuous_subtype_val.fst).prodMk
        continuous_subtype_val.snd).subtype_mk _))).subtype_mk _⟩
  «over» _ := rfl
  based y := by
    apply Subtype.ext
    refine Prod.ext rfl ?_
    refine (congrArg B.move ?_).trans (B.sec (1,y))
    exact Subtype.ext (Prod.ext rfl (congrArg D.sec (K.apply_one y).symm))
  vanishes _ h := h.elim

/-- At time t travel out to K(t) and then back to the starting fibre. -/
lemma shorten (A : Leg D K) : Track (ident _) (comp (backAt B) A.finish) := by
  let w : C(I × (rebase f D).total,Graph (follow K) D.proj) :=
    ⟨fun z => ⟨((z.1,z.2.val.1),A.run z),(A.along _ _).symm⟩,
      ((continuous_fst.prodMk continuous_snd.subtype_val.fst).prodMk A.run.continuous).subtype_mk _⟩
  refine ⟨⟨fun z => ⟨(z.2.val.1,B.move (w z)),(B.proj (w z)).symm⟩,
    (continuous_snd.subtype_val.fst.prodMk (B.move.continuous.comp w.continuous)).subtype_mk _⟩,
    ?_,fun _ => rfl,fun _ _ => rfl,?_,fun _ _ h => h.elim⟩
  · intro z
    exact Subtype.ext (Prod.ext rfl ((B.fixed (w (0,z)) rfl).trans (A.start z)))
  · intro t y
    apply Subtype.ext
    refine Prod.ext rfl ?_
    refine (congrArg B.move ?_).trans (B.sec (t,y))
    exact Subtype.ext (Prod.ext rfl (A.axis t y))

/-- Feed a reverse lift at time t into the return motion at time 1-t. -/
lemma reverseLeg (A : Leg D K.symm) : Track (backAt B) A.finish := by
  let w : C(I × (rebase g D).total,Graph (follow K) D.proj) :=
    ⟨fun z => ⟨((σ z.1,z.2.val.1),A.run z),(A.along _ _).symm⟩,
      (((unitInterval.continuous_symm.comp continuous_fst).prodMk
        continuous_snd.subtype_val.fst).prodMk A.run.continuous).subtype_mk _⟩
  refine ⟨⟨fun z => ⟨(z.2.val.1,B.move (w z)),(B.proj (w z)).symm⟩,
    (continuous_snd.subtype_val.fst.prodMk (B.move.continuous.comp w.continuous)).subtype_mk _⟩,
    ?_,?_,fun _ _ => rfl,?_,fun _ _ h => h.elim⟩
  · intro z
    apply Subtype.ext
    refine Prod.ext rfl ?_
    apply congrArg B.move
    exact Subtype.ext (Prod.ext (Prod.ext (by exact unitInterval.symm_zero) rfl) (A.start z))
  · intro z
    exact Subtype.ext (Prod.ext rfl (B.fixed (w (1,z)) unitInterval.symm_one))
  · intro t y
    apply Subtype.ext
    refine Prod.ext rfl ?_
    refine (congrArg B.move ?_).trans (B.sec (σ t,y))
    exact Subtype.ext (Prod.ext rfl (A.axis t y))

variable [LocallyCompactSpace Y]
lemma inverseLeg (h : Mobile D) (A : Leg D K) (C : Leg D K.symm) :
    Track (comp C.finish A.finish) (ident _) := by
  letI : LocallyCompactSpace (CollapseComparison.cylinder Y) :=
    inferInstanceAs (LocallyCompactSpace (I × Y))
  let B := (h (inward K)).some
  have b := Puppe.pre_track A.finish (reverseLeg B C)
  exact track_iff.mpr (((track_iff.mp (shorten B A)).trans (track_iff.mp b)).symm)

def legOfMobile (h : Mobile D) (K : f.Homotopy g) : Leg D K :=
  let T := (Transport.exists_of_mobile h h K K).some.travel
  ⟨T.forward,T.start,T.along,T.axis⟩

def frameOfMobile {j : ℕ} [CWStructure X] (h : Mobile D) {u : CellAt X j} {x : X}
    (H : (chart j u).Homotopy (.const _ x)) : Frame D u x H := by
  letI : LocallyCompactSpace (disk.{u} j) :=
    inferInstanceAs (LocallyCompactSpace (ULift.{u} (Disk j)))
  let A := legOfMobile h H
  let C := legOfMobile h H.symm
  refine ⟨A,C,inverseLeg h A C,?_⟩
  have aux := inverseLeg h C (legOfMobile h H.symm.symm)
  rw [ContinuousMap.Homotopy.symm_symm] at aux
  exact aux
end

section
variable {Y : TopCat.{u}} [LocallyCompactSpace Y] {f g : C(Y,X)}
  {D : Sectioned X} {K : f.Homotopy g}

lemma uniqueLeg (h : Mobile D) (A C : Leg D K) : Track A.finish C.finish := by
  let B := legOfMobile h K.symm
  have e : Track (comp A.finish B.finish) (ident _) := by
    have aux : ∀ L : Leg D K.symm.symm, Track (comp L.finish B.finish) (ident _) :=
      fun L => inverseLeg h B L
    rw [ContinuousMap.Homotopy.symm_symm] at aux
    exact aux A
  have h₁ := Towers.post_track (Set.Subset.refl ∅) A.finish (inverseLeg h C B)
  have h₂ := Puppe.pre_track C.finish e
  exact track_iff.mpr ((track_iff.mp h₁).symm.trans (track_iff.mp h₂))

variable {g' : C(Y,X)} {H : f.Homotopy g'} {E : Sectioned X}
  (T : Travel H K D E)

def backMotion : Motion (inward K) E where
  move := T.back
  proj := T.overBack
  sec y := T.axisBack _ rfl
  fixed := T.startBack

lemma compareForward (h : Mobile D) (C : Leg D K) :
    Track (Rectangle.first T) C.finish :=
  uniqueLeg h ⟨T.forward,T.start,T.along,T.axis⟩ C

lemma compareBack (C : Leg E K.symm) :
    Track (backAt (backMotion T)) C.finish := reverseLeg _ C

lemma compareOut (h : Mobile E) (C : Leg E H) :
    Track (Leg.finish (K := H) (D := E) ⟨T.out,T.startOut,T.overOut,T.axisOut⟩) C.finish :=
  uniqueLeg h _ C
end

end RectangleSpec

section
open CellPages FibreStableCone
variable [CWStructure X] [Finite (Σ j, Cell X j)]
  {a : classes (bare p l) (n+k+l)} {G : Geometric p q k l n a} {r i : ℤ}
  {R : RectangleSpec.RectangleModel G r i}

/-- Factor the actual projected representative. The incoming map on the sphere is f after the reindexed supported lift. -/
lemma projectedFactor (hR : RectangleSpec.Factors R) (hs : r ≤ n) :
    ∃ N : ℕ, ∀ {x : G.S.C.E r i} (E : Evaluation G r i x), N ≤ E.m →
      ∀ (u : CellAt X r.toNat) (t : CellAt X ((n:ℤ)-r).toNat),
      Input.concentrated u E.sectionMap →
      ∃ (f : Maps (RectangleSpec.LSource p l n i E.m) (RectangleSpec.M G i E.m u t))
        (g : Maps (RectangleSpec.M G i E.m u t) (stage (projectedTarget q k n r i) E.m)),
        RectangleSpec.incoming R u t f ∧ RectangleSpec.outgoing R u t E.sectionMap g ∧
        Track (comp (G.O.liftMap (Cut.proj (q := q) (k := k) r t i (by omega)) E.m)
          (renameMap (liftSphere (n+k+l) (-i).toNat E.m) rfl (comp E.output E.collapseMap)))
          (comp g (comp f (renameMap (liftSphere (n+k+l) (-i).toNat E.m) rfl E.collapseMap))) := by
  obtain ⟨N,hN⟩ := hR
  refine ⟨N,?_⟩
  intro x E hm u t hc
  obtain ⟨_,_,f,hf,ht⟩ := hN E.m hm u t
  obtain ⟨g,hg,h⟩ := ht E.sectionMap hc
  refine ⟨f,g,hf,hg,?_⟩
  have aux := h x (Input.asSpec E) rfl rfl (Input.slice E t (by omega))
    (Cut.evaluate t (by omega) E)
  rw [rename_comp _ rfl rfl,rename_comp _ rfl rfl] at aux
  rw [rename_comp _ rfl rfl]
  exact aux
end

namespace RectangleSpec
open CellPages FibreStableCone JointGeometry.Spectra.Specs FibreEvaluation
open scoped Classical unitInterval
section
variable [T2Space X] {x : X} {D : Sectioned X} {E : Sectioned (disk.{u} 0)}
  {B : Sectioned pt.{u}}
  (e : Change (show C(disk.{u} 0,X) from .const _ x) D E)
  (T : DiskModel.Triv E B)

abbrev origin : disk.{u} 0 := ULift.up (LocalSpec.centre 0)

def readSite : Maps (site D x) B where
  map := ⟨fun z => T.read (e.up ⟨(origin,z.val.2),z.property⟩),
    T.read.continuous.comp (e.up.continuous.comp
      ((continuous_const.prodMk continuous_subtype_val.snd).subtype_mk _))⟩
  «over» _ := Subsingleton.elim _ _
  based y := (congrArg T.read (e.up_sec origin)).trans (T.sec _)
  vanishes _ h := h.elim

def writeSite : Maps B (site D x) where
  map := ⟨fun z => ⟨(.unit,e.down (T.write (origin,z))),(e.proj _).symm⟩,
    (continuous_const.prodMk (e.down.continuous.comp (T.write.continuous.comp
      (continuous_const.prodMk continuous_id)))).subtype_mk _⟩
  «over» _ := Subsingleton.elim _ _
  based y := Subtype.ext (Prod.ext (Subsingleton.elim _ _)
    ((congrArg e.down (T.axis origin)).trans (e.sec _)))
  vanishes _ h := h.elim

lemma siteLeft (z) : (writeSite e T).map ((readSite e T).map z) = z := by
  let w : Graph (show C(disk.{u} 0,X) from .const _ x) D.proj := ⟨(origin,z.val.2),z.property⟩
  apply Subtype.ext
  refine Prod.ext (Subsingleton.elim _ _) ?_
  change e.down (T.write (origin,T.read (e.up w))) = z.val.2
  have h := T.wr (e.up w)
  rw [e.up_proj] at h
  exact (congrArg e.down h).trans (e.down_up w)

lemma siteRight (z) : (readSite e T).map ((writeSite e T).map z) = z := by
  refine Eq.trans ?_ (T.rw' origin z)
  apply congrArg T.read
  refine Eq.trans ?_ (e.up_down (T.write (origin,z)))
  exact congrArg e.up (Subtype.ext (Prod.ext (T.proj origin z).symm rfl))
end

section
variable [CWStructure X] (O : Operations.{u}) (x : X)
    (v : Maps (sphere k) (F p x)) (w : Maps (F p x) (sphere k))
    (hv : Track (comp v w) (ident _)) (hw : Track (comp w v) (ident _))

def reference (l c : ℕ) (hv : Track (comp v w) (ident _))
    (hw : Track (comp w v) (ident _)) : Reference p k l c x := by
  letI : LocallyCompactSpace (disk.{u} 0) :=
    inferInstanceAs (LocallyCompactSpace (ULift.{u} (Disk 0)))
  let f : C(disk.{u} 0,X) := .const _ x
  let e := (sourceChange p f l unitParam).iterate c
  let T := ((DiskCoordinates.withUnit (DiskCoordinates.coneTriv p x 0)).iterate l).iterate c
  let a := readSite e T
  let b := writeSite e T
  let V := O.liftMap (O.liftMap v l) c
  let W := O.liftMap (O.liftMap w l) c
  refine ⟨w,v,hv,hw,comp W a,comp b V,?_,?_,?_⟩
  · have h : Track (comp V W) (ident _) :=
      liftInverse O _ _ (liftInverse O _ _ hv l) c
    have r := Towers.post_track (Set.Subset.refl ∅) b (Puppe.pre_track a h)
    have eq : comp b a = ident _ := extMap (siteLeft e T)
    rw [← eq]
    exact r
  · have h : Track (comp W V) (ident _) :=
      liftInverse O _ _ (liftInverse O _ _ hw l) c
    have eq : comp (comp W a) (comp b V) = comp W V :=
      extMap fun z => congrArg W.map (siteRight e T (V.map z))
    rw [eq]
    exact h
  · intro u t z
    let y := (coneChange p f).down ((DiskCoordinates.coneTriv p x 0).write (origin,v.map z))
    refine ⟨y,?_,(coneChange p f).proj _,?_,?_,?_⟩
    · change e.down (T.write (origin,V.map _)) = _
      unfold V T e sourceChange
      erw [liftWord,liftWord,Column.writeWord,Column.writeWord,Column.downWord,Column.downWord]
      rfl
    · intro s a ha
      unfold y
      rw [ha]
      rfl
    · intro h
      unfold y
      rw [h]
      rfl
    · intro h
      unfold y
      rw [h]
      rfl
end
section
variable [CWStructure X] [ConnectedSpace X] {a : classes (bare p l) (n+k+l)}
  (G : Geometric p q k l n a) (r i : ℤ) (hr : 0 ≤ r) (hs : r ≤ n)
  (hp : Spherical p k) (hq : Spherical q l) (x : X)

lemma orderEq (m : ℕ) (h : r.toNat + ((n:ℤ)-r).toNat = n) :
    stage (stage (normal.{u} k l ((-i).toNat+m)) r.toNat) ((n:ℤ)-r).toNat =
      S n k l i m := by
  unfold S normal sphere
  simp only [DiskModel.stages]
  congr 1
  omega

def changePoint {D E : Sectioned pt.{u}} (e : D = E) : D.total → E.total := by
  subst E
  exact id

lemma changePoint_heq {D E : Sectioned pt.{u}} (e : D = E) (z : D.total) :
    HEq (changePoint e z) z := by subst E; rfl

include hr hs hp hq in
lemma modelWith (v : Maps (sphere k) (F p x)) (w : Maps (F p x) (sphere k))
    (hv : Track (comp v w) (ident _)) (hw : Track (comp w v) (ident _)) :
    ∃ R : RectangleModel G r i, R.base = x ∧ HEq (R.ref 0).fromSphere v ∧ R.charts = DiskCoordinates.standard := by
  let C := DiskCoordinates.standard.{u}
  let P (u : CellAt X r.toNat) := (paths (point _ u) x).some
  let e (m : ℕ) := orderEq (k := k) (l := l) (n := n) r i m (by omega)
  let pack := fun (m : ℕ) (A : disk.{u} r.toNat) (B : disk.{u} ((n:ℤ)-r).toNat)
      (z : (normal.{u} k l ((-i).toNat+m)).total) =>
    changePoint (e m) (atWord (stage (normal k l ((-i).toNat+m)) r.toNat) _ (C.word _ B)
      (atWord (normal k l ((-i).toNat+m)) _ (C.word _ A) z))
  exact ⟨⟨x,C,P,(fun m => reference G.O x v w l _ hv hw),fun _ => rfl,
    (fun m u => frameOfMobile (Mobile.stage (sourceMobile hp.1 l) _)
      ((radial C u).trans (constantPath (P u) _))),
    (fun m u => frameOfMobile (Mobile.stage (Mobile.stage (coneMobile q hq.1) k) _) (radial C u)),
    (fun m t => frameOfMobile (Mobile.stage (Mobile.stage (coneMobile q hq.1) k) _) (radial C t)),
    pack,fun m _ _ _ => changePoint_heq (e m) _⟩,rfl,HEq.rfl,rfl⟩

include hr hs hp hq in
lemma modelExists : ∃ R : RectangleModel G r i, R.base = x := by
  obtain ⟨s,hs'⟩ := modelHomeo.{u} k
  have he : ConeEquiv (atPt (Degree.model.{u} k)) (sphere k) := homeoEquiv s hs'
  obtain ⟨w,v,hv,hw⟩ := DiskModel.chain (fibreModel p k hp x) he
  obtain ⟨R,hR,_⟩ := modelWith G r i hr hs hp hq x v w hv hw
  exact ⟨R,hR⟩
end

section
variable {j d m : ℕ} {Z : TopCat.{u}} {D E : Sectioned pt.{u}}

def labelled (Z : TopCat.{u}) (D : Sectioned pt.{u}) :=
  atPt (parameterSmash (TOP05.Spaces.plus Z) (pointed D))

lemma labelDescend (g : C(Z × D.total,E.total)) (hz : ∀ z, g (z,D.sec .unit) = E.sec .unit) :
    ∃ f : Maps (labelled Z D) E, ∀ z y,
      f.map (smashPair (TOP05.Spaces.plus Z) (pointed D) (.inl z) y) = g (z,y) := by
  let h : C(TOP05.Spaces.plus Z × pointed D,E.total) :=
    ⟨fun w => Sum.elim (fun z => g (z,w.2)) (fun _ => E.sec .unit) w.1,
      ((continuous_sumElim.mpr ⟨g.continuous,continuous_const⟩).comp
        Homeomorph.sumProdDistrib.continuous).congr (by rintro ⟨_|_,_⟩ <;> rfl)⟩
  have e : ∀ w : TOP05.Spaces.plus Z × pointed D,
      w.1 = (TOP05.Spaces.plus Z).point ∨ w.2 = (pointed D).point → h w = E.sec .unit := by
    rintro ⟨z,y⟩ (a|a)
    · change z = _ at a; subst z; rfl
    · change y = _ at a; subst y; cases z with
      | inl z => exact hz z
      | inr => rfl
  exact ⟨⟨⟨Quot.lift h (fun a b hab => (e a hab.1).trans (e b hab.2).symm),
    continuous_quot_lift _ h.continuous⟩,fun _ => rfl,fun _ => rfl,fun _ h => h.elim⟩,
    fun _ _ => rfl⟩

lemma familyExtend [LocallyCompactSpace Z]
    (f : C(Z × disk.{u} j × D.total,E.total))
    (hl : ∀ z x, x ∈ rim j → ∀ y, f (z,x,y) = E.sec .unit)
    (hr : ∀ z x, f (z,x,D.sec .unit) = E.sec .unit) :
    ∃ g : C(Z × (stage D j).total,E.total),
      (∀ z, g (z,(stage D j).sec .unit) = E.sec .unit) ∧
      ∀ z x y, g (z,atWord D j (DiskCoordinates.standard.word j x) y) = f (z,x,y) := by
  let a := (f.comp (⟨Prod.swap,continuous_swap⟩ :
    C((disk.{u} j × D.total) × Z,Z × disk.{u} j × D.total))).curry
  obtain ⟨g,hg,e⟩ := (DiskModel.sphere D j).extend (ContinuousMap.const Z (E.sec .unit)) a
    (fun x h y => ContinuousMap.ext fun z => hl z x h y)
    (fun x => ContinuousMap.ext fun z => hr z x)
  refine ⟨g.uncurry.comp ⟨Prod.swap,continuous_swap⟩,fun z => DFunLike.congr_fun hg z,?_⟩
  intro z x y
  rw [← DiskCoordinates.sphereWord]
  exact DFunLike.congr_fun (e x y) z

lemma doubleExtend [LocallyCompactSpace Z]
    (f : C(Z × disk.{u} j × disk.{u} d × D.total,E.total))
    (hl : ∀ z x, x ∈ rim j → ∀ b y, f (z,x,b,y) = E.sec .unit)
    (hr : ∀ z x b, b ∈ rim d → ∀ y, f (z,x,b,y) = E.sec .unit)
    (ha : ∀ z x b, f (z,x,b,D.sec .unit) = E.sec .unit) :
    ∃ g : C(Z × (stage (stage D j) d).total,E.total),
      (∀ z, g (z,(stage (stage D j) d).sec .unit) = E.sec .unit) ∧
      ∀ z x b y, g (z,atWord (stage D j) d (DiskCoordinates.standard.word d b)
        (atWord D j (DiskCoordinates.standard.word j x) y)) = f (z,x,b,y) := by
  let W := TopCat.of (Z × disk.{u} d)
  letI : LocallyCompactSpace (disk.{u} d) := inferInstanceAs (LocallyCompactSpace (ULift.{u} (Disk d)))
  letI : LocallyCompactSpace W := inferInstanceAs (LocallyCompactSpace (Z × disk.{u} d))
  let a : C(W × disk.{u} j × D.total,E.total) :=
    ⟨fun w => f (w.1.1,w.2.1,w.1.2,w.2.2),f.continuous.comp
      (continuous_fst.fst.prodMk (continuous_snd.fst.prodMk
        (continuous_fst.snd.prodMk continuous_snd.snd)))⟩
  obtain ⟨g,hg,e⟩ := familyExtend (Z := W) (E := E) (D := D) a
    (fun w x h y => hl w.1 x h w.2 y) (fun w x => ha w.1 x w.2)
  let c : C(Z × disk.{u} d × (stage D j).total,E.total) :=
    ⟨fun w => g ((w.1,w.2.1),w.2.2),g.continuous.comp
      ((continuous_fst.prodMk continuous_snd.fst).prodMk continuous_snd.snd)⟩
  have hc (z : Z) (b : disk d) (hb : b ∈ rim d) (y) : c (z,b,y) = E.sec .unit := by
    rcases (DiskModel.sphere D j).cover y with rfl|⟨x,w,rfl⟩
    · exact hg (z,b)
    rw [DiskCoordinates.sphereWord]
    exact (e (z,b) x w).trans (hr z x b hb w)
  obtain ⟨v,hv,ev⟩ := familyExtend (Z := Z) (D := stage D j) (E := E) c hc (fun z b => hg (z,b))
  exact ⟨v,hv,fun z x b y => (ev z b _).trans (e (z,b) x y)⟩
end

open JointTopology.CellComparison
section
variable [CWStructure X] [Finite (Σ j, Cell X j)] {j d : ℕ}
  {Z Y : Type u} [TopologicalSpace Z] [TopologicalSpace Y]

lemma onePatch (p : C(Z,X)) (hp : ∀ z, p z ∈ skeleton X j)
    (u : CellAt X j) (b : Y) (f : C(NewPatch p j u,Y))
    (hf : ∀ a, a.val.1 ∈ rim j → f a = b) :
    ∃ g : C(Z,Y), (∀ a : NewPatch p j u, g a.val.2 = f a) ∧
      ∀ z, p z ∉ openCell X j u.val → g z = b := by
  let c (v : CellAt X j) : C(NewPatch p j v,Y) :=
    if h : v = u then h.symm ▸ f else .const _ b
  have e : c u = f := by simp [c]
  have h (v) (a : NewPatch p j v) (ha : p a.val.2 ∈ skeleton X (↑j-1)) : c v a = b := by
    by_cases hv : v = u
    · subst v; rw [e]; exact hf _ (oldRim p j u a ha)
    · simp [c,hv]
  obtain ⟨g,go,gn⟩ := glue p j hp (.const _ b) c h
  refine ⟨g,fun a => (gn u a).trans (by rw [e]),?_⟩
  intro z hz
  by_cases ho : p z ∈ skeleton X (↑j-1)
  · exact go ⟨z,ho⟩
  have hn := newDisk (p z) (hp z) ho
  rw [Int.toNat_natCast] at hn
  obtain ⟨v,hv⟩ := hn
  have ne : v ≠ u := by rintro rfl; exact hz hv
  obtain ⟨w,hw⟩ := hv
  exact (gn v ⟨(⟨interiorInclusion j w⟩,z),hw⟩).trans (by simp [c,ne])

lemma notOpenOfOld (u : CellAt X j) {x : X} (h : x ∈ skeleton X (↑j-1)) :
    x ∉ openCell X j u.val := by
  obtain ⟨m,hm,hc⟩ := Set.mem_iUnion₂.mp h
  obtain ⟨v,hv⟩ := Set.mem_iUnion.mp hc
  intro hx
  have eq : (⟨j,u.val⟩ : Σ d, Cell X d) = ⟨m,v⟩ :=
    CWStructure.disjoint_interiors.elim_set (Set.mem_univ _) (Set.mem_univ _) _ hx hv
  have : j = m := congrArg Sigma.fst eq
  omega

lemma lands (u : CellAt X j) (A : disk j) : chart j u A ∈ skeleton X j :=
  by
    obtain ⟨m,hm,hc⟩ := Set.mem_iUnion₂.mp (diskToSkeleton X CWStructure.boundary_lands j u.val A.down).property
    exact Set.mem_iUnion₂.mpr ⟨m,by omega,hc⟩

lemma edgeOld (u : CellAt X j) (A : disk j) (h : A ∈ rim j) :
    chart j u A ∈ skeleton X (↑j-1) :=
  rimOld (chart j u) j u ⟨(A,A),rfl⟩ h

variable {a : classes (bare p l) (n+k+l)} (G : Geometric p q k l n a)
  (u : CellAt X j) (t : CellAt X d) (π : C(Z,sk X n))

abbrev Patch := {w : Label G u t × Z // w.1.val.1 = π w.2}

/-- Glue over the two characteristic disk covers, then extend by the basepoint on the old set. -/
lemma glueLabel (hd : j+d=n) (b : Y) (f : C(Patch G u t π,Y))
    (hf : ∀ w, w.val.1.val.2.1 ∈ rim j ∨ w.val.1.val.2.2 ∈ rim d → f w = b) :
    ∃ g : C(Z,Y), (∀ w : Patch G u t π, g w.val.2 = f w) ∧
      ∀ z, ¬ (G.model.d₂ (π z) ∈ openCell X j u.val ∧
        G.model.d₁ (π z) ∈ openCell X d t.val) → g z = b := by
  let p := G.model.d₂.comp π
  let q := G.model.d₁.comp π
  let A := {z | p z ∈ skeleton X j ∧ q z ∈ skeleton X d}
  let B := {z | p z ∈ skeleton X (↑j-1) ∨ q z ∈ skeleton X (↑d-1)}
  have cover : A ∪ B = Set.univ := by
    apply Set.eq_univ_of_forall
    intro z
    obtain ⟨i,l,hi,hq,hp⟩ := G.model.cellular (π z)
    have mono {a b : ℤ} (hab : a ≤ b) : skeleton X a ⊆ skeleton X b := by
      intro x hx
      obtain ⟨m,hm,hc⟩ := Set.mem_iUnion₂.mp hx
      exact Set.mem_iUnion₂.mpr ⟨m,hm.trans hab,hc⟩
    by_cases v : l ≤ (j:ℤ)-1
    · exact .inr (.inl (mono v hp))
    by_cases w : i ≤ (d:ℤ)-1
    · exact .inr (.inr (mono w hq))
    exact .inl ⟨mono (by omega) hp,mono (by omega) hq⟩
  let P : C(A,X) := p.comp ⟨Subtype.val,continuous_subtype_val⟩
  let Q : C(NewPatch P j u,X) :=
    ⟨fun z => q z.val.2.val,q.continuous.comp continuous_subtype_val.snd.subtype_val⟩
  let L : C(NewPatch Q d t,Patch G u t π) :=
    ⟨fun z => ⟨(⟨(π z.val.2.val.2.val,z.val.2.val.1,z.val.1),
      z.val.2.property.symm,z.property.symm⟩,z.val.2.val.2.val),rfl⟩, by
        have h := continuous_subtype_val (p := fun w : disk d × NewPatch P j u =>
          chart d t w.1 = Q w.2)
        have k := h.snd.subtype_val.snd.subtype_val
        exact ((((π.continuous.comp k).prodMk
          (h.snd.subtype_val.fst.prodMk h.fst)).subtype_mk _).prodMk k).subtype_mk _⟩
  obtain ⟨v,hv,ev⟩ := onePatch Q (fun z => z.val.2.property.2) t b (f.comp L)
    (fun z h => hf (L z) (.inr h))
  have zero (z : NewPatch P j u) (hz : z.val.1 ∈ rim j) : v z = b := by
    by_cases h : Q z ∈ openCell X d t.val
    · obtain ⟨w,hw⟩ := h
      let a : NewPatch Q d t := ⟨(⟨interiorInclusion d w⟩,z),hw⟩
      exact (hv a).trans (hf (L a) (.inl hz))
    exact ev z h
  obtain ⟨w,hw,ew⟩ := onePatch P (fun z => z.property.1) u b v zero
  let g (z : Z) := if h : z ∈ A then w ⟨z,h⟩ else b
  have ga (z : A) : g z.val = w z := dite_eq_left z.property
  have off (z : Z) (h : ¬ (p z ∈ openCell X j u.val ∧ q z ∈ openCell X d t.val)) :
      g z = b := by
    by_cases ha : z ∈ A
    · refine (ga ⟨z,ha⟩).trans ?_
      by_cases hv : p z ∈ openCell X j u.val
      · have ne := fun hq => h ⟨hv,hq⟩
        obtain ⟨y,hy⟩ := hv
        let a : NewPatch P j u := ⟨(⟨interiorInclusion j y⟩,⟨z,ha⟩),hy⟩
        exact (hw a).trans (ev a ne)
      exact ew _ hv
    exact dite_eq_right ha
  have cont : Continuous g := by
    have ca : ContinuousOn g A := continuousOn_iff_continuous_domRestrict.mpr
      (w.continuous.congr fun z => (ga z).symm)
    have cb : ContinuousOn g B := continuousOn_const.congr fun z hz =>
      off z (fun e => Or.elim hz (fun h => notOpenOfOld u h e.1) (fun h => notOpenOfOld t h e.2))
    have c₁ := fun r => (FibreFilteredPairing.closedSkeleton X r).preimage p.continuous
    have c₂ := fun r => (FibreFilteredPairing.closedSkeleton X r).preimage q.continuous
    apply continuousOn_univ.mp
    rw [← cover]
    exact ca.union_of_isClosed cb ((c₁ _).inter (c₂ _)) ((c₁ _).union (c₂ _))
  refine ⟨⟨g,cont⟩,?_,off⟩
  rintro ⟨⟨⟨⟨x,y,z⟩,hy,hz⟩,a⟩,e⟩
  change x = π a at e
  subst x
  let a' : A := ⟨a,hy.symm ▸ lands u y,hz.symm ▸ lands t z⟩
  let v' : NewPatch P j u := ⟨(y,a'),hy.symm⟩
  exact (ga a').trans ((hw v').trans (hv ⟨(z,v'),hz.symm⟩))
end
section
variable {Y : TopCat.{u}} {D : Sectioned Y} {W : Type u} [TopologicalSpace W] {m : ℕ}
lemma descend (R : Reduction D) (b : W) (f : C((stage D m).total,W))
    (h : ∀ y, f ((stage D m).sec y) = b) :
    ∃ g : C((reducedStage D m).total,W), g ((reducedStage D m).sec .unit) = b ∧
      ∀ z, g (R.e m ((stage D m).collapse z)) = f z := by
  let F := Sum.elim f (fun _ : PUnit.{u+1} => b)
  have e : ∀ a b, (stage D m).SectionRel a b → F a = F b := by
    intro a b hab
    cases hab with
    | sectionPt y => exact h y
  let g : C((stage D m).reduced,W) := ⟨Quot.lift F e,
    continuous_quot_lift _ (f.continuous.sumElim continuous_const)⟩
  refine ⟨g.comp ⟨(R.e m).symm,(R.e m).symm.continuous⟩,?_,?_⟩
  · rw [← R.based]
    exact congrArg g ((R.e m).symm_apply_apply _)
  · exact fun z => congrArg g ((R.e m).symm_apply_apply _)
end

section
variable [CWStructure X] {D : Sectioned X} {j : ℕ} {u : CellAt X j} {x : X}
    {K : (chart j u).Homotopy (.const _ x)} (F : Frame D u x K)

lemma getAxis (A : disk j) (z : D.total) (h : chart j u A = D.proj z)
    (hz : z = D.sec (chart j u A)) : F.get A z h = (site D x).sec .unit := by
  subst z
  exact Subtype.ext (Prod.ext rfl (congrArg (fun z => z.val.2) (F.read.finish.based A)))

lemma putAxis (A : disk j) : F.put A ((site D x).sec .unit) = D.sec (chart j u A) :=
  congrArg (fun z => z.val.2) (F.write.finish.based A)

lemma putProj (A : disk j) (z : (site D x).total) : D.proj (F.put A z) = chart j u A :=
  (F.write.finish.map ⟨(A,z.val.2),z.property⟩).property.symm

variable {Z : Type u} [TopologicalSpace Z]
lemma getCont {A : Z → disk j} {z : Z → D.total} (ha : Continuous A) (hz : Continuous z)
    (h : ∀ w, chart j u (A w) = D.proj (z w)) :
    Continuous (fun w => F.get (A w) (z w) (h w)) :=
  (continuous_const.prodMk (F.read.finish.map.continuous.comp
    ((ha.prodMk hz).subtype_mk h)).subtype_val.snd).subtype_mk _

lemma putCont {A : Z → disk j} {z : Z → (site D x).total} (ha : Continuous A) (hz : Continuous z) :
    Continuous (fun w => F.put (A w) (z w)) :=
  (F.write.finish.map.continuous.comp ((ha.prodMk hz.subtype_val.snd).subtype_mk _)).subtype_val.snd
end

section
variable [CWStructure X] [Finite (Σ j, Cell X j)] {a : classes (bare p l) (n+k+l)}
    (G : Geometric p q k l n a) (i : ℤ) (m : ℕ)

abbrev Raw (p : C(U,X)) (l n : ℕ) (i : ℤ) (m : ℕ) :=
  stage (liftSource p l n) ((-i).toNat+m)

def startPoint : Maps (Raw p l n i m) (rebase G.model.d₂ (domain p l ((-i).toNat+m))) :=
  let f := CollapseComparison.inclusion X n
  let D := source p l unitParam
  let c := (-i).toNat+m
  let b : Maps (Raw p l n i m) (rebase f (domain p l c)) :=
    ⟨⟨changedInput f D c,((Raw p l n i m).proj.continuous.prodMk
      ((rebaseChange f D).forget.iterate c).val.continuous).subtype_mk _⟩,
      fun _ => rfl,fun y => Subtype.ext (Prod.ext ((Raw p l n i m).law y)
        (((rebaseChange f D).forget.iterate c).sec y)),fun _ h => h.elim⟩
  comp (Rectangle.first (G.model.transport.run c (i.toNat+m))) b

variable {G i m} {r : ℤ} (R : RectangleModel G r i)
  (u : CellAt X r.toNat) (t : CellAt X ((n:ℤ)-r).toNat)

abbrev Sheet (i : ℤ) (m : ℕ) := Patch G u t (Raw p l n i m).proj

def entry (z : Sheet (G := G) u t i m) :
    (rebase (chart _ u) (domain p l ((-i).toNat+m))).total :=
  ⟨(z.val.1.val.2.1,((startPoint G i m).map z.val.2).val.2),
    z.val.1.property.1.symm.trans ((congrArg G.model.d₂ z.property).trans
      ((startPoint G i m).map z.val.2).property)⟩

lemma entryCont : Continuous (entry (G := G) (i := i) (m := m) u t) :=
  (continuous_subtype_val.fst.subtype_val.snd.fst.prodMk
    ((startPoint G i m).map.continuous.comp continuous_subtype_val.snd).subtype_val.snd).subtype_mk _

lemma entryAxis (z : Sheet (G := G) u t i m) (x : sk X n)
    (h : z.val.2 = (Raw p l n i m).sec x) :
    entry u t z = (rebase (chart _ u) (domain p l ((-i).toNat+m))).sec z.val.1.val.2.1 := by
  apply Subtype.ext
  refine Prod.ext rfl ?_
  have e := (congrArg (startPoint G i m).map h).trans ((startPoint G i m).based x)
  have hx := z.property.trans ((congrArg (Raw p l n i m).proj h).trans ((Raw p l n i m).law x))
  exact (congrArg (fun y => y.val.2) e).trans (congrArg (domain p l ((-i).toNat+m)).sec
    ((congrArg G.model.d₂ hx.symm).trans z.val.1.property.1))

lemma packEq (hc : R.charts = DiskCoordinates.standard) (hr : 0 ≤ r) (hs : r ≤ n)
    (A B z) :
    R.pack m A B z = changePoint (orderEq (k := k) (l := l) (n := n) r i m (by omega))
      ((DiskModel.sphere (stage (normal k l ((-i).toNat+m)) r.toNat) ((n:ℤ)-r).toNat).pair
        (B,(DiskModel.sphere (normal k l ((-i).toNat+m)) r.toNat).pair (A,z))) := by
  have h := R.order m A B z
  rw [hc] at h
  rw [DiskCoordinates.sphereWord,DiskCoordinates.sphereWord]
  exact eq_of_heq (h.trans (changePoint_heq _ _).symm)

lemma changeAxis {D E : Sectioned pt.{u}} (h : D = E) : changePoint h (D.sec .unit) = E.sec .unit := by
  subst E; rfl

lemma changeCont {D E : Sectioned pt.{u}} (h : D = E) : Continuous (changePoint h) := by
  subst E; exact continuous_id

lemma tagAxis (Z : Label G u t) : tag (i := i) (m := m) u t Z ((S n k l i m).sec .unit) =
    (M G i m u t).sec .unit := Quot.sound ⟨.inr rfl,.inr rfl⟩

/-- The incoming map depends on the geometry alone. It is defined before precomposition with a supported lift. -/
lemma incomingExists (hc : R.charts = DiskCoordinates.standard) (hr : 0 ≤ r) (hs : r ≤ n) (m : ℕ) :
    ∃ f : Maps (LSource p l n i m) (M G i m u t), incoming R u t f := by
  let W := Sheet (G := G) u t i m
  let D := domain p l ((-i).toNat+m)
  let F := R.input m u
  let read (z : W) := (R.ref m).read.map (F.get z.val.1.val.2.1
    (entry u t z).val.2 (entry u t z).property)
  have cr : Continuous read := (R.ref m).read.map.continuous.comp
    (getCont F continuous_subtype_val.fst.subtype_val.snd.fst
      (entryCont u t).subtype_val.snd _)
  let v (z : W) := R.pack m z.val.1.val.2.1 z.val.1.val.2.2 (read z)
  have cv : Continuous v := by
    unfold v
    simp only [packEq R hc hr hs]
    exact (changeCont _).comp ((DiskModel.sphere _ _).pair.continuous.comp
      (continuous_subtype_val.fst.subtype_val.snd.snd.prodMk
        ((DiskModel.sphere _ _).pair.continuous.comp
          (continuous_subtype_val.fst.subtype_val.snd.fst.prodMk cr))))
  let a : C(W,(M G i m u t).total) :=
    ⟨fun z => tag u t z.val.1 (v z),continuous_quot_mk.comp
      ((continuous_inl.comp continuous_subtype_val.fst).prodMk cv)⟩
  have zero (z : W) (hz : z.val.1.val.2.1 ∈ rim r.toNat ∨
      z.val.1.val.2.2 ∈ rim ((n:ℤ)-r).toNat ∨ read z = (normal k l ((-i).toNat+m)).sec .unit) :
      a z = (M G i m u t).sec .unit := by
    refine (congrArg (tag (i := i) (m := m) u t z.val.1) ?_).trans (tagAxis u t _)
    change v z = _
    unfold v
    rw [packEq R hc hr hs]
    rcases hz with h|h|h
    · rw [DiskModel.Smash.left _ _ h,DiskModel.Smash.right]
      exact changeAxis _
    · rw [DiskModel.Smash.left _ _ h]; exact changeAxis _
    · rw [h]
      exact (congrArg (changePoint _) ((congrArg (fun y => (DiskModel.sphere _ _).pair
        (z.val.1.val.2.2,y)) (DiskModel.Smash.right _ _)).trans
          (DiskModel.Smash.right _ _))).trans (changeAxis _)
  obtain ⟨g,hg,ho⟩ := glueLabel G u t (Raw p l n i m).proj (by omega)
    ((M G i m u t).sec .unit) a (fun z h => zero z (h.imp_right Or.inl))
  have gz (x) : g ((Raw p l n i m).sec x) = (M G i m u t).sec .unit := by
    let y := (Raw p l n i m).sec x
    by_cases h : G.model.d₂ ((Raw p l n i m).proj y) ∈ openCell X r.toNat u.val ∧
        G.model.d₁ ((Raw p l n i m).proj y) ∈ openCell X ((n:ℤ)-r).toNat t.val
    · obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := h
      let z : W := ⟨(⟨(_,⟨interiorInclusion _ a⟩,⟨interiorInclusion _ b⟩),ha.symm,hb.symm⟩,y),rfl⟩
      refine (hg z).trans (zero z (.inr (.inr ?_)))
      exact (congrArg (R.ref m).read.map (getAxis F _ _ _ (congrArg (fun w => w.val.2)
        (entryAxis u t z x rfl)))).trans ((R.ref m).read.based .unit)
    exact ho y h
  obtain ⟨f,hf,ef⟩ := descend (m := (-i).toNat+m) G.model.lift.reduction _ g gz
  refine ⟨⟨f,fun _ => rfl,fun _ => hf,fun _ h => h.elim⟩,?_⟩
  intro z k y b
  refine ⟨fun hn => (ef z).trans (ho z hn),?_⟩
  intro Z hZ
  let w : W := ⟨(Z,z),hZ⟩
  exact ⟨(entry u t w).property,(ef z).trans (hg w)⟩
end
section
variable [CWStructure X] {D E : Sectioned X} {j : ℕ} {u : CellAt X j} {x : X}
  {K : (chart j u).Homotopy (.const _ x)}
  {Y : Type u} [TopologicalSpace Y]

abbrev Slot (D : Sectioned X) (u : CellAt X j) (A : disk j) :=
  {z : D.total // chart j u A = D.proj z}
def axis (D : Sectioned X) (u : CellAt X j) (A : disk j) : Slot D u A :=
  ⟨D.sec (chart _ u A),(D.law _).symm⟩

def move (F : Frame D u x K) (B : disk j) {A : disk j} (y : Slot D u A) : Slot D u B :=
  ⟨F.put B (F.get A y.val y.property),(putProj _ _ _).symm⟩

lemma moveAxis (F : Frame D u x K) (B A : disk j) : move F B (axis D u A) = axis D u B := by
  apply Subtype.ext
  change F.put B (F.get A _ _) = _
  erw [getAxis F A (axis D u A).val _ rfl,putAxis]
  rfl

lemma moveCont (F : Frame D u x K) {A B : Y → disk j} {y : ∀ w, Slot D u (A w)}
    (a : Continuous A) (b : Continuous B) (h : Continuous fun w => (y w).val) :
    Continuous fun w => (move F (B w) (y w)).val :=
  putCont F b (getCont F a h (fun w => (y w).property))

variable [Finite (Σ j, Cell X j)] {r : ℤ} (e : r = ↑j)

def restrictSlot (e : r = ↑j) {A : disk j} (z : Slot D u A) :
    (restrict D (skeleton X r)).total := ⟨z.val,by rw [← z.property,e]; exact lands u A⟩

def applySlot (e : r = ↑j) (s : PartialMap D E r) {A : disk j} (z : Slot D u A) : Slot E u A :=
  ⟨(s.map (restrictSlot e z)).val,z.property.trans (congrArg Subtype.val (s.over (restrictSlot e z))).symm⟩

lemma applyAxis (s : PartialMap D E r) (A : disk j) :
    applySlot e s (axis D u A) = axis E u A := by
  apply Subtype.ext
  exact congrArg (fun z => z.val) (s.based ⟨chart _ u A,by rw [e]; exact lands u A⟩)

lemma applyRim (s : PartialMap D E r) {A : disk j} (z : Slot D u A) (h : A ∈ rim j) :
    applySlot e s z = axis E u A := by
  apply Subtype.ext
  have hz : D.proj z.val ∈ skeleton X (r-1) := by rw [← z.property,e]; exact edgeOld u A h
  exact (congrArg Subtype.val (s.vanishes (restrictSlot e z) hz)).trans
    (congrArg E.sec z.property.symm)

lemma applyCont (s : PartialMap D E r) {A : Y → disk j} {y : ∀ w, Slot D u (A w)}
    (h : Continuous fun w => (y w).val) :
    Continuous fun w => (applySlot e s (y w)).val :=
  (s.map.continuous.comp (h.subtype_mk _)).subtype_val
end

section
variable [CWStructure X] [Finite (Σ j, Cell X j)] {a : classes (bare p l) (n+k+l)}
  {G : Geometric p q k l n a} {r i : ℤ} {m : ℕ} {j d : ℕ}
  {u : CellAt X j} {t : CellAt X d} {Y : Type u} [TopologicalSpace Y]


def relay (i : ℤ) (m : ℕ) (z : Label G u t)
    (y : Slot (codomain q k (i.toNat+m)) u z.val.2.1) : Slot (codomain q k (i.toNat+m)) t z.val.2.2 :=
  let b : Rectangle.Input G.model.d₂ (codomain q k (i.toNat+m)) := ⟨(z.val.1,y.val),
    y.property.symm.trans z.property.1.symm⟩
  ⟨Rectangle.last (G.model.transport.run ((-i).toNat+m) (i.toNat+m)) b,z.property.2.symm.trans (Rectangle.last_proj (G.model.transport.run ((-i).toNat+m) (i.toNat+m)) b).symm⟩

lemma relayAxis (z : Label G u t) :
    relay i m z (axis (codomain q k (i.toNat+m)) u z.val.2.1) = axis (codomain q k (i.toNat+m)) t z.val.2.2 := by
  apply Subtype.ext
  exact (Rectangle.last_axis (G.model.transport.run ((-i).toNat+m) (i.toNat+m)) _ (congrArg (codomain q k (i.toNat+m)).sec z.property.1.symm)).trans
    (congrArg (codomain q k (i.toNat+m)).sec z.property.2)

lemma relayCont {z : Y → Label G u t} {y : ∀ w, Slot (codomain q k (i.toNat+m)) u (z w).val.2.1}
    (hz : Continuous z) (hy : Continuous fun w => (y w).val) :
    Continuous fun w => (relay i m (z w) (y w)).val :=
  (Rectangle.last (G.model.transport.run ((-i).toNat+m) (i.toNat+m))).continuous.comp ((hz.subtype_val.fst.prodMk hy).subtype_mk _)

def emit (G : Geometric p q k l n a) (r i : ℤ) (m : ℕ) (h : (n:ℤ)-r = ↑d)
    {B : disk d} (y : Slot (codomain q k (i.toNat+m)) t B) : (stage (projectedTarget q k n r i) m).total :=
  (G.model.out r i).reduction m (insertLayer (codomain q k (i.toNat+m)) n r
    ⟨y.val,by rw [← y.property,h]; exact lands t B⟩)

lemma emitZero (h : (n:ℤ)-r = ↑d) {B : disk d} (y : Slot (codomain q k (i.toNat+m)) t B)
    (hy : y = axis (codomain q k (i.toNat+m)) t B ∨ B ∈ rim d) : emit G r i m h y = (stage (projectedTarget q k n r i) m).sec .unit := by
  refine Eq.trans ?_ ((G.model.out r i).based m)
  apply congrArg ((G.model.out r i).reduction m)
  apply Quot.sound
  apply LayerRel.zero
  rcases hy with rfl|hb
  · exact .inr ⟨_,rfl⟩
  · left
    change (codomain q k (i.toNat+m)).proj y.val ∈ _
    rw [← y.property,h]
    exact edgeOld t B hb

lemma emitCont (h : (n:ℤ)-r = ↑d) {B : Y → disk d} {y : ∀ w, Slot (codomain q k (i.toNat+m)) t (B w)}
    (hy : Continuous fun w => (y w).val) : Continuous fun w => emit G r i m h (y w) :=
  ((G.model.out r i).reduction m).continuous.comp
    ((insertLayer (codomain q k (i.toNat+m)) n r).continuous.comp (hy.subtype_mk _))

end
section
variable [CWStructure X] [Finite (Σ j, Cell X j)] {a : classes (bare p l) (n+k+l)}
  {G : Geometric p q k l n a} {r i : ℤ} {m : ℕ} (R : RectangleModel G r i)
  (u : CellAt X r.toNat) (t : CellAt X ((n:ℤ)-r).toNat)

def enter (A : disk r.toNat) (y : (normal k l ((-i).toNat+m)).total) : Slot (domain p l ((-i).toNat+m)) u A :=
  ⟨(R.input m u).put A ((R.ref m).write.map y),(putProj _ _ _).symm⟩

def send (hr : 0 ≤ r) (hs : r ≤ n) (s : strict p q k l r i m)
    (Z : Label G u t) (A : disk r.toNat) (B : disk ((n:ℤ)-r).toNat) (y : (normal k l ((-i).toNat+m)).total) :=
  emit G r i m (by omega) (move (R.rear m t) B (relay i m Z
    (move (R.front m u) Z.val.2.1 (applySlot (by omega) s (enter R u A y)))))

abbrev Parameters (G : Geometric p q k l n a) (i : ℤ) (m : ℕ) :=
  Label G u t × disk.{u} r.toNat × disk.{u} ((n:ℤ)-r).toNat × (normal.{u} k l ((-i).toNat+m)).total

variable (hr : 0 ≤ r) (hs : r ≤ n) (s : strict p q k l r i m)
lemma sendCont : Continuous fun z : Parameters u t G i m =>
    send R u t hr hs s z.1 z.2.1 z.2.2.1 z.2.2.2 := by
  unfold send
  apply emitCont
  apply moveCont
  · exact continuous_fst.subtype_val.snd.snd
  · exact continuous_snd.snd.fst
  apply relayCont continuous_fst
  apply moveCont
  · exact continuous_snd.fst
  · exact continuous_fst.subtype_val.snd.fst
  apply applyCont
  exact putCont (R.input m u) continuous_snd.fst
    ((R.ref m).write.map.continuous.comp continuous_snd.snd.snd)

lemma sendZero (Z A B y)
    (h : A ∈ rim r.toNat ∨ B ∈ rim ((n:ℤ)-r).toNat ∨ y = (normal k l ((-i).toNat+m)).sec .unit) :
    send R u t hr hs s Z A B y = (stage (projectedTarget q k n r i) m).sec .unit := by
  unfold send
  apply emitZero
  by_cases hb : B ∈ rim ((n:ℤ)-r).toNat
  · exact .inr hb
  have e : applySlot (show r = ↑r.toNat by omega) s (enter (m := m) R u A y) = axis (codomain q k (i.toNat+m)) u A := by
    rcases h with h|h|rfl
    · exact applyRim _ _ _ h
    · exact (hb h).elim
    have e : enter (m := m) R u A ((normal k l ((-i).toNat+m)).sec .unit) = axis (domain p l ((-i).toNat+m)) u A := by
      apply Subtype.ext
      exact (congrArg ((R.input m u).put A) ((R.ref m).write.based .unit)).trans (putAxis _ _)
    rw [e,applyAxis]
  rw [e,moveAxis,relayAxis,moveAxis]
  exact .inl rfl

lemma undoPoint {D E : Sectioned pt.{u}} (h : D = E) (z : D.total) :
    changePoint h.symm (changePoint h z) = z := by subst E; rfl

def Sends (g : Maps (M G i m u t) (stage (projectedTarget q k n r i) m)) :=
  ∀ Z A B z, g.map (tag u t Z (R.pack m A B z)) = send R u t hr hs s Z A B z

/-- Descend the two variable disk coordinates while keeping the label fixed. -/
lemma outgoingExists (hc : R.charts = DiskCoordinates.standard) :
    ∃ g : Maps (M G i m u t) (stage (projectedTarget q k n r i) m), Sends R u t hr hs s g := by
  obtain ⟨c,h⟩ := labelCompact G u t
  let f : C(Parameters u t G i m,(stage (projectedTarget q k n r i) m).total) := ⟨_,sendCont R u t hr hs s⟩
  obtain ⟨v,hv,ev⟩ := doubleExtend (Z := Label G u t) (D := (normal k l ((-i).toNat+m))) (E := (stage (projectedTarget q k n r i) m))
    f (fun Z A h B y => sendZero R u t hr hs s Z A B y (.inl h))
    (fun Z A B h y => sendZero R u t hr hs s Z A B y (.inr (.inl h)))
    (fun Z A B => sendZero R u t hr hs s Z A B _ (.inr (.inr rfl)))
  let e := orderEq (k := k) (l := l) (n := n) r i m (by omega)
  let w : C(Label G u t × (S n k l i m).total,(stage (projectedTarget q k n r i) m).total) :=
    ⟨fun a => v (a.1,changePoint e.symm a.2),
      v.continuous.comp (continuous_fst.prodMk ((changeCont _).comp continuous_snd))⟩
  have hw (z) : w (z,(S n k l i m).sec .unit) = (stage (projectedTarget q k n r i) m).sec .unit := by
    change v (_,changePoint _ _) = _
    rw [changeAxis]; exact hv z
  obtain ⟨g,eg⟩ := labelDescend (D := S n k l i m) (E := (stage (projectedTarget q k n r i) m)) w hw
  refine ⟨g,?_⟩
  intro Z A B z
  refine (eg Z (R.pack m A B z)).trans ?_
  change v (Z,changePoint e.symm (R.pack m A B z)) = _
  rw [packEq R hc hr hs,undoPoint,DiskCoordinates.sphereWord,DiskCoordinates.sphereWord]
  exact ev Z A B z

lemma outgoingOfSends {g : Maps (M G i m u t) (stage (projectedTarget q k n r i) m)} (hg : Sends R u t hr hs s g) :
    outgoing R u t s g := by
  intro Z A B z T E y
  let a := enter (m := m) R u A z
  let b := applySlot (show r = ↑r.toNat by omega) s a
  let c := move (R.front m u) Z.val.2.1 b
  let w : Rectangle.Input G.model.d₂ E :=
    ⟨(Z.val.1,c.val),c.property.symm.trans Z.property.1.symm⟩
  let d := relay i m Z c
  let o := move (R.rear m t) B d
  exact ⟨restrictSlot (by omega) a,b.property,Rectangle.graphOne (K := G.model.K) w,
    Rectangle.returnMap T w,d.property,⟨o.val,by rw [← o.property]; have e := lands t B; rw [Int.toNat_of_nonneg (show 0 ≤ (n:ℤ)-r by omega)] at e; exact e⟩,rfl,rfl,rfl,rfl,hg Z A B z⟩
end

section
variable [CWStructure X] {D : Sectioned X} {j : ℕ} {u : CellAt X j} {x : X}
  {K : (chart j u).Homotopy (.const _ x)}

abbrev ChartMap (D : Sectioned X) (u : CellAt X j) :=
  Maps (rebase (chart _ u) D) (rebase (chart _ u) D)

def act (a : ChartMap D u) {A : disk j} (z : Slot D u A) : Slot D u A :=
  let w := a.map ⟨(A,z.val),z.property⟩
  ⟨w.val.2,(congrArg (chart _ u) (a.over ⟨(A,z.val),z.property⟩).symm).trans w.property⟩

lemma actAxis (a : ChartMap D u) (A : disk j) : act a (axis D u A) = axis D u A :=
  Subtype.ext (congrArg (fun y => y.val.2) (a.based A))

lemma actCont {Y : Type u} [TopologicalSpace Y] {F : I → ChartMap D u}
    (hF : Continuous fun z : I × (rebase (chart _ u) D).total => (F z.1).map z.2)
    {τ : Y → I} {A : Y → disk j} {z : ∀ y, Slot D u (A y)}
    (ht : Continuous τ) (ha : Continuous A) (hz : Continuous fun y => (z y).val) :
    Continuous fun y => (act (F (τ y)) (z y)).val :=
  (hF.comp (ht.prodMk ((ha.prodMk hz).subtype_mk _))).subtype_val.snd

def loopMap (F : Frame D u x K) (v : Maps (site D x) (site D x)) : ChartMap D u where
  map := ⟨fun w => ⟨(w.val.1,F.put w.val.1 (v.map (F.get w.val.1 w.val.2 w.property))),
      (putProj _ _ _).symm⟩,
    (continuous_subtype_val.fst.prodMk (putCont F continuous_subtype_val.fst
      (v.map.continuous.comp (getCont F continuous_subtype_val.fst continuous_subtype_val.snd _)))).subtype_mk _⟩
  «over» _ := rfl
  based A := by
    apply Subtype.ext
    refine Prod.ext rfl ?_
    exact (congrArg (F.put A) ((congrArg v.map (getAxis F A _ _ rfl)).trans
      (v.based .unit))).trans (putAxis F A)
  vanishes _ h := h.elim

lemma loopTrack (F : Frame D u x K) {v : Maps (site D x) (site D x)}
    (h : Track v (ident _)) : Track (ident _) (loopMap F v) := by
  obtain ⟨f,h0,h1,hf⟩ := Pinch.asFamily h
  have ht : Track (loopMap F (f 0)) (loopMap F (f 1)) := by
    apply Pinch.familyTrack (fun t => loopMap F (f t))
    exact (continuous_snd.subtype_val.fst.prodMk (putCont F continuous_snd.subtype_val.fst
      (hf.comp (continuous_fst.prodMk (getCont F continuous_snd.subtype_val.fst
        continuous_snd.subtype_val.snd _))))).subtype_mk _
  have e : loopMap F (ident _) = comp F.write.finish F.read.finish := by
    apply extMap
    intro z
    rfl
  rw [h0,h1,e] at ht
  exact track_iff.mpr ((track_iff.mp ht).trans (track_iff.mp F.undo)).symm
end
end RectangleSpec
end IndexGeometry.TOP08.CollapseCap
namespace IndexGeometry.TOP08.CollapseCap
open TOP05.Couples P202.Cellular ThomFamily FibreEvaluationSpec SectionModel
open CollapseDualitySpec CollapseOrientationSpec CollapseComparison
open CategoryTheory CellPages.SectionIncidence
universe u
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {X U V : TopCat.{u}} {p : C(U,X)} {q : C(V,X)} {k l n : ℕ}
namespace RectangleSpec
open CellPages FibreStableCone JointGeometry.Spectra.Specs FibreEvaluation
open scoped Classical unitInterval
section
variable [CWStructure X] [Finite (Σ j, Cell X j)] {a : classes (bare p l) (n+k+l)}
  {G : Geometric p q k l n a} {r i : ℤ} {m : ℕ} (R : RectangleModel G r i)
  (u : CellAt X r.toNat) (t : CellAt X ((n:ℤ)-r).toNat)

def loadSlot (w : Sheet (G := G) u t i m) : Slot (domain p l ((-i).toNat+m)) u w.val.1.val.2.1 :=
  ⟨(entry u t w).val.2,(entry u t w).property⟩

def diagonal (hr : 0 ≤ r) (hs : r ≤ n) (s : strict p q k l r i m)
    (A : ChartMap (domain p l ((-i).toNat+m)) u) (B : ChartMap (codomain q k (i.toNat+m)) u) (C : ChartMap (codomain q k (i.toNat+m)) t)
    (w : Sheet (G := G) u t i m) :=
  emit G r i m (by omega) (act C (relay i m w.val.1
    (act B (applySlot (by omega) s (act A (loadSlot u t w))))))

variable (hr : 0 ≤ r) (hs : r ≤ n) (s : strict p q k l r i m)

lemma diagonalZero (A : ChartMap (domain p l ((-i).toNat+m)) u) (B : ChartMap (codomain q k (i.toNat+m)) u) (C : ChartMap (codomain q k (i.toNat+m)) t)
    (w : Sheet (G := G) u t i m)
    (h : w.val.1.val.2.1 ∈ rim r.toNat ∨ w.val.1.val.2.2 ∈ rim ((n:ℤ)-r).toNat ∨
      ∃ x, w.val.2 = (Raw p l n i m).sec x) :
    diagonal u t hr hs s A B C w = (stage (projectedTarget q k n r i) m).sec .unit := by
  unfold diagonal
  apply emitZero
  by_cases hb : w.val.1.val.2.2 ∈ rim ((n:ℤ)-r).toNat
  · exact .inr hb
  have e : applySlot (show r = ↑r.toNat by omega) s (act A (loadSlot u t w)) =
      axis (codomain q k (i.toNat+m)) u w.val.1.val.2.1 := by
    rcases h with h|h|⟨x,h⟩
    · exact applyRim _ _ _ h
    · exact (hb h).elim
    have el : loadSlot u t w = axis (domain p l ((-i).toNat+m)) u w.val.1.val.2.1 :=
      Subtype.ext (congrArg (fun v => v.val.2) (entryAxis u t w x h))
    rw [el,actAxis,applyAxis]
  rw [e,actAxis,relayAxis,actAxis]
  exact .inl rfl

lemma diagonalCont {A : I → ChartMap (domain p l ((-i).toNat+m)) u} {B : I → ChartMap (codomain q k (i.toNat+m)) u} {C : I → ChartMap (codomain q k (i.toNat+m)) t}
    (hA : Continuous fun z : I × (rebase (chart _ u) (domain p l ((-i).toNat+m))).total => (A z.1).map z.2)
    (hB : Continuous fun z : I × (rebase (chart _ u) (codomain q k (i.toNat+m))).total => (B z.1).map z.2)
    (hC : Continuous fun z : I × (rebase (chart _ t) (codomain q k (i.toNat+m))).total => (C z.1).map z.2) :
    Continuous fun z : Sheet (G := G) u t i m × I =>
      diagonal u t hr hs s (A z.2) (B z.2) (C z.2) z.1 := by
  unfold diagonal
  apply emitCont
  apply actCont hC continuous_snd continuous_fst.subtype_val.fst.subtype_val.snd.snd
  apply relayCont continuous_fst.subtype_val.fst
  apply actCont hB continuous_snd continuous_fst.subtype_val.fst.subtype_val.snd.fst
  apply applyCont
  apply actCont hA continuous_snd continuous_fst.subtype_val.fst.subtype_val.snd.fst
  exact ((entryCont u t).comp continuous_fst).subtype_val.snd


def outside (G : Geometric p q k l n a) (i : ℤ) (m : ℕ) (z : (Raw p l n i m).total) :=
  ¬ (G.model.d₂ ((Raw p l n i m).proj z) ∈ openCell X r.toNat u.val ∧
    G.model.d₁ ((Raw p l n i m).proj z) ∈ openCell X ((n:ℤ)-r).toNat t.val)

def liftAt (G : Geometric p q k l n a) (i : ℤ) (m : ℕ) (z : (Raw p l n i m).total) :=
  G.model.lift.reduction.e ((-i).toNat+m) ((Raw p l n i m).collapse z)

def reads (A : ChartMap (domain p l ((-i).toNat+m)) u) (B : ChartMap (codomain q k (i.toNat+m)) u) (C : ChartMap (codomain q k (i.toNat+m)) t)
    (g : Maps (LSource p l n i m) (stage (projectedTarget q k n r i) m)) : Prop :=
  (∀ z, outside u t G i m z → g.map (liftAt G i m z) = (stage (projectedTarget q k n r i) m).sec .unit) ∧
  ∀ w : Sheet (G := G) u t i m, g.map (liftAt G i m w.val.2) = diagonal u t hr hs s A B C w

lemma coverSheet (z : (Raw p l n i m).total) :
    outside u t G i m z ∨ ∃ w : Sheet (G := G) u t i m, w.val.2 = z := by
  unfold outside
  by_cases h : G.model.d₂ ((Raw p l n i m).proj z) ∈ openCell X r.toNat u.val ∧
      G.model.d₁ ((Raw p l n i m).proj z) ∈ openCell X ((n:ℤ)-r).toNat t.val
  · obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := h
    exact .inr ⟨⟨(⟨(_,⟨interiorInclusion _ a⟩,⟨interiorInclusion _ b⟩),ha.symm,hb.symm⟩,z),rfl⟩,rfl⟩
  exact .inl h

/-- Glue a whole path of values on each sheet. Currying before descent avoids any local compactness assumption on the total space. -/
lemma connect {A : ChartMap (domain p l ((-i).toNat+m)) u} {B : ChartMap (codomain q k (i.toNat+m)) u} {C : ChartMap (codomain q k (i.toNat+m)) t}
    {f g : Maps (LSource p l n i m) (stage (projectedTarget q k n r i) m)}
    (hA : Track (ident _) A) (hB : Track (ident _) B) (hC : Track (ident _) C)
    (hf : reads (G := G) u t hr hs s (ident _) (ident _) (ident _) f)
    (hg : reads (G := G) u t hr hs s A B C g) : Track f g := by
  obtain ⟨α,a0,a1,ha⟩ := Pinch.asFamily hA
  obtain ⟨β,b0,b1,hb⟩ := Pinch.asFamily hB
  obtain ⟨γ,c0,c1,hc⟩ := Pinch.asFamily hC
  let W := Sheet (G := G) u t i m
  let F : C(W × I,(stage (projectedTarget q k n r i) m).total) := ⟨_,diagonalCont (G := G) u t hr hs s ha hb hc⟩
  let b := ContinuousMap.const I ((stage (projectedTarget q k n r i) m).sec .unit)
  obtain ⟨v,hv,ev⟩ := glueLabel G u t (Raw p l n i m).proj (by omega) b F.curry
    (fun w h => ContinuousMap.ext (fun τ =>
      diagonalZero u t hr hs s (α τ) (β τ) (γ τ) w (h.imp_right Or.inl)))
  have vz (x) : v ((Raw p l n i m).sec x) = b := by
    rcases coverSheet (G := G) u t ((Raw p l n i m).sec x) with h|⟨w,hw⟩
    · exact ev _ h
    rw [← hw]
    exact (hv w).trans (ContinuousMap.ext fun τ =>
      diagonalZero u t hr hs s (α τ) (β τ) (γ τ) w (.inr (.inr ⟨x,hw⟩)))
  obtain ⟨H,h0,eh⟩ := descend (m := (-i).toNat+m) G.model.lift.reduction b v vz
  have endpt (τ : I) (k : Maps (LSource p l n i m) (stage (projectedTarget q k n r i) m))
      (hk : reads (G := G) u t hr hs s (α τ) (β τ) (γ τ) k) (z) : H z τ = k.map z := by
    induction z using ReductionMaps.reduced_ind G.model.lift.reduction ((-i).toNat+m) with
    | base => rw [h0,k.based]; rfl
    | mk z =>
      rw [eh]
      rcases coverSheet (G := G) (i := i) (m := m) u t z with h|⟨w,rfl⟩
      · exact (DFunLike.congr_fun (ev z h) τ).trans (hk.1 z h).symm
      exact (DFunLike.congr_fun (hv w) τ).trans (hk.2 w).symm
  exact ⟨H.uncurry.comp ⟨Prod.swap,continuous_swap⟩,endpt 0 f (by rw [a0,b0,c0]; exact hf),
    endpt 1 g (by rw [a1,b1,c1]; exact hg),fun _ _ => rfl,
    fun τ _ => DFunLike.congr_fun h0 τ,fun _ _ h => h.elim⟩

lemma readsComposite {f : Maps (LSource p l n i m) (M G i m u t)}
    {g : Maps (M G i m u t) (stage (projectedTarget q k n r i) m)}
    (hf : incoming R u t f) (hg : Sends R u t hr hs s g) :
    reads (G := G) u t hr hs s (loopMap (R.input m u) (comp (R.ref m).write (R.ref m).read))
      (loopMap (R.front m u) (ident _)) (loopMap (R.rear m t) (ident _)) (comp g f) := by
  constructor
  · intro z hz
    exact (congrArg g.map ((hf z).1 hz)).trans (g.based .unit)
  intro w
  obtain ⟨h,e⟩ := (hf w.val.2).2 w.val.1 w.property
  exact (congrArg g.map e).trans (hg w.val.1 w.val.1.val.2.1 w.val.1.val.2.2 _)

variable {x : G.S.C.E r i} (E : Evaluation G r i x)

lemma actualValue (w : Sheet (G := G) u t i E.m) :
    E.output.map (liftAt G i E.m w.val.2) =
      diagonal u t hr hs E.sectionMap (ident _) (ident _) (ident _) w := by
  let z := changedInput (CollapseComparison.inclusion X n) (source p l unitParam)
    ((-i).toNat+E.m) w.val.2
  have e : w.val.1.val.1 = z.val.1 := w.property
  have h : z ∈ rectangle _ G.model.d₁ G.model.d₂ n r := by
    constructor
    · change G.model.d₁ z.val.1 ∈ _
      rw [← e,w.val.1.property.2]
      have h := lands t w.val.1.val.2.2
      rw [Int.toNat_of_nonneg (show 0 ≤ (n:ℤ)-r by omega)] at h
      exact h
    · change G.model.d₂ z.val.1 ∈ _
      rw [← e,w.val.1.property.1]
      have h := lands u w.val.1.val.2.1
      rw [Int.toNat_of_nonneg hr] at h
      exact h
  obtain ⟨v,y,b,o,hv,hy,hb,ho,hg⟩ := E.rectangle.2 ⟨z,h⟩
  refine (E.value w.val.2).trans ((congrArg ((G.model.out r i).reduction E.m) hg).trans ?_)
  unfold diagonal emit
  apply congrArg ((G.model.out r i).reduction E.m)
  apply congrArg (insertLayer _ _ _)
  apply Subtype.ext
  let T := G.model.transport.run ((-i).toNat+E.m) (i.toNat+E.m)
  refine ho.trans (congrArg (fun b => T.out (1,b)) ?_)
  apply Subtype.ext
  refine hb.trans (Prod.ext e.symm (congrArg T.back ?_))
  apply Subtype.ext
  refine hy.trans (Prod.ext (Prod.ext rfl e.symm) (congrArg (fun v => (E.sectionMap.map v).val) ?_))
  exact Subtype.ext hv


lemma readsActual (hc : concentrated u E.sectionMap)
    (h : Maps (LSource p l n i E.m) (stage (projectedTarget q k n r i) E.m))
    (hh : ∀ z,
      h.map (liftAt G i E.m z) =
        if G.model.d₁ ((Raw p l n i E.m).proj z) ∈ openCell X ((n:ℤ)-r).toNat t.val then
          E.output.map (liftAt G i E.m z) else (stage (projectedTarget q k n r i) E.m).sec .unit) :
    reads (G := G) u t hr hs E.sectionMap (ident _) (ident _) (ident _) h := by
  constructor
  · intro z hz
    rw [hh]
    split
    · rename_i ht
      have e := Input.offSection E.rectangle hc G.model.cellular
        (changedInput (CollapseComparison.inclusion X n)
          (source p l unitParam) ((-i).toNat+E.m) z) (fun hu => hz ⟨hu,ht⟩)
      exact (E.value z).trans ((congrArg ((G.model.out r i).reduction E.m) e).trans
        ((G.model.out r i).based E.m))
    · rfl
  intro w
  rw [hh]
  split
  · exact actualValue u t hr hs E w
  rename_i ho
  have rimB : w.val.1.val.2.2 ∈ rim ((n:ℤ)-r).toNat := by
    let B := w.val.1.val.2.2
    let j := ((n:ℤ)-r).toNat
    let z : NewPatch (chart j t) j t := ⟨(B,B),rfl⟩
    apply oldRim (chart j t) j t z
    by_contra hn
    obtain ⟨a,_,ha⟩ := interiorOfNew (chart j t) j t z hn
    exact ho ⟨a,ha.trans (w.val.1.property.2.symm.trans (congrArg G.model.d₁ w.property))⟩
  exact (diagonalZero u t hr hs E.sectionMap (ident _) (ident _) (ident _) w
    (.inr (.inl rimB))).symm
end

section
variable [CWStructure X] [Finite (Σ j, Cell X j)] {a : classes (bare p l) (n+k+l)}
  {G : Geometric p q k l n a} {r i : ℤ}

/-- At every height, simultaneously undo the three disk excursions and the reference equivalence. -/
lemma factors (R : RectangleModel G r i) (hc : R.charts = DiskCoordinates.standard)
    (hr : 0 ≤ r) (hs : r ≤ n) : Factors R := by
  refine ⟨0,?_⟩
  intro m hm u t
  obtain ⟨c,hc'⟩ := labelCompact G u t
  obtain ⟨f,hf⟩ := incomingExists R u t hc hr hs m
  refine ⟨c,hc',f,hf,?_⟩
  intro s hu
  obtain ⟨g,hg⟩ := outgoingExists R u t hr hs s hc
  refine ⟨g,outgoingOfSends R u t hr hs s hg,?_⟩
  intro x E he
  subst m
  intro es
  change E.sectionMap = s at es
  subst s
  intro h hh
  have h₁ := readsActual u t hr hs E hu h hh
  have h₂ := readsComposite R u t hr hs E.sectionMap hf hg
  have a := loopTrack (R.input E.m u) (R.ref E.m).undo
  have b := loopTrack (R.front E.m u) (v := ident _)
    (track_iff.mpr (.refl _ ⟨(ident _).over,(ident _).based,(ident _).vanishes⟩))
  have c := loopTrack (R.rear E.m t) (v := ident _)
    (track_iff.mpr (.refl _ ⟨(ident _).over,(ident _).based,(ident _).vanishes⟩))
  have hv := connect u t hr hs E.sectionMap a b c h₁ h₂
  exact Shift.relabel_track (liftSphere (n+k+l) (-i).toNat E.m) rfl
    (Puppe.pre_track E.collapseMap hv)
end
end RectangleSpec

open RectangleSpec CellPages in
theorem rectangleMaps : RectangleSpec.existence.{u} := by
  intro X U V _ _ _ p q k l n a hp hq op oq G r i hr hs x
  have build := modelWith G r i hr hs hp hq x
  constructor
  · obtain ⟨s,hs'⟩ := modelHomeo.{u} k
    have he : ConeEquiv (atPt (Degree.model.{u} k)) (sphere k) := homeoEquiv s hs'
    obtain ⟨w,v,hv,hw⟩ := DiskModel.chain (fibreModel p k hp x) he
    obtain ⟨R,hR,_,hc⟩ := build v w hv hw
    exact ⟨R,hR,factors R hc hr hs⟩
  · intro v w hv hw
    obtain ⟨R,hR,e,hc⟩ := build v w hv hw
    exact ⟨R,hR,e,factors R hc hr hs⟩
namespace RectangleSpec
open CellPages FibreStableCone JointGeometry.Spectra.Specs
section
variable [CWStructure X] {a : classes (bare p l) (n+k+l)}
  {G : Geometric p q k l n a} {r i : ℤ} {m j d : ℕ}
  {u : CellAt X r.toNat} {t : CellAt X ((n:ℤ)-r).toNat}

/-- Hold all three label coordinates fixed. The parameters in the sphere still vary. -/
def inclusionAt (i : ℤ) (m : ℕ) (Z : Label G u t) :
    Maps (S n k l i m) (M G i m u t) where
  map := ⟨tag (G := G) (r := r) (i := i) (m := m) u t Z,continuous_quot_mk.comp (continuous_const.prodMk continuous_id)⟩
  «over» _ := rfl
  based _ := Quot.sound ⟨.inr rfl,.inr rfl⟩
  vanishes _ h := h.elim

/-- Forget the label, including when no labels occur. -/
def projection (G : Geometric p q k l n a) (i : ℤ) (m : ℕ)
    (u : CellAt X j) (t : CellAt X d) : Maps (M G i m u t) (S n k l i m) :=
  (labelDescend (Z := Label G u t) (D := S n k l i m) (E := S n k l i m)
    ⟨Prod.snd,continuous_snd⟩ (fun _ => rfl)).choose

lemma projection_tag (Z : Label G u t) (y : (S n k l i m).total) :
    (projection G i m u t).map (tag (G := G) (r := r) (i := i) (m := m) u t Z y) = y :=
  (labelDescend (Z := Label G u t) (D := S n k l i m) (E := S n k l i m)
    ⟨Prod.snd,continuous_snd⟩ (fun _ => rfl)).choose_spec Z y

/-- The input paths can be chosen after the reference equivalence. -/
def withPaths (R : RectangleModel G r i) (hp : Fibration p)
    (P : ∀ v : CellAt X r.toNat, Path (point _ v) R.base) : RectangleModel G r i :=
  { R with
    path := P
    input := fun _ v => frameOfMobile (Mobile.stage (sourceMobile hp l) _)
      ((radial R.charts v).trans (constantPath (P v) _)) }
end
end RectangleSpec
end IndexGeometry.TOP08.CollapseCap
