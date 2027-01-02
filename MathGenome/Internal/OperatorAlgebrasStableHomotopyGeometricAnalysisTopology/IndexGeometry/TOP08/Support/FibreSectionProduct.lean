import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.CellChains
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.FibreSectionProduct
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FibreDiskShifts

noncomputable section
open CategoryTheory P202.Cellular JointTopology.CellComparison
open KTheoryFoundations.EquivariantPrismChainsSpec
open scoped Classical unitInterval
namespace IndexGeometry.TOP08.CellPages.SectionIncidence
open ThomFamily FibreEvaluationSpec SectionModel SectionDegree Relative
open FibreSectionModel.Layer
universe u
set_option maxHeartbeats 1200000
variable {X U V : TopCat.{u}} {O : Operations.{u}} {P : Precomposition O}
  {L : Cancellation O} {D E : Sectioned X}

lemma liftWord (O : Operations.{u}) (f : Maps D E) (m : ℕ) (w : Word m) (z : D.total) :
    (O.liftMap f m).map (atWord D m w z) = atWord E m w (f.map z) := by
  induction m with
  | zero => rw [O.start]; rfl
  | succ m ih =>
    exact (O.step f m w.1 (atWord D m w.2 z)).trans
      (congrArg (fun y => (stage E m).latitude (w.1,y)) (ih w.2))

section
variable {A B C : Set X} {h : A ⊆ B} {g : B ⊆ C} {r : ℤ}
  (s : Comparison O P L D E h r) (t : Comparison O P L D E g (r+1))

lemma face_piece (w : Word (-(r+1)).toNat) (z : part D C) :
    (face s t).map (atWord _ _ w (piece D g z)) =
      (stage (localObj D h) (-(r+1)).toNat).suspend.sec (D.proj z.val) := by
  change s.delta.map ((O.liftMap t.res _).map _) = _
  rw [liftWord,t.res_piece,s.delta_base]

lemma face_edge (w : Word (-(r+1)).toNat) (u : I) (z : part D B) :
    (face s t).map (atWord _ _ w (edge D g (u,z))) =
      (stage (localObj D h) (-(r+1)).toNat).latitude
        (unitInterval.symm u,atWord _ _ w (piece D h z)) := by
  change s.delta.map ((O.liftMap t.res _).map _) = _
  rw [liftWord,t.res_edge,s.delta_cyl]

lemma iso_facePull (x : degree O (localObj D h) E r) :
    t.iso (facePull s t x) =
      toLayer O P L E (change D g) (r+1)
        (connecting O P E (change D h) r (s.iso x)) := by
  rw [s.k]
  exact (congrArg t.iso (pre_comp O P (stage E (r+1).toNat) s.delta
    (O.liftMap t.res (-(r+1)).toNat) (align O L (localObj D h) E _ _ _ _ (indices r) x))).trans
      (t.j _)

end

variable [CWStructure X] {p : C(U,X)} {q : C(V,X)} {k l : ℕ}

def comparisons (O : Operations.{u}) (P : Precomposition O) (L : Cancellation O)
    (D E : Sectioned X) : Comparisons O P L D E :=
  fun a r => (FibreSectionModel.layers O P L D E (stepIncl a) r).some

variable (s : Comparisons O P L D E)

open TOP05.Couples in
theorem localPresentation {K : Couple.{u}} {R : Target K}
    (H : (sectionDiagram O P L D E).Presents K R) :
    ∃ e : ∀ a r, K.E a r ≃+ localGroup O D E a r,
      ∀ a r c v ha hr x, e c v (dOne K a r c v ha hr x) =
        localD s a r c v ha hr (e a r x) := by
  obtain ⟨d,f,_,_,hj,hk,_⟩ := H
  refine ⟨fun a r => (f a r).trans (s a r).iso.symm, ?_⟩
  intro a r c v ha hr x
  subst c v
  let u := s a r
  let v := s (a+1) (r+1)
  apply v.iso.symm_apply_eq.mpr
  refine (hj (a+1) (r+1) (TOP05.Couples.k K a r x)).trans ?_
  rw [hk]
  exact (congrArg (fun y => toLayer O P L E (change D (stepIncl (a+1))) (r+1)
    (connecting O P E (change D (stepIncl a)) r y))
      (u.iso.apply_symm_apply (f a r x)).symm).trans
        (iso_facePull u v (u.iso.symm (f a r x))).symm

lemma sameSkeleton (n : ℕ) [IsEmpty (CellAt X n)] :
    skeleton X (↑n - 1) = skeleton X (↑n + 1 - 1) := by
  refine Set.Subset.antisymm (stepIncl _) ?_
  intro x hx
  obtain ⟨m,hm,hc⟩ := Set.mem_iUnion₂.mp hx
  have hmn : m ≠ n := by
    rintro rfl
    obtain ⟨c,_⟩ := Set.mem_iUnion.mp hc
    exact isEmptyElim (show CellAt X m from ⟨c,fun h => h.elim⟩)
  exact Set.mem_iUnion₂.mpr ⟨m,by omega,hc⟩

omit [CWStructure X] in
lemma changeBijective (O : Operations.{u}) (P : Precomposition O)
    (D E : Sectioned X) {A B : Set X} (h : A ⊆ B) (e : A = B) (r : ℤ) :
    Function.Bijective (restriction O P E (change D h) r) := by
  subst B
  have e : change D h = ident (obj D A) := by
    apply FibreStableCone.extMap
    intro z
    induction z using Quot.ind with
    | _ z => cases z <;> rfl
  rw [e]
  have step (m : ℕ) : O.liftMap (ident (obj D A)) m = ident (stage (obj D A) m) := by
    induction m with
    | zero => exact O.start _
    | succ m ih =>
      apply FibreStableCone.extLat
      intro t z
      exact (O.step _ _ t z).trans (by rw [ih]; rfl)
  unfold restriction
  rw [step]
  constructor
  · intro x y hxy
    exact (pre_id O P _ x).symm.trans (hxy.trans (pre_id O P _ y))
  · exact fun x => ⟨x,pre_id O P _ x⟩

lemma emptyLayer (T : SectionTower O P L p q k l unitParam) (b : ℤ) (n : ℕ)
    [IsEmpty (CellAt X n)] : Subsingleton (coIndex T.C b n) := by
  let D := source p l unitParam
  let E := target q k
  let G := sectionDiagram O P L D E
  have bij (r : ℤ) : Function.Bijective (G.i n r) :=
    changeBijective O P D E (stepIncl n) (sameSkeleton n) r
  have zero (x : G.E n (n-b)) : x = 0 := by
    have hk : G.k n (n-b) x = 0 :=
      (bij _).1 (((T.laws.ki n (n-b) _).mpr ⟨x,rfl⟩).trans (map_zero _).symm)
    obtain ⟨y,rfl⟩ := (T.laws.jk n (n-b) x).mp hk
    exact (T.laws.ij n (n-b) y).mpr ((bij _).2 y)
  obtain ⟨_,e,_⟩ := T.presents
  exact ⟨fun x y => (e n (n-b)).injective ((zero _).trans (zero _).symm)⟩

variable {b : ℤ} (M : Coordinates (mapsAt O p q k l b))

omit [CWStructure X] in
lemma frameAlong (tr : mapTransport O P p q k l b M) {x y : X} (γ : Path x y)
    (v : Square (atPoint p y) (atPoint p x)) (w : Square (atPoint q x) (atPoint q y))
    (hv : Along p γ.symm v) (hw : Along q γ w) (z : mapsAt O p q k l b x) :
    M.frame y (M.atSite y (FibreStableCone.post O _ (O.liftMap (ptMap w.map) (k+(-b).toNat))
      (P.pre _ (O.liftMap (ptMap v.map) (l+b.toNat)) z))) =
      M.frame x (M.atSite x z) := by
  rw [← tr γ v w hv hw, M.parallel]

def diskCoordinates (P : Precomposition O) (L : Cancellation O)
    (hp : Spherical p k) (hq : Spherical q l) (n : ℕ) :
    (∀ i, diskCo O p q k l b n i) ≃+ (CellAt X n → M.constant) :=
  AddEquiv.piCongrRight fun i =>
    (DiskModel.diskSectionShift O P L p q hp.1 hq.1 k l b n i).some.trans
      ((M.atSite (point n i)).trans (M.frame (point n i)))

theorem rowPresentation (T : SectionTower O P L p q k l unitParam)
    (s : Comparisons O P L (source p l unitParam) (target q k)) (b : ℤ) :
    ∃ e : ∀ n, coIndex T.C b n ≃+ localRow O p q k l b n,
      ∀ n x, e (n+1) (coFirst T.C b n x) = rowD s b n (e n x) := by
  obtain ⟨e,he⟩ := localPresentation s T.presents
  exact ⟨fun n => e n (n-b), fun n x => he n (n-b) (↑(n+1 : ℕ)) (↑(n+1 : ℕ)-b)
    (by omega) (by omega) x⟩

/- A characteristic disk cover after an arbitrary change of base.
The parameter space may include both a fibre and homotopy parameters. -/
section Cover
variable {Z : Type u} [TopologicalSpace Z] (r : C(Z,X)) (n : ℕ)

abbrev Below (X : TopCat.{u}) [CWStructure X] (n : ℕ) :=
  {c : Σ m, Cell X m // c.1 ≤ n}

def asCell (c : Below X n) : CellAt X c.val.1 :=
  ⟨c.val.2,fun h => h.elim⟩

abbrev Patch (c : Below X n) :=
  {a : disk.{u} c.val.1 × Z // chart _ (asCell n c) a.1 = r a.2}

def project : (Σ c : Below X n, Patch r n c) → Z := fun a => a.2.val.2

lemma patchClosed (c : Below X n) :
    IsClosedMap (fun a : Patch r n c => a.val.2) := by
  have closed : IsClosed {a : disk.{u} c.val.1 × Z | chart _ (asCell n c) a.1 = r a.2} :=
    isClosed_eq ((chart _ (asCell n c)).continuous.comp continuous_fst)
      (r.continuous.comp continuous_snd)
  exact isClosedMap_snd_of_compactSpace.comp closed.isClosedMap_subtype_val

lemma projectOnto (hr : ∀ z, r z ∈ skeleton X n) : Function.Surjective (project r n) := by
  intro z
  obtain ⟨m,hm,hc⟩ := Set.mem_iUnion₂.mp (hr z)
  obtain ⟨i,w,hw⟩ := Set.mem_iUnion.mp hc
  exact ⟨⟨⟨⟨m,i⟩,by change m ≤ n; omega⟩,⟨(⟨interiorInclusion m w⟩,z),hw⟩⟩,rfl⟩

theorem projectQuotient [Finite (Σ m, Cell X m)] (hr : ∀ z, r z ∈ skeleton X n) :
    Topology.IsQuotientMap (project r n) := by
  refine IsClosedMap.isQuotientMap ?_ (continuous_sigma_iff.mpr fun _ =>
    continuous_subtype_val.snd) (projectOnto r n hr)
  intro S hS
  have eq : project r n '' S = ⋃ c : Below X n,
      (fun a : Patch r n c => a.val.2) '' (Sigma.mk c ⁻¹' S) := by
    ext z
    constructor
    · rintro ⟨⟨c,a⟩,ha,rfl⟩
      exact Set.mem_iUnion.mpr ⟨c,a,ha,rfl⟩
    · intro hz
      obtain ⟨c,a,ha,rfl⟩ := Set.mem_iUnion.mp hz
      exact ⟨⟨c,a⟩,ha,rfl⟩
  rw [eq]
  exact isClosed_iUnion_of_finite fun c => patchClosed r n c _
    (hS.preimage continuous_sigmaMk)

theorem continuousOnPatches [Finite (Σ m, Cell X m)] (hr : ∀ z, r z ∈ skeleton X n)
    {Y : Type*} [TopologicalSpace Y] (f : Z → Y) :
    Continuous f ↔ ∀ c : Below X n, Continuous (fun a : Patch r n c => f a.val.2) :=
  (projectQuotient r n hr).continuous_iff.trans continuous_sigma_iff


abbrev NewPatch (i : CellAt X n) :=
  {a : disk.{u} n × Z // chart n i a.1 = r a.2}

abbrev Old := {z : Z // r z ∈ skeleton X (↑n-1)}

lemma rimOld (i : CellAt X n) (a : NewPatch r n i) (ha : a.val.1 ∈ rim n) :
    r a.val.2 ∈ skeleton X (↑n-1) := by
  rw [← a.property]
  obtain ⟨u,hu⟩ := ha
  change characteristic X n i.val a.val.1.down ∈ _
  rw [← hu]
  exact oldOfLT n (CWStructure.boundary_lands n i.val (Set.mem_univ u))

lemma interiorOfNew (i : CellAt X n) (a : NewPatch r n i)
    (ha : r a.val.2 ∉ skeleton X (↑n-1)) :
    ∃ w : OpenDisk n, interiorInclusion n w = a.val.1.down ∧
      interiorMap X n i.val w = r a.val.2 := by
  have h := Metric.mem_closedBall.mp a.val.1.down.property
  rcases h.lt_or_eq with h|h
  · exact ⟨⟨_,Metric.mem_ball.mpr h⟩,rfl,a.property⟩
  · exact (ha (rimOld r n i a ⟨⟨_,Metric.mem_sphere.mpr h⟩,rfl⟩)).elim

lemma uniqueNew (i j : CellAt X n) (a : NewPatch r n i) (b : NewPatch r n j)
    (he : a.val.2 = b.val.2) (ha : r a.val.2 ∉ skeleton X (↑n-1)) :
    (⟨i,a⟩ : Σ c, NewPatch r n c) = ⟨j,b⟩ := by
  obtain ⟨w,hw,ew⟩ := interiorOfNew r n i a ha
  obtain ⟨v,hv,ev⟩ := interiorOfNew r n j b (he ▸ ha)
  rw [← he] at ev
  have eq : (⟨n,i.val⟩ : Σ m, Cell X m) = ⟨n,j.val⟩ :=
    CWStructure.disjoint_interiors.elim_set (Set.mem_univ _) (Set.mem_univ _) _
      ⟨w,ew⟩ ⟨v,ev⟩
  have ij : i = j := Subtype.ext (by simpa using eq)
  subst j
  have wv := (CWStructure.interior_embedding n i.val).injective (ew.trans ev.symm)
  subst v
  exact congrArg (Sigma.mk i) (Subtype.ext (Prod.ext (ULift.ext (hw.symm.trans hv)) he))

theorem glue [Finite (Σ m, Cell X m)] (hr : ∀ z, r z ∈ skeleton X n)
    {Y : Type u} [TopologicalSpace Y] (f : C(Old r n,Y))
    (g : ∀ i, C(NewPatch r n i,Y))
    (hg : ∀ i a (h : r a.val.2 ∈ skeleton X (↑n-1)), g i a = f ⟨a.val.2,h⟩) :
    ∃ F : C(Z,Y), (∀ a : Old r n, F a.val = f a) ∧
      ∀ i a, F a.val.2 = g i a := by
  have cover (z : Z) (hz : r z ∉ skeleton X (↑n-1)) :
      ∃ a : Σ i, NewPatch r n i, a.2.val.2 = z := by
    obtain ⟨m,hm,hc⟩ := Set.mem_iUnion₂.mp (hr z)
    have : m = n := by
      by_contra h
      exact hz (Set.mem_iUnion₂.mpr ⟨m,by omega,hc⟩)
    subst m
    obtain ⟨i,w,hw⟩ := Set.mem_iUnion.mp hc
    exact ⟨⟨⟨i,fun h => h.elim⟩,⟨(⟨interiorInclusion n w⟩,z),hw⟩⟩,rfl⟩
  let G (a : Σ i, NewPatch r n i) := g a.1 a.2
  let F (z : Z) := if h : r z ∈ skeleton X (↑n-1) then f ⟨z,h⟩ else G (cover z h).choose
  have old (a : Old r n) : F a.val = f a := dite_eq_left a.property
  have new (i) (a : NewPatch r n i) : F a.val.2 = g i a := by
    by_cases h : r a.val.2 ∈ skeleton X (↑n-1)
    · exact (old ⟨_,h⟩).trans (hg i a h).symm
    · unfold F
      rw [dite_eq_right h]
      exact congrArg G (uniqueNew r n _ _ a _ (cover _ h).choose_spec.symm h).symm
  refine ⟨⟨F,(continuousOnPatches r n hr F).mpr ?_⟩,old,new⟩
  rintro ⟨⟨m,i⟩,hm⟩
  change m ≤ n at hm
  rcases hm.lt_or_eq with h|h
  · let c : Below X n := ⟨⟨m,i⟩,hm⟩
    have lands (a : Patch r n c) : r a.val.2 ∈ skeleton X (↑n-1) := by
      rw [← a.property]
      have hx := (diskToSkeleton X CWStructure.boundary_lands m i a.val.1.down).property
      obtain ⟨d,hd,hc⟩ := Set.mem_iUnion₂.mp hx
      exact Set.mem_iUnion₂.mpr ⟨d,by omega,hc⟩
    exact (f.continuous.comp (continuous_subtype_val.snd.subtype_mk lands)).congr
      fun a => (old ⟨_,lands a⟩).symm
  · subst m
    let j : CellAt X n := ⟨i,fun h => h.elim⟩
    exact (g j).continuous.congr fun a => (new j a).symm


lemma oldRim (i : CellAt X n) (a : NewPatch r n i)
    (ha : r a.val.2 ∈ skeleton X (↑n-1)) : a.val.1 ∈ rim n := by
  have h := Metric.mem_closedBall.mp a.val.1.down.property
  rcases h.lt_or_eq with h|h
  · obtain ⟨m,hm,hc⟩ := Set.mem_iUnion₂.mp ha
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hc
    have eq : (⟨n,i.val⟩ : Σ d, Cell X d) = ⟨m,j⟩ :=
      CWStructure.disjoint_interiors.elim_set (Set.mem_univ _) (Set.mem_univ _) _
        ⟨⟨_,Metric.mem_ball.mpr h⟩,a.property⟩ hj
    have : n = m := congrArg Sigma.fst eq
    omega
  · exact ⟨⟨_,Metric.mem_sphere.mpr h⟩,rfl⟩

lemma coverCases (hr : ∀ z, r z ∈ skeleton X n) (Q : Z → Prop)
    (old : ∀ a : Old r n, Q a.val)
    (cells : ∀ i (a : NewPatch r n i), Q a.val.2) (z : Z) : Q z := by
  obtain ⟨m,hm,hc⟩ := Set.mem_iUnion₂.mp (hr z)
  by_cases h : m = n
  · subst m
    obtain ⟨i,w,hw⟩ := Set.mem_iUnion.mp hc
    exact cells ⟨i,fun h => h.elim⟩ ⟨(⟨interiorInclusion n w⟩,z),hw⟩
  · exact old ⟨z,Set.mem_iUnion₂.mpr ⟨m,by omega,hc⟩⟩

theorem attach [Finite (Σ m, Cell X m)] (hr : ∀ z, r z ∈ skeleton X n)
    {Y : Type u} [TopologicalSpace Y] (f : C(Old r n,Y))
    (g : ∀ i, C(NewPatch r n i,Y))
    (hg : ∀ i a (h : a.val.1 ∈ rim n), g i a = f ⟨a.val.2,rimOld r n i a h⟩) :
    ∃! F : C(Z,Y), (∀ a : Old r n, F a.val = f a) ∧
      ∀ i a, F a.val.2 = g i a := by
  obtain ⟨F,hF,kF⟩ := glue r n hr f g fun i a h => hg i a (oldRim r n i a h)
  refine ⟨F,⟨hF,kF⟩,?_⟩
  rintro G ⟨hG,kG⟩
  exact ContinuousMap.ext (coverCases r n hr (fun z => G z = F z)
    (fun a => (hG a).trans (hF a).symm) (fun i a => (kG i a).trans (kF i a).symm))

end Cover

section Data
open FibreSectionModel
variable (D E : Sectioned X) (n : ℕ)
def baseMap : C(part D (upper X n),X) :=
  ⟨fun a => D.proj a.val,D.proj.continuous.comp continuous_subtype_val⟩

lemma inSkeleton (z : part D (upper X n)) : baseMap D n z ∈ skeleton X n := by
  have e : upper X n = skeleton X n := by unfold upper; rw [add_sub_cancel_right]
  exact e ▸ (show baseMap D n z ∈ upper X n from z.property)

abbrev OnDisk (i : CellAt X n) := NewPatch (baseMap D n) n i

def forgetUpper : C(Old (baseMap D n) n,part D (lower X n)) :=
  ⟨fun z => ⟨z.val.val,z.property⟩,continuous_subtype_val.subtype_val.subtype_mk _⟩

/-- The disk maps share the given nullhomotopy on the preceding skeleton.
The compatibility uses its starting map on the entire pulled-back rim. -/
@[ext] structure Data where
  H : C(I × part D (lower X n),E.total)
  stop : ∀ z, H (1,z) = E.sec (D.proj z.val)
  fibre : ∀ t z, E.proj (H (t,z)) = D.proj z.val
  axis : ∀ t x, H (t,axisPoint D (lower X n) x) = E.sec x.val
  f : ∀ i, C(OnDisk D n i,E.total)
  fibreMap : ∀ i a, E.proj (f i a) = D.proj a.val.2.val
  based : ∀ i a (x : upper X n), a.val.2 = axisPoint D (upper X n) x → f i a = E.sec x.val
  start : ∀ i a (h : a.val.1 ∈ rim n),
    f i a = H (0,⟨a.val.2.val,rimOld (baseMap D n) n i a h⟩)

def readData (a : OnPair D E (stepIncl n)) : Data D E n where
  H := a.H
  stop := a.stop
  fibre := a.fibre
  axis := a.axis
  f _ := ⟨fun z => a.f z.val.2,a.f.continuous.comp continuous_subtype_val.snd⟩
  fibreMap _ z := a.fibreMap z.val.2
  based _ _ x h := (congrArg a.f h).trans (a.based x)
  start i z h := (a.start ⟨z.val.2.val,rimOld (baseMap D n) n i z h⟩).symm

lemma dataInjective : Function.Injective (readData D E n) := by
  intro a b hab
  have hH : a.H = b.H := congrArg Data.H hab
  have hf : a.f = b.f := by
    apply ContinuousMap.ext
    apply coverCases (baseMap D n) n (inSkeleton D n)
    · intro z
      let w := forgetUpper D n z
      exact (a.start w).symm.trans ((congrArg (fun F : C(I × part D (lower X n),E.total) =>
        F (0,w)) hH).trans (b.start w))
    · intro i z
      exact congrArg (fun d : Data D E n => d.f i z) hab
  cases a
  cases b
  congr

theorem dataSurjective [Finite (Σ m, Cell X m)] :
    Function.Surjective (readData D E n) := by
  intro d
  let f : C(Old (baseMap D n) n,E.total) :=
    ⟨fun z => d.H (0,forgetUpper D n z),
      d.H.continuous.comp (continuous_const.prodMk (forgetUpper D n).continuous)⟩
  obtain ⟨F,⟨hF,kF⟩,_⟩ := attach (baseMap D n) n (inSkeleton D n) f d.f d.start
  have fibreMap : ∀ z, E.proj (F z) = D.proj z.val := by
    apply coverCases (baseMap D n) n (inSkeleton D n)
    · intro z
      exact (congrArg E.proj (hF z)).trans (d.fibre 0 (forgetUpper D n z))
    · intro i z
      exact (congrArg E.proj (kF i z)).trans (d.fibreMap i z)
  have based : ∀ z (x : upper X n), z = axisPoint D (upper X n) x → F z = E.sec x.val := by
    apply coverCases (baseMap D n) n (inSkeleton D n)
    · rintro ⟨z,hz⟩ x hz'
      change z = _ at hz'
      subst z
      have hx : x.val ∈ lower X n := by
        change D.proj (D.sec x.val) ∈ lower X n at hz
        rwa [D.law] at hz
      exact (hF ⟨_,hz⟩).trans (d.axis 0 ⟨_,hx⟩)
    · intro i z x hx
      exact (kF i z).trans (d.based i z x hx)
  refine ⟨⟨F,fibreMap,fun x => based _ x rfl,d.H,fun z =>
    (hF ⟨emb D (stepIncl n) z,z.property⟩).symm,d.stop,d.fibre,d.axis⟩,?_⟩
  apply Data.ext
  · rfl
  · exact funext fun i => ContinuousMap.ext (kF i)

def diskData [Finite (Σ m, Cell X m)] :
    Maps (localObj D (stepIncl n)) E ≃ Data D E n :=
  (pairEquiv D E (stepIncl n)).trans
    (Equiv.ofBijective _ ⟨dataInjective D E n,dataSurjective D E n⟩)

def stageData [Finite (Σ m, Cell X m)] (J : Adjunction O) (r : ℤ) (m : ℕ) :
    Maps (stage (stage (localObj D (stepIncl n)) (-r).toNat) m)
      (stage (stage E r.toNat) m) ≃
    Data D (iter (iter (stage (stage E r.toNat) m) m) (-r).toNat) n :=
  (pairStage D E (stepIncl n) J r m).trans
    (Equiv.ofBijective _ ⟨dataInjective D _ n,dataSurjective D _ n⟩)

end Data

section Representatives
variable {A B C : Set X} {h : A ⊆ B} {g : B ⊆ C} {r : ℤ}
  (s : Comparison O P L D E h r) (t : Comparison O P L D E g (r+1))

omit [CWStructure X] in
/-- Compute the differential after alignment, with both suspension blocks
visible. The output is trivial on the new pieces. Its trivialization on the
previous skeleton uses the input on the pieces with reversed latitude. -/
theorem faceRepresentative (x : degree O (localObj D h) E r) (m : ℕ)
    (f : Maps (stage (stage (localObj D h) (-(r+1)).toNat).suspend m)
      (stage (stage E (r+1).toNat) m))
    (hf : align O L (localObj D h) E _ _ _ _ (indices r) x =
      cls (D := (stage (localObj D h) (-(r+1)).toNat).suspend)
          (E := stage E (r+1).toNat) m f) :
    ∃ y : Maps (stage (stage (localObj D g) (-(r+1)).toNat) m)
        (stage (stage E (r+1).toNat) m),
      facePull s t x = cls (D := stage (localObj D g) (-(r+1)).toNat)
          (E := stage E (r+1).toNat) m y ∧
      (∀ v w z, y.map (atWord _ m v (atWord _ (-(r+1)).toNat w (piece D g z))) =
        (stage (stage E (r+1).toNat) m).sec (D.proj z.val)) ∧
      ∀ v w u z, y.map (atWord _ m v (atWord _ (-(r+1)).toNat w (edge D g (u,z)))) =
        f.map (atWord _ m v ((stage (localObj D h) (-(r+1)).toNat).latitude
          (unitInterval.symm u,atWord _ _ w (piece D h z)))) := by
  obtain ⟨y,hy,ey⟩ := P.formula (stage E (r+1).toNat) (face s t) m f
  refine ⟨y,(congrArg (SectionDegree.pull O P (stage E (r+1).toNat) (face s t)) hf).trans hy,?_,?_⟩
  · intro v w z
    rw [ey,liftWord,face_piece]
    exact (congrArg f.map (word_axis _ _ _ _)).trans (f.based _)
  · intro v w u z
    rw [ey,liftWord,face_edge]

end Representatives

section Incidence
attribute [local instance 2000] Finsupp.module
open P202Specs.RelativeSingularChains P202Specs.CellularChains P202Specs.CellularDegrees
open JointTopology.CellChains JointTopology.CellQuotients
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (ω : ∀ n, DiskOrientation.{u} n)
  (B : ∀ n, Module.Basis (CellAt X n) ℤ ((CCell (emptyPair X)).X n))
  (hB : ∀ n i, B n i = DeckSpec.diskClass (emptyPair X) n i (ω n))

include hB in
lemma basisComponent (n : ℕ)
    (r : group (emptyPair X) ℤ ℤ n ≃ₗ[ℤ]
      (CellAt X n →₀ relativeHomology ℤ ℤ (referenceDiskPair.{u} n) (n : ℤ)))
    (hr : ∀ c a, r ((relativeHomologyFunctor ℤ ℤ (n : ℤ)).map
      (diskMap (emptyPair X) n c) a) = Finsupp.single c a)
    (x : (CCell (emptyPair X)).X n) (i : CellAt X n) :
    ω n ((B n).repr x i) = r x i := by
  let e := (B n).repr.trans (Finsupp.mapRange.linearEquiv (ω n))
  have eq : e.toLinearMap = r.toLinearMap := by
    apply (B n).ext
    intro j
    change (Finsupp.mapRange.linearEquiv (ω n)) ((B n).repr (B n j)) = r (B n j)
    rw [Module.Basis.repr_self,Finsupp.mapRange.linearEquiv_apply,
      Finsupp.mapRange_single,hB]
    exact (hr j (ω n 1)).symm
  exact congrArg (fun f => f i) (LinearMap.congr_fun eq x)


open P202Specs.GoodPairQuotient

include hB in
theorem positiveIncidence (n : ℕ) (hn : 0 < n) (base : (referenceDiskPair.{u} n).sub)
    (S : (referenceDiskPair.{u} (n+1)).sub ≃ₜ liftedSphere.{u} n)
    (T : quotientSpace (referenceDiskPair.{u} n) ≃ₜ liftedSphere.{u} n)
    (s : ℤ ≃ₗ[ℤ] P202Specs.SingularChains.homology ℤ ℤ (liftedSphere.{u} n) (n : ℤ)) :
    ∃ (gs : Cell X (n+1) → DiskOrientation.{u} (n+1))
      (gt : Cell X n → DiskOrientation.{u} n),
      (∀ j, SourceChartCoordinate ℤ ℤ n S s (gs j)) ∧
      (∀ i, TargetChartCoordinate ℤ ℤ n T s (gt i)) ∧
      ∀ i : CellAt X n, ∃ q : skeletalPair X n ⟶ quotientPair (referenceDiskPair.{u} n),
        SelectedCellCollapse X n i.val base q ∧
        ∀ j : CellAt X (n+1),
          ω n ((B n).repr (((CCell (emptyPair X)).d (n+1) n).hom (B (n+1) j)) i) =
          gt i.val (P202Specs.Degree.degree n (chartAttachingMap X n S T q j.val) •
            (gs j.val).symm (ω (n+1) 1)) := by
  obtain ⟨gs,gt,e,hs,ht,he,collapse,_⟩ :=
    P202.Homology.CellularDegrees.geometricBoundaryFormula X ℤ ℤ n hn base
      (fun _ => S) (fun _ => T) s
  obtain ⟨r,hr,entries⟩ := survivingEntries (emptyPair X) ℤ ℤ n gt e he
  refine ⟨gs,gt,hs,ht,?_⟩
  intro i
  obtain ⟨q,hq,hdeg⟩ := collapse i.val
  refine ⟨q,hq,?_⟩
  intro j
  erw [basisComponent ω B hB n r hr,hB]
  apply (gt i.val).symm_apply_eq.mp
  simp only [complex,ChainComplex.of_d]
  refine (entries j (ω (n+1) 1) i).trans ?_
  have hd := hdeg j.val ((gs j.val).symm (ω (n+1) 1))
  rw [LinearEquiv.apply_symm_apply] at hd
  exact hd


include hB in
theorem intervalIncidence (p : IntervalParametrization) :
    ∃ g : DiskOrientation.{u} 1, ∀ j : CellAt X 1,
      ((CCell (emptyPair X)).d 1 0).hom (B 1 j) =
        quotientMap (emptyPair X) ℤ ℤ 0 (relativePointClass ℤ ℤ (skeletalPair X 0)
          (attachingBoundary X 0 j.val (p.endpoint 0)) (g.symm (ω 1 1))) -
        quotientMap (emptyPair X) ℤ ℤ 0 (relativePointClass ℤ ℤ (skeletalPair X 0)
          (attachingBoundary X 0 j.val (p.endpoint 1)) (g.symm (ω 1 1))) := by
  obtain ⟨g,hg⟩ := endpoints (emptyPair X) ℤ ℤ p
  refine ⟨g,?_⟩
  intro j
  have e := hg j (g.symm (ω 1 1))
  rw [LinearEquiv.apply_symm_apply] at e
  rw [hB]
  simp only [complex]
  exact e

end Incidence
end IndexGeometry.TOP08.CellPages.SectionIncidence

namespace IndexGeometry.TOP08.CellPages.SectionIncidence
open ThomFamily FibreEvaluationSpec SectionModel Topology
open scoped unitInterval Classical
noncomputable section
universe u
set_option maxHeartbeats 1200000
variable {X Y : TopCat.{u}} {D E : Sectioned X} {U V : Sectioned Y} {f : C(Y,X)}

namespace OverMap
variable (a : OverMap f U D) (b : Change f E V)

lemma read_down (g : Maps D E) (z : U.total) :
    b.down ((a.read b g).map z) = g.map (a.val z) := b.down_up _

lemma readTrack {g h : Maps D E} (H : Track g h) : Track (a.read b g) (a.read b h) := by
  obtain ⟨K,h₀,h₁,hp,hs,_⟩ := H
  let G : C(I × U.total,Graph f E.proj) :=
    ⟨fun z => ⟨(U.proj z.2,K (z.1,a.val z.2)),((hp _ _).trans (a.proj z.2)).symm⟩,
      ((U.proj.continuous.comp continuous_snd).prodMk
        (K.continuous.comp (continuous_fst.prodMk (a.val.continuous.comp continuous_snd)))).subtype_mk _⟩
  refine ⟨b.up.comp G,?_,?_,fun _ _ => b.up_proj _,?_,fun _ _ h => h.elim⟩
  · intro z
    exact congrArg b.up (Subtype.ext (Prod.ext rfl (h₀ (a.val z))))
  · intro z
    exact congrArg b.up (Subtype.ext (Prod.ext rfl (h₁ (a.val z))))
  · intro t y
    refine Eq.trans ?_ (b.up_sec y)
    exact congrArg b.up (Subtype.ext (Prod.ext (U.law y)
      ((congrArg (fun z => K (t,z)) (a.sec y)).trans (hs t _))))

variable [T2Space X] [LocallyCompactSpace Y]
lemma readRaises {g : Maps D E} {h : Maps D.suspend E.suspend} (H : Raises g h) :
    Raises (a.read b g) (a.suspend.read b.suspend h) := by
  intro t z
  apply b.suspend.inject
  · exact ((a.suspend.read b.suspend h).over _).trans ((a.read b g).over z).symm
  · exact (a.suspend.read_down b.suspend h _).trans ((H t (a.val z)).trans
      (congrArg (fun v => E.latitude (t,v)) (a.read_down b g z)).symm)

def stable : Stable D E ∅ → Stable U V ∅ :=
  Quot.lift (fun z => cls (D := U) (E := V) z.1 ((a.iterate z.1).read (b.iterate z.1) z.2))
    (by
      intro _ _ h
      cases h with
      | @track n g h H => exact Quot.sound (Move.track ((a.iterate n).readTrack (b.iterate n) H))
      | @raise n g h H => exact Quot.sound (Move.raise ((a.iterate n).readRaises (b.iterate n) H)))


open SectionDegree
def additive (O : Operations.{u}) : ab O D E →+ ab O U V := by
  refine AddMonoidHom.mk' (a.stable b) ?_
  intro x y
  change Stable D E ∅ at x y
  induction x using Quot.ind with
  | _ x =>
    induction y using Quot.ind with
    | _ y =>
      obtain ⟨i,g⟩ := x
      obtain ⟨j,h⟩ := y
      let n := i+j
      obtain ⟨g',eg⟩ := DiskModel.Adj.late (A := D) (B := E) i g (n+2) (by unfold n; omega)
      obtain ⟨h',eh⟩ := DiskModel.Adj.late (A := D) (B := E) j h (n+2) (by unfold n; omega)
      let := O.group D E ∅
      let := O.group U V ∅
      change a.stable b (cls (D := D) (E := E) i g + cls (D := D) (E := E) j h) =
        a.stable b (cls (D := D) (E := E) i g) + a.stable b (cls (D := D) (E := E) j h)
      rw [eg,eh]
      let c := a.iterate (n+2)
      let d := b.iterate (n+2)
      obtain ⟨l,el,hl⟩ := (O.law D E ∅).2 n g' h'
      obtain ⟨r,er,hr⟩ := (O.law U V ∅).2 n (c.read d g') (c.read d h')
      refine (congrArg (a.stable b) el).trans (Eq.trans ?_ er.symm)
      apply congrArg (cls (D := U) (E := V) (n+2))
      change c.read d l = r
      apply FibreStableCone.extLat
      intro t z
      apply d.inject
      · exact ((c.read d l).over _).trans (r.over _).symm
      · refine (c.read_down d l _).trans ?_
        refine Eq.trans ?_ (congrArg d.down (hr t z)).symm
        let w := (a.iterate (n+1)).val z
        refine (hl t w).trans ?_
        split
        · exact (c.read_down d g' ((stage U (n+1)).latitude (Set.projIcc 0 1 zero_le_one (2*t),z))).symm
        · exact (c.read_down d h' ((stage U (n+1)).latitude (Set.projIcc 0 1 zero_le_one (2*t-1),z))).symm

def shifted (O : Operations.{u}) (r : ℤ) : degree O D E r →+ degree O U V r :=
  (a.iterate (-r).toNat).additive (b.iterate r.toNat) O


end OverMap

section Cells
open Relative SectionDegree P202.Cellular
variable [CWStructure X] (n : ℕ) (i : CellAt X n)

variable {W : TopCat.{u}} (p : C(W,X)) (E : Sectioned X) (l : ℕ)

abbrev restrictionGroup (O : Operations.{u}) (r : ℤ) :=
  degree O (obj (source (ThomFamily.pull p (chart n i)) l unitParam) (rim n))
    (rebase (chart n i) E) r

def chartRestriction (O : Operations.{u}) (r : ℤ) :
    localGroup O (source p l unitParam) E n r →+ restrictionGroup n i p E l O r :=
  (chartRelative n i p l).shifted (rebaseChange (chart n i) E) O r

end Cells
end
end IndexGeometry.TOP08.CellPages.SectionIncidence

namespace IndexGeometry.TOP08.CellPages.SectionIncidence.ConePaths
open ThomFamily FibreEvaluationSpec SectionModel Topology
open scoped unitInterval Classical
noncomputable section
universe u
set_option maxHeartbeats 1200000
variable {X U : TopCat.{u}} (p : C(U,X))

def height : C((fibreCone p).total,ℝ) :=
  ⟨Quot.lift (Sum.elim (Sum.elim (fun _ => 0) (fun _ => 1)) (fun z => (z.1 : ℝ))) (by
    intro _ _ h; cases h <;> rfl),continuous_quot_lift _
    ((continuous_const.sumElim continuous_const).sumElim continuous_fst.subtype_val)⟩

def band : Set (fibreCone p).total := (height p) ⁻¹' Set.Icc (1/4) (3/4)

def label : (fibreCone p).total → Option U :=
  Quot.lift (Sum.elim (fun _ => none)
    (fun z => if (z.1 : ℝ) ∈ Set.Icc (1/4 : ℝ) (3/4) then some z.2 else none)) (by
      intro _ _ h
      cases h <;> norm_num [Set.mem_Icc])

lemma band_rep (z : band p) :
    ∃ t a, z.val = radius p (t,a) ∧ label p z.val = some a := by
  obtain ⟨z,h⟩ := z
  induction z using Quot.ind with
  | _ z =>
    rcases z with (x|x)|⟨t,a⟩
    · exact False.elim (by have : (1/4:ℝ) ≤ 0 := h.1; linarith)
    · exact False.elim (by have : (1:ℝ) ≤ 3/4 := h.2; linarith)
    · exact ⟨t,a,rfl,ite_eq_left (show (t : ℝ) ∈ Set.Icc (1/4:ℝ) (3/4) from h)⟩

def extract (z : band p) := (band_rep p z).choose_spec.choose

lemma radius_extract (z : band p) :
    ∃ t, z.val = radius p (t,extract p z) :=
  ⟨_,(band_rep p z).choose_spec.choose_spec.1⟩

lemma extract_radius (t : I) (a : U) (h : radius p (t,a) ∈ band p) :
    extract p ⟨_,h⟩ = a := by
  apply Option.some.inj
  exact (band_rep p ⟨_,h⟩).choose_spec.choose_spec.2.symm.trans
    (ite_eq_left (show (t : ℝ) ∈ Set.Icc (1/4:ℝ) (3/4) from h))

lemma extract_continuous : Continuous (extract p) := by
  have cl : IsClosed (band p) := isClosed_Icc.preimage (height p).continuous
  apply (closedRestrict (isQuotientMap_quot_mk (r := FibreConeRel p)) cl).continuous_iff.mpr
  rw [continuous_iff_isClosed]
  intro s hs
  rw [(cl.preimage continuous_quot_mk).isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed]
  have e : (Subtype.val '' ((extract p ∘ (band p).restrictPreimage
      (Quot.mk (FibreConeRel p))) ⁻¹' s)) =
      (Quot.mk (FibreConeRel p) ⁻¹' band p) ∩
        (Sum.inr '' ((Prod.snd : I × U → U) ⁻¹' s)) := by
    ext z
    constructor
    · rintro ⟨⟨z,hz⟩,ha,rfl⟩
      refine ⟨hz,?_⟩
      rcases z with (x|x)|⟨t,a⟩
      · exact False.elim (by have : (1/4:ℝ) ≤ 0 := hz.1; linarith)
      · exact False.elim (by have : (1:ℝ) ≤ 3/4 := hz.2; linarith)
      · exact ⟨(t,a),(extract_radius p t a hz) ▸ (show extract p ⟨_,hz⟩ ∈ s from ha),rfl⟩
    · rintro ⟨hz,⟨t,a⟩,ha,rfl⟩
      refine ⟨⟨_,hz⟩,?_,rfl⟩
      exact (congrArg (fun u => u ∈ s) (extract_radius p t a hz)).mpr ha
  erw [e]
  exact (cl.preimage continuous_quot_mk).inter (isClosedMap_inr _ (hs.preimage continuous_snd))


lemma extract_proj (z : band p) : p (extract p z) = (fibreCone p).proj z.val := by
  obtain ⟨t,ht⟩ := radius_extract p z
  exact congrArg (fibreCone p).proj ht.symm

def stretch (r : ℝ) : I := Set.projIcc 0 1 zero_le_one (2*r-1/2)
@[fun_prop] lemma stretch_continuous : Continuous stretch := by unfold stretch; fun_prop

lemma stretch_low {r : ℝ} (hr : r ≤ 1/4) : stretch r = 0 :=
  Set.projIcc_of_le_left zero_le_one (by linarith)
lemma stretch_high {r : ℝ} (hr : 3/4 ≤ r) : stretch r = 1 :=
  Set.projIcc_of_right_le zero_le_one (by linarith)

def adjust (s t : I) : I :=
  Set.projIcc 0 1 zero_le_one ((1-s.val)*(stretch t).val+s.val*t.val)

lemma adjust_zero (t : I) : adjust 0 t = stretch t := by
  simp [adjust,Set.projIcc_val]
lemma adjust_one (t : I) : adjust 1 t = t := by
  simp [adjust,Set.projIcc_val]

def adjustCone : C(I × (fibreCone p).total,(fibreCone p).total) := by
  let a := Sum.elim (centre p) (fibreCone p).sec
  let b : C(X ⊕ X,C(I,(fibreCone p).total)) :=
    ⟨fun z => .const I (a z),ContinuousMap.continuous_const'.comp
      ((centre p).continuous.sumElim (fibreCone p).sec.continuous)⟩
  let v : C((I × U) × I,(fibreCone p).total) :=
    ⟨fun z => radius p (adjust z.2 z.1.1,z.1.2),by unfold adjust; fun_prop⟩
  let w : C((fibreCone p).total,C(I,(fibreCone p).total)) :=
    ⟨Quot.lift (Sum.elim b v.curry) (by
      intro _ _ h
      cases h with
      | bottom z =>
        apply ContinuousMap.ext
        intro s
        have e : adjust s 0 = 0 := by
          unfold adjust
          rw [stretch_low (by norm_num)]
          simp
        exact (congrArg (fun t => radius p (t,z)) e).trans (radiusZero p z)
      | top z =>
        apply ContinuousMap.ext
        intro s
        have e : adjust s 1 = 1 := by
          unfold adjust
          rw [stretch_high (by norm_num)]
          simp
        exact (congrArg (fun t => radius p (t,z)) e).trans (radiusOne p z)),
      continuous_quot_lift _ (b.continuous.sumElim v.curry.continuous)⟩
  exact w.uncurry.comp ⟨Prod.swap,continuous_swap⟩

lemma adjust_proj (s : I) (z : (fibreCone p).total) :
    (fibreCone p).proj (adjustCone p (s,z)) = (fibreCone p).proj z := by
  induction z using Quot.ind with
  | _ z => rcases z with (x|x)|⟨t,a⟩ <;> rfl

def compress : Maps (fibreCone p) (fibreCone p) :=
  ⟨⟨fun z => adjustCone p (0,z),(adjustCone p).continuous.comp
    (continuous_const.prodMk continuous_id)⟩,adjust_proj p 0,fun _ => rfl,fun _ h => h.elim⟩

lemma compress_radius (t : I) (a : U) :
    (compress p).map (radius p (t,a)) = radius p (stretch t,a) :=
  congrArg (fun r => radius p (r,a)) (adjust_zero t)

lemma compressTrack : Track (compress p) (ident _) := by
  refine ⟨adjustCone p,fun _ => rfl,?_,adjust_proj p,fun _ _ => rfl,fun _ _ h => h.elim⟩
  intro z
  induction z using Quot.ind with
  | _ z =>
    rcases z with (x|x)|⟨t,a⟩
    · rfl
    · rfl
    · exact congrArg (fun r => radius p (r,a)) (adjust_one t)


abbrev P := paths (fibreCone p)
def eval : C(I × (P p).total,X) :=
  ⟨fun z => z.2.val.2 z.1,continuous_eval.comp
    (continuous_snd.subtype_val.snd.prodMk continuous_fst)⟩
def level : C((P p).total,ℝ) :=
  ⟨fun z => height p z.val.1,(height p).continuous.comp continuous_subtype_val.fst⟩

lemma compressed_low (z : (fibreCone p).total) (h : height p z ≤ 1/4) :
    (compress p).map z = centre p ((fibreCone p).proj z) := by
  induction z using Quot.ind with
  | _ z =>
    rcases z with (x|x)|⟨t,a⟩
    · rfl
    · have : (1 : ℝ) ≤ 1/4 := h
      linarith
    · exact (compress_radius p t a).trans
        ((congrArg (fun r => radius p (r,a)) (stretch_low (r := t) h)).trans (radiusZero p a))

lemma compressed_high (z : (fibreCone p).total) (h : 3/4 ≤ height p z) :
    (compress p).map z = (fibreCone p).sec ((fibreCone p).proj z) := by
  induction z using Quot.ind with
  | _ z =>
    rcases z with (x|x)|⟨t,a⟩
    · have : (3/4 : ℝ) ≤ 0 := h
      linarith
    · rfl
    · exact (compress_radius p t a).trans
        ((congrArg (fun r => radius p (r,a)) (stretch_high (r := t) h)).trans (radiusOne p a))

structure Carry where
  H : C(I × (P p).total,(fibreCone p).total)
  start : ∀ z, H (0,z) = (compress p).map z.val.1
  proj : ∀ t z, (fibreCone p).proj (H (t,z)) = eval p (t,z)
  sec : ∀ t x, H (t,(P p).sec x) = (fibreCone p).sec x

theorem carry (hp : Fibration p) : Nonempty (Carry p) := by
  let Z := TopCat.of {z : (P p).total // z.val.1 ∈ band p}
  let a : C(Z,band p) := ⟨fun z => ⟨z.val.val.1,z.property⟩,
    ((show Continuous (fun z : (P p).total => z.val.1) from continuous_subtype_val.fst).comp
      (show Continuous (fun z : Z => z.val) from continuous_subtype_val)).subtype_mk _⟩
  let g : C(I × Z,X) := ⟨fun z => eval p (z.1,z.2.val),(eval p).continuous.comp
    (continuous_fst.prodMk continuous_snd.subtype_val)⟩
  let b : C(Z,U) := ⟨fun z => extract p (a z),(extract_continuous p).comp a.continuous⟩
  obtain ⟨L,L₀,Lp⟩ := hp Z g b fun z => (extract_proj p (a z)).trans z.val.property
  let W := I × (P p).total
  let d : C(W,ℝ) := ⟨fun w => level p w.2,(level p).continuous.comp continuous_snd⟩
  let M : Set W := d ⁻¹' Set.Icc (1/4) (3/4)
  let m : C(M,(fibreCone p).total) :=
    ⟨fun w => radius p (stretch (d w.val), L (w.val.1,⟨w.val.2,w.property⟩)),
      (radius p).continuous.comp ((stretch_continuous.comp (d.continuous.comp
        continuous_subtype_val)).prodMk (L.continuous.comp (continuous_subtype_val.fst.prodMk
        (continuous_subtype_val.snd.subtype_mk _))))⟩
  let bot := (centre p).comp (eval p)
  let top := (fibreCone p).sec.comp (eval p)
  let H (w : W) := if h : w ∈ M then m ⟨w,h⟩ else if d w ≤ 1/4 then bot w else top w
  have hm (w : W) (h : w ∈ M) : H w = m ⟨w,h⟩ := dite_eq_left h
  have low (w : W) (h : d w ≤ 1/4) : H w = bot w := by
    by_cases hw : w ∈ M
    · rw [hm w hw]
      let z : Z := ⟨w.2,hw⟩
      exact (congrArg (fun r => radius p (r,L (w.1,z))) (stretch_low h)).trans
        ((radiusZero p _).trans (congrArg (centre p) (Lp w.1 z)))
    · exact (dite_eq_right hw).trans (ite_eq_left h)
  have high (w : W) (h : 3/4 ≤ d w) : H w = top w := by
    by_cases hw : w ∈ M
    · rw [hm w hw]
      let z : Z := ⟨w.2,hw⟩
      exact (congrArg (fun r => radius p (r,L (w.1,z))) (stretch_high h)).trans
        ((radiusOne p _).trans (congrArg (fibreCone p).sec (Lp w.1 z)))
    · unfold H
      rw [dite_eq_right hw,ite_eq_right (show ¬ d w ≤ 1/4 by linarith)]
  have cont : Continuous H := by
    have A : ContinuousOn H (d ⁻¹' Set.Iic (1/4)) :=
      bot.continuous.continuousOn.congr low
    have B : ContinuousOn H M := continuousOn_iff_continuous_domRestrict.mpr
      (m.continuous.congr fun w => (hm w.val w.property).symm)
    have C : ContinuousOn H (d ⁻¹' Set.Ici (3/4)) :=
      top.continuous.continuousOn.congr high
    have AB := A.union_of_isClosed B (isClosed_Iic.preimage d.continuous)
      (isClosed_Icc.preimage d.continuous)
    apply continuousOn_univ.mp
    refine (AB.union_of_isClosed C
      ((isClosed_Iic.preimage d.continuous).union (isClosed_Icc.preimage d.continuous))
      (isClosed_Ici.preimage d.continuous)).mono ?_
    intro w _
    simp only [M,Set.mem_union,Set.mem_preimage,Set.mem_Icc,Set.mem_Iic,Set.mem_Ici]
    grind
  refine ⟨⟨⟨H,cont⟩,?_,?_,?_⟩⟩
  · intro z
    change H (0,z) = _
    by_cases h : (0,z) ∈ M
    · rw [hm _ h]
      let w : Z := ⟨z,h⟩
      refine (congrArg (fun u => radius p (stretch (level p z),u)) (L₀ w)).trans ?_
      obtain ⟨t,ht⟩ := radius_extract p (a w)
      have e : level p z = t.val := congrArg (height p) ht
      rw [e]
      exact ((congrArg (compress p).map ht).trans (compress_radius p t (extract p (a w)))).symm
    · by_cases h' : d (0,z) ≤ 1/4
      · exact (low _ h').trans ((congrArg (centre p) z.property.symm).trans
          (compressed_low p _ h').symm)
      · have hh : 3/4 ≤ d (0,z) := le_of_not_ge fun he => h ⟨le_of_not_ge h',he⟩
        exact (high _ hh).trans ((congrArg (fibreCone p).sec z.property.symm).trans
          (compressed_high p _ hh).symm)
  · intro t z
    change (fibreCone p).proj (H (t,z)) = _
    by_cases h : (t,z) ∈ M
    · rw [hm _ h]
      exact Lp t ⟨z,h⟩
    · unfold H
      rw [dite_eq_right h]
      split <;> rfl
  · exact fun t x => high (t,(P p).sec x) (show (3/4:ℝ) ≤ 1 by norm_num)


open FibreStableCone
open FibreSectionModel.Layer (trJoin)

def retract (c : Carry p) : Maps (P p) (fibreCone p) :=
  ⟨⟨fun z => c.H (1,z),c.H.continuous.comp (continuous_const.prodMk continuous_id)⟩,
    fun z => c.proj 1 z,c.sec 1,fun _ h => h.elim⟩

lemma left (c : Carry p) :
    Track (comp (retract p c) (unitMap (fibreCone p))) (compress p) := by
  refine ⟨⟨fun z => c.H (unitInterval.symm z.1,(unitMap _).map z.2),
    c.H.continuous.comp (unitInterval.continuous_symm.comp continuous_fst |>.prodMk
      ((unitMap _).map.continuous.comp continuous_snd))⟩,?_,?_,?_,?_,fun _ _ h => h.elim⟩
  · intro z
    change c.H (unitInterval.symm 0,_) = _
    rw [unitInterval.symm_zero]
    rfl
  · intro z
    change c.H (unitInterval.symm 1,_) = _
    rw [unitInterval.symm_one]
    exact c.start _
  · exact fun t z => c.proj _ _
  · intro t x
    change c.H (_, (unitMap _).map _) = _
    rw [(unitMap (fibreCone p)).based,c.sec]

lemma right (c : Carry p) :
    Track (comp (unitMap (fibreCone p)) (retract p c)) (onPaths (compress p)) := by
  let K : C((I × (P p).total) × I,X) :=
    ⟨fun z => z.1.2.val.2 (max z.1.1 z.2),
      continuous_eval.comp ((continuous_fst.snd.subtype_val.snd).prodMk
        (continuous_fst.fst.max continuous_snd))⟩
  let H : C(I × (P p).total,(P p).total) := ⟨fun z => ⟨(c.H z,K.curry z),by
    change (fibreCone p).proj (c.H (z.1,z.2)) = z.2.val.2 (max z.1 0)
    rw [max_eq_left (show (0 : I) ≤ z.1 from z.1.property.1)]
    exact c.proj _ _⟩,(c.H.continuous.prodMk K.curry.continuous).subtype_mk (fun z =>
      (c.proj z.1 z.2).trans (congrArg z.2.val.2 (max_eq_left (show (0 : I) ≤ z.1 from z.1.property.1)).symm))⟩
  have a (z : (P p).total) : H (1,z) =
      (comp (unitMap (fibreCone p)) (retract p c)).map z := by
    refine Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun t => ?_))
    change z.val.2 (max 1 t) = (fibreCone p).proj (c.H (1,z))
    rw [max_eq_left (show t ≤ (1 : I) from t.property.2),c.proj]
    rfl
  have b (z : (P p).total) : H (0,z) = (onPaths (compress p)).map z := by
    refine Subtype.ext (Prod.ext (c.start z) (ContinuousMap.ext fun t => ?_))
    exact congrArg z.val.2 (max_eq_right t.property.1)
  refine ⟨⟨fun z => H (unitInterval.symm z.1,z.2),H.continuous.comp
    ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd)⟩,?_,?_,?_,?_,
    fun _ _ h => h.elim⟩
  · intro z
    exact (congrArg (fun t => H (t,z)) unitInterval.symm_zero).trans (a z)
  · intro z
    exact (congrArg (fun t => H (t,z)) unitInterval.symm_one).trans (b z)
  · intro t z
    exact congrArg z.val.2 (max_eq_right (unitInterval.symm t).property.2)
  · exact fun t x => Subtype.ext (Prod.ext (c.sec _ x) rfl)

lemma finalTrack : Track (onPaths (compress p)) (ident (P p)) := by
  obtain ⟨H,a,b,d,s,_⟩ := compressTrack p
  refine ⟨⟨fun z => ⟨(H (z.1,z.2.val.1),z.2.val.2),(d _ _).trans z.2.property⟩,
    ((H.continuous.comp (continuous_fst.prodMk continuous_snd.subtype_val.fst)).prodMk
      continuous_snd.subtype_val.snd).subtype_mk _⟩,?_,?_,fun _ _ => rfl,?_,fun _ _ h => h.elim⟩
  · exact fun z => Subtype.ext (Prod.ext (a _) rfl)
  · exact fun z => Subtype.ext (Prod.ext (b _) rfl)
  · exact fun t x => Subtype.ext (Prod.ext (s t x) rfl)

theorem equivalence (hp : Fibration p) : ConeEquiv (P p) (fibreCone p) := by
  obtain ⟨c⟩ := carry p hp
  exact ⟨retract p c,unitMap _,trJoin (right p c) (finalTrack p),
    trJoin (left p c) (compressTrack p)⟩

end
end IndexGeometry.TOP08.CellPages.SectionIncidence.ConePaths

namespace IndexGeometry.TOP08.CellPages.SectionIncidence
open ThomFamily FibreEvaluationSpec SectionModel Topology P202.Cellular
open scoped unitInterval Classical
noncomputable section
universe u
set_option maxHeartbeats 1200000
variable {X Y : TopCat.{u}} {D E : Sectioned X} {U V : Sectioned Y} {f : C(Y,X)}

namespace Change
variable (a : Change f D U) (b : Change f E V)

def induced (g : Maps D E) := a.forget.read b g

lemma induced_comp (g : Maps D E) (h : Maps E D) :
    FibreStableCone.comp (b.induced a h) (a.induced b g) =
      a.induced a (FibreStableCone.comp h g) := by
  apply FibreStableCone.extMap
  intro z
  apply a.inject
  · exact ((FibreStableCone.comp _ _).over z).trans ((a.induced a _).over z).symm
  · refine (b.forget.read_down a h ((a.induced b g).map z)).trans ?_
    exact (congrArg h.map (a.forget.read_down b g z)).trans
      (a.forget.read_down a (FibreStableCone.comp h g) z).symm

lemma induced_id : a.induced a (ident D) = ident U := by
  apply FibreStableCone.extMap
  intro z
  exact a.up_down z

lemma induced_inverse (g : Maps D E) (h : Maps E D)
    (ht : Track (FibreStableCone.comp h g) (ident D)) :
    Track (FibreStableCone.comp (b.induced a h) (a.induced b g)) (ident U) := by
  rw [induced_comp]
  have e : Track (a.induced a (FibreStableCone.comp h g)) (a.induced a (ident D)) :=
    a.forget.readTrack a ht
  rwa [induced_id] at e

include a b in
lemma equiv (he : ConeEquiv D E) : ConeEquiv U V := by
  obtain ⟨g,h,gh,hg⟩ := he
  exact ⟨a.induced b g,b.induced a h,a.induced_inverse b g h gh,b.induced_inverse a h g hg⟩
end Change

theorem targetChange [T2Space X] [LocallyCompactSpace Y]
    (O : Operations.{u}) {Z : TopCat.{u}} (q : C(Z,X)) (hq : Fibration q)
    (f : C(Y,X)) (k : ℕ) :
    ConeEquiv (rebase f (target q k)) (target (ThomFamily.pull q f) k) := by
  have a := (rebaseChange f (target q k)).equiv ((coneChange q f).iterate k)
    ((ConePaths.equivalence q hq).shift O k)
  have b := (ConePaths.equivalence (ThomFamily.pull q f)
    (ThomLocalComparison.pullFib hq f)).shift O k
  obtain ⟨g,h,l,r⟩ := b
  exact DiskModel.chain a ⟨h,g,r,l⟩


section Assembly
open SectionDegree
variable [CWStructure X] {A B : TopCat.{u}} {p : C(A,X)} {q : C(B,X)}
  {O : Operations.{u}} {P : Precomposition O} {L : Cancellation O}
  {k l : ℕ} {b : ℤ}

def targetCoordinates (O : Operations.{u}) (p : C(A,X)) (hq : Fibration q)
    (k l : ℕ) (b : ℤ) (n : ℕ) (i : CellAt X n) :
    restrictionGroup n i p (target q k) l O (↑n-b) ≃+ diskCo O p q k l b n i :=
  (((targetChange O q hq (chart n i) k).shift O ((n:ℤ)-b).toNat).targetIso O
    (stage (Relative.obj (source (ThomFamily.pull p (chart n i)) l unitParam) (rim n))
      (-((n:ℤ)-b)).toNat)).some

def components (O : Operations.{u}) (p : C(A,X)) (hq : Fibration q)
    (k l : ℕ) (b : ℤ) (n : ℕ) :
    localRow O p q k l b n →+ (∀ i, diskCo O p q k l b n i) :=
  AddMonoidHom.pi fun i => (targetCoordinates O p hq k l b n i).toAddMonoidHom.comp
    (chartRestriction n i p (target q k) l O (↑n-b))

/-- Additive restriction from the actual layer, in the given coefficient frame.
The chosen layer presentations also conjugate the exact couple differential. -/
theorem restrictionPresentation (hp : Spherical p k) (hq : Spherical q l)
    (T : SectionTower O P L p q k l unitParam) (M : Coordinates (mapsAt O p q k l b)) :
    let s := comparisons O P L (source p l unitParam) (target q k)
    ∃ (e : ∀ n, coIndex T.C b n ≃+ localRow O p q k l b n)
      (a : ∀ n, coIndex T.C b n →+ (CellAt X n → M.constant)),
      (∀ n x, a n x = diskCoordinates M P L hp hq n
        (components O p hq.1 k l b n (e n x))) ∧
      ∀ n x, a (n+1) (coFirst T.C b n x) =
        diskCoordinates M P L hp hq (n+1)
          (components O p hq.1 k l b (n+1) (rowD s b n (e n x))) := by
  intro s
  obtain ⟨e,he⟩ := rowPresentation T s b
  refine ⟨e,fun n => (diskCoordinates M P L hp hq n).toAddMonoidHom.comp
    ((components O p hq.1 k l b n).comp (e n).toAddMonoidHom),fun n x => rfl,?_⟩
  intro n x
  rw [← he]
  rfl
end Assembly

end
end IndexGeometry.TOP08.CellPages.SectionIncidence

namespace IndexGeometry.TOP08.CellPages.SectionIncidence
open ThomFamily FibreEvaluationSpec SectionModel Topology
open scoped unitInterval Classical
noncomputable section
universe u v
set_option maxHeartbeats 1200000

/-- A family of paths with a specified running time. The transport will
be literally stationary wherever that time is zero. -/
structure Journey {X Y : TopCat.{u}} (f g : C(Y,X)) where
  d : C(Y,I)
  H : C(I × Y,X)
  start : ∀ y, H (0,y) = f y
  stop : ∀ y, H (d y,y) = g y

lemma Journey.fixed {X Y : TopCat.{u}} {f g : C(Y,X)} (J : Journey f g)
    {y} (h : J.d y = 0) : g y = f y := by
  rw [← J.stop y,h,J.start]

structure Motion {X Y : TopCat.{u}} {f g : C(Y,X)} (J : Journey f g) (D : Sectioned X) where
  move : C(Graph f D.proj,D.total)
  proj : ∀ z, D.proj (move z) = g z.val.1
  sec : ∀ y, move ⟨(y,D.sec (f y)),(D.law _).symm⟩ = D.sec (g y)
  fixed : ∀ z, J.d z.val.1 = 0 → move z = z.val.2

def Mobile {X : TopCat.{u}} (D : Sectioned X) : Prop :=
  ∀ {Y : TopCat.{u}} [LocallyCompactSpace Y] {f g : C(Y,X)} (J : Journey f g),
    Nonempty (Motion J D)

lemma coneMobile {X U : TopCat.{u}} [T2Space X] (p : C(U,X)) (hp : Fibration p) :
    Mobile (fibreCone p) := by
  intro Y _ f g J
  let Z := pullTotal p f
  let H : C(I × Z,X) := ⟨fun z => J.H (z.1,z.2.val.1),
    J.H.continuous.comp (continuous_fst.prodMk continuous_snd.subtype_val.fst)⟩
  obtain ⟨L,h₀,hL⟩ := hp Z H ⟨fun z => z.val.2,continuous_subtype_val.snd⟩
    fun z => z.property.symm.trans (J.start z.val.1).symm
  let a : C(Z,pullTotal p g) :=
    ⟨fun z => ⟨(z.val.1,L (J.d z.val.1,z)),((hL _ _).trans (J.stop z.val.1)).symm⟩,
      (continuous_subtype_val.fst.prodMk (L.continuous.comp
        ((J.d.continuous.comp continuous_subtype_val.fst).prodMk continuous_id))).subtype_mk _⟩
  let v := coneMap (p := cp p f) (q := cp p g) a (fun _ => rfl)
  let e := coneChange p f
  let b := coneChange p g
  have fix (z : (fibreCone (cp p f)).total)
      (hz : J.d ((fibreCone (cp p f)).proj z) = 0) : b.down (v.map z) = e.down z := by
    induction z using Quot.ind with
    | _ z =>
      rcases z with (y|y)|⟨t,u⟩
      · exact congrArg (centre p) (J.fixed (y := y) hz)
      · exact congrArg (fibreCone p).sec (J.fixed (y := y) hz)
      · change radius p (t,L (J.d u.val.1,u)) = radius p (t,u.val.2)
        rw [show J.d u.val.1 = 0 from hz,h₀]
        rfl
  refine ⟨⟨b.down.comp (v.map.comp e.up),?_,?_,?_⟩⟩
  · intro z
    exact (b.proj _).trans (congrArg g ((v.over _).trans (e.up_proj z)))
  · intro y
    exact (congrArg (fun z => b.down (v.map z)) (e.up_sec y)).trans
      ((congrArg b.down (v.based _)).trans (b.sec _))
  · intro z hz
    exact (fix _ (by rw [e.up_proj]; exact hz)).trans (e.down_up z)

section ShapeMotion
variable {X Y : TopCat.{max u v}} {D : Sectioned X} {K : Type v} [TopologicalSpace K]
    {A : Set K} {f g : C(Y,X)} {J : Journey f g}
    (s : Shape D A) (m : Motion J D)

def Shape.travel (s : Shape D A) (m : Motion J D)
    (z : Graph f (s.obj.proj ∘ Quot.mk s.R)) : s.obj.total :=
  match z with
  | ⟨(y,.inl _),_⟩ => s.obj.sec (g y)
  | ⟨(y,.inr (k,a)),h⟩ => s.put (k,m.move ⟨(y,a),h⟩)

variable [T2Space X] [LocallyCompactSpace Y]

def Shape.motionMap : C(Graph f s.obj.proj,s.obj.total) := by
  refine liftGraph s.obj.proj (fun y => s.obj.sec (g y)) (s.travel m) ?_ ?_
  · apply graphSum (s.obj.proj.continuous.comp (continuous_quot_mk (r := s.R)))
    · exact s.obj.sec.continuous.comp (g.continuous.comp continuous_subtype_val.fst)
    · exact s.put.continuous.comp (continuous_subtype_val.snd.fst.prodMk
        (m.move.continuous.comp ((continuous_subtype_val.fst.prodMk
          continuous_subtype_val.snd.snd).subtype_mk fun z => z.property)))
  · intro a b h y ha hb
    rcases s.cases a b h with ⟨k,hk,z,rfl,rfl⟩ | ⟨k,x,rfl,rfl⟩
    · exact (s.put_param k hk _).trans (congrArg s.obj.sec (m.proj ⟨(y,z),ha⟩))
    · change f y = x at hb
      subst x
      exact (congrArg (fun z => s.put (k,z)) (m.sec y)).trans (s.put_axis k _)

lemma Shape.motionMap_mk (y : Y) (z) (h : f y = s.obj.proj (Quot.mk s.R z)) :
    s.motionMap m ⟨(y,Quot.mk _ z),h⟩ = s.travel m ⟨(y,z),h⟩ := by
  unfold Shape.motionMap
  erw [liftGraph_mk]

def Shape.motion : Motion J s.obj where
  move := s.motionMap m
  proj := by
    rintro ⟨⟨y,z⟩,h⟩
    induction z using Quot.ind with
    | _ z =>
      rw [Shape.motionMap_mk]
      rcases z with x|⟨k,a⟩
      · rfl
      · exact m.proj ⟨(y,a),h⟩
  sec y := s.motionMap_mk m y (.inl (f y)) rfl
  fixed := by
    rintro ⟨⟨y,z⟩,h⟩ hz
    induction z using Quot.ind with
    | _ z =>
      rw [Shape.motionMap_mk]
      rcases z with x|⟨k,a⟩
      · exact congrArg s.obj.sec ((J.fixed (y := y) hz).trans h)
      · exact congrArg (fun z => s.put (k,z)) (m.fixed ⟨(y,a),h⟩ hz)

end ShapeMotion


section Propagation
open JointGeometry.Spectra.Specs
variable {X Y : TopCat.{u}} {D : Sectioned X}

lemma Mobile.suspend [T2Space X] (m : Mobile D) : Mobile D.suspend := by
  intro Y _ f g J
  exact ⟨(Shape.susp D).motion (m J).some⟩

lemma Mobile.tensor [T2Space X] (m : Mobile D) (W : BasedSpace.{u}) :
    Mobile (tensor D W) := by
  intro Y _ f g J
  exact ⟨(Shape.paramShape D W).motion (m J).some⟩

lemma Mobile.stage [T2Space X] (m : Mobile D) (n : ℕ) :
    Mobile (stage D n) := by
  induction n with
  | zero => exact m
  | succ n ih => exact ih.suspend

lemma Mobile.loop (m : Mobile D) : Mobile (loops D) := by
  intro Y _ f g J
  obtain ⟨a⟩ := m J
  let W := Graph f (loops D).proj
  let v (w : W) (t : I) : Graph f D.proj :=
    ⟨(w.val.1,w.val.2.val t),w.property.trans (w.val.2.property.2.2 t).symm⟩
  have cw : Continuous (fun w : W => w.val.2) := continuous_subtype_val.snd
  have cv : Continuous (fun z : (loops D).total => z.val) := continuous_subtype_val
  let K : C(W × I,D.total) := ⟨fun z => a.move (v z.1 z.2),
    a.move.continuous.comp ((continuous_fst.subtype_val.fst.prodMk
      (continuous_eval.comp (((cv.comp cw).comp continuous_fst).prodMk
        continuous_snd))).subtype_mk _)⟩
  have k0 (w : W) : K.curry w 0 = D.sec (g w.val.1) := by
    refine Eq.trans ?_ (a.sec w.val.1)
    exact congrArg a.move (Subtype.ext (Prod.ext rfl
      (w.val.2.property.1.trans (congrArg D.sec w.property.symm))))
  let h (w : W) : LoopTotal D := by
    refine ⟨K.curry w,?_,?_,?_⟩
    · exact (k0 w).trans (congrArg D.sec (a.proj (v w 0))).symm
    · exact congrArg a.move (Subtype.ext (Prod.ext rfl w.val.2.property.2.1))
    · exact fun t => (a.proj (v w t)).trans (a.proj (v w 0)).symm
  refine ⟨⟨⟨h,K.curry.continuous.subtype_mk _⟩,?_,?_,?_⟩⟩
  · exact fun w => a.proj (v w 0)
  · exact fun y => Subtype.ext (ContinuousMap.ext fun _ => a.sec y)
  · exact fun w hw => Subtype.ext (ContinuousMap.ext fun t => a.fixed (v w t) hw)

lemma Mobile.iter (m : Mobile D) (n : ℕ) : Mobile (iter D n) := by
  induction n generalizing D with
  | zero => exact m
  | succ n ih => exact ih m.loop

end Propagation

section Extension
variable {X Y : TopCat.{u}} [LocallyCompactSpace Y] {f : C(Y,X)}
    {D E : Sectioned X} {S : Set Y}

abbrev overSet (f : C(Y,X)) (S : Set Y) : C(TopCat.of S,X) := f.comp (show C(S,Y) from
  ⟨Subtype.val,continuous_subtype_val⟩)

/-- Transport the argument to a retract and the value back along the
return journey. Both motions have zero duration on the retract. -/
theorem extendOver (m : Mobile D) (n : Mobile E)
    (r : C(Y,S)) (hr : ∀ y : S, r y.val = y)
    (J : Journey f ((overSet f S).comp r)) (K : Journey ((overSet f S).comp r) f)
    (hJ : ∀ y : S, J.d y.val = 0) (hK : ∀ y : S, K.d y.val = 0)
    (a : OverMap (Y := TopCat.of S) (overSet f S) (rebase (Y := TopCat.of S) (overSet f S) D) E) :
    ∃ b : OverMap f (rebase f D) E, ∀ z : Graph (Y := TopCat.of S) (overSet f S) D.proj,
      b.val ⟨(z.val.1.val,z.val.2),z.property⟩ = a.val z := by
  obtain ⟨u⟩ := m J
  obtain ⟨v⟩ := n K
  let F : C(Graph f D.proj,Graph (Y := TopCat.of S) (overSet f S) D.proj) :=
    ⟨fun z => ⟨(r z.val.1,u.move z),(u.proj z).symm⟩,
      ((r.continuous.comp continuous_subtype_val.fst).prodMk u.move.continuous).subtype_mk _⟩
  let G : C(Graph f D.proj,Graph ((overSet f S).comp r) E.proj) :=
    ⟨fun z => ⟨(z.val.1,a.val (F z)),(a.proj (F z)).symm⟩,
      (continuous_subtype_val.fst.prodMk (a.val.continuous.comp F.continuous)).subtype_mk _⟩
  refine ⟨⟨v.move.comp G,fun z => v.proj (G z),?_⟩,?_⟩
  · intro y
    have e : F ((rebase f D).sec y) = (rebase (Y := TopCat.of S) (overSet f S) D).sec (r y) :=
      Subtype.ext (Prod.ext rfl (u.sec y))
    refine Eq.trans ?_ (v.sec y)
    exact congrArg v.move (Subtype.ext (Prod.ext rfl
      ((congrArg a.val e).trans (a.sec _))))
  · intro z
    let w : Graph f D.proj := ⟨(z.val.1.val,z.val.2),z.property⟩
    exact (v.fixed (G w) (hK z.val.1)).trans
      (congrArg a.val (show F w = z from Subtype.ext
        (Prod.ext (hr z.val.1) (u.fixed w (hJ z.val.1)))))

end Extension
end
end IndexGeometry.TOP08.CellPages.SectionIncidence

namespace IndexGeometry.TOP08.CellPages.SectionIncidence
open ThomFamily FibreEvaluationSpec SectionModel Topology P202.Cellular
open scoped unitInterval Classical
noncomputable section
universe u
set_option maxHeartbeats 1200000
variable {X Y : TopCat.{u}} {f g : C(Y,X)}

def Journey.reverse (J : Journey f g) : Journey g f where
  d := J.d
  H := ⟨fun z => J.H (Set.projIcc 0 1 zero_le_one ((J.d z.2 : ℝ)-z.1),z.2),by fun_prop⟩
  start y := by
    change J.H (Set.projIcc 0 1 zero_le_one ((J.d y : ℝ)-(0:I).val),y) = _
    simpa [Set.projIcc_val] using J.stop y
  stop y := by
    change J.H (Set.projIcc 0 1 zero_le_one ((J.d y : ℝ)-(J.d y).val),y) = _
    simpa using J.start y

namespace Prism
open P202.Topology.HomotopyExtension
variable (n : ℕ)
abbrev Box := TopCat.of (disk.{u} n × I)
def wall : Set (Box.{u} n) := {w | w.2 = 0 ∨ w.1 ∈ rim n}
def raw : C(Box.{u} n,Disk n × I) :=
  ⟨fun w => (w.1.down,w.2),(continuous_uliftDown.comp continuous_fst).prodMk continuous_snd⟩

def retract : C(Box.{u} n,wall n) := by
  let R := (cylinderRetract n).comp (raw.{u} n)
  have h (w : Box.{u} n) : (ULift.up.{u} (R w).1,(R w).2) ∈ wall n := by
    rcases cylinderRetract_mem n (raw n w) with h|h
    · exact .inl h
    · exact .inr ((DiskModel.rim_iff n _).mpr h)
  exact ⟨fun w => ⟨_,h w⟩,
    ((continuous_uliftUp.comp R.continuous.fst).prodMk R.continuous.snd).subtype_mk h⟩

lemma raw_wall (y : wall.{u} n) :
    (raw n y.val).2 = 0 ∨ ‖(raw n y.val).1.val‖ = 1 :=
  y.property.imp id ((DiskModel.rim_iff n y.val.1).mp)

lemma retract_fixed (y : wall.{u} n) : retract n y.val = y := by
  have h := cylinderRetract_fixed n _ (raw_wall n y)
  exact Subtype.ext (Prod.ext (ULift.ext (congrArg Prod.fst h)) (congrArg (fun z : Disk n × I => z.2) h))

def scale (w : Box.{u} n) := rayScale n (raw n w)

@[fun_prop] lemma scale_continuous : Continuous (scale.{u} n) := by
  unfold scale rayScale
  apply Continuous.div continuous_const
  · fun_prop
  · exact fun w => (ray_denom_pos n (raw n w)).ne'

lemma scaleBounds (w : Box.{u} n) : 1 ≤ scale n w ∧ scale n w ≤ 2 := by
  let z := raw n w
  have h := rayScale_mul n z
  have p := rayScale_pos n z
  have t := z.2.property.1
  have t' := z.2.property.2
  have lower : 1 ≤ max (2 - z.2.val) (2 * ‖z.1.val‖) :=
    le_trans (by linarith : (1:ℝ) ≤ 2-z.2.val) (le_max_left _ _)
  have upper : max (2 - z.2.val) (2 * ‖z.1.val‖) ≤ 2 :=
    max_le (by linarith) (by linarith [disk_norm_le n z.1])
  change 1 ≤ rayScale n z ∧ rayScale n z ≤ 2
  constructor <;> nlinarith

def duration : C(Box.{u} n,I) := by
  have h (w : Box.{u} n) : scale n w - 1 ∈ I := by
    constructor <;> linarith [(scaleBounds n w).1,(scaleBounds n w).2]
  exact ⟨fun w => ⟨_,h w⟩,((scale_continuous n).sub continuous_const).subtype_mk h⟩

lemma duration_zero (y : wall.{u} n) : duration n y.val = 0 := by
  have he : scale n y.val = 1 := by
    unfold scale rayScale
    rcases raw_wall n y with h|h
    · rw [h]
      rw [show (0:I).val = 0 from rfl,sub_zero]
      rw [max_eq_left (by linarith [disk_norm_le n (raw n y.val).1])]
      norm_num
    · rw [h,mul_one,max_eq_right (by linarith [(raw n y.val).2.property.1])]
      norm_num
  exact Subtype.ext (sub_eq_zero.mpr he)

def radial : C(I × Box.{u} n,disk.{u} n) := by
  let r (z : I × Box.{u} n) := 1 + min z.1.val (duration n z.2).val
  have cont : Continuous r := by unfold r; fun_prop
  have mem (z : I × Box.{u} n) : r z • z.2.1.down.val ∈
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    have h : 0 ≤ r z := add_nonneg zero_le_one (le_min z.1.property.1 (duration n z.2).property.1)
    have e : r z ≤ scale n z.2 := by
      have hm := min_le_right z.1.val (duration n z.2).val
      change _ ≤ scale n z.2 - 1 at hm
      unfold r
      linarith
    rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg h]
    exact (mul_le_mul_of_nonneg_right e (norm_nonneg _)).trans (rayScale_bounds n (raw n z.2)).1
  exact ⟨fun z => ⟨⟨_,mem z⟩⟩,continuous_uliftUp.comp
    ((cont.smul (continuous_uliftDown.comp continuous_snd.fst).subtype_val).subtype_mk _)⟩

def journey (a : C(disk.{u} n,X)) :
    Journey (Y := Box.{u} n) (a.comp ⟨Prod.fst,continuous_fst⟩)
      ((overSet (Y := Box.{u} n) (a.comp ⟨Prod.fst,continuous_fst⟩) (wall n)).comp
        (retract n)) where
  d := duration n
  H := a.comp (radial n)
  start w := by
    apply congrArg a
    apply ULift.ext
    apply Subtype.ext
    change (1 + min (0:I).val (duration n w).val) • w.1.down.val = w.1.down.val
    rw [show (0:I).val = 0 from rfl,min_eq_left (duration n w).property.1]
    simp
  stop w := by
    apply congrArg a
    apply ULift.ext
    apply Subtype.ext
    change (1 + min (duration n w).val (duration n w).val) • w.1.down.val =
      scale n w • w.1.down.val
    rw [min_self]
    exact congrArg (fun r : ℝ => r • w.1.down.val)
      (show 1 + (scale n w - 1) = scale n w by ring)


variable {D E : Sectioned X} (a : C(disk.{u} n,X))
abbrev along : C(Box.{u} n,X) := a.comp ⟨Prod.fst,continuous_fst⟩
abbrev around : C(TopCat.of (wall.{u} n),X) := overSet (Y := Box.{u} n) (along n a) (wall n)

theorem extension (m : Mobile D) (k : Mobile E)
    (v : OverMap (around n a) (rebase (around n a) D) E) :
    ∃ b : OverMap (along n a) (rebase (along n a) D) E,
      ∀ z : Graph (around n a) D.proj,
        b.val ⟨(z.val.1.val,z.val.2),z.property⟩ = v.val z :=
  extendOver m k (retract n) (retract_fixed n) (journey n a) (journey n a).reverse
    (duration_zero n) (duration_zero n) v

abbrev Dom (D : Sectioned X) := rebase a D
abbrev Boundary (D : Sectioned X) := Relative.part (Dom n a D) (rim n)
abbrev Side (D : Sectioned X) := Graph (around n a) D.proj

def proj (D : Sectioned X) : C(Side n a D,(Dom n a D).total) :=
  ⟨fun z => ⟨(z.val.1.val.1,z.val.2),z.property⟩,
    (continuous_subtype_val.fst.subtype_val.fst.prodMk continuous_subtype_val.snd).subtype_mk _⟩

def time (D : Sectioned X) : C(Side n a D,I) :=
  ⟨fun z => z.val.1.val.2,continuous_subtype_val.fst.subtype_val.snd⟩

def coord (D : Sectioned X) : C(Side n a D,disk.{u} n) :=
  ⟨fun z => z.val.1.val.1,continuous_subtype_val.fst.subtype_val.fst⟩

lemma rimClosed : IsClosed (rim.{u} n) := by
  have e : rim.{u} n = {z : disk.{u} n | ‖z.down.val‖ = 1} :=
    Set.ext (DiskModel.rim_iff n)
  rw [e]
  exact isClosed_eq (continuous_uliftDown.subtype_val.norm) continuous_const

variable (F : OverMap a (Dom n a D) E)
  (H : C(I × Boundary n a D,E.total))
  (start : ∀ z, H (0,z) = F.val z.val)
  (hp : ∀ t z, E.proj (H (t,z)) = a z.val.val.1)
  (hs : ∀ t (x : rim.{u} n),
    H (t,Relative.axisPoint (Dom n a D) (rim n) x) = E.sec (a x.val))

def wallValue (z : Side n a D) :=
  if h : coord n a D z ∈ rim n then H (time n a D z,⟨proj n a D z,h⟩)
  else F.val (proj n a D z)

include start in
lemma wall_bottom (z : Side n a D) (hz : time n a D z = 0) :
    wallValue n a F H z = F.val (proj n a D z) := by
  unfold wallValue
  split
  · rw [hz,start]
  · rfl

lemma wall_side (z : Side n a D) (hz : coord n a D z ∈ rim n) :
    wallValue n a F H z = H (time n a D z,⟨proj n a D z,hz⟩) := dite_eq_left hz

include start in
lemma wallContinuous : Continuous (wallValue n a F H) := by
  let A := time n a D ⁻¹' {0}
  let B := coord n a D ⁻¹' rim n
  have cA : ContinuousOn (wallValue n a F H) A :=
    (F.val.continuous.comp (proj n a D).continuous).continuousOn.congr (wall_bottom n a F H start)
  have cB : ContinuousOn (wallValue n a F H) B := by
    rw [continuousOn_iff_continuous_domRestrict]
    let b : C(B,I × Boundary n a D) :=
      ⟨fun z => (time n a D z.val,⟨proj n a D z.val,z.property⟩),
        ((time n a D).continuous.comp continuous_subtype_val).prodMk
          (((proj n a D).continuous.comp continuous_subtype_val).subtype_mk _)⟩
    exact (H.continuous.comp b.continuous).congr fun z =>
      (wall_side n a F H z.val z.property).symm
  apply continuousOn_univ.mp
  exact (cA.union_of_isClosed cB (isClosed_singleton.preimage (time n a D).continuous)
    ((rimClosed n).preimage (coord n a D).continuous)).mono fun z _ => z.val.1.property

def wallMap (start : ∀ z, H (0,z) = F.val z.val)
    (hp : ∀ t z, E.proj (H (t,z)) = a z.val.val.1)
    (hs : ∀ t (x : rim.{u} n),
      H (t,Relative.axisPoint (Dom n a D) (rim n) x) = E.sec (a x.val)) :
    OverMap (around n a) (rebase (around n a) D) E := by
  refine ⟨⟨wallValue n a F H,wallContinuous n a F H start⟩,?_,?_⟩
  · intro z
    change E.proj (wallValue _ _ _ _ z) = _
    unfold wallValue
    split
    · exact hp _ _
    · exact F.proj _
  · intro x
    change wallValue _ _ _ _ _ = _
    unfold wallValue
    split
    · next hx => exact hs x.val.2 ⟨x.val.1,hx⟩
    · exact F.sec x.val.1


def switch (D : Sectioned X) :
    C(I × (Dom n a D).total,Graph (along n a) D.proj) :=
  ⟨fun z => ⟨((z.2.val.1,z.1),z.2.val.2),z.2.property⟩,
    ((continuous_snd.subtype_val.fst.prodMk continuous_fst).prodMk
      continuous_snd.subtype_val.snd).subtype_mk _⟩

include start hp hs in
theorem extend (m : Mobile D) (k : Mobile E) :
    ∃ G : C(I × (Dom n a D).total,E.total),
      (∀ z, G (0,z) = F.val z) ∧
      (∀ t z, E.proj (G (t,z)) = a z.val.1) ∧
      (∀ t y, G (t,(Dom n a D).sec y) = E.sec (a y)) ∧
      ∀ t (z : Boundary n a D), G (t,z.val) = H (t,z) := by
  obtain ⟨b,hb⟩ := extension n a m k (wallMap n a F H start hp hs)
  refine ⟨b.val.comp (switch n a D),?_,fun t z => b.proj (switch n a D (t,z)),
    fun t y => b.sec (y,t),?_⟩
  · intro z
    let w : Side n a D := ⟨(⟨(z.val.1,0),.inl rfl⟩,z.val.2),z.property⟩
    exact (hb w).trans (wall_bottom n a F H start w rfl)
  · intro t z
    let w : Side n a D := ⟨(⟨(z.val.val.1,t),.inr z.property⟩,z.val.val.2),z.val.property⟩
    exact (hb w).trans (wall_side n a F H w z.property)

end Prism

open Relative FibreSectionModel.Layer

structure OverTrack {D : Sectioned Y} {E : Sectioned X} (a b : OverMap f D E) where
  H : C(I × D.total,E.total)
  start : ∀ z, H (0,z) = a.val z
  stop : ∀ z, H (1,z) = b.val z
  proj : ∀ t z, E.proj (H (t,z)) = f (D.proj z)
  sec : ∀ t y, H (t,D.sec y) = E.sec (f y)

section
variable {D : Sectioned Y} {E : Sectioned X} {A : Set Y}

def flat (F : OverMap f D E) (hf : ∀ z : part D A, F.val z.val = E.sec (f (D.proj z.val))) :
    OverMap f (obj D A) E := by
  let b : C(I × part D A,E.total) := ⟨fun z => E.sec (f (D.proj z.2.val)),
    E.sec.continuous.comp (f.continuous.comp (D.proj.continuous.comp continuous_snd.subtype_val))⟩
  refine ⟨⟨Quot.lift (Sum.elim F.val b) ?_,continuous_quot_lift _
    (F.val.continuous.sumElim b.continuous)⟩,?_,F.sec⟩
  · intro _ _ h
    cases h with
    | bottom z => exact (hf z).symm
    | top z => exact (F.sec _).symm
    | axis t x =>
      exact (congrArg (fun y => E.sec (f y)) (D.law x.val)).trans (F.sec _).symm
  · intro z
    induction z using Quot.ind with
    | _ z =>
      rcases z with z|⟨t,z⟩
      · exact F.proj z
      · exact E.law _

theorem straighten (v : OverMap f (obj D A) E) (G : C(I × D.total,E.total))
    (h₀ : ∀ z, G (0,z) = v.val ((includeBase D A).map z))
    (hp : ∀ t z, E.proj (G (t,z)) = f (D.proj z))
    (hs : ∀ t y, G (t,D.sec y) = E.sec (f y))
    (hc : ∀ t (z : part D A), G (t,z.val) = v.val (cylinder D A (t,z))) :
    ∃ (F : OverMap f D E) (hf : ∀ z : part D A, F.val z.val = E.sec (f (D.proj z.val))),
      Nonempty (OverTrack v (flat F hf)) := by
  let F : OverMap f D E :=
    ⟨⟨fun z => G (1,z),G.continuous.comp (continuous_const.prodMk continuous_id)⟩,hp 1,hs 1⟩
  have hf (z : part D A) : F.val z.val = E.sec (f (D.proj z.val)) :=
    (hc 1 z).trans ((congrArg v.val (cc1 D A z)).trans (v.sec _))
  let b : C((I × part D A) × I,E.total) :=
    ⟨fun w => v.val (cylinder D A (max w.1.1 w.2,w.1.2)),
      v.val.continuous.comp ((cylinder D A).continuous.comp
        ((continuous_fst.fst.max continuous_snd).prodMk continuous_fst.snd))⟩
  let u : C(D.total,C(I,E.total)) := (G.comp (show C(D.total × I,I × D.total) from ⟨Prod.swap,continuous_swap⟩)).curry
  let w : C((obj D A).total,C(I,E.total)) := by
    refine ⟨Quot.lift (Sum.elim u b.curry) ?_,continuous_quot_lift _
      (u.continuous.sumElim b.curry.continuous)⟩
    intro _ _ h
    apply ContinuousMap.ext
    intro t
    cases h with
    | bottom z =>
      exact (congrArg (fun r => v.val (cc D A r z))
        (max_eq_right (show (0:I) ≤ t from t.property.1))).trans (hc t z).symm
    | top z =>
      exact (congrArg (fun r => v.val (cc D A r z))
        (max_eq_left (show t ≤ (1:I) from t.property.2))).trans
        ((congrArg v.val (cc1 D A z)).trans ((v.sec _).trans (hs t _).symm))
    | axis r x =>
      exact (congrArg v.val (cca D A (max r t) x)).trans
        ((v.sec _).trans (hs t _).symm)
  refine ⟨F,hf,⟨⟨w.uncurry.comp ⟨Prod.swap,continuous_swap⟩,?_,?_,?_,hs⟩⟩⟩
  · intro z
    induction z using Quot.ind with
    | _ z =>
      rcases z with z|⟨r,z⟩
      · exact h₀ z
      · exact congrArg (fun s => v.val (cc D A s z))
          (max_eq_left (show (0:I) ≤ r from r.property.1))
  · intro z
    induction z using Quot.ind with
    | _ z =>
      rcases z with z|⟨r,z⟩
      · rfl
      · exact (congrArg (fun s => v.val (cc D A s z))
          (max_eq_right (show r ≤ (1:I) from r.property.2))).trans
          ((congrArg v.val (cc1 D A z)).trans (v.sec _))
  · intro t z
    induction z using Quot.ind with
    | _ z =>
      rcases z with z|⟨r,z⟩
      · exact hp t z
      · exact v.proj (cc D A (max r t) z)
end


section DiskAssembly
variable {D E : Sectioned X} {n : ℕ}

abbrev DiskMap (a : C(disk.{u} n,X)) (D E : Sectioned X) :=
  OverMap a (obj (Prism.Dom n a D) (rim n)) E

theorem absorb (m : Mobile D) (k : Mobile E)
    (a : C(disk.{u} n,X)) (v : DiskMap a D E) :
    ∃ (F : OverMap a (Prism.Dom n a D) E)
      (hf : ∀ z : Prism.Boundary n a D, F.val z.val = E.sec (a z.val.val.1)),
      Nonempty (OverTrack v (flat (A := rim n) F hf)) := by
  let W := Prism.Dom n a D
  let F : OverMap a W E := ⟨v.val.comp (includeBase W (rim n)).map,
    fun z => v.proj ((includeBase W (rim n)).map z),v.sec⟩
  let H := v.val.comp (cylinder W (rim n))
  obtain ⟨G,h₀,hp,hs,hc⟩ := Prism.extend n a F H
    (fun z => congrArg v.val (cc0 W (rim n) z))
    (fun t z => v.proj (cc W (rim n) t z))
    (fun t x => (congrArg v.val (cca W (rim n) t x)).trans (v.sec _)) m k
  exact straighten v G h₀ hp hs hc

variable [CWStructure X] (n : ℕ)
def observe (v : Maps (localObj D (stepIncl n)) E) (i : CellAt X n) :
    DiskMap (chart n i) D E where
  val := v.map.comp (localChart n D i).val
  proj z := (v.over _).trans ((localChart n D i).proj z)
  sec y := (congrArg v.map ((localChart n D i).sec y)).trans (v.based _)

def localPoint (D : Sectioned X) (i : CellAt X n) :
    C(OnDisk D n i,(Prism.Dom n (chart n i) D).total) :=
  ⟨fun z => ⟨(z.val.1,z.val.2.val),z.property⟩,
    (continuous_subtype_val.fst.prodMk continuous_subtype_val.snd.subtype_val).subtype_mk _⟩

def zeroData
    (F : ∀ i : CellAt X n, OverMap (chart n i) (Prism.Dom n (chart n i) D) E)
    (hf : ∀ i (z : Prism.Boundary n (chart n i) D),
      (F i).val z.val = E.sec (chart n i z.val.val.1)) : Data D E n where
  H := ⟨fun z => E.sec (D.proj z.2.val),E.sec.continuous.comp
    (D.proj.continuous.comp continuous_snd.subtype_val)⟩
  stop _ := rfl
  fibre _ _ := E.law _
  axis _ x := congrArg E.sec (D.law x.val)
  f i := (F i).val.comp (localPoint n D i)
  fibreMap i z := ((F i).proj _).trans z.property
  based i z x h := by
    have e : chart n i z.val.1 = x.val := z.property.trans
      ((congrArg (baseMap D n) h).trans (D.law x.val))
    have q : localPoint n D i z = (Prism.Dom n (chart n i) D).sec z.val.1 :=
      Subtype.ext (Prod.ext rfl ((congrArg Subtype.val h).trans (congrArg D.sec e.symm)))
    exact (congrArg (F i).val q).trans (((F i).sec _).trans (congrArg E.sec e))
  start i z h := (hf i ⟨localPoint n D i z,h⟩).trans (congrArg E.sec z.property)


variable [Finite (Σ m, Cell X m)]

theorem assembleFlat
    (F : ∀ i : CellAt X n, OverMap (chart n i) (Prism.Dom n (chart n i) D) E)
    (hf : ∀ i (z : Prism.Boundary n (chart n i) D),
      (F i).val z.val = E.sec (chart n i z.val.val.1)) :
    ∃ v : Maps (localObj D (stepIncl n)) E, ∀ i,
      observe n v i = flat (A := rim n) (F i) (hf i) := by
  obtain ⟨v,hv⟩ := (diskData D E n).surjective (zeroData n F hf)
  refine ⟨v,?_⟩
  intro i
  have ext {Y : TopCat.{u}} {a : C(Y,X)} {T : Sectioned Y}
      {w w' : OverMap a T E} (h : ∀ z, w.val z = w'.val z) : w = w' := by
    cases w
    cases w'
    congr
    exact ContinuousMap.ext h
  apply ext
  intro z
  induction z using Quot.ind with
  | _ z =>
    rcases z with z|⟨t,z⟩
    · let y : OnDisk D n i :=
        ⟨(z.val.1,⟨z.val.2,z.property ▸ chartUpper n i z.val.1⟩),z.property⟩
      exact congrArg (fun d : Data D E n => d.f i y) hv
    · let w : part D (lower X n) :=
        ⟨z.val.val.2,z.val.property ▸ chartLower n i z.property⟩
      exact (congrArg (fun d : Data D E n => d.H (t,w)) hv).trans
        (congrArg E.sec z.val.property.symm)

/-- Independent disk maps with arbitrary rim homotopies are restrictions
of a single layer map up to homotopy over the characteristic maps. -/
theorem assembleDisks (m : Mobile D) (k : Mobile E)
    (v : ∀ i : CellAt X n, DiskMap (chart n i) D E) :
    ∃ w : Maps (localObj D (stepIncl n)) E, ∀ i,
      Nonempty (OverTrack (v i) (observe n w i)) := by
  choose F hF h using fun i => absorb m k (chart n i) (v i)
  obtain ⟨w,hw⟩ := assembleFlat n F hF
  exact ⟨w,fun i => by rw [hw]; exact h i⟩

end DiskAssembly
end
end IndexGeometry.TOP08.CellPages.SectionIncidence

namespace IndexGeometry.TOP08.CellPages.SectionIncidence
open ThomFamily FibreEvaluationSpec SectionModel Topology P202.Cellular
open scoped unitInterval Classical
noncomputable section
universe u
set_option maxHeartbeats 1200000

variable {X Y : TopCat.{u}} {f : C(Y,X)}
    {U V : Sectioned Y} {D E : Sectioned X}

def OverMap.post (a : OverMap f U D) (v : Maps D E) : OverMap f U E :=
  ⟨v.map.comp a.val,fun z => (v.over _).trans (a.proj z),
    fun y => (congrArg v.map (a.sec y)).trans (v.based _)⟩

def OverMap.curry (v : OverMap f U.suspend E) : OverMap f U (loops E) := by
  let u := v.val.comp (U.latitude.comp (show C(U.total × I,I × U.total) from
    ⟨Prod.swap,continuous_swap⟩))
  have p (z : U.total) (t : I) : E.proj (u (z,t)) = f (U.proj z) :=
    v.proj (U.latitude (t,z))
  have e (z : U.total) : u (z,0) = E.sec (f (U.proj z)) :=
    (congrArg v.val (FibreStableCone.lat0 z)).trans (v.sec _)
  refine ⟨⟨fun z => ⟨u.curry z,?_,?_,?_⟩,u.curry.continuous.subtype_mk _⟩,fun z => p z 0,?_⟩
  · exact (e z).trans (congrArg E.sec (p z 0).symm)
  · exact (congrArg v.val (FibreStableCone.lat1 z)).trans ((v.sec _).trans (e z).symm)
  · exact fun t => (p z t).trans (p z 0).symm
  · exact fun y => Subtype.ext (ContinuousMap.ext fun t =>
      (congrArg v.val (FibreStableCone.axis U t y)).trans (v.sec y))

lemma deloop {O : Operations.{u}} (J : Adjunction O) (w : Maps D (loops E)) :
    ∃ g : Maps D.suspend E, ∀ t z, g.map (D.latitude (t,z)) = (w.map z).val t := by
  obtain ⟨g,hg⟩ := (J.e D E 1).surjective w
  obtain ⟨v,hv,ev⟩ := J.succ D E 0 g
  erw [hg,J.zero] at hv
  clear hg
  subst w
  exact ⟨g,fun t z => (ev z t).symm⟩

/-- Uncurry the whole homotopy, including its section condition. -/
def overDeloop {v w : OverMap f U.suspend E} (h : OverTrack v.curry w.curry) :
    OverTrack v w := by
  let l : C((I × U.total) × I,E.total) :=
    ⟨fun z => (h.H (z.2,z.1.2)).val z.1.1,
      continuous_eval.comp ((continuous_subtype_val.comp
        (h.H.continuous.comp (continuous_snd.prodMk continuous_fst.snd))).prodMk
        continuous_fst.fst)⟩
  let r : C(Y,C(I,E.total)) :=
    ⟨fun y => .const I (E.sec (f y)),ContinuousMap.continuous_const'.comp
      (E.sec.continuous.comp f.continuous)⟩
  have e (s : I) (z : U.total) : (h.H (s,z)).val 0 = E.sec (f (U.proj z)) :=
    (h.H (s,z)).property.1.trans (congrArg E.sec (h.proj s z))
  let G : C(U.suspend.total,C(I,E.total)) := by
    refine ⟨Quot.lift (Sum.elim r l.curry) ?_,continuous_quot_lift _
      (r.continuous.sumElim l.curry.continuous)⟩
    intro _ _ q
    apply ContinuousMap.ext
    intro s
    cases q with
    | left z => exact e s z
    | right z => exact (h.H (s,z)).property.2.1.trans (e s z)
    | axis t y => exact congrArg (fun z : LoopTotal E => z.val t) (h.sec s y)
  refine ⟨G.uncurry.comp ⟨Prod.swap,continuous_swap⟩,?_,?_,?_,fun _ _ => rfl⟩
  · intro z
    induction z using Quot.ind with
    | _ z =>
      rcases z with y|⟨t,a⟩
      · exact (v.sec y).symm
      · exact congrArg (fun z : LoopTotal E => z.val t) (h.start a)
  · intro z
    induction z using Quot.ind with
    | _ z =>
      rcases z with y|⟨t,a⟩
      · exact (w.sec y).symm
      · exact congrArg (fun z : LoopTotal E => z.val t) (h.stop a)
  · intro s z
    induction z using Quot.ind with
    | _ z =>
      rcases z with y|⟨t,a⟩
      · exact E.law _
      · exact ((h.H (s,a)).property.2.2 t).trans (h.proj s a)

namespace Assembly
variable {ι : Type u} {F : ι → C(Y,X)} {W : ι → Sectioned Y}

def Onto (a : ∀ i, OverMap (F i) (W i) D) (E : Sectioned X) : Prop :=
  ∀ v : ∀ i, OverMap (F i) (W i) E,
    ∃ g : Maps D E, ∀ i, Nonempty (OverTrack (v i) ((a i).post g))

variable (a : ∀ i, OverMap (F i) (W i) D)
lemma succ {O : Operations.{u}} (J : Adjunction O) (h : Onto a (loops E)) :
    Onto (fun i => (a i).suspend) E := by
  intro v
  obtain ⟨w,hw⟩ := h (fun i => (v i).curry)
  obtain ⟨g,hg⟩ := deloop J w
  refine ⟨g,?_⟩
  intro i
  have eq : (a i).post w = ((a i).suspend.post g).curry := by
    have ext {u v : OverMap (F i) (W i) (loops E)} (he : ∀ z, u.val z = v.val z) :
        u = v := by cases u; cases v; congr; exact ContinuousMap.ext he
    apply ext
    exact fun z => Subtype.ext (ContinuousMap.ext fun t => (hg t ((a i).val z)).symm)
  obtain ⟨H⟩ := hw i
  rw [eq] at H
  exact ⟨overDeloop H⟩

lemma stages {O : Operations.{u}} (J : Adjunction O)
    (h : ∀ E : Sectioned X, Mobile E → Onto a E) (m : ℕ) :
    ∀ E : Sectioned X, Mobile E → Onto (fun i => (a i).iterate m) E := by
  induction m with
  | zero => exact h
  | succ m ih =>
    intro E he
    exact succ _ J (ih _ he.loop)


def drop (b : Change f E V) (v : Maps U V) : OverMap f U E :=
  ⟨b.down.comp v.map,fun z => (b.proj _).trans (congrArg f (v.over z)),
    fun y => (congrArg b.down (v.based y)).trans (b.sec y)⟩

lemma liftTrack (b : Change f E V) {v w : Maps U V} (h : OverTrack (drop b v) (drop b w)) :
    Track v w := by
  let G : C(I × U.total,Graph f E.proj) :=
    ⟨fun z => ⟨(U.proj z.2,h.H z),(h.proj z.1 z.2).symm⟩,
      ((U.proj.continuous.comp continuous_snd).prodMk h.H.continuous).subtype_mk _⟩
  refine ⟨b.up.comp G,?_,?_,fun _ _ => b.up_proj _,?_,fun _ _ e => e.elim⟩
  · intro z
    refine Eq.trans ?_ (b.up_down (v.map z))
    exact congrArg b.up (Subtype.ext (Prod.ext (v.over z).symm (h.start z)))
  · intro z
    refine Eq.trans ?_ (b.up_down (w.map z))
    exact congrArg b.up (Subtype.ext (Prod.ext (w.over z).symm (h.stop z)))
  · intro t y
    refine Eq.trans ?_ (b.up_sec y)
    exact congrArg b.up (Subtype.ext (Prod.ext (U.law y) (h.sec t y)))

lemma readIdentity (c : OverMap f U D) (b : Change f E V) (v : Maps D E) :
    drop b (c.read b v) = c.post v := by
  have ext {p q : OverMap f U E} (h : ∀ z, p.val z = q.val z) : p = q := by
    cases p; cases q; congr; exact ContinuousMap.ext h
  exact ext (c.read_down b v)

lemma common [Finite ι] {V : ι → Sectioned Y}
    (x : ∀ i, Stable (W i) (V i) ∅) :
    ∃ n : ℕ, ∀ i, ∃ g : Maps (stage (W i) n) (stage (V i) n),
      cls (D := W i) (E := V i) n g = x i := by
  have one (i) : ∃ n : ℕ, ∃ g : Maps (stage (W i) n) (stage (V i) n),
      cls (D := W i) (E := V i) n g = x i := by
    generalize x i = y
    induction y using Quot.ind with
    | _ y => exact ⟨y.1,y.2,rfl⟩
  choose m g hg using one
  let := Fintype.ofFinite ι
  refine ⟨Finset.univ.sup m,?_⟩
  intro i
  obtain ⟨w,hw⟩ := DiskModel.Adj.late (A := W i) (B := V i) (m i) (g i)
    (Finset.univ.sup m) (Finset.le_sup (f := m) (Finset.mem_univ i))
  exact ⟨w,hw.symm.trans (hg i)⟩

variable [T2Space X] [LocallyCompactSpace Y] [Finite ι]
lemma stableOnto {V : ι → Sectioned Y} (b : ∀ i, Change (F i) E (V i))
    {O : Operations.{u}} (J : Adjunction O)
    (h : ∀ E : Sectioned X, Mobile E → Onto a E) (he : Mobile E) :
    Function.Surjective (fun z : Stable D E ∅ => fun i => (a i).stable (b i) z) := by
  intro x
  obtain ⟨n,hn⟩ := common x
  choose v hv using hn
  obtain ⟨g,hg⟩ := stages a J h n _ (he.stage n)
    (fun i => drop ((b i).iterate n) (v i))
  refine ⟨cls (D := D) (E := E) n g,funext fun i => ?_⟩
  obtain ⟨H⟩ := hg i
  rw [← readIdentity _ ((b i).iterate n) g] at H
  exact (show cls (D := W i) (E := V i) n (v i) =
    cls (D := W i) (E := V i) n (((a i).iterate n).read ((b i).iterate n) g) from
      Quot.sound (Move.track (liftTrack _ H))).symm.trans (hv i)

lemma shiftedOnto {V : ι → Sectioned Y} (b : ∀ i, Change (F i) E (V i))
    {O : Operations.{u}} (J : Adjunction O)
    (h : ∀ E : Sectioned X, Mobile E → Onto a E) (he : Mobile E) (r : ℤ) :
    Function.Surjective (fun z : SectionDegree.degree O D E r =>
      fun i => (a i).shifted (b i) O r z) :=
  stableOnto (fun i => (a i).iterate (-r).toNat)
    (fun i => (b i).iterate r.toNat) J (stages a J h _) (he.stage _)

end Assembly

section Geometric
open SectionDegree Relative FibreSectionModel.Layer
variable (O : Operations.{u})

lemma liftInverse (f : Maps D E) (g : Maps E D)
    (h : Track (comp g f) (ident D)) (m : ℕ) :
    Track (comp (O.liftMap g m) (O.liftMap f m)) (ident (stage D m)) := by
  have hc : O.liftMap (comp g f) m = comp (O.liftMap g m) (O.liftMap f m) :=
    FibreStableCone.extMap (lift_comp O g f m)
  have hi : O.liftMap (ident D) m = ident (stage D m) := by
    clear hc
    induction m with
    | zero => exact O.start _
    | succ m ih =>
      apply FibreStableCone.extLat
      intro s z
      refine (O.step (ident D) m s z).trans ?_
      rw [ih]
      rfl
  have t := upTrack O h m
  rwa [hc,hi] at t

def postEquiv (T : Sectioned X) (f : Maps D E) (g : Maps E D)
    (h : Track (comp g f) (ident D)) (j : Track (comp f g) (ident E)) :
    ab O T D ≃+ ab O T E where
  toFun := FibreStableCone.post O T f
  invFun := FibreStableCone.post O T g
  map_add' := map_add _
  left_inv x := (FibreStableCone.post_comp O T g f x).trans
    ((FibreStableCone.post_track O T h x).trans (FibreStableCone.post_ident O T x))
  right_inv x := (FibreStableCone.post_comp O T f g x).trans
    ((FibreStableCone.post_track O T j x).trans (FibreStableCone.post_ident O T x))

def preEquiv (P : Precomposition O) (T : Sectioned X) (f : Maps D E) (g : Maps E D)
    (h : Track (comp g f) (ident D)) (j : Track (comp f g) (ident E)) :
    ab O E T ≃+ ab O D T where
  toFun := SectionDegree.pull O P T f
  invFun := SectionDegree.pull O P T g
  map_add' := map_add _
  left_inv x := (pre_comp O P T f g x).symm.trans
    ((pre_track O P T j x).trans (pre_id O P T x))
  right_inv x := (pre_comp O P T g f x).symm.trans
    ((pre_track O P T h x).trans (pre_id O P T x))

open ConePaths in
def pathEquiv {B : TopCat.{u}} {q : C(B,X)} (hq : Fibration q) (k : ℕ) (r : ℤ)
    (T : Sectioned X) :
    ab O T (stage (bare q k) r.toNat) ≃+ ab O T (stage (target q k) r.toNat) :=
  let c := (carry q hq).some
  postEquiv O T (pathIn O q k r) (O.liftMap (O.liftMap (retract q c) k) r.toNat)
    (liftInverse O _ _ (liftInverse O _ _ (trJoin (left q c) (compressTrack q)) k) _)
    (liftInverse O _ _ (liftInverse O _ _ (trJoin (right q c) (finalTrack q)) k) _)

lemma idTrack (D : Sectioned X) : Track (comp (ident D) (ident D)) (ident D) :=
  ⟨⟨Prod.snd,continuous_snd⟩,fun _ => rfl,fun _ => rfl,fun _ _ => rfl,
    fun _ _ => rfl,fun _ _ h => h.elim⟩

def graphEquiv (P : Precomposition O) {A : TopCat.{u}} [CWStructure X]
    (p : C(A,X)) (l n : ℕ) (i : CellAt X n) (m : ℕ) (T : Sectioned (disk n)) :
    ab O (stage (obj (graphDom p l n i) (rim n)) m) T ≃+
    ab O (stage (obj (chartDom p l n i) (rim n)) m) T :=
  let a := chartSource n i p l
  let b := rebaseChange (chart n i) (source p l unitParam)
  let f := toGraph p l n i
  let g := b.induced a (ident _)
  preEquiv O P T (O.liftMap (relMap (rim n) f) m) (O.liftMap (relMap (rim n) g) m)
    (liftInverse O _ _ (relInverse (rim n) f g (a.induced_inverse b _ _ (idTrack _))) m)
    (liftInverse O _ _ (relInverse (rim n) g f (b.induced_inverse a _ _ (idTrack _))) m)

end Geometric

section DiskSurjection
open Relative SectionDegree
variable [CWStructure X] {A B : TopCat.{u}} {p : C(A,X)} {q : C(B,X)}
  {O : Operations.{u}} {P : Precomposition O} {L : Cancellation O}
  {k l : ℕ} {b : ℤ}

lemma sourceMobile (hp : Fibration p) (l : ℕ) : Mobile (source p l unitParam) :=
  Mobile.stage (Mobile.tensor (coneMobile p hp) unitParam) l

def changeTarget (O : Operations.{u}) (p : C(A,X)) (hq : Fibration q)
    (k l : ℕ) (b : ℤ) (n : ℕ) :
    localRow O p q k l b n ≃+ localGroup O (source p l unitParam) (bare q k) n (n-b) :=
  (pathEquiv O hq k (n-b)
    (stage (localObj (source p l unitParam) (stepIncl n)) (-((n:ℤ)-b)).toNat)).symm

def rawRestriction (O : Operations.{u}) (p : C(A,X)) (q : C(B,X)) (k l : ℕ)
    (b : ℤ) (n : ℕ) :
    localGroup O (source p l unitParam) (bare q k) n (n-b) →+
      (∀ i, rawGroup O p q k l b n i) :=
  AddMonoidHom.pi fun i => (localChart n (source p l unitParam) i).shifted
    ((coneChange q (chart n i)).iterate k) O (n-b)

lemma rawOnto [Finite (Σ m, Cell X m)] (hp : Fibration p) (hq : Fibration q)
    (J : Adjunction O) (k l : ℕ) (b : ℤ) (n : ℕ) :
    Function.Surjective (rawRestriction O p q k l b n) := by
  let : Finite (Cell X n) := Finite.of_injective
    (fun c : Cell X n => (⟨n,c⟩ : Σ m, Cell X m)) (by intro i j e; simpa using e)
  exact Assembly.shiftedOnto (fun i => localChart n (source p l unitParam) i)
    (fun i => (coneChange q (chart n i)).iterate k) J
    (fun E hE => assembleDisks n (sourceMobile hp l) hE)
    (Mobile.stage (coneMobile q hq) k) (n-b)

def rawDisk (O : Operations.{u}) (P : Precomposition O) (p : C(A,X))
    (hq : Fibration q) (k l : ℕ) (b : ℤ) (n : ℕ) (i : CellAt X n) :
    rawGroup O p q k l b n i ≃+ diskCo O p q k l b n i :=
  (graphEquiv O P p l n i (-((n:ℤ)-b)).toNat
    (stage (bare (ThomFamily.pull q (chart n i)) k) ((n:ℤ)-b).toNat)).trans
    (pathEquiv O (ThomLocalComparison.pullFib hq (chart n i)) k (n-b) _)

def diskRestriction (O : Operations.{u}) (P : Precomposition O) (p : C(A,X))
    (hq : Fibration q) (k l : ℕ) (b : ℤ) (n : ℕ) :
    localRow O p q k l b n →+ (∀ i, diskCo O p q k l b n i) :=
  (AddEquiv.piCongrRight (rawDisk O P p hq k l b n)).toAddMonoidHom.comp
    ((rawRestriction O p q k l b n).comp (changeTarget O p hq k l b n).toAddMonoidHom)

theorem diskRestriction_onto [Finite (Σ m, Cell X m)] (hp : Fibration p) (hq : Fibration q)
    (P : Precomposition O) (J : Adjunction O) (k l : ℕ) (b : ℤ) (n : ℕ) :
    Function.Surjective (diskRestriction O P p hq k l b n) :=
  (AddEquiv.piCongrRight (rawDisk O P p hq k l b n)).surjective.comp
    ((rawOnto hp hq J k l b n).comp (changeTarget O p hq k l b n).surjective)

theorem layerSurjection [Finite (Σ m, Cell X m)] (hp : Spherical p k) (hq : Spherical q l)
    (T : SectionTower O P L p q k l unitParam) (M : Coordinates (mapsAt O p q k l b)) :
    let s := comparisons O P L (source p l unitParam) (target q k)
    ∃ (e : ∀ n, coIndex T.C b n ≃+ localRow O p q k l b n)
      (a : ∀ n, coIndex T.C b n →+ (CellAt X n → M.constant)),
      (∀ n, Function.Surjective (a n)) ∧
      (∀ n x, a n x = diskCoordinates M P L hp hq n
        (diskRestriction O P p hq.1 k l b n (e n x))) ∧
      ∀ n x, a (n+1) (coFirst T.C b n x) =
        diskCoordinates M P L hp hq (n+1)
          (diskRestriction O P p hq.1 k l b (n+1) (rowD s b n (e n x))) := by
  intro s
  obtain ⟨e,he⟩ := rowPresentation T s b
  refine ⟨e,fun n => (diskCoordinates M P L hp hq n).toAddMonoidHom.comp
    ((diskRestriction O P p hq.1 k l b n).comp (e n).toAddMonoidHom),?_,fun n x => rfl,?_⟩
  · exact fun n => (diskCoordinates M P L hp hq n).surjective.comp
      ((diskRestriction_onto hp.1 hq.1 P T.J k l b n).comp (e n).surjective)
  · intro n x
    rw [← he]
    rfl
end DiskSurjection
end
end IndexGeometry.TOP08.CellPages.SectionIncidence

namespace IndexGeometry.TOP08.CellPages.SectionIncidence
open ThomFamily FibreEvaluationSpec SectionModel Topology P202.Cellular FibreStableCone
open scoped unitInterval Classical
noncomputable section
universe u
set_option maxHeartbeats 1200000
variable {X Y : TopCat.{u}} {f : C(Y,X)}
    {U V : Sectioned Y} {D E : Sectioned X}

namespace Vanishing
open FibreSectionModel.Layer (trJoin)

lemma backwards {v w : Maps D E} (h : Track v w) : Track w v := by
  obtain ⟨H,h₀,h₁,hp,hs,_⟩ := h
  refine ⟨⟨fun z => H (unitInterval.symm z.1,z.2),H.continuous.comp
    ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd)⟩,
    ?_,?_,fun t z => hp _ z,fun t x => hs _ x,fun _ _ h => h.elim⟩
  · exact fun z => (congrArg (fun t => H (t,z)) unitInterval.symm_zero).trans (h₁ z)
  · exact fun z => (congrArg (fun t => H (t,z)) unitInterval.symm_one).trans (h₀ z)

def next (x : Rep D E ∅) : Rep D E ∅ := ⟨x.1+1,up x.2⟩

def null (x : Rep D E ∅) : Prop := Track x.2 (nil _ _ _)

lemma nullNext {x : Rep D E ∅} (h : null x) : null (next x) :=
  track_up h (up_lat x.2) (fun t _ => (axis _ t _).symm)

lemma nullLater (x : Rep D E ∅) {m n : ℕ} (hmn : m ≤ n)
    (h : null (next^[m] x)) : null (next^[n] x) := by
  induction n, hmn using Nat.le_induction with
  | base => exact h
  | succ n _ ih =>
    rw [Function.iterate_succ_apply']
    exact nullNext ih

def eventually (x : Rep D E ∅) : Prop := ∃ n, null (next^[n] x)

lemma nullAlong {n : ℕ} {v w : Maps (stage D n) (stage E n)}
    (h : Track v w) (k : ℕ) :
    null (next^[k] (⟨n,v⟩ : Rep D E ∅)) → null (next^[k] (⟨n,w⟩ : Rep D E ∅)) := by
  induction k generalizing n with
  | zero => exact fun hv => trJoin (backwards h) hv
  | succ k ih =>
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply]
    exact ih (n := n+1) (track_up h (up_lat v) (up_lat w))

lemma invariant {x y : Rep D E ∅} (h : Move D E ∅ x y) : eventually x = eventually y := by
  apply propext
  cases h with
  | @track n v w t =>
    exact ⟨fun ⟨k,hk⟩ => ⟨k,nullAlong t k hk⟩, fun ⟨k,hk⟩ => ⟨k,nullAlong (backwards t) k hk⟩⟩
  | @raise n v w t =>
    have e : w = up v := extLat fun s z => (t s z).trans (up_lat _ s z).symm
    subst w
    change eventually (⟨n,v⟩ : Rep D E ∅) ↔ eventually (next (⟨n,v⟩ : Rep D E ∅))
    constructor
    · rintro ⟨k,hk⟩
      exact ⟨k,by rw [← Function.iterate_succ_apply,Function.iterate_succ_apply']; exact nullNext hk⟩
    · rintro ⟨k,hk⟩
      exact ⟨k+1,by rw [Function.iterate_succ_apply]; exact hk⟩

def predicate (D E : Sectioned X) : Stable D E ∅ → Prop :=
  Quot.lift eventually (fun _ _ => invariant)

lemma exactZero (O : Operations.{u}) (x : Rep D E ∅) :
    Quot.mk (Move D E ∅) x = (O.group D E ∅).zero ↔ eventually x := by
  let z : Rep D E ∅ := ⟨0,nil _ _ _⟩
  have ez : Quot.mk (Move D E ∅) z = (O.group D E ∅).zero :=
    (O.law D E ∅).1 0 _ (fun _ => rfl)
  constructor
  · intro h
    have hz : predicate D E (Quot.mk _ z) :=
      ⟨0,⟨E.sec.comp (D.proj.comp ⟨Prod.snd,continuous_snd⟩),
        fun _ => rfl,fun _ => rfl,fun _ _ => E.law _,
        fun _ y => congrArg E.sec (D.law y),fun _ _ h => h.elim⟩⟩
    exact (congrArg (predicate D E) (h.trans ez.symm)).mpr hz
  · rintro ⟨m,hm⟩
    have e : Quot.mk (Move D E ∅) x = Quot.mk _ (next^[m] x) := by
      clear hm
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [Function.iterate_succ_apply']
        exact ih.trans (Quot.sound (Move.raise (up_lat _)))
    refine e.trans ?_
    generalize next^[m] x = y at hm ⊢
    obtain ⟨n,w⟩ := y
    exact (Quot.sound (Move.track (f := w) (g := nil _ _ _) hm)).trans
      ((O.law D E ∅).1 n (nil _ _ _) (fun _ => rfl))

variable [T2Space X] [LocallyCompactSpace Y] (a : OverMap f U D) (b : Change f E V)

def project (x : Rep D E ∅) : Rep U V ∅ :=
  ⟨x.1,(a.iterate x.1).read (b.iterate x.1) x.2⟩

lemma projectNext (x : Rep D E ∅) :
    project a b (next x) = next (project a b x) := by
  apply congrArg (fun v : Maps (stage U (x.1+1)) (stage V (x.1+1)) =>
    (⟨x.1+1,v⟩ : Rep U V ∅))
  exact extLat fun t z => ((a.iterate x.1).readRaises (b.iterate x.1)
    (up_lat x.2) t z).trans (up_lat _ t z).symm

lemma projectIter (x : Rep D E ∅) (n : ℕ) :
    project a b (next^[n] x) = next^[n] (project a b x) :=
  Function.Semiconj.iterate_right (projectNext a b) n x

end Vanishing

namespace Detection
def zeroOver (f : C(Y,X)) (U : Sectioned Y) (E : Sectioned X) : OverMap f U E :=
  ⟨E.sec.comp (f.comp U.proj),fun _ => E.law _,fun y => congrArg (E.sec ∘ f) (U.law y)⟩

lemma fromTrack {v : Maps U V} (b : Change f E V) (h : Track v (nil _ _ _)) :
    Nonempty (OverTrack (Assembly.drop b v) (zeroOver f U E)) := by
  obtain ⟨H,h₀,h₁,hp,hs,_⟩ := h
  exact ⟨⟨b.down.comp H,fun z => congrArg b.down (h₀ z),
    fun z => (congrArg b.down (h₁ z)).trans (b.sec _),
    fun t z => (b.proj _).trans (congrArg f (hp t z)),
    fun t y => (congrArg b.down (hs t y)).trans (b.sec _)⟩⟩

def loopNull {v : OverMap f U.suspend E}
    (h : OverTrack v (zeroOver f U.suspend E)) :
    OverTrack v.curry (zeroOver f U (loops E)) := by
  let K : C((I × U.total) × I,E.total) := ⟨fun z => h.H (z.1.1,U.latitude (z.2,z.1.2)),
    h.H.continuous.comp (continuous_fst.fst.prodMk
      (U.latitude.continuous.comp (continuous_snd.prodMk continuous_fst.snd)))⟩
  have p (z : I × U.total) (t : I) : E.proj (K (z,t)) = f (U.proj z.2) :=
    h.proj z.1 (U.latitude (t,z.2))
  have e (z : I × U.total) : K (z,0) = E.sec (f (U.proj z.2)) :=
    (congrArg (fun w => h.H (z.1,w)) (lat0 z.2)).trans (h.sec _ _)
  let l (z : I × U.total) : LoopTotal E :=
    ⟨K.curry z,(e z).trans (congrArg E.sec (p z 0).symm),
      (congrArg (fun w => h.H (z.1,w)) (lat1 z.2)).trans ((h.sec _ _).trans (e z).symm),
      fun t => (p z t).trans (p z 0).symm⟩
  refine ⟨⟨l,K.curry.continuous.subtype_mk _⟩,?_,?_,fun t z => p (t,z) 0,?_⟩
  · exact fun z => Subtype.ext (ContinuousMap.ext fun t => h.start (U.latitude (t,z)))
  · exact fun z => Subtype.ext (ContinuousMap.ext fun t => h.stop (U.latitude (t,z)))
  · exact fun t y => Subtype.ext (ContinuousMap.ext fun r =>
      (congrArg (fun z => h.H (t,z)) (axis U r y)).trans (h.sec _ _))

def normal (v : Maps D E) : OverMap (ContinuousMap.id X) D E :=
  ⟨v.map,v.over,v.based⟩

def curried (v : Maps D.suspend E) : Maps D (loops E) :=
  let c := (normal v).curry
  ⟨c.val,c.proj,c.sec,fun _ h => h.elim⟩

lemma unloop {v : Maps D.suspend E} (h : Track (curried v) (nil _ _ _)) :
    Track v (nil _ _ _) := by
  obtain ⟨H,h₀,h₁,hp,hs,_⟩ := h
  let t : OverTrack (normal v).curry (normal (nil D.suspend E ∅)).curry :=
    ⟨H,h₀,h₁,hp,hs⟩
  let b := overDeloop t
  exact ⟨b.H,b.start,b.stop,b.proj,b.sec,fun _ _ h => h.elim⟩

variable {ι : Type u} {F : ι → C(Y,X)} {W : ι → Sectioned Y}
def Detect (a : ∀ i, OverMap (F i) (W i) D) (E : Sectioned X) : Prop :=
  ∀ w : Maps D E, (∀ i, Nonempty (OverTrack ((a i).post w) (zeroOver (F i) (W i) E))) →
    Track w (nil _ _ _)

variable (a : ∀ i, OverMap (F i) (W i) D)
lemma stages (h : ∀ E : Sectioned X, Mobile E → Detect a E) (m : ℕ) :
    ∀ E : Sectioned X, Mobile E → Detect (fun i => (a i).iterate m) E := by
  induction m with
  | zero => exact h
  | succ m ih =>
    intro E he w hw
    apply unloop
    apply ih _ he.loop
    intro i
    obtain ⟨H⟩ := hw i
    exact ⟨loopNull (v := ((a i).iterate m).suspend.post w) H⟩

open Vanishing
variable [T2Space X] [LocallyCompactSpace Y] [Finite ι]

lemma jointZero {V : ι → Sectioned Y} (b : ∀ i, Change (F i) E (V i))
    (O : Operations.{u}) (h : ∀ E : Sectioned X, Mobile E → Detect a E) (he : Mobile E)
    (x : Stable D E ∅)
    (hx : ∀ i, (a i).stable (b i) x = (O.group (W i) (V i) ∅).zero) :
    x = (O.group D E ∅).zero := by
  induction x using Quot.ind with
  | _ x =>
    have hnull (i) : eventually (Vanishing.project (a i) (b i) x) :=
      (exactZero O _).mp (hx i)
    unfold eventually at hnull
    choose m hm using hnull
    let := Fintype.ofFinite ι
    let N := Finset.univ.sup m
    have late (i) : null (Vanishing.project (a i) (b i) (Vanishing.next^[N] x)) := by
      rw [projectIter]
      exact nullLater _ (Finset.le_sup (f := m) (Finset.mem_univ i)) (hm i)
    apply (exactZero O x).mpr
    refine ⟨N,?_⟩
    generalize Vanishing.next^[N] x = y at late ⊢
    obtain ⟨k,w⟩ := y
    apply stages a h k _ (he.stage k) w
    intro i
    rw [← Assembly.readIdentity _ ((b i).iterate k) w]
    exact fromTrack _ (late i)

end Detection
end
end IndexGeometry.TOP08.CellPages.SectionIncidence

namespace IndexGeometry.TOP08.CellPages.SectionIncidence
open ThomFamily FibreEvaluationSpec SectionModel Topology P202.Cellular FibreStableCone
open scoped unitInterval Classical
noncomputable section
universe u
set_option maxHeartbeats 1200000

namespace SquareFill
open Relative
open FibreSectionModel.Layer (cc cc0 cc1 cca)
open Detection Prism
variable {X : TopCat.{u}} {D E : Sectioned X} {n : ℕ} (a : C(disk.{u} n,X))

def turn (s t : I) : I := min t (Set.projIcc 0 1 zero_le_one (2*s.val))
@[fun_prop] lemma turn_cont {Z : Type u} [TopologicalSpace Z] {s t : Z → I}
    (hs : Continuous s) (ht : Continuous t) : Continuous fun z => turn (s z) (t z) := by
  unfold turn
  fun_prop

lemma turn_full (s t : I) (hs : 1/2 ≤ s.val) : turn s t = t := by
  have e : Set.projIcc 0 1 zero_le_one (2*s.val) = (1:I) :=
    Set.projIcc_of_right_le zero_le_one (by linarith)
  unfold turn
  rw [e]
  exact min_eq_left t.property.2

lemma turn_left (t : I) : turn 0 t = 0 := by
  have e : Set.projIcc 0 1 zero_le_one (2*(0:I).val) = (0:I) :=
    Set.projIcc_of_le_left zero_le_one (by norm_num)
  unfold turn
  rw [e]
  exact min_eq_right t.property.1

lemma turn_right (t : I) : turn 1 t = t := turn_full _ _ (by norm_num)
lemma turn_zero (s : I) : turn s 0 = 0 := min_eq_left (Set.projIcc 0 1 zero_le_one (2*s.val)).property.1
lemma turn_one (s : I) : turn (unitInterval.symm s) 1 = 1 ∨ turn s 1 = 1 := by
  rcases le_total (1/2 : ℝ) s.val with h|h
  · exact .inr (turn_full _ _ h)
  · exact .inl (turn_full _ _ (by change (1/2:ℝ) ≤ 1-s.val; linarith))

def coordA (n : ℕ) : C(disk.{u} (n+1),disk.{u} n) :=
  ⟨fun x => (DiskModel.split n x).1,(DiskModel.split n).continuous.fst⟩
def timeA (n : ℕ) : C(disk.{u} (n+1),I) :=
  ⟨fun x => (DiskModel.split n x).2,(DiskModel.split n).continuous.snd⟩
abbrev base := a.comp (coordA n)
abbrev Wide (D : Sectioned X) := Dom (n+1) (base a) D
abbrev Rim (D : Sectioned X) := Boundary (n+1) (base a) D

def arg (D : Sectioned X) : C((Wide a D).total,(Dom n a D).total) :=
  ⟨fun z => ⟨(coordA n z.val.1,z.val.2),z.property⟩,
    (((coordA n).continuous.comp continuous_subtype_val.fst).prodMk
      continuous_subtype_val.snd).subtype_mk _⟩

def time (D : Sectioned X) : C((Wide a D).total,I) :=
  ⟨fun z => timeA n z.val.1,(timeA n).continuous.comp continuous_subtype_val.fst⟩

def side (D : Sectioned X) : Set (Rim a D) :=
  {z | (arg a D z.val).val.1 ∈ rim n}

def bd (z : Rim a D) (h : z ∈ side a D) : Boundary n a D :=
  ⟨arg a D z.val,h⟩

variable {a} {v : DiskMap a D E}
  (h : OverTrack v (zeroOver a _ E))

def original : OverMap (base a) (Wide a D) E where
  val := h.H.comp ⟨fun z => (time a D z,(includeBase _ (rim n)).map (arg a D z)),
    (time a D).continuous.prodMk ((includeBase _ _).map.continuous.comp (arg a D).continuous)⟩
  proj _ := h.proj _ _
  sec y := h.sec (timeA n y) (coordA n y)

def deform (s : I) (z : Rim a D) : E.total :=
  if hz : z ∈ side a D then h.H (turn (unitInterval.symm s) (time a D z.val),
    cc _ _ (turn s (time a D z.val)) (bd a z hz))
  else (original h).val z.val

lemma deform_side (s : I) (z : Rim a D) (hz : z ∈ side a D) :
    deform h s z = h.H (turn (unitInterval.symm s) (time a D z.val),
      cc _ _ (turn s (time a D z.val)) (bd a z hz)) := dite_eq_left hz

lemma deform_bot (s : I) (z : Rim a D) (hz : time a D z.val = 0) :
    deform h s z = (original h).val z.val := by
  by_cases hc : z ∈ side a D
  · rw [deform_side h s z hc,hz,turn_zero,turn_zero,cc0]
    change _ = h.H (time a D z.val,_)
    rw [hz]
    rfl
  · exact dite_eq_right hc

lemma deform_top (s : I) (z : Rim a D) (hz : time a D z.val = 1) :
    deform h s z = (original h).val z.val := by
  by_cases hc : z ∈ side a D
  · rw [deform_side h s z hc,hz]
    change _ = h.H (time a D z.val,_)
    rw [hz,h.stop]
    rcases turn_one s with e|e
    · rw [e,h.stop]; rfl
    · rw [e,cc1,h.sec]
      rfl
  · exact dite_eq_right hc

lemma deform_start (z : Rim a D) : deform h 0 z = (original h).val z.val := by
  by_cases hc : z ∈ side a D
  · rw [deform_side h _ z hc,unitInterval.symm_zero,turn_left,turn_right,cc0]
    rfl
  · exact dite_eq_right hc

lemma deform_cont : Continuous (fun w : I × Rim a D => deform h w.1 w.2) := by
  let S := (Prod.snd : I × Rim a D → Rim a D) ⁻¹' side a D
  let c : C(I × Rim a D,I) := ⟨fun w => time a D w.2.val,
    (time a D).continuous.comp continuous_snd.subtype_val⟩
  let B := c ⁻¹' ({0,1} : Set I)
  let F := fun w : I × Rim a D => deform h w.1 w.2
  have hB : ContinuousOn F B := by
    refine ((original h).val.continuous.comp continuous_snd.subtype_val).continuousOn.congr ?_
    intro w hw
    rcases hw with e|e
    · exact deform_bot h _ _ e
    · exact deform_top h _ _ e
  have hS : ContinuousOn F S := by
    rw [continuousOn_iff_continuous_domRestrict]
    let u : C(S,Boundary n a D) := ⟨fun w => bd a w.val.2 w.property,
      ((arg a D).continuous.comp continuous_subtype_val.snd.subtype_val).subtype_mk _⟩
    have ct := c.continuous.comp (show Continuous (fun z : S => z.val) from continuous_subtype_val)
    have cs : Continuous (fun z : S => z.val.1) := continuous_subtype_val.fst
    exact (h.H.continuous.comp ((turn_cont (unitInterval.continuous_symm.comp cs) ct).prodMk
      ((cylinder _ _).continuous.comp ((turn_cont cs ct).prodMk u.continuous)))).congr
      fun w => (deform_side h _ _ w.property).symm
  have hd : Continuous (fun z : (Dom n a D).total => z.val.1) := continuous_subtype_val.fst
  have hc : IsClosed S := (rimClosed n).preimage
    (hd.comp ((arg a D).continuous.comp (show Continuous (fun w : I × Rim a D => w.2.val) from continuous_snd.subtype_val)))
  apply continuousOn_univ.mp
  refine (hS.union_of_isClosed hB hc (((Set.finite_singleton (1:I)).insert (0:I)).isClosed.preimage
    c.continuous)).mono ?_
  intro w _
  exact (DiskModel.split_rim n _).mp w.2.property


lemma deform_proj (s : I) (z : Rim a D) :
    E.proj (deform h s z) = base a z.val.val.1 := by
  unfold deform
  split
  · exact h.proj _ _
  · exact (original h).proj _

lemma deform_sec (s : I) (x : rim.{u} (n+1)) :
    deform h s (axisPoint (Wide a D) (rim _) x) = E.sec (base a x.val) := by
  unfold deform
  split
  · next hx =>
    let y : rim.{u} n := ⟨coordA n x.val,hx⟩
    let t := turn s (timeA n x.val)
    exact (congrArg (fun z => h.H (turn (unitInterval.symm s) (timeA n x.val),z))
      (cca (Dom n a D) (rim n) t y)).trans (h.sec _ _)
  · exact (original h).sec _

def back (a : C(disk.{u} n,X)) (D : Sectioned X) :
    C(I × (Dom n a D).total,(Wide a D).total) := by
  let e := (DiskModel.split.{u} n)
  have hb (t : I) (z : (Dom n a D).total) :
      base a (e.symm (z.val.1,t)) = D.proj z.val.2 :=
    (congrArg (fun w => a w.1) (e.apply_symm_apply (z.val.1,t))).trans z.property
  exact ⟨fun w => ⟨(e.symm (w.2.val.1,w.1),w.2.val.2),hb _ _⟩,
    ((e.symm.continuous.comp (continuous_snd.subtype_val.fst.prodMk continuous_fst)).prodMk
      continuous_snd.subtype_val.snd).subtype_mk _⟩

lemma coord_back (t : I) (z : (Dom n a D).total) :
    coordA n (back a D (t,z)).val.1 = z.val.1 :=
  congrArg Prod.fst ((DiskModel.split n).apply_symm_apply (z.val.1,t))

lemma arg_back (t : I) (z : (Dom n a D).total) :
    arg a D (back a D (t,z)) = z := Subtype.ext (Prod.ext (coord_back t z) rfl)

lemma time_back (t : I) (z : (Dom n a D).total) :
    time a D (back a D (t,z)) = t :=
  congrArg (fun w : disk.{u} n × I => w.2) ((DiskModel.split n).apply_symm_apply (z.val.1,t))

lemma back_boundary (t : I) (z : (Dom n a D).total)
    (hz : z.val.1 ∈ rim n ∨ t = 0 ∨ t = 1) :
    (back a D (t,z)).val.1 ∈ rim (n+1) := by
  apply (DiskModel.split_rim _ _).mpr
  change coordA n _ ∈ rim n ∨ time a D (back a D (t,z)) = 0 ∨ time a D (back a D (t,z)) = 1
  rw [coord_back,time_back]
  exact hz

include h in
theorem fill (m : Mobile D) (k : Mobile E) :
    ∃ G : C(I × (Dom n a D).total,E.total),
      (∀ z, G (0,z) = v.val ((includeBase _ (rim n)).map z)) ∧
      (∀ z, G (1,z) = E.sec (a z.val.1)) ∧
      (∀ t z, E.proj (G (t,z)) = a z.val.1) ∧
      (∀ t y, G (t,(Dom n a D).sec y) = E.sec (a y)) ∧
      ∀ t (z : Boundary n a D), G (t,z.val) = v.val (cylinder _ _ (t,z)) := by
  obtain ⟨G,_,p,s,r⟩ := Prism.extend (n+1) (base a) (original h)
    ⟨_,deform_cont h⟩ (deform_start h) (deform_proj h) (deform_sec h) m k
  let L : C(I × (Dom n a D).total,E.total) :=
    ⟨fun z => G (1,back a D z),G.continuous.comp
      (continuous_const.prodMk (back a D).continuous)⟩
  have ends (t : I) (z : (Dom n a D).total) (ht : t = 0 ∨ t = 1) :
      L (t,z) = h.H (t,(includeBase _ (rim n)).map z) := by
    let w : Rim a D := ⟨back a D (t,z),back_boundary t z (.inr ht)⟩
    have e : deform h 1 w = (original h).val w.val := by
      rcases ht with rfl|rfl
      · exact deform_bot h _ _ (time_back _ _)
      · exact deform_top h _ _ (time_back _ _)
    refine (r 1 w).trans (e.trans ?_)
    change h.H (time a D (back a D (t,z)),(includeBase _ (rim n)).map (arg a D (back a D (t,z)))) = _
    rw [time_back,arg_back]
  refine ⟨L,fun z => (ends _ z (.inl rfl)).trans (h.start _),
    fun z => (ends _ z (.inr rfl)).trans (h.stop _),?_,?_,?_⟩
  · exact fun t z => (p _ _).trans (congrArg a (coord_back t z))
  · intro t y
    let z := (Dom n a D).sec y
    have eq : back a D (t,z) = (Wide a D).sec (back a D (t,z)).val.1 :=
      Subtype.ext (Prod.ext rfl (congrArg (D.sec ∘ a) (coord_back t z).symm))
    exact (congrArg (fun w => G (1,w)) eq).trans
      ((s _ _).trans (congrArg a (coord_back t z) |> congrArg E.sec))
  · intro t z
    let w : Rim a D := ⟨back a D (t,z.val),back_boundary t z.val (.inl z.property)⟩
    have hw : w ∈ side a D := by
      change coordA n (back a D (t,z.val)).val.1 ∈ rim n
      rw [coord_back]
      exact z.property
    have eq : bd a w hw = z := Subtype.ext (arg_back t z.val)
    refine (r 1 w).trans ((deform_side h 1 w hw).trans ?_)
    rw [unitInterval.symm_one,turn_left,turn_right,eq,h.start]
    exact congrArg (fun u => v.val (cc _ _ u z)) (time_back _ _)

end SquareFill

namespace Detection
open Relative FibreSectionModel.Layer
variable {X : TopCat.{u}} [CWStructure X] (D : Sectioned X) (n : ℕ)

def timed : C(I × part D (upper X n),X) :=
  ⟨fun z => D.proj z.2.val,D.proj.continuous.comp continuous_snd.subtype_val⟩

def onOld : C(Old (timed D n) n,I × part D (lower X n)) :=
  ⟨fun z => (z.val.1,⟨z.val.2.val,z.property⟩),
    continuous_subtype_val.fst.prodMk (continuous_subtype_val.snd.subtype_val.subtype_mk _)⟩

def onNew (i : CellAt X n) :
    C(NewPatch (timed D n) n i,I × (Prism.Dom n (chart n i) D).total) :=
  ⟨fun z => (z.val.2.1,⟨(z.val.1,z.val.2.2.val),z.property⟩),
    continuous_subtype_val.snd.fst.prodMk
      ((continuous_subtype_val.fst.prodMk continuous_subtype_val.snd.snd.subtype_val).subtype_mk _)⟩

variable {D} {E : Sectioned X}
  (w : Maps (localObj D (stepIncl n)) E)

lemma contract
    (G : C(I × part D (upper X n),E.total))
    (start : ∀ z, G (0,z) = w.map (piece D (stepIncl n) z))
    (stop : ∀ z, G (1,z) = E.sec (D.proj z.val))
    (proj : ∀ t z, E.proj (G (t,z)) = D.proj z.val)
    (sec : ∀ t x, G (t,axisPoint D (upper X n) x) = E.sec x.val)
    (old : ∀ t z, G (t,emb D (stepIncl n) z) = w.map (edge D (stepIncl n) (t,z))) :
    Track w (nil _ _ _) := by
  let h := stepIncl (X := X) n
  let A : C(X,C(I,E.total)) := ⟨fun x => .const _ (E.sec x),
    ContinuousMap.continuous_const'.comp E.sec.continuous⟩
  let B := (G.comp (show C(part D (upper X n) × I,I × part D (upper X n)) from
    ⟨Prod.swap,continuous_swap⟩)).curry
  let L : C((I × part D (lower X n)) × I,E.total) :=
    ⟨fun z => w.map (edge D h (max z.1.1 z.2,z.1.2)),
      w.map.continuous.comp ((edge D h).continuous.comp
        ((continuous_fst.fst.max continuous_snd).prodMk continuous_fst.snd))⟩
  let F : C((localObj D h).total,C(I,E.total)) := by
    refine ⟨Quot.lift (Sum.elim (Sum.elim A B) L.curry) ?_,continuous_quot_lift _
      ((A.continuous.sumElim B.continuous).sumElim L.curry.continuous)⟩
    intro _ _ e
    apply ContinuousMap.ext
    intro t
    cases e with
    | based x => exact sec t x
    | bottom z =>
      exact (congrArg (fun s => w.map (edge D h (s,z)))
        (max_eq_right (show (0:I) ≤ t from t.property.1))).trans (old t z).symm
    | top z =>
      exact (congrArg (fun s => w.map (edge D h (s,z)))
        (max_eq_left (show t ≤ (1:I) from t.property.2))).trans
        ((congrArg w.map (edge1 D h z)).trans (w.based _))
    | axis s x => exact (congrArg w.map (edge_axis D h (max s t) x)).trans (w.based _)
  refine ⟨F.uncurry.comp ⟨Prod.swap,continuous_swap⟩,?_,?_,?_,fun _ _ => rfl,fun _ _ h => h.elim⟩
  · intro z₀; induction z₀ using loc_ind D h
    · rename_i x; exact (w.based x).symm
    · rename_i z; exact start z
    · rename_i t z; exact congrArg (fun s => w.map (edge D h (s,z)))
        (max_eq_left (show (0:I) ≤ t from t.property.1))
  · intro z₀; induction z₀ using loc_ind D h
    · rfl
    · rename_i z; exact stop z
    · rename_i t z
      exact (congrArg (fun s => w.map (edge D h (s,z)))
        (max_eq_right (show t ≤ (1:I) from t.property.2))).trans
        ((congrArg w.map (edge1 D h z)).trans (w.based _))
  · intro t z₀; induction z₀ using loc_ind D h
    · rename_i x; exact E.law x
    · rename_i z; exact proj t z
    · rename_i s z; exact w.over (edge D h (max s t,z))

variable [Finite (Σ m, Cell X m)]

theorem localDetect (m : Mobile D) (k : Mobile E) :
    Detect (localChart n D) E := by
  intro v hv
  let h := stepIncl (X := X) n
  have disk (i : CellAt X n) := SquareFill.fill (hv i).some m k
  choose G start stop proj sec side using disk
  let H := (v.map.comp (edge D h)).comp (onOld D n)
  let K := fun i => (G i).comp (onNew D n i)
  have hr (z) : timed D n z ∈ skeleton X n := inSkeleton D n z.2
  have eq (i) (z : NewPatch (timed D n) n i) (hz : z.val.1 ∈ rim n) :
      K i z = H ⟨z.val.2,rimOld (timed D n) n i z hz⟩ :=
    side i z.val.2.1 ⟨(onNew D n i z).2,hz⟩
  obtain ⟨L,⟨hl,hk⟩,_⟩ := attach (timed D n) n hr H K eq
  have general (z : I × part D (upper X n)) :
      (z.1 = 0 → L z = v.map (piece D h z.2)) ∧
      (z.1 = 1 → L z = E.sec (D.proj z.2.val)) ∧
      E.proj (L z) = D.proj z.2.val ∧
      ∀ x : upper X n, z.2 = axisPoint D (upper X n) x → L z = E.sec x.val := by
    revert z
    apply coverCases (timed D n) n hr
    · intro z
      rw [hl]
      let w := (onOld D n z).2
      change (z.val.1 = 0 → v.map (edge D h (z.val.1,w)) = _) ∧
        (z.val.1 = 1 → v.map (edge D h (z.val.1,w)) = _) ∧
        E.proj (v.map (edge D h (z.val.1,w))) = _ ∧
        ∀ x, _ → v.map (edge D h (z.val.1,w)) = _
      refine ⟨?_,?_,v.over _,?_⟩
      · intro ht
        rw [ht]
        exact congrArg v.map (edge0 D h w)
      · intro ht
        rw [ht]
        exact (congrArg v.map (edge1 D h w)).trans (v.based _)
      · intro x ex
        have hx : D.proj w.val = x.val :=
          (congrArg D.proj (congrArg Subtype.val ex)).trans (D.law _)
        let y : lower X n := ⟨x.val,hx ▸ w.property⟩
        have ew : w = axisPoint D (lower X n) y := Subtype.ext (show z.val.2.val = D.sec x.val from congrArg Subtype.val ex)
        rw [ew]
        exact (congrArg v.map (edge_axis D h _ y)).trans (v.based _)
    · intro i z
      rw [hk]
      let w := (onNew D n i z).2
      change (z.val.2.1 = 0 → G i (z.val.2.1,w) = _) ∧
        (z.val.2.1 = 1 → G i (z.val.2.1,w) = _) ∧
        E.proj (G i (z.val.2.1,w)) = _ ∧
        ∀ x, _ → G i (z.val.2.1,w) = _
      refine ⟨?_,?_,(proj i _ w).trans z.property,?_⟩
      · intro ht
        rw [ht]
        exact start i w
      · intro ht
        rw [ht]
        exact (stop i w).trans (congrArg E.sec z.property)
      · intro x ex
        have hx : chart n i z.val.1 = x.val := z.property.trans
          ((congrArg D.proj (congrArg Subtype.val ex)).trans (D.law _))
        have ew : w = (Prism.Dom n (chart n i) D).sec z.val.1 :=
          Subtype.ext (Prod.ext rfl ((congrArg Subtype.val ex).trans (congrArg D.sec hx.symm)))
        rw [ew]
        exact (sec i _ _).trans (congrArg E.sec hx)
  exact contract n v L (fun z => (general (0,z)).1 rfl) (fun z => (general (1,z)).2.1 rfl)
    (fun t z => (general (t,z)).2.2.1) (fun t x => (general (t,_)).2.2.2 x rfl)
    (fun t z => hl ⟨(t,emb D h z),z.property⟩)

end Detection
end
end IndexGeometry.TOP08.CellPages.SectionIncidence

namespace IndexGeometry.TOP08.CellPages.SectionIncidence
open ThomFamily FibreEvaluationSpec SectionModel Relative SectionDegree
open scoped Classical
noncomputable section
universe u
set_option maxHeartbeats 1800000
variable {X A B : TopCat.{u}} [CWStructure X] [Finite (Σ n, Cell X n)]
  {O : Operations.{u}} {P : Precomposition O} {L : Cancellation O}
  {p : C(A,X)} {q : C(B,X)} {k l : ℕ}

theorem rawInjective (hp : Fibration p) (hq : Fibration q)
    (O : Operations.{u}) (k l : ℕ) (b : ℤ) (n : ℕ) :
    Function.Injective (rawRestriction O p q k l b n) := by
  let : Finite (Cell X n) := Finite.of_injective
    (fun c : Cell X n => (⟨n,c⟩ : Σ m, Cell X m)) (by intro i j e; simpa using e)
  let r := (n:ℤ)-b
  let a := localChart n (source p l unitParam)
  intro x y h
  have hz : rawRestriction O p q k l b n (x-y) = 0 := by rw [map_sub,h,sub_self]
  apply sub_eq_zero.mp
  exact Detection.jointZero (fun i => (a i).iterate (-r).toNat)
    (fun i => ((coneChange q (chart n i)).iterate k).iterate r.toNat) O
    (Detection.stages a (fun E hE => Detection.localDetect n (sourceMobile hp l) hE) _)
    (Mobile.stage (Mobile.stage (coneMobile q hq) k) r.toNat) (x-y) (fun i => congrFun hz i)

def rawEquiv (hp : Fibration p) (hq : Fibration q) (J : Adjunction O)
    (k l : ℕ) (b : ℤ) (n : ℕ) :
    rawRow O p q k l b n ≃+ (∀ i, rawGroup O p q k l b n i) :=
  AddEquiv.ofBijective (rawRestriction O p q k l b n)
    ⟨rawInjective hp hq O k l b n,rawOnto hp hq J k l b n⟩

theorem geometricProduct (hp : Fibration p) (hq : Fibration q)
    (T : SectionTower O P L p q k l unitParam) (b : ℤ) :
    Nonempty (ProductData T b) := by
  let s := comparisons O P L (source p l unitParam) (target q k)
  obtain ⟨e,he⟩ := rowPresentation T s b
  let c := changeTarget O p hq k l b
  let r := rawEquiv hp hq T.J k l b
  let d := rawDisk O P p hq k l b
  exact ⟨{
    comparisons := s
    row := e
    face_eq := he
    changeTarget := c
    changeTarget_inv := fun _ _ => rfl
    raw := r
    raw_cls := fun _ _ _ _ => rfl
    relativeSource := fun n i => relMap (rim n) (toGraph p l n i)
    on_base := fun _ _ _ => rfl
    on_edge := fun _ _ _ _ => rfl
    rawDisk := d
    rawDisk_eq := fun _ _ _ => rfl
    product := fun n => (e n).trans ((c n).trans ((r n).trans (AddEquiv.piCongrRight (d n))))
    restriction := fun _ _ _ => rfl }⟩

theorem prove_product : productExists.{u} := by
  intro O P L X U V cw fin p q k l hp hq op oq ω B hB b T M hM
  exact geometricProduct hp.1 hq.1 T b

end
end IndexGeometry.TOP08.CellPages.SectionIncidence

namespace IndexGeometry.TOP08.CellPages.SectionIncidence
open ThomFamily FibreEvaluationSpec SectionModel Relative SectionDegree
noncomputable section
universe u
set_option maxHeartbeats 1200000
variable {X A B : TopCat.{u}} [CWStructure X]
  {O : Operations.{u}} {P : Precomposition O} {L : Cancellation O}
  {p : C(A,X)} {q : C(B,X)} {k l : ℕ} {b : ℤ}
  {T : SectionTower O P L p q k l unitParam} (w : ProductData T b)

abbrev rowSource (p : C(A,X)) (l : ℕ) (b : ℤ) (n : ℕ) :=
  stage (localObj (source p l unitParam) (stepIncl n)) (-((n:ℤ)-b)).toNat

def pathOut (O : Operations.{u}) (hq : Fibration q) (k : ℕ) (r : ℤ) :=
  O.liftMap (O.liftMap (ConePaths.retract q (ConePaths.carry q hq).some) k) r.toNat

lemma changeTarget_cls (hq : Fibration q) (n m : ℕ)
    (g : Maps (stage (rowSource p l b n) m) (stage (stage (target q k) ((n:ℤ)-b).toNat) m)) :
    changeTarget O p hq k l b n
      (cls (D := rowSource p l b n) (E := stage (target q k) ((n:ℤ)-b).toNat) m g) =
    cls (D := rowSource p l b n) (E := stage (bare q k) ((n:ℤ)-b).toNat) m
      (FibreStableCone.comp (O.liftMap (pathOut O hq k (n-b)) m) g) :=
  FibreStableCone.post_cls O (F := rowSource p l b n) (pathOut O hq k (n-b)) m g

lemma ProductData.changeTarget_eq (hq : Fibration q) (n : ℕ) :
    w.changeTarget n = SectionIncidence.changeTarget O p hq k l b n := by
  suffices h : (w.changeTarget n).symm = (SectionIncidence.changeTarget O p hq k l b n).symm by
    exact congrArg AddEquiv.symm h
  exact AddEquiv.ext (w.changeTarget_inv n)

lemma ProductData.rawDisk_cls (n : ℕ) (i : CellAt X n) (m : ℕ)
    (g : Maps (stage (stage (obj (graphDom p l n i) (rim n)) (-((n:ℤ)-b)).toNat) m)
      (stage (stage (bare (ThomFamily.pull q (chart n i)) k) ((n:ℤ)-b).toNat) m)) :
    w.rawDisk n i (cls (D := stage (obj (graphDom p l n i) (rim n)) (-((n:ℤ)-b)).toNat)
      (E := stage (bare (ThomFamily.pull q (chart n i)) k) ((n:ℤ)-b).toNat) m g) =
    cls (D := stage (obj (chartDom p l n i) (rim n)) (-((n:ℤ)-b)).toNat)
      (E := stage (target (ThomFamily.pull q (chart n i)) k) ((n:ℤ)-b).toNat) m
      (FibreStableCone.comp (O.liftMap (pathIn O (ThomFamily.pull q (chart n i)) k (n-b)) m)
        (FibreStableCone.comp g (O.liftMap (O.liftMap (w.relativeSource n i)
          (-((n:ℤ)-b)).toNat) m))) := by
  refine (w.rawDisk_eq n i _).trans ?_
  let a := O.liftMap (w.relativeSource n i) (-((n:ℤ)-b)).toNat
  let E := stage (bare (ThomFamily.pull q (chart n i)) k) ((n:ℤ)-b).toNat
  obtain ⟨y,hy,ey⟩ := P.formula E a m g
  have eq : y = FibreStableCone.comp g (O.liftMap a m) := FibreStableCone.extMap ey
  subst y
  exact (congrArg (FibreStableCone.post O _ (pathIn O (ThomFamily.pull q (chart n i)) k (n-b))) hy).trans
    (FibreStableCone.post_cls O _ m _)

end
end IndexGeometry.TOP08.CellPages.SectionIncidence
