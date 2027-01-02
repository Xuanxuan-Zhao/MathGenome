import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result6_1
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Incidence
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ExactCouple

noncomputable section
open CategoryTheory JointGeometry.Spectra.Specs P202.Cellular P202.Topology
universe u
namespace IndexGeometry.TOP05.AHSS
open Cohomology Couples IncidenceSpec Incidence
set_option maxHeartbeats 1000000

variable {X : FinCW.{u}} {G : Geometry X} {P : CW.{u}}
  {T : Theory.{u}} {U : Homology.Theory.{u}}
  {C : Couple.{u}} {p b n : ℤ}

lemma cycleOne (x : C.E p n) :
    Z C 1 p n x ↔ j C (p+1) (n+1) (k C p n x) = 0 := by
  rw [ij]
  constructor
  · rintro ⟨y,h⟩
    obtain ⟨z,_,e⟩ := h.unstep (by omega)
    exact ⟨z,e⟩
  · rintro ⟨y,e⟩
    unfold Z
    rw [← e]
    exact ⟨_,(Down.refl _ _).step⟩

lemma boundaryOne (x : C.E (p+1) (n+1)) :
    Couples.B C 1 (p+1) (n+1) x ↔ ∃ y, j C (p+1) (n+1) (k C p n y) = x := by
  rw [B_at (a := p) (by omega)]
  constructor
  · rintro ⟨y,h,rfl⟩
    obtain ⟨z,rfl⟩ := (ki y).mp (((Down.refl (p+1) y).step).unique h)
    exact ⟨z,rfl⟩
  · rintro ⟨z,rfl⟩
    refine ⟨_,?_,rfl⟩
    have e := (ki (k C p n z)).mpr ⟨z,rfl⟩
    simpa only [e] using (Down.refl (C := C) (n := n+1) (p+1) (k C p n z)).step

lemma coSecond (A : CoPage P T G) : CoSecond A := by
  intro p n t h x
  constructor
  · rw [cycleOne,← A.d p n t h, map_eq_zero_iff _ (A.e _ _ _ _).injective]
  · obtain ⟨a,rfl⟩ : ∃ a : ℤ, p = a+1 := ⟨p-1,by omega⟩
    obtain ⟨m,rfl⟩ : ∃ m : ℤ, n = m+1 := ⟨n-1,by omega⟩
    rw [boundaryOne,add_sub_cancel_right]
    have l : m = a+t := by omega
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨_,(A.d a m t l y).symm⟩
    · rintro ⟨y,e⟩
      obtain ⟨z,rfl⟩ := (A.e a m t l).surjective y
      exact ⟨z,(A.e _ _ _ h).injective ((A.d a m t l z).trans e)⟩

lemma hoSecond (A : HoPage P U G) : HoSecond A := by
  intro p n t h x
  constructor
  · rw [cycleOne,← A.d p n t h, map_eq_zero_iff _ (A.e _ _ _ _).injective]
  · obtain ⟨a,rfl⟩ : ∃ a : ℤ, p = a+1 := ⟨p-1,by omega⟩
    obtain ⟨m,rfl⟩ : ∃ m : ℤ, n = m+1 := ⟨n-1,by omega⟩
    rw [boundaryOne,add_sub_cancel_right]
    have l : -m = -a+t := by omega
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨_,(A.d a m t l y).symm⟩
    · rintro ⟨y,e⟩
      obtain ⟨z,rfl⟩ := (A.e a m t l).surjective y
      exact ⟨z,(A.e _ _ _ h).injective ((A.d a m t l z).trans e)⟩

/-- A long relative pair maps to its first layer. Lift the obstruction,
then correct the lift by the restriction of an absolute class. -/
lemma interval {t : ℕ} (hb : b = p+1+t) {V : Type u} [AddCommGroup V]
    (a : V →+ C.E p n) (f : C.D p n →+ V) (g : V →+ C.D b (n+1))
    (d : C.D b (n+1) →+ C.D p (n+1))
    (h : ExactAt g d)
    (hd : ∀ y, Down C (n+1) p b y (d y))
    (hf : ∀ x, a (f x) = j C p n x)
    (hg : ∀ y, Down C (n+1) (p+1) b (g y) (k C p n (a y))) :
    (∀ x, Z C t p n x ↔ ∃ y, a y = x) ∧
    ∀ z, Couples.B C (t+1) b (n+1) z ↔ ∃ y, j C b (n+1) (g y) = z := by
  constructor
  · intro x
    rw [Z_at hb]
    constructor
    · rintro ⟨y,hy⟩
      obtain ⟨z,rfl⟩ := (h y).mp (((hd y).unique hy.step).trans ((ki _).mpr ⟨x,rfl⟩))
      have e := hy.unique (hg z)
      obtain ⟨w,hw⟩ := (jk (x-a z)).mp (by rw [map_sub,e,sub_self])
      exact ⟨f w + z,by rw [map_add,hf,hw,sub_add_cancel]⟩
    · rintro ⟨y,rfl⟩
      exact ⟨_,hg y⟩
  · intro z
    rw [B_at (a := p) (by omega)]
    constructor
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨w,rfl⟩ := (h y).mp ((hd y).unique hy)
      exact ⟨w,rfl⟩
    · rintro ⟨w,rfl⟩
      have e := hd (g w)
      rw [(h _).mpr ⟨w,rfl⟩] at e
      exact ⟨_,e,rfl⟩

lemma coDown {p : ℤ} (G : Geometry X) (T : Theory.{u}) (l : p ≤ b)
    (a : BasedMap (G.Q p).obj.val (G.Q b).obj.val)
    (ha : ∀ x, a ((G.Q p).atPt x) = (G.Q b).atPt x) (y : T.H n (G.Q b).obj) :
    Down (coCouple G T).C n p b y (pull T n _ _ a y) := by
  by_cases e : p = b
  · subst b
    rw [show a = .id _ from BasedMap.ext (onPiece _ _ _ ha)]
    unfold pull
    rw [T.identity]
    exact .refl _ _
  obtain ⟨c,hc⟩ := quotientPiece (G.Q (p+1)) (G.Q b) (skeletonLT_mono (by omega))
  have eq : a = c.comp (G.co p).g := BasedMap.ext (onPiece (G.Q p) _ _ (by
    intro x
    change a _ = c ((G.co p).g _)
    rw [ha,G.cg,hc]))
  have h := coDown (p := p+1) G T (by omega) c hc y
  unfold pull
  rw [eq,T.composition n (X := (G.Q p).obj) (Y := (G.Q (p+1)).obj) (Z := (G.Q b).obj)]
  exact h.step
termination_by (b-p).toNat
decreasing_by omega

lemma hfAt (G : Geometry X) (p : ℤ) (x : sk X (-(p+1))) :
    (G.ho p).f ((G.S (p+1)).atPt x) =
      (G.S p).atPt ⟨x.val,skeletonLT_mono (by omega) x.property⟩ := by
  obtain ⟨y,e,h⟩ := G.hf p x
  exact h.trans (congrArg (G.S p).atPt (Subtype.ext e))

lemma hoDown {p : ℤ} (G : Geometry X) (U : Homology.Theory.{u}) (l : p ≤ b)
    (a : BasedMap (G.S b).obj.val (G.S p).obj.val)
    (ha : ∀ x, a ((G.S b).atPt x) = (G.S p).atPt
      ⟨x.val,skeletonLT_mono (by omega) x.property⟩) (y : U.H (-n) (G.S b).obj) :
    Down (hoCouple G U).C n p b y (push U (-n) _ _ a y) := by
  by_cases e : p = b
  · subst b
    rw [show a = .id _ from BasedMap.ext (onPiece _ _ _ ha)]
    unfold push
    rw [U.identity]
    exact .refl _ _
  obtain ⟨c,hc⟩ := inclPiece (G.S b) (G.S (p+1)) (skeletonLT_mono (by omega))
  have eq : a = (G.ho p).f.comp c := BasedMap.ext (onPiece (G.S b) _ _ (by
    intro x
    change a _ = (G.ho p).f (c _)
    rw [ha,hc,hfAt]))
  have h := hoDown (p := p+1) G U (by omega) c hc y
  unfold push
  rw [eq,U.composition (-n) (X := (G.S b).obj) (Y := (G.S (p+1)).obj) (Z := (G.S p).obj)]
  exact h.step
termination_by (b-p).toNat
decreasing_by omega

variable (G : Geometry X) (ε : ℕ → ℤˣ) (T : Theory.{u}) (U : Homology.Theory.{u})
  (hd : BoundaryDegrees G ε)

lemma coPairs : CoPairs (coPage G ε T hd) := by
  intro p b t hb
  obtain ⟨_,D,e⟩ := skeletonPair (X := X.X) (p-1+1).toNat (b-1+1).toNat
  obtain ⟨R⟩ := pieceExists (sk X (b-1)) (sk X (p-1)) D e
  obtain ⟨v,vf,vg⟩ := pieceTriangle R (G.Q p) (G.Q b) (Set.subset_univ _)
    (skeletonLT_mono (by omega)) (extendsWhole X _ _) (suspObj R.obj)
  obtain ⟨a,ha⟩ := inclPiece (G.L p) R (skeletonLT_mono (by omega))
  obtain ⟨c,hc⟩ := quotientPiece (G.Q (p+1)) (G.Q b) (skeletonLT_mono (by omega))
  have sq : Square (G.co p) v a (.id _) c := by
    constructor
    · refine onPiece (G.L p) (G.co p).f (v.f.comp a) ?_
      intro x
      change _ = v.f (a _)
      rw [G.cf,ha,vf]
    · refine onPiece (G.Q p) (c.comp (G.co p).g) v.g ?_
      intro x
      change c ((G.co p).g _) = _
      rw [G.cg,hc,vg]
  refine ⟨R,v,a,vf,vg,fun x => ⟨_,rfl,ha x⟩,?_⟩
  intro n
  refine interval (C := (coCouple G T).C) (n := n) hb
    (pull T n (G.L p).obj R.obj a) (pull T n R.obj (G.Q p).obj v.f)
    (boundary T.toGradedFunctor n v.cone v.sus)
    (pull T (n+1) (G.Q p).obj (G.Q b).obj v.g)
    (T.cofiber n v.f v.cone v.sus).2.2 (coDown G T (by omega) v.g vg) ?_ ?_
  · intro x
    have w := pullSq (A := (G.L p).obj) (A' := R.obj) (X := (G.Q p).obj)
      (X' := (G.Q p).obj) a (.id _) T n (G.co p).f v.f sq.first x
    unfold pull at w
    rw [T.identity] at w
    exact w
  · intro y
    have w := coDown (n := n+1) G T (by omega) c hc (boundary T.toGradedFunctor n v.cone v.sus y)
    rw [pullBoundary _ _ _ _ _ sq T n y] at w
    exact w

lemma hoPairs : HoPairs (hoPage G ε U hd) := by
  intro p b t hb
  obtain ⟨_,D,e⟩ := skeletonPair (X := X.X) (-b+1).toNat (-p+1).toNat
  obtain ⟨R⟩ := pieceExists (sk X (-p)) (sk X (-b)) D e
  obtain ⟨v,vf,vg⟩ := pieceTriangle (G.S b) (G.S p) R (skeletonLT_mono (by omega))
    (Set.empty_subset _) (extendsSkeleton _ _ _) (suspObj (G.S b).obj)
  obtain ⟨a,ha⟩ := quotientPiece R (G.L (-p)) (skeletonLT_mono (by omega))
  obtain ⟨c,hc⟩ := inclPiece (G.S b) (G.S (p+1)) (skeletonLT_mono (by omega))
  have sq : Square v (G.ho p) c (.id _) a := by
    constructor
    · refine onPiece (G.S b) v.f ((G.ho p).f.comp c) ?_
      intro x
      change _ = (G.ho p).f (c _)
      rw [vf,hc,hfAt]
    · refine onPiece (G.S p) (a.comp v.g) (G.ho p).g ?_
      intro x
      change a (v.g _) = _
      rw [vg,ha,G.hg]
  refine ⟨R,v,a,fun x => ⟨_,rfl,vf x⟩,vg,ha,?_⟩
  intro n
  refine interval (C := (hoCouple G U).C) (n := n) hb
    (push U (-n) R.obj (G.L (-p)).obj a) (push U (-n) (G.S p).obj R.obj v.g)
    (lower U v (-n) (-(n+1)) (by omega))
    (push U (-(n+1)) (G.S b).obj (G.S p).obj v.f)
    (lowerExact U v _ _ (by omega)).2 (hoDown (n := n+1) G U (by omega) v.f vf) ?_ ?_
  · intro x
    have w := pushSq (A := (G.S p).obj) (A' := (G.S p).obj) (X := R.obj)
      (X' := (G.L (-p)).obj) (.id _) a U (-n) v.g (G.ho p).g sq.second x
    unfold push at w
    rw [U.identity] at w
    exact w
  · intro y
    have w := hoDown (n := n+1) G U (by omega) c hc (lower U v (-n) (-(n+1)) (by omega) y)
    rw [pushBoundary _ _ _ _ _ sq U (-n) (-(n+1)) (by omega) y] at w
    exact w

lemma emptySk (X : FinCW) {p : ℤ} (hp : p < 0) : sk X p ⊆ ∅ := by
  intro x hx
  simp only [sk,skeletonLT,Set.mem_iUnion] at hx
  obtain ⟨n,hn,_⟩ := hx
  omega

lemma fullSk (X : FinCW) : ∃ m : ℤ, ∀ p ≥ m, Set.univ ⊆ sk X p := by
  obtain ⟨n,h⟩ := bounded X
  refine ⟨n,fun p hp => ?_⟩
  rw [← h]
  exact skeletonLT_mono (by omega)

lemma collapsed {Y : Type u} [TopologicalSpace Y] {W V : Set Y} (R : Piece W V) (h : W ⊆ V) :
    Subsingleton R.obj.val := by
  have e (x : R.obj.val) : x = R.obj.val.point := by
    rcases casesPiece R x with a|⟨y,rfl⟩
    · exact a
    exact (R.base y).mpr (h y.property)
  exact ⟨fun x y => (e x).trans (e y).symm⟩

lemma reversePiece {Y : Type u} [TopologicalSpace Y] {W V A B : Set Y}
    (R : Piece W A) (S : Piece V B) (l : W ⊆ V) (r : V ⊆ W) (k : B ⊆ A)
    (a : BasedMap R.obj.val S.obj.val)
    (ha : ∀ x, a (R.atPt x) = S.atPt ⟨x.val,l x.property⟩) :
    ∃ c : BasedMap S.obj.val R.obj.val, c.comp a = .id _ ∧ a.comp c = .id _ := by
  obtain ⟨c,hc⟩ := mapPiece S R (ContinuousMap.id Y) r k
  refine ⟨c,BasedMap.ext (onPiece R _ _ ?_),BasedMap.ext (onPiece S _ _ ?_)⟩
  · intro x
    change c (a _) = R.atPt x
    rw [ha,hc]
    rfl
  · intro x
    change a (c _) = S.atPt x
    rw [hc,ha]
    rfl

lemma coLimit : CoLimit (coPage G ε T hd) := by
  let F := fun p n => pull T n (whole G) (G.Q p).obj (projection G p)
  refine ⟨F,fun _ _ _ => rfl,?_,⟨fun n => T.H n (whole G),F,?_,?_,?_⟩,HEq.rfl,rfl⟩
  · intro p n
    ext x
    exact ((T.cofiber n (A := ⟨_,G.sub p⟩) (X := whole G) (incl X p) (G.rel p)
      (suspObj ⟨_,G.sub p⟩)).1 x).symm
  · intro p n x
    have h : (G.co p).g.comp (projection G p) = projection G (p+1) := by
      refine BasedMap.ext (onPiece (fullPiece X) _ _ ?_)
      intro y
      change (G.co p).g ((G.rel p).fromCone (coneInclusion (incl X p) (.inl y.val))) =
        (G.rel (p+1)).fromCone (coneInclusion (incl X (p+1)) (.inl y.val))
      rw [G.proj,G.cg,G.proj]
    have e := T.composition n (X := whole G) (Y := (G.Q p).obj) (Z := (G.Q (p+1)).obj)
      (projection G p) (G.co p).g
    rw [h] at e
    exact DFunLike.congr_fun e.symm x
  · intro n
    refine ⟨0,?_⟩
    intro p hp
    obtain ⟨c,l,r⟩ := reversePiece (fullPiece X) (G.Q p) (Set.Subset.refl _)
      (Set.Subset.refl _) (emptySk X (by omega)) (projection G p) (fun x => G.proj p x.val)
    exact (coIso (A := whole G) (X := (G.Q p).obj) T n (projection G p) c l r).bijective
  · intro n
    obtain ⟨m,h⟩ := fullSk X
    exact ⟨m+1,fun p hp x =>
      (T.reduced n (G.Q p).obj (collapsed (G.Q p) (h _ (by omega)))).elim x 0⟩

lemma hoLimit : HoLimit (hoPage G ε U hd) := by
  choose a ha using fun p => inclPiece (G.S p) (fullPiece X) (Set.subset_univ _)
  let F := fun p n => push U (-n) (G.S p).obj (whole G) (a p)
  refine ⟨a,ha,F,fun _ _ _ => rfl,⟨fun n => U.H (-n) (whole G),F,?_,?_,?_⟩,HEq.rfl,rfl⟩
  · intro p n x
    have h : (a p).comp (G.ho p).f = a (p+1) := by
      refine BasedMap.ext (onPiece (G.S (p+1)) _ _ ?_)
      intro y
      change a p ((G.ho p).f _) = _
      rw [hfAt,ha,ha]
    have e := U.composition (-n) (X := (G.S (p+1)).obj) (Y := (G.S p).obj) (Z := whole G)
      (G.ho p).f (a p)
    exact DFunLike.congr_fun (e.symm.trans (congrArg (push U (-n) (G.S (p+1)).obj (whole G)) h)) x
  · intro n
    obtain ⟨m,h⟩ := fullSk X
    refine ⟨-m,?_⟩
    intro p hp
    obtain ⟨c,l,r⟩ := reversePiece (G.S p) (fullPiece X) (Set.subset_univ _)
      (h _ (by omega)) (Set.Subset.refl _) (a p) (ha p)
    exact (hoIso (A := (G.S p).obj) (X := whole G) U (-n) (a p) c l r).bijective
  · intro n
    exact ⟨1,fun p hp x =>
      (U.reduced (-n) (G.S p).obj (collapsed (G.S p) (emptySk X (by omega)))).elim x 0⟩

theorem finiteAHSS : finite.{u} := by
  obtain ⟨δ,hδ⟩ := coherentSigns.{u}
  refine ⟨Exactness.cohomological,Exactness.homological,prove_naturality,prove_convergence,
    prove_homological,pointObj,geometry,?_⟩
  intro T U
  refine ⟨fun X => coPage (geometry X) δ T (hδ _),fun X => hoPage (geometry X) δ U (hδ _),?_,?_⟩
  · intro X
    exact ⟨(prove_construction _).2.2,(prove_construction _).2.2,coSecond _,hoSecond _,
      coLimit _ δ T (hδ _),hoLimit _ δ U (hδ _),coPairs _ δ T (hδ _),hoPairs _ δ U (hδ _)⟩
  · intro X Y f
    obtain ⟨m⟩ := induced (geometry X) (geometry Y) f
    exact ⟨m,coNatural _ _ δ T m (hδ _) (hδ _),hoNatural _ _ δ U m (hδ _) (hδ _)⟩

end IndexGeometry.TOP05.AHSS
