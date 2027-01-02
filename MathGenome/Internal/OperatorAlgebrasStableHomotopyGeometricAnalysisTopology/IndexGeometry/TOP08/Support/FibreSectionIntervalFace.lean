import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.FibreSectionIntervalFace
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FibreSectionProduct
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FibreSectionCoordinates

noncomputable section
open CategoryTheory P202.Cellular JointTopology.CellComparison
open KTheoryFoundations.EquivariantPrismChainsSpec
open scoped Classical unitInterval
namespace IndexGeometry.TOP08.CellPages.SectionIncidence
open ThomFamily FibreEvaluationSpec SectionModel SectionDegree Relative
universe u
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace Interval
open P202Specs.RelativeSingularChains P202Specs.CellularChains P202Specs.CellularDegrees
open JointTopology.CellChains JointTopology.CellQuotients
open P202.Homology.CellularDegrees P202Specs.SingularChains HomologicalComplex
open P202Specs.SpheresDisks

lemma point_natural {A B : Pair.{u}} (f : A ⟶ B) (x : A.space) (m : ℤ) :
    (relativeHomologyFunctor ℤ ℤ 0).map f (relativePointClass ℤ ℤ A x m) =
      relativePointClass ℤ ℤ B (f.map x) m := by
  unfold relativePointClass
  change homologyMap (relativeMap (ordinaryFunctor ℤ ℤ) f) 0
    (homologyMap (projection (ordinaryFunctor ℤ ℤ) A) 0 _) = _
  rw [← ModuleCat.comp_apply, ← homologyMap_comp, projection_map, homologyMap_comp,
      ModuleCat.comp_apply]
  have hm := homologyMap_classOf ℤ ((ordinaryFunctor ℤ ℤ).map f.map) 0
    (simplexChainZ ℤ ℤ A.space 0 (pointSimplex A.space x) m)
    (by change (ordinaryComplex ℤ ℤ A.space).d 0 (-1) _ = 0
        rw [ordinaryZeroBoundary]; rfl)
    (by change (ordinaryComplex ℤ ℤ B.space).d 0 (-1) _ = 0
        rw [ordinaryZeroBoundary]; rfl)
  congr 1
  refine hm.trans ?_
  congr 1
  exact (simplexChainZ_map ℤ ℤ f.map 0 (pointSimplex A.space x) m).trans
    (congrArg (fun t => simplexChainZ ℤ ℤ B.space 0 t m) (pointSimplex_map f.map x))

variable {X : TopCat.{u}} [CWStructure X]
def origin : (referenceDiskPair.{u} 0).space := ULift.up ⟨0,by simp⟩

lemma cell_point (i : Cell X 0) (m : ℤ) :
    cellClass X ℤ ℤ 0 i (relativePointClass ℤ ℤ (referenceDiskPair 0) origin m) =
      relativePointClass ℤ ℤ (skeletalPair X 0) (P202.Homology.vertexEquiv X i) m :=
  point_natural (characteristicPairMap 0 i) origin m


lemma unit_one (e : ℤ ≃ₗ[ℤ] ℤ) : IsUnit (e 1) := by
  refine ⟨⟨e 1,e.symm 1,?_,?_⟩,rfl⟩
  · rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one, e.apply_symm_apply]
  rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one, e.apply_symm_apply]

def scale (ω : DiskOrientation.{u} 0) (m : ℤ) : ℤ :=
  ω.symm (relativePointClass ℤ ℤ (referenceDiskPair 0) origin m)

lemma scale_eq (ω : DiskOrientation.{u} 0) (m : ℤ) :
    scale ω m • ω 1 = relativePointClass ℤ ℤ (referenceDiskPair 0) origin m := by
  refine (map_zsmul ω (scale ω m) 1).symm.trans ?_
  rw [smul_eq_mul, mul_one]
  exact ω.apply_symm_apply _

lemma unit_scale (i : Cell X 0) (ω : DiskOrientation.{u} 0) {m : ℤ} (hm : IsUnit m) :
    IsUnit (scale ω m) := by
  let e := positiveVertexEquiv ℤ ℤ X
  let d := ((relativeHomologyFunctor ℤ ℤ 0).map (characteristicPairMap 0 i)).hom
  have h : scale ω m * e (d (ω 1)) i = e (d (relativePointClass ℤ ℤ (referenceDiskPair 0) origin m)) i := by
    have hd := (map_zsmul d (scale ω m) (ω 1)).symm.trans (congrArg d (scale_eq ω m))
    exact congrArg (fun z => z i) ((map_zsmul e _ _).symm.trans (congrArg e hd))
  have hp := positiveVertexEquiv_point ℤ ℤ X (P202.Homology.vertexEquiv X i) m
  rw [Equiv.symm_apply_apply] at hp
  have h' : e ((relativeHomologyFunctor ℤ ℤ 0).map (characteristicPairMap 0 i)
      (relativePointClass ℤ ℤ (referenceDiskPair 0) origin m)) i = m := by
    change e (cellClass X ℤ ℤ 0 i _) i = m
    rw [cell_point, show e _ = _ from hp, Finsupp.single_eq_same]
  have hu : IsUnit (scale ω m * e (d (ω 1)) i) := (h.trans h').symm ▸ hm
  exact (IsUnit.mul_iff.mp hu).1

def vertex (x : skeletalSpace X 1) : CellAt X 0 :=
  ⟨(P202.Homology.vertexEquiv X).symm x, fun h => h.elim⟩

def endpoint (r : IntervalParametrization) (j : CellAt X 1) (t : Fin 2) : CellAt X 0 :=
  vertex (X := X) (attachingBoundary X 0 j.val (r.endpoint t))

variable (ω : ∀ n, DiskOrientation.{u} n)
  (B : ∀ n, Module.Basis (CellAt X n) ℤ ((CCell (emptyPair X)).X n))
  (hB : ∀ n i, B n i = DeckSpec.diskClass (emptyPair X) n i (ω n))

include hB in
lemma vertex_class (x : skeletalSpace X 1) (m : ℤ) :
    quotientMap (emptyPair X) ℤ ℤ 0 (relativePointClass ℤ ℤ (skeletalPair X 0) x m) =
      scale (ω 0) m • B 0 (vertex (X := X) x) := by
  rw [hB]
  let d := ((relativeHomologyFunctor ℤ ℤ 0).map (diskMap (emptyPair X) 0 (vertex (X := X) x))).hom
  refine Eq.trans ?_ ((congrArg d (scale_eq (ω 0) m).symm).trans (map_zsmul d _ _))
  unfold d diskMap
  rw [Functor.map_comp, ModuleCat.comp_apply]
  change _ = quotientMap (emptyPair X) ℤ ℤ 0 (cellClass X ℤ ℤ 0 _ _)
  rw [cell_point]
  simp [vertex]

include hB in
theorem boundary (r : IntervalParametrization) :
    ∃ u : ℤˣ, ∀ j : CellAt X 1,
      ((CCell (emptyPair X)).d 1 0).hom (B 1 j) =
        (u : ℤ) • (B 0 (endpoint r j 0) - B 0 (endpoint r j 1)) := by
  obtain ⟨g,hg⟩ := intervalIncidence ω B hB r
  cases isEmpty_or_nonempty (CellAt X 1) with
  | inl h => exact ⟨1,fun j => (h.false j).elim⟩
  | inr h =>
    let m := g.symm (ω 1 1)
    have hm : IsUnit m := unit_one ((ω 1).trans g.symm)
    obtain ⟨u,hu⟩ := unit_scale (X := X) (endpoint r h.some 0).val (ω 0) hm
    refine ⟨u,fun j => ?_⟩
    rw [hg, vertex_class ω B hB, vertex_class ω B hB, hu]
    have sub {J : Type u} [AddCommGroup J] (w : ℤ) (x y : J) : w • (x-y) = w • x - w • y := smul_sub _ _ _
    exact (sub (scale (ω 0) m) (B 0 (endpoint r j 0)) (B 0 (endpoint r j 1))).symm

include hB in
theorem boundary_apply (r : IntervalParametrization) (A : Ab.{u}) :
    ∃ u : ℤˣ, ∀ (i : CellAt X 0) (j : CellAt X 1) (z : A),
      (B 0).repr (((CCell (emptyPair X)).d 1 0).hom (B 1 j)) i • z =
        (u : ℤ) • ((Pi.single i z : CellAt X 0 → A) (endpoint r j 0) - (Pi.single i z : CellAt X 0 → A) (endpoint r j 1)) := by
  obtain ⟨u,hu⟩ := boundary ω B hB r
  refine ⟨u,fun i j z => ?_⟩
  rw [hu,map_zsmul,map_sub,Finsupp.smul_apply,Finsupp.sub_apply,
    Module.Basis.repr_self,Module.Basis.repr_self,smul_eq_mul,mul_smul,sub_smul]
  simp [Finsupp.single_apply, Pi.single_apply, eq_comm]

section
open DiskCoordinates
variable {Y U V : TopCat.{u}} {p : C(U,X)} {q : C(V,X)} {f g : C(Y,X)}

def tracePath (K : f.Homotopy g) (y : Y) : Path (f y) (g y) :=
  ⟨⟨fun t => K (t,y),K.continuous.comp (continuous_id.prodMk continuous_const)⟩,
    K.map_zero_left y,K.map_one_left y⟩

def putFibre (p : C(U,X)) (f : C(Y,X)) (y : Y) :
    C(fibre p (f y),pullTotal p f) :=
  ⟨fun a => ⟨(y,a.val),a.property.symm⟩,
    (continuous_const.prodMk continuous_subtype_val).subtype_mk _⟩

omit [CWStructure X] in
lemma alongLift {K : f.Homotopy g} {a : Maps (fibreCone (cp p f)) (fibreCone (cp p g))}
    (ha : Lifted p K a) (y : Y) :
    ∃ v : Square (atPoint p (f y)) (atPoint p (g y)), Along p (tracePath K y) v ∧
      ∀ t z, a.map (radius (cp p f) (t,putFibre p f y z)) =
        radius (cp p g) (t,putFibre p g y (v.total z)) := by
  obtain ⟨s,hs,⟨H,h0,hp,h1⟩,_,hr⟩ := ha
  let G : C(I × fibre p (f y),U) :=
    ⟨fun z => H (z.1,putFibre p f y z.2),
      H.continuous.comp (continuous_fst.prodMk ((putFibre p f y).continuous.comp continuous_snd))⟩
  have hg (z : fibre p (f y)) : p (G (1,z)) = g y :=
    (hp 1 (putFibre p f y z)).trans (K.map_one_left y)
  let v : Square (atPoint p (f y)) (atPoint p (g y)) :=
    ⟨⟨fun z => ⟨G (1,z),hg z⟩,
      (G.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩,
      .id _, fun _ => rfl⟩
  refine ⟨v,⟨G,fun z => h0 _,fun t z => hp t _,fun _ => rfl⟩,fun t z => ?_⟩
  rw [hr]
  have h := s.comm (putFibre p f y z)
  rw [hs] at h
  exact congrArg (fun w => radius (cp p g) (t,w))
    (Subtype.ext (Prod.ext h (h1 _).symm))
end

section
variable {U V : TopCat.{u}} {O : Operations.{u}} {P : Precomposition O}
    {L : Cancellation O} {p : C(U,X)} {q : C(V,X)} {k l : ℕ} {b : ℤ}
    {T : SectionTower O P L p q k l unitParam}
    {M : Coordinates (mapsAt O p q k l b)} (G : GeometricCoordinates T M)


lemma endpoint_point (r : IntervalParametrization) (j : CellAt X 1) (t : Fin 2) :
    point 0 (endpoint r j t) = chart 1 j (r.endpoint t).val := by
  exact congrArg Subtype.val ((P202.Homology.vertexEquiv X).apply_symm_apply
    (attachingBoundary X 0 j.val (r.endpoint t)))

def indexBack {D E : Sectioned X} (O : Operations.{u}) (a r c v : ℤ)
    (ha : a+1=c) (hr : r+1=v) :
    localGroup O D E c v ≃+ localGroup O D E (a+1) (r+1) := by
  subst c v
  exact AddEquiv.refl _

lemma indexBack_localD {D E : Sectioned X} (s : Comparisons O P L D E)
    (a r c v : ℤ) (ha : a+1=c) (hr : r+1=v) (x : localGroup O D E a r) :
    indexBack O a r c v ha hr (localD s a r c v ha hr x) =
      facePull (s a r) (s (a+1) (r+1)) x := by
  subst c v
  rfl

theorem firstRepresentative (x : coIndex T.C b 0) :
    let D := source p l unitParam
    let E := target q k
    let a := ((0 : ℕ) : ℤ)
    let r := a-b
    let h : skeleton X (a-1) ⊆ skeleton X (a+1-1) := stepIncl a
    let g := stepIncl (X := X) (a+1)
    let c := ((1 : ℕ) : ℤ)
    let d := (-(r+1)).toNat
    let e := (r+1).toNat
    ∃ (m : ℕ) (f : Maps (stage (stage (localObj D h) d).suspend m)
          (stage (stage E e) m))
        (y : Maps (stage (stage (localObj D g) d) m) (stage (stage E e) m)),
      align O L (localObj D h) E _ _ _ _ (indices r) (G.data.row 0 x) =
        cls (D := (stage (localObj D h) d).suspend) (E := stage E e) m f ∧
      indexBack O a r c (c-b) (by omega) (by omega)
        (G.data.row 1 (coFirst T.C b 0 x)) =
          cls (D := stage (localObj D g) d) (E := stage E e) m y ∧
      (∀ v w z, y.map (atWord _ m v (atWord _ d w (piece D g z))) =
        (stage (stage E e) m).sec (D.proj z.val)) ∧
      ∀ v w u z, y.map (atWord _ m v (atWord _ d w (edge D g (u,z)))) =
        f.map (atWord _ m v ((stage (localObj D h) d).latitude
          (unitInterval.symm u,atWord _ _ w (piece D h z)))) := by
  let D := source p l unitParam
  let E := target q k
  let a := ((0 : ℕ) : ℤ)
  let r := a-b
  let h := stepIncl (X := X) a
  let s := G.data.comparisons
  let W := (stage (localObj D h) (-(r+1)).toNat).suspend
  let Z := stage E (r+1).toNat
  have rep (z : ab O W Z) : ∃ m f, z = cls (D := W) (E := Z) m f := by
    change Stable W Z ∅ at z
    induction z using Quot.ind with
    | _ z => exact ⟨z.1,z.2,rfl⟩
  obtain ⟨m,f,hf⟩ := rep (align O L (localObj D h) E _ _ _ _ (indices r) (G.data.row 0 x))
  obtain ⟨y,hy,base,edge⟩ := faceRepresentative (s a r) (s (a+1) (r+1)) (G.data.row 0 x) m f hf
  refine ⟨m,f,y,hf,?_,base,edge⟩
  rw [G.data.face_eq]
  exact (indexBack_localD s a r _ _ (by rfl) (by dsimp [a,r]; omega)
    (G.data.row 0 x)).trans hy

open DiskCoordinates in
theorem edgeTransport (tr : mapTransport O P p q k l b M) (j : CellAt X 1)
    (y : disk.{u} 1) :
    let A := G.diskAction 1 j
    let x := chart 1 j y
    let c := point 1 j
    ∃ (v : Square (atPoint p c) (atPoint p x)) (w : Square (atPoint q x) (atPoint q c)),
      (∀ t z, A.a.map (radius _ (t,putFibre p (.const _ c) y z)) =
        radius _ (t,putFibre p (chart 1 j) y (v.total z))) ∧
      (∀ t z, A.d.map (radius _ (t,putFibre q (chart 1 j) y z)) =
        radius _ (t,putFibre q (.const _ c) y (w.total z))) ∧
      ∀ z : mapsAt O p q k l b x,
        M.frame c (M.atSite c (FibreStableCone.post O _
          (O.liftMap (ptMap w.map) (k+(-b).toNat))
          (P.pre _ (O.liftMap (ptMap v.map) (l+b.toNat)) z))) =
          M.frame x (M.atSite x z) := by
  let A := G.diskAction 1 j
  obtain ⟨v,hv,ev⟩ := alongLift A.ha y
  obtain ⟨w,hw,ew⟩ := alongLift A.hd y
  exact ⟨v,w,ev,ew,frameAlong M tr (tracePath A.K y) v w hv hw⟩

def atCell (n : ℕ) (x : coIndex T.C b n) (i : CellAt X n) :=
  (G.diskAction n i).shift (G.data.product n x i)

def movePoint {x y : X} (h : x = y) (z : mapsAt O p q k l b x) :
    mapsAt O p q k l b y := h ▸ z

lemma movePoint_frame {x y : X} (h : x = y) (z : mapsAt O p q k l b x) :
    M.frame y (M.atSite y (movePoint h z)) = M.frame x (M.atSite x z) := by
  subst y
  rfl

def endpointInput (r : IntervalParametrization) (j : CellAt X 1) (t : Fin 2)
    (x : coIndex T.C b 0) : mapsAt O p q k l b (chart 1 j (r.endpoint t).val) :=
  movePoint (endpoint_point r j t) (atCell G 0 x (endpoint r j t))

open DiskCoordinates in
theorem transportInput (tr : mapTransport O P p q k l b M) (r : IntervalParametrization)
    (j : CellAt X 1) (t : Fin 2) :
    let y := (r.endpoint t).val
    let A := G.diskAction 1 j
    let x := chart 1 j y
    let c := point 1 j
    ∃ (v : Square (atPoint p c) (atPoint p x)) (w : Square (atPoint q x) (atPoint q c)),
      (∀ s z, A.a.map (radius _ (s,putFibre p (.const _ c) y z)) =
        radius _ (s,putFibre p (chart 1 j) y (v.total z))) ∧
      (∀ s z, A.d.map (radius _ (s,putFibre q (chart 1 j) y z)) =
        radius _ (s,putFibre q (.const _ c) y (w.total z))) ∧
      ∀ a : coIndex T.C b 0,
        M.frame c (M.atSite c (FibreStableCone.post O _
          (O.liftMap (ptMap w.map) (k+(-b).toNat))
          (P.pre _ (O.liftMap (ptMap v.map) (l+b.toNat)) (endpointInput G r j t a)))) =
          G.a 0 a (endpoint r j t) := by
  obtain ⟨v,w,hv,hw,h⟩ := edgeTransport G tr j (r.endpoint t).val
  refine ⟨v,w,hv,hw,fun a => ?_⟩
  exact (h _).trans ((movePoint_frame (M := M) (endpoint_point r j t)
    (atCell G 0 a (endpoint r j t))).trans (G.eval _ _ _).symm)


include hB in
theorem of_tracks (r : IntervalParametrization) (v : ℤˣ)
    (h : ∀ (x : coIndex T.C b 0) (j : CellAt X 1),
      G.a 1 (coFirst T.C b 0 x) j =
        (v : ℤ) • (G.a 0 x (endpoint r j 0) - G.a 0 x (endpoint r j 1))) :
    ∃ ε : ℤˣ, ∀ (i : CellAt X 0) (j : CellAt X 1) (z : M.constant),
      G.a 1 (coFirst T.C b 0 ((G.a 0).symm (Pi.single i z))) j =
        ((ε : ℤ) * (B 0).repr (((CCell (emptyPair X)).d 1 0).hom (B 1 j)) i) • z := by
  obtain ⟨u,hu⟩ := boundary_apply ω B hB r M.constant
  refine ⟨v * u⁻¹,fun i j z => ?_⟩
  rw [h,AddEquiv.apply_symm_apply,mul_smul,hu,← mul_smul,
    ← Units.val_mul,inv_mul_cancel_right]
end

namespace Latitude
open FibreStableCone unitInterval
variable {X : TopCat.{u}} {D E U : Sectioned X}

def Pinch (f g h : Maps D.suspend E) : Prop :=
  ∀ (t : I) (z : D.total), h.map (D.latitude (t,z)) =
    if (t : ℝ) ≤ 1/2 then f.map (D.latitude (clip (2*t),z))
    else g.map (D.latitude (clip (2*t-1),z))

def turn (D : Sectioned X) : Maps D.suspend.suspend D.suspend.suspend where
  map := ⟨fun z => rotation D (1,z),
    (rotation D).continuous.comp (continuous_const.prodMk continuous_id)⟩
  «over» z := by
    induction z using Quot.ind with
    | _ z =>
      rcases z with x|⟨s,y⟩
      · rfl
      induction y using Quot.ind with
      | _ y =>
        rcases y with x|⟨t,z⟩ <;> rfl
  based _ := rfl
  vanishes _ h := h.elim

lemma turn_square (t s : I) (z : D.total) :
    (turn D).map (square D t s z) = square D (σ s) t z := by
  change square D (fromCenter (rx 1 t s)) (fromCenter (ry 1 t s)) z = _
  rw [(rot1 t s).1,(rot1 t s).2]

lemma turn_track (D : Sectioned X) : Track (ident D.suspend.suspend) (turn D) := by
  refine ⟨rotation D,?_,fun _ => rfl,?_,fun _ _ => rfl,fun _ _ h => h.elim⟩
  · intro z
    induction z using Quot.ind with
    | _ z =>
      rcases z with x|⟨s,y⟩
      · rfl
      induction y using Quot.ind with
      | _ y =>
        rcases y with x|⟨t,z⟩
        · exact (axis D.suspend s x).symm
        change square D (fromCenter (rx 0 s t)) (fromCenter (ry 0 s t)) z = _
        rw [(rot0 s t).1,(rot0 s t).2]
        rfl
  · intro t z
    induction z using Quot.ind with
    | _ z =>
      rcases z with x|⟨s,y⟩
      · rfl
      induction y using Quot.ind with
      | _ y =>
        rcases y with x|⟨r,z⟩ <;> rfl

def raiseTurn (f : Maps D.suspend E) : Maps D.suspend.suspend E.suspend :=
  comp (up f) (turn D)

lemma raiseTurn_eq (f : Maps D.suspend E) (t s : I) (z : D.total) :
    (raiseTurn f).map (square D t s z) =
      E.latitude (σ s, f.map (D.latitude (t,z))) := by
  change (up f).map ((turn D).map _) = _
  rw [turn_square]
  exact up_lat _ _ _

lemma Pinch.raise {f g h : Maps D.suspend E} (e : Pinch f g h) :
    Pinch (raiseTurn f) (raiseTurn g) (raiseTurn h) := by
  intro t z
  induction z using Quot.ind with
  | _ z =>
    rcases z with x|⟨s,z⟩
    · have eq (a : Maps D.suspend E) (s : I) :
        (raiseTurn a).map (D.suspend.latitude (s,D.suspend.sec x)) = E.suspend.sec x :=
        (congrArg (raiseTurn a).map (axis D.suspend s x)).trans ((raiseTurn a).based x)
      split <;> exact (eq h _).trans (eq _ _).symm
    · change (raiseTurn h).map (square D t s z) =
        if (t : ℝ) ≤ 1/2 then (raiseTurn f).map (square D _ s z)
        else (raiseTurn g).map (square D _ s z)
      rw [raiseTurn_eq,e]
      split <;> rw [raiseTurn_eq]

def value (O : Operations.{u}) (m : ℕ) (f : Maps (stage D m) (stage E m)) : ab O D E :=
  cls (D := D) (E := E) m f

lemma raises_value (O : Operations.{u}) (m : ℕ)
    (f : Maps (stage D m) (stage E m)) :
    value O m f = value (D := D) (E := E) O (m+1) (up f) :=
  Quot.sound (Move.raise (f := f) (g := up f) (up_lat f))

lemma track_value (O : Operations.{u}) (m : ℕ)
    {f g : Maps (stage D m) (stage E m)} (h : Track f g) :
    value O m f = value O m g := Quot.sound (Move.track h)

lemma turn_value (O : Operations.{u}) (f : Maps D.suspend E) :
    value (D := D.suspend) (E := E) O 0 f =
      value (D := D.suspend) (E := E) O 2 (raiseTurn (raiseTurn f)) := by
  refine (raises_value O 0 f).trans (Eq.trans ?_ ((raises_value (D := D.suspend)
    (E := E) O 1 (raiseTurn f)).trans ?_))
  · exact track_value O 1 (FibreSectionModel.Layer.trComp (turn_track D) (up f) (ident _))
  · exact track_value O 2 (FibreSectionModel.Layer.trComp (turn_track D.suspend)
      (up (raiseTurn f)) (ident _))

lemma pinch_value (O : Operations.{u}) {f g h : Maps D.suspend E} (e : Pinch f g h) :
    value (D := D.suspend) (E := E) O 0 h =
      value (D := D.suspend) (E := E) O 0 f + value (D := D.suspend) (E := E) O 0 g := by
  rw [turn_value O h,turn_value O f,turn_value O g]
  obtain ⟨a,ha,ea⟩ := (O.law D.suspend E ∅).2 0 (raiseTurn (raiseTurn f)) (raiseTurn (raiseTurn g))
  have eq : a = raiseTurn (raiseTurn h) :=
    extLat fun t z => (ea t z).trans (e.raise.raise t z).symm
  subst a
  exact ha.symm

def tent (t : I) : I := clip (min (2*t.val) (2-2*t.val))

lemma tent_zero : tent 0 = 0 := by norm_num [tent,clip_zero]
lemma tent_one : tent 1 = 0 := by norm_num [tent,clip_zero]

lemma tent_pinches (t : I) :
    tent t = if (t : ℝ) ≤ 1/2 then clip (2*t) else σ (clip (2*t-1)) := by
  unfold tent
  split
  · rw [min_eq_left (by linarith)]
  · rw [min_eq_right (by linarith)]
    let a : I := ⟨2*t-1,by constructor <;> linarith [t.property.2]⟩
    have e : 2-2*(t:ℝ) = (σ a : ℝ) := by
      change 2-2*(t:ℝ) = 1-(2*t-1)
      ring
    rw [e,clip_val,show clip (2*t-1) = a from clip_val a]

def foldTrack (f : Maps D.suspend E) : C(I × D.suspend.total,E.total) := by
  let k : C(I × I × D.total,E.total) :=
    ⟨fun z => f.map (D.latitude (min z.1 (tent z.2.1),z.2.2)),by
      have ht : Continuous tent := (continuous_projIcc (h := zero_le_one)).comp (by fun_prop)
      exact f.map.continuous.comp (D.latitude.continuous.comp
        ((continuous_fst.min (ht.comp continuous_snd.fst)).prodMk continuous_snd.snd))⟩
  refine liftLat D E k ?_ ?_
  · intro s t z ht
    change f.map (D.latitude (min s (tent t),z)) = _
    have h : tent t = 0 := ht.elim (fun e => e.symm ▸ tent_zero) (fun e => e.symm ▸ tent_one)
    rw [h,min_eq_right (show (0 : I) ≤ s from s.property.1),lat0,f.based]
  · intro s t x
    change f.map (D.latitude (_,D.sec x)) = _
    rw [axis,f.based]

def folded (f : Maps D.suspend E) : Maps D.suspend E where
  map := ⟨fun z => foldTrack f (1,z),(foldTrack f).continuous.comp
    (continuous_const.prodMk continuous_id)⟩
  «over» := FibreSectionModel.Layer.lat_ind D (fun x => E.law x)
    (fun t z => f.over (D.latitude (min 1 (tent t),z)))
  based _ := rfl
  vanishes _ h := h.elim

lemma fold_track (f : Maps D.suspend E) : Track (nil _ _ ∅) (folded f) := by
  refine ⟨foldTrack f,FibreSectionModel.Layer.lat_ind D (fun _ => rfl) ?_,
    fun _ => rfl, fun t => FibreSectionModel.Layer.lat_ind D (fun x => E.law x)
      (fun s z => f.over (D.latitude (min t (tent s),z))), fun _ _ => rfl,fun _ _ h => h.elim⟩
  intro t z
  change f.map (D.latitude (min 0 (tent t),z)) = E.sec (D.proj z)
  rw [min_eq_left (show (0 : I) ≤ tent t from (tent t).property.1),lat0,f.based]

lemma reverse_value (O : Operations.{u}) (f : Maps D.suspend E) :
    value (D := D.suspend) (E := E) O 0 (reverse f) =
      -value (D := D.suspend) (E := E) O 0 f := by
  have h : Pinch f (reverse f) (folded f) := by
    intro t z
    change f.map (D.latitude (min 1 (tent t),z)) = _
    rw [min_eq_right (show tent t ≤ (1 : I) from (tent t).property.2), tent_pinches]
    split <;> rfl
  apply eq_neg_of_add_eq_zero_left
  rw [add_comm,← pinch_value O h,← track_value O 0 (fold_track f)]
  exact (O.law D.suspend E ∅).1 0 _ (fun _ => rfl)

abbrev reflectLat (D : Sectioned X) := reverse (ident D.suspend)

lemma reflect_apply (t : I) (z : D.total) :
    (reflectLat D).map (D.latitude (t,z)) = D.latitude (σ t,z) := rfl

variable (O : Operations.{u}) (P : Precomposition O) (L : Cancellation O)
/-- Equality up to a scalar on representatives at stage zero. -/
def Scales (f g : Maps D E) (a : ℤ) : Prop :=
  value (D := D) (E := E) O 0 f = a • value (D := D) (E := E) O 0 g

variable {O} in
include L in
lemma Scales.raise {f g : Maps D E} {a : ℤ} (e : Scales O f g a) :
    Scales O (up f) (up g) a := by
  let d : ab O D.suspend E.suspend ≃+ ab O D E := L.drop _ _ ∅
  have eq (h : Maps D E) : d (value (D := D.suspend) (E := E.suspend) O 0 (up h)) =
      value (D := D) (E := E) O 0 h := by
    refine Eq.trans (L.formula D E ∅ 0 (up h)) ?_
    exact (raises_value O 0 h).symm
  apply d.injective
  rw [map_zsmul,eq,eq]
  exact e

variable {O} in
lemma Scales.postcomp {f g : Maps D E} {a : ℤ} (e : Scales O f g a) (v : Maps E U) :
    Scales O (comp v f) (comp v g) a := by
  let b : ab O D E →+ ab O D U := post O D v
  have eq (h : Maps D E) : b (value (D := D) (E := E) O 0 h) =
      value (D := D) (E := U) O 0 (comp v h) := by
    refine Eq.trans (post_cls O v 0 h) ?_
    rw [O.start]
    rfl
  unfold Scales
  rw [← eq,← eq,e,map_zsmul]

variable {O} in
include L in
lemma Scales.pull {f g : Maps D E} {a : ℤ} (e : Scales O f g a) (x : ab O E U) :
    SectionDegree.pull O P U f x = a • SectionDegree.pull O P U g x := by
  suffices h : ∀ n (v : Maps (stage E n) (stage U n)),
      SectionDegree.pull O P U f (value O n v) =
        a • SectionDegree.pull O P U g (value O n v) by
    change Stable E U ∅ at x
    induction x using Quot.ind with
    | _ z => exact h z.1 z.2
  clear x
  intro n v
  induction n generalizing D E U with
  | zero =>
    unfold value
    rw [FibreSectionModel.Layer.preCls,FibreSectionModel.Layer.preCls,O.start,O.start]
    exact e.postcomp v
  | succ n ih =>
    let w := renameMap (tail_eq E n).symm (tail_eq U n).symm v
    let d : ab O D.suspend U.suspend ≃+ ab O D U := L.drop _ _ ∅
    have hv : value O (n+1) v =
        L.drop E U ∅ (value (D := E.suspend) (E := U.suspend) O n w) := by
      unfold value
      rw [L.formula]
      have undo {A B C F : Sectioned X} (e : A = B) (i : C = F) (v : Maps B F) :
          renameMap e i (renameMap e.symm i.symm v) = v := by subst B F; rfl
      rw [show renameMap (tail_eq E n) (tail_eq U n) w = v from undo _ _ _]
    rw [hv,← FibreSectionModel.Layer.naturalDrop O P L,
      ← FibreSectionModel.Layer.naturalDrop O P L]
    have e' : Scales O (FibreSectionModel.Layer.up O f) (FibreSectionModel.Layer.up O g) a := by
      unfold FibreSectionModel.Layer.up
      rw [one_eq,one_eq]
      exact e.raise L
    exact (congrArg d (ih e' w)).trans (map_zsmul d _ _)

variable {O} in
include P in
lemma Scales.precomp {f g : Maps D E} {a : ℤ} (e : Scales O f g a) (v : Maps U D) :
    Scales O (comp f v) (comp g v) a := by
  have eq (h : Maps D E) : SectionDegree.pull O P E v (value (D := D) (E := E) O 0 h) =
      value (D := U) (E := E) O 0 (comp h v) := by
    unfold value
    rw [FibreSectionModel.Layer.preCls,O.start]
    rfl
  unfold Scales
  rw [← eq,← eq,e,map_zsmul]

def swap (D : Sectioned X) : Maps D.suspend.suspend D.suspend.suspend :=
  comp (reflectLat D.suspend) (turn D)

lemma swap_square (t s : I) (z : D.total) :
    (swap D).map (square D t s z) = square D s t z := by
  change (reflectLat D.suspend).map ((turn D).map (square D t s z)) = square D s t z
  rw [turn_square]
  unfold FibreStableCone.square
  rw [reflect_apply,symm_symm]

include P in
lemma swap_neg (D : Sectioned X) : Scales O (swap D) (ident _) (-1) := by
  have h : Scales O (reflectLat D.suspend) (ident _) (-1) := by
    unfold Scales
    rw [neg_one_zsmul]
    exact reverse_value O (ident _)
  refine Eq.trans (h.precomp P (turn D)) ?_
  exact congrArg ((-1 : ℤ) • ·) (track_value O 0 (turn_track D)).symm

def exchange (D : Sectioned X) : ∀ n, Maps (stage D.suspend n) (stage D n).suspend
  | 0 => ident _
  | n+1 => comp (swap (stage D n)) (up (exchange D n))

lemma exchange_word (n : ℕ) (w : Word n) (t : I) (z : D.total) :
    (exchange D n).map (atWord _ n w (D.latitude (t,z))) =
      (stage D n).latitude (t,atWord D n w z) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (swap (stage D n)).map ((up (exchange D n)).map
      ((stage D.suspend n).latitude (w.1,atWord _ n w.2 (D.latitude (t,z))))) = _
    rw [up_lat,ih]
    exact swap_square w.1 t _

def recast {A B : Sectioned X} (e : A = B) : Maps A B := by
  subst B
  exact ident A

lemma up_recast {A B : Sectioned X} (e : A = B) :
    up (recast e) = recast (congrArg Sectioned.suspend e) := by
  subst B
  exact extLat fun t z => up_lat (ident A) t z

include P L in
lemma exchange_sign (D : Sectioned X) (n : ℕ) :
    Scales O (exchange D n) (recast (tail_eq D n)) ((-1)^n) := by
  induction n with
  | zero =>
    unfold Scales
    rw [pow_zero,one_zsmul]
    rfl
  | succ n ih =>
    have h := ih.raise L
    rw [up_recast] at h
    have s := (swap_neg O P (stage D n)).precomp P (up (exchange D n))
    unfold Scales at *
    rw [pow_succ',mul_smul]
    exact s.trans (congrArg ((-1 : ℤ) • ·) h)

def unexchange (D : Sectioned X) : ∀ n, Maps (stage D n).suspend (stage D.suspend n)
  | 0 => ident _
  | n+1 => comp (up (unexchange D n)) (swap (stage D n))

lemma unexchange_word (n : ℕ) (w : Word n) (t : I) (z : D.total) :
    (unexchange D n).map ((stage D n).latitude (t,atWord D n w z)) =
      atWord _ n w (D.latitude (t,z)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (up (unexchange D n)).map ((swap (stage D n)).map
      (square (stage D n) t w.1 (atWord D n w.2 z))) = _
    rw [swap_square]
    exact (up_lat _ _ _).trans (congrArg (fun a => (stage D.suspend n).latitude (w.1,a))
      (ih w.2))

lemma word_surj (D : Sectioned X) (n : ℕ) (x : (stage D n).total) :
    ∃ w z, x = atWord D n w z := by
  induction n with
  | zero => exact ⟨(),x,rfl⟩
  | succ n ih =>
    have h : ∃ t z, x = (stage D n).latitude (t,z) := by
      induction x using Quot.ind with
      | _ a =>
        rcases a with x|⟨t,z⟩
        · exact ⟨0,(stage D n).sec x,(axis _ _ _).symm⟩
        · exact ⟨t,z,rfl⟩
    obtain ⟨t,z,rfl⟩ := h
    obtain ⟨w,y,rfl⟩ := ih z
    exact ⟨(t,w),y,rfl⟩

lemma undo_word (n : ℕ) (x : (stage D.suspend n).total) :
    (unexchange D n).map ((exchange D n).map x) = x := by
  obtain ⟨w,z,rfl⟩ := word_surj _ n x
  have h : ∃ t y, z = D.latitude (t,y) :=
    FibreSectionModel.Layer.lat_ind D (p := fun z => ∃ t y, z = D.latitude (t,y)) (fun a => ⟨0,D.sec a,(axis _ _ _).symm⟩)
      (fun t y => ⟨t,y,rfl⟩) z
  obtain ⟨t,y,rfl⟩ := h
  rw [exchange_word,unexchange_word]

def castGroup {A B F G : Sectioned X} (p : A = F) (q : B = G) :
    ab O A B ≃+ ab O F G := by
  subst F G
  exact AddEquiv.refl _

def reduceStage (D E : Sectioned X) : ∀ n, ab O (stage D n) (stage E n) ≃+ ab O D E
  | 0 => AddEquiv.refl _
  | n+1 => (castGroup O (tail_eq D n).symm (tail_eq E n).symm).trans
      ((reduceStage D.suspend E.suspend n).trans
        (show ab O D.suspend E.suspend ≃+ ab O D E from L.drop D E ∅))

abbrev baseVal (f : Maps D E) := value (D := D) (E := E) O 0 f

lemma cast_val {A B F G : Sectioned X} (p : A = F) (q : B = G) (f : Maps A B) :
    castGroup O p q (baseVal O f) = baseVal O (renameMap p q f) := by subst F G; rfl

lemma reduce_value (n : ℕ) (f : Maps (stage D n) (stage E n)) :
    reduceStage O L D E n (baseVal O f) = value O n f := by
  induction n generalizing D E with
  | zero => rfl
  | succ n ih =>
    rw [reduceStage,AddEquiv.trans_apply,cast_val,AddEquiv.trans_apply,ih]
    unfold value
    refine Eq.trans (L.formula D E ∅ n (renameMap (tail_eq D n).symm (tail_eq E n).symm f)) ?_
    have undo {A B C F : Sectioned X} (e : A = B) (i : C = F) (v : Maps B F) :
        renameMap e i (renameMap e.symm i.symm v) = v := by subst B F; rfl
    rw [undo]

lemma value_via_exchange (m : ℕ) (f : Maps (stage D.suspend m) (stage E m)) :
    value O m f =
      reduceStage O L D.suspend E m
        (SectionDegree.pull O P (stage E m) (exchange D m)
          (baseVal O (comp f (unexchange D m)))) := by
  unfold baseVal value
  rw [FibreSectionModel.Layer.preCls,O.start]
  have h : FibreSectionModel.Layer.comp (comp f (unexchange D m)) (exchange D m) = f :=
    extMap fun z => congrArg f.map (undo_word m z)
  rw [h]
  exact (reduce_value O L m f).symm

def Splice (m : ℕ) (f g h : Maps (stage D.suspend m) (stage E m)) : Prop :=
  ∀ (w : Word m) (t : I) (z : D.total),
    h.map (atWord D.suspend m w (D.latitude (t,z))) =
      if (t : ℝ) ≤ 1/2 then
        f.map (atWord D.suspend m w (D.latitude (clip (2*t),z)))
      else g.map (atWord D.suspend m w (D.latitude (σ (clip (2*t-1)),z)))

include P L in
lemma splice_sub (m : ℕ) {f g h : Maps (stage D.suspend m) (stage E m)}
    (e : Splice m f g h) : value O m h = value O m f - value O m g := by
  let F := comp f (unexchange D m)
  let G := comp g (unexchange D m)
  let H := comp h (unexchange D m)
  have hp : Pinch F (reverse G) H := by
    intro t x
    obtain ⟨w,z,rfl⟩ := word_surj D m x
    change h.map ((unexchange D m).map ((stage D m).latitude (t,atWord D m w z))) = _
    rw [unexchange_word,e]
    split
    · exact congrArg f.map (unexchange_word m w _ z).symm
    · exact congrArg g.map (unexchange_word m w _ z).symm
  have hb : baseVal O H = baseVal O F - baseVal O G :=
    (pinch_value O hp).trans (by rw [reverse_value,sub_eq_add_neg])
  rw [value_via_exchange O P L m h,value_via_exchange O P L m f,value_via_exchange O P L m g]
  rw [show baseVal O (comp h (unexchange D m)) = _ from hb,map_sub,map_sub]

lemma pull_recast {A B : Sectioned X} (p : A = B) (x : ab O B E) :
    SectionDegree.pull O P E (recast p) x = castGroup O p.symm rfl x := by
  subst B
  exact FibreSectionModel.Layer.pre_id O P E x

def OrderedSplice (d m : ℕ)
    (f g : Maps (stage (stage D d).suspend m) (stage E m))
    (h : Maps (stage (stage D.suspend d) m) (stage E m)) : Prop :=
  ∀ (w : Word m) (v : Word d) (t : I) (z : D.total),
    h.map (atWord _ m w (atWord D.suspend d v (D.latitude (t,z)))) =
      if (t : ℝ) ≤ 1/2 then
        f.map (atWord _ m w ((stage D d).latitude (clip (2*t),atWord D d v z)))
      else g.map (atWord _ m w ((stage D d).latitude (σ (clip (2*t-1)),atWord D d v z)))

def liftExchange (d m : ℕ) (a : Maps (stage (stage D d).suspend m) (stage E m)) :=
  comp a (O.liftMap (exchange D d) m)

lemma liftExchange_val (d m : ℕ) (a : Maps (stage (stage D d).suspend m) (stage E m)) :
    value O m (liftExchange O d m a) =
      SectionDegree.pull O P E (exchange D d) (value O m a) :=
  (FibreSectionModel.Layer.preCls O P E (exchange D d) m a).symm

include L in
include P in
lemma orderedSplice_sub (d m : ℕ)
    {f g : Maps (stage (stage D d).suspend m) (stage E m)}
    {h : Maps (stage (stage D.suspend d) m) (stage E m)}
    (e : OrderedSplice d m f g h) :
    value O m h = ((-1 : ℤ)^d) •
      castGroup O (tail_eq D d).symm rfl (value O m f - value O m g) := by
  let H := comp h (O.liftMap (unexchange D d) m)
  have s : Splice (D := stage D d) (E := E) m f g H := by
    intro w t x
    obtain ⟨v,z,rfl⟩ := word_surj D d x
    change h.map ((O.liftMap (unexchange D d) m).map (atWord _ m w
      ((stage D d).latitude (t,atWord D d v z)))) = _
    rw [liftWord,unexchange_word]
    exact e w v t z
  have he : h = liftExchange O d m H := by
    apply extMap
    intro x
    obtain ⟨w,z,rfl⟩ := word_surj _ m x
    change _ = h.map ((O.liftMap (unexchange D d) m).map
      ((O.liftMap (exchange D d) m).map (atWord _ m w z)))
    rw [liftWord,liftWord,undo_word]
  rw [he,liftExchange_val O P,splice_sub O P L m s,
    (exchange_sign O P L D d).pull P L,pull_recast]
  rfl

open DiskCoordinates
lemma reindex_cast {A B C K F G : Sectioned pt.{u}} (p : A = B) (q : C = K)
    (i : B = F) (j : K = G) (x : ab O A C) :
    reindex O i j (castGroup O p q x) = reindex O (p.trans i) (q.trans j) x := by
  subst B K F G
  rfl

lemma cancel_align_aux (A B S T : Sectioned pt.{u}) (a b c d : ℕ)
    (hs : Step a b c d) (i : stage A a = S) (j : stage B b = T)
    (p : (stage A c).suspend = stage S (d-b)) (q : stage B d = stage T (d-b))
    (x : ab O (stage A a) (stage B b)) :
    cancel O L S T (d-b) (reindex O p q (align O L A B a b c d hs x)) =
      reindex O i j x := by
  subst S T
  unfold align
  split
  · have eq : b = d := by unfold Step at hs; omega
    subst b
    rename_i h
    subst a
    revert p q
    rw [Nat.sub_self]
    intro p q
    rfl
  · have eq : a = c := by unfold Step at hs; omega
    have eq' : d = b+1 := by unfold Step at hs; omega
    subst a d
    revert p q
    rw [show b+1-b = 1 by omega]
    intro p q
    letI := O.group (stage A c).suspend (stage B b).suspend ∅
    letI := O.group (stage A c) (stage B b) ∅
    exact (L.drop (stage A c) (stage B b) ∅).apply_symm_apply x

lemma cancel_align (A B S T : Sectioned pt.{u}) (a b c d : ℕ)
    (hs : Step a b c d) (i : stage A a = S) (j : stage B b = T)
    (p : stage A.suspend c = stage S (d-b)) (q : stage B d = stage T (d-b))
    (x : ab O (stage A a) (stage B b)) :
    cancel O L S T (d-b) (reindex O p q
      (castGroup O (tail_eq A c).symm rfl (align O L A B a b c d hs x))) =
      reindex O i j x := by
  rw [reindex_cast]
  exact cancel_align_aux O L _ _ _ _ _ _ _ _ hs i j _ _ x

include P in
theorem normalized_splice (A B S T : Sectioned pt.{u}) (a b c d : ℕ)
    (hs : Step a b c d) (i : stage A a = S) (j : stage B b = T)
    (p : stage A.suspend c = stage S (d-b)) (q : stage B d = stage T (d-b))
    (x y : ab O (stage A a) (stage B b)) (m : ℕ)
    (f g : Maps (stage (stage A c).suspend m) (stage (stage B d) m))
    (h : Maps (stage (stage A.suspend c) m) (stage (stage B d) m))
    (hf : align O L A B a b c d hs x = value O m f)
    (hg : align O L A B a b c d hs y = value O m g)
    (e : OrderedSplice c m f g h) :
    cancel O L S T (d-b) (reindex O p q (value O m h)) =
      ((-1 : ℤ)^c) • (reindex O i j x - reindex O i j y) := by
  rw [orderedSplice_sub O P L _ _ e,← hf,← hg,← map_sub,
    map_zsmul,map_zsmul,cancel_align O L A B S T a b c d hs i j p q,map_sub]

end Latitude

section
open DiskCoordinates Latitude
variable {U V : TopCat.{u}} {O : Operations.{u}} {P : Precomposition O}
    {L : Cancellation O} {p : C(U,X)} {q : C(V,X)} {k l : ℕ} {b : ℤ}
    {T : SectionTower O P L p q k l unitParam}
    {M : Coordinates (mapsAt O p q k l b)} (G : GeometricCoordinates T M)

lemma stepOne (b : ℤ) : Step b.toNat (-b).toNat (DiskCoordinates.neg 1 b) (pos 1 b) := by
  unfold Step DiskCoordinates.neg pos
  omega

abbrev inputStage (A : Sectioned pt.{u}) (l : ℕ) (b : ℤ) :=
  (stage (stage A l) (DiskCoordinates.neg 1 b)).suspend

abbrev outputStage (B : Sectioned pt.{u}) (k : ℕ) (b : ℤ) :=
  stage (stage B k) (pos 1 b)

def alignInput (O : Operations.{u}) (L : Cancellation O)
    (A B : Sectioned pt.{u}) (l k : ℕ) (b : ℤ) :
    ab O (inputStage A l b) (outputStage B k b) ≃+
      ab O (stage A (l+b.toNat)) (stage B (k+(-b).toNat)) :=
  (align O L (stage A l) (stage B k) _ _ _ _ (stepOne b)).symm.trans
    (reindex O (DiskModel.stages _ _ _) (DiskModel.stages _ _ _))

theorem evaluate_edge (j : CellAt X 1) (a : coIndex T.C b 1) (m : ℕ)
    (f g : Maps (stage (inputStage (F p (point 1 j)) l b) m)
      (stage (outputStage (F q (point 1 j)) k b) m))
    (h : Maps (stage (suspended (F p (point 1 j)) l 1 b) m)
      (stage (outputStage (F q (point 1 j)) k b) m))
    (hh : (G.diskAction 1 j).trivialize (G.data.product 1 a j) =
      (G.diskAction 1 j).reduction.adj (value O m h))
    (e : OrderedSplice (DiskCoordinates.neg 1 b) m f g h) :
    G.a 1 a j =
      let c := point 1 j
      let read := (alignInput O L (F p c) (F q c) l k b).trans
        ((M.atSite c).trans (M.frame c))
      ((-1 : ℤ) ^ DiskCoordinates.neg 1 b) • (read (value O m f) - read (value O m g)) := by
  let c := point 1 j
  let A := stage (F p c) l
  let B := stage (F q c) k
  let R := (G.diskAction 1 j).reduction
  let u := align O L A B _ _ _ _ (stepOne b)
  have he := normalized_splice O P L A B _ _ _ _ _ _ (stepOne b)
    (DiskModel.stages _ _ _) (DiskModel.stages _ _ _) R.hD R.hE
    (u.symm (value O m f)) (u.symm (value O m g)) m f g h
    (u.apply_symm_apply _) (u.apply_symm_apply _) e
  rw [G.eval]
  unfold DiskAction.shift
  simp only [AddEquiv.trans_apply,hh,AddEquiv.symm_apply_apply]
  refine (congrArg (fun z => M.frame c (M.atSite c z)) he).trans ?_
  rw [map_zsmul,map_zsmul,map_sub,map_sub]
  rfl
end

namespace Latitude
open FibreStableCone unitInterval
variable {X : TopCat.{u}} {D E U : Sectioned X}

theorem pinch_exists (f g : Maps D.suspend E) : ∃ h, Pinch f g h := by
  have cc : Continuous clip := continuous_projIcc (h := zero_le_one)
  let a : C(I × D.total,E.total) :=
    ⟨fun z => f.map (D.latitude (clip (2*z.1),z.2)),
      f.map.continuous.comp (D.latitude.continuous.comp
        ((cc.comp (continuous_const.mul continuous_fst.subtype_val)).prodMk continuous_snd))⟩
  let b : C(I × D.total,E.total) :=
    ⟨fun z => g.map (D.latitude (clip (2*z.1-1),z.2)),
      g.map.continuous.comp (D.latitude.continuous.comp
        ((cc.comp ((continuous_const.mul continuous_fst.subtype_val).sub continuous_const)).prodMk
          continuous_snd))⟩
  have seam (z : I × D.total) (hz : (z.1:ℝ) = 1/2) : a z = b z := by
    change f.map (D.latitude (clip (2*z.1),z.2)) = g.map (D.latitude (clip (2*z.1-1),z.2))
    rw [show 2*(z.1:ℝ) = 1 by linarith,sub_self,clip_one,clip_zero,lat0,lat1,f.based,g.based]
  let k : C(I × D.total,E.total) := ⟨fun z => if (z.1:ℝ) ≤ 1/2 then a z else b z,
    a.continuous.if_le b.continuous continuous_fst.subtype_val continuous_const seam⟩
  have k0 (z : D.total) : k (0,z) = E.sec (D.proj z) := by
    change (if ((0:I):ℝ) ≤ 1/2 then f.map (D.latitude (clip (2*((0:I):ℝ)),z)) else b (0,z)) = _
    norm_num [clip_zero,lat0,f.based]
  have k1 (z : D.total) : k (1,z) = E.sec (D.proj z) := by
    change (if ((1:I):ℝ) ≤ 1/2 then a (1,z) else g.map (D.latitude (clip (2*((1:I):ℝ)-1),z))) = _
    norm_num [clip_one,lat1,g.based]
  have ks (t : I) (x : X) : k (t,D.sec x) = E.sec x := by
    change (if (t:ℝ) ≤ 1/2 then f.map (D.latitude (_,D.sec x)) else g.map (D.latitude (_,D.sec x))) = _
    rw [axis,axis,f.based,g.based,ite_self]
  have ko (t : I) (z : D.total) : E.proj (k (t,z)) = D.proj z := by
    change E.proj (if (t:ℝ) ≤ 1/2 then f.map (D.latitude (_,z)) else g.map (D.latitude (_,z))) = _
    split
    · exact f.over _
    · exact g.over _
  exact ⟨FibreSectionModel.Layer.fromLat _ _ k k0 k1 ks ko,fun _ _ => rfl⟩

theorem splice_exists (m : ℕ) (f g : Maps (stage D.suspend m) (stage E m)) :
    ∃ h, Splice m f g h := by
  obtain ⟨k,hk⟩ := pinch_exists (comp f (unexchange D m)) (reverse (comp g (unexchange D m)))
  refine ⟨comp k (exchange D m),fun w t z => ?_⟩
  change k.map ((exchange D m).map (atWord _ m w (D.latitude (t,z)))) = _
  rw [exchange_word,hk]
  split
  · exact congrArg f.map (unexchange_word _ _ _ _)
  · exact congrArg g.map (unexchange_word _ _ _ _)

theorem orderedSplice_exists (O : Operations.{u}) (d m : ℕ)
    (f g : Maps (stage (stage D d).suspend m) (stage E m)) :
    ∃ h, OrderedSplice d m f g h := by
  obtain ⟨k,hk⟩ := splice_exists m f g
  refine ⟨liftExchange O d m k,fun w v t z => ?_⟩
  change k.map ((O.liftMap (exchange D d) m).map (atWord _ m w
    (atWord D.suspend d v (D.latitude (t,z))))) = _
  rw [liftWord,exchange_word]
  exact hk w t _

open DiskCoordinates
def middle : I := ⟨1/2,by constructor <;> norm_num⟩
def mix (s x y : I) : I :=
  ⟨(1-s.val)*x.val + s.val*y.val,by
    have h := sub_nonneg.mpr s.property.2
    constructor
    · exact add_nonneg (mul_nonneg h x.property.1) (mul_nonneg s.property.1 y.property.1)
    · nlinarith [mul_le_mul_of_nonneg_left x.property.2 h,
        mul_le_mul_of_nonneg_left y.property.2 s.property.1]⟩

lemma mix_zero (x y : I) : mix 0 x y = x := Subtype.ext (by simp [mix])
lemma mix_one (x y : I) : mix 1 x y = y := Subtype.ext (by simp [mix])
lemma mix_self (s x : I) : mix s x x = x := Subtype.ext (by simp [mix]; ring)
lemma mix_cont {Z : Type*} [TopologicalSpace Z] {s x y : Z → I}
    (hs : Continuous s) (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun z => mix (s z) (x z) (y z)) :=
  (((continuous_const.sub hs.subtype_val).mul hx.subtype_val).add
    (hs.subtype_val.mul hy.subtype_val)).subtype_mk _

def time (C : Charts.{u}) (x : disk.{u} 1) := (C.split 0 x).2

lemma time_injective (C : Charts.{u}) : Function.Injective (time C) := by
  intro x y h
  apply (C.split 0).injective
  exact Prod.ext (Subsingleton.elim _ _) h

lemma time_rim (C : Charts.{u}) (x : disk.{u} 1) :
    x ∈ rim 1 ↔ time C x = 0 ∨ time C x = 1 := by
  rw [C.boundary]
  refine or_iff_right ?_
  intro h
  have eq := (DiskModel.rim_iff _ _).mp h
  rw [Subsingleton.elim (C.split 0 x).1.down.val 0,norm_zero] at eq
  exact zero_ne_one eq

lemma collar_time (C : Charts.{u}) :
    ∃ r : C(I,I), r 0 = 0 ∧ r 1 = 1 ∧
      (∀ x : disk.{u} 1, r (time C (C.inner x)) = middle) ∧
      ∀ t (x : rim.{u} 1), r (time C (C.outer t x)) = mix t middle (time C x.val) := by
  let a : C(disk.{u} 1 × PUnit.{u+1}, ULift.{u} I) := .const _ (.up middle)
  let b : C(I × rim.{u} 1 × PUnit.{u+1}, ULift.{u} I) :=
    ⟨fun z => .up (mix z.1 middle (time C z.2.1.val)), continuous_uliftUp.comp
      (mix_cont continuous_fst continuous_const
        ((C.split 0).continuous.snd.comp continuous_snd.fst.subtype_val))⟩
  obtain ⟨g,hi,ho⟩ := DiskModel.join a b (fun x y => congrArg ULift.up (mix_zero _ _))
  let inv : C(I,disk.{u} 1) := ⟨fun t => (C.split 0).symm (ULift.up (LocalSpec.centre 0),t),
    (C.split 0).symm.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let r : C(I,I) := ⟨fun t => (g (inv t,PUnit.unit)).down,
    continuous_uliftDown.comp (g.continuous.comp (inv.continuous.prodMk continuous_const))⟩
  have ti (t : I) : time C (inv t) = t :=
    congrArg Prod.snd ((C.split 0).apply_symm_apply _)
  have rt (x : disk.{u} 1) : r (time C x) = (g (x,PUnit.unit)).down :=
    congrArg (fun y => (g (y,PUnit.unit)).down) (time_injective C (ti _))
  have endpt (t : I) (h : t = 0 ∨ t = 1) : r t = t := by
    let z : rim.{u} 1 := ⟨inv t,(time_rim C _).mpr (by rw [ti]; exact h)⟩
    have e := congrArg ULift.down (ho 1 z PUnit.unit)
    rw [DiskCoordinates.outerEnd] at e
    exact e.trans ((mix_one _ _).trans (ti _))
  refine ⟨r,endpt 0 (.inl rfl),endpt 1 (.inr rfl),fun x => ?_,fun t x => ?_⟩
  · rw [rt,show C.inner x = DiskModel.inner x from DiskModel.vec_inj (C.inner_eq x)]
    exact congrArg ULift.down (hi x PUnit.unit)
  · rw [rt,show C.outer t x = DiskModel.outer t x from DiskModel.vec_inj (C.outer_eq t x)]
    exact congrArg ULift.down (ho t x PUnit.unit)

lemma retime (D : Sectioned X) (r : C(I,I)) (hr : r 0 = 0) (hs : r 1 = 1) :
    ∃ v : Maps D.suspend D.suspend, Track (ident _) v ∧
      ∀ t z, v.map (D.latitude (t,z)) = D.latitude (r t,z) := by
  let k : C(I × I × D.total,D.suspend.total) :=
    ⟨fun z => D.latitude (mix z.1 z.2.1 (r z.2.1),z.2.2),D.latitude.continuous.comp
      ((mix_cont continuous_fst continuous_snd.fst
        (r.continuous.comp continuous_snd.fst)).prodMk continuous_snd.snd)⟩
  let H := liftLat D D.suspend k (by
    intro s t z ht
    change D.latitude (mix s t (r t),z) = _
    rcases ht with rfl|rfl
    · rw [hr,mix_self,lat0]
    · rw [hs,mix_self,lat1]) (fun _ _ _ => axis _ _ _)
  have overH (s : I) : ∀ z, D.suspend.proj (H (s,z)) = D.suspend.proj z :=
    FibreSectionModel.Layer.lat_ind D (fun _ => rfl) (fun _ _ => rfl)
  let v : Maps D.suspend D.suspend :=
    ⟨⟨fun z => H (1,z),H.continuous.comp (continuous_const.prodMk continuous_id)⟩,
      overH 1,fun _ => rfl,fun _ h => h.elim⟩
  refine ⟨v,⟨H,FibreSectionModel.Layer.lat_ind D (fun _ => rfl) ?_,fun _ => rfl,
    overH,fun _ _ => rfl,fun _ _ h => h.elim⟩,?_⟩
  · intro t z
    exact congrArg (fun u => D.latitude (u,z)) (mix_zero t (r t))
  · intro t z
    exact congrArg (fun u => D.latitude (u,z)) (mix_one t (r t))

lemma retime_class (O : Operations.{u}) (P : Precomposition O)
    (d m : ℕ) (h : Maps (stage (stage D.suspend d) m) (stage E m))
    (r : C(I,I)) (hr : r 0 = 0) (hs : r 1 = 1) :
    ∃ k : Maps (stage (stage D.suspend d) m) (stage E m),
      value O m h = value O m k ∧ ∀ w v t z,
      k.map (atWord _ m w (atWord _ d v (D.latitude (t,z)))) =
      h.map (atWord _ m w (atWord _ d v (D.latitude (r t,z)))) := by
  obtain ⟨a,ha,ea⟩ := retime D r hr hs
  have liftId : O.liftMap (ident D.suspend) d = ident (stage D.suspend d) := by
    apply extMap
    intro z
    obtain ⟨v,y,rfl⟩ := word_surj _ d z
    exact liftWord O _ d v y
  have ht := FibreSectionModel.Layer.upTrack O ha d
  rw [liftId] at ht
  refine ⟨comp h (O.liftMap (O.liftMap a d) m),?_,fun w v t z => ?_⟩
  · refine (FibreSectionModel.Layer.pre_id O P E (value O m h)).symm.trans ?_
    exact (FibreSectionModel.Layer.pre_track O P E ht (value O m h)).trans
      (FibreSectionModel.Layer.preCls O P E (O.liftMap a d) m h)
  · change h.map ((O.liftMap (O.liftMap a d) m).map (atWord _ m w
      (atWord _ d v (D.latitude (t,z))))) = _
    rw [liftWord,liftWord,ea]

lemma word_proj (n : ℕ) (v : Word n) (z : D.total) :
    (stage D n).proj (atWord D n v z) = D.proj z := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih v.2

variable {d m : ℕ}
    {f g : Maps (stage (stage D d).suspend m) (stage E m)}
    {h : Maps (stage (stage D.suspend d) m) (stage E m)}

lemma OrderedSplice.left (e : OrderedSplice d m f g h) (w : Word m) (v : Word d)
    (t : I) (z : D.total) :
    h.map (atWord _ m w (atWord _ d v (D.latitude (mix t middle 0,z)))) =
    f.map (atWord _ m w ((stage D d).latitude (σ t,atWord D d v z))) := by
  have eq : (mix t middle 0 : ℝ) = (1-t.val)/2 := by simp [mix,middle]; ring
  rw [e,ite_eq_left (by rw [eq]; linarith [t.property.1]),eq,
    show 2*((1-(t:ℝ))/2) = (σ t : ℝ) by change _ = 1-(t:ℝ); ring,clip_val]

lemma OrderedSplice.mid (e : OrderedSplice d m f g h) (w : Word m) (v : Word d)
    (z : D.total) :
    h.map (atWord _ m w (atWord _ d v (D.latitude (middle,z)))) =
    (stage E m).sec (D.proj z) := by
  have q := e.left w v 0 z
  rw [mix_zero,symm_zero,lat1,FibreSectionModel.Layer.word_axis,f.based] at q
  refine q.trans (congrArg (stage E m).sec ?_)
  exact word_proj d v z

lemma OrderedSplice.right (e : OrderedSplice d m f g h) (w : Word m) (v : Word d)
    (t : I) (z : D.total) :
    h.map (atWord _ m w (atWord _ d v (D.latitude (mix t middle 1,z)))) =
    g.map (atWord _ m w ((stage D d).latitude (σ t,atWord D d v z))) := by
  by_cases ht : t = 0
  · subst t
    rw [mix_zero,e.mid,symm_zero,lat1,FibreSectionModel.Layer.word_axis,g.based]
    apply congrArg (stage E m).sec
    exact (word_proj d v z).symm
  have eq : (mix t middle 1 : ℝ) = (1+t.val)/2 := by simp [mix,middle]; ring
  have hp : 0 < (t:ℝ) := lt_of_le_of_ne t.property.1 (fun h => ht (Subtype.ext h.symm))
  rw [e,ite_eq_right (by rw [eq]; linarith),eq,
    show 2*((1+(t:ℝ))/2)-1 = t.val by ring,clip_val]

theorem collar_maps (O : Operations.{u}) (P : Precomposition O) (C : Charts.{u})
    (d m : ℕ) (f g : Maps (stage (stage D d).suspend m) (stage E m)) :
    ∃ h k : Maps (stage (stage D.suspend d) m) (stage E m),
      OrderedSplice d m f g h ∧ value O m h = value O m k ∧
      (∀ w v x z, k.map (atWord _ m w (atWord _ d v
        (D.latitude (time C (C.inner x),z)))) = (stage E m).sec (D.proj z)) ∧
      (∀ w v t (x : rim.{u} 1) z, k.map (atWord _ m w (atWord _ d v
        (D.latitude (time C (C.outer t x),z)))) =
        (if time C x.val = 0 then f else g).map
          (atWord _ m w ((stage D d).latitude (σ t,atWord D d v z)))) := by
  obtain ⟨h,e⟩ := orderedSplice_exists O d m f g
  obtain ⟨r,hr,hs,hi,ho⟩ := collar_time C
  obtain ⟨k,hk,ek⟩ := retime_class O P d m h r hr hs
  refine ⟨h,k,e,hk,fun w v x z => ?_,fun w v t x z => ?_⟩
  · rw [ek,hi,e.mid]
  · rw [ek,ho]
    split
    · rename_i a
      rw [a,e.left]
    · rename_i a
      rw [((time_rim C _).mp x.property).resolve_left a,e.right]

end Latitude

section
open DiskCoordinates Latitude
variable {X U V : TopCat.{u}} {O : Operations.{u}} {P : Precomposition O}
    {L : Cancellation O} {p : C(U,X)} {q : C(V,X)} {k l n : ℕ} {b : ℤ}
    {x : X} {C : Charts.{u}}

lemma reader_unique (r : Reader q x n) (z : (fibreCone (fixed q x n)).total) :
    r.read z = (coneTriv q x n).read z := by
  induction z using Quot.ind with
  | _ z =>
    rcases z with (y|y)|⟨t,y⟩
    · exact r.tip y
    · exact r.axis y
    · exact r.line t y

def outputTriv (q : C(V,X)) (x : X) (n k e m : ℕ) :=
  (((coneTriv q x n).iterate k).iterate e).iterate m

lemma adj_class (R : Desuspension C O L p q x k l n b) (m : ℕ)
    (h : Maps (stage (suspended (F p x) l n b) m)
      (stage (stage (stage (F q x) k) (pos n b)) m))
    (a : Maps (stage (stage (domain p x n l) (DiskCoordinates.neg n b)) m)
      (stage (stage (rangeObj q x n k) (pos n b)) m))
    (ha : ∀ w v z, (outputTriv q x n k (pos n b) m).read
      (a.map (atWord _ m w (atWord _ (DiskCoordinates.neg n b) v z))) =
      h.map (atWord _ m w (atWord _ (DiskCoordinates.neg n b) v (R.collapse z)))) :
    R.adj (value O m h) = value O m a := by
  obtain ⟨g,r,hg,hr,he⟩ := R.action m h
  let J := outputTriv q x n k (pos n b) m
  have eq (z : (stage (stage (rangeObj q x n k) (pos n b)) m).total) :
      r z = J.read z := by
    obtain ⟨u,z,rfl⟩ := word_surj _ m z
    obtain ⟨v,z,rfl⟩ := word_surj _ (pos n b) z
    obtain ⟨w,z,rfl⟩ := word_surj (fibreCone (fixed q x n)) k z
    unfold J outputTriv
    rw [hr,readWord,readWord,readWord,reader_unique]
  have ga : g = a := by
    apply FibreStableCone.extMap
    intro z
    refine (J.wr (g.map z)).symm.trans ((congrArg J.write (Prod.ext
      ((g.over z).trans (a.over z).symm) ?_)).trans (J.wr (a.map z)))
    obtain ⟨u,z,rfl⟩ := word_surj _ m z
    obtain ⟨v,z,rfl⟩ := word_surj _ (DiskCoordinates.neg n b) z
    exact (eq _).symm.trans ((he u v z).trans (ha u v z).symm)
  subst g
  exact hg

variable [CWStructure X]
    {T : SectionTower O P L p q k l unitParam}
    {M : Coordinates (mapsAt O p q k l b)} (G : GeometricCoordinates T M)

theorem evaluate_collars (j : CellAt X 1) (a : coIndex T.C b 1) (m : ℕ)
    (f g : Maps (stage (inputStage (F p (point 1 j)) l b) m)
      (stage (outputStage (F q (point 1 j)) k b) m))
    (u : Maps (stage (stage (domain p (point 1 j) 1 l) (DiskCoordinates.neg 1 b)) m)
      (stage (stage (rangeObj q (point 1 j) 1 k) (pos 1 b)) m))
    (hu : (G.diskAction 1 j).trivialize (G.data.product 1 a j) = value O m u)
    (base : ∀ w v z, (outputTriv q (point 1 j) 1 k (pos 1 b) m).read
      (u.map (atWord _ m w (atWord _ (DiskCoordinates.neg 1 b) v
        ((includeBase _ (rim 1)).map z)))) =
      (stage (outputStage (F q (point 1 j)) k b) m).sec PUnit.unit)
    (edge : ∀ w v t z, (outputTriv q (point 1 j) 1 k (pos 1 b) m).read
      (u.map (atWord _ m w (atWord _ (DiskCoordinates.neg 1 b) v
        (cylinder _ (rim 1) (t,z))))) =
      (if Latitude.time G.charts ((DiskCoordinates.flat p (point 1 j) 1 l).proj z.val) = 0 then f else g).map
        (atWord _ m w ((stage (stage (F p (point 1 j)) l) (DiskCoordinates.neg 1 b)).latitude
          (unitInterval.symm t,atWord _ (DiskCoordinates.neg 1 b) v
            ((G.diskAction 1 j).reduction.src z.val))))) :
    G.a 1 a j =
      let c := point 1 j
      let read := (alignInput O L (F p c) (F q c) l k b).trans
        ((M.atSite c).trans (M.frame c))
      ((-1 : ℤ) ^ DiskCoordinates.neg 1 b) • (read (value O m f) - read (value O m g)) := by
  obtain ⟨h,r,hs,he,hi,ho⟩ := collar_maps O P G.charts (DiskCoordinates.neg 1 b) m f g
  refine evaluate_edge G j a m f g h (hu.trans ?_) hs
  rw [he]
  symm
  apply adj_class
  intro w v z
  induction z using Quot.ind with
  | _ z =>
    rcases z with z|⟨t,z⟩
    · refine (base w v z).trans ?_
      erw [(G.diskAction 1 j).reduction.piece z]
      exact (hi w v ((DiskCoordinates.flat p (point 1 j) 1 l).proj z) ((G.diskAction 1 j).reduction.src z)).symm
    · refine (edge w v t z).trans ?_
      erw [(G.diskAction 1 j).reduction.edge t z]
      exact (ho w v t ⟨_,z.property⟩ ((G.diskAction 1 j).reduction.src z.val)).symm
end

namespace FlatRow
open FibreStableCone Latitude
variable {X U V : TopCat.{u}} {D E F A : Sectioned X}
    (O : Operations.{u}) (P : Precomposition O) (L : Cancellation O)

lemma post_align (f : Maps E F) (a b c d : ℕ) (e : Step a b c d)
    (z : ab O (stage D a) (stage E b)) :
    align O L D F a b c d e (post O _ (O.liftMap f b) z) =
      post O _ (O.liftMap f d) (align O L D E a b c d e z) := by
  unfold align
  split_ifs
  · rename_i h
    have h' : b = d := by unfold Step at e; omega
    subst a d
    rfl
  · have ha : a = c := by unfold Step at e; omega
    have hd : d = b + 1 := by unfold Step at e; omega
    subst a d
    letI := O.group (stage D c) (stage E b) ∅
    letI := O.group (stage D c) (stage F b) ∅
    letI := O.group (stage D c).suspend (stage E b).suspend ∅
    letI := O.group (stage D c).suspend (stage F b).suspend ∅
    rw [step_eq]
    apply (L.drop (stage D c) (stage F b) ∅).injective
    exact ((L.drop _ _ ∅).apply_symm_apply _).trans
      ((natural O L _ (O.liftMap f b) ((L.drop (stage D c) (stage E b) ∅).symm z)).trans
        (congrArg (post O _ _) ((L.drop _ _ ∅).apply_symm_apply z))).symm

lemma post_pre (v : Maps A D) (f : Maps E F) (z : ab O D E) :
    SectionDegree.pull O P F v (post O D f z) =
      post O A f (SectionDegree.pull O P E v z) := by
  change Stable D E ∅ at z
  induction z using Quot.ind with
  | _ z =>
    obtain ⟨n,g⟩ := z
    change SectionDegree.pull O P F v (post O D f (cls (D := D) (E := E) n g)) =
      post O A f (SectionDegree.pull O P E v (cls (D := D) (E := E) n g))
    rw [post_cls,FibreSectionModel.Layer.preCls,FibreSectionModel.Layer.preCls,post_cls]
    rfl

variable [CWStructure X]

lemma post_back (f : Maps E F) (a r c v : ℤ) (ha : a+1=c) (hr : r+1=v)
    (x : localGroup O D E c v) :
    indexBack (D := D) (E := F) O a r c v ha hr
      (post O _ (O.liftMap f v.toNat) x) =
    post O _ (O.liftMap f (r+1).toNat) (indexBack O a r c v ha hr x) := by
  subst c v
  rfl

variable {O P L} {p : C(U,X)} {q : C(V,X)} {k l : ℕ} {b : ℤ}
    {T : SectionTower O P L p q k l unitParam} (W : ProductData T b)

abbrev rawVal (n : ℕ) (x : coIndex T.C b n) := W.changeTarget n (W.row n x)

lemma raw_face (x : coIndex T.C b 0) :
    let a := ((0 : ℕ) : ℤ)
    let c := ((1 : ℕ) : ℤ)
    let r := a-b
    let s := W.comparisons
    indexBack O a r c (c-b) (by omega) (by omega) (rawVal W 1 (coFirst T.C b 0 x)) =
      SectionDegree.pull O P (stage (bare q k) (r+1).toNat)
        (face (s a r) (s (a+1) (r+1)))
        (align O L _ _ _ _ _ _ (indices r) (rawVal W 0 x)) := by
  let a := ((0 : ℕ) : ℤ)
  let c := ((1 : ℕ) : ℤ)
  let r := a-b
  let s := W.comparisons
  let f := O.liftMap (unitMap (fibreCone q)) k
  let D := source p l unitParam
  let E := target q k
  let J := bare q k
  let i := indexBack (D := D) (E := J) O a r c (c-b) (by omega) (by unfold r; omega)
  let u : localGroup O D J c (c-b) ≃+ localGroup O D E c (c-b) := (W.changeTarget 1).symm
  let j := indexBack (D := D) (E := E) O a r c (c-b) (by omega) (by unfold r; omega)
  have hinj : Function.Injective (post O (stage (localObj D (stepIncl (a+1)))
      (-(r+1)).toNat) (O.liftMap f (r+1).toNat)) := by
    have eq (z : localGroup O D J (a+1) (r+1)) :
        post O _ (O.liftMap f (r+1).toNat) z = j (u (i.symm z)) := by
      have e := post_back (D := D) O f a r c (c-b) (by omega) (by unfold r; omega) (i.symm z)
      change j (post O _ (O.liftMap f (c-b).toNat) (i.symm z)) =
        post O _ (O.liftMap f (r+1).toNat) (i (i.symm z)) at e
      rw [i.apply_symm_apply] at e
      exact e.symm.trans (congrArg j (W.changeTarget_inv 1 _).symm)
    exact fun y z h => i.symm.injective (u.injective (j.injective
      ((eq y).symm.trans (h.trans (eq z)))))
  apply hinj
  have raw_eq (n : ℕ) (z : coIndex T.C b n) :
      post O _ (O.liftMap f ((n:ℤ)-b).toNat) (rawVal W n z) = W.row n z :=
    (W.changeTarget_inv n _).symm.trans ((W.changeTarget n).symm_apply_apply _)
  rw [← post_back,← post_pre,← post_align]
  rw [raw_eq,raw_eq,W.face_eq]
  exact indexBack_localD s a r c (c-b) _ _ _

open DiskCoordinates
variable {C : Charts.{u}} {n : ℕ} {i : CellAt X n}

def restrictRep (A : DiskAction C O P L p q k l b n i) (d e m : ℕ)
    (f : Maps (stage (stage (localObj (source p l unitParam) (stepIncl n)) d) m)
      (stage (stage (bare q k) e) m)) :
    Maps (stage (stage (domain p (point n i) n l) d) m)
      (stage (stage (rangeObj q (point n i) n k) e) m) :=
  let h := (((localChart n (source p l unitParam) i).iterate d).iterate m).read
    ((((coneChange q (chart n i)).iterate k).iterate e).iterate m) f
  comp (O.liftMap (O.liftMap (O.liftMap A.d k) e) m)
    (comp (comp h (O.liftMap (O.liftMap (W.relativeSource n i) d) m))
      (O.liftMap (O.liftMap A.rel d) m))

lemma restrictRep_cls (A : DiskAction C O P L p q k l b n i) (m : ℕ)
    (f : Maps (stage (rowSource p l b n) m) (stage (stage (bare q k) (pos n b)) m))
    (x : coIndex T.C b n) (hf : rawVal W n x = value O m f) :
    A.trivialize (W.product n x i) =
      value O m (restrictRep W A (DiskCoordinates.neg n b) (pos n b) m f) := by
  rw [W.restriction,← show rawVal W n x = W.changeTarget n (W.row n x) from rfl,hf]
  unfold value
  rw [W.raw_cls,W.rawDisk_eq,← A.paths_eq,A.transport_eq,
    FibreSectionModel.Layer.preCls,FibreSectionModel.Layer.preCls,post_cls]
  rfl

end FlatRow
namespace Points
open DiskCoordinates Latitude
variable {X U V : TopCat.{u}} {p : C(U,X)} {q : C(V,X)} {x : X}

def atBase (x : X) : C(pt.{u},X) := .const _ x
def atDisk (x : X) : C(disk.{u} 0,X) := .const _ x

def putCone (p : C(U,X)) (x : X) : C((F p x).total,(fibreCone p).total) :=
  (coneDown p (atDisk x)).comp
    ⟨fun z => coneWriter p x 0 (origin,z),
      (coneWriter p x 0).continuous.comp (continuous_const.prodMk continuous_id)⟩

variable [T2Space X]
def fibreChange (p : C(U,X)) (x : X) :
    Change (atBase x) (fibreCone p) (F p x) := by
  let B := coneChange p (atDisk x)
  let R := coneTriv p x 0
  let c : C(Graph (atBase x) (fibreCone p).proj,Graph (atDisk x) (fibreCone p).proj) :=
    ⟨fun z => ⟨(origin,z.val.2),z.property⟩,
      (continuous_const.prodMk continuous_subtype_val.snd).subtype_mk _⟩
  refine ⟨putCone p x,?_,?_,R.read.comp (B.up.comp c),fun _ => rfl,?_,?_⟩
  · intro z
    exact B.proj (R.write (origin,z))
  · intro y
    cases y
    rfl
  · intro z
    change B.down (R.write (origin,R.read (B.up (c z)))) = _
    have h : origin = (fibreCone (fixed p x 0)).proj (B.up (c z)) := (B.up_proj (c z)).symm
    rw [h,R.wr]
    exact B.down_up (c z)
  · intro z
    change R.read (B.up ⟨(origin,B.down (R.write (origin,z))),_⟩) = z
    refine Eq.trans (congrArg R.read ?_) (R.rw' origin z)
    refine Eq.trans ?_ (B.up_down (R.write (origin,z)))
    exact congrArg B.up (Subtype.ext (Prod.ext (R.proj origin z).symm rfl))

lemma point_word {Y : TopCat.{u}} {a : C(Y,X)} {D : Sectioned X} {E : Sectioned Y}
    [LocallyCompactSpace Y] (B : Change a D E) (n : ℕ) (v : Word n) (z : E.total) :
    (B.iterate n).down (atWord E n v z) = atWord D n v (B.down z) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact congrArg (fun y => (stage D n).latitude (v.1,y)) (ih v.2)

omit [T2Space X] in
lemma over_word {Y : TopCat.{u}} {a : C(Y,X)} {D : Sectioned X} {E : Sectioned Y}
    (B : OverMap a E D) (n : ℕ) (v : Word n) (z : E.total) :
    (B.iterate n).val (atWord E n v z) = atWord D n v (B.val z) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact congrArg (fun y => (stage D n).latitude (v.1,y)) (ih v.2)

def fibreRead {Y : TopCat.{u}} (p : C(U,X)) (f : C(Y,X)) (y : Y)
    (z : (fibreCone (cp p f)).total) (hz : (fibreCone (cp p f)).proj z = y) :
    (F p (f y)).total :=
  (fibreChange p (f y)).up ⟨(PUnit.unit,coneDown p f z),
    ((coneDown_proj p f z).trans (congrArg f hz)).symm⟩

lemma read_centre {Y : TopCat.{u}} (p : C(U,X)) (f : C(Y,X)) (y : Y) :
    fibreRead p f y (centre (cp p f) y) rfl = DiskModel.tip (atPoint p (f y)) PUnit.unit := by
  apply (fibreChange p (f y)).inject (Subsingleton.elim _ _)
  exact (fibreChange p (f y)).down_up _

lemma read_radius {Y : TopCat.{u}} (p : C(U,X)) (f : C(Y,X)) (y : Y) (t : I)
    (z : fibre p (f y)) :
    fibreRead p f y (radius (cp p f) (t,putFibre p f y z)) rfl =
      DiskModel.line (atPoint p (f y)) t z := by
  apply (fibreChange p (f y)).inject (Subsingleton.elim _ _)
  exact (fibreChange p (f y)).down_up _

lemma read_fixed (p : C(U,X)) (x : X) (n : ℕ)
    (z : (fibreCone (fixed p x n)).total) (y : disk.{u} n)
    (hz : (fibreCone (fixed p x n)).proj z = y) :
    fibreRead p (.const _ x) y z hz = (coneTriv p x n).read z := by
  subst y
  apply (fibreChange p x).inject (Subsingleton.elim _ _)
  refine Eq.trans ((fibreChange p x).down_up _) ?_
  induction z using Quot.ind with
  | _ z => rcases z with (y|y)|⟨t,y⟩ <;> rfl

lemma read_lift {Y : TopCat.{u}} {f g : C(Y,X)} {K : f.Homotopy g}
    {a : Maps (fibreCone (cp p f)) (fibreCone (cp p g))}
    (ha : Lifted p K a) (y : Y) (v : Square (atPoint p (f y)) (atPoint p (g y)))
    (hv : ∀ t z, a.map (radius (cp p f) (t,putFibre p f y z)) =
        radius (cp p g) (t,putFibre p g y (v.total z)))
    (z : (fibreCone (cp p f)).total) (hz : (fibreCone (cp p f)).proj z = y) :
    fibreRead p g y (a.map z) ((a.over z).trans hz) =
      (ptMap v.map).map (fibreRead p f y z hz) := by
  obtain ⟨s,_,_,hc,_⟩ := ha
  induction z using Quot.ind with
  | _ z =>
    rcases z with (w|w)|⟨t,⟨⟨w,u⟩,hu⟩⟩
    · change w = y at hz
      subst w
      have h : v.base PUnit.unit = PUnit.unit := Subsingleton.elim _ _
      apply (fibreChange p (g y)).inject (Subsingleton.elim _ _)
      refine Eq.trans ((fibreChange p (g y)).down_up _) ?_
      change coneDown p g (a.map (centre (cp p f) y)) =
        (fibreChange p (g y)).down ((ptMap v.map).map (fibreRead p f y (centre (cp p f) y) rfl))
      rw [hc,read_centre]
      exact congrArg (fun w => (fibreChange p (g y)).down (DiskModel.tip (atPoint p (g y)) w)) h.symm
    · change w = y at hz
      subst w
      apply (fibreChange p (g y)).inject (Subsingleton.elim _ _)
      refine Eq.trans ((fibreChange p (g y)).down_up _) ?_
      have hr : fibreRead p f y ((fibreCone (cp p f)).sec y) rfl =
          (F p (f y)).sec PUnit.unit := (fibreChange p _).up_sec _
      change coneDown p g (a.map ((fibreCone (cp p f)).sec y)) =
        (fibreChange p (g y)).down ((ptMap v.map).map
          (fibreRead p f y ((fibreCone (cp p f)).sec y) rfl))
      rw [a.based,hr,MapRel.based]
      rfl
    · change w = y at hz
      subst w
      let u' : fibre p (f y) := ⟨u,hu.symm⟩
      apply (fibreChange p (g y)).inject (Subsingleton.elim _ _)
      refine Eq.trans ((fibreChange p (g y)).down_up _) ?_
      change coneDown p g (a.map (radius _ (t,putFibre p f y u'))) =
        (fibreChange p (g y)).down ((ptMap v.map).map
          (fibreRead p f y (radius _ (t,putFibre p f y u')) rfl))
      rw [hv,read_radius]
      rfl

def sourceAt (p : C(U,X)) (x : X) (l : ℕ) :
    OverMap (atBase x) (stage (F p x) l) (source p l unitParam) :=
  let a : OverMap (atBase x) (F p x) (tensor (fibreCone p) unitParam) :=
    ⟨⟨fun z => pair _ unitParam (.inl PUnit.unit,(fibreChange p x).down z),
      (pair _ unitParam).continuous.comp
        (continuous_const.prodMk (fibreChange p x).down.continuous)⟩,
      fun z => (fibreChange p x).proj z,fun _ => Quot.sound (.sec _ _)⟩
  a.iterate l

section
variable [CWStructure X]

def onVertex (p : C(U,X)) (x : X) (hx : x ∈ upper X 0) (l : ℕ) :
    OverMap (atBase x) (stage (F p x) l) (localObj (source p l unitParam) (stepIncl 0)) := by
  let a := sourceAt p x l
  let u := partMap a (B := upper X 0) (fun _ => hx)
  refine ⟨(piece _ (stepIncl 0)).comp u,fun z => a.proj z,fun y => ?_⟩
  refine Eq.trans (congrArg (piece _ (stepIncl 0)) (partMap_axis a (B := upper X 0)
    (fun _ => hx) y)) ?_
  exact Quot.sound (.based _)

end

variable {Y : TopCat.{u}} [LocallyCompactSpace Y]
    {D E : Sectioned X} {A B : Sectioned Y} {u : C(Y,X)}

lemma changeTail (t : Change u E B) (n : ℕ) :
    HEq (t.suspend.iterate n) (t.iterate (n+1)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have step {D E : Sectioned X} {A B : Sectioned Y} (e : D = E) (i : A = B)
        {v : Change u D A} {w : Change u E B} (h : HEq v w) : HEq v.suspend w.suspend := by
      subst E B
      cases eq_of_heq h
      rfl
    exact step (tail_eq E n) (tail_eq B n) ih

lemma overTail (s : OverMap u A D) (n : ℕ) :
    HEq (s.suspend.iterate n) (s.iterate (n+1)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have step {D E : Sectioned X} {A B : Sectioned Y} (e : D = E) (i : A = B)
        {v : OverMap u A D} {w : OverMap u B E} (h : HEq v w) : HEq v.suspend w.suspend := by
      subst E B
      cases eq_of_heq h
      rfl
    exact step (tail_eq D n) (tail_eq A n) ih

lemma readRename {D' E' : Sectioned X} {A' B' : Sectioned Y}
    (i : A = A') (j : B = B') (k : D = D') (l : E = E')
    {s : OverMap u A D} {s' : OverMap u A' D'} {t : Change u E B} {t' : Change u E' B'}
    (hs : HEq s s') (ht : HEq t t') (f : Maps D E) :
    renameMap i j (s.read t f) = s'.read t' (renameMap k l f) := by
  subst A' B' D' E'
  cases eq_of_heq hs
  cases eq_of_heq ht
  rfl

variable (O : Operations.{u}) (L : Cancellation O)
lemma readDrop (s : OverMap u A D) (t : Change u E B)
    (x : ab O D.suspend E.suspend) :
    L.drop A B ∅ (s.suspend.additive t.suspend O x) =
      s.additive t O (L.drop D E ∅ x) := by
  change Stable D.suspend E.suspend ∅ at x
  induction x using Quot.ind with
  | _ z =>
    obtain ⟨n,f⟩ := z
    refine (L.formula A B ∅ n
      ((s.suspend.iterate n).read (t.suspend.iterate n) f)).trans ?_
    rw [readRename _ _ (tail_eq D n) (tail_eq E n) (overTail s n) (changeTail t n)]
    exact congrArg (s.additive t O) (L.formula D E ∅ n f).symm

lemma readAlign (s : OverMap u A D) (t : Change u E B) (a b c d : ℕ)
    (e : Step a b c d) (x : ab O (stage D a) (stage E b)) :
    (s.iterate c).suspend.additive (t.iterate d) O (align O L D E a b c d e x) =
      align O L A B a b c d e ((s.iterate a).additive (t.iterate b) O x) := by
  unfold align
  split_ifs
  · rename_i h
    have h' : b = d := by unfold Step at e; omega
    subst a d
    rfl
  · have ha : a = c := by unfold Step at e; omega
    have hd : d = b + 1 := by unfold Step at e; omega
    subst a d
    letI := O.group (stage D c) (stage E b) ∅
    letI := O.group (stage A c) (stage B b) ∅
    letI := O.group (stage D c).suspend (stage E b).suspend ∅
    letI := O.group (stage A c).suspend (stage B b).suspend ∅
    apply (L.drop (stage A c) (stage B b) ∅).injective
    exact (readDrop O L (s.iterate c) (t.iterate b) ((L.drop _ _ ∅).symm x)).trans
      ((congrArg ((s.iterate c).additive (t.iterate b) O)
        ((L.drop _ _ ∅).apply_symm_apply x)).trans ((L.drop _ _ ∅).apply_symm_apply _).symm)

open FibreStableCone
lemma lift_stages {A B : Sectioned pt.{u}} (v : Maps A B) (k a : ℕ) :
    renameMap (DiskModel.stages A k a) (DiskModel.stages B k a)
      (O.liftMap (O.liftMap v k) a) = O.liftMap v (k+a) := by
  induction a with
  | zero =>
    rw [O.start]
    rfl
  | succ a ih =>
    refine Eq.trans ?_ (step_eq O v (k+a)).symm
    rw [step_eq]
    exact (rename_up (DiskModel.stages A k a) (DiskModel.stages B k a) _).trans (congrArg up ih)

lemma shift_prepost {A B C D A' B' C' D' : Sectioned pt.{u}}
    (ha : A = A') (hb : B = B') (hc : C = C') (hd : D = D')
    (P : Precomposition O) (v : Maps A B) (w : Maps C D) (x : ab O B C) :
    DiskCoordinates.reindex O ha hd (post O A w (SectionDegree.pull O P C v x)) =
      post O A' (renameMap hc hd w)
        (SectionDegree.pull O P C' (renameMap ha hb v) (DiskCoordinates.reindex O hb hc x)) := by
  subst A' B' C' D'
  rfl

def move (P : Precomposition O) {D E S T : Sectioned pt.{u}} (v : Maps D E) (w : Maps S T)
    (l k a b : ℕ) (x : ab O (stage (stage E l) a) (stage (stage S k) b)) :
    ab O (stage (stage D l) a) (stage (stage T k) b) :=
  post O _ (O.liftMap (O.liftMap w k) b)
    (SectionDegree.pull O P _ (O.liftMap (O.liftMap v l) a) x)

lemma move_eq (P : Precomposition O) {D E S T : Sectioned pt.{u}} (v : Maps D E) (w : Maps S T)
    (l k a b : ℕ) (x : ab O (stage (stage E l) a) (stage (stage S k) b)) :
    DiskCoordinates.reindex O (DiskModel.stages D l a) (DiskModel.stages T k b)
      (move O P v w l k a b x) =
      post O _ (O.liftMap w (k+b)) (P.pre _ (O.liftMap v (l+a))
        (DiskCoordinates.reindex O (DiskModel.stages E l a) (DiskModel.stages S k b) x)) := by
  unfold move
  rw [shift_prepost O _ (DiskModel.stages E l a) (DiskModel.stages S k b) _ P,
    lift_stages,lift_stages]
  rfl

end Points

namespace FlatRow
open DiskCoordinates Latitude
variable {X : TopCat.{u}} [CWStructure X] {D E J : Sectioned X}
    {O : Operations.{u}} {P : Precomposition O} {L : Cancellation O}

lemma aligned_rep (s : Comparisons O P L D J) (r v : ℤ) (hr : r+1=v)
    (e : Step (-r).toNat r.toNat (-v).toNat v.toNat)
    (x : localGroup O D E 0 r) (y : localGroup O D E 1 v)
    (h : indexBack O 0 r 1 v (by decide) hr y =
      SectionDegree.pull O P (stage E (r+1).toNat)
        (face (s 0 r) (s (0+1) (r+1)))
        (align O L _ _ _ _ _ _ (indices r) x)) :
    ∃ (m : ℕ)
      (f : Maps (stage (stage (localObj D (stepIncl 0)) (-v).toNat).suspend m)
        (stage (stage E v.toNat) m))
      (g : Maps (stage (stage (localObj D (stepIncl 1)) (-v).toNat) m)
        (stage (stage E v.toNat) m)),
      align O L _ _ _ _ _ _ e x = value O m f ∧ y = value O m g ∧
      (∀ w u z, g.map (atWord _ m w (atWord _ (-v).toNat u (piece D (stepIncl 1) z))) =
        (stage (stage E v.toNat) m).sec (D.proj z.val)) ∧
      ∀ w u t z, g.map (atWord _ m w (atWord _ (-v).toNat u (edge D (stepIncl 1) (t,z)))) =
        f.map (atWord _ m w ((stage (localObj D (stepIncl 0)) (-v).toNat).latitude
          (unitInterval.symm t,atWord _ _ u (piece D (stepIncl 0) z)))) := by
  subst v
  have rep {A B : Sectioned X} (z : ab O A B) : ∃ m f, z = value (D := A) (E := B) O m f := by
    change Stable A B ∅ at z
    induction z using Quot.ind with
    | _ z => exact ⟨z.1,z.2,rfl⟩
  obtain ⟨m,f,hf⟩ := rep (align O L _ _ _ _ _ _ e x)
  let a := face (s 0 r) (s (0+1) (r+1))
  obtain ⟨g,hg,eg⟩ := P.formula (stage E (r+1).toNat) a m f
  refine ⟨m,f,g,hf,?_,?_,?_⟩
  · exact h.trans ((congrArg (SectionDegree.pull O P _ a) hf).trans hg)
  · intro w u z
    unfold a at eg
    erw [eg,liftWord,face_piece (s 0 r) (s (0+1) (r+1)) u z]
    exact (congrArg f.map (FibreSectionModel.Layer.word_axis _ _ _ _)).trans (f.based _)
  · intro w u t z
    unfold a at eg
    erw [eg,liftWord,face_edge (s 0 r) (s (0+1) (r+1)) u t z]
end FlatRow

namespace Points
open Latitude DiskCoordinates FlatRow
variable {X U V : TopCat.{u}} [CWStructure X] {p : C(U,X)} {q : C(V,X)} {k l n : ℕ}
    {O : Operations.{u}} {P : Precomposition O} {L : Cancellation O}
    {b : ℤ} {C : Charts.{u}} {i : CellAt X n}
    {T : SectionTower O P L p q k l unitParam} (W : ProductData T b)

structure Route (A : DiskAction C O P L p q k l b n i) (y : disk.{u} n) where
  v : Square (atPoint p (point n i)) (atPoint p (chart n i y))
  w : Square (atPoint q (chart n i y)) (atPoint q (point n i))
  hv : Along p (tracePath A.K y).symm v
  hw : Along q (tracePath A.K y) w
  ev : ∀ t z, A.a.map (radius _ (t,putFibre p (.const _ (point n i)) y z)) =
    radius _ (t,putFibre p (chart n i) y (v.total z))
  ew : ∀ t z, A.d.map (radius _ (t,putFibre q (chart n i) y z)) =
    radius _ (t,putFibre q (.const _ (point n i)) y (w.total z))

def route (A : DiskAction C O P L p q k l b n i) (y : disk.{u} n) : Route A y :=
  Classical.choice (by
    obtain ⟨v,hv,ev⟩ := alongLift A.ha y
    obtain ⟨w,hw,ew⟩ := alongLift A.hd y
    exact ⟨v,w,hv,hw,ev,ew⟩)

variable (A : DiskAction C O P L p q k l b n i)

lemma src_read (z : (DiskCoordinates.flat p (point n i) n l).total) :
    A.reduction.src z = ((withUnit (coneTriv p (point n i) n)).iterate l).read z := by
  obtain ⟨w,z,rfl⟩ := word_surj (tensor (fibreCone (fixed p (point n i) n)) unitParam) l z
  rw [readWord]
  have rep : ∃ a, z = pair _ unitParam (.inl PUnit.unit,a) := by
    induction z using Quot.ind with
    | _ z =>
      rcases z with y|⟨(_|_),a⟩
      · exact ⟨(fibreCone _).sec y,(Quot.sound (.sec _ _)).symm⟩
      · exact ⟨a,rfl⟩
      · exact ⟨(fibreCone _).sec ((fibreCone _).proj a),
          (Quot.sound (.base a)).trans (Quot.sound (.sec _ _)).symm⟩
  obtain ⟨a,rfl⟩ := rep
  rw [A.reduction.src_pair,reader_unique]
  rfl

lemma source_eq (y : disk.{u} n) (R : Route A y)
    (z : (DiskCoordinates.flat p (point n i) n l).total)
    (hz : (DiskCoordinates.flat p (point n i) n l).proj z = y) :
    (chartSource n i p l).down (A.insert.map z) =
      (sourceAt p (chart n i y) l).val
        ((O.liftMap (ptMap R.v.map) l).map (A.reduction.src z)) := by
  obtain ⟨w,z,rfl⟩ := word_surj (tensor (fibreCone (fixed p (point n i) n)) unitParam) l z
  have rep : ∃ a, z = pair _ unitParam (.inl PUnit.unit,a) := by
    induction z using Quot.ind with
    | _ z =>
      rcases z with y|⟨(_|_),a⟩
      · exact ⟨(fibreCone _).sec y,(Quot.sound (.sec _ _)).symm⟩
      · exact ⟨a,rfl⟩
      · exact ⟨(fibreCone _).sec ((fibreCone _).proj a),
          (Quot.sound (.base a)).trans (Quot.sound (.sec _ _)).symm⟩
  obtain ⟨a,rfl⟩ := rep
  have ha : (fibreCone (fixed p (point n i) n)).proj a = y :=
    (word_proj (D := tensor (fibreCone (fixed p (point n i) n)) unitParam) l w
      (pair _ unitParam (.inl PUnit.unit,a))).symm.trans hz
  rw [A.insert_eq,A.reduction.src_pair,reader_unique,liftWord]
  unfold chartSource sourceChange sourceAt source
  rw [point_word,over_word]
  have eq := read_lift A.ha y R.v R.ev a ha
  rw [read_fixed] at eq
  have d := congrArg (fibreChange p (chart n i y)).down eq
  have e : coneDown p (chart n i) (A.a.map a) =
      (fibreChange p (chart n i y)).down
        ((ptMap R.v.map).map ((coneTriv p (point n i) n).read a)) :=
    ((fibreChange p _).down_up _).symm.trans d
  exact congrArg (fun a => atWord (tensor (fibreCone p) unitParam) l w
    (pair _ unitParam (.inl PUnit.unit,a))) e

def trg (q : C(V,X)) (x : X) (k e m : ℕ) :=
  ((((fibreChange q x).iterate k).iterate e).iterate m)

def chartTrg (q : C(V,X)) (n : ℕ) (i : CellAt X n) (k e m : ℕ) :=
  ((((coneChange q (chart n i)).iterate k).iterate e).iterate m)

lemma target_eq (y : disk.{u} n) (R : Route A y) (e m : ℕ)
    (z : (stage (stage (bare (cp q (chart n i)) k) e) m).total)
    (hz : (stage (stage (bare (cp q (chart n i)) k) e) m).proj z = y)
    (a : (stage (stage (stage (F q (chart n i y)) k) e) m).total)
    (ha : (chartTrg q n i k e m).down z = (trg q (chart n i y) k e m).down a) :
    (outputTriv q (point n i) n k e m).read
      ((O.liftMap (O.liftMap (O.liftMap A.d k) e) m).map z) =
    (O.liftMap (O.liftMap (O.liftMap (ptMap R.w.map) k) e) m).map a := by
  obtain ⟨u,z,rfl⟩ := word_surj _ m z
  obtain ⟨v,z,rfl⟩ := word_surj _ e z
  obtain ⟨w,z,rfl⟩ := word_surj (fibreCone (cp q (chart n i))) k z
  erw [word_proj m, word_proj e, word_proj k] at hz
  let z' := fibreRead q (chart n i) y z hz
  have eq : a = atWord _ m u (atWord _ e v (atWord (F q (chart n i y)) k w z')) := by
    apply (trg q (chart n i y) k e m).inject (Subsingleton.elim _ _)
    rw [← ha]
    unfold chartTrg trg
    simp only [point_word]
    have hh : (coneChange q (chart n i)).down z = (fibreChange q (chart n i y)).down z' :=
      by symm; exact (fibreChange q _).down_up _
    rw [hh]
  rw [eq]
  unfold outputTriv
  simp only [liftWord,readWord]
  have h := read_lift A.hd y R.w R.ew z hz
  rw [read_fixed] at h
  rw [h]
  rfl

def address (z : (domain p (point n i) n l).total) :=
  (localChart n (source p l unitParam) i).val ((W.relativeSource n i).map (A.rel.map z))

lemma restrict_eval (d e m : ℕ)
    (f : Maps (stage (stage (localObj (source p l unitParam) (stepIncl n)) d) m)
      (stage (stage (bare q k) e) m))
    (z : (domain p (point n i) n l).total) (u : Word m) (v : Word d)
    (y : disk.{u} n) (hy : (domain p (point n i) n l).proj z = y) (R : Route A y)
    (a : (stage (stage (stage (F q (chart n i y)) k) e) m).total)
    (ha : f.map (atWord _ m u (atWord _ d v (address W A z))) =
        (trg q (chart n i y) k e m).down a) :
    (outputTriv q (point n i) n k e m).read ((restrictRep W A d e m f).map
      (atWord _ m u (atWord _ d v z))) =
    (O.liftMap (O.liftMap (O.liftMap (ptMap R.w.map) k) e) m).map a := by
  let B := ((localChart n (source p l unitParam) i).iterate d).iterate m
  let Q := chartTrg q n i k e m
  let r := (W.relativeSource n i).map (A.rel.map z)
  change (outputTriv q (point n i) n k e m).read
    ((O.liftMap (O.liftMap (O.liftMap A.d k) e) m).map
      ((B.read Q f).map ((O.liftMap (O.liftMap (W.relativeSource n i) d) m).map
        ((O.liftMap (O.liftMap A.rel d) m).map (atWord _ m u (atWord _ d v z)))))) = _
  rw [liftWord,liftWord,liftWord,liftWord]
  apply target_eq A y R e m _ _ a
  · refine (B.read_down Q f _).trans ?_
    unfold B
    rw [over_word,over_word]
    exact ha
  · rw [MapRel.over,word_proj,word_proj,MapRel.over,MapRel.over,hy]

def diskBase (z : (DiskCoordinates.flat p (point n i) n l).total) :=
  (chartSource n i p l).down (A.insert.map z)

lemma address_piece (z : (DiskCoordinates.flat p (point n i) n l).total) :
    address W A ((includeBase _ (rim n)).map z) =
      piece (source p l unitParam) (stepIncl n) ⟨diskBase A z,by
        unfold diskBase
        rw [Change.proj]
        exact chartUpper _ _ _⟩ := by
  unfold address
  rw [A.rel_base,W.on_base]
  rfl

lemma address_edge (t : I) (z : part (DiskCoordinates.flat p (point n i) n l) (rim n)) :
    address W A (cylinder _ (rim n) (t,z)) =
      edge (source p l unitParam) (stepIncl n) (t,⟨diskBase A z.val,by
        unfold diskBase
        rw [Change.proj,MapRel.over]
        exact chartLower n i z.property⟩) := by
  unfold address
  rw [A.rel_edge,W.on_edge]
  rfl
end Points
namespace Points
open Latitude DiskCoordinates FlatRow FibreStableCone
variable {X U V : TopCat.{u}} [CWStructure X] {p : C(U,X)} {q : C(V,X)} {k l n : ℕ}
    {O : Operations.{u}} {P : Precomposition O} {L : Cancellation O}
    {b : ℤ} {C : Charts.{u}} {i : CellAt X n}
    {T : SectionTower O P L p q k l unitParam} (W : ProductData T b)
    {M : Coordinates (mapsAt O p q k l b)} (G : GeometricCoordinates T M)

abbrev dn (b : ℤ) := DiskCoordinates.neg 0 b
abbrev en (b : ℤ) := pos 0 b
abbrev d1 (b : ℤ) := DiskCoordinates.neg 1 b
abbrev e1 (b : ℤ) := pos 1 b

lemma dns (b : ℤ) : dn b = b.toNat := by unfold dn DiskCoordinates.neg; omega
lemma ens (b : ℤ) : en b = (-b).toNat := by unfold en pos; omega
lemma steps (b : ℤ) : Step (dn b) (en b) (d1 b) (e1 b) := by
  rw [dns,ens]
  exact stepOne b

def normalize (O : Operations.{u}) (A B : Sectioned pt.{u}) (l k : ℕ) (b : ℤ) :
    ab O (stage (stage A l) (dn b)) (stage (stage B k) (en b)) ≃+
      ab O (stage A (l+b.toNat)) (stage B (k+(-b).toNat)) :=
  DiskCoordinates.reindex O ((DiskModel.stages A l _).trans (by rw [dns]))
    ((DiskModel.stages B k _).trans (by rw [ens]))

lemma norm_align (O : Operations.{u}) (L : Cancellation O) (A B : Sectioned pt.{u})
    (l k : ℕ) (b : ℤ) (x : ab O (stage (stage A l) (dn b)) (stage (stage B k) (en b))) :
    alignInput O L A B l k b (align O L _ _ _ _ _ _ (steps b) x) =
      normalize O A B l k b x := by
  have aux (a e : ℕ) (ha : a = b.toNat) (he : e = (-b).toNat)
      (hs : Step a e (d1 b) (e1 b))
      (x : ab O (stage (stage A l) a) (stage (stage B k) e)) :
      alignInput O L A B l k b (align O L _ _ _ _ _ _ hs x) =
        DiskCoordinates.reindex O ((DiskModel.stages A l a).trans (by rw [ha]))
          ((DiskModel.stages B k e).trans (by rw [he])) x := by
    subst a e
    exact congrArg (DiskCoordinates.reindex O (DiskModel.stages A l _) (DiskModel.stages B k _))
      ((align O L _ _ _ _ _ _ (stepOne b)).symm_apply_apply x)
  exact aux _ _ (dns b) (ens b) _ x

lemma norm_move (O : Operations.{u}) (P : Precomposition O) {A B S T : Sectioned pt.{u}}
    (v : Maps A B) (w : Maps S T) (l k : ℕ) (b : ℤ)
    (x : ab O (stage (stage B l) (dn b)) (stage (stage S k) (en b))) :
    normalize O A T l k b (move O P v w l k (dn b) (en b) x) =
      post O _ (O.liftMap w (k+(-b).toNat)) (P.pre _ (O.liftMap v (l+b.toNat))
        (normalize O B S l k b x)) := by
  have aux (a e : ℕ) (ha : a = b.toNat) (he : e = (-b).toNat)
      (x : ab O (stage (stage B l) a) (stage (stage S k) e)) :
      DiskCoordinates.reindex O ((DiskModel.stages A l a).trans (by rw [ha]))
        ((DiskModel.stages T k e).trans (by rw [he])) (move O P v w l k a e x) =
      post O _ (O.liftMap w (k+(-b).toNat)) (P.pre _ (O.liftMap v (l+b.toNat))
        (DiskCoordinates.reindex O ((DiskModel.stages B l a).trans (by rw [ha]))
          ((DiskModel.stages S k e).trans (by rw [he])) x)) := by
    subst a e
    exact move_eq O P v w l k _ _ x
  exact aux _ _ (dns b) (ens b) x

def fibreVal (x : X) (hx : x ∈ upper X 0) (a : coIndex T.C b 0) :=
  ((onVertex p x hx l).iterate (dn b)).additive
    (((fibreChange q x).iterate k).iterate (en b)) O (rawVal W 0 a)

def obs (x : X) (hx : x ∈ upper X 0) (a : coIndex T.C b 0) :=
  M.frame x (M.atSite x (normalize O (F p x) (F q x) l k b (fibreVal G.data x hx a)))

def carry (A : DiskAction C O P L p q k l b n i) (y : disk.{u} n) (R : Route A y)
    (x : ab O (stage (stage (F p (chart n i y)) l) (dn b))
      (stage (stage (F q (chart n i y)) k) (en b))) :=
  move O P (ptMap R.v.map) (ptMap R.w.map) l k (dn b) (en b) x

lemma carry_frame (tr : mapTransport O P p q k l b M)
    (A : DiskAction G.charts O P L p q k l b n i) (y : disk.{u} n) (R : Route A y)
    (hy : chart n i y ∈ upper X 0) (a : coIndex T.C b 0) :
    M.frame (point n i) (M.atSite (point n i)
      (normalize O (F p (point n i)) (F q (point n i)) l k b
        (carry A y R (fibreVal G.data _ hy a)))) = obs G _ hy a := by
  unfold carry
  rw [norm_move]
  exact frameAlong M tr (tracePath A.K y) R.v R.w R.hv R.hw _

def fibreRep (x : X) (hx : x ∈ upper X 0) (l k d e m : ℕ)
    (f : Maps (stage (stage (localObj (source p l unitParam) (stepIncl 0)) d) m)
        (stage (stage (bare q k) e) m)) :=
  (((onVertex p x hx l).iterate d).iterate m).read (trg q x k e m) f

def movedRep (A : DiskAction C O P L p q k l b n i) (y : disk.{u} n) (R : Route A y)
    (hy : chart n i y ∈ upper X 0) (m : ℕ)
    (f : Maps (stage (stage (localObj (source p l unitParam) (stepIncl 0)) (dn b)) m)
        (stage (stage (bare q k) (en b)) m)) :=
  comp (O.liftMap (O.liftMap (O.liftMap (ptMap R.w.map) k) (en b)) m)
    (comp (fibreRep _ hy l k (dn b) (en b) m f)
      (O.liftMap (O.liftMap (O.liftMap (ptMap R.v.map) l) (dn b)) m))

lemma moved_cls (A : DiskAction C O P L p q k l b n i) (y : disk.{u} n) (R : Route A y)
    (hy : chart n i y ∈ upper X 0) (m : ℕ)
    (f : Maps (stage (stage (localObj (source p l unitParam) (stepIncl 0)) (dn b)) m)
        (stage (stage (bare q k) (en b)) m)) (a : coIndex T.C b 0)
    (hf : rawVal W 0 a = value O m f) :
    carry A y R (fibreVal W _ hy a) = value O m (movedRep A y R hy m f) := by
  have eq : fibreVal W _ hy a = value O m (fibreRep _ hy l k (dn b) (en b) m f) := by
    unfold fibreVal
    rw [hf]
    rfl
  rw [eq]
  unfold carry move value
  rw [FibreSectionModel.Layer.preCls,post_cls]
  rfl

abbrev zeroPoint : disk.{u} 0 := ULift.up (LocalSpec.centre 0)
abbrev vertexMem (i : CellAt X 0) : point 0 i ∈ upper X 0 := chartUpper 0 i zeroPoint

lemma vertex_adj {i : CellAt X 0} (A : DiskAction C O P L p q k l b 0 i)
    (R : Route A zeroPoint) (m : ℕ)
    (f : Maps (stage (stage (localObj (source p l unitParam) (stepIncl 0)) (dn b)) m)
        (stage (stage (bare q k) (en b)) m)) (a : coIndex T.C b 0)
    (hf : rawVal W 0 a = value O m f) :
    A.trivialize (W.product 0 a i) =
      A.reduction.adj (carry A zeroPoint R (fibreVal W _ (vertexMem i) a)) := by
  rw [moved_cls W A _ R _ m f a hf, restrictRep_cls W A m f a hf]
  symm
  apply adj_class
  intro u v z
  induction z using Quot.ind with
  | _ z =>
    rcases z with z|⟨t,z⟩
    · have hy : (DiskCoordinates.flat p (point 0 i) 0 l).proj z = zeroPoint :=
        Subsingleton.elim _ _
      let r := (O.liftMap (ptMap R.v.map) l).map (A.reduction.src z)
      let F := fibreRep _ (vertexMem i) l k (dn b) (en b) m f
      let B := onVertex p (point 0 i) (vertexMem i) l
      let t' := atWord _ m u (atWord (stage (FibreEvaluationSpec.atPt (space (atPoint p (point 0 i)))) l)
          (dn b) v r)
      refine Eq.trans (restrict_eval W A _ _ m f ((includeBase _ (rim 0)).map z)
        u v zeroPoint hy R (F.map t') ?_) ?_
      · refine Eq.trans ?_ ((((B.iterate (dn b)).iterate m).read_down
          (trg q (point 0 i) k (en b) m) f t')).symm
        unfold t'
        rw [over_word,over_word,address_piece]
        have hh : (diskBase A z) = (sourceAt p (point 0 i) l).val r := source_eq A _ R z hy
        exact congrArg (fun z => f.map (atWord _ m u (atWord _ (dn b) v
          (piece _ (stepIncl 0) z)))) (Subtype.ext hh)
      · change _ = (O.liftMap (O.liftMap (O.liftMap (ptMap R.w.map) k) (en b)) m).map
          (F.map ((O.liftMap (O.liftMap (O.liftMap (ptMap R.v.map) l) (dn b)) m).map
            (atWord _ m u (atWord _ (dn b) v
              (A.reduction.collapse ((includeBase _ (rim 0)).map z))))))
        rw [A.reduction.piece,liftWord,liftWord]
        rfl
    · have e := (DiskModel.rim_iff 0 _).mp z.property
      rw [Subsingleton.elim ((DiskCoordinates.flat p (point 0 i) 0 l).proj z.val).down.val 0,norm_zero] at e
      exact (zero_ne_one e).elim

lemma normalized_zero {i : CellAt X 0} (A : DiskAction C O P L p q k l b 0 i)
    (x : ab O (suspended (F p (point 0 i)) l 0 b)
      (stage (stage (F q (point 0 i)) k) (pos 0 b))) :
    cancel O L _ _ _ (DiskCoordinates.reindex O A.reduction.hD A.reduction.hE x) =
      normalize O (F p (point 0 i)) (F q (point 0 i)) l k b x := by
  have aux (m : ℕ) (hm : m = 0)
      (h : suspended (F p (point 0 i)) l 0 b = stage (stage (F p (point 0 i)) (l+b.toNat)) m)
      (j : stage (stage (F q (point 0 i)) k) (pos 0 b) =
        stage (stage (F q (point 0 i)) (k+(-b).toNat)) m) :
      cancel O L _ _ _ (DiskCoordinates.reindex O h j x) =
        normalize O (F p (point 0 i)) (F q (point 0 i)) l k b x := by
    subst m
    rfl
  exact aux _ (by unfold pos; omega) _ _

theorem vertex_obs (tr : mapTransport O P p q k l b M) (a : coIndex T.C b 0) (i : CellAt X 0) :
    G.a 0 a i = obs G _ (vertexMem i) a := by
  let A := G.diskAction 0 i
  let R := route A zeroPoint
  have rep {D E : Sectioned X} (z : ab O D E) : ∃ m f, z = value (D := D) (E := E) O m f := by
    change Stable D E ∅ at z
    induction z using Quot.ind with
    | _ z => exact ⟨z.1,z.2,rfl⟩
  obtain ⟨m,f,hf⟩ := rep (rawVal G.data 0 a)
  rw [G.eval]
  unfold DiskAction.shift
  simp only [AddEquiv.trans_apply]
  rw [vertex_adj G.data (G.diskAction 0 i) R m f a hf,AddEquiv.symm_apply_apply]
  rw [normalized_zero (G.diskAction 0 i)]
  exact carry_frame G tr A zeroPoint R (vertexMem i) a

abbrev edgeIn (p : C(U,X)) (l : ℕ) (b : ℤ) :=
  (stage (localObj (source p l unitParam) (stepIncl 0)) (d1 b)).suspend
abbrev edgeOut (q : C(V,X)) (k : ℕ) (b : ℤ) := stage (bare q k) (e1 b)

def edgeRep (x : X) (hx : x ∈ upper X 0) (l k : ℕ) (b : ℤ) (m : ℕ)
    (f : Maps (stage (edgeIn p l b) m) (stage (edgeOut q k b) m)) :=
  (((onVertex p x hx l).iterate (d1 b)).suspend.iterate m).read
    (trg q x k (e1 b) m) f

def trackRep (A : DiskAction C O P L p q k l b n i) (y : disk.{u} n) (R : Route A y)
    (hy : chart n i y ∈ upper X 0) (m : ℕ)
    (f : Maps (stage (edgeIn p l b) m) (stage (edgeOut q k b) m)) :=
  comp (O.liftMap (O.liftMap (O.liftMap (ptMap R.w.map) k) (e1 b)) m)
    (comp (edgeRep _ hy l k b m f)
      (O.liftMap (FibreSectionModel.Layer.up O
        (O.liftMap (O.liftMap (ptMap R.v.map) l) (d1 b))) m))

abbrev aligned (a : coIndex T.C b 0) :=
  align O L _ _ _ _ _ _ (steps b) (rawVal W 0 a)

lemma track_cls (A : DiskAction C O P L p q k l b n i) (y : disk.{u} n) (R : Route A y)
    (hy : chart n i y ∈ upper X 0) (m : ℕ)
    (f : Maps (stage (edgeIn p l b) m) (stage (edgeOut q k b) m))
    (a : coIndex T.C b 0) (hf : aligned W a = value O m f) :
    align O L _ _ _ _ _ _ (steps b) (carry A y R (fibreVal W _ hy a)) =
      value O m (trackRep A y R hy m f) := by
  have hx : align O L _ _ _ _ _ _ (steps b) (fibreVal W _ hy a) =
      value O m (edgeRep _ hy l k b m f) := by
    unfold fibreVal
    rw [← readAlign O L]
    exact congrArg (((onVertex p _ hy l).iterate (d1 b)).suspend.additive
      (((fibreChange q _).iterate k).iterate (e1 b)) O) hf
  unfold carry move
  rw [post_align,FibreSectionModel.Layer.naturalAlign,hx]
  unfold value
  rw [FibreSectionModel.Layer.preCls,post_cls]
  rfl

lemma track_frame (tr : mapTransport O P p q k l b M)
    (A : DiskAction G.charts O P L p q k l b n i) (y : disk.{u} n) (R : Route A y)
    (hy : chart n i y ∈ upper X 0) (m : ℕ)
    (f : Maps (stage (edgeIn p l b) m) (stage (edgeOut q k b) m))
    (a : coIndex T.C b 0) (hf : aligned G.data a = value O m f) :
    M.frame (point n i) (M.atSite (point n i)
      (alignInput O L (F p (point n i)) (F q (point n i)) l k b
        (value O m (trackRep A y R hy m f)))) = obs G _ hy a := by
  rw [← track_cls G.data A y R hy m f a hf,norm_align]
  exact carry_frame G tr A y R hy a

variable {j : CellAt X 1} (A : DiskAction C O P L p q k l b 1 j)

abbrev wallMem (j : CellAt X 1) (y : rim.{u} 1) : chart 1 j y.val ∈ upper X 0 :=
  chartLower 1 j y.property

abbrev edgeSource (p : C(U,X)) (l : ℕ) (b : ℤ) :=
  stage (localObj (source p l unitParam) (stepIncl 1)) (d1 b)

lemma base_zero (m : ℕ)
    (g : Maps (stage (edgeSource p l b) m) (stage (edgeOut q k b) m))
    (hg : ∀ w u z, g.map (atWord _ m w (atWord _ (d1 b) u
      (piece (source p l unitParam) (stepIncl 1) z))) =
        (stage (edgeOut q k b) m).sec ((source p l unitParam).proj z.val))
    (w : Word m) (v : Word (d1 b)) (z : (DiskCoordinates.flat p (point 1 j) 1 l).total) :
    (outputTriv q (point 1 j) 1 k (e1 b) m).read
      ((restrictRep W A (d1 b) (e1 b) m g).map
        (atWord _ m w (atWord _ (d1 b) v ((includeBase _ (rim 1)).map z)))) =
        (stage (outputStage (F q (point 1 j)) k b) m).sec PUnit.unit := by
  let y := (DiskCoordinates.flat p (point 1 j) 1 l).proj z
  let R := route A y
  refine Eq.trans (restrict_eval W A _ _ m g ((includeBase _ (rim 1)).map z)
    w v y rfl R ((stage (outputStage (F q (chart 1 j y)) k b) m).sec PUnit.unit) ?_)
    (MapRel.based _ _)
  erw [address_piece,hg,Change.sec]
  exact congrArg (stage (edgeOut q k b) m).sec
    (((chartSource 1 j p l).proj (A.insert.map z)).trans (congrArg (chart 1 j) (A.insert.over z)))

def trackAt (m : ℕ)
    (f : Maps (stage (edgeIn p l b) m) (stage (edgeOut q k b) m)) (y : rim.{u} 1) :=
  trackRep A y.val (route A y.val) (wallMem j y) m f

lemma edge_track (m : ℕ)
    (f : Maps (stage (edgeIn p l b) m) (stage (edgeOut q k b) m))
    (g : Maps (stage (edgeSource p l b) m) (stage (edgeOut q k b) m))
    (hg : ∀ w u t z, g.map (atWord _ m w (atWord _ (d1 b) u
      (edge (source p l unitParam) (stepIncl 1) (t,z)))) =
        f.map (atWord _ m w ((stage (localObj (source p l unitParam) (stepIncl 0)) (d1 b)).latitude
          (unitInterval.symm t,atWord _ _ u (piece _ (stepIncl 0) z)))))
    (w : Word m) (v : Word (d1 b)) (t : I)
    (z : part (DiskCoordinates.flat p (point 1 j) 1 l) (rim 1)) :
    (outputTriv q (point 1 j) 1 k (e1 b) m).read
      ((restrictRep W A (d1 b) (e1 b) m g).map
        (atWord _ m w (atWord _ (d1 b) v (cylinder _ (rim 1) (t,z))))) =
      (trackAt A m f ⟨_,z.property⟩).map
        (atWord _ m w ((stage (stage (F p (point 1 j)) l) (d1 b)).latitude
          (unitInterval.symm t,atWord _ (d1 b) v (A.reduction.src z.val)))) := by
  let y : rim.{u} 1 := ⟨_,z.property⟩
  let R := route A y.val
  let B := onVertex p _ (wallMem j y) l
  let r := (O.liftMap (ptMap R.v.map) l).map (A.reduction.src z.val)
  let F' := edgeRep _ (wallMem j y) l k b m f
  let a := atWord _ m w ((stage (stage (F p (chart 1 j y.val)) l) (d1 b)).latitude
    (unitInterval.symm t,atWord _ (d1 b) v r))
  refine Eq.trans (restrict_eval W A _ _ m g (cylinder _ (rim 1) (t,z))
    w v y.val rfl R (F'.map a) ?_) ?_
  · refine Eq.trans ?_ (((((B.iterate (d1 b)).suspend.iterate m)).read_down
      (trg q _ k (e1 b) m) f a)).symm
    unfold a
    erw [address_edge,hg,over_word]
    change _ = f.map (atWord _ m w ((stage (localObj (source p l unitParam) (stepIncl 0)) (d1 b)).latitude
      (unitInterval.symm t,(B.iterate (d1 b)).val (atWord _ (d1 b) v r))))
    rw [over_word]
    have he : diskBase A z.val = (sourceAt p (chart 1 j y.val) l).val r := source_eq A _ R z.val rfl
    exact congrArg (fun z => f.map (atWord _ m w ((stage (localObj (source p l unitParam)
      (stepIncl 0)) (d1 b)).latitude (unitInterval.symm t,atWord _ _ v
        (piece _ (stepIncl 0) z))))) (Subtype.ext he)
  · change _ = (O.liftMap (O.liftMap (O.liftMap (ptMap R.w.map) k) (e1 b)) m).map
      (F'.map ((O.liftMap (FibreSectionModel.Layer.up O
        (O.liftMap (O.liftMap (ptMap R.v.map) l) (d1 b))) m).map
        (atWord _ m w (FibreSectionModel.Layer.lat _ (unitInterval.symm t)
          (atWord _ (d1 b) v (A.reduction.src z.val))))))
    rw [liftWord,FibreSectionModel.Layer.upLat,liftWord]
    rfl

open P202Specs.CellularDegrees P202Specs.SpheresDisks
def endPt (r : IntervalParametrization) (t : Fin 2) : rim.{u} 1 :=
  ⟨(r.endpoint.{u} t).val,(DiskModel.rim_iff 1 (r.endpoint.{u} t).val).mpr (r.endpoint.{u} t).property⟩

lemma endpoints_ne (r : IntervalParametrization) : endPt.{u} r 0 ≠ endPt r 1 := by
  intro h
  have eq := r.boundaryHomeomorph.{u}.injective
    (show r.endpoint 0 = r.endpoint 1 from Subtype.ext (congrArg (fun z : rim.{u} 1 => z.val) h))
  have e := congrArg (fun z => z.val.weights 0) eq
  change ((Convexity.StdSimplex.single (0 : Fin 1) : StandardSimplex 0).weights.mapDomain
    (0 : Fin 2).succAbove) 0 = ((Convexity.StdSimplex.single (0 : Fin 1) :
      StandardSimplex 0).weights.mapDomain (1 : Fin 2).succAbove) 0 at e
  simp [Convexity.StdSimplex.single] at e

lemma ordered_ends (C : Charts.{u}) (r : IntervalParametrization) :
    (time C (endPt r 0).val = 0 ∧ time C (endPt r 1).val = 1) ∨
    (time C (endPt r 1).val = 0 ∧ time C (endPt r 0).val = 1) := by
  have ne : time C (endPt r 0).val ≠ time C (endPt r 1).val :=
    fun h => endpoints_ne r (Subtype.ext (time_injective C h))
  rcases (time_rim C _).mp (endPt r 0).property with a|a <;>
    rcases (time_rim C _).mp (endPt r 1).property with b|b
  · exact (ne (a.trans b.symm)).elim
  · exact .inl ⟨a,b⟩
  · exact .inr ⟨b,a⟩
  · exact (ne (a.trans b.symm)).elim

lemma obs_endpoint (tr : mapTransport O P p q k l b M) (j : CellAt X 1)
    (r : IntervalParametrization) (t : Fin 2) (a : coIndex T.C b 0) :
    obs G _ (wallMem j (endPt r t)) a = G.a 0 a (endpoint r j t) := by
  rw [vertex_obs G tr]
  have eq (x y : X) (hx : x ∈ upper X 0) (hy : y ∈ upper X 0) (h : x = y) :
      obs G x hx a = obs G y hy a := by subst y; rfl
  exact eq _ _ _ _ (endpoint_point r j t).symm

theorem edge_obs (tr : mapTransport O P p q k l b M) (a : coIndex T.C b 0)
    (j : CellAt X 1) (s t : rim.{u} 1) (hs : time G.charts s.val = 0)
    (ht : time G.charts t.val = 1) :
    G.a 1 (coFirst T.C b 0 a) j = ((-1 : ℤ)^d1 b) •
      (obs G _ (wallMem j s) a - obs G _ (wallMem j t) a) := by
  let A := G.diskAction 1 j
  let W := G.data
  obtain ⟨m,f,g,hf,hg,h0,h1⟩ := aligned_rep W.comparisons ((0:ℤ)-b) (1-b) (by omega)
    (steps b) (rawVal W 0 a) (rawVal W 1 (coFirst T.C b 0 a)) (raw_face W a)
  let J := trackAt A m f
  have pick (y : rim.{u} 1) :
      (if time G.charts y.val = 0 then J s else J t) = J y := by
    split
    · rename_i h
      exact congrArg J (Subtype.ext (time_injective G.charts (hs.trans h.symm)))
    · rename_i h
      exact congrArg J (Subtype.ext (time_injective G.charts
        (ht.trans (((time_rim _ _).mp y.property).resolve_left h).symm)))
  have side (w v u) (z : part (DiskCoordinates.flat p (point 1 j) 1 l) (rim 1)) :=
    edge_track W A m f g h1 w v u z
  have ev := evaluate_collars G j (coFirst T.C b 0 a) m (J s) (J t)
    (restrictRep W A (d1 b) (e1 b) m g)
    (restrictRep_cls W A m g _ hg) (base_zero W A m g h0) (by
      intro w v u z
      rw [pick ⟨_,z.property⟩]
      exact side w v u z)
  refine ev.trans ?_
  exact congrArg (((-1 : ℤ)^d1 b) • ·) (congrArg₂ (· - ·)
    (track_frame G tr A s.val (route A _) (wallMem j s) m f a hf)
    (track_frame G tr A t.val (route A _) (wallMem j t) m f a hf))

theorem signed_tracks (tr : mapTransport O P p q k l b M) (r : IntervalParametrization) :
    ∃ ε : ℤˣ, ∀ (a : coIndex T.C b 0) (j : CellAt X 1),
      G.a 1 (coFirst T.C b 0 a) j =
        (ε : ℤ) • (G.a 0 a (endpoint r j 0) - G.a 0 a (endpoint r j 1)) := by
  rcases ordered_ends G.charts r with ⟨hs,ht⟩ | ⟨hs,ht⟩
  · refine ⟨(-1 : ℤˣ)^d1 b,fun a j => ?_⟩
    rw [edge_obs G tr a j (endPt r 0) (endPt r 1) hs ht,obs_endpoint G tr,obs_endpoint G tr,
      Units.val_pow_eq_pow_val]
    rfl
  · refine ⟨-((-1 : ℤˣ)^d1 b),fun a j => ?_⟩
    rw [edge_obs G tr a j (endPt r 1) (endPt r 0) hs ht,obs_endpoint G tr,obs_endpoint G tr,
      Units.val_neg,Units.val_pow_eq_pow_val,neg_smul,← smul_neg,neg_sub]
    rfl

end Points
end Interval

theorem prove_intervalFace : intervalFace.{u} := by
  intro O P L X U V _ _ p q k l _ _ _ _ ω B hB b T M tr G
  obtain ⟨r⟩ := P202.Homology.CellularDegrees.intervalParametrization_nonempty
  obtain ⟨v,hv⟩ := Interval.Points.signed_tracks G tr r
  exact Interval.of_tracks ω B hB G r v hv
end IndexGeometry.TOP08.CellPages.SectionIncidence
