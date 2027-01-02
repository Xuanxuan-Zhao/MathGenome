import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.KernelModelRead
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.LiftRealization
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SmoothPD
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace IndexGeometry.TOP08.KernelModelRead
open KernelModelReadSpec P202.Cellular P202Specs.Topology DeckSpec SimpleMaps DualCells SmoothPDSpec
open KTheoryFoundations.EquivariantPrismChainsSpec
open P202Specs.SingularChains (face chainFunctor ordinaryFunctor)
open JointTopology.CellComparison JointTopology.CellQuotients
open CategoryTheory HomologicalComplex SimpleMaps.Transport SimpleMaps.GeometryRows
open scoped Classical MonoidAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 700000

variable {X : Type} [TopologicalSpace X] [CWStructure X] {R : Subcomplex X} {x : X}
  {C : Chains (Pi1 X x)} (P : Model R x C) {n : ℕ}

private theorem twice {G : Type} [Group G] {k : ℕ}
    (a : (Fin k → ℤ[G]) →ₗ[ℤ[G]] (Fin k → ℤ[G]))
    (h : ∀ j, ∃ ε : ℤˣ, a (Pi.single j 1) = (ε : ℤ) • Pi.single j 1)
    (z : Fin k → ℤ[G]) : a (a z) = z := by
  have e : z = ∑ j, z j • (Pi.single j 1 : Fin k → ℤ[G]) := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  conv_lhs => rw [e]
  rw [map_sum,map_sum]
  refine Eq.trans (Finset.sum_congr rfl ?_) e.symm
  intro j _
  obtain ⟨u,hu⟩ := h j
  rw [map_smul,map_smul,hu,map_zsmul,hu]
  rcases Int.units_eq_one_or u with rfl|rfl <;> simp

private theorem linearize {G : Type} [Group G] {k : ℕ}
    (a : (Fin k → ℤ[G]) →+ (Fin k → ℤ[G]))
    (h : ∀ (g : G) z, a (MonoidAlgebra.single g (1 : ℤ) • z) =
      MonoidAlgebra.single g (1 : ℤ) • a z) :
    ∃ L : (Fin k → ℤ[G]) →ₗ[ℤ[G]] (Fin k → ℤ[G]), ∀ z, L z = a z := by
  refine ⟨{a with map_smul' := ?_},fun _ => rfl⟩
  intro r z
  change a (r • z) = r • a z
  induction r using MonoidAlgebra.induction_on with
  | of g => exact h g z
  | add r s hr hs => rw [add_smul,map_add,hr,hs,add_smul]
  | smul n r hr => rw [smul_assoc,map_zsmul,hr,smul_assoc]

private abbrev rel (p : ℕ) := letI := P.cw; LocalSpec.Singular.π (TopCat.of (IdSpace x)) P.frame.B.carrier p

private abbrev Read := letI := P.cw; ∀ n : ℕ, (Sing P.frame.B).X n →ₗ[ℤ] C.V n

variable (r : Read P) (hr : ∀ n z, r n (rel P n z) = P.read n z)

-- Equivariance upgrades the composite on enumerated cellular coordinates to a group-ring linear map.
private lemma cellMap (he : letI := P.cw; ∀ n g z, r n ((leftS P.frame.action g).f n z) =
    LocalSpec.unitG x g • r n z) (n : ℕ) :
    letI := P.cw
    ∃ L : C.V n →ₗ[ℤ[Pi1 X x]] C.V n, ∀ z,
      L (coord P.enum n z) = r n (P.frame.cmp.e.hom.f n z) := by
  let := P.cw
  let a := (r n).toAddMonoidHom.comp
    ((P.frame.cmp.e.hom.f n).hom.toAddMonoidHom.comp (coord P.enum n).symm.toAddMonoidHom)
  have ha z : a (coord P.enum n z) = r n (P.frame.cmp.e.hom.f n z) := by
    change r n (P.frame.cmp.e.hom.f n ((coord P.enum n).symm (coord P.enum n z))) = _
    rw [AddEquiv.symm_apply_apply]
  suffices ∀ g z, a (LocalSpec.unitG x g • z) = LocalSpec.unitG x g • a z by
    obtain ⟨L,hL⟩ := linearize a this
    exact ⟨L,fun z => (hL _).trans (ha z)⟩
  intro g z
  obtain ⟨v,rfl⟩ := (coord P.enum n).surjective z
  have e : coord P.enum n (leftC P.frame.action g n v) =
      LocalSpec.unitG x g • coord P.enum n v := by
    change readRows _ (P.frame.coord n _) = _
    rw [P.frame.equivariant,map_smul]
    rfl
  rw [← e,ha,ha,← he]
  exact congrArg (r n) (congrArg (fun f => f v) (P.frame.cmp.forward g n))


private theorem homEq {A : ChainComplex (ModuleCat.{0} ℤ) ℕ} {f : A ⟶ A}
    (h : Homotopy f (𝟙 A)) (p : ℕ) (z : A.X (p+1)) :
    z - f.f (p+1) z = A.d (p+1+1) (p+1) (-h.hom (p+1) (p+1+1) z) +
      -h.hom p (p+1) (A.d (p+1) p z) := by
  have e := h.comm (p+1)
  rw [dNext_nat,prevD_eq _ (show (ComplexShape.down ℕ).Rel (p+1+1) (p+1) from rfl)] at e
  rw [e,map_neg]
  change z - (h.hom p (p+1) (A.d (p+1) p z) +
    A.d (p+1+1) (p+1) (h.hom (p+1) (p+1+1) z) + z) = _
  abel

private theorem homZero {A : ChainComplex (ModuleCat.{0} ℤ) ℕ} {f : A ⟶ A}
    (h : Homotopy f (𝟙 A)) (z : A.X 0) :
    z - f.f 0 z = A.d 1 0 (-h.hom 0 1 z) := by
  have e := h.comm 0
  rw [dNext_eq_zero _ _ (by simp),zero_add,
    prevD_eq _ (show (ComplexShape.down ℕ).Rel 1 0 from rfl)] at e
  rw [e,map_neg]
  change z - (A.d 1 0 (h.hom 0 1 z) + z) = _
  abel

private abbrev EquivRead : Prop := letI := P.cw
  ∀ n g z, r n ((leftS P.frame.action g).f n z) = LocalSpec.unitG x g • r n z

private abbrev CommRead : Prop := letI := P.cw
  ∀ (n : ℕ) z, C.d n (r (n+1) z) = r n ((Sing P.frame.B).d (n+1) n z)

private abbrev Via (a : Map C C) : Prop := letI := P.cw
  ∀ (n : ℕ) z, a.app n (coord P.enum n z) = r n (P.frame.cmp.e.hom.f n z)

private abbrev gen (n : ℕ) (s : S (IdSpace x) n) : letI := P.cw; (Sing P.frame.B).X n := rel P n (Finsupp.single s 1)

-- The comparison homotopy runs from forward after inverse to the identity. Negate it before applying the normalized read.
include hr in
private lemma tracks (a : Map C C) (ha : Via P r a) (ha₂ : ∀ i z, a.app i (a.app i z) = z)
    (he : EquivRead P r) (hd : CommRead P r)
    (hz : ∀ p s, inside (DeckSpec.projection (ContinuousMap.id X) x ⁻¹' R.carrier) s →
      gen P p s = 0)
    (hg : letI := P.cw
          ∀ p (g : Pi1 X x) s t, (∀ y, DualCells.eval t y = DeckSpec.move g (DualCells.eval s y)) →
            gen P p t = (leftS P.frame.action g).f p (gen P p s))
    (hb : letI := P.cw
          ∀ p s, (Sing P.frame.B).d (p+1) p (gen P (p+1) s) =
            ∑ i : Fin (p+2), (-1 : ℤ)^i.val • gen P p (face i s)) :
    letI := P.cw
    ReadHomotopy (C := C) R x (MonoidHom.id _)
      (fun p s => a.app p (P.read p (Finsupp.single s 1))) (inverseRead P.enum) := by
  let := P.cw
  let H := P.frame.cmp.e.homotopyInvHomId
  let E := P.frame.cmp.e.inv ≫ P.frame.cmp.e.hom
  have eq (p : ℕ) s :
      a.app p (P.read p (Finsupp.single s 1)) - inverseRead P.enum p s =
        a.app p (r p (gen P p s - E.f p (gen P p s))) := by
    rw [map_sub,map_sub]
    congr 1
    · exact congrArg (a.app p) (hr p _).symm
    · change coord P.enum p (P.frame.cmp.e.inv.f p (gen P p s)) =
        a.app p (r p (P.frame.cmp.e.hom.f p (P.frame.cmp.e.inv.f p (gen P p s))))
      rw [← ha,ha₂]
  refine ⟨fun p s => a.app (p+1) (r (p+1) (-H.hom p (p+1) (gen P p s))),?_,?_,?_,?_⟩
  all_goals dsimp only
  · intro p s h
    rw [hz p s h,map_zero,neg_zero,map_zero,map_zero]
  · intro p g s t h
    have e : H.hom p (p+1) ((leftS P.frame.action g).f p (gen P p s)) =
        (leftS P.frame.action g).f (p+1) (H.hom p (p+1) (gen P p s)) :=
      congrArg (fun j => j (gen P p s)) (P.frame.cmp.singular g p (p+1))
    rw [hg p g s t h,e,← map_neg ((leftS P.frame.action g).f (p+1)).hom,he,map_smul]
    rfl
  · intro s
    rw [eq,homZero H,← hd,← a.comm]
    rfl
  · intro p s
    rw [eq,homEq H,map_add,map_add,← hd,← a.comm,hb]
    simp only [map_sum, map_zsmul,Finset.sum_neg_distrib,smul_neg,map_neg]
    rfl

private theorem comparison (he : EquivRead P r) (hd : CommRead P r) :
    ∃ a : Map C C, Via P r a := by
  let := P.cw
  choose L hL using cellMap P r he
  let l : ∀ i, C.V i →ₗ[ℤ[Pi1 X x]] C.V i
    | .ofNat p => L p
    | .negSucc _ => 0
  refine ⟨⟨l,?_⟩,hL⟩
  rintro (p|p) z
  · obtain ⟨v,rfl⟩ := (coord P.enum (p+1)).surjective z
    change C.d p (L (p+1) _) = L p (C.d p _)
    rw [hL,hd,coordBoundary,hL]
    apply congrArg (r p)
    have e := congrArg (fun j => j v) (P.frame.cmp.e.hom.comm (p+1) p)
    change _ = P.frame.cmp.e.hom.f p ((CCell P.frame.B).d (p+1) p v) at e
    simp only [JointTopology.CellChains.complex,ChainComplex.of_d] at e
    exact e
  · funext j
    have := P.enum.negative (Int.negSucc p) (by omega)
    have := j.isLt
    omega

open FlagComparison SmoothBoundaryOrientation
open P202Specs.RelativeSingularChains P202Specs.CellularChains
open P202Specs.RelativeFundamentalClass.Triple

section Layers
variable {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    {T : Set Y} {W : Set Z}

private lemma qmap (f : subPair T ⟶ subPair W) (z : ZChain Y n) :
    ((relativeFunctor (ordinaryFunctor ℤ ℤ)).map f).f (n : ℤ) (quotient T n z) =
    quotient W n (pushL f.map.hom n z) := by
  refine (congrArg (fun m => (m.f (n : ℤ)).hom (raw Y n z))
    (projection_map (ordinaryFunctor ℤ ℤ) f)).trans ?_
  change (π W).f (n : ℤ) (((ordinaryFunctor ℤ ℤ).map (TopCat.ofHom f.map.hom)).f
    (n : ℤ) (raw Y n z)) = _
  rw [raw_map]
  rfl

private lemma qtotal (T : Set Y) (z : ZChain Y n) :
    (ordinaryDegreeIso ℤ ℤ (subPair T) n).hom (quotient T n z) = (FlagCap.projK T).f n z := by
  have e := P202.RelativeSingularChains.ordinary_degree ℤ ℤ (subPair T) n
  rw [← Iso.inv_comp_eq,← Category.assoc] at e
  exact congrArg (fun f => f.hom z) e

variable [CWStructure Y] {A : Subcomplex Y}
private abbrev low (A : Subcomplex Y) (n : ℕ) :=
  (Subtype.val : stage A (n+1) → Y) ⁻¹' stage A n

-- Lift the filtered forward image to an ordinary chain on the stage. Its layer cycle represents exactly the input class.
private lemma filteredRep {f : CCell A ⟶ Sing A} (hf : Filtered f)
    (v : (CCell A).X n) :
    ∃ z : ZChain (stage A (n+1)) n, ∃ hz : relCycle (low A n) z,
      cls (low A n) z hz = v ∧
      f.f n v = (FlagCap.projK A.carrier).f n (includeChain _ n z) := by
  obtain ⟨t,ht,c,hc,hv⟩ := hf n
  let B := (Subtype.val : stage A (n+1) → Y) ⁻¹' A.carrier
  obtain ⟨z,hz⟩ := quotient_surj B (n := n) (t v)
  let g : subPair B ⟶ subPair (low A n) :=
    tripleProjection (show (stagePair A (n+1)).subspace ⊆ (layer A n).subspace from fun _ h => Or.inl h)
  have e : (K (low A n)).iCycles (n : ℤ) (c v) = quotient (low A n) n z := by
    refine (congrArg (fun u => u v) hc.symm).trans ?_
    change ((relativeFunctor (ordinaryFunctor ℤ ℤ)).map g).f (n : ℤ) (t v) = _
    rw [← hz,qmap]
    change quotient (low A n) n (((P202Specs.SingularChains.chainMap ℤ ℤ (𝟙 (TopCat.of (stage A (n+1))))).f n).hom z)
      = _
    rw [P202.SingularChains.chainMap_id]; rfl
  have cycle : relCycle (low A n) z := by
    clear hz ht hc hv g t hf f
    cases n with
    | zero => trivial
    | succ n =>
      change supported _ (integralD _ n z)
      rw [← quotient_zero,← quotient_boundary,← e]
      exact congrArg (fun u => u (c v)) ((K (low A (n+1))).iCycles_d ((n+1 : ℕ) : ℤ) n)
  refine ⟨z,cycle,?_,?_⟩
  · have ec : cyc _ z cycle = c v := by
      apply (ModuleCat.mono_iff_injective ((K (low A n)).iCycles (n : ℤ))).mp inferInstance
      exact (cyc_eq _ _ _).trans e.symm
    unfold cls
    rw [ec]
    exact congrArg (fun u => u v) hv
  · rw [ht]
    let j : subPair B ⟶ subPair A.carrier := toUnion A (n+1)
    change (ordinaryDegreeIso ℤ ℤ (subPair A.carrier) n).hom
      (((relativeFunctor (ordinaryFunctor ℤ ℤ)).map j).f (n : ℤ) (t v)) = _
    rw [← hz,qmap,qtotal]
    rfl
end Layers

open private skeletal from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.CylinderTracks

private lemma lower (z : ZChain (IdSpace x) n)
    (hz : letI := P.cw; supported (stage P.frame.B n) z) : P.read n z = 0 := by
  let := P.cw
  rw [basis_expansion z,map_sum]
  refine Finset.sum_eq_zero fun s hs => ?_
  rw [map_zsmul,P.lower,smul_zero]
  intro u
  rcases hz s hs u with h|h
  · rw [P.frame.carrier] at h
    exact Or.inl h
  · exact Or.inr ((skeletal P.frame n _).mp h)

private lemma descend : ∃ r : Read P, ∀ n z, r n (rel P n z) = P.read n z := by
  let := P.cw
  have h (p : ℕ) : LinearMap.ker (rel P p) ≤ LinearMap.ker (P.read p) := by
    intro z hz
    apply lower
    exact fun s hs u => Or.inl (((FlagCap.proj_zero P.frame.B.carrier z).mp hz) s hs u)
  have sur (p : ℕ) : Function.Surjective (rel P p) := FlagCap.proj_surj _ _
  exact ⟨fun p => LinearMap.liftOfSurjective (sur p) ⟨P.read p,h p⟩,
    fun p _ => LinearMap.equivOfSurjective_apply _ (h p)⟩

include hr in
private lemma commutes : CommRead P r := by
  let := P.cw
  intro p z
  obtain ⟨y,rfl⟩ := FlagCap.proj_surj P.frame.B.carrier (p+1) z
  change C.d p (r (p+1) (rel P (p+1) y)) =
    r p ((FlagCap.relK P.frame.B.carrier).d (p+1) p ((FlagCap.projK _).f (p+1) y))
  rw [hr,P.comm,FlagCap.proj_boundary]
  exact (hr _ _).symm

private lemma relDiff (p : ℕ) (s : S (IdSpace x) (p+1)) :
    letI := P.cw
    (Sing P.frame.B).d (p+1) p (gen P (p+1) s) =
      ∑ i : Fin (p+2), (-1 : ℤ)^i.val • gen P p (face i s) := by
  let := P.cw
  refine (FlagCap.proj_boundary P.frame.B.carrier (Finsupp.single s 1)).trans ?_
  unfold integralD
  erw [P202.SingularChains.boundary_single,map_sum]
  simp only [map_zsmul]
  rfl

private lemma relAct (p : ℕ) (g : Pi1 X x) (z : ZChain (IdSpace x) p) :
    letI := P.cw
    (leftS P.frame.action g).f p (rel P p z) =
      rel P p (pushL (DeckChains.moving (ContinuousMap.id X) x g) p z) := by
  let := P.cw
  have e : (P.frame.action.act g).map = DeckChains.moving (ContinuousMap.id X) x g :=
    ContinuousMap.ext (P.frame.acts g)
  refine (congrArg (fun u => u.f p z) (projection_map (chainFunctor ℤ ℤ)
    (JointTopology.CellChains.onTotal P.frame.B P.frame.B
      (P.frame.action.act g) (P.frame.action.stable g)))).trans ?_
  change rel P p (pushL (P.frame.action.act g).map p z) = _
  rw [e]

include hr in
private lemma equivariant : EquivRead P r := by
  let := P.cw
  intro p g z
  obtain ⟨y,rfl⟩ := (show Function.Surjective (rel P p) from FlagCap.proj_surj _ _) z
  rw [relAct,hr,hr]
  exact SmoothCapTorsion.deck_read P g y

private lemma translate (p : ℕ) (g : Pi1 X x) (s t : S (IdSpace x) p)
    (ht : ∀ y, DualCells.eval t y = DeckSpec.move g (DualCells.eval s y)) :
    letI := P.cw
    gen P p t = (leftS P.frame.action g).f p (gen P p s) := by
  let := P.cw
  have e : SmoothCapTorsion.post (DeckChains.moving (ContinuousMap.id X) x g) s = t :=
    (P202Specs.SingularChains.simplexEquiv _ _).injective
      (ContinuousMap.ext fun y => (ht y).symm)
  unfold gen
  rw [relAct]
  exact congrArg (rel P p) ((SmoothCapTorsion.push_single _ _ _).trans
    (congrArg (fun u => Finsupp.single u (1 : ℤ)) e)).symm

-- Lower-stage errors vanish directly. Boundaries in the stage vanish by applying the next degree of the read first.
private lemma readClass :
    letI := P.cw
    ∀ (z y : ZChain (stage P.frame.B (n+1)) n) (m : ℤ),
      relZero (low P.frame.B n) (z - m • y) →
      P.read n (includeChain _ n z) = m • P.read n (includeChain _ n y) := by
  let := P.cw
  rintro z y m ⟨w,hw⟩
  let U := stage P.frame.B (n+1)
  have hs : supported (stage P.frame.B n)
      (includeChain U n (z - m • y - integralD U n w)) := by
    intro s h
    change s ∈ (Finsupp.mapDomain _ _).support at h
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support h)
    exact hw t ht
  have h := lower P _ hs
  erw [map_sub (includeChain U n),map_sub (includeChain U n),map_zsmul (includeChain U n),include_boundary,map_sub,map_sub,map_zsmul] at h
  have e : P.read n (integralD _ n (includeChain U (n+1) w)) = 0 := by
    erw [← P.comm,lower P _ (include_supported U w),map_zero]
  rwa [e,sub_zero,sub_eq_zero] at h

open SmoothPD.Skeletal (RH diskIso rim cls_map push_comp)

-- Both disk classes generate the same infinite cyclic group, so their change of generator is a unit.
private lemma diskSign (ω : DiskOrientation.{0} n) (z : ZChain (Disk n) n)
    (hz : diskGenerator n z) :
    ∃ u : ℤˣ, ω 1 = (u : ℤ) • (RH n).map (diskIso n).hom (cls (rim n) z hz.1) := by
  have h := (generator_zsmul _).mp ((generator_iff (rim n) z hz.1).mpr hz.2)
  let e := (RH n).mapIso (diskIso n)
  let v := cls (rim n) z hz.1
  obtain ⟨m,hm⟩ := h.surjective (e.inv (ω 1))
  change m • v = e.inv (ω 1) at hm
  obtain ⟨k,hk⟩ := ω.surjective (e.hom v)
  have he : m • e.hom v = ω 1 := by
    rw [← map_zsmul,hm]
    exact e.toLinearEquiv.apply_symm_apply _
  have hm' : m * k = 1 := by
    apply ω.injective
    rw [← smul_eq_mul, map_zsmul, hk, he]
  exact ⟨⟨m,k,hm',(mul_comm _ _).trans hm'⟩,he.symm⟩

include hr in
private lemma diagonal (a : Map C C) (ha : Via P r a) (p : ℕ) (j : Fin (C.r p)) :
    ∃ ε : ℤˣ, a.app p (Pi.single j 1) = (ε : ℤ) • Pi.single j 1 := by
  let := P.cw
  let F := P.frame
  let c := P.enum.index p j
  let i := F.idx p ⟨c,P.lifts p c⟩
  let v := (RH p).map (diskMap F.B p i) (P.ω p 1)
  have ev : coord P.enum p v = Pi.single j 1 :=
    (congrArg (readRows (b := x) (P.enum.index p)) (F.gen p c)).trans
      (readRows_single (b := x) (P.enum.index p) j)
  obtain ⟨z,hz,ez,hf⟩ := filteredRep F.cmp.filtered (n := p) v
  obtain ⟨y,hy,ey⟩ := P.degree p j
  obtain ⟨u,hu⟩ := diskSign (P.ω p) y hy
  let f : subPair (rim p) ⟶ subPair (low F.B p) := (diskIso p).hom ≫ diskMap F.B p i
  let w := pushL f.map.hom p y
  have hw : relCycle (low F.B p) w :=
    SmoothCapTorsion.Cell.push_cycle f.map.hom f.mapsTo hy.1
  have ew : includeChain (stage F.B (p+1)) p w = pushL (P.lifts p c).val p y := by
    have E : includeChain (stage F.B (p+1)) p w =
        pushL (characteristic (IdSpace x) p i.val) p y := push_comp f.map.hom (inc _) y
    unfold i at E
    rw [F.chart] at E
    exact E
  have hzw : relZero (low F.B p) (z - (u : ℤ) • w) := by
    rw [cls_multiple _ _ _ hz hw,ez]
    unfold w
    rw [← cls_map f y hy.1 hw]
    unfold v f
    rw [hu,map_zsmul,Functor.map_comp]
    rfl
  refine ⟨u,?_⟩
  rw [← ev,ha]
  refine (congrArg (r p) hf).trans ?_
  refine (hr p _).trans ((readClass P z w _ hzw).trans ?_)
  rw [ew,ev]
  exact congrArg ((u : ℤ) • ·) ey

/-- The model and the frame inverse differ up to relative equivariant homotopy
by an involutive change of orientation on the lifted cellular bases. -/
theorem normalization : Normalization := by
  intro X _ _ R x C P
  let := P.cw
  obtain ⟨r,hr⟩ := descend P
  have he := equivariant P r hr
  have hd := commutes P r hr
  obtain ⟨a,ha⟩ := comparison P r he hd
  have diag (i : ℤ) (j : Fin (C.r i)) :
      ∃ ε : ℤˣ, a.app i (Pi.single j 1) = (ε : ℤ) • Pi.single j 1 := by
    cases i with
    | ofNat n => exact diagonal P r hr a ha n j
    | negSucc n =>
      have := P.enum.negative (Int.negSucc n) (by omega)
      have := j.isLt
      omega
  have inv := fun i => twice (a.app i) (diag i)
  refine ⟨a,diag,inv,tracks P r hr a ha inv he hd ?_ (translate P) (relDiff P)⟩
  intro p s hs
  apply (FlagCap.proj_zero P.frame.B.carrier (Finsupp.single s 1)).mpr
  apply sup_single
  rw [P.frame.carrier]
  exact hs

end IndexGeometry.TOP08.KernelModelRead
