import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.RealPencil
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.RealClutch
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.RealLaurent
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.RealSpectrum
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.RealRotation
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.RealIndex
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.RealGeneration

noncomputable section
namespace IndexGeometry.TOP05.RealPencil
open RealSpec RealGluingSpec RealPencilSpec unitInterval
open scoped ComplexConjugate
universe u
variable {X : Type u} [TopologicalSpace X] {t : Action X}
  {E : RealBundle t} {n : ℕ} (a : Coeff E n)
set_option maxHeartbeats 600000

theorem classification : classificationType.{u} := RealClutch.classification

theorem approximation : approximationType.{u} := RealLaurent.approximation

/-- Interpolate between the polynomial and the coefficient row, correcting
the polynomial on the kernel of the first n rows throughout the path. -/
def linearize (r : I) (x : X) (w : Circle) : Module.End ℂ (Tuple E n x) :=
  let u := (r.val : ℂ)
  let p : Tuple E n x →ₗ[ℂ] E.F x := LinearMap.proj (Fin.last n)
  LinearMap.pi fun j => Fin.lastCases
    ((poly a x w).comp p + u • ∑ i : Fin (n+1),
      ((a i).m x).comp (LinearMap.proj i.rev - (u * (w : ℂ))^i.val • p))
    (fun i => LinearMap.proj i.castSucc - (u * (w : ℂ)) • LinearMap.proj i.succ) j

variable (r : I) (x : X) (w : Circle) (v : Tuple E n x)

lemma row (i : Fin n) : linearize a r x w v i.castSucc =
    v i.castSucc - ((r.val : ℂ) * (w : ℂ)) • v i.succ := by
  simp [linearize]

lemma bottom : linearize a r x w v (Fin.last n) =
    poly a x w (v (Fin.last n)) + (r.val : ℂ) •
      ∑ i : Fin (n+1), (a i).m x
        (v i.rev - ((r.val : ℂ) * (w : ℂ))^i.val • v (Fin.last n)) := by
  simp [linearize, LinearMap.sum_apply]

lemma evalPoly (b : E.F x) : poly a x w b =
    ∑ i : Fin (n+1), (w : ℂ)^i.val • (a i).m x b := by
  simp [poly, LinearMap.sum_apply]

lemma endpoint : linearize a 1 x w = pencil a x w := by
  apply LinearMap.ext
  intro b
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · rw [bottom, evalPoly]
    simp only [show (1 : I).val = 1 from rfl, Complex.ofReal_one, one_mul, one_smul,
      map_sub, map_smul, Finset.sum_sub_distrib]
    rw [add_comm, sub_add_cancel]
    simp only [pencil, LinearMap.pi_apply, Fin.lastCases_last, LinearMap.sum_apply,
      LinearMap.comp_apply, LinearMap.proj_apply]
    exact Fintype.sum_equiv Fin.revPerm _ _ (fun i => by simp)
  · simp [row, pencil]

lemma regular (h : Function.Bijective (poly a x w)) :
    Function.Bijective (linearize a r x w) := by
  suffices hi : Function.Injective (linearize a r x w) from
    ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩
  apply (injective_iff_map_eq_zero _).mpr
  intro b hb
  have first (i : Fin n) := congrFun hb i.castSucc
  simp only [row, Pi.zero_apply, sub_eq_zero] at first
  have aux (i : Fin (n+1)) :
      b i.rev = ((r.val : ℂ) * (w : ℂ))^i.val • b (Fin.last n) := by
    induction i using Fin.induction with
    | zero => simp
    | succ i ih =>
      rw [Fin.rev_succ, first, ← Fin.rev_castSucc, ih, Fin.val_succ, pow_succ', ← mul_smul]
      rfl
  have last := congrFun hb (Fin.last n)
  rw [bottom] at last
  simp only [aux, sub_self, map_zero, Finset.sum_const_zero, smul_zero, add_zero,
    Pi.zero_apply] at last
  have hz := h.1 (last.trans (map_zero _).symm)
  funext i
  simpa [hz] using aux i.rev

lemma realRow (j : Fin (n+1)) :
    linearize a r (t.act x) w⁻¹ (fun i => E.lift x (v i)) j =
    E.lift x (linearize a r x w v j) := by
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp only [bottom, evalPoly, map_sum, map_add, map_sub, map_smulₛₗ,
      map_mul, map_pow, Complex.conj_ofReal, Circle.coe_inv_eq_conj, ← Morph.real, RingHom.id_apply]
  · simp only [row, map_sub, map_smulₛₗ, map_mul, Complex.conj_ofReal,
      Circle.coe_inv_eq_conj]

theorem companion : companionType.{u} := by
  intro X _ _ _ t E n a ha
  refine ⟨linearize a, fun r x w => regular a r x w (ha x w), endpoint a,
    ?_, ?_, realRow a, ?_⟩
  · intros; simp [row]
  · intros; simp [bottom]
  intro i j v k
  let U : Set ((X × I) × Circle) := {p | p.1.1 ∈ E.U i ∩ E.U j}
  have hr : ContinuousOn (fun p : (X × I) × Circle => (p.1.2.val : ℂ)) U := by
    fun_prop
  have hw : ContinuousOn (fun p : (X × I) × Circle => (p.2 : ℂ)) U := by
    fun_prop
  have entry (l m : Fin (n+1)) : ContinuousOn (fun p : (X × I) × Circle =>
      E.get j p.1.1 ((a l).m p.1.1 (E.put i p.1.1 (v m)))) U :=
    ((a l).cont i j (v m)).comp (continuous_fst.comp continuous_fst).continuousOn
      (fun _ h => h)
  have change (l : Fin (n+1)) : ContinuousOn (fun p : (X × I) × Circle =>
      E.get j p.1.1 (E.put i p.1.1 (v l))) U :=
    (E.changeChart i j (v l)).comp (continuous_fst.comp continuous_fst).continuousOn
      (fun _ h => h)
  refine Fin.lastCases ?_ (fun l => ?_) k
  · simp only [bottom, evalPoly, map_sum, map_add, map_sub, map_smul]
    exact (continuousOn_finsetSum _ fun l _ => (hw.pow _).smul (entry l _)).add
      (hr.smul (continuousOn_finsetSum _ fun l _ =>
        (entry l _).sub (((hr.mul hw).pow _).smul (entry l _))))
  · simp only [row, map_sub, map_smul]
    exact (change _).sub ((hr.mul hw).smul (change _))

theorem spectral : spectralType.{u} := RealSpectrum.spectral

theorem square : squareType := RealRotation.square

theorem degrees : degreesType.{u} := RealIndex.degrees

lemma onGenerators {G : Type*} [AddCommGroup G] (f g : KR0 t →+ G)
    (h : ∀ E, f (ofBundle t E) = g (ofBundle t E)) (z : KR0 t) : f z = g z := by
  induction z using QuotientAddGroup.induction_on with
  | _ z =>
    induction z using FreeAbelianGroup.induction_on with
    | zero => simp
    | of E => exact h E
    | neg E ih => simp only [QuotientAddGroup.mk_neg, map_neg, ih]
    | add x y hx hy => simp only [QuotientAddGroup.mk_add, map_add, hx, hy]

/-- Real clutching on the conjugation sphere has coordinates in the basis
of the trivial line and the difference between the positive line and 1. -/
theorem inverse : inverseType.{u} := by
  intro X _ _ _ t
  obtain ⟨F,onto,hF⟩ := RealGeneration.generate companion t
  obtain ⟨R,hR,formula⟩ := RealIndex.coordinates t
  have basis (E : RealBundle t) :
      R (F (ofBundle t E,0)) = (ofBundle t E,0) ∧
      R (F (0,ofBundle t E)) = (0,ofBundle t E) := by
    obtain ⟨⟨D,hD⟩,⟨G,hG⟩,val⟩ := hF E
    obtain ⟨hd,hg⟩ := hR E D G hD hG
    rw [(val D G hD hG).1,(val D G hD hG).2,map_sub,hd,hg]
    simp
  have left : Function.LeftInverse R F := by
    rintro ⟨x,y⟩
    have hx : R (F (x,0)) = (x,0) :=
      onGenerators ((R.comp F).comp (AddMonoidHom.inl _ _)) (AddMonoidHom.inl _ _)
        (fun E => (basis E).1) x
    have hy : R (F (0,y)) = (0,y) :=
      onGenerators ((R.comp F).comp (AddMonoidHom.inr _ _)) (AddMonoidHom.inr _ _)
        (fun E => (basis E).2) y
    calc
      _ = R (F ((x,0) + (0,y))) := by simp
      _ = _ := by rw [map_add,map_add,hx,hy]; simp
  let e : KR0 (prod t) ≃+ KR0 t × KR0 t :=
    { R with
      invFun := F
      left_inv := by
        intro z
        obtain ⟨w,rfl⟩ := onto z
        exact congrArg F (left w)
      right_inv := left }
  exact ⟨e,hF,formula⟩

section Exterior
open RealGluing
open scoped TensorProduct OnePoint

def projection (t : Action X) : Map (prod t) t := ⟨ContinuousMap.fst, fun _ => rfl⟩

lemma clutchPull (E : RealBundle t) : Clutch (constLoop E) (pull E (projection t)) :=
  ⟨isoRefl (pull E (RealClutch.dproj t false)), isoRefl (pull E (RealClutch.dproj t true)),
    fun _ _ _ => rfl⟩

/-- Pullback from the sphere, allowing the base to lie in any universe. -/
def fromSphere (t : Action X) (L : RealBundle balancedSphere.action) : RealBundle (prod t) where
  F p := L.F p.2
  U i := Prod.snd ⁻¹' L.U i.2
  isOpen i := (L.isOpen i.2).preimage continuous_snd
  mem i := L.mem i.2
  put i p := L.put i.2 p.2
  get i p := L.get i.2 p.2
  left i p := L.left i.2 p.2
  right i p := L.right i.2 p.2
  changeChart i j v := (L.changeChart i.2 j.2 v).comp continuous_snd.continuousOn (fun _ h => h)
  lift p := L.lift p.2
  square p := L.square p.2
  continuous i j v := (L.continuous i.2 j.2 v).comp continuous_snd.continuousOn (fun _ h => h)

private def graph (t : Action X) : Map (prod t) (times t (prod t)) :=
  ⟨⟨fun p => (p.1,p),continuous_fst.prodMk continuous_id⟩,fun _ => rfl⟩

/-- The external tensor product, with fiber Eₓ ⊗ Lₛ at (x,s). -/
def exteriorBundle (E : RealBundle t) (L : RealBundle balancedSphere.action) :
    RealBundle (prod t) :=
  pull (Products.external E (fromSphere t L)) (graph t)

variable {F : RealBundle t} {L M : RealBundle balancedSphere.action}

private def fromSphereIso (t : Action X) (e : Iso L M) :
    Iso (fromSphere t L) (fromSphere t M) where
  e p := e.e p.2
  intertwine p := e.intertwine p.2
  continuous i j v := (e.continuous i.2 j.2 v).comp continuous_snd.continuousOn (fun _ h => h)
  inverse i j v := (e.inverse i.2 j.2 v).comp continuous_snd.continuousOn (fun _ h => h)

lemma exteriorIso (e : Iso E F) (l : Iso L M) :
    ofBundle _ (exteriorBundle E L) = ofBundle _ (exteriorBundle F M) :=
  of_iso (pullIso (isoOfBijective (Products.tensorMap (Ops.ofIso e)
    (Ops.ofIso (fromSphereIso t l))) (fun p =>
      (TensorProduct.congr (e.e p.1) (l.e p.2.2)).bijective)) (graph t))

private def exteriorRight (E : RealBundle t) :
    KR0 balancedSphere.action →+ KR0 (prod t) :=
  liftKR (fun L => ofBundle _ (exteriorBundle E L))
    (fun l => exteriorIso (isoRefl E) l)
    (fun L M => (of_iso (pullIso (Products.distR E (fromSphere t L) (fromSphere t M))
      (graph t))).trans ((of_iso (pullSum _ _ (graph t))).trans (of_sum _ _)))

private lemma exteriorRight_of (E : RealBundle t) (L : RealBundle balancedSphere.action) :
    exteriorRight E (ofBundle _ L) = ofBundle _ (exteriorBundle E L) :=
  FreeAbelianGroup.lift_apply_of (fun M => ofBundle _ (exteriorBundle E M)) L

/-- Exterior multiplication on the two Grothendieck groups. -/
def exterior (t : Action X) : KR0 t →+ KR0 balancedSphere.action →+ KR0 (prod t) := by
  refine liftKR exteriorRight ?_ ?_
  · intro E F e
    apply AddMonoidHom.ext
    apply onGenerators
    intro L
    rw [exteriorRight_of,exteriorRight_of]
    exact exteriorIso e (isoRefl L)
  · intro E F
    apply AddMonoidHom.ext
    apply onGenerators
    intro L
    rw [AddMonoidHom.add_apply,exteriorRight_of,exteriorRight_of,exteriorRight_of]
    exact (of_iso (pullIso (Products.distL E F (fromSphere t L)) (graph t))).trans
      ((of_iso (pullSum _ _ (graph t))).trans (of_sum _ _))

lemma exterior_of (E : RealBundle t) (L : RealBundle balancedSphere.action) :
    exterior t (ofBundle t E) (ofBundle _ L) = ofBundle _ (exteriorBundle E L) := by
  have h : exterior t (ofBundle t E) = exteriorRight E :=
    FreeAbelianGroup.lift_apply_of exteriorRight E
  rw [h,exteriorRight_of]

lemma exterior_box {Y : Type} [TopologicalSpace Y] {s : Action Y}
    {V : RealBundle s} (B : Box V L) :
    exterior s (ofBundle s V) (ofBundle _ L) = ofBundle _ B.bundle := by
  rw [exterior_of]
  exact of_iso (Products.box_iso B).choose

/-- A Real frame for L over one disk induces the tensor frame on E ⊠ L. -/
private def tensorFrame (E : RealBundle t) (L : RealBundle balancedSphere.action)
    (k : Bool) (j : S) (u : L.F j) (hj : BottSpec.disk k ⊆ L.U j)
    (hr : ∀ s, L.lift s (L.put j s u) = L.put j (balancedSphere.action.act s) u)
    (hb : ∀ s ∈ BottSpec.disk k, ∃ e : ℂ ≃ₗ[ℂ] L.F s, e 1 = L.put j s u) :
    Frame E (exteriorBundle E L) k := by
  refine isoOfBijective (E := pull E (RealClutch.dproj t k))
    (F := pull (exteriorBundle E L) (RealClutch.inc t k))
    ⟨fun p => (TensorProduct.mk ℂ (E.F p.1) (L.F p.2.val)).flip (L.put j p.2.val u),?_,?_⟩ ?_
  · intro p v
    exact congrArg (Products.pure _ _ (E.lift p.1 v)) (hr p.2.val).symm
  · intro i l v
    have cs : Continuous (fun p : X × BottSpec.disk k => (p.2.val : S)) :=
      continuous_subtype_val.comp continuous_snd
    exact Products.pure_cont (D := E.F l.1) (H := L.F l.2.val)
      ((E.changeChart i.1 l.1 v).comp continuous_fst.continuousOn (fun _ h => ⟨h.1,h.2.1⟩))
      ((L.changeChart j l.2.val u).comp cs.continuousOn
        (fun p h => ⟨hj p.2.property,h.2.2⟩))
  · intro p
    obtain ⟨e,he⟩ := hb p.2.val p.2.property
    change Function.Bijective (fun v : E.F p.1 => v ⊗ₜ[ℂ] L.put j p.2.val u)
    rw [← he]
    exact ((TensorProduct.rid ℂ (E.F p.1)).symm.trans
      (TensorProduct.congr (LinearEquiv.refl ℂ _) e)).bijective

lemma clutchOne (E : RealBundle t) :
    Clutch (constLoop E) (exteriorBundle E (one balancedSphere.action)) := by
  let frame := fun k => tensorFrame E (one _) k ∞ (1 : ℂ) (Set.subset_univ _)
    (fun _ => map_one (starRingEnd ℂ)) (fun _ _ => ⟨LinearEquiv.refl ℂ ℂ,rfl⟩)
  exact ⟨frame false,frame true,fun _ _ _ => rfl⟩

lemma clutchH (E : RealBundle t) : Clutch (zLoop E) (exteriorBundle E H) := by
  let j : Bool → S := fun k => if k then ∞ else ↑(0 : ℂ)
  have mem (k : Bool) : BottSpec.disk k ⊆ H.U (j k) := by
    cases k
    · exact FamilyLoops.Clutch.diskDomain false
    · exact FamilyLoops.Clutch.diskDomain true
  have hr (k : Bool) (s : S) : H.lift s (H.put (j k) s (1 : ℂ)) =
      H.put (j k) (balancedSphere.action.act s) (1 : ℂ) := by
    change conj (weight (j k) s * 1) = weight (j k) _ * 1
    rw [mul_one,mul_one,weight_conj]
  have hb (k : Bool) (s : S) (h : s ∈ BottSpec.disk k) :
      ∃ e : ℂ ≃ₗ[ℂ] H.F s, e 1 = H.put (j k) s (1 : ℂ) :=
    ⟨LinearEquiv.smulOfNeZero ℂ ℂ (weight (j k) s) (nonzero _ _ (mem k h)),rfl⟩
  let frame := fun k => tensorFrame E H k (j k) (1 : ℂ) (mem k) (hr k) (hb k)
  refine ⟨frame false,frame true,?_⟩
  intro x w v
  change v ⊗ₜ[ℂ] ((w : ℂ) * 1) = ((w : ℂ) • v) ⊗ₜ[ℂ] ((1 : ℂ) * 1)
  rw [TensorProduct.smul_tmul, mul_one (1 : ℂ)]
  rfl

lemma exterior_one (t : Action X) (x : KR0 t) :
    exterior t x (ofBundle _ (one _)) = pullKR (projection t) x := by
  refine onGenerators ((exterior t).flip (ofBundle _ (one _))) (pullKR (projection t)) ?_ x
  intro E
  rw [AddMonoidHom.flip_apply,exterior_of,pulls (projection t) E]
  exact RealGeneration.unique (clutchOne E) (clutchPull E)

lemma diagonal_one (L : RealBundle balancedSphere.action) :
    pullKR diag (exterior balancedSphere.action (ofBundle _ (one _)) (ofBundle _ L)) =
      ofBundle _ L := by
  erw [exterior_of,pulls diag _]
  symm
  apply of_iso
  refine isoOfBijective (E := L) (F := pull (exteriorBundle (one _) L) diag)
    ⟨fun s => (TensorProduct.lid ℂ (L.F s)).symm.toLinearMap,?_,?_⟩
    (fun s => (TensorProduct.lid ℂ (L.F s)).symm.bijective)
  · intro s v
    exact congrArg (fun c : ℂ => c ⊗ₜ[ℂ] L.lift s v) (map_one (starRingEnd ℂ)).symm
  · intro i j v
    exact Products.pure_cont (D := complexModel) (H := L.F j)
      (continuousOn_const (c := (1 : ℂ)))
      ((L.changeChart i j v).mono (fun _ h => ⟨h.1,h.2.2⟩))

/-- Internal multiplication uses both factors over the same sphere. -/
theorem internal_square :
    pullKR diag (exterior balancedSphere.action b.val b.val) = 0 := by
  let d : KR0 (prod balancedSphere.action) →+ KR0 balancedSphere.action := pullKR diag
  let h := ofBundle _ H
  let i := ofBundle balancedSphere.action (one _)
  let m := exterior balancedSphere.action
  have unit : d (m i (h - i)) = b.val := by
    rw [map_sub,map_sub]
    exact congrArg₂ (· - ·) (diagonal_one H) (diagonal_one (one _))
  have hh : d (m h h) = ofBundle _ (pull (Products.external H H) diag) :=
    (congrArg d (exterior_of H H)).trans (pulls diag _)
  have hi : d (m h i) = h :=
    (congrArg d ((exterior_one _ h).trans (pulls (projection _) H))).trans (pulls diag _)
  change d (m (h - i) (h - i)) = 0
  rw [map_sub m,AddMonoidHom.sub_apply,map_sub d,unit,map_sub,map_sub d,hh,hi]
  exact square.2 (Products.box H H)

/-- In the tensor product description, the inverse sends (x,y) to
the pullback of x plus the exterior product of y with the balanced class. -/
theorem product [T2Space X] [CompactSpace X] (t : Action X) :
    ∃ e : KR0 (prod t) ≃+ KR0 t × KR0 t,
      (∀ x y, e.symm (x,y) = pullKR (projection t) x + exterior t y b.val) ∧
      ∀ (E : RealBundle t) (f : Maps E) D, Loop f → Clutch f D →
        ∀ m n (a : Coeff E n), PathOf f (laurent m a) false →
        ∀ P, Inner a P → e (ofBundle _ D) = (ofBundle t E,ofBundle t P - m • ofBundle t E) := by
  obtain ⟨e,gens,formula⟩ := inverse t
  refine ⟨e,?_,formula⟩
  have values (E : RealBundle t) :=
    (gens E).2.2 _ _ (clutchPull E) (clutchH E)
  intro x y
  have hx : e.symm (x,0) = pullKR (projection t) x :=
    onGenerators (e.symm.toAddMonoidHom.comp (AddMonoidHom.inl _ _)) (pullKR (projection t))
      (fun E => (values E).1.trans (pulls (projection t) E).symm) x
  have hy : e.symm (0,y) = exterior t y b.val := by
    refine onGenerators (e.symm.toAddMonoidHom.comp (AddMonoidHom.inr _ _))
      ((exterior t).flip b.val) ?_ y
    intro E
    change e.symm (0,ofBundle t E) =
      exterior t (ofBundle t E) (ofBundle _ H - ofBundle _ (one _))
    rw [map_sub,exterior_one,exterior_of,pulls (projection t) E]
    exact (values E).2
  rw [← hx,← hy,← map_add]
  simp

end Exterior

end IndexGeometry.TOP05.RealPencil
