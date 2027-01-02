import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.EMHomologyRigidity
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.EMCellComparison
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Ordinary
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Batteries.Tactic.OpenPrivate

noncomputable section
open JointGeometry.Spectra.Specs
namespace IndexGeometry.TOP05.EMHomologyRigidity
open Cohomology (CW IsObject)
open Homology EMCellComparison OrthogonalSpec LinearizeSpec
open P202.Cellular Set Topology
open scoped OnePoint Classical
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open private total0 from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Enriched

/-! The complement of the basepoint in the linearization sphere is an open cell.
The map from the closed disk sends its boundary to infinity. -/
def chart (n : ℕ) : Total 0 n ≃ₜ OpenDisk n := by
  let f : V 0 →ₗᵢ[ℝ] V n := ⟨0,fun x => by rw [Subsingleton.elim x 0]; simp⟩
  let e : Total 0 n ≃ₜ V n :=
    { toFun := Total.vec
      invFun := fun v => ⟨f,v,fun x => by rw [Subsingleton.elim x 0,map_zero]; simp⟩
      left_inv := fun _ => total0 rfl
      right_inv := fun _ => rfl
      continuous_toFun := closed_coords.continuous.snd
      continuous_invFun := closed_coords.isEmbedding.continuous_iff.mpr
        (continuous_const.prodMk continuous_id) }
  exact e.trans Homeomorph.unitBall

def cap (n : ℕ) (z : Disk n) : S.{u} n :=
  ULift.up (if h : z.val ∈ OpenDisk n then OnePoint.some ((chart n).symm ⟨z.val,h⟩) else ∞)

lemma cap_in (n : ℕ) (v : Total 0 n) :
    cap.{u} n (interiorInclusion n (chart n v)) = ULift.up (OnePoint.some v) := by
  simp [cap,interiorInclusion,(chart n v).property]

lemma cap_cont (n : ℕ) : Continuous (cap.{u} n) := by
  let i := interiorInclusion n ∘ chart n
  have hi : IsOpenEmbedding i := by
    have h : IsOpenEmbedding (interiorInclusion n) := by
      exact IsOpenEmbedding.inclusion Metric.ball_subset_closedBall (Metric.isOpen_ball.preimage continuous_subtype_val)
    exact h.comp (chart n).isOpenEmbedding
  apply Homeomorph.ulift.isEmbedding.continuous_iff.mpr
  apply continuous_def.mpr
  intro B hB
  by_cases hb : ∞ ∈ B
  · apply isClosed_compl_iff.mp
    have eq : ((Homeomorph.ulift ∘ cap.{u} n) ⁻¹' B)ᶜ =
        i '' ((OnePoint.some ⁻¹' B)ᶜ) := by
      ext z
      constructor
      · intro hz
        change (cap.{u} n z).down ∉ B at hz
        unfold cap at hz
        split at hz
        · exact ⟨_,hz,Subtype.ext (congrArg (fun x : OpenDisk n => x.val) ((chart n).apply_symm_apply ⟨z.val,by assumption⟩))⟩
        · exact (hz hb).elim
      · rintro ⟨v,hv,rfl⟩
        change (cap.{u} n (interiorInclusion n (chart n v))).down ∉ B
        rw [cap_in]
        exact hv
    rw [eq]
    exact (((OnePoint.isOpen_iff_of_mem hb).mp hB).2.image hi.continuous).isClosed
  · have eq : (Homeomorph.ulift ∘ cap.{u} n) ⁻¹' B = i '' (OnePoint.some ⁻¹' B) := by
      ext z
      constructor
      · intro hz
        change (cap.{u} n z).down ∈ B at hz
        unfold cap at hz
        split at hz
        · exact ⟨_,hz,Subtype.ext (congrArg (fun x : OpenDisk n => x.val) ((chart n).apply_symm_apply ⟨z.val,by assumption⟩))⟩
        · exact (hb hz).elim
      · rintro ⟨v,hv,rfl⟩
        change (cap.{u} n (interiorInclusion n (chart n v))).down ∈ B
        rw [cap_in]
        exact hv
    rw [eq]
    exact hi.isOpenMap _ (hB.preimage OnePoint.continuous_coe)

def parametrization {n : ℕ} {Y : BasedSpace.{u}} (f : C(Disk n,Y)) :
    S.{u} n → Y := fun x => Option.elim x.down Y.point fun v => f (interiorInclusion n (chart n v))

lemma param_disk {n : ℕ} {Y : BasedSpace.{u}} (f : C(Disk n,Y))
    (h : ∀ z : Disk n, ¬ ‖z.val‖ < 1 → f z = Y.point) (z : Disk n) :
    parametrization (Y:=Y) f (cap n z) = f z := by
  unfold cap
  split
  · rename_i hz
    change f (interiorInclusion n (chart n ((chart n).symm ⟨z.val,hz⟩))) = _
    rw [Homeomorph.apply_symm_apply]
    rfl
  · exact (h z (by simpa [Metric.mem_ball] using ‹z.val ∉ OpenDisk n›)).symm

lemma param_cont {n : ℕ} {Y : BasedSpace.{u}} (f : C(Disk n,Y))
    (h : ∀ z : Disk n, ¬ ‖z.val‖ < 1 → f z = Y.point) :
    Continuous (parametrization (Y:=Y) f) := by
  let q := Sum.elim (fun _ : Unit => (S.{u} n).point) (cap.{u} n)
  have : CompactSpace (Disk n) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : T2Space (S.{u} n) := inferInstanceAs (T2Space (ULift.{u} (J 0 n)))
  have hq : IsQuotientMap q := by
    apply IsQuotientMap.of_surjective_continuous _ (continuous_const.sumElim (cap_cont n))
    rintro ⟨x⟩
    cases x using OnePoint.rec with
    | infty => exact ⟨Sum.inl (),rfl⟩
    | coe v => exact ⟨Sum.inr _,cap_in n v⟩
  apply hq.continuous_iff.mpr
  apply continuous_sum_dom.mpr
  refine ⟨continuous_const,?_⟩
  change Continuous (fun z => parametrization (Y:=Y) f (cap n z))
  rw [funext (param_disk f h)]
  exact f.continuous


open JointGeometry.SpaceCofibers.Specs
open private quotientCW subspaceCW from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_EM
open P202.Topology.CellularApproximation P202.GoodPairQuotient

/-- Identify the cofiber of the preceding skeleton by the weak topology.
The separate wedge point also handles an empty family of top cells. -/
lemma bouquet_model (X : BasedSpace.{u}) [CWStructure X]
    (p : ∃ i, X.point ∈ openCell X 0 i) (n : ℕ)
    (dim : ∀ k, Cell X k → k ≤ n)
    (L : BasedPair (Geometry.realize X p))
    (hl : (L.subcomplex : Set (Geometry.realize X p).toBasedSpace) = skeletonLT X n) :
    ∃ e : wedgeSpace (fun _ : Cell X n => S.{u} n) ≃ₜ quotient L,
      e (wedgeSpace (fun _ : Cell X n => S.{u} n)).point = (quotient L).point := by
  let Y := quotient L
  let q : BasedMap X Y := quotientMap L
  let F := fun _ : Cell X n => S.{u} n
  let W := wedgeSpace F
  have old (x : X) : q x = Y.point ↔ x ∈ skeletonLT X n := by
    rw [← hl]
    change quotientMap L x = quotientMap L X.point ↔ _
    rw [show quotientMap L x = quotientMap L X.point ↔ x = X.point ∨
        x ∈ L.subcomplex ∧ X.point ∈ L.subcomplex from quotient_eq_iff (pair L) _ _]
    exact ⟨by rintro (rfl|h); exact L.point_mem; exact h.1,fun h => .inr ⟨h,L.point_mem⟩⟩
  let f (c : Cell X n) : C(Disk n,Y) := q.hom.comp (characteristic X n c)
  have rim (c : Cell X n) (z : Disk n) (h : ¬ ‖z.val‖ < 1) : f c z = Y.point :=
    (old _).mpr (not_not.mp (mt (Geometry.disk_old c z).mp h))
  let g (c : Cell X n) := parametrization (Y:=Y) (f c)
  let a : PUnit ⊕ (Σ i, F i) → Y :=
    Sum.elim (fun _ => Y.point) (fun z => g z.1 z.2)
  let b : W → Y := Quot.lift a (by rintro _ _ ⟨c,rfl,rfl⟩; rfl)
  have bc : Continuous b := continuous_quot_lift _ (continuous_const.sumElim
    (continuous_sigma fun c => param_cont (Y:=Y) (f c) (rim c)))
  have eval (c : Cell X n) (z : Disk n) :
      b (wedgeInclusion F c (cap n z)) = q (characteristic X n c z) :=
    param_disk (Y:=Y) (f c) (rim c) z
  have rep (w : W) : w = W.point ∨ ∃ (c : Cell X n) (z : Disk n),
      characteristic X n c z ∉ skeletonLT X n ∧ w = wedgeInclusion F c (cap n z) := by
    induction w using Quot.ind with
    | mk w =>
      rcases w with _|⟨c,⟨v⟩⟩
      · exact .inl rfl
      cases v using OnePoint.rec with
      | infty => exact .inl (wedgeInclusion F c).point_eq
      | coe v =>
        refine .inr ⟨c,interiorInclusion n (chart n v),(Geometry.disk_old _ _).mpr ?_,?_⟩
        · simpa only [interiorInclusion,dist_zero_right,Metric.mem_ball] using (chart n v).property
        · rw [cap_in]; rfl
  have bp : b W.point = Y.point := rfl
  have inj : Function.Injective b := by
    intro x y he
    rcases rep x with rfl|⟨c,z,hz,rfl⟩ <;> rcases rep y with rfl|⟨d,t,ht,rfl⟩
    · rfl
    · rw [bp,eval] at he
      exact (ht ((old _).mp he.symm)).elim
    · rw [eval,bp] at he
      exact (hz ((old _).mp he)).elim
    · rw [eval,eval] at he
      rcases (quotient_eq_iff (pair L) _ _).mp he with h|h
      · obtain ⟨rfl,rfl⟩ := disk_fibre_unique c d z t h hz
        rfl
      · exact (hz ((Set.ext_iff.mp hl _).mp h.1)).elim
  have qt : IsQuotientMap b := by
    refine isQuotientMap_iff_isClosed.mpr ⟨?_,fun B => ⟨fun h => h.preimage bc,fun h => ?_⟩⟩
    · intro y
      obtain ⟨x,rfl⟩ := (quotientProjection_isQuotientMap (pair L)).surjective y
      change ∃ w, b w = q x
      have hx : x ∈ ⋃ k, ⋃ c, openCell X k c := by rw [CWStructure.cover]; trivial
      obtain ⟨k,c,z,rfl⟩ := mem_iUnion₂.mp hx
      rcases (dim k c).eq_or_lt with rfl|hk
      · simp only [interiorMap,Function.comp_apply]
        exact ⟨wedgeInclusion F c (cap k (interiorInclusion k z)),eval c (interiorInclusion k z)⟩
      · exact ⟨W.point,((old _).mpr (mem_iUnion₂.mpr ⟨k,hk,mem_iUnion.mpr
          ⟨c,mem_range_self z⟩⟩)).symm⟩
    · apply (quotientProjection_isQuotientMap (pair L)).isClosed_preimage.mp
      change IsClosed (q ⁻¹' B)
      apply (CWStructure.weak_topology _).mpr
      intro k c
      change IsClosed ((q ∘ characteristic X k c) ⁻¹' B)
      rcases (dim k c).eq_or_lt with rfl|hk
      · rw [← show b ∘ wedgeInclusion F c ∘ cap _ = q ∘ characteristic X _ c from funext (eval c)]
        exact h.preimage ((wedgeInclusion F c).hom.continuous.comp (cap_cont _))
      · have eq : q ∘ characteristic X k c = fun _ => Y.point := funext fun z =>
          (old _).mpr (P202.Topology.skeletonLT_mono (Nat.succ_le_of_lt hk)
            (closedCell_subset_skeletonLT k c (mem_range_self z)))
        rw [eq]
        by_cases h' : Y.point ∈ B <;> simp [Set.preimage,h']
  exact ⟨(isHomeomorph_iff_isQuotientMap_injective.mpr ⟨qt,inj⟩).homeomorph b,bp⟩

section
variable {U : Theory.{u}} {j : ℤ}
structure Operation (U : Theory.{u}) (j : ℤ) where
  app : ∀ X, U.H j X →+ U.H j X
  nat : ∀ {X Y : CW.{u}} (f : BasedMap X.val Y.val) (x : U.H j X),
    app Y (U.push j f x) = U.push j f (app X x)

def Kills (a : Operation U j) (X : CW.{u}) := ∀ x, a.app X x = 0

lemma Kills.descend {a : Operation U j} {X Y : CW.{u}} (h : Kills a X)
    (f : BasedMap X.val Y.val) (hf : Function.Surjective (U.push j (X:=X) (Y:=Y) f)) :
    Kills a Y := by
  intro y
  obtain ⟨x,rfl⟩ := hf y
  rw [a.nat,h x,map_zero]

lemma Kills.retract {a : Operation U j} {X Y : CW.{u}} (h : Kills a X)
    (f : BasedMap X.val Y.val) (g : BasedMap Y.val X.val)
    (he : f.comp g = BasedMap.id Y.val) : Kills a Y := by
  apply h.descend f
  intro y
  refine ⟨U.push j g y,?_⟩
  change ((U.push j f).comp (U.push j g)) y = y
  rw [← U.composition,he,U.identity]
  rfl

open scoped DirectSum in
lemma Kills.wedge {a : Operation U j} {X : CW.{u}} (h : Kills a X)
    (I : Type u) (w : IsObject (wedgeSpace fun _ : I => X.val)) :
    Kills a ⟨_,w⟩ := by
  let Y : CW := ⟨_,w⟩
  let l := inclusions U.toGradedFunctor j (fun _ : I => X) w
  have he : (a.app Y).comp l = 0 := by
    apply DirectSum.addHom_ext
    intro i x
    rw [AddMonoidHom.comp_apply]
    unfold l inclusions
    rw [DirectSum.toAddMonoid_of,a.nat,h x,map_zero]
    rfl
  intro y
  obtain ⟨z,rfl⟩ := (U.wedge j (fun _ : I => X) w).2 y
  exact DFunLike.congr_fun he z

lemma Kills.transport {a : Operation U j} {X : CW.{u}} (h : Kills a X)
    (I : Type u) (Y : CW.{u}) (e : wedgeSpace (fun _ : I => X.val) ≃ₜ Y.val)
    (he : e (wedgeSpace (fun _ : I => X.val)).point = Y.val.point) : Kills a Y := by
  have hp := e.symm_apply_eq.mpr he.symm
  have w := transport_object (Y:=wedgeSpace (fun _ : I => X.val)) Y e.symm hp
  exact (h.wedge I w).retract ⟨⟨e,e.continuous⟩,he⟩ ⟨⟨e.symm,e.symm.continuous⟩,hp⟩
    (BasedMap.ext fun y => e.apply_symm_apply y)

def sphereCW (n : ℕ) : CW.{u} :=
  ⟨S n,Convolution.sphere.property.convenient n,Linearize.sphere_cells n⟩

lemma Kills.discrete {a : Operation U j} (h : Kills a (sphereCW 0))
    (X : CW.{u}) [DiscreteTopology X.val] : Kills a X := by
  let Z := sphereCW.{u} 0
  let F : X.val → BasedSpace.{u} := fun _ => Z.val
  let v : Z.val := ULift.up (OnePoint.some ((chart 0).symm ⟨0,Metric.mem_ball_self zero_lt_one⟩))
  have hv : v ≠ Z.val.point := fun e => OnePoint.coe_ne_infty _ (congrArg ULift.down e)
  let p : PUnit ⊕ (Σ i, F i) → X.val :=
    Sum.elim (fun _ => X.val.point) fun z => if z.2 = v then z.1 else X.val.point
  have hp : ∀ s t, wedgeRel F s t → p s = p t := by
    rintro _ _ ⟨i,rfl,rfl⟩
    exact ite_eq_right hv.symm
  have : Subsingleton (Total 0 0) := ⟨fun _ _ => total0 (Subsingleton.elim _ _)⟩
  have : Finite (J 0 0) := inferInstanceAs (Finite (Option (Total 0 0)))
  have : DiscreteTopology Z.val := inferInstanceAs (DiscreteTopology (ULift.{u} (J 0 0)))
  have : DiscreteTopology (wedgeSpace F) := by
    apply discreteTopology_iff_isOpen_singleton.mpr
    intro x
    apply (isQuotientMap_quot_mk (r := wedgeRel F)).isOpen_preimage.mp
    exact isOpen_discrete _
  let W : CW := ⟨wedgeSpace F,discrete_object _⟩
  let g : BasedMap W.val X.val := ⟨⟨Quot.lift p hp,continuous_of_discreteTopology⟩,rfl⟩
  let f : BasedMap X.val W.val :=
    ⟨⟨fun x => if x = X.val.point then W.val.point else wedgeInclusion F x v,
      continuous_of_discreteTopology⟩,ite_eq_left rfl⟩
  apply (h.wedge X.val W.property).retract g f
  apply BasedMap.ext
  intro x
  by_cases hx : x = X.val.point
  · subst x
    exact (g.comp f).point_eq
  change g (if x = X.val.point then W.val.point else wedgeInclusion F x v) = x
  rw [ite_eq_right hx]
  exact ite_eq_left rfl

open KTheoryFoundations.RelativeObstructionStages

lemma layer_cells (X : BasedSpace.{u}) [CWStructure X]
    (p : ∃ i, X.point ∈ openCell X 0 i) (n : ℕ)
    (B : Set X) (hb : (Geometry.layer X n).carrier = B) (pt : X.point ∈ B) :
    ∃ c : Spaces.basedCells (based B ⟨X.point,pt⟩),
      Spaces.dimensionLE (based B ⟨X.point,pt⟩) c n := by
  subst B
  let P := Geometry.layer X n
  let := subcomplexCWStructure P
  obtain ⟨i,z,hz⟩ := p
  have hi : i ∈ P.cells 0 := Or.inr (Nat.succ_pos _)
  refine ⟨⟨subcomplexCWStructure P,⟨i,hi⟩,z,Subtype.ext hz⟩,?_⟩
  rintro k ⟨c⟩
  exact Geometry.stage_dim X n k c

/-- On lower skeleta apply induction to the identity operation. Exactness then
detects the given operation on the quotient by the preceding skeleton. -/
lemma bounded_kill (j : ℤ) (U : Theory.{u})
    (van : ∀ m : ℕ, j ≠ m → Subsingleton (U.H j (sphereCW m)))
    (k : ℕ) (hk : (k : ℤ) ≤ j) (a : Operation U j) (hs : Kills a (sphereCW k))
    (X : CW.{u}) (C : Spaces.basedCells X.val) (dim : Spaces.dimensionLE X.val C k) :
    Kills a X := by
  induction k generalizing a X with
  | zero =>
    let : CWStructure X.val := C.val
    have : DiscreteTopology X.val := by
      apply discreteTopology_iff_isOpen_singleton.mpr
      intro x
      apply isClosed_compl_iff.mp
      apply (CWStructure.weak_topology _).mpr
      intro m i
      have hm : m = 0 := Nat.eq_zero_of_le_zero (dim m ⟨i⟩)
      subst m
      have : Subsingleton (Disk 0) := inferInstance
      exact isClosed_discrete _
    exact hs.discrete X
  | succ k ih =>
    let : CWStructure X.val := C.val
    obtain ⟨L,hl,_⟩ := Geometry.low_pair X.val C.property (Geometry.bounded k)
    let B := ofCW (subspaceCW L)
    let Q := ofCW (quotientCW L)
    obtain ⟨c,hc⟩ := layer_cells X.val C.property k _ ((Geometry.layer_eq X.val k).trans hl.symm) L.point_mem
    let idOp : Operation U j := ⟨fun _ => AddMonoidHom.id _,fun _ _ => rfl⟩
    have hv := van k (by omega)
    have low : Kills idOp B := ih (by omega) idOp (fun _ => Subsingleton.elim _ _) B c hc
    obtain ⟨e,he⟩ := bouquet_model X.val C.property (k+1) (fun m i => dim m ⟨i⟩) L hl
    have top : Kills a Q := hs.transport _ Q e he
    obtain ⟨s,l,r⟩ := JointGeometry.SpaceCofibers.quotientHomotopyEquivalence L
    let f : BasedMap B.val X.val := inclusion L
    let D : Cohomology.ConeModel f Q := ⟨s,collapseCone L,r,l⟩
    let g : BasedMap X.val Q.val := D.fromCone.comp (coneInclusion f)
    intro x
    have z : U.push j g (a.app X x) = 0 := (a.nat g x).symm.trans (top _)
    obtain ⟨y,hy⟩ := ((U.cofiber j f D (susp_object B)).1 _).mp z
    have yz : y = 0 := low y
    rw [← hy,yz,map_zero]

end

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open OrdinarySpec P202Specs.RelativeSingularChains P202Specs.SingularChains
open Ordinary.CW (uMap gen_ext inc_gen)
open private sectionOfRetract from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Ordinary

lemma cell_epi {X : Type u} [TopologicalSpace X] [CWStructure X] (n : ℕ) :
    Epi ((cellSeq (Geometry.layer X n)).f.f (n : ℤ)) := by
  let B := Geometry.layer X n
  have hu : Epi ((uMap B).f n) := by
    constructor
    intro V g k he
    apply gen_ext n
    intro c a
    let t : B.cells n := ⟨c,Or.inr (Nat.lt_succ_self _)⟩
    have ht : Ordinary.CW.gen n c ≫ g = Ordinary.CW.gen n c ≫ k := by
      rw [← inc_gen B n t,Category.assoc,he,← Category.assoc,inc_gen]
    exact DFunLike.congr_fun (congrArg ConcreteCategory.hom ht) a
  change Epi ((extendMap (uMap B) (degreeEmbedding 0)).f (n : ℤ))
  rw [extendMap_f _ _ (show (degreeEmbedding 0).f n = (n : ℤ) from zero_add _)]
  infer_instance

lemma zero_last {T : ShortComplex (ModuleCat.{u} ℤ)} (h : T.ShortExact)
    (ep : Epi T.f) : IsZero T.X₃ := by
  have := h.epi_g
  rw [IsZero.iff_id_eq_zero]
  apply (cancel_epi T.g).mp
  rw [Category.comp_id,comp_zero]
  exact h.exact.epi_f_iff.mp ep

/-- The relative cellular group in degree n vanishes already before tensoring.
The cellular comparison transfers this to singular homology with coefficients. -/
lemma abs_epi (A : Type u) [AddCommGroup A] {X : Type u} [TopologicalSpace X]
    [CWStructure X] (n : ℕ) :
    Epi (homologyMap ((cov A).map (sequence sing (spacePair (Geometry.layer X n))).f) n) := by
  let B := Geometry.layer X n
  have hz : IsZero ((cellSeq B).X₃.X (n : ℤ)) :=
    zero_last (Ordinary.CW.cellSplit B n).shortExact (cell_epi n)
  have ht : IsZero (((cov A).obj (cellSeq B).X₃).homology (n : ℤ)) :=
    (HomologicalComplex.ExactAt.of_isZero
      ((P202Specs.UniversalCoefficientsHomology.tensorFunctor ℤ A).map_isZero hz)).isZero_homology
  have cmp := Ordinary.CW.comparison B A
  have qi := cmp.2.2.2.2.1
  let S := (sequence sing (spacePair B)).map (cov A)
  have hr : IsZero (S.X₃.homology (n : ℤ)) :=
    ht.of_iso (asIso (homologyMap ((cov A).map (Ordinary.CW.e B).τ₃) (n : ℤ))).symm
  exact ((shortExact_of_degreewise_shortExact S cmp.2.1.1.choose).homology_exact₂ n).epi_f
    (hr.eq_of_tgt _ _)

/-- Split off the marked point before passing to homology. -/
lemma reduced_epi (A : Type u) [AddCommGroup A] {X Y : BasedSpace.{u}}
    (f : BasedMap X Y) (n : ℕ)
    (h : Epi (homologyMap ((cov A).map (sing.map (TopCat.ofHom f.hom))) n)) :
    Epi (homologyMap ((cov A).map (OrdinarySpec.push f)) n) := by
  let P := Ordinary.pt Y
  let s : P.space ⟶ P.sub := TopCat.ofHom (ContinuousMap.const _ ⟨Y.point,rfl⟩)
  obtain ⟨r,hr,_⟩ := sectionOfRetract P s (by
    ext x
    exact (show x.val = Y.point from x.property).symm)
  let K := cov A ⋙ homologyFunctor _ (ComplexShape.down ℤ) (n : ℤ)
  have : Epi (K.map (projection sing P)) :=
    epi_of_epi_fac (show K.map r ≫ K.map (projection sing P) = 𝟙 _ by
      rw [← K.map_comp,hr,K.map_id])
  let g : Ordinary.pt X ⟶ P :=
    ⟨TopCat.ofHom f.hom,by rintro _ rfl; exact f.point_eq⟩
  have : Epi (K.map (sing.map g.map)) := h
  change Epi (K.map (relativeMap sing g))
  apply epi_of_epi_fac (f:=K.map (projection sing (Ordinary.pt X)))
    (h:=K.map (sing.map g.map) ≫ K.map (projection sing P))
  rw [← K.map_comp,projection_map, K.map_comp]

/-- A natural automorphism in a single degree is detected by its value on the
corresponding sphere. Only the push maps enter the naturality hypothesis. -/
theorem rigid : EMHomologyRigiditySpec.rigid.{u} := by
  intro A inst U e model van n h a nat hs X
  let b : Operation U n := {
    app := fun Y => (a Y).toAddMonoidHom - AddMonoidHom.id _
    nat := by
      intro V W f x
      simp only [AddMonoidHom.sub_apply,AddEquiv.coe_toAddMonoidHom,
        AddMonoidHom.id_apply,nat,map_sub] }
  have hb : Kills b (sphereCW n) := fun z => sub_eq_zero.mpr (hs z)
  have hv (m : ℕ) (hm : (n : ℤ) ≠ m) : Subsingleton (U.H n (sphereCW m)) :=
    van m (sphereCW m) (Homeomorph.refl _) rfl n hm
  let C := X.property.2.some
  let : CWStructure X.val := C.val
  let B := Geometry.layer X.val n
  have hp : X.val.point ∈ B.carrier := by
    rw [Geometry.layer_eq]
    obtain ⟨i,hi⟩ := C.property
    exact mem_iUnion₂.mpr ⟨0,Nat.succ_pos _,mem_iUnion.mpr ⟨i,hi⟩⟩
  obtain ⟨c,hc⟩ := layer_cells X.val C.property n B.carrier rfl hp
  let V := based B.carrier ⟨X.val.point,hp⟩
  let : CWStructure V := c.val
  let Y : CW := ofCW (Geometry.realize V c.property)
  let f : BasedMap Y.val X.val := ⟨⟨Subtype.val,continuous_subtype_val⟩,rfl⟩
  have ep := reduced_epi A f n (abs_epi A (X:=X.val) n)
  have surj : Function.Surjective (U.push n (X:=Y) (Y:=X) f) := by
    intro x
    obtain ⟨z,hz⟩ := (ModuleCat.epi_iff_surjective _).mp ep (e n X x)
    refine ⟨(e n Y).symm z,(e n X).injective ?_⟩
    rw [model.1,AddEquiv.apply_symm_apply]
    exact hz
  have hy := bounded_kill n U hv n le_rfl b hb Y c hc
  exact fun x => sub_eq_zero.mp (hy.descend f surj x)

end IndexGeometry.TOP05.EMHomologyRigidity
