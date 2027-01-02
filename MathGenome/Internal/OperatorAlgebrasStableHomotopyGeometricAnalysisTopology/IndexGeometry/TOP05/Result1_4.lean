import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result1_4
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result1_3
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ConnectedLift
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCWQuotient
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_EMSpaces_Representability
import Mathlib.Algebra.Colimit.DirectLimit
import Batteries.Tactic.OpenPrivate

noncomputable section
open JointGeometry.Spectra.Specs JointGeometry.CWReplacement.Specs
open JointGeometry.RelativeExcision.Specs JointGeometry.RelativeExcision.SuspensionPairs
open P202.Cellular JointTopology.Homotopy Topology
open P202.Topology.CellularApproximation.Cylinder
open scoped unitInterval
universe u
namespace IndexGeometry.TOP05
open Spaces FreudenthalSpec ConnectedLiftSpec
namespace FiniteMaps
open private compactlyGenerated_kification continuous_from_kification_id compactlyGenerated_interval_prod from MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra
open private intoK from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SpaceBridge
variable {X Y Z : BasedSpace.{u}}

theorem stageCG (hx : IsCGWH X) (r : ℕ) : IsCGWH (S X r) := by
  induction r with
  | zero => exact hx
  | succ r ih => exact suspension_isCGWH _ ih

theorem suspCells (C : basedCells X) :
    ∃ D : basedCells (suspension X), ∀ d, dimensionLE X C d →
      dimensionLE (suspension X) D (d+1) := by
  let : CWStructure X := C.val
  obtain ⟨A,hA⟩ := C2_3.vertexPair X.point (Cellular.point_mem_zero X C)
  let := cylinderCWStructure X
  obtain ⟨B,hB⟩ := cylinderCW_relativeSubcomplex X A
  have mem (p : I × X) : p ∈ B.carrier ↔ p.1 = 0 ∨ p.1 = 1 ∨ p.2 = X.point := by
    rw [hB]
    change (_ ∨ _ ∨ p.2 ∈ A.carrier) ↔ _
    rw [hA]
    rfl
  let a : B := ⟨(0,X.point),(mem _).mpr (.inl rfl)⟩
  let q : I × X → suspension X := fun p => suspMk X p.1 p.2
  have hp : HCWQuotient.Presents B.carrier q := by
    refine ⟨isQuotientMap_quot_mk,fun p r => ⟨?_,?_⟩⟩
    · let t : suspension X → HCWQuotient.Collapse B.carrier :=
        Quot.lift (HCWQuotient.proj B.carrier) (fun x y h =>
          Quotient.sound (Or.inr ⟨(mem x).mpr h.1,(mem y).mpr h.2⟩))
      intro he
      exact Quotient.exact (s := HCWQuotient.rel B.carrier) (congrArg t he)
    · rintro (rfl|⟨h,k⟩)
      · rfl
      exact Quot.sound ⟨(mem p).mp h,(mem r).mp k⟩
  obtain ⟨D,e,he,_⟩ := HCWQuotient.quotient B a q hp
  letI : CWStructure (suspension X) := D
  let z : OpenDisk 0 := ⟨0,by simp⟩
  refine ⟨⟨D, e 0 (.inl ⟨rfl⟩),z,he _⟩,?_⟩
  rintro d hd n ⟨c⟩
  obtain ⟨i,rfl⟩ := (e n).surjective c
  rcases i with h|⟨b,_⟩
  · exact h.down.le.trans (Nat.zero_le _)
  change CylinderCell X n at b
  cases b with
  | horizontal n _ c => exact (hd n ⟨c⟩).trans (Nat.le_succ d)
  | prism n c => exact Nat.succ_le_succ (hd n ⟨c⟩)

def adj (X Y : BasedSpace.{u}) : Classes (suspension X) Y ≃ Classes X (loops Y) :=
  JointGeometry.EMSpaces.suspensionLoopHomotopyEquiv X Y

def step (X Y : BasedSpace.{u}) : Classes X Y → Classes (suspension X) (suspension Y) :=
  (adj X (suspension Y)).symm ∘ post (adjoint (BasedMap.id (suspension Y))) X

theorem step_mk (f : Maps X Y) : step X Y ⟦f⟧ = ⟦suspMap f⟧ := by
  apply (adj X (suspension Y)).injective
  exact (adj X (suspension Y)).apply_symm_apply
    (post (adjoint (BasedMap.id (suspension Y))) X ⟦f⟧)

open private family from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SpaceBridge

def unK (Y : BasedSpace.{u}) : Maps (omegaSpace Y) (loops Y) :=
  ⟨⟨forget _,@continuous_from_kification_id.{u} (loops Y) _⟩,rfl⟩

theorem unK_bij (hx : IsCGWH X) : Function.Bijective (post (unK Y) X) := by
  let := hx.1
  let lift (f : Maps X (loops Y)) : Maps X (omegaSpace Y) :=
    ⟨⟨f.hom,@intoK.{u} X (loops Y) _ _ _ f.hom f.hom.continuous⟩, f.point_eq⟩
  constructor
  · intro a b
    obtain ⟨f,rfl⟩ := Quotient.exists_rep a
    obtain ⟨g,rfl⟩ := Quotient.exists_rep b
    intro h
    obtain ⟨H,h0,h1,hc⟩ := (family ((unK Y).comp f) ((unK Y).comp g)).mp (Quotient.exact h)
    let : UCompactlyGeneratedSpace.{u} (I × X) := compactlyGenerated_interval_prod
    exact Quotient.sound ((family f g).mpr ⟨fun t => lift (H t),
      congrArg lift h0, congrArg lift h1, @intoK.{u} (I × X) (loops Y) _ _ _ _ hc⟩)
  · intro a
    obtain ⟨f,rfl⟩ := Quotient.exists_rep a
    exact ⟨⟦lift f⟧,rfl⟩

theorem raiseConn (C : basedCells X) {c : ℕ} (h : ConnectedThrough X c) :
    ConnectedThrough (suspension X) (c+1) := by
  obtain ⟨D,⟨p,hp⟩,_⟩ := cwComparison X C
  let B := BasedCW.mk X C.val.hausdorff D p
  cases c with
  | succ c => exact suspension_connectedThrough B h (by omega)
  | zero =>
    letI : SimplyConnectedSpace (suspension X) := suspension_simplyConnected B h.1
    refine ⟨inferInstance,fun i h₁ h₂ => ?_⟩
    obtain rfl : i = 1 := by omega
    exact (KTheoryFoundations.TopologyModelSpec.piOneIso (suspension X).point).injective.subsingleton

theorem liftStep (hx : IsCGWH X) (hy : IsCGWH Y) (C : basedCells X) (D : basedCells Y)
    {c d : ℕ} (hc : ConnectedThrough Y c) (hd : dimensionLE X C d) :
    (d ≤ 2*c+1 → Function.Surjective (step X Y)) ∧
    (d < 2*c+1 → Function.Bijective (step X Y)) := by
  have hY : connected c Y.space := by
    refine ⟨fun _ => ⟨Y.point⟩,fun _ => hc.1,?_⟩
    rintro (_|n) hn h x
    · omega
    exact Freudenthal.allPoints hc n (by omega) x
  obtain ⟨η,hη,_,hk⟩ := (freudenthal Y hy ⟨D⟩ c hY).2
  let W := suspension Y
  letI : T2Space W := (suspCells D).choose.val.hausdorff
  have hw : IsCGWH (omegaSpace W) := by
    refine ⟨@compactlyGenerated_kification.{u} (loops W) _,?_⟩
    intro K a b
    have ev (c : C(K,omegaSpace W)) (t : I) : Continuous (fun k => asPath (unK W (c k)) t) := by
      have h : Continuous (fun k => asPath (unK W (c k))) := (unK W).hom.continuous.comp c.continuous
      exact h.eval_const t
    convert isClosed_iInter (fun t : I => isClosed_eq (ev a t) (ev b t)) using 1
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    exact ⟨fun h t => congrArg (fun x => asPath (unK W x) t) h, fun h => loop_ext h⟩
  obtain ⟨sur,inj⟩ := (ConnectedLift.classes η hy hw X C).1 _ hk
  have eq : step X Y = (adj X W).symm ∘ post (unK W) X ∘ post η X := by
    have e : adjoint (BasedMap.id W) = (unK W).comp η :=
      BasedMap.ext fun x => loop_ext fun t => (hη x t).symm
    funext a
    obtain ⟨f,rfl⟩ := Quotient.exists_rep a
    unfold step
    change (adj X W).symm (post (adjoint (BasedMap.id W)) X ⟦f⟧) = _
    rw [e]
    rfl
  rw [eq]
  have hb := unK_bij (Y := W) hx
  have hs (h : d ≤ 2*c+1) := sur (fun n hn => (hd n hn).trans h)
  exact ⟨fun h => (adj X W).symm.surjective.comp (hb.surjective.comp (hs h)),
    fun h => (adj X W).symm.bijective.comp (hb.comp ⟨inj d h hd, hs h.le⟩)⟩

theorem iterConn (C : basedCells X) :
    ∀ r, Nonempty (basedCells (S X r)) ∧
      (∀ c, ConnectedThrough X c → ConnectedThrough (S X r) (c+r)) ∧
      (0 < r → ConnectedThrough (S X r) (r-1)) := by
  intro r
  induction r with
  | zero => exact ⟨⟨C⟩,fun _ h => h,fun h => by omega⟩
  | succ r ih =>
    obtain ⟨⟨D⟩,hi,hp⟩ := ih
    refine ⟨⟨(suspCells D).choose⟩,fun c hc => raiseConn D (hi c hc),fun _ => ?_⟩
    cases r with
    | zero => exact ⟨suspension_pathConnected _, fun n hn h => by omega⟩
    | succ r => exact raiseConn D (hp (by omega))

theorem iterDim (C : basedCells X) {d : ℕ} (hd : dimensionLE X C d) (r : ℕ) :
    ∃ D : basedCells (S X r), dimensionLE (S X r) D (d+r) := by
  induction r with
  | zero => exact ⟨C,hd⟩
  | succ r ih =>
    obtain ⟨D,hD⟩ := ih
    obtain ⟨E,hE⟩ := suspCells D
    exact ⟨E,hE _ hD⟩

end FiniteMaps
open FiniteMaps

theorem stableBounds : FiniteMaps.bounds.{u} := by
  refine ⟨step,fun _ _ f => step_mk f,?_⟩
  rintro X Y hx hy C _ d hd ⟨D⟩
  constructor
  · intro c hc r
    obtain ⟨E,hE⟩ := iterDim C hd.1 r
    obtain ⟨⟨F⟩,hF,_⟩ := iterConn D r
    exact liftStep (stageCG hx r) (stageCG hy r) E F
      (hF c ⟨hc.2.1 (by omega),fun n hn h => hc.2.2 n hn (by omega) Y.point⟩) hE
  · refine ⟨d+2,fun r hr => ?_⟩
    obtain ⟨E,hE⟩ := iterDim C hd.1 r
    obtain ⟨⟨F⟩,_,hF⟩ := iterConn D r
    exact (liftStep (stageCG hx r) (stageCG hy r) E F (hF (by omega)) hE).2 (by omega)

namespace FiniteMaps
variable (A B : Objects.{u})

def next (i : ℕ) : Level A B i → Level A B (i+1) :=
  step (S A.val (i+2)) (S B.val (i+2))

def advance (i j : ℕ) (h : i ≤ j) : Arrow (Level A B i) (Level A B j) :=
  ⟨fun x => Nat.leRec (motive := fun n _ => Level A B n) x (fun {_} _ => next A B _) h⟩

theorem advance_self (i) (x : Level A B i) : advance A B i i le_rfl x = x := by
  change Nat.leRec (motive := fun n _ => Level A B n) x (fun {_} _ => next A B _) (Nat.le_refl i) = x
  rw [Nat.leRec_self]

theorem advance_succ {i j} (h : i ≤ j) (x : Level A B i) :
    advance A B i (j+1) (Nat.le.step h) x = next A B j (advance A B i j h x) := by
  exact Nat.leRec_succ (motive := fun n _ => Level A B n) x (fun {_} _ => next A B _) h
    (h2 := Nat.le.step h)

def tower : Tower A B where
  up := advance A B
  directed := by
    constructor
    · exact fun {_} => advance_self A B _
    · intro k j i hij hjk x
      induction hjk with
      | refl => exact advance_self A B _ _
      | step h ih => rw [advance_succ A B h,advance_succ A B (hij.trans h),ih]
  step := by
    intro i f
    erw [advance_succ A B (le_refl i),advance_self]
    exact step_mk f

open SuspLoop SpaceBridge
open private Square.classes Square.target Square.toCube Square.pt from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result1_1

section Pinch
variable {X Y Z : BasedSpace.{u}}

def pinch (f g h : Maps (suspension X) Y) : Prop :=
  ∀ (t : I) (z : X), h (suspMk _ t z) =
    if (t : ℝ) ≤ 1 / 2 then f (suspMk _ (Set.projIcc 0 1 zero_le_one (2*t)) z)
    else g (suspMk _ (Set.projIcc 0 1 zero_le_one (2*t-1)) z)

def cg (hx : IsCGWH X) (Y : BasedSpace.{u}) : CommGroup (Classes (double X) Y) :=
  (Square.classes (Y := Y) hx).commGroup

theorem cube_mul (hx : IsCGWH X) (f g h : Maps (double X) Y) (i : Fin 2)
    (eq : Square.toCube h = GenLoop.transAt i (Square.toCube f) (Square.toCube g)) :
    (cg hx Y).mul ⟦f⟧ ⟦g⟧ = ⟦h⟧ := by
  let e := Square.classes (Y := Y) hx
  apply e.injective
  change e (e.symm (rawClass (Square.toCube f) * rawClass (Square.toCube g))) =
    rawClass (Square.toCube h)
  rw [e.apply_symm_apply,eq,mul_comm]
  exact HomotopyGroup.mul_spec

theorem pinch_mul (hx : IsCGWH X) {f g h : Maps (double X) Y} (hp : pinch f g h) :
    (cg hx Y).mul ⟦f⟧ ⟦g⟧ = ⟦h⟧ := by
  apply cube_mul hx _ _ _ 0
  apply GenLoop.ext
  intro v
  let a := Square.toCube f (Function.update v 0 (Set.projIcc 0 1 zero_le_one (2*v 0)))
  let b := Square.toCube g (Function.update v 0 (Set.projIcc 0 1 zero_le_one (2*v 0-1)))
  change Square.toCube h v = if (v 0 : ℝ) ≤ 1/2 then a else b
  split_ifs with ht
  · exact BasedMap.ext fun x => (hp (v 0) (suspMk X (v 1) x)).trans (ite_eq_left ht)
  · exact BasedMap.ext fun x => (hp (v 0) (suspMk X (v 1) x)).trans (ite_eq_right ht)

theorem pinch_susp (hx : IsCGWH X) {f g h : Maps (suspension X) Y} (hp : pinch f g h) :
    (cg hx (suspension Y)).mul ⟦suspMap f⟧ ⟦suspMap g⟧ = ⟦suspMap h⟧ := by
  apply cube_mul hx _ _ _ 1
  apply GenLoop.ext
  intro v
  let a := Square.toCube (suspMap f) (Function.update v 1 (Set.projIcc 0 1 zero_le_one (2*v 1)))
  let b := Square.toCube (suspMap g) (Function.update v 1 (Set.projIcc 0 1 zero_le_one (2*v 1-1)))
  change Square.toCube (suspMap h) v = if (v 1 : ℝ) ≤ 1/2 then a else b
  split_ifs with ht
  · exact BasedMap.ext fun x => congrArg (suspMk Y (v 0)) ((hp (v 1) x).trans (ite_eq_left ht))
  · exact BasedMap.ext fun x => congrArg (suspMk Y (v 0)) ((hp (v 1) x).trans (ite_eq_right ht))

theorem pinches (hx : IsCGWH X) (hy : IsCGWH Y) (f g : Maps (double X) Y) :
    ∃ h, pinch f g h := by
  obtain ⟨_,m⟩ := doubleSuspensionGroup X Y hx hy
  obtain ⟨h,_,hp⟩ := m f g
  exact ⟨h,hp⟩
end Pinch

def grp (i : ℕ) : CommGroup (Level A B i) :=
  cg (stageCG A.property i) (S B.val (i+2))

theorem next_mul (i : ℕ) (x y : Level A B i) :
    next A B i ((grp A B i).mul x y) =
    (grp A B (i+1)).mul (next A B i x) (next A B i y) := by
  obtain ⟨f,rfl⟩ := Quotient.exists_rep x
  obtain ⟨g,rfl⟩ := Quotient.exists_rep y
  obtain ⟨h,hp⟩ := pinches (stageCG A.property i) (stageCG B.property (i+2)) f g
  have eq : (grp A B i).mul ⟦f⟧ ⟦g⟧ = ⟦h⟧ := pinch_mul (stageCG A.property i) hp
  erw [eq, next, step_mk, step_mk, step_mk]
  exact (pinch_susp (stageCG A.property (i+1)) hp).symm

theorem advance_mul (i j : ℕ) (h : i ≤ j) (x y : Level A B i) :
    advance A B i j h ((grp A B i).mul x y) =
    (grp A B j).mul (advance A B i j h x) (advance A B i j h y) := by
  induction h with
  | refl => rw [advance_self,advance_self,advance_self]
  | step h ih => rw [advance_succ A B h,advance_succ A B h,advance_succ A B h,ih,next_mul]

abbrev Stable := Hom (tower A B)
abbrev inc (i : ℕ) := incl (tower A B) i

theorem stableGroup : ∃ G : CommGroup (Stable A B), ∀ i (x y : Level A B i),
    G.mul (inc A B i x) (inc A B i y) = inc A B i ((grp A B i).mul x y) := by
  letI : ∀ i, CommGroup (Level A B i) := grp A B
  let f : ∀ i j : ℕ, i ≤ j → Level A B i →* Level A B j := fun i j h =>
    { toFun := advance A B i j h
      map_mul' := advance_mul A B i j h
      map_one' := by
        let z := advance A B i j h 1
        apply mul_left_cancel (a := z)
        rw [mul_one]
        exact (show z * z = z from
          (advance_mul A B i j h 1 1).symm.trans (congrArg (advance A B i j h) (one_mul _))) }
  letI : DirectedSystem (Level A B) (f · · ·) := (tower A B).directed
  exact ⟨inferInstanceAs (CommGroup (DirectLimit (Level A B) f)),
    fun i x y => DirectLimit.mul_def (f := f) i x y⟩

open private family from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SpaceBridge
def compose {X Y Z : BasedSpace.{u}} : Classes Y Z → Classes X Y → Classes X Z :=
  Quotient.lift₂ (fun g f => Quotient.mk _ (g.comp f)) (by
    intro g f g' f' hg hf
    obtain ⟨H,h₀,h₁,hc⟩ := (family g g').mp hg
    apply Quotient.sound
    exact ((family (g.comp f) (g'.comp f)).mpr ⟨fun t => (H t).comp f,
      congrArg (fun k : Maps Y Z => k.comp f) h₀,
      congrArg (fun k : Maps Y Z => k.comp f) h₁,
      hc.comp (continuous_fst.prodMk (f.hom.continuous.comp continuous_snd))⟩).trans
      (ContinuousMap.HomotopicRel.comp_continuousMap hf g'.hom))

variable (C D : Objects.{u})

def circ (i : ℕ) : Level B C i → Level A B i → Level A C i := compose

theorem next_comp (i : ℕ) (g : Level B C i) (f : Level A B i) :
    next A C i (circ A B C i g f) =
    circ A B C (i+1) (next B C i g) (next A B i f) := by
  obtain ⟨g,rfl⟩ := Quotient.exists_rep g
  obtain ⟨f,rfl⟩ := Quotient.exists_rep f
  change step _ _ ⟦g.comp f⟧ = compose (step _ _ ⟦g⟧) (step _ _ ⟦f⟧)
  erw [step_mk,step_mk,step_mk]
  exact congrArg (Quotient.mk _) (show suspMap (g.comp f) = (suspMap g).comp (suspMap f) from
    BasedMap.ext fun x => Quot.inductionOn x (fun _ => rfl))

theorem up_comp (i j : ℕ) (h : i ≤ j) (g : Level B C i) (f : Level A B i) :
    advance A C i j h (circ A B C i g f) =
    circ A B C j (advance B C i j h g) (advance A B i j h f) := by
  induction h with
  | refl => rw [advance_self,advance_self,advance_self]
  | step h ih => rw [advance_succ A C h,advance_succ B C h,advance_succ A B h,ih,next_comp]

def prod : Stable B C → Stable A B → Stable A C :=
  DirectLimit.map₂ (tower B C).up (tower A B).up (tower A C).up (circ A B C) (up_comp A B C)

theorem prod_inc (i) (g : Level B C i) (f : Level A B i) :
    prod A B C (inc B C i g) (inc A B i f) = inc A C i (circ A B C i g f) :=
  DirectLimit.map₂_def (tower B C).up (tower A B).up (tower A C).up
    (circ A B C) (up_comp A B C) i g f

theorem inc_next (i) (f : Level A B i) :
    inc A B (i+1) (next A B i f) = inc A B i f := by
  have e := DirectLimit.mk_apply (f := (tower A B).up) i (i+1) f (Nat.le_succ i)
  change inc A B _ (advance A B _ _ _ f) = _ at e
  rw [advance_succ A B (le_refl i),advance_self] at e
  exact e

/-- Structure maps for the full sequence, including the two stages
before the pinch groups are used. -/
def stageIncl : ∀ r, Stage A.val B.val r → Stable A B
  | 0 => fun x => inc A B 0 (step _ _ (step A.val B.val x))
  | 1 => fun x => inc A B 0 (step (S A.val 1) (S B.val 1) x)
  | i+2 => inc A B i

theorem stageIncl_step (r) (x : Stage A.val B.val r) :
    stageIncl A B (r+1) (step (S A.val r) (S B.val r) x) = stageIncl A B r x := by
  match r with
  | 0 => rfl
  | 1 => rfl
  | i+2 => exact inc_next A B i x

/-- The cofinal model has the colimit property for all stages. -/
theorem fullColimit {P : Type*} (v : ∀ r, Stage A.val B.val r → P)
    (hv : ∀ r x, v r x = v (r+1) (step (S A.val r) (S B.val r) x)) :
    ∃! w : Stable A B → P, ∀ r x, w (stageIncl A B r x) = v r x := by
  have compat (i j : ℕ) (h : i ≤ j) (x : Level A B i) :
      v (i+2) x = v (j+2) (advance A B i j h x) := by
    induction h with
    | refl => rw [advance_self]
    | step h ih =>
      rw [advance_succ A B h]
      exact ih.trans (hv _ _)
  refine ⟨DirectLimit.lift (tower A B).up (fun i => v (i+2)) compat,?_,?_⟩
  · rintro (_|(_|i)) x
    · exact ((hv 0 x).trans (hv 1 _)).symm
    · exact (hv 1 x).symm
    · rfl
  · intro w hw
    funext z
    obtain ⟨i,x,rfl⟩ := DirectLimit.exists_eq_mk (tower A B).up z
    exact hw (i+2) x

def ident (i : ℕ) : Level A A i := ⟦BasedMap.id _⟧

theorem unit_inc (i) : inc A A 0 (ident A 0) = inc A A i (ident A i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have eq : next A A i (ident A i) = ident A (i+1) := by
      unfold next ident
      erw [step_mk]
      exact congrArg (Quotient.mk _) (show suspMap (BasedMap.id (S A.val (i+2))) =
        BasedMap.id _ from BasedMap.ext fun x => Quot.inductionOn x (fun _ => rfl))
    rw [ih,← eq,inc_next]

open Filter

theorem late (x : Stable A B) : ∀ᶠ i in atTop, ∃ f, x = inc A B i f := by
  obtain ⟨i,f,rfl⟩ := DirectLimit.exists_eq_mk (tower A B).up x
  filter_upwards [eventually_ge_atTop i] with j hij
  exact ⟨_,DirectLimit.eq_of_le (f := (tower A B).up) ⟨i,f⟩ j hij⟩

theorem associative (h : Stable C D) (g : Stable B C) (f : Stable A B) :
    prod A B D (prod B C D h g) f = prod A C D h (prod A B C g f) := by
  obtain ⟨i,⟨h,rfl⟩,⟨g,rfl⟩,⟨f,rfl⟩⟩ :=
    ((late C D h).and ((late B C g).and (late A B f))).exists
  rw [prod_inc,prod_inc,prod_inc,prod_inc]
  obtain ⟨h,rfl⟩ := Quotient.exists_rep h
  obtain ⟨g,rfl⟩ := Quotient.exists_rep g
  obtain ⟨f,rfl⟩ := Quotient.exists_rep f
  rfl

theorem units (f : Stable A B) :
    prod A B B (inc B B 0 (ident B 0)) f = f ∧ prod A A B f (inc A A 0 (ident A 0)) = f := by
  obtain ⟨i,f,rfl⟩ := (late A B f).exists
  rw [unit_inc B i,unit_inc A i,prod_inc,prod_inc]
  obtain ⟨f,rfl⟩ := Quotient.exists_rep f
  exact ⟨rfl,rfl⟩

theorem out_mul (i) (g : Level B C i) (f f' : Level A B i) :
    circ A B C i g ((grp A B i).mul f f') =
    (grp A C i).mul (circ A B C i g f) (circ A B C i g f') := by
  obtain ⟨g,rfl⟩ := Quotient.exists_rep g
  obtain ⟨f,rfl⟩ := Quotient.exists_rep f
  obtain ⟨f',rfl⟩ := Quotient.exists_rep f'
  obtain ⟨h,hp⟩ := pinches (stageCG A.property i) (stageCG B.property (i+2)) f f'
  have eq : (grp A B i).mul ⟦f⟧ ⟦f'⟧ = ⟦h⟧ := pinch_mul (stageCG A.property i) hp
  erw [eq]
  have ht : pinch (g.comp f) (g.comp f') (g.comp h) := by
    intro t z
    exact (congrArg g (hp t z)).trans (apply_ite g _ _ _)
  exact (pinch_mul (stageCG A.property i) ht).symm

theorem in_mul (i) (g g' : Level B C (i+1)) (f : Level A B i) :
    circ A B C (i+1) ((grp B C (i+1)).mul g g') (next A B i f) =
    (grp A C (i+1)).mul (circ A B C (i+1) g (next A B i f))
      (circ A B C (i+1) g' (next A B i f)) := by
  obtain ⟨g,rfl⟩ := Quotient.exists_rep g
  obtain ⟨g',rfl⟩ := Quotient.exists_rep g'
  obtain ⟨f,rfl⟩ := Quotient.exists_rep f
  obtain ⟨h,hp⟩ := pinches (stageCG B.property (i+1)) (stageCG C.property (i+1+2)) g g'
  have eq : (grp B C (i+1)).mul ⟦g⟧ ⟦g'⟧ = ⟦h⟧ := pinch_mul (stageCG B.property (i+1)) hp
  erw [eq,next,step_mk]
  have ht : pinch (g.comp (suspMap f)) (g'.comp (suspMap f)) (h.comp (suspMap f)) :=
    fun t z => hp t (f z)
  exact (pinch_mul (stageCG A.property (i+1)) ht).symm

def groupLaw := (stableGroup A B).choose

theorem mul_inc (i) (x y : Level A B i) :
    (groupLaw A B).mul (inc A B i x) (inc A B i y) = inc A B i ((grp A B i).mul x y) :=
  (stableGroup A B).choose_spec i x y

theorem bilinear (g g' : Stable B C) (f f' : Stable A B) :
    prod A B C ((groupLaw B C).mul g g') f =
      (groupLaw A C).mul (prod A B C g f) (prod A B C g' f) ∧
    prod A B C g ((groupLaw A B).mul f f') =
      (groupLaw A C).mul (prod A B C g f) (prod A B C g f') := by
  obtain ⟨i,⟨g,rfl⟩,⟨g',rfl⟩,⟨f,rfl⟩,⟨f',rfl⟩⟩ :=
    ((late B C g).and ((late B C g').and ((late A B f).and (late A B f')))).exists
  constructor
  · rw [← inc_next B C i g,← inc_next B C i g',← inc_next A B i f,
      mul_inc,prod_inc,prod_inc,prod_inc,mul_inc,in_mul]
  · rw [mul_inc,prod_inc,prod_inc,prod_inc,mul_inc,out_mul]

end FiniteMaps

theorem stableAlgebra : FiniteMaps.algebra.{u} := by
  refine ⟨tower,groupLaw,fun {A B C} => FiniteMaps.prod A B C,
    fun A => inc A A 0 (ident A 0),?_,?_,unit_inc,associative,units,bilinear⟩
  · intro A B i f g
    obtain ⟨h,hp⟩ := pinches (stageCG A.property i) (stageCG B.property (i+2)) f g
    refine ⟨h,?_,hp⟩
    exact (mul_inc A B i ⟦f⟧ ⟦g⟧).trans
      (congrArg (inc A B i) (pinch_mul (stageCG A.property i) hp))
  · intro A B C i g f
    exact prod_inc A B C i ⟦g⟧ ⟦f⟧

end IndexGeometry.TOP05
