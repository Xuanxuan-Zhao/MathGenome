import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HLocalStage
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C3_10
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C3_11
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C3_14
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HWeakLift
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.LocalCompare
import Batteries.Tactic.OpenPrivate

noncomputable section
universe u w
open P202.Cellular P202Specs.Topology P202.Topology Function
open scoped unitInterval
namespace JointTopology.Homotopy.HLocalStage
open HCG HTrunc.Spec C3_13.Spec C1_5.Spec HReplacements.Spec
open private replacement strict from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C3_11
open private weak_induced induced_square from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C3_14
open private kcontinuous from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HWeakLift

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
set_option linter.unusedSectionVars false

variable {E B Y : Type u} [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace Y]
  {X : Type w} [TopologicalSpace X] [CWStructure X]

/-- The limit interface tests small parameter spaces, while obstruction theory
uses the universe of the total space. Lift the parameter along a retract. -/
private lemma small [CompactlyGeneratedSpace E] [CompactlyGeneratedSpace B]
    (p : C(E,B)) (hp : IsHurewiczFibration.{u,u,u} p) : IsHurewiczFibration.{u,u,0} p := by
  intro A _ _ h f hf
  let D := K (ULift.{u} A)
  let down : C(D,A) := ⟨fun z => (forgetK z).down,
    continuous_uliftDown.comp HCGMaps.forgetContinuous⟩
  have : UCompactlyGeneratedSpace.{u} A := HCGMaps.raiseProbes.{0,u} A
  let up : C(A,D) := ⟨_,HCGMaps.liftContinuous continuous_uliftUp⟩
  let d : C(HCG.Spec.kProd D I,HCG.Spec.kProd A I) :=
    ⟨fun z => forgetK.symm (down (forgetK z).1,(forgetK z).2),
      (HCGMaps.product A I).comp ((down.continuous.comp
        HCGMaps.forgetContinuous.fst).prodMk HCGMaps.forgetContinuous.snd)⟩
  let i : C(HCG.Spec.kProd A I,HCG.Spec.kProd D I) :=
    ⟨fun z => forgetK.symm (up (forgetK z).1,(forgetK z).2),
      (HCGMaps.product D I).comp ((up.continuous.comp
        HCGMaps.forgetContinuous.fst).prodMk HCGMaps.forgetContinuous.snd)⟩
  obtain ⟨L,h0,h1⟩ := hp D (h.comp d) (f.comp down) (fun z => hf (down z))
  exact ⟨L.comp i,fun z => h0 (up z),fun z t => h1 (up z) t⟩

private structure Model (Z : Type u) [TopologicalSpace Z] where
  space : Type u
  [top : TopologicalSpace space]
  [cg : CompactlyGeneratedSpace space]
  j : C(Z,space)
  weak : IsWeakHomotopyEquivalence j
attribute [instance] Model.top Model.cg

section
variable [CWStructure Y] {y : Y} (P : ∀ n, Stage y 1 n)

/-- Replace successive composites by their mapping-path fibrations. The
constant-path inclusions give the required strict cone. -/
private lemma replaceTower (q : ∀ n, C((P (n+1)).space,(P n).space))
    (hq : ∀ n, (q n).comp (P (n+1)).i = (P n).i) :
    ∃ (T : Tower.{u}) (e : ∀ n, PointedMap (P n).space (T.E n) ((P n).i y) (T.x n)),
      (∀ n, IsWeakHomotopyEquivalence (e n).map) ∧
      (∀ n, (T.p n).map.comp ((e (n+1)).map.comp (P (n+1)).i) =
        (e n).map.comp (P n).i) ∧
      ∀ n, IsHurewiczFibration.{u,u,u} (T.p n).map := by
  let cg (n) := C1_6.cwGenerated (P n).space
  let init : Model (P 0).space :=
    { space := (P 0).space
      j := .id _
      weak := HWeakLaws.ofHomotopyInverse ⟨.id _,.refl _,.refl _⟩ }
  have step (n) (M : Model (P n).space) :
      ∃ N : Model (P (n+1)).space, ∃ p : C(N.space,M.space),
        IsHurewiczFibration.{u,u,u} p ∧ p.comp N.j = M.j.comp (q n) := by
    let g := M.j.comp (q n)
    obtain ⟨hc,hw⟩ := replacement g
    obtain ⟨_,hp,hh⟩ := HPathFib.endpoint g
    exact ⟨{ space := mappingPath g, j := ⟨_,hc⟩, weak := hw },
      ⟨_,hp⟩,hh,ContinuousMap.ext fun _ => rfl⟩
  let D : ∀ n, Model (P n).space := Nat.rec (motive := fun n => Model (P n).space) init fun n M => (step n M).choose
  let topD (n : ℕ) : TopologicalSpace (D n).space := (D n).top
  let cgD (n : ℕ) : CompactlyGeneratedSpace (D n).space := (D n).cg
  have link (n : ℕ) : ∃ p : C((D (n+1)).space,(D n).space),
      IsHurewiczFibration.{u,u,u} p ∧ p.comp (D (n+1)).j = (D n).j.comp (q n) :=
    (step n (D n)).choose_spec
  choose p hp eq using link
  have sq (n : ℕ) : (p n).comp ((D (n+1)).j.comp (P (n+1)).i) = (D n).j.comp (P n).i := by
    rw [← ContinuousMap.comp_assoc,eq,ContinuousMap.comp_assoc,hq]
  let T : Tower.{u} :=
    { E := fun n => (D n).space
      x := fun n => (D n).j ((P n).i y)
      p := fun n => ⟨p n,DFunLike.congr_fun (sq n) y⟩
      fib := fun n => small _ (hp n) }
  exact ⟨T,fun n => ⟨(D n).j,rfl⟩,fun n => (D n).weak,sq,hp⟩
end

open HObCo.Spec HTransport.Spec
private lemma move {a b : E} [PathConnectedSpace E] (n : ℕ)
    (h : Subsingleton (HigherPi (n+1) E a)) : Subsingleton (HigherPi (n+1) E b) := by
  obtain ⟨e,_,_⟩ := (C1_3.existence.1 E a b (PathConnectedSpace.somePath a b) n).1
  exact e.surjective.subsingleton

/-- Apply the fibration exact sequence at e, then pass to the generated
fiber and transport to every point of the base. -/
private lemma fiberGroups [CompactlyGeneratedSpace E] [CompactlyGeneratedSpace B]
    [PathConnectedSpace E] [PathConnectedSpace B] (p : C(E,B))
    (hp : IsHurewiczFibration.{u,u,u} p) (e : E) (r : ℕ) (y : Y)
    (hi : Truncated e (r+2)) (hb : Truncated (p e) (r+1))
    (lo : ∀ j, j < r+1 → Bijective (higherInduced j (C1_8.Spec.proj p e)))
    (label : HigherPi (r+2) E e ≃* HigherPi (r+2) Y y) :
    (∀ b, ConnectedThrough (HTransport.Spec.Fiber p b) (r+2)) ∧
    (∀ b j, r+1 < j → ∀ a : HTransport.Spec.Fiber p b, Subsingleton (HigherPi (j+1) _ a)) ∧
    ∃ a : HTransport.Spec.Fiber p (p e), Nonempty (M r a ≃+ M r y) := by
  obtain ⟨pc,van,⟨iso⟩⟩ := strict p (fun m => small p hp (Fin m → I)) e (r+1) hi hb lo
  obtain ⟨_,wk⟩ := HCGMaps.weak (C1_8.Spec.F p e)
  let z : HTransport.Spec.Fiber p (p e) := forgetK.symm (C1_8.Spec.pt p e)
  have pc' : PathConnectedSpace (HTransport.Spec.Fiber p (p e)) :=
    pathConnectedSpace_iff_zerothHomotopy.mpr
      ⟨⟨ZerothHomotopy.mk z⟩,wk.1.injective.subsingleton⟩
  have all (b : B) : PathConnectedSpace (HTransport.Spec.Fiber p b) ∧
      ∀ j, j ≠ r+1 → ∀ a : HTransport.Spec.Fiber p b, Subsingleton (HigherPi (j+1) _ a) := by
    let d := PathConnectedSpace.somePath (p e) b
    obtain ⟨ex,_,_,_,inv⟩ := HTransport.transport p hp
    obtain ⟨f,hf⟩ := ex d
    obtain ⟨g,hg⟩ := ex d.symm
    have w := HWeakLaws.ofHomotopyInverse (f := f) ⟨g,inv hf hg⟩
    have pc'' : PathConnectedSpace (HTransport.Spec.Fiber p b) :=
      pathConnectedSpace_iff_zerothHomotopy.mpr
        ⟨⟨ZerothHomotopy.mk (f z)⟩,w.1.2.subsingleton⟩
    refine ⟨pc'',fun j hj a => move (a := f z) j ?_⟩
    have vz : Subsingleton (HigherPi (j+1) _ z) :=
      ⟨fun x y => (wk.2 j z).1 ((van j hj).elim _ _)⟩
    exact (w.2 j z).2.subsingleton
  refine ⟨fun b => ⟨(all b).1,fun j hj => (all b).2 j (by omega)⟩,
    fun b j hj => (all b).2 j (by omega),z,?_⟩
  let l := (MulEquiv.ofBijective _ (wk.2 (r+1) z)).trans (iso.trans label)
  exact ⟨{ toFun := fun a => Additive.ofMul (l a.toMul)
           invFun := fun a => Additive.ofMul (l.symm a.toMul)
           left_inv := fun a => congrArg Additive.ofMul (l.symm_apply_apply a.toMul)
           right_inv := fun a => congrArg Additive.ofMul (l.apply_symm_apply a.toMul)
           map_add' := fun a b => congrArg Additive.ofMul (l.map_mul a.toMul b.toMul) }⟩

open CategoryTheory C3_10.Spec JointTopology.CellChains
open LocalSystems (relativeCoboundary RelativeCochain constant relativePull)
variable {p : C(E,B)} {f : C(X,B)} {r : ℕ} {A : Subcomplex X}

private def restrictSystem (D : System (ContinuousMap.id B) p r) (f : C(X,B)) :
    System f p r where
  T g := D.T (g.map f)
  unit x := D.unit (f x)
  comp g h := by
    have eq : (g.trans h).map f = (g.map f).trans (h.map f) :=
      (FundamentalGroupoid.map f).map_comp
        (FundamentalGroupoid.fromPath g) (FundamentalGroupoid.fromPath h)
    rw [eq]
    exact D.comp _ _
  computes g k hk := D.computes (g.map f.continuous) k hk

private def trivialize [SimplyConnectedSpace B] (D : System (ContinuousMap.id B) p r)
    (a : Points f p) {b : B} (z : HTransport.Spec.Fiber p b) {y : Y} (l : M r z ≃+ M r y) :
    coeff (restrictSystem D f) a ≅ constant (TopCat.of X) (ModuleCat.of ℤ (M r y)) := by
  let d (x : X) : PathClass (f x) b :=
    Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath _ _)
  let e (x : X) := (D.T (d x) (a x) z).trans l
  refine NatIso.ofComponents (fun x => (e x.as).toIntLinearEquiv.toModuleIso) ?_
  intro x t g
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  let h : PathClass (f x.as) (f t.as) := (show PathClass x.as t.as from g).map f
  change l (D.T (d t.as) (a t.as) z (D.T h (a x.as) (a t.as) v)) =
    l (D.T (d x.as) (a x.as) z v)
  have eq := D.comp h (d t.as) (a x.as) (a t.as) z
  rw [show h.trans (d t.as) = d x.as from Subsingleton.elim _ _] at eq
  rw [eq]
  rfl

/-- An isomorphism of systems preserves exactness of relative cochains. -/
private lemma transfer {L K : LocalSystems.integral.{u,w} X} (e : L ≅ K) (m : ℕ)
    (h : ∀ z : RelativeCochain (total A) K (m+1),
      relativeCoboundary (total A) K (m+1) z = 0 →
        ∃ t, relativeCoboundary (total A) K m t = z)
    (z : RelativeCochain (total A) L (m+1))
    (hz : relativeCoboundary (total A) L (m+1) z = 0) :
    ∃ t, relativeCoboundary (total A) L m t = z := by
  let P := total A
  let a : LocalSystems.pullback (𝟙 (TopCat.of X)) L ⟶ K :=
    (Compare.unitIso (X := TopCat.of X) L).inv ≫ e.hom
  let b : LocalSystems.pullback (𝟙 (TopCat.of X)) K ⟶ L :=
    (Compare.unitIso (X := TopCat.of X) K).inv ≫ e.inv
  let toK := relativePull (L := K) (K := L) (𝟙 P) a
  let toL := relativePull (L := L) (K := K) (𝟙 P) b
  have natK := ((Compare.pairs P K (m+1)).2 (Q := P) (B := L) (𝟙 P)).2 a
  have natL := ((Compare.pairs P L m).2 (Q := P) (B := K) (𝟙 P)).2 b
  have hK : relativeCoboundary P K (m+1) (toK (m+1) z) = 0 :=
    (natK.1 z).trans ((congrArg (toK (m+2)) hz).trans (map_zero _))
  obtain ⟨t,ht⟩ := h _ hK
  refine ⟨toL m t,?_⟩
  have eq := natL.1 t
  refine eq.trans ((congrArg (toL (m+1)) ht).trans ?_)
  apply Subtype.ext
  funext s
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    (e.hom_inv_id_app ⟨Top03Specs.LocalSingular.vertex s 0⟩)) (z.val s)

/-- Read exactness through the singular coordinates of the comparison model. -/
private lemma zeroClass {b : X} [CWStructure (HCover.Spec.Total b)]
    {R : HCellularCover.Lifted A b} {L : LocalSystems.integral.{u,w} X}
    (W : C3_7.Model R L) (m : ℕ)
    (h : ∀ z : RelativeCochain (total A) L (m+1),
      relativeCoboundary (total A) L (m+1) z = 0 →
        ∃ t, relativeCoboundary (total A) L m t = z) (α : W.co.homology (m+1)) :
    α = 0 := by
  obtain ⟨t,rfl⟩ := (ModuleCat.epi_iff_surjective (W.co.homologyπ (m+1))).mp inferInstance α
  let c := W.co.iCycles (m+1) t
  have hc : W.co.d (m+1) (m+2) c = 0 := by
    unfold c
    rw [← ModuleCat.comp_apply,HomologicalComplex.iCycles_d]
    rfl
  obtain ⟨a,ha⟩ := h (W.z (m+1) c) (by rw [← W.dz,hc,map_zero])
  apply (P202.CupProduct.shortComplex_homologyπ_eq_zero_iff ℤ (W.co.sc (m+1)) t).mpr
  change ∃ v, W.co.d ((ComplexShape.up ℕ).prev (m+1)) (m+1) v = c
  rw [ComplexShape.prev_eq' _ (show (ComplexShape.up ℕ).Rel m (m+1) from rfl)]
  refine ⟨(W.z m).symm a,(W.z (m+1)).injective ?_⟩
  rw [W.dz,LinearEquiv.apply_symm_apply,ha]

variable [CompactlyGeneratedSpace E] [CompactlyGeneratedSpace B]
/-- Use the system on the base itself so that simple connectivity gives
a trivialization even when the test complex has nontrivial loops. -/
private lemma primaryLift [ConnectedSpace X] [SimplyConnectedSpace B]
    (hp : IsHurewiczFibration.{u,u,u} p) (hc : ∀ b, ConnectedThrough (HTransport.Spec.Fiber p b) (r+2))
    {b : B} (z : HTransport.Spec.Fiber p b) {y : Y} (l : M r z ≃+ M r y) (hv : Spec.Vanishing A y)
    (s : LiftOn f p A.carrier) :
    ∃ t : LiftOn f p (stage A (r+4)), Extends s t := by
  obtain ⟨D⟩ := HObCo.system (ContinuousMap.id B) hp hc
  let L := restrictSystem D f
  obtain ⟨_,⟨a⟩,⟨Q⟩,⟨o⟩,H⟩ := C3_10.primary f p hp r hc
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨⟨cw,⟨R⟩⟩,hw⟩ := H L a A x
  obtain ⟨W,hW⟩ := hw R
  obtain ⟨α,_,criterion⟩ := (hW Q o).2.2.2.2 s
  exact criterion.mp (zeroClass W (r+2) (transfer (trivialize D a z l) _ (hv r)) α)

open P202.Topology.HomotopyExtension P202.Topology.DiskBoundaryFilling
/-- Above the primary obstruction degree every transported sphere bounds.
Continuity of the resulting lift is tested on characteristic disks. -/
private lemma completeLift (hp : IsHurewiczFibration.{u,u,u} p)
    (hi : ∀ b j, r+1 < j → ∀ a : HTransport.Spec.Fiber p b, Subsingleton (HigherPi (j+1) _ a))
    (s : LiftOn f p A.carrier) (t : LiftOn f p (stage A (r+4))) (ht : Extends s t) :
    ∃ g : C(X,E), (∀ x, p (g x) = f x) ∧ ∀ z : A, g z.val = s.map z := by
  let S (n) := stage A (r+4+n)
  have step (n : ℕ) (v : LiftOn f p (S n)) :
      ∃ w : LiftOn f p (S (n+1)), Extends v w := by
    apply (HObCo.step (m := r+4+n) (A := A) v).mpr
    intro c
    obtain ⟨k,_,hk⟩ := HObCo.cellCriterion hp v c
    apply hk.mpr
    have bound (m : ℕ) (hm : r+4 ≤ m) (b : B)
        (k : C(↥(Sphere m),HTransport.Spec.Fiber p b)) : HObCo.Bounds k := by
      match m with
      | 0 | 1 => omega
      | j+2 =>
        rw [HObCo.bounds_iff (cubeSpherePresentation j)]
        exact (hi b j (by omega) _).elim _ _
    exact bound _ (Nat.le_add_right _ _) _ k
  let seq : ∀ n, LiftOn f p (S n) := Nat.rec (motive := fun n => LiftOn f p (S n)) t fun n v => (step n v).choose
  have mono : Monotone S := fun _ _ h _ hx =>
    hx.imp_right (fun hz => HomotopyExtension.skeletonLT_mono (Nat.add_le_add_left h _) hz)
  have agree {i j : ℕ} (h : i ≤ j) (x : X) (hx : x ∈ S i) :
      (seq i).map ⟨x,hx⟩ = (seq j).map ⟨x,mono h hx⟩ := by
    induction j,h using Nat.le_induction with
    | base => rfl
    | succ j h ih => exact ih.trans ((step j (seq j)).choose_spec _ _ rfl)
  choose n hn using (mem_some_skeleton (X := X))
  have mem (x : X) : x ∈ S (n x) :=
    Or.inr (HomotopyExtension.skeletonLT_mono (Nat.le_add_left _ _) (hn x))
  let g (x : X) := (seq (n x)).map ⟨x,mem x⟩
  have eq (i) (x : S i) : (seq i).map x = g x.val :=
    (agree (le_max_left i (n x.val)) x.val x.property).trans
      (agree (le_max_right i (n x.val)) x.val (mem x.val)).symm
  refine ⟨⟨g,(continuityTest g).mpr ?_⟩,fun x => (seq (n x)).over ⟨x,mem x⟩,
    fun z => ((ht z ⟨z.val,Or.inl z.property⟩ rfl).trans
      (eq 0 ⟨z.val,Or.inl z.property⟩)).symm⟩
  intro i c
  let d : Disk i → S (i+1) := fun a => ⟨characteristic X i c a, Or.inr
    (HomotopyExtension.skeletonLT_mono (Nat.le_add_left _ _) (diskToSkeleton X CWStructure.boundary_lands i c a).property)⟩
  have hd : Continuous d := (characteristic X i c).continuous.subtype_mk _
  exact ((seq (i+1)).map.continuous.comp hd).congr fun a => eq _ (d a)

private lemma liftStep [ConnectedSpace X] [PathConnectedSpace E] [PathConnectedSpace B]
    (hp : IsHurewiczFibration.{u,u,u} p) (e : E) (r : ℕ) {y : Y}
    (hy : Subsingleton (HigherPi 1 B (p e)))
    (hi : Truncated e (r+2)) (hb : Truncated (p e) (r+1))
    (lo : ∀ j, j < r+1 → Bijective (higherInduced j (C1_8.Spec.proj p e)))
    (label : HigherPi (r+2) E e ≃* HigherPi (r+2) Y y)
    (hv : Spec.Vanishing A y) (s : LiftOn f p A.carrier) :
    ∃ g : C(X,E), (∀ x, p (g x) = f x) ∧ ∀ z : A, g z.val = s.map z := by
  have sc : SimplyConnectedSpace B := HObCo.simply (r := 0)
    ⟨inferInstance,fun j hj b => by
      obtain rfl : j = 0 := by omega
      exact move 0 hy⟩
  obtain ⟨hc,van,z,⟨l⟩⟩ := fiberGroups p hp e r y hi hb lo label
  obtain ⟨t,ht⟩ := primaryLift hp hc z l hv s
  exact completeLift hp van s t ht

private lemma bond {a : E} {b : B} (g : PointedMap E B a b)
    (j : ℕ) (h : Bijective (higherInduced j g)) :
    Bijective (higherInduced j (C1_8.Spec.proj g.map a)) := by
  rcases g with ⟨g,rfl⟩
  exact h

/-- Iterate from stage one, project to stage zero and use the generated
topology on the space of compatible threads. -/
private lemma assemble (T : Tower.{u}) (c : C(Y,T.Limit)) (a : C(A,Y))
    (start : C(X,T.E 1)) (hs : ∀ z : A, start z.val = (T.proj 1).map (c (a z)))
    (step : ∀ n : ℕ, ∀ g : C(X,T.E (n+1)),
      (∀ z : A, g z.val = (T.proj (n+1)).map (c (a z))) →
      ∃ h : C(X,T.E (n+2)), (∀ x, (T.p (n+1)).map (h x) = g x) ∧
        ∀ z : A, h z.val = (T.proj (n+2)).map (c (a z))) :
    ∃ h : C(X,T.Limit), ∀ z : A, h z.val = c (a z) := by
  let S (n : ℕ) := {g : C(X,T.E n) // ∀ z : A, g z.val = (T.proj n).map (c (a z))}
  have next (n : ℕ) (g : S (n+1)) :
      ∃ h : S (n+2), ∀ x, (T.p (n+1)).map (h.val x) = g.val x := by
    obtain ⟨h,hh,ha⟩ := step n g.val g.property
    exact ⟨⟨h,ha⟩,hh⟩
  let seq : ∀ n, S (n+1) := Nat.rec (motive := fun n => S (n+1)) ⟨start,hs⟩ fun n g => (next n g).choose
  let F : ∀ n, S n
    | 0 => ⟨(T.p 0).map.comp start,fun z =>
        (congrArg (T.p 0).map (hs z)).trans ((forgetK (c (a z))).property 0)⟩
    | n+1 => seq n
  have compat (n) (x : X) : (T.p n).map ((F (n+1)).val x) = (F n).val x := by
    cases n with
    | zero => rfl
    | succ n => exact (next n (seq n)).choose_spec x
  let g : C(X,T.Threads) := ⟨fun x => ⟨fun n => (F n).val x,fun n => compat n x⟩,
    (continuous_pi fun n => (F n).val.continuous).subtype_mk _⟩
  exact ⟨⟨_,kcontinuous g⟩,fun z => C3_13.project_ext T (fun n => (F n).property z)⟩

theorem extension : Spec.extension.{u,w} := by
  intro Y _ _ _ y hy
  have sy : Subsingleton (HigherPi 1 Y y) := (higherPiOneEquiv y).injective.subsingleton
  obtain ⟨P,q,hq⟩ := HTrunc.tower Y y hy 1 (.inr ⟨rfl,sy⟩)
  obtain ⟨T,e,wk,comm,hp⟩ := replaceTower P q (fun n => (hq n).2)
  obtain ⟨c,proj,w⟩ := C3_14.recovery Y y 1 P T e wk comm
  refine ⟨P,T,e,c,wk,proj,w,?_⟩
  intro X _ _ _ A _ hv a
  have paths (n) : PathConnectedSpace (T.E n) := pathConnectedSpace_iff_zerothHomotopy.mpr
    ⟨⟨ZerothHomotopy.mk (T.x n)⟩,(wk n).1.2.subsingleton⟩
  let i (n) : PointedMap Y (T.E n) y (T.x n) :=
    (e n).comp ⟨(P n).i,rfl⟩
  have low (n j) (hj : j+1 ≤ n) : Bijective (higherInduced j (i n)) := by
    unfold i
    rw [higherInduced_comp,MonoidHom.coe_comp]
    exact (weak_induced _ (wk n) j).comp ((P n).low j hj)
  have high (n) : Truncated (T.x n) n := by
    intro j hj
    have := (P n).high j hj
    exact (weak_induced (e n) (wk n) j).2.subsingleton
  apply assemble T c.map a (ContinuousMap.const X (T.x 1))
  · intro z
    have := (P 1).point le_rfl
    exact (e 1).point.symm.trans ((congrArg (e 1).map
      (Subsingleton.elim ((P 1).i y) ((P 1).i (a z)))).trans
        (DFunLike.congr_fun (proj 1) (a z)).symm)
  intro r g hg
  let s : LiftOn g (T.p (r+1)).map A.carrier :=
    ⟨(T.proj (r+2)).map.comp (c.map.comp a),
      fun z => ((forgetK (c.map (a z))).property (r+1)).trans (hg z).symm⟩
  refine liftStep (hp (r+1)) (T.x (r+2)) r ?_ (high _) ?_ ?_
    (MulEquiv.ofBijective _ (low (r+2) (r+1) le_rfl)).symm hv s
  · rw [(T.p (r+1)).point]
    exact (low (r+1) 0 (by omega)).2.subsingleton
  · rw [(T.p (r+1)).point]
    exact high _
  · intro j hj
    apply bond (T.p (r+1))
    apply ((low (r+2) j (by omega)).of_comp_iff _).mp
    rw [induced_square j (i (r+2)) (T.p (r+1)) (i (r+1)) (comm (r+1))]
    exact low _ _ hj

end JointTopology.Homotopy.HLocalStage
