import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ConnectiveK
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.DiagonalRing
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.KuStableProduct
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.PermutationRestriction
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.BottDiagonalMap
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableModels

noncomputable section
open CategoryTheory CategoryTheory.Limits JointGeometry.Spectra.Specs JointGeometry.CWReplacement.Specs
open scoped Simplicial unitInterval OnePoint
namespace IndexGeometry.TOP05.BottDiagonalMap
open ConvolutionSpec OrthogonalSpec PermutationSpec SymmetricSpec DiagonalSpec CentralSpec
open BottDiagonalMapSpec (Model A)
set_option maxHeartbeats 1000000
section
/-- Uncurrying appends the outermost coordinate first. -/
def insertTimes (d n : ℕ) (z : Fin (d+2) → I) : (Fin n → I) → (Fin (d+n+2) → I) := by
  induction n with
  | zero => exact fun _ => z
  | succ n ih => exact fun s => Fin.snoc (ih (fun i => s i.succ)) (s 0)

lemma expand_apply (d n : ℕ) (Y : BasedSpace.{0}) (a : CubicalLoop (d+2) (iter n Y))
    (z : Fin (d+2) → I) (s : Fin n → I) :
    expandCube d n Y a (insertTimes d n z s) = run n Y (a z) s := by
  induction n generalizing Y with
  | zero => rfl
  | succ n ih =>
    let t := insertTimes d n z (fun i => s i.succ)
    change asPath (expandCube d n (loops Y) a (Fin.init (Fin.snoc t (s 0) : Fin (d+n+2+1) → I)))
      ((Fin.snoc t (s 0) : Fin (d+n+2+1) → I) (Fin.last (d+n+2))) = _
    rw [Fin.init_snoc,Fin.snoc_last]
    exact congrArg (fun v : loops Y => asPath v (s 0)) (ih (loops Y) a (fun i => s i.succ))

lemma insertTimes_surjective (d n : ℕ) (v : Fin (d+n+2) → I) :
    ∃ z s, insertTimes d n z s = v := by
  induction n with
  | zero => exact ⟨v,Fin.elim0,rfl⟩
  | succ n ih =>
    obtain ⟨z,s,e⟩ := ih (Fin.init v)
    refine ⟨z,Fin.cons (v (Fin.last _)) s,?_⟩
    change Fin.snoc (insertTimes d n z (fun i =>
        (Fin.cons (v (Fin.last _)) s : Fin (n+1) → I) i.succ))
      ((Fin.cons (v (Fin.last _)) s : Fin (n+1) → I) 0) = v
    simp only [Fin.cons_succ,Fin.cons_zero,e,Fin.snoc_init_self]

def indexedCube {A : Sp.{0}} {k d : ℕ} (w : BasedMap (topLevel (U.obj A) k) (space A k))
    (a : CubicalLoop (d+2) (topLevel (U.obj A) k)) :=
  expandCube d (k*3) (A.val.level (k+k)) (mapLoop w a)

def blockTimes {d k : ℕ} (z : Fin (d+2) → I) (s : Blocks k) :=
  insertTimes d (k*3) z (fun i => s (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)

lemma blockTimes_surjective (d k : ℕ) (v : Fin (d+k*3+2) → I) :
    ∃ z, ∃ s : Blocks k, blockTimes (d := d) z s = v := by
  obtain ⟨z,s,e⟩ := insertTimes_surjective d (k*3) v
  refine ⟨z,fun i j => s (finProdFinEquiv (i,j)),?_⟩
  simpa only [blockTimes, Prod.mk.eta,Equiv.apply_symm_apply] using e
abbrev Cb (d : ℕ) := Fin d → I
abbrev rim (d : ℕ) := _root_.Cube.boundary (Fin d)
abbrev Cl (X : BasedSpace.{0}) (d : ℕ) := Spaces.pi d X

variable {i j k n : ℕ} {X Y Z : BasedSpace.{0}}

/-- A cube parametrization remembering precisely which points lie on its boundary. -/
structure Chart (S : Type) [TopologicalSpace S] (B : S → Prop) (n : ℕ) where
  f : S → Cb n
  cont : Continuous f
  bij : Function.Bijective f
  edge : ∀ s, f s ∈ rim n ↔ B s

variable {S : Type} [TopologicalSpace S] {B : S → Prop}

def Chart.homeo [CompactSpace S] (c : Chart S B n) : S ≃ₜ Cb n :=
  (Equiv.ofBijective _ c.bij).toHomeomorphOfContinuousClosed c.cont c.cont.isClosedMap

structure Change (X Y : BasedSpace.{0}) where
  e : X ≃ₜ Y
  pt : e X.point = Y.point

def Change.symm (c : Change X Y) : Change Y X := ⟨c.e.symm,c.e.symm_apply_eq.mpr c.pt.symm⟩

structure Reparam (i j : ℕ) where
  e : Cb i ≃ₜ Cb j
  edge : ∀ z, e z ∈ rim j ↔ z ∈ rim i

def Reparam.symm (c : Reparam i j) : Reparam j i :=
  ⟨c.e.symm,fun z => by simpa using (c.edge (c.e.symm z)).symm⟩


def Chart.between [CompactSpace S] (a : Chart S B i) (b : Chart S B j) : Reparam i j where
  e := a.homeo.symm.trans b.homeo
  edge := by
    intro z
    obtain ⟨s,rfl⟩ := a.homeo.surjective z
    rw [Homeomorph.trans_apply,Homeomorph.symm_apply_apply]
    exact (b.edge s).trans (a.edge s).symm

def reparam (r : Reparam i j) (c : Change X Y) (g : CubicalLoop i X) : CubicalLoop j Y :=
  ⟨⟨fun z => c.e (g (r.e.symm z)),
    c.e.continuous.comp (g.val.continuous.comp r.e.symm.continuous)⟩,fun z h =>
    (congrArg c.e (GenLoop.boundary g _ ((r.symm.edge z).mpr h))).trans c.pt⟩

lemma reparam_hom (r : Reparam i j) (c : Change X Y) {g h : CubicalLoop i X}
    (a : GenLoop.Homotopic g h) : GenLoop.Homotopic (reparam r c g) (reparam r c h) := by
  obtain ⟨F⟩ := a
  refine ⟨⟨⟨⟨fun z => c.e (F (z.1,r.e.symm z.2)),?_⟩,?_,?_⟩,?_⟩⟩
  · exact c.e.continuous.comp (F.continuous.comp
      (continuous_fst.prodMk (r.e.symm.continuous.comp continuous_snd)))
  · exact fun z => congrArg c.e (F.apply_zero _)
  · exact fun z => congrArg c.e (F.apply_one _)
  · exact fun t z hz => congrArg c.e (F.eq_fst t ((r.symm.edge z).mpr hz))

def transport (r : Reparam i j) (c : Change X Y) : Cl X i ≃ Cl Y j where
  toFun := Quotient.map (reparam r c) (fun _ _ => reparam_hom r c)
  invFun := Quotient.map (reparam r.symm c.symm) (fun _ _ => reparam_hom _ _)
  left_inv := by
    intro x
    refine Quotient.inductionOn x fun g => congrArg Quotient.mk' (GenLoop.ext _ _ fun z => ?_)
    change c.e.symm (c.e (g (r.e.symm (r.e z)))) = g z
    simp
  right_inv := by
    intro x
    refine Quotient.inductionOn x fun g => congrArg Quotient.mk' (GenLoop.ext _ _ fun z => ?_)
    change c.e (c.e.symm (g (r.e (r.e.symm z)))) = g z
    simp

lemma reparam_between [CompactSpace S] (a : Chart S B i) (b : Chart S B j)
    (c : Change X Y) (g : CubicalLoop i X) (s : S) :
    reparam (a.between b) c g (b.f s) = c.e (g (a.f s)) := by
  change c.e (g (a.homeo (b.homeo.symm (b.homeo s)))) = _
  rw [Homeomorph.symm_apply_apply]
  rfl


def endTime (u : I) := u = 0 ∨ u = 1
def joinRim (i j : ℕ) (x : Cb i × Cb j) := x.1 ∈ rim i ∨ x.2 ∈ rim j

abbrev sn (x : Cb i) (t : I) : Cb (i+1) := Fin.snoc x t
lemma sn_inj {x y : Cb i} {s t : I} (h : sn x s = sn y t) : x = y ∧ s = t :=
  Fin.snoc_injective2 h

lemma sn_cont {x : S → Cb i} {u : S → I} (hx : Continuous x) (hu : Continuous u) :
    Continuous (fun z => sn (x z) (u z)) := by
  apply continuous_pi
  intro j
  cases j using Fin.lastCases with
  | last => simpa only [sn,Fin.snoc_last]
  | cast j => simpa only [sn,Fin.snoc_castSucc,Function.comp_def] using (continuous_apply j).comp hx

lemma sn_rim (x : Cb i) (u : I) :
    sn x u ∈ rim _ ↔ x ∈ rim _ ∨ endTime u := by
  constructor
  · rintro ⟨j,h⟩
    cases j using Fin.lastCases with
    | last => exact .inr (by simpa [sn,endTime] using h)
    | cast j => exact .inl ⟨j,by simpa [sn] using h⟩
  · rintro (⟨j,h⟩|h)
    · exact ⟨j.castSucc,by simpa [sn] using h⟩
    · exact ⟨Fin.last _,by simpa [sn,endTime] using h⟩

lemma app_rim (x : Cb i) (y : Cb j) :
    Fin.append x y ∈ rim (i+j) ↔ x ∈ rim i ∨ y ∈ rim j := by
  constructor
  · rintro ⟨k,h⟩
    cases k using Fin.addCases with
    | left l => exact .inl ⟨l,by simpa using h⟩
    | right l => exact .inr ⟨l,by simpa using h⟩
  · rintro (⟨l,h⟩|⟨l,h⟩)
    · exact ⟨Fin.castAdd j l,by simpa using h⟩
    · exact ⟨Fin.natAdd i l,by simpa using h⟩

abbrev Split (i j n : ℕ) := Chart (Cb i × Cb j) (joinRim i j) n

def crossChart (i j : ℕ) : Split (i+1) (j+1) (i+j+2) where
  f z := sn (sn (Fin.append (Fin.init z.1) (Fin.init z.2)) (z.2 (Fin.last _))) (z.1 (Fin.last _))
  cont := by
    apply sn_cont _ (by fun_prop)
    apply sn_cont _ (by fun_prop)
    apply continuous_pi
    intro a
    cases a using Fin.addCases <;> simp [Fin.init] <;> fun_prop
  bij := by
    constructor
    · rintro ⟨x,y⟩ ⟨x',y'⟩ h
      obtain ⟨h,s⟩ := sn_inj h
      obtain ⟨h,t⟩ := sn_inj h
      have e : Fin.init x = Fin.init x' := funext fun l => by simpa using congrFun h (Fin.castAdd j l)
      have f : Fin.init y = Fin.init y' := funext fun l => by simpa using congrFun h (Fin.natAdd i l)
      dsimp only at s t
      apply Prod.ext
      · exact (Fin.snoc_init_self x).symm.trans (by rw [e,s,Fin.snoc_init_self])
      · exact (Fin.snoc_init_self y).symm.trans (by rw [f,t,Fin.snoc_init_self])
    · intro z
      cases z using Fin.snocCases with | _ w s =>
      cases w using Fin.snocCases with | _ u t =>
      refine ⟨⟨sn (fun l => u (Fin.castAdd j l)) s,sn (fun l => u (Fin.natAdd i l)) t⟩,?_⟩
      simp only [sn,Fin.snoc_last,Fin.init_snoc,Fin.append_castAdd_natAdd]
  edge := by
    rintro ⟨x,y⟩
    cases x using Fin.snocCases
    cases y using Fin.snocCases
    simp only [joinRim,Fin.snoc_last,Fin.init_snoc,sn_rim]
    simp only [app_rim]
    tauto

def raiseChart (c : Split i j n) : Split (i+1) j (n+1) where
  f z := sn (c.f (Fin.init z.1,z.2)) (z.1 (Fin.last _))
  cont := sn_cont (c.cont.comp (by unfold Fin.init; fun_prop)) (by fun_prop)
  bij := by
    constructor
    · rintro ⟨x,y⟩ ⟨x',y'⟩ h
      obtain ⟨e,t⟩ := sn_inj h
      obtain ⟨a,b⟩ := Prod.mk.inj (c.bij.1 e)
      dsimp only at a b t
      exact Prod.ext ((Fin.snoc_init_self x).symm.trans (by rw [a,t,Fin.snoc_init_self])) b
    · intro x
      cases x using Fin.snocCases with | _ z t =>
      obtain ⟨⟨a,b⟩,rfl⟩ := c.bij.2 z
      exact ⟨(sn a t,b),by simp [sn]⟩
  edge := by
    rintro ⟨x,y⟩
    cases x using Fin.snocCases
    simp only [Fin.init_snoc,Fin.snoc_last,sn_rim,c.edge,joinRim]
    tauto
variable {d n k : ℕ}

lemma rim_tail (z : Cb (n+1)) :
    z ∈ rim _ ↔ (fun i : Fin n => z i.succ) ∈ rim _ ∨ endTime (z 0) := by
  constructor
  · rintro ⟨i,h⟩
    cases i using Fin.cases with
    | zero => exact .inr h
    | succ j => exact .inl ⟨j,h⟩
  · rintro (⟨j,h⟩|h)
    · exact ⟨j.succ,h⟩
    · exact ⟨0,h⟩

lemma insert_cont (d n : ℕ) :
    Continuous (fun z : Cb (d+2) × Cb n => insertTimes d n z.1 z.2) := by
  induction n with
  | zero => exact continuous_fst
  | succ n ih =>
    exact sn_cont (ih.comp (show Continuous (fun z : Cb (d+2) × Cb (n+1) =>
      (z.1,fun i : Fin n => z.2 i.succ)) by fun_prop)) (by fun_prop)

lemma insert_inj {x y : Cb (d+2)} {s t : Cb n}
    (h : insertTimes d n x s = insertTimes d n y t) : x = y ∧ s = t := by
  induction n with
  | zero => exact ⟨h,Subsingleton.elim ..⟩
  | succ n ih =>
    obtain ⟨a,b⟩ := sn_inj (i := d+n+2)
      (x := insertTimes d n x (fun i => s i.succ))
      (y := insertTimes d n y (fun i => t i.succ)) (s := s 0) (t := t 0) h
    obtain ⟨rfl,e⟩ := ih a
    refine ⟨rfl,funext ?_⟩
    intro i
    cases i using Fin.cases with
    | zero => exact b
    | succ j => exact congrFun e j

lemma insert_rim (x : Cb (d+2)) (s : Cb n) :
    insertTimes d n x s ∈ rim _ ↔ x ∈ rim _ ∨ s ∈ rim _ := by
  induction n with
  | zero =>
    have a : s ∉ rim 0 := fun h => Fin.elim0 h.choose
    exact (or_iff_left a).symm
  | succ n ih =>
    change sn (insertTimes d n x (fun i => s i.succ)) (s 0) ∈ rim _ ↔ _
    rw [sn_rim,ih,rim_tail s,or_assoc]

def blockRim (s : Blocks k) : Prop := ∃ i, s i ∈ rim 3

lemma block_cont (d k : ℕ) :
    Continuous (fun z : Cb (d+2) × Blocks k => blockTimes z.1 z.2) :=
  (insert_cont d (k*3)).comp (show Continuous (fun z : Cb (d+2) × Blocks k =>
    (z.1,fun i : Fin (k*3) => z.2 (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)) by fun_prop)

lemma block_inj {x y : Cb (d+2)} {s t : Blocks k}
    (h : blockTimes x s = blockTimes y t) : x = y ∧ s = t := by
  obtain ⟨e,a⟩ := insert_inj h
  refine ⟨e,?_⟩
  funext i j
  simpa only [Equiv.symm_apply_apply] using congrFun a (finProdFinEquiv (i,j))

lemma block_rim (x : Cb (d+2)) (s : Blocks k) :
    blockTimes x s ∈ rim _ ↔ x ∈ rim _ ∨ blockRim s := by
  rw [blockTimes,insert_rim]
  apply or_congr_right
  constructor
  · rintro ⟨i,h⟩
    exact ⟨_,_,h⟩
  · rintro ⟨i,j,h⟩
    exact ⟨finProdFinEquiv (i,j),by simpa only [Equiv.symm_apply_apply]⟩

def border {d : ℕ} (z : Cb (d+2) × Blocks 2) := z.1 ∈ rim _ ∨ blockRim z.2

def output (d : ℕ) : Chart (Cb (d+2) × Blocks 2) border (d+6+2) where
  f z := blockTimes z.1 z.2
  cont := block_cont d 2
  bij := by
    constructor
    · intro x y h
      exact Prod.ext (block_inj h).1 (block_inj h).2
    · intro z
      obtain ⟨x,s,h⟩ := blockTimes_surjective d 2 z
      exact ⟨(x,s),h⟩
  edge z := block_rim z.1 z.2

def input {p q : ℕ} (a : Split (d+2) 3 p) (b : Split p 3 q) :
    Chart (Cb (d+2) × Blocks 2) border q where
  f z := b.f (a.f (z.1,z.2 0),z.2 1)
  cont := b.cont.comp ((a.cont.comp (by fun_prop)).prodMk (by fun_prop))
  bij := by
    constructor
    · rintro ⟨x,s⟩ ⟨y,t⟩ h
      obtain ⟨e,f⟩ := Prod.mk.inj (b.bij.1 h)
      obtain ⟨g,h⟩ := Prod.mk.inj (a.bij.1 e)
      exact Prod.ext g (funext fun i => by fin_cases i; exact h; exact f)
    · intro z
      obtain ⟨⟨x,u⟩,rfl⟩ := b.bij.2 z
      obtain ⟨⟨y,t⟩,rfl⟩ := a.bij.2 x
      exact ⟨(y,![t,u]),rfl⟩
  edge := by
    rintro ⟨x,s⟩
    simp only [b.edge,joinRim,a.edge,border,blockRim,Fin.exists_fin_two,or_assoc]
end
open JointGeometry.CWReplacement JointGeometry.StableModels
open private basedPiMap_bijective_of_weakEquivalence from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableModels
def unloop (Y : BasedSpace.{0}) (d : ℕ) :
    Spaces.pi (d+2) (loops Y) ≃* Spaces.pi (d+1+2) Y := by
  let f := (piMap (evaluateLoop Y) (d+1)).comp (suspendPi (loops Y) d)
  have h : (fun x => f x) = ⇑(loopPiEquiv Y (d+2)) := by
    funext x
    refine Quotient.inductionOn x fun a => ?_
    exact congrArg Quotient.mk' (GenLoop.ext _ _ fun _ => rfl)
  refine MulEquiv.ofBijective f ?_
  change Function.Bijective (fun x => f x)
  rw [h]
  exact Equiv.bijective _

def unloopMany (n : ℕ) (Y : BasedSpace.{0}) (d : ℕ) :
    Spaces.pi (d+2) (iter n Y) ≃* Spaces.pi (d+n+2) Y := by
  induction n generalizing Y with
  | zero => exact MulEquiv.refl _
  | succ n ih => exact (ih (loops Y)).trans (unloop Y (d+n))

lemma unloop_cube (n d : ℕ) (Y : BasedSpace.{0}) (a : CubicalLoop (d+2) (iter n Y)) :
    unloopMany n Y d (Quotient.mk' a) = Quotient.mk' (expandCube d n Y a) := by
  induction n generalizing Y with
  | zero => rfl
  | succ n ih =>
    exact congrArg (unloop Y (d+n)) (ih (loops Y) a)

open ConfigurationSpec ConnectiveSpec
open KTheoryFoundations.Topology
open private realizationChart from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization
variable (M : Model)

def back (k : ℕ) : BasedMap (M.Z.obj.stage k) (topLevel (model M.a M.v) k) :=
  ⟨⟨_, (M.chart k).symm.continuous⟩,(M.chart k).symm_apply_eq.mpr (M.pt k).symm⟩

lemma expand_bij (d : ℕ) :
    Function.Bijective (fun x : Spaces.pi (d+2) (M.Z.obj.stage 2) =>
      unloopMany 6 (level 4) d (piMap (M.w 2) d (piMap (back M 2) d x))) := by
  have hb : P202Specs.Topology.IsWeakHomotopyEquivalence (back M 2).hom :=
    P202.Topology.homeomorph_weakHomotopyEquivalence (M.chart 2).symm
  exact (unloopMany 6 (level 4) d).bijective.comp
    ((basedPiMap_bijective_of_weakEquivalence (M.w 2) (M.computes 2 (by decide)).1 (d+2)).comp
      (basedPiMap_bijective_of_weakEquivalence (back M 2) hb (d+2)))

section
open BottDiagonalMapSpec (P)
/-- Level two appears in every nonnegative stable diagram, including degree zero. -/
lemma stable_iso (h : M.Y ⟶ spectrum M.a M.v)
    (hw : ∀ k, P202Specs.Topology.IsWeakHomotopyEquivalence (h.hom.level k).hom)
    (hj : ∀ d, Function.Bijective (piMap (M.j.hom.level 2) d))
    (hs : ∀ j i, 0 < tailStart j + i →
      IsIso (colimit.ι (stablePiDiagram (spectrum M.a M.v).obj j) i))
    (n : ℕ) : IsIso ((P n).map M.j) := by
  let i := 2 - tailStart n
  have hk : tailStart n + i = 2 := by unfold i tailStart; omega
  have hd : excessDegree n + i = n := by unfold i tailStart excessDegree; omega
  have hh : IsIso ((P n).map h) :=
    JointGeometry.CWReplacement.Cellular.stableEquivalence_of_level_weakEquivalence h.hom hw n
  have hi : IsIso ((stablePiNatTrans h.hom n).app i) := by
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    exact basedPiMap_bijective_of_weakEquivalence _ (hw _) _
  have ht := hs n i (by omega)
  have hy : IsIso (colimit.ι (stablePiDiagram M.Y.obj n) i) := by
    change IsIso (colimMap (stablePiNatTrans h.hom n)) at hh
    exact IsIso.of_isIso_fac_right (ι_colimMap (stablePiNatTrans h.hom n) i)
  have hz := M.inclusions n i (by omega)
  have hj' : IsIso ((stablePiNatTrans M.j.hom n).app i) := by
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    have H : Function.Bijective (piMap (M.j.hom.level (tailStart n + i)) (excessDegree n + i)) := by
      rw [hk,hd]
      exact hj n
    exact H
  exact @IsIso.of_isIso_fac_left _ _ _ _ _ _ _ _ hy (IsIso.comp_isIso' hj' hz) (ι_colimMap (stablePiNatTrans M.j.hom n) i)

/-- Transport the polynomial coordinates through the two actual isomorphisms. -/
lemma normalize (h : M.Y ⟶ spectrum M.a M.v)
    (hh : ∀ d, IsIso ((P d).map h))
    (hj : ∀ n : ℕ, IsIso ((P n).map M.j))
    (he : ∀ k q (y : ((model M.a M.v).level k).obj.obj q) (t : PermutationSpec.D q),
      h.hom.level k (M.e k (realizationChart y t)) = ev (A := level k) y t) :
    BottDiagonalMapSpec.MapCalculation M := by
  refine ⟨h,he,hh,?_,?_⟩
  · intro d hd
    have : Subsingleton ((P d).obj (spectrum M.a M.v)) := M.negative d hd
    have : Subsingleton ((P d).obj M.Y) :=
      ((ConcreteCategory.isIso_iff_bijective _).mp (hh d)).1.subsingleton
    refine ⟨inferInstance,?_⟩
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro x
    rw [Subsingleton.elim x 0, map_zero,map_zero]
  intro n
  let e := inv ((P n).map M.j) ≫ (P n).map h
  have hb := (ConcreteCategory.isIso_iff_bijective e).mp (by unfold e; infer_instance)
  refine ⟨hj n,(M.c n).comp e.hom,(M.coeff n).1.comp hb.1,?_,?_⟩
  · intro z
    rw [← (M.coeff n).2]
    exact ⟨fun ⟨x,hx⟩ => ⟨e x,hx⟩,fun ⟨x,hx⟩ => by
      obtain ⟨y,rfl⟩ := hb.2 x
      exact ⟨y,hx⟩⟩
  · intro y
    change M.c n (((P n).map M.j ≫ e) y) = _
    rw [show (P n).map M.j ≫ e = (P n).map h by unfold e; simp]
end

open PermutationRestriction

def evalLevel (k : ℕ) : BasedMap (M.Y.obj.stage k) (level k) where
  hom := (Realize.counitLevel (level k)).hom.comp ⟨_, (M.e k).symm.continuous⟩
  point_eq := by
    change Realize.counitLevel _ ((M.e k).symm _) = _
    rw [← M.ept,Homeomorph.symm_apply_apply]
    exact (Realize.counitLevel (level k)).point_eq

lemma eval_chart (k : ℕ) (q : Deg) (y : ((model M.a M.v).level k).obj.obj q)
    (t : PermutationSpec.D q) :
    evalLevel M k (M.e k (realizationChart y t)) = ev (A := level k) y t := by
  change Realize.counitLevel _ ((M.e k).symm (M.e k _)) = _
  rw [Homeomorph.symm_apply_apply]
  exact Realize.counit_chart _ _ _

lemma cover (k : ℕ) (z : M.Y.obj.stage k) (s : I) :
    ∃ (q : Deg) (y : ((model M.a M.v).level k).obj.obj q) (t : PermutationSpec.D q) (e : Edge q),
      M.e k (realizationChart y t) = z ∧ time e t = s := by
  obtain ⟨q,y,t,e,h,h'⟩ := Realize.cover (model M.a M.v) k ((M.e k).symm z) s
  exact ⟨q,y,t,e,(congrArg (M.e k) h).trans ((M.e k).apply_symm_apply z),h'⟩

def comparison : M.Y ⟶ spectrum M.a M.v :=
  ObjectProperty.homMk {
    level := evalLevel M
    commute := by
      intro k s z
      obtain ⟨q,y,t,e,rfl,rfl⟩ := cover M k z s
      change evalLevel M (k+1) (asPath (adjoint (M.Y.obj.structureMap k)
        (M.e k (realizationChart y t))) (time e t)) =
          M.a (circle k (time e t)) (evalLevel M k (M.e k (realizationChart y t)))
      erw [M.estep,eval_chart,eval_chart]
      rfl }

lemma eval_weak (k : ℕ) :
    P202Specs.Topology.IsWeakHomotopyEquivalence (evalLevel M k).hom := by
  apply P202.Topology.weakHomotopyEquivalence_comp
  · exact P202.Topology.homeomorph_weakHomotopyEquivalence (M.e k).symm
  · exact (IndexGeometry.TOP05.Cellular.singularCounit.1 (level k).space).2

lemma loc_eval (z : M.Y.obj.stage 2) :
    interpret (M.w 2) (back M 2 (M.j.hom.level 2 z)) =
      insertPoint M.m (fun t => M.f t) (evalLevel M 2 z) := by
  obtain ⟨q,y,t,_,rfl,_⟩ := cover M 2 z 0
  rw [M.loc,eval_chart]
  change interpret (M.w 2) ((M.chart 2).symm (M.chart 2 _)) = _
  rw [Homeomorph.symm_apply_apply]
  exact M.formula.2.1 2 q y t
section
open private jl jr from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.DiagonalRing
open IndexGeometry.TOP05.Convolution

variable {A : Sp.{0}} {l i j k n : ℕ}

lemma front (t : I) : directSum (circle l t) (unit 1) = circle (l+1) t := by
  unfold circle
  split
  · apply jext
    intro u
    obtain ⟨x,y,rfl⟩ := decomp (a := l) (b := 1) u
    refine ⟨_,(sSome (standard l _) x).ds (sUnit y),_,rfl,?_⟩
    ext a
    cases a using Fin.cases with
    | zero =>
      rw [show (0 : Fin (l+1+1)) = Fin.castAdd 1 (0 : Fin (l+1)) from rfl,jl]
      rw [show Fin.castAdd 1 (0 : Fin (l+1)) = (0 : Fin (l+1+1)) from rfl]
      simp [standard,OrthogonalSpec.inclusion,LinearMap.isometryOfInner]
    | succ a =>
      cases a using Fin.lastCases with
      | last =>
        rw [show (Fin.last l).succ = Fin.natAdd (l+1) (0 : Fin 1) from rfl,jr]
        rw [show Fin.natAdd (l+1) (0 : Fin 1) = (Fin.last l).succ from rfl]
        simp [standard,OrthogonalSpec.inclusion,LinearMap.isometryOfInner,EuclideanSpace.single]
        exact jr x y 0
      | cast a =>
        rw [show a.castSucc.succ = Fin.castAdd 1 a.succ from rfl,jl]
        rw [show Fin.castAdd 1 a.succ = a.castSucc.succ from rfl]
        simp [standard,OrthogonalSpec.inclusion,LinearMap.isometryOfInner,EuclideanSpace.single]
        exact jl x y a
  · rfl

def permute (A : Sp.{0}) (e : E i j) : Change (A.val.level i) (A.val.level j) where
  e := {
    toFun := A.val.act (permutation e)
    invFun := A.val.act (permutation e.symm)
    left_inv := by
      intro x
      rw [← A.property.composition,← Diagonal.permComp,Equiv.self_trans_symm,
        Diagonal.permId,A.property.identity]
    right_inv := by
      intro x
      rw [← A.property.composition,← Diagonal.permComp,Equiv.symm_trans_self,
        Diagonal.permId,A.property.identity]
    continuous_toFun := (A.property.continuous _ _).comp (continuous_const.prodMk continuous_id)
    continuous_invFun := (A.property.continuous _ _).comp (continuous_const.prodMk continuous_id) }
  pt := A.property.based _

open KuStableProduct (B P Cut paired paired_congr stepEquiv up up_apply Positive)
variable {a : Action} {v : IsSpectrum (diagram a)} {p n l : ℕ}

def splitCut (c : Split p 3 n) : Cut n p 3 where
  l z := (c.homeo.symm z).1
  r z := (c.homeo.symm z).2
  cl := c.homeo.symm.continuous.fst
  cr := c.homeo.symm.continuous.snd
  cover z h := (c.edge (c.homeo.symm z)).mp (by
    change c.homeo _ ∈ _
    rwa [Homeomorph.apply_symm_apply])

variable (m : Mult a v) (b : Rep 2)

def prodClass (l : ℕ) (c : Split p 3 n) : P p l → P n (l+1) :=
  Quotient.lift (fun g => Quotient.mk' (paired m (splitCut c) g b))
    fun _ _ h => Quotient.sound (paired_congr m _ h (Setoid.refl b))

lemma at_split (c : Split p 3 n) (g : B p l) (z : Cb p) (u : Cb 3) :
    paired m (splitCut c) g b (c.f (z,u)) = m.pair l 1 (g z) (b u) := by
  change m.pair l 1 (g (c.homeo.symm (c.homeo (z,u))).1)
    (b (c.homeo.symm (c.homeo (z,u))).2) = _
  rw [Homeomorph.symm_apply_apply]

def Perfect (l p : ℕ) := ∃ n, n = p + 3 ∧ ∃ c : Split p 3 n, Function.Bijective (prodClass m b l c)

lemma raise_pair (c : Split p 3 n) (g : B p l) :
    paired m (splitCut (raiseChart c)) (up a v g) b =
      up a v (paired m (splitCut c) g b) := by
  apply GenLoop.ext
  intro w
  obtain ⟨⟨x,y⟩,rfl⟩ := (raiseChart c).bij.2 w
  rw [at_split]
  cases x using Fin.snocCases with | _ z t =>
  simp only [raiseChart,sn,Fin.init_snoc,Fin.snoc_last,up_apply,at_split]
  have h := m.nat (circle l t) (unit 1) (g z) (b y)
  dsimp only [Subtype.coe_mk] at h
  rw [front] at h
  refine Eq.trans ?_ h
  exact congrArg (m.pair (l+1) 1 (a (circle l t) (g z))) (v.identity 1 (b y)).symm

lemma raise_perfect (pos : Positive (spectrum a v).obj) (hl : 0 < l)
    (h : Perfect m b l p) : Perfect m b (l+1) (p+1) := by
  obtain ⟨n,hn,c,hc⟩ := h
  refine ⟨n+1,by omega,raiseChart c,?_⟩
  let e := stepEquiv _ pos l p hl
  let f := stepEquiv _ pos (l+1) n (by omega)
  have H : prodClass m b (l+1) (raiseChart c) ∘ e = f ∘ prodClass m b l c := by
    funext x
    refine Quotient.inductionOn x fun g => ?_
    have he : e (Quotient.mk' g) = Quotient.mk' (up a v g) :=
      congrArg Quotient.mk' (GenLoop.ext _ _ fun _ => rfl)
    have hf (y : B n (l+1)) : f (Quotient.mk' y) = Quotient.mk' (up a v y) :=
      congrArg Quotient.mk' (GenLoop.ext _ _ fun _ => rfl)
    refine (congrArg (prodClass m b (l+1) (raiseChart c)) he).trans ?_
    exact (congrArg Quotient.mk' (raise_pair m b c g)).trans (hf _).symm
  have E : prodClass m b (l+1) (raiseChart c) = (f ∘ prodClass m b l c) ∘ e.symm := by
    rw [← H]
    funext x
    exact congrArg (prodClass m b (l+1) (raiseChart c)) (e.apply_symm_apply x).symm
  rw [E]
  exact (f.bijective.comp hc).comp e.symm.bijective
end
open KuStableProduct (B P paired Positive)

lemma insertion (z : level 2) (s : Blocks 2) :
    insertPoint M.m (fun t => M.f t) z s =
      (permute (A M.a M.v) (swapBlocks 2 2)).e
        (M.m.pair 3 1 (M.m.pair 2 1 z (M.f (s 0))) (M.f (s 1))) := by
  have pow : ringPower M.m (fun t => M.f t) 2 s = M.m.pair 1 1 (M.f (s 0)) (M.f (s 1)) := by
    change M.m.pair 1 1 (M.m.pair 0 1 M.m.one (M.f (s 0))) (M.f (s 1)) = _
    erw [M.m.comm 0 1,M.m.rightUnit,
      show swapBlocks 0 1 = Equiv.refl _ by apply Equiv.ext; intro i; exact Subsingleton.elim (α := Fin 1) _ _,
      Diagonal.permId,(A M.a M.v).property.identity]
  have assoc := M.m.assoc 2 1 1 z (M.f (s 0)) (M.f (s 1))
  rw [show finCongr (Nat.add_assoc 2 1 1).symm = Equiv.refl _ by ext; rfl,
    Diagonal.permId,(A M.a M.v).property.identity] at assoc
  unfold insertPoint
  erw [pow,M.m.comm 2 2,assoc]
  rfl

variable {d p q : ℕ}

/-- Expand the six loop coordinates. The source chart groups them as two
Bott cubes, and the block swap moves their product in front of the input. -/
lemma loc_cube (a : Split (d+2) 3 p) (b : Split p 3 q)
    (y : CubicalLoop (d+2) (M.Y.obj.stage 2)) :
    indexedCube (M.w 2) (mapLoop (back M 2) (mapLoop (M.j.hom.level 2) y)) =
    reparam ((input a b).between (output d)) (permute (A M.a M.v) (swapBlocks 2 2))
      (paired (l := 3) (r := 1) M.m.toPairing (splitCut b)
        (paired (l := 2) (r := 1) M.m.toPairing (splitCut a) (mapLoop (evalLevel M 2) y) M.f) M.f) := by
  apply GenLoop.ext
  intro v
  obtain ⟨⟨z,s⟩,rfl⟩ := (output d).bij.2 v
  refine Eq.trans ?_ (reparam_between (input a b) (output d) _ _ (z,s)).symm
  dsimp only [indexedCube,output,blockTimes,input]
  erw [expand_apply,at_split,at_split]
  exact (congrFun (loc_eval M (y z)) s).trans (insertion M _ s)

/-- Changes of sphere coordinates need only act bijectively here. The
normalization in the final theorem uses the strict map itself, independently of orientation. -/
lemma level_bij (perf : ∀ l p, 0 < l → l ≤ p → Perfect M.m.toPairing M.f l p)
    (d : ℕ) : Function.Bijective (piMap (M.j.hom.level 2) d) := by
  obtain ⟨p,hp,a,ha⟩ := perf 2 (d+2) (by decide) (by omega)
  obtain ⟨q,_,b,hb⟩ := perf 3 p (by decide) (by omega)
  let e := Equiv.ofBijective _ (expand_bij M d)
  let T := transport ((input a b).between (output d)) (permute (A M.a M.v) (swapBlocks 2 2))
  let G := prodClass M.m.toPairing M.f 2 a
  let H := prodClass M.m.toPairing M.f 3 b
  have he : (fun x => piMap (M.j.hom.level 2) d x) =
      e.symm ∘ T ∘ H ∘ G ∘ (piMap (evalLevel M 2) d) := by
    funext x
    apply e.injective
    refine Eq.trans ?_ (e.apply_symm_apply _).symm
    refine Quotient.inductionOn x fun y => ?_
    refine (unloop_cube 6 d (level 4)
      (mapLoop (M.w 2) (mapLoop (back M 2) (mapLoop (M.j.hom.level 2) y)))).trans ?_
    exact congrArg Quotient.mk' (loc_cube M a b y)
  change Function.Bijective (fun x => piMap (M.j.hom.level 2) d x)
  rw [he]
  exact e.symm.bijective.comp (T.bijective.comp (hb.comp (ha.comp
    (basedPiMap_bijective_of_weakEquivalence _ (eval_weak M 2) (d+2)))))

/-- Multiplication by the selected representative at positive levels.
The parameter dimension increases by exactly three with each factor. -/
lemma perfect :
    ∀ l p, 0 < l → l ≤ p → Perfect M.m.toPairing M.f l p := by
  let m := M.m.toPairing
  let c := M.c
  let f := M.f
  let w := M.ε • M.u
  have hw := M.signed
  have hp := M.product
  have hc := M.coeff
  have pos := M.pos
  have sign : c 2 w = 1 ∨ c 2 w = -1 := by
    dsimp only [w,c]
    rw [map_zsmul,M.norm,smul_eq_mul,mul_one]
    exact M.sign
  have base (i : ℕ) : Perfect m f 1 (i+1) := by
    obtain ⟨e,_,he⟩ := ConnectiveK.representative_equiv M.a M.v pos i
    obtain ⟨t,_,ht⟩ := ConnectiveK.stage_equiv M.a M.v pos (i+2)
    let N := prodClass m f 1 (crossChart i 2)
    have H (x : P (i+1) 1) : c (i+2) (t (N x)) = c i (e x) * c 2 w := by
      refine Quotient.inductionOn x fun y => ?_
      obtain ⟨h,z,hz,eq,E⟩ := hp i 2 y f _ _ (he y) hw
      have hpair : h = paired m (splitCut (crossChart i 2)) y f := by
        apply GenLoop.ext
        intro r
        obtain ⟨⟨s,q⟩,rfl⟩ := (crossChart i 2).bij.2 r
        rw [at_split]
        cases s using Fin.snocCases
        cases q using Fin.snocCases
        simp only [crossChart,sn,Fin.init_snoc,Fin.snoc_last,E,Fin.append_left,Fin.append_right]
        rfl
      subst h
      exact (congrArg (c (i+2)) ((ConnectiveK.stage_unique M.a M.v (i+2) _).unique (ht _) hz)).trans eq
    refine ⟨_,rfl,crossChart i 2,?_⟩
    change Function.Bijective N
    constructor
    · intro x y h
      apply e.injective
      apply (hc i).1
      have E := (H x).symm.trans ((congrArg (fun r => c (i+2) (t r)) h).trans (H y))
      rcases sign with h|h <;> simpa [h] using E
    · intro y
      have h := ((hc (i+2)).2 (c (i+2) (t y))).mp ⟨_,rfl⟩
      have mem : c (i+2) (t y) * c 2 w ∈ Set.range (c i) := by
        rw [(hc i).2]
        rcases h with hi | h
        · exact .inl (by simpa [Nat.even_add] using hi)
        · exact .inr (by rw [h,zero_mul])
      obtain ⟨x,hx⟩ := mem
      refine ⟨e.symm x,t.injective ((hc (i+2)).1 ?_)⟩
      rw [H,e.apply_symm_apply,hx]
      rcases sign with h|h <;> simp [h] <;> rfl
  intro l
  induction l with
  | zero => intro p h; omega
  | succ l ih =>
    intro p hl h
    cases p with
    | zero => omega
    | succ p =>
      by_cases h0 : l = 0
      · subst l; exact base p
      exact raise_perfect m f pos (by omega) (ih p (by omega) (by omega))

/-- The chart-defined strict map has the polynomial inclusion as its
effect on stable homotopy, for either choice of Bott representative. -/
theorem calculation : BottDiagonalMapSpec.calculation := by
  intro X
  have hw : ∀ k, P202Specs.Topology.IsWeakHomotopyEquivalence
      ((comparison X).hom.level k).hom := eval_weak X
  exact normalize X (comparison X)
    (JointGeometry.CWReplacement.Cellular.stableEquivalence_of_level_weakEquivalence
      (comparison X).hom hw)
    (stable_iso X (comparison X) hw (level_bij X (perfect X))
      (ConnectiveK.stable_ι _ X.pos)) (eval_chart X)

end IndexGeometry.TOP05.BottDiagonalMap
