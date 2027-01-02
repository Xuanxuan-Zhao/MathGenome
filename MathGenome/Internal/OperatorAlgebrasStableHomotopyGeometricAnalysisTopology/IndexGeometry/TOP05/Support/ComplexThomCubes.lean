import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ComplexThomCubes
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.StableModel
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ComplexThomTransition
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ComplexThomPermutation

noncomputable section
open JointGeometry.Spectra.Specs
open scoped OnePoint unitInterval Topology.Homotopy
namespace IndexGeometry.TOP05.ComplexThomCubes
open OrthogonalSpec ThomLevels ThomRingSpec ComplexThomTransitionSpec
open ComplexThomTransition StableModel.Cubes

variable {A : Utower} {k r n d : ℕ} {X Y : BasedSpace.{0}}

abbrev Box (d : ℕ) := Fin d → I

lemma undo (h : X = Y) (x : X) : tr h.symm (tr h x) = x := by cases h; rfl

lemma transportStep {X' Y' : BasedSpace.{0}} (hx : X = X') (hy : Y = Y')
    {f : BasedMap (suspension X) Y} {g : BasedMap (suspension X') Y'}
    (h : HEq f g) (t : I) (x : X) :
    tr hy (f (suspMk X t x)) = g (suspMk X' t (tr hx x)) := by
  cases hx; cases hy; cases h; rfl

variable (D : Data)

def twiceAdvance (a : CubicalLoop d (D.E.obj.stage (2*r))) :
    CubicalLoop (d+1+1) (D.E.obj.stage (2*(r+1))) :=
  advance D.E.obj _ (advance D.E.obj _ a)

lemma twice_apply (a : CubicalLoop d (D.E.obj.stage (2*r))) (v : Box (d+1+1)) :
    tr (D.h (r+1)).1 (twiceAdvance D a v) =
      D.d r (mk (v (Fin.last _)) (Fin.init v (Fin.last _))
        (tr (D.h r).1 (a (Fin.init (Fin.init v))))) := by
  have h := transportStep (D.h r).2.1 (D.h (r+1)).1 (D.h r).2.2.2
    (v (Fin.last _)) (advance D.E.obj _ a (Fin.init v))
  refine h.trans ?_
  have g := transportStep (D.h r).1 (D.h r).2.1 (D.h r).2.2.1
    (Fin.init v (Fin.last _)) (a (Fin.init (Fin.init v)))
  exact congrArg (fun x => D.d r (suspMk _ (v (Fin.last _)) x)) g

def block (R : ThomRingSpec.Ring A) (k r : ℕ) (v : V (2*k)) (x : A.level r) :=
  R.mul k r (R.η k (OnePoint.some (pack k v))) x

open ThomRingSpec (sum)

def reorder (k r : ℕ) : Fin ((k+1)+r) ≃ Fin (k+(r+1)) :=
  (sum (finCongr (Nat.add_comm 1 k)).symm (Equiv.refl _)).trans
    ((sum finAddFlip (Equiv.refl _)).trans
      ((finCongr (Nat.add_assoc k 1 r)).trans
        (sum (Equiv.refl _) (finCongr (Nat.add_comm 1 r)))))

lemma block_step (R : ThomRingSpec.Ring A) (y z : ℝ) (v : V (2*k)) (x : A.level r) :
    R.act (reorder k r)
      (block R (k+1) r (moveV (rank k) (prepend y (prepend z v))) x) =
    block R k (r+1) v (ThomRingSpec.shift R r ⟨z,y⟩ x) := by
  unfold block reorder ThomRingSpec.shift
  rw [pack_next,← R.equivariant,← R.add]
  simp only [R.comp,R.natural,R.id,← R.comp (finCongr (Nat.add_comm 1 k))
    (finCongr (Nat.add_comm 1 k)).symm,Equiv.self_trans_symm,R.symm,R.assoc]

lemma block_zero (R : ThomRingSpec.Ring A) (v : V (2*0)) (x : A.level r) :
    R.act (finCongr (Nat.zero_add r)) (block R 0 r v x) = x := by
  unfold block
  rw [show pack 0 v = 0 from Subsingleton.elim _ _, R.one]

def moveHomeo {m n : ℕ} (h : m = n) : V m ≃ₜ V n := h ▸ Homeomorph.refl _
lemma moveHomeo_apply {m n : ℕ} (h : m = n) (v : V m) :
    moveHomeo h v = moveV h v := by cases h; rfl

abbrev Sphere (n : ℕ) := OnePoint (V n)

lemma push_exists (n : ℕ) :
    ∃ p : I × Sphere n → Sphere (n+1), Continuous p ∧
      (∀ t, p (t,∞) = ∞) ∧ (∀ t, edge t → ∀ v, p (t,v) = ∞) ∧
      ∀ t, ¬edge t → ∀ v, p (t,OnePoint.some v) = OnePoint.some (prepend (chart t) v) := by
  obtain ⟨e,hb,hi⟩ := lineFormulaTheorem (V n)
  refine ⟨fun x => (splitHead n).onePointCongr (e (suspMk (compactify (V n)) x.1 x.2)),
    (splitHead n).onePointCongr.continuous.comp (e.continuous.comp
      (continuous_suspMk (compactify (V n)))),?_,?_,?_⟩
  · intro t
    dsimp only
    erw [suspMk_eq_point (X := compactify (V n)) (t := t) (.inr (.inr rfl)),hb]; rfl
  · rintro t (h|h) v <;> dsimp only
    · erw [suspMk_eq_point (X := compactify (V n)) (.inl h),hb]; rfl
    · erw [suspMk_eq_point (X := compactify (V n)) (.inr (.inl h)),hb]; rfl
  · intro t h v; dsimp only
    rw [hi t (fun e => h (.inl e)) (fun e => h (.inr e))]; rfl

def Vanishes (k : ℕ) (a : CubicalLoop d (D.E.obj.stage (2*r))) : Prop :=
  ∃ H : I × Box d × Sphere (2*k) → D.A.level (k+r), Continuous H ∧
    (∀ x v, H (0,x,OnePoint.some v) = block D.R k r v (tr (D.h r).1 (a x))) ∧
    (∀ x v, H (1,x,v) = D.A.pt _) ∧
    (∀ t x, H (t,x,∞) = D.A.pt _) ∧
    ∀ t x, x ∈ Cube.boundary (Fin d) → ∀ v, H (t,x,v) = D.A.pt _

lemma vanish_zero (a : CubicalLoop d (D.E.obj.stage (2*r))) (h : Vanishes D 0 a) :
    Null D.E.obj _ _ a := by
  obtain ⟨H,c,h0,h1,_,hb⟩ := h
  let f := (tr (D.h r).1.symm).comp (D.R.act (finCongr (Nat.zero_add r)))
  have e (x) : f (H (0,x,OnePoint.some 0)) = a x := by
    rw [h0]
    change tr _ (D.R.act _ (block _ _ _ _ _)) = _
    rw [block_zero,undo]
  refine ⟨{ toFun := fun p => f (H (p.1,p.2,OnePoint.some 0))
            continuous_toFun := f.hom.continuous.comp
              (c.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)))
            map_zero_left := e
            map_one_left := ?_
            prop' := ?_ }⟩
  · intro x; rw [h1]; exact f.point_eq
  · intro t x hx; change f (H (t,x,OnePoint.some 0)) = a x; rw [hb _ _ hx]; exact f.point_eq.trans (GenLoop.boundary a x hx).symm

lemma boundary_two (x : Box (d+1+1)) (hx : x ∈ Cube.boundary (Fin (d+1+1))) :
    edge (x (Fin.last _)) ∨ edge (Fin.init x (Fin.last _)) ∨
      Fin.init (Fin.init x) ∈ Cube.boundary (Fin d) := by
  obtain ⟨i,hi⟩ := hx
  rcases Fin.eq_castSucc_or_eq_last i with ⟨j,rfl⟩|rfl
  · rcases Fin.eq_castSucc_or_eq_last j with ⟨l,rfl⟩|rfl
    · exact .inr (.inr ⟨l,hi⟩)
    · exact .inr (.inl hi)
  · exact .inl hi

set_option maxHeartbeats 1000000 in
lemma vanish_step (a : CubicalLoop d (D.E.obj.stage (2*r))) (h : Vanishes D (k+1) a) :
    Vanishes D k (twiceAdvance D a) := by
  obtain ⟨H,c,h0,h1,hi,hb⟩ := h
  obtain ⟨p,cp,pi,pe,pv⟩ := push_exists (2*k)
  obtain ⟨q,cq,qi,qe,qv⟩ := push_exists (2*k+1)
  let m := (moveHomeo (rank k)).onePointCongr
  let w := fun x : Box (d+1+1) => fun v : Sphere (2*k) =>
    m (q (Fin.init x (Fin.last _), p (x (Fin.last _),v)))
  let f := D.R.act (reorder k r)
  have mw : m ∞ = ∞ := rfl
  have we (x : Box (d+1+1)) (v) (he : edge (x (Fin.last _)) ∨
      edge (Fin.init x (Fin.last _))) : w x v = ∞ := by
    unfold w
    rcases he with h|h
    · rw [pe _ h,qi,mw]
    · rw [qe _ h,mw]
  refine ⟨fun z => f (H (z.1,Fin.init (Fin.init z.2.1),w z.2.1 z.2.2)),?_,?_,?_,?_,?_⟩
  · apply f.hom.continuous.comp
    apply c.comp
    refine continuous_fst.prodMk (((continuous_init _).comp
      ((continuous_init _).comp continuous_snd.fst)).prodMk ?_)
    exact m.continuous.comp (cq.comp (((continuous_apply _).comp
      ((continuous_init _).comp continuous_snd.fst)).prodMk
        (cp.comp (((continuous_apply _).comp continuous_snd.fst).prodMk continuous_snd.snd))))
  · intro x v; dsimp only
    rw [twice_apply]
    by_cases he : edge (x (Fin.last _)) ∨ edge (Fin.init x (Fin.last _))
    · rw [we _ _ he,hi,mk_pt (he.imp_right Or.inl),(D.d r).point_eq]
      exact f.point_eq.trans (D.R.right _ _ _).symm
    push Not at he
    have e : w x (OnePoint.some v) = OnePoint.some (moveV (rank k)
        (prepend (chart (Fin.init x (Fin.last _))) (prepend (chart (x (Fin.last _))) v))) := by
      unfold w
      rw [pv _ he.1,qv _ he.2,← moveHomeo_apply]; rfl
    rw [e,h0]
    unfold mk
    rw [D.hd r _ _ (fun h => he.1 (.inl h)) (fun h => he.1 (.inr h))
      (fun h => he.2 (.inl h)) (fun h => he.2 (.inr h))]
    exact block_step _ _ _ _ _
  · intro x v; dsimp only; rw [h1]; exact f.point_eq
  · intro t x; dsimp only; unfold w; rw [pi,qi,mw,hi]; exact f.point_eq
  · intro t x hx v; dsimp only
    rcases or_assoc.mpr (boundary_two x hx) with he|he
    · rw [we _ _ he,hi]; exact f.point_eq
    · rw [hb _ _ he]; exact f.point_eq

lemma vanish_later (a : CubicalLoop d (D.E.obj.stage (2*r))) (h : Vanishes D k a) :
    Later D.E.obj (Null D.E.obj) a := by
  induction k generalizing d r with
  | zero => exact .now (vanish_zero D a h)
  | succ k ih => exact .step (.step (ih _ (vanish_step D a h)))

lemma act_cancel (R : ThomRingSpec.Ring A) (e : Fin k ≃ Fin r) (x : A.level k) :
    R.act e.symm (R.act e x) = x := by
  rw [← R.comp,Equiv.self_trans_symm,R.id]

lemma injective (a : CubicalLoop d (D.E.obj.stage (2*r)))
    (h : GenLoop.Homotopic (mapLoop (D.k r) a) GenLoop.const) :
    Later D.E.obj (Null D.E.obj) a := by
  obtain ⟨H⟩ := h
  let f := D.R.act (interleave r).symm
  let g := tr (D.e (2*r))
  apply vanish_later D (k := r)
  refine ⟨fun z => f (asMap (g (H (z.1,z.2.1))) z.2.2),?_,?_,?_,?_,?_⟩
  · exact f.hom.continuous.comp ((eval_cont _ _).comp
      ((g.hom.continuous.comp (H.continuous.comp
        (continuous_fst.prodMk continuous_snd.fst))).prodMk continuous_snd.snd))
  · intro x v; dsimp only
    rw [show H (0,x) = D.k r (a x) from H.map_zero_left x]
    change f (ev (tr (D.e _) (D.k r (a x))) v) = _
    have e := D.eval_k r (tr (D.h r).1 (a x)) v
    rw [undo] at e
    rw [e]; exact act_cancel _ _ _
  · intro x v; dsimp only; rw [show H (1,x) = (D.F.obj.stage _).point from H.map_one_left x]
    rw [g.point_eq]; exact f.point_eq
  · intro t x
    exact (congrArg f (asMap (g (H (t,x)))).point_eq).trans f.point_eq
  · intro t x hx v; dsimp only
    have he : H (t,x) = (D.F.obj.stage _).point := (H.prop' t x hx).trans (GenLoop.boundary _ x hx)
    rw [he,g.point_eq]; exact f.point_eq

abbrev W (n : ℕ) := Fin n → ℝ
variable {m N : ℕ}

def glue (h : k+m=N) (y : W k) (v : V m) : V N :=
  WithLp.toLp 2 (Fin.append y v.ofLp ∘ (finCongr h).symm)

lemma glue_zero (y : W 0) (v : V m) : glue (Nat.zero_add m) y v = v := by
  ext i
  change Fin.append y v.ofLp ((finCongr _).symm i) = _
  rw [show (finCongr (Nat.zero_add m)).symm i = i.natAdd 0 by ext; simp,Fin.append_right]

lemma glue_next (h : (k+1)+m=N+1) (h' : k+m=N) (y : W (k+1)) (v : V m) :
    glue h y v = prepend (y 0) (glue h' (Fin.tail y) v) := by
  ext i
  cases i using Fin.cases with
  | zero =>
    change Fin.append y v.ofLp ((finCongr h).symm 0) = y 0
    rw [show (finCongr h).symm 0 = Fin.castAdd m (0 : Fin (k+1)) from rfl,Fin.append_left]
  | succ i =>
    obtain ⟨j,rfl⟩ := (finCongr h').surjective i
    simp only [glue,prepend,WithLp.ofLp_toLp,Fin.cons_succ,Function.comp_apply,
      Equiv.symm_apply_apply]
    cases j using Fin.addCases with
    | left j =>
      rw [show (finCongr h).symm (finCongr h' (j.castAdd m)).succ =
        j.succ.castAdd m from rfl,Fin.append_left,Fin.append_left]; rfl
    | right j =>
      rw [show (finCongr h).symm (finCongr h' (j.natAdd k)).succ =
        j.natAdd (k+1) by ext; simp; omega,Fin.append_right,Fin.append_right]

def zipC (t y : W k) : Fin k → ℂ := fun i => ⟨t i,y i⟩
def params (t : W k) : Box k := par ∘ t

lemma add_shift (R : ThomRingSpec.Ring A) (e : Fin (k+m) ≃ Fin N) :
    ∃ e' : Fin ((k+1)+m) ≃ Fin (N+1), ∀ (a b : W (k+1)) (z : A.level m),
    ThomRingSpec.shift R _ ⟨a 0,b 0⟩ (R.act e
      (R.mul k m (R.η k (OnePoint.some (zipC (Fin.tail a) (Fin.tail b)))) z)) =
    R.act e' (R.mul _ _ (R.η _ (OnePoint.some (zipC a b))) z) := by
  refine ⟨(sum (finCongr (Nat.add_comm 1 k)).symm (Equiv.refl _)).trans
    ((finCongr (Nat.add_assoc 1 k m)).trans
      ((sum (Equiv.refl _) e).trans (finCongr (Nat.add_comm 1 N)))),?_⟩
  intro a b z
  have he : zipC a b = Fin.append (fun _ : Fin 1 => (⟨a 0,b 0⟩ : ℂ))
      (zipC (Fin.tail a) (Fin.tail b)) ∘ (finCongr (Nat.add_comm 1 k)).symm := by
    rw [ThomRing.cons_append]; funext i; cases i using Fin.cases <;> simp [zipC,Fin.tail]
  unfold ThomRingSpec.shift
  rw [he,← R.equivariant,← R.add]
  simp only [R.comp,R.natural,R.id,act_cancel,R.assoc]



def readF (n : ℕ) (x : D.F.obj.stage n) (v : Sphere n) :=
  asMap (tr (D.e n) x) v

lemma read_pt (n : ℕ) (v : Sphere n) :
    readF D n (D.F.obj.stage n).point v = D.A.pt n := by
  unfold readF; rw [(tr _).point_eq]; rfl

lemma read_cont (n : ℕ) :
    Continuous (fun x : D.F.obj.stage n × Sphere n => readF D n x.1 x.2) :=
  (eval_cont _ _).comp (((tr (D.e n)).hom.continuous.comp continuous_fst).prodMk continuous_snd)

set_option maxHeartbeats 1200000 in
lemma iterate (a : CubicalLoop d (D.F.obj.stage m)) (h : k+m=N) :
    ∃ (j : ℕ) (b : CubicalLoop j (D.F.obj.stage N)) (u : Box j → Box k)
      (w : Box j → Box d) (L : Box k × Box d → D.F.obj.stage N) (e : Fin (k+m) ≃ Fin N),
    Continuous u ∧ Continuous w ∧ Continuous L ∧
    (∀ z, z ∈ Cube.boundary (Fin j) → u z ∈ Cube.boundary (Fin k) ∨
      w z ∈ Cube.boundary (Fin d)) ∧
    (∀ x z, x ∈ Cube.boundary (Fin k) ∨ z ∈ Cube.boundary (Fin d) →
      L (x,z) = (D.F.obj.stage N).point) ∧
    (∀ z, b z = L (u z,w z)) ∧
    (∀ (t y : W k) (v : V m) z, readF D N (L (params t,z)) (OnePoint.some (glue h y v)) =
      D.R.act e (D.R.mul k m (D.R.η k (OnePoint.some (zipC t y)))
        (readF D m (a z) (OnePoint.some v)))) ∧
    ∀ P, Later D.F.obj P b → Later D.F.obj P a := by
  induction k generalizing N with
  | zero =>
    have hm : N = m := by omega
    subst hm
    refine ⟨d,a,fun _ _ => 0,id,fun p => a p.2,finCongr h,continuous_const,
      continuous_id,a.1.continuous.comp continuous_snd,fun _ he => .inr he,?_,
      fun _ => rfl,?_,fun _ => id⟩
    · rintro x z (⟨i,_⟩|hz)
      · exact Fin.elim0 i
      · exact GenLoop.boundary a z hz
    · intro t y v z
      dsimp only
      rw [glue_zero,show zipC t y = 0 from Subsingleton.elim _ _,D.R.one]
  | succ k ih =>
    have hm : N = m+k+1 := by omega
    subst hm
    have h' : k+m=m+k := by omega
    obtain ⟨j,b,u,w,L,e,cu,cw,cL,bz,bl,be,evl,lp⟩ := ih h'
    obtain ⟨e',he⟩ := add_shift D.R e
    let u' := fun z : Box (j+1) => (Fin.cons (z (Fin.last j)) (u (Fin.init z)) : Box (k+1))
    let L' := fun p : Box (k+1) × Box d => D.F.obj.structureMap (m+k)
      (suspMk _ (p.1 0) (L (Fin.tail p.1,p.2)))
    refine ⟨j+1,advance D.F.obj _ b,u',fun z => w (Fin.init z),L',e',?_,
      cw.comp (continuous_init _),?_,?_,?_,?_,?_,fun P hl => lp P (.step hl)⟩
    · apply continuous_pi
      intro i; cases i using Fin.cases
      · exact continuous_apply _
      · rename_i i; exact (continuous_apply i).comp (cu.comp (continuous_init _))
    · have ct : Continuous (fun p : Box (k+1) × Box d => (Fin.tail p.1,p.2)) := by
        exact (continuous_pi (f := fun p : Box (k+1) × Box d => Fin.tail p.1)
          fun i => (continuous_apply i.succ).comp continuous_fst).prodMk continuous_snd
      exact (D.F.obj.structureMap _).hom.continuous.comp ((continuous_suspMk _).comp
        (((continuous_apply (0 : Fin (k+1))).comp continuous_fst).prodMk (cL.comp ct)))
    · rintro z ⟨i,hi⟩
      rcases Fin.eq_castSucc_or_eq_last i with ⟨i,rfl⟩|rfl
      · rcases bz (Fin.init z) ⟨i,hi⟩ with ⟨l,hl⟩|hl
        · exact .inl ⟨l.succ,by simpa [u'] using hl⟩
        · exact .inr hl
      · exact .inl ⟨0,hi⟩
    · intro x z he
      unfold L'
      apply Eq.trans _ (D.F.obj.structureMap _).point_eq
      apply congrArg (D.F.obj.structureMap _).hom
      apply suspMk_eq_point
      rcases he with ⟨i,hi⟩|hz
      · cases i using Fin.cases with
        | zero => exact hi.imp_right Or.inl
        | succ i => exact .inr (.inr (bl _ _ (.inl ⟨i,hi⟩)))
      · exact .inr (.inr (bl _ _ (.inr hz)))
    · intro z
      change D.F.obj.structureMap _ (suspMk _ (z (Fin.last _)) (b (Fin.init z))) = _
      rw [be]; simp [L',u']
    · intro t y v z
      rw [glue_next h h']
      have s := step_par D _ (t 0) (y 0) (L (params (Fin.tail t),z)) (glue h' (Fin.tail y) v)
      refine s.trans ?_
      rw [← he,← evl]; rfl


open Topology
open private compactifyOpen from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomLevels

lemma collapse {B C : Type} [TopologicalSpace B] [T2Space B] [LocallyCompactSpace B]
    [TopologicalSpace C] [T2Space C] [CompactSpace C] (i : B → C) (hi : IsOpenEmbedding i) :
    ∃ q : C → OnePoint B, Continuous q ∧ (∀ b, q (i b) = OnePoint.some b) ∧
      ∀ c, c ∉ Set.range i → q c = ∞ := by
  by_cases h : ∃ c, c ∉ Set.range i
  · obtain ⟨c,hc⟩ := h
    obtain ⟨e,he,ef⟩ := compactifyOpen i hi (fun x => x ∉ Set.range i) (fun _ => Iff.rfl) c hc
    exact ⟨_,e.continuous.comp continuous_quot_mk,ef,fun x hx =>
      (congrArg e (Quot.sound ⟨hx,hc⟩)).trans he⟩
  push Not at h
  let e := hi.toIsEmbedding.toHomeomorphOfSurjective h
  exact ⟨_,OnePoint.continuous_coe.comp e.symm.continuous,
    fun x => congrArg OnePoint.some (e.symm_apply_apply x),fun x hx => (hx (h x)).elim⟩

lemma params_open (k : ℕ) : IsOpenEmbedding (@params k) :=
  IsOpenEmbedding.piMap (fun _ : Fin k => par_open)

lemma box_cases (x : Box k) : x ∈ Cube.boundary (Fin k) ∨ ∃ t, x = params t := by
  by_cases h : x ∈ Cube.boundary (Fin k)
  · exact .inl h
  have he (i) : ∃ r, x i = par r := (par_cases _).resolve_left fun hi => h ⟨i,hi⟩
  choose t ht using he
  exact .inr ⟨t,funext ht⟩

lemma off_params (x : Box k) (h : x ∈ Cube.boundary (Fin k)) :
    x ∉ Set.range (@params k) := by
  rintro ⟨t,rfl⟩
  obtain ⟨i,hi⟩ := h
  exact par_edge (t i) hi

def pairW (r : ℕ) : W r × W r ≃ₜ W (2*r) where
  toFun p i := if ((slots r).symm i).2 = 0 then p.1 ((slots r).symm i).1
    else p.2 ((slots r).symm i).1
  invFun v := (fun i => v (slots r (i,0)),fun i => v (slots r (i,1)))
  left_inv := by intro p; simp
  right_inv := by
    intro v; funext i; obtain ⟨⟨j,b⟩,rfl⟩ := (slots r).surjective i
    fin_cases b <;> simp
  continuous_toFun := by
    apply continuous_pi; intro i; split <;> fun_prop
  continuous_invFun := by fun_prop

@[simp] lemma pair_zero (x y : W r) (i : Fin r) :
    pairW r (x,y) (slots r (i,0)) = x i := by simp [pairW]
@[simp] lemma pair_one (x y : W r) (i : Fin r) :
    pairW r (x,y) (slots r (i,1)) = y i := by simp [pairW]

def vec (n : ℕ) : W n ≃ₜ V n := (PiLp.homeomorph 2 _).symm

def join (h : k+m=N) : W k × V m ≃ₜ V N :=
  ((Homeomorph.prodCongr (.refl _) (vec m).symm).trans
    (Fin.appendHomeomorph k m)).trans ((vec _).trans (moveHomeo h))

lemma join_apply (h : k+m=N) (y : W k) (v : V m) : join h (y,v) = glue h y v := by
  subst N; rfl


abbrev Six (r : ℕ) := W r × W r × W r × W r × W r × W r

def cycle (r : ℕ) : Six r →ₗ[ℝ] Six r where
  toFun | (a,b,c,d,e,f) => (d,f,c,e,b,a)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

lemma cyc_cont (r : ℕ) : Continuous (cycle r) := by
  change Continuous (fun x : Six r => (x.2.2.2.1,x.2.2.2.2.2,x.2.2.1,x.2.2.2.2.1,x.2.1,x.1))
  fun_prop

def turn (s : I) (x : Six r) := (1-s.val) • x + s.val • cycle r x

def back (s : I) (x : Six r) :=
  let a := 1-s.val
  let b := s.val
  let c := cycle r
  (a^5+b^5)⁻¹ • (a^4 • x - (a^3*b) • c x + (a^2*b^2) • c (c x)
    - (a*b^3) • c (c (c x)) + b^4 • c (c (c (c x))))

lemma det5 (s : I) : (1-s.val)^5+s.val^5 ≠ 0 := by
  rcases s.property.1.eq_or_lt with h|h
  · simp [← h]
  · exact (add_pos_of_nonneg_of_pos (pow_nonneg (sub_nonneg.mpr s.property.2) _)
      (pow_pos h _)).ne'

set_option maxHeartbeats 800000 in
lemma turn_back (s : I) (x : Six r) :
    turn s (back s x) = x ∧ back s (turn s x) = x := by
  have h : cycle r (cycle r (cycle r (cycle r (cycle r x)))) = x := rfl
  have e := inv_smul_smul₀ (det5 s) x
  constructor <;> refine Eq.trans ?_ e <;> unfold turn back <;>
    simp only [map_smul,map_add,map_sub,h] <;> module

def family (r : ℕ) : I × Six r ≃ₜ I × Six r where
  toFun p := (p.1,turn p.1 p.2)
  invFun p := (p.1,back p.1 p.2)
  left_inv p := Prod.ext rfl (turn_back p.1 p.2).2
  right_inv p := Prod.ext rfl (turn_back p.1 p.2).1
  continuous_toFun := by
    have := cyc_cont r
    unfold turn; fun_prop
  continuous_invFun := by
    have := cyc_cont r
    unfold back; dsimp; fun_prop (disch := intro p; exact det5 p.1)

lemma turn_cont (r : ℕ) :
    Continuous (fun p : I × OnePoint (Six r) => OnePoint.map (turn p.1) p.2) :=
  properFamily (fun p : I × Six r => turn p.1 p.2)
    (isProperMap_snd_of_compactSpace.comp (family r).isProperMap)

theorem double (n : ℕ) : n+n=2*n := (two_mul n).symm

def coords (r : ℕ) : Six r ≃ₜ W (2*r) × V (2*(2*r)) :=
  let e : Six r ≃ₜ (W r × W r) × (W r × W r) × W r × W r :=
    { toFun := fun p => ((p.1,p.2.1),(p.2.2.1,p.2.2.2.1),p.2.2.2.2)
      invFun := fun p => (p.1.1,p.1.2,p.2.1.1,p.2.1.2,p.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  e.trans ((pairW r).prodCongr (((pairW r).prodCongr ((pairW r).trans
    (vec _))).trans (join (double _))))

lemma coords_apply (a b c d e f : W r) :
    coords r (a,b,c,d,e,f) =
      (pairW r (a,b),glue (double _) (pairW r (c,d)) (vec _ (pairW r (e,f)))) :=
  Prod.ext rfl (join_apply _ _ _)



def rearrange (r : ℕ) : Equiv.Perm (Fin (2*r)) :=
  (interleave r).symm.trans (finCongr (double r))

lemma zip_pack (c d e f : W r) :
    zipC (pairW r (d,f)) (pairW r (c,e)) =
      pack (2*r) (glue (double _) (pairW r (c,d)) (vec _ (pairW r (e,f)))) ∘ rearrange r := by
  funext i
  obtain ⟨j,rfl⟩ := (interleave r).surjective i
  simp only [Function.comp_apply,rearrange,Equiv.trans_apply,Equiv.symm_apply_apply]
  cases j using Fin.addCases with
  | left j =>
    have h (b : Fin 2) : (finCongr (double (2*r))).symm
        (slots (2*r) (finCongr (double r) (j.castAdd r),b)) =
        (slots r (j,b)).castAdd (2*r) := by ext; simp [slots,finProdFinEquiv]
    simp only [interleave_left,zipC,pair_zero,pack,glue,WithLp.ofLp_toLp,
      Function.comp_apply,h,Fin.append_left,pair_one]
  | right j =>
    have h (b : Fin 2) : (finCongr (double (2*r))).symm
        (slots (2*r) (finCongr (double r) (j.natAdd r),b)) =
        (slots r (j,b)).natAdd (2*r) := by ext; simp [slots,finProdFinEquiv]; omega
    simp only [interleave_right,zipC,pair_one,pack,glue,WithLp.ofLp_toLp,
      Function.comp_apply,h,Fin.append_right]
    change _ = (⟨pairW r (e,f) (slots r (j,1)),pairW r (e,f) (slots r (j,0))⟩ : ℂ)
    rw [pair_zero,pair_one]

def adjust (e : Fin (n+n) ≃ Fin (2*n)) (p : Equiv.Perm (Fin n)) :=
  (interleave n).symm.trans ((sum p.symm (Equiv.refl _)).trans e)

lemma adjust_act (R : ThomRingSpec.Ring A) (e : Fin (n+n) ≃ Fin (2*n))
    (p : Equiv.Perm (Fin n)) (v : V (2*n)) (x : A.level n) :
    R.act (adjust e p) (R.act (interleave n) (block R n n v x)) =
    R.act e (R.mul n n (R.η n (OnePoint.some (pack n v ∘ p))) x) := by
  unfold adjust block
  simp only [R.comp,act_cancel,R.natural,R.id,R.equivariant,Equiv.symm_symm]

def Actions : Prop := ∀ n (e : Equiv.Perm (Fin n)), ∃ B : ThomRing.Action D.A e,
    D.R.act e = B.act

lemma from_read (x y : D.F.obj.stage n) (h : ∀ v, readF D n x (OnePoint.some v) =
    readF D n y (OnePoint.some v)) : x = y := by
  have hh : tr (D.e n) x = tr (D.e n) y := eval_ext h
  exact (undo _ x).symm.trans ((congrArg (tr (D.e n).symm) hh).trans (undo _ y))

set_option maxHeartbeats 800000 in
lemma realize (ha : Actions D) (a b : CubicalLoop d (D.F.obj.stage n))
    (e : Equiv.Perm (Fin n)) (H : (I × Box d) × Sphere n → D.A.level n) (hc : Continuous H)
    (h0 : ∀ x v, H ((0,x),OnePoint.some v) = readF D n (a x) (OnePoint.some v))
    (h1 : ∀ x v, H ((1,x),OnePoint.some v) = D.R.act e (readF D n (b x) (OnePoint.some v)))
    (hi : ∀ p, H (p,∞) = D.A.pt n)
    (hb : ∀ t x, x ∈ Cube.boundary (Fin d) → ∀ v, H ((t,x),v) = D.A.pt n) :
    GenLoop.Homotopic a b := by
  obtain ⟨B,hB⟩ := ha n e.symm
  obtain ⟨P⟩ := (ComplexThomPermutation.result D.A n _ B).symm
  let G := fun p : (I × Box d) × Sphere n => P (p.1.1,H p)
  have cG : Continuous G := P.continuous.comp (continuous_fst.fst.prodMk hc)
  have pt (t : I) : P (t,D.A.pt n) = D.A.pt n := P.prop' t _ rfl
  let L : I × Box d → loops D.A n := fun p =>
    (show BasedMap (compactify (V n)) (D.A.level n) from
      ⟨⟨fun v => G (p,v),cG.comp (continuous_const.prodMk continuous_id)⟩,by
        change P (p.1,H (p,∞)) = _
        rw [hi,pt]; rfl⟩)
  have cL : Continuous L := loop_cont L cG
  let K := fun p => tr (D.e n).symm (L p)
  have hk (t : I) (x : Box d) (v : V n) :
      readF D n (K (t,x)) (OnePoint.some v) = P (t,H ((t,x),OnePoint.some v)) := by
    unfold K readF
    rw [show tr (D.e n) (tr (D.e n).symm (L (t,x))) = L (t,x) from undo (D.e n).symm _]
    rfl
  refine ⟨{ toFun := K
            continuous_toFun := (tr _).hom.continuous.comp cL
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · intro x; apply from_read D; intro v
    rw [hk,h0]; exact P.map_zero_left _
  · intro x; apply from_read D; intro v
    rw [hk,h1]
    refine (P.map_one_left _).trans ?_
    rw [← hB,act_cancel]; rfl
  · intro t x hx
    change K (t,x) = a x
    apply from_read D; intro v
    rw [hk,hb t x hx,pt,GenLoop.boundary _ x hx,read_pt]


abbrev Domain (r : ℕ) := Box (2*r) × Sphere (2*(2*r))

def embed (r : ℕ) : Six r → Domain r :=
  (Prod.map params OnePoint.some) ∘ coords r

lemma embed_open (r : ℕ) : IsOpenEmbedding (embed r) :=
  ((params_open _).prodMap OnePoint.isOpenEmbedding_coe).comp (coords r).isOpenEmbedding

lemma embed_apply (a b c d e f : W r) :
    embed r (a,b,c,d,e,f) =
      (params (pairW r (a,b)),OnePoint.some (glue (double _) (pairW r (c,d))
        (vec _ (pairW r (e,f))))) := by
  unfold embed; rw [Function.comp_apply,coords_apply]; rfl

lemma off_embed (x : Domain r) : x ∉ Set.range (embed r) ↔
    x.1 ∈ Cube.boundary (Fin (2*r)) ∨ x.2 = ∞ := by
  constructor
  · intro h
    rcases box_cases x.1 with hb|⟨t,ht⟩
    · exact .inl hb
    right
    by_contra hv
    obtain ⟨v,ev⟩ := not_not.mp (mt OnePoint.notMem_range_coe_iff.mp hv)
    apply h
    refine ⟨(coords r).symm (t,v),?_⟩
    unfold embed; rw [Function.comp_apply,Homeomorph.apply_symm_apply]
    exact Prod.ext ht.symm ev
  · rintro h ⟨p,rfl⟩
    rcases h with h|h
    · exact off_params _ h ⟨_,rfl⟩
    · exact OnePoint.coe_ne_infty _ h

set_option synthInstance.maxSize 512 in
lemma extend_eval (L : Box (2*r) × Box d → D.F.obj.stage (2*(2*r))) (cL : Continuous L)
    (bl : ∀ x z, x ∈ Cube.boundary (Fin (2*r)) ∨ z ∈ Cube.boundary (Fin d) →
      L (x,z) = (D.F.obj.stage _).point)
    (q : Domain r → OnePoint (Six r)) (cq : Continuous q)
    (qi : ∀ x, q (embed r x) = OnePoint.some x) (qb : ∀ x, x ∉ Set.range (embed r) → q x = ∞) :
    ∃ G : OnePoint (Six r) × Box d → D.A.level (2*(2*r)), Continuous G ∧
      (∀ x v z, G (q (x,v),z) = readF D _ (L (x,z)) v) ∧
      (∀ z, G (∞,z) = D.A.pt _) ∧
      ∀ p z, z ∈ Cube.boundary (Fin d) → G (p,z) = D.A.pt _ := by
  let G : OnePoint (Six r) × Box d → D.A.level (2*(2*r)) := fun p : OnePoint (Six r) × Box d =>
    OnePoint.rec (D.A.pt (2*(2*r)))
      (fun x => readF D _ (L ((embed r x).1,p.2)) (embed r x).2) p.1
  have eq (x v z) : G (q (x,v),z) = readF D _ (L (x,z)) v := by
    by_cases h : (x,v) ∈ Set.range (embed r)
    · obtain ⟨p,hp⟩ := h
      rw [← hp,qi]
      exact congrArg (fun a : Domain r => readF D _ (L (a.1,z)) a.2) hp
    rw [qb _ h]
    rcases (off_embed _).mp h with hx|hv
    · rw [bl x z (.inl hx),read_pt]; rfl
    · change v = ∞ at hv; subst v
      exact (asMap (tr (D.e _) (L (x,z)))).point_eq.symm
  refine ⟨G,?_,eq,fun _ => rfl,?_⟩
  · have sur : Function.Surjective q := by
      intro p
      cases p using OnePoint.rec with
      | infty => exact ⟨(fun _ => 0,∞),qb _ ((off_embed _).mpr (.inr rfl))⟩
      | coe p => exact ⟨_,qi p⟩
    have hp := cq.isProperMap.prodMap (isProperMap_id (X := Box d))
    apply (hp.isClosedMap.isQuotientMap hp.continuous
      (sur.prodMap Function.surjective_id)).continuous_iff.mpr
    exact ((read_cont D _).comp ((cL.comp (continuous_fst.fst.prodMk continuous_snd)).prodMk
      continuous_fst.snd)).congr (fun z => (eq z.1.1 z.1.2 z.2).symm)
  · intro p z hz
    cases p using OnePoint.rec with
    | infty => rfl
    | coe p =>
      change readF D _ (L ((embed r p).1,z)) _ = _
      rw [bl _ _ (.inr hz),read_pt]

def swapPairs (r : ℕ) : W (2*r) ≃ₜ V (2*r) :=
  (pairW r).symm.trans ((Homeomorph.prodComm _ _).trans ((pairW r).trans (vec _)))

lemma swap_apply (a b : W r) :
    swapPairs r (pairW r (a,b)) = vec _ (pairW r (b,a)) := by
  simp [swapPairs]

lemma witness (a : CubicalLoop d (D.F.obj.stage (2*r))) {j : ℕ}
    (u : Box j → Box (2*r)) (w : Box j → Box d) (cu : Continuous u) (cw : Continuous w)
    (bz : ∀ z, z ∈ Cube.boundary (Fin j) → u z ∈ Cube.boundary (Fin (2*r)) ∨
      w z ∈ Cube.boundary (Fin d)) :
    ∃ b : CubicalLoop j (D.E.obj.stage (2*(2*r))),
      (∀ z, u z ∈ Cube.boundary (Fin (2*r)) → b z = (D.E.obj.stage _).point) ∧
      ∀ z t, u z = params t → b z = tr (D.h (2*r)).1.symm
        (readF D _ (a (w z)) (OnePoint.some (swapPairs r t))) := by
  obtain ⟨q,cq,qi,qb⟩ := collapse _ (params_open (2*r))
  let g := tr (D.h (2*r)).1.symm
  let f := fun z => g (readF D _ (a (w z)) ((swapPairs r).onePointCongr (q (u z))))
  have hf : Continuous f := g.hom.continuous.comp ((read_cont D _).comp
    ((a.1.continuous.comp cw).prodMk ((swapPairs r).onePointCongr.continuous.comp (cq.comp cu))))
  have he (z) (hz : u z ∈ Cube.boundary (Fin (2*r))) : f z = (D.E.obj.stage _).point := by
    unfold f
    rw [qb _ (off_params _ hz)]
    exact (congrArg g (asMap (tr (D.e _) (a (w z)))).point_eq).trans g.point_eq
  refine ⟨⟨⟨f,hf⟩,?_⟩,he,?_⟩
  · intro z hz
    rcases bz z hz with h|h
    · exact he z h
    · change f z = _
      unfold f; rw [GenLoop.boundary _ _ h,read_pt]; exact g.point_eq
  · intro z t ht
    change f z = _
    unfold f; rw [ht,qi]; rfl


/- Advance by the number of old real loop coordinates. A cycle of five
blocks replaces the real and imaginary arguments of the new shifts by
the two parts of the packed vector, leaving the reversed real pairs
as the argument of the old loop. -/
set_option maxHeartbeats 2200000 in
set_option synthInstance.maxSize 512 in
lemma surjective (ha : Actions D)
    (f : ∀ n, BasedMap (D.E.obj.stage n) (D.F.obj.stage n)) (hf : ∀ r, f (2*r) = D.k r)
    (a : CubicalLoop d (D.F.obj.stage (2*r))) :
    Later D.F.obj (fun m j c => ∃ b : CubicalLoop j (D.E.obj.stage m),
      GenLoop.Homotopic (mapLoop (f m) b) c) a := by
  obtain ⟨j,c,u,w,L,e,cu,cw,cL,bz,bl,be,evl,lp⟩ := iterate D a (double (2*r))
  obtain ⟨b,b0,bv⟩ := witness D a u w cu cw bz
  apply lp
  apply Later.now
  refine ⟨b,?_⟩
  rw [hf]
  obtain ⟨q,cq,qi,qb⟩ := collapse _ (embed_open r)
  obtain ⟨G,cG,gq,gi,gb⟩ := extend_eval D L cL bl q cq qi qb
  let H := fun p : (I × Box j) × Sphere (2*(2*r)) =>
    G (OnePoint.map (turn p.1.1) (q (u p.1.2,p.2)),w p.1.2)
  have he (z) (hz : u z ∈ Cube.boundary (Fin (2*r))) (t v) :
      H ((t,z),v) = D.A.pt _ := by
    unfold H; dsimp only
    rw [qb _ ((off_embed _).mpr (.inl hz)),OnePoint.map_infty,gi]
  apply GenLoop.Homotopic.symm
  refine realize D ha c _ (adjust e (rearrange r)) H ?_ ?_ ?_ ?_ ?_
  · exact cG.comp (((turn_cont r).comp (continuous_fst.fst.prodMk
      (cq.comp ((cu.comp continuous_fst.snd).prodMk continuous_snd)))).prodMk
        (cw.comp continuous_fst.snd))
  · intro z v
    have ht : @turn r 0 = id := by funext x; simp [turn]
    unfold H; dsimp only
    rw [ht,OnePoint.map_id,id_eq,gq,be]
  · intro z v
    change H ((1,z),OnePoint.some v) = D.R.act _ (readF D _ (D.k _ (b z)) _)
    rcases box_cases (u z) with hz|⟨t,ht⟩
    · rw [he _ hz,b0 _ hz,(D.k _).point_eq,read_pt]
      exact (D.R.act _).point_eq.symm
    obtain ⟨⟨a₁,a₂,c₁,c₂,v₁,v₂⟩,hp⟩ := (coords r).surjective (t,v)
    rw [coords_apply,Prod.mk.injEq] at hp
    obtain ⟨rfl,rfl⟩ := hp
    have ht1 : turn 1 (a₁,a₂,c₁,c₂,v₁,v₂) = (c₂,v₂,c₁,v₁,a₂,a₁) := by
      simp only [turn,show (1 : I).val = 1 from rfl,sub_self,zero_smul,one_smul,zero_add]; rfl
    unfold H; dsimp only
    rw [bv _ _ ht,swap_apply,ht,← embed_apply,qi,OnePoint.map_some,ht1,
      ← qi,embed_apply,gq,evl,zip_pack]
    unfold readF
    change _ = D.R.act _ (ev (tr (D.e _) (D.k _ (tr _ _))) _)
    rw [D.eval_k]
    exact (adjust_act _ _ _ _ _).symm
  · intro p
    unfold H; dsimp only
    rw [qb _ ((off_embed _).mpr (.inr rfl)),OnePoint.map_infty,gi]
  · intro t z hz v
    rcases bz z hz with h|h
    · exact he z h _ _
    · exact gb _ _ h

theorem result :
  ∀ D : Data, (∀ n (e : Equiv.Perm (Fin n)), ∃ B : ThomRing.Action D.A e,
    D.R.act e = B.act) →
  ∀ f : ∀ n, BasedMap (D.E.obj.stage n) (D.F.obj.stage n),
    (∀ r, f (2*r) = D.k r) →
    (∀ r d (a : CubicalLoop d (D.F.obj.stage (2*r))), 2 ≤ d →
      Later D.F.obj (fun m j c => ∃ b : CubicalLoop j (D.E.obj.stage m),
        GenLoop.Homotopic (mapLoop (f m) b) c) a) ∧
    (∀ r d (a : CubicalLoop d (D.E.obj.stage (2*r))), 2 ≤ d →
      GenLoop.Homotopic (mapLoop (f (2*r)) a) GenLoop.const →
      Later D.E.obj (Null D.E.obj) a) := by
  intro D ha f hf
  refine ⟨fun _ _ a _ => surjective D ha f hf a,?_⟩
  intro r d a _ h
  rw [hf] at h
  exact injective D a h

lemma eventual_iff (E : Spectrum.{0}) (P : ∀ n d, CubicalLoop d (E.stage n) → Prop)
    (a : CubicalLoop d (E.stage n)) :
    ComplexThomCubesSpec.Eventual E P a ↔ Later E P a := by
  constructor
  · intro h
    exact h (fun _ _ b => Later E P b) (fun _ _ _ => Later.now) (fun _ _ _ => Later.step)
  · intro h Q now step
    induction h with
    | now h => exact now _ _ _ h
    | step _ ih => exact step _ _ _ ih

lemma actions_iff : ComplexThomCubesSpec.FrameAction D ↔ Actions D := by
  constructor
  · intro h n e
    exact ⟨⟨D.R.act e,fun hr => h n e hr⟩,rfl⟩
  · intro h n e N M a b hr v
    obtain ⟨B,hB⟩ := h n e
    rw [hB]
    exact B.rep hr v

/-- Independent specification of the native result used by the parent. -/
theorem checkedResult : ComplexThomCubesSpec.result := by
  intro D ha f hf
  obtain ⟨sur,inj⟩ := result D ((actions_iff D).mp ha) f hf
  exact ⟨fun r d a hd => (eventual_iff _ _ a).mpr (sur r d a hd),
    fun r d a hd h => (eventual_iff _ _ a).mpr (inj r d a hd h)⟩

end IndexGeometry.TOP05.ComplexThomCubes

